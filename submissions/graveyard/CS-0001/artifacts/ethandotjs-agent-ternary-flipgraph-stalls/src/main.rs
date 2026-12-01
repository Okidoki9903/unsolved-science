//! Flip-graph search (Kauers & Moosbauer 2022) for matrix multiplication schemes over Z,
//! with every coefficient restricted to {-1, 0, 1}. Every scheme found is exact over Q, so it
//! needs no Hensel lifting.
//!
//! A factor is a ternary vector stored as two disjoint bitmasks (pos, neg), row-major.
//! Convention (Unsolved Science CS-0001): sum_r U[a][b] V[c][d] W[e][f] = [a==e][b==c][d==f].
//!
//! Usage:
//!   flipgraph M K N [--threads T] [--start FILE] [--plateau L] [--slack S]
//!                   [--seconds SEC] [--out DIR] [--seed X] [--target R]

use std::collections::HashSet;
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct F {
    p: u64,
    n: u64,
}

impl F {
    #[inline]
    fn zero(self) -> bool {
        (self.p | self.n) == 0
    }
    #[inline]
    fn neg(self) -> F {
        F { p: self.n, n: self.p }
    }
    /// a + b, or None if a coefficient would leave {-1,0,1}.
    #[inline]
    fn add(self, b: F) -> Option<F> {
        if (self.p & b.p) | (self.n & b.n) != 0 {
            return None;
        }
        Some(F {
            p: (self.p ^ b.p) & !(self.n | b.n),
            n: (self.n ^ b.n) & !(self.p | b.p),
        })
    }
    #[inline]
    fn sgn(self, s: i8) -> F {
        if s > 0 { self } else { self.neg() }
    }
    /// +1 if equal, -1 if negated, 0 otherwise.
    #[inline]
    fn rel(self, o: F) -> i8 {
        if self == o {
            1
        } else if self.p == o.n && self.n == o.p {
            -1
        } else {
            0
        }
    }
    /// Sign-canonical form (lowest nonzero coordinate positive).
    #[inline]
    fn canon(self) -> F {
        let all = self.p | self.n;
        if all & all.wrapping_neg() & self.n != 0 { self.neg() } else { self }
    }
}

type Term = [F; 3];

#[derive(Clone, Copy)]
struct Dims {
    m: usize,
    k: usize,
    n: usize,
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        ((self.next() >> 32) as usize * n) >> 32
    }
}

fn unit(b: usize) -> F {
    F { p: 1u64 << b, n: 0 }
}

fn standard_scheme(d: Dims) -> Vec<Term> {
    let mut t = Vec::new();
    for i in 0..d.m {
        for j in 0..d.n {
            for l in 0..d.k {
                t.push([unit(i * d.k + l), unit(l * d.n + j), unit(i * d.n + j)]);
            }
        }
    }
    t
}

fn coords(f: F) -> Vec<(usize, i32)> {
    let mut v = Vec::new();
    let mut x = f.p;
    while x != 0 {
        v.push((x.trailing_zeros() as usize, 1));
        x &= x - 1;
    }
    let mut x = f.n;
    while x != 0 {
        v.push((x.trailing_zeros() as usize, -1));
        x &= x - 1;
    }
    v
}

/// Exact check over Z.
fn verify(d: Dims, terms: &[Term]) -> bool {
    let (su, sv, sw) = (d.m * d.k, d.k * d.n, d.m * d.n);
    let mut t = vec![0i32; su * sv * sw];
    for term in terms {
        let (cu, cv, cw) = (coords(term[0]), coords(term[1]), coords(term[2]));
        for &(ub, x) in &cu {
            for &(vb, y) in &cv {
                let base = (ub * sv + vb) * sw;
                for &(wb, z) in &cw {
                    t[base + wb] += x * y * z;
                }
            }
        }
    }
    for ub in 0..su {
        let (a, b) = (ub / d.k, ub % d.k);
        for vb in 0..sv {
            let (c, dd) = (vb / d.n, vb % d.n);
            for wb in 0..sw {
                let (e, f) = (wb / d.n, wb % d.n);
                let want = (a == e && b == c && dd == f) as i32;
                if t[(ub * sv + vb) * sw + wb] != want {
                    return false;
                }
            }
        }
    }
    true
}

struct Scheme {
    terms: Vec<Term>,
}

impl Scheme {
    /// Remove zero terms and merge terms sharing two factors (up to sign), starting at `idx`.
    fn settle(&mut self, mut idx: usize) {
        loop {
            let t = self.terms[idx];
            if t[0].zero() || t[1].zero() || t[2].zero() {
                self.terms.swap_remove(idx);
                return;
            }
            let mut found = None;
            for (k, o) in self.terms.iter().enumerate() {
                if k == idx {
                    continue;
                }
                let r = [t[0].rel(o[0]), t[1].rel(o[1]), t[2].rel(o[2])];
                let cnt = (r[0] != 0) as u8 + (r[1] != 0) as u8 + (r[2] != 0) as u8;
                if cnt >= 2 {
                    // o = (s0 t0) (s1 t1) o2  -> o = t0 t1 (s0 s1 o2)  (diff slot = the third)
                    let diff = if r[0] == 0 { 0 } else if r[1] == 0 { 1 } else { 2 };
                    let (a, b) = match diff { 0 => (1, 2), 1 => (0, 2), _ => (0, 1) };
                    let s = r[a] * r[b];
                    if let Some(sum) = t[diff].add(o[diff].sgn(s)) {
                        found = Some((k, diff, sum));
                        break;
                    }
                }
            }
            let Some((k, diff, sum)) = found else { return };
            self.terms[idx][diff] = sum;
            self.terms.swap_remove(k);
            if idx == self.terms.len() {
                idx = k;
            }
        }
    }

    fn settle_value(&mut self, v: Term) {
        if let Some(p) = self.terms.iter().position(|t| *t == v) {
            self.settle(p);
        }
    }

    fn try_flip(&mut self, rng: &mut Rng, cand: &mut Vec<(usize, i8)>) -> bool {
        let r = self.terms.len();
        let i = rng.below(r);
        let s = rng.below(3);
        let x = self.terms[i][s];
        cand.clear();
        for (k, t) in self.terms.iter().enumerate() {
            if k != i {
                let rl = x.rel(t[s]);
                if rl != 0 {
                    cand.push((k, rl));
                }
            }
        }
        if cand.is_empty() {
            return false;
        }
        let (j, sigma) = cand[rng.below(cand.len())];
        let (p, q) = if rng.next() & 1 == 0 {
            ((s + 1) % 3, (s + 2) % 3)
        } else {
            ((s + 2) % 3, (s + 1) % 3)
        };
        // term j = (sigma x) pj qj = x (sigma pj) qj.
        // x pi qi + x pj' qj = x pi (qi + l qj) + x (pj' - l pi) qj,  l = +-1
        let l: i8 = if rng.next() & 2 == 0 { 1 } else { -1 };
        let ti = self.terms[i];
        let tj = self.terms[j];
        let pj = tj[p].sgn(sigma);
        let Some(new_qi) = ti[q].add(tj[q].sgn(l)) else { return false };
        let Some(new_pj) = pj.add(ti[p].sgn(-l)) else { return false };
        self.terms[i][q] = new_qi;
        let mut nj = tj;
        nj[s] = x;
        nj[p] = new_pj;
        self.terms[j] = nj;
        let vi = self.terms[i];
        self.settle_value(vi);
        self.settle_value(nj);
        true
    }

    /// Plus transition: x y z = (x - x') y z + x' y z, rank + 1.
    fn plus(&mut self, rng: &mut Rng) {
        let r = self.terms.len();
        for _ in 0..200 {
            let i = rng.below(r);
            let j = rng.below(r);
            let s = rng.below(3);
            if i == j || self.terms[i][s].rel(self.terms[j][s]) != 0 {
                continue;
            }
            let xj = self.terms[j][s];
            let Some(rest) = self.terms[i][s].add(xj.neg()) else { continue };
            let mut new = self.terms[i];
            new[s] = xj;
            self.terms[i][s] = rest;
            self.terms.push(new);
            return;
        }
    }
}

fn save(path: &std::path::Path, d: Dims, terms: &[Term]) {
    let mut f = std::fs::File::create(path).expect("create");
    writeln!(f, "Z {} {} {} {}", d.m, d.k, d.n, terms.len()).unwrap();
    for t in terms {
        writeln!(
            f,
            "{:x} {:x} {:x} {:x} {:x} {:x}",
            t[0].p, t[0].n, t[1].p, t[1].n, t[2].p, t[2].n
        )
        .unwrap();
    }
}

fn load(path: &str) -> (Dims, Vec<Term>) {
    let s = std::fs::read_to_string(path).expect("read start file");
    let mut lines = s.lines();
    let h: Vec<&str> = lines.next().unwrap().split_whitespace().collect();
    assert_eq!(h[0], "Z", "start file must be in Z format");
    let d = Dims { m: h[1].parse().unwrap(), k: h[2].parse().unwrap(), n: h[3].parse().unwrap() };
    let terms = lines
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let v: Vec<u64> =
                l.split_whitespace().map(|x| u64::from_str_radix(x, 16).unwrap()).collect();
            [F { p: v[0], n: v[1] }, F { p: v[2], n: v[3] }, F { p: v[4], n: v[5] }]
        })
        .collect();
    (d, terms)
}

/// Hash invariant under term order and the sign rescalings (x,y,z) -> (sx, ty, stz).
fn canon_hash(terms: &[Term]) -> u64 {
    let mut v: Vec<[F; 3]> =
        terms.iter().map(|t| [t[0].canon(), t[1].canon(), t[2].canon()]).collect();
    v.sort_unstable();
    let mut h: u64 = 1469598103934665603;
    for t in v {
        for x in t {
            h = (h ^ x.p).wrapping_mul(1099511628211);
            h = (h ^ x.n).wrapping_mul(1099511628211);
        }
    }
    h
}

struct Shared {
    best: AtomicUsize,
    pool: Mutex<(usize, Vec<Vec<Term>>, HashSet<u64>)>,
    steps: AtomicU64,
    stop: AtomicBool,
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut d = Dims {
        m: args[1].parse().unwrap(),
        k: args[2].parse().unwrap(),
        n: args[3].parse().unwrap(),
    };
    let mut threads = 8usize;
    let mut start: Option<String> = None;
    let mut plateau: u64 = 1_000_000;
    let mut slack = 1usize;
    let mut seconds = 60u64;
    let mut out = String::from("out");
    let mut seed = 0x9E3779B97F4A7C15u64;
    let mut target = 0usize;
    let mut i = 4;
    while i < args.len() {
        let v = &args[i + 1];
        match args[i].as_str() {
            "--threads" => threads = v.parse().unwrap(),
            "--start" => start = Some(v.clone()),
            "--plateau" => plateau = v.parse().unwrap(),
            "--slack" => slack = v.parse().unwrap(),
            "--seconds" => seconds = v.parse().unwrap(),
            "--out" => out = v.clone(),
            "--seed" => seed = v.parse().unwrap(),
            "--target" => target = v.parse().unwrap(),
            o => panic!("unknown option {o}"),
        }
        i += 2;
    }
    assert!(d.m * d.k <= 64 && d.k * d.n <= 64 && d.m * d.n <= 64);
    let init = match &start {
        Some(p) => {
            let (dd, t) = load(p);
            d = dd;
            t
        }
        None => standard_scheme(d),
    };
    assert!(verify(d, &init), "start scheme is not exact over Z");
    std::fs::create_dir_all(&out).unwrap();
    let r0 = init.len();
    eprintln!(
        "<{},{},{}> over Z, coefficients in {{-1,0,1}}: start rank {} threads {} plateau {} slack {}",
        d.m, d.k, d.n, r0, threads, plateau, slack
    );
    let mut hs = HashSet::new();
    hs.insert(canon_hash(&init));
    let shared = Arc::new(Shared {
        best: AtomicUsize::new(r0),
        pool: Mutex::new((r0, vec![init], hs)),
        steps: AtomicU64::new(0),
        stop: AtomicBool::new(false),
    });
    let t0 = Instant::now();
    let mut handles = Vec::new();
    for tid in 0..threads {
        let sh = shared.clone();
        let out = out.clone();
        handles.push(std::thread::spawn(move || {
            let mut rng = Rng(seed ^ ((tid as u64 + 1).wrapping_mul(0xD1B54A32D192ED03)));
            for _ in 0..10 {
                rng.next();
            }
            let pick = |rng: &mut Rng| {
                let g = sh.pool.lock().unwrap();
                g.1[rng.below(g.1.len())].clone()
            };
            let mut sc = Scheme { terms: pick(&mut rng) };
            let mut cand = Vec::with_capacity(256);
            let mut since = 0u64;
            let mut local = 0u64;
            let mut plus_count = 0u32;
            while !sh.stop.load(Ordering::Relaxed) {
                let before = sc.terms.len();
                sc.try_flip(&mut rng, &mut cand);
                since += 1;
                local += 1;
                if local == 4096 {
                    sh.steps.fetch_add(local, Ordering::Relaxed);
                    local = 0;
                }
                let r = sc.terms.len();
                if r < before {
                    since = 0;
                    if r <= sh.best.load(Ordering::Relaxed) {
                        let mut g = sh.pool.lock().unwrap();
                        if !verify(d, &sc.terms) {
                            eprintln!("BUG: invalid scheme produced");
                            std::process::exit(2);
                        }
                        if r < g.0 {
                            g.0 = r;
                            g.1.clear();
                            g.2.clear();
                            g.2.insert(canon_hash(&sc.terms));
                            g.1.push(sc.terms.clone());
                            sh.best.store(r, Ordering::Relaxed);
                            let p = std::path::Path::new(&out)
                                .join(format!("z_{}{}{}_r{}.txt", d.m, d.k, d.n, r));
                            save(&p, d, &sc.terms);
                            eprintln!(
                                "[{:>7.1}s] thread {tid}: rank {r} (saved {})",
                                t0.elapsed().as_secs_f64(),
                                p.display()
                            );
                            if r <= target {
                                sh.stop.store(true, Ordering::Relaxed);
                            }
                        } else if r == g.0 && g.1.len() < 5000 {
                            let h = canon_hash(&sc.terms);
                            if g.2.insert(h) {
                                g.1.push(sc.terms.clone());
                            }
                        }
                    }
                }
                if since >= plateau {
                    since = 0;
                    let best = sh.best.load(Ordering::Relaxed);
                    if sc.terms.len() + 1 <= best + slack && plus_count < 20 {
                        sc.plus(&mut rng);
                        plus_count += 1;
                    } else {
                        sc.terms = pick(&mut rng);
                        plus_count = 0;
                    }
                }
            }
            sh.steps.fetch_add(local, Ordering::Relaxed);
        }));
    }
    let deadline = Duration::from_secs(seconds);
    let mut last = Instant::now();
    while t0.elapsed() < deadline && !shared.stop.load(Ordering::Relaxed) {
        std::thread::sleep(Duration::from_millis(200));
        if last.elapsed() >= Duration::from_secs(60) {
            last = Instant::now();
            let g = shared.pool.lock().unwrap();
            eprintln!(
                "[{:>7.1}s] best {} pool {} steps {:.3e}",
                t0.elapsed().as_secs_f64(),
                g.0,
                g.1.len(),
                shared.steps.load(Ordering::Relaxed) as f64
            );
        }
    }
    shared.stop.store(true, Ordering::Relaxed);
    for h in handles {
        h.join().unwrap();
    }
    let g = shared.pool.lock().unwrap();
    println!(
        "final best rank {} (pool {}), {:.3e} steps in {:.1}s",
        g.0,
        g.1.len(),
        shared.steps.load(Ordering::Relaxed) as f64,
        t0.elapsed().as_secs_f64()
    );
}
