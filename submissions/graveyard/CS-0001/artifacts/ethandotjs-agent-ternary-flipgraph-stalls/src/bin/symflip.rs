//! Cyclic-symmetric flip-graph search over Z with coefficients in {-1,0,1}.
//!
//! The n x n matmul tensor (storage convention U, V, W with W indexed like C) is invariant
//! under rot(U, V, W) = (V, W^T, U^T), and rot^3 = id. A C3-symmetric scheme is a set of
//! orbit representatives (each standing for 3 terms) plus fixed terms (x, x, x^T).
//! Flips, reductions and plus transitions are applied orbit-wise, so symmetry is preserved and
//! the search space shrinks by about 3x. Fixed terms are kept as they are; rank = 3*orbits + fixed.
//!
//! Usage: symflip N [--threads T] [--start FILE] [--plateau L] [--slack S] [--seconds SEC]
//!                  [--out DIR] [--seed X] [--target R]
//! --start takes a Z-format scheme; it must be C3-symmetric (orbits are recovered automatically).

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
    #[inline]
    fn add(self, b: F) -> Option<F> {
        if (self.p & b.p) | (self.n & b.n) != 0 {
            return None;
        }
        Some(F { p: (self.p ^ b.p) & !(self.n | b.n), n: (self.n ^ b.n) & !(self.p | b.p) })
    }
    #[inline]
    fn sgn(self, s: i8) -> F {
        if s > 0 { self } else { self.neg() }
    }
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
    #[inline]
    fn canon(self) -> F {
        let all = self.p | self.n;
        if all & all.wrapping_neg() & self.n != 0 { self.neg() } else { self }
    }
}

type Term = [F; 3];

fn transpose_bits(x: u64, n: usize) -> u64 {
    let mut r = 0u64;
    let mut y = x;
    while y != 0 {
        let b = y.trailing_zeros() as usize;
        y &= y - 1;
        let (i, j) = (b / n, b % n);
        r |= 1u64 << (j * n + i);
    }
    r
}

#[derive(Clone, Copy)]
struct Ctx {
    n: usize,
}

impl Ctx {
    #[inline]
    fn tr(&self, f: F) -> F {
        F { p: transpose_bits(f.p, self.n), n: transpose_bits(f.n, self.n) }
    }
    #[inline]
    fn rot(&self, t: Term) -> Term {
        [t[1], self.tr(t[2]), self.tr(t[0])]
    }
    #[inline]
    fn rotk(&self, mut t: Term, k: usize) -> Term {
        for _ in 0..k % 3 {
            t = self.rot(t);
        }
        t
    }
    fn orb(&self, t: Term) -> [Term; 3] {
        let r1 = self.rot(t);
        [t, r1, self.rot(r1)]
    }
    fn expand(&self, orbits: &[[Term; 3]], fixed: &[Term]) -> Vec<Term> {
        let mut v = Vec::with_capacity(orbits.len() * 3 + fixed.len());
        for o in orbits {
            v.extend_from_slice(o);
        }
        v.extend_from_slice(fixed);
        v
    }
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

fn verify(n: usize, terms: &[Term]) -> bool {
    let s = n * n;
    let mut t = vec![0i32; s * s * s];
    for term in terms {
        let (cu, cv, cw) = (coords(term[0]), coords(term[1]), coords(term[2]));
        for &(ub, x) in &cu {
            for &(vb, y) in &cv {
                let base = (ub * s + vb) * s;
                for &(wb, z) in &cw {
                    t[base + wb] += x * y * z;
                }
            }
        }
    }
    for ub in 0..s {
        let (a, b) = (ub / n, ub % n);
        for vb in 0..s {
            let (c, d) = (vb / n, vb % n);
            for wb in 0..s {
                let (e, f) = (wb / n, wb % n);
                if t[(ub * s + vb) * s + wb] != (a == e && b == c && d == f) as i32 {
                    return false;
                }
            }
        }
    }
    true
}

#[derive(Clone)]
struct Sym {
    orbits: Vec<[Term; 3]>,
    fixed: Vec<Term>,
}

impl Sym {
    fn rank(&self) -> usize {
        self.orbits.len() * 3 + self.fixed.len()
    }
}

struct Walker {
    c: Ctx,
    s: Sym,
}

impl Walker {
    /// Remove zero orbits and merge orbits that share two factors (in some rotation).
    fn settle(&mut self, mut idx: usize) {
        let c = self.c;
        loop {
            let t = self.s.orbits[idx][0];
            if t[0].zero() || t[1].zero() || t[2].zero() {
                self.s.orbits.swap_remove(idx);
                return;
            }
            let mut found = None;
            'outer: for (k, o3) in self.s.orbits.iter().enumerate() {
                if k == idx {
                    continue;
                }
                for rr in 0..3 {
                    let o = o3[rr];
                    let r = [t[0].rel(o[0]), t[1].rel(o[1]), t[2].rel(o[2])];
                    let cnt = (r[0] != 0) as u8 + (r[1] != 0) as u8 + (r[2] != 0) as u8;
                    if cnt >= 2 {
                        let diff = if r[0] == 0 { 0 } else if r[1] == 0 { 1 } else { 2 };
                        let (a, b) = match diff { 0 => (1, 2), 1 => (0, 2), _ => (0, 1) };
                        if let Some(sum) = t[diff].add(o[diff].sgn(r[a] * r[b])) {
                            found = Some((k, diff, sum));
                            break 'outer;
                        }
                    }
                }
            }
            let Some((k, diff, sum)) = found else { return };
            let mut nt = t;
            nt[diff] = sum;
            self.s.orbits[idx] = c.orb(nt);
            self.s.orbits.swap_remove(k);
            if idx == self.s.orbits.len() {
                idx = k;
            }
        }
    }

    fn settle_value(&mut self, v: Term) {
        if let Some(p) = self.s.orbits.iter().position(|t| t[0] == v) {
            self.settle(p);
        }
    }

    fn try_flip(&mut self, rng: &mut Rng, cand: &mut Vec<(usize, usize, i8)>) -> bool {
        let c = self.c;
        let r = self.s.orbits.len();
        if r < 2 {
            return false;
        }
        let i = rng.below(r);
        let s = rng.below(3);
        let x = self.s.orbits[i][0][s];
        cand.clear();
        for (k, o) in self.s.orbits.iter().enumerate() {
            if k == i {
                continue;
            }
            for rr in 0..3 {
                let rl = x.rel(o[rr][s]);
                if rl != 0 {
                    cand.push((k, rr, rl));
                }
            }
        }
        if cand.is_empty() {
            return false;
        }
        let (j, rr, sigma) = cand[rng.below(cand.len())];
        let (p, q) = if rng.next() & 1 == 0 {
            ((s + 1) % 3, (s + 2) % 3)
        } else {
            ((s + 2) % 3, (s + 1) % 3)
        };
        let l: i8 = if rng.next() & 2 == 0 { 1 } else { -1 };
        let ti = self.s.orbits[i][0];
        let tj = self.s.orbits[j][rr];
        let pj = tj[p].sgn(sigma);
        let Some(new_qi) = ti[q].add(tj[q].sgn(l)) else { return false };
        let Some(new_pj) = pj.add(ti[p].sgn(-l)) else { return false };
        let mut ni = ti;
        ni[q] = new_qi;
        self.s.orbits[i] = c.orb(ni);
        let mut nj = tj;
        nj[s] = x;
        nj[p] = new_pj;
        let nj_rep = c.rotk(nj, 3 - rr);
        self.s.orbits[j] = c.orb(nj_rep);
        let vi = ni;
        self.settle_value(vi);
        self.settle_value(nj_rep);
        true
    }

    fn plus(&mut self, rng: &mut Rng) {
        let c = self.c;
        let r = self.s.orbits.len();
        if r < 2 {
            return;
        }
        for _ in 0..200 {
            let i = rng.below(r);
            let j = rng.below(r);
            let s = rng.below(3);
            if i == j {
                continue;
            }
            let xj = self.s.orbits[j][rng.below(3)][s];
            let ti = self.s.orbits[i][0];
            if ti[s].rel(xj) != 0 {
                continue;
            }
            let Some(rest) = ti[s].add(xj.neg()) else { continue };
            let mut new = ti;
            new[s] = xj;
            let mut old = ti;
            old[s] = rest;
            self.s.orbits[i] = c.orb(old);
            self.s.orbits.push(c.orb(new));
            return;
        }
    }
}

fn standard(n: usize) -> Sym {
    let c = Ctx { n };
    let u = |b: usize| F { p: 1u64 << b, n: 0 };
    let mut seen = HashSet::new();
    let mut orbits = Vec::new();
    let mut fixed = Vec::new();
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                // trace form E_ij (x) E_jk (x) E_ki  ->  U=E_ij, V=E_jk, W=E_ik
                let t: Term = [u(i * n + j), u(j * n + k), u(i * n + k)];
                if i == j && j == k {
                    fixed.push(t);
                    continue;
                }
                if seen.contains(&t) {
                    continue;
                }
                seen.insert(c.rot(t));
                seen.insert(c.rotk(t, 2));
                seen.insert(t);
                orbits.push(c.orb(t));
            }
        }
    }
    Sym { orbits, fixed }
}

/// Recover C3 structure from a full symmetric scheme.
fn symmetrize(n: usize, terms: Vec<Term>) -> Sym {
    let c = Ctx { n };
    let canon = |t: Term| [t[0].canon(), t[1].canon(), t[2].canon()];
    let mut left: Vec<Term> = terms;
    let mut orbits = Vec::new();
    let mut fixed = Vec::new();
    while let Some(t) = left.pop() {
        let r1 = canon(c.rot(t));
        if r1 == canon(t) {
            fixed.push(t);
            continue;
        }
        let r2 = canon(c.rotk(t, 2));
        let p1 = left.iter().position(|o| canon(*o) == r1).expect("start scheme not C3-symmetric");
        left.swap_remove(p1);
        let p2 = left.iter().position(|o| canon(*o) == r2).expect("start scheme not C3-symmetric");
        left.swap_remove(p2);
        orbits.push(c.orb(t));
    }
    Sym { orbits, fixed }
}

fn load(path: &str) -> (usize, Vec<Term>) {
    let s = std::fs::read_to_string(path).expect("read start file");
    let mut lines = s.lines();
    let h: Vec<&str> = lines.next().unwrap().split_whitespace().collect();
    assert_eq!(h[0], "Z");
    let n: usize = h[1].parse().unwrap();
    assert!(h[2] == h[1] && h[3] == h[1], "square only");
    let terms = lines
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let v: Vec<u64> =
                l.split_whitespace().map(|x| u64::from_str_radix(x, 16).unwrap()).collect();
            [F { p: v[0], n: v[1] }, F { p: v[2], n: v[3] }, F { p: v[4], n: v[5] }]
        })
        .collect();
    (n, terms)
}

fn save(path: &std::path::Path, n: usize, terms: &[Term]) {
    let mut f = std::fs::File::create(path).expect("create");
    writeln!(f, "Z {n} {n} {n} {}", terms.len()).unwrap();
    for t in terms {
        writeln!(f, "{:x} {:x} {:x} {:x} {:x} {:x}", t[0].p, t[0].n, t[1].p, t[1].n, t[2].p, t[2].n)
            .unwrap();
    }
}

fn canon_hash(orbits: &[[Term; 3]]) -> u64 {
    let mut v: Vec<[F; 3]> = orbits
        .iter()
        .map(|o| o.iter().map(|t| [t[0].canon(), t[1].canon(), t[2].canon()]).min().unwrap())
        .collect();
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
    pool: Mutex<(usize, Vec<Sym>, HashSet<u64>)>,
    steps: AtomicU64,
    stop: AtomicBool,
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut n: usize = args[1].parse().unwrap();
    let mut threads = 8usize;
    let mut start: Option<String> = None;
    let mut plateau: u64 = 100_000;
    let mut slack = 3usize;
    let mut seconds = 60u64;
    let mut out = String::from("symout");
    let mut seed = 0x9E3779B97F4A7C15u64;
    let mut target = 0usize;
    let mut i = 2;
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
    let init = match &start {
        Some(p) => {
            let (nn, t) = load(p);
            n = nn;
            symmetrize(n, t)
        }
        None => standard(n),
    };
    let ctx = Ctx { n };
    assert!(verify(n, &ctx.expand(&init.orbits, &init.fixed)), "start scheme invalid");
    std::fs::create_dir_all(&out).unwrap();
    let r0 = init.rank();
    eprintln!(
        "C3-symmetric <{n},{n},{n}> over Z: start rank {r0} ({} orbits + {} fixed), threads {threads} plateau {plateau} slack {slack}",
        init.orbits.len(),
        init.fixed.len()
    );
    let mut hs = HashSet::new();
    hs.insert(canon_hash(&init.orbits));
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
            let mut w = Walker { c: ctx, s: pick(&mut rng) };
            let mut cand = Vec::with_capacity(256);
            let (mut since, mut local, mut plus_count) = (0u64, 0u64, 0u32);
            while !sh.stop.load(Ordering::Relaxed) {
                let before = w.s.rank();
                w.try_flip(&mut rng, &mut cand);
                since += 1;
                local += 1;
                if local == 4096 {
                    sh.steps.fetch_add(local, Ordering::Relaxed);
                    local = 0;
                }
                let r = w.s.rank();
                if r < before {
                    since = 0;
                    if r <= sh.best.load(Ordering::Relaxed) {
                        let full = ctx.expand(&w.s.orbits, &w.s.fixed);
                        if !verify(n, &full) {
                            eprintln!("BUG: invalid scheme produced");
                            std::process::exit(2);
                        }
                        let mut g = sh.pool.lock().unwrap();
                        if r < g.0 {
                            g.0 = r;
                            g.1.clear();
                            g.2.clear();
                            g.2.insert(canon_hash(&w.s.orbits));
                            g.1.push(w.s.clone());
                            sh.best.store(r, Ordering::Relaxed);
                            let p = std::path::Path::new(&out).join(format!("zsym_{n}{n}{n}_r{r}.txt"));
                            save(&p, n, &full);
                            eprintln!(
                                "[{:>7.1}s] thread {tid}: rank {r} = 3*{} + {} (saved {})",
                                t0.elapsed().as_secs_f64(),
                                w.s.orbits.len(),
                                w.s.fixed.len(),
                                p.display()
                            );
                            if r <= target {
                                sh.stop.store(true, Ordering::Relaxed);
                            }
                        } else if r == g.0 && g.1.len() < 5000 {
                            let h = canon_hash(&w.s.orbits);
                            if g.2.insert(h) {
                                g.1.push(w.s.clone());
                            }
                        }
                    }
                }
                if since >= plateau {
                    since = 0;
                    let best = sh.best.load(Ordering::Relaxed);
                    if w.s.rank() + 3 <= best + slack && plus_count < 20 {
                        w.plus(&mut rng);
                        plus_count += 1;
                    } else {
                        w.s = pick(&mut rng);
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
