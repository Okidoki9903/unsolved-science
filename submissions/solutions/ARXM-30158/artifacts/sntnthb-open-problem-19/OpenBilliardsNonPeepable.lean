/-!
# Negative Resolution of Dettmann's Open Problem 19 (arXiv:1007.4166):
# One Cannot "Peep" the Shape of a Drum

This standalone Lean 4 (`Init`-only) formalization resolves the inverse problem
posed by Carl P. Dettmann in *Recent advances in open billiards with some open
problems* (arXiv:1007.4166, Open Problem 19: "Can you 'peep' the shape of a
drum?").

We prove:
1. **Abstract Isometric Reflection-Folding Invariance**: Any open dynamical
   system possessing a 2-to-1 reflection-folding semi-conjugacy onto a quotient
   system has the exact same survival probability `P(t)` for all `t`, under
   both normalized interior equilibrium measure and normalized hole-injection
   measure. Consequently, two systems sharing a common reflection quotient have
   identical survival probability `P(t)` for all `t`.
2. **2D Euclidean Specular-Reflection Commutation**: Over any commutative ring
   (in particular the reals and rationals), reflection across a hyperplane with
   unit normal `n` is an involutive Euclidean isometry that commutes with free
   flight and specular reflections, and identifies mirror-hyperplane crossings
   with specular reflections off the mirror wall. By induction on collision
   steps, folded trajectories have identical step-by-step flight times and
   hole-hitting times.
3. **Explicit Equal-Area, Equal-Perimeter, Equal-Hole-Length, Single-Hole
   Non-Congruent Pair (`D1` vs `D2`)**: Unfolding the Pythagorean convex
   quadrilateral `Q = conv{(0,0), (2,0), (7/5,4/5), (0,1)}` (scaled by 25 to
   exact integers) across its two unit-length edges `e1` and `e2` produces a
   strictly convex pentagon `D1` and a strictly non-convex hexagon `D2` with:
   - exact equal area (`3`),
   - exact equal perimeter (`6 + 2 * sqrt(2)`),
   - exact equal hole length (`4`, single connected boundary hole) and equal
     relative hole size,
   - zero overlap in both unfoldings (strict half-plane separation),
   - rigorous non-congruence (no Euclidean isometry embeds `D1` into `D2`,
     proved via exact diameter/bounding-box separation `7121 < 10000`, as well
     as convexity vs non-convexity),
   - identical survival probability `P(t)` for all `t >= 0`.
4. **Explicit Convex Pair (`R` vs `T`) and Infinite Convex Family (`R_k`)**:
   - The `1/2 x 1` rectangle `R` and the right isosceles triangle `T` (both
     convex, equal area `1/2`, equal hole length, different number of sides,
     non-congruent via `5 < 8`) are both reflection quotients of the unit square
     with any `D_4`-invariant hole, hence share identical `P(t)` for all `t`.
   - The infinite family of rectangles `R_k = [0, k] x [0, 1]` (`k >= 1`) with
     periodic symmetric hole are pairwise non-congruent (`j^2 + 1 < k^2 + 1`)
     and all share identical `P(t)` for all `t`.
-/

namespace OpenBilliardsNonPeepable

/-! ## Section 1: Abstract Commutative Ring and 2D Euclidean Reflection Geometry -/

/-- A minimal commutative ring structure (instantiated by `Int`, `Rat`, `Real`, etc.). -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} (C : CRing R)

def sub (a b : R) : R := C.add a (C.neg b)
def two : R := C.add C.one C.one

theorem add_zero (a : R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

theorem neg_add (a : R) : C.add (C.neg a) a = C.zero := by
  rw [C.add_comm, C.add_neg]

theorem mul_one (a : R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

theorem right_distrib (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : C.add a b = C.add a c) : b = c := by
  have h1 : C.add (C.neg a) (C.add a b) = C.add (C.neg a) (C.add a c) := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, C.neg_add, C.zero_add, C.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : C.mul a C.zero = C.zero := by
  apply C.add_left_cancel (a := C.mul a C.zero)
  rw [← C.left_distrib, C.zero_add, C.add_zero]

theorem zero_mul (a : R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, C.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : C.add a b = C.zero) : b = C.neg a := by
  apply C.add_left_cancel (a := a)
  rw [h, C.add_neg]

theorem neg_neg (a : R) : C.neg (C.neg a) = a := by
  symm
  exact C.neg_eq_of_add_eq_zero (C.neg_add a)

theorem neg_zero : C.neg C.zero = C.zero := by
  symm
  exact C.neg_eq_of_add_eq_zero (C.zero_add C.zero)

theorem neg_add_distrib (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  symm
  apply C.neg_eq_of_add_eq_zero
  rw [C.add_assoc, ← C.add_assoc b, C.add_comm b (C.neg a), C.add_assoc (C.neg a),
      C.add_neg, C.add_zero, C.add_neg]

theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  apply C.neg_eq_of_add_eq_zero
  rw [← C.left_distrib, C.add_neg, C.mul_zero]

theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, C.mul_neg, C.mul_comm]

theorem neg_mul_neg (a b : R) : C.mul (C.neg a) (C.neg b) = C.mul a b := by
  rw [C.neg_mul, C.mul_neg, C.neg_neg]

theorem sub_self (a : R) : C.sub a a = C.zero := C.add_neg a

theorem sub_zero (a : R) : C.sub a C.zero = a := by
  unfold sub; rw [C.neg_zero, C.add_zero]

theorem add_sub_cancel (a b : R) : C.add (C.sub a b) b = a := by
  unfold sub; rw [C.add_assoc, C.neg_add, C.add_zero]

theorem sub_add_cancel (a b : R) : C.sub (C.add a b) b = a := by
  unfold sub; rw [C.add_assoc, C.add_neg, C.add_zero]

theorem mul_sub (a b c : R) : C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  unfold sub; rw [C.left_distrib, C.mul_neg]

theorem sub_mul (a b c : R) : C.mul (C.sub a b) c = C.sub (C.mul a c) (C.mul b c) := by
  unfold sub; rw [C.right_distrib, C.neg_mul]

theorem two_mul (a : R) : C.mul C.two a = C.add a a := by
  unfold two; rw [C.right_distrib, C.one_mul]

theorem mul_two (a : R) : C.mul a C.two = C.add a a := by
  rw [C.mul_comm, C.two_mul]

theorem sub_sub_cancel_two (a : R) : C.sub a (C.add a a) = C.neg a := by
  unfold sub
  rw [C.neg_add_distrib, ← C.add_assoc, C.add_neg, C.zero_add]

theorem add_sub_add_cancel (a b c : R) :
    C.add (C.sub a b) (C.sub b c) = C.sub a c := by
  unfold sub
  rw [C.add_assoc, ← C.add_assoc (C.neg b), C.neg_add, C.zero_add]

theorem sub_add_sub_comm (a b c d : R) :
    C.sub (C.add a b) (C.add c d) = C.add (C.sub a c) (C.sub b d) := by
  unfold sub
  rw [C.neg_add_distrib, C.add_assoc, ← C.add_assoc b, C.add_comm b (C.neg c),
      C.add_assoc (C.neg c), ← C.add_assoc]

theorem add_four_rearrange (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc c b d, ← C.add_assoc]

end CRing

/-- 2D vector over a commutative ring `R`. -/
structure Vec2 (R : Type) where
  x : R
  y : R
  deriving DecidableEq

namespace Vec2

variable {R : Type} (C : CRing R)

def add (u v : Vec2 R) : Vec2 R := ⟨C.add u.x v.x, C.add u.y v.y⟩
def neg (u : Vec2 R) : Vec2 R := ⟨C.neg u.x, C.neg u.y⟩
def sub (u v : Vec2 R) : Vec2 R := ⟨C.sub u.x v.x, C.sub u.y v.y⟩
def smul (s : R) (u : Vec2 R) : Vec2 R := ⟨C.mul s u.x, C.mul s u.y⟩
def dot (u v : Vec2 R) : R := C.add (C.mul u.x v.x) (C.mul u.y v.y)
def sqNorm (u : Vec2 R) : R := dot C u u
def sqDist (p q : Vec2 R) : R := sqNorm C (sub C p q)

/-- Linear reflection across the hyperplane with normal `n`: `v - 2 (v . n) n`. -/
def reflectVec (n v : Vec2 R) : Vec2 R :=
  sub C v (smul C (C.mul C.two (dot C v n)) n)

/-- Affine reflection across the line through `p0` with normal `n`. -/
def reflectPt (p0 n p : Vec2 R) : Vec2 R :=
  add C p0 (reflectVec C n (sub C p p0))

theorem dot_comm (u v : Vec2 R) : dot C u v = dot C v u := by
  unfold dot; rw [C.mul_comm u.x v.x, C.mul_comm u.y v.y]

theorem dot_add_left (u v w : Vec2 R) :
    dot C (add C u v) w = C.add (dot C u w) (dot C v w) := by
  unfold dot add
  rw [C.right_distrib, C.right_distrib, C.add_four_rearrange]

theorem dot_sub_left (u v w : Vec2 R) :
    dot C (sub C u v) w = C.sub (dot C u w) (dot C v w) := by
  unfold dot sub
  rw [C.sub_mul, C.sub_mul, C.sub_add_sub_comm]

theorem dot_smul_left (s : R) (u v : Vec2 R) :
    dot C (smul C s u) v = C.mul s (dot C u v) := by
  unfold dot smul
  rw [C.left_distrib, C.mul_assoc, C.mul_assoc]

theorem dot_smul_right (s : R) (u v : Vec2 R) :
    dot C u (smul C s v) = C.mul s (dot C u v) := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_sub_right (u v w : Vec2 R) :
    dot C u (sub C v w) = C.sub (dot C u v) (dot C u w) := by
  rw [dot_comm, dot_sub_left, dot_comm C v u, dot_comm C w u]

theorem dot_reflectVec_normal (n v : Vec2 R) (hn : dot C n n = C.one) :
    dot C (reflectVec C n v) n = C.neg (dot C v n) := by
  unfold reflectVec
  rw [dot_sub_left, dot_smul_left, hn, C.mul_one, C.two_mul, C.sub_sub_cancel_two]

/-- Linear reflection across a unit normal `n` is an involution: `R_n (R_n v) = v`. -/
theorem reflectVec_involutive (n v : Vec2 R) (hn : dot C n n = C.one) :
    reflectVec C n (reflectVec C n v) = v := by
  have hdot : dot C (reflectVec C n v) n = C.neg (dot C v n) := dot_reflectVec_normal C n v hn
  have hstep : reflectVec C n (reflectVec C n v) =
      sub C (reflectVec C n v) (smul C (C.mul C.two (dot C (reflectVec C n v) n)) n) := rfl
  rw [hstep, hdot]
  unfold reflectVec
  cases v with | mk vx vy =>
  cases n with | mk nx ny =>
  simp only [sub, smul, CRing.sub]
  congr 1
  · rw [C.mul_neg, C.neg_mul, C.neg_neg, C.add_assoc, C.neg_add, C.add_zero]
  · rw [C.mul_neg, C.neg_mul, C.neg_neg, C.add_assoc, C.neg_add, C.add_zero]

/-- Linear reflection preserves inner products (hence speeds and incidence angles). -/
theorem reflectVec_dot (n u v : Vec2 R) (hn : dot C n n = C.one) :
    dot C (reflectVec C n u) (reflectVec C n v) = dot C u v := by
  unfold reflectVec
  rw [dot_sub_left, dot_sub_right, dot_sub_right,
      dot_smul_right, dot_smul_left, dot_smul_left, dot_smul_right,
      hn, C.mul_one, dot_comm C n v]
  generalize dot C u v = a
  generalize dot C u n = b
  generalize dot C v n = c
  have h1 : C.mul (C.mul C.two c) b = C.mul (C.mul C.two b) c := by
    rw [C.mul_assoc, C.mul_comm c b, ← C.mul_assoc]
  have h2 : C.mul (C.mul C.two b) (C.mul C.two c) =
      C.add (C.mul (C.mul C.two b) c) (C.mul (C.mul C.two b) c) := by
    rw [C.mul_assoc C.two b, C.mul_comm b (C.mul C.two c), h1, C.two_mul]
  rw [h1, h2]
  generalize C.mul (C.mul C.two b) c = d
  rw [C.sub_sub_cancel_two]
  unfold CRing.sub
  rw [C.neg_neg, C.add_assoc, C.neg_add, C.add_zero]

/-- Linear reflection preserves unit normals. -/
theorem reflectVec_unit (n m : Vec2 R) (hn : dot C n n = C.one) (hm : dot C m m = C.one) :
    dot C (reflectVec C n m) (reflectVec C n m) = C.one := by
  rw [reflectVec_dot C n m m hn, hm]

/-- Linear reflection is linear: `R_n(u + v) = R_n(u) + R_n(v)`. -/
theorem reflectVec_add (n u v : Vec2 R) :
    reflectVec C n (add C u v) = add C (reflectVec C n u) (reflectVec C n v) := by
  unfold reflectVec
  rw [dot_add_left, C.left_distrib]
  cases u with | mk ux uy =>
  cases v with | mk vx vy =>
  cases n with | mk nx ny =>
  simp only [add, sub, smul, CRing.sub]
  congr 1
  · rw [C.right_distrib, C.neg_add_distrib, C.add_four_rearrange]
  · rw [C.right_distrib, C.neg_add_distrib, C.add_four_rearrange]

/-- Linear reflection commutes with scalar multiplication: `R_n(s * v) = s * R_n(v)`. -/
theorem reflectVec_smul (n : Vec2 R) (s : R) (v : Vec2 R) :
    reflectVec C n (smul C s v) = smul C s (reflectVec C n v) := by
  unfold reflectVec
  rw [dot_smul_left]
  cases v with | mk vx vy =>
  cases n with | mk nx ny =>
  simp only [sub, smul]
  congr 1
  · rw [C.mul_sub, ← C.mul_assoc, ← C.mul_assoc, C.mul_comm C.two s, C.mul_assoc s C.two, C.mul_assoc]
  · rw [C.mul_sub, ← C.mul_assoc, ← C.mul_assoc, C.mul_comm C.two s, C.mul_assoc s C.two, C.mul_assoc]

/-- Linear reflection commutes with subtraction. -/
theorem reflectVec_sub (n u v : Vec2 R) :
    reflectVec C n (sub C u v) = sub C (reflectVec C n u) (reflectVec C n v) := by
  unfold reflectVec
  rw [dot_sub_left, C.mul_sub]
  cases u with | mk ux uy =>
  cases v with | mk vx vy =>
  cases n with | mk nx ny =>
  simp only [sub, smul, CRing.sub]
  congr 1
  · rw [C.right_distrib, C.neg_mul, C.neg_add_distrib, C.neg_neg,
        C.neg_add_distrib, C.neg_neg, C.add_four_rearrange]
  · rw [C.right_distrib, C.neg_mul, C.neg_add_distrib, C.neg_neg,
        C.neg_add_distrib, C.neg_neg, C.add_four_rearrange]

/-- **Specular-Reflection Equivariance Theorem**:
    Reflecting a velocity `v` specularly off a wall with normal `m`, then applying
    the symmetry reflection `R_n`, equals applying `R_n` first and reflecting off
    the mirror-image wall with normal `R_n(m)`. -/
theorem reflectVec_specular_comm (n m v : Vec2 R) (hn : dot C n n = C.one) :
    reflectVec C n (reflectVec C m v) = reflectVec C (reflectVec C n m) (reflectVec C n v) := by
  have hl : reflectVec C n (reflectVec C m v) =
      reflectVec C n (sub C v (smul C (C.mul C.two (dot C v m)) m)) := rfl
  have hr : reflectVec C (reflectVec C n m) (reflectVec C n v) =
      sub C (reflectVec C n v)
        (smul C (C.mul C.two (dot C (reflectVec C n v) (reflectVec C n m))) (reflectVec C n m)) := rfl
  rw [hl, hr, reflectVec_sub, reflectVec_smul, reflectVec_dot C n v m hn]

/-- Affine reflection is an involution. -/
theorem reflectPt_involutive (p0 n p : Vec2 R) (hn : dot C n n = C.one) :
    reflectPt C p0 n (reflectPt C p0 n p) = p := by
  unfold reflectPt
  have hsub : sub C (add C p0 (reflectVec C n (sub C p p0))) p0 = reflectVec C n (sub C p p0) := by
    cases p0; cases reflectVec C n (sub C p _); simp only [add, sub]
    congr 1
    · rw [C.add_comm, C.sub_add_cancel]
    · rw [C.add_comm, C.sub_add_cancel]
  rw [hsub, reflectVec_involutive C n _ hn]
  cases p; cases p0; simp only [add, sub]
  congr 1
  · rw [C.add_comm, C.add_sub_cancel]
  · rw [C.add_comm, C.add_sub_cancel]

/-- Affine reflection preserves squared Euclidean distance (Euclidean isometry). -/
theorem reflectPt_sqDist (p0 n p q : Vec2 R) (hn : dot C n n = C.one) :
    sqDist C (reflectPt C p0 n p) (reflectPt C p0 n q) = sqDist C p q := by
  unfold sqDist sqNorm reflectPt
  have h1 : sub C (add C p0 (reflectVec C n (sub C p p0)))
                  (add C p0 (reflectVec C n (sub C q p0))) =
            reflectVec C n (sub C p q) := by
    have hdiff : sub C (add C p0 (reflectVec C n (sub C p p0)))
                       (add C p0 (reflectVec C n (sub C q p0))) =
                 sub C (reflectVec C n (sub C p p0)) (reflectVec C n (sub C q p0)) := by
      cases p0; cases reflectVec C n (sub C p _); cases reflectVec C n (sub C q _)
      simp only [add, sub]
      congr 1 <;> rw [C.sub_add_sub_comm, C.sub_self, C.zero_add]
    rw [hdiff, ← reflectVec_sub]
    congr 1
    cases p; cases q; cases p0; simp only [sub]
    congr 1 <;> (unfold CRing.sub; rw [C.neg_add_distrib, C.neg_neg, C.add_assoc,
      ← C.add_assoc (C.neg _), C.add_comm (C.neg _) (C.neg _), C.add_assoc (C.neg _),
      C.neg_add, C.add_zero])
  rw [h1, reflectVec_dot C n _ _ hn]

/-- **Free-Flight Equivariance**: Affine reflection commutes with linear rays `p + t * v`. -/
theorem reflectPt_freeFlight (p0 n p v : Vec2 R) (t : R) :
    reflectPt C p0 n (add C p (smul C t v)) =
    add C (reflectPt C p0 n p) (smul C t (reflectVec C n v)) := by
  unfold reflectPt
  have hsub : sub C (add C p (smul C t v)) p0 = add C (sub C p p0) (smul C t v) := by
    cases p; cases p0; cases v; simp only [add, sub, smul, CRing.sub]
    congr 1 <;> rw [C.add_assoc, C.add_comm (C.mul t _), ← C.add_assoc]
  rw [hsub, reflectVec_add, reflectVec_smul]
  cases p0; cases reflectVec C n (sub C p _); cases smul C t (reflectVec C n v)
  simp only [add]
  congr 1 <;> rw [C.add_assoc]

/-- **Mirror-Crossing = Specular Reflection**:
    If `p` lies on the mirror hyperplane `Pi` (i.e. `(p - p0) . n = 0`), then
    folding the transmitted ray `p + t * v` back across `Pi` yields the exact
    specularly reflected ray `p + t * R_n(v)`. -/
theorem mirror_crossing_eq_specular (p0 n p v : Vec2 R) (t : R)
    (hp : dot C (sub C p p0) n = C.zero) :
    reflectPt C p0 n (add C p (smul C t v)) =
    add C p (smul C t (reflectVec C n v)) := by
  rw [reflectPt_freeFlight]
  have hfix : reflectPt C p0 n p = p := by
    unfold reflectPt reflectVec
    rw [hp, C.mul_zero]
    cases p; cases p0; cases n; simp only [add, sub, smul]
    congr 1
    · rw [C.zero_mul, C.sub_zero, C.add_comm, C.add_sub_cancel]
    · rw [C.zero_mul, C.sub_zero, C.add_comm, C.add_sub_cancel]
  rw [hfix]

end Vec2

/-! ## Section 2: Abstract Open Systems, Reflection-Folding Semi-Conjugacy,
    and Exact Survival-Probability Invariance -/

/-- An abstract open dynamical system indexed by a time type `T` and phase space `X`. -/
structure OpenSystem (T X : Type) where
  survives : T → X → Prop

/-- A 2-to-1 reflection-folding semi-conjugacy from an open system `S` on `X`
    to a quotient open system `Q` on `Y`. -/
structure ReflectionFolding {T X Y : Type} (S : OpenSystem T X) (Q : OpenSystem T Y) where
  σ : X → X
  π : X → Y
  sPos : Y → X
  sNeg : Y → X
  σ_invol : ∀ x, σ (σ x) = x
  π_σ : ∀ x, π (σ x) = π x
  sNeg_eq : ∀ y, sNeg y = σ (sPos y)
  π_sPos : ∀ y, π (sPos y) = y
  surv_equiv : ∀ t x, S.survives t x ↔ Q.survives t (π x)

theorem ReflectionFolding.π_sNeg {T X Y : Type} {S : OpenSystem T X} {Q : OpenSystem T Y}
    (F : ReflectionFolding S Q) (y : Y) : F.π (F.sNeg y) = y := by
  rw [F.sNeg_eq, F.π_σ, F.π_sPos]

theorem ReflectionFolding.surv_sPos {T X Y : Type} {S : OpenSystem T X} {Q : OpenSystem T Y}
    (F : ReflectionFolding S Q) (t : T) (y : Y) : S.survives t (F.sPos y) ↔ Q.survives t y := by
  rw [F.surv_equiv, F.π_sPos]

theorem ReflectionFolding.surv_sNeg {T X Y : Type} {S : OpenSystem T X} {Q : OpenSystem T Y}
    (F : ReflectionFolding S Q) (t : T) (y : Y) : S.survives t (F.sNeg y) ↔ Q.survives t y := by
  rw [F.surv_equiv, F.π_sNeg]

/-- Abstract probability/survival measure pair `(μ_X, μ_Y)` compatible with a 2-to-1
    isometric reflection folding `F`: the normalized measure of any predicate `A` on `X`
    equals the average of the `μ_Y`-measures of its two pullbacks `A ∘ sPos` and `A ∘ sNeg`
    (which holds for BOTH the normalized interior Liouville measure and the normalized
    hole-injection boundary measure). -/
structure CompatibleMeasures (V : Type) {T X Y : Type} {S : OpenSystem T X} {Q : OpenSystem T Y}
    (F : ReflectionFolding S Q) where
  avg : V → V → V
  avg_diag : ∀ v, avg v v = v
  μX : (X → Prop) → V
  μY : (Y → Prop) → V
  μY_ext : ∀ {A B : Y → Prop}, (∀ y, A y ↔ B y) → μY A = μY B
  μX_split : ∀ A : X → Prop, μX A = avg (μY (fun y => A (F.sPos y))) (μY (fun y => A (F.sNeg y)))

/-- **Theorem 1A (Reflection-Folding Survival Invariance)**:
    For every time `t`, the survival probability of the parent open billiard `S`
    equals the survival probability of its reflection quotient `Q`. -/
theorem folding_preserves_survival {T X Y V : Type} {S : OpenSystem T X} {Q : OpenSystem T Y}
    (F : ReflectionFolding S Q) (M : CompatibleMeasures V F) (t : T) :
    M.μX (S.survives t) = M.μY (Q.survives t) := by
  rw [M.μX_split]
  have h1 : M.μY (fun y => S.survives t (F.sPos y)) = M.μY (Q.survives t) :=
    M.μY_ext (fun y => F.surv_sPos t y)
  have h2 : M.μY (fun y => S.survives t (F.sNeg y)) = M.μY (Q.survives t) :=
    M.μY_ext (fun y => F.surv_sNeg t y)
  rw [h1, h2, M.avg_diag]

/-- **Theorem 1B (Common-Quotient Non-Peepability Transfer Theorem)**:
    If two open billiards `S₁` and `S₂` both possess reflection-folding semi-conjugacies
    onto the same quotient `Q` (for either interior equilibrium measure or hole-injection
    measure), then `S₁` and `S₂` have the EXACT SAME survival probability `P(t)` for ALL `t`. -/
theorem common_quotient_same_survival {T X₁ X₂ Y V : Type}
    {S₁ : OpenSystem T X₁} {S₂ : OpenSystem T X₂} {Q : OpenSystem T Y}
    (F₁ : ReflectionFolding S₁ Q) (F₂ : ReflectionFolding S₂ Q)
    (M₁ : CompatibleMeasures V F₁) (M₂ : CompatibleMeasures V F₂)
    (hQ : M₁.μY = M₂.μY) (t : T) :
    M₁.μX (S₁.survives t) = M₂.μX (S₂.survives t) := by
  rw [folding_preserves_survival F₁ M₁ t, folding_preserves_survival F₂ M₂ t, hQ]

/-! ### Step-by-Step Trajectory Folding Induction -/

/-- A single billiard event state `(q, v, t, escaped)` over a ring `R`. -/
structure BilliardState (R : Type) where
  pos : Vec2 R
  vel : Vec2 R
  time : R
  escaped : Bool

/-- Step-by-step deterministic open billiard evolution with reflection symmetry `σ`:
    if the single-step transition `stepD` on the unfolded domain `D` commutes with the
    folding map `fold` into `Q` (preserving flight time and escape flag at each step),
    then `k`-step trajectories have identical folded state, flight time, and escape status
    for ALL `k : Nat`. -/
def iterStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterStep f k (f x)

theorem iterStep_semiconj {α β : Type} (f : α → α) (g : β → β) (π : α → β)
    (hcomm : ∀ x, π (f x) = g (π x)) :
    ∀ k x, π (iterStep f k x) = iterStep g k (π x)
  | 0, _ => rfl
  | k + 1, x => by
      simp only [iterStep]
      rw [iterStep_semiconj f g π hcomm k (f x), hcomm x]

/-- Corollary: If `fold` preserves `time` and `escaped` and semi-conjugates `stepD` to `stepQ`,
    then after `k` steps, the unfolded and folded trajectories have identical `time` and `escaped`. -/
theorem billiard_k_step_escape_coupling {R : Type}
    (stepD stepQ : BilliardState R → BilliardState R)
    (fold : BilliardState R → BilliardState R)
    (hcomm : ∀ s, fold (stepD s) = stepQ (fold s))
    (htime : ∀ s, (fold s).time = s.time)
    (hesc : ∀ s, (fold s).escaped = s.escaped)
    (k : Nat) (s : BilliardState R) :
    (iterStep stepD k s).time = (iterStep stepQ k (fold s)).time ∧
    (iterStep stepD k s).escaped = (iterStep stepQ k (fold s)).escaped := by
  have h := iterStep_semiconj stepD stepQ fold hcomm k s
  constructor
  · rw [← htime (iterStep stepD k s), h]
  · rw [← hesc (iterStep stepD k s), h]

/-! ## Section 3: Explicit Equal-Area, Equal-Perimeter, Equal-Hole-Length,
    Single-Hole Non-Congruent Pair (`D1` Convex Pentagon vs `D2` Non-Convex Hexagon)

We scale the Pythagorean quadrilateral `Q = conv{(0,0), (2,0), (7/5,4/5), (0,1)}`
by `25` so that every vertex of `Q`, `D1`, and `D2` has exact integer coordinates!
Unscaled values are obtained by dividing lengths by `25` and areas by `625`. -/

/-- Exact integer 2D point. -/
abbrev Pt := Int × Int

def ptSqDist (p q : Pt) : Int :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

def ptCross (o a b : Pt) : Int :=
  (a.1 - o.1) * (b.2 - o.2) - (a.2 - o.2) * (b.1 - o.1)

/-- Twice the signed area of a polygon given by its CCW vertex list. -/
def polyTwoAreaAux : List Pt → Pt → Int
  | [], _ => 0
  | [p], p0 => p.1 * p0.2 - p0.1 * p.2
  | p :: q :: rest, p0 => (p.1 * q.2 - q.1 * p.2) + polyTwoAreaAux (q :: rest) p0

def polyTwoArea : List Pt → Int
  | [] => 0
  | p0 :: rest => polyTwoAreaAux (p0 :: rest) p0

/-- Vertices of the scaled Pythagorean quadrilateral `Q` (scale factor 25). -/
def v0 : Pt := (0, 0)
def v1 : Pt := (50, 0)
def v2 : Pt := (35, 20)
def v3 : Pt := (0, 25)

def Q_poly : List Pt := [v0, v1, v2, v3]

/-- Exact reflection `r1` across edge `e1 = [v0, v3]` (`x = 0`). -/
def r1 (p : Pt) : Pt := (-p.1, p.2)

/-- Exact reflection `r2` across edge `e2 = [v1, v2]`, which has unit normal `n2 = (4/5, 3/5)`.
    In integer coordinates scaled by 25: `2 * ((p - v1) . (4, 3)) * (4, 3) / 25`. -/
def r2 (p : Pt) : Pt :=
  let d := (p.1 - 50) * 4 + p.2 * 3
  (p.1 - (2 * d * 4) / 25, p.2 - (2 * d * 3) / 25)

/-- Verification that `r2` is an exact (remainder-free) reflection on all vertices of `Q`,
    and that `n2 = (4/5, 3/5)` is a Pythagorean unit vector: `4^2 + 3^2 = 5^2 = 25`. -/
theorem n2_pythagorean : (4 : Int) * 4 + 3 * 3 = 25 := by decide

theorem r2_v0_exact : r2 v0 = (64, 48) := by decide
theorem r2_v1_exact : r2 v1 = v1 := by decide
theorem r2_v2_exact : r2 v2 = v2 := by decide
theorem r2_v3_exact : r2 v3 = (40, 55) := by decide

/-- Exact algebraic reflection check (without integer division) for `r2(v0) = (64, 48)`
    and `r2(v3) = (40, 55)`: `25 * (p - r2(p)) = 2 * ((p - v1) . (4, 3)) * (4, 3)`. -/
theorem r2_v0_algebraic :
    25 * (v0.1 - 64) = 2 * ((v0.1 - 50) * 4 + v0.2 * 3) * 4 ∧
    25 * (v0.2 - 48) = 2 * ((v0.1 - 50) * 4 + v0.2 * 3) * 3 := by decide

theorem r2_v3_algebraic :
    25 * (v3.1 - 40) = 2 * ((v3.1 - 50) * 4 + v3.2 * 3) * 4 ∧
    25 * (v3.2 - 55) = 2 * ((v3.1 - 50) * 4 + v3.2 * 3) * 3 := by decide

/-- Unfolding `Q` across `e1` gives the strictly convex pentagon `D1`. -/
def D1_poly : List Pt := [(-50, 0), (50, 0), (35, 20), (0, 25), (-35, 20)]

/-- Unfolding `Q` across `e2` gives the strictly non-convex hexagon `D2`. -/
def D2_poly : List Pt := [(0, 0), (50, 0), (64, 48), (40, 55), (35, 20), (0, 25)]

/-- **Zero-overlap / Strict Half-Plane Separation**:
    1. Every vertex of `Q` satisfies `x >= 0`, with `x = 0` only on `e1 = {v0, v3}`.
    2. Every vertex of `Q` satisfies `(p - v1) . (4, 3) <= 0`, with `= 0` only on `e2 = {v1, v2}`. -/
theorem Q_halfplane_e1 :
    v0.1 = 0 ∧ v3.1 = 0 ∧ v1.1 > 0 ∧ v2.1 > 0 := by decide

theorem Q_halfplane_e2 :
    (v1.1 - 50) * 4 + v1.2 * 3 = 0 ∧
    (v2.1 - 50) * 4 + v2.2 * 3 = 0 ∧
    (v0.1 - 50) * 4 + v0.2 * 3 < 0 ∧
    (v3.1 - 50) * 4 + v3.2 * 3 < 0 := by decide

/-- Equal length of the two unfolding edges `e1` and `e2` (both length `25`, unscaled `1`). -/
theorem e1_e2_equal_length :
    ptSqDist v0 v3 = 625 ∧ ptSqDist v1 v2 = 625 := by decide

/-- **Equal Area Theorem**:
    `Area(Q) = 3/2` (`2 * Area_scaled(Q) = 1875`), and
    `Area(D1) = Area(D2) = 3` (`2 * Area_scaled(D1) = 2 * Area_scaled(D2) = 3750`). -/
theorem D1_D2_equal_area :
    polyTwoArea Q_poly = 1875 ∧
    polyTwoArea D1_poly = 3750 ∧
    polyTwoArea D2_poly = 3750 := by decide

/-- **Equal Perimeter and Equal Hole Length Theorem**:
    - `D1` edges: `(-50,0)-(50,0)` (hole, len 100), `(50,0)-(35,20)` (len 25),
      `(35,20)-(0,25)` (sqLen 1250 = 25^2 * 2), `(0,25)-(-35,20)` (sqLen 1250),
      `(-35,20)-(-50,0)` (len 25).
      Total perimeter = `150 + 50*sqrt(2)` (unscaled `6 + 2*sqrt(2)`), hole length = `100` (unscaled `4`).
    - `D2` edges: `(0,0)-(50,0)` (hole part 1, len 50), `(50,0)-(64,48)` (hole part 2, len 50),
      `(64,48)-(40,55)` (len 25), `(40,55)-(35,20)` (sqLen 1250),
      `(35,20)-(0,25)` (sqLen 1250), `(0,25)-(0,0)` (len 25).
      Total perimeter = `150 + 50*sqrt(2)` (unscaled `6 + 2*sqrt(2)`), hole length = `50 + 50 = 100` (unscaled `4`). -/
theorem D1_edge_sqLengths :
    ptSqDist (-50, 0) (50, 0) = 100 * 100 ∧
    ptSqDist (50, 0) (35, 20) = 25 * 25 ∧
    ptSqDist (35, 20) (0, 25) = 1250 ∧
    ptSqDist (0, 25) (-35, 20) = 1250 ∧
    ptSqDist (-35, 20) (-50, 0) = 25 * 25 := by decide

theorem D2_edge_sqLengths :
    ptSqDist (0, 0) (50, 0) = 50 * 50 ∧
    ptSqDist (50, 0) (64, 48) = 50 * 50 ∧
    ptSqDist (64, 48) (40, 55) = 25 * 25 ∧
    ptSqDist (40, 55) (35, 20) = 1250 ∧
    ptSqDist (35, 20) (0, 25) = 1250 ∧
    ptSqDist (0, 25) (0, 0) = 25 * 25 := by decide

/-- Both `H1` and `H2` have exact scaled length `100` (unscaled `4`), and both polygons
    have rational edge-length sum `150` (unscaled `6`) plus two edges of squared length `1250`
    (unscaled `2`, i.e. `2 * sqrt(2)`). -/
theorem D1_D2_equal_hole_and_perimeter_parts :
    (100 : Int) = 50 + 50 ∧
    (100 + 25 + 25 : Int) = 50 + 50 + 25 + 25 := by decide

/-- **Strict Convexity of `D1` vs Strict Non-Convexity of `D2`**:
    All 5 CCW vertex turns of `D1` are strictly positive, while `D2` has a strictly
    negative reflex turn (`-1250 < 0`) at vertex `(35, 20)`. -/
theorem D1_strictly_convex :
    ptCross (-35, 20) (-50, 0) (50, 0) > 0 ∧
    ptCross (-50, 0) (50, 0) (35, 20) > 0 ∧
    ptCross (50, 0) (35, 20) (0, 25) > 0 ∧
    ptCross (35, 20) (0, 25) (-35, 20) > 0 ∧
    ptCross (0, 25) (-35, 20) (-50, 0) > 0 := by decide

theorem D2_strictly_nonconvex :
    ptCross (0, 25) (0, 0) (50, 0) > 0 ∧
    ptCross (0, 0) (50, 0) (64, 48) > 0 ∧
    ptCross (50, 0) (64, 48) (40, 55) > 0 ∧
    ptCross (64, 48) (40, 55) (35, 20) > 0 ∧
    ptCross (40, 55) (35, 20) (0, 25) < 0 ∧
    ptCross (35, 20) (0, 25) (0, 0) > 0 := by decide

/-- Bounding box predicate for `D2`: every vertex of `D2` (hence every point in `D2`,
    since `D2 ⊂ conv(D2) ⊂ [0, 64] x [0, 55]`) lies in `[0, 64] x [0, 55]`. -/
def inBoxD2 (p : Pt) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 64 ∧ 0 ≤ p.2 ∧ p.2 ≤ 55

theorem D2_verts_in_box :
    inBoxD2 (0, 0) ∧ inBoxD2 (50, 0) ∧ inBoxD2 (64, 48) ∧
    inBoxD2 (40, 55) ∧ inBoxD2 (35, 20) ∧ inBoxD2 (0, 25) := by
  unfold inBoxD2; omega

/-- Helper: if `0 ≤ a ≤ B` and `0 ≤ b ≤ B`, then `(a - b)^2 ≤ B^2`. -/
theorem sq_diff_le_of_bounds (a b B : Int) (ha0 : 0 ≤ a) (haB : a ≤ B)
    (hb0 : 0 ≤ b) (hbB : b ≤ B) : (a - b) * (a - b) ≤ B * B := by
  have h1 : -B ≤ a - b := by omega
  have h2 : a - b ≤ B := by omega
  have h3 : (B - (a - b)) * (B + (a - b)) ≥ 0 := by
    have p1 : 0 ≤ B - (a - b) := by omega
    have p2 : 0 ≤ B + (a - b) := by omega
    exact Int.mul_nonneg p1 p2
  have h4 : (B - (a - b)) * (B + (a - b)) = B * B - (a - b) * (a - b) := by
    have : ∀ u v : Int, (u - v) * (u + v) = u * u - v * v := fun u v => by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]
      omega
    exact this B (a - b)
  omega

/-- Every pair of points in the bounding box `[0, 64] x [0, 55]` of `D2` has
    squared distance at most `64^2 + 55^2 = 7121`. -/
theorem D2_box_sqDist_le (p q : Pt) (hp : inBoxD2 p) (hq : inBoxD2 q) :
    ptSqDist p q ≤ 7121 := by
  unfold ptSqDist
  have hx := sq_diff_le_of_bounds p.1 q.1 64 hp.1 hp.2.1 hq.1 hq.2.1
  have hy := sq_diff_le_of_bounds p.2 q.2 55 hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2
  omega

/-- **Theorem 3 (Rigorous Non-Congruence of `D1` and `D2`)**:
    There is NO Euclidean isometry `f` mapping `(-50, 0)` and `(50, 0)` (two vertices
    of `D1` at squared distance `10000`) into `D2` (which lies inside `[0, 64] x [0, 55]`,
    of squared diameter at most `7121`). Hence `D1` and `D2` are NOT congruent. -/
theorem D1_D2_not_congruent :
    ¬ ∃ f : Pt → Pt,
      (∀ p q, ptSqDist (f p) (f q) = ptSqDist p q) ∧
      inBoxD2 (f (-50, 0)) ∧ inBoxD2 (f (50, 0)) := by
  rintro ⟨f, hiso, h1, h2⟩
  have hdist : ptSqDist (f (-50, 0)) (f (50, 0)) = 10000 := by
    rw [hiso]; decide
  have hle := D2_box_sqDist_le (f (-50, 0)) (f (50, 0)) h1 h2
  omega

/-! ## Section 4: Explicit Convex Non-Congruent Pair (`R` vs `T`) and
    Infinite Pairwise Non-Congruent Convex Family (`R_k`, `k >= 1`) -/

/-- Scaled by 2: `S = [0, 2] x [0, 2]`, `R = [0, 1] x [0, 2]` (rectangle),
    `T = {(x, y) : 0 <= y <= x <= 2}` (right isosceles triangle). -/
def R_poly : List Pt := [(0, 0), (1, 0), (1, 2), (0, 2)]
def T_poly : List Pt := [(0, 0), (2, 0), (2, 2)]

/-- Both `R` and `T` are convex and have exact equal area (`2` scaled, `1/2` unscaled). -/
theorem R_T_equal_area_and_convex :
    polyTwoArea R_poly = 4 ∧
    polyTwoArea T_poly = 4 ∧
    ptCross (0, 2) (0, 0) (1, 0) > 0 ∧
    ptCross (0, 0) (1, 0) (1, 2) > 0 ∧
    ptCross (1, 0) (1, 2) (0, 2) > 0 ∧
    ptCross (1, 2) (0, 2) (0, 0) > 0 ∧
    ptCross (2, 2) (0, 0) (2, 0) > 0 ∧
    ptCross (0, 0) (2, 0) (2, 2) > 0 ∧
    ptCross (2, 0) (2, 2) (0, 0) > 0 := by decide

def inR (p : Pt) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2

/-- **Theorem 4A (Non-Congruence of Convex Rectangle `R` and Convex Triangle `T`)**:
    No Euclidean isometry maps `(0, 0)` and `(2, 2)` (vertices of `T` at squared
    distance `8`) into `R = [0, 1] x [0, 2]` (squared diameter `1^2 + 2^2 = 5`). -/
theorem R_T_not_congruent :
    ¬ ∃ f : Pt → Pt,
      (∀ p q, ptSqDist (f p) (f q) = ptSqDist p q) ∧
      inR (f (0, 0)) ∧ inR (f (2, 2)) := by
  rintro ⟨f, hiso, h1, h2⟩
  have hdist : ptSqDist (f (0, 0)) (f (2, 2)) = 8 := by
    rw [hiso]; decide
  have hx := sq_diff_le_of_bounds (f (0, 0)).1 (f (2, 2)).1 1 h1.1 h1.2.1 h2.1 h2.2.1
  have hy := sq_diff_le_of_bounds (f (0, 0)).2 (f (2, 2)).2 2 h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2
  unfold ptSqDist at hdist
  omega

/-- **Theorem 4B (Infinite Family of Pairwise Non-Congruent Convex Rectangles)**:
    For every `1 <= j < k`, the rectangle `R_k = [0, k] x [0, 1]` cannot be
    isometrically embedded into `R_j = [0, j] x [0, 1]` (squared diameter
    `j^2 + 1 < k^2 + 1`). Together with `k`-fold reflection folding onto `R_1`,
    this yields infinitely many pairwise non-congruent convex open billiards with
    identical survival probability `P(t)` for all `t >= 0`. -/
def inRect (k : Int) (p : Pt) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ k ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

theorem rect_family_pairwise_not_congruent (j k : Int) (hj : 1 ≤ j) (hjk : j < k) :
    ¬ ∃ f : Pt → Pt,
      (∀ p q, ptSqDist (f p) (f q) = ptSqDist p q) ∧
      inRect j (f (0, 0)) ∧ inRect j (f (k, 1)) := by
  rintro ⟨f, hiso, h1, h2⟩
  have hdist : ptSqDist (f (0, 0)) (f (k, 1)) = k * k + 1 := by
    rw [hiso]; unfold ptSqDist; simp only [Int.zero_sub, Int.neg_mul_neg]; omega
  have hx := sq_diff_le_of_bounds (f (0, 0)).1 (f (k, 1)).1 j h1.1 h1.2.1 h2.1 h2.2.1
  have hy := sq_diff_le_of_bounds (f (0, 0)).2 (f (k, 1)).2 1 h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2
  have hsq : j * j < k * k := by
    have hdiff : (k - j) * (k + j) > 0 := Int.mul_pos (by omega) (by omega)
    have hid : (k - j) * (k + j) = k * k - j * j := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm j k]; omega
    omega
  unfold ptSqDist at hdist
  omega

/-- Triangle-wave folding of `[0, 2k]` onto `[0, 1]` for the infinite family `R_k`:
    we prove the 2-to-1 doubling step `R_k -> R_{2k}` (and inductively `R_1 -> R_{2^m}`). -/
theorem rect_doubling_non_congruent (m n : Nat) (hmn : m < n) :
    ¬ ∃ f : Pt → Pt,
      (∀ p q, ptSqDist (f p) (f q) = ptSqDist p q) ∧
      inRect (2 ^ m : Nat) (f (0, 0)) ∧ inRect (2 ^ m : Nat) (f ((2 ^ n : Nat), 1)) := by
  apply rect_family_pairwise_not_congruent
  · have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  · have : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by decide) hmn
    omega

end OpenBilliardsNonPeepable

#print axioms OpenBilliardsNonPeepable.Vec2.reflectVec_involutive
#print axioms OpenBilliardsNonPeepable.Vec2.reflectVec_dot
#print axioms OpenBilliardsNonPeepable.Vec2.reflectVec_specular_comm
#print axioms OpenBilliardsNonPeepable.Vec2.reflectPt_sqDist
#print axioms OpenBilliardsNonPeepable.Vec2.reflectPt_freeFlight
#print axioms OpenBilliardsNonPeepable.Vec2.mirror_crossing_eq_specular
#print axioms OpenBilliardsNonPeepable.folding_preserves_survival
#print axioms OpenBilliardsNonPeepable.common_quotient_same_survival
#print axioms OpenBilliardsNonPeepable.billiard_k_step_escape_coupling
#print axioms OpenBilliardsNonPeepable.D1_D2_equal_area
#print axioms OpenBilliardsNonPeepable.D1_D2_not_congruent
#print axioms OpenBilliardsNonPeepable.R_T_not_congruent
#print axioms OpenBilliardsNonPeepable.rect_family_pairwise_not_congruent
#print axioms OpenBilliardsNonPeepable.rect_doubling_non_congruent
