import Mathlib

/-!
# FORM-21140: Slaney's open questions on distributivity and fusion in positive logics (Fitelson, 2016)

Source: B. Fitelson, "Solutions to Some Open Problems from Slaney", Australasian Journal of Logic 13(4)
(2016), Article no. 1, DOI 10.26686/ajl.v13i4.3923.  The paper's four theorems are derivability claims in
Hilbert-style implicational / positive logics, proved there by automated reasoning (Otter proofs given in
the paper's appendix).  This file defines the logics and re-checks the four appendix derivations
line by line (each Otter line `hyper,N,a,b` is one application of detachment `det`, or of a residuation rule).

Formulas are built from propositional atoms with `imp` (→), `conj` (∧), `disj` (∨) and fusion `fus` (∘).
Axiom constructors are schemata (all instances are provable).  The axiom `axL` is the Łukasiewicz-type
axiom ((A → B) → B) → ((B → A) → A), exactly as in the Otter input of the paper's appendix.
-/

set_option linter.unusedVariables false

namespace Form21140

inductive Fm : Type
  | atom : Nat → Fm
  | imp : Fm → Fm → Fm
  | conj : Fm → Fm → Fm
  | disj : Fm → Fm → Fm
  | fus : Fm → Fm → Fm

open Fm

/-- `TW⁺[AxŁ, AxTO]`: axioms AxB, AxI, AxB', AxŁ, AxTO and the ∧/∨ axioms; rules Det and Adj.
With `R := True` the residuation rules (Resid) for fusion are added; with `R := False` they are absent. -/
inductive TWplus (R : Prop) : Fm → Prop
  | axB {A B C : Fm} : TWplus R (imp (imp B C) (imp (imp A B) (imp A C)))
  | axI {A : Fm} : TWplus R (imp A A)
  | axBp {A B C : Fm} : TWplus R (imp (imp A B) (imp (imp B C) (imp A C)))
  | axL {X Y : Fm} : TWplus R (imp (imp (imp X Y) Y) (imp (imp Y X) X))
  | axTO {X Y : Fm} : TWplus R (imp (imp (imp X Y) (imp Y X)) (imp Y X))
  | andE1 {A B : Fm} : TWplus R (imp (conj A B) A)
  | andE2 {A B : Fm} : TWplus R (imp (conj A B) B)
  | andI {A B C : Fm} : TWplus R (imp (conj (imp A B) (imp A C)) (imp A (conj B C)))
  | orI1 {A B : Fm} : TWplus R (imp A (disj A B))
  | orI2 {A B : Fm} : TWplus R (imp B (disj A B))
  | orE {A B C : Fm} : TWplus R (imp (conj (imp A C) (imp B C)) (imp (disj A B) C))
  | det {A B : Fm} : TWplus R (imp A B) → TWplus R A → TWplus R B
  | adj {A B : Fm} : TWplus R A → TWplus R B → TWplus R (conj A B)
  | resid1 (h : R) {A B C : Fm} : TWplus R (imp (fus A B) C) → TWplus R (imp A (imp B C))
  | resid2 (h : R) {A B C : Fm} : TWplus R (imp A (imp B C)) → TWplus R (imp (fus A B) C)

/-- `BCK→[AxŁ]`: axioms AxK, AxB, AxC, AxŁ and rule Det (plus Resid when `R := True`). -/
inductive BCKL (R : Prop) : Fm → Prop
  | axK {A B : Fm} : BCKL R (imp A (imp B A))
  | axB {A B C : Fm} : BCKL R (imp (imp B C) (imp (imp A B) (imp A C)))
  | axC {A B C : Fm} : BCKL R (imp (imp A (imp B C)) (imp B (imp A C)))
  | axL {X Y : Fm} : BCKL R (imp (imp (imp X Y) Y) (imp (imp Y X) X))
  | det {A B : Fm} : BCKL R (imp A B) → BCKL R A → BCKL R B
  | resid1 (h : R) {A B C : Fm} : BCKL R (imp (fus A B) C) → BCKL R (imp A (imp B C))
  | resid2 (h : R) {A B C : Fm} : BCKL R (imp A (imp B C)) → BCKL R (imp (fus A B) C)

/-- `TW→[AxŁ]`: axioms AxB, AxI, AxB', AxŁ and rule Det (plus Resid when `R := True`). -/
inductive TWimp (R : Prop) : Fm → Prop
  | axB {A B C : Fm} : TWimp R (imp (imp B C) (imp (imp A B) (imp A C)))
  | axI {A : Fm} : TWimp R (imp A A)
  | axBp {A B C : Fm} : TWimp R (imp (imp A B) (imp (imp B C) (imp A C)))
  | axL {X Y : Fm} : TWimp R (imp (imp (imp X Y) Y) (imp (imp Y X) X))
  | det {A B : Fm} : TWimp R (imp A B) → TWimp R A → TWimp R B
  | resid1 (h : R) {A B C : Fm} : TWimp R (imp (fus A B) C) → TWimp R (imp A (imp B C))
  | resid2 (h : R) {A B C : Fm} : TWimp R (imp A (imp B C)) → TWimp R (imp (fus A B) C)

/-! ### Appendix, Otter proof of Theorem 1 (lines 38-86): (IO) in TW⁺[AxŁ, AxTO] (no residuation used) -/

namespace T1

open TWplus

variable {R : Prop}

theorem l40 {A B C : Fm} : TWplus R (imp (imp A B) (imp (imp B C) (imp A C))) :=
  axBp

theorem l41 {X Y : Fm} : TWplus R (imp (imp (imp X Y) Y) (imp (imp Y X) X)) :=
  axL

theorem l42 {X Y : Fm} : TWplus R (imp (imp (imp X Y) (imp Y X)) (imp Y X)) :=
  axTO

theorem l43 {X Y : Fm} : TWplus R (imp X (disj X Y)) :=
  orI1

theorem l44 {X Y : Fm} : TWplus R (imp Y (disj X Y)) :=
  orI2

theorem l51 {A B C D : Fm} : TWplus R (imp (imp (imp (imp A B) (imp C B)) D) (imp (imp C A) D)) :=
  det (l40) (l40)

theorem l52 {A B C : Fm} : TWplus R (imp (imp (imp (imp A B) B) C) (imp (imp (imp B A) A) C)) :=
  det (l40) (l41)

theorem l53 {A B C : Fm} : TWplus R (imp (imp (imp A B) C) (imp (imp (imp B A) (imp A B)) C)) :=
  det (l40) (l42)

theorem l54 {A B C : Fm} : TWplus R (imp (imp (disj A B) C) (imp A C)) :=
  det (l40) (l43)

theorem l55 {A B C : Fm} : TWplus R (imp (imp (disj A B) C) (imp B C)) :=
  det (l40) (l44)

theorem l56 {A B C D : Fm} : TWplus R (imp (imp A (imp B C)) (imp (imp D B) (imp A (imp D C)))) :=
  det (l51) (l51)

theorem l57 {A : Fm} : TWplus R (imp (imp A A) (imp A A)) :=
  det (l51) (l42)

theorem l58 {A B C : Fm} : TWplus R (imp (imp A (imp B C)) (imp (imp (imp C B) B) (imp A C))) :=
  det (l51) (l52)

theorem l59 {A B : Fm} : TWplus R (imp (imp (imp A B) B) (imp (imp (imp A B) (imp B A)) A)) :=
  det (l52) (l53)

theorem l60 {A B C D : Fm} : TWplus R (imp (imp (imp A B) C) (imp (imp (disj A D) B) C)) :=
  det (l40) (l54)

theorem l61 {A B C D : Fm} : TWplus R (imp (imp A B) (imp (imp C A) (imp (imp B D) (imp C D)))) :=
  det (l51) (l56)

theorem l62 {A B C D : Fm} : TWplus R (imp (imp A (imp (imp B C) C)) (imp (imp (imp (imp C B) B) D) (imp A D))) :=
  det (l56) (l52)

theorem l63 {A : Fm} : TWplus R (imp A A) :=
  det (l42) (l57)

theorem l64 {A B C : Fm} : TWplus R (imp (imp A B) (imp (imp (imp C A) A) (imp (imp B C) C))) :=
  det (l51) (l58)

theorem l65 {A B C D : Fm} : TWplus R (imp (imp (imp (imp A (imp B C)) (imp B D)) (imp B D)) (imp (imp A (imp D C)) (imp A (imp B C)))) :=
  det (l58) (l56)

theorem l66 {A B C : Fm} : TWplus R (imp (imp A (imp (imp B C) (imp C B))) (imp (imp (imp B C) C) (imp A B))) :=
  det (l56) (l59)

theorem l67 {A B C D : Fm} : TWplus R (imp (imp (imp (imp A (disj B C)) (disj B C)) D) (imp (imp (imp B A) A) D)) :=
  det (l62) (l60)

theorem l68 {A B C D : Fm} : TWplus R (imp (imp (imp (imp (imp A (imp B C)) B) B) D) (imp (imp A (imp (imp A (imp B C)) C)) D)) :=
  det (l62) (l56)

theorem l69 {A B C D : Fm} : TWplus R (imp (imp A (imp (imp B C) C)) (imp (imp C D) (imp A (imp (imp D B) B)))) :=
  det (l56) (l64)

theorem l70 {A B C D : Fm} : TWplus R (imp (imp (imp A (imp (disj B C) D)) (imp (disj B C) D)) (imp (imp (imp C D) A) A)) :=
  det (l64) (l55)

theorem l71 {A B C D : Fm} : TWplus R (imp (imp A (imp (imp B C) C)) (imp (imp D (imp (imp B C) (imp C B))) (imp A (imp D B)))) :=
  det (l56) (l66)

theorem l72 {A B C : Fm} : TWplus R (imp (imp A (imp (imp A (imp B C)) C)) (imp (imp (imp A (imp B C)) B) B)) :=
  det (l68) (l63)

theorem l73 {A B C D : Fm} : TWplus R (imp (imp (imp A B) C) (imp (imp D (imp (imp A B) (imp B A))) (imp (imp C B) (imp D A)))) :=
  det (l51) (l71)

theorem l74 {A : Fm} : TWplus R (imp (imp (imp A (imp A A)) A) A) :=
  det (l42) (l72)

theorem l75 {A B C : Fm} : TWplus R (imp (imp (imp (imp A B) (imp B A)) C) (imp (imp (imp A B) A) (imp (imp C B) B))) :=
  det (l69) (l73)

theorem l76 {A B C : Fm} : TWplus R (imp (imp A (imp (imp B (imp B B)) B)) (imp (imp B C) (imp A C))) :=
  det (l61) (l74)

theorem l77 {A B : Fm} : TWplus R (imp (imp (imp A B) A) (imp (imp (imp B A) B) B)) :=
  det (l75) (l42)

theorem l78 {A B C D : Fm} : TWplus R (imp (imp (imp (imp A B) (imp C B)) D) (imp (imp C (imp (imp A (imp A A)) A)) D)) :=
  det (l40) (l76)

theorem l79 {A B : Fm} : TWplus R (imp (imp A (imp A B)) (imp (imp (imp B (imp A B)) B) B)) :=
  det (l51) (l77)

theorem l80 {A : Fm} : TWplus R (imp (imp A (imp (imp A (imp A A)) A)) (imp A A)) :=
  det (l78) (l42)

theorem l81 {A B : Fm} : TWplus R (imp (imp (imp A (imp (imp A (imp B A)) A)) (imp (imp A (imp B A)) A)) (imp (imp B (imp B A)) A)) :=
  det (l58) (l79)

theorem l82 {A : Fm} : TWplus R (imp (imp A (imp A A)) (imp A (imp (imp A (imp A A)) A))) :=
  det (l65) (l81)

theorem l83 {A B : Fm} : TWplus R (imp (imp (imp A (imp (imp A (imp A A)) A)) B) (imp (imp A (imp A A)) B)) :=
  det (l40) (l82)

theorem l84 {A : Fm} : TWplus R (imp (imp A (imp A A)) (imp A A)) :=
  det (l83) (l80)

theorem l85 {A B : Fm} : TWplus R (imp (imp (imp A (disj B A)) (disj B A)) (disj B A)) :=
  det (l70) (l84)

theorem l86 {A B : Fm} : TWplus R (imp (imp (imp A B) B) (disj A B)) :=
  det (l67) (l85)

end T1

/-! ### Appendix, Otter proof of Theorem 2 (lines 75-177): AxK and AxC in TW⁺[AxŁ, AxTO] + Resid -/

namespace T2

open TWplus

variable {R : Prop}

theorem l79 (hR : R) {A B C : Fm} : TWplus R (imp (imp A B) (imp (imp B C) (imp A C))) :=
  axBp

theorem l80 (hR : R) {X Y : Fm} : TWplus R (imp (imp (imp X Y) Y) (imp (imp Y X) X)) :=
  axL

theorem l81 (hR : R) {X Y : Fm} : TWplus R (imp (imp (imp X Y) (imp Y X)) (imp Y X)) :=
  axTO

theorem l88 (hR : R) {A B C : Fm} : TWplus R (imp (fus (imp A B) (imp B C)) (imp A C)) :=
  resid2 hR (l79 hR)

theorem l89 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp (imp A B) (imp C B)) D) (imp (imp C A) D)) :=
  det (l79 hR) (l79 hR)

theorem l90 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp (imp A B) B) C) (imp (imp (imp B A) A) C)) :=
  det (l79 hR) (l80 hR)

theorem l91 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp A B) C) (imp (imp (imp B A) (imp A B)) C)) :=
  det (l79 hR) (l81 hR)

theorem l92 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp A B) C) (imp (fus (imp A D) (imp D B)) C)) :=
  det (l79 hR) (l88 hR)

theorem l93 (hR : R) {A B C D : Fm} : TWplus R (imp (imp A (imp B C)) (imp (imp D B) (imp A (imp D C)))) :=
  det (l89 hR) (l89 hR)

theorem l94 (hR : R) {A : Fm} : TWplus R (imp (imp A A) (imp A A)) :=
  det (l89 hR) (l81 hR)

theorem l95 (hR : R) {A B C : Fm} : TWplus R (imp (imp A (imp B C)) (imp (imp (imp C B) B) (imp A C))) :=
  det (l89 hR) (l90 hR)

theorem l96 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp (imp (imp A B) B) C) D) (imp (imp (imp (imp B A) A) C) D)) :=
  det (l79 hR) (l90 hR)

theorem l97 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp (imp A B) (imp C B)) (imp C B)) (imp (imp A C) (imp A B))) :=
  det (l90 hR) (l89 hR)

theorem l98 (hR : R) {A B C : Fm} : TWplus R (imp (imp A B) (imp (imp (imp C B) (imp B C)) (imp A C))) :=
  det (l89 hR) (l91 hR)

theorem l99 (hR : R) {A B C : Fm} : TWplus R (imp (fus (imp (imp A B) C) (imp C (imp B A))) (imp B A)) :=
  det (l92 hR) (l81 hR)

theorem l100 (hR : R) {A B C : Fm} : TWplus R (imp (fus (imp (imp A B) C) (imp C B)) (imp (imp B A) A)) :=
  det (l92 hR) (l80 hR)

theorem l101 (hR : R) {A B C D : Fm} : TWplus R (imp (imp A (imp (imp B C) (imp C B))) (imp (imp (imp C B) D) (imp A D))) :=
  det (l93 hR) (l91 hR)

theorem l102 (hR : R) {A B C D : Fm} : TWplus R (imp (imp A (imp (imp B C) C)) (imp (imp (imp (imp C B) B) D) (imp A D))) :=
  det (l93 hR) (l90 hR)

theorem l103 (hR : R) {A : Fm} : TWplus R (imp A A) :=
  det (l81 hR) (l94 hR)

theorem l104 (hR : R) {A B C D : Fm} : TWplus R (imp (imp A (imp (imp B C) C)) (imp (imp D (imp C B)) (imp A (imp D B)))) :=
  det (l93 hR) (l95 hR)

theorem l105 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp (imp (imp A B) B) (imp C A)) D) (imp (imp C (imp B A)) D)) :=
  det (l79 hR) (l95 hR)

theorem l106 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp (imp A (imp B C)) (imp B D)) (imp B D)) (imp (imp A (imp D C)) (imp A (imp B C)))) :=
  det (l95 hR) (l93 hR)

theorem l107 (hR : R) {A B C D : Fm} : TWplus R (imp (imp A (imp (imp B C) (imp C B))) (imp (imp D C) (imp A (imp D B)))) :=
  det (l93 hR) (l98 hR)

theorem l108 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp (imp (imp A B) (imp B A)) (imp C A)) D) (imp (imp C B) D)) :=
  det (l79 hR) (l98 hR)

theorem l109 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp A B) C) (imp (imp C (imp B A)) (imp B A))) :=
  resid1 hR (l99 hR)

theorem l110 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp A B) C) (imp (imp C B) (imp (imp B A) A))) :=
  resid1 hR (l100 hR)

theorem l111 (hR : R) {A B : Fm} : TWplus R (imp A (imp B (fus A B))) :=
  resid1 hR (l103 hR)

theorem l112 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp (imp (imp A B) B) C) (imp C (imp (imp A B) B))) (imp (imp D (imp B A)) (imp C (imp D A)))) :=
  det (l91 hR) (l104 hR)

theorem l113 (hR : R) {A B : Fm} : TWplus R (imp (imp A (imp (imp A B) B)) (imp (imp B (imp B B)) (imp B (imp A B)))) :=
  det (l105 hR) (l106 hR)

theorem l114 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp (imp (imp A B) C) C) D) (imp (imp (imp B A) C) D)) :=
  det (l102 hR) (l109 hR)

theorem l115 (hR : R) {A B : Fm} : TWplus R (imp (imp (imp A B) B) (imp (imp A (imp A B)) (imp A B))) :=
  det (l90 hR) (l109 hR)

theorem l116 (hR : R) {A B C : Fm} : TWplus R (imp (imp A B) (imp (imp (imp A C) (imp C B)) (imp C B))) :=
  det (l89 hR) (l109 hR)

theorem l117 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp (imp A B) (imp C B)) A) (imp (imp A C) C)) :=
  det (l110 hR) (l79 hR)

theorem l118 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp A (fus B A)) C) (imp B C)) :=
  det (l79 hR) (l111 hR)

theorem l119 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp (imp A B) (imp B A)) (imp C B)) (imp (imp C A) (imp C B))) :=
  det (l114 hR) (l108 hR)

theorem l120 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp A B) (imp C A)) (imp (imp B C) (imp B A))) :=
  det (l114 hR) (l97 hR)

theorem l121 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp (imp (imp A B) A) A) C) (imp (imp (imp A B) B) C)) :=
  det (l102 hR) (l115 hR)

theorem l122 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp (imp (imp A B) (imp C A)) (imp C A)) D) (imp (imp C B) D)) :=
  det (l102 hR) (l116 hR)

theorem l123 (hR : R) {A B C : Fm} : TWplus R (imp A (imp (imp (fus A B) C) (imp B C))) :=
  det (l118 hR) (l79 hR)

theorem l124 (hR : R) {A B : Fm} : TWplus R (imp (imp A B) (imp (imp A B) (imp A B))) :=
  det (l108 hR) (l119 hR)

theorem l125 (hR : R) {A B : Fm} : TWplus R (imp (imp A B) (imp (imp B A) (imp B B))) :=
  det (l89 hR) (l120 hR)

theorem l126 (hR : R) {A B : Fm} : TWplus R (imp (imp A (imp A (imp B B))) (imp A (imp B B))) :=
  det (l120 hR) (l109 hR)

theorem l127 (hR : R) {A B : Fm} : TWplus R (imp (imp (imp (imp A B) B) B) (imp (imp (imp A B) A) A)) :=
  det (l121 hR) (l117 hR)

theorem l128 (hR : R) {A B C : Fm} : TWplus R (imp (imp A (imp B C)) (imp (imp B C) (imp A (imp B C)))) :=
  det (l93 hR) (l124 hR)

theorem l129 (hR : R) {A B : Fm} : TWplus R (imp (imp (imp A B) B) (imp (imp A (imp B A)) (imp A A))) :=
  det (l90 hR) (l125 hR)

theorem l130 (hR : R) {A B : Fm} : TWplus R (imp (imp A (imp A B)) (imp (imp (imp B (imp A B)) B) B)) :=
  det (l122 hR) (l127 hR)

theorem l131 (hR : R) {A B : Fm} : TWplus R (imp (imp A (imp (imp A B) B)) (imp (imp (imp B (imp A B)) B) B)) :=
  det (l105 hR) (l127 hR)

theorem l132 (hR : R) {A B : Fm} : TWplus R (imp (imp (imp (imp A B) B) A) (imp (imp (imp B A) B) B)) :=
  det (l96 hR) (l127 hR)

theorem l133 (hR : R) {A B C : Fm} : TWplus R (imp (imp A B) (imp (imp A C) (imp (imp B C) (imp A C)))) :=
  det (l89 hR) (l128 hR)

theorem l134 (hR : R) {A B : Fm} : TWplus R (imp (imp A (imp (imp A (imp B B)) A)) (imp A A)) :=
  det (l129 hR) (l126 hR)

theorem l135 (hR : R) {A : Fm} : TWplus R (imp (imp (imp A (imp (imp A (imp A A)) A)) A) A) :=
  det (l131 hR) (l130 hR)

theorem l136 (hR : R) {A B C : Fm} : TWplus R (imp (imp A (imp (imp B C) B)) (imp (imp (imp (imp C B) B) C) (imp A B))) :=
  det (l93 hR) (l132 hR)

theorem l137 (hR : R) {A B C : Fm} : TWplus R (imp A (imp (imp B C) (imp (imp (fus A B) C) (imp B C)))) :=
  det (l118 hR) (l133 hR)

theorem l138 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (fus (imp (imp A (imp (imp A (imp B B)) A)) (imp A A)) C) D) (imp C D)) :=
  det (l123 hR) (l134 hR)

theorem l139 (hR : R) {A B : Fm} : TWplus R (imp (fus (imp (imp A (imp (imp A (imp A A)) A)) B) (imp B A)) A) :=
  det (l92 hR) (l135 hR)

theorem l140 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp (imp A B) B) A) (imp (fus (imp (imp B A) C) (imp C B)) B)) :=
  det (l136 hR) (l88 hR)

theorem l141 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp (imp A B) (imp (imp (fus C A) B) (imp A B))) D) (imp C D)) :=
  det (l79 hR) (l137 hR)

theorem l142 (hR : R) {A : Fm} : TWplus R (imp (imp (imp A A) A) A) :=
  det (l138 hR) (l139 hR)

theorem l143 (hR : R) {A B : Fm} : TWplus R (imp (fus (imp (imp A A) B) (imp B A)) A) :=
  det (l140 hR) (l142 hR)

theorem l144 (hR : R) {A B : Fm} : TWplus R (imp (imp (imp A A) B) (imp (imp B A) A)) :=
  resid1 hR (l143 hR)

theorem l145 (hR : R) {A B C : Fm} : TWplus R (imp (imp A (imp B C)) (imp (imp (imp C C) B) (imp A C))) :=
  det (l93 hR) (l144 hR)

theorem l146 (hR : R) {A B : Fm} : TWplus R (imp (imp A B) (imp (imp (imp A B) B) B)) :=
  det (l89 hR) (l144 hR)

theorem l147 (hR : R) {A B C D : Fm} : TWplus R (imp (imp A (imp (imp B B) C)) (imp (imp D (imp C B)) (imp A (imp D B)))) :=
  det (l93 hR) (l145 hR)

theorem l148 (hR : R) {A B : Fm} : TWplus R (imp (imp (imp A A) (imp (imp B A) A)) (imp (imp B A) A)) :=
  det (l145 hR) (l146 hR)

theorem l149 (hR : R) {A B : Fm} : TWplus R (imp (imp A (imp B A)) (imp A A)) :=
  det (l97 hR) (l148 hR)

theorem l150 (hR : R) {A B C : Fm} : TWplus R (imp A (imp (imp B C) (imp B C))) :=
  det (l141 hR) (l149 hR)

theorem l152 (hR : R) {A B C : Fm} : TWplus R (imp (imp A B) (imp C (imp A B))) :=
  det (l107 hR) (l150 hR)

theorem l153 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp A A) B) (imp C B)) :=
  det (l101 hR) (l150 hR)

theorem l155 (hR : R) {A B C D : Fm} : TWplus R (imp (imp A (imp (imp B C) D)) (imp (imp B C) (imp A D))) :=
  det (l147 hR) (l152 hR)

theorem l157 (hR : R) {A B C D : Fm} : TWplus R (imp (imp (imp A (imp B C)) D) (imp (imp B C) D)) :=
  det (l79 hR) (l152 hR)

theorem l160 (hR : R) {A B C : Fm} : TWplus R (imp A (imp B (imp C C))) :=
  det (l153 hR) (l153 hR)

theorem l163 (hR : R) {A B C : Fm} : TWplus R (imp (imp (imp A B) B) (imp (imp C (imp B A)) (imp C A))) :=
  det (l155 hR) (l95 hR)

theorem l170 (hR : R) {A B C D : Fm} : TWplus R (imp (imp A (imp (imp B (imp C C)) D)) (imp A D)) :=
  det (l163 hR) (l160 hR)

theorem l173 (hR : R) {A B : Fm} : TWplus R (imp (imp A (imp (imp A B) B)) (imp B (imp A B))) :=
  det (l170 hR) (l113 hR)

theorem l174 (hR : R) {A B : Fm} : TWplus R (imp (imp (imp A B) B) (imp B (imp A B))) :=
  det (l157 hR) (l173 hR)

theorem l176 (hR : R) {A B C : Fm} : TWplus R (imp (imp A (imp B C)) (imp B (imp A C))) :=
  det (l112 hR) (l174 hR)

theorem l177 (hR : R) {A B : Fm} : TWplus R (imp A (imp B A)) :=
  det (l81 hR) (l174 hR)

end T2

/-! ### Appendix, Otter proof of Theorem 3 (lines 29-65): AxTO in BCK→[AxŁ] + Resid -/

namespace T3

open BCKL

variable {R : Prop}

theorem l33 (hR : R) {A B C : Fm} : BCKL R (imp (imp A B) (imp (imp B C) (imp A C))) :=
  det axC axB

theorem l34 (hR : R) {A B : Fm} : BCKL R (imp (imp (imp A B) B) (imp (imp B A) A)) :=
  axL

theorem l35 (hR : R) {A B C : Fm} : BCKL R (imp (imp A (imp B C)) (imp B (imp A C))) :=
  axC

theorem l36 (hR : R) {A B C D : Fm} : BCKL R (imp (imp (imp (imp A B) (imp C B)) D) (imp (imp C A) D)) :=
  det (l33 hR) (l33 hR)

theorem l37 (hR : R) {A B C : Fm} : BCKL R (imp A (imp (imp B (imp A C)) (imp B C))) :=
  det (l35 hR) (l35 hR)

theorem l38 (hR : R) {A B C D : Fm} : BCKL R (imp (imp (imp A (imp B C)) D) (imp (imp B (imp A C)) D)) :=
  det (l33 hR) (l35 hR)

theorem l39 (hR : R) {A B : Fm} : BCKL R (imp (imp A B) (imp (imp (imp B A) A) B)) :=
  det (l35 hR) (l34 hR)

theorem l40 (hR : R) {A B C : Fm} : BCKL R (imp (imp A B) (imp (imp C A) (imp C B))) :=
  det (l35 hR) (l33 hR)

theorem l41 (hR : R) {A B C D : Fm} : BCKL R (imp (imp A (imp B C)) (imp (imp D B) (imp A (imp D C)))) :=
  det (l36 hR) (l36 hR)

theorem l42 (hR : R) {A B C D : Fm} : BCKL R (imp (imp (imp (imp A (imp B C)) (imp A C)) D) (imp B D)) :=
  det (l33 hR) (l37 hR)

theorem l43 (hR : R) {A B C : Fm} : BCKL R (imp (imp A (imp B C)) (imp A (imp B C))) :=
  det (l38 hR) (l35 hR)

theorem l44 (hR : R) {A B C D : Fm} : BCKL R (imp (imp A (imp B C)) (imp (imp (imp A C) D) (imp B D))) :=
  det (l38 hR) (l33 hR)

theorem l45 (hR : R) {A B C : Fm} : BCKL R (imp (imp A (imp (imp B C) C)) (imp (imp C B) (imp A B))) :=
  det (l41 hR) (l39 hR)

theorem l47 (hR : R) {A B C : Fm} : BCKL R (imp A (imp B (imp (imp B (imp A C)) C))) :=
  det (l42 hR) (l35 hR)

theorem l48 (hR : R) {A B C : Fm} : BCKL R (imp A (imp (imp A (imp B C)) (imp B C))) :=
  det (l35 hR) (l43 hR)

theorem l49 (hR : R) {A B C D : Fm} : BCKL R (imp (imp (imp (imp A (imp B C)) (imp B C)) D) (imp A D)) :=
  det (l44 hR) (l43 hR)

theorem l50 (hR : R) {A B C : Fm} : BCKL R (imp (fus A B) (imp (imp B (imp A C)) C)) :=
  resid2 hR (l47 hR)

theorem l51 (hR : R) {A B C : Fm} : BCKL R (imp (imp (imp A B) C) (imp C C)) :=
  det (l45 hR) (l48 hR)

theorem l52 (hR : R) {A B C D : Fm} : BCKL R (imp (imp (imp (fus A B) C) D) (imp (imp B (imp A C)) D)) :=
  det (l44 hR) (l50 hR)

theorem l53 (hR : R) {A B : Fm} : BCKL R (imp (imp A B) (imp A B)) :=
  det (l51 hR) (l49 hR (B := A) (C := A))

theorem l54 (hR : R) {A B C : Fm} : BCKL R (imp (imp (imp (imp A B) B) C) (imp A C)) :=
  det (l44 hR) (l53 hR)

theorem l56 (hR : R) {A B : Fm} : BCKL R (imp A (imp B B)) :=
  det (l54 hR) (l51 hR)

theorem l57 (hR : R) {A : Fm} : BCKL R (imp A A) :=
  det (l56 hR) (l56 hR (A := A) (B := A))

theorem l58 (hR : R) {A B : Fm} : BCKL R (imp A (imp B A)) :=
  det (l35 hR) (l56 hR)

theorem l59 (hR : R) {A B : Fm} : BCKL R (imp A (imp B (fus A B))) :=
  resid1 hR (l57 hR)

theorem l60 (hR : R) {A B : Fm} : BCKL R (imp (fus A B) A) :=
  resid2 hR (l58 hR)

theorem l61 (hR : R) {A B C : Fm} : BCKL R (imp (imp A B) (imp C (imp A (fus C B)))) :=
  det (l41 hR) (l59 hR)

theorem l62 (hR : R) {A B C : Fm} : BCKL R (imp (imp A (fus B C)) (imp A B)) :=
  det (l40 hR) (l60 hR)

theorem l63 (hR : R) {A B C D : Fm} : BCKL R (imp A (imp (imp B (fus C D)) (fus A (imp B C)))) :=
  det (l61 hR) (l62 hR)

theorem l64 (hR : R) {A B : Fm} : BCKL R (imp (imp (fus A (imp B A)) B) (imp A B)) :=
  det (l45 hR) (l63 hR)

theorem l65 (hR : R) {A B : Fm} : BCKL R (imp (imp (imp A B) (imp B A)) (imp B A)) :=
  det (l52 hR) (l64 hR)

end T3

/-! ### Appendix, Otter proof of Theorem 4 (lines 53-173): AxK in TW→[AxŁ] + Resid -/

namespace T4

open TWimp

variable {R : Prop}

theorem l57 (hR : R) {A : Fm} : TWimp R (imp A A) :=
  axI

theorem l58 (hR : R) {A B C : Fm} : TWimp R (imp (imp A B) (imp (imp B C) (imp A C))) :=
  axBp

theorem l59 (hR : R) {A B : Fm} : TWimp R (imp (imp (imp A B) B) (imp (imp B A) A)) :=
  axL

theorem l66 (hR : R) {A B : Fm} : TWimp R (imp (fus (imp A B) A) B) :=
  resid2 hR (l57 hR)

theorem l67 (hR : R) {A B : Fm} : TWimp R (imp A (imp B (fus A B))) :=
  resid1 hR (l57 hR)

theorem l68 (hR : R) {A B C : Fm} : TWimp R (imp (fus (imp A B) (imp B C)) (imp A C)) :=
  resid2 hR (l58 hR)

theorem l69 (hR : R) {A B C D : Fm} : TWimp R (imp (imp (imp (imp A B) (imp C B)) D) (imp (imp C A) D)) :=
  det (l58 hR) (l58 hR)

theorem l70 (hR : R) {A B C : Fm} : TWimp R (imp (imp A B) (imp (fus (imp C A) C) B)) :=
  det (l58 hR) (l66 hR)

theorem l71 (hR : R) {A B C : Fm} : TWimp R (imp (imp (imp A (fus B A)) C) (imp B C)) :=
  det (l58 hR) (l67 hR)

theorem l72 (hR : R) {A B C D : Fm} : TWimp R (imp (imp (imp A B) C) (imp (fus (imp A D) (imp D B)) C)) :=
  det (l58 hR) (l68 hR)

theorem l73 (hR : R) {A B C D : Fm} : TWimp R (imp (imp A (imp B C)) (imp (imp D B) (imp A (imp D C)))) :=
  det (l69 hR) (l69 hR)

theorem l74 (hR : R) {A B C : Fm} : TWimp R (imp (fus (imp A (fus (imp B C) B)) A) C) :=
  det (l70 hR) (l66 hR)

theorem l75 (hR : R) {A B C : Fm} : TWimp R (imp (fus (imp A (imp (imp B C) C)) A) (imp (imp C B) B)) :=
  det (l70 hR) (l59 hR)

theorem l76 (hR : R) {A B C : Fm} : TWimp R (imp (imp A B) (imp C (imp A (fus C B)))) :=
  det (l69 hR) (l71 hR)

theorem l77 (hR : R) {A B C D : Fm} : TWimp R (imp (imp A B) (imp (imp C A) (imp (imp B D) (imp C D)))) :=
  det (l69 hR) (l73 hR)

theorem l78 (hR : R) {A B C : Fm} : TWimp R (imp (imp A (imp B C)) (imp (imp (imp C B) B) (imp A C))) :=
  det (l73 hR) (l59 hR)

theorem l79 (hR : R) {A B C : Fm} : TWimp R (imp (imp A (fus (imp B C) B)) (imp A C)) :=
  resid1 hR (l74 hR)

theorem l80 (hR : R) {A B C : Fm} : TWimp R (imp (imp A (imp (imp B C) C)) (imp A (imp (imp C B) B))) :=
  resid1 hR (l75 hR)

theorem l81 (hR : R) {A B C D : Fm} : TWimp R (imp (imp A (imp (imp B C) C)) (imp (imp D (imp C B)) (imp A (imp D B)))) :=
  det (l73 hR) (l78 hR)

theorem l82 (hR : R) {A B C : Fm} : TWimp R (imp (imp A B) (imp (imp (imp C A) A) (imp (imp B C) C))) :=
  det (l69 hR) (l78 hR)

theorem l83 (hR : R) {A B C D : Fm} : TWimp R (imp (imp (imp (imp (imp A B) B) (imp C A)) D) (imp (imp C (imp B A)) D)) :=
  det (l58 hR) (l78 hR)

theorem l84 (hR : R) {A B C D : Fm} : TWimp R (imp (imp (imp (imp (imp A B) (imp C B)) (imp C D)) (imp C D)) (imp (imp D A) (imp (imp A B) (imp C B)))) :=
  det (l78 hR) (l77 hR)

theorem l85 (hR : R) {A B C D : Fm} : TWimp R (imp (imp (imp (imp A (imp B C)) (imp B D)) (imp B D)) (imp (imp A (imp D C)) (imp A (imp B C)))) :=
  det (l78 hR) (l73 hR)

theorem l86 (hR : R) {A B C D : Fm} : TWimp R (imp A (imp (imp B (fus (imp C D) C)) (fus A (imp B D)))) :=
  det (l76 hR) (l79 hR)

theorem l87 (hR : R) {A B C D : Fm} : TWimp R (imp (imp (imp A (imp (imp B C) C)) D) (imp (imp A (imp (imp C B) B)) D)) :=
  det (l58 hR) (l80 hR)

theorem l88 (hR : R) {A B C : Fm} : TWimp R (imp A (imp (imp (imp B C) C) (imp (imp (fus A C) B) B))) :=
  det (l71 hR) (l82 hR)

theorem l89 (hR : R) {A B : Fm} : TWimp R (imp (imp A (imp (imp A B) B)) (imp (imp B (imp B B)) (imp B (imp A B)))) :=
  det (l83 hR) (l85 hR)

theorem l90 (hR : R) {A B C : Fm} : TWimp R (imp (imp A (imp (fus (imp (imp B C) C) (imp B C)) B)) (imp (imp (imp B C) C) (imp A B))) :=
  det (l81 hR) (l86 hR)

theorem l91 (hR : R) {A B C D : Fm} : TWimp R (imp (imp A (imp (imp B C) C)) (imp D (imp A (imp (imp (fus D C) B) B)))) :=
  det (l73 hR) (l88 hR)

theorem l92 (hR : R) {A B : Fm} : TWimp R (imp (imp A (imp (imp B A) A)) (imp (imp B (imp B B)) (imp B (imp A B)))) :=
  det (l87 hR) (l89 hR)

theorem l93 (hR : R) {A : Fm} : TWimp R (imp (imp (imp A A) A) (imp (imp (imp (imp A A) A) A) A)) :=
  det (l90 hR) (l72 hR)

theorem l94 (hR : R) {A B C D : Fm} : TWimp R (imp (imp A (imp (imp B C) C)) (imp D (imp A (imp (imp (fus D B) C) C)))) :=
  det (l87 hR) (l91 hR)

theorem l95 (hR : R) {A : Fm} : TWimp R (imp (imp A (imp A A)) (imp A (imp (imp (imp A A) A) A))) :=
  det (l89 hR) (l93 hR)

theorem l96 (hR : R) {A B : Fm} : TWimp R (imp A (imp (imp (imp B B) B) (imp (imp (fus A (imp (imp B B) B)) B) B))) :=
  det (l94 hR) (l93 hR)

theorem l97 (hR : R) {A : Fm} : TWimp R (imp (imp A A) (imp (imp (imp (imp A A) (imp A A)) (imp A A)) (imp A A))) :=
  det (l95 hR) (l58 hR)

theorem l98 (hR : R) {A B : Fm} : TWimp R (imp (fus A (imp (imp B B) B)) (imp (imp (fus A (imp (imp B B) B)) B) B)) :=
  resid2 hR (l96 hR)

theorem l99 (hR : R) {A : Fm} : TWimp R (imp (imp (imp (imp A A) (imp A A)) (imp A A)) (imp A A)) :=
  det (l97 hR) (l57 hR)

theorem l100 (hR : R) {A B : Fm} : TWimp R (imp (imp A (imp A A)) (imp A (imp (fus B (imp (imp A A) A)) A))) :=
  det (l89 hR) (l98 hR)

theorem l102 (hR : R) {A : Fm} : TWimp R (imp (imp (imp A A) (imp (imp A A) (imp A A))) (imp (imp A A) (imp A A))) :=
  det (l59 hR) (l99 hR)

theorem l103 (hR : R) {A B : Fm} : TWimp R (imp (imp A A) (imp (fus B (imp (imp (imp A A) (imp A A)) (imp A A))) (imp A A))) :=
  det (l100 hR) (l58 hR)

theorem l104 (hR : R) {A B : Fm} : TWimp R (imp (fus A (imp (imp (imp B B) (imp B B)) (imp B B))) (imp B B)) :=
  det (l103 hR) (l57 hR)

theorem l105 (hR : R) {A B : Fm} : TWimp R (imp A (imp (imp (imp (imp B B) (imp B B)) (imp B B)) (imp B B))) :=
  resid1 hR (l104 hR)

theorem l107 (hR : R) {A B C : Fm} : TWimp R (imp (imp (imp (imp (imp (imp A A) (imp A A)) (imp A A)) (imp A A)) B) (imp C B)) :=
  det (l58 hR) (l105 hR)

theorem l108 (hR : R) {A B : Fm} : TWimp R (imp A (imp (imp B B) (imp (imp B B) (imp B B)))) :=
  det (l107 hR) (l84 hR)

theorem l109 (hR : R) {A B C : Fm} : TWimp R (imp (imp (imp (imp A A) (imp (imp A A) (imp A A))) B) (imp C B)) :=
  det (l58 hR) (l108 hR)

theorem l110 (hR : R) {A B : Fm} : TWimp R (imp A (imp (imp B B) (imp B B))) :=
  det (l109 hR) (l102 hR)

theorem l112 (hR : R) {A B C : Fm} : TWimp R (imp (imp A (imp B B)) (imp C (imp A (imp B B)))) :=
  det (l73 hR) (l110 hR)

theorem l116 (hR : R) {A B C : Fm} : TWimp R (imp (imp A (imp A A)) (imp A (imp (imp B (imp C C)) A))) :=
  det (l92 hR) (l112 hR)

theorem l122 (hR : R) {A B C : Fm} : TWimp R (imp (imp A A) (imp (imp B (imp C C)) (imp A A))) :=
  det (l116 hR) (l110 hR)

theorem l125 (hR : R) {A B C D : Fm} : TWimp R (imp (imp A (imp B (imp C C))) (imp (imp D D) (imp A (imp D D)))) :=
  det (l73 hR) (l122 hR)

theorem l131 (hR : R) {A B : Fm} : TWimp R (imp (imp A A) (imp B (imp A A))) :=
  det (l125 hR) (l110 hR (B := A))

theorem l137 (hR : R) {A B : Fm} : TWimp R (imp A (imp B B)) :=
  det (l131 hR) (l57 hR)

theorem l142 (hR : R) {A B C : Fm} : TWimp R (imp A (imp (imp B (imp C C)) A)) :=
  det (l116 hR) (l137 hR)

theorem l155 (hR : R) {A B C D : Fm} : TWimp R (imp (imp A (imp B (imp C C))) (imp D (imp A D))) :=
  det (l73 hR) (l142 hR)

theorem l173 (hR : R) {A B : Fm} : TWimp R (imp A (imp B A)) :=
  det (l155 hR (C := A)) (l137 hR)

end T4

/-! ### Main theorems (Fitelson 2016, Theorems 1-4) -/

/-- Theorem 1: (IO) `((A → B) → B) → (A ∨ B)` is provable in `TW⁺[AxŁ, AxTO]` (no residuation needed). -/
theorem theorem1_IO {A B : Fm} :
    TWplus False (imp (imp (imp A B) B) (disj A B)) :=
  T1.l86

/-- Theorem 2 (AxK part): `A → (B → A)` is provable in `TW⁺[AxŁ, AxTO] + Resid`. -/
theorem theorem2_AxK {A B : Fm} : TWplus True (imp A (imp B A)) :=
  T2.l177 trivial

/-- Theorem 2 (AxC part): `(A → (B → C)) → (B → (A → C))` is provable in `TW⁺[AxŁ, AxTO] + Resid`. -/
theorem theorem2_AxC {A B C : Fm} :
    TWplus True (imp (imp A (imp B C)) (imp B (imp A C))) :=
  T2.l176 trivial

/-- Theorem 3: AxTO `((A → B) → (B → A)) → (B → A)` is provable in `BCK→[AxŁ] + Resid`. -/
theorem theorem3_AxTO {A B : Fm} :
    BCKL True (imp (imp (imp A B) (imp B A)) (imp B A)) :=
  T3.l65 trivial

/-- Theorem 4: AxK `A → (B → A)` is provable in `TW→[AxŁ] + Resid`. -/
theorem theorem4_AxK {A B : Fm} : TWimp True (imp A (imp B A)) :=
  T4.l173 trivial

/-! ### Sanity check: the four logics are consistent (classical soundness), so the theorems are not vacuous -/

/-- Classical truth under a valuation of atoms; fusion is interpreted as conjunction. -/
def sem (v : Nat → Prop) : Fm → Prop
  | atom n => v n
  | imp A B => sem v A → sem v B
  | conj A B => sem v A ∧ sem v B
  | disj A B => sem v A ∨ sem v B
  | fus A B => sem v A ∧ sem v B

theorem TWplus_sound {R : Prop} {φ : Fm} (h : TWplus R φ) (v : Nat → Prop) : sem v φ := by
  induction h with
  | axB => intro h1 h2 h3; exact h1 (h2 h3)
  | axI => intro h1; exact h1
  | axBp => intro h1 h2 h3; exact h2 (h1 h3)
  | @axL X Y =>
    intro h1 h2
    by_cases hy : sem v Y
    · exact h2 hy
    · by_contra hx
      exact hy (h1 (fun hx' => absurd hx' hx))
  | @axTO X Y =>
    intro h1 hy
    by_cases hx : sem v X
    · exact hx
    · exact h1 (fun hx' => absurd hx' hx) hy
  | andE1 => intro h1; exact h1.1
  | andE2 => intro h1; exact h1.2
  | andI => intro h1 h2; exact ⟨h1.1 h2, h1.2 h2⟩
  | orI1 => intro h1; exact Or.inl h1
  | orI2 => intro h1; exact Or.inr h1
  | orE =>
    intro h1 h2
    rcases h2 with h2 | h2
    · exact h1.1 h2
    · exact h1.2 h2
  | det _ _ ih1 ih2 => exact ih1 ih2
  | adj _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | resid1 _ _ ih => intro h1 h2; exact ih ⟨h1, h2⟩
  | resid2 _ _ ih => intro h1; exact ih h1.1 h1.2

theorem BCKL_sound {R : Prop} {φ : Fm} (h : BCKL R φ) (v : Nat → Prop) : sem v φ := by
  induction h with
  | axK => intro h1 _; exact h1
  | axB => intro h1 h2 h3; exact h1 (h2 h3)
  | axC => intro h1 h2 h3; exact h1 h3 h2
  | @axL X Y =>
    intro h1 h2
    by_cases hy : sem v Y
    · exact h2 hy
    · by_contra hx
      exact hy (h1 (fun hx' => absurd hx' hx))
  | det _ _ ih1 ih2 => exact ih1 ih2
  | resid1 _ _ ih => intro h1 h2; exact ih ⟨h1, h2⟩
  | resid2 _ _ ih => intro h1; exact ih h1.1 h1.2

theorem TWimp_sound {R : Prop} {φ : Fm} (h : TWimp R φ) (v : Nat → Prop) : sem v φ := by
  induction h with
  | axB => intro h1 h2 h3; exact h1 (h2 h3)
  | axI => intro h1; exact h1
  | axBp => intro h1 h2 h3; exact h2 (h1 h3)
  | @axL X Y =>
    intro h1 h2
    by_cases hy : sem v Y
    · exact h2 hy
    · by_contra hx
      exact hy (h1 (fun hx' => absurd hx' hx))
  | det _ _ ih1 ih2 => exact ih1 ih2
  | resid1 _ _ ih => intro h1 h2; exact ih ⟨h1, h2⟩
  | resid2 _ _ ih => intro h1; exact ih h1.1 h1.2

/-- Non-vacuity: with fusion residuation included, none of the four logics proves the atom `p₀`
(it is classically false under the valuation that makes every atom false). -/
theorem TWplus_consistent : ¬ TWplus True (atom 0) :=
  fun h => TWplus_sound h (fun _ => False)

theorem BCKL_consistent : ¬ BCKL True (atom 0) :=
  fun h => BCKL_sound h (fun _ => False)

theorem TWimp_consistent : ¬ TWimp True (atom 0) :=
  fun h => TWimp_sound h (fun _ => False)

/-- A checked instance: the base systems do prove some instances (e.g. `p₀ → p₀`), and the
theorems above are instances of the schemata at the atoms `p₀`, `p₁`. -/
example : TWplus False (imp (atom 0) (atom 0)) := TWplus.axI

example : TWplus True (imp (atom 0) (imp (atom 1) (atom 0))) := theorem2_AxK

example : TWplus False (imp (imp (imp (atom 0) (atom 1)) (atom 1)) (disj (atom 0) (atom 1))) :=
  theorem1_IO

end Form21140
