import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Audit certificate for FORM-20570

Source: P. Charpin, *Open problems on cyclic codes* (Handbook of Coding Theory, 1998, Ch. 11; updated
author version HB-coding.pdf), Sect. 3.3:

> "Taking into account several numerical results, we conjecture that any BCH code of length `2^m - 1` and
> designed distance `δ = 2^(m-2) - r`, `r = 3` or `5`, has true minimum distance greater than `δ`."

`not_conjecture`: the statement is false for `m = 10`, `r = 3` (and stays false if one requires `m ≥ 8`).
The binary narrow-sense BCH code of length `1023` and designed distance `253 = 11 * 23` has minimum distance
exactly `253` (`bch_1023_253`): the length-`93` BCH code of designed distance `23` has a word of weight `23`,
and repeating it `11` times gives a word of weight `253`.

This is **not new**: D. Augot, P. Charpin, N. Sendrier, *The minimum distance of some binary codes via the
Newton's identities* (EUROCODE '90, LNCS 514, 1991), already proved that the code has minimum distance `253`.
-/

namespace CharpinAudit

open Finset

set_option exponentiation.threshold 4096
set_option maxRecDepth 8000

/-! ### Evaluation of bit patterns -/
section ev
variable {K : Type*} [Field K]

/-- evaluate the `F_2`-polynomial whose coefficients are the binary digits of `n` -/
def ev (a : K) (n : ℕ) : K := ∑ i ∈ range 2048, if n.testBit i then a ^ i else 0

lemma ev_xor (h2 : (2 : K) = 0) (a : K) (m n : ℕ) : ev a (m ^^^ n) = ev a m + ev a n := by
  unfold ev
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> simp
  linear_combination (-(a ^ i)) * h2

lemma ev_zero (a : K) : ev a 0 = 0 := by simp [ev]

lemma ev_shift (a : K) {n k : ℕ} (hk : k ≤ 2048) (hn : n < 2 ^ (2048 - k)) :
    ev a (n <<< k) = a ^ k * ev a n := by
  unfold ev
  have e : range 2048 = range (k + (2048 - k)) := by rw [Nat.add_sub_cancel' hk]
  rw [e, sum_range_add, sum_eq_zero, zero_add, mul_sum]
  · have e2 : range (k + (2048 - k)) = range ((2048 - k) + k) := by rw [Nat.add_comm]
    rw [e2, sum_range_add, sum_eq_zero (s := range k), add_zero]
    · refine sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_shiftLeft]
      have : k ≤ k + i := Nat.le_add_right _ _
      simp only [ge_iff_le, this, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
      split_ifs
      · rw [pow_add]
      · simp
    · intro i _
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
  · intro i hi
    rw [Nat.testBit_shiftLeft]
    have : ¬ k ≤ i := by have := mem_range.1 hi; omega
    simp [this]

lemma ev_one (a : K) : ev a 1 = 1 := by
  unfold ev
  rw [sum_eq_single 0]
  · simp
  · intro b _ hb
    have : Nat.testBit 1 b = false := by
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr hb |> Bool.eq_false_iff.mpr]
    simp [this]
  · simp

lemma ev_two_pow (a : K) {k : ℕ} (hk : k < 2048) : ev a (1 <<< k) = a ^ k := by
  rw [ev_shift a hk.le, ev_one, mul_one]
  exact Nat.one_lt_two_pow (by omega)

/-- multiplication by `x^10 + x^3 + 1` -/
def mulp (q : ℕ) : ℕ := q <<< 10 ^^^ q <<< 3 ^^^ q

lemma ev_mulp (h2 : (2 : K) = 0) (a : K) {q : ℕ} (hq : q < 2 ^ 2038) :
    ev a (mulp q) = (a ^ 10 + a ^ 3 + 1) * ev a q := by
  unfold mulp
  rw [ev_xor h2, ev_xor h2, ev_shift a (by norm_num) hq,
    ev_shift a (by norm_num) (hq.trans_le
      (Nat.pow_le_pow_right two_pos (show 2038 ≤ 2048 - 3 by norm_num)))]
  ring

end ev

/-! ### Certificates -/

/-- `(x^1023 + 1) / (x^10 + x^3 + 1)` -/
def Qbig : ℕ := 88554960706019636379699155557152899206546986007385456414226163828661202210880685160138838409438186573763159168032670036959242090289416901656787759795089958956051761271618172641913851616146866889811509376325560527279689541467862483830561545653328180164318510123855018204234919908679988838304874531114030665

lemma Qbig_spec : (1 <<< 1023) ^^^ 1 = mulp Qbig := by decide +kernel
lemma Qbig_lt : Qbig < 2 ^ 1014 := by decide +kernel
lemma Qbig_top : Qbig.testBit 1013 = true := by decide +kernel

lemma cert_341 : (237 <<< 341) ^^^ 237 = 1 ^^^ mulp 1036261112519944721085346034303100316518488512893143089062877572472494270944699673104339713604526183564 := by decide +kernel
lemma cert_93 : (654 <<< 93) ^^^ 654 = 1 ^^^ mulp 6302943493112283230338541367 := by decide +kernel
lemma cert_33 : (855 <<< 33) ^^^ 855 = 1 ^^^ mulp 7125817446 := by decide +kernel

/-- support of a word of weight `23` in the length-`93` BCH code of designed distance `23` -/
def E : List ℕ := [0, 6, 9, 12, 13, 14, 16, 20, 27, 28, 39, 42, 43, 44, 47, 57, 59, 66, 72, 74, 76, 81, 82]

/-- quotients certifying the `22` syndromes -/
def Qs : List ℕ := [33326907421646263943849136980406441074996705970172918503650604698699159577983693622793133727519116795388625060445717899926498724149657856769185386374304017656843995215845380735524207710194400982337702692202512913191474539498298380909319294361782565465633033405473330761, 2457894494021565789706939662295880999300857347464952281240820412012807166835764906485870505416162223226988124441766050159074875444527678500357377134801860374151866574751836688855836689208302653800574193350328621581227510840687055540253672377805855470171213368924636388892488044077436624457, 16264977509241393455339653310904851202187082783627731168035456402804796816670202484911637600521544359571310845027519537537210623867843340207753693357147245998058738610580352374552659280131343660658146221100128040396904192483669909773293505054565902492877012675696201, 68220260226925089067127258408499445802868815482763479456586402155844272862781756364305666324999954337520362342120906632695952349103938488270269971123468600061974545088825174451795720715450449553380984527687195557370517732418311958660308420219694629758452927920604255196745, 21113147903923901648449696435249559021665273299719306013254416425566094472146220530546240608790434839143056099127715496629649694072202788633108657864734666301746517612524657181808195040133574552818219388031148398030612814047641296114795782056825162875036733481847706123380735704365999552941987829321, 25661609762679127097530053457712508323898520375683734572736574883143514577653342472449569270143839181531081832890633752600915519132520492415619808797853215895341587213212785770064668932027128288912653437062772744967224410883216104592969, 21123437098401439033995279086664519654500210865907265056987159593078668683435344559424383088501861055680606787932740684164891881564676276098518149080576242771965273923759006540825011888055217086882360505549210177765071877724977090287039950141623138089709944775151089914567642995975249877401372825161, 10309154249962842601644544047516543766420952055838684216007005119345573262647564594062960245383843516607202227150299114109709157083036095470789601040838079978574228360401437324130549097748979952602297633626571864700222970128178372814110178120633071542234424713541513423123642050719056218415273545, 10309154249962842601782078337540203952595799007942159012771093880770245625538140475817320757313639664545465718724005545984074462494249828357588883260387462784380675375884374479981137992642207429609911826206713354719099697297425159230691835953799172593073282829069064566739247545285971477808911945, 10314178270703251858094992171451226775062505807745115883532242634812249560500051299148254555458322564661358344190174765488537405606775912123062970267429341737692264424020744949740441834887110147975797096590125237078592996127222899646742761382590310067141145762991157585704174657630059309813980745, 43260809466698774982116855334193920346043406905352516872167682300663410544756325502440335600848113822670696392857299465018157526024969040761628247210456867782896838644086991749926434219017188681356821684831199146884100225727036554042806932174754545117442566721122862015796673833876346770230492293076553, 25661609759738355553304314574475594383471512848453859347637962633432020899531970656069750260031069122477774220301128570953456314377661937050829549928937596223154111415010001196899514799103214568229018244457433514864573094328932893038153, 10314178270703251576250731827065577733826890630300571936657436870900490420708068121810807066789400719248828165903747675748848301602090286738565691024366621333736093338480259172811457682409453082851381732993682269163992363210653910475117060319304377776866497550931150574617104291623775960023162441, 5033767923755881049951481832173117157223909442489160964177493569287627664725472702875748016403804054811792883865984690868426701331916553448578113002967338176515538747963761938344500580687663372477688496650780457918007878455328192964776892082266714843206519757711649295278840599457163700067913, 10309154251144252020394443190143379643733325931553831036259159162357005580572733744204784735548698780695163718827366406987826749387589929792494838544880987612294984836796479523200781237096536005500252504233213399632547436009571461971742331173939870176036945007635719908459186473385867201014502985, 1200143509772937116420604095040377103978824831028657463986049983790921142258688240713268240347335074652574322338502264787480602977578651835025063945245176499388499438197546373104277070851826096249427929447519851745253492902308418931602562804001172928156981745027597732993840708775679561, 43239726907236149396364565013244733570728722906134976389740404074020430736805042029057510709090888824681513889139968738775276309342267276083869760364129342559363813480878258313156818323877582677916243286263830223817185184471935976476174278364717542547890199996040134206754355033879655073065959760959049, 1200143509772937116420604095040377103534211825392452272646257225464860280323370337056427107857139568553566673200830325649497370592624605311048879803842866591789783833148869873810858135482523901852120835768493636370120604862752836012847902987764060435634662532314888781794604804564424265, 43239737216370662392231724390025341129145402723434464156235133693797901881086985057590635973878235267145860215188369430909259946544032166615194168658100121841352366140355752414170477322890072859186503217380822487219181269554119434577118508921381130618030360969784191497097270793323483044254869420873289, 1200143795908899590824995395611100610620697496797678200345892114221979314300385000866690288378602370867521644353609725516134558798881379465444912442969710644615890835871446161305085377802985248426885750959404055012879072620378181292130226133430917615208866370698891936556562548934565449, 139715092944734645320304495084408507731451150415654063156850239827258764188779334961771778695327596411172254972749364324718869123958283783419627198861719538106944635835325883726232243450151549708817920665615668512340530871863307605537901064625134318259420236301469818870404681, 21113152937682185171007438547612202566499711226394291435670682105504326512317616812476103067949762496578770471908783354255786515803117159590504854889843498112459268110328948909496285747678609830331651303062552810082424557382035377330434732170638007234581039260014528738663581868654415565199563396681]

/-- bit pattern of the `j`-th syndrome -/
def N (j : ℕ) : ℕ := E.foldr (fun e acc => (1 <<< ((11 * j * e) % 1023)) ^^^ acc) 0

lemma N_spec : ∀ j < 22, N (j + 1) = mulp (Qs.getD j 0) ∧ Qs.getD j 0 < 2 ^ 2038 := by decide +kernel

lemma E_nodup : E.Nodup := by decide +kernel
lemma E_lt : ∀ e ∈ E, e < 93 := by decide +kernel

section field
variable {K : Type*} [Field K]

lemma ev_N (h2 : (2 : K) = 0) (a : K) (j : ℕ) :
    ev a (N j) = (E.map fun e => a ^ ((11 * j * e) % 1023)).sum := by
  unfold N
  induction E with
  | nil => simp [ev_zero]
  | cons e l ih =>
    rw [List.foldr_cons, ev_xor h2, ih, List.map_cons, List.sum_cons, ev_two_pow]
    exact (Nat.mod_lt _ (by norm_num)).trans (by norm_num)

variable [Fintype K]

lemma two_zero (hK : Fintype.card K = 2 ^ 10) : (2 : K) = 0 := by
  have : CharP K 2 := charP_of_card_eq_prime_pow (f := 10) hK
  exact_mod_cast CharP.cast_eq_zero K 2

/-- the field with `1024` elements contains a root of `x^10 + x^3 + 1` -/
lemma exists_root (hK : Fintype.card K = 2 ^ 10) : ∃ a : K, a ≠ 0 ∧ a ^ 10 + a ^ 3 + 1 = 0 := by
  classical
  have h2 := two_zero hK
  by_contra hcon
  push Not at hcon
  have hunit : ∀ a : K, a ≠ 0 → a ^ 1023 = 1 := by
    intro a ha
    have := FiniteField.pow_card_sub_one_eq_one a ha
    rwa [hK] at this
  have hzero : ∀ a : K, a ≠ 0 → ev a Qbig = 0 := by
    intro a ha
    have h3 : ev a ((1 <<< 1023) ^^^ 1) = 0 := by
      rw [ev_xor h2, ev_two_pow a (by norm_num), ev_one, hunit a ha]
      linear_combination h2
    rw [Qbig_spec, ev_mulp h2 a (Qbig_lt.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))] at h3
    exact (mul_eq_zero.1 h3).resolve_left (hcon a ha)
  let f : Polynomial K := ∑ i ∈ range 1014,
    Polynomial.C (if Qbig.testBit i then (1 : K) else 0) * Polynomial.X ^ i
  have hfe : ∀ a : K, f.eval a = ev a Qbig := by
    intro a
    unfold ev
    have e : range 2048 = range (1014 + 1034) := rfl
    rw [e, sum_range_add, sum_eq_zero (s := range 1034), add_zero]
    · simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · intro i _
      rw [Nat.testBit_lt_two_pow (Qbig_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
  have hfc : f.coeff 1013 = 1 := by
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [sum_eq_single 1013]
    · simp [Qbig_top]
    · intro b _ hb
      simp [hb.symm]
    · intro h; exact absurd (mem_range.2 (by norm_num)) h
  have hfd : f.natDegree ≤ 1013 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := mem_range.1 hi; omega
  have hf0 : f = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
      (f := fun u : Kˣ => (u : K)) Units.val_injective (fun u => ?_) ?_
    · rw [hfe]; exact hzero _ u.ne_zero
    · rw [Fintype.card_units, hK]; omega
  rw [hf0] at hfc
  simp at hfc

omit [Fintype K] in
lemma not_one (h2 : (2 : K) = 0) {a : K} (ha : a ^ 10 + a ^ 3 + 1 = 0) {k A B : ℕ} (hk : k ≤ 1024)
    (hA : A < 2 ^ 1024) (hB : B < 2 ^ 2038) (h : (A <<< k) ^^^ A = 1 ^^^ mulp B) : a ^ k ≠ 1 := by
  intro hk1
  have h1 : ev a ((A <<< k) ^^^ A) = 0 := by
    rw [ev_xor h2, ev_shift a (by omega)
      (hA.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))), hk1]
    linear_combination (ev a A) * h2
  rw [h, ev_xor h2, ev_one, ev_mulp h2 a hB, ha, zero_mul, add_zero] at h1
  exact one_ne_zero h1

lemma prim (hK : Fintype.card K = 2 ^ 10) {a : K} (h0 : a ≠ 0) (ha : a ^ 10 + a ^ 3 + 1 = 0) :
    IsPrimitiveRoot a 1023 := by
  have h2 := two_zero hK
  have h1 : a ^ 1023 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one a h0
    rwa [hK] at this
  have hord : orderOf a = 1023 := by
    refine orderOf_eq_of_pow_and_pow_div_prime h1 fun p hp hd => ?_
    have h3 : p ∣ 3 * 11 * 31 := by norm_num; exact hd
    rcases (hp.dvd_mul).1 h3 with h4 | h4
    · rcases (hp.dvd_mul).1 h4 with h5 | h5
      · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h5]
        exact not_one h2 ha (by norm_num) (by decide +kernel) (by decide +kernel) cert_341
      · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h5]
        exact not_one h2 ha (by norm_num) (by decide +kernel) (by decide +kernel) cert_93
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h4]
      exact not_one h2 ha (by norm_num) (by decide +kernel) (by decide +kernel) cert_33
  rw [← hord]
  exact IsPrimitiveRoot.orderOf a

end field

/-! ### BCH codes -/

/-- `T` is the support of a word of the binary narrow-sense BCH code of length `n` and designed
distance `δ` attached to `a`. -/
def IsBCHWord {K : Type*} [Field K] (n δ : ℕ) (a : K) (T : Finset (Fin n)) : Prop :=
  ∀ j, 1 ≤ j → j < δ → ∑ i ∈ T, a ^ ((i : ℕ) * j) = 0

/-- The BCH bound. -/
theorem bch_bound {K : Type*} [Field K] {n δ : ℕ} {a : K} (ha : IsPrimitiveRoot a n)
    {T : Finset (Fin n)} (hT : T.Nonempty) (h : IsBCHWord n δ a T) : δ ≤ T.card := by
  classical
  by_contra hlt
  have hn : 0 < n := by obtain ⟨i, _⟩ := hT; exact i.pos
  let φ := T.equivFin.symm
  have h1 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (n := T.card)
    (f := fun k => a ^ ((φ k : Fin n) : ℕ)) (v := fun k => a ^ ((φ k : Fin n) : ℕ))
    (by
      intro x y hxy
      have := ha.pow_inj (φ x : Fin n).2 (φ y : Fin n).2 hxy
      exact φ.injective (Subtype.ext (Fin.ext this)))
    (fun j => by
      have h2 := h (j + 1) (by omega) (by have := j.2; omega)
      rw [← sum_coe_sort T (fun i => a ^ ((i : ℕ) * ((j : ℕ) + 1)))] at h2
      rw [← h2, ← Equiv.sum_comp φ (fun i : T => a ^ (((i : Fin n) : ℕ) * ((j : ℕ) + 1)))]
      refine sum_congr rfl fun k _ => ?_
      rw [← pow_mul, ← pow_add]
      ring_nf)
  obtain ⟨i, hi⟩ := hT
  have h3 := congrFun h1 (T.equivFin ⟨i, hi⟩)
  exact pow_ne_zero _ (ha.ne_zero hn.ne') h3

/-- the support of the weight-`253` word of length `1023` -/
def T : Finset (Fin 1023) := univ.filter fun k => (k : ℕ) % 93 ∈ E

lemma T_card : T.card = 253 := by decide +kernel

lemma sum_blocks {K : Type*} [Field K] (f : ℕ → K) (hf : ∀ k, f (k + 93) = f k) (m : ℕ) :
    ∑ k ∈ range (93 * m), f k = m * ∑ k ∈ range 93, f k := by
  have hf' : ∀ m k, f (93 * m + k) = f k := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih => intro k; rw [show 93 * (m + 1) + k = (93 * m + k) + 93 by ring, hf, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, sum_range_add, ih]
    simp only [hf']
    push_cast; ring

lemma shift_sum {K : Type*} [Field K] (f : ℕ → K) (hf : ∀ k, f (k + 1023) = f k) (s : ℕ) :
    ∑ k ∈ range 1023, f (k + s) = ∑ k ∈ range 1023, f k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun k => f (k + s)) 1023
    have h2 := sum_range_succ' (fun k => f (k + s)) 1023
    have h3 : f (1023 + s) = f (0 + s) := by
      rw [Nat.add_comm 1023 s, hf, Nat.zero_add]
    rw [h1, h3] at h2
    have h4 := add_right_cancel h2
    rw [h4]
    refine sum_congr rfl fun k _ => by ring_nf

theorem T_isBCH {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 2 ^ 10) {a : K}
    (h0 : a ≠ 0) (ha : a ^ 10 + a ^ 3 + 1 = 0) : IsBCHWord 1023 253 a T := by
  classical
  have h2 := two_zero hK
  have hp := prim hK h0 ha
  intro j hj1 hj2
  have e1 : ∑ i ∈ T, a ^ ((i : ℕ) * j)
      = ∑ k ∈ range 1023, if k % 93 ∈ E then a ^ (k * j) else 0 := by
    unfold T
    rw [sum_filter, Fin.sum_univ_eq_sum_range (fun k => if k % 93 ∈ E then a ^ (k * j) else 0) 1023]
  rw [e1]
  by_cases hd : 11 ∣ j
  · obtain ⟨r, rfl⟩ := hd
    have hper : ∀ k, (if (k + 93) % 93 ∈ E then a ^ ((k + 93) * (11 * r)) else 0)
        = if k % 93 ∈ E then a ^ (k * (11 * r)) else (0 : K) := by
      intro k
      rw [Nat.add_mod_right, show (k + 93) * (11 * r) = k * (11 * r) + 1023 * r by ring, pow_add,
        pow_mul a 1023, hp.pow_eq_one, one_pow, mul_one]
    have hb := sum_blocks (fun k => if k % 93 ∈ E then a ^ (k * (11 * r)) else (0 : K)) hper 11
    rw [show (1023 : ℕ) = 93 * 11 by norm_num, hb]
    have e2 : ∑ k ∈ range 93, (if k % 93 ∈ E then a ^ (k * (11 * r)) else (0 : K)) = ev a (N r) := by
      rw [ev_N h2]
      have e3 : ∑ k ∈ range 93, (if k % 93 ∈ E then a ^ (k * (11 * r)) else (0 : K))
          = ∑ k ∈ E.toFinset, a ^ ((11 * r * k) % 1023) := by
        rw [← sum_filter]
        refine sum_congr ?_ ?_
        · ext k
          simp only [mem_filter, mem_range, List.mem_toFinset]
          constructor
          · rintro ⟨h, h'⟩
            rwa [Nat.mod_eq_of_lt h] at h'
          · intro h
            have := E_lt k h
            exact ⟨this, by rwa [Nat.mod_eq_of_lt this]⟩
        · intro k _
          have h5 := pow_mod_orderOf a (11 * r * k)
          rw [← hp.eq_orderOf] at h5
          rw [h5]; congr 1; ring
      rw [e3, List.sum_toFinset _ E_nodup]
    have hz : ev a (N r) = 0 := by
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      obtain ⟨hN, hQ⟩ := N_spec s (by omega)
      rw [hN, ev_mulp h2 a hQ, ha, zero_mul]
    rw [e2, hz, mul_zero]
  · have hper : ∀ k, (if (k + 1023) % 93 ∈ E then a ^ ((k + 1023) * j) else 0)
        = if k % 93 ∈ E then a ^ (k * j) else (0 : K) := by
      intro k
      rw [show (k + 1023) % 93 = k % 93 by omega, add_mul, pow_add, pow_mul a 1023, hp.pow_eq_one,
        one_pow, mul_one]
    have hs := shift_sum (fun k => if k % 93 ∈ E then a ^ (k * j) else (0 : K)) hper 93
    have hs2 : ∑ k ∈ range 1023, (if (k + 93) % 93 ∈ E then a ^ ((k + 93) * j) else (0 : K))
        = a ^ (93 * j) * ∑ k ∈ range 1023, if k % 93 ∈ E then a ^ (k * j) else (0 : K) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.add_mod_right, add_mul, pow_add]
      split_ifs
      · ring
      · simp
    have hne : a ^ (93 * j) ≠ 1 := by
      intro h
      have h6 := hp.dvd_of_pow_eq_one _ h
      apply hd
      have h7 : 93 * 11 ∣ 93 * j := by simpa using h6
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h7
    set S0 := ∑ k ∈ range 1023, (if k % 93 ∈ E then a ^ (k * j) else (0 : K)) with hS0
    have h8 : (a ^ (93 * j) - 1) * S0 = 0 := by
      rw [sub_mul, one_mul, ← hs2]
      exact sub_eq_zero.2 hs
    exact (mul_eq_zero.1 h8).resolve_left (sub_ne_zero.2 hne)

/-- The binary narrow-sense BCH code of length `1023` and designed distance `253` has minimum
distance exactly `253`. -/
theorem bch_1023_253 {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 2 ^ 10) :
    ∃ a : K, IsPrimitiveRoot a 1023 ∧
      IsLeast {w | ∃ T : Finset (Fin 1023), T.Nonempty ∧ IsBCHWord 1023 253 a T ∧ T.card = w} 253 := by
  obtain ⟨a, h0, ha⟩ := exists_root hK
  refine ⟨a, prim hK h0 ha, ⟨T, ?_, T_isBCH hK h0 ha, T_card⟩, ?_⟩
  · rw [← card_pos, T_card]; norm_num
  · rintro w ⟨T', hne, hT', rfl⟩
    exact bch_bound (prim hK h0 ha) hne hT'

/-- Charpin's conjecture, Sect. 3.3, restricted to `m ≥ m₀`. -/
def Conjecture (m₀ : ℕ) : Prop :=
  ∀ m r : ℕ, m₀ ≤ m → (r = 3 ∨ r = 5) → r < 2 ^ (m - 2) →
    ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 2 ^ m →
      ∀ a : K, IsPrimitiveRoot a (2 ^ m - 1) → ∀ T : Finset (Fin (2 ^ m - 1)), T.Nonempty →
        IsBCHWord (2 ^ m - 1) (2 ^ (m - 2) - r) a T → 2 ^ (m - 2) - r < T.card

/-- The conjecture fails at `m = 10`, `r = 3`. -/
theorem not_conjecture {m₀ : ℕ} (hm : m₀ ≤ 10) : ¬ Conjecture m₀ := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 10) := Fintype.ofFinite _
  have hK : Fintype.card (GaloisField 2 10) = 2 ^ 10 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 10 (by norm_num)]
  obtain ⟨a, h0, ha⟩ := exists_root hK
  have h1 := h 10 3 hm (Or.inl rfl) (by norm_num) (GaloisField 2 10) hK a (prim hK h0 ha) T
    (by rw [← card_pos, T_card]; norm_num) (T_isBCH hK h0 ha)
  rw [T_card] at h1
  norm_num at h1

end CharpinAudit
