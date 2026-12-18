# Two published theorems on zero-dimensional maps are false; exact corrections

**FORM-21613.** D. Buhagiar, *A category of continuous maps*, RIMS Kokyuroku 1107 (1999) 70-83,
[PDF](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1107-11.pdf) (open access; all 14 page images read in full).
Type claimed: `reduction`.

## What this is

The catalogued paper poses **no open question**. Its Section 6 announces, without proofs, a universality theorem (6.4) and a compactification theorem (6.6) for zero-dimensional maps. Both are false. One map refutes both, and both statements become true when one cardinal invariant is replaced by another. Lean proves all of this with no assumed results.

## The claims, verbatim

Page 74:

> **Definition 2.3.** Let f : X → Y be a map of topological spaces. A collection 𝔅_f of open (resp. f-functionally open, functionally open) subsets of X is called a base (resp. f-functionally open base, functionally open base), for the map f if for every point x ∈ X and every neighborhood U_x of x in X there exists a neighborhood O_y of the point y = f(x) in Y and an element V ∈ 𝔅_f such that x ∈ f⁻¹O_y ∩ V ⊂ U_x.

> **Definition 2.4.** The minimal cardinal number of the form |𝔅_f|, where 𝔅_f is a base (resp. f-functionally open base, functionally open base) for the map f (if such bases exist), is called the weight (resp. f-functional weight, functional weight) of the continuous map f and is denoted by 𝔴(f) (resp. 𝔚(f), 𝔚′(f)).

Page 81:

> **Definition 6.1.** Let there be given a continuous map f : X → Y. A set U ⊂ X is said to be f-closed-open (f-clopen), if there exists an open subset O of Y such that U ⊂ f⁻¹O and U is clopen in f⁻¹O.

> **Definition 6.2.** Let there be given a continuous map f : X → Y, where X ≠ ∅. The map f is called zero-dimensional if it is a T₁-map and has a base 𝔅_f consisting of f-clopen sets [...]

Pages 81-82:

> **Theorem 6.4.** For a zero-dimensional map f : X → Y the following are equivalent:
> 1. The map f has weight 𝔚(f) ≤ 𝔪 (𝔪 ≥ ℵ₀);
> 2. There exists a homeomorphic embedding-morphism of the map f into the projection of a TPTP ∏{P_α : α ∈ 𝒜}, where the EPTP P_α = P(Y, D, O_α) and |𝒜| ≤ 𝔪;
> 3. [the same with P_α = P(Y_α, D, O_α)];
> 4. There exists a homeomorphic embedding-morphism of the map f into the projection of a FPTP P = ∏{P_σ, p_σ, **S**(Y, Σ)}, where the EPTP P_σ = P(Y, D, O_σ) and |Σ| ≤ 𝔪;
> 5. [the same for an arbitrary inverse system {Y_σ, λ^σ_ρ, Σ} and P_σ = P(Y_σ, D, O_σ)].

Page 82:

> **Theorem 6.6.** Every zero-dimensional map f : X → Y of weight 𝔚(f) = 𝔪 ≥ ℵ₀ has a zero-dimensional compactification bf : b_fX → Y of weight 𝔚(bf) = 𝔪.

The brackets in items 3 and 5 abbreviate. The paper says (p. 74) that the proofs are in its reference [3], published as D. Buhagiar, *Partial topological products in MAP*, Mem. Fac. Sci. Eng. Shimane Univ. Ser. B 34 (2001) 21-44 ([PDF](https://ir.lib.shimane-u.ac.jp/3367/files/8461)). There the same statements are Theorems 6.15 and 6.17 (pages 42-43 read in full). The proof of 6.15 is said to be "analogous to that of Theorems 4.4 and 5.4 and so is omitted", and the proof of 6.17 starts from 6.15 (4).

## Results

```lean
theorem counterexample : ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
    (f : X → Y), T35Space X ∧ CompactSpace Y ∧ T2Space Y ∧ ZeroDimMap f ∧ fWeight f = ℵ₀ ∧
      ¬ Cond2 f ℵ₀ ∧ ¬ Cond3 f ℵ₀ ∧ ¬ Cond4 f ℵ₀ ∧ ¬ Cond5 f ℵ₀ ∧
      ¬ HasZeroDimCompactification f (fun c => c ≤ ℵ₀)

theorem theorem_6_4_false : ¬ Theorem_6_4
theorem theorem_6_6_false : ¬ Theorem_6_6

theorem corrected (hf : ZeroDimMap f) {m : Cardinal.{u}} (hm : ℵ₀ ≤ m) :
    List.TFAE [clopenWeight f ≤ m, Cond2 f m, Cond3 f m, Cond4 f m, Cond5 f m,
      HasZeroDimCompactification f (fun c => c ≤ m)]

theorem theorem_6_4_compact (hc : CompactMap f) (hf : ZeroDimMap f) {m : Cardinal.{u}}
    (hm : ℵ₀ ≤ m) : List.TFAE [fWeight f ≤ m, Cond2 f m, Cond3 f m, Cond4 f m, Cond5 f m]

theorem theorem_6_4_small_base (hf : ZeroDimMap f) {m : Cardinal.{u}} (hm : ℵ₀ ≤ m)
    {𝓢 : Set (Set Y)} (hS : TopologicalSpace.IsTopologicalBasis 𝓢) (hSm : #𝓢 ≤ m) :
    List.TFAE [fWeight f ≤ m, Cond2 f m, Cond3 f m, Cond4 f m, Cond5 f m]

theorem corollary_6_5 (hf : Continuous f) (hX : Nonempty X) :
    List.TFAE [ZeroDimMap f, ∃ m, Cond2 f m, ∃ m, Cond3 f m, ∃ m, Cond4 f m, ∃ m, Cond5 f m]
```

In words:

* In ZFC there is a zero-dimensional map of a Tychonoff space to a compact Hausdorff space with `𝔚(f) = ℵ₀` that embeds in no countable partial product with fibre `D` (none of conditions 2, 3, 4, 5 holds for `𝔪 = ℵ₀`) and has no zero-dimensional compactification of countable weight. So the implications 1 ⇒ 2, 1 ⇒ 3, 1 ⇒ 4, 1 ⇒ 5 of Theorem 6.4 are false, and Theorem 6.6 is false.
* Let `clopenWeight f` be the least cardinality of an `f`-clopen base (one exists by Definition 6.2). For infinite `𝔪`, conditions 2-5 and the conclusion of Theorem 6.6 (with `≤ 𝔪`) are each equivalent to `clopenWeight f ≤ 𝔪`.
* Theorem 6.4 is true as printed for compact (perfect) maps `f`, and whenever the space `Y` has weight at most `𝔪`. The half 2-5 ⇒ 1 is always true (`weight_le_of_cond3`). Corollary 6.5, which has no cardinal bound, is true.

## The counterexample

`CSet` is the set of countable subsets of ℝ. A neighbourhood base at `A` consists of the intervals `[F, A] = {B : F ⊆ B ⊆ A}`, `F ⊆ A` finite. These sets are clopen, so `CSet` is a zero-dimensional Hausdorff space. Let `X = {(A, s) : s ∈ A} ⊂ CSet × ℝ` and `f(A, s) = A`. The compact base space is the Stone-Čech compactification of `CSet`; enlarging the base space changes neither bases nor `f`-clopen sets (`isMapBase_comp_iff`, `fclopen_comp_iff`).

* *`f` is zero-dimensional.* Near `A` one has `B ⊆ A`, and `A` is countable, so there are reals `c < d` outside `A` on both sides of any `s ∈ A` and close to it. The set `{(B, r) : B ⊆ A, c < r < d}` is clopen in `f⁻¹{B : B ⊆ A}`.
* *`𝔚(f) = ℵ₀`.* The sets `{(B, r) : a < r < b}`, `a, b ∈ ℚ`, are a functionally open base of `f`. A finite base is impossible, since `f` is a T₁-map with infinite fibres.
* *There is no countable `f`-clopen base.* Let `U` be clopen in `f⁻¹O`.
  1. Reflection (`reflect`): if `A` is closed off under a suitable countable-valued function of finite sets and `A ∈ O`, then `O` contains every large countable set. This is the pressing-down argument for countable sets. So either `A ∉ O` for all suitably closed-off `A`, or `O` contains all large sets.
  2. In the second case, for each real `s`, either all large `B` have `(B, s) ∈ U` or all large `B` have `(B, s) ∉ U` (`dichotomy`). The set of `s` of the first kind is open (`isOpen_eventually`): otherwise take `t_k → s` of the second kind, and a countable `B` that contains `s` and all `t_k` and is large enough for all of them at once. Then `(B, s) ∈ U` has a neighbourhood inside `U`, and it contains some `(B, t_k)`. By symmetry the set is clopen in ℝ, so it is empty or all of ℝ.
  3. For countably many `U` together choose one closed-off `A ⊇ {0, 2}` that is large enough. Every member of the family contains both of `(A, 0)`, `(A, 2)` or neither. But a base must have a member that contains `(A, 0)` and misses `(A, 2)`.
* *No embedding.* An embedding into a partial product with index set of size at most `𝔪` gives an `f`-clopen base of size at most `𝔪`: finite intersections of the preimages of the sets `pr_α⁻¹(O_α × {i})` (`clopenBase_of_embedding`). Of the bottom map of the embedding-morphism only continuity is used.
* *No compactification.* Let `g` be a compact zero-dimensional map with a base `𝓑` of size at most `𝔪`. For finite unions `V`, `V'` of members of `𝓑` take the largest open `R ⊆ Y` over which `V`, `V'` are disjoint and cover. The sets `V ∩ g⁻¹R` are a `g`-clopen base of size at most `𝔪` (`clopenBase_of_compact`). A base of a compactification restricts to `X`.

**Where the gap is** (my reading, since the published proof is omitted). For spaces, every base contains a base whose cardinality is the weight, so a zero-dimensional space of weight `𝔪` has a clopen base of cardinality `𝔪`. For maps this fails: in Definition 2.3 the neighbourhood `O_y` is free, there can be more than `𝔪` of them, and `f`-clopen sets over different `O_y` cannot always be glued.

## Definitions compared with the paper

| Paper | Lean |
|---|---|
| functionally open: complement of the zero set of a map to `I = [0,1]` | `FunctionallyOpen` |
| Def. 2.2, `f`-functionally open | `FFunctionallyOpen` |
| Def. 2.3, base for `f` | `IsMapBase` |
| Def. 2.4, `𝔚(f)` | `fWeight` (infimum of the cardinalities; for zero-dimensional maps the family is nonempty, `fWeight_set_nonempty`, so the infimum is attained) |
| Def. 3.1, `P(Y, Z, O)`: disjoint union of `Y \ O` and `O × Z`, topology generated by `p⁻¹Ω_Y ∪ Ω_{O×Z}` | `EPTP`, `EPTP.proj` and its topology |
| Def. 4.2, TPTP and its projection | `tptpProj` |
| Def. 5.1, FPTP over an inverse system, its projection to the limit, `S(Y, Σ)` | `InvSystem`, `.fan`, `.lim`, `.fanProj`, `.const` (`Σ` a nonempty directed preorder) |
| Section 2, homeomorphic embedding-morphism `{λ_T, λ_B}` | `EmbeddingMorphism` |
| Def. 6.1, 6.2, `f`-clopen, T₁-map, zero-dimensional | `FClopen`, `T1Map`, `ZeroDimMap` (includes `X ≠ ∅`) |
| compact = perfect: closed with compact fibres (p. 73) | `CompactMap` |
| compactification: `{dense homeomorphic embedding, id_Y}`-morphism into a compact map (p. 82) | `IsZeroDimCompactification` |
| `D`, the two-point discrete space | `Bool` |
| Theorems 6.4, 6.6 | `Theorem_6_4`, `Theorem_6_6` (spaces in `Type`, which is enough for a refutation) |

Non-vacuity: `theMap_zeroDim` and `theMap_fWeight` for the counterexample, `nonvacuous` for `ZeroDimMap` together with `CompactMap`.

## Prior art and searches (1 December 2026)

* Read in full: the Kokyuroku paper (page images) and pages 42-43 of the 2001 paper (page images). Read in part: the rest of Section 6 of the 2001 paper (text layer). The 2001 paper and its companion *The category MAP* ([PDF](https://ir.lib.shimane-u.ac.jp/3366/files/8709)) were searched as text for "problem", "question", "unknown", "zero-dim" and "clopen"; no open question was found.
* zbMATH Open has only an author summary for the 2001 paper ([Zbl record 1625540](https://zbmath.org/1625540)), with no remark on an error. It lists one citing document: A. C. Megaritis, *Embeddings of mappings via products and universal mappings*, Topology Proc. 65 (2025) 203-219 ([record](https://zbmath.org/8026034)). Only its first page and its zbMATH review are open. According to the review it treats classes of maps between spaces of weight κ, classes of maps into spaces of given covering dimension, and classes of maps into one space. **Its full text could not be read.**
* G. Nordo, *A brief survey on fibrewise general topology* ([arXiv:2003.13686](https://arxiv.org/abs/2003.13686)) and D. Georgiou, Y. Hattori, A. Megaritis, F. Sereti, *A study on dimensions of continuous mappings* ([doi:10.2478/tmmp-2025-0013](https://doi.org/10.2478/tmmp-2025-0013)): searched as text, no mention of Buhagiar, of zero-dimensional maps or of clopen sets.
* Queries: web search "Partial topological products in MAP zero-dimensional maps universal", "zero-dimensional map fibrewise f-clopen base weight counterexample", "zero-dimensional maps partial topological product error correction Buhagiar", "fibrewise zero-dimensional compactification f-clopen"; zbMATH "zero-dimensional maps fibrewise", "universal zero-dimensional map", "strongly zero-dimensional maps", "partial topological products", "compactifications of mappings Nordo", "zero-dimensional maps Musaev"; Crossref and arXiv with similar keywords. No correction, counterexample or statement of the repaired theorem was found. OpenAlex and Semantic Scholar refused the queries (rate limits).
* Not read: the Russian sources cited by the paper (Pasynkov 1984, 1994), Musaev's papers on zero-dimensional mappings, and the full text of Megaritis 2025. The repaired theorem is elementary and may be folklore.

## Scope

A `reduction`, not a `solution`: the catalogued paper asks no open question. The submission refutes two of its theorems (the universality theorem and the compactification theorem of Section 6) and proves exact corrected forms. The theorems of Sections 4 and 5 on Tychonoff and T₀ maps are not examined in Lean; the counterexample does not apply to them, because there the embedding is built from the base that defines the weight. Nothing is claimed about the results of the 2001 paper on strongly zero-dimensional maps.
