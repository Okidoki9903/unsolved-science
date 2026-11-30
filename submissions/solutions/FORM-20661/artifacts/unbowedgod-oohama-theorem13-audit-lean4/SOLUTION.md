# Audit of FORM-20661: Theorem 13 as printed contradicts Theorem 11 and Section 5.2

Source: Y. Oohama, *Study on Multiterminal Source Coding and Open Problems* (in Japanese), IEICE Fundamentals Review
Vol. 2 No. 2 (2008), pp. 40–52. All statements below were read from the published PDF.

## What Lean checks

1. `theorem13_contradicts_section52`. Theorem 13 is stated for any positive D₁, D₂ and prints the minimal sum rate as
   (1/2) log[(1−ρ²)(β*/2)/(D₁D₂)]. Section 5.2 says that for D₂ ≥ 1 the region equals R₁(D₁), and Theorem 11 says
   R₁(D₁) = R*(D₁). For all 0 < ρ² < 1 and 0 < D₁ < 1, the least sum rate over R*(D₁) is (1/2) log₂(1/D₁)
   (`regionStar_least`), which is strictly larger than the printed value at D₂ = 1.
2. `theorem13_ge_iff`. For ρ² < 1 and positive D₁, D₂, the printed value is at least (1/2) log₂(1/D₁) if and only if
   D₂ ≤ 1 − ρ² + ρ² D₁. This condition and its mirror image are missing from the statement.
3. `theorem13_negative`. At ρ² = 1/4, D₁ = D₂ = 4 the printed minimal sum rate is negative.
4. `eq7_mass`, `eq7_fixed_mass`. Distribution (7), used by the Körner–Marton example (Theorem 5), has total mass 1/2.
   The entries should be (1−p)/2 and p/2.
5. `eq15_wrong`, `eq23_normal_equations`. The coefficients μ_i = (γ/SNR_i) a_i of (15) do not satisfy the normal
   equations of (13), for example at a₁ = a₂ = 1/2. The coefficients γ SNR_i / a_i used in (23) do.

Items 1–3 concern how the theorem is printed. The underlying result of Wagner, Tavildar and Viswanath
(doi:10.1109/TIT.2008.920343) is a statement about the whole region R₁(D₁) ∩ R₂(D₂) ∩ R̃(D₁, D₂) and is not disputed.

## Status of the survey's open questions

Section 4.2 says the existence of examples where the Berger–Tung inner bound is not optimal "cannot be ruled out".
Such examples were given by Wagner, Kelly and Altuğ (doi:10.1109/TIT.2011.2145570). The general two-help-one and
rate-distortion region problems stay open, and nothing about them is claimed.
