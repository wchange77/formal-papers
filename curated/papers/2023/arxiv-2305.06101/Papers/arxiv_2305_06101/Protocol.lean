module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2305.06101v2,
   https://arxiv.org/abs/2305.06101, DOI: https://doi.org/10.1109/tit.2024.3425808. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06101.Combinators

import Mathlib.Algebra.BigOperators.Fin

/-!
# Two-Valued Equivalence, Convex Combinations, and Motivating Protocol

Formalizes weighted and rational convex combinations of finite protocols (Section III.E and
Section VIII), full two-valued universality and asymptotic equivalence (Section III.A,
Proposition 1), and the motivating `(1, 1 / 2)` systematic `{0, 1}` protocol (Section III.B)
under standard Lean axioms (`arXiv:2305.06101v2`).

## Main declarations

* Convex combinations (Sec. III.E / VIII): `isFeasible_weighted_combination`,
  `isSystematicFeasible_weighted_combination`, `isLinearDecFeasible_weighted_combination`,
  `isFeasible_pmOne_combination`, `isFeasible_rational_convex_combination`,
  `isSystematicFeasible_rational_convex_combination`,
  `isLinearDecFeasible_rational_convex_combination`, `isFeasible_pmOne_rational_convex_combination`.
* Two-valued equivalence & shared encoder (Sec. III.A, Prop. 1): `AccessProtocol.pmOneOfPair`,
  `AccessProtocol.toTwoValued`, `AccessProtocol.pairOfPmOne`,
  `AccessProtocol.pairOfPmOneOfAllOnes`, `isFeasible_pmOne_iff_pair`,
  `isSystematicFeasible_pmOne_iff_pair`, `isLinearDecFeasible_pmOne_iff_pair`,
  `isFeasible_pmOne_iff_twoValued`, `isSystematicFeasible_pmOne_iff_twoValued`,
  `isLinearDecFeasible_pmOne_iff_twoValued`, `isFeasible_pair_iff_pair`,
  `exists_shared_encoder_pair_of_pmOne`.
* Baseline `(1, 1 / 2)` protocol (Sec. III.B): `trivialZeroOneProtocol`,
  `isSystematicFeasible_zeroOne_one_half`, `isSystematicFeasible_pmOne_one_half`,
  `isFeasible_twoValued_one_half`.

## Source correspondence

Sections III.A (`\label{proposition:2equivalence}`, lines 418–450), III.B (line 453), III.E
(`\label{prop:combination}`, lines 673–687), and VIII (line 1281) of `Acess_full.tex`.
-/

public section

namespace Papers.arxiv_2305_06101

/-! ### 1. Weighted and rational convex combinations -/

/-- Weighted combination of two finite `AccessProtocol A` instances (`u, v > 0`) is `A`-feasible. -/
theorem isFeasible_weighted_combination {A : Set ℝ} {k₁ n₁ l₁ k₂ n₂ l₂ u v : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hu : 0 < u) (hv : 0 < v)
    (P₁ : AccessProtocol A k₁ n₁ l₁) (P₂ : AccessProtocol A k₂ n₂ l₂) :
    IsFeasible A (((u : ℝ) * n₁ + v * n₂) / (u * k₁ + v * k₂))
      (((u : ℝ) * l₁ + v * l₂) / (u * k₁ + v * k₂)) := by
  simpa [Nat.cast_add, Nat.cast_mul] using isFeasible_of_finite_protocol
    (add_pos (Nat.mul_pos hu hk₁) (Nat.mul_pos hv hk₂))
      ((P₁.blockRepeat u).blockDirectSum (P₂.blockRepeat v))

/-- Weighted combination of two systematic `AccessProtocol A` instances (`u, v > 0`) is
systematically `A`-feasible. -/
theorem isSystematicFeasible_weighted_combination {A : Set ℝ} {k₁ n₁ l₁ k₂ n₂ l₂ u v : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hu : 0 < u) (hv : 0 < v)
    {P₁ : AccessProtocol A k₁ n₁ l₁} {P₂ : AccessProtocol A k₂ n₂ l₂}
    (hP₁ : P₁.IsSystematic) (hP₂ : P₂.IsSystematic) :
    IsSystematicFeasible A (((u : ℝ) * n₁ + v * n₂) / (u * k₁ + v * k₂))
      (((u : ℝ) * l₁ + v * l₂) / (u * k₁ + v * k₂)) := by
  simpa [Nat.cast_add, Nat.cast_mul] using isSystematicFeasible_of_finite_protocol
    (add_pos (Nat.mul_pos hu hk₁) (Nat.mul_pos hv hk₂))
      ((hP₁.blockRepeat u).blockDirectSum (hP₂.blockRepeat v))

/-- Weighted combination of two linearly-decodable `AccessProtocol A` instances (`u, v > 0`) is
linear-decoding `A`-feasible. -/
theorem isLinearDecFeasible_weighted_combination {A : Set ℝ} {k₁ n₁ l₁ k₂ n₂ l₂ u v : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hu : 0 < u) (hv : 0 < v)
    {P₁ : AccessProtocol A k₁ n₁ l₁} {P₂ : AccessProtocol A k₂ n₂ l₂}
    (hP₁ : P₁.HasLinearDecoding) (hP₂ : P₂.HasLinearDecoding) :
    IsLinearDecFeasible A (((u : ℝ) * n₁ + v * n₂) / (u * k₁ + v * k₂))
      (((u : ℝ) * l₁ + v * l₂) / (u * k₁ + v * k₂)) := by
  simpa [Nat.cast_add, Nat.cast_mul] using isLinearDecFeasible_of_finite_protocol
    (add_pos (Nat.mul_pos hu hk₁) (Nat.mul_pos hv hk₂))
      ((hP₁.blockRepeat u).blockDirectSum (hP₂.blockRepeat v))

/-- Specialization of weighted protocol combination to `pmOneSet`. -/
theorem isFeasible_pmOne_combination {k₁ n₁ l₁ k₂ n₂ l₂ u v : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hu : 0 < u) (hv : 0 < v)
    (P₁ : AccessProtocol pmOneSet k₁ n₁ l₁) (P₂ : AccessProtocol pmOneSet k₂ n₂ l₂) :
    IsFeasible pmOneSet (((u : ℝ) * n₁ + v * n₂) / (u * k₁ + v * k₂))
      (((u : ℝ) * l₁ + v * l₂) / (u * k₁ + v * k₂)) :=
  isFeasible_weighted_combination hk₁ hk₂ hu hv P₁ P₂

private lemma rational_convex_comb_aux {P : ℝ → ℝ → Prop} {k₁ n₁ l₁ k₂ n₂ l₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : P ((n₁ : ℝ) / k₁) ((l₁ : ℝ) / k₁)) (h₂ : P ((n₂ : ℝ) / k₂) ((l₂ : ℝ) / k₂))
    (hcomb : ∀ u v : ℕ, 0 < u → 0 < v →
      P (((u : ℝ) * n₁ + v * n₂) / (u * k₁ + v * k₂))
        (((u : ℝ) * l₁ + v * l₂) / (u * k₁ + v * k₂)))
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    P ((lam : ℝ) * (n₁ / k₁) + (1 - (lam : ℝ)) * (n₂ / k₂))
      ((lam : ℝ) * (l₁ / k₁) + (1 - (lam : ℝ)) * (l₂ / k₂)) := by
  have hnum0 : 0 ≤ lam.num := Rat.num_nonneg.mpr hlam0
  have hnumle : lam.num ≤ lam.den := by
    have hq : (lam.num : ℚ) / lam.den ≤ 1 := by simpa [Rat.num_div_den] using hlam1
    exact_mod_cast (div_le_one (Nat.cast_pos.mpr lam.pos : (0 : ℚ) < lam.den)).mp hq
  let p : ℕ := lam.num.toNat; let q : ℕ := lam.den - p
  have hp_int : (p : ℤ) = lam.num := Int.toNat_of_nonneg hnum0
  have hpq : p + q = lam.den :=
    Nat.add_sub_of_le (by exact_mod_cast (hp_int ▸ hnumle : (p : ℤ) ≤ lam.den))
  have hlam_eq : (lam : ℝ) = (p : ℝ) / ((p + q : ℕ) : ℝ) := by
    have hp_rat : (p : ℚ) = (lam.num : ℚ) := by exact_mod_cast hp_int
    have hrat : lam = (p : ℚ) / (lam.den : ℚ) := by rw [hp_rat, Rat.num_div_den]
    calc (lam : ℝ) = (((p : ℚ) / (lam.den : ℚ) : ℚ) : ℝ) := congrArg (Rat.cast : ℚ → ℝ) hrat
      _ = (p : ℝ) / ((p + q : ℕ) : ℝ) := by rw [hpq]; push_cast; rfl
  by_cases hp0 : p = 0
  · have hlam_zero : (lam : ℝ) = 0 := by simp [hlam_eq, hp0]
    simpa [hlam_zero] using h₂
  · by_cases hq0 : q = 0
    · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
      have hlam_one : (lam : ℝ) = 1 := by simp [hlam_eq, hq0, hp_pos.ne']
      simpa [hlam_one] using h₁
    · have hc := hcomb (p * k₂) (q * k₁)
        (Nat.mul_pos (Nat.pos_of_ne_zero hp0) hk₂) (Nat.mul_pos (Nat.pos_of_ne_zero hq0) hk₁)
      have hk₁r : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁.ne'
      have hk₂r : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂.ne'
      have hpqr : (p : ℝ) + q ≠ 0 := by exact_mod_cast (hpq ▸ lam.pos : 0 < p + q).ne'
      have hratio : ∀ a b : ℕ, (((p * k₂ : ℕ) : ℝ) * a + ((q * k₁ : ℕ) : ℝ) * b) /
            (((p * k₂ : ℕ) : ℝ) * k₁ + ((q * k₁ : ℕ) : ℝ) * k₂) =
          (lam : ℝ) * (a / k₁) + (1 - (lam : ℝ)) * (b / k₂) := fun a b ↦ by
        rw [hlam_eq]; push_cast; field_simp [hk₁r, hk₂r, hpqr]; ring
      rw [hratio n₁ n₂, hratio l₁ l₂] at hc; exact hc

/-- Rational convex combination of two finite `AccessProtocol A` instances for `0 ≤ lam ≤ 1` is
`A`-feasible. -/
theorem isFeasible_rational_convex_combination {A : Set ℝ} {k₁ n₁ l₁ k₂ n₂ l₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (P₁ : AccessProtocol A k₁ n₁ l₁) (P₂ : AccessProtocol A k₂ n₂ l₂)
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsFeasible A ((lam : ℝ) * (n₁ / k₁) + (1 - (lam : ℝ)) * (n₂ / k₂))
      ((lam : ℝ) * (l₁ / k₁) + (1 - (lam : ℝ)) * (l₂ / k₂)) :=
  rational_convex_comb_aux hk₁ hk₂
    (isFeasible_of_finite_protocol hk₁ P₁) (isFeasible_of_finite_protocol hk₂ P₂)
    (fun _ _ hu hv ↦ isFeasible_weighted_combination hk₁ hk₂ hu hv P₁ P₂) hlam0 hlam1

/-- Rational convex combination of two systematic finite `AccessProtocol A` instances for
`0 ≤ lam ≤ 1` is systematically `A`-feasible. -/
theorem isSystematicFeasible_rational_convex_combination {A : Set ℝ} {k₁ n₁ l₁ k₂ n₂ l₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {P₁ : AccessProtocol A k₁ n₁ l₁} {P₂ : AccessProtocol A k₂ n₂ l₂}
    (hP₁ : P₁.IsSystematic) (hP₂ : P₂.IsSystematic)
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsSystematicFeasible A ((lam : ℝ) * (n₁ / k₁) + (1 - (lam : ℝ)) * (n₂ / k₂))
      ((lam : ℝ) * (l₁ / k₁) + (1 - (lam : ℝ)) * (l₂ / k₂)) :=
  rational_convex_comb_aux hk₁ hk₂
    (isSystematicFeasible_of_finite_protocol hk₁ hP₁)
    (isSystematicFeasible_of_finite_protocol hk₂ hP₂)
    (fun _ _ hu hv ↦ isSystematicFeasible_weighted_combination hk₁ hk₂ hu hv hP₁ hP₂) hlam0 hlam1

/-- Rational convex combination of two linearly-decodable finite `AccessProtocol A` instances for
`0 ≤ lam ≤ 1` is linear-decoding `A`-feasible. -/
theorem isLinearDecFeasible_rational_convex_combination {A : Set ℝ} {k₁ n₁ l₁ k₂ n₂ l₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {P₁ : AccessProtocol A k₁ n₁ l₁} {P₂ : AccessProtocol A k₂ n₂ l₂}
    (hP₁ : P₁.HasLinearDecoding) (hP₂ : P₂.HasLinearDecoding)
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsLinearDecFeasible A ((lam : ℝ) * (n₁ / k₁) + (1 - (lam : ℝ)) * (n₂ / k₂))
      ((lam : ℝ) * (l₁ / k₁) + (1 - (lam : ℝ)) * (l₂ / k₂)) :=
  rational_convex_comb_aux hk₁ hk₂
    (isLinearDecFeasible_of_finite_protocol hk₁ hP₁)
    (isLinearDecFeasible_of_finite_protocol hk₂ hP₂)
    (fun _ _ hu hv ↦ isLinearDecFeasible_weighted_combination hk₁ hk₂ hu hv hP₁ hP₂) hlam0 hlam1

/-- Specialization of rational convex combination to `pmOneSet`. -/
theorem isFeasible_pmOne_rational_convex_combination {k₁ n₁ l₁ k₂ n₂ l₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (P₁ : AccessProtocol pmOneSet k₁ n₁ l₁) (P₂ : AccessProtocol pmOneSet k₂ n₂ l₂)
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsFeasible pmOneSet ((lam : ℝ) * (n₁ / k₁) + (1 - (lam : ℝ)) * (n₂ / k₂))
      ((lam : ℝ) * (l₁ / k₁) + (1 - (lam : ℝ)) * (l₂ / k₂)) :=
  isFeasible_rational_convex_combination hk₁ hk₂ P₁ P₂ hlam0 hlam1

/-! ### 2. Two-value equivalence -/

private lemma tendsto_add_one_div_pair {k n l : ℕ → ℕ} {α β : ℝ} (hk : StrictMono k)
    (hlim : Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
      Filter.atTop (nhds (α, β))) :
    Filter.Tendsto
      (fun i ↦ (((n i + 1 : ℕ) : ℝ) / (k i : ℝ), ((l i + 1 : ℕ) : ℝ) / (k i : ℝ)))
      Filter.atTop (nhds (α, β)) := by
  have hinv : Filter.Tendsto (fun i ↦ (1 : ℝ) / (k i : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop)
  exact Filter.Tendsto.prodMk_nhds
    (by simpa [add_div] using ((continuous_fst.tendsto (α, β)).comp hlim).add hinv)
    (by simpa [add_div] using ((continuous_snd.tendsto (α, β)).comp hlim).add hinv)

private lemma exists_protocol_shift_iff (R₁ R₂ : ℕ → ℕ → ℕ → Prop) {α β : ℝ}
    (h12 : ∀ {k n l}, R₁ k n l → R₂ k (n + 1) (l + 1))
    (h21 : ∀ {k n l}, R₂ k n l → R₁ k (n + 1) (l + 1)) :
    (∃ k n l : ℕ → ℕ, StrictMono k ∧ (∀ i, R₁ (k i) (n i) (l i)) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / k i, (l i : ℝ) / k i)) Filter.atTop (nhds (α, β))) ↔
    (∃ k n l : ℕ → ℕ, StrictMono k ∧ (∀ i, R₂ (k i) (n i) (l i)) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / k i, (l i : ℝ) / k i)) Filter.atTop (nhds (α, β))) :=
  ⟨fun ⟨k, n, l, hk, hP, hlim⟩ ↦ ⟨k, fun i ↦ n i + 1, fun i ↦ l i + 1, hk,
    fun i ↦ h12 (hP i), tendsto_add_one_div_pair hk hlim⟩,
   fun ⟨k, n, l, hk, hP, hlim⟩ ↦ ⟨k, fun i ↦ n i + 1, fun i ↦ l i + 1, hk,
    fun i ↦ h21 (hP i), tendsto_add_one_div_pair hk hlim⟩⟩

private lemma exists_protocol_toTwoValued_iff (R₁ R₂ : ℕ → ℕ → ℕ → Prop) {α β : ℝ}
    (h12 : ∀ {k n l}, R₁ k n l → R₂ k (n + 1) (l + 1))
    (h21 : ∀ {k n l}, R₂ k n l → R₁ k n l) :
    (∃ k n l : ℕ → ℕ, StrictMono k ∧ (∀ i, R₁ (k i) (n i) (l i)) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / k i, (l i : ℝ) / k i)) Filter.atTop (nhds (α, β))) ↔
    (∃ k n l : ℕ → ℕ, StrictMono k ∧ (∀ i, R₂ (k i) (n i) (l i)) ∧
      Filter.Tendsto (fun i ↦ ((n i : ℝ) / k i, (l i : ℝ) / k i)) Filter.atTop (nhds (α, β))) :=
  ⟨fun ⟨k, n, l, hk, hP, hlim⟩ ↦ ⟨k, fun i ↦ n i + 1, fun i ↦ l i + 1, hk,
    fun i ↦ h12 (hP i), tendsto_add_one_div_pair hk hlim⟩,
   fun ⟨k, n, l, hk, hP, hlim⟩ ↦ ⟨k, n, l, hk, fun i ↦ h21 (hP i), hlim⟩⟩

private lemma hasLinearDecoding_snoc_insert_last {k n : ℕ}
    (enc : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (q : Finset (Fin n)) (μ' : Fin n → ℝ)
    (c d : ℝ) (hsupp' : ∀ i, i ∉ q → μ' i = 0) :
    ∃ μ : Fin (n + 1) → ℝ,
      (∀ idx, idx ∉ insert (Fin.last n) (q.map Fin.castSuccEmb) → μ idx = 0) ∧
      ∀ x : Fin k → ℝ, c * (∑ i ∈ q, μ' i * enc x i) + d * (∑ j : Fin k, x j) =
        ∑ idx ∈ insert (Fin.last n) (q.map Fin.castSuccEmb), μ idx * appendAllOnes enc x idx := by
  refine ⟨Fin.snoc (c • μ') d, fun idx hidx ↦ ?_, fun x ↦ ?_⟩
  · revert hidx; refine Fin.lastCases (by simp) (fun i hidx ↦ ?_) idx
    simp [hsupp' i fun hm ↦ hidx (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hm, rfl⟩))]
  · have hnotmem : Fin.last n ∉ q.map Fin.castSuccEmb := by simp
    rw [Finset.sum_insert hnotmem, Finset.sum_map]
    simp only [Fin.snoc_last, appendAllOnes_last, Fin.castSuccEmb_apply, Fin.snoc_castSucc,
      Pi.smul_apply, smul_eq_mul, appendAllOnes_castSucc, Finset.mul_sum]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def pmOneToPairVec (a b : ℝ) {k : ℕ}
    (w : {v : Fin k → ℝ // v ∈ coeffVectors pmOneSet k}) :
    {v : Fin k → ℝ // v ∈ coeffVectors ({a, b} : Set ℝ) k} :=
  ⟨fun j ↦ if w.1 j = 1 then a else b, mem_coeffVectors.mpr fun j ↦ by split_ifs <;> simp⟩

private noncomputable def toPmOneVec (a : ℝ) {k : ℕ} (w : Fin k → ℝ) :
    {v : Fin k → ℝ // v ∈ coeffVectors pmOneSet k} :=
  ⟨fun j ↦ if w j = a then 1 else -1, mem_coeffVectors.mpr fun j ↦ by split_ifs <;> simp⟩

private lemma sum_pmOne_affine_eq (a b : ℝ) {k : ℕ} (w x : Fin k → ℝ)
    (hw : ∀ j, w j = a ∨ w j = b) :
    ((a - b) / 2) * (∑ j : Fin k, (toPmOneVec a w).1 j * x j) +
      ((a + b) / 2) * (∑ j : Fin k, x j) = ∑ j : Fin k, w j * x j := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hw j with hj | hj
  · simp [toPmOneVec, hj]; ring
  · by_cases hja : w j = a
    · simp [toPmOneVec, hja]; ring
    · have hba : b ≠ a := hj ▸ hja; simp [toPmOneVec, hj, hba]; ring

/-- Convert an `{a, b}`-protocol (`a ≠ b`) into a `pmOneSet`-protocol using one extra server
storing `∑ j, x j` and one extra query. -/
noncomputable def AccessProtocol.pmOneOfPair {a b : ℝ} (hab : a ≠ b) {k n l : ℕ}
    (P : AccessProtocol {a, b} k n l) : AccessProtocol pmOneSet k (n + 1) (l + 1) where
  encode := appendAllOnes P.encode
  query w := insert (Fin.last n) ((P.query (pmOneToPairVec a b w)).map Fin.castSuccEmb)
  card_query_le w := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_map]; exact Nat.add_le_add_right (P.card_query_le _) 1
  decode w v :=
    let w' := pmOneToPairVec a b w
    (2 / (a - b)) *
        P.decode w' (fun i ↦ v ⟨Fin.castSucc i.1,
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)⟩) -
      ((a + b) / (a - b)) * v ⟨Fin.last n, Finset.mem_insert_self _ _⟩
  correct w x := by
    dsimp only; let w' := pmOneToPairVec a b w
    have hc : P.decode w' (fun i ↦ appendAllOnes P.encode x (Fin.castSucc i.1)) =
        ∑ j : Fin k, w'.1 j * x j := by simpa [appendAllOnes_castSucc] using P.correct w' x
    rw [hc, appendAllOnes_last]
    have hab0 : a - b ≠ 0 := sub_ne_zero.mpr hab
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases mem_pmOneSet.mp (mem_coeffVectors.mp w.2 j) with hj | hj
    · simp [w', pmOneToPairVec, hj, (by norm_num : (-1 : ℝ) ≠ 1)]; field_simp [hab0]; ring
    · simp [w', pmOneToPairVec, hj]; field_simp [hab0]; ring

@[simp]
theorem AccessProtocol.pmOneOfPair_encode {a b : ℝ} (hab : a ≠ b) {k n l : ℕ}
    (P : AccessProtocol {a, b} k n l) :
    (P.pmOneOfPair hab).encode = appendAllOnes P.encode := by rfl

/-- `pmOneOfPair` preserves systematicity. -/
theorem LinearCompProtocol.IsSystematic.pmOneOfPair {a b : ℝ} (hab : a ≠ b) {k n l : ℕ}
    {P : AccessProtocol {a, b} k n l} (hP : P.IsSystematic) :
    (P.pmOneOfPair hab).IsSystematic := by
  rw [LinearCompProtocol.isSystematic_iff] at hP ⊢
  obtain ⟨emb, he⟩ := hP; exact ⟨emb.trans Fin.castSuccEmb, fun x j ↦ by simp [he]⟩

/-- `pmOneOfPair` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.pmOneOfPair {a b : ℝ} (hab : a ≠ b) {k n l : ℕ}
    {P : AccessProtocol {a, b} k n l} (hP : P.HasLinearDecoding) :
    (P.pmOneOfPair hab).HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff] at hP ⊢; intro w
  obtain ⟨μ', hsupp', hdec'⟩ := hP (pmOneToPairVec a b w)
  obtain ⟨μ, hsupp, hsum⟩ := hasLinearDecoding_snoc_insert_last P.encode
    (P.query (pmOneToPairVec a b w)) μ' (2 / (a - b)) (-((a + b) / (a - b))) hsupp'
  refine ⟨μ, hsupp, fun x ↦ ?_⟩
  dsimp [AccessProtocol.pmOneOfPair]; simp only [appendAllOnes_castSucc, appendAllOnes_last]
  have hsx := hsum x; rw [← hdec' x] at hsx; rw [← hsx]; ring

/-- Convert any `pmOneSet`-protocol into a `TwoValuedProtocol` using one extra server storing
`∑ j, x j` and one extra query. -/
noncomputable def AccessProtocol.toTwoValued {k n l : ℕ}
    (P : AccessProtocol pmOneSet k n l) : TwoValuedProtocol k (n + 1) (l + 1) where
  encode := appendAllOnes P.encode
  query w :=
    let a := Classical.choose (mem_twoValuedVectors.mp w.2)
    insert (Fin.last n) ((P.query (toPmOneVec a w.1)).map Fin.castSuccEmb)
  card_query_le w := by
    dsimp only; refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_map]; exact Nat.add_le_add_right (P.card_query_le _) 1
  decode w v :=
    let hw := mem_twoValuedVectors.mp w.2
    let a := Classical.choose hw; let b := Classical.choose (Classical.choose_spec hw)
    ((a - b) / 2) *
        P.decode (toPmOneVec a w.1) (fun i ↦ v ⟨Fin.castSucc i.1,
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)⟩) +
      ((a + b) / 2) * v ⟨Fin.last n, Finset.mem_insert_self _ _⟩
  correct w x := by
    dsimp only
    let hw := mem_twoValuedVectors.mp w.2
    let a := Classical.choose hw; let b := Classical.choose (Classical.choose_spec hw)
    have hc : P.decode (toPmOneVec a w.1) (fun i ↦ appendAllOnes P.encode x (Fin.castSucc i.1)) =
        ∑ j : Fin k, (toPmOneVec a w.1).1 j * x j := by
      simpa [appendAllOnes_castSucc] using P.correct (toPmOneVec a w.1) x
    rw [hc, appendAllOnes_last]
    exact sum_pmOne_affine_eq a b w.1 x (Classical.choose_spec (Classical.choose_spec hw))

@[simp]
theorem AccessProtocol.toTwoValued_encode {k n l : ℕ} (P : AccessProtocol pmOneSet k n l) :
    P.toTwoValued.encode = appendAllOnes P.encode := by rfl

/-- `toTwoValued` preserves systematicity. -/
theorem LinearCompProtocol.IsSystematic.toTwoValued {k n l : ℕ}
    {P : AccessProtocol pmOneSet k n l} (hP : P.IsSystematic) :
    P.toTwoValued.IsSystematic := by
  rw [LinearCompProtocol.isSystematic_iff] at hP ⊢
  obtain ⟨emb, he⟩ := hP; exact ⟨emb.trans Fin.castSuccEmb, fun x j ↦ by simp [he]⟩

/-- `toTwoValued` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.toTwoValued {k n l : ℕ}
    {P : AccessProtocol pmOneSet k n l} (hP : P.HasLinearDecoding) :
    P.toTwoValued.HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff] at hP ⊢; intro w
  let hw := mem_twoValuedVectors.mp w.2
  let a := Classical.choose hw; let b := Classical.choose (Classical.choose_spec hw)
  obtain ⟨μ', hsupp', hdec'⟩ := hP (toPmOneVec a w.1)
  obtain ⟨μ, hsupp, hsum⟩ := hasLinearDecoding_snoc_insert_last P.encode
    (P.query (toPmOneVec a w.1)) μ' ((a - b) / 2) ((a + b) / 2) hsupp'
  refine ⟨μ, hsupp, fun x ↦ ?_⟩
  dsimp [AccessProtocol.toTwoValued]; simp only [appendAllOnes_castSucc, appendAllOnes_last]
  have hsx := hsum x; rw [← hdec' x] at hsx; exact hsx

/-- Specialize `P.toTwoValued` to `{a, b}`-computations with shared encoder
`appendAllOnes P.encode` (using one extra storage server and at most one extra query). -/
noncomputable def AccessProtocol.pairOfPmOne (a b : ℝ) {k n l : ℕ}
    (P : AccessProtocol pmOneSet k n l) : AccessProtocol {a, b} k (n + 1) (l + 1) :=
  P.toTwoValued.monoFamily (coeffVectors_pair_subset_twoValuedVectors a b k)

@[simp]
theorem AccessProtocol.pairOfPmOne_encode (a b : ℝ) {k n l : ℕ}
    (P : AccessProtocol pmOneSet k n l) :
    (P.pairOfPmOne a b).encode = appendAllOnes P.encode := by
  simp [AccessProtocol.pairOfPmOne]

/-- `pairOfPmOne` preserves systematicity. -/
theorem LinearCompProtocol.IsSystematic.pairOfPmOne (a b : ℝ) {k n l : ℕ}
    {P : AccessProtocol pmOneSet k n l} (hP : P.IsSystematic) :
    (P.pairOfPmOne a b).IsSystematic := by
  rw [AccessProtocol.pairOfPmOne, LinearCompProtocol.isSystematic_monoFamily_iff]
  exact hP.toTwoValued

/-- `pairOfPmOne` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.pairOfPmOne (a b : ℝ) {k n l : ℕ}
    {P : AccessProtocol pmOneSet k n l} (hP : P.HasLinearDecoding) :
    (P.pairOfPmOne a b).HasLinearDecoding := hP.toTwoValued.monoFamily

/-- When a `pmOneSet`-protocol `P` already stores `∑ j, x j` at some server (`P.HasAllOnesServer`),
its unchanged storage `P.encode` retrieves `{a, b}`-computations with at most `l + 1` queries and
zero additional storage servers. -/
noncomputable def AccessProtocol.pairOfPmOneOfAllOnes (a b : ℝ) {k n l : ℕ}
    (P : AccessProtocol pmOneSet k n l) (hall : P.HasAllOnesServer) :
    AccessProtocol {a, b} k n (l + 1) where
  encode := P.encode
  query w :=
    let idx := Classical.choose (LinearCompProtocol.hasAllOnesServer_iff.mp hall)
    insert idx (P.query (toPmOneVec a w.1))
  card_query_le w := by
    dsimp only
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (P.card_query_le _) 1)
  decode w v :=
    let idx := Classical.choose (LinearCompProtocol.hasAllOnesServer_iff.mp hall)
    ((a - b) / 2) * P.decode (toPmOneVec a w.1)
        (fun i ↦ v ⟨i.1, Finset.mem_insert_of_mem i.2⟩) +
      ((a + b) / 2) * v ⟨idx, Finset.mem_insert_self _ _⟩
  correct w x := by
    dsimp only
    let hspec := LinearCompProtocol.hasAllOnesServer_iff.mp hall
    rw [P.correct (toPmOneVec a w.1) x, Classical.choose_spec hspec x]
    exact sum_pmOne_affine_eq a b w.1 x (fun j ↦ by simpa using mem_coeffVectors.mp w.2 j)

@[simp]
theorem AccessProtocol.pairOfPmOneOfAllOnes_encode (a b : ℝ) {k n l : ℕ}
    (P : AccessProtocol pmOneSet k n l) (hall : P.HasAllOnesServer) :
    (P.pairOfPmOneOfAllOnes a b hall).encode = P.encode := by rfl

/-- `pairOfPmOneOfAllOnes` preserves systematicity. -/
theorem LinearCompProtocol.IsSystematic.pairOfPmOneOfAllOnes (a b : ℝ) {k n l : ℕ}
    {P : AccessProtocol pmOneSet k n l} (hall : P.HasAllOnesServer) (hP : P.IsSystematic) :
    (P.pairOfPmOneOfAllOnes a b hall).IsSystematic := by
  simpa [LinearCompProtocol.isSystematic_iff] using hP

/-- `pairOfPmOneOfAllOnes` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.pairOfPmOneOfAllOnes (a b : ℝ) {k n l : ℕ}
    {P : AccessProtocol pmOneSet k n l} (hall : P.HasAllOnesServer) (hP : P.HasLinearDecoding) :
    (P.pairOfPmOneOfAllOnes a b hall).HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff] at hP ⊢
  intro w
  let idx := Classical.choose (LinearCompProtocol.hasAllOnesServer_iff.mp hall)
  let w' := toPmOneVec a w.1
  obtain ⟨μ', hsupp', hdec'⟩ := hP w'
  refine ⟨fun i ↦ ((a - b) / 2) * μ' i + (if i = idx then (a + b) / 2 else 0),
    fun i hi ↦ ?_, fun x ↦ ?_⟩
  · have hne : i ≠ idx := fun h ↦ hi (h ▸ Finset.mem_insert_self _ _)
    have hnot : i ∉ P.query w' := fun h ↦ hi (Finset.mem_insert_of_mem h)
    simp [hne, hsupp' i hnot]
  · dsimp [AccessProtocol.pairOfPmOneOfAllOnes]
    have hsub : ∑ i ∈ insert idx (P.query w'), μ' i * P.encode x i =
        ∑ i ∈ P.query w', μ' i * P.encode x i :=
      (Finset.sum_subset (Finset.subset_insert _ _) fun i _ hi ↦ by simp [hsupp' i hi]).symm
    have hite : ∑ i ∈ insert idx (P.query w'),
        (if i = idx then (a + b) / 2 else 0) * P.encode x i =
        ((a + b) / 2) * P.encode x idx := by
      rw [Finset.sum_eq_single idx]
      · simp
      · intro i _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_insert_self _ _))
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsub, hite, ← hdec' x]

/-- Restricting any `TwoValuedProtocol k n l` to `pmOneSet` yields an
`AccessProtocol pmOneSet k n l` with identical parameters, encoder, systematicity, and linear
decoding. -/
def TwoValuedProtocol.toPmOne {k n l : ℕ} (P : TwoValuedProtocol k n l) :
    AccessProtocol pmOneSet k n l :=
  P.monoFamily (coeffVectors_pmOneSet_subset_twoValuedVectors k)

@[simp]
theorem TwoValuedProtocol.toPmOne_encode {k n l : ℕ} (P : TwoValuedProtocol k n l) :
    P.toPmOne.encode = P.encode := by simp [TwoValuedProtocol.toPmOne]

/-- `TwoValuedProtocol.toPmOne` preserves systematicity. -/
theorem LinearCompProtocol.isSystematic_toPmOne_iff {k n l : ℕ} (P : TwoValuedProtocol k n l) :
    P.toPmOne.IsSystematic ↔ P.IsSystematic :=
  LinearCompProtocol.isSystematic_monoFamily_iff _ P

/-- `TwoValuedProtocol.toPmOne` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.toPmOne {k n l : ℕ} {P : TwoValuedProtocol k n l}
    (hP : P.HasLinearDecoding) : P.toPmOne.HasLinearDecoding :=
  hP.monoFamily

/-- For any distinct `a, b : ℝ`, `(α, β)` is `pmOneSet`-feasible iff it is `{a, b}`-feasible. -/
theorem isFeasible_pmOne_iff_pair {a b : ℝ} (hab : a ≠ b) {α β : ℝ} :
    IsFeasible pmOneSet α β ↔ IsFeasible {a, b} α β := by
  rw [isFeasible_iff, isFeasible_iff, isFeasibleFamily_iff, isFeasibleFamily_iff]
  exact exists_protocol_shift_iff (fun k n l ↦ Nonempty (AccessProtocol pmOneSet k n l))
    (fun k n l ↦ Nonempty (AccessProtocol {a, b} k n l))
    (fun ⟨P⟩ ↦ ⟨AccessProtocol.pairOfPmOne a b P⟩) (fun ⟨P⟩ ↦ ⟨AccessProtocol.pmOneOfPair hab P⟩)

/-- For any distinct `a, b : ℝ`, `(α, β)` is systematically `pmOneSet`-feasible iff it is
systematically `{a, b}`-feasible. -/
theorem isSystematicFeasible_pmOne_iff_pair {a b : ℝ} (hab : a ≠ b) {α β : ℝ} :
    IsSystematicFeasible pmOneSet α β ↔ IsSystematicFeasible {a, b} α β := by
  rw [isSystematicFeasible_iff, isSystematicFeasible_iff]
  exact exists_protocol_shift_iff (fun k n l ↦ ∃ P : AccessProtocol pmOneSet k n l, P.IsSystematic)
    (fun k n l ↦ ∃ P : AccessProtocol {a, b} k n l, P.IsSystematic)
    (fun ⟨P, hP⟩ ↦ ⟨AccessProtocol.pairOfPmOne a b P, hP.pairOfPmOne a b⟩)
    (fun ⟨P, hP⟩ ↦ ⟨AccessProtocol.pmOneOfPair hab P, hP.pmOneOfPair hab⟩)

/-- For any distinct `a, b : ℝ`, `(α, β)` is linear-decoding `pmOneSet`-feasible iff it is
linear-decoding `{a, b}`-feasible. -/
theorem isLinearDecFeasible_pmOne_iff_pair {a b : ℝ} (hab : a ≠ b) {α β : ℝ} :
    IsLinearDecFeasible pmOneSet α β ↔ IsLinearDecFeasible {a, b} α β := by
  rw [isLinearDecFeasible_iff, isLinearDecFeasible_iff]
  exact exists_protocol_shift_iff
    (fun k n l ↦ ∃ P : AccessProtocol pmOneSet k n l, P.HasLinearDecoding)
    (fun k n l ↦ ∃ P : AccessProtocol {a, b} k n l, P.HasLinearDecoding)
    (fun ⟨P, hP⟩ ↦ ⟨AccessProtocol.pairOfPmOne a b P, hP.pairOfPmOne a b⟩)
    (fun ⟨P, hP⟩ ↦ ⟨AccessProtocol.pmOneOfPair hab P, hP.pmOneOfPair hab⟩)

/-- `(α, β)` is `pmOneSet`-feasible iff it is two-valued feasible. -/
theorem isFeasible_pmOne_iff_twoValued {α β : ℝ} :
    IsFeasible pmOneSet α β ↔ IsTwoValuedFeasible α β := by
  rw [isFeasible_iff, isTwoValuedFeasible_iff, isFeasibleFamily_iff, isFeasibleFamily_iff]
  exact exists_protocol_toTwoValued_iff (fun k n l ↦ Nonempty (AccessProtocol pmOneSet k n l))
    (fun k n l ↦ Nonempty (TwoValuedProtocol k n l))
    (fun ⟨P⟩ ↦ ⟨AccessProtocol.toTwoValued P⟩) (fun ⟨P⟩ ↦ ⟨TwoValuedProtocol.toPmOne P⟩)

/-- `(α, β)` is systematically `pmOneSet`-feasible iff it is asymptotically achievable by
systematic `TwoValuedProtocol` instances. -/
theorem isSystematicFeasible_pmOne_iff_twoValued {α β : ℝ} :
    IsSystematicFeasible pmOneSet α β ↔
      ∃ (k n l : ℕ → ℕ), StrictMono k ∧
        (∀ i, ∃ P : TwoValuedProtocol (k i) (n i) (l i), P.IsSystematic) ∧
        Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
          Filter.atTop (nhds (α, β)) := by
  rw [isSystematicFeasible_iff]
  exact exists_protocol_toTwoValued_iff
    (fun k n l ↦ ∃ P : AccessProtocol pmOneSet k n l, P.IsSystematic)
    (fun k n l ↦ ∃ P : TwoValuedProtocol k n l, P.IsSystematic)
    (fun ⟨P, hP⟩ ↦ ⟨AccessProtocol.toTwoValued P, hP.toTwoValued⟩)
    (fun ⟨P, hP⟩ ↦ ⟨TwoValuedProtocol.toPmOne P,
      (LinearCompProtocol.isSystematic_toPmOne_iff P).mpr hP⟩)

/-- `(α, β)` is linear-decoding `pmOneSet`-feasible iff it is asymptotically achievable by
linearly-decodable `TwoValuedProtocol` instances. -/
theorem isLinearDecFeasible_pmOne_iff_twoValued {α β : ℝ} :
    IsLinearDecFeasible pmOneSet α β ↔
      ∃ (k n l : ℕ → ℕ), StrictMono k ∧
        (∀ i, ∃ P : TwoValuedProtocol (k i) (n i) (l i), P.HasLinearDecoding) ∧
        Filter.Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (l i : ℝ) / (k i : ℝ)))
          Filter.atTop (nhds (α, β)) := by
  rw [isLinearDecFeasible_iff]
  exact exists_protocol_toTwoValued_iff
    (fun k n l ↦ ∃ P : AccessProtocol pmOneSet k n l, P.HasLinearDecoding)
    (fun k n l ↦ ∃ P : TwoValuedProtocol k n l, P.HasLinearDecoding)
    (fun ⟨P, hP⟩ ↦ ⟨AccessProtocol.toTwoValued P, hP.toTwoValued⟩)
    (fun ⟨P, hP⟩ ↦ ⟨TwoValuedProtocol.toPmOne P, hP.toPmOne⟩)

/-- Any two pairs of distinct real numbers have identical feasible `(α, β)` sets. -/
theorem isFeasible_pair_iff_pair {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) {α β : ℝ} :
    IsFeasible {a, b} α β ↔ IsFeasible {c, d} α β :=
  (isFeasible_pmOne_iff_pair hab).symm.trans (isFeasible_pmOne_iff_pair hcd)

/-- Proposition 1 (`Acess_full.tex`, lines 419–420): any `pmOneSet`-protocol `P` admits a shared
linear encoder `enc` on `n' ≤ n + 1` servers extending `P.encode` (`n' = n` if `P.HasAllOnesServer`,
otherwise `n + 1`) that simultaneously supports `{a, b}`-computations with at most `l + 1` queries
for every distinct `a, b : ℝ`, preserving systematicity and linear decoding. -/
theorem exists_shared_encoder_pair_of_pmOne {k n l : ℕ} (P : AccessProtocol pmOneSet k n l) :
    ∃ (n' : ℕ) (enc : (Fin k → ℝ) →ₗ[ℝ] (Fin n' → ℝ)),
      n' ≤ n + 1 ∧ (∃ emb : Fin n ↪ Fin n', ∀ x i, enc x (emb i) = P.encode x i) ∧
      ∀ a b : ℝ, a ≠ b → ∃ Q : AccessProtocol {a, b} k n' (l + 1),
        Q.encode = enc ∧ (P.IsSystematic → Q.IsSystematic) ∧
        (P.HasLinearDecoding → Q.HasLinearDecoding) := by
  by_cases hall : P.HasAllOnesServer
  · exact ⟨n, P.encode, Nat.le_succ n, ⟨Function.Embedding.refl _, fun _ _ ↦ rfl⟩,
      fun a b _ ↦ ⟨P.pairOfPmOneOfAllOnes a b hall,
        AccessProtocol.pairOfPmOneOfAllOnes_encode a b P hall,
        fun h ↦ h.pairOfPmOneOfAllOnes a b hall, fun h ↦ h.pairOfPmOneOfAllOnes a b hall⟩⟩
  · exact ⟨n + 1, appendAllOnes P.encode, le_rfl,
      ⟨Fin.castSuccEmb, fun x i ↦ appendAllOnes_castSucc P.encode x i⟩,
      fun a b _ ↦ ⟨P.pairOfPmOne a b, AccessProtocol.pairOfPmOne_encode a b P,
        fun h ↦ h.pairOfPmOne a b, fun h ↦ h.pairOfPmOne a b⟩⟩

/-! ### 3. Motivating `(1, 1 / 2)` protocol and non-vacuity witnesses -/

private noncomputable def zeroOneSupport {k : ℕ} (w : Fin k → ℝ) (c : ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ w j = c

private lemma card_zeroOneSupport_one_add_zero {k : ℕ}
    (w : {v : Fin k → ℝ // v ∈ coeffVectors ({0, 1} : Set ℝ) k}) :
    (zeroOneSupport w.1 1).card + (zeroOneSupport w.1 0).card = k := by
  have hdisj : Disjoint (zeroOneSupport w.1 1) (zeroOneSupport w.1 0) := by
    rw [Finset.disjoint_left]; intro j hj1 hj0
    simp only [zeroOneSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj0; linarith
  have hunion : zeroOneSupport w.1 1 ∪ zeroOneSupport w.1 0 = Finset.univ := by
    ext j; simp only [zeroOneSupport, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases (by simpa using mem_coeffVectors.mp w.2 j : w.1 j = 0 ∨ w.1 j = 1) with h0 | h1 <;>
      [exact Or.inr h0; exact Or.inl h1]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Motivating `{0, 1}`-protocol of dimension `k` using `k + 1` servers and at most `k / 2 + 1`
queries per computation. -/
noncomputable def trivialZeroOneProtocol (k : ℕ) :
    AccessProtocol {0, 1} k (k + 1) (k / 2 + 1) where
  encode := appendAllOnes LinearMap.id
  query w :=
    if (zeroOneSupport w.1 1).card ≤ k / 2 then (zeroOneSupport w.1 1).map Fin.castSuccEmb
    else insert (Fin.last k) ((zeroOneSupport w.1 0).map Fin.castSuccEmb)
  card_query_le w := by
    split_ifs with h
    · rw [Finset.card_map]; omega
    · have hsum := card_zeroOneSupport_one_add_zero w
      have hcard := Finset.card_insert_le (Fin.last k) ((zeroOneSupport w.1 0).map Fin.castSuccEmb)
      rw [Finset.card_map] at hcard; omega
  decode w v :=
    if h : (zeroOneSupport w.1 1).card ≤ k / 2 then
      ∑ j ∈ (zeroOneSupport w.1 1).attach,
        v ⟨Fin.castSucc j.1, by simp only [h, ↓reduceIte]; exact Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
    else
      v ⟨Fin.last k, by simp only [h, ↓reduceIte]; exact Finset.mem_insert_self _ _⟩ -
        ∑ j ∈ (zeroOneSupport w.1 0).attach,
          v ⟨Fin.castSucc j.1, by
            simp only [h, ↓reduceIte]
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩
  correct w x := by
    dsimp only; split_ifs with h
    · simp only [appendAllOnes_castSucc, LinearMap.id_apply]
      rw [Finset.sum_attach (zeroOneSupport w.1 1) x, zeroOneSupport, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases (by simpa using mem_coeffVectors.mp w.2 j : w.1 j = 0 ∨ w.1 j = 1) with h0 | h1
      · simp [h0, (by norm_num : (0 : ℝ) ≠ 1)]
      · simp [h1]
    · simp only [appendAllOnes_last, appendAllOnes_castSucc, LinearMap.id_apply]
      rw [Finset.sum_attach (zeroOneSupport w.1 0) x, zeroOneSupport, Finset.sum_filter,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases (by simpa using mem_coeffVectors.mp w.2 j : w.1 j = 0 ∨ w.1 j = 1) with h0 | h1
      · simp [h0]
      · simp [h1, (by norm_num : (1 : ℝ) ≠ 0)]

/-- `trivialZeroOneProtocol k` is systematic. -/
theorem isSystematic_trivialZeroOneProtocol (k : ℕ) : (trivialZeroOneProtocol k).IsSystematic :=
  LinearCompProtocol.isSystematic_iff.mpr
    ⟨Fin.castSuccEmb, fun x j ↦ appendAllOnes_castSucc LinearMap.id x j⟩

/-- `trivialZeroOneProtocol k` has linear decoding. -/
theorem hasLinearDecoding_trivialZeroOneProtocol (k : ℕ) :
    (trivialZeroOneProtocol k).HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff]; intro w
  by_cases h : (zeroOneSupport w.1 1).card ≤ k / 2
  · refine ⟨Fin.snoc (fun j ↦ if w.1 j = 1 then 1 else 0) 0, fun idx hidx ↦ ?_, fun x ↦ ?_⟩
    · revert hidx; refine Fin.lastCases (by simp) (fun j hidx ↦ ?_) idx
      have hj : w.1 j ≠ 1 := fun hj1 ↦ hidx <| by
        dsimp [trivialZeroOneProtocol]; simp only [h, ↓reduceIte]
        exact Finset.mem_map.mpr ⟨j, by simp [zeroOneSupport, hj1], rfl⟩
      simp [hj]
    · dsimp [trivialZeroOneProtocol]
      simp only [h, ↓reduceIte, Finset.sum_map,
        Finset.sum_attach (zeroOneSupport w.1 1) (fun j ↦ appendAllOnes LinearMap.id x j.castSucc)]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  · refine ⟨Fin.snoc (fun j ↦ if w.1 j = 0 then -1 else 0) 1, fun idx hidx ↦ ?_, fun x ↦ ?_⟩
    · revert hidx
      refine Fin.lastCases (fun hm ↦ False.elim (hm (by dsimp [trivialZeroOneProtocol]; simp [h])))
        (fun j hm ↦ ?_) idx
      have hj : w.1 j ≠ 0 := fun hj0 ↦ hm <| by
        dsimp [trivialZeroOneProtocol]; simp only [h, ↓reduceIte]
        exact Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨j, by simp [zeroOneSupport, hj0], rfl⟩)
      simp [hj]
    · have hnotmem : Fin.last k ∉ (zeroOneSupport w.1 0).map Fin.castSuccEmb := by simp
      dsimp [trivialZeroOneProtocol]; simp only [h, ↓reduceIte]
      rw [Finset.sum_insert hnotmem, Finset.sum_map,
        Finset.sum_attach (zeroOneSupport w.1 0) (fun j ↦ appendAllOnes LinearMap.id x j.castSucc)]
      simp only [Fin.snoc_last, one_mul, appendAllOnes_last, Fin.castSuccEmb_apply,
        Fin.snoc_castSucc, appendAllOnes_castSucc, LinearMap.id_apply, sub_eq_add_neg]
      congr 1; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]

/-- The pair `(1, 1 / 2)` is systematically `{0, 1}`-feasible. -/
theorem isSystematicFeasible_zeroOne_one_half : IsSystematicFeasible {0, 1} 1 (1 / 2) := by
  rw [isSystematicFeasible_iff]
  refine ⟨fun i ↦ i + 1, fun i ↦ i + 2, fun i ↦ (i + 1) / 2 + 1,
    fun _ _ hij ↦ Nat.add_lt_add_right hij 1,
    fun i ↦ ⟨trivialZeroOneProtocol (i + 1), isSystematic_trivialZeroOneProtocol (i + 1)⟩, ?_⟩
  have hinv : Filter.Tendsto (fun i : ℕ ↦ (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hn : Filter.Tendsto (fun i : ℕ ↦ ((i + 2 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
    have hfun : (fun i : ℕ ↦ ((i + 2 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) =
        fun i : ℕ ↦ 1 + 1 / ((i + 1 : ℕ) : ℝ) := funext fun i ↦ by push_cast; field_simp; ring
    rw [hfun]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hl : Filter.Tendsto (fun i : ℕ ↦ (((i + 1) / 2 + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    have hhi : Filter.Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) + 1 / ((i + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [le_div_iff₀ (by positivity)]
      linarith [show ((i + 1 : ℕ) : ℝ) ≤ 2 * (((i + 1) / 2 + 1 : ℕ) : ℝ) by
        exact_mod_cast (by omega : i + 1 ≤ 2 * ((i + 1) / 2 + 1))]
    · rw [div_le_iff₀ (by positivity)]; field_simp
      exact_mod_cast (by omega : ((i + 1) / 2 + 1) * 2 ≤ i + 1 + 2)
  exact hn.prodMk_nhds hl

/-- The pair `(1, 1 / 2)` is systematically `pmOneSet`-feasible (via `pmOneOfPair`). -/
theorem isSystematicFeasible_pmOne_one_half : IsSystematicFeasible pmOneSet 1 (1 / 2) :=
  (isSystematicFeasible_pmOne_iff_pair (by norm_num : (0 : ℝ) ≠ 1)).mpr
    isSystematicFeasible_zeroOne_one_half

/-- The pair `(1, 1 / 2)` is two-valued feasible. -/
theorem isFeasible_twoValued_one_half : IsTwoValuedFeasible 1 (1 / 2) :=
  isFeasible_pmOne_iff_twoValued.mp
    ((isFeasible_pmOne_iff_pair (by norm_num : (0 : ℝ) ≠ 1)).mpr
      isSystematicFeasible_zeroOne_one_half.isFeasible)

/-! ### 4. Intended-domain non-vacuity witnesses -/

/-- Concrete non-vacuity witness for `trivialZeroOneProtocol 4`. -/
theorem witness_trivialZeroOneProtocol_four :
    let w : Fin 4 → ℝ := ![1, 0, 1, 1]; let x : Fin 4 → ℝ := ![2, -3, 5, 7]
    ∃ hw : w ∈ coeffVectors ({0, 1} : Set ℝ) 4,
      ((trivialZeroOneProtocol 4).query ⟨w, hw⟩).card ≤ 3 ∧
      (trivialZeroOneProtocol 4).decode ⟨w, hw⟩
        (fun i ↦ (trivialZeroOneProtocol 4).encode x i.1) = 14 := by
  have hw : (![1, 0, 1, 1] : Fin 4 → ℝ) ∈ coeffVectors ({0, 1} : Set ℝ) 4 :=
    mem_coeffVectors.mpr fun j ↦ by fin_cases j <;> simp
  refine ⟨hw, by simpa using (trivialZeroOneProtocol 4).card_query_le ⟨_, hw⟩, ?_⟩
  rw [(trivialZeroOneProtocol 4).correct ⟨_, hw⟩ ![2, -3, 5, 7]]; norm_num [Fin.sum_univ_four]

/-- Concrete non-vacuity witness for `AccessProtocol.toTwoValued` via `pmOneOfPair`. -/
theorem witness_toTwoValued_four :
    let P2 : TwoValuedProtocol 4 7 5 :=
      ((trivialZeroOneProtocol 4).pmOneOfPair (by norm_num : (0 : ℝ) ≠ 1)).toTwoValued
    let w : Fin 4 → ℝ := ![3, -5, 3, -5]; let x : Fin 4 → ℝ := ![2, -3, 5, 7]
    ∃ hw : w ∈ twoValuedVectors 4,
      P2.IsSystematic ∧ P2.HasLinearDecoding ∧ (P2.query ⟨w, hw⟩).card ≤ 5 ∧
      P2.decode ⟨w, hw⟩ (fun i ↦ P2.encode x i.1) = 1 := by
  dsimp only
  have hw : (![3, -5, 3, -5] : Fin 4 → ℝ) ∈ twoValuedVectors 4 :=
    mem_twoValuedVectors.mpr ⟨3, -5, fun j ↦ by fin_cases j <;> simp⟩
  refine ⟨hw, ((isSystematic_trivialZeroOneProtocol 4).pmOneOfPair (by norm_num)).toTwoValued,
    ((hasLinearDecoding_trivialZeroOneProtocol 4).pmOneOfPair (by norm_num)).toTwoValued,
    (((trivialZeroOneProtocol 4).pmOneOfPair (by norm_num : (0 : ℝ) ≠ 1)).toTwoValued).card_query_le
      ⟨_, hw⟩, ?_⟩
  rw [(((trivialZeroOneProtocol 4).pmOneOfPair (by norm_num : (0 : ℝ) ≠ 1)).toTwoValued).correct
    ⟨_, hw⟩ ![2, -3, 5, 7]]
  norm_num [Fin.sum_univ_four]

end Papers.arxiv_2305_06101
