module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Klooster, Bent Nielsen, "On
   (in)consistency of M-estimators under contamination", arXiv:2502.09145,
   https://arxiv.org/abs/2502.09145. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09145.Assumptions
public import Papers.arxiv_2502_09145.QuantileProperties
public import Papers.arxiv_2502_09145.ScaleEstimators

/-!
# Counterexamples and Hypothesis Sharpness for Contaminated M-Estimation

Formal counterexamples demonstrating the necessity of omitted or misstated hypotheses in
`arXiv:2502.09145` (`main.tex`):

1. **Disproof of verbatim `\label{theorem-consistency}`**:
   `Papers.arxiv_2502_09145.counterexample_theorem_consistency` constructs a bounded redescending
   loss
   `ρ(x) = min (x ^ 2) 1`, deterministic errors `ε`, and a consistent scale estimator `σHat → 1`
   satisfying every hypothesis of `\label{assumption-rho}`, and `\label{theorem-consistency}`
   (with `0` the unique
   oracle minimizer for all `n ≥ 91`), yet every minimizer of `sampleLoss` equals `10` for all
   `n ≥ 1000`.
2. **Collapse of left-outlier proportion in verbatim `\label{assumption-igr-inconsistency}`**:
   `Papers.arxiv_2502_09145.not_pos_varrho_of_isAssumpScaleInconsistency` shows that the condition
   `ε_j > max_{i ∈ ζ n} |ε_i|` forces `ϱ = 0`.
3. **Disproof of `\label{prop-inconsistent-scale}(b)` for bounded-support good errors**:
   `Papers.arxiv_2502_09145.counterexample_mad_bounded_support` constructs i.i.d. `Uniform[-1, 1]`
   good
   errors and fixed outliers `11 / 10` satisfying verbatim `IsAssumpScaleInconsistency` and
   interior strict monotonicity of `F`, where `sampleMAD` converges in probability to
   `(13 / 30) * normMADConst ≠ (4 / 3) * normMADConst = consistencyFactorMAD (cdf Q) (3 / 5) 0`.
4. **Normalization sign note and necessity of interior strict monotonicity**:
   `Papers.arxiv_2502_09145.stdNormalQuantile_one_fourth_neg` records
   `(stdNormalQuantile (1 / 4))⁻¹ < 0 < normMADConst`, and
   `Papers.arxiv_2502_09145.not_tendstoInProb_median_of_plateau_cdf` constructs a continuous CDF
   with a
   median plateau at `1 / 2` across `[-1, 1]` whose sample median fails to converge in probability
   to `genInvCdf (cdf Q) (1 / 2) = -1`.

## Main declarations

- `Papers.arxiv_2502_09145.counterexample_theorem_consistency`
- `Papers.arxiv_2502_09145.not_pos_varrho_of_isAssumpScaleInconsistency`
- `Papers.arxiv_2502_09145.counterexample_mad_bounded_support`
- `Papers.arxiv_2502_09145.stdNormalQuantile_one_fourth_neg`
- `Papers.arxiv_2502_09145.not_tendstoInProb_median_of_plateau_cdf`

## Source correspondence

- Section 2.4 (`main.tex` line 162): `Papers.arxiv_2502_09145.stdNormalQuantile_one_fourth_neg`.
- `\label{theorem-consistency}` (`main.tex` lines 247–251, 616–617):
  `Papers.arxiv_2502_09145.counterexample_theorem_consistency`.
- `\label{assumption-igr-inconsistency}` (`main.tex` lines 346–347):
  `Papers.arxiv_2502_09145.not_pos_varrho_of_isAssumpScaleInconsistency`.
- `\label{prop-inconsistent-scale}` (`main.tex` lines 360, 793–798):
  `Papers.arxiv_2502_09145.counterexample_mad_bounded_support`,
  `Papers.arxiv_2502_09145.not_tendstoInProb_median_of_plateau_cdf`.

## Formalization Notes

Documents four statement discrepancies in `main.tex`
(`arXiv:2502.09145`) via explicit Lean counterexamples.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09145

/-! ### Shared probability and counting helpers -/

section Helpers

private lemma tendstoInProb_const_seq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInProb P (fun n _ ↦ a n) c := by
  rw [tendstoInProb_iff]
  refine fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_const_nhds (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [ha.eventually (Metric.ball_mem_nhds c hε)] with n hn
  rw [show {ω : Ω n | ε ≤ |a n - c|} = ∅ by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    simpa [Real.dist_eq] using hn, measure_empty]

private lemma tendstoInProb_unique {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → ℝ} {a b : ℝ}
    (ha : TendstoInProb P X a) (hb : TendstoInProb P X b) : a = b := by
  by_contra hne
  let δ : ℝ := |a - b| / 2
  have hδ : 0 < δ := half_pos (abs_sub_pos.mpr hne)
  have hsum : Tendsto (fun n ↦ P n {ω | δ ≤ |X n ω - a|} + P n {ω | δ ≤ |X n ω - b|})
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((tendstoInProb_iff _ _ _).mp ha δ hδ).add ((tendstoInProb_iff _ _ _).mp hb δ hδ)
  have hge (n : ℕ) : (1 : ℝ≥0∞) ≤ P n {ω | δ ≤ |X n ω - a|} + P n {ω | δ ≤ |X n ω - b|} :=
    measure_univ.symm.trans_le ((measure_mono fun ω _ ↦ by
      simp only [mem_union, mem_ofPred_eq]; by_contra hnot; push Not at hnot
      have htri : |a - b| ≤ |X n ω - a| + |X n ω - b| := by
        rw [show a - b = -(X n ω - a) + (X n ω - b) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      dsimp only [δ] at hnot; linarith).trans (measure_union_le _ _))
  exact one_ne_zero (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum hge) bot_le)

private lemma card_filter_lt (n m : ℕ) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = min m n := by
  rw [← Finset.card_range (min m n)]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ)) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr (lt_min hi i.isLt)
  · rw [Finset.mem_range, lt_min_iff] at hk
    exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩

private lemma card_filter_Ico (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < b)).card = b - a := by
  have heq : Finset.univ.filter (fun i : Fin n ↦ i.val < b) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < a) ∪
        Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < b) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hcard := congrArg Finset.card heq
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
    card_filter_lt, card_filter_lt, min_eq_left hbn, min_eq_left (hab.trans hbn)] at hcard
  omega

private lemma tendsto_ratio_mul_div (c d e : ℕ) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ ((c * (n / d) - e : ℕ) : ℝ) / (n : ℝ)) atTop
      (𝓝 ((c : ℝ) / (d : ℝ))) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlo : ∀ᶠ n : ℕ in atTop,
      (c : ℝ) / d - ((c : ℝ) + e) / (n : ℝ) ≤ ((c * (n / d) - e : ℕ) : ℝ) / (n : ℝ) := by
    refine eventually_atTop.mpr ⟨d * (e + 1), fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by
      have : 0 < d * (e + 1) := Nat.mul_pos hd (Nat.succ_pos e); omega)
    have hdiv : e + 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    rw [Nat.cast_sub (by nlinarith : e ≤ c * (n / d)), Nat.cast_mul, le_div_iff₀ hn_pos]
    have hmodR : (n : ℝ) - d < d * ((n / d : ℕ) : ℝ) := by
      have hmod : n < d * (n / d) + d := by
        have := Nat.div_add_mod n d; have := Nat.mod_lt n hd; omega
      have : (n : ℝ) < (d : ℝ) * ((n / d : ℕ) : ℝ) + d := by exact_mod_cast hmod
      linarith
    have h1 : ((c : ℝ) / d - ((c : ℝ) + e) / n) * n = (c : ℝ) * n / d - ((c : ℝ) + e) := by
      field_simp [hn_pos.ne', hdR.ne']
    have h2 : (c : ℝ) * n / d - (c : ℝ) ≤ (c : ℝ) * ((n / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hdR]; nlinarith
    linarith
  have hhi : ∀ᶠ n : ℕ in atTop,
      ((c * (n / d) - e : ℕ) : ℝ) / (n : ℝ) ≤ (c : ℝ) / d := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle1 : ((c * (n / d) - e : ℕ) : ℝ) ≤ (c : ℝ) * ((n / d : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (c * (n / d)) e
    have hle2R : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n d
    rw [div_le_iff₀ hn_pos]
    calc ((c * (n / d) - e : ℕ) : ℝ) ≤ (c : ℝ) * ((n / d : ℕ) : ℝ) := hle1
      _ = (c : ℝ) / d * (d * ((n / d : ℕ) : ℝ)) := by field_simp [hdR.ne']
      _ ≤ (c : ℝ) / d * n := mul_le_mul_of_nonneg_left hle2R (by positivity)
  have hlim_lo : Tendsto (fun n : ℕ ↦ (c : ℝ) / d - ((c : ℝ) + e) / (n : ℝ)) atTop
      (𝓝 ((c : ℝ) / d)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (c : ℝ) / d)).sub
      ((tendsto_const_nhds (x := (c : ℝ) + e)).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi

private lemma volume_real_Iic_inter_Icc (a b x : ℝ) :
    (volume.restrict (Set.Icc a b)).real (Set.Iic x) = max 0 (min (b - a) (x - a)) := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic x ∩ Set.Icc a b = Set.Icc a (min b x) by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, le_min h.2.2 h.1⟩,
        fun h ↦ ⟨h.2.trans (min_le_right _ _), h.1, h.2.trans (min_le_left _ _)⟩⟩,
    Real.volume_Icc, ENNReal.toReal_ofReal', max_comm]
  congr 1; rw [min_sub_sub_right]

end Helpers

/-! ### Disproof of verbatim `\label{theorem-consistency}` -/

section CounterexampleConsistency

private def cexRho (x : ℝ) : ℝ := min (x ^ 2) 1

private lemma abs_sq_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  rw [← sq_abs]; nlinarith [abs_nonneg x]

private lemma cexRho_eq_min_abs_sq (x : ℝ) : cexRho x = (min |x| 1) ^ 2 := by
  rw [cexRho]
  by_cases hx : |x| ≤ 1
  · rw [min_eq_left hx, sq_abs, min_eq_left (abs_sq_le_one hx)]
  · rw [min_eq_right (not_le.mp hx).le, one_pow,
      min_eq_right (by nlinarith [sq_abs x, not_le.mp hx])]

private lemma cexRho_eq_one {x : ℝ} (hx : 1 ≤ |x|) : cexRho x = 1 := by
  rw [cexRho, min_eq_right]; have h1 : 1 ≤ |x| ^ 2 := one_le_pow₀ hx; rwa [sq_abs] at h1

private lemma cexRho_pair_min {a x : ℝ} (h2a : 2 * a ^ 2 < 1) :
    2 * a ^ 2 ≤ cexRho (a - x) + cexRho (-a - x) := by
  by_cases hboth : |a - x| ≤ 1 ∧ |-a - x| ≤ 1
  · rw [cexRho, cexRho, min_eq_left (abs_sq_le_one hboth.1), min_eq_left (abs_sq_le_one hboth.2)]
    nlinarith [sq_nonneg x]
  · rw [not_and_or, not_le, not_le] at hboth
    rcases hboth with h | h
    · rw [cexRho_eq_one h.le]
      linarith [show 0 ≤ cexRho (-a - x) from le_min (sq_nonneg _) zero_le_one]
    · rw [cexRho_eq_one h.le]
      linarith [show 0 ≤ cexRho (a - x) from le_min (sq_nonneg _) zero_le_one]

private lemma isMEstimatorLoss_cexRho : IsMEstimatorLoss cexRho 1 1 0 := by
  rw [isMEstimatorLoss_iff]
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, by simp [cexRho],
    fun _ hx ↦ lt_min (sq_pos_of_ne_zero hx) zero_lt_one,
    by rw [show cexRho = fun x : ℝ ↦ min (x ^ 2) 1 from rfl]; fun_prop,
    fun x ↦ by simp [cexRho], fun _ hx _ _ hxy ↦ min_le_min_right 1 (pow_le_pow_left₀ hx hxy 2),
    fun _ hx ↦ by rw [zero_mul, add_zero]; exact cexRho_eq_one hx⟩

private lemma lipschitz_cexRho : ∀ x₁ x₂ : ℝ, |cexRho x₁ - cexRho x₂| ≤ 2 * |x₁ - x₂| := by
  intro x₁ x₂; rw [cexRho_eq_min_abs_sq, cexRho_eq_min_abs_sq]
  wlog hle : |x₁| ≤ |x₂| generalizing x₁ x₂
  · rw [abs_sub_comm (min |x₁| 1 ^ 2) (min |x₂| 1 ^ 2), abs_sub_comm x₁ x₂]
    exact this x₂ x₁ (not_le.mp hle).le
  let u : ℝ := min |x₁| 1
  let v : ℝ := min |x₂| 1
  have huv_abs : |u - v| ≤ abs (|x₁| - |x₂|) := by
    dsimp [u, v]
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_right 1 hle)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, min_def, min_def]
    split_ifs <;> linarith
  have hdiff : |u ^ 2 - v ^ 2| = (u + v) * |u - v| := by
    rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (le_min (abs_nonneg x₁) zero_le_one)
        (le_min (abs_nonneg x₂) zero_le_one))]
  rw [show min |x₁| 1 ^ 2 = u ^ 2 from rfl, show min |x₂| 1 ^ 2 = v ^ 2 from rfl, hdiff]
  exact mul_le_mul (by linarith [min_le_right |x₁| 1, min_le_right |x₂| 1])
    (huv_abs.trans (abs_abs_sub_abs_le_abs_sub x₁ x₂)) (abs_nonneg _) zero_le_two

private def cexZeta (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.val < 82 * (n / 91) - 1)

private lemma cexZeta_card (n : ℕ) : (cexZeta n).card = 82 * (n / 91) - 1 := by
  rw [cexZeta, card_filter_lt]; exact min_eq_left (by have := Nat.mul_div_le n 91; omega)

private lemma isContaminationIndexSeq_cexZeta : IsContaminationIndexSeq cexZeta (82 / 91) := by
  rw [isContaminationIndexSeq_iff]
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp_rw [cexZeta_card]; simpa using tendsto_ratio_mul_div 82 91 1 (by norm_num) (by norm_num)

private def cexEps (n : ℕ) (_ : ℝ) (i : Fin n) : ℝ :=
  let k := n / 91
  if i.val < 25 * k then 3 / 5
  else if i.val < 50 * k then -3 / 5
  else if i.val < 82 * k - 1 then 10
  else n

private def cexSigmaHat (n : ℕ) (_ : ℝ) : ℝ := 1 - (√((n : ℝ) + 1))⁻¹

private def cexRhoTilde (α : ℝ) : ℝ := (50 / 82) * min (9 / (25 * α ^ 2)) 1 + 32 / 82

private lemma sum_cexZeta {n : ℕ} (hn : 91 ≤ n) (ω : ℝ) (g : ℝ → ℝ) :
    let k := n / 91
    ∑ i ∈ cexZeta n, g (cexEps n ω i) =
      (25 * k : ℕ) * g (3 / 5) + (25 * k : ℕ) * g (-3 / 5) + (32 * k - 1 : ℕ) * g 10 := by
  intro k
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le (by norm_num : 0 < 91)).mpr (by omega)
  have hkn : 91 * k ≤ n := Nat.mul_div_le n 91
  let A := Finset.univ.filter (fun i : Fin n ↦ i.val < 25 * k)
  let B := Finset.univ.filter (fun i : Fin n ↦ 25 * k ≤ i.val ∧ i.val < 50 * k)
  let C := Finset.univ.filter (fun i : Fin n ↦ 50 * k ≤ i.val ∧ i.val < 82 * k - 1)
  have hpart : cexZeta n = A ∪ (B ∪ C) := by
    ext i; simp only [cexZeta, A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]; omega
  rw [hpart, Finset.sum_union (Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
       Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩),
    Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
  have hsA : ∑ i ∈ A, g (cexEps n ω i) = (25 * k : ℕ) * g (3 / 5) := by
    have hA : ∀ i ∈ A, g (cexEps n ω i) = g (3 / 5) := fun i hi ↦ by
      rw [Finset.mem_filter] at hi; simp [cexEps, k, hi.2]
    rw [Finset.sum_congr rfl hA, Finset.sum_const, nsmul_eq_mul,
      show A.card = 25 * k from by rw [card_filter_lt]; exact min_eq_left (by omega)]
  have hsB : ∑ i ∈ B, g (cexEps n ω i) = (25 * k : ℕ) * g (-3 / 5) := by
    have hB : ∀ i ∈ B, g (cexEps n ω i) = g (-3 / 5) := fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      have h1 : ¬ i.val < 25 * k := by omega
      simp [cexEps, k, h1, hi.2.2]
    rw [Finset.sum_congr rfl hB, Finset.sum_const, nsmul_eq_mul,
      show B.card = 25 * k from by
        rw [card_filter_Ico n (25 * k) (50 * k) (by omega) (by omega)]; omega]
  have hsC : ∑ i ∈ C, g (cexEps n ω i) = (32 * k - 1 : ℕ) * g 10 := by
    have hC : ∀ i ∈ C, g (cexEps n ω i) = g 10 := fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      have h1 : ¬ i.val < 25 * k := by omega
      have h2 : ¬ i.val < 50 * k := by omega
      simp [cexEps, k, h1, h2, hi.2.2]
    rw [Finset.sum_congr rfl hC, Finset.sum_const, nsmul_eq_mul,
      show C.card = 32 * k - 1 from by
        rw [card_filter_Ico n (50 * k) (82 * k - 1) (by omega) (by omega)]; omega]
  rw [hsA, hsB, hsC, add_assoc]

private lemma sum_univ_cexEps {n : ℕ} (ω : ℝ) (g : ℝ → ℝ) :
    let k := n / 91
    ∑ i : Fin n, g (cexEps n ω i) =
      ∑ i ∈ cexZeta n, g (cexEps n ω i) + (n - (82 * k - 1) : ℕ) * g n := by
  intro k
  rw [← Finset.sum_sdiff (s₁ := cexZeta n) (s₂ := Finset.univ)
    (f := fun i ↦ g (cexEps n ω i)) (Finset.subset_univ _), add_comm]
  congr 1
  have hconst : ∀ i ∈ Finset.univ \ cexZeta n, g (cexEps n ω i) = g n := fun i hi ↦ by
    rw [Finset.mem_sdiff, cexZeta, Finset.mem_filter] at hi
    have hge : 82 * k - 1 ≤ i.val := by by_contra! hlt; exact hi.2 ⟨Finset.mem_univ i, hlt⟩
    have h1 : ¬ i.val < 25 * k := by omega
    have h2 : ¬ i.val < 50 * k := by omega
    have h3 : ¬ i.val < 82 * k - 1 := by omega
    simp [cexEps, k, h1, h2, h3]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    cexZeta_card]

private lemma isAssumpBoundedness_cex :
    IsAssumpBoundedness (fun _ : ℕ ↦ gaussianReal 0 1) cexEps cexSigmaHat cexZeta cexRho
      1 1 cexRhoTilde := by
  let P : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hsig : TendstoInProb P cexSigmaHat (1 * 1) := by
    rw [one_mul]
    have ht : Tendsto (fun n : ℕ ↦ √((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp ht)
    rw [sub_zero] at hsub
    exact tendstoInProb_const_seq P (hsub.congr fun _ ↦ rfl)
  have hsq : BoundedInProb P
      (fun n ω ↦ ((cexZeta n).card : ℝ)⁻¹ * ∑ i ∈ cexZeta n, (cexEps n ω i) ^ 2) := by
    rw [boundedInProb_iff]
    refine fun _ _ ↦ ⟨41, by norm_num, eventually_atTop.mpr ⟨91, fun n hn ↦ ?_⟩⟩
    rw [show {ω : ℝ | (41 : ℝ) <
        |((cexZeta n).card : ℝ)⁻¹ * ∑ i ∈ cexZeta n, (cexEps n ω i) ^ 2|} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have hk : 1 ≤ n / 91 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 91)).mpr (by omega)
      have hcard : (cexZeta n).card = 82 * (n / 91) - 1 := cexZeta_card n
      have hcard_pos : (0 : ℝ) < (cexZeta n).card := by
        rw [hcard]; exact_mod_cast (by omega : 0 < 82 * (n / 91) - 1)
      rw [sum_cexZeta hn ω (fun x ↦ x ^ 2),
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hcard_pos.le) (by positivity)),
        inv_mul_le_iff₀ hcard_pos, hcard, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hkR : (1 : ℝ) ≤ (n / 91 : ℕ) := by exact_mod_cast hk
      push_cast; nlinarith, measure_empty]
    exact bot_le
  have hcont : ContinuousOn cexRhoTilde (Metric.ball 1 (1 / 4)) := fun α hα ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα
    have hα0 : 0 < α := by linarith
    have hdiv : ContinuousAt (fun t : ℝ ↦ 9 / (25 * t ^ 2)) α :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity)
    exact ContinuousAt.continuousWithinAt
      (((hdiv.min continuousAt_const).const_mul _).add continuousAt_const)
  have hunif : ∀ η > 0, Tendsto (fun n ↦ P n {ω | ∃ α ∈ Metric.ball 1 (1 / 4),
      η ≤ |((cexZeta n).card : ℝ)⁻¹ * ∑ i ∈ cexZeta n, cexRho (cexEps n ω i / α) -
        cexRhoTilde α|}) atTop (𝓝 0) := by
    intro η hη; obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨91 * (K + 1), fun n hn ↦ ?_⟩)
    have hn91 : 91 ≤ n := by omega
    have hk : K + 1 ≤ n / 91 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 91)).mpr (by linarith)
    have hk1 : 1 ≤ n / 91 := by omega
    rw [show {ω : ℝ | ∃ α ∈ Metric.ball 1 (1 / 4),
        η ≤ |((cexZeta n).card : ℝ)⁻¹ * ∑ i ∈ cexZeta n, cexRho (cexEps n ω i / α) -
          cexRhoTilde α|} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
      intro α hα; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα
      have hα_pos : 0 < α := by linarith
      have h10 : cexRho (10 / α) = 1 := cexRho_eq_one (by
        rw [abs_of_pos (div_pos (by norm_num) hα_pos), one_le_div hα_pos]; linarith)
      rw [sum_cexZeta hn91 ω (fun x ↦ cexRho (x / α)),
        show cexRho ((3 / 5) / α) = min (9 / (25 * α ^ 2)) 1 by rw [cexRho]; congr 1; ring,
        show cexRho ((-3 / 5) / α) = min (9 / (25 * α ^ 2)) 1 by rw [cexRho]; congr 1; ring, h10]
      let u : ℝ := min (9 / (25 * α ^ 2)) 1
      have hcard : ((cexZeta n).card : ℝ) = 82 * ((n / 91 : ℕ) : ℝ) - 1 := by
        rw [cexZeta_card, Nat.cast_sub (by omega)]; push_cast; ring
      have hcard_pos : 0 < 82 * ((n / 91 : ℕ) : ℝ) - 1 := by
        linarith [show (1 : ℝ) ≤ (n / 91 : ℕ) by exact_mod_cast hk1]
      have hdiff_eq : ((cexZeta n).card : ℝ)⁻¹ *
          (((25 * (n / 91) : ℕ) : ℝ) * u + ((25 * (n / 91) : ℕ) : ℝ) * u +
            ((32 * (n / 91) - 1 : ℕ) : ℝ) * 1) - cexRhoTilde α =
          50 * (u - 1) / (82 * (82 * ((n / 91 : ℕ) : ℝ) - 1)) := by
        rw [cexRhoTilde, hcard, Nat.cast_sub (by omega : 1 ≤ 32 * (n / 91))]
        push_cast; field_simp [hcard_pos.ne']; ring
      rw [hdiff_eq, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 50),
        abs_of_pos (by positivity : 0 < 82 * (82 * ((n / 91 : ℕ) : ℝ) - 1)),
        div_lt_iff₀ (by positivity : 0 < 82 * (82 * ((n / 91 : ℕ) : ℝ) - 1))]
      have habs_u : |u - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [le_min (by positivity : 0 ≤ 9 / (25 * α ^ 2)) zero_le_one],
          by linarith [min_le_right (9 / (25 * α ^ 2)) 1]⟩
      have hkR : (K : ℝ) + 1 ≤ (n / 91 : ℕ) := by exact_mod_cast hk
      have h1K : 1 < (K : ℝ) * η := (div_lt_iff₀ hη).mp hK
      have hk_bound : 50 * (K : ℝ) ≤ 82 * (82 * ((n / 91 : ℕ) : ℝ) - 1) := by nlinarith
      nlinarith, measure_empty]
  rw [isAssumpBoundedness_iff]
  exact ⟨zero_lt_one, hsig, hsq, 1 / 4, by norm_num, hcont, hunif⟩

private lemma cexZeta_unique_min {n : ℕ} (hn : 91 ≤ n) (ω : ℝ) :
    IsMinOn (fun m ↦ ∑ i ∈ cexZeta n, cexRho ((0 + 1 * cexEps n ω i - m) / (1 * 1)))
      Set.univ 0 ∧
    ∀ μ : ℝ, IsMinOn (fun m ↦ ∑ i ∈ cexZeta n, cexRho ((0 + 1 * cexEps n ω i - m) / (1 * 1)))
      Set.univ μ → μ = 0 := by
  rw [show (fun m : ℝ ↦ ∑ i ∈ cexZeta n, cexRho ((0 + 1 * cexEps n ω i - m) / (1 * 1))) =
      fun m : ℝ ↦ ∑ i ∈ cexZeta n, cexRho (cexEps n ω i - m) by
    ext m; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ring]
  let f : ℝ → ℝ := fun m ↦ ∑ i ∈ cexZeta n, cexRho (cexEps n ω i - m)
  have hk : 1 ≤ n / 91 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 91)).mpr (by omega)
  have hkR : (1 : ℝ) ≤ (n / 91 : ℕ) := by exact_mod_cast hk
  have hf_val (m : ℝ) : f m =
      (25 * ((n / 91 : ℕ) : ℝ)) * (cexRho (3 / 5 - m) + cexRho (-3 / 5 - m)) +
        (32 * ((n / 91 : ℕ) : ℝ) - 1) * cexRho (10 - m) := by
    dsimp [f]
    rw [sum_cexZeta hn ω (fun x ↦ cexRho (x - m)), Nat.cast_sub (by omega : 1 ≤ 32 * (n / 91))]
    push_cast; ring
  have hf0 : f 0 = 50 * ((n / 91 : ℕ) : ℝ) - 1 := by
    rw [hf_val 0, sub_zero, sub_zero, sub_zero, cexRho, cexRho, min_eq_left (by norm_num),
      min_eq_left (by norm_num), cexRho_eq_one (by norm_num)]; ring
  have hstrict : ∀ m : ℝ, m ≠ 0 → f 0 < f m := by
    intro m hm; rw [hf0, hf_val m]
    by_cases h10 : |10 - m| < 1
    · have hm9 : 9 < m := by linarith [(abs_lt.mp h10).2]
      rw [cexRho_eq_one (by rw [abs_of_neg (by linarith)]; linarith),
        cexRho_eq_one (by rw [abs_of_neg (by linarith)]; linarith)]
      linarith [mul_nonneg (by linarith : 0 ≤ 32 * ((n / 91 : ℕ) : ℝ) - 1)
        (isMEstimatorLoss_cexRho.nonneg (10 - m))]
    · rw [cexRho_eq_one (not_lt.mp h10)]
      have hpair : 18 / 25 < cexRho (3 / 5 - m) + cexRho (-3 / 5 - m) := by
        by_cases hpos : |3 / 5 - m| ≤ 1 ∧ |-3 / 5 - m| ≤ 1
        · rw [cexRho, cexRho, min_eq_left (abs_sq_le_one hpos.1),
            min_eq_left (abs_sq_le_one hpos.2)]
          nlinarith [sq_pos_of_ne_zero hm]
        · rw [not_and_or, not_le, not_le] at hpos
          rcases hpos with h | h
          · rw [cexRho_eq_one h.le]; linarith [isMEstimatorLoss_cexRho.nonneg (-3 / 5 - m)]
          · rw [cexRho_eq_one h.le]; linarith [isMEstimatorLoss_cexRho.nonneg (3 / 5 - m)]
      nlinarith
  exact ⟨fun m _ ↦ (eq_or_ne m 0).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hstrict m h).le,
    fun μ hμ ↦ by_contra fun hne ↦ (hstrict μ hne).not_ge (hμ (Set.mem_univ 0))⟩

private lemma sampleLoss_cex_unique_min {n : ℕ} (hn : 1000 ≤ n) (ω : ℝ) :
    IsMinOn (sampleLoss cexRho (cexEps n ω) (cexSigmaHat n ω)) Set.univ 10 ∧
    ∀ μ : ℝ, IsMinOn (sampleLoss cexRho (cexEps n ω) (cexSigmaHat n ω)) Set.univ μ → μ = 10 := by
  have hn91 : 91 ≤ n := by omega
  let k : ℕ := n / 91
  have hk10 : 10 ≤ k := (Nat.le_div_iff_mul_le (by norm_num : 0 < 91)).mpr (by omega)
  have hkR : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
  have hnR : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnk : n ≤ 91 * k + 90 := by
    have := Nat.div_add_mod n 91; have := Nat.mod_lt n (by norm_num : 0 < 91); omega
  let s : ℝ := cexSigmaHat n ω
  have hsqrt_gt : 30 < √((n : ℝ) + 1) := by
    rw [show (30 : ℝ) = √(30 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsqrt_lt : √((n : ℝ) + 1) < 18 * (k : ℝ) := by
    have hnkR : (n : ℝ) ≤ 91 * (k : ℝ) + 90 := by exact_mod_cast hnk
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 18 * (k : ℝ))]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hs_lo : 29 / 30 < s := by
    dsimp [s, cexSigmaHat]
    have : (√((n : ℝ) + 1))⁻¹ < 1 / 30 := inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    linarith
  have hs_lt1 : s < 1 := by
    dsimp [s, cexSigmaHat]; linarith [inv_pos.mpr (by linarith : 0 < √((n : ℝ) + 1))]
  have hs_pos : 0 < s := by linarith
  have hk_gap : 1 < 18 * (k : ℝ) * (1 - s) := by
    rw [show 1 - s = (√((n : ℝ) + 1))⁻¹ by dsimp [s, cexSigmaHat]; ring,
      lt_mul_inv_iff₀ (by linarith)]
    linarith
  have hk_sq_gap : 18 * (k : ℝ) + 1 < 18 * (k : ℝ) / s ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hs_pos)]
    nlinarith [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
  let mOut : ℕ := n - (82 * k - 1)
  have hmOut_le : (mOut : ℝ) ≤ 9 * (k : ℝ) + 91 := by exact_mod_cast (by omega : mOut ≤ 9 * k + 91)
  have hR_val (μ : ℝ) : sampleLoss cexRho (cexEps n ω) s μ =
      (25 * (k : ℝ)) * (cexRho ((3 / 5 - μ) / s) + cexRho ((-3 / 5 - μ) / s)) +
        (32 * (k : ℝ) - 1) * cexRho ((10 - μ) / s) + (mOut : ℝ) * cexRho (((n : ℝ) - μ) / s) := by
    rw [sampleLoss_apply, sum_univ_cexEps ω (fun x ↦ cexRho ((x - μ) / s)),
      sum_cexZeta hn91 ω (fun x ↦ cexRho ((x - μ) / s)), Nat.cast_sub (by omega : 1 ≤ 32 * k)]
    push_cast; ring
  have h_one {x : ℝ} (hx : s ≤ |x|) : cexRho (x / s) = 1 :=
    cexRho_eq_one (by rwa [abs_div, abs_of_pos hs_pos, one_le_div hs_pos])
  have hR10 : sampleLoss cexRho (cexEps n ω) s 10 = 50 * (k : ℝ) + (mOut : ℝ) := by
    rw [hR_val 10, h_one (by rw [abs_of_neg (by norm_num)]; linarith),
      h_one (by rw [abs_of_neg (by norm_num)]; linarith),
      show cexRho ((10 - 10) / s) = 0 by simp [cexRho],
      h_one (by rw [abs_of_nonneg (by linarith)]; linarith)]; ring
  have hstrict : ∀ μ : ℝ, μ ≠ 10 →
      sampleLoss cexRho (cexEps n ω) s 10 < sampleLoss cexRho (cexEps n ω) s μ := by
    intro μ hμ; rw [hR10, hR_val μ]
    by_cases hμ10 : |10 - μ| < s
    · have hμ_lo : 9 < μ := by linarith [(abs_lt.mp hμ10).2]
      have hμ_hi : μ < 11 := by linarith [(abs_lt.mp hμ10).1]
      have hc1 : cexRho ((3 / 5 - μ) / s) = 1 := h_one (by rw [abs_of_neg (by linarith)]; linarith)
      have hc2 : cexRho ((-3 / 5 - μ) / s) = 1 := h_one (by rw [abs_of_neg (by linarith)]; linarith)
      have hc4 : cexRho (((n : ℝ) - μ) / s) = 1 :=
        h_one (by rw [abs_of_nonneg (by linarith)]; linarith)
      rw [hc1, hc2, hc4]
      have hc3 : 0 < cexRho ((10 - μ) / s) :=
        isMEstimatorLoss_cexRho.pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hμ.symm) hs_pos.ne')
      nlinarith [show 0 < 32 * (k : ℝ) - 1 by linarith]
    · rw [h_one (not_lt.mp hμ10)]
      by_cases hμn : |(n : ℝ) - μ| < s
      · have hμ_gt : 11 < μ := by linarith [(abs_lt.mp hμn).2]
        have hc1 : cexRho ((3 / 5 - μ) / s) = 1 :=
          h_one (by rw [abs_of_neg (by linarith)]; linarith)
        have hc2 : cexRho ((-3 / 5 - μ) / s) = 1 :=
          h_one (by rw [abs_of_neg (by linarith)]; linarith)
        rw [hc1, hc2]; nlinarith [isMEstimatorLoss_cexRho.nonneg (((n : ℝ) - μ) / s)]
      · rw [h_one (not_lt.mp hμn)]
        let a : ℝ := (3 / 5) / s
        have ha_pos : 0 < a := div_pos (by norm_num) hs_pos
        have ha_lt : a < 18 / 29 := by dsimp [a]; rw [div_lt_iff₀ hs_pos]; linarith
        have hpair := cexRho_pair_min (a := a) (x := μ / s) (by nlinarith)
        rw [show a - μ / s = (3 / 5 - μ) / s by dsimp [a]; ring,
          show -a - μ / s = (-3 / 5 - μ) / s by dsimp [a]; ring] at hpair
        have hmul : 18 * (k : ℝ) / s ^ 2 ≤
            25 * (k : ℝ) * (cexRho ((3 / 5 - μ) / s) + cexRho ((-3 / 5 - μ) / s)) := by
          calc 18 * (k : ℝ) / s ^ 2 = 25 * (k : ℝ) * (2 * a ^ 2) := by dsimp [a]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hpair (by positivity)
        linarith
  exact ⟨fun μ _ ↦ (eq_or_ne μ 10).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hstrict μ h).le,
    fun μ hμ ↦ by_contra fun hne ↦ (hstrict μ hne).not_ge (hμ (Set.mem_univ 10))⟩

/-- Counterexample refuting `\label{theorem-consistency}` verbatim
(`main.tex` lines 247–251 and 616–617): there exist probability
spaces `(Ω, P)`, an M-estimator loss `ρ` with `ψStar = 0`, an uncontaminated index sequence `ζ`,
errors `ε`, a consistent scale estimator `σHat → 1`, and a limit function `rhoTilde` satisfying
every hypothesis of `IsMEstimatorLoss`, `IsContaminationIndexSeq`, `IsAssumpBoundedness`,
`1 / (2 - rhoTilde 1 / 1) < 82 / 91`, and verbatim `IsAssumpConsistency` (with `0` the unique
oracle minimizer for all `n ≥ 91`), yet every minimizer of `sampleLoss` equals `10` for all
`n ≥ 1000`, so no sequence of minimizers converges in probability to `0`. -/
theorem counterexample_theorem_consistency :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : (n : ℕ) → Measure (Ω n))
      (ε : (n : ℕ) → Ω n → Fin n → ℝ) (σHat : (n : ℕ) → Ω n → ℝ)
      (ζ : (n : ℕ) → Finset (Fin n)) (ρ rhoTilde : ℝ → ℝ),
      (∀ n, IsProbabilityMeasure (P n)) ∧
      (∀ n, Measurable (ε n)) ∧
      (∀ n, Measurable (σHat n)) ∧
      IsMEstimatorLoss ρ 1 1 0 ∧
      IsContaminationIndexSeq ζ (82 / 91) ∧
      IsAssumpBoundedness P ε σHat ζ ρ 1 1 rhoTilde ∧
      TendstoInProb P σHat (1 * 1) ∧
      1 / (2 - rhoTilde 1 / 1) < 82 / 91 ∧
      IsAssumpConsistency P ε ζ ρ 0 1 1 ∧
      (∀ n ≥ 91, ∀ ω : Ω n,
        IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * 1))) Set.univ 0 ∧
        ∀ μ : ℝ, IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * 1))) Set.univ μ →
          μ = 0) ∧
      (∀ n ≥ 1000, ∀ ω : Ω n,
        IsMinOn (sampleLoss ρ (ε n ω) (σHat n ω)) Set.univ 10 ∧
        ∀ μ : ℝ, IsMinOn (sampleLoss ρ (ε n ω) (σHat n ω)) Set.univ μ → μ = 10 ∧ 9 ≤ |μ|) ∧
      ∀ μHat : (n : ℕ) → Ω n → ℝ,
        (∀ᶠ n in atTop, ∀ ω, IsMinOn (sampleLoss ρ (ε n ω) (σHat n ω)) Set.univ (μHat n ω)) →
        ¬ TendstoInProb P μHat 0 := by
  let P : (n : ℕ) → Measure ℝ := fun _ ↦ gaussianReal 0 1
  refine ⟨fun _ ↦ ℝ, fun _ ↦ inferInstance, P, cexEps, cexSigmaHat, cexZeta, cexRho, cexRhoTilde,
    fun _ ↦ inferInstance, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    isMEstimatorLoss_cexRho, isContaminationIndexSeq_cexZeta, isAssumpBoundedness_cex,
    (isAssumpBoundedness_iff.mp isAssumpBoundedness_cex).2.1, ?_, ?_,
    fun n hn ω ↦ cexZeta_unique_min hn ω, fun n hn ω ↦ ?_, fun μHat hmin hconv ↦ ?_⟩
  · rw [show cexRhoTilde 1 = 50 / 82 by rw [cexRhoTilde]; norm_num]; norm_num
  · rw [isAssumpConsistency_iff]
    refine ⟨fun M ↦ ?_, ⟨2, zero_lt_two, lipschitz_cexRho⟩, fun δ hδ ↦ ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt M
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
        (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨max N 91, fun n hn ↦ ?_⟩)
      rw [show {ω : ℝ | ∃ j ∉ cexZeta n, (cexEps n ω j) ^ 2 ≤ M} = ∅ by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
        intro j hj
        have hge : 82 * (n / 91) - 1 ≤ j.val := by
          by_contra! hlt
          exact hj (by rw [cexZeta]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        have h1 : ¬ j.val < 25 * (n / 91) := by omega
        have h2 : ¬ j.val < 50 * (n / 91) := by omega
        have h3 : ¬ j.val < 82 * (n / 91) - 1 := by omega
        rw [show cexEps n ω j = n by simp [cexEps, h1, h2, h3]]
        have hnM : M < (n : ℝ) := hN.trans_le (by exact_mod_cast (le_max_left N 91).trans hn)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith, measure_empty]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
        (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨91, fun n hn ↦ ?_⟩)
      rw [show {ω : ℝ | ∃ μ : ℝ, IsMinOn (fun m ↦
          ∑ i ∈ cexZeta n, cexRho ((0 + 1 * cexEps n ω i - m) / (1 * 1))) Set.univ μ ∧
          δ ≤ |μ - 0|} = ∅ by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
        intro μ hμ; rw [(cexZeta_unique_min hn ω).2 μ hμ, sub_zero, abs_zero]; exact hδ,
        measure_empty]
  · refine ⟨(sampleLoss_cex_unique_min hn ω).1, fun μ hμ ↦ ?_⟩
    have h10 := (sampleLoss_cex_unique_min hn ω).2 μ hμ
    exact ⟨h10, by rw [h10]; norm_num⟩
  · have hlim := (tendstoInProb_iff _ _ _).mp hconv 1 zero_lt_one
    have hev : ∀ᶠ n in atTop, P n {ω | (1 : ℝ) ≤ |μHat n ω - 0|} = 1 := by
      filter_upwards [hmin, eventually_ge_atTop 1000] with n hn_min hn
      rw [show {ω : ℝ | (1 : ℝ) ≤ |μHat n ω - 0|} = Set.univ by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
        rw [(sampleLoss_cex_unique_min hn ω).2 (μHat n ω) (hn_min ω), sub_zero]; norm_num,
        measure_univ]
    exact one_ne_zero
      (tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hlim)

end CounterexampleConsistency

/-! ### Collapse of `ϱ` in verbatim `\label{assumption-igr-inconsistency}` -/

section ScaleInconsistencyVarRho

/-- Under `[∀ n, IsProbabilityMeasure (P n)]`, `IsContaminationIndexSeq ζ lam`, and verbatim
`IsAssumpScaleInconsistency P ε ζ F lam ϱ` (where `ε_j > max_{i ∈ ζ n} |ε_i|` without an
absolute value on `ε_j`), the left-outlier proportion limit `ϱ` is forced to vanish (`ϱ = 0`). -/
theorem not_pos_varrho_of_isAssumpScaleInconsistency {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ}
    {lam ϱ : ℝ} (hζ : IsContaminationIndexSeq ζ lam)
    (h : IsAssumpScaleInconsistency P ε ζ F lam ϱ) : ϱ = 0 := by
  rcases (isAssumpScaleInconsistency_iff).mp h with ⟨_, _, _, h_ext, hϱ0, _, h_left⟩
  by_contra hne
  have hϱ_pos : 0 < ϱ := lt_of_le_of_ne hϱ0 (Ne.symm hne)
  have hlim := (tendstoInProb_iff _ _ _).mp h_left (ϱ / 2) (half_pos hϱ_pos)
  have hev : ∀ᶠ n in atTop, P n {ω | ϱ / 2 ≤ |(n : ℝ)⁻¹ *
      ∑ j ∈ Finset.univ \ ζ n, (if ε n ω j < 0 then (1 : ℝ) else 0) - ϱ|} = 1 := by
    filter_upwards [hζ.eventually_nonempty] with n hn_ne
    rw [show {ω : Ω n | ϱ / 2 ≤ |(n : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ \ ζ n, (if ε n ω j < 0 then (1 : ℝ) else 0) - ϱ|} = Set.univ by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      rw [Finset.sum_eq_zero fun j hj ↦ by
        have ⟨i₀, hi₀⟩ := hn_ne
        have hpos : 0 < ε n ω j := (abs_nonneg (ε n ω i₀)).trans_lt
          ((Finset.le_sup' (fun k ↦ |ε n ω k|) hi₀).trans_lt
            (h_ext n ω hn_ne j (Finset.mem_sdiff.mp hj).2))
        exact ite_eq_right (not_lt.mpr hpos.le),
        mul_zero, zero_sub, abs_neg, abs_of_pos hϱ_pos]
      linarith, measure_univ]
  exact one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hlim)

end ScaleInconsistencyVarRho

/-! ### Disproof of `\label{prop-inconsistent-scale}(b)` on bounded-support errors -/

section CounterexampleMADBoundedSupport

private def madCexQ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

private instance isProbabilityMeasure_madCexQ : IsProbabilityMeasure madCexQ := by
  refine ⟨?_⟩
  rw [madCexQ, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc]
  norm_num [ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma cdf_madCexQ (x : ℝ) : cdf madCexQ x = max 0 (min 1 ((x + 1) / 2)) := by
  rw [cdf_eq_real, measureReal_def, madCexQ, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def, volume_real_Iic_inter_Icc (-1) 1 x,
    show (1 : ℝ) - (-1) = 2 by norm_num, show x - (-1) = x + 1 by ring]
  rcases le_total x (-1) with hx1 | hx1
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero,
      min_eq_right (by linarith), max_eq_left (by linarith)]
  · rcases le_total x 1 with hx2 | hx2
    · rw [min_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num),
        min_eq_left (by linarith), max_eq_right (by norm_num)]; norm_num

private lemma continuous_cdf_madCexQ : Continuous (cdf madCexQ) := by
  rw [funext cdf_madCexQ]; fun_prop

private lemma strictMonoOn_cdf_madCexQ :
    StrictMonoOn (cdf madCexQ) (cdf madCexQ ⁻¹' Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [mem_preimage, mem_Ioo, cdf_madCexQ] at hx hy
  have hrange {z : ℝ} (hz : max 0 (min 1 ((z + 1) / 2)) ∈ Set.Ioo (0 : ℝ) 1) : -1 < z ∧ z < 1 := by
    constructor <;> by_contra! hle
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hz; exact hz.1.false
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)] at hz; exact hz.2.false
  have hx' := hrange hx; have hy' := hrange hy
  rw [cdf_madCexQ, cdf_madCexQ, min_eq_right (by linarith), max_eq_right (by linarith),
    min_eq_right (by linarith), max_eq_right (by linarith)]
  linarith

private def madCexZeta (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.val < 3 * (n / 5))

private lemma madCexZeta_card (n : ℕ) : (madCexZeta n).card = 3 * (n / 5) := by
  rw [madCexZeta, card_filter_lt]; exact min_eq_left (by have := Nat.mul_div_le n 5; omega)

private lemma isContaminationIndexSeq_madCexZeta :
    IsContaminationIndexSeq madCexZeta (3 / 5) := by
  rw [isContaminationIndexSeq_iff]
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp_rw [madCexZeta_card]; simpa using tendsto_ratio_mul_div 3 5 0 (by norm_num) (by norm_num)

private def madCexEps (n : ℕ) (ω : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ madCexZeta n then max (-1) (min 1 (ω i)) else 11 / 10

private def madCexP (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ madCexQ)

private instance isProbabilityMeasure_madCexP (n : ℕ) : IsProbabilityMeasure (madCexP n) := by
  rw [madCexP]; infer_instance

private lemma madCexQ_map_clamp :
    madCexQ.map (fun x : ℝ ↦ max (-1 : ℝ) (min 1 x)) = madCexQ := by
  have hsub : {x : ℝ | max (-1 : ℝ) (min 1 x) ≠ x} ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ := fun x hx hmem ↦
    hx (by rw [min_eq_right hmem.2, max_eq_right hmem.1])
  have hae : (fun x : ℝ ↦ max (-1 : ℝ) (min 1 x)) =ᵐ[madCexQ] id :=
    ae_iff.mpr (measure_mono_null hsub (by
      rw [madCexQ, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc.compl,
        Set.compl_inter_self, measure_empty, mul_zero]))
  exact (Measure.map_congr hae).trans Measure.map_id

private lemma madCex_iIndepFun (n : ℕ) :
    iIndepFun (fun (i : madCexZeta n) (ω : Fin n → ℝ) ↦ madCexEps n ω i.1) (madCexP n) := by
  have hclamp : Measurable (fun x : ℝ ↦ max (-1 : ℝ) (min 1 x)) := by fun_prop
  rw [show (fun (i : madCexZeta n) (ω : Fin n → ℝ) ↦ madCexEps n ω i.1) =
      (fun (i : Fin n) (ω : Fin n → ℝ) ↦ max (-1 : ℝ) (min 1 (ω i))) ∘
        (Subtype.val : madCexZeta n → Fin n) by ext i ω; simp [madCexEps, i.2]]
  exact iIndepFun.precomp (g := Subtype.val) Subtype.coe_injective
    (iIndepFun_pi (μ := fun _ : Fin n ↦ madCexQ) (fun _ ↦ hclamp.aemeasurable))

private lemma madCex_hasLaw (n : ℕ) (i : madCexZeta n) :
    HasLaw (fun (ω : Fin n → ℝ) ↦ madCexEps n ω i.1) madCexQ (madCexP n) := by
  have hclamp : Measurable (fun x : ℝ ↦ max (-1 : ℝ) (min 1 x)) := by fun_prop
  rw [show (fun (ω : Fin n → ℝ) ↦ madCexEps n ω i.1) =
      (fun x : ℝ ↦ max (-1 : ℝ) (min 1 x)) ∘ (fun ω : Fin n → ℝ ↦ ω i.1) by
    ext ω; simp [madCexEps, i.2]]
  refine ⟨(hclamp.comp (measurable_pi_apply i.1)).aemeasurable, ?_⟩
  rw [← Measure.map_map hclamp (measurable_pi_apply i.1), madCexP,
    (measurePreserving_eval (fun _ : Fin n ↦ madCexQ) i.1).map_eq, madCexQ_map_clamp]

private lemma consistencyFactorMAD_madCexQ :
    consistencyFactorMAD (cdf madCexQ) (3 / 5) 0 = (4 / 3) * normMADConst := by
  have hq : genInvCdf (cdf madCexQ) ((1 / 2 - 0) / (3 / 5)) = 2 / 3 := by
    rw [show (1 / 2 - (0 : ℝ)) / (3 / 5) = 5 / 6 by norm_num, genInvCdf_cdf]
    exact Measure.quantile_eq_of_cdf_eq madCexQ strictMonoOn_cdf_madCexQ
      (by rw [cdf_madCexQ]; norm_num) ⟨by norm_num, by norm_num⟩
  have hd_eq : cdf madCexQ (genInvCdf (cdf madCexQ) ((1 / 2 - 0) / (3 / 5)) + 4 / 3) -
      cdf madCexQ (genInvCdf (cdf madCexQ) ((1 / 2 - 0) / (3 / 5)) - 4 / 3) =
      1 / (2 * (3 / 5)) := by rw [hq, cdf_madCexQ, cdf_madCexQ]; norm_num
  rw [(consistencyFactorMAD_eq_div_of_mad_eq (isCdf_cdf madCexQ) continuous_cdf_madCexQ
    strictMonoOn_cdf_madCexQ (by norm_num) le_rfl (by norm_num) (by norm_num) hd_eq).2,
    normMADConst_def, div_eq_mul_inv]

private lemma madCex_tendstoInProb_median :
    TendstoInProb madCexP (fun n ω ↦ sampleQuantile (madCexEps n ω) (1 / 2)) (2 / 3) := by
  have h_cdf := tendstoInProb_subsetCdf_pointwise
    isContaminationIndexSeq_madCexZeta.tendsto_card madCex_iIndepFun madCex_hasLaw
  rw [tendstoInProb_iff]; intro δ hδ
  let δ' : ℝ := min δ (1 / 3)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  let x₁ : ℝ := 2 / 3 - δ'
  let x₂ : ℝ := 2 / 3 + δ' / 2
  have hx₂_le : x₂ ≤ 5 / 6 := by have : δ' ≤ 1 / 3 := min_le_right _ _; dsimp [x₂]; linarith
  have hF₁_lt : (3 / 5) * cdf madCexQ x₁ < 1 / 2 := by
    rw [cdf_madCexQ]
    have hmin : min 1 ((x₁ + 1) / 2) < 5 / 6 := min_lt_of_right_lt (by dsimp [x₁]; linarith)
    linarith [max_lt (by norm_num : (0 : ℝ) < 5 / 6) hmin]
  have hF₂_gt : 1 / 2 < (3 / 5) * cdf madCexQ x₂ := by
    rw [cdf_madCexQ, min_eq_right (by linarith [hx₂_le]), max_eq_right (by dsimp [x₂]; linarith)]
    dsimp [x₂]; linarith
  let η₁ : ℝ := 1 / 2 - (3 / 5) * cdf madCexQ x₁
  let η₂ : ℝ := (3 / 5) * cdf madCexQ x₂ - 1 / 2
  have hratio := tendstoInProb_const_seq madCexP isContaminationIndexSeq_madCexZeta.tendsto_ratio
  have hcomb : Tendsto (fun n ↦
      madCexP n {ω | η₁ ≤ |((madCexZeta n).card : ℝ) / (n : ℝ) *
        subsetCdf (madCexZeta n) (madCexEps n ω) x₁ - (3 / 5) * cdf madCexQ x₁|} +
      madCexP n {ω | η₂ ≤ |((madCexZeta n).card : ℝ) / (n : ℝ) *
        subsetCdf (madCexZeta n) (madCexEps n ω) x₂ - (3 / 5) * cdf madCexQ x₂|})
      atTop (𝓝 0) := by
    simpa only [add_zero] using ((hratio.mul (h_cdf x₁)) η₁ (by dsimp [η₁]; linarith)).add
      ((hratio.mul (h_cdf x₂)) η₂ (by dsimp [η₂]; linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomb
    (Eventually.of_forall fun _ ↦ bot_le)
    (eventually_atTop.mpr ⟨5, fun n hn5 ↦
      (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hζ_pos : (0 : ℝ) < ((madCexZeta n).card : ℝ) := by
    rw [madCexZeta_card]; exact_mod_cast (by
      have : 1 ≤ n / 5 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mpr (by omega)
      omega : 0 < 3 * (n / 5))
  have hfilt_eq (x : ℝ) (hx : x ≤ 1) :
      ((Finset.univ.filter fun i ↦ madCexEps n ω i ≤ x).card : ℝ) / (n : ℝ) =
        ((madCexZeta n).card : ℝ) / (n : ℝ) * subsetCdf (madCexZeta n) (madCexEps n ω) x := by
    have hsub : (Finset.univ.filter fun i ↦ madCexEps n ω i ≤ x) =
        (madCexZeta n).filter fun i ↦ madCexEps n ω i ≤ x := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hi ↦ ⟨?_, hi⟩, fun h ↦ h.2⟩
      by_contra hnot; have h11 : madCexEps n ω i = 11 / 10 := by simp [madCexEps, hnot]
      linarith
    rw [hsub, subsetCdf_eq_div_card, div_mul_div_comm, mul_comm ((madCexZeta n).card : ℝ) _,
      mul_div_mul_right _ _ hζ_pos.ne']
  rw [mem_ofPred_eq] at hω; by_contra hmem
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hmem
  have hlo : x₁ < sampleQuantile (madCexEps n ω) (1 / 2) := by
    by_contra! hle
    have hdiv := (le_div_iff₀ hn_pos).mpr ((sampleQuantile_le_iff (by omega)
      (madCexEps n ω) (by norm_num) (by norm_num)).mp hle)
    rw [hfilt_eq x₁ (by dsimp [x₁]; linarith)] at hdiv
    have hη₁ : η₁ = 1 / 2 - (3 / 5) * cdf madCexQ x₁ := rfl
    linarith [(abs_lt.mp hmem.1).2]
  have hhi : sampleQuantile (madCexEps n ω) (1 / 2) ≤ x₂ := by
    rw [sampleQuantile_le_iff (by omega) (madCexEps n ω) (by norm_num) (by norm_num),
      ← le_div_iff₀ hn_pos, hfilt_eq x₂ (by linarith)]
    have hη₂ : η₂ = (3 / 5) * cdf madCexQ x₂ - 1 / 2 := rfl
    linarith [(abs_lt.mp hmem.2).1]
  have hdist : |sampleQuantile (madCexEps n ω) (1 / 2) - 2 / 3| < δ' := by
    have hx1_eq : x₁ = 2 / 3 - δ' := rfl; have hx2_eq : x₂ = 2 / 3 + δ' / 2 := rfl
    rw [abs_lt]; constructor <;> linarith
  exact (hdist.trans_le (min_le_left _ _)).not_ge hω

private lemma madCex_tendstoInProb_sampleMAD :
    TendstoInProb madCexP (fun n ω ↦ sampleMAD normMADConst (madCexEps n ω))
      ((13 / 30) * normMADConst) := by
  have hmed := madCex_tendstoInProb_median
  have hcdf15 := tendstoInProb_subsetCdf_pointwise isContaminationIndexSeq_madCexZeta.tendsto_card
    madCex_iIndepFun madCex_hasLaw (1 / 5)
  have hcdf13 := tendstoInProb_subsetCdf_pointwise isContaminationIndexSeq_madCexZeta.tendsto_card
    madCex_iIndepFun madCex_hasLaw (1 / 3)
  rw [show cdf madCexQ (1 / 5) = 3 / 5 by rw [cdf_madCexQ]; norm_num] at hcdf15
  rw [show cdf madCexQ (1 / 3) = 2 / 3 by rw [cdf_madCexQ]; norm_num] at hcdf13
  have hdev : TendstoInProb madCexP
      (fun n ω ↦ sampleQuantile (fun i ↦ |madCexEps n ω i - sampleQuantile (madCexEps n ω) (1 / 2)|)
        (1 / 2)) (13 / 30) := by
    rw [tendstoInProb_iff]; intro η hη
    let η' : ℝ := min (η / 2) (1 / 10)
    have hη' : 0 < η' := lt_min (half_pos hη) (by norm_num)
    let δ : ℝ := η' / 2
    have hsum : Tendsto (fun n ↦
        (madCexP n {ω | δ ≤ |sampleQuantile (madCexEps n ω) (1 / 2) - 2 / 3|} +
          madCexP n {ω | 1 / 10 ≤ |subsetCdf (madCexZeta n) (madCexEps n ω) (1 / 5) - 3 / 5|}) +
          madCexP n {ω | 1 / 12 ≤ |subsetCdf (madCexZeta n) (madCexEps n ω) (1 / 3) - 2 / 3|})
        atTop (𝓝 0) := by
      simpa only [add_zero] using
        (((tendstoInProb_iff _ _ _).mp hmed δ (half_pos hη')).add
          ((tendstoInProb_iff _ _ _).mp hcdf15 (1 / 10) (by norm_num))).add
          ((tendstoInProb_iff _ _ _).mp hcdf13 (1 / 12) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨20, fun n hn20 ↦ ?_⟩)
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    rw [mem_ofPred_eq] at hω; by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hmem
    rcases hmem with ⟨⟨h1, h2⟩, h3⟩
    let cHat : ℝ := sampleQuantile (madCexEps n ω) (1 / 2)
    let t₁ : ℝ := 13 / 30 - η'
    let t₂ : ℝ := 13 / 30 + η'
    have hζ_le : ((madCexZeta n).card : ℝ) ≤ (3 / 5 : ℝ) * (n : ℝ) := by
      rw [madCexZeta_card]
      have : (5 : ℝ) * ((n / 5 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 5
      push_cast; linarith
    have hζ_ge : (1 / 2 : ℝ) * (n : ℝ) ≤ ((madCexZeta n).card : ℝ) := by
      rw [madCexZeta_card]
      have hk4 : 4 ≤ n / 5 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 5)).mpr (by omega)
      have hmod : n ≤ 5 * (n / 5) + 4 := by
        have := Nat.div_add_mod n 5; have := Nat.mod_lt n (by norm_num : 0 < 5); omega
      have : (n : ℝ) ≤ 6 * ((n / 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 6 * (n / 5))
      push_cast; linarith
    have hζ_pos : (0 : ℝ) < ((madCexZeta n).card : ℝ) := by
      linarith [show (0 : ℝ) < n from Nat.cast_pos.mpr (by omega)]
    have hδ_eq : δ = η' / 2 := rfl
    have ht1 : t₁ = 13 / 30 - η' := rfl
    have ht2 : t₂ = 13 / 30 + η' := rfl
    have hc_lo : 2 / 3 - η' / 2 < cHat := by linarith [(abs_lt.mp h1).1, hδ_eq]
    have hc_hi : cHat < 2 / 3 + η' / 2 := by linarith [(abs_lt.mp h1).2, hδ_eq]
    have hη_le : η' ≤ 1 / 10 := min_le_right _ _
    have hcompl_mul (a : ℝ) : (((madCexZeta n).filter fun i ↦ a < madCexEps n ω i).card : ℝ) =
        ((madCexZeta n).card : ℝ) * (1 - subsetCdf (madCexZeta n) (madCexEps n ω) a) := by
      have hcompl : ((madCexZeta n).filter fun i ↦ a < madCexEps n ω i).card +
          ((madCexZeta n).filter fun i ↦ madCexEps n ω i ≤ a).card = (madCexZeta n).card := by
        simpa only [not_lt] using Finset.card_filter_add_card_filter_not (s := madCexZeta n)
          (p := fun i ↦ a < madCexEps n ω i)
      rw [subsetCdf_eq_div_card, mul_sub, mul_one, mul_div_cancel₀ _ hζ_pos.ne']
      have : (((madCexZeta n).filter fun i ↦ a < madCexEps n ω i).card : ℝ) +
          (((madCexZeta n).filter fun i ↦ madCexEps n ω i ≤ a).card : ℝ) =
          ((madCexZeta n).card : ℝ) := by exact_mod_cast hcompl
      linarith
    have hlo : t₁ < sampleQuantile (fun i ↦ |madCexEps n ω i - cHat|) (1 / 2) := by
      by_contra! hle
      have hcnt := (sampleQuantile_le_iff (by omega) (fun i ↦ |madCexEps n ω i - cHat|)
        (by norm_num) (by norm_num)).mp hle
      have hsub : (Finset.univ.filter fun i ↦ |madCexEps n ω i - cHat| ≤ t₁) ⊆
          (madCexZeta n).filter fun i ↦ 1 / 5 < madCexEps n ω i := fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨by_contra fun hnot ↦ ?_, by linarith [(abs_le.mp hi.2).1]⟩
        have h11 : madCexEps n ω i = 11 / 10 := by simp [madCexEps, hnot]
        linarith [(le_abs_self (madCexEps n ω i - cHat)).trans hi.2]
      have hcard_le := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans_eq (hcompl_mul (1 / 5))
      nlinarith [(abs_lt.mp h2).1]
    have hhi : sampleQuantile (fun i ↦ |madCexEps n ω i - cHat|) (1 / 2) ≤ t₂ := by
      rw [sampleQuantile_le_iff (by omega) (fun i ↦ |madCexEps n ω i - cHat|)
        (by norm_num) (by norm_num)]
      let F := Finset.univ.filter fun i : Fin n ↦ |madCexEps n ω i - cHat| ≤ t₂
      let S₁ := Finset.univ \ madCexZeta n
      let S₂ := (madCexZeta n).filter fun i ↦ 1 / 3 < madCexEps n ω i
      have hS₁ : S₁ ⊆ F := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        rw [show madCexEps n ω j = 11 / 10 by simp [madCexEps, (Finset.mem_sdiff.mp hj).2]]
        exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hS₂ : S₂ ⊆ F := fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢
        have hi_le1 : madCexEps n ω i ≤ 1 := by
          simp only [madCexEps, hi.1, ↓reduceIte]; exact max_le (by norm_num) (min_le_left _ _)
        exact ⟨Finset.mem_univ i, abs_le.mpr ⟨by linarith [hi.2], by linarith [hi.2]⟩⟩
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp hi1).2 (Finset.mem_filter.mp hi2).1
      have hcard_ge : (S₁.card : ℝ) + (S₂.card : ℝ) ≤ (F.card : ℝ) := by
        exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans_le
          (Finset.card_le_card (Finset.union_subset hS₁ hS₂))
      have hS₁R : (S₁.card : ℝ) = (n : ℝ) - ((madCexZeta n).card : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by rw [madCexZeta_card]; have := Nat.mul_div_le n 5; omega)]
      have hS₂R := hcompl_mul (1 / 3)
      nlinarith [(abs_lt.mp h3).2]
    have hdist : |sampleQuantile (fun i ↦ |madCexEps n ω i - cHat|) (1 / 2) - 13 / 30| < η := by
      rw [abs_lt]; have : η' ≤ η / 2 := min_le_left _ _; exact ⟨by linarith, by linarith⟩
    exact hdist.not_ge hω
  have hmad := hdev.const_mul normMADConst
  rwa [show (fun n ω ↦ normMADConst *
      sampleQuantile (fun i ↦ |madCexEps n ω i - sampleQuantile (madCexEps n ω) (1 / 2)|) (1 / 2)) =
      fun n ω ↦ sampleMAD normMADConst (madCexEps n ω) by ext; rw [sampleMAD_def],
    mul_comm normMADConst] at hmad

/-- Counterexample refuting `\label{prop-inconsistent-scale}(b)` when `F` has bounded support
(`main.tex` lines 360 and 793–798): for i.i.d. `Uniform[-1, 1]`
uncontaminated errors `Q`, `ζ n = {i | i < 3 * (n / 5)}` (`λ = 3 / 5`), and fixed outliers
`11 / 10` (`> 1 ≥ max_{i ∈ ζ n} |ε_i|`), verbatim `IsAssumpScaleInconsistency P ε ζ (cdf Q)
(3 / 5) 0` and interior strict monotonicity of `cdf Q` hold, `consistencyFactorMAD (cdf Q)
(3 / 5) 0 = (4 / 3) * normMADConst`, yet `sampleMAD normMADConst (ε n ω)` converges in probability
to `(13 / 30) * normMADConst`, which differs from `consistencyFactorMAD (cdf Q) (3 / 5) 0`. -/
theorem counterexample_mad_bounded_support :
    ∃ (Q : Measure ℝ) (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ)
      (ζ : (n : ℕ) → Finset (Fin n)),
      IsProbabilityMeasure Q ∧
      (∀ x, cdf Q x = max 0 (min 1 ((x + 1) / 2))) ∧
      Continuous (cdf Q) ∧
      StrictMonoOn (cdf Q) (cdf Q ⁻¹' Set.Ioo 0 1) ∧
      (∀ n, IsProbabilityMeasure (P n)) ∧
      (∀ n, Measurable (ε n)) ∧
      IsContaminationIndexSeq ζ (3 / 5) ∧
      IsAssumpScaleInconsistency P ε ζ (cdf Q) (3 / 5) 0 ∧
      consistencyFactorMAD (cdf Q) (3 / 5) 0 = (4 / 3) * normMADConst ∧
      TendstoInProb P (fun n ω ↦ sampleMAD normMADConst (ε n ω)) ((13 / 30) * normMADConst) ∧
      (13 / 30) * normMADConst ≠ consistencyFactorMAD (cdf Q) (3 / 5) 0 ∧
      ¬ TendstoInProb P (fun n ω ↦ sampleMAD normMADConst (ε n ω))
        (consistencyFactorMAD (cdf Q) (3 / 5) 0) := by
  have hclamp : Measurable (fun x : ℝ ↦ max (-1 : ℝ) (min 1 x)) := by fun_prop
  have hmeas : ∀ n, Measurable (madCexEps n) := fun n ↦
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i ∈ madCexZeta n
      · rw [show (fun ω ↦ madCexEps n ω i) = fun ω ↦ max (-1 : ℝ) (min 1 (ω i)) from
          funext fun _ ↦ ite_eq_left hi]
        exact hclamp.comp (measurable_pi_apply i)
      · rw [show (fun ω ↦ madCexEps n ω i) = fun _ ↦ (11 / 10 : ℝ) from
          funext fun _ ↦ ite_eq_right hi]
        exact measurable_const
  have hassump :
      IsAssumpScaleInconsistency madCexP madCexEps madCexZeta (cdf madCexQ) (3 / 5) 0 := by
    rw [isAssumpScaleInconsistency_iff]
    refine ⟨isCdf_cdf madCexQ, continuous_cdf_madCexQ,
      ⟨madCexQ, isProbabilityMeasure_madCexQ, fun _ ↦ rfl, madCex_iIndepFun, madCex_hasLaw⟩,
      fun n ω hζ j hj ↦ ?_, le_rfl, by norm_num, ?_⟩
    · have hsup_le : (madCexZeta n).sup' hζ (fun i ↦ |madCexEps n ω i|) ≤ 1 :=
        Finset.sup'_le hζ _ fun i hi ↦ by
          simp only [madCexEps, hi, ↓reduceIte]
          exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have h11 : madCexEps n ω j = 11 / 10 := by simp [madCexEps, hj]
      linarith
    · have hzero (n : ℕ) (ω : Fin n → ℝ) : (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ madCexZeta n,
          (if madCexEps n ω j < 0 then (1 : ℝ) else 0) = 0 := by
        rw [Finset.sum_eq_zero fun j hj ↦ by
          rw [show madCexEps n ω j = 11 / 10 by simp [madCexEps, (Finset.mem_sdiff.mp hj).2]]
          exact ite_eq_right (not_lt.mpr (by norm_num)), mul_zero]
      simpa only [hzero] using tendstoInProb_const madCexP 0
  have hne : (13 / 30 : ℝ) * normMADConst ≠ consistencyFactorMAD (cdf madCexQ) (3 / 5) 0 := by
    rw [consistencyFactorMAD_madCexQ]
    intro heq; have hmul := mul_right_cancel₀ normMADConst_pos.ne' heq; norm_num at hmul
  exact ⟨madCexQ, fun n ↦ Fin n → ℝ, fun _ ↦ inferInstance, madCexP, madCexEps, madCexZeta,
    isProbabilityMeasure_madCexQ, cdf_madCexQ, continuous_cdf_madCexQ, strictMonoOn_cdf_madCexQ,
    fun _ ↦ inferInstance, hmeas, isContaminationIndexSeq_madCexZeta, hassump,
    consistencyFactorMAD_madCexQ, madCex_tendstoInProb_sampleMAD, hne,
    fun hbad ↦ hne (tendstoInProb_unique madCex_tendstoInProb_sampleMAD hbad)⟩

end CounterexampleMADBoundedSupport

/-! ### Normalization sign note and plateau CDF median non-convergence -/

section SignAndPlateauCounterexample

/-- Normalization sign note (`main.tex` line 162):
`(stdNormalQuantile (1 / 4))⁻¹ < 0 < normMADConst`, whereas `\label{scale-consistency-factors}`
uses `normMADConst = (stdNormalQuantile (3 / 4))⁻¹ > 0`. -/
theorem stdNormalQuantile_one_fourth_neg :
    (stdNormalQuantile (1 / 4))⁻¹ < 0 ∧ 0 < normMADConst := by
  have hneg : stdNormalQuantile (1 / 4) < 0 := by
    rw [← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  exact ⟨inv_lt_zero.mpr hneg, normMADConst_pos⟩

private def plateauCexQ : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (volume.restrict (Set.Icc (-2 : ℝ) (-1)) + volume.restrict (Set.Icc (1 : ℝ) 2))

private instance isProbabilityMeasure_plateauCexQ : IsProbabilityMeasure plateauCexQ := by
  refine ⟨?_⟩
  rw [plateauCexQ, smul_apply, smul_eq_mul, add_apply,
    Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Set.univ_inter, Real.volume_Icc, Real.volume_Icc]
  norm_num [ENNReal.ofReal_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma cdf_plateauCexQ (x : ℝ) :
    cdf plateauCexQ x = (max 0 (min 1 (x + 2)) + max 0 (min 1 (x - 1))) / 2 := by
  rw [cdf_eq_real, measureReal_def, plateauCexQ, smul_apply, smul_eq_mul, add_apply,
    ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  change 2⁻¹ * ((volume.restrict (Set.Icc (-2 : ℝ) (-1))).real (Set.Iic x) +
    (volume.restrict (Set.Icc (1 : ℝ) 2)).real (Set.Iic x)) = _
  rw [volume_real_Iic_inter_Icc (-2) (-1) x, volume_real_Iic_inter_Icc 1 2 x,
    show (-1 : ℝ) - (-2) = 1 by norm_num, show x - (-2) = x + 2 by ring,
    show (2 : ℝ) - 1 = 1 by norm_num]
  ring

private lemma continuous_cdf_plateauCexQ : Continuous (cdf plateauCexQ) := by
  rw [funext cdf_plateauCexQ]; fun_prop

private lemma cdf_plateauCexQ_eq_half {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    cdf plateauCexQ x = 1 / 2 := by
  rw [cdf_plateauCexQ, min_eq_left (by linarith [hx.1]), max_eq_right zero_le_one,
    min_eq_right (by linarith [hx.2]), max_eq_left (by linarith [hx.2])]
  norm_num

private lemma genInvCdf_plateauCexQ_half : genInvCdf (cdf plateauCexQ) (1 / 2) = -1 := by
  have hF : IsCdf (cdf plateauCexQ) := isCdf_cdf plateauCexQ
  refine le_antisymm
    (hF.genInvCdf_le_of_le (by norm_num)
      (by rw [cdf_plateauCexQ_eq_half ⟨le_rfl, by norm_num⟩])) ?_
  by_contra! hlt
  have h1 : min 1 (genInvCdf (cdf plateauCexQ) (1 / 2) + 2) =
      genInvCdf (cdf plateauCexQ) (1 / 2) + 2 := min_eq_right (by linarith)
  have h2 : max 0 (min 1 (genInvCdf (cdf plateauCexQ) (1 / 2) - 1)) = 0 :=
    max_eq_left (min_le_of_right_le (by linarith))
  have hFx : cdf plateauCexQ (genInvCdf (cdf plateauCexQ) (1 / 2)) < 1 / 2 := by
    rw [cdf_plateauCexQ, h1, h2, add_zero]
    rcases le_total 0 (genInvCdf (cdf plateauCexQ) (1 / 2) + 2) with h0 | h0
    · rw [max_eq_right h0]; linarith
    · rw [max_eq_left h0]; norm_num
  exact hFx.not_ge (hF.le_apply_genInvCdf (by norm_num))

private lemma plateauCexQ_map_neg : plateauCexQ.map Neg.neg = plateauCexQ := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_neg hs, plateauCexQ,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_apply, add_apply,
    Measure.restrict_apply (hs.preimage measurable_neg),
    Measure.restrict_apply (hs.preimage measurable_neg),
    Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hswap (a b : ℝ) :
      Neg.neg ⁻¹' s ∩ Set.Icc a b = Neg.neg ⁻¹' (s ∩ Set.Icc (-b) (-a)) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Icc]
    exact ⟨fun ⟨hxs, hx1, hx2⟩ ↦ ⟨hxs, by linarith, by linarith⟩,
      fun ⟨hxs, hx1, hx2⟩ ↦ ⟨hxs, by linarith, by linarith⟩⟩
  rw [hswap (-2) (-1), hswap 1 2, neg_neg, neg_neg,
    ← Measure.map_apply measurable_neg (hs.inter measurableSet_Icc),
    ← Measure.map_apply measurable_neg (hs.inter measurableSet_Icc),
    Measure.map_neg_eq_self (volume : Measure ℝ), add_comm]

/-- Necessity of `StrictMonoOn F (F ⁻¹' Set.Ioo 0 1)` for contaminated quantile convergence
(`main.tex` line 360): for the symmetric bimodal probability measure
`Q_gap = 2⁻¹ • (volume.restrict [-2, -1] + volume.restrict [1, 2])`, `cdf Q_gap` is continuous
and constant equal to `1 / 2` on `[-1, 1]` with `genInvCdf (cdf Q_gap) (1 / 2) = -1`, yet for i.i.d.
draws from `Q_gap` the sample median at every odd sample size `n = 2 * m + 1` stays at distance at
least `1` from `-1` with probability at least `1 / 2`, so `sampleQuantile ε (1 / 2)` fails to
converge in probability to `genInvCdf (cdf Q_gap) (1 / 2)`. -/
theorem not_tendstoInProb_median_of_plateau_cdf :
    ∃ (Q : Measure ℝ) (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ),
      IsProbabilityMeasure Q ∧
      Continuous (cdf Q) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, cdf Q x = 1 / 2) ∧
      genInvCdf (cdf Q) (1 / 2) = -1 ∧
      (∀ n, IsProbabilityMeasure (P n)) ∧
      (∀ n, Measurable (ε n)) ∧
      (∀ n, iIndepFun (fun (i : Fin n) ω ↦ ε n ω i) (P n)) ∧
      (∀ n (i : Fin n), HasLaw (fun ω ↦ ε n ω i) Q (P n)) ∧
      (∀ m : ℕ, (1 / 2 : ℝ≥0∞) ≤ P (2 * m + 1)
        {ω | 1 ≤ |sampleQuantile (ε (2 * m + 1) ω) (1 / 2) - genInvCdf (cdf Q) (1 / 2)|}) ∧
      ¬ TendstoInProb P (fun n ω ↦ sampleQuantile (ε n ω) (1 / 2)) (genInvCdf (cdf Q) (1 / 2)) := by
  let P : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi (fun _ : Fin n ↦ plateauCexQ)
  let ε : (n : ℕ) → (Fin n → ℝ) → Fin n → ℝ := fun _ ω ↦ ω
  have hodd : ∀ m : ℕ, (1 / 2 : ℝ≥0∞) ≤ P (2 * m + 1)
      {ω | 1 ≤ |sampleQuantile (ε (2 * m + 1) ω) (1 / 2) - genInvCdf (cdf plateauCexQ) (1 / 2)|} :=
    fun m ↦ by
      let n : ℕ := 2 * m + 1
      let S : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2
      have hS_meas : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
      let E : Set (Fin n → ℝ) := {ω | ∀ i : Fin n, ω i ∈ S}
      have hE_compl : P n Eᶜ = 0 := by
        have hQ_compl : plateauCexQ Sᶜ = 0 := by
          rw [plateauCexQ, smul_apply, smul_eq_mul, add_apply,
            Measure.restrict_apply hS_meas.compl, Measure.restrict_apply hS_meas.compl,
            show Sᶜ ∩ Set.Icc (-2 : ℝ) (-1) = ∅ by
              ext x; simp only [S, mem_inter_iff, mem_compl_iff, mem_union, mem_empty_iff_false,
                iff_false, not_and]; exact fun h hx ↦ h (Or.inl hx),
            show Sᶜ ∩ Set.Icc (1 : ℝ) 2 = ∅ by
              ext x; simp only [S, mem_inter_iff, mem_compl_iff, mem_union, mem_empty_iff_false,
                iff_false, not_and]; exact fun h hx ↦ h (Or.inr hx),
            measure_empty, add_zero, mul_zero]
        rw [show Eᶜ = ⋃ i : Fin n, (fun ω : Fin n → ℝ ↦ ω i) ⁻¹' Sᶜ by ext ω; simp [E]]
        refine measure_iUnion_null fun i ↦ ?_
        rw [(measurePreserving_eval (fun _ : Fin n ↦ plateauCexQ) i).measure_preimage
          hS_meas.compl.nullMeasurableSet, hQ_compl]
      let K : (Fin n → ℝ) → ℕ := fun ω ↦ (Finset.univ.filter fun i : Fin n ↦ ω i ≤ -1).card
      have hK_meas : Measurable (fun ω : Fin n → ℝ ↦ (K ω : ℝ)) := by
        rw [show (fun ω : Fin n → ℝ ↦ (K ω : ℝ)) =
            fun ω ↦ ∑ i : Fin n, if ω i ≤ -1 then (1 : ℝ) else 0 by
          ext ω; simp [K, Finset.sum_boole]]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          Measurable.ite (measurableSet_Iic.preimage (measurable_pi_apply i)) measurable_const
            measurable_const
      let A : Set (Fin n → ℝ) := {ω | K ω ≤ m}
      let B : Set (Fin n → ℝ) := {ω | m + 1 ≤ K ω}
      have hB_meas : MeasurableSet B := by
        rw [show B = {ω | ((m + 1 : ℕ) : ℝ) ≤ (K ω : ℝ)} by
          ext ω; simp only [B, mem_ofPred_eq]; exact_mod_cast Iff.rfl]
        exact measurableSet_le measurable_const hK_meas
      let negVec : (Fin n → ℝ) → (Fin n → ℝ) := fun ω i ↦ -ω i
      have hneg_meas : Measurable negVec :=
        measurable_pi_iff.mpr fun i ↦ measurable_neg.comp (measurable_pi_apply i)
      have hneg_map : (P n).map negVec = P n := by
        simpa only [plateauCexQ_map_neg] using Measure.pi_map_pi (μ := fun _ : Fin n ↦ plateauCexQ)
          (f := fun (_ : Fin n) (x : ℝ) ↦ -x) (fun _ ↦ measurable_neg.aemeasurable)
      have hAE : A ∩ E = negVec ⁻¹' B ∩ E := by
        ext ω; simp only [A, B, E, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        have hK_neg (hE : ∀ i : Fin n, ω i ∈ S) : K (negVec ω) = n - K ω := by
          have hfilt : (Finset.univ.filter fun i : Fin n ↦ negVec ω i ≤ -1) =
              Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ ω i ≤ -1) := by
            ext i
            simp only [negVec, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hE i with hi | hi <;> constructor <;> intro h <;> linarith [hi.1, hi.2]
          dsimp [K]
          rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        have hle_n : K ω ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
        exact ⟨fun ⟨hK, hE⟩ ↦ ⟨by have := hK_neg hE; omega, hE⟩,
          fun ⟨hK, hE⟩ ↦ ⟨by have := hK_neg hE; omega, hE⟩⟩
      have hAB_eq : P n A = P n B := by
        calc
          P n A = P n (A ∩ E) := (measure_inter_conull hE_compl).symm
          _ = P n (negVec ⁻¹' B ∩ E) := by rw [hAE]
          _ = P n (negVec ⁻¹' B) := measure_inter_conull hE_compl
          _ = ((P n).map negVec) B := (Measure.map_apply hneg_meas hB_meas).symm
          _ = P n B := by rw [hneg_map]
      have hAB_union : A ∪ B = Set.univ := by
        ext ω; simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]; omega
      have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [A, B, mem_ofPred_eq] at h1 h2; omega
      have hA_half : P n A = 1 / 2 := by
        have hsum : (P n).real A + (P n).real B = 1 := by
          rw [← measureReal_union hAB_disj hB_meas, hAB_union, probReal_univ]
        have hAB_real : (P n).real A = (P n).real B := by
          rw [measureReal_def, measureReal_def, hAB_eq]
        rw [← ofReal_measureReal, show (P n).real A = 1 / 2 by linarith,
          ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have hAE_half : P n (A ∩ E) = 1 / 2 := by rw [measure_inter_conull hE_compl, hA_half]
      refine hAE_half.symm.trans_le (measure_mono fun ω ⟨hA, hE⟩ ↦ ?_)
      simp only [genInvCdf_plateauCexQ_half, sub_neg_eq_add]
      have hsub : (Finset.univ.filter fun i : Fin n ↦ ε n ω i ≤ 0) ⊆
          (Finset.univ.filter fun i : Fin n ↦ ω i ≤ -1) := fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢
        rcases hE i with hleft | hright
        · exact ⟨hi.1, hleft.2⟩
        · exfalso; linarith [hi.2, hright.1]
      have hcnt_le : ((Finset.univ.filter fun i : Fin n ↦ ε n ω i ≤ 0).card : ℝ) ≤ m :=
        by exact_mod_cast (Finset.card_le_card hsub).trans hA
      have hnot : ¬ (1 / 2 : ℝ) * (n : ℝ) ≤
          ((Finset.univ.filter fun i : Fin n ↦ ε n ω i ≤ 0).card : ℝ) := by
        have h2 : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast (rfl : n = 2 * m + 1)
        linarith
      have hpos : 0 < sampleQuantile (ε n ω) (1 / 2) := by
        by_contra! hle
        exact hnot
          ((sampleQuantile_le_iff (Nat.succ_pos _) (ε n ω) (by norm_num) (by norm_num)).mp hle)
      exact (by linarith : (1 : ℝ) ≤ sampleQuantile (ε n ω) (1 / 2) + 1).trans (le_abs_self _)
  refine ⟨plateauCexQ, fun n ↦ Fin n → ℝ, fun _ ↦ inferInstance, P, ε,
    isProbabilityMeasure_plateauCexQ, continuous_cdf_plateauCexQ,
    fun x hx ↦ cdf_plateauCexQ_eq_half hx, genInvCdf_plateauCexQ_half,
    fun _ ↦ inferInstance, fun _ ↦ measurable_id,
    fun n ↦ iIndepFun_pi (μ := fun _ : Fin n ↦ plateauCexQ) (fun _ ↦ aemeasurable_id),
    fun n i ↦ (measurePreserving_eval (fun _ : Fin n ↦ plateauCexQ) i).hasLaw,
    hodd, fun hconv ↦ ?_⟩
  have hlim := ((tendstoInProb_iff _ _ _).mp hconv 1 zero_lt_one).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlim
  exact (hN (2 * N + 1) (by omega)).not_ge (hodd N)

end SignAndPlateauCounterexample

end Papers.arxiv_2502_09145
