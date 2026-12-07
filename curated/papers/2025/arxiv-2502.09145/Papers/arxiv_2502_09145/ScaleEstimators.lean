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

/-!
# Boundedness and Inconsistency of Robust Scale Estimators Under Contamination

Asymptotic boundedness in probability and asymptotic inconsistency (with strict overestimation
under normal uncontaminated errors) of the interquartile range (IQR) and median absolute deviation
(MAD) scale estimators under a fixed asymptotic proportion of contaminated observations
(`arXiv:2502.09145`).

## Main declarations

- `Papers.arxiv_2502_09145.sampleIQR_boundedInProb`,
  `Papers.arxiv_2502_09145.sampleMAD_boundedInProb`:
  boundedness in probability of IQR (`3 / 4 < lam`) and MAD (`1 / 2 < lam`) under
  `IsAssumpIQRBounded`.
- `Papers.arxiv_2502_09145.sampleIQR_tendstoInProb`,
  `Papers.arxiv_2502_09145.sampleIQR_tendstoInProb_of_sharp`,
  `Papers.arxiv_2502_09145.sampleMAD_tendstoInProb`: convergence in probability of
  Gaussian-normalized
  IQR and MAD to `consistencyFactorIQR F lam ϱ * σ₀` and `consistencyFactorMAD F lam ϱ * σ₀`.
- `Papers.arxiv_2502_09145.isAssumpScaleInconsistencySharp_of_gaussianReal`,
  `Papers.arxiv_2502_09145.sampleIQR_tendstoInProb_gaussianReal`,
  `Papers.arxiv_2502_09145.sampleIQR_tendstoInProb_gaussianReal_of_sharp`,
  `Papers.arxiv_2502_09145.sampleMAD_tendstoInProb_gaussianReal`,
  `Papers.arxiv_2502_09145.sampleMAD_tendstoInProb_gaussianReal_of_sharp`: standard normal
  specialization
  showing strict overestimation `σ₀ < ς * σ₀` when `lam < 1`.

## Source correspondence

- `\label{theorem-iqr}`, and
  `\label{rem:consistency_MAD}` in `main.tex` (`arXiv:2502.09145`).

## Formalization Notes

- `\label{assumption-igr-inconsistency}` (`main.tex` lines 344–348) writes `ε_j > max |ε_i|`,
  omits strict monotonicity of `F` on interior levels, and omits outlier divergence when `F` has
  bounded support (`IsAssumpScaleInconsistencySharp`). For IQR (`sampleIQR_tendstoInProb`),
  `|ε_j| > max |ε_i|` suffices without outlier divergence; for MAD (`sampleMAD_tendstoInProb`),
  outlier divergence is needed in general and is automatic for standard normal good errors
  (`isAssumpScaleInconsistencySharp_of_gaussianReal`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2502_09145

/-! ### Boundedness of IQR and MAD under contamination -/

section ScaleBoundedness

/-- When `0 < σ₀`, `3 / 4 < lam` (`IsContaminationIndexSeq ζ lam`), and every interior quantile of
the uncontaminated errors `{ε n ω i : i ∈ ζ n}` is bounded in probability
(`IsAssumpIQRBounded P ε ζ`), `sampleIQR k (fun i ↦ μ₀ + σ₀ * ε n ω i)` is bounded in
probability for every `k : ℝ`. -/
theorem sampleIQR_boundedInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {μ₀ σ₀ lam : ℝ}
    (hσ₀ : 0 < σ₀) (hζ : IsContaminationIndexSeq ζ lam) (hlam : 3 / 4 < lam)
    (h : IsAssumpIQRBounded P ε ζ) (k : ℝ) :
    BoundedInProb P (fun n ω ↦ sampleIQR k (fun i ↦ μ₀ + σ₀ * ε n ω i)) := by
  have h34 := h.boundedInProb_sampleQuantile hζ (by linarith) hlam (p := 3 / 4)
  have h14 := h.boundedInProb_sampleQuantile hζ (by linarith) (by linarith) (p := 1 / 4)
  have heq : (fun n ω ↦ sampleIQR k (fun i ↦ μ₀ + σ₀ * ε n ω i)) = fun n ω ↦
      (σ₀ * k) * (sampleQuantile (ε n ω) (3 / 4) - sampleQuantile (ε n ω) (1 / 4)) := by
    ext n ω; rw [sampleIQR_affine k (ε n ω) μ₀ hσ₀, sampleIQR_apply, mul_assoc]
  rw [heq]; exact (h34.sub h14).const_mul (σ₀ * k)

/-- When `0 < σ₀`, `1 / 2 < lam` (`IsContaminationIndexSeq ζ lam`), and every interior quantile of
the uncontaminated errors `{ε n ω i : i ∈ ζ n}` is bounded in probability
(`IsAssumpIQRBounded P ε ζ`), `sampleMAD k (fun i ↦ μ₀ + σ₀ * ε n ω i)` is bounded in
probability for every `k : ℝ`. -/
theorem sampleMAD_boundedInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {μ₀ σ₀ lam : ℝ}
    (hσ₀ : 0 < σ₀) (hζ : IsContaminationIndexSeq ζ lam) (h : IsAssumpIQRBounded P ε ζ)
    (k : ℝ) :
    BoundedInProb P (fun n ω ↦ sampleMAD k (fun i ↦ μ₀ + σ₀ * ε n ω i)) := by
  have hAbs : IsAssumpIQRBounded P (fun n ω i ↦ |ε n ω i|) ζ :=
    isAssumpIQRBounded_iff.mpr fun _ hp0 hp1 ↦ h.boundedInProb_abs hp0 hp1
  have h12_lo : 1 - lam < (1 / 2 : ℝ) := by linarith [hζ.lam_gt_half]
  have hmed_abs : BoundedInProb P (fun n ω ↦ |sampleQuantile (ε n ω) (1 / 2)|) :=
    (h.boundedInProb_sampleQuantile hζ h12_lo hζ.lam_gt_half).mono_abs (fun _ _ ↦ by rw [abs_abs])
  have habs_med := hAbs.boundedInProb_sampleQuantile hζ h12_lo hζ.lam_gt_half (p := 1 / 2)
  refine ((hmed_abs.add habs_med).const_mul (σ₀ * k)).mono_abs fun n ω ↦ ?_
  rw [sampleMAD_affine k (ε n ω) μ₀ hσ₀, sampleMAD_def, ← mul_assoc,
    abs_mul (σ₀ * k), abs_mul (σ₀ * k)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (σ₀ * k))
  by_cases hn : 0 < n
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    have hnn : 0 ≤ sampleQuantile (fun i ↦ |ε n ω i - sampleQuantile (ε n ω) (1 / 2)|) (1 / 2) := by
      rw [← subsetQuantile_univ]; exact subsetQuantile_abs_nonneg hne _ (by norm_num) (by norm_num)
    have hmono := sampleQuantile_mono (p := 1 / 2)
      (x := fun i ↦ |ε n ω i - sampleQuantile (ε n ω) (1 / 2)|)
      (y := fun i ↦ |sampleQuantile (ε n ω) (1 / 2)| + 1 * |ε n ω i|)
      (fun i ↦ by rw [one_mul, add_comm]; exact abs_sub _ _) (by norm_num) (by norm_num)
    rw [sampleQuantile_affine hn (fun i ↦ |ε n ω i|) |sampleQuantile (ε n ω) (1 / 2)|
      zero_lt_one (by norm_num) (by norm_num), one_mul] at hmono
    rw [abs_of_nonneg hnn]; exact hmono.trans (le_abs_self _)
  · rw [sampleQuantile_apply, dite_eq_right hn, abs_zero]; exact abs_nonneg _

end ScaleBoundedness

/-! ### Asymptotic inconsistency of IQR and MAD under extreme contamination -/

section ScaleInconsistency

private lemma tendstoInProb_const_seq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInProb P (fun n _ ↦ a n) c := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [ha.eventually (Metric.ball_mem_nhds c hε)] with n hn
  have hemp : {ω : Ω n | ε ≤ |a n - c|} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    simpa [Real.dist_eq] using hn
  rw [hemp, measure_empty]

private lemma exists_le_of_pos_subsetCdf {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    {y : Fin n → ℝ} {x : ℝ} (hpos : 0 < subsetCdf s y x) : ∃ i ∈ s, y i ≤ x := by
  rw [subsetCdf_eq_div_card, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hs.card_pos)] at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩

private lemma exists_lt_of_subsetCdf_lt_one {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    {y : Fin n → ℝ} {x : ℝ} (hlt : subsetCdf s y x < 1) : ∃ i ∈ s, x < y i := by
  rw [subsetCdf_eq_div_card, div_lt_one (Nat.cast_pos.mpr hs.card_pos)] at hlt
  have hlt' : (s.filter fun i ↦ y i ≤ x).card < s.card := by exact_mod_cast hlt
  have hsum := Finset.card_filter_add_card_filter_not (s := s) (p := fun i ↦ y i ≤ x)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (s.filter fun i ↦ ¬ y i ≤ x).card)
  exact ⟨i, (Finset.mem_filter.mp hi).1, not_le.mp (Finset.mem_filter.mp hi).2⟩

private lemma tendstoInProb_subsetCdf_add_outliers_of_extreme {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ} {lam ϱ : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam)
    (h_cdf : ∀ x : ℝ, TendstoInProb P (fun n ω ↦ subsetCdf (ζ n) (ε n ω) x) (F x))
    (h_ext : ∀ n ω, ∀ hζn : (ζ n).Nonempty, ∀ j ∉ ζ n,
      (ζ n).sup' hζn (fun i ↦ |ε n ω i|) < |ε n ω j|)
    (h_left : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ)
    {x : ℝ} (hx0 : 0 < F x) (hx1 : F x < 1) :
    TendstoInProb P (fun n ω ↦
      ((Finset.univ.filter fun i ↦ ε n ω i ≤ x).card : ℝ) / (n : ℝ)) (lam * F x + ϱ) := by
  let L : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0
  let O : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j ≤ x then (1 : ℝ) else 0
  have hO : TendstoInProb P O ϱ := by
    intro η hη
    let α : ℝ := min (F x) (1 - F x) / 2
    have hsum : Tendsto (fun n ↦
        P n {ω | α ≤ |subsetCdf (ζ n) (ε n ω) x - F x|} + P n {ω | η ≤ |L n ω - ϱ|})
        atTop (𝓝 0) := by
      simpa only [add_zero] using (h_cdf x α (by positivity)).add (h_left η hη)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hζ.eventually_nonempty] with n hn_ne
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    rw [mem_ofPred_eq] at hω
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hmem
    have hlt := hmem.1; dsimp only [α] at hlt
    have h_lo : 0 < subsetCdf (ζ n) (ε n ω) x := by
      linarith [(abs_lt.mp hlt).1, min_le_left (F x) (1 - F x)]
    have h_hi : subsetCdf (ζ n) (ε n ω) x < 1 := by
      linarith [(abs_lt.mp hlt).2, min_le_right (F x) (1 - F x)]
    have hx_sup : |x| ≤ (ζ n).sup' hn_ne (fun i ↦ |ε n ω i|) := by
      rcases le_or_gt x 0 with hx_le | hx_gt
      · obtain ⟨i, his, hix⟩ := exists_le_of_pos_subsetCdf hn_ne h_lo
        exact (by rw [abs_of_nonpos hx_le, abs_of_nonpos (hix.trans hx_le)]; linarith :
          |x| ≤ |ε n ω i|).trans (Finset.le_sup' (fun k ↦ |ε n ω k|) his)
      · obtain ⟨i, his, hix⟩ := exists_lt_of_subsetCdf_lt_one hn_ne h_hi
        exact (by rw [abs_of_pos hx_gt, abs_of_pos (hx_gt.trans hix)]; exact hix.le :
          |x| ≤ |ε n ω i|).trans (Finset.le_sup' (fun k ↦ |ε n ω k|) his)
    have hOL : O n ω = L n ω := by
      refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hgt : |x| < |ε n ω j| := hx_sup.trans_lt (h_ext n ω hn_ne j (Finset.mem_sdiff.mp hj).2)
      have hiff : ε n ω j ≤ x ↔ ε n ω j < 0 := ⟨fun hle ↦ by
        by_contra! hnn; rw [abs_of_nonneg hnn] at hgt; linarith [le_abs_self x],
        fun hneg ↦ by rw [abs_of_neg hneg] at hgt; linarith [neg_le_abs x]⟩
      simp [hiff]
    rw [hOL] at hω
    exact hmem.2.not_ge hω
  have hratio := tendstoInProb_const_seq P hζ.tendsto_ratio
  refine ((hratio.mul (h_cdf x)).add hO).congr' ?_
  filter_upwards [hζ.eventually_nonempty] with n hn_ne
  refine ae_of_all _ fun ω ↦ ?_
  have hs_pos : (0 : ℝ) < ((ζ n).card : ℝ) := Nat.cast_pos.mpr hn_ne.card_pos
  have hcard_eq : ((Finset.univ.filter fun i ↦ ε n ω i ≤ x).card : ℝ) =
      (((ζ n).filter fun i ↦ ε n ω i ≤ x).card : ℝ) +
        (((Finset.univ \ ζ n).filter fun i ↦ ε n ω i ≤ x).card : ℝ) := by
    exact_mod_cast (by
      conv_lhs => rw [show Finset.univ = ζ n ∪ (Finset.univ \ ζ n) by ext i; simp,
        Finset.filter_union]
      exact Finset.card_union_of_disjoint
        (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
  dsimp only [O]
  rw [subsetCdf_eq_div_card, Finset.sum_boole, inv_mul_eq_div, div_mul_div_comm,
    mul_comm ((ζ n).card : ℝ) _, mul_div_mul_right _ _ hs_pos.ne', ← add_div, hcard_eq]

private lemma tendstoInProb_sampleQuantile_of_extreme {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ} {lam ϱ p : ℝ}
    (hF : IsCdf F) (hF_cont : Continuous F) (hF_strict : StrictMonoOn F (F ⁻¹' Set.Ioo 0 1))
    (hζ : IsContaminationIndexSeq ζ lam)
    (h_cdf : ∀ x : ℝ, TendstoInProb P (fun n ω ↦ subsetCdf (ζ n) (ε n ω) x) (F x))
    (h_ext : ∀ n ω, ∀ hζn : (ζ n).Nonempty, ∀ j ∉ ζ n,
      (ζ n).sup' hζn (fun i ↦ |ε n ω i|) < |ε n ω j|)
    (h_left : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ)
    (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 < (p - ϱ) / lam) (hu1 : (p - ϱ) / lam < 1) :
    TendstoInProb P (fun n ω ↦ sampleQuantile (ε n ω) p) (genInvCdf F ((p - ϱ) / lam)) := by
  let u : ℝ := (p - ϱ) / lam
  let q₀ : ℝ := genInvCdf F u
  have hFu : F q₀ = u := hF.apply_genInvCdf hF_cont hu0 hu1
  have hp_eq : lam * u + ϱ = p := by dsimp [u]; field_simp [hζ.lam_pos.ne']; ring
  intro δ hδ
  obtain ⟨r, hr, hr_cont⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := q₀))
    (min u (1 - u)) (lt_min hu0 (sub_pos.mpr hu1))
  let δ' : ℝ := min δ (r / 2)
  have hδ' : 0 < δ' := lt_min hδ (half_pos hr)
  have hx_Ioo : ∀ y : ℝ, |y - q₀| < r → F y ∈ Set.Ioo 0 1 := fun y hy ↦ by
    have hFdist := Real.dist_eq (F y) (F q₀) ▸ hr_cont (by rwa [Real.dist_eq])
    rw [hFu, abs_lt] at hFdist
    exact ⟨by linarith [min_le_left u (1 - u)], by linarith [min_le_right u (1 - u)]⟩
  let x₁ : ℝ := q₀ - δ'
  let x₂ : ℝ := q₀ + δ' / 2
  have hx₁_Ioo : F x₁ ∈ Set.Ioo 0 1 := hx_Ioo x₁ (by
    rw [show x₁ - q₀ = -δ' by dsimp [x₁]; ring, abs_neg, abs_of_pos hδ']
    exact (min_le_right _ _).trans_lt (half_lt_self hr))
  have hx₂_Ioo : F x₂ ∈ Set.Ioo 0 1 := hx_Ioo x₂ (by
    rw [show x₂ - q₀ = δ' / 2 by dsimp [x₂]; ring, abs_of_pos (half_pos hδ')]
    linarith [min_le_right δ (r / 2)])
  have hq₀_Ioo : F q₀ ∈ Set.Ioo 0 1 := by rw [hFu]; exact ⟨hu0, hu1⟩
  have hx₁_lt : F x₁ < u := by rw [← hFu]; exact hF_strict hx₁_Ioo hq₀_Ioo (by dsimp [x₁]; linarith)
  have hx₂_gt : u < F x₂ := by rw [← hFu]; exact hF_strict hq₀_Ioo hx₂_Ioo (by dsimp [x₂]; linarith)
  let η₁ : ℝ := lam * (u - F x₁)
  let η₂ : ℝ := lam * (F x₂ - u)
  have hconv₁ := tendstoInProb_subsetCdf_add_outliers_of_extreme hζ h_cdf h_ext h_left
    hx₁_Ioo.1 hx₁_Ioo.2 η₁ (mul_pos hζ.lam_pos (sub_pos.mpr hx₁_lt))
  have hconv₂ := tendstoInProb_subsetCdf_add_outliers_of_extreme hζ h_cdf h_ext h_left
    hx₂_Ioo.1 hx₂_Ioo.2 η₂ (mul_pos hζ.lam_pos (sub_pos.mpr hx₂_gt))
  have hcomb : Tendsto (fun n ↦
      P n {ω | η₁ ≤ |((Finset.univ.filter fun i ↦ ε n ω i ≤ x₁).card : ℝ) / (n : ℝ) -
        (lam * F x₁ + ϱ)|} +
      P n {ω | η₂ ≤ |((Finset.univ.filter fun i ↦ ε n ω i ≤ x₂).card : ℝ) / (n : ℝ) -
        (lam * F x₂ + ϱ)|}) atTop (𝓝 0) := by
    simpa only [add_zero] using hconv₁.add hconv₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomb
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hζ.eventually_nonempty] with n hn_ne
  have hn_nat : 0 < n := by obtain ⟨i, _⟩ := hn_ne; exact Fin.pos i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_nat
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  rw [mem_ofPred_eq] at hω
  by_contra hmem
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hmem
  have hlo : x₁ < sampleQuantile (ε n ω) p := by
    by_contra! hle
    have hdiv := (le_div_iff₀ hn_pos).mpr ((sampleQuantile_le_iff hn_nat (ε n ω) hp0 hp1).mp hle)
    have hdiff := (abs_lt.mp hmem.1).2; dsimp [η₁] at hdiff; linarith
  have hhi : sampleQuantile (ε n ω) p ≤ x₂ := by
    rw [sampleQuantile_le_iff hn_nat (ε n ω) hp0 hp1, ← le_div_iff₀ hn_pos]
    have hdiff := (abs_lt.mp hmem.2).1; dsimp [η₂] at hdiff; linarith
  have hsub : |sampleQuantile (ε n ω) p - q₀| < δ' := by
    rw [abs_lt]
    exact ⟨by linarith [show x₁ = q₀ - δ' from rfl],
      by linarith [show x₂ < q₀ + δ' by dsimp [x₂]; linarith]⟩
  exact (hsub.trans_le (min_le_left _ _)).not_ge hω

/-- Asymptotic convergence in probability of the Gaussian-normalized sample IQR to
`consistencyFactorIQR F lam ϱ * σ₀` when `0 < σ₀`, `3 / 4 < lam`, the uncontaminated errors are
i.i.d. with continuous CDF `F` strictly increasing on interior levels, outliers satisfy
`|ε n ω j| > max_{i ∈ ζ n} |ε n ω i|`, and the left-outlier proportion converges in probability
to `ϱ ∈ [0, 1 - lam]`. Outlier divergence (`min_{j ∉ ζ n} |ε n ω j| → ∞`) is not required. -/
theorem sampleIQR_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ}
    {μ₀ σ₀ lam ϱ : ℝ} (hσ₀ : 0 < σ₀) (hζ : IsContaminationIndexSeq ζ lam) (hlam : 3 / 4 < lam)
    (hF : IsCdf F) (hF_cont : Continuous F) (hF_strict : StrictMonoOn F (F ⁻¹' Set.Ioo 0 1))
    (hQ : ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ (∀ x, cdf Q x = F x) ∧
      (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n)) ∧
      ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n))
    (h_ext : ∀ n ω, ∀ hζn : (ζ n).Nonempty, ∀ j ∉ ζ n,
      (ζ n).sup' hζn (fun i ↦ |ε n ω i|) < |ε n ω j|)
    (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1 - lam)
    (h_left : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ) :
    TendstoInProb P (fun n ω ↦ sampleIQR normIQRConst (fun i ↦ μ₀ + σ₀ * ε n ω i))
      (consistencyFactorIQR F lam ϱ * σ₀) := by
  rcases hQ with ⟨Q, _, hQF, hindep, hLaw⟩
  have h_cdf : ∀ x : ℝ, TendstoInProb P (fun n ω ↦ subsetCdf (ζ n) (ε n ω) x) (F x) := fun x ↦ by
    simpa only [hQF x] using tendstoInProb_subsetCdf_pointwise hζ.tendsto_card hindep hLaw x
  have hq34 := tendstoInProb_sampleQuantile_of_extreme hF hF_cont hF_strict hζ h_cdf h_ext h_left
    (p := 3 / 4) (by norm_num) (by norm_num) (div_pos (by linarith) hζ.lam_pos)
    ((div_lt_one hζ.lam_pos).mpr (by linarith))
  have hq14 := tendstoInProb_sampleQuantile_of_extreme hF hF_cont hF_strict hζ h_cdf h_ext h_left
    (p := 1 / 4) (by norm_num) (by norm_num) (div_pos (by linarith) hζ.lam_pos)
    ((div_lt_one hζ.lam_pos).mpr (by linarith))
  have hcomb := (hq34.sub hq14).const_mul (σ₀ * normIQRConst)
  have heq_lhs : (fun n ω ↦ (σ₀ * normIQRConst) *
      (sampleQuantile (ε n ω) (3 / 4) - sampleQuantile (ε n ω) (1 / 4))) =
      fun n ω ↦ sampleIQR normIQRConst (fun i ↦ μ₀ + σ₀ * ε n ω i) := by
    ext n ω; rw [sampleIQR_affine normIQRConst (ε n ω) μ₀ hσ₀, sampleIQR_apply, mul_assoc]
  have heq_rhs : (σ₀ * normIQRConst) *
      (genInvCdf F ((3 / 4 - ϱ) / lam) - genInvCdf F ((1 / 4 - ϱ) / lam)) =
      consistencyFactorIQR F lam ϱ * σ₀ := by
    rw [consistencyFactorIQR_apply]; ring
  rwa [heq_lhs, heq_rhs] at hcomb

/-- Asymptotic convergence in probability of the Gaussian-normalized sample IQR to
`consistencyFactorIQR F lam ϱ * σ₀` under `0 < σ₀`, `3 / 4 < lam` (`IsContaminationIndexSeq ζ
lam`), and `IsAssumpScaleInconsistencySharp P ε ζ F lam ϱ`. -/
theorem sampleIQR_tendstoInProb_of_sharp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ}
    {μ₀ σ₀ lam ϱ : ℝ} (hσ₀ : 0 < σ₀) (hζ : IsContaminationIndexSeq ζ lam) (hlam : 3 / 4 < lam)
    (h : IsAssumpScaleInconsistencySharp P ε ζ F lam ϱ) :
    TendstoInProb P (fun n ω ↦ sampleIQR normIQRConst (fun i ↦ μ₀ + σ₀ * ε n ω i))
      (consistencyFactorIQR F lam ϱ * σ₀) := by
  rcases (isAssumpScaleInconsistencySharp_iff.mp h) with
    ⟨hF, hF_cont, hF_strict, hQ, h_ext, _, hϱ0, hϱ1, h_left⟩
  exact sampleIQR_tendstoInProb hσ₀ hζ hlam hF hF_cont hF_strict hQ h_ext hϱ0 hϱ1 h_left

/-- Asymptotic convergence in probability of the Gaussian-normalized sample MAD to
`consistencyFactorMAD F lam ϱ * σ₀` under `0 < σ₀`, `1 / 2 < lam` (`IsContaminationIndexSeq ζ
lam`), and `IsAssumpScaleInconsistencySharp P ε ζ F lam ϱ`. -/
theorem sampleMAD_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ}
    {μ₀ σ₀ lam ϱ : ℝ} (hσ₀ : 0 < σ₀) (hζ : IsContaminationIndexSeq ζ lam)
    (h : IsAssumpScaleInconsistencySharp P ε ζ F lam ϱ) :
    TendstoInProb P (fun n ω ↦ sampleMAD normMADConst (fun i ↦ μ₀ + σ₀ * ε n ω i))
      (consistencyFactorMAD F lam ϱ * σ₀) := by
  rcases (isAssumpScaleInconsistencySharp_iff.mp h) with
    ⟨hF, hF_cont, hF_strict, ⟨Q, _, hQF, hindep, hLaw⟩, _, h_out, hϱ0, hϱ1, h_left⟩
  have hlam_pos : 0 < lam := hζ.lam_pos
  have hu0 : 0 < (1 / 2 - ϱ) / lam := div_pos (by linarith [hζ.lam_gt_half]) hlam_pos
  have hu1 : (1 / 2 - ϱ) / lam < 1 := (div_lt_one hlam_pos).mpr (by linarith [hζ.lam_gt_half])
  have hcHat := h.tendstoInProb_sampleQuantile hζ (by norm_num) (by norm_num) hu0 hu1
  have hFc : F (genInvCdf F ((1 / 2 - ϱ) / lam)) = (1 / 2 - ϱ) / lam :=
    hF.apply_genInvCdf hF_cont hu0 hu1
  have hc0 : 0 < F (genInvCdf F ((1 / 2 - ϱ) / lam)) := by rw [hFc]; exact hu0
  have hc1 : F (genInvCdf F ((1 / 2 - ϱ) / lam)) < 1 := by rw [hFc]; exact hu1
  have h_unif :=
    tendstoInProb_kolmogorovCdfDist_subsetCdf hF hF_cont hQF hζ.tendsto_card hindep hLaw
  have h_abs := tendstoInProb_sampleQuantile_abs_sub hF hF_cont hF_strict hζ hc0 hc1 hcHat h_unif
    h_out (by norm_num) hζ.lam_gt_half
  have hcomb := h_abs.const_mul (σ₀ * normMADConst)
  have heq_lhs : (fun n ω ↦ (σ₀ * normMADConst) *
      sampleQuantile (fun i ↦ |ε n ω i - sampleQuantile (ε n ω) (1 / 2)|) (1 / 2)) =
      fun n ω ↦ sampleMAD normMADConst (fun i ↦ μ₀ + σ₀ * ε n ω i) := by
    ext n ω; rw [sampleMAD_affine normMADConst (ε n ω) μ₀ hσ₀, sampleMAD_def, mul_assoc]
  have heq_rhs : (σ₀ * normMADConst) *
      genInvCdf (foldedAbsCdf F (genInvCdf F ((1 / 2 - ϱ) / lam))) ((1 / 2) / lam) =
      consistencyFactorMAD F lam ϱ * σ₀ := by
    rw [show (1 / 2 : ℝ) / lam = 1 / (2 * lam) by ring,
      consistencyFactorMAD_eq_genInvCdf_foldedAbsCdf hF hF_cont hF_strict hζ.lam_gt_half hϱ0 hϱ1,
      normMADConst_def]; ring
  rwa [heq_lhs, heq_rhs] at hcomb

end ScaleInconsistency

/-! ### Standard normal specialization and strict overestimation -/

section GaussianScaleOverestimation

/-- Standard normal i.i.d. uncontaminated errors combined with extreme outliers
(`|ε n ω j| > max_{i ∈ ζ n} |ε n ω i|`) and converging left-outlier proportion automatically
satisfy `IsAssumpScaleInconsistencySharp P ε ζ (cdf (gaussianReal 0 1)) lam ϱ`, including
outlier divergence in probability. -/
theorem isAssumpScaleInconsistencySharp_of_gaussianReal {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {lam ϱ : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam)
    (hindep : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hLaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) (gaussianReal 0 1) (P n))
    (h_ext : ∀ n ω, ∀ hζn : (ζ n).Nonempty, ∀ j ∉ ζ n,
      (ζ n).sup' hζn (fun i ↦ |ε n ω i|) < |ε n ω j|)
    (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1 - lam)
    (h_left : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ) :
    IsAssumpScaleInconsistencySharp P ε ζ (cdf (gaussianReal 0 1)) lam ϱ := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h_out : ∀ M : ℝ, Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, |ε n ω j| ≤ M}) atTop (𝓝 0) := by
    intro M
    let x : ℝ := max M 0 + 1
    have hx_pos : 0 < x := by positivity
    have hcdf_lt : cdf (gaussianReal 0 1) x < 1 :=
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (lt_add_one x)).trans_le
        (cdf_le_one _ _)
    let η : ℝ := (1 - cdf (gaussianReal 0 1) x) / 2
    have hpt := tendstoInProb_subsetCdf_pointwise hζ.tendsto_card hindep hLaw x η (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpt
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hζ.eventually_nonempty] with n hn_ne
    refine measure_mono fun ω hω ↦ ?_
    rw [mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨j, hj, hjM⟩
    by_contra! hlt
    have h_hi : subsetCdf (ζ n) (ε n ω) x < 1 := by
      dsimp only [η] at hlt; linarith [(abs_lt.mp hlt).2]
    obtain ⟨i, his, hix⟩ := exists_lt_of_subsetCdf_lt_one hn_ne h_hi
    have hi_abs : x < |ε n ω i| := by rw [abs_of_pos (hx_pos.trans hix)]; exact hix
    have hj_gt : |ε n ω i| < |ε n ω j| :=
      (Finset.le_sup' (fun k ↦ |ε n ω k|) his).trans_lt (h_ext n ω hn_ne j hj)
    dsimp [x] at hi_abs; linarith [le_max_left M 0]
  rw [isAssumpScaleInconsistencySharp_iff]
  exact ⟨isCdf_cdf (gaussianReal 0 1), Measure.continuous_cdf_of_noAtoms _,
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _,
    ⟨gaussianReal 0 1, inferInstance, fun _ ↦ rfl, hindep, hLaw⟩,
    h_ext, h_out, hϱ0, hϱ1, h_left⟩

/-- Under `IsAssumpScaleInconsistencySharp` with standard normal uncontaminated errors and
`3 / 4 < lam < 1`, the Gaussian-normalized sample IQR converges in probability to
`consistencyFactorIQR (cdf (gaussianReal 0 1)) lam ϱ * σ₀` and strictly overestimates `σ₀`. -/
theorem sampleIQR_tendstoInProb_gaussianReal_of_sharp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {μ₀ σ₀ lam ϱ : ℝ}
    (hσ₀ : 0 < σ₀) (hζ : IsContaminationIndexSeq ζ lam) (hlam0 : 3 / 4 < lam) (hlam1 : lam < 1)
    (h : IsAssumpScaleInconsistencySharp P ε ζ (cdf (gaussianReal 0 1)) lam ϱ) :
    TendstoInProb P (fun n ω ↦ sampleIQR normIQRConst (fun i ↦ μ₀ + σ₀ * ε n ω i))
        (consistencyFactorIQR (cdf (gaussianReal 0 1)) lam ϱ * σ₀) ∧
      σ₀ < consistencyFactorIQR (cdf (gaussianReal 0 1)) lam ϱ * σ₀ := by
  rcases (isAssumpScaleInconsistencySharp_iff.mp h) with ⟨_, _, _, _, _, _, hϱ0, hϱ1, _⟩
  exact ⟨sampleIQR_tendstoInProb_of_sharp hσ₀ hζ hlam0 h,
    lt_mul_of_one_lt_left hσ₀ (one_lt_consistencyFactorIQR_gaussianReal hlam0 hlam1 hϱ0 hϱ1)⟩

/-- Under standard normal i.i.d. uncontaminated errors with `3 / 4 < lam < 1`, extreme outliers
(`|ε n ω j| > max_{i ∈ ζ n} |ε n ω i|`), and converging left-outlier proportion `ϱ ∈ [0, 1 -
lam]`, the Gaussian-normalized sample IQR converges in probability to
`consistencyFactorIQR (cdf (gaussianReal 0 1)) lam ϱ * σ₀` and strictly overestimates `σ₀`. -/
theorem sampleIQR_tendstoInProb_gaussianReal {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {μ₀ σ₀ lam ϱ : ℝ}
    (hσ₀ : 0 < σ₀) (hζ : IsContaminationIndexSeq ζ lam) (hlam0 : 3 / 4 < lam) (hlam1 : lam < 1)
    (hindep : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hLaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) (gaussianReal 0 1) (P n))
    (h_ext : ∀ n ω, ∀ hζn : (ζ n).Nonempty, ∀ j ∉ ζ n,
      (ζ n).sup' hζn (fun i ↦ |ε n ω i|) < |ε n ω j|)
    (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1 - lam)
    (h_left : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ) :
    TendstoInProb P (fun n ω ↦ sampleIQR normIQRConst (fun i ↦ μ₀ + σ₀ * ε n ω i))
        (consistencyFactorIQR (cdf (gaussianReal 0 1)) lam ϱ * σ₀) ∧
      σ₀ < consistencyFactorIQR (cdf (gaussianReal 0 1)) lam ϱ * σ₀ :=
  sampleIQR_tendstoInProb_gaussianReal_of_sharp hσ₀ hζ hlam0 hlam1
    (isAssumpScaleInconsistencySharp_of_gaussianReal hζ hindep hLaw h_ext hϱ0 hϱ1 h_left)

/-- Under `IsAssumpScaleInconsistencySharp` with standard normal uncontaminated errors and
`1 / 2 < lam < 1`, the Gaussian-normalized sample MAD converges in probability to
`consistencyFactorMAD (cdf (gaussianReal 0 1)) lam ϱ * σ₀` and strictly overestimates `σ₀`. -/
theorem sampleMAD_tendstoInProb_gaussianReal_of_sharp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {μ₀ σ₀ lam ϱ : ℝ}
    (hσ₀ : 0 < σ₀) (hζ : IsContaminationIndexSeq ζ lam) (hlam1 : lam < 1)
    (h : IsAssumpScaleInconsistencySharp P ε ζ (cdf (gaussianReal 0 1)) lam ϱ) :
    TendstoInProb P (fun n ω ↦ sampleMAD normMADConst (fun i ↦ μ₀ + σ₀ * ε n ω i))
        (consistencyFactorMAD (cdf (gaussianReal 0 1)) lam ϱ * σ₀) ∧
      σ₀ < consistencyFactorMAD (cdf (gaussianReal 0 1)) lam ϱ * σ₀ := by
  rcases (isAssumpScaleInconsistencySharp_iff.mp h) with ⟨_, _, _, _, _, _, hϱ0, hϱ1, _⟩
  exact ⟨sampleMAD_tendstoInProb hσ₀ hζ h,
    lt_mul_of_one_lt_left hσ₀
      (one_lt_consistencyFactorMAD_gaussianReal hζ.lam_gt_half hlam1 hϱ0 hϱ1)⟩

/-- Under standard normal i.i.d. uncontaminated errors with `1 / 2 < lam < 1`, extreme outliers
(`|ε n ω j| > max_{i ∈ ζ n} |ε n ω i|`), and converging left-outlier proportion `ϱ ∈ [0, 1 -
lam]`, the Gaussian-normalized sample MAD converges in probability to
`consistencyFactorMAD (cdf (gaussianReal 0 1)) lam ϱ * σ₀` and strictly overestimates `σ₀`. -/
theorem sampleMAD_tendstoInProb_gaussianReal {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {μ₀ σ₀ lam ϱ : ℝ}
    (hσ₀ : 0 < σ₀) (hζ : IsContaminationIndexSeq ζ lam) (hlam1 : lam < 1)
    (hindep : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hLaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) (gaussianReal 0 1) (P n))
    (h_ext : ∀ n ω, ∀ hζn : (ζ n).Nonempty, ∀ j ∉ ζ n,
      (ζ n).sup' hζn (fun i ↦ |ε n ω i|) < |ε n ω j|)
    (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1 - lam)
    (h_left : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ) :
    TendstoInProb P (fun n ω ↦ sampleMAD normMADConst (fun i ↦ μ₀ + σ₀ * ε n ω i))
        (consistencyFactorMAD (cdf (gaussianReal 0 1)) lam ϱ * σ₀) ∧
      σ₀ < consistencyFactorMAD (cdf (gaussianReal 0 1)) lam ϱ * σ₀ :=
  sampleMAD_tendstoInProb_gaussianReal_of_sharp hσ₀ hζ hlam1
    (isAssumpScaleInconsistencySharp_of_gaussianReal hζ hindep hLaw h_ext hϱ0 hϱ1 h_left)

end GaussianScaleOverestimation

end Papers.arxiv_2502_09145
