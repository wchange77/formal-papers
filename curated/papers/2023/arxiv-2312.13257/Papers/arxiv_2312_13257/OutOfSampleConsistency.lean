module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13257.Asymptotics
public import Papers.arxiv_2312_13257.Invariance
public import Papers.arxiv_2312_13257.SmoothedConsistency
public import Papers.arxiv_2312_13257.SmoothedConsistencySub
public import Papers.arxiv_2312_13257.SmoothedConvergence
public import Papers.arxiv_2312_13257.SmoothedConvergenceSub
public import Papers.arxiv_2312_13257.SmoothedVanishing
public import Papers.arxiv_2312_13257.TraceLowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Consistency of Out-of-Sample Error Estimation (`th:ofs`, `prop:relaxed`, `cor:tuning`)

Establishes consistency of the observable out-of-sample risk estimator `estOutOfSampleRisk` and
model selection across finitely many candidate losses:
1. `th_ofs_limits` and `th_ofs` (`\label{th:ofs}`, `main.tex:645-652, 1817-1835`): under
   `AsLoss ρ`, `AsNoise F_eps F F_tilde φ`, `(Sigma n).PosDef`, and `p n / n → γ ∈ (0, 1)`,
   `R_n →^p α²`, `R̂_n →^p α²`, and `R_n - R̂_n →^p 0`.
2. `prop_relaxed_limits` and `prop_relaxed` (`\label{prop:relaxed}`, `main.tex:663-676, 1836-1860`):
   same consistency when `F_eps n` has vanishing smooth component `σ n → 0` with
   `n ^ (-1 / 8 : ℝ) ≤ σ n` eventually, covering both `F_tilde = δ₀` and `F_tilde ≠ δ₀`.
3. `tendstoInProbability_argmin_sub_inf'`, `cor_tuning`, and `cor_tuning_relaxed`
   (`\label{cor:tuning}`, `main.tex:682-692, 1862-1884`): selecting among finitely many candidate
   losses by minimizing `R̂_k` achieves the optimal out-of-sample risk up to `o_P(1)`.

## Main declarations

- `Papers.arxiv_2312_13257.tendstoInProbability_argmin_sub_inf'`
- `Papers.arxiv_2312_13257.tendstoInProbability_argmin_sub_inf_det'`
- `Papers.arxiv_2312_13257.th_ofs_limits`, `Papers.arxiv_2312_13257.th_ofs`
- `Papers.arxiv_2312_13257.prop_relaxed_limits`, `Papers.arxiv_2312_13257.prop_relaxed`
- `Papers.arxiv_2312_13257.cor_tuning`, `Papers.arxiv_2312_13257.cor_tuning_relaxed`

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 645–692, 1817–1884.

## Formalization notes

- Per `main.tex:514-515, 994`, whitening `G = X Σ^{-1/2}` requires `(Sigma n).PosDef` (witnessed
  by `ErrataWitness.lean`).
- In `main.tex:1824`, the first term of `\eqref{decomposition}` prints `‖ĥ‖²` instead of `‖h_μ‖²`;
  the algebraic identity uses `‖h_μ‖²`, matching `lm:str_smoothed`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Asymptotic and Finite-Candidate Selection Helpers -/

section ConsistencyHelpers

private lemma tendstoInProbability_sub' {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : ∀ n, Ω n → ℝ} {L M : ℕ → ℝ}
    (hX : TendstoInProbability P X L) (hY : TendstoInProbability P Y M) :
    TendstoInProbability P (fun n q ↦ X n q - Y n q) (fun n ↦ L n - M n) := by
  have hX' : IsLittleOP P (fun n q ↦ X n q - L n) (fun _ ↦ 1) :=
    (isLittleOP_one_iff_tendstoInProbability P (fun n q ↦ X n q - L n)).mpr (by
      rw [tendstoInProbability_def] at hX ⊢
      intro δ hδ
      simpa only [sub_zero] using hX δ hδ)
  have hY' : IsLittleOP P (fun n q ↦ Y n q - M n) (fun _ ↦ 1) :=
    (isLittleOP_one_iff_tendstoInProbability P (fun n q ↦ Y n q - M n)).mpr (by
      rw [tendstoInProbability_def] at hY ⊢
      intro δ hδ
      simpa only [sub_zero] using hY δ hδ)
  have hsub := hX'.sub hY'
  have heq : (fun n q ↦ (X n q - L n) - (Y n q - M n)) =
      fun n q ↦ (X n q - Y n q) - (L n - M n) := by
    funext n q; ring
  rw [heq] at hsub
  have ht := (isLittleOP_one_iff_tendstoInProbability P
    (fun n q ↦ (X n q - Y n q) - (L n - M n))).mp hsub
  rw [tendstoInProbability_def] at ht ⊢
  intro δ hδ
  simpa only [sub_zero] using ht δ hδ

private lemma isLittleOP_of_eventually_eq' {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ} {r : ℕ → ℝ}
    (heq : ∀ᶠ n in atTop, ∀ q, X n q = Y n q) (hY : IsLittleOP P Y r) :
    IsLittleOP P X r := by
  rw [isLittleOP_def] at hY ⊢
  intro δ hδ
  refine (hY δ hδ).congr' (heq.mono fun n hn ↦ ?_)
  congr 1; ext q; simp [hn q]

private lemma isLittleOP_one_of_rpow_inv {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} {a : ℝ} (ha : a ≤ 0)
    (hX : IsLittleOP P X (fun n ↦ (n : ℝ) ^ a)) :
    IsLittleOP P X (fun _ ↦ 1) := by
  rw [isLittleOP_def] at hX ⊢
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX δ hδ)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)
  simp only [mem_ofPred_eq, abs_one, mul_one] at hq ⊢
  have hle1 : (n : ℝ) ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) ha
  have hnn : 0 ≤ (n : ℝ) ^ a := Real.rpow_nonneg (Nat.cast_nonneg n) a
  rw [abs_of_nonneg hnn]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hδ.le hle1) hq

private lemma isLittleOP_det_mul' {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {r s : ℕ → ℝ}
    (hX : IsLittleOP P X r) :
    IsLittleOP P (fun n q ↦ s n * X n q) (fun n ↦ s n * r n) := by
  rw [isLittleOP_def] at hX ⊢
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX δ hδ)
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  by_cases hs : s n = 0
  · simp [hs]
  · have hs_pos : 0 < |s n| := abs_pos.mpr hs
    have heq : {q | δ * |s n * r n| < |s n * X n q|} = {q | δ * |r n| < |X n q|} := by
      ext q; simp only [mem_ofPred_eq, abs_mul]
      rw [show δ * (|s n| * |r n|) = |s n| * (δ * |r n|) by ring]
      exact mul_lt_mul_iff_of_pos_left hs_pos
    rw [heq]

private lemma isBigOP_det_eventually_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {d : ℕ → ℝ} {B : ℝ}
    (hd : ∀ᶠ n in atTop, |d n| ≤ B) :
    IsBigOP P (fun n _ ↦ d n) (fun _ ↦ 1) :=
  isBigOP_of_eventually_ae_le (C := B) (hd.mono fun _ hn ↦ ae_of_all _ fun _ ↦ by simpa using hn)

private lemma isLittleOP_inv_mul_rpow {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} {a : ℝ} (ha : a < 1)
    (hX : IsLittleOP P X (fun n ↦ (n : ℝ) ^ a)) :
    IsLittleOP P (fun n q ↦ (n : ℝ)⁻¹ * X n q) (fun _ ↦ 1) := by
  have hm := isLittleOP_det_mul' (s := fun n : ℕ ↦ (n : ℝ)⁻¹) hX
  have heq : IsLittleOP P (fun n q ↦ (n : ℝ)⁻¹ * X n q) (fun n ↦ (n : ℝ) ^ (a - 1)) := by
    rw [isLittleOP_def] at hm ⊢
    intro δ hδ
    refine (hm δ hδ).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hr : (n : ℝ)⁻¹ * (n : ℝ) ^ a = (n : ℝ) ^ (a - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
    congr 1; ext q; simp [hr]
  exact isLittleOP_one_of_rpow_inv (by linarith) heq

private lemma tendstoInProbability_comp_measurePreserving
    {Ω₁ Ω₂ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    {P : ∀ n, Measure (Ω₁ n)} {Q : ∀ n, Measure (Ω₂ n)}
    {T : ∀ n, Ω₁ n → Ω₂ n} (hmp : ∀ n, MeasurePreserving (T n) (P n) (Q n))
    {Y : ∀ n, Ω₂ n → ℝ} (hY : ∀ n, Measurable (Y n)) {L : ℕ → ℝ} :
    TendstoInProbability Q Y L ↔ TendstoInProbability P (fun n q ↦ Y n (T n q)) L := by
  rw [tendstoInProbability_def, tendstoInProbability_def]
  refine forall₂_congr fun δ _ ↦ ?_
  have heq (n : ℕ) : (P n).real {q | δ < |Y n (T n q) - L n|} =
      (Q n).real {x | δ < |Y n x - L n|} := by
    have hs : MeasurableSet {x : Ω₂ n | δ < |Y n x - L n|} :=
      measurableSet_lt measurable_const ((hY n).sub measurable_const).norm
    have hpre : T n ⁻¹' {x | δ < |Y n x - L n|} = {q | δ < |Y n (T n q) - L n|} := rfl
    rw [Measure.real, Measure.real, ← hpre, (hmp n).measure_preimage hs.nullMeasurableSet]
  simp_rw [heq]

private lemma measurable_unreg_norm_sq {n p : ℕ}
    {hHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hmeas : Measurable hHat) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖hHat q‖ ^ 2) :=
  (hmeas.norm).pow_const 2

private lemma measurable_unreg_estRisk {n p : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {hHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hmeas : Measurable hHat)
    (hopt : ∀ G ε', IsMinOn (mEstimatorObj ρ G ε') Set.univ (hHat (G, ε'))) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      (p : ℝ) * ‖vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat q))‖ ^ 2 /
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat (q.1, ε')))) q.2) ^ 2) := by
  have hm_lin : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      q.1.toEuclideanLin (hHat q)) := by
    have heq : (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        q.1.toEuclideanLin (hHat q)) =
        fun q ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin p, q.1 i j * (hHat q) j) := by
      ext q i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hmeas))
  have hm_psi : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat q))) :=
    (lipschitzWith_vecMap hρ.lipschitzOne).continuous.measurable.comp (measurable_snd.sub hm_lin)
  have hm_tr := measurable_unregJacobianTrace hρ hmeas hopt
  exact ((hm_psi.norm.pow_const 2).const_mul (p : ℝ)).div (hm_tr.pow_const 2)

/-- **Abstract finite-candidate `argmin` risk consistency (`\label{cor:tuning}`,
`main.tex:1862-1884`)**: if `R_k - R̂_k →^p 0` for each candidate `k : ι` in a finite nonempty
index type `ι`, and `kHat` minimizes `R̂_k`, then `R_{kHat} - min_{k} R_k →^p 0`. -/
theorem tendstoInProbability_argmin_sub_inf' {ι : Type*} [Fintype ι] [Nonempty ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    (R Rhat : ∀ n, ι → Ω n → ℝ) (kHat : ∀ n, Ω n → ι)
    (hopt : ∀ n ω k, Rhat n (kHat n ω) ω ≤ Rhat n k ω)
    (hcons : ∀ k : ι, TendstoInProbability P (fun n ω ↦ R n k ω - Rhat n k ω) (fun _ ↦ 0)) :
    TendstoInProbability P
      (fun n ω ↦ R n (kHat n ω) ω - Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R n k ω))
      (fun _ ↦ 0) := by
  rw [tendstoInProbability_def]
  intro δ hδ
  have hsum_tend : Tendsto (fun n : ℕ ↦
      ∑ k : ι, (P n).real {ω | δ / 2 < |R n k ω - Rhat n k ω|}) atTop (𝓝 0) := by
    classical
    have hpt (k : ι) :
        Tendsto (fun n : ℕ ↦ (P n).real {ω | δ / 2 < |R n k ω - Rhat n k ω|}) atTop (𝓝 0) := by
      simpa only [sub_zero] using
        (tendstoInProbability_def P _ _).mp (hcons k) (δ / 2) (half_pos hδ)
    suffices ∀ s : Finset ι,
        Tendsto (fun n : ℕ ↦ ∑ k ∈ s, (P n).real {ω | δ / 2 < |R n k ω - Rhat n k ω|})
          atTop (𝓝 0) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      simpa only [add_zero] using (hpt a).add ih
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hsub : {ω | δ < |R n (kHat n ω) ω -
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R n k ω) - 0|} ⊆
      ⋃ k : ι, {ω | δ / 2 < |R n k ω - Rhat n k ω|} := fun ω hω ↦ by
    rw [mem_ofPred_eq, sub_zero] at hω
    have hle_inf : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R n k ω) ≤ R n (kHat n ω) ω :=
      Finset.inf'_le (fun k ↦ R n k ω) (Finset.mem_univ (kHat n ω))
    have hgt : δ < R n (kHat n ω) ω - Finset.univ.inf' Finset.univ_nonempty (fun k ↦ R n k ω) := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hle_inf)] at hω
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ R n k ω)
    rw [hk₀] at hgt
    have hbound : R n (kHat n ω) ω - R n k₀ ω ≤
        |R n (kHat n ω) ω - Rhat n (kHat n ω) ω| + |R n k₀ ω - Rhat n k₀ ω| := by
      have h1 := le_abs_self (R n (kHat n ω) ω - Rhat n (kHat n ω) ω)
      have h2 := neg_le_abs (R n k₀ ω - Rhat n k₀ ω)
      linarith [hopt n ω k₀]
    rw [Set.mem_iUnion]
    by_cases hA : δ / 2 < |R n (kHat n ω) ω - Rhat n (kHat n ω) ω|
    · exact ⟨kHat n ω, hA⟩
    · refine ⟨k₀, ?_⟩
      simp only [mem_ofPred_eq] at hA ⊢
      linarith
  have hm_union : P n (⋃ k : ι, {ω | δ / 2 < |R n k ω - Rhat n k ω|}) ≤
      ∑ k : ι, P n {ω | δ / 2 < |R n k ω - Rhat n k ω|} := by
    have htsum := measure_iUnion_le (μ := P n) (fun k : ι ↦ {ω | δ / 2 < |R n k ω - Rhat n k ω|})
    simpa only [tsum_fintype] using htsum
  have hreal : (P n).real (⋃ k : ι, {ω | δ / 2 < |R n k ω - Rhat n k ω|}) ≤
      ∑ k : ι, (P n).real {ω | δ / 2 < |R n k ω - Rhat n k ω|} := by
    have hfin_sum : ∑ k : ι, P n {ω | δ / 2 < |R n k ω - Rhat n k ω|} ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top (P n) _
    calc (P n).real (⋃ k : ι, {ω | δ / 2 < |R n k ω - Rhat n k ω|})
        ≤ (∑ k : ι, P n {ω | δ / 2 < |R n k ω - Rhat n k ω|}).toReal :=
          ENNReal.toReal_mono hfin_sum hm_union
      _ = ∑ k : ι, (P n).real {ω | δ / 2 < |R n k ω - Rhat n k ω|} :=
          ENNReal.toReal_sum fun k _ ↦ measure_ne_top (P n) _
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hreal

/-- Specialization of `tendstoInProbability_argmin_sub_inf'` to deterministic limit risks
`L : ι → ℝ` (`lm:tuning_delta`, `main.tex:2109-2114`): if `R̂_n k →^p L k` for all `k : ι`,
then `L (kHat n ω) - min_{k} L k →^p 0`. -/
theorem tendstoInProbability_argmin_sub_inf_det' {ι : Type*} [Fintype ι] [Nonempty ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    (L : ι → ℝ) (Rhat : ∀ n, ι → Ω n → ℝ) (kHat : ∀ n, Ω n → ι)
    (hopt : ∀ n ω k, Rhat n (kHat n ω) ω ≤ Rhat n k ω)
    (hcons : ∀ k : ι, TendstoInProbability P (fun n ω ↦ Rhat n k ω) (fun _ ↦ L k)) :
    TendstoInProbability P
      (fun n ω ↦ L (kHat n ω) - Finset.univ.inf' Finset.univ_nonempty L)
      (fun _ ↦ 0) := by
  refine tendstoInProbability_argmin_sub_inf' (fun _ k _ ↦ L k) Rhat kHat hopt fun k ↦ ?_
  rw [tendstoInProbability_def]
  intro δ hδ
  have hk := (tendstoInProbability_def P _ _).mp (hcons k) δ hδ
  simpa only [sub_zero, abs_sub_comm (L k)] using hk

end ConsistencyHelpers

/-! ### 2. Unified Whitened Consistency and Main Theorems (`th:ofs`, `prop:relaxed`) -/

section WhitenedAndMain

private lemma whitened_ofs_limits_of_bounds
    {γ : ℝ} (_hγ0 : 0 < γ) (_hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {P_ε : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))} [∀ n, IsProbabilityMeasure (P_ε n)]
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q))
    {c α_lim B_val : ℝ} (hc0 : 0 < c) (hB0 : 0 < B_val)
    (ht_h0 : TendstoInProbability
      (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ ‖hHat n q‖ ^ 2) (fun _ ↦ α_lim ^ 2))
    (ht_hμ : TendstoInProbability
      (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2) (fun _ ↦ α_lim ^ 2))
    (hbig_hμ : IsBigOP
      (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2) (fun _ ↦ 1))
    (hpsi_diff : IsLittleOP
      (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ ‖vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))‖ ^ 2 -
        ‖vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin
          (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2))‖ ^ 2)
      (fun n ↦ (n : ℝ) ^ (1 - c / 2)))
    (hstr : IsBigOP
      (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ (p n : ℝ) / (n : ℝ) *
        ‖vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin
          (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2))‖ ^ 2 -
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 ε'))) q.2 ^ 2 /
          (n : ℝ)) *
          ‖ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 q.2‖ ^ 2)
      (fun n ↦ (n : ℝ) ^ (1 - c)))
    (hdiffV_sq : IsLittleOP
      (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 ε'))) q.2) ^ 2 -
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2) ^ 2)
      (fun n ↦ (n : ℝ) ^ 2))
    (hlb : Tendsto (fun n ↦ ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)).real
      {q | B_val ≤ (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2) ^ 2 / (n : ℝ) ^ 2})
      atTop (𝓝 1)) :
    let P := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)
    let ψ₀ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))
    let trV_0 := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2
    let Rhat_w := fun n q ↦ (p n : ℝ) * ‖ψ₀ n q‖ ^ 2 / (trV_0 n q) ^ 2
    TendstoInProbability P (fun n q ↦ ‖hHat n q‖ ^ 2 - Rhat_w n q) (fun _ ↦ 0) ∧
      TendstoInProbability P (fun n q ↦ ‖hHat n q‖ ^ 2) (fun _ ↦ α_lim ^ 2) ∧
      TendstoInProbability P Rhat_w (fun _ ↦ α_lim ^ 2) := by
  intro P ψ₀ trV_0 Rhat_w
  let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
  let h_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    ridgeMEstimator ρ (μ n) q.1 q.2
  let ψ_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (h_μ n q))
  let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
  have hp_bdd : IsBigOP P (fun n _ ↦ (p n : ℝ) / (n : ℝ)) (fun _ ↦ 1) := by
    refine isBigOP_det_eventually_bound (B := |γ| + 1) ?_
    filter_upwards [hp.eventually (Metric.ball_mem_nhds γ one_pos)] with n hn
    rw [Real.dist_eq] at hn
    have habs : |(p n : ℝ) / (n : ℝ)| - |γ| ≤ |(p n : ℝ) / (n : ℝ) - γ| :=
      abs_sub_abs_le_abs_sub _ _
    linarith
  have hterm1 : IsLittleOP P (fun n q ↦
      (n : ℝ)⁻¹ * ((p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
        (trV_μ n q ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2)) (fun _ ↦ 1) := by
    have hmul : IsBigOP P (fun n q ↦ (n : ℝ)⁻¹ * ((p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
        (trV_μ n q ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2)) (fun n ↦ (n : ℝ)⁻¹ * (n : ℝ) ^ (1 - c)) := by
      have hdet : IsBigOP P (fun n _ ↦ (n : ℝ)⁻¹) (fun n ↦ (n : ℝ)⁻¹) :=
        isBigOP_of_eventually_ae_le (C := 1) (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
          rw [one_mul])
      exact hdet.mul hstr
    have hrpow : IsBigOP P (fun n q ↦ (n : ℝ)⁻¹ * ((p n : ℝ) / (n : ℝ) * ‖ψ_μ n q‖ ^ 2 -
        (trV_μ n q ^ 2 / (n : ℝ)) * ‖h_μ n q‖ ^ 2)) (fun n ↦ (n : ℝ) ^ (-c)) := by
      refine hmul.mono (C := 1) (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hrate : (n : ℝ)⁻¹ * (n : ℝ) ^ (1 - c) = (n : ℝ) ^ (-c) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
      rw [one_mul, hrate]
    have ht_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-c)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hc0).comp tendsto_natCast_atTop_atTop
    exact hrpow.isLittleOP_one_of_tendsto ht_zero
  have hterm2 : IsLittleOP P (fun n q ↦
      ((p n : ℝ) / (n : ℝ) ^ 2) * (‖ψ₀ n q‖ ^ 2 - ‖ψ_μ n q‖ ^ 2)) (fun _ ↦ 1) := by
    have hinv := isLittleOP_inv_mul_rpow (a := 1 - c / 2) (by linarith) hpsi_diff
    have hprod : IsLittleOP P (fun n q ↦ ((p n : ℝ) / (n : ℝ)) * ((n : ℝ)⁻¹ *
        (‖ψ₀ n q‖ ^ 2 - ‖ψ_μ n q‖ ^ 2))) (fun _ ↦ 1) := by
      simpa only [one_mul] using hp_bdd.mul_isLittleOP hinv
    refine isLittleOP_of_eventually_eq' (eventually_ge_atTop 1 |>.mono fun n hn q ↦ ?_) hprod
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hn_ne]
  have hterm3 : IsLittleOP P (fun n q ↦
      ((trV_μ n q ^ 2 - trV_0 n q ^ 2) / (n : ℝ) ^ 2) * ‖h_μ n q‖ ^ 2) (fun _ ↦ 1) := by
    have hV_norm := isLittleOP_det_mul' (s := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) hdiffV_sq
    have hV_one : IsLittleOP P (fun n q ↦ (trV_μ n q ^ 2 - trV_0 n q ^ 2) / (n : ℝ) ^ 2)
        (fun _ ↦ 1) := by
      rw [isLittleOP_def] at hV_norm ⊢
      intro δ hδ
      refine (hV_norm δ hδ).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
      congr 1; ext q
      simp only [mem_ofPred_eq, abs_one, mul_one, abs_mul, abs_inv, abs_of_pos hsq_pos,
        inv_mul_cancel₀ hsq_pos.ne', div_eq_mul_inv]
      rw [mul_comm _ ((n : ℝ) ^ 2)⁻¹]
    simpa only [mul_one] using hV_one.mul_isBigOP hbig_hμ
  have hterm4 : IsLittleOP P (fun n q ↦
      (trV_0 n q ^ 2 / (n : ℝ) ^ 2) * (‖h_μ n q‖ ^ 2 - ‖hHat n q‖ ^ 2)) (fun _ ↦ 1) := by
    have htr_big : IsBigOP P (fun n q ↦ trV_0 n q ^ 2 / (n : ℝ) ^ 2) (fun _ ↦ 1) := by
      refine isBigOP_of_eventually_ae_le (C := 1) (eventually_ge_atTop 1 |>.mono fun n hn ↦
        ae_of_all _ fun q ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hbd : |trV_0 n q| ≤ (n : ℝ) :=
        abs_unregJacobianTrace_le hρ (fun G ε' ↦ hopt n (G, ε')) q.1 q.2
      rw [abs_one, mul_one, abs_of_nonneg (by positivity), div_le_one (sq_pos_of_pos hn_pos)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2
    have hsub_t := tendstoInProbability_sub' ht_hμ ht_h0
    have hdiff_h : IsLittleOP P (fun n q ↦ ‖h_μ n q‖ ^ 2 - ‖hHat n q‖ ^ 2) (fun _ ↦ 1) :=
      (isLittleOP_one_iff_tendstoInProbability P _).mpr (by simpa only [sub_self] using hsub_t)
    simpa only [mul_one] using htr_big.mul_isLittleOP hdiff_h
  have hΔ : IsLittleOP P (fun n q ↦
      (p n : ℝ) / (n : ℝ) ^ 2 * ‖ψ₀ n q‖ ^ 2 - (trV_0 n q ^ 2 / (n : ℝ) ^ 2) * ‖hHat n q‖ ^ 2)
      (fun _ ↦ 1) := by
    have hsum := ((hterm1.add hterm2).add hterm3).add hterm4
    refine isLittleOP_of_eventually_eq' (eventually_ge_atTop 1 |>.mono fun n hn q ↦ ?_) hsum
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hn_ne]; ring
  have hdiff_res : TendstoInProbability P (fun n q ↦ ‖hHat n q‖ ^ 2 - Rhat_w n q) (fun _ ↦ 0) := by
    rw [tendstoInProbability_def]
    intro δ hδ
    have hΔ_prob := (isLittleOP_def P _ _).mp hΔ (δ * B_val) (mul_pos hδ hB0)
    have hcompl : Tendsto (fun n : ℕ ↦ (P n).real {q | trV_0 n q ^ 2 / (n : ℝ) ^ 2 < B_val})
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (P n).real {q | trV_0 n q ^ 2 / (n : ℝ) ^ 2 < B_val}) =
          fun n ↦ 1 - (P n).real {q | B_val ≤ trV_0 n q ^ 2 / (n : ℝ) ^ 2} := by
        funext n
        have hms : MeasurableSet {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
            B_val ≤ trV_0 n q ^ 2 / (n : ℝ) ^ 2} :=
          measurableSet_le measurable_const
            (((measurable_unregJacobianTrace hρ (hmeas n)
              (fun G ε' ↦ hopt n (G, ε'))).pow_const 2).div_const _)
        have hset : {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
            trV_0 n q ^ 2 / (n : ℝ) ^ 2 < B_val} =
            ({q | B_val ≤ trV_0 n q ^ 2 / (n : ℝ) ^ 2})ᶜ := by
          ext q; simp
        rw [hset, measureReal_compl hms, probReal_univ]
      rw [heq]
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlb
    have hsum_tend : Tendsto (fun n : ℕ ↦
        (P n).real {q | trV_0 n q ^ 2 / (n : ℝ) ^ 2 < B_val} +
          (P n).real {q | δ * B_val * |(1 : ℝ)| <
            |(p n : ℝ) / (n : ℝ) ^ 2 * ‖ψ₀ n q‖ ^ 2 -
              (trV_0 n q ^ 2 / (n : ℝ) ^ 2) * ‖hHat n q‖ ^ 2|}) atTop (𝓝 0) := by
      simpa only [add_zero] using hcompl.add hΔ_prob
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hsub : {q | δ < |(‖hHat n q‖ ^ 2 - Rhat_w n q) - 0|} ⊆
        {q | trV_0 n q ^ 2 / (n : ℝ) ^ 2 < B_val} ∪
          {q | δ * B_val * |(1 : ℝ)| <
            |(p n : ℝ) / (n : ℝ) ^ 2 * ‖ψ₀ n q‖ ^ 2 -
              (trV_0 n q ^ 2 / (n : ℝ) ^ 2) * ‖hHat n q‖ ^ 2|} := fun q hq ↦ by
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt, sub_zero, abs_one, mul_one] at hnot hq
      have hden_ge : B_val ≤ trV_0 n q ^ 2 / (n : ℝ) ^ 2 := hnot.1
      have hden_pos : 0 < trV_0 n q ^ 2 / (n : ℝ) ^ 2 := lt_of_lt_of_le hB0 hden_ge
      have htr_ne : trV_0 n q ≠ 0 := by
        intro hz
        rw [hz, zero_pow two_ne_zero, zero_div] at hden_pos
        exact lt_irrefl _ hden_pos
      have hdiff_id : ‖hHat n q‖ ^ 2 - Rhat_w n q =
          ((trV_0 n q ^ 2 / (n : ℝ) ^ 2) * ‖hHat n q‖ ^ 2 -
            (p n : ℝ) / (n : ℝ) ^ 2 * ‖ψ₀ n q‖ ^ 2) /
            (trV_0 n q ^ 2 / (n : ℝ) ^ 2) := by
        dsimp only [Rhat_w]; field_simp [hn_ne, htr_ne]
      have habs_le : |‖hHat n q‖ ^ 2 - Rhat_w n q| ≤
          |(p n : ℝ) / (n : ℝ) ^ 2 * ‖ψ₀ n q‖ ^ 2 -
            (trV_0 n q ^ 2 / (n : ℝ) ^ 2) * ‖hHat n q‖ ^ 2| / B_val := by
        rw [hdiff_id, abs_div, abs_sub_comm, abs_of_pos hden_pos]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hB0 hden_ge
      have hle_δ : |‖hHat n q‖ ^ 2 - Rhat_w n q| ≤ δ :=
        habs_le.trans ((div_le_iff₀ hB0).mpr hnot.2)
      exact not_le_of_gt hq hle_δ
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  refine ⟨hdiff_res, ht_h0, ?_⟩
  have ht_rhat := tendstoInProbability_sub' ht_h0 hdiff_res
  simpa only [sub_sub_cancel, sub_zero] using ht_rhat

/-- **Out-of-sample risk consistency (`\label{th:ofs}`, `main.tex:645-652, 1817-1835`), full
three-part convergence**: under `AsLoss ρ`, `AsNoise F_eps F F_tilde φ`, `(Sigma n).PosDef`, and
`p n / n → γ ∈ (0, 1)`, `R_n - R̂_n →^p 0`, `R_n →^p α²`, and `R̂_n →^p α²`. -/
theorem th_ofs_limits
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {βHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (βHat n))
    (hopt : ∀ n X y, IsMinOn (mEstimatorObj ρ X y) Set.univ (βHat n (X, y))) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
    let R := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      outOfSampleRisk (Sigma n) (βStar n) (βHat n (q.1, linearModelY q.1 (βStar n) q.2))
    let Rhat := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      estOutOfSampleRisk ρ (βHat n) q.1 (linearModelY q.1 (βStar n) q.2)
    TendstoInProbability P (fun n q ↦ R n q - Rhat n q) (fun _ ↦ 0) ∧
      TendstoInProbability P R (fun _ ↦ (systemAlpha ρ F_eps γ) ^ 2) ∧
      TendstoInProbability P Rhat (fun _ ↦ (systemAlpha ρ F_eps γ) ^ 2) := by
  intro P R Rhat
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  let hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)) :=
    fun n ↦ unwhitenMEstimator (βStar n) (Sigma n) (βHat n)
  have hmeas_w : ∀ n : ℕ, Measurable (hHat n) := fun n ↦
    measurable_unwhitenMEstimator (βStar n) (Sigma n) (hmeas n)
  have hopt_w : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q) := fun n q ↦
    isMinOn_unwhitenMEstimator (hSigma n) (βStar n) (hopt n) q.1 q.2
  have hc0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hc1_le : (1 / 4 : ℝ) ≤ 1 / 4 := le_rfl
  have hc1_lt : (1 / 4 : ℝ) < 1 := by norm_num
  have hh := lm_h_diff hγ0 hγ1 hp hρ hnoise hc0 hmeas_w
    (Eventually.of_forall fun n ↦ ae_of_all _ (hopt_w n))
  have hpsi := lm_psi_diff hγ0 hγ1 hp hρ hnoise hc0 hmeas_w
    (Eventually.of_forall fun n ↦ ae_of_all _ (hopt_w n))
  have hstr := lm_str_smoothed hγ0 hγ1 hp hρ hnoise hc0 hc1_le
  have hdiffV := lm_diff_V hγ0 hγ1 hp hρ hnoise hc0 hc1_lt hmeas_w hopt_w
  obtain ⟨B_val, hB0, hlb⟩ := lm_lb_trace_exists hγ0 hγ1 hp hρ hnoise hmeas_w hopt_w
  have hdiffV_sq : IsLittleOP
      (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (iidNoiseMeasure F_eps n))
      (fun n q ↦ (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-(1 / 4 : ℝ))) q.1 ε')))
          q.2) ^ 2 -
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2) ^ 2)
      (fun n ↦ (n : ℝ) ^ 2) := by
    have hV2 := hdiffV.2
    rw [isLittleOP_def] at hV2 ⊢
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hV2 δ hδ)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)
    simp only [mem_ofPred_eq] at hq ⊢
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : (n : ℝ) ^ (2 - (1 / 4 : ℝ) / 2) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hnn1 : 0 ≤ (n : ℝ) ^ (2 - (1 / 4 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hnn2 : 0 ≤ (n : ℝ) ^ (2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hsq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by norm_cast
    rw [abs_of_nonneg (sq_nonneg _), ← hsq] at hq
    rw [abs_of_nonneg hnn1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hδ.le) hq
  obtain ⟨hw_diff, hw_R, hw_Rhat⟩ := whitened_ofs_limits_of_bounds hγ0 hγ1 hp hρ hmeas_w hopt_w
    hc0 hB0 hh.1 hh.2.1 hh.2.2.2.1 hpsi.2 hstr hdiffV_sq hlb
  let T : ∀ n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) :=
    fun n q ↦ (whitenDesign (Sigma n) q.1, q.2)
  have hmp : ∀ n, MeasurePreserving (T n) (P n)
      ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod (iidNoiseMeasure F_eps n)) := fun n ↦
    measurePreserving_whitenPair (hSigma n) F_eps
  have hm_R_w : ∀ n, Measurable (fun q ↦ ‖hHat n q‖ ^ 2) := fun n ↦
    measurable_unreg_norm_sq (hmeas_w n)
  have hm_Rhat_w : ∀ n, Measurable (fun q : Matrix (Fin n) (Fin (p n)) ℝ ×
      EuclideanSpace ℝ (Fin n) ↦
      (p n : ℝ) * ‖vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))‖ ^ 2 /
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2) ^ 2) := fun n ↦
    measurable_unreg_estRisk hρ (hmeas_w n) (fun G ε' ↦ hopt_w n (G, ε'))
  have hm_diff_w : ∀ n, Measurable (fun q ↦ ‖hHat n q‖ ^ 2 -
      (p n : ℝ) * ‖vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))‖ ^ 2 /
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2) ^ 2) := fun n ↦
    (hm_R_w n).sub (hm_Rhat_w n)
  have hR_eq : ∀ n q, R n q = ‖hHat n (T n q)‖ ^ 2 := fun n q ↦
    outOfSampleRisk_eq_norm_unwhiten (hSigma n) (βStar n) (βHat n) q.1 q.2
  have hRhat_eq : ∀ n q, Rhat n q =
      (p n : ℝ) * ‖vecMap (deriv ρ) ((T n q).2 - (T n q).1.toEuclideanLin (hHat n (T n q)))‖ ^ 2 /
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - (T n q).1.toEuclideanLin (hHat n ((T n q).1, ε')))) (T n q).2) ^ 2 := fun n q ↦
    estOutOfSampleRisk_eq_unwhiten ρ (hSigma n) (βStar n) (βHat n) q.1 q.2
  refine ⟨?_, ?_, ?_⟩
  · have ht := (tendstoInProbability_comp_measurePreserving hmp hm_diff_w).mp hw_diff
    simpa only [← hR_eq, ← hRhat_eq] using ht
  · have ht := (tendstoInProbability_comp_measurePreserving hmp hm_R_w).mp hw_R
    simpa only [← hR_eq] using ht
  · have ht := (tendstoInProbability_comp_measurePreserving hmp hm_Rhat_w).mp hw_Rhat
    simpa only [← hRhat_eq] using ht

/-- **Theorem 1 (`\label{th:ofs}`, `main.tex:645-652`)**: under `AsLoss ρ`,
`AsNoise F_eps F F_tilde φ`, `(Sigma n).PosDef`, and `p n / n → γ ∈ (0, 1)`, the observable risk
estimator `estOutOfSampleRisk` satisfies `‖Σ^{1/2}(β̂ - β*)‖² - R̂ →^p 0`. -/
theorem th_ofs
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {βHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (βHat n))
    (hopt : ∀ n X y, IsMinOn (mEstimatorObj ρ X y) Set.univ (βHat n (X, y))) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
    let R := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      outOfSampleRisk (Sigma n) (βStar n) (βHat n (q.1, linearModelY q.1 (βStar n) q.2))
    let Rhat := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      estOutOfSampleRisk ρ (βHat n) q.1 (linearModelY q.1 (βStar n) q.2)
    TendstoInProbability P (fun n q ↦ R n q - Rhat n q) (fun _ ↦ 0) :=
  (th_ofs_limits hγ0 hγ1 hp hSigma βStar hρ hnoise hmeas hopt).1

/-- **Proposition 1 (`\label{prop:relaxed}`, `main.tex:663-676, 1836-1860`), full three-part
convergence**: consistency of `estOutOfSampleRisk` under vanishing smooth noise amplitude
`ε_i = δ_i + σ_n z_i` with `σ_n → 0` and `n^{-1/8} ≤ σ_n` eventually. -/
theorem prop_relaxed_limits
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps : ℕ → Measure ℝ} {F F_tilde : Measure ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure F_tilde]
    (hF : F = logDensityMeasure φ)
    (hφ : ContDiff ℝ 2 φ)
    (hB : BddAbove (Set.range fun x : ℝ ↦ |deriv (deriv φ) x|))
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    (hσ_lb : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-1 / 8 : ℝ) ≤ σ n)
    (hF_eps : ∀ n : ℕ, F_eps n = (F_tilde.prod F).map (fun q : ℝ × ℝ ↦ q.1 + σ n * q.2))
    {βHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (βHat n))
    (hopt : ∀ n X y, IsMinOn (mEstimatorObj ρ X y) Set.univ (βHat n (X, y))) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) (F_eps n) n
    let R := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      outOfSampleRisk (Sigma n) (βStar n) (βHat n (q.1, linearModelY q.1 (βStar n) q.2))
    let Rhat := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      estOutOfSampleRisk ρ (βHat n) q.1 (linearModelY q.1 (βStar n) q.2)
    let α := @ite ℝ (F_tilde = Measure.dirac 0) (Classical.propDecidable _)
      0 (systemAlpha ρ F_tilde γ)
    TendstoInProbability P (fun n q ↦ R n q - Rhat n q) (fun _ ↦ 0) ∧
      TendstoInProbability P R (fun _ ↦ α ^ 2) ∧
      TendstoInProbability P Rhat (fun _ ↦ α ^ 2) := by
  intro P R Rhat α
  have : IsProbabilityMeasure (logDensityMeasure φ) := hF ▸ ‹IsProbabilityMeasure F›
  have hProb_Feps : ∀ n : ℕ, IsProbabilityMeasure (F_eps n) := fun n ↦ by
    rw [hF_eps n]
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_fst.add (continuous_const.mul continuous_snd)).measurable.aemeasurable).mpr
      inferInstance
  have hnoise_eq : ∀ n : ℕ,
      iidNoiseMeasure (F_eps n) n = cgmtNoiseMeasure F_tilde (logDensityMeasure φ) (σ n) n :=
    fun n ↦ by rw [iidNoiseMeasure_def, cgmtNoiseMeasure_def, hF_eps n, hF]
  obtain ⟨B, hB_bd⟩ : ∃ B : ℝ, ∀ x : ℝ, |deriv (deriv φ) x| ≤ B :=
    ⟨⨆ x : ℝ, |deriv (deriv φ) x|, fun x ↦ le_ciSup hB x⟩
  let hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)) :=
    fun n ↦ unwhitenMEstimator (βStar n) (Sigma n) (βHat n)
  have hmeas_w : ∀ n : ℕ, Measurable (hHat n) := fun n ↦
    measurable_unwhitenMEstimator (βStar n) (Sigma n) (hmeas n)
  have hopt_w : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q) := fun n q ↦
    isMinOn_unwhitenMEstimator (hSigma n) (βStar n) (hopt n) q.1 q.2
  have hc0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hc1_le : (1 / 4 : ℝ) ≤ 1 / 4 := le_rfl
  have hc1_lt : (1 / 4 : ℝ) < 1 := by norm_num
  have hσ_ne : ∀ᶠ n : ℕ in atTop, σ n ≠ 0 := by
    filter_upwards [hσ_lb, eventually_ge_atTop 1] with n hn_lb hn1
    have hpos : 0 < (n : ℝ) ^ (-1 / 8 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
    exact (hpos.trans_le hn_lb).ne'
  have hh := lm_h_diff_cgmt hγ0 hγ1 hp hρ F_tilde (logDensityMeasure φ) hc0 hσ hmeas_w
    (Eventually.of_forall fun n ↦ ae_of_all _ (hopt_w n))
  have hpsi := lm_psi_diff_cgmt hγ0 hγ1 hp hρ F_tilde (logDensityMeasure φ) hc0 hσ hmeas_w
    (Eventually.of_forall fun n ↦ ae_of_all _ (hopt_w n))
  have hstr := lm_str_smoothed_cgmt hγ0 hγ1 hp hρ F_tilde (logDensityMeasure φ)
    (logDensityMeasure_absolutelyContinuous φ) hc0 hc1_le hσ_ne hσ
  have hσ_lb' : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 4 : ℝ) / 2) ≤ σ n := by
    convert hσ_lb using 2; norm_num
  have hvan := lemma_vanishing hγ0 hγ1 hp hρ hφ hB_bd F_tilde hc0 hc1_lt hσ hσ_lb'
    hmeas_w hopt_w
  obtain ⟨η, hη0, hcurv⟩ := hρ.curvatureLowerBound
  let B_val := @ite ℝ (F_tilde = Measure.dirac 0) (Classical.propDecidable _)
    (lbTraceConst γ * η ^ 2)
    (lbTraceConst γ * min (η ^ 2) ((psiSupNorm ρ) ^ 2 * η / (systemAlpha ρ F_tilde γ) ^ 2))
  obtain ⟨hB0, hlb⟩ := lm_lb_trace_cgmt hγ0 hγ1 hp hρ hη0 hcurv hφ hB_bd F_tilde
    hσ hσ_lb hmeas_w hopt_w
  have hdiffV_sq : IsLittleOP
      (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (cgmtNoiseMeasure F_tilde (logDensityMeasure φ) (σ n) n))
      (fun n q ↦ (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-(1 / 4 : ℝ))) q.1 ε')))
          q.2) ^ 2 -
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2) ^ 2)
      (fun n ↦ (n : ℝ) ^ 2) := by
    have hV2 := hvan.2.2
    rw [isLittleOP_def] at hV2 ⊢
    intro δ hδ
    refine (hV2 δ hδ).congr' (Eventually.of_forall fun n ↦ ?_)
    congr 1; ext q
    exact iff_of_eq (congrArg (δ * |(n : ℝ) ^ 2| < ·) (abs_sub_comm _ _))
  obtain ⟨hw_diff, hw_R, hw_Rhat⟩ := whitened_ofs_limits_of_bounds hγ0 hγ1 hp hρ hmeas_w hopt_w
    hc0 hB0 hh.1 hh.2.1 hh.2.2.2.1 hpsi.2 hstr hdiffV_sq hlb
  let T : ∀ n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) :=
    fun n q ↦ (whitenDesign (Sigma n) q.1, q.2)
  have hmp : ∀ n, MeasurePreserving (T n) (P n)
      ((TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        (cgmtNoiseMeasure F_tilde (logDensityMeasure φ) (σ n) n)) := fun n ↦ by
    rw [← hnoise_eq n]
    exact measurePreserving_whitenPair (hSigma n) (F_eps n)
  have hm_R_w : ∀ n, Measurable (fun q ↦ ‖hHat n q‖ ^ 2) := fun n ↦
    measurable_unreg_norm_sq (hmeas_w n)
  have hm_Rhat_w : ∀ n, Measurable (fun q : Matrix (Fin n) (Fin (p n)) ℝ ×
      EuclideanSpace ℝ (Fin n) ↦
      (p n : ℝ) * ‖vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))‖ ^ 2 /
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2) ^ 2) := fun n ↦
    measurable_unreg_estRisk hρ (hmeas_w n) (fun G ε' ↦ hopt_w n (G, ε'))
  have hm_diff_w : ∀ n, Measurable (fun q ↦ ‖hHat n q‖ ^ 2 -
      (p n : ℝ) * ‖vecMap (deriv ρ) (q.2 - q.1.toEuclideanLin (hHat n q))‖ ^ 2 /
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2) ^ 2) := fun n ↦
    (hm_R_w n).sub (hm_Rhat_w n)
  have hR_eq : ∀ n q, R n q = ‖hHat n (T n q)‖ ^ 2 := fun n q ↦
    outOfSampleRisk_eq_norm_unwhiten (hSigma n) (βStar n) (βHat n) q.1 q.2
  have hRhat_eq : ∀ n q, Rhat n q =
      (p n : ℝ) * ‖vecMap (deriv ρ) ((T n q).2 - (T n q).1.toEuclideanLin (hHat n (T n q)))‖ ^ 2 /
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - (T n q).1.toEuclideanLin (hHat n ((T n q).1, ε')))) (T n q).2) ^ 2 := fun n q ↦
    estOutOfSampleRisk_eq_unwhiten ρ (hSigma n) (βStar n) (βHat n) q.1 q.2
  refine ⟨?_, ?_, ?_⟩
  · have ht := (tendstoInProbability_comp_measurePreserving hmp hm_diff_w).mp hw_diff
    simpa only [← hR_eq, ← hRhat_eq] using ht
  · have ht := (tendstoInProbability_comp_measurePreserving hmp hm_R_w).mp hw_R
    simpa only [← hR_eq] using ht
  · have ht := (tendstoInProbability_comp_measurePreserving hmp hm_Rhat_w).mp hw_Rhat
    simpa only [← hRhat_eq] using ht

/-- **Proposition 1 (`\label{prop:relaxed}`, `main.tex:663-676`)**: `R_n - R̂_n →^p 0` under the
vanishing smooth-noise relaxation `ε_i = δ_i + σ_n z_i` with `σ_n → 0` and `n^{-1/8} ≤ σ_n`
eventually. -/
theorem prop_relaxed
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps : ℕ → Measure ℝ} {F F_tilde : Measure ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure F_tilde]
    (hF : F = logDensityMeasure φ)
    (hφ : ContDiff ℝ 2 φ)
    (hB : BddAbove (Set.range fun x : ℝ ↦ |deriv (deriv φ) x|))
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    (hσ_lb : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-1 / 8 : ℝ) ≤ σ n)
    (hF_eps : ∀ n : ℕ, F_eps n = (F_tilde.prod F).map (fun q : ℝ × ℝ ↦ q.1 + σ n * q.2))
    {βHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (βHat n))
    (hopt : ∀ n X y, IsMinOn (mEstimatorObj ρ X y) Set.univ (βHat n (X, y))) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) (F_eps n) n
    let R := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      outOfSampleRisk (Sigma n) (βStar n) (βHat n (q.1, linearModelY q.1 (βStar n) q.2))
    let Rhat := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      estOutOfSampleRisk ρ (βHat n) q.1 (linearModelY q.1 (βStar n) q.2)
    TendstoInProbability P (fun n q ↦ R n q - Rhat n q) (fun _ ↦ 0) :=
  (prop_relaxed_limits hγ0 hγ1 hp hSigma βStar hρ hF hφ hB hσ hσ_lb hF_eps hmeas hopt).1

end WhitenedAndMain

/-! ### 3. Finite-Candidate Model Selection (`cor:tuning`) -/

section CorollaryTuning

/-- **Corollary 1 (`\label{cor:tuning}`, `main.tex:682-692, 1862-1884`)**, `AsNoise` branch:
among `K ≥ 1` candidate losses `ρ₁, …, ρ_K` satisfying `AsLoss`, choosing `k̂` to minimize
`estOutOfSampleRisk` achieves the optimal out-of-sample risk up to `o_P(1)`. -/
theorem cor_tuning
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {K : ℕ} (hK : 0 < K) (ρ : Fin K → ℝ → ℝ) (hρ : ∀ k : Fin K, AsLoss (ρ k))
    (βHat : Fin K → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)))
    (hmeas : ∀ k n, Measurable (βHat k n))
    (hopt : ∀ k n X y, IsMinOn (mEstimatorObj (ρ k) X y) Set.univ (βHat k n (X, y)))
    (kHat : ∀ n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → Fin K)
    (hopt_k : ∀ n X y k,
      estOutOfSampleRisk (ρ (kHat n (X, y))) (βHat (kHat n (X, y)) n) X y ≤
        estOutOfSampleRisk (ρ k) (βHat k n) X y) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
    let R := fun n (k : Fin K)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      outOfSampleRisk (Sigma n) (βStar n) (βHat k n (q.1, linearModelY q.1 (βStar n) q.2))
    let kObs := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      kHat n (q.1, linearModelY q.1 (βStar n) q.2)
    TendstoInProbability P
      (fun n q ↦ R n (kObs n q) q -
        Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ R n k q))
      (fun _ ↦ 0) := by
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  refine tendstoInProbability_argmin_sub_inf'
    (Ω := fun n ↦ Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n))
    (R := fun n k q ↦ outOfSampleRisk (Sigma n) (βStar n)
      (βHat k n (q.1, linearModelY q.1 (βStar n) q.2)))
    (Rhat := fun n k q ↦ estOutOfSampleRisk (ρ k) (βHat k n) q.1
      (linearModelY q.1 (βStar n) q.2))
    (kHat := fun n q ↦ kHat n (q.1, linearModelY q.1 (βStar n) q.2))
    (fun n q k ↦ hopt_k n q.1 (linearModelY q.1 (βStar n) q.2) k)
    fun k ↦ th_ofs hγ0 hγ1 hp hSigma βStar (hρ k) hnoise (hmeas k) (hopt k)

/-- **Corollary 1 (`\label{cor:tuning}`, `main.tex:682-692`)**, relaxed vanishing-smooth-noise
branch (`prop:relaxed`): among `K ≥ 1` candidate losses satisfying `AsLoss`, choosing `k̂` to
minimize `estOutOfSampleRisk` achieves the optimal out-of-sample risk up to `o_P(1)`. -/
theorem cor_tuning_relaxed
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {F_eps : ℕ → Measure ℝ} {F F_tilde : Measure ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure F_tilde]
    (hF : F = logDensityMeasure φ)
    (hφ : ContDiff ℝ 2 φ)
    (hB : BddAbove (Set.range fun x : ℝ ↦ |deriv (deriv φ) x|))
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    (hσ_lb : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-1 / 8 : ℝ) ≤ σ n)
    (hF_eps : ∀ n : ℕ, F_eps n = (F_tilde.prod F).map (fun q : ℝ × ℝ ↦ q.1 + σ n * q.2))
    {K : ℕ} (hK : 0 < K) (ρ : Fin K → ℝ → ℝ) (hρ : ∀ k : Fin K, AsLoss (ρ k))
    (βHat : Fin K → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)))
    (hmeas : ∀ k n, Measurable (βHat k n))
    (hopt : ∀ k n X y, IsMinOn (mEstimatorObj (ρ k) X y) Set.univ (βHat k n (X, y)))
    (kHat : ∀ n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → Fin K)
    (hopt_k : ∀ n X y k,
      estOutOfSampleRisk (ρ (kHat n (X, y))) (βHat (kHat n (X, y)) n) X y ≤
        estOutOfSampleRisk (ρ k) (βHat k n) X y) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) (F_eps n) n
    let R := fun n (k : Fin K)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      outOfSampleRisk (Sigma n) (βStar n) (βHat k n (q.1, linearModelY q.1 (βStar n) q.2))
    let kObs := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      kHat n (q.1, linearModelY q.1 (βStar n) q.2)
    TendstoInProbability P
      (fun n q ↦ R n (kObs n q) q -
        Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ R n k q))
      (fun _ ↦ 0) := by
  have hProb_Feps : ∀ n : ℕ, IsProbabilityMeasure (F_eps n) := fun n ↦ by
    rw [hF_eps n]
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_fst.add (continuous_const.mul continuous_snd)).measurable.aemeasurable).mpr
      inferInstance
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  refine tendstoInProbability_argmin_sub_inf'
    (Ω := fun n ↦ Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n))
    (R := fun n k q ↦ outOfSampleRisk (Sigma n) (βStar n)
      (βHat k n (q.1, linearModelY q.1 (βStar n) q.2)))
    (Rhat := fun n k q ↦ estOutOfSampleRisk (ρ k) (βHat k n) q.1
      (linearModelY q.1 (βStar n) q.2))
    (kHat := fun n q ↦ kHat n (q.1, linearModelY q.1 (βStar n) q.2))
    (fun n q k ↦ hopt_k n q.1 (linearModelY q.1 (βStar n) q.2) k)
    fun k ↦ prop_relaxed hγ0 hγ1 hp hSigma βStar (hρ k) hF hφ hB hσ hσ_lb hF_eps
      (hmeas k) (hopt k)

end CorollaryTuning

end Papers.arxiv_2312_13257

end
