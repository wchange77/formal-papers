module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Bernt Øksendal, Frank Proske,
   Olena Tymoshenko, "A Kalman filter for linear systems driven by time-space Brownian sheet",
   arXiv:2407.06386, https://arxiv.org/abs/2407.06386. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06386.ObservationSpan
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Filter Continuity and Innovation Processes

This module establishes the continuity and boundary behavior of `bestFilterL2` together with the
sound properties of the innovation processes from Section 4 of `arXiv:2407.06386`
(`main.tex:369-404`):

1. **Monotone projection limits and continuity of `bestFilterL2` (`section FilterContinuity`)**:
   right-continuity `obsSpanSubmodule_iInf_eq` of the observation span, monotone `starProjection`
   convergence, `continuous_bestFilterL2`, boundary values `bestFilterL2_zero_left` /
   `bestFilterL2_zero_right`, and the orthogonality characterization
   `eq_bestFilterL2_of_mem_of_inner_const_and_obs_eq_zero`.
2. **Innovation and normalized innovation processes (`section InnovationProcesses`)**:
   `innovationL2` (`\eqref{4.21}`), `innovationCenteredL2`, and `normalizedInnovationL2`
   (`\eqref{M}`), with continuity, membership in `obsSpanSubmodule`, Gaussianity (Lemma 4.2(i)),
   and exact expectation identities (Lemma 4.2(ii)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace MeasureTheory

namespace Papers.arxiv_2407_06386

/-! ### 1. Monotone projection limits and continuity of `bestFilterL2` -/

section FilterContinuity

private lemma norm_starProjection_sub_le_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A B C : Submodule ℝ H}
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] [C.HasOrthogonalProjection]
    (hAB : A ≤ B) (hBC : B ≤ C) (v : H) :
    ‖B.starProjection v - A.starProjection v‖ ≤ ‖C.starProjection v - A.starProjection v‖ ∧
      ‖C.starProjection v - B.starProjection v‖ ≤ ‖C.starProjection v - A.starProjection v‖ := by
  have hmem : B.starProjection v - A.starProjection v ∈ B :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem B v)
      (hAB (Submodule.starProjection_apply_mem A v))
  have h1 : ⟪v - B.starProjection v, B.starProjection v - A.starProjection v⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero v _ hmem
  have h2 : ⟪v - C.starProjection v, B.starProjection v - A.starProjection v⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero v _ (hBC hmem)
  have horth : ⟪C.starProjection v - B.starProjection v,
      B.starProjection v - A.starProjection v⟫_ℝ = 0 := by
    have heq : C.starProjection v - B.starProjection v =
        (v - B.starProjection v) - (v - C.starProjection v) := by abel
    rw [heq, inner_sub_left, h1, h2, sub_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (C.starProjection v - B.starProjection v) (B.starProjection v - A.starProjection v) horth
  have hsum :
      (C.starProjection v - B.starProjection v) + (B.starProjection v - A.starProjection v) =
        C.starProjection v - A.starProjection v := by abel
  rw [hsum] at hpyth
  refine ⟨le_of_sq_le_sq ?_ (norm_nonneg _), le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  · linarith [sq_nonneg ‖C.starProjection v - B.starProjection v‖]
  · linarith [sq_nonneg ‖B.starProjection v - A.starProjection v‖]

private lemma tendsto_starProjection_iInf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : ℕ → Submodule ℝ H}
    (hclosed : ∀ n, IsClosed (M n : Set H)) (hanti : Antitone M)
    {L : Submodule ℝ H} (hL : L = ⨅ n, M n)
    [∀ n, (M n).HasOrthogonalProjection] [L.HasOrthogonalProjection] (v : H) :
    Tendsto (fun n ↦ (M n).starProjection v) atTop (𝓝 (L.starProjection v)) := by
  let p : ℕ → H := fun n ↦ (M n).starProjection v
  let f : ℕ → ℝ := fun n ↦ ‖v - p n‖ ^ 2
  have hpyth_nm {n m : ℕ} (hnm : n ≤ m) :
      f m = f n + ‖p n - p m‖ ^ 2 := by
    have hsub : p n - p m ∈ M n := Submodule.sub_mem _
      (Submodule.starProjection_apply_mem (M n) v)
      (hanti hnm (Submodule.starProjection_apply_mem (M m) v))
    have horth : ⟪v - p n, p n - p m⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero v _ hsub
    have heq : v - p m = (v - p n) + (p n - p m) := by abel
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simp only [← sq] at hpyth
    rw [show f m = ‖v - p m‖ ^ 2 from rfl, heq, hpyth]
  have hf_mono : Monotone f := fun n m hnm ↦ by
    rw [hpyth_nm hnm]; linarith [sq_nonneg ‖p n - p m‖]
  have hf_bdd : BddAbove (Set.range f) := ⟨‖v‖ ^ 2, by
    rintro _ ⟨n, rfl⟩
    have h0 : ⟪v - p n, p n⟫_ℝ = 0 := Submodule.starProjection_inner_eq_zero v (p n)
      (Submodule.starProjection_apply_mem (M n) v)
    have heq : v = (v - p n) + p n := by abel
    have hpyth : ‖v‖ ^ 2 = f n + ‖p n‖ ^ 2 := by
      conv_lhs => rw [heq]
      have hpyth' := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v - p n) (p n) h0
      simp only [← sq] at hpyth'
      exact hpyth'
    linarith [sq_nonneg ‖p n‖]⟩
  have hf_cauchy : CauchySeq f := (tendsto_atTop_ciSup hf_mono hf_bdd).cauchySeq
  have hp_cauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · have hdiff : ‖p m - p n‖ ^ 2 = |f n - f m| := by
        rw [hpyth_nm hmn, add_sub_cancel_left, abs_of_nonneg (sq_nonneg _)]
      have hlt : ‖p m - p n‖ ^ 2 < ε ^ 2 := by
        rw [hdiff, ← Real.dist_eq, dist_comm]
        exact hN m hm n hn
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
    · have hdiff : ‖p n - p m‖ ^ 2 = |f m - f n| := by
        rw [hpyth_nm hnm, add_sub_cancel_left, abs_of_nonneg (sq_nonneg _)]
      have hlt : ‖p m - p n‖ ^ 2 < ε ^ 2 := by
        rw [norm_sub_rev]; exact hdiff ▸ hN m hm n hn
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  have hw_mem : w ∈ L := by
    rw [hL, Submodule.mem_iInf]
    intro n
    refine (hclosed n).mem_of_tendsto hw ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hanti hm (Submodule.starProjection_apply_mem (M m) v)
  have hw_orth : ∀ u ∈ L, ⟪v - w, u⟫_ℝ = 0 := by
    intro u hu
    rw [hL] at hu
    have hu_n (n : ℕ) : u ∈ M n := (Submodule.mem_iInf _).mp hu n
    have hconst : (fun n ↦ ⟪v - p n, u⟫_ℝ) = fun _ ↦ 0 := funext fun n ↦
      Submodule.starProjection_inner_eq_zero v u (hu_n n)
    have htend : Tendsto (fun n ↦ ⟪v - p n, u⟫_ℝ) atTop (𝓝 ⟪v - w, u⟫_ℝ) :=
      (continuous_inner.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
        ).continuousAt.tendsto.comp hw
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hweq : w = L.starProjection v :=
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem hw_orth).symm
  rwa [← hweq]

private lemma tendsto_starProjection_topologicalClosure_iSup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : ℕ → Submodule ℝ H}
    (hmono : Monotone M)
    {L : Submodule ℝ H} (hL : L = (⨆ n, M n).topologicalClosure)
    [∀ n, (M n).HasOrthogonalProjection] [L.HasOrthogonalProjection] (v : H) :
    Tendsto (fun n ↦ (M n).starProjection v) atTop (𝓝 (L.starProjection v)) := by
  let p : ℕ → H := fun n ↦ (M n).starProjection v
  let f : ℕ → ℝ := fun n ↦ ‖v - p n‖ ^ 2
  have hpyth_nm {n m : ℕ} (hnm : n ≤ m) :
      f n = f m + ‖p m - p n‖ ^ 2 := by
    have hsub : p m - p n ∈ M m := Submodule.sub_mem _
      (Submodule.starProjection_apply_mem (M m) v)
      (hmono hnm (Submodule.starProjection_apply_mem (M n) v))
    have horth : ⟪v - p m, p m - p n⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero v _ hsub
    have heq : v - p n = (v - p m) + (p m - p n) := by abel
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simp only [← sq] at hpyth
    rw [show f n = ‖v - p n‖ ^ 2 from rfl, heq, hpyth]
  have hf_anti : Antitone f := fun n m hnm ↦ by
    rw [hpyth_nm hnm]; linarith [sq_nonneg ‖p m - p n‖]
  have hf_bdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  have hf_cauchy : CauchySeq f := (tendsto_atTop_ciInf hf_anti hf_bdd).cauchySeq
  have hp_cauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · have hdiff : ‖p m - p n‖ ^ 2 = |f m - f n| := by
        rw [norm_sub_rev, hpyth_nm hmn, add_sub_cancel_left, abs_of_nonneg (sq_nonneg _)]
      have hlt : ‖p m - p n‖ ^ 2 < ε ^ 2 := hdiff ▸ hN m hm n hn
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
    · have hdiff : ‖p n - p m‖ ^ 2 = |f n - f m| := by
        rw [norm_sub_rev, hpyth_nm hnm, add_sub_cancel_left, abs_of_nonneg (sq_nonneg _)]
      have hlt : ‖p m - p n‖ ^ 2 < ε ^ 2 := by
        rw [norm_sub_rev, hdiff, ← Real.dist_eq, dist_comm]
        exact hN m hm n hn
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  have hw_mem : w ∈ L := by
    rw [hL]
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hw (Eventually.of_forall ?_)
    intro n
    exact Submodule.le_topologicalClosure _
      (_root_.le_iSup M n (Submodule.starProjection_apply_mem (M n) v))
  have hw_orth_iSup : ∀ u ∈ ⨆ n, M n, ⟪v - w, u⟫_ℝ = 0 := by
    let K : Submodule ℝ H :=
      { carrier := { u | ⟪v - w, u⟫_ℝ = 0 }
        zero_mem' := inner_zero_right _
        add_mem' ha hb := by change ⟪_, _ + _⟫_ℝ = 0; rw [inner_add_right, ha, hb, add_zero]
        smul_mem' c a ha := by change ⟪_, c • a⟫_ℝ = 0; rw [inner_smul_right, ha, mul_zero] }
    have hsub : ⨆ n, M n ≤ K := by
      refine iSup_le fun n u hu ↦ ?_
      have hev : ∀ᶠ m in atTop, ⟪v - p m, u⟫_ℝ = 0 := by
        filter_upwards [eventually_ge_atTop n] with m hm
        exact Submodule.starProjection_inner_eq_zero v u (hmono hm hu)
      have htend : Tendsto (fun m ↦ ⟪v - p m, u⟫_ℝ) atTop (𝓝 ⟪v - w, u⟫_ℝ) :=
        (continuous_inner.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
          ).continuousAt.tendsto.comp hw
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr'
        (hev.mono fun _ h ↦ h.symm))
    exact fun u hu ↦ hsub hu
  have hw_orth : ∀ u ∈ L, ⟪v - w, u⟫_ℝ = 0 := by
    let K : Submodule ℝ H :=
      { carrier := { u | ⟪v - w, u⟫_ℝ = 0 }
        zero_mem' := inner_zero_right _
        add_mem' ha hb := by change ⟪_, _ + _⟫_ℝ = 0; rw [inner_add_right, ha, hb, add_zero]
        smul_mem' c a ha := by change ⟪_, c • a⟫_ℝ = 0; rw [inner_smul_right, ha, mul_zero] }
    have hK_closed : IsClosed (K : Set H) :=
      isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id)) continuous_const
    intro u hu
    rw [hL] at hu
    exact Submodule.topologicalClosure_minimal _ hw_orth_iSup hK_closed hu
  have hweq : w = L.starProjection v :=
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem hw_orth).symm
  rwa [← hweq]

private noncomputable def shiftUp (z : ℝ≥0 × ℝ≥0) (n : ℕ) : ℝ≥0 × ℝ≥0 :=
  (z.1 + ((n : ℝ≥0) + 1)⁻¹, z.2 + ((n : ℝ≥0) + 1)⁻¹)

private lemma le_shiftUp (z : ℝ≥0 × ℝ≥0) (n : ℕ) : z ≤ shiftUp z n :=
  ⟨le_self_add, le_self_add⟩

private lemma lt_shiftUp_coords (z : ℝ≥0 × ℝ≥0) (n : ℕ) :
    z.1 < (shiftUp z n).1 ∧ z.2 < (shiftUp z n).2 :=
  ⟨lt_add_of_pos_right z.1 (inv_pos.mpr (by positivity)),
    lt_add_of_pos_right z.2 (inv_pos.mpr (by positivity))⟩

private lemma antitone_shiftUp (z : ℝ≥0 × ℝ≥0) : Antitone (shiftUp z) := by
  intro m n hmn
  have hm : (0 : ℝ≥0) < (m : ℝ≥0) + 1 := by positivity
  have hle : (m : ℝ≥0) + 1 ≤ (n : ℝ≥0) + 1 := add_le_add_left (Nat.cast_le.mpr hmn) 1
  have hinv := (inv_anti₀ hm hle)
  exact ⟨add_le_add_right hinv _, add_le_add_right hinv _⟩

private lemma const_mem_obsSpanSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0)
    (c : ℝ) :
    (let _ := hN.isProbabilityMeasure; Lp.const 2 P c) ∈ obsSpanSubmodule hN coeff z := by
  have := hN.isProbabilityMeasure
  rw [obsSpanSubmodule_def]
  exact const_mem_closedAffineSpan _ c

private noncomputable def scaleRatio (k : ℕ) : ℝ≥0 :=
  ((k : ℝ≥0) + 1) / ((k : ℝ≥0) + 2)

private lemma scaleRatio_le_one (k : ℕ) : scaleRatio k ≤ 1 := by
  rw [scaleRatio, div_le_one (by positivity)]
  exact add_le_add_right (by norm_num) _

private lemma scaleRatio_lt_one (k : ℕ) : scaleRatio k < 1 := by
  rw [scaleRatio, div_lt_one (by positivity)]
  exact add_lt_add_right (by norm_num) _

private lemma monotone_scaleRatio : Monotone scaleRatio := by
  intro j k hjk
  rw [← NNReal.coe_le_coe]
  change ((j : ℝ) + 1) / ((j : ℝ) + 2) ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
  nlinarith

private lemma tendsto_scaleRatio : Tendsto scaleRatio atTop (𝓝 (1 : ℝ≥0)) := by
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0 : ℝ)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [sub_zero] at h1
  refine h1.congr fun k ↦ ?_
  change 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2)
  field_simp; ring

/-- Right-continuity of the observation subspace family `obsSpanSubmodule hN coeff`. -/
theorem obsSpanSubmodule_iInf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    (⨅ n : ℕ, obsSpanSubmodule hN coeff (z.1 + ((n : ℝ≥0) + 1)⁻¹,
        z.2 + ((n : ℝ≥0) + 1)⁻¹)) = obsSpanSubmodule hN coeff z := by
  have := hN.isProbabilityMeasure
  refine le_antisymm ?_ (le_iInf fun n ↦ obsSpanSubmodule_mono hN coeff (le_shiftUp z n))
  intro W hW
  have hW_n (n : ℕ) : W ∈ obsSpanSubmodule hN coeff (shiftUp z n) :=
    (Submodule.mem_iInf _).mp hW n
  have hrep (n : ℕ) : ∃ (c : ℝ) (φ : Lp ℝ 2 posQuadMeasure),
      φ ∈ sheetRectLpSubmodule (shiftUp z n) ∧
        W = c • Lp.const 2 P (1 : ℝ) + obsWienerLI hN coeff (shiftUp z n) φ := by
    obtain ⟨c, f, _, hW'⟩ := (mem_obsSpanSubmodule_iff hN coeff (shiftUp z n) W).mp (hW_n n)
    refine ⟨c, sheetRectFuncLp (shiftUp z n) f,
      sheetRectFuncLp_mem_sheetRectLpSubmodule (shiftUp z n) f, ?_⟩
    simpa only [obsWienerInt_def] using hW'
  obtain ⟨c₀, φ₀, hφ₀, hW₀⟩ := hrep 0
  have hφ₀_all : ∀ n : ℕ, φ₀ ∈ sheetRectLpSubmodule (shiftUp z n) := by
    intro n
    obtain ⟨cₙ, φₙ, hφₙ, hWₙ⟩ := hrep n
    have hZle : shiftUp z n ≤ shiftUp z 0 := antitone_shiftUp z (Nat.zero_le n)
    have hWₙ' : W = cₙ • Lp.const 2 P (1 : ℝ) + obsWienerLI hN coeff (shiftUp z 0) φₙ := by
      rwa [← obsWienerLI_eq_of_mem_sheetRectLpSubmodule hN coeff hZle hφₙ]
    have heq : cₙ • Lp.const 2 P (1 : ℝ) + obsWienerLI hN coeff (shiftUp z 0) φₙ =
        c₀ • Lp.const 2 P (1 : ℝ) + obsWienerLI hN coeff (shiftUp z 0) φ₀ := hWₙ'.symm.trans hW₀
    have heq' : cₙ • Lp.const 2 P (1 : ℝ) + obsWienerInt hN coeff (shiftUp z 0) (φₙ : ℝ × ℝ → ℝ) =
        c₀ • Lp.const 2 P (1 : ℝ) + obsWienerInt hN coeff (shiftUp z 0) (φ₀ : ℝ × ℝ → ℝ) := by
      rw [obsWienerInt_def, obsWienerInt_def,
        sheetRectFuncLp_coe_eq_self (sheetRectLpSubmodule_mono hZle hφₙ),
        sheetRectFuncLp_coe_eq_self hφ₀]
      exact heq
    have huniq := (obsWienerInt_const_add_eq_iff hN coeff (shiftUp z 0)).mp heq'
    rw [sheetRectFuncLp_coe_eq_self (sheetRectLpSubmodule_mono hZle hφₙ),
      sheetRectFuncLp_coe_eq_self hφ₀] at huniq
    exact huniq.2 ▸ hφₙ
  have hφ₀_z : φ₀ ∈ sheetRectLpSubmodule z := by
    rw [mem_sheetRectLpSubmodule]
    have hφ₀_ae : ∀ n : ℕ, ∀ᵐ p ∂posQuadMeasure,
        p ∉ sheetRect (shiftUp z n) → (φ₀ : ℝ × ℝ → ℝ) p = 0 :=
      fun n ↦ mem_sheetRectLpSubmodule.mp (hφ₀_all n)
    filter_upwards [ae_all_iff.mpr hφ₀_ae] with p hp hpz
    have hex : ∃ n : ℕ, p ∉ sheetRect (shiftUp z n) := by
      by_contra hall
      push Not at hall
      have hp1 : 0 < p.1 := ((mem_sheetRect _ _).mp (hall 0)).1.1
      have hp2 : 0 < p.2 := ((mem_sheetRect _ _).mp (hall 0)).2.1
      have hle1 : p.1 ≤ z.1 := by
        by_contra hlt
        push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hmem1 := ((mem_sheetRect _ _).mp (hall n)).1.2
        have hcast : ((shiftUp z n).1 : ℝ) = (z.1 : ℝ) + 1 / ((n : ℝ) + 1) := by
          simp [shiftUp]
        linarith
      have hle2 : p.2 ≤ z.2 := by
        by_contra hlt
        push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hmem2 := ((mem_sheetRect _ _).mp (hall n)).2.2
        have hcast : ((shiftUp z n).2 : ℝ) = (z.2 : ℝ) + 1 / ((n : ℝ) + 1) := by
          simp [shiftUp]
        linarith
      exact hpz ((mem_sheetRect _ _).mpr ⟨⟨hp1, hle1⟩, ⟨hp2, hle2⟩⟩)
    obtain ⟨n, hn⟩ := hex
    exact hp n hn
  have hW_z : W = c₀ • Lp.const 2 P (1 : ℝ) + obsWienerLI hN coeff z φ₀ := by
    rw [obsWienerLI_eq_of_mem_sheetRectLpSubmodule hN coeff (le_shiftUp z 0) hφ₀_z]
    exact hW₀
  rw [hW_z]
  exact Submodule.add_mem _ (Submodule.smul_mem _ c₀ (const_mem_obsSpanSubmodule hN coeff z 1))
    (obsWienerLI_mem_obsSpanSubmodule hN coeff z hφ₀_z)

private lemma obsSpanSubmodule_le_of_coord_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    {z : ℝ≥0 × ℝ≥0} (hz : z.1 = 0 ∨ z.2 = 0) (w : ℝ≥0 × ℝ≥0) :
    obsSpanSubmodule hN coeff z ≤ obsSpanSubmodule hN coeff w := by
  have := hN.isProbabilityMeasure
  rw [obsSpanSubmodule_def, closedAffineSpan_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_obsSpanSubmodule hN coeff w)
  rintro f (hf | ⟨⟨u, hu⟩, hfu⟩)
  · have h1 : f = Lp.const 2 P (1 : ℝ) := Lp.ext (hf.trans (Lp.coeFn_const 2 P (1 : ℝ)).symm)
    rw [h1]
    exact const_mem_obsSpanSubmodule hN coeff w 1
  · have hu0 : u.1 = 0 ∨ u.2 = 0 := by
      rcases hz with h1 | h2
      · exact Or.inl (le_antisymm (hu.1.trans_eq h1) bot_le)
      · exact Or.inr (le_antisymm (hu.2.trans_eq h2) bot_le)
    have hobs : obsL2 hN coeff u = Lp.const 2 P coeff.U₀ := by
      rcases hu0 with h1 | h2
      · rw [show u = (0, u.2) from Prod.ext h1 rfl, obsL2_zero_left]
      · rw [show u = (u.1, 0) from Prod.ext rfl h2, obsL2_zero_right]
    have hf_eq : f = Lp.const 2 P coeff.U₀ := by
      rw [← hobs]
      exact Lp.ext (hfu.trans (Eventually.of_forall fun ω ↦ obsProc_apply hN coeff u ω))
    rw [hf_eq]
    exact const_mem_obsSpanSubmodule hN coeff w coeff.U₀

private noncomputable def scaleDown (z : ℝ≥0 × ℝ≥0) (k : ℕ) : ℝ≥0 × ℝ≥0 :=
  (scaleRatio k * z.1, scaleRatio k * z.2)

private lemma scaleDown_le (z : ℝ≥0 × ℝ≥0) (k : ℕ) : scaleDown z k ≤ z :=
  ⟨mul_le_of_le_one_left z.1.2 (scaleRatio_le_one k),
    mul_le_of_le_one_left z.2.2 (scaleRatio_le_one k)⟩

private lemma scaleDown_lt_coords {z : ℝ≥0 × ℝ≥0} (hz1 : 0 < z.1) (hz2 : 0 < z.2) (k : ℕ) :
    (scaleDown z k).1 < z.1 ∧ (scaleDown z k).2 < z.2 :=
  ⟨mul_lt_of_lt_one_left hz1 (scaleRatio_lt_one k),
    mul_lt_of_lt_one_left hz2 (scaleRatio_lt_one k)⟩

private lemma monotone_scaleDown (z : ℝ≥0 × ℝ≥0) : Monotone (scaleDown z) := fun _ _ hjk ↦
  ⟨mul_le_mul_of_nonneg_right (monotone_scaleRatio hjk) z.1.2,
    mul_le_mul_of_nonneg_right (monotone_scaleRatio hjk) z.2.2⟩

private lemma tendsto_scaleDown (z : ℝ≥0 × ℝ≥0) : Tendsto (scaleDown z) atTop (𝓝 z) := by
  have h1 := tendsto_scaleRatio.mul (tendsto_const_nhds (x := z.1))
  have h2 := tendsto_scaleRatio.mul (tendsto_const_nhds (x := z.2))
  rw [one_mul] at h1 h2
  exact h1.prodMk_nhds h2

private lemma obsSpanSubmodule_iSup_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    (⨆ k : ℕ, obsSpanSubmodule hN coeff (scaleDown z k)).topologicalClosure =
      obsSpanSubmodule hN coeff z := by
  have := hN.isProbabilityMeasure
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _
      (iSup_le fun k ↦ obsSpanSubmodule_mono hN coeff (scaleDown_le z k))
      (isClosed_obsSpanSubmodule hN coeff z)
  · rw [obsSpanSubmodule_def, closedAffineSpan_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro f (hf | ⟨⟨u, hu⟩, hfu⟩)
    · have h1 : f = Lp.const 2 P (1 : ℝ) := Lp.ext (hf.trans (Lp.coeFn_const 2 P (1 : ℝ)).symm)
      rw [h1]
      exact Submodule.le_topologicalClosure _
        (_root_.le_iSup (fun k ↦ obsSpanSubmodule hN coeff (scaleDown z k)) 0
          (const_mem_obsSpanSubmodule hN coeff (scaleDown z 0) 1))
    · have hobs : f = obsL2 hN coeff u :=
        Lp.ext (hfu.trans (Eventually.of_forall fun ω ↦ obsProc_apply hN coeff u ω))
      rw [hobs]
      have htend : Tendsto (fun k ↦ obsL2 hN coeff (scaleDown u k)) atTop
          (𝓝 (obsL2 hN coeff u)) :=
        (continuous_obsL2 hN coeff).continuousAt.tendsto.comp (tendsto_scaleDown u)
      refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto htend
        (Eventually.of_forall fun k ↦ ?_)
      have hle : scaleDown u k ≤ scaleDown z k :=
        ⟨mul_le_mul_of_nonneg_left hu.1 (by positivity),
          mul_le_mul_of_nonneg_left hu.2 (by positivity)⟩
      refine Submodule.le_topologicalClosure _
        (_root_.le_iSup (fun k ↦ obsSpanSubmodule hN coeff (scaleDown z k)) k ?_)
      rw [obsSpanSubmodule_def, closedAffineSpan_def]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span (Or.inr ⟨⟨scaleDown u k, hle⟩,
          Eventually.of_forall fun ω ↦ (obsProc_apply hN coeff (scaleDown u k) ω).symm⟩))

/-- Continuity of `z ↦ bestFilterL2 hN coeff z` in `Lp ℝ 2 P`. -/
theorem continuous_bestFilterL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    Continuous (bestFilterL2 hN coeff) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let v : Lp ℝ 2 P := signalL2 hN coeff z₀
  have htend_up : Tendsto (fun n ↦ (obsSpanSubmodule hN coeff (shiftUp z₀ n)).starProjection v)
      atTop (𝓝 ((obsSpanSubmodule hN coeff z₀).starProjection v)) :=
    tendsto_starProjection_iInf
      (fun n ↦ isClosed_obsSpanSubmodule hN coeff (shiftUp z₀ n))
      (fun m n hmn ↦ obsSpanSubmodule_mono hN coeff (antitone_shiftUp z₀ hmn))
      (obsSpanSubmodule_iInf_eq hN coeff z₀).symm v
  obtain ⟨n, hn⟩ := (htend_up.eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))).exists
  rw [dist_eq_norm] at hn
  obtain ⟨δY, hδY0, hδY⟩ :=
    (Metric.continuousAt_iff.mp (continuous_signalL2 hN coeff).continuousAt) (ε / 4) (by positivity)
  have hproj_near : ∀ᶠ w in 𝓝 z₀,
      ‖(obsSpanSubmodule hN coeff w).starProjection v - bestFilterL2 hN coeff z₀‖ <
        3 * (ε / 4) := by
    simp_rw [bestFilterL2_def]
    by_cases hz0 : z₀.1 = 0 ∨ z₀.2 = 0
    · have hnhds : ∀ᶠ w in 𝓝 z₀, w ≤ shiftUp z₀ n := by
        have hopen : IsOpen (Iio (shiftUp z₀ n).1 ×ˢ Iio (shiftUp z₀ n).2) :=
          isOpen_Iio.prod isOpen_Iio
        refine Filter.Eventually.mono (hopen.mem_nhds (lt_shiftUp_coords z₀ n)) fun w hw ↦
          ⟨hw.1.le, hw.2.le⟩
      filter_upwards [hnhds] with w hw
      have hsand := norm_starProjection_sub_le_of_le
        (obsSpanSubmodule_le_of_coord_zero hN coeff hz0 w)
        (obsSpanSubmodule_mono hN coeff hw) v
      exact (hsand.1.trans_lt hn).trans (by linarith)
    · push Not at hz0
      have htend_dn :
          Tendsto (fun k ↦ (obsSpanSubmodule hN coeff (scaleDown z₀ k)).starProjection v)
          atTop (𝓝 ((obsSpanSubmodule hN coeff z₀).starProjection v)) :=
        tendsto_starProjection_topologicalClosure_iSup
          (fun j k hjk ↦ obsSpanSubmodule_mono hN coeff (monotone_scaleDown z₀ hjk))
          (obsSpanSubmodule_iSup_eq hN coeff z₀).symm v
      obtain ⟨k, hk⟩ := (htend_dn.eventually
        (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))).exists
      rw [dist_eq_norm] at hk
      have hlt_dn := scaleDown_lt_coords (pos_iff_ne_zero.mpr hz0.1)
        (pos_iff_ne_zero.mpr hz0.2) k
      have hlt_up := lt_shiftUp_coords z₀ n
      have hnhds : ∀ᶠ w in 𝓝 z₀, scaleDown z₀ k ≤ w ∧ w ≤ shiftUp z₀ n := by
        have hopen : IsOpen
            (Ioo (scaleDown z₀ k).1 (shiftUp z₀ n).1 ×ˢ Ioo (scaleDown z₀ k).2 (shiftUp z₀ n).2) :=
          isOpen_Ioo.prod isOpen_Ioo
        refine Filter.Eventually.mono
          (hopen.mem_nhds ⟨⟨hlt_dn.1, hlt_up.1⟩, ⟨hlt_dn.2, hlt_up.2⟩⟩) fun w hw ↦
          ⟨⟨hw.1.1.le, hw.2.1.le⟩, ⟨hw.1.2.le, hw.2.2.le⟩⟩
      filter_upwards [hnhds] with w ⟨hlo, hhi⟩
      have hsand := norm_starProjection_sub_le_of_le
        (obsSpanSubmodule_mono hN coeff hlo) (obsSpanSubmodule_mono hN coeff hhi) v
      have hAC : ‖(obsSpanSubmodule hN coeff (shiftUp z₀ n)).starProjection v -
          (obsSpanSubmodule hN coeff (scaleDown z₀ k)).starProjection v‖ < ε / 2 := by
        have heq : (obsSpanSubmodule hN coeff (shiftUp z₀ n)).starProjection v -
            (obsSpanSubmodule hN coeff (scaleDown z₀ k)).starProjection v =
            ((obsSpanSubmodule hN coeff (shiftUp z₀ n)).starProjection v -
              (obsSpanSubmodule hN coeff z₀).starProjection v) -
            ((obsSpanSubmodule hN coeff (scaleDown z₀ k)).starProjection v -
              (obsSpanSubmodule hN coeff z₀).starProjection v) := by abel
        rw [heq]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      calc ‖(obsSpanSubmodule hN coeff w).starProjection v -
              (obsSpanSubmodule hN coeff z₀).starProjection (signalL2 hN coeff z₀)‖
          = ‖((obsSpanSubmodule hN coeff w).starProjection v -
              (obsSpanSubmodule hN coeff (scaleDown z₀ k)).starProjection v) +
              ((obsSpanSubmodule hN coeff (scaleDown z₀ k)).starProjection v -
                (obsSpanSubmodule hN coeff z₀).starProjection v)‖ := by
            congr 1; dsimp only [v]; abel
        _ ≤ ‖(obsSpanSubmodule hN coeff w).starProjection v -
              (obsSpanSubmodule hN coeff (scaleDown z₀ k)).starProjection v‖ +
            ‖(obsSpanSubmodule hN coeff (scaleDown z₀ k)).starProjection v -
              (obsSpanSubmodule hN coeff z₀).starProjection v‖ := norm_add_le _ _
        _ ≤ ‖(obsSpanSubmodule hN coeff (shiftUp z₀ n)).starProjection v -
              (obsSpanSubmodule hN coeff (scaleDown z₀ k)).starProjection v‖ +
            ‖(obsSpanSubmodule hN coeff (scaleDown z₀ k)).starProjection v -
              (obsSpanSubmodule hN coeff z₀).starProjection v‖ := add_le_add hsand.1 le_rfl
        _ < ε / 2 + ε / 4 := add_lt_add hAC hk
        _ = 3 * (ε / 4) := by ring
  have hev_all : ∀ᶠ w in 𝓝 z₀, dist (bestFilterL2 hN coeff w) (bestFilterL2 hN coeff z₀) < ε := by
    filter_upwards [hproj_near, Metric.ball_mem_nhds z₀ hδY0] with w hw_proj hw_ball
    have hY_lt : ‖signalL2 hN coeff w - v‖ < ε / 4 := by
      simpa [dist_eq_norm, v] using hδY hw_ball
    have hcontr : ‖bestFilterL2 hN coeff w - (obsSpanSubmodule hN coeff w).starProjection v‖ ≤
        ‖signalL2 hN coeff w - v‖ := by
      rw [bestFilterL2_def, ← map_sub]
      exact ((obsSpanSubmodule hN coeff w).starProjection.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le _))
    rw [dist_eq_norm]
    calc ‖bestFilterL2 hN coeff w - bestFilterL2 hN coeff z₀‖
        = ‖(bestFilterL2 hN coeff w - (obsSpanSubmodule hN coeff w).starProjection v) +
            ((obsSpanSubmodule hN coeff w).starProjection v - bestFilterL2 hN coeff z₀)‖ := by
          congr 1; abel
      _ ≤ ‖bestFilterL2 hN coeff w - (obsSpanSubmodule hN coeff w).starProjection v‖ +
          ‖(obsSpanSubmodule hN coeff w).starProjection v - bestFilterL2 hN coeff z₀‖ :=
          norm_add_le _ _
      _ ≤ ‖signalL2 hN coeff w - v‖ +
          ‖(obsSpanSubmodule hN coeff w).starProjection v - bestFilterL2 hN coeff z₀‖ :=
          add_le_add hcontr le_rfl
      _ < ε / 4 + 3 * (ε / 4) := add_lt_add hY_lt hw_proj
      _ = ε := by ring
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp hev_all
  exact ⟨δ, hδ, fun {w} hw ↦ hsub hw⟩

/-- Uniqueness characterization of `bestFilterL2 hN coeff z` via membership in `obsSpanSubmodule`
and orthogonality of the residual `signalL2 - W` to `1` and `{obsL2 u : u ≤ z}`. -/
theorem eq_bestFilterL2_of_mem_of_inner_const_and_obs_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0)
    {W : Lp ℝ 2 P} (hW : W ∈ obsSpanSubmodule hN coeff z)
    (h1 : ⟪signalL2 hN coeff z - W,
      (let _ := hN.isProbabilityMeasure; Lp.const 2 P (1 : ℝ))⟫_ℝ = 0)
    (hobs : ∀ u ≤ z, ⟪signalL2 hN coeff z - W, obsL2 hN coeff u⟫_ℝ = 0) :
    W = bestFilterL2 hN coeff z := by
  have := hN.isProbabilityMeasure
  let K : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := { V | ⟪signalL2 hN coeff z - W, V⟫_ℝ = 0 }
      zero_mem' := inner_zero_right _
      add_mem' ha hb := by change ⟪_, _ + _⟫_ℝ = 0; rw [inner_add_right, ha, hb, add_zero]
      smul_mem' c a ha := by change ⟪_, c • a⟫_ℝ = 0; rw [inner_smul_right, ha, mul_zero] }
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 P)) :=
    isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hsub : obsSpanSubmodule hN coeff z ≤ K := by
    rw [obsSpanSubmodule_def, closedAffineSpan_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK_closed
    rintro V (hV | ⟨⟨u, hu⟩, hVu⟩)
    · have hV1 : V = Lp.const 2 P (1 : ℝ) := Lp.ext (hV.trans (Lp.coeFn_const 2 P (1 : ℝ)).symm)
      exact hV1 ▸ h1
    · have hVu' : V = obsL2 hN coeff u :=
        Lp.ext (hVu.trans (Eventually.of_forall fun ω ↦ obsProc_apply hN coeff u ω))
      exact hVu' ▸ hobs u hu
  rw [bestFilterL2_def]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hW fun V hV ↦ hsub hV).symm

private lemma bestFilterL2_of_coord_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    {z : ℝ≥0 × ℝ≥0} (hz : z.1 = 0 ∨ z.2 = 0) :
    bestFilterL2 hN coeff z =
      (let _ := hN.isProbabilityMeasure; Lp.const 2 P (∫ ω, Y₀ ω ∂P)) := by
  have := hN.isProbabilityMeasure
  have hsig : signalL2 hN coeff z = hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ := by
    rcases hz with h1 | h2
    · rw [show z = (0, z.2) from Prod.ext h1 rfl, signalL2_zero_left]
    · rw [show z = (z.1, 0) from Prod.ext rfl h2, signalL2_zero_right]
  have h1 : ⟪signalL2 hN coeff z - Lp.const 2 P (∫ ω, Y₀ ω ∂P), Lp.const 2 P (1 : ℝ)⟫_ℝ = 0 := by
    rw [hsig, inner_sub_left, L2.inner_def, L2.inner_def]
    have hae1 : (fun ω ↦ ⟪(hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀) ω,
        (Lp.const 2 P (1 : ℝ)) ω⟫_ℝ) =ᵐ[P] Y₀ := by
      filter_upwards [hN.hasGaussianLaw_Y₀.memLp_two.coeFn_toLp,
        Lp.coeFn_const 2 P (1 : ℝ)] with ω hy h1ω
      rw [hy, h1ω]; simp
    have hae2 : (fun ω ↦ ⟪(Lp.const 2 P (∫ ω', Y₀ ω' ∂P)) ω,
        (Lp.const 2 P (1 : ℝ)) ω⟫_ℝ) =ᵐ[P] fun _ ↦ ∫ ω', Y₀ ω' ∂P := by
      filter_upwards [Lp.coeFn_const 2 P (∫ ω', Y₀ ω' ∂P),
        Lp.coeFn_const 2 P (1 : ℝ)] with ω hm h1ω
      rw [hm, h1ω]; simp
    rw [integral_congr_ae hae1, integral_congr_ae hae2, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self]
  have hobs : ∀ u ≤ z,
      ⟪signalL2 hN coeff z - Lp.const 2 P (∫ ω, Y₀ ω ∂P), obsL2 hN coeff u⟫_ℝ = 0 := by
    intro u hu
    have hu0 : u.1 = 0 ∨ u.2 = 0 := by
      rcases hz with h | h
      · exact Or.inl (le_antisymm (hu.1.trans_eq h) bot_le)
      · exact Or.inr (le_antisymm (hu.2.trans_eq h) bot_le)
    have hobs_u : obsL2 hN coeff u = coeff.U₀ • Lp.const 2 P (1 : ℝ) := by
      have hsm : coeff.U₀ • Lp.const 2 P (1 : ℝ) = Lp.const 2 P coeff.U₀ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_smul coeff.U₀ (Lp.const 2 P (1 : ℝ)),
          Lp.coeFn_const 2 P (1 : ℝ), Lp.coeFn_const 2 P coeff.U₀] with ω a b c
        rw [a, Pi.smul_apply, smul_eq_mul, b, c, Function.const_apply, Function.const_apply,
          mul_one]
      rw [hsm]
      rcases hu0 with h1' | h2'
      · rw [show u = (0, u.2) from Prod.ext h1' rfl, obsL2_zero_left]
      · rw [show u = (u.1, 0) from Prod.ext rfl h2', obsL2_zero_right]
    rw [hobs_u, inner_smul_right, h1, mul_zero]
  exact (eq_bestFilterL2_of_mem_of_inner_const_and_obs_eq_zero hN coeff z
    (const_mem_obsSpanSubmodule hN coeff z _) h1 hobs).symm

@[simp]
theorem bestFilterL2_zero_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (x : ℝ≥0) :
    bestFilterL2 hN coeff (0, x) =
      (let _ := hN.isProbabilityMeasure; Lp.const 2 P (∫ ω, Y₀ ω ∂P)) :=
  bestFilterL2_of_coord_zero hN coeff (Or.inl rfl)

@[simp]
theorem bestFilterL2_zero_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (t : ℝ≥0) :
    bestFilterL2 hN coeff (t, 0) =
      (let _ := hN.isProbabilityMeasure; Lp.const 2 P (∫ ω, Y₀ ω ∂P)) :=
  bestFilterL2_of_coord_zero hN coeff (Or.inr rfl)

end FilterContinuity

/-! ### 2. Innovation processes and Section 4 Lemma 4.2(i)–(ii) -/

section InnovationProcesses

/-- Innovation process `N(z) = U(z) - ∫_0^z G(ζ) Ŷ(ζ) dζ` (`\eqref{4.21}`, `main.tex:371`)
in `Lp ℝ 2 P`. -/
def innovationL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) : Lp ℝ 2 P :=
  obsL2 hN coeff z - driftIntLp coeff.G (bestFilterL2 hN coeff) z

theorem innovationL2_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) :
    innovationL2 hN coeff z = obsL2 hN coeff z - driftIntLp coeff.G (bestFilterL2 hN coeff) z :=
  by rfl

/-- Sample-path representative of the innovation process `N(z)` in `\eqref{4.21}`. -/
def innovationProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) (ω : Ω) : ℝ :=
  (innovationL2 hN coeff z : Ω → ℝ) ω

theorem innovationProc_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) (ω : Ω) :
    innovationProc hN coeff z ω = (innovationL2 hN coeff z : Ω → ℝ) ω := by rfl

/-- Centered innovation process `N(z) - U₀`. -/
def innovationCenteredL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) : Lp ℝ 2 P :=
  innovationL2 hN coeff z - (let _ := hN.isProbabilityMeasure; Lp.const 2 P coeff.U₀)

theorem innovationCenteredL2_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) :
    innovationCenteredL2 hN coeff z =
      innovationL2 hN coeff z - (let _ := hN.isProbabilityMeasure; Lp.const 2 P coeff.U₀) :=
  by rfl

/-- Normalized innovation process `M(z) = ∫_0^z (G(ζ)/D(ζ))(Y(ζ) - Ŷ(ζ)) dζ + B₂(z)`
(`\eqref{M}`, `main.tex:394-395`) in `Lp ℝ 2 P`. -/
def normalizedInnovationL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) : Lp ℝ 2 P :=
  driftIntLp (fun u ↦ coeff.G u / coeff.D u)
    (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z + hN.sheet₂.toL2 z

theorem normalizedInnovationL2_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) :
    normalizedInnovationL2 hN coeff z =
      driftIntLp (fun u ↦ coeff.G u / coeff.D u)
        (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z + hN.sheet₂.toL2 z :=
  by rfl

/-- Sample-path representative of the normalized innovation process `M(z)` in `\eqref{M}`. -/
def normalizedInnovationProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) (ω : Ω) : ℝ :=
  (normalizedInnovationL2 hN coeff z : Ω → ℝ) ω

theorem normalizedInnovationProc_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) (ω : Ω) :
    normalizedInnovationProc hN coeff z ω = (normalizedInnovationL2 hN coeff z : Ω → ℝ) ω :=
  by rfl

theorem innovationL2_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    innovationL2 hN coeff z =
      (let _ := hN.isProbabilityMeasure; Lp.const 2 P coeff.U₀) +
        driftIntLp coeff.G (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z +
        sheetWienerInt hN.sheet₂ z (fun p ↦ coeff.D (toNNPair p)) := by
  have := hN.isProbabilityMeasure
  obtain ⟨_, _, hG⟩ := coeff.exists_nonneg_bound_G
  have hintY := integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_G hG
    (continuous_signalL2 hN coeff) z
  have hintYhat := integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_G hG
    (continuous_bestFilterL2 hN coeff) z
  rw [innovationL2, obsL2_def, ← driftIntLp_sub coeff.G z hintY hintYhat]
  abel

theorem innovationCenteredL2_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    innovationCenteredL2 hN coeff z =
      driftIntLp coeff.G (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z +
        sheetWienerInt hN.sheet₂ z (fun p ↦ coeff.D (toNNPair p)) := by
  rw [innovationCenteredL2, innovationL2_eq_add]
  abel

theorem continuous_innovationL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    Continuous (innovationL2 hN coeff) := by
  obtain ⟨_, _, hG⟩ := coeff.exists_nonneg_bound_G
  exact (continuous_obsL2 hN coeff).sub
    (continuous_driftIntLp coeff.measurable_G hG (continuous_bestFilterL2 hN coeff))

theorem continuous_normalizedInnovationL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    Continuous (normalizedInnovationL2 hN coeff) := by
  obtain ⟨MG, hMG0, hG⟩ := coeff.exists_nonneg_bound_G
  obtain ⟨δ, hδ0, hδ⟩ := coeff.D_bounded_below
  have hGD : ∀ u, |coeff.G u / coeff.D u| ≤ MG / δ := fun u ↦ by
    rw [abs_div]
    exact div_le_div₀ hMG0 (hG u) hδ0 (hδ u)
  have hB2_cont : Continuous hN.sheet₂.toL2 := by
    have heq : hN.sheet₂.toL2 = fun z ↦ sheetWienerInt hN.sheet₂ z (fun _ ↦ (1 : ℝ)) :=
      funext fun z ↦ (sheetWienerInt_const_one hN.sheet₂ z).symm
    rw [heq]
    exact continuous_sheetWienerInt hN.sheet₂ fun z ↦
      memLp_indicator_sheetRect_of_bounded z aestronglyMeasurable_const (C := 1)
        fun _ _ ↦ by norm_num
  exact (continuous_driftIntLp (coeff.measurable_G.div coeff.measurable_D) hGD
    ((continuous_signalL2 hN coeff).sub (continuous_bestFilterL2 hN coeff))).add hB2_cont

theorem innovationL2_mem_obsSpanSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    innovationL2 hN coeff z ∈ obsSpanSubmodule hN coeff z := by
  obtain ⟨_, _, hG⟩ := coeff.exists_nonneg_bound_G
  have hobs : obsL2 hN coeff z ∈ obsSpanSubmodule hN coeff z := by
    rw [obsSpanSubmodule_def, closedAffineSpan_def]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (Or.inr ⟨⟨z, le_rfl⟩,
        Eventually.of_forall fun ω ↦ (obsProc_apply hN coeff z ω).symm⟩))
  have hdrift : driftIntLp coeff.G (bestFilterL2 hN coeff) z ∈ obsSpanSubmodule hN coeff z :=
    driftIntLp_mem_closedSubmodule (isClosed_obsSpanSubmodule hN coeff z)
      (integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_G hG
        (continuous_bestFilterL2 hN coeff) z)
      fun u hu ↦ obsSpanSubmodule_mono hN coeff hu (bestFilterL2_mem_obsSpanSubmodule hN coeff u)
  exact Submodule.sub_mem _ hobs hdrift

/-- Exact observation Wiener integral decomposition of `normalizedInnovationL2` (`\eqref{M}`):
`M(z) = ∫_0^z D(ζ)⁻¹ U(dζ) - ∫_0^z (G(ζ)/D(ζ)) Ŷ(ζ) dζ`. -/
theorem normalizedInnovationL2_eq_obsWienerInt_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    normalizedInnovationL2 hN coeff z =
      obsWienerInt hN coeff z (fun p ↦ (coeff.D (toNNPair p))⁻¹) -
        driftIntLp (fun u ↦ coeff.G u / coeff.D u) (bestFilterL2 hN coeff) z := by
  obtain ⟨MG, hMG0, hG⟩ := coeff.exists_nonneg_bound_G
  obtain ⟨δ, hδ0, hδ⟩ := coeff.D_bounded_below
  have hD_inv_bd : ∀ u, |(coeff.D u)⁻¹| ≤ δ⁻¹ := fun u ↦ by
    rw [abs_inv]
    exact inv_anti₀ hδ0 (hδ u)
  have hGD_bd : ∀ u, |coeff.G u / coeff.D u| ≤ MG / δ := fun u ↦ by
    rw [abs_div]; exact div_le_div₀ hMG0 (hG u) hδ0 (hδ u)
  have hm_inv : MemLp ((sheetRect z).indicator fun p ↦ (coeff.D (toNNPair p))⁻¹)
      2 posQuadMeasure :=
    memLp_indicator_sheetRect_of_bounded z
      (coeff.measurable_D.inv.comp measurable_toNNPair).aestronglyMeasurable.restrict
      fun p _ ↦ hD_inv_bd _
  have hobs := obsWienerInt_eq_add_of_memLp hN coeff hm_inv
  have h1 : (∫ p in sheetRect z, ((coeff.D (toNNPair p))⁻¹ * coeff.G (toNNPair p)) •
      signalL2 hN coeff (toNNPair p) ∂posQuadMeasure) =
      driftIntLp (fun u ↦ coeff.G u / coeff.D u) (signalL2 hN coeff) z := by
    rw [driftIntLp_def]
    refine setIntegral_congr_fun (measurableSet_sheetRect z) fun p _ ↦ ?_
    rw [inv_mul_eq_div]
  have h2 : sheetWienerInt hN.sheet₂ z
      (fun p ↦ (coeff.D (toNNPair p))⁻¹ * coeff.D (toNNPair p)) = hN.sheet₂.toL2 z := by
    rw [← sheetWienerInt_const_one hN.sheet₂ z]
    congr 1
    funext p
    have hDne : coeff.D (toNNPair p) ≠ 0 := abs_pos.mp (hδ0.trans_le (hδ _))
    exact inv_mul_cancel₀ hDne
  rw [hobs, h1, h2]
  have hintY := integrableOn_driftIntLp_of_continuous_bounded
    (coeff.measurable_G.div coeff.measurable_D) hGD_bd (continuous_signalL2 hN coeff) z
  have hintYhat := integrableOn_driftIntLp_of_continuous_bounded
    (coeff.measurable_G.div coeff.measurable_D) hGD_bd (continuous_bestFilterL2 hN coeff) z
  rw [normalizedInnovationL2, ← driftIntLp_sub (fun u ↦ coeff.G u / coeff.D u) z hintY hintYhat]
  abel

theorem normalizedInnovationL2_mem_obsSpanSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    normalizedInnovationL2 hN coeff z ∈ obsSpanSubmodule hN coeff z := by
  obtain ⟨MG, hMG0, hG⟩ := coeff.exists_nonneg_bound_G
  obtain ⟨δ, hδ0, hδ⟩ := coeff.D_bounded_below
  have hGD_bd : ∀ u, |coeff.G u / coeff.D u| ≤ MG / δ := fun u ↦ by
    rw [abs_div]; exact div_le_div₀ hMG0 (hG u) hδ0 (hδ u)
  rw [normalizedInnovationL2_eq_obsWienerInt_sub]
  refine Submodule.sub_mem _ (obsWienerInt_mem_obsSpanSubmodule hN coeff z _) ?_
  exact driftIntLp_mem_closedSubmodule (isClosed_obsSpanSubmodule hN coeff z)
    (integrableOn_driftIntLp_of_continuous_bounded (coeff.measurable_G.div coeff.measurable_D)
      hGD_bd (continuous_bestFilterL2 hN coeff) z)
    fun u hu ↦ obsSpanSubmodule_mono hN coeff hu (bestFilterL2_mem_obsSpanSubmodule hN coeff u)

theorem obsSpanSubmodule_le_closedAffineSpan_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    obsSpanSubmodule hN coeff z ≤
      closedAffineSpan (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦
        Option.elim k Y₀ (Sum.elim B₁ B₂)) P := by
  have := hN.isProbabilityMeasure
  rw [obsSpanSubmodule_def, closedAffineSpan_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_closedAffineSpan _ P)
  rintro f (hf | ⟨⟨w, _⟩, hfw⟩)
  · have h1 : f = Lp.const 2 P (1 : ℝ) := Lp.ext (hf.trans (Lp.coeFn_const 2 P (1 : ℝ)).symm)
    rw [h1]
    exact const_mem_closedAffineSpan _ 1
  · have hobs : f = obsL2 hN coeff w :=
      Lp.ext (hfw.trans (Eventually.of_forall fun ω ↦ obsProc_apply hN coeff w ω))
    rw [hobs]
    exact obsL2_mem_closedAffineSpan_joint hN coeff w

/-- §4 Lemma 4.2(i) (`main.tex:384`): the innovation process `N` is a Gaussian process. -/
theorem isGaussianProcess_innovationL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    IsGaussianProcess (innovationProc hN coeff) P := by
  have hfun_eq :
      (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦ Option.elim k Y₀ (Sum.elim B₁ B₂)) =
        fun k ω ↦ Option.elim k (Y₀ ω) (Sum.elim (B₁ · ω) (B₂ · ω)) := by
    funext k ω
    rcases k with _ | (x | x) <;> rfl
  have hmem : ∀ z, innovationL2 hN coeff z ∈
      closedAffineSpan (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦
        fun ω ↦ Option.elim k (Y₀ ω) (Sum.elim (B₁ · ω) (B₂ · ω))) P := by
    intro z
    rw [← hfun_eq]
    exact obsSpanSubmodule_le_closedAffineSpan_joint hN coeff z
      (innovationL2_mem_obsSpanSubmodule hN coeff z)
  exact (isGaussianProcess_of_mem_closedAffineSpan hN.isGaussianProcess_joint hmem).comp_right
    Sum.inr

/-- Gaussianity of the normalized innovation process `M` (`main.tex:394`). -/
theorem isGaussianProcess_normalizedInnovationL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    IsGaussianProcess (normalizedInnovationProc hN coeff) P := by
  have hfun_eq :
      (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦ Option.elim k Y₀ (Sum.elim B₁ B₂)) =
        fun k ω ↦ Option.elim k (Y₀ ω) (Sum.elim (B₁ · ω) (B₂ · ω)) := by
    funext k ω
    rcases k with _ | (x | x) <;> rfl
  have hmem : ∀ z, normalizedInnovationL2 hN coeff z ∈
      closedAffineSpan (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦
        fun ω ↦ Option.elim k (Y₀ ω) (Sum.elim (B₁ · ω) (B₂ · ω))) P := by
    intro z
    rw [← hfun_eq]
    exact obsSpanSubmodule_le_closedAffineSpan_joint hN coeff z
      (normalizedInnovationL2_mem_obsSpanSubmodule hN coeff z)
  exact (isGaussianProcess_of_mem_closedAffineSpan hN.isGaussianProcess_joint hmem).comp_right
    Sum.inr

private lemma integral_driftIntLp_residual_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    {g : ℝ≥0 × ℝ≥0 → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) (z : ℝ≥0 × ℝ≥0) :
    ∫ ω, (driftIntLp g (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z : Ω → ℝ) ω ∂P =
      0 := by
  have := hN.isProbabilityMeasure
  have hint := integrableOn_driftIntLp_of_continuous_bounded hg hM
    ((continuous_signalL2 hN coeff).sub (continuous_bestFilterL2 hN coeff)) z
  change ∫ ω, (driftIntLp g (signalL2 hN coeff - bestFilterL2 hN coeff) z : Ω → ℝ) ω ∂P = 0
  rw [integral_driftIntLp hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun p _ ↦ ?_
  have h0 : ∫ ω, ((signalL2 hN coeff - bestFilterL2 hN coeff) (toNNPair p) : Ω → ℝ) ω ∂P = 0 := by
    have hint_Lp (V : Lp ℝ 2 P) : ∫ ω, (V : Ω → ℝ) ω ∂P = ⟪V, Lp.const 2 P (1 : ℝ)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
      rw [h1]; simp
    rw [hint_Lp]
    exact bestFilterL2_inner_eq_zero hN coeff (toNNPair p) (const_mem_obsSpanSubmodule hN coeff _ 1)
  rw [h0, mul_zero]

/-- Exact mean of the innovation process `N(z)`: `E[N(z)] = U₀`. -/
theorem integral_innovationL2_eq_U₀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    ∫ ω, innovationProc hN coeff z ω ∂P = coeff.U₀ := by
  have := hN.isProbabilityMeasure
  obtain ⟨_, _, hG⟩ := coeff.exists_nonneg_bound_G
  change ∫ ω, (innovationL2 hN coeff z : Ω → ℝ) ω ∂P = coeff.U₀
  rw [innovationL2_eq_add]
  have hae : (⇑(Lp.const 2 P coeff.U₀ +
      driftIntLp coeff.G (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z +
      sheetWienerInt hN.sheet₂ z (fun p ↦ coeff.D (toNNPair p)))) =ᵐ[P]
      fun ω ↦ (Lp.const 2 P coeff.U₀ : Ω → ℝ) ω +
        (driftIntLp coeff.G (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z : Ω → ℝ) ω +
        (sheetWienerInt hN.sheet₂ z (fun p ↦ coeff.D (toNNPair p)) : Ω → ℝ) ω := by
    filter_upwards [Lp.coeFn_add (Lp.const 2 P coeff.U₀ +
        driftIntLp coeff.G (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z)
        (sheetWienerInt hN.sheet₂ z (fun p ↦ coeff.D (toNNPair p))),
      Lp.coeFn_add (Lp.const 2 P coeff.U₀)
        (driftIntLp coeff.G (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z)]
      with ω h1 h2
    simp only [h1, h2, Pi.add_apply]
  have hint1 : Integrable (fun ω ↦ (Lp.const 2 P coeff.U₀ : Ω → ℝ) ω) P :=
    (Lp.memLp _).integrable one_le_two
  have hint2 : Integrable (fun ω ↦ (driftIntLp coeff.G
      (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z : Ω → ℝ) ω) P :=
    (Lp.memLp _).integrable one_le_two
  have hint12 : Integrable (fun ω ↦ (Lp.const 2 P coeff.U₀ : Ω → ℝ) ω +
      (driftIntLp coeff.G
        (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z : Ω → ℝ) ω) P :=
    hint1.add hint2
  have hint3 : Integrable
      (fun ω ↦ (sheetWienerInt hN.sheet₂ z (fun p ↦ coeff.D (toNNPair p)) : Ω → ℝ) ω) P :=
    (Lp.memLp _).integrable one_le_two
  rw [integral_congr_ae hae, integral_add hint12 hint3, integral_add hint1 hint2,
    integral_congr_ae (Lp.coeFn_const 2 P coeff.U₀),
    integral_driftIntLp_residual_eq_zero hN coeff coeff.measurable_G hG z,
    integral_sheetWienerInt_eq_zero, add_zero, add_zero]
  simp only [Function.const_apply, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- §4 Lemma 4.2(ii) (`main.tex:386`): `E[N(z)] = 0` when `U₀ = 0`. -/
theorem integral_innovationL2_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) {coeff : FilteringCoeff}
    (hU₀ : coeff.U₀ = 0) (z : ℝ≥0 × ℝ≥0) :
    ∫ ω, innovationProc hN coeff z ω ∂P = 0 :=
  (integral_innovationL2_eq_U₀ hN coeff z).trans hU₀

theorem integral_innovationCenteredL2_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    ∫ ω, (innovationCenteredL2 hN coeff z : Ω → ℝ) ω ∂P = 0 := by
  have := hN.isProbabilityMeasure
  rw [innovationCenteredL2]
  have hae : (⇑(innovationL2 hN coeff z - Lp.const 2 P coeff.U₀)) =ᵐ[P]
      fun ω ↦ (innovationL2 hN coeff z : Ω → ℝ) ω - (Lp.const 2 P coeff.U₀ : Ω → ℝ) ω :=
    Lp.coeFn_sub _ _
  have hmean : ∫ ω, (innovationL2 hN coeff z : Ω → ℝ) ω ∂P = coeff.U₀ := by
    simpa only [← innovationProc_apply] using integral_innovationL2_eq_U₀ hN coeff z
  rw [integral_congr_ae hae,
    integral_sub ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
    hmean, integral_congr_ae (Lp.coeFn_const 2 P coeff.U₀)]
  simp only [Function.const_apply, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self]

/-- Vanishing mean of the normalized innovation process `M(z)`: `E[M(z)] = 0` for all `U₀`. -/
theorem integral_normalizedInnovationL2_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    ∫ ω, normalizedInnovationProc hN coeff z ω ∂P = 0 := by
  have := hN.isProbabilityMeasure
  obtain ⟨MG, hMG0, hG⟩ := coeff.exists_nonneg_bound_G
  obtain ⟨δ, hδ0, hδ⟩ := coeff.D_bounded_below
  have hGD_bd : ∀ u, |coeff.G u / coeff.D u| ≤ MG / δ := fun u ↦ by
    rw [abs_div]; exact div_le_div₀ hMG0 (hG u) hδ0 (hδ u)
  have hg : Measurable (fun u ↦ coeff.G u / coeff.D u) :=
    coeff.measurable_G.div coeff.measurable_D
  change ∫ ω, (normalizedInnovationL2 hN coeff z : Ω → ℝ) ω ∂P = 0
  rw [normalizedInnovationL2]
  have hae : (⇑(driftIntLp (fun u ↦ coeff.G u / coeff.D u)
      (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z + hN.sheet₂.toL2 z)) =ᵐ[P]
      fun ω ↦ (driftIntLp (fun u ↦ coeff.G u / coeff.D u)
        (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z : Ω → ℝ) ω + B₂ z ω := by
    filter_upwards [Lp.coeFn_add (driftIntLp (fun u ↦ coeff.G u / coeff.D u)
        (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) z) (hN.sheet₂.toL2 z),
      hN.sheet₂.coeFn_toL2 z] with ω hadd hB2
    rw [hadd, Pi.add_apply, hB2]
  rw [integral_congr_ae hae,
    integral_add ((Lp.memLp _).integrable one_le_two)
      ((hN.sheet₂.memLp_two z).integrable one_le_two),
    integral_driftIntLp_residual_eq_zero hN coeff hg hGD_bd z,
    hN.sheet₂.integral_eval z, add_zero]

end InnovationProcesses

end Papers.arxiv_2407_06386
