module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunmei Chen, Chi Ding, Xiaojing Ye,
   "Transferable Optimization Network for Cross-Domain Image Reconstruction", arXiv:2603.07831
   (v1), https://arxiv.org/abs/2603.07831. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07831.ReductionCoupling

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact

/-!
# Clarke Stationarity of Accumulation Points and Segment Bounds (`arXiv:2603.07831v1`)

Formalization of Theorem `4.6` parts `(1)` and `(2)` from Section `4.2`
(`\label{subsec:elda-convergence}`, `\label{convergence-thm}`,
Eq. `(4.27)` `\label{eq:inner-length}`):
existence and Clarke stationarity of accumulation points of the reduction-time subsequence
`x_{t_l + 1}`, together with explicit polynomial bounds on each fixed-`ε` segment length under
both row-wise and stacked `(A2)`.

## Main declarations

* **Accumulation & Clarke stationarity**: `thm1_exists_accumulation_point`,
  `thm1_subseq_clarke_stationary`, `thm1_clarke_accumulation`.
* **Segment-length constants & bounds**: `thm1Const1`, `thm1Const1Stacked`, `thm1Const2`,
  `thm1_segment_bound_explicit`, `thm1_segment_bound`, `thm1_segment_bound_stacked`,
  `thm1_segment_bound_of_isCoercive`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_07831

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {l : Filter α} {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### 1. Existence and Clarke Stationarity of Accumulation Points -/

section Theorem1Part1

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {d₁ : ℕ} {f : H → ℝ} {grad_f : H → H} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
  (α γStep : ℕ → ℝ) {αbar η₁ η₂ η₃ : ℝ} (γ : ℝ) {ρ σ : ℝ} (x₀ : H) {ε₀ : ℝ}

private lemma adjoint_starProjection_eq {T : H →L[ℝ] H₂}
    [(LinearMap.range (T : H →ₗ[ℝ] H₂)).HasOrthogonalProjection] (w : H₂) :
    ContinuousLinearMap.adjoint T ((LinearMap.range (T : H →ₗ[ℝ] H₂)).starProjection w) =
      ContinuousLinearMap.adjoint T w := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have hzero : ⟪T h, w - (LinearMap.range (T : H →ₗ[ℝ] H₂)).starProjection w⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal w) (T h) ⟨h, rfl⟩
  rw [inner_sub_right] at hzero
  linarith [real_inner_comm (T h) w,
    real_inner_comm (T h) ((LinearMap.range (T : H →ₗ[ℝ] H₂)).starProjection w)]

private lemma isCompact_k0AdjointBall (T : Fin d₁ → (H →L[ℝ] H₂)) (K₀ : Finset (Fin d₁)) :
    IsCompact {g : H | ∃ u : Fin d₁ → H₂,
      (∀ k ∈ K₀, u k ∈ LinearMap.range (T k : H →ₗ[ℝ] H₂) ∧ ‖u k‖ ≤ 1) ∧
      g = ∑ k ∈ K₀, ContinuousLinearMap.adjoint (T k) (u k)} := by
  classical
  let R : Fin d₁ → Submodule ℝ H₂ := fun k ↦ LinearMap.range (T k : H →ₗ[ℝ] H₂)
  let U : Fin d₁ → Set H₂ := fun k ↦ if k ∈ K₀ then {u : H₂ | u ∈ R k ∧ ‖u‖ ≤ 1} else {0}
  let Φ : (Fin d₁ → H₂) →L[ℝ] H :=
    ∑ k ∈ K₀, (ContinuousLinearMap.adjoint (T k)).comp (ContinuousLinearMap.proj k)
  have hS_eq : {g : H | ∃ u : Fin d₁ → H₂,
      (∀ k ∈ K₀, u k ∈ R k ∧ ‖u k‖ ≤ 1) ∧
      g = ∑ k ∈ K₀, ContinuousLinearMap.adjoint (T k) (u k)} = Φ '' (Set.univ.pi U) := by
    ext g
    simp only [Φ, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun k ↦ if k ∈ K₀ then u k else 0, fun k ↦ by by_cases hk : k ∈ K₀ <;>
        simp [U, hk, hu], ?_⟩
      simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, fun k hk ↦ by simpa [U, hk] using hu k, by simp⟩
  have hU_comp : ∀ k : Fin d₁, IsCompact (U k) := fun k ↦ by
    by_cases hk : k ∈ K₀
    · simp only [U, hk, ite_true]
      have : FiniteDimensional ℝ (R k) := (T k : H →ₗ[ℝ] H₂).finiteDimensional_range
      have himg : {u : H₂ | u ∈ R k ∧ ‖u‖ ≤ 1} =
          (R k).subtypeL '' Metric.closedBall (0 : R k) 1 := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
        exact ⟨fun ⟨hm, hn⟩ ↦ ⟨⟨u, hm⟩, hn, rfl⟩, fun ⟨⟨v, hm⟩, hn, h⟩ ↦ h ▸ ⟨hm, hn⟩⟩
      rw [himg]; exact (isCompact_closedBall (0 : R k) 1).image (R k).subtypeL.continuous
    · simp only [U, hk, ite_false]; exact isCompact_singleton
  rw [hS_eq]; exact (isCompact_univ_pi hU_comp).image Φ.continuous

/-- The reduction-time subsequence `xTilde l = x_{t_l + 1}` stays bounded and admits at least one
accumulation point. -/
theorem thm1_exists_accumulation_point {L_f L_q M : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f q x : EReal)))
    (hαbar : 0 < αbar) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    let xTilde : ℕ → H := fun l ↦
      (seq (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l + 1)).1
    ∃ xBar : H, MapClusterPt xBar atTop xTilde := by
  dsimp only
  obtain ⟨R, _, hR⟩ :=
    exists_closedBall_of_isCoercive hcoer (smoothedObj f q ε₀ x₀ + (d₁ : ℝ) * ε₀ / 2)
  set xTilde : ℕ → H := fun l ↦ (eldaSeq f grad_f q (gradSmoothedReg q) α γStep
    αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l + 1)).1
  have hmem : ∀ l : ℕ, xTilde l ∈ Metric.closedBall (0 : H) R := fun l ↦
    hR _ (lowerObj_eldaSeq_le_init (η₁ := η₁) (σ := σ) α γStep γ x₀
      hf hq hαbar hη₂ hη₃ hγ0 hγ1 hρ0 hρ1 hε₀ _)
  obtain ⟨xBar, _, hxBar⟩ := (isCompact_closedBall (0 : H) R).exists_mapClusterPt
    (f := atTop) (u := xTilde) (Filter.tendsto_principal.2 (Eventually.of_forall hmem))
  exact ⟨xBar, hxBar⟩

/-- Every accumulation point of the reduction-time subsequence `xTilde l = x_{t_l + 1}` is a
Clarke stationary point of `lowerObj f q`. -/
theorem thm1_subseq_clarke_stationary {L_f L_q M : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f q x : EReal)))
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hε₀ : 0 < ε₀) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    let xTilde : ℕ → H := fun l ↦
      (seq (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l + 1)).1
    ∀ xBar : H, MapClusterPt xBar atTop xTilde → IsClarkeStationary (lowerObj f q) xBar := by
  classical
  dsimp only; intro xBar hxBar
  obtain ⟨xStar, hmin⟩ := exists_isMinOn_of_continuous_of_isCoercive
    (continuous_lowerObj_of_hasRowwiseLipschitzJac hf hq) hcoer
  have hbound : ∀ x : H, lowerObj f q xStar ≤ lowerObj f q x := fun x ↦ hmin (Set.mem_univ x)
  obtain ⟨φ, hφ_mono, hy_tend⟩ := hxBar.tendsto_subseq
  set seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  set r := reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  let y : ℕ → H := fun j ↦ (seq (r (φ j) + 1)).1
  let ε : ℕ → ℝ := fun j ↦ (seq (r (φ j))).2
  have hε_eq : ∀ j : ℕ, ε j = ε₀ * γ ^ (φ j) := fun j ↦
    eldaSeq_snd_eq_at_reductionTime α γStep γ x₀ hf hq hbound
      hαbar hη₁ hη₂ hη₃ hγ0 hρ0 hρ1 hσ hε₀ (φ j)
  have hε_pos : ∀ j : ℕ, 0 < ε j := fun j ↦ eldaSeq_snd_pos f grad_f q (gradSmoothedReg q)
    α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ hε₀ hγ0 (r (φ j))
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).comp hφ_mono.tendsto_atTop
    simpa [ε, hε_eq, mul_zero] using (tendsto_const_nhds (x := ε₀)).mul hpow
  have hgrad_tend : Tendsto (fun j ↦ grad_f (y j) + gradSmoothedReg q (ε j) (y j))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (isReductionStep_iff.1
        (isReductionStep_reductionTime α γStep γ x₀ hf hq hbound
          hαbar hη₁ hη₂ hη₃ hγ0 hρ0 hρ1 hσ hε₀ (φ j))).le) ?_
    simpa [mul_zero] using (tendsto_const_nhds (x := σ * γ)).mul hε_tend
  have hgf_tend : Tendsto (fun j ↦ grad_f (y j)) atTop (𝓝 (grad_f xBar)) :=
    (hf.continuous_grad.tendsto xBar).comp hy_tend
  let K₀ := activeSetZero q 0 xBar
  let K₁ := activeSetPos q 0 xBar
  let T : Fin d₁ → (H →L[ℝ] H₂) := fun k ↦ fderiv ℝ (fun z ↦ q z k) xBar
  let u : ℕ → Fin d₁ → H₂ := fun j k ↦ vectorHuberGrad (ε j) (q (y j) k)
  let s : ℕ → H := fun j ↦ ∑ k ∈ K₀, ContinuousLinearMap.adjoint (T k) (u j k)
  let err : ℕ → H := fun j ↦
    ∑ k ∈ K₀, ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) (y j) - T k) (u j k)
  let k1sum : ℕ → H :=
    fun j ↦ ∑ k ∈ K₁, ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) (y j)) (u j k)
  let c₁ : H := ∑ k ∈ K₁, ContinuousLinearMap.adjoint (T k) (‖q xBar k‖⁻¹ • q xBar k)
  have hrow := (hasRowwiseLipschitzJac_iff.1 hq).2.2
  have hadj_bd : ∀ (A : H →L[ℝ] H₂) (w : H₂),
      ‖ContinuousLinearMap.adjoint A w‖ ≤ ‖A‖ * ‖w‖ := fun A w ↦ by
    simpa [ContinuousLinearMap.adjoint.norm_map] using
      ContinuousLinearMap.le_opNorm (ContinuousLinearMap.adjoint A) w
  have hsplit_sum : ∀ j : ℕ, gradSmoothedReg q (ε j) (y j) = s j + err j + k1sum j := fun j ↦ by
    rw [gradSmoothedReg_def,
      ← Finset.sum_sdiff (s₁ := K₀) (s₂ := Finset.univ) (Finset.subset_univ K₀),
      ← activeSetPos_eq_sdiff q 0 xBar]
    have hk0 : ∑ k ∈ K₀, ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) (y j)) (u j k) =
        s j + err j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_sub, sub_apply]; abel
    rw [hk0]; dsimp only [k1sum, u]; abel
  have hny : Tendsto (fun j ↦ ‖y j - xBar‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 (sub_self xBar ▸ hy_tend.sub tendsto_const_nhds)
  have herr_bd : ∀ j : ℕ, ‖err j‖ ≤ (K₀.card : ℝ) * (L_q * ‖y j - xBar‖) := fun j ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ (hadj_bd _ _).trans
      ((mul_le_mul ((hrow k).2.1 (y j) xBar) (norm_vectorHuberGrad_le_one (ε j) (q (y j) k))
        (norm_nonneg _) (mul_nonneg (hasRowwiseLipschitzJac_iff.1 hq).1
          (norm_nonneg _))).trans_eq (mul_one _))).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul]))
  have herr_tend : Tendsto err atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) herr_bd <| by
      simpa [mul_zero] using (tendsto_const_nhds (x := (K₀.card : ℝ))).mul
        ((tendsto_const_nhds (x := L_q)).mul hny)
  have hk1_tend : Tendsto k1sum atTop (𝓝 c₁) := by
    refine tendsto_finset_sum' K₁ fun k hk ↦ ?_
    have hqy_tend : Tendsto (fun j ↦ q (y j) k) atTop (𝓝 (q xBar k)) :=
      ((Differentiable.continuous fun x ↦ (hrow k).1 x).tendsto xBar).comp hy_tend
    have hu_tend : Tendsto (fun j ↦ u j k) atTop (𝓝 (‖q xBar k‖⁻¹ • q xBar k)) := by
      refine ((hqy_tend.norm.inv₀ (mem_activeSetPos_iff.1 hk).ne').smul hqy_tend).congr' ?_
      have hqk_pos : 0 < ‖q xBar k‖ - 0 := by simpa using mem_activeSetPos_iff.1 hk
      filter_upwards [(hqy_tend.norm.sub hε_tend).eventually (Ioi_mem_nhds hqk_pos)] with j hj
      exact (vectorHuberGrad_of_lt_norm (hε_pos j) (sub_pos.1 hj)).symm
    have hT_norm : Tendsto (fun j ↦ ‖fderiv ℝ (fun z ↦ q z k) (y j) - T k‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (hrow k).2.1 (y j) xBar)
        (by simpa [mul_zero] using (tendsto_const_nhds (x := L_q)).mul hny)
    have hterm_bd : ∀ j : ℕ, ‖ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) (y j)) (u j k)
        - ContinuousLinearMap.adjoint (T k) (‖q xBar k‖⁻¹ • q xBar k)‖ ≤
        ‖fderiv ℝ (fun z ↦ q z k) (y j) - T k‖ +
          ‖T k‖ * ‖u j k - ‖q xBar k‖⁻¹ • q xBar k‖ := fun j ↦ by
      rw [show ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) (y j)) (u j k) -
          ContinuousLinearMap.adjoint (T k) (‖q xBar k‖⁻¹ • q xBar k) =
          ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) (y j) - T k) (u j k) +
          ContinuousLinearMap.adjoint (T k) (u j k - ‖q xBar k‖⁻¹ • q xBar k) by
        rw [map_sub, sub_apply, map_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add ((hadj_bd _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_vectorHuberGrad_le_one (ε j) (q (y j) k))))
        (hadj_bd _ _))
    exact tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hterm_bd <| by
      simpa [add_zero, mul_zero] using hT_norm.add
        ((tendsto_const_nhds (x := ‖T k‖)).mul (tendsto_iff_norm_sub_tendsto_zero.1 hu_tend))
  have hs_tend : Tendsto s atTop (𝓝 (-(grad_f xBar + c₁))) := by
    have heq : s = fun j ↦ (grad_f (y j) + gradSmoothedReg q (ε j) (y j)) - grad_f (y j) -
        err j - k1sum j := funext fun j ↦ by rw [hsplit_sum j]; abel
    rw [heq]
    have ht := ((hgrad_tend.sub hgf_tend).sub herr_tend).sub hk1_tend
    rw [show (0 : H) - grad_f xBar - 0 - c₁ = -(grad_f xBar + c₁) by abel] at ht
    exact ht
  have hs_mem : ∀ j : ℕ, s j ∈ {g : H | ∃ v : Fin d₁ → H₂,
      (∀ k ∈ K₀, v k ∈ LinearMap.range (T k : H →ₗ[ℝ] H₂) ∧ ‖v k‖ ≤ 1) ∧
      g = ∑ k ∈ K₀, ContinuousLinearMap.adjoint (T k) (v k)} := fun j ↦ by
    have : ∀ k : Fin d₁, FiniteDimensional ℝ (LinearMap.range (T k : H →ₗ[ℝ] H₂)) :=
      fun k ↦ (T k : H →ₗ[ℝ] H₂).finiteDimensional_range
    refine ⟨fun k ↦ (LinearMap.range (T k : H →ₗ[ℝ] H₂)).starProjection (u j k),
      fun k _ ↦ ⟨Submodule.starProjection_apply_mem _ _,
        (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (Submodule.starProjection_norm_le _)
          (norm_vectorHuberGrad_le_one (ε j) (q (y j) k)) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul 1))⟩, Finset.sum_congr rfl fun k _ ↦ (adjoint_starProjection_eq (u j k)).symm⟩
  obtain ⟨w, hw, hw_eq⟩ :=
    (isCompact_k0AdjointBall T K₀).isClosed.mem_of_tendsto hs_tend (Eventually.of_forall hs_mem)
  rw [isClarkeStationary_iff, clarkeGradSubdiff_lowerObj_eq
    (hasStrictFDerivAt_of_hasLipschitzGrad hf xBar)
    (hasStrictFDerivAt_of_hasRowwiseLipschitzJac hq xBar)]
  refine ⟨w, fun k hk ↦ ?_, by rw [← hw_eq]; abel⟩
  have : FiniteDimensional ℝ (LinearMap.range (T k : H →ₗ[ℝ] H₂)) :=
    (T k : H →ₗ[ℝ] H₂).finiteDimensional_range
  rw [Submodule.starProjection_eq_self_iff.2 (hw k hk).1]; exact (hw k hk).2

/-- Existence of an accumulation point of `xTilde` and Clarke stationarity of every accumulation
point of `xTilde`. -/
theorem thm1_clarke_accumulation {L_f L_q M : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f q x : EReal)))
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hε₀ : 0 < ε₀) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    let xTilde : ℕ → H := fun l ↦
      (seq (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l + 1)).1
    (∃ xBar : H, MapClusterPt xBar atTop xTilde) ∧
      (∀ xBar : H, MapClusterPt xBar atTop xTilde → IsClarkeStationary (lowerObj f q) xBar) :=
  ⟨thm1_exists_accumulation_point α γStep γ x₀ hf hq hcoer hαbar hη₂ hη₃ hγ0 hγ1.le hρ0 hρ1 hε₀,
   thm1_subseq_clarke_stationary α γStep γ x₀ hf hq hcoer
     hαbar hη₁ hη₂ hη₃ hγ0 hγ1 hρ0 hρ1 hσ hε₀⟩

end Theorem1Part1

/-! ### 2. Explicit Segment-Length Polynomial Bounds -/

section Constants

/-- Explicit first polynomial complexity constant `C₁` under row-wise Jacobian regularity. -/
def thm1Const1 (L_f L_q M : ℝ) (d₁ : ℕ) (η₃ ρ σ ε₀ Δ : ℝ) : ℝ :=
  ((L_f + (d₁ : ℝ) * L_q) * ε₀ / 2 + (d₁ : ℝ) * M ^ 2 / 2 + η₃) ^ 2 /
    (η₃ * ρ ^ 2 * ε₀ * (σ * ε₀) ^ 2) * (max Δ 0 + 1)

/-- Definitional unfolding of `thm1Const1`. -/
theorem thm1Const1_def (L_f L_q M : ℝ) (d₁ : ℕ) (η₃ ρ σ ε₀ Δ : ℝ) :
    thm1Const1 L_f L_q M d₁ η₃ ρ σ ε₀ Δ =
      ((L_f + (d₁ : ℝ) * L_q) * ε₀ / 2 + (d₁ : ℝ) * M ^ 2 / 2 + η₃) ^ 2 /
        (η₃ * ρ ^ 2 * ε₀ * (σ * ε₀) ^ 2) * (max Δ 0 + 1) := by unfold thm1Const1; rfl

/-- Evaluation formula for `thm1Const1`. -/
@[simp, grind =]
theorem thm1Const1_apply (L_f L_q M : ℝ) (d₁ : ℕ) (η₃ ρ σ ε₀ Δ : ℝ) :
    thm1Const1 L_f L_q M d₁ η₃ ρ σ ε₀ Δ =
      ((L_f + (d₁ : ℝ) * L_q) * ε₀ / 2 + (d₁ : ℝ) * M ^ 2 / 2 + η₃) ^ 2 /
        (η₃ * ρ ^ 2 * ε₀ * (σ * ε₀) ^ 2) * (max Δ 0 + 1) := by unfold thm1Const1; rfl

/-- Positivity of `thm1Const1`. -/
theorem thm1Const1_pos {L_f L_q M : ℝ} (d₁ : ℕ) {η₃ ρ σ ε₀ : ℝ} (Δ : ℝ)
    (hLf : 0 ≤ L_f) (hLq : 0 ≤ L_q) (hη₃ : 0 < η₃) (hρ : 0 < ρ) (hσ : 0 < σ) (hε₀ : 0 < ε₀) :
    0 < thm1Const1 L_f L_q M d₁ η₃ ρ σ ε₀ Δ := by
  rw [thm1Const1_apply]
  have h1 : 0 < (L_f + (d₁ : ℝ) * L_q) * ε₀ / 2 + (d₁ : ℝ) * M ^ 2 / 2 + η₃ := by positivity
  have h2 : 0 < max Δ 0 + 1 := by linarith [le_max_right Δ 0]
  positivity

/-- Explicit first polynomial complexity constant `C₁` under stacked Jacobian regularity. -/
def thm1Const1Stacked (L_f L_q M : ℝ) (d₁ : ℕ) (η₃ ρ σ ε₀ Δ : ℝ) : ℝ :=
  ((L_f + Real.sqrt d₁ * L_q) * ε₀ / 2 + M ^ 2 / 2 + η₃) ^ 2 /
    (η₃ * ρ ^ 2 * ε₀ * (σ * ε₀) ^ 2) * (max Δ 0 + 1)

/-- Definitional unfolding of `thm1Const1Stacked`. -/
theorem thm1Const1Stacked_def (L_f L_q M : ℝ) (d₁ : ℕ) (η₃ ρ σ ε₀ Δ : ℝ) :
    thm1Const1Stacked L_f L_q M d₁ η₃ ρ σ ε₀ Δ =
      ((L_f + Real.sqrt d₁ * L_q) * ε₀ / 2 + M ^ 2 / 2 + η₃) ^ 2 /
        (η₃ * ρ ^ 2 * ε₀ * (σ * ε₀) ^ 2) * (max Δ 0 + 1) := by unfold thm1Const1Stacked; rfl

/-- Evaluation formula for `thm1Const1Stacked`. -/
@[simp, grind =]
theorem thm1Const1Stacked_apply (L_f L_q M : ℝ) (d₁ : ℕ) (η₃ ρ σ ε₀ Δ : ℝ) :
    thm1Const1Stacked L_f L_q M d₁ η₃ ρ σ ε₀ Δ =
      ((L_f + Real.sqrt d₁ * L_q) * ε₀ / 2 + M ^ 2 / 2 + η₃) ^ 2 /
        (η₃ * ρ ^ 2 * ε₀ * (σ * ε₀) ^ 2) * (max Δ 0 + 1) := by unfold thm1Const1Stacked; rfl

/-- Positivity of `thm1Const1Stacked`. -/
theorem thm1Const1Stacked_pos {L_f L_q M : ℝ} (d₁ : ℕ) {η₃ ρ σ ε₀ : ℝ} (Δ : ℝ)
    (hLf : 0 ≤ L_f) (hLq : 0 ≤ L_q) (hη₃ : 0 < η₃) (hρ : 0 < ρ) (hσ : 0 < σ) (hε₀ : 0 < ε₀) :
    0 < thm1Const1Stacked L_f L_q M d₁ η₃ ρ σ ε₀ Δ := by
  rw [thm1Const1Stacked_apply]
  have h1 : 0 < (L_f + Real.sqrt d₁ * L_q) * ε₀ / 2 + M ^ 2 / 2 + η₃ := by positivity
  have h2 : 0 < max Δ 0 + 1 := by linarith [le_max_right Δ 0]
  positivity

/-- Explicit second polynomial complexity constant `C₂`. -/
def thm1Const2 (αbar η₁ η₂ η₃ σ ε₀ Δ : ℝ) : ℝ :=
  max (ε₀ / (η₃ * αbar ^ 2)) (2 / (η₁ ^ 2 * η₂)) * (max Δ 0 + 1) / (σ * ε₀) ^ 2 + 1

/-- Definitional unfolding of `thm1Const2`. -/
theorem thm1Const2_def (αbar η₁ η₂ η₃ σ ε₀ Δ : ℝ) :
    thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ =
      max (ε₀ / (η₃ * αbar ^ 2)) (2 / (η₁ ^ 2 * η₂)) * (max Δ 0 + 1) / (σ * ε₀) ^ 2 + 1 := by
  unfold thm1Const2; rfl

/-- Evaluation formula for `thm1Const2`. -/
@[simp, grind =]
theorem thm1Const2_apply (αbar η₁ η₂ η₃ σ ε₀ Δ : ℝ) :
    thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ =
      max (ε₀ / (η₃ * αbar ^ 2)) (2 / (η₁ ^ 2 * η₂)) * (max Δ 0 + 1) / (σ * ε₀) ^ 2 + 1 := by
  unfold thm1Const2; rfl

/-- Positivity of `thm1Const2`. -/
theorem thm1Const2_pos (αbar η₁ η₂ : ℝ) {η₃ : ℝ} (σ : ℝ) {ε₀ : ℝ} (Δ : ℝ)
    (hη₃ : 0 ≤ η₃) (hε₀ : 0 ≤ ε₀) :
    0 < thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ := by
  rw [thm1Const2_apply]
  have hm : 0 ≤ max (ε₀ / (η₃ * αbar ^ 2)) (2 / (η₁ ^ 2 * η₂)) :=
    le_trans (by positivity) (le_max_left _ _)
  have hdelta : 0 ≤ max Δ 0 + 1 := by linarith [le_max_right Δ 0]
  linarith [show 0 ≤ max (ε₀ / (η₃ * αbar ^ 2)) (2 / (η₁ ^ 2 * η₂)) * (max Δ 0 + 1) /
    (σ * ε₀) ^ 2 by positivity]

private lemma segment_bound_algebra {A B αbar η₁ η₂ η₃ γ ρ σ ε₀ Δ_seg Δ : ℝ} {l τ : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hαbar : 0 < αbar) (hη₃ : 0 < η₃)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hσ : 0 < σ) (hε₀ : 0 < ε₀)
    (hΔ_nn : 0 ≤ Δ_seg) (hΔ_le : Δ_seg ≤ Δ)
    (hτ : (τ : ℝ) ≤ repairedConst (A + B / (ε₀ * γ ^ l)) αbar η₁ η₂ η₃ ρ (ε₀ * γ ^ l) *
      Δ_seg / (σ * γ * (ε₀ * γ ^ l)) ^ 2) :
    ((τ + 1 : ℕ) : ℝ) ≤
      ((A * ε₀ / 2 + B / 2 + η₃) ^ 2 / (η₃ * ρ ^ 2 * ε₀ * (σ * ε₀) ^ 2) * (max Δ 0 + 1)) *
        γ ^ (-3 * (l : ℤ) - 2) +
      thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ * γ ^ (-2 * (l : ℤ) - 2) := by
  set ε_l := ε₀ * γ ^ l
  have hε_pos : 0 < ε_l := mul_pos hε₀ (pow_pos hγ0 l)
  have hε_le : ε_l ≤ ε₀ := mul_le_of_le_one_right hε₀.le (pow_le_one₀ hγ0.le hγ1.le)
  set M_ab := max (ε₀ / (η₃ * αbar ^ 2)) (2 / (η₁ ^ 2 * η₂))
  have hM_nn : 0 ≤ M_ab := le_trans (by positivity) (le_max_left _ _)
  have hL_sum : (A + B / ε_l) / 2 + η₃ / ε_l ≤ (A * ε₀ / 2 + B / 2 + η₃) / ε_l := by
    rw [show (A + B / ε_l) / 2 + η₃ / ε_l = (A * ε_l / 2 + B / 2 + η₃) / ε_l by
      field_simp [hε_pos.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) hε_pos.le
  have hterm2 : ε_l * ((A + B / ε_l) / 2 + η₃ / ε_l) ^ 2 / (η₃ * ρ ^ 2) ≤
      (A * ε₀ / 2 + B / 2 + η₃) ^ 2 / (η₃ * ρ ^ 2 * ε_l) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hL_sum 2) hε_pos.le) (by positivity)).trans_eq
      (by field_simp [hε_pos.ne', hη₃.ne', hρ0.ne'])
  have hC_le : repairedConst (A + B / ε_l) αbar η₁ η₂ η₃ ρ ε_l ≤
      M_ab + (A * ε₀ / 2 + B / 2 + η₃) ^ 2 / (η₃ * ρ ^ 2 * ε_l) := by
    rw [repairedConst_apply]
    refine (max_le ((div_le_div_of_nonneg_right hε_le (by positivity)).trans
        ((le_max_left _ _).trans (le_max_left _ _)))
      (max_le (hterm2.trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_left _ _)))).trans
      (max_le_add_of_nonneg hM_nn (by positivity))
  have hnum_le : repairedConst (A + B / ε_l) αbar η₁ η₂ η₃ ρ ε_l * Δ_seg ≤
      (M_ab + (A * ε₀ / 2 + B / 2 + η₃) ^ 2 / (η₃ * ρ ^ 2 * ε_l)) * (max Δ 0 + 1) :=
    mul_le_mul hC_le (hΔ_le.trans (by linarith [le_max_left Δ 0])) hΔ_nn (by positivity)
  have hzpow2 : γ ^ (-2 * (l : ℤ) - 2) = (γ ^ (2 * l + 2))⁻¹ := by
    rw [show (-2 * (l : ℤ) - 2 : ℤ) = -((2 * l + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hzpow3 : γ ^ (-3 * (l : ℤ) - 2) = (γ ^ (3 * l + 2))⁻¹ := by
    rw [show (-3 * (l : ℤ) - 2 : ℤ) = -((3 * l + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hone_le : 1 ≤ γ ^ (-2 * (l : ℤ) - 2) := by
    rw [hzpow2]; exact (one_le_inv₀ (pow_pos hγ0 _)).2 (pow_le_one₀ hγ0.le hγ1.le)
  have hdiv_le :=
    hτ.trans (div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ (σ * γ * ε_l) ^ 2))
  have hid_rhs : (M_ab + (A * ε₀ / 2 + B / 2 + η₃) ^ 2 / (η₃ * ρ ^ 2 * ε_l)) *
      (max Δ 0 + 1) / (σ * γ * ε_l) ^ 2 =
      ((A * ε₀ / 2 + B / 2 + η₃) ^ 2 / (η₃ * ρ ^ 2 * ε₀ * (σ * ε₀) ^ 2) * (max Δ 0 + 1)) *
        γ ^ (-3 * (l : ℤ) - 2) +
      (M_ab * (max Δ 0 + 1) / (σ * ε₀) ^ 2) * γ ^ (-2 * (l : ℤ) - 2) := by
    rw [hzpow2, hzpow3, show γ ^ (3 * l + 2) = γ ^ l * (γ * γ ^ l) ^ 2 by
        rw [mul_pow, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring,
      show γ ^ (2 * l + 2) = (γ * γ ^ l) ^ 2 by
        rw [mul_pow, ← pow_mul, ← pow_add]; congr 1; ring,
      show ε_l = ε₀ * γ ^ l from rfl]
    field_simp [hη₃.ne', hρ0.ne', hε₀.ne', hσ.ne', hγ0.ne']; ring
  rw [hid_rhs] at hdiv_le
  rw [Nat.cast_add, Nat.cast_one, thm1Const2_apply]
  nlinarith

end Constants

section SegmentBounds

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {d₁ : ℕ} {f : H → ℝ} {grad_f : H → H} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
  (α γStep : ℕ → ℝ) {αbar η₁ η₂ η₃ : ℝ} (γ : ℝ) {ρ σ : ℝ} (x₀ : H) {ε₀ : ℝ}

private lemma thm1_segment_bound_of_L_fn {A B L_f L_q M phiStar : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmooth : ∀ {ε_s : ℝ}, 0 < ε_s →
      TauCeti.HasLipschitzGrad (A + B / ε_s) (smoothedObj f q ε_s)
        (fun x ↦ grad_f x + gradSmoothedReg q ε_s x))
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x) (hαbar : 0 < αbar) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) (l : ℕ) :
    let Δ := lowerObj f q x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2
    (segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l : ℝ) ≤
      ((A * ε₀ / 2 + B / 2 + η₃) ^ 2 / (η₃ * ρ ^ 2 * ε₀ * (σ * ε₀) ^ 2) * (max Δ 0 + 1)) *
        γ ^ (-3 * (l : ℤ) - 2) +
      thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ * γ ^ (-2 * (l : ℤ) - 2) := by
  set seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  let t₀ : ℕ := match l with
    | 0 => 0
    | m + 1 => reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ m + 1
  have hseg_eq : segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l =
      (nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t₀ - t₀) + 1 := by
    cases l with
    | zero => simp [t₀]
    | succ m =>
      have hle := le_nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
        (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ m + 1)
      dsimp only [t₀]; rw [segmentLength_succ, reductionTime_succ]; omega
  have hε_t₀ : (seq t₀).2 = ε₀ * γ ^ l := by
    cases l with
    | zero => simp [seq, t₀]
    | succ m =>
      exact eldaSeq_snd_eq_after_reductionTime α γStep γ x₀ hf hq hbound
        hαbar hη₁ hη₂ hη₃ hγ0 hρ0 hρ1 hσ hε₀ m
  have hτ := (segment_first_reduction_gen α γStep γ x₀ hsmooth hbound
    hαbar hη₁ hη₂ hη₃ hγ0 hρ0 hρ1 hσ hε₀ t₀).2.2
  rw [hε_t₀] at hτ
  have hε_pos : 0 < ε₀ * γ ^ l := mul_pos hε₀ (pow_pos hγ0 l)
  have hΔ_nn : 0 ≤ smoothedObj f q (ε₀ * γ ^ l) (seq t₀).1 - phiStar +
      (d₁ : ℝ) * (ε₀ * γ ^ l) / 2 := by
    linarith [hbound (seq t₀).1, lowerObj_le_smoothedObj_add f q hε_pos (seq t₀).1]
  have hΔ_le : smoothedObj f q (ε₀ * γ ^ l) (seq t₀).1 - phiStar +
      (d₁ : ℝ) * (ε₀ * γ ^ l) / 2 ≤ lowerObj f q x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2 := by
    have hanti := smoothedObj_add_half_antitone (η₁ := η₁) (σ := σ) α γStep γ x₀
      hf hq hαbar hη₂ hη₃ hγ0 hγ1.le hρ0 hρ1 hε₀ (Nat.zero_le t₀)
    have hinit := smoothedObj_le_lowerObj f q hε₀ x₀
    dsimp only at hanti; simp only [eldaSeq_zero] at hanti
    rw [← hε_t₀]; linarith
  rw [hseg_eq]
  exact segment_bound_algebra hA hB hαbar hη₃ hγ0 hγ1 hρ0 hσ hε₀ hΔ_nn hΔ_le hτ

/-- Segment-length bound with explicit positive constants `thm1Const1` and `thm1Const2` under
row-wise Jacobian regularity. -/
theorem thm1_segment_bound_explicit {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x) (hαbar : 0 < αbar) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) (l : ℕ) :
    let Δ := lowerObj f q x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2
    (segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l : ℝ) ≤
      thm1Const1 L_f L_q M d₁ η₃ ρ σ ε₀ Δ * γ ^ (-3 * (l : ℤ) - 2) +
        thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ * γ ^ (-2 * (l : ℤ) - 2) := by
  have hLf := hf.nonneg; have hLq := (hasRowwiseLipschitzJac_iff.1 hq).1
  dsimp only; rw [thm1Const1_apply]
  exact thm1_segment_bound_of_L_fn α γStep γ x₀ (by positivity) (by positivity)
    (fun hε ↦ by simpa only [add_assoc] using hasLipschitzGrad_smoothedObj_row hf hq hε)
    hf hq hbound hαbar hη₁ hη₂ hη₃ hγ0 hγ1 hρ0 hρ1 hσ hε₀ l

/-- Polynomial segment-length bound: positive constants `C₁, C₂ > 0` independent of `l` and `γ`
bounding every fixed-`ε` segment length `segmentLength l`. -/
theorem thm1_segment_bound {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x) (hαbar : 0 < αbar) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ l : ℕ,
      (segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l : ℝ) ≤
        C₁ * γ ^ (-3 * (l : ℤ) - 2) + C₂ * γ ^ (-2 * (l : ℤ) - 2) :=
  ⟨thm1Const1 L_f L_q M d₁ η₃ ρ σ ε₀ (lowerObj f q x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2),
    thm1Const1_pos d₁ _ hf.nonneg (hasRowwiseLipschitzJac_iff.1 hq).1 hη₃ hρ0 hσ hε₀,
    thm1Const2 αbar η₁ η₂ η₃ σ ε₀ (lowerObj f q x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2),
    thm1Const2_pos αbar η₁ η₂ σ _ hη₃.le hε₀.le,
    fun l ↦ thm1_segment_bound_explicit α γStep γ x₀ hf hq hbound
      hαbar hη₁ hη₂ hη₃ hγ0 hγ1 hρ0 hρ1 hσ hε₀ l⟩

/-- Segment-length bound under stacked Jacobian regularity with explicit constant
`thm1Const1Stacked`. -/
theorem thm1_segment_bound_stacked {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasStackedLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x) (hαbar : 0 < αbar) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) :
    let Δ := lowerObj f q x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2
    0 < thm1Const1Stacked L_f L_q M d₁ η₃ ρ σ ε₀ Δ ∧
      0 < thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ ∧
      ∀ l : ℕ,
        (segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l : ℝ) ≤
          thm1Const1Stacked L_f L_q M d₁ η₃ ρ σ ε₀ Δ * γ ^ (-3 * (l : ℤ) - 2) +
            thm1Const2 αbar η₁ η₂ η₃ σ ε₀ Δ * γ ^ (-2 * (l : ℤ) - 2) := by
  have hLf := hf.nonneg; have hLq := (hasStackedLipschitzJac_iff.1 hq).1
  refine ⟨thm1Const1Stacked_pos d₁ _ hLf hLq hη₃ hρ0 hσ hε₀,
    thm1Const2_pos αbar η₁ η₂ σ _ hη₃.le hε₀.le, fun l ↦ ?_⟩
  rw [thm1Const1Stacked_apply]
  exact thm1_segment_bound_of_L_fn α γStep γ x₀ (by positivity) (by positivity)
    (fun hε ↦ by simpa only [add_assoc] using hasLipschitzGrad_smoothedObj_stacked hf hq hε)
    hf hq.hasRowwiseLipschitzJac hbound hαbar hη₁ hη₂ hη₃ hγ0 hγ1 hρ0 hρ1 hσ hε₀ l

/-- Coercive wrapper deriving the segment-length bound from `IsCoercive (lowerObj f q)`. -/
theorem thm1_segment_bound_of_isCoercive [ProperSpace H] {L_f L_q M : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f q x : EReal)))
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hε₀ : 0 < ε₀) :
    ∃ xStar : H, IsMinOn (lowerObj f q) Set.univ xStar ∧
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ l : ℕ,
        (segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l : ℝ) ≤
          C₁ * γ ^ (-3 * (l : ℤ) - 2) + C₂ * γ ^ (-2 * (l : ℤ) - 2) := by
  obtain ⟨xStar, hmin⟩ := exists_isMinOn_of_continuous_of_isCoercive
    (continuous_lowerObj_of_hasRowwiseLipschitzJac hf hq) hcoer
  exact ⟨xStar, hmin, thm1_segment_bound α γStep γ x₀ hf hq (fun x ↦ hmin (Set.mem_univ x))
    hαbar hη₁ hη₂ hη₃ hγ0 hγ1 hρ0 hρ1 hσ hε₀⟩

end SegmentBounds

end Papers.arxiv_2603_07831
