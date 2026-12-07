module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Li, Wendi Yu, Yao Yao, Wei Tong,
   Yingbin Liang, Qihang Lin, Tianbao Yang, "A Retention-Centric Framework for Continual
   Learning with Guaranteed Model Developmental Safety", arXiv:2410.03955 (v1),
   https://arxiv.org/abs/2410.03955. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03955.Algorithm

/-!
# Objective Continuity, Uniform Penalty Bounds, and Trajectory Measurability

This module establishes continuity and uniform bounds of the compositional objective gradients,
quadratic penalty gradients, and penalty values under `ScoreSmoothBounded` and
`ConstraintSmoothBounded`, together with fieldwise measurability of `penaltyRun` on
`Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t` from `arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.continuous_score_grad`,
  `Papers.arxiv_2410_03955.continuous_constraint_grad`,
  `Papers.arxiv_2410_03955.continuous_compositionalGrad`,
  `Papers.arxiv_2410_03955.continuous_quadPenaltyGrad`,
  `Papers.arxiv_2410_03955.continuous_penalizedGrad`,
  `Papers.arxiv_2410_03955.continuous_posPartVec_constraint`: continuity of the inner scores,
  retention constraints, and exact Riesz gradients.
* `Papers.arxiv_2410_03955.norm_quadPenaltyGrad_le`,
  `Papers.arxiv_2410_03955.quadPenaltyTerm_le`: uniform upper bounds
  $\|\nabla H(w)\| \le \beta C_h L_h$ and $H(w) \le \frac{\beta}{2} C_h^2$.
* `Papers.arxiv_2410_03955.MeasurablePenaltyIter`,
  `Papers.arxiv_2410_03955.penaltyRun_measurablePenaltyIter`: fieldwise measurability predicate
  and invariance along every horizon `t : ℕ` of `penaltyRun`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Regularity bounds and measurability prerequisites for `\label{assumption1}`, and Appendix
    B.3 (`\label{proof_thm}`, lines 801--810,
    1648--2081): `norm_quadPenaltyGrad_le`, `quadPenaltyTerm_le`,
    `penaltyRun_measurablePenaltyIter`.
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

/-! ### 1. Continuity and Uniform Bounds from Regularity Assumptions -/

section ContinuityAndBounds

private lemma continuous_of_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {φ : E → F} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y : E, ‖φ x - φ y‖ ≤ L * ‖x - y‖) :
    Continuous φ := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖φ y - φ x‖ ≤ L * ‖y - x‖ := hlip y x
    _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-- Continuity of inner score functions and gradients under `ScoreSmoothBounded`. -/
theorem continuous_score_grad {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n₀ : ℕ} {L_g L_dg c_g C_g : ℝ} {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    (hreg : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂) :
    (∀ i, Continuous (g₁ i)) ∧ (∀ i, Continuous (g₂ i)) ∧
      (∀ i, Continuous (gradG₁ i)) ∧ (∀ i, Continuous (gradG₂ i)) := by
  rcases (scoreSmoothBounded_def _ _ _ _ _ _ _ _).mp hreg with
    ⟨hL_g, _, _, hlip₁, hlip₂, hsm₁, hsm₂, _, _⟩
  exact ⟨
    fun i ↦ continuous_of_lipschitz hL_g fun x y ↦ by
      simpa [Real.norm_eq_abs] using hlip₁ i x y,
    fun i ↦ continuous_of_lipschitz hL_g fun x y ↦ by
      simpa [Real.norm_eq_abs] using hlip₂ i x y,
    fun i ↦ continuous_of_lipschitz (hsm₁ i).nonneg (hsm₁ i).lipschitz,
    fun i ↦ continuous_of_lipschitz (hsm₂ i).nonneg (hsm₂ i).lipschitz⟩

/-- Continuity of constraint functions and gradients under `ConstraintSmoothBounded`. -/
theorem continuous_constraint_grad {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {m : ℕ} {L_h L_dh C_h : ℝ} {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hreg : ConstraintSmoothBounded L_h L_dh C_h h gradH) :
    (∀ k, Continuous (h k)) ∧ (∀ k, Continuous (gradH k)) := by
  rcases (constraintSmoothBounded_def _ _ _ _ _).mp hreg with ⟨hL_h, _, hlip, hsm, _⟩
  exact ⟨
    fun k ↦ continuous_of_lipschitz hL_h fun x y ↦ by
      simpa [Real.norm_eq_abs] using hlip k x y,
    fun k ↦ continuous_of_lipschitz (hsm k).nonneg (hsm k).lipschitz⟩

/-- Continuity of `compositionalGrad` under `ScoreSmoothBounded`. -/
theorem continuous_compositionalGrad {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n₀ : ℕ} (hn₀ : 0 < n₀) {τ L_g L_dg c_g C_g : ℝ} (hτ : 0 ≤ τ)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    (hreg : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂) :
    Continuous (compositionalGrad τ g₁ g₂ gradG₁ gradG₂) :=
  let hsm := hasLipschitzGrad_compositionalObj hn₀ hτ hreg
  continuous_of_lipschitz hsm.nonneg hsm.lipschitz

/-- Continuity of `quadPenaltyGrad` under `ConstraintSmoothBounded`. -/
theorem continuous_quadPenaltyGrad {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {m : ℕ} (hm : 0 < m) {β L_h L_dh C_h : ℝ} (hβ : 0 ≤ β)
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hreg : ConstraintSmoothBounded L_h L_dh C_h h gradH) :
    Continuous (quadPenaltyGrad β h gradH) :=
  let hsm := hasLipschitzGrad_quadPenaltyTerm hm hβ hreg
  continuous_of_lipschitz hsm.nonneg hsm.lipschitz

/-- Continuity of `penalizedGrad` under `ScoreSmoothBounded` and `ConstraintSmoothBounded`. -/
theorem continuous_penalizedGrad {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n₀ m : ℕ} (hn₀ : 0 < n₀) (hm : 0 < m) {τ β L_g L_dg c_g C_g L_h L_dh C_h : ℝ}
    (hτ : 0 ≤ τ) (hβ : 0 ≤ β) {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH) :
    Continuous (penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH) :=
  let hsm := hasLipschitzGrad_penalizedObjective hn₀ hm hτ hβ hregG hregH
  continuous_of_lipschitz hsm.nonneg hsm.lipschitz

/-- Continuity of `posPartVec (fun k ↦ h k w)` under `ConstraintSmoothBounded`. -/
theorem continuous_posPartVec_constraint {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {m : ℕ} {L_h L_dh C_h : ℝ} {h : Fin m → W → ℝ}
    {gradH : Fin m → W → W} (hreg : ConstraintSmoothBounded L_h L_dh C_h h gradH) :
    Continuous (fun w : W ↦ posPartVec (fun k ↦ h k w)) := by
  have hc := (continuous_constraint_grad hreg).1
  simp_rw [posPartVec_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
    (continuous_pi fun k ↦ (hc k).max continuous_const)

/-- Uniform norm bound $\|\nabla H(w)\| \le \beta C_h L_h$ under `ConstraintSmoothBounded`. -/
theorem norm_quadPenaltyGrad_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {m : ℕ} (hm : 0 < m) {β L_h L_dh C_h : ℝ} (hβ : 0 ≤ β)
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hreg : ConstraintSmoothBounded L_h L_dh C_h h gradH) (w : W) :
    ‖quadPenaltyGrad β h gradH w‖ ≤ β * C_h * L_h := by
  rcases (constraintSmoothBounded_def _ _ _ _ _).mp hreg with ⟨hL_h, hC_h, hlip, hsm, hbdd⟩
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [quadPenaltyGrad_apply, jacobianLinComb_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hβ hmR.le)]
  calc (β / (m : ℝ)) * ‖∑ k : Fin m, max (h k w) 0 • gradH k w‖
      ≤ (β / (m : ℝ)) * ∑ k : Fin m, ‖max (h k w) 0 • gradH k w‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (β / (m : ℝ)) * ∑ _ : Fin m, (C_h * L_h) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact mul_le_mul (max_le ((le_abs_self _).trans (hbdd k w)) hC_h)
          (norm_grad_le_of_hasFDerivAt_lipschitz hL_h ((hsm k).hasFDerivAt w) (hlip k))
          (norm_nonneg _) hC_h
    _ = β * C_h * L_h := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Uniform upper bound $H(w) \le \frac{\beta}{2} C_h^2$ under `ConstraintSmoothBounded`. -/
theorem quadPenaltyTerm_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {m : ℕ} (hm : 0 < m) {β L_h L_dh C_h : ℝ} (hβ : 0 ≤ β)
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hreg : ConstraintSmoothBounded L_h L_dh C_h h gradH) (w : W) :
    quadPenaltyTerm β h w ≤ (β / 2) * C_h ^ 2 := by
  rcases (constraintSmoothBounded_def _ _ _ _ _).mp hreg with ⟨_, hC_h, _, _, hbdd⟩
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [quadPenaltyTerm_apply]
  calc (m : ℝ)⁻¹ * ∑ k : Fin m, (β / 2) * max (h k w) 0 ^ 2
      ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, ((β / 2) * C_h ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (le_max_right _ _)
          (max_le ((le_abs_self _).trans (hbdd k w)) hC_h) 2
    _ = (β / 2) * C_h ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hmR.ne']

end ContinuityAndBounds

/-! ### 2. Measurability Predicates and Multi-Step Trajectory Measurability -/

section Measurability

/-- Fieldwise measurability predicate for a stochastic `PenaltyIter W n₀ m`-valued random variable
on a measurable space `Ω`. -/
def MeasurablePenaltyIter {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {n₀ m : ℕ} (st : Ω → PenaltyIter W n₀ m) : Prop :=
  Measurable (fun ω ↦ (st ω).w) ∧
  Measurable (fun ω ↦ (st ω).v₁) ∧
  Measurable (fun ω ↦ (st ω).v₂) ∧
  (∀ i : Fin n₀, Measurable (fun ω ↦ (st ω).u₁ i)) ∧
  (∀ i : Fin n₀, Measurable (fun ω ↦ (st ω).u₂ i)) ∧
  (∀ k : Fin m, Measurable (fun ω ↦ (st ω).u k))

theorem measurablePenaltyIter_def {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {n₀ m : ℕ} (st : Ω → PenaltyIter W n₀ m) :
    MeasurablePenaltyIter st =
      (Measurable (fun ω ↦ (st ω).w) ∧
      Measurable (fun ω ↦ (st ω).v₁) ∧
      Measurable (fun ω ↦ (st ω).v₂) ∧
      (∀ i : Fin n₀, Measurable (fun ω ↦ (st ω).u₁ i)) ∧
      (∀ i : Fin n₀, Measurable (fun ω ↦ (st ω).u₂ i)) ∧
      (∀ k : Fin m, Measurable (fun ω ↦ (st ω).u k))) := by rfl

@[simp]
theorem measurablePenaltyIter_iff {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {n₀ m : ℕ} {st : Ω → PenaltyIter W n₀ m} :
    MeasurablePenaltyIter st ↔
      Measurable (fun ω ↦ (st ω).w) ∧
      Measurable (fun ω ↦ (st ω).v₁) ∧
      Measurable (fun ω ↦ (st ω).v₂) ∧
      (∀ i : Fin n₀, Measurable (fun ω ↦ (st ω).u₁ i)) ∧
      (∀ i : Fin n₀, Measurable (fun ω ↦ (st ω).u₂ i)) ∧
      (∀ k : Fin m, Measurable (fun ω ↦ (st ω).u k)) := by rfl

private lemma measurable_smul_hilbert {Ω W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {a : Ω → ℝ} {f : Ω → W} (ha : Measurable a) (hf : Measurable f) :
    Measurable (fun ω ↦ a ω • f ω) :=
  continuous_smul.measurable.comp (ha.prodMk hf)

private lemma measurable_add_hilbert {Ω W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {f g : Ω → W} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ f ω + g ω) :=
  continuous_add.measurable.comp (hf.prodMk hg)

private lemma measurable_sub_hilbert {Ω W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {f g : Ω → W} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ f ω - g ω) :=
  continuous_sub.measurable.comp (hf.prodMk hg)

private lemma measurable_penaltyStep {Ω W Ξ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    [MeasurableSpace Ξ] {n₀ b₀ m bc : ℕ} (τ β γ₁ γ₂ θ η : ℝ)
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    (hmg₁ : ∀ i, Measurable (fun p : W × Ξ ↦ gHat₁ i p.1 p.2))
    (hmg₂ : ∀ i, Measurable (fun p : W × Ξ ↦ gHat₂ i p.1 p.2))
    (hmgg₁ : ∀ i, Measurable (fun p : W × Ξ ↦ gradGHat₁ i p.1 p.2))
    (hmgg₂ : ∀ i, Measurable (fun p : W × Ξ ↦ gradGHat₂ i p.1 p.2))
    (hmh : ∀ k, Measurable (fun p : W × Ξ ↦ hHat k p.1 p.2))
    (hmgh : ∀ k, Measurable (fun p : W × Ξ ↦ gradHHat k p.1 p.2))
    {st : Ω → PenaltyIter W n₀ m} (hst : MeasurablePenaltyIter st) :
    MeasurablePenaltyIter (fun p : Ω × StepDraw n₀ b₀ m bc Ξ ↦
      penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat (st p.1) p.2) := by
  rcases measurablePenaltyIter_iff.mp hst with ⟨hw, hv₁, hv₂, hu₁, hu₂, hu⟩
  have hw_fst : Measurable (fun p : Ω × StepDraw n₀ b₀ m bc Ξ ↦ (st p.1).w) :=
    hw.comp measurable_fst
  have hv1_fst : Measurable (fun p : Ω × StepDraw n₀ b₀ m bc Ξ ↦ (st p.1).v₁) :=
    hv₁.comp measurable_fst
  have hv2_fst : Measurable (fun p : Ω × StepDraw n₀ b₀ m bc Ξ ↦ (st p.1).v₂) :=
    hv₂.comp measurable_fst
  have hwNext : Measurable (fun p : Ω × StepDraw n₀ b₀ m bc Ξ ↦
      (st p.1).w - η • ((st p.1).v₁ + (st p.1).v₂)) :=
    measurable_sub_hilbert hw_fst
      (measurable_smul_hilbert measurable_const (measurable_add_hilbert hv1_fst hv2_fst))
  have hξ : Measurable (fun p : Ω × StepDraw n₀ b₀ m bc Ξ ↦ p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hwξ : Measurable (fun p : Ω × StepDraw n₀ b₀ m bc Ξ ↦
      ((st p.1).w - η • ((st p.1).v₁ + (st p.1).v₂), p.2.2.2)) := hwNext.prodMk hξ
  have hBset : ∀ i : Fin n₀, MeasurableSet
      {p : Ω × StepDraw n₀ b₀ m bc Ξ | i ∈ p.2.1.1} := fun i ↦
    ((MeasurableSet.of_discrete : MeasurableSet {B : BatchSubsets n₀ b₀ | i ∈ B.1}).preimage
      measurable_fst).preimage measurable_snd
  have hBcset : ∀ k : Fin m, MeasurableSet
      {p : Ω × StepDraw n₀ b₀ m bc Ξ | k ∈ p.2.2.1.1} := fun k ↦
    ((MeasurableSet.of_discrete : MeasurableSet {Bc : BatchSubsets m bc | k ∈ Bc.1}).preimage
      measurable_fst).preimage (measurable_snd.comp measurable_snd)
  refine measurablePenaltyIter_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [penaltyStep_w] using hwNext
  · have hsum_rew : ∀ p : Ω × StepDraw n₀ b₀ m bc Ξ,
        (penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat
          (st p.1) p.2).v₁ =
        (1 - θ) • (st p.1).v₁ + θ • ((b₀ : ℝ)⁻¹ • ∑ i : Fin n₀,
          if i ∈ p.2.1.1 then
            (τ / (st p.1).u₁ i) • gradGHat₁ i ((st p.1).w - η • ((st p.1).v₁ + (st p.1).v₂))
              p.2.2.2 +
            (τ / (st p.1).u₂ i) • gradGHat₂ i ((st p.1).w - η • ((st p.1).v₁ + (st p.1).v₂))
              p.2.2.2
          else 0) := fun p ↦ by
      rw [penaltyStep_v1]
      congr 3
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    simp_rw [hsum_rew]
    refine measurable_add_hilbert (measurable_smul_hilbert measurable_const hv1_fst)
      (measurable_smul_hilbert measurable_const (measurable_smul_hilbert measurable_const ?_))
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    refine Measurable.ite (hBset i) ?_ measurable_const
    exact measurable_add_hilbert
      (measurable_smul_hilbert (measurable_const.div ((hu₁ i).comp measurable_fst))
        ((hmgg₁ i).comp hwξ))
      (measurable_smul_hilbert (measurable_const.div ((hu₂ i).comp measurable_fst))
        ((hmgg₂ i).comp hwξ))
  · have hsum_rew : ∀ p : Ω × StepDraw n₀ b₀ m bc Ξ,
        (penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat
          (st p.1) p.2).v₂ =
        (1 - θ) • (st p.1).v₂ + θ • ((bc : ℝ)⁻¹ • ∑ k : Fin m,
          if k ∈ p.2.2.1.1 then
            (β * max ((st p.1).u k) 0) •
              gradHHat k ((st p.1).w - η • ((st p.1).v₁ + (st p.1).v₂)) p.2.2.2
          else 0) := fun p ↦ by
      rw [penaltyStep_v2]
      congr 3
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
    simp_rw [hsum_rew]
    refine measurable_add_hilbert (measurable_smul_hilbert measurable_const hv2_fst)
      (measurable_smul_hilbert measurable_const (measurable_smul_hilbert measurable_const ?_))
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    refine Measurable.ite (hBcset k) ?_ measurable_const
    exact measurable_smul_hilbert
      (measurable_const.mul (((hu k).comp measurable_fst).max measurable_const))
      ((hmgh k).comp hwξ)
  · intro i
    simp_rw [penaltyStep_u1]
    exact Measurable.ite (hBset i)
      ((measurable_const.mul ((hu₁ i).comp measurable_fst)).add
        (measurable_const.mul ((hmg₁ i).comp hwξ)))
      ((hu₁ i).comp measurable_fst)
  · intro i
    simp_rw [penaltyStep_u2]
    exact Measurable.ite (hBset i)
      ((measurable_const.mul ((hu₂ i).comp measurable_fst)).add
        (measurable_const.mul ((hmg₂ i).comp hwξ)))
      ((hu₂ i).comp measurable_fst)
  · intro k
    simp_rw [penaltyStep_u]
    exact Measurable.ite (hBcset k)
      ((measurable_const.mul ((hu k).comp measurable_fst)).add
        (measurable_const.mul ((hmh k).comp hwξ)))
      ((hu k).comp measurable_fst)

universe u v

/-- Every horizon `t` of `penaltyRun` is fieldwise measurable whenever `init` and the stochastic
estimators are measurable. -/
theorem penaltyRun_measurablePenaltyIter {W : Type u} {Ω₀ Ξ : Type v} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    [MeasurableSpace Ω₀] [MeasurableSpace Ξ] {n₀ m : ℕ} (b₀ bc : ℕ) (τ β γ₁ γ₂ θ η : ℝ)
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    (hmg₁ : ∀ i, Measurable (fun p : W × Ξ ↦ gHat₁ i p.1 p.2))
    (hmg₂ : ∀ i, Measurable (fun p : W × Ξ ↦ gHat₂ i p.1 p.2))
    (hmgg₁ : ∀ i, Measurable (fun p : W × Ξ ↦ gradGHat₁ i p.1 p.2))
    (hmgg₂ : ∀ i, Measurable (fun p : W × Ξ ↦ gradGHat₂ i p.1 p.2))
    (hmh : ∀ k, Measurable (fun p : W × Ξ ↦ hHat k p.1 p.2))
    (hmgh : ∀ k, Measurable (fun p : W × Ξ ↦ gradHHat k p.1 p.2))
    {init : Ω₀ → PenaltyIter W n₀ m} (hinit : MeasurablePenaltyIter init) :
    ∀ t : ℕ, MeasurablePenaltyIter
      (penaltyRun (b₀ := b₀) (bc := bc)
        τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t)
  | 0 => by
      have h0 : penaltyRun (b₀ := b₀) (bc := bc)
          τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init 0 = init := by
        funext ω₀
        exact penaltyRun_zero τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init ω₀
      rw [h0]
      exact hinit
  | t + 1 => by
      have hs : penaltyRun (b₀ := b₀) (bc := bc)
            τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init (t + 1) =
          fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t × StepDraw n₀ b₀ m bc Ξ ↦
            penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat
              (penaltyRun (b₀ := b₀) (bc := bc)
                τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t p.1)
              p.2 := by
        funext ⟨hist, draw⟩
        exact penaltyRun_succ τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat
          init t hist draw
      change MeasurablePenaltyIter (penaltyRun (b₀ := b₀) (bc := bc)
        τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init (t + 1))
      rw [hs]
      exact measurable_penaltyStep τ β γ₁ γ₂ θ η hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh
        (penaltyRun_measurablePenaltyIter b₀ bc τ β γ₁ γ₂ θ η hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh
          hinit t)

end Measurability

end Papers.arxiv_2410_03955
