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

public import Papers.arxiv_2603_07831.Smoothing
public import Papers.arxiv_2603_07831.Algorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-`ε` Decay, Reduction Times, and Segment Coupling (`arXiv:2603.07831v1`)

Formalization of the first half of Section `4.2` (`\label{subsec:elda-convergence}`): continuity of
the lower-level objective `lowerObj`, fixed-`ε` specializations of Lemma `4.5` (`\label{lemma2}`),
energy monotonicity Eq. `(4.30)` (`\label{eq:phi_decay}`), adaptive `ε`-reduction times
`reductionTime`, segment lengths `segmentLength`, and the fixed-`ε` trajectory coupling theorem
`eldaSeq_segment_coupling`.

## Main declarations

* **Continuity & fixed-`ε` descent**: `continuous_lowerObj_of_hasRowwiseLipschitzJac`,
  `continuous_lowerObj_of_hasStackedLipschitzJac`, `lemma2_fixedEps_stacked`,
  `lemma2_fixedEps_stacked_of_isCoercive`, `lemma2_fixedEps_row`,
  `lemma2_fixedEps_row_of_isCoercive`.
* **Energy monotonicity Eq. `(4.30)`**: `eldaSeq_oneStep_smoothedObj_le`,
  `smoothedObj_add_half_antitone`, `lowerObj_eldaSeq_le_init`.
* **Reduction times & coupling**: `isReductionStep`, `nextReductionTime`, `le_nextReductionTime`,
  `nextReductionTime_spec`, `reductionTime`, `strictMono_reductionTime`, `segmentLength`,
  `sum_segmentLength_eq`, `eldaSeq_snd_succ_eq_ite`, `eldaSeq_segment_coupling`,
  `segment_first_reduction_gen`, `exists_nextReductionTime`, `isReductionStep_reductionTime`,
  `eldaSeq_snd_eq_at_reductionTime`, `eldaSeq_snd_eq_after_reductionTime`,
  `card_filter_isReductionStep_range`.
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

/-! ### 1. Continuity, Fixed-`ε` Descent, and Energy Monotonicity -/

section Continuity

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Continuity of `lowerObj f q` under `L`-smoothness of `f` and row-wise Jacobian regularity
of `q`. -/
theorem continuous_lowerObj_of_hasRowwiseLipschitzJac {d₁ : ℕ} {L_f L_q M : ℝ}
    {f : H → ℝ} {grad_f : H → H} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q) :
    Continuous (lowerObj f q) := by
  have hrow := (hasRowwiseLipschitzJac_iff.1 hq).2.2
  rw [show lowerObj f q = fun x ↦ f x + ∑ k : Fin d₁, ‖q x k‖ from
    funext fun x ↦ lowerObj_apply f q x]
  exact hf.continuous.add (continuous_iff_continuousAt.2 fun x ↦ tendsto_finset_sum' Finset.univ
    fun k _ ↦ (Differentiable.continuous fun z ↦ (hrow k).1 z).norm.continuousAt)

/-- Continuity of `lowerObj f q` under `L`-smoothness of `f` and stacked Jacobian regularity
of `q`. -/
theorem continuous_lowerObj_of_hasStackedLipschitzJac {d₁ : ℕ} {L_f L_q M : ℝ}
    {f : H → ℝ} {grad_f : H → H} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasStackedLipschitzJac L_q M q) :
    Continuous (lowerObj f q) :=
  continuous_lowerObj_of_hasRowwiseLipschitzJac hf hq.hasRowwiseLipschitzJac

end Continuity

section FixedEpsAndEnergy

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {d₁ : ℕ} {f : H → ℝ} {grad_f : H → H} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
  (α γStep : ℕ → ℝ) {αbar η₁ η₂ η₃ : ℝ} (γ : ℝ) {ρ σ : ℝ} (x₀ : H) {ε₀ : ℝ}

/-- Fixed-`ε` convergence and iteration-complexity specialization to `gradSmoothedReg q` under
stacked Jacobian regularity of `q`. -/
theorem lemma2_fixedEps_stacked {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasStackedLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x) (hαbar : 0 < αbar) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (hσ : σ = 0) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    Tendsto (fun t ↦ ‖grad_f (seq t).1 + gradSmoothedReg q ε₀ (seq t).1‖) atTop (𝓝 0) ∧
      ∀ {η : ℝ}, 0 < η → ∃ hex : ∃ t : ℕ,
          ‖grad_f (seq (t + 1)).1 + gradSmoothedReg q ε₀ (seq (t + 1)).1‖ < η,
        (@Nat.find _ (Classical.decPred _) hex : ℝ) ≤
          repairedConst (L_f + Real.sqrt d₁ * L_q + M ^ 2 / ε₀) αbar η₁ η₂ η₃ ρ ε₀ *
            (smoothedObj f q ε₀ x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2) / η ^ 2 := by
  have hs := hasLipschitzGrad_smoothedObj_stacked hf hq hε₀
  exact ⟨lemma2_grad_tendsto_zero α γStep γ x₀ hs hbound hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ,
    fun hη ↦ lemma2_min_iter_bound α γStep γ x₀ hs hbound hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ hη⟩

/-- Coercive finite-dimensional specialization of `lemma2_fixedEps_stacked`. -/
theorem lemma2_fixedEps_stacked_of_isCoercive [ProperSpace H] {L_f L_q M : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasStackedLipschitzJac L_q M q)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f q x : EReal)))
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (hσ : σ = 0) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    ∃ xStar : H, IsMinOn (lowerObj f q) Set.univ xStar ∧
      Tendsto (fun t ↦ ‖grad_f (seq t).1 + gradSmoothedReg q ε₀ (seq t).1‖) atTop (𝓝 0) ∧
      ∀ {η : ℝ}, 0 < η → ∃ hex : ∃ t : ℕ,
          ‖grad_f (seq (t + 1)).1 + gradSmoothedReg q ε₀ (seq (t + 1)).1‖ < η,
        (@Nat.find _ (Classical.decPred _) hex : ℝ) ≤
          repairedConst (L_f + Real.sqrt d₁ * L_q + M ^ 2 / ε₀) αbar η₁ η₂ η₃ ρ ε₀ *
            (smoothedObj f q ε₀ x₀ - lowerObj f q xStar + (d₁ : ℝ) * ε₀ / 2) / η ^ 2 := by
  obtain ⟨xStar, hmin⟩ := exists_isMinOn_of_continuous_of_isCoercive
    (continuous_lowerObj_of_hasStackedLipschitzJac hf hq) hcoer
  exact ⟨xStar, hmin, lemma2_fixedEps_stacked α γStep γ x₀ hf hq (fun x ↦ hmin (Set.mem_univ x))
    hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ⟩

/-- Fixed-`ε` convergence and iteration-complexity specialization to `gradSmoothedReg q` under
row-wise Jacobian regularity of `q`. -/
theorem lemma2_fixedEps_row {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x) (hαbar : 0 < αbar) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (hσ : σ = 0) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    Tendsto (fun t ↦ ‖grad_f (seq t).1 + gradSmoothedReg q ε₀ (seq t).1‖) atTop (𝓝 0) ∧
      ∀ {η : ℝ}, 0 < η → ∃ hex : ∃ t : ℕ,
          ‖grad_f (seq (t + 1)).1 + gradSmoothedReg q ε₀ (seq (t + 1)).1‖ < η,
        (@Nat.find _ (Classical.decPred _) hex : ℝ) ≤
          repairedConst (L_f + (d₁ : ℝ) * L_q + (d₁ : ℝ) * M ^ 2 / ε₀) αbar η₁ η₂ η₃ ρ ε₀ *
            (smoothedObj f q ε₀ x₀ - phiStar + (d₁ : ℝ) * ε₀ / 2) / η ^ 2 := by
  have hs := hasLipschitzGrad_smoothedObj_row hf hq hε₀
  exact ⟨lemma2_grad_tendsto_zero α γStep γ x₀ hs hbound hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ,
    fun hη ↦ lemma2_min_iter_bound α γStep γ x₀ hs hbound hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ hη⟩

/-- Coercive finite-dimensional specialization of `lemma2_fixedEps_row`. -/
theorem lemma2_fixedEps_row_of_isCoercive [ProperSpace H] {L_f L_q M : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (lowerObj f q x : EReal)))
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (hσ : σ = 0) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    ∃ xStar : H, IsMinOn (lowerObj f q) Set.univ xStar ∧
      Tendsto (fun t ↦ ‖grad_f (seq t).1 + gradSmoothedReg q ε₀ (seq t).1‖) atTop (𝓝 0) ∧
      ∀ {η : ℝ}, 0 < η → ∃ hex : ∃ t : ℕ,
          ‖grad_f (seq (t + 1)).1 + gradSmoothedReg q ε₀ (seq (t + 1)).1‖ < η,
        (@Nat.find _ (Classical.decPred _) hex : ℝ) ≤
          repairedConst (L_f + (d₁ : ℝ) * L_q + (d₁ : ℝ) * M ^ 2 / ε₀) αbar η₁ η₂ η₃ ρ ε₀ *
            (smoothedObj f q ε₀ x₀ - lowerObj f q xStar + (d₁ : ℝ) * ε₀ / 2) / η ^ 2 := by
  obtain ⟨xStar, hmin⟩ := exists_isMinOn_of_continuous_of_isCoercive
    (continuous_lowerObj_of_hasRowwiseLipschitzJac hf hq) hcoer
  exact ⟨xStar, hmin, lemma2_fixedEps_row α γStep γ x₀ hf hq (fun x ↦ hmin (Set.mem_univ x))
    hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε₀ hσ⟩

/-- One-step decrease of the smoothed objective at any step `t` along `eldaSeq`, including when
`σ > 0` and the smoothing parameter is updated adaptively. -/
theorem eldaSeq_oneStep_smoothedObj_le {L_f L_q M : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hαbar : 0 < αbar) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (t : ℕ) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    smoothedObj f q (seq t).2 (seq (t + 1)).1 ≤ smoothedObj f q (seq t).2 (seq t).1 := by
  classical
  dsimp only
  set seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  set x_t := (seq t).1; set ε_t := (seq t).2
  have hε_t := eldaSeq_snd_pos f grad_f q (gradSmoothedReg q) α γStep
    αbar η₁ η₂ η₃ γ ρ σ x₀ hε₀ hγ t
  have hsmooth := hasLipschitzGrad_smoothedObj_row hf hq hε_t
  rw [show (seq (t + 1)).1 = (eldaStep f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ
      t x_t ε_t).1 by simp [seq, x_t, ε_t], eldaStep_fst]
  set grad_phi : H → H := fun z ↦ grad_f z + gradSmoothedReg q ε_t z
  set u := eldaUpdateU grad_f (gradSmoothedReg q ε_t) (α t) (γStep t) x_t
  by_cases hu : uCond (smoothedObj f q ε_t) grad_phi η₁ η₂ x_t u
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hu h]
    linarith [(uCond_iff.1 hu).2, show 0 ≤ (η₂ / 2) * ‖u - x_t‖ ^ 2 by positivity]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hu]
    set v := x_t - (αbar * ρ ^ vLineSearchCount (smoothedObj f q ε_t) grad_phi
      αbar ρ η₃ ε_t x_t) • grad_phi x_t
    have hv := vCond_iff.1 (vLineSearchCount_spec
      (exists_lineSearch_vCond hsmooth hαbar hρ0 hρ1 hη₃ hε_t x_t)).1
    linarith [hv, show 0 ≤ (η₃ / ε_t) * ‖v - x_t‖ ^ 2 by positivity]

/-- Monotonicity (`Antitone`) of `t ↦ φ_{ε_t}(x_t) + d₁ ε_t / 2` along `eldaSeq`. -/
theorem smoothedObj_add_half_antitone {L_f L_q M : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hαbar : 0 < αbar) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    Antitone fun t : ℕ ↦ smoothedObj f q (seq t).2 (seq t).1 + (d₁ : ℝ) * (seq t).2 / 2 := by
  set seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have h1 := smoothedObj_add_half_mono f q (eldaSeq_snd_pos f grad_f q (gradSmoothedReg q) α γStep
      αbar η₁ η₂ η₃ γ ρ σ x₀ hε₀ hγ0 (t + 1))
    (eldaSeq_snd_antitone f grad_f q (gradSmoothedReg q) α γStep
      αbar η₁ η₂ η₃ γ ρ σ x₀ hε₀ hγ0.le hγ1 (Nat.le_succ t)) (seq (t + 1)).1
  have h2 := eldaSeq_oneStep_smoothedObj_le (η₁ := η₁) (σ := σ)
    α γStep γ x₀ hf hq hαbar hη₂ hη₃ hγ0 hρ0 hρ1 hε₀ t
  linarith

/-- Global upper bound on `lowerObj f q (seq t).1` along `eldaSeq`. -/
theorem lowerObj_eldaSeq_le_init {L_f L_q M : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hαbar : 0 < αbar) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε₀ : 0 < ε₀) (t : ℕ) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    lowerObj f q (seq t).1 ≤ smoothedObj f q ε₀ x₀ + (d₁ : ℝ) * ε₀ / 2 := by
  set seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  have h1 := lowerObj_le_smoothedObj_add f q (eldaSeq_snd_pos f grad_f q (gradSmoothedReg q)
    α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ hε₀ hγ0 t) (seq t).1
  have h2 := smoothedObj_add_half_antitone (η₁ := η₁) (σ := σ) α γStep γ x₀
    hf hq hαbar hη₂ hη₃ hγ0 hγ1 hρ0 hρ1 hε₀ (Nat.zero_le t)
  simp only [eldaSeq_zero] at h2; linarith

end FixedEpsAndEnergy

/-! ### 2. Reduction Times and Fixed-`ε` Segment Coupling -/

section ReductionTimes

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {d₁ : ℕ} (f : H → ℝ) (grad_f : H → H) (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
  (α γStep : ℕ → ℝ) (αbar η₁ η₂ η₃ γ ρ σ : ℝ) (x₀ : H) (ε₀ : ℝ)

/-- Reduction-step predicate at iteration `t`: the post-update gradient norm of `φ_{ε_t}` falls
strictly below `σ * γ * ε_t`. -/
def isReductionStep (t : ℕ) : Prop :=
  let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  ‖grad_f (seq (t + 1)).1 + gradSmoothedReg q (seq t).2 (seq (t + 1)).1‖ < σ * γ * (seq t).2

/-- Definitional unfolding of `isReductionStep`. -/
theorem isReductionStep_def (t : ℕ) :
    isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t =
      (‖grad_f (eldaSeq f grad_f q (gradSmoothedReg q)
            α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1 +
          gradSmoothedReg q
            (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2
            (eldaSeq f grad_f q (gradSmoothedReg q)
              α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1‖ <
        σ * γ * (eldaSeq f grad_f q (gradSmoothedReg q)
          α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2) := by
  unfold isReductionStep; rfl

/-- First reduction step at or after index `t₀`, defaulting to `t₀` if none exists. -/
noncomputable def nextReductionTime (t₀ : ℕ) : ℕ :=
  @dite ℕ (∃ k : ℕ, isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + k))
    (Classical.propDecidable _) (fun h ↦ t₀ + @Nat.find _ (Classical.decPred _) h) (fun _ ↦ t₀)

/-- Definitional unfolding of `nextReductionTime`. -/
theorem nextReductionTime_def (t₀ : ℕ) :
    nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t₀ =
      @dite ℕ (∃ k : ℕ, isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + k))
        (Classical.propDecidable _)
        (fun h ↦ t₀ + @Nat.find _ (Classical.decPred _) h) (fun _ ↦ t₀) := by
  unfold nextReductionTime; rfl

/-- `nextReductionTime` is always at least `t₀`. -/
theorem le_nextReductionTime (t₀ : ℕ) :
    t₀ ≤ nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t₀ := by
  rw [nextReductionTime_def]; split_ifs <;> omega

/-- Specification of `nextReductionTime` when a reduction step exists at or after `t₀`. -/
theorem nextReductionTime_spec {t₀ : ℕ}
    (hex : ∃ k : ℕ, isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + k)) :
    isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
        (nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t₀) ∧
      ∀ j : ℕ, j < nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t₀ - t₀ →
        ¬ isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + j) := by
  rw [nextReductionTime_def, dite_eq_left hex]
  refine ⟨@Nat.find_spec _ (Classical.decPred _) hex, fun j hj ↦ ?_⟩
  rw [Nat.add_sub_cancel_left] at hj; exact @Nat.find_min _ (Classical.decPred _) hex j hj

/-- Sequence of consecutive `ε`-reduction times `t_0 < t_1 < ⋯` (0-indexed). -/
noncomputable def reductionTime : ℕ → ℕ :=
  Nat.rec (nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ 0)
    (fun _ prev ↦ nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (prev + 1))

/-- Definitional unfolding of `reductionTime`. -/
theorem reductionTime_def :
    reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ =
      Nat.rec (nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ 0)
        (fun _ prev ↦ nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
          (prev + 1)) := by
  unfold reductionTime; rfl

/-- Base case of `reductionTime`. -/
@[simp, grind =]
theorem reductionTime_zero :
    reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ 0 =
      nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ 0 := by
  unfold reductionTime; rfl

/-- Step case of `reductionTime`. -/
@[simp, grind =]
theorem reductionTime_succ (l : ℕ) :
    reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (l + 1) =
      nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
        (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l + 1) := by
  unfold reductionTime; rfl

/-- `reductionTime` is strictly increasing. -/
theorem strictMono_reductionTime :
    StrictMono (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀) :=
  strictMono_nat_of_lt_succ fun l ↦ by
    rw [reductionTime_succ]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ _)

/-- Length of the `l`th fixed-`ε` segment ending at `reductionTime l`. -/
noncomputable def segmentLength : ℕ → ℕ
  | 0 => reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ 0 + 1
  | l + 1 =>
    reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (l + 1) -
      reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l

/-- Base case of `segmentLength`. -/
@[simp, grind =]
theorem segmentLength_zero :
    segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ 0 =
      reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ 0 + 1 := by
  unfold segmentLength; rfl

/-- Step case of `segmentLength`. -/
@[simp, grind =]
theorem segmentLength_succ (l : ℕ) :
    segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (l + 1) =
      reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (l + 1) -
        reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l := by
  unfold segmentLength; rfl

/-- Cumulative sum of `segmentLength` over `Finset.range n` equals `reductionTime (n - 1) + 1`. -/
theorem sum_segmentLength_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ l ∈ Finset.range n, segmentLength f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l =
      reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (n - 1) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [Finset.sum_range_succ, ih (by omega), segmentLength_succ]
      simp only [Nat.add_sub_cancel]
      have hle : reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ m ≤
          reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (m + 1) :=
        (strictMono_reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
          (Nat.lt_succ_self m)).le
      omega

end ReductionTimes

section SegmentCoupling

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {d₁ : ℕ} {f : H → ℝ} {grad_f : H → H} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
  {α γStep : ℕ → ℝ} {αbar η₁ η₂ η₃ γ ρ σ : ℝ} {x₀ : H} {ε₀ : ℝ}

/-- Characterization of `isReductionStep`. -/
@[simp, grind =]
theorem isReductionStep_iff {t : ℕ} :
    isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t ↔
      ‖grad_f (eldaSeq f grad_f q (gradSmoothedReg q)
            α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1 +
          gradSmoothedReg q
            (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2
            (eldaSeq f grad_f q (gradSmoothedReg q)
              α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1‖ <
        σ * γ *
          (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2 := by
  unfold isReductionStep; rfl

/-- Update law of the smoothing parameter `ε_{t+1}` along `eldaSeq` in terms of
`isReductionStep t`. -/
theorem eldaSeq_snd_succ_eq_ite (t : ℕ) :
    (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).2 =
      @ite ℝ (isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t)
        (Classical.propDecidable _)
        (γ * (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2)
        (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2 := by
  classical
  rw [eldaSeq_succ, eldaStep_snd]
  have hfst : (eldaStep f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ t
      (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).1
      (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t).2).1 =
      (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t + 1)).1 := by
    rw [eldaSeq_succ]
  simp only [isReductionStep_iff, hfst]

end SegmentCoupling

section SegmentCouplingTheorems

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {d₁ : ℕ} {f : H → ℝ} {grad_f : H → H} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
  (α γStep : ℕ → ℝ) {αbar η₁ η₂ η₃ : ℝ} (γ : ℝ) {ρ σ : ℝ} (x₀ : H) {ε₀ : ℝ}

/-- Fixed-`ε` segment coupling: while no reduction occurs at `t₀ + j` for `j < k`, `eldaSeq`
keeps `ε` equal to `(seq t₀).2`, matches the `σ = 0` trajectory started at
`((seq t₀).1, (seq t₀).2)` through `k`, and matches its `x`-component at `k + 1`. -/
theorem eldaSeq_segment_coupling (t₀ k : ℕ)
    (hno : ∀ j : ℕ, j < k →
      ¬ isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + j)) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    let seq0 := eldaSeq f grad_f q (gradSmoothedReg q) (fun i ↦ α (t₀ + i))
      (fun i ↦ γStep (t₀ + i)) αbar η₁ η₂ η₃ γ ρ 0 (seq t₀).1 (seq t₀).2
    (seq (t₀ + k)).1 = (seq0 k).1 ∧ (seq (t₀ + k)).2 = (seq t₀).2 ∧
      (seq (t₀ + (k + 1))).1 = (seq0 (k + 1)).1 := by
  classical
  set seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  set seq0 := eldaSeq f grad_f q (gradSmoothedReg q) (fun i ↦ α (t₀ + i))
    (fun i ↦ γStep (t₀ + i)) αbar η₁ η₂ η₃ γ ρ 0 (seq t₀).1 (seq t₀).2
  have hstep : ∀ j : ℕ, (seq (t₀ + j)).1 = (seq0 j).1 → (seq (t₀ + j)).2 = (seq t₀).2 →
      (seq (t₀ + (j + 1))).1 = (seq0 (j + 1)).1 := fun j h1 h2 ↦ by
    dsimp only [seq, seq0] at h1 h2 ⊢
    rw [show t₀ + (j + 1) = (t₀ + j) + 1 by omega, eldaSeq_succ, eldaStep_fst,
      eldaSeq_succ, eldaStep_fst, h1, h2,
      eldaSeq_snd_eq_of_sigma_zero f grad_f q (gradSmoothedReg q)
        (fun i ↦ α (t₀ + i)) (fun i ↦ γStep (t₀ + i)) αbar η₁ η₂ η₃ γ ρ 0
        (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t₀).1
        (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t₀).2 rfl j]
  have hpair : ∀ m : ℕ, (∀ j : ℕ, j < m →
      ¬ isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + j)) →
      (seq (t₀ + m)).1 = (seq0 m).1 ∧ (seq (t₀ + m)).2 = (seq t₀).2 := fun m ↦ by
    induction m with
    | zero => intro _; simp [seq0]
    | succ m ih =>
      intro hm; obtain ⟨ih1, ih2⟩ := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
      refine ⟨hstep m ih1 ih2, ?_⟩
      dsimp only [seq] at ih2 ⊢
      rw [show t₀ + (m + 1) = (t₀ + m) + 1 by omega, eldaSeq_snd_succ_eq_ite,
        ite_eq_right_iff.2 fun h ↦ absurd h (hm m (Nat.lt_succ_self m)), ih2]
  obtain ⟨hk1, hk2⟩ := hpair k hno
  exact ⟨hk1, hk2, hstep k hk1 hk2⟩

/-- General segment bound and existence of a next reduction step from `t₀` given any Lipschitz
gradient bound `L_fn ε_s` for `smoothedObj f q ε_s`. -/
theorem segment_first_reduction_gen {L_fn : ℝ → ℝ} {phiStar : ℝ}
    (hsmooth : ∀ {ε_s : ℝ}, 0 < ε_s → TauCeti.HasLipschitzGrad (L_fn ε_s) (smoothedObj f q ε_s)
      (fun x ↦ grad_f x + gradSmoothedReg q ε_s x))
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x) (hαbar : 0 < αbar) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) (t₀ : ℕ) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    let nt := nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ t₀
    ∃ _hex : ∃ k : ℕ, isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + k),
      (seq nt).2 = (seq t₀).2 ∧ ((nt - t₀ : ℕ) : ℝ) ≤
        repairedConst (L_fn (seq t₀).2) αbar η₁ η₂ η₃ ρ (seq t₀).2 *
          (smoothedObj f q (seq t₀).2 (seq t₀).1 - phiStar + (d₁ : ℝ) * (seq t₀).2 / 2) /
          (σ * γ * (seq t₀).2) ^ 2 := by
  classical
  set seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  have hε_start := eldaSeq_snd_pos f grad_f q (gradSmoothedReg q) α γStep
    αbar η₁ η₂ η₃ γ ρ σ x₀ hε₀ hγ t₀
  obtain ⟨hex0, hbd0⟩ := lemma2_min_iter_bound (fun i ↦ α (t₀ + i)) (fun i ↦ γStep (t₀ + i))
    γ (seq t₀).1 (hsmooth hε_start) hbound hαbar hη₁ hη₂ hη₃ hρ0 hρ1 hε_start rfl
    (by positivity : 0 < σ * γ * (seq t₀).2)
  set τ₀ := @Nat.find _ (Classical.decPred _) hex0
  have hno_lt : ∀ j : ℕ, j < τ₀ →
      ¬ isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + j) := fun j hj ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      obtain ⟨_, h2, h3⟩ := eldaSeq_segment_coupling α γStep γ x₀ t₀ j
        fun m hm ↦ ih m hm (hm.trans hj)
      rw [isReductionStep_iff, show t₀ + j + 1 = t₀ + (j + 1) by omega, h2, h3]
      exact @Nat.find_min _ (Classical.decPred _) hex0 j hj
  obtain ⟨_, hε_at, h3_at⟩ := eldaSeq_segment_coupling α γStep γ x₀ t₀ τ₀ hno_lt
  have hred_τ : isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + τ₀) := by
    rw [isReductionStep_iff, show t₀ + τ₀ + 1 = t₀ + (τ₀ + 1) by omega, hε_at, h3_at]
    exact @Nat.find_spec _ (Classical.decPred _) hex0
  have hex : ∃ k : ℕ, isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + k) :=
    ⟨τ₀, hred_τ⟩
  have hfind_eq : @Nat.find _ (Classical.decPred _) hex = τ₀ :=
    le_antisymm (Nat.find_le hred_τ) ((Nat.le_find_iff hex τ₀).2 hno_lt)
  refine ⟨hex, ?_, ?_⟩
  · rw [nextReductionTime_def, dite_eq_left hex, hfind_eq]; exact hε_at
  · rw [nextReductionTime_def, dite_eq_left hex, Nat.add_sub_cancel_left, hfind_eq]; exact hbd0

/-- Existence of a subsequent reduction step starting from any time `t₀`. -/
theorem exists_nextReductionTime {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x)
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hε₀ : 0 < ε₀) (t₀ : ℕ) :
    ∃ k : ℕ, isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (t₀ + k) :=
  (segment_first_reduction_gen α γStep γ x₀ (fun hε ↦ hasLipschitzGrad_smoothedObj_row hf hq hε)
    hbound hαbar hη₁ hη₂ hη₃ hγ hρ0 hρ1 hσ hε₀ t₀).1

/-- Every `reductionTime l` is an actual reduction step. -/
theorem isReductionStep_reductionTime {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x)
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hε₀ : 0 < ε₀) (l : ℕ) :
    isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
      (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l) := by
  cases l with
  | zero =>
    rw [reductionTime_zero]
    exact (nextReductionTime_spec f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
      (exists_nextReductionTime α γStep γ x₀ hf hq hbound
        hαbar hη₁ hη₂ hη₃ hγ hρ0 hρ1 hσ hε₀ 0)).1
  | succ l =>
    rw [reductionTime_succ]
    exact (nextReductionTime_spec f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
      (exists_nextReductionTime α γStep γ x₀ hf hq hbound
        hαbar hη₁ hη₂ hη₃ hγ hρ0 hρ1 hσ hε₀ _)).1

private theorem eldaSeq_snd_reductionTimes {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x)
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hε₀ : 0 < ε₀) (l : ℕ) :
    let seq := eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
    let t_l := reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l
    (seq t_l).2 = ε₀ * γ ^ l ∧ (seq (t_l + 1)).2 = ε₀ * γ ^ (l + 1) := by
  classical
  have hsnd := fun t₀ ↦ (segment_first_reduction_gen α γStep γ x₀
    (fun hε ↦ hasLipschitzGrad_smoothedObj_row hf hq hε) hbound
    hαbar hη₁ hη₂ hη₃ hγ hρ0 hρ1 hσ hε₀ t₀).2.1
  have hred := isReductionStep_reductionTime α γStep γ x₀ hf hq hbound
    hαbar hη₁ hη₂ hη₃ hγ hρ0 hρ1 hσ hε₀
  induction l with
  | zero =>
    have h1 := hsnd 0; simp only [eldaSeq_zero] at h1
    have h2 := eldaSeq_snd_succ_eq_ite (f := f) (grad_f := grad_f) (q := q)
      (α := α) (γStep := γStep) (αbar := αbar) (η₁ := η₁) (η₂ := η₂) (η₃ := η₃)
      (γ := γ) (ρ := ρ) (σ := σ) (x₀ := x₀) (ε₀ := ε₀)
      (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ 0)
    rw [ite_eq_left_iff.2 fun h ↦ absurd (hred 0) h, reductionTime_zero, h1] at h2
    exact ⟨by simpa [reductionTime_zero] using h1, by rw [reductionTime_zero, h2, pow_one]; ring⟩
  | succ l ih =>
    have h1 := hsnd (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l + 1)
    rw [← reductionTime_succ, ih.2] at h1
    have h2 := eldaSeq_snd_succ_eq_ite (f := f) (grad_f := grad_f) (q := q)
      (α := α) (γStep := γStep) (αbar := αbar) (η₁ := η₁) (η₂ := η₂) (η₃ := η₃)
      (γ := γ) (ρ := ρ) (σ := σ) (x₀ := x₀) (ε₀ := ε₀)
      (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (l + 1))
    rw [ite_eq_left_iff.2 fun h ↦ absurd (hred (l + 1)) h, h1] at h2
    exact ⟨h1, by rw [h2, pow_succ]; ring⟩

/-- Value of `ε_t` at the `l`th reduction time: `(seq (reductionTime l)).2 = ε₀ * γ ^ l`. -/
theorem eldaSeq_snd_eq_at_reductionTime {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x)
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hε₀ : 0 < ε₀) (l : ℕ) :
    (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
      (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l)).2 = ε₀ * γ ^ l :=
  (eldaSeq_snd_reductionTimes α γStep γ x₀ hf hq hbound
    hαbar hη₁ hη₂ hη₃ hγ hρ0 hρ1 hσ hε₀ l).1

/-- Value of `ε_{t+1}` immediately after `reductionTime l`:
`(seq (reductionTime l + 1)).2 = ε₀ * γ ^ (l + 1)`. -/
theorem eldaSeq_snd_eq_after_reductionTime {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x)
    (hαbar : 0 < αbar) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃)
    (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hε₀ : 0 < ε₀) (l : ℕ) :
    (eldaSeq f grad_f q (gradSmoothedReg q) α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
      (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ l + 1)).2 =
      ε₀ * γ ^ (l + 1) :=
  (eldaSeq_snd_reductionTimes α γStep γ x₀ hf hq hbound
    hαbar hη₁ hη₂ hη₃ hγ hρ0 hρ1 hσ hε₀ l).2

/-- Exact cardinality of reduction steps in `[0, reductionTime (n - 1)]`: there are `n` reductions
when `1 ≤ n`. -/
theorem card_filter_isReductionStep_range {L_f L_q M phiStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    (hbound : ∀ x : H, phiStar ≤ lowerObj f q x) (hαbar : 0 < αbar) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hσ : 0 < σ) (hε₀ : 0 < ε₀) {n : ℕ} (hn : 1 ≤ n) :
    (@Finset.filter ℕ (isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀)
      (Classical.decPred _) (Finset.range
        (reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (n - 1) + 1))).card = n := by
  classical
  set p := isReductionStep f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  set r := reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
  have hstep : ∀ m : ℕ, (@Finset.filter ℕ p (Classical.decPred _)
      (Finset.range (r m + 1))).card = m + 1 := fun m ↦ by
    induction m with
    | zero =>
      have hspec := nextReductionTime_spec f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
        (exists_nextReductionTime α γStep γ x₀ hf hq hbound
          hαbar hη₁ hη₂ hη₃ hγ hρ0 hρ1 hσ hε₀ 0)
      have hr0 : r 0 = nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ 0 :=
        reductionTime_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have hset : @Finset.filter ℕ p (Classical.decPred _) (Finset.range (r 0 + 1)) = {r 0} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        refine ⟨fun ⟨ht, hp⟩ ↦ ?_, ?_⟩
        · by_contra hne
          exact absurd hp (Nat.zero_add t ▸ hspec.2 t (by rw [← hr0]; omega))
        · rintro rfl
          exact ⟨Nat.lt_succ_self _, by dsimp only [p]; rw [hr0]; exact hspec.1⟩
      rw [hset, Finset.card_singleton]
    | succ m ih =>
      have hspec := nextReductionTime_spec f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
        (exists_nextReductionTime α γStep γ x₀ hf hq hbound
          hαbar hη₁ hη₂ hη₃ hγ hρ0 hρ1 hσ hε₀ (r m + 1))
      have hrsucc : r (m + 1) =
          nextReductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀ (r m + 1) :=
        reductionTime_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m
      have hlt_r : r m < r (m + 1) :=
        strictMono_reductionTime f grad_f q α γStep αbar η₁ η₂ η₃ γ ρ σ x₀ ε₀
          (Nat.lt_succ_self m)
      have hset : @Finset.filter ℕ p (Classical.decPred _) (Finset.range (r (m + 1) + 1)) =
          insert (r (m + 1))
            (@Finset.filter ℕ p (Classical.decPred _) (Finset.range (r m + 1))) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        refine ⟨fun ⟨ht, hp⟩ ↦ ?_, ?_⟩
        · by_cases heq : t = r (m + 1)
          · exact Or.inl heq
          · refine Or.inr ⟨?_, hp⟩
            by_contra! hge
            have hj := hspec.2 (t - (r m + 1)) (by rw [← hrsucc]; omega)
            rw [show r m + 1 + (t - (r m + 1)) = t by omega] at hj; exact hj hp
        · rintro (rfl | ⟨ht, hp⟩)
          · exact ⟨Nat.lt_succ_self _, by dsimp only [p]; rw [hrsucc]; exact hspec.1⟩
          · exact ⟨by omega, hp⟩
      rw [hset, Finset.card_insert_of_notMem (fun h ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at h; omega), ih]
  have h := hstep (n - 1); rwa [Nat.sub_add_cancel hn] at h

end SegmentCouplingTheorems

end Papers.arxiv_2603_07831
