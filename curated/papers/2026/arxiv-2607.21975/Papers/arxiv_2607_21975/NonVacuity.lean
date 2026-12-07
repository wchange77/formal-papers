module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Wang, Chengchang Liu, John C. S. Lui,
   "On the Convergence of Stochastic Low-Rank Adaptation", arXiv:2607.21975 (v1),
   https://arxiv.org/abs/2607.21975v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21975.Deterministic
public import Papers.arxiv_2607_21975.NsgdmConvergence
public import Papers.arxiv_2607_21975.StormConvergence

/-!
# Joint Intended-Domain Non-Vacuity Witness for LoRA Optimization Theorems

Concrete non-degenerate `2 × 2` matrix quadratic objective `f(W) = (1 / 2) ‖W‖_F^2`, symmetric
Rademacher stochastic gradient oracle `∇ F(W; ξ) = W + (±1) E_{0,0}`, and rank-`1` initialization
`V₀ = [E_{0,0}; E_{0,0}]` satisfying every hypothesis of Theorems 3.1 (`loraGd_exists_stationary`),
4.5 (`nsgdm_convergence`), and 5.2 (`storm_convergence`) simultaneously with `V₀ ≠ 0`,
`B₀ A₀ ≠ 0`, and `∇ J(V₀) ≠ 0`, proved under standard Lean axioms.

## Main declarations

* `witnessLoss`, `witnessGradF`, `witnessMeasure`, `witnessGradStoch`, `witnessV0`: concrete
  non-degenerate `2 × 2` rank-`1` LoRA optimization instance.
* `joint_nonvacuity_matrix_quadratic`: joint satisfaction of smoothness, lower boundedness,
  unbiasedness, finite variance, mean-square smoothness, non-degeneracy (`V₀ ≠ 0`,
  `B₀ A₀ ≠ 0`, `∇ J(V₀) ≠ 0`), and all three convergence guarantees (`loraGd_exists_stationary`,
  `nsgdm_convergence`, `storm_convergence`).

## Source correspondence

Joint non-vacuity verification for Theorems `\ref{thm:deterministic}`, `\ref{thm:stochastic}`,
and `\ref{thm:variance-reduced}` in `main.tex`
(`arXiv:2607.21975v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2607_21975

/-- Entrywise product `MeasurableSpace` structure on real matrices. -/
local instance instNonVacMeasurableSpaceMatrix {p q : Type*} :
    MeasurableSpace (Matrix p q ℝ) :=
  (inferInstance : MeasurableSpace (p → q → ℝ))

section NonVacuity

/-- Concrete `2 × 2` matrix quadratic objective `f(W) = (1 / 2) ‖W‖_F^2`. -/
def witnessLoss (W : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖W‖ ^ 2

/-- Gradient field `∇ f(W) = W` of `witnessLoss`. -/
def witnessGradF (W : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  W

/-- Symmetric Rademacher probability measure on `Bool` (`1/2` on `true`, `1/2` on `false`). -/
def witnessMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Unbiased, unit-variance, `1`-mean-square-smooth stochastic gradient oracle
`∇ F(W; ξ) = W + (±1) E_{0,0}`. -/
def witnessGradStoch (W : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  W + (if ξ then (1 : ℝ) else (-1 : ℝ)) • Matrix.single 0 0 1

/-- Non-degenerate rank-`1` initialization
`V₀ = [E_{0,0}; E_{0,0}] : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ`. -/
def witnessV0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ :=
  Matrix.fromRows (Matrix.single 0 0 1) (Matrix.single 0 0 1)

instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure where
  measure_univ := by
    simp only [witnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private lemma integral_witnessMeasure (g : Bool → ℝ) :
    ∫ ξ, g ξ ∂witnessMeasure = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have hf_fin : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have hg_fin : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have hf : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
  have hg : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
  rw [witnessMeasure, integral_add_measure hf hg, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

private lemma norm_single_zero_zero_one :
    ‖(Matrix.single 0 0 (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  have hsq : ‖(Matrix.single 0 0 (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (Matrix.single 0 0 (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ)]

/-- Concrete non-vacuity theorem: `witnessLoss`, `witnessGradF`, `witnessGradStoch`,
`witnessMeasure`, and `witnessV0` satisfy every assumption of Theorems 3.1
(`loraGd_exists_stationary`), 4.5 (`nsgdm_convergence`), and 5.2 (`storm_convergence`)
simultaneously, with non-zero initial factors `V₀ ≠ 0`, non-zero initial product `B₀ A₀ ≠ 0`, and
non-zero initial factor gradient `∇ J(V₀) ≠ 0`. -/
theorem joint_nonvacuity_matrix_quadratic {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    TauCeti.HasLipschitzGrad 1 witnessLoss witnessGradF ∧
      (∀ W, (0 : ℝ) ≤ witnessLoss W) ∧
      (∀ W, ∫ ξ, witnessGradStoch W ξ ∂witnessMeasure = witnessGradF W) ∧
      (∀ W, ∫ ξ, ‖witnessGradStoch W ξ - witnessGradF W‖ ^ 2 ∂witnessMeasure ≤ 1 ^ 2) ∧
      (∀ W W',
        ∫ ξ, ‖witnessGradStoch W ξ - witnessGradStoch W' ξ‖ ^ 2 ∂witnessMeasure ≤
          1 ^ 2 * ‖W - W'‖ ^ 2) ∧
      witnessV0 ≠ 0 ∧
      loraProduct witnessV0 ≠ 0 ∧
      loraGrad witnessGradF witnessV0 ≠ 0 ∧
      (let T₁ := loraGdComplexity 1 (loraObj witnessLoss witnessV0 - 0) ‖witnessV0‖ ε
       1 ≤ T₁ ∧ ∃ t < T₁, IsFirstOrderStationary witnessGradF ε
         (loraGdIterate 1 witnessGradF witnessV0 t)) ∧
      (let T₂ := nsgdmComplexity 1 (loraObj witnessLoss witnessV0 - 0) ‖witnessV0‖
         ‖witnessGradF 0‖ 1 ε
       1 ≤ T₂ ∧ ∀ [NeZero T₂],
         ∫ p, ‖loraGrad witnessGradF (nsgdmIterate witnessGradStoch witnessV0 T₂ p.2 p.1)‖
           ∂uniformIterateMeasure witnessMeasure T₂ ≤ ε) ∧
      (let T₃ := stormComplexity 1 (loraObj witnessLoss witnessV0 - 0) ‖witnessV0‖
         ‖witnessGradF 0‖ 1 ε
       1 ≤ T₃ ∧ ∀ [NeZero T₃],
         ∫ p, ‖loraGrad witnessGradF (stormIterate witnessGradStoch witnessV0 T₃ p.2 p.1)‖
           ∂uniformIterateMeasure witnessMeasure T₃ ≤ ε) := by
  have hloss_eq : witnessLoss = fun x : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖x‖ ^ 2 / 2 := by
    ext W
    simp [witnessLoss, div_eq_inv_mul]
  have hgrad_eq : witnessGradF = id := rfl
  have hsmooth : TauCeti.HasLipschitzGrad 1 witnessLoss witnessGradF := by
    rw [hloss_eq, hgrad_eq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hlb : ∀ W, (0 : ℝ) ≤ witnessLoss W := fun W ↦ by
    unfold witnessLoss
    positivity
  have hMeas : Measurable (Function.uncurry witnessGradStoch) := by
    have htrue : Measurable (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ witnessGradStoch W true) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ by
        have hij : Measurable (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ W i j) :=
          (measurable_pi_apply j).comp (measurable_pi_apply i)
        simp only [witnessGradStoch, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte,
          one_mul]
        exact hij.add measurable_const
    have hfalse : Measurable (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ witnessGradStoch W false) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ by
        have hij : Measurable (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ W i j) :=
          (measurable_pi_apply j).comp (measurable_pi_apply i)
        simp only [witnessGradStoch, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Bool.false_eq_true, ↓reduceIte]
        exact hij.add measurable_const
    have heq : Function.uncurry witnessGradStoch =
        fun q : Matrix (Fin 2) (Fin 2) ℝ × Bool ↦
          if q.2 then witnessGradStoch q.1 true else witnessGradStoch q.1 false := by
      ext ⟨W, b⟩ i j
      cases b <;> rfl
    rw [heq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      (htrue.comp measurable_fst) (hfalse.comp measurable_fst)
  have hInt : ∀ W, Integrable (witnessGradStoch W) witnessMeasure := fun _ ↦
    Integrable.of_finite
  have hUnb : ∀ W, ∫ ξ, witnessGradStoch W ξ ∂witnessMeasure = witnessGradF W := by
    intro W
    ext i j
    have hEntry : ∫ ξ, witnessGradStoch W ξ i j ∂witnessMeasure = witnessGradF W i j := by
      rw [integral_witnessMeasure]
      simp only [witnessGradStoch, witnessGradF, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
      ring
    have hL : Integrable (fun ξ ↦ frobDualCLM (Matrix.single i j (1 : ℝ)) (witnessGradStoch W ξ))
        witnessMeasure :=
      (frobDualCLM (Matrix.single i j (1 : ℝ))).integrable_comp (hInt W)
    have hcomm : ∫ ξ, witnessGradStoch W ξ i j ∂witnessMeasure =
        (∫ ξ, witnessGradStoch W ξ ∂witnessMeasure) i j := by
      have h1 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
          frobDualCLM (Matrix.single i j (1 : ℝ)) M = M i j := by
        intro M
        simp only [frobDualCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hb; exact absurd (Finset.mem_univ j) hb
        · intro a _ ha; simp [ha.symm]
        · intro ha; exact absurd (Finset.mem_univ i) ha
      calc
        ∫ ξ, witnessGradStoch W ξ i j ∂witnessMeasure
          = ∫ ξ, frobDualCLM (Matrix.single i j (1 : ℝ)) (witnessGradStoch W ξ) ∂witnessMeasure :=
            integral_congr_ae (ae_of_all _ fun ξ ↦ (h1 _).symm)
        _ = frobDualCLM (Matrix.single i j (1 : ℝ)) (∫ ξ, witnessGradStoch W ξ ∂witnessMeasure) :=
            (frobDualCLM (Matrix.single i j (1 : ℝ))).integral_comp_comm (hInt W)
        _ = (∫ ξ, witnessGradStoch W ξ ∂witnessMeasure) i j := h1 _
    rw [← hcomm, hEntry]
  have hIntVar : ∀ W, Integrable (fun ξ ↦ ‖witnessGradStoch W ξ - witnessGradF W‖ ^ 2)
      witnessMeasure := fun _ ↦ Integrable.of_finite
  have hVar : ∀ W,
      ∫ ξ, ‖witnessGradStoch W ξ - witnessGradF W‖ ^ 2 ∂witnessMeasure ≤ 1 ^ 2 := by
    intro W
    rw [integral_witnessMeasure]
    have htrue : ‖witnessGradStoch W true - witnessGradF W‖ = 1 := by
      simp [witnessGradStoch, witnessGradF, norm_single_zero_zero_one]
    have hfalse : ‖witnessGradStoch W false - witnessGradF W‖ = 1 := by
      simp [witnessGradStoch, witnessGradF, norm_single_zero_zero_one]
    rw [htrue, hfalse]
    norm_num
  have hIntMss : ∀ W W', Integrable (fun ξ ↦ ‖witnessGradStoch W ξ - witnessGradStoch W' ξ‖ ^ 2)
      witnessMeasure := fun _ _ ↦ Integrable.of_finite
  have hMss : ∀ W W',
      ∫ ξ, ‖witnessGradStoch W ξ - witnessGradStoch W' ξ‖ ^ 2 ∂witnessMeasure ≤
        1 ^ 2 * ‖W - W'‖ ^ 2 := by
    intro W W'
    rw [integral_witnessMeasure]
    have hdiff : ∀ ξ, witnessGradStoch W ξ - witnessGradStoch W' ξ = W - W' := by
      intro ξ
      simp [witnessGradStoch]
    simp_rw [hdiff]
    linarith
  have hV0_ne : witnessV0 ≠ 0 := by
    intro h0
    have h1 : witnessV0 (Sum.inl 0) 0 = 0 := by rw [h0]; rfl
    simp [witnessV0] at h1
  have hprod_ne : loraProduct witnessV0 ≠ 0 := by
    intro h0
    have h1 : loraProduct witnessV0 0 0 = 0 := by rw [h0]; rfl
    simp [loraProduct_def, witnessV0, Matrix.mul_apply] at h1
  have hgrad_ne : loraGrad witnessGradF witnessV0 ≠ 0 := by
    intro h0
    have h1 : loraGrad witnessGradF witnessV0 (Sum.inl 0) 0 = 0 := by rw [h0]; rfl
    simp [loraGrad_def, witnessGradF, loraProduct_def, witnessV0, Matrix.mul_apply] at h1
  have hf_fderiv : ∀ W, HasFDerivAt witnessLoss (frobDualCLM (witnessGradF W)) W := by
    intro W
    have hf1_o := (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix (Fin 2) (Fin 2) ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ witnessLoss
      (innerSL ℝ (witnessGradF W)) W).1 (hsmooth.hasFDerivAt W)
    refine hasFDerivAt_iff_isLittleO.2 ?_
    exact hf1_o.congr_left fun _ ↦ by congr 1
  refine ⟨hsmooth, hlb, hUnb, hVar, hMss, hV0_ne, hprod_ne, hgrad_ne, ?_, ?_, ?_⟩
  · exact loraGd_exists_stationary hsmooth le_rfl hlb witnessV0 hε0 hε1
  · exact nsgdm_convergence witnessMeasure zero_le_one hsmooth hlb hMeas hInt hUnb hIntVar hVar
      witnessV0 hε0 hε1
  · obtain ⟨hT3, _, hconv3⟩ := storm_convergence witnessMeasure zero_le_one zero_le_one hf_fderiv
      hlb hMeas hInt hUnb hIntVar hVar hIntMss hMss witnessV0 hε0 hε1
    exact ⟨hT3, hconv3⟩

end NonVacuity

end Papers.arxiv_2607_21975

end
