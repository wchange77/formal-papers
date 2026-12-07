module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangzu Peng, Uday Kiran Reddy Tadipatri,
   Ziqing Xu, Eric Eaton, René Vidal, "Recovery Guarantees for Continual Learning of Dependent
   Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights", arXiv:2604.17578
   (v1), https://arxiv.org/abs/2604.17578. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2604_17578.Defs

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Worked Examples, Remarks, and Standing-Assumptions Non-Vacuity Witness

Formalizes the worked examples and mathematical remarks of `CL_AISTATS_2026.tex`
(arXiv:2604.17578v1), a joint non-vacuity witness for the standing assumptions on an infinite
bounded parameter space. All proofs rely only on standard Lean axioms.

## Main declarations

- `cumulEquiv`, `taskPredictor`, `transformedTransition`, `taskPredictor_eq_comp_cumulEquiv`,
  `trajMap_transformedTransition`, `example_ft_equivalence`, `remark_linear_task_duality`:
  task-specific predictor reduction (`example:ft`, `eq:tmp-dependency-fh`, `remark:linear-task`).
- `lipProd`, `maxLipProd`, `trajMap_markovHistory_lipschitz`, `assumption_example_full_general`,
  `assumption_example_full`: sufficient conditions for `IsDirectDiffLipschitz` bounds under
  `ballSupNorm` (`lemma:assumption_example-full`).
- `hasSubgaussianMGF_id_gaussianReal_zero`, `integral_sq_gaussianReal_zero`,
  `integral_pow_four_gaussianReal_zero`, `hasLaw_inner_gaussianReal`, `norm_euclidean_single`,
  `linearPredictor`, `example_kappa_sq_eq_three`, `example_kappa_ten_pow_ten`: exact Gaussian
  moment and kurtosis evaluation `κ^2 = 3` (`example:kappa`).
- `discrepancyDist`, `discrepancyDist_linear_gaussian_scaling`: domain-adaptation discrepancy
  evaluation `|s^2 - 1| * diam(Θ)^2` (`remark:discrepancy`, `remark:discrepancy-intro`).
- `exists_joint_standing_assumptions_witness`: joint non-vacuity witness for `IsDataModel`,
  `IsRealizableBoundedParam`, `HasFiniteDirectMoments`, `HasUniformMomentBounds`, and
  `IsDirectDiffLipschitz` over an infinite bounded parameter ball.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2604_17578

/-! ## 1. Task-Specific Predictors (`example:ft`, `eq:tmp-dependency-fh`, `remark:linear-task`) -/

section TaskSpecificPredictors

@[simp]
lemma trajMap_zero_fin {d_x T : ℕ} [NeZero T]
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁ : EuclideanSpace ℝ (Fin d_x)) :
    trajMap g 0 x₁ = x₁ :=
  trajMap_zero g (NeZero.pos T) x₁

/-- Auxiliary recursion for `cumulEquiv`. -/
@[expose]
def cumulEquivAux {E : Type*} {T : ℕ}
    (h : Fin T → (E ≃ E)) : ∀ k : ℕ, k < T → (E ≃ E)
  | 0, _ => Equiv.refl E
  | k + 1, hk => (h ⟨k + 1, hk⟩).trans (cumulEquivAux h k (Nat.lt_of_succ_lt hk))

/-- Cumulative invertible input transition `h_{1:t} := h_1 ∘ ⋯ ∘ h_t` with `h_1 = id`
(`example:ft`, `eq:tmp-dependency-fh`). -/
@[expose]
def cumulEquiv {E : Type*} {T : ℕ} (h : Fin T → (E ≃ E)) (t : Fin T) : E ≃ E :=
  cumulEquivAux h t.1 t.2

@[simp]
lemma cumulEquiv_zero {E : Type*} {T : ℕ} (h : Fin T → (E ≃ E)) (hT : 0 < T) :
    cumulEquiv h ⟨0, hT⟩ = Equiv.refl E := rfl

lemma cumulEquiv_succ {E : Type*} {T : ℕ} (h : Fin T → (E ≃ E)) {k : ℕ} (hk : k + 1 < T) :
    cumulEquiv h ⟨k + 1, hk⟩ =
      (h ⟨k + 1, hk⟩).trans (cumulEquiv h ⟨k, Nat.lt_of_succ_lt hk⟩) := rfl

/-- Auxiliary recursion for `taskPredictor`. -/
@[expose]
def taskPredictorAux {E F : Type*} {T : ℕ}
    (f₁Star : E → F) (h : Fin T → (E ≃ E)) : ∀ k : ℕ, k < T → E → F
  | 0, _ => f₁Star
  | k + 1, hk => taskPredictorAux f₁Star h k (Nat.lt_of_succ_lt hk) ∘ h ⟨k + 1, hk⟩

/-- Task-specific true predictor `f_t^* = f_{t-1}^* ∘ h_t` starting from `f_1^*`
(`eq:tmp-dependency-fh`). -/
@[expose]
def taskPredictor {E F : Type*} {T : ℕ}
    (f₁Star : E → F) (h : Fin T → (E ≃ E)) (t : Fin T) : E → F :=
  taskPredictorAux f₁Star h t.1 t.2

@[simp]
lemma taskPredictor_zero {E F : Type*} {T : ℕ}
    (f₁Star : E → F) (h : Fin T → (E ≃ E)) (hT : 0 < T) :
    taskPredictor f₁Star h ⟨0, hT⟩ = f₁Star := rfl

lemma taskPredictor_succ {E F : Type*} {T : ℕ}
    (f₁Star : E → F) (h : Fin T → (E ≃ E)) {k : ℕ} (hk : k + 1 < T) :
    taskPredictor f₁Star h ⟨k + 1, hk⟩ =
      taskPredictor f₁Star h ⟨k, Nat.lt_of_succ_lt hk⟩ ∘ h ⟨k + 1, hk⟩ := rfl

/-- Unrolling `f_t^* = f_{t-1}^* ∘ h_t` gives `f_t^*(x̄) = f_1^*(h_{1:t}(x̄))` (`example:ft`). -/
lemma taskPredictor_eq_comp_cumulEquiv {E F : Type*} {T : ℕ}
    (f₁Star : E → F) (h : Fin T → (E ≃ E)) (t : Fin T) (xBar : E) :
    taskPredictor f₁Star h t xBar = f₁Star (cumulEquiv h t xBar) := by
  suffices ∀ (k : ℕ) (hk : k < T) (z : E),
      taskPredictor f₁Star h ⟨k, hk⟩ z = f₁Star (cumulEquiv h ⟨k, hk⟩ z) from
    this t.1 t.2 xBar
  intro k
  induction k with
  | zero => intro hk z; rfl
  | succ k' ih =>
    intro hk z
    rw [taskPredictor_succ, Function.comp_apply, ih (Nat.lt_of_succ_lt hk), cumulEquiv_succ,
      Equiv.trans_apply]

/-- Transformed autoregressive transition
`g_t(x_1, ..., x_{t-1}) := h_{1:t}(ḡ_t(h_1^{-1}(x_1), ..., h_{1:t-1}^{-1}(x_{t-1})))`
(`example:ft`). -/
@[expose]
def transformedTransition {d_x T : ℕ}
    (gBar : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (h : Fin T → (EuclideanSpace ℝ (Fin d_x) ≃ EuclideanSpace ℝ (Fin d_x)))
    (t : Fin T) (xs : Fin t.1 → EuclideanSpace ℝ (Fin d_x)) : EuclideanSpace ℝ (Fin d_x) :=
  cumulEquiv h t (gBar t fun s ↦ (cumulEquiv h ⟨s.1, lt_trans s.2 t.2⟩).symm (xs s))

/-- Trajectory conjugation `x_t = h_{1:t}(x̄_t)` under `transformedTransition` (`example:ft`). -/
lemma trajMap_transformedTransition {d_x T : ℕ}
    (gBar : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (h : Fin T → (EuclideanSpace ℝ (Fin d_x) ≃ EuclideanSpace ℝ (Fin d_x)))
    (t : Fin T) (xBar₁ : EuclideanSpace ℝ (Fin d_x)) :
    trajMap (transformedTransition gBar h) t xBar₁ =
      cumulEquiv h t (trajMap gBar t xBar₁) := by
  obtain ⟨k, hk⟩ := t
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [trajMap_zero, trajMap_zero, cumulEquiv_zero, Equiv.refl_apply]
    | succ k' =>
      rw [trajMap_succ, trajMap_succ, transformedTransition]
      congr 2
      ext s
      rw [ih s.1 s.2 (lt_trans s.2 hk), Equiv.symm_apply_apply]

/-- **Example (`example:ft`, `eq:tmp-dependency-fh`)**: bijective equivalence between task-specific
predictors `f_t^* = f_{t-1}^* ∘ h_t` with raw trajectory transitions `gBar` and a shared predictor
`f^* = f_1^*` with conjugated input transitions `transformedTransition gBar h`. -/
theorem example_ft_equivalence {d_x d_y T : ℕ}
    (f₁Star : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (gBar : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (h : Fin T → (EuclideanSpace ℝ (Fin d_x) ≃ EuclideanSpace ℝ (Fin d_x)))
    (xBar₁ : EuclideanSpace ℝ (Fin d_x)) (v : Fin T → EuclideanSpace ℝ (Fin d_y)) :
    (∀ t : Fin T,
      taskPredictor f₁Star h t (trajMap gBar t xBar₁) + v t =
        f₁Star (trajMap (transformedTransition gBar h) t xBar₁) + v t) ∧
      ((∀ t : Fin T, h t = Equiv.refl _) →
        transformedTransition gBar h = gBar ∧ ∀ t : Fin T, taskPredictor f₁Star h t = f₁Star) := by
  refine ⟨fun t ↦ ?_, fun hid ↦ ?_⟩
  · rw [taskPredictor_eq_comp_cumulEquiv, trajMap_transformedTransition]
  · have hcum : ∀ t : Fin T, cumulEquiv h t = Equiv.refl _ := by
      intro ⟨k, hk⟩
      induction k with
      | zero => rfl
      | succ k' ih =>
        rw [cumulEquiv_succ, hid ⟨k' + 1, hk⟩, ih (Nat.lt_of_succ_lt hk)]
        rfl
    refine ⟨?_, fun t ↦ ?_⟩
    · ext t xs j
      simp [transformedTransition, hcum]
    · ext x j
      rw [taskPredictor_eq_comp_cumulEquiv, hcum t, Equiv.refl_apply]

/-- **Remark (`remark:linear-task`)**: for linear predictors parameterized by `θ_1^*, θ_2^*` with
`θ_2^* = H_2 θ_1^*` where `H_2` and `H_2^⊤` are adjoint linear equivalences, task-2 prediction
`⟨θ_2^*, x̄⟩` equals `⟨θ_1^*, H_2^⊤ x̄⟩`. -/
lemma remark_linear_task_duality {d_x : ℕ}
    (H₂ H₂T : EuclideanSpace ℝ (Fin d_x) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d_x))
    (hadj : ∀ θ x : EuclideanSpace ℝ (Fin d_x), inner ℝ (H₂ θ) x = inner ℝ θ (H₂T x))
    (θ₁Star xBar : EuclideanSpace ℝ (Fin d_x)) :
    inner ℝ (H₂ θ₁Star) xBar = inner ℝ θ₁Star (H₂T xBar) :=
  hadj θ₁Star xBar

end TaskSpecificPredictors

/-! ## 2. Sufficient Conditions for `assumption:G-Lipschitz` (`lemma:assumption_example-full`) -/

section AssumptionExampleFull

/-- Cumulative product `∏_{i=1}^t L_{g,i}` of step-wise Lipschitz constants along a trajectory
(`lemma:assumption_example-full`). -/
@[expose]
def lipProd {T : ℕ} (Lg : Fin T → ℝ) (t : Fin T) : ℝ :=
  ∏ i : Fin (t.1 + 1), Lg ⟨i.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.2) t.2⟩

/-- Maximum cumulative Lipschitz product `max_{t ∈ [T]} ∏_{i=1}^t L_{g,i}`. -/
@[expose]
def maxLipProd {T : ℕ} (hT : 0 < T) (Lg : Fin T → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (lipProd Lg)

lemma lipProd_nonneg {T : ℕ} {Lg : Fin T → ℝ} (hLg : ∀ t, 0 ≤ Lg t) (t : Fin T) :
    0 ≤ lipProd Lg t :=
  Finset.prod_nonneg fun _ _ ↦ hLg _

lemma lipProd_le_maxLipProd {T : ℕ} (hT : 0 < T) (Lg : Fin T → ℝ) (t : Fin T) :
    lipProd Lg t ≤ maxLipProd hT Lg :=
  Finset.le_sup' (lipProd Lg) (Finset.mem_univ t)

lemma lipProd_zero {T : ℕ} (Lg : Fin T → ℝ) (hT : 0 < T) :
    lipProd Lg ⟨0, hT⟩ = Lg ⟨0, hT⟩ := by
  simp [lipProd]

lemma lipProd_succ {T : ℕ} (Lg : Fin T → ℝ) {k : ℕ} (hk : k + 1 < T) :
    lipProd Lg ⟨k + 1, hk⟩ = Lg ⟨k + 1, hk⟩ * lipProd Lg ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  rw [lipProd, Fin.prod_univ_castSucc, mul_comm]
  rfl

/-- Iterated Markov trajectory `trajMap (markovHistory gUnary) t` is `lipProd Lg t`-Lipschitz
whenever `1 ≤ Lg 0` and each step `gUnary t` (`0 < t`) is `Lg t`-Lipschitz. -/
lemma trajMap_markovHistory_lipschitz {d_x T : ℕ} (hT : 0 < T)
    (gUnary : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    {Lg : Fin T → ℝ} (hLg_nn : ∀ t, 0 ≤ Lg t) (hLg0 : 1 ≤ Lg ⟨0, hT⟩)
    (hg_lip : ∀ t : Fin T, 0 < t.1 →
      ∀ z z' : EuclideanSpace ℝ (Fin d_x), ‖gUnary t z - gUnary t z'‖ ≤ Lg t * ‖z - z'‖)
    (t : Fin T) (z z' : EuclideanSpace ℝ (Fin d_x)) :
    ‖trajMap (markovHistory gUnary) t z - trajMap (markovHistory gUnary) t z'‖ ≤
      lipProd Lg t * ‖z - z'‖ := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
    rw [trajMap_zero, trajMap_zero, lipProd_zero]
    calc ‖z - z'‖ = 1 * ‖z - z'‖ := (one_mul _).symm
      _ ≤ Lg ⟨0, hk⟩ * ‖z - z'‖ := mul_le_mul_of_nonneg_right hLg0 (norm_nonneg _)
  | succ k' ih =>
    rw [trajMap_markovHistory_succ, trajMap_markovHistory_succ, lipProd_succ]
    calc ‖gUnary ⟨k' + 1, hk⟩ (trajMap (markovHistory gUnary) ⟨k', Nat.lt_of_succ_lt hk⟩ z) -
            gUnary ⟨k' + 1, hk⟩ (trajMap (markovHistory gUnary) ⟨k', Nat.lt_of_succ_lt hk⟩ z')‖
        ≤ Lg ⟨k' + 1, hk⟩ *
            ‖trajMap (markovHistory gUnary) ⟨k', Nat.lt_of_succ_lt hk⟩ z -
              trajMap (markovHistory gUnary) ⟨k', Nat.lt_of_succ_lt hk⟩ z'‖ :=
          hg_lip ⟨k' + 1, hk⟩ (Nat.succ_pos k') _ _
      _ ≤ Lg ⟨k' + 1, hk⟩ * (lipProd Lg ⟨k', Nat.lt_of_succ_lt hk⟩ * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hk)) (hLg_nn _)
      _ = (Lg ⟨k' + 1, hk⟩ * lipProd Lg ⟨k', Nat.lt_of_succ_lt hk⟩) * ‖z - z'‖ := by ring

private lemma le_ballSupNorm_of_lipschitz {d_x d_y : ℕ} (r' L : ℝ) (hL : 0 ≤ L)
    {h : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    (hlip : ∀ x y, ‖h x - h y‖ ≤ L * ‖x - y‖)
    {w : EuclideanSpace ℝ (Fin d_x)} (hw : ‖w‖ ≤ r') :
    ‖h w‖ ≤ ballSupNorm r' h := by
  rw [ballSupNorm_def]
  refine le_csSup ⟨‖h 0‖ + L * r', ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 : ‖h z‖ ≤ ‖h 0‖ + ‖h z - h 0‖ := by
    calc ‖h z‖ = ‖h 0 + (h z - h 0)‖ := by abel_nf
      _ ≤ ‖h 0‖ + ‖h z - h 0‖ := norm_add_le _ _
  have h2 : ‖h z - h 0‖ ≤ L * r' := by
    refine (hlip z 0).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hz hL
  linarith

/-- **General Repaired Lemma (`lemma:assumption_example-full`)**: accounting for both nonzero origin
trajectories `M₀ = max_t ‖trajMap ... t 0‖` in the target ball radius `r' = r * maxLipProd + M₀`
and the sharp factor `4 * C_max` in `K_G = max 1 (2 * r * L_G + 4 * C_max)`. -/
theorem assumption_example_full_general {d_x d_y p T : ℕ} (hT : 0 < T)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    (gUnary : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    {Lg : Fin T → ℝ} (hLg_nn : ∀ t, 0 ≤ Lg t) (hLg0 : 1 ≤ Lg ⟨0, hT⟩)
    (hg_lip : ∀ t : Fin T, 0 < t.1 →
      ∀ z z' : EuclideanSpace ℝ (Fin d_x), ‖gUnary t z - gUnary t z'‖ ≤ Lg t * ‖z - z'‖)
    {r L_F C_max : ℝ} (hLF : 0 < L_F)
    (hf_in_lip : ∀ f ∈ functionClass Θ fParam,
      ∀ x y : EuclideanSpace ℝ (Fin d_x), ‖f x - f y‖ ≤ L_F * ‖x - y‖)
    (hfStar_in_lip : ∀ x y : EuclideanSpace ℝ (Fin d_x), ‖fStar x - fStar y‖ ≤ L_F * ‖x - y‖)
    (hf_origin : ∀ f ∈ functionClass Θ fParam, ∀ t : Fin T,
      ‖f (trajMap (markovHistory gUnary) t 0)‖ ≤ C_max)
    (hfStar_origin : ∀ t : Fin T, ‖fStar (trajMap (markovHistory gUnary) t 0)‖ ≤ C_max) :
    let M₀ := Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      (fun t : Fin T ↦ ‖trajMap (markovHistory gUnary) t 0‖)
    let r' := r * maxLipProd hT Lg + M₀
    let L_G := 2 * L_F * maxLipProd hT Lg
    let K_G := max 1 (2 * r * L_G + 4 * C_max)
    0 < L_G ∧
      (∀ f ∈ functionClass Θ fParam, ∀ t : Fin T, ∀ z z' : EuclideanSpace ℝ (Fin d_x),
        ‖directDiff f fStar (markovHistory gUnary) t z -
          directDiff f fStar (markovHistory gUnary) t z'‖ ≤ L_G * ‖z - z'‖) ∧
      (∀ f ∈ functionClass Θ fParam, ∀ f' ∈ functionClass Θ fParam, ∀ t : Fin T,
        ∀ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r →
          ‖directDiff f fStar (markovHistory gUnary) t z -
            directDiff f' fStar (markovHistory gUnary) t z‖ ≤ K_G * ballSupNorm r' (f - f')) ∧
      (∀ f ∈ functionClass Θ fParam, ∀ f' ∈ functionClass Θ fParam, ∀ t : Fin T,
        ∀ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r →
          |‖directDiff f fStar (markovHistory gUnary) t z‖ ^ 2 -
            ‖directDiff f' fStar (markovHistory gUnary) t z‖ ^ 2| ≤
            K_G * ballSupNorm r' (f - f')) := by
  intro M₀ r' L_G K_G
  have hmax_ge1 : 1 ≤ maxLipProd hT Lg := by
    calc (1 : ℝ) ≤ Lg ⟨0, hT⟩ := hLg0
      _ = lipProd Lg ⟨0, hT⟩ := (lipProd_zero Lg hT).symm
      _ ≤ maxLipProd hT Lg := lipProd_le_maxLipProd hT Lg ⟨0, hT⟩
  have hmax_pos : 0 < maxLipProd hT Lg := lt_of_lt_of_le zero_lt_one hmax_ge1
  have hLG_pos : 0 < L_G := mul_pos (mul_pos (by norm_num) hLF) hmax_pos
  have hlip_z : ∀ f ∈ functionClass Θ fParam, ∀ t : Fin T, ∀ z z' : EuclideanSpace ℝ (Fin d_x),
      ‖directDiff f fStar (markovHistory gUnary) t z -
        directDiff f fStar (markovHistory gUnary) t z'‖ ≤ L_G * ‖z - z'‖ := by
    intro f hf t z z'
    let u := trajMap (markovHistory gUnary) t z
    let u' := trajMap (markovHistory gUnary) t z'
    have hrew : directDiff f fStar (markovHistory gUnary) t z -
        directDiff f fStar (markovHistory gUnary) t z' = (f u - f u') - (fStar u - fStar u') := by
      simp only [directDiff_eq, u, u']; abel
    calc ‖directDiff f fStar (markovHistory gUnary) t z -
            directDiff f fStar (markovHistory gUnary) t z'‖
        ≤ ‖f u - f u'‖ + ‖fStar u - fStar u'‖ := by rw [hrew]; exact norm_sub_le _ _
      _ ≤ L_F * ‖u - u'‖ + L_F * ‖u - u'‖ :=
          add_le_add (hf_in_lip f hf u u') (hfStar_in_lip u u')
      _ = 2 * L_F * ‖u - u'‖ := by ring
      _ ≤ 2 * L_F * (lipProd Lg t * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left
            (trajMap_markovHistory_lipschitz hT gUnary hLg_nn hLg0 hg_lip t z z')
            (mul_nonneg (by norm_num) hLF.le)
      _ ≤ 2 * L_F * (maxLipProd hT Lg * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (lipProd_le_maxLipProd hT Lg t) (norm_nonneg _))
            (mul_nonneg (by norm_num) hLF.le)
      _ = L_G * ‖z - z'‖ := by dsimp [L_G]; ring
  have htraj_in_ball : ∀ t : Fin T, ∀ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r →
      ‖trajMap (markovHistory gUnary) t z‖ ≤ r' := by
    intro t z hz
    have h1 := trajMap_markovHistory_lipschitz hT gUnary hLg_nn hLg0 hg_lip t z 0
    rw [sub_zero] at h1
    have h2 : ‖trajMap (markovHistory gUnary) t 0‖ ≤ M₀ :=
      Finset.le_sup' (fun s : Fin T ↦ ‖trajMap (markovHistory gUnary) s 0‖) (Finset.mem_univ t)
    have h3 : ‖trajMap (markovHistory gUnary) t z‖ ≤
        ‖trajMap (markovHistory gUnary) t z - trajMap (markovHistory gUnary) t 0‖ +
          ‖trajMap (markovHistory gUnary) t 0‖ := by
      calc ‖trajMap (markovHistory gUnary) t z‖
          = ‖(trajMap (markovHistory gUnary) t z - trajMap (markovHistory gUnary) t 0) +
              trajMap (markovHistory gUnary) t 0‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    have h4 : lipProd Lg t * ‖z‖ ≤ r * maxLipProd hT Lg := by
      calc lipProd Lg t * ‖z‖
          ≤ maxLipProd hT Lg * r :=
            mul_le_mul (lipProd_le_maxLipProd hT Lg t) hz (norm_nonneg _) hmax_pos.le
        _ = r * maxLipProd hT Lg := mul_comm _ _
    dsimp [r']
    linarith
  have hdiff_le_sup : ∀ f ∈ functionClass Θ fParam, ∀ f' ∈ functionClass Θ fParam, ∀ t : Fin T,
      ∀ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r →
        ‖directDiff f fStar (markovHistory gUnary) t z -
          directDiff f' fStar (markovHistory gUnary) t z‖ ≤ ballSupNorm r' (f - f') := by
    intro f hf f' hf' t z hz
    have hrew : directDiff f fStar (markovHistory gUnary) t z -
        directDiff f' fStar (markovHistory gUnary) t z =
        (f - f') (trajMap (markovHistory gUnary) t z) := by
      simp only [directDiff_eq, Pi.sub_apply]; abel
    rw [hrew]
    refine le_ballSupNorm_of_lipschitz r' (2 * L_F) (mul_nonneg zero_le_two hLF.le)
      (fun x y ↦ ?_) (htraj_in_ball t z hz)
    have hsub : (f - f') x - (f - f') y = (f x - f y) - (f' x - f' y) := by
      simp only [Pi.sub_apply]; abel
    calc ‖(f - f') x - (f - f') y‖
        ≤ ‖f x - f y‖ + ‖f' x - f' y‖ := by rw [hsub]; exact norm_sub_le _ _
      _ ≤ L_F * ‖x - y‖ + L_F * ‖x - y‖ :=
          add_le_add (hf_in_lip f hf x y) (hf_in_lip f' hf' x y)
      _ = (2 * L_F) * ‖x - y‖ := by ring
  refine ⟨hLG_pos, hlip_z, fun f hf f' hf' t z hz ↦ ?_, fun f hf f' hf' t z hz ↦ ?_⟩
  · calc ‖directDiff f fStar (markovHistory gUnary) t z -
            directDiff f' fStar (markovHistory gUnary) t z‖
        ≤ 1 * ballSupNorm r' (f - f') := by
          rw [one_mul]; exact hdiff_le_sup f hf f' hf' t z hz
      _ ≤ K_G * ballSupNorm r' (f - f') :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (ballSupNorm_nonneg r' _)
  · have hnorm_G : ∀ g_fn ∈ functionClass Θ fParam,
        ‖directDiff g_fn fStar (markovHistory gUnary) t z‖ ≤ r * L_G + 2 * C_max := by
      intro g_fn hg_fn
      have h0 : ‖directDiff g_fn fStar (markovHistory gUnary) t 0‖ ≤ 2 * C_max := by
        rw [directDiff_eq]
        calc ‖g_fn (trajMap (markovHistory gUnary) t 0) -
                fStar (trajMap (markovHistory gUnary) t 0)‖
            ≤ ‖g_fn (trajMap (markovHistory gUnary) t 0)‖ +
                ‖fStar (trajMap (markovHistory gUnary) t 0)‖ := norm_sub_le _ _
          _ ≤ C_max + C_max := add_le_add (hf_origin g_fn hg_fn t) (hfStar_origin t)
          _ = 2 * C_max := by ring
      have hstep := hlip_z g_fn hg_fn t z 0
      rw [sub_zero] at hstep
      have htri : ‖directDiff g_fn fStar (markovHistory gUnary) t z‖ ≤
          ‖directDiff g_fn fStar (markovHistory gUnary) t z -
            directDiff g_fn fStar (markovHistory gUnary) t 0‖ +
            ‖directDiff g_fn fStar (markovHistory gUnary) t 0‖ := by
        calc ‖directDiff g_fn fStar (markovHistory gUnary) t z‖
            = ‖(directDiff g_fn fStar (markovHistory gUnary) t z -
                directDiff g_fn fStar (markovHistory gUnary) t 0) +
                directDiff g_fn fStar (markovHistory gUnary) t 0‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      have hmul : L_G * ‖z‖ ≤ r * L_G := by
        calc L_G * ‖z‖ ≤ L_G * r := mul_le_mul_of_nonneg_left hz hLG_pos.le
          _ = r * L_G := mul_comm _ _
      linarith
    have hsq_eq : ‖directDiff f fStar (markovHistory gUnary) t z‖ ^ 2 -
        ‖directDiff f' fStar (markovHistory gUnary) t z‖ ^ 2 =
        inner ℝ (directDiff f fStar (markovHistory gUnary) t z -
          directDiff f' fStar (markovHistory gUnary) t z)
          (directDiff f fStar (markovHistory gUnary) t z +
            directDiff f' fStar (markovHistory gUnary) t z) := by
      rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm]
      ring
    have hsum_le : ‖directDiff f fStar (markovHistory gUnary) t z +
        directDiff f' fStar (markovHistory gUnary) t z‖ ≤ 2 * r * L_G + 4 * C_max := by
      calc ‖directDiff f fStar (markovHistory gUnary) t z +
              directDiff f' fStar (markovHistory gUnary) t z‖
          ≤ ‖directDiff f fStar (markovHistory gUnary) t z‖ +
              ‖directDiff f' fStar (markovHistory gUnary) t z‖ := norm_add_le _ _
        _ ≤ (r * L_G + 2 * C_max) + (r * L_G + 2 * C_max) :=
            add_le_add (hnorm_G f hf) (hnorm_G f' hf')
        _ = 2 * r * L_G + 4 * C_max := by ring
    calc |‖directDiff f fStar (markovHistory gUnary) t z‖ ^ 2 -
            ‖directDiff f' fStar (markovHistory gUnary) t z‖ ^ 2|
        = |inner ℝ (directDiff f fStar (markovHistory gUnary) t z -
            directDiff f' fStar (markovHistory gUnary) t z)
            (directDiff f fStar (markovHistory gUnary) t z +
              directDiff f' fStar (markovHistory gUnary) t z)| := by rw [hsq_eq]
      _ ≤ ‖directDiff f fStar (markovHistory gUnary) t z -
            directDiff f' fStar (markovHistory gUnary) t z‖ *
          ‖directDiff f fStar (markovHistory gUnary) t z +
            directDiff f' fStar (markovHistory gUnary) t z‖ := abs_real_inner_le_norm _ _
      _ ≤ ballSupNorm r' (f - f') * (2 * r * L_G + 4 * C_max) :=
          mul_le_mul (hdiff_le_sup f hf f' hf' t z hz) hsum_le (norm_nonneg _)
            (ballSupNorm_nonneg r' _)
      _ = (2 * r * L_G + 4 * C_max) * ballSupNorm r' (f - f') := mul_comm _ _
      _ ≤ K_G * ballSupNorm r' (f - f') :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (ballSupNorm_nonneg r' _)

/-- **Fixed-Origin Specialization (`lemma:assumption_example-full`)**: when `gUnary t 0 = 0` for
all `0 < t`, the unshifted radius `r' = r * maxLipProd hT Lg` suffices directly with
`K_G = max 1 (2 * r * L_G + 4 * C_max)`. -/
theorem assumption_example_full {d_x d_y p T : ℕ} (hT : 0 < T)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    (gUnary : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    {Lg : Fin T → ℝ} (hLg_nn : ∀ t, 0 ≤ Lg t) (hLg0 : 1 ≤ Lg ⟨0, hT⟩)
    (hg_zero : ∀ t : Fin T, 0 < t.1 → gUnary t 0 = 0)
    (hg_lip : ∀ t : Fin T, 0 < t.1 →
      ∀ z z' : EuclideanSpace ℝ (Fin d_x), ‖gUnary t z - gUnary t z'‖ ≤ Lg t * ‖z - z'‖)
    {r L_F C_max : ℝ} (hLF : 0 < L_F)
    (hf_in_lip : ∀ f ∈ functionClass Θ fParam,
      ∀ x y : EuclideanSpace ℝ (Fin d_x), ‖f x - f y‖ ≤ L_F * ‖x - y‖)
    (hfStar_in_lip : ∀ x y : EuclideanSpace ℝ (Fin d_x), ‖fStar x - fStar y‖ ≤ L_F * ‖x - y‖)
    (hf_origin : ∀ f ∈ functionClass Θ fParam, ‖f 0‖ ≤ C_max)
    (hfStar_origin : ‖fStar 0‖ ≤ C_max) :
    let r' := r * maxLipProd hT Lg
    let L_G := 2 * L_F * maxLipProd hT Lg
    let K_G := max 1 (2 * r * L_G + 4 * C_max)
    0 < L_G ∧
      (∀ f ∈ functionClass Θ fParam, ∀ t : Fin T, ∀ z z' : EuclideanSpace ℝ (Fin d_x),
        ‖directDiff f fStar (markovHistory gUnary) t z -
          directDiff f fStar (markovHistory gUnary) t z'‖ ≤ L_G * ‖z - z'‖) ∧
      (∀ f ∈ functionClass Θ fParam, ∀ f' ∈ functionClass Θ fParam, ∀ t : Fin T,
        ∀ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r →
          ‖directDiff f fStar (markovHistory gUnary) t z -
            directDiff f' fStar (markovHistory gUnary) t z‖ ≤ K_G * ballSupNorm r' (f - f')) ∧
      (∀ f ∈ functionClass Θ fParam, ∀ f' ∈ functionClass Θ fParam, ∀ t : Fin T,
        ∀ z : EuclideanSpace ℝ (Fin d_x), ‖z‖ ≤ r →
          |‖directDiff f fStar (markovHistory gUnary) t z‖ ^ 2 -
            ‖directDiff f' fStar (markovHistory gUnary) t z‖ ^ 2| ≤
            K_G * ballSupNorm r' (f - f')) := by
  have htraj0 : ∀ t : Fin T, trajMap (markovHistory gUnary) t 0 = 0 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rw [trajMap_zero]
    | succ k' ih =>
      rw [trajMap_markovHistory_succ, ih (Nat.lt_of_succ_lt hk),
        hg_zero ⟨k' + 1, hk⟩ (Nat.succ_pos k')]
  have hM0_zero : (Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      fun t : Fin T ↦ ‖trajMap (markovHistory gUnary) t 0‖) = 0 := by
    simp_rw [htraj0, norm_zero]
    exact Finset.sup'_const _ _
  have hgen := assumption_example_full_general (r := r) hT gUnary hLg_nn hLg0 hg_lip hLF
    hf_in_lip hfStar_in_lip (fun f hf t ↦ by rw [htraj0 t]; exact hf_origin f hf)
    (fun t ↦ by rw [htraj0 t]; exact hfStar_origin)
  dsimp only at hgen
  rwa [hM0_zero, add_zero] at hgen

end AssumptionExampleFull

/-! ## 3. Gaussian Moments, `example:kappa`, and `remark:discrepancy` -/

section GaussianExamples

/-- Centered real Gaussian `gaussianReal 0 v` has sub-Gaussian MGF with variance proxy `v`. -/
lemma hasSubgaussianMGF_id_gaussianReal_zero (v : ℝ≥0) :
    HasSubgaussianMGF (fun x ↦ x) v (gaussianReal 0 v) where
  integrable_exp_mul := integrable_exp_mul_gaussianReal
  mgf_le t := by
    have h := mgf_gaussianReal (X := fun x ↦ x) (μ := 0) (v := v) (p := gaussianReal 0 v)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩ t
    rw [h, zero_mul, zero_add]

/-- Second moment of `gaussianReal 0 v` equals `v`. -/
lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa only [sub_zero] using hvar

/-- Fourth moment of `gaussianReal 0 v` equals `3 * v^2`. -/
lemma integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  let a : ℝ := (v : ℝ)
  let g₀ : ℝ → ℝ := fun t ↦ Real.exp (a * t ^ 2 / 2)
  let g₁ : ℝ → ℝ := fun t ↦ (a * t) * Real.exp (a * t ^ 2 / 2)
  let g₂ : ℝ → ℝ := fun t ↦ (a + a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2 / 2)
  let g₃ : ℝ → ℝ := fun t ↦ (3 * a ^ 2 * t + a ^ 3 * t ^ 3) * Real.exp (a * t ^ 2 / 2)
  have hexp_d : ∀ t : ℝ, HasDerivAt g₀ (g₁ t) t := fun t ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ a * s ^ 2 / 2) (a * t) t :=
      (((hasDerivAt_pow 2 t).const_mul a).div_const 2).congr_deriv (by ring)
    exact hq.exp.congr_deriv (by dsimp [g₁]; ring)
  have hd1 : deriv g₀ = g₁ := funext fun t ↦ (hexp_d t).deriv
  have hg1_d : ∀ t : ℝ, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ a * s) a t :=
      ((hasDerivAt_id t).const_mul a).congr_deriv (by ring)
    exact (hp.mul (hexp_d t)).congr_deriv (by dsimp [g₁, g₂]; ring)
  have hd2 : deriv g₁ = g₂ := funext fun t ↦ (hg1_d t).deriv
  have hg2_d : ∀ t : ℝ, HasDerivAt g₂ (g₃ t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ a + a ^ 2 * s ^ 2) (2 * a ^ 2 * t) t :=
      ((hasDerivAt_const t a).add ((hasDerivAt_pow 2 t).const_mul (a ^ 2))).congr_deriv (by ring)
    exact (hp.mul (hexp_d t)).congr_deriv (by dsimp [g₁, g₂, g₃]; ring)
  have hd3 : deriv g₂ = g₃ := funext fun t ↦ (hg2_d t).deriv
  have hg3_d0 : HasDerivAt g₃ (3 * a ^ 2) 0 := by
    have hp : HasDerivAt (fun s : ℝ ↦ 3 * a ^ 2 * s + a ^ 3 * s ^ 3) (3 * a ^ 2) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 3 * a ^ 2 * s) (3 * a ^ 2) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul (3 * a ^ 2)).congr_deriv (by ring)
      have hcub : HasDerivAt (fun s : ℝ ↦ a ^ 3 * s ^ 3) 0 0 :=
        ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (a ^ 3)).congr_deriv (by ring)
      exact (hlin.add hcub).congr_deriv (by ring)
    refine (hp.mul (hexp_d 0)).congr_deriv ?_
    dsimp [g₀, g₁]
    simp
  have hmgf : mgf (fun x ↦ x) (gaussianReal 0 v) = g₀ := by
    ext t
    rw [mgf_fun_id_gaussianReal]
    simp [g₀, a]
  calc ∫ x, x ^ 4 ∂gaussianReal 0 v
      = iteratedDeriv 4 (mgf (fun x ↦ x) (gaussianReal 0 v)) 0 := by
        symm
        exact iteratedDeriv_mgf_zero (by simp) 4
    _ = iteratedDeriv 4 g₀ 0 := by rw [hmgf]
    _ = deriv (deriv (deriv (deriv g₀))) 0 := by
        simp [iteratedDeriv_succ, iteratedDeriv_zero]
    _ = deriv g₃ 0 := by rw [hd1, hd2, hd3]
    _ = 3 * a ^ 2 := hg3_d0.deriv

/-- Inner product `⟨u, z(ω)⟩` against an i.i.d. `gaussianReal 0 v` coordinate vector `z` has law
`gaussianReal 0 (‖u‖^2 * v)`. -/
lemma hasLaw_inner_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d_x : ℕ} {v : ℝ≥0}
    {z : Ω → EuclideanSpace ℝ (Fin d_x)}
    (hindep : iIndepFun (fun j ω ↦ z ω j) P)
    (hlaw : ∀ j : Fin d_x, HasLaw (fun ω ↦ z ω j) (gaussianReal 0 v) P)
    (u : EuclideanSpace ℝ (Fin d_x)) :
    HasLaw (fun ω ↦ inner ℝ u (z ω))
      (gaussianReal 0 (NNReal.mk (‖u‖ ^ 2) (sq_nonneg _) * v)) P := by
  let Y : Fin d_x → Ω → ℝ := fun j ω ↦ u j * z ω j
  have hY_law : ∀ j : Fin d_x,
      HasLaw (Y j) (gaussianReal 0 (NNReal.mk ((u j) ^ 2) (sq_nonneg _) * v)) P := fun j ↦ by
    simpa [Y, mul_zero] using gaussianReal_const_mul (hlaw j) (u j)
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun j r ↦ u j * r) (fun j ↦ measurable_const.mul measurable_id)
  have hsum_eq : (fun ω ↦ inner ℝ u (z ω)) = fun ω ↦ ∑ j : Fin d_x, Y j ω := by
    ext ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Y, mul_comm]
  rw [hsum_eq]
  refine ⟨Finset.aemeasurable_fun_sum Finset.univ (fun j _ ↦ (hY_law j).aemeasurable), ?_⟩
  refine Measure.ext_of_charFun ?_
  ext t
  have hprod := hY_indep.charFun_map_fun_sum_eq_prod (fun j ↦ (hY_law j).aemeasurable)
  rw [hprod, Finset.prod_apply]
  simp_rw [fun j ↦ (hY_law j).map_eq, charFun_gaussianReal, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  have hnorm : ‖u‖ ^ 2 = ∑ j : Fin d_x, (u j) ^ 2 := EuclideanSpace.real_norm_sq_eq u
  have hcoe_real : ((NNReal.mk (‖u‖ ^ 2) (sq_nonneg _) * v : ℝ≥0) : ℝ) =
      ∑ j : Fin d_x, ((NNReal.mk ((u j) ^ 2) (sq_nonneg _) * v : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_mk, hnorm, Finset.sum_mul]
  have hcoe : (((NNReal.mk (‖u‖ ^ 2) (sq_nonneg _) * v : ℝ≥0) : ℝ) : ℂ) =
      ∑ j : Fin d_x, (((NNReal.mk ((u j) ^ 2) (sq_nonneg _) * v : ℝ≥0) : ℝ) : ℂ) := by
    rw [hcoe_real]; push_cast; rfl
  rw [hcoe, Finset.sum_mul]
  simp only [Finset.sum_div, Finset.sum_neg_distrib]

/-- Euclidean norm of a coordinate basis multiple `EuclideanSpace.single i r` equals `|r|`. -/
lemma norm_euclidean_single {d : ℕ} (i : Fin d) (r : ℝ) :
    ‖EuclideanSpace.single i r‖ = |r| := by
  simp

/-- Continuity of the 1D coordinate embedding `r ↦ EuclideanSpace.single 0 r`. -/
lemma continuous_euclidean_single_zero :
    Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
  have heq : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
      fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext r j; fin_cases j; simp
  rw [heq]
  exact continuous_id.smul continuous_const

/-- Scalar-output linear predictor `x ↦ ⟨θ, x⟩ e_0 ∈ ℝ^1` (`example:kappa`,
`remark:discrepancy`). -/
@[expose]
def linearPredictor {d_x : ℕ} (θ : EuclideanSpace ℝ (Fin d_x))
    (x : EuclideanSpace ℝ (Fin d_x)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (inner ℝ θ x)

lemma norm_linearPredictor_sub {d_x : ℕ} (θ₁ θ₂ x : EuclideanSpace ℝ (Fin d_x)) :
    ‖linearPredictor θ₁ x - linearPredictor θ₂ x‖ = |inner ℝ (θ₁ - θ₂) x| := by
  have hsub : linearPredictor θ₁ x - linearPredictor θ₂ x =
      EuclideanSpace.single 0 (inner ℝ (θ₁ - θ₂) x) := by
    ext i
    fin_cases i
    simp [linearPredictor, inner_sub_left]
  rw [hsub, norm_euclidean_single]

/-- **Example 1 (`example:kappa`)**: for linear predictors on i.i.d. `N(0, 1)` task-1 inputs under
arbitrary nonzero scaling transitions `g_t : x_1 ↦ s_t x_1` (including `s_2 = 10^{10}`), the
kurtosis parameter satisfies `κ = √3` (`κ^2 = 3`) independently of the scaling factors `s_t`. -/
theorem example_kappa_sq_eq_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d_x T : ℕ}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)}
    (hindep : iIndepFun (fun j ω ↦ x₁₀ ω j) μ)
    (hlaw : ∀ j : Fin d_x, HasLaw (fun ω ↦ x₁₀ ω j) (gaussianReal 0 1) μ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_x))} {θStar θ₁ : EuclideanSpace ℝ (Fin d_x)}
    (hθ₁ : θ₁ ∈ Θ) (hne : θ₁ ≠ θStar)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {s : Fin T → ℝ} (htraj : ∀ t z, trajMap g t z = s t • z)
    {w : Fin T → ℝ} {t₀ : Fin T} (hwt₀ : 0 < w t₀)
    (hs_ne : ∀ t, 0 < w t → s t ≠ 0) :
    kappaVal μ (functionClass Θ linearPredictor) (linearPredictor θStar) g x₁₀ w = Real.sqrt 3 ∧
      kappaVal μ (functionClass Θ linearPredictor) (linearPredictor θStar) g x₁₀ w ^ 2 = 3 := by
  have hratio_const : ∀ f ∈ functionClass Θ linearPredictor, f ≠ linearPredictor θStar →
      ∀ t : Fin T, 0 < w t →
        Real.sqrt (∫ ω, ‖directDiff f (linearPredictor θStar) g t (x₁₀ ω)‖ ^ 4 ∂μ) /
          (∫ ω, ‖directDiff f (linearPredictor θStar) g t (x₁₀ ω)‖ ^ 2 ∂μ) = Real.sqrt 3 := by
    intro f hf hne_f t hwt
    rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
    have hθ_ne : θ ≠ θStar := fun heq ↦ hne_f (by rw [heq])
    let u : EuclideanSpace ℝ (Fin d_x) := s t • (θ - θStar)
    have hu_ne : u ≠ 0 := smul_ne_zero (hs_ne t hwt) (sub_ne_zero.mpr hθ_ne)
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    have hnorm_eq : ∀ ω, ‖directDiff (linearPredictor θ) (linearPredictor θStar) g t (x₁₀ ω)‖ =
        |inner ℝ u (x₁₀ ω)| := fun ω ↦ by
      rw [directDiff_eq, htraj, norm_linearPredictor_sub, inner_smul_right]
      dsimp [u]
      rw [inner_smul_left, RCLike.conj_to_real]
    have hlaw_u := hasLaw_inner_gaussianReal hindep hlaw u
    have h2 : ∫ ω, ‖directDiff (linearPredictor θ) (linearPredictor θStar) g t (x₁₀ ω)‖ ^ 2 ∂μ =
        ‖u‖ ^ 2 := by
      have heq : (fun ω ↦
          ‖directDiff (linearPredictor θ) (linearPredictor θStar) g t (x₁₀ ω)‖ ^ 2) =
          fun ω ↦ (inner ℝ u (x₁₀ ω)) ^ 2 := by
        ext ω; simp [hnorm_eq ω]
      rw [heq, ← integral_map hlaw_u.aemeasurable (continuous_pow 2).aestronglyMeasurable,
        hlaw_u.map_eq, integral_sq_gaussianReal_zero]
      simp
    have h4 : ∫ ω, ‖directDiff (linearPredictor θ) (linearPredictor θStar) g t (x₁₀ ω)‖ ^ 4 ∂μ =
        3 * ‖u‖ ^ 4 := by
      have heq : (fun ω ↦
          ‖directDiff (linearPredictor θ) (linearPredictor θStar) g t (x₁₀ ω)‖ ^ 4) =
          fun ω ↦ (inner ℝ u (x₁₀ ω)) ^ 4 := by
        ext ω
        rw [hnorm_eq ω]
        have hsq : |inner ℝ u (x₁₀ ω)| ^ 4 = (|inner ℝ u (x₁₀ ω)| ^ 2) ^ 2 := by ring
        rw [hsq, sq_abs]; ring
      rw [heq, ← integral_map hlaw_u.aemeasurable (continuous_pow 4).aestronglyMeasurable,
        hlaw_u.map_eq, integral_pow_four_gaussianReal_zero]
      simp only [NNReal.coe_mul, NNReal.coe_one, NNReal.coe_mk]
      ring
    rw [h4, h2]
    have hsqrt : Real.sqrt (3 * ‖u‖ ^ 4) = Real.sqrt 3 * ‖u‖ ^ 2 := by
      have h4sq : ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
      rw [h4sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (sq_nonneg _)]
    rw [hsqrt, mul_div_cancel_right₀ _ hu_pos.ne']
  have hf₁_ne : linearPredictor θ₁ ≠ linearPredictor θStar := by
    intro heq
    have hval := congr_fun heq (θ₁ - θStar)
    have h0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) hval
    simp only [linearPredictor, PiLp.single_apply, ↓reduceIte] at h0
    have hdiff : inner ℝ (θ₁ - θStar) (θ₁ - θStar) = 0 := by
      rw [inner_sub_left, h0, sub_self]
    rw [real_inner_self_eq_norm_sq] at hdiff
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)))
  have hset_eq : kurtosisRatioSet μ (functionClass Θ linearPredictor) (linearPredictor θStar)
      g x₁₀ w = {Real.sqrt 3} := by
    ext r
    simp only [mem_kurtosisRatioSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, hf, hne_f, t, hwt, rfl⟩
      exact hratio_const f hf hne_f t hwt
    · rintro rfl
      refine ⟨linearPredictor θ₁, (mem_functionClass).mpr ⟨θ₁, hθ₁, rfl⟩, hf₁_ne, t₀, hwt₀, ?_⟩
      exact (hratio_const _ ((mem_functionClass).mpr ⟨θ₁, hθ₁, rfl⟩) hf₁_ne t₀ hwt₀).symm
  have hkap : kappaVal μ (functionClass Θ linearPredictor) (linearPredictor θStar) g x₁₀ w =
      Real.sqrt 3 := by
    rw [kappaVal_def, hset_eq, csSup_singleton]
  exact ⟨hkap, by rw [hkap, Real.sq_sqrt (by norm_num)]⟩

/-- Concrete two-task instance of `example:kappa` with `g_2(x_1) = 10^{10} • x_1`. -/
theorem example_kappa_ten_pow_ten {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d_x : ℕ} (hd_x : 0 < d_x)
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)}
    (hindep : iIndepFun (fun j ω ↦ x₁₀ ω j) μ)
    (hlaw : ∀ j : Fin d_x, HasLaw (fun ω ↦ x₁₀ ω j) (gaussianReal 0 1) μ) :
    let g := markovHistory (fun _ : Fin 2 ↦ fun z : EuclideanSpace ℝ (Fin d_x) ↦
      ((10 : ℝ) ^ (10 : ℕ)) • z)
    let Θ : Set (EuclideanSpace ℝ (Fin d_x)) := Metric.closedBall 0 1
    kappaVal μ (functionClass Θ linearPredictor) (linearPredictor 0) g x₁₀ (fun _ ↦ 1) ^ 2 = 3 := by
  intro g Θ
  let s : Fin 2 → ℝ := fun t ↦ if t.1 = 0 then 1 else (10 : ℝ) ^ (10 : ℕ)
  have htraj : ∀ (t : Fin 2) (z : EuclideanSpace ℝ (Fin d_x)), trajMap g t z = s t • z := by
    rintro ⟨_ | _ | k, hk⟩ z
    · rw [trajMap_zero]; simp [s]
    · rw [trajMap_markovHistory_succ, trajMap_zero]; simp [s]
    · omega
  let e₀ : EuclideanSpace ℝ (Fin d_x) := EuclideanSpace.single ⟨0, hd_x⟩ 1
  have he₀_mem : e₀ ∈ Θ := by
    simp [Θ, e₀, Metric.mem_closedBall, dist_zero_right]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin d_x) ↦ v ⟨0, hd_x⟩) h
    simp [e₀] at h1
  exact (example_kappa_sq_eq_three hindep hlaw he₀_mem he₀_ne htraj
    (t₀ := 0) zero_lt_one (fun t _ ↦ by fin_cases t <;> norm_num [s])).2

/-- Domain-adaptation squared-loss discrepancy distance (`remark:discrepancy`,
`remark:discrepancy-intro`). -/
@[expose]
def discrepancyDist {d_x d_y p : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d_x))) : ℝ :=
  sSup { d : ℝ | ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ,
    d = |(∫ z, ‖fParam θ₁ z - fParam θ₂ z‖ ^ 2 ∂π₁) -
      (∫ z, ‖fParam θ₁ z - fParam θ₂ z‖ ^ 2 ∂π₂)| }

/-- **Remark (`remark:discrepancy`, `remark:discrepancy-intro`)**: for linear predictors on a
bounded parameter space `Θ`, the squared-loss discrepancy between `N(0, I_{d_x})` and
`N(0, s^2 I_{d_x})` equals `|s^2 - 1| * Metric.diam Θ ^ 2` (hence `(s^2 - 1) * Metric.diam Θ ^ 2`
for `1 ≤ s`, growing unboundedly with `s` whenever `0 < Metric.diam Θ`). -/
theorem discrepancyDist_linear_gaussian_scaling {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d_x : ℕ}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)}
    (hindep : iIndepFun (fun j ω ↦ x₁₀ ω j) μ)
    (hlaw : ∀ j : Fin d_x, HasLaw (fun ω ↦ x₁₀ ω j) (gaussianReal 0 1) μ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_x))} (hΘ : Bornology.IsBounded Θ) (s : ℝ) :
    discrepancyDist Θ linearPredictor (μ.map x₁₀) (μ.map fun ω ↦ s • x₁₀ ω) =
      |s ^ 2 - 1| * Metric.diam Θ ^ 2 := by
  have hx_meas : AEMeasurable x₁₀ μ := by
    have heq : x₁₀ = fun ω ↦ WithLp.toLp 2 (fun j ↦ x₁₀ ω j) := by ext ω j; rfl
    rw [heq]
    exact (WithLp.measurable_toLp 2 _).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ (hlaw j).aemeasurable)
  have hsx_meas : AEMeasurable (fun ω ↦ s • x₁₀ ω) μ := hx_meas.const_smul s
  have heval : ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin d_x),
      |(∫ z, ‖linearPredictor θ₁ z - linearPredictor θ₂ z‖ ^ 2 ∂(μ.map x₁₀)) -
        (∫ z, ‖linearPredictor θ₁ z - linearPredictor θ₂ z‖ ^ 2 ∂(μ.map fun ω ↦ s • x₁₀ ω))| =
        |s ^ 2 - 1| * dist θ₁ θ₂ ^ 2 := by
    intro θ₁ θ₂
    let u := θ₁ - θ₂
    have hlaw_u := hasLaw_inner_gaussianReal hindep hlaw u
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d_x) ↦
        ‖linearPredictor θ₁ z - linearPredictor θ₂ z‖ ^ 2) := by
      simp_rw [norm_linearPredictor_sub, sq_abs]
      exact (continuous_const.inner continuous_id).pow 2
    rw [integral_map hx_meas hcont.aestronglyMeasurable,
      integral_map hsx_meas hcont.aestronglyMeasurable]
    have hint1 : ∫ ω, ‖linearPredictor θ₁ (x₁₀ ω) - linearPredictor θ₂ (x₁₀ ω)‖ ^ 2 ∂μ =
        ‖u‖ ^ 2 := by
      have heq : (fun ω ↦ ‖linearPredictor θ₁ (x₁₀ ω) - linearPredictor θ₂ (x₁₀ ω)‖ ^ 2) =
          fun ω ↦ (inner ℝ u (x₁₀ ω)) ^ 2 := by
        ext ω; simp [norm_linearPredictor_sub, u]
      rw [heq, ← integral_map hlaw_u.aemeasurable (continuous_pow 2).aestronglyMeasurable,
        hlaw_u.map_eq, integral_sq_gaussianReal_zero]
      simp
    have hint2 : ∫ ω, ‖linearPredictor θ₁ (s • x₁₀ ω) - linearPredictor θ₂ (s • x₁₀ ω)‖ ^ 2 ∂μ =
        s ^ 2 * ‖u‖ ^ 2 := by
      have heq : (fun ω ↦
          ‖linearPredictor θ₁ (s • x₁₀ ω) - linearPredictor θ₂ (s • x₁₀ ω)‖ ^ 2) =
          fun ω ↦ s ^ 2 * ‖linearPredictor θ₁ (x₁₀ ω) - linearPredictor θ₂ (x₁₀ ω)‖ ^ 2 := by
        ext ω
        rw [norm_linearPredictor_sub, norm_linearPredictor_sub, inner_smul_right, sq_abs, sq_abs]
        ring
      rw [heq, integral_const_mul, hint1]
    rw [hint1, hint2, dist_eq_norm]
    have hsub : ‖u‖ ^ 2 - s ^ 2 * ‖u‖ ^ 2 = -(s ^ 2 - 1) * ‖u‖ ^ 2 := by ring
    rw [hsub, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖u‖)]
  by_cases hne : Θ.Nonempty
  · let S : Set ℝ := { d : ℝ | ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ,
      d = |(∫ z, ‖linearPredictor θ₁ z - linearPredictor θ₂ z‖ ^ 2 ∂(μ.map x₁₀)) -
        (∫ z, ‖linearPredictor θ₁ z - linearPredictor θ₂ z‖ ^ 2 ∂(μ.map fun ω ↦ s • x₁₀ ω))| }
    have hS_ne : S.Nonempty := by
      obtain ⟨θ₀, hθ₀⟩ := hne
      exact ⟨_, θ₀, hθ₀, θ₀, hθ₀, rfl⟩
    have hS_bdd : BddAbove S := by
      refine ⟨|s ^ 2 - 1| * Metric.diam Θ ^ 2, ?_⟩
      rintro _ ⟨θ₁, hθ₁, θ₂, hθ₂, rfl⟩
      rw [heval]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hΘ hθ₁ hθ₂) 2) (abs_nonneg _)
    change sSup S = |s ^ 2 - 1| * Metric.diam Θ ^ 2
    apply le_antisymm
    · refine csSup_le hS_ne ?_
      rintro _ ⟨θ₁, hθ₁, θ₂, hθ₂, rfl⟩
      rw [heval]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hΘ hθ₁ hθ₂) 2) (abs_nonneg _)
    · by_cases hs0 : |s ^ 2 - 1| = 0
      · rw [hs0, zero_mul]
        obtain ⟨θ₀, hθ₀⟩ := hne
        have h0_mem : (0 : ℝ) ∈ S := by
          refine ⟨θ₀, hθ₀, θ₀, hθ₀, ?_⟩
          rw [heval, dist_self, zero_pow two_ne_zero, mul_zero]
        exact le_csSup hS_bdd h0_mem
      · have hs_pos : 0 < |s ^ 2 - 1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hs0)
        have hU_nn : 0 ≤ sSup S := by
          obtain ⟨θ₀, hθ₀⟩ := hne
          refine le_trans ?_ (le_csSup hS_bdd ⟨θ₀, hθ₀, θ₀, hθ₀, rfl⟩)
          exact abs_nonneg _
        have hdiam_le : Metric.diam Θ ≤ Real.sqrt (sSup S / |s ^ 2 - 1|) := by
          refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
          have hmem : |s ^ 2 - 1| * dist θ₁ θ₂ ^ 2 ∈ S := ⟨θ₁, hθ₁, θ₂, hθ₂, (heval θ₁ θ₂).symm⟩
          have hle : dist θ₁ θ₂ ^ 2 ≤ sSup S / |s ^ 2 - 1| := by
            rw [le_div_iff₀ hs_pos, mul_comm]
            exact le_csSup hS_bdd hmem
          calc dist θ₁ θ₂ = Real.sqrt (dist θ₁ θ₂ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
            _ ≤ Real.sqrt (sSup S / |s ^ 2 - 1|) := Real.sqrt_le_sqrt hle
        have hsq := pow_le_pow_left₀ Metric.diam_nonneg hdiam_le 2
        rw [Real.sq_sqrt (div_nonneg hU_nn hs_pos.le), le_div_iff₀ hs_pos, mul_comm] at hsq
        exact hsq
  · have hempty : Θ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [discrepancyDist, hempty, Real.sSup_empty]

end GaussianExamples

/-! ## 4. Joint Standing-Assumptions Non-Vacuity Witness -/

section NonVacuityWitness

lemma iIndepFun_const_zero {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    iIndepFun (fun (_ : ι) (_ : Ω) ↦ (0 : ℝ)) μ := by
  rw [iIndepFun_iff]
  intro S f' hf'
  by_cases hempty : ∃ i ∈ S, f' i = ∅
  · obtain ⟨i₀, hi₀, hfi₀⟩ := hempty
    have hL : ⋂ i ∈ S, f' i = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have := Set.mem_iInter₂.mp hω i₀ hi₀
        rw [hfi₀] at this
        exact this
    rw [hL, measure_empty, eq_comm]
    exact Finset.prod_eq_zero hi₀ (by rw [hfi₀, measure_empty])
  · have huniv : ∀ i ∈ S, f' i = Set.univ := by
      intro i hi
      obtain ⟨u, _, hu⟩ := hf' i hi
      rw [← hu]
      by_cases h0 : (0 : ℝ) ∈ u
      · ext ω; simp [h0]
      · exfalso
        exact hempty ⟨i, hi, by rw [← hu]; ext ω; simp [h0]⟩
    have hL : ⋂ i ∈ S, f' i = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ Set.mem_iInter₂.mpr fun i hi ↦ by
        rw [huniv i hi]; exact Set.mem_univ ω
    rw [hL, measure_univ, eq_comm]
    exact Finset.prod_eq_one fun i hi ↦ by rw [huniv i hi, measure_univ]

lemma hasCondSubgaussianMGF_zero_const {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x m_n : ℕ} {x₁ : Fin m_n → Ω → EuclideanSpace ℝ (Fin d_x)}
    (hx₁ : ∀ i, Measurable (x₁ i)) (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ≥0) :
    HasCondSubgaussianMGF (inputSigmaAlg x₁) (inputSigmaAlg_le hx₁)
      (fun _ : Ω ↦ (0 : ℝ)) c μ where
  integrable_exp_mul _ := by
    have : IsFiniteMeasure (μ.trim (inputSigmaAlg_le hx₁)) :=
      @isFiniteMeasure_trim _ _ _ μ (inputSigmaAlg_le hx₁) inferInstance
    simp
  mgf_le := .of_forall fun ω' t ↦ by
    simp only [mgf, mul_zero, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact Real.one_le_exp (div_nonneg (mul_nonneg c.coe_nonneg (sq_nonneg t)) (by norm_num))

/-- **Joint Non-Vacuity Witness**: there exist an infinite bounded parameter space `Θ ⊂ ℝ^2` and a
2-task, 2-trajectory Gaussian continual learning model satisfying `IsDataModel`,
`IsRealizableBoundedParam`, `HasFiniteDirectMoments`, `HasUniformMomentBounds`,
`IsDirectDiffLipschitz` (under the canonical `lqTaskNorm 2` norm), and polynomial `K_G` growth
simultaneously. -/
theorem exists_joint_standing_assumptions_witness :
    ∃ (Θ : Set (EuclideanSpace ℝ (Fin 2)))
      (g : ∀ t : Fin 2, (Fin t.1 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
      (x₁ : Fin 2 → (Fin 2 → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (v : Fin 2 → Fin 2 → (Fin 2 → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 1))
      (normF : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) → ℝ)
      (K_G : ℝ → ℝ),
      let μ : Measure (Fin 2 → Fin 2 → ℝ) :=
        Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
      Θ.Infinite ∧
        IsDataModel μ g x₁ v (Real.sqrt 2) 1 ∧
        IsRealizableBoundedParam Θ linearPredictor 0 ∧
        HasFiniteDirectMoments μ (functionClass Θ linearPredictor) 0 g (x₁ 0) ∧
        HasUniformMomentBounds μ (functionClass Θ linearPredictor) 0 g (x₁ 0) (fun _ ↦ 1) ∧
        IsDirectDiffLipschitz Θ linearPredictor 0 g normF 1 1 K_G ∧
        ∀ r : ℝ, 1 ≤ r → K_G r ≤ 3 * r ^ (2 : ℝ) := by
  let μ_vec : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let μ : Measure (Fin 2 → Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ_vec
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let g : ∀ t : Fin 2, (Fin t.1 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    markovHistory (fun _ z ↦ z)
  let x₁ : Fin 2 → (Fin 2 → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ WithLp.toLp 2 (ω i)
  let v : Fin 2 → Fin 2 → (Fin 2 → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ ↦ 0
  let normF : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) → ℝ :=
    lqTaskNorm 2 g (x₁ 0) μ
  let K_G : ℝ → ℝ := fun r ↦ 1 + 2 * r ^ 2
  refine ⟨Θ, g, x₁, v, normF, K_G, ?_⟩
  have htraj_id : ∀ (t : Fin 2) (z : EuclideanSpace ℝ (Fin 2)), trajMap g t z = z := by
    rintro ⟨_ | _ | k, hk⟩ z
    · rw [trajMap_zero]
    · rw [trajMap_markovHistory_succ, trajMap_zero]
    · omega
  have hg_meas : ∀ t : Fin 2, Measurable (g t) := by
    rintro ⟨_ | _ | k, hk⟩
    · have h0 : g ⟨0, hk⟩ = fun _ ↦ 0 := by ext xs j; simp [g, markovHistory_def]
      rw [h0]; exact measurable_const
    · have h1 : g ⟨1, hk⟩ = fun xs ↦ xs ⟨0, Nat.one_pos⟩ := by
        ext xs j; simp [g, markovHistory_def]
      rw [h1]; exact measurable_pi_apply (⟨0, Nat.one_pos⟩ : Fin 1)
    · omega
  have hx₁_meas : ∀ i : Fin 2, Measurable (x₁ i) :=
    fun i ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply i)
  have hx₁_map : ∀ i : Fin 2, μ.map (fun ω ↦ ω i) = μ_vec :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ μ_vec) i).map_eq
  have hcoord_law : ∀ (i : Fin 2) (j : Fin 2),
      HasLaw (fun ω : Fin 2 → Fin 2 → ℝ ↦ x₁ i ω j) (gaussianReal 0 1) μ := by
    intro i j
    refine ⟨((measurable_pi_apply j).comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    have hcomp : (fun ω : Fin 2 → Fin 2 → ℝ ↦ x₁ i ω j) =
        (fun u : Fin 2 → ℝ ↦ u j) ∘ (fun ω : Fin 2 → Fin 2 → ℝ ↦ ω i) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i), hx₁_map i]
    exact (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) j).map_eq
  have hcoord_indep : ∀ i : Fin 2, iIndepFun (fun j ω ↦ x₁ i ω j) μ := by
    intro i
    have hpi : iIndepFun (fun j (u : Fin 2 → ℝ) ↦ u j) μ_vec :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    rw [iIndepFun_iff]
    intro S f' hf'
    choose U hU_meas hU_eq using hf'
    have hpre : ∀ j : S, f' j.1 = (fun ω : Fin 2 → Fin 2 → ℝ ↦ ω i) ⁻¹'
        ((fun u : Fin 2 → ℝ ↦ u j.1) ⁻¹' U j.1 j.2) := by
      intro ⟨j, hj⟩; rw [← hU_eq j hj]; rfl
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ μ_vec) i
    have h1 : (⋂ j ∈ S, f' j) = (fun ω : Fin 2 → Fin 2 → ℝ ↦ ω i) ⁻¹'
        (⋂ j ∈ S, (fun u : Fin 2 → ℝ ↦ u j) ⁻¹'
          (if hj : j ∈ S then U j hj else Set.univ)) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · simp only [hj, ↓reduceDIte]
        have := h j hj; rw [← hU_eq j hj] at this; exact this
      · have := h j hj; simp only [hj, ↓reduceDIte] at this
        rw [← hU_eq j hj]; exact this
    have hmeas_inter : MeasurableSet (⋂ j ∈ S, (fun u : Fin 2 → ℝ ↦ u j) ⁻¹'
        (if hj : j ∈ S then U j hj else Set.univ)) := by
      refine MeasurableSet.biInter S.countable_toSet fun j hj ↦ ?_
      simp only [hj, ↓reduceDIte]
      exact (measurable_pi_apply j) (hU_meas j hj)
    rw [h1, hmp.measure_preimage hmeas_inter.nullMeasurableSet]
    rw [(iIndepFun_iff _ _ _).mp hpi S fun j hj ↦
      ⟨if h : j ∈ S then U j h else Set.univ, by simp [hj, hU_meas j hj], rfl⟩]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [hj, ↓reduceDIte]
    have hmeas_j : MeasurableSet ((fun u : Fin 2 → ℝ ↦ u j) ⁻¹' U j hj) :=
      (measurable_pi_apply j) (hU_meas j hj)
    rw [← hmp.measure_preimage hmeas_j.nullMeasurableSet, ← hU_eq j hj]
    rfl
  have hΘ_inf : Θ.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ?_ ?_
    · intro a b hab
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
      simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
        mul_one, one_div, inv_inj] at h0
      have hab_cast : (a : ℝ) = (b : ℝ) := by linarith only [h0]
      exact Nat.cast_injective hab_cast
    · intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
      simp only [Θ, Metric.mem_closedBall, dist_zero_right, norm_smul,
        norm_euclidean_single, abs_one, mul_one,
        Real.norm_of_nonneg (one_div_nonneg.mpr hn_pos.le)]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn_pos.le
  have hdm : IsDataModel μ g x₁ v (Real.sqrt 2) 1 := by
    refine
      { sigma_nonneg := Real.sqrt_nonneg 2
        nu_nonneg := zero_le_one
        g_meas := hg_meas
        x₁_meas := hx₁_meas
        x₁_indep := (iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ_vec)
          (X := fun _ u ↦ WithLp.toLp 2 u)
          (fun _ ↦ (WithLp.measurable_toLp 2 _).aemeasurable))
        x₁_ident := fun i j ↦
          { aemeasurable_fst := (hx₁_meas i).aemeasurable
            aemeasurable_snd := (hx₁_meas j).aemeasurable
            map_eq := by
              have hi : μ.map (x₁ i) = μ_vec.map (WithLp.toLp 2) :=
                (Measure.map_map (WithLp.measurable_toLp 2 _) (measurable_pi_apply i)).symm.trans
                  (congr_arg (Measure.map (WithLp.toLp 2)) (hx₁_map i))
              have hj : μ.map (x₁ j) = μ_vec.map (WithLp.toLp 2) :=
                (Measure.map_map (WithLp.measurable_toLp 2 _) (measurable_pi_apply j)).symm.trans
                  (congr_arg (Measure.map (WithLp.toLp 2)) (hx₁_map j))
              rw [hi, hj] }
        x₁_subG := fun i ↦ by
          rw [isSubGaussianCoordVec_def]
          have hsq2 : Real.sqrt 2 ^ 2 / ((2 : ℕ) : ℝ) = 1 := by
            rw [Real.sq_sqrt (by norm_num)]; norm_num
          rw [hsq2, Real.toNNReal_one]
          exact ⟨zero_le_one, hcoord_indep i, fun j ↦
            (hasSubgaussianMGF_id_gaussianReal_zero 1).congr_identDistrib
              ⟨measurable_id.aemeasurable, (hcoord_law i j).aemeasurable,
                by rw [Measure.map_id', (hcoord_law i j).map_eq]⟩⟩
        v_meas := fun _ _ ↦ measurable_const
        v_cond_indep := .of_forall fun ω' ↦ iIndepFun_const_zero _
        v_cond_subG := fun _ _ _ ↦
          hasCondSubgaussianMGF_zero_const hx₁_meas μ (Real.toNNReal (1 ^ 2)) }
  have hΘ_param : IsRealizableBoundedParam Θ linearPredictor 0 :=
    { theta_bounded := Metric.isBounded_closedBall
      realizable := ⟨0, Metric.mem_closedBall_self zero_le_one, by
        ext z j; fin_cases j; simp [linearPredictor]⟩ }
  have hmom_u : ∀ θ : EuclideanSpace ℝ (Fin 2), ∀ t : Fin 2,
      (∫ ω, ‖directDiff (linearPredictor θ) 0 g t (x₁ 0 ω)‖ ^ 2 ∂μ = ‖θ‖ ^ 2) ∧
        (∫ ω, ‖directDiff (linearPredictor θ) 0 g t (x₁ 0 ω)‖ ^ 4 ∂μ = 3 * ‖θ‖ ^ 4) ∧
        Integrable (fun ω ↦ ‖directDiff (linearPredictor θ) 0 g t (x₁ 0 ω)‖ ^ 2) μ ∧
        Integrable (fun ω ↦ ‖directDiff (linearPredictor θ) 0 g t (x₁ 0 ω)‖ ^ 4) μ := by
    intro θ t
    have hlaw_θ := hasLaw_inner_gaussianReal (hcoord_indep 0) (hcoord_law 0) θ
    have hnorm_θ : ∀ ω, ‖directDiff (linearPredictor θ) 0 g t (x₁ 0 ω)‖ =
        |inner ℝ θ (x₁ 0 ω)| := fun ω ↦ by
      have h0 : (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) = linearPredictor 0 := by
        ext z j; fin_cases j; simp [linearPredictor]
      rw [h0, directDiff_eq, htraj_id, norm_linearPredictor_sub, sub_zero]
    have heq2 : (fun ω ↦ ‖directDiff (linearPredictor θ) 0 g t (x₁ 0 ω)‖ ^ 2) =
        fun ω ↦ (inner ℝ θ (x₁ 0 ω)) ^ 2 := by
      ext ω; simp [hnorm_θ ω]
    have heq4 : (fun ω ↦ ‖directDiff (linearPredictor θ) 0 g t (x₁ 0 ω)‖ ^ 4) =
        fun ω ↦ (inner ℝ θ (x₁ 0 ω)) ^ 4 := by
      ext ω
      rw [hnorm_θ ω]
      have hsq : |inner ℝ θ (x₁ 0 ω)| ^ 4 = (|inner ℝ θ (x₁ 0 ω)| ^ 2) ^ 2 := by ring
      rw [hsq, sq_abs]; ring
    have hint_id2 : Integrable (fun r : ℝ ↦ r ^ 2)
        (gaussianReal 0 (NNReal.mk (‖θ‖ ^ 2) (sq_nonneg _) * 1)) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have hint_id4 : Integrable (fun r : ℝ ↦ r ^ 4)
        (gaussianReal 0 (NNReal.mk (‖θ‖ ^ 2) (sq_nonneg _) * 1)) := by
      have hm4 :=
        (memLp_id_gaussianReal (μ := 0) (v := NNReal.mk (‖θ‖ ^ 2) (sq_nonneg _) * 1)
          4).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
      refine hm4.congr (.of_forall fun r ↦ ?_)
      have h4 : |r| ^ 4 = (|r| ^ 2) ^ 2 := by ring
      simp only [id_eq, Real.norm_eq_abs]
      rw [h4, sq_abs]; ring
    have hint2 : Integrable (fun ω ↦ ‖directDiff (linearPredictor θ) 0 g t (x₁ 0 ω)‖ ^ 2) μ := by
      have h := hlaw_θ.map_eq ▸ hint_id2
      exact ((integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        hlaw_θ.aemeasurable).mp h).congr
        (.of_forall fun ω ↦ by dsimp [Function.comp]; rw [hnorm_θ ω, sq_abs])
    have hint4 : Integrable (fun ω ↦ ‖directDiff (linearPredictor θ) 0 g t (x₁ 0 ω)‖ ^ 4) μ := by
      have h := hlaw_θ.map_eq ▸ hint_id4
      exact ((integrable_map_measure (continuous_pow 4).aestronglyMeasurable
        hlaw_θ.aemeasurable).mp h).congr
        (.of_forall fun ω ↦ (congr_fun heq4 ω).symm)
    refine ⟨?_, ?_, hint2, hint4⟩
    · rw [heq2, ← integral_map hlaw_θ.aemeasurable (continuous_pow 2).aestronglyMeasurable,
        hlaw_θ.map_eq, integral_sq_gaussianReal_zero]
      simp
    · rw [heq4, ← integral_map hlaw_θ.aemeasurable (continuous_pow 4).aestronglyMeasurable,
        hlaw_θ.map_eq, integral_pow_four_gaussianReal_zero]
      simp only [NNReal.coe_mul, NNReal.coe_one, NNReal.coe_mk]; ring
  have hmom : HasFiniteDirectMoments μ (functionClass Θ linearPredictor) 0 g (x₁ 0) := by
    refine
      { directDiff_meas := fun f hf t ↦ by
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          have hcont : Continuous (directDiff (linearPredictor θ) 0 g t) := by
            have heq : directDiff (linearPredictor θ) 0 g t = linearPredictor θ := by
              ext z j; rw [directDiff_eq, htraj_id]; simp
            rw [heq]
            exact continuous_euclidean_single_zero.comp (continuous_const.inner continuous_id)
          exact hcont.measurable
        fourth_integrable := fun f hf t ↦ by
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          exact (hmom_u θ t).2.2.2
        second_integrable := fun f hf t ↦ by
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          exact (hmom_u θ t).2.2.1
        second_pos := fun f hf hne t ↦ by
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          have hθ_ne : θ ≠ 0 := by
            intro h0; subst h0
            exact hne (by ext z j; fin_cases j; simp [linearPredictor])
          rw [(hmom_u θ t).1]
          exact sq_pos_of_pos (norm_pos_iff.mpr hθ_ne) }
  have hunif : HasUniformMomentBounds μ (functionClass Θ linearPredictor) 0 g (x₁ 0)
      (fun _ ↦ 1) := by
    refine
      { m2_bddAbove := ⟨1, ?_⟩
        kappa_bddAbove := ⟨Real.sqrt 3, ?_⟩ }
    · intro r hr
      rcases (mem_secondMomentSet).mp hr with ⟨f, hf, t, _, rfl⟩
      rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
      rw [(hmom_u θ t).1]
      have hle1 : ‖θ‖ ≤ 1 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ
      nlinarith [norm_nonneg θ]
    · intro r hr
      rcases (mem_kurtosisRatioSet).mp hr with ⟨f, hf, hne, t, _, rfl⟩
      rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
      have hθ_ne : θ ≠ 0 := by
        intro h0; subst h0
        exact hne (by ext z j; fin_cases j; simp [linearPredictor])
      have hpos : 0 < ‖θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hθ_ne)
      rw [(hmom_u θ t).2.1, (hmom_u θ t).1]
      have h4sq : 3 * ‖θ‖ ^ 4 = 3 * (‖θ‖ ^ 2) ^ 2 := by ring
      rw [h4sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hpos.le,
        mul_div_cancel_right₀ _ hpos.ne']
  have hnormF_linear : ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin 2),
      normF (linearPredictor θ₁ - linearPredictor θ₂) = ‖θ₁ - θ₂‖ := by
    intro θ₁ θ₂
    dsimp [normF]
    rw [lqTaskNorm_def]
    have hterm : ∀ t : Fin 2,
        (∫ ω, (∑ j : Fin 1,
          |(linearPredictor θ₁ - linearPredictor θ₂) (trajMap g t (x₁ 0 ω)) j| ^ (2 : ℝ)) ∂μ) ^
          (1 / (2 : ℝ)) = ‖θ₁ - θ₂‖ := by
      intro t
      have hint_eq : (fun ω ↦ ∑ j : Fin 1,
            |(linearPredictor θ₁ - linearPredictor θ₂) (trajMap g t (x₁ 0 ω)) j| ^ (2 : ℝ)) =
          fun ω ↦ ‖directDiff (linearPredictor (θ₁ - θ₂)) 0 g t (x₁ 0 ω)‖ ^ 2 := by
        ext ω
        rw [Fin.sum_univ_one, htraj_id, directDiff_eq, htraj_id, Pi.sub_apply, Pi.zero_apply,
          sub_zero]
        simp [linearPredictor, inner_sub_left]
      rw [hint_eq, (hmom_u (θ₁ - θ₂) t).1, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    simp_rw [hterm]
    simp
  have hlip : IsDirectDiffLipschitz Θ linearPredictor 0 g normF 1 1 K_G := by
    refine
      { normF_nonneg := lqTaskNorm_nonneg 2 g (x₁ 0) μ
        normF_neg := lqTaskNorm_neg 2 g (x₁ 0) μ
        L_F_pos := zero_lt_one
        L_G_pos := zero_lt_one
        K_G_nonneg := fun r _ ↦ by dsimp [K_G]; linarith [sq_nonneg r]
        fParam_lipschitz := fun θ _ θ' _ ↦ by rw [hnormF_linear, one_mul]
        directDiff_lipschitz_z := fun f hf t z z' ↦ by
          rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
          have hθ_le : ‖θ‖ ≤ 1 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ
          have hrew : ‖directDiff (linearPredictor θ) 0 g t z -
              directDiff (linearPredictor θ) 0 g t z'‖ = |inner ℝ θ (z - z')| := by
            rw [directDiff_eq, directDiff_eq, htraj_id, htraj_id, Pi.zero_apply, Pi.zero_apply,
              sub_zero, sub_zero]
            have hsub : linearPredictor θ z - linearPredictor θ z' =
                EuclideanSpace.single 0 (inner ℝ θ (z - z')) := by
              ext j; fin_cases j; simp [linearPredictor, inner_sub_right]
            rw [hsub, norm_euclidean_single]
          rw [hrew, one_mul]
          exact (abs_real_inner_le_norm θ (z - z')).trans
            (by nlinarith [norm_nonneg (z - z')])
        directDiff_lipschitz_f := fun r hr f hf f' hf' t z hz ↦ by
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          rcases (mem_functionClass).mp hf' with ⟨θ', _, rfl⟩
          rw [hnormF_linear]
          have hrew : ‖directDiff (linearPredictor θ) 0 g t z -
              directDiff (linearPredictor θ') 0 g t z‖ = |inner ℝ (θ - θ') z| := by
            rw [directDiff_eq, directDiff_eq, htraj_id, Pi.zero_apply, sub_zero, sub_zero,
              norm_linearPredictor_sub]
          rw [hrew]
          have hr_le : r ≤ K_G r := by
            dsimp [K_G]; nlinarith [sq_nonneg (r - 1 / 2)]
          calc |inner ℝ (θ - θ') z|
              ≤ ‖θ - θ'‖ * ‖z‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖θ - θ'‖ * r := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
            _ = r * ‖θ - θ'‖ := mul_comm _ _
            _ ≤ K_G r * ‖θ - θ'‖ := mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)
        directDiff_sq_lipschitz_f := fun r hr f hf f' hf' t z hz ↦ by
          rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
          rcases (mem_functionClass).mp hf' with ⟨θ', hθ', rfl⟩
          rw [hnormF_linear]
          have hθ_le : ‖θ‖ ≤ 1 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ
          have hθ'_le : ‖θ'‖ ≤ 1 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ'
          have h1 : ‖directDiff (linearPredictor θ) 0 g t z‖ = |inner ℝ θ z| := by
            rw [directDiff_eq, htraj_id, Pi.zero_apply, sub_zero, linearPredictor,
              norm_euclidean_single]
          have h2 : ‖directDiff (linearPredictor θ') 0 g t z‖ = |inner ℝ θ' z| := by
            rw [directDiff_eq, htraj_id, Pi.zero_apply, sub_zero, linearPredictor,
              norm_euclidean_single]
          rw [h1, h2, sq_abs, sq_abs]
          have hfac : inner ℝ θ z ^ 2 - inner ℝ θ' z ^ 2 =
              inner ℝ (θ - θ') z * inner ℝ (θ + θ') z := by
            rw [inner_sub_left, inner_add_left]; ring
          have hsum_le : |inner ℝ (θ + θ') z| ≤ 2 * r := by
            calc |inner ℝ (θ + θ') z|
                ≤ ‖θ + θ'‖ * ‖z‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖θ‖ + ‖θ'‖) * r :=
                  mul_le_mul (norm_add_le _ _) hz (norm_nonneg _)
                    (add_nonneg (norm_nonneg _) (norm_nonneg _))
              _ ≤ 2 * r := by nlinarith
          have hdiff_le : |inner ℝ (θ - θ') z| ≤ r * ‖θ - θ'‖ := by
            calc |inner ℝ (θ - θ') z|
                ≤ ‖θ - θ'‖ * ‖z‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖θ - θ'‖ * r := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
              _ = r * ‖θ - θ'‖ := mul_comm _ _
          calc |inner ℝ θ z ^ 2 - inner ℝ θ' z ^ 2|
              = |inner ℝ (θ - θ') z| * |inner ℝ (θ + θ') z| := by rw [hfac, abs_mul]
            _ ≤ (r * ‖θ - θ'‖) * (2 * r) :=
                mul_le_mul hdiff_le hsum_le (abs_nonneg _) (mul_nonneg hr (norm_nonneg _))
            _ = (2 * r ^ 2) * ‖θ - θ'‖ := by ring
            _ ≤ K_G r * ‖θ - θ'‖ :=
                mul_le_mul_of_nonneg_right (by dsimp [K_G]; linarith) (norm_nonneg _) }
  refine ⟨hΘ_inf, hdm, hΘ_param, hmom, hunif, hlip, fun r hr ↦ ?_⟩
  rw [Real.rpow_two]
  dsimp [K_G]
  nlinarith

end NonVacuityWitness

end Papers.arxiv_2604_17578
