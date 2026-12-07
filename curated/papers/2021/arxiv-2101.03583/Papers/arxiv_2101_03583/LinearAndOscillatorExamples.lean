module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changxin Qiu, Aaron Bendickson, Joshua
   Kalyanapu, Jue Yan, "Accuracy and Architecture Studies of Residual Neural Network solving
   Ordinary Differential Equations", arXiv:2101.03583, https://arxiv.org/abs/2101.03583.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03583.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Linear Systems, Damped Pendulum, Multi-Equilibrium, and Unit-Disk Barrier ODE Examples

This module formalizes Section 4 (Examples 4.1–4.4) of Changxin Qiu, Aaron Bendickson, Joshua
Kalyanapu, and Jue Yan, *Accuracy and Architecture Studies of Residual Neural Network solving
Ordinary Differential Equations* (`arXiv:2101.03583v1`,
`Accuracy_and_architecture_studies_of_DNN.tex`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Planar vector constructor and norm identities: `vec2`, `vec2_eta`, `norm_sq_fin_two`.
- Linear ODEs and 1-hidden-layer ReLU `ResNet` realizability: `linearODEField`,
  `ResNet.ofAffineResidual`, `ResNet.RealizesExact`,
  `exists_rectArch_one_exact_forwardEuler_linearODE`, `exists_rectArch_one_exact_rk2_linearODE`,
  `exists_rectArch_one_exact_rk4_linearODE`, `exists_rectArch_one_exact_flow_linearODE`, and all
  six planar linear benchmark systems.
- Damped pendulum and Lyapunov dissipation: `dampedPendulumField`, `pendulumEnergy`,
  `hasDerivAt_pendulumEnergy_along`, `antitone_pendulumEnergy_along`.
- Four-critical-point nonlinear system: `fourCritField`, `fourCritField_eq_zero_iff`,
  `fourCritJacobian`, `hasFDerivAt_fourCritField`, `fourCritJacobian_classifications`.
- Cubic unit-circle barrier system: `unitDiskBarrierField`, `unitCircleBarrier`,
  `hasDerivAt_norm_sq_along_unitDiskBarrier`, `mem_unitCircleBarrier_iff_along`,
  `norm_le_one_iff_along`, `unitDiskForwardOrbit`, `strictAntiOn_and_tendsto_norm_of_one_lt_norm`.

## Source correspondence

- Section 4, Example 4.1 (``, ``, Table 1 ``),
  Example 4.2 (``, ``), Example 4.3 (``), and
  Example 4.4 (``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03583

open scoped ContDiff

/-! ### Planar State Space Constructor and Coordinate Calculus Helpers -/

/-- Explicit constructor for a planar vector `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
theorem vec2_def : vec2 = fun a b ↦ WithLp.toLp 2 ![a, b] := by rfl
@[simp, grind =] theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := by rfl
@[simp, grind =] theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := by rfl
@[simp, grind =] theorem ofLp_vec2 (a b : ℝ) : (vec2 a b).ofLp = ![a, b] := by rfl
@[simp, grind =] theorem vec2_zero_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_eta (x : EuclideanSpace ℝ (Fin 2)) : vec2 (x 0) (x 1) = x := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_ext_iff {a₁ b₁ a₂ b₂ : ℝ} :
    vec2 a₁ b₁ = vec2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
    by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩,
    fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩
theorem eq_vec2_iff {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} :
    x = vec2 a b ↔ x 0 = a ∧ x 1 = b := by rw [← vec2_eta x, vec2_ext_iff, vec2_eta]
theorem norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_two]
@[simp, grind =] theorem norm_sq_vec2 (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sq_fin_two, vec2_zero, vec2_one]

private lemma vec2_eq_smul_single (a b : ℝ) :
    vec2 a b = a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma contDiff_coord {n : ℕ} {k : WithTop ℕ∞} (i : Fin n) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x ↦ vec2 (f x) (g x)) :=
  (show (fun x ↦ vec2 (f x) (g x)) = fun x ↦
    f x • EuclideanSpace.single 0 (1 : ℝ) + g x • EuclideanSpace.single 1 (1 : ℝ) by
      ext x i; rw [vec2_eq_smul_single]) ▸ (hf.smul contDiff_const).add (hg.smul contDiff_const)

private lemma hasDerivAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hx : HasDerivAt x v t) (i : Fin n) :
    HasDerivAt (fun s ↦ x s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s ↦ vec2 (f s) (g s)) (vec2 f' g') t := by
  rw [show (fun s ↦ vec2 (f s) (g s)) = fun s ↦
    f s • EuclideanSpace.single 0 (1 : ℝ) + g s • EuclideanSpace.single 1 (1 : ℝ) by
      ext s i; rw [vec2_eq_smul_single], vec2_eq_smul_single]
  exact (hf.smul_const _).add (hg.smul_const _)

/-! ### Linear ODE Systems and Exact Single-Hidden-Layer ReLU ResNet Realizability -/

section LinearODE
variable {n : ℕ}

/-- Autonomous linear ODE vector field `x ↦ A x + b` on `EuclideanSpace ℝ (Fin n)`. -/
def linearODEField (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A.mulVec x.ofLp) + b
theorem linearODEField_def (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    linearODEField A b = fun x ↦ WithLp.toLp 2 (A.mulVec x.ofLp) + b := by rfl
@[simp, grind =] theorem linearODEField_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    linearODEField A b x = WithLp.toLp 2 (A.mulVec x.ofLp) + b := by rfl

theorem linearODEField_eq_toEuclideanCLM_add (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    linearODEField A b x = Matrix.toEuclideanCLM (𝕜 := ℝ) A x + b := by
  ext i; simp [linearODEField_apply, Matrix.ofLp_toEuclideanCLM]

theorem contDiff_linearODEField (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (linearODEField A b) :=
  funext (linearODEField_eq_toEuclideanCLM_add A b) ▸
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).contDiff.add contDiff_const

theorem exists_lipschitzWith_linearODEField (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : ∃ K : NNReal, LipschitzWith K (linearODEField A b) := by
  refine ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖₊, lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_⟩
  rw [linearODEField_eq_toEuclideanCLM_add, linearODEField_eq_toEuclideanCLM_add,
    add_sub_add_right_eq_sub, ← map_sub]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (x - y)

theorem existsUnique_isAutonomousIVPSolution_linearODEField (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! x : ℝ → EuclideanSpace ℝ (Fin n), IsAutonomousIVPSolution (linearODEField A b) t₀ x₀ x :=
  let ⟨_, hK⟩ := exists_lipschitzWith_linearODEField A b
  existsUnique_isAutonomousIVPSolution hK t₀ x₀

/-- Explicit 1-hidden-layer, width-`2 * n` ReLU `ResNet n` realizing `x ↦ M x + c` on `ℝ^n`. -/
noncomputable def ResNet.ofAffineResidual (M : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : ResNet n where
  core := NeuralNetwork.ANN.mk n n <| NeuralNetwork.ANNChain.cons
    ⟨Matrix.of fun (k : Fin (2 * n)) (j : Fin n) ↦
      (if ((finProdFinEquiv (m := 2) (n := n)).symm k).1 = 0 then (1 : ℝ) else -1) *
        (if ((finProdFinEquiv (m := 2) (n := n)).symm k).2 = j then 1 else 0), 0⟩
    (NeuralNetwork.ANNChain.single
      ⟨Matrix.of fun (i : Fin n) (k : Fin (2 * n)) ↦
        (if ((finProdFinEquiv (m := 2) (n := n)).symm k).1 = 0 then (1 : ℝ) else -1) *
          M i ((finProdFinEquiv (m := 2) (n := n)).symm k).2, c.ofLp⟩)
  inDim_eq := rfl
  outDim_eq := rfl
  one_le_hiddenLength := by simp [NeuralNetwork.ANN.hiddenLength_def]

theorem ResNet.hasRectArch_ofAffineResidual (M : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : (ResNet.ofAffineResidual M c).HasRectArch 1 (2 * n) := by
  simp [ResNet.hasRectArch_iff, ResNet.ofAffineResidual]

@[grind =] theorem ResNet.evalResidual_ofAffineResidual (M : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    (ResNet.ofAffineResidual M c).evalResidual x = WithLp.toLp 2 (M.mulVec x.ofLp) + c := by
  ext i; rw [ResNet.evalResidual_apply, NeuralNetwork.ANN.realizeEuclidVec_apply]
  simp only [ResNet.ofAffineResidual, NeuralNetwork.ANN.realizeAt_rfl,
    NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
    NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.zero_apply, add_zero, WithLp.ofLp_add]
  rw [← (finProdFinEquiv (m := 2) (n := n)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Equiv.symm_apply_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, mul_ite, ite_mul, mul_one, one_mul, neg_one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ]
  have hsum : (∑ j : Fin n, M i j * NeuralNetwork.relu (x.ofLp j)) +
      ∑ j : Fin n, -M i j * NeuralNetwork.relu (-x.ofLp j) = ∑ j : Fin n, M i j * x.ofLp j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      linear_combination M i j * NeuralNetwork.relu_sub_relu_neg (x.ofLp j)
  change _ = (M.mulVec x.ofLp) i + c.ofLp i
  simp only [Matrix.mulVec, dotProduct]; linarith [hsum]

@[grind =] theorem ResNet.step_ofAffineResidual (M : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    (ResNet.ofAffineResidual M c).step x = x + (WithLp.toLp 2 (M.mulVec x.ofLp) + c) := by
  rw [ResNet.step_apply, ResNet.evalResidual_ofAffineResidual]

/-- Exact global realization of a target operator `T` by `Θ.step` with zero training loss. -/
def ResNet.RealizesExact (Θ : ResNet n)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ x, Θ.step x = T x) ∧ (∀ x, Θ.pairSqLoss x (T x) = 0) ∧
    ∀ (J : ℕ) (y₁ : Fin J → EuclideanSpace ℝ (Fin n)), Θ.meanSqLoss y₁ (fun j ↦ T (y₁ j)) = 0
theorem ResNet.realizesExact_def (Θ : ResNet n)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Θ.RealizesExact T =
      ((∀ x, Θ.step x = T x) ∧ (∀ x, Θ.pairSqLoss x (T x) = 0) ∧
        ∀ (J : ℕ) (y₁ : Fin J → EuclideanSpace ℝ (Fin n)),
          Θ.meanSqLoss y₁ (fun j ↦ T (y₁ j)) = 0) := by rfl
@[simp, grind =] theorem ResNet.realizesExact_iff {Θ : ResNet n}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} : Θ.RealizesExact T ↔
      (∀ x, Θ.step x = T x) ∧ (∀ x, Θ.pairSqLoss x (T x) = 0) ∧
        ∀ (J : ℕ) (y₁ : Fin J → EuclideanSpace ℝ (Fin n)),
          Θ.meanSqLoss y₁ (fun j ↦ T (y₁ j)) = 0 := by rfl

private def HasLinearPart (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x, T x = L x + T 0

private lemma hasLinearPart_id : HasLinearPart (fun x : EuclideanSpace ℝ (Fin n) ↦ x) :=
  ⟨LinearMap.id, fun x ↦ by simp⟩

private lemma hasLinearPart_linearODEField (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : HasLinearPart (linearODEField A b) :=
  ⟨Matrix.toEuclideanLin A, fun x ↦ by
    rw [linearODEField_eq_toEuclideanCLM_add, linearODEField_eq_toEuclideanCLM_add, map_zero,
      zero_add, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl⟩

private lemma HasLinearPart.add {T₁ T₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : HasLinearPart T₁) (h₂ : HasLinearPart T₂) : HasLinearPart (fun x ↦ T₁ x + T₂ x) := by
  rcases h₁ with ⟨L₁, hL₁⟩; rcases h₂ with ⟨L₂, hL₂⟩
  exact ⟨L₁ + L₂, fun x ↦ by dsimp only; rw [hL₁ x, hL₂ x]; simp only [LinearMap.add_apply]; abel⟩

private lemma HasLinearPart.sub {T₁ T₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : HasLinearPart T₁) (h₂ : HasLinearPart T₂) : HasLinearPart (fun x ↦ T₁ x - T₂ x) := by
  rcases h₁ with ⟨L₁, hL₁⟩; rcases h₂ with ⟨L₂, hL₂⟩
  exact ⟨L₁ - L₂, fun x ↦ by dsimp only; rw [hL₁ x, hL₂ x]; simp only [LinearMap.sub_apply]; abel⟩

private lemma HasLinearPart.smul (r : ℝ)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : HasLinearPart T) :
    HasLinearPart (fun x ↦ r • T x) := by
  rcases hT with ⟨L, hL⟩; exact ⟨r • L, fun x ↦ by simp [hL x, smul_add]⟩

private lemma HasLinearPart.comp {T₁ T₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : HasLinearPart T₁) (h₂ : HasLinearPart T₂) : HasLinearPart (fun x ↦ T₁ (T₂ x)) := by
  rcases h₁ with ⟨L₁, hL₁⟩; rcases h₂ with ⟨L₂, hL₂⟩
  refine ⟨L₁.comp L₂, fun x ↦ ?_⟩
  dsimp only; rw [hL₂ x, hL₁, map_add, add_assoc, ← hL₁ (T₂ 0)]; rfl

private lemma exists_rectArch_one_of_hasLinearPart
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : HasLinearPart T) :
    ∃ Θ : ResNet n, Θ.HasRectArch 1 (2 * n) ∧ Θ.RealizesExact T := by
  rcases hT with ⟨L, hL⟩
  let D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := L - LinearMap.id
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.toEuclideanLin.symm D
  have hstep : ∀ x, (ResNet.ofAffineResidual M (T 0)).step x = T x := fun x ↦ by
    have hm : Matrix.toEuclideanLin M x = D x := by simp [M]
    have hM : WithLp.toLp 2 (M.mulVec x.ofLp) = D x := by
      rw [← hm, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; ext i
      simp [Matrix.ofLp_toEuclideanCLM]
    rw [ResNet.step_ofAffineResidual, hM]; simp only [D, LinearMap.sub_apply, LinearMap.id_apply]
    rw [hL x]; abel
  have hloss : ∀ x, (ResNet.ofAffineResidual M (T 0)).pairSqLoss x (T x) = 0 := fun x ↦ by
    rw [ResNet.pairSqLoss_apply, hstep x, sub_self, norm_zero, sq, mul_zero]
  refine ⟨ResNet.ofAffineResidual M (T 0), ResNet.hasRectArch_ofAffineResidual M (T 0),
    ResNet.realizesExact_iff.mpr ⟨hstep, hloss, fun J y₁ ↦ ?_⟩⟩
  rw [ResNet.meanSqLoss_apply, Finset.sum_eq_zero fun j _ ↦ hloss (y₁ j), mul_zero]

theorem exists_rectArch_one_exact_forwardEuler_linearODE
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (t₀ Δ : ℝ) :
    ∃ Θ : ResNet n, Θ.HasRectArch 1 (2 * n) ∧
      Θ.RealizesExact (forwardEulerTarget (toNonauto (linearODEField A b)) t₀ Δ) := by
  refine exists_rectArch_one_of_hasLinearPart ?_
  rw [show forwardEulerTarget (toNonauto (linearODEField A b)) t₀ Δ =
    fun x ↦ x + Δ • linearODEField A b x by ext x; simp [forwardEulerTarget_apply]]
  exact hasLinearPart_id.add ((hasLinearPart_linearODEField A b).smul Δ)

theorem exists_rectArch_one_exact_rk2_linearODE
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (t₀ Δ : ℝ) :
    ∃ Θ : ResNet n, Θ.HasRectArch 1 (2 * n) ∧
      Θ.RealizesExact (rk2Target (toNonauto (linearODEField A b)) t₀ Δ) := by
  have hF := hasLinearPart_linearODEField A b
  have hk₁ : HasLinearPart (rk2Stage1 (toNonauto (linearODEField A b)) t₀) := by
    rw [show rk2Stage1 (toNonauto (linearODEField A b)) t₀ = linearODEField A b by ext x; simp]
    exact hF
  have hk₂ : HasLinearPart (rk2Stage2 (toNonauto (linearODEField A b)) t₀ Δ) := by
    rw [show rk2Stage2 (toNonauto (linearODEField A b)) t₀ Δ = fun y₁ ↦
      linearODEField A b (y₁ + Δ • rk2Stage1 (toNonauto (linearODEField A b)) t₀ y₁) by
        ext y₁; simp]
    exact hF.comp (hasLinearPart_id.add (hk₁.smul Δ))
  refine exists_rectArch_one_of_hasLinearPart ?_
  rw [show rk2Target (toNonauto (linearODEField A b)) t₀ Δ = fun y₁ ↦
    y₁ + Δ • ((1 / 2 : ℝ) • rk2Stage1 (toNonauto (linearODEField A b)) t₀ y₁ +
      (1 / 2 : ℝ) • rk2Stage2 (toNonauto (linearODEField A b)) t₀ Δ y₁) by
    ext y₁; rw [rk2Target_apply, rk2Increment_apply]]
  exact hasLinearPart_id.add (((hk₁.smul (1 / 2 : ℝ)).add (hk₂.smul (1 / 2 : ℝ))).smul Δ)

theorem exists_rectArch_one_exact_rk4_linearODE
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (t₀ Δ : ℝ) :
    ∃ Θ : ResNet n, Θ.HasRectArch 1 (2 * n) ∧
      Θ.RealizesExact (rk4Target (toNonauto (linearODEField A b)) t₀ Δ) := by
  have hF := hasLinearPart_linearODEField A b
  have hk₁ : HasLinearPart (rk4Stage1 (toNonauto (linearODEField A b)) t₀) := by
    rw [show rk4Stage1 (toNonauto (linearODEField A b)) t₀ = linearODEField A b by ext x; simp]
    exact hF
  have hk₂ : HasLinearPart (rk4Stage2 (toNonauto (linearODEField A b)) t₀ Δ) := by
    rw [show rk4Stage2 (toNonauto (linearODEField A b)) t₀ Δ = fun y₁ ↦
      linearODEField A b (y₁ + (Δ / 3) • rk4Stage1 (toNonauto (linearODEField A b)) t₀ y₁) by
        ext y₁; simp]
    exact hF.comp (hasLinearPart_id.add (hk₁.smul (Δ / 3)))
  have hk₃ : HasLinearPart (rk4Stage3 (toNonauto (linearODEField A b)) t₀ Δ) := by
    rw [show rk4Stage3 (toNonauto (linearODEField A b)) t₀ Δ = fun y₁ ↦
      linearODEField A b (y₁ - (Δ / 3) • rk4Stage1 (toNonauto (linearODEField A b)) t₀ y₁ +
        Δ • rk4Stage2 (toNonauto (linearODEField A b)) t₀ Δ y₁) by ext y₁; simp]
    exact hF.comp ((hasLinearPart_id.sub (hk₁.smul (Δ / 3))).add (hk₂.smul Δ))
  have hk₄ : HasLinearPart (rk4Stage4 (toNonauto (linearODEField A b)) t₀ Δ) := by
    rw [show rk4Stage4 (toNonauto (linearODEField A b)) t₀ Δ = fun y₁ ↦
      linearODEField A b (y₁ + Δ • rk4Stage1 (toNonauto (linearODEField A b)) t₀ y₁ -
        Δ • rk4Stage2 (toNonauto (linearODEField A b)) t₀ Δ y₁ +
        Δ • rk4Stage3 (toNonauto (linearODEField A b)) t₀ Δ y₁) by ext y₁; simp]
    exact hF.comp (((hasLinearPart_id.add (hk₁.smul Δ)).sub (hk₂.smul Δ)).add (hk₃.smul Δ))
  refine exists_rectArch_one_of_hasLinearPart ?_
  rw [show rk4Target (toNonauto (linearODEField A b)) t₀ Δ = fun y₁ ↦
    y₁ + Δ • ((1 / 8 : ℝ) • (rk4Stage1 (toNonauto (linearODEField A b)) t₀ y₁ +
      (3 : ℝ) • rk4Stage2 (toNonauto (linearODEField A b)) t₀ Δ y₁ +
      (3 : ℝ) • rk4Stage3 (toNonauto (linearODEField A b)) t₀ Δ y₁ +
      rk4Stage4 (toNonauto (linearODEField A b)) t₀ Δ y₁)) by
    ext y₁; rw [rk4Target_apply, rk4Increment_apply]]
  exact hasLinearPart_id.add
    ((((hk₁.add (hk₂.smul 3)).add (hk₃.smul 3)).add hk₄).smul (1 / 8 : ℝ) |>.smul Δ)

theorem exists_rectArch_one_exact_flow_linearODE
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) {K : NNReal}
    (hf : LipschitzWith K (linearODEField A b)) (Δ : ℝ) :
    ∃ Θ : ResNet n, Θ.HasRectArch 1 (2 * n) ∧
      Θ.RealizesExact (TauCeti.flowOfLipschitz (linearODEField A b) hf Δ) := by
  obtain ⟨K₀, hf₀⟩ := exists_lipschitzWith_linearODEField A 0
  have hlin_0 : ∀ u, linearODEField A 0 u = Matrix.toEuclideanCLM (𝕜 := ℝ) A u := fun u ↦ by
    rw [linearODEField_eq_toEuclideanCLM_add, add_zero]
  have hlin_sub : ∀ x y, linearODEField A b x - linearODEField A b y = linearODEField A 0 (x - y) :=
    fun x y ↦ by rw [linearODEField_eq_toEuclideanCLM_add, linearODEField_eq_toEuclideanCLM_add,
      hlin_0, add_sub_add_right_eq_sub, map_sub]
  have hdiff_eq : ∀ x t, TauCeti.flowOfLipschitz (linearODEField A b) hf t x -
      TauCeti.flowOfLipschitz (linearODEField A b) hf t 0 =
        TauCeti.flowOfLipschitz (linearODEField A 0) hf₀ t x := fun x t ↦ by
    have hsol : IsAutonomousIVPSolution (linearODEField A 0) 0 x fun s ↦
        TauCeti.flowOfLipschitz (linearODEField A b) hf s x -
          TauCeti.flowOfLipschitz (linearODEField A b) hf s 0 :=
      isAutonomousIVPSolution_iff.mpr ⟨by simp, fun s ↦ hlin_sub _ _ ▸
        (TauCeti.hasDerivAt_flowOfLipschitz hf x s).sub
          (TauCeti.hasDerivAt_flowOfLipschitz hf 0 s)⟩
    simpa using eq_shifted_flowOfLipschitz hf₀ hsol t
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ TauCeti.flowOfLipschitz (linearODEField A 0) hf₀ Δ x
      map_add' := fun x y ↦ by
        have hsol : IsAutonomousIVPSolution (linearODEField A 0) 0 (x + y) fun s ↦
            TauCeti.flowOfLipschitz (linearODEField A 0) hf₀ s x +
              TauCeti.flowOfLipschitz (linearODEField A 0) hf₀ s y :=
          isAutonomousIVPSolution_iff.mpr ⟨by simp, fun s ↦ by
            rw [hlin_0, map_add, ← hlin_0, ← hlin_0]
            exact (TauCeti.hasDerivAt_flowOfLipschitz hf₀ x s).add
              (TauCeti.hasDerivAt_flowOfLipschitz hf₀ y s)⟩
        simpa using (eq_shifted_flowOfLipschitz hf₀ hsol Δ).symm
      map_smul' := fun r x ↦ by
        have hsol : IsAutonomousIVPSolution (linearODEField A 0) 0 (r • x) fun s ↦
            r • TauCeti.flowOfLipschitz (linearODEField A 0) hf₀ s x :=
          isAutonomousIVPSolution_iff.mpr ⟨by simp, fun s ↦ by
            rw [hlin_0, map_smul, ← hlin_0]
            exact (TauCeti.hasDerivAt_flowOfLipschitz hf₀ x s).const_smul r⟩
        simpa using (eq_shifted_flowOfLipschitz hf₀ hsol Δ).symm }
  exact exists_rectArch_one_of_hasLinearPart ⟨L, fun x ↦ by
    change _ = TauCeti.flowOfLipschitz (linearODEField A 0) hf₀ Δ x + _
    rw [← hdiff_eq x Δ, sub_add_cancel]⟩

end LinearODE

/-! ### Planar Linear Benchmark Systems and Spectral Classifications -/

private lemma linearODEField_fin_two_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) ℝ)
    (b x : EuclideanSpace ℝ (Fin 2)) :
    linearODEField A b x = 0 ↔
      A 0 0 * x 0 + A 0 1 * x 1 + b 0 = 0 ∧ A 1 0 * x 0 + A 1 1 * x 1 + b 1 = 0 := by
  have happ : linearODEField A b x =
      vec2 (A 0 0 * x 0 + A 0 1 * x 1 + b 0) (A 1 0 * x 0 + A 1 1 * x 1 + b 1) := by
    ext i; fin_cases i <;>
      simp [linearODEField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [happ, ← vec2_zero_zero, vec2_ext_iff]

private lemma eq_zero_fin_two_iff (x : EuclideanSpace ℝ (Fin 2)) : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [← vec2_zero_zero, eq_vec2_iff]

/-- Coefficient matrix `[[1, 1], [1, -1]]` of the planar saddle-point linear ODE system. -/
def saddleMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
theorem saddleMatrix_def : saddleMatrix = Matrix.of ![![1, 1], ![1, -1]] := by rfl
/-- Shift vector `(-2, 0)` of the planar saddle-point linear ODE system. -/
def saddleShift : EuclideanSpace ℝ (Fin 2) := vec2 (-2) 0
theorem saddleShift_def : saddleShift = vec2 (-2) 0 := by rfl
/-- Square domain `[0, 2] × [0, 2]` of the planar saddle-point linear ODE system. -/
def saddleDomain : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc 0 2 ∧ x 1 ∈ Set.Icc 0 2}
theorem saddleDomain_def : saddleDomain =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 2 ∧ x 1 ∈ Set.Icc 0 2} := by rfl
@[simp, grind =] theorem mem_saddleDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ saddleDomain ↔ x 0 ∈ Set.Icc 0 2 ∧ x 1 ∈ Set.Icc 0 2 := by rfl

theorem saddle_equilibrium_and_spectral :
    (∀ x, linearODEField saddleMatrix saddleShift x = 0 ↔ x = vec2 1 1) ∧
      vec2 1 1 ∈ saddleDomain ∧ saddleMatrix.trace = 0 ∧ saddleMatrix.det = -2 ∧
      saddleMatrix.det < 0 := by
  refine ⟨fun x ↦ ?_, by simp, by simp [saddleMatrix_def, Matrix.trace_fin_two],
    by simp [saddleMatrix_def, Matrix.det_fin_two]; norm_num,
    by simp [saddleMatrix_def, Matrix.det_fin_two]⟩
  rw [linearODEField_fin_two_eq_zero_iff, eq_vec2_iff]
  simp only [saddleMatrix_def, saddleShift_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec2_zero, vec2_one]
  constructor <;> intro h <;> constructor <;> linarith

/-- Coefficient matrix `[[-2, 1], [1, -2]]` of the planar nodal-sink linear ODE system. -/
def nodalSinkMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 1], ![1, -2]]
theorem nodalSinkMatrix_def : nodalSinkMatrix = Matrix.of ![![-2, 1], ![1, -2]] := by rfl
/-- Shift vector `(-2, 1)` of the planar nodal-sink linear ODE system. -/
def nodalSinkShift : EuclideanSpace ℝ (Fin 2) := vec2 (-2) 1
theorem nodalSinkShift_def : nodalSinkShift = vec2 (-2) 1 := by rfl
/-- Rectangular domain `[-2, 0] × [-1, 1]` of the planar nodal-sink linear ODE system. -/
def nodalSinkDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-2) 0 ∧ x 1 ∈ Set.Icc (-1) 1}
theorem nodalSinkDomain_def : nodalSinkDomain =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-2) 0 ∧ x 1 ∈ Set.Icc (-1) 1} := by rfl
@[simp, grind =] theorem mem_nodalSinkDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ nodalSinkDomain ↔ x 0 ∈ Set.Icc (-2) 0 ∧ x 1 ∈ Set.Icc (-1) 1 := by rfl

theorem nodalSink_equilibrium_and_spectral :
    (∀ x, linearODEField nodalSinkMatrix nodalSinkShift x = 0 ↔ x = vec2 (-1) 0) ∧
      vec2 (-1) 0 ∈ nodalSinkDomain ∧ nodalSinkMatrix.trace = -4 ∧ nodalSinkMatrix.det = 3 ∧
      nodalSinkMatrix.trace ^ 2 - 4 * nodalSinkMatrix.det = 4 := by
  refine ⟨fun x ↦ ?_, by simp, by simp [nodalSinkMatrix_def, Matrix.trace_fin_two]; norm_num,
    by simp [nodalSinkMatrix_def, Matrix.det_fin_two]; norm_num,
    by simp [nodalSinkMatrix_def, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num⟩
  rw [linearODEField_fin_two_eq_zero_iff, eq_vec2_iff]
  simp only [nodalSinkMatrix_def, nodalSinkShift_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec2_zero, vec2_one]
  constructor <;> intro h <;> constructor <;> linarith

/-- Shared square domain `[-1, 1] × [-1, 1]` of the homogeneous planar linear ODE systems. -/
def unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1) 1 ∧ x 1 ∈ Set.Icc (-1) 1}
theorem unitSquareDomain_def : unitSquareDomain =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-1) 1 ∧ x 1 ∈ Set.Icc (-1) 1} := by rfl
@[simp, grind =] theorem mem_unitSquareDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareDomain ↔ x 0 ∈ Set.Icc (-1) 1 ∧ x 1 ∈ Set.Icc (-1) 1 := by rfl

/-- Coefficient matrix `[[1, -4], [4, -7]]` of the planar improper-node linear ODE system. -/
def improperNodeMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -4], ![4, -7]]
theorem improperNodeMatrix_def : improperNodeMatrix = Matrix.of ![![1, -4], ![4, -7]] := by rfl

theorem improperNode_equilibrium_and_spectral :
    (∀ x, linearODEField improperNodeMatrix 0 x = 0 ↔ x = 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSquareDomain ∧ improperNodeMatrix.trace = -6 ∧
      improperNodeMatrix.det = 9 ∧
      improperNodeMatrix.trace ^ 2 - 4 * improperNodeMatrix.det = 0 ∧
      improperNodeMatrix ≠ (-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨fun x ↦ ?_, by simp, by simp [improperNodeMatrix_def, Matrix.trace_fin_two]; norm_num,
    by simp [improperNodeMatrix_def, Matrix.det_fin_two]; norm_num,
    by simp [improperNodeMatrix_def, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num, ?_⟩
  · rw [linearODEField_fin_two_eq_zero_iff, eq_zero_fin_two_iff]
    simp only [improperNodeMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.zero_apply]; constructor <;> intro h <;> constructor <;> linarith
  · intro h; have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [improperNodeMatrix_def] at h01

/-- Coefficient matrix `[[-1, 0], [0, -1]]` of the planar star-point linear ODE system. -/
def starPointMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, -1]]
theorem starPointMatrix_def : starPointMatrix = Matrix.of ![![-1, 0], ![0, -1]] := by rfl

theorem starPoint_equilibrium_and_spectral :
    (∀ x, linearODEField starPointMatrix 0 x = 0 ↔ x = 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSquareDomain ∧
      starPointMatrix = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      starPointMatrix.trace = -2 ∧ starPointMatrix.det = 1 := by
  refine ⟨fun x ↦ ?_, by simp, ?_, by simp [starPointMatrix_def, Matrix.trace_fin_two]; norm_num,
    by simp [starPointMatrix_def, Matrix.det_fin_two]⟩
  · rw [linearODEField_fin_two_eq_zero_iff, eq_zero_fin_two_iff]
    simp only [starPointMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.zero_apply]; constructor <;> intro h <;> constructor <;> linarith
  · ext i j; fin_cases i <;> fin_cases j <;> simp [starPointMatrix_def]

/-- Coefficient matrix `[[1, 2], [-5, -1]]` of the planar center-point linear ODE system. -/
def centerPointMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![-5, -1]]
theorem centerPointMatrix_def : centerPointMatrix = Matrix.of ![![1, 2], ![-5, -1]] := by rfl

theorem centerPoint_equilibrium_and_spectral :
    (∀ x, linearODEField centerPointMatrix 0 x = 0 ↔ x = 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSquareDomain ∧
      centerPointMatrix.trace = 0 ∧ centerPointMatrix.det = 9 := by
  refine ⟨fun x ↦ ?_, by simp, by simp [centerPointMatrix_def, Matrix.trace_fin_two],
    by simp [centerPointMatrix_def, Matrix.det_fin_two]; norm_num⟩
  rw [linearODEField_fin_two_eq_zero_iff, eq_zero_fin_two_iff]
  simp only [centerPointMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.zero_apply]; constructor <;> intro h <;> constructor <;> linarith

/-- Coefficient matrix `[[-1, -1], [2, -1]]` of the planar spiral-point linear ODE system. -/
def spiralPointMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, -1], ![2, -1]]
theorem spiralPointMatrix_def : spiralPointMatrix = Matrix.of ![![-1, -1], ![2, -1]] := by rfl
/-- Shift vector `(-1, 5)` of the planar spiral-point linear ODE system. -/
def spiralPointShift : EuclideanSpace ℝ (Fin 2) := vec2 (-1) 5
theorem spiralPointShift_def : spiralPointShift = vec2 (-1) 5 := by rfl
/-- Closed-disk domain `{(x₁, x₂) | (x₁ + 2)² + (x₂ - 1)² ≤ 1}` of the spiral-point system. -/
def spiralPointDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 + 2) ^ 2 + (x 1 - 1) ^ 2 ≤ 1}
theorem spiralPointDomain_def : spiralPointDomain =
    {x : EuclideanSpace ℝ (Fin 2) | (x 0 + 2) ^ 2 + (x 1 - 1) ^ 2 ≤ 1} := by rfl
@[simp, grind =] theorem mem_spiralPointDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ spiralPointDomain ↔ (x 0 + 2) ^ 2 + (x 1 - 1) ^ 2 ≤ 1 := by rfl

theorem spiralPoint_equilibrium_and_spectral :
    (∀ x, linearODEField spiralPointMatrix spiralPointShift x = 0 ↔ x = vec2 (-2) 1) ∧
      vec2 (-2) 1 ∈ spiralPointDomain ∧ spiralPointMatrix.trace = -2 ∧
      spiralPointMatrix.det = 3 ∧
      spiralPointMatrix.trace ^ 2 - 4 * spiralPointMatrix.det = -8 := by
  refine ⟨fun x ↦ ?_, by simp, by simp [spiralPointMatrix_def, Matrix.trace_fin_two]; norm_num,
    by simp [spiralPointMatrix_def, Matrix.det_fin_two]; norm_num,
    by simp [spiralPointMatrix_def, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num⟩
  rw [linearODEField_fin_two_eq_zero_iff, eq_vec2_iff]
  simp only [spiralPointMatrix_def, spiralPointShift_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec2_zero, vec2_one]
  constructor <;> intro h <;> constructor <;> linarith

/-! ### Damped Oscillating Pendulum and Mechanical Energy Dissipation -/

/-- Planar vector field `(x₁, x₂) ↦ (x₂, -γ x₂ - ω² sin x₁)` of the damped pendulum. -/
noncomputable def dampedPendulumField (γ ωSq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := vec2 (x 1) (-γ * x 1 - ωSq * Real.sin (x 0))
theorem dampedPendulumField_def (γ ωSq : ℝ) :
    dampedPendulumField γ ωSq = fun x ↦ vec2 (x 1) (-γ * x 1 - ωSq * Real.sin (x 0)) := by rfl
@[simp, grind =] theorem dampedPendulumField_apply (γ ωSq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dampedPendulumField γ ωSq x = vec2 (x 1) (-γ * x 1 - ωSq * Real.sin (x 0)) := by rfl
/-- Squared natural frequency parameter `ω² = 891 / 100` of the damped pendulum benchmark. -/
noncomputable def dampedPendulumOmegaSq : ℝ := 891 / 100
theorem dampedPendulumOmegaSq_def : dampedPendulumOmegaSq = 891 / 100 := by rfl
/-- Linear drag coefficient `γ = 1 / 5` of the damped pendulum benchmark. -/
noncomputable def dampedPendulumGamma : ℝ := 1 / 5
theorem dampedPendulumGamma_def : dampedPendulumGamma = 1 / 5 := by rfl
/-- Phase-space domain `[-π, π] × [-2π, 2π]` of the damped pendulum benchmark. -/
noncomputable def dampedPendulumDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-Real.pi) Real.pi ∧ x 1 ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi)}
theorem dampedPendulumDomain_def : dampedPendulumDomain = {x : EuclideanSpace ℝ (Fin 2) |
    x 0 ∈ Set.Icc (-Real.pi) Real.pi ∧ x 1 ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi)} := by rfl
@[simp, grind =] theorem mem_dampedPendulumDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ dampedPendulumDomain ↔
      x 0 ∈ Set.Icc (-Real.pi) Real.pi ∧ x 1 ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) := by rfl

theorem contDiff_dampedPendulumField (γ ωSq : ℝ) : ContDiff ℝ ∞ (dampedPendulumField γ ωSq) :=
  contDiff_vec2 (contDiff_coord 1) ((contDiff_const.mul (contDiff_coord 1)).sub
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_coord 0))))

theorem exists_lipschitzWith_dampedPendulumField (γ ωSq : ℝ) :
    ∃ K : NNReal, LipschitzWith K (dampedPendulumField γ ωSq) := by
  let L₁ := (ContinuousLinearMap.id ℝ ℝ).smulRight (vec2 1 (-γ))
  let L₀ := (ContinuousLinearMap.id ℝ ℝ).smulRight (vec2 0 (-ωSq))
  have hfn : dampedPendulumField γ ωSq = fun x ↦ L₁ (x 1) + L₀ (Real.sin (x 0)) := by
    ext x i; fin_cases i
    · simp [dampedPendulumField_apply, L₁, L₀]
    · simp [dampedPendulumField_apply, L₁, L₀]; ring
  rw [hfn]
  exact ⟨_, (L₁.lipschitzWith.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).lipschitzWith).add
    (L₀.lipschitzWith.comp (Real.lipschitzWith_sin.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).lipschitzWith))⟩

theorem existsUnique_isAutonomousIVPSolution_dampedPendulumField (γ ωSq t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ∃! x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAutonomousIVPSolution (dampedPendulumField γ ωSq) t₀ x₀ x :=
  let ⟨_, hK⟩ := exists_lipschitzWith_dampedPendulumField γ ωSq
  existsUnique_isAutonomousIVPSolution hK t₀ x₀

/-- Total mechanical energy `(1 / 2) x₂² + ω² (1 - cos x₁)` of the oscillating pendulum. -/
noncomputable def pendulumEnergy (ωSq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 1) ^ 2 + ωSq * (1 - Real.cos (x 0))
theorem pendulumEnergy_def (ωSq : ℝ) :
    pendulumEnergy ωSq = fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2 + ωSq * (1 - Real.cos (x 0)) := by rfl
@[simp, grind =] theorem pendulumEnergy_apply (ωSq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumEnergy ωSq x = (1 / 2 : ℝ) * (x 1) ^ 2 + ωSq * (1 - Real.cos (x 0)) := by rfl

theorem pendulumEnergy_nonneg {ωSq : ℝ} (hω : 0 ≤ ωSq) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ pendulumEnergy ωSq x := by
  rw [pendulumEnergy_apply]
  have hcos : 0 ≤ 1 - Real.cos (x 0) := sub_nonneg.mpr (Real.cos_le_one (x 0))
  positivity

theorem hasDerivAt_pendulumEnergy_along {γ ωSq t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsAutonomousIVPSolution (dampedPendulumField γ ωSq) t₀ x₀ x) (t : ℝ) :
    HasDerivAt (fun s ↦ pendulumEnergy ωSq (x s)) (-γ * (x t 1) ^ 2) t := by
  have hd := (isAutonomousIVPSolution_iff.mp hx).2 t
  have hx0 : HasDerivAt (fun s ↦ x s 0) (x t 1) t := by
    simpa [dampedPendulumField_apply] using hasDerivAt_coord hd 0
  have hx1 : HasDerivAt (fun s ↦ x s 1) (-γ * x t 1 - ωSq * Real.sin (x t 0)) t := by
    simpa [dampedPendulumField_apply] using hasDerivAt_coord hd 1
  change HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (x s 1) ^ 2 + ωSq * (1 - Real.cos (x s 0))) _ t
  exact (((hx1.pow 2).const_mul (1 / 2 : ℝ)).add
    (((hasDerivAt_const t (1 : ℝ)).sub hx0.cos).const_mul ωSq)).congr_deriv (by ring)

theorem antitone_pendulumEnergy_along {γ ωSq t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : 0 ≤ γ)
    (hx : IsAutonomousIVPSolution (dampedPendulumField γ ωSq) t₀ x₀ x) :
    Antitone (fun t ↦ pendulumEnergy ωSq (x t)) :=
  antitone_of_deriv_nonpos (fun t ↦ (hasDerivAt_pendulumEnergy_along hx t).differentiableAt)
    fun t ↦ by rw [(hasDerivAt_pendulumEnergy_along hx t).deriv]; nlinarith [sq_nonneg (x t 1)]

/-! ### Nonlinear Planar ODE System with Four Critical Points -/

/-- Quadratic planar ODE vector field `(-(x₁ - x₂)(1 - x₁ - x₂), x₁(2 + x₂))`. -/
def fourCritField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-(x 0 - x 1) * (1 - x 0 - x 1)) (x 0 * (2 + x 1))
theorem fourCritField_def :
    fourCritField = fun x ↦ vec2 (-(x 0 - x 1) * (1 - x 0 - x 1)) (x 0 * (2 + x 1)) := by rfl
@[simp, grind =] theorem fourCritField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    fourCritField x = vec2 (-(x 0 - x 1) * (1 - x 0 - x 1)) (x 0 * (2 + x 1)) := by rfl
/-- Domain of interest `[-4, 4] × [-3, 3]` containing all four critical points. -/
def fourCritDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-4) 4 ∧ x 1 ∈ Set.Icc (-3) 3}
theorem fourCritDomain_def : fourCritDomain =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-4) 4 ∧ x 1 ∈ Set.Icc (-3) 3} := by rfl
@[simp, grind =] theorem mem_fourCritDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fourCritDomain ↔ x 0 ∈ Set.Icc (-4) 4 ∧ x 1 ∈ Set.Icc (-3) 3 := by rfl

theorem contDiff_fourCritField : ContDiff ℝ ∞ fourCritField :=
  contDiff_vec2
    ((((contDiff_coord 0).sub (contDiff_coord 1)).neg).mul
      ((contDiff_const.sub (contDiff_coord 0)).sub (contDiff_coord 1)))
    ((contDiff_coord 0).mul (contDiff_const.add (contDiff_coord 1)))

theorem fourCritField_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    fourCritField x = 0 ↔
      x = vec2 0 0 ∨ x = vec2 0 1 ∨ x = vec2 (-2) (-2) ∨ x = vec2 3 (-2) := by
  rw [fourCritField_apply, ← vec2_zero_zero, vec2_ext_iff]; simp only [eq_vec2_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp h2 with hx0 | hx1
    · rw [hx0] at h1
      rcases mul_eq_zero.mp (show x 1 * (1 - x 1) = 0 by linarith) with hy0 | hy1
      · exact Or.inl ⟨hx0, hy0⟩
      · exact Or.inr (Or.inl ⟨hx0, by linarith⟩)
    · have hy : x 1 = -2 := by linarith
      rw [hy] at h1
      rcases mul_eq_zero.mp (show (x 0 + 2) * (x 0 - 3) = 0 by nlinarith) with hx2 | hx3
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hy⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, hy⟩))
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩) <;> rw [h0, h1] <;> norm_num

theorem fourCritPoints_distinct_and_mem_domain :
    Function.Injective ![vec2 0 0, vec2 0 1, vec2 (-2) (-2), vec2 3 (-2)] ∧
      vec2 0 0 ∈ fourCritDomain ∧ vec2 0 1 ∈ fourCritDomain ∧
      vec2 (-2) (-2) ∈ fourCritDomain ∧ vec2 3 (-2) ∈ fourCritDomain := by
  refine ⟨fun i j hij ↦ ?_, by simp, by simp; norm_num, by simp; norm_num, by simp; norm_num⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; simp at h0 h1; done) | (exfalso; simp at h0 h1; norm_num at h0)

/-- Jacobian matrix `[[2 x₁ - 1, -2 x₂ + 1], [2 + x₂, x₁]]` of `fourCritField` at `x`. -/
def fourCritJacobian (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * x 0 - 1, -2 * x 1 + 1], ![2 + x 1, x 0]]
theorem fourCritJacobian_def (x : EuclideanSpace ℝ (Fin 2)) :
    fourCritJacobian x = Matrix.of ![![2 * x 0 - 1, -2 * x 1 + 1], ![2 + x 1, x 0]] := by rfl
@[simp, grind =] theorem fourCritJacobian_apply (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    fourCritJacobian x i j =
      Matrix.of ![![2 * x 0 - 1, -2 * x 1 + 1], ![2 + x 1, x 0]] i j := by rfl

theorem hasFDerivAt_fourCritField (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt fourCritField (Matrix.toEuclideanCLM (𝕜 := ℝ) (fourCritJacobian x)) x := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 := p0.hasFDerivAt (x := x); have hp1 := p1.hasFDerivAt (x := x)
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0 - y 1) * (1 - y 0 - y 1))
      ((2 • x 0 ^ (2 - 1)) • p0 - (2 • x 1 ^ (2 - 1)) • p1 - p0 + p1) x :=
    (show (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0 - y 1) * (1 - y 0 - y 1)) =
      fun y ↦ (y 0) ^ 2 - (y 1) ^ 2 - y 0 + y 1 by ext y; ring) ▸
      ((((hp0.pow 2).sub (hp1.pow 2)).sub hp0).add hp1)
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * (2 + y 1))
      ((2 : ℝ) • p0 + (x 0 • p1 + x 1 • p0)) x :=
    (show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * (2 + y 1)) =
      fun y ↦ 2 * y 0 + y 0 * y 1 by ext y; ring) ▸ ((hp0.const_mul 2).add (hp0.mul hp1))
  rw [show fourCritField = fun y ↦
    (-(y 0 - y 1) * (1 - y 0 - y 1)) • EuclideanSpace.single 0 (1 : ℝ) +
      (y 0 * (2 + y 1)) • EuclideanSpace.single 1 (1 : ℝ) by
    ext y i; rw [fourCritField_apply, vec2_eq_smul_single]]
  refine ((hf0.smul_const (EuclideanSpace.single 0 (1 : ℝ))).add
    (hf1.smul_const (EuclideanSpace.single 1 (1 : ℝ)))).congr_fderiv ?_
  ext v i; fin_cases i <;>
    simp [fourCritJacobian_def, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, p0, p1] <;> ring

@[simp, grind =] theorem fderiv_fourCritField (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ fourCritField x = Matrix.toEuclideanCLM (𝕜 := ℝ) (fourCritJacobian x) :=
  (hasFDerivAt_fourCritField x).fderiv

theorem fourCritJacobian_classifications :
    (fourCritJacobian (vec2 0 0)).det = -2 ∧
    ((fourCritJacobian (vec2 0 1)).trace = -1 ∧ (fourCritJacobian (vec2 0 1)).det = 3 ∧
      (fourCritJacobian (vec2 0 1)).trace ^ 2 - 4 * (fourCritJacobian (vec2 0 1)).det = -11) ∧
    (fourCritJacobian (vec2 (-2) (-2)) 1 0 = 0 ∧ fourCritJacobian (vec2 (-2) (-2)) 0 0 = -5 ∧
      fourCritJacobian (vec2 (-2) (-2)) 1 1 = -2 ∧
      (fourCritJacobian (vec2 (-2) (-2))).trace = -7 ∧
      (fourCritJacobian (vec2 (-2) (-2))).det = 10 ∧
      (fourCritJacobian (vec2 (-2) (-2))).trace ^ 2 -
        4 * (fourCritJacobian (vec2 (-2) (-2))).det = 9) ∧
    (fourCritJacobian (vec2 3 (-2)) 1 0 = 0 ∧ fourCritJacobian (vec2 3 (-2)) 0 0 = 5 ∧
      fourCritJacobian (vec2 3 (-2)) 1 1 = 3 ∧ (fourCritJacobian (vec2 3 (-2))).trace = 8 ∧
      (fourCritJacobian (vec2 3 (-2))).det = 15 ∧
      (fourCritJacobian (vec2 3 (-2))).trace ^ 2 -
        4 * (fourCritJacobian (vec2 3 (-2))).det = 4) := by
  simp [fourCritJacobian_def, Matrix.det_fin_two, Matrix.trace_fin_two]; norm_num

/-! ### Cubic Power ODE System with Unit-Circle Dynamical Barrier -/

/-- Cubic planar ODE vector field `(x₂ - x₁(‖x‖² - 1), -x₁ - x₂(‖x‖² - 1))`. -/
noncomputable def unitDiskBarrierField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (x 1 - x 0 * (‖x‖ ^ 2 - 1)) (-x 0 - x 1 * (‖x‖ ^ 2 - 1))
theorem unitDiskBarrierField_def : unitDiskBarrierField =
    fun x ↦ vec2 (x 1 - x 0 * (‖x‖ ^ 2 - 1)) (-x 0 - x 1 * (‖x‖ ^ 2 - 1)) := by rfl
@[simp, grind =] theorem unitDiskBarrierField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskBarrierField x =
      vec2 (x 1 - x 0 * (‖x‖ ^ 2 - 1)) (-x 0 - x 1 * (‖x‖ ^ 2 - 1)) := by rfl

theorem unitDiskBarrierField_eq_coord_cubic (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskBarrierField x = vec2 (x 1 - x 0 * ((x 0) ^ 2 + (x 1) ^ 2 - 1))
      (-x 0 - x 1 * ((x 0) ^ 2 + (x 1) ^ 2 - 1)) := by
  rw [unitDiskBarrierField_apply, norm_sq_fin_two]

/-- Unit-circle dynamical barrier `{x ∈ ℝ² | ‖x‖ = 1}`. -/
def unitCircleBarrier : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ = 1}
theorem unitCircleBarrier_def :
    unitCircleBarrier = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1} := by rfl
@[simp, grind =] theorem mem_unitCircleBarrier_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitCircleBarrier ↔ ‖x‖ = 1 := by rfl
/-- Square domain `[-2, 2] × [-2, 2]` enclosing `unitCircleBarrier`. -/
def unitDiskSquareDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-2) 2 ∧ x 1 ∈ Set.Icc (-2) 2}
theorem unitDiskSquareDomain_def : unitDiskSquareDomain =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-2) 2 ∧ x 1 ∈ Set.Icc (-2) 2} := by rfl
@[simp, grind =] theorem mem_unitDiskSquareDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitDiskSquareDomain ↔ x 0 ∈ Set.Icc (-2) 2 ∧ x 1 ∈ Set.Icc (-2) 2 := by rfl

theorem unitCircleBarrier_subset_unitDiskSquareDomain :
    unitCircleBarrier ⊆ unitDiskSquareDomain := fun x hx ↦ by
  rw [mem_unitCircleBarrier_iff] at hx
  have h0 := abs_le.mp ((abs_apply_le_linfNorm x 0).trans ((linfNorm_le_norm x).trans hx.le))
  have h1 := abs_le.mp ((abs_apply_le_linfNorm x 1).trans ((linfNorm_le_norm x).trans hx.le))
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem contDiff_unitDiskBarrierField : ContDiff ℝ ∞ unitDiskBarrierField := by
  rw [funext unitDiskBarrierField_eq_coord_cubic]
  have hrad : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1) :=
    (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).sub contDiff_const
  exact contDiff_vec2 ((contDiff_coord 1).sub ((contDiff_coord 0).mul hrad))
    ((contDiff_coord 0).neg.sub ((contDiff_coord 1).mul hrad))

private lemma hasDerivAt_norm_sq_of_hasDerivAt {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hd : HasDerivAt x (unitDiskBarrierField (x t)) t) :
    HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (-2 * ‖x t‖ ^ 2 * (‖x t‖ ^ 2 - 1)) t := by
  have hx0 : HasDerivAt (fun s ↦ x s 0) (x t 1 - x t 0 * (‖x t‖ ^ 2 - 1)) t := by
    simpa [unitDiskBarrierField_apply] using hasDerivAt_coord hd 0
  have hx1 : HasDerivAt (fun s ↦ x s 1) (-x t 0 - x t 1 * (‖x t‖ ^ 2 - 1)) t := by
    simpa [unitDiskBarrierField_apply] using hasDerivAt_coord hd 1
  rw [funext fun s ↦ norm_sq_fin_two (x s)]
  exact ((hx0.pow 2).add (hx1.pow 2)).congr_deriv (by rw [norm_sq_fin_two (x t)]; ring)

theorem hasDerivAt_norm_sq_along_unitDiskBarrier {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsAutonomousIVPSolution unitDiskBarrierField t₀ x₀ x) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (-2 * ‖x t‖ ^ 2 * (‖x t‖ ^ 2 - 1)) t :=
  hasDerivAt_norm_sq_of_hasDerivAt ((isAutonomousIVPSolution_iff.mp hx).2 t)

theorem exp_integral_mul_norm_sq_sub_one_eq {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsAutonomousIVPSolution unitDiskBarrierField t₀ x₀ x) (t : ℝ) :
    Real.exp (∫ s in t₀..t, 2 * ‖x s‖ ^ 2) * (‖x t‖ ^ 2 - 1) = ‖x₀‖ ^ 2 - 1 := by
  let φ : ℝ → ℝ := fun s ↦ 2 * ‖x s‖ ^ 2
  have hφ_cont : Continuous φ := continuous_const.mul (hx.continuous.norm.pow 2)
  let g : ℝ → ℝ := fun s ↦ Real.exp (∫ u in t₀..s, φ u) * (‖x s‖ ^ 2 - 1)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable t₀ s)
      (hφ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hφ_cont.continuousAt
    have hu := ((hasDerivAt_norm_sq_along_unitDiskBarrier hx s).sub_const 1).congr_deriv
      (show -2 * ‖x s‖ ^ 2 * (‖x s‖ ^ 2 - 1) = -φ s * (‖x s‖ ^ 2 - 1) by dsimp [φ]; ring)
    exact (hint.exp.mul hu).congr_deriv (by ring)
  have hg_eq := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) t t₀
  dsimp only [g, φ] at hg_eq
  rwa [(isAutonomousIVPSolution_iff.mp hx).1, intervalIntegral.integral_same, Real.exp_zero,
    one_mul] at hg_eq

theorem mem_unitCircleBarrier_iff_along {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsAutonomousIVPSolution unitDiskBarrierField t₀ x₀ x) (t : ℝ) :
    x t ∈ unitCircleBarrier ↔ x₀ ∈ unitCircleBarrier := by
  have h := exp_integral_mul_norm_sq_sub_one_eq hx t
  have hsq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ↔ ‖v‖ ^ 2 - 1 = 0 := fun v ↦
    ⟨fun hv ↦ by rw [hv]; ring, fun hv ↦ by nlinarith [norm_nonneg v]⟩
  rw [mem_unitCircleBarrier_iff, mem_unitCircleBarrier_iff, hsq (x t), hsq x₀, ← h,
    mul_eq_zero, or_iff_right (Real.exp_ne_zero _)]

theorem norm_le_one_iff_along {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsAutonomousIVPSolution unitDiskBarrierField t₀ x₀ x) (t : ℝ) :
    ‖x t‖ ≤ 1 ↔ ‖x₀‖ ≤ 1 := by
  have h := exp_integral_mul_norm_sq_sub_one_eq hx t
  have hexp : 0 < Real.exp (∫ s in t₀..t, 2 * ‖x s‖ ^ 2) := Real.exp_pos _
  have hsq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 ↔ ‖v‖ ^ 2 - 1 ≤ 0 := fun v ↦
    ⟨fun hv ↦ by nlinarith [norm_nonneg v], fun hv ↦ by nlinarith [norm_nonneg v]⟩
  rw [hsq (x t), hsq x₀]
  exact ⟨fun hle ↦ h ▸ mul_nonpos_of_nonneg_of_nonpos hexp.le hle, fun hle ↦ by nlinarith⟩

/-- Explicit exact polar trajectory of `unitDiskBarrierField` starting at `(t₀, x₀)`. -/
noncomputable def unitDiskForwardOrbit (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (‖x₀‖ ^ 2 + (1 - ‖x₀‖ ^ 2) * Real.exp (-2 * (t - t₀))))⁻¹ •
    vec2 (x₀ 0 * Real.cos (t - t₀) + x₀ 1 * Real.sin (t - t₀))
      (-x₀ 0 * Real.sin (t - t₀) + x₀ 1 * Real.cos (t - t₀))
theorem unitDiskForwardOrbit_def (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    unitDiskForwardOrbit t₀ x₀ = fun t ↦
      (Real.sqrt (‖x₀‖ ^ 2 + (1 - ‖x₀‖ ^ 2) * Real.exp (-2 * (t - t₀))))⁻¹ •
        vec2 (x₀ 0 * Real.cos (t - t₀) + x₀ 1 * Real.sin (t - t₀))
          (-x₀ 0 * Real.sin (t - t₀) + x₀ 1 * Real.cos (t - t₀)) := by rfl
@[simp] theorem unitDiskForwardOrbit_self (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    unitDiskForwardOrbit t₀ x₀ t₀ = x₀ := by simp [unitDiskForwardOrbit_def]

private lemma hasDerivAt_unitDiskForwardOrbit_of_denom_pos (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (hDt : 0 < ‖x₀‖ ^ 2 + (1 - ‖x₀‖ ^ 2) * Real.exp (-2 * (t - t₀))) :
    HasDerivAt (unitDiskForwardOrbit t₀ x₀)
      (unitDiskBarrierField (unitDiskForwardOrbit t₀ x₀ t)) t := by
  let D : ℝ → ℝ := fun s ↦ ‖x₀‖ ^ 2 + (1 - ‖x₀‖ ^ 2) * Real.exp (-2 * (s - t₀))
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    vec2 (x₀ 0 * Real.cos (s - t₀) + x₀ 1 * Real.sin (s - t₀))
      (-x₀ 0 * Real.sin (s - t₀) + x₀ 1 * Real.cos (s - t₀))
  have hrot : ‖u t‖ ^ 2 = ‖x₀‖ ^ 2 := by
    rw [norm_sq_vec2, norm_sq_fin_two]
    linear_combination (x₀ 0 ^ 2 + x₀ 1 ^ 2) * Real.cos_sq_add_sin_sq (t - t₀)
  have hnorm : ‖unitDiskForwardOrbit t₀ x₀ t‖ ^ 2 = ‖x₀‖ ^ 2 / D t := by
    rw [unitDiskForwardOrbit_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hDt.le, hrot, inv_mul_eq_div]
  have hθ : HasDerivAt (fun s ↦ s - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
  have hu : HasDerivAt u (vec2 (u t 1) (-u t 0)) t :=
    hasDerivAt_vec2
      (((hθ.cos.const_mul (x₀ 0)).add (hθ.sin.const_mul (x₀ 1))).congr_deriv
        (by simp only [u, vec2_one]; ring))
      (((hθ.sin.const_mul (-x₀ 0)).add (hθ.cos.const_mul (x₀ 1))).congr_deriv
        (by simp only [u, vec2_zero]; ring))
  have hD_deriv : HasDerivAt D (2 * (‖x₀‖ ^ 2 - D t)) t :=
    ((((hθ.const_mul (-2)).exp).const_mul (1 - ‖x₀‖ ^ 2)).const_add (‖x₀‖ ^ 2)).congr_deriv
      (by dsimp [D]; ring)
  have hD0 : D t ≠ 0 := hDt.ne'
  have hsqrt_ne : Real.sqrt (D t) ≠ 0 := Real.sqrt_ne_zero'.mpr hDt
  have hα : HasDerivAt (fun s ↦ (Real.sqrt (D s))⁻¹)
      (-(Real.sqrt (D t))⁻¹ * (‖x₀‖ ^ 2 / D t - 1)) t := by
    refine ((hD_deriv.sqrt hD0).inv hsqrt_ne).congr_deriv ?_
    have hsq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hDt.le
    field_simp [hD0, hsqrt_ne]; rw [hsq]; field_simp [hD0]
  change HasDerivAt (fun s ↦ (Real.sqrt (D s))⁻¹ • u s) _ t
  refine (hα.smul hu).congr_deriv ?_
  rw [unitDiskBarrierField_apply, hnorm]
  ext i; fin_cases i <;> simp [unitDiskForwardOrbit_def, D, u] <;> ring

theorem hasDerivAt_unitDiskForwardOrbit_of_le (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t₀ ≤ t) : HasDerivAt (unitDiskForwardOrbit t₀ x₀)
      (unitDiskBarrierField (unitDiskForwardOrbit t₀ x₀ t)) t := by
  refine hasDerivAt_unitDiskForwardOrbit_of_denom_pos t₀ x₀ ?_
  have hexp_pos : 0 < Real.exp (-2 * (t - t₀)) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [sq_nonneg ‖x₀‖]

theorem isAutonomousIVPSolution_unitDiskForwardOrbit_of_norm_le_one (t₀ : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀‖ ≤ 1) :
    IsAutonomousIVPSolution unitDiskBarrierField t₀ x₀ (unitDiskForwardOrbit t₀ x₀) := by
  rw [isAutonomousIVPSolution_iff]; refine ⟨unitDiskForwardOrbit_self t₀ x₀, fun t ↦ ?_⟩
  have h1 : 0 ≤ 1 - ‖x₀‖ ^ 2 := by nlinarith [norm_nonneg x₀]
  refine hasDerivAt_unitDiskForwardOrbit_of_denom_pos t₀ x₀ ?_
  rcases eq_or_lt_of_le h1 with h_eq | h_lt
  · rw [← h_eq, zero_mul, add_zero]; linarith
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h_lt (Real.exp_pos _))

theorem strictAntiOn_and_tendsto_norm_of_one_lt_norm {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx0_eq : x t₀ = x₀)
    (hx : ∀ t ≥ t₀, HasDerivAt x (unitDiskBarrierField (x t)) t) (hx₀ : 1 < ‖x₀‖) :
    vec2 2 0 ∈ unitDiskSquareDomain ∧ 1 < ‖vec2 2 0‖ ∧
      (∀ t ≥ t₀, 1 < ‖x t‖) ∧ StrictAntiOn (fun t ↦ ‖x t‖ ^ 2) (Set.Ici t₀) ∧
      Filter.Tendsto (fun t ↦ ‖x t‖) Filter.atTop (nhds 1) := by
  have hx_cont : ContinuousOn x (Set.Ici t₀) :=
    fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  let φ : ℝ → ℝ := fun s ↦ 2 * ‖x (max s t₀)‖ ^ 2
  have hφ_cont : Continuous φ :=
    continuous_const.mul ((hx_cont.comp_continuous (continuous_id.max continuous_const)
      fun s ↦ le_max_right s t₀).norm.pow 2)
  have hint_id : ∀ t ≥ t₀, Real.exp (∫ s in t₀..t, φ s) * (‖x t‖ ^ 2 - 1) = ‖x₀‖ ^ 2 - 1 := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ Real.exp (∫ u in t₀..s, φ u) * (‖x s‖ ^ 2 - 1)
    have hg_cont : ContinuousOn g (Set.Icc t₀ t) :=
      ContinuousOn.mul (fun s _ ↦ (intervalIntegral.integral_hasDerivAt_right
        (hφ_cont.intervalIntegrable t₀ s) (hφ_cont.stronglyMeasurableAtFilter
        MeasureTheory.volume (nhds s)) hφ_cont.continuousAt).exp.continuousAt.continuousWithinAt)
        ((hx_cont.mono Set.Icc_subset_Ici_self).norm.pow 2 |>.sub continuousOn_const)
    have hg_deriv : ∀ s ∈ Set.Ioo t₀ t, HasDerivAt g 0 s := fun s hs ↦ by
      have hint := intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable t₀ s)
        (hφ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hφ_cont.continuousAt
      have hu := ((hasDerivAt_norm_sq_of_hasDerivAt (hx s hs.1.le)).sub_const 1).congr_deriv
        (show -2 * ‖x s‖ ^ 2 * (‖x s‖ ^ 2 - 1) = -φ s * (‖x s‖ ^ 2 - 1) by
          dsimp [φ]; rw [max_eq_left hs.1.le]; ring)
      exact (hint.exp.mul hu).congr_deriv (by ring)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
      intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_zero] at hsub
    have hge : g t = g t₀ := by linarith
    dsimp only [g] at hge
    rwa [hx0_eq, intervalIntegral.integral_same, Real.exp_zero, one_mul] at hge
  have hgt1 : ∀ t ≥ t₀, 1 < ‖x t‖ := fun t ht ↦ by
    have h := hint_id t ht
    have hrt : 0 < ‖x t‖ ^ 2 - 1 := by
      by_contra hle; push Not at hle
      have : ‖x₀‖ ^ 2 - 1 ≤ 0 := h ▸ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
      nlinarith
    nlinarith [norm_nonneg (x t)]
  have hstrict : StrictAntiOn (fun t ↦ ‖x t‖ ^ 2) (Set.Ici t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici t₀) (hx_cont.norm.pow 2) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hasDerivAt_norm_sq_of_hasDerivAt (hx t ht.le)).deriv]
    have hsq : 1 < ‖x t‖ ^ 2 := by nlinarith [hgt1 t ht.le]
    nlinarith
  have hvec2 : 1 < ‖vec2 2 0‖ := by
    have hsq : ‖vec2 2 0‖ ^ 2 = 4 := by norm_num [norm_sq_vec2]
    nlinarith [norm_nonneg (vec2 2 0)]
  refine ⟨by simp, hvec2, hgt1, hstrict, ?_⟩
  have hsq_tendsto : Filter.Tendsto (fun t ↦ ‖x t‖ ^ 2) Filter.atTop (nhds 1) := by
    have h_squeeze : ∀ᶠ t in Filter.atTop,
        1 ≤ ‖x t‖ ^ 2 ∧ ‖x t‖ ^ 2 ≤ 1 + Real.exp (-2 * (t - t₀)) * (‖x₀‖ ^ 2 - 1) := by
      filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
      refine ⟨by nlinarith [hgt1 t ht], ?_⟩
      have h_int_ge : 2 * (t - t₀) ≤ ∫ s in t₀..t, φ s :=
        calc 2 * (t - t₀) = ∫ _ in t₀..t, (2 : ℝ) := by simp [mul_comm]
          _ ≤ ∫ s in t₀..t, φ s := intervalIntegral.integral_mono_on ht intervalIntegrable_const
              (hφ_cont.intervalIntegrable t₀ t) fun s hs ↦ by
                simp only [φ, max_eq_left hs.1]; nlinarith [hgt1 s hs.1]
      have hexp_le : Real.exp (-∫ s in t₀..t, φ s) ≤ Real.exp (-2 * (t - t₀)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsub_eq : ‖x t‖ ^ 2 - 1 = Real.exp (-∫ s in t₀..t, φ s) * (‖x₀‖ ^ 2 - 1) := by
        rw [Real.exp_neg, ← hint_id t ht, inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
      have hr0 : 0 ≤ ‖x₀‖ ^ 2 - 1 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hexp_le hr0]
    have hexp0 : Filter.Tendsto (fun t ↦ Real.exp (-2 * (t - t₀))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hexp0.mul_const (‖x₀‖ ^ 2 - 1)).const_add 1)
      (h_squeeze.mono fun _ h ↦ h.1) (h_squeeze.mono fun _ h ↦ h.2)
  simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto).congr
    fun t ↦ Real.sqrt_sq (norm_nonneg (x t))

end Papers.arxiv_2101_03583
