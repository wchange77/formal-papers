module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Gründler, Moritz Maibaum, Philipp
   Petersen, "Certified and accurate computation of function space norms of deep neural
   networks", arXiv:2603.06431v2, https://arxiv.org/abs/2603.06431. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.BoxEnclosure
public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.NumericalAnalysis.NeuralNetwork.ActivationRegions
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2603_06431.AdaptiveQuadrature
public import Papers.arxiv_2603_06431.BoxPartitionAndQuadrature
public import Papers.arxiv_2603_06431.EnclosureHelpers
public import Papers.arxiv_2603_06431.FvalBounds
public import Papers.arxiv_2603_06431.IntegrandEnclosures
public import Papers.arxiv_2603_06431.RefinementStrategies
public import Papers.arxiv_2603_06431.SobolevAndBoxes

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural Network Jacobian Bounds and $W^{1,p}$-Norm Convergence

Formalizes Subsection 4.2 (`Neural network Jacobian bounds`, `main.tex:1232–1402`) of
Gründler–Maibaum–Petersen (`arXiv:2603.06431` v2) under standard Lean axioms:
1. Tail network Jacobians `nnTailJacobian`, the full-network identity `nnTailJacobian_zero_apply`,
   the shortest-tail identity `nnTailJacobian_hiddenLength`, differentiability under pointwise
   activation differentiability (`differentiable_tailANN_realize`), and the chain-rule recursion
   `nnTailJacobian_step_at` / `nnTailJacobian_step`.
2. Algorithm 7 (`jacBox`, `alg: nn jac bounds`) and its interval extension
   (`isBoxMatExtension_jacBox`), inclusion isotonicity (`isBoxMatInclusionMonotonicOn_jacBox`),
   interval enclosure (`isBoxMatEnclosure_jacBox`), certified local Lipschitz constant
   (`jacLocalLipschitz`, Remark `rem: local lipschitz from jac`,
   `realMatRowSumNorm_nnTailJacobian_le_jacLocalLipschitz`, `boxDist_eq_norm_sub`,
   `abs_realize_sub_le_jacLocalLipschitz`, `norm_realize_sub_le_jacLocalLipschitz`), and box
   Hölder continuity (`isBoxMatHolder_jacBox`, `isBoxHolder₁_jacBox_entry`).
3. Note 2 on `corr:mainW1p` (`w1p_p_infty_counterexample`, `main.tex:1390`) showing finite
   `W^{1,∞}` norm yet divergent `L^p` quadrature integrals as `p → ∞`, together with the repaired
   `W^{1,p}` adaptive quadrature certification and convergence theorem `w1p_convergence` for
   `1 ≤ p < ∞`.
-/

public section

namespace Papers.arxiv_2603_06431

open MeasureTheory Set Filter
open scoped Topology Matrix

/-! ### §4.2 Tail Network Jacobians and Chain-Rule Recursion -/

lemma dimAt_hiddenLength_succ (Φ : NeuralNetwork.ANN) :
    Φ.dimAt (Φ.hiddenLength + 1) = Φ.outDim := by
  rw [Φ.hiddenLength_def, Nat.sub_add_cancel Φ.one_le_length, Φ.dimAt_length]

/-- Weight matrix `W^{(L)} ∈ ℝ^{d_{L+1} × d_L}` of the final affine layer `Φ.layerAt
Φ.hiddenLength`, casting only the row index along `Φ.dimAt (Φ.hiddenLength + 1) = Φ.outDim`. -/
def lastLayerWeight (Φ : NeuralNetwork.ANN) :
    Matrix (Fin Φ.outDim) (Fin (Φ.dimAt Φ.hiddenLength)) ℝ :=
  Matrix.of fun i j ↦
    (Φ.layerAt Φ.hiddenLength).weight (i.cast (dimAt_hiddenLength_succ Φ).symm) j

lemma lastLayerWeight_def (Φ : NeuralNetwork.ANN) :
    lastLayerWeight Φ =
      Matrix.of fun i j ↦
        (Φ.layerAt Φ.hiddenLength).weight (i.cast (dimAt_hiddenLength_succ Φ).symm) j := by
  rw [lastLayerWeight]

@[simp]
lemma lastLayerWeight_apply (Φ : NeuralNetwork.ANN) (i : Fin Φ.outDim)
    (j : Fin (Φ.dimAt Φ.hiddenLength)) :
    lastLayerWeight Φ i j =
      (Φ.layerAt Φ.hiddenLength).weight (i.cast (dimAt_hiddenLength_succ Φ).symm) j := by
  rw [lastLayerWeight]; rfl

/-- Jacobian matrix `∇ Φ^{(ℓ)}(u) ∈ ℝ^{d_{L+1} × d_ℓ}` of the `ℓ`-th tail network at `u`. -/
noncomputable def nnTailJacobian (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (ℓ : ℕ)
    (u : Fin (Φ.dimAt ℓ) → ℝ) : Matrix (Fin Φ.outDim) (Fin (Φ.dimAt ℓ)) ℝ :=
  Matrix.of fun i j ↦ coordPartial (fun y ↦ (Φ.tailANN ℓ).realize σ y i) j u

lemma nnTailJacobian_def (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (ℓ : ℕ)
    (u : Fin (Φ.dimAt ℓ) → ℝ) :
    nnTailJacobian Φ σ ℓ u =
      Matrix.of fun i j ↦ coordPartial (fun y ↦ (Φ.tailANN ℓ).realize σ y i) j u := by
  rw [nnTailJacobian]; rfl

@[simp]
lemma nnTailJacobian_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (ℓ : ℕ)
    (u : Fin (Φ.dimAt ℓ) → ℝ) (i : Fin Φ.outDim) (j : Fin (Φ.dimAt ℓ)) :
    nnTailJacobian Φ σ ℓ u i j =
      coordPartial (fun y ↦ (Φ.tailANN ℓ).realize σ y i) j u := by
  rw [nnTailJacobian]; rfl

/-- Equation `eq: full tail jacobian`: at `ℓ = 0`, `nnTailJacobian` equals the coordinate
partial derivatives of the full network `Φ.realize σ`. -/
theorem nnTailJacobian_zero_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (u : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) (j : Fin Φ.inDim) :
    nnTailJacobian Φ σ 0 u i j = coordPartial (fun y ↦ Φ.realize σ y i) j u := by
  rcases Φ with ⟨m, n, c⟩
  cases c <;> rfl

/-- At `ℓ = 0`, `nnTailJacobian` agrees with `multiIndexPartialDeriv (unitMultiIndex j)`. -/
theorem nnTailJacobian_zero_eq_multiIndexPartialDeriv (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (u : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) (j : Fin Φ.inDim) :
    nnTailJacobian Φ σ 0 u i j =
      multiIndexPartialDeriv (MeasureTheory.unitMultiIndex j)
        (fun y ↦ Φ.realize σ y i) u := by
  rw [nnTailJacobian_zero_apply, coordPartial_eq_multiIndexPartialDeriv]

/-- Equation `eq: shortest tail jac`: at `ℓ = Φ.hiddenLength = L`, `nnTailJacobian` equals the
final affine layer weight matrix `W^{(L)}`. -/
theorem nnTailJacobian_hiddenLength (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (u : Fin (Φ.dimAt Φ.hiddenLength) → ℝ) :
    nnTailJacobian Φ σ Φ.hiddenLength u = lastLayerWeight Φ := by
  ext i j
  rw [nnTailJacobian_apply, lastLayerWeight_apply]
  refine (coordPartial_apply _ _ _).trans ?_
  change (fderiv ℝ (fun y : Fin (Φ.dimAt Φ.hiddenLength) → ℝ ↦
      (Φ.tailANN Φ.hiddenLength).realize σ y i) u) (Pi.single j 1) = _
  let L := Φ.layerAt Φ.hiddenLength
  let i' : Fin (Φ.dimAt (Φ.hiddenLength + 1)) := i.cast (dimAt_hiddenLength_succ Φ).symm
  let φ : (Fin (Φ.dimAt Φ.hiddenLength) → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin (Φ.dimAt Φ.hiddenLength), L.weight i' k • ContinuousLinearMap.proj k
  have hreal :
      (fun y : Fin (Φ.dimAt Φ.hiddenLength) → ℝ ↦
        (Φ.tailANN Φ.hiddenLength).realize σ y i) =
      fun y ↦ φ y + L.bias i' := by
    funext y
    have htail : (Φ.tailANN Φ.hiddenLength).realize σ y i = L.eval y i' :=
      congrFun (Φ.chain.realize_tailChain_hiddenLength σ y) i
    rw [htail, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    have hφ : φ y = ∑ k : Fin (Φ.dimAt Φ.hiddenLength), L.weight i' k * y k := by
      simp [φ, sum_apply, smul_eq_mul]
    rw [hφ]
  have hfderiv : HasFDerivAt (fun y ↦ φ y + L.bias i') φ u :=
    φ.hasFDerivAt.add_const (L.bias i')
  have hdf :
      fderiv ℝ (fun y : Fin (Φ.dimAt Φ.hiddenLength) → ℝ ↦
        (Φ.tailANN Φ.hiddenLength).realize σ y i) u = φ := by
    rw [hreal, hfderiv.fderiv]
  rw [hdf]
  simp [φ, sum_apply, smul_eq_mul, Pi.single_apply]
  rfl

private lemma differentiable_multidimAct {d : ℕ} {σ : ℝ → ℝ}
    (hσ : ∀ t, DifferentiableAt ℝ σ t) :
    Differentiable ℝ (NeuralNetwork.multidimAct σ (d := d)) := by
  intro x
  rw [differentiableAt_pi]
  intro i
  exact (hσ (x i)).comp x (differentiableAt_apply i x)

private lemma differentiable_affineLayer_eval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    Differentiable ℝ L.eval :=
  (L.contDiff_eval (k := 1)).differentiable one_ne_zero

private lemma differentiable_annChain_realize {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {σ : ℝ → ℝ} (hσ : ∀ t, DifferentiableAt ℝ σ t) :
    Differentiable ℝ (c.realize σ) := by
  induction c with
  | single L => exact differentiable_affineLayer_eval L
  | cons head tail ih =>
    exact ih.comp ((differentiable_multidimAct hσ).comp (differentiable_affineLayer_eval head))

/-- Pointwise differentiability of `σ` implies global differentiability of every tail network
realization `(Φ.tailANN ℓ).realize σ`. -/
theorem differentiable_tailANN_realize (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ}
    (hσ : ∀ t, DifferentiableAt ℝ σ t) (ℓ : ℕ) :
    Differentiable ℝ ((Φ.tailANN ℓ).realize σ) :=
  differentiable_annChain_realize (Φ.chain.tailChain ℓ) hσ

private lemma vec_eq_sum_single {k : ℕ} (v : Fin k → ℝ) :
    v = ∑ r : Fin k, v r • Pi.single r (1 : ℝ) := by
  ext s
  simp [Finset.sum_apply, Pi.single_apply]

/-- Layerwise Jacobian chain-rule recursion at an arbitrary layer input `u : Fin (Φ.dimAt ℓ) → ℝ`
for `ℓ < Φ.hiddenLength`. -/
theorem nnTailJacobian_step_at (Φ : NeuralNetwork.ANN) {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t) {ℓ : ℕ} (hℓ : ℓ < Φ.hiddenLength)
    (u : Fin (Φ.dimAt ℓ) → ℝ) :
    nnTailJacobian Φ σ ℓ u =
      nnTailJacobian Φ σ (ℓ + 1) (NeuralNetwork.multidimAct σ ((Φ.layerAt ℓ).eval u)) *
        diagDerivMatrix σ' ((Φ.layerAt ℓ).eval u) * (Φ.layerAt ℓ).weight := by
  ext i j
  rw [nnTailJacobian_apply]
  refine (coordPartial_apply _ _ _).trans ?_
  change (fderiv ℝ (fun y : Fin (Φ.dimAt ℓ) → ℝ ↦
      (Φ.tailANN ℓ).realize σ y i) u) (Pi.single j 1) = _
  let L := Φ.layerAt ℓ
  let z := L.eval u
  let act : (Fin (Φ.dimAt (ℓ + 1)) → ℝ) → (Fin (Φ.dimAt (ℓ + 1)) → ℝ) :=
    NeuralNetwork.multidimAct σ
  let g : (Fin (Φ.dimAt (ℓ + 1)) → ℝ) → ℝ :=
    fun w ↦ (Φ.tailANN (ℓ + 1)).realize σ w i
  let Wclm : (Fin (Φ.dimAt ℓ) → ℝ) →L[ℝ] (Fin (Φ.dimAt (ℓ + 1)) → ℝ) :=
    ContinuousLinearMap.pi fun r ↦
      ∑ s : Fin (Φ.dimAt ℓ), L.weight r s • ContinuousLinearMap.proj s
  let Dclm : (Fin (Φ.dimAt (ℓ + 1)) → ℝ) →L[ℝ] (Fin (Φ.dimAt (ℓ + 1)) → ℝ) :=
    ContinuousLinearMap.pi fun r ↦ σ' (z r) • ContinuousLinearMap.proj r
  have hLeval : L.eval = fun y ↦ Wclm y + L.bias := by
    funext y r
    rw [NeuralNetwork.AffineLayer.eval_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
    simp [Wclm, sum_apply, smul_eq_mul]
  have hWL : HasFDerivAt L.eval Wclm u := by
    rw [hLeval]
    exact Wclm.hasFDerivAt.add_const L.bias
  have hDact : HasFDerivAt act Dclm z := by
    rw [hasFDerivAt_pi]
    intro r
    exact (hDeriv (z r)).comp_hasFDerivAt z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).hasFDerivAt
  have hg_diff : DifferentiableAt ℝ g (act z) := by
    have hfull : Differentiable ℝ (fun w : Fin (Φ.dimAt (ℓ + 1)) → ℝ ↦
        (Φ.tailANN (ℓ + 1)).realize σ w) :=
      differentiable_tailANN_realize Φ (fun t ↦ (hDeriv t).differentiableAt) (ℓ + 1)
    exact (differentiableAt_pi.mp (hfull (act z))) i
  have hactL : HasFDerivAt (fun y ↦ act (L.eval y)) (Dclm.comp Wclm) u :=
    HasFDerivAt.comp (f := L.eval) (g := act) u hDact hWL
  have hcomp : HasFDerivAt (fun y ↦ g (act (L.eval y)))
      ((fderiv ℝ g (act z)).comp (Dclm.comp Wclm)) u :=
    HasFDerivAt.comp (f := fun y ↦ act (L.eval y)) (g := g) u hg_diff.hasFDerivAt hactL
  have hfn_eq : (fun y : Fin (Φ.dimAt ℓ) → ℝ ↦ (Φ.tailANN ℓ).realize σ y i) =
      fun y ↦ g (act (L.eval y)) := by
    funext y
    exact congrFun (Φ.chain.realize_tailChain_step σ hℓ y) i
  have hdf :
      fderiv ℝ (fun y : Fin (Φ.dimAt ℓ) → ℝ ↦ (Φ.tailANN ℓ).realize σ y i) u =
        (fderiv ℝ g (act z)).comp (Dclm.comp Wclm) := by
    rw [hfn_eq, hcomp.fderiv]
  rw [hdf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hv : Dclm (Wclm (Pi.single j (1 : ℝ))) =
      ∑ r : Fin (Φ.dimAt (ℓ + 1)), (σ' (z r) * L.weight r j) • Pi.single r (1 : ℝ) := by
    conv_lhs => rw [vec_eq_sum_single (Dclm (Wclm (Pi.single j (1 : ℝ))))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Dclm, Wclm, sum_apply, smul_eq_mul, Pi.single_apply]
  rw [hv, map_sum]
  have hmul : (nnTailJacobian Φ σ (ℓ + 1) (act z) * diagDerivMatrix σ' z * L.weight) i j =
      ∑ r : Fin (Φ.dimAt (ℓ + 1)),
        (nnTailJacobian Φ σ (ℓ + 1) (act z) i r * σ' (z r)) * L.weight r j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [diagDerivMatrix_def, Matrix.mul_diagonal]
  rw [hmul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul, nnTailJacobian_apply]
  have hr_eq : coordPartial (fun y ↦ (Φ.tailANN (ℓ + 1)).realize σ y i) r (act z) =
      fderiv ℝ g (act z) (Pi.single r 1) := by
    refine (coordPartial_apply _ _ _).trans ?_
    rfl
  rw [hr_eq]
  ring

/-- Equation `eq: jacobian recursion`: layerwise Jacobian recursion evaluated along the network
activations `Φ.hiddenActivation σ ℓ x` and pre-activations `Φ.preActivation σ (ℓ + 1) x`. -/
theorem nnTailJacobian_step (Φ : NeuralNetwork.ANN) {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t) {ℓ : ℕ} (hℓ : ℓ < Φ.hiddenLength)
    (x : Fin Φ.inDim → ℝ) :
    nnTailJacobian Φ σ ℓ (Φ.hiddenActivation σ ℓ x) =
      nnTailJacobian Φ σ (ℓ + 1) (Φ.hiddenActivation σ (ℓ + 1) x) *
        diagDerivMatrix σ' (Φ.preActivation σ (ℓ + 1) x) * (Φ.layerAt ℓ).weight := by
  have hℓ_len : ℓ < Φ.length := by rw [Φ.hiddenLength_def] at hℓ; omega
  rw [nnTailJacobian_step_at Φ hDeriv hℓ (Φ.hiddenActivation σ ℓ x),
    ← Φ.preActivation_succ_eq_layerAt_eval σ hℓ_len x,
    ← Φ.hiddenActivation_succ_eq_multidimAct σ hℓ x]

/-! ### Algorithm 7 (`alg: nn jac bounds`) and Interval Properties -/

/-- **Algorithm 7 (`alg: nn jac bounds`)**: interval Jacobian matrix `Jac_{Φ, ℓ, Σ, Σ'}(K)`
computed by backward recursion from layer `L = Φ.hiddenLength` down to `ℓ`. -/
noncomputable def jacBox (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ) (ℓ : ℕ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    Matrix (Fin Φ.outDim) (Fin (Φ.dimAt ℓ)) (NonemptyInterval ℝ) :=
  if ℓ < Φ.hiddenLength then
    NonemptyInterval.matMul
      (NonemptyInterval.matMul (jacBox Φ Fσ Fσ' (ℓ + 1) K)
        (NonemptyInterval.diagMat (fun r ↦ Fσ' (fvalPre Φ Fσ (ℓ + 1) K r))))
      (NonemptyInterval.pureMat (Φ.layerAt ℓ).weight)
  else if hℓeq : ℓ = Φ.hiddenLength then
    NonemptyInterval.pureMat (hℓeq ▸ lastLayerWeight Φ)
  else
    0
termination_by Φ.hiddenLength - ℓ
decreasing_by omega

theorem jacBox_step (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ) {ℓ : ℕ}
    (hℓ : ℓ < Φ.hiddenLength) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    jacBox Φ Fσ Fσ' ℓ K =
      NonemptyInterval.matMul
        (NonemptyInterval.matMul (jacBox Φ Fσ Fσ' (ℓ + 1) K)
          (NonemptyInterval.diagMat (fun r ↦ Fσ' (fvalPre Φ Fσ (ℓ + 1) K r))))
        (NonemptyInterval.pureMat (Φ.layerAt ℓ).weight) := by
  rw [jacBox]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hℓ h

@[simp]
theorem jacBox_hiddenLength (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    jacBox Φ Fσ Fσ' Φ.hiddenLength K = NonemptyInterval.pureMat (lastLayerWeight Φ) := by
  rw [jacBox]
  split_ifs with h1 h2
  · exact absurd h1 (lt_irrefl _)
  · rfl
  · exact absurd rfl h2

/-- **Proposition `prop: jac interval extension`**: if `Fσ` and `Fσ'` are global interval
extensions of `σ` and `σ'`, then `jacBox Φ Fσ Fσ' ℓ` is an interval extension of
`x ↦ nnTailJacobian Φ σ ℓ (Φ.hiddenActivation σ ℓ x)` for every `ℓ ≤ Φ.hiddenLength`. -/
theorem isBoxMatExtension_jacBox {σ σ' : ℝ → ℝ} (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hext : IsGlobalIntervalExtension₁ σ Fσ)
    (hext' : IsGlobalIntervalExtension₁ σ' Fσ')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) :
    NonemptyInterval.IsBoxMatExtension Ω
      (fun x ↦ nnTailJacobian Φ σ ℓ (Φ.hiddenActivation σ ℓ x))
      (jacBox Φ Fσ Fσ' ℓ) := by
  suffices h : ∀ (m ℓ : ℕ), Φ.hiddenLength - ℓ = m → ℓ ≤ Φ.hiddenLength →
      NonemptyInterval.IsBoxMatExtension Ω
        (fun x ↦ nnTailJacobian Φ σ ℓ (Φ.hiddenActivation σ ℓ x))
        (jacBox Φ Fσ Fσ' ℓ) from
    h (Φ.hiddenLength - ℓ) ℓ rfl hℓ
  intro m
  induction m with
  | zero =>
    intro ℓ hm hℓ'
    have hEq : ℓ = Φ.hiddenLength := by omega
    subst hEq
    rw [NonemptyInterval.isBoxMatExtension_iff]
    intro x _
    rw [jacBox_hiddenLength, nnTailJacobian_hiddenLength]
  | succ m ih =>
    intro ℓ hm hℓ'
    have hlt : ℓ < Φ.hiddenLength := by omega
    have ih1 := ih (ℓ + 1) (by omega) (by omega)
    rw [NonemptyInterval.isBoxMatExtension_iff] at ih1 ⊢
    intro x hx
    rw [jacBox_step Φ Fσ Fσ' hlt, ih1 x hx, fvalPre_pureVec hext Φ (ℓ + 1) x]
    have hdiag :
        NonemptyInterval.diagMat
            (fun r ↦ Fσ' (NonemptyInterval.pureVec (Φ.preActivation σ (ℓ + 1) x) r)) =
          NonemptyInterval.pureMat
            (diagDerivMatrix σ' (Φ.preActivation σ (ℓ + 1) x)) := by
      have hext_vec :
          (fun r ↦ Fσ' (NonemptyInterval.pureVec (Φ.preActivation σ (ℓ + 1) x) r)) =
            NonemptyInterval.pureVec (fun r ↦ σ' (Φ.preActivation σ (ℓ + 1) x r)) := by
        funext r
        rw [NonemptyInterval.pureVec_apply, NonemptyInterval.pureVec_apply,
          (isGlobalIntervalExtension₁_iff σ' Fσ').mp hext' _]
      rw [hext_vec, NonemptyInterval.diagMat_pureVec, diagDerivMatrix_def]
    rw [hdiag, NonemptyInterval.matMul_pureMat, NonemptyInterval.matMul_pureMat,
      nnTailJacobian_step Φ hDeriv hlt x]

/-- Entrywise monotonicity of `jacBox` under global inclusion isotonicity of `Fσ` and `Fσ'`. -/
theorem jacBox_mono {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ)
    (hmono' : IsGlobalInclusionMonotonic₁ Fσ')
    (Φ : NeuralNetwork.ANN) {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength)
    {K' K : Fin Φ.inDim → NonemptyInterval ℝ} (hKK' : K' ≤ K) (i : Fin Φ.outDim)
    (j : Fin (Φ.dimAt ℓ)) :
    jacBox Φ Fσ Fσ' ℓ K' i j ≤ jacBox Φ Fσ Fσ' ℓ K i j := by
  suffices h : ∀ (m ℓ : ℕ), Φ.hiddenLength - ℓ = m → ℓ ≤ Φ.hiddenLength →
      ∀ i j, jacBox Φ Fσ Fσ' ℓ K' i j ≤ jacBox Φ Fσ Fσ' ℓ K i j from
    h (Φ.hiddenLength - ℓ) ℓ rfl hℓ i j
  intro m
  induction m with
  | zero =>
    intro ℓ hm hℓ' i j
    have hEq : ℓ = Φ.hiddenLength := by omega
    subst hEq
    rw [jacBox_hiddenLength, jacBox_hiddenLength]
  | succ m ih =>
    intro ℓ hm hℓ' i j
    have hlt : ℓ < Φ.hiddenLength := by omega
    have ih1 := ih (ℓ + 1) (by omega) (by omega)
    rw [jacBox_step Φ Fσ Fσ' hlt, jacBox_step Φ Fσ Fσ' hlt]
    refine NonemptyInterval.matMul_mono ?_ (fun _ _ ↦ le_rfl) i j
    refine NonemptyInterval.matMul_mono ih1 (NonemptyInterval.diagMat_mono fun r ↦ ?_)
    exact (isGlobalInclusionMonotonic₁_iff Fσ').mp hmono' _ _
      (fvalPre_mono hmono Φ (ℓ + 1) hKK' r)

/-- **Proposition `prop: jac inclusion isotonic`**: `jacBox Φ Fσ Fσ' ℓ` is entrywise inclusion
isotonic on subboxes of `Ω` for every `ℓ ≤ Φ.hiddenLength`. -/
theorem isBoxMatInclusionMonotonicOn_jacBox {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ)
    (hmono' : IsGlobalInclusionMonotonic₁ Fσ')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) :
    IsBoxMatInclusionMonotonicOn Ω (jacBox Φ Fσ Fσ' ℓ) :=
  (isBoxMatInclusionMonotonicOn_iff Ω (jacBox Φ Fσ Fσ' ℓ)).mpr
    fun _ _ _ _ hKK' i j ↦ jacBox_mono hmono hmono' Φ hℓ hKK' i j

/-- **Corollary `cor: jac int encl` (Moore form)**: if `Fσ` and `Fσ'` are inclusion-isotonic
interval extensions of `σ` and `σ'`, then `jacBox Φ Fσ Fσ' ℓ` is a box matrix enclosure of
`x ↦ nnTailJacobian Φ σ ℓ (Φ.hiddenActivation σ ℓ x)`. -/
theorem isBoxMatEnclosure_jacBox_of_extension_of_mono {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hext : IsGlobalIntervalExtension₁ σ Fσ)
    (hext' : IsGlobalIntervalExtension₁ σ' Fσ')
    (hmono : IsGlobalInclusionMonotonic₁ Fσ)
    (hmono' : IsGlobalInclusionMonotonic₁ Fσ')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) :
    NonemptyInterval.IsBoxMatEnclosure Ω
      (fun x ↦ nnTailJacobian Φ σ ℓ (Φ.hiddenActivation σ ℓ x))
      (jacBox Φ Fσ Fσ' ℓ) :=
  NonemptyInterval.isBoxMatEnclosure_of_extension_of_mono
    ((isBoxMatInclusionMonotonicOn_iff Ω (jacBox Φ Fσ Fσ' ℓ)).mp
      (isBoxMatInclusionMonotonicOn_jacBox hmono hmono' Φ Ω hℓ))
    (isBoxMatExtension_jacBox hDeriv hext hext' Φ Ω hℓ)

/-- **Corollary `cor: jac int encl` (enclosure form)**: if `Fσ` and `Fσ'` are global interval
enclosures of `σ` and `σ'`, then `jacBox Φ Fσ Fσ' ℓ` is a box matrix enclosure of
`x ↦ nnTailJacobian Φ σ ℓ (Φ.hiddenActivation σ ℓ x)` for every `ℓ ≤ Φ.hiddenLength`. -/
theorem isBoxMatEnclosure_jacBox {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hEnc' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) :
    NonemptyInterval.IsBoxMatEnclosure Ω
      (fun x ↦ nnTailJacobian Φ σ ℓ (Φ.hiddenActivation σ ℓ x))
      (jacBox Φ Fσ Fσ' ℓ) := by
  have hmono : IsGlobalInclusionMonotonic₁ Fσ :=
    ((isGlobalIntervalEnclosure₁_iff σ Fσ).mp hEnc).1
  have hmono' : IsGlobalInclusionMonotonic₁ Fσ' :=
    ((isGlobalIntervalEnclosure₁_iff σ' Fσ').mp hEnc').1
  refine (NonemptyInterval.isBoxMatEnclosure_iff _ _ _).mpr
    ⟨(isBoxMatInclusionMonotonicOn_iff Ω (jacBox Φ Fσ Fσ' ℓ)).mp
      (isBoxMatInclusionMonotonicOn_jacBox hmono hmono' Φ Ω hℓ), ?_⟩
  suffices h : ∀ (m ℓ : ℕ), Φ.hiddenLength - ℓ = m → ℓ ≤ Φ.hiddenLength →
      ∀ K, K ≤ Ω → ∀ x ∈ NonemptyInterval.boxSet K, ∀ i j,
        nnTailJacobian Φ σ ℓ (Φ.hiddenActivation σ ℓ x) i j ∈
          jacBox Φ Fσ Fσ' ℓ K i j from
    h (Φ.hiddenLength - ℓ) ℓ rfl hℓ
  intro m
  induction m with
  | zero =>
    intro ℓ hm hℓ' K _ x _ i j
    have hEq : ℓ = Φ.hiddenLength := by omega
    subst hEq
    rw [jacBox_hiddenLength, nnTailJacobian_hiddenLength, NonemptyInterval.pureMat_apply]
    exact NonemptyInterval.mem_pure.mpr rfl
  | succ m ih =>
    intro ℓ hm hℓ' K hK x hx i j
    have hlt : ℓ < Φ.hiddenLength := by omega
    have ih1 := ih (ℓ + 1) (by omega) (by omega) K hK x hx
    rw [nnTailJacobian_step Φ hDeriv hlt x, jacBox_step Φ Fσ Fσ' hlt K]
    refine NonemptyInterval.mul_mem_matMul ?_
      (fun _ _ ↦ by rw [NonemptyInterval.pureMat_apply]; exact NonemptyInterval.mem_pure.mpr rfl)
      i j
    refine NonemptyInterval.mul_mem_matMul ih1 fun r s ↦ ?_
    by_cases hrs : r = s
    · subst hrs
      rw [diagDerivMatrix_diag, NonemptyInterval.diagMat_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hpre := (NonemptyInterval.isBoxIntervalEnclosure_iff _ _ _).mp
        (isBoxIntervalEnclosure_fvalPre hEnc Φ Ω (ℓ + 1))
      exact ((isGlobalIntervalEnclosure₁_iff σ' Fσ').mp hEnc').2 _ _ (hpre.2 K hK x hx r)
    · rw [diagDerivMatrix_off_diag _ _ hrs, NonemptyInterval.diagMat_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hrs]
      exact ⟨le_rfl, le_rfl⟩

/-- **Proposition `prop: jac hölder`**: if `Fσ` and `Fσ'` are inclusion-isotonic global Hölder
interval maps, then `jacBox Φ Fσ Fσ' ℓ` is matrix box-Hölder continuous on `Ω` for every
`ℓ ≤ Φ.hiddenLength`. -/
theorem isBoxMatHolder_jacBox
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ} {C_σ γ_σ C_σ' γ_σ' : ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ)
    (hhold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    (hmono' : IsGlobalInclusionMonotonic₁ Fσ')
    (hhold' : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) :
    ∃ C > 0, ∃ γ ∈ Ioc 0 1,
      NonemptyInterval.IsBoxMatHolder Ω (jacBox Φ Fσ Fσ' ℓ) C γ := by
  suffices h : ∀ (m ℓ : ℕ), Φ.hiddenLength - ℓ = m → ℓ ≤ Φ.hiddenLength →
      ∃ C > 0, ∃ γ ∈ Ioc 0 1,
        NonemptyInterval.IsBoxMatHolder Ω (jacBox Φ Fσ Fσ' ℓ) C γ from
    h (Φ.hiddenLength - ℓ) ℓ rfl hℓ
  intro m
  induction m with
  | zero =>
    intro ℓ hm hℓ'
    have hEq : ℓ = Φ.hiddenLength := by omega
    subst hEq
    refine ⟨1, zero_lt_one, 1, ⟨zero_lt_one, le_rfl⟩,
      (NonemptyInterval.isBoxMatHolder_iff _ _ _ _).mpr
        ⟨zero_lt_one, ⟨zero_lt_one, le_rfl⟩, fun K _ ↦ ?_⟩⟩
    rw [jacBox_hiddenLength, NonemptyInterval.matWidth_pureMat, one_mul, Real.rpow_one]
    exact NonemptyInterval.boxWidth_nonneg K
  | succ m ih =>
    intro ℓ hm hℓ'
    have hlt : ℓ < Φ.hiddenLength := by omega
    have hℓ1_le : ℓ + 1 ≤ Φ.hiddenLength := by omega
    have hℓ1_len : ℓ + 1 ≤ Φ.length := by rw [Φ.hiddenLength_def] at hlt; omega
    obtain ⟨C₁, _, γ₁, _, hHold₁⟩ := ih (ℓ + 1) (by omega) hℓ1_le
    have hm₁ := isBoxMatInclusionMonotonicOn_jacBox hmono hmono' Φ Ω hℓ1_le
    have hPreHold := isBoxHolder_fvalPre Φ hhold Ω (by omega) hℓ1_len
    have hActHold := isBoxHolder_multidimAct_comp hhold' hPreHold
    have hDiagHold : NonemptyInterval.IsBoxMatHolder Ω
        (fun K ↦ NonemptyInterval.diagMat (fun r ↦ Fσ' (fvalPre Φ Fσ (ℓ + 1) K r)))
        (C_σ' * max (fvalHolderConst Φ C_σ γ_σ (ℓ + 1)) 1 ^ γ_σ')
        (γ_σ' * γ_σ ^ (ℓ + 1 - 1)) :=
      isBoxMatHolder_diagMat_of_holder hActHold
    have hmDiag : IsBoxMatInclusionMonotonicOn Ω
        (fun K ↦ NonemptyInterval.diagMat (fun r ↦ Fσ' (fvalPre Φ Fσ (ℓ + 1) K r))) :=
      (isBoxMatInclusionMonotonicOn_iff _ _).mpr fun K' K _ _ hKK' ↦
        NonemptyInterval.diagMat_mono fun r ↦
          (isGlobalInclusionMonotonic₁_iff Fσ').mp hmono' _ _
            (fvalPre_mono hmono Φ (ℓ + 1) hKK' r)
    obtain ⟨C₂, _, hMulHold⟩ := isBoxMatHolder_mul hm₁ hmDiag hHold₁ hDiagHold
    have hRightHold := isBoxMatHolder_mul_pureMat_right hMulHold (Φ.layerAt ℓ).weight
    have hRight' := (NonemptyInterval.isBoxMatHolder_iff _ _ _ _).mp hRightHold
    refine ⟨_, hRight'.1, _, hRight'.2.1,
      (NonemptyInterval.isBoxMatHolder_iff _ _ _ _).mpr ⟨hRight'.1, hRight'.2.1, fun K hK ↦ ?_⟩⟩
    rw [jacBox_step Φ Fσ Fσ' hlt K]
    exact hRight'.2.2 K hK

/-- Scalar box-Hölder continuity of each entry `(i, j)` of `jacBox Φ Fσ Fσ' ℓ` on `Ω`. -/
theorem isBoxHolder₁_jacBox_entry
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ} {C_σ γ_σ C_σ' γ_σ' : ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ)
    (hhold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    (hmono' : IsGlobalInclusionMonotonic₁ Fσ')
    (hhold' : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) (i : Fin Φ.outDim) (j : Fin (Φ.dimAt ℓ)) :
    ∃ C > 0, ∃ γ ∈ Ioc 0 1,
      NonemptyInterval.IsBoxHolder₁ Ω (fun K ↦ jacBox Φ Fσ Fσ' ℓ K i j) C γ := by
  obtain ⟨C, hC, γ, hγ, hMat⟩ := isBoxMatHolder_jacBox hmono hhold hmono' hhold' Φ Ω hℓ
  exact ⟨C, hC, γ, hγ, isBoxHolder₁_entry_of_isBoxMatHolder hMat i j⟩

/-- Scalar box interval enclosure of each entry `(i, j)` of `nnTailJacobian` via `jacBox`. -/
theorem isBoxIntervalEnclosure₁_jacBox_entry {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hEnc' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) (i : Fin Φ.outDim) (j : Fin (Φ.dimAt ℓ)) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω
      (fun x ↦ nnTailJacobian Φ σ ℓ (Φ.hiddenActivation σ ℓ x) i j)
      (fun K ↦ jacBox Φ Fσ Fσ' ℓ K i j) := by
  have hMat := (NonemptyInterval.isBoxMatEnclosure_iff _ _ _).mp
    (isBoxMatEnclosure_jacBox hDeriv hEnc hEnc' Φ Ω hℓ)
  exact (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr
    ⟨(NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mpr
      fun K' K hK' hK hKK' ↦ hMat.1 K' K hK' hK hKK' i j,
      fun K hK x hx ↦ hMat.2 K hK x hx i j⟩

/-! ### Remark `rem: local lipschitz from jac` (`main.tex:1337–1343`) -/

/-- Certified local Lipschitz constant `L_K := ‖Jac_{Φ, 0, Σ, Σ'}(K)‖` of `Φ` on `K`
(Remark `rem: local lipschitz from jac`, `main.tex:1337–1343`). -/
@[expose] noncomputable def jacLocalLipschitz (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) : ℝ :=
  NonemptyInterval.matRowSumNorm (jacBox Φ Fσ Fσ' 0 K)

lemma jacLocalLipschitz_def (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    jacLocalLipschitz Φ Fσ Fσ' K = NonemptyInterval.matRowSumNorm (jacBox Φ Fσ Fσ' 0 K) := rfl

@[simp]
theorem jacLocalLipschitz_nonneg (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    0 ≤ jacLocalLipschitz Φ Fσ Fσ' K :=
  NonemptyInterval.matRowSumNorm_nonneg _

/-- For every `x ∈ boxSet K` with `K ≤ Ω`, the real Jacobian row-sum norm `‖∇Φ(x)‖_{∞,∞}` is
bounded by `jacLocalLipschitz Φ Fσ Fσ' K`. -/
theorem realMatRowSumNorm_nnTailJacobian_le_jacLocalLipschitz {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hEnc' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω)
    {x : Fin Φ.inDim → ℝ} (hx : x ∈ NonemptyInterval.boxSet K) :
    NonemptyInterval.realMatRowSumNorm (nnTailJacobian Φ σ 0 x) ≤
      jacLocalLipschitz Φ Fσ Fσ' K := by
  have hEncMat := (NonemptyInterval.isBoxMatEnclosure_iff _ _ _).mp
    (isBoxMatEnclosure_jacBox hDeriv hEnc hEnc' Φ Ω (Nat.zero_le _))
  have hmem : ∀ i j, nnTailJacobian Φ σ 0 x i j ∈ jacBox Φ Fσ Fσ' 0 K i j := by
    intro i j
    have h0 := hEncMat.2 K hK x hx i j
    rwa [Φ.hiddenActivation_zero σ x] at h0
  rw [jacLocalLipschitz_def]
  exact NonemptyInterval.realMatRowSumNorm_le_matRowSumNorm hmem

/-- The sup-norm box distance `boxDist x y` equals the `Pi` norm `‖x - y‖` on `Fin d → ℝ`. -/
theorem boxDist_eq_norm_sub {d : ℕ} (x y : Fin d → ℝ) : boxDist x y = ‖x - y‖ := by
  rw [boxDist_def, Pi.norm_def]
  exact congrArg NNReal.toReal
    (Finset.sup_congr rfl fun j _ ↦ Subtype.ext (Real.norm_eq_abs (x j - y j)).symm)

private lemma row_sum_le_realMatRowSumNorm {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix M N ℝ) (i : M) :
    ∑ j : N, |B i j| ≤ NonemptyInterval.realMatRowSumNorm B := by
  have h := NonemptyInterval.row_sum_le_matRowSumNorm (NonemptyInterval.pureMat B) i
  rw [NonemptyInterval.matRowSumNorm_pureMat] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) h
  rw [NonemptyInterval.pureMat_apply, NonemptyInterval.norm_pure]

/-- Certified componentwise local Lipschitz bound for `Φ.realize σ` on `boxSet K` with
constant `jacLocalLipschitz Φ Fσ Fσ' K` (Remark `rem: local lipschitz from jac`). -/
theorem abs_realize_sub_le_jacLocalLipschitz {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hEnc' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω)
    {x y : Fin Φ.inDim → ℝ} (hx : x ∈ NonemptyInterval.boxSet K)
    (hy : y ∈ NonemptyInterval.boxSet K) (i : Fin Φ.outDim) :
    |Φ.realize σ x i - Φ.realize σ y i| ≤ jacLocalLipschitz Φ Fσ Fσ' K * boxDist x y := by
  let f : (Fin Φ.inDim → ℝ) → ℝ := fun z ↦ Φ.realize σ z i
  have hdiff0 : Differentiable ℝ (Φ.realize σ) := by
    have htail := differentiable_tailANN_realize Φ (fun t ↦ (hDeriv t).differentiableAt) 0
    rwa [NeuralNetwork.ANN.tailANN_zero] at htail
  have hdiff : ∀ z ∈ NonemptyInterval.boxSet K, DifferentiableAt ℝ f z := fun z _ ↦
    (differentiableAt_pi.mp (hdiff0 z)) i
  have hbound : ∀ z ∈ NonemptyInterval.boxSet K,
      ‖fderiv ℝ f z‖ ≤ jacLocalLipschitz Φ Fσ Fσ' K := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (jacLocalLipschitz_nonneg Φ Fσ Fσ' K) fun v ↦ ?_
    have hv_sum : fderiv ℝ f z v = ∑ j : Fin Φ.inDim, v j * nnTailJacobian Φ σ 0 z i j := by
      conv_lhs => rw [vec_eq_sum_single v, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, nnTailJacobian_zero_apply, coordPartial_apply]
    have hrow : ∑ j : Fin Φ.inDim, |nnTailJacobian Φ σ 0 z i j| ≤
        NonemptyInterval.realMatRowSumNorm (nnTailJacobian Φ σ 0 z) :=
      row_sum_le_realMatRowSumNorm (nnTailJacobian Φ σ 0 z) i
    have hrow_lip : ∑ j : Fin Φ.inDim, |nnTailJacobian Φ σ 0 z i j| ≤
        jacLocalLipschitz Φ Fσ Fσ' K :=
      hrow.trans (realMatRowSumNorm_nnTailJacobian_le_jacLocalLipschitz
        hDeriv hEnc hEnc' Φ Ω hK hz)
    calc ‖fderiv ℝ f z v‖
        = |∑ j : Fin Φ.inDim, v j * nnTailJacobian Φ σ 0 z i j| := by
            rw [hv_sum, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin Φ.inDim, |v j * nnTailJacobian Φ σ 0 z i j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin Φ.inDim, |v j| * |nnTailJacobian Φ σ 0 z i j| :=
            Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin Φ.inDim, ‖v‖ * |nnTailJacobian Φ σ 0 z i j| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v j)) (abs_nonneg _)
      _ = ‖v‖ * ∑ j : Fin Φ.inDim, |nnTailJacobian Φ σ 0 z i j| := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖v‖ * jacLocalLipschitz Φ Fσ Fσ' K :=
            mul_le_mul_of_nonneg_left hrow_lip (norm_nonneg v)
      _ = jacLocalLipschitz Φ Fσ Fσ' K * ‖v‖ := mul_comm _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (NonemptyInterval.convex_boxSet K) hy hx
  simpa [f, Real.norm_eq_abs, boxDist_eq_norm_sub] using hmvt

/-- Certified vector local Lipschitz bound for `Φ.realize σ` on `boxSet K` with constant
`jacLocalLipschitz Φ Fσ Fσ' K` (Remark `rem: local lipschitz from jac`). -/
theorem norm_realize_sub_le_jacLocalLipschitz {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hEnc' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {K : Fin Φ.inDim → NonemptyInterval ℝ} (hK : K ≤ Ω)
    {x y : Fin Φ.inDim → ℝ} (hx : x ∈ NonemptyInterval.boxSet K)
    (hy : y ∈ NonemptyInterval.boxSet K) :
    ‖Φ.realize σ x - Φ.realize σ y‖ ≤ jacLocalLipschitz Φ Fσ Fσ' K * boxDist x y := by
  have hnn : 0 ≤ jacLocalLipschitz Φ Fσ Fσ' K * boxDist x y :=
    mul_nonneg (jacLocalLipschitz_nonneg Φ Fσ Fσ' K) (boxDist_nonneg x y)
  refine (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_realize_sub_le_jacLocalLipschitz hDeriv hEnc hEnc' Φ Ω hK hx hy i

/-! ### Corollary `corr:mainW1p` and Note 2 (`p = ∞` vs `1 ≤ p < ∞`) -/

/-- Exact partial derivative family `D^α Φ_i(x)` used in the `W^{1,p}` quadrature instance. -/
noncomputable def w1pDerivReal (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (α : MultiIndex Φ.inDim) (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) : ℝ :=
  multiIndexPartialDeriv α (fun y ↦ Φ.realize σ y i) x

lemma w1pDerivReal_def (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (α : MultiIndex Φ.inDim) :
    w1pDerivReal Φ σ α =
      fun x i ↦ multiIndexPartialDeriv α (fun y ↦ Φ.realize σ y i) x := by
  funext x i
  rw [w1pDerivReal]

@[simp]
lemma w1pDerivReal_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (α : MultiIndex Φ.inDim)
    (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) :
    w1pDerivReal Φ σ α x i = multiIndexPartialDeriv α (fun y ↦ Φ.realize σ y i) x := by
  rw [w1pDerivReal]

lemma w1pDerivReal_zero (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) :
    w1pDerivReal Φ σ 0 x i = Φ.realize σ x i := by
  rw [w1pDerivReal_apply, multiIndexPartialDeriv_zero]

/-- Derivative box enclosure `F_{Φ, α, i}(K)` for `|α| ≤ 1`: uses `fvalOut` when `α = 0` and
`jacBox ... 0 K i j` when `α = unitMultiIndex j`, selected computably via `List.find?`. -/
noncomputable def w1pDerivEncl (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (α : MultiIndex Φ.inDim) (i : Fin Φ.outDim)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  match (List.finRange Φ.inDim).find? (fun j ↦ α j != 0) with
  | none => fvalOut Φ Fσ K i
  | some j => jacBox Φ Fσ Fσ' 0 K i j

lemma w1pDerivEncl_def (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (α : MultiIndex Φ.inDim) (i : Fin Φ.outDim) :
    w1pDerivEncl Φ Fσ Fσ' α i = fun K ↦
      match (List.finRange Φ.inDim).find? (fun j ↦ α j != 0) with
      | none => fvalOut Φ Fσ K i
      | some j => jacBox Φ Fσ Fσ' 0 K i j := by
  funext K
  rw [w1pDerivEncl]
  rfl

@[simp]
lemma w1pDerivEncl_zero (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (i : Fin Φ.outDim) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    w1pDerivEncl Φ Fσ Fσ' 0 i K = fvalOut Φ Fσ K i := by
  have hnone : (List.finRange Φ.inDim).find? (fun j ↦ ((0 : MultiIndex Φ.inDim) j != 0)) =
      none := List.find?_eq_none.mpr fun j _ ↦ by simp
  rw [w1pDerivEncl, hnone]

@[simp]
lemma w1pDerivEncl_unitMultiIndex (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (j : Fin Φ.inDim) (i : Fin Φ.outDim) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    w1pDerivEncl Φ Fσ Fσ' (MeasureTheory.unitMultiIndex j) i K =
      jacBox Φ Fσ Fσ' 0 K i j := by
  have hsome :
      (List.finRange Φ.inDim).find?
          (fun r ↦ (MeasureTheory.unitMultiIndex j r != 0)) = some j := by
    cases h : (List.finRange Φ.inDim).find?
        (fun r ↦ (MeasureTheory.unitMultiIndex j r != 0)) with
    | none =>
      have hff := List.find?_eq_none.mp h j (List.mem_finRange j)
      simp [MeasureTheory.unitMultiIndex_self] at hff
    | some r =>
      have hr : (MeasureTheory.unitMultiIndex j r != 0) = true :=
        List.find?_some (p := fun s ↦ MeasureTheory.unitMultiIndex j s != 0) h
      have hrj : r = j := by
        by_contra hne
        simp [MeasureTheory.unitMultiIndex_of_ne hne] at hr
      subst hrj
      rfl
  rw [w1pDerivEncl, hsome]

/-- Characterization of multi-indices of total order at most `1`: `α = 0` or `α = unitMultiIndex
j` for some coordinate `j : Fin d`. -/
lemma mem_multiIndicesLe_one_iff {d : ℕ} {α : MultiIndex d} :
    α ∈ MeasureTheory.multiIndicesLe d 1 ↔
      α = 0 ∨ ∃ j : Fin d, α = MeasureTheory.unitMultiIndex j := by
  rw [MeasureTheory.mem_multiIndicesLe, MeasureTheory.multiIndexAbs_apply]
  constructor
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · left
      funext i
      exact Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
    · right
      have hex : ∃ j : Fin d, α j ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hs0 : ∑ i : Fin d, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hnone i
        omega
      obtain ⟨j, hj⟩ := hex
      have hj1 : 1 ≤ α j := Nat.pos_of_ne_zero hj
      have hjle : α j ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h1.le
      refine ⟨j, funext fun k ↦ ?_⟩
      by_cases hkj : k = j
      · subst hkj
        rw [MeasureTheory.unitMultiIndex_self]
        omega
      · rw [MeasureTheory.unitMultiIndex_of_ne hkj]
        have hsum2 : α k + α j ≤ ∑ i : Fin d, α i := by
          have hsub : {k, j} ⊆ (Finset.univ : Finset (Fin d)) := Finset.subset_univ _
          calc α k + α j = ∑ i ∈ ({k, j} : Finset (Fin d)), α i := by
                rw [Finset.sum_pair hkj]
            _ ≤ ∑ i : Fin d, α i := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                Nat.zero_le _
        omega
  · rintro (rfl | ⟨j, rfl⟩)
    · simp
    · simpa [MeasureTheory.multiIndexAbs_apply] using
        (MeasureTheory.multiIndexAbs_unitMultiIndex j).le

/-- The `W^{1,p}(Ω; ℝ^{d_{L+1}})` integrand `f_{Φ, 1, p}`. -/
noncomputable def w1pIntegrand (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ)
    (x : Fin Φ.inDim → ℝ) : ℝ :=
  sobolevIntegrand 1 p (w1pDerivReal Φ σ) x

lemma w1pIntegrand_def (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ) :
    w1pIntegrand Φ σ p = sobolevIntegrand 1 p (w1pDerivReal Φ σ) := by
  funext x
  rw [w1pIntegrand]

@[simp]
lemma w1pIntegrand_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ)
    (x : Fin Φ.inDim → ℝ) :
    w1pIntegrand Φ σ p x = sobolevIntegrand 1 p (w1pDerivReal Φ σ) x := by
  rw [w1pIntegrand]

lemma w1pIntegrand_nonneg (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ)
    (x : Fin Φ.inDim → ℝ) : 0 ≤ w1pIntegrand Φ σ p x :=
  sobolevIntegrand_nonneg 1 p (w1pDerivReal Φ σ) x

/-- The `W^{1,p}` interval enclosure `F_{Φ, 1, p}(K)` built from `fvalOut` and `jacBox`. -/
noncomputable def w1pEnclosure (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  sobolevIntervalEnclosure 1 p hp (w1pDerivEncl Φ Fσ Fσ') K

lemma w1pEnclosure_def (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p) :
    w1pEnclosure Φ Fσ Fσ' p hp =
      sobolevIntervalEnclosure 1 p hp (w1pDerivEncl Φ Fσ Fσ') := by
  funext K
  rw [w1pEnclosure]

@[simp]
lemma w1pEnclosure_apply (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    w1pEnclosure Φ Fσ Fσ' p hp K =
      sobolevIntervalEnclosure 1 p hp (w1pDerivEncl Φ Fσ Fσ') K := by
  rw [w1pEnclosure]

theorem w1pEnclosure_fst_nonneg (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    0 ≤ (w1pEnclosure Φ Fσ Fσ' p hp K).fst :=
  sobolevIntervalEnclosure_fst_nonneg 1 p hp _ K

private lemma isBoxIntervalEnclosure₁_w1pDerivEncl (Φ : NeuralNetwork.ANN) {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hFσ' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    ∀ α ∈ MeasureTheory.multiIndicesLe Φ.inDim 1, ∀ i : Fin Φ.outDim,
      NonemptyInterval.IsBoxIntervalEnclosure₁ Ω
        (fun x ↦ w1pDerivReal Φ σ α x i) (w1pDerivEncl Φ Fσ Fσ' α i) := by
  intro α hα i
  rcases mem_multiIndicesLe_one_iff.mp hα with rfl | ⟨j, rfl⟩
  · have hOut := (NonemptyInterval.isBoxIntervalEnclosure_iff _ _ _).mp
      (isBoxIntervalEnclosure_fvalOut hFσ Φ Ω)
    refine (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr ⟨?_, fun K hK x hx ↦ ?_⟩
    · refine (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mpr fun K' K hK' hK hKK' ↦ ?_
      simp only [w1pDerivEncl_zero]
      exact ((NonemptyInterval.isBoxInclusionMonotonicOn_iff _ _).mp hOut.1) K' K hK' hK hKK' i
    · simp only [w1pDerivReal_zero, w1pDerivEncl_zero]
      exact hOut.2 K hK x hx i
  · have hJac := (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp
      (isBoxIntervalEnclosure₁_jacBox_entry hDeriv hFσ hFσ' Φ Ω (Nat.zero_le _) i j)
    refine (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr ⟨?_, fun K hK x hx ↦ ?_⟩
    · refine (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mpr fun K' K hK' hK hKK' ↦ ?_
      simp only [w1pDerivEncl_unitMultiIndex]
      exact ((NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp hJac.1) K' K hK' hK hKK'
    · simp only [w1pDerivReal_apply, w1pDerivEncl_unitMultiIndex]
      rw [← nnTailJacobian_zero_eq_multiIndexPartialDeriv Φ σ x i j,
        ← Φ.hiddenActivation_zero σ x]
      exact hJac.2 K hK x hx

/-- The `W^{1,p}` quadrature problem instance `P_{1,p} = (f_{Φ,1,p}, F_{Φ,1,p}, Ω)` of
Corollary `corr:mainW1p`. -/
noncomputable def w1pProblemInstance (Φ : NeuralNetwork.ANN) {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hFσ' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (p : ℝ) (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) : ProblemInstance Ω where
  integrand := w1pIntegrand Φ σ p
  enclosure := w1pEnclosure Φ Fσ Fσ' p (by linarith)
  isEnclosure :=
    isBoxIntervalEnclosure₁_sobolevIntervalEnclosure (by linarith)
      (isBoxIntervalEnclosure₁_w1pDerivEncl Φ hDeriv hFσ hFσ' Ω)

@[simp]
lemma w1pProblemInstance_integrand (Φ : NeuralNetwork.ANN) {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hFσ' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (p : ℝ) (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    (w1pProblemInstance Φ hDeriv hFσ hFσ' p hp Ω).integrand = w1pIntegrand Φ σ p := by
  rw [w1pProblemInstance]

@[simp]
lemma w1pProblemInstance_enclosure (Φ : NeuralNetwork.ANN) {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ)
    (hFσ' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (p : ℝ) (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    (w1pProblemInstance Φ hDeriv hFσ hFσ' p hp Ω).enclosure =
      w1pEnclosure Φ Fσ Fσ' p (by linarith) := by
  rw [w1pProblemInstance]

/-- Box Hölder continuity of `w1pEnclosure` on subboxes of `Ω`. -/
theorem isBoxHolder₁_w1pEnclosure (Φ : NeuralNetwork.ANN) (hout : 0 < Φ.outDim)
    {σ σ' : ℝ → ℝ} (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    {C_σ γ_σ : ℝ} (hFσ_hold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    {Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    {C_σ' γ_σ' : ℝ} (hFσ'_hold : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    ∃ C > 0, ∃ γ ∈ Ioc 0 1,
      NonemptyInterval.IsBoxHolder₁ Ω (w1pEnclosure Φ Fσ Fσ' p (by linarith)) C γ := by
  have hmono : IsGlobalInclusionMonotonic₁ Fσ :=
    ((isGlobalIntervalEnclosure₁_iff σ Fσ).mp hFσ_enc).1
  have hmono' : IsGlobalInclusionMonotonic₁ Fσ' :=
    ((isGlobalIntervalEnclosure₁_iff σ' Fσ').mp hFσ'_enc).1
  have hOutHold := (NonemptyInterval.isBoxHolder_iff _ _ _ _).mp
    (isBoxHolder_fvalOut Φ hFσ_hold Ω)
  have hHoldAll : ∀ (α : MultiIndex Φ.inDim) (i : Fin Φ.outDim),
      ∃ C γ, NonemptyInterval.IsBoxHolder₁ Ω (w1pDerivEncl Φ Fσ Fσ' α i) C γ := by
    intro α i
    cases hfind : (List.finRange Φ.inDim).find? (fun j ↦ α j != 0) with
    | none =>
      refine ⟨max (fvalHolderConst Φ C_σ γ_σ Φ.length) 1, γ_σ ^ (Φ.length - 1),
        (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr ⟨hOutHold.1, hOutHold.2.1, fun K hK ↦ ?_⟩⟩
      rw [w1pDerivEncl_def, hfind]
      exact (NonemptyInterval.length_apply_le_boxWidth (fvalOut Φ Fσ K) i).trans
        (hOutHold.2.2 K hK)
    | some j =>
      obtain ⟨C, _, γ, _, hJ⟩ := isBoxHolder₁_jacBox_entry hmono hFσ_hold hmono' hFσ'_hold
        Φ Ω (Nat.zero_le _) i j
      refine ⟨C, γ, (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr ?_⟩
      have hJ' := (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp hJ
      refine ⟨hJ'.1, hJ'.2.1, fun K hK ↦ ?_⟩
      rw [w1pDerivEncl_def, hfind]
      exact hJ'.2.2 K hK
  choose C_arr γ_arr hHold_arr using hHoldAll
  obtain ⟨_, C_tot, hCpos, hHold⟩ := isBoxHolder₁_sobolevIntervalEnclosure hout hp
    (isBoxIntervalEnclosure₁_w1pDerivEncl Φ hDeriv hFσ_enc hFσ'_enc Ω)
    fun α _ i ↦ hHold_arr α i
  have hHold' := (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp hHold
  refine ⟨C_tot, hCpos, _, hHold'.2.1, ?_⟩
  rw [w1pEnclosure_def]
  exact hHold

/-- Any activation `σ` satisfying `hDeriv` and `hFσ'_enc`/`hFσ'_hold` yields a `C¹` network
realization `Φ.realize σ`. -/
theorem contDiff_one_realize (Φ : NeuralNetwork.ANN) {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    {C_σ' γ_σ' : ℝ} (hFσ'_hold : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ') :
    ContDiff ℝ 1 (Φ.realize σ) :=
  Φ.contDiff_realize (contDiff_one_of_hasDerivAt_holder_enclosures hDeriv hFσ'_enc hFσ'_hold)

/-- Under `C¹` smoothness of `Φ.realize σ` and `1 ≤ p`, the `W^{1,p}` integrand is continuous on
every compact box `boxSet Ω`. -/
theorem continuousOn_w1pIntegrand (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ}
    (hΦ_cd : ContDiff ℝ 1 (Φ.realize σ)) {p : ℝ} (hp : 1 ≤ p)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    ContinuousOn (w1pIntegrand Φ σ p) (NonemptyInterval.boxSet Ω) := by
  rw [w1pIntegrand_def]
  refine continuousOn_sobolevIntegrand (by linarith) fun α hα i ↦ ?_
  rcases mem_multiIndicesLe_one_iff.mp hα with rfl | ⟨j, rfl⟩
  · have hcont : Continuous (fun x ↦ w1pDerivReal Φ σ 0 x i) := by
      simp_rw [w1pDerivReal_zero]
      exact (continuous_apply i).comp hΦ_cd.continuous
    exact hcont.continuousOn
  · have hcd_i : ContDiff ℝ 1 (fun y ↦ Φ.realize σ y i) :=
      (contDiff_apply ℝ (fun _ : Fin Φ.outDim ↦ ℝ) i).comp hΦ_cd
    have hfderiv_cont : Continuous (fderiv ℝ (fun y ↦ Φ.realize σ y i)) :=
      hcd_i.continuous_fderiv one_ne_zero
    have hcont : Continuous (fun x ↦ w1pDerivReal Φ σ (MeasureTheory.unitMultiIndex j) x i) := by
      have heq : (fun x ↦ w1pDerivReal Φ σ (MeasureTheory.unitMultiIndex j) x i) =
          fun x ↦ fderiv ℝ (fun y ↦ Φ.realize σ y i) x (Pi.single j 1) := by
        funext x
        rw [w1pDerivReal_apply, ← coordPartial_eq_multiIndexPartialDeriv, coordPartial_apply]
      rw [heq]
      exact hfderiv_cont.clm_apply continuous_const
    exact hcont.continuousOn

/-- Every `C¹` network `Φ.realize σ` belongs to `W^{1,p}(boxSet Ω; ℝ^{d_{L+1}})` for `1 ≤ p`
with weak derivative family `w1pDerivReal Φ σ`. -/
theorem isInSobolev_one_realize (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ}
    (hΦ_cd : ContDiff ℝ 1 (Φ.realize σ)) {p : ℝ} (hp : 1 ≤ p)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    IsInSobolev 1 p (NonemptyInterval.boxSet Ω) (Φ.realize σ) (w1pDerivReal Φ σ) := by
  rw [isInSobolev_iff]
  refine ⟨hp, fun i ↦ ?_, fun α hα i ↦ ?_⟩
  · simp_rw [w1pDerivReal_zero]
    exact Filter.EventuallyEq.rfl
  · have hcd_i : ContDiff ℝ (1 : ℕ) (fun y ↦ Φ.realize σ y i) :=
      (contDiff_apply ℝ (fun _ : Fin Φ.outDim ↦ ℝ) i).comp hΦ_cd
    have hweak := hasMultiIndexWeakDerivOn_of_contDiff (Ω := NonemptyInterval.boxSet Ω)
      hcd_i (MeasureTheory.mem_multiIndicesLe.mp hα)
    refine ⟨hweak, ?_⟩
    rcases mem_multiIndicesLe_one_iff.mp hα with rfl | ⟨j, rfl⟩
    · have hcont : Continuous (fun x ↦ |w1pDerivReal Φ σ 0 x i| ^ p) := by
        simp_rw [w1pDerivReal_zero]
        exact ((continuous_apply i).comp hΦ_cd.continuous).abs.rpow_const fun _ ↦
          .inr (by linarith)
      exact hcont.continuousOn.integrableOn_compact (NonemptyInterval.isCompact_boxSet Ω)
    · have hfderiv_cont : Continuous (fderiv ℝ (fun y ↦ Φ.realize σ y i)) :=
        hcd_i.continuous_fderiv one_ne_zero
      have hderiv_cont :
          Continuous (fun x ↦ w1pDerivReal Φ σ (MeasureTheory.unitMultiIndex j) x i) := by
        have heq : (fun x ↦ w1pDerivReal Φ σ (MeasureTheory.unitMultiIndex j) x i) =
            fun x ↦ fderiv ℝ (fun y ↦ Φ.realize σ y i) x (Pi.single j 1) := by
          funext x
          rw [w1pDerivReal_apply, ← coordPartial_eq_multiIndexPartialDeriv, coordPartial_apply]
        rw [heq]
        exact hfderiv_cont.clm_apply continuous_const
      have hpow :
          Continuous (fun x ↦ |w1pDerivReal Φ σ (MeasureTheory.unitMultiIndex j) x i| ^ p) :=
        hderiv_cont.abs.rpow_const fun _ ↦ .inr (by linarith)
      exact hpow.continuousOn.integrableOn_compact (NonemptyInterval.isCompact_boxSet Ω)

/-- **Note 2 (`corr:mainW1p`, `main.tex:1390` vs `1387, 1397`)**: Corollary `corr:mainW1p`
states `1 < p ≤ ∞` while using the `L^p`-integral formula `Q_n^{1/p}` valid only for
`1 ≤ p < ∞`. For the constant `2`-layer network `Φ(x) = 3` (`σ = id`, `σ' = 1`, `L = 1` hidden
layer) on `Ω = [0, 1]`, the genuine `W^{1,∞}` supremum norms via `eLpNorm · ⊤` are finite (`3` for
`Φ` and `0` for `DΦ`), whereas the `L^p` quadrature integral `∫_[0,1] f_{Φ,1,p}(x) dx = 3^p`
diverges to `+∞` as `p → ∞`. -/
theorem w1p_p_infty_counterexample :
    ∃ (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ),
      0 < Φ.outDim ∧
      0 < Φ.hiddenLength ∧
      (∀ t, HasDerivAt id (1 : ℝ) t) ∧
      MeasureTheory.eLpNorm (Φ.realize id) ⊤
        (volume.restrict (NonemptyInterval.boxSet Ω)) = 3 ∧
      (∀ j : Fin Φ.inDim, ∀ i : Fin Φ.outDim,
        MeasureTheory.eLpNorm
          (fun x ↦ w1pDerivReal Φ id (MeasureTheory.unitMultiIndex j) x i) ⊤
          (volume.restrict (NonemptyInterval.boxSet Ω)) = 0) ∧
      Filter.Tendsto
        (fun p : ℝ ↦ ∫ x in NonemptyInterval.boxSet Ω, w1pIntegrand Φ id p x)
        Filter.atTop Filter.atTop := by
  let L₀ : NeuralNetwork.AffineLayer 1 1 := ⟨0, 0⟩
  let L₁ : NeuralNetwork.AffineLayer 1 1 := ⟨0, fun _ ↦ 3⟩
  let Φ : NeuralNetwork.ANN := ⟨1, 1, .cons L₀ (.single L₁)⟩
  let I01 : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
  let Ω : Fin Φ.inDim → NonemptyInterval ℝ := fun _ ↦ I01
  have hvol1 : boxVolume Ω = 1 := by
    rw [boxVolume_def]
    dsimp only [Ω, Φ]
    rw [Fin.prod_univ_one]
    change (1 : ℝ) - 0 = 1
    norm_num
  have hreal_pt : ∀ (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim), Φ.realize id x i = 3 := by
    intro x i
    dsimp only [Φ] at x i
    change (L₁.weight.mulVec (NeuralNetwork.multidimAct id (L₀.eval x))) i + L₁.bias i = 3
    simp [L₁]
  refine ⟨Φ, Ω, Nat.one_pos, Nat.one_pos, fun t ↦ hasDerivAt_id t, ?_, ?_, ?_⟩
  · have hreal : Φ.realize id = fun (_ : Fin Φ.inDim → ℝ) (_ : Fin Φ.outDim) ↦ (3 : ℝ) := by
      funext x i
      exact hreal_pt x i
    have hμ : volume.restrict (NonemptyInterval.boxSet Ω) ≠ 0 := by
      intro h0
      have h1 : (volume.restrict (NonemptyInterval.boxSet Ω)) Set.univ = 0 := by simp [h0]
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_boxSet, hvol1,
        ENNReal.ofReal_one] at h1
      exact one_ne_zero h1
    rw [hreal, MeasureTheory.eLpNorm_exponent_top aestronglyMeasurable_const,
      MeasureTheory.eLpNormEssSup_const _ hμ]
    have hnorm : ‖(fun _ : Fin Φ.outDim ↦ (3 : ℝ))‖ = (3 : ℝ) := by
      rw [Pi.norm_def]
      have hne : (Finset.univ : Finset (Fin Φ.outDim)).Nonempty :=
        ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩
      rw [Finset.sup_const hne]
      simp
    rw [eNorm_eq_nnNorm]
    have hnn : ‖(fun _ : Fin Φ.outDim ↦ (3 : ℝ))‖₊ = (3 : NNReal) := Subtype.ext hnorm
    rw [hnn]
    rfl
  · intro j i
    have hfn : (fun y ↦ Φ.realize id y i) = fun _ ↦ (3 : ℝ) := funext fun y ↦ hreal_pt y i
    have hw : (fun x ↦ w1pDerivReal Φ id (MeasureTheory.unitMultiIndex j) x i) = 0 := by
      funext x
      rw [w1pDerivReal_apply, ← coordPartial_eq_multiIndexPartialDeriv, coordPartial_apply, hfn]
      simp [fderiv_fun_const]
    rw [hw, eLpNorm_zero]
  · have hev : ∀ᶠ p : ℝ in Filter.atTop,
        (∫ x in NonemptyInterval.boxSet Ω, w1pIntegrand Φ id p x) = (3 : ℝ) ^ p := by
      refine Filter.eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩
      have hsub : ∀ x : Fin Φ.inDim → ℝ, w1pIntegrand Φ id p x = (3 : ℝ) ^ p := by
        intro x
        rw [w1pIntegrand_apply, sobolevIntegrand_apply]
        have hmi : MeasureTheory.multiIndicesLe 1 1 =
            {0, MeasureTheory.unitMultiIndex (0 : Fin 1)} := by
          ext α
          rw [mem_multiIndicesLe_one_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨j, rfl⟩)
            · left; rfl
            · right; fin_cases j; rfl
          · rintro (rfl | rfl)
            · left; rfl
            · right; exact ⟨0, rfl⟩
        have hne0 : (0 : MultiIndex 1) ≠ MeasureTheory.unitMultiIndex (0 : Fin 1) := by
          intro heq
          have h0 := congrFun heq 0
          simp [MeasureTheory.unitMultiIndex_self] at h0
        have hfn0 :
            (fun y : Fin 1 → ℝ ↦
              ({ inDim := 1, outDim := 1, chain := .cons L₀ (.single L₁) } :
                NeuralNetwork.ANN).realize id y 0) = fun _ ↦ (3 : ℝ) :=
          funext fun y ↦ hreal_pt y (0 : Fin 1)
        dsimp only [Φ]
        rw [Fin.sum_univ_one, hmi, Finset.sum_pair hne0]
        simp only [w1pDerivReal_apply, ← coordPartial_eq_multiIndexPartialDeriv,
          multiIndexPartialDeriv_zero, coordPartial_apply, hfn0, fderiv_fun_const,
          Pi.zero_apply, zero_apply, abs_zero]
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), Real.zero_rpow (by linarith : p ≠ 0),
          add_zero]
      simp_rw [hsub]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_boxSet_toReal, hvol1, one_mul]
    exact (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).congr'
      (hev.mono fun _ h ↦ h.symm)

/-- **Repaired Corollary `corr:mainW1p`**: for any neural network `Φ` with `0 < Φ.outDim`,
activation `σ` with derivative `σ'` everywhere, Hölder-continuous global interval enclosures `Fσ`
and `Fσ'` of `σ` and `σ'`, `1 ≤ p < ∞`, positive-weight constant-exact quadrature rule `I`, and
parameters `θ, ρ ∈ (0, 1)`, `Φ.realize σ` is `C¹` and belongs to `W^{1,p}(Ω; ℝ^{d_{L+1}})`, the
problem `P_{1,p}` and algorithm `A_{θ,ρ}` form a certifiable and converging pair with geometric
error decay `q = 1 - θ(1 - ρ) ∈ (0, 1)` and certified `W^{1,p}`-norm error bound
`|‖Φ‖_{W^{1,p}(Ω; ℝ^{d_{L+1}})} - Q_n^{1/p}| ≤ η_n^{1/p}` for all `n ∈ ℕ`. -/
theorem w1p_convergence (Φ : NeuralNetwork.ANN) (hout : 0 < Φ.outDim)
    {σ σ' : ℝ → ℝ} (hDeriv : ∀ t, HasDerivAt σ (σ' t) t)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    {C_σ γ_σ : ℝ} (hFσ_hold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    {Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    {C_σ' γ_σ' : ℝ} (hFσ'_hold : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {I : QuadratureRule Φ.inDim Ω} (hI : I.IsPositiveWeightExactConst)
    {θ ρ : ℝ} (hθ : θ ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) :
    let P := w1pProblemInstance Φ hDeriv hFσ_enc hFσ'_enc p hp Ω
    ContDiff ℝ 1 (Φ.realize σ) ∧
      ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) ∧
      IsInSobolev 1 p (NonemptyInterval.boxSet Ω) (Φ.realize σ) (w1pDerivReal Φ σ) ∧
      ∃ C > 0, ∃ γ ∈ Ioc 0 1, NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C γ ∧
        let A := mainAlgorithmInstance Φ.inDim Ω I P.enclosure C γ θ ρ
        let q := 1 - θ * (1 - ρ)
        IsCertifiablePair P A ∧
          IsConvergingPair P A θ ρ ∧
          q ∈ Ioo 0 1 ∧
          (∀ n : ℕ, (adaQuad A P n).2 ≤ q ^ n * (adaQuad A P 0).2) ∧
          Tendsto (fun n : ℕ ↦ (adaQuad A P n).2) atTop (𝓝 0) ∧
          (∀ n : ℕ, 0 ≤ (adaQuad A P n).1) ∧
          (∀ n : ℕ,
            |sobolevNorm 1 p (NonemptyInterval.boxSet Ω) (w1pDerivReal Φ σ) -
                (adaQuad A P n).1 ^ (1 / p)| ≤
              (adaQuad A P n).2 ^ (1 / p)) ∧
          Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / p)) atTop (𝓝 0) := by
  dsimp only
  set P := w1pProblemInstance Φ hDeriv hFσ_enc hFσ'_enc p hp Ω
  have hΦ_cd : ContDiff ℝ 1 (Φ.realize σ) :=
    contDiff_one_realize Φ hDeriv hFσ'_enc hFσ'_hold
  have hf_cont : ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) := by
    rw [w1pProblemInstance_integrand]
    exact continuousOn_w1pIntegrand Φ hΦ_cd hp Ω
  have hSob : IsInSobolev 1 p (NonemptyInterval.boxSet Ω) (Φ.realize σ) (w1pDerivReal Φ σ) :=
    isInSobolev_one_realize Φ hΦ_cd hp Ω
  obtain ⟨C, hCpos, γ, hγ, hhold0⟩ :=
    isBoxHolder₁_w1pEnclosure Φ hout hDeriv hFσ_enc hFσ_hold hFσ'_enc hFσ'_hold hp Ω
  have hhold : NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C γ := by
    rw [w1pProblemInstance_enclosure]
    exact hhold0
  refine ⟨hΦ_cd, hf_cont, hSob, C, hCpos, γ, hγ, hhold, ?_⟩
  set A := mainAlgorithmInstance Φ.inDim Ω I P.enclosure C γ θ ρ
  have hpair := certifiable_and_converging_of_holder hI hf_cont hhold hθ hρ
  obtain ⟨hq, hdecay, hlim⟩ := convergence_bound hpair.2
  have hfst : ∀ K, K ≤ Ω → 0 ≤ (P.enclosure K).fst := fun K _ ↦ by
    rw [w1pProblemInstance_enclosure]
    exact w1pEnclosure_fst_nonneg Φ Fσ Fσ' p (by linarith) K
  have hQ_nn : ∀ n : ℕ, 0 ≤ (adaQuad A P n).1 :=
    adaQuad_fst_nonneg_of_fst_nonneg hI hfst
  have hnorm_eq :
      (∫ x in NonemptyInterval.boxSet Ω, P.integrand x) ^ (1 / p) =
        sobolevNorm 1 p (NonemptyInterval.boxSet Ω) (w1pDerivReal Φ σ) := by
    rw [w1pProblemInstance_integrand, w1pIntegrand_def, integral_sobolevIntegrand_rpow hSob]
  have herr_bd : ∀ n : ℕ,
      |sobolevNorm 1 p (NonemptyInterval.boxSet Ω) (w1pDerivReal Φ σ) -
          (adaQuad A P n).1 ^ (1 / p)| ≤
        (adaQuad A P n).2 ^ (1 / p) := fun n ↦ by
    rw [← hnorm_eq]
    exact adaQuad_rpow_error_bound hpair.1 hp hfst n
  have hlim_rpow : Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / p)) atTop (𝓝 0) := by
    have hq0 : 0 < 1 / p := one_div_pos.mpr (by linarith)
    have hcont0 : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / p) (.inr hq0.le)
    have h0 : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow hq0.ne'
    have hcomp :
        Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / p)) atTop (𝓝 ((0 : ℝ) ^ (1 / p))) :=
      hcont0.tendsto.comp hlim
    rwa [h0] at hcomp
  exact ⟨hpair.1, hpair.2, hq, hdecay, hlim, hQ_nn, herr_bd, hlim_rpow⟩

end Papers.arxiv_2603_06431

end
