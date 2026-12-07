module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifeng Zhang, Ning Kang, Tom Ryder,
   Zhenguo Li, "iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a
   Uniform Coder", arXiv:2111.00965 (v1), https://arxiv.org/abs/2111.00965. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.LinearAlgebra.Matrix.Triangular
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import PaperLib.Analysis.Calculus.InvertibleMap.AffineCoupling
public import PaperLib.Analysis.Calculus.InvertibleMap.NormalizingFlow
public import Papers.arxiv_2111_00965.ModularScaleTransform
public import Papers.arxiv_2111_00965.UniformBaseConversion

/-!
# Numerically Invertible Multi-Layer, Autoregressive, Coupling, and Convolutional Flow Layers

Multi-layer normalizing flow log-densities, discrete and UBCS-coupled autoregressive and coupling
flows, and $1 \times 1$ convolutional flows via $\mathbf{P}\mathbf{L}\mathbf{\Lambda}\mathbf{U}$
from *iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a Uniform Coder*
(`arXiv:2111.00965v1`), formalized under standard Lean axioms.

## Main declarations

* `composeFlowLayers`, `composeInverseFlowLayers`, `flowTrajectory`, `flowLogDensity`,
  `composeFlowDeriv`, `multiLayerFlow_hasFDerivAt_and_logDensity`,
  `map_withDensity_multiLayerFlow_symm`: multi-layer flows, chain rule, and density pushforwards.
* `arFlowForward`, `arFlowInverse`, `arMstLayer`, `arFlowUbcsForward`, `arFlowUbcsInverse`,
  `arFlowUbcsInverse_arFlowUbcsForward`, `arMstUbcsLayer`, `arFlow_toMatrix'_isLowerTriangular`,
  `arFlow_fderiv_logAbsDet`, `couplingMstLayer`: autoregressive/coupling flows and Jacobians.
* `abs_det_pllu`, `conv1x1_logAbsDet_eq`, `hasFDerivAt_conv1x1Continuous`,
  `conv1x1DiscreteForward`, `conv1x1DiscreteInverse`, `conv1x1UbcsForward`, `conv1x1UbcsInverse`,
  `conv1x1UbcsInverse_conv1x1UbcsForward`: continuous, discrete, and UBCS $1 \times 1$ convolutions.

## Source correspondence

* Section 2 intro (Eq. (1)): `composeFlowLayers`, `flowLogDensity`,
  `multiLayerFlow_hasFDerivAt_and_logDensity`, `map_withDensity_multiLayerFlow_symm`.
* Section 2.3.1 (Algorithm 3 `\label{alg:ni_ar}`): `arFlowForward`, `arFlowInverse`,
  `arFlowUbcsForward`, `arFlowUbcsInverse`, `arMstUbcsLayer`, `arFlow_fderiv_logAbsDet`,
  `couplingMstLayer`.
* Section 2.3.2 ($\mathbf{W} = \mathbf{P}\mathbf{L}\mathbf{\Lambda}\mathbf{U}$): `abs_det_pllu`,
  `conv1x1_logAbsDet_eq`, `conv1x1DiscreteForward`, `conv1x1UbcsForward`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2111_00965
open scoped Matrix
open PaperLib

/-! ### 1. Multi-Layer Normalizing Flow Change of Variables and Fréchet Chain Rule -/

/-- Forward composition $f = f_L \circ \dots \circ f_1$ of flow layers applied head-to-tail. -/
def composeFlowLayers {α : Type*} (layers : List (α → α)) (x : α) : α :=
  layers.foldl (fun y f => f y) x
/-- Inverse composition $f^{-1} = f_1^{-1} \circ \dots \circ f_L^{-1}$ applied tail-to-head. -/
def composeInverseFlowLayers {α : Type*} (invLayers : List (α → α)) (z : α) : α :=
  invLayers.foldr (fun fInv y => fInv y) z
/-- Layerwise trajectory $[\mathbf{y}_0, \mathbf{y}_1, \dots, \mathbf{y}_L]$ from $\mathbf{x}$. -/
def flowTrajectory {α : Type*} : List (α → α) → α → List α
  | [], x => [x] | f :: fs, x => x :: flowTrajectory fs (f x)
theorem composeFlowLayers_def {α : Type*} (ls : List (α → α)) (x : α) :
    composeFlowLayers ls x = ls.foldl (fun y f => f y) x := by rfl
theorem composeInverseFlowLayers_def {α : Type*} (ls : List (α → α)) (z : α) :
    composeInverseFlowLayers ls z = ls.foldr (fun fInv y => fInv y) z := by rfl
@[simp, grind =] theorem composeFlowLayers_nil {α : Type*} (x : α) :
    composeFlowLayers ([] : List (α → α)) x = x := by rfl
@[simp, grind =] theorem composeFlowLayers_cons {α : Type*} (f : α → α) (fs : List (α → α))
    (x : α) : composeFlowLayers (f :: fs) x = composeFlowLayers fs (f x) := by rfl
@[simp, grind =] theorem composeFlowLayers_append {α : Type*} (fs gs : List (α → α)) (x : α) :
    composeFlowLayers (fs ++ gs) x = composeFlowLayers gs (composeFlowLayers fs x) := by
  simp only [composeFlowLayers_def, List.foldl_append]
@[simp, grind =] theorem composeInverseFlowLayers_nil {α : Type*} (z : α) :
    composeInverseFlowLayers ([] : List (α → α)) z = z := by rfl
@[simp, grind =] theorem composeInverseFlowLayers_cons {α : Type*} (f : α → α) (gs : List (α → α))
    (z : α) : composeInverseFlowLayers (f :: gs) z = f (composeInverseFlowLayers gs z) := by rfl
@[simp, grind =] theorem flowTrajectory_nil {α : Type*} (x : α) :
    flowTrajectory ([] : List (α → α)) x = [x] := by rfl
@[simp, grind =] theorem flowTrajectory_cons {α : Type*} (f : α → α) (fs : List (α → α)) (x : α) :
    flowTrajectory (f :: fs) x = x :: flowTrajectory fs (f x) := by rfl
@[simp, grind =] theorem flowTrajectory_length {α : Type*} (ls : List (α → α)) (x : α) :
    (flowTrajectory ls x).length = ls.length + 1 := by
  induction ls generalizing x <;> simp [flowTrajectory, *]
/-- `composeFlowLayers` on equivalences coincides with `Analysis.composeEquivList`. -/
theorem composeFlowLayers_map_equiv {α : Type*} (es : List (α ≃ α)) (x : α) :
    composeFlowLayers (es.map Equiv.toFun) x = Analysis.composeEquivList es x := by
  induction es generalizing x with
  | nil => simp [Analysis.composeEquivList_nil]
  | cons _ _ ih => simp [Analysis.composeEquivList_cons, ← ih]
private theorem composeFlowLayers_ofFn_homeomorph {L d : ℕ}
    (ls : Fin L → ((Fin d → ℝ) ≃ₜ (Fin d → ℝ))) (x : Fin d → ℝ) :
    composeFlowLayers (List.ofFn fun l => (ls l).toFun) x =
      Analysis.composeHomeomorphList (List.ofFn ls) x := by
  induction L generalizing x with
  | zero => simp [Analysis.composeHomeomorphList_nil]
  | succ _ ih => simp [List.ofFn_succ, Analysis.composeHomeomorphList_cons, ← ih]
/-- Layerwise left-inverses compose to a left-inverse of `composeFlowLayers`. -/
theorem composeInverseFlowLayers_composeFlowLayers {α : Type*} {layers invLayers : List (α → α)}
    (hInv : List.Forall₂ (fun f fInv => ∀ y, fInv (f y) = y) layers invLayers) (x : α) :
    composeInverseFlowLayers invLayers (composeFlowLayers layers x) = x := by
  induction hInv generalizing x with
  | nil => rfl
  | @cons f _ _ _ hfg _ ih => rw [composeFlowLayers_cons, composeInverseFlowLayers_cons, ih, hfg]
/-- Base-2 log-density $\log_2 p_Z(\mathbf{z}) + \sum_{l=1}^L \log_2 |\det J_{f_l}|$. -/
noncomputable def flowLogDensity (pZ : ℝ) (ls : List ℝ) : ℝ := Real.logb 2 pZ + ls.sum
theorem flowLogDensity_def (pZ : ℝ) (ls : List ℝ) :
    flowLogDensity pZ ls = Real.logb 2 pZ + ls.sum := by rfl
@[simp, grind =] theorem flowLogDensity_nil (pZ : ℝ) :
    flowLogDensity pZ [] = Real.logb 2 pZ := by simp [flowLogDensity_def]
/-- Chain-rule additivity of `flowLogDensity` under concatenation of flow layer blocks. -/
theorem flowLogDensity_append (pZ : ℝ) (l1 l2 : List ℝ) :
    flowLogDensity pZ (l1 ++ l2) = flowLogDensity pZ l1 + l2.sum := by
  rw [flowLogDensity_def, flowLogDensity_def, List.sum_append, add_assoc]
private theorem logb_two_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ j ∈ S, f j ≠ 0) :
    Real.logb 2 (∏ j ∈ S, f j) = ∑ j ∈ S, Real.logb 2 (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hT : ∀ j ∈ T, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Real.logb_mul (hf a (Finset.mem_insert_self a T)) (Finset.prod_ne_zero_iff.mpr hT), ih hT]
private theorem logb_two_list_prod_abs : ∀ {ds : List ℝ}, (∀ d ∈ ds, d ≠ 0) →
    Real.logb 2 (ds.map abs).prod = (ds.map (fun d => Real.logb 2 |d|)).sum
  | [], _ => by simp
  | d :: ds, hne => by
    have hds : ∀ x ∈ ds, x ≠ 0 := fun x hx => hne x (List.mem_cons_of_mem d hx)
    have hp : 0 < (ds.map abs).prod := List.prod_pos fun x hx => by
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact abs_pos.mpr (hds y hy)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]; rw [Real.logb_mul
      (abs_ne_zero.mpr (hne d List.mem_cons_self)) (ne_of_gt hp), logb_two_list_prod_abs hds]
/-- Multi-layer log-density identity for a list of non-zero layer Jacobian determinants. -/
theorem flowLogDensity_eq_logb_prod {pZ : ℝ} (hpZ : 0 < pZ) (jacDets : List ℝ)
    (hDets : ∀ d ∈ jacDets, d ≠ 0) : Real.logb 2 (pZ * (jacDets.map abs).prod) =
      flowLogDensity pZ (jacDets.map (fun d => Real.logb 2 |d|)) := by
  have hp : 0 < (jacDets.map abs).prod := List.prod_pos fun x hx => by
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact abs_pos.mpr (hDets y hy)
  rw [flowLogDensity_def, Real.logb_mul (ne_of_gt hpZ) (ne_of_gt hp), logb_two_list_prod_abs hDets]
/-- Matrix-Jacobian form of the multi-layer normalizing flow log-density identity. -/
theorem flowLogDensity_matrix_jacobian {L d : ℕ} {pZ : ℝ} (hpZ : 0 < pZ)
    (J : Fin L → Matrix (Fin d) (Fin d) ℝ) (hJ : ∀ l : Fin L, (J l).det ≠ 0) :
    Real.logb 2 (pZ * ∏ l : Fin L, |(J l).det|) =
      Real.logb 2 pZ + ∑ l : Fin L, Real.logb 2 |(J l).det| := by
  have hne : ∀ l : Fin L, |(J l).det| ≠ 0 := fun l => abs_ne_zero.mpr (hJ l)
  rw [Real.logb_mul (ne_of_gt hpZ) (Finset.prod_ne_zero_iff.mpr fun l _ => hne l),
    logb_two_prod Finset.univ (fun l => |(J l).det|) (fun l _ => hne l)]
/-- Composite Fréchet derivative $Df_L(\mathbf{y}_{L-1}) \circ \dots \circ Df_1(\mathbf{y}_0)$. -/
def composeFlowDeriv {L d : ℕ} :
    (Fin L → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
  match L with
  | 0 => fun _ => ContinuousLinearMap.id ℝ (Fin d → ℝ)
  | _ + 1 => fun f' => (composeFlowDeriv (fun l => f' l.succ)).comp (f' 0)
@[simp, grind =] theorem composeFlowDeriv_zero {d : ℕ}
    (f' : Fin 0 → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    composeFlowDeriv f' = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by rfl
@[simp, grind =] theorem composeFlowDeriv_succ {L d : ℕ}
    (f' : Fin (L + 1) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    composeFlowDeriv f' = (composeFlowDeriv (fun l => f' l.succ)).comp (f' 0) := by rfl
/-- Multiplicative absolute-determinant identity $|\det(Df)| = \prod_{l=1}^L |\det(Df_l)|$. -/
theorem abs_det_composeFlowDeriv {L d : ℕ} (f' : Fin L → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    |(composeFlowDeriv f').det| = ∏ l : Fin L, |(f' l).det| := by
  induction L with
  | zero => change |LinearMap.det (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] _)| = _; simp
  | succ _ ih => rw [composeFlowDeriv_succ, Analysis.abs_det_comp, ih, Fin.prod_univ_succ, mul_comm]
private theorem composeFlowLayers_ofFn_eq_last {L : ℕ} {α : Type*} (f : Fin L → α → α)
    (y : Fin (L + 1) → α) (x : α) (hy0 : y 0 = x)
    (hysucc : ∀ l : Fin L, y l.succ = f l (y l.castSucc)) :
    composeFlowLayers (List.ofFn f) x = y (Fin.last L) := by
  induction L generalizing x with
  | zero => simpa [List.ofFn_zero] using hy0.symm
  | succ _ ih => rw [List.ofFn_succ, composeFlowLayers_cons, ih (fun l => f l.succ)
      (fun i => y i.succ) (f 0 x) (by rw [hysucc 0, Fin.castSucc_zero, hy0])
      (fun l => hysucc l.succ), Fin.succ_last]
/-- Multi-layer Fréchet chain rule for `composeFlowLayers (List.ofFn f)`. -/
theorem hasFDerivAt_composeFlowLayers_ofFn {L d : ℕ} (f : Fin L → (Fin d → ℝ) → (Fin d → ℝ))
    (f' : Fin L → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) (y : Fin (L + 1) → (Fin d → ℝ))
    (x : Fin d → ℝ) (hy0 : y 0 = x) (hysucc : ∀ l : Fin L, y l.succ = f l (y l.castSucc))
    (hf' : ∀ l : Fin L, HasFDerivAt (f l) (f' l) (y l.castSucc)) :
    HasFDerivAt (composeFlowLayers (List.ofFn f)) (composeFlowDeriv f') x := by
  induction L generalizing x with
  | zero => simpa [List.ofFn_zero, composeFlowDeriv_zero] using hasFDerivAt_id (𝕜 := ℝ) x
  | succ _ ih =>
    have hf0 : HasFDerivAt (f 0) (f' 0) x := by simpa [Fin.castSucc_zero, hy0] using hf' 0
    simpa [List.ofFn_succ, composeFlowDeriv_succ] using (ih (fun l => f l.succ)
      (fun l => f' l.succ) (fun i => y i.succ) (f 0 x) (by rw [hysucc 0, Fin.castSucc_zero, hy0])
      (fun l => hysucc l.succ) (fun l => hf' l.succ)).comp x hf0
/-- Multi-layer normalizing flow Fréchet chain-rule and base-2 log-density theorem. -/
theorem multiLayerFlow_hasFDerivAt_and_logDensity {L d : ℕ} (f : Fin L → (Fin d → ℝ) → (Fin d → ℝ))
    (f' : Fin L → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) (y : Fin (L + 1) → (Fin d → ℝ))
    (pZ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (hy0 : y 0 = x)
    (hysucc : ∀ l : Fin L, y l.succ = f l (y l.castSucc))
    (hf' : ∀ l : Fin L, HasFDerivAt (f l) (f' l) (y l.castSucc))
    (hdet : ∀ l : Fin L, (f' l).det ≠ 0) (hpZ : 0 < pZ (y (Fin.last L))) :
    let F := composeFlowLayers (List.ofFn f)
    F x = y (Fin.last L) ∧ HasFDerivAt F (composeFlowDeriv f') x ∧
      |(composeFlowDeriv f').det| = ∏ l : Fin L, |(f' l).det| ∧
      Real.logb 2 (pZ (F x) * |(composeFlowDeriv f').det|) = Real.logb 2 (pZ (F x)) +
        ∑ l : Fin L, Real.logb 2 |(LinearMap.toMatrix' (f' l).toLinearMap).det| := by
  intro F; have hFx := composeFlowLayers_ofFn_eq_last f y x hy0 hysucc
  have habs := abs_det_composeFlowDeriv f'
  have hmat (l : Fin L) : (f' l).det = (LinearMap.toMatrix' (f' l).toLinearMap).det :=
    (LinearMap.det_toMatrix' (f' l).toLinearMap).symm
  refine ⟨hFx, hasFDerivAt_composeFlowLayers_ofFn f f' y x hy0 hysucc hf', habs, ?_⟩
  rw [habs, Finset.prod_congr rfl fun l _ => by rw [hmat l]]
  exact flowLogDensity_matrix_jacobian (by change 0 < pZ (composeFlowLayers _ x); rwa [hFx])
    (fun l => LinearMap.toMatrix' (f' l).toLinearMap) (fun l => hmat l ▸ hdet l)
/-- Measure-theoretic normalizing flow corollary via `pushforwardDensity` and `withDensity`. -/
theorem map_withDensity_multiLayerFlow_symm {L d : ℕ}
    (layers : Fin L → ((Fin d → ℝ) ≃ₜ (Fin d → ℝ))) (y : (Fin d → ℝ) → Fin (L + 1) → (Fin d → ℝ))
    (f' : (Fin d → ℝ) → Fin L → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) (pZ : (Fin d → ℝ) → ℝ)
    (hy0 : ∀ x, y x 0 = x) (hysucc : ∀ x (l : Fin L), y x l.succ = layers l (y x l.castSucc))
    (hf' : ∀ x (l : Fin L), HasFDerivAt (layers l) (f' x l) (y x l.castSucc))
    (hpZ_nonneg : ∀ z, 0 ≤ pZ z) :
    let F := Analysis.composeHomeomorphList (List.ofFn layers)
    let DF := fun x => composeFlowDeriv (f' x)
    (MeasureTheory.volume.withDensity (fun z => ENNReal.ofReal (pZ z))).map F.symm =
        MeasureTheory.volume.withDensity
          (fun x => ENNReal.ofReal (Analysis.pushforwardDensity pZ F DF x)) ∧
      ∀ x, 0 < pZ (F x) → (∀ l : Fin L, (f' x l).det ≠ 0) →
        Real.logb 2 (Analysis.pushforwardDensity pZ F DF x) = Real.logb 2 (pZ (F x)) +
          ∑ l : Fin L, Real.logb 2 |(LinearMap.toMatrix' (f' x l).toLinearMap).det| := by
  intro F DF
  have hF : (F : (Fin d → ℝ) → (Fin d → ℝ)) = composeFlowLayers (List.ofFn fun l => (layers l).1) :=
    funext fun x => (composeFlowLayers_ofFn_homeomorph layers x).symm
  have hd : ∀ x, HasFDerivAt F.symm.symm (DF x) x := fun x => by
    change HasFDerivAt (F : (Fin d → ℝ) → (Fin d → ℝ)) (DF x) x; rw [hF]
    exact hasFDerivAt_composeFlowLayers_ofFn _ (f' x) (y x) x (hy0 x) (hysucc x) (hf' x)
  refine ⟨Analysis.map_withDensity_eq_withDensity_pushforwardDensity F.symm DF hd pZ hpZ_nonneg,
    fun x hpZx hdet => ?_⟩
  have hl : F x = y x (Fin.last L) := hF ▸ composeFlowLayers_ofFn_eq_last _ _ x (hy0 x) (hysucc x)
  rw [Analysis.pushforwardDensity_def]; simpa only [DF, composeFlowLayers_ofFn_homeomorph layers x]
    using (multiLayerFlow_hasFDerivAt_and_logDensity (fun l => (layers l).toFun) (f' x) (y x) pZ x
      (hy0 x) (hysucc x) (hf' x) hdet (hl ▸ hpZx)).2.2.2

/-! ### 2. Explicit-Remainder Autoregressive Flows -/

/-- Forward pass of an explicit-remainder autoregressive flow layer. -/
def arFlowForward {m : ℕ} (layer : AutoregressiveFlowLayer m) (xBar : Fin m → ℝ) (rd : Fin m → ℤ) :
    (Fin m → ℝ) × (Fin m → ℤ) :=
  (fun i => (layer.forwardCoord i xBar (xBar i) (rd i)).1,
   fun i => (layer.forwardCoord i xBar (xBar i) (rd i)).2)
theorem arFlowForward_def {m : ℕ} (layer : AutoregressiveFlowLayer m) (xBar : Fin m → ℝ)
    (rd : Fin m → ℤ) : arFlowForward layer xBar rd =
      (fun i => (layer.forwardCoord i xBar (xBar i) (rd i)).1,
       fun i => (layer.forwardCoord i xBar (xBar i) (rd i)).2) := by rfl
/-- Sequential prefix reconstruction of the inverse autoregressive flow after $t$ steps. -/
def arFlowInversePrefix {m : ℕ} (layer : AutoregressiveFlowLayer m) (zBar : Fin m → ℝ)
    (re : Fin m → ℤ) : ℕ → (Fin m → ℝ) × (Fin m → ℤ)
  | 0 => (fun _ => 0, fun _ => 0)
  | t + 1 => let prev := arFlowInversePrefix layer zBar re t
    if h : t < m then let xr := layer.inverseCoord ⟨t, h⟩ prev.1 (zBar ⟨t, h⟩) (re ⟨t, h⟩)
      (Function.update prev.1 ⟨t, h⟩ xr.1, Function.update prev.2 ⟨t, h⟩ xr.2) else prev
/-- Sequential ascending-index inverse pass of an explicit-remainder autoregressive flow layer. -/
def arFlowInverse {m : ℕ} (layer : AutoregressiveFlowLayer m) (zBar : Fin m → ℝ)
    (re : Fin m → ℤ) : (Fin m → ℝ) × (Fin m → ℤ) := arFlowInversePrefix layer zBar re m
theorem arFlowInverse_def {m : ℕ} (layer : AutoregressiveFlowLayer m) (zBar : Fin m → ℝ)
    (re : Fin m → ℤ) : arFlowInverse layer zBar re = arFlowInversePrefix layer zBar re m := by rfl
private theorem arFlowInversePrefix_eq_of_lt {m : ℕ} (l : AutoregressiveFlowLayer m)
    (x : Fin m → ℝ) (r : Fin m → ℤ) (hInv : ∀ i : Fin m, l.inverseCoord i x
      (l.forwardCoord i x (x i) (r i)).1 (l.forwardCoord i x (x i) (r i)).2 = (x i, r i)) :
    ∀ t ≤ m, ∀ j : Fin m, j.1 < t →
      (arFlowInversePrefix l (arFlowForward l x r).1 (arFlowForward l x r).2 t).1 j = x j ∧
      (arFlowInversePrefix l (arFlowForward l x r).1 (arFlowForward l x r).2 t).2 j = r j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j.1)
  | t + 1, ht, j, hj => by
    have htm : t < m := Nat.lt_of_succ_le ht
    have ih := arFlowInversePrefix_eq_of_lt l x r hInv t (Nat.le_of_lt htm)
    simp only [arFlowInversePrefix, htm, ↓reduceDIte]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · have hne : j ≠ ⟨t, htm⟩ := fun h => ne_of_lt hlt (congrArg Fin.val h)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact ih j hlt
    · obtain rfl : j = ⟨t, htm⟩ := Fin.ext heq; rw [Function.update_self, Function.update_self,
        l.inverse_masked ⟨t, htm⟩ _ x _ _ fun k hk => (ih k hk).1, arFlowForward_def, hInv ⟨t, htm⟩]
      exact ⟨rfl, rfl⟩
/-- Exact round-trip theorem: `arFlowInverse` left-inverts `arFlowForward`. -/
@[simp, grind =] theorem arFlowInverse_arFlowForward {m : ℕ} (layer : AutoregressiveFlowLayer m)
    (xBar : Fin m → ℝ) (rd : Fin m → ℤ) (hInv : ∀ i : Fin m, layer.inverseCoord i xBar
      (layer.forwardCoord i xBar (xBar i) (rd i)).1
      (layer.forwardCoord i xBar (xBar i) (rd i)).2 = (xBar i, rd i)) :
    arFlowInverse layer (arFlowForward layer xBar rd).1 (arFlowForward layer xBar rd).2 =
      (xBar, rd) := by
  have h := arFlowInversePrefix_eq_of_lt layer xBar rd hInv m le_rfl
  rw [arFlowInverse_def]; ext i : 2 <;> [exact (h i i.2).1; exact (h i i.2).2]
private theorem arFlowInversePrefix_preserve_lt {m : ℕ} (l : AutoregressiveFlowLayer m)
    (z : Fin m → ℝ) (r : Fin m → ℤ) {t1 : ℕ} : ∀ {t2 : ℕ}, t1 ≤ t2 → t2 ≤ m → ∀ j : Fin m,
      j.1 < t1 → (arFlowInversePrefix l z r t2).1 j = (arFlowInversePrefix l z r t1).1 j ∧
        (arFlowInversePrefix l z r t2).2 j = (arFlowInversePrefix l z r t1).2 j
  | 0, h12, _, _, _ => by obtain rfl := Nat.eq_zero_of_le_zero h12; exact ⟨rfl, rfl⟩
  | t2 + 1, h12, h2m, j, hj => by
    rcases Nat.of_le_succ h12 with hle | rfl
    · have htm : t2 < m := Nat.lt_of_succ_le h2m
      have hne : j ≠ ⟨t2, htm⟩ := fun h => ne_of_lt (lt_of_lt_of_le hj hle) (congrArg Fin.val h)
      simp only [arFlowInversePrefix, htm, ↓reduceDIte, Function.update_of_ne hne]
      exact arFlowInversePrefix_preserve_lt l z r hle (Nat.le_of_lt htm) j hj
    · exact ⟨rfl, rfl⟩
/-- Dual round-trip theorem: `arFlowForward` right-inverts `arFlowInverse`. -/
@[simp, grind =] theorem arFlowForward_arFlowInverse {m : ℕ} (layer : AutoregressiveFlowLayer m)
    (zBar : Fin m → ℝ) (re : Fin m → ℤ) (hFwd : ∀ (i : Fin m) (x : Fin m → ℝ),
      layer.forwardCoord i x (layer.inverseCoord i x (zBar i) (re i)).1
        (layer.inverseCoord i x (zBar i) (re i)).2 = (zBar i, re i)) :
    arFlowForward layer (arFlowInverse layer zBar re).1 (arFlowInverse layer zBar re).2 =
      (zBar, re) := by
  rw [arFlowForward_def, arFlowInverse_def]
  have hcoord (i : Fin m) : layer.forwardCoord i (arFlowInversePrefix layer zBar re m).1
      ((arFlowInversePrefix layer zBar re m).1 i) ((arFlowInversePrefix layer zBar re m).2 i) =
      (zBar i, re i) := by
    have hpres := arFlowInversePrefix_preserve_lt layer zBar re (Nat.succ_le_of_lt i.2) le_rfl i
      (Nat.lt_succ_self i.1)
    rw [layer.forward_masked i _ _ _ _ fun j hj =>
      (arFlowInversePrefix_preserve_lt layer zBar re (Nat.le_of_lt i.2) le_rfl j hj).1,
      hpres.1, hpres.2]; simp only [arFlowInversePrefix, i.2, ↓reduceDIte, Function.update_self]
    exact hFwd i _
  ext i : 2 <;> simp [hcoord i]
/-- Concrete explicit-remainder autoregressive MST layer under `Analysis.DependsOnlyOnPrefix`. -/
noncomputable def arMstLayer {m : ℕ} (k : ℕ) (R S : Fin m → (Fin m → ℝ) → ℕ)
    (hR : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix i.1 (R i))
    (hS : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix i.1 (S i)) : AutoregressiveFlowLayer m where
  forwardCoord i x u rd := mstForward k (R i x) (S i x) u rd
  inverseCoord i x v re := mstInverse k (R i x) (S i x) v re
  forward_masked i x x' u rd h := by rw [(Analysis.dependsOnlyOnPrefix_iff _ _).mp (hR i) x x' h,
    (Analysis.dependsOnlyOnPrefix_iff _ _).mp (hS i) x x' h]
  inverse_masked i x x' v re h := by rw [(Analysis.dependsOnlyOnPrefix_iff _ _).mp (hR i) x x' h,
    (Analysis.dependsOnlyOnPrefix_iff _ _).mp (hS i) x x' h]
/-- Exact round-trip invertibility of `arMstLayer`. -/
theorem arFlowInverse_arFlowForward_arMstLayer {m : ℕ} (k : ℕ) (R S : Fin m → (Fin m → ℝ) → ℕ)
    (hR : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix i.1 (R i))
    (hS : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix i.1 (S i)) (xBar : Fin m → ℝ) (rd : Fin m → ℤ)
    (hx : ∀ i : Fin m, IsQuantized k (xBar i)) (hR_pos : ∀ i : Fin m, 0 < R i xBar)
    (hrd0 : ∀ i : Fin m, 0 ≤ rd i) (hrdR : ∀ i : Fin m, rd i < (R i xBar : ℤ)) :
    let layer := arMstLayer k R S hR hS
    arFlowInverse layer (arFlowForward layer xBar rd).1 (arFlowForward layer xBar rd).2 =
      (xBar, rd) := arFlowInverse_arFlowForward _ xBar rd
  (fun i => mstInverse_mstForward (hR_pos i) (S i xBar) (hx i) (hrd0 i) (hrdR i))
/-- Every coordinate output by `arFlowForward (arMstLayer ...)` is $k$-quantized. -/
theorem isQuantized_arMstLayer_forward {m : ℕ} (k : ℕ) (R S : Fin m → (Fin m → ℝ) → ℕ)
    (hR : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix i.1 (R i))
    (hS : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix i.1 (S i)) (xBar : Fin m → ℝ)
    (rd : Fin m → ℤ) (i : Fin m) :
    IsQuantized k ((arFlowForward (arMstLayer k R S hR hS) xBar rd).1 i) :=
  isQuantized_mstForward_fst k (R i xBar) (S i xBar) (xBar i) (rd i)

/-! ### 3. UBCS-Coupled Autoregressive Flow (Descending Forward / Ascending Inverse) -/

private def arFlowUbcsForwardLoop {m : ℕ} (l : AutoregressiveUbcsFlowLayer m) (x : Fin m → ℝ) :
    ℕ → UBCSState → (Fin m → ℝ) × UBCSState
  | 0, st => (fun _ => 0, st)
  | t + 1, st => if h : t < m then let (zi, st1) := l.forwardCoord ⟨t, h⟩ x (x ⟨t, h⟩) st
      let (zR, st2) := arFlowUbcsForwardLoop l x t st1; (Function.update zR ⟨t, h⟩ zi, st2)
    else arFlowUbcsForwardLoop l x t st
/-- Descending-index (`m - 1` down to `0`) forward pass of a UBCS-coupled autoregressive flow. -/
def arFlowUbcsForward {m : ℕ} (layer : AutoregressiveUbcsFlowLayer m) (xBar : Fin m → ℝ)
    (st0 : UBCSState) : (Fin m → ℝ) × UBCSState := arFlowUbcsForwardLoop layer xBar m st0
private def arFlowUbcsInverseLoop {m : ℕ} (l : AutoregressiveUbcsFlowLayer m) (z : Fin m → ℝ)
    (stF : UBCSState) : ℕ → (Fin m → ℝ) × UBCSState
  | 0 => (fun _ => 0, stF)
  | t + 1 => let p := arFlowUbcsInverseLoop l z stF t
    if h : t < m then let (xi, st') := l.inverseCoord ⟨t, h⟩ p.1 (z ⟨t, h⟩) p.2
      (Function.update p.1 ⟨t, h⟩ xi, st') else p
private theorem arFlowUbcsInverseLoop_succ_of_lt {m : ℕ} (l : AutoregressiveUbcsFlowLayer m)
    (z : Fin m → ℝ) (st : UBCSState) {t : ℕ} (htm : t < m) : arFlowUbcsInverseLoop l z st (t + 1) =
      let p := arFlowUbcsInverseLoop l z st t
      let xr := l.inverseCoord ⟨t, htm⟩ p.1 (z ⟨t, htm⟩) p.2
      (Function.update p.1 ⟨t, htm⟩ xr.1, xr.2) := by
  simp only [arFlowUbcsInverseLoop, htm, ↓reduceDIte]
/-- Ascending-index (`0` up to `m - 1`) inverse pass of a UBCS-coupled autoregressive flow. -/
def arFlowUbcsInverse {m : ℕ} (layer : AutoregressiveUbcsFlowLayer m) (zBar : Fin m → ℝ)
    (stFinal : UBCSState) : (Fin m → ℝ) × UBCSState := arFlowUbcsInverseLoop layer zBar stFinal m
/-- Intermediate `UBCSState` after processing descending coordinates `m - 1` down to `t`. -/
def arFlowUbcsInterState {m : ℕ} (l : AutoregressiveUbcsFlowLayer m) (x : Fin m → ℝ)
    (st0 : UBCSState) (t : ℕ) : UBCSState :=
  if h : t < m then (l.forwardCoord ⟨t, h⟩ x (x ⟨t, h⟩) (arFlowUbcsInterState l x st0 (t + 1))).2
  else st0
termination_by m - t
@[simp] theorem arFlowUbcsInterState_self {m : ℕ} (layer : AutoregressiveUbcsFlowLayer m)
    (xBar : Fin m → ℝ) (st0 : UBCSState) : arFlowUbcsInterState layer xBar st0 m = st0 := by
  rw [arFlowUbcsInterState.eq_1]; simp
theorem arFlowUbcsInterState_of_lt {m : ℕ} (layer : AutoregressiveUbcsFlowLayer m)
    (xBar : Fin m → ℝ) (st0 : UBCSState) {t : ℕ} (ht : t < m) :
    arFlowUbcsInterState layer xBar st0 t = (layer.forwardCoord ⟨t, ht⟩ xBar (xBar ⟨t, ht⟩)
      (arFlowUbcsInterState layer xBar st0 (t + 1))).2 := by
  rw [arFlowUbcsInterState.eq_1]; simp only [ht, ↓reduceDIte]
private theorem arFlowUbcsForwardLoop_interState {m : ℕ} (l : AutoregressiveUbcsFlowLayer m)
    (x : Fin m → ℝ) (st0 : UBCSState) : ∀ t ≤ m,
      let res := arFlowUbcsForwardLoop l x t (arFlowUbcsInterState l x st0 t)
      (∀ j : Fin m, j.1 < t → res.1 j =
        (l.forwardCoord j x (x j) (arFlowUbcsInterState l x st0 (j.1 + 1))).1) ∧
      res.2 = arFlowUbcsInterState l x st0 0
  | 0, _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero j.1), rfl⟩
  | t + 1, ht => by
    have htm : t < m := Nat.lt_of_succ_le ht
    obtain ⟨ih1, ih2⟩ := arFlowUbcsForwardLoop_interState l x st0 t (Nat.le_of_lt htm)
    simp only [arFlowUbcsForwardLoop, htm, ↓reduceDIte,
      (arFlowUbcsInterState_of_lt l x st0 htm).symm]
    refine ⟨fun j hj => ?_, ih2⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · rw [Function.update_of_ne (fun h => ne_of_lt hlt (congrArg Fin.val h))]; exact ih1 j hlt
    · obtain rfl : j = ⟨t, htm⟩ := Fin.ext heq; exact Function.update_self (⟨t, htm⟩ : Fin m) _ _
/-- Coordinate evaluation formula for `arFlowUbcsForward` via `arFlowUbcsInterState`. -/
theorem arFlowUbcsForward_fst_apply {m : ℕ} (layer : AutoregressiveUbcsFlowLayer m)
    (xBar : Fin m → ℝ) (st0 : UBCSState) (i : Fin m) : (arFlowUbcsForward layer xBar st0).1 i =
      (layer.forwardCoord i xBar (xBar i) (arFlowUbcsInterState layer xBar st0 (i.1 + 1))).1 := by
  unfold arFlowUbcsForward; simpa [arFlowUbcsInterState_self] using
    (arFlowUbcsForwardLoop_interState layer xBar st0 m le_rfl).1 i i.2
/-- Final `UBCSState` formula for `arFlowUbcsForward` via `arFlowUbcsInterState`. -/
theorem arFlowUbcsForward_snd_eq {m : ℕ} (l : AutoregressiveUbcsFlowLayer m) (x : Fin m → ℝ)
    (st0 : UBCSState) : (arFlowUbcsForward l x st0).2 = arFlowUbcsInterState l x st0 0 := by
  unfold arFlowUbcsForward
  simpa [arFlowUbcsInterState_self] using (arFlowUbcsForwardLoop_interState l x st0 m le_rfl).2
/-- Exact round-trip: ascending `arFlowUbcsInverse` recovers `(xBar, st0)` from descending pass. -/
@[simp, grind =] theorem arFlowUbcsInverse_arFlowUbcsForward {m : ℕ}
    (layer : AutoregressiveUbcsFlowLayer m) (xBar : Fin m → ℝ) (st0 : UBCSState)
    (hInv : ∀ i : Fin m, let stIn := arFlowUbcsInterState layer xBar st0 (i.1 + 1)
      let out := layer.forwardCoord i xBar (xBar i) stIn
      layer.inverseCoord i xBar out.1 out.2 = (xBar i, stIn)) :
    arFlowUbcsInverse layer (arFlowUbcsForward layer xBar st0).1
      (arFlowUbcsForward layer xBar st0).2 = (xBar, st0) := by
  rw [arFlowUbcsForward_snd_eq]; unfold arFlowUbcsInverse
  let z := (arFlowUbcsForward layer xBar st0).1; let stF := arFlowUbcsInterState layer xBar st0 0
  have hpref : ∀ t ≤ m, (∀ j : Fin m, j.1 < t → (arFlowUbcsInverseLoop layer z stF t).1 j = xBar j)
      ∧ (arFlowUbcsInverseLoop layer z stF t).2 = arFlowUbcsInterState layer xBar st0 t := by
    intro t ht; induction t with
    | zero => exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j.1), rfl⟩
    | succ t ih =>
      have htm : t < m := Nat.lt_of_succ_le ht; obtain ⟨ih_v, ih_s⟩ := ih (Nat.le_of_lt htm)
      rw [arFlowUbcsInverseLoop_succ_of_lt layer z stF htm]; dsimp only
      have hstep : layer.inverseCoord ⟨t, htm⟩ (arFlowUbcsInverseLoop layer z stF t).1 (z ⟨t, htm⟩)
          (arFlowUbcsInverseLoop layer z stF t).2 =
          (xBar ⟨t, htm⟩, arFlowUbcsInterState layer xBar st0 (t + 1)) := by
        rw [ih_s, layer.inverse_masked ⟨t, htm⟩ _ xBar _ _ (fun k hk => ih_v k hk)]
        change layer.inverseCoord ⟨t, htm⟩ xBar ((arFlowUbcsForward layer xBar st0).1 ⟨t, htm⟩)
          (arFlowUbcsInterState layer xBar st0 t) = _
        rw [arFlowUbcsForward_fst_apply layer xBar st0 ⟨t, htm⟩,
          arFlowUbcsInterState_of_lt layer xBar st0 htm]; exact hInv ⟨t, htm⟩
      rw [hstep]; refine ⟨fun j hj => ?_, rfl⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [Function.update_of_ne (fun h => ne_of_lt hlt (congrArg Fin.val h))]; exact ih_v j hlt
      · obtain rfl : j = ⟨t, htm⟩ := Fin.ext heq; exact Function.update_self (⟨t, htm⟩ : Fin m) _ _
  obtain ⟨hvec, hst⟩ := hpref m le_rfl
  exact Prod.ext (funext fun i => hvec i i.2) (by rw [hst, arFlowUbcsInterState_self])
private theorem ubcsEncodeStep_bs_words {M K R s : ℕ} {st : UBCSState}
    (hw : ∀ w ∈ st.bs, w < 2 ^ K) : ∀ w ∈ (ubcsEncodeStep M K R s st).bs, w < 2 ^ K := by
  rw [ubcsEncodeStep_def]; dsimp only; split_ifs
  · intro w h; rw [bsPushBack_def] at h
    exact (List.mem_cons.mp h).elim (fun e => e ▸ Nat.mod_lt _ (Nat.two_pow_pos K)) (hw w)
  · exact hw
private theorem ubcsEncodeStep_bs_length_ge {M K R s : ℕ} (st : UBCSState) :
    st.bs.length ≤ (ubcsEncodeStep M K R s st).bs.length := by
  rw [ubcsEncodeStep_def]; dsimp only; split_ifs <;> [(rw [length_bsPushBack]; omega); exact le_rfl]
private theorem ubcsEncodeStep_ubcsDecodeStep {M K R : ℕ} {st : UBCSState}
    (hc_lo : 2 ^ M ≤ st.c) (hc_hi : st.c < 2 ^ (M + K)) (hR_lo : 1 ≤ R) (hR_hi : R < 2 ^ K)
    (hbs_words : ∀ w ∈ st.bs, w < 2 ^ K) (hbs_ne : st.c < 2 ^ M * R → st.bs ≠ []) :
    let (rd, st1) := ubcsDecodeStep M K R st
    rd < R ∧ 2 ^ M ≤ st1.c ∧ st1.c < 2 ^ (M + K) ∧ (∀ w ∈ st1.bs, w < 2 ^ K) ∧
      st.bs.length ≤ st1.bs.length + 1 ∧ ubcsEncodeStep M K R rd st1 = st := by
  have hR_pos : 0 < R := lt_of_lt_of_le Nat.zero_lt_one hR_lo
  rw [ubcsDecodeStep_def]; by_cases hlt : st.c < 2 ^ M * R
  · cases hbs : st.bs with
    | nil => exact absurd hbs (hbs_ne hlt)
    | cons w bs' =>
      have hw : w < 2 ^ K := hbs_words w (hbs ▸ List.mem_cons_self)
      have hw_r : ∀ u ∈ bs', u < 2 ^ K := fun u hu => hbs_words u (hbs ▸ List.mem_cons_of_mem _ hu)
      have hpow : 2 ^ (M + K) = 2 ^ K * 2 ^ M := by rw [Nat.pow_add, Nat.mul_comm]
      have h2K_pos : 0 < 2 ^ K := Nat.two_pow_pos K
      simp only [hlt, ↓reduceIte, bsPopBack_def, List.headD_cons, List.tail_cons]
      refine ⟨Nat.mod_lt _ hR_pos, (Nat.le_div_iff_mul_le hR_pos).mpr
        (by nlinarith [Nat.two_pow_pos M]), (Nat.div_lt_iff_lt_mul hR_pos).mpr (by nlinarith), hw_r,
        by simp, ?_⟩
      rw [ubcsEncodeStep_def]; dsimp only; rw [Nat.div_add_mod' (2 ^ K * st.c + w) R]
      simp only [(by nlinarith : 2 ^ (M + K) ≤ 2 ^ K * st.c + w), ↓reduceIte, bsPushBack_def]
      ext <;> simp [Nat.mul_add_div h2K_pos, Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw, hbs]
  · simp only [hlt, ↓reduceIte]
    refine ⟨Nat.mod_lt st.c hR_pos, (Nat.le_div_iff_mul_le hR_pos).mpr (Nat.le_of_not_lt hlt),
      lt_of_le_of_lt (Nat.div_le_self st.c R) hc_hi, hbs_words, by omega, ?_⟩
    rw [ubcsEncodeStep_def]; dsimp only
    rw [Nat.div_add_mod' st.c R]; simp only [Nat.not_le_of_gt hc_hi, ↓reduceIte]
private theorem mstUbcsCoord_step {M K k R S : ℕ} {u : ℝ} {st : UBCSState}
    (hR_lo : 1 ≤ R) (hR_hi : R < 2 ^ K) (hS_lo : 1 ≤ S) (hS_hi : S < 2 ^ K)
    (hc_lo : 2 ^ M ≤ st.c) (hc_hi : st.c < 2 ^ (M + K))
    (hbs_w : ∀ w ∈ st.bs, w < 2 ^ K) (hne : st.bs ≠ []) :
    let dec := ubcsDecodeStep M K R st; let zr := mstForward k R S u (dec.1 : ℤ)
    let st2 := ubcsEncodeStep M K S zr.2.toNat dec.2
    (2 ^ M ≤ st2.c ∧ st2.c < 2 ^ (M + K) ∧ (∀ w ∈ st2.bs, w < 2 ^ K) ∧
      st.bs.length ≤ st2.bs.length + 1) ∧
      (IsQuantized k u → let dec' := ubcsDecodeStep M K S st2
        let xr := mstInverse k R S zr.1 (dec'.1 : ℤ)
        (xr.1, ubcsEncodeStep M K R xr.2.toNat dec'.2) = (u, st)) := by
  have hdec := ubcsEncodeStep_ubcsDecodeStep hc_lo hc_hi hR_lo hR_hi hbs_w (fun _ => hne)
  set dec := ubcsDecodeStep M K R st; set zr := mstForward k R S u (dec.1 : ℤ)
  have hR_pos : 0 < R := lt_of_lt_of_le Nat.zero_lt_one hR_lo
  have hS_pos : 0 < S := lt_of_lt_of_le Nat.zero_lt_one hS_lo
  have hre0 := mstForward_snd_nonneg k R hS_pos u (dec.1 : ℤ)
  have hre_lt : zr.2.toNat < S := (Int.toNat_lt hre0).mpr (mstForward_snd_lt k R hS_pos u _)
  have henc := ubcsEncodeStep_state_mem_Ico hdec.2.1 hdec.2.2.1 hS_lo hS_hi hre_lt
  refine ⟨⟨henc.1, henc.2, ubcsEncodeStep_bs_words hdec.2.2.2.1, Nat.le_trans hdec.2.2.2.2.1
    (Nat.add_le_add_right (ubcsEncodeStep_bs_length_ge dec.2) 1)⟩, fun hu => ?_⟩
  have hre_c : (zr.2.toNat : ℤ) = zr.2 := Int.toNat_of_nonneg hre0
  dsimp only; rw [ubcsDecodeStep_ubcsEncodeStep hdec.2.1 hdec.2.2.1 hre_lt, hre_c,
    mstInverse_mstForward hR_pos S hu (Nat.cast_nonneg dec.1) (by exact_mod_cast hdec.1),
    Int.toNat_natCast, hdec.2.2.2.2.2]
/-- Concrete UBCS-coupled autoregressive MST layer under `Analysis.DependsOnlyOnPrefix`. -/
noncomputable def arMstUbcsLayer {m : ℕ} (M K k : ℕ) (R S : Fin m → (Fin m → ℝ) → ℕ)
    (hR : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix i.1 (R i))
    (hS : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix i.1 (S i)) :
    AutoregressiveUbcsFlowLayer m where
  forwardCoord i x u st := let (rd, st1) := ubcsDecodeStep M K (R i x) st
    let (zi, re) := mstForward k (R i x) (S i x) u (rd : ℤ)
    (zi, ubcsEncodeStep M K (S i x) re.toNat st1)
  inverseCoord i x v st := let (re, st1) := ubcsDecodeStep M K (S i x) st
    let (xi, rd) := mstInverse k (R i x) (S i x) v (re : ℤ)
    (xi, ubcsEncodeStep M K (R i x) rd.toNat st1)
  forward_masked i x x' u st h := by rw [(Analysis.dependsOnlyOnPrefix_iff _ _).mp (hR i) x x' h,
    (Analysis.dependsOnlyOnPrefix_iff _ _).mp (hS i) x x' h]
  inverse_masked i x x' v st h := by rw [(Analysis.dependsOnlyOnPrefix_iff _ _).mp (hR i) x x' h,
    (Analysis.dependsOnlyOnPrefix_iff _ _).mp (hS i) x x' h]
section
variable {m : ℕ} (M K k : ℕ) (R S : Fin m → (Fin m → ℝ) → ℕ)
  (hR : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix i.1 (R i))
  (hS : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix i.1 (S i))
include hR hS in
/-- Every coordinate output by `arFlowUbcsForward (arMstUbcsLayer ...)` is $k$-quantized. -/
theorem isQuantized_arMstUbcsLayer_forward (xBar : Fin m → ℝ) (st0 : UBCSState) (i : Fin m) :
    IsQuantized k ((arFlowUbcsForward (arMstUbcsLayer M K k R S hR hS) xBar st0).1 i) := by
  rw [arFlowUbcsForward_fst_apply]; exact isQuantized_mstForward_fst k (R i xBar) (S i xBar) _ _
include hR hS in
private theorem arMstUbcsLayer_interState_inv (xBar : Fin m → ℝ) (st0 : UBCSState)
    (hR_lo : ∀ i, 1 ≤ R i xBar) (hR_hi : ∀ i, R i xBar < 2 ^ K) (hS_lo : ∀ i, 1 ≤ S i xBar)
    (hS_hi : ∀ i, S i xBar < 2 ^ K) (hc_lo : 2 ^ M ≤ st0.c) (hc_hi : st0.c < 2 ^ (M + K))
    (hbs_w : ∀ w ∈ st0.bs, w < 2 ^ K) (hbs_len : m ≤ st0.bs.length) :
    ∀ d ≤ m, let st := arFlowUbcsInterState (arMstUbcsLayer M K k R S hR hS) xBar st0 (m - d)
      2 ^ M ≤ st.c ∧ st.c < 2 ^ (M + K) ∧ (∀ w ∈ st.bs, w < 2 ^ K) ∧
        st0.bs.length ≤ st.bs.length + d := by
  intro d hd; induction d with
  | zero => simp only [Nat.sub_zero, arFlowUbcsInterState_self, Nat.add_zero]
            exact ⟨hc_lo, hc_hi, hbs_w, le_rfl⟩
  | succ d ih =>
    have hlt : m - (d + 1) < m := by omega
    obtain ⟨ih_lo, ih_hi, ih_w, ih_len⟩ := ih (by omega); let i : Fin m := ⟨m - (d + 1), hlt⟩
    have hne : (arFlowUbcsInterState (arMstUbcsLayer M K k R S hR hS) xBar st0 (m - d)).bs ≠ [] :=
      fun hnil => by rw [hnil, List.length_nil, Nat.zero_add] at ih_len; omega
    have hstep := (mstUbcsCoord_step (k := k) (u := xBar i) (hR_lo i) (hR_hi i) (hS_lo i)
      (hS_hi i) ih_lo ih_hi ih_w hne).1
    dsimp only at hstep ⊢; rw [arFlowUbcsInterState_of_lt _ xBar st0 hlt,
      show m - (d + 1) + 1 = m - d by omega]
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.1,
      Nat.add_right_comm _ 1 d ▸ le_trans ih_len (Nat.add_le_add_right hstep.2.2.2 d)⟩
include hR hS in
/-- Output `UBCSState` invariant for `arFlowUbcsForward (arMstUbcsLayer ...)`. -/
theorem arMstUbcsLayer_forward_state_inv (xBar : Fin m → ℝ) (st0 : UBCSState)
    (hR_lo : ∀ i, 1 ≤ R i xBar) (hR_hi : ∀ i, R i xBar < 2 ^ K) (hS_lo : ∀ i, 1 ≤ S i xBar)
    (hS_hi : ∀ i, S i xBar < 2 ^ K) (hc_lo : 2 ^ M ≤ st0.c) (hc_hi : st0.c < 2 ^ (M + K))
    (hbs_w : ∀ w ∈ st0.bs, w < 2 ^ K) (hbs_len : m ≤ st0.bs.length) :
    let st1 := (arFlowUbcsForward (arMstUbcsLayer M K k R S hR hS) xBar st0).2
    2 ^ M ≤ st1.c ∧ st1.c < 2 ^ (M + K) ∧ (∀ w ∈ st1.bs, w < 2 ^ K) ∧
      st0.bs.length ≤ st1.bs.length + m := by
  rw [arFlowUbcsForward_snd_eq]; simpa using arMstUbcsLayer_interState_inv M K k R S hR hS xBar st0
    hR_lo hR_hi hS_lo hS_hi hc_lo hc_hi hbs_w hbs_len m le_rfl
include hR hS in
/-- Exact end-to-end round-trip invertibility of `arMstUbcsLayer`. -/
theorem arFlowUbcsInverse_arFlowUbcsForward_arMstUbcsLayer (xBar : Fin m → ℝ) (st0 : UBCSState)
    (hx : ∀ i : Fin m, IsQuantized k (xBar i)) (hR_lo : ∀ i : Fin m, 1 ≤ R i xBar)
    (hR_hi : ∀ i : Fin m, R i xBar < 2 ^ K) (hS_lo : ∀ i : Fin m, 1 ≤ S i xBar)
    (hS_hi : ∀ i : Fin m, S i xBar < 2 ^ K) (hc_lo : 2 ^ M ≤ st0.c) (hc_hi : st0.c < 2 ^ (M + K))
    (hbs_words : ∀ w ∈ st0.bs, w < 2 ^ K) (hbs_len : m ≤ st0.bs.length) :
    let layer := arMstUbcsLayer M K k R S hR hS
    arFlowUbcsInverse layer (arFlowUbcsForward layer xBar st0).1
      (arFlowUbcsForward layer xBar st0).2 = (xBar, st0) := by
  intro layer; apply arFlowUbcsInverse_arFlowUbcsForward layer xBar st0; intro i
  have hi_inv := arMstUbcsLayer_interState_inv M K k R S hR hS xBar st0
    hR_lo hR_hi hS_lo hS_hi hc_lo hc_hi hbs_words hbs_len (m - (i.1 + 1)) (Nat.sub_le _ _)
  rw [show m - (m - (i.1 + 1)) = i.1 + 1 by have := i.2; omega] at hi_inv
  have hne : (arFlowUbcsInterState layer xBar st0 (i.1 + 1)).bs ≠ [] := fun hnil => by
    have hlen := hi_inv.2.2.2; rw [hnil, List.length_nil, Nat.zero_add] at hlen; have := i.2; omega
  exact (mstUbcsCoord_step (hR_lo i) (hR_hi i) (hS_lo i) (hS_hi i)
    hi_inv.1 hi_inv.2.1 hi_inv.2.2.1 hne).2 (hx i)
end

/-! ### 4. Fréchet Lower-Triangular Jacobian of Autoregressive Flows and Coupling Flows -/

/-- If $f : \mathbb{R}^m \to \mathbb{R}^m$ satisfies `Analysis.DependsOnlyOnPrefix (i.1 + 1)`
coordinatewise and `HasFDerivAt f f' x`, then its Jacobian matrix is lower-triangular. -/
theorem arFlow_toMatrix'_isLowerTriangular {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {f' : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {x : Fin m → ℝ}
    (hMask : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix (i.1 + 1) (fun y => f y i))
    (hf' : HasFDerivAt f f' x) : (LinearMap.toMatrix' f'.toLinearMap).IsLowerTriangular := by
  intro i j hij; rw [LinearMap.toMatrix'_apply]
  exact Analysis.fderiv_dependsOnlyOnPrefix_single_eq_zero (hMask i)
    ((hasFDerivAt_pi'.mp hf') i) (Nat.succ_le_of_lt hij)
/-- Log-determinant decomposition for lower-triangular Jacobian matrices with non-zero diagonal. -/
theorem arFlow_logAbsDet_jacobian {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ)
    (hLow : J.IsLowerTriangular) (hDiag : ∀ i : Fin m, J i i ≠ 0) :
    Real.logb 2 |J.det| = ∑ i : Fin m, Real.logb 2 |J i i| := by
  rw [Matrix.det_of_isLowerTriangular J hLow, Finset.abs_prod]
  exact logb_two_prod Finset.univ (fun i => |J i i|) (fun i _ => abs_ne_zero.mpr (hDiag i))
/-- Fréchet-derivative log-Jacobian theorem for causally masked autoregressive flows. -/
theorem arFlow_fderiv_logAbsDet {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {f' : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {x : Fin m → ℝ}
    (hMask : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix (i.1 + 1) (fun y => f y i))
    (hf' : HasFDerivAt f f' x) (hDiag : ∀ i : Fin m, LinearMap.toMatrix' f'.toLinearMap i i ≠ 0) :
    Real.logb 2 |f'.det| = ∑ i : Fin m, Real.logb 2 |LinearMap.toMatrix' f'.toLinearMap i i| := by
  have h : (LinearMap.toMatrix' f'.toLinearMap).det = f'.det := LinearMap.det_toMatrix' _; rw [← h]
  exact arFlow_logAbsDet_jacobian _ (arFlow_toMatrix'_isLowerTriangular hMask hf') hDiag
/-- Autoregressive codelength approximation bound relative to $-\log_2 |\det f'|$. -/
theorem arFlow_codelength_approx_logAbsDet {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {f' : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {xBar : Fin m → ℝ}
    (hMask : ∀ i : Fin m, Analysis.DependsOnlyOnPrefix (i.1 + 1) (fun y => f y i))
    (hf' : HasFDerivAt f f' xBar)
    (hDiag : ∀ i : Fin m, LinearMap.toMatrix' f'.toLinearMap i i ≠ 0) (L ε : Fin m → ℝ)
    (hAprx : ∀ i : Fin m, |L i - (-Real.logb 2 |LinearMap.toMatrix' f'.toLinearMap i i|)| ≤ ε i) :
    |(∑ i : Fin m, L i) - (-Real.logb 2 |f'.det|)| ≤ ∑ i : Fin m, ε i := by
  rw [arFlow_fderiv_logAbsDet hMask hf' hDiag, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => hAprx i)
/-- Explicit-remainder 2-coordinate coupling flow specialized from `AutoregressiveFlowLayer 2`. -/
noncomputable def couplingMstLayer (k : ℕ) (R2 S2 : ℝ → ℕ) : AutoregressiveFlowLayer 2 where
  forwardCoord i x u rd := if i = 0 then (u, rd) else mstForward k (R2 (x 0)) (S2 (x 0)) u rd
  inverseCoord i x v re := if i = 0 then (v, re) else mstInverse k (R2 (x 0)) (S2 (x 0)) v re
  forward_masked i x x' u rd h := by
    split_ifs with hi <;> [rfl; rw [h 0 (by fin_cases i <;> [exact absurd rfl hi; decide])]]
  inverse_masked i x x' v re h := by
    split_ifs with hi <;> [rfl; rw [h 0 (by fin_cases i <;> [exact absurd rfl hi; decide])]]
/-- Explicit 2-coordinate forward coupling flow. -/
noncomputable def couplingMstForward (k : ℕ) (R2 S2 : ℝ → ℕ) (x1 x2 : ℝ) (rd : ℤ) : (ℝ × ℝ) × ℤ :=
  let zr := mstForward k (R2 x1) (S2 x1) x2 rd; ((x1, zr.1), zr.2)
/-- Explicit 2-coordinate inverse coupling flow. -/
noncomputable def couplingMstInverse (k : ℕ) (R2 S2 : ℝ → ℕ) (z1 z2 : ℝ) (re : ℤ) : (ℝ × ℝ) × ℤ :=
  let xr := mstInverse k (R2 z1) (S2 z1) z2 re; ((z1, xr.1), xr.2)
/-- Exact round-trip invertibility of `couplingMstForward` and `couplingMstInverse`. -/
@[simp, grind =] theorem couplingMstInverse_couplingMstForward {k : ℕ} (R2 S2 : ℝ → ℕ)
    {x1 x2 : ℝ} (hx2 : IsQuantized k x2) (hR2 : 0 < R2 x1)
    {rd : ℤ} (hrd0 : 0 ≤ rd) (hrdR : rd < (R2 x1 : ℤ)) :
    couplingMstInverse k R2 S2 (couplingMstForward k R2 S2 x1 x2 rd).1.1
      (couplingMstForward k R2 S2 x1 x2 rd).1.2 (couplingMstForward k R2 S2 x1 x2 rd).2 =
      ((x1, x2), rd) := by
  unfold couplingMstForward couplingMstInverse; rw [mstInverse_mstForward hR2 (S2 x1) hx2 hrd0 hrdR]
/-! ### 5. $1 \times 1$ Convolutional Flow via $\mathbf{P}\mathbf{L}\mathbf{\Lambda}\mathbf{U}$ -/
private theorem abs_det_permMatrix_real {c : ℕ} (σ : Equiv.Perm (Fin c)) :
    |(σ.permMatrix ℝ).det| = 1 := by
  rw [Matrix.det_permutation]; rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
private theorem permMatrix_inv_mulVec {c : ℕ} (σ : Equiv.Perm (Fin c)) (v : Fin c → ℝ) :
    σ⁻¹.permMatrix ℝ *ᵥ (σ.permMatrix ℝ *ᵥ v) = v := by ext i; simp [Matrix.permMatrix_mulVec]
/-- Exact determinant identity $|\det(\mathbf{P}_\sigma \mathbf{L} \mathbf{\Lambda} \mathbf{U})| =
|\det \mathbf{\Lambda}| = \prod_{i=1}^c |\lambda_i|$ on canonical upstream matrix carriers. -/
theorem abs_det_pllu {c : ℕ} (σ : Equiv.Perm (Fin c)) {L U : Matrix (Fin c) (Fin c) ℝ}
    (lam : Fin c → ℝ) (hL : L.IsUnitLowerTriangular) (hU : U.IsUpperUnitriangular) :
    |(σ.permMatrix ℝ * L * Matrix.diagonal lam * U).det| = |(Matrix.diagonal lam).det| ∧
      |(Matrix.diagonal lam).det| = ∏ i : Fin c, |lam i| := by
  refine ⟨?_, by rw [Matrix.det_diagonal, Finset.abs_prod]⟩
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_of_isUnitLowerTriangular hL,
    hU.det_eq_one, mul_one, mul_one, abs_mul, abs_det_permMatrix_real, one_mul]
/-- Log-determinant identity for $\mathbf{W} = \mathbf{P}\mathbf{L}\mathbf{\Lambda}\mathbf{U}$. -/
theorem conv1x1_logAbsDet_eq {c : ℕ} (σ : Equiv.Perm (Fin c)) {L U : Matrix (Fin c) (Fin c) ℝ}
    {lam : Fin c → ℝ} (hL : L.IsUnitLowerTriangular) (hU : U.IsUpperUnitriangular)
    (hlam : ∀ i : Fin c, lam i ≠ 0) :
    (-∑ i : Fin c, Real.logb 2 |lam i|) = -Real.logb 2 |(Matrix.diagonal lam).det| ∧
      -Real.logb 2 |(Matrix.diagonal lam).det| =
        -Real.logb 2 |(σ.permMatrix ℝ * L * Matrix.diagonal lam * U).det| := by
  obtain ⟨h1, h2⟩ := abs_det_pllu σ lam hL hU; refine ⟨?_, by rw [h1]⟩
  rw [h2, logb_two_prod Finset.univ (fun i => |lam i|) (fun i _ => abs_ne_zero.mpr (hlam i))]
/-- Continuous linear map $\mathbf{x} \mapsto \mathbf{W} \mathbf{x}$ on $\mathbb{R}^c$. -/
noncomputable def conv1x1ContinuousCLM {c : ℕ} (W : Matrix (Fin c) (Fin c) ℝ) :
    (Fin c → ℝ) →L[ℝ] (Fin c → ℝ) := (Matrix.toLin' W).toContinuousLinearMap
@[simp, grind =] theorem conv1x1ContinuousCLM_apply {c : ℕ} (W : Matrix (Fin c) (Fin c) ℝ)
    (x : Fin c → ℝ) : conv1x1ContinuousCLM W x = W *ᵥ x := Matrix.toLin'_apply W x
/-- Linear map $\mathbf{x} \mapsto \mathbf{W} \mathbf{x}$ has `HasFDerivAt` with matrix `W`. -/
theorem hasFDerivAt_conv1x1Continuous {c : ℕ} (W : Matrix (Fin c) (Fin c) ℝ) (x : Fin c → ℝ) :
    HasFDerivAt (fun y : Fin c → ℝ => W *ᵥ y) (conv1x1ContinuousCLM W) x ∧
      LinearMap.toMatrix' (conv1x1ContinuousCLM W).toLinearMap = W ∧
      |(conv1x1ContinuousCLM W).det| = |W.det| := by
  have hfun : (fun y : Fin c → ℝ => W *ᵥ y) = conv1x1ContinuousCLM W :=
    funext fun y => (conv1x1ContinuousCLM_apply W y).symm
  have hlin : (conv1x1ContinuousCLM W).toLinearMap = Matrix.toLin' W := rfl
  refine ⟨hfun ▸ (conv1x1ContinuousCLM W).hasFDerivAt, by rw [hlin, LinearMap.toMatrix'_toLin'], ?_⟩
  change |LinearMap.det (conv1x1ContinuousCLM W).toLinearMap| = _; rw [hlin, LinearMap.det_toLin']
section
variable {c : ℕ} (k : ℕ) (L U : Matrix (Fin c) (Fin c) ℝ)
/-- Discrete unit lower-triangular shear layer (`AutoregressiveFlowLayer c` with 0 aux bits). -/
noncomputable def unitLowerShearLayer : AutoregressiveFlowLayer c where
  forwardCoord i x u rd := (u + quantize k (∑ j ∈ Finset.univ.filter (· < i), L i j * x j), rd)
  inverseCoord i x v re := (v - quantize k (∑ j ∈ Finset.univ.filter (· < i), L i j * x j), re)
  forward_masked i x x' u rd h := by
    rw [Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_filter.mp hj).2]]
  inverse_masked i x x' v re h := by
    rw [Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_filter.mp hj).2]]
/-- Forward discrete unit lower-triangular shear $\bar{\mathbf{L}}(\bar{\mathbf{x}})$. -/
noncomputable def unitLowerShearForward (x : Fin c → ℝ) : Fin c → ℝ :=
  (arFlowForward (unitLowerShearLayer k L) x (fun _ => 0)).1
/-- Inverse discrete unit lower-triangular shear $\bar{\mathbf{L}}^{-1}(\bar{\mathbf{y}})$. -/
noncomputable def unitLowerShearInverse (y : Fin c → ℝ) : Fin c → ℝ :=
  (arFlowInverse (unitLowerShearLayer k L) y (fun _ => 0)).1
/-- Exact round-trip invertibility: `unitLowerShearInverse` left-inverts `unitLowerShearForward`. -/
@[simp, grind =] theorem unitLowerShearInverse_unitLowerShearForward (x : Fin c → ℝ) :
    unitLowerShearInverse k L (unitLowerShearForward k L x) = x := congrArg Prod.fst <| by
  simpa [arFlowForward] using arFlowInverse_arFlowForward (unitLowerShearLayer k L) x (fun _ => 0)
    (fun _ => by unfold unitLowerShearLayer; dsimp; ext <;> [ring; rfl])
/-- Forward discrete unit upper-triangular shear $\bar{\mathbf{U}}(\bar{\mathbf{x}})$. -/
noncomputable def unitUpperShearForward (x : Fin c → ℝ) : Fin c → ℝ := fun i =>
  unitLowerShearForward k (U.submatrix Fin.revPerm Fin.revPerm) (fun j => x (Fin.revPerm j))
    (Fin.revPerm i)
/-- Inverse discrete unit upper-triangular shear $\bar{\mathbf{U}}^{-1}(\bar{\mathbf{y}})$. -/
noncomputable def unitUpperShearInverse (y : Fin c → ℝ) : Fin c → ℝ := fun i =>
  unitLowerShearInverse k (U.submatrix Fin.revPerm Fin.revPerm) (fun j => y (Fin.revPerm j))
    (Fin.revPerm i)
/-- Exact round-trip invertibility: `unitUpperShearInverse` left-inverts `unitUpperShearForward`. -/
@[simp, grind =] theorem unitUpperShearInverse_unitUpperShearForward (x : Fin c → ℝ) :
    unitUpperShearInverse k U (unitUpperShearForward k U x) = x := by
  unfold unitUpperShearInverse unitUpperShearForward; ext i; simp
/-- Every coordinate of `unitLowerShearForward` is $k$-quantized when the input is $k$-quantized. -/
theorem isQuantized_unitLowerShearForward {x : Fin c → ℝ} (hx : ∀ i, IsQuantized k (x i))
    (i : Fin c) : IsQuantized k (unitLowerShearForward k L x i) :=
  isQuantized_add (hx i) (isQuantized_quantize k _)
/-- Every coordinate of `unitUpperShearForward` is $k$-quantized when the input is $k$-quantized. -/
theorem isQuantized_unitUpperShearForward {x : Fin c → ℝ} (hx : ∀ i, IsQuantized k (x i))
    (i : Fin c) : IsQuantized k (unitUpperShearForward k U x i) := isQuantized_unitLowerShearForward
  k (U.submatrix Fin.revPerm Fin.revPerm) (fun j => hx (Fin.revPerm j)) (Fin.revPerm i)
end
section
variable {c : ℕ} (M K k : ℕ) (σ : Equiv.Perm (Fin c)) (L U : Matrix (Fin c) (Fin c) ℝ)
  (R S : Fin c → ℕ)
/-- Forward discrete $1 \times 1$ convolutional flow layer on $\mathbb{R}^c$. -/
noncomputable def conv1x1DiscreteForward (x : Fin c → ℝ) (rd : Fin c → ℤ) :
    (Fin c → ℝ) × (Fin c → ℤ) := let y1 := unitUpperShearForward k U x
  (σ.permMatrix ℝ *ᵥ
     unitLowerShearForward k L (fun i => (mstForward k (R i) (S i) (y1 i) (rd i)).1),
   fun i => (mstForward k (R i) (S i) (y1 i) (rd i)).2)
/-- Inverse discrete $1 \times 1$ convolutional flow layer on $\mathbb{R}^c$. -/
noncomputable def conv1x1DiscreteInverse (z : Fin c → ℝ) (re : Fin c → ℤ) :
    (Fin c → ℝ) × (Fin c → ℤ) := let y2 := unitLowerShearInverse k L (σ⁻¹.permMatrix ℝ *ᵥ z)
  (unitUpperShearInverse k U (fun i => (mstInverse k (R i) (S i) (y2 i) (re i)).1),
   fun i => (mstInverse k (R i) (S i) (y2 i) (re i)).2)
/-- Every coordinate output by `conv1x1DiscreteForward` is $k$-quantized. -/
theorem isQuantized_conv1x1DiscreteForward (x : Fin c → ℝ) (rd : Fin c → ℤ) (i : Fin c) :
    IsQuantized k ((conv1x1DiscreteForward k σ L U R S x rd).1 i) := by
  unfold conv1x1DiscreteForward; dsimp only; rw [Matrix.permMatrix_mulVec]
  exact isQuantized_unitLowerShearForward k L
    (fun j => isQuantized_mstForward_fst k (R j) (S j) (unitUpperShearForward k U x j) (rd j)) (σ i)
/-- Exact discrete round-trip invertibility of the $1 \times 1$ convolutional flow layer. -/
@[simp, grind =] theorem conv1x1DiscreteInverse_conv1x1DiscreteForward {x : Fin c → ℝ}
    (hx : ∀ i, IsQuantized k (x i)) (hR : ∀ i, 0 < R i) {rd : Fin c → ℤ}
    (hrd0 : ∀ i, 0 ≤ rd i) (hrdR : ∀ i, rd i < (R i : ℤ)) :
    conv1x1DiscreteInverse k σ L U R S (conv1x1DiscreteForward k σ L U R S x rd).1
      (conv1x1DiscreteForward k σ L U R S x rd).2 = (x, rd) := by
  unfold conv1x1DiscreteForward conv1x1DiscreteInverse; dsimp only
  rw [permMatrix_inv_mulVec, unitLowerShearInverse_unitLowerShearForward]
  have hmst (i : Fin c) := mstInverse_mstForward (hR i) (S i)
    (isQuantized_unitUpperShearForward k U hx i) (hrd0 i) (hrdR i)
  simp only [hmst]; exact Prod.ext (unitUpperShearInverse_unitUpperShearForward k U x) rfl
/-- Codelength approximation for the discrete $1 \times 1$ convolutional flow layer. -/
theorem conv1x1DiscreteCodelength_approx {lam : Fin c → ℝ} (hL : L.IsUnitLowerTriangular)
    (hU : U.IsUpperUnitriangular) (hlam : ∀ i, lam i ≠ 0) (ε : Fin c → ℝ)
    (hApprox : ∀ i, |mstCodelength (R i) (S i) - (-Real.logb 2 |lam i|)| ≤ ε i) :
    |(∑ i : Fin c, mstCodelength (R i) (S i)) -
        (-Real.logb 2 |(σ.permMatrix ℝ * L * Matrix.diagonal lam * U).det|)| ≤ ∑ i, ε i := by
  obtain ⟨h1, h2⟩ := conv1x1_logAbsDet_eq σ hL hU hlam
  rw [← h2, ← h1, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => hApprox i)
private noncomputable def conv1x1DiagUbcsLayer : AutoregressiveUbcsFlowLayer c :=
  arMstUbcsLayer M K k (fun i _ => R i) (fun i _ => S i)
    (fun i => Analysis.dependsOnlyOnPrefix_const i.1 (R i))
    (fun i => Analysis.dependsOnlyOnPrefix_const i.1 (S i))
/-- Forward UBCS-coupled $1 \times 1$ convolutional flow layer threading `UBCSState`. -/
noncomputable def conv1x1UbcsForward (x : Fin c → ℝ) (st0 : UBCSState) : (Fin c → ℝ) × UBCSState :=
  let (y2, st1) := arFlowUbcsForward (conv1x1DiagUbcsLayer M K k R S)
    (unitUpperShearForward k U x) st0
  (σ.permMatrix ℝ *ᵥ unitLowerShearForward k L y2, st1)
/-- Inverse UBCS-coupled $1 \times 1$ convolutional flow layer threading `UBCSState`. -/
noncomputable def conv1x1UbcsInverse (z : Fin c → ℝ) (stF : UBCSState) : (Fin c → ℝ) × UBCSState :=
  let (y1, st0) := arFlowUbcsInverse (conv1x1DiagUbcsLayer M K k R S)
    (unitLowerShearInverse k L (σ⁻¹.permMatrix ℝ *ᵥ z)) stF
  (unitUpperShearInverse k U y1, st0)
/-- Every coordinate output by `conv1x1UbcsForward` is $k$-quantized. -/
theorem isQuantized_conv1x1UbcsForward (x : Fin c → ℝ) (st0 : UBCSState) (i : Fin c) :
    IsQuantized k ((conv1x1UbcsForward M K k σ L U R S x st0).1 i) := by
  unfold conv1x1UbcsForward conv1x1DiagUbcsLayer; dsimp only; rw [Matrix.permMatrix_mulVec]
  exact isQuantized_unitLowerShearForward k L
    (isQuantized_arMstUbcsLayer_forward M K k _ _ _ _ (unitUpperShearForward k U x) st0) (σ i)
/-- Exact UBCS-coupled round-trip theorem for the $1 \times 1$ convolutional flow layer. -/
theorem conv1x1UbcsInverse_conv1x1UbcsForward (x : Fin c → ℝ) (st0 : UBCSState)
    (hx : ∀ i, IsQuantized k (x i)) (hR_lo : ∀ i, 1 ≤ R i) (hR_hi : ∀ i, R i < 2 ^ K)
    (hS_lo : ∀ i, 1 ≤ S i) (hS_hi : ∀ i, S i < 2 ^ K) (hc_lo : 2 ^ M ≤ st0.c)
    (hc_hi : st0.c < 2 ^ (M + K)) (hbs_w : ∀ w ∈ st0.bs, w < 2 ^ K) (hbs_len : c ≤ st0.bs.length) :
    conv1x1UbcsInverse M K k σ L U R S (conv1x1UbcsForward M K k σ L U R S x st0).1
      (conv1x1UbcsForward M K k σ L U R S x st0).2 = (x, st0) := by
  unfold conv1x1UbcsForward conv1x1UbcsInverse conv1x1DiagUbcsLayer; dsimp only
  rw [permMatrix_inv_mulVec, unitLowerShearInverse_unitLowerShearForward,
    arFlowUbcsInverse_arFlowUbcsForward_arMstUbcsLayer M K k _ _ _ _ (unitUpperShearForward k U x)
      st0 (isQuantized_unitUpperShearForward k U hx) hR_lo hR_hi hS_lo hS_hi hc_lo hc_hi hbs_w
      hbs_len, unitUpperShearInverse_unitUpperShearForward]
end

end Papers.arxiv_2111_00965
