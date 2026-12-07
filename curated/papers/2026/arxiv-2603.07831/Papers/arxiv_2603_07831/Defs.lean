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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Assumptions for Modified ELDA and U-LDA (`arXiv:2603.07831v1`)

Core definitions, variational models, Huber-type smoothing, Clarke stationarity, and standing
assumptions from Sections 2 and 3 of Yunmei Chen, Chi Ding, and Xiaojing Ye,
*Transferable Optimization Network for Cross-Domain Image Reconstruction* (`arXiv:2603.07831v1`).

## Main declarations

* **Variational and bi-level models**: `dataFidelity`, `groupL21Norm`, `lowerObj`,
  `bilevelUpperLoss`, `IsBilevelStep1Feasible`, `IsBilevelStep1Optimal`,
  `IsBilevelStep2Feasible`, `IsBilevelStep2Optimal`, `unrolledNetwork`.
* **Smoothing and active sets**: `vectorHuber`, `activeSetZero`, `activeSetPos`,
  `smoothedReg`, `smoothedObj`, with sandwich bounds `smoothedReg_le`, `le_smoothedReg_add`
  and ε-monotonicity `smoothedObj_add_half_mono`.
* **Clarke stationarity**: `IsClarkeStationary` (reusing `VariationalAnalysis.clarkeGradSubdiff`).
* **Standing assumptions (A1)–(A3)**: `TauCeti.HasLipschitzGrad`, `HasRowwiseLipschitzJac`,
  `HasStackedLipschitzJac`, and `VariationalAnalysis.IsCoercive`.

## Source correspondence

* `paper.tex` Section `3`, Eq. `(3.1)` (`\label{eq:data-fidelity}`): `dataFidelity`.
* `paper.tex` Section `3`, Eqs. `(3.2)`–`(3.3)` (`\label{eq:solve-g}`, `\label{eq:solve-h}`):
  `bilevelUpperLoss`, `IsBilevelStep1Feasible`, `IsBilevelStep1Optimal`,
  `IsBilevelStep2Feasible`, `IsBilevelStep2Optimal`.
* `paper.tex` Section `4`, Eqs. `(4.1)`–`(4.6)` (`\label{eq:formulation}`, `\label{eq:r}`,
  `\label{eq:smoothedR}`, `\label{eq:def-K01}`, `\label{eq:r_eps_bound}`, `\label{eq:phi-eps}`):
  `lowerObj`, `groupL21Norm`, `vectorHuber`, `smoothedReg`, `activeSetZero`, `activeSetPos`,
  `smoothedReg_le`, `le_smoothedReg_add`, `smoothedObj`.
* `paper.tex` Section `4.2`, Eq. `(4.30)` (`\label{eq:phi_decay}`):
  `vectorHuber_add_half_mono`, `smoothedReg_add_half_mono`, `smoothedObj_add_half_mono`.
* `paper.tex` Section `4.2`, Defs. `4.1`–`4.2` (`\label{def:clarke_subdiff}`,
  `\label{def:clarke_cp}`): `VariationalAnalysis.clarkeGradSubdiff`, `IsClarkeStationary`.
* `paper.tex` Section `4.2`, Assumption `4.3` `(A1)`–`(A3)`: `TauCeti.HasLipschitzGrad`,
  `HasRowwiseLipschitzJac`, `HasStackedLipschitzJac`, `VariationalAnalysis.IsCoercive`,
  `exists_isMinOn_of_continuous_of_isCoercive`.
* `paper.tex` Section `4.3`: `unrolledNetwork`.

## Formalization notes

See `README.md#formalization-notes` for discrepancies in Assumption `4.3 (A2)` vs. Lemma `4.4`,
Lemma `4.5`'s small-stepsize regime, and Algorithm `1`'s termination index vs. Theorem `4.6(3)`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_07831

/-! ### 1. Data Fidelity, Group (2,1)-Norm Regularizer, and Bi-Level Formulation -/

section Models

section Fidelity

variable {H H₁ : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]

/-- Quadratic measurement data-fidelity term
$f(\mathbf{x}; \mathbf{y}) = \frac{1}{2} \|A \mathbf{x} - \mathbf{y}\|^2$. -/
def dataFidelity (A : H →L[ℝ] H₁) (y : H₁) (x : H) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - y‖ ^ 2

/-- Definitional unfolding of `dataFidelity`. -/
theorem dataFidelity_def (A : H →L[ℝ] H₁) (y : H₁) (x : H) :
    dataFidelity A y x = (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 := by
  unfold dataFidelity; rfl

/-- Evaluation formula for `dataFidelity`. -/
@[simp, grind =]
theorem dataFidelity_apply (A : H →L[ℝ] H₁) (y : H₁) (x : H) :
    dataFidelity A y x = (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 := by
  unfold dataFidelity; rfl

/-- `dataFidelity` is always nonnegative. -/
theorem dataFidelity_nonneg (A : H →L[ℝ] H₁) (y : H₁) (x : H) :
    0 ≤ dataFidelity A y x := by
  rw [dataFidelity_apply]
  positivity

end Fidelity

section GroupL21

variable {H H₂ : Type*} [NormedAddCommGroup H₂]

/-- The group $(2,1)$-norm regularizer
$r(\mathbf{x}) = \|\mathbf{q}(\mathbf{x})\|_{2,1} = \sum_{k=1}^{d_1} \|\mathbf{q}_k(\mathbf{x})\|$
for a feature map `q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)`. -/
def groupL21Norm {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (x : H) : ℝ :=
  ∑ k : Fin d₁, ‖q x k‖

/-- Definitional unfolding of `groupL21Norm`. -/
theorem groupL21Norm_def {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (x : H) :
    groupL21Norm q x = ∑ k : Fin d₁, ‖q x k‖ := by
  unfold groupL21Norm; rfl

/-- Evaluation formula for `groupL21Norm`. -/
@[simp, grind =]
theorem groupL21Norm_apply {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (x : H) :
    groupL21Norm q x = ∑ k : Fin d₁, ‖q x k‖ := by
  unfold groupL21Norm; rfl

/-- `groupL21Norm` is always nonnegative. -/
theorem groupL21Norm_nonneg {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (x : H) :
    0 ≤ groupL21Norm q x :=
  Finset.sum_nonneg fun k _ ↦ norm_nonneg (q x k)

/-- Lower-level variational objective $\phi(\mathbf{x}) := f(\mathbf{x}) + r(\mathbf{x})$. -/
def lowerObj {d₁ : ℕ} (f : H → ℝ) (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (x : H) : ℝ :=
  f x + groupL21Norm q x

/-- Definitional unfolding of `lowerObj`. -/
theorem lowerObj_def {d₁ : ℕ} (f : H → ℝ) (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (x : H) :
    lowerObj f q x = f x + groupL21Norm q x := by
  unfold lowerObj; rfl

/-- Evaluation formula for `lowerObj`. -/
@[simp, grind =]
theorem lowerObj_apply {d₁ : ℕ} (f : H → ℝ) (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (x : H) :
    lowerObj f q x = f x + ∑ k : Fin d₁, ‖q x k‖ := by
  unfold lowerObj groupL21Norm; rfl

end GroupL21

section BilevelFeasible

variable {H H₂ : Type*} [NormedAddCommGroup H₂]

/-- Feasibility of a Step 1 bi-level candidate `(g, h, x)`:
every sample `x i m` is a global minimizer of
$\mathbf{x} \mapsto f_i(\mathbf{x}; \mathbf{y}_m^{(i)}) +
\|\mathbf{h}_i(\mathbf{g}(\mathbf{x}))\|_{2,1}$.
-/
def IsBilevelStep1Feasible {I M d₁ : ℕ} {F : Type*}
    (f : Fin I → Fin M → H → ℝ)
    (g : H → F) (h : Fin I → F → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (x : Fin I → Fin M → H) : Prop :=
  ∀ i : Fin I, ∀ m : Fin M,
    IsMinOn (lowerObj (f i m) (fun z ↦ h i (g z))) Set.univ (x i m)

/-- Characterization of `IsBilevelStep1Feasible`. -/
@[simp, grind =]
theorem isBilevelStep1Feasible_iff {I M d₁ : ℕ} {F : Type*}
    {f : Fin I → Fin M → H → ℝ}
    {g : H → F} {h : Fin I → F → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    {x : Fin I → Fin M → H} :
    IsBilevelStep1Feasible f g h x ↔
      ∀ i : Fin I, ∀ m : Fin M,
        IsMinOn (lowerObj (f i m) (fun z ↦ h i (g z))) Set.univ (x i m) := by
  unfold IsBilevelStep1Feasible; rfl

/-- Feasibility of a Step 2 target-domain adapter `(hhat_j, x)`
with fixed universal feature extractor `g`. -/
def IsBilevelStep2Feasible {N d₁ : ℕ} {F : Type*}
    (f : Fin N → H → ℝ) (g : H → F) (hhat : F → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (x : Fin N → H) : Prop :=
  ∀ n : Fin N, IsMinOn (lowerObj (f n) (fun z ↦ hhat (g z))) Set.univ (x n)

/-- Characterization of `IsBilevelStep2Feasible`. -/
@[simp, grind =]
theorem isBilevelStep2Feasible_iff {N d₁ : ℕ} {F : Type*}
    {f : Fin N → H → ℝ} {g : H → F} {hhat : F → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    {x : Fin N → H} :
    IsBilevelStep2Feasible f g hhat x ↔
      ∀ n : Fin N, IsMinOn (lowerObj (f n) (fun z ↦ hhat (g z))) Set.univ (x n) := by
  unfold IsBilevelStep2Feasible; rfl

end BilevelFeasible

section Bilevel

variable {H H₂ : Type*} [NormedAddCommGroup H] [NormedAddCommGroup H₂]

/-- Upper-level reconstruction loss
$\|\mathbf{x} - \hat{\mathbf{x}}\|^2 - \alpha S(\mathbf{x}, \hat{\mathbf{x}})$
for similarity measure `S` and weight `α`. -/
def bilevelUpperLoss (S : H → H → ℝ) (α : ℝ) (x xhat : H) : ℝ :=
  ‖x - xhat‖ ^ 2 - α * S x xhat

/-- Definitional unfolding of `bilevelUpperLoss`. -/
theorem bilevelUpperLoss_def (S : H → H → ℝ) (α : ℝ) (x xhat : H) :
    bilevelUpperLoss S α x xhat = ‖x - xhat‖ ^ 2 - α * S x xhat := by
  unfold bilevelUpperLoss; rfl

/-- Evaluation formula for `bilevelUpperLoss`. -/
@[simp, grind =]
theorem bilevelUpperLoss_apply (S : H → H → ℝ) (α : ℝ) (x xhat : H) :
    bilevelUpperLoss S α x xhat = ‖x - xhat‖ ^ 2 - α * S x xhat := by
  unfold bilevelUpperLoss; rfl

/-- Optimality predicate for the Step 1 bi-level optimization problem. -/
def IsBilevelStep1Optimal {I M d₁ : ℕ} {F G_adm H_adm : Type*}
    (evalG : G_adm → H → F) (evalH : H_adm → F → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (f : Fin I → Fin M → H → ℝ) (xhat : Fin I → Fin M → H)
    (S : H → H → ℝ) (α : ℝ)
    (gStar : G_adm) (hStar : Fin I → H_adm) (xStar : Fin I → Fin M → H) : Prop :=
  IsBilevelStep1Feasible f (evalG gStar) (fun i ↦ evalH (hStar i)) xStar ∧
    ∀ (g : G_adm) (h : Fin I → H_adm) (x : Fin I → Fin M → H),
      IsBilevelStep1Feasible f (evalG g) (fun i ↦ evalH (h i)) x →
        (∑ i : Fin I, ∑ m : Fin M, bilevelUpperLoss S α (xStar i m) (xhat i m)) /
            ((I * M : ℕ) : ℝ) ≤
          (∑ i : Fin I, ∑ m : Fin M, bilevelUpperLoss S α (x i m) (xhat i m)) /
            ((I * M : ℕ) : ℝ)

/-- Characterization of `IsBilevelStep1Optimal`. -/
@[simp, grind =]
theorem isBilevelStep1Optimal_iff {I M d₁ : ℕ} {F G_adm H_adm : Type*}
    {evalG : G_adm → H → F} {evalH : H_adm → F → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    {f : Fin I → Fin M → H → ℝ} {xhat : Fin I → Fin M → H}
    {S : H → H → ℝ} {α : ℝ}
    {gStar : G_adm} {hStar : Fin I → H_adm} {xStar : Fin I → Fin M → H} :
    IsBilevelStep1Optimal evalG evalH f xhat S α gStar hStar xStar ↔
      IsBilevelStep1Feasible f (evalG gStar) (fun i ↦ evalH (hStar i)) xStar ∧
        ∀ (g : G_adm) (h : Fin I → H_adm) (x : Fin I → Fin M → H),
          IsBilevelStep1Feasible f (evalG g) (fun i ↦ evalH (h i)) x →
            (∑ i : Fin I, ∑ m : Fin M, bilevelUpperLoss S α (xStar i m) (xhat i m)) /
                ((I * M : ℕ) : ℝ) ≤
              (∑ i : Fin I, ∑ m : Fin M, bilevelUpperLoss S α (x i m) (xhat i m)) /
                ((I * M : ℕ) : ℝ) := by
  unfold IsBilevelStep1Optimal; rfl

/-- Optimality predicate for the Step 2 adapter bi-level optimization problem. -/
def IsBilevelStep2Optimal {N d₁ : ℕ} {F H_adm : Type*}
    (evalH : H_adm → F → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (f : Fin N → H → ℝ) (g : H → F) (xhat : Fin N → H)
    (S : H → H → ℝ) (α : ℝ)
    (hhatStar : H_adm) (xStar : Fin N → H) : Prop :=
  IsBilevelStep2Feasible f g (evalH hhatStar) xStar ∧
    ∀ (hhat : H_adm) (x : Fin N → H),
      IsBilevelStep2Feasible f g (evalH hhat) x →
        (∑ n : Fin N, bilevelUpperLoss S α (xStar n) (xhat n)) / (N : ℝ) ≤
          (∑ n : Fin N, bilevelUpperLoss S α (x n) (xhat n)) / (N : ℝ)

/-- Characterization of `IsBilevelStep2Optimal`. -/
@[simp, grind =]
theorem isBilevelStep2Optimal_iff {N d₁ : ℕ} {F H_adm : Type*}
    {evalH : H_adm → F → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    {f : Fin N → H → ℝ} {g : H → F} {xhat : Fin N → H}
    {S : H → H → ℝ} {α : ℝ}
    {hhatStar : H_adm} {xStar : Fin N → H} :
    IsBilevelStep2Optimal evalH f g xhat S α hhatStar xStar ↔
      IsBilevelStep2Feasible f g (evalH hhatStar) xStar ∧
        ∀ (hhat : H_adm) (x : Fin N → H),
          IsBilevelStep2Feasible f g (evalH hhat) x →
            (∑ n : Fin N, bilevelUpperLoss S α (xStar n) (xhat n)) / (N : ℝ) ≤
              (∑ n : Fin N, bilevelUpperLoss S α (x n) (xhat n)) / (N : ℝ) := by
  unfold IsBilevelStep2Optimal; rfl

/-- Generic `T`-phase unrolled network operator: iterates a phase update map
`phase : ℕ → H' → H'` for `T` phases starting from initial guess `x₀`. -/
def unrolledNetwork {H' : Type*} (phase : ℕ → H' → H') (T : ℕ) (x₀ : H') : H' :=
  Nat.rec x₀ phase T

/-- Base case of `unrolledNetwork`. -/
@[simp, grind =]
theorem unrolledNetwork_zero {H' : Type*} (phase : ℕ → H' → H') (x₀ : H') :
    unrolledNetwork phase 0 x₀ = x₀ := by
  unfold unrolledNetwork; rfl

/-- Step case of `unrolledNetwork`. -/
@[simp, grind =]
theorem unrolledNetwork_succ {H' : Type*} (phase : ℕ → H' → H') (T : ℕ) (x₀ : H') :
    unrolledNetwork phase (T + 1) x₀ = phase T (unrolledNetwork phase T x₀) := by
  unfold unrolledNetwork; rfl

end Bilevel

end Models

/-! ### 2. Vector Huber Smoothing, Active Index Sets, and Sandwich Bounds -/

section SmoothingDefs

variable {H H₂ : Type*} [NormedAddCommGroup H₂]

/-- Vector Huber-type smoothing of the Euclidean norm `‖u‖` at smoothing level `ε`:
$\frac{1}{2\varepsilon}\|\mathbf{u}\|^2$ when $\|\mathbf{u}\| \le \varepsilon$, and
$\|\mathbf{u}\| - \frac{\varepsilon}{2}$ when $\|\mathbf{u}\| > \varepsilon$. -/
def vectorHuber (ε : ℝ) (u : H₂) : ℝ :=
  if ‖u‖ ≤ ε then ‖u‖ ^ 2 / (2 * ε) else ‖u‖ - ε / 2

/-- Definitional unfolding of `vectorHuber`. -/
theorem vectorHuber_def (ε : ℝ) (u : H₂) :
    vectorHuber ε u = if ‖u‖ ≤ ε then ‖u‖ ^ 2 / (2 * ε) else ‖u‖ - ε / 2 := by
  unfold vectorHuber; rfl

/-- Evaluation of `vectorHuber` in the quadratic regime `‖u‖ ≤ ε`. -/
@[simp, grind =]
theorem vectorHuber_of_norm_le {ε : ℝ} {u : H₂} (h : ‖u‖ ≤ ε) :
    vectorHuber ε u = ‖u‖ ^ 2 / (2 * ε) := by
  unfold vectorHuber; simp [h]

/-- Evaluation of `vectorHuber` in the linear regime `ε < ‖u‖`. -/
@[simp, grind =]
theorem vectorHuber_of_lt_norm {ε : ℝ} {u : H₂} (h : ε < ‖u‖) :
    vectorHuber ε u = ‖u‖ - ε / 2 := by
  unfold vectorHuber; simp [not_le.2 h]

/-- Active small-norm index set
$K_0^\varepsilon(\mathbf{x}) = \{k \in [d_1] \mid \|\mathbf{q}_k(\mathbf{x})\| \le \varepsilon\}$.
-/
def activeSetZero {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (ε : ℝ) (x : H) :
    Finset (Fin d₁) := by
  classical
  exact Finset.univ.filter fun k ↦ ‖q x k‖ ≤ ε

/-- Active large-norm index set
$K_1^\varepsilon(\mathbf{x}) = [d_1] \setminus K_0^\varepsilon(\mathbf{x})$. -/
def activeSetPos {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (ε : ℝ) (x : H) :
    Finset (Fin d₁) := by
  classical
  exact Finset.univ.filter fun k ↦ ε < ‖q x k‖

/-- Membership characterization for `activeSetZero`. -/
@[simp, grind =]
theorem mem_activeSetZero_iff {d₁ : ℕ} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    {ε : ℝ} {x : H} {k : Fin d₁} :
    k ∈ activeSetZero q ε x ↔ ‖q x k‖ ≤ ε := by
  classical
  unfold activeSetZero; simp

/-- Membership characterization for `activeSetPos`. -/
@[simp, grind =]
theorem mem_activeSetPos_iff {d₁ : ℕ} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    {ε : ℝ} {x : H} {k : Fin d₁} :
    k ∈ activeSetPos q ε x ↔ ε < ‖q x k‖ := by
  classical
  unfold activeSetPos; simp

/-- `activeSetPos` is the complement of `activeSetZero` in `Finset.univ`. -/
theorem activeSetPos_eq_sdiff {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (ε : ℝ) (x : H) :
    activeSetPos q ε x = Finset.univ \ activeSetZero q ε x := by
  ext k
  simp [not_le]

/-- Mollified $(2,1)$-norm regularizer $r_\varepsilon(\mathbf{x})$. -/
def smoothedReg {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (ε : ℝ) (x : H) : ℝ :=
  ∑ k : Fin d₁, vectorHuber ε (q x k)

/-- Definitional unfolding of `smoothedReg`. -/
theorem smoothedReg_def {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (ε : ℝ) (x : H) :
    smoothedReg q ε x = ∑ k : Fin d₁, vectorHuber ε (q x k) := by
  unfold smoothedReg; rfl

/-- Evaluation of `smoothedReg` matching the explicit `K₀^ε` / `K₁^ε` decomposition. -/
theorem smoothedReg_eq_split {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (ε : ℝ) (x : H) :
    smoothedReg q ε x =
      (∑ k ∈ activeSetZero q ε x, ‖q x k‖ ^ 2 / (2 * ε)) +
        (∑ k ∈ activeSetPos q ε x, (‖q x k‖ - ε / 2)) := by
  classical
  rw [smoothedReg_def, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun k ↦ ‖q x k‖ ≤ ε)]
  have h1 : ∑ k ∈ Finset.univ with ‖q x k‖ ≤ ε, vectorHuber ε (q x k) =
      ∑ k ∈ activeSetZero q ε x, ‖q x k‖ ^ 2 / (2 * ε) := by
    refine Finset.sum_congr (by ext k; simp) fun k hk ↦ ?_
    exact vectorHuber_of_norm_le (mem_activeSetZero_iff.1 hk)
  have h2 : ∑ k ∈ Finset.univ with ¬‖q x k‖ ≤ ε, vectorHuber ε (q x k) =
      ∑ k ∈ activeSetPos q ε x, (‖q x k‖ - ε / 2) := by
    refine Finset.sum_congr (by ext k; simp [not_le]) fun k hk ↦ ?_
    exact vectorHuber_of_lt_norm (mem_activeSetPos_iff.1 hk)
  rw [h1, h2]

/-- Smoothed lower-level objective
$\phi_\varepsilon(\mathbf{x}) := f(\mathbf{x}) + r_\varepsilon(\mathbf{x})$. -/
def smoothedObj {d₁ : ℕ} (f : H → ℝ) (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (ε : ℝ) (x : H) : ℝ :=
  f x + smoothedReg q ε x

/-- Definitional unfolding of `smoothedObj`. -/
theorem smoothedObj_def {d₁ : ℕ} (f : H → ℝ) (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (ε : ℝ) (x : H) :
    smoothedObj f q ε x = f x + smoothedReg q ε x := by
  unfold smoothedObj; rfl

/-- Evaluation formula for `smoothedObj`. -/
@[simp, grind =]
theorem smoothedObj_apply {d₁ : ℕ} (f : H → ℝ) (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (ε : ℝ) (x : H) :
    smoothedObj f q ε x = f x + ∑ k : Fin d₁, vectorHuber ε (q x k) := by
  unfold smoothedObj smoothedReg; rfl

/-- Pointwise sandwich for `vectorHuber`: for `ε > 0`, `vectorHuber ε u ≤ ‖u‖`. -/
theorem vectorHuber_le_norm {ε : ℝ} (hε : 0 < ε) (u : H₂) :
    vectorHuber ε u ≤ ‖u‖ := by
  by_cases h : ‖u‖ ≤ ε
  · rw [vectorHuber_of_norm_le h]
    have h2 : ‖u‖ ^ 2 ≤ ε * ‖u‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg u)
    have hle : ‖u‖ ^ 2 / (2 * ε) ≤ (ε * ‖u‖) / (2 * ε) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have hhalf : (ε * ‖u‖) / (2 * ε) = ‖u‖ / 2 := by
      field_simp [hε.ne']
    linarith [norm_nonneg u]
  · rw [vectorHuber_of_lt_norm (not_le.1 h)]
    linarith

/-- Pointwise upper sandwich for `vectorHuber`: for `ε > 0`, `‖u‖ ≤ vectorHuber ε u + ε / 2`. -/
theorem norm_le_vectorHuber_add_half {ε : ℝ} (hε : 0 < ε) (u : H₂) :
    ‖u‖ ≤ vectorHuber ε u + ε / 2 := by
  by_cases h : ‖u‖ ≤ ε
  · rw [vectorHuber_of_norm_le h]
    have hsq : 0 ≤ (ε - ‖u‖) ^ 2 / (2 * ε) := by positivity
    have hid : ‖u‖ ^ 2 / (2 * ε) + ε / 2 - ‖u‖ = (ε - ‖u‖) ^ 2 / (2 * ε) := by
      field_simp [hε.ne']
      ring
    linarith
  · rw [vectorHuber_of_lt_norm (not_le.1 h)]
    linarith

/-- Lower sandwich inequality $r_\varepsilon(\mathbf{x}) \le r(\mathbf{x})$. -/
theorem smoothedReg_le {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    {ε : ℝ} (hε : 0 < ε) (x : H) :
    smoothedReg q ε x ≤ groupL21Norm q x := by
  rw [smoothedReg_def, groupL21Norm_def]
  exact Finset.sum_le_sum fun k _ ↦ vectorHuber_le_norm hε (q x k)

/-- Upper sandwich inequality
$r(\mathbf{x}) \le r_\varepsilon(\mathbf{x}) + \frac{d_1 \varepsilon}{2}$. -/
theorem le_smoothedReg_add {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    {ε : ℝ} (hε : 0 < ε) (x : H) :
    groupL21Norm q x ≤ smoothedReg q ε x + (d₁ : ℝ) * ε / 2 := by
  rw [groupL21Norm_def, smoothedReg_def]
  have hsum : ∑ k : Fin d₁, ‖q x k‖ ≤ ∑ k : Fin d₁, (vectorHuber ε (q x k) + ε / 2) :=
    Finset.sum_le_sum fun k _ ↦ norm_le_vectorHuber_add_half hε (q x k)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hcast : (d₁ : ℝ) * (ε / 2) = (d₁ : ℝ) * ε / 2 := by ring
  linarith

/-- Objective sandwich: $\phi_\varepsilon(\mathbf{x}) \le \phi(\mathbf{x})$. -/
theorem smoothedObj_le_lowerObj {d₁ : ℕ} (f : H → ℝ)
    (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) {ε : ℝ} (hε : 0 < ε) (x : H) :
    smoothedObj f q ε x ≤ lowerObj f q x := by
  rw [smoothedObj_def, lowerObj_def]
  exact add_le_add_right (smoothedReg_le q hε x) (f x)

/-- Upper objective sandwich:
$\phi(\mathbf{x}) \le \phi_\varepsilon(\mathbf{x}) + \frac{d_1 \varepsilon}{2}$. -/
theorem lowerObj_le_smoothedObj_add {d₁ : ℕ} (f : H → ℝ)
    (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) {ε : ℝ} (hε : 0 < ε) (x : H) :
    lowerObj f q x ≤ smoothedObj f q ε x + (d₁ : ℝ) * ε / 2 := by
  rw [smoothedObj_def, lowerObj_def]
  linarith [le_smoothedReg_add q hε x]

/-- Monotonicity of `vectorHuber ε u + ε / 2` in `ε > 0`. -/
theorem vectorHuber_add_half_mono {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (u : H₂) :
    vectorHuber ε₁ u + ε₁ / 2 ≤ vectorHuber ε₂ u + ε₂ / 2 := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hε
  by_cases h2 : ‖u‖ ≤ ε₂
  · rw [vectorHuber_of_norm_le h2]
    by_cases h1 : ‖u‖ ≤ ε₁
    · rw [vectorHuber_of_norm_le h1]
      have hdiff : (‖u‖ ^ 2 / (2 * ε₂) + ε₂ / 2) - (‖u‖ ^ 2 / (2 * ε₁) + ε₁ / 2) =
          (ε₂ - ε₁) * (ε₁ * ε₂ - ‖u‖ ^ 2) / (2 * ε₁ * ε₂) := by
        field_simp [hε₁.ne', hε₂.ne']
        ring
      have hsq : ‖u‖ ^ 2 ≤ ε₁ * ε₂ := by
        calc ‖u‖ ^ 2 = ‖u‖ * ‖u‖ := sq ‖u‖
          _ ≤ ε₁ * ε₁ := mul_le_mul h1 h1 (norm_nonneg u) hε₁.le
          _ ≤ ε₁ * ε₂ := mul_le_mul_of_nonneg_left hε hε₁.le
      have hnonneg : 0 ≤ (ε₂ - ε₁) * (ε₁ * ε₂ - ‖u‖ ^ 2) / (2 * ε₁ * ε₂) :=
        div_nonneg (mul_nonneg (sub_nonneg.2 hε) (sub_nonneg.2 hsq)) (by positivity)
      linarith
    · rw [vectorHuber_of_lt_norm (not_le.1 h1), sub_add_cancel]
      have hid : ‖u‖ ^ 2 / (2 * ε₂) + ε₂ / 2 - ‖u‖ = (ε₂ - ‖u‖) ^ 2 / (2 * ε₂) := by
        field_simp [hε₂.ne']
        ring
      have hnonneg : 0 ≤ (ε₂ - ‖u‖) ^ 2 / (2 * ε₂) := by positivity
      linarith
  · have hlt2 : ε₂ < ‖u‖ := not_le.1 h2
    have hlt1 : ε₁ < ‖u‖ := hε.trans_lt hlt2
    rw [vectorHuber_of_lt_norm hlt1, vectorHuber_of_lt_norm hlt2]
    linarith

/-- Monotonicity of $r_\varepsilon(\mathbf{x}) + \frac{d_1 \varepsilon}{2}$ in $\varepsilon > 0$. -/
theorem smoothedReg_add_half_mono {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (x : H) :
    smoothedReg q ε₁ x + (d₁ : ℝ) * ε₁ / 2 ≤ smoothedReg q ε₂ x + (d₁ : ℝ) * ε₂ / 2 := by
  have hsum : ∑ k : Fin d₁, (vectorHuber ε₁ (q x k) + ε₁ / 2) ≤
      ∑ k : Fin d₁, (vectorHuber ε₂ (q x k) + ε₂ / 2) :=
    Finset.sum_le_sum fun k _ ↦ vectorHuber_add_half_mono hε₁ hε (q x k)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have h1 : (d₁ : ℝ) * (ε₁ / 2) = (d₁ : ℝ) * ε₁ / 2 := by ring
  have h2 : (d₁ : ℝ) * (ε₂ / 2) = (d₁ : ℝ) * ε₂ / 2 := by ring
  rw [← smoothedReg_def, ← smoothedReg_def, h1, h2] at hsum
  exact hsum

/-- Monotonicity of $\phi_\varepsilon(\mathbf{x}) + \frac{d_1 \varepsilon}{2}$ in
$\varepsilon > 0$. -/
theorem smoothedObj_add_half_mono {d₁ : ℕ} (f : H → ℝ)
    (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (x : H) :
    smoothedObj f q ε₁ x + (d₁ : ℝ) * ε₁ / 2 ≤
      smoothedObj f q ε₂ x + (d₁ : ℝ) * ε₂ / 2 := by
  rw [smoothedObj_def, smoothedObj_def]
  linarith [smoothedReg_add_half_mono q hε₁ hε x]

end SmoothingDefs

/-! ### 3. Clarke Stationarity and Jacobian Regularity Predicates -/

section Assumptions

section ClarkeDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Clarke stationary point predicate: `0 ∈ VariationalAnalysis.clarkeGradSubdiff ψ x`.
By `VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le` and
`VariationalAnalysis.clarkeDirDeriv_def`, `VariationalAnalysis.clarkeGradSubdiff ψ x`
coincides with the directional-derivative Clarke subdifferential. -/
def IsClarkeStationary (ψ : H → ℝ) (x : H) : Prop :=
  (0 : H) ∈ VariationalAnalysis.clarkeGradSubdiff ψ x

/-- Definitional unfolding of `IsClarkeStationary`. -/
theorem isClarkeStationary_def (ψ : H → ℝ) (x : H) :
    IsClarkeStationary ψ x = ((0 : H) ∈ VariationalAnalysis.clarkeGradSubdiff ψ x) := by
  unfold IsClarkeStationary; rfl

/-- Characterization of `IsClarkeStationary`. -/
@[simp, grind =]
theorem isClarkeStationary_iff {ψ : H → ℝ} {x : H} :
    IsClarkeStationary ψ x ↔ (0 : H) ∈ VariationalAnalysis.clarkeGradSubdiff ψ x := by
  unfold IsClarkeStationary; rfl

end ClarkeDefs

section JacDefs

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Row-wise Jacobian regularity: for every row $k \in [d_1]$, $\mathbf{q}_k$ is Fréchet
differentiable everywhere, its derivative is $L_{\mathbf{q}}$-Lipschitz continuous, and
$\|D\mathbf{q}_k(\mathbf{x})\| \le M$ uniformly in $\mathbf{x}$ and $k$
(with $0 < M$ and $0 \le L_{\mathbf{q}}$). -/
def HasRowwiseLipschitzJac {d₁ : ℕ} (L_q M : ℝ)
    (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) : Prop :=
  0 ≤ L_q ∧ 0 < M ∧
    ∀ k : Fin d₁,
      (∀ x : H, DifferentiableAt ℝ (fun z ↦ q z k) x) ∧
      (∀ x y : H, ‖fderiv ℝ (fun z ↦ q z k) x - fderiv ℝ (fun z ↦ q z k) y‖ ≤ L_q * ‖x - y‖) ∧
      (∀ x : H, ‖fderiv ℝ (fun z ↦ q z k) x‖ ≤ M)

/-- Definitional unfolding of `HasRowwiseLipschitzJac`. -/
theorem hasRowwiseLipschitzJac_def {d₁ : ℕ} (L_q M : ℝ)
    (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) :
    HasRowwiseLipschitzJac L_q M q =
      (0 ≤ L_q ∧ 0 < M ∧
        ∀ k : Fin d₁,
          (∀ x : H, DifferentiableAt ℝ (fun z ↦ q z k) x) ∧
          (∀ x y : H, ‖fderiv ℝ (fun z ↦ q z k) x - fderiv ℝ (fun z ↦ q z k) y‖ ≤
            L_q * ‖x - y‖) ∧
          (∀ x : H, ‖fderiv ℝ (fun z ↦ q z k) x‖ ≤ M)) := by
  unfold HasRowwiseLipschitzJac; rfl

/-- Characterization of `HasRowwiseLipschitzJac`. -/
@[simp, grind =]
theorem hasRowwiseLipschitzJac_iff {d₁ : ℕ} {L_q M : ℝ}
    {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)} :
    HasRowwiseLipschitzJac L_q M q ↔
      0 ≤ L_q ∧ 0 < M ∧
        ∀ k : Fin d₁,
          (∀ x : H, DifferentiableAt ℝ (fun z ↦ q z k) x) ∧
          (∀ x y : H, ‖fderiv ℝ (fun z ↦ q z k) x - fderiv ℝ (fun z ↦ q z k) y‖ ≤
            L_q * ‖x - y‖) ∧
          (∀ x : H, ‖fderiv ℝ (fun z ↦ q z k) x‖ ≤ M) := by
  unfold HasRowwiseLipschitzJac; rfl

/-- Stacked/Frobenius Jacobian regularity: the stacked map $\mathbf{q} : H \to \Pi_2([d_1], H_2)$
is Fréchet differentiable everywhere, $D\mathbf{q}$ is $L_{\mathbf{q}}$-Lipschitz continuous, and
$\|D\mathbf{q}(\mathbf{x})\| \le M$ uniformly in $\mathbf{x}$
(with $0 < M$ and $0 \le L_{\mathbf{q}}$). -/
def HasStackedLipschitzJac {d₁ : ℕ} (L_q M : ℝ)
    (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) : Prop :=
  0 ≤ L_q ∧ 0 < M ∧
    (∀ x : H, DifferentiableAt ℝ q x) ∧
    (∀ x y : H, ‖fderiv ℝ q x - fderiv ℝ q y‖ ≤ L_q * ‖x - y‖) ∧
    (∀ x : H, ‖fderiv ℝ q x‖ ≤ M)

/-- Definitional unfolding of `HasStackedLipschitzJac`. -/
theorem hasStackedLipschitzJac_def {d₁ : ℕ} (L_q M : ℝ)
    (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) :
    HasStackedLipschitzJac L_q M q =
      (0 ≤ L_q ∧ 0 < M ∧
        (∀ x : H, DifferentiableAt ℝ q x) ∧
        (∀ x y : H, ‖fderiv ℝ q x - fderiv ℝ q y‖ ≤ L_q * ‖x - y‖) ∧
        (∀ x : H, ‖fderiv ℝ q x‖ ≤ M)) := by
  unfold HasStackedLipschitzJac; rfl

/-- Characterization of `HasStackedLipschitzJac`. -/
@[simp, grind =]
theorem hasStackedLipschitzJac_iff {d₁ : ℕ} {L_q M : ℝ}
    {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)} :
    HasStackedLipschitzJac L_q M q ↔
      0 ≤ L_q ∧ 0 < M ∧
        (∀ x : H, DifferentiableAt ℝ q x) ∧
        (∀ x y : H, ‖fderiv ℝ q x - fderiv ℝ q y‖ ≤ L_q * ‖x - y‖) ∧
        (∀ x : H, ‖fderiv ℝ q x‖ ≤ M) := by
  unfold HasStackedLipschitzJac; rfl

/-- Every stacked Lipschitz-Jacobian map satisfies row-wise Jacobian regularity with the same
constants `L_q` and `M`. -/
theorem HasStackedLipschitzJac.hasRowwiseLipschitzJac {d₁ : ℕ} {L_q M : ℝ}
    {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)} (hq : HasStackedLipschitzJac L_q M q) :
    HasRowwiseLipschitzJac L_q M q := by
  rw [hasStackedLipschitzJac_iff] at hq
  rw [hasRowwiseLipschitzJac_iff]
  rcases hq with ⟨hLq, hM, hdiff, hlip, hbd⟩
  refine ⟨hLq, hM, fun k ↦ ?_⟩
  let P : PiLp 2 (fun _ : Fin d₁ ↦ H₂) →L[ℝ] H₂ :=
    (ContinuousLinearMap.proj k).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d₁ ↦ H₂)).toContinuousLinearMap
  have hP_norm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]
    exact PiLp.norm_apply_le z k
  have hfderiv : ∀ x : H, fderiv ℝ (fun z ↦ q z k) x = P.comp (fderiv ℝ q x) := fun x ↦ by
    change fderiv ℝ (fun z ↦ P (q z)) x = _
    exact (P.hasFDerivAt.comp x (hdiff x).hasFDerivAt).fderiv
  refine ⟨fun x ↦ (P.hasFDerivAt.comp x (hdiff x).hasFDerivAt).differentiableAt, fun x y ↦ ?_,
      fun x ↦ ?_⟩
  · rw [hfderiv x, hfderiv y, ← ContinuousLinearMap.comp_sub]
    calc ‖P.comp (fderiv ℝ q x - fderiv ℝ q y)‖
        ≤ ‖P‖ * ‖fderiv ℝ q x - fderiv ℝ q y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (L_q * ‖x - y‖) := mul_le_mul hP_norm (hlip x y) (norm_nonneg _) zero_le_one
      _ = L_q * ‖x - y‖ := one_mul _
  · rw [hfderiv x]
    calc ‖P.comp (fderiv ℝ q x)‖
        ≤ ‖P‖ * ‖fderiv ℝ q x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * M := mul_le_mul hP_norm (hbd x) (norm_nonneg _) zero_le_one
      _ = M := one_mul _

end JacDefs

section CoercivityHelpers

variable {H : Type*} [NormedAddCommGroup H]

/-- Every continuous coercive function on a proper real normed space attains its global minimum. -/
theorem exists_isMinOn_of_continuous_of_isCoercive [ProperSpace H]
    {φ : H → ℝ} (hcont : Continuous φ)
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (φ x : EReal))) :
    ∃ xStar : H, IsMinOn φ Set.univ xStar := by
  obtain ⟨R₀, hR⟩ := (VariationalAnalysis.isCoercive_iff_forall_exists.1 hcoer) (φ 0 + 1)
  let R : ℝ := max R₀ 0
  have hball_ne : (Metric.closedBall (0 : H) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_max_right R₀ 0)⟩
  obtain ⟨xStar, _, hmin⟩ :=
    (isCompact_closedBall (0 : H) R).exists_isMinOn hball_ne hcont.continuousOn
  refine ⟨xStar, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : H) R
  · exact hmin hy
  · have hRy : R₀ < ‖y‖ := by
      have hnot : ¬‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      exact (le_max_left R₀ 0).trans_lt (lt_of_not_ge hnot)
    have h0_mem : (0 : H) ∈ Metric.closedBall (0 : H) R :=
      Metric.mem_closedBall_self (le_max_right R₀ 0)
    have hle0 : φ xStar ≤ φ 0 := hmin h0_mem
    have hyge : φ 0 + 1 ≤ φ y := EReal.coe_le_coe_iff.1 (hR y hRy.le)
    exact hle0.trans (by linarith)

/-- Any coercive real-valued function maps sublevel sets into closed balls. -/
theorem exists_closedBall_of_isCoercive {φ : H → ℝ}
    (hcoer : VariationalAnalysis.IsCoercive (fun x ↦ (φ x : EReal))) (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : H, φ x ≤ C → x ∈ Metric.closedBall (0 : H) R := by
  obtain ⟨R₀, hR⟩ := (VariationalAnalysis.isCoercive_iff_forall_exists.1 hcoer) (C + 1)
  refine ⟨max R₀ 0, le_max_right R₀ 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlt
  have hge : C + 1 ≤ φ x := EReal.coe_le_coe_iff.1 (hR x ((le_max_left R₀ 0).trans hlt.le))
  linarith

end CoercivityHelpers

end Assumptions

end Papers.arxiv_2603_07831
