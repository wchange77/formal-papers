module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simon Märtens, Uwe Naumann,
"Scheduled Jacobian Chaining", arXiv:2505.06056 (v1),
https://arxiv.org/abs/2505.06056v1. Original paper copyright (c) 2025 Simon Märtens,
Uwe Naumann, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2505_06056.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Jacobian Chain Products, Algorithmic Differentiation Modes, and Elimination Semantics

Section 1 of Simon Märtens and Uwe Naumann, *"Scheduled Jacobian Chaining"* (`arXiv:2505.06056v1`),
inside `namespace Papers.arxiv_2505_06056` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on `Papers.arxiv_2505_06056.Defs`:

1. **Fréchet derivatives & Jacobian Chain Product**: `jacobianMatrix`, `subchainMap`,
   `primalState` (arbitrary start index $i$), `primalTrajectory`, `subchainMatrix`, and
   `jacobianMatrix_subchainMap`.
2. **Figure 1 concrete DAG**: `fig1Digraph`, `fig1EdgeDeriv`, `fig1Primal`, `fig1Module1`,
   `fig1Module2`, `fig1Jacobian1`, `fig1Jacobian2`, and `HasDerivAt` links.
3. **AD vector modes**: `vectorTangentMode`, `vectorAdjointMode`, `tangentPropagationCost`,
   `adjointPropagationCost`.
4. **Elimination tree matrix semantics**: `ElimTree.evalMatrix`,
   `ElimTree.evalMatrix_eq_subchainMatrix`, `ElimTree.evalMatrix_eq`, and `exampleSeqLength6`.

## Main declarations

* `Papers.arxiv_2505_06056.jacobianMatrix`, `Papers.arxiv_2505_06056.jacobianMatrix_comp`
* `Papers.arxiv_2505_06056.subchainMap`, `Papers.arxiv_2505_06056.subchainMatrix`,
  `Papers.arxiv_2505_06056.primalState`, `Papers.arxiv_2505_06056.primalTrajectory`,
  `Papers.arxiv_2505_06056.jacobianMatrix_subchainMap`
* `Papers.arxiv_2505_06056.fig1Digraph`, `Papers.arxiv_2505_06056.fig1Digraph_isAcyclic`,
  `Papers.arxiv_2505_06056.fig1EdgeDeriv`, `Papers.arxiv_2505_06056.fig1Primal`
* `Papers.arxiv_2505_06056.vectorTangentMode`, `Papers.arxiv_2505_06056.vectorAdjointMode`
* `Papers.arxiv_2505_06056.ElimTree.evalMatrix`,
  `Papers.arxiv_2505_06056.ElimTree.evalMatrix_eq_subchainMatrix`,
  `Papers.arxiv_2505_06056.exampleSeqLength6`

## Source correspondence

* `\label{fig:simple_example}` (`figures/simple_example.tex`): `fig1Digraph`, `fig1EdgeDeriv`,
  `fig1Primal`, `fig1Module1`, `fig1Module2`, `fig1Jacobian1`, `fig1Jacobian2`,
  `fig1Primal_hasDerivAt_fst`, `fig1Primal_hasDerivAt_snd`.
* `\label{eqn:jcp}` (`content/01_introduction.tex`, Eq. (1.1), lines 71–77): `jacobianMatrix`,
  `jacobianMatrix_comp`, `subchainMap`, `primalState`, `primalTrajectory`, `subchainMatrix`,
  `jacobianMatrix_subchainMap`.
* `\label{eqn:vt}`–`\label{eqn:va_mf}` (`content/01_introduction.tex`, Section 1.1–1.2):
  `vectorTangentMode`, `vectorAdjointMode`, `tangentPropagationCost`, `adjointPropagationCost`.
* `\label{ssec:elimination_sequences}` (`content/01_introduction.tex`, Section 1.3 Eqs. (1.6)–(1.9),
  lines 120–131): `ElimTree.evalMatrix`, `ElimTree.evalMatrix_eq_subchainMatrix`,
  `ElimTree.evalMatrix_eq`, `exampleSeqLength6`.

## Formalization Notes

None (benign figure typo `z = v_4` at `figures/simple_example.tex:25` for `v_3` noted on
`fig1Primal`).
-/

public section

namespace Papers.arxiv_2505_06056

open scoped BigOperators Matrix

/-! ### 1. Analytic Fréchet Derivative & Matrix Jacobian Chain Rule -/

/-- The Fréchet derivative chain rule for composable differentiable maps between finite-dimensional
Euclidean spaces. -/
theorem euclidean_fderiv_comp {d₀ d₁ d₂ : ℕ}
    {F₁ : EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₁)}
    {F₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {x : EuclideanSpace ℝ (Fin d₀)}
    (hF₂ : DifferentiableAt ℝ F₂ (F₁ x)) (hF₁ : DifferentiableAt ℝ F₁ x) :
    fderiv ℝ (F₂ ∘ F₁) x = (fderiv ℝ F₂ (F₁ x)).comp (fderiv ℝ F₁ x) :=
  fderiv_comp x hF₂ hF₁

/-- The Jacobian matrix $F'(x) \in \mathbb{R}^{m \times n}$ of a map
$g : \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n) \to
\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;m)$ at $x$, defined as the standard-basis
matrix representation of the Fréchet derivative `fderiv ℝ g x`. -/
noncomputable def jacobianMatrix {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix'
    ((EuclideanSpace.equiv (Fin m) ℝ).toLinearMap ∘ₗ
      (fderiv ℝ g x).toLinearMap ∘ₗ
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap)

theorem jacobianMatrix_def {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix g x =
      LinearMap.toMatrix'
        ((EuclideanSpace.equiv (Fin m) ℝ).toLinearMap ∘ₗ
          (fderiv ℝ g x).toLinearMap ∘ₗ
          (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap) := by rfl

/-- Matrix chain rule for the Jacobian matrix of a composition $F_2 \circ F_1$ of differentiable
maps between finite-dimensional Euclidean spaces. -/
theorem jacobianMatrix_comp {d₀ d₁ d₂ : ℕ}
    {F₁ : EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₁)}
    {F₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)}
    {x : EuclideanSpace ℝ (Fin d₀)}
    (hF₂ : DifferentiableAt ℝ F₂ (F₁ x)) (hF₁ : DifferentiableAt ℝ F₁ x) :
    jacobianMatrix (F₂ ∘ F₁) x = jacobianMatrix F₂ (F₁ x) * jacobianMatrix F₁ x := by
  rw [jacobianMatrix_def, jacobianMatrix_def, jacobianMatrix_def,
    fderiv_comp x hF₂ hF₁, ← LinearMap.toMatrix'_comp]
  rfl

/-- The heterogeneous matrix sub-chain product
$F'_{j,i} = F'_j \cdot F'_{j-1} \cdot \ldots \cdot F'_i \in \mathbb{R}^{d(j+1) \times d(i)}$
for $i \le j$ (Section 1.2, lines 71–73). -/
def subchainMatrix {d : ℕ → ℕ} (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ)
    (i : ℕ) : (j : ℕ) → i ≤ j → Matrix (Fin (d (j + 1))) (Fin (d i)) ℝ
  | 0, hij => Nat.eq_zero_of_le_zero hij ▸ F' 0
  | j + 1, hij =>
      if h : i ≤ j then F' (j + 1) * subchainMatrix F' i j h
      else (by omega : i = j + 1) ▸ F' (j + 1)

/-- For a single elemental step $j = i$, `subchainMatrix` reduces to $F'_i$. -/
@[simp] theorem subchainMatrix_self {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ) (i : ℕ) :
    subchainMatrix F' i i (le_refl i) = F' i := by
  cases i with
  | zero => rfl
  | succ j => (conv_lhs => unfold subchainMatrix); simp

/-- One-step left-multiplication recurrence: $F'_{j+1, i} = F'_{j+1} \cdot F'_{j, i}$. -/
@[simp] theorem subchainMatrix_succ {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ)
    {i j : ℕ} (hij : i ≤ j) :
    subchainMatrix F' i (j + 1) (Nat.le_succ_of_le hij) =
      F' (j + 1) * subchainMatrix F' i j hij := by
  (conv_lhs => unfold subchainMatrix); simp [hij]

/-- Congruence of `subchainMatrix` on $[i, j]$: the product depends only on `F' ν` for
`ν ∈ Finset.Icc i j`. -/
theorem subchainMatrix_congr {d : ℕ → ℕ}
    {F' G' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ}
    {i j : ℕ} (hij : i ≤ j) (h : ∀ ν ∈ Finset.Icc i j, F' ν = G' ν) :
    subchainMatrix F' i j hij = subchainMatrix G' i j hij := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [subchainMatrix_self, subchainMatrix_self]
    exact h i (Finset.mem_Icc.mpr ⟨le_refl i, le_refl i⟩)
  | succ j hij' ih =>
    rw [subchainMatrix_succ F' hij', subchainMatrix_succ G' hij',
      h (j + 1) (Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le hij', le_refl (j + 1)⟩),
      ih fun ν hν ↦ h ν (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hν).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hν).2⟩)]

/-- Associative splitting of a heterogeneous matrix sub-chain product at $k \in [i, j - 1]$:
$F'_{j, k+1} \cdot F'_{k, i} = F'_{j, i}$. -/
theorem subchainMatrix_split {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ)
    {i k j : ℕ} (hik : i ≤ k) (hkj : k < j) :
    subchainMatrix F' (k + 1) j (Nat.succ_le_of_lt hkj) * subchainMatrix F' i k hik =
      subchainMatrix F' i j (le_trans hik (le_of_lt hkj)) := by
  induction j, Nat.succ_le_of_lt hkj using Nat.le_induction with
  | base => rw [subchainMatrix_self, ← subchainMatrix_succ]
  | succ j hkj' ih =>
    have hij : i ≤ j := le_trans hik (le_of_lt hkj')
    rw [subchainMatrix_succ F' hkj', Matrix.mul_assoc, ih hkj', ← subchainMatrix_succ F' hij]

/-- The composed primal sub-chain map
$F_{j, i} = F_j \circ F_{j-1} \circ \dots \circ F_i :
\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;(d\;i)) \to
\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;(d\;(j + 1)))$
for $i \le j$ (Section 1.2, lines 75–77). -/
def subchainMap {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (i : ℕ) : (j : ℕ) → i ≤ j →
      EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d (j + 1)))
  | 0, hij => Nat.eq_zero_of_le_zero hij ▸ F 0
  | j + 1, hij =>
      if h : i ≤ j then F (j + 1) ∘ subchainMap F i j h
      else (by omega : i = j + 1) ▸ F (j + 1)

@[simp] theorem subchainMap_self {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (i : ℕ) : subchainMap F i i (le_refl i) = F i := by
  cases i with
  | zero => rfl
  | succ j => (conv_lhs => unfold subchainMap); simp

@[simp] theorem subchainMap_succ {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    {i j : ℕ} (hij : i ≤ j) :
    subchainMap F i (j + 1) (Nat.le_succ_of_le hij) =
      F (j + 1) ∘ subchainMap F i j hij := by
  (conv_lhs => unfold subchainMap); simp [hij]

/-- Associative composition splitting of `subchainMap`:
$F_{j, k+1} \circ F_{k, i} = F_{j, i}$ for $i \le k < j$. -/
theorem subchainMap_split {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    {i k j : ℕ} (hik : i ≤ k) (hkj : k < j) :
    subchainMap F (k + 1) j (Nat.succ_le_of_lt hkj) ∘ subchainMap F i k hik =
      subchainMap F i j (le_trans hik (le_of_lt hkj)) := by
  induction j, Nat.succ_le_of_lt hkj using Nat.le_induction with
  | base => rw [subchainMap_self, ← subchainMap_succ]
  | succ j hkj' ih =>
    have hij : i ≤ j := le_trans hik (le_of_lt hkj')
    rw [subchainMap_succ F hkj', Function.comp_assoc, ih hkj', ← subchainMap_succ F hij]

/-- Intermediate primal state $z_\nu$ ($\nu \ge i$) in
$\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;(d\;\nu))$ starting from an arbitrary
sub-chain input state $z_i$ via $z_{\nu+1} = F_\nu(z_\nu)$. -/
def primalState {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (i : ℕ) (z_i : EuclideanSpace ℝ (Fin (d i))) :
    (ν : ℕ) → i ≤ ν → EuclideanSpace ℝ (Fin (d ν))
  | 0, hi0 => Nat.eq_zero_of_le_zero hi0 ▸ z_i
  | ν + 1, _ =>
      if hle : i ≤ ν then F ν (primalState F i z_i ν hle)
      else (by omega : i = ν + 1) ▸ z_i

@[simp] theorem primalState_self {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (i : ℕ) (z_i : EuclideanSpace ℝ (Fin (d i))) :
    primalState F i z_i i (le_refl i) = z_i := by
  cases i with
  | zero => rfl
  | succ ν => (conv_lhs => unfold primalState); simp

@[simp] theorem primalState_succ {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (i : ℕ) (z_i : EuclideanSpace ℝ (Fin (d i))) {ν : ℕ} (h : i ≤ ν) :
    primalState F i z_i (ν + 1) (Nat.le_succ_of_le h) = F ν (primalState F i z_i ν h) := by
  (conv_lhs => unfold primalState); simp [h]

/-- Evaluating the composed primal sub-chain $F_{j, i}$ on the starting state $z_i$ yields
`primalState F i z_i (j + 1)`. -/
@[simp] theorem subchainMap_primalState {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    {i j : ℕ} (hij : i ≤ j) (z_i : EuclideanSpace ℝ (Fin (d i))) :
    subchainMap F i j hij z_i = primalState F i z_i (j + 1) (Nat.le_succ_of_le hij) := by
  induction j, hij using Nat.le_induction with
  | base => rw [subchainMap_self, primalState_succ F i z_i (le_refl i), primalState_self]
  | succ j hij' ih =>
    rw [subchainMap_succ F hij', Function.comp_apply, ih,
      ← primalState_succ F i z_i (Nat.le_succ_of_le hij')]

/-- The global intermediate state trajectory
$z_\nu \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;(d\;\nu))$ starting from $z_0$ via
$z_{\nu+1} = F_\nu(z_\nu)$ (Section 1, lines 20–23). -/
def primalTrajectory {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (z₀ : EuclideanSpace ℝ (Fin (d 0))) : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν))
  | 0 => z₀
  | ν + 1 => F ν (primalTrajectory F z₀ ν)

@[simp] theorem primalTrajectory_zero {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (z₀ : EuclideanSpace ℝ (Fin (d 0))) : primalTrajectory F z₀ 0 = z₀ := by rfl

@[simp] theorem primalTrajectory_succ {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (z₀ : EuclideanSpace ℝ (Fin (d 0))) (ν : ℕ) :
    primalTrajectory F z₀ (ν + 1) = F ν (primalTrajectory F z₀ ν) := by rfl

/-- Starting `primalState` at `primalTrajectory F z₀ i` reproduces `primalTrajectory F z₀`. -/
@[simp] theorem primalState_primalTrajectory {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (z₀ : EuclideanSpace ℝ (Fin (d 0))) {i ν : ℕ} (h : i ≤ ν) :
    primalState F i (primalTrajectory F z₀ i) ν h = primalTrajectory F z₀ ν := by
  induction ν, h using Nat.le_induction with
  | base => rw [primalState_self]
  | succ ν h' ih => rw [primalState_succ F i _ h', ih, primalTrajectory_succ]

/-- Evaluating $F_{j, i}$ on `primalTrajectory F z₀ i` yields `primalTrajectory F z₀ (j + 1)`. -/
theorem subchainMap_primalTrajectory {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (z₀ : EuclideanSpace ℝ (Fin (d 0))) {i j : ℕ} (hij : i ≤ j) :
    subchainMap F i j hij (primalTrajectory F z₀ i) = primalTrajectory F z₀ (j + 1) := by
  rw [subchainMap_primalState, primalState_primalTrajectory]

/-- If each module $F_\nu$ ($\nu \in [i, j]$) is differentiable at $z_\nu$, then the composed
sub-chain map $F_{j, i}$ is differentiable at $z_i$. -/
theorem differentiableAt_subchainMap {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    {i j : ℕ} (hij : i ≤ j) (z_i : EuclideanSpace ℝ (Fin (d i)))
    (hdiff : ∀ (ν : ℕ) (hν : ν ∈ Finset.Icc i j),
      DifferentiableAt ℝ (F ν) (primalState F i z_i ν (Finset.mem_Icc.mp hν).1)) :
    DifferentiableAt ℝ (subchainMap F i j hij) z_i := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [subchainMap_self, ← primalState_self F i z_i]
    exact hdiff i (Finset.mem_Icc.mpr ⟨le_refl i, le_refl i⟩)
  | succ j hij' ih =>
    rw [subchainMap_succ F hij']
    apply DifferentiableAt.comp
    · rw [subchainMap_primalState]
      exact hdiff (j + 1) (Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le hij', le_refl (j + 1)⟩)
    · exact ih fun ν hν ↦ hdiff ν (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hν).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hν).2⟩)

/-- **Jacobian Chain Product Theorem** (Eq. (1.1) `\label{eqn:jcp}` and Section 1.2 lines 71–77):
the Jacobian matrix of the composed sub-chain $F_{j, i} = F_j \circ \dots \circ F_i$ at an
arbitrary input state $z_i$ equals the matrix chain product `subchainMatrix` of the elemental
Jacobian matrices $F'_\nu(z_\nu)$ along `primalState F i z_i`. -/
theorem jacobianMatrix_subchainMap {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    {i j : ℕ} (hij : i ≤ j) (z_i : EuclideanSpace ℝ (Fin (d i)))
    (hdiff : ∀ (ν : ℕ) (hν : ν ∈ Finset.Icc i j),
      DifferentiableAt ℝ (F ν) (primalState F i z_i ν (Finset.mem_Icc.mp hν).1)) :
    jacobianMatrix (subchainMap F i j hij) z_i =
      subchainMatrix
        (fun ν ↦ if h : i ≤ ν then jacobianMatrix (F ν) (primalState F i z_i ν h) else 0)
        i j hij := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [subchainMap_self, subchainMatrix_self]
    simp only [le_refl, ↓reduceDIte, primalState_self]
  | succ j hij' ih =>
    have hdiff_sub : ∀ (ν : ℕ) (hν : ν ∈ Finset.Icc i j),
        DifferentiableAt ℝ (F ν) (primalState F i z_i ν (Finset.mem_Icc.mp hν).1) :=
      fun ν hν ↦ hdiff ν (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hν).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hν).2⟩)
    have hdiff_j1 : DifferentiableAt ℝ (F (j + 1)) (subchainMap F i j hij' z_i) := by
      rw [subchainMap_primalState]
      exact hdiff (j + 1) (Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le hij', le_refl (j + 1)⟩)
    rw [subchainMap_succ F hij',
      jacobianMatrix_comp hdiff_j1 (differentiableAt_subchainMap F hij' z_i hdiff_sub),
      subchainMap_primalState, ih hdiff_sub, subchainMatrix_succ _ hij']
    simp only [Nat.le_succ_of_le hij', ↓reduceDIte]

/-- Specialization of `jacobianMatrix_subchainMap` along a global trajectory starting at $z_0$. -/
theorem jacobianMatrix_subchainMap_primalTrajectory {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (z₀ : EuclideanSpace ℝ (Fin (d 0))) {i j : ℕ} (hij : i ≤ j)
    (hdiff : ∀ ν ∈ Finset.Icc i j, DifferentiableAt ℝ (F ν) (primalTrajectory F z₀ ν)) :
    jacobianMatrix (subchainMap F i j hij) (primalTrajectory F z₀ i) =
      subchainMatrix (fun ν ↦ jacobianMatrix (F ν) (primalTrajectory F z₀ ν)) i j hij := by
  have hdiff' : ∀ (ν : ℕ) (hν : ν ∈ Finset.Icc i j),
      DifferentiableAt ℝ (F ν)
        (primalState F i (primalTrajectory F z₀ i) ν (Finset.mem_Icc.mp hν).1) := by
    intro ν hν
    rw [primalState_primalTrajectory]
    exact hdiff ν hν
  rw [jacobianMatrix_subchainMap F hij (primalTrajectory F z₀ i) hdiff']
  refine subchainMatrix_congr hij fun ν hν ↦ ?_
  simp [(Finset.mem_Icc.mp hν).1, primalState_primalTrajectory]

/-! ### 2. Figure 1: Concrete DAG, Edge Derivatives & Single Assignment Example -/

/-- The 4-vertex DAG on vertices $v_0, v_1, v_2, v_3$ with
directed edges $0 \to 2$, $1 \to 2$, and $2 \to 3$. -/
@[expose] def fig1Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

theorem fig1Digraph_def :
    fig1Digraph = ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)⟩ := by
  rfl

@[simp] theorem fig1Digraph_adj (u v : Fin 4) :
    fig1Digraph.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by rfl

/-- The Figure 1 computational graph `fig1Digraph` is directed acyclic (`IsAcyclic`). -/
theorem fig1Digraph_isAcyclic : fig1Digraph.IsAcyclic := by
  refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 4), fun u v huv ↦ ?_⟩
  rw [fig1Digraph_adj] at huv
  revert u v huv
  decide

/-- Input vertices `0` and `1` are sources and output vertex `3` is a sink in `fig1Digraph`. -/
theorem fig1Digraph_sources_and_sink :
    fig1Digraph.IsSource 0 ∧ fig1Digraph.IsSource 1 ∧ fig1Digraph.IsSink 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Digraph.isSource_iff, Digraph.isSink_iff, fig1Digraph_adj] <;>
    decide

/-- `fig1Digraph` has exactly $3$ directed edges ($0 \to 2$, $1 \to 2$, $2 \to 3$). -/
theorem fig1Digraph_arcCount : fig1Digraph.arcCount = 3 := by
  rw [@Digraph.arcCount_eq_card_filter (Fin 4) inferInstance fig1Digraph
    (fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3))))]
  decide

/-- Vertex $v_2$ ($F_1$) has in-degree $2$ in `fig1Digraph`. -/
theorem fig1Digraph_inDegree_two : fig1Digraph.inDegree 2 = 2 := by
  rw [@Digraph.inDegree_eq_card_filter (Fin 4) inferInstance fig1Digraph
    (fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3))))]
  decide

/-- Vertex $v_3$ ($F_2$) has in-degree $1$ in `fig1Digraph`. -/
theorem fig1Digraph_inDegree_three : fig1Digraph.inDegree 3 = 1 := by
  rw [@Digraph.inDegree_eq_card_filter (Fin 4) inferInstance fig1Digraph
    (fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3))))]
  decide

/-- The total DAG edge count of `fig1Digraph` decomposes as the sum of the in-degrees of $v_2$
($F_1$) and $v_3$ ($F_2$), matching `subchainEdges`. -/
theorem fig1Digraph_arcCount_eq_inDegrees :
    fig1Digraph.arcCount = fig1Digraph.inDegree 2 + fig1Digraph.inDegree 3 := by
  rw [fig1Digraph_arcCount, fig1Digraph_inDegree_two, fig1Digraph_inDegree_three]

/-- Cumulative sub-chain edge count of `fig1Digraph`'s two modules equals `fig1Digraph.arcCount`.
-/
theorem fig1Digraph_subchainEdges :
    subchainEdges
      (fun k ↦ if k = 1 then fig1Digraph.inDegree 2
        else if k = 2 then fig1Digraph.inDegree 3 else 0) 1 2 = fig1Digraph.arcCount := by
  rw [← subchainEdges_split _ (le_refl 1) (by decide : 1 < 2),
    subchainEdges_self, subchainEdges_self]
  simp [fig1Digraph_arcCount_eq_inDegrees]

/-- The concrete primal function $f(x_0, x_1) = \sin(x_0 \cdot x_1)$ from Figure 1. Note:
`figures/simple_example.tex:25` writes `z = v_4` as a benign
figure typo for the output vertex `v_3`. -/
noncomputable def fig1Primal (x₀ x₁ : ℝ) : ℝ := Real.sin (x₀ * x₁)

theorem fig1Primal_def (x₀ x₁ : ℝ) : fig1Primal x₀ x₁ = Real.sin (x₀ * x₁) := by rfl

/-- First elemental module $v_2 = F_1(x_0, x_1) = x_0 \cdot x_1$ in Figure 1. -/
def fig1Module1 (x₀ x₁ : ℝ) : ℝ := x₀ * x₁

theorem fig1Module1_def (x₀ x₁ : ℝ) : fig1Module1 x₀ x₁ = x₀ * x₁ := by rfl

/-- Second elemental module $v_3 = F_2(v_2) = \sin(v_2)$ in Figure 1. -/
noncomputable def fig1Module2 (v₂ : ℝ) : ℝ := Real.sin v₂

theorem fig1Module2_def (v₂ : ℝ) : fig1Module2 v₂ = Real.sin v₂ := by rfl

/-- Decomposition of the Figure 1 primal function into $F_2 \circ F_1$. -/
theorem fig1Primal_eq_comp (x₀ x₁ : ℝ) :
    fig1Primal x₀ x₁ = fig1Module2 (fig1Module1 x₀ x₁) := by rfl

/-- Local edge-derivative labels on `fig1Digraph`: `x₁` on `(0, 2)`, `x₀` on `(1, 2)`, and
`Real.cos (x₀ * x₁)` on `(2, 3)` (and `0` on non-edges). -/
noncomputable def fig1EdgeDeriv (x₀ x₁ : ℝ) (u v : Fin 4) : ℝ :=
  if u = 0 ∧ v = 2 then x₁
  else if u = 1 ∧ v = 2 then x₀
  else if u = 2 ∧ v = 3 then Real.cos (x₀ * x₁)
  else 0

theorem fig1EdgeDeriv_def (x₀ x₁ : ℝ) (u v : Fin 4) :
    fig1EdgeDeriv x₀ x₁ u v =
      if u = 0 ∧ v = 2 then x₁
      else if u = 1 ∧ v = 2 then x₀
      else if u = 2 ∧ v = 3 then Real.cos (x₀ * x₁)
      else 0 := by rfl

@[simp] theorem fig1EdgeDeriv_zero_two (x₀ x₁ : ℝ) : fig1EdgeDeriv x₀ x₁ 0 2 = x₁ := by
  simp [fig1EdgeDeriv_def]
@[simp] theorem fig1EdgeDeriv_one_two (x₀ x₁ : ℝ) : fig1EdgeDeriv x₀ x₁ 1 2 = x₀ := by
  simp [fig1EdgeDeriv_def]
@[simp] theorem fig1EdgeDeriv_two_three (x₀ x₁ : ℝ) :
    fig1EdgeDeriv x₀ x₁ 2 3 = Real.cos (x₀ * x₁) := by simp [fig1EdgeDeriv_def]

theorem fig1EdgeDeriv_eq_zero_of_not_adj {x₀ x₁ : ℝ} {u v : Fin 4} (h : ¬ fig1Digraph.Adj u v) :
    fig1EdgeDeriv x₀ x₁ u v = 0 := by
  rw [fig1Digraph_adj] at h; rw [fig1EdgeDeriv_def]
  split_ifs with h02 h12 h23
  exacts [(h (.inl h02)).elim, (h (.inr (.inl h12))).elim, (h (.inr (.inr h23))).elim, rfl]

/-- The $1 \times 2$ local Jacobian matrix $\begin{pmatrix} x_1 & x_0 \end{pmatrix}$ of $F_1$
at $(x_0, x_1)$ in Figure 1. -/
def fig1Jacobian1 (x₀ x₁ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then x₁ else x₀

theorem fig1Jacobian1_def (x₀ x₁ : ℝ) :
    fig1Jacobian1 x₀ x₁ = Matrix.of fun _ j ↦ if j = 0 then x₁ else x₀ := by rfl

@[simp] theorem fig1Jacobian1_apply_zero (x₀ x₁ : ℝ) : fig1Jacobian1 x₀ x₁ 0 0 = x₁ := by rfl
@[simp] theorem fig1Jacobian1_apply_one (x₀ x₁ : ℝ) : fig1Jacobian1 x₀ x₁ 0 1 = x₀ := by rfl

/-- Each entry $(0, j)$ of `fig1Jacobian1` matches the incoming edge derivative on `(j, 2)` in
`fig1Digraph`. -/
theorem fig1Jacobian1_eq_fig1EdgeDeriv (x₀ x₁ : ℝ) (j : Fin 2) :
    fig1Jacobian1 x₀ x₁ 0 j = fig1EdgeDeriv x₀ x₁ (j.castAdd 2) 2 := by fin_cases j <;> simp

/-- The $1 \times 1$ local Jacobian matrix $\begin{pmatrix} \cos(v_2) \end{pmatrix}$ of $F_2$
at $v_2$ in Figure 1. -/
noncomputable def fig1Jacobian2 (v₂ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.cos v₂

theorem fig1Jacobian2_def (v₂ : ℝ) :
    fig1Jacobian2 v₂ = Matrix.of fun _ _ ↦ Real.cos v₂ := by rfl

@[simp] theorem fig1Jacobian2_apply (v₂ : ℝ) : fig1Jacobian2 v₂ 0 0 = Real.cos v₂ := by rfl

/-- Entry $(0, 0)$ of `fig1Jacobian2` at $v_2 = F_1(x_0, x_1)$ matches `fig1EdgeDeriv` on
`(2, 3)`. -/
theorem fig1Jacobian2_eq_fig1EdgeDeriv (x₀ x₁ : ℝ) :
    fig1Jacobian2 (fig1Module1 x₀ x₁) 0 0 = fig1EdgeDeriv x₀ x₁ 2 3 := by simp [fig1Module1_def]

/-- Entry $(0, 0)$ of $F'_2(F_1(x_0, x_1)) \cdot F'_1(x_0, x_1)$ equals
$\cos(x_0 \cdot x_1) \cdot x_1$. -/
@[simp] theorem fig1Jacobian_chain_mul_zero (x₀ x₁ : ℝ) :
    (fig1Jacobian2 (fig1Module1 x₀ x₁) * fig1Jacobian1 x₀ x₁) 0 0 = Real.cos (x₀ * x₁) * x₁ := by
  simp [Matrix.mul_apply, fig1Module1_def]

/-- Entry $(0, 1)$ of $F'_2(F_1(x_0, x_1)) \cdot F'_1(x_0, x_1)$ equals
$\cos(x_0 \cdot x_1) \cdot x_0$. -/
@[simp] theorem fig1Jacobian_chain_mul_one (x₀ x₁ : ℝ) :
    (fig1Jacobian2 (fig1Module1 x₀ x₁) * fig1Jacobian1 x₀ x₁) 0 1 = Real.cos (x₀ * x₁) * x₀ := by
  simp [Matrix.mul_apply, fig1Module1_def]

/-- Each entry $(0, j)$ of the Figure 1 matrix chain product equals the sum over intermediate
vertices $w \in \mathrm{Fin}\;4$ of products of `fig1EdgeDeriv` along paths
`j.castAdd 2 → w → 3`. -/
theorem fig1Jacobian_chain_eq_edgeDeriv_sum (x₀ x₁ : ℝ) (j : Fin 2) :
    (fig1Jacobian2 (fig1Module1 x₀ x₁) * fig1Jacobian1 x₀ x₁) 0 j =
      ∑ w : Fin 4, fig1EdgeDeriv x₀ x₁ w 3 * fig1EdgeDeriv x₀ x₁ (j.castAdd 2) w := by
  fin_cases j <;> simp [fig1EdgeDeriv_def]

/-- The partial derivative $\frac{\partial F_1}{\partial x_0}(x_0, x_1)$ equals entry $(0, 0)$
of `fig1Jacobian1`. -/
theorem fig1Module1_hasDerivAt_fst (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ fig1Module1 t x₁) (fig1Jacobian1 x₀ x₁ 0 0) x₀ := by
  simpa [fig1Module1_def] using (hasDerivAt_id x₀).mul_const x₁

/-- The partial derivative $\frac{\partial F_1}{\partial x_1}(x_0, x_1)$ equals entry $(0, 1)$
of `fig1Jacobian1`. -/
theorem fig1Module1_hasDerivAt_snd (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ fig1Module1 x₀ t) (fig1Jacobian1 x₀ x₁ 0 1) x₁ := by
  simpa [fig1Module1_def] using (hasDerivAt_id x₁).const_mul x₀

/-- The derivative $F'_2(v_2) = \cos(v_2)$ equals entry $(0, 0)$ of `fig1Jacobian2`. -/
theorem fig1Module2_hasDerivAt (v₂ : ℝ) :
    HasDerivAt fig1Module2 (fig1Jacobian2 v₂ 0 0) v₂ := by
  rw [fig1Jacobian2_apply]; exact Real.hasDerivAt_sin v₂

/-- The partial derivative $\frac{\partial f}{\partial x_0}(x_0, x_1)$ equals entry $(0, 0)$
of $F'_2(F_1(x_0, x_1)) \cdot F'_1(x_0, x_1)$. -/
theorem fig1Primal_hasDerivAt_fst (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ fig1Primal t x₁)
      ((fig1Jacobian2 (fig1Module1 x₀ x₁) * fig1Jacobian1 x₀ x₁) 0 0) x₀ := by
  rw [fig1Jacobian_chain_mul_zero]
  exact HasDerivAt.comp x₀ (fig1Module2_hasDerivAt (fig1Module1 x₀ x₁))
    (fig1Module1_hasDerivAt_fst x₀ x₁)

/-- The partial derivative $\frac{\partial f}{\partial x_1}(x_0, x_1)$ equals entry $(0, 1)$
of $F'_2(F_1(x_0, x_1)) \cdot F'_1(x_0, x_1)$. -/
theorem fig1Primal_hasDerivAt_snd (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ fig1Primal x₀ t)
      ((fig1Jacobian2 (fig1Module1 x₀ x₁) * fig1Jacobian1 x₀ x₁) 0 1) x₁ := by
  rw [fig1Jacobian_chain_mul_one]
  exact HasDerivAt.comp x₁ (fig1Module2_hasDerivAt (fig1Module1 x₀ x₁))
    (fig1Module1_hasDerivAt_snd x₀ x₁)

/-! ### 3. Section 1.1 & 1.2: Algorithmic Differentiation (AD) Modes -/

/-- **Vector tangent mode** evaluation $\dot{Z}_i = F'_i \cdot \dot{Z}_{i-1} \in
\mathbb{R}^{m_i \times \dot{n}}$ (Eqs. (1.2)–(1.3), `\label{eqn:vt}` and `\label{eqn:vt_mf}`). -/
def vectorTangentMode {m_i n_i n_dot : ℕ}
    (J : Matrix (Fin m_i) (Fin n_i) ℝ) (Z_dot : Matrix (Fin n_i) (Fin n_dot) ℝ) :
    Matrix (Fin m_i) (Fin n_dot) ℝ :=
  J * Z_dot

theorem vectorTangentMode_def {m_i n_i n_dot : ℕ}
    (J : Matrix (Fin m_i) (Fin n_i) ℝ) (Z_dot : Matrix (Fin n_i) (Fin n_dot) ℝ) :
    vectorTangentMode J Z_dot = J * Z_dot := by rfl

/-- Seeding vector tangent mode with $I_{n_i}$ accumulates $F'_i = \dot{F}_i \cdot I_{n_i}$. -/
@[simp] theorem vectorTangentMode_one {m_i n_i : ℕ} (J : Matrix (Fin m_i) (Fin n_i) ℝ) :
    vectorTangentMode J (1 : Matrix (Fin n_i) (Fin n_i) ℝ) = J :=
  Matrix.mul_one J

/-- **Vector adjoint mode** evaluation $\bar{Z}_{i-1} = \bar{Z}_i \cdot F'_i \in
\mathbb{R}^{\bar{m} \times n_i}$ (Eqs. (1.4)–(1.5), `\label{eqn:va}` and `\label{eqn:va_mf}`). -/
def vectorAdjointMode {m_bar m_i n_i : ℕ}
    (Z_bar : Matrix (Fin m_bar) (Fin m_i) ℝ) (J : Matrix (Fin m_i) (Fin n_i) ℝ) :
    Matrix (Fin m_bar) (Fin n_i) ℝ :=
  Z_bar * J

theorem vectorAdjointMode_def {m_bar m_i n_i : ℕ}
    (Z_bar : Matrix (Fin m_bar) (Fin m_i) ℝ) (J : Matrix (Fin m_i) (Fin n_i) ℝ) :
    vectorAdjointMode Z_bar J = Z_bar * J := by rfl

/-- Seeding vector adjoint mode with $I_{m_i}$ accumulates $F'_i = I_{m_i} \cdot \bar{F}_i$. -/
@[simp] theorem vectorAdjointMode_one {m_i n_i : ℕ} (J : Matrix (Fin m_i) (Fin n_i) ℝ) :
    vectorAdjointMode (1 : Matrix (Fin m_i) (Fin m_i) ℝ) J = J :=
  Matrix.one_mul J

/-- Equivalence of identity-seeded vector tangent accumulation and identity-seeded vector adjoint
accumulation (Eq. (1.6): $\dot{F}_i \cdot I_{n_i} = I_{m_i} \cdot \bar{F}_i = F'_i$). -/
theorem vectorTangentMode_one_eq_vectorAdjointMode_one {m_i n_i : ℕ}
    (J : Matrix (Fin m_i) (Fin n_i) ℝ) :
    vectorTangentMode J (1 : Matrix (Fin n_i) (Fin n_i) ℝ) =
      vectorAdjointMode (1 : Matrix (Fin m_i) (Fin m_i) ℝ) J := by simp

/-- Scalar FMA cost $\dot{n}_i \cdot |E_i|$ of matrix-free vector tangent propagation
(Section 1.2, line 78). -/
def tangentPropagationCost (n_dot E_i : ℕ) : ℕ := n_dot * E_i

theorem tangentPropagationCost_def (n_dot E_i : ℕ) :
    tangentPropagationCost n_dot E_i = n_dot * E_i := by rfl

/-- Scalar FMA cost $\bar{m}_i \cdot |E_i|$ of matrix-free vector adjoint propagation
(Section 1.2, line 78). -/
def adjointPropagationCost (m_bar E_i : ℕ) : ℕ := m_bar * E_i

theorem adjointPropagationCost_def (m_bar E_i : ℕ) :
    adjointPropagationCost m_bar E_i = m_bar * E_i := by rfl

/-! ### 4. Section 1.3: Elimination Tree Matrix Semantics & Length-6 Example -/

/-- Matrix evaluation semantics of an `ElimTree i j` on elemental Jacobians `F'`, implementing
Eqs. (1.6)–(1.9) via `vectorTangentMode`, `vectorAdjointMode`, and matrix multiplication. -/
def ElimTree.evalMatrix {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ) :
    {i j : ℕ} → ElimTree i j → Matrix (Fin (d (j + 1))) (Fin (d i)) ℝ
  | _, _, .accTan i => vectorTangentMode (F' i) 1
  | _, _, .accAdj i => vectorAdjointMode 1 (F' i)
  | _, j, .eliTan k _ hkj right =>
      vectorTangentMode (subchainMatrix F' (k + 1) j (Nat.succ_le_of_lt hkj))
        (right.evalMatrix F')
  | i, _, .eliAdj k hik _ left =>
      vectorAdjointMode (left.evalMatrix F') (subchainMatrix F' i k hik)
  | _, _, .eliMul _ _ _ left right => left.evalMatrix F' * right.evalMatrix F'

theorem ElimTree.evalMatrix_accTan {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ) (i : ℕ) :
    (ElimTree.accTan i).evalMatrix F' = vectorTangentMode (F' i) 1 := by rfl

theorem ElimTree.evalMatrix_accAdj {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ) (i : ℕ) :
    (ElimTree.accAdj i).evalMatrix F' = vectorAdjointMode 1 (F' i) := by rfl

theorem ElimTree.evalMatrix_eliTan {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ)
    {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j) (right : ElimTree i k) :
    (ElimTree.eliTan k hik hkj right).evalMatrix F' =
      vectorTangentMode (subchainMatrix F' (k + 1) j (Nat.succ_le_of_lt hkj))
        (right.evalMatrix F') := by rfl

theorem ElimTree.evalMatrix_eliAdj {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ)
    {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j) (left : ElimTree (k + 1) j) :
    (ElimTree.eliAdj k hik hkj left).evalMatrix F' =
      vectorAdjointMode (left.evalMatrix F') (subchainMatrix F' i k hik) := by rfl

theorem ElimTree.evalMatrix_eliMul {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ)
    {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k) :
    (ElimTree.eliMul k hik hkj left right).evalMatrix F' =
      left.evalMatrix F' * right.evalMatrix F' := by rfl

/-- **Fundamental Matrix Semantics Correctness Theorem** (Section 1.3, Eqs. (1.6)–(1.9)):
every valid elimination tree `T : ElimTree i j` evaluates to `subchainMatrix F' i j T.le`. -/
@[simp] theorem ElimTree.evalMatrix_eq_subchainMatrix {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ)
    {i j : ℕ} (T : ElimTree i j) :
    T.evalMatrix F' = subchainMatrix F' i j T.le := by
  induction T with
  | accTan i => rw [ElimTree.evalMatrix_accTan, vectorTangentMode_one, subchainMatrix_self]
  | accAdj i => rw [ElimTree.evalMatrix_accAdj, vectorAdjointMode_one, subchainMatrix_self]
  | eliTan k hik hkj _ ih =>
    rw [ElimTree.evalMatrix_eliTan, vectorTangentMode_def, ih]
    exact subchainMatrix_split F' hik hkj
  | eliAdj k hik hkj _ ih =>
    rw [ElimTree.evalMatrix_eliAdj, vectorAdjointMode_def, ih]
    exact subchainMatrix_split F' hik hkj
  | eliMul k hik hkj _ _ ihL ihR =>
    rw [ElimTree.evalMatrix_eliMul, ihL, ihR]
    exact subchainMatrix_split F' hik hkj

/-- **Bracketing Invariance Theorem**: any two elimination sequences `T₁ T₂ : ElimTree i j`
over the same sub-chain $[i, j]$ evaluate to the exact same Jacobian matrix. -/
theorem ElimTree.evalMatrix_eq {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ)
    {i j : ℕ} (T₁ T₂ : ElimTree i j) : T₁.evalMatrix F' = T₂.evalMatrix F' := by simp

/-- The 6-step elimination sequence for a Jacobian chain of length 6 from Section 1.3
(lines 120–127): `ACC TAN (4 5)`, `ELI TAN (4 5 6)`, `ACC ADJ (3 4)`, `ELI ADJ (1 3 4)`,
`ELI MUL (1 4 6)`, `ELI ADJ (0 1 6)`. -/
@[expose] def exampleSeqLength6 : ElimTree 1 6 :=
  .eliAdj 1 (le_refl 1) (by decide)
    (.eliMul 4 (by decide) (by decide)
      (.eliTan 5 (le_refl 5) (by decide) (.accTan 5))
      (.eliAdj 3 (by decide) (by decide) (.accAdj 4)))

theorem exampleSeqLength6_def :
    exampleSeqLength6 =
      .eliAdj 1 (le_refl 1) (by decide)
        (.eliMul 4 (by decide) (by decide)
          (.eliTan 5 (le_refl 5) (by decide) (.accTan 5))
          (.eliAdj 3 (by decide) (by decide) (.accAdj 4))) := rfl

@[simp] theorem exampleSeqLength6_numSteps : exampleSeqLength6.numSteps = 6 := rfl
@[simp] theorem exampleSeqLength6_numAccumulations : exampleSeqLength6.numAccumulations = 2 := rfl

/-- The post-order linearization of `exampleSeqLength6` matches Section 1.3 (lines 120–127). -/
theorem exampleSeqLength6_toSteps :
    exampleSeqLength6.toSteps =
      [.accTan 5, .eliTan 5 5 6, .accAdj 4, .eliAdj 2 3 4, .eliMul 2 4 6, .eliAdj 1 1 6] := by
  simp [exampleSeqLength6_def]

/-- Evaluating `exampleSeqLength6` produces the full length-6 chain product $F'_{6, 1}$. -/
theorem exampleSeqLength6_evalMatrix {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ) :
    exampleSeqLength6.evalMatrix F' = subchainMatrix F' 1 6 (by decide) :=
  ElimTree.evalMatrix_eq_subchainMatrix F' exampleSeqLength6

/-- Explicit expanded bracketing formula for `exampleSeqLength6` (Section 1.3, lines 129–131). -/
theorem exampleSeqLength6_evalMatrix_expanded {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ) :
    exampleSeqLength6.evalMatrix F' =
      vectorAdjointMode
        (vectorTangentMode (F' 6)
            (vectorTangentMode (F' 5) (1 : Matrix (Fin (d 5)) (Fin (d 5)) ℝ)) *
          vectorAdjointMode (vectorAdjointMode (1 : Matrix (Fin (d 5)) (Fin (d 5)) ℝ) (F' 4))
            (F' 3 * F' 2))
        (F' 1) := by
  rw [exampleSeqLength6_def,
    ElimTree.evalMatrix_eliAdj, ElimTree.evalMatrix_eliMul,
    ElimTree.evalMatrix_eliTan, ElimTree.evalMatrix_accTan,
    ElimTree.evalMatrix_eliAdj, ElimTree.evalMatrix_accAdj,
    subchainMatrix_self F' 6,
    subchainMatrix_succ F' (le_refl 2), subchainMatrix_self F' 2,
    subchainMatrix_self F' 1]

/-- Explicit symbolic sequential FMA cost of `exampleSeqLength6`. -/
theorem exampleSeqLength6_seqCost (n m E : ℕ → ℕ) :
    exampleSeqLength6.seqCost n m E =
      (E 5 * n 5 + n 5 * E 6) + (E 4 * m 4 + m 4 * (E 2 + E 3)) +
        m 6 * m 4 * n 2 + m 6 * E 1 := by
  rw [exampleSeqLength6_def,
    ElimTree.seqCost_eliAdj, ElimTree.seqCost_eliMul,
    ElimTree.seqCost_eliTan, ElimTree.seqCost_accTan,
    ElimTree.seqCost_eliAdj, ElimTree.seqCost_accAdj,
    subchainEdges_self E 6,
    ← subchainEdges_split E (le_refl 2) (by decide : 2 < 3),
    subchainEdges_self E 2, subchainEdges_self E 3,
    subchainEdges_self E 1]

end Papers.arxiv_2505_06056
