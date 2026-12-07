module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Henzinger, Konstantin Kueffner,
   Emily Yu, "Formal Verification of Neural Certificates Done Dynamically", arXiv:2507.11987,
   https://arxiv.org/abs/2507.11987. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.InformationTheory.Hamming
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2507_11987.ControlBarrier
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Combination

/-!
# ReLU Neural Networks, Activation Cubes, and ReLU Control Barrier Functions

Formalization of Section 2 (Preliminaries, lines 174–231) and the ReLU activation-pattern
geometry of Section 4 (`main.tex:441, 535-537, 633-634`) of Henzinger, Kueffner, and Yu,
*Formal Verification of Neural Certificates Done Dynamically* (`arXiv:2507.11987`).

## Main definitions

* `Papers.arxiv_2507_11987.reluMLPSpec`: ReLU multilayer perceptron specification built on
  `TauCeti.Neuromanifold.MLPSpec` and `TauCeti.Neuromanifold.reluActivation`.
* `Papers.arxiv_2507_11987.NeuronIndex` and `Papers.arxiv_2507_11987.ActivationPattern`:
  hidden neuron indices $(i, j)$ and Boolean activation patterns $\mathcal{A} = (A_1, \dots, A_L)$.
* `Papers.arxiv_2507_11987.maskedWeight`, `Papers.arxiv_2507_11987.maskedBias`,
  `Papers.arxiv_2507_11987.effectiveWeight`, `Papers.arxiv_2507_11987.effectiveBias`:
  masked weights $\overline{W}_{ij}(\mathcal{A})$ and biases $\overline{r}_{ij}(\mathcal{A})$
  (`main.tex:186-214`).
* `Papers.arxiv_2507_11987.closedCube`, `Papers.arxiv_2507_11987.partitionCube`, and
  `Papers.arxiv_2507_11987.hammingNeighbors`: activation regions (cubes) and 1-bit Hamming
  neighborhoods built on `PaperLib`'s `SimpleGraph.indexedHypercubeGraph`.
* `Papers.arxiv_2507_11987.IsReLUControlBarrierFunction`: Definition 2 (`def:relu`,
  `main.tex:216-227`) and local per-cube verification predicate `IsLocalReLUCBFOnCube`.

## Main results

* `Papers.arxiv_2507_11987.realize_eq_effective_of_mem_closedCube`: on each activation cube
  $\mathcal{X}(\mathcal{A})$, the ReLU network agrees with the affine map
  $\overline{W}(\mathcal{A}) x + \overline{r}(\mathcal{A})$.
* `Papers.arxiv_2507_11987.convex_closedCube` and
  `Papers.arxiv_2507_11987.pairwise_disjoint_partitionCube`: ReLU networks partition the input
  space into finitely many convex polyhedral activation cubes.
* `Papers.arxiv_2507_11987.continuous_reluBarrier`: every ReLU-based barrier function is
  continuous.
* `Papers.arxiv_2507_11987.reluBarrier_hasDerivWithinAt_of_strict_boundary`: right-directional
  derivative soundness justifying the boundary conditions of Definition 2.
-/

public section

namespace Papers.arxiv_2507_11987

open Matrix Set Filter
open scoped Topology

/-- Scalar ReLU activation $\sigma(t) = \max(0, t)$ (`main.tex:176-181`). -/
def reluScalar (t : ℝ) : ℝ :=
  max 0 t

/-- Characterization of `reluScalar` as $\max(0, t)$. -/
theorem reluScalar_eq_max (t : ℝ) : reluScalar t = max 0 t := by
  rfl

/-- Scalar ReLU equals $t$ when $t \ge 0$. -/
@[simp]
theorem reluScalar_of_nonneg {t : ℝ} (ht : 0 ≤ t) : reluScalar t = t :=
  max_eq_right ht

/-- Scalar ReLU equals $0$ when $t \le 0$. -/
@[simp]
theorem reluScalar_of_nonpos {t : ℝ} (ht : t ≤ 0) : reluScalar t = 0 :=
  max_eq_left ht

/-- Scalar ReLU is continuous. -/
@[fun_prop]
theorem continuous_reluScalar : Continuous reluScalar :=
  continuous_const.max continuous_id

/-- Coordinatewise `TauCeti.Neuromanifold.reluActivation` applies `reluScalar` coordinatewise. -/
theorem reluActivation_apply_eq_reluScalar {ι : Type*} (x : ι → ℝ) (i : ι) :
    TauCeti.Neuromanifold.reluActivation () x i = reluScalar (x i) :=
  TauCeti.Neuromanifold.reluActivation_apply () x i

/-- Feed-forward ReLU MLP specification with $L$ hidden ReLU layers and an affine output layer,
built on `TauCeti.Neuromanifold.MLPSpec`. -/
abbrev reluMLPSpec (L : ℕ) (width : Fin (L + 2) → ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1) :=
  ⟨width, fun _ ↦ reluScalar⟩

/-- Index of a hidden neuron $(i, j)$ in a ReLU network with $L$ hidden layers
(`main.tex:182`). -/
abbrev NeuronIndex (L : ℕ) (width : Fin (L + 2) → ℕ) : Type :=
  Σ i : Fin L, Fin (width i.castSucc.succ)

/-- A neuron activation pattern $\mathcal{A} = (A_1, \dots, A_L)$ represented as a Boolean vector
over all hidden neurons (`main.tex:182, 535`). -/
abbrev ActivationPattern (L : ℕ) (width : Fin (L + 2) → ℕ) : Type :=
  NeuronIndex L width → Bool

/-- The 1-bit Hamming adjacency graph on activation patterns, directly reusing
`SimpleGraph.indexedHypercubeGraph` from `PaperLib`. -/
abbrev activationGraph (L : ℕ) (width : Fin (L + 2) → ℕ) :
    SimpleGraph (ActivationPattern L width) :=
  SimpleGraph.indexedHypercubeGraph (NeuronIndex L width)

/-- The finite set of 1-bit Hamming neighbors of an activation pattern $\mathcal{A}$
(`main.tex:607, 633`). -/
def hammingNeighbors {L : ℕ} {width : Fin (L + 2) → ℕ}
    (A : ActivationPattern L width) : Finset (ActivationPattern L width) :=
  Finset.univ.image fun p : NeuronIndex L width ↦ Function.update A p (!A p)

/-- Membership in `hammingNeighbors A` is equivalent to adjacency in `activationGraph`. -/
theorem mem_hammingNeighbors_iff_adj {L : ℕ} {width : Fin (L + 2) → ℕ}
    {A A' : ActivationPattern L width} :
    A' ∈ hammingNeighbors A ↔ (activationGraph L width).Adj A A' := by
  rw [hammingNeighbors, Finset.mem_image,
    SimpleGraph.indexedHypercubeGraph_adj_iff_exists_update_not]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, Finset.mem_univ p, rfl⟩

/-- Membership in `hammingNeighbors A` is equivalent to Hamming distance $1$. -/
theorem mem_hammingNeighbors_iff_hammingDist_eq_one {L : ℕ} {width : Fin (L + 2) → ℕ}
    {A A' : ActivationPattern L width} :
    A' ∈ hammingNeighbors A ↔ hammingDist A A' = 1 := by
  rw [mem_hammingNeighbors_iff_adj, activationGraph,
    SimpleGraph.indexedHypercubeGraph_eq_hammingGraph,
    SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one]

/-- The 1-bit Hamming neighborhood relation is symmetric. -/
theorem mem_hammingNeighbors_comm {L : ℕ} {width : Fin (L + 2) → ℕ}
    {A A' : ActivationPattern L width} :
    A' ∈ hammingNeighbors A ↔ A ∈ hammingNeighbors A' := by
  rw [mem_hammingNeighbors_iff_adj, mem_hammingNeighbors_iff_adj, SimpleGraph.adj_comm]

/-- Every activation pattern has exactly as many 1-bit Hamming neighbors as hidden neurons. -/
theorem card_hammingNeighbors {L : ℕ} {width : Fin (L + 2) → ℕ}
    (A : ActivationPattern L width) :
    (hammingNeighbors A).card = Fintype.card (NeuronIndex L width) := by
  rw [hammingNeighbors, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro p q hpq
    by_contra hne
    have h1 : Function.update A p (!A p) p = Function.update A q (!A q) p := congrFun hpq p
    rw [Function.update_self, Function.update_of_ne hne] at h1
    cases hAp : A p <;> simp [hAp] at h1

section PreActivationAndLinearization

variable {L : ℕ} {width : Fin (L + 2) → ℕ}

/-- Pre-activation value $z_i^j(x)$ at hidden neuron `p = ⟨i, j⟩` (`main.tex:182`). -/
def preActivation (θ : (reluMLPSpec L width).Parameters) (x : Fin (width 0) → ℝ)
    (p : NeuronIndex L width) : ℝ :=
  ((θ p.1.castSucc).1 *ᵥ (reluMLPSpec L width).evalPrefix θ x p.1.castSucc.castSucc) p.2 +
    (θ p.1.castSucc).2 p.2

/-- Formula for `preActivation` at hidden neuron `p = ⟨i, j⟩`. -/
theorem preActivation_eq (θ : (reluMLPSpec L width).Parameters) (x : Fin (width 0) → ℝ)
    (p : NeuronIndex L width) :
    preActivation θ x p =
      ((θ p.1.castSucc).1 *ᵥ (reluMLPSpec L width).evalPrefix θ x p.1.castSucc.castSucc) p.2 +
        (θ p.1.castSucc).2 p.2 := by
  rfl

/-- Hidden-layer prefix evaluation equals `reluScalar` applied to `preActivation`. -/
theorem evalPrefix_hidden_apply (θ : (reluMLPSpec L width).Parameters) (x : Fin (width 0) → ℝ)
    (i : Fin L) (j : Fin (width i.castSucc.succ)) :
    (reluMLPSpec L width).evalPrefix θ x i.castSucc.succ j =
      reluScalar (preActivation θ x ⟨i, j⟩) := by
  rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
  simp [reluMLPSpec, preActivation]

/-- The set of active neurons ($z_i^j(x) > 0$) at input $x$ (`main.tex:182`). -/
def activeNeurons (θ : (reluMLPSpec L width).Parameters) (x : Fin (width 0) → ℝ) :
    Set (NeuronIndex L width) :=
  {p | 0 < preActivation θ x p}

/-- The set of unstable neurons $\mathcal{T}(x) = \{(i, j) \mid z_i^j(x) = 0\}$ at input $x$
(`main.tex:182`). -/
def unstableNeurons (θ : (reluMLPSpec L width).Parameters) (x : Fin (width 0) → ℝ) :
    Set (NeuronIndex L width) :=
  {p | preActivation θ x p = 0}

/-- Membership characterization for `unstableNeurons`. -/
theorem mem_unstableNeurons_iff (θ : (reluMLPSpec L width).Parameters)
    (x : Fin (width 0) → ℝ) {p : NeuronIndex L width} :
    p ∈ unstableNeurons θ x ↔ preActivation θ x p = 0 :=
  Iff.rfl

/-- The set of inactive neurons ($z_i^j(x) < 0$) at input $x$ (`main.tex:182`). -/
def inactiveNeurons (θ : (reluMLPSpec L width).Parameters) (x : Fin (width 0) → ℝ) :
    Set (NeuronIndex L width) :=
  {p | preActivation θ x p < 0}

/-- The canonical activation pattern induced by an input $x$: neuron $p$ is active iff
$z_p(x) > 0$ (`main.tex:182`). -/
noncomputable def activationPatternOf (θ : (reluMLPSpec L width).Parameters)
    (x : Fin (width 0) → ℝ) : ActivationPattern L width := by
  classical
  exact fun p ↦ decide (0 < preActivation θ x p)

/-- A neuron is marked `true` in `activationPatternOf θ x` iff its pre-activation is strictly
positive. -/
theorem activationPatternOf_eq_true_iff (θ : (reluMLPSpec L width).Parameters)
    (x : Fin (width 0) → ℝ) (p : NeuronIndex L width) :
    activationPatternOf θ x p = true ↔ 0 < preActivation θ x p := by
  classical
  simp [activationPatternOf]

/-- Masked weight matrices $\overline{W}_k(\mathcal{A})$ for layers $k = 0, \dots, L$, with
$\overline{W}_0(\mathcal{A}) = I_m$ and recursive masking at hidden layers
(`main.tex:186-212`). -/
def maskedWeight (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    (k : Fin (L + 1)) → Matrix (Fin (width k.castSucc)) (Fin (width 0)) ℝ :=
  Fin.induction (1 : Matrix (Fin (width 0)) (Fin (width 0)) ℝ) fun i W_prev ↦
    Matrix.of fun j c ↦ if A ⟨i, j⟩ then ((θ i.castSucc).1 * W_prev) j c else 0

/-- Masked bias vectors $\overline{r}_k(\mathcal{A})$ for layers $k = 0, \dots, L$, with
$\overline{r}_0(\mathcal{A}) = 0$ and recursive masking at hidden layers
(`main.tex:192-212`). -/
def maskedBias (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    (k : Fin (L + 1)) → Fin (width k.castSucc) → ℝ :=
  Fin.induction (0 : Fin (width 0) → ℝ) fun i r_prev j ↦
    if A ⟨i, j⟩ then ((θ i.castSucc).1 *ᵥ r_prev + (θ i.castSucc).2) j else 0

/-- At layer $0$ (input), the masked weight matrix is the identity matrix. -/
@[simp]
theorem maskedWeight_zero (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    maskedWeight θ A 0 = (1 : Matrix (Fin (width 0)) (Fin (width 0)) ℝ) :=
  Fin.induction_zero ..

/-- Recursive formula for `maskedWeight` at hidden layer $i + 1$ (`main.tex:201-205`). -/
@[simp]
theorem maskedWeight_succ (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width)
    (i : Fin L) :
    maskedWeight θ A i.succ =
      Matrix.of fun j c ↦
        if A ⟨i, j⟩ then ((θ i.castSucc).1 * maskedWeight θ A i.castSucc) j c else 0 :=
  Fin.induction_succ ..

/-- At layer $0$ (input), the masked bias vector is zero. -/
@[simp]
theorem maskedBias_zero (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    maskedBias θ A 0 = (0 : Fin (width 0) → ℝ) :=
  Fin.induction_zero ..

/-- Recursive formula for `maskedBias` at hidden layer $i + 1$ (`main.tex:207-211`). -/
@[simp]
theorem maskedBias_succ (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width)
    (i : Fin L) :
    maskedBias θ A i.succ =
      fun j ↦
        if A ⟨i, j⟩ then ((θ i.castSucc).1 *ᵥ maskedBias θ A i.castSucc + (θ i.castSucc).2) j
        else 0 :=
  Fin.induction_succ ..

/-- First-layer masked weight matrix equals the masked raw first-layer weights
(`main.tex:186-190`). -/
theorem maskedWeight_first {L' : ℕ} {w : Fin (L' + 3) → ℕ}
    (θ : (reluMLPSpec (L' + 1) w).Parameters) (A : ActivationPattern (L' + 1) w)
    (j : Fin (w (0 : Fin (L' + 1)).castSucc.succ)) (c : Fin (w 0)) :
    maskedWeight θ A (0 : Fin (L' + 1)).succ j c =
      if A ⟨0, j⟩ then (θ 0).1 j c else 0 := by
  rw [maskedWeight_succ]
  simp only [Fin.castSucc_zero, maskedWeight_zero]
  change (if A ⟨0, j⟩ = true then _ else 0) = _
  split_ifs
  · exact congrFun (congrFun (Matrix.mul_one ((θ 0).1 : Matrix _ (Fin (w 0)) ℝ)) j) c
  · rfl

/-- First-layer masked bias equals the masked raw first-layer bias (`main.tex:192-196`). -/
theorem maskedBias_first {L' : ℕ} {w : Fin (L' + 3) → ℕ}
    (θ : (reluMLPSpec (L' + 1) w).Parameters) (A : ActivationPattern (L' + 1) w)
    (j : Fin (w (0 : Fin (L' + 1)).castSucc.succ)) :
    maskedBias θ A (0 : Fin (L' + 1)).succ j =
      if A ⟨0, j⟩ then (θ 0).2 j else 0 := by
  rw [maskedBias_succ]
  simp only [Fin.castSucc_zero, maskedBias_zero]
  change (if A ⟨0, j⟩ = true then ((θ 0).1 *ᵥ 0 + (θ 0).2) j else 0) = _
  rw [Matrix.mulVec_zero, zero_add]

/-- Effective linear transformation $\overline{W}(\mathcal{A})$ of the final output layer under
activation pattern $\mathcal{A}$ (`main.tex:214`). -/
def effectiveWeight (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    Matrix (Fin (width (Fin.last (L + 1)))) (Fin (width 0)) ℝ :=
  (θ (Fin.last L)).1 * maskedWeight θ A (Fin.last L)

/-- Formula for `effectiveWeight`. -/
theorem effectiveWeight_eq (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    effectiveWeight θ A = (θ (Fin.last L)).1 * maskedWeight θ A (Fin.last L) := by
  rfl

/-- Effective affine bias $\overline{r}(\mathcal{A})$ of the final output layer under activation
pattern $\mathcal{A}$. -/
def effectiveBias (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    Fin (width (Fin.last (L + 1))) → ℝ :=
  (θ (Fin.last L)).1 *ᵥ maskedBias θ A (Fin.last L) + (θ (Fin.last L)).2

/-- Linearized pre-activation weight row $W_{ij}^\top \overline{W}_{i-1}(\mathcal{A})$ for neuron
`p = ⟨i, j⟩` under activation pattern $\mathcal{A}$ (`main.tex:203, 223-224`). -/
def preActivationWeight (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width)
    (p : NeuronIndex L width) : Fin (width 0) → ℝ :=
  ((θ p.1.castSucc).1 * maskedWeight θ A p.1.castSucc) p.2

/-- Formula for `preActivationWeight`. -/
theorem preActivationWeight_eq (θ : (reluMLPSpec L width).Parameters)
    (A : ActivationPattern L width) (p : NeuronIndex L width) :
    preActivationWeight θ A p = ((θ p.1.castSucc).1 * maskedWeight θ A p.1.castSucc) p.2 := by
  rfl

/-- Linearized pre-activation bias $W_{ij}^\top \overline{r}_{i-1}(\mathcal{A}) + r_{ij}$ for
neuron `p = ⟨i, j⟩` under activation pattern $\mathcal{A}$ (`main.tex:209`). -/
def preActivationBias (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width)
    (p : NeuronIndex L width) : ℝ :=
  ((θ p.1.castSucc).1 *ᵥ maskedBias θ A p.1.castSucc + (θ p.1.castSucc).2) p.2

/-- Linearized affine pre-activation functional at neuron `p` under activation pattern
$\mathcal{A}$. -/
def preActivationLinear (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width)
    (p : NeuronIndex L width) (x : Fin (width 0) → ℝ) : ℝ :=
  dotProduct (preActivationWeight θ A p) x + preActivationBias θ A p

/-- The closed polyhedral activation region (cube) $\overline{\mathcal{X}(\mathcal{A})}$ defined
by the linear sign inequalities induced by activation pattern $\mathcal{A}$
(`main.tex:216-220, 441, 634`). -/
def closedCube (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    Set (Fin (width 0) → ℝ) :=
  {x | ∀ p : NeuronIndex L width,
    if A p then 0 ≤ preActivationLinear θ A p x else preActivationLinear θ A p x ≤ 0}

/-- The disjoint partition cube $\mathcal{X}(\mathcal{A})$ consisting of inputs whose exact
activation pattern is $\mathcal{A}$ (`main.tex:441, 536`). -/
def partitionCube (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    Set (Fin (width 0) → ℝ) :=
  {x | activationPatternOf θ x = A}

private theorem maskedWeight_mulVec_add_maskedBias_succ
    (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width)
    (i : Fin L) (x : Fin (width 0) → ℝ) (j : Fin (width i.castSucc.succ)) :
    (maskedWeight θ A i.succ *ᵥ x + maskedBias θ A i.succ) j =
      if A ⟨i, j⟩ then preActivationLinear θ A ⟨i, j⟩ x else 0 := by
  simp only [Pi.add_apply, maskedWeight_succ, maskedBias_succ, Matrix.mulVec, dotProduct,
    Matrix.of_apply, preActivationLinear, preActivationWeight, preActivationBias]
  by_cases hA : A ⟨i, j⟩
  · simp [hA]
  · simp [hA]

/-- On `closedCube θ A`, every hidden prefix evaluation equals the masked affine transformation
$\overline{W}_k(\mathcal{A}) x + \overline{r}_k(\mathcal{A})$ (`main.tex:198-214`). -/
theorem evalPrefix_eq_masked_of_mem_closedCube (θ : (reluMLPSpec L width).Parameters)
    (A : ActivationPattern L width) {x : Fin (width 0) → ℝ} (hx : x ∈ closedCube θ A)
    (k : Fin (L + 1)) :
    (reluMLPSpec L width).evalPrefix θ x k.castSucc =
      maskedWeight θ A k *ᵥ x + maskedBias θ A k := by
  induction k using Fin.induction with
  | zero =>
    rw [maskedWeight_zero, maskedBias_zero]
    change (reluMLPSpec L width).evalPrefix θ x 0 =
      (1 : Matrix (Fin (width 0)) (Fin (width 0)) ℝ) *ᵥ x + 0
    rw [Matrix.one_mulVec, add_zero]
    exact TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero (reluMLPSpec L width) θ x
  | succ i ih =>
    ext j
    have hsucc : (reluMLPSpec L width).evalPrefix θ x i.succ.castSucc j =
        reluScalar (preActivation θ x ⟨i, j⟩) :=
      evalPrefix_hidden_apply θ x i j
    rw [hsucc, preActivation, ih, maskedWeight_mulVec_add_maskedBias_succ]
    have hlin :
        ((θ i.castSucc).1 *ᵥ (maskedWeight θ A i.castSucc *ᵥ x + maskedBias θ A i.castSucc)) j +
          (θ i.castSucc).2 j = preActivationLinear θ A ⟨i, j⟩ x := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
      simp [preActivationLinear, preActivationWeight, preActivationBias, Matrix.mulVec, add_assoc]
    rw [hlin]
    have hsign := hx ⟨i, j⟩
    by_cases hA : A ⟨i, j⟩
    · simp only [hA, ↓reduceIte] at hsign ⊢
      exact reluScalar_of_nonneg hsign
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hsign ⊢
      exact reluScalar_of_nonpos hsign

/-- On `closedCube θ A`, the true pre-activation equals the linearized pre-activation
`preActivationLinear`. -/
theorem preActivation_eq_linear_of_mem_closedCube (θ : (reluMLPSpec L width).Parameters)
    (A : ActivationPattern L width) {x : Fin (width 0) → ℝ} (hx : x ∈ closedCube θ A)
    (p : NeuronIndex L width) :
    preActivation θ x p = preActivationLinear θ A p x := by
  rw [preActivation, evalPrefix_eq_masked_of_mem_closedCube θ A hx p.1.castSucc,
    Matrix.mulVec_add, Matrix.mulVec_mulVec]
  simp [preActivationLinear, preActivationWeight, preActivationBias, Matrix.mulVec, add_assoc]

/-- Fundamental equivalence: membership in the polyhedral region `closedCube θ A` is equivalent to
the actual neural network pre-activations having signs compatible with $\mathcal{A}$. -/
theorem mem_closedCube_iff_preActivation (θ : (reluMLPSpec L width).Parameters)
    (A : ActivationPattern L width) (x : Fin (width 0) → ℝ) :
    x ∈ closedCube θ A ↔
      ∀ p : NeuronIndex L width,
        if A p then 0 ≤ preActivation θ x p else preActivation θ x p ≤ 0 := by
  constructor
  · intro hx p
    rw [preActivation_eq_linear_of_mem_closedCube θ A hx p]
    exact hx p
  · intro hpre
    have heval : ∀ k : Fin (L + 1),
        (reluMLPSpec L width).evalPrefix θ x k.castSucc =
          maskedWeight θ A k *ᵥ x + maskedBias θ A k := by
      intro k
      induction k using Fin.induction with
      | zero =>
        rw [maskedWeight_zero, maskedBias_zero]
        change (reluMLPSpec L width).evalPrefix θ x 0 =
          (1 : Matrix (Fin (width 0)) (Fin (width 0)) ℝ) *ᵥ x + 0
        rw [Matrix.one_mulVec, add_zero]
        exact TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero (reluMLPSpec L width) θ x
      | succ i ih =>
        ext j
        have hsucc : (reluMLPSpec L width).evalPrefix θ x i.succ.castSucc j =
            reluScalar (preActivation θ x ⟨i, j⟩) :=
          evalPrefix_hidden_apply θ x i j
        rw [hsucc, maskedWeight_mulVec_add_maskedBias_succ]
        have hlin : preActivation θ x ⟨i, j⟩ = preActivationLinear θ A ⟨i, j⟩ x := by
          rw [preActivation, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec]
          simp [preActivationLinear, preActivationWeight, preActivationBias, Matrix.mulVec,
            add_assoc]
        have hsign := hpre ⟨i, j⟩
        rw [hlin] at hsign ⊢
        by_cases hA : A ⟨i, j⟩
        · simp only [hA, ↓reduceIte] at hsign ⊢
          exact reluScalar_of_nonneg hsign
        · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hsign ⊢
          exact reluScalar_of_nonpos hsign
    intro p
    have hlin : preActivation θ x p = preActivationLinear θ A p x := by
      rw [preActivation, heval p.1.castSucc, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      simp [preActivationLinear, preActivationWeight, preActivationBias, Matrix.mulVec, add_assoc]
    rw [← hlin]
    exact hpre p

/-- On `closedCube θ A`, the ReLU network output equals the affine map
$\overline{W}(\mathcal{A}) x + \overline{r}(\mathcal{A})$ (`main.tex:214`). -/
theorem realize_eq_effective_of_mem_closedCube (θ : (reluMLPSpec L width).Parameters)
    (A : ActivationPattern L width) {x : Fin (width 0) → ℝ} (hx : x ∈ closedCube θ A) :
    (reluMLPSpec L width).realize θ x = effectiveWeight θ A *ᵥ x + effectiveBias θ A := by
  rw [TauCeti.Neuromanifold.MLPSpec.realize_succ,
    evalPrefix_eq_masked_of_mem_closedCube θ A hx (Fin.last L),
    Matrix.mulVec_add, Matrix.mulVec_mulVec]
  simp [effectiveWeight, effectiveBias, add_assoc]

/-- Every activation cube `closedCube θ A` is convex (an intersection of finitely many closed
halfspaces, `main.tex:441, 634`). -/
theorem convex_closedCube (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    Convex ℝ (closedCube θ A) := by
  intro x hx y hy a b ha hb hab p
  have hlin : preActivationLinear θ A p (a • x + b • y) =
      a * preActivationLinear θ A p x + b * preActivationLinear θ A p y := by
    simp only [preActivationLinear, dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc
      a * (preActivationWeight θ A p ⬝ᵥ x) + b * (preActivationWeight θ A p ⬝ᵥ y) +
          preActivationBias θ A p =
        a * (preActivationWeight θ A p ⬝ᵥ x) + b * (preActivationWeight θ A p ⬝ᵥ y) +
          (a + b) * preActivationBias θ A p := by rw [hab, one_mul]
      _ = a * (preActivationWeight θ A p ⬝ᵥ x + preActivationBias θ A p) +
          b * (preActivationWeight θ A p ⬝ᵥ y + preActivationBias θ A p) := by ring
  rw [hlin]
  have hxp := hx p
  have hyp := hy p
  by_cases hA : A p
  · simp only [hA, ↓reduceIte] at hxp hyp ⊢
    exact add_nonneg (mul_nonneg ha hxp) (mul_nonneg hb hyp)
  · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hxp hyp ⊢
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hxp)
      (mul_nonpos_of_nonneg_of_nonpos hb hyp)

/-- Every activation cube `closedCube θ A` is a closed subset of $\mathbb{R}^{m}$. -/
theorem isClosed_closedCube (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    IsClosed (closedCube θ A) := by
  have hEq : closedCube θ A =
      ⋂ p : NeuronIndex L width,
        {x | if A p then 0 ≤ preActivationLinear θ A p x else preActivationLinear θ A p x ≤ 0} := by
    ext x
    simp [closedCube]
  rw [hEq]
  refine isClosed_iInter fun p ↦ ?_
  have hcont : Continuous (fun x : Fin (width 0) → ℝ ↦ preActivationLinear θ A p x) := by
    unfold preActivationLinear dotProduct
    fun_prop
  by_cases hA : A p
  · simp only [hA, ↓reduceIte]
    exact isClosed_le continuous_const hcont
  · simp only [hA, Bool.false_eq_true, ↓reduceIte]
    exact isClosed_le hcont continuous_const

/-- Each disjoint partition cube is contained in the corresponding closed cube. -/
theorem partitionCube_subset_closedCube (θ : (reluMLPSpec L width).Parameters)
    (A : ActivationPattern L width) :
    partitionCube θ A ⊆ closedCube θ A := by
  intro x hx
  rw [mem_closedCube_iff_preActivation]
  intro p
  have hAp : activationPatternOf θ x p = A p := congrFun hx p
  by_cases h : A p = true
  · simp only [h, ↓reduceIte]
    rw [h, activationPatternOf_eq_true_iff] at hAp
    exact hAp.le
  · have hf : A p = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ 0 < preActivation θ x p := by
      rw [← activationPatternOf_eq_true_iff, hAp, hf]
      decide
    exact not_lt.mp hnot

/-- Distinct activation patterns induce pairwise disjoint partition cubes (`main.tex:441, 536`). -/
theorem pairwise_disjoint_partitionCube (θ : (reluMLPSpec L width).Parameters) :
    Pairwise (Function.onFun Disjoint (partitionCube θ)) := by
  intro A₁ A₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- The partition cubes cover the entire input space (`main.tex:441`). -/
theorem iUnion_partitionCube_eq_univ (θ : (reluMLPSpec L width).Parameters) :
    (⋃ A : ActivationPattern L width, partitionCube θ A) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨activationPatternOf θ x, rfl⟩

/-- The closed activation cubes cover the entire input space. -/
theorem iUnion_closedCube_eq_univ (θ : (reluMLPSpec L width).Parameters) :
    (⋃ A : ActivationPattern L width, closedCube θ A) = Set.univ := by
  apply Set.eq_univ_of_univ_subset
  rw [← iUnion_partitionCube_eq_univ θ]
  exact Set.iUnion_mono (partitionCube_subset_closedCube θ)

/-- Every prefix evaluation of a ReLU MLP is continuous in the input vector. -/
@[fun_prop]
theorem continuous_evalPrefix_relu (θ : (reluMLPSpec L width).Parameters) (k : Fin (L + 2)) :
    Continuous (fun x : Fin (width 0) → ℝ ↦ (reluMLPSpec L width).evalPrefix θ x k) := by
  induction k using Fin.induction with
  | zero =>
    have hzero : (fun x : Fin (width 0) → ℝ ↦ (reluMLPSpec L width).evalPrefix θ x 0) = id := by
      ext x j
      exact congrFun (TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero (reluMLPSpec L width) θ x) j
    rw [hzero]
    exact continuous_id
  | succ i ih =>
    rw [continuous_pi_iff]
    intro j
    have hEq : (fun x : Fin (width 0) → ℝ ↦ (reluMLPSpec L width).evalPrefix θ x i.succ j) =
        fun x ↦ (reluMLPSpec L width).layerActivation i
          (((θ i).1 *ᵥ (reluMLPSpec L width).evalPrefix θ x i.castSucc) j + (θ i).2 j) := by
      ext x
      rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
    rw [hEq]
    have hlin : Continuous (fun x : Fin (width 0) → ℝ ↦
        ((θ i).1 *ᵥ (reluMLPSpec L width).evalPrefix θ x i.castSucc) j + (θ i).2 j) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    by_cases hlt : i.val + 1 < L + 1
    · rw [(reluMLPSpec L width).layerActivation_of_lt i hlt]
      exact continuous_reluScalar.comp hlin
    · rw [(reluMLPSpec L width).layerActivation_of_val_add_one_eq i (by omega)]
      exact hlin

/-- The realization map of a ReLU MLP is continuous. -/
@[fun_prop]
theorem continuous_realize_relu (θ : (reluMLPSpec L width).Parameters) :
    Continuous ((reluMLPSpec L width).realize θ) := by
  have hEq : (reluMLPSpec L width).realize θ =
      fun x ↦ (reluMLPSpec L width).evalPrefix θ x (Fin.last (L + 1)) := by
    ext x j
    exact congrFun (TauCeti.Neuromanifold.MLPSpec.realize_def (reluMLPSpec L width) θ x) j
  rw [hEq]
  exact continuous_evalPrefix_relu θ (Fin.last (L + 1))

end PreActivationAndLinearization

section ReLUControlBarrier

variable {L n : ℕ} {width : Fin (L + 2) → ℕ}

/-- Scalar barrier function $B : \mathbb{R}^m \to \mathbb{R}$ realized by a ReLU neural network
with output dimension $1$. -/
def reluBarrier (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters)
    (x : EuclideanSpace ℝ (Fin (width 0))) : ℝ :=
  (reluMLPSpec L width).realize θ (WithLp.ofLp x)
    ⟨0, by dsimp only [reluMLPSpec]; rw [hOut]; exact Nat.zero_lt_one⟩

/-- Evaluation formula for `reluBarrier`. -/
theorem reluBarrier_eq (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters)
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    reluBarrier hOut θ x =
      (reluMLPSpec L width).realize θ (WithLp.ofLp x)
        ⟨0, by dsimp only [reluMLPSpec]; rw [hOut]; exact Nat.zero_lt_one⟩ := by
  rfl

/-- Effective gradient row vector $\overline{W}(\mathcal{A})$ of a scalar ReLU barrier network
under activation pattern $\mathcal{A}$ (`main.tex:214, 225`). -/
def effectiveGrad (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    Fin (width 0) → ℝ :=
  effectiveWeight θ A ⟨0, by rw [hOut]; exact Nat.zero_lt_one⟩

/-- Formula for `effectiveGrad`. -/
theorem effectiveGrad_eq (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    effectiveGrad hOut θ A = effectiveWeight θ A ⟨0, by rw [hOut]; exact Nat.zero_lt_one⟩ := by
  rfl

/-- Effective scalar bias $\overline{r}(\mathcal{A})$ of a scalar ReLU barrier network under
activation pattern $\mathcal{A}$. -/
def effectiveScalarBias (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) : ℝ :=
  effectiveBias θ A ⟨0, by rw [hOut]; exact Nat.zero_lt_one⟩

/-- On `closedCube θ A`, `reluBarrier` equals the affine map
$\overline{W}(\mathcal{A})^\top x + \overline{r}(\mathcal{A})$. -/
theorem reluBarrier_eq_effective_of_mem_closedCube (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width)
    {x : EuclideanSpace ℝ (Fin (width 0))} (hx : WithLp.ofLp x ∈ closedCube θ A) :
    reluBarrier hOut θ x =
      dotProduct (effectiveGrad hOut θ A) (WithLp.ofLp x) + effectiveScalarBias hOut θ A := by
  unfold reluBarrier effectiveGrad effectiveScalarBias
  rw [realize_eq_effective_of_mem_closedCube θ A hx]
  rfl

/-- Every scalar ReLU barrier function is continuous on Euclidean state space. -/
@[fun_prop]
theorem continuous_reluBarrier (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters) :
    Continuous (reluBarrier hOut θ) := by
  unfold reluBarrier
  have hofLp : Continuous (WithLp.ofLp :
      EuclideanSpace ℝ (Fin (width 0)) → Fin (width 0) → ℝ) :=
    continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous
  exact ((continuous_apply _).comp (continuous_realize_relu θ)).comp hofLp

/-- Closed activation cube embedded in Euclidean state space `EuclideanSpace ℝ (Fin (width 0))`. -/
def closedCubeSet (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width) :
    Set (EuclideanSpace ℝ (Fin (width 0))) :=
  {x | WithLp.ofLp x ∈ closedCube θ A}

/-- Membership characterization for `closedCubeSet`. -/
theorem mem_closedCubeSet_iff (θ : (reluMLPSpec L width).Parameters)
    (A : ActivationPattern L width) {x : EuclideanSpace ℝ (Fin (width 0))} :
    x ∈ closedCubeSet θ A ↔ WithLp.ofLp x ∈ closedCube θ A :=
  Iff.rfl

/-- Pointwise boundary conditions (1)–(3) of Definition 2 (`def:relu`, `main.tex:222-226`) at
activation pattern $\mathcal{A}$ and state $x$:
1. $(\overline{W}_{i-1}(\mathcal{A}) W_{ij})^\top \mathcal{F}(x) \ge 0$ for all
   $(i, j) \in \mathcal{T}(x) \cap \mathcal{A}$;
2. $(\overline{W}_{i-1}(\mathcal{A}) W_{ij})^\top \mathcal{F}(x) \le 0$ for all
   $(i, j) \in \mathcal{T}(x) \setminus \mathcal{A}$;
3. $\overline{W}(\mathcal{A})^\top \mathcal{F}(x) \ge 0$. -/
structure ReLUCBFBoundaryCondAt (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters)
    (sys : ControlAffineSystem (width 0) n)
    (π : EuclideanSpace ℝ (Fin (width 0)) → EuclideanSpace ℝ (Fin n))
    (A : ActivationPattern L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) : Prop where
  /-- Condition 1: unstable neurons active in $\mathcal{A}$ move nonnegatively. -/
  unstable_active_nonneg :
    ∀ p ∈ unstableNeurons θ (WithLp.ofLp x), A p = true →
      0 ≤ dotProduct (preActivationWeight θ A p) (WithLp.ofLp (sys.closedLoop π x))
  /-- Condition 2: unstable neurons inactive in $\mathcal{A}$ move nonpositively. -/
  unstable_inactive_nonpos :
    ∀ p ∈ unstableNeurons θ (WithLp.ofLp x), A p = false →
      dotProduct (preActivationWeight θ A p) (WithLp.ofLp (sys.closedLoop π x)) ≤ 0
  /-- Condition 3: effective barrier gradient has nonnegative inner product with $\mathcal{F}$. -/
  effective_deriv_nonneg :
    0 ≤ dotProduct (effectiveGrad hOut θ A) (WithLp.ofLp (sys.closedLoop π x))

/-- Definition 2 (ReLU-based Control Barrier Function, `def:relu`, `main.tex:216-227`):
for every activation pattern $\mathcal{A}$, $\mathcal{X}(\mathcal{A}) \cap \mathcal{C} \cap
\mathcal{X}_u = \emptyset$, and there exists an activation pattern $\mathcal{A}$ such that for all
$x \in \mathcal{X}$ with $B(x) = 0$, the boundary conditions (1)–(3) hold. -/
structure IsReLUControlBarrierFunction (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters)
    (sys : ControlAffineSystem (width 0) n)
    (π : EuclideanSpace ℝ (Fin (width 0)) → EuclideanSpace ℝ (Fin n))
    (X_u : Set (EuclideanSpace ℝ (Fin (width 0)))) : Prop where
  /-- No activation cube intersects both the forward invariant set and the unsafe set. -/
  cubes_disjoint_unsafe :
    ∀ A : ActivationPattern L width,
      closedCubeSet θ A ∩ forwardInvariantSet sys.stateSpace (reluBarrier hOut θ) ∩ X_u = ∅
  /-- Existence of an activation pattern satisfying boundary conditions (1)–(3) on $B(x) = 0$. -/
  exists_pattern_boundary :
    ∃ A : ActivationPattern L width,
      ∀ x ∈ sys.stateSpace, reluBarrier hOut θ x = 0 →
        ReLUCBFBoundaryCondAt hOut θ sys π A x

/-- Local per-cube ReLU-CBF condition verified by `VerifyLinear(c)` in Algorithm 4
(`main.tex:230, 599, 612, 634`). -/
structure IsLocalReLUCBFOnCube (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters)
    (sys : ControlAffineSystem (width 0) n)
    (π : EuclideanSpace ℝ (Fin (width 0)) → EuclideanSpace ℝ (Fin n))
    (X_u : Set (EuclideanSpace ℝ (Fin (width 0))))
    (A : ActivationPattern L width) : Prop where
  /-- The cube's intersection with $\mathcal{C}$ does not intersect $\mathcal{X}_u$. -/
  cube_disjoint_unsafe :
    closedCubeSet θ A ∩ forwardInvariantSet sys.stateSpace (reluBarrier hOut θ) ∩ X_u = ∅
  /-- Boundary conditions (1)–(3) hold at every boundary state in the cube. -/
  boundary_cond :
    ∀ x ∈ sys.stateSpace, x ∈ closedCubeSet θ A → reluBarrier hOut θ x = 0 →
      ReLUCBFBoundaryCondAt hOut θ sys π A x

/-- A ReLU-based CBF guarantees that the entire forward invariant set $\mathcal{C}$ is disjoint
from the unsafe set $\mathcal{X}_u$. -/
theorem IsReLUControlBarrierFunction.disjoint_forwardInvariant_unsafe
    {hOut : width (Fin.last (L + 1)) = 1}
    {θ : (reluMLPSpec L width).Parameters}
    {sys : ControlAffineSystem (width 0) n}
    {π : EuclideanSpace ℝ (Fin (width 0)) → EuclideanSpace ℝ (Fin n)}
    {X_u : Set (EuclideanSpace ℝ (Fin (width 0)))}
    (hB : IsReLUControlBarrierFunction hOut θ sys π X_u) :
    Disjoint (forwardInvariantSet sys.stateSpace (reluBarrier hOut θ)) X_u := by
  rw [Set.disjoint_left]
  intro x hxC hxu
  have hmem : WithLp.ofLp x ∈ ⋃ A : ActivationPattern L width, closedCube θ A := by
    rw [iUnion_closedCube_eq_univ]
    trivial
  rcases mem_iUnion.mp hmem with ⟨A, hA⟩
  have hEmpty := hB.cubes_disjoint_unsafe A
  have hxIn : x ∈ closedCubeSet θ A ∩ forwardInvariantSet sys.stateSpace (reluBarrier hOut θ) ∩
      X_u :=
    ⟨⟨hA, hxC⟩, hxu⟩
  rw [hEmpty] at hxIn
  exact hxIn

private theorem hasDerivWithinAt_dotProduct_ofLp
    {m : ℕ} (w : Fin m → ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)}
    (hγ : HasDerivWithinAt γ v (Ici 0) 0) :
    HasDerivWithinAt (fun t ↦ dotProduct w (WithLp.ofLp (γ t)))
      (dotProduct w (WithLp.ofLp v)) (Ici 0) 0 := by
  have hcoord : ∀ c : Fin m, HasDerivWithinAt (fun t ↦ γ t c) (v c) (Ici 0) 0 := by
    intro c
    have hproj : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) c)
        (EuclideanSpace.proj (𝕜 := ℝ) c) (γ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt
    exact hproj.comp_hasDerivWithinAt 0 hγ
  have hsum : HasDerivWithinAt (fun t ↦ ∑ c : Fin m, w c * γ t c)
      (∑ c : Fin m, w c * v c) (Ici 0) 0 := by
    simpa using HasDerivWithinAt.fun_sum (u := Finset.univ) fun c _ ↦
      (hcoord c).const_mul (w c)
  exact hsum

private theorem eventually_nonneg_of_hasDerivWithinAt_pos {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivWithinAt f d (Ici 0) 0) (hf0 : f 0 = 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, 0 ≤ f t := by
  have hdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t
    simp [lt_iff_le_and_ne, eq_comm]
  have hslope : Tendsto (slope f 0) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 d) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hf
    rwa [hdiff] at h
  have hpos : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, 0 < slope f 0 t :=
    hslope.eventually (Ioi_mem_nhds hd)
  have hgt : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, 0 ≤ f t := by
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    rw [slope_def_field, hf0, sub_zero, sub_zero] at ht
    have hft : 0 < f t := by
      have hmul := mul_pos ht ht0'
      rwa [div_mul_cancel₀ _ ht0'.ne'] at hmul
    exact hft.le
  have hIci : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
    ext t
    simp [le_iff_lt_or_eq, eq_comm]
  rw [hIci, nhdsWithin_union, Filter.eventually_sup]
  refine ⟨hgt, ?_⟩
  simp [nhdsWithin_singleton, hf0]

private theorem eventually_nonpos_of_hasDerivWithinAt_neg {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivWithinAt f d (Ici 0) 0) (hf0 : f 0 = 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, f t ≤ 0 := by
  have hneg := eventually_nonneg_of_hasDerivWithinAt_pos hf.neg (by simp [hf0]) (neg_pos.mpr hd)
  refine hneg.mono fun t ht ↦ ?_
  simp only [Pi.neg_apply] at ht
  linarith

/-- Right-directional derivative soundness for ReLU-based CBFs (underlying Definition 2,
`main.tex:216-231`): along any trajectory $\gamma$ starting in `closedCube θ A` with right velocity
$v$ strictly consistent with $\mathcal{A}$ on all unstable neurons $\mathcal{T}(\gamma(0))$, the
trajectory remains in `closedCube θ A` for small $t \ge 0$ and the right derivative of
$B \circ \gamma$ at $0$ equals $\overline{W}(\mathcal{A})^\top v$. -/
theorem reluBarrier_hasDerivWithinAt_of_strict_boundary
    (hOut : width (Fin.last (L + 1)) = 1)
    (θ : (reluMLPSpec L width).Parameters) (A : ActivationPattern L width)
    {γ : ℝ → EuclideanSpace ℝ (Fin (width 0))} {v : EuclideanSpace ℝ (Fin (width 0))}
    (hγ : HasDerivWithinAt γ v (Ici 0) 0)
    (hx : WithLp.ofLp (γ 0) ∈ closedCube θ A)
    (hstrict : ∀ p ∈ unstableNeurons θ (WithLp.ofLp (γ 0)),
      (A p = true → 0 < dotProduct (preActivationWeight θ A p) (WithLp.ofLp v)) ∧
      (A p = false → dotProduct (preActivationWeight θ A p) (WithLp.ofLp v) < 0)) :
    HasDerivWithinAt (fun t ↦ reluBarrier hOut θ (γ t))
      (dotProduct (effectiveGrad hOut θ A) (WithLp.ofLp v)) (Ici 0) 0 := by
  have hstay : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, WithLp.ofLp (γ t) ∈ closedCube θ A := by
    have hper : ∀ p : NeuronIndex L width, ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0,
        if A p then 0 ≤ preActivationLinear θ A p (WithLp.ofLp (γ t))
        else preActivationLinear θ A p (WithLp.ofLp (γ t)) ≤ 0 := by
      intro p
      let g : ℝ → ℝ := fun t ↦ preActivationLinear θ A p (WithLp.ofLp (γ t))
      have hg_deriv : HasDerivWithinAt g
          (dotProduct (preActivationWeight θ A p) (WithLp.ofLp v)) (Ici 0) 0 := by
        simpa [g, preActivationLinear] using
          (hasDerivWithinAt_dotProduct_ofLp (preActivationWeight θ A p) hγ).add_const
            (preActivationBias θ A p)
      have hg0_eq : g 0 = preActivation θ (WithLp.ofLp (γ 0)) p :=
        (preActivation_eq_linear_of_mem_closedCube θ A hx p).symm
      have hxp := hx p
      by_cases hA : A p
      · simp only [hA, ↓reduceIte] at hxp ⊢
        rcases eq_or_lt_of_le hxp with hzero | hpos
        · have hunst : p ∈ unstableNeurons θ (WithLp.ofLp (γ 0)) := by
            rw [unstableNeurons, mem_ofPred_eq, ← hg0_eq]
            exact hzero.symm
          exact eventually_nonneg_of_hasDerivWithinAt_pos hg_deriv hzero.symm
            ((hstrict p hunst).1 hA)
        · exact (hg_deriv.continuousWithinAt.eventually (Ioi_mem_nhds hpos)).mono fun _ ht ↦ ht.le
      · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hxp ⊢
        rcases eq_or_lt_of_le hxp with hzero | hneg
        · have hunst : p ∈ unstableNeurons θ (WithLp.ofLp (γ 0)) := by
            rw [unstableNeurons, mem_ofPred_eq, ← hg0_eq]
            exact hzero
          exact eventually_nonpos_of_hasDerivWithinAt_neg hg_deriv hzero
            ((hstrict p hunst).2 (Bool.eq_false_iff.mpr hA))
        · exact (hg_deriv.continuousWithinAt.eventually (Iio_mem_nhds hneg)).mono fun _ ht ↦ ht.le
    exact Filter.eventually_all.mpr hper
  have heff : HasDerivWithinAt
      (fun t ↦ dotProduct (effectiveGrad hOut θ A) (WithLp.ofLp (γ t)) +
        effectiveScalarBias hOut θ A)
      (dotProduct (effectiveGrad hOut θ A) (WithLp.ofLp v)) (Ici 0) 0 := by
    simpa using (hasDerivWithinAt_dotProduct_ofLp (effectiveGrad hOut θ A) hγ).add_const
      (effectiveScalarBias hOut θ A)
  refine heff.congr_of_eventuallyEq ?_ (reluBarrier_eq_effective_of_mem_closedCube hOut θ A hx)
  exact hstay.mono fun t ht ↦ reluBarrier_eq_effective_of_mem_closedCube hOut θ A ht

end ReLUControlBarrier

end Papers.arxiv_2507_11987
