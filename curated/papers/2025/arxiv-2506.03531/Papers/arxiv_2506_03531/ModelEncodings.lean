module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Lorenz T. Biegler, Ignacio
   E. Grossmann, Carl D. Laird, Mateo Dulce Rubio, "Conformal Mixed-Integer Constraint Learning
   with Feasibility Guarantees", arXiv:2506.03531 (v1), https://arxiv.org/abs/2506.03531.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.MilpRepresentable
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Computability.DecisionTree.TreeEnsemble

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MIP Encodings of ReLU Neural Networks, Tree Ensembles, and LMDTs (`arXiv:2506.03531v1`)

Mixed-integer programming encodings of ReLU neural networks, axis-aligned decision trees,
gradient-boosted trees, random forests, and linear-model decision trees from Appendix C of
Ovalle, Biegler, Grossmann, Laird, and Dulce Rubio (`arXiv:2506.03531v1`), built on `PaperLib`
carriers and verified under standard Lean axioms.

## Main declarations (`Papers.arxiv_2506_03531.*`)

- `SatisfiesReluNeuronBigM`, `reluNeuronBigM_without_nonneg_ambiguous`,
  `exists_satisfiesReluNeuronBigM_iff_eq_relu`: single-neuron ReLU Big-$M$ MIP encoding,
  necessity of `0 ≤ a`, and exact characterization.
- `SatisfiesReluAffineLayerBigM`, `ReluChainBounds`, `ValidReluChainBoundsOn`,
  `ExistsReluChainBigMFeasible`, `existsReluChainBigMFeasible_iff_eq_realize`,
  `exists_validReluChainBoundsOn_Icc`, `isMilpRepresentable_reluNeuronGraph`: affine-layer and
  multi-layer `NeuralNetwork.ANNChain` Big-$M$ MIP encodings, constructive box-bound propagation,
  and MILP representability.
- `ThresholdTree`, `IsThresholdConsistent`, `SatisfiesTreeLeafMIP`,
  `satisfiesTreeLeafMIP_iff_eq_indicator`, `thresholdTree_leafSum_eq_eval`,
  `thresholdEnsemble_weighted_sum_eq`, `evalLMDT`, `lmdt_leafSum_eq_evalLMDT`: one-hot leaf MIP
  encodings for decision trees, tree ensembles, and linear-model decision trees.
- `ofObliqueTree`, `OffSplitThresholds`, `ofObliqueTree_bridge`,
  `ofObliqueTree_ensembleScore_bridge`, `oblique_vs_threshold_boundary_witness`: bridges to
  `BinaryDecisionTree.ObliqueDecisionTree` and `BinaryDecisionTree.TreeEnsemble`.

## Source correspondence (`arXiv:2506.03531v1`)

- `app_ml_to_milp.tex:8-25`: `SatisfiesReluNeuronBigM`,
  `reluNeuronBigM_without_nonneg_ambiguous`, `exists_satisfiesReluNeuronBigM_iff_eq_relu`,
  `SatisfiesReluAffineLayerBigM`, `ExistsReluChainBigMFeasible`,
  `existsReluChainBigMFeasible_iff_eq_realize`, `exists_validReluChainBoundsOn_Icc`,
  `isMilpRepresentable_reluNeuronGraph`.
- `app_ml_to_milp.tex:26-39`: `ThresholdTree`, `IsThresholdConsistent`, `SatisfiesTreeLeafMIP`,
  `satisfiesTreeLeafMIP_iff_eq_indicator`, `thresholdTree_leafSum_eq_eval`,
  `thresholdEnsemble_weighted_sum_eq`, `evalLMDT`, `lmdt_leafSum_eq_evalLMDT`,
  `ofObliqueTree_bridge`, `ofObliqueTree_ensembleScore_bridge`.

## Formalization Notes

In `app_ml_to_milp.tex:15-20`, the displayed ReLU Big-$M$ inequalities omit `a ≥ 0`, allowing
`a < 0` when `z < 0` and `δ = 0` (`reluNeuronBigM_without_nonneg_ambiguous`). Including `0 ≤ a` in
`SatisfiesReluNeuronBigM` restores exact equivalence with `a = NeuralNetwork.relu z`
(`exists_satisfiesReluNeuronBigM_iff_eq_relu`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_03531

open Optimization PaperLib.Optimization NeuralNetwork BinaryDecisionTree
open scoped Matrix

/-! ### 1. ReLU Neural Networks: Big-$M$ Formulation and MILP Representability -/

section ReluNeuralNetworks

/-- Big-$M$ MIP formulation for a single ReLU neuron `a = max 0 z` with pre-activation `z`,
tight bounds `L, U`, and binary indicator `delta` (including `0 ≤ a`, needed when `z < 0`). -/
def SatisfiesReluNeuronBigM (a z L U delta : ℝ) : Prop :=
  0 ≤ a ∧ z ≤ a ∧ a ≤ z - (1 - delta) * L ∧ a ≤ delta * U ∧ IsBinary delta
lemma satisfiesReluNeuronBigM_def (a z L U delta : ℝ) :
    SatisfiesReluNeuronBigM a z L U delta =
      (0 ≤ a ∧ z ≤ a ∧ a ≤ z - (1 - delta) * L ∧ a ≤ delta * U ∧ IsBinary delta) := by rfl
@[simp, grind =] lemma satisfiesReluNeuronBigM_iff {a z L U delta : ℝ} :
    SatisfiesReluNeuronBigM a z L U delta ↔
      0 ≤ a ∧ z ≤ a ∧ a ≤ z - (1 - delta) * L ∧ a ≤ delta * U ∧ IsBinary delta := by rfl

/-- Necessity of `0 ≤ a` in the ReLU Big-$M$ system: without `0 ≤ a`, the remaining inequalities
`z ≤ a`, `a ≤ z - (1 - delta) * L`, and `a ≤ delta * U` allow `a = -1 ≠ relu (-1)` at `z = -1`,
`L = -2`, `U = 2`, and `delta = 0`. -/
theorem reluNeuronBigM_without_nonneg_ambiguous :
    let a : ℝ := -1; let z : ℝ := -1; let L : ℝ := -2; let U : ℝ := 2; let delta : ℝ := 0
    z ≤ a ∧ a ≤ z - (1 - delta) * L ∧ a ≤ delta * U ∧ IsBinary delta ∧ a ≠ relu z := by
  refine ⟨le_rfl, by norm_num, by norm_num, isBinary_zero, ?_⟩
  rw [relu_eq_zero_of_nonpos (by norm_num)]; norm_num

/-- Unconditional soundness of `SatisfiesReluNeuronBigM`: `a = NeuralNetwork.relu z`. -/
theorem SatisfiesReluNeuronBigM.eq_relu {a z L U delta : ℝ}
    (h : SatisfiesReluNeuronBigM a z L U delta) : a = relu z := by
  rcases h with ⟨ha0, hza, hL, hU, rfl | rfl⟩
  · have ha : a = 0 := le_antisymm (by simpa using hU) ha0
    subst ha; exact (relu_eq_zero_of_nonpos hza).symm
  · have ha : a = z := le_antisymm (by simpa using hL) hza
    subst ha; exact (relu_eq_self_of_nonneg ha0).symm

/-- Completeness of `SatisfiesReluNeuronBigM` under valid bounds `L ≤ z ≤ U`. -/
theorem relu_satisfiesReluNeuronBigM {z L U : ℝ} (hL : L ≤ z) (hU : z ≤ U) :
    ∃ delta : ℝ, SatisfiesReluNeuronBigM (relu z) z L U delta := by
  by_cases hz : 0 ≤ z
  · refine ⟨1, ?_⟩
    rw [satisfiesReluNeuronBigM_iff, relu_eq_self_of_nonneg hz]
    exact ⟨hz, le_rfl, by linarith, by linarith, isBinary_one⟩
  · refine ⟨0, ?_⟩
    rw [satisfiesReluNeuronBigM_iff, relu_eq_zero_of_nonpos (le_of_not_ge hz)]
    exact ⟨le_rfl, by linarith, by linarith, by norm_num, isBinary_zero⟩

/-- Exact equivalence for a single ReLU neuron under valid bounds `L ≤ z ≤ U`. -/
theorem exists_satisfiesReluNeuronBigM_iff_eq_relu {a z L U : ℝ} (hL : L ≤ z) (hU : z ≤ U) :
    (∃ delta : ℝ, SatisfiesReluNeuronBigM a z L U delta) ↔ a = relu z :=
  ⟨fun ⟨_, h⟩ ↦ h.eq_relu, fun ha ↦ ha ▸ relu_satisfiesReluNeuronBigM hL hU⟩

/-- Layerwise Big-$M$ MIP encoding for an affine layer followed by coordinatewise ReLU. -/
def SatisfiesReluAffineLayerBigM {m n : ℕ} (layer : AffineLayer m n)
    (x : Fin m → ℝ) (a L U delta : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, SatisfiesReluNeuronBigM (a i) (layer.eval x i) (L i) (U i) (delta i)
lemma satisfiesReluAffineLayerBigM_def {m n : ℕ} (layer : AffineLayer m n)
    (x : Fin m → ℝ) (a L U delta : Fin n → ℝ) : SatisfiesReluAffineLayerBigM layer x a L U delta =
      (∀ i : Fin n, SatisfiesReluNeuronBigM (a i) (layer.eval x i) (L i) (U i) (delta i)) := by rfl
@[simp, grind =] lemma satisfiesReluAffineLayerBigM_iff {m n : ℕ} {layer : AffineLayer m n}
    {x : Fin m → ℝ} {a L U delta : Fin n → ℝ} :
    SatisfiesReluAffineLayerBigM layer x a L U delta ↔
      ∀ i : Fin n, SatisfiesReluNeuronBigM (a i) (layer.eval x i) (L i) (U i) (delta i) := by rfl

/-- Unconditional soundness of the affine-layer ReLU Big-$M$ encoding. -/
theorem SatisfiesReluAffineLayerBigM.eq_multidimAct_relu {m n : ℕ} {layer : AffineLayer m n}
    {x : Fin m → ℝ} {a L U delta : Fin n → ℝ}
    (h : SatisfiesReluAffineLayerBigM layer x a L U delta) :
    a = multidimAct relu (layer.eval x) := by ext i; exact (h i).eq_relu

/-- Exact equivalence for an affine layer with ReLU activations under componentwise bounds
`L i ≤ layer.eval x i ≤ U i`. -/
theorem exists_satisfiesReluAffineLayerBigM_iff {m n : ℕ} {layer : AffineLayer m n}
    {x : Fin m → ℝ} {a L U : Fin n → ℝ}
    (hL : ∀ i : Fin n, L i ≤ layer.eval x i) (hU : ∀ i : Fin n, layer.eval x i ≤ U i) :
    (∃ delta : Fin n → ℝ, SatisfiesReluAffineLayerBigM layer x a L U delta) ↔
      a = multidimAct relu (layer.eval x) := by
  refine ⟨fun ⟨_, h⟩ ↦ h.eq_multidimAct_relu, ?_⟩
  rintro rfl; choose delta hdelta using fun i ↦ relu_satisfiesReluNeuronBigM (hL i) (hU i)
  exact ⟨delta, hdelta⟩

/-- Layerwise pre-activation lower/upper bound vectors `(lo, hi)` attached to hidden layers. -/
inductive ReluChainBounds : {m n : ℕ} → ANNChain m n → Type
  | single {m n : ℕ} (layer : AffineLayer m n) : ReluChainBounds (ANNChain.single layer)
  | cons {m k n : ℕ} {head : AffineLayer m k} {tail : ANNChain k n}
      (lo hi : Fin k → ℝ) (rest : ReluChainBounds tail) :
      ReluChainBounds (ANNChain.cons head tail)

/-- Pointwise validity of pre-activation bounds along an `ANNChain` evaluated at input `x`. -/
def ValidReluChainBoundsAt : {m n : ℕ} → {c : ANNChain m n} →
    ReluChainBounds c → (Fin m → ℝ) → Prop
  | _, _, _, .single _, _ => True
  | _, _, _, .cons (head := head) lo hi rest, x =>
      (∀ i, lo i ≤ head.eval x i ∧ head.eval x i ≤ hi i) ∧
        ValidReluChainBoundsAt rest (multidimAct relu (head.eval x))
@[simp, grind =] lemma validReluChainBoundsAt_single {m n : ℕ} (layer : AffineLayer m n)
    (x : Fin m → ℝ) : ValidReluChainBoundsAt (ReluChainBounds.single layer) x ↔ True := by rfl
@[simp, grind =] lemma validReluChainBoundsAt_cons {m k n : ℕ} (head : AffineLayer m k)
    {tail : ANNChain k n} (lo hi : Fin k → ℝ) (rest : ReluChainBounds tail) (x : Fin m → ℝ) :
    ValidReluChainBoundsAt (@ReluChainBounds.cons m k n head tail lo hi rest) x ↔
      (∀ i, lo i ≤ head.eval x i ∧ head.eval x i ≤ hi i) ∧
        ValidReluChainBoundsAt rest (multidimAct relu (head.eval x)) := by rfl

/-- Uniform validity of `ReluChainBounds` over a set `S` of network inputs. -/
def ValidReluChainBoundsOn {m n : ℕ} {c : ANNChain m n}
    (b : ReluChainBounds c) (S : Set (Fin m → ℝ)) : Prop := ∀ x ∈ S, ValidReluChainBoundsAt b x
lemma validReluChainBoundsOn_def {m n : ℕ} {c : ANNChain m n} (b : ReluChainBounds c)
    (S : Set (Fin m → ℝ)) : ValidReluChainBoundsOn b S = (∀ x ∈ S, ValidReluChainBoundsAt b x) :=
  by rfl
@[simp, grind =] lemma validReluChainBoundsOn_iff {m n : ℕ} {c : ANNChain m n}
    {b : ReluChainBounds c} {S : Set (Fin m → ℝ)} :
    ValidReluChainBoundsOn b S ↔ ∀ x ∈ S, ValidReluChainBoundsAt b x := by rfl

/-- Recursive layer-by-layer Big-$M$ MIP encoding of a full `ANNChain` with ReLU hidden
activations and linear output layer, projecting out internal activation and binary variables. -/
def ExistsReluChainBigMFeasible : {m n : ℕ} → {c : ANNChain m n} →
    ReluChainBounds c → (Fin m → ℝ) → (Fin n → ℝ) → Prop
  | _, _, _, .single layer, x, y => y = layer.eval x
  | _, _, _, .cons (k := k) (head := head) lo hi rest, x, y =>
      ∃ a delta : Fin k → ℝ,
        SatisfiesReluAffineLayerBigM head x a lo hi delta ∧ ExistsReluChainBigMFeasible rest a y
@[simp, grind =] lemma existsReluChainBigMFeasible_single {m n : ℕ} (layer : AffineLayer m n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    ExistsReluChainBigMFeasible (ReluChainBounds.single layer) x y ↔ y = layer.eval x := by rfl
@[simp, grind =] lemma existsReluChainBigMFeasible_cons {m k n : ℕ} (head : AffineLayer m k)
    {tail : ANNChain k n} (lo hi : Fin k → ℝ) (rest : ReluChainBounds tail) (x : Fin m → ℝ)
    (y : Fin n → ℝ) : ExistsReluChainBigMFeasible (@ReluChainBounds.cons m k n head tail lo hi rest)
      x y ↔ ∃ a delta : Fin k → ℝ, SatisfiesReluAffineLayerBigM head x a lo hi delta ∧
        ExistsReluChainBigMFeasible rest a y := by rfl

/-- Unconditional soundness of the recursive multi-layer Big-$M$ encoding. -/
theorem ExistsReluChainBigMFeasible.eq_realize :
    ∀ {m n : ℕ} {c : ANNChain m n} {b : ReluChainBounds c} {x : Fin m → ℝ} {y : Fin n → ℝ},
      ExistsReluChainBigMFeasible b x y → c.realize relu x = y
  | _, _, _, .single _, _, _, h => by simpa [eq_comm] using h
  | _, _, _, .cons _ _ _, _, _, h => by
      rw [existsReluChainBigMFeasible_cons] at h; rcases h with ⟨_, _, hlayer, hrest⟩
      rw [ANNChain.realize_cons, ← hlayer.eq_multidimAct_relu]
      exact ExistsReluChainBigMFeasible.eq_realize hrest

/-- Exact equivalence between the layerwise Big-$M$ MIP encoding and `ANNChain.realize relu`
under valid pre-activation bounds. -/
theorem existsReluChainBigMFeasible_iff_eq_realize :
    ∀ {m n : ℕ} {c : ANNChain m n} (b : ReluChainBounds c) (x : Fin m → ℝ) (y : Fin n → ℝ),
      ValidReluChainBoundsAt b x → (ExistsReluChainBigMFeasible b x y ↔ c.realize relu x = y)
  | _, _, _, .single _, _, _, _ => by simp [eq_comm]
  | _, _, _, .cons (head := head) lo hi rest, x, y, hb => by
      rw [validReluChainBoundsAt_cons] at hb
      refine ⟨ExistsReluChainBigMFeasible.eq_realize, fun hreal ↦ ?_⟩
      rw [ANNChain.realize_cons] at hreal
      obtain ⟨delta, hdelta⟩ := (exists_satisfiesReluAffineLayerBigM_iff
        (fun i ↦ (hb.1 i).1) (fun i ↦ (hb.1 i).2)).mpr rfl
      rw [existsReluChainBigMFeasible_cons]
      exact ⟨_, delta, hdelta, (existsReluChainBigMFeasible_iff_eq_realize rest _ y hb.2).mpr hreal⟩

/-- Box-domain specialization of `existsReluChainBigMFeasible_iff_eq_realize`. -/
theorem existsReluChainBigMFeasible_iff_eq_realize_of_mem {m n : ℕ} {c : ANNChain m n}
    {b : ReluChainBounds c} {S : Set (Fin m → ℝ)} (hb : ValidReluChainBoundsOn b S)
    {x : Fin m → ℝ} (hx : x ∈ S) (y : Fin n → ℝ) :
    ExistsReluChainBigMFeasible b x y ↔ c.realize relu x = y :=
  existsReluChainBigMFeasible_iff_eq_realize b x y (hb x hx)

/-- Every `ANNChain` admits valid pre-activation bounds over any nonempty input box `Set.Icc`. -/
theorem exists_validReluChainBoundsOn_Icc :
    ∀ {m n : ℕ} (c : ANNChain m n) (xLo xHi : Fin m → ℝ), (∀ i, xLo i ≤ xHi i) →
      ∃ b : ReluChainBounds c, ValidReluChainBoundsOn b (Set.Icc xLo xHi)
  | _, _, ANNChain.single layer, _, _, _ => ⟨ReluChainBounds.single layer, fun _ _ ↦ by simp⟩
  | m, _, ANNChain.cons (k := k) head tail, xLo, xHi, hbox => by
      let lo : Fin k → ℝ := fun i ↦
        (∑ j : Fin m, min (head.weight i j * xLo j) (head.weight i j * xHi j)) + head.bias i
      let hi : Fin k → ℝ := fun i ↦
        (∑ j : Fin m, max (head.weight i j * xLo j) (head.weight i j * xHi j)) + head.bias i
      have hbox_eval : ∀ x ∈ Set.Icc xLo xHi, ∀ i, lo i ≤ head.eval x i ∧ head.eval x i ≤ hi i := by
        intro x hx i
        have hterm (j : Fin m) :
            min (head.weight i j * xLo j) (head.weight i j * xHi j) ≤ head.weight i j * x j ∧
              head.weight i j * x j ≤ max (head.weight i j * xLo j) (head.weight i j * xHi j) := by
          rcases le_total 0 (head.weight i j) with hw | hw
          · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hx.1 j) hw),
              (mul_le_mul_of_nonneg_left (hx.2 j) hw).trans (le_max_right _ _)⟩
          · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hx.2 j) hw),
              (mul_le_mul_of_nonpos_left (hx.1 j) hw).trans (le_max_left _ _)⟩
        simp only [lo, hi, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
        exact ⟨add_le_add_left (Finset.sum_le_sum fun j _ ↦ (hterm j).1) _,
          add_le_add_left (Finset.sum_le_sum fun j _ ↦ (hterm j).2) _⟩
      have hxLo := hbox_eval xLo ⟨fun _ ↦ le_rfl, hbox⟩
      obtain ⟨rest, hrest⟩ := exists_validReluChainBoundsOn_Icc tail (multidimAct relu lo)
        (multidimAct relu hi) (fun i ↦ max_le_max ((hxLo i).1.trans (hxLo i).2) le_rfl)
      refine ⟨ReluChainBounds.cons lo hi rest, fun x hx ↦ ?_⟩
      rw [validReluChainBoundsAt_cons]
      exact ⟨hbox_eval x hx, hrest _ ⟨fun i ↦ max_le_max (hbox_eval x hx i).1 le_rfl,
        fun i ↦ max_le_max (hbox_eval x hx i).2 le_rfl⟩⟩

/-- Graph of a single bounded ReLU neuron `{(z, a) | L ≤ z ∧ z ≤ U ∧ a = relu z}` in `Fin 2 → ℝ`. -/
def reluNeuronGraph (L U : ℝ) : Set (Fin 2 → ℝ) := {v | L ≤ v 0 ∧ v 0 ≤ U ∧ v 1 = relu (v 0)}
lemma reluNeuronGraph_def (L U : ℝ) :
    reluNeuronGraph L U = {v | L ≤ v 0 ∧ v 0 ≤ U ∧ v 1 = relu (v 0)} := by rfl
@[simp, grind =] lemma mem_reluNeuronGraph_iff {L U : ℝ} {v : Fin 2 → ℝ} :
    v ∈ reluNeuronGraph L U ↔ L ≤ v 0 ∧ v 0 ≤ U ∧ v 1 = relu (v 0) := by rfl
lemma reluNeuronGraph_nonempty_iff (L U : ℝ) : (reluNeuronGraph L U).Nonempty ↔ L ≤ U :=
  ⟨fun ⟨_, hL, hU, _⟩ ↦ hL.trans hU, fun hLU ↦ ⟨![L, relu L], le_rfl, hLU, rfl⟩⟩

/-- For any rational bounds `L, U : ℚ`, `reluNeuronGraph L U` is `IsMilpRepresentable`. -/
theorem isMilpRepresentable_reluNeuronGraph (L U : ℚ) :
    IsMilpRepresentable (reluNeuronGraph (L : ℝ) (U : ℝ)) := by
  let Aq : Matrix (Fin 8) (Fin 2 ⊕ Fin 0 ⊕ Fin 1) ℚ := Matrix.of fun row col ↦
    match row, col with
    | 0, Sum.inr (Sum.inr 0) => -1 | 1, Sum.inr (Sum.inr 0) => 1
    | 2, Sum.inl 1 => -1 | 3, Sum.inl 0 => 1 | 3, Sum.inl 1 => -1
    | 4, Sum.inl 0 => -1 | 4, Sum.inl 1 => 1 | 4, Sum.inr (Sum.inr 0) => -L
    | 5, Sum.inl 1 => 1 | 5, Sum.inr (Sum.inr 0) => -U
    | 6, Sum.inl 0 => -1 | 7, Sum.inl 0 => 1 | _, _ => 0
  let A : Matrix (Fin 8) (Fin 2 ⊕ Fin 0 ⊕ Fin 1) ℝ := Aq.map (Rat.cast : ℚ → ℝ)
  let b : Fin 8 → ℝ := ![0, 1, 0, 0, -(L : ℝ), 0, -(L : ℝ), (U : ℝ)]
  have hmul (w : (Fin 2 ⊕ Fin 0 ⊕ Fin 1) → ℝ) :
      A *ᵥ w = ![-w (Sum.inr (Sum.inr 0)), w (Sum.inr (Sum.inr 0)), -w (Sum.inl 1),
        w (Sum.inl 0) - w (Sum.inl 1),
        -w (Sum.inl 0) + w (Sum.inl 1) - (L : ℝ) * w (Sum.inr (Sum.inr 0)),
        w (Sum.inl 1) - (U : ℝ) * w (Sum.inr (Sum.inr 0)),
        -w (Sum.inl 0), w (Sum.inl 0)] := by
    ext row; fin_cases row <;> simp [A, Aq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  refine ⟨0, 1, 8, A, b, ⟨Aq, rfl⟩, ?_⟩
  ext v; simp only [mem_reluNeuronGraph_iff, Set.mem_image, mem_mixedIntFeasibleSet_iff]
  constructor
  · rintro ⟨hL, hU, ha⟩
    obtain ⟨delta, hsat⟩ := (exists_satisfiesReluNeuronBigM_iff_eq_relu hL hU).mpr ha
    let w : (Fin 2 ⊕ Fin 0 ⊕ Fin 1) → ℝ := Sum.elim v (Sum.elim Fin.elim0 fun _ ↦ delta)
    refine ⟨w, ⟨fun row ↦ ?_, ?_⟩, ?_⟩
    · rw [hmul w]; rcases hsat with ⟨ha0, hza, hzL, haU, hbin⟩
      have hd0 := hbin.nonneg; have hd1 := hbin.le_one
      fin_cases row <;> simp [b, w] <;> linarith
    · rintro _ ⟨k, rfl⟩
      rcases hsat.2.2.2.2 with h0 | h1 <;> [exact ⟨0, by simp [w, h0]⟩; exact ⟨1, by simp [w, h1]⟩]
    · ext i; fin_cases i <;> rfl
  · rintro ⟨w, ⟨hwA, hwInt⟩, rfl⟩
    rw [hmul w] at hwA
    have h0 : 0 ≤ w (Sum.inr (Sum.inr 0)) := by simpa [b] using hwA 0
    have h1 : w (Sum.inr (Sum.inr 0)) ≤ 1 := by simpa [b] using hwA 1
    have h2 : 0 ≤ w (Sum.inl 1) := by simpa [b] using hwA 2
    have h3 : w (Sum.inl 0) ≤ w (Sum.inl 1) := by simpa [b] using hwA 3
    have h4 : -w (Sum.inl 0) + w (Sum.inl 1) - (L : ℝ) * w (Sum.inr (Sum.inr 0)) ≤ -(L : ℝ) :=
      by simpa [b] using hwA 4
    have h5 : w (Sum.inl 1) - (U : ℝ) * w (Sum.inr (Sum.inr 0)) ≤ 0 := by simpa [b] using hwA 5
    have h6 : (L : ℝ) ≤ w (Sum.inl 0) := by simpa [b] using hwA 6
    have h7 : w (Sum.inl 0) ≤ (U : ℝ) := by simpa [b] using hwA 7
    obtain ⟨z, hz⟩ := hwInt (Sum.inr (Sum.inr 0)) ⟨0, rfl⟩
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ h0 : (0 : ℝ) ≤ (z : ℝ))
    have hz1 : z ≤ 1 := by exact_mod_cast (hz ▸ h1 : (z : ℝ) ≤ 1)
    have hbin : IsBinary (w (Sum.inr (Sum.inr 0))) := by
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [left; right] <;> simpa using hz.symm
    exact ⟨h6, h7, (show SatisfiesReluNeuronBigM (w (Sum.inl 1)) (w (Sum.inl 0)) (L : ℝ) (U : ℝ)
      (w (Sum.inr (Sum.inr 0))) from ⟨h2, h3, by linarith, by linarith, hbin⟩).eq_relu⟩

end ReluNeuralNetworks

/-! ### 2. Tree Ensembles and Linear-Model Decision Trees -/

section TreeEnsemblesAndLMDTs

/-- Axis-aligned threshold decision tree with split nodes `(feat, thrIdx)` encoding
`x feat < v feat thrIdx` (left branch) vs `v feat thrIdx ≤ x feat` (right branch). -/
inductive ThresholdTree (ι LeafOut : Type*) : Type _
  | leaf (out : LeafOut) : ThresholdTree ι LeafOut
  | split (feat : ι) (thrIdx : ℕ) (left right : ThresholdTree ι LeafOut) :
      ThresholdTree ι LeafOut

namespace ThresholdTree

/-- Set of root-to-leaf boolean paths (`false` = left, `true` = right) in a `ThresholdTree`. -/
def leaves {ι LeafOut : Type*} : ThresholdTree ι LeafOut → Finset (List Bool)
  | leaf _ => {[]}
  | split _ _ left right => left.leaves.image (false :: ·) ∪ right.leaves.image (true :: ·)
@[simp, grind =] lemma leaves_leaf {ι LeafOut : Type*} (out : LeafOut) :
    (leaf out : ThresholdTree ι LeafOut).leaves = {[]} := by rfl
@[simp, grind =] lemma leaves_split {ι LeafOut : Type*} (feat : ι) (thrIdx : ℕ)
    (left right : ThresholdTree ι LeafOut) : (split feat thrIdx left right).leaves =
      left.leaves.image (false :: ·) ∪ right.leaves.image (true :: ·) := by rfl

lemma leaves_nonempty {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut) : t.leaves.Nonempty := by
  induction t with
  | leaf _ => exact ⟨[], Finset.mem_singleton_self []⟩
  | split _ _ _ _ ihL _ =>
      obtain ⟨ℓ, hℓ⟩ := ihL
      exact ⟨false :: ℓ, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hℓ)⟩

private lemma sum_image_cons (b : Bool) (s : Finset (List Bool)) (f : List Bool → ℝ) :
    ∑ ℓ ∈ s.image (b :: ·), f ℓ = ∑ ℓ ∈ s, f (b :: ℓ) :=
  Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)

lemma sum_leaves_split {ι LeafOut : Type*} (feat : ι) (thrIdx : ℕ)
    (left right : ThresholdTree ι LeafOut) (f : List Bool → ℝ) :
    ∑ ℓ ∈ (split feat thrIdx left right).leaves, f ℓ =
      (∑ ℓ ∈ left.leaves, f (false :: ℓ)) + ∑ ℓ ∈ right.leaves, f (true :: ℓ) := by
  have hdisj : Disjoint (left.leaves.image (false :: ·)) (right.leaves.image (true :: ·)) := by
    rw [Finset.disjoint_left]; intro _ h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
    exact Bool.noConfusion (List.cons.inj h).1
  rw [leaves_split, Finset.sum_union hdisj, sum_image_cons, sum_image_cons]

/-- List of internal split descriptors `(path, feat, thrIdx)` of a `ThresholdTree`. -/
def splits {ι LeafOut : Type*} : ThresholdTree ι LeafOut → List (List Bool × ι × ℕ)
  | leaf _ => []
  | split feat thrIdx left right => ([], feat, thrIdx) ::
      (left.splits.map (fun s ↦ (false :: s.1, s.2)) ++
        right.splits.map (fun s ↦ (true :: s.1, s.2)))
@[simp, grind =] lemma splits_leaf {ι LeafOut : Type*} (out : LeafOut) :
    (leaf out : ThresholdTree ι LeafOut).splits = [] := by rfl
@[simp, grind =] lemma splits_split {ι LeafOut : Type*} (feat : ι) (thrIdx : ℕ)
    (left right : ThresholdTree ι LeafOut) : (split feat thrIdx left right).splits =
      ([], feat, thrIdx) :: (left.splits.map (fun s ↦ (false :: s.1, s.2)) ++
        right.splits.map (fun s ↦ (true :: s.1, s.2))) := by rfl

/-- Leaf paths in the left subtree of internal node path `p`. -/
def leftLeavesAt {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut) (p : List Bool) :
    Finset (List Bool) := t.leaves.filter (fun ℓ ↦ p ++ [false] <+: ℓ)
/-- Leaf paths in the right subtree of internal node path `p`. -/
def rightLeavesAt {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut) (p : List Bool) :
    Finset (List Bool) := t.leaves.filter (fun ℓ ↦ p ++ [true] <+: ℓ)
lemma leftLeavesAt_def {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut) (p : List Bool) :
    t.leftLeavesAt p = t.leaves.filter (fun ℓ ↦ p ++ [false] <+: ℓ) := by rfl
lemma rightLeavesAt_def {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut) (p : List Bool) :
    t.rightLeavesAt p = t.leaves.filter (fun ℓ ↦ p ++ [true] <+: ℓ) := by rfl
lemma leftLeavesAt_subset_leaves {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut)
    (p : List Bool) : t.leftLeavesAt p ⊆ t.leaves := Finset.filter_subset _ _
lemma rightLeavesAt_subset_leaves {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut)
    (p : List Bool) : t.rightLeavesAt p ⊆ t.leaves := Finset.filter_subset _ _

private lemma filter_prefix_split {ι LeafOut : Type*} (b₀ : Bool) (feat : ι) (thrIdx : ℕ)
    (left right : ThresholdTree ι LeafOut) (q : List Bool) :
    (split feat thrIdx left right).leaves.filter (fun ℓ ↦ b₀ :: q <+: ℓ) =
      ((cond b₀ right left).leaves.filter (fun ℓ ↦ q <+: ℓ)).image (b₀ :: ·) := by
  ext ℓ; cases b₀ <;> simp only [Finset.mem_filter, leaves_split, Finset.mem_union,
    Finset.mem_image, cond] <;> constructor
  · rintro ⟨⟨a, ha, rfl⟩ | ⟨a, _, rfl⟩, ⟨r, hr⟩⟩
    · exact ⟨a, ⟨ha, r, by simpa using hr⟩, rfl⟩
    · simp at hr
  · rintro ⟨a, ⟨ha, r, hr⟩, rfl⟩; exact ⟨Or.inl ⟨a, ha, rfl⟩, ⟨r, by simpa using hr⟩⟩
  · rintro ⟨⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩, ⟨r, hr⟩⟩
    · simp at hr
    · exact ⟨a, ⟨ha, r, by simpa using hr⟩, rfl⟩
  · rintro ⟨a, ⟨ha, r, hr⟩, rfl⟩; exact ⟨Or.inr ⟨a, ha, rfl⟩, ⟨r, by simpa using hr⟩⟩

private lemma leavesAt_split_nil {ι LeafOut : Type*} (f : ι) (j : ℕ)
    (l r : ThresholdTree ι LeafOut) :
    (split f j l r).leftLeavesAt [] = l.leaves.image (false :: ·) ∧
    (split f j l r).rightLeavesAt [] = r.leaves.image (true :: ·) :=
  ⟨by simpa [leftLeavesAt_def] using filter_prefix_split false f j l r [],
   by simpa [rightLeavesAt_def] using filter_prefix_split true f j l r []⟩

private lemma leavesAt_split_cons {ι LeafOut : Type*} (b : Bool) (f : ι) (j : ℕ)
    (l r : ThresholdTree ι LeafOut) (p : List Bool) :
    (split f j l r).leftLeavesAt (b :: p) = ((cond b r l).leftLeavesAt p).image (b :: ·) ∧
    (split f j l r).rightLeavesAt (b :: p) = ((cond b r l).rightLeavesAt p).image (b :: ·) :=
  ⟨by simpa [leftLeavesAt_def] using filter_prefix_split b f j l r (p ++ [false]),
   by simpa [rightLeavesAt_def] using filter_prefix_split b f j l r (p ++ [true])⟩

/-- Root-to-leaf path followed by `x` under threshold table `v` (`x i < v i j` left, else right). -/
noncomputable def routedLeaf {ι LeafOut : Type*} :
    ThresholdTree ι LeafOut → (ι → ℕ → ℝ) → (ι → ℝ) → List Bool
  | leaf _, _, _ => []
  | split feat thrIdx left right, v, x =>
      if x feat < v feat thrIdx then false :: left.routedLeaf v x
      else true :: right.routedLeaf v x
@[simp, grind =] lemma routedLeaf_leaf {ι LeafOut : Type*} (out : LeafOut)
    (v : ι → ℕ → ℝ) (x : ι → ℝ) : (leaf out).routedLeaf v x = [] := by rfl
@[simp, grind =] lemma routedLeaf_split {ι LeafOut : Type*} (feat : ι) (thrIdx : ℕ)
    (left right : ThresholdTree ι LeafOut) (v : ι → ℕ → ℝ) (x : ι → ℝ) :
    (split feat thrIdx left right).routedLeaf v x =
      if x feat < v feat thrIdx then false :: left.routedLeaf v x
      else true :: right.routedLeaf v x := by rfl

lemma routedLeaf_mem_leaves {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut)
    (v : ι → ℕ → ℝ) (x : ι → ℝ) : t.routedLeaf v x ∈ t.leaves := by
  induction t with
  | leaf _ => exact Finset.mem_singleton_self []
  | split _ _ _ _ ihL ihR =>
      rw [routedLeaf_split, leaves_split]; split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ihL)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ihR)

/-- Prediction value at the routed leaf of `t` for feature vector `x` under thresholds `v`. -/
noncomputable def eval {ι LeafOut : Type*} :
    ThresholdTree ι LeafOut → (ι → ℕ → ℝ) → (ι → ℝ) → LeafOut
  | leaf out, _, _ => out
  | split feat thrIdx left right, v, x =>
      if x feat < v feat thrIdx then left.eval v x else right.eval v x
@[simp, grind =] lemma eval_leaf {ι LeafOut : Type*} (out : LeafOut)
    (v : ι → ℕ → ℝ) (x : ι → ℝ) : (leaf out).eval v x = out := by rfl
@[simp, grind =] lemma eval_split {ι LeafOut : Type*} (feat : ι) (thrIdx : ℕ)
    (left right : ThresholdTree ι LeafOut) (v : ι → ℕ → ℝ) (x : ι → ℝ) :
    (split feat thrIdx left right).eval v x =
      if x feat < v feat thrIdx then left.eval v x else right.eval v x := by rfl

/-- Leaf-output lookup along a path `ℓ : List Bool`, falling back to `d` off valid leaf paths. -/
def leafOutD {ι LeafOut : Type*} (d : LeafOut) :
    ThresholdTree ι LeafOut → List Bool → LeafOut
  | leaf out, _ => out
  | split _ _ left right, b :: bs => if b then right.leafOutD d bs else left.leafOutD d bs
  | split _ _ _ _, [] => d
@[simp, grind =] lemma leafOutD_leaf {ι LeafOut : Type*} (d out : LeafOut) (ℓ : List Bool) :
    (leaf out : ThresholdTree ι LeafOut).leafOutD d ℓ = out := by rfl
@[simp, grind =] lemma leafOutD_split_cons_false {ι LeafOut : Type*} (d : LeafOut) (feat : ι)
    (thrIdx : ℕ) (left right : ThresholdTree ι LeafOut) (ℓ : List Bool) :
    (split feat thrIdx left right).leafOutD d (false :: ℓ) = left.leafOutD d ℓ := by rfl
@[simp, grind =] lemma leafOutD_split_cons_true {ι LeafOut : Type*} (d : LeafOut) (feat : ι)
    (thrIdx : ℕ) (left right : ThresholdTree ι LeafOut) (ℓ : List Bool) :
    (split feat thrIdx left right).leafOutD d (true :: ℓ) = right.leafOutD d ℓ := by rfl
@[simp, grind =] lemma leafOutD_routedLeaf {ι LeafOut : Type*} (d : LeafOut)
    (t : ThresholdTree ι LeafOut) (v : ι → ℕ → ℝ) (x : ι → ℝ) :
    t.leafOutD d (t.routedLeaf v x) = t.eval v x := by
  induction t with
  | leaf _ => rfl
  | split _ _ _ _ ihL ihR => rw [routedLeaf_split, eval_split]; split_ifs <;> simp [ihL, ihR]

end ThresholdTree

/-- Consistency of binary threshold indicators `w : ι → ℕ → ℝ` with `x` and `v`:
`w i j ∈ {0, 1}` and `w i j = 1 ↔ x i < v i j`. -/
def IsThresholdConsistent {ι : Type*} (v : ι → ℕ → ℝ) (x : ι → ℝ) (w : ι → ℕ → ℝ) : Prop :=
  ∀ i j, IsBinary (w i j) ∧ (w i j = 1 ↔ x i < v i j)
lemma isThresholdConsistent_def {ι : Type*} (v : ι → ℕ → ℝ) (x : ι → ℝ) (w : ι → ℕ → ℝ) :
    IsThresholdConsistent v x w = (∀ i j, IsBinary (w i j) ∧ (w i j = 1 ↔ x i < v i j)) := by rfl
@[simp, grind =] lemma isThresholdConsistent_iff {ι : Type*} {v : ι → ℕ → ℝ} {x : ι → ℝ}
    {w : ι → ℕ → ℝ} :
    IsThresholdConsistent v x w ↔ ∀ i j, IsBinary (w i j) ∧ (w i j = 1 ↔ x i < v i j) := by rfl

/-- Every feature vector and threshold table admit a consistent indicator assignment `w`. -/
theorem IsThresholdConsistent.exists {ι : Type*} (v : ι → ℕ → ℝ) (x : ι → ℝ) :
    ∃ w : ι → ℕ → ℝ, IsThresholdConsistent v x w := by
  classical
  refine ⟨fun i j ↦ if x i < v i j then 1 else 0, fun i j ↦ ⟨isBinary_ite _, ?_⟩⟩
  dsimp only; split_ifs with h <;> simp [h]
lemma IsThresholdConsistent.eq_ite {ι : Type*} {v : ι → ℕ → ℝ} {x : ι → ℝ} {w : ι → ℕ → ℝ}
    (hw : IsThresholdConsistent v x w) (i : ι) (j : ℕ) [Decidable (x i < v i j)] :
    w i j = if x i < v i j then 1 else 0 := by
  obtain ⟨hbin, hiff⟩ := hw i j
  split_ifs with h
  · exact hiff.mpr h
  · exact hbin.eq_zero_of_ne_one fun h1 ↦ h (hiff.mp h1)

/-- Monotonicity of threshold indicators across ordered thresholds (`v i j ≤ v i (j + 1)`). -/
theorem IsThresholdConsistent.mono {ι : Type*} {v : ι → ℕ → ℝ} {x : ι → ℝ} {w : ι → ℕ → ℝ}
    (hw : IsThresholdConsistent v x w) (hv : ∀ i j, v i j ≤ v i (j + 1)) (i : ι) (j : ℕ) :
    w i j ≤ w i (j + 1) := by
  obtain ⟨hbin0, hiff0⟩ := hw i j; obtain ⟨hbin1, hiff1⟩ := hw i (j + 1)
  rcases hbin0 with h0 | h0
  · rw [h0]; exact hbin1.nonneg
  · rw [h0, hiff1.mpr (lt_of_lt_of_le (hiff0.mp h0) (hv i j))]

/-- Leaf-selection MIP formulation for a single `ThresholdTree`. -/
def SatisfiesTreeLeafMIP {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut)
    (w : ι → ℕ → ℝ) (r : List Bool → ℝ) : Prop :=
  (∀ ℓ ∈ t.leaves, IsBinary (r ℓ)) ∧ (∑ ℓ ∈ t.leaves, r ℓ = 1) ∧
  ∀ s ∈ t.splits,
    (∑ ℓ ∈ t.leftLeavesAt s.1, r ℓ ≤ w s.2.1 s.2.2) ∧
    (∑ ℓ ∈ t.rightLeavesAt s.1, r ℓ ≤ 1 - w s.2.1 s.2.2)
lemma satisfiesTreeLeafMIP_def {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut)
    (w : ι → ℕ → ℝ) (r : List Bool → ℝ) : SatisfiesTreeLeafMIP t w r =
      ((∀ ℓ ∈ t.leaves, IsBinary (r ℓ)) ∧ (∑ ℓ ∈ t.leaves, r ℓ = 1) ∧
      ∀ s ∈ t.splits, (∑ ℓ ∈ t.leftLeavesAt s.1, r ℓ ≤ w s.2.1 s.2.2) ∧
        (∑ ℓ ∈ t.rightLeavesAt s.1, r ℓ ≤ 1 - w s.2.1 s.2.2)) := by rfl
@[simp, grind =] lemma satisfiesTreeLeafMIP_iff {ι LeafOut : Type*} {t : ThresholdTree ι LeafOut}
    {w : ι → ℕ → ℝ} {r : List Bool → ℝ} : SatisfiesTreeLeafMIP t w r ↔
      (∀ ℓ ∈ t.leaves, IsBinary (r ℓ)) ∧ (∑ ℓ ∈ t.leaves, r ℓ = 1) ∧
      ∀ s ∈ t.splits, (∑ ℓ ∈ t.leftLeavesAt s.1, r ℓ ≤ w s.2.1 s.2.2) ∧
        (∑ ℓ ∈ t.rightLeavesAt s.1, r ℓ ≤ 1 - w s.2.1 s.2.2) := by rfl

private lemma satisfiesTreeLeafMIP_congr {ι LeafOut : Type*} (t : ThresholdTree ι LeafOut)
    {w : ι → ℕ → ℝ} {r₁ r₂ : List Bool → ℝ} (h : ∀ ℓ ∈ t.leaves, r₁ ℓ = r₂ ℓ) :
    SatisfiesTreeLeafMIP t w r₁ ↔ SatisfiesTreeLeafMIP t w r₂ := by
  have hsub : ∀ p ⊆ t.leaves, ∑ ℓ ∈ p, r₁ ℓ = ∑ ℓ ∈ p, r₂ ℓ :=
    fun _ hp ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ h ℓ (hp hℓ)
  simp only [satisfiesTreeLeafMIP_iff]
  refine and_congr ⟨fun hr ℓ hℓ ↦ h ℓ hℓ ▸ hr ℓ hℓ, fun hr ℓ hℓ ↦ h ℓ hℓ ▸ hr ℓ hℓ⟩
    (and_congr (by rw [Finset.sum_congr rfl h]) ⟨fun hs s hm ↦ ?_, fun hs s hm ↦ ?_⟩)
  · rw [← hsub _ (t.leftLeavesAt_subset_leaves _), ← hsub _ (t.rightLeavesAt_subset_leaves _)]
    exact hs s hm
  · rw [hsub _ (t.leftLeavesAt_subset_leaves _), hsub _ (t.rightLeavesAt_subset_leaves _)]
    exact hs s hm

/-- The one-hot indicator of the routed leaf `t.routedLeaf v x` satisfies `SatisfiesTreeLeafMIP`. -/
theorem indicator_satisfiesTreeLeafMIP {ι LeafOut : Type*} {v : ι → ℕ → ℝ} {x : ι → ℝ}
    {w : ι → ℕ → ℝ} (hw : IsThresholdConsistent v x w) (t : ThresholdTree ι LeafOut) :
    SatisfiesTreeLeafMIP t w (fun ℓ ↦ if ℓ = t.routedLeaf v x then 1 else 0) := by
  classical
  induction t with
  | leaf _ => exact ⟨fun _ _ ↦ isBinary_ite _, by simp, fun _ hs ↦ by simp at hs⟩
  | split feat thrIdx left right ihL ihR =>
      refine ⟨fun _ _ ↦ isBinary_ite _, ?_, fun s hs ↦ ?_⟩
      · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr
          fun h ↦ absurd (ThresholdTree.routedLeaf_mem_leaves _ v x) h]
      · rw [ThresholdTree.splits_split, List.mem_cons] at hs
        have hw_bin := (hw s.2.1 s.2.2).1
        rcases hs with rfl | hs
        · obtain ⟨hL, hR⟩ := ThresholdTree.leavesAt_split_nil feat thrIdx left right
          rw [hL, hR, ThresholdTree.sum_image_cons, ThresholdTree.sum_image_cons,
            ThresholdTree.routedLeaf_split]
          split_ifs with hlt
          · simp [(hw feat thrIdx).2.mpr hlt, left.routedLeaf_mem_leaves]
          · have hw0 := (hw feat thrIdx).1.eq_zero_of_ne_one fun h1 ↦
              hlt ((hw feat thrIdx).2.mp h1)
            simp [hw0, right.routedLeaf_mem_leaves]
        · rw [List.mem_append, List.mem_map, List.mem_map] at hs
          rcases hs with ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
          · obtain ⟨hL, hR⟩ := ThresholdTree.leavesAt_split_cons false feat thrIdx left right s'.1
            rw [hL, hR, ThresholdTree.sum_image_cons, ThresholdTree.sum_image_cons,
              ThresholdTree.routedLeaf_split]
            split_ifs with hlt
            · simpa [List.cons.injEq] using ihL.2.2 s' hs'
            · simp [hw_bin.nonneg, sub_nonneg.mpr hw_bin.le_one]
          · obtain ⟨hL, hR⟩ := ThresholdTree.leavesAt_split_cons true feat thrIdx left right s'.1
            rw [hL, hR, ThresholdTree.sum_image_cons, ThresholdTree.sum_image_cons,
              ThresholdTree.routedLeaf_split]
            split_ifs with hlt
            · simp [hw_bin.nonneg, sub_nonneg.mpr hw_bin.le_one]
            · simpa [List.cons.injEq] using ihR.2.2 s' hs'

private lemma satisfiesTreeLeafMIP_split_child {ι LeafOut : Type*} (b : Bool) {f : ι} {j : ℕ}
    {l r : ThresholdTree ι LeafOut} {w : ι → ℕ → ℝ} {val : List Bool → ℝ}
    (hr : SatisfiesTreeLeafMIP (ThresholdTree.split f j l r) w val)
    (hsum : ∑ ℓ ∈ (cond b r l).leaves, val (b :: ℓ) = 1) :
    SatisfiesTreeLeafMIP (cond b r l) w (fun ℓ ↦ val (b :: ℓ)) := by
  refine ⟨fun ℓ hℓ ↦ hr.1 _ ?_, hsum, fun s hs ↦ ?_⟩
  · cases b <;> [exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hℓ);
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hℓ)]
  · have hmem : (b :: s.1, s.2) ∈ (ThresholdTree.split f j l r).splits := by
      rw [ThresholdTree.splits_split]; apply List.mem_cons_of_mem
      cases b <;> [exact List.mem_append_left _ (List.mem_map_of_mem hs);
        exact List.mem_append_right _ (List.mem_map_of_mem hs)]
    obtain ⟨hl, hr'⟩ := ThresholdTree.leavesAt_split_cons b f j l r s.1
    simpa [hl, hr', ThresholdTree.sum_image_cons] using hr.2.2 (b :: s.1, s.2) hmem

/-- **Leaf-Selection MIP Exactness Theorem.** Under `IsThresholdConsistent v x w`,
`SatisfiesTreeLeafMIP t w r` holds iff `r` is the one-hot indicator of `t.routedLeaf v x`. -/
theorem satisfiesTreeLeafMIP_iff_eq_indicator {ι LeafOut : Type*}
    {v : ι → ℕ → ℝ} {x : ι → ℝ} {w : ι → ℕ → ℝ} (hw : IsThresholdConsistent v x w)
    (t : ThresholdTree ι LeafOut) (r : List Bool → ℝ) : SatisfiesTreeLeafMIP t w r ↔
      ∀ ℓ ∈ t.leaves, r ℓ = if ℓ = t.routedLeaf v x then 1 else 0 := by
  classical
  refine ⟨fun hr ↦ ?_, fun hind ↦
    (satisfiesTreeLeafMIP_congr t hind).mpr (indicator_satisfiesTreeLeafMIP hw t)⟩
  induction t generalizing r with
  | leaf _ => rintro ℓ hℓ; rw [ThresholdTree.leaves_leaf, Finset.mem_singleton] at hℓ
              subst hℓ; simpa using hr.2.1
  | split feat thrIdx left right ihL ihR =>
      have hr' := hr; rcases hr with ⟨hbin, hsum, hsplits⟩
      rw [ThresholdTree.sum_leaves_split] at hsum
      obtain ⟨hLn, hRn⟩ := ThresholdTree.leavesAt_split_nil feat thrIdx left right
      have hroot := hsplits ([], feat, thrIdx) (by simp)
      rw [hLn, hRn, ThresholdTree.sum_image_cons, ThresholdTree.sum_image_cons] at hroot
      have hbinL : ∀ ℓ ∈ left.leaves, IsBinary (r (false :: ℓ)) :=
        fun ℓ hℓ ↦ hbin _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hℓ))
      have hbinR : ∀ ℓ ∈ right.leaves, IsBinary (r (true :: ℓ)) :=
        fun ℓ hℓ ↦ hbin _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hℓ))
      have hnnL := Finset.sum_nonneg fun ℓ hℓ ↦ (hbinL ℓ hℓ).nonneg
      have hnnR := Finset.sum_nonneg fun ℓ hℓ ↦ (hbinR ℓ hℓ).nonneg
      rw [ThresholdTree.routedLeaf_split]; split_ifs with hlt
      · have hw1 : w feat thrIdx = 1 := (hw feat thrIdx).2.mpr hlt
        have hR0 : ∑ ℓ ∈ right.leaves, r (true :: ℓ) = 0 := le_antisymm (by linarith [hroot.2]) hnnR
        have hR_each := (Finset.sum_eq_zero_iff_of_nonneg fun ℓ hℓ ↦ (hbinR ℓ hℓ).nonneg).mp hR0
        have hL_each := ihL _ (satisfiesTreeLeafMIP_split_child false hr'
          (show ∑ ℓ ∈ left.leaves, r (false :: ℓ) = 1 by linarith))
        intro ℓ hℓ; rcases Finset.mem_union.mp hℓ with h | h
        · rcases Finset.mem_image.mp h with ⟨ℓ', hℓ', rfl⟩
          simpa [List.cons.injEq] using hL_each ℓ' hℓ'
        · rcases Finset.mem_image.mp h with ⟨ℓ', hℓ', rfl⟩; simp [hR_each ℓ' hℓ']
      · have hw0 : w feat thrIdx = 0 :=
          (hw feat thrIdx).1.eq_zero_of_ne_one fun h1 ↦ hlt ((hw feat thrIdx).2.mp h1)
        have hL0 : ∑ ℓ ∈ left.leaves, r (false :: ℓ) = 0 := le_antisymm (by linarith [hroot.1]) hnnL
        have hL_each := (Finset.sum_eq_zero_iff_of_nonneg fun ℓ hℓ ↦ (hbinL ℓ hℓ).nonneg).mp hL0
        have hR_each := ihR _ (satisfiesTreeLeafMIP_split_child true hr'
          (show ∑ ℓ ∈ right.leaves, r (true :: ℓ) = 1 by linarith))
        intro ℓ hℓ; rcases Finset.mem_union.mp hℓ with h | h
        · rcases Finset.mem_image.mp h with ⟨ℓ', hℓ', rfl⟩; simp [hL_each ℓ' hℓ']
        · rcases Finset.mem_image.mp h with ⟨ℓ', hℓ', rfl⟩
          simpa [List.cons.injEq] using hR_each ℓ' hℓ'

/-- Under `IsThresholdConsistent` and `SatisfiesTreeLeafMIP`, any leaf-weighted sum reduces to the
value at `t.routedLeaf v x`. -/
theorem thresholdTree_leafSum_eq {ι LeafOut : Type*} {v : ι → ℕ → ℝ} {x : ι → ℝ}
    {w : ι → ℕ → ℝ} (hw : IsThresholdConsistent v x w) (t : ThresholdTree ι LeafOut)
    {r : List Bool → ℝ} (hr : SatisfiesTreeLeafMIP t w r) (f : List Bool → ℝ) :
    ∑ ℓ ∈ t.leaves, r ℓ * f ℓ = f (t.routedLeaf v x) := by
  classical
  have hind := (satisfiesTreeLeafMIP_iff_eq_indicator hw t r).mp hr
  rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hind ℓ hℓ], Finset.sum_eq_single (t.routedLeaf v x)]
  · simp
  · intro _ _ hne; simp [hne]
  · intro hnot; exact absurd (t.routedLeaf_mem_leaves v x) hnot

/-- Constant-leaf specialization of `thresholdTree_leafSum_eq`. -/
theorem thresholdTree_leafSum_eq_eval {ι : Type*} {v : ι → ℕ → ℝ} {x : ι → ℝ}
    {w : ι → ℕ → ℝ} (hw : IsThresholdConsistent v x w) (t : ThresholdTree ι ℝ)
    {r : List Bool → ℝ} (hr : SatisfiesTreeLeafMIP t w r) :
    ∑ ℓ ∈ t.leaves, r ℓ * t.leafOutD 0 ℓ = t.eval v x := by
  simpa using thresholdTree_leafSum_eq hw t hr (t.leafOutD 0)

/-- Weighted tree ensemble exactness (covering GBT stage weights and uniform RF weights). -/
theorem thresholdEnsemble_weighted_sum_eq {E ι : Type*} [Fintype E] {v : ι → ℕ → ℝ}
    {x : ι → ℝ} {w : ι → ℕ → ℝ} (hw : IsThresholdConsistent v x w)
    (trees : E → ThresholdTree ι ℝ) (weights : E → ℝ) (r : E → List Bool → ℝ)
    (hr : ∀ e : E, SatisfiesTreeLeafMIP (trees e) w (r e)) :
    ∑ e : E, weights e * ∑ ℓ ∈ (trees e).leaves, r e ℓ * (trees e).leafOutD 0 ℓ =
      ∑ e : E, weights e * (trees e).eval v x :=
  Finset.sum_congr rfl fun e _ ↦ by rw [thresholdTree_leafSum_eq_eval hw (trees e) (hr e)]

/-- Evaluation of a linear-model decision tree (LMDT) with affine leaves `(a, b)`. -/
noncomputable def evalLMDT {ι : Type*} [Fintype ι] (t : ThresholdTree ι ((ι → ℝ) × ℝ))
    (v : ι → ℕ → ℝ) (x : ι → ℝ) : ℝ := (t.eval v x).1 ⬝ᵥ x + (t.eval v x).2
lemma evalLMDT_def {ι : Type*} [Fintype ι] (t : ThresholdTree ι ((ι → ℝ) × ℝ))
    (v : ι → ℕ → ℝ) (x : ι → ℝ) : evalLMDT t v x = (t.eval v x).1 ⬝ᵥ x + (t.eval v x).2 := by rfl
@[simp, grind =] lemma evalLMDT_apply {ι : Type*} [Fintype ι]
    (t : ThresholdTree ι ((ι → ℝ) × ℝ)) (v : ι → ℕ → ℝ) (x : ι → ℝ) :
    evalLMDT t v x = (t.eval v x).1 ⬝ᵥ x + (t.eval v x).2 := by rfl

/-- Exactness of the leaf-selection MIP representation for linear-model decision trees. -/
theorem lmdt_leafSum_eq_evalLMDT {ι : Type*} [Fintype ι] {v : ι → ℕ → ℝ} {x : ι → ℝ}
    {w : ι → ℕ → ℝ} (hw : IsThresholdConsistent v x w) (t : ThresholdTree ι ((ι → ℝ) × ℝ))
    {r : List Bool → ℝ} (hr : SatisfiesTreeLeafMIP t w r) :
    ∑ ℓ ∈ t.leaves, r ℓ * ((t.leafOutD (0, 0) ℓ).1 ⬝ᵥ x + (t.leafOutD (0, 0) ℓ).2) =
      evalLMDT t v x := by
  simpa [evalLMDT_apply] using thresholdTree_leafSum_eq hw t hr
    (fun ℓ ↦ (t.leafOutD (0, 0) ℓ).1 ⬝ᵥ x + (t.leafOutD (0, 0) ℓ).2)

end TreeEnsemblesAndLMDTs

/-! ### 3. Bridge to Complete Axis-Aligned `ObliqueDecisionTree` and `TreeEnsemble` -/
section ObliqueTreeBridge
/-- Convert a boolean path `p : List Bool` starting at breadth-first node `t` to node index. -/
def pathToNode : ℕ → List Bool → ℕ
  | t, [] => t
  | t, false :: p => pathToNode (leftChild t) p
  | t, true :: p => pathToNode (rightChild t) p
@[simp, grind =] lemma pathToNode_nil (t : ℕ) : pathToNode t [] = t := by rfl
@[simp, grind =] lemma pathToNode_cons_false (t : ℕ) (p : List Bool) :
    pathToNode t (false :: p) = pathToNode (leftChild t) p := by rfl
@[simp, grind =] lemma pathToNode_cons_true (t : ℕ) (p : List Bool) :
    pathToNode t (true :: p) = pathToNode (rightChild t) p := by rfl

/-- Coordinate feature selected at internal node `t ∈ branchNodes T.depth`. -/
noncomputable def obliqueNodeFeature {J R : Type*} [DecidableEq J] [Semiring R]
    (T : ObliqueDecisionTree J R) (hT : T.IsAxisAligned) {t : ℕ}
    (ht : t ∈ branchNodes T.depth) : J := Classical.choose (hT t ht)
lemma weight_obliqueNodeFeature {J R : Type*} [DecidableEq J] [Semiring R]
    (T : ObliqueDecisionTree J R) (hT : T.IsAxisAligned) {t : ℕ}
    (ht : t ∈ branchNodes T.depth) :
    T.weight t = univariateWeight (obliqueNodeFeature T hT ht) := Classical.choose_spec (hT t ht)

/-- Complete depth-`k` `ThresholdTree` extracted from an axis-aligned `ObliqueDecisionTree`
starting at breadth-first node `t` (`nodeDepth t + k ≤ T.depth`). -/
noncomputable def ofObliqueSubtree {J : Type*} [DecidableEq J]
    (T : ObliqueDecisionTree J ℝ) (hT : T.IsAxisAligned) :
    (k t : ℕ) → nodeDepth t + k ≤ T.depth → ThresholdTree J ℝ
  | 0, t, _ => ThresholdTree.leaf (T.leafLabel t)
  | k + 1, t, ht =>
      have hmem : t ∈ branchNodes T.depth := mem_branch_iff_lt.mpr (by omega)
      ThresholdTree.split (obliqueNodeFeature T hT hmem) t
        (ofObliqueSubtree T hT k (leftChild t) (by rw [depth_leftChild]; omega))
        (ofObliqueSubtree T hT k (rightChild t) (by rw [depth_rightChild]; omega))

/-- Complete `ThresholdTree J ℝ` extracted from an axis-aligned `ObliqueDecisionTree J ℝ`. -/
noncomputable def ofObliqueTree {J : Type*} [DecidableEq J]
    (T : ObliqueDecisionTree J ℝ) (hT : T.IsAxisAligned) : ThresholdTree J ℝ :=
  ofObliqueSubtree T hT T.depth 0 (by simp)
lemma ofObliqueTree_def {J : Type*} [DecidableEq J] (T : ObliqueDecisionTree J ℝ)
    (hT : T.IsAxisAligned) :
    ofObliqueTree T hT = ofObliqueSubtree T hT T.depth 0 (by simp) := by rfl

/-- Off-threshold regularity condition: `x` avoids exact equality on every split hyperplane. -/
def OffSplitThresholds {J : Type*} [Fintype J] (T : ObliqueDecisionTree J ℝ) (x : J → ℝ) : Prop :=
  ∀ t ∈ branchNodes T.depth, hyperplaneEval (T.weight t) (T.intercept t) x ≠ 0
lemma offSplitThresholds_def {J : Type*} [Fintype J] (T : ObliqueDecisionTree J ℝ) (x : J → ℝ) :
    OffSplitThresholds T x =
      (∀ t ∈ branchNodes T.depth, hyperplaneEval (T.weight t) (T.intercept t) x ≠ 0) := by rfl
@[simp, grind =] lemma offSplitThresholds_iff {J : Type*} [Fintype J]
    {T : ObliqueDecisionTree J ℝ} {x : J → ℝ} : OffSplitThresholds T x ↔
      ∀ t ∈ branchNodes T.depth, hyperplaneEval (T.weight t) (T.intercept t) x ≠ 0 := by rfl

private lemma ofObliqueSubtree_routed_and_eval {J : Type*} [Fintype J] [DecidableEq J]
    (T : ObliqueDecisionTree J ℝ) (hT : T.IsAxisAligned) {x : J → ℝ}
    (hx : OffSplitThresholds T x) : ∀ (k t : ℕ) (ht : nodeDepth t + k ≤ T.depth),
      pathToNode t ((ofObliqueSubtree T hT k t ht).routedLeaf (fun _ u ↦ -T.intercept u) x) =
        T.routeFrom k t x ∧ (ofObliqueSubtree T hT k t ht).eval (fun _ u ↦ -T.intercept u) x =
          T.leafLabel (T.routeFrom k t x)
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, t, ht => by
      have hmem : t ∈ branchNodes T.depth := mem_branch_iff_lt.mpr (by omega)
      have heval : hyperplaneEval (T.weight t) (T.intercept t) x =
          x (obliqueNodeFeature T hT hmem) - (-T.intercept t) := by
        calc hyperplaneEval (T.weight t) (T.intercept t) x
            = hyperplaneEval (univariateWeight (obliqueNodeFeature T hT hmem))
                (-(-T.intercept t)) x := by rw [weight_obliqueNodeFeature T hT hmem, neg_neg]
          _ = x (obliqueNodeFeature T hT hmem) - (-T.intercept t) := eval_univ_neg _ _ _
      have hxne : x (obliqueNodeFeature T hT hmem) ≠ -T.intercept t :=
        fun heq ↦ hx t hmem (by rw [heval, heq, sub_self])
      have ihL := ofObliqueSubtree_routed_and_eval T hT hx k (leftChild t)
        (by rw [depth_leftChild]; omega)
      have ihR := ofObliqueSubtree_routed_and_eval T hT hx k (rightChild t)
        (by rw [depth_rightChild]; omega)
      dsimp only [ofObliqueSubtree]
      rw [ThresholdTree.routedLeaf_split, ThresholdTree.eval_split,
        ObliqueDecisionTree.routeFrom_succ]
      by_cases hlt : x (obliqueNodeFeature T hT hmem) < -T.intercept t
      · have hle : hyperplaneEval (T.weight t) (T.intercept t) x ≤ 0 := by rw [heval]; linarith
        simpa [routeStep_left hle, hlt] using ihL
      · have hpos : 0 < hyperplaneEval (T.weight t) (T.intercept t) x := by
          have := lt_of_le_of_ne (not_lt.mp hlt) hxne.symm; rw [heval]; linarith
        simpa [routeStep_right hpos, hlt] using ihR

/-- Exact routing, prediction, and leaf-MIP bridge between `ThresholdTree` (`x_i < v_{i,j}`) and
complete axis-aligned `ObliqueDecisionTree` (`h(a, b, x) ≤ 0`) away from split boundaries. -/
theorem ofObliqueTree_bridge {J : Type*} [Fintype J] [DecidableEq J]
    (T : ObliqueDecisionTree J ℝ) (hT : T.IsAxisAligned) {x : J → ℝ}
    (hx : OffSplitThresholds T x) :
    let t := ofObliqueTree T hT
    let v : J → ℕ → ℝ := fun _ u ↦ -T.intercept u
    pathToNode 0 (t.routedLeaf v x) = T.routedLeaf x ∧ t.eval v x = T.predict x ∧
    ∀ {w : J → ℕ → ℝ} {r : List Bool → ℝ},
      IsThresholdConsistent v x w → SatisfiesTreeLeafMIP t w r →
      ∑ ℓ ∈ t.leaves, r ℓ * t.leafOutD 0 ℓ = T.predict x := by
  have hmain := ofObliqueSubtree_routed_and_eval T hT hx T.depth 0 (by simp)
  rw [ofObliqueTree_def]
  exact ⟨hmain.1, hmain.2, fun hw hr ↦ by rw [thresholdTree_leafSum_eq_eval hw _ hr, hmain.2]; rfl⟩

/-- Weighted ensemble bridge to `TreeEnsemble.ensembleScore` for axis-aligned ensembles. -/
theorem ofObliqueTree_ensembleScore_bridge {E J : Type*} [Fintype E] [Fintype J] [DecidableEq J]
    (TE : TreeEnsemble E J ℝ) (hTE : ∀ e : E, (TE.tree e).IsAxisAligned) {x : J → ℝ}
    (hx : ∀ e : E, OffSplitThresholds (TE.tree e) x)
    {w : E → J → ℕ → ℝ} {r : E → List Bool → ℝ}
    (hw : ∀ e : E, IsThresholdConsistent (fun _ u ↦ -(TE.tree e).intercept u) x (w e))
    (hr : ∀ e : E, SatisfiesTreeLeafMIP (ofObliqueTree (TE.tree e) (hTE e)) (w e) (r e)) :
    ∑ e : E, TE.treeWeight e *
      ∑ ℓ ∈ (ofObliqueTree (TE.tree e) (hTE e)).leaves,
        r e ℓ * (ofObliqueTree (TE.tree e) (hTE e)).leafOutD 0 ℓ = TE.ensembleScore x := by
  rw [TreeEnsemble.ensembleScore_apply]
  exact Finset.sum_congr rfl fun e _ ↦
    by rw [(ofObliqueTree_bridge (TE.tree e) (hTE e) (hx e)).2.2 (hw e) (hr e)]

/-- Boundary convention witness documenting `<` vs `≤`: at `x = 0` on threshold `0`,
`univariateStump 0 0` predicts `-1` (`≤ 0`) whereas `ThresholdTree` routes right (`1`). -/
theorem oblique_vs_threshold_boundary_witness :
    let T : ObliqueDecisionTree (Fin 1) ℝ := univariateStump 0 0
    let x : Fin 1 → ℝ := 0
    T.IsAxisAligned ∧ T.predict x = -1 ∧
    (ofObliqueTree T (isAxisAligned_univariateStump 0 0)).eval (fun _ u ↦ -T.intercept u) x = 1 :=
  by
  refine ⟨isAxisAligned_univariateStump 0 0, predict_univStump_of_le 0 0 le_rfl, ?_⟩
  rw [ofObliqueTree_def]; simp [ofObliqueSubtree, rightChild_apply]
end ObliqueTreeBridge
end Papers.arxiv_2506_03531
