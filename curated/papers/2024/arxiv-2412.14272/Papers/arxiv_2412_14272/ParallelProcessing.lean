module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Split Learning in
   Computer Vision for Semantic Segmentation Delay Minimization", arXiv:2412.14272 (v1),
   https://arxiv.org/abs/2412.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14272.SystemModel

import PaperLib.Analysis.Convex.LogScale
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed

/-!
# Parallel-Processing Optimization and Alternating Minimization (`arXiv:2412.14272`)

Formalization of parallel-processing delay minimization `(P1)`,
fixed-bandwidth `(P2)`, joint convexity, guarded binary
decomposition, continuous attainment, global `(P1)` optimality, alternating optimization, and
baseline cut policies (`Sections IV-A, IV-C, V` of `arXiv:2412.14272v1`).

## Main declarations
- **Problems `(P1)` & `(P2)`**: `IsServerAllocFeasible`, `IsStrictServerAllocFeasible`,
  `IsActiveServerPositive`, `parallelObjective`, `matrixParallelObjective`, `IsP1Feasible`,
  `IsP1Optimal`, `IsP2Feasible`, `IsP2Optimal`, `IsP2FixedCutOptimal`, `exists_isP1Feasible`.
- **Convexity & Decomposition**: `convexOn_inferenceDelay_pair`, `convexOn_parallelObjective`,
  `convexOn_parallelObjective_feasible`, `exists_optimalFeasiblePerDeviceCut`,
  `exists_optimalPerDeviceCut`, `binarySubproblem_decomp`.
- **Attainment, Alternating Optimization & Baselines**: `exists_min_p1ContinuousSubproblem`,
  `exists_isP1Optimal`, `exists_isP1Optimal_matrix`, `IsAltOptStep`,
  `altOpt_antitone_and_convergent`, `exists_exactAltOptSeq`, `firstLayerCut`, `minDataCut`,
  `minDataCut_spec`, `p1Optimal_le_firstLayer`, `p1Optimal_le_minDataLayer`,
  `sampleENet_p1Optimal_and_altOpt`.
-/

public section

namespace Papers.arxiv_2412_14272

open Set Filter Topology Real

/-! ### Problems `(P1)` and `(P2)`: Feasibility, Objectives, and Optimality -/

section ProblemFormulations

/-- Server allocation constraint (`C₁` in `(P1)`/`(P2)`): nonnegative summing to `fMax`. -/
def IsServerAllocFeasible {K : ℕ} (fMax : ℝ) (fS : Fin K → ℝ) : Prop :=
  (∀ k, 0 ≤ fS k) ∧ ∑ k, fS k = fMax
theorem isServerAllocFeasible_def {K : ℕ} (fMax : ℝ) (fS : Fin K → ℝ) :
    IsServerAllocFeasible fMax fS = ((∀ k, 0 ≤ fS k) ∧ ∑ k, fS k = fMax) := by rfl
@[simp, grind =] theorem isServerAllocFeasible_iff {K : ℕ} (fMax : ℝ) (fS : Fin K → ℝ) :
    IsServerAllocFeasible fMax fS ↔ (∀ k, 0 ≤ fS k) ∧ ∑ k, fS k = fMax := by rfl

/-- Strictly positive server frequency allocation summing to `fMax`. -/
def IsStrictServerAllocFeasible {K : ℕ} (fMax : ℝ) (fS : Fin K → ℝ) : Prop :=
  (∀ k, 0 < fS k) ∧ ∑ k, fS k = fMax
theorem isStrictServerAllocFeasible_def {K : ℕ} (fMax : ℝ) (fS : Fin K → ℝ) :
    IsStrictServerAllocFeasible fMax fS = ((∀ k, 0 < fS k) ∧ ∑ k, fS k = fMax) := by rfl
@[simp, grind =] theorem isStrictServerAllocFeasible_iff {K : ℕ} (fMax : ℝ) (fS : Fin K → ℝ) :
    IsStrictServerAllocFeasible fMax fS ↔ (∀ k, 0 < fS k) ∧ ∑ k, fS k = fMax := by rfl
theorem IsStrictServerAllocFeasible.isServerAllocFeasible {K : ℕ} {fMax : ℝ} {fS : Fin K → ℝ}
    (h : IsStrictServerAllocFeasible fMax fS) : IsServerAllocFeasible fMax fS :=
  ⟨fun k ↦ (h.1 k).le, h.2⟩

/-- Guard ensuring every active server device (`F_k ≠ 0`) receives positive server frequency. -/
def IsActiveServerPositive {K L : ℕ} (devices : Fin K → EdgeDevice L)
    (cut : Fin K → Fin L) (fS : Fin K → ℝ) : Prop :=
  ∀ k, serverWorkload (devices k) (cut k) ≠ 0 → 0 < fS k
theorem isActiveServerPositive_def {K L : ℕ} (d : Fin K → EdgeDevice L) (c : Fin K → Fin L)
    (fS : Fin K → ℝ) : IsActiveServerPositive d c fS =
      (∀ k, serverWorkload (d k) (c k) ≠ 0 → 0 < fS k) := by rfl
@[simp, grind =] theorem isActiveServerPositive_iff {K L : ℕ} (d : Fin K → EdgeDevice L)
    (c : Fin K → Fin L) (fS : Fin K → ℝ) :
    IsActiveServerPositive d c fS ↔ ∀ k, serverWorkload (d k) (c k) ≠ 0 → 0 < fS k := by rfl
theorem IsStrictServerAllocFeasible.isActiveServerPositive {K L : ℕ}
    (devices : Fin K → EdgeDevice L) (cut : Fin K → Fin L) {fMax : ℝ} {fS : Fin K → ℝ}
    (h : IsStrictServerAllocFeasible fMax fS) : IsActiveServerPositive devices cut fS :=
  fun k _ ↦ h.1 k

/-- Parallel processing minimax objective `max_k J_{k, cut k}(B_k, f_{k,s})`. -/
noncomputable def parallelObjective {K L : ℕ} [NeZero K]
    (devices : Fin K → EdgeDevice L) (cut : Fin K → Fin L) (B fS : Fin K → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun k ↦
    inferenceDelay (devices k) (cut k) (B k) (fS k)
theorem parallelObjective_def {K L : ℕ} [NeZero K] (d : Fin K → EdgeDevice L)
    (c : Fin K → Fin L) (B fS : Fin K → ℝ) : parallelObjective d c B fS =
      Finset.sup' Finset.univ Finset.univ_nonempty
        fun k ↦ inferenceDelay (d k) (c k) (B k) (fS k) :=
  by rfl
@[simp, grind =] theorem parallelObjective_apply {K L : ℕ} [NeZero K]
    (d : Fin K → EdgeDevice L) (c : Fin K → Fin L) (B fS : Fin K → ℝ) :
    parallelObjective d c B fS =
      Finset.sup' Finset.univ Finset.univ_nonempty
        fun k ↦ inferenceDelay (d k) (c k) (B k) (fS k) :=
  by rfl
theorem le_parallelObjective {K L : ℕ} [NeZero K] (devices : Fin K → EdgeDevice L)
    (cut : Fin K → Fin L) (B fS : Fin K → ℝ) (k : Fin K) :
    inferenceDelay (devices k) (cut k) (B k) (fS k) ≤ parallelObjective devices cut B fS :=
  Finset.le_sup' (fun j ↦ inferenceDelay (devices j) (cut j) (B j) (fS j)) (Finset.mem_univ k)
theorem parallelObjective_le_iff {K L : ℕ} [NeZero K] (devices : Fin K → EdgeDevice L)
    (cut : Fin K → Fin L) (B fS : Fin K → ℝ) {M : ℝ} : parallelObjective devices cut B fS ≤ M ↔
      ∀ k, inferenceDelay (devices k) (cut k) (B k) (fS k) ≤ M := by
  rw [parallelObjective_apply, Finset.sup'_le_iff]; simp
theorem parallelObjective_nonneg {K L : ℕ} [NeZero K] (devices : Fin K → EdgeDevice L)
    (cut : Fin K → Fin L) {B fS : Fin K → ℝ} (hB : ∀ k, 0 < B k) (hfS : ∀ k, 0 ≤ fS k) :
    0 ≤ parallelObjective devices cut B fS :=
  (inferenceDelay_nonneg (devices 0) (cut 0) (hB 0) (hfS 0)).trans
    (le_parallelObjective devices cut B fS 0)

/-- Matrix-form parallel objective `max_k ∑_l a_{k,l} J_{k,l}(B_k, f_{k,s})` (`(P1)`/`(P2)`). -/
noncomputable def matrixParallelObjective {K L : ℕ} [NeZero K]
    (devices : Fin K → EdgeDevice L) (a : Fin K → Fin L → ℝ) (B fS : Fin K → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun k ↦
    ∑ l, a k l * inferenceDelay (devices k) l (B k) (fS k)
theorem matrixParallelObjective_def {K L : ℕ} [NeZero K] (d : Fin K → EdgeDevice L)
    (a : Fin K → Fin L → ℝ) (B fS : Fin K → ℝ) : matrixParallelObjective d a B fS =
      Finset.sup' Finset.univ Finset.univ_nonempty
        fun k ↦ ∑ l, a k l * inferenceDelay (d k) l (B k) (fS k) := by rfl
@[simp, grind =] theorem matrixParallelObjective_apply {K L : ℕ} [NeZero K]
    (d : Fin K → EdgeDevice L) (a : Fin K → Fin L → ℝ) (B fS : Fin K → ℝ) :
    matrixParallelObjective d a B fS = Finset.sup' Finset.univ Finset.univ_nonempty
      fun k ↦ ∑ l, a k l * inferenceDelay (d k) l (B k) (fS k) := by rfl
theorem matrixParallelObjective_oneHotSlicing {K L : ℕ} [NeZero K]
    (devices : Fin K → EdgeDevice L) (cut : Fin K → Fin L) (B fS : Fin K → ℝ) :
    matrixParallelObjective devices (oneHotSlicing cut) B fS =
      parallelObjective devices cut B fS := by
  simp only [matrixParallelObjective_apply, parallelObjective_apply]; congr 1; funext k
  exact sum_oneHotSlicing_mul cut k fun l ↦ inferenceDelay (devices k) l (B k) (fS k)

/-- Feasibility for problem `(P1)`. -/
def IsP1Feasible {K L : ℕ} (devices : Fin K → EdgeDevice L) (bTot fMax : ℝ)
    (cut : Fin K → Fin L) (B fS : Fin K → ℝ) : Prop :=
  IsBandwidthFeasible bTot B ∧ IsServerAllocFeasible fMax fS ∧ IsActiveServerPositive devices cut fS
theorem isP1Feasible_def {K L : ℕ} (d : Fin K → EdgeDevice L) (bTot fMax : ℝ)
    (c : Fin K → Fin L) (B fS : Fin K → ℝ) : IsP1Feasible d bTot fMax c B fS =
      (IsBandwidthFeasible bTot B ∧ IsServerAllocFeasible fMax fS ∧
        IsActiveServerPositive d c fS) :=
  by rfl
@[simp, grind =] theorem isP1Feasible_iff {K L : ℕ} (d : Fin K → EdgeDevice L) (bTot fMax : ℝ)
    (c : Fin K → Fin L) (B fS : Fin K → ℝ) : IsP1Feasible d bTot fMax c B fS ↔
      IsBandwidthFeasible bTot B ∧ IsServerAllocFeasible fMax fS ∧ IsActiveServerPositive d c fS :=
  by rfl

/-- Global optimality for problem `(P1)`. -/
def IsP1Optimal {K L : ℕ} [NeZero K] (devices : Fin K → EdgeDevice L) (bTot fMax : ℝ)
    (cut : Fin K → Fin L) (B fS : Fin K → ℝ) : Prop :=
  IsP1Feasible devices bTot fMax cut B fS ∧ ∀ cut' B' fS',
    IsP1Feasible devices bTot fMax cut' B' fS' →
      parallelObjective devices cut B fS ≤ parallelObjective devices cut' B' fS'
theorem isP1Optimal_def {K L : ℕ} [NeZero K] (d : Fin K → EdgeDevice L) (bTot fMax : ℝ)
    (c : Fin K → Fin L) (B fS : Fin K → ℝ) : IsP1Optimal d bTot fMax c B fS =
      (IsP1Feasible d bTot fMax c B fS ∧ ∀ c' B' fS', IsP1Feasible d bTot fMax c' B' fS' →
        parallelObjective d c B fS ≤ parallelObjective d c' B' fS') := by rfl
@[simp, grind =] theorem isP1Optimal_iff {K L : ℕ} [NeZero K] (d : Fin K → EdgeDevice L)
    (bTot fMax : ℝ) (c : Fin K → Fin L) (B fS : Fin K → ℝ) : IsP1Optimal d bTot fMax c B fS ↔
      IsP1Feasible d bTot fMax c B fS ∧ ∀ c' B' fS', IsP1Feasible d bTot fMax c' B' fS' →
        parallelObjective d c B fS ≤ parallelObjective d c' B' fS' := by rfl

/-- Feasibility for fixed-bandwidth problem `(P2)`. -/
def IsP2Feasible {K L : ℕ} (devices : Fin K → EdgeDevice L) (fMax : ℝ)
    (cut : Fin K → Fin L) (fS : Fin K → ℝ) : Prop :=
  IsServerAllocFeasible fMax fS ∧ IsActiveServerPositive devices cut fS
theorem isP2Feasible_def {K L : ℕ} (d : Fin K → EdgeDevice L) (fMax : ℝ) (c : Fin K → Fin L)
    (fS : Fin K → ℝ) : IsP2Feasible d fMax c fS =
      (IsServerAllocFeasible fMax fS ∧ IsActiveServerPositive d c fS) := by rfl
@[simp, grind =] theorem isP2Feasible_iff {K L : ℕ} (d : Fin K → EdgeDevice L) (fMax : ℝ)
    (c : Fin K → Fin L) (fS : Fin K → ℝ) :
    IsP2Feasible d fMax c fS ↔ IsServerAllocFeasible fMax fS ∧ IsActiveServerPositive d c fS :=
  by rfl

/-- Joint optimality for fixed-bandwidth problem `(P2)`. -/
def IsP2Optimal {K L : ℕ} [NeZero K] (devices : Fin K → EdgeDevice L) (B : Fin K → ℝ)
    (fMax : ℝ) (cut : Fin K → Fin L) (fS : Fin K → ℝ) : Prop :=
  IsP2Feasible devices fMax cut fS ∧ ∀ cut' fS', IsP2Feasible devices fMax cut' fS' →
    parallelObjective devices cut B fS ≤ parallelObjective devices cut' B fS'
theorem isP2Optimal_def {K L : ℕ} [NeZero K] (d : Fin K → EdgeDevice L) (B : Fin K → ℝ)
    (fMax : ℝ) (c : Fin K → Fin L) (fS : Fin K → ℝ) : IsP2Optimal d B fMax c fS =
      (IsP2Feasible d fMax c fS ∧ ∀ c' fS', IsP2Feasible d fMax c' fS' →
        parallelObjective d c B fS ≤ parallelObjective d c' B fS') := by rfl
@[simp, grind =] theorem isP2Optimal_iff {K L : ℕ} [NeZero K] (d : Fin K → EdgeDevice L)
    (B : Fin K → ℝ) (fMax : ℝ) (c : Fin K → Fin L) (fS : Fin K → ℝ) :
    IsP2Optimal d B fMax c fS ↔ IsP2Feasible d fMax c fS ∧ ∀ c' fS',
      IsP2Feasible d fMax c' fS' → parallelObjective d c B fS ≤ parallelObjective d c' B fS' :=
  by rfl

/-- Server allocation optimality in `(P2)` for a fixed slicing `cut` and bandwidth `B`. -/
def IsP2FixedCutOptimal {K L : ℕ} [NeZero K] (devices : Fin K → EdgeDevice L)
    (B : Fin K → ℝ) (fMax : ℝ) (cut : Fin K → Fin L) (fS : Fin K → ℝ) : Prop :=
  IsP2Feasible devices fMax cut fS ∧ ∀ fS', IsP2Feasible devices fMax cut fS' →
    parallelObjective devices cut B fS ≤ parallelObjective devices cut B fS'
theorem isP2FixedCutOptimal_def {K L : ℕ} [NeZero K] (d : Fin K → EdgeDevice L)
    (B : Fin K → ℝ) (fMax : ℝ) (c : Fin K → Fin L) (fS : Fin K → ℝ) :
    IsP2FixedCutOptimal d B fMax c fS = (IsP2Feasible d fMax c fS ∧ ∀ fS',
      IsP2Feasible d fMax c fS' → parallelObjective d c B fS ≤ parallelObjective d c B fS') :=
  by rfl
@[simp, grind =] theorem isP2FixedCutOptimal_iff {K L : ℕ} [NeZero K] (d : Fin K → EdgeDevice L)
    (B : Fin K → ℝ) (fMax : ℝ) (c : Fin K → Fin L) (fS : Fin K → ℝ) :
    IsP2FixedCutOptimal d B fMax c fS ↔ IsP2Feasible d fMax c fS ∧ ∀ fS',
      IsP2Feasible d fMax c fS' → parallelObjective d c B fS ≤ parallelObjective d c B fS' :=
  by rfl
theorem IsP2Optimal.isP2FixedCutOptimal {K L : ℕ} [NeZero K] {devices : Fin K → EdgeDevice L}
    {B : Fin K → ℝ} {fMax : ℝ} {cut : Fin K → Fin L} {fS : Fin K → ℝ}
    (h : IsP2Optimal devices B fMax cut fS) : IsP2FixedCutOptimal devices B fMax cut fS :=
  ⟨h.1, fun fS' hf' ↦ h.2 cut fS' hf'⟩

/-- Uniform positive allocation witnesses `(P1)` feasibility when `K, L > 0` and `bTot, fMax > 0`.
-/
theorem exists_isP1Feasible {K L : ℕ} [NeZero K] [NeZero L]
    (devices : Fin K → EdgeDevice L) {bTot fMax : ℝ} (hb : 0 < bTot) (hf : 0 < fMax) :
    ∃ cut B fS, IsP1Feasible devices bTot fMax cut B fS := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  refine ⟨fun _ ↦ 0, fun _ ↦ bTot / K, fun _ ↦ fMax / K,
    (isBandwidthFeasible_iff _ _).mpr ⟨fun _ ↦ div_pos hb hK, ?_⟩,
    ⟨fun _ ↦ (div_pos hf hK).le, ?_⟩, fun _ _ ↦ div_pos hf hK⟩ <;>
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hK.ne']

end ProblemFormulations

/-! ### Joint Convexity and Guarded Binary Subproblem Decomposition -/

section ConvexityAndDecomposition

/-- For each device and cut layer `l`, `(B, fS) ↦ inferenceDelay dev l B fS` is jointly convex
on `(0, ∞) × (0, ∞)`. -/
theorem convexOn_inferenceDelay_pair {L : ℕ} (dev : EdgeDevice L) (l : Fin L) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ inferenceDelay dev l p.1 p.2) := by
  have hs : Convex ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).prod (convex_Ioi (𝕜 := ℝ) (0 : ℝ))
  have h1 := ((convexOn_localTxDelay dev l).comp_linearMap (LinearMap.fst ℝ ℝ ℝ)).subset
    (fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ hp.1) hs
  have hbase : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun f : ℝ ↦ serverWorkload dev l * f⁻¹) :=
    ⟨convex_Ioi (𝕜 := ℝ) (0 : ℝ), fun x hx y hy a b ha hb hab ↦ by
      have hi := Convex.convexOn_inv_Ioi.2 hx hy ha hb hab
      simp only [smul_eq_mul] at hi ⊢
      calc serverWorkload dev l * (a * x + b * y)⁻¹
          ≤ serverWorkload dev l * (a * x⁻¹ + b * y⁻¹) :=
            mul_le_mul_of_nonneg_left hi (serverWorkload_nonneg dev l)
        _ = a * (serverWorkload dev l * x⁻¹) + b * (serverWorkload dev l * y⁻¹) := by ring⟩
  have h2 := ((hbase.comp_linearMap (LinearMap.snd ℝ ℝ ℝ)).subset
    (fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ hp.2) hs).congr
    fun _ _ ↦ (div_eq_mul_inv _ _).symm
  refine (h1.add h2).congr fun p _ ↦ ?_
  simp only [Pi.add_apply, Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  exact (inferenceDelay_eq_localTxDelay_add dev l p.1 p.2).symm

private lemma pos_comb_of_pos {a b x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * x + b * y := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp at hab; simpa [hab] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

/-- For fixed slicing `cut`, `(B, fS) ↦ parallelObjective devices cut B fS` is jointly convex on
`{(B, fS) | (∀ k, 0 < B k) ∧ (∀ k, 0 < fS k)}`. -/
theorem convexOn_parallelObjective {K L : ℕ} [NeZero K]
    (devices : Fin K → EdgeDevice L) (cut : Fin K → Fin L) :
    ConvexOn ℝ {x : (Fin K → ℝ) × (Fin K → ℝ) | (∀ k, 0 < x.1 k) ∧ (∀ k, 0 < x.2 k)}
      (fun x ↦ parallelObjective devices cut x.1 x.2) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦
    ⟨fun k ↦ pos_comb_of_pos (hx.1 k) (hy.1 k) ha hb hab,
     fun k ↦ pos_comb_of_pos (hx.2 k) (hy.2 k) ha hb hab⟩, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only; rw [parallelObjective_apply, smul_eq_mul, smul_eq_mul, Finset.sup'_le_iff]; intro k _
  have hxp : (x.1 k, x.2 k) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨hx.1 k, hx.2 k⟩
  have hyp : (y.1 k, y.2 k) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨hy.1 k, hy.2 k⟩
  have hconv := (convexOn_inferenceDelay_pair (devices k) (cut k)).2 hxp hyp ha hb hab
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hconv
  exact hconv.trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_parallelObjective devices cut x.1 x.2 k) ha)
    (mul_le_mul_of_nonneg_left (le_parallelObjective devices cut y.1 y.2 k) hb))

/-- Convexity of `parallelObjective` on the positive continuous `(P1)` feasible domain. -/
theorem convexOn_parallelObjective_feasible {K L : ℕ} [NeZero K]
    (devices : Fin K → EdgeDevice L) (cut : Fin K → Fin L) (bTot fMax : ℝ) :
    ConvexOn ℝ {x : (Fin K → ℝ) × (Fin K → ℝ) |
        IsBandwidthFeasible bTot x.1 ∧ IsStrictServerAllocFeasible fMax x.2}
      (fun x ↦ parallelObjective devices cut x.1 x.2) := by
  refine (convexOn_parallelObjective devices cut).subset
    (fun _ hx ↦ ⟨((isBandwidthFeasible_iff _ _).mp hx.1).1, hx.2.1⟩) ?_
  intro x hx y hy a b ha hb hab
  obtain ⟨hxB1, hxB2⟩ := (isBandwidthFeasible_iff _ _).mp hx.1
  obtain ⟨hyB1, hyB2⟩ := (isBandwidthFeasible_iff _ _).mp hy.1
  refine ⟨(isBandwidthFeasible_iff _ _).mpr
    ⟨fun k ↦ pos_comb_of_pos (hxB1 k) (hyB1 k) ha hb hab, ?_⟩,
    ⟨fun k ↦ pos_comb_of_pos (hx.2.1 k) (hy.2.1 k) ha hb hab, ?_⟩⟩
  · simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hxB2, hyB2]; linear_combination bTot * hab
  · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2, hy.2.2]; linear_combination fMax * hab

/-- Guarded per-device cut minimization (`Section IV-A`): minimizes `inferenceDelay` over
`{l : Fin L | serverWorkload (devices k) l ≠ 0 → 0 < fS k}` preserving `IsActiveServerPositive`. -/
theorem exists_optimalFeasiblePerDeviceCut {K L : ℕ} (devices : Fin K → EdgeDevice L)
    {B fS : Fin K → ℝ} (hB : ∀ k, 0 < B k) (hfS : ∀ k, 0 ≤ fS k) {cut₀ : Fin K → Fin L}
    (hact : IsActiveServerPositive devices cut₀ fS) :
    ∃ cut₁ : Fin K → Fin L, IsActiveServerPositive devices cut₁ fS ∧
      (∀ k, 0 ≤ inferenceDelay (devices k) (cut₁ k) (B k) (fS k)) ∧
      ∀ k l, (serverWorkload (devices k) l ≠ 0 → 0 < fS k) →
        inferenceDelay (devices k) (cut₁ k) (B k) (fS k) ≤
          inferenceDelay (devices k) l (B k) (fS k) := by
  classical
  have hex : ∀ k : Fin K, ∃ l₁ : Fin L, (serverWorkload (devices k) l₁ ≠ 0 → 0 < fS k) ∧
      ∀ l : Fin L, (serverWorkload (devices k) l ≠ 0 → 0 < fS k) →
        inferenceDelay (devices k) l₁ (B k) (fS k) ≤
          inferenceDelay (devices k) l (B k) (fS k) := fun k ↦ by
    let s := Finset.univ.filter fun l ↦ serverWorkload (devices k) l ≠ 0 → 0 < fS k
    obtain ⟨l₁, hl₁_mem, hl₁_eq⟩ := Finset.exists_mem_eq_inf' (s := s)
      ⟨cut₀ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact k⟩⟩
      fun l ↦ inferenceDelay (devices k) l (B k) (fS k)
    exact ⟨l₁, (Finset.mem_filter.mp hl₁_mem).2, fun l hl ↦ by
      rw [← hl₁_eq]; exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)⟩
  choose cut₁ hcut₁ using hex
  exact ⟨cut₁, fun k ↦ (hcut₁ k).1,
    fun k ↦ inferenceDelay_nonneg (devices k) (cut₁ k) (hB k) (hfS k), fun k ↦ (hcut₁ k).2⟩

/-- For strictly positive `(B, fS)`, each device admits a cut minimizing `J_{k,l}(B_k, f_{k,s})`. -/
theorem exists_optimalPerDeviceCut {K L : ℕ} [NeZero L] (devices : Fin K → EdgeDevice L)
    {B fS : Fin K → ℝ} (hB : ∀ k, 0 < B k) (hfS : ∀ k, 0 < fS k) :
    ∃ cutStar : Fin K → Fin L, (∀ k, 0 ≤ inferenceDelay (devices k) (cutStar k) (B k) (fS k)) ∧
      ∀ k l, inferenceDelay (devices k) (cutStar k) (B k) (fS k) ≤
        inferenceDelay (devices k) l (B k) (fS k) := by
  obtain ⟨cutStar, _, hnn, hmin⟩ := exists_optimalFeasiblePerDeviceCut devices hB
    (fun k ↦ (hfS k).le) (cut₀ := fun _ ↦ 0) (fun k _ ↦ hfS k)
  exact ⟨cutStar, hnn, fun k l ↦ hmin k l fun _ ↦ hfS k⟩

/-- Binary subproblem decomposition (`Section IV-A`, lines 274–275): per-device minimization yields
a `(P1)`-feasible cut minimizing `matrixParallelObjective` over all `IsSlicingFeasible a`. -/
theorem binarySubproblem_decomp {K L : ℕ} [NeZero K] [NeZero L]
    (devices : Fin K → EdgeDevice L) {bTot fMax : ℝ} {B fS : Fin K → ℝ}
    (hB : IsBandwidthFeasible bTot B) (hfS : IsStrictServerAllocFeasible fMax fS)
    (cutStar : Fin K → Fin L) (hmin : ∀ k l,
      inferenceDelay (devices k) (cutStar k) (B k) (fS k) ≤
        inferenceDelay (devices k) l (B k) (fS k)) :
    IsP1Feasible devices bTot fMax cutStar B fS ∧
      (parallelObjective devices cutStar B fS = Finset.univ.sup' Finset.univ_nonempty fun k ↦
        Finset.univ.inf' Finset.univ_nonempty fun l ↦ inferenceDelay (devices k) l (B k) (fS k)) ∧
      ∀ a : Fin K → Fin L → ℝ, IsSlicingFeasible a →
        parallelObjective devices cutStar B fS ≤ matrixParallelObjective devices a B fS := by
  refine ⟨⟨hB, hfS.isServerAllocFeasible, hfS.isActiveServerPositive devices cutStar⟩,
    ?_, fun a ha ↦ ?_⟩
  · simp only [parallelObjective_apply]; congr 1; funext k
    exact le_antisymm (Finset.le_inf' _ _ fun l _ ↦ hmin k l)
      (Finset.inf'_le _ (Finset.mem_univ (cutStar k)))
  · obtain ⟨cut, rfl⟩ := (isSlicingFeasible_iff_exists_oneHotSlicing a).mp ha
    rw [matrixParallelObjective_oneHotSlicing, parallelObjective_le_iff]
    exact fun k ↦ (hmin k (cut k)).trans (le_parallelObjective devices cut B fS k)

end ConvexityAndDecomposition

/-! ### General Continuous Subproblem Attainment and Global `(P1)` Optimality -/

section ContinuousSubproblemAndGlobalOpt

private lemma continuousOn_inferenceDelay_pair {L : ℕ} (dev : EdgeDevice L) (l : Fin L) :
    ContinuousOn (fun p : ℝ × ℝ ↦ inferenceDelay dev l p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  have h1 := (continuousOn_localTxDelay dev l).comp continuous_fst.continuousOn
    fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ hp.1
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ serverWorkload dev l / p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div continuous_snd.continuousOn fun _ hp ↦ hp.2.ne'
  refine (h1.add h2).congr fun p _ ↦ ?_
  simp only [Pi.add_apply]; exact inferenceDelay_eq_localTxDelay_add dev l p.1 p.2

private lemma isCompact_simplexSlice (K : ℕ) (δ tot : ℝ) (hδ : 0 ≤ δ) :
    IsCompact {v : Fin K → ℝ | (∀ k, δ ≤ v k) ∧ ∑ k, v k = tot} := by
  refine (isCompact_univ_pi fun _ : Fin K ↦ isCompact_Icc (a := δ) (b := tot)).of_isClosed_subset
    ?_ fun v ⟨hv1, hv2⟩ k _ ↦ ⟨hv1 k, by
      linarith [Finset.single_le_sum (fun j _ ↦ hδ.trans (hv1 j)) (Finset.mem_univ k)]⟩
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
    (isClosed_eq (by fun_prop) continuous_const)

private lemma isCompact_activeSimplexSlice {K : ℕ} (S : Finset (Fin K)) (δ tot : ℝ) :
    IsCompact {w : Fin K → ℝ | (∀ k, 0 ≤ w k) ∧ (∀ k ∈ S, δ ≤ w k) ∧
      (S.Nonempty → ∀ k, k ∉ S → w k = 0) ∧ ∑ k, w k = tot} := by
  refine (isCompact_univ_pi fun _ : Fin K ↦ isCompact_Icc (a := 0) (b := tot)).of_isClosed_subset
    ?_ fun w ⟨hw0, _, _, hwsum⟩ k _ ↦ ⟨hw0 k, by
      linarith [Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ k)]⟩
  have hc1 : IsClosed {w : Fin K → ℝ | ∀ k, 0 ≤ w k} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun k ↦ isClosed_le continuous_const (by fun_prop)
  have hc2 : IsClosed {w : Fin K → ℝ | ∀ k ∈ S, δ ≤ w k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)
  have hc3 : IsClosed {w : Fin K → ℝ | S.Nonempty → ∀ k, k ∉ S → w k = 0} := by
    by_cases hS : S.Nonempty
    · simp only [hS, true_implies, Set.ofPred_forall]
      exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_eq (by fun_prop) continuous_const
    · simp [hS]
  exact hc1.inter (hc2.inter (hc3.inter (isClosed_eq (by fun_prop) continuous_const)))

private lemma exists_bandwidthLowerBound {L : ℕ} (dev : EdgeDevice L) (l : Fin L) {M b0 : ℝ}
    (hb0 : 0 < b0) (hD : 0 < dev.txDataBits l) (hM : 0 ≤ M) :
    ∃ δ > 0, δ ≤ b0 ∧ ∀ b, 0 < b → b < δ → M + 1 ≤ dev.txDataBits l / dev.wireless.rate b := by
  obtain ⟨u, hu, huSub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_shannonRate_nhdsGT_zero (effectiveSNR_pos dev.wireless).le
      (Iio_mem_nhds (div_pos hD (by linarith : (0 : ℝ) < M + 1))))
  refine ⟨min b0 u, lt_min hb0 hu, min_le_left _ _, fun b hbpos hblt ↦ ?_⟩
  rw [WirelessChannel.rate_def, le_div_iff₀ (shannonRate_pos (effectiveSNR_pos dev.wireless) hbpos)]
  linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).mp
    (huSub ⟨hbpos, hblt.trans_le (min_le_right _ _)⟩)]

/-- Exact attainment for the fixed-slicing continuous `(P1)` convex subproblem (`Section IV-A`)
for **any** cut vector `cut : Fin K → Fin L` (including cuts with `serverWorkload = 0`). -/
theorem exists_min_p1ContinuousSubproblem {K L : ℕ} [NeZero K]
    (devices : Fin K → EdgeDevice L) (cut : Fin K → Fin L) {bTot fMax : ℝ}
    (hb : 0 < bTot) (hf : 0 < fMax) (hD : ∀ k, 0 < (devices k).txDataBits (cut k)) :
    ∃ Bstar fSstar, IsP1Feasible devices bTot fMax cut Bstar fSstar ∧
      ∀ B fS, IsP1Feasible devices bTot fMax cut B fS →
        parallelObjective devices cut Bstar fSstar ≤ parallelObjective devices cut B fS := by
  classical
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hsumK : ∀ x : ℝ, ∑ _ : Fin K, x / K = x := fun x ↦ by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hK.ne']
  let S : Finset (Fin K) := Finset.univ.filter fun k ↦ serverWorkload (devices k) (cut k) ≠ 0
  have hS_def : ∀ k, k ∈ S ↔ serverWorkload (devices k) (cut k) ≠ 0 := fun k ↦ by simp [S]
  let B0 : Fin K → ℝ := fun _ ↦ bTot / K
  let fS0 : Fin K → ℝ := fun k ↦
    if S.Nonempty then (if k ∈ S then fMax / S.card else 0) else fMax / K
  have hfS0_nn : ∀ k, 0 ≤ fS0 k := fun k ↦ by
    dsimp [fS0]; split_ifs with hS
    exacts [(div_pos hf (Nat.cast_pos.mpr hS.card_pos)).le, le_rfl, (div_pos hf hK).le]
  have hfS0_sum : ∑ k, fS0 k = fMax := by
    by_cases hS : S.Nonempty
    · have hScard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
      have heq : (∑ k, fS0 k) = ∑ k ∈ S, fMax / S.card := by
        simp only [fS0, hS, ↓reduceIte]; rw [← Finset.sum_filter]; congr 1; ext k; simp
      rw [heq, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hScard.ne']
    · simpa [fS0, hS] using hsumK fMax
  let M : ℝ := parallelObjective devices cut B0 fS0
  have hM : 0 ≤ M := parallelObjective_nonneg devices cut (fun _ ↦ div_pos hb hK) hfS0_nn
  obtain ⟨δBk, hδBk⟩ := Classical.axiomOfChoice fun k ↦
    exists_bandwidthLowerBound (devices k) (cut k) (div_pos hb hK) (hD k) hM
  let δB : ℝ := Finset.univ.inf' Finset.univ_nonempty δBk
  have hδB_pos : 0 < δB := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ (hδBk k).1
  have hδB_le : ∀ k, δB ≤ δBk k := fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)
  let g : Fin K → ℝ := fun k ↦ min (fMax / S.card) (serverWorkload (devices k) (cut k) / (M + 1))
  let δf : ℝ := if hS : S.Nonempty then S.inf' hS g else 1
  have hδf_pos : 0 < δf := by
    dsimp [δf]; split_ifs with hS; swap; · exact zero_lt_one
    exact (Finset.lt_inf'_iff hS).mpr fun k hk ↦ lt_min (div_pos hf (Nat.cast_pos.mpr hS.card_pos))
      (div_pos (lt_of_le_of_ne (serverWorkload_nonneg _ _) ((hS_def k).mp hk).symm) (by linarith))
  let Dom := {v : Fin K → ℝ | (∀ k, δB ≤ v k) ∧ ∑ k, v k = bTot} ×ˢ
    {w : Fin K → ℝ | (∀ k, 0 ≤ w k) ∧ (∀ k ∈ S, δf ≤ w k) ∧
      (S.Nonempty → ∀ k, k ∉ S → w k = 0) ∧ ∑ k, w k = fMax}
  have hcont : ContinuousOn (fun x : (Fin K → ℝ) × (Fin K → ℝ) ↦
      parallelObjective devices cut x.1 x.2) Dom := by
    simp only [parallelObjective_apply]
    refine ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun k _ ↦ ?_
    by_cases hk : k ∈ S
    · exact (continuousOn_inferenceDelay_pair (devices k) (cut k)).comp
        (((continuous_apply k).comp continuous_fst).prodMk
          ((continuous_apply k).comp continuous_snd)).continuousOn
        fun (x : (Fin K → ℝ) × (Fin K → ℝ)) (hx : x ∈ Dom) ↦
          ⟨hδB_pos.trans_le (hx.1.1 k), hδf_pos.trans_le (hx.2.2.1 k hk)⟩
    · have hFk0 : serverWorkload (devices k) (cut k) = 0 := by
        by_contra hne; exact hk ((hS_def k).mpr hne)
      refine ((continuousOn_localTxDelay (devices k) (cut k)).comp
        ((continuous_apply k).comp continuous_fst).continuousOn
        fun (x : (Fin K → ℝ) × (Fin K → ℝ)) (hx : x ∈ Dom) ↦
          hδB_pos.trans_le (hx.1.1 k)).congr fun x _ ↦ ?_
      rw [inferenceDelay_eq_localTxDelay_add, hFk0, zero_div, add_zero]; rfl
  have h0_mem : (B0, fS0) ∈ Dom := ⟨⟨fun k ↦ (hδB_le k).trans (hδBk k).2.1, hsumK bTot⟩,
    hfS0_nn, fun k hk ↦ by
      have hS : S.Nonempty := ⟨k, hk⟩; simp only [fS0, δf, hS, hk, ↓reduceDIte, ↓reduceIte]
      exact (Finset.inf'_le g hk).trans (min_le_left _ _),
    fun hS k hk ↦ by simp [fS0, hS, hk], hfS0_sum⟩
  have himg := ((isCompact_simplexSlice K δB bTot hδB_pos.le).prod
    (isCompact_activeSimplexSlice S δf fMax)).image_of_continuousOn hcont
  obtain ⟨⟨Bstar, fSstar⟩, hm, hmin_eq⟩ := himg.sInf_mem ⟨_, (B0, fS0), h0_mem, rfl⟩
  have hleM : parallelObjective devices cut Bstar fSstar ≤ M :=
    hmin_eq.le.trans (csInf_le himg.bddBelow ⟨(B0, fS0), h0_mem, rfl⟩)
  refine ⟨Bstar, fSstar, ⟨(isBandwidthFeasible_iff _ _).mpr
    ⟨fun k ↦ hδB_pos.trans_le (hm.1.1 k), hm.1.2⟩, ⟨hm.2.1, hm.2.2.2.2⟩,
    fun k hk ↦ hδf_pos.trans_le (hm.2.2.1 k ((hS_def k).mpr hk))⟩, fun B fS hfeas ↦ ?_⟩
  obtain ⟨hB_pos, hB_sum⟩ := (isBandwidthFeasible_iff _ _).mp hfeas.1
  let fS' : Fin K → ℝ := fun k ↦ if hS : S.Nonempty then
    (if k = hS.choose then fS hS.choose + ∑ j ∈ Sᶜ, fS j else if k ∈ S then fS k else 0) else fS k
  have hrem_nn : 0 ≤ ∑ j ∈ Sᶜ, fS j := Finset.sum_nonneg fun j _ ↦ hfeas.2.1.1 j
  have hfS'_nn : ∀ k, 0 ≤ fS' k := fun k ↦ by
    by_cases hS : S.Nonempty
    · simp only [fS', hS, ↓reduceDIte]
      split_ifs <;> linarith [hfeas.2.1.1 hS.choose, hfeas.2.1.1 k]
    · simpa [fS', hS] using hfeas.2.1.1 k
  have hfS'_ge : ∀ k ∈ S, fS k ≤ fS' k := fun k hk ↦ by
    have hS : S.Nonempty := ⟨k, hk⟩
    simp only [fS', hS, ↓reduceDIte]; split_ifs with hkm <;> [subst hkm; skip] <;> linarith
  have hfS'_off : S.Nonempty → ∀ k, k ∉ S → fS' k = 0 := fun hS k hk ↦ by
    have hkm : k ≠ hS.choose := fun h ↦ hk (h ▸ hS.choose_spec); simp [fS', hS, hkm, hk]
  have hfS'_sum : ∑ k, fS' k = fMax := by
    by_cases hS : S.Nonempty
    · rw [← Finset.sum_add_sum_compl S fS']
      have hcompl : ∑ k ∈ Sᶜ, fS' k = 0 := Finset.sum_eq_zero fun k hk ↦
        hfS'_off hS k (Finset.mem_compl.mp hk)
      have honS : ∑ k ∈ S, fS' k =
          (fS hS.choose + ∑ j ∈ Sᶜ, fS j) + ∑ k ∈ S.erase hS.choose, fS k := by
        rw [← Finset.add_sum_erase S fS' hS.choose_spec]; congr 1; · simp [fS', hS]
        exact Finset.sum_congr rfl fun k hk ↦ by
          obtain ⟨hkm, hkS⟩ := Finset.mem_erase.mp hk; simp [fS', hS, hkm, hkS]
      rw [honS, hcompl, add_zero, add_right_comm,
        Finset.add_sum_erase S fS hS.choose_spec, Finset.sum_add_sum_compl S fS, hfeas.2.1.2]
    · simpa [fS', hS] using hfeas.2.1.2
  have hobj_proj : parallelObjective devices cut B fS' ≤ parallelObjective devices cut B fS := by
    rw [parallelObjective_le_iff]; intro k
    refine (?_ : inferenceDelay _ _ _ _ ≤ inferenceDelay _ _ _ _).trans
      (le_parallelObjective devices cut B fS k)
    rw [inferenceDelay_eq_localTxDelay_add, inferenceDelay_eq_localTxDelay_add]
    by_cases hk : k ∈ S
    · exact add_le_add_right (div_le_div_of_nonneg_left (serverWorkload_nonneg _ _)
        (hfeas.2.2 k ((hS_def k).mp hk)) (hfS'_ge k hk)) _
    · have hFk0 : serverWorkload (devices k) (cut k) = 0 := by
        by_contra hne; exact hk ((hS_def k).mpr hne)
      rw [hFk0, zero_div, zero_div]
  by_cases hBall : ∀ k, δB ≤ B k
  · by_cases hfAll : ∀ k ∈ S, δf ≤ fS' k
    · exact (hmin_eq.le.trans (csInf_le himg.bddBelow
        ⟨(B, fS'), ⟨⟨hBall, hB_sum⟩, hfS'_nn, hfAll, hfS'_off, hfS'_sum⟩, rfl⟩)).trans hobj_proj
    · push Not at hfAll; obtain ⟨k, hkS, hfk⟩ := hfAll
      have hS : S.Nonempty := ⟨k, hkS⟩
      have hle : δf ≤ g k := by simp only [δf, hS, ↓reduceDIte]; exact Finset.inf'_le g hkS
      have hfk' := hfk.trans_le (hle.trans (min_le_right _ _))
      have hfS'_pos : 0 < fS' k := (hfeas.2.2 k ((hS_def k).mp hkS)).trans_le (hfS'_ge k hkS)
      have hdiv : M + 1 < serverWorkload (devices k) (cut k) / fS' k := (lt_div_iff₀ hfS'_pos).mpr
        (by linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).mp hfk'])
      have hJ : M < inferenceDelay (devices k) (cut k) (B k) (fS' k) := by
        rw [inferenceDelay_eq_localTxDelay_add]
        linarith [localTxDelay_nonneg (devices k) (cut k) (hB_pos k)]
      exact hleM.trans ((hJ.le.trans (le_parallelObjective devices cut B fS' k)).trans hobj_proj)
  · push Not at hBall; obtain ⟨k, hBk⟩ := hBall
    have htx := (hδBk k).2.2 (B k) (hB_pos k) (hBk.trans_le (hδB_le k))
    have hcw := div_nonneg ((devices k).arch.cumWorkload_nonneg (cut k))
      (devices k).deviceFreq_pos.le
    have hrem_div := div_nonneg (serverWorkload_nonneg (devices k) (cut k)) (hfS'_nn k)
    have hJ : M < inferenceDelay (devices k) (cut k) (B k) (fS' k) := by
      rw [inferenceDelay_eq_localTxDelay_add, localTxDelay_apply]; linarith
    exact hleM.trans ((hJ.le.trans (le_parallelObjective devices cut B fS' k)).trans hobj_proj)

/-- Global existence of an optimal joint solution `(cutStar, Bstar, fSstar)` to Problem `(P1)`
over all slicing vectors and continuous resource allocations. -/
theorem exists_isP1Optimal {K L : ℕ} [NeZero K] [NeZero L]
    (devices : Fin K → EdgeDevice L) {bTot fMax : ℝ}
    (hb : 0 < bTot) (hf : 0 < fMax) (hD : ∀ k l, 0 < (devices k).txDataBits l) :
    ∃ cutStar Bstar fSstar, IsP1Optimal devices bTot fMax cutStar Bstar fSstar := by
  have hsub : ∀ c : Fin K → Fin L, ∃ p : (Fin K → ℝ) × (Fin K → ℝ),
      IsP1Feasible devices bTot fMax c p.1 p.2 ∧
      ∀ B fS, IsP1Feasible devices bTot fMax c B fS →
        parallelObjective devices c p.1 p.2 ≤ parallelObjective devices c B fS := fun c ↦ by
    obtain ⟨B1, fS1, hfeas, hmin⟩ :=
      exists_min_p1ContinuousSubproblem devices c hb hf fun k ↦ hD k (c k)
    exact ⟨(B1, fS1), hfeas, hmin⟩
  choose sol hsol using hsub
  obtain ⟨cutStar, _, hcut_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun c : Fin K → Fin L ↦ parallelObjective devices c (sol c).1 (sol c).2
  refine ⟨cutStar, (sol cutStar).1, (sol cutStar).2, (hsol cutStar).1, fun c' B' fS' hf' ↦ ?_⟩
  rw [← hcut_eq]; exact (Finset.inf'_le _ (Finset.mem_univ c')).trans ((hsol c').2 B' fS' hf')

/-- Binary-matrix `(P1)` global optimality over all one-hot slicing matrices `IsSlicingFeasible
a`. -/
theorem exists_isP1Optimal_matrix {K L : ℕ} [NeZero K] [NeZero L]
    (devices : Fin K → EdgeDevice L) {bTot fMax : ℝ}
    (hb : 0 < bTot) (hf : 0 < fMax) (hD : ∀ k l, 0 < (devices k).txDataBits l) :
    ∃ (aStar : Fin K → Fin L → ℝ) (Bstar fSstar : Fin K → ℝ),
      IsSlicingFeasible aStar ∧ IsBandwidthFeasible bTot Bstar ∧
      IsServerAllocFeasible fMax fSstar ∧
      (∀ k l, aStar k l ≠ 0 → serverWorkload (devices k) l ≠ 0 → 0 < fSstar k) ∧
      ∀ a B fS, IsSlicingFeasible a → IsBandwidthFeasible bTot B → IsServerAllocFeasible fMax fS →
        (∀ k l, a k l ≠ 0 → serverWorkload (devices k) l ≠ 0 → 0 < fS k) →
        matrixParallelObjective devices aStar Bstar fSstar ≤
          matrixParallelObjective devices a B fS := by
  obtain ⟨cutStar, Bstar, fSstar, ⟨hBs, hfSs, hacts⟩, hopt⟩ := exists_isP1Optimal devices hb hf hD
  refine ⟨oneHotSlicing cutStar, Bstar, fSstar, isSlicingFeasible_oneHotSlicing cutStar, hBs, hfSs,
    fun k l ha hk ↦ ?_, fun a B fS ha hB hfS hact ↦ ?_⟩
  · have hl : l = cutStar k := by by_contra hne; simp [hne] at ha
    exact hacts k (hl ▸ hk)
  · obtain ⟨cut, rfl⟩ := (isSlicingFeasible_iff_exists_oneHotSlicing a).mp ha
    simpa [matrixParallelObjective_oneHotSlicing] using
      hopt cut B fS ⟨hB, hfS, fun k hk ↦ hact k (cut k) (by simp) hk⟩

end ContinuousSubproblemAndGlobalOpt

/-! ### Alternating Optimization, Baseline Cut Policies, and ENet Instantiation -/

section AltOptAndBaselines

/-- One alternating optimization step (`Section IV-A`) updating continuous resources `(B₁, fS₁)` at
`cut₀` and then minimizing per-device delay over all active-positive cuts to obtain `cut₁`. -/
def IsAltOptStep {K L : ℕ} [NeZero K] (devices : Fin K → EdgeDevice L) (bTot fMax : ℝ)
    (cut₀ : Fin K → Fin L) (B₀ fS₀ : Fin K → ℝ) (cut₁ : Fin K → Fin L) (B₁ fS₁ : Fin K → ℝ) :
    Prop :=
  IsP1Feasible devices bTot fMax cut₀ B₁ fS₁ ∧ IsP1Feasible devices bTot fMax cut₁ B₁ fS₁ ∧
    parallelObjective devices cut₀ B₁ fS₁ ≤ parallelObjective devices cut₀ B₀ fS₀ ∧
    ∀ k l, (serverWorkload (devices k) l ≠ 0 → 0 < fS₁ k) →
      inferenceDelay (devices k) (cut₁ k) (B₁ k) (fS₁ k) ≤
        inferenceDelay (devices k) l (B₁ k) (fS₁ k)
theorem isAltOptStep_def {K L : ℕ} [NeZero K] (d : Fin K → EdgeDevice L) (bTot fMax : ℝ)
    (c₀ : Fin K → Fin L) (B₀ fS₀ : Fin K → ℝ) (c₁ : Fin K → Fin L) (B₁ fS₁ : Fin K → ℝ) :
    IsAltOptStep d bTot fMax c₀ B₀ fS₀ c₁ B₁ fS₁ = (IsP1Feasible d bTot fMax c₀ B₁ fS₁ ∧
      IsP1Feasible d bTot fMax c₁ B₁ fS₁ ∧ parallelObjective d c₀ B₁ fS₁ ≤
        parallelObjective d c₀ B₀ fS₀ ∧ ∀ k l, (serverWorkload (d k) l ≠ 0 → 0 < fS₁ k) →
          inferenceDelay (d k) (c₁ k) (B₁ k) (fS₁ k) ≤ inferenceDelay (d k) l (B₁ k) (fS₁ k)) :=
  by rfl
@[simp, grind =] theorem isAltOptStep_iff {K L : ℕ} [NeZero K] (d : Fin K → EdgeDevice L)
    (bTot fMax : ℝ) (c₀ : Fin K → Fin L) (B₀ fS₀ : Fin K → ℝ) (c₁ : Fin K → Fin L)
    (B₁ fS₁ : Fin K → ℝ) : IsAltOptStep d bTot fMax c₀ B₀ fS₀ c₁ B₁ fS₁ ↔
      IsP1Feasible d bTot fMax c₀ B₁ fS₁ ∧ IsP1Feasible d bTot fMax c₁ B₁ fS₁ ∧
        parallelObjective d c₀ B₁ fS₁ ≤ parallelObjective d c₀ B₀ fS₀ ∧
        ∀ k l, (serverWorkload (d k) l ≠ 0 → 0 < fS₁ k) →
          inferenceDelay (d k) (c₁ k) (B₁ k) (fS₁ k) ≤ inferenceDelay (d k) l (B₁ k) (fS₁ k) :=
  by rfl

/-- Monotone descent and convergence of alternating optimization (`Section IV-A`). -/
theorem altOpt_antitone_and_convergent {K L : ℕ} [NeZero K]
    (devices : Fin K → EdgeDevice L) (bTot fMax : ℝ)
    (cut : ℕ → Fin K → Fin L) (B fS : ℕ → Fin K → ℝ)
    (hinit : IsP1Feasible devices bTot fMax (cut 0) (B 0) (fS 0))
    (hstep : ∀ n, IsAltOptStep devices bTot fMax
      (cut n) (B n) (fS n) (cut (n + 1)) (B (n + 1)) (fS (n + 1))) :
    let obj : ℕ → ℝ := fun n ↦ parallelObjective devices (cut n) (B n) (fS n)
    Antitone obj ∧ (∀ n, 0 ≤ obj n) ∧ ∃ Jlim : ℝ, 0 ≤ Jlim ∧ Tendsto obj atTop (𝓝 Jlim) := by
  intro obj
  have hanti : Antitone obj := antitone_nat_of_succ_le fun n ↦ by
    have hs := hstep n
    exact ((parallelObjective_le_iff _ _ _ _).mpr fun k ↦
      (hs.2.2.2 k (cut n k) (hs.1.2.2 k)).trans
        (le_parallelObjective devices (cut n) (B (n + 1)) (fS (n + 1)) k)).trans hs.2.2.1
  have hnonneg : ∀ n, 0 ≤ obj n := fun n ↦ match n with
    | 0 => parallelObjective_nonneg devices (cut 0)
        ((isBandwidthFeasible_iff _ _).mp hinit.1).1 hinit.2.1.1
    | n + 1 => parallelObjective_nonneg devices (cut (n + 1))
        ((isBandwidthFeasible_iff _ _).mp (hstep n).1.1).1 (hstep n).1.2.1.1
  exact ⟨hanti, hnonneg, ⨅ n, obj n, le_ciInf hnonneg,
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩⟩

/-- Existence of an exact alternating optimization trajectory for general `EdgeDevice`s
without requiring positive server workload at every bottleneck module. -/
theorem exists_exactAltOptSeq {K L : ℕ} [NeZero K] [NeZero L]
    (devices : Fin K → EdgeDevice L) {bTot fMax : ℝ} (hb : 0 < bTot) (hf : 0 < fMax)
    (hD : ∀ k l, 0 < (devices k).txDataBits l) :
    ∃ (cut : ℕ → Fin K → Fin L) (B fS : ℕ → Fin K → ℝ),
      IsP1Feasible devices bTot fMax (cut 0) (B 0) (fS 0) ∧
      (∀ n, IsAltOptStep devices bTot fMax (cut n) (B n) (fS n)
        (cut (n + 1)) (B (n + 1)) (fS (n + 1))) ∧
      (∀ n B' fS', IsP1Feasible devices bTot fMax (cut n) B' fS' →
        parallelObjective devices (cut n) (B (n + 1)) (fS (n + 1)) ≤
          parallelObjective devices (cut n) B' fS') ∧
      Antitone (fun n ↦ parallelObjective devices (cut n) (B n) (fS n)) := by
  obtain ⟨c0, B0, fS0, hinit0⟩ := exists_isP1Feasible devices hb hf
  have hnext : ∀ c : Fin K → Fin L, ∃ x : (Fin K → Fin L) × (Fin K → ℝ) × (Fin K → ℝ),
      IsP1Feasible devices bTot fMax c x.2.1 x.2.2 ∧
      IsP1Feasible devices bTot fMax x.1 x.2.1 x.2.2 ∧
      (∀ B' fS', IsP1Feasible devices bTot fMax c B' fS' →
        parallelObjective devices c x.2.1 x.2.2 ≤ parallelObjective devices c B' fS') ∧
      ∀ k l, (serverWorkload (devices k) l ≠ 0 → 0 < x.2.2 k) →
        inferenceDelay (devices k) (x.1 k) (x.2.1 k) (x.2.2 k) ≤
          inferenceDelay (devices k) l (x.2.1 k) (x.2.2 k) := fun c ↦ by
    obtain ⟨B1, fS1, hfeas1, hmin1⟩ :=
      exists_min_p1ContinuousSubproblem devices c hb hf fun k ↦ hD k (c k)
    obtain ⟨c1, hc1_act, _, hc1_min⟩ := exists_optimalFeasiblePerDeviceCut devices
      ((isBandwidthFeasible_iff _ _).mp hfeas1.1).1 hfeas1.2.1.1 hfeas1.2.2
    exact ⟨⟨c1, B1, fS1⟩, hfeas1, ⟨hfeas1.1, hfeas1.2.1, hc1_act⟩, hmin1, hc1_min⟩
  choose stepFn hstepFn using hnext
  let seq : ℕ → (Fin K → Fin L) × (Fin K → ℝ) × (Fin K → ℝ) :=
    Nat.rec ⟨c0, B0, fS0⟩ fun _ cur ↦ stepFn cur.1
  have hfeas : ∀ n, IsP1Feasible devices bTot fMax (seq n).1 (seq n).2.1 (seq n).2.2 :=
    fun n ↦ match n with | 0 => hinit0 | n + 1 => (hstepFn (seq n).1).2.1
  have hstep : ∀ n, IsAltOptStep devices bTot fMax (seq n).1 (seq n).2.1 (seq n).2.2
      (seq (n + 1)).1 (seq (n + 1)).2.1 (seq (n + 1)).2.2 := fun n ↦ by
    have hs := hstepFn (seq n).1; exact ⟨hs.1, hs.2.1, hs.2.2.1 _ _ (hfeas n), hs.2.2.2⟩
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2, hinit0, hstep,
    fun n ↦ (hstepFn (seq n).1).2.2.1,
    (altOpt_antitone_and_convergent devices bTot fMax _ _ _ hinit0 hstep).1⟩

/-- `"First layer"` baseline slicing policy (`Table III`, `Section V` line 540). -/
def firstLayerCut {K L : ℕ} [NeZero L] : Fin K → Fin L := fun _ ↦ 0
theorem firstLayerCut_def {K L : ℕ} [NeZero L] :
    firstLayerCut (K := K) (L := L) = fun _ ↦ 0 := by rfl
@[simp, grind =] theorem firstLayerCut_apply {K L : ℕ} [NeZero L] (k : Fin K) :
    firstLayerCut k = (0 : Fin L) := by rfl

/-- Nonemptiness of the set of bottleneck modules attaining minimum `txDataBits`. -/
theorem txDataMinimizers_nonempty {L : ℕ} [NeZero L] (dev : EdgeDevice L) :
    (Finset.univ.filter fun l : Fin L ↦
      dev.txDataBits l = Finset.univ.inf' Finset.univ_nonempty dev.txDataBits).Nonempty := by
  obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty dev.txDataBits
  exact ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hl₀.symm⟩⟩

/-- `"Min-data layer"` baseline slicing policy (`Table III`, `Section V` line 539). -/
noncomputable def minDataCut {K L : ℕ} [NeZero L]
    (devices : Fin K → EdgeDevice L) (k : Fin K) : Fin L :=
  (Finset.univ.filter fun l : Fin L ↦ (devices k).txDataBits l =
    Finset.univ.inf' Finset.univ_nonempty (devices k).txDataBits).min'
      (txDataMinimizers_nonempty (devices k))
theorem minDataCut_def {K L : ℕ} [NeZero L] (devices : Fin K → EdgeDevice L) (k : Fin K) :
    minDataCut devices k = (Finset.univ.filter fun l : Fin L ↦ (devices k).txDataBits l =
      Finset.univ.inf' Finset.univ_nonempty (devices k).txDataBits).min'
        (txDataMinimizers_nonempty (devices k)) := by rfl

/-- Specification of `minDataCut`: minimizes `txDataBits` and picks the smallest minimizing BM. -/
theorem minDataCut_spec {K L : ℕ} [NeZero L] (devices : Fin K → EdgeDevice L) (k : Fin K) :
    (∀ l : Fin L, (devices k).txDataBits (minDataCut devices k) ≤ (devices k).txDataBits l) ∧
      ∀ l : Fin L, (devices k).txDataBits l ≤ (devices k).txDataBits (minDataCut devices k) →
        minDataCut devices k ≤ l := by
  let s := Finset.univ.filter fun l : Fin L ↦
    (devices k).txDataBits l = Finset.univ.inf' Finset.univ_nonempty (devices k).txDataBits
  have hmem : minDataCut devices k ∈ s := by
    rw [minDataCut_def]; exact Finset.min'_mem s (txDataMinimizers_nonempty (devices k))
  have heq := (Finset.mem_filter.mp hmem).2
  refine ⟨fun l ↦ heq ▸ Finset.inf'_le _ (Finset.mem_univ l), fun l hl ↦ ?_⟩
  rw [minDataCut_def]; exact Finset.min'_le s l (Finset.mem_filter.mpr
    ⟨Finset.mem_univ l, le_antisymm (hl.trans_eq heq) (Finset.inf'_le _ (Finset.mem_univ l))⟩)

/-- An optimal `(P1)` solution dominates the optimal `"First layer"` allocation (`Section V`). -/
theorem p1Optimal_le_firstLayer {K L : ℕ} [NeZero K] [NeZero L]
    (devices : Fin K → EdgeDevice L) {bTot fMax : ℝ}
    (hb : 0 < bTot) (hf : 0 < fMax) (hD0 : ∀ k, 0 < (devices k).txDataBits 0)
    {cutStar : Fin K → Fin L} {Bstar fSstar : Fin K → ℝ}
    (hopt : IsP1Optimal devices bTot fMax cutStar Bstar fSstar) :
    ∃ B₁ fS₁, IsP1Feasible devices bTot fMax firstLayerCut B₁ fS₁ ∧
      (∀ B fS, IsP1Feasible devices bTot fMax firstLayerCut B fS →
        parallelObjective devices firstLayerCut B₁ fS₁ ≤
          parallelObjective devices firstLayerCut B fS) ∧
      parallelObjective devices cutStar Bstar fSstar ≤
        parallelObjective devices firstLayerCut B₁ fS₁ := by
  obtain ⟨B₁, fS₁, hfeas₁, hmin₁⟩ :=
    exists_min_p1ContinuousSubproblem devices firstLayerCut hb hf fun k ↦ by simpa using hD0 k
  exact ⟨B₁, fS₁, hfeas₁, hmin₁, hopt.2 firstLayerCut B₁ fS₁ hfeas₁⟩

/-- An optimal `(P1)` solution dominates the optimal `"Min-data layer"` allocation (`Section V`). -/
theorem p1Optimal_le_minDataLayer {K L : ℕ} [NeZero K] [NeZero L]
    (devices : Fin K → EdgeDevice L) {bTot fMax : ℝ}
    (hb : 0 < bTot) (hf : 0 < fMax) (hD : ∀ k l, 0 < (devices k).txDataBits l)
    {cutStar : Fin K → Fin L} {Bstar fSstar : Fin K → ℝ}
    (hopt : IsP1Optimal devices bTot fMax cutStar Bstar fSstar) :
    ∃ Bₘ fSₘ, IsP1Feasible devices bTot fMax (minDataCut devices) Bₘ fSₘ ∧
      (∀ B fS, IsP1Feasible devices bTot fMax (minDataCut devices) B fS →
        parallelObjective devices (minDataCut devices) Bₘ fSₘ ≤
          parallelObjective devices (minDataCut devices) B fS) ∧
      parallelObjective devices cutStar Bstar fSstar ≤
        parallelObjective devices (minDataCut devices) Bₘ fSₘ := by
  obtain ⟨Bₘ, fSₘ, hfeasₘ, hminₘ⟩ := exists_min_p1ContinuousSubproblem devices
    (minDataCut devices) hb hf fun k ↦ hD k (minDataCut devices k)
  exact ⟨Bₘ, fSₘ, hfeasₘ, hminₘ, hopt.2 (minDataCut devices) Bₘ fSₘ hfeasₘ⟩

/-- Concrete Table IV instantiation on two `sampleENetDevice`s (`bTot = 200e6`, `fMax = 300e9`). -/
theorem sampleENet_p1Optimal_and_altOpt :
    let devices : Fin 2 → EdgeDevice 3 := fun _ ↦ sampleENetDevice
    let bTot : ℝ := 200e6; let fMax : ℝ := 300e9
    (∀ k, (devices k).arch.hasBalancedSampling) ∧
      (∃ cutStar Bstar fSstar, IsP1Optimal devices bTot fMax cutStar Bstar fSstar) ∧
      ∃ (cut : ℕ → Fin 2 → Fin 3) (B fS : ℕ → Fin 2 → ℝ),
        IsP1Feasible devices bTot fMax (cut 0) (B 0) (fS 0) ∧
        (∀ n, IsAltOptStep devices bTot fMax (cut n) (B n) (fS n)
          (cut (n + 1)) (B (n + 1)) (fS (n + 1))) ∧
        Antitone (fun n ↦ parallelObjective devices (cut n) (B n) (fS n)) ∧
        ∃ Jlim : ℝ, 0 ≤ Jlim ∧
          Tendsto (fun n ↦ parallelObjective devices (cut n) (B n) (fS n)) atTop (𝓝 Jlim) := by
  intro devices bTot fMax
  have hb : 0 < bTot := by norm_num [bTot]
  have hf : 0 < fMax := by norm_num [fMax]
  have hD : ∀ k l, 0 < (devices k).txDataBits l := fun _ l ↦ sampleENetDevice_txDataBits_pos l
  obtain ⟨cut, B, fS, hinit, hstep, _, hanti⟩ := exists_exactAltOptSeq devices hb hf hD
  obtain ⟨_, _, Jlim, hJnn, htend⟩ := altOpt_antitone_and_convergent _ _ _ cut B fS hinit hstep
  exact ⟨fun _ ↦ sampleENetDevice_balanced_and_positive.1,
    exists_isP1Optimal devices hb hf hD, cut, B, fS, hinit, hstep, hanti, Jlim, hJnn, htend⟩

end AltOptAndBaselines

end Papers.arxiv_2412_14272
