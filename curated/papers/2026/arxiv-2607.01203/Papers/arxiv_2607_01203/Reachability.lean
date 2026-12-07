module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Fang, Keyi Shen, Anutam Srinivasan,
   Glen Chou, "GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of
   Nonlinear and Neural Network Dynamics", arXiv:2607.01203 (v1),
   https://arxiv.org/abs/2607.01203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01203.AnalyticLEB
public import Papers.arxiv_2607_01203.Basic
public import Papers.arxiv_2607_01203.NeuralLEB
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear SLS Reachable Tubes, Constraint Tightening, and Sound Residual Zonotopes

Formalization of Sections 5.1--5.2 (and Appendix D Minkowski-sum identities) of
`arXiv:2607.01203v1`:
- Non-zero-centered zonotopic reachable tubes $\bar{\Omega}_k^x, \bar{\Omega}_k^u$
  (`\eqref{eq:sls_reach_non_center}`), exact equivalence with stagewise zonotope selections, and
  inductive finite Minkowski-sum decomposition (`\eqref{eq:sls_reach_prelim}`--
  `\eqref{eq:sls_reach_prelim3}`).
- Stacked response matrices $\mathbf{\Phi}_{k,j}$, reachable tube centers $h_k^\mu$ and widths
  $h_k^\sigma$, dual-norm box containment $\bar{\Omega}_k^x \subseteq \mathcal{A}_k^x$,
  $\bar{\Omega}_k^u \subseteq \mathcal{A}_k^u$, stagewise and terminal constraint tightenings
  $h_k, h^f$ (`\eqref{eq:tight_tube_center}`--`\eqref{eq:tight_terminal_constraint}`), surrogate
  system-level cost $\tilde{H}_0$ (`\eqref{eq:surrogate_cost_h0}`), and differentiable error
  penalty $J_{\mathrm{err}}$ (`\eqref{eq:linearization_error_cost_penalty}`).
- Combined residual zonotope generator `[E(z_k)  R̄_k]`, soundness predicate
  `IsSoundResidualZonoMap`, and bridges to neural CROWN bounds
  (`isSoundResidualZonoMap_of_crown`) and analytic path-based Hessians
  (`isSoundResidualZonoMap_of_pathHessian`).

## Main declarations

- `Papers.arxiv_2607_01203.tubeStateSet`, `tubeInputSet`, `tubeStateZonoSet`,
  `tubeInputZonoSet`, `minkowskiSumRange`, `tubeStateSet_eq_minkowskiSum`,
  `tubeInputSet_eq_minkowskiSum`.
- `Papers.arxiv_2607_01203.phiStacked`, `tubeCenter`, `tubeWidth`, `stateTubeBox`,
  `inputTubeBox`, `tubeStateBox`, `mem_tubeStateBox_concatStateInput`, `stageTightening`,
  `termTightening`, `surrogateCostH0`, `linErrorPenaltyCost`,
  `mem_stateTubeBox_of_mem_tubeStateSet`, `mem_inputTubeBox_of_mem_tubeInputSet`,
  `linear_constraint_satisfied_of_tightened`, `term_constraint_satisfied_of_tightened`.
- `Papers.arxiv_2607_01203.combinedGenerator`, `IsSoundResidualZonoMap`,
  `totalError_mem_combinedGenerator_of_isSoundResidualZonoMap`,
  `isSoundResidualZonoMap_of_crown`, `isSoundResidualZonoMap_of_pathHessian`.

## Source correspondence

From `arxiv.tex` (`arXiv:2607.01203v1`, Section 5 & Appendix D):
- `\eqref{eq:sls_reach_non_center}` and
  `\eqref{eq:sls_reach_prelim}`--`\eqref{eq:sls_reach_prelim3}`
  (`tubeStateSet`, `tubeInputSet`, `tubeStateZonoSet`, `tubeInputZonoSet`, `minkowskiSumRange`).
- `\eqref{eq:tight_tube_center}`--`\eqref{eq:surrogate_cost_h0}` (`tubeCenter`, `tubeWidth`,
  `stageTightening`, `termTightening`, `surrogateCostH0`).
- `\eqref{eq:linearization_error_cost_penalty}` (`linErrorPenaltyCost`).
- `\eqref{eq:zonotope_combination}` (`combinedGenerator`, `IsSoundResidualZonoMap`,
  `isSoundResidualZonoMap_of_crown`, `isSoundResidualZonoMap_of_pathHessian`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01203

open NumericalAnalysis
open scoped Pointwise Matrix Matrix.Norms.Frobenius

/-! ### Non-zero-centered zonotopic reachable tubes and Minkowski equivalence -/

private def genTubeSet {nx nout d : ℕ} (nom : ℕ → Fin nout → ℝ)
    (Phi : ℕ → ℕ → Matrix (Fin nout) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) : Set (Fin nout → ℝ) :=
  {y | ∃ w : ℕ → Fin d → ℝ, (∀ j ∈ Finset.range k, w j ∈ unitBall d) ∧
    y = nom k + ∑ j ∈ Finset.range k, Phi k j *ᵥ (cbar j + Ebar j *ᵥ w j)}

private def genTubeZonoSet {nx nout d : ℕ} (nom : ℕ → Fin nout → ℝ)
    (Phi : ℕ → ℕ → Matrix (Fin nout) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) : Set (Fin nout → ℝ) :=
  {y | ∃ ds : ℕ → Fin nx → ℝ, (∀ j ∈ Finset.range k, ds j ∈ zonoSet (cbar j) (Ebar j)) ∧
    y = nom k + ∑ j ∈ Finset.range k, Phi k j *ᵥ ds j}

/-- Non-zero-centered zonotopic state reachable tube $\bar{\Omega}_k^x$ of
`\eqref{eq:sls_reach_non_center}` at step `k`. -/
def tubeStateSet {nx d : ℕ} (z : ℕ → Fin nx → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) : Set (Fin nx → ℝ) :=
  genTubeSet z PhiX cbar Ebar k

@[simp, grind =]
lemma mem_tubeStateSet_iff {nx d : ℕ} {z : ℕ → Fin nx → ℝ}
    {PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {cbar : ℕ → Fin nx → ℝ} {Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ}
    {k : ℕ} {x : Fin nx → ℝ} :
    x ∈ tubeStateSet z PhiX cbar Ebar k ↔
      ∃ w : ℕ → Fin d → ℝ, (∀ j ∈ Finset.range k, w j ∈ unitBall d) ∧
        x = z k + ∑ j ∈ Finset.range k, PhiX k j *ᵥ (cbar j + Ebar j *ᵥ w j) := by
  rw [tubeStateSet, genTubeSet]; rfl

/-- Non-zero-centered zonotopic input reachable tube $\bar{\Omega}_k^u$ of
`\eqref{eq:sls_reach_non_center}` at step `k`. -/
def tubeInputSet {nx nu d : ℕ} (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) : Set (Fin nu → ℝ) :=
  genTubeSet v PhiU cbar Ebar k

@[simp, grind =]
lemma mem_tubeInputSet_iff {nx nu d : ℕ} {v : ℕ → Fin nu → ℝ}
    {PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {cbar : ℕ → Fin nx → ℝ} {Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ}
    {k : ℕ} {u : Fin nu → ℝ} :
    u ∈ tubeInputSet v PhiU cbar Ebar k ↔
      ∃ w : ℕ → Fin d → ℝ, (∀ j ∈ Finset.range k, w j ∈ unitBall d) ∧
        u = v k + ∑ j ∈ Finset.range k, PhiU k j *ᵥ (cbar j + Ebar j *ᵥ w j) := by
  rw [tubeInputSet, genTubeSet]; rfl

/-- Stagewise zonotope selection form of the state reachable tube `\eqref{eq:sls_reach_prelim}`. -/
def tubeStateZonoSet {nx d : ℕ} (z : ℕ → Fin nx → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) : Set (Fin nx → ℝ) :=
  genTubeZonoSet z PhiX cbar Ebar k

@[simp, grind =]
lemma mem_tubeStateZonoSet_iff {nx d : ℕ} {z : ℕ → Fin nx → ℝ}
    {PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {cbar : ℕ → Fin nx → ℝ} {Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ}
    {k : ℕ} {x : Fin nx → ℝ} :
    x ∈ tubeStateZonoSet z PhiX cbar Ebar k ↔
      ∃ ds : ℕ → Fin nx → ℝ, (∀ j ∈ Finset.range k, ds j ∈ zonoSet (cbar j) (Ebar j)) ∧
        x = z k + ∑ j ∈ Finset.range k, PhiX k j *ᵥ ds j := by
  rw [tubeStateZonoSet, genTubeZonoSet]; rfl

/-- Stagewise zonotope selection form of the input reachable tube `\eqref{eq:sls_reach_prelim}`. -/
def tubeInputZonoSet {nx nu d : ℕ} (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) : Set (Fin nu → ℝ) :=
  genTubeZonoSet v PhiU cbar Ebar k

@[simp, grind =]
lemma mem_tubeInputZonoSet_iff {nx nu d : ℕ} {v : ℕ → Fin nu → ℝ}
    {PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {cbar : ℕ → Fin nx → ℝ} {Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ}
    {k : ℕ} {u : Fin nu → ℝ} :
    u ∈ tubeInputZonoSet v PhiU cbar Ebar k ↔
      ∃ ds : ℕ → Fin nx → ℝ, (∀ j ∈ Finset.range k, ds j ∈ zonoSet (cbar j) (Ebar j)) ∧
        u = v k + ∑ j ∈ Finset.range k, PhiU k j *ᵥ ds j := by
  rw [tubeInputZonoSet, genTubeZonoSet]; rfl

private theorem genTubeSet_eq_genTubeZonoSet {nx nout d : ℕ} (nom : ℕ → Fin nout → ℝ)
    (Phi : ℕ → ℕ → Matrix (Fin nout) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ) (k : ℕ) :
    genTubeSet nom Phi cbar Ebar k = genTubeZonoSet nom Phi cbar Ebar k := by
  ext y
  change (∃ w : ℕ → Fin d → ℝ, (∀ j ∈ Finset.range k, w j ∈ unitBall d) ∧
    y = nom k + ∑ j ∈ Finset.range k, Phi k j *ᵥ (cbar j + Ebar j *ᵥ w j)) ↔
    ∃ ds : ℕ → Fin nx → ℝ, (∀ j ∈ Finset.range k, ds j ∈ zonoSet (cbar j) (Ebar j)) ∧
      y = nom k + ∑ j ∈ Finset.range k, Phi k j *ᵥ ds j
  simp only [mem_zonoSet_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun j ↦ cbar j + Ebar j *ᵥ w j, fun j hj ↦ ⟨w j, hw j hj, rfl⟩, rfl⟩
  · rintro ⟨ds, hds, rfl⟩
    have hex : ∀ j, ∃ wj : Fin d → ℝ,
        j ∈ Finset.range k → wj ∈ unitBall d ∧ ds j = cbar j + Ebar j *ᵥ wj := by
      intro j
      by_cases hj : j ∈ Finset.range k
      · obtain ⟨wj, hwj, hdj⟩ := hds j hj
        exact ⟨wj, fun _ ↦ ⟨hwj, hdj⟩⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩
    choose w hw using hex
    refine ⟨w, fun j hj ↦ (hw j hj).1, ?_⟩
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(hw j hj).2]

/-- Exact equality between `tubeStateSet` and `tubeStateZonoSet`. -/
theorem tubeStateSet_eq_tubeStateZonoSet {nx d : ℕ} (z : ℕ → Fin nx → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ) (k : ℕ) :
    tubeStateSet z PhiX cbar Ebar k = tubeStateZonoSet z PhiX cbar Ebar k :=
  genTubeSet_eq_genTubeZonoSet z PhiX cbar Ebar k

/-- Exact equality between `tubeInputSet` and `tubeInputZonoSet`. -/
theorem tubeInputSet_eq_tubeInputZonoSet {nx nu d : ℕ} (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ) (k : ℕ) :
    tubeInputSet v PhiU cbar Ebar k = tubeInputZonoSet v PhiU cbar Ebar k :=
  genTubeSet_eq_genTubeZonoSet v PhiU cbar Ebar k

/-- Inductive finite Minkowski sum $\bigoplus_{j=0}^{k-1} S_j$ of sets in an additive monoid. -/
def minkowskiSumRange {M : Type*} [AddCommMonoid M] : ℕ → (ℕ → Set M) → Set M
  | 0, _ => {0}
  | k + 1, S => minkowskiSumRange k S + S k

@[simp, grind =]
lemma minkowskiSumRange_zero {M : Type*} [AddCommMonoid M] (S : ℕ → Set M) :
    minkowskiSumRange 0 S = {0} := by rw [minkowskiSumRange]

@[simp, grind =]
lemma minkowskiSumRange_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (S : ℕ → Set M) :
    minkowskiSumRange (k + 1) S = minkowskiSumRange k S + S k := by rw [minkowskiSumRange]

/-- Elementwise characterization of `minkowskiSumRange k S` as finite sums of selectors. -/
theorem mem_minkowskiSumRange_iff {M : Type*} [AddCommMonoid M] (k : ℕ) (S : ℕ → Set M) (x : M) :
    x ∈ minkowskiSumRange k S ↔
      ∃ f : ℕ → M, (∀ j ∈ Finset.range k, f j ∈ S j) ∧ ∑ j ∈ Finset.range k, f j = x := by
  induction k generalizing x with
  | zero =>
    simp only [minkowskiSumRange_zero, Set.mem_singleton_iff, Finset.range_zero,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.sum_empty, true_and,
      exists_const]
    exact eq_comm
  | succ k ih =>
    rw [minkowskiSumRange_succ, Set.mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (ih a).mp ha
      refine ⟨Function.update f k b, fun j hj ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
          exact hf j (Finset.mem_range.mpr hlt)
        · subst heq; simp [hb]
      · rw [Finset.sum_range_succ, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hj))]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨∑ j ∈ Finset.range k, f j, (ih _).mpr ⟨f, fun j hj ↦ hf j
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))), rfl⟩,
        f k, hf k (Finset.self_mem_range_succ k), ?_⟩
      rw [Finset.sum_range_succ]

/-- Finite Minkowski sum of singletons `{a j}` equals `{∑ j ∈ Finset.range k, a j}`
(Appendix D, line 1154). -/
theorem minkowskiSumRange_singleton {M : Type*} [AddCommMonoid M] (k : ℕ) (a : ℕ → M) :
    minkowskiSumRange k (fun j ↦ ({a j} : Set M)) = {∑ j ∈ Finset.range k, a j} := by
  ext x
  rw [mem_minkowskiSumRange_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact Finset.sum_congr rfl fun j hj ↦ Set.mem_singleton_iff.mp (hf j hj)
  · rintro rfl
    exact ⟨a, fun _ _ ↦ Set.mem_singleton _, rfl⟩

/-- Associativity/commutativity splitting for finite Minkowski sums of shifted sets
`\bigoplus_{j=0}^{k-1} ({c_j} + W_j) = {∑_{j<k} c_j} + \bigoplus_{j=0}^{k-1} W_j`
(`\eqref{eq:sls_reach_prelim2}` to `\eqref{eq:sls_reach_prelim3}`). -/
theorem minkowskiSumRange_singleton_add {M : Type*} [AddCommMonoid M]
    (k : ℕ) (c : ℕ → M) (W : ℕ → Set M) :
    minkowskiSumRange k (fun j ↦ ({c j} : Set M) + W j) =
      ({∑ j ∈ Finset.range k, c j} : Set M) + minkowskiSumRange k W := by
  ext x
  rw [mem_minkowskiSumRange_iff, Set.mem_add]
  simp only [Set.mem_singleton_iff, exists_eq_left, mem_minkowskiSumRange_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hex : ∀ j, ∃ wj : M, j ∈ Finset.range k → wj ∈ W j ∧ f j = c j + wj := by
      intro j
      by_cases hj : j ∈ Finset.range k
      · obtain ⟨a, ha, b, hb, hfab⟩ := Set.mem_add.mp (hf j hj)
        rw [Set.mem_singleton_iff] at ha
        exact ⟨b, fun _ ↦ ⟨hb, by rw [← hfab, ha]⟩⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩
    choose w hw using hex
    refine ⟨∑ j ∈ Finset.range k, w j, ⟨w, fun j hj ↦ (hw j hj).1, rfl⟩, ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ (hw j hj).2.symm
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨fun j ↦ c j + w j, fun j hj ↦ Set.add_mem_add (Set.mem_singleton _) (hw j hj), ?_⟩
    rw [Finset.sum_add_distrib]

private theorem genTubeSet_eq_minkowskiSum {nx nout d : ℕ} (nom : ℕ → Fin nout → ℝ)
    (Phi : ℕ → ℕ → Matrix (Fin nout) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ) (k : ℕ) :
    genTubeSet nom Phi cbar Ebar k =
      ({nom k} : Set (Fin nout → ℝ)) +
        minkowskiSumRange k (fun j ↦ (Phi k j *ᵥ ·) '' zonoSet (cbar j) (Ebar j)) ∧
    genTubeSet nom Phi cbar Ebar k =
      ({nom k} : Set (Fin nout → ℝ)) +
        minkowskiSumRange k (fun j ↦ zonoSet (Phi k j *ᵥ cbar j) (Phi k j * Ebar j)) ∧
    genTubeSet nom Phi cbar Ebar k =
      ({nom k + ∑ j ∈ Finset.range k, Phi k j *ᵥ cbar j} : Set (Fin nout → ℝ)) +
        minkowskiSumRange k (fun j ↦ zonoSet 0 (Phi k j * Ebar j)) := by
  have h1 : genTubeSet nom Phi cbar Ebar k =
      ({nom k} : Set (Fin nout → ℝ)) +
        minkowskiSumRange k (fun j ↦ (Phi k j *ᵥ ·) '' zonoSet (cbar j) (Ebar j)) := by
    rw [genTubeSet_eq_genTubeZonoSet]
    ext y
    change (∃ ds : ℕ → Fin nx → ℝ, (∀ j ∈ Finset.range k, ds j ∈ zonoSet (cbar j) (Ebar j)) ∧
      y = nom k + ∑ j ∈ Finset.range k, Phi k j *ᵥ ds j) ↔ _
    rw [Set.mem_add]
    simp only [Set.mem_singleton_iff, exists_eq_left, mem_minkowskiSumRange_iff]
    constructor
    · rintro ⟨ds, hds, rfl⟩
      exact ⟨∑ j ∈ Finset.range k, Phi k j *ᵥ ds j,
        ⟨fun j ↦ Phi k j *ᵥ ds j, fun j hj ↦ ⟨ds j, hds j hj, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have hex : ∀ j, ∃ dj : Fin nx → ℝ,
          j ∈ Finset.range k → dj ∈ zonoSet (cbar j) (Ebar j) ∧ Phi k j *ᵥ dj = g j := by
        intro j
        by_cases hj : j ∈ Finset.range k
        · obtain ⟨dj, hdj, hgj⟩ := hg j hj
          exact ⟨dj, fun _ ↦ ⟨hdj, hgj⟩⟩
        · exact ⟨0, fun h ↦ absurd h hj⟩
      choose ds hds using hex
      refine ⟨ds, fun j hj ↦ (hds j hj).1, ?_⟩
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ (hds j hj).2.symm
  have h2 : genTubeSet nom Phi cbar Ebar k =
      ({nom k} : Set (Fin nout → ℝ)) +
        minkowskiSumRange k (fun j ↦ zonoSet (Phi k j *ᵥ cbar j) (Phi k j * Ebar j)) := by
    rw [h1]; simp_rw [image_mulVec_zonoSet]
  have hsplit : ∀ j, zonoSet (Phi k j *ᵥ cbar j) (Phi k j * Ebar j) =
      ({Phi k j *ᵥ cbar j} : Set (Fin nout → ℝ)) + zonoSet 0 (Phi k j * Ebar j) := by
    intro j; ext y
    simp only [mem_zonoSet_iff, Set.mem_add, Set.mem_singleton_iff, exists_eq_left, zero_add]
    exact ⟨fun ⟨w, hw, hy⟩ ↦ ⟨_, ⟨w, hw, rfl⟩, hy.symm⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, hy⟩ ↦ ⟨w, hw, hy.symm⟩⟩
  have h3 : genTubeSet nom Phi cbar Ebar k =
      ({nom k + ∑ j ∈ Finset.range k, Phi k j *ᵥ cbar j} : Set (Fin nout → ℝ)) +
        minkowskiSumRange k (fun j ↦ zonoSet 0 (Phi k j * Ebar j)) := by
    rw [h2]; simp_rw [hsplit]
    rw [minkowskiSumRange_singleton_add, ← add_assoc, Set.singleton_add_singleton]
  exact ⟨h1, h2, h3⟩

/-- Inductive Minkowski-sum characterization of `tubeStateSet` matching
`\eqref{eq:sls_reach_prelim}`, `\eqref{eq:sls_reach_prelim2}`,
`\eqref{eq:sls_reach_prelim3}`, and `\eqref{eq:sls_reach_non_center}`
(Appendix D, lines 1134--1154). -/
theorem tubeStateSet_eq_minkowskiSum {nx d : ℕ} (z : ℕ → Fin nx → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ) (k : ℕ) :
    tubeStateSet z PhiX cbar Ebar k =
      ({z k} : Set (Fin nx → ℝ)) +
        minkowskiSumRange k (fun j ↦ (PhiX k j *ᵥ ·) '' zonoSet (cbar j) (Ebar j)) ∧
    tubeStateSet z PhiX cbar Ebar k =
      ({z k} : Set (Fin nx → ℝ)) +
        minkowskiSumRange k (fun j ↦ zonoSet (PhiX k j *ᵥ cbar j) (PhiX k j * Ebar j)) ∧
    tubeStateSet z PhiX cbar Ebar k =
      ({z k + ∑ j ∈ Finset.range k, PhiX k j *ᵥ cbar j} : Set (Fin nx → ℝ)) +
        minkowskiSumRange k (fun j ↦ zonoSet 0 (PhiX k j * Ebar j)) :=
  genTubeSet_eq_minkowskiSum z PhiX cbar Ebar k

/-- Inductive Minkowski-sum characterization of `tubeInputSet` matching
`\eqref{eq:sls_reach_prelim}`, `\eqref{eq:sls_reach_prelim2}`,
`\eqref{eq:sls_reach_prelim3}`, and `\eqref{eq:sls_reach_non_center}`
(Appendix D, lines 1134--1154). -/
theorem tubeInputSet_eq_minkowskiSum {nx nu d : ℕ} (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ) (k : ℕ) :
    tubeInputSet v PhiU cbar Ebar k =
      ({v k} : Set (Fin nu → ℝ)) +
        minkowskiSumRange k (fun j ↦ (PhiU k j *ᵥ ·) '' zonoSet (cbar j) (Ebar j)) ∧
    tubeInputSet v PhiU cbar Ebar k =
      ({v k} : Set (Fin nu → ℝ)) +
        minkowskiSumRange k (fun j ↦ zonoSet (PhiU k j *ᵥ cbar j) (PhiU k j * Ebar j)) ∧
    tubeInputSet v PhiU cbar Ebar k =
      ({v k + ∑ j ∈ Finset.range k, PhiU k j *ᵥ cbar j} : Set (Fin nu → ℝ)) +
        minkowskiSumRange k (fun j ↦ zonoSet 0 (PhiU k j * Ebar j)) :=
  genTubeSet_eq_minkowskiSum v PhiU cbar Ebar k

/-! ### Stacked SLS responses, tube center/width, and constraint tightenings -/

/-- Stacked state-input SLS response matrix $\mathbf{\Phi}_{k,j} :=
\begin{bmatrix} \mathbf{\Phi}^{\mathrm{x}}_{k,j} \\ \mathbf{\Phi}^{\mathrm{u}}_{k,j} \end{bmatrix}
\in \mathbb{R}^{(n_x + n_u) \times m}$ indexed via `finSumFinEquiv.symm`. -/
def phiStacked {nx nu m : ℕ} (X : Matrix (Fin nx) (Fin m) ℝ)
    (U : Matrix (Fin nu) (Fin m) ℝ) : Matrix (Fin (nx + nu)) (Fin m) ℝ :=
  Matrix.of fun r c ↦ Sum.elim (fun i ↦ X i c) (fun j ↦ U j c) (finSumFinEquiv.symm r)

@[simp, grind =]
lemma phiStacked_apply {nx nu m : ℕ} (X : Matrix (Fin nx) (Fin m) ℝ)
    (U : Matrix (Fin nu) (Fin m) ℝ) (r : Fin (nx + nu)) (c : Fin m) :
    phiStacked X U r c = Sum.elim (fun i ↦ X i c) (fun j ↦ U j c) (finSumFinEquiv.symm r) := by
  rw [phiStacked]; rfl

/-- Coordinatewise action of `phiStacked X U *ᵥ y` on state and input indices. -/
theorem phiStacked_mulVec_apply {nx nu m : ℕ} (X : Matrix (Fin nx) (Fin m) ℝ)
    (U : Matrix (Fin nu) (Fin m) ℝ) (y : Fin m → ℝ) (r : Fin (nx + nu)) :
    (phiStacked X U *ᵥ y) r = Sum.elim (X *ᵥ y) (U *ᵥ y) (finSumFinEquiv.symm r) := by
  simp only [Matrix.mulVec, dotProduct, phiStacked_apply]
  rcases finSumFinEquiv.symm r with i | j <;> rfl

/-- Right matrix multiplication distributes into the state and input blocks of `phiStacked`. -/
theorem phiStacked_mul {nx nu m p : ℕ} (X : Matrix (Fin nx) (Fin m) ℝ)
    (U : Matrix (Fin nu) (Fin m) ℝ) (M : Matrix (Fin m) (Fin p) ℝ) :
    phiStacked X U * M = phiStacked (X * M) (U * M) := by
  ext r c
  simp only [Matrix.mul_apply, phiStacked_apply]
  rcases finSumFinEquiv.symm r with i | j <;> rfl

/-- Row-wise $\ell_1$ norm of `phiStacked X U` on state and input rows. -/
theorem rowL1Norm_phiStacked_apply {nx nu m : ℕ} (X : Matrix (Fin nx) (Fin m) ℝ)
    (U : Matrix (Fin nu) (Fin m) ℝ) (r : Fin (nx + nu)) :
    (phiStacked X U).rowL1Norm r =
      Sum.elim X.rowL1Norm U.rowL1Norm (finSumFinEquiv.symm r) := by
  simp only [Matrix.rowL1Norm_def, phiStacked_apply, Real.norm_eq_abs]
  rcases finSumFinEquiv.symm r with i | j <;> rfl

@[simp, grind =]
lemma concatStateInput_zero {nx nu : ℕ} :
    concatStateInput (0 : Fin nx → ℝ) (0 : Fin nu → ℝ) = 0 := by
  have h := concatStateInput_sub (0 : Fin nx → ℝ) 0 (0 : Fin nu → ℝ) 0
  simpa only [sub_self] using h.symm

@[simp, grind =]
lemma concatStateInput_neg {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    -concatStateInput x u = concatStateInput (-x) (-u) := by
  have h := concatStateInput_sub (0 : Fin nx → ℝ) x (0 : Fin nu → ℝ) u
  simpa only [concatStateInput_zero, zero_sub] using h

@[simp, grind =]
lemma concatStateInput_add {nx nu : ℕ} (x₁ x₂ : Fin nx → ℝ) (u₁ u₂ : Fin nu → ℝ) :
    concatStateInput x₁ u₁ + concatStateInput x₂ u₂ =
      concatStateInput (x₁ + x₂) (u₁ + u₂) := by
  have h := concatStateInput_sub x₁ (-x₂) u₁ (-u₂)
  simpa only [← concatStateInput_neg, sub_neg_eq_add] using h

/-- Reachable tube center offset $h_k^\mu(\mathbf{\Phi}, \bm{\mathcal{D}}) =
\sum_{j=0}^{k-1} \mathbf{\Phi}_{k,j} \bar{c}_j$ of `\eqref{eq:tight_tube_center}`. -/
def tubeCenter {nx nu : ℕ}
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (k : ℕ) : Fin (nx + nu) → ℝ :=
  ∑ j ∈ Finset.range k, phiStacked (PhiX k j) (PhiU k j) *ᵥ cbar j

theorem tubeCenter_def {nx nu : ℕ}
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (k : ℕ) :
    tubeCenter PhiX PhiU cbar k =
      ∑ j ∈ Finset.range k, phiStacked (PhiX k j) (PhiU k j) *ᵥ cbar j := by
  rw [tubeCenter]

/-- Reachable tube half-width $h_k^\sigma(\mathbf{\Phi}, \bm{\mathcal{D}}) =
\sum_{j=0}^{k-1} \|\mathbf{\Phi}_{k,j} \bar{E}_j\|_{1,\mathrm{r}}$ of
`\eqref{eq:tight_tube_width}`. -/
noncomputable def tubeWidth {nx nu d : ℕ}
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ) (k : ℕ) : Fin (nx + nu) → ℝ :=
  ∑ j ∈ Finset.range k, (phiStacked (PhiX k j) (PhiU k j) * Ebar j).rowL1Norm

theorem tubeWidth_def {nx nu d : ℕ}
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ) (k : ℕ) :
    tubeWidth PhiX PhiU Ebar k =
      ∑ j ∈ Finset.range k, (phiStacked (PhiX k j) (PhiU k j) * Ebar j).rowL1Norm := by
  rw [tubeWidth]

/-- Coordinatewise nonnegativity of `tubeWidth`. -/
theorem tubeWidth_nonneg {nx nu d : ℕ}
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ) (k : ℕ) (r : Fin (nx + nu)) :
    0 ≤ tubeWidth PhiX PhiU Ebar k r := by
  rw [tubeWidth, Finset.sum_apply]
  exact Finset.sum_nonneg fun j _ ↦ Matrix.rowL1Norm_nonneg _ r

/-- Overapproximating state interval box $\mathcal{A}_k^x$ at step `k`. -/
noncomputable def stateTubeBox {nx d : ℕ}
    (z : ℕ → Fin nx → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) : Box nx :=
  centerRadiusBox
    (z k + ∑ j ∈ Finset.range k, PhiX k j *ᵥ cbar j)
    (∑ j ∈ Finset.range k, (PhiX k j * Ebar j).rowL1Norm)
    (fun ix ↦ by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun j _ ↦
      Matrix.rowL1Norm_nonneg _ ix)

theorem stateTubeBox_def {nx d : ℕ}
    (z : ℕ → Fin nx → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) :
    stateTubeBox z PhiX cbar Ebar k =
      centerRadiusBox
        (z k + ∑ j ∈ Finset.range k, PhiX k j *ᵥ cbar j)
        (∑ j ∈ Finset.range k, (PhiX k j * Ebar j).rowL1Norm)
        (fun ix ↦ by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun j _ ↦
          Matrix.rowL1Norm_nonneg _ ix) := by
  rw [stateTubeBox]

/-- Overapproximating input interval box $\mathcal{A}_k^u$ at step `k`. -/
noncomputable def inputTubeBox {nx nu d : ℕ}
    (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) : Box nu :=
  centerRadiusBox
    (v k + ∑ j ∈ Finset.range k, PhiU k j *ᵥ cbar j)
    (∑ j ∈ Finset.range k, (PhiU k j * Ebar j).rowL1Norm)
    (fun iu ↦ by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun j _ ↦
      Matrix.rowL1Norm_nonneg _ iu)

theorem inputTubeBox_def {nx nu d : ℕ}
    (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) :
    inputTubeBox v PhiU cbar Ebar k =
      centerRadiusBox
        (v k + ∑ j ∈ Finset.range k, PhiU k j *ᵥ cbar j)
        (∑ j ∈ Finset.range k, (PhiU k j * Ebar j).rowL1Norm)
        (fun iu ↦ by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun j _ ↦
          Matrix.rowL1Norm_nonneg _ iu) := by
  rw [inputTubeBox]

/-- Overapproximating state-input interval box $\mathcal{A}_k = ([z_k^\top, v_k^\top]^\top +
\bm{\mu}_k) \oplus \mathrm{diag}(\bm{\sigma}_k)\mathcal{E}_{n_x + n_u}$ of
`\eqref{eq:zontope_combination_interval}` instantiated with $\bm{\mu}_k = h_k^\mu$ and
$\bm{\sigma}_k = h_k^\sigma$. -/
noncomputable def tubeStateBox {nx nu d : ℕ}
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) : Box (nx + nu) :=
  centerRadiusBox
    (concatStateInput (z k) (v k) + tubeCenter PhiX PhiU cbar k)
    (tubeWidth PhiX PhiU Ebar k)
    (tubeWidth_nonneg PhiX PhiU Ebar k)

theorem tubeStateBox_def {nx nu d : ℕ}
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) :
    tubeStateBox z v PhiX PhiU cbar Ebar k =
      centerRadiusBox
        (concatStateInput (z k) (v k) + tubeCenter PhiX PhiU cbar k)
        (tubeWidth PhiX PhiU Ebar k)
        (tubeWidth_nonneg PhiX PhiU Ebar k) := by
  rw [tubeStateBox]

/-- Exact equivalence between membership of `[x, u]` in the stacked tube box `tubeStateBox`
and separate membership in `stateTubeBox` and `inputTubeBox`. -/
theorem mem_tubeStateBox_concatStateInput {nx nu d : ℕ}
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    {PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {cbar : ℕ → Fin nx → ℝ} {Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ}
    {k : ℕ} {x : Fin nx → ℝ} {u : Fin nu → ℝ} :
    boxMem (tubeStateBox z v PhiX PhiU cbar Ebar k) (concatStateInput x u) ↔
      x ∈ boxSet (stateTubeBox z PhiX cbar Ebar k) ∧
        u ∈ boxSet (inputTubeBox v PhiU cbar Ebar k) := by
  have htc_inl : ∀ ix : Fin nx,
      tubeCenter PhiX PhiU cbar k (finSumFinEquiv (Sum.inl ix)) =
        ∑ j ∈ Finset.range k, (PhiX k j *ᵥ cbar j) ix := fun ix ↦ by
    rw [tubeCenter_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [phiStacked_mulVec_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  have htc_inr : ∀ iu : Fin nu,
      tubeCenter PhiX PhiU cbar k (finSumFinEquiv (Sum.inr iu)) =
        ∑ j ∈ Finset.range k, (PhiU k j *ᵥ cbar j) iu := fun iu ↦ by
    rw [tubeCenter_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [phiStacked_mulVec_apply, Equiv.symm_apply_apply, Sum.elim_inr]
  have htw_inl : ∀ ix : Fin nx,
      tubeWidth PhiX PhiU Ebar k (finSumFinEquiv (Sum.inl ix)) =
        ∑ j ∈ Finset.range k, (PhiX k j * Ebar j).rowL1Norm ix := fun ix ↦ by
    rw [tubeWidth_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [phiStacked_mul, rowL1Norm_phiStacked_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  have htw_inr : ∀ iu : Fin nu,
      tubeWidth PhiX PhiU Ebar k (finSumFinEquiv (Sum.inr iu)) =
        ∑ j ∈ Finset.range k, (PhiU k j * Ebar j).rowL1Norm iu := fun iu ↦ by
    rw [tubeWidth_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [phiStacked_mul, rowL1Norm_phiStacked_apply, Equiv.symm_apply_apply, Sum.elim_inr]
  rw [tubeStateBox_def, mem_centerRadiusBox_iff, mem_boxSet_iff, mem_boxSet_iff,
    stateTubeBox_def, inputTubeBox_def, mem_centerRadiusBox_iff, mem_centerRadiusBox_iff,
    ← finSumFinEquiv.forall_congr_right, Sum.forall]
  simp only [Pi.add_apply, Finset.sum_apply, concatStateInput_inl, concatStateInput_inr,
    htc_inl, htc_inr, htw_inl, htw_inr]

private theorem mem_genTubeBox_of_mem_genTubeSet {nx nout d : ℕ}
    {nom : ℕ → Fin nout → ℝ}
    {Phi : ℕ → ℕ → Matrix (Fin nout) (Fin nx) ℝ}
    {cbar : ℕ → Fin nx → ℝ} {Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ}
    {k : ℕ} {y : Fin nout → ℝ}
    (hy : y ∈ genTubeSet nom Phi cbar Ebar k) :
    y ∈ boxSet (centerRadiusBox
      (nom k + ∑ j ∈ Finset.range k, Phi k j *ᵥ cbar j)
      (∑ j ∈ Finset.range k, (Phi k j * Ebar j).rowL1Norm)
      (fun idx ↦ by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun j _ ↦
        Matrix.rowL1Norm_nonneg _ idx)) := by
  obtain ⟨w, hw, rfl⟩ := hy
  rw [mem_boxSet_iff, mem_centerRadiusBox_iff]
  intro idx
  have hdiff :
      (nom k + ∑ j ∈ Finset.range k, Phi k j *ᵥ (cbar j + Ebar j *ᵥ w j)) idx -
        (nom k + ∑ j ∈ Finset.range k, Phi k j *ᵥ cbar j) idx =
      ∑ j ∈ Finset.range k, ((Phi k j * Ebar j) *ᵥ w j) idx := by
    simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  exact abs_mulVec_le_rowL1Norm_of_mem_unitBall (Phi k j * Ebar j) (hw j hj) idx

/-- Dual-norm state box containment: every `x ∈ tubeStateSet z PhiX cbar Ebar k` lies in
`boxSet (stateTubeBox z PhiX cbar Ebar k)`. -/
theorem mem_stateTubeBox_of_mem_tubeStateSet {nx d : ℕ}
    {z : ℕ → Fin nx → ℝ} {PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {cbar : ℕ → Fin nx → ℝ} {Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ}
    {k : ℕ} {x : Fin nx → ℝ} (hx : x ∈ tubeStateSet z PhiX cbar Ebar k) :
    x ∈ boxSet (stateTubeBox z PhiX cbar Ebar k) :=
  mem_genTubeBox_of_mem_genTubeSet hx

/-- Dual-norm input box containment: every `u ∈ tubeInputSet v PhiU cbar Ebar k` lies in
`boxSet (inputTubeBox v PhiU cbar Ebar k)`. -/
theorem mem_inputTubeBox_of_mem_tubeInputSet {nx nu d : ℕ}
    {v : ℕ → Fin nu → ℝ} {PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {cbar : ℕ → Fin nx → ℝ} {Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ}
    {k : ℕ} {u : Fin nu → ℝ} (hu : u ∈ tubeInputSet v PhiU cbar Ebar k) :
    u ∈ boxSet (inputTubeBox v PhiU cbar Ebar k) :=
  mem_genTubeBox_of_mem_genTubeSet hu

/-- Stagewise linear constraint tightening $h_k(\mathbf{\Phi}, \bm{\mathcal{D}}) =
\sum_{j=0}^{k-1} (G_k \mathbf{\Phi}_{k,j} \bar{c}_j +
\|G_k \mathbf{\Phi}_{k,j} \bar{E}_j\|_{1,\mathrm{r}})$ of `\eqref{eq:tight_constraint}`. -/
noncomputable def stageTightening {nx nu nc d : ℕ}
    (G : Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) : Fin nc → ℝ :=
  ∑ j ∈ Finset.range k,
    (G *ᵥ (phiStacked (PhiX k j) (PhiU k j) *ᵥ cbar j) +
      (G * phiStacked (PhiX k j) (PhiU k j) * Ebar j).rowL1Norm)

theorem stageTightening_def {nx nu nc d : ℕ}
    (G : Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) :
    stageTightening G PhiX PhiU cbar Ebar k =
      ∑ j ∈ Finset.range k,
        (G *ᵥ (phiStacked (PhiX k j) (PhiU k j) *ᵥ cbar j) +
          (G * phiStacked (PhiX k j) (PhiU k j) * Ebar j).rowL1Norm) := by
  rw [stageTightening]

/-- Block decomposition of `stageTightening` when `G = [Gx  Gu]` splits into state and input
constraint matrices (`g_k(x, u) = G_x x + G_u u`). -/
theorem stageTightening_fromCols {nx nu nc d : ℕ}
    (Gx : Matrix (Fin nc) (Fin nx) ℝ) (Gu : Matrix (Fin nc) (Fin nu) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (k : ℕ) :
    let G : Matrix (Fin nc) (Fin (nx + nu)) ℝ :=
      Matrix.of fun i r ↦ (Matrix.fromCols Gx Gu) i (finSumFinEquiv.symm r)
    stageTightening G PhiX PhiU cbar Ebar k =
      ∑ j ∈ Finset.range k,
        ((Gx * PhiX k j + Gu * PhiU k j) *ᵥ cbar j +
          ((Gx * PhiX k j + Gu * PhiU k j) * Ebar j).rowL1Norm) := by
  intro G
  rw [stageTightening]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : G * phiStacked (PhiX k j) (PhiU k j) = Gx * PhiX k j + Gu * PhiU k j := by
    ext i c
    simp only [G, Matrix.mul_apply, Matrix.add_apply, phiStacked_apply]
    calc ∑ r : Fin (nx + nu),
          Matrix.fromCols Gx Gu i (finSumFinEquiv.symm r) *
            Sum.elim (fun ix ↦ PhiX k j ix c) (fun iu ↦ PhiU k j iu c) (finSumFinEquiv.symm r)
        = ∑ s : Fin nx ⊕ Fin nu,
            Matrix.fromCols Gx Gu i s *
              Sum.elim (fun ix ↦ PhiX k j ix c) (fun iu ↦ PhiU k j iu c) s :=
          Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ ↦ rfl
      _ = (∑ ix : Fin nx, Gx i ix * PhiX k j ix c) +
            ∑ iu : Fin nu, Gu i iu * PhiU k j iu c := by
          simp [Fintype.sum_sum_type]
  have hvec : G *ᵥ (phiStacked (PhiX k j) (PhiU k j) *ᵥ cbar j) =
      (Gx * PhiX k j + Gu * PhiU k j) *ᵥ cbar j := by
    rw [Matrix.mulVec_mulVec, hmul]
  rw [hvec, hmul]

/-- Terminal linear constraint tightening $h^f(\mathbf{\Phi}, \bm{\mathcal{D}}) =
\sum_{j=0}^{N-1} (G_N \mathbf{\Phi}^{\mathrm{x}}_{N,j} \bar{c}_j +
\|G_N \mathbf{\Phi}^{\mathrm{x}}_{N,j} \bar{E}_j\|_{1,\mathrm{r}})$ of
`\eqref{eq:tight_terminal_constraint}`. -/
noncomputable def termTightening {nx nf d : ℕ}
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (N : ℕ) : Fin nf → ℝ :=
  ∑ j ∈ Finset.range N,
    (GN *ᵥ (PhiX N j *ᵥ cbar j) + (GN * PhiX N j * Ebar j).rowL1Norm)

theorem termTightening_def {nx nf d : ℕ}
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (N : ℕ) :
    termTightening GN PhiX cbar Ebar N =
      ∑ j ∈ Finset.range N,
        (GN *ᵥ (PhiX N j *ᵥ cbar j) + (GN * PhiX N j * Ebar j).rowL1Norm) := by
  rw [termTightening]

/-- Surrogate system-level response cost $\tilde{H}_0(\mathbf{\Phi}, \bm{\mathcal{D}})$ of
`\eqref{eq:surrogate_cost_h0}`. -/
noncomputable def surrogateCostH0 {nx nu d : ℕ}
    (Q_sqrt : Matrix (Fin nx) (Fin nx) ℝ)
    (R_sqrt : Matrix (Fin nu) (Fin nu) ℝ)
    (QN_sqrt : Matrix (Fin nx) (Fin nx) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N,
    ((∑ k ∈ Finset.Ico j N,
      (‖Q_sqrt * PhiX k j * Ebar j‖ ^ 2 + ‖R_sqrt * PhiU k j * Ebar j‖ ^ 2)) +
      ‖QN_sqrt * PhiX N j * Ebar j‖ ^ 2)

theorem surrogateCostH0_def {nx nu d : ℕ}
    (Q_sqrt : Matrix (Fin nx) (Fin nx) ℝ)
    (R_sqrt : Matrix (Fin nu) (Fin nu) ℝ)
    (QN_sqrt : Matrix (Fin nx) (Fin nx) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (N : ℕ) :
    surrogateCostH0 Q_sqrt R_sqrt QN_sqrt PhiX PhiU Ebar N =
      ∑ j ∈ Finset.range N,
        ((∑ k ∈ Finset.Ico j N,
          (‖Q_sqrt * PhiX k j * Ebar j‖ ^ 2 + ‖R_sqrt * PhiU k j * Ebar j‖ ^ 2)) +
          ‖QN_sqrt * PhiX N j * Ebar j‖ ^ 2) := by
  rw [surrogateCostH0]

/-- Nonnegativity of `surrogateCostH0`. -/
theorem surrogateCostH0_nonneg {nx nu d : ℕ}
    (Q_sqrt : Matrix (Fin nx) (Fin nx) ℝ)
    (R_sqrt : Matrix (Fin nu) (Fin nu) ℝ)
    (QN_sqrt : Matrix (Fin nx) (Fin nx) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (N : ℕ) :
    0 ≤ surrogateCostH0 Q_sqrt R_sqrt QN_sqrt PhiX PhiU Ebar N := by
  rw [surrogateCostH0]
  refine Finset.sum_nonneg fun j _ ↦ add_nonneg ?_ (sq_nonneg _)
  exact Finset.sum_nonneg fun k _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Differentiable linearization-error cost penalty $J_{\mathrm{err}}(\mathbf{z}, \mathbf{v}) =
\sum_{j=0}^{N-1} \sum_{k=j}^{N-1} \|\mathbf{\Phi}_{k,j} \mathcal{Z}_r(z_j, v_j, \bm{\mu}_j,
\bm{\sigma}_j)\|_{\mathcal{F}}^2$ of `\eqref{eq:linearization_error_cost_penalty}`. -/
noncomputable def linErrorPenaltyCost {nx nu d : ℕ}
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ico j N,
    ‖phiStacked (PhiX k j) (PhiU k j) * Ebar j‖ ^ 2

theorem linErrorPenaltyCost_def {nx nu d : ℕ}
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (N : ℕ) :
    linErrorPenaltyCost PhiX PhiU Ebar N =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ico j N,
        ‖phiStacked (PhiX k j) (PhiU k j) * Ebar j‖ ^ 2 := by
  rw [linErrorPenaltyCost]

/-- Nonnegativity of `linErrorPenaltyCost`. -/
theorem linErrorPenaltyCost_nonneg {nx nu d : ℕ}
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ)
    (N : ℕ) :
    0 ≤ linErrorPenaltyCost PhiX PhiU Ebar N := by
  rw [linErrorPenaltyCost]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Robust stagewise linear constraint satisfaction: if `(Gx *ᵥ z k + Gu *ᵥ v k +
stageTightening G PhiX PhiU cbar Ebar k) i ≤ 0` for `G = [Gx  Gu]`, then for every coupled
disturbance sequence `w` with `∀ j ∈ Finset.range k, w j ∈ unitBall d` and
`ds j = cbar j + Ebar j *ᵥ w j`, `(Gx *ᵥ x + Gu *ᵥ u) i ≤ 0`. -/
theorem linear_constraint_satisfied_of_tightened {nx nu nc d : ℕ}
    (Gx : Matrix (Fin nc) (Fin nx) ℝ) (Gu : Matrix (Fin nc) (Fin nu) ℝ)
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    {PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {cbar : ℕ → Fin nx → ℝ} {Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ}
    {k : ℕ} {i : Fin nc}
    (htight :
      let G : Matrix (Fin nc) (Fin (nx + nu)) ℝ :=
        Matrix.of fun r c ↦ (Matrix.fromCols Gx Gu) r (finSumFinEquiv.symm c)
      (Gx *ᵥ z k + Gu *ᵥ v k + stageTightening G PhiX PhiU cbar Ebar k) i ≤ 0)
    {w : ℕ → Fin d → ℝ} (hw : ∀ j ∈ Finset.range k, w j ∈ unitBall d) :
    let ds := fun j ↦ cbar j + Ebar j *ᵥ w j
    let x := z k + ∑ j ∈ Finset.range k, PhiX k j *ᵥ ds j
    let u := v k + ∑ j ∈ Finset.range k, PhiU k j *ᵥ ds j
    (Gx *ᵥ x + Gu *ᵥ u) i ≤ 0 := by
  intro ds x u
  have hdecomp : (Gx *ᵥ x + Gu *ᵥ u) i =
      (Gx *ᵥ z k + Gu *ᵥ v k) i +
        ∑ j ∈ Finset.range k,
          (((Gx * PhiX k j + Gu * PhiU k j) *ᵥ cbar j) i +
            (((Gx * PhiX k j + Gu * PhiU k j) * Ebar j) *ᵥ w j) i) := by
    simp only [x, u, ds, Matrix.mulVec_add, Matrix.mulVec_sum, Pi.add_apply, Finset.sum_apply,
      Matrix.add_mulVec, Matrix.mulVec_mulVec]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.add_mulVec, Pi.add_apply]
    ring
  have hbound : (Gx *ᵥ x + Gu *ᵥ u) i ≤
      (Gx *ᵥ z k + Gu *ᵥ v k +
        stageTightening
          (Matrix.of fun r c ↦ (Matrix.fromCols Gx Gu) r (finSumFinEquiv.symm c))
          PhiX PhiU cbar Ebar k) i := by
    rw [hdecomp, stageTightening_fromCols]
    simp only [Pi.add_apply, Finset.sum_apply]
    gcongr with j hj
    exact (le_abs_self _).trans
      (abs_mulVec_le_rowL1Norm_of_mem_unitBall
        ((Gx * PhiX k j + Gu * PhiU k j) * Ebar j) (hw j hj) i)
  exact le_trans hbound htight

/-- Robust terminal linear constraint satisfaction: if `(GN *ᵥ z N + termTightening GN PhiX cbar
Ebar N) i ≤ 0`, then `(GN *ᵥ x) i ≤ 0` for every `x ∈ tubeStateSet z PhiX cbar Ebar N`. -/
theorem term_constraint_satisfied_of_tightened {nx nf d : ℕ}
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    {z : ℕ → Fin nx → ℝ}
    {PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {cbar : ℕ → Fin nx → ℝ} {Ebar : ℕ → Matrix (Fin nx) (Fin d) ℝ}
    {N : ℕ} {i : Fin nf}
    (htight : (GN *ᵥ z N + termTightening GN PhiX cbar Ebar N) i ≤ 0)
    {x : Fin nx → ℝ} (hx : x ∈ tubeStateSet z PhiX cbar Ebar N) :
    (GN *ᵥ x) i ≤ 0 := by
  obtain ⟨w, hw, rfl⟩ := hx
  have hmul : (GN *ᵥ (z N + ∑ j ∈ Finset.range N, PhiX N j *ᵥ (cbar j + Ebar j *ᵥ w j))) i =
      (GN *ᵥ z N) i +
        ∑ j ∈ Finset.range N,
          ((GN *ᵥ (PhiX N j *ᵥ cbar j)) i + ((GN * PhiX N j * Ebar j) *ᵥ w j) i) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sum, Pi.add_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.add_apply]
  have hbound : (GN *ᵥ (z N + ∑ j ∈ Finset.range N, PhiX N j *ᵥ (cbar j + Ebar j *ᵥ w j))) i ≤
      (GN *ᵥ z N + termTightening GN PhiX cbar Ebar N) i := by
    rw [hmul, termTightening_def]
    simp only [Pi.add_apply, Finset.sum_apply]
    gcongr with j hj
    exact (le_abs_self _).trans
      (abs_mulVec_le_rowL1Norm_of_mem_unitBall (GN * PhiX N j * Ebar j) (hw j hj) i)
  exact le_trans hbound htight

/-! ### Combined residual maps -/

/-- Horizontal matrix concatenation `[E_nom  Rbar] ∈ ℝ^{n_x × (n_x + n_x)}` of the nominal
disturbance scaling `E(z_k)` and the residual error zonotope generator `R̄_k`
(`\eqref{eq:zonotope_combination_concat}`). -/
def combinedGenerator {nx : ℕ} (E_nom Rbar : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx) (Fin (nx + nx)) ℝ :=
  Matrix.of fun i (c : Fin (nx + nx)) ↦
    (Matrix.fromCols E_nom Rbar) i (finSumFinEquiv.symm c)

@[simp, grind =]
lemma combinedGenerator_apply {nx : ℕ} (E_nom Rbar : Matrix (Fin nx) (Fin nx) ℝ)
    (i : Fin nx) (c : Fin (nx + nx)) :
    combinedGenerator E_nom Rbar i c =
      (Matrix.fromCols E_nom Rbar) i (finSumFinEquiv.symm c) := by
  rw [combinedGenerator]; rfl

/-- Soundness predicate for a zonotopic residual map `(cbar, Rbar)` over a state-input box `A_box`:
for every `(x, u) ∈ boxSet A_box` and `w ∈ unitBall nx`, the combined residual error
`residualError f E A B z x v u w` belongs to `zonoSet cbar Rbar` (`\eqref{eq:lin_bound}`). -/
def IsSoundResidualZonoMap {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) (A_box : Box (nx + nu))
    (cbar : Fin nx → ℝ) (Rbar : Matrix (Fin nx) (Fin nx) ℝ) : Prop :=
  ∀ (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nx → ℝ),
    boxMem A_box (concatStateInput x u) → w ∈ unitBall nx →
      residualError f E A B z x v u w ∈ zonoSet cbar Rbar

theorem isSoundResidualZonoMap_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) (A_box : Box (nx + nu))
    (cbar : Fin nx → ℝ) (Rbar : Matrix (Fin nx) (Fin nx) ℝ) :
    IsSoundResidualZonoMap f E A B z v A_box cbar Rbar =
      ∀ (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nx → ℝ),
        boxMem A_box (concatStateInput x u) → w ∈ unitBall nx →
          residualError f E A B z x v u w ∈ zonoSet cbar Rbar := by
  rw [IsSoundResidualZonoMap]

@[simp, grind =]
lemma isSoundResidualZonoMap_iff {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ}
    {z : Fin nx → ℝ} {v : Fin nu → ℝ} {A_box : Box (nx + nu)}
    {cbar : Fin nx → ℝ} {Rbar : Matrix (Fin nx) (Fin nx) ℝ} :
    IsSoundResidualZonoMap f E A B z v A_box cbar Rbar ↔
      ∀ (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nx → ℝ),
        boxMem A_box (concatStateInput x u) → w ∈ unitBall nx →
          residualError f E A B z x v u w ∈ zonoSet cbar Rbar := by
  rw [IsSoundResidualZonoMap]

/-- Minkowski sum inclusion for `totalError`: whenever `IsSoundResidualZonoMap` holds on `A_box`,
`totalError f E A B z x v u w` belongs to `zonoSet cbar (combinedGenerator (E z) Rbar)`. -/
theorem totalError_mem_combinedGenerator_of_isSoundResidualZonoMap {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ}
    {z x : Fin nx → ℝ} {v u : Fin nu → ℝ} {w : Fin nx → ℝ}
    {A_box : Box (nx + nu)} {cbar : Fin nx → ℝ} {Rbar : Matrix (Fin nx) (Fin nx) ℝ}
    (hsound : IsSoundResidualZonoMap f E A B z v A_box cbar Rbar)
    (hxu : boxMem A_box (concatStateInput x u)) (hw : w ∈ unitBall nx) :
    totalError f E A B z x v u w ∈ zonoSet cbar (combinedGenerator (E z) Rbar) := by
  have hsum := zonoSet_add_zonoSet (0 : Fin nx → ℝ) cbar (E z) Rbar
  rw [zero_add] at hsum
  change zonoSet 0 (E z) + zonoSet cbar Rbar = zonoSet cbar (combinedGenerator (E z) Rbar) at hsum
  rw [← hsum, totalError_def]
  refine Set.add_mem_add ?_ (hsound x u w hxu hw)
  rw [mem_zonoSet_iff]
  exact ⟨w, hw, by simp⟩

/-- CROWN soundness bridge: given CROWN affine bounds on `α ↦ f (splitState α) (splitInput α)`
over `A_box` containing `(z, v)` and an interval enclosure `E_box` of `E` over `A_box`, the
zonotope `(gammaCenter, gammaRadius)` formed from `crownRemainderBox` satisfies
`IsSoundResidualZonoMap`. -/
theorem isSoundResidualZonoMap_of_crown {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {A_box : Box (nx + nu)} {z : Fin nx → ℝ} {v : Fin nu → ℝ}
    {W_lo W_hi : Matrix (Fin nx) (Fin (nx + nu)) ℝ} {b_lo b_hi : Fin nx → ℝ}
    {E_box : IntervalMatrix nx nx}
    (hf : DifferentiableAt ℝ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f q.1 q.2) (z, v))
    (hzv : boxMem A_box (concatStateInput z v))
    (hbound : SatisfiesAffineBounds (fun α ↦ f (splitState α) (splitInput α))
      A_box W_lo W_hi b_lo b_hi)
    (hE : ∀ x u, boxMem A_box (concatStateInput x u) → intervalMatrixMem E_box (E x)) :
    let r_lin := crownRemainderBox (fun α ↦ f (splitState α) (splitInput α))
      A_box (concatStateInput z v) W_lo W_hi b_lo b_hi hzv hbound
    IsSoundResidualZonoMap f E (linearizationA f z v) (linearizationB f z v)
      z v A_box (gammaCenter r_lin E_box (E z)) (gammaRadius r_lin E_box (E z)) := by
  intro r_lin x u w hxu hw
  exact neural_residualError_mem_zonoMap hf hzv hxu hbound (hE x u hxu) hw

/-- Path-based Hessian (PBH) soundness bridge: given a `C^2` map `f` on an open set `U ⊇ boxSet
A_box`, an interval Hessian enclosure `H` over `A_box`, and an interval enclosure `E_box` of `E`
over `A_box`, the zonotope `(gammaCenter, gammaRadius)` formed from `pathHessianBound` satisfies
`IsSoundResidualZonoMap`. -/
theorem isSoundResidualZonoMap_of_pathHessian {nx nu : ℕ}
    {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {H : Box (nx + nu) → Fin nx → Fin (nx + nu) → Fin (nx + nu) → RealInterval}
    {A_box : Box (nx + nu)} {U : Set (Fin (nx + nu) → ℝ)}
    (hU : IsOpen U) (hAU : boxSet A_box ⊆ U)
    (hf_cd : ContDiffOn ℝ 2 (fun α ↦ f (splitState α) (splitInput α)) U)
    (hH : IsIntervalHessianEnclosure (fun α ↦ f (splitState α) (splitInput α)) H A_box)
    {z : Fin nx → ℝ} {v : Fin nu → ℝ}
    (hzv : boxMem A_box (concatStateInput z v))
    {E_box : IntervalMatrix nx nx}
    (hE : ∀ x u, boxMem A_box (concatStateInput x u) → intervalMatrixMem E_box (E x)) :
    let r_lin : Box nx := fun ℓ ↦ pathHessianBound H A_box (concatStateInput z v) hzv ℓ
    IsSoundResidualZonoMap f E (linearizationA f z v) (linearizationB f z v)
      z v A_box (gammaCenter r_lin E_box (E z)) (gammaRadius r_lin E_box (E z)) := by
  have hf_diff :
      DifferentiableAt ℝ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f q.1 q.2) (z, v) := by
    let concatL : ((Fin nx → ℝ) × (Fin nu → ℝ)) →L[ℝ] (Fin (nx + nu) → ℝ) :=
      ContinuousLinearMap.pi fun k ↦
        Sum.elim
          (fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nx ↦ ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (Fin nx → ℝ) (Fin nu → ℝ)))
          (fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nu ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ (Fin nx → ℝ) (Fin nu → ℝ)))
          (finSumFinEquiv.symm k)
    have hconcatL : ∀ q : (Fin nx → ℝ) × (Fin nu → ℝ),
        concatL q = concatStateInput q.1 q.2 := fun q ↦ by
      ext k
      simp only [concatL, ContinuousLinearMap.pi_apply, concatStateInput_apply]
      rcases finSumFinEquiv.symm k with i | j <;> rfl
    have hcomp :
        (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f q.1 q.2) =
          (fun α ↦ f (splitState α) (splitInput α)) ∘ concatL := by
      funext q
      simp [Function.comp_apply, hconcatL q]
    have hcd : ContDiffAt ℝ 2 (fun α ↦ f (splitState α) (splitInput α))
        (concatL (z, v)) := by
      rw [hconcatL]
      exact hf_cd.contDiffAt (hU.mem_nhds (hAU ((mem_boxSet_iff).mpr hzv)))
    rw [hcomp]
    exact (hcd.differentiableAt (by simp)).comp (z, v) concatL.differentiableAt
  intro r_lin x u w hxu hw
  have hlin : linError f (linearizationA f z v) (linearizationB f z v) z x v u ∈ boxSet r_lin := by
    rw [linError_eq_taylorRemainderVec hf_diff, mem_boxSet_iff]
    exact taylorRemainderVec_mem_pathHessianBound hU hAU hf_cd hH hxu hzv
  exact residualError_mem_zonoMap hlin (hE x u hxu) hw

end Papers.arxiv_2607_01203
