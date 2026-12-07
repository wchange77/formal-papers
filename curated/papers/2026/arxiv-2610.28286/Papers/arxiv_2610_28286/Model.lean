module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Ilin, Peter Richtárik, "Local Work,
   Global Progress: A Convergence Theory of AI Agent Collaboration", arXiv:2610.28286 (v1),
   https://arxiv.org/abs/2610.28286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Corrected Local Search Model, Dependency Graph, and Merge Protocols

This module formalizes the foundational block-optimization setup of Ilin and Richtárik,
*"Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration"*
(`arXiv:2610.28286v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Product block domains and updates `blockUpdate` and `subsetUpdate` (`eq:problem`, `eq:global`,
  `eq:additive`).
- Global optimum `globalMin`, objective gap `gap` (`eq:gap`), conditional block change
  `condChange` (`eq:global`), exact correction `exactCorrection` (`eq:correction`), corrected
  surrogate objective `surrogateChange` (`eq:surrogate`), surrogate minimum `surrogateMin`,
  best block decrease `bestBlockDecrease` (`eq:gap`), verified gain `verifiedGain` (`eq:gain`),
  and anchoring `IsAnchored`.
- Factor decompositions `IsFactorDecomp` (`eq:factor-definition`), dependency graphs `depGraph`,
  the `(maxDegree + 1)`-colorability bound, exact additivity over independent block subsets
  (`eq:additive`), and the separable and single-factor special cases.
- Best-color merging `bestColorMerge` (`alg:protocol`, `eq:merge`) and best-combination and
  greedy-combination merging `bestCombinationMerge` and `greedyCombinationMerge`
  (`alg:best-combination`).
-/

public section

namespace Papers.arxiv_2610_28286

/-! ### Block Updates -/

section BlockUpdates

variable {B : Type*} {X : B → Type*}

/-- Replace block `b` of `x` with `u`, leaving all other blocks unchanged (`eq:global`). -/
noncomputable def blockUpdate (x : ∀ b, X b) (b : B) (u : X b) : ∀ b', X b' := by
  classical
  exact fun b' ↦ if h : b' = b then h ▸ u else x b'

/-- Definitional expansion of `blockUpdate`. -/
theorem blockUpdate_def (x : ∀ b, X b) (b : B) (u : X b) :
    blockUpdate x b u = fun b' ↦
      @dite (X b') (b' = b) (Classical.propDecidable _) (fun h ↦ h ▸ u) (fun _ ↦ x b') := by
  rfl

/-- Evaluating `blockUpdate x b u` at the updated block `b` returns `u`. -/
@[simp]
theorem blockUpdate_self (x : ∀ b, X b) (b : B) (u : X b) : blockUpdate x b u b = u := by
  rw [blockUpdate_def]
  simp

/-- Evaluating `blockUpdate x b u` at any block `b' ≠ b` returns `x b'`. -/
@[simp]
theorem blockUpdate_of_ne (x : ∀ b, X b) {b b' : B} (h : b' ≠ b) (u : X b) :
    blockUpdate x b u b' = x b' := by
  rw [blockUpdate_def]
  simp [h]

/-- Updating block `b` with its existing value `x b` leaves `x` unchanged. -/
@[simp]
theorem blockUpdate_same_eq (x : ∀ b, X b) (b : B) : blockUpdate x b (x b) = x := by
  classical
  ext b'
  by_cases h : b' = b
  · subst h; simp
  · simp [h]

/-- Sequential updates to the same block keep only the second value. -/
@[simp]
theorem blockUpdate_blockUpdate_same (x : ∀ b, X b) (b : B) (u v : X b) :
    blockUpdate (blockUpdate x b u) b v = blockUpdate x b v := by
  classical
  ext b'
  by_cases h : b' = b
  · subst h; simp
  · simp [h]

/-- Single-block updates at distinct blocks commute. -/
theorem blockUpdate_comm {b₁ b₂ : B} (h : b₁ ≠ b₂) (x : ∀ b, X b) (u₁ : X b₁) (u₂ : X b₂) :
    blockUpdate (blockUpdate x b₁ u₁) b₂ u₂ = blockUpdate (blockUpdate x b₂ u₂) b₁ u₁ := by
  classical
  ext b'
  by_cases h₁ : b' = b₁ <;> by_cases h₂ : b' = b₂
  · exact (h (h₁.symm.trans h₂)).elim
  · subst h₁; simp [h]
  · subst h₂; simp [h.symm]
  · simp [h₁, h₂]

/-- Agreement of `blockUpdate` with `Function.update` when `DecidableEq B` is available. -/
theorem blockUpdate_eq_function_update [DecidableEq B] (x : ∀ b, X b) (b : B) (u : X b) :
    blockUpdate x b u = Function.update x b u := by
  ext b'
  by_cases h : b' = b
  · subst h; simp
  · simp [h]

/-- Simultaneously replace every block `b ∈ S` of `x` with `U b` (`eq:additive`). -/
noncomputable def subsetUpdate (S : Set B) (U x : ∀ b, X b) : ∀ b, X b := by
  classical
  exact fun b ↦ if b ∈ S then U b else x b

/-- Definitional expansion of `subsetUpdate`. -/
theorem subsetUpdate_def (S : Set B) (U x : ∀ b, X b) :
    subsetUpdate S U x = fun b ↦
      @ite (X b) (b ∈ S) (Classical.propDecidable _) (U b) (x b) := by
  rfl

/-- Inside `S`, `subsetUpdate S U x` returns `U b`. -/
@[simp]
theorem subsetUpdate_mem {S : Set B} (U x : ∀ b, X b) {b : B} (hb : b ∈ S) :
    subsetUpdate S U x b = U b := by
  rw [subsetUpdate_def]
  simp [hb]

/-- Outside `S`, `subsetUpdate S U x` returns `x b`. -/
@[simp]
theorem subsetUpdate_notMem {S : Set B} (U x : ∀ b, X b) {b : B} (hb : b ∉ S) :
    subsetUpdate S U x b = x b := by
  rw [subsetUpdate_def]
  simp [hb]

/-- Updating no blocks leaves `x` unchanged. -/
@[simp]
theorem subsetUpdate_empty (U x : ∀ b, X b) : subsetUpdate (∅ : Set B) U x = x := by
  ext b; simp

/-- Updating a singleton `{b}` agrees with `blockUpdate`. -/
theorem subsetUpdate_singleton (U x : ∀ b, X b) (b : B) :
    subsetUpdate ({b} : Set B) U x = blockUpdate x b (U b) := by
  classical
  ext b'
  by_cases h : b' = b
  · subst h; simp
  · simp [h]

/-- Inserting `b` into `S` corresponds to applying `blockUpdate` on `subsetUpdate S U x`. -/
theorem subsetUpdate_insert (S : Set B) (U x : ∀ b, X b) (b : B) :
    subsetUpdate (insert b S) U x = blockUpdate (subsetUpdate S U x) b (U b) := by
  classical
  ext b'
  by_cases h : b' = b
  · subst h; simp
  · by_cases hb' : b' ∈ S <;> simp [h, hb']

/-- Updating a pair `{b₁, b₂}` of distinct blocks equals two successive single-block updates. -/
theorem subsetUpdate_pair {b₁ b₂ : B} (h : b₁ ≠ b₂) (U x : ∀ b, X b) :
    subsetUpdate ({b₁, b₂} : Set B) U x = blockUpdate (blockUpdate x b₁ (U b₁)) b₂ (U b₂) := by
  rw [subsetUpdate_insert, subsetUpdate_singleton, blockUpdate_comm h.symm]

end BlockUpdates

/-! ### Objectives, Corrections, Surrogates, and Verified Gains -/

section Objectives

variable {B : Type*} {X : B → Type*}

/-- Global minimum `F* := inf_{x} F(x)` (`eq:global`). -/
noncomputable def globalMin (F : (∀ b, X b) → ℝ) : ℝ :=
  ⨅ x, F x

/-- Definitional expansion of `globalMin`. -/
theorem globalMin_def (F : (∀ b, X b) → ℝ) : globalMin F = ⨅ x, F x := by
  rfl

/-- Objective gap `Δ(x) := F(x) - F*` (`eq:gap`). -/
noncomputable def gap (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) : ℝ :=
  F x - globalMin F

/-- Definitional expansion of `gap`. -/
theorem gap_def (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) : gap F x = F x - globalMin F := by
  rfl

/-- Exact conditional global change `f_b(u; x) := F(x_{-b}, u) - F(x)` (`eq:global`). -/
noncomputable def condChange (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) (u : X b) : ℝ :=
  F (blockUpdate x b u) - F x

/-- Definitional expansion of `condChange`. -/
theorem condChange_def (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) (u : X b) :
    condChange F x b u = F (blockUpdate x b u) - F x := by
  rfl

/-- Exact correction `R_b(u; x) := f_b(u; x) - (L_b(u) - L_b(x_b))` (`eq:correction`). -/
noncomputable def exactCorrection (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ)
    (b : B) (u : X b) (x : ∀ b, X b) : ℝ :=
  condChange F x b u - (L b u - L b (x b))

/-- Definitional expansion of `exactCorrection`. -/
theorem exactCorrection_def (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ)
    (b : B) (u : X b) (x : ∀ b, X b) :
    exactCorrection F L b u x = condChange F x b u - (L b u - L b (x b)) := by
  rfl

/-- Corrected local objective change `f̂_b(u; x) := L_b(u) - L_b(x_b) + R̂_b(u; x)`
(`eq:surrogate`). -/
noncomputable def surrogateChange (L : ∀ b, X b → ℝ)
    (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) (b : B) (u : X b) (x : ∀ b, X b) : ℝ :=
  L b u - L b (x b) + Rhat b u x

/-- Definitional expansion of `surrogateChange`. -/
theorem surrogateChange_def (L : ∀ b, X b → ℝ)
    (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) (b : B) (u : X b) (x : ∀ b, X b) :
    surrogateChange L Rhat b u x = L b u - L b (x b) + Rhat b u x := by
  rfl

/-- Minimum `f̂_b* := inf_{u} f̂_b(u; x)` of the corrected local objective. -/
noncomputable def surrogateMin (L : ∀ b, X b → ℝ)
    (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) (b : B) (x : ∀ b, X b) : ℝ :=
  ⨅ u, surrogateChange L Rhat b u x

/-- Definitional expansion of `surrogateMin`. -/
theorem surrogateMin_def (L : ∀ b, X b → ℝ)
    (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) (b : B) (x : ∀ b, X b) :
    surrogateMin L Rhat b x = ⨅ u, surrogateChange L Rhat b u x := by
  rfl

/-- Best block decrease `D_b(x) := - inf_{u} f_b(u; x)` (`eq:gap`). -/
noncomputable def bestBlockDecrease (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) : ℝ :=
  - ⨅ u, condChange F x b u

/-- Definitional expansion of `bestBlockDecrease`. -/
theorem bestBlockDecrease_def (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) :
    bestBlockDecrease F x b = - ⨅ u, condChange F x b u := by
  rfl

/-- Nonnegative verified gain `g_b := max 0 (-f_b(u; x))` (`eq:gain`). -/
noncomputable def verifiedGain (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) (u : X b) : ℝ :=
  max 0 (- condChange F x b u)

/-- Definitional expansion of `verifiedGain`. -/
theorem verifiedGain_def (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) (u : X b) :
    verifiedGain F x b u = max 0 (- condChange F x b u) := by
  rfl

/-- Anchoring property: keeping the current block always incurs zero correction
(`R̂_b(x_b; x) = 0`). -/
def IsAnchored (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) : Prop :=
  ∀ b x, Rhat b (x b) x = 0

/-- Characterization of `IsAnchored`. -/
theorem isAnchored_iff (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) :
    IsAnchored Rhat ↔ ∀ b x, Rhat b (x b) x = 0 := by
  rfl

private theorem exists_eq_ciInf_finite {α : Type*} [Finite α] [Nonempty α] (g : α → ℝ) :
    ∃ a, g a = ⨅ x, g x := by
  have := Fintype.ofFinite α
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  refine ⟨a, le_antisymm ?_ (ciInf_le (Set.finite_range g).bddBelow a)⟩
  exact le_ciInf fun x ↦ ha x (Finset.mem_univ x)

/-- On a finite product domain, `globalMin F ≤ F x` for every `x`. -/
theorem globalMin_le [Finite B] [∀ b, Finite (X b)] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) :
    globalMin F ≤ F x := by
  rw [globalMin_def]
  exact ciInf_le (Set.finite_range F).bddBelow x

/-- Lower bound for `globalMin F` from a uniform pointwise lower bound. -/
theorem le_globalMin [∀ b, Nonempty (X b)] {F : (∀ b, X b) → ℝ} {c : ℝ}
    (hc : ∀ x, c ≤ F x) : c ≤ globalMin F := by
  rw [globalMin_def]
  exact le_ciInf hc

/-- On a nonempty finite product domain, `F` attains `globalMin F`. -/
theorem exists_eq_globalMin [Finite B] [∀ b, Finite (X b)] [∀ b, Nonempty (X b)]
    (F : (∀ b, X b) → ℝ) : ∃ x, F x = globalMin F := by
  rw [globalMin_def]
  exact exists_eq_ciInf_finite F

/-- The objective gap `gap F x` is nonnegative on a finite product domain. -/
theorem gap_nonneg [Finite B] [∀ b, Finite (X b)] (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) :
    0 ≤ gap F x := by
  rw [gap_def]
  exact sub_nonneg.mpr (globalMin_le F x)

/-- `gap F x = 0` iff `F x = globalMin F`. -/
theorem gap_eq_zero_iff (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) :
    gap F x = 0 ↔ F x = globalMin F := by
  rw [gap_def, sub_eq_zero]

/-- Keeping the current block has zero conditional global change. -/
@[simp]
theorem condChange_self (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) :
    condChange F x b (x b) = 0 := by
  simp [condChange_def]

/-- The exact correction is always anchored. -/
@[simp]
theorem exactCorrection_self (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ)
    (b : B) (x : ∀ b, X b) : exactCorrection F L b (x b) x = 0 := by
  simp [exactCorrection_def]

/-- An anchored surrogate assigns score zero to keeping the current block. -/
@[simp]
theorem surrogateChange_self_of_anchored {L : ∀ b, X b → ℝ}
    {Rhat : ∀ b, X b → (∀ b', X b') → ℝ} (hR : IsAnchored Rhat)
    (b : B) (x : ∀ b, X b) : surrogateChange L Rhat b (x b) x = 0 := by
  rw [isAnchored_iff] at hR
  simp [surrogateChange_def, hR b x]

/-- Conditional global change equals local change plus exact correction (`eq:correction`). -/
theorem condChange_eq_exactCorrection_add (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ)
    (b : B) (u : X b) (x : ∀ b, X b) :
    condChange F x b u = L b u - L b (x b) + exactCorrection F L b u x := by
  rw [exactCorrection_def]
  linarith

/-- Decomposition of the surrogate change as conditional change plus correction error. -/
theorem surrogateChange_eq_condChange_add (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ)
    (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) (b : B) (u : X b) (x : ∀ b, X b) :
    surrogateChange L Rhat b u x =
      condChange F x b u + (Rhat b u x - exactCorrection F L b u x) := by
  rw [surrogateChange_def, exactCorrection_def]
  linarith

/-- `surrogateMin` is bounded above by `surrogateChange` at every candidate `u`. -/
theorem surrogateMin_le (L : ∀ b, X b → ℝ)
    (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) {b : B} [Finite (X b)] (x : ∀ b, X b) (u : X b) :
    surrogateMin L Rhat b x ≤ surrogateChange L Rhat b u x := by
  rw [surrogateMin_def]
  exact ciInf_le (Set.finite_range _).bddBelow u

/-- Uniform lower bound for `surrogateMin`. -/
theorem le_surrogateMin {b : B} [Nonempty (X b)] {L : ∀ b, X b → ℝ}
    {Rhat : ∀ b, X b → (∀ b', X b') → ℝ} {x : ∀ b, X b} {c : ℝ}
    (hc : ∀ u, c ≤ surrogateChange L Rhat b u x) : c ≤ surrogateMin L Rhat b x := by
  rw [surrogateMin_def]
  exact le_ciInf hc

/-- For an anchored correction, `surrogateMin ≤ 0`. -/
theorem surrogateMin_nonpos_of_anchored {L : ∀ b, X b → ℝ}
    {Rhat : ∀ b, X b → (∀ b', X b') → ℝ} (hR : IsAnchored Rhat)
    (b : B) [Finite (X b)] (x : ∀ b, X b) : surrogateMin L Rhat b x ≤ 0 :=
  (surrogateMin_le L Rhat x (x b)).trans_eq (surrogateChange_self_of_anchored hR b x)

/-- On a finite nonempty block domain, `surrogateChange` attains `surrogateMin`. -/
theorem exists_eq_surrogateMin (L : ∀ b, X b → ℝ)
    (Rhat : ∀ b, X b → (∀ b', X b') → ℝ) (b : B) [Finite (X b)] [Nonempty (X b)]
    (x : ∀ b, X b) :
    ∃ u, surrogateChange L Rhat b u x = surrogateMin L Rhat b x := by
  rw [surrogateMin_def]
  exact exists_eq_ciInf_finite _

/-- The best block decrease `D_b(x)` is nonnegative (`eq:gap`). -/
theorem bestBlockDecrease_nonneg (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (b : B) [Finite (X b)] : 0 ≤ bestBlockDecrease F x b := by
  rw [bestBlockDecrease_def, neg_nonneg]
  calc
    ⨅ u, condChange F x b u ≤ condChange F x b (x b) :=
      ciInf_le (Set.finite_range _).bddBelow (x b)
    _ = 0 := condChange_self F x b

/-- Every single-block decrease `-condChange F x b u` is at most `bestBlockDecrease F x b`. -/
theorem neg_condChange_le_bestBlockDecrease (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (b : B) [Finite (X b)] (u : X b) :
    - condChange F x b u ≤ bestBlockDecrease F x b := by
  rw [bestBlockDecrease_def]
  exact neg_le_neg (ciInf_le (Set.finite_range _).bddBelow u)

/-- Any single-block decrease is bounded above by the global gap (`D_b(x) ≤ Δ(x)`). -/
theorem bestBlockDecrease_le_gap [Finite B] [∀ b, Finite (X b)] (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (b : B) : bestBlockDecrease F x b ≤ gap F x := by
  have : Nonempty (X b) := ⟨x b⟩
  rw [bestBlockDecrease_def, gap_def, neg_le, neg_sub]
  refine le_ciInf fun u ↦ ?_
  rw [condChange_def]
  exact sub_le_sub_right (globalMin_le F (blockUpdate x b u)) (F x)

/-- Every finite block admits a conditional block minimizer attaining `-D_b(x)`. -/
theorem exists_minimizer_condChange (F : (∀ b, X b) → ℝ)
    (x : ∀ b, X b) (b : B) [Finite (X b)] :
    ∃ u : X b, condChange F x b u = - bestBlockDecrease F x b := by
  have : Nonempty (X b) := ⟨x b⟩
  obtain ⟨u, hu⟩ := exists_eq_ciInf_finite (fun u ↦ condChange F x b u)
  exact ⟨u, by rw [hu, bestBlockDecrease_def, neg_neg]⟩

/-- Verified gain is always nonnegative (`eq:gain`). -/
@[simp]
theorem verifiedGain_nonneg (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) (u : X b) :
    0 ≤ verifiedGain F x b u := by
  rw [verifiedGain_def]
  exact le_max_left _ _

/-- The verified gain bounds `-condChange F x b u` from above. -/
theorem neg_condChange_le_verifiedGain (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) (u : X b) :
    - condChange F x b u ≤ verifiedGain F x b u := by
  rw [verifiedGain_def]
  exact le_max_right _ _

/-- Keeping the current block has zero verified gain. -/
@[simp]
theorem verifiedGain_self (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) :
    verifiedGain F x b (x b) = 0 := by
  simp [verifiedGain_def]

/-- `verifiedGain` is positive iff the conditional global change is strictly negative. -/
theorem verifiedGain_pos_iff (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) (u : X b) :
    0 < verifiedGain F x b u ↔ condChange F x b u < 0 := by
  rw [verifiedGain_def, lt_max_iff]
  simp

/-- `verifiedGain` vanishes iff the conditional global change is nonnegative. -/
theorem verifiedGain_eq_zero_iff (F : (∀ b, X b) → ℝ) (x : ∀ b, X b) (b : B) (u : X b) :
    verifiedGain F x b u = 0 ↔ 0 ≤ condChange F x b u := by
  rw [verifiedGain_def, max_eq_left_iff]
  simp

/-- When `verifiedGain` is positive, `condChange` equals `-verifiedGain`. -/
theorem condChange_eq_neg_verifiedGain_of_pos {F : (∀ b, X b) → ℝ} {x : ∀ b, X b}
    {b : B} {u : X b} (h : 0 < verifiedGain F x b u) :
    condChange F x b u = - verifiedGain F x b u := by
  rw [verifiedGain_def] at h ⊢
  have hneg : 0 < - condChange F x b u := by simpa using h
  rw [max_eq_right hneg.le, neg_neg]

end Objectives

/-! ### Factor Decomposition and Dependency Graph -/

section FactorGraph

/-- Factor decomposition `F(x) = ∑ a, ℓ a x` where each factor `ℓ a` depends only on the
blocks in `N a` (`eq:factor-definition`). -/
def IsFactorDecomp {B : Type*} {X : B → Type*} {A : Type*} [Fintype A]
    (F : (∀ b, X b) → ℝ) (N : A → Set B) (ℓ : A → (∀ b, X b) → ℝ) : Prop :=
  (∀ x, F x = ∑ a, ℓ a x) ∧ (∀ a x y, (∀ b ∈ N a, x b = y b) → ℓ a x = ℓ a y)

/-- Characterization of `IsFactorDecomp`. -/
theorem isFactorDecomp_iff {B : Type*} {X : B → Type*} {A : Type*} [Fintype A]
    (F : (∀ b, X b) → ℝ) (N : A → Set B) (ℓ : A → (∀ b, X b) → ℝ) :
    IsFactorDecomp F N ℓ ↔
      (∀ x, F x = ∑ a, ℓ a x) ∧ (∀ a x y, (∀ b ∈ N a, x b = y b) → ℓ a x = ℓ a y) := by
  rfl

/-- Dependency graph joining distinct blocks `b ≠ b'` that share at least one factor `N a`. -/
def depGraph {B A : Type*} (N : A → Set B) : SimpleGraph B where
  Adj b b' := b ≠ b' ∧ ∃ a, b ∈ N a ∧ b' ∈ N a
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ha ↦ ⟨ha.2, ha.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `depGraph`. -/
@[simp]
theorem depGraph_adj {B A : Type*} (N : A → Set B) (b b' : B) :
    (depGraph N).Adj b b' ↔ b ≠ b' ∧ ∃ a, b ∈ N a ∧ b' ∈ N a := by
  rfl

/-- Any finite dependency graph is `(maxDegree + 1)`-colorable. -/
theorem depGraph_colorable_maxDegree_add_one {B A : Type*} [Fintype B] (N : A → Set B)
    [DecidableRel (depGraph N).Adj] :
    (depGraph N).Colorable ((depGraph N).maxDegree + 1) :=
  (SimpleGraph.isSubgraphDegenerate_maxDegree (depGraph N)).colorable_of_finite

/-- Exact additivity of conditional changes over any independent set of blocks (`eq:additive`). -/
theorem sum_condChange_subset_of_indep {B : Type*} {X : B → Type*} {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) {S : Finset B} (hS : (depGraph N).IsIndepSet (S : Set B))
    (U x : ∀ b, X b) :
    F (subsetUpdate (S : Set B) U x) - F x = ∑ b ∈ S, condChange F x b (U b) := by
  classical
  rw [isFactorDecomp_iff] at hF
  rw [hF.1, hF.1, ← Finset.sum_sub_distrib]
  have hcond : ∀ b, condChange F x b (U b) = ∑ a, (ℓ a (blockUpdate x b (U b)) - ℓ a x) := by
    intro b
    rw [condChange_def, hF.1, hF.1, ← Finset.sum_sub_distrib]
  simp_rw [hcond, Finset.sum_comm (s := S) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : ∃ b ∈ S, b ∈ N a
  · obtain ⟨b₀, hb₀S, hb₀N⟩ := ha
    have hsub : ℓ a (subsetUpdate (S : Set B) U x) = ℓ a (blockUpdate x b₀ (U b₀)) := by
      refine hF.2 a _ _ fun b hbN ↦ ?_
      by_cases hbb₀ : b = b₀
      · subst hbb₀; simp [hb₀S]
      · have hbS : b ∉ S := fun hbS ↦
          hS hbS hb₀S hbb₀ ((depGraph_adj N b b₀).mpr ⟨hbb₀, a, hbN, hb₀N⟩)
        simp [hbS, hbb₀]
    rw [hsub]
    symm
    refine Finset.sum_eq_single b₀ (fun b hbS hbb₀ ↦ ?_) (fun hb₀ ↦ (hb₀ hb₀S).elim)
    have hbN : b ∉ N a := fun hbN ↦
      hS hbS hb₀S hbb₀ ((depGraph_adj N b b₀).mpr ⟨hbb₀, a, hbN, hb₀N⟩)
    have hblk : ℓ a (blockUpdate x b (U b)) = ℓ a x := by
      refine hF.2 a _ _ fun b' hb'N ↦ ?_
      exact blockUpdate_of_ne x (fun h ↦ by subst h; exact hbN hb'N) (U b)
    rw [hblk, sub_self]
  · have hsub : ℓ a (subsetUpdate (S : Set B) U x) = ℓ a x :=
      hF.2 a _ _ fun b hbN ↦ subsetUpdate_notMem U x (fun hbS ↦ ha ⟨b, hbS, hbN⟩)
    rw [hsub, sub_self]
    symm
    refine Finset.sum_eq_zero fun b hbS ↦ ?_
    have hbN : b ∉ N a := fun hbN ↦ ha ⟨b, hbS, hbN⟩
    have hblk : ℓ a (blockUpdate x b (U b)) = ℓ a x := by
      refine hF.2 a _ _ fun b' hb'N ↦ ?_
      exact blockUpdate_of_ne x (fun h ↦ by subst h; exact hbN hb'N) (U b)
    rw [hblk, sub_self]

/-- Separable objective with singleton factors has empty dependency graph `⊥`. -/
theorem depGraph_singleton {B : Type*} :
    depGraph (fun b : B ↦ ({b} : Set B)) = ⊥ := by
  ext b₁ b₂
  simp only [depGraph_adj, Set.mem_singleton_iff, SimpleGraph.bot_adj, iff_false, not_and,
    not_exists]
  intro hne b h₁ h₂
  exact hne (h₁.trans h₂.symm)

/-- The singleton-factor dependency graph is `1`-colorable. -/
theorem depGraph_singleton_colorable {B : Type*} :
    (depGraph (fun b : B ↦ ({b} : Set B))).Colorable 1 := by
  rw [depGraph_singleton, SimpleGraph.colorable_one_iff]

/-- Separable objective `F(x) = ∑ b, L b (x b) + c₀` admits a factor decomposition with `⊥`
dependency graph. -/
theorem isFactorDecomp_separable {B : Type*} {X : B → Type*} [Fintype B]
    {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ} {c₀ : ℝ}
    (hF : ∀ x, F x = (∑ b, L b (x b)) + c₀) :
    IsFactorDecomp F (fun a : Option B ↦ a.elim (∅ : Set B) fun b ↦ ({b} : Set B))
      (fun a x ↦ a.elim c₀ fun b ↦ L b (x b)) ∧
      depGraph (fun a : Option B ↦ a.elim (∅ : Set B) fun b ↦ ({b} : Set B)) = ⊥ := by
  refine ⟨(isFactorDecomp_iff _ _ _).mpr ⟨fun x ↦ ?_, fun a x y hxy ↦ ?_⟩, ?_⟩
  · rw [hF, Fintype.sum_option, add_comm]
    rfl
  · cases a with
    | none => rfl
    | some b => exact congrArg (L b) (hxy b rfl)
  · ext b₁ b₂
    simp only [depGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_exists]
    intro hne a h₁ h₂
    cases a with
    | none => exact h₁
    | some b => exact hne (h₁.trans h₂.symm)

/-- A separable objective has identically zero exact correction. -/
theorem exactCorrection_eq_zero_of_separable {B : Type*} {X : B → Type*} [Fintype B]
    {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ} {c₀ : ℝ}
    (hF : ∀ x, F x = (∑ b, L b (x b)) + c₀) (b : B) (u : X b) (x : ∀ b, X b) :
    exactCorrection F L b u x = 0 := by
  rw [exactCorrection_def, condChange_def, hF, hF]
  have hdiff :
      (∑ b' : B, L b' (blockUpdate x b u b')) - ∑ b' : B, L b' (x b') = L b u - L b (x b) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single b (fun b' _ hb' ↦ ?_)
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)).trans ?_
    · rw [blockUpdate_of_ne x hb', sub_self]
    · rw [blockUpdate_self]
  linarith

/-- Single global factor `A = Unit`, `N () = Set.univ` yields the complete dependency graph `⊤`.
-/
theorem depGraph_globalFactor {B : Type*} :
    depGraph (fun _ : Unit ↦ (Set.univ : Set B)) = ⊤ := by
  ext b₁ b₂
  simp

/-- Any objective admits the trivial single-factor decomposition on `Unit`. -/
theorem isFactorDecomp_globalFactor {B : Type*} {X : B → Type*} (F : (∀ b, X b) → ℝ) :
    IsFactorDecomp F (fun _ : Unit ↦ Set.univ) (fun _ x ↦ F x) := by
  rw [isFactorDecomp_iff]
  refine ⟨fun x ↦ by simp, fun _ x y hxy ↦ congrArg F ?_⟩
  ext b
  exact hxy b (Set.mem_univ b)

end FactorGraph

/-! ### Best-Color and Best-Combination / Greedy-Combination Merges -/

section MergeProtocols

variable {B : Type*} {X : B → Type*}

private lemma nonempty_fin_univ_of_coloring {A : Type*} {N : A → Set B} {κ : ℕ}
    [Nonempty B] (χ : (depGraph N).Coloring (Fin κ)) :
    (Finset.univ : Finset (Fin κ)).Nonempty :=
  ⟨χ (Classical.arbitrary B), Finset.mem_univ _⟩

/-- Total verified gain of color class `j` (`alg:protocol`, `eq:merge`). -/
noncomputable def colorGainSum [Fintype B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b)
    (j : Fin κ) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b ↦ χ b = j), verifiedGain F x b (U b)

/-- Definitional expansion of `colorGainSum`. -/
theorem colorGainSum_def [Fintype B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) (j : Fin κ) :
    colorGainSum F χ x U j =
      ∑ b ∈ Finset.univ.filter (fun b ↦ χ b = j), verifiedGain F x b (U b) := by
  rfl

/-- Every color class has nonnegative total verified gain. -/
theorem colorGainSum_nonneg [Fintype B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) (j : Fin κ) :
    0 ≤ colorGainSum F χ x U j := by
  rw [colorGainSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ verifiedGain_nonneg F x _ _

/-- Summing `colorGainSum` across all `κ` colors recovers the sum of all verified gains. -/
theorem sum_colorGainSum_eq [Fintype B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    (∑ j : Fin κ, colorGainSum F χ x U j) = ∑ b : B, verifiedGain F x b (U b) := by
  simp_rw [colorGainSum_def]
  exact Finset.sum_fiberwise Finset.univ χ (fun b ↦ verifiedGain F x b (U b))

/-- Index `j^k` of a color class maximizing total verified gain (`alg:protocol`). -/
noncomputable def bestColorIdx [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) : Fin κ :=
  (Finset.univ.exists_max_image (colorGainSum F χ x U)
    (nonempty_fin_univ_of_coloring χ)).choose

/-- `bestColorIdx` achieves at least the verified gain of any color class `j`. -/
theorem le_colorGainSum_bestColorIdx [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B}
    {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b)
    (j : Fin κ) :
    colorGainSum F χ x U j ≤ colorGainSum F χ x U (bestColorIdx F χ x U) :=
  ((Finset.univ.exists_max_image (colorGainSum F χ x U)
    (nonempty_fin_univ_of_coloring χ)).choose_spec.2) j (Finset.mem_univ j)

/-- Set `S^k` of strictly improving blocks in the selected best color class (`alg:protocol`). -/
noncomputable def bestColorSet [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) : Finset B :=
  @Finset.filter B
    (fun b ↦ χ b = bestColorIdx F χ x U ∧ 0 < verifiedGain F x b (U b))
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `bestColorSet`. -/
theorem bestColorSet_def [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    bestColorSet F χ x U =
      @Finset.filter B
        (fun b ↦ χ b = bestColorIdx F χ x U ∧ 0 < verifiedGain F x b (U b))
        (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `bestColorSet`. -/
@[simp]
theorem mem_bestColorSet [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) (b : B) :
    b ∈ bestColorSet F χ x U ↔
      χ b = bestColorIdx F χ x U ∧ 0 < verifiedGain F x b (U b) := by
  classical
  rw [bestColorSet_def, @Finset.mem_filter]
  simp

/-- `bestColorSet` is contained in the selected color class. -/
theorem bestColorSet_subset_colorClass [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B}
    {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    (bestColorSet F χ x U : Set B) ⊆ χ.colorClass (bestColorIdx F χ x U) := by
  intro b hb
  rw [Finset.mem_coe, mem_bestColorSet] at hb
  exact hb.1

/-- `bestColorSet` is an independent set of `depGraph N`. -/
theorem bestColorSet_isIndepSet [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    (depGraph N).IsIndepSet (bestColorSet F χ x U : Set B) :=
  (χ.isIndepSet_colorClass (bestColorIdx F χ x U)).mono
    (bestColorSet_subset_colorClass F χ x U)

/-- Solution produced by the best-color merge (`alg:protocol`). -/
noncomputable def bestColorMerge [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) : ∀ b, X b :=
  subsetUpdate (bestColorSet F χ x U : Set B) U x

/-- Definitional expansion of `bestColorMerge`. -/
theorem bestColorMerge_def [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    bestColorMerge F χ x U = subsetUpdate (bestColorSet F χ x U : Set B) U x := by
  rfl

/-- Exact global loss drop of `bestColorMerge` (`eq:merge`). -/
theorem bestColorMerge_gain_eq [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    F x - F (bestColorMerge F χ x U) = colorGainSum F χ x U (bestColorIdx F χ x U) := by
  have hadd := sum_condChange_subset_of_indep hF (bestColorSet_isIndepSet F χ x U) U x
  rw [bestColorMerge_def, ← neg_sub (F (subsetUpdate _ U x)) (F x), hadd,
    ← Finset.sum_neg_distrib]
  have hpos :
      (∑ b ∈ bestColorSet F χ x U, - condChange F x b (U b)) =
        ∑ b ∈ bestColorSet F χ x U, verifiedGain F x b (U b) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [mem_bestColorSet] at hb
    rw [condChange_eq_neg_verifiedGain_of_pos hb.2, neg_neg]
  rw [hpos, colorGainSum_def]
  refine Finset.sum_subset (fun b hb ↦ ?_) (fun b hb hnot ↦ ?_)
  · rw [mem_bestColorSet] at hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb.1⟩
  · rw [Finset.mem_filter] at hb
    rw [mem_bestColorSet, not_and] at hnot
    have hle : verifiedGain F x b (U b) ≤ 0 := not_lt.mp (hnot hb.2)
    exact le_antisymm hle (verifiedGain_nonneg F x b (U b))

/-- `bestColorMerge` gains at least the total verified gain of every color class (`eq:merge`). -/
theorem bestColorMerge_gain_ge_max [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b)
    (j : Fin κ) :
    colorGainSum F χ x U j ≤ F x - F (bestColorMerge F χ x U) := by
  rw [bestColorMerge_gain_eq hF]
  exact le_colorGainSum_bestColorIdx F χ x U j

/-- `bestColorMerge` retains at least a `1 / κ` fraction of the total verified gain (`eq:merge`).
-/
theorem bestColorMerge_gain_ge_avg [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    (∑ b : B, verifiedGain F x b (U b)) / (κ : ℝ) ≤ F x - F (bestColorMerge F χ x U) := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr (Fin.pos (χ (Classical.arbitrary B)))
  rw [div_le_iff₀ hκpos, ← sum_colorGainSum_eq F χ x U]
  calc
    (∑ j : Fin κ, colorGainSum F χ x U j)
        ≤ ∑ _j : Fin κ, (F x - F (bestColorMerge F χ x U)) :=
      Finset.sum_le_sum fun j _ ↦ bestColorMerge_gain_ge_max hF χ x U j
    _ = (F x - F (bestColorMerge F χ x U)) * (κ : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- `bestColorMerge` never increases the global loss. -/
theorem bestColorMerge_loss_le [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    F (bestColorMerge F χ x U) ≤ F x := by
  have hnonneg : 0 ≤ F x - F (bestColorMerge F χ x U) := by
    rw [bestColorMerge_gain_eq hF]
    exact colorGainSum_nonneg F χ x U (bestColorIdx F χ x U)
  linarith

/-- Exhaustive best-combination block subset minimizing `S ↦ F (subsetUpdate S U x)`
(`alg:best-combination`). -/
noncomputable def bestCombinationSet [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    Finset B :=
  (Finset.univ.exists_min_image (fun S : Finset B ↦ F (subsetUpdate (S : Set B) U x))
    ⟨∅, Finset.mem_univ _⟩).choose

/-- Solution produced by the exhaustive best-combination merge (`alg:best-combination`). -/
noncomputable def bestCombinationMerge [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    ∀ b, X b :=
  subsetUpdate (bestCombinationSet F x U : Set B) U x

/-- Definitional expansion of `bestCombinationMerge`. -/
theorem bestCombinationMerge_def [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    bestCombinationMerge F x U = subsetUpdate (bestCombinationSet F x U : Set B) U x := by
  rfl

/-- `bestCombinationMerge` achieves loss at most that of every block subset `S`. -/
theorem bestCombinationMerge_le [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b)
    (S : Finset B) : F (bestCombinationMerge F x U) ≤ F (subsetUpdate (S : Set B) U x) :=
  ((Finset.univ.exists_min_image (fun T : Finset B ↦ F (subsetUpdate (T : Set B) U x))
    ⟨∅, Finset.mem_univ _⟩).choose_spec.2) S (Finset.mem_univ S)

/-- `bestCombinationMerge` never increases the global loss. -/
theorem bestCombinationMerge_loss_le [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    F (bestCombinationMerge F x U) ≤ F x := by
  simpa using bestCombinationMerge_le F x U ∅

/-- `bestCombinationMerge` achieves loss at most that of `bestColorMerge`. -/
theorem bestCombinationMerge_le_bestColorMerge [Fintype B] [Nonempty B] {A : Type*}
    {N : A → Set B} {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ))
    (x U : ∀ b, X b) :
    F (bestCombinationMerge F x U) ≤ F (bestColorMerge F χ x U) :=
  bestCombinationMerge_le F x U (bestColorSet F χ x U)

/-- `bestCombinationMerge` retains at least a `1 / κ` fraction of the total verified gain. -/
theorem bestCombinationMerge_gain_ge_avg [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    (∑ b : B, verifiedGain F x b (U b)) / (κ : ℝ) ≤ F x - F (bestCombinationMerge F x U) := by
  have h1 := bestColorMerge_gain_ge_avg hF χ x U
  have h2 := bestCombinationMerge_le_bestColorMerge F χ x U
  linarith

private noncomputable def greedyStep [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b)
    (S : Finset B) : Finset B := by
  classical
  let cand := Finset.univ.filter fun b ↦ b ∉ S
  exact if hcand : cand.Nonempty then
    let b := (cand.exists_min_image
      (fun b ↦ F (subsetUpdate (insert b (S : Set B)) U x)) hcand).choose
    if F (subsetUpdate (insert b (S : Set B)) U x) < F (subsetUpdate (S : Set B) U x) then
      insert b S
    else S
  else S

private lemma subset_greedyStep [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b)
    (S : Finset B) : S ⊆ greedyStep F x U S := by
  classical
  rw [greedyStep]
  dsimp only
  split_ifs
  · exact Finset.subset_insert _ S
  · exact Finset.Subset.rfl
  · exact Finset.Subset.rfl

private lemma greedyStep_loss_le [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b)
    (S : Finset B) :
    F (subsetUpdate (greedyStep F x U S : Set B) U x) ≤ F (subsetUpdate (S : Set B) U x) := by
  classical
  rw [greedyStep]
  dsimp only
  split_ifs with hcand hlt
  · rw [Finset.coe_insert]
    exact hlt.le
  · exact le_rfl
  · exact le_rfl

private lemma card_greedyStep_of_ne [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b)
    {S : Finset B} (hne : greedyStep F x U S ≠ S) :
    (greedyStep F x U S).card = S.card + 1 := by
  classical
  rw [greedyStep] at hne ⊢
  dsimp only at hne ⊢
  split_ifs at hne ⊢ with hcand hlt
  · have hmem := ((Finset.univ.filter fun b ↦ b ∉ S).exists_min_image
      (fun b ↦ F (subsetUpdate (insert b (S : Set B)) U x)) hcand).choose_spec.1
    exact Finset.card_insert_of_notMem (Finset.mem_filter.mp hmem).2
  · exact (hne rfl).elim
  · exact (hne rfl).elim

private lemma greedyStep_minimal_of_eq [Fintype B] {F : (∀ b, X b) → ℝ} {x U : ∀ b, X b}
    {S : Finset B} (heq : greedyStep F x U S = S) {b : B} (hb : b ∉ S) :
    F (subsetUpdate (S : Set B) U x) ≤ F (subsetUpdate (insert b (S : Set B)) U x) := by
  classical
  have hcand : (Finset.univ.filter fun b' ↦ b' ∉ S).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let cand := Finset.univ.filter fun b' ↦ b' ∉ S
  have hspec := (cand.exists_min_image
    (fun b' ↦ F (subsetUpdate (insert b' (S : Set B)) U x)) hcand).choose_spec
  set bstar := (cand.exists_min_image
    (fun b' ↦ F (subsetUpdate (insert b' (S : Set B)) U x)) hcand).choose
  have hbstar_notMem : bstar ∉ S := (Finset.mem_filter.mp hspec.1).2
  have hnotlt :
      ¬ F (subsetUpdate (insert bstar (S : Set B)) U x) < F (subsetUpdate (S : Set B) U x) := by
    intro hlt
    have hstep : greedyStep F x U S = insert bstar S := by
      rw [greedyStep]
      dsimp only
      split_ifs
      rfl
    rw [heq] at hstep
    exact hbstar_notMem (hstep ▸ Finset.mem_insert_self bstar S)
  have hmin :
      F (subsetUpdate (insert bstar (S : Set B)) U x) ≤
        F (subsetUpdate (insert b (S : Set B)) U x) :=
    hspec.2 b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
  exact (not_lt.mp hnotlt).trans hmin

/-- Greedy-combination block subset starting from `bestColorSet` and repeatedly adding the
remaining block `b ∉ S` minimizing `F (subsetUpdate (insert b S) U x)` while strictly
improving (`alg:best-combination`). -/
noncomputable def greedyCombinationSet [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B}
    {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    Finset B :=
  (greedyStep F x U)^[Fintype.card B] (bestColorSet F χ x U)

/-- Solution produced by the greedy-combination merge (`alg:best-combination`). -/
noncomputable def greedyCombinationMerge [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B}
    {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    ∀ b, X b :=
  subsetUpdate (greedyCombinationSet F χ x U : Set B) U x

/-- Definitional expansion of `greedyCombinationMerge`. -/
theorem greedyCombinationMerge_def [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B}
    {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    greedyCombinationMerge F χ x U =
      subsetUpdate (greedyCombinationSet F χ x U : Set B) U x := by
  rfl

/-- `greedyCombinationSet` always contains `bestColorSet`. -/
theorem bestColorSet_subset_greedyCombinationSet [Fintype B] [Nonempty B] {A : Type*}
    {N : A → Set B} {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ))
    (x U : ∀ b, X b) :
    bestColorSet F χ x U ⊆ greedyCombinationSet F χ x U := by
  rw [greedyCombinationSet]
  induction Fintype.card B with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_greedyStep F x U _)

/-- `greedyCombinationMerge` achieves loss at most that of `bestColorMerge`. -/
theorem greedyCombinationMerge_le_bestColorMerge [Fintype B] [Nonempty B] {A : Type*}
    {N : A → Set B} {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ))
    (x U : ∀ b, X b) :
    F (greedyCombinationMerge F χ x U) ≤ F (bestColorMerge F χ x U) := by
  rw [greedyCombinationMerge_def, greedyCombinationSet, bestColorMerge_def]
  induction Fintype.card B with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (greedyStep_loss_le F x U _).trans ih

/-- `greedyCombinationSet` reaches a local minimum: no remaining block `b ∉ S` strictly lowers
the objective. -/
theorem greedyCombinationSet_minimal [Fintype B] [Nonempty B] {A : Type*} {N : A → Set B}
    {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b)
    {b : B} (hb : b ∉ greedyCombinationSet F χ x U) :
    F (greedyCombinationMerge F χ x U) ≤
      F (subsetUpdate (insert b (greedyCombinationSet F χ x U : Set B)) U x) := by
  classical
  rw [greedyCombinationMerge_def]
  refine greedyStep_minimal_of_eq ?_ hb
  set S₀ := bestColorSet F χ x U
  set step := greedyStep F x U
  by_contra hne
  have hprogress : ∀ k ≤ Fintype.card B, (step^[k] S₀).card = S₀.card + k := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_ne : step (step^[m] S₀) ≠ step^[m] S₀ := by
        intro heq
        have hfix : ∀ t, step^[t] (step^[m] S₀) = step^[m] S₀ := fun t ↦ by
          induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht, heq]
        have hcard : step^[Fintype.card B] S₀ = step^[m] S₀ := by
          have := hfix (Fintype.card B - m)
          rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hk)] at this
        apply hne
        rw [greedyCombinationSet, hcard]
        exact heq
      rw [Function.iterate_succ_apply', card_greedyStep_of_ne F x U hm_ne,
        ih (Nat.le_of_lt hk), Nat.add_assoc]
  have hlast : (step^[Fintype.card B + 1] S₀).card = S₀.card + Fintype.card B + 1 := by
    rw [greedyCombinationSet] at hne
    rw [Function.iterate_succ_apply', card_greedyStep_of_ne F x U hne,
      hprogress (Fintype.card B) le_rfl]
  have hle : (step^[Fintype.card B + 1] S₀).card ≤ Fintype.card B :=
    Finset.card_le_univ _
  omega

/-- `greedyCombinationMerge` retains at least a `1 / κ` fraction of the total verified gain. -/
theorem greedyCombinationMerge_gain_ge_avg [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    (∑ b : B, verifiedGain F x b (U b)) / (κ : ℝ) ≤ F x - F (greedyCombinationMerge F χ x U) := by
  have h1 := bestColorMerge_gain_ge_avg hF χ x U
  have h2 := greedyCombinationMerge_le_bestColorMerge F χ x U
  linarith

/-- `greedyCombinationMerge` never increases the global loss. -/
theorem greedyCombinationMerge_loss_le [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    F (greedyCombinationMerge F χ x U) ≤ F x :=
  (greedyCombinationMerge_le_bestColorMerge F χ x U).trans (bestColorMerge_loss_le hF χ x U)

end MergeProtocols

end Papers.arxiv_2610_28286

end
