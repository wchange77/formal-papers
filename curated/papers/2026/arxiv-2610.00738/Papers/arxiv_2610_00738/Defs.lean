/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don Li, "Q-MINO: A Minimal-Norm Method for
   Quantization-Aware Training", arXiv:2610.00738, https://arxiv.org/abs/2610.00738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Q-MINO Definitions, Inner Subproblem, and Standing Assumptions

Formalizes Section 2 (Algorithm 1, Q-MINO) and Section 3.1–3.2 (standing optimization and
stochastic assumptions, Definition 1 Kurdyka–Łojasiewicz property) of Don Li,
"Q-MINO: A Minimal-Norm Method for Quantization-Aware Training" (`arXiv:2610.00738`).

## Main declarations

* `Papers.arxiv_2610_00738.bundleLen`, `bundleIdx`, `bundleSet`: sliding temporal bundle
  capacity `M = min (k + 1) m` and active index window `{j₁, ..., j_M}` with `j_M = k`.
* `Papers.arxiv_2610_00738.emaGrad`: EMA-filtered surrogate gradient `ḡ_k`.
* `Papers.arxiv_2610_00738.bundleDirection`, `bundleGramMatrix`, `quantizedDrift`, `driftVec`,
  `innerObjective`, `innerObjectiveGrad`, `alignmentDomain`: drift-regularized quadratic
  subproblem `φ_k(α) = (1/2) αᵀ H_k α + λ ε_kᵀ α` over the aligned simplex `𝒟_k`.
* `Papers.arxiv_2610_00738.fallbackWeight`, `warmStartWeight`, `IsInnerLMO`,
  `IsInnerFrankWolfeSeq`, `IsQMinoTrajectory`: warm-started Frank–Wolfe inner solver with
  fallback `e_M` and proximal outer update `x_{k+1} = prox_{η_k r}(x_k - η_k d_k)`.
* `Papers.arxiv_2610_00738.IsCompositeModel`, `HasBoundedSteMismatch`,
  `HasBoundedEmaMismatch`, `HasKLPropertyAt`: Section 3.1 assumptions and Definition 1.

## Source correspondence

* `ARXIVqmino.tex:95-188` (§2, Algorithm 1): `bundleLen`, `bundleIdx`, `emaGrad`,
  `bundleDirection`, `bundleGramMatrix`, `quantizedDrift`, `driftVec`, `innerObjective`,
  `alignmentDomain`, `fallbackWeight`, `warmStartWeight`, `IsInnerLMO`, `IsInnerFrankWolfeSeq`,
  `IsQMinoTrajectory`.
* `ARXIVqmino.tex:196-222` (§3.1): `IsCompositeModel`, `HasBoundedSteMismatch`,
  `HasBoundedEmaMismatch`.
* `ARXIVqmino.tex:224-234` (Definition 1): `HasKLPropertyAt`.

## Formalization notes

In `ARXIVqmino.tex:204-211` (§3.1), bounded bias and variance are stated for the EMA gradient
`ḡ_k`, whereas Appendix A (`ARXIVqmino.tex:371-373`) applies that decomposition to the raw
stochastic gradient `ĝ_k`. Both predicates (`HasBoundedEmaMismatch` and `HasBoundedSteMismatch`)
are formalized so results and counterexamples can be checked under either reading.
-/

public section

namespace Papers.arxiv_2610_00738

noncomputable section

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace BigOperators

/-! ### Temporal bundle indexing -/

section BundleIndexing

/-- Active bundle cardinality `M = min (k + 1) m` at iteration `k` with capacity `m`. -/
def bundleLen (m k : ℕ) : ℕ := min (k + 1) m

/-- Definitional formula for `bundleLen`. -/
theorem bundleLen_def (m k : ℕ) : bundleLen m k = min (k + 1) m := (rfl)

/-- When `0 < m`, the active bundle length is strictly positive. -/
theorem bundleLen_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < bundleLen m k :=
  lt_min (Nat.succ_pos k) hm

/-- The active bundle length never exceeds capacity `m`. -/
theorem bundleLen_le (m k : ℕ) : bundleLen m k ≤ m := min_le_right _ _

/-- The active bundle length never exceeds `k + 1`. -/
theorem bundleLen_le_succ (m k : ℕ) : bundleLen m k ≤ k + 1 := min_le_left _ _

/-- For capacity `m = 1`, the active bundle always has length `1`. -/
@[simp]
theorem bundleLen_one (k : ℕ) : bundleLen 1 k = 1 := by
  simp [bundleLen_def]

/-- At iteration `k = 0` with `0 < m`, the active bundle has length `1`. -/
@[simp]
theorem bundleLen_zero {m : ℕ} (hm : 0 < m) : bundleLen m 0 = 1 := by
  simp [bundleLen_def, Nat.succ_le_of_lt hm]

/-- At `k + 1 < m`, the bundle length increments by `1`. -/
theorem bundleLen_succ_of_lt {m k : ℕ} (hk : k + 1 < m) :
    bundleLen m (k + 1) = bundleLen m k + 1 := by
  rw [bundleLen_def, bundleLen_def, min_eq_left (Nat.succ_le_of_lt hk),
    min_eq_left (le_trans (Nat.le_succ _) (Nat.succ_le_of_lt hk))]

/-- At `m ≤ k + 1`, the bundle is saturated at length `m`. -/
theorem bundleLen_of_le {m k : ℕ} (hm : m ≤ k + 1) : bundleLen m k = m :=
  min_eq_right hm

/-- Active bundle index `j_{i+1} = k + 1 - M + i` in `{0, ..., k}` (`i : Fin (bundleLen m k)`). -/
def bundleIdx (m k : ℕ) (i : Fin (bundleLen m k)) : ℕ :=
  k + 1 - bundleLen m k + i.1

/-- Definitional formula for `bundleIdx`. -/
theorem bundleIdx_def (m k : ℕ) (i : Fin (bundleLen m k)) :
    bundleIdx m k i = k + 1 - bundleLen m k + i.1 := (rfl)

/-- Every active bundle index is at most `k`. -/
theorem bundleIdx_le (m k : ℕ) (i : Fin (bundleLen m k)) :
    bundleIdx m k i ≤ k := by
  have hle : bundleLen m k ≤ k + 1 := bundleLen_le_succ m k
  have hi : i.1 + 1 ≤ bundleLen m k := i.2
  rw [bundleIdx_def]
  omega

/-- The final active bundle index equals `k` (`j_M = k`). -/
@[simp]
theorem bundleIdx_last {m : ℕ} (hm : 0 < m) (k : ℕ) :
    bundleIdx m k ⟨bundleLen m k - 1, Nat.sub_lt (bundleLen_pos hm k) Nat.one_pos⟩ = k := by
  have hpos : 0 < bundleLen m k := bundleLen_pos hm k
  have hle : bundleLen m k ≤ k + 1 := bundleLen_le_succ m k
  rw [bundleIdx_def]
  dsimp only
  omega

/-- Active bundle indices are strictly increasing in `i`. -/
theorem bundleIdx_strictMono (m k : ℕ) : StrictMono (bundleIdx m k) := by
  intro i j hij
  rw [bundleIdx_def, bundleIdx_def]
  exact Nat.add_lt_add_left hij _

/-- Active bundle index set `ℐ_k = {j₁, ..., j_M}` as a `Finset ℕ`. -/
def bundleSet (m k : ℕ) : Finset ℕ :=
  Finset.image (bundleIdx m k) Finset.univ

/-- Definitional formula for `bundleSet`. -/
theorem bundleSet_def (m k : ℕ) :
    bundleSet m k = Finset.image (bundleIdx m k) Finset.univ := (rfl)

/-- Membership in `bundleSet m k` characterizes active indices `j_1, ..., j_M`. -/
@[simp]
theorem mem_bundleSet_iff (m k j : ℕ) :
    j ∈ bundleSet m k ↔ ∃ i : Fin (bundleLen m k), bundleIdx m k i = j := by
  simp [bundleSet_def]

/-- For capacity `m = 1`, `bundleSet 1 k = {k}`. -/
@[simp]
theorem bundleSet_one (k : ℕ) : bundleSet 1 k = {k} := by
  ext j
  simp only [mem_bundleSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i = ⟨0, by simp⟩ := Fin.ext (by
      have := i.2; simp at this; omega)
    subst hi
    simpa using bundleIdx_last (m := 1) Nat.one_pos k
  · intro hj
    rw [hj]
    exact ⟨⟨0, by simp⟩, by simpa using bundleIdx_last (m := 1) Nat.one_pos k⟩

end BundleIndexing

/-! ### EMA gradient filtering -/

section EMAGradient

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- Exponential moving average `ḡ_k = β • ḡ_{k-1} + (1 - β) • ĝ_k` with `ḡ_{-1} = 0`. -/
def emaGrad (β : ℝ) (gHat : ℕ → H) : ℕ → H
  | 0 => (1 - β) • gHat 0
  | k + 1 => β • emaGrad β gHat k + (1 - β) • gHat (k + 1)

/-- At `k = 0`, `emaGrad β gHat 0 = (1 - β) • gHat 0`. -/
@[simp]
theorem emaGrad_zero (β : ℝ) (gHat : ℕ → H) :
    emaGrad β gHat 0 = (1 - β) • gHat 0 := (rfl)

/-- Step recurrence `emaGrad β gHat (k + 1) = β • emaGrad β gHat k + (1 - β) • gHat (k + 1)`. -/
@[simp]
theorem emaGrad_succ (β : ℝ) (gHat : ℕ → H) (k : ℕ) :
    emaGrad β gHat (k + 1) = β • emaGrad β gHat k + (1 - β) • gHat (k + 1) := (rfl)

/-- At `β = 0`, `emaGrad 0 gHat k = gHat k`. -/
@[simp]
theorem emaGrad_zero_decay (gHat : ℕ → H) (k : ℕ) :
    emaGrad 0 gHat k = gHat k := by
  cases k <;> simp

/-- Unrolled geometric sum representation `(1 - β) ∑_{i ≤ k} β^{k - i} ĝ_i`. -/
theorem emaGrad_eq_sum (β : ℝ) (gHat : ℕ → H) (k : ℕ) :
    emaGrad β gHat k =
      ∑ i ∈ Finset.range (k + 1), ((1 - β) * β ^ (k - i)) • gHat i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [emaGrad_succ, ih, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [smul_smul, show k + 1 - i = (k - i) + 1 by omega, pow_succ']
    congr 1
    ring

end EMAGradient

/-! ### Bundle direction, Gram matrix, drift vector, and alignment domain -/

section Subproblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Composite search direction `G_k α = ∑ i, α i • ḡ_{j_i}` from active bundle weights. -/
def bundleDirection (m : ℕ) (gBar : ℕ → H) (k : ℕ) (α : Fin (bundleLen m k) → ℝ) : H :=
  ∑ i : Fin (bundleLen m k), α i • gBar (bundleIdx m k i)

/-- Definitional formula for `bundleDirection`. -/
theorem bundleDirection_def (m : ℕ) (gBar : ℕ → H) (k : ℕ)
    (α : Fin (bundleLen m k) → ℝ) :
    bundleDirection m gBar k α = ∑ i : Fin (bundleLen m k), α i • gBar (bundleIdx m k i) := (rfl)

/-- Evaluating `G_k` at `Pi.single i 1` selects `ḡ_{j_i}`. -/
@[simp]
theorem bundleDirection_single (m : ℕ) (gBar : ℕ → H) (k : ℕ) (i : Fin (bundleLen m k)) :
    bundleDirection m gBar k (Pi.single i 1) = gBar (bundleIdx m k i) := by
  rw [bundleDirection_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Gradient Gram matrix `H_k = G_kᵀ G_k` with entries `⟪ḡ_{j_a}, ḡ_{j_b}⟫`. -/
def bundleGramMatrix (m : ℕ) (gBar : ℕ → H) (k : ℕ) :
    Matrix (Fin (bundleLen m k)) (Fin (bundleLen m k)) ℝ :=
  Matrix.of fun i j ↦ ⟪gBar (bundleIdx m k i), gBar (bundleIdx m k j)⟫_ℝ

/-- Entry formula for `bundleGramMatrix`. -/
@[simp]
theorem bundleGramMatrix_apply (m : ℕ) (gBar : ℕ → H) (k : ℕ)
    (i j : Fin (bundleLen m k)) :
    bundleGramMatrix m gBar k i j = ⟪gBar (bundleIdx m k i), gBar (bundleIdx m k j)⟫_ℝ := (rfl)

/-- `bundleGramMatrix` is symmetric. -/
theorem bundleGramMatrix_isSymm (m : ℕ) (gBar : ℕ → H) (k : ℕ) :
    (bundleGramMatrix m gBar k).IsSymm := by
  ext i j
  simp [real_inner_comm]

/-- Bilinear Gram identity `α ⬝ᵥ (H_k *ᵥ γ) = ⟪G_k α, G_k γ⟫`. -/
theorem dotProduct_bundleGramMatrix_mulVec (m : ℕ) (gBar : ℕ → H) (k : ℕ)
    (α γ : Fin (bundleLen m k) → ℝ) :
    dotProduct α ((bundleGramMatrix m gBar k).mulVec γ) =
      ⟪bundleDirection m gBar k α, bundleDirection m gBar k γ⟫_ℝ := by
  rw [dotProduct, bundleDirection_def, bundleDirection_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, bundleGramMatrix_apply, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic Gram identity `α ⬝ᵥ (H_k *ᵥ α) = ‖G_k α‖ ^ 2`. -/
theorem dotProduct_self_bundleGramMatrix (m : ℕ) (gBar : ℕ → H) (k : ℕ)
    (α : Fin (bundleLen m k) → ℝ) :
    dotProduct α ((bundleGramMatrix m gBar k).mulVec α) =
      ‖bundleDirection m gBar k α‖ ^ 2 := by
  rw [dotProduct_bundleGramMatrix_mulVec, real_inner_self_eq_norm_sq]

end Subproblem

section Drift

variable {H : Type*} [NormedAddCommGroup H]

/-- Quantized state drift entry `δ_{j,k} = ‖z_j - z_k‖² / (‖z_k‖² + ε_z)`. -/
def quantizedDrift (epsZ : ℝ) (z : ℕ → H) (j k : ℕ) : ℝ :=
  ‖z j - z k‖ ^ 2 / (‖z k‖ ^ 2 + epsZ)

/-- Definitional formula for `quantizedDrift`. -/
theorem quantizedDrift_def (epsZ : ℝ) (z : ℕ → H) (j k : ℕ) :
    quantizedDrift epsZ z j k = ‖z j - z k‖ ^ 2 / (‖z k‖ ^ 2 + epsZ) := (rfl)

/-- Self-drift vanishes: `δ_{k,k} = 0`. -/
@[simp]
theorem quantizedDrift_self (epsZ : ℝ) (z : ℕ → H) (k : ℕ) :
    quantizedDrift epsZ z k k = 0 := by
  simp [quantizedDrift_def]

/-- For `0 < epsZ`, every quantized drift entry is nonnegative. -/
theorem quantizedDrift_nonneg {epsZ : ℝ} (heps : 0 < epsZ) (z : ℕ → H) (j k : ℕ) :
    0 ≤ quantizedDrift epsZ z j k := by
  rw [quantizedDrift_def]
  exact div_nonneg (sq_nonneg _) (by positivity)

/-- Active bundle drift vector `ε_k = [δ_{j₁,k}, ..., δ_{j_M,k}]ᵀ`. -/
def driftVec (m : ℕ) (epsZ : ℝ) (z : ℕ → H) (k : ℕ) (i : Fin (bundleLen m k)) : ℝ :=
  quantizedDrift epsZ z (bundleIdx m k i) k

/-- Entry formula for `driftVec`. -/
@[simp]
theorem driftVec_apply (m : ℕ) (epsZ : ℝ) (z : ℕ → H) (k : ℕ)
    (i : Fin (bundleLen m k)) :
    driftVec m epsZ z k i = quantizedDrift epsZ z (bundleIdx m k i) k := (rfl)

/-- The final coordinate of `driftVec` vanishes (`δ_{j_M,k} = δ_{k,k} = 0`). -/
theorem driftVec_last {m : ℕ} (hm : 0 < m) (epsZ : ℝ) (z : ℕ → H) (k : ℕ) :
    driftVec m epsZ z k ⟨bundleLen m k - 1, Nat.sub_lt (bundleLen_pos hm k) Nat.one_pos⟩ = 0 := by
  rw [driftVec_apply, bundleIdx_last hm k, quantizedDrift_self]

/-- For `0 < epsZ`, all entries of `driftVec` are nonnegative. -/
theorem driftVec_nonneg {m : ℕ} {epsZ : ℝ} (heps : 0 < epsZ) (z : ℕ → H) (k : ℕ)
    (i : Fin (bundleLen m k)) : 0 ≤ driftVec m epsZ z k i :=
  quantizedDrift_nonneg heps z _ k

end Drift

section InnerSubproblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Drift-regularized quadratic subproblem objective
`φ_k(α) = (1/2) ‖G_k α‖² + λ ε_kᵀ α`. -/
def innerObjective (m : ℕ) (gBar z : ℕ → H) (epsZ lam : ℝ) (k : ℕ)
    (α : Fin (bundleLen m k) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖bundleDirection m gBar k α‖ ^ 2 + lam * dotProduct (driftVec m epsZ z k) α

/-- Definitional formula for `innerObjective`. -/
theorem innerObjective_def (m : ℕ) (gBar z : ℕ → H) (epsZ lam : ℝ) (k : ℕ)
    (α : Fin (bundleLen m k) → ℝ) :
    innerObjective m gBar z epsZ lam k α =
      (1 / 2 : ℝ) * ‖bundleDirection m gBar k α‖ ^ 2 +
        lam * dotProduct (driftVec m epsZ z k) α := (rfl)

/-- Gram-matrix representation `φ_k(α) = (1/2) αᵀ H_k α + λ ε_kᵀ α`. -/
theorem innerObjective_eq_gram (m : ℕ) (gBar z : ℕ → H) (epsZ lam : ℝ) (k : ℕ)
    (α : Fin (bundleLen m k) → ℝ) :
    innerObjective m gBar z epsZ lam k α =
      (1 / 2 : ℝ) * dotProduct α ((bundleGramMatrix m gBar k).mulVec α) +
        lam * dotProduct (driftVec m epsZ z k) α := by
  rw [innerObjective_def, dotProduct_self_bundleGramMatrix]

/-- Gradient `∇φ_k(α) = H_k α + λ ε_k` of the quadratic subproblem. -/
def innerObjectiveGrad (m : ℕ) (gBar z : ℕ → H) (epsZ lam : ℝ) (k : ℕ)
    (α : Fin (bundleLen m k) → ℝ) : Fin (bundleLen m k) → ℝ :=
  (bundleGramMatrix m gBar k).mulVec α + lam • driftVec m epsZ z k

/-- Definitional formula for `innerObjectiveGrad`. -/
theorem innerObjectiveGrad_def (m : ℕ) (gBar z : ℕ → H) (epsZ lam : ℝ) (k : ℕ)
    (α : Fin (bundleLen m k) → ℝ) :
    innerObjectiveGrad m gBar z epsZ lam k α =
      (bundleGramMatrix m gBar k).mulVec α + lam • driftVec m epsZ z k := (rfl)

/-- Alignment-constrained simplex domain
`𝒟_k = {α ∈ Δ^{M-1} | ⟪G_k α, ḡ_k⟫ ≥ ρ ‖ḡ_k‖²}`. -/
def alignmentDomain (m : ℕ) (gBar : ℕ → H) (ρ : ℝ) (k : ℕ) :
    Set (Fin (bundleLen m k) → ℝ) :=
  {α | (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
    ρ * ‖gBar k‖ ^ 2 ≤ ⟪bundleDirection m gBar k α, gBar k⟫_ℝ}

/-- Definitional formula for `alignmentDomain`. -/
theorem alignmentDomain_def (m : ℕ) (gBar : ℕ → H) (ρ : ℝ) (k : ℕ) :
    alignmentDomain m gBar ρ k =
      {α | (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
        ρ * ‖gBar k‖ ^ 2 ≤ ⟪bundleDirection m gBar k α, gBar k⟫_ℝ} := (rfl)

/-- Membership characterization for `alignmentDomain`. -/
@[simp]
theorem mem_alignmentDomain_iff (m : ℕ) (gBar : ℕ → H) (ρ : ℝ) (k : ℕ)
    {α : Fin (bundleLen m k) → ℝ} :
    α ∈ alignmentDomain m gBar ρ k ↔
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
        ρ * ‖gBar k‖ ^ 2 ≤ ⟪bundleDirection m gBar k α, gBar k⟫_ℝ := Iff.rfl

end InnerSubproblem

/-! ### Fallback unit basis vector, warm-start, Frank–Wolfe solver, and Q-MINO loop -/

section Algorithm

/-- Fallback unit basis vector `e_M = [0, ..., 0, 1]ᵀ ∈ ℝ^M` (`0 < m`). -/
def fallbackWeight (m k : ℕ) (hm : 0 < m) : Fin (bundleLen m k) → ℝ :=
  Pi.single ⟨bundleLen m k - 1, Nat.sub_lt (bundleLen_pos hm k) Nat.one_pos⟩ 1

/-- Definitional formula for `fallbackWeight`. -/
theorem fallbackWeight_def (m k : ℕ) (hm : 0 < m) :
    fallbackWeight m k hm =
      Pi.single ⟨bundleLen m k - 1, Nat.sub_lt (bundleLen_pos hm k) Nat.one_pos⟩ 1 := (rfl)

/-- Every coordinate of `fallbackWeight` is nonnegative. -/
theorem fallbackWeight_nonneg (m k : ℕ) (hm : 0 < m) (i : Fin (bundleLen m k)) :
    0 ≤ fallbackWeight m k hm i := by
  by_cases hi : i = ⟨bundleLen m k - 1, Nat.sub_lt (bundleLen_pos hm k) Nat.one_pos⟩
  · subst hi; simp [fallbackWeight_def]
  · simp [fallbackWeight_def, Pi.single_eq_of_ne hi]

/-- The coordinates of `fallbackWeight` sum to `1`. -/
@[simp]
theorem sum_fallbackWeight (m k : ℕ) (hm : 0 < m) :
    ∑ i : Fin (bundleLen m k), fallbackWeight m k hm i = 1 := by
  rw [fallbackWeight_def, Finset.sum_eq_single
    ⟨bundleLen m k - 1, Nat.sub_lt (bundleLen_pos hm k) Nat.one_pos⟩]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Evaluating `bundleDirection` at `fallbackWeight` recovers `ḡ_k`. -/
@[simp]
theorem bundleDirection_fallbackWeight {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (m : ℕ) (gBar : ℕ → H) (k : ℕ) (hm : 0 < m) :
    bundleDirection m gBar k (fallbackWeight m k hm) = gBar k := by
  rw [fallbackWeight_def, bundleDirection_single, bundleIdx_last hm k]

/-- Sum of non-evicted coordinates of `αPrev` before stepping from `k` to `k + 1`. -/
def retainedWeightSum (m k : ℕ) (αPrev : Fin (bundleLen m k) → ℝ) : ℝ :=
  if k + 1 < m then ∑ i : Fin (bundleLen m k), αPrev i
  else ∑ i : Fin (bundleLen m k - 1),
    αPrev ⟨i.1 + 1, by
      have hi := i.2
      omega⟩

/-- Definitional formula for `retainedWeightSum`. -/
theorem retainedWeightSum_def (m k : ℕ) (αPrev : Fin (bundleLen m k) → ℝ) :
    retainedWeightSum m k αPrev =
      if k + 1 < m then ∑ i : Fin (bundleLen m k), αPrev i
      else ∑ i : Fin (bundleLen m k - 1),
        αPrev ⟨i.1 + 1, by have hi := i.2; omega⟩ := (rfl)

/-- Candidate warm-start vector obtained by dropping any evicted coordinate, renormalizing by
`retainedWeightSum`, and padding `0` for the incoming coordinate `j_M = k + 1`. -/
def warmStartCandidate (m k : ℕ) (αPrev : Fin (bundleLen m k) → ℝ) :
    Fin (bundleLen m (k + 1)) → ℝ :=
  let s := retainedWeightSum m k αPrev
  if k + 1 < m then
    fun i ↦ if hi : i.1 < bundleLen m k then αPrev ⟨i.1, hi⟩ / s else 0
  else
    fun i ↦ if hi : i.1 + 1 < bundleLen m k then
      αPrev ⟨i.1 + 1, hi⟩ / s
    else 0

/-- Warm-start initialization with alignment-domain fallback `e_M` at step `k + 1`. -/
def warmStartWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (gBar : ℕ → H) (ρ : ℝ) (k : ℕ) (hm : 0 < m)
    (αPrev : Fin (bundleLen m k) → ℝ) : Fin (bundleLen m (k + 1)) → ℝ :=
  let cand := warmStartCandidate m k αPrev
  @ite _ (0 < retainedWeightSum m k αPrev ∧ cand ∈ alignmentDomain m gBar ρ (k + 1))
    (Classical.propDecidable _) cand (fallbackWeight m (k + 1) hm)

/-- Definitional formula for `warmStartWeight`. -/
theorem warmStartWeight_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (gBar : ℕ → H) (ρ : ℝ) (k : ℕ) (hm : 0 < m)
    (αPrev : Fin (bundleLen m k) → ℝ) :
    warmStartWeight m gBar ρ k hm αPrev =
      let cand := warmStartCandidate m k αPrev
      @ite _ (0 < retainedWeightSum m k αPrev ∧ cand ∈ alignmentDomain m gBar ρ (k + 1))
        (Classical.propDecidable _) cand (fallbackWeight m (k + 1) hm) := (rfl)

/-- For bundle capacity `m = 1`, every previous element is evicted so warm-start falls back
to `fallbackWeight`. -/
@[simp]
theorem warmStartWeight_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (gBar : ℕ → H) (ρ : ℝ) (k : ℕ) (hm : 0 < 1) (αPrev : Fin (bundleLen 1 k) → ℝ) :
    warmStartWeight 1 gBar ρ k hm αPrev = fallbackWeight 1 (k + 1) hm := by
  have hs : retainedWeightSum 1 k αPrev = 0 := by
    rw [retainedWeightSum_def, ite_eq_right (by omega)]
    simp
  rw [warmStartWeight_def]
  exact ite_eq_right (fun h ↦ by linarith [h.1])

/-- Linear minimization oracle (`arg min_{s ∈ 𝒟_k} ⟪∇φ_k(α), s⟫`) on `alignmentDomain`. -/
def IsInnerLMO {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (gBar z : ℕ → H) (epsZ lam ρ : ℝ) (k : ℕ)
    (α s : Fin (bundleLen m k) → ℝ) : Prop :=
  s ∈ alignmentDomain m gBar ρ k ∧
    ∀ u ∈ alignmentDomain m gBar ρ k,
      dotProduct (innerObjectiveGrad m gBar z epsZ lam k α) s ≤
        dotProduct (innerObjectiveGrad m gBar z epsZ lam k α) u

/-- Definitional formula for `IsInnerLMO`. -/
theorem isInnerLMO_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (gBar z : ℕ → H) (epsZ lam ρ : ℝ) (k : ℕ)
    (α s : Fin (bundleLen m k) → ℝ) :
    IsInnerLMO m gBar z epsZ lam ρ k α s =
      (s ∈ alignmentDomain m gBar ρ k ∧
        ∀ u ∈ alignmentDomain m gBar ρ k,
          dotProduct (innerObjectiveGrad m gBar z epsZ lam k α) s ≤
            dotProduct (innerObjectiveGrad m gBar z epsZ lam k α) u) := (rfl)

/-- `T_FW`-step Frank–Wolfe inner loop from `α₀` using `TauCeti.frankWolfeStepSize t`. -/
def IsInnerFrankWolfeSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (gBar z : ℕ → H) (epsZ lam ρ : ℝ) (k T_FW : ℕ)
    (α₀ : Fin (bundleLen m k) → ℝ) (αSeq : ℕ → Fin (bundleLen m k) → ℝ) : Prop :=
  αSeq 0 = α₀ ∧
    ∀ t < T_FW, ∃ s, IsInnerLMO m gBar z epsZ lam ρ k (αSeq t) s ∧
      αSeq (t + 1) =
        (1 - TauCeti.frankWolfeStepSize t) • αSeq t + TauCeti.frankWolfeStepSize t • s

/-- Definitional formula for `IsInnerFrankWolfeSeq`. -/
theorem isInnerFrankWolfeSeq_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (gBar z : ℕ → H) (epsZ lam ρ : ℝ) (k T_FW : ℕ)
    (α₀ : Fin (bundleLen m k) → ℝ) (αSeq : ℕ → Fin (bundleLen m k) → ℝ) :
    IsInnerFrankWolfeSeq m gBar z epsZ lam ρ k T_FW α₀ αSeq =
      (αSeq 0 = α₀ ∧
        ∀ t < T_FW, ∃ s, IsInnerLMO m gBar z epsZ lam ρ k (αSeq t) s ∧
          αSeq (t + 1) =
            (1 - TauCeti.frankWolfeStepSize t) • αSeq t + TauCeti.frankWolfeStepSize t • s) :=
  (rfl)

/-- Full Q-MINO iterate predicate (Algorithm 1, `ARXIVqmino.tex:142-188`) on a real Hilbert space
`H`, with quantizer `Q`, regularizer `r`, step sizes `η`, bundle capacity `m`, EMA decay `β`,
drift weight `λ`, alignment `ρ`, inner budget `T_FW`, stability `ε_z`, iterates `x`, raw surrogate
gradients `gHat`, EMA gradients `gBar`, search directions `d`, and inner weights `α`. -/
def IsQMinoTrajectory {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : H → H) (r : H → EReal) (η : ℕ → ℝ) (m T_FW : ℕ)
    (β lam ρ epsZ : ℝ) (x gHat gBar d : ℕ → H)
    (α : (k : ℕ) → Fin (bundleLen m k) → ℝ) : Prop :=
  ∃ hm : 0 < m, 0 ≤ β ∧ β < 1 ∧ 0 ≤ lam ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 < epsZ ∧
    (∀ k, 0 < η k) ∧
    (∀ k, gBar k = emaGrad β gHat k) ∧
    (∀ k,
      let α₀ := match k with
        | 0 => fallbackWeight m 0 hm
        | k' + 1 => warmStartWeight m gBar ρ k' hm (α k')
      ∃ αSeq, IsInnerFrankWolfeSeq m gBar (fun i ↦ Q (x i)) epsZ lam ρ k T_FW α₀ αSeq ∧
        α k = αSeq T_FW) ∧
    (∀ k, d k = bundleDirection m gBar k (α k)) ∧
    (∀ k, x (k + 1) = TauCeti.proximalMap r (Real.toNNReal (η k)) (x k - η k • d k))

/-- Definitional characterization of `IsQMinoTrajectory`. -/
theorem isQMinoTrajectory_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : H → H} {r : H → EReal} {η : ℕ → ℝ} {m T_FW : ℕ}
    {β lam ρ epsZ : ℝ} {x gHat gBar d : ℕ → H}
    {α : (k : ℕ) → Fin (bundleLen m k) → ℝ} :
    IsQMinoTrajectory Q r η m T_FW β lam ρ epsZ x gHat gBar d α ↔
      ∃ hm : 0 < m, 0 ≤ β ∧ β < 1 ∧ 0 ≤ lam ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 < epsZ ∧
        (∀ k, 0 < η k) ∧
        (∀ k, gBar k = emaGrad β gHat k) ∧
        (∀ k,
          let α₀ := match k with
            | 0 => fallbackWeight m 0 hm
            | k' + 1 => warmStartWeight m gBar ρ k' hm (α k')
          ∃ αSeq, IsInnerFrankWolfeSeq m gBar (fun i ↦ Q (x i)) epsZ lam ρ k T_FW α₀ αSeq ∧
            α k = αSeq T_FW) ∧
        (∀ k, d k = bundleDirection m gBar k (α k)) ∧
        (∀ k, x (k + 1) = TauCeti.proximalMap r (Real.toNNReal (η k)) (x k - η k • d k)) :=
  Iff.rfl

end Algorithm

/-! ### Standing assumptions (Section 3.1) and KL property (Definition 1) -/

section Assumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Section 3.1 deterministic model assumptions: `f` is `C¹` and `L`-smooth (`L > 0`),
`r` is proper, lower semicontinuous, and epigraph-convex, and `Φ = f + r` is bounded below
by `ΦStar`. -/
def IsCompositeModel (f : H → ℝ) (gradf : H → H) (r : H → EReal) (L ΦStar : ℝ) : Prop :=
  0 < L ∧ TauCeti.HasLipschitzGrad L f gradf ∧ TauCeti.IsProper r ∧
    LowerSemicontinuous r ∧ Convex ℝ {p : H × ℝ | r p.1 ≤ p.2} ∧
    ∀ x : H, (ΦStar : EReal) ≤ TauCeti.erealCompositeObj f r x

/-- Simplification equivalence for `IsCompositeModel`. -/
@[simp]
theorem isCompositeModel_iff {f : H → ℝ} {gradf : H → H} {r : H → EReal} {L ΦStar : ℝ} :
    IsCompositeModel f gradf r L ΦStar ↔
      0 < L ∧ TauCeti.HasLipschitzGrad L f gradf ∧ TauCeti.IsProper r ∧
        LowerSemicontinuous r ∧ Convex ℝ {p : H × ℝ | r p.1 ≤ p.2} ∧
        ∀ x : H, (ΦStar : EReal) ≤ TauCeti.erealCompositeObj f r x := Iff.rfl

/-- Appendix A reading (`ARXIVqmino.tex:371-373`) of the Section 3.1 STE mismatch and variance
assumptions applied to the raw stochastic gradient `gHat k`, conditioned on `x k`.
Requires `CompleteSpace H`, `IsProbabilityMeasure μ`, `BorelSpace H`, `Measurable (x k)` (so
`MeasurableSpace.comap (x k) inferInstance ≤ mΩ`), and integrability of the conditioned terms so
Mathlib's totalized `MeasureTheory.condExp` never degenerates to its fallback value `0`. -/
def HasBoundedSteMismatch {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [MeasurableSpace H] (gradf : H → H) (x gHat : ℕ → Ω → H)
    (δ σ : ℝ) : Prop :=
  CompleteSpace H ∧ IsProbabilityMeasure μ ∧ BorelSpace H ∧
  0 ≤ δ ∧ 0 < σ ∧ ∀ k : ℕ, Measurable (x k) ∧ ∃ e : H → H,
    Integrable (gHat k) μ ∧
    Integrable (fun ω ↦ gradf (x k ω) + e (x k ω)) μ ∧
    Integrable (fun ω ↦ ‖gHat k ω - (gradf (x k ω) + e (x k ω))‖ ^ 2) μ ∧
    (∀ y, ‖e y‖ ≤ δ) ∧
    (μ[gHat k | MeasurableSpace.comap (x k) inferInstance] =ᵐ[μ]
      fun ω ↦ gradf (x k ω) + e (x k ω)) ∧
    (μ[fun ω ↦ ‖gHat k ω - (gradf (x k ω) + e (x k ω))‖ ^ 2 |
      MeasurableSpace.comap (x k) inferInstance] ≤ᵐ[μ] fun _ ↦ σ ^ 2)

/-- Simplification equivalence for `HasBoundedSteMismatch`. -/
@[simp]
theorem hasBoundedSteMismatch_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MeasurableSpace H] {gradf : H → H}
    {x gHat : ℕ → Ω → H} {δ σ : ℝ} :
    HasBoundedSteMismatch μ gradf x gHat δ σ ↔
      CompleteSpace H ∧ IsProbabilityMeasure μ ∧ BorelSpace H ∧
      0 ≤ δ ∧ 0 < σ ∧ ∀ k : ℕ, Measurable (x k) ∧ ∃ e : H → H,
        Integrable (gHat k) μ ∧
        Integrable (fun ω ↦ gradf (x k ω) + e (x k ω)) μ ∧
        Integrable (fun ω ↦ ‖gHat k ω - (gradf (x k ω) + e (x k ω))‖ ^ 2) μ ∧
        (∀ y, ‖e y‖ ≤ δ) ∧
        (μ[gHat k | MeasurableSpace.comap (x k) inferInstance] =ᵐ[μ]
          fun ω ↦ gradf (x k ω) + e (x k ω)) ∧
        (μ[fun ω ↦ ‖gHat k ω - (gradf (x k ω) + e (x k ω))‖ ^ 2 |
          MeasurableSpace.comap (x k) inferInstance] ≤ᵐ[μ] fun _ ↦ σ ^ 2) := Iff.rfl

/-- Literal Section 3.1 reading (`ARXIVqmino.tex:204-211`) of the mismatch and variance
assumptions applied directly to the EMA gradient `gBar k`, conditioned on `x k`. -/
def HasBoundedEmaMismatch {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [MeasurableSpace H] (gradf : H → H) (x gBar : ℕ → Ω → H)
    (δ σ : ℝ) : Prop :=
  HasBoundedSteMismatch μ gradf x gBar δ σ

/-- Simplification equivalence for `HasBoundedEmaMismatch`. -/
@[simp]
theorem hasBoundedEmaMismatch_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MeasurableSpace H] {gradf : H → H}
    {x gBar : ℕ → Ω → H} {δ σ : ℝ} :
    HasBoundedEmaMismatch μ gradf x gBar δ σ ↔
      HasBoundedSteMismatch μ gradf x gBar δ σ := Iff.rfl

/-- Definition 1 (`ARXIVqmino.tex:224-234`): Kurdyka–Łojasiewicz property at `xStar`,
identified with the canonical PaperLib predicate `VariationalAnalysis.HasLocalSubdiffKLAt`. -/
def HasKLPropertyAt (φ : H → EReal) (xStar : H) : Prop :=
  VariationalAnalysis.HasLocalSubdiffKLAt φ xStar

/-- Simplification equivalence for `HasKLPropertyAt`. -/
@[simp]
theorem hasKLPropertyAt_iff {φ : H → EReal} {xStar : H} :
    HasKLPropertyAt φ xStar ↔ VariationalAnalysis.HasLocalSubdiffKLAt φ xStar := Iff.rfl

/-- Distance-to-subdifferential KL inequality implied by `HasKLPropertyAt`. -/
theorem hasKLPropertyAt_implies_infDist {φ : H → EReal} {xStar : H}
    (hkl : HasKLPropertyAt φ xStar) :
    φ xStar ≠ ⊥ ∧ φ xStar ≠ ⊤ ∧
      ∃ U ∈ 𝓝 xStar, ∃ η ψ, TauCeti.IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ →
          (φ x).toReal ∈ Set.Ioo (φ xStar).toReal ((φ xStar).toReal + η) →
          (VariationalAnalysis.limitingSubdiff φ x).Nonempty →
          1 ≤ deriv ψ ((φ x).toReal - (φ xStar).toReal) *
            Metric.infDist (0 : H →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff φ x) := by
  rcases hasKLPropertyAt_iff.1 hkl with ⟨hbot, htop, U, hU, η, ψ, hsat⟩
  refine ⟨hbot, htop, U, hU, η, ψ, hsat.1, fun x hxU hxb hxt hmem hne ↦ ?_⟩
  have hderiv_pos : 0 < deriv ψ ((φ x).toReal - (φ xStar).toReal) :=
    hsat.1.deriv_pos ⟨sub_pos.2 hmem.1, sub_lt_iff_lt_add'.2 hmem.2⟩
  exact (VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hne hderiv_pos.le).1
    (hsat.2 x hxU hxb hxt hmem)

end Assumptions

end

end Papers.arxiv_2610_00738
