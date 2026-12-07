module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1605_09116.SplitBregmanSubprobG

/-!
# Alternating Split Bregman Step, Optimality, and Lyapunov Dissipation

Formalization under standard Lean axioms of the primal-dual Split Bregman iterate state and
projections, the weighted primal-dual Lyapunov functional, the alternating Split Bregman sweep
(Eq. `(3.15)`), the per-step first-order optimality system (Eqs. `(3.16a)`–`(3.16g)`), and the
single-step Lyapunov telescoping dissipation inequality (Eqs. `(3.18)`, `(3.19)`) from Baoli Shi,
Zhi-Feng Pang, and Jing Xu, *Image segmentation based on the hybrid total variation model and the
K-means clustering strategy* (`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.SplitBregmanIterate`,
  `Papers.arxiv_1605_09116.splitBregmanG`, `Papers.arxiv_1605_09116.splitBregmanQ`,
  `Papers.arxiv_1605_09116.splitBregmanV`, `Papers.arxiv_1605_09116.splitBregmanZ`,
  `Papers.arxiv_1605_09116.splitBregmanB`, `Papers.arxiv_1605_09116.splitBregmanC`,
  `Papers.arxiv_1605_09116.splitBregmanD`: Split Bregman iterate state and projections.
- `Papers.arxiv_1605_09116.splitBregmanLyapunov`,
  `Papers.arxiv_1605_09116.splitBregmanLyapunov_nonneg`: weighted primal-dual Lyapunov
  functional and nonnegativity.
- `Papers.arxiv_1605_09116.splitBregmanStep`, `Papers.arxiv_1605_09116.splitBregmanIter`,
  `Papers.arxiv_1605_09116.splitBregmanStep_optimality`,
  `Papers.arxiv_1605_09116.splitBregmanLyapunov_step_add_le`: alternating Split Bregman sweep
  (Eq. `(3.15)`), per-step optimality (Eq. `(3.16)`), and single-step Lyapunov dissipation
  (Eqs. `(3.18)`, `(3.19)`).

## Source correspondence

Anchored to `arXiv:1605.09116v1`: Section 3.2 (Eqs. `(3.15)`, `(3.16)`, `(3.18)`, `(3.19)`,
lines 330–425).

## Formalization notes

See `PeriodicOperators.lean`, `FFTSolver.lean`, and `SplitBregmanKKT.lean` for the data-fidelity
parameter `α > 0` unifying Eq. `(3.15a)` (`α = 2`) with Eq. `(3.16a)` (`α = 1`). In the
intermediate telescoping display on line 418 of `arXiv:1605.09116v1`, expanding the inner product
and squared norms yields the exact pre-step residual `(μ₁/2) ‖∇² g_e^{k+1} - q_e^k‖₂²`, which
telescopes identically.
-/

public section

namespace Papers.arxiv_1605_09116

open Set
open scoped BigOperators InnerProductSpace Matrix

section PrivateHelpers

private lemma dotProduct_four_combo {κ : Type*} [Fintype κ] (α μ₁ μ₂ μ₃ : ℝ)
    (uA uQ uV uZ h : κ → ℝ) :
    dotProduct (α • uA + μ₁ • uQ - μ₂ • uV + μ₃ • uZ) h =
      α * dotProduct uA h + μ₁ * dotProduct uQ h + μ₂ * dotProduct (-uV) h +
        μ₃ * dotProduct uZ h := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma shrinkage_step_subgrad {κ : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {w : κ → ℝ} (hw : ∀ p, 0 ≤ w p) {μ : ℝ} (hμ : 0 < μ)
    (bPrev dGrad uNext bNext : κ → H)
    (hu : ∀ p, uNext p = vectorShrinkage (w p / μ) ((bPrev + dGrad) p))
    (hb : bNext = bPrev + dGrad - uNext) :
    ∃ rNext : κ → H,
      (∀ p, rNext p ∈ TauCeti.subdifferential (innerₗ H) (fun u ↦ (‖u‖ : EReal)) (uNext p)) ∧
      (∀ p, w p • rNext p + μ • (uNext p - bPrev p - dGrad p) = 0) ∧
      ∀ p, w p • rNext p - μ • bNext p = 0 := by
  refine ⟨fun p ↦ shrinkageSubgrad μ (w p) ((bPrev + dGrad) p), fun p ↦ ?_,
    fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [hu p]; exact mem_subdifferential_norm_shrinkageSubgrad hμ (hw p) _
  · have h0 := smul_shrinkageSubgrad_add_eq_zero (ξ := μ) (w p) ((bPrev + dGrad) p)
    rwa [← hu p, show uNext p - (bPrev + dGrad) p = uNext p - bPrev p - dGrad p by
      simp only [Pi.add_apply]; abel] at h0
  · have h0 := smul_shrinkageSubgrad_add_eq_zero (ξ := μ) (w p) ((bPrev + dGrad) p)
    rwa [← hu p, show uNext p - (bPrev + dGrad) p = -bNext p by
      rw [hb]; simp only [Pi.add_apply, Pi.sub_apply]; abel, smul_neg, ← sub_eq_add_neg] at h0

private lemma sum_lyapunov_block_telescope {κ : Type*} [Fintype κ] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : ℝ} (hμ : 0 ≤ μ)
    (b₀ b₁ x₀ x₁ y res : κ → H) (hb₁ : ∀ p, b₁ p = b₀ p + y p - x₁ p)
    (hres : ∀ p, y p - x₀ p = res p) (hmono : ∀ p, 0 ≤ ⟪b₁ p, x₁ p⟫_ℝ) :
    (μ / 2) * (∑ p, ‖res p‖ ^ 2) - μ * (∑ p, ⟪y p + b₀ p - x₀ p, y p⟫_ℝ) ≤
      (μ / 2) * ((∑ p, ‖b₀ p‖ ^ 2) + (∑ p, ‖x₀ p‖ ^ 2) -
        (∑ p, ‖b₁ p‖ ^ 2) - (∑ p, ‖x₁ p‖ ^ 2)) := by
  have hpt : ∀ p, (1 / 2 : ℝ) * ‖res p‖ ^ 2 - ⟪y p + b₀ p - x₀ p, y p⟫_ℝ ≤
      (1 / 2 : ℝ) * (‖b₀ p‖ ^ 2 + ‖x₀ p‖ ^ 2 - ‖b₁ p‖ ^ 2 - ‖x₁ p‖ ^ 2) := fun p ↦ by
    have h1 := norm_sub_sq_real (b₀ p + y p) (x₁ p)
    have h2 := norm_add_sq_real (b₀ p) (y p)
    have h3 := norm_sub_sq_real (y p) (x₀ p)
    have h4 : ⟪y p + b₀ p - x₀ p, y p⟫_ℝ = ‖y p‖ ^ 2 + ⟪b₀ p, y p⟫_ℝ - ⟪y p, x₀ p⟫_ℝ := by
      rw [inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm (x₀ p)]
    have h5 : ⟪b₁ p, x₁ p⟫_ℝ = ⟪b₀ p + y p, x₁ p⟫_ℝ - ‖x₁ p‖ ^ 2 := by
      rw [hb₁ p, inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hb₁ p, ← hres p]; linarith [hmono p]
  have hsum :=
    Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left (hpt p) hμ
  simp only [mul_sub, mul_add, ← mul_assoc, mul_one_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

private lemma subgrad_norm_mono_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u₁ u₂ r₁ r₂ : H}
    (hr₁ : r₁ ∈ TauCeti.subdifferential (innerₗ H) (fun u : H ↦ (‖u‖ : EReal)) u₁)
    (hr₂ : r₂ ∈ TauCeti.subdifferential (innerₗ H) (fun u : H ↦ (‖u‖ : EReal)) u₂) :
    0 ≤ ⟪r₁ - r₂, u₁ - u₂⟫_ℝ := by
  have h1 : ‖u₁‖ + ⟪u₂ - u₁, r₁⟫_ℝ ≤ ‖u₂‖ :=
    (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun u ↦ ‖u‖)).mp hr₁ u₂
  have h2 : ‖u₂‖ + ⟪u₁ - u₂, r₂⟫_ℝ ≤ ‖u₁‖ :=
    (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun u ↦ ‖u‖)).mp hr₂ u₁
  have heq : ⟪r₁ - r₂, u₁ - u₂⟫_ℝ = -⟪u₂ - u₁, r₁⟫_ℝ - ⟪u₁ - u₂, r₂⟫_ℝ := by
    rw [real_inner_comm, inner_sub_right, ← inner_neg_left, neg_sub]
  linarith

private lemma subgrad_boxIndicator_mono_nonneg {κ : Type*} [Fintype κ] {ι : ℝ}
    {z₁ z₂ w₁ w₂ : κ → ℝ}
    (hw₁ : w₁ ∈ TauCeti.subdifferential (gridDotPairing κ) (boxIndicatorGrid ι) z₁)
    (hw₂ : w₂ ∈ TauCeti.subdifferential (gridDotPairing κ) (boxIndicatorGrid ι) z₂) :
    0 ≤ dotProduct (w₁ - w₂) (z₁ - z₂) := by
  have hz₁ : ∀ p, z₁ p ∈ Set.Icc 0 ι := fun p ↦ by
    by_contra hnot
    exact TauCeti.ne_top_of_mem_subdifferential _ hw₁
      (boxIndicatorGrid_of_not_mem fun h ↦ hnot (h p))
  have hz₂ : ∀ p, z₂ p ∈ Set.Icc 0 ι := fun p ↦ by
    by_contra hnot
    exact TauCeti.ne_top_of_mem_subdifferential _ hw₂
      (boxIndicatorGrid_of_not_mem fun h ↦ hnot (h p))
  have h1 := ((TauCeti.mem_subdifferential_iff (gridDotPairing κ)).mp hw₁).2.2 z₂
  have h2 := ((TauCeti.mem_subdifferential_iff (gridDotPairing κ)).mp hw₂).2.2 z₁
  rw [boxIndicatorGrid_of_mem hz₁, boxIndicatorGrid_of_mem hz₂, zero_add, EReal.coe_nonpos,
    gridDotPairing_apply] at h1
  rw [boxIndicatorGrid_of_mem hz₂, boxIndicatorGrid_of_mem hz₁, zero_add, EReal.coe_nonpos,
    gridDotPairing_apply] at h2
  have heq : dotProduct (w₁ - w₂) (z₁ - z₂) =
      -dotProduct (z₂ - z₁) w₁ - dotProduct (z₁ - z₂) w₂ := by
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

end PrivateHelpers

section IterateProjectionsAndLyapunov

/-- Primal-dual iterate type `(g, q, v, z, b, c, d)` of the Split Bregman method
(Eq. `(3.15)`). -/
abbrev SplitBregmanIterate (m n : ℕ) : Type :=
  (Fin m × Fin n → ℝ) × (Fin m × Fin n → EuclideanSpace ℝ (Fin 4)) ×
    (Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m × Fin n → ℝ) ×
    (Fin m × Fin n → EuclideanSpace ℝ (Fin 4)) ×
    (Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin m × Fin n → ℝ)

/-- Primal image component `g` of a Split Bregman iterate. -/
def splitBregmanG {m n : ℕ} (s : SplitBregmanIterate m n) : Fin m × Fin n → ℝ := s.1
/-- Auxiliary second-order variable `q` of a Split Bregman iterate. -/
def splitBregmanQ {m n : ℕ} (s : SplitBregmanIterate m n) :
    Fin m × Fin n → EuclideanSpace ℝ (Fin 4) := s.2.1
/-- Auxiliary first-order variable `v` of a Split Bregman iterate. -/
def splitBregmanV {m n : ℕ} (s : SplitBregmanIterate m n) :
    Fin m × Fin n → EuclideanSpace ℝ (Fin 2) := s.2.2.1
/-- Auxiliary box-constrained variable `z` of a Split Bregman iterate. -/
def splitBregmanZ {m n : ℕ} (s : SplitBregmanIterate m n) : Fin m × Fin n → ℝ := s.2.2.2.1
/-- Dual Hessian Bregman variable `b` of a Split Bregman iterate. -/
def splitBregmanB {m n : ℕ} (s : SplitBregmanIterate m n) :
    Fin m × Fin n → EuclideanSpace ℝ (Fin 4) := s.2.2.2.2.1
/-- Dual gradient Bregman variable `c` of a Split Bregman iterate. -/
def splitBregmanC {m n : ℕ} (s : SplitBregmanIterate m n) :
    Fin m × Fin n → EuclideanSpace ℝ (Fin 2) := s.2.2.2.2.2.1
/-- Dual range Bregman variable `d` of a Split Bregman iterate. -/
def splitBregmanD {m n : ℕ} (s : SplitBregmanIterate m n) : Fin m × Fin n → ℝ := s.2.2.2.2.2.2

section MkSimp
variable {m n : ℕ} (g z d : Fin m × Fin n → ℝ)
  (q b : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
  (v c : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))

@[simp] lemma splitBregmanG_mk : splitBregmanG (g, q, v, z, b, c, d) = g := by rfl
@[simp] lemma splitBregmanQ_mk : splitBregmanQ (g, q, v, z, b, c, d) = q := by rfl
@[simp] lemma splitBregmanV_mk : splitBregmanV (g, q, v, z, b, c, d) = v := by rfl
@[simp] lemma splitBregmanZ_mk : splitBregmanZ (g, q, v, z, b, c, d) = z := by rfl
@[simp] lemma splitBregmanB_mk : splitBregmanB (g, q, v, z, b, c, d) = b := by rfl
@[simp] lemma splitBregmanC_mk : splitBregmanC (g, q, v, z, b, c, d) = c := by rfl
@[simp] lemma splitBregmanD_mk : splitBregmanD (g, q, v, z, b, c, d) = d := by rfl
end MkSimp

/-- Split Bregman Lyapunov functional measuring weighted squared error of `(b, c, d, q, v, z)`
relative to a KKT point `(qStar, vStar, zStar, bStar, cStar, dStar)`. -/
noncomputable def splitBregmanLyapunov {m n : ℕ} (μ₁ μ₂ μ₃ : ℝ)
    (qStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (vStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (zStar : Fin m × Fin n → ℝ)
    (bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dStar : Fin m × Fin n → ℝ)
    (s : SplitBregmanIterate m n) : ℝ :=
  (μ₁ / 2) * (∑ p, ‖splitBregmanB s p - bStar p‖ ^ 2) +
    (μ₂ / 2) * (∑ p, ‖splitBregmanC s p - cStar p‖ ^ 2) +
    (μ₃ / 2) * (∑ p, (splitBregmanD s p - dStar p) ^ 2) +
    (μ₁ / 2) * (∑ p, ‖splitBregmanQ s p - qStar p‖ ^ 2) +
    (μ₂ / 2) * (∑ p, ‖splitBregmanV s p - vStar p‖ ^ 2) +
    (μ₃ / 2) * (∑ p, (splitBregmanZ s p - zStar p) ^ 2)

@[simp, grind =] lemma splitBregmanLyapunov_apply {m n : ℕ} (μ₁ μ₂ μ₃ : ℝ)
    (qStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (vStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (zStar : Fin m × Fin n → ℝ)
    (bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dStar : Fin m × Fin n → ℝ)
    (s : SplitBregmanIterate m n) :
    splitBregmanLyapunov μ₁ μ₂ μ₃ qStar vStar zStar bStar cStar dStar s =
      (μ₁ / 2) * (∑ p, ‖splitBregmanB s p - bStar p‖ ^ 2) +
        (μ₂ / 2) * (∑ p, ‖splitBregmanC s p - cStar p‖ ^ 2) +
        (μ₃ / 2) * (∑ p, (splitBregmanD s p - dStar p) ^ 2) +
        (μ₁ / 2) * (∑ p, ‖splitBregmanQ s p - qStar p‖ ^ 2) +
        (μ₂ / 2) * (∑ p, ‖splitBregmanV s p - vStar p‖ ^ 2) +
        (μ₃ / 2) * (∑ p, (splitBregmanZ s p - zStar p) ^ 2) := by rfl

/-- Nonnegativity of `splitBregmanLyapunov` for `0 ≤ μ₁, μ₂, μ₃`. -/
theorem splitBregmanLyapunov_nonneg {m n : ℕ} {μ₁ μ₂ μ₃ : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃)
    (qStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (vStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (zStar : Fin m × Fin n → ℝ)
    (bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dStar : Fin m × Fin n → ℝ)
    (s : SplitBregmanIterate m n) :
    0 ≤ splitBregmanLyapunov μ₁ μ₂ μ₃ qStar vStar zStar bStar cStar dStar s := by
  rw [splitBregmanLyapunov_apply]; positivity

end IterateProjectionsAndLyapunov

section AlternatingIterationStep

variable {m n : ℕ} [NeZero m] [NeZero n]

section StepDefs
variable (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ)
  (α lam γ ι μ₁ μ₂ μ₃ : ℝ)

/-- One full sweep Eqs. `(3.15a)`–`(3.15g)` of the alternating Split Bregman scheme. -/
noncomputable def splitBregmanStep (s : SplitBregmanIterate m n) : SplitBregmanIterate m n :=
  let gNext := subprobGSolve A α μ₁ μ₂ μ₃ f (splitBregmanB s) (splitBregmanQ s)
    (splitBregmanC s) (splitBregmanV s) (splitBregmanD s) (splitBregmanZ s)
  let qNext := shrinkageSubprobQ lam μ₁ ω (splitBregmanB s + discreteHess gNext)
  let vNext := shrinkageSubprobV γ μ₂ ω (splitBregmanC s + discreteGrad gNext)
  let zNext := boxProject ι (splitBregmanD s + gNext)
  (gNext, qNext, vNext, zNext, splitBregmanB s + discreteHess gNext - qNext,
    splitBregmanC s + discreteGrad gNext - vNext, splitBregmanD s + gNext - zNext)

@[simp] lemma splitBregmanG_step (s : SplitBregmanIterate m n) :
    splitBregmanG (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) =
      subprobGSolve A α μ₁ μ₂ μ₃ f (splitBregmanB s) (splitBregmanQ s) (splitBregmanC s)
        (splitBregmanV s) (splitBregmanD s) (splitBregmanZ s) := by rfl

@[simp] lemma splitBregmanQ_step (s : SplitBregmanIterate m n) :
    splitBregmanQ (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) =
      shrinkageSubprobQ lam μ₁ ω (splitBregmanB s +
        discreteHess (splitBregmanG (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s))) := by rfl

@[simp] lemma splitBregmanV_step (s : SplitBregmanIterate m n) :
    splitBregmanV (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) =
      shrinkageSubprobV γ μ₂ ω (splitBregmanC s +
        discreteGrad (splitBregmanG (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s))) := by rfl

@[simp] lemma splitBregmanZ_step (s : SplitBregmanIterate m n) :
    splitBregmanZ (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) =
      boxProject ι (splitBregmanD s +
        splitBregmanG (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s)) := by rfl

@[simp] lemma splitBregmanB_step (s : SplitBregmanIterate m n) :
    splitBregmanB (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) =
      splitBregmanB s +
        discreteHess (splitBregmanG (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s)) -
        splitBregmanQ (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) := by rfl

@[simp] lemma splitBregmanC_step (s : SplitBregmanIterate m n) :
    splitBregmanC (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) =
      splitBregmanC s +
        discreteGrad (splitBregmanG (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s)) -
        splitBregmanV (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) := by rfl

@[simp] lemma splitBregmanD_step (s : SplitBregmanIterate m n) :
    splitBregmanD (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) =
      splitBregmanD s + splitBregmanG (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) -
        splitBregmanZ (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s) := by rfl

/-- `k`-th iterate `(splitBregmanStep ...)^[k] s₀` of the Split Bregman algorithm
(Eq. `(3.15)`). -/
noncomputable def splitBregmanIter (k : ℕ) (s₀ : SplitBregmanIterate m n) :
    SplitBregmanIterate m n :=
  (splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃)^[k] s₀

@[simp] lemma splitBregmanIter_zero (s₀ : SplitBregmanIterate m n) :
    splitBregmanIter A f ω α lam γ ι μ₁ μ₂ μ₃ 0 s₀ = s₀ := by rfl

@[simp] lemma splitBregmanIter_succ (k : ℕ) (s₀ : SplitBregmanIterate m n) :
    splitBregmanIter A f ω α lam γ ι μ₁ μ₂ μ₃ (k + 1) s₀ =
      splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃
        (splitBregmanIter A f ω α lam γ ι μ₁ μ₂ μ₃ k s₀) := by
  rw [splitBregmanIter, Function.iterate_succ_apply', ← splitBregmanIter]
end StepDefs

/-- Per-step first-order optimality system (Eqs. `(3.16a)`–`(3.16g)`) satisfied by
`sNext = splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s`. -/
theorem splitBregmanStep_optimality
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ)
    {α lam γ ι μ₁ μ₂ μ₃ : ℝ} (hι : 0 ≤ ι) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (s : SplitBregmanIterate m n) :
    let sNext := splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s
    let gNext := splitBregmanG sNext; let qNext := splitBregmanQ sNext
    let vNext := splitBregmanV sNext; let zNext := splitBregmanZ sNext
    let bNext := splitBregmanB sNext; let cNext := splitBregmanC sNext
    let dNext := splitBregmanD sNext
    α • (Aᵀ *ᵥ (A *ᵥ gNext - f)) +
        μ₁ • discreteDiv2 (discreteHess gNext + splitBregmanB s - splitBregmanQ s) -
        μ₂ • discreteDiv (discreteGrad gNext + splitBregmanC s - splitBregmanV s) +
        μ₃ • (gNext + splitBregmanD s - splitBregmanZ s) = 0 ∧
      (∃ rNext : Fin m × Fin n → EuclideanSpace ℝ (Fin 4),
        (∀ p, rNext p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 4)))
          (fun u ↦ (‖u‖ : EReal)) (qNext p)) ∧
        (∀ p, (lam * (1 - ω p)) • rNext p +
          μ₁ • (qNext p - splitBregmanB s p - discreteHess gNext p) = 0) ∧
        ∀ p, (lam * (1 - ω p)) • rNext p - μ₁ • bNext p = 0) ∧
      (∃ sSubNext : Fin m × Fin n → EuclideanSpace ℝ (Fin 2),
        (∀ p, sSubNext p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun u ↦ (‖u‖ : EReal)) (vNext p)) ∧
        (∀ p, (γ * ω p) • sSubNext p +
          μ₂ • (vNext p - splitBregmanC s p - discreteGrad gNext p) = 0) ∧
        ∀ p, (γ * ω p) • sSubNext p - μ₂ • cNext p = 0) ∧
      (∃ varpiNext ∈ TauCeti.subdifferential (gridDotPairing (Fin m × Fin n))
          (boxIndicatorGrid ι) zNext,
        varpiNext + μ₃ • (zNext - splitBregmanD s - gNext) = 0 ∧
        varpiNext - μ₃ • dNext = 0) ∧
      bNext = splitBregmanB s + discreteHess gNext - qNext ∧
      cNext = splitBregmanC s + discreteGrad gNext - vNext ∧
      dNext = splitBregmanD s + gNext - zNext := by
  intro sNext gNext qNext vNext zNext bNext cNext dNext
  have hel := subprobGSolve_eulerLagrange A hα hμ₁.le hμ₂.le hμ₃ f
    (splitBregmanB s) (splitBregmanQ s) (splitBregmanC s) (splitBregmanV s)
    (splitBregmanD s) (splitBregmanZ s)
  have hz_def : zNext = boxProject ι (splitBregmanD s + gNext) := by
    dsimp only [zNext, sNext, gNext]; rw [splitBregmanZ_step]
  have hbN : bNext = splitBregmanB s + discreteHess gNext - qNext := by
    dsimp only [bNext, qNext, gNext, sNext]; rw [splitBregmanB_step]
  have hcN : cNext = splitBregmanC s + discreteGrad gNext - vNext := by
    dsimp only [cNext, vNext, gNext, sNext]; rw [splitBregmanC_step]
  have hdN : dNext = splitBregmanD s + gNext - zNext := by
    dsimp only [dNext, zNext, gNext, sNext]; rw [splitBregmanD_step]
  refine ⟨by simpa only [gNext, sNext, splitBregmanG_step] using hel,
    shrinkage_step_subgrad (fun p ↦ mul_nonneg hlam (sub_nonneg.mpr (hω p).2)) hμ₁
      (splitBregmanB s) (discreteHess gNext) qNext bNext
      (fun p ↦ by
        dsimp only [qNext, sNext, gNext]; rw [splitBregmanQ_step, shrinkageSubprobQ_apply])
      hbN,
    shrinkage_step_subgrad (fun p ↦ mul_nonneg hγ (hω p).1) hμ₂
      (splitBregmanC s) (discreteGrad gNext) vNext cNext
      (fun p ↦ by
        dsimp only [vNext, sNext, gNext]; rw [splitBregmanV_step, shrinkageSubprobV_apply])
      hcN, ?_, hbN, hcN, hdN⟩
  have h0 := boxProjectSubgrad_add_eq_zero ι μ₃ (splitBregmanD s) gNext; rw [← hz_def] at h0
  refine ⟨boxProjectSubgrad ι μ₃ (splitBregmanD s + gNext),
    hz_def ▸ mem_subdifferential_boxIndicator_boxProjectSubgrad hι hμ₃.le _, h0, ?_⟩
  rwa [show zNext - splitBregmanD s - gNext = -dNext by rw [hdN]; abel, smul_neg,
    ← sub_eq_add_neg] at h0

/-- Exact single-step Lyapunov dissipation inequality (Eqs. `(3.18)`–`(3.19)`) for
`splitBregmanStep` relative to any KKT point `(gStar, qStar, vStar, zStar, bStar, cStar, dStar)`. -/
theorem splitBregmanLyapunov_step_add_le
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {f ω : Fin m × Fin n → ℝ}
    {α lam γ ι μ₁ μ₂ μ₃ : ℝ} (hι : 0 ≤ ι) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    {gStar zStar dStar : Fin m × Fin n → ℝ}
    {qStar bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)}
    {vStar cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)}
    (hkkt : IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃
      gStar qStar vStar zStar bStar cStar dStar) (s : SplitBregmanIterate m n) :
    let sNext := splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s
    let gNext := splitBregmanG sNext
    splitBregmanLyapunov μ₁ μ₂ μ₃ qStar vStar zStar bStar cStar dStar sNext +
      α * (∑ p, ((A *ᵥ (gNext - gStar)) p) ^ 2) +
      (μ₁ / 2) * (∑ p, ‖discreteHess gNext p - splitBregmanQ s p‖ ^ 2) +
      (μ₂ / 2) * (∑ p, ‖discreteGrad gNext p - splitBregmanV s p‖ ^ 2) +
      (μ₃ / 2) * (∑ p, (gNext p - splitBregmanZ s p) ^ 2) ≤
      splitBregmanLyapunov μ₁ μ₂ μ₃ qStar vStar zStar bStar cStar dStar s := by
  have hopt := splitBregmanStep_optimality A f ω hι hα hlam hγ hω hμ₁ hμ₂ hμ₃ s
  dsimp only at hopt ⊢
  set sNext := splitBregmanStep A f ω α lam γ ι μ₁ μ₂ μ₃ s; set gNext := splitBregmanG sNext
  obtain ⟨hel, ⟨rNext, hrN_sub, _, hrN_eq⟩, ⟨sSubNext, hsN_sub, _, hsN_eq⟩,
    ⟨varpiNext, hwN_sub, _, hwN_eq⟩, hbN, hcN, hdN⟩ := hopt
  rw [isSplitBregmanKKT_def] at hkkt
  obtain ⟨⟨hqS, hvS, hzS⟩, hnormS, ⟨rStar, hrS_sub, hrS_eq⟩, ⟨sStar, hsS_sub, hsS_eq⟩,
    ⟨varpiStar, hwS_sub, hwS_eq⟩⟩ := hkkt
  let ge := gNext - gStar
  let q₀ := splitBregmanQ s - qStar; let q₁ := splitBregmanQ sNext - qStar
  let v₀ := splitBregmanV s - vStar; let v₁ := splitBregmanV sNext - vStar
  let z₀ := splitBregmanZ s - zStar; let z₁ := splitBregmanZ sNext - zStar
  let b₀ := splitBregmanB s - bStar; let b₁ := splitBregmanB sNext - bStar
  let c₀ := splitBregmanC s - cStar; let c₁ := splitBregmanC sNext - cStar
  let d₀ := splitBregmanD s - dStar; let d₁ := splitBregmanD sNext - dStar
  have hb₁ : ∀ p, b₁ p = b₀ p + discreteHess ge p - q₁ p := fun p ↦ by
    dsimp only [b₁, b₀, q₁, ge]; rw [hbN, discreteHess_sub, hqS]
    simp only [Pi.add_apply, Pi.sub_apply]; abel
  have hc₁ : ∀ p, c₁ p = c₀ p + discreteGrad ge p - v₁ p := fun p ↦ by
    dsimp only [c₁, c₀, v₁, ge]; rw [hcN, discreteGrad_sub, hvS]
    simp only [Pi.add_apply, Pi.sub_apply]; abel
  have hd₁ : ∀ p, d₁ p = d₀ p + ge p - z₁ p := fun p ↦ by
    dsimp only [d₁, d₀, z₁, ge]; rw [hdN, hzS]; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h16a : α * (∑ p, ((A *ᵥ ge) p) ^ 2) +
      μ₁ * (∑ p, ⟪discreteHess ge p + b₀ p - q₀ p, discreteHess ge p⟫_ℝ) +
      μ₂ * (∑ p, ⟪discreteGrad ge p + c₀ p - v₀ p, discreteGrad ge p⟫_ℝ) +
      μ₃ * (∑ p, (ge p + d₀ p - z₀ p) * ge p) = 0 := by
    have hA : dotProduct (Aᵀ *ᵥ (A *ᵥ gNext - f) - Aᵀ *ᵥ (A *ᵥ gStar - f)) ge =
        ∑ p, ((A *ᵥ ge) p) ^ 2 := by
      rw [← Matrix.mulVec_sub, show A *ᵥ gNext - f - (A *ᵥ gStar - f) = A *ᵥ ge by
        dsimp only [ge]; rw [Matrix.mulVec_sub]; abel, dotProduct_comm,
        Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose A, Matrix.vecMul_transpose,
        Matrix.transpose_transpose]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hQ : dotProduct (discreteDiv2 (discreteHess gNext + splitBregmanB s - splitBregmanQ s) -
        discreteDiv2 bStar) ge =
        ∑ p, ⟪discreteHess ge p + b₀ p - q₀ p, discreteHess ge p⟫_ℝ := by
      rw [← discreteDiv2_sub,
        show discreteHess gNext + splitBregmanB s - splitBregmanQ s - bStar =
          discreteHess ge + b₀ - q₀ by
        ext p l; simp only [ge, b₀, q₀, hqS, discreteHess_sub,
          Pi.add_apply, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply]; ring]
      exact sum_discreteDiv2_mul_eq_inner_discreteHess _ ge
    have hV : dotProduct (-(discreteDiv (discreteGrad gNext + splitBregmanC s -
        splitBregmanV s) - discreteDiv cStar)) ge =
        ∑ p, ⟪discreteGrad ge p + c₀ p - v₀ p, discreteGrad ge p⟫_ℝ := by
      rw [← discreteDiv_sub,
        show discreteGrad gNext + splitBregmanC s - splitBregmanV s - cStar =
          discreteGrad ge + c₀ - v₀ by
        ext p l; simp only [ge, c₀, v₀, hvS, discreteGrad_sub,
          Pi.add_apply, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply]; ring]
      exact sum_neg_discreteDiv_mul_eq_inner_discreteGrad _ ge
    have hZ : dotProduct ((gNext + splitBregmanD s - splitBregmanZ s) - dStar) ge =
        ∑ p, (ge p + d₀ p - z₀ p) * ge p :=
      Finset.sum_congr rfl fun p _ ↦ by
        simp only [ge, d₀, z₀, hzS, Pi.add_apply, Pi.sub_apply]; ring
    have h1 := dotProduct_four_combo α μ₁ μ₂ μ₃ (Aᵀ *ᵥ (A *ᵥ gNext - f))
      (discreteDiv2 (discreteHess gNext + splitBregmanB s - splitBregmanQ s))
      (discreteDiv (discreteGrad gNext + splitBregmanC s - splitBregmanV s))
      (gNext + splitBregmanD s - splitBregmanZ s) ge
    have h2 := dotProduct_four_combo α μ₁ μ₂ μ₃ (Aᵀ *ᵥ (A *ᵥ gStar - f))
      (discreteDiv2 bStar) (discreteDiv cStar) dStar ge
    rw [hel, zero_dotProduct] at h1; rw [hnormS, zero_dotProduct] at h2
    have h0 : α * dotProduct (Aᵀ *ᵥ (A *ᵥ gNext - f) - Aᵀ *ᵥ (A *ᵥ gStar - f)) ge +
        μ₁ * dotProduct
          (discreteDiv2 (discreteHess gNext + splitBregmanB s - splitBregmanQ s) -
            discreteDiv2 bStar) ge +
        μ₂ * dotProduct
          (-(discreteDiv (discreteGrad gNext + splitBregmanC s - splitBregmanV s) -
            discreteDiv cStar)) ge +
        μ₃ * dotProduct ((gNext + splitBregmanD s - splitBregmanZ s) - dStar) ge = 0 := by
      simp only [sub_dotProduct, neg_dotProduct] at h1 h2 ⊢
      linarith [h1, h2]
    rwa [hA, hQ, hV, hZ] at h0
  have h16b : ∀ p, 0 ≤ ⟪b₁ p, q₁ p⟫_ℝ := fun p ↦ by
    have hsc := mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr (hω p).2))
      (subgrad_norm_mono_nonneg (hrN_sub p) (hrS_sub p))
    have heq : (lam * (1 - ω p)) * ⟪rNext p - rStar p, splitBregmanQ sNext p - qStar p⟫_ℝ =
        μ₁ * ⟪b₁ p, q₁ p⟫_ℝ := by
      rw [← real_inner_smul_left, smul_sub, sub_eq_zero.mp (hrN_eq p),
        sub_eq_zero.mp (hrS_eq p), ← smul_sub, real_inner_smul_left]; rfl
    nlinarith
  have h16c : ∀ p, 0 ≤ ⟪c₁ p, v₁ p⟫_ℝ := fun p ↦ by
    have hsc := mul_nonneg (mul_nonneg hγ (hω p).1)
      (subgrad_norm_mono_nonneg (hsN_sub p) (hsS_sub p))
    have heq : (γ * ω p) * ⟪sSubNext p - sStar p, splitBregmanV sNext p - vStar p⟫_ℝ =
        μ₂ * ⟪c₁ p, v₁ p⟫_ℝ := by
      rw [← real_inner_smul_left, smul_sub, sub_eq_zero.mp (hsN_eq p),
        sub_eq_zero.mp (hsS_eq p), ← smul_sub, real_inner_smul_left]; rfl
    nlinarith
  have h16d : 0 ≤ ∑ p, d₁ p * z₁ p := by
    have hmono := subgrad_boxIndicator_mono_nonneg hwN_sub hwS_sub
    rw [sub_eq_zero.mp hwN_eq, sub_eq_zero.mp hwS_eq, ← smul_sub, smul_dotProduct,
      smul_eq_mul] at hmono
    change 0 ≤ μ₃ * ∑ p, d₁ p * z₁ p at hmono; nlinarith
  have htelQ := sum_lyapunov_block_telescope hμ₁.le b₀ b₁ q₀ q₁ (discreteHess ge)
    (fun p ↦ discreteHess gNext p - splitBregmanQ s p) hb₁ (fun p ↦ by
      dsimp only [ge, q₀]; rw [hqS, discreteHess_sub]; simp only [Pi.sub_apply]; abel) h16b
  have htelV := sum_lyapunov_block_telescope hμ₂.le c₀ c₁ v₀ v₁ (discreteGrad ge)
    (fun p ↦ discreteGrad gNext p - splitBregmanV s p) hc₁ (fun p ↦ by
      dsimp only [ge, v₀]; rw [hvS, discreteGrad_sub]; simp only [Pi.sub_apply]; abel) h16c
  have htelZ : (μ₃ / 2) * (∑ p, (gNext p - splitBregmanZ s p) ^ 2) -
      μ₃ * (∑ p, (ge p + d₀ p - z₀ p) * ge p) ≤
      (μ₃ / 2) * ((∑ p, (d₀ p) ^ 2) + (∑ p, (z₀ p) ^ 2) -
        (∑ p, (d₁ p) ^ 2) - (∑ p, (z₁ p) ^ 2)) := by
    have hid : (∑ p, (d₀ p) ^ 2) + (∑ p, (z₀ p) ^ 2) - (∑ p, (d₁ p) ^ 2) - (∑ p, (z₁ p) ^ 2) =
        (∑ p, (gNext p - splitBregmanZ s p) ^ 2) - 2 * (∑ p, (ge p + d₀ p - z₀ p) * ge p) +
          2 * (∑ p, d₁ p * z₁ p) := by
      simp_rw [hd₁]; simp only [ge, z₀, hzS, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hid]; nlinarith
  rw [splitBregmanLyapunov_apply, splitBregmanLyapunov_apply]
  dsimp only [b₀, b₁, c₀, c₁, d₀, d₁, q₀, q₁, v₀, v₁, z₀, z₁, ge] at htelQ htelV htelZ h16a
  simp only [Pi.sub_apply] at htelQ htelV htelZ h16a
  linarith

end AlternatingIterationStep

end Papers.arxiv_1605_09116
