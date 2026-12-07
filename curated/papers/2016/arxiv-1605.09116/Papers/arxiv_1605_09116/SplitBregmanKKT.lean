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


public import Papers.arxiv_1605_09116.DiscreteSplitting
import PaperLib.Optimization.ADMM.AdmmSplitting

/-!
# Split Bregman First-Order KKT System and Multiplier Existence

Formalization under standard Lean axioms of the Split Bregman first-order KKT optimality system
(Eq. `(3.17)`), KKT sufficiency for global optimality in Eqs. `(3.12)` and `(3.13)`, and
unconditional KKT multiplier existence via Fenchel–Rockafellar duality from Baoli Shi, Zhi-Feng
Pang, and Jing Xu, *Image segmentation based on the hybrid total variation model and the K-means
clustering strategy* (`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.IsSplitBregmanKKT`,
  `Papers.arxiv_1605_09116.IsSplitBregmanKKT.mem_Icc`: first-order KKT optimality system
  (Eqs. `(3.17a)`–`(3.17g)`) and feasibility of KKT primal points.
- `Papers.arxiv_1605_09116.isDiscreteSplitSolution_of_isSplitBregmanKKT`: sufficiency of the KKT
  system `(3.17)` for global optimality in Eqs. `(3.13)` and `(3.12)`.
- `Papers.arxiv_1605_09116.exists_norm_subgrad_of_scaled_le`,
  `Papers.arxiv_1605_09116.exists_isSplitBregmanKKT`: unconditional KKT multiplier existence for
  every global minimizer of Eq. `(3.12)`.

## Source correspondence

Anchored to `arXiv:1605.09116v1`: Section 3.2 (Eqs. `(3.17a)`–`(3.17g)`, lines 362–372).

## Formalization notes

In Eq. `(3.17d)` (line 367 of `arXiv:1605.09116v1`), the typographical iterate superscript `d^k` in
`0 = \varpi^* + \mu_3(z^* - d^k - g^*)` is written as the stationary multiplier `d^*` matching
Eq. `(3.17g)` (`d^* = d^* + g^* - z^*`); see also `FFTSolver.lean` for the data-fidelity factor
`α > 0`.
-/

public section

namespace Papers.arxiv_1605_09116

open Set Filter Topology Optimization
open scoped BigOperators InnerProductSpace Matrix

section KKTSystemAndExistence
variable {m n : ℕ} [NeZero m] [NeZero n]


private lemma sum_weighted_norm_comb_le {κ : Type*} [Fintype κ] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {w : κ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (u₁ u₂ : κ → H) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∑ p : κ, w p * ‖a • u₁ p + c • u₂ p‖ ≤
      a * (∑ p : κ, w p * ‖u₁ p‖) + c * (∑ p : κ, w p * ‖u₂ p‖) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have htri : ‖a • u₁ p + c • u₂ p‖ ≤ a * ‖u₁ p‖ + c * ‖u₂ p‖ :=
    (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc])
  nlinarith [mul_le_mul_of_nonneg_left htri (hw p)]


/-- First-order KKT optimality system (Eqs. `(3.17a)`–`(3.17g)`) for the Split Bregman formulation
at `(gStar, qStar, vStar, zStar)` with dual multipliers `(bStar, cStar, dStar)`. -/
def IsSplitBregmanKKT
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ)
    (α lam γ ι μ₁ μ₂ μ₃ : ℝ) (gStar : Fin m × Fin n → ℝ)
    (qStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (vStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (zStar : Fin m × Fin n → ℝ)
    (bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dStar : Fin m × Fin n → ℝ) : Prop :=
  (qStar = discreteHess gStar ∧ vStar = discreteGrad gStar ∧ zStar = gStar) ∧
    α • (Aᵀ *ᵥ (A *ᵥ gStar - f)) + μ₁ • discreteDiv2 bStar -
      μ₂ • discreteDiv cStar + μ₃ • dStar = 0 ∧
    (∃ rStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4),
      (∀ p, rStar p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 4)))
        (fun u ↦ (‖u‖ : EReal)) (qStar p)) ∧
      ∀ p, (lam * (1 - ω p)) • rStar p - μ₁ • bStar p = 0) ∧
    (∃ sStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2),
      (∀ p, sStar p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun u ↦ (‖u‖ : EReal)) (vStar p)) ∧
      ∀ p, (γ * ω p) • sStar p - μ₂ • cStar p = 0) ∧
    (∃ varpiStar ∈ TauCeti.subdifferential (gridDotPairing (Fin m × Fin n))
        (boxIndicatorGrid ι) zStar,
      varpiStar - μ₃ • dStar = 0)

lemma isSplitBregmanKKT_def
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ)
    (α lam γ ι μ₁ μ₂ μ₃ : ℝ) (gStar : Fin m × Fin n → ℝ)
    (qStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (vStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (zStar : Fin m × Fin n → ℝ)
    (bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dStar : Fin m × Fin n → ℝ) :
    IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃ gStar qStar vStar zStar bStar cStar dStar ↔
      (qStar = discreteHess gStar ∧ vStar = discreteGrad gStar ∧ zStar = gStar) ∧
        α • (Aᵀ *ᵥ (A *ᵥ gStar - f)) + μ₁ • discreteDiv2 bStar -
          μ₂ • discreteDiv cStar + μ₃ • dStar = 0 ∧
        (∃ rStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4),
          (∀ p, rStar p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 4)))
            (fun u ↦ (‖u‖ : EReal)) (qStar p)) ∧
          ∀ p, (lam * (1 - ω p)) • rStar p - μ₁ • bStar p = 0) ∧
        (∃ sStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2),
          (∀ p, sStar p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (fun u ↦ (‖u‖ : EReal)) (vStar p)) ∧
          ∀ p, (γ * ω p) • sStar p - μ₂ • cStar p = 0) ∧
        (∃ varpiStar ∈ TauCeti.subdifferential (gridDotPairing (Fin m × Fin n))
            (boxIndicatorGrid ι) zStar,
          varpiStar - μ₃ • dStar = 0) := by rfl

/-- Any KKT primal point `gStar` satisfies `gStar p ∈ Set.Icc 0 ι` for all `p`. -/
theorem IsSplitBregmanKKT.mem_Icc
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {f ω : Fin m × Fin n → ℝ}
    {α lam γ ι μ₁ μ₂ μ₃ : ℝ} {gStar : Fin m × Fin n → ℝ}
    {qStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)}
    {vStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)} {zStar : Fin m × Fin n → ℝ}
    {bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)}
    {cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)} {dStar : Fin m × Fin n → ℝ}
    (hkkt : IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃
      gStar qStar vStar zStar bStar cStar dStar) (p : Fin m × Fin n) :
    gStar p ∈ Set.Icc 0 ι := by
  obtain ⟨⟨_, _, hz⟩, _, _, _, varpiStar, hvarpi, _⟩ := hkkt
  have htop := TauCeti.ne_top_of_mem_subdifferential (gridDotPairing (Fin m × Fin n)) hvarpi
  by_contra hnot
  exact htop (boxIndicatorGrid_of_not_mem fun h ↦ hnot (hz ▸ h p))

private lemma sum_weighted_norm_subgrad_le {κ : Type*} [Fintype κ] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {w : κ → ℝ} (hw : ∀ p, 0 ≤ w p) (μ : ℝ)
    (uStar u r b : κ → H)
    (hr : ∀ p, r p ∈ TauCeti.subdifferential (innerₗ H) (fun x : H ↦ (‖x‖ : EReal)) (uStar p))
    (heq : ∀ p, w p • r p - μ • b p = 0) :
    (∑ p, w p * ‖uStar p‖) + μ * (∑ p, ⟪b p, u p - uStar p⟫_ℝ) ≤ ∑ p, w p * ‖u p‖ := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hrp : ‖uStar p‖ + ⟪u p - uStar p, r p⟫_ℝ ≤ ‖u p‖ :=
    (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun x ↦ ‖x‖)).mp (hr p) (u p)
  have hmul := mul_le_mul_of_nonneg_left hrp (hw p)
  have hinn : w p * ⟪u p - uStar p, r p⟫_ℝ = μ * ⟪b p, u p - uStar p⟫_ℝ := by
    rw [← real_inner_smul_right, sub_eq_zero.mp (heq p), real_inner_smul_right, real_inner_comm]
  linarith

/-- Sufficiency of the KKT system `(3.17)` for global optimality in Eqs. `(3.13)` and `(3.12)`. -/
theorem isDiscreteSplitSolution_of_isSplitBregmanKKT
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {f ω : Fin m × Fin n → ℝ}
    {α lam γ ι μ₁ μ₂ μ₃ : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ 1) {gStar : Fin m × Fin n → ℝ}
    {qStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)}
    {vStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)} {zStar : Fin m × Fin n → ℝ}
    {bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)}
    {cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)} {dStar : Fin m × Fin n → ℝ}
    (hkkt : IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃
      gStar qStar vStar zStar bStar cStar dStar) :
    IsDiscreteSplitSolution A f ω α lam γ ι gStar qStar vStar zStar := by
  have hgStar_mem : ∀ p, gStar p ∈ Set.Icc 0 ι := hkkt.mem_Icc
  obtain ⟨⟨hq, hv, hz⟩, hnorm, ⟨rStar, hr_sub, hr_eq⟩, ⟨sStar, hs_sub, hs_eq⟩,
    ⟨varpiStar, hvarpi_sub, hvarpi_eq⟩⟩ := hkkt
  cases hq; cases hv; cases hz
  rw [isDiscreteSplitSolution_iff]
  refine ⟨rfl, rfl, rfl, fun g ↦ ?_⟩
  rw [discreteHybridTVObj_of_mem A f ω α lam γ hgStar_mem]
  by_cases hg : ∀ p, g p ∈ Set.Icc 0 ι
  · rw [discreteHybridTVObj_of_mem A f ω α lam γ hg, EReal.coe_le_coe_iff]
    set h := g - gStar
    have hquad : (α / 2) * (∑ p, (f p - (A *ᵥ gStar) p) ^ 2) +
        α * dotProduct (Aᵀ *ᵥ (A *ᵥ gStar - f)) h ≤
        (α / 2) * (∑ p, (f p - (A *ᵥ g) p) ^ 2) := by
      have hexp : ∑ p, (f p - (A *ᵥ g) p) ^ 2 = ∑ p, (f p - (A *ᵥ gStar) p) ^ 2 +
          2 * dotProduct (Aᵀ *ᵥ (A *ᵥ gStar - f)) h + ∑ p, ((A *ᵥ h) p) ^ 2 := by
        have hdot : dotProduct (Aᵀ *ᵥ (A *ᵥ gStar - f)) h =
            ∑ p, ((A *ᵥ gStar) p - f p) * (A *ᵥ h) p := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose A,
            Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]; rfl
        have hgh : ∀ p, (A *ᵥ g) p = (A *ᵥ gStar) p + (A *ᵥ h) p := fun p ↦ by
          rw [← Pi.add_apply, ← Matrix.mulVec_add, add_sub_cancel]
        rw [hdot]; simp_rw [hgh]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hnn : 0 ≤ (α / 2) * ∑ p, ((A *ᵥ h) p) ^ 2 :=
        mul_nonneg (div_nonneg hα zero_le_two) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [congrArg ((α / 2) * ·) hexp]
    have hq_ineq : (∑ p, lam * (1 - ω p) * ‖discreteHess gStar p‖) +
        μ₁ * (∑ p, discreteDiv2 bStar p * h p) ≤ ∑ p, lam * (1 - ω p) * ‖discreteHess g p‖ := by
      rw [sum_discreteDiv2_mul_eq_inner_discreteHess]
      have hsub : ∀ p, discreteHess g p - discreteHess gStar p = discreteHess h p := fun p ↦ by
        rw [discreteHess_sub]; rfl
      simpa only [hsub, mul_assoc] using sum_weighted_norm_subgrad_le
        (fun p ↦ mul_nonneg hlam (sub_nonneg.mpr (hω p).2)) μ₁
        (discreteHess gStar) (discreteHess g) rStar bStar hr_sub hr_eq
    have hv_ineq : (∑ p, γ * ω p * ‖discreteGrad gStar p‖) +
        μ₂ * (∑ p, -discreteDiv cStar p * h p) ≤ ∑ p, γ * ω p * ‖discreteGrad g p‖ := by
      rw [sum_neg_discreteDiv_mul_eq_inner_discreteGrad]
      have hsub : ∀ p, discreteGrad g p - discreteGrad gStar p = discreteGrad h p := fun p ↦ by
        rw [discreteGrad_sub]; rfl
      simpa only [hsub, mul_assoc] using sum_weighted_norm_subgrad_le
        (fun p ↦ mul_nonneg hγ (hω p).1) μ₂
        (discreteGrad gStar) (discreteGrad g) sStar cStar hs_sub hs_eq
    have hz_ineq : μ₃ * (∑ p, dStar p * h p) ≤ 0 := by
      have hw := ((TauCeti.mem_subdifferential_iff
        (gridDotPairing (Fin m × Fin n))).mp hvarpi_sub).2.2 g
      rw [boxIndicatorGrid_of_mem hgStar_mem, boxIndicatorGrid_of_mem hg, zero_add,
        EReal.coe_nonpos, gridDotPairing_apply, sub_eq_zero.mp hvarpi_eq, dotProduct_smul,
        smul_eq_mul, dotProduct_comm] at hw
      exact hw
    have hlin0 : α * dotProduct (Aᵀ *ᵥ (A *ᵥ gStar - f)) h +
        μ₁ * (∑ p, discreteDiv2 bStar p * h p) + μ₂ * (∑ p, -discreteDiv cStar p * h p) +
        μ₃ * (∑ p, dStar p * h p) = 0 := by
      have hd : ∑ p, ((α • (Aᵀ *ᵥ (A *ᵥ gStar - f)) + μ₁ • discreteDiv2 bStar -
          μ₂ • discreteDiv cStar + μ₃ • dStar) p * h p) = 0 := by rw [hnorm]; simp
      have hexp : ∑ p, ((α • (Aᵀ *ᵥ (A *ᵥ gStar - f)) + μ₁ • discreteDiv2 bStar -
          μ₂ • discreteDiv cStar + μ₃ • dStar) p * h p) =
          α * dotProduct (Aᵀ *ᵥ (A *ᵥ gStar - f)) h + μ₁ * (∑ p, discreteDiv2 bStar p * h p) +
            μ₂ * (∑ p, -discreteDiv cStar p * h p) + μ₃ * (∑ p, dStar p * h p) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      linarith
    simp only [discreteHybridTVFiniteObj_apply]; linarith
  · rw [discreteHybridTVObj_of_not_mem A f ω α lam γ hg]; exact le_top

/-- Helper extracting a norm subgradient `r ∈ ∂‖·‖(u₀)` with `a • r = y` from a scaled
subgradient inequality `∀ u, a * ‖u₀‖ + ⟪u - u₀, y⟫ ≤ a * ‖u‖` for `0 ≤ a`. -/
theorem exists_norm_subgrad_of_scaled_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : ℝ} (ha : 0 ≤ a) (u₀ y : H)
    (hle : ∀ u : H, a * ‖u₀‖ + ⟪u - u₀, y⟫_ℝ ≤ a * ‖u‖) :
    ∃ r : H, r ∈ TauCeti.subdifferential (innerₗ H) (fun u : H ↦ (‖u‖ : EReal)) u₀ ∧
      a • r = y := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hy0 : y = 0 := by
      have h := hle (u₀ + y)
      simp only [zero_mul, zero_add, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
    refine ⟨shrinkageSubgrad 1 0 u₀, ?_, by simp [hy0]⟩
    simpa only [zero_div, vectorShrinkage_zero_thresh] using
      mem_subdifferential_norm_shrinkageSubgrad (H := H) one_pos le_rfl u₀
  · refine ⟨a⁻¹ • y, ?_, smul_inv_smul₀ ha_pos.ne' y⟩
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro u; change ‖u₀‖ + ⟪u - u₀, a⁻¹ • y⟫_ℝ ≤ ‖u‖; rw [real_inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left (hle u) (inv_nonneg.mpr ha_pos.le)
    rwa [mul_add, inv_mul_cancel_left₀ ha_pos.ne', inv_mul_cancel_left₀ ha_pos.ne'] at hmul

private abbrev SplitStackIdx (m' n' : ℕ) :=
  ((Fin m' × Fin n') × Fin 4) ⊕ ((Fin m' × Fin n') × Fin 2) ⊕ (Fin m' × Fin n')

private def splitStackMat : Matrix (SplitStackIdx m n) (Fin m × Fin n) ℝ
  | Sum.inl (p, l), q => hessCompMat m n l p q
  | Sum.inr (Sum.inl (p, l)), q => gradCompMat m n l p q
  | Sum.inr (Sum.inr p), q => if p = q then 1 else 0

private def packStack {m' n' : ℕ} (q : Fin m' × Fin n' → EuclideanSpace ℝ (Fin 4))
    (v : Fin m' × Fin n' → EuclideanSpace ℝ (Fin 2)) (z : Fin m' × Fin n' → ℝ) :
    SplitStackIdx m' n' → ℝ :=
  Sum.elim (fun pl ↦ q pl.1 pl.2) (Sum.elim (fun pl ↦ v pl.1 pl.2) z)

private def stackProjQ {m' n' : ℕ} (y : SplitStackIdx m' n' → ℝ) (p : Fin m' × Fin n') :
    EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun l ↦ y (Sum.inl (p, l))
private def stackProjV {m' n' : ℕ} (y : SplitStackIdx m' n' → ℝ) (p : Fin m' × Fin n') :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun l ↦ y (Sum.inr (Sum.inl (p, l)))
private def stackProjZ {m' n' : ℕ} (y : SplitStackIdx m' n' → ℝ) (p : Fin m' × Fin n') : ℝ :=
  y (Sum.inr (Sum.inr p))

@[simp] private lemma stackProjQ_packStack {m' n' : ℕ}
    (q : Fin m' × Fin n' → EuclideanSpace ℝ (Fin 4))
    (v : Fin m' × Fin n' → EuclideanSpace ℝ (Fin 2)) (z : Fin m' × Fin n' → ℝ) :
    stackProjQ (packStack q v z) = q := by ext p l; rfl
@[simp] private lemma stackProjV_packStack {m' n' : ℕ}
    (q : Fin m' × Fin n' → EuclideanSpace ℝ (Fin 4))
    (v : Fin m' × Fin n' → EuclideanSpace ℝ (Fin 2)) (z : Fin m' × Fin n' → ℝ) :
    stackProjV (packStack q v z) = v := by ext p l; rfl
@[simp] private lemma stackProjZ_packStack {m' n' : ℕ}
    (q : Fin m' × Fin n' → EuclideanSpace ℝ (Fin 4))
    (v : Fin m' × Fin n' → EuclideanSpace ℝ (Fin 2)) (z : Fin m' × Fin n' → ℝ) :
    stackProjZ (packStack q v z) = z := rfl

private lemma splitStackMat_mulVec_eq_packStack (g : Fin m × Fin n → ℝ) :
    splitStackMat *ᵥ g = packStack (discreteHess g) (discreteGrad g) g := by
  ext idx; rcases idx with ⟨p, l⟩ | ⟨p, l⟩ | p
  · exact (discreteHess_apply g p l).symm
  · exact (discreteGrad_apply g p l).symm
  · simp [packStack, splitStackMat, Matrix.mulVec, dotProduct]

private lemma dotProduct_packStack {m' n' : ℕ}
    (q : Fin m' × Fin n' → EuclideanSpace ℝ (Fin 4))
    (v : Fin m' × Fin n' → EuclideanSpace ℝ (Fin 2)) (z : Fin m' × Fin n' → ℝ)
    (y : SplitStackIdx m' n' → ℝ) :
    dotProduct (packStack q v z) y =
      (∑ p, ⟪q p, stackProjQ y p⟫_ℝ) + (∑ p, ⟪v p, stackProjV y p⟫_ℝ) +
        dotProduct z (stackProjZ y) := by
  simp only [dotProduct, Fintype.sum_sum_type, packStack, Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_prod_type (α₁ := Fin m' × Fin n') (α₂ := Fin 4),
    Fintype.sum_prod_type (α₁ := Fin m' × Fin n') (α₂ := Fin 2)]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, stackProjQ,
    stackProjV, stackProjZ, add_assoc]
  congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma transpose_splitStackMat_mulVec (y : SplitStackIdx m n → ℝ) :
    splitStackMatᵀ *ᵥ y =
      discreteDiv2 (stackProjQ y) - discreteDiv (stackProjV y) + stackProjZ y := by
  suffices h : ∀ g, dotProduct (splitStackMatᵀ *ᵥ y) g =
      dotProduct (discreteDiv2 (stackProjQ y) - discreteDiv (stackProjV y) + stackProjZ y) g by
    ext p; simpa [dotProduct] using h (fun q ↦ if q = p then 1 else 0)
  intro g
  have htr : dotProduct (splitStackMatᵀ *ᵥ y) g = dotProduct (splitStackMat *ᵥ g) y := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose splitStackMat,
      Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [htr, splitStackMat_mulVec_eq_packStack, dotProduct_packStack]
  have hQr : (∑ p, ⟪discreteHess g p, stackProjQ y p⟫_ℝ) =
      ∑ p, discreteDiv2 (stackProjQ y) p * g p := by
    rw [sum_discreteDiv2_mul_eq_inner_discreteHess]
    exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  have hVr : (∑ p, ⟪discreteGrad g p, stackProjV y p⟫_ℝ) =
      ∑ p, -discreteDiv (stackProjV y) p * g p := by
    rw [sum_neg_discreteDiv_mul_eq_inner_discreteGrad]
    exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  rw [hQr, hVr]; simp only [dotProduct, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_toLp_le_of_coord_abs_le {d : ℕ} (hd : d ≤ 4) {r : ℝ} (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin d)) (hcoord : ∀ l : Fin d, |v l| ≤ r / 4) : ‖v‖ ≤ r := by
  have hsq : ‖v‖ ^ 2 ≤ r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ l : Fin d, ‖v l‖ ^ 2 ≤ ∑ _l : Fin d, (r / 4) ^ 2 :=
      Finset.sum_le_sum fun l _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        exact sq_le_sq.mpr (by simpa [abs_of_pos (by linarith : 0 < r / 4)] using hcoord l)
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have hdR : (d : ℝ) ≤ 4 := by exact_mod_cast hd
    nlinarith [sq_nonneg (r / 4)]
  have habs := sq_le_sq.mp hsq; rwa [abs_of_nonneg (norm_nonneg v), abs_of_pos hr] at habs

private lemma single_pixel_subgrad_le {κ : Type*} [Fintype κ] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (w : κ → ℝ) (f₀ dual : κ → H)
    (hglobal : ∀ f : κ → H,
      (∑ r, w r * ‖f₀ r‖) + (∑ r, ⟪f r - f₀ r, dual r⟫_ℝ) ≤ ∑ r, w r * ‖f r‖)
    (p : κ) (u : H) : w p * ‖f₀ p‖ + ⟪u - f₀ p, dual p⟫_ℝ ≤ w p * ‖u‖ := by
  classical
  have hi := hglobal (Function.update f₀ p u)
  have h1 : (∑ r, ⟪Function.update f₀ p u r - f₀ r, dual r⟫_ℝ) = ⟪u - f₀ p, dual p⟫_ℝ := by
    rw [Finset.sum_eq_single p]; · simp
    · intro r _ hrp; simp [Function.update_of_ne hrp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have h2 : (∑ r, w r * ‖Function.update f₀ p u r‖) - (∑ r, w r * ‖f₀ r‖) =
      w p * ‖u‖ - w p * ‖f₀ p‖ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]; · simp
    · intro r _ hrp; simp [Function.update_of_ne hrp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  linarith

/-- **Unconditional KKT Multiplier Existence (Eq. `(3.17)`)**: for every global minimizer `gStar`
of `discreteHybridTVObj` (`0 ≤ ι`, `0 < α`, `0 ≤ lam`, `0 ≤ γ`, `0 ≤ ω ≤ 1`, `0 < μ₁, μ₂, μ₃`),
there exist dual multipliers `(bStar, cStar, dStar)` satisfying `IsSplitBregmanKKT`. -/
theorem exists_isSplitBregmanKKT
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {f ω : Fin m × Fin n → ℝ}
    {α lam γ ι μ₁ μ₂ μ₃ : ℝ} (hι : 0 ≤ ι) (hα : 0 < α) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    {gStar : Fin m × Fin n → ℝ}
    (hmin : ∀ g, discreteHybridTVObj A f ω α lam γ ι gStar ≤
      discreteHybridTVObj A f ω α lam γ ι g) :
    ∃ (bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
      (cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (dStar : Fin m × Fin n → ℝ),
      IsSplitBregmanKKT A f ω α lam γ ι μ₁ μ₂ μ₃
        gStar (discreteHess gStar) (discreteGrad gStar) gStar bStar cStar dStar := by
  have hgStar_mem : ∀ p, gStar p ∈ Set.Icc 0 ι :=
    mem_Icc_of_forall_discreteHybridTVObj_le hι hmin
  rcases eq_or_lt_of_le hι with rfl | hι_pos
  · have hg0 : gStar = 0 := by ext p; exact le_antisymm (hgStar_mem p).2 (hgStar_mem p).1
    let dStar : Fin m × Fin n → ℝ := -(μ₃⁻¹ * α) • (Aᵀ *ᵥ (A *ᵥ gStar - f))
    refine ⟨0, 0, dStar, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · have hdiv2_0 : discreteDiv2 (0 : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)) = 0 := by
        simpa using discreteDiv2_smul 0 (0 : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
      have hdiv_0 : discreteDiv (0 : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) = 0 := by
        simpa using discreteDiv_smul 0 (0 : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
      rw [hdiv2_0, hdiv_0, smul_zero, smul_zero, add_zero, sub_zero]; ext p; dsimp only [dStar]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      field_simp [hμ₃.ne']; ring
    · refine ⟨0, fun p ↦ ?_, fun p ↦ by simp⟩
      rw [hg0, show (0 : Fin m × Fin n → ℝ) = fun _ ↦ 0 from rfl, discreteHess_const,
        TauCeti.mem_subdifferential_coe_iff]
      intro u; change ‖(0 : EuclideanSpace ℝ (Fin 4))‖ + ⟪u - 0, 0⟫_ℝ ≤ ‖u‖; simp [norm_nonneg u]
    · refine ⟨0, fun p ↦ ?_, fun p ↦ by simp⟩
      rw [hg0, show (0 : Fin m × Fin n → ℝ) = fun _ ↦ 0 from rfl, discreteGrad_const,
        TauCeti.mem_subdifferential_coe_iff]
      intro u; change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ + ⟪u - 0, 0⟫_ℝ ≤ ‖u‖; simp [norm_nonneg u]
    · refine ⟨μ₃ • dStar, ?_, sub_self _⟩
      rw [TauCeti.mem_subdifferential_iff, boxIndicatorGrid_of_mem hgStar_mem]
      refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z ↦ ?_⟩
      by_cases hz : ∀ p, z p ∈ Set.Icc 0 0
      · have hz0 : z = gStar := by rw [hg0]; ext p; exact le_antisymm (hz p).2 (hz p).1
        rw [hz0, sub_self, boxIndicatorGrid_of_mem hgStar_mem]; simp
      · rw [boxIndicatorGrid_of_not_mem hz]; exact le_top
  · let L : Matrix (SplitStackIdx m n) (Fin m × Fin n) ℝ := splitStackMat
    let Gfin : (SplitStackIdx m n → ℝ) → ℝ := fun y ↦
      (∑ p, lam * (1 - ω p) * ‖stackProjQ y p‖) + (∑ p, γ * ω p * ‖stackProjV y p‖)
    let G : (SplitStackIdx m n → ℝ) → EReal := fun y ↦
      (Gfin y : EReal) + boxIndicatorGrid ι (stackProjZ y)
    have hbot : ∀ y, G y ≠ ⊥ := fun y ↦ by
      dsimp only [G]
      by_cases hz : ∀ p, stackProjZ y p ∈ Set.Icc 0 ι
      · rw [boxIndicatorGrid_of_mem hz, add_zero]; exact EReal.coe_ne_bot _
      · rw [boxIndicatorGrid_of_not_mem hz, EReal.coe_add_top]; simp
    have hconv : Convex ℝ {p : (SplitStackIdx m n → ℝ) × ℝ | G p.1 ≤ p.2} := by
      intro p₁ hp₁ p₂ hp₂ a c ha hc hac
      simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
      have hz₁ : ∀ q, stackProjZ p₁.1 q ∈ Set.Icc 0 ι := by
        by_contra hnot; dsimp only [G] at hp₁
        rw [boxIndicatorGrid_of_not_mem hnot, EReal.coe_add_top] at hp₁
        exact EReal.coe_ne_top _ (top_le_iff.mp hp₁)
      have hz₂ : ∀ q, stackProjZ p₂.1 q ∈ Set.Icc 0 ι := by
        by_contra hnot; dsimp only [G] at hp₂
        rw [boxIndicatorGrid_of_not_mem hnot, EReal.coe_add_top] at hp₂
        exact EReal.coe_ne_top _ (top_le_iff.mp hp₂)
      dsimp only [G] at hp₁ hp₂
      rw [boxIndicatorGrid_of_mem hz₁, add_zero, EReal.coe_le_coe_iff] at hp₁
      rw [boxIndicatorGrid_of_mem hz₂, add_zero, EReal.coe_le_coe_iff] at hp₂
      have hz_comb : ∀ q, stackProjZ (a • p₁.1 + c • p₂.1) q ∈ Set.Icc 0 ι := fun q ↦ by
        have h1 := hz₁ q; have h2 := hz₂ q; dsimp only [stackProjZ] at h1 h2 ⊢
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at h1 h2 ⊢
        exact ⟨by nlinarith [h1.1, h2.1],
          by nlinarith [h1.2, h2.2, show a * ι + c * ι = ι by linear_combination ι * hac]⟩
      change G (a • p₁.1 + c • p₂.1) ≤ ((a * p₁.2 + c * p₂.2 : ℝ) : EReal)
      dsimp only [G]; rw [boxIndicatorGrid_of_mem hz_comb, add_zero, EReal.coe_le_coe_iff]
      have hQ_le : ∑ p, lam * (1 - ω p) * ‖stackProjQ (a • p₁.1 + c • p₂.1) p‖ ≤
          a * (∑ p, lam * (1 - ω p) * ‖stackProjQ p₁.1 p‖) +
            c * (∑ p, lam * (1 - ω p) * ‖stackProjQ p₂.1 p‖) := by
        have heq : ∀ p, stackProjQ (a • p₁.1 + c • p₂.1) p =
            a • stackProjQ p₁.1 p + c • stackProjQ p₂.1 p := fun _ ↦ by ext l; rfl
        simp_rw [heq, mul_assoc]
        simpa [mul_assoc] using sum_weighted_norm_comb_le
          (fun p ↦ mul_nonneg hlam (sub_nonneg.mpr (hω p).2))
          (stackProjQ p₁.1) (stackProjQ p₂.1) ha hc
      have hV_le : ∑ p, γ * ω p * ‖stackProjV (a • p₁.1 + c • p₂.1) p‖ ≤
          a * (∑ p, γ * ω p * ‖stackProjV p₁.1 p‖) +
            c * (∑ p, γ * ω p * ‖stackProjV p₂.1 p‖) := by
        have heq : ∀ p, stackProjV (a • p₁.1 + c • p₂.1) p =
            a • stackProjV p₁.1 p + c • stackProjV p₂.1 p := fun _ ↦ by ext l; rfl
        simp_rw [heq, mul_assoc]
        simpa [mul_assoc] using sum_weighted_norm_comb_le (fun p ↦ mul_nonneg hγ (hω p).1)
          (stackProjV p₁.1) (stackProjV p₂.1) ha hc
      dsimp only [Gfin] at hp₁ hp₂ ⊢
      linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hc]
    have hqual : ∃ (x₀ : Fin m × Fin n → ℝ) (U : Set (SplitStackIdx m n → ℝ)) (B : ℝ),
        U ∈ 𝓝 (L *ᵥ x₀) ∧ ∀ y ∈ U, G y ≤ (B : EReal) := by
      let x₀ : Fin m × Fin n → ℝ := fun _ ↦ ι / 2
      let U : Set (SplitStackIdx m n → ℝ) := Set.pi Set.univ fun idx ↦
        Set.Ioo ((L *ᵥ x₀) idx - ι / 4) ((L *ᵥ x₀) idx + ι / 4)
      let B : ℝ := ∑ p : Fin m × Fin n, (lam * (1 - ω p) * ι + γ * ω p * ι)
      have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
      refine ⟨x₀, U, B, hU_open.mem_nhds (fun _ _ ↦ ⟨by linarith, by linarith⟩), fun y hy ↦ ?_⟩
      have hLx₀ : L *ᵥ x₀ = packStack 0 0 x₀ := by
        dsimp only [L]; rw [splitStackMat_mulVec_eq_packStack, discreteHess_const,
          discreteGrad_const]
      have hyZ : ∀ p, stackProjZ y p ∈ Set.Icc 0 ι := fun p ↦ by
        have hp : y (Sum.inr (Sum.inr p)) ∈
            Set.Ioo ((L *ᵥ x₀) (Sum.inr (Sum.inr p)) - ι / 4)
              ((L *ᵥ x₀) (Sum.inr (Sum.inr p)) + ι / 4) := hy (Sum.inr (Sum.inr p)) (Set.mem_univ _)
        rw [hLx₀] at hp; dsimp only [packStack, Sum.elim_inr, x₀, stackProjZ] at hp ⊢
        exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
      dsimp only [G]; rw [boxIndicatorGrid_of_mem hyZ, add_zero, EReal.coe_le_coe_iff]
      dsimp only [Gfin, B]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hQp : ‖stackProjQ y p‖ ≤ ι := norm_toLp_le_of_coord_abs_le le_rfl hι_pos _ fun l ↦ by
        have hpl : y (Sum.inl (p, l)) ∈
            Set.Ioo ((L *ᵥ x₀) (Sum.inl (p, l)) - ι / 4)
              ((L *ᵥ x₀) (Sum.inl (p, l)) + ι / 4) := hy (Sum.inl (p, l)) (Set.mem_univ _)
        rw [hLx₀] at hpl; dsimp only [packStack, Sum.elim_inl, Pi.zero_apply, PiLp.zero_apply,
          stackProjQ] at hpl ⊢
        exact abs_le.mpr ⟨by linarith [hpl.1], by linarith [hpl.2]⟩
      have hVp : ‖stackProjV y p‖ ≤ ι :=
        norm_toLp_le_of_coord_abs_le (by norm_num) hι_pos _ fun l ↦ by
          have hpl : y (Sum.inr (Sum.inl (p, l))) ∈
              Set.Ioo ((L *ᵥ x₀) (Sum.inr (Sum.inl (p, l))) - ι / 4)
                ((L *ᵥ x₀) (Sum.inr (Sum.inl (p, l))) + ι / 4) :=
            hy (Sum.inr (Sum.inl (p, l))) (Set.mem_univ _)
          rw [hLx₀] at hpl; dsimp only [packStack, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply,
            PiLp.zero_apply, stackProjV] at hpl ⊢
          exact abs_le.mpr ⟨by linarith [hpl.1], by linarith [hpl.2]⟩
      nlinarith [mul_le_mul_of_nonneg_left hQp (mul_nonneg hlam (sub_nonneg.mpr (hω p).2)),
        mul_le_mul_of_nonneg_left hVp (mul_nonneg hγ (hω p).1)]
    have hcomp_eq : ∀ g, admmCompositeObj A L f G α g = discreteHybridTVObj A f ω α lam γ ι g := by
      intro g
      have hsq : PaperLib.Matrix.vecL2NormSq (A *ᵥ g - f) = ∑ p, (f p - (A *ᵥ g) p) ^ 2 := by
        rw [PaperLib.Matrix.vecL2NormSq_def]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring
      rw [admmCompositeObj_def, hsq]; dsimp only [G, Gfin, L]
      rw [splitStackMat_mulVec_eq_packStack, stackProjQ_packStack, stackProjV_packStack,
        stackProjZ_packStack]
      by_cases hg : ∀ p, g p ∈ Set.Icc 0 ι
      · rw [discreteHybridTVObj_of_mem A f ω α lam γ hg, boxIndicatorGrid_of_mem hg, add_zero,
          ← EReal.coe_add, discreteHybridTVFiniteObj_apply, add_assoc]
      · rw [discreteHybridTVObj_of_not_mem A f ω α lam γ hg, boxIndicatorGrid_of_not_mem hg,
          EReal.coe_add_top, EReal.coe_add_top]
    obtain ⟨lamStar, hSaddle⟩ := exists_isAugLagSaddlePoint_of_bounded_nhds (β := 1)
      hbot hconv hqual hα.le zero_le_one (xStar := gStar)
      (fun g ↦ by rw [hcomp_eq, hcomp_eq]; exact hmin g)
    have hnorm := hSaddle.normal_eq
    have hsub_iff := ((TauCeti.mem_subdifferential_iff
      (dotPairing (SplitStackIdx m n))).mp (hSaddle.mem_subdifferential hbot hconv)).2.2
    let lamQ := stackProjQ lamStar; let lamV := stackProjV lamStar
    let varpiStar := stackProjZ lamStar
    have hpack_sub : ∀ (q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
        (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (z : Fin m × Fin n → ℝ),
        (∀ p, z p ∈ Set.Icc 0 ι) →
        ((∑ p, lam * (1 - ω p) * ‖discreteHess gStar p‖) +
            (∑ p, γ * ω p * ‖discreteGrad gStar p‖)) +
          ((∑ p, ⟪q p - discreteHess gStar p, lamQ p⟫_ℝ) +
            (∑ p, ⟪v p - discreteGrad gStar p, lamV p⟫_ℝ) +
            dotProduct (z - gStar) varpiStar) ≤
          (∑ p, lam * (1 - ω p) * ‖q p‖) + (∑ p, γ * ω p * ‖v p‖) := by
      intro q v z hz
      have hi := hsub_iff (packStack q v z)
      have hLstar : L *ᵥ gStar = packStack (discreteHess gStar) (discreteGrad gStar) gStar :=
        splitStackMat_mulVec_eq_packStack gStar
      have hdiff_pack : packStack q v z - L *ᵥ gStar =
          packStack (q - discreteHess gStar) (v - discreteGrad gStar) (z - gStar) := by
        rw [hLstar]; ext idx; rcases idx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rfl
      rw [hdiff_pack, dotPairing_apply, dotProduct_packStack, hLstar] at hi
      dsimp only [G, Gfin] at hi
      rwa [stackProjQ_packStack, stackProjV_packStack, stackProjZ_packStack,
        stackProjQ_packStack, stackProjV_packStack, stackProjZ_packStack,
        boxIndicatorGrid_of_mem hgStar_mem, boxIndicatorGrid_of_mem hz, add_zero, add_zero,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
    have hQ_pt : ∀ (p : Fin m × Fin n) (u : EuclideanSpace ℝ (Fin 4)),
        lam * (1 - ω p) * ‖discreteHess gStar p‖ + ⟪u - discreteHess gStar p, lamQ p⟫_ℝ ≤
          lam * (1 - ω p) * ‖u‖ := fun p u ↦
      single_pixel_subgrad_le (fun r ↦ lam * (1 - ω r)) (discreteHess gStar) lamQ (fun q ↦ by
        have hi := hpack_sub q (discreteGrad gStar) gStar hgStar_mem
        simp only [sub_self, inner_zero_left, Finset.sum_const_zero, zero_dotProduct,
          add_zero] at hi
        linarith) p u
    have hV_pt : ∀ (p : Fin m × Fin n) (u : EuclideanSpace ℝ (Fin 2)),
        γ * ω p * ‖discreteGrad gStar p‖ + ⟪u - discreteGrad gStar p, lamV p⟫_ℝ ≤
          γ * ω p * ‖u‖ := fun p u ↦
      single_pixel_subgrad_le (fun r ↦ γ * ω r) (discreteGrad gStar) lamV (fun v ↦ by
        have hi := hpack_sub (discreteHess gStar) v gStar hgStar_mem
        simp only [sub_self, inner_zero_left, Finset.sum_const_zero, zero_dotProduct,
          zero_add, add_zero] at hi
        linarith) p u
    have hZ_sub : varpiStar ∈
        TauCeti.subdifferential (gridDotPairing (Fin m × Fin n)) (boxIndicatorGrid ι) gStar := by
      rw [TauCeti.mem_subdifferential_iff, boxIndicatorGrid_of_mem hgStar_mem]
      refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z ↦ ?_⟩
      by_cases hz : ∀ p, z p ∈ Set.Icc 0 ι
      · have hi := hpack_sub (discreteHess gStar) (discreteGrad gStar) z hz
        simp only [sub_self, inner_zero_left, Finset.sum_const_zero, add_zero, zero_add] at hi
        rw [boxIndicatorGrid_of_mem hz, zero_add, gridDotPairing_apply, EReal.coe_nonpos]; linarith
      · rw [boxIndicatorGrid_of_not_mem hz]; exact le_top
    choose rStar hr_sub hr_eq using fun p ↦
      exists_norm_subgrad_of_scaled_le (mul_nonneg hlam (sub_nonneg.mpr (hω p).2))
        (discreteHess gStar p) (lamQ p) (hQ_pt p)
    choose sStar hs_sub hs_eq using fun p ↦
      exists_norm_subgrad_of_scaled_le (mul_nonneg hγ (hω p).1)
        (discreteGrad gStar p) (lamV p) (hV_pt p)
    let bStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 4) := μ₁⁻¹ • lamQ
    let cStar : Fin m × Fin n → EuclideanSpace ℝ (Fin 2) := μ₂⁻¹ • lamV
    let dStar : Fin m × Fin n → ℝ := μ₃⁻¹ • varpiStar
    refine ⟨bStar, cStar, dStar, ⟨rfl, rfl, rfl⟩, ?_,
      ⟨rStar, hr_sub, fun p ↦ ?_⟩, ⟨sStar, hs_sub, fun p ↦ ?_⟩, ⟨varpiStar, hZ_sub, ?_⟩⟩
    · dsimp only [L] at hnorm; rw [transpose_splitStackMat_mulVec] at hnorm
      have hb : μ₁ • discreteDiv2 bStar = discreteDiv2 lamQ := by
        rw [← discreteDiv2_smul]; dsimp only [bStar]; rw [smul_inv_smul₀ hμ₁.ne']
      have hc : μ₂ • discreteDiv cStar = discreteDiv lamV := by
        rw [← discreteDiv_smul]; dsimp only [cStar]; rw [smul_inv_smul₀ hμ₂.ne']
      have hd : μ₃ • dStar = varpiStar := smul_inv_smul₀ hμ₃.ne' varpiStar
      rw [hb, hc, hd]; ext p; have hp := congrFun hnorm p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hp ⊢; linarith
    · rw [hr_eq p]; dsimp only [bStar]; rw [Pi.smul_apply, smul_inv_smul₀ hμ₁.ne', sub_self]
    · rw [hs_eq p]; dsimp only [cStar]; rw [Pi.smul_apply, smul_inv_smul₀ hμ₂.ne', sub_self]
    · dsimp only [dStar]; rw [smul_inv_smul₀ hμ₃.ne', sub_self]

end KKTSystemAndExistence

end Papers.arxiv_1605_09116
