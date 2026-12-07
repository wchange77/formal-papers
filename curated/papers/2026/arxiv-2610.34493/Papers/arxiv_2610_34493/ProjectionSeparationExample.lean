module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_34493.IdentificationAndSeparation

/-!
# Strict Decision Separation Without Risk-Value Recovery (Proposition 1)

Formalization of Proposition 1,
Appendix A.1, and the 35-query `M = 8` witness of Ahadi and Paynabar,
*Certifying Distributionally Robust Decisions from Projection Observations*
(`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493v1>):

1. **Two-decision `M ≥ 2` projection family**:
   `sepVec₁`, `sepVec₂`, `sepDecFeature`, `sepQuery`, `sepMean`, `sepCov`, `sepClass`,
   `posSemidef_sepCov_iff` (`(sepCov B s).PosSemidef ↔ s ∈ [-0.2, 0.2]`), `projVar_sepVec₁`, and
   `projVar_sepVec₂`.
2. **Closed-form contrast and exact decision margins**:
   `sepContrast`, `strictAntiOn_sepContrast`, `sepMargin_two` (`Δ_S(a₂) = 0.8 (0.8 - b)`), and
   `sepMargin_one` (`Δ_S(a₁) = 0.8 (b - 1.2)`).
3. **Separation witnesses (`\label{prop:strictly-weaker}`, line 226)**:
   `sep_decisionVars_not_identified`, `isStrictlyDecisionSeparating_sep_of_lt` (`b < 0.8`),
   `isStrictlyDecisionSeparating_sep_of_gt` (`1.2 < b`), `sep_b_zero_four_witness` (`b = 0.4`
   strict separation with margin `0.32` without contrast-value sufficiency),
   `sep_b_zero_nine_witness` (`b = 0.9` indistinguishable models with opposite unique optima
   `{a₂}` vs `{a₁}`), and `sepWitness35_indistinguishable` (35-query `M = 8` witness).

## Main declarations

- `Papers.arxiv_2610_34493.posSemidef_sepCov_iff`,
  `Papers.arxiv_2610_34493.projVar_sepVec₁`,
  `Papers.arxiv_2610_34493.projVar_sepVec₂`,
  `Papers.arxiv_2610_34493.sepContrast`,
  `Papers.arxiv_2610_34493.strictAntiOn_sepContrast`,
  `Papers.arxiv_2610_34493.sepMargin_two`,
  `Papers.arxiv_2610_34493.sepMargin_one`,
  `Papers.arxiv_2610_34493.sep_decisionVars_not_identified`,
  `Papers.arxiv_2610_34493.isStrictlyDecisionSeparating_sep_of_lt`,
  `Papers.arxiv_2610_34493.isStrictlyDecisionSeparating_sep_of_gt`,
  `Papers.arxiv_2610_34493.sep_b_zero_four_witness`,
  `Papers.arxiv_2610_34493.sep_b_zero_nine_witness`,
  `Papers.arxiv_2610_34493.sepWitness35_indistinguishable`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`):

- Section 4.2 (`\label{prop:strictly-weaker}`, lines 209–226) and Appendix A.1
  (`\label{app:proof1}`, lines 800–817): Proposition 1, and the
  35-query `M = 8` witness.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_34493

section PropositionOne

/-- First decision feature `a₁ = e₀ + 0.2 e₁` in `ℝ^M` (`M ≥ 2`). -/
def sepVec₁ {M : ℕ} (hm : 2 ≤ M) : EuclideanSpace ℝ (Fin M) :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
    (0.2 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

/-- Second decision feature `a₂ = 0.2 e₀ + e₁` in `ℝ^M` (`M ≥ 2`). -/
def sepVec₂ {M : ℕ} (hm : 2 ≤ M) : EuclideanSpace ℝ (Fin M) :=
  (0.2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
    EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

/-- Two-decision feature map `0 ↦ a₁`, `1 ↦ a₂` for Proposition 1. -/
def sepDecFeature {M : ℕ} (hm : 2 ≤ M) : Fin 2 → EuclideanSpace ℝ (Fin M) :=
  fun x ↦ if x = 0 then sepVec₁ hm else sepVec₂ hm

@[simp]
theorem sepDecFeature_zero {M : ℕ} (hm : 2 ≤ M) : sepDecFeature hm 0 = sepVec₁ hm := by
  simp [sepDecFeature]

@[simp]
theorem sepDecFeature_one {M : ℕ} (hm : 2 ≤ M) : sepDecFeature hm 1 = sepVec₂ hm := by
  simp [sepDecFeature]

/-- Coordinate query map querying `{e₀, e₁}` in `ℝ^M` (`M ≥ 2`). -/
def sepQuery {M : ℕ} (hm : 2 ≤ M) : Fin 2 → EuclideanSpace ℝ (Fin M) :=
  fun q ↦ if q = 0 then EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    else EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

@[simp]
theorem sepQuery_zero {M : ℕ} (hm : 2 ≤ M) :
    sepQuery hm 0 = EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  simp [sepQuery]

@[simp]
theorem sepQuery_one {M : ℕ} (hm : 2 ≤ M) :
    sepQuery hm 1 = EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  simp [sepQuery]

/-- Reference mean vector `μ = b • e₁` (`μ₀ = 0`, `μ₁ = b`). -/
def sepMean {M : ℕ} (hm : 2 ≤ M) (b : ℝ) : EuclideanSpace ℝ (Fin M) :=
  b • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

/-- Block-diagonal covariance matrix with `2 × 2` leading block `[[1, s], [s, 0.04]]` and fixed
remaining block `B` on coordinates `≥ 2`. -/
def sepCov {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (s : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1
    else if i.1 = 1 ∧ j.1 = 1 then 0.04
    else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then s
    else if 2 ≤ i.1 ∧ 2 ≤ j.1 then B i j
    else 0

/-- Admissible model class `Θ` of block-diagonal PSD covariance models with fixed `≥ 2`
block `B`. -/
def sepClass {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) :
    Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :=
  {θ | θ.2.PosSemidef ∧
    (∀ i j : Fin M, (i.1 < 2 ↔ 2 ≤ j.1) → θ.2 i j = 0) ∧
    (∀ i j : Fin M, 2 ≤ i.1 → 2 ≤ j.1 → θ.2 i j = B i j)}

@[simp]
theorem mem_sepClass_iff {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    θ ∈ sepClass B ↔
      θ.2.PosSemidef ∧
      (∀ i j : Fin M, (i.1 < 2 ↔ 2 ≤ j.1) → θ.2 i j = 0) ∧
      (∀ i j : Fin M, 2 ≤ i.1 → 2 ≤ j.1 → θ.2 i j = B i j) := by
  rfl

private lemma sepCov_isHermitian {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.IsHermitian) (s : ℝ) : (sepCov B s).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, sepCov, Matrix.of_apply]
  split_ifs <;> first | rfl | omega | exact hB.apply i j

private lemma sepCov_quad_eq {M : ℕ} (hm : 2 ≤ M) (B : Matrix (Fin M) (Fin M) ℝ) (s : ℝ)
    (x : Fin M → ℝ) :
    let i₀ : Fin M := ⟨0, by omega⟩
    let i₁ : Fin M := ⟨1, by omega⟩
    let xTail : Fin M → ℝ := fun i ↦ if 2 ≤ i.1 then x i else 0
    x ⬝ᵥ (sepCov B s) *ᵥ x =
      (x i₀ + s * x i₁) ^ 2 + (0.04 - s ^ 2) * x i₁ ^ 2 + xTail ⬝ᵥ B *ᵥ xTail := by
  intro i₀ i₁ xTail
  let S₂ : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ 2 ≤ i.1)
  have hdisj0 : i₀ ∉ insert i₁ S₂ := by simp [i₀, i₁, S₂]
  have hdisj1 : i₁ ∉ S₂ := by simp [i₁, S₂]
  have huniv : Finset.univ = insert i₀ (insert i₁ S₂) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, i₀, i₁, S₂,
      Fin.ext_iff, true_iff]
    omega
  have hsplit : ∀ f : Fin M → ℝ,
      ∑ i : Fin M, f i = f i₀ + f i₁ + ∑ i ∈ S₂, f i := by
    intro f
    rw [huniv, Finset.sum_insert hdisj0, Finset.sum_insert hdisj1]
    ring
  have hsum_sep : x ⬝ᵥ (sepCov B s) *ᵥ x =
      (x i₀) ^ 2 + 2 * s * x i₀ * x i₁ + 0.04 * (x i₁) ^ 2 +
        ∑ i ∈ S₂, ∑ j ∈ S₂, x i * (B i j * x j) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [hsplit]
    have h0 : x i₀ * ∑ j : Fin M, sepCov B s i₀ j * x j =
        (x i₀) ^ 2 + s * x i₀ * x i₁ := by
      rw [hsplit]
      have hz : ∑ j ∈ S₂, sepCov B s i₀ j * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
        have hzero : sepCov B s i₀ j = 0 := by
          simp only [sepCov, Matrix.of_apply, i₀]
          split_ifs <;> first | rfl | omega
        rw [hzero, zero_mul]
      have h00 : sepCov B s i₀ i₀ = 1 := by simp [sepCov, i₀]
      have h01 : sepCov B s i₀ i₁ = s := by simp [sepCov, i₀, i₁]
      rw [hz, h00, h01]
      ring
    have h1 : x i₁ * ∑ j : Fin M, sepCov B s i₁ j * x j =
        s * x i₀ * x i₁ + 0.04 * (x i₁) ^ 2 := by
      rw [hsplit]
      have hz : ∑ j ∈ S₂, sepCov B s i₁ j * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
        have hzero : sepCov B s i₁ j = 0 := by
          simp only [sepCov, Matrix.of_apply, i₁]
          split_ifs <;> first | rfl | omega
        rw [hzero, zero_mul]
      have h10 : sepCov B s i₁ i₀ = s := by simp [sepCov, i₀, i₁]
      have h11 : sepCov B s i₁ i₁ = 0.04 := by simp [sepCov, i₁]
      rw [hz, h10, h11]
      ring
    have htail : ∑ i ∈ S₂, x i * ∑ j : Fin M, sepCov B s i j * x j =
        ∑ i ∈ S₂, ∑ j ∈ S₂, x i * (B i j * x j) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hinner : ∑ j : Fin M, sepCov B s i j * x j =
          sepCov B s i i₀ * x i₀ + sepCov B s i i₁ * x i₁ +
            ∑ j ∈ S₂, sepCov B s i j * x j := hsplit _
      have hz0 : sepCov B s i i₀ = 0 := by
        simp only [sepCov, Matrix.of_apply, i₀]
        split_ifs <;> first | rfl | omega
      have hz1 : sepCov B s i i₁ = 0 := by
        simp only [sepCov, Matrix.of_apply, i₁]
        split_ifs <;> first | rfl | omega
      rw [hinner, hz0, hz1, zero_mul, zero_mul, zero_add, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
      have hBij : sepCov B s i j = B i j := by
        simp only [sepCov, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      rw [hBij]
    rw [h0, h1, htail]
    ring
  have hsum_B : xTail ⬝ᵥ B *ᵥ xTail = ∑ i ∈ S₂, ∑ j ∈ S₂, x i * (B i j * x j) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [hsplit]
    have hx0 : xTail i₀ = 0 := by simp [xTail, i₀]
    have hx1 : xTail i₁ = 0 := by simp [xTail, i₁]
    rw [hx0, hx1, zero_mul, zero_mul, zero_add, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hxi : xTail i = x i := by simp [xTail, hi2]
    have hinner : ∑ j : Fin M, B i j * xTail j =
        B i i₀ * xTail i₀ + B i i₁ * xTail i₁ + ∑ j ∈ S₂, B i j * xTail j := hsplit _
    rw [hxi, hinner, hx0, hx1, mul_zero, mul_zero, zero_add, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
    have hxj : xTail j = x j := by simp [xTail, hj2]
    rw [hxj]
  rw [hsum_sep, hsum_B]
  ring

private lemma mem_Icc_of_posSemidef_sepCov {M : ℕ} (hm : 2 ≤ M)
    {B : Matrix (Fin M) (Fin M) ℝ} {s : ℝ} (hs : (sepCov B s).PosSemidef) :
    s ∈ Set.Icc (-0.2 : ℝ) 0.2 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hs
  let xNeg : Fin M → ℝ := fun i ↦ if i.1 = 0 then 0.2 else if i.1 = 1 then -1 else 0
  let xPos : Fin M → ℝ := fun i ↦ if i.1 = 0 then 0.2 else if i.1 = 1 then 1 else 0
  have h1 := hs.2 xNeg
  have h2 := hs.2 xPos
  simp only [star_trivial] at h1 h2
  rw [sepCov_quad_eq hm B s xNeg] at h1
  rw [sepCov_quad_eq hm B s xPos] at h2
  have htail1 : (fun i : Fin M ↦ if 2 ≤ i.1 then xNeg i else 0) = 0 := by
    ext i
    simp only [xNeg, Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  have htail2 : (fun i : Fin M ↦ if 2 ≤ i.1 then xPos i else 0) = 0 := by
    ext i
    simp only [xPos, Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  rw [htail1, Matrix.mulVec_zero, dotProduct_zero, add_zero] at h1
  rw [htail2, Matrix.mulVec_zero, dotProduct_zero, add_zero] at h2
  have hxN0 : xNeg ⟨0, by omega⟩ = 0.2 := by simp [xNeg]
  have hxN1 : xNeg ⟨1, by omega⟩ = -1 := by simp [xNeg]
  have hxP0 : xPos ⟨0, by omega⟩ = 0.2 := by simp [xPos]
  have hxP1 : xPos ⟨1, by omega⟩ = 1 := by simp [xPos]
  rw [hxN0, hxN1] at h1
  rw [hxP0, hxP1] at h2
  refine ⟨by linarith, by linarith⟩

/-- Positive semidefiniteness characterization for `sepCov`:
when `B` is positive semidefinite, `(sepCov B s).PosSemidef ↔ s ∈ [-0.2, 0.2]`. -/
theorem posSemidef_sepCov_iff {M : ℕ} (hm : 2 ≤ M) {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosSemidef) (s : ℝ) :
    (sepCov B s).PosSemidef ↔ s ∈ Set.Icc (-0.2 : ℝ) 0.2 := by
  refine ⟨mem_Icc_of_posSemidef_sepCov hm, fun hs ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨sepCov_isHermitian hB.isHermitian s, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [sepCov_quad_eq hm B s x]
  have hs2 : 0 ≤ 0.04 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hBquad : 0 ≤ (fun i : Fin M ↦ if 2 ≤ i.1 then x i else 0) ⬝ᵥ
      B *ᵥ (fun i : Fin M ↦ if 2 ≤ i.1 then x i else 0) := by
    simpa [star_trivial] using hB.dotProduct_mulVec_nonneg _
  nlinarith [sq_nonneg (x ⟨0, by omega⟩ + s * x ⟨1, by omega⟩), sq_nonneg (x ⟨1, by omega⟩)]

/-- Closed-form pairwise risk contrast `d_b(s) = R_θ(a₁) - R_θ(a₂)` in Proposition 1. -/
def sepContrast (b s : ℝ) : ℝ :=
  -0.8 * b + Real.sqrt (1.0016 + 0.4 * s) - Real.sqrt (0.08 + 0.4 * s)

theorem sepContrast_def (b s : ℝ) :
    sepContrast b s =
      -0.8 * b + Real.sqrt (1.0016 + 0.4 * s) - Real.sqrt (0.08 + 0.4 * s) := by
  rfl

/-- Elementary monotonicity: `s ↦ sepContrast b s` is strictly
antitone on `[-0.2, 0.2]`. -/
theorem strictAntiOn_sepContrast (b : ℝ) :
    StrictAntiOn (sepContrast b) (Set.Icc (-0.2 : ℝ) 0.2) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  let v₁₁ : ℝ := 1.0016 + 0.4 * s₁
  let v₁₂ : ℝ := 1.0016 + 0.4 * s₂
  let v₂₁ : ℝ := 0.08 + 0.4 * s₁
  let v₂₂ : ℝ := 0.08 + 0.4 * s₂
  have hv₁₁ : 0 < v₁₁ := by dsimp [v₁₁]; linarith [hs₁.1]
  have hv₂₁ : 0 ≤ v₂₁ := by dsimp [v₂₁]; linarith [hs₁.1]
  have hv₂₂ : 0 < v₂₂ := by dsimp [v₂₂]; linarith [hs₁.1, hlt]
  have hv₁₂ : 0 < v₁₂ := by dsimp [v₁₂]; linarith [hs₁.1, hlt]
  have h1_lt : v₁₁ < v₁₂ := by dsimp [v₁₁, v₁₂]; linarith
  have h2_lt : v₂₁ < v₂₂ := by dsimp [v₂₁, v₂₂]; linarith
  have hgap1 : v₂₁ < v₁₁ := by dsimp [v₂₁, v₁₁]; linarith
  have hgap2 : v₂₂ < v₁₂ := by dsimp [v₂₂, v₁₂]; linarith
  have hsq1 : Real.sqrt v₁₁ < Real.sqrt v₁₂ := Real.sqrt_lt_sqrt hv₁₁.le h1_lt
  have hsq2 : Real.sqrt v₂₁ < Real.sqrt v₂₂ := Real.sqrt_lt_sqrt hv₂₁ h2_lt
  have hsq_gap1 : Real.sqrt v₂₁ < Real.sqrt v₁₁ := Real.sqrt_lt_sqrt hv₂₁ hgap1
  have hsq_gap2 : Real.sqrt v₂₂ < Real.sqrt v₁₂ := Real.sqrt_lt_sqrt hv₂₂.le hgap2
  have hden_pos : 0 < Real.sqrt v₂₂ + Real.sqrt v₂₁ :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hv₂₂) (Real.sqrt_nonneg _)
  have hden_lt : Real.sqrt v₂₂ + Real.sqrt v₂₁ < Real.sqrt v₁₂ + Real.sqrt v₁₁ :=
    add_lt_add hsq_gap2 hsq_gap1
  have hnum_pos : 0 < 0.4 * (s₂ - s₁) := by linarith
  have hdiff1 : Real.sqrt v₁₂ - Real.sqrt v₁₁ =
      (0.4 * (s₂ - s₁)) / (Real.sqrt v₁₂ + Real.sqrt v₁₁) := by
    have hne : Real.sqrt v₁₂ + Real.sqrt v₁₁ ≠ 0 := (hden_pos.trans hden_lt).ne'
    apply (eq_div_iff hne).mpr
    have hsq11 : Real.sqrt v₁₁ ^ 2 = v₁₁ := Real.sq_sqrt hv₁₁.le
    have hsq12 : Real.sqrt v₁₂ ^ 2 = v₁₂ := Real.sq_sqrt hv₁₂.le
    calc (Real.sqrt v₁₂ - Real.sqrt v₁₁) * (Real.sqrt v₁₂ + Real.sqrt v₁₁)
        = Real.sqrt v₁₂ ^ 2 - Real.sqrt v₁₁ ^ 2 := by ring
      _ = v₁₂ - v₁₁ := by rw [hsq12, hsq11]
      _ = 0.4 * (s₂ - s₁) := by dsimp [v₁₂, v₁₁]; ring
  have hdiff2 : Real.sqrt v₂₂ - Real.sqrt v₂₁ =
      (0.4 * (s₂ - s₁)) / (Real.sqrt v₂₂ + Real.sqrt v₂₁) := by
    have hne : Real.sqrt v₂₂ + Real.sqrt v₂₁ ≠ 0 := hden_pos.ne'
    apply (eq_div_iff hne).mpr
    have hsq21 : Real.sqrt v₂₁ ^ 2 = v₂₁ := Real.sq_sqrt hv₂₁
    have hsq22 : Real.sqrt v₂₂ ^ 2 = v₂₂ := Real.sq_sqrt hv₂₂.le
    calc (Real.sqrt v₂₂ - Real.sqrt v₂₁) * (Real.sqrt v₂₂ + Real.sqrt v₂₁)
        = Real.sqrt v₂₂ ^ 2 - Real.sqrt v₂₁ ^ 2 := by ring
      _ = v₂₂ - v₂₁ := by rw [hsq22, hsq21]
      _ = 0.4 * (s₂ - s₁) := by dsimp [v₂₂, v₂₁]; ring
  have hfrac : Real.sqrt v₁₂ - Real.sqrt v₁₁ < Real.sqrt v₂₂ - Real.sqrt v₂₁ := by
    rw [hdiff1, hdiff2]
    exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt
  simp only [sepContrast_def]
  change -0.8 * b + Real.sqrt v₁₂ - Real.sqrt v₂₂ < -0.8 * b + Real.sqrt v₁₁ - Real.sqrt v₂₁
  linarith

private lemma single_coord_eq {M : ℕ} (i k : Fin M) :
    (EuclideanSpace.single i (1 : ℝ)) k = if k = i then 1 else 0 := by
  change (Pi.single i (1 : ℝ) : Fin M → ℝ) k = if k = i then 1 else 0
  rw [Pi.single_apply]

private lemma projMean_combo {M : ℕ} (hm : 2 ≤ M) (μ : EuclideanSpace ℝ (Fin M)) (a b : ℝ) :
    projMean μ (a • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      b • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)) =
      a * μ ⟨0, by omega⟩ + b * μ ⟨1, by omega⟩ := by
  rw [projMean_add_right, projMean_smul_right, projMean_smul_right,
    projMean_apply, projMean_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp

private lemma projVar_combo {M : ℕ} (hm : 2 ≤ M) (S : Matrix (Fin M) (Fin M) ℝ) (a b : ℝ) :
    projVar S (a • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      b • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)) =
      a ^ 2 * S ⟨0, by omega⟩ ⟨0, by omega⟩ +
        a * b * (S ⟨0, by omega⟩ ⟨1, by omega⟩ + S ⟨1, by omega⟩ ⟨0, by omega⟩) +
        b ^ 2 * S ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  let i₀ : Fin M := ⟨0, by omega⟩
  let i₁ : Fin M := ⟨1, by omega⟩
  let w := a • EuclideanSpace.single i₀ (1 : ℝ) + b • EuclideanSpace.single i₁ (1 : ℝ)
  have hw : ∀ k : Fin M, (WithLp.ofLp w) k =
      a * (if k = i₀ then 1 else 0) + b * (if k = i₁ then 1 else 0) := by
    intro k
    simp only [w, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      single_coord_eq]
  have hcol : ∀ r : Fin M, (S *ᵥ WithLp.ofLp w) r = a * S r i₀ + b * S r i₁ := by
    intro r
    change ∑ k : Fin M, S r k * (WithLp.ofLp w) k = _
    simp_rw [hw]
    simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [projVar_apply]
  change ∑ r : Fin M, (WithLp.ofLp w) r * (S *ᵥ WithLp.ofLp w) r = _
  simp_rw [hw, hcol]
  simp only [add_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Decision variance formula `V₁(s) = 1.0016 + 0.4 s` for `a₁` in Proposition 1. -/
theorem projVar_sepVec₁ {M : ℕ} (hm : 2 ≤ M) (B : Matrix (Fin M) (Fin M) ℝ) (s : ℝ) :
    projVar (sepCov B s) (sepVec₁ hm) = 1.0016 + 0.4 * s := by
  have hv : sepVec₁ hm = (1 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      (0.2 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
    simp [sepVec₁]
  rw [hv, projVar_combo hm (sepCov B s) 1 0.2]
  have h00 : sepCov B s ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [sepCov]
  have h11 : sepCov B s ⟨1, by omega⟩ ⟨1, by omega⟩ = 0.04 := by simp [sepCov]
  have h01 : sepCov B s ⟨0, by omega⟩ ⟨1, by omega⟩ = s := by simp [sepCov]
  have h10 : sepCov B s ⟨1, by omega⟩ ⟨0, by omega⟩ = s := by simp [sepCov]
  rw [h00, h11, h01, h10]
  ring

/-- Decision variance formula `V₂(s) = 0.08 + 0.4 s` for `a₂` in Proposition 1. -/
theorem projVar_sepVec₂ {M : ℕ} (hm : 2 ≤ M) (B : Matrix (Fin M) (Fin M) ℝ) (s : ℝ) :
    projVar (sepCov B s) (sepVec₂ hm) = 0.08 + 0.4 * s := by
  have hv : sepVec₂ hm = (0.2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      (1 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
    simp [sepVec₂]
  rw [hv, projVar_combo hm (sepCov B s) 0.2 1]
  have h00 : sepCov B s ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [sepCov]
  have h11 : sepCov B s ⟨1, by omega⟩ ⟨1, by omega⟩ = 0.04 := by simp [sepCov]
  have h01 : sepCov B s ⟨0, by omega⟩ ⟨1, by omega⟩ = s := by simp [sepCov]
  have h10 : sepCov B s ⟨1, by omega⟩ ⟨0, by omega⟩ = s := by simp [sepCov]
  rw [h00, h11, h01, h10]
  ring

private lemma droRisk_sep_diff_eq {M : ℕ} (hm : 2 ≤ M) (B : Matrix (Fin M) (Fin M) ℝ)
    (b s : ℝ) :
    droRisk 1 (sepMean hm b) (sepCov B s) (sepDecFeature hm 0) -
      droRisk 1 (sepMean hm b) (sepCov B s) (sepDecFeature hm 1) = sepContrast b s := by
  have hmean0 : (sepMean hm b) ⟨0, by omega⟩ = 0 := by
    simp only [sepMean, PiLp.smul_apply, smul_eq_mul, single_coord_eq]
    split_ifs with h
    · exfalso
      have := congrArg Fin.val h
      norm_num at this
    · ring
  have hmean1 : (sepMean hm b) ⟨1, by omega⟩ = b := by
    simp [sepMean]
  have hm1 : projMean (sepMean hm b) (sepVec₁ hm) = 0.2 * b := by
    have hv : sepVec₁ hm = (1 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        (0.2 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
      simp [sepVec₁]
    rw [hv, projMean_combo hm, hmean0, hmean1]
    ring
  have hm2 : projMean (sepMean hm b) (sepVec₂ hm) = b := by
    have hv : sepVec₂ hm = (0.2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        (1 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
      simp [sepVec₂]
    rw [hv, projMean_combo hm, hmean0, hmean1]
    ring
  simp only [sepDecFeature_zero, sepDecFeature_one, droRisk_def, hm1, hm2,
    projVar_sepVec₁, projVar_sepVec₂, sepContrast_def, one_mul]
  ring

private lemma sepModel_mem_fiber {M : ℕ} (hm : 2 ≤ M) {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosSemidef) (b s sstar : ℝ) (hs : s ∈ Set.Icc (-0.2 : ℝ) 0.2) :
    (sepMean hm b, sepCov B s) ∈
      fiber (sepQuery hm) Set.univ (sepClass B) (sepMean hm b, sepCov B sstar) := by
  rw [mem_fiber_iff, mem_sepClass_iff]
  refine ⟨⟨(posSemidef_sepCov_iff hm hB s).mpr hs, ?_, ?_⟩, ?_⟩
  · intro i j hij
    simp only [sepCov, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  · intro i j hi hj
    simp only [sepCov, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  · funext q
    rcases q with ⟨q, hq⟩
    simp only [obsMap_apply, queryMean_def, queryVar_def, Prod.mk.injEq, true_and]
    fin_cases q
    · simp only [Fin.zero_eta, sepQuery_zero]
      have hv0 := projVar_combo hm (sepCov B s) 1 0
      have hv0' := projVar_combo hm (sepCov B sstar) 1 0
      simp only [one_smul, zero_smul, add_zero] at hv0 hv0'
      rw [hv0, hv0']
      have h00 : sepCov B s ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [sepCov]
      have h00' : sepCov B sstar ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [sepCov]
      rw [h00, h00']
      ring
    · simp only [Fin.mk_one, sepQuery_one]
      have hv1 := projVar_combo hm (sepCov B s) 0 1
      have hv1' := projVar_combo hm (sepCov B sstar) 0 1
      simp only [zero_smul, one_smul, zero_add] at hv1 hv1'
      rw [hv1, hv1']
      have h11 : sepCov B s ⟨1, by omega⟩ ⟨1, by omega⟩ = 0.04 := by simp [sepCov]
      have h11' : sepCov B sstar ⟨1, by omega⟩ ⟨1, by omega⟩ = 0.04 := by simp [sepCov]
      rw [h11, h11']
      ring

private lemma droRisk_sepContrast_of_mem_fiber {M : ℕ} (hm : 2 ≤ M)
    {B : Matrix (Fin M) (Fin M) ℝ} (b sstar : ℝ)
    {θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ : θ ∈ fiber (sepQuery hm) Set.univ (sepClass B) (sepMean hm b, sepCov B sstar)) :
    ∃ s ∈ Set.Icc (-0.2 : ℝ) 0.2,
      droRisk 1 θ.1 θ.2 (sepDecFeature hm 0) - droRisk 1 θ.1 θ.2 (sepDecFeature hm 1) =
        sepContrast b s := by
  rw [mem_fiber_iff, mem_sepClass_iff] at hθ
  rcases hθ with ⟨⟨hpsd, hblock, htail⟩, hobs⟩
  have h0 := congr_fun hobs ⟨0, Set.mem_univ _⟩
  have h1 := congr_fun hobs ⟨1, Set.mem_univ _⟩
  simp only [obsMap_apply, queryMean_def, queryVar_def, sepQuery_zero, sepQuery_one,
    Prod.mk.injEq] at h0 h1
  have hmean0 : θ.1 ⟨0, by omega⟩ = 0 := by
    have ha := projMean_combo hm θ.1 1 0
    have hb := projMean_combo hm (sepMean hm b) 1 0
    simp only [one_smul, zero_smul, add_zero] at ha hb
    rw [← one_mul (θ.1 ⟨0, by omega⟩), ← add_zero (1 * θ.1 ⟨0, by omega⟩),
      ← zero_mul (θ.1 ⟨1, by omega⟩), ← ha, h0.1, hb]
    have hs0 : (sepMean hm b) ⟨0, by omega⟩ = 0 := by
      simp only [sepMean, PiLp.smul_apply, smul_eq_mul, single_coord_eq]
      split_ifs with h
      · exfalso
        have := congrArg Fin.val h
        norm_num at this
      · ring
    rw [hs0]
    ring
  have hmean1 : θ.1 ⟨1, by omega⟩ = b := by
    have ha := projMean_combo hm θ.1 0 1
    have hb := projMean_combo hm (sepMean hm b) 0 1
    simp only [zero_smul, one_smul, zero_add] at ha hb
    rw [← one_mul (θ.1 ⟨1, by omega⟩), ← zero_add (1 * θ.1 ⟨1, by omega⟩),
      ← zero_mul (θ.1 ⟨0, by omega⟩), ← ha, h1.1, hb]
    have hs1 : (sepMean hm b) ⟨1, by omega⟩ = b := by simp [sepMean]
    rw [hs1]
    ring
  have hcov00 : θ.2 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    have ha := projVar_combo hm θ.2 1 0
    have hb := projVar_combo hm (sepCov B sstar) 1 0
    simp only [one_smul, zero_smul, add_zero] at ha hb
    have ha' : projVar θ.2 (EuclideanSpace.single ⟨0, by omega⟩ 1) =
        θ.2 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [ha]
      ring
    have hb' : projVar (sepCov B sstar) (EuclideanSpace.single ⟨0, by omega⟩ 1) = 1 := by
      rw [hb]
      have hc : sepCov B sstar ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [sepCov]
      rw [hc]
      ring
    rw [← ha', h0.2, hb']
  have hcov11 : θ.2 ⟨1, by omega⟩ ⟨1, by omega⟩ = 0.04 := by
    have ha := projVar_combo hm θ.2 0 1
    have hb := projVar_combo hm (sepCov B sstar) 0 1
    simp only [zero_smul, one_smul, zero_add] at ha hb
    have ha' : projVar θ.2 (EuclideanSpace.single ⟨1, by omega⟩ 1) =
        θ.2 ⟨1, by omega⟩ ⟨1, by omega⟩ := by
      rw [ha]
      ring
    have hb' : projVar (sepCov B sstar) (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0.04 := by
      rw [hb]
      have hc : sepCov B sstar ⟨1, by omega⟩ ⟨1, by omega⟩ = 0.04 := by simp [sepCov]
      rw [hc]
      ring
    rw [← ha', h1.2, hb']
  let s := θ.2 ⟨0, by omega⟩ ⟨1, by omega⟩
  have hsymm : θ.2 ⟨1, by omega⟩ ⟨0, by omega⟩ = s := by
    have h := hpsd.isHermitian.apply ⟨0, by omega⟩ ⟨1, by omega⟩
    simpa [s, star_trivial] using h
  have heq : θ.2 = sepCov B s := by
    ext i j
    simp only [sepCov, Matrix.of_apply]
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      by_cases hj0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj]
        simpa using hcov00
      · by_cases hj1 : j.1 = 1
        · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hj]
          rfl
        · have hj2 : 2 ≤ j.1 := by omega
          simp only [hj0, hj1, false_and, and_false, or_self, ↓reduceIte,
            not_le.mpr (by omega : (0 : ℕ) < 2)]
          exact hblock ⟨0, by omega⟩ j (iff_of_true (by simp) hj2)
    · by_cases hi1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi]
        by_cases hj0 : j.1 = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj]
          simpa [s] using hsymm
        · by_cases hj1 : j.1 = 1
          · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hj]
            simpa using hcov11
          · have hj2 : 2 ≤ j.1 := by omega
            simp only [hj0, hj1, false_and, and_false, or_self, ↓reduceIte,
              not_le.mpr (by omega : (1 : ℕ) < 2)]
            exact hblock ⟨1, by omega⟩ j (iff_of_true (by simp) hj2)
      · have hi2 : 2 ≤ i.1 := by omega
        by_cases hj2 : 2 ≤ j.1
        · simp only [hi0, hi1, false_and, ↓reduceIte, hi2, hj2, and_self]
          exact htail i j hi2 hj2
        · simp only [hi0, hi1, false_and, ↓reduceIte, hj2, and_false]
          exact hblock i j (iff_of_false (by omega) hj2)
  have hs_mem : s ∈ Set.Icc (-0.2 : ℝ) 0.2 :=
    mem_Icc_of_posSemidef_sepCov hm (heq ▸ hpsd)
  refine ⟨s, hs_mem, ?_⟩
  have hm1 : projMean θ.1 (sepVec₁ hm) = 0.2 * b := by
    have hv : sepVec₁ hm = (1 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        (0.2 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
      simp [sepVec₁]
    rw [hv, projMean_combo hm, hmean0, hmean1]
    ring
  have hm2 : projMean θ.1 (sepVec₂ hm) = b := by
    have hv : sepVec₂ hm = (0.2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        (1 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
      simp [sepVec₂]
    rw [hv, projMean_combo hm, hmean0, hmean1]
    ring
  simp only [sepDecFeature_zero, sepDecFeature_one, droRisk_def, hm1, hm2, heq,
    projVar_sepVec₁, projVar_sepVec₂, sepContrast_def, one_mul]
  ring

/-- First margin identity in `\label{eq:example-margins}`: `Δ_S(a₂) = 0.8 (0.8 - b)`. -/
theorem sepMargin_two {M : ℕ} (hm : 2 ≤ M) {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosSemidef) (b sstar : ℝ) (hsstar : sstar ∈ Set.Icc (-0.2 : ℝ) 0.2) :
    decisionMargin 1 (sepDecFeature hm) (sepQuery hm) Set.univ (sepClass B)
      (sepMean hm b, sepCov B sstar) 1 = 0.8 * (0.8 - b) := by
  have hne : (Finset.univ.filter (· ≠ (1 : Fin 2))).Nonempty := ⟨0, by decide⟩
  rw [decisionMargin_eq_inf' _ _ _ _ _ _ _ hne]
  have hset : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
  simp only [hset, Finset.inf'_singleton, worstCaseContrast_def]
  have hval : sepContrast b 0.2 = 0.8 * (0.8 - b) := by
    rw [sepContrast_def,
      show (1.0016 + 0.4 * 0.2 : ℝ) = 1.04 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (0.08 + 0.4 * 0.2 : ℝ) = 0.4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [← hval]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨sepContrast b 0.2, ?_⟩ ?_
    · rintro r ⟨θ, hθ, rfl⟩
      dsimp only
      rcases droRisk_sepContrast_of_mem_fiber hm b sstar hθ with ⟨s, hs, hcs⟩
      rw [hcs]
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_rfl
      · exact (strictAntiOn_sepContrast b hs ⟨by norm_num, by norm_num⟩ hlt).le
    · refine ⟨(sepMean hm b, sepCov B 0.2),
        sepModel_mem_fiber hm hB b 0.2 sstar ⟨by norm_num, by norm_num⟩, ?_⟩
      exact droRisk_sep_diff_eq hm B b 0.2
  · refine le_csInf ⟨sepContrast b sstar, (sepMean hm b, sepCov B sstar),
        sepModel_mem_fiber hm hB b sstar sstar hsstar, droRisk_sep_diff_eq hm B b sstar⟩ ?_
    rintro r ⟨θ, hθ, rfl⟩
    dsimp only
    rcases droRisk_sepContrast_of_mem_fiber hm b sstar hθ with ⟨s, hs, hcs⟩
    rw [hcs]
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_sepContrast b hs ⟨by norm_num, by norm_num⟩ hlt).le

/-- Second margin identity in `\label{eq:example-margins}`: `Δ_S(a₁) = 0.8 (b - 1.2)`. -/
theorem sepMargin_one {M : ℕ} (hm : 2 ≤ M) {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosSemidef) (b sstar : ℝ) (hsstar : sstar ∈ Set.Icc (-0.2 : ℝ) 0.2) :
    decisionMargin 1 (sepDecFeature hm) (sepQuery hm) Set.univ (sepClass B)
      (sepMean hm b, sepCov B sstar) 0 = 0.8 * (b - 1.2) := by
  have hne : (Finset.univ.filter (· ≠ (0 : Fin 2))).Nonempty := ⟨1, by decide⟩
  rw [decisionMargin_eq_inf' _ _ _ _ _ _ _ hne]
  have hset : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
  simp only [hset, Finset.inf'_singleton, worstCaseContrast_def]
  have hval : -sepContrast b (-0.2) = 0.8 * (b - 1.2) := by
    rw [sepContrast_def,
      show (1.0016 + 0.4 * (-0.2) : ℝ) = 0.96 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (0.08 + 0.4 * (-0.2) : ℝ) = 0 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [← hval]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨-sepContrast b (-0.2), ?_⟩ ?_
    · rintro r ⟨θ, hθ, rfl⟩
      dsimp only
      rcases droRisk_sepContrast_of_mem_fiber hm b sstar hθ with ⟨s, hs, hcs⟩
      have hneg : droRisk 1 θ.1 θ.2 (sepDecFeature hm 1) -
          droRisk 1 θ.1 θ.2 (sepDecFeature hm 0) = -sepContrast b s := by linarith
      rw [hneg]
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact le_rfl
      · linarith [strictAntiOn_sepContrast b ⟨by norm_num, by norm_num⟩ hs hlt]
    · refine ⟨(sepMean hm b, sepCov B (-0.2)),
        sepModel_mem_fiber hm hB b (-0.2) sstar ⟨by norm_num, by norm_num⟩, ?_⟩
      linarith [droRisk_sep_diff_eq hm B b (-0.2)]
  · refine le_csInf ⟨-sepContrast b sstar, (sepMean hm b, sepCov B sstar),
        sepModel_mem_fiber hm hB b sstar sstar hsstar,
        by linarith [droRisk_sep_diff_eq hm B b sstar]⟩ ?_
    rintro r ⟨θ, hθ, rfl⟩
    dsimp only
    rcases droRisk_sepContrast_of_mem_fiber hm b sstar hθ with ⟨s, hs, hcs⟩
    have hneg : droRisk 1 θ.1 θ.2 (sepDecFeature hm 1) -
        droRisk 1 θ.1 θ.2 (sepDecFeature hm 0) = -sepContrast b s := by linarith
    rw [hneg]
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · exact le_rfl
    · linarith [strictAntiOn_sepContrast b ⟨by norm_num, by norm_num⟩ hs hlt]

/-- Neither decision variance `projVar θ.2 a₁` nor `projVar θ.2 a₂` is constant across the
observation fiber `F_S(θ★)`, for any `b` and `s★ ∈ [-0.2, 0.2]`.
-/
theorem sep_decisionVars_not_identified {M : ℕ} (hm : 2 ≤ M) {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosSemidef) (b sstar : ℝ) :
    ∃ θ₁ ∈ fiber (sepQuery hm) Set.univ (sepClass B) (sepMean hm b, sepCov B sstar),
      ∃ θ₂ ∈ fiber (sepQuery hm) Set.univ (sepClass B) (sepMean hm b, sepCov B sstar),
        projVar θ₁.2 (sepDecFeature hm 0) ≠ projVar θ₂.2 (sepDecFeature hm 0) ∧
        projVar θ₁.2 (sepDecFeature hm 1) ≠ projVar θ₂.2 (sepDecFeature hm 1) := by
  refine ⟨(sepMean hm b, sepCov B (-0.2)),
    sepModel_mem_fiber hm hB b (-0.2) sstar ⟨by norm_num, by norm_num⟩,
    (sepMean hm b, sepCov B 0.2),
    sepModel_mem_fiber hm hB b 0.2 sstar ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · simp only [sepDecFeature_zero, projVar_sepVec₁]
    norm_num
  · simp only [sepDecFeature_one, projVar_sepVec₂]
    norm_num

/-- Strict decision separation for `a₂` when `b < 0.8`:
`S = {e₀, e₁}` strictly separates `a₂` with margin `0.8 (0.8 - b) > 0`, fixing `{a₂}` as the
unique optimal decision throughout the fiber even though neither decision variance is identified. -/
theorem isStrictlyDecisionSeparating_sep_of_lt {M : ℕ} (hm : 2 ≤ M)
    {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosSemidef) {b : ℝ} (hb : b < 0.8)
    (sstar : ℝ) (hsstar : sstar ∈ Set.Icc (-0.2 : ℝ) 0.2) :
    0 < decisionMargin 1 (sepDecFeature hm) (sepQuery hm) Set.univ (sepClass B)
        (sepMean hm b, sepCov B sstar) 1 ∧
      IsStrictlyDecisionSeparating 1 (sepDecFeature hm) (sepQuery hm) Set.univ
        (sepClass B) (sepMean hm b, sepCov B sstar) ∧
      ∀ θ ∈ fiber (sepQuery hm) Set.univ (sepClass B) (sepMean hm b, sepCov B sstar),
        optimalDecisions 1 (sepDecFeature hm) θ = {1} := by
  have hm2 : 0 < decisionMargin 1 (sepDecFeature hm) (sepQuery hm) Set.univ (sepClass B)
      (sepMean hm b, sepCov B sstar) 1 := by
    rw [sepMargin_two hm hB b sstar hsstar]
    linarith
  refine ⟨hm2, (isStrictlyDecisionSeparating_iff 1 (sepDecFeature hm) (sepQuery hm) Set.univ
    (sepClass B) (sepMean hm b, sepCov B sstar)).mpr ⟨1, hm2⟩, fun θ hθ ↦ ?_⟩
  exact optimalDecisions_eq_singleton_of_mem_fiber 1 (sepDecFeature hm) (sepQuery hm)
    Set.univ (sepClass B) hm2 hθ

/-- Strict decision separation for `a₁` when `b > 1.2`:
`S = {e₀, e₁}` strictly separates `a₁` with margin `0.8 (b - 1.2) > 0`, fixing `{a₁}` as the
unique optimal decision throughout the fiber even though neither decision variance is identified. -/
theorem isStrictlyDecisionSeparating_sep_of_gt {M : ℕ} (hm : 2 ≤ M)
    {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosSemidef) {b : ℝ} (hb : 1.2 < b)
    (sstar : ℝ) (hsstar : sstar ∈ Set.Icc (-0.2 : ℝ) 0.2) :
    0 < decisionMargin 1 (sepDecFeature hm) (sepQuery hm) Set.univ (sepClass B)
        (sepMean hm b, sepCov B sstar) 0 ∧
      IsStrictlyDecisionSeparating 1 (sepDecFeature hm) (sepQuery hm) Set.univ
        (sepClass B) (sepMean hm b, sepCov B sstar) ∧
      ∀ θ ∈ fiber (sepQuery hm) Set.univ (sepClass B) (sepMean hm b, sepCov B sstar),
        optimalDecisions 1 (sepDecFeature hm) θ = {0} := by
  have hm1 : 0 < decisionMargin 1 (sepDecFeature hm) (sepQuery hm) Set.univ (sepClass B)
      (sepMean hm b, sepCov B sstar) 0 := by
    rw [sepMargin_one hm hB b sstar hsstar]
    linarith
  refine ⟨hm1, (isStrictlyDecisionSeparating_iff 1 (sepDecFeature hm) (sepQuery hm) Set.univ
    (sepClass B) (sepMean hm b, sepCov B sstar)).mpr ⟨0, hm1⟩, fun θ hθ ↦ ?_⟩
  exact optimalDecisions_eq_singleton_of_mem_fiber 1 (sepDecFeature hm) (sepQuery hm)
    Set.univ (sepClass B) hm1 hθ

/-- `b = 0.4` witness: querying `{e₀, e₁}` is strictly
decision-separating with exact margin `0.32`, the contrast at `s = 0` lies in `(0.3975, 0.3985)`
(approximating `0.398`), and `S` is not contrast-value sufficient. -/
theorem sep_b_zero_four_witness {M : ℕ} (hm : 2 ≤ M) {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosSemidef) (sstar : ℝ) (hsstar : sstar ∈ Set.Icc (-0.2 : ℝ) 0.2) :
    decisionMargin 1 (sepDecFeature hm) (sepQuery hm) Set.univ (sepClass B)
      (sepMean hm 0.4, sepCov B sstar) 1 = 0.32 ∧
      IsStrictlyDecisionSeparating 1 (sepDecFeature hm) (sepQuery hm) Set.univ
        (sepClass B) (sepMean hm 0.4, sepCov B sstar) ∧
      sepContrast 0.4 0 ∈ Set.Ioo (0.3975 : ℝ) 0.3985 ∧
      ¬IsContrastValueSufficient 1 (sepDecFeature hm) (sepQuery hm) Set.univ
        (sepClass B) (sepMean hm 0.4, sepCov B sstar) := by
  have hm2 : decisionMargin 1 (sepDecFeature hm) (sepQuery hm) Set.univ (sepClass B)
      (sepMean hm 0.4, sepCov B sstar) 1 = 0.32 := by
    rw [sepMargin_two hm hB 0.4 sstar hsstar]
    norm_num
  have hsep : IsStrictlyDecisionSeparating 1 (sepDecFeature hm) (sepQuery hm) Set.univ
      (sepClass B) (sepMean hm 0.4, sepCov B sstar) := by
    rw [isStrictlyDecisionSeparating_iff]
    exact ⟨1, by linarith⟩
  have hIoo : sepContrast 0.4 0 ∈ Set.Ioo (0.3975 : ℝ) 0.3985 := by
    rw [sepContrast_def]
    have h1_lo : (1.00079 : ℝ) < Real.sqrt (1.0016 + 0.4 * 0) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have h1_hi : Real.sqrt (1.0016 + 0.4 * 0) < 1.00081 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have h2_lo : (0.28284 : ℝ) < Real.sqrt (0.08 + 0.4 * 0) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2_hi : Real.sqrt (0.08 + 0.4 * 0) < 0.28285 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hnotsuff : ¬IsContrastValueSufficient 1 (sepDecFeature hm) (sepQuery hm) Set.univ
      (sepClass B) (sepMean hm 0.4, sepCov B sstar) := by
    rw [isContrastValueSufficient_iff]
    intro hsuff
    have hmem0 := sepModel_mem_fiber hm hB 0.4 0 sstar ⟨by norm_num, by norm_num⟩
    have hmem2 := sepModel_mem_fiber hm hB 0.4 0.2 sstar ⟨by norm_num, by norm_num⟩
    have heq := hsuff 1 0 _ hmem0 _ hmem2
    rw [droRisk_sep_diff_eq, droRisk_sep_diff_eq] at heq
    have hc2 : sepContrast 0.4 0.2 = 0.32 := by
      rw [sepContrast_def,
        show (1.0016 + 0.4 * 0.2 : ℝ) = 1.04 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show (0.08 + 0.4 * 0.2 : ℝ) = 0.4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    linarith [hIoo.1]
  exact ⟨hm2, hsep, hIoo, hnotsuff⟩

private lemma sep_b_zero_nine_optima {M : ℕ} (hm : 2 ≤ M) (B : Matrix (Fin M) (Fin M) ℝ) :
    optimalDecisions 1 (sepDecFeature hm) (sepMean hm 0.9, sepCov B (-0.18)) = {1} ∧
      optimalDecisions 1 (sepDecFeature hm) (sepMean hm 0.9, sepCov B 0.18) = {0} := by
  have hpos_neg : 0 < sepContrast 0.9 (-0.18) := by
    rw [sepContrast_def]
    have h1 : (0.964 : ℝ) < Real.sqrt (1.0016 + 0.4 * (-0.18)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : Real.sqrt (0.08 + 0.4 * (-0.18)) < 0.09 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hneg_pos : sepContrast 0.9 0.18 < 0 := by
    rw [sepContrast_def]
    have h1 : Real.sqrt (1.0016 + 0.4 * 0.18) < 1.037 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have h2 : (0.38 : ℝ) < Real.sqrt (0.08 + 0.4 * 0.18) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  constructor
  · rw [isUniqueOptimalDecision_iff]
    intro z hz
    fin_cases z
    · have hd := droRisk_sep_diff_eq hm B 0.9 (-0.18)
      have hz0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      dsimp only at hz0 ⊢
      rw [hz0]
      linarith
    · exact absurd rfl hz
  · rw [isUniqueOptimalDecision_iff]
    intro z hz
    fin_cases z
    · exact absurd rfl hz
    · have hd := droRisk_sep_diff_eq hm B 0.9 0.18
      have hz1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      dsimp only at hz1 ⊢
      rw [hz1]
      linarith

/-- `b = 0.9` witness: admissible models with `s = -0.18` and
`s = 0.18` belong to the same observation fiber, share identical query observation laws at
`e₀` and `e₁`, and have opposite unique optimal decisions (`{a₂}` vs `{a₁}`). -/
theorem sep_b_zero_nine_witness {M : ℕ} (hm : 2 ≤ M) {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosSemidef) :
    let θneg := (sepMean hm 0.9, sepCov B (-0.18))
    let θpos := (sepMean hm 0.9, sepCov B 0.18)
    θneg ∈ sepClass B ∧ θpos ∈ sepClass B ∧
      θpos ∈ fiber (sepQuery hm) Set.univ (sepClass B) θneg ∧
      (∀ q : Fin 2, queryLaw (sepQuery hm) θneg.1 θneg.2 q =
        queryLaw (sepQuery hm) θpos.1 θpos.2 q) ∧
      optimalDecisions 1 (sepDecFeature hm) θneg = {1} ∧
      optimalDecisions 1 (sepDecFeature hm) θpos = {0} := by
  intro θneg θpos
  have hpsd_neg : θneg.2.PosSemidef :=
    (posSemidef_sepCov_iff hm hB (-0.18)).mpr ⟨by norm_num, by norm_num⟩
  have hpsd_pos : θpos.2.PosSemidef :=
    (posSemidef_sepCov_iff hm hB 0.18).mpr ⟨by norm_num, by norm_num⟩
  have hcls_neg : θneg ∈ sepClass B := by
    rw [mem_sepClass_iff]
    refine ⟨hpsd_neg, ?_, ?_⟩
    · intro i j hij
      dsimp only [θneg]
      simp only [sepCov, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    · intro i j hi hj
      dsimp only [θneg]
      simp only [sepCov, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
  have hmem_pos : θpos ∈ fiber (sepQuery hm) Set.univ (sepClass B) θneg :=
    sepModel_mem_fiber hm hB 0.9 0.18 (-0.18) ⟨by norm_num, by norm_num⟩
  have hmem_pos' := (mem_fiber_iff _ _ _ _ _).mp hmem_pos
  have hql : ∀ q : Fin 2, queryLaw (sepQuery hm) θneg.1 θneg.2 q =
      queryLaw (sepQuery hm) θpos.1 θpos.2 q := by
    intro q
    exact (((mem_fiber_iff_queryLaw (sepQuery hm) Set.univ (sepClass B)
      hpsd_neg hpsd_pos).mp hmem_pos).2 q (Set.mem_univ q)).symm
  obtain ⟨hopt_neg, hopt_pos⟩ := sep_b_zero_nine_optima hm B
  exact ⟨hcls_neg, hmem_pos'.1, hmem_pos, hql, hopt_neg, hopt_pos⟩

/-- Standard basis vector `e_i` in `ℝ^8`. -/
def basisFin8 (i : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Normalized pair-sum vector `(e_i + e_j) / √2` in `ℝ^8`. -/
def pairSumFin8 (i j : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  (1 / Real.sqrt 2) • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))

/-- The 27 index pairs `(i, j)` with `i < j` and `(i, j) ≠ (0, 1)` in `Fin 8`. -/
def sepWitness35Pairs : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ ¬(p.1 = 0 ∧ p.2 = 1)

/-- Explicit 35-element query set in `ℝ^8` consisting of the 8 coordinate basis vectors and all
27 normalized pair sums `(e_i + e_j) / √2` (`i < j`) except `(e₀ + e₁) / √2`. -/
def sepWitness35Queries : Finset (EuclideanSpace ℝ (Fin 8)) :=
  Finset.univ.image basisFin8 ∪ sepWitness35Pairs.image (fun p ↦ pairSumFin8 p.1 p.2)

private lemma sepWitness35Queries_card : sepWitness35Queries.card = 35 := by
  have hpairs_card : sepWitness35Pairs.card = 27 := by decide
  have hinj_basis : Function.Injective basisFin8 := by
    intro i j hij
    have hcoord := congrFun (congrArg WithLp.ofLp hij) i
    change (basisFin8 i) i = (basisFin8 j) i at hcoord
    simp only [basisFin8, single_coord_eq, ↓reduceIte] at hcoord
    by_contra hne
    have hzero : (if i = j then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [hzero] at hcoord
    norm_num at hcoord
  have hinj_pair : Set.InjOn (fun p : Fin 8 × Fin 8 ↦ pairSumFin8 p.1 p.2)
      (sepWitness35Pairs : Set (Fin 8 × Fin 8)) := by
    intro p hp q hq heq
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.1
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    have hmem : ∀ a b : Fin 8, a < b → ∀ k : Fin 8,
        (pairSumFin8 a b) k ≠ 0 ↔ k = a ∨ k = b := by
      intro a b hab k
      simp only [pairSumFin8, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, single_coord_eq]
      by_cases hka : k = a <;> by_cases hkb : k = b
      · exact absurd (hka.symm.trans hkb) hab.ne
      · simp only [hka, ↓reduceIte]
        exact ⟨fun _ ↦ Or.inl trivial, fun _ ↦ by positivity⟩
      · simp only [hkb, ↓reduceIte]
        exact ⟨fun _ ↦ Or.inr trivial, fun _ ↦ by positivity⟩
      · simp [hka, hkb]
    have heq' : pairSumFin8 p.1 p.2 = pairSumFin8 q.1 q.2 := heq
    have hp1 : p.1 = q.1 ∨ p.1 = q.2 := by
      rw [← hmem q.1 q.2 hq_lt p.1, ← congrFun (congrArg WithLp.ofLp heq') p.1,
        hmem p.1 p.2 hp_lt p.1]
      exact Or.inl rfl
    have hq1 : q.1 = p.1 ∨ q.1 = p.2 := by
      rw [← hmem p.1 p.2 hp_lt q.1, congrFun (congrArg WithLp.ofLp heq') q.1,
        hmem q.1 q.2 hq_lt q.1]
      exact Or.inl rfl
    have hp2 : p.2 = q.1 ∨ p.2 = q.2 := by
      rw [← hmem q.1 q.2 hq_lt p.2, ← congrFun (congrArg WithLp.ofLp heq') p.2,
        hmem p.1 p.2 hp_lt p.2]
      exact Or.inr rfl
    have h1 : p.1 = q.1 := by
      rcases hp1 with h | h
      · exact h
      · rcases hq1 with h' | h'
        · exact h'.symm
        · omega
    have h2 : p.2 = q.2 := by
      rcases hp2 with h | h
      · omega
      · exact h
    exact Prod.ext h1 h2
  have hdisj : Disjoint (Finset.univ.image basisFin8)
      (sepWitness35Pairs.image (fun p ↦ pairSumFin8 p.1 p.2)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨k, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨p, hp, hpeq⟩
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    have hc1 := congrFun (congrArg WithLp.ofLp hpeq) p.1
    have hc2 := congrFun (congrArg WithLp.ofLp hpeq) p.2
    change (pairSumFin8 p.1 p.2) p.1 = (basisFin8 k) p.1 at hc1
    change (pairSumFin8 p.1 p.2) p.2 = (basisFin8 k) p.2 at hc2
    simp only [pairSumFin8, basisFin8, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
      single_coord_eq] at hc1 hc2
    by_cases hkp1 : p.1 = k <;> by_cases hkp2 : p.2 = k
    · exact hp_lt.ne (hkp1.trans hkp2.symm)
    · simp only [hkp2, ↓reduceIte] at hc2
      have hnon : (1 / Real.sqrt 2) * ((if p.2 = p.1 then (1 : ℝ) else 0) + 1) ≠ 0 := by
        split_ifs <;> positivity
      exact hnon hc2
    · simp only [hkp1, ↓reduceIte] at hc1
      have hnon : (1 / Real.sqrt 2) * (1 + if p.1 = p.2 then (1 : ℝ) else 0) ≠ 0 := by
        split_ifs <;> positivity
      exact hnon hc1
    · simp only [hkp1, ↓reduceIte] at hc1
      have hnon : (1 / Real.sqrt 2) * (1 + if p.1 = p.2 then (1 : ℝ) else 0) ≠ 0 := by
        split_ifs <;> positivity
      exact hnon hc1
  rw [sepWitness35Queries, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj_basis, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injOn hinj_pair, hpairs_card]

private lemma projVar_pairSumFin8 (S : Matrix (Fin 8) (Fin 8) ℝ) (i j : Fin 8) :
    projVar S (pairSumFin8 i j) = (1 / 2 : ℝ) * (S i i + S i j + S j i + S j j) := by
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [pairSumFin8, projVar_smul_right, hsq]
  let w := EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)
  have hw : ∀ k : Fin 8, (WithLp.ofLp w) k =
      (if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0) := by
    intro k
    simp only [w, WithLp.ofLp_add, Pi.add_apply, single_coord_eq]
  have hcol : ∀ r : Fin 8, (S *ᵥ WithLp.ofLp w) r = S r i + S r j := by
    intro r
    change ∑ k : Fin 8, S r k * (WithLp.ofLp w) k = _
    simp_rw [hw]
    simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [projVar_apply]
  change (1 / 2) * (∑ r : Fin 8, (WithLp.ofLp w) r * (S *ᵥ WithLp.ofLp w) r) = _
  simp_rw [hw, hcol]
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma projVar_basisFin8 (S : Matrix (Fin 8) (Fin 8) ℝ) (k : Fin 8) :
    projVar S (basisFin8 k) = S k k := by
  have hw : ∀ r : Fin 8, (WithLp.ofLp (basisFin8 k)) r = if r = k then (1 : ℝ) else 0 := by
    intro r
    simp only [basisFin8, single_coord_eq]
  have hcol : ∀ r : Fin 8, (S *ᵥ WithLp.ofLp (basisFin8 k)) r = S r k := by
    intro r
    change ∑ x : Fin 8, S r x * (WithLp.ofLp (basisFin8 k)) x = _
    simp_rw [hw]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [projVar_apply]
  change ∑ r : Fin 8, (WithLp.ofLp (basisFin8 k)) r * (S *ᵥ WithLp.ofLp (basisFin8 k)) r = _
  simp_rw [hw, hcol]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `M = 8` 35-query witness (`main.tex` line 226): `sepWitness35Queries` has cardinality 35
and induces identical query observation laws at `s = -0.18` and `s = 0.18` (with opposite unique
optima `{a₂}` vs `{a₁}`), whereas the missing query `(e₀ + e₁) / √2` separates their laws. -/
theorem sepWitness35_indistinguishable {B : Matrix (Fin 8) (Fin 8) ℝ} (hB : B.PosSemidef) :
    let hm : 2 ≤ 8 := by decide
    let θneg := (sepMean hm 0.9, sepCov B (-0.18))
    let θpos := (sepMean hm 0.9, sepCov B 0.18)
    sepWitness35Queries.card = 35 ∧
      θpos ∈ fiber id (sepWitness35Queries : Set (EuclideanSpace ℝ (Fin 8)))
        (sepClass B) θneg ∧
      (∀ q ∈ sepWitness35Queries,
        queryLaw id θneg.1 θneg.2 q = queryLaw id θpos.1 θpos.2 q) ∧
      optimalDecisions 1 (sepDecFeature hm) θneg = {1} ∧
      optimalDecisions 1 (sepDecFeature hm) θpos = {0} ∧
      queryLaw id θneg.1 θneg.2 (pairSumFin8 0 1) ≠
        queryLaw id θpos.1 θpos.2 (pairSumFin8 0 1) := by
  intro hm θneg θpos
  have hpsd_neg : θneg.2.PosSemidef :=
    (posSemidef_sepCov_iff hm hB (-0.18)).mpr ⟨by norm_num, by norm_num⟩
  have hpsd_pos : θpos.2.PosSemidef :=
    (posSemidef_sepCov_iff hm hB 0.18).mpr ⟨by norm_num, by norm_num⟩
  have hcls_pos : θpos ∈ sepClass B := by
    rw [mem_sepClass_iff]
    refine ⟨hpsd_pos, ?_, ?_⟩
    · intro i j hij
      dsimp only [θpos]
      simp only [sepCov, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    · intro i j hi hj
      dsimp only [θpos]
      simp only [sepCov, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
  have hvar_diag : ∀ k : Fin 8, θneg.2 k k = θpos.2 k k := by
    intro k
    dsimp only [θneg, θpos]
    simp only [sepCov, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  have hql : ∀ q ∈ sepWitness35Queries,
      queryLaw id θneg.1 θneg.2 q = queryLaw id θpos.1 θpos.2 q := by
    intro q hq
    rw [queryLaw_eq_iff id θneg.1 θpos.1 hpsd_neg hpsd_pos q]
    refine ⟨rfl, ?_⟩
    simp only [queryVar_def, id_eq]
    rcases Finset.mem_union.mp hq with hbasis | hpair
    · rcases Finset.mem_image.mp hbasis with ⟨k, _, rfl⟩
      rw [projVar_basisFin8, projVar_basisFin8, hvar_diag]
    · rcases Finset.mem_image.mp hpair with ⟨p, hp, rfl⟩
      have hp' := (Finset.mem_filter.mp hp).2
      have hp_lt : p.1.1 < p.2.1 := hp'.1
      have hp_ne : ¬(p.1.1 = 0 ∧ p.2.1 = 1) := by
        intro h01
        exact hp'.2 ⟨Fin.ext h01.1, Fin.ext h01.2⟩
      have hij : θneg.2 p.1 p.2 = θpos.2 p.1 p.2 := by
        dsimp only [θneg, θpos]
        simp only [sepCov, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      have hji : θneg.2 p.2 p.1 = θpos.2 p.2 p.1 := by
        dsimp only [θneg, θpos]
        simp only [sepCov, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      rw [projVar_pairSumFin8, projVar_pairSumFin8, hvar_diag p.1, hvar_diag p.2, hij, hji]
  have hmem_fiber : θpos ∈ fiber id (sepWitness35Queries : Set (EuclideanSpace ℝ (Fin 8)))
      (sepClass B) θneg := by
    rw [mem_fiber_iff_queryLaw id _ (sepClass B) hpsd_neg hpsd_pos]
    refine ⟨hcls_pos, fun q hq ↦ (hql q hq).symm⟩
  have hmiss_ne : queryLaw id θneg.1 θneg.2 (pairSumFin8 0 1) ≠
      queryLaw id θpos.1 θpos.2 (pairSumFin8 0 1) := by
    intro heq
    rw [queryLaw_eq_iff id θneg.1 θpos.1 hpsd_neg hpsd_pos (pairSumFin8 0 1)] at heq
    have hv := heq.2
    simp only [queryVar_def, id_eq] at hv
    rw [projVar_pairSumFin8, projVar_pairSumFin8] at hv
    have h00n : θneg.2 0 0 = 1 := by simp [θneg, sepCov]
    have h01n : θneg.2 0 1 = -0.18 := by simp [θneg, sepCov]
    have h10n : θneg.2 1 0 = -0.18 := by simp [θneg, sepCov]
    have h11n : θneg.2 1 1 = 0.04 := by simp [θneg, sepCov]
    have h00p : θpos.2 0 0 = 1 := by simp [θpos, sepCov]
    have h01p : θpos.2 0 1 = 0.18 := by simp [θpos, sepCov]
    have h10p : θpos.2 1 0 = 0.18 := by simp [θpos, sepCov]
    have h11p : θpos.2 1 1 = 0.04 := by simp [θpos, sepCov]
    rw [h00n, h01n, h10n, h11n, h00p, h01p, h10p, h11p] at hv
    norm_num at hv
  obtain ⟨hopt_neg, hopt_pos⟩ := sep_b_zero_nine_optima hm B
  exact ⟨sepWitness35Queries_card, hmem_fiber, hql, hopt_neg, hopt_pos, hmiss_ne⟩

end PropositionOne

end Papers.arxiv_2610_34493
