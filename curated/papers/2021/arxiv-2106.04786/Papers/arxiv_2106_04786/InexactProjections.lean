module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04786.ExactProjection

/-!
# Relative Feasible Inexact Projections $\mathcal{P}_{C,\zeta}^D$ and $\mathcal{R}_{C,\gamma}^D$

Formalization of Section 2.1 (`Sec:SubInexProj`, lines 169–267) of O. P. Ferreira, M. V. Lemes,
and L. F. Prudente, *"On the inexact scaled gradient projection method"* (`arXiv:2106.04786v1`),
covering:

- Birgin–Martínez–Raydan relative feasible inexact projection `inexactProjP`
  ($\mathcal{P}_{C,\zeta}^D$), quadratic reformulation `quadSurrogate`, exact-projection
  equivalence (`exactProj_eq_iff_isMinOn_quadSurrogate`, line 184), nonemptiness and monotonicity
  (`rem: welldef`), and Lemma `pr:condm` (`inner_le_of_mem_inexactProjP`, generalized to arbitrary
  `y` and `D.PosSemidef`).
- Villa–Salzo / Ferreira–Lemes–Prudente relative feasible inexact projection `inexactProjR`
  ($\mathcal{R}_{C,\gamma}^D$), zero-parameter exactness (`inexactProjR_zero`), quadratic distance
  estimate `weightedNorm_sub_sq_le_of_mem_inexactProjR` (`pr:cond`), inclusion
  `inexactProjR_subset_inexactProjP` (`pr:condrip`), and explicit separation witness
  (`midpoint_mem_inexactProjP_not_mem_inexactProjR`, `exists_not_inexactProjP_subset_inexactProjR`,
  Remark `re:ni`).

## Main declarations

- `Papers.arxiv_2106_04786.inexactProjP`, `Papers.arxiv_2106_04786.quadSurrogate`,
  `Papers.arxiv_2106_04786.exactProj_eq_iff_isMinOn_quadSurrogate`,
  `Papers.arxiv_2106_04786.mem_inexactProjP_iff_quadSurrogate`,
  `Papers.arxiv_2106_04786.inner_le_of_mem_inexactProjP`.
- `Papers.arxiv_2106_04786.inexactProjR`,
  `Papers.arxiv_2106_04786.weightedNorm_sub_sq_le_of_mem_inexactProjR`,
  `Papers.arxiv_2106_04786.inexactProjR_subset_inexactProjP`,
  `Papers.arxiv_2106_04786.midpoint_mem_inexactProjP_not_mem_inexactProjR`,
  `Papers.arxiv_2106_04786.exists_not_inexactProjP_subset_inexactProjR`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 2.1:
  - Definition 2, Eq. (6), Remark 2 (Eq. (7)), Remark 3, Lemma 4
    (`SGPMNonMon4Junho2021.tex:169–205`): `inexactProjP`, `quadSurrogate`,
    `weightedNorm_sq_eq_two_mul_quadSurrogate_add`, `exactProj_eq_iff_isMinOn_quadSurrogate`,
    `mem_inexactProjP_iff_quadSurrogate`, `inexactProjP_one`, `inexactProjP_antitone_param`,
    `inner_le_of_mem_inexactProjP`.
  - Definition 3, Eq. (8), Remark 4, Lemma 5 (Eq. (9)), Lemma 6, Remark 5
    (`SGPMNonMon4Junho2021.tex:207–267`): `inexactProjR`, `inexactProjR_zero`,
    `weightedNorm_sub_sq_le_of_mem_inexactProjR`, `inexactProjR_subset_inexactProjP`,
    `midpoint_mem_inexactProjP_not_mem_inexactProjR`,
    `exists_not_inexactProjP_subset_inexactProjR`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

variable {n : ℕ}

/-! ### 1. Relative Feasible Inexact Projection $\mathcal{P}_{C,\zeta}^D$ (`def:InexactM`) -/

section InexactProjP

/-- Birgin–Martínez–Raydan relative feasible inexact projection set
$\mathcal{P}_{C,\zeta}^D(u, v)$. -/
@[nolint defsWithUnderscore]
def inexactProjP (C : Set (EuclideanSpace ℝ (Fin n))) (D : Matrix (Fin n) (Fin n) ℝ)
    (ζ : ℝ) (u v : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w ∈ C | Matrix.weightedNorm D (w - v) ^ 2 ≤
    ζ * Matrix.weightedNorm D (exactProj C D v - v) ^ 2 +
      (1 - ζ) * Matrix.weightedNorm D (u - v) ^ 2}

theorem inexactProjP_def (C : Set (EuclideanSpace ℝ (Fin n))) (D : Matrix (Fin n) (Fin n) ℝ)
    (ζ : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    inexactProjP C D ζ u v =
      {w ∈ C | Matrix.weightedNorm D (w - v) ^ 2 ≤
        ζ * Matrix.weightedNorm D (exactProj C D v - v) ^ 2 +
          (1 - ζ) * Matrix.weightedNorm D (u - v) ^ 2} := by rfl

@[grind =]
theorem mem_inexactProjP_iff {C : Set (EuclideanSpace ℝ (Fin n))} {D : Matrix (Fin n) (Fin n) ℝ}
    {ζ : ℝ} {u v w : EuclideanSpace ℝ (Fin n)} :
    w ∈ inexactProjP C D ζ u v ↔
      w ∈ C ∧ Matrix.weightedNorm D (w - v) ^ 2 ≤
        ζ * Matrix.weightedNorm D (exactProj C D v - v) ^ 2 +
          (1 - ζ) * Matrix.weightedNorm D (u - v) ^ 2 :=
  by rfl

/-- Quadratic surrogate $Q(z) = \frac{1}{2}\langle D(z - u), z - u \rangle +
\langle D(u - v), z - u \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def quadSurrogate (D : Matrix (Fin n) (Fin n) ℝ)
    (u v z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪D.toEuclideanLin (z - u), z - u⟫_ℝ + ⟪D.toEuclideanLin (u - v), z - u⟫_ℝ

theorem quadSurrogate_def (D : Matrix (Fin n) (Fin n) ℝ) (u v z : EuclideanSpace ℝ (Fin n)) :
    quadSurrogate D u v z =
      (1 / 2 : ℝ) * ⟪D.toEuclideanLin (z - u), z - u⟫_ℝ +
        ⟪D.toEuclideanLin (u - v), z - u⟫_ℝ := by rfl

/-- Decomposition $\|z - v\|_D^2 = 2 Q(z) + \|u - v\|_D^2$ relating the squared $D$-distance
and `quadSurrogate`. -/
theorem weightedNorm_sq_eq_two_mul_quadSurrogate_add {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosSemidef) (u v z : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm D (z - v) ^ 2 =
      2 * quadSurrogate D u v z + Matrix.weightedNorm D (u - v) ^ 2 := by
  have hsub : z - v = (z - u) + (u - v) := by abel
  have hsym : ⟪D.toEuclideanLin (z - u), u - v⟫_ℝ = ⟪D.toEuclideanLin (u - v), z - u⟫_ℝ := by
    rw [← Matrix.inner_toEuclideanLin_comm hD.isHermitian, real_inner_comm]
  rw [hsub, Matrix.weightedNorm_add_sq_of_posSemidef hD (z - u) (u - v),
    Matrix.weightedNorm_sq_of_posSemidef hD (z - u),
    Matrix.inner_toEuclideanLin_comm hD.isHermitian (z - u) (z - u),
    hsym, quadSurrogate_def]
  ring

/-- Quadratic-surrogate characterization of the exact $D$-projection:
$w = \mathcal{P}_C^D(v)$ if and only if $w \in C$ minimizes `quadSurrogate D u v` on $C$. -/
theorem exactProj_eq_iff_isMinOn_quadSurrogate {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (u v w : EuclideanSpace ℝ (Fin n)) :
    w = exactProj C D v ↔ w ∈ C ∧ IsMinOn (quadSurrogate D u v) C w := by
  have hD_psd := (posDef_of_mem_scaledMatrixSet hμ hD).posSemidef
  rw [exactProj_eq_iff_isMinOn hμ hD hC_ne hC_closed hC_conv v w, isMinOn_iff, isMinOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin z hz ↦ ?_, fun hmin z hz ↦ ?_⟩
  · have hle := hmin z hz
    rw [weightedNorm_sq_eq_two_mul_quadSurrogate_add hD_psd u v w,
      weightedNorm_sq_eq_two_mul_quadSurrogate_add hD_psd u v z] at hle
    linarith
  · have hle := hmin z hz
    rw [weightedNorm_sq_eq_two_mul_quadSurrogate_add hD_psd u v w,
      weightedNorm_sq_eq_two_mul_quadSurrogate_add hD_psd u v z]
    linarith

/-- Equivalence between `w ∈ inexactProjP C D ζ u v` and `Q(w) ≤ ζ Q(P_C^D(v))`. -/
theorem mem_inexactProjP_iff_quadSurrogate {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef)
    (C : Set (EuclideanSpace ℝ (Fin n))) (ζ : ℝ) (u v w : EuclideanSpace ℝ (Fin n)) :
    w ∈ inexactProjP C D ζ u v ↔
      w ∈ C ∧ quadSurrogate D u v w ≤ ζ * quadSurrogate D u v (exactProj C D v) := by
  rw [mem_inexactProjP_iff,
    weightedNorm_sq_eq_two_mul_quadSurrogate_add hD u v w,
    weightedNorm_sq_eq_two_mul_quadSurrogate_add hD u v (exactProj C D v)]
  constructor <;> rintro ⟨hw, hineq⟩ <;> exact ⟨hw, by linarith⟩

/-- The exact projection belongs to `inexactProjP C D ζ u v` whenever `u ∈ C` and `ζ ≤ 1`. -/
theorem exactProj_mem_inexactProjP {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ C)
    (v : EuclideanSpace ℝ (Fin n)) {ζ : ℝ} (hζ : ζ ≤ 1) :
    exactProj C D v ∈ inexactProjP C D ζ u v := by
  refine ⟨exactProj_mem hμ hD hC_ne hC_closed hC_conv v, ?_⟩
  have hle := exactProj_weightedNorm_sq_le hμ hD hC_ne hC_closed hC_conv v hu
  nlinarith

/-- `inexactProjP C D ζ u v` is nonempty whenever `u ∈ C` and `ζ ≤ 1`. -/
theorem inexactProjP_nonempty {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ C)
    (v : EuclideanSpace ℝ (Fin n)) {ζ : ℝ} (hζ : ζ ≤ 1) :
    (inexactProjP C D ζ u v).Nonempty :=
  ⟨exactProj C D v, exactProj_mem_inexactProjP hμ hD hC_ne hC_closed hC_conv hu v hζ⟩

/-- At `ζ = 1`, `inexactProjP C D 1 u v = {exactProj C D v}`. -/
theorem inexactProjP_one {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ C)
    (v : EuclideanSpace ℝ (Fin n)) :
    inexactProjP C D 1 u v = {exactProj C D v} := by
  ext w
  rw [mem_singleton_iff, mem_inexactProjP_iff]
  simp only [one_mul, sub_self, zero_mul, add_zero]
  constructor
  · rintro ⟨hw, hle⟩
    exact (exactProj_eq_iff_isMinOn hμ hD hC_ne hC_closed hC_conv v w).mpr
      ⟨hw, isMinOn_iff.mpr fun z hz ↦ hle.trans
        (exactProj_weightedNorm_sq_le hμ hD hC_ne hC_closed hC_conv v hz)⟩
  · rintro rfl
    simpa only [mem_inexactProjP_iff, one_mul, sub_self, zero_mul, add_zero] using
      exactProj_mem_inexactProjP hμ hD hC_ne hC_closed hC_conv hu v le_rfl

/-- Antitonicity in the forcing parameter: `ζ₁ ≤ ζ₂` implies
`inexactProjP C D ζ₂ u v ⊆ inexactProjP C D ζ₁ u v`. -/
theorem inexactProjP_antitone_param {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ C)
    (v : EuclideanSpace ℝ (Fin n)) {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ ≤ ζ₂) :
    inexactProjP C D ζ₂ u v ⊆ inexactProjP C D ζ₁ u v := by
  intro w hw
  rw [mem_inexactProjP_iff] at hw ⊢
  have hle := exactProj_weightedNorm_sq_le hμ hD hC_ne hC_closed hC_conv v hu
  exact ⟨hw.1, by nlinarith⟩

/-- Variational bound for any $w \in \mathcal{P}_{C,\zeta}^D(u, v)$, stated for all
`y : EuclideanSpace ℝ (Fin n)` and any positive semidefinite matrix `D`. -/
theorem inner_le_of_mem_inexactProjP {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef)
    {C : Set (EuclideanSpace ℝ (Fin n))} {ζ : ℝ} {u v w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ inexactProjP C D ζ u v) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪D.toEuclideanLin (v - w), y - w⟫_ℝ ≤
      (1 / 2 : ℝ) * Matrix.weightedNorm D (w - y) ^ 2 +
        (1 / 2 : ℝ) * (ζ * Matrix.weightedNorm D (exactProj C D v - v) ^ 2 +
          (1 - ζ) * Matrix.weightedNorm D (u - v) ^ 2 -
          Matrix.weightedNorm D (y - v) ^ 2) := by
  have hcos := two_mul_inner_toEuclideanLin_sub hD v w y
  have hw' := (mem_inexactProjP_iff.mp hw).2
  rw [show v - y = -(y - v) by abel, Matrix.weightedNorm_neg] at hcos
  linarith

end InexactProjP

/-! ### 2. Relative Feasible Inexact Projection $\mathcal{R}_{C,\gamma}^D$ (`def:InexactProjC`) -/

section InexactProjR

/-- Variational relative feasible inexact projection set $\mathcal{R}_{C,\gamma}^D(u, v)$. -/
@[nolint defsWithUnderscore]
def inexactProjR (C : Set (EuclideanSpace ℝ (Fin n))) (D : Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ) (u v : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w ∈ C | ∀ y ∈ C, ⟪D.toEuclideanLin (v - w), y - w⟫_ℝ ≤ γ * Matrix.weightedNorm D (w - u) ^ 2}

theorem inexactProjR_def (C : Set (EuclideanSpace ℝ (Fin n))) (D : Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    inexactProjR C D γ u v =
      {w ∈ C | ∀ y ∈ C,
        ⟪D.toEuclideanLin (v - w), y - w⟫_ℝ ≤ γ * Matrix.weightedNorm D (w - u) ^ 2} := by rfl

@[grind =]
theorem mem_inexactProjR_iff {C : Set (EuclideanSpace ℝ (Fin n))} {D : Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ} {u v w : EuclideanSpace ℝ (Fin n)} :
    w ∈ inexactProjR C D γ u v ↔
      w ∈ C ∧ ∀ y ∈ C,
        ⟪D.toEuclideanLin (v - w), y - w⟫_ℝ ≤ γ * Matrix.weightedNorm D (w - u) ^ 2 :=
  by rfl

/-- At `γ = 0`, `inexactProjR C D 0 u v = {exactProj C D v}`. -/
theorem inexactProjR_zero {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (u v : EuclideanSpace ℝ (Fin n)) :
    inexactProjR C D 0 u v = {exactProj C D v} := by
  ext w
  rw [mem_singleton_iff, mem_inexactProjR_iff, exactProj_eq_iff_vi hμ hD hC_ne hC_closed hC_conv]
  simp only [zero_mul]

/-- `exactProj C D v ∈ inexactProjR C D γ u v` for all `γ ≥ 0`. -/
theorem exactProj_mem_inexactProjR {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (u v : EuclideanSpace ℝ (Fin n))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    exactProj C D v ∈ inexactProjR C D γ u v := by
  refine ⟨exactProj_mem hμ hD hC_ne hC_closed hC_conv v, fun y hy ↦ ?_⟩
  exact (exactProj_vi hμ hD hC_ne hC_closed hC_conv v y hy).trans
    (mul_nonneg hγ (sq_nonneg _))

/-- `inexactProjR C D γ u v` is nonempty whenever `γ ≥ 0`. -/
theorem inexactProjR_nonempty {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (u v : EuclideanSpace ℝ (Fin n))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (inexactProjR C D γ u v).Nonempty :=
  ⟨exactProj C D v, exactProj_mem_inexactProjR hμ hD hC_ne hC_closed hC_conv u v hγ⟩

/-- Quadratic distance estimate for $w \in \mathcal{R}_{C,\gamma}^D(u, v)$
when $0 \le \gamma < 1/2$. -/
theorem weightedNorm_sub_sq_le_of_mem_inexactProjR {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosSemidef) {C : Set (EuclideanSpace ℝ (Fin n))} {u v w x : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ C) (hx : x ∈ C) {γ : ℝ} (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1 / 2)
    (hw : w ∈ inexactProjR C D γ u v) :
    Matrix.weightedNorm D (w - x) ^ 2 ≤
      Matrix.weightedNorm D (x - v) ^ 2 +
        (2 * γ / (1 - 2 * γ)) * Matrix.weightedNorm D (u - v) ^ 2 -
        (1 / (1 - 2 * γ)) * Matrix.weightedNorm D (w - v) ^ 2 := by
  have hw_vi := (mem_inexactProjR_iff.mp hw).2
  have hcos_x := two_mul_inner_toEuclideanLin_sub hD v w x
  have hcos_u := two_mul_inner_toEuclideanLin_sub hD v w u
  have h1 : Matrix.weightedNorm D (w - x) ^ 2 ≤
      Matrix.weightedNorm D (x - v) ^ 2 - Matrix.weightedNorm D (w - v) ^ 2 +
        2 * γ * Matrix.weightedNorm D (w - u) ^ 2 := by
    rw [show x - v = -(v - x) by abel, Matrix.weightedNorm_neg]
    linarith [hw_vi x hx]
  have h2 : (1 - 2 * γ) * Matrix.weightedNorm D (w - u) ^ 2 ≤
      Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (w - v) ^ 2 := by
    rw [show u - v = -(v - u) by abel, Matrix.weightedNorm_neg]
    linarith [hw_vi u hu]
  have hden : 0 < 1 - 2 * γ := by linarith
  have hmul1 : (1 - 2 * γ) * Matrix.weightedNorm D (w - x) ^ 2 ≤
      (1 - 2 * γ) * (Matrix.weightedNorm D (x - v) ^ 2 - Matrix.weightedNorm D (w - v) ^ 2 +
        2 * γ * Matrix.weightedNorm D (w - u) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 hden.le
  have hmul2 : 2 * γ * ((1 - 2 * γ) * Matrix.weightedNorm D (w - u) ^ 2) ≤
      2 * γ * (Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (w - v) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have hmul : (1 - 2 * γ) * Matrix.weightedNorm D (w - x) ^ 2 ≤
      (1 - 2 * γ) * Matrix.weightedNorm D (x - v) ^ 2 +
        2 * γ * Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (w - v) ^ 2 := by
    linarith
  have hdiv := (div_le_div_iff_of_pos_right hden).mpr hmul
  have hlhs : (1 - 2 * γ) * Matrix.weightedNorm D (w - x) ^ 2 / (1 - 2 * γ) =
      Matrix.weightedNorm D (w - x) ^ 2 := by field_simp [hden.ne']
  have hrhs : ((1 - 2 * γ) * Matrix.weightedNorm D (x - v) ^ 2 +
      2 * γ * Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (w - v) ^ 2) /
      (1 - 2 * γ) =
      Matrix.weightedNorm D (x - v) ^ 2 +
        (2 * γ / (1 - 2 * γ)) * Matrix.weightedNorm D (u - v) ^ 2 -
        (1 / (1 - 2 * γ)) * Matrix.weightedNorm D (w - v) ^ 2 := by
    field_simp [hden.ne']
  linarith

/-- Inclusion $\mathcal{R}_{C,\gamma}^D(u, v) \subseteq \mathcal{P}_{C,\zeta}^D(u, v)$
for $0 \le \gamma < 1/2$ and $\zeta = 1 - 2\gamma$. -/
theorem inexactProjR_subset_inexactProjP {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ C)
    (v : EuclideanSpace ℝ (Fin n)) {γ ζ : ℝ} (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1 / 2)
    (hζ : ζ = 1 - 2 * γ) :
    inexactProjR C D γ u v ⊆ inexactProjP C D ζ u v := by
  intro w hw
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  have hp_mem : exactProj C D v ∈ C := exactProj_mem hμ hD hC_ne hC_closed hC_conv v
  have hcond :=
    weightedNorm_sub_sq_le_of_mem_inexactProjR hD_pos.posSemidef hu hp_mem hγ_nn hγ_lt hw
  have hden : 0 < 1 - 2 * γ := by linarith
  have hmul : (1 - 2 * γ) * Matrix.weightedNorm D (w - exactProj C D v) ^ 2 ≤
      (1 - 2 * γ) * Matrix.weightedNorm D (exactProj C D v - v) ^ 2 +
        2 * γ * Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (w - v) ^ 2 := by
    have hmul' := (mul_le_mul_iff_right₀ hden).mpr hcond
    have heq : ((Matrix.weightedNorm D (exactProj C D v - v) ^ 2 +
        2 * γ / (1 - 2 * γ) * Matrix.weightedNorm D (u - v) ^ 2 -
        1 / (1 - 2 * γ) * Matrix.weightedNorm D (w - v) ^ 2) * (1 - 2 * γ)) =
        (1 - 2 * γ) * Matrix.weightedNorm D (exactProj C D v - v) ^ 2 +
          2 * γ * Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (w - v) ^ 2 := by
      field_simp [hden.ne']
    linarith
  refine ⟨(mem_inexactProjR_iff.mp hw).1, ?_⟩
  subst hζ
  have h1mz : 1 - (1 - 2 * γ) = 2 * γ := by ring
  rw [h1mz]
  nlinarith [sq_nonneg (Matrix.weightedNorm D (w - exactProj C D v))]

/-- Whenever $u \neq \mathcal{P}_C^D(v)$, taking $\gamma = 3/8$ and $\zeta = 1/4 = 1 - 2\gamma$,
the midpoint $\bar{w} = \frac{1}{2}(\mathcal{P}_C^D(v) + u)$ lies in
$\mathcal{P}_{C,\zeta}^D(u, v) \setminus \mathcal{R}_{C,\gamma}^D(u, v)$. -/
theorem midpoint_mem_inexactProjP_not_mem_inexactProjR {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ C)
    (hne : u ≠ exactProj C D v) :
    let wBar := (1 / 2 : ℝ) • (exactProj C D v + u)
    wBar ∈ inexactProjP C D (1 / 4) u v ∧ wBar ∉ inexactProjR C D (3 / 8) u v := by
  intro wBar
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  set p := exactProj C D v
  have hp_mem : p ∈ C := exactProj_mem hμ hD hC_ne hC_closed hC_conv v
  have hwBar_mem : wBar ∈ C := by
    have hcomb := hC_conv hp_mem hu (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa only [wBar, smul_add] using hcomb
  refine ⟨⟨hwBar_mem, ?_⟩, ?_⟩
  · have hmid_sub : wBar - v = (1 / 2 : ℝ) • (p - v) + (1 / 2 : ℝ) • (u - v) := by
      simp only [wBar, smul_add]; module
    rw [hmid_sub, Matrix.weightedNorm_add_sq_of_posSemidef hD_pos.posSemidef,
      Matrix.weightedNorm_smul, Matrix.weightedNorm_smul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      map_smul, real_inner_smul_left, real_inner_smul_right]
    have hcs := (le_abs_self _).trans (abs_inner_toEuclideanLin_le_weightedNorm
      hD_pos.posSemidef (p - v) (u - v))
    have hpu := exactProj_weightedNorm_le hμ hD hC_ne hC_closed hC_conv v hu
    have hcross : ⟪D.toEuclideanLin (p - v), u - v⟫_ℝ ≤ Matrix.weightedNorm D (u - v) ^ 2 :=
      hcs.trans (by nlinarith [Matrix.weightedNorm_nonneg D (p - v),
        Matrix.weightedNorm_nonneg D (u - v)])
    linarith
  · intro hmem
    set wt := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • wBar
    have hwt_mem : wt ∈ C := hC_conv hp_mem hwBar_mem (by norm_num) (by norm_num) (by norm_num)
    have hvi := (mem_inexactProjR_iff.mp hmem).2 wt hwt_mem
    have hdiff_wt : wt - wBar = (1 / 2 : ℝ) • (p - wBar) := by
      simp only [wt]; module
    have hp_wBar : p - wBar = -(wBar - p) := by abel
    have hwBar_u : wBar - u = (1 / 2 : ℝ) • (p - u) := by
      simp only [wBar, smul_add]; module
    have hwBar_p : wBar - p = (1 / 2 : ℝ) • (u - p) := by
      simp only [wBar, smul_add]; module
    have hlin : D.toEuclideanLin (v - wBar) =
        D.toEuclideanLin (v - p) - D.toEuclideanLin (wBar - p) := by
      rw [← map_sub]; congr 1; abel
    have hinner_eq : ⟪D.toEuclideanLin (v - wBar), wt - wBar⟫_ℝ =
        (1 / 2 : ℝ) * Matrix.weightedNorm D (wBar - u) ^ 2 -
          (1 / 4 : ℝ) * ⟪D.toEuclideanLin (v - p), u - p⟫_ℝ := by
      rw [hdiff_wt, real_inner_smul_right, hlin, inner_sub_left, hwBar_p, map_smul,
        real_inner_smul_left,
        show p - wBar = (-(1 / 2 : ℝ)) • (u - p) by rw [hp_wBar, hwBar_p]; module,
        real_inner_smul_right, real_inner_smul_right,
        ← Matrix.inner_toEuclideanLin_comm hD_pos.isHermitian (u - p) (u - p),
        ← Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef (u - p)]
      have hwu : Matrix.weightedNorm D (wBar - u) ^ 2 =
          (1 / 4 : ℝ) * Matrix.weightedNorm D (u - p) ^ 2 := by
        rw [show wBar - u = (-(1 / 2 : ℝ)) • (u - p) by rw [hwBar_u]; module,
          Matrix.weightedNorm_smul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      rw [hwu]
      ring
    have hp_vi := exactProj_vi hμ hD hC_ne hC_closed hC_conv v u hu
    have hlower : (1 / 2 : ℝ) * Matrix.weightedNorm D (wBar - u) ^ 2 ≤
        ⟪D.toEuclideanLin (v - wBar), wt - wBar⟫_ℝ := by linarith
    have hpos : 0 < Matrix.weightedNorm D (wBar - u) ^ 2 := by
      have hwBar_ne : wBar - u ≠ 0 := by
        intro h0
        apply hne
        have heq : (1 / 2 : ℝ) • (p - u) = 0 := by rw [← hwBar_u]; exact h0
        have hpu0 := (smul_eq_zero.mp heq).resolve_left (by norm_num)
        exact (sub_eq_zero.mp hpu0).symm
      exact sq_pos_of_ne_zero (fun h0 ↦ hwBar_ne
        ((Matrix.weightedNorm_eq_zero_iff_of_posDef hD_pos).mp h0))
    linarith

/-- Existence witness showing $\mathcal{P}_{C,\zeta}^D(u, v) \not\subseteq
\mathcal{R}_{C,\gamma}^D(u, v)$ on `EuclideanSpace ℝ (Fin n)` whenever `[NeZero n]`. -/
theorem exists_not_inexactProjP_subset_inexactProjR [NeZero n] :
    ∃ (C : Set (EuclideanSpace ℝ (Fin n))) (D : Matrix (Fin n) (Fin n) ℝ)
      (u v : EuclideanSpace ℝ (Fin n)) (γ ζ : ℝ),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ D ∈ scaledMatrixSet n 1 ∧ u ∈ C ∧
      0 ≤ γ ∧ γ < 1 / 2 ∧ ζ = 1 - 2 * γ ∧
      ¬ (inexactProjP C D ζ u v ⊆ inexactProjR C D γ u v) := by
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  refine ⟨Set.univ, 1, u, 0, 3 / 8, 1 / 4, Set.univ_nonempty, isClosed_univ, convex_univ,
    one_mem_scaledMatrixSet le_rfl, Set.mem_univ u, by norm_num, by norm_num, by norm_num, ?_⟩
  have hproj0 : exactProj Set.univ (1 : Matrix (Fin n) (Fin n) ℝ) 0 = 0 := by
    symm
    rw [exactProj_eq_iff_vi le_rfl (one_mem_scaledMatrixSet le_rfl)
      Set.univ_nonempty isClosed_univ convex_univ]
    simp
  have hne : u ≠ exactProj Set.univ (1 : Matrix (Fin n) (Fin n) ℝ) 0 := by
    rw [hproj0]
    intro h0
    have h00 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) h0
    simp [u] at h00
  have hsep := midpoint_mem_inexactProjP_not_mem_inexactProjR le_rfl
    (one_mem_scaledMatrixSet le_rfl) Set.univ_nonempty isClosed_univ convex_univ
    (Set.mem_univ u) hne
  intro hsub
  exact hsep.2 (hsub hsep.1)

end InexactProjR

end Papers.arxiv_2106_04786
