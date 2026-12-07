module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costanza Conti, Sergio López-Ureña,
   Dionisio F. Yáñez, "Weighted least squares subdivision schemes for noisy data on triangular
   meshes", arXiv:2507.18976, https://arxiv.org/abs/2507.18976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18976.Triangulation
public import Papers.arxiv_2507_18976.UniformConvergence

import Mathlib.Tactic.IntervalCases

/-!
# Regular Subdivision Masks for Equilateral and Triangular-Rectangular Grids

This module formalizes Section 5 (subdivision mask extraction, explicit masks and positivity for
equilateral and triangular-rectangular grids under constant and hat weights, and non-separability)
from Conti, López-Ureña, and Yáñez, *Weighted least squares subdivision schemes for noisy data on
triangular meshes* (`arXiv:2507.18976`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_18976.subdivMaskCoeff`, `subdivMaskMatrix`,
  `uniformSubdivStep_eq_mask_sum`, `uniformSubdivStep_eq_maskMatrix_sum`: $7 \times 7$ stationary
  subdivision mask extraction and equivalence with `uniformSubdivStep` whenever all parity
  stencils have mask offsets in $[-3, 3]^2$.
* `Papers.arxiv_2507_18976.equilateral_diam`, `dist_sq_equilateral`,
  `equilateral_stencil_00`, `equilateral_stencil_10`, `equilateral_stencil_01`,
  `equilateral_stencil_11`: generating triangle diameter, exact Euclidean distance-squared formula,
  and all four parity stencils on the equilateral grid for $\frac{3}{2} < L < \sqrt{3}$.
* `Papers.arxiv_2507_18976.equilateralConstMask`, `equilateral_const_mask_eq`,
  `EquilateralHatCoeffs`, `equilateralHatCoeffs`, `equilateralHatMask`,
  `equilateral_hat_mask_eq`, `equilateral_hat_mask_pos`: exact $7 \times 7$ constant-weight and
  hat-weight masks on the equilateral grid and strict positivity on $(\frac{3}{2}, \sqrt{3})$.
* `Papers.arxiv_2507_18976.rectGrid_diam`, `dist_sq_rect`, `rect_stencil_00`,
  `rect_stencil_10`, `rect_stencil_01`, `rect_stencil_11`: generating triangle diameter, distance
  formula, and all four parity stencils on the triangular-rectangular grid for
  $\frac{\sqrt{10}}{2} < L < \frac{\sqrt{13}}{2}$.
* `Papers.arxiv_2507_18976.rectConstMask`, `rect_const_mask_eq`, `RectHatCoeffs`,
  `rectHatCoeffs`, `rectHatMask`, `rect_hat_mask_eq`, `rect_hat_mask_pos`: exact $7 \times 7$
  constant-weight and hat-weight masks (including the $\frac{1}{72}$ normalization factor) and
  positivity on $(\frac{\sqrt{10}}{2}, \frac{\sqrt{13}}{2})$.
* `Papers.arxiv_2507_18976.equilateral_not_separable`, `rect_not_separable`:
  non-separability of the equilateral and triangular-rectangular subdivision masks, plus concrete
  benchmark verifications at $L = \frac{16}{10}$ and $L = \frac{7}{4}$.

## Source correspondence

* Section 5: `subdivMaskCoeff`, `subdivMaskMatrix`,
  `uniformSubdivStep_eq_mask_sum`, `uniformSubdivStep_eq_maskMatrix_sum`.
* Section 5.1 (Equilateral grid, Figure `\ref{fig:equilateral_rings}`):
  `equilateral_diam`, `dist_sq_equilateral`, `equilateral_stencil_00`,
  `equilateral_stencil_10`, `equilateral_stencil_01`, `equilateral_stencil_11`,
  `equilateralConstMask`, `equilateral_const_mask_eq`, `equilateralHatCoeffs`,
  `equilateralHatMask`, `equilateral_hat_mask_eq`, `equilateral_hat_mask_pos`.
* Section 5.2 (Triangular-rectangular grid, Figure `\ref{fig:rectangular_rings}`):
  `rectGrid_diam`, `dist_sq_rect`, `rect_stencil_00`, `rect_stencil_10`, `rect_stencil_01`,
  `rect_stencil_11`, `rectConstMask`, `rect_const_mask_eq`, `rectHatCoeffs`, `rectHatMask`,
  `rect_hat_mask_eq`, `rect_hat_mask_pos`.
* Section 5.3 (Comparison of the basic limit functions / non-separability):
  `equilateral_not_separable`, `rect_not_separable`.

## Formalization Notes

* In Section 5.2 (and Figure `\ref{fig:rectangular_rings}`), the stated parameter range
  $\frac{3}{2} < L < \frac{\sqrt{13}}{2}$ is insufficient on the lower end: for
  $\frac{3}{2} < L \le \frac{\sqrt{10}}{2}$ (e.g. $L = \frac{31}{20}$, even though
  $\mathrm{diam}(\mathbb{Z}^2) = \sqrt{2} < L$), the eight vertices at distance
  $\frac{\sqrt{10}}{2}$ from $\mathbf{v}^1_{(1,1)}$ fall outside the $L$-ball stencil, leaving
  only $4$ points instead of $12$, violating the stated $7 \times 7$ masks and making the
  coefficient $a$ non-positive (`rect_range_erratum_const_counterexample`,
  `rect_range_erratum_hat_counterexample`). The sharp range yielding the stated stencils and
  positive masks is $\frac{\sqrt{10}}{2} < L < \frac{\sqrt{13}}{2}$.
* In Section 5.2, the display matrix for $W(\cdot) = 1 - \cdot$ omits the leading $\frac{1}{72}$
  factor present in the constant-weight display matrix; without $\frac{1}{72}$, the parity
  sub-masks sum to $72$ rather than $1$ (`rect_hat_unnormalized_sum_erratum`). Including the
  $\frac{1}{72}$ factor in `rectHatCoeffs` and `rectHatMask` restores exact equality with the
  subdivision weights.
-/

@[expose] public section

namespace Papers.arxiv_2507_18976

open scoped BigOperators Matrix

/-! ### Private norm, radical, and parity helpers -/

private lemma norm_mkR2_sq (x y : ℝ) : ‖mkR2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, mkR2_apply_zero, mkR2_apply_one]

private lemma norm_mkR2_eq_sqrt (x y : ℝ) : ‖mkR2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_mkR2_sq]

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_eight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_nine : Real.sqrt 9 = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma hat_ratio_2L (x d L : ℝ) (hL : L ≠ 0) (hd : d ≠ 0) :
    (1 - x / (2 * L)) / (d / (2 * L)) = (2 * L - x) / d := by field_simp [hL, hd]

private lemma rect_hat_ratio_00 (x d L : ℝ) (hL : L ≠ 0) (hd : d ≠ 0) :
    (1 - x / (2 * L)) / (-d / L) = (1 / 72 : ℝ) * (-72 * (L - x / 2) / d) := by
  field_simp [hL, hd]

private lemma rect_hat_ratio_2 (x d L : ℝ) (hL : L ≠ 0) (hd : d ≠ 0) :
    (1 - x / (2 * L)) / (-(2 * d) / L) = (1 / 72 : ℝ) * (-18 * (2 * L - x) / d) := by
  field_simp [hL, hd]; ring

private lemma parityDecomp' (l : ℤ × ℤ) :
    let q : ℤ × ℤ := (l.1 / 2, l.2 / 2); let r : ℤ × ℤ := (l.1 % 2, l.2 % 2)
    l = (2 * q.1 + r.1, 2 * q.2 + r.2) ∧ r.1 ∈ ({0, 1} : Set ℤ) ∧ r.2 ∈ ({0, 1} : Set ℤ) := by
  refine ⟨by ext <;> dsimp <;> omega, ?_, ?_⟩ <;>
    [rcases Int.emod_two_eq_zero_or_one l.1 with h | h;
     rcases Int.emod_two_eq_zero_or_one l.2 with h | h] <;> simp [h]

private lemma muCoeff_image_smul {ι ι' : Type*} [DecidableEq ι'] (s : Finset ι) (f : ι → ι')
    (hf : Function.Injective f) (v₁ : ι' → R2) (w₁ : ι' → ℝ) (v₀ : ι → R2) (w₀ : ι → ℝ)
    (c : ℝ) (hv : ∀ d, v₁ (f d) = c • v₀ d) (hw : ∀ d, w₁ (f d) = w₀ d) (d : ι) :
    muCoeff (s.image f) v₁ w₁ (f d) = c ^ 4 * muCoeff s v₀ w₀ d := by
  rw [muCoeff_eq_half_sum, muCoeff_eq_half_sum]
  conv_lhs => arg 2; rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
  have hinner : ∀ a ∈ s, (∑ j ∈ s.image f, w₁ (f a) * w₁ j * det2Pts (v₁ (f a)) (v₁ j) *
      det3Pts (v₁ (f d)) (v₁ (f a)) (v₁ j)) =
      ∑ b ∈ s, c ^ 4 * (w₀ a * w₀ b * det2Pts (v₀ a) (v₀ b) *
        det3Pts (v₀ d) (v₀ a) (v₀ b)) := fun a _ ↦ by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hv a, hv b, hv d, hw a, hw b, det2Pts_smul_smul, det3Pts_smul]; ring
  rw [Finset.sum_congr rfl hinner]; simp_rw [← Finset.mul_sum]; ring

private lemma uniformAlpha_parity_general (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) (k : ℕ)
    (l i q r : ℤ × ℤ) (hl : l = (2 * q.1 + r.1, 2 * q.2 + r.2)) :
    uniformAlpha G W L k l i = uniformAlpha G W L 0 r (i - q) := by
  rw [uniformAlpha_def, uniformAlpha_def]
  set s := uniformStencil G L 0 r; set f : ℤ × ℤ → ℤ × ℤ := fun d ↦ d + q
  have hf_inj : Function.Injective f := fun a b h ↦ by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [f, Prod.fst_add, Prod.snd_add] at h1 h2; ext <;> omega
  set v₁ : ℤ × ℤ → R2 := fun j ↦ G.vertex k j - G.vertex (k + 1) l
  set w₁ := uniformWeight G W L k l
  set v₀ : ℤ × ℤ → R2 := fun j ↦ G.vertex 0 j - G.vertex 1 r
  set w₀ := uniformWeight G W L 0 r; set c : ℝ := (2⁻¹ : ℝ) ^ k
  have hv_comp : ∀ d, v₁ (f d) = c • v₀ d := fun d ↦ by
    have hv := vertex_sub_eq_parity G k l (f d) q r hl
    rw [show f d - q = d by ext <;> simp [f]] at hv
    calc v₁ (f d) = -(G.vertex (k + 1) l - G.vertex k (f d)) := by dsimp [v₁]; abel
      _ = -(c • (G.vertex 1 r - G.vertex 0 d)) := by rw [hv]
      _ = c • v₀ d := by dsimp [v₀]; rw [← smul_neg, neg_sub]
  have hw_comp : ∀ d, w₁ (f d) = w₀ d := fun d ↦ by
    simpa [w₁, w₀, show f d - q = d by ext <;> simp [f]] using
      uniformWeight_parity G W L k l (f d) q r hl
  have hmu : muCoeff (s.image f) v₁ w₁ i = c ^ 4 * muCoeff s v₀ w₀ (i - q) := by
    conv_lhs => rw [show i = f (i - q) by ext <;> simp [f]]
    exact muCoeff_image_smul s f hf_inj v₁ w₁ v₀ w₀ c hv_comp hw_comp (i - q)
  have hden : wlsDenom (s.image f) v₁ w₁ = c ^ 4 * wlsDenom s v₀ w₀ := by
    rw [wlsDenom_def, wlsDenom_def, Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hw_comp a, muCoeff_image_smul s f hf_inj v₁ w₁ v₀ w₀ c hv_comp hw_comp a]; ring
  rw [uniformStencil_eq_image_parity G L k l q r hl, wlsAlpha_def, wlsAlpha_def,
    hmu, hden, show w₁ i = w₀ (i - q) from uniformWeight_parity G W L k l i q r hl]
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 (by positivity)
  rw [show w₀ (i - q) * (c ^ 4 * muCoeff s v₀ w₀ (i - q)) =
      c ^ 4 * (w₀ (i - q) * muCoeff s v₀ w₀ (i - q)) by ring, mul_div_mul_left _ _ hc4]

/-! ### Subdivision mask extraction and convolution equivalence -/

/-- The bivariate subdivision mask coefficient at mask offset `m : ℤ × ℤ`, extracted from the
level-`0` parity rule at `r = (m.1 % 2, m.2 % 2)` and stencil offset `d = ((m.1 + r.1) / 2,
(m.2 + r.2) / 2)` satisfying `2 * d - r = m`. -/
noncomputable def subdivMaskCoeff (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) (m : ℤ × ℤ) : ℝ :=
  let r : ℤ × ℤ := (m.1 % 2, m.2 % 2)
  let d : ℤ × ℤ := ((m.1 + r.1) / 2, (m.2 + r.2) / 2)
  if d ∈ uniformStencil G L 0 r then uniformAlpha G W L 0 r d else 0

/-- Definitional unfolding of `subdivMaskCoeff`. -/
theorem subdivMaskCoeff_def (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) (m : ℤ × ℤ) :
    subdivMaskCoeff G W L m =
      let r : ℤ × ℤ := (m.1 % 2, m.2 % 2)
      let d : ℤ × ℤ := ((m.1 + r.1) / 2, (m.2 + r.2) / 2)
      if d ∈ uniformStencil G L 0 r then uniformAlpha G W L 0 r d else 0 := rfl

/-- Evaluation of `subdivMaskCoeff` on a parity-indexed offset `(2 * d.1 - r.1, 2 * d.2 - r.2)`
for `r ∈ {0, 1}²`. -/
theorem subdivMaskCoeff_parity (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) {r : ℤ × ℤ}
    (hr1 : r.1 ∈ ({0, 1} : Set ℤ)) (hr2 : r.2 ∈ ({0, 1} : Set ℤ)) (d : ℤ × ℤ) :
    subdivMaskCoeff G W L (2 * d.1 - r.1, 2 * d.2 - r.2) =
      if d ∈ uniformStencil G L 0 r then uniformAlpha G W L 0 r d else 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 hr2
  have hmod1 : (2 * d.1 - r.1) % 2 = r.1 := by rcases hr1 with h | h <;> rw [h] <;> omega
  have hmod2 : (2 * d.2 - r.2) % 2 = r.2 := by rcases hr2 with h | h <;> rw [h] <;> omega
  have hdiv1 : (2 * d.1 - r.1 + r.1) / 2 = d.1 := by omega
  have hdiv2 : (2 * d.2 - r.2 + r.2) / 2 = d.2 := by omega
  rw [subdivMaskCoeff_def]; dsimp only; rw [hmod1, hmod2, hdiv1, hdiv2]

/-- Value of `subdivMaskCoeff` at an active stencil point. -/
theorem subdivMaskCoeff_of_mem (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) {r : ℤ × ℤ}
    (hr1 : r.1 ∈ ({0, 1} : Set ℤ)) (hr2 : r.2 ∈ ({0, 1} : Set ℤ)) {d : ℤ × ℤ}
    (hd : d ∈ uniformStencil G L 0 r) :
    subdivMaskCoeff G W L (2 * d.1 - r.1, 2 * d.2 - r.2) = uniformAlpha G W L 0 r d := by
  rw [subdivMaskCoeff_parity G W L hr1 hr2 d, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

/-- Vanishing of `subdivMaskCoeff` outside the parity stencil. -/
theorem subdivMaskCoeff_of_not_mem (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) {r : ℤ × ℤ}
    (hr1 : r.1 ∈ ({0, 1} : Set ℤ)) (hr2 : r.2 ∈ ({0, 1} : Set ℤ)) {d : ℤ × ℤ}
    (hd : d ∉ uniformStencil G L 0 r) :
    subdivMaskCoeff G W L (2 * d.1 - r.1, 2 * d.2 - r.2) = 0 := by
  rw [subdivMaskCoeff_parity G W L hr1 hr2 d, ite_eq_right_iff.mpr fun h ↦ absurd h hd]

/-- Central reflection symmetry of `subdivMaskCoeff` on any uniform grid when `G.diam < L` and
`W > 0` on `[0, 1)`. -/
theorem subdivMaskCoeff_neg (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ} (hL : G.diam < L)
    (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t) (m : ℤ × ℤ) :
    subdivMaskCoeff G W L (-m) = subdivMaskCoeff G W L m := by
  let r : ℤ × ℤ := (m.1 % 2, m.2 % 2); let d : ℤ × ℤ := ((m.1 + r.1) / 2, (m.2 + r.2) / 2)
  have hm_eq : m = (2 * d.1 - r.1, 2 * d.2 - r.2) := by ext <;> dsimp [r, d] <;> omega
  have hneg_eq : -m = (2 * (r - d).1 - r.1, 2 * (r - d).2 - r.2) := by
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] <;>
      dsimp [r, d] <;> omega
  have hr1 : r.1 ∈ ({0, 1} : Set ℤ) := by
    rcases Int.emod_two_eq_zero_or_one m.1 with h | h <;> simp [r, h]
  have hr2 : r.2 ∈ ({0, 1} : Set ℤ) := by
    rcases Int.emod_two_eq_zero_or_one m.2 with h | h <;> simp [r, h]
  rw [hneg_eq, subdivMaskCoeff_parity G W L hr1 hr2 (r - d)]
  conv_rhs => rw [hm_eq, subdivMaskCoeff_parity G W L hr1 hr2 d]
  have hmem_iff : r - d ∈ uniformStencil G L 0 r ↔ d ∈ uniformStencil G L 0 r :=
    ⟨fun h ↦ by simpa [sub_sub_cancel] using mem_uniformStencil_sub G L 0 h,
      mem_uniformStencil_sub G L 0⟩
  by_cases hd : d ∈ uniformStencil G L 0 r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmem_iff.mpr hd) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hd h,
      uniformAlpha_eq_weight_div_sum G hL hW 0 r (r - d),
      uniformAlpha_eq_weight_div_sum G hL hW 0 r d, ← uniformWeight_symm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hmem_iff.mp h) hd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd]

/-- The $7 \times 7$ subdivision mask matrix indexing offsets `((row : ℤ) - 3, (col : ℤ) - 3)`
in `{-3, ..., 3}²`. -/
noncomputable def subdivMaskMatrix (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun (row col : Fin 7) ↦ subdivMaskCoeff G W L ((row : ℤ) - 3, (col : ℤ) - 3)

/-- Definitional unfolding of `subdivMaskMatrix`. -/
theorem subdivMaskMatrix_def (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) :
    subdivMaskMatrix G W L =
      Matrix.of fun (row col : Fin 7) ↦
        subdivMaskCoeff G W L ((row : ℤ) - 3, (col : ℤ) - 3) := rfl

/-- Entrywise evaluation of `subdivMaskMatrix`. -/
@[simp, grind =]
theorem subdivMaskMatrix_apply (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) (row col : Fin 7) :
    subdivMaskMatrix G W L row col = subdivMaskCoeff G W L ((row : ℤ) - 3, (col : ℤ) - 3) :=
  rfl

/-- Equivalence between `uniformSubdivStep` and bivariate mask convolution over `[-3, 3]²`
whenever all four parity stencils have mask offsets `2 * d - r` inside `[-3, 3]²`. -/
theorem uniformSubdivStep_eq_mask_sum (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ)
    (hsupp : ∀ r ∈ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ),
      ∀ d ∈ uniformStencil G L 0 r,
        (2 * d.1 - r.1, 2 * d.2 - r.2) ∈ (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3))
    (k : ℕ) (z : ℤ × ℤ → ℝ) (l : ℤ × ℤ) :
    uniformSubdivStep G W L k z l =
      ∑ m ∈ Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3,
        if m.1 % 2 = l.1 % 2 ∧ m.2 % 2 = l.2 % 2 then
          subdivMaskCoeff G W L m * z ((l.1 + m.1) / 2, (l.2 + m.2) / 2)
        else 0 := by
  obtain ⟨hl, hr1, hr2⟩ := parityDecomp' l
  set q : ℤ × ℤ := (l.1 / 2, l.2 / 2); set r : ℤ × ℤ := (l.1 % 2, l.2 % 2)
  have hr_mem : r ∈ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ) := by
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 hr2; exact ⟨hr1, hr2⟩
  let φ : ℤ × ℤ → ℤ × ℤ := fun d ↦ (2 * d.1 - r.1, 2 * d.2 - r.2)
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab
    simp only [φ] at h1 h2; ext <;> omega
  have hstep : uniformSubdivStep G W L k z l =
      ∑ d ∈ uniformStencil G L 0 r, uniformAlpha G W L 0 r d * z (d + q) := by
    rw [uniformSubdivStep_def, uniformStencil_eq_image_parity G L k l q r hl,
      Finset.sum_image (fun a _ b _ hab ↦ by
        have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2; ext <;> omega)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [uniformAlpha_parity_general G W L k l (d + q) q r hl,
      show d + q - q = d by ext <;> simp]
  have himg_eq : (∑ d ∈ uniformStencil G L 0 r, uniformAlpha G W L 0 r d * z (d + q)) =
      ∑ m ∈ (uniformStencil G L 0 r).image φ,
        if m.1 % 2 = l.1 % 2 ∧ m.2 % 2 = l.2 % 2 then
          subdivMaskCoeff G W L m * z ((l.1 + m.1) / 2, (l.2 + m.2) / 2) else 0 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hφ_inj hab)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 hr2
    have hmod1 : (φ d).1 % 2 = l.1 % 2 := by rcases hr1 with h | h <;> dsimp [φ, r] at h ⊢ <;> omega
    have hmod2 : (φ d).2 % 2 = l.2 % 2 := by rcases hr2 with h | h <;> dsimp [φ, r] at h ⊢ <;> omega
    have hidx : ((l.1 + (φ d).1) / 2, (l.2 + (φ d).2) / 2) = d + q := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, φ] <;> dsimp [q, r] <;> omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmod1, hmod2⟩ h, hidx,
      subdivMaskCoeff_of_mem G W L (by simpa using hr1) (by simpa using hr2) hd]
  rw [hstep, himg_eq]
  refine Finset.sum_subset (fun m hm ↦ by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm; exact hsupp r hr_mem d hd) ?_
  intro m _ hm_not
  split_ifs with hpar
  · let d : ℤ × ℤ := ((m.1 + r.1) / 2, (m.2 + r.2) / 2)
    have hm_eq : m = (2 * d.1 - r.1, 2 * d.2 - r.2) := by
      ext <;> dsimp [d, r] <;> have := hpar.1 <;> have := hpar.2 <;> omega
    have hd_not : d ∉ uniformStencil G L 0 r := fun h ↦
      hm_not (Finset.mem_image.mpr ⟨d, h, hm_eq.symm⟩)
    rw [hm_eq, subdivMaskCoeff_of_not_mem G W L hr1 hr2 hd_not, zero_mul]
  · rfl

/-- Equivalent $7 \times 7$ matrix convolution form of `uniformSubdivStep_eq_mask_sum`. -/
theorem uniformSubdivStep_eq_maskMatrix_sum (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ)
    (hsupp : ∀ r ∈ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ),
      ∀ d ∈ uniformStencil G L 0 r,
        (2 * d.1 - r.1, 2 * d.2 - r.2) ∈ (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3))
    (k : ℕ) (z : ℤ × ℤ → ℝ) (l : ℤ × ℤ) :
    uniformSubdivStep G W L k z l =
      ∑ row : Fin 7, ∑ col : Fin 7,
        let m : ℤ × ℤ := ((row : ℤ) - 3, (col : ℤ) - 3)
        if m.1 % 2 = l.1 % 2 ∧ m.2 % 2 = l.2 % 2 then
          subdivMaskMatrix G W L row col * z ((l.1 + m.1) / 2, (l.2 + m.2) / 2)
        else 0 := by
  rw [uniformSubdivStep_eq_mask_sum G W L hsupp k z l, Finset.sum_product]
  have hrow : ∀ f : ℤ → ℝ,
      (∑ x ∈ Finset.Icc (-3 : ℤ) 3, f x) = ∑ row : Fin 7, f ((row : ℤ) - 3) := fun f ↦ by
    have huniv : Finset.Icc (-3 : ℤ) 3 =
        (Finset.univ : Finset (Fin 7)).image (fun r : Fin 7 ↦ (r : ℤ) - 3) := by decide
    rw [huniv, Finset.sum_image]
    intro a _ b _ hab
    exact Fin.ext (Nat.cast_injective (by linarith : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ)))
  rw [hrow]; refine Finset.sum_congr rfl fun row _ ↦ ?_
  rw [hrow]; simp only [subdivMaskMatrix_apply]

/-! ### Section 5.1: Equilateral Grid Stencils, Masks, and Positivity -/

/-- The generating triangle diameter of `equilateralGrid` is `1`. -/
theorem equilateral_diam : equilateralGrid.diam = 1 := by
  have he1 : ‖equilateralGrid.e1‖ = 1 := by rw [equilateralGrid_e1, norm_mkR2_eq_sqrt]; norm_num
  have hsq3 : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have he2 : ‖equilateralGrid.e2‖ = 1 := by
    rw [equilateralGrid_e2, norm_mkR2_eq_sqrt, hsq3]; norm_num
  have hsq12 : (1 - 1 / 2 : ℝ) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 := by
    rw [zero_sub, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have he12 : ‖equilateralGrid.e1 - equilateralGrid.e2‖ = 1 := by
    rw [equilateralGrid_e1, equilateralGrid_e2, mkR2_sub, norm_mkR2_eq_sqrt, hsq12]; norm_num
  rw [UniformGrid.diam_def, he1, he2, he12, max_self, max_self]

/-- Exact squared Euclidean distance formula between level-`0` and level-`1` vertices on
`equilateralGrid`. -/
theorem dist_sq_equilateral (i r : ℤ × ℤ) :
    dist (equilateralGrid.vertex 0 i) (equilateralGrid.vertex 1 r) ^ 2 =
      ((2 * i.1 - r.1 : ℝ) ^ 2 + (2 * i.1 - r.1 : ℝ) * (2 * i.2 - r.2 : ℝ) +
        (2 * i.2 - r.2 : ℝ) ^ 2) / 4 := by
  rw [dist_eq_norm, UniformGrid.vertex_zero, UniformGrid.vertex_def, pow_one,
    UniformGrid.toR2_def, UniformGrid.toR2_def, equilateralGrid_e1, equilateralGrid_e2]
  simp only [mkR2_smul, mkR2_add, mkR2_sub, mul_one, mul_zero]; rw [norm_mkR2_sq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq, show
    (((i.1 : ℝ) + (i.2 : ℝ) * (1 / 2)) - 2⁻¹ * ((r.1 : ℝ) + (r.2 : ℝ) * (1 / 2))) ^ 2 +
      ((i.2 : ℝ) * (Real.sqrt 3 / 2) - 2⁻¹ * ((r.2 : ℝ) * (Real.sqrt 3 / 2))) ^ 2 =
    ((2 * (i.1 : ℝ) - (r.1 : ℝ)) ^ 2 + (2 * (i.1 : ℝ) - (r.1 : ℝ)) * (2 * (i.2 : ℝ) - (r.2 : ℝ)) +
      (2 * (i.2 : ℝ) - (r.2 : ℝ)) ^ 2) / 4 -
    ((2 * (i.2 : ℝ) - (r.2 : ℝ)) ^ 2 / 16) * (3 - Real.sqrt 3 ^ 2) by ring]

private lemma equilateral_int_bound {a b : ℤ} (h : a ^ 2 + a * b + b ^ 2 < 12) :
    |a| ≤ 4 ∧ |b| ≤ 3 := by
  have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 < 48 := by linarith
  have hb2 : b ^ 2 < 16 := by nlinarith [sq_nonneg (2 * a + b)]
  have hb : -3 ≤ b ∧ b ≤ 3 := by constructor <;> nlinarith
  have hab2 : (2 * a + b) ^ 2 < 48 := by nlinarith [sq_nonneg b]
  have hab : -6 ≤ 2 * a + b ∧ 2 * a + b ≤ 6 := by constructor <;> nlinarith
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr hb⟩

private lemma equilateral_q_gap :
    ∀ a ∈ Finset.Icc (-4 : ℤ) 4, ∀ b ∈ Finset.Icc (-4 : ℤ) 4,
      a ^ 2 + a * b + b ^ 2 < 12 → a ^ 2 + a * b + b ^ 2 ≤ 9 := by decide

private lemma equilateral_stencil_eq_filter {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3)
    {r : ℤ × ℤ} (hr1 : r.1 ∈ ({0, 1} : Set ℤ)) (hr2 : r.2 ∈ ({0, 1} : Set ℤ)) :
    uniformStencil equilateralGrid L 0 r =
      (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter (fun i ↦
        (2 * i.1 - r.1) ^ 2 + (2 * i.1 - r.1) * (2 * i.2 - r.2) +
          (2 * i.2 - r.2) ^ 2 ≤ 9) := by
  have hLpos : 0 < L := by linarith
  have hLsq1 : (9 : ℝ) < 4 * L ^ 2 := by nlinarith
  have hLsq2 : 4 * L ^ 2 < 12 := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 3]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 hr2
  ext i; rw [mem_uniformStencil_iff, pow_zero, one_mul, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc]
  let a : ℤ := 2 * i.1 - r.1; let b : ℤ := 2 * i.2 - r.2
  have hdist : dist (equilateralGrid.vertex 0 i) (equilateralGrid.vertex 1 r) < L ↔
      ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) < 4 * L ^ 2 := by
    rw [← sq_lt_sq₀ dist_nonneg hLpos.le, dist_sq_equilateral]
    have hcast : ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) = (2 * i.1 - r.1 : ℝ) ^ 2 +
        (2 * i.1 - r.1 : ℝ) * (2 * i.2 - r.2 : ℝ) + (2 * i.2 - r.2 : ℝ) ^ 2 := by
      push_cast [a, b]; ring
    rw [hcast]; constructor <;> intro h <;> linarith
  rw [hdist]; constructor
  · intro hlt
    have hq12 : a ^ 2 + a * b + b ^ 2 < 12 := by exact_mod_cast lt_trans hlt hLsq2
    obtain ⟨ha, hb⟩ := equilateral_int_bound hq12; rw [abs_le] at ha hb
    have hq9 := equilateral_q_gap a (Finset.mem_Icc.mpr ha) b
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hq12
    exact ⟨⟨⟨by rcases hr1 with h | h <;> dsimp [a] at ha ⊢ <;> omega,
      by rcases hr1 with h | h <;> dsimp [a] at ha ⊢ <;> omega⟩,
      ⟨by rcases hr2 with h | h <;> dsimp [b] at hb ⊢ <;> omega,
      by rcases hr2 with h | h <;> dsimp [b] at hb ⊢ <;> omega⟩⟩, hq9⟩
  · rintro ⟨_, hq9⟩; exact lt_of_le_of_lt (by exact_mod_cast hq9) hLsq1

private lemma equilateral_mem_stencil_iff_q {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3)
    {m : ℤ × ℤ} (hm1 : m.1 ∈ Finset.Icc (-3 : ℤ) 3) (hm2 : m.2 ∈ Finset.Icc (-3 : ℤ) 3) :
    let r : ℤ × ℤ := (m.1 % 2, m.2 % 2); let d : ℤ × ℤ := ((m.1 + r.1) / 2, (m.2 + r.2) / 2)
    d ∈ uniformStencil equilateralGrid L 0 r ↔ m.1 ^ 2 + m.1 * m.2 + m.2 ^ 2 ≤ 9 := by
  intro r d
  have hr1s : r.1 ∈ ({0, 1} : Set ℤ) := by
    rcases Int.emod_two_eq_zero_or_one m.1 with h | h <;> simp [r, h]
  have hr2s : r.2 ∈ ({0, 1} : Set ℤ) := by
    rcases Int.emod_two_eq_zero_or_one m.2 with h | h <;> simp [r, h]
  rw [equilateral_stencil_eq_filter hL1 hL2 hr1s hr2s, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc, show 2 * d.1 - r.1 = m.1 by dsimp [r, d]; omega,
    show 2 * d.2 - r.2 = m.2 by dsimp [r, d]; omega]
  rw [Finset.mem_Icc] at hm1 hm2
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨by dsimp [r, d]; omega, by dsimp [r, d]; omega⟩,
    ⟨by dsimp [r, d]; omega, by dsimp [r, d]; omega⟩⟩, h⟩⟩

/-- Exact parity stencil at `r = (0, 0)` on `equilateralGrid` for `3 / 2 < L < √3` (7 points). -/
theorem equilateral_stencil_00 {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3) :
    uniformStencil equilateralGrid L 0 (0, 0) =
      {(-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)} := by
  rw [equilateral_stencil_eq_filter hL1 hL2 (by simp) (by simp)]; decide

/-- Exact parity stencil at `r = (1, 0)` on `equilateralGrid` for `3 / 2 < L < √3` (10 points). -/
theorem equilateral_stencil_10 {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3) :
    uniformStencil equilateralGrid L 0 (1, 0) =
      {(-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1),
       (1, -1), (1, 0), (1, 1), (2, -1), (2, 0)} := by
  rw [equilateral_stencil_eq_filter hL1 hL2 (by simp) (by simp)]; decide

/-- Exact parity stencil at `r = (0, 1)` on `equilateralGrid` for `3 / 2 < L < √3` (10 points). -/
theorem equilateral_stencil_01 {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3) :
    uniformStencil equilateralGrid L 0 (0, 1) =
      {(-1, 0), (-1, 1), (-1, 2), (0, -1), (0, 0),
       (0, 1), (0, 2), (1, -1), (1, 0), (1, 1)} := by
  rw [equilateral_stencil_eq_filter hL1 hL2 (by simp) (by simp)]; decide

/-- Exact parity stencil at `r = (1, 1)` on `equilateralGrid` for `3 / 2 < L < √3` (10 points). -/
theorem equilateral_stencil_11 {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3) :
    uniformStencil equilateralGrid L 0 (1, 1) =
      {(-1, 1), (-1, 2), (0, 0), (0, 1), (0, 2),
       (1, -1), (1, 0), (1, 1), (2, -1), (2, 0)} := by
  rw [equilateral_stencil_eq_filter hL1 hL2 (by simp) (by simp)]; decide

/-- All four parity stencils on `equilateralGrid` for `3 / 2 < L < √3` map into `[-3, 3]²`. -/
theorem equilateral_mask_support {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3) :
    ∀ r ∈ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ),
      ∀ d ∈ uniformStencil equilateralGrid L 0 r,
        (2 * d.1 - r.1, 2 * d.2 - r.2) ∈ (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3) := by
  rintro ⟨r1, r2⟩ hr d hd
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with ⟨rfl | rfl, rfl | rfl⟩
  · rw [equilateral_stencil_00 hL1 hL2] at hd; revert d hd; decide
  · rw [equilateral_stencil_01 hL1 hL2] at hd; revert d hd; decide
  · rw [equilateral_stencil_10 hL1 hL2] at hd; revert d hd; decide
  · rw [equilateral_stencil_11 hL1 hL2] at hd; revert d hd; decide

/-- Stepwise mask convolution equivalence specialized to `equilateralGrid` for
`3 / 2 < L < √3`. -/
theorem equilateral_subdivStep_eq_mask_sum (W : ℝ → ℝ) {L : ℝ} (hL1 : 3 / 2 < L)
    (hL2 : L < Real.sqrt 3) (k : ℕ) (z : ℤ × ℤ → ℝ) (l : ℤ × ℤ) :
    uniformSubdivStep equilateralGrid W L k z l =
      ∑ row : Fin 7, ∑ col : Fin 7,
        let m : ℤ × ℤ := ((row : ℤ) - 3, (col : ℤ) - 3)
        if m.1 % 2 = l.1 % 2 ∧ m.2 % 2 = l.2 % 2 then
          subdivMaskMatrix equilateralGrid W L row col *
            z ((l.1 + m.1) / 2, (l.2 + m.2) / 2) else 0 :=
  uniformSubdivStep_eq_maskMatrix_sum equilateralGrid W L
    (equilateral_mask_support hL1 hL2) k z l

private def eqConstIntMask : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of
    ![ ![0, 0, 0, 7, 7, 7, 7], ![0, 0, 7, 10, 7, 10, 7], ![0, 7, 7, 7, 7, 7, 7],
       ![7, 10, 7, 10, 7, 10, 7], ![7, 7, 7, 7, 7, 7, 0], ![7, 10, 7, 10, 7, 0, 0],
       ![7, 7, 7, 7, 0, 0, 0] ]

/-- The $7 \times 7$ constant-weight (`W = 1`) subdivision mask matrix on `equilateralGrid`. -/
noncomputable def equilateralConstMask : Matrix (Fin 7) (Fin 7) ℝ :=
  (1 / 70 : ℝ) • Matrix.of
    ![ ![0,  0,  0,  7,  7,  7, 7],
       ![0,  0,  7, 10,  7, 10, 7],
       ![0,  7,  7,  7,  7,  7, 7],
       ![7, 10,  7, 10,  7, 10, 7],
       ![7,  7,  7,  7,  7,  7, 0],
       ![7, 10,  7, 10,  7,  0, 0],
       ![7,  7,  7,  7,  0,  0, 0] ]

/-- Definitional unfolding of `equilateralConstMask`. -/
theorem equilateralConstMask_def : equilateralConstMask =
    (1 / 70 : ℝ) • Matrix.of
      ![ ![0,  0,  0,  7,  7,  7, 7], ![0,  0,  7, 10,  7, 10, 7],
         ![0,  7,  7,  7,  7,  7, 7], ![7, 10,  7, 10,  7, 10, 7],
         ![7,  7,  7,  7,  7,  7, 0], ![7, 10,  7, 10,  7,  0, 0],
         ![7,  7,  7,  7,  0,  0, 0] ] := rfl

private lemma equilateralConstMask_apply_eq (row col : Fin 7) :
    equilateralConstMask row col = (1 / 70 : ℝ) * ((eqConstIntMask row col : ℤ) : ℝ) := by
  fin_cases row <;> fin_cases col <;> simp [equilateralConstMask_def, eqConstIntMask]

private lemma eqConstIntMask_match (row col : Fin 7) :
    let m₁ : ℤ := (row : ℤ) - 3; let m₂ : ℤ := (col : ℤ) - 3
    (if m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2 ≤ 9 then
      if m₁ % 2 = 0 ∧ m₂ % 2 = 0 then (10 : ℤ) else 7 else 0) = eqConstIntMask row col := by
  fin_cases row <;> fin_cases col <;> decide

private lemma equilateral_const_coeff_eq {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3)
    {m : ℤ × ℤ} (hm1 : m.1 ∈ Finset.Icc (-3 : ℤ) 3) (hm2 : m.2 ∈ Finset.Icc (-3 : ℤ) 3) :
    subdivMaskCoeff equilateralGrid weightConst L m =
      (1 / 70 : ℝ) * ((if m.1 ^ 2 + m.1 * m.2 + m.2 ^ 2 ≤ 9 then
        if m.1 % 2 = 0 ∧ m.2 % 2 = 0 then (10 : ℤ) else 7 else 0 : ℤ) : ℝ) := by
  have hL : equilateralGrid.diam < L := by rw [equilateral_diam]; linarith
  let r : ℤ × ℤ := (m.1 % 2, m.2 % 2); let d : ℤ × ℤ := ((m.1 + r.1) / 2, (m.2 + r.2) / 2)
  have hr1 : r.1 = 0 ∨ r.1 = 1 := Int.emod_two_eq_zero_or_one m.1
  have hr2 : r.2 = 0 ∨ r.2 = 1 := Int.emod_two_eq_zero_or_one m.2
  have hmem_iff := equilateral_mem_stencil_iff_q hL1 hL2 hm1 hm2
  rw [subdivMaskCoeff_def]
  change (if d ∈ uniformStencil equilateralGrid L 0 r then
    uniformAlpha equilateralGrid weightConst L 0 r d else 0) = _
  by_cases hd : d ∈ uniformStencil equilateralGrid L 0 r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hmem_iff.mp hd) h,
      uniformAlpha_eq_weight_div_sum equilateralGrid hL weightConst_pos_on_Ico 0 r d]
    simp only [uniformWeight_def, weightConst_def, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hpar : m.1 % 2 = 0 ∧ m.2 % 2 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar h,
        show r = (0, 0) from Prod.ext hpar.1 hpar.2, equilateral_stencil_00 hL1 hL2]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpar]
      have hcard : (uniformStencil equilateralGrid L 0 r).card = 10 := by
        rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
        · exact absurd ⟨h1, h2⟩ hpar
        · rw [show r = (0, 1) from Prod.ext h1 h2, equilateral_stencil_01 hL1 hL2]; decide
        · rw [show r = (1, 0) from Prod.ext h1 h2, equilateral_stencil_10 hL1 hL2]; decide
        · rw [show r = (1, 1) from Prod.ext h1 h2, equilateral_stencil_11 hL1 hL2]; decide
      rw [hcard]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd,
      ite_eq_right_iff.mpr fun h ↦ absurd (hmem_iff.mpr h) hd]; norm_num

/-- For `3 / 2 < L < √3`, the constant-weight subdivision mask matrix of `equilateralGrid`
equals `equilateralConstMask`. -/
theorem equilateral_const_mask_eq {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3) :
    subdivMaskMatrix equilateralGrid weightConst L = equilateralConstMask := by
  ext row col; rw [subdivMaskMatrix_apply, equilateralConstMask_apply_eq]
  have hm1 : ((row : ℤ) - 3) ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm2 : ((col : ℤ) - 3) ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [equilateral_const_coeff_eq hL1 hL2 hm1 hm2, eqConstIntMask_match row col]

/-- Coefficients `a, b, c, d, e, f, g` of the hat-weight subdivision mask on `equilateralGrid`. -/
@[ext]
structure EquilateralHatCoeffs where
  /-- Outer ring coefficient at squared distance `9 / 4`. -/
  a : ℝ
  /-- Coefficient at squared distance `7 / 4`. -/
  b : ℝ
  /-- Coefficient at squared distance `1`. -/
  c : ℝ
  /-- Coefficient at squared distance `3 / 4`. -/
  d : ℝ
  /-- Coefficient at squared distance `1 / 4`. -/
  e : ℝ
  /-- Center coefficient at squared distance `0`. -/
  f : ℝ
  /-- Normalization factor `g = -2 * (√3 - 10 * L + 2 * √7 + 4)`. -/
  g : ℝ

/-- Explicit hat-weight (`W(t) = 1 - t`) coefficients on `equilateralGrid` as functions of `L`. -/
noncomputable def equilateralHatCoeffs (L : ℝ) : EquilateralHatCoeffs :=
  let g : ℝ := -2 * (Real.sqrt 3 - 10 * L + 2 * Real.sqrt 7 + 4)
  { a := (2 * L - 3) / g, b := (2 * L - Real.sqrt 7) / g, c := (L - 1) / (7 * L - 6),
    d := (2 * L - Real.sqrt 3) / g, e := (2 * L - 1) / g, f := L / (7 * L - 6), g := g }

/-- Definitional unfolding of `equilateralHatCoeffs`. -/
theorem equilateralHatCoeffs_def (L : ℝ) :
    equilateralHatCoeffs L =
      let g : ℝ := -2 * (Real.sqrt 3 - 10 * L + 2 * Real.sqrt 7 + 4)
      { a := (2 * L - 3) / g, b := (2 * L - Real.sqrt 7) / g, c := (L - 1) / (7 * L - 6),
        d := (2 * L - Real.sqrt 3) / g, e := (2 * L - 1) / g, f := L / (7 * L - 6), g := g } := rfl

/-- The $7 \times 7$ hat-weight (`W(t) = 1 - t`) subdivision mask matrix on `equilateralGrid`. -/
noncomputable def equilateralHatMask (L : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  let k := equilateralHatCoeffs L
  Matrix.of
    ![ ![0,   0,   0,   k.a, k.b, k.b, k.a],
       ![0,   0,   k.b, k.c, k.d, k.c, k.b],
       ![0,   k.b, k.d, k.e, k.e, k.d, k.b],
       ![k.a, k.c, k.e, k.f, k.e, k.c, k.a],
       ![k.b, k.d, k.e, k.e, k.d, k.b, 0  ],
       ![k.b, k.c, k.d, k.c, k.b, 0,   0  ],
       ![k.a, k.b, k.b, k.a, 0,   0,   0  ] ]

/-- Definitional unfolding of `equilateralHatMask`. -/
theorem equilateralHatMask_def (L : ℝ) :
    equilateralHatMask L =
      let k := equilateralHatCoeffs L
      Matrix.of
        ![ ![0,   0,   0,   k.a, k.b, k.b, k.a], ![0,   0,   k.b, k.c, k.d, k.c, k.b],
           ![0,   k.b, k.d, k.e, k.e, k.d, k.b], ![k.a, k.c, k.e, k.f, k.e, k.c, k.a],
           ![k.b, k.d, k.e, k.e, k.d, k.b, 0  ], ![k.b, k.c, k.d, k.c, k.b, 0,   0  ],
           ![k.a, k.b, k.b, k.a, 0,   0,   0  ] ] := rfl

private lemma equilateral_g_pos {L : ℝ} (hL1 : 3 / 2 < L) : 0 < (equilateralHatCoeffs L).g := by
  have hs3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs7 : Real.sqrt 7 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [equilateralHatCoeffs_def]; dsimp only; linarith

/-- Strict positivity of all hat-weight mask coefficients `a, b, c, d, e, f, g` on
`equilateralGrid` whenever `3 / 2 < L`. -/
theorem equilateral_hat_mask_pos {L : ℝ} (hL1 : 3 / 2 < L) :
    let k := equilateralHatCoeffs L
    0 < k.a ∧ 0 < k.b ∧ 0 < k.c ∧ 0 < k.d ∧ 0 < k.e ∧ 0 < k.f ∧ 0 < k.g := by
  have hg : 0 < (equilateralHatCoeffs L).g := equilateral_g_pos hL1
  have hs3 : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs7 : Real.sqrt 7 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h7L : 0 < 7 * L - 6 := by linarith
  rw [equilateralHatCoeffs_def]
  refine ⟨div_pos (by linarith) hg, div_pos (by linarith) hg, div_pos (by linarith) h7L,
    div_pos (by linarith) hg, div_pos (by linarith) hg, div_pos (by linarith) h7L, hg⟩

private def eqHatTag (m₁ m₂ : ℤ) : Fin 7 :=
  let q := m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2
  if q = 0 then 6 else if q = 1 then 5 else if q = 3 then 4 else
  if q = 4 then 3 else if q = 7 then 2 else if q = 9 then 1 else 0

private def eqHatTagMat : Matrix (Fin 7) (Fin 7) (Fin 7) :=
  Matrix.of
    ![ ![0, 0, 0, 1, 2, 2, 1], ![0, 0, 2, 3, 4, 3, 2], ![0, 2, 4, 5, 5, 4, 2],
       ![1, 3, 5, 6, 5, 3, 1], ![2, 4, 5, 5, 4, 2, 0], ![2, 3, 4, 3, 2, 0, 0],
       ![1, 2, 2, 1, 0, 0, 0] ]

private lemma eqHatTag_match (row col : Fin 7) :
    eqHatTag ((row : ℤ) - 3) ((col : ℤ) - 3) = eqHatTagMat row col := by
  fin_cases row <;> fin_cases col <;> decide

private lemma equilateralHatMask_apply_eq (L : ℝ) (row col : Fin 7) :
    let k := equilateralHatCoeffs L
    equilateralHatMask L row col = ![0, k.a, k.b, k.c, k.d, k.e, k.f] (eqHatTagMat row col) := by
  fin_cases row <;> fin_cases col <;> simp [equilateralHatMask_def, eqHatTagMat]

private lemma eqHat_q_cases :
    ∀ m₁ ∈ Finset.Icc (-3 : ℤ) 3, ∀ m₂ ∈ Finset.Icc (-3 : ℤ) 3,
      let q := m₁ ^ 2 + m₁ * m₂ + m₂ ^ 2
      q ≤ 9 → (m₁ % 2 = 0 ∧ m₂ % 2 = 0 → q = 0 ∨ q = 4) ∧
        (¬(m₁ % 2 = 0 ∧ m₂ % 2 = 0) → q = 1 ∨ q = 3 ∨ q = 7 ∨ q = 9) := by decide

private lemma equilateral_weightHat_eval (L : ℝ) (i r : ℤ × ℤ) :
    let q : ℤ := (2 * i.1 - r.1) ^ 2 + (2 * i.1 - r.1) * (2 * i.2 - r.2) + (2 * i.2 - r.2) ^ 2
    uniformWeight equilateralGrid weightHat L 0 r i = 1 - Real.sqrt (q : ℝ) / (2 * L) := by
  rw [uniformWeight_def, pow_zero, one_mul, weightHat_def]
  have hdist : dist (equilateralGrid.vertex 0 i) (equilateralGrid.vertex 1 r) =
      Real.sqrt (((2 * i.1 - r.1) ^ 2 + (2 * i.1 - r.1) * (2 * i.2 - r.2) +
        (2 * i.2 - r.2) ^ 2 : ℤ) : ℝ) / 2 := by
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_equilateral]
    have hcast : (((2 * i.1 - r.1) ^ 2 + (2 * i.1 - r.1) * (2 * i.2 - r.2) +
          (2 * i.2 - r.2) ^ 2 : ℤ) : ℝ) = (2 * i.1 - r.1 : ℝ) ^ 2 +
        (2 * i.1 - r.1 : ℝ) * (2 * i.2 - r.2 : ℝ) + (2 * i.2 - r.2 : ℝ) ^ 2 := by
      push_cast; ring
    have hnn : 0 ≤ ((2 * i.1 - r.1 : ℝ) ^ 2 + (2 * i.1 - r.1 : ℝ) * (2 * i.2 - r.2 : ℝ) +
        (2 * i.2 - r.2 : ℝ) ^ 2) := by
      have h4 := dist_sq_equilateral i r
      nlinarith [sq_nonneg (dist (equilateralGrid.vertex 0 i) (equilateralGrid.vertex 1 r))]
    rw [← hcast, Real.sqrt_div (by rw [hcast]; exact hnn), sqrt_four]
  rw [hdist, div_div, mul_comm 2 L]

private lemma equilateral_hat_weight_sums {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3) :
    (∑ d ∈ uniformStencil equilateralGrid L 0 (0, 0),
        uniformWeight equilateralGrid weightHat L 0 (0, 0) d = (7 * L - 6) / L) ∧
    (∑ d ∈ uniformStencil equilateralGrid L 0 (1, 0),
        uniformWeight equilateralGrid weightHat L 0 (1, 0) d =
          (equilateralHatCoeffs L).g / (2 * L)) ∧
    (∑ d ∈ uniformStencil equilateralGrid L 0 (0, 1),
        uniformWeight equilateralGrid weightHat L 0 (0, 1) d =
          (equilateralHatCoeffs L).g / (2 * L)) ∧
    (∑ d ∈ uniformStencil equilateralGrid L 0 (1, 1),
        uniformWeight equilateralGrid weightHat L 0 (1, 1) d =
          (equilateralHatCoeffs L).g / (2 * L)) := by
  have hLpos : 0 < L := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [equilateral_stencil_00 hL1 hL2]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp_rw [equilateral_weightHat_eval L]
    norm_num [sqrt_four]; field_simp [hLpos.ne']; ring
  · rw [equilateral_stencil_10 hL1 hL2]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp_rw [equilateral_weightHat_eval L]
    norm_num [sqrt_nine, equilateralHatCoeffs_def]; field_simp [hLpos.ne']; ring
  · rw [equilateral_stencil_01 hL1 hL2]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp_rw [equilateral_weightHat_eval L]
    norm_num [sqrt_nine, equilateralHatCoeffs_def]; field_simp [hLpos.ne']; ring
  · rw [equilateral_stencil_11 hL1 hL2]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp_rw [equilateral_weightHat_eval L]
    norm_num [sqrt_nine, equilateralHatCoeffs_def]; field_simp [hLpos.ne']; ring

private lemma equilateral_hat_coeff_eq {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3)
    {m : ℤ × ℤ} (hm1 : m.1 ∈ Finset.Icc (-3 : ℤ) 3) (hm2 : m.2 ∈ Finset.Icc (-3 : ℤ) 3) :
    let k := equilateralHatCoeffs L
    subdivMaskCoeff equilateralGrid weightHat L m =
      ![0, k.a, k.b, k.c, k.d, k.e, k.f] (eqHatTag m.1 m.2) := by
  have hL : equilateralGrid.diam < L := by rw [equilateral_diam]; linarith
  have hLpos : 0 < L := by linarith
  have hg_ne : (equilateralHatCoeffs L).g ≠ 0 := (equilateral_g_pos hL1).ne'
  have h7L_ne : 7 * L - 6 ≠ 0 := by linarith
  let r : ℤ × ℤ := (m.1 % 2, m.2 % 2); let d : ℤ × ℤ := ((m.1 + r.1) / 2, (m.2 + r.2) / 2)
  have hr1 : r.1 = 0 ∨ r.1 = 1 := Int.emod_two_eq_zero_or_one m.1
  have hr2 : r.2 = 0 ∨ r.2 = 1 := Int.emod_two_eq_zero_or_one m.2
  have h21 : 2 * d.1 - r.1 = m.1 := by dsimp [r, d]; omega
  have h22 : 2 * d.2 - r.2 = m.2 := by dsimp [r, d]; omega
  have hmem_iff := equilateral_mem_stencil_iff_q hL1 hL2 hm1 hm2
  rw [subdivMaskCoeff_def]
  change (if d ∈ uniformStencil equilateralGrid L 0 r then
    uniformAlpha equilateralGrid weightHat L 0 r d else 0) = _
  obtain ⟨hsum00, hsum10, hsum01, hsum11⟩ := equilateral_hat_weight_sums hL1 hL2
  by_cases hd : d ∈ uniformStencil equilateralGrid L 0 r
  · have hq9 : m.1 ^ 2 + m.1 * m.2 + m.2 ^ 2 ≤ 9 := hmem_iff.mp hd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h,
      uniformAlpha_eq_weight_div_sum equilateralGrid hL weightHat_pos_on_Ico 0 r d,
      equilateral_weightHat_eval L, h21, h22]
    obtain ⟨heven, hodd⟩ := eqHat_q_cases m.1 hm1 m.2 hm2 hq9
    by_cases hpar : m.1 % 2 = 0 ∧ m.2 % 2 = 0
    · rw [show r = (0, 0) from Prod.ext hpar.1 hpar.2, hsum00]
      rcases heven hpar with hq | hq
      · conv_rhs => simp [eqHatTag, hq]
        rw [hq]; simp only [Int.cast_zero, Real.sqrt_zero, zero_div, sub_zero]
        rw [equilateralHatCoeffs_def]; dsimp only; field_simp [hLpos.ne', h7L_ne]
      · conv_rhs => simp [eqHatTag, hq]
        rw [hq]; simp only [Int.cast_ofNat, sqrt_four]
        rw [equilateralHatCoeffs_def]; dsimp only; field_simp [hLpos.ne', h7L_ne]
    · have hsum_r : ∑ j ∈ uniformStencil equilateralGrid L 0 r,
          uniformWeight equilateralGrid weightHat L 0 r j =
          (equilateralHatCoeffs L).g / (2 * L) := by
        rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
        · exact absurd ⟨h1, h2⟩ hpar
        · rw [show r = (0, 1) from Prod.ext h1 h2]; exact hsum01
        · rw [show r = (1, 0) from Prod.ext h1 h2]; exact hsum10
        · rw [show r = (1, 1) from Prod.ext h1 h2]; exact hsum11
      rw [hsum_r]
      rcases hodd hpar with hq | hq | hq | hq <;>
        (conv_rhs => simp [eqHatTag, hq]
         rw [hq]; simp only [Int.cast_one, Int.cast_ofNat, Real.sqrt_one, sqrt_nine]
         rw [equilateralHatCoeffs_def]; dsimp only
         exact hat_ratio_2L _ _ L hLpos.ne' hg_ne)
  · have hq_gt : ¬(m.1 ^ 2 + m.1 * m.2 + m.2 ^ 2 ≤ 9) := mt hmem_iff.mpr hd
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    have htag0 : eqHatTag m.1 m.2 = 0 := by dsimp [eqHatTag]; split_ifs <;> omega
    rw [htag0]; rfl

/-- For `3 / 2 < L < √3`, the hat-weight (`W(t) = 1 - t`) subdivision mask matrix of
`equilateralGrid` equals `equilateralHatMask L`. -/
theorem equilateral_hat_mask_eq {L : ℝ} (hL1 : 3 / 2 < L) (hL2 : L < Real.sqrt 3) :
    subdivMaskMatrix equilateralGrid weightHat L = equilateralHatMask L := by
  ext row col; rw [subdivMaskMatrix_apply, equilateralHatMask_apply_eq]
  have hm1 : ((row : ℤ) - 3) ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm2 : ((col : ℤ) - 3) ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [equilateral_hat_coeff_eq hL1 hL2 hm1 hm2, eqHatTag_match row col]

/-! ### Section 5.2: Triangular-Rectangular Grid Stencils, Masks, and Positivity -/

/-- The generating triangle diameter of `rectGrid` is `√2`. -/
theorem rectGrid_diam : rectGrid.diam = Real.sqrt 2 := by
  have he1 : ‖rectGrid.e1‖ = 1 := by rw [rectGrid_e1, norm_mkR2_eq_sqrt]; norm_num
  have he2 : ‖rectGrid.e2‖ = 1 := by rw [rectGrid_e2, norm_mkR2_eq_sqrt]; norm_num
  have he12 : ‖rectGrid.e1 - rectGrid.e2‖ = Real.sqrt 2 := by
    rw [rectGrid_e1, rectGrid_e2, mkR2_sub, norm_mkR2_eq_sqrt]; norm_num
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [UniformGrid.diam_def, he1, he2, he12, max_eq_right h1le, max_eq_right h1le]

/-- Exact squared Euclidean distance formula between level-`0` and level-`1` vertices on
`rectGrid`. -/
theorem dist_sq_rect (i r : ℤ × ℤ) :
    dist (rectGrid.vertex 0 i) (rectGrid.vertex 1 r) ^ 2 =
      ((2 * i.1 - r.1 : ℝ) ^ 2 + (2 * i.2 - r.2 : ℝ) ^ 2) / 4 := by
  rw [dist_eq_norm, UniformGrid.vertex_zero, UniformGrid.vertex_def, pow_one,
    UniformGrid.toR2_def, UniformGrid.toR2_def, rectGrid_e1, rectGrid_e2]
  simp only [mkR2_smul, mkR2_add, mkR2_sub, mul_one, mul_zero, add_zero, zero_add]
  rw [norm_mkR2_sq]; ring

private lemma rect_int_bound {a b : ℤ} (h : a ^ 2 + b ^ 2 < 13) : |a| ≤ 3 ∧ |b| ≤ 3 := by
  have ha2 : a ^ 2 < 13 := by nlinarith [sq_nonneg b]
  have hb2 : b ^ 2 < 13 := by nlinarith [sq_nonneg a]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

private lemma rect_q_gap :
    ∀ a ∈ Finset.Icc (-3 : ℤ) 3, ∀ b ∈ Finset.Icc (-3 : ℤ) 3,
      a ^ 2 + b ^ 2 < 13 → a ^ 2 + b ^ 2 ≤ 10 := by decide

private lemma rect_stencil_eq_filter {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L)
    (hL2 : L < Real.sqrt 13 / 2) {r : ℤ × ℤ} (hr1 : r.1 ∈ ({0, 1} : Set ℤ))
    (hr2 : r.2 ∈ ({0, 1} : Set ℤ)) :
    uniformStencil rectGrid L 0 r =
      (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter (fun i ↦
        (2 * i.1 - r.1) ^ 2 + (2 * i.2 - r.2) ^ 2 ≤ 10) := by
  have hLpos : 0 < L := lt_trans (by positivity) hL1
  have hLsq1 : (10 : ℝ) < 4 * L ^ 2 := by
    have hs : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 10]
  have hLsq2 : 4 * L ^ 2 < 13 := by
    have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 13]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 hr2
  ext i; rw [mem_uniformStencil_iff, pow_zero, one_mul, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc]
  let a : ℤ := 2 * i.1 - r.1; let b : ℤ := 2 * i.2 - r.2
  have hdist : dist (rectGrid.vertex 0 i) (rectGrid.vertex 1 r) < L ↔
      ((a ^ 2 + b ^ 2 : ℤ) : ℝ) < 4 * L ^ 2 := by
    rw [← sq_lt_sq₀ dist_nonneg hLpos.le, dist_sq_rect]
    have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) =
        (2 * i.1 - r.1 : ℝ) ^ 2 + (2 * i.2 - r.2 : ℝ) ^ 2 := by push_cast [a, b]; ring
    rw [hcast]; constructor <;> intro h <;> linarith
  rw [hdist]; constructor
  · intro hlt
    have hq13 : a ^ 2 + b ^ 2 < 13 := by exact_mod_cast lt_trans hlt hLsq2
    obtain ⟨ha, hb⟩ := rect_int_bound hq13; rw [abs_le] at ha hb
    have hq10 := rect_q_gap a (Finset.mem_Icc.mpr ha) b (Finset.mem_Icc.mpr hb) hq13
    exact ⟨⟨⟨by rcases hr1 with h | h <;> dsimp [a] at ha ⊢ <;> omega,
      by rcases hr1 with h | h <;> dsimp [a] at ha ⊢ <;> omega⟩,
      ⟨by rcases hr2 with h | h <;> dsimp [b] at hb ⊢ <;> omega,
      by rcases hr2 with h | h <;> dsimp [b] at hb ⊢ <;> omega⟩⟩, hq10⟩
  · rintro ⟨_, hq10⟩; exact lt_of_le_of_lt (by exact_mod_cast hq10) hLsq1

private lemma rect_mem_stencil_iff_q {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L)
    (hL2 : L < Real.sqrt 13 / 2) {m : ℤ × ℤ} (hm1 : m.1 ∈ Finset.Icc (-3 : ℤ) 3)
    (hm2 : m.2 ∈ Finset.Icc (-3 : ℤ) 3) :
    let r : ℤ × ℤ := (m.1 % 2, m.2 % 2); let d : ℤ × ℤ := ((m.1 + r.1) / 2, (m.2 + r.2) / 2)
    d ∈ uniformStencil rectGrid L 0 r ↔ m.1 ^ 2 + m.2 ^ 2 ≤ 10 := by
  intro r d
  have hr1s : r.1 ∈ ({0, 1} : Set ℤ) := by
    rcases Int.emod_two_eq_zero_or_one m.1 with h | h <;> simp [r, h]
  have hr2s : r.2 ∈ ({0, 1} : Set ℤ) := by
    rcases Int.emod_two_eq_zero_or_one m.2 with h | h <;> simp [r, h]
  rw [rect_stencil_eq_filter hL1 hL2 hr1s hr2s, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc, show 2 * d.1 - r.1 = m.1 by dsimp [r, d]; omega,
    show 2 * d.2 - r.2 = m.2 by dsimp [r, d]; omega]
  rw [Finset.mem_Icc] at hm1 hm2
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨by dsimp [r, d]; omega, by dsimp [r, d]; omega⟩,
    ⟨by dsimp [r, d]; omega, by dsimp [r, d]; omega⟩⟩, h⟩⟩

/-- Exact parity stencil at `r = (0, 0)` on `rectGrid` for `√10 / 2 < L < √13 / 2` (9 points). -/
theorem rect_stencil_00 {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) (hL2 : L < Real.sqrt 13 / 2) :
    uniformStencil rectGrid L 0 (0, 0) =
      {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)} := by
  rw [rect_stencil_eq_filter hL1 hL2 (by simp) (by simp)]; decide

/-- Exact parity stencil at `r = (1, 0)` on `rectGrid` for `√10 / 2 < L < √13 / 2` (8 points). -/
theorem rect_stencil_10 {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) (hL2 : L < Real.sqrt 13 / 2) :
    uniformStencil rectGrid L 0 (1, 0) =
      {(-1, 0), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0)} := by
  rw [rect_stencil_eq_filter hL1 hL2 (by simp) (by simp)]; decide

/-- Exact parity stencil at `r = (0, 1)` on `rectGrid` for `√10 / 2 < L < √13 / 2` (8 points). -/
theorem rect_stencil_01 {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) (hL2 : L < Real.sqrt 13 / 2) :
    uniformStencil rectGrid L 0 (0, 1) =
      {(-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by
  rw [rect_stencil_eq_filter hL1 hL2 (by simp) (by simp)]; decide

/-- Exact parity stencil at `r = (1, 1)` on `rectGrid` for `√10 / 2 < L < √13 / 2` (12 points). -/
theorem rect_stencil_11 {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) (hL2 : L < Real.sqrt 13 / 2) :
    uniformStencil rectGrid L 0 (1, 1) =
      {(-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (0, 2),
       (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} := by
  rw [rect_stencil_eq_filter hL1 hL2 (by simp) (by simp)]; decide

/-- All four parity stencils on `rectGrid` for `√10 / 2 < L < √13 / 2` map into `[-3, 3]²`. -/
theorem rect_mask_support {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) (hL2 : L < Real.sqrt 13 / 2) :
    ∀ r ∈ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ),
      ∀ d ∈ uniformStencil rectGrid L 0 r,
        (2 * d.1 - r.1, 2 * d.2 - r.2) ∈ (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3) := by
  rintro ⟨r1, r2⟩ hr d hd
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with ⟨rfl | rfl, rfl | rfl⟩
  · rw [rect_stencil_00 hL1 hL2] at hd; revert d hd; decide
  · rw [rect_stencil_01 hL1 hL2] at hd; revert d hd; decide
  · rw [rect_stencil_10 hL1 hL2] at hd; revert d hd; decide
  · rw [rect_stencil_11 hL1 hL2] at hd; revert d hd; decide

/-- Stepwise mask convolution equivalence specialized to `rectGrid` for
`√10 / 2 < L < √13 / 2`. -/
theorem rect_subdivStep_eq_mask_sum (W : ℝ → ℝ) {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L)
    (hL2 : L < Real.sqrt 13 / 2) (k : ℕ) (z : ℤ × ℤ → ℝ) (l : ℤ × ℤ) :
    uniformSubdivStep rectGrid W L k z l =
      ∑ row : Fin 7, ∑ col : Fin 7,
        let m : ℤ × ℤ := ((row : ℤ) - 3, (col : ℤ) - 3)
        if m.1 % 2 = l.1 % 2 ∧ m.2 % 2 = l.2 % 2 then
          subdivMaskMatrix rectGrid W L row col *
            z ((l.1 + m.1) / 2, (l.2 + m.2) / 2) else 0 :=
  uniformSubdivStep_eq_maskMatrix_sum rectGrid W L (rect_mask_support hL1 hL2) k z l

private def rectConstIntMask : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of
    ![ ![0, 0, 6, 9, 6, 0, 0], ![0, 8, 9, 8, 9, 8, 0], ![6, 9, 6, 9, 6, 9, 6],
       ![9, 8, 9, 8, 9, 8, 9], ![6, 9, 6, 9, 6, 9, 6], ![0, 8, 9, 8, 9, 8, 0],
       ![0, 0, 6, 9, 6, 0, 0] ]

/-- The $7 \times 7$ constant-weight (`W = 1`) subdivision mask matrix on `rectGrid`. -/
noncomputable def rectConstMask : Matrix (Fin 7) (Fin 7) ℝ :=
  (1 / 72 : ℝ) • Matrix.of
    ![ ![0, 0, 6, 9, 6, 0, 0],
       ![0, 8, 9, 8, 9, 8, 0],
       ![6, 9, 6, 9, 6, 9, 6],
       ![9, 8, 9, 8, 9, 8, 9],
       ![6, 9, 6, 9, 6, 9, 6],
       ![0, 8, 9, 8, 9, 8, 0],
       ![0, 0, 6, 9, 6, 0, 0] ]

/-- Definitional unfolding of `rectConstMask`. -/
theorem rectConstMask_def : rectConstMask =
    (1 / 72 : ℝ) • Matrix.of
      ![ ![0, 0, 6, 9, 6, 0, 0], ![0, 8, 9, 8, 9, 8, 0], ![6, 9, 6, 9, 6, 9, 6],
         ![9, 8, 9, 8, 9, 8, 9], ![6, 9, 6, 9, 6, 9, 6], ![0, 8, 9, 8, 9, 8, 0],
         ![0, 0, 6, 9, 6, 0, 0] ] := rfl

private lemma rectConstMask_apply_eq (row col : Fin 7) :
    rectConstMask row col = (1 / 72 : ℝ) * ((rectConstIntMask row col : ℤ) : ℝ) := by
  fin_cases row <;> fin_cases col <;> simp [rectConstMask_def, rectConstIntMask]

private lemma rectConstIntMask_match (row col : Fin 7) :
    let m₁ : ℤ := (row : ℤ) - 3; let m₂ : ℤ := (col : ℤ) - 3
    (if m₁ ^ 2 + m₂ ^ 2 ≤ 10 then
      if m₁ % 2 = 0 ∧ m₂ % 2 = 0 then (8 : ℤ)
      else if m₁ % 2 = 1 ∧ m₂ % 2 = 1 then 6 else 9
    else 0) = rectConstIntMask row col := by
  fin_cases row <;> fin_cases col <;> decide

private lemma rect_diam_lt {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) : rectGrid.diam < L := by
  rw [rectGrid_diam]
  have h : Real.sqrt 8 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [sqrt_eight]

private lemma rect_const_coeff_eq {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L)
    (hL2 : L < Real.sqrt 13 / 2) {m : ℤ × ℤ} (hm1 : m.1 ∈ Finset.Icc (-3 : ℤ) 3)
    (hm2 : m.2 ∈ Finset.Icc (-3 : ℤ) 3) :
    subdivMaskCoeff rectGrid weightConst L m =
      (1 / 72 : ℝ) * ((if m.1 ^ 2 + m.2 ^ 2 ≤ 10 then
        if m.1 % 2 = 0 ∧ m.2 % 2 = 0 then (8 : ℤ)
        else if m.1 % 2 = 1 ∧ m.2 % 2 = 1 then 6 else 9 else 0 : ℤ) : ℝ) := by
  have hL : rectGrid.diam < L := rect_diam_lt hL1
  let r : ℤ × ℤ := (m.1 % 2, m.2 % 2); let d : ℤ × ℤ := ((m.1 + r.1) / 2, (m.2 + r.2) / 2)
  have hr1 : r.1 = 0 ∨ r.1 = 1 := Int.emod_two_eq_zero_or_one m.1
  have hr2 : r.2 = 0 ∨ r.2 = 1 := Int.emod_two_eq_zero_or_one m.2
  have hmem_iff := rect_mem_stencil_iff_q hL1 hL2 hm1 hm2
  rw [subdivMaskCoeff_def]
  change (if d ∈ uniformStencil rectGrid L 0 r then
    uniformAlpha rectGrid weightConst L 0 r d else 0) = _
  by_cases hd : d ∈ uniformStencil rectGrid L 0 r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hmem_iff.mp hd) h,
      uniformAlpha_eq_weight_div_sum rectGrid hL weightConst_pos_on_Ico 0 r d]
    simp only [uniformWeight_def, weightConst_def, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases h00 : m.1 % 2 = 0 ∧ m.2 % 2 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h00 h,
        show r = (0, 0) from Prod.ext h00.1 h00.2, rect_stencil_00 hL1 hL2]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h00]
      by_cases h11 : m.1 % 2 = 1 ∧ m.2 % 2 = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h11 h,
          show r = (1, 1) from Prod.ext h11.1 h11.2, rect_stencil_11 hL1 hL2]; norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h11]
        have hcard : (uniformStencil rectGrid L 0 r).card = 8 := by
          rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
          · exact absurd ⟨h1, h2⟩ h00
          · rw [show r = (0, 1) from Prod.ext h1 h2, rect_stencil_01 hL1 hL2]; decide
          · rw [show r = (1, 0) from Prod.ext h1 h2, rect_stencil_10 hL1 hL2]; decide
          · exact absurd ⟨h1, h2⟩ h11
        rw [hcard]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd,
      ite_eq_right_iff.mpr fun h ↦ absurd (hmem_iff.mpr h) hd]; norm_num

/-- For `√10 / 2 < L < √13 / 2`, the constant-weight subdivision mask matrix of `rectGrid` equals
`rectConstMask`. -/
theorem rect_const_mask_eq {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) (hL2 : L < Real.sqrt 13 / 2) :
    subdivMaskMatrix rectGrid weightConst L = rectConstMask := by
  ext row col; rw [subdivMaskMatrix_apply, rectConstMask_apply_eq]
  have hm1 : ((row : ℤ) - 3) ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm2 : ((col : ℤ) - 3) ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [rect_const_coeff_eq hL1 hL2 hm1 hm2, rectConstIntMask_match row col]

/-- Coefficients `a, b, c, d, e, f, g, h` of the hat-weight subdivision mask on `rectGrid`,
including the `1 / 72` normalization factor. -/
@[ext]
structure RectHatCoeffs where
  /-- Coefficient at squared distance `10 / 4`. -/
  a : ℝ
  /-- Coefficient at squared distance `9 / 4`. -/
  b : ℝ
  /-- Coefficient at squared distance `2`. -/
  c : ℝ
  /-- Coefficient at squared distance `5 / 4`. -/
  d : ℝ
  /-- Coefficient at squared distance `1`. -/
  e : ℝ
  /-- Coefficient at squared distance `1 / 2`. -/
  f : ℝ
  /-- Coefficient at squared distance `1 / 4`. -/
  g : ℝ
  /-- Center coefficient at squared distance `0`. -/
  h : ℝ

/-- Normalized hat-weight (`W(t) = 1 - t`) coefficients on `rectGrid` as functions of `L`,
including the `1 / 72` prefactor. -/
noncomputable def rectHatCoeffs (L : ℝ) : RectHatCoeffs :=
  let d1 : ℝ := Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10
  let d2 : ℝ := Real.sqrt 5 - 4 * L + 2
  let d3 : ℝ := 4 * Real.sqrt 2 - 9 * L + 4
  { a := (1 / 72 : ℝ) * (-18 * (2 * L - Real.sqrt 10) / d1),
    b := (1 / 72 : ℝ) * (-18 * (2 * L - 3) / d2),
    c := (1 / 72 : ℝ) * (-72 * (L - Real.sqrt 2) / d3),
    d := (1 / 72 : ℝ) * (-18 * (2 * L - Real.sqrt 5) / d2),
    e := (1 / 72 : ℝ) * (-72 * (L - 1) / d3),
    f := (1 / 72 : ℝ) * (-18 * (2 * L - Real.sqrt 2) / d1),
    g := (1 / 72 : ℝ) * (-18 * (2 * L - 1) / d2), h := (1 / 72 : ℝ) * (-72 * L / d3) }

/-- Definitional unfolding of `rectHatCoeffs`. -/
theorem rectHatCoeffs_def (L : ℝ) :
    rectHatCoeffs L =
      let d1 : ℝ := Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10
      let d2 : ℝ := Real.sqrt 5 - 4 * L + 2
      let d3 : ℝ := 4 * Real.sqrt 2 - 9 * L + 4
      { a := (1 / 72 : ℝ) * (-18 * (2 * L - Real.sqrt 10) / d1),
        b := (1 / 72 : ℝ) * (-18 * (2 * L - 3) / d2),
        c := (1 / 72 : ℝ) * (-72 * (L - Real.sqrt 2) / d3),
        d := (1 / 72 : ℝ) * (-18 * (2 * L - Real.sqrt 5) / d2),
        e := (1 / 72 : ℝ) * (-72 * (L - 1) / d3),
        f := (1 / 72 : ℝ) * (-18 * (2 * L - Real.sqrt 2) / d1),
        g := (1 / 72 : ℝ) * (-18 * (2 * L - 1) / d2), h := (1 / 72 : ℝ) * (-72 * L / d3) } := rfl

/-- The $7 \times 7$ normalized hat-weight (`W(t) = 1 - t`) subdivision mask matrix on
`rectGrid`. -/
noncomputable def rectHatMask (L : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  let k := rectHatCoeffs L
  Matrix.of
    ![ ![0,   0,   k.a, k.b, k.a, 0,   0  ],
       ![0,   k.c, k.d, k.e, k.d, k.c, 0  ],
       ![k.a, k.d, k.f, k.g, k.f, k.d, k.a],
       ![k.b, k.e, k.g, k.h, k.g, k.e, k.b],
       ![k.a, k.d, k.f, k.g, k.f, k.d, k.a],
       ![0,   k.c, k.d, k.e, k.d, k.c, 0  ],
       ![0,   0,   k.a, k.b, k.a, 0,   0  ] ]

/-- Definitional unfolding of `rectHatMask`. -/
theorem rectHatMask_def (L : ℝ) :
    rectHatMask L =
      let k := rectHatCoeffs L
      Matrix.of
        ![ ![0,   0,   k.a, k.b, k.a, 0,   0  ], ![0,   k.c, k.d, k.e, k.d, k.c, 0  ],
           ![k.a, k.d, k.f, k.g, k.f, k.d, k.a], ![k.b, k.e, k.g, k.h, k.g, k.e, k.b],
           ![k.a, k.d, k.f, k.g, k.f, k.d, k.a], ![0,   k.c, k.d, k.e, k.d, k.c, 0  ],
           ![0,   0,   k.a, k.b, k.a, 0,   0  ] ] := rfl

private lemma rect_three_half_lt {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) : (3 / 2 : ℝ) < L := by
  have h : (3 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma rect_denoms_neg {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) :
    Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10 < 0 ∧ Real.sqrt 5 - 4 * L + 2 < 0 ∧
      4 * Real.sqrt 2 - 9 * L + 4 < 0 := by
  have h32 : (3 / 2 : ℝ) < L := rect_three_half_lt hL1
  have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5 : Real.sqrt 5 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs10 : Real.sqrt 10 < 7 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Strict positivity of all eight normalized hat-weight mask coefficients `a, b, c, d, e, f, g, h`
on `rectGrid` whenever `√10 / 2 < L`. -/
theorem rect_hat_mask_pos {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) :
    let k := rectHatCoeffs L
    0 < k.a ∧ 0 < k.b ∧ 0 < k.c ∧ 0 < k.d ∧ 0 < k.e ∧ 0 < k.f ∧ 0 < k.g ∧ 0 < k.h := by
  have h32 : (3 / 2 : ℝ) < L := rect_three_half_lt hL1
  obtain ⟨hd1, hd2, hd3⟩ := rect_denoms_neg hL1
  have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [rectHatCoeffs_def]
  refine ⟨mul_pos (by norm_num) (div_pos_of_neg_of_neg (by linarith) hd1),
    mul_pos (by norm_num) (div_pos_of_neg_of_neg (by linarith) hd2),
    mul_pos (by norm_num) (div_pos_of_neg_of_neg (by linarith) hd3),
    mul_pos (by norm_num) (div_pos_of_neg_of_neg (by linarith) hd2),
    mul_pos (by norm_num) (div_pos_of_neg_of_neg (by linarith) hd3),
    mul_pos (by norm_num) (div_pos_of_neg_of_neg (by linarith) hd1),
    mul_pos (by norm_num) (div_pos_of_neg_of_neg (by linarith) hd2),
    mul_pos (by norm_num) (div_pos_of_neg_of_neg (by linarith) hd3)⟩

private def rectHatTag (m₁ m₂ : ℤ) : Fin 9 :=
  let q := m₁ ^ 2 + m₂ ^ 2
  if q = 0 then 8 else if q = 1 then 7 else if q = 2 then 6 else if q = 4 then 5 else
  if q = 5 then 4 else if q = 8 then 3 else if q = 9 then 2 else if q = 10 then 1 else 0

private def rectHatTagMat : Matrix (Fin 7) (Fin 7) (Fin 9) :=
  Matrix.of
    ![ ![0, 0, 1, 2, 1, 0, 0], ![0, 3, 4, 5, 4, 3, 0], ![1, 4, 6, 7, 6, 4, 1],
       ![2, 5, 7, 8, 7, 5, 2], ![1, 4, 6, 7, 6, 4, 1], ![0, 3, 4, 5, 4, 3, 0],
       ![0, 0, 1, 2, 1, 0, 0] ]

private lemma rectHatTag_match (row col : Fin 7) :
    rectHatTag ((row : ℤ) - 3) ((col : ℤ) - 3) = rectHatTagMat row col := by
  fin_cases row <;> fin_cases col <;> decide

private lemma rectHatMask_apply_eq (L : ℝ) (row col : Fin 7) :
    let k := rectHatCoeffs L
    rectHatMask L row col =
      ![0, k.a, k.b, k.c, k.d, k.e, k.f, k.g, k.h] (rectHatTagMat row col) := by
  fin_cases row <;> fin_cases col <;> simp [rectHatMask_def, rectHatTagMat]

private lemma rectHat_q_cases :
    ∀ m₁ ∈ Finset.Icc (-3 : ℤ) 3, ∀ m₂ ∈ Finset.Icc (-3 : ℤ) 3,
      let q := m₁ ^ 2 + m₂ ^ 2
      q ≤ 10 → (m₁ % 2 = 0 ∧ m₂ % 2 = 0 → q = 0 ∨ q = 4 ∨ q = 8) ∧
        (m₁ % 2 = 1 ∧ m₂ % 2 = 1 → q = 2 ∨ q = 10) ∧
        (¬(m₁ % 2 = 0 ∧ m₂ % 2 = 0) ∧ ¬(m₁ % 2 = 1 ∧ m₂ % 2 = 1) →
          q = 1 ∨ q = 5 ∨ q = 9) := by decide

private lemma rect_weightHat_eval (L : ℝ) (i r : ℤ × ℤ) :
    let q : ℤ := (2 * i.1 - r.1) ^ 2 + (2 * i.2 - r.2) ^ 2
    uniformWeight rectGrid weightHat L 0 r i = 1 - Real.sqrt (q : ℝ) / (2 * L) := by
  rw [uniformWeight_def, pow_zero, one_mul, weightHat_def]
  have hdist : dist (rectGrid.vertex 0 i) (rectGrid.vertex 1 r) =
      Real.sqrt (((2 * i.1 - r.1) ^ 2 + (2 * i.2 - r.2) ^ 2 : ℤ) : ℝ) / 2 := by
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_rect]
    have hcast : (((2 * i.1 - r.1) ^ 2 + (2 * i.2 - r.2) ^ 2 : ℤ) : ℝ) =
        (2 * i.1 - r.1 : ℝ) ^ 2 + (2 * i.2 - r.2 : ℝ) ^ 2 := by push_cast; ring
    rw [← hcast, Real.sqrt_div (by rw [hcast]; positivity), sqrt_four]
  rw [hdist, div_div, mul_comm 2 L]

private lemma rect_hat_weight_sums {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L)
    (hL2 : L < Real.sqrt 13 / 2) :
    (∑ d ∈ uniformStencil rectGrid L 0 (0, 0),
        uniformWeight rectGrid weightHat L 0 (0, 0) d =
          -(4 * Real.sqrt 2 - 9 * L + 4) / L) ∧
    (∑ d ∈ uniformStencil rectGrid L 0 (1, 0),
        uniformWeight rectGrid weightHat L 0 (1, 0) d =
          -(2 * (Real.sqrt 5 - 4 * L + 2)) / L) ∧
    (∑ d ∈ uniformStencil rectGrid L 0 (0, 1),
        uniformWeight rectGrid weightHat L 0 (0, 1) d =
          -(2 * (Real.sqrt 5 - 4 * L + 2)) / L) ∧
    (∑ d ∈ uniformStencil rectGrid L 0 (1, 1),
        uniformWeight rectGrid weightHat L 0 (1, 1) d =
          -(2 * (Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10)) / L) := by
  have hLpos : 0 < L := lt_trans (by positivity) hL1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rect_stencil_00 hL1 hL2]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp_rw [rect_weightHat_eval L]
    norm_num [sqrt_four, sqrt_eight]; field_simp [hLpos.ne']; ring
  · rw [rect_stencil_10 hL1 hL2]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp_rw [rect_weightHat_eval L]
    norm_num [sqrt_nine]; field_simp [hLpos.ne']; ring
  · rw [rect_stencil_01 hL1 hL2]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp_rw [rect_weightHat_eval L]
    norm_num [sqrt_nine]; field_simp [hLpos.ne']; ring
  · rw [rect_stencil_11 hL1 hL2]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp_rw [rect_weightHat_eval L]
    norm_num; field_simp [hLpos.ne']; ring

private lemma rect_hat_coeff_eq {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L)
    (hL2 : L < Real.sqrt 13 / 2) {m : ℤ × ℤ} (hm1 : m.1 ∈ Finset.Icc (-3 : ℤ) 3)
    (hm2 : m.2 ∈ Finset.Icc (-3 : ℤ) 3) :
    let k := rectHatCoeffs L
    subdivMaskCoeff rectGrid weightHat L m =
      ![0, k.a, k.b, k.c, k.d, k.e, k.f, k.g, k.h] (rectHatTag m.1 m.2) := by
  have hL : rectGrid.diam < L := rect_diam_lt hL1
  have hLpos : 0 < L := lt_trans (by positivity) hL1
  obtain ⟨hd1, hd2, hd3⟩ := rect_denoms_neg hL1
  let r : ℤ × ℤ := (m.1 % 2, m.2 % 2); let d : ℤ × ℤ := ((m.1 + r.1) / 2, (m.2 + r.2) / 2)
  have hr1 : r.1 = 0 ∨ r.1 = 1 := Int.emod_two_eq_zero_or_one m.1
  have hr2 : r.2 = 0 ∨ r.2 = 1 := Int.emod_two_eq_zero_or_one m.2
  have h21 : 2 * d.1 - r.1 = m.1 := by dsimp [r, d]; omega
  have h22 : 2 * d.2 - r.2 = m.2 := by dsimp [r, d]; omega
  have hmem_iff := rect_mem_stencil_iff_q hL1 hL2 hm1 hm2
  rw [subdivMaskCoeff_def]
  change (if d ∈ uniformStencil rectGrid L 0 r then
    uniformAlpha rectGrid weightHat L 0 r d else 0) = _
  obtain ⟨hsum00, hsum10, hsum01, hsum11⟩ := rect_hat_weight_sums hL1 hL2
  by_cases hd : d ∈ uniformStencil rectGrid L 0 r
  · have hq10 : m.1 ^ 2 + m.2 ^ 2 ≤ 10 := hmem_iff.mp hd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h,
      uniformAlpha_eq_weight_div_sum rectGrid hL weightHat_pos_on_Ico 0 r d,
      rect_weightHat_eval L, h21, h22]
    obtain ⟨heven, h11c, hmixed⟩ := rectHat_q_cases m.1 hm1 m.2 hm2 hq10
    by_cases h00 : m.1 % 2 = 0 ∧ m.2 % 2 = 0
    · rw [show r = (0, 0) from Prod.ext h00.1 h00.2, hsum00]
      rcases heven h00 with hq | hq | hq <;>
        (conv_rhs => simp [rectHatTag, hq]
         rw [hq]; simp only [Int.cast_zero, Int.cast_ofNat, Real.sqrt_zero, sqrt_four, sqrt_eight]
         rw [rectHatCoeffs_def]; dsimp only
         rw [rect_hat_ratio_00 _ _ L hLpos.ne' hd3.ne]; ring)
    · by_cases h11 : m.1 % 2 = 1 ∧ m.2 % 2 = 1
      · rw [show r = (1, 1) from Prod.ext h11.1 h11.2, hsum11]
        rcases h11c h11 with hq | hq <;>
          (conv_rhs => simp [rectHatTag, hq]
           rw [hq]; simp only [Int.cast_ofNat]
           rw [rectHatCoeffs_def]; dsimp only
           exact rect_hat_ratio_2 _ _ L hLpos.ne' hd1.ne)
      · have hsum_m : ∑ j ∈ uniformStencil rectGrid L 0 r,
            uniformWeight rectGrid weightHat L 0 r j = -(2 * (Real.sqrt 5 - 4 * L + 2)) / L := by
          rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
          · exact absurd ⟨h1, h2⟩ h00
          · rw [show r = (0, 1) from Prod.ext h1 h2]; exact hsum01
          · rw [show r = (1, 0) from Prod.ext h1 h2]; exact hsum10
          · exact absurd ⟨h1, h2⟩ h11
        rw [hsum_m]
        rcases hmixed ⟨h00, h11⟩ with hq | hq | hq <;>
          (conv_rhs => simp [rectHatTag, hq]
           rw [hq]; simp only [Int.cast_one, Int.cast_ofNat, Real.sqrt_one, sqrt_nine]
           rw [rectHatCoeffs_def]; dsimp only
           exact rect_hat_ratio_2 _ _ L hLpos.ne' hd2.ne)
  · have hq_gt : ¬(m.1 ^ 2 + m.2 ^ 2 ≤ 10) := mt hmem_iff.mpr hd
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    have htag0 : rectHatTag m.1 m.2 = 0 := by dsimp [rectHatTag]; split_ifs <;> omega
    rw [htag0]; rfl

/-- For `√10 / 2 < L < √13 / 2`, the hat-weight (`W(t) = 1 - t`) subdivision mask matrix of
`rectGrid` equals `rectHatMask L` (with the `1 / 72` normalization included). -/
theorem rect_hat_mask_eq {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) (hL2 : L < Real.sqrt 13 / 2) :
    subdivMaskMatrix rectGrid weightHat L = rectHatMask L := by
  ext row col; rw [subdivMaskMatrix_apply, rectHatMask_apply_eq]
  have hm1 : ((row : ℤ) - 3) ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm2 : ((col : ℤ) - 3) ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [rect_hat_coeff_eq hL1 hL2 hm1 hm2, rectHatTag_match row col]

/-! ### Section 5.2 source discrepancy witnesses -/

/-- Witness showing that at `L = 31 / 20`, all standing hypotheses `rectGrid.diam < L` and
`3 / 2 < L < √13 / 2` hold, yet `L < √10 / 2`, so the `(1, 1)` stencil contains only `4` vertices
instead of `12`, violating `rectConstMask`. -/
theorem rect_range_erratum_const_counterexample :
    let L : ℝ := 31 / 20
    rectGrid.diam < L ∧ 3 / 2 < L ∧ L < Real.sqrt 13 / 2 ∧
      uniformStencil rectGrid L 0 (1, 1) = {(0, 0), (1, 0), (0, 1), (1, 1)} ∧
      subdivMaskMatrix rectGrid weightConst L 0 2 = 0 ∧ rectConstMask 0 2 = 6 / 72 ∧
      subdivMaskMatrix rectGrid weightConst L 2 2 = 1 / 4 ∧ rectConstMask 2 2 = 1 / 12 := by
  intro L
  have hdiam : rectGrid.diam < L := by rw [rectGrid_diam, Real.sqrt_lt' (by norm_num)]; norm_num [L]
  have h32 : 3 / 2 < L := by norm_num [L]
  have h13 : L < Real.sqrt 13 / 2 := by
    have h : 31 / 10 < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hst : uniformStencil rectGrid L 0 (1, 1) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
    have hLsq2 : L ^ 2 * 4 < 10 := by norm_num [L]
    have hbox : uniformStencil rectGrid L 0 (1, 1) =
        (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter (fun i ↦
          (2 * i.1 - 1) ^ 2 + (2 * i.2 - 1) ^ 2 ≤ 9) := by
      ext i
      rw [mem_uniformStencil_iff, pow_zero, one_mul, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_Icc, ← sq_lt_sq₀ dist_nonneg (by norm_num [L] : (0 : ℝ) ≤ L),
        dist_sq_rect, div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]
      let a : ℤ := 2 * i.1 - 1; let b : ℤ := 2 * i.2 - 1
      have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) =
          (2 * i.1 - (((1, 1) : ℤ × ℤ).1 : ℝ)) ^ 2 +
            (2 * i.2 - (((1, 1) : ℤ × ℤ).2 : ℝ)) ^ 2 := by
        push_cast [a, b]; ring
      rw [← hcast]
      constructor
      · intro h
        have h10 : a ^ 2 + b ^ 2 < 10 := by exact_mod_cast lt_trans h hLsq2
        have ha : -3 ≤ a ∧ a ≤ 3 := ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
        have hb : -3 ≤ b ∧ b ≤ 3 := ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
        exact ⟨⟨⟨by dsimp [a] at ha; omega, by dsimp [a] at ha; omega⟩,
          ⟨by dsimp [b] at hb; omega, by dsimp [b] at hb; omega⟩⟩, by dsimp [a, b] at h10; omega⟩
      · rintro ⟨_, h9⟩
        have hR : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) ≤ 9 := by exact_mod_cast h9
        linarith [show (9 : ℝ) < L ^ 2 * 4 by norm_num [L]]
    rw [hbox]; decide
  have hm02 : subdivMaskMatrix rectGrid weightConst L 0 2 = 0 := by
    rw [subdivMaskMatrix_apply]
    have hnot : ((-1 : ℤ), (0 : ℤ)) ∉ uniformStencil rectGrid L 0 (1, 1) := by rw [hst]; decide
    simpa using subdivMaskCoeff_of_not_mem rectGrid weightConst L (r := (1, 1))
      (by simp) (by simp) hnot
  have hm22 : subdivMaskMatrix rectGrid weightConst L 2 2 = 1 / 4 := by
    rw [subdivMaskMatrix_apply]
    have hmem : ((0 : ℤ), (0 : ℤ)) ∈ uniformStencil rectGrid L 0 (1, 1) := by rw [hst]; decide
    have hcf := subdivMaskCoeff_of_mem rectGrid weightConst L (r := (1, 1)) (by simp) (by simp) hmem
    have hval : uniformAlpha rectGrid weightConst L 0 (1, 1) (0, 0) = 1 / 4 := by
      rw [uniformAlpha_eq_weight_div_sum rectGrid hdiam weightConst_pos_on_Ico 0 (1, 1) (0, 0)]
      simp only [uniformWeight_def, weightConst_def, Finset.sum_const, nsmul_eq_mul, mul_one, hst]
      norm_num
    simpa [hval] using hcf
  exact ⟨hdiam, h32, h13, hst, hm02, by simp [rectConstMask_def]; norm_num,
    hm22, by simp [rectConstMask_def]; norm_num⟩

/-- Witness showing that at `L = 31 / 20` (inside `3 / 2 < L < √13 / 2`), the hat-weight
coefficient `a` is strictly negative, both with and without the `1 / 72` normalization. -/
theorem rect_range_erratum_hat_counterexample :
    let L : ℝ := 31 / 20
    (rectHatCoeffs L).a < 0 ∧
      (-18 * (2 * L - Real.sqrt 10) / (Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10)) < 0 := by
  intro L
  have h10gt : (31 / 10 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs10 : Real.sqrt 10 < 7 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hraw := div_neg_of_pos_of_neg (by dsimp [L]; linarith : 0 < -18 * (2 * L - Real.sqrt 10))
    (by dsimp [L]; linarith : Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10 < 0)
  exact ⟨by rw [rectHatCoeffs_def]; exact mul_neg_of_pos_of_neg (by norm_num) hraw, hraw⟩

/-- Witness showing that the unnormalized hat-weight coefficients on `rectGrid` sum to `72` on
each parity sub-mask, whereas the normalized `rectHatCoeffs` sum to `1`. -/
theorem rect_hat_unnormalized_sum_erratum {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) :
    let k := rectHatCoeffs L
    (72 * k.h + 4 * (72 * k.e) + 4 * (72 * k.c) = 72) ∧
      (2 * (72 * k.g) + 4 * (72 * k.d) + 2 * (72 * k.b) = 72) ∧
      (4 * (72 * k.f) + 8 * (72 * k.a) = 72) ∧
      (k.h + 4 * k.e + 4 * k.c = 1) ∧
      (2 * k.g + 4 * k.d + 2 * k.b = 1) ∧
      (4 * k.f + 8 * k.a = 1) := by
  obtain ⟨hd1, hd2, hd3⟩ := rect_denoms_neg hL1
  rw [rectHatCoeffs_def]; dsimp only
  set d1 : ℝ := Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10
  set d2 : ℝ := Real.sqrt 5 - 4 * L + 2
  set d3 : ℝ := 4 * Real.sqrt 2 - 9 * L + 4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc _ = (72 * d3) / d3 := by ring
      _ = 72 := mul_div_cancel_right₀ 72 hd3.ne
  · calc _ = (72 * d2) / d2 := by ring
      _ = 72 := mul_div_cancel_right₀ 72 hd2.ne
  · calc _ = (72 * d1) / d1 := by ring
      _ = 72 := mul_div_cancel_right₀ 72 hd1.ne
  · calc _ = d3 / d3 := by ring
      _ = 1 := div_self hd3.ne
  · calc _ = d2 / d2 := by ring
      _ = 1 := div_self hd2.ne
  · calc _ = d1 / d1 := by ring
      _ = 1 := div_self hd1.ne

/-! ### Section 5.3: Non-separability and concrete benchmarks -/

private lemma not_separable_of_corner_zero {n : Type*} (M : Matrix n n ℝ) (i j : n)
    (h1 : M i j ≠ 0) (h2 : M j i ≠ 0) (h0 : M i i = 0) :
    ¬∃ u v : n → ℝ, ∀ r c, M r c = u r * v c := by
  rintro ⟨u, v, huv⟩
  have hij : u i * v j ≠ 0 := huv i j ▸ h1
  have hji : u j * v i ≠ 0 := huv j i ▸ h2
  have hii : u i * v i = 0 := huv i i ▸ h0
  rcases mul_eq_zero.mp hii with hui | hvi
  · exact hij (by simp [hui])
  · exact hji (by simp [hvi])

/-- The equilateral constant-weight subdivision mask is not separable. -/
theorem equilateral_const_not_separable :
    ¬∃ u v : Fin 7 → ℝ, ∀ row col, equilateralConstMask row col = u row * v col := by
  refine not_separable_of_corner_zero equilateralConstMask 0 3 ?_ ?_ ?_ <;>
    simp [equilateralConstMask_def]

/-- For `3 / 2 < L`, the equilateral hat-weight mask matrix `equilateralHatMask L` is not
separable. -/
theorem equilateral_hat_not_separable {L : ℝ} (hL1 : 3 / 2 < L) :
    ¬∃ u v : Fin 7 → ℝ, ∀ row col, equilateralHatMask L row col = u row * v col := by
  have ha : 0 < (equilateralHatCoeffs L).a := (equilateral_hat_mask_pos hL1).1
  refine not_separable_of_corner_zero (equilateralHatMask L) 0 3 ?_ ?_ ?_ <;>
    simp [equilateralHatMask_def, ha.ne']

/-- Non-separability of both constant-weight and hat-weight equilateral subdivision masks on
`(3 / 2, √3)`. -/
theorem equilateral_not_separable :
    (¬∃ u v : Fin 7 → ℝ, ∀ row col, equilateralConstMask row col = u row * v col) ∧
      ∀ {L : ℝ}, 3 / 2 < L → L < Real.sqrt 3 →
        ¬∃ u v : Fin 7 → ℝ, ∀ row col,
          subdivMaskMatrix equilateralGrid weightHat L row col = u row * v col :=
  ⟨equilateral_const_not_separable, fun hL1 hL2 ↦ by
    rw [equilateral_hat_mask_eq hL1 hL2]; exact equilateral_hat_not_separable hL1⟩

/-- The triangular-rectangular constant-weight subdivision mask is not separable. -/
theorem rect_const_not_separable :
    ¬∃ u v : Fin 7 → ℝ, ∀ row col, rectConstMask row col = u row * v col := by
  refine not_separable_of_corner_zero rectConstMask 0 2 ?_ ?_ ?_ <;>
    simp [rectConstMask_def]

/-- For `√10 / 2 < L`, the triangular-rectangular hat-weight mask matrix `rectHatMask L` is not
separable. -/
theorem rect_hat_not_separable {L : ℝ} (hL1 : Real.sqrt 10 / 2 < L) :
    ¬∃ u v : Fin 7 → ℝ, ∀ row col, rectHatMask L row col = u row * v col := by
  have ha : 0 < (rectHatCoeffs L).a := (rect_hat_mask_pos hL1).1
  refine not_separable_of_corner_zero (rectHatMask L) 0 2 ?_ ?_ ?_ <;>
    simp [rectHatMask_def, ha.ne']

/-- Non-separability of both constant-weight and hat-weight triangular-rectangular subdivision
masks on `(√10 / 2, √13 / 2)`. -/
theorem rect_not_separable :
    (¬∃ u v : Fin 7 → ℝ, ∀ row col, rectConstMask row col = u row * v col) ∧
      ∀ {L : ℝ}, Real.sqrt 10 / 2 < L → L < Real.sqrt 13 / 2 →
        ¬∃ u v : Fin 7 → ℝ, ∀ row col,
          subdivMaskMatrix rectGrid weightHat L row col = u row * v col :=
  ⟨rect_const_not_separable, fun hL1 hL2 ↦ by
    rw [rect_hat_mask_eq hL1 hL2]; exact rect_hat_not_separable hL1⟩

/-- Verification that `L = 16 / 10` lies strictly in `(3 / 2, √3)`. -/
theorem equilateral_benchmark_valid : (3 / 2 : ℝ) < 16 / 10 ∧ (16 / 10 : ℝ) < Real.sqrt 3 := by
  refine ⟨by norm_num, ?_⟩; rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Concrete benchmark checks on `equilateralGrid` at `L = 16 / 10`: exact constant and hat masks,
explicit central coefficients `c = 3 / 26` and `f = 4 / 13`, positivity, and non-separability. -/
theorem equilateral_benchmark_L_16_10 :
    let L : ℝ := 16 / 10
    subdivMaskMatrix equilateralGrid weightConst L = equilateralConstMask ∧
      subdivMaskMatrix equilateralGrid weightConst L 3 3 = 1 / 7 ∧
      subdivMaskMatrix equilateralGrid weightConst L 0 3 = 1 / 10 ∧
      subdivMaskMatrix equilateralGrid weightHat L = equilateralHatMask L ∧
      (equilateralHatCoeffs L).c = 3 / 26 ∧ (equilateralHatCoeffs L).f = 4 / 13 ∧
      (0 < (equilateralHatCoeffs L).a ∧ 0 < (equilateralHatCoeffs L).b ∧
        0 < (equilateralHatCoeffs L).c ∧ 0 < (equilateralHatCoeffs L).d ∧
        0 < (equilateralHatCoeffs L).e ∧ 0 < (equilateralHatCoeffs L).f) ∧
      ¬∃ u v : Fin 7 → ℝ, ∀ row col,
        subdivMaskMatrix equilateralGrid weightHat L row col = u row * v col := by
  intro L
  obtain ⟨hL1, hL2⟩ := equilateral_benchmark_valid
  have hcm := equilateral_const_mask_eq hL1 hL2
  have hhm := equilateral_hat_mask_eq hL1 hL2
  have hpos := equilateral_hat_mask_pos hL1
  refine ⟨hcm, by rw [hcm]; simp [equilateralConstMask_def]; norm_num,
    by rw [hcm]; simp [equilateralConstMask_def]; norm_num, hhm,
    by rw [equilateralHatCoeffs_def]; norm_num [L],
    by rw [equilateralHatCoeffs_def]; norm_num [L],
    ⟨hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.1, hpos.2.2.2.2.2.1⟩,
    by rw [hhm]; exact equilateral_hat_not_separable hL1⟩

/-- Verification that `L = 7 / 4` lies strictly in `(√10 / 2, √13 / 2)`. -/
theorem rect_benchmark_valid : Real.sqrt 10 / 2 < (7 / 4 : ℝ) ∧ (7 / 4 : ℝ) < Real.sqrt 13 / 2 := by
  refine ⟨?_, ?_⟩
  · have h : Real.sqrt 10 < 7 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · have h : 7 / 2 < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

/-- Concrete benchmark checks on `rectGrid` at `L = 7 / 4`: exact constant and hat masks,
explicit entry values, positivity, and non-separability. -/
theorem rect_benchmark_L_7_4 :
    let L : ℝ := 7 / 4
    subdivMaskMatrix rectGrid weightConst L = rectConstMask ∧
      subdivMaskMatrix rectGrid weightConst L 3 3 = 1 / 9 ∧
      subdivMaskMatrix rectGrid weightConst L 0 2 = 1 / 12 ∧
      subdivMaskMatrix rectGrid weightHat L = rectHatMask L ∧
      (rectHatCoeffs L).b = 1 / (8 * (5 - Real.sqrt 5)) ∧
      (rectHatCoeffs L).g = 5 / (8 * (5 - Real.sqrt 5)) ∧
      (0 < (rectHatCoeffs L).a ∧ 0 < (rectHatCoeffs L).b ∧
        0 < (rectHatCoeffs L).c ∧ 0 < (rectHatCoeffs L).d ∧
        0 < (rectHatCoeffs L).e ∧ 0 < (rectHatCoeffs L).f ∧
        0 < (rectHatCoeffs L).g ∧ 0 < (rectHatCoeffs L).h) ∧
      ¬∃ u v : Fin 7 → ℝ, ∀ row col,
        subdivMaskMatrix rectGrid weightHat L row col = u row * v col := by
  intro L
  obtain ⟨hL1, hL2⟩ := rect_benchmark_valid
  have hcm := rect_const_mask_eq hL1 hL2
  have hhm := rect_hat_mask_eq hL1 hL2
  have hpos := rect_hat_mask_pos hL1
  have hs5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hne : Real.sqrt 5 - 5 ≠ 0 := by linarith
  have hne2 : 5 - Real.sqrt 5 ≠ 0 := by linarith
  have hcb : (rectHatCoeffs L).b = 1 / (8 * (5 - Real.sqrt 5)) := by
    rw [rectHatCoeffs_def]
    have hd : Real.sqrt 5 - 4 * L + 2 = Real.sqrt 5 - 5 := by dsimp [L]; ring
    dsimp only; rw [hd, show 2 * L - 3 = 1 / 2 by dsimp [L]; ring]
    field_simp [hne, hne2]; ring
  have hcg : (rectHatCoeffs L).g = 5 / (8 * (5 - Real.sqrt 5)) := by
    rw [rectHatCoeffs_def]
    have hd : Real.sqrt 5 - 4 * L + 2 = Real.sqrt 5 - 5 := by dsimp [L]; ring
    dsimp only; rw [hd, show 2 * L - 1 = 5 / 2 by dsimp [L]; ring]
    field_simp [hne, hne2]; ring
  exact ⟨hcm, by rw [hcm]; simp [rectConstMask_def]; norm_num,
    by rw [hcm]; simp [rectConstMask_def]; norm_num, hhm, hcb, hcg, hpos,
    by rw [hhm]; exact rect_hat_not_separable hL1⟩

end Papers.arxiv_2507_18976
