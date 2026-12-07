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
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Second-Order Approximation Order for Weighted Least Squares Subdivision

This module formalizes Section 4.4 of Conti, López-Ureña, and Yáñez, *Weighted least squares
subdivision schemes for noisy data on triangular meshes* (`arXiv:2507.18976`), covering the
uniform $\ell^1$ bound on $L$-ball subdivision weights, the $O((2^{-k} h)^2)$ one-step
approximation estimate, uniform operator boundedness from level-$0$ convergence, and the
$O(h^2)$ second-order approximation theorems on both finite triangulations and uniform grids,
under standard Lean axioms. The denoising variance bounds and witnesses of Section 4.5 appear in
`Papers.arxiv_2507_18976.Denoising`.

## Main declarations

* `Papers.arxiv_2507_18976.wlsAlpha_const_affine_invariant`: affine invariance of
  constant-weight WLS subdivision coefficients.
* `Papers.arxiv_2507_18976.iterRefine_vertices_nonempty`: every refinement level of a finite
  triangulation has a nonempty vertex set.
* `Papers.arxiv_2507_18976.exists_l1_bound_lBallAlpha`: uniform $\ell^1$ bound on the
  $L$-ball subdivision weights across all refinement levels `k` and vertices `vHat` of a finite
  triangulation when `T.meshDiam < L`.
* `Papers.arxiv_2507_18976.step_approximation_finite`,
  `Papers.arxiv_2507_18976.step_approximation_uniform`: $O((2^{-k} h)^2)$ one-step
  approximation error for $C^2$ functions with bounded second derivative.
* `Papers.arxiv_2507_18976.exists_uniform_sup_bound_of_converges`,
  `Papers.arxiv_2507_18976.approximation_order_finite`,
  `Papers.arxiv_2507_18976.approximation_order_uniform`: uniform operator boundedness from
  level-$0$ convergence and $O(h^2)$ second-order approximation across all refinement levels.

## Source correspondence

* Section 4.4, Lemma `\label{lem:step_approximation}`: `step_approximation_finite`,
  `step_approximation_uniform`.
* Section 4.4, Proposition `\label{prop:approximation}`:
  `exists_uniform_sup_bound_of_converges`, `approximation_order_finite`,
  `approximation_order_uniform`.

## Formalization Notes

* In the proof of Proposition `\label{prop:approximation}`, intermediate step `\eqref{eq:boundS}`
  asserts uniform boundedness of $\prod_{l = k - k_1}^k S_l$ across all $0 \le k_1 \le k$ from
  convergence for initial data on $V^0$ alone; for $k_1 < k$ (starting at positive level
  $k - k_1 \ge 1$), this operator norm can grow exponentially even when the scheme converges on
  $V^0$ (`erratum_boundS_disproof` in `Papers.arxiv_2507_18976.ErrataBoundS`). Proposition
  `\label{prop:approximation}` itself holds as stated (`approximation_order_finite`) via uniform
  boundedness from level $0$ (`exists_uniform_sup_bound_of_converges`) combined with affine
  polynomial reproduction around a fixed basepoint.
-/

@[expose] public section

namespace Papers.arxiv_2507_18976

open scoped BigOperators ContDiff

/-! ### Section 1: Taylor Remainder Bound and Weight Invariance Helpers -/

private lemma contDiff_two_quadratic_bound {F : R2 → ℝ} (hF : ContDiff ℝ 2 F) {M₂ : ℝ}
    (hM : ∀ x : R2, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M₂) (x₀ y : R2) :
    |F y - (F x₀ + fderiv ℝ F x₀ (y - x₀))| ≤ M₂ * ‖y - x₀‖ ^ 2 := by
  have hF12 : ContDiff ℝ ((1 : ℕ∞ω) + 1) F := by norm_num; exact hF
  obtain ⟨hFd, _, hf'cd⟩ := contDiff_succ_iff_fderiv.mp hF12
  have hf'd : Differentiable ℝ (fderiv ℝ F) :=
    (contDiff_one_iff_fderiv.mp hf'cd).1
  have hM' : ∀ z : R2, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂ := fun z ↦ by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ F), norm_iteratedFDeriv_fderiv]
    exact hM z
  have hlip : ∀ z : R2, ‖fderiv ℝ F z - fderiv ℝ F x₀‖ ≤ M₂ * ‖z - x₀‖ := fun z ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hf'd w)
      (fun w _ ↦ hM' w) (Set.mem_univ x₀) (Set.mem_univ z)
  let g : R2 → ℝ := fun w ↦ F w - fderiv ℝ F x₀ w
  have hg_diff : Differentiable ℝ g := hFd.sub (fderiv ℝ F x₀).differentiable
  have hg_fderiv : ∀ z : R2, fderiv ℝ g z = fderiv ℝ F z - fderiv ℝ F x₀ := fun z ↦
    ((hFd z).hasFDerivAt.sub (fderiv ℝ F x₀).hasFDerivAt).fderiv
  have hg_bd : ∀ z ∈ Metric.closedBall x₀ ‖y - x₀‖, ‖fderiv ℝ g z‖ ≤ M₂ * ‖y - x₀‖ := by
    intro z hz
    rw [hg_fderiv z]
    have hzx : ‖z - x₀‖ ≤ ‖y - x₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hM0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM 0)
    exact (hlip z).trans (mul_le_mul_of_nonneg_left hzx hM0)
  have hmv := (convex_closedBall x₀ ‖y - x₀‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ hg_diff w) hg_bd (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
  have hgy : g y - g x₀ = F y - (F x₀ + fderiv ℝ F x₀ (y - x₀)) := by
    dsimp [g]
    rw [map_sub]
    ring
  rw [hgy, Real.norm_eq_abs] at hmv
  simpa [sq, mul_assoc] using hmv

private lemma normalMatrix_image {ι ι' : Type*} [DecidableEq ι'] (s : Finset ι) (f : ι → ι')
    (hf : Function.Injective f) (v : ι' → R2) (w : ι' → ℝ) :
    normalMatrix (s.image f) v w = normalMatrix s (v ∘ f) (w ∘ f) := by
  simp only [normalMatrix_def, Function.comp_apply, Finset.sum_image (fun _ _ _ _ hab ↦ hf hab)]

private lemma muCoeff_image {ι ι' : Type*} [DecidableEq ι'] (s : Finset ι) (f : ι → ι')
    (hf : Function.Injective f) (v : ι' → R2) (w : ι' → ℝ) (j : ι) :
    muCoeff (s.image f) v w (f j) = muCoeff s (v ∘ f) (w ∘ f) j := by
  simp only [muCoeff_def, normalMatrix_image s f hf v w, Function.comp_apply]

private lemma wlsDenom_image {ι ι' : Type*} [DecidableEq ι'] (s : Finset ι) (f : ι → ι')
    (hf : Function.Injective f) (v : ι' → R2) (w : ι' → ℝ) :
    wlsDenom (s.image f) v w = wlsDenom s (v ∘ f) (w ∘ f) := by
  simp only [wlsDenom_def, Finset.sum_image (fun _ _ _ _ hab ↦ hf hab)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [muCoeff_image s f hf v w j]; rfl

private lemma wlsAlpha_image {ι ι' : Type*} [DecidableEq ι'] (s : Finset ι) (f : ι → ι')
    (hf : Function.Injective f) (v : ι' → R2) (w : ι' → ℝ) (j : ι) :
    wlsAlpha (s.image f) v w (f j) = wlsAlpha s (v ∘ f) (w ∘ f) j := by
  simp only [wlsAlpha_def, muCoeff_image s f hf v w j, wlsDenom_image s f hf v w]; rfl

private lemma det3Pts_linear_basis (c u₁ u₂ a b d : R2) :
    let T_aff : R2 → R2 := fun x ↦ c + x 0 • u₁ + x 1 • u₂
    det3Pts (T_aff a) (T_aff b) (T_aff d) = det2Pts u₁ u₂ * det3Pts a b d := by
  intro T_aff
  simp only [T_aff, det3Pts_eq, det2Pts_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Constant-weight WLS coefficients `wlsAlpha` are invariant under any invertible affine
reparameterization of the stencil points and evaluation center. -/
theorem wlsAlpha_const_affine_invariant {ι : Type*} (s : Finset ι) (v : ι → R2)
    (c u₁ u₂ vHat : R2) (hu : det2Pts u₁ u₂ ≠ 0) (i : ι) :
    let T_aff : R2 → R2 := fun x ↦ c + x 0 • u₁ + x 1 • u₂
    wlsAlpha s (fun j ↦ T_aff (v j) - T_aff vHat) (fun _ ↦ 1) i =
      wlsAlpha s (fun j ↦ v j - vHat) (fun _ ↦ 1) i := by
  intro T_aff
  have hmu : ∀ j : ι,
      muCoeff s (fun m ↦ T_aff (v m) - T_aff vHat) (fun _ ↦ 1) j =
        det2Pts u₁ u₂ ^ 2 * muCoeff s (fun m ↦ v m - vHat) (fun _ ↦ 1) j := fun j ↦ by
    rw [muCoeff_eq_half_sum, muCoeff_eq_half_sum]
    calc
      (1 / 2 : ℝ) * ∑ a ∈ s, ∑ b ∈ s,
          1 * 1 * det2Pts (T_aff (v a) - T_aff vHat) (T_aff (v b) - T_aff vHat) *
            det3Pts (T_aff (v j) - T_aff vHat) (T_aff (v a) - T_aff vHat)
              (T_aff (v b) - T_aff vHat)
        = (1 / 2 : ℝ) * ∑ a ∈ s, ∑ b ∈ s,
            det2Pts u₁ u₂ ^ 2 *
              (1 * 1 * det2Pts (v a - vHat) (v b - vHat) *
                det3Pts (v j - vHat) (v a - vHat) (v b - vHat)) := by
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [det2Pts_sub_eq, det3Pts_sub_eq, det3Pts_linear_basis, det3Pts_linear_basis,
            det2Pts_sub_eq, det3Pts_sub_eq]
          ring
      _ = det2Pts u₁ u₂ ^ 2 * ((1 / 2 : ℝ) * ∑ a ∈ s, ∑ b ∈ s,
            1 * 1 * det2Pts (v a - vHat) (v b - vHat) *
              det3Pts (v j - vHat) (v a - vHat) (v b - vHat)) := by
          simp only [← Finset.mul_sum]; ring
  have hden :
      wlsDenom s (fun m ↦ T_aff (v m) - T_aff vHat) (fun _ ↦ 1) =
        det2Pts u₁ u₂ ^ 2 * wlsDenom s (fun m ↦ v m - vHat) (fun _ ↦ 1) := by
    simp only [wlsDenom_def, hmu, one_mul, ← Finset.mul_sum]
  rw [wlsAlpha_def, wlsAlpha_def, hmu i, hden, one_mul, one_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hu)

/-- Every refinement level of a `FiniteTriangulation` has a nonempty vertex set. -/
theorem iterRefine_vertices_nonempty (T : FiniteTriangulation) (k : ℕ) :
    (iterRefine T k).vertices.Nonempty := by
  obtain ⟨t, ht⟩ := (iterRefine T k).nonempty_faces
  have hcard : t.card = 3 := (iterRefine T k).card_eq_three t ht
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  exact ⟨v, ((iterRefine T k).mem_vertices_iff v).mpr ⟨t, ht, hv⟩⟩

/-! ### Section 2: Uniform $\ell^1$ Bound on Finite-Triangulation $L$-Ball Weights -/

private lemma abs_det2Pts_le (u v : R2) : |det2Pts u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [det2Pts_def]
  have hu0 : |u 0| ≤ ‖u‖ := PiLp.norm_apply_le u 0
  have hu1 : |u 1| ≤ ‖u‖ := PiLp.norm_apply_le u 1
  have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
  calc
    |u 0 * v 1 - u 1 * v 0| ≤ |u 0 * v 1| + |u 1 * v 0| := abs_sub _ _
    _ = |u 0| * |v 1| + |u 1| * |v 0| := by rw [abs_mul, abs_mul]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr
    _ = 2 * ‖u‖ * ‖v‖ := by ring

private lemma affineIndependent_triple_of_face (T : FiniteTriangulation) {t : Finset R2}
    (ht : t ∈ T.faces) {a b c : R2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht_eq : t = {a, b, c}) : AffineIndependent ℝ ![a, b, c] := by
  let f : Fin 3 → t :=
    ![⟨a, ht_eq ▸ by simp⟩, ⟨b, ht_eq ▸ by simp⟩, ⟨c, ht_eq ▸ by simp⟩]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hval <;>
      first | rfl | exact absurd hval hab | exact absurd hval hac |
        exact absurd hval hab.symm | exact absurd hval hbc |
        exact absurd hval hac.symm | exact absurd hval hbc.symm
  have hcomp : ((fun v : t ↦ (v : R2)) ∘ f) = ![a, b, c] := by
    ext i x; fin_cases i <;> rfl
  rw [← hcomp]
  exact (T.affineIndependent t ht).comp_embedding ⟨f, hf_inj⟩

private lemma card_three_erase_eq_two {α : Type*} [DecidableEq α] {t : Finset α}
    (ht : t.card = 3) {a : α} (ha : a ∈ t) :
    ∃ b c : α, b ≠ c ∧ a ≠ b ∧ a ≠ c ∧ t = {a, b, c} := by
  have her : (t.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, ht]
  obtain ⟨b, c, hbc, hteq⟩ := Finset.card_eq_two.mp her
  have hb : b ∈ t.erase a := by rw [hteq]; simp
  have hc : c ∈ t.erase a := by rw [hteq]; simp
  refine ⟨b, c, hbc, (Finset.mem_erase.mp hb).1.symm, (Finset.mem_erase.mp hc).1.symm, ?_⟩
  rw [← Finset.insert_erase ha, hteq]

private lemma card_three_erase_two_eq_one {α : Type*} [DecidableEq α] {t : Finset α}
    (ht : t.card = 3) {a b : α} (hab : a ≠ b) (ha : a ∈ t) (hb : b ∈ t) :
    ∃ c : α, a ≠ c ∧ b ≠ c ∧ t = {a, b, c} := by
  have hae : a ∈ t.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have hcard : ((t.erase b).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem hae, Finset.card_erase_of_mem hb, ht]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hc_mem : c ∈ (t.erase b).erase a := by rw [hc]; simp
  have hac : a ≠ c := (Finset.mem_erase.mp hc_mem).1.symm
  have hbc : b ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1.symm
  refine ⟨c, hac, hbc, ?_⟩
  rw [← Finset.insert_erase hb, ← Finset.insert_erase hae, hc]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma barycentric_triangle_expand {t : Finset R2} {a b c : R2}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : t = {a, b, c})
    (n : R2 → ℕ) {D : ℝ} (hD : D ≠ 0) (hn : (∑ u ∈ t, (n u : ℝ)) = D) :
    ∑ u ∈ t, ((n u : ℝ) / D) • u =
      a + ((n b : ℝ) / D) • (b - a) + ((n c : ℝ) / D) • (c - a) := by
  rw [ht, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at hn ⊢
  have hna : (n a : ℝ) = D - n b - n c := by linarith
  rw [hna]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp; ring

private lemma two_pow_succ_norm_diff_lt {k : ℕ} {L : ℝ} {v vHat : R2}
    (hdist : dist v vHat < (2⁻¹ : ℝ) ^ k * L) :
    ‖(2 : ℝ) ^ (k + 1) • (v - vHat)‖ < 2 * max L 0 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
  have h1 : (2 : ℝ) ^ (k + 1) * dist v vHat < (2 : ℝ) ^ (k + 1) * ((2⁻¹ : ℝ) ^ k * L) :=
    mul_lt_mul_of_pos_left hdist (by positivity)
  have h2 : (2 : ℝ) ^ (k + 1) * ((2⁻¹ : ℝ) ^ k * L) ≤ 2 * max L 0 := by
    rw [pow_succ, inv_pow]
    have hmul : (2 : ℝ) ^ k * 2 * (((2 : ℝ) ^ k)⁻¹ * L) = 2 * L := by field_simp
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (le_max_left L 0) (by norm_num)
  exact h1.trans_le h2

private lemma abs_sub_eq_add_of_mul_nonpos {x y : ℝ} (h : x * y ≤ 0) : |x - y| = |x| + |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · have hxy : x = 0 ∨ y = 0 := mul_eq_zero.mp (le_antisymm h (mul_nonneg hx hy))
    rcases hxy with rfl | rfl <;> simp [abs_of_nonneg hx, abs_of_nonneg hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hy.trans hx)), abs_of_nonneg hx, abs_of_nonpos hy]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy)), abs_of_nonpos hx, abs_of_nonneg hy]; ring
  · have hxy : x = 0 ∨ y = 0 :=
      mul_eq_zero.mp (le_antisymm h (mul_nonneg_of_nonpos_of_nonpos hx hy))
    rcases hxy with rfl | rfl <;> simp [abs_of_nonpos hx, abs_of_nonpos hy]

private lemma convexHull_pair_det3Pts_zero (a b y : R2)
    (hy : y ∈ convexHull ℝ ({a, b} : Set R2)) : det3Pts a b y = 0 := by
  rw [convexHull_pair] at hy
  obtain ⟨s, t, _, _, hst, rfl⟩ := hy
  have hy_eq : s • a + t • b = a + t • (b - a) := by
    have hs : s = 1 - t := by linarith
    rw [hs]; ext i; simp; ring
  rw [hy_eq, det3Pts_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private lemma pair_opposite_signs_of_inter_card_two (T : FiniteTriangulation)
    {t₁ t₂ : Finset R2} (ht₁ : t₁ ∈ T.faces) (ht₂ : t₂ ∈ T.faces)
    {a b c₁ c₂ : R2} (hab : a ≠ b) (hac₁ : a ≠ c₁) (hbc₁ : b ≠ c₁)
    (hac₂ : a ≠ c₂) (hbc₂ : b ≠ c₂)
    (ht1_eq : t₁ = {a, b, c₁}) (ht2_eq : t₂ = {a, b, c₂})
    (hinter : t₁ ∩ t₂ = {a, b}) :
    det3Pts a b c₁ * det3Pts a b c₂ < 0 := by
  have hdet₁ : det3Pts a b c₁ ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent
      (affineIndependent_triple_of_face T ht₁ hab hac₁ hbc₁ ht1_eq)
  have hdet₂ : det3Pts a b c₂ ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent
      (affineIndependent_triple_of_face T ht₂ hab hac₂ hbc₂ ht2_eq)
  by_contra hle
  push Not at hle
  have hpos_div : 0 < det3Pts a b c₁ / det3Pts a b c₂ := by
    rcases lt_or_gt_of_ne hdet₂ with h2 | h2
    · have h1 : det3Pts a b c₁ < 0 := by
        rcases lt_or_gt_of_ne hdet₁ with h1 | h1
        · exact h1
        · exfalso; nlinarith
      exact div_pos_of_neg_of_neg h1 h2
    · have h1 : 0 < det3Pts a b c₁ := by
        rcases lt_or_gt_of_ne hdet₁ with h1 | h1
        · exfalso; nlinarith
        · exact h1
      exact div_pos h1 h2
  let γ := det3Pts a b c₁ / det3Pts a b c₂
  let α_coeff : ℝ := (det3Pts c₁ b c₂ - (1 / 2 : ℝ) * (det3Pts a b c₂ + det3Pts b b c₂)) /
    det3Pts a b c₂
  let β_coeff : ℝ := (det3Pts a c₁ c₂ - (1 / 2 : ℝ) * (det3Pts a a c₂ + det3Pts a b c₂)) /
    det3Pts a b c₂
  have hpos_t : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      0 ≤ 1 / 2 + t * α_coeff ∧ 0 ≤ 1 / 2 + t * β_coeff := by
    let B := |α_coeff| + |β_coeff| + 1
    refine ⟨1 / (4 * B), by positivity, ?_, ?_, ?_⟩
    · have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg α_coeff, abs_nonneg β_coeff]
      rw [div_lt_one (by positivity)]; linarith
    · have hB : |α_coeff| ≤ B := by dsimp [B]; linarith [abs_nonneg β_coeff]
      have h1 : |1 / (4 * B) * α_coeff| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * B))]
        calc (1 / (4 * B)) * |α_coeff| ≤ (1 / (4 * B)) * B := by gcongr
          _ = 1 / 4 := by field_simp [show B ≠ 0 by positivity]
      linarith [neg_abs_le (1 / (4 * B) * α_coeff)]
    · have hB : |β_coeff| ≤ B := by dsimp [B]; linarith [abs_nonneg α_coeff]
      have h1 : |1 / (4 * B) * β_coeff| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * B))]
        calc (1 / (4 * B)) * |β_coeff| ≤ (1 / (4 * B)) * B := by gcongr
          _ = 1 / 4 := by field_simp [show B ≠ 0 by positivity]
      linarith [neg_abs_le (1 / (4 * B) * β_coeff)]
  obtain ⟨t, ht0, ht1, hα0, hβ0⟩ := hpos_t
  let x : R2 := (1 / 2 - t / 2) • a + (1 / 2 - t / 2) • b + t • c₁
  have hx_C1 : x ∈ convexHull ℝ (t₁ : Set R2) := by
    rw [ht1_eq]
    refine (Finset.mem_convexHull').mpr ⟨fun u ↦
      if u = a then (1 / 2 - t / 2) else if u = b then (1 / 2 - t / 2) else t, ?_, ?_, ?_⟩
    · intro u _; dsimp only; split_ifs <;> linarith
    · rw [Finset.sum_insert (by simp [hab, hac₁]), Finset.sum_insert (by simp [hbc₁]),
        Finset.sum_singleton]
      simp [hab.symm, hac₁.symm, hbc₁.symm]; ring
    · rw [Finset.sum_insert (by simp [hab, hac₁]), Finset.sum_insert (by simp [hbc₁]),
        Finset.sum_singleton]
      simp only [x, hab.symm, hac₁.symm, hbc₁.symm, ↓reduceIte]
      abel
  let l_a : ℝ := 1 / 2 + t * α_coeff
  let l_b : ℝ := 1 / 2 + t * β_coeff
  let l_c : ℝ := t * γ
  have hl_c0 : 0 ≤ l_c := mul_nonneg ht0.le hpos_div.le
  have hl_sum : l_a + l_b + l_c = 1 := by
    have hcyc : det3Pts c₁ b c₂ + det3Pts a c₁ c₂ + det3Pts a b c₁ = det3Pts a b c₂ := by
      simp only [det3Pts_eq]; ring
    have hbb : det3Pts b b c₂ = 0 := det3Pts_self_left b c₂
    have haa : det3Pts a a c₂ = 0 := det3Pts_self_left a c₂
    dsimp [l_a, l_b, l_c, α_coeff, β_coeff, γ]
    rw [hbb, haa, add_zero, zero_add]
    have hexp : (1 / 2 + t * ((det3Pts c₁ b c₂ - 1 / 2 * det3Pts a b c₂) / det3Pts a b c₂)) +
        (1 / 2 + t * ((det3Pts a c₁ c₂ - 1 / 2 * det3Pts a b c₂) / det3Pts a b c₂)) +
        t * (det3Pts a b c₁ / det3Pts a b c₂) =
        1 + t * ((det3Pts c₁ b c₂ + det3Pts a c₁ c₂ + det3Pts a b c₁ - det3Pts a b c₂) /
          det3Pts a b c₂) := by
      field_simp [hdet₂]; ring
    rw [hexp, hcyc, sub_self, zero_div, mul_zero, add_zero]
  have hx_eq2 : x = l_a • a + l_b • b + l_c • c₂ := by
    have hdet_id : ∀ p : R2,
        det3Pts a b c₂ • p =
          det3Pts p b c₂ • a + det3Pts a p c₂ • b + det3Pts a b p • c₂ := fun p ↦ by
      ext i; fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, det3Pts_eq, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring)
    have hdet_x1 : det3Pts x b c₂ = det3Pts a b c₂ * l_a := by
      have hx_lin : det3Pts x b c₂ = (1 / 2 - t / 2) * det3Pts a b c₂ +
          (1 / 2 - t / 2) * det3Pts b b c₂ + t * det3Pts c₁ b c₂ := by
        simp only [x, det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hx_lin, det3Pts_self_left b c₂]
      dsimp [l_a, α_coeff]
      field_simp [hdet₂]
      simp only [det3Pts_self_left]; ring
    have hdet_x2 : det3Pts a x c₂ = det3Pts a b c₂ * l_b := by
      have hx_lin : det3Pts a x c₂ = (1 / 2 - t / 2) * det3Pts a a c₂ +
          (1 / 2 - t / 2) * det3Pts a b c₂ + t * det3Pts a c₁ c₂ := by
        simp only [x, det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hx_lin, det3Pts_self_left a c₂]
      dsimp [l_b, β_coeff]
      field_simp [hdet₂]
      simp only [det3Pts_self_left]; ring
    have hdet_x3 : det3Pts a b x = det3Pts a b c₂ * l_c := by
      have hx_lin : det3Pts a b x = (1 / 2 - t / 2) * det3Pts a b a +
          (1 / 2 - t / 2) * det3Pts a b b + t * det3Pts a b c₁ := by
        simp only [x, det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hx_lin, det3Pts_self_mid, det3Pts_self_right]
      dsimp [l_c, γ]
      field_simp [hdet₂]; ring
    have hscaled : det3Pts a b c₂ • x = det3Pts a b c₂ • (l_a • a + l_b • b + l_c • c₂) := by
      rw [hdet_id x, hdet_x1, hdet_x2, hdet_x3, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    exact smul_right_injective R2 hdet₂ hscaled
  have hx_C2 : x ∈ convexHull ℝ (t₂ : Set R2) := by
    rw [ht2_eq]
    refine (Finset.mem_convexHull').mpr ⟨fun u ↦
      if u = a then l_a else if u = b then l_b else l_c, ?_, ?_, ?_⟩
    · intro u _; dsimp only; split_ifs <;> assumption
    · rw [Finset.sum_insert (by simp [hab, hac₂]), Finset.sum_insert (by simp [hbc₂]),
        Finset.sum_singleton]
      simp only [hab.symm, hac₂.symm, hbc₂.symm, ↓reduceIte]
      linarith [hl_sum]
    · rw [Finset.sum_insert (by simp [hab, hac₂]), Finset.sum_insert (by simp [hbc₂]),
        Finset.sum_singleton]
      simp only [hx_eq2, hab.symm, hac₂.symm, hbc₂.symm, ↓reduceIte]
      abel
  have hx_inter : x ∈ convexHull ℝ ((t₁ ∩ t₂ : Finset R2) : Set R2) := by
    rw [← T.inter_convexHull t₁ ht₁ t₂ ht₂]
    exact ⟨hx_C1, hx_C2⟩
  rw [hinter] at hx_inter
  have hzero := convexHull_pair_det3Pts_zero a b x (by simpa using hx_inter)
  have hnonzero : det3Pts a b x ≠ 0 := by
    have hx_lin : det3Pts a b x = t * det3Pts a b c₁ := by
      simp only [x, det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hx_lin]
    exact mul_ne_zero ht0.ne' hdet₁
  exact hnonzero hzero

private lemma disjoint_convexHull_pos_dist (T : FiniteTriangulation) {t₁ t₂ : Finset R2}
    (ht₁ : t₁ ∈ T.faces) (ht₂ : t₂ ∈ T.faces) (hc0 : t₁ ∩ t₂ = ∅) :
    ∃ δ > 0, ∀ p ∈ convexHull ℝ (t₁ : Set R2), ∀ q ∈ convexHull ℝ (t₂ : Set R2), δ ≤ dist p q := by
  let C₁ : Set R2 := convexHull ℝ (t₁ : Set R2)
  let C₂ : Set R2 := convexHull ℝ (t₂ : Set R2)
  have hC1_cp : IsCompact C₁ := (t₁.finite_toSet).isCompact_convexHull ℝ
  have hC2_cp : IsCompact C₂ := (t₂.finite_toSet).isCompact_convexHull ℝ
  have hcard₁ : t₁.card = 3 := T.card_eq_three t₁ ht₁
  have hcard₂ : t₂.card = 3 := T.card_eq_three t₂ ht₂
  have hC1_ne : C₁.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < t₁.card)
    exact ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.mpr ha)⟩
  have hC2_ne : C₂.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < t₂.card)
    exact ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.mpr ha)⟩
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hC1_cp.exists_isMinOn hC1_ne
    (Metric.continuous_infDist_pt C₂).continuousOn
  have hp₀_not : p₀ ∉ C₂ := by
    intro hp₂
    have hmem : p₀ ∈ C₁ ∩ C₂ := ⟨hp₀, hp₂⟩
    rw [T.inter_convexHull t₁ ht₁ t₂ ht₂, hc0] at hmem
    simp at hmem
  have hδ : 0 < Metric.infDist p₀ C₂ :=
    (hC2_cp.isClosed.notMem_iff_infDist_pos hC2_ne).mp hp₀_not
  refine ⟨Metric.infDist p₀ C₂, hδ, fun p hp q hq ↦ ?_⟩
  exact (hp₀_min hp).trans (Metric.infDist_le_dist_of_mem hq)

private lemma mem_convexHull_dyadic {t : Finset R2} {n : R2 → ℕ} {m : ℕ}
    (hn : ∑ u ∈ t, n u = 2 ^ m) :
    ∑ u ∈ t, ((n u : ℝ) / (2 : ℝ) ^ m) • u ∈ convexHull ℝ (t : Set R2) :=
  (Finset.mem_convexHull').mpr ⟨fun u ↦ (n u : ℝ) / 2 ^ m, fun _ _ ↦ by positivity, by
    rw [← Finset.sum_div, ← Nat.cast_sum, hn]; push_cast; exact div_self (by positivity), rfl⟩

private lemma pair_case_zero (T : FiniteTriangulation) (L : ℝ)
    {t₁ t₂ : Finset R2} (ht₁ : t₁ ∈ T.faces) (ht₂ : t₂ ∈ T.faces) (hc0 : t₁ ∩ t₂ = ∅) :
    ∃ U : Finset R2, ∃ K : ℕ, ∀ k ≥ K, ∀ n₁ n₂ : R2 → ℕ,
      ∑ u ∈ t₁, n₁ u = 2 ^ (k + 1) → ∑ u ∈ t₂, n₂ u = 2 ^ k →
      dist (∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u)
        (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u) < (2⁻¹ : ℝ) ^ k * L →
      (2 : ℝ) ^ k • ((∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u) -
        (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u)) ∈ U := by
  obtain ⟨δ, hδ, hdist_min⟩ := disjoint_convexHull_pos_dist T ht₁ ht₂ hc0
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by positivity : 0 < max L 1))
    (by norm_num : (2⁻¹ : ℝ) < 1)
  refine ⟨∅, K, fun k hk n₁ n₂ hn₁ hn₂ hdist ↦ ?_⟩
  exfalso
  have hmin_le : δ ≤ dist (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u)
      (∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u) :=
    hdist_min _ (mem_convexHull_dyadic hn₁) _ (mem_convexHull_dyadic hn₂)
  have hpow_le : (2⁻¹ : ℝ) ^ k * L ≤ (2⁻¹ : ℝ) ^ K * max L 1 := by
    calc (2⁻¹ : ℝ) ^ k * L ≤ (2⁻¹ : ℝ) ^ k * max L 1 :=
          mul_le_mul_of_nonneg_left (le_max_left L 1) (by positivity)
      _ ≤ (2⁻¹ : ℝ) ^ K * max L 1 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
            (by positivity)
  have hK_lt : (2⁻¹ : ℝ) ^ K * max L 1 < δ := (lt_div_iff₀ (by positivity)).mp hK
  rw [dist_comm] at hdist
  linarith

private lemma pair_case_one (T : FiniteTriangulation) (L : ℝ)
    {t₁ t₂ : Finset R2} (ht₁ : t₁ ∈ T.faces) (ht₂ : t₂ ∈ T.faces)
    {a : R2} (ha : t₁ ∩ t₂ = {a}) :
    ∃ U : Finset R2, ∃ K : ℕ, ∀ k ≥ K, ∀ n₁ n₂ : R2 → ℕ,
      ∑ u ∈ t₁, n₁ u = 2 ^ (k + 1) → ∑ u ∈ t₂, n₂ u = 2 ^ k →
      dist (∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u)
        (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u) < (2⁻¹ : ℝ) ^ k * L →
      (2 : ℝ) ^ k • ((∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u) -
        (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u)) ∈ U := by
  have hcard₁ : t₁.card = 3 := T.card_eq_three t₁ ht₁
  have hcard₂ : t₂.card = 3 := T.card_eq_three t₂ ht₂
  have ha₁ : a ∈ t₁ := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).1
  have ha₂ : a ∈ t₂ := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).2
  obtain ⟨b₁, c₁, hb₁c₁, hab₁, hac₁, ht1_eq⟩ := card_three_erase_eq_two hcard₁ ha₁
  obtain ⟨b₂, c₂, hb₂c₂, hab₂, hac₂, ht2_eq⟩ := card_three_erase_eq_two hcard₂ ha₂
  have hdet₁ : det3Pts a b₁ c₁ ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent
      (affineIndependent_triple_of_face T ht₁ hab₁ hac₁ hb₁c₁ ht1_eq)
  have hdet₂ : det3Pts a b₂ c₂ ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent
      (affineIndependent_triple_of_face T ht₂ hab₂ hac₂ hb₂c₂ ht2_eq)
  let K_simp : Set (ℝ × ℝ × ℝ × ℝ) :=
    { p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 1 }
  have hK_closed : IsClosed K_simp := by
    have h1 : IsClosed { p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1 } :=
      isClosed_le continuous_const continuous_fst
    have h2 : IsClosed { p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1 } :=
      isClosed_le continuous_const (continuous_fst.comp continuous_snd)
    have h3 : IsClosed { p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.2.1 } :=
      isClosed_le continuous_const (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have h4 : IsClosed { p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.2.2 } :=
      isClosed_le continuous_const (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have h5 : IsClosed { p : ℝ × ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 1 } :=
      isClosed_eq (((continuous_fst.add (continuous_fst.comp continuous_snd)).add
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).add
          (continuous_snd.comp (continuous_snd.comp continuous_snd))) continuous_const
    dsimp [K_simp]
    simp only [Set.ofPred_and]
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hK_sub : K_simp ⊆ (Set.Icc 0 1) ×ˢ ((Set.Icc 0 1) ×ˢ ((Set.Icc 0 1) ×ˢ Set.Icc 0 1)) := by
    rintro ⟨x₁, x₂, x₃, x₄⟩ ⟨h1, h2, h3, h4, hsum⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩
  have hK_cp : IsCompact K_simp :=
    ((isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).of_isClosed_subset
      hK_closed hK_sub)
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦
    dist (p.1 • (b₁ - a) + p.2.1 • (c₁ - a)) (p.2.2.1 • (b₂ - a) + p.2.2.2 • (c₂ - a))
  have hg_cont : Continuous g := Continuous.dist
    ((continuous_fst.smul continuous_const).add
      ((continuous_fst.comp continuous_snd).smul continuous_const))
    (((continuous_fst.comp (continuous_snd.comp continuous_snd)).smul continuous_const).add
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul continuous_const))
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hK_cp.exists_isMinOn ⟨(1, 0, 0, 0), by simp [K_simp]⟩
    hg_cont.continuousOn
  have hm_pos : 0 < g p₀ := by
    by_contra hle
    have hg0 : g p₀ = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
    have heq_vec : p₀.1 • (b₁ - a) + p₀.2.1 • (c₁ - a) =
        p₀.2.2.1 • (b₂ - a) + p₀.2.2.2 • (c₂ - a) := dist_eq_zero.mp hg0
    let z : R2 := a + p₀.1 • (b₁ - a) + p₀.2.1 • (c₁ - a)
    obtain ⟨hp1, hp2, hp3, hp4, hpsum⟩ := hp₀
    have hz_C1 : z ∈ convexHull ℝ (t₁ : Set R2) := by
      rw [ht1_eq]
      refine (Finset.mem_convexHull').mpr ⟨fun u ↦
        if u = a then (1 - p₀.1 - p₀.2.1) else if u = b₁ then p₀.1 else p₀.2.1, ?_, ?_, ?_⟩
      · intro u _; dsimp only; split_ifs <;> linarith
      · rw [Finset.sum_insert (by simp [hab₁, hac₁]), Finset.sum_insert (by simp [hb₁c₁]),
          Finset.sum_singleton]
        simp [hab₁.symm, hac₁.symm, hb₁c₁.symm]
      · rw [Finset.sum_insert (by simp [hab₁, hac₁]), Finset.sum_insert (by simp [hb₁c₁]),
          Finset.sum_singleton]
        simp only [z, hab₁.symm, hac₁.symm, hb₁c₁.symm, ↓reduceIte]
        ext i; simp; ring
    have hz_C2 : z ∈ convexHull ℝ (t₂ : Set R2) := by
      rw [ht2_eq]
      have hz2 : z = a + p₀.2.2.1 • (b₂ - a) + p₀.2.2.2 • (c₂ - a) := by
        dsimp [z]; rw [add_assoc, heq_vec, ← add_assoc]
      refine (Finset.mem_convexHull').mpr ⟨fun u ↦
        if u = a then (1 - p₀.2.2.1 - p₀.2.2.2) else if u = b₂ then p₀.2.2.1 else p₀.2.2.2,
        ?_, ?_, ?_⟩
      · intro u _; dsimp only; split_ifs <;> linarith
      · rw [Finset.sum_insert (by simp [hab₂, hac₂]), Finset.sum_insert (by simp [hb₂c₂]),
          Finset.sum_singleton]
        simp [hab₂.symm, hac₂.symm, hb₂c₂.symm]
      · rw [Finset.sum_insert (by simp [hab₂, hac₂]), Finset.sum_insert (by simp [hb₂c₂]),
          Finset.sum_singleton]
        simp only [hz2, hab₂.symm, hac₂.symm, hb₂c₂.symm, ↓reduceIte]
        ext i; simp; ring
    have hz_inter : z ∈ convexHull ℝ ((t₁ ∩ t₂ : Finset R2) : Set R2) := by
      rw [← T.inter_convexHull t₁ ht₁ t₂ ht₂]; exact ⟨hz_C1, hz_C2⟩
    rw [ha] at hz_inter
    simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hz_inter
    have hvec1_0 : p₀.1 • (b₁ - a) + p₀.2.1 • (c₁ - a) = 0 := by
      have hz' : z - a = 0 := sub_eq_zero.mpr hz_inter
      dsimp [z] at hz'; rwa [add_assoc, add_sub_cancel_left] at hz'
    have hvec2_0 : p₀.2.2.1 • (b₂ - a) + p₀.2.2.2 • (c₂ - a) = 0 := by rw [← heq_vec, hvec1_0]
    have hkill : ∀ {u₁ u₂ : R2} {α β : ℝ}, det3Pts a u₁ u₂ ≠ 0 →
        α • (u₁ - a) + β • (u₂ - a) = 0 → α = 0 ∧ β = 0 := by
      intro u₁ u₂ α β hdet hv
      have hα : α = 0 := by
        have hd := congrArg (fun w ↦ det2Pts w (u₂ - a)) hv
        have hc : det2Pts (α • (u₁ - a) + β • (u₂ - a)) (u₂ - a) = α * det3Pts a u₁ u₂ := by
          simp only [det2Pts_def, det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul]; ring
        rw [hc, det2Pts_def] at hd
        simp only [PiLp.zero_apply, zero_mul, sub_self, mul_eq_zero] at hd
        exact hd.resolve_right hdet
      have hβ : β = 0 := by
        have hd := congrArg (fun w ↦ det2Pts (u₁ - a) w) hv
        have hc : det2Pts (u₁ - a) (α • (u₁ - a) + β • (u₂ - a)) = β * det3Pts a u₁ u₂ := by
          simp only [det2Pts_def, det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul]; ring
        rw [hc, det2Pts_def] at hd
        simp only [PiLp.zero_apply, mul_zero, sub_self, mul_eq_zero] at hd
        exact hd.resolve_right hdet
      exact ⟨hα, hβ⟩
    obtain ⟨hp1_0, hp2_0⟩ := hkill hdet₁ hvec1_0
    obtain ⟨hp3_0, hp4_0⟩ := hkill hdet₂ hvec2_0
    linarith
  let N : ℕ := Nat.ceil (2 * max L 0 / g p₀)
  let box := Finset.range (N + 1)
  let U : Finset R2 := box.biUnion fun (m₁ : ℕ) ↦ box.biUnion fun (m₂ : ℕ) ↦
    box.biUnion fun (m₃ : ℕ) ↦ box.image fun (m₄ : ℕ) ↦
      (1 / 2 : ℝ) • (((m₃ : ℝ) • (b₂ - a) + (m₄ : ℝ) • (c₂ - a)) -
        ((m₁ : ℝ) • (b₁ - a) + (m₂ : ℝ) • (c₁ - a)))
  refine ⟨U, 0, fun k _ n₁ n₂ hn₁ hn₂ hdist ↦ ?_⟩
  have hn1R : (∑ u ∈ t₁, (n₁ u : ℝ)) = (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn₁
  have hn2R : (∑ u ∈ t₂, (n₂ u : ℝ)) = (2 : ℝ) ^ k := by exact_mod_cast hn₂
  have hvHat_eq := barycentric_triangle_expand hab₁ hac₁ hb₁c₁ ht1_eq n₁ (by positivity) hn1R
  have hv_eq : ∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u =
      a + ((2 * n₂ b₂ : ℝ) / 2 ^ (k + 1)) • (b₂ - a) +
        ((2 * n₂ c₂ : ℝ) / 2 ^ (k + 1)) • (c₂ - a) := by
    rw [barycentric_triangle_expand hab₂ hac₂ hb₂c₂ ht2_eq n₂ (by positivity) hn2R]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [pow_succ]; field_simp
  let S : ℕ := n₁ b₁ + n₁ c₁ + 2 * n₂ b₂ + 2 * n₂ c₂
  have hS_bd : S ≤ N := by
    by_cases hS0 : S = 0
    · rw [hS0]; exact Nat.zero_le N
    · have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
      let sR : ℝ := (S : ℝ) / (2 : ℝ) ^ (k + 1)
      have hsR : 0 < sR := div_pos hSR (by positivity)
      let p : ℝ × ℝ × ℝ × ℝ :=
        ((n₁ b₁ : ℝ) / S, (n₁ c₁ : ℝ) / S, (2 * n₂ b₂ : ℝ) / S, (2 * n₂ c₂ : ℝ) / S)
      have hp_mem : p ∈ K_simp := ⟨by positivity, by positivity, by positivity, by positivity, by
        dsimp [p]; field_simp [hSR.ne']; push_cast [S]; ring⟩
      have hgp := hp₀_min hp_mem
      have hdist_eq : dist (∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u)
          (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u) = sR * g p := by
        rw [hv_eq, hvHat_eq, dist_comm, dist_eq_norm]
        dsimp [g]; rw [dist_eq_norm]
        have hsub :
            (a + ((n₁ b₁ : ℝ) / 2 ^ (k + 1)) • (b₁ - a) +
              ((n₁ c₁ : ℝ) / 2 ^ (k + 1)) • (c₁ - a)) -
            (a + ((2 * n₂ b₂ : ℝ) / 2 ^ (k + 1)) • (b₂ - a) +
              ((2 * n₂ c₂ : ℝ) / 2 ^ (k + 1)) • (c₂ - a)) =
            sR • ((p.1 • (b₁ - a) + p.2.1 • (c₁ - a)) -
              (p.2.2.1 • (b₂ - a) + p.2.2.2 • (c₂ - a))) := by
          dsimp [sR, p]; ext i
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hSR.ne']; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg hsR.le]
      have hlt : sR * g p₀ < (2⁻¹ : ℝ) ^ k * max L 0 := by
        calc sR * g p₀ ≤ sR * g p := mul_le_mul_of_nonneg_left hgp hsR.le
          _ = dist (∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u)
                (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u) := hdist_eq.symm
          _ < (2⁻¹ : ℝ) ^ k * L := hdist
          _ ≤ (2⁻¹ : ℝ) ^ k * max L 0 := mul_le_mul_of_nonneg_left (le_max_left L 0) (by positivity)
      have hS_lt : (S : ℝ) < 2 * max L 0 / g p₀ := by
        rw [lt_div_iff₀ hm_pos]
        have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 2 ^ (k + 1))
        have hsR_eq : (2 : ℝ) ^ (k + 1) * (sR * g p₀) = (S : ℝ) * g p₀ := by
          dsimp [sR]; field_simp
        have hrhs_eq : (2 : ℝ) ^ (k + 1) * ((2⁻¹ : ℝ) ^ k * max L 0) = 2 * max L 0 := by
          rw [pow_succ, inv_pow]; field_simp
        linarith
      exact Nat.le_ceil _ |>.trans' hS_lt.le |> Nat.cast_le.mp
  have hmem_box : ∀ m ≤ S, m ∈ box := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.trans hS_bd))
  refine Finset.mem_biUnion.mpr ⟨n₁ b₁, hmem_box (n₁ b₁) (by dsimp [S]; omega),
    Finset.mem_biUnion.mpr ⟨n₁ c₁, hmem_box (n₁ c₁) (by dsimp [S]; omega),
    Finset.mem_biUnion.mpr ⟨2 * n₂ b₂, hmem_box (2 * n₂ b₂) (by dsimp [S]; omega),
    Finset.mem_image.mpr ⟨2 * n₂ c₂, hmem_box (2 * n₂ c₂) (by dsimp [S]; omega), ?_⟩⟩⟩⟩
  rw [hv_eq, hvHat_eq]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  push_cast
  rw [pow_succ]
  field_simp
  ring

private lemma pair_case_two (T : FiniteTriangulation) (L : ℝ)
    {t₁ t₂ : Finset R2} (ht₁ : t₁ ∈ T.faces) (ht₂ : t₂ ∈ T.faces)
    {a b : R2} (hab : a ≠ b) (hinter : t₁ ∩ t₂ = {a, b}) :
    ∃ U : Finset R2, ∃ K : ℕ, ∀ k ≥ K, ∀ n₁ n₂ : R2 → ℕ,
      ∑ u ∈ t₁, n₁ u = 2 ^ (k + 1) → ∑ u ∈ t₂, n₂ u = 2 ^ k →
      dist (∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u)
        (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u) < (2⁻¹ : ℝ) ^ k * L →
      (2 : ℝ) ^ k • ((∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u) -
        (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u)) ∈ U := by
  have hcard₁ : t₁.card = 3 := T.card_eq_three t₁ ht₁
  have hcard₂ : t₂.card = 3 := T.card_eq_three t₂ ht₂
  have ha₁ : a ∈ t₁ := (Finset.mem_inter.mp (hinter ▸ Finset.mem_insert_self a {b})).1
  have ha₂ : a ∈ t₂ := (Finset.mem_inter.mp (hinter ▸ Finset.mem_insert_self a {b})).2
  have hb₁ : b ∈ t₁ := (Finset.mem_inter.mp
    (hinter ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
  have hb₂ : b ∈ t₂ := (Finset.mem_inter.mp
    (hinter ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
  obtain ⟨c₁, hac₁, hbc₁, ht1_eq⟩ := card_three_erase_two_eq_one hcard₁ hab ha₁ hb₁
  obtain ⟨c₂, hac₂, hbc₂, ht2_eq⟩ := card_three_erase_two_eq_one hcard₂ hab ha₂ hb₂
  have hopp : det3Pts a b c₁ * det3Pts a b c₂ < 0 :=
    pair_opposite_signs_of_inter_card_two T ht₁ ht₂ hab hac₁ hbc₁ hac₂ hbc₂
      ht1_eq ht2_eq hinter
  have hdet₁_ne : det3Pts a b c₁ ≠ 0 := fun h ↦ by simp [h] at hopp
  have hdet₂_ne : det3Pts a b c₂ ≠ 0 := fun h ↦ by simp [h] at hopp
  have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  let C_bound : ℝ := 4 * ‖b - a‖ * max L 0
  let M₁ : ℕ := Nat.ceil (C_bound / |det3Pts a b c₁|)
  let M₂ : ℕ := Nat.ceil (C_bound / |det3Pts a b c₂|)
  let M_ab : ℤ := Int.ceil ((2 * max L 0 + (M₂ : ℝ) * ‖c₂ - a‖ + (M₁ : ℝ) * ‖c₁ - a‖) / ‖b - a‖)
  let U : Finset R2 := (Finset.Icc (-M_ab) M_ab).biUnion fun (m_ab : ℤ) ↦
    (Finset.range (M₁ + 1)).biUnion fun (m₁ : ℕ) ↦
    (Finset.range (M₂ + 1)).image fun (m₂ : ℕ) ↦
      (1 / 2 : ℝ) • ((m_ab : ℝ) • (b - a) + (m₂ : ℝ) • (c₂ - a) - (m₁ : ℝ) • (c₁ - a))
  refine ⟨U, 0, fun k _ n₁ n₂ hn₁ hn₂ hdist ↦ ?_⟩
  have hn1R : (∑ u ∈ t₁, (n₁ u : ℝ)) = (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn₁
  have hn2R : (∑ u ∈ t₂, (n₂ u : ℝ)) = (2 : ℝ) ^ k := by exact_mod_cast hn₂
  have hvHat_eq := barycentric_triangle_expand hab hac₁ hbc₁ ht1_eq n₁ (by positivity) hn1R
  have hv_eq : ∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u =
      a + ((2 * n₂ b : ℝ) / 2 ^ (k + 1)) • (b - a) +
        ((2 * n₂ c₂ : ℝ) / 2 ^ (k + 1)) • (c₂ - a) := by
    rw [barycentric_triangle_expand hab hac₂ hbc₂ ht2_eq n₂ (by positivity) hn2R]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [pow_succ]; field_simp
  let diff := (∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u) -
    (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u)
  have hdiff_eq : (2 : ℝ) ^ (k + 1) • diff =
      (((2 * (n₂ b : ℤ) - (n₁ b : ℤ) : ℤ) : ℝ) • (b - a) +
        ((2 * n₂ c₂ : ℕ) : ℝ) • (c₂ - a) - ((n₁ c₁ : ℕ) : ℝ) • (c₁ - a)) := by
    dsimp [diff]; rw [hv_eq, hvHat_eq]
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    push_cast; field_simp; ring
  have hdet_eq : det2Pts (b - a) ((2 : ℝ) ^ (k + 1) • diff) =
      ((2 * n₂ c₂ : ℕ) : ℝ) * det3Pts a b c₂ - ((n₁ c₁ : ℕ) : ℝ) * det3Pts a b c₁ := by
    rw [hdiff_eq]
    simp only [det2Pts_def, det3Pts_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have hdet_abs_eq : |det2Pts (b - a) ((2 : ℝ) ^ (k + 1) • diff)| =
      ((2 * n₂ c₂ : ℕ) : ℝ) * |det3Pts a b c₂| + ((n₁ c₁ : ℕ) : ℝ) * |det3Pts a b c₁| := by
    rw [hdet_eq]
    have hnonpos : (((2 * n₂ c₂ : ℕ) : ℝ) * det3Pts a b c₂) *
        (((n₁ c₁ : ℕ) : ℝ) * det3Pts a b c₁) ≤ 0 := by
      have h1 : (((2 * n₂ c₂ : ℕ) : ℝ) * det3Pts a b c₂) *
          (((n₁ c₁ : ℕ) : ℝ) * det3Pts a b c₁) =
          ((2 * n₂ c₂ : ℕ) : ℝ) * ((n₁ c₁ : ℕ) : ℝ) * (det3Pts a b c₁ * det3Pts a b c₂) := by
        ring
      rw [h1]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hopp.le
    simp only [abs_sub_eq_add_of_mul_nonpos hnonpos, abs_mul, Nat.abs_cast]
  have hnorm_diff : ‖(2 : ℝ) ^ (k + 1) • diff‖ < 2 * max L 0 :=
    two_pow_succ_norm_diff_lt hdist
  have hdet_bd : |det2Pts (b - a) ((2 : ℝ) ^ (k + 1) • diff)| ≤ C_bound := by
    calc |det2Pts (b - a) ((2 : ℝ) ^ (k + 1) • diff)|
        ≤ 2 * ‖b - a‖ * ‖(2 : ℝ) ^ (k + 1) • diff‖ := abs_det2Pts_le _ _
      _ ≤ 2 * ‖b - a‖ * (2 * max L 0) := mul_le_mul_of_nonneg_left hnorm_diff.le (by positivity)
      _ = C_bound := by dsimp [C_bound]; ring
  have hn1_le : n₁ c₁ ≤ M₁ := by
    have hle : ((n₁ c₁ : ℕ) : ℝ) * |det3Pts a b c₁| ≤ C_bound := by
      linarith [mul_nonneg (Nat.cast_nonneg (2 * n₂ c₂)) (abs_nonneg (det3Pts a b c₂)),
        hdet_abs_eq, hdet_bd]
    exact Nat.cast_le.mp (((le_div_iff₀ (abs_pos.mpr hdet₁_ne)).mpr hle).trans (Nat.le_ceil _))
  have hn2_le : 2 * n₂ c₂ ≤ M₂ := by
    have hle : ((2 * n₂ c₂ : ℕ) : ℝ) * |det3Pts a b c₂| ≤ C_bound := by
      linarith [mul_nonneg (Nat.cast_nonneg (n₁ c₁)) (abs_nonneg (det3Pts a b c₁)),
        hdet_abs_eq, hdet_bd]
    exact Nat.cast_le.mp (((le_div_iff₀ (abs_pos.mpr hdet₂_ne)).mpr hle).trans (Nat.le_ceil _))
  let z_ab : ℤ := 2 * (n₂ b : ℤ) - (n₁ b : ℤ)
  have hz_ab_norm : |(z_ab : ℝ)| * ‖b - a‖ ≤
      2 * max L 0 + (M₂ : ℝ) * ‖c₂ - a‖ + (M₁ : ℝ) * ‖c₁ - a‖ := by
    have heq_ba : (z_ab : ℝ) • (b - a) =
        ((2 : ℝ) ^ (k + 1) • diff - ((2 * n₂ c₂ : ℕ) : ℝ) • (c₂ - a)) +
          ((n₁ c₁ : ℕ) : ℝ) • (c₁ - a) := by rw [hdiff_eq]; abel
    calc |(z_ab : ℝ)| * ‖b - a‖ = ‖(z_ab : ℝ) • (b - a)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖(2 : ℝ) ^ (k + 1) • diff - ((2 * n₂ c₂ : ℕ) : ℝ) • (c₂ - a)‖ +
            ‖((n₁ c₁ : ℕ) : ℝ) • (c₁ - a)‖ := by rw [heq_ba]; exact norm_add_le _ _
      _ ≤ (‖(2 : ℝ) ^ (k + 1) • diff‖ + ‖((2 * n₂ c₂ : ℕ) : ℝ) • (c₂ - a)‖) +
            ‖((n₁ c₁ : ℕ) : ℝ) • (c₁ - a)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖(2 : ℝ) ^ (k + 1) • diff‖ + ((2 * n₂ c₂ : ℕ) : ℝ) * ‖c₂ - a‖ +
            ((n₁ c₁ : ℕ) : ℝ) * ‖c₁ - a‖ := by
          simp only [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ 2 * max L 0 + (M₂ : ℝ) * ‖c₂ - a‖ + (M₁ : ℝ) * ‖c₁ - a‖ := by
          have h1 : ((2 * n₂ c₂ : ℕ) : ℝ) ≤ M₂ := by exact_mod_cast hn2_le
          have h2 : ((n₁ c₁ : ℕ) : ℝ) ≤ M₁ := by exact_mod_cast hn1_le
          gcongr
  have hz_ab_le : |z_ab| ≤ M_ab := by
    have hdiv : ((|z_ab| : ℤ) : ℝ) ≤
        (2 * max L 0 + (M₂ : ℝ) * ‖c₂ - a‖ + (M₁ : ℝ) * ‖c₁ - a‖) / ‖b - a‖ :=
      (le_div_iff₀ hba_pos).mpr (by simpa [Int.cast_abs] using hz_ab_norm)
    exact Int.cast_le.mp (hdiv.trans (Int.le_ceil _))
  refine Finset.mem_biUnion.mpr ⟨z_ab, Finset.mem_Icc.mpr (abs_le.mp hz_ab_le),
    Finset.mem_biUnion.mpr ⟨n₁ c₁, Finset.mem_range.mpr (Nat.lt_succ_of_le hn1_le),
    Finset.mem_image.mpr ⟨2 * n₂ c₂, Finset.mem_range.mpr (Nat.lt_succ_of_le hn2_le), ?_⟩⟩⟩
  have hhalf : (2 : ℝ) ^ k • diff = (1 / 2 : ℝ) • ((2 : ℝ) ^ (k + 1) • diff) := by
    rw [smul_smul, pow_succ']; ring_nf
  rw [hhalf, hdiff_eq]

private lemma pair_case_three (T : FiniteTriangulation) (L : ℝ)
    {t₁ : Finset R2} (ht₁ : t₁ ∈ T.faces) :
    ∃ U : Finset R2, ∃ K : ℕ, ∀ k ≥ K, ∀ n₁ n₂ : R2 → ℕ,
      ∑ u ∈ t₁, n₁ u = 2 ^ (k + 1) → ∑ u ∈ t₁, n₂ u = 2 ^ k →
      dist (∑ u ∈ t₁, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u)
        (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u) < (2⁻¹ : ℝ) ^ k * L →
      (2 : ℝ) ^ k • ((∑ u ∈ t₁, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u) -
        (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u)) ∈ U := by
  have hcard₁ : t₁.card = 3 := T.card_eq_three t₁ ht₁
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < t₁.card)
  obtain ⟨b, c, hbc, hab, hac, ht1_eq⟩ := card_three_erase_eq_two hcard₁ ha
  have hdet : det3Pts a b c ≠ 0 :=
    det3Pts_ne_zero_of_affineIndependent
      (affineIndependent_triple_of_face T ht₁ hab hac hbc ht1_eq)
  let M_b : ℤ := Int.ceil (4 * max L 0 * ‖c - a‖ / |det3Pts a b c|)
  let M_c : ℤ := Int.ceil (4 * max L 0 * ‖b - a‖ / |det3Pts a b c|)
  let U : Finset R2 := (Finset.Icc (-M_b) M_b).biUnion fun (m_b : ℤ) ↦
    (Finset.Icc (-M_c) M_c).image fun (m_c : ℤ) ↦
      (1 / 2 : ℝ) • ((m_b : ℝ) • (b - a) + (m_c : ℝ) • (c - a))
  refine ⟨U, 0, fun k _ n₁ n₂ hn₁ hn₂ hdist ↦ ?_⟩
  have hn1R : (∑ u ∈ t₁, (n₁ u : ℝ)) = (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn₁
  have hn2R : (∑ u ∈ t₁, (n₂ u : ℝ)) = (2 : ℝ) ^ k := by exact_mod_cast hn₂
  have hvHat_eq := barycentric_triangle_expand hab hac hbc ht1_eq n₁ (by positivity) hn1R
  have hv_eq : ∑ u ∈ t₁, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u =
      a + ((2 * n₂ b : ℝ) / 2 ^ (k + 1)) • (b - a) +
        ((2 * n₂ c : ℝ) / 2 ^ (k + 1)) • (c - a) := by
    rw [barycentric_triangle_expand hab hac hbc ht1_eq n₂ (by positivity) hn2R]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [pow_succ]; field_simp
  let diff := (∑ u ∈ t₁, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u) -
    (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u)
  let z_b : ℤ := 2 * (n₂ b : ℤ) - (n₁ b : ℤ)
  let z_c : ℤ := 2 * (n₂ c : ℤ) - (n₁ c : ℤ)
  have hdiff_eq : (2 : ℝ) ^ (k + 1) • diff = (z_b : ℝ) • (b - a) + (z_c : ℝ) • (c - a) := by
    dsimp [diff, z_b, z_c]; rw [hv_eq, hvHat_eq]
    ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    push_cast; field_simp; ring
  have hnorm_diff : ‖(2 : ℝ) ^ (k + 1) • diff‖ < 2 * max L 0 :=
    two_pow_succ_norm_diff_lt hdist
  have hzb_le : |z_b| ≤ M_b := by
    have hd : det2Pts ((2 : ℝ) ^ (k + 1) • diff) (c - a) = (z_b : ℝ) * det3Pts a b c := by
      rw [hdiff_eq]
      simp only [det2Pts_def, det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]; ring
    have hbd : |(z_b : ℝ)| * |det3Pts a b c| ≤ 4 * max L 0 * ‖c - a‖ := by
      rw [← abs_mul, ← hd]
      calc |det2Pts ((2 : ℝ) ^ (k + 1) • diff) (c - a)|
          ≤ 2 * ‖(2 : ℝ) ^ (k + 1) • diff‖ * ‖c - a‖ := abs_det2Pts_le _ _
        _ ≤ 2 * (2 * max L 0) * ‖c - a‖ := by gcongr
        _ = 4 * max L 0 * ‖c - a‖ := by ring
    exact Int.cast_le.mp
      (((le_div_iff₀ (abs_pos.mpr hdet)).mpr (by simpa [Int.cast_abs] using hbd)).trans
        (Int.le_ceil _))
  have hzc_le : |z_c| ≤ M_c := by
    have hd : det2Pts (b - a) ((2 : ℝ) ^ (k + 1) • diff) = (z_c : ℝ) * det3Pts a b c := by
      rw [hdiff_eq]
      simp only [det2Pts_def, det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]; ring
    have hbd : |(z_c : ℝ)| * |det3Pts a b c| ≤ 4 * max L 0 * ‖b - a‖ := by
      rw [← abs_mul, ← hd]
      calc |det2Pts (b - a) ((2 : ℝ) ^ (k + 1) • diff)|
          ≤ 2 * ‖b - a‖ * ‖(2 : ℝ) ^ (k + 1) • diff‖ := abs_det2Pts_le _ _
        _ ≤ 2 * ‖b - a‖ * (2 * max L 0) := by gcongr
        _ = 4 * max L 0 * ‖b - a‖ := by ring
    exact Int.cast_le.mp
      (((le_div_iff₀ (abs_pos.mpr hdet)).mpr (by simpa [Int.cast_abs] using hbd)).trans
        (Int.le_ceil _))
  refine Finset.mem_biUnion.mpr ⟨z_b, Finset.mem_Icc.mpr (abs_le.mp hzb_le),
    Finset.mem_image.mpr ⟨z_c, Finset.mem_Icc.mpr (abs_le.mp hzc_le), ?_⟩⟩
  have hhalf : (2 : ℝ) ^ k • diff = (1 / 2 : ℝ) • ((2 : ℝ) ^ (k + 1) • diff) := by
    rw [smul_smul, pow_succ']; ring_nf
  rw [hhalf, hdiff_eq]

private lemma pair_rescaled_stencil_subset (T : FiniteTriangulation) (L : ℝ)
    {t₁ t₂ : Finset R2} (ht₁ : t₁ ∈ T.faces) (ht₂ : t₂ ∈ T.faces) :
    ∃ U : Finset R2, ∃ K : ℕ, ∀ k ≥ K, ∀ n₁ n₂ : R2 → ℕ,
      ∑ u ∈ t₁, n₁ u = 2 ^ (k + 1) → ∑ u ∈ t₂, n₂ u = 2 ^ k →
      dist (∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u)
        (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u) < (2⁻¹ : ℝ) ^ k * L →
      (2 : ℝ) ^ k • ((∑ u ∈ t₂, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u) -
        (∑ u ∈ t₁, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u)) ∈ U := by
  have hcard₁ : t₁.card = 3 := T.card_eq_three t₁ ht₁
  have hcard₂ : t₂.card = 3 := T.card_eq_three t₂ ht₂
  have hle3 : (t₁ ∩ t₂).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hcard₁
  have hcases : (t₁ ∩ t₂).card = 0 ∨ (t₁ ∩ t₂).card = 1 ∨
      (t₁ ∩ t₂).card = 2 ∨ (t₁ ∩ t₂).card = 3 := by omega
  rcases hcases with hc0 | hc1 | hc2 | hc3
  · exact pair_case_zero T L ht₁ ht₂ (Finset.card_eq_zero.mp hc0)
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    exact pair_case_one T L ht₁ ht₂ ha
  · obtain ⟨a, b, hab, hinter⟩ := Finset.card_eq_two.mp hc2
    exact pair_case_two T L ht₁ ht₂ hab hinter
  · have ht12 : t₁ = t₂ :=
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard₁, hc3])).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard₂, hc3]))
    subst ht12
    exact pair_case_three T L ht₁

/-- Uniform $\ell^1$ bound on the $L$-ball subdivision weights on a finite triangulation:
for any `T : FiniteTriangulation`, `W : ℝ → ℝ`, and `L : ℝ`, there exists a uniform constant
`A > 0` bounding `∑ v ∈ lBallStencil ..., |lBallAlpha ...|` across all refinement levels `k` and
all evaluation vertices `vHat ∈ (iterRefine T (k + 1)).vertices`. -/
theorem exists_l1_bound_lBallAlpha (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) :
    ∃ A > 0, ∀ (k : ℕ) (vHat : R2), vHat ∈ (iterRefine T (k + 1)).vertices →
      ∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
        |lBallAlpha (iterRefine T k).vertices W L k vHat v| ≤ A := by
  classical
  let pairs := T.faces ×ˢ T.faces
  have hpair_ex : ∀ p : Finset R2 × Finset R2, p ∈ pairs →
      ∃ U : Finset R2, ∃ K : ℕ, ∀ k ≥ K, ∀ n₁ n₂ : R2 → ℕ,
        ∑ u ∈ p.1, n₁ u = 2 ^ (k + 1) → ∑ u ∈ p.2, n₂ u = 2 ^ k →
        dist (∑ u ∈ p.2, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u)
          (∑ u ∈ p.1, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u) < (2⁻¹ : ℝ) ^ k * L →
        (2 : ℝ) ^ k • ((∑ u ∈ p.2, ((n₂ u : ℝ) / (2 : ℝ) ^ k) • u) -
          (∑ u ∈ p.1, ((n₁ u : ℝ) / (2 : ℝ) ^ (k + 1)) • u)) ∈ U := by
    intro p hp; rw [Finset.mem_product] at hp
    exact pair_rescaled_stencil_subset T L hp.1 hp.2
  choose U_p K_p hUK using fun p : { p : Finset R2 × Finset R2 // p ∈ pairs } ↦
    hpair_ex p.1 p.2
  let K₀ : ℕ := pairs.attach.sup K_p
  let U_ge : Finset R2 := pairs.attach.biUnion U_p
  let U_lt : Finset R2 := (Finset.range K₀).biUnion fun k ↦
    (iterRefine T (k + 1)).vertices.biUnion fun vHat ↦
      (lBallStencil (iterRefine T k).vertices L k vHat).image fun v ↦ (2 : ℝ) ^ k • (v - vHat)
  let U : Finset R2 := U_ge ∪ U_lt
  let w₀ : R2 → ℝ := fun y ↦ W (‖y‖ / L)
  let A : ℝ := U.powerset.sup' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset U)⟩
    (fun R ↦ ∑ y ∈ R, |wlsAlpha R id w₀ y|) + 1
  have hA_pos : 0 < A := by
    have hge0 : 0 ≤ U.powerset.sup' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset U)⟩
        (fun R ↦ ∑ y ∈ R, |wlsAlpha R id w₀ y|) := by
      have := Finset.le_sup' (fun R ↦ ∑ y ∈ R, |wlsAlpha R id w₀ y|)
        (Finset.mem_powerset.mpr (Finset.empty_subset U) : ∅ ∈ U.powerset)
      simpa using this
    linarith
  refine ⟨A, hA_pos, fun k vHat hvHat ↦ ?_⟩
  let S := lBallStencil (iterRefine T k).vertices L k vHat
  let φ : R2 → R2 := fun u ↦ (2 : ℝ) ^ k • (u - vHat)
  have hφ_inj : Function.Injective φ := fun u₁ u₂ h ↦ by
    have hsub : u₁ - vHat = u₂ - vHat := smul_right_injective R2 (pow_ne_zero k (by norm_num)) h
    exact sub_left_inj.mp hsub
  have hS_sub : S.image φ ⊆ U := by
    intro y hy
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hy
    by_cases hk : k < K₀
    · refine Finset.mem_union_right _ ?_
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
        Finset.mem_biUnion.mpr ⟨vHat, hvHat, Finset.mem_image_of_mem _ hvS⟩⟩
    · refine Finset.mem_union_left _ ?_
      obtain ⟨hv_vert, hv_dist⟩ := (mem_lBallStencil_iff _ L k vHat v).mp hvS
      obtain ⟨t₁, ht₁, n₁, hn₁_sum, hn₁_val, _⟩ :=
        exists_face_barycentric_of_mem_iterRefine T (k + 1) hvHat
      obtain ⟨t₂, ht₂, n₂, hn₂_sum, hn₂_val, _⟩ :=
        exists_face_barycentric_of_mem_iterRefine T k hv_vert
      have hp_mem : (t₁, t₂) ∈ pairs := Finset.mem_product.mpr ⟨ht₁, ht₂⟩
      let p : { p : Finset R2 × Finset R2 // p ∈ pairs } := ⟨(t₁, t₂), hp_mem⟩
      have hk_ge : K_p p ≤ k :=
        (Finset.le_sup (Finset.mem_attach pairs p)).trans (not_lt.mp hk)
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_attach pairs p, ?_⟩
      have hmem := hUK p k hk_ge n₁ n₂ hn₁_sum hn₂_sum (by rw [← hn₁_val, ← hn₂_val]; exact hv_dist)
      simpa [φ, hn₁_val, hn₂_val] using hmem
  have hsum_eq : ∑ v ∈ S, |lBallAlpha (iterRefine T k).vertices W L k vHat v| =
      ∑ y ∈ S.image φ, |wlsAlpha (S.image φ) id w₀ y| := by
    rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ hφ_inj h)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    congr 1
    rw [lBallAlpha_def]
    have hcomp_v : (id ∘ φ) = fun u ↦ (2 : ℝ) ^ k • (u - vHat) := rfl
    have hcomp_w : (w₀ ∘ φ) = lBallWeight W L k vHat := funext fun u ↦ by
      dsimp [w₀, φ]
      rw [lBallWeight_def, norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm, inv_pow]
      congr 1
      field_simp
    rw [wlsAlpha_image S φ hφ_inj id w₀ v, hcomp_v, hcomp_w,
      wlsAlpha_homog_scale S (fun u ↦ u - vHat) (lBallWeight W L k vHat)
        (pow_ne_zero k (by norm_num)) v]
  rw [hsum_eq]
  have hmem_pow : S.image φ ∈ U.powerset := Finset.mem_powerset.mpr hS_sub
  exact (Finset.le_sup' (fun R ↦ ∑ y ∈ R, |wlsAlpha R id w₀ y|) hmem_pow).trans (by linarith)

/-! ### Section 3: Second-Order Step Approximation and Approximation Order -/

/-- One-step quadratic approximation error on a finite triangulation: for `T.meshDiam < L`,
`W` positive on `[0, 1)`, and `F : R2 → ℝ` of class $C^2$ with bounded second derivative,
there exists `C > 0` such that for all `h > 0`, `k : ℕ`, and
`vHat ∈ (iterRefine T (k + 1)).vertices`,
the scaled one-step discrepancy at `h • vHat` is bounded by `C * ((2⁻¹) ^ k * h) ^ 2`. -/
theorem step_approximation_finite (T : FiniteTriangulation) {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    {F : R2 → ℝ} (hF : ContDiff ℝ 2 F) (hM : ∃ M₂ : ℝ, ∀ x : R2, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M₂) :
    ∃ C > 0, ∀ (h : ℝ) (hh : 0 < h) (k : ℕ) (vHat : R2),
      vHat ∈ (iterRefine T (k + 1)).vertices →
      |subdivStep (scaleTriangulation h hh T) W (h * L) k F (h • vHat) - F (h • vHat)| ≤
        C * ((2⁻¹ : ℝ) ^ k * h) ^ 2 := by
  obtain ⟨M₂, hM₂⟩ := hM
  obtain ⟨A, hA_pos, hA_bd⟩ := exists_l1_bound_lBallAlpha T W L
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  let C : ℝ := max (A * M₂ * L ^ 2) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine ⟨C, hC_pos, fun h hh k vHat hvHat ↦ ?_⟩
  rw [subdivStep_scale_invariant]
  let x₀ : R2 := h • vHat
  let df := fderiv ℝ F x₀
  let p_h : Fin 3 → ℝ := ![F x₀ - df x₀, h * df (mkR2 1 0), h * df (mkR2 0 1)]
  have hp_eval : ∀ u : R2, affinePolyEval p_h u = F x₀ + df (h • u - x₀) := fun u ↦ by
    have hbasis : u = u 0 • mkR2 1 0 + u 1 • mkR2 0 1 := by
      ext i; fin_cases i <;> simp
    have hlin : df (h • u) = u 0 * (h * df (mkR2 1 0)) + u 1 * (h * df (mkR2 0 1)) := by
      conv_lhs => rw [hbasis, smul_add, smul_smul, smul_smul, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]; ring
    rw [map_sub, hlin, affinePolyEval_def]
    simp only [p_h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hp_reprod : subdivStep T W L k (affinePolyEval p_h) vHat = F (h • vHat) := by
    rw [subdivStep_affine_reproduction hL hW p_h k (fun _ _ ↦ rfl) hvHat, hp_eval vHat]
    simp [x₀]
  have hdiff : subdivStep T W L k (fun u ↦ F (h • u)) vHat - F (h • vHat) =
      ∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
        lBallAlpha (iterRefine T k).vertices W L k vHat v *
          (F (h • v) - (F x₀ + df (h • v - x₀))) := by
    conv_lhs => rhs; rw [← hp_reprod]
    rw [subdivStep_def, subdivStep_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hp_eval v]; ring
  rw [hdiff]
  calc
    |∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
        lBallAlpha (iterRefine T k).vertices W L k vHat v *
          (F (h • v) - (F x₀ + df (h • v - x₀)))|
      ≤ ∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
          |lBallAlpha (iterRefine T k).vertices W L k vHat v| *
            |F (h • v) - (F x₀ + df (h • v - x₀))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
        rw [abs_mul]
    _ ≤ ∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
          |lBallAlpha (iterRefine T k).vertices W L k vHat v| *
            (M₂ * L ^ 2 * ((2⁻¹ : ℝ) ^ k * h) ^ 2) := by
        refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hbd := contDiff_two_quadratic_bound hF hM₂ x₀ (h • v)
        have hdist : ‖h • v - x₀‖ ≤ L * ((2⁻¹ : ℝ) ^ k * h) := by
          dsimp [x₀]
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh.le, ← dist_eq_norm]
          have hv_lt := ((mem_lBallStencil_iff _ L k vHat v).mp hv).2
          calc h * dist v vHat ≤ h * ((2⁻¹ : ℝ) ^ k * L) := mul_le_mul_of_nonneg_left hv_lt.le hh.le
            _ = L * ((2⁻¹ : ℝ) ^ k * h) := by ring
        have hsq : ‖h • v - x₀‖ ^ 2 ≤ (L * ((2⁻¹ : ℝ) ^ k * h)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
        calc |F (h • v) - (F x₀ + df (h • v - x₀))| ≤ M₂ * ‖h • v - x₀‖ ^ 2 := hbd
          _ ≤ M₂ * (L * ((2⁻¹ : ℝ) ^ k * h)) ^ 2 := mul_le_mul_of_nonneg_left hsq hM₂0
          _ = M₂ * L ^ 2 * ((2⁻¹ : ℝ) ^ k * h) ^ 2 := by ring
    _ = (∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
          |lBallAlpha (iterRefine T k).vertices W L k vHat v|) *
          (M₂ * L ^ 2 * ((2⁻¹ : ℝ) ^ k * h) ^ 2) := by rw [← Finset.sum_mul]
    _ ≤ A * (M₂ * L ^ 2 * ((2⁻¹ : ℝ) ^ k * h) ^ 2) :=
        mul_le_mul_of_nonneg_right (hA_bd k vHat hvHat) (by positivity)
    _ ≤ C * ((2⁻¹ : ℝ) ^ k * h) ^ 2 := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        calc A * (M₂ * L ^ 2) = A * M₂ * L ^ 2 := by ring
          _ ≤ C := le_max_left _ 1

/-- Reproduction of affine-linear maps by `uniformSubdivStep`: for `G.diam < L` and `W > 0`
on `[0, 1)`, `uniformSubdivStep G W L k (fun j ↦ c + f (h • G.vertex k j)) l =
c + f (h • G.vertex (k + 1) l)` for every constant `c`, continuous linear functional
`f : R2 →L[ℝ] ℝ`, and scale `h : ℝ`. -/
theorem uniformSubdivStep_affine_reproduction (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ}
    (hL : G.diam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    (c : ℝ) (f : R2 →L[ℝ] ℝ) (h : ℝ) (k : ℕ) (l : ℤ × ℤ) :
    uniformSubdivStep G W L k (fun j ↦ c + f (h • G.vertex k j)) l =
      c + f (h • G.vertex (k + 1) l) := by
  have hL_pos : 0 < L := lt_trans G.diam_pos hL
  have hmom : ∑ i ∈ uniformStencil G L k l,
      uniformAlpha G W L k l i • (G.vertex k i - G.vertex (k + 1) l) = 0 := by
    let D := ∑ j ∈ uniformStencil G L k l, uniformWeight G W L k l j
    have hD_pos : 0 < D := by
      refine Finset.sum_pos (fun j hj ↦ uniformWeight_pos_of_mem G hL_pos hW hj) ?_
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have h1 := sum_uniformAlpha_eq_one G hL hW k l
      rw [hem, Finset.sum_empty] at h1
      norm_num at h1
    have hdiv : ∑ i ∈ uniformStencil G L k l,
        uniformAlpha G W L k l i • (G.vertex k i - G.vertex (k + 1) l) =
        D⁻¹ • ∑ i ∈ uniformStencil G L k l,
          uniformWeight G W L k l i • (G.vertex k i - G.vertex (k + 1) l) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [uniformAlpha_eq_weight_div_sum G hL hW k l i, div_eq_inv_mul, smul_smul]
    rw [hdiv, sum_uniformWeight_smul_sub_eq_zero G W L k l, smul_zero]
  have hmom_h : ∑ i ∈ uniformStencil G L k l,
      uniformAlpha G W L k l i • (h • G.vertex k i - h • G.vertex (k + 1) l) = 0 := by
    have hcongr : ∑ i ∈ uniformStencil G L k l,
        uniformAlpha G W L k l i • (h • G.vertex k i - h • G.vertex (k + 1) l) =
        h • ∑ i ∈ uniformStencil G L k l,
          uniformAlpha G W L k l i • (G.vertex k i - G.vertex (k + 1) l) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_sub, smul_comm]
    rw [hcongr, hmom, smul_zero]
  rw [uniformSubdivStep_def]
  have hlin : f (∑ i ∈ uniformStencil G L k l,
      uniformAlpha G W L k l i • (h • G.vertex k i - h • G.vertex (k + 1) l)) =
      ∑ i ∈ uniformStencil G L k l,
        uniformAlpha G W L k l i * (f (h • G.vertex k i) - f (h • G.vertex (k + 1) l)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_sub, smul_eq_mul]
  rw [hmom_h, map_zero] at hlin
  have hsum : ∑ i ∈ uniformStencil G L k l,
      uniformAlpha G W L k l i * (c + f (h • G.vertex k i)) =
      (∑ i ∈ uniformStencil G L k l, uniformAlpha G W L k l i) * (c + f (h • G.vertex (k + 1) l)) +
        ∑ i ∈ uniformStencil G L k l,
          uniformAlpha G W L k l i * (f (h • G.vertex k i) - f (h • G.vertex (k + 1) l)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, sum_uniformAlpha_eq_one G hL hW k l, ← hlin, add_zero, one_mul]

/-- One-step quadratic approximation error on a uniform grid: for `G.diam < L`, `W` positive
on `[0, 1)`, and `F : R2 → ℝ` of class $C^2$ with bounded second derivative, there exists `C > 0`
such that for all `h > 0`, `k : ℕ`, and `l : ℤ × ℤ`,
`|uniformSubdivStep G W L k (fun j ↦ F (h • G.vertex k j)) l - F (h • G.vertex (k + 1) l)| ≤
C * ((2⁻¹) ^ k * h) ^ 2`. -/
theorem step_approximation_uniform (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ}
    (hL : G.diam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    {F : R2 → ℝ} (hF : ContDiff ℝ 2 F) (hM : ∃ M₂ : ℝ, ∀ x : R2, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M₂) :
    ∃ C > 0, ∀ (h : ℝ), 0 < h → ∀ (k : ℕ) (l : ℤ × ℤ),
      |uniformSubdivStep G W L k (fun j ↦ F (h • G.vertex k j)) l -
        F (h • G.vertex (k + 1) l)| ≤ C * ((2⁻¹ : ℝ) ^ k * h) ^ 2 := by
  obtain ⟨M₂, hM₂⟩ := hM
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  let C : ℝ := max (M₂ * L ^ 2) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine ⟨C, hC_pos, fun h hh k l ↦ ?_⟩
  let x₀ : R2 := h • G.vertex (k + 1) l
  let df := fderiv ℝ F x₀
  have hreprod := uniformSubdivStep_affine_reproduction G hL hW (F x₀ - df x₀) df h k l
  have hreprod' : uniformSubdivStep G W L k (fun j ↦ F x₀ + df (h • G.vertex k j - x₀)) l =
      F x₀ := by
    have h1 : (fun j ↦ F x₀ + df (h • G.vertex k j - x₀)) =
        fun j ↦ (F x₀ - df x₀) + df (h • G.vertex k j) := by
      ext j; rw [map_sub]; ring
    rw [h1, hreprod]
    dsimp [x₀]; ring
  rw [← hreprod', uniformSubdivStep_def, uniformSubdivStep_def, ← Finset.sum_sub_distrib]
  have hrewrite :
      ∑ i ∈ uniformStencil G L k l,
        (uniformAlpha G W L k l i * F (h • G.vertex k i) -
          uniformAlpha G W L k l i * (F x₀ + df (h • G.vertex k i - x₀))) =
      ∑ i ∈ uniformStencil G L k l, uniformAlpha G W L k l i *
        (F (h • G.vertex k i) - (F x₀ + df (h • G.vertex k i - x₀))) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrewrite]
  calc
    |∑ i ∈ uniformStencil G L k l, uniformAlpha G W L k l i *
        (F (h • G.vertex k i) - (F x₀ + df (h • G.vertex k i - x₀)))|
      ≤ ∑ i ∈ uniformStencil G L k l, uniformAlpha G W L k l i *
          |F (h • G.vertex k i) - (F x₀ + df (h • G.vertex k i - x₀))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul, abs_of_pos (uniformAlpha_pos G hL hW hi)]
    _ ≤ ∑ i ∈ uniformStencil G L k l, uniformAlpha G W L k l i *
          (M₂ * L ^ 2 * ((2⁻¹ : ℝ) ^ k * h) ^ 2) := by
        refine Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left ?_ (uniformAlpha_pos G hL hW hi).le
        have hbd := contDiff_two_quadratic_bound hF hM₂ x₀ (h • G.vertex k i)
        have hdist : ‖h • G.vertex k i - x₀‖ ≤ L * ((2⁻¹ : ℝ) ^ k * h) := by
          dsimp [x₀]
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh.le, ← dist_eq_norm]
          have hi_lt := (mem_uniformStencil_iff G L k l i).mp hi
          calc h * dist (G.vertex k i) (G.vertex (k + 1) l)
              ≤ h * ((2⁻¹ : ℝ) ^ k * L) := mul_le_mul_of_nonneg_left hi_lt.le hh.le
            _ = L * ((2⁻¹ : ℝ) ^ k * h) := by ring
        calc |F (h • G.vertex k i) - (F x₀ + df (h • G.vertex k i - x₀))|
            ≤ M₂ * ‖h • G.vertex k i - x₀‖ ^ 2 := hbd
          _ ≤ M₂ * (L * ((2⁻¹ : ℝ) ^ k * h)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) hM₂0
          _ = M₂ * L ^ 2 * ((2⁻¹ : ℝ) ^ k * h) ^ 2 := by ring
    _ = M₂ * L ^ 2 * ((2⁻¹ : ℝ) ^ k * h) ^ 2 := by
        rw [← Finset.sum_mul, sum_uniformAlpha_eq_one G hL hW k l, one_mul]
    _ ≤ C * ((2⁻¹ : ℝ) ^ k * h) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ 1) (sq_nonneg _)

private lemma subdivIter_congr_vertices (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) :
    ∀ (k : ℕ) {z₁ z₂ : R2 → ℝ}, (∀ v ∈ T.vertices, z₁ v = z₂ v) →
      ∀ v ∈ (iterRefine T k).vertices, subdivIter T W L k z₁ v = subdivIter T W L k z₂ v
  | 0, _, _, hagree, v, hv => hagree v hv
  | k + 1, z₁, z₂, hagree, vHat, _ => by
    rw [subdivIter_succ, subdivIter_succ, subdivStep_def, subdivStep_def]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [subdivIter_congr_vertices T W L k hagree v ((mem_lBallStencil_iff _ L k vHat v).mp hv).1]

private lemma subdivIter_add (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) :
    ∀ (k : ℕ) (z₁ z₂ : R2 → ℝ) (v : R2),
      subdivIter T W L k (fun u ↦ z₁ u + z₂ u) v =
        subdivIter T W L k z₁ v + subdivIter T W L k z₂ v
  | 0, _, _, _ => rfl
  | k + 1, z₁, z₂, v => by
    have hfun : subdivIter T W L k (fun u ↦ z₁ u + z₂ u) =
        fun u ↦ subdivIter T W L k z₁ u + subdivIter T W L k z₂ u :=
      funext (subdivIter_add T W L k z₁ z₂)
    rw [subdivIter_succ, subdivIter_succ, subdivIter_succ, hfun, subdivStep_def, subdivStep_def,
      subdivStep_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma subdivIter_smul (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) :
    ∀ (k : ℕ) (c : ℝ) (z : R2 → ℝ) (v : R2),
      subdivIter T W L k (fun u ↦ c * z u) v = c * subdivIter T W L k z v
  | 0, _, _, _ => rfl
  | k + 1, c, z, v => by
    have hfun : subdivIter T W L k (fun u ↦ c * z u) = fun u ↦ c * subdivIter T W L k z u :=
      funext (subdivIter_smul T W L k c z)
    rw [subdivIter_succ, subdivIter_succ, hfun, subdivStep_def, subdivStep_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma subdivIter_sum {ι : Type*} (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ)
    (s : Finset ι) (z : ι → R2 → ℝ) :
    ∀ (k : ℕ) (v : R2),
      subdivIter T W L k (fun u ↦ ∑ i ∈ s, z i u) v =
        ∑ i ∈ s, subdivIter T W L k (z i) v := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k v; simp only [Finset.sum_empty]
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      have hfun : subdivIter T W L k (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext ih
      rw [subdivIter_succ, subdivStep_def, hfun]; simp
  | insert a s ha ih =>
    intro k v
    have hfun : (fun u ↦ ∑ i ∈ insert a s, z i u) = fun u ↦ z a u + ∑ i ∈ s, z i u := by
      ext u; rw [Finset.sum_insert ha]
    rw [hfun, subdivIter_add, ih, Finset.sum_insert ha]

/-- Uniform operator boundedness from level-0 convergence on a finite triangulation:
if `subdivIter T W L k z0` converges uniformly on `(iterRefine T k).vertices` to a continuous
function for every initial datum `z0`, then there exists `D ≥ 1` such that for all `z0`, all
`k : ℕ`, and all `v ∈ (iterRefine T k).vertices`,
`|subdivIter T W L k z0 v| ≤ D * T.vertices.sup' ... (fun u ↦ |z0 u|)`. -/
theorem exists_uniform_sup_bound_of_converges (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ)
    (hconv : ∀ z0 : R2 → ℝ, ∃ F_lim : R2 → ℝ, Continuous F_lim ∧
      ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ v ∈ (iterRefine T k).vertices,
        |subdivIter T W L k z0 v - F_lim v| < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (z0 : R2 → ℝ) (k : ℕ) (v : R2),
      v ∈ (iterRefine T k).vertices →
      |subdivIter T W L k z0 v| ≤
        D * T.vertices.sup' (iterRefine_vertices_nonempty T 0) (fun u ↦ |z0 u|) := by
  classical
  let δ : R2 → R2 → ℝ := fun u x ↦ if x = u then 1 else 0
  let C_hull : Set R2 := convexHull ℝ (T.vertices : Set R2)
  have hC_cp : IsCompact C_hull := (T.vertices.finite_toSet).isCompact_convexHull ℝ
  have hbasis_bd : ∀ u ∈ T.vertices,
      ∃ B ≥ 0, ∀ (k : ℕ) (v : R2), v ∈ (iterRefine T k).vertices →
        |subdivIter T W L k (δ u) v| ≤ B := by
    intro u _
    obtain ⟨Fu, hFu_cont, hFu_conv⟩ := hconv (δ u)
    obtain ⟨K, hK⟩ := hFu_conv 1 zero_lt_one
    obtain ⟨MF, hMF⟩ := (hC_cp.image (continuous_abs.comp hFu_cont)).bddAbove
    let g_lt : ℕ → ℝ := fun k ↦
      (iterRefine T k).vertices.sup' (iterRefine_vertices_nonempty T k)
        (fun v ↦ |subdivIter T W L k (δ u) v|)
    let B_lt : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩ g_lt
    let B : ℝ := max (max MF 0 + 1) B_lt
    refine ⟨B, le_trans (by positivity) (le_max_left _ _), fun k v hv ↦ ?_⟩
    by_cases hk : k < K
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : |subdivIter T W L k (δ u) v| ≤ g_lt k :=
        Finset.le_sup' (fun w ↦ |subdivIter T W L k (δ u) w|) hv
      exact h1.trans (Finset.le_sup' g_lt (Finset.mem_range.mpr (hk.trans (Nat.lt_succ_self K))))
    · have hFu_v : |Fu v| ≤ MF := hMF ⟨v, iterRefine_vertices_subset_convexHull T k hv, rfl⟩
      have hstep := hK k (not_lt.mp hk) v hv
      have habs : |subdivIter T W L k (δ u) v| ≤ |Fu v| + 1 := by
        have := abs_sub_abs_le_abs_sub (subdivIter T W L k (δ u) v) (Fu v)
        linarith
      calc |subdivIter T W L k (δ u) v| ≤ |Fu v| + 1 := habs
        _ ≤ max MF 0 + 1 := by gcongr; exact hFu_v.trans (le_max_left MF 0)
        _ ≤ B := le_max_left _ _
  choose B _hB0 hB_bd using fun u : { u : R2 // u ∈ T.vertices } ↦ hbasis_bd u.1 u.2
  let D : ℝ := max (∑ u ∈ T.vertices.attach, B u) 1
  refine ⟨D, le_max_right _ 1, fun z0 k v hv ↦ ?_⟩
  let z0' : R2 → ℝ := fun x ↦ ∑ u ∈ T.vertices.attach, z0 u.1 * δ u.1 x
  have hagree : ∀ x ∈ T.vertices, z0 x = z0' x := fun x hx ↦ by
    dsimp [z0', δ]
    rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · rintro ⟨w, hw⟩ _ hne; simp [show x ≠ w from fun h ↦ hne (Subtype.ext h.symm)]
    · intro hnot; exact absurd (Finset.mem_attach T.vertices ⟨x, hx⟩) hnot
  have heval : subdivIter T W L k z0 v =
      ∑ u ∈ T.vertices.attach, z0 u.1 * subdivIter T W L k (δ u.1) v := by
    rw [subdivIter_congr_vertices T W L k hagree v hv]
    dsimp [z0']; rw [subdivIter_sum]
    exact Finset.sum_congr rfl fun u _ ↦ subdivIter_smul T W L k (z0 u.1) (δ u.1) v
  rw [heval]
  let M := T.vertices.sup' (iterRefine_vertices_nonempty T 0) (fun u ↦ |z0 u|)
  have hM0 : 0 ≤ M := by
    obtain ⟨w, hw⟩ := iterRefine_vertices_nonempty T 0
    exact le_trans (abs_nonneg (z0 w)) (Finset.le_sup' (fun x ↦ |z0 x|) hw)
  calc
    |∑ u ∈ T.vertices.attach, z0 u.1 * subdivIter T W L k (δ u.1) v|
      ≤ ∑ u ∈ T.vertices.attach, |z0 u.1| * |subdivIter T W L k (δ u.1) v| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
        rw [abs_mul]
    _ ≤ ∑ u ∈ T.vertices.attach, M * B u :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul (Finset.le_sup' (fun w ↦ |z0 w|) u.2)
          (hB_bd u k v hv) (abs_nonneg _) hM0
    _ = (∑ u ∈ T.vertices.attach, B u) * M := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ D * M := mul_le_mul_of_nonneg_right (le_max_left _ 1) hM0

/-- Second-order approximation on a finite triangulation: if `T.meshDiam < L`, `W` is positive
on `[0, 1)`, the scheme converges uniformly for every initial datum on `T`, and `F : R2 → ℝ` is
of class $C^2$ with bounded second derivative, then there exists `C₁ > 0` such that for all `h > 0`,
`k : ℕ`, and `v ∈ (iterRefine T (k + 1)).vertices`,
`|subdivIter (scaleTriangulation h hh T) W (h * L) (k + 1) F (h • v) - F (h • v)| ≤ C₁ * h ^ 2`. -/
theorem approximation_order_finite (T : FiniteTriangulation) {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    (hconv : ∀ z0 : R2 → ℝ, ∃ F_lim : R2 → ℝ, Continuous F_lim ∧
      ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ v ∈ (iterRefine T k).vertices,
        |subdivIter T W L k z0 v - F_lim v| < ε)
    {F : R2 → ℝ} (hF : ContDiff ℝ 2 F) (hM : ∃ M₂ : ℝ, ∀ x : R2, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M₂) :
    ∃ C₁ > 0, ∀ (h : ℝ) (hh : 0 < h) (k : ℕ) (v : R2),
      v ∈ (iterRefine T (k + 1)).vertices →
      |subdivIter (scaleTriangulation h hh T) W (h * L) (k + 1) F (h • v) - F (h • v)| ≤
        C₁ * h ^ 2 := by
  obtain ⟨M₂, hM₂⟩ := hM
  obtain ⟨D, hD1, hD_bd⟩ := exists_uniform_sup_bound_of_converges T W L hconv
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  let R₀ : ℝ := T.vertices.sup' (iterRefine_vertices_nonempty T 0) (fun u ↦ ‖u‖)
  have hnorm_hull : ∀ {x : R2}, x ∈ convexHull ℝ (T.vertices : Set R2) → ‖x‖ ≤ R₀ := by
    intro x hx; rw [Finset.mem_convexHull'] at hx; obtain ⟨w, hw0, hw1, rfl⟩ := hx
    calc ‖∑ u ∈ T.vertices, w u • u‖ ≤ ∑ u ∈ T.vertices, ‖w u • u‖ := norm_sum_le _ _
      _ = ∑ u ∈ T.vertices, w u * ‖u‖ := Finset.sum_congr rfl fun u hu ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hw0 u hu)]
      _ ≤ ∑ u ∈ T.vertices, w u * R₀ := Finset.sum_le_sum fun u hu ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun z ↦ ‖z‖) hu) (hw0 u hu)
      _ = R₀ := by rw [← Finset.sum_mul, hw1, one_mul]
  let C₁ : ℝ := max ((D + 1) * (M₂ * R₀ ^ 2)) 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine ⟨C₁, hC₁_pos, fun h hh k v hv ↦ ?_⟩
  rw [subdivIter_scale_invariant]
  let df := fderiv ℝ F 0
  let p_h : Fin 3 → ℝ := ![F 0, h * df (mkR2 1 0), h * df (mkR2 0 1)]
  let r_h : R2 → ℝ := fun u ↦ F (h • u) - affinePolyEval p_h u
  have hp_eval : ∀ u : R2, affinePolyEval p_h u = F 0 + df (h • u - 0) := fun u ↦ by
    have hbasis : u = u 0 • mkR2 1 0 + u 1 • mkR2 0 1 := by ext i; fin_cases i <;> simp
    have hlin : df (h • u) = u 0 * (h * df (mkR2 1 0)) + u 1 * (h * df (mkR2 0 1)) := by
      conv_lhs => rw [hbasis, smul_add, smul_smul, smul_smul, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]; ring
    rw [sub_zero, hlin, affinePolyEval_def]
    simp only [p_h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hF_split : (fun u ↦ F (h • u)) = fun u ↦ affinePolyEval p_h u + r_h u := by
    ext u; dsimp [r_h]; ring
  have hreprod : subdivIter T W L (k + 1) (affinePolyEval p_h) v = affinePolyEval p_h v :=
    subdivIter_affine_reproduction hL hW p_h (k + 1) hv
  have hdiff : subdivIter T W L (k + 1) (fun u ↦ F (h • u)) v - F (h • v) =
      subdivIter T W L (k + 1) r_h v - r_h v := by
    rw [hF_split, subdivIter_add, hreprod]; dsimp [r_h]; ring
  have hr_bd : ∀ {u : R2}, ‖u‖ ≤ R₀ → |r_h u| ≤ M₂ * R₀ ^ 2 * h ^ 2 := fun {u} hu ↦ by
    dsimp [r_h]; rw [hp_eval u]
    have hbd := contDiff_two_quadratic_bound hF hM₂ 0 (h • u)
    rw [sub_zero, norm_smul, Real.norm_of_nonneg hh.le] at hbd
    have hsq : (h * ‖u‖) ^ 2 ≤ (h * R₀) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hu hh.le) 2
    calc |F (h • u) - (F 0 + df (h • u - 0))| ≤ M₂ * (h * ‖u‖) ^ 2 := by simpa [sub_zero] using hbd
      _ ≤ M₂ * (h * R₀) ^ 2 := mul_le_mul_of_nonneg_left hsq hM₂0
      _ = M₂ * R₀ ^ 2 * h ^ 2 := by ring
  have hsup_le : T.vertices.sup' (iterRefine_vertices_nonempty T 0) (fun u ↦ |r_h u|) ≤
      M₂ * R₀ ^ 2 * h ^ 2 :=
    Finset.sup'_le _ _ fun u hu ↦ hr_bd (Finset.le_sup' (fun z ↦ ‖z‖) hu)
  have hr_v : |r_h v| ≤ M₂ * R₀ ^ 2 * h ^ 2 :=
    hr_bd (hnorm_hull (iterRefine_vertices_subset_convexHull T (k + 1) hv))
  have hiter_r : |subdivIter T W L (k + 1) r_h v| ≤ D * (M₂ * R₀ ^ 2 * h ^ 2) :=
    (hD_bd r_h (k + 1) v hv).trans (mul_le_mul_of_nonneg_left hsup_le (by linarith))
  rw [hdiff]
  calc |subdivIter T W L (k + 1) r_h v - r_h v|
        ≤ |subdivIter T W L (k + 1) r_h v| + |r_h v| := abs_sub _ _
    _ ≤ D * (M₂ * R₀ ^ 2 * h ^ 2) + M₂ * R₀ ^ 2 * h ^ 2 := add_le_add hiter_r hr_v
    _ = (D + 1) * (M₂ * R₀ ^ 2) * h ^ 2 := by ring
    _ ≤ C₁ * h ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ 1) (sq_nonneg _)

/-- Iterated uniform subdivision operator starting at level `a` and applying `n` steps. -/
noncomputable def uniformSubdivIterFrom (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) (a : ℕ) :
    ℕ → (ℤ × ℤ → ℝ) → (ℤ × ℤ → ℝ)
  | 0, z => z
  | n + 1, z => uniformSubdivStep G W L (a + n) (uniformSubdivIterFrom G W L a n z)

private lemma uniformSubdivIterFrom_zero_start (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ)
    (n : ℕ) (z : ℤ × ℤ → ℝ) :
    uniformSubdivIterFrom G W L 0 n z = uniformSubdivIter G W L n z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [uniformSubdivIterFrom, zero_add, ih, uniformSubdivIter_succ]

private lemma uniformSubdivIterFrom_succ_start (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ)
    (a n : ℕ) (z : ℤ × ℤ → ℝ) :
    uniformSubdivIterFrom G W L a (n + 1) z =
      uniformSubdivIterFrom G W L (a + 1) n (uniformSubdivStep G W L a z) := by
  induction n with
  | zero => simp [uniformSubdivIterFrom]
  | succ n ih =>
    simp only [uniformSubdivIterFrom] at ih ⊢; rw [ih, add_assoc, add_comm 1 n, ← add_assoc]

private lemma uniformSubdivIterFrom_sub (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ)
    (a n : ℕ) (z₁ z₂ : ℤ × ℤ → ℝ) (l : ℤ × ℤ) :
    uniformSubdivIterFrom G W L a n (fun j ↦ z₁ j - z₂ j) l =
      uniformSubdivIterFrom G W L a n z₁ l - uniformSubdivIterFrom G W L a n z₂ l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have hfun : uniformSubdivIterFrom G W L a n (fun j ↦ z₁ j - z₂ j) =
        fun j ↦ uniformSubdivIterFrom G W L a n z₁ j - uniformSubdivIterFrom G W L a n z₂ j :=
      funext ih
    simp only [uniformSubdivIterFrom, hfun, uniformSubdivStep_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma uniformSubdivIterFrom_abs_le (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ}
    (hL : G.diam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    (a n : ℕ) {z : ℤ × ℤ → ℝ} {B : ℝ} (hz : ∀ j, |z j| ≤ B) (l : ℤ × ℤ) :
    |uniformSubdivIterFrom G W L a n z l| ≤ B := by
  induction n generalizing l with
  | zero => exact hz l
  | succ n ih =>
    simp only [uniformSubdivIterFrom, uniformSubdivStep_def]
    calc
      |∑ i ∈ uniformStencil G L (a + n) l,
          uniformAlpha G W L (a + n) l i * uniformSubdivIterFrom G W L a n z i|
        ≤ ∑ i ∈ uniformStencil G L (a + n) l, uniformAlpha G W L (a + n) l i * B := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          rw [abs_mul, abs_of_pos (uniformAlpha_pos G hL hW hi)]
          exact mul_le_mul_of_nonneg_left (ih i) (uniformAlpha_pos G hL hW hi).le
      _ = B := by rw [← Finset.sum_mul, sum_uniformAlpha_eq_one G hL hW (a + n) l, one_mul]

/-- Second-order approximation on a uniform grid: if `G.diam < L`, `W` is positive on `[0, 1)`,
and `F : R2 → ℝ` is of class $C^2$ with bounded second derivative, then there exists `C₁ > 0` such
that for all `h > 0`, `k : ℕ`, and `l : ℤ × ℤ`,
`|uniformSubdivIter G W L (k + 1) (fun j ↦ F (h • G.vertex 0 j)) l - F (h • G.vertex (k + 1) l)| ≤
C₁ * h ^ 2`. -/
theorem approximation_order_uniform (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ}
    (hL : G.diam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    {F : R2 → ℝ} (hF : ContDiff ℝ 2 F) (hM : ∃ M₂ : ℝ, ∀ x : R2, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M₂) :
    ∃ C₁ > 0, ∀ (h : ℝ), 0 < h → ∀ (k : ℕ) (l : ℤ × ℤ),
      |uniformSubdivIter G W L (k + 1) (fun j ↦ F (h • G.vertex 0 j)) l -
        F (h • G.vertex (k + 1) l)| ≤ C₁ * h ^ 2 := by
  obtain ⟨C, hC_pos, hstep⟩ := step_approximation_uniform G hL hW hF hM
  have htele : ∀ (h : ℝ), 0 < h → ∀ (n a : ℕ) (l : ℤ × ℤ),
      |uniformSubdivIterFrom G W L a n (fun j ↦ F (h • G.vertex a j)) l -
        F (h • G.vertex (a + n) l)| ≤
        C * h ^ 2 * ∑ m ∈ Finset.range n, (4⁻¹ : ℝ) ^ (a + m) := by
    intro h hh n; induction n with
    | zero => intro a l; simp [uniformSubdivIterFrom]
    | succ n ih =>
      intro a l; rw [uniformSubdivIterFrom_succ_start]
      have hsplit : uniformSubdivIterFrom G W L (a + 1) n
            (uniformSubdivStep G W L a (fun j ↦ F (h • G.vertex a j))) l -
          F (h • G.vertex (a + (n + 1)) l) =
          uniformSubdivIterFrom G W L (a + 1) n
            (fun j ↦ uniformSubdivStep G W L a (fun u ↦ F (h • G.vertex a u)) j -
              F (h • G.vertex (a + 1) j)) l +
          (uniformSubdivIterFrom G W L (a + 1) n (fun j ↦ F (h • G.vertex (a + 1) j)) l -
            F (h • G.vertex ((a + 1) + n) l)) := by
        rw [uniformSubdivIterFrom_sub, show a + (n + 1) = (a + 1) + n by omega]; ring
      have hstep_bd : ∀ j,
          |uniformSubdivStep G W L a (fun u ↦ F (h • G.vertex a u)) j -
            F (h • G.vertex (a + 1) j)| ≤ C * h ^ 2 * (4⁻¹ : ℝ) ^ a := fun j ↦ by
        calc |uniformSubdivStep G W L a (fun u ↦ F (h • G.vertex a u)) j -
              F (h • G.vertex (a + 1) j)| ≤ C * ((2⁻¹ : ℝ) ^ a * h) ^ 2 := hstep h hh a j
          _ = C * h ^ 2 * (4⁻¹ : ℝ) ^ a := by
              rw [mul_pow, ← pow_mul, mul_comm a 2, pow_mul]; norm_num; ring
      have hterm1 := uniformSubdivIterFrom_abs_le G hL hW (a + 1) n hstep_bd l
      have hterm2 := ih (a + 1) l
      rw [hsplit]
      calc |uniformSubdivIterFrom G W L (a + 1) n
            (fun j ↦ uniformSubdivStep G W L a (fun u ↦ F (h • G.vertex a u)) j -
              F (h • G.vertex (a + 1) j)) l +
          (uniformSubdivIterFrom G W L (a + 1) n (fun j ↦ F (h • G.vertex (a + 1) j)) l -
            F (h • G.vertex ((a + 1) + n) l))|
          ≤ C * h ^ 2 * (4⁻¹ : ℝ) ^ a +
              C * h ^ 2 * ∑ m ∈ Finset.range n, (4⁻¹ : ℝ) ^ (a + 1 + m) :=
            (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
        _ = C * h ^ 2 * ((4⁻¹ : ℝ) ^ a + ∑ m ∈ Finset.range n, (4⁻¹ : ℝ) ^ (a + 1 + m)) := by ring
        _ = C * h ^ 2 * ∑ m ∈ Finset.range (n + 1), (4⁻¹ : ℝ) ^ (a + m) := by
            congr 1; rw [Finset.sum_range_succ', add_zero, add_comm]; congr 1
            exact Finset.sum_congr rfl fun m _ ↦ by rw [add_assoc, add_comm 1 m, ← add_assoc]
  refine ⟨(4 / 3 : ℝ) * C, by positivity, fun h hh k l ↦ ?_⟩
  have hk := htele h hh (k + 1) 0 l; rw [uniformSubdivIterFrom_zero_start, zero_add] at hk
  have hgeom : ∑ m ∈ Finset.range (k + 1), (4⁻¹ : ℝ) ^ (0 + m) ≤ 4 / 3 := by
    have hid : (1 - (4⁻¹ : ℝ)) * ∑ m ∈ Finset.range (k + 1), (4⁻¹ : ℝ) ^ m =
        1 - (4⁻¹ : ℝ) ^ (k + 1) := by
      induction k + 1 with
      | zero => simp
      | succ N ihN => rw [Finset.sum_range_succ, mul_add, ihN]; ring
    have hpow0 : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ (k + 1) := by positivity
    simp only [zero_add]; linarith
  calc
    |uniformSubdivIter G W L (k + 1) (fun j ↦ F (h • G.vertex 0 j)) l -
        F (h • G.vertex (k + 1) l)|
        ≤ C * h ^ 2 * ∑ m ∈ Finset.range (k + 1), (4⁻¹ : ℝ) ^ (0 + m) := hk
    _ ≤ C * h ^ 2 * (4 / 3 : ℝ) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (4 / 3 : ℝ) * C * h ^ 2 := by ring

end Papers.arxiv_2507_18976
