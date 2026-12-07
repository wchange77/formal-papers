module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2509_17886.QuarticMoments

import Mathlib.Analysis.Complex.Exponential

/-!
# Asymmetric Quartic Location Family: Universal Comparison and Generic Strict Improvement

Completion of Section 5, Example 3 (`\label{ex:asym-quartic-aug}`, `CRB.tex:1307–1443`) of Sunder
Ram Krishnan, *Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective*
(`CRB.tex`, `arXiv:2509.17886`): universal non-inclusion
$\mathcal{N}_2^{\mathrm{aug}}(\theta) \not\subseteq \widetilde{\mathcal{T}}_2(\theta)$ for all
$\alpha, \theta \in \mathbb{R}$, universal comparison
$\mathcal{B}_{\mathrm{score}}^{(2)} \le \mathcal{C}_{\mathrm{aug}}^{(2)}$, cubic Taylor
asymptotics of raw quartic moments at $\alpha = 0$, and strict improvement
$\mathrm{Proj}_{\mathcal{N}_2^{\mathrm{aug}}} \widetilde{Z}_0 \neq 0$ and
$\mathcal{B}_{\mathrm{score}}^{(2)} < \mathcal{C}_{\mathrm{aug}}^{(2)}$ on a punctured
neighborhood of $\alpha = 0$ for every $\theta \in \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2509_17886.not_augNormalSubspace_le_scoreImageSubspace_quartic_two`:
  universal non-inclusion
  $\mathcal{N}_2^{\mathrm{aug}}(\theta) \not\subseteq \widetilde{\mathcal{T}}_2(\theta)$ for all
  $\alpha, \theta \in \mathbb{R}$.
- `Papers.arxiv_2509_17886.scoreImageBound_le_augCurvBound_quartic_two`:
  universal order-$2$ inequality
  $\mathcal{B}_{\mathrm{score}}^{(2)} \le \mathcal{C}_{\mathrm{aug}}^{(2)}$ for all
  $\alpha, \theta \in \mathbb{R}$.
- `Papers.arxiv_2509_17886.exists_pos_forall_quartic_two_strict_improvement`:
  existence of $\delta > 0$ such that for every $\alpha \neq 0$ with $|\alpha| < \delta$ and every
  $\theta \in \mathbb{R}$, $\mathrm{Proj}_{\mathcal{N}_2^{\mathrm{aug}}} \widetilde{Z}_0 \neq 0$
  and $\mathcal{B}_{\mathrm{score}}^{(2)} < \mathcal{C}_{\mathrm{aug}}^{(2)}$.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 5, Example 3 (`\label{ex:asym-quartic-aug}`, `CRB.tex:1307–1443`):
  `not_augNormalSubspace_le_scoreImageSubspace_quartic_two`,
  `scoreImageBound_le_augCurvBound_quartic_two`,
  `exists_pos_forall_quartic_two_strict_improvement`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter Polynomial
open scoped InnerProductSpace Matrix Topology ENNReal Submodule

section AsymmetricQuarticOrderTwo

private theorem starProjection_eq_of_eq_aq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U V : Submodule ℝ H} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) (z : H) :
    U.starProjection z = V.starProjection z :=
  U.eq_starProjection_of_mem_of_inner_eq_zero (h ▸ V.starProjection_apply_mem z)
    fun w hw ↦ V.starProjection_inner_eq_zero z w (h ▸ hw)

/-- For every asymmetry parameter `α : ℝ` and location parameter `θ : ℝ`, the order-$2$ augmented
normal subspace $\mathcal{N}_2^{\mathrm{aug}}(\theta)$ is not contained in the order-$2$ score-image
subspace $\widetilde{\mathcal{T}}_2(\theta)$. -/
theorem not_augNormalSubspace_le_scoreImageSubspace_quartic_two (α θ : ℝ) :
    ¬ augNormalSubspace volume (quarticDensity α) 2 θ ≤
      scoreImageSubspace volume (quarticDensity α) 2 θ := by
  intro hle
  let T2 := jetSubspace volume (quarticDensity α) 2 θ
  let S2 := scoreImageSubspace volume (quarticDensity α) 2 θ
  let w2 := bellRemLp volume (quarticDensity α) 2 θ
  let η1 := jetLp volume (quarticDensity α) 1 θ
  let η2 := jetLp volume (quarticDensity α) 2 θ
  have hw2_mem : bellRemNormal volume (quarticDensity α) 2 2 θ ∈ S2 :=
    hle (by rw [augNormalSubspace_def]; exact Submodule.subset_span ⟨2, ⟨le_rfl, le_rfl⟩, rfl⟩)
  have hliJ := linearIndependent_jetTuple_quartic_two α θ
  have hη1_ne : η1 ≠ 0 := by simpa [η1] using hliJ.ne_zero 0
  have hg11_pos : 0 < ⟪η1, η1⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hη1_ne)
  have hg22_pos : 0 < ⟪η2, η2⟫_ℝ := by
    simp only [η2, inner_jetLp_two_self_quartic]
    have hm2 := quarticMomentTwo_pos α; positivity
  let a := ⟪w2, η1⟫_ℝ / ⟪η1, η1⟫_ℝ
  let b := ⟪w2, η2⟫_ℝ / ⟪η2, η2⟫_ℝ
  have hb_ne_one : b ≠ 1 := by
    intro hb1
    have hbeq : ⟪w2, η2⟫_ℝ = ⟪η2, η2⟫_ℝ := (div_eq_one_iff_eq hg22_pos.ne').mp hb1
    simp only [w2, η2, inner_bellRemLp_two_jetLp_two_quartic, inner_jetLp_two_self_quartic] at hbeq
    have hm2 : 0 ≤ α ^ 2 * quarticMomentTwo α :=
      mul_nonneg (sq_nonneg α) (quarticMomentTwo_pos α).le
    linarith
  have hproj_w2 : T2.starProjection w2 = a • η1 + b • η2 := by
    have hmem : a • η1 + b • η2 ∈ T2 := by
      dsimp only [T2]; rw [jetSubspace_def]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, jetTuple_apply _ _ _ _ _⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, jetTuple_apply _ _ _ _ _⟩))
    refine T2.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    intro u hu
    dsimp only [T2] at hu; rw [jetSubspace_def] at hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu
    rintro _ ⟨i, rfl⟩
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    fin_cases i
    · simp only [jetTuple_apply, zero_add]
      change ⟪w2, η1⟫_ℝ - (a * ⟪η1, η1⟫_ℝ + b * ⟪η2, η1⟫_ℝ) = 0
      have h12 : ⟪η2, η1⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_jetLp_one_two_quartic α θ
      rw [h12, mul_zero, add_zero]; dsimp only [a]; rw [div_mul_cancel₀ _ hg11_pos.ne', sub_self]
    · simp only [jetTuple_apply]
      change ⟪w2, η2⟫_ℝ - (a * ⟪η1, η2⟫_ℝ + b * ⟪η2, η2⟫_ℝ) = 0
      rw [inner_jetLp_one_two_quartic α θ, mul_zero, zero_add]
      dsimp only [b]; rw [div_mul_cancel₀ _ hg22_pos.ne', sub_self]
  have hw2_perp_eq : bellRemNormal volume (quarticDensity α) 2 2 θ = w2 - (a • η1 + b • η2) := by
    rw [bellRemNormal_def, T2.starProjection_orthogonal_val w2, hproj_w2]
  have hliS := linearIndependent_scoreImageTuple_quartic_two α θ
  have hS_sum : bellRemNormal volume (quarticDensity α) 2 2 θ =
      ∑ i, Matrix.gramProjCoeff (scoreImageTuple volume (quarticDensity α) 2 θ)
        (bellRemNormal volume (quarticDensity α) 2 2 θ) i •
        scoreImageTuple volume (quarticDensity α) 2 θ i := by
    rw [← Submodule.starProjection_span_range_eq_sum hliS,
      ← starProjection_eq_of_eq_aq (scoreImageSubspace_def _ _ 2 θ)]
    exact (S2.starProjection_eq_self_iff.mpr hw2_mem).symm
  let cS := Matrix.gramProjCoeff (scoreImageTuple volume (quarticDensity α) 2 θ)
    (bellRemNormal volume (quarticDensity α) 2 2 θ)
  let coeff : Fin 5 → ℝ := ![1, -a, -b, -cS 0, -cS 1]
  let vec : Fin 5 → Lp ℝ 2 volume :=
    ![w2, η1, η2, scoreImageLp volume (quarticDensity α) 1 θ,
      scoreImageLp volume (quarticDensity α) 2 θ]
  let poly : Fin 5 → ℝ[X] :=
    ![4 * X ^ 6 + C (6 * α) * X ^ 5 + C ((9 / 4 : ℝ) * α ^ 2) * X ^ 4,
      2 * X ^ 3 + C ((3 / 2 : ℝ) * α) * X ^ 2,
      4 * X ^ 6 + C (6 * α) * X ^ 5 + C ((9 / 4 : ℝ) * α ^ 2) * X ^ 4 -
        6 * X ^ 2 - C (3 * α) * X,
      4 * X ^ 3 + C (3 * α) * X ^ 2,
      C (-12) * X ^ 2 - C (6 * α) * X]
  have hvec : ∀ i : Fin 5, (vec i : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * (poly i).eval (x - θ) := by
    intro i; fin_cases i
    · filter_upwards [coeFn_bellRemLp_quartic_two α θ] with x hx; simpa [vec, poly] using hx
    · filter_upwards [coeFn_jetLp_quartic_one α θ] with x hx; simpa [vec, poly, η1] using hx
    · filter_upwards [coeFn_jetLp_quartic_two α θ] with x hx
      simpa [vec, poly, η2, sub_eq_add_neg] using hx
    · filter_upwards [coeFn_scoreImageLp_quartic_one α θ] with x hx; simpa [vec, poly] using hx
    · filter_upwards [coeFn_scoreImageLp_quartic_two α θ] with x hx
      simpa [vec, poly, sub_eq_add_neg] using hx
  have hsum0 : ∑ i : Fin 5, coeff i • vec i = 0 := by
    rw [Fin.sum_univ_five]
    simp only [coeff, vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, neg_smul]
    have hS_two := hS_sum
    rw [Fin.sum_univ_two] at hS_two
    simp only [scoreImageTuple_apply, Fin.val_zero, Fin.val_one, zero_add,
      one_add_one_eq_two] at hS_two
    change bellRemNormal volume (quarticDensity α) 2 2 θ =
      cS 0 • scoreImageLp volume (quarticDensity α) 1 θ +
        cS 1 • scoreImageLp volume (quarticDensity α) 2 θ at hS_two
    rw [hw2_perp_eq] at hS_two
    have h0 : w2 - (a • η1 + b • η2) - (cS 0 • scoreImageLp volume (quarticDensity α) 1 θ +
        cS 1 • scoreImageLp volume (quarticDensity α) 2 θ) = 0 := sub_eq_zero.mpr hS_two
    rw [← h0]; abel
  have hP := congrArg (fun q : ℝ[X] ↦ q.coeff 6)
    (polynomial_eq_zero_of_sum_lp_eq_zero hvec hsum0)
  rw [Fin.sum_univ_five] at hP
  simp only [poly, coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    C_1, one_mul, mul_add, mul_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X] at hP
  norm_num at hP
  exact hb_ne_one (by linarith)

private theorem jetSubspace_sup_augNormalSubspace_two_eq (α θ : ℝ) :
    jetSubspace volume (quarticDensity α) 2 θ ⊔
      augNormalSubspace volume (quarticDensity α) 2 θ =
    scoreImageSubspace volume (quarticDensity α) 2 θ ⊔
      (ℝ ∙ bellRemLp volume (quarticDensity α) 2 θ) := by
  have hM := isRegularStatisticalModel_quartic α 2 θ
  let T2 := jetSubspace volume (quarticDensity α) 2 θ
  let S2 := scoreImageSubspace volume (quarticDensity α) 2 θ
  let w2 := bellRemLp volume (quarticDensity α) 2 θ
  have hN : augNormalSubspace volume (quarticDensity α) 2 θ = ℝ ∙ (w2 - T2.starProjection w2) := by
    rw [augNormalSubspace_two_eq_span_singleton, bellRemNormal_def,
      T2.starProjection_orthogonal_val w2]
  rw [hN, ← Submodule.sup_span_singleton_eq_sup_span_sub_starProjection T2 w2]
  have hη1 : jetLp volume (quarticDensity α) 1 θ =
      (1 / 2 : ℝ) • scoreImageLp volume (quarticDensity α) 1 θ :=
    jetLp_one_eq_half_scoreImageLp hM (by decide)
  have hη2 : jetLp volume (quarticDensity α) 2 θ =
      (1 / 2 : ℝ) • scoreImageLp volume (quarticDensity α) 2 θ + w2 :=
    jetLp_eq_half_scoreImageLp_add_bellRemLp volume (quarticDensity α) 2 θ
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · change jetSubspace volume (quarticDensity α) 2 θ ≤ S2 ⊔ (ℝ ∙ w2)
    rw [jetSubspace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp only [jetTuple_apply, zero_add, hη1]
      refine Submodule.smul_mem _ _ (Submodule.mem_sup_left ?_)
      dsimp only [S2]; rw [scoreImageSubspace_def]
      exact Submodule.subset_span ⟨0, scoreImageTuple_apply _ _ _ _ _⟩
    · simp only [jetTuple_apply, hη2]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left ?_))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w2))
      dsimp only [S2]; rw [scoreImageSubspace_def]
      exact Submodule.subset_span ⟨1, scoreImageTuple_apply _ _ _ _ _⟩
  · change scoreImageSubspace volume (quarticDensity α) 2 θ ≤ T2 ⊔ (ℝ ∙ w2)
    rw [scoreImageSubspace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp only [scoreImageTuple_apply, zero_add]
      have hY1 : scoreImageLp volume (quarticDensity α) 1 θ =
          (2 : ℝ) • jetLp volume (quarticDensity α) 1 θ := by rw [hη1, smul_smul]; norm_num
      rw [hY1]
      refine Submodule.smul_mem _ _ (Submodule.mem_sup_left ?_)
      dsimp only [T2]; rw [jetSubspace_def]
      exact Submodule.subset_span ⟨0, jetTuple_apply _ _ _ _ _⟩
    · simp only [scoreImageTuple_apply]
      have hY2 : scoreImageLp volume (quarticDensity α) 2 θ =
          (2 : ℝ) • (jetLp volume (quarticDensity α) 2 θ - w2) := by
        rw [hη2, add_sub_cancel_right, smul_smul]; norm_num
      rw [hY2]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left ?_)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w2)))
      dsimp only [T2]; rw [jetSubspace_def]
      exact Submodule.subset_span ⟨1, jetTuple_apply _ _ _ _ _⟩

private theorem augCurvBound_quartic_two_eq_add_residual (α θ : ℝ) :
    augCurvBound volume (quarticDensity α) (quarticLocationEst α) 2 θ =
      scoreImageBound volume (quarticDensity α) (quarticLocationEst α) 2 θ +
        ‖(ℝ ∙ (bellRemLp volume (quarticDensity α) 2 θ -
          (scoreImageSubspace volume (quarticDensity α) 2 θ).starProjection
            (bellRemLp volume (quarticDensity α) 2 θ))).starProjection
          (ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ)‖ ^ 2 := by
  let T2 := jetSubspace volume (quarticDensity α) 2 θ
  let N2 := augNormalSubspace volume (quarticDensity α) 2 θ
  let S2 := scoreImageSubspace volume (quarticDensity α) 2 θ
  let w2 := bellRemLp volume (quarticDensity α) 2 θ
  let z := ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ
  have hN_le : N2 ≤ T2ᗮ := augNormalSubspace_le_orthogonal volume (quarticDensity α) 2 θ
  have : (T2 ⊔ N2).HasOrthogonalProjection := by
    change (T2 ⊔ augNormalSubspace volume (quarticDensity α) 2 θ).HasOrthogonalProjection
    rw [augNormalSubspace_two_eq_span_singleton]
    exact Submodule.instHasOrthogonalProjectionSupSpanSingleton _ _
  have : (S2 ⊔ (ℝ ∙ w2)).HasOrthogonalProjection :=
    Submodule.instHasOrthogonalProjectionSupSpanSingleton _ _
  rw [augCurvBound_def, jetBound_def, scoreImageBound_def,
    ← Submodule.norm_starProjection_sup_sq_of_le_orthogonal hN_le z,
    starProjection_eq_of_eq_aq (jetSubspace_sup_augNormalSubspace_two_eq α θ) z,
    Submodule.norm_starProjection_sup_span_singleton_sq S2 w2 z]

/-- Universal comparison $\mathcal{B}_{\mathrm{score}}^{(2)} \le \mathcal{C}_{\mathrm{aug}}^{(2)}$
for `quarticDensity α` and `quarticLocationEst α` at every `α θ : ℝ`. -/
theorem scoreImageBound_le_augCurvBound_quartic_two (α θ : ℝ) :
    scoreImageBound volume (quarticDensity α) (quarticLocationEst α) 2 θ ≤
      augCurvBound volume (quarticDensity α) (quarticLocationEst α) 2 θ := by
  rw [augCurvBound_quartic_two_eq_add_residual]
  linarith [sq_nonneg ‖(ℝ ∙ (bellRemLp volume (quarticDensity α) 2 θ -
    (scoreImageSubspace volume (quarticDensity α) 2 θ).starProjection
      (bellRemLp volume (quarticDensity α) 2 θ))).starProjection
    (ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ)‖]

private theorem det_smul_sub_starProjection_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : Fin 2 → H} (hv : LinearIndependent ℝ v) (w : H) :
    ((⟪v 0, v 0⟫_ℝ * ⟪v 1, v 1⟫_ℝ - ⟪v 0, v 1⟫_ℝ ^ 2) •
      (w - (Submodule.span ℝ (Set.range v)).starProjection w)) =
      (⟪v 0, v 0⟫_ℝ * ⟪v 1, v 1⟫_ℝ - ⟪v 0, v 1⟫_ℝ ^ 2) • w -
        (⟪v 1, v 1⟫_ℝ * ⟪w, v 0⟫_ℝ - ⟪v 0, v 1⟫_ℝ * ⟪w, v 1⟫_ℝ) • v 0 -
        (⟪v 0, v 0⟫_ℝ * ⟪w, v 1⟫_ℝ - ⟪v 0, v 1⟫_ℝ * ⟪w, v 0⟫_ℝ) • v 1 := by
  let g00 := ⟪v 0, v 0⟫_ℝ
  let g01 := ⟪v 0, v 1⟫_ℝ
  let g11 := ⟪v 1, v 1⟫_ℝ
  let Δ := g00 * g11 - g01 ^ 2
  have hdet : (Matrix.gram ℝ v).det = Δ := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, real_inner_comm (v 1) (v 0), Δ, g00, g01, g11]; ring
  have hΔ_pos : 0 < Δ := hdet ▸ (Matrix.posDef_gram_iff_linearIndependent.mpr hv).det_pos
  let c0 := (g11 * ⟪w, v 0⟫_ℝ - g01 * ⟪w, v 1⟫_ℝ) / Δ
  let c1 := (g00 * ⟪w, v 1⟫_ℝ - g01 * ⟪w, v 0⟫_ℝ) / Δ
  have hproj : (Submodule.span ℝ (Set.range v)).starProjection w = c0 • v 0 + c1 • v 1 := by
    have hmem : c0 • v 0 + c1 • v 1 ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    refine (Submodule.span ℝ (Set.range v)).eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu
    rintro _ ⟨i, rfl⟩
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    fin_cases i
    · change ⟪w, v 0⟫_ℝ - (c0 * g00 + c1 * ⟪v 1, v 0⟫_ℝ) = 0
      rw [real_inner_comm (v 0) (v 1)]; dsimp only [c0, c1, g01]
      field_simp [hΔ_pos.ne']; simp only [Δ]; ring
    · change ⟪w, v 1⟫_ℝ - (c0 * g01 + c1 * g11) = 0
      dsimp only [c0, c1]; field_simp [hΔ_pos.ne']; simp only [Δ]; ring
  rw [hproj, smul_sub, smul_add, smul_smul, smul_smul]
  have h0 : Δ * c0 = g11 * ⟪w, v 0⟫_ℝ - g01 * ⟪w, v 1⟫_ℝ := by
    dsimp only [c0]; exact mul_div_cancel₀ _ hΔ_pos.ne'
  have h1 : Δ * c1 = g00 * ⟪w, v 1⟫_ℝ - g01 * ⟪w, v 0⟫_ℝ := by
    dsimp only [c1]; exact mul_div_cancel₀ _ hΔ_pos.ne'
  change Δ • w - ((Δ * c0) • v 0 + (Δ * c1) • v 1) = _
  rw [h0, h1, sub_sub]

private theorem abs_exp_sub_cubic_le (t : ℝ) :
    |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)| ≤ t ^ 4 * Real.exp |t| := by
  have hc := Complex.norm_exp_sub_sum_le_norm_mul_exp (t : ℂ) 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at hc
  have hlhs : Complex.exp (t : ℂ) -
      (((t : ℂ) ^ 0 / ↑(Nat.factorial 0) + (t : ℂ) ^ 1 / ↑(Nat.factorial 1) +
        (t : ℂ) ^ 2 / ↑(Nat.factorial 2)) + (t : ℂ) ^ 3 / ↑(Nat.factorial 3)) =
      ((Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]; push_cast [Nat.factorial]; ring
  rw [hlhs, Complex.norm_real, Real.norm_eq_abs] at hc
  have hrhs : ‖(t : ℂ)‖ ^ 4 * Real.exp ‖(t : ℂ)‖ = t ^ 4 * Real.exp |t| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have ht4 : |t| ^ 4 = t ^ 4 := by
      calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [sq_abs]
        _ = t ^ 4 := by ring
    rw [ht4]
  rwa [hrhs] at hc

private def rawQuarticCubicTaylor (k : ℕ) (α : ℝ) : ℝ :=
  rawQuarticInt 0 k - α * rawQuarticInt 0 (k + 3) +
    (α ^ 2 / 2) * rawQuarticInt 0 (k + 6) - (α ^ 3 / 6) * rawQuarticInt 0 (k + 9)

private def rawQuarticRemBound (k : ℕ) : ℝ :=
  ∫ u : ℝ, |u| ^ (k + 12) * Real.exp (-u ^ 4 + 1 * |u| ^ 3)

private theorem abs_rawQuarticInt_sub_cubic_le (k : ℕ) {α : ℝ} (hα : |α| ≤ 1) :
    |rawQuarticInt α k - rawQuarticCubicTaylor k α| ≤ rawQuarticRemBound k * α ^ 4 := by
  have i_a := integrable_pow_mul_exp_neg_quartic α k
  let f : Fin 4 → ℝ → ℝ := ![fun u ↦ u ^ k * Real.exp (-u ^ 4 - 0 * u ^ 3),
    fun u ↦ (-α) * (u ^ (k + 3) * Real.exp (-u ^ 4 - 0 * u ^ 3)),
    fun u ↦ (α ^ 2 / 2) * (u ^ (k + 6) * Real.exp (-u ^ 4 - 0 * u ^ 3)),
    fun u ↦ (-(α ^ 3 / 6)) * (u ^ (k + 9) * Real.exp (-u ^ 4 - 0 * u ^ 3))]
  have hf_int : ∀ i ∈ (Finset.univ : Finset (Fin 4)), Integrable (f i) volume := by
    intro i _; fin_cases i
    · exact integrable_pow_mul_exp_neg_quartic 0 k
    · exact (integrable_pow_mul_exp_neg_quartic 0 (k + 3)).const_mul (-α)
    · exact (integrable_pow_mul_exp_neg_quartic 0 (k + 6)).const_mul (α ^ 2 / 2)
    · exact (integrable_pow_mul_exp_neg_quartic 0 (k + 9)).const_mul (-(α ^ 3 / 6))
  have i_poly : Integrable (fun u : ℝ ↦ ∑ i : Fin 4, f i u) volume :=
    integrable_finsetSum Finset.univ hf_int
  have hpoly_eq : (∫ u : ℝ, ∑ i : Fin 4, f i u) = rawQuarticCubicTaylor k α := by
    rw [integral_finsetSum Finset.univ hf_int, Fin.sum_univ_four]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, integral_const_mul]
    simp only [rawQuarticCubicTaylor, rawQuarticInt_def]; ring
  have hcomb : rawQuarticInt α k - rawQuarticCubicTaylor k α =
      ∫ u : ℝ, u ^ k * Real.exp (-u ^ 4) *
        (Real.exp (-α * u ^ 3) -
          (1 + (-α * u ^ 3) + (-α * u ^ 3) ^ 2 / 2 + (-α * u ^ 3) ^ 3 / 6)) := by
    rw [← hpoly_eq, rawQuarticInt_def, ← integral_sub i_a i_poly]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hexp : Real.exp (-u ^ 4 - α * u ^ 3) = Real.exp (-u ^ 4) * Real.exp (-α * u ^ 3) := by
      rw [← Real.exp_add]; ring_nf
    dsimp only; rw [Fin.sum_univ_four]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, sub_zero,
      hexp, pow_add]
    ring
  rw [hcomb, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [mul_comm (rawQuarticRemBound k) (α ^ 4)]
  unfold rawQuarticRemBound
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((integrable_abs_pow_mul_exp_neg_quartic_envelope zero_le_one (k + 12)).const_mul (α ^ 4))
    (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hrem := abs_exp_sub_cubic_le (-α * u ^ 3)
  have habs_arg : |-α * u ^ 3| ≤ 1 * |u| ^ 3 := by rw [abs_mul, abs_neg, abs_pow]; gcongr
  have hexp_le : Real.exp |-α * u ^ 3| ≤ Real.exp (1 * |u| ^ 3) := Real.exp_le_exp.mpr habs_arg
  have hpow4 : (-α * u ^ 3) ^ 4 = α ^ 4 * |u| ^ 12 := by
    have hu12 : |u| ^ 12 = u ^ 12 := by
      calc |u| ^ 12 = (|u| ^ 2) ^ 6 := by ring
        _ = (u ^ 2) ^ 6 := by rw [sq_abs]
        _ = u ^ 12 := by ring
    rw [hu12]; ring
  calc
    |u| ^ k * Real.exp (-u ^ 4) *
        |Real.exp (-α * u ^ 3) -
          (1 + -α * u ^ 3 + (-α * u ^ 3) ^ 2 / 2 + (-α * u ^ 3) ^ 3 / 6)|
      ≤ |u| ^ k * Real.exp (-u ^ 4) * ((-α * u ^ 3) ^ 4 * Real.exp |-α * u ^ 3|) := by gcongr
    _ ≤ |u| ^ k * Real.exp (-u ^ 4) * (α ^ 4 * |u| ^ 12 * Real.exp (1 * |u| ^ 3)) := by
          rw [hpow4]; gcongr
    _ = α ^ 4 * (|u| ^ (k + 12) * Real.exp (-u ^ 4 + 1 * |u| ^ 3)) := by
          rw [pow_add, Real.exp_add]; ring

private theorem tendsto_rawQuarticInt_zero (k : ℕ) :
    Filter.Tendsto (fun α : ℝ ↦ rawQuarticInt α k) (𝓝 0) (𝓝 (rawQuarticInt 0 k)) := by
  have hpoly : Filter.Tendsto (rawQuarticCubicTaylor k) (𝓝 0) (𝓝 (rawQuarticInt 0 k)) := by
    have hc : Continuous (rawQuarticCubicTaylor k) := by unfold rawQuarticCubicTaylor; fun_prop
    simpa [rawQuarticCubicTaylor] using (hc.continuousAt (x := 0)).tendsto
  have herr : Filter.Tendsto (fun α : ℝ ↦ rawQuarticInt α k - rawQuarticCubicTaylor k α)
      (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Filter.Tendsto (fun α : ℝ ↦ rawQuarticRemBound k * α ^ 4) (𝓝 0) (𝓝 0) by
        simpa using
          (((continuous_pow 4).const_mul (rawQuarticRemBound k)).continuousAt (x := 0)).tendsto)
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with α hα
    rw [Real.norm_eq_abs]
    exact abs_rawQuarticInt_sub_cubic_le k (abs_le.mpr hα)
  simpa using hpoly.add herr

private theorem tendsto_quarticMomentTwo_zero :
    Filter.Tendsto quarticMomentTwo (𝓝 0) (𝓝 (quarticMomentTwo 0)) := by
  have heq : quarticMomentTwo = fun α ↦ rawQuarticInt α 2 / rawQuarticInt α 0 := by
    ext α; exact (rawQuarticInt_two_div_zero_eq_momentTwo α).symm
  rw [heq]
  exact (tendsto_rawQuarticInt_zero 2).div (tendsto_rawQuarticInt_zero 0)
    (by rw [rawQuarticInt_zero_eq_partFun]; exact (quarticPartFun_pos 0).ne')

private theorem tendsto_quarticMeanOffset_zero :
    Filter.Tendsto quarticMeanOffset (𝓝 0) (𝓝 0) := by
  have heq : quarticMeanOffset = fun α ↦ rawQuarticInt α 1 / rawQuarticInt α 0 := by
    ext α; exact (rawQuarticInt_one_div_zero_eq_meanOffset α).symm
  have h01 : rawQuarticInt 0 1 / rawQuarticInt 0 0 = 0 := by
    rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, rawQuarticInt_zero_odd ⟨0, rfl⟩, zero_div]
  have hdiv := (tendsto_rawQuarticInt_zero 1).div (tendsto_rawQuarticInt_zero 0)
    (by rw [rawQuarticInt_zero_eq_partFun]; exact (quarticPartFun_pos 0).ne')
  rw [h01] at hdiv; rwa [heq]

private theorem tendsto_quarticMeanOffset_div_zero :
    Filter.Tendsto (fun α : ℝ ↦ quarticMeanOffset α / α) (𝓝[≠] 0) (𝓝 (-1 / 4 : ℝ)) := by
  have h1 : Filter.Tendsto (fun α : ℝ ↦ rawQuarticInt α 1 / α) (𝓝[≠] 0)
      (𝓝 (-rawQuarticInt 0 4)) := by
    let p : ℝ → ℝ := fun α ↦ -rawQuarticInt 0 4 - (α ^ 2 / 6) * rawQuarticInt 0 10
    have hp : Filter.Tendsto p (𝓝[≠] 0) (𝓝 (-rawQuarticInt 0 4)) := by
      have hc : Continuous p := by unfold p; fun_prop
      simpa [p] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have herr : Filter.Tendsto (fun α : ℝ ↦ rawQuarticInt α 1 / α - p α) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (show Filter.Tendsto (fun α : ℝ ↦ rawQuarticRemBound 1 * |α| ^ 3) (𝓝[≠] 0) (𝓝 0) by
          have hc : Continuous (fun α : ℝ ↦ rawQuarticRemBound 1 * |α| ^ 3) := by fun_prop
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with α hα hne
      have hne' : α ≠ 0 := hne
      have h01 := rawQuarticInt_zero_odd (k := 1) ⟨0, rfl⟩
      have h07 := rawQuarticInt_zero_odd (k := 7) ⟨3, rfl⟩
      have hsub : rawQuarticInt α 1 / α - p α =
          (rawQuarticInt α 1 - rawQuarticCubicTaylor 1 α) / α := by
        dsimp only [p, rawQuarticCubicTaylor]; rw [h01, h07]; field_simp [hne']; ring
      rw [Real.norm_eq_abs, hsub, abs_div]
      have hb := abs_rawQuarticInt_sub_cubic_le 1 (abs_le.mpr hα)
      have ha4 : α ^ 4 = |α| ^ 3 * |α| := by
        calc α ^ 4 = (|α| ^ 2) ^ 2 := by rw [sq_abs]; ring
          _ = |α| ^ 3 * |α| := by ring
      rw [ha4, ← mul_assoc] at hb
      rw [div_le_iff₀ (abs_pos.mpr hne')]
      exact hb
    simpa using hp.add herr
  have h0 : Filter.Tendsto (fun α : ℝ ↦ rawQuarticInt α 0) (𝓝[≠] 0) (𝓝 (rawQuarticInt 0 0)) :=
    (tendsto_rawQuarticInt_zero 0).mono_left nhdsWithin_le_nhds
  have h0_pos : rawQuarticInt 0 0 ≠ 0 := by
    rw [rawQuarticInt_zero_eq_partFun]; exact (quarticPartFun_pos 0).ne'
  have hrec := rawQuarticInt_zero_rec 0
  norm_num at hrec
  have hratio : -rawQuarticInt 0 4 / rawQuarticInt 0 0 = -1 / 4 := by
    rw [div_eq_iff h0_pos]; linarith
  have heq : (fun α : ℝ ↦ quarticMeanOffset α / α) =
      fun α ↦ (rawQuarticInt α 1 / α) / rawQuarticInt α 0 := by
    ext α; rw [← rawQuarticInt_one_div_zero_eq_meanOffset, div_right_comm]
  rw [heq, ← hratio]
  exact h1.div h0 h0_pos

private theorem tendsto_four_meanOffset_add_div_cube_zero :
    Filter.Tendsto (fun α : ℝ ↦ (4 * quarticMeanOffset α + α) / α ^ 3) (𝓝[≠] 0)
      (𝓝 (-(1 / 2 : ℝ) * quarticMomentTwo 0)) := by
  have hnum : Filter.Tendsto
      (fun α : ℝ ↦ (4 * rawQuarticInt α 1 + α * rawQuarticInt α 0) / α ^ 3)
      (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℝ) * rawQuarticInt 0 2)) := by
    have h01 := rawQuarticInt_zero_odd (k := 1) ⟨0, rfl⟩
    have h03 := rawQuarticInt_zero_odd (k := 3) ⟨1, rfl⟩
    have h07 := rawQuarticInt_zero_odd (k := 7) ⟨3, rfl⟩
    have hr0 := rawQuarticInt_zero_rec 0
    have hr2 := rawQuarticInt_zero_rec 2
    have hr6 := rawQuarticInt_zero_rec 6
    norm_num at hr0 hr2 hr6
    have herr : Filter.Tendsto
        (fun α : ℝ ↦ (4 * rawQuarticInt α 1 + α * rawQuarticInt α 0) / α ^ 3 -
          (-(1 / 2 : ℝ) * rawQuarticInt 0 2)) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (show Filter.Tendsto
            (fun α : ℝ ↦ (4 * rawQuarticRemBound 1 + rawQuarticRemBound 0) * |α|)
            (𝓝[≠] 0) (𝓝 0) by
          have hc : Continuous
              (fun α : ℝ ↦ (4 * rawQuarticRemBound 1 + rawQuarticRemBound 0) * |α|) := by fun_prop
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with α hα hne
      have hne' : α ≠ 0 := hne
      have habs1 : |α| ≤ 1 := abs_le.mpr hα
      have htaylor_id : 4 * rawQuarticCubicTaylor 1 α + α * rawQuarticCubicTaylor 0 α =
          (-(1 / 2 : ℝ) * rawQuarticInt 0 2) * α ^ 3 := by
        have h09 := rawQuarticInt_zero_odd (k := 9) ⟨4, rfl⟩
        unfold rawQuarticCubicTaylor
        rw [h01, h03, h07, h09]
        have h10 : rawQuarticInt 0 10 = (21 / 16 : ℝ) * rawQuarticInt 0 2 := by linarith
        have h6 : rawQuarticInt 0 6 = (3 / 4 : ℝ) * rawQuarticInt 0 2 := by linarith
        have h4 : rawQuarticInt 0 4 = (1 / 4 : ℝ) * rawQuarticInt 0 0 := by linarith
        rw [h10, h6, h4]; ring
      have hsub : (4 * rawQuarticInt α 1 + α * rawQuarticInt α 0) / α ^ 3 -
            (-(1 / 2 : ℝ) * rawQuarticInt 0 2) =
          (4 * (rawQuarticInt α 1 - rawQuarticCubicTaylor 1 α) +
            α * (rawQuarticInt α 0 - rawQuarticCubicTaylor 0 α)) / α ^ 3 := by
        field_simp [hne']; linarith
      rw [Real.norm_eq_abs, hsub, abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hne') 3)]
      have hb1 := abs_rawQuarticInt_sub_cubic_le 1 habs1
      have hb0 := abs_rawQuarticInt_sub_cubic_le 0 habs1
      have ha4 : α ^ 4 = |α| * |α| ^ 3 := by
        calc α ^ 4 = (|α| ^ 2) ^ 2 := by rw [sq_abs]; ring
          _ = |α| * |α| ^ 3 := by ring
      rw [ha4] at hb1 hb0
      have htri : |4 * (rawQuarticInt α 1 - rawQuarticCubicTaylor 1 α) +
            α * (rawQuarticInt α 0 - rawQuarticCubicTaylor 0 α)| ≤
          4 * |rawQuarticInt α 1 - rawQuarticCubicTaylor 1 α| +
            |α| * |rawQuarticInt α 0 - rawQuarticCubicTaylor 0 α| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hle0 : |α| * |rawQuarticInt α 0 - rawQuarticCubicTaylor 0 α| ≤
          1 * (rawQuarticRemBound 0 * (|α| * |α| ^ 3)) :=
        mul_le_mul habs1 hb0 (abs_nonneg _) zero_le_one
      linarith
    have hconst : Filter.Tendsto (fun _ : ℝ ↦ -(1 / 2 : ℝ) * rawQuarticInt 0 2)
        (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℝ) * rawQuarticInt 0 2)) := tendsto_const_nhds
    simpa using hconst.add herr
  have h0 : Filter.Tendsto (fun α : ℝ ↦ rawQuarticInt α 0) (𝓝[≠] 0) (𝓝 (rawQuarticInt 0 0)) :=
    (tendsto_rawQuarticInt_zero 0).mono_left nhdsWithin_le_nhds
  have h0_pos : rawQuarticInt 0 0 ≠ 0 := by
    rw [rawQuarticInt_zero_eq_partFun]; exact (quarticPartFun_pos 0).ne'
  have hm2_0 : -(1 / 2 : ℝ) * rawQuarticInt 0 2 / rawQuarticInt 0 0 =
      -(1 / 2 : ℝ) * quarticMomentTwo 0 := by
    rw [← rawQuarticInt_two_div_zero_eq_momentTwo]; ring
  have heq : (fun α : ℝ ↦ (4 * quarticMeanOffset α + α) / α ^ 3) =ᶠ[𝓝[≠] 0]
      fun α ↦ ((4 * rawQuarticInt α 1 + α * rawQuarticInt α 0) / α ^ 3) / rawQuarticInt α 0 := by
    filter_upwards [self_mem_nhdsWithin] with α _
    have hZ : rawQuarticInt α 0 ≠ 0 := by
      rw [rawQuarticInt_zero_eq_partFun]; exact (quarticPartFun_pos α).ne'
    rw [← rawQuarticInt_one_div_zero_eq_meanOffset]; field_simp [hZ]
  rw [← hm2_0]
  exact (hnum.div h0 h0_pos).congr' heq.symm

private theorem symQuartic_momentTwo_bounds :
    1 / 12 ≤ quarticMomentTwo 0 ^ 2 ∧ quarticMomentTwo 0 ^ 2 ≤ 1 / 4 := by
  let μ2 := quarticMomentTwo 0
  have hμ2_pos : 0 < μ2 := quarticMomentTwo_pos 0
  constructor
  · have hnn : 0 ≤ ∫ u : ℝ, (4 * μ2 * u ^ 3 - u) ^ 2 * quarticDensity 0 0 u :=
      integral_nonneg fun u ↦ mul_nonneg (sq_nonneg _) (quarticDensity_pos 0 0 u).le
    have h6 : ∫ u : ℝ, u ^ 6 * quarticDensity 0 0 u = (3 / 4 : ℝ) * μ2 := by
      have hr2 := rawQuarticInt_zero_rec 2; norm_num at hr2
      have hZ : rawQuarticInt 0 0 ≠ 0 := by
        rw [rawQuarticInt_zero_eq_partFun]; exact (quarticPartFun_pos 0).ne'
      have he6 : ∫ u : ℝ, u ^ 6 * quarticDensity 0 0 u = rawQuarticInt 0 6 / rawQuarticInt 0 0 := by
        rw [rawQuarticInt_zero_eq_partFun, rawQuarticInt_def]
        simp only [quarticDensity_apply, sub_zero, zero_mul, ← mul_div_assoc, integral_div]
      have he2 : μ2 = rawQuarticInt 0 2 / rawQuarticInt 0 0 :=
        (rawQuarticInt_two_div_zero_eq_momentTwo 0).symm
      rw [he6, he2]; field_simp [hZ]; linarith
    have h4 := quarticMoment_four_eq 0
    have h2 : ∫ u : ℝ, u ^ 2 * quarticDensity 0 0 u = μ2 := (quarticMomentTwo_def 0).symm
    let g : Fin 3 → ℝ → ℝ := ![fun u ↦ (16 * μ2 ^ 2) * (u ^ 6 * quarticDensity 0 0 u),
      fun u ↦ (-(8 * μ2)) * (u ^ 4 * quarticDensity 0 0 u),
      fun u ↦ u ^ 2 * quarticDensity 0 0 u]
    have hg_int : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Integrable (g i) volume := by
      intro i _; fin_cases i
      · exact (integrable_pow_quarticDensity_zero 0 6).const_mul (16 * μ2 ^ 2)
      · exact (integrable_pow_quarticDensity_zero 0 4).const_mul (-(8 * μ2))
      · exact integrable_pow_quarticDensity_zero 0 2
    have hexp : (fun u : ℝ ↦ (4 * μ2 * u ^ 3 - u) ^ 2 * quarticDensity 0 0 u) =
        fun u ↦ ∑ i : Fin 3, g i u := by
      ext u; rw [Fin.sum_univ_three]
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hexp, integral_finsetSum Finset.univ hg_int, Fin.sum_univ_three] at hnn
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      integral_const_mul, h6, h4, h2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hnn
    have hprod : 0 ≤ μ2 * (12 * μ2 ^ 2 - 1) := by linarith
    have h12 : 0 ≤ 12 * μ2 ^ 2 - 1 := nonneg_of_mul_nonneg_right hprod hμ2_pos
    linarith
  · have hnn : 0 ≤ ∫ u : ℝ, (u ^ 2 - μ2) ^ 2 * quarticDensity 0 0 u :=
      integral_nonneg fun u ↦ mul_nonneg (sq_nonneg _) (quarticDensity_pos 0 0 u).le
    have heq : (fun u : ℝ ↦ (u ^ 2 - μ2) ^ 2 * quarticDensity 0 0 u) =
        fun u ↦ (μ2 ^ 2 + 0 * u + (-2 * μ2) * u ^ 2 + 0 * u ^ 3 + 1 * u ^ 4) *
          quarticDensity 0 0 u := by ext u; ring
    rw [heq, integral_quartic_deg4] at hnn
    change 0 ≤ μ2 ^ 2 + 0 * quarticMeanOffset 0 + (-2 * μ2) * μ2 +
      0 * (-(3 / 4 : ℝ) * 0 * μ2) + 1 * ((1 / 4 : ℝ) + (9 / 16 : ℝ) * 0 ^ 2 * μ2) at hnn
    linarith

private def quarticCramerScore (α : ℝ) : ℝ :=
  let A := 4 * quarticMeanOffset α + α
  let B := (3 / 4 : ℝ) * quarticMomentTwo α * A + (3 / 2 : ℝ) * α * quarticMeanOffset α ^ 2
  let s00 := 12 * quarticMomentTwo α + 6 * α * quarticMeanOffset α
  let s11 := 36 + 9 * α ^ 2 * quarticMomentTwo α
  let c0S := (18 + (27 / 2 : ℝ) * α ^ 2 * quarticMomentTwo α) * A
  let c1S := -s00 * (15 + (9 / 4 : ℝ) * α ^ 2 * quarticMomentTwo α) + 18 * A ^ 2
  (s00 * s11 - 36 * A ^ 2) * (-B) - c0S - c1S * (4 * B)

private def quarticCramerNormal (α : ℝ) : ℝ :=
  let A := 4 * quarticMeanOffset α + α
  let B := (3 / 4 : ℝ) * quarticMomentTwo α * A + (3 / 2 : ℝ) * α * quarticMeanOffset α ^ 2
  let g00 := 3 * quarticMomentTwo α + (3 / 2 : ℝ) * α * quarticMeanOffset α
  let g11 := 21 / 4 + (27 / 16 : ℝ) * α ^ 2 * quarticMomentTwo α
  (-g00) * (g11 + (15 / 4 + (9 / 16 : ℝ) * α ^ 2 * quarticMomentTwo α)) * B -
    (3 / 4 : ℝ) * g11 * A

private theorem exists_pos_cramer_quartic_ne_zero :
    ∃ δ > 0, ∀ α : ℝ, α ≠ 0 → |α| < δ →
      quarticCramerScore α ≠ 0 ∧ quarticCramerNormal α ≠ 0 := by
  let A : ℝ → ℝ := fun α ↦ 4 * quarticMeanOffset α + α
  let B : ℝ → ℝ := fun α ↦
    (3 / 4 : ℝ) * quarticMomentTwo α * A α + (3 / 2 : ℝ) * α * quarticMeanOffset α ^ 2
  let s00 : ℝ → ℝ := fun α ↦ 12 * quarticMomentTwo α + 6 * α * quarticMeanOffset α
  let s11 : ℝ → ℝ := fun α ↦ 36 + 9 * α ^ 2 * quarticMomentTwo α
  let c1S : ℝ → ℝ := fun α ↦
    -s00 α * (15 + (9 / 4 : ℝ) * α ^ 2 * quarticMomentTwo α) + 18 * A α ^ 2
  let g00 : ℝ → ℝ := fun α ↦ 3 * quarticMomentTwo α + (3 / 2 : ℝ) * α * quarticMeanOffset α
  let g11 : ℝ → ℝ := fun α ↦ 21 / 4 + (27 / 16 : ℝ) * α ^ 2 * quarticMomentTwo α
  let μ2 := quarticMomentTwo 0
  have hμ2_pos : 0 < μ2 := quarticMomentTwo_pos 0
  obtain ⟨hμ2_lo, hμ2_hi⟩ := symQuartic_momentTwo_bounds
  have hA_lim : Filter.Tendsto (fun α : ℝ ↦ A α / α ^ 3) (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℝ) * μ2)) :=
    tendsto_four_meanOffset_add_div_cube_zero
  have hm2_lim : Filter.Tendsto quarticMomentTwo (𝓝[≠] 0) (𝓝 μ2) :=
    tendsto_quarticMomentTwo_zero.mono_left nhdsWithin_le_nhds
  have hm1_lim : Filter.Tendsto quarticMeanOffset (𝓝[≠] 0) (𝓝 0) :=
    tendsto_quarticMeanOffset_zero.mono_left nhdsWithin_le_nhds
  have hid_lim : Filter.Tendsto (fun α : ℝ ↦ α) (𝓝[≠] 0) (𝓝 0) :=
    (continuous_id.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hB_lim : Filter.Tendsto (fun α : ℝ ↦ B α / α ^ 3) (𝓝[≠] 0)
      (𝓝 (-(3 / 8 : ℝ) * μ2 ^ 2 + 3 / 32)) := by
    have heq : (fun α : ℝ ↦ B α / α ^ 3) =ᶠ[𝓝[≠] 0]
        fun α ↦ (3 / 4 : ℝ) * quarticMomentTwo α * (A α / α ^ 3) +
          (3 / 2 : ℝ) * (quarticMeanOffset α / α) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with α hne
      have hne' : α ≠ 0 := hne; dsimp only [B]; field_simp [hne']
    have hval : (3 / 4 : ℝ) * μ2 * (-(1 / 2 : ℝ) * μ2) + (3 / 2 : ℝ) * (-1 / 4 : ℝ) ^ 2 =
        -(3 / 8 : ℝ) * μ2 ^ 2 + 3 / 32 := by ring
    rw [← hval]
    exact (((hm2_lim.const_mul (3 / 4 : ℝ)).mul hA_lim).add
      ((tendsto_quarticMeanOffset_div_zero.pow 2).const_mul (3 / 2 : ℝ))).congr' heq.symm
  have hs00_lim : Filter.Tendsto s00 (𝓝[≠] 0) (𝓝 (12 * μ2)) := by
    simpa [s00] using (hm2_lim.const_mul 12).add ((hid_lim.const_mul 6).mul hm1_lim)
  have hs11_lim : Filter.Tendsto s11 (𝓝[≠] 0) (𝓝 36) := by
    simpa [s11] using tendsto_const_nhds.add (((hid_lim.pow 2).const_mul 9).mul hm2_lim)
  have hg00_lim : Filter.Tendsto g00 (𝓝[≠] 0) (𝓝 (3 * μ2)) := by
    simpa [g00] using (hm2_lim.const_mul 3).add ((hid_lim.const_mul (3 / 2 : ℝ)).mul hm1_lim)
  have hg11_lim : Filter.Tendsto g11 (𝓝[≠] 0) (𝓝 (21 / 4 : ℝ)) := by
    simpa [g11] using
      tendsto_const_nhds.add (((hid_lim.pow 2).const_mul (27 / 16 : ℝ)).mul hm2_lim)
  have hA_zero : Filter.Tendsto A (𝓝[≠] 0) (𝓝 0) := by
    simpa [A] using (hm1_lim.const_mul 4).add hid_lim
  have hphiS_lim : Filter.Tendsto (fun α : ℝ ↦ quarticCramerScore α / α ^ 3) (𝓝[≠] 0)
      (𝓝 (36 * μ2 * (1 - 3 * μ2 ^ 2))) := by
    have heq : (fun α : ℝ ↦ quarticCramerScore α / α ^ 3) =ᶠ[𝓝[≠] 0]
        fun α ↦ (-(s00 α * s11 α - 36 * A α ^ 2) - 4 * c1S α) * (B α / α ^ 3) -
          (18 + (27 / 2 : ℝ) * α ^ 2 * quarticMomentTwo α) * (A α / α ^ 3) := by
      filter_upwards [self_mem_nhdsWithin] with α hne
      have hne' : α ≠ 0 := hne; dsimp only [quarticCramerScore, s00, s11, c1S, B, A]
      field_simp [hne']; ring
    have hc1S_lim : Filter.Tendsto c1S (𝓝[≠] 0) (𝓝 (-180 * μ2)) := by
      have haux : Filter.Tendsto (fun α : ℝ ↦ 15 + (9 / 4 : ℝ) * α ^ 2 * quarticMomentTwo α)
          (𝓝[≠] 0) (𝓝 15) := by
        simpa using tendsto_const_nhds.add (((hid_lim.pow 2).const_mul (9 / 4 : ℝ)).mul hm2_lim)
      have hval : -(12 * μ2) * 15 + 18 * (0 : ℝ) ^ 2 = -180 * μ2 := by ring
      rw [← hval]
      exact (hs00_lim.neg.mul haux).add ((hA_zero.pow 2).const_mul 18)
    have hcoef_lim : Filter.Tendsto
        (fun α : ℝ ↦ 18 + (27 / 2 : ℝ) * α ^ 2 * quarticMomentTwo α) (𝓝[≠] 0) (𝓝 18) := by
      simpa using tendsto_const_nhds.add (((hid_lim.pow 2).const_mul (27 / 2 : ℝ)).mul hm2_lim)
    have hval : (-(12 * μ2 * 36 - 36 * (0 : ℝ) ^ 2) - 4 * (-180 * μ2)) *
        (-(3 / 8 : ℝ) * μ2 ^ 2 + 3 / 32) - 18 * (-(1 / 2 : ℝ) * μ2) =
        36 * μ2 * (1 - 3 * μ2 ^ 2) := by ring
    rw [← hval]
    exact (((((hs00_lim.mul hs11_lim).sub ((hA_zero.pow 2).const_mul 36)).neg.sub
      (hc1S_lim.const_mul 4)).mul hB_lim).sub (hcoef_lim.mul hA_lim)).congr' heq.symm
  have hphiN_lim : Filter.Tendsto (fun α : ℝ ↦ quarticCramerNormal α / α ^ 3) (𝓝[≠] 0)
      (𝓝 ((9 / 16 : ℝ) * μ2 * (18 * μ2 ^ 2 - 1))) := by
    have heq : (fun α : ℝ ↦ quarticCramerNormal α / α ^ 3) =ᶠ[𝓝[≠] 0]
        fun α ↦ -g00 α * (g11 α + (15 / 4 + (9 / 16 : ℝ) * α ^ 2 * quarticMomentTwo α)) *
          (B α / α ^ 3) - (3 / 4 : ℝ) * g11 α * (A α / α ^ 3) := by
      filter_upwards [self_mem_nhdsWithin] with α hne
      have hne' : α ≠ 0 := hne; dsimp only [quarticCramerNormal, g00, g11, B, A]; field_simp [hne']
    have haux : Filter.Tendsto (fun α : ℝ ↦ 15 / 4 + (9 / 16 : ℝ) * α ^ 2 * quarticMomentTwo α)
        (𝓝[≠] 0) (𝓝 (15 / 4 : ℝ)) := by
      simpa using tendsto_const_nhds.add (((hid_lim.pow 2).const_mul (9 / 16 : ℝ)).mul hm2_lim)
    have hval : -(3 * μ2) * ((21 / 4 : ℝ) + 15 / 4) * (-(3 / 8 : ℝ) * μ2 ^ 2 + 3 / 32) -
        (3 / 4 : ℝ) * (21 / 4 : ℝ) * (-(1 / 2 : ℝ) * μ2) =
        (9 / 16 : ℝ) * μ2 * (18 * μ2 ^ 2 - 1) := by ring
    rw [← hval]
    exact (((hg00_lim.neg.mul (hg11_lim.add haux)).mul hB_lim).sub
      ((hg11_lim.const_mul (3 / 4 : ℝ)).mul hA_lim)).congr' heq.symm
  have hlimS_pos : 0 < 36 * μ2 * (1 - 3 * μ2 ^ 2) := by
    have : 0 < 1 - 3 * μ2 ^ 2 := by linarith
    positivity
  have hlimN_pos : 0 < (9 / 16 : ℝ) * μ2 * (18 * μ2 ^ 2 - 1) := by
    have : 0 < 18 * μ2 ^ 2 - 1 := by linarith
    positivity
  have hev := (hphiS_lim.eventually (Ioi_mem_nhds hlimS_pos)).and
    (hphiN_lim.eventually (Ioi_mem_nhds hlimN_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, fun α hα_ne hα_lt ↦ ?_⟩
  have hdist : dist α 0 < δ := by simpa [Real.dist_eq] using hα_lt
  obtain ⟨hS_pos, hN_pos⟩ := hδ hdist hα_ne
  exact ⟨fun h0 ↦ by simp [h0] at hS_pos, fun h0 ↦ by simp [h0] at hN_pos⟩

/-- Strict improvement of the order-$2$ augmented curvature bound over the order-$2$ score-image
Bhattacharyya bound on a punctured neighborhood of $\alpha = 0$: there exists $\delta > 0$ such
that for every nonzero asymmetry parameter $\alpha$ with $|\alpha| < \delta$ and every $\theta \in
\mathbb{R}$, both $\mathrm{Proj}_{\mathcal{N}_2^{\mathrm{aug}}} \widetilde{Z}_0 \neq 0$ and
$\mathcal{B}_{\mathrm{score}}^{(2)} < \mathcal{C}_{\mathrm{aug}}^{(2)}$ hold. -/
theorem exists_pos_forall_quartic_two_strict_improvement :
    ∃ δ > 0, ∀ α : ℝ, α ≠ 0 → |α| < δ → ∀ θ : ℝ,
      (augNormalSubspace volume (quarticDensity α) 2 θ).starProjection
        (ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ) ≠ 0 ∧
      scoreImageBound volume (quarticDensity α) (quarticLocationEst α) 2 θ <
        augCurvBound volume (quarticDensity α) (quarticLocationEst α) 2 θ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_cramer_quartic_ne_zero
  refine ⟨δ, hδ_pos, fun α hα_ne hα_lt θ ↦ ?_⟩
  obtain ⟨hphiS_ne, hphiN_ne⟩ := hδ α hα_ne hα_lt
  let z := ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ
  let w2 := bellRemLp volume (quarticDensity α) 2 θ
  let T2 := jetSubspace volume (quarticDensity α) 2 θ
  let S2 := scoreImageSubspace volume (quarticDensity α) 2 θ
  have hcramer_T : ⟪z,
      ((⟪jetTuple volume (quarticDensity α) 2 θ 0, jetTuple volume (quarticDensity α) 2 θ 0⟫_ℝ *
        ⟪jetTuple volume (quarticDensity α) 2 θ 1, jetTuple volume (quarticDensity α) 2 θ 1⟫_ℝ -
        ⟪jetTuple volume (quarticDensity α) 2 θ 0,
          jetTuple volume (quarticDensity α) 2 θ 1⟫_ℝ ^ 2) •
        (w2 - T2.starProjection w2))⟫_ℝ = quarticCramerNormal α := by
    have hM := isRegularStatisticalModel_quartic α 2 θ
    have hT := isUnbiasedRegularEstimator_quartic α θ
    have hZη2 : ⟪z, jetLp volume (quarticDensity α) 2 θ⟫_ℝ =
        (3 / 4 : ℝ) * quarticMomentTwo α * (4 * quarticMeanOffset α + α) +
          (3 / 2 : ℝ) * α * quarticMeanOffset α ^ 2 := by
      dsimp only [z]
      rw [jetLp_eq_half_scoreImageLp_add_bellRemLp, inner_add_right, inner_smul_right,
        inner_ambientErrorLp_scoreImageLp_two_quartic,
        inner_ambientErrorLp_bellRemLp_two_quartic]
      ring
    have hWη1 : ⟪w2, jetLp volume (quarticDensity α) 1 θ⟫_ℝ =
        (3 / 2 : ℝ) * (4 * quarticMeanOffset α + α) := by
      dsimp only [w2]
      rw [jetLp_one_eq_half_scoreImageLp hM (by decide), inner_smul_right,
        inner_bellRemLp_two_scoreImageLp_one_quartic]
      ring
    dsimp only [T2]
    rw [starProjection_eq_of_eq_aq (jetSubspace_def _ _ 2 θ) w2,
      det_smul_sub_starProjection_pair (linearIndependent_jetTuple_quartic_two α θ) w2]
    simp only [jetTuple_apply, Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two,
      inner_sub_right, inner_smul_right, hWη1, hZη2]
    dsimp only [z, w2]
    simp only [inner_jetLp_one_self_quartic, inner_jetLp_two_self_quartic,
      inner_jetLp_one_two_quartic, inner_bellRemLp_two_jetLp_two_quartic,
      inner_ambientErrorLp_bellRemLp_two_quartic,
      inner_ambientErrorLp_jetLp_one hM (by decide) hT]
    unfold quarticCramerNormal; ring
  have hcramer_S : ⟪z,
      ((⟪scoreImageTuple volume (quarticDensity α) 2 θ 0,
          scoreImageTuple volume (quarticDensity α) 2 θ 0⟫_ℝ *
        ⟪scoreImageTuple volume (quarticDensity α) 2 θ 1,
          scoreImageTuple volume (quarticDensity α) 2 θ 1⟫_ℝ -
        ⟪scoreImageTuple volume (quarticDensity α) 2 θ 0,
          scoreImageTuple volume (quarticDensity α) 2 θ 1⟫_ℝ ^ 2) •
        (w2 - S2.starProjection w2))⟫_ℝ = quarticCramerScore α := by
    dsimp only [S2, z, w2]
    rw [starProjection_eq_of_eq_aq (scoreImageSubspace_def _ _ 2 θ),
      det_smul_sub_starProjection_pair (linearIndependent_scoreImageTuple_quartic_two α θ)]
    simp only [scoreImageTuple_apply, Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two,
      inner_sub_right, inner_smul_right, inner_scoreImageLp_one_self_quartic,
      inner_scoreImageLp_two_self_quartic, inner_scoreImageLp_one_two_quartic,
      inner_bellRemLp_two_scoreImageLp_one_quartic,
      inner_bellRemLp_two_scoreImageLp_two_quartic,
      inner_ambientErrorLp_bellRemLp_two_quartic,
      inner_ambientErrorLp_scoreImageLp_one_quartic,
      inner_ambientErrorLp_scoreImageLp_two_quartic]
    unfold quarticCramerScore; ring
  constructor
  · have hZw2_ne : ⟪z, w2 - T2.starProjection w2⟫_ℝ ≠ 0 := by
      intro h0; rw [inner_smul_right, h0, mul_zero] at hcramer_T; exact hphiN_ne hcramer_T.symm
    have hnorm_ne : ‖(augNormalSubspace volume (quarticDensity α) 2 θ).starProjection z‖ ^ 2 ≠
        0 := by
      rw [starProjection_eq_of_eq_aq (augNormalSubspace_two_eq_span_singleton _ _ θ) z,
        Submodule.norm_starProjection_span_singleton_sq]
      have hw_eq : bellRemNormal volume (quarticDensity α) 2 2 θ = w2 - T2.starProjection w2 := by
        rw [bellRemNormal_def]; exact T2.starProjection_orthogonal_val w2
      rw [hw_eq]
      have hw_ne : w2 - T2.starProjection w2 ≠ 0 := by
        intro hw0; rw [hw0, inner_zero_right] at hZw2_ne; exact hZw2_ne rfl
      exact div_ne_zero (pow_ne_zero 2 hZw2_ne) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))
    intro hp0; rw [hp0, norm_zero, zero_pow two_ne_zero] at hnorm_ne; exact hnorm_ne rfl
  · rw [augCurvBound_quartic_two_eq_add_residual]
    have hZwS_ne : ⟪z, w2 - S2.starProjection w2⟫_ℝ ≠ 0 := by
      intro h0; rw [inner_smul_right, h0, mul_zero] at hcramer_S; exact hphiS_ne hcramer_S.symm
    have hq_ne : w2 - S2.starProjection w2 ≠ 0 := by
      intro hq0; rw [hq0, inner_zero_right] at hZwS_ne; exact hZwS_ne rfl
    have hpos : 0 < ‖(ℝ ∙ (w2 - S2.starProjection w2)).starProjection z‖ ^ 2 := by
      rw [Submodule.norm_starProjection_span_singleton_sq]
      exact div_pos (sq_pos_of_ne_zero hZwS_ne) (sq_pos_of_pos (norm_pos_iff.mpr hq_ne))
    linarith

end AsymmetricQuarticOrderTwo

end Papers.arxiv_2509_17886
