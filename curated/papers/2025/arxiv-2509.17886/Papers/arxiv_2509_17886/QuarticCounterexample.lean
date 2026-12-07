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
public import Papers.arxiv_2509_17886.SymmetricQuartic

import Mathlib.MeasureTheory.Group.Integral

/-!
# Genuine-Carrier Counterexample to Unamended Strict-Improvement Criterion at Order Three

Verification on the symmetric quartic location model `symQuarticDensity` with
sample-observation estimator `symQuarticEst` at order $m = 3$ that all standing and stated
hypotheses of unamended Proposition `\label{prop:single-Naug-relations}` (`CRB.tex:864–875`) of
Sunder Ram Krishnan, *Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry
Perspective* (`CRB.tex`, `arXiv:2509.17886`) hold simultaneously —
model regularity, linear independence of both order-$3$ jet and score tuples, estimator unbiasedness
and regularity, $\mathrm{Proj}_{\mathcal{N}_3^{\mathrm{aug}}} \widetilde{Z}_0 \neq 0$, and
$\mathcal{N}_3^{\mathrm{aug}} \not\subseteq \widetilde{\mathcal{T}}_3$ — while equality
$\mathcal{C}_{\mathrm{aug}}^{(3)} = \mathcal{B}_{\mathrm{score}}^{(3)} = \mathrm{Var}_\theta[T]$
holds because $\widetilde{Z}_0 = \frac{1}{24} \widetilde{Y}_3 \in \widetilde{\mathcal{T}}_3
\setminus \mathcal{T}_3$.

## Main declarations

- `Papers.arxiv_2509_17886.ambientErrorLp_notMem_jetSubspace_symQuartic_three`,
  `Papers.arxiv_2509_17886.not_augNormalSubspace_le_scoreImageSubspace_symQuartic_three`,
  `Papers.arxiv_2509_17886.counterexample_prop_single_Naug_relations`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 4.1 (`\label{ex:sat3}`, `CRB.tex:665–749`) & Section 4.3
  (`\label{prop:single-Naug-relations}`, `CRB.tex:864–875`):
  `ambientErrorLp_notMem_jetSubspace_symQuartic_three`,
  `not_augNormalSubspace_le_scoreImageSubspace_symQuartic_three`,
  `counterexample_prop_single_Naug_relations`.

## Formalization Notes

In Section 4.3 (`\label{prop:single-Naug-relations}`, `CRB.tex:864–875`), the hypotheses
$\mathrm{Proj}_{\mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0 \neq 0$ and
$\mathcal{N}_m^{\mathrm{aug}} \not\subseteq \widetilde{\mathcal{T}}_m$ alone do not suffice for
strict inequality $\mathcal{C}_{\mathrm{aug}}^{(m)} > \mathcal{B}_{\mathrm{score}}^{(m)}$ when
$\mathrm{Proj}_{\mathcal{T}_m \oplus \mathcal{N}_m^{\mathrm{aug}}} \widetilde{Z}_0 \in
\widetilde{\mathcal{T}}_m$. `counterexample_prop_single_Naug_relations` demonstrates this at $m = 3$
on `symQuarticDensity` with `symQuarticEst`; exact and repaired sufficient criteria are formalized
in `Papers/arxiv_2509_17886/AugmentedNormal.lean` (`scoreImageBound_lt_augCurvBound_iff`,
`scoreImageBound_lt_augCurvBound_of_proj_mem`, `scoreImageBound_lt_augCurvBound_two_of_proj_mem`).
See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter Polynomial
open scoped InnerProductSpace Matrix Topology ENNReal Submodule

section CounterexamplePropSingleNaug

private theorem inner_lp_eq_integral_ce {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Lp ℝ 2 μ} {f g : Ω → ℝ} (hu : (u : Ω → ℝ) =ᵐ[μ] f) (hv : (v : Ω → ℝ) =ᵐ[μ] g) :
    ⟪u, v⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x hux hvx
  simp [hux, hvx, mul_comm]

private theorem starProjection_eq_of_eq_ce {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U V : Submodule ℝ H} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) (z : H) :
    U.starProjection z = V.starProjection z :=
  U.eq_starProjection_of_mem_of_inner_eq_zero (h ▸ V.starProjection_apply_mem z)
    fun w hw ↦ V.starProjection_inner_eq_zero z w (h ▸ hw)

private theorem scoreImageLp_symQuartic_three_eq_smul (θ : ℝ) :
    scoreImageLp volume symQuarticDensity 3 θ =
      (24 : ℝ) • ambientErrorLp volume symQuarticDensity symQuarticEst θ := by
  have hM := isRegularStatisticalModel_symQuartic 3 θ
  have hT := isUnbiasedRegularEstimator_symQuartic θ
  have h := congrArg hM.weightIsometry (scoreLp_symQuartic_three_eq_smul θ)
  rwa [weightIsometry_scoreLp hM (by decide) le_rfl, map_smul,
    weightIsometry_centeredErrorLp hM hT] at h

/-- In the symmetric quartic location model, the ambient estimation error $\widetilde{Z}_0$ does
not belong to the third-order jet subspace $\mathcal{T}_3(\theta)$ because every nonzero odd vector
in $\mathcal{T}_3(\theta)$ has polynomial degree $3$ or $9$, whereas $\widetilde{Z}_0$ has degree
$1$. -/
theorem ambientErrorLp_notMem_jetSubspace_symQuartic_three (θ : ℝ) :
    ambientErrorLp volume symQuarticDensity symQuarticEst θ ∉
      jetSubspace volume symQuarticDensity 3 θ := by
  intro hmem
  have hli := linearIndependent_jetTuple_symQuartic_three θ
  have hproj : (jetSubspace volume symQuarticDensity 3 θ).starProjection
      (ambientErrorLp volume symQuarticDensity symQuarticEst θ) =
      ambientErrorLp volume symQuarticDensity symQuarticEst θ :=
    (jetSubspace volume symQuarticDensity 3 θ).starProjection_eq_self_iff.mpr hmem
  rw [starProjection_eq_of_eq_ce (jetSubspace_def _ _ 3 θ),
    Submodule.starProjection_span_range_eq_sum hli] at hproj
  let a := Matrix.gramProjCoeff (jetTuple volume symQuarticDensity 3 θ)
    (ambientErrorLp volume symQuarticDensity symQuarticEst θ)
  let c : Fin 4 → ℝ := ![a 0, a 1, a 2, -1]
  let v : Fin 4 → Lp ℝ 2 volume :=
    ![jetLp volume symQuarticDensity 1 θ, jetLp volume symQuarticDensity 2 θ,
      jetLp volume symQuarticDensity 3 θ, ambientErrorLp volume symQuarticDensity symQuarticEst θ]
  let P : Fin 4 → ℝ[X] := ![2 * X ^ 3, C (-6) * X ^ 2 + 4 * X ^ 6,
    12 * X - 36 * X ^ 5 + 8 * X ^ 9, X]
  have hv : ∀ i : Fin 4, (v i : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity 0) θ x * (P i).eval (x - θ) := by
    intro i; fin_cases i
    · filter_upwards [coeFn_jetLp_symQuartic_one θ] with x hx
      simpa [v, P, symQuarticDensity_eq_quarticDensity_zero] using hx
    · filter_upwards [coeFn_jetLp_symQuartic_two θ] with x hx
      simpa [v, P, symQuarticDensity_eq_quarticDensity_zero] using hx
    · filter_upwards [coeFn_jetLp_symQuartic_three θ] with x hx
      simpa [v, P, symQuarticDensity_eq_quarticDensity_zero, sub_eq_add_neg] using hx
    · filter_upwards [coeFn_ambientErrorLp_quartic 0 θ] with x hx
      simpa [v, P, symQuarticDensity_eq_quarticDensity_zero,
        quarticLocationEst_zero_eq_symQuarticEst] using hx
  have hsum0 : ∑ i : Fin 4, c i • v i = 0 := by
    have hproj3 := hproj
    rw [Fin.sum_univ_three] at hproj3
    simp only [jetTuple_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add,
      one_add_one_eq_two, show (2 + 1 : ℕ) = 3 from rfl] at hproj3
    change a 0 • jetLp volume symQuarticDensity 1 θ +
        a 1 • jetLp volume symQuarticDensity 2 θ +
        a 2 • jetLp volume symQuarticDensity 3 θ =
      ambientErrorLp volume symQuarticDensity symQuarticEst θ at hproj3
    rw [Fin.sum_univ_four]
    simp only [c, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_one_smul]
    rw [hproj3, add_neg_cancel]
  have hP := polynomial_eq_zero_of_sum_lp_eq_zero hv hsum0
  rw [Fin.sum_univ_four] at hP
  have ha2 : a 2 = 0 := by
    have h9 := congrArg (fun q : ℝ[X] ↦ q.coeff 9) hP
    simp only [c, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_add, mul_sub, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero] at h9
    norm_num at h9; linarith
  have h1 := congrArg (fun q : ℝ[X] ↦ q.coeff 1) hP
  simp only [c, P, ha2, C_0, zero_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_zero] at h1
  norm_num at h1

private theorem linearIndependent_scoreImageTuple_symQuartic_three (θ : ℝ) :
    LinearIndependent ℝ (scoreImageTuple volume symQuarticDensity 3 θ) := by
  have hM := isRegularStatisticalModel_symQuartic 3 θ
  exact (linearIndependent_scoreTuple_iff_scoreImageTuple hM le_rfl).mp
    (linearIndependent_scoreTuple_symQuartic_three θ)

/-- In the symmetric quartic location model at order $m = 3$, the augmented normal subspace
$\mathcal{N}_3^{\mathrm{aug}}(\theta)$ is not contained in the score-image subspace
$\widetilde{\mathcal{T}}_3(\theta)$. -/
theorem not_augNormalSubspace_le_scoreImageSubspace_symQuartic_three (θ : ℝ) :
    ¬ augNormalSubspace volume symQuarticDensity 3 θ ≤
      scoreImageSubspace volume symQuarticDensity 3 θ := by
  let T3 := jetSubspace volume symQuarticDensity 3 θ
  let S3 := scoreImageSubspace volume symQuarticDensity 3 θ
  intro hle
  have hw2_mem : bellRemNormal volume symQuarticDensity 3 2 θ ∈ S3 :=
    hle (by rw [augNormalSubspace_def]; exact Submodule.subset_span ⟨2, ⟨le_rfl, by decide⟩, rfl⟩)
  let w2 := bellRemLp volume symQuarticDensity 2 θ
  have hproj_w2 : T3.starProjection w2 = (5 / 7 : ℝ) • jetLp volume symQuarticDensity 2 θ := by
    have hmem2 : (5 / 7 : ℝ) • jetLp volume symQuarticDensity 2 θ ∈ T3 := by
      dsimp only [T3]; rw [jetSubspace_def]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨1, by decide⟩, jetTuple_apply _ _ _ _ _⟩)
    refine T3.eq_starProjection_of_mem_of_inner_eq_zero hmem2 ?_
    intro u hu
    dsimp only [T3] at hu
    rw [jetSubspace_def] at hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu
    rintro _ ⟨i, rfl⟩
    rw [inner_sub_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    fin_cases i
    · have hM := isRegularStatisticalModel_quartic 0 2 θ
      have h1 : ⟪w2, jetLp volume symQuarticDensity 1 θ⟫_ℝ = 0 := by
        simp only [w2, symQuarticDensity_eq_quarticDensity_zero]
        rw [jetLp_one_eq_half_scoreImageLp hM (by decide), inner_smul_right,
          inner_bellRemLp_two_scoreImageLp_one_quartic, quarticMeanOffset_zero]
        ring
      have h2 : ⟪jetLp volume symQuarticDensity 2 θ, jetLp volume symQuarticDensity 1 θ⟫_ℝ = 0 := by
        rw [real_inner_comm, symQuarticDensity_eq_quarticDensity_zero]
        exact inner_jetLp_one_two_quartic 0 θ
      simp only [jetTuple_apply, zero_add]
      rw [h1, h2]; ring
    · simp only [jetTuple_apply, w2, symQuarticDensity_eq_quarticDensity_zero]
      rw [inner_bellRemLp_two_jetLp_two_quartic, inner_jetLp_two_self_quartic]
      ring
    · simp only [jetTuple_apply]
      have h1 : ⟪w2, jetLp volume symQuarticDensity 3 θ⟫_ℝ = 0 := by
        have hw_ae : (w2 : ℝ → ℝ) =ᵐ[volume]
            fun x ↦ sqrtDensity symQuarticDensity θ x * (4 * (x - θ) ^ 6) := by
          filter_upwards [coeFn_bellRemLp_quartic_two 0 θ] with x hx
          dsimp only [w2]
          rw [symQuarticDensity_eq_quarticDensity_zero, hx]; ring
        rw [inner_lp_eq_integral_ce hw_ae (coeFn_jetLp_symQuartic_three θ)]
        have hsh := integral_sub_right_eq_self (μ := volume)
          (fun u ↦ (Real.exp (-u ^ 4) / quarticPartFun 0) *
            (4 * u ^ 6 * (12 * u - 36 * u ^ 5 + 8 * u ^ 9))) θ
        refine ((integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hsh).trans
          (integral_odd_eq_zero fun u ↦ by ring_nf)
        have hnn : 0 ≤ symQuarticDensity θ x := by
          rw [symQuarticDensity_eq_quarticDensity_zero]; exact (quarticDensity_pos 0 θ x).le
        simp only [sqrtDensity_apply]
        calc
          (√(symQuarticDensity θ x) * (4 * (x - θ) ^ 6)) *
              (√(symQuarticDensity θ x) *
                (12 * (x - θ) - 36 * (x - θ) ^ 5 + 8 * (x - θ) ^ 9))
            = (√(symQuarticDensity θ x) * √(symQuarticDensity θ x)) *
                (4 * (x - θ) ^ 6 * (12 * (x - θ) - 36 * (x - θ) ^ 5 + 8 * (x - θ) ^ 9)) := by ring
          _ = (Real.exp (-(x - θ) ^ 4) / quarticPartFun 0) *
                (4 * (x - θ) ^ 6 * (12 * (x - θ) - 36 * (x - θ) ^ 5 + 8 * (x - θ) ^ 9)) := by
                rw [Real.mul_self_sqrt hnn, symQuarticDensity_apply]
      have h2 : ⟪jetLp volume symQuarticDensity 2 θ,
          jetLp volume symQuarticDensity 3 θ⟫_ℝ = 0 := by
        rw [inner_lp_eq_integral_ce (coeFn_jetLp_symQuartic_two θ) (coeFn_jetLp_symQuartic_three θ)]
        have hsh := integral_sub_right_eq_self (μ := volume)
          (fun u ↦ (Real.exp (-u ^ 4) / quarticPartFun 0) *
            ((-6 * u ^ 2 + 4 * u ^ 6) * (12 * u - 36 * u ^ 5 + 8 * u ^ 9))) θ
        refine ((integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hsh).trans
          (integral_odd_eq_zero fun u ↦ by ring_nf)
        have hnn : 0 ≤ symQuarticDensity θ x := by
          rw [symQuarticDensity_eq_quarticDensity_zero]; exact (quarticDensity_pos 0 θ x).le
        simp only [sqrtDensity_apply]
        calc
          (√(symQuarticDensity θ x) * (-6 * (x - θ) ^ 2 + 4 * (x - θ) ^ 6)) *
              (√(symQuarticDensity θ x) *
                (12 * (x - θ) - 36 * (x - θ) ^ 5 + 8 * (x - θ) ^ 9))
            = (√(symQuarticDensity θ x) * √(symQuarticDensity θ x)) *
                ((-6 * (x - θ) ^ 2 + 4 * (x - θ) ^ 6) *
                  (12 * (x - θ) - 36 * (x - θ) ^ 5 + 8 * (x - θ) ^ 9)) := by ring
          _ = (Real.exp (-(x - θ) ^ 4) / quarticPartFun 0) *
                ((-6 * (x - θ) ^ 2 + 4 * (x - θ) ^ 6) *
                  (12 * (x - θ) - 36 * (x - θ) ^ 5 + 8 * (x - θ) ^ 9)) := by
                rw [Real.mul_self_sqrt hnn, symQuarticDensity_apply]
      rw [h1, h2]; ring
  have hw2_perp_eq : bellRemNormal volume symQuarticDensity 3 2 θ =
      w2 - (5 / 7 : ℝ) • jetLp volume symQuarticDensity 2 θ := by
    rw [bellRemNormal_def, T3.starProjection_orthogonal_val w2, hproj_w2]
  have hliS := linearIndependent_scoreImageTuple_symQuartic_three θ
  have hS_sum : bellRemNormal volume symQuarticDensity 3 2 θ =
      ∑ i, Matrix.gramProjCoeff (scoreImageTuple volume symQuarticDensity 3 θ)
        (bellRemNormal volume symQuarticDensity 3 2 θ) i •
        scoreImageTuple volume symQuarticDensity 3 θ i := by
    rw [← Submodule.starProjection_span_range_eq_sum hliS,
      ← starProjection_eq_of_eq_ce (scoreImageSubspace_def _ _ 3 θ)]
    exact (S3.starProjection_eq_self_iff.mpr hw2_mem).symm
  let cS := Matrix.gramProjCoeff (scoreImageTuple volume symQuarticDensity 3 θ)
    (bellRemNormal volume symQuarticDensity 3 2 θ)
  let coeff : Fin 4 → ℝ := ![cS 0, cS 1, cS 2, -1]
  let vec : Fin 4 → Lp ℝ 2 volume :=
    ![scoreImageLp volume symQuarticDensity 1 θ, scoreImageLp volume symQuarticDensity 2 θ,
      scoreImageLp volume symQuarticDensity 3 θ, bellRemNormal volume symQuarticDensity 3 2 θ]
  let poly : Fin 4 → ℝ[X] := ![4 * X ^ 3, C (-12) * X ^ 2, 24 * X,
    C (8 / 7 : ℝ) * X ^ 6 + C (30 / 7 : ℝ) * X ^ 2]
  have hvec : ∀ i : Fin 4, (vec i : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity 0) θ x * (poly i).eval (x - θ) := by
    have hM := isRegularStatisticalModel_symQuartic 3 θ
    intro i; fin_cases i
    · filter_upwards [coeFn_scoreImageLp_quartic_one 0 θ] with x hx
      simpa [vec, poly, symQuarticDensity_eq_quarticDensity_zero] using hx
    · filter_upwards [coeFn_scoreImageLp_quartic_two 0 θ] with x hx
      simpa [vec, poly, symQuarticDensity_eq_quarticDensity_zero] using hx
    · filter_upwards [coeFn_scoreImageLp (hM.memLp_scoreImageFun (k := 3) (by decide) le_rfl)]
        with x hx
      change (scoreImageLp volume symQuarticDensity 3 θ : ℝ → ℝ) x =
        sqrtDensity (quarticDensity 0) θ x * (24 * X : ℝ[X]).eval (x - θ)
      rw [hx, scoreImageFun_apply, rawScore_symQuartic_three,
        symQuarticDensity_eq_quarticDensity_zero]
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]; ring
    · filter_upwards [Lp.coeFn_sub w2 ((5 / 7 : ℝ) • jetLp volume symQuarticDensity 2 θ),
        Lp.coeFn_smul (5 / 7 : ℝ) (jetLp volume symQuarticDensity 2 θ),
        coeFn_bellRemLp_quartic_two 0 θ, coeFn_jetLp_symQuartic_two θ] with x hsub hsm hw hj
      have hw' : (w2 : ℝ → ℝ) x = sqrtDensity (quarticDensity 0) θ x * (4 * (x - θ) ^ 6) := by
        dsimp only [w2]; rw [symQuarticDensity_eq_quarticDensity_zero, hw]; ring
      change (bellRemNormal volume symQuarticDensity 3 2 θ : ℝ → ℝ) x =
        sqrtDensity (quarticDensity 0) θ x *
          (C (8 / 7 : ℝ) * X ^ 6 + C (30 / 7 : ℝ) * X ^ 2 : ℝ[X]).eval (x - θ)
      rw [hw2_perp_eq, hsub, Pi.sub_apply, hsm, Pi.smul_apply, hj, hw']
      simp only [smul_eq_mul, symQuarticDensity_eq_quarticDensity_zero, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      ring
  have hsum0 : ∑ i : Fin 4, coeff i • vec i = 0 := by
    have hS3 := hS_sum
    rw [Fin.sum_univ_three] at hS3
    simp only [scoreImageTuple_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add,
      one_add_one_eq_two, show (2 + 1 : ℕ) = 3 from rfl] at hS3
    change bellRemNormal volume symQuarticDensity 3 2 θ =
      cS 0 • scoreImageLp volume symQuarticDensity 1 θ +
        cS 1 • scoreImageLp volume symQuarticDensity 2 θ +
        cS 2 • scoreImageLp volume symQuarticDensity 3 θ at hS3
    rw [Fin.sum_univ_four]
    simp only [coeff, vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_one_smul]
    rw [← hS3, add_neg_cancel]
  have hP := congrArg (fun q : ℝ[X] ↦ q.coeff 6)
    (polynomial_eq_zero_of_sum_lp_eq_zero hvec hsum0)
  rw [Fin.sum_univ_four] at hP
  simp only [poly, coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_zero] at hP
  norm_num at hP

/-- Standing-assumption-compliant counterexample on `symQuarticDensity` with `symQuarticEst` at
order $m = 3$: the model is regular, both order-$3$ jet and score tuples are linearly independent,
the estimator is unbiased and regular, $\mathrm{Proj}_{\mathcal{N}_3^{\mathrm{aug}}}
\widetilde{Z}_0 \neq 0$, and $\mathcal{N}_3^{\mathrm{aug}} \not\subseteq \widetilde{\mathcal{T}}_3$,
yet $\mathcal{C}_{\mathrm{aug}}^{(3)} = \mathcal{B}_{\mathrm{score}}^{(3)}$. -/
theorem counterexample_prop_single_Naug_relations (θ : ℝ) :
    IsRegularStatisticalModel volume symQuarticDensity 3 θ ∧
    LinearIndependent ℝ (jetTuple volume symQuarticDensity 3 θ) ∧
    LinearIndependent ℝ (scoreTuple volume symQuarticDensity 3 θ) ∧
    IsUnbiasedRegularEstimator volume symQuarticDensity θ symQuarticEst ∧
    (augNormalSubspace volume symQuarticDensity 3 θ).starProjection
      (ambientErrorLp volume symQuarticDensity symQuarticEst θ) ≠ 0 ∧
    ¬ augNormalSubspace volume symQuarticDensity 3 θ ≤
      scoreImageSubspace volume symQuarticDensity 3 θ ∧
    augCurvBound volume symQuarticDensity symQuarticEst 3 θ =
      scoreImageBound volume symQuarticDensity symQuarticEst 3 θ := by
  let T3 := jetSubspace volume symQuarticDensity 3 θ
  let N3 := augNormalSubspace volume symQuarticDensity 3 θ
  let S3 := scoreImageSubspace volume symQuarticDensity 3 θ
  let z := ambientErrorLp volume symQuarticDensity symQuarticEst θ
  have hN_le : N3 ≤ T3ᗮ := augNormalSubspace_le_orthogonal volume symQuarticDensity 3 θ
  let r := T3ᗮ.starProjection z
  have hr_eq : r = z - T3.starProjection z := T3.starProjection_orthogonal_val z
  have hr_ne : r ≠ 0 := by
    rw [hr_eq]; intro h0
    exact ambientErrorLp_notMem_jetSubspace_symQuartic_three θ
      (T3.starProjection_eq_self_iff.mp (sub_eq_zero.mp h0).symm)
  have hw3_eq : bellRemNormal volume symQuarticDensity 3 3 θ = (-12 : ℝ) • r := by
    rw [bellRemNormal_def, bellRemLp_def, scoreImageLp_symQuartic_three_eq_smul, smul_smul]
    have h12 : (1 / 2 : ℝ) * 24 = 12 := by norm_num
    rw [h12, map_sub, map_smul]
    have hjet_mem : jetLp volume symQuarticDensity 3 θ ∈ T3 := by
      dsimp only [T3]; rw [jetSubspace_def]
      exact Submodule.subset_span ⟨⟨2, by decide⟩, jetTuple_apply _ _ _ _ _⟩
    have hjet_orth : T3ᗮ.starProjection (jetLp volume symQuarticDensity 3 θ) = 0 :=
      (T3ᗮ.starProjection_apply_eq_zero_iff).mpr (T3.le_orthogonal_orthogonal hjet_mem)
    rw [hjet_orth, zero_sub, neg_smul]
  have hw3_mem : bellRemNormal volume symQuarticDensity 3 3 θ ∈ N3 := by
    dsimp only [N3]; rw [augNormalSubspace_def]
    exact Submodule.subset_span ⟨3, ⟨by decide, le_rfl⟩, rfl⟩
  have hr_mem : r ∈ N3 := by
    have h := N3.smul_mem (-1 / 12 : ℝ) hw3_mem
    rw [hw3_eq, smul_smul] at h; norm_num at h; exact h
  have hproj_r : N3.starProjection z = r := by
    rw [← Submodule.starProjection_sub_of_le_orthogonal hN_le z, ← hr_eq]
    exact N3.starProjection_eq_self_iff.mpr hr_mem
  have haug_eq : augCurvBound volume symQuarticDensity symQuarticEst 3 θ = ‖z‖ ^ 2 := by
    rw [augCurvBound_def, jetBound_def, hproj_r]
    exact (T3.norm_sq_eq_add_norm_sq_starProjection z).symm
  have hz_mem_S3 : z ∈ S3 := by
    have hz_eq :
        z = (1 / 24 : ℝ) • scoreImageTuple volume symQuarticDensity 3 θ ⟨2, by decide⟩ := by
      dsimp only [z]
      rw [scoreImageTuple_apply, show (⟨2, by decide⟩ : Fin 3).val + 1 = 3 from rfl,
        scoreImageLp_symQuartic_three_eq_smul, smul_smul]
      norm_num
    dsimp only [S3]; rw [hz_eq, scoreImageSubspace_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2, by decide⟩, rfl⟩)
  have hscore_eq : scoreImageBound volume symQuarticDensity symQuarticEst 3 θ = ‖z‖ ^ 2 := by
    rw [scoreImageBound_def, S3.starProjection_eq_self_iff.mpr hz_mem_S3]
  refine ⟨isRegularStatisticalModel_symQuartic 3 θ, linearIndependent_jetTuple_symQuartic_three θ,
    linearIndependent_scoreTuple_symQuartic_three θ, isUnbiasedRegularEstimator_symQuartic θ,
    ?_, not_augNormalSubspace_le_scoreImageSubspace_symQuartic_three θ,
    haug_eq.trans hscore_eq.symm⟩
  rw [hproj_r]; exact hr_ne

end CounterexamplePropSingleNaug

end Papers.arxiv_2509_17886
