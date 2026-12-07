module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Jalal Fadili, Jin Guo, Roy Y.
   He, "Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers",
   arXiv:2607.29525, https://arxiv.org/abs/2607.29525. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2607_29525.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Topology.FixedPoint.Kakutani
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Asymptotic Behavior of the MMSE Denoiser as Noise Vanishes

This module formalizes the vanishing-noise asymptotic analysis of the Gaussian MMSE denoiser from
Wolf, Fadili, Guo, and He (arXiv:2607.29525):

1. Weighted metric projections, closed-graph and Carathéodory compactness properties, weighted
   monotonicity, Kakutani–Minty surjectivity, and maximal monotonicity of the set-valued limit
   denoisers `limitDenoiser` and `weightedLimitDenoiser`.
2. Proposition 4.11 (`prop:limsigma`): isotropic vanishing noise `S_tilde = σ^2 • 1` as `σ → 0+`,
   including posterior concentration on sublevel sets, subsequential `W_p` convergence with cluster
   point supports in `metricProj μ.support z`, convergence of `mmseDenoiser` to `limitDenoiser`,
   and maximal monotonicity of `limitDenoiser` on `subspaceV P`.
3. Appendix B Proposition (`append:ssymptotic`, repaired): general anisotropic vanishing noise
   `S_tilde k → 0` with convergent normalized precision `Λ_k → Λ`, establishing posterior
   concentration, subsequential `W_p` convergence, convergence to `weightedLimitDenoiser Λ`,
   `Λ`-monotonicity, `I + D^{0,Λ}` surjectivity, and maximal `Λ`-monotonicity when `Pᵀ Λ P ≻ 0`.
-/

public section

namespace Papers.arxiv_2607_29525

open Filter MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal MatrixOrder

noncomputable section

/-! ### 1. Weighted Projections, Closed Graph, and Maximal Monotonicity -/

section Projections

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  have h := Matrix.toLin_mul
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis A B
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using LinearMap.congr_fun h u

private lemma toEuclideanLin_one_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma adjoint_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm

private lemma weightedInner_comm {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : Λ.PosSemidef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedInner Λ x y = weightedInner Λ y x := by
  have hT : Λᵀ = Λ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΛ.isHermitian.eq
  rw [weightedInner_apply, weightedInner_apply, ← LinearMap.adjoint_inner_left,
    adjoint_toEuclideanLin, hT, real_inner_comm]

private lemma continuous_weightedNorm {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (weightedNorm Λ) := by
  have hlin : Continuous Λ.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have hfun : weightedNorm Λ = fun x ↦ Real.sqrt ⟪x, Λ.toEuclideanLin x⟫ := by
    ext x
    rw [weightedNorm_apply, weightedInner_apply]
  rw [hfun]
  exact Real.continuous_sqrt.comp (continuous_id.inner hlin)

private lemma weightedDist_le_weightedNorm {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} {z x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    weightedDist Λ S z ≤ weightedNorm Λ (x - z) := by
  rw [weightedDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact weightedNorm_nonneg Λ _⟩ ⟨x, hx, rfl⟩

private lemma weightedDist_nonneg {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedDist Λ S z := by
  rw [weightedDist_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ weightedNorm_nonneg Λ _

private lemma weightedProj_nonempty_and_isCompact {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hSne : S.Nonempty)
    (z : EuclideanSpace ℝ (Fin n)) :
    (weightedProj Λ S z).Nonempty ∧ IsCompact (weightedProj Λ S z) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ weightedNorm Λ (x - z) :=
    (continuous_weightedNorm Λ).comp (continuous_id.sub continuous_const)
  obtain ⟨x₀, hx₀S, hx₀min⟩ := hS.exists_isMinOn hSne hcont.continuousOn
  have hx₀ : x₀ ∈ weightedProj Λ S z := by
    rw [mem_weightedProj_iff]
    refine ⟨hx₀S, le_antisymm ?_ (weightedDist_le_weightedNorm Λ hx₀S)⟩
    rw [weightedDist_def]
    exact le_csInf (hSne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hx₀min hy)
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) |
      weightedNorm Λ (x - z) = weightedDist Λ S z} :=
    isClosed_eq hcont continuous_const
  exact ⟨⟨x₀, hx₀⟩,
    hS.of_isClosed_subset (by rw [weightedProj_def]; exact hS.isClosed.inter hclosed)
      (fun _ hx ↦ (mem_weightedProj_iff _ _ _ _).mp hx |>.1)⟩

private lemma weightedNorm_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) v = ‖v‖ := by
  rw [weightedNorm_apply, weightedInner_apply, toEuclideanLin_one_apply,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]

private lemma weightedDist_one_eq_infDist {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSne : S.Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    weightedDist (1 : Matrix (Fin n) (Fin n) ℝ) S z = Metric.infDist z S := by
  apply le_antisymm
  · refine (Metric.le_infDist hSne).mpr fun x hx ↦ ?_
    simpa [dist_eq_norm, norm_sub_rev, weightedNorm_one] using
      weightedDist_le_weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) (z := z) hx
  · rw [weightedDist_def]
    refine le_csInf (hSne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [weightedNorm_one, norm_sub_rev, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hx

private lemma metricProj_eq_weightedProj_one {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSne : S.Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    metricProj S z = weightedProj (1 : Matrix (Fin n) (Fin n) ℝ) S z := by
  ext x
  rw [mem_metricProj_iff, mem_weightedProj_iff, weightedNorm_one,
    weightedDist_one_eq_infDist hSne z]

private lemma limitDenoiser_eq_weightedLimitDenoiser_one {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSne : S.Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    limitDenoiser S z = weightedLimitDenoiser (1 : Matrix (Fin n) (Fin n) ℝ) S z := by
  rw [limitDenoiser_def, weightedLimitDenoiser_def, metricProj_eq_weightedProj_one hSne z]

private lemma weightedProj_weightedMonotone {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ : Λ.PosSemidef) {S : Set (EuclideanSpace ℝ (Fin n))} {z z' x x' : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ weightedProj Λ S z) (hx' : x' ∈ weightedProj Λ S z') :
    0 ≤ weightedInner Λ (x' - x) (z' - z) := by
  rw [mem_weightedProj_iff] at hx hx'
  have h1 : weightedNorm Λ (x - z) ≤ weightedNorm Λ (x' - z) := by
    rw [hx.2]
    exact weightedDist_le_weightedNorm Λ hx'.1
  have h2 : weightedNorm Λ (x' - z') ≤ weightedNorm Λ (x - z') := by
    rw [hx'.2]
    exact weightedDist_le_weightedNorm Λ hx.1
  have hsq1 : weightedInner Λ (x - z) (x - z) ≤ weightedInner Λ (x' - z) (x' - z) := by
    rw [← sq_weightedNorm hΛ, ← sq_weightedNorm hΛ]
    exact sq_le_sq' (by linarith [weightedNorm_nonneg Λ (x - z), weightedNorm_nonneg Λ (x' - z)]) h1
  have hsq2 : weightedInner Λ (x' - z') (x' - z') ≤ weightedInner Λ (x - z') (x - z') := by
    rw [← sq_weightedNorm hΛ, ← sq_weightedNorm hΛ]
    exact sq_le_sq'
      (by linarith [weightedNorm_nonneg Λ (x' - z'), weightedNorm_nonneg Λ (x - z')]) h2
  have hexp : ∀ a b : EuclideanSpace ℝ (Fin n),
      weightedInner Λ (a - b) (a - b) =
        weightedInner Λ a a - 2 * weightedInner Λ a b + weightedInner Λ b b := by
    intro a b
    have hcomm := weightedInner_comm hΛ b a
    simp only [weightedInner_apply, map_sub, inner_sub_left, inner_sub_right] at hcomm ⊢
    linarith
  have hlin : weightedInner Λ (x' - x) (z' - z) =
      weightedInner Λ x' z' - weightedInner Λ x' z -
        weightedInner Λ x z' + weightedInner Λ x z := by
    simp only [weightedInner_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [hexp x z, hexp x' z] at hsq1
  rw [hexp x' z', hexp x z'] at hsq2
  linarith

/-- For any positive semidefinite matrix `Λ`, the weighted set-valued limit denoiser
`weightedLimitDenoiser Λ S` is `Λ`-monotone: `0 ≤ ⟨η' - η, Λ (z' - z)⟩`. -/
theorem weightedLimitDenoiser_weightedMonotone {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ : Λ.PosSemidef) (S : Set (EuclideanSpace ℝ (Fin n)))
    {z z' η η' : EuclideanSpace ℝ (Fin n)}
    (hη : η ∈ weightedLimitDenoiser Λ S z) (hη' : η' ∈ weightedLimitDenoiser Λ S z') :
    0 ≤ weightedInner Λ (η' - η) (z' - z) := by
  rw [weightedLimitDenoiser_def] at hη hη'
  have hstep1 : ∀ x ∈ weightedProj Λ S z, 0 ≤ weightedInner Λ (η' - x) (z' - z) := by
    intro x hx
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin n) |
        0 ≤ weightedInner Λ (y - x) (z' - z)} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      have hy₁' : 0 ≤ ⟪y₁ - x, Λ.toEuclideanLin (z' - z)⟫ := by
        simpa [weightedInner_apply] using hy₁
      have hy₂' : 0 ≤ ⟪y₂ - x, Λ.toEuclideanLin (z' - z)⟫ := by
        simpa [weightedInner_apply] using hy₂
      have hdecomp : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := by
        have hx1 : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
        rw [smul_sub, smul_sub]
        calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a • x + b • x) := by rw [hx1]
          _ = a • y₁ - a • x + (b • y₂ - b • x) := by abel
      change 0 ≤ weightedInner Λ (a • y₁ + b • y₂ - x) (z' - z)
      rw [hdecomp, weightedInner_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact add_nonneg (mul_nonneg ha hy₁') (mul_nonneg hb hy₂')
    exact convexHull_min (fun x' hx' ↦ weightedProj_weightedMonotone hΛ hx hx') hconv hη'
  have hconv2 : Convex ℝ {y : EuclideanSpace ℝ (Fin n) |
      0 ≤ weightedInner Λ (η' - y) (z' - z)} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hy₁' : 0 ≤ ⟪η' - y₁, Λ.toEuclideanLin (z' - z)⟫ := by
      simpa [weightedInner_apply] using hy₁
    have hy₂' : 0 ≤ ⟪η' - y₂, Λ.toEuclideanLin (z' - z)⟫ := by
      simpa [weightedInner_apply] using hy₂
    have hdecomp : η' - (a • y₁ + b • y₂) = a • (η' - y₁) + b • (η' - y₂) := by
      have hη1 : a • η' + b • η' = η' := by rw [← add_smul, hab, one_smul]
      rw [smul_sub, smul_sub]
      calc η' - (a • y₁ + b • y₂) = a • η' + b • η' - (a • y₁ + b • y₂) := by rw [hη1]
        _ = a • η' - a • y₁ + (b • η' - b • y₂) := by abel
    change 0 ≤ weightedInner Λ (η' - (a • y₁ + b • y₂)) (z' - z)
    rw [hdecomp, weightedInner_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonneg (mul_nonneg ha hy₁') (mul_nonneg hb hy₂')
  exact convexHull_min (fun x hx ↦ hstep1 x hx) hconv2 hη

private lemma mem_weightedProj_of_tendsto {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsClosed S)
    {zSeq xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {z x : EuclideanSpace ℝ (Fin n)}
    (hz : Tendsto zSeq atTop (𝓝 z)) (hx : Tendsto xSeq atTop (𝓝 x))
    (hmem : ∀ k, xSeq k ∈ weightedProj Λ S (zSeq k)) :
    x ∈ weightedProj Λ S z := by
  have hxS : x ∈ S := hS.mem_of_tendsto hx
    (Eventually.of_forall fun k ↦ ((mem_weightedProj_iff _ _ _ _).mp (hmem k)).1)
  rw [mem_weightedProj_iff]
  refine ⟨hxS, le_antisymm ?_ (weightedDist_le_weightedNorm Λ hxS)⟩
  rw [weightedDist_def]
  refine le_csInf ⟨weightedNorm Λ (x - z), x, hxS, rfl⟩ ?_
  rintro _ ⟨y, hyS, rfl⟩
  have hle : ∀ k, weightedNorm Λ (xSeq k - zSeq k) ≤ weightedNorm Λ (y - zSeq k) := by
    intro k
    rw [((mem_weightedProj_iff _ _ _ _).mp (hmem k)).2]
    exact weightedDist_le_weightedNorm Λ hyS
  have hlim1 : Tendsto (fun k ↦ weightedNorm Λ (xSeq k - zSeq k)) atTop
      (𝓝 (weightedNorm Λ (x - z))) :=
    ((continuous_weightedNorm Λ).tendsto (x - z)).comp (hx.sub hz)
  have hlim2 : Tendsto (fun k ↦ weightedNorm Λ (y - zSeq k)) atTop
      (𝓝 (weightedNorm Λ (y - z))) :=
    ((continuous_weightedNorm Λ).tendsto (y - z)).comp (tendsto_const_nhds.sub hz)
  exact le_of_tendsto_of_tendsto' hlim1 hlim2 hle

private lemma exists_fin_convex_comb {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ convexHull ℝ T) :
    ∃ (w : Fin (n + 1) → ℝ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ T) ∧ ∑ i, w i • p i = y := by
  classical
  obtain ⟨ι, _, z, w₀, hzs, hz, hw₀, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hy
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.1 h] at hw₁
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    have h1 := hz.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [finrank_euclideanSpace_fin] using h1
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Function.extend g w₀ 0, Function.extend g z fun _ ↦ z i₀, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [g.injective.extend_apply]
      exact (hw₀ i).le
    · rw [Function.extend_apply' _ _ _ hj]
      rfl
  · rw [← hw₁]
    exact (Fintype.sum_of_injective g g.injective w₀ (Function.extend g w₀ 0)
      (fun j hj ↦ Function.extend_apply' w₀ (0 : Fin (n + 1) → ℝ) j hj)
      fun i ↦ (g.injective.extend_apply w₀ 0 i).symm).symm
  · intro j
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [g.injective.extend_apply]
      exact hzs (mem_range_self i)
    · rw [Function.extend_apply' _ _ _ hj]
      exact hzs (mem_range_self i₀)
  · exact (Fintype.sum_of_injective g g.injective (fun i ↦ w₀ i • z i)
      (fun j ↦ Function.extend g w₀ 0 j • Function.extend g z (fun _ ↦ z i₀) j)
      (fun j hj ↦ by simp only [Function.extend_apply' w₀ (0 : Fin (n + 1) → ℝ) j hj,
        Pi.zero_apply, zero_smul])
      fun i ↦ by simp only [g.injective.extend_apply]).symm

private lemma mem_weightedLimitDenoiser_of_tendsto {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    {zSeq ηSeq : ℕ → EuclideanSpace ℝ (Fin n)} {z η : EuclideanSpace ℝ (Fin n)}
    (hz : Tendsto zSeq atTop (𝓝 z)) (hη : Tendsto ηSeq atTop (𝓝 η))
    (hmem : ∀ k, ηSeq k ∈ weightedLimitDenoiser Λ S (zSeq k)) :
    η ∈ weightedLimitDenoiser Λ S z := by
  have hcomb : ∀ k, ∃ (w : Fin (n + 1) → ℝ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ weightedProj Λ S (zSeq k)) ∧
        ∑ i, w i • p i = ηSeq k := fun k ↦ by
    have hk := hmem k
    rw [weightedLimitDenoiser_def] at hk
    exact exists_fin_convex_comb hk
  choose wSeq pSeq hw0 hw1 hpProj hsum using hcomb
  let simplex : Set (Fin (n + 1) → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hsimplex_compact : IsCompact simplex := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : simplex ⊆ Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1 := by
      intro w ⟨h0, h1⟩ i _
      refine ⟨h0 i, ?_⟩
      calc w i ≤ ∑ j : Fin (n + 1), w j :=
            Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
        _ = 1 := h1
    have hclosed : IsClosed simplex := by
      have heq : simplex =
          (⋂ i : Fin (n + 1), {w : Fin (n + 1) → ℝ | 0 ≤ w i}) ∩
            {w : Fin (n + 1) → ℝ | ∑ i, w i = 1} := by
        ext w
        simp [simplex]
      rw [heq]
      exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop : Continuous fun w : Fin (n + 1) → ℝ ↦ ∑ i, w i)
          continuous_const)
    exact hbox.of_isClosed_subset hclosed hsub
  have hp_compact : IsCompact (Set.univ.pi fun _ : Fin (n + 1) ↦ S) :=
    isCompact_univ_pi fun _ ↦ hS
  have hprod_compact : IsCompact (simplex ×ˢ (Set.univ.pi fun _ : Fin (n + 1) ↦ S)) :=
    hsimplex_compact.prod hp_compact
  have hmem_prod : ∀ k, (wSeq k, pSeq k) ∈ simplex ×ˢ (Set.univ.pi fun _ : Fin (n + 1) ↦ S) :=
    fun k ↦ ⟨⟨hw0 k, hw1 k⟩, fun i _ ↦ ((mem_weightedProj_iff _ _ _ _).mp (hpProj k i)).1⟩
  obtain ⟨⟨w, p⟩, ⟨⟨hw0', hw1'⟩, _⟩, φ, hφ, hlim⟩ := hprod_compact.tendsto_subseq hmem_prod
  have hp_lim : Tendsto (fun k ↦ pSeq (φ k)) atTop (𝓝 p) :=
    (continuous_snd.tendsto _).comp hlim
  have hp_proj : ∀ i, p i ∈ weightedProj Λ S z := fun i ↦
    mem_weightedProj_of_tendsto Λ hS.isClosed (hz.comp hφ.tendsto_atTop)
      ((continuous_apply i).tendsto p |>.comp hp_lim) (fun k ↦ hpProj (φ k) i)
  have hcont_comb : Continuous fun q : (Fin (n + 1) → ℝ) ×
      (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) ↦ ∑ i : Fin (n + 1), q.1 i • q.2 i := by
    fun_prop
  have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin (n + 1), wSeq (φ k) i • pSeq (φ k) i) atTop
      (𝓝 (∑ i : Fin (n + 1), w i • p i)) :=
    (hcont_comb.tendsto (w, p)).comp hlim
  have hη_lim : Tendsto (fun k ↦ ∑ i : Fin (n + 1), wSeq (φ k) i • pSeq (φ k) i) atTop (𝓝 η) := by
    have hcomp : Tendsto (fun k ↦ ηSeq (φ k)) atTop (𝓝 η) := hη.comp hφ.tendsto_atTop
    simpa [hsum] using hcomp
  have hη_eq : η = ∑ i : Fin (n + 1), w i • p i := tendsto_nhds_unique hη_lim hsum_lim
  rw [hη_eq, weightedLimitDenoiser_def]
  exact (convex_convexHull ℝ (weightedProj Λ S z)).sum_mem (fun i _ ↦ hw0' i) hw1'
    (fun i _ ↦ subset_convexHull ℝ _ (hp_proj i))

private lemma support_nonempty_of_isProbabilityMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] :
    μ.support.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 : μ Set.univ = 0 := by simpa [h] using Measure.measure_compl_support (μ := μ)
  simp at h1

private lemma mem_subspaceV_of_mem_weightedLimitDenoiser {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hV : SupportedInV P μ) {z u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ weightedLimitDenoiser Λ μ.support z) :
    u ∈ subspaceV P := by
  rw [weightedLimitDenoiser_def] at hu
  rw [supportedInV_iff] at hV
  exact hV (convexHull_mono (fun _ hx ↦ ((mem_weightedProj_iff _ _ _ _).mp hx).1) hu)

private lemma proj_eq_self_of_mem_subspaceV {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ subspaceV P) :
    P.toEuclideanLin (Pᵀ.toEuclideanLin u) = u := by
  rw [← toEuclideanLin_mul_apply]
  exact (mem_range_toEuclideanLin_iff_proj hP u).mp ((mem_subspaceV_iff P u).mp hu)

/-- Surjectivity of `I + weightedLimitDenoiser Λ μ.support` on `subspaceV P` via Kakutani's
fixed-point theorem, valid for any positive semidefinite matrix `Λ`. -/
theorem weightedLimitDenoiser_surjective_id_add {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hP : IsOrthonormalCols P) (hV : SupportedInV P μ)
    {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ subspaceV P) :
    ∃ z ∈ subspaceV P, ∃ b ∈ weightedLimitDenoiser Λ μ.support z, z + b = η := by
  have hSne : μ.support.Nonempty := support_nonempty_of_isProbabilityMeasure
  have hScomp : IsCompact μ.support := hX.isCompact_support
  let K : Set (EuclideanSpace ℝ (Fin r)) := Pᵀ.toEuclideanLin '' convexHull ℝ μ.support
  let Φ : EuclideanSpace ℝ (Fin r) → Set (EuclideanSpace ℝ (Fin r)) := fun b ↦
    Pᵀ.toEuclideanLin '' weightedLimitDenoiser Λ μ.support (η - P.toEuclideanLin b)
  have hKne : K.Nonempty := (hSne.mono (subset_convexHull ℝ μ.support)).image _
  have hKcomp : IsCompact K :=
    hX.isCompact_convexHull_support.image (LinearMap.continuous_of_finiteDimensional _)
  have hKconv : Convex ℝ K :=
    (convex_convexHull ℝ μ.support).linear_image Pᵀ.toEuclideanLin
  have hΦ_ne : ∀ b ∈ K, (Φ b).Nonempty := by
    intro b _
    obtain ⟨x₀, hx₀⟩ := (weightedProj_nonempty_and_isCompact Λ hScomp hSne _).1
    refine ⟨Pᵀ.toEuclideanLin x₀, x₀, ?_, rfl⟩
    rw [weightedLimitDenoiser_def]
    exact subset_convexHull ℝ _ hx₀
  have hΦ_conv : ∀ b ∈ K, Convex ℝ (Φ b) := fun b _ ↦ by
    change Convex ℝ
      (Pᵀ.toEuclideanLin '' weightedLimitDenoiser Λ μ.support (η - P.toEuclideanLin b))
    rw [weightedLimitDenoiser_def]
    exact (convex_convexHull ℝ _).linear_image Pᵀ.toEuclideanLin
  have hΦ_sub : ∀ b ∈ K, Φ b ⊆ K := by
    rintro b _ _ ⟨u, hu, rfl⟩
    rw [weightedLimitDenoiser_def] at hu
    have hsub : weightedProj Λ μ.support (η - P.toEuclideanLin b) ⊆ μ.support :=
      fun _ hx ↦ ((mem_weightedProj_iff _ _ _ _).mp hx).1
    exact ⟨u, convexHull_mono hsub hu, rfl⟩
  have hΦ_closed : HasClosedGraphOn K Φ := by
    rw [hasClosedGraphOn_iff_seq]
    intro bSeq ySeq b y _ _ _ _ hmem hb hy
    have hPy_mem : ∀ k,
        P.toEuclideanLin (ySeq k) ∈
          weightedLimitDenoiser Λ μ.support (η - P.toEuclideanLin (bSeq k)) := by
      intro k
      obtain ⟨u, hu, hu_eq⟩ := hmem k
      have huV : u ∈ subspaceV P := mem_subspaceV_of_mem_weightedLimitDenoiser hV hu
      rw [← hu_eq, proj_eq_self_of_mem_subspaceV hP huV]
      exact hu
    have hz_lim : Tendsto (fun k ↦ η - P.toEuclideanLin (bSeq k)) atTop
        (𝓝 (η - P.toEuclideanLin b)) :=
      tendsto_const_nhds.sub
        (((LinearMap.continuous_of_finiteDimensional P.toEuclideanLin).tendsto b).comp hb)
    have hPy_lim : Tendsto (fun k ↦ P.toEuclideanLin (ySeq k)) atTop (𝓝 (P.toEuclideanLin y)) :=
      ((LinearMap.continuous_of_finiteDimensional P.toEuclideanLin).tendsto y).comp hy
    have hPy : P.toEuclideanLin y ∈ weightedLimitDenoiser Λ μ.support (η - P.toEuclideanLin b) :=
      mem_weightedLimitDenoiser_of_tendsto Λ hScomp hz_lim hPy_lim hPy_mem
    exact ⟨P.toEuclideanLin y, hPy, toEuclideanLin_transpose_mul_self hP y⟩
  obtain ⟨b, _, hb_fix⟩ := exists_isKakutaniFixedPtOn_of_isCompact_of_convex
    hKne hKcomp hKconv hΦ_closed hΦ_ne hΦ_conv hΦ_sub
  obtain ⟨u, hu, hu_eq⟩ := hb_fix
  have huV : u ∈ subspaceV P := mem_subspaceV_of_mem_weightedLimitDenoiser hV hu
  have hPb : P.toEuclideanLin b = u := by
    rw [← hu_eq, proj_eq_self_of_mem_subspaceV hP huV]
  refine ⟨η - u, (subspaceV P).sub_mem hη huV, u, ?_, by abel⟩
  simpa [hPb] using hu

/-- Maximal monotonicity of the isotropic zero-noise limit denoiser `limitDenoiser μ.support`
on `V = range(P)` identified with `ℝ^r` via `P` (Proposition 4.11(ii), `prop:limsigma_claim2`). -/
theorem isMaximalMonotone_limitDenoiser {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hP : IsOrthonormalCols P)
    (hV : SupportedInV P μ) :
    MonotoneOperator.IsMaximalMonotone
      (fun w : EuclideanSpace ℝ (Fin r) ↦
        Pᵀ.toEuclideanLin '' limitDenoiser μ.support (P.toEuclideanLin w)) := by
  have hSne : μ.support.Nonempty := support_nonempty_of_isProbabilityMeasure
  have hmono : MonotoneOperator.IsSetMonotone
      (fun w : EuclideanSpace ℝ (Fin r) ↦
        Pᵀ.toEuclideanLin '' limitDenoiser μ.support (P.toEuclideanLin w)) := by
    rintro w w' u v ⟨η, hη, rfl⟩ ⟨η', hη', rfl⟩
    rw [limitDenoiser_eq_weightedLimitDenoiser_one hSne] at hη hη'
    have hηV : η ∈ subspaceV P := mem_subspaceV_of_mem_weightedLimitDenoiser hV hη
    have hη'V : η' ∈ subspaceV P := mem_subspaceV_of_mem_weightedLimitDenoiser hV hη'
    rw [← inner_toEuclideanLin_of_isOrthonormalCols hP, map_sub, map_sub,
      proj_eq_self_of_mem_subspaceV hP hηV, proj_eq_self_of_mem_subspaceV hP hη'V]
    have h1 := weightedLimitDenoiser_weightedMonotone (Λ := (1 : Matrix (Fin n) (Fin n) ℝ))
      Matrix.PosDef.one.posSemidef μ.support hη hη'
    rw [weightedInner_apply, toEuclideanLin_one_apply, real_inner_comm] at h1
    have h2 : ⟪P.toEuclideanLin w - P.toEuclideanLin w', η - η'⟫ =
        ⟪P.toEuclideanLin w' - P.toEuclideanLin w, η' - η⟫ := by
      rw [← neg_sub (P.toEuclideanLin w'), ← neg_sub η', inner_neg_left, inner_neg_right, neg_neg]
    linarith
  refine hmono.isMaximalMonotone_of_surjective_id_add fun ξ ↦ ?_
  obtain ⟨z, hzV, b, hb, hzb⟩ :=
    weightedLimitDenoiser_surjective_id_add (Λ := (1 : Matrix (Fin n) (Fin n) ℝ))
      hX hP hV (toEuclideanLin_mem_subspaceV P ξ)
  refine ⟨Pᵀ.toEuclideanLin z, b, ?_, ?_⟩
  · rw [limitDenoiser_eq_weightedLimitDenoiser_one hSne, proj_eq_self_of_mem_subspaceV hP hzV]
    exact hb
  · have hb_eq : b = P.toEuclideanLin ξ - z := eq_sub_of_add_eq' hzb
    rw [hb_eq, map_sub, toEuclideanLin_transpose_mul_self hP]

/-- Maximal `Λ`-monotonicity of `weightedLimitDenoiser Λ μ.support` in the `Λ`-Hilbert space
coordinates `w = R Pᵀ z`, where `R = √(Pᵀ Λ P)`, whenever `Pᵀ Λ P` is positive definite
(Appendix B, repaired `append:ssymptotic`). -/
theorem isMaximalMonotone_weightedLimitDenoiser {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hP : IsOrthonormalCols P) (hV : SupportedInV P μ)
    (hΛ : Λ.PosSemidef) (hΛ_pd : (Pᵀ * Λ * P).PosDef) :
    MonotoneOperator.IsMaximalMonotone
      (fun w : EuclideanSpace ℝ (Fin r) ↦
        (CFC.sqrt (Pᵀ * Λ * P)).toEuclideanLin ''
          (Pᵀ.toEuclideanLin ''
            weightedLimitDenoiser Λ μ.support
              (P.toEuclideanLin ((CFC.sqrt (Pᵀ * Λ * P))⁻¹.toEuclideanLin w)))) := by
  let R : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt (Pᵀ * Λ * P)
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR_symm : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian.eq
  have hR_sq : Rᵀ * R = Pᵀ * Λ * P := by
    have hmul : R * Rᵀ = Pᵀ * Λ * P := hΛ_pd.posSemidef.sqrt_mul_transpose_sqrt
    rw [hR_symm] at hmul ⊢
    exact hmul
  have hR_det : IsUnit R.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hsq : R.det * R.det = (Pᵀ * Λ * P).det := by
      rw [← hR_sq, Matrix.det_mul, Matrix.det_transpose]
    rw [h0, zero_mul] at hsq
    linarith [hΛ_pd.det_pos]
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det
  have hmono : MonotoneOperator.IsSetMonotone
      (fun w : EuclideanSpace ℝ (Fin r) ↦
        R.toEuclideanLin ''
          (Pᵀ.toEuclideanLin ''
            weightedLimitDenoiser Λ μ.support (P.toEuclideanLin (R⁻¹.toEuclideanLin w)))) := by
    rintro w w' u v ⟨_, ⟨η, hη, rfl⟩, rfl⟩ ⟨_, ⟨η', hη', rfl⟩, rfl⟩
    have hηV : η ∈ subspaceV P := mem_subspaceV_of_mem_weightedLimitDenoiser hV hη
    have hη'V : η' ∈ subspaceV P := mem_subspaceV_of_mem_weightedLimitDenoiser hV hη'
    have hPη : P.toEuclideanLin (Pᵀ.toEuclideanLin (η - η')) = η - η' := by
      rw [map_sub, map_sub, proj_eq_self_of_mem_subspaceV hP hηV,
        proj_eq_self_of_mem_subspaceV hP hη'V]
    have hww' : w - w' = R.toEuclideanLin (R⁻¹.toEuclideanLin (w - w')) := by
      rw [← toEuclideanLin_mul_apply, hR_mul_inv, toEuclideanLin_one_apply]
    have hinner : ⟪w - w', R.toEuclideanLin (Pᵀ.toEuclideanLin η) -
        R.toEuclideanLin (Pᵀ.toEuclideanLin η')⟫ =
        weightedInner Λ (η' - η)
          (P.toEuclideanLin (R⁻¹.toEuclideanLin w') - P.toEuclideanLin (R⁻¹.toEuclideanLin w)) := by
      rw [← map_sub, ← map_sub]
      conv_lhs => rw [hww']
      rw [← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin, ← toEuclideanLin_mul_apply,
        hR_sq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        ← LinearMap.adjoint_inner_left, adjoint_toEuclideanLin, Matrix.transpose_transpose,
        hPη, ← weightedInner_apply, weightedInner_comm hΛ, map_sub, map_sub]
      simp only [weightedInner_apply, map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [hinner]
    exact weightedLimitDenoiser_weightedMonotone hΛ μ.support hη hη'
  refine hmono.isMaximalMonotone_of_surjective_id_add fun ξ ↦ ?_
  let η : EuclideanSpace ℝ (Fin n) := P.toEuclideanLin (R⁻¹.toEuclideanLin ξ)
  obtain ⟨z, hzV, b, hb, hzb⟩ :=
    weightedLimitDenoiser_surjective_id_add (Λ := Λ) hX hP hV
      (toEuclideanLin_mem_subspaceV P (R⁻¹.toEuclideanLin ξ))
  refine ⟨R.toEuclideanLin (Pᵀ.toEuclideanLin z), Pᵀ.toEuclideanLin b, ⟨b, ?_, rfl⟩, ?_⟩
  · have harg :
        P.toEuclideanLin (R⁻¹.toEuclideanLin (R.toEuclideanLin (Pᵀ.toEuclideanLin z))) = z := by
      rw [← toEuclideanLin_mul_apply R⁻¹ R, hR_inv_mul, toEuclideanLin_one_apply,
        proj_eq_self_of_mem_subspaceV hP hzV]
    rwa [harg]
  · have hb_eq : b = η - z := eq_sub_of_add_eq' hzb
    rw [hb_eq, map_sub, toEuclideanLin_transpose_mul_self hP, map_sub,
      ← toEuclideanLin_mul_apply, hR_mul_inv, toEuclideanLin_one_apply]

end Projections

/-! ### 2. Wasserstein Compactness, Weak Convergence, and Tail Concentration Helpers -/

section WassersteinAndTails

private def toProbMeasure {n : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin n)))
    (h : IsProbabilityMeasure ρ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  ⟨ρ, h⟩

private lemma coe_toProbMeasure {n : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin n)))
    (h : IsProbabilityMeasure ρ) :
    ((toProbMeasure ρ h : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) = ρ :=
  rfl

private lemma posteriorMeasure_compl_support {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    posteriorMeasure P S_tilde μ z μ.supportᶜ = 0 := by
  rw [posteriorMeasure_def]
  exact withDensity_absolutelyContinuous _ _ Measure.measure_compl_support

private lemma posteriorMeasure_compl_X {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (S_tilde : Matrix (Fin r) (Fin r) ℝ) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hX : SupportsInCompact X M μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    posteriorMeasure P S_tilde μ z Xᶜ = 0 := by
  rw [posteriorMeasure_def]
  rw [supportsInCompact_iff] at hX
  exact withDensity_absolutelyContinuous _ _ hX.2.2.2

private lemma exists_subseq_wasserstein_tendsto {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} (hX : SupportsInCompact X M μ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (ν : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (hν_prob : ∀ k, IsProbabilityMeasure (ν k)) (hνX : ∀ k, ν k Xᶜ = 0) :
    ∃ (φ : ℕ → ℕ) (μ_bar : Measure (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧ IsProbabilityMeasure μ_bar ∧ μ_bar Xᶜ = 0 ∧
        Tendsto (fun k ↦ TauCeti.wassersteinEDist p (ν (φ k)) μ_bar) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have : ∀ k, IsProbabilityMeasure (ν k) := hν_prob
  rw [supportsInCompact_iff] at hX
  have hfm : ∀ k, TauCeti.HasFiniteMoment p
      ((toProbMeasure (ν k) (hν_prob k) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n))) := fun k ↦ by
    rw [coe_toProbMeasure]
    exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 hX.1.isBounded
      (ae_iff.mpr (by simpa [Set.compl_def] using hνX k))
  let v : ℕ → TauCeti.WassersteinSpace p (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ TauCeti.WassersteinSpace.mk (toProbMeasure (ν k) (hν_prob k)) (hfm k)
  have hcomp : IsCompact (closure (range v)) := by
    rw [TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le
      hp_top (0 : EuclideanSpace ℝ (Fin n))]
    intro ε _
    let R : ℝ≥0 := ⟨M + 1, by linarith [hX.2.1]⟩
    refine ⟨R, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hsub : {y : EuclideanSpace ℝ (Fin n) | R ≤ nndist (0 : EuclideanSpace ℝ (Fin n)) y} ⊆
        Xᶜ := by
      intro y hy hyX
      have hnorm : ‖y‖ ≤ M := hX.2.2.1 y hyX
      have hy' : (R : ℝ) ≤ (nndist (0 : EuclideanSpace ℝ (Fin n)) y : ℝ) := NNReal.coe_le_coe.mpr hy
      have hy'' : M + 1 ≤ ‖y‖ := by
        rw [coe_nndist, dist_zero_left] at hy'
        exact hy'
      linarith
    have hnull : ((v k : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n)))
        {y : EuclideanSpace ℝ (Fin n) | R ≤ nndist (0 : EuclideanSpace ℝ (Fin n)) y} = 0 := by
      dsimp only [v]
      rw [TauCeti.WassersteinSpace.coe_mk, coe_toProbMeasure]
      exact measure_mono_null hsub (hνX k)
    rw [setLIntegral_measure_zero _ _ hnull]
    exact bot_le
  obtain ⟨ρ_bar, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  refine ⟨φ, ((ρ_bar : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Measure _),
    hφ, inferInstance, ?_, ?_⟩
  · have hweak : Tendsto (fun k ↦ (v (φ k) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
        atTop (𝓝 (ρ_bar : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :=
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto ρ_bar).comp hlim
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak
      hX.1.isClosed.isOpen_compl
    have hzero : ∀ k, ((v (φ k) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n))) Xᶜ = 0 := fun k ↦ by
      dsimp only [v]
      rw [TauCeti.WassersteinSpace.coe_mk, coe_toProbMeasure]
      exact hνX (φ k)
    simp_rw [hzero] at hle
    rw [liminf_const] at hle
    exact le_antisymm hle bot_le
  · have hdist : Tendsto (fun k ↦ dist (v (φ k)) ρ_bar) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hlim
    have hed : Tendsto (fun k ↦ ENNReal.ofReal (dist (v (φ k)) ρ_bar)) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hdist
    have heq : ∀ k, ENNReal.ofReal (dist (v (φ k)) ρ_bar) =
        TauCeti.wassersteinEDist p (ν (φ k))
          ((ρ_bar : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Measure _) := fun k ↦ by
      rw [← edist_dist, TauCeti.WassersteinSpace.edist_def]
      dsimp only [v]
      rw [TauCeti.WassersteinSpace.coe_mk, coe_toProbMeasure]
    simp_rw [heq] at hed
    exact hed

private lemma tendsto_probabilityMeasure_of_tendsto_wassersteinEDist {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (ν : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (hν_prob : ∀ k, IsProbabilityMeasure (ν k)) (hνX : ∀ k, ν k Xᶜ = 0)
    (μ_bar : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ_bar]
    (hlim : Tendsto (fun k ↦ TauCeti.wassersteinEDist p (ν k) μ_bar) atTop (𝓝 0)) :
    Tendsto (fun k ↦ toProbMeasure (ν k) (hν_prob k))
      atTop (𝓝 (toProbMeasure μ_bar inferInstance)) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have : ∀ k, IsProbabilityMeasure (ν k) := hν_prob
  rw [supportsInCompact_iff] at hX
  have hfm_raw : ∀ k, TauCeti.HasFiniteMoment p (ν k) := fun k ↦
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 hX.1.isBounded
      (ae_iff.mpr (by simpa [Set.compl_def] using hνX k))
  have hfm : ∀ k, TauCeti.HasFiniteMoment p
      ((toProbMeasure (ν k) (hν_prob k) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n))) := fun k ↦ by
    rw [coe_toProbMeasure]
    exact hfm_raw k
  have hev : ∀ᶠ k in atTop, TauCeti.wassersteinEDist p (ν k) μ_bar < ⊤ :=
    hlim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  obtain ⟨k₀, hk₀⟩ := hev.exists
  have hfm_bar : TauCeti.HasFiniteMoment p
      ((toProbMeasure μ_bar inferInstance : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [coe_toProbMeasure]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hfm_raw k₀)).mpr (ne_of_lt hk₀)
  let v : ℕ → TauCeti.WassersteinSpace p (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ TauCeti.WassersteinSpace.mk (toProbMeasure (ν k) (hν_prob k)) (hfm k)
  let ρ_bar : TauCeti.WassersteinSpace p (EuclideanSpace ℝ (Fin n)) :=
    TauCeti.WassersteinSpace.mk (toProbMeasure μ_bar inferInstance) hfm_bar
  have hv_lim : Tendsto v atTop (𝓝 ρ_bar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have htoReal : Tendsto (fun k ↦ (TauCeti.wassersteinEDist p (ν k) μ_bar).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    have heq : ∀ k, (TauCeti.wassersteinEDist p (ν k) μ_bar).toReal = dist (v k) ρ_bar := by
      intro k
      rw [TauCeti.WassersteinSpace.dist_def]
      dsimp only [v, ρ_bar]
      rw [TauCeti.WassersteinSpace.coe_mk, TauCeti.WassersteinSpace.coe_mk, coe_toProbMeasure,
        coe_toProbMeasure]
    simpa [heq] using htoReal
  have hweak := (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto ρ_bar).comp hv_lim
  have heq_v : ∀ k, (v k : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) =
      toProbMeasure (ν k) (hν_prob k) := fun k ↦ TauCeti.WassersteinSpace.coe_mk _ _
  have heq_bar : (ρ_bar : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) =
      toProbMeasure μ_bar inferInstance := TauCeti.WassersteinSpace.coe_mk _ _
  simpa [Function.comp_def, heq_v, heq_bar] using hweak

private lemma support_subset_weightedProj_of_sublevel_tendsto_zero {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (ν : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (hν_prob : ∀ k, IsProbabilityMeasure (ν k)) (hνS : ∀ k, ν k μ.supportᶜ = 0)
    (μ_bar : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ_bar]
    (hweak : Tendsto (fun k ↦ toProbMeasure (ν k) (hν_prob k))
      atTop (𝓝 (toProbMeasure μ_bar inferInstance)))
    (htail : ∀ ε > 0, Tendsto (fun k ↦ ν k
      (μ.support \ {x ∈ μ.support |
        weightedNorm Λ (x - z) ^ 2 ≤ weightedDist Λ μ.support z ^ 2 + ε})) atTop (𝓝 0)) :
    μ_bar.support ⊆ weightedProj Λ μ.support z := by
  have hnull_compl : ∀ ε > 0, μ_bar {x ∈ μ.support |
      weightedNorm Λ (x - z) ^ 2 ≤ weightedDist Λ μ.support z ^ 2 + ε}ᶜ = 0 := by
    intro ε hε
    let U : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ μ.support |
      weightedNorm Λ (x - z) ^ 2 ≤ weightedDist Λ μ.support z ^ 2 + ε}
    have hU_closed : IsClosed U :=
      Measure.isClosed_support.inter
        (isClosed_le (((continuous_weightedNorm Λ).comp (continuous_id.sub continuous_const)).pow 2)
          continuous_const)
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hU_closed.isOpen_compl
    have hsub : ∀ k, ν k Uᶜ ≤ ν k (μ.support \ U) := by
      intro k
      calc ν k Uᶜ ≤ ν k ((μ.support \ U) ∪ μ.supportᶜ) :=
            measure_mono fun x hx ↦ by
              by_cases hxs : x ∈ μ.support
              · exact Or.inl ⟨hxs, hx⟩
              · exact Or.inr hxs
        _ ≤ ν k (μ.support \ U) + ν k μ.supportᶜ := measure_union_le _ _
        _ = ν k (μ.support \ U) := by rw [hνS k, add_zero]
    have hUc_lim : Tendsto (fun k ↦ ν k Uᶜ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail ε hε)
        (fun _ ↦ bot_le) hsub
    have hliminf : liminf (fun k ↦ ν k Uᶜ) atTop = 0 := hUc_lim.liminf_eq
    change μ_bar Uᶜ = 0
    exact le_antisymm (hle.trans hliminf.le) bot_le
  intro x hx_bar
  by_contra hx_notProj
  rw [mem_weightedProj_iff] at hx_notProj
  by_cases hxS : x ∈ μ.support
  · have hne : weightedNorm Λ (x - z) ≠ weightedDist Λ μ.support z := fun h ↦ hx_notProj ⟨hxS, h⟩
    have hle : weightedDist Λ μ.support z ≤ weightedNorm Λ (x - z) :=
      weightedDist_le_weightedNorm Λ hxS
    have hlt : weightedDist Λ μ.support z < weightedNorm Λ (x - z) := lt_of_le_of_ne hle hne.symm
    have hsq : weightedDist Λ μ.support z ^ 2 < weightedNorm Λ (x - z) ^ 2 :=
      sq_lt_sq' (by linarith [weightedDist_nonneg Λ μ.support z, weightedNorm_nonneg Λ (x - z)]) hlt
    set ε := (weightedNorm Λ (x - z) ^ 2 - weightedDist Λ μ.support z ^ 2) / 2 with hε_def
    have hε : 0 < ε := by linarith [hε_def]
    let U : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ μ.support |
      weightedNorm Λ (y - z) ^ 2 ≤ weightedDist Λ μ.support z ^ 2 + ε}
    have hU_closed : IsClosed U :=
      Measure.isClosed_support.inter
        (isClosed_le (((continuous_weightedNorm Λ).comp (continuous_id.sub continuous_const)).pow 2)
          continuous_const)
    have hxUc : x ∈ Uᶜ := by
      intro hmem
      have h1 : weightedNorm Λ (x - z) ^ 2 ≤ weightedDist Λ μ.support z ^ 2 + ε := hmem.2
      linarith [hε_def]
    exact (Measure.notMem_support_iff_exists.mpr
      ⟨Uᶜ, hU_closed.isOpen_compl.mem_nhds hxUc, hnull_compl ε hε⟩) hx_bar
  · let U : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ μ.support |
      weightedNorm Λ (y - z) ^ 2 ≤ weightedDist Λ μ.support z ^ 2 + 1}
    have hU_closed : IsClosed U :=
      Measure.isClosed_support.inter
        (isClosed_le (((continuous_weightedNorm Λ).comp (continuous_id.sub continuous_const)).pow 2)
          continuous_const)
    have hxUc : x ∈ Uᶜ := fun hmem ↦ hxS hmem.1
    exact (Measure.notMem_support_iff_exists.mpr
      ⟨Uᶜ, hU_closed.isOpen_compl.mem_nhds hxUc, hnull_compl 1 zero_lt_one⟩) hx_bar

private lemma tendsto_integral_id_of_tendsto_probabilityMeasure {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hX : SupportsInCompact X M μ) (ν : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (hν_prob : ∀ k, IsProbabilityMeasure (ν k)) (hνX : ∀ k, ν k Xᶜ = 0)
    (μ_bar : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ_bar]
    (hμ_barX : μ_bar Xᶜ = 0)
    (hweak : Tendsto (fun k ↦ toProbMeasure (ν k) (hν_prob k))
      atTop (𝓝 (toProbMeasure μ_bar inferInstance))) :
    Tendsto (fun k ↦ ∫ x, x ∂(ν k)) atTop (𝓝 (∫ x, x ∂μ_bar)) := by
  have : ∀ k, IsProbabilityMeasure (ν k) := hν_prob
  rw [supportsInCompact_iff] at hX
  have hint : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ρ],
      ρ Xᶜ = 0 → Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) ρ := fun ρ _ hρX ↦
    Integrable.mono' (integrable_const M) aestronglyMeasurable_id
      ((ae_iff.mpr (by simpa [Set.compl_def] using hρX)).mono fun x hx ↦ hX.2.2.1 x hx)
  have hcoord : ∀ i : Fin n,
      Tendsto (fun k ↦ (∫ x, x ∂(ν k)) i) atTop (𝓝 ((∫ x, x ∂μ_bar) i)) := by
    intro i
    let f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x ↦ max (-M) (min M (x i)),
          continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 _ i))⟩
        (2 * M) (fun x y ↦ by
          rw [Real.dist_eq]
          have h1 : ∀ u : EuclideanSpace ℝ (Fin n), |max (-M) (min M (u i))| ≤ M := fun u ↦ by
            rw [abs_le]
            exact ⟨le_max_left _ _, max_le (by linarith [hX.2.1]) (min_le_left _ _)⟩
          have htri : |max (-M) (min M (x i)) - max (-M) (min M (y i))| ≤
              |max (-M) (min M (x i))| + |max (-M) (min M (y i))| := abs_sub _ _
          have hx1 := h1 x
          have hy1 := h1 y
          change |max (-M) (min M (x i)) - max (-M) (min M (y i))| ≤ 2 * M
          linarith)
    have heq_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ρ],
        ρ Xᶜ = 0 → (∫ x, x ∂ρ) i = ∫ x, f x ∂ρ := by
      intro ρ _ hρX
      have hproj : (∫ x, x ∂ρ) i = ∫ x, x i ∂ρ := by
        simpa using
          ((EuclideanSpace.proj i).integral_comp_comm (hint ρ hρX)).symm
      rw [hproj]
      refine integral_congr_ae
        ((ae_iff.mpr (by simpa [Set.compl_def] using hρX)).mono fun x hx ↦ ?_)
      have hxi : |x i| ≤ M := le_trans (PiLp.norm_apply_le x i) (hX.2.2.1 x hx)
      rw [abs_le] at hxi
      change x i = max (-M) (min M (x i))
      rw [min_eq_right hxi.2, max_eq_right hxi.1]
    simp_rw [heq_int (ν _) (hνX _), heq_int μ_bar hμ_barX]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f
  have hpi : Tendsto (fun k ↦ (EuclideanSpace.equiv (Fin n) ℝ) (∫ x, x ∂(ν k))) atTop
      (𝓝 ((EuclideanSpace.equiv (Fin n) ℝ) (∫ x, x ∂μ_bar))) :=
    tendsto_pi_nhds.mpr hcoord
  have hback :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto _).comp hpi
  simpa [Function.comp_def] using hback

private lemma tendsto_infDist_weightedLimitDenoiser_of_sublevel_tendsto_zero {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (ν : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (hν_prob : ∀ k, IsProbabilityMeasure (ν k)) (hνS : ∀ k, ν k μ.supportᶜ = 0)
    (htail : ∀ ε > 0, Tendsto (fun k ↦ ν k
      (μ.support \ {x ∈ μ.support |
        weightedNorm Λ (x - z) ^ 2 ≤ weightedDist Λ μ.support z ^ 2 + ε})) atTop (𝓝 0)) :
    Tendsto (fun k ↦ Metric.infDist (∫ x, x ∂(ν k)) (weightedLimitDenoiser Λ μ.support z))
      atTop (𝓝 0) := by
  have hνX : ∀ k, ν k Xᶜ = 0 := fun k ↦
    measure_mono_null (compl_subset_compl.mpr hX.support_subset) (hνS k)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop,
      δ ≤ Metric.infDist (∫ x, x ∂(ν k)) (weightedLimitDenoiser Λ μ.support z) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨k, hkN, hk⟩ := hfreq N
    refine ⟨k, hkN, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk
    exact hk
  obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop hfreq'
  obtain ⟨φ, μ_bar, hφ_mono, hμ_bar_prob, hμ_barX, hW1⟩ :=
    exists_subseq_wasserstein_tendsto hX (p := 1) le_rfl ENNReal.one_ne_top
      (fun k ↦ ν (ψ k)) (fun k ↦ hν_prob (ψ k)) (fun k ↦ hνX (ψ k))
  have : IsProbabilityMeasure μ_bar := hμ_bar_prob
  let τ : ℕ → ℕ := ψ ∘ φ
  have hτ_mono : StrictMono τ := hψ_mono.comp hφ_mono
  have hweak : Tendsto (fun k ↦ toProbMeasure (ν (τ k)) (hν_prob (τ k))) atTop
      (𝓝 (toProbMeasure μ_bar inferInstance)) :=
    tendsto_probabilityMeasure_of_tendsto_wassersteinEDist hX le_rfl
      (fun k ↦ ν (τ k)) (fun k ↦ hν_prob (τ k)) (fun k ↦ hνX (τ k)) μ_bar hW1
  have hsupp : μ_bar.support ⊆ weightedProj Λ μ.support z :=
    support_subset_weightedProj_of_sublevel_tendsto_zero Λ z
      (fun k ↦ ν (τ k)) (fun k ↦ hν_prob (τ k)) (fun k ↦ hνS (τ k)) μ_bar hweak
      (fun ε hε ↦ (htail ε hε).comp hτ_mono.tendsto_atTop)
  have hmean_mem : ∫ x, x ∂μ_bar ∈ weightedLimitDenoiser Λ μ.support z := by
    have hSne : μ.support.Nonempty := support_nonempty_of_isProbabilityMeasure
    have hPcomp : IsCompact (weightedProj Λ μ.support z) :=
      (weightedProj_nonempty_and_isCompact Λ hX.isCompact_support hSne z).2
    have hae : ∀ᵐ x ∂μ_bar, x ∈ μ_bar.support := ae_iff.mpr Measure.measure_compl_support
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) μ_bar := by
      rw [supportsInCompact_iff] at hX
      exact Integrable.mono' (integrable_const M) aestronglyMeasurable_id
        ((ae_iff.mpr (by simpa [Set.compl_def] using hμ_barX)).mono fun x hx ↦ hX.2.2.1 x hx)
    rw [weightedLimitDenoiser_def]
    exact (convex_convexHull ℝ _).integral_mem hPcomp.convexHull.isClosed
      (hae.mono fun x hx ↦ subset_convexHull ℝ _ (hsupp hx)) hint
  have hint_lim : Tendsto (fun k ↦ ∫ x, x ∂(ν (τ k))) atTop (𝓝 (∫ x, x ∂μ_bar)) :=
    tendsto_integral_id_of_tendsto_probabilityMeasure hX
      (fun k ↦ ν (τ k)) (fun k ↦ hν_prob (τ k)) (fun k ↦ hνX (τ k)) μ_bar hμ_barX hweak
  have hdist_lim : Tendsto (fun k ↦ dist (∫ x, x ∂(ν (τ k))) (∫ x, x ∂μ_bar)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hint_lim
  obtain ⟨k, hk⟩ := (hdist_lim.eventually (Iio_mem_nhds hδ_pos)).exists
  have hle : Metric.infDist (∫ x, x ∂(ν (τ k))) (weightedLimitDenoiser Λ μ.support z) ≤
      dist (∫ x, x ∂(ν (τ k))) (∫ x, x ∂μ_bar) :=
    Metric.infDist_le_dist_of_mem hmean_mem
  have hge : δ ≤ Metric.infDist (∫ x, x ∂(ν (τ k))) (weightedLimitDenoiser Λ μ.support z) :=
    hψ (φ k)
  linarith

private lemma posteriorMeasure_compl_sublevel_le_exp {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hS : S_tilde.PosDef)
    (z : EuclideanSpace ℝ (Fin n)) {α ε δ η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (happrox : ∀ x ∈ μ.support,
      |weightedInner (precisionOp P S_tilde) (z - x) (z - x) -
        α * weightedNorm Λ (x - z) ^ 2| ≤ α * δ) :
    posteriorMeasure P S_tilde μ z
      (μ.support \ {x ∈ μ.support |
        weightedNorm Λ (x - z) ^ 2 ≤ weightedDist Λ μ.support z ^ 2 + ε}) ≤
      ENNReal.ofReal
        (Real.exp (-(α * (ε - 2 * δ - η) / 2)) /
          μ.real {x ∈ μ.support |
            weightedNorm Λ (x - z) ^ 2 < weightedDist Λ μ.support z ^ 2 + η}) := by
  have hSne : μ.support.Nonempty := support_nonempty_of_isProbabilityMeasure
  let d := weightedDist Λ μ.support z
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ μ.support | weightedNorm Λ (x - z) ^ 2 ≤ d ^ 2 + ε}
  let A : Set (EuclideanSpace ℝ (Fin n)) := μ.support \ U
  let O : Set (EuclideanSpace ℝ (Fin n)) := {x | weightedNorm Λ (x - z) ^ 2 < d ^ 2 + η}
  let K : Set (EuclideanSpace ℝ (Fin n)) := μ.support ∩ O
  have hcont_h2 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ weightedNorm Λ (x - z) ^ 2 :=
    ((continuous_weightedNorm Λ).comp (continuous_id.sub continuous_const)).pow 2
  have hA_meas : MeasurableSet A :=
    Measure.isClosed_support.measurableSet.diff
      (Measure.isClosed_support.inter (isClosed_le hcont_h2 continuous_const)).measurableSet
  have hO_open : IsOpen O := isOpen_lt hcont_h2 continuous_const
  have hK_meas : MeasurableSet K :=
    Measure.isClosed_support.measurableSet.inter hO_open.measurableSet
  have hK_pos : 0 < μ.real K := by
    obtain ⟨x₀, hx₀⟩ := (weightedProj_nonempty_and_isCompact Λ hX.isCompact_support hSne z).1
    rw [mem_weightedProj_iff] at hx₀
    have hx₀O : x₀ ∈ O := by
      change weightedNorm Λ (x₀ - z) ^ 2 < d ^ 2 + η
      rw [hx₀.2]
      linarith
    have hO_ne_zero : μ O ≠ 0 := fun h0 ↦
      (Measure.notMem_support_iff_exists.mpr ⟨O, hO_open.mem_nhds hx₀O, h0⟩) hx₀.1
    have hμK_eq : μ K = μ O := by
      apply le_antisymm (measure_mono inter_subset_right)
      calc μ O ≤ μ (K ∪ μ.supportᶜ) :=
            measure_mono fun x hx ↦ by
              by_cases hxs : x ∈ μ.support
              · exact Or.inl ⟨hxs, hx⟩
              · exact Or.inr hxs
        _ ≤ μ K + μ μ.supportᶜ := measure_union_le _ _
        _ = μ K := by rw [Measure.measure_compl_support, add_zero]
    have hK_ne_zero : μ K ≠ 0 := by rwa [hμK_eq]
    exact ENNReal.toReal_pos hK_ne_zero (measure_ne_top μ K)
  have hp_pos : 0 < marginalDensity P S_tilde μ z := by
    rw [supportsInCompact_iff] at hX
    exact marginalDensity_pos P hS hX.1 hX.2.2.2 z
  have hpost_eq : posteriorMeasure P S_tilde μ z A =
      ENNReal.ofReal ((∫ x in A, gaussianKernel P S_tilde (z - x) ∂μ) /
        marginalDensity P S_tilde μ z) := by
    rw [posteriorMeasure_def, withDensity_apply _ hA_meas]
    have hint : Integrable (fun x ↦ gaussianKernel P S_tilde (z - x) /
        marginalDensity P S_tilde μ z) (μ.restrict A) :=
      ((integrable_gaussianKernel_sub P hS (μ := μ) z).div_const _).restrict
    have hnn : 0 ≤ᵐ[μ.restrict A] fun x ↦
        gaussianKernel P S_tilde (z - x) / marginalDensity P S_tilde μ z :=
      Eventually.of_forall fun x ↦
        div_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _)) (le_of_lt hp_pos)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div]
  have hnum : ∫ x in A, gaussianKernel P S_tilde (z - x) ∂μ ≤
      Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (ε - δ) / 2)) := by
    have hle_pt : ∀ x ∈ A, gaussianKernel P S_tilde (z - x) ≤
        Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (ε - δ) / 2)) := by
      intro x hx
      have hxS : x ∈ μ.support := hx.1
      have hgt : d ^ 2 + ε < weightedNorm Λ (x - z) ^ 2 := by
        by_contra hle
        push Not at hle
        exact hx.2 ⟨hxS, hle⟩
      have habs := abs_le.mp (happrox x hxS)
      rw [gaussianKernel_apply, ← Real.exp_add, Real.exp_le_exp]
      nlinarith
    calc ∫ x in A, gaussianKernel P S_tilde (z - x) ∂μ
        ≤ ∫ _x in A, Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (ε - δ) / 2)) ∂μ :=
          setIntegral_mono_on (integrable_gaussianKernel_sub P hS z).integrableOn
            (integrable_const _).integrableOn hA_meas hle_pt
      _ = μ.real A * (Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (ε - δ) / 2))) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (ε - δ) / 2))) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
          have hA_le : μ A ≤ 1 := prob_le_one
          exact (ENNReal.toReal_mono ENNReal.one_ne_top hA_le).trans_eq ENNReal.toReal_one
      _ = Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (ε - δ) / 2)) := one_mul _
  have hden : Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (η + δ) / 2)) * μ.real K ≤
      marginalDensity P S_tilde μ z := by
    have hge_pt : ∀ x ∈ K, Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (η + δ) / 2)) ≤
        gaussianKernel P S_tilde (z - x) := by
      intro x hx
      have hxS : x ∈ μ.support := hx.1
      have hlt : weightedNorm Λ (x - z) ^ 2 < d ^ 2 + η := hx.2
      have habs := abs_le.mp (happrox x hxS)
      rw [gaussianKernel_apply, ← Real.exp_add, Real.exp_le_exp]
      nlinarith
    calc Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (η + δ) / 2)) * μ.real K
        = ∫ _x in K, Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (η + δ) / 2)) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in K, gaussianKernel P S_tilde (z - x) ∂μ :=
          setIntegral_mono_on (integrable_const _).integrableOn
            (integrable_gaussianKernel_sub P hS z).integrableOn hK_meas hge_pt
      _ ≤ ∫ x, gaussianKernel P S_tilde (z - x) ∂μ :=
          setIntegral_le_integral (integrable_gaussianKernel_sub P hS z)
            (Eventually.of_forall fun x ↦ le_of_lt (gaussianKernel_pos P S_tilde _))
      _ = marginalDensity P S_tilde μ z := (marginalDensity_apply P S_tilde μ z).symm
  rw [hpost_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hden_pos : 0 < Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (η + δ) / 2)) * μ.real K :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hK_pos
  have hratio : (∫ x in A, gaussianKernel P S_tilde (z - x) ∂μ) / marginalDensity P S_tilde μ z ≤
      (Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (ε - δ) / 2))) /
        (Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (η + δ) / 2)) * μ.real K) := by
    calc (∫ x in A, gaussianKernel P S_tilde (z - x) ∂μ) / marginalDensity P S_tilde μ z
        ≤ (Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (ε - δ) / 2))) /
            marginalDensity P S_tilde μ z :=
          div_le_div_of_nonneg_right hnum (le_of_lt hp_pos)
      _ ≤ (Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (ε - δ) / 2))) /
            (Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (η + δ) / 2)) * μ.real K) :=
          div_le_div_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
            hden_pos hden
  have hsimp : (Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (ε - δ) / 2))) /
      (Real.exp (-(α * d ^ 2 / 2)) * Real.exp (-(α * (η + δ) / 2)) * μ.real K) =
      Real.exp (-(α * (ε - 2 * δ - η) / 2)) / μ.real K := by
    have h1 : Real.exp (-(α * (ε - δ) / 2)) / Real.exp (-(α * (η + δ) / 2)) =
        Real.exp (-(α * (ε - 2 * δ - η) / 2)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have he : Real.exp (-(α * d ^ 2 / 2)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rw [← h1]
    field_simp [he, ne_of_gt (Real.exp_pos _), ne_of_gt hK_pos]
  rw [hsimp] at hratio
  exact hratio

end WassersteinAndTails

/-! ### 3. Proposition 4.11 (`prop:limsigma`): Isotropic Vanishing Noise -/

section IsotropicAsymptotics

private lemma posDef_sq_smul_one {r : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hσ)

private lemma inv_sq_smul_one {r : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
    mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hσ)), one_smul]

private lemma weightedInner_precisionOp_sq_smul_one {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) {σ : ℝ} (hσ : 0 < σ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ subspaceV P) :
    weightedInner (precisionOp P (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ))) v v =
      (σ ^ 2)⁻¹ * ‖v‖ ^ 2 := by
  rw [weightedInner_precisionOp_eq, inv_sq_smul_one hσ]
  have h1 : ((σ ^ 2)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)).toEuclideanLin (Pᵀ.toEuclideanLin v) =
      (σ ^ 2)⁻¹ • (Pᵀ.toEuclideanLin v) := by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]
  rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖Pᵀ.toEuclideanLin v‖ = ‖v‖ := by
    calc ‖Pᵀ.toEuclideanLin v‖ = ‖P.toEuclideanLin (Pᵀ.toEuclideanLin v)‖ :=
          (norm_toEuclideanLin_of_isOrthonormalCols hP _).symm
      _ = ‖v‖ := by rw [proj_eq_self_of_mem_subspaceV hP hv]
  rw [hnorm]

/-- Tail concentration of the isotropic Gaussian posterior measure outside any `ε`-sublevel set
of `‖x - z‖^2` as `σ → 0+` (Proposition 4.11(i), lines 970–999). -/
theorem posteriorMeasure_compl_sublevel_tendsto_zero {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hP : IsOrthonormalCols P)
    (hV : SupportedInV P μ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ subspaceV P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun σ : ℝ ↦
      (posteriorMeasure P (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) μ z)
        (μ.support \ {x ∈ μ.support | ‖x - z‖ ^ 2 ≤ Metric.infDist z μ.support ^ 2 + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have hSne : μ.support.Nonempty := support_nonempty_of_isProbabilityMeasure
  have hd_eq : weightedDist (1 : Matrix (Fin n) (Fin n) ℝ) μ.support z =
      Metric.infDist z μ.support := weightedDist_one_eq_infDist hSne z
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ μ.support | weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) (x - z) ^ 2 <
      weightedDist (1 : Matrix (Fin n) (Fin n) ℝ) μ.support z ^ 2 + ε / 2}
  have hbound : ∀ᶠ σ : ℝ in 𝓝[>] 0,
      (posteriorMeasure P (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) μ z)
        (μ.support \ {x ∈ μ.support | ‖x - z‖ ^ 2 ≤ Metric.infDist z μ.support ^ 2 + ε}) ≤
      ENNReal.ofReal (Real.exp (-((σ ^ 2)⁻¹ * (ε - 2 * 0 - ε / 2) / 2)) / μ.real K) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ_pos : 0 < σ := hσ
    have happrox : ∀ x ∈ μ.support,
        |weightedInner (precisionOp P (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ))) (z - x) (z - x) -
          (σ ^ 2)⁻¹ * weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) (x - z) ^ 2| ≤
        (σ ^ 2)⁻¹ * 0 := by
      intro x hx
      have hxV : x ∈ subspaceV P := by
        rw [supportedInV_iff] at hV
        exact hV (subset_convexHull ℝ μ.support hx)
      rw [weightedInner_precisionOp_sq_smul_one hP hσ_pos ((subspaceV P).sub_mem hz hxV),
        weightedNorm_one, norm_sub_rev z x, sub_self, abs_zero, mul_zero]
    have hle := posteriorMeasure_compl_sublevel_le_exp (Λ := (1 : Matrix (Fin n) (Fin n) ℝ))
      (ε := ε) hX (posDef_sq_smul_one hσ_pos) z (inv_pos.mpr (sq_pos_of_pos hσ_pos))
      (half_pos hε) happrox
    simpa [hd_eq, weightedNorm_one, K] using hle
  have hexp_lim : Tendsto (fun σ : ℝ ↦
      ENNReal.ofReal (Real.exp (-((σ ^ 2)⁻¹ * (ε - 2 * 0 - ε / 2) / 2)) / μ.real K))
      (𝓝[>] 0) (𝓝 0) := by
    have hsq_lim : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 ^ 2)) :=
          (continuous_pow 2).tendsto 0
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact sq_pos_of_pos hσ
    have hinv_lim : Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero hsq_lim
    have hmul_lim : Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹ * (ε / 4)) (𝓝[>] 0) atTop :=
      Tendsto.atTop_mul_const (by linarith) hinv_lim
    have hneg_lim : Tendsto (fun σ : ℝ ↦ -((σ ^ 2)⁻¹ * (ε - 2 * 0 - ε / 2) / 2))
        (𝓝[>] 0) atBot := by
      have heq : (fun σ : ℝ ↦ -((σ ^ 2)⁻¹ * (ε - 2 * 0 - ε / 2) / 2)) =
          (fun σ : ℝ ↦ -((σ ^ 2)⁻¹ * (ε / 4))) := by funext σ; ring
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp hmul_lim
    have hreal_lim : Tendsto (fun σ : ℝ ↦
        Real.exp (-((σ ^ 2)⁻¹ * (ε - 2 * 0 - ε / 2) / 2)) / μ.real K) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, zero_div] using
        (Real.tendsto_exp_atBot.comp hneg_lim).div_const (μ.real K)
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Eventually.of_forall fun _ ↦ bot_le) hbound

/-- Proposition 4.11(i) (`prop:limsigma_claim1`): for any sequence `σ_k → 0+`, the isotropic
posterior measures `μ_z^{σ_k}` admit a `W_p`-convergent subsequence supported on `X`, and every
subsequential `W_p`-limit `μ_bar` satisfies `supp(μ_bar) ⊆ metricProj μ.support z`. -/
theorem prop_limsigma_part1 {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hP : IsOrthonormalCols P)
    (hV : SupportedInV P μ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ subspaceV P)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {σ : ℕ → ℝ} (hσ_pos : ∀ k, 0 < σ k) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    (∃ (φ : ℕ → ℕ) (μ_bar : Measure (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧ IsProbabilityMeasure μ_bar ∧ μ_bar Xᶜ = 0 ∧
        Tendsto (fun k ↦ TauCeti.wassersteinEDist p
          (posteriorMeasure P ((σ (φ k)) ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) μ z) μ_bar)
          atTop (𝓝 0)) ∧
    (∀ (φ : ℕ → ℕ) (μ_bar : Measure (EuclideanSpace ℝ (Fin n))),
      StrictMono φ → IsProbabilityMeasure μ_bar →
        Tendsto (fun k ↦ TauCeti.wassersteinEDist p
          (posteriorMeasure P ((σ (φ k)) ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) μ z) μ_bar)
          atTop (𝓝 0) →
        μ_bar.support ⊆ metricProj μ.support z) := by
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ posteriorMeasure P ((σ k) ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) μ z
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ by
    have hX' := (supportsInCompact_iff X M μ).mp hX
    exact isProbabilityMeasure_posteriorMeasure P (posDef_sq_smul_one (hσ_pos k))
      hX'.1 hX'.2.2.2 z
  have hνX : ∀ k, ν k Xᶜ = 0 := fun k ↦ posteriorMeasure_compl_X P _ hX z
  have hνS : ∀ k, ν k μ.supportᶜ = 0 := fun k ↦ posteriorMeasure_compl_support P _ μ z
  have hσ_gt : Tendsto σ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within σ hσ_lim
      (Eventually.of_forall hσ_pos)
  refine ⟨exists_subseq_wasserstein_tendsto hX hp1 hp_top ν hν_prob hνX, ?_⟩
  intro φ μ_bar hφ hμ_bar_prob hWlim
  have : IsProbabilityMeasure μ_bar := hμ_bar_prob
  have hweak := tendsto_probabilityMeasure_of_tendsto_wassersteinEDist hX hp1
    (fun k ↦ ν (φ k)) (fun k ↦ hν_prob (φ k)) (fun k ↦ hνX (φ k)) μ_bar hWlim
  have hSne : μ.support.Nonempty := support_nonempty_of_isProbabilityMeasure
  rw [metricProj_eq_weightedProj_one hSne z]
  refine support_subset_weightedProj_of_sublevel_tendsto_zero
    (1 : Matrix (Fin n) (Fin n) ℝ) z (fun k ↦ ν (φ k)) (fun k ↦ hν_prob (φ k))
    (fun k ↦ hνS (φ k)) μ_bar hweak fun ε hε ↦ ?_
  have htail := (posteriorMeasure_compl_sublevel_tendsto_zero hX hP hV hz hε).comp
    (hσ_gt.comp hφ.tendsto_atTop)
  simpa [Function.comp_def, ν, weightedNorm_one, weightedDist_one_eq_infDist hSne z] using htail

/-- Proposition 4.11(ii) (`prop:limsigma_claim2`, distance convergence): as `σ → 0+`, the distance
from the isotropic MMSE denoiser `D_μ^σ(z)` to `limitDenoiser μ.support z` tends to `0`. -/
theorem prop_limsigma_part2 {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hP : IsOrthonormalCols P)
    (hV : SupportedInV P μ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ subspaceV P) :
    Tendsto (fun σ : ℝ ↦
      Metric.infDist
        (mmseDenoiser P (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) μ z)
        (limitDenoiser μ.support z))
      (𝓝[>] 0) (𝓝 0) := by
  have hSne : μ.support.Nonempty := support_nonempty_of_isProbabilityMeasure
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨δ, hδ_pos, hbad⟩ := hnot
  have hex : ∀ k : ℕ, ∃ σ : ℝ, 0 < σ ∧ σ < 1 / ((k : ℝ) + 1) ∧
      δ ≤ Metric.infDist
        (mmseDenoiser P (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) μ z)
        (limitDenoiser μ.support z) := by
    intro k
    obtain ⟨σ, hσ_gt, hσ_lt, hσ_ge⟩ := hbad (1 / ((k : ℝ) + 1)) (by positivity)
    have hσ_pos : 0 < σ := hσ_gt
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ_pos] at hσ_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hσ_ge
    exact ⟨σ, hσ_pos, hσ_lt, hσ_ge⟩
  choose σ hσ_pos hσ_lt hσ_ge using hex
  have hσ_lim : Tendsto σ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ le_of_lt (hσ_pos k))
      (fun k ↦ le_of_lt (hσ_lt k))
  have hσ_gt : Tendsto σ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within σ hσ_lim (Eventually.of_forall hσ_pos)
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ posteriorMeasure P ((σ k) ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) μ z
  have hX' := (supportsInCompact_iff X M μ).mp hX
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦
    isProbabilityMeasure_posteriorMeasure P (posDef_sq_smul_one (hσ_pos k)) hX'.1 hX'.2.2.2 z
  have hνS : ∀ k, ν k μ.supportᶜ = 0 := fun k ↦ posteriorMeasure_compl_support P _ μ z
  have hlim : Tendsto (fun k ↦
      Metric.infDist (∫ x, x ∂(ν k)) (weightedLimitDenoiser (1 : Matrix (Fin n) (Fin n) ℝ)
        μ.support z)) atTop (𝓝 0) :=
    tendsto_infDist_weightedLimitDenoiser_of_sublevel_tendsto_zero hX
      (1 : Matrix (Fin n) (Fin n) ℝ) z ν hν_prob hνS fun ε hε ↦ by
        have htail := (posteriorMeasure_compl_sublevel_tendsto_zero hX hP hV hz hε).comp hσ_gt
        simpa [Function.comp_def, ν, weightedNorm_one,
          weightedDist_one_eq_infDist hSne z] using htail
  have heq : ∀ k, Metric.infDist (∫ x, x ∂(ν k))
      (weightedLimitDenoiser (1 : Matrix (Fin n) (Fin n) ℝ) μ.support z) =
      Metric.infDist
        (mmseDenoiser P ((σ k) ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) μ z)
        (limitDenoiser μ.support z) := fun k ↦ by
    rw [limitDenoiser_eq_weightedLimitDenoiser_one hSne z,
      mmseDenoiser_eq_integral_posteriorMeasure P (posDef_sq_smul_one (hσ_pos k))
        hX'.1 hX'.2.2.2 z]
  simp_rw [heq] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hδ_pos)).exists
  linarith [hσ_ge k]

end IsotropicAsymptotics

/-! ### 4. Appendix B (`append:ssymptotic`, repaired): General Anisotropic Vanishing Noise -/

section AnisotropicAsymptotics

private lemma tendsto_lambdaMin_zero_of_tendsto_zero {r : ℕ} (hr : 0 < r)
    {S_tilde : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : ∀ k, (S_tilde k).PosDef)
    (hS_lim : Tendsto S_tilde atTop (𝓝 0)) :
    Tendsto (fun k ↦ lambdaMin (S_tilde k)) atTop (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, hr⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hle : ∀ k, lambdaMin (S_tilde k) ≤ ⟪(S_tilde k).toEuclideanLin e₀, e₀⟫ := fun k ↦ by
    have h1 := lambdaMin_mul_norm_sq_le_inner (hS k).posSemidef hr e₀
    simpa [he₀_norm] using h1
  have hge : ∀ k, 0 ≤ lambdaMin (S_tilde k) := fun k ↦
    le_of_lt (lambdaMin_pos (hS k) hr)
  have hquad_lim : Tendsto (fun k ↦ ⟪(S_tilde k).toEuclideanLin e₀, e₀⟫) atTop (𝓝 0) := by
    have hquad_eq : ∀ A : Matrix (Fin r) (Fin r) ℝ,
        ⟪A.toEuclideanLin e₀, e₀⟫ = ∑ i : Fin r, ∑ j : Fin r, e₀ i * A i j * e₀ j := by
      intro A
      rw [PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial, ← Matrix.toEuclideanCLM_apply,
        Matrix.toEuclideanCLM_apply_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hquad_eq]
    have hcont : Continuous fun A : Matrix (Fin r) (Fin r) ℝ ↦
        ∑ i : Fin r, ∑ j : Fin r, e₀ i * A i j * e₀ j := by
      have hcoord : ∀ i j : Fin r, Continuous fun A : Matrix (Fin r) (Fin r) ℝ ↦ A i j :=
        fun i j ↦ (continuous_apply j).comp (continuous_apply i)
      fun_prop
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hS_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hquad_lim hge hle

private lemma posSemidef_of_tendsto_normalized_precisionOp {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} (hr : 0 < r)
    {S_tilde : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : ∀ k, (S_tilde k).PosDef)
    {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ_lim : Tendsto (fun k ↦ (lambdaMin (S_tilde k)) • precisionOp P (S_tilde k))
      atTop (𝓝 Λ)) :
    Λ.PosSemidef := by
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hΛ_lim (Eventually.of_forall fun k ↦ ?_)
  exact (precisionOp_posSemidef P (hS k)).smul (le_of_lt (lambdaMin_pos (hS k) hr))

/-- Tail concentration of the anisotropic Gaussian posterior measure outside any `ε`-sublevel set
of `‖x - z‖_Λ^2` when `S_tilde k → 0` and `Λ_k = λ_min(S_tilde k) • precisionOp P (S_tilde k) → Λ`
(Appendix B, lines 1616–1625). -/
theorem posteriorMeasure_compl_weightedSublevel_tendsto_zero {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hr : 0 < r)
    {S_tilde : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : ∀ k, (S_tilde k).PosDef)
    (hS_lim : Tendsto S_tilde atTop (𝓝 0)) {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ_lim : Tendsto (fun k ↦ (lambdaMin (S_tilde k)) • precisionOp P (S_tilde k))
      atTop (𝓝 Λ))
    (z : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦
      (posteriorMeasure P (S_tilde k) μ z)
        (μ.support \ {x ∈ μ.support |
          weightedNorm Λ (x - z) ^ 2 ≤ weightedDist Λ μ.support z ^ 2 + ε}))
      atTop (𝓝 0) := by
  have hΛ : Λ.PosSemidef := posSemidef_of_tendsto_normalized_precisionOp hr hS hΛ_lim
  let ΛSeq : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦
    (lambdaMin (S_tilde k)) • precisionOp P (S_tilde k)
  let α : ℕ → ℝ := fun k ↦ (lambdaMin (S_tilde k))⁻¹
  have hα_pos : ∀ k, 0 < α k := fun k ↦ inv_pos.mpr (lambdaMin_pos (hS k) hr)
  have hα_lim : Tendsto α atTop atTop := by
    have hmin_gt : Tendsto (fun k ↦ lambdaMin (S_tilde k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_lambdaMin_zero_of_tendsto_zero hr hS hS_lim)
        (Eventually.of_forall fun k ↦ lambdaMin_pos (hS k) hr)
    exact Tendsto.inv_tendsto_nhdsGT_zero hmin_gt
  have herr_lim : Tendsto (fun k ↦
      (M + ‖z‖) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, |ΛSeq k i j - Λ i j|) atTop (𝓝 0) := by
    have hcont : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦
        (M + ‖z‖) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, |A i j - Λ i j| := by
      have hcoord : ∀ i j : Fin n, Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j :=
        fun i j ↦ (continuous_apply j).comp (continuous_apply i)
      fun_prop
    simpa [Function.comp_def, ΛSeq] using (hcont.tendsto Λ).comp hΛ_lim
  have hev_err : ∀ᶠ k in atTop,
      (M + ‖z‖) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, |ΛSeq k i j - Λ i j| < ε / 4 :=
    herr_lim.eventually (Iio_mem_nhds (by linarith))
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ μ.support | weightedNorm Λ (x - z) ^ 2 < weightedDist Λ μ.support z ^ 2 + ε / 4}
  have hbound : ∀ᶠ k in atTop,
      (posteriorMeasure P (S_tilde k) μ z)
        (μ.support \ {x ∈ μ.support |
          weightedNorm Λ (x - z) ^ 2 ≤ weightedDist Λ μ.support z ^ 2 + ε}) ≤
      ENNReal.ofReal
        (Real.exp (-(α k * (ε - 2 * (ε / 4) - ε / 4) / 2)) / μ.real K) := by
    filter_upwards [hev_err] with k hk
    have happrox : ∀ x ∈ μ.support,
        |weightedInner (precisionOp P (S_tilde k)) (z - x) (z - x) -
          α k * weightedNorm Λ (x - z) ^ 2| ≤ α k * (ε / 4) := by
      intro x hx
      have hX' := (supportsInCompact_iff X M μ).mp hX
      have hx_norm : ‖x - z‖ ≤ M + ‖z‖ := by
        calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
          _ ≤ M + ‖z‖ := add_le_add (hX'.2.2.1 x (hX.support_subset hx)) le_rfl
      have hprec_eq : weightedInner (precisionOp P (S_tilde k)) (z - x) (z - x) =
          α k * weightedInner (ΛSeq k) (x - z) (x - z) := by
        have hmul : precisionOp P (S_tilde k) = α k • ΛSeq k := by
          simp only [ΛSeq, α, smul_smul, inv_mul_cancel₀ (ne_of_gt (lambdaMin_pos (hS k) hr)),
            one_smul]
        rw [hmul, weightedInner_apply, map_smul, LinearMap.smul_apply, real_inner_smul_right,
          ← weightedInner_apply]
        have hneg : z - x = -(x - z) := (neg_sub x z).symm
        rw [hneg, weightedInner_apply, map_neg, inner_neg_left, inner_neg_right, neg_neg,
          ← weightedInner_apply]
      rw [hprec_eq, sq_weightedNorm hΛ, ← mul_sub, abs_mul, abs_of_pos (hα_pos k)]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hα_pos k))
      have hdiff_eq : weightedInner (ΛSeq k) (x - z) (x - z) - weightedInner Λ (x - z) (x - z) =
          ∑ i : Fin n, ∑ j : Fin n, (x - z) i * (ΛSeq k i j - Λ i j) * (x - z) j := by
        simp only [weightedInner_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hdiff_eq]
      calc |∑ i : Fin n, ∑ j : Fin n, (x - z) i * (ΛSeq k i j - Λ i j) * (x - z) j|
          ≤ ∑ i : Fin n, |∑ j : Fin n, (x - z) i * (ΛSeq k i j - Λ i j) * (x - z) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |(x - z) i * (ΛSeq k i j - Λ i j) * (x - z) j| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (M + ‖z‖) ^ 2 * |ΛSeq k i j - Λ i j| := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hi : |(x - z) i| ≤ M + ‖z‖ := le_trans (PiLp.norm_apply_le (x - z) i) hx_norm
            have hj : |(x - z) j| ≤ M + ‖z‖ := le_trans (PiLp.norm_apply_le (x - z) j) hx_norm
            rw [abs_mul, abs_mul]
            have hprod : |(x - z) i| * |(x - z) j| ≤ (M + ‖z‖) ^ 2 := by
              rw [sq]
              exact mul_le_mul hi hj (abs_nonneg _) (by linarith [hX'.2.1, norm_nonneg z])
            calc |(x - z) i| * |ΛSeq k i j - Λ i j| * |(x - z) j|
                = |(x - z) i| * |(x - z) j| * |ΛSeq k i j - Λ i j| := by ring
              _ ≤ (M + ‖z‖) ^ 2 * |ΛSeq k i j - Λ i j| :=
                  mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
        _ = (M + ‖z‖) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, |ΛSeq k i j - Λ i j| := by
            simp_rw [← Finset.mul_sum]
        _ ≤ ε / 4 := le_of_lt hk
    exact posteriorMeasure_compl_sublevel_le_exp hX (hS k) z (hα_pos k) (by linarith) happrox
  have hexp_lim : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (Real.exp (-(α k * (ε - 2 * (ε / 4) - ε / 4) / 2)) / μ.real K))
      atTop (𝓝 0) := by
    have hmul_lim : Tendsto (fun k ↦ α k * (ε / 8)) atTop atTop :=
      Tendsto.atTop_mul_const (by linarith) hα_lim
    have hneg_lim : Tendsto (fun k ↦ -(α k * (ε - 2 * (ε / 4) - ε / 4) / 2)) atTop atBot := by
      have heq : (fun k ↦ -(α k * (ε - 2 * (ε / 4) - ε / 4) / 2)) =
          (fun k ↦ -(α k * (ε / 8))) := by funext k; ring
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp hmul_lim
    have hreal_lim : Tendsto (fun k ↦
        Real.exp (-(α k * (ε - 2 * (ε / 4) - ε / 4) / 2)) / μ.real K) atTop (𝓝 0) := by
      simpa [Function.comp_def, zero_div] using
        (Real.tendsto_exp_atBot.comp hneg_lim).div_const (μ.real K)
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Eventually.of_forall fun _ ↦ bot_le) hbound

/-- Appendix B Proposition, Part (i) (`append:ssymptotic`, repaired): under `S_tilde k → 0` and
convergent normalized precision `λ_min(S_tilde k) • precisionOp P (S_tilde k) → Λ`, the posterior
measures admit a `W_p`-convergent subsequence supported on `X`, and every subsequential `W_p`-limit
`μ_bar` satisfies `supp(μ_bar) ⊆ weightedProj Λ μ.support z`. -/
theorem prop_append_asymptotic_part1 {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hr : 0 < r)
    {S_tilde : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : ∀ k, (S_tilde k).PosDef)
    (hS_lim : Tendsto S_tilde atTop (𝓝 0)) {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ_lim : Tendsto (fun k ↦ (lambdaMin (S_tilde k)) • precisionOp P (S_tilde k))
      atTop (𝓝 Λ))
    (z : EuclideanSpace ℝ (Fin n)) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    (∃ (φ : ℕ → ℕ) (μ_bar : Measure (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧ IsProbabilityMeasure μ_bar ∧ μ_bar Xᶜ = 0 ∧
        Tendsto (fun k ↦ TauCeti.wassersteinEDist p
          (posteriorMeasure P (S_tilde (φ k)) μ z) μ_bar) atTop (𝓝 0)) ∧
    (∀ (φ : ℕ → ℕ) (μ_bar : Measure (EuclideanSpace ℝ (Fin n))),
      StrictMono φ → IsProbabilityMeasure μ_bar →
        Tendsto (fun k ↦ TauCeti.wassersteinEDist p
          (posteriorMeasure P (S_tilde (φ k)) μ z) μ_bar) atTop (𝓝 0) →
        μ_bar.support ⊆ weightedProj Λ μ.support z) := by
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦ posteriorMeasure P (S_tilde k) μ z
  have hX' := (supportsInCompact_iff X M μ).mp hX
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦
    isProbabilityMeasure_posteriorMeasure P (hS k) hX'.1 hX'.2.2.2 z
  have hνX : ∀ k, ν k Xᶜ = 0 := fun k ↦ posteriorMeasure_compl_X P _ hX z
  have hνS : ∀ k, ν k μ.supportᶜ = 0 := fun k ↦ posteriorMeasure_compl_support P _ μ z
  refine ⟨exists_subseq_wasserstein_tendsto hX hp1 hp_top ν hν_prob hνX, ?_⟩
  intro φ μ_bar hφ hμ_bar_prob hWlim
  have : IsProbabilityMeasure μ_bar := hμ_bar_prob
  have hweak := tendsto_probabilityMeasure_of_tendsto_wassersteinEDist hX hp1
    (fun k ↦ ν (φ k)) (fun k ↦ hν_prob (φ k)) (fun k ↦ hνX (φ k)) μ_bar hWlim
  refine support_subset_weightedProj_of_sublevel_tendsto_zero Λ z
    (fun k ↦ ν (φ k)) (fun k ↦ hν_prob (φ k)) (fun k ↦ hνS (φ k)) μ_bar hweak fun ε hε ↦ ?_
  exact (posteriorMeasure_compl_weightedSublevel_tendsto_zero hX hr hS hS_lim hΛ_lim z hε).comp
    hφ.tendsto_atTop

/-- Appendix B Proposition, Part (ii) (`append:ssymptotic`, distance convergence): under
`S_tilde k → 0` and `λ_min(S_tilde k) • precisionOp P (S_tilde k) → Λ`, the distance from
`mmseDenoiser P (S_tilde k) μ z` to `weightedLimitDenoiser Λ μ.support z` tends to `0`. -/
theorem prop_append_asymptotic_part2_dist {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hr : 0 < r)
    {S_tilde : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : ∀ k, (S_tilde k).PosDef)
    (hS_lim : Tendsto S_tilde atTop (𝓝 0)) {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ_lim : Tendsto (fun k ↦ (lambdaMin (S_tilde k)) • precisionOp P (S_tilde k))
      atTop (𝓝 Λ))
    (z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦
      Metric.infDist (mmseDenoiser P (S_tilde k) μ z) (weightedLimitDenoiser Λ μ.support z))
      atTop (𝓝 0) := by
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦ posteriorMeasure P (S_tilde k) μ z
  have hX' := (supportsInCompact_iff X M μ).mp hX
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦
    isProbabilityMeasure_posteriorMeasure P (hS k) hX'.1 hX'.2.2.2 z
  have hνS : ∀ k, ν k μ.supportᶜ = 0 := fun k ↦ posteriorMeasure_compl_support P _ μ z
  have hlim := tendsto_infDist_weightedLimitDenoiser_of_sublevel_tendsto_zero hX Λ z ν hν_prob hνS
    fun ε hε ↦ posteriorMeasure_compl_weightedSublevel_tendsto_zero hX hr hS hS_lim hΛ_lim z hε
  have heq : ∀ k, ∫ x, x ∂(ν k) = mmseDenoiser P (S_tilde k) μ z := fun k ↦
    (mmseDenoiser_eq_integral_posteriorMeasure P (hS k) hX'.1 hX'.2.2.2 z).symm
  simpa [heq] using hlim

end AnisotropicAsymptotics

end

end Papers.arxiv_2607_29525

end
