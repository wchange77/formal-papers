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

public import PaperLib.MeasureTheory.OptimalTransport.MinkowskiEmpiricalRate
public import Papers.arxiv_2607_29525.Defs
public import Papers.arxiv_2607_29525.MMSEProperties
public import Papers.arxiv_2607_29525.PointwiseRecovery
public import Papers.arxiv_2607_29525.PriorStability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Wasserstein Recovery Guarantees for Plug-and-Play FBS with MMSE Denoisers

This module formalizes the uniformized restricted-injectivity results and auxiliary Wasserstein
estimates for the Plug-and-Play Forward-Backward Splitting (PnP-FBS) iteration with MMSE
denoisers:
* Lemma 3.4 (`lem:uniformization_restricted_injectivity`) and Appendix A
  (`app:general_uniformization`) showing positivity of the uniformized conical minimal singular
  value `unifMinSingVal (B * A) S` and Rayleigh quotient `unifMinRayleigh (B * A) S`;
* the reverse Wasserstein inequality on bounded sets (`wasserstein_reverse_le`);
* the Bures–Wasserstein formula between `(γ • B)_# N(0, Σ_E)` and `N(0, Σ_Υ)`, together with
  Remark 3.7 for matched noise covariance `Σ_Υ = γ ^ 2 • (B * Σ_E * Bᵀ)`.

Theorem 3.6 and Proposition 3.9 are proved in `WassersteinTheorem.lean`. All results are proved in
`namespace Papers.arxiv_2607_29525` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal NNReal MatrixOrder

noncomputable section

/-! ### Private Helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  have h := Matrix.toLin_mul
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis A B
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using LinearMap.congr_fun h u

private lemma isClosed_convexTangentCone {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : IsClosed (convexTangentCone C x) := by
  rw [convexTangentCone_def]; exact isClosed_closure

private lemma convexTangentCone_smul_mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x z : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t) (hz : z ∈ convexTangentCone C x) :
    t • z ∈ convexTangentCone C x := by
  rw [convexTangentCone_def] at hz ⊢
  set S : Set (EuclideanSpace ℝ (Fin n)) := {w | ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ C, w = s • (y - x)}
  have hmaps : (fun w : EuclideanSpace ℝ (Fin n) ↦ t • w) '' S ⊆ S := by
    rintro _ ⟨w, ⟨s, hs, y, hy, rfl⟩, rfl⟩
    exact ⟨t * s, mul_nonneg ht hs, y, hy, by rw [mul_smul]⟩
  exact closure_mono hmaps
    (image_closure_subset_closure_image (continuous_const_smul t) ⟨z, hz, rfl⟩)

private lemma sub_mem_convexTangentCone {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C) :
    y - x ∈ convexTangentCone C x := by
  rw [convexTangentCone_def]
  exact subset_closure ⟨1, zero_le_one, y, hy, (one_smul ℝ (y - x)).symm⟩

end Helpers

/-! ### 1. Uniformized Restricted Injectivity (Lemma 3.4) -/

section Uniformization

/-- For any `x ∈ C`, the convex tangent cone `convexTangentCone C x` is contained in the
parallel subspace `parallelSubspace C`. -/
theorem convexTangentCone_subset_parallelSubspace {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    convexTangentCone C x ⊆ (parallelSubspace C : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [convexTangentCone_def, parallelSubspace_def]
  refine closure_minimal ?_ (Submodule.isClosed_of_finiteDimensional _)
  rintro _ ⟨t, _, y, hy, rfl⟩
  have hmem : y - x ∈ (affineSpan ℝ C).direction := by
    simpa only [vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hy) (subset_affineSpan ℝ C hx)
  exact Submodule.smul_mem _ t hmem

/-- For any point `x` in the relative interior of `C`, the tangent cone `convexTangentCone C x`
equals the entire parallel subspace `parallelSubspace C`. -/
theorem convexTangentCone_eq_parallelSubspace_of_mem_relativeInterior {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ relativeInterior C) :
    convexTangentCone C x = (parallelSubspace C : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨hxC, ε, hε_pos, hball⟩ := (mem_relativeInterior_iff C x).mp hx
  refine Set.Subset.antisymm (convexTangentCone_subset_parallelSubspace hxC) ?_
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0
    rw [convexTangentCone_def]
    exact subset_closure ⟨0, le_rfl, x, hxC, by simp⟩
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let s : ℝ := ε / (2 * ‖v‖)
    have hs_pos : 0 < s := by positivity
    let y : EuclideanSpace ℝ (Fin n) := x + s • v
    have hy_aff : y ∈ affineSpan ℝ C := by
      have hv_dir : s • v ∈ (affineSpan ℝ C).direction :=
        Submodule.smul_mem _ s ((parallelSubspace_def C) ▸ hv)
      simpa only [y, vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction hv_dir (subset_affineSpan ℝ C hxC)
    have hy_norm : ‖y - x‖ < ε := by
      rw [show y - x = s • v by simp [y], norm_smul, Real.norm_of_nonneg hs_pos.le]
      dsimp only [s]
      rw [show ε / (2 * ‖v‖) * ‖v‖ = ε / 2 by field_simp [hv_pos.ne']]
      linarith
    have hyC : y ∈ C := hball y hy_aff hy_norm
    rw [convexTangentCone_def]
    refine subset_closure ⟨s⁻¹, inv_nonneg.mpr hs_pos.le, y, hyC, ?_⟩
    rw [show y - x = s • v by simp [y], smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]

private lemma exists_mem_convexTangentCone_sphere {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_nt : S.Nontrivial)
    {x : EuclideanSpace ℝ (Fin n)} (_hx : x ∈ S) :
    (convexTangentCone (convexHull ℝ S) x ∩ Metric.sphere 0 1).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := hS_nt
  have hne : ∃ y ∈ S, y ≠ x := by
    by_cases hax : a = x
    · exact ⟨b, hb, hax ▸ hab.symm⟩
    · exact ⟨a, ha, hax⟩
  obtain ⟨y, hy, hyx⟩ := hne
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  let u : EuclideanSpace ℝ (Fin n) := ‖y - x‖⁻¹ • (y - x)
  refine ⟨u, ?_, ?_⟩
  · exact convexTangentCone_smul_mem (inv_nonneg.mpr hnorm_pos.le)
      (sub_mem_convexTangentCone (subset_convexHull ℝ S hy))
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']

private lemma parallelSubspace_inter_sphere_nonempty {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_nt : S.Nontrivial) :
    ((parallelSubspace (convexHull ℝ S) : Set (EuclideanSpace ℝ (Fin n))) ∩
      Metric.sphere 0 1).Nonempty := by
  obtain ⟨x, hx⟩ := hS_nt.nonempty
  obtain ⟨u, huT, huS⟩ := exists_mem_convexTangentCone_sphere hS_nt hx
  exact ⟨u, convexTangentCone_subset_parallelSubspace (subset_convexHull ℝ S hx) huT, huS⟩

private lemma sInf_conical_eq_parallelSubspace {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (hS_ri : (S ∩ relativeInterior (convexHull ℝ S)).Nonempty) (hS_nt : S.Nontrivial) :
    sInf {sInf {f z | z ∈ convexTangentCone (convexHull ℝ S) x ∩ Metric.sphere 0 1} |
        x ∈ S} =
      sInf {f z | z ∈ (parallelSubspace (convexHull ℝ S) : Set (EuclideanSpace ℝ (Fin n))) ∩
        Metric.sphere 0 1} := by
  let ParSet : Set (EuclideanSpace ℝ (Fin n)) :=
    (parallelSubspace (convexHull ℝ S) : Set (EuclideanSpace ℝ (Fin n)))
  have hPar_comp : IsCompact (ParSet ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left (Submodule.isClosed_of_finiteDimensional _)
  have hPar_ne : (ParSet ∩ Metric.sphere 0 1).Nonempty :=
    parallelSubspace_inter_sphere_nonempty hS_nt
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hPar_comp.exists_isMinOn hPar_ne hf.continuousOn
  have hPar_bdd : BddBelow {f z | z ∈ ParSet ∩ Metric.sphere 0 1} :=
    ⟨f z0, by rintro _ ⟨w, hw, rfl⟩; exact hz0_min hw⟩
  obtain ⟨x_ri, hx_ri_S, hx_ri_mem⟩ := hS_ri
  have hT_eq : convexTangentCone (convexHull ℝ S) x_ri = ParSet :=
    convexTangentCone_eq_parallelSubspace_of_mem_relativeInterior hx_ri_mem
  have h_le : ∀ x ∈ S, sInf {f z | z ∈ ParSet ∩ Metric.sphere 0 1} ≤
      sInf {f z | z ∈ convexTangentCone (convexHull ℝ S) x ∩ Metric.sphere 0 1} := by
    intro x hx
    obtain ⟨u, hu⟩ := exists_mem_convexTangentCone_sphere hS_nt hx
    refine csInf_le_csInf hPar_bdd ⟨f u, u, hu, rfl⟩ ?_
    rintro _ ⟨w, ⟨hwT, hwS⟩, rfl⟩
    exact ⟨w, ⟨convexTangentCone_subset_parallelSubspace (subset_convexHull ℝ S hx) hwT, hwS⟩,
      rfl⟩
  refine le_antisymm ?_ ?_
  · have h_bdd_outer : BddBelow
        {sInf {f z | z ∈ convexTangentCone (convexHull ℝ S) x ∩ Metric.sphere 0 1} | x ∈ S} :=
      ⟨sInf {f z | z ∈ ParSet ∩ Metric.sphere 0 1}, by rintro _ ⟨x, hx, rfl⟩; exact h_le x hx⟩
    exact csInf_le h_bdd_outer ⟨x_ri, hx_ri_S, by rw [hT_eq]⟩
  · refine le_csInf ⟨_, x_ri, hx_ri_S, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; exact h_le x hx

/-- Under `(S ∩ relativeInterior (convexHull ℝ S)).Nonempty` and `S.Nontrivial`, the uniformized
minimal conical singular value equals the conical minimal singular value on the parallel subspace
`parallelSubspace (convexHull ℝ S)`. -/
theorem unifMinSingVal_eq_conicalMinSingVal_parallelSubspace {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ri : (S ∩ relativeInterior (convexHull ℝ S)).Nonempty) (hS_nt : S.Nontrivial) :
    unifMinSingVal M S =
      conicalMinSingVal M (parallelSubspace (convexHull ℝ S) : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [unifMinSingVal_def, conicalMinSingVal_def]
  simp_rw [conicalMinSingVal_def]
  exact sInf_conical_eq_parallelSubspace (fun z ↦ ‖M.toEuclideanLin z‖)
    (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional _)) hS_ri hS_nt

/-- Under `(S ∩ relativeInterior (convexHull ℝ S)).Nonempty` and `S.Nontrivial`, the uniformized
minimal conical Rayleigh quotient equals the conical minimal Rayleigh quotient on the parallel
subspace `parallelSubspace (convexHull ℝ S)`. -/
theorem unifMinRayleigh_eq_conicalMinRayleigh_parallelSubspace {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ri : (S ∩ relativeInterior (convexHull ℝ S)).Nonempty) (hS_nt : S.Nontrivial) :
    unifMinRayleigh M S =
      conicalMinRayleigh M
        (parallelSubspace (convexHull ℝ S) : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [unifMinRayleigh_def, conicalMinRayleigh_def]
  simp_rw [conicalMinRayleigh_def]
  exact sInf_conical_eq_parallelSubspace (fun z ↦ ⟪M.toEuclideanLin z, z⟫)
    ((LinearMap.continuous_of_finiteDimensional _).inner continuous_id) hS_ri hS_nt

/-- **Lemma 3.4 (singular-value version)** (`lem:uniformization_restricted_injectivity`):
if `S` is nontrivial, meets `relativeInterior (convexHull ℝ S)`, and `B * A` is injective on
`parallelSubspace (convexHull ℝ S)`, then `0 < unifMinSingVal (B * A) S`. -/
theorem lem_uniformization_restricted_injectivity_singVal {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ri : (S ∩ relativeInterior (convexHull ℝ S)).Nonempty) (hS_nt : S.Nontrivial)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ S), (B * A).toEuclideanLin z = 0 → z = 0) :
    0 < unifMinSingVal (B * A) S := by
  rw [unifMinSingVal_eq_conicalMinSingVal_parallelSubspace (B * A) hS_ri hS_nt,
    conicalMinSingVal_def]
  let ParSet : Set (EuclideanSpace ℝ (Fin n)) :=
    (parallelSubspace (convexHull ℝ S) : Set (EuclideanSpace ℝ (Fin n)))
  have hcomp : IsCompact (ParSet ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left (Submodule.isClosed_of_finiteDimensional _)
  have hne : (ParSet ∩ Metric.sphere 0 1).Nonempty := parallelSubspace_inter_sphere_nonempty hS_nt
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ ‖(B * A).toEuclideanLin z‖ :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hmin_eq :
      sInf {‖(B * A).toEuclideanLin z‖ | z ∈ ParSet ∩ Metric.sphere 0 1} =
        ‖(B * A).toEuclideanLin z0‖ := by
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩ ⟨z0, hz0_mem, rfl⟩)
      (le_csInf ⟨‖(B * A).toEuclideanLin z0‖, z0, hz0_mem, rfl⟩ ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact hz0_min hw
  rw [hmin_eq, norm_pos_iff]
  intro h0
  have hz0_ne : z0 ≠ 0 := by
    intro hzero
    have hs := hz0_mem.2
    rw [Metric.mem_sphere, dist_zero_right, hzero, norm_zero] at hs
    norm_num at hs
  exact hz0_ne (h_inj z0 hz0_mem.1 h0)

/-- **Lemma 3.4 (Rayleigh-quotient version)** (`lem:uniformization_restricted_injectivity`):
under `(B * A).PosSemidef`, if `S` is nontrivial, meets `relativeInterior (convexHull ℝ S)`, and
`B * A` is injective on `parallelSubspace (convexHull ℝ S)`, then
`0 < unifMinRayleigh (B * A) S`. -/
theorem lem_uniformization_restricted_injectivity_rayleigh {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hBA : (B * A).PosSemidef) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ri : (S ∩ relativeInterior (convexHull ℝ S)).Nonempty) (hS_nt : S.Nontrivial)
    (h_inj : ∀ z ∈ parallelSubspace (convexHull ℝ S), (B * A).toEuclideanLin z = 0 → z = 0) :
    0 < unifMinRayleigh (B * A) S := by
  rw [unifMinRayleigh_eq_conicalMinRayleigh_parallelSubspace (B * A) hS_ri hS_nt]
  exact (conicalMinRayleigh_pos_of_restricted_injectivity hBA
    (Submodule.isClosed_of_finiteDimensional _) (parallelSubspace_inter_sphere_nonempty hS_nt)
    fun z hz ↦ h_inj z hz).1

end Uniformization

/-! ### 2. General Uniformization via Core Outer Limits (Appendix A) -/

section AppendixA

private lemma exists_subseq_unbounded {t : ℕ → ℝ} (h_unbdd : ¬ BddAbove (Set.range t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, (m : ℝ) < t (φ m) := by
  have hstep : ∀ (N : ℕ) (M : ℝ), ∃ k : ℕ, N < k ∧ M < t k := by
    intro N M
    let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ t
    have hnot : ¬ t ≤ fun _ ↦ max M B := by
      intro hle
      exact h_unbdd ⟨max M B, by rintro _ ⟨k, rfl⟩; exact hle k⟩
    have hex : ∃ k : ℕ, max M B < t k := by
      by_contra h
      push Not at h
      exact hnot h
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, ?_, lt_of_le_of_lt (le_max_left M B) hk⟩
    by_contra hk_le
    have hk_mem : k ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hk_le))
    have hkB : t k ≤ B := Finset.le_sup' t hk_mem
    linarith [le_max_right M B]
  have h0 : ∃ k : ℕ, (0 : ℝ) < t k := by
    obtain ⟨k, _, hk⟩ := hstep 0 0
    exact ⟨k, hk⟩
  let next : ℕ → ℕ → ℕ := fun m prev ↦ Classical.choose (hstep prev ((m : ℝ) + 1))
  have hnext_spec : ∀ m prev, prev < next m prev ∧ ((m : ℝ) + 1) < t (next m prev) :=
    fun m prev ↦ Classical.choose_spec (hstep prev ((m : ℝ) + 1))
  let φ : ℕ → ℕ := Nat.rec (Classical.choose h0) (fun m prev ↦ next m prev)
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ (hnext_spec m (φ m)).1, ?_⟩
  intro m
  cases m with
  | zero => simpa [φ] using Classical.choose_spec h0
  | succ m => simpa [φ, Nat.cast_succ] using (hnext_spec m (φ m)).2

/-- **Appendix A (closed union of tangent cones)**: if `S` is compact and the core outer limit of
`convexTangentCone (convexHull ℝ S) (xseq k)` for every sequence in `S` is contained in the union
of the tangent cones over `S`, then that union is closed. -/
theorem isClosed_iUnion_convexTangentCone {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_comp : IsCompact S)
    (h_core : ∀ xseq : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, xseq k ∈ S) →
      coreOuterLimit (fun k ↦ convexTangentCone (convexHull ℝ S) (xseq k)) ⊆
        ⋃ x ∈ S, convexTangentCone (convexHull ℝ S) x) :
    IsClosed (⋃ x ∈ S, convexTangentCone (convexHull ℝ S) x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro zseq z hzseq hz_tend
  have hx_exists : ∀ k : ℕ, ∃ x ∈ S, zseq k ∈ convexTangentCone (convexHull ℝ S) x := fun k ↦ by
    simpa [Set.mem_iUnion] using hzseq k
  choose xseq hx_mem hz_tan using hx_exists
  have hw_exists : ∀ k : ℕ, ∃ (t : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      0 ≤ t ∧ y ∈ convexHull ℝ S ∧ ‖zseq k - t • (y - xseq k)‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    have hmem := hz_tan k
    rw [convexTangentCone_def] at hmem
    obtain ⟨w, ⟨t, ht, y, hy, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hmem (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨t, y, ht, hy, by simpa only [dist_eq_norm] using hdist⟩
  choose tseq yseq ht_nonneg hy_mem hw_dist using hw_exists
  let wseq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ tseq k • (yseq k - xseq k)
  have hw_tend : Filter.Tendsto wseq Filter.atTop (nhds z) := by
    have hdiff : Filter.Tendsto (fun k ↦ wseq k - zseq k) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [norm_sub_rev] using (hw_dist k).le
    simpa using hz_tend.add hdiff
  by_cases h_unbdd : ¬ BddAbove (Set.range tseq)
  · obtain ⟨φ, hφ_mono, hφ_gt⟩ := exists_subseq_unbounded h_unbdd
    have h_in_core : z ∈ coreOuterLimit
        (fun m ↦ convexTangentCone (convexHull ℝ S) (xseq (φ m))) := by
      rw [mem_coreOuterLimit_iff]
      refine ⟨fun m ↦ tseq (φ m), fun m ↦ yseq (φ m) - xseq (φ m), ?_, ?_, ?_⟩
      · intro m
        exact sub_mem_convexTangentCone (hy_mem (φ m))
      · rw [Filter.tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_ge b
        refine ⟨N, fun m hm ↦ le_trans hN (le_trans (Nat.cast_le.mpr hm) (hφ_gt m).le)⟩
      · exact hw_tend.comp hφ_mono.tendsto_atTop
    exact h_core (fun m ↦ xseq (φ m)) (fun m ↦ hx_mem (φ m)) h_in_core
  · rw [not_not, bddAbove_def] at h_unbdd
    obtain ⟨T, hT⟩ := h_unbdd
    have hT_nonneg : 0 ≤ T := le_trans (ht_nonneg 0) (hT _ ⟨0, rfl⟩)
    obtain ⟨x, hxS, φ, hφ_mono, hx_tend⟩ := hS_comp.isSeqCompact hx_mem
    have h_diff_tend : Filter.Tendsto
        (fun m ↦ tseq (φ m) • (yseq (φ m) - x) - wseq (φ m)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h_eq : ∀ m, ‖tseq (φ m) • (yseq (φ m) - x) - wseq (φ m)‖ =
          tseq (φ m) * ‖xseq (φ m) - x‖ := fun m ↦ by
        dsimp only [wseq]
        rw [← smul_sub, show (yseq (φ m) - x) - (yseq (φ m) - xseq (φ m)) = xseq (φ m) - x by
          abel, norm_smul, Real.norm_of_nonneg (ht_nonneg (φ m))]
      simp_rw [h_eq]
      refine squeeze_zero (g := fun m ↦ T * ‖xseq (φ m) - x‖)
        (fun m ↦ mul_nonneg (ht_nonneg (φ m)) (norm_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_right (hT _ ⟨φ m, rfl⟩) (norm_nonneg _)) ?_
      have hnorm_tend : Filter.Tendsto (fun m ↦ ‖xseq (φ m) - x‖) Filter.atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          (by simpa [sub_self] using hx_tend.sub (tendsto_const_nhds (x := x)))
      simpa only [mul_zero] using hnorm_tend.const_mul T
    have h_new_tend : Filter.Tendsto (fun m ↦ tseq (φ m) • (yseq (φ m) - x))
        Filter.atTop (nhds z) := by
      have h1 := (hw_tend.comp hφ_mono.tendsto_atTop).add h_diff_tend
      have h_eq : (fun m ↦ (wseq ∘ φ) m + (tseq (φ m) • (yseq (φ m) - x) - wseq (φ m))) =
          fun m ↦ tseq (φ m) • (yseq (φ m) - x) := funext fun m ↦ by
        dsimp only [Function.comp_def]; abel
      simpa only [h_eq, add_zero] using h1
    have hz_x : z ∈ convexTangentCone (convexHull ℝ S) x := by
      rw [convexTangentCone_def]
      refine isClosed_closure.mem_of_tendsto h_new_tend (Filter.Eventually.of_forall fun m ↦ ?_)
      exact subset_closure ⟨tseq (φ m), ht_nonneg (φ m), yseq (φ m), hy_mem (φ m), rfl⟩
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxS, hz_x⟩⟩

private lemma sInf_conical_eq_iUnion {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f) (hS_nt : S.Nontrivial) :
    sInf {sInf {f z | z ∈ convexTangentCone (convexHull ℝ S) x ∩ Metric.sphere 0 1} |
        x ∈ S} =
      sInf {f z | z ∈ (⋃ x ∈ S, convexTangentCone (convexHull ℝ S) x) ∩ Metric.sphere 0 1} := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ S, convexTangentCone (convexHull ℝ S) x
  have hSph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
    obtain ⟨x, hx⟩ := hS_nt.nonempty
    obtain ⟨u, _, huS⟩ := exists_mem_convexTangentCone_sphere hS_nt hx
    exact ⟨u, huS⟩
  obtain ⟨w0, hw0_mem, hw0_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hSph_ne hf.continuousOn
  have hU_bdd : BddBelow {f z | z ∈ U ∩ Metric.sphere 0 1} :=
    ⟨f w0, by rintro _ ⟨w, ⟨_, hwS⟩, rfl⟩; exact hw0_min hwS⟩
  have h_le : ∀ x ∈ S, sInf {f z | z ∈ U ∩ Metric.sphere 0 1} ≤
      sInf {f z | z ∈ convexTangentCone (convexHull ℝ S) x ∩ Metric.sphere 0 1} := by
    intro x hx
    obtain ⟨u, hu⟩ := exists_mem_convexTangentCone_sphere hS_nt hx
    refine csInf_le_csInf hU_bdd ⟨f u, u, hu, rfl⟩ ?_
    rintro _ ⟨w, ⟨hwT, hwS⟩, rfl⟩
    exact ⟨w, ⟨Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hwT⟩⟩, hwS⟩, rfl⟩
  have hU_ne : (U ∩ Metric.sphere 0 1).Nonempty := by
    obtain ⟨x, hx⟩ := hS_nt.nonempty
    obtain ⟨u, huT, huS⟩ := exists_mem_convexTangentCone_sphere hS_nt hx
    exact ⟨u, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, huT⟩⟩, huS⟩
  have h_outer_bdd : BddBelow
      {sInf {f z | z ∈ convexTangentCone (convexHull ℝ S) x ∩ Metric.sphere 0 1} | x ∈ S} :=
    ⟨sInf {f z | z ∈ U ∩ Metric.sphere 0 1}, by rintro _ ⟨x, hx, rfl⟩; exact h_le x hx⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (let ⟨u, hu⟩ := hU_ne; ⟨f u, u, hu, rfl⟩) ?_
    rintro _ ⟨z, ⟨hzU, hzS⟩, rfl⟩
    rcases Set.mem_iUnion.mp hzU with ⟨x, hxU⟩
    rcases Set.mem_iUnion.mp hxU with ⟨hx, hzT⟩
    have hK_bdd : BddBelow
        {f w | w ∈ convexTangentCone (convexHull ℝ S) x ∩ Metric.sphere 0 1} :=
      ⟨f w0, by rintro _ ⟨w, ⟨_, hwS⟩, rfl⟩; exact hw0_min hwS⟩
    exact le_trans (csInf_le h_outer_bdd ⟨x, hx, rfl⟩) (csInf_le hK_bdd ⟨z, ⟨hzT, hzS⟩, rfl⟩)
  · obtain ⟨x0, hx0⟩ := hS_nt.nonempty
    refine le_csInf ⟨_, x0, hx0, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; exact h_le x hx

/-- For nontrivial `S`, `unifMinSingVal M S` equals `conicalMinSingVal M` on the union of the
tangent cones over `S`. -/
theorem unifMinSingVal_eq_conicalMinSingVal_iUnion {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {S : Set (EuclideanSpace ℝ (Fin n))} (hS_nt : S.Nontrivial) :
    unifMinSingVal M S =
      conicalMinSingVal M (⋃ x ∈ S, convexTangentCone (convexHull ℝ S) x) := by
  rw [unifMinSingVal_def, conicalMinSingVal_def]
  simp_rw [conicalMinSingVal_def]
  exact sInf_conical_eq_iUnion (fun z ↦ ‖M.toEuclideanLin z‖)
    (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional _)) hS_nt

/-- For nontrivial `S`, `unifMinRayleigh M S` equals `conicalMinRayleigh M` on the union of the
tangent cones over `S`. -/
theorem unifMinRayleigh_eq_conicalMinRayleigh_iUnion {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {S : Set (EuclideanSpace ℝ (Fin n))} (hS_nt : S.Nontrivial) :
    unifMinRayleigh M S =
      conicalMinRayleigh M (⋃ x ∈ S, convexTangentCone (convexHull ℝ S) x) := by
  rw [unifMinRayleigh_def, conicalMinRayleigh_def]
  simp_rw [conicalMinRayleigh_def]
  exact sInf_conical_eq_iUnion (fun z ↦ ⟪M.toEuclideanLin z, z⟫)
    ((LinearMap.continuous_of_finiteDimensional _).inner continuous_id) hS_nt

/-- **Appendix A (singular-value version)**: under compactness of `S`, nontriviality, restricted
injectivity on every `convexTangentCone (convexHull ℝ S) x` (`x ∈ S`), and the core outer limit
inclusion, `0 < unifMinSingVal (B * A) S`. -/
theorem app_general_uniformization_singVal {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_comp : IsCompact S) (hS_nt : S.Nontrivial)
    (h_inj : ∀ x ∈ S, ∀ z ∈ convexTangentCone (convexHull ℝ S) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (h_core : ∀ xseq : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, xseq k ∈ S) →
      coreOuterLimit (fun k ↦ convexTangentCone (convexHull ℝ S) (xseq k)) ⊆
        ⋃ x ∈ S, convexTangentCone (convexHull ℝ S) x) :
    0 < unifMinSingVal (B * A) S := by
  rw [unifMinSingVal_eq_conicalMinSingVal_iUnion (B * A) hS_nt, conicalMinSingVal_def]
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ S, convexTangentCone (convexHull ℝ S) x
  have hU_closed : IsClosed U := isClosed_iUnion_convexTangentCone hS_comp h_core
  have hcomp : IsCompact (U ∩ Metric.sphere 0 1) := (isCompact_sphere 0 1).inter_left hU_closed
  have hU_ne : (U ∩ Metric.sphere 0 1).Nonempty := by
    obtain ⟨x, hx⟩ := hS_nt.nonempty
    obtain ⟨u, huT, huS⟩ := exists_mem_convexTangentCone_sphere hS_nt hx
    exact ⟨u, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, huT⟩⟩, huS⟩
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ ‖(B * A).toEuclideanLin z‖ :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hcomp.exists_isMinOn hU_ne hcont.continuousOn
  have hmin_eq :
      sInf {‖(B * A).toEuclideanLin z‖ | z ∈ U ∩ Metric.sphere 0 1} =
        ‖(B * A).toEuclideanLin z0‖ := by
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩ ⟨z0, hz0_mem, rfl⟩)
      (le_csInf ⟨‖(B * A).toEuclideanLin z0‖, z0, hz0_mem, rfl⟩ ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact hz0_min hw
  rw [hmin_eq, norm_pos_iff]
  intro h0
  have hz0_ne : z0 ≠ 0 := by
    intro hzero
    have hs := hz0_mem.2
    rw [Metric.mem_sphere, dist_zero_right, hzero, norm_zero] at hs
    norm_num at hs
  rcases Set.mem_iUnion.mp hz0_mem.1 with ⟨x, hxU⟩
  rcases Set.mem_iUnion.mp hxU with ⟨hx, hzT⟩
  exact hz0_ne (h_inj x hx z0 hzT h0)

/-- **Appendix A (Rayleigh-quotient version)**: under `(B * A).PosSemidef`, compactness of `S`,
nontriviality, restricted injectivity on every `convexTangentCone (convexHull ℝ S) x` (`x ∈ S`),
and the core outer limit inclusion, `0 < unifMinRayleigh (B * A) S`. -/
theorem app_general_uniformization_rayleigh {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hBA : (B * A).PosSemidef) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_comp : IsCompact S) (hS_nt : S.Nontrivial)
    (h_inj : ∀ x ∈ S, ∀ z ∈ convexTangentCone (convexHull ℝ S) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (h_core : ∀ xseq : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, xseq k ∈ S) →
      coreOuterLimit (fun k ↦ convexTangentCone (convexHull ℝ S) (xseq k)) ⊆
        ⋃ x ∈ S, convexTangentCone (convexHull ℝ S) x) :
    0 < unifMinRayleigh (B * A) S := by
  rw [unifMinRayleigh_eq_conicalMinRayleigh_iUnion (B * A) hS_nt]
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ S, convexTangentCone (convexHull ℝ S) x
  have hU_closed : IsClosed U := isClosed_iUnion_convexTangentCone hS_comp h_core
  have hU_ne : (U ∩ Metric.sphere 0 1).Nonempty := by
    obtain ⟨x, hx⟩ := hS_nt.nonempty
    obtain ⟨u, huT, huS⟩ := exists_mem_convexTangentCone_sphere hS_nt hx
    exact ⟨u, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, huT⟩⟩, huS⟩
  refine (conicalMinRayleigh_pos_of_restricted_injectivity hBA hU_closed hU_ne ?_).1
  intro z hz h0
  rcases Set.mem_iUnion.mp hz with ⟨x, hxU⟩
  rcases Set.mem_iUnion.mp hxU with ⟨hx, hzT⟩
  exact h_inj x hx z hzT h0

end AppendixA

/-! ### 3. Reverse Wasserstein Inequality on Bounded Support -/

section ReverseWasserstein

/-- Reverse Wasserstein inequality for probability measures supported on a bounded set `X`:
for `0 < p ≤ q`, `W_q(μ, ν) ≤ diam(X) ^ (1 - p / q) * W_p(μ, ν) ^ (p / q)`. -/
theorem wasserstein_reverse_le {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : Bornology.IsBounded X) {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ Xᶜ = 0) (hν : ν Xᶜ = 0) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν).toReal ≤
      (Metric.diam X) ^ (1 - p / q) *
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ (p / q) :=
  MeasureTheory.wassersteinEDist_toReal_le_diam_mul_rpow
    (fun _ hx _ hy ↦ Metric.dist_le_diam_of_mem hX hx hy) Metric.diam_nonneg hμ hν hp hpq

end ReverseWasserstein

/-! ### 4. Bures–Wasserstein Noise Formula and Matched-Covariance Bound (Remark 3.7) -/

section BuresNoise

private lemma matrix_proj_mul_of_rangeBInV {n r m : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hP : IsOrthonormalCols P) (hB : RangeBInV P B) :
    P * (Pᵀ * B) = B := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun u ↦ ?_
  rw [← Matrix.mul_assoc, toEuclideanLin_mul_apply]
  have hmem : B.toEuclideanLin u ∈ LinearMap.range P.toEuclideanLin :=
    (subspaceV_def P) ▸ ((rangeBInV_iff P B).mp hB (LinearMap.mem_range_self _ u))
  exact (mem_range_toEuclideanLin_iff_proj hP _).mp hmem

private lemma isometry_toEuclideanLin_of_isOrthonormalCols {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} (hP : IsOrthonormalCols P) :
    Isometry P.toEuclideanLin :=
  AddMonoidHomClass.isometry_of_norm P.toEuclideanLin
    (norm_toEuclideanLin_of_isOrthonormalCols hP)

private lemma pushforward_gammaB_noise_eq_map_P {n r m : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {S_E : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsOrthonormalCols P) (hB : RangeBInV P B) (hSE : S_E.PosSemidef) (γ : ℝ) :
    (ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin) =
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin r))
        (γ ^ 2 • (Pᵀ * B * S_E * Bᵀ * P))).map P.toEuclideanLin := by
  let L : Matrix (Fin r) (Fin m) ℝ := γ • (Pᵀ * B)
  have hcomp :
      (⇑(γ • B.toEuclideanLin) : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) =
        P.toEuclideanLin ∘ L.toEuclideanLin := by
    funext u
    have hPB : P * L = γ • B := by
      dsimp only [L]
      rw [Matrix.mul_smul, matrix_proj_mul_of_rangeBInV hP hB]
    have hsmul : (γ • B).toEuclideanLin u = (γ • B.toEuclideanLin) u := by
      rw [map_smul, LinearMap.smul_apply]
    rw [Function.comp_apply, ← toEuclideanLin_mul_apply, hPB, hsmul]
  have hP_meas : Measurable P.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hL_meas : Measurable L.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [hcomp, ← Measure.map_map hP_meas hL_meas]
  have h_aff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) hSE L 0
  simp only [add_zero, map_zero] at h_aff
  rw [h_aff]
  congr 1
  have hL_eq : L * S_E * Lᵀ = γ ^ 2 • (Pᵀ * B * S_E * Bᵀ * P) := by
    dsimp only [L]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    simp only [Matrix.mul_assoc]
  rw [hL_eq]

/-- Closed-form Bures–Wasserstein distance (`main.tex:1276-1279`) between `(γ • B)_# N(0, S_E)`
and `N(0, S_Υ)` when `ran(B) ≤ V` and `0 ≤ γ`. -/
theorem wassersteinEDist_two_gammaB_noise_eq_bures {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {S_E : Matrix (Fin m) (Fin m) ℝ}
    (hNoise : NoiseCovModel P S_Υ) (hB : RangeBInV P B) (hSE : S_E.PosDef)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (TauCeti.wassersteinEDist 2
        ((ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin))
        (noiseMeasure P (reducedCov P S_Υ))).toReal =
      Real.sqrt
        (γ ^ 2 * Matrix.trace (B * S_E * Bᵀ) + Matrix.trace (reducedCov P S_Υ) -
          2 * γ * Matrix.trace (CFC.sqrt (CFC.sqrt (reducedCov P S_Υ) *
            (Pᵀ * B * S_E * Bᵀ * P) * CFC.sqrt (reducedCov P S_Υ)))) := by
  obtain ⟨_, hP, _, _, hS_tilde⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  set S_tilde : Matrix (Fin r) (Fin r) ℝ := reducedCov P S_Υ
  set Q : Matrix (Fin r) (Fin r) ℝ := Pᵀ * B * S_E * Bᵀ * P
  have hQ_psd : Q.PosSemidef := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc] using
      hSE.posSemidef.mul_mul_conjTranspose_same (Pᵀ * B)
  have hγQ_psd : (γ ^ 2 • Q).PosSemidef := hQ_psd.smul (sq_nonneg γ)
  have hP_iso : Isometry P.toEuclideanLin := isometry_toEuclideanLin_of_isOrthonormalCols hP
  have hP_emb : MeasurableEmbedding P.toEuclideanLin := hP_iso.isClosedEmbedding.measurableEmbedding
  rw [pushforward_gammaB_noise_eq_map_P hP hB hSE.posSemidef γ, noiseMeasure_def,
    TauCeti.wassersteinEDist_map_eq hP_emb hP_iso,
    TauCeti.wassersteinEDist_comm continuous_edist.measurable 2,
    TauCeti.wassersteinEDist_two_multivariateGaussian hS_tilde hγQ_psd 0 0,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), TauCeti.gaussianWassersteinSq_def]
  have htr_Q : Matrix.trace Q = Matrix.trace (B * S_E * Bᵀ) := by
    calc Matrix.trace Q
        = Matrix.trace ((Pᵀ * (B * S_E * Bᵀ)) * P) := by simp only [Q, Matrix.mul_assoc]
      _ = Matrix.trace (P * (Pᵀ * (B * S_E * Bᵀ))) := Matrix.trace_mul_comm _ P
      _ = Matrix.trace ((P * (Pᵀ * B)) * (S_E * Bᵀ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (B * S_E * Bᵀ) := by
          rw [matrix_proj_mul_of_rangeBInV hP hB]; simp only [Matrix.mul_assoc]
  have hM0_psd : (CFC.sqrt S_tilde * Q * CFC.sqrt S_tilde).PosSemidef := by
    set R := CFC.sqrt S_tilde
    have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S_tilde)
    simpa only [hR_psd.isHermitian.eq] using hQ_psd.mul_mul_conjTranspose_same R
  set M₀ : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt S_tilde * Q * CFC.sqrt S_tilde
  have hM0_nn : 0 ≤ M₀ := Matrix.nonneg_iff_posSemidef.mpr hM0_psd
  have hsqrt_smul : CFC.sqrt (CFC.sqrt S_tilde * (γ ^ 2 • Q) * CFC.sqrt S_tilde) =
      γ • CFC.sqrt M₀ := by
    have hmul : CFC.sqrt S_tilde * (γ ^ 2 • Q) * CFC.sqrt S_tilde = γ ^ 2 • M₀ := by
      simp only [M₀, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmul]
    refine CFC.sqrt_unique (b := γ • CFC.sqrt M₀) ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, CFC.sqrt_mul_sqrt_self M₀]
    · exact Matrix.nonneg_iff_posSemidef.mpr
        ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M₀)).smul hγ)
  rw [sub_zero, norm_zero, sq, mul_zero, zero_add, Matrix.trace_smul, smul_eq_mul, htr_Q,
    hsqrt_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1; ring

/-- Matched-covariance case (`main.tex:494-497`, Remark 3.7): when `S_Υ = γ ^ 2 • (B * S_E * Bᵀ)`,
the pushforward `(γ • B)_# N(0, S_E)` coincides with `noiseMeasure P (reducedCov P S_Υ)` so their
Wasserstein-2 distance vanishes, and `tr(reducedCov P S_Υ) ≤ γ ^ 2 * ‖B‖ ^ 2 * λ_max(S_E) * r`. -/
theorem bures_noise_zero_of_matched_cov {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {S_E : Matrix (Fin m) (Fin m) ℝ}
    (hNoise : NoiseCovModel P S_Υ) (hB : RangeBInV P B) (hSE : S_E.PosDef)
    {γ : ℝ} (hmatch : S_Υ = γ ^ 2 • (B * S_E * Bᵀ)) :
    (ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin) =
        noiseMeasure P (reducedCov P S_Υ) ∧
      TauCeti.wassersteinEDist 2
          ((ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin))
          (noiseMeasure P (reducedCov P S_Υ)) = 0 ∧
      Matrix.trace (reducedCov P S_Υ) ≤
        γ ^ 2 * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ ^ 2 * lambdaMax S_E *
          (r : ℝ) := by
  obtain ⟨hr, hP, _, _, hS_tilde⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  have hcov : reducedCov P S_Υ = γ ^ 2 • (Pᵀ * B * S_E * Bᵀ * P) := by
    rw [reducedCov_def, hmatch, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have hW_eq : (ProbabilityTheory.multivariateGaussian 0 S_E).map (γ • B.toEuclideanLin) =
      noiseMeasure P (reducedCov P S_Υ) := by
    rw [pushforward_gammaB_noise_eq_map_P hP hB hSE.posSemidef γ, hcov, noiseMeasure_def]
  refine ⟨hW_eq, by rw [hW_eq, TauCeti.wassersteinEDist_self], ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : B * S_E * Bᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [reducedCov_def, hmatch, hzero, smul_zero, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.trace_zero]
    have hlam0 : lambdaMax S_E = 0 := by
      rw [lambdaMax_def]
      have hempty : {⟪S_E.toEuclideanLin u, u⟫ |
          (u : EuclideanSpace ℝ (Fin 0)) (_ : ‖u‖ = 1)} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro u hu; rw [Subsingleton.elim u 0, norm_zero] at hu; norm_num at hu
      rw [hempty, Real.sSup_empty]
    rw [hlam0, mul_zero, zero_mul]
  · have hB_adj : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖Bᵀ.toEuclideanLin y‖ ≤ ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖y‖ := by
      intro y
      by_cases h0 : ‖Bᵀ.toEuclideanLin y‖ = 0
      · rw [h0]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · have hpos : 0 < ‖Bᵀ.toEuclideanLin y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hBadj : Bᵀ.toEuclideanLin = B.toEuclideanLin.adjoint := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
        have hsq : ‖Bᵀ.toEuclideanLin y‖ ^ 2 ≤
            (‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖y‖) *
              ‖Bᵀ.toEuclideanLin y‖ := by
          rw [← real_inner_self_eq_norm_sq, hBadj, LinearMap.adjoint_inner_left]
          calc ⟪y, B.toEuclideanLin (B.toEuclideanLin.adjoint y)⟫
              ≤ ‖y‖ * ‖B.toEuclideanLin (B.toEuclideanLin.adjoint y)‖ := real_inner_le_norm _ _
            _ ≤ ‖y‖ * (‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ *
                  ‖B.toEuclideanLin.adjoint y‖) :=
                mul_le_mul_of_nonneg_left
                  ((LinearMap.toContinuousLinearMap B.toEuclideanLin).le_opNorm _) (norm_nonneg _)
            _ = (‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖y‖) *
                  ‖B.toEuclideanLin.adjoint y‖ := by ring
        exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
    have hlam_max_le : lambdaMax (reducedCov P S_Υ) ≤
        γ ^ 2 * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ ^ 2 * lambdaMax S_E := by
      rw [lambdaMax_def]
      refine csSup_le ⟨_, hS_tilde.isHermitian.eigenvectorBasis ⟨0, hr⟩,
        hS_tilde.isHermitian.eigenvectorBasis.orthonormal.1 ⟨0, hr⟩, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [hcov, map_smul, LinearMap.smul_apply, real_inner_smul_left]
      have hquad : ⟪(Pᵀ * B * S_E * Bᵀ * P).toEuclideanLin u, u⟫ =
          ⟪S_E.toEuclideanLin (Bᵀ.toEuclideanLin (P.toEuclideanLin u)),
            Bᵀ.toEuclideanLin (P.toEuclideanLin u)⟫ := by
        have hadjP : Pᵀ.toEuclideanLin = P.toEuclideanLin.adjoint := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint P
        have hadjB : Bᵀ.toEuclideanLin = B.toEuclideanLin.adjoint := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
        calc ⟪(Pᵀ * B * S_E * Bᵀ * P).toEuclideanLin u, u⟫
            = ⟪Pᵀ.toEuclideanLin ((B * (S_E * (Bᵀ * P))).toEuclideanLin u), u⟫ := by
              simp only [Matrix.mul_assoc, toEuclideanLin_mul_apply]
          _ = ⟪(B * (S_E * (Bᵀ * P))).toEuclideanLin u, P.toEuclideanLin u⟫ := by
              rw [hadjP, LinearMap.adjoint_inner_left]
          _ = ⟪B.toEuclideanLin ((S_E * (Bᵀ * P)).toEuclideanLin u), P.toEuclideanLin u⟫ := by
              rw [toEuclideanLin_mul_apply]
          _ = ⟪(S_E * (Bᵀ * P)).toEuclideanLin u, Bᵀ.toEuclideanLin (P.toEuclideanLin u)⟫ := by
              rw [← LinearMap.adjoint_inner_right, ← hadjB]
          _ = ⟪S_E.toEuclideanLin (Bᵀ.toEuclideanLin (P.toEuclideanLin u)),
                Bᵀ.toEuclideanLin (P.toEuclideanLin u)⟫ := by
              simp only [toEuclideanLin_mul_apply]
      rw [hquad]
      set v := Bᵀ.toEuclideanLin (P.toEuclideanLin u)
      have hv_norm : ‖v‖ ≤ ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ := by
        simpa [v, norm_toEuclideanLin_of_isOrthonormalCols hP, hu] using hB_adj (P.toEuclideanLin u)
      have hSE_nn : 0 ≤ lambdaMax S_E :=
        le_trans (lambdaMin_nonneg hSE.posSemidef hm) (lambdaMin_le_lambdaMax hSE.posSemidef hm)
      have hv_sq : ‖v‖ ^ 2 ≤ ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
      have hle : ⟪S_E.toEuclideanLin v, v⟫ ≤
          ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ ^ 2 * lambdaMax S_E := by
        calc ⟪S_E.toEuclideanLin v, v⟫
            ≤ lambdaMax S_E * ‖v‖ ^ 2 := inner_le_lambdaMax_mul_norm_sq hSE.posSemidef hm v
          _ ≤ lambdaMax S_E * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hv_sq hSE_nn
          _ = ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ ^ 2 * lambdaMax S_E := mul_comm _ _
      calc γ ^ 2 * ⟪S_E.toEuclideanLin v, v⟫
          ≤ γ ^ 2 * (‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ ^ 2 * lambdaMax S_E) :=
            mul_le_mul_of_nonneg_left hle (sq_nonneg γ)
        _ = γ ^ 2 * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ ^ 2 * lambdaMax S_E := by
            ring
    exact le_trans (trace_le_lambdaMax_mul_dim hS_tilde.posSemidef hr)
      (mul_le_mul_of_nonneg_right hlam_max_le (Nat.cast_nonneg r))

end BuresNoise

end

end Papers.arxiv_2607_29525
