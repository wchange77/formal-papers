module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper,
   "Localization from Pseudoranges: Quadrics and Duality", arXiv:2605.28436,
   https://arxiv.org/abs/2605.28436. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28436.SatelliteQuadric
public import Papers.arxiv_2605_28436.QuadricsOfRevolution

/-!
# The Case of Different Ranks

This module formalizes Section 6 of Mireille Boutin and Gregor Kemper,
"Localization from Pseudoranges: Quadrics and Duality" (`arXiv:2605.28436`), under standard Lean
axioms.

## Main declarations

* `rank_gpsB_eq_finrank_satDirSubspace_add_one`, `two_le_of_diffRank`,
  `rank_gpsB_eq_sub_one_of_rank_gpsA_eq`, `finrank_satDirSubspace_of_diffRank`,
  `finrank_satDirSubspace_orthogonal_of_diffRank`, `ker_gpsA_inl_eq_zero`: rank, dimension, and
  kernel properties under the different-rank hypothesis `rank A = m` and `rank B < m`.
* `diffRankB0`, `diffRankV`, `diffRankBeta`: uniquely determined bias and affine-subspace auxiliary
  parameters (`b₀`, `v`, `β`) in the different-rank setting.
* `gpsSqSolSet_eq_of_diffRank_orthonormalBasis`, `gpsSqSolSet_eq_of_diffRank`,
  `solQuadric_eq_affineSphere_of_diffRank`: characterization of the squared solution set and
  solution quadric as a sphere in `v + Uᗮ`.
* `diffRankSatLocusQuad`, `gpsSqSolSet_snoc_of_rank_gpsB_snoc_eq`, `sat_mem_diffRankSatLocusQuad`,
  `diffRankSatLocusQuad_subset_satLocus`, `satLocus_eq_diffRankSatLocusQuad_of_nontrivial`:
  row-appended solution characterization and dual satellite locus in the different-rank setting,
  together with the pseudorange-inequality criterion for the unsquared global positioning system.
* `card_le_add_one_of_rank_gpsA_nontrivial`, `satQuadric_of_not_affineIndependent`,
  `solQuadric_of_not_affineIndependent`, `satQuadric_of_rank_gpsA_of_all_eq`,
  `solQuadric_of_rank_gpsA_of_all_eq`, `trichotomy_of_rank_gpsA_nontrivial`: complete duality and
  geometry summary for non-generic satellites and equal pseudoranges.

## Source correspondence

* `\label{sRank}`, `\label{eqVbeta2}`: `rank_gpsB_eq_sub_one_of_rank_gpsA_eq`,
  `existsUnique_diffRankB0`, `diffRankB0`, `existsUnique_diffRankVBeta`, `diffRankV`,
  `diffRankBeta`.
* `\label{tSol2}`: `gpsSqSolSet_eq_of_diffRank_orthonormalBasis`, `gpsSqSolSet_eq_of_diffRank`,
  `diffRankV_mem_satAffSubspace`, `solQuadric_eq_affineSphere_of_diffRank`,
  `satAffSubspace_eq_mk'_diffRankV`.
* `\label{tSat2}`, `\label{tSat2C}`: `diffRankSatLocusQuad`,
  `sat_mem_diffRankSatLocusQuad`, `diffRankSatLocusQuad_subset_satLocus`,
  `satLocus_eq_diffRankSatLocusQuad_of_nontrivial`.
* `\label{lSat2}`: `gpsSqSolSet_snoc_of_rank_gpsB_snoc_eq`.
* `\label{rIneq}`: `sub_diffRankB0_eq_sqrt_or_neg_sqrt`, `gpsSolSet_eq_ite_of_diffRank`,
  `gpsSolSet_nonempty_iff_le_of_diffRank`, `gpsSolSet_nonempty_iff_eq_sqrt_of_diffRank`.
* `\label{tSolSat2}`, `\label{tSolSat2B2}`:
  `card_le_add_one_of_rank_gpsA_nontrivial`, `satQuadric_of_not_affineIndependent`,
  `solQuadric_of_not_affineIndependent`, `satQuadric_of_rank_gpsA_of_all_eq`,
  `solQuadric_of_rank_gpsA_of_all_eq`, `trichotomy_of_rank_gpsA_nontrivial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Matrix Submodule

/-! ## Rank properties and auxiliary parameters `b₀`, `v`, `β` -/

section RankAndParameters
variable {n m k : ℕ}

/-- General identity `(gpsB s).rank = finrank (satDirSubspace s) + 1` whenever `0 < m`. -/
theorem rank_gpsB_eq_finrank_satDirSubspace_add_one (s : Fin m → Eucl n) (hm : 0 < m) :
    (gpsB s).rank = Module.finrank ℝ (satDirSubspace s) + 1 := by
  let w := stdOrthonormalBasis ℝ ↥(satDirSubspace s)ᗮ
  have hker : Module.finrank ℝ (LinearMap.ker (gpsB s).mulVecLin) =
      Module.finrank ℝ ↥(satDirSubspace s)ᗮ := by
    simpa using Module.finrank_eq_card_basis (gpsBKerBasis s w hm)
  have hrn := LinearMap.finrank_range_add_finrank_ker (gpsB s).mulVecLin
  rw [← Matrix.rank, hker, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unique] at hrn
  have hU := (satDirSubspace s).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hU
  omega

/-- The strict rank drop `(gpsB s).rank < m` automatically implies `2 ≤ m`. -/
theorem two_le_of_diffRank {s : Fin m → Eucl n} (hB : (gpsB s).rank < m) : 2 ≤ m := by
  by_contra hlt
  have hle : m ≤ 1 := by omega
  have hsub : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr hle
  have haff : AffineIndependent ℝ s := affineIndependent_of_subsingleton ℝ s
  have heq : (gpsB s).rank = m := (rank_gpsB_eq_iff_affineIndependent s).mpr haff
  omega

private theorem range_gpsA_eq_sup_range_gpsB (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    LinearMap.range (gpsA s t).mulVecLin =
      Submodule.span ℝ {fun i : Fin m ↦ -2 * t i} ⊔ LinearMap.range (gpsB s).mulVecLin := by
  refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr ?_) ?_)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨b, v, lam, rfl⟩ := vecTriple_surjective z
    have heq : (gpsA s t).mulVecLin (vecTriple b v lam) =
        b • (fun i : Fin m ↦ -2 * t i) + (gpsB s).mulVecLin (vecPair v lam) := by
      ext i
      simp only [mulVecLin_apply, gpsA_mulVec_vecTriple, gpsB_mulVec_vecPair, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ b
      (Submodule.subset_span rfl))) (Submodule.mem_sup_right ⟨vecPair v lam, rfl⟩)
  · rintro _ rfl
    refine ⟨vecTriple 1 0 0, ?_⟩
    ext i
    simp
  · rintro _ ⟨z, rfl⟩
    obtain ⟨v, lam, rfl⟩ := vecPair_surjective z
    exact ⟨vecTriple 0 v lam, gpsA_mulVec_vecTriple_zero s t v lam⟩

/-- Deleting the first column of `gpsA s t` drops the rank by at most `1`. -/
theorem rank_gpsA_le_rank_gpsB_add_one (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    (gpsA s t).rank ≤ (gpsB s).rank + 1 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ {fun i : Fin m ↦ -2 * t i}) (LinearMap.range (gpsB s).mulVecLin)
  rw [← range_gpsA_eq_sup_range_gpsB] at hsum
  have hspan : Module.finrank ℝ (Submodule.span ℝ {fun i : Fin m ↦ -2 * t i}) ≤ 1 := by
    simpa using (finrank_span_le_card ({fun i : Fin m ↦ -2 * t i} : Set (Fin m → ℝ)))
  have hA : (gpsA s t).rank = Module.finrank ℝ (LinearMap.range (gpsA s t).mulVecLin) := rfl
  have hB : (gpsB s).rank = Module.finrank ℝ (LinearMap.range (gpsB s).mulVecLin) := rfl
  omega

/-- Under `(gpsA s t).rank = m` and `(gpsB s).rank < m`, `(gpsB s).rank = m - 1`. -/
theorem rank_gpsB_eq_sub_one_of_rank_gpsA_eq {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) : (gpsB s).rank = m - 1 := by
  have hle := rank_gpsA_le_rank_gpsB_add_one s t
  omega

/-- Any configuration with `(gpsA s t).rank = m` satisfies `m ≤ n + 2`. -/
theorem card_le_add_two_of_rank_gpsA_eq {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) : m ≤ n + 2 := by
  have hle := Matrix.rank_le_card_width (gpsA s t)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hle
  omega

/-- Under `(gpsA s t).rank = m` and `(gpsB s).rank < m`, `satDirSubspace s` has dimension
`m - 2`. -/
theorem finrank_satDirSubspace_of_diffRank {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    Module.finrank ℝ (satDirSubspace s) = m - 2 := by
  have hm2 : 2 ≤ m := two_le_of_diffRank hB
  have hB1 : (gpsB s).rank = m - 1 := rank_gpsB_eq_sub_one_of_rank_gpsA_eq hA hB
  have hid := rank_gpsB_eq_finrank_satDirSubspace_add_one s (by omega)
  omega

/-- Under `(gpsA s t).rank = m` and `(gpsB s).rank < m`, `(satDirSubspace s)ᗮ` has dimension
`n + 2 - m`. -/
theorem finrank_satDirSubspace_orthogonal_of_diffRank {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    Module.finrank ℝ ↥(satDirSubspace s)ᗮ = n + 2 - m := by
  have hm2 : 2 ≤ m := two_le_of_diffRank hB
  have hmn : m ≤ n + 2 := card_le_add_two_of_rank_gpsA_eq hA
  have hU := finrank_satDirSubspace_of_diffRank hA hB
  have hsum := (satDirSubspace s).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  omega

/-- When `(gpsA s t).rank = m`, `(gpsA s t).mulVec` is surjective. -/
theorem mulVec_gpsA_surjective {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) : Function.Surjective (gpsA s t).mulVec := by
  have hrange : LinearMap.range (gpsA s t).mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank, hA, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  intro y
  simpa using (hrange ▸ Submodule.mem_top : y ∈ LinearMap.range (gpsA s t).mulVecLin)

/-- Under `(gpsA s t).rank = m` and `(gpsB s).rank < m`, every vector in `ker (gpsA s t)` has
first coordinate `0`. -/
theorem ker_gpsA_inl_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m)
    {z : Unit ⊕ (Fin n ⊕ Unit) → ℝ} (hz : z ∈ LinearMap.ker (gpsA s t).mulVecLin) :
    z (Sum.inl ()) = 0 := by
  by_contra hb0
  obtain ⟨b, v, lam, rfl⟩ := vecTriple_surjective z
  simp only [vecTriple_inl] at hb0
  rw [LinearMap.mem_ker, mulVecLin_apply] at hz
  have hcol : (fun i : Fin m ↦ -2 * t i) ∈ LinearMap.range (gpsB s).mulVecLin := by
    refine ⟨(-b⁻¹) • vecPair v lam, ?_⟩
    ext i
    have hi := congrFun hz i
    simp only [gpsA_mulVec_vecTriple, Pi.zero_apply] at hi
    rw [mulVecLin_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, gpsB_mulVec_vecPair]
    have heq : 2 * inner ℝ (s i) v - lam = 2 * t i * b := by linarith
    rw [heq]
    field_simp [hb0]
  have htop : LinearMap.range (gpsA s t).mulVecLin = LinearMap.range (gpsB s).mulVecLin := by
    rw [range_gpsA_eq_sup_range_gpsB, sup_eq_right]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hcol)
  have hrank : (gpsA s t).rank = (gpsB s).rank := by
    change Module.finrank ℝ (LinearMap.range (gpsA s t).mulVecLin) =
      Module.finrank ℝ (LinearMap.range (gpsB s).mulVecLin)
    rw [htop]
  omega

/-- Existence and uniqueness of the bias parameter `b₀` whenever `(gpsA s t).rank = m` and
`(gpsB s).rank < m`. -/
theorem existsUnique_diffRankB0 {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    ∃! b₀ : ℝ, ∃ (v' : Eucl n) (lam : ℝ),
      (gpsA s t).mulVec (vecTriple b₀ v' lam) = fun i ↦ ‖s i‖ ^ 2 - t i ^ 2 := by
  obtain ⟨z, hz⟩ := mulVec_gpsA_surjective hA (fun i ↦ ‖s i‖ ^ 2 - t i ^ 2)
  obtain ⟨b₀, v', lam, rfl⟩ := vecTriple_surjective z
  refine ⟨b₀, ⟨v', lam, hz⟩, ?_⟩
  rintro b₁ ⟨v₁, lam₁, h1⟩
  have hker : vecTriple b₁ v₁ lam₁ - vecTriple b₀ v' lam ∈
      LinearMap.ker (gpsA s t).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, h1, hz, sub_self]
  have hinl := ker_gpsA_inl_eq_zero hA hB hker
  simp only [Pi.sub_apply, vecTriple_inl, sub_eq_zero] at hinl
  exact hinl

/-- The uniquely determined bias `b₀` in the different-rank setting (`0` otherwise). -/
def diffRankB0 (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ := by
  classical exact if h : (gpsA s t).rank = m ∧ (gpsB s).rank < m then
    Classical.choose (existsUnique_diffRankB0 h.1 h.2).exists
  else 0

theorem diffRankB0_spec {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    ∃ (v' : Eucl n) (lam : ℝ),
      (gpsA s t).mulVec (vecTriple (diffRankB0 s t) v' lam) = fun i ↦ ‖s i‖ ^ 2 - t i ^ 2 := by
  simp only [diffRankB0]
  split_ifs with h
  · exact Classical.choose_spec (existsUnique_diffRankB0 h.1 h.2).exists
  · exact absurd ⟨hA, hB⟩ h

theorem diffRankB0_eq_of_spec {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m)
    {b₀ : ℝ} {v' : Eucl n} {lam : ℝ}
    (hsol : (gpsA s t).mulVec (vecTriple b₀ v' lam) = fun i ↦ ‖s i‖ ^ 2 - t i ^ 2) :
    b₀ = diffRankB0 s t :=
  (existsUnique_diffRankB0 hA hB).unique ⟨v', lam, hsol⟩ (diffRankB0_spec hA hB)

/-- Every squared GPS solution `(b, x) ∈ gpsSqSolSet s t` in the different-rank setting has
bias `b = diffRankB0 s t`. -/
theorem eq_diffRankB0_of_mem_gpsSqSolSet {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m)
    {p : ℝ × Eucl n} (hp : p ∈ gpsSqSolSet s t) :
    p.1 = diffRankB0 s t := by
  rcases p with ⟨b, x⟩
  exact diffRankB0_eq_of_spec hA hB ((mem_gpsSqSolSet_iff_gpsA_mulVec s t b x).mp hp)

private theorem mem_orthogonal_of_gpsB_mulVec_eq {s : Fin m → Eucl n} (hm : 0 < m)
    {x : Eucl n} {lam : ℝ}
    (hB : ∀ i : Fin m, (gpsB s).mulVec (vecPair x lam) i =
      (gpsB s).mulVec (vecPair x lam) ⟨0, hm⟩) :
    x ∈ (satDirSubspace s)ᗮ := by
  rw [satDirSubspace_eq_span_sub s hm, Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    have hi := hB i
    simp only [gpsB_mulVec_vecPair] at hi
    rw [inner_sub_left]
    linarith
  | zero => simp
  | add _ _ _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul _ _ _ hu => rw [inner_smul_left, hu, mul_zero]

private theorem existsUnique_gpsB_mulVec_mem_satAffSubspace {s : Fin m → Eucl n} (hm : 0 < m)
    {rhs : Fin m → ℝ} (hrhs : rhs ∈ LinearMap.range (gpsB s).mulVecLin) :
    ∃! p : Eucl n × ℝ,
      (gpsB s).mulVec (vecPair p.1 p.2) = rhs ∧ p.1 ∈ satAffSubspace s := by
  obtain ⟨z₀, hz₀⟩ := hrhs
  obtain ⟨v₀, β₀, rfl⟩ := vecPair_surjective z₀
  let i₀ : Fin m := ⟨0, hm⟩
  let d : Eucl n := (satDirSubspace s).starProjection (v₀ - s i₀)
  let v : Eucl n := s i₀ + d
  let β : ℝ := β₀ - 2 * inner ℝ (s i₀) (v₀ - v)
  have hd_mem : d ∈ satDirSubspace s := (satDirSubspace s).starProjection_apply_mem _
  have hv_orth : v₀ - v ∈ (satDirSubspace s)ᗮ := by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := satDirSubspace s) (v₀ - s i₀)
    simpa [v, d, sub_sub] using h
  have hv_mem : v ∈ satAffSubspace s := by
    rw [mem_satAffSubspace_iff_sub_mem i₀]
    simpa [v] using hd_mem
  have hB : (gpsB s).mulVec (vecPair v β) = rhs := by
    ext i
    have hi := Submodule.inner_right_of_mem_orthogonal (sat_sub_mem_satDirSubspace s i i₀) hv_orth
    rw [inner_sub_left, sub_eq_zero] at hi
    have h0 := congrFun hz₀ i
    simp only [mulVecLin_apply, gpsB_mulVec_vecPair] at h0 ⊢
    rw [show inner ℝ (s i) v = inner ℝ (s i) v₀ - inner ℝ (s i) (v₀ - v) by
      rw [inner_sub_right]; ring, hi]
    simp only [β]
    linarith
  refine ⟨(v, β), ⟨hB, hv_mem⟩, ?_⟩
  rintro ⟨v', β'⟩ ⟨hB', hv'_mem⟩
  have hvorth : v' - v ∈ (satDirSubspace s)ᗮ :=
    mem_orthogonal_of_gpsB_mulVec_eq hm (lam := β' - β) fun i ↦ by
      have h1 := congrFun hB' i
      have h2 := congrFun hB i
      have h10 := congrFun hB' ⟨0, hm⟩
      have h20 := congrFun hB ⟨0, hm⟩
      simp only [gpsB_mulVec_vecPair] at h1 h2 h10 h20 ⊢
      rw [inner_sub_right, inner_sub_right]
      linarith
  have hvdir : v' - v ∈ satDirSubspace s := by
    rw [← satAffSubspace_direction]
    exact AffineSubspace.vsub_mem_direction hv'_mem hv_mem
  have hveq : v' = v := sub_eq_zero.mp
    ((Submodule.disjoint_def.mp (satDirSubspace s).orthogonal_disjoint) _ hvdir hvorth)
  have hβeq : β' = β := by
    have h1 := congrFun hB' ⟨0, hm⟩
    have h2 := congrFun hB ⟨0, hm⟩
    simp only [gpsB_mulVec_vecPair, hveq] at h1 h2
    linarith
  exact Prod.ext hveq hβeq

/-- Existence and uniqueness of `(v, β) ∈ satAffSubspace s × ℝ` solving
`B * (v, β) = (‖s i‖^2 - (t i - b₀)^2)_i` in the different-rank setting. -/
theorem existsUnique_diffRankVBeta {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    ∃! p : Eucl n × ℝ,
      (gpsB s).mulVec (vecPair p.1 p.2) = (fun i ↦ ‖s i‖ ^ 2 - (t i - diffRankB0 s t) ^ 2) ∧
        p.1 ∈ satAffSubspace s := by
  have hm : 0 < m := by have := two_le_of_diffRank hB; omega
  obtain ⟨v', lam, hsol⟩ := diffRankB0_spec hA hB
  have hrhs : (fun i ↦ ‖s i‖ ^ 2 - (t i - diffRankB0 s t) ^ 2) ∈
      LinearMap.range (gpsB s).mulVecLin := by
    refine ⟨vecPair v' (lam + diffRankB0 s t ^ 2), ?_⟩
    ext i
    have hi := congrFun hsol i
    simp only [mulVecLin_apply, gpsB_mulVec_vecPair, gpsA_mulVec_vecTriple] at hi ⊢
    linarith
  exact existsUnique_gpsB_mulVec_mem_satAffSubspace hm hrhs

/-- Orthonormal-basis form of `existsUnique_diffRankVBeta`. -/
theorem existsUnique_diffRankVBeta_of_orthonormalBasis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    ∃! p : Eucl n × ℝ,
      (gpsB s).mulVec (vecPair p.1 p.2) = (fun i ↦ ‖s i‖ ^ 2 - (t i - diffRankB0 s t) ^ 2) ∧
        ∀ j : Fin k, inner ℝ p.1 (w j : Eucl n) = gpsGamma s w hm j := by
  simpa only [mem_satAffSubspace_iff_forall_inner_eq_gpsGamma w hm] using
    existsUnique_diffRankVBeta hA hB

/-- The unique vector `v ∈ satAffSubspace s` solving `B * (v, β) = (‖s i‖^2 - (t i - b₀)^2)_i`
in the different-rank setting (`0` otherwise). -/
def diffRankV (s : Fin m → Eucl n) (t : Fin m → ℝ) : Eucl n := by
  classical exact if h : (gpsA s t).rank = m ∧ (gpsB s).rank < m then
    (Classical.choose (existsUnique_diffRankVBeta h.1 h.2).exists).1
  else 0

/-- The unique scalar `β` paired with `diffRankV s t` solving
`B * (v, β) = (‖s i‖^2 - (t i - b₀)^2)_i` in the different-rank setting (`0` otherwise). -/
def diffRankBeta (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ := by
  classical exact if h : (gpsA s t).rank = m ∧ (gpsB s).rank < m then
    (Classical.choose (existsUnique_diffRankVBeta h.1 h.2).exists).2
  else 0

theorem diffRankV_mem_satAffSubspace {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    diffRankV s t ∈ satAffSubspace s := by
  simp only [diffRankV]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_diffRankVBeta h.1 h.2).exists).2
  · exact absurd ⟨hA, hB⟩ h

theorem gpsB_mulVec_diffRankV_diffRankBeta {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    (gpsB s).mulVec (vecPair (diffRankV s t) (diffRankBeta s t)) =
      fun i ↦ ‖s i‖ ^ 2 - (t i - diffRankB0 s t) ^ 2 := by
  simp only [diffRankV, diffRankBeta]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_diffRankVBeta h.1 h.2).exists).1
  · exact absurd ⟨hA, hB⟩ h

theorem two_inner_sat_diffRankV_sub_diffRankBeta {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) (i : Fin m) :
    2 * inner ℝ (s i) (diffRankV s t) - diffRankBeta s t =
      ‖s i‖ ^ 2 - (t i - diffRankB0 s t) ^ 2 := by
  simpa [gpsB_mulVec_vecPair] using congrFun (gpsB_mulVec_diffRankV_diffRankBeta hA hB) i

theorem diffRankV_eq_of_spec {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) {v : Eucl n} {β : ℝ}
    (hB_eq : (gpsB s).mulVec (vecPair v β) = fun i ↦ ‖s i‖ ^ 2 - (t i - diffRankB0 s t) ^ 2)
    (hv : v ∈ satAffSubspace s) : v = diffRankV s t :=
  congrArg Prod.fst <| (existsUnique_diffRankVBeta hA hB).unique (y₁ := (v, β))
    (y₂ := (diffRankV s t, diffRankBeta s t)) ⟨hB_eq, hv⟩
    ⟨gpsB_mulVec_diffRankV_diffRankBeta hA hB, diffRankV_mem_satAffSubspace hA hB⟩

theorem diffRankBeta_eq_of_spec {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) {v : Eucl n} {β : ℝ}
    (hB_eq : (gpsB s).mulVec (vecPair v β) = fun i ↦ ‖s i‖ ^ 2 - (t i - diffRankB0 s t) ^ 2)
    (hv : v ∈ satAffSubspace s) : β = diffRankBeta s t :=
  congrArg Prod.snd <| (existsUnique_diffRankVBeta hA hB).unique (y₁ := (v, β))
    (y₂ := (diffRankV s t, diffRankBeta s t)) ⟨hB_eq, hv⟩
    ⟨gpsB_mulVec_diffRankV_diffRankBeta hA hB, diffRankV_mem_satAffSubspace hA hB⟩

theorem inner_diffRankV_orth_eq_gpsGamma {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) (j : Fin k) :
    inner ℝ (diffRankV s t) (w j : Eucl n) = gpsGamma s w hm j :=
  (mem_satAffSubspace_iff_forall_inner_eq_gpsGamma w hm).mp
    (diffRankV_mem_satAffSubspace hA hB) j

end RankAndParameters

/-! ## Characterization of `gpsSqSolSet` and `solQuadric` -/

section SolutionQuadric
variable {n m k : ℕ}

private theorem norm_sq_sum_orthonormalBasis_diffRank {S : Submodule ℝ (Eucl n)}
    (w : OrthonormalBasis (Fin k) ℝ ↥S) (c : Fin k → ℝ) :
    ‖∑ j : Fin k, c j • (w j : Eucl n)‖ ^ 2 = ∑ j : Fin k, c j ^ 2 := by
  let ysub : ↥S := ∑ j : Fin k, c j • w j
  have hnorm_eq : ‖∑ j : Fin k, c j • (w j : Eucl n)‖ = ‖ysub‖ := by
    change _ = ‖(ysub : Eucl n)‖; simp [ysub]
  rw [hnorm_eq, ← w.sum_sq_inner_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : inner ℝ ysub (w j) = c j := by
    simp only [ysub, sum_inner]
    have hterm : ∀ l : Fin k, inner ℝ (c l • w l) (w j) = if l = j then c l else 0 := fun l ↦ by
      rw [real_inner_smul_left, w.inner_eq_ite l j]; by_cases h : l = j <;> simp [h]
    simp [hterm]
  rw [hij]

private theorem gpsB_mulVec_eq_rhs_iff_of_diffRank {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) {x : Eucl n} {lam : ℝ} :
    (gpsB s).mulVec (vecPair x lam) = (fun i ↦ ‖s i‖ ^ 2 - (t i - diffRankB0 s t) ^ 2) ↔
      ∃ y : Fin k → ℝ,
        x = diffRankV s t + ∑ j : Fin k, y j • (w j : Eucl n) ∧
          lam = diffRankBeta s t + 2 * ∑ j : Fin k, y j * gpsGamma s w hm j := by
  constructor
  · intro hB_eq
    have hker : (gpsB s).mulVec (vecPair (x - diffRankV s t) (lam - diffRankBeta s t)) = 0 := by
      rw [vecPair_sub, mulVec_sub, hB_eq, gpsB_mulVec_diffRankV_diffRankBeta hA hB, sub_self]
    have hx_orth : x - diffRankV s t ∈ (satDirSubspace s)ᗮ :=
      mem_orthogonal_of_gpsB_mulVec_eq hm fun i ↦ by
        rw [congrFun hker i, congrFun hker ⟨0, hm⟩]; rfl
    let y : Fin k → ℝ := fun j ↦ inner ℝ (w j : Eucl n) (x - diffRankV s t)
    have hx_sum : x - diffRankV s t = ∑ j : Fin k, y j • (w j : Eucl n) := by
      simpa [y] using congrArg Subtype.val (w.sum_repr' ⟨x - diffRankV s t, hx_orth⟩).symm
    refine ⟨y, by rw [← hx_sum]; abel, ?_⟩
    have h0 := congrFun hker ⟨0, hm⟩
    simp only [gpsB_mulVec_vecPair, Pi.zero_apply] at h0
    have hsum : inner ℝ (s ⟨0, hm⟩) (x - diffRankV s t) =
        ∑ j : Fin k, y j * gpsGamma s w hm j := by
      rw [hx_sum, inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_smul_right, inner_sat_orth_eq_gpsGamma w hm ⟨0, hm⟩ j, mul_comm]
    linarith
  · rintro ⟨y, hx, hlam⟩
    ext i
    rw [gpsB_mulVec_vecPair, hx, hlam, inner_add_right, inner_sum]
    have hsum : ∑ j : Fin k, inner ℝ (s i) (y j • (w j : Eucl n)) =
        ∑ j : Fin k, y j * gpsGamma s w hm j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_smul_right, inner_sat_orth_eq_gpsGamma w hm i j, mul_comm]
    rw [hsum]
    linarith [two_inner_sat_diffRankV_sub_diffRankBeta hA hB i]

private theorem norm_sq_add_sum_diffRankV {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) (y : Fin k → ℝ) :
    ‖diffRankV s t + ∑ j : Fin k, y j • (w j : Eucl n)‖ ^ 2 -
      (diffRankBeta s t + 2 * ∑ j : Fin k, y j * gpsGamma s w hm j) =
      ∑ j : Fin k, y j ^ 2 + ‖diffRankV s t‖ ^ 2 - diffRankBeta s t := by
  let wsum : Eucl n := ∑ j : Fin k, y j • (w j : Eucl n)
  have hv_orth : inner ℝ (diffRankV s t) wsum = ∑ j : Fin k, y j * gpsGamma s w hm j := by
    simp only [wsum, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_right, inner_diffRankV_orth_eq_gpsGamma w hm hA hB j, mul_comm]
  rw [norm_add_sq_real _ wsum, hv_orth, norm_sq_sum_orthonormalBasis_diffRank w y]
  ring

/-- Orthonormal-basis form of the solution set `gpsSqSolSet` in the different-rank setting. -/
theorem gpsSqSolSet_eq_of_diffRank_orthonormalBasis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ)
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    gpsSqSolSet s t =
      {p : ℝ × Eucl n | p.1 = diffRankB0 s t ∧ ∃ y : Fin k → ℝ,
        p.2 = diffRankV s t + ∑ j : Fin k, y j • (w j : Eucl n) ∧
          ∑ j : Fin k, y j ^ 2 = diffRankBeta s t - ‖diffRankV s t‖ ^ 2} := by
  have hm : 0 < m := by have := two_le_of_diffRank hB; omega
  ext ⟨b, x⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp
    have hb : b = diffRankB0 s t := eq_diffRankB0_of_mem_gpsSqSolSet hA hB hp
    refine ⟨hb, ?_⟩
    have hB_eq : (gpsB s).mulVec (vecPair x (‖x‖ ^ 2)) =
        fun i ↦ ‖s i‖ ^ 2 - (t i - diffRankB0 s t) ^ 2 := by
      ext i
      have hi := (mem_gpsSqSolSet_iff.mp hp) i
      dsimp only at hi
      rw [hb] at hi
      rw [norm_sub_sq_real] at hi
      rw [gpsB_mulVec_vecPair]
      linarith
    obtain ⟨y, hx, hlam⟩ := (gpsB_mulVec_eq_rhs_iff_of_diffRank w hm hA hB).mp hB_eq
    refine ⟨y, hx, ?_⟩
    have h0 := norm_sq_add_sum_diffRankV w hm hA hB y
    rw [← hx, ← hlam, sub_self] at h0
    linarith
  · rintro ⟨rfl, y, hx, hy⟩
    rw [mem_gpsSqSolSet_iff]
    intro i
    have hlam := norm_sq_add_sum_diffRankV w hm hA hB y
    have hB_eq := (gpsB_mulVec_eq_rhs_iff_of_diffRank w hm hA hB).mpr
      ⟨y, hx, rfl⟩
    have hi := congrFun hB_eq i
    simp only [gpsB_mulVec_vecPair] at hi
    rw [← hx] at hlam
    have hnorm : ‖x‖ ^ 2 = diffRankBeta s t + 2 * ∑ j : Fin k, y j * gpsGamma s w hm j := by
      linarith
    rw [norm_sub_sq_real, hnorm]
    linarith

theorem mem_gpsSqSolSet_iff_of_diffRank_orthonormalBasis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ)
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) {p : ℝ × Eucl n} :
    p ∈ gpsSqSolSet s t ↔
      p.1 = diffRankB0 s t ∧ ∃ y : Fin k → ℝ,
        p.2 = diffRankV s t + ∑ j : Fin k, y j • (w j : Eucl n) ∧
          ∑ j : Fin k, y j ^ 2 = diffRankBeta s t - ‖diffRankV s t‖ ^ 2 := by
  rw [gpsSqSolSet_eq_of_diffRank_orthonormalBasis w hA hB]; rfl

/-- Basis-free orthogonal-complement form of `gpsSqSolSet` in the different-rank setting. -/
theorem gpsSqSolSet_eq_of_diffRank {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    gpsSqSolSet s t =
      {p : ℝ × Eucl n | p.1 = diffRankB0 s t ∧ ∃ y ∈ (satDirSubspace s)ᗮ,
        p.2 = diffRankV s t + y ∧ ‖y‖ ^ 2 = diffRankBeta s t - ‖diffRankV s t‖ ^ 2} := by
  let w := stdOrthonormalBasis ℝ ↥(satDirSubspace s)ᗮ
  rw [gpsSqSolSet_eq_of_diffRank_orthonormalBasis w hA hB]
  ext ⟨b, x⟩
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨c, hx, hc⟩
    refine ⟨∑ j, c j • (w j : Eucl n),
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) (w j).2, hx, ?_⟩
    rwa [norm_sq_sum_orthonormalBasis_diffRank w c]
  · rintro ⟨y, hy_mem, hx, hy_eq⟩
    let c : Fin (Module.finrank ℝ ↥(satDirSubspace s)ᗮ) → ℝ :=
      fun j ↦ inner ℝ (w j) (⟨y, hy_mem⟩ : ↥(satDirSubspace s)ᗮ)
    have hy_sum : y = ∑ j, c j • (w j : Eucl n) := by
      simpa [c] using congrArg Subtype.val (w.sum_repr' ⟨y, hy_mem⟩).symm
    have hc_norm : ∑ j, c j ^ 2 = ‖y‖ ^ 2 := by
      have hsub : ‖(⟨y, hy_mem⟩ : ↥(satDirSubspace s)ᗮ)‖ = ‖y‖ := rfl
      simpa [c, real_inner_comm, hsub] using
        w.sum_sq_inner_left (⟨y, hy_mem⟩ : ↥(satDirSubspace s)ᗮ)
    exact ⟨c, hx.trans (by rw [hy_sum]), hc_norm.trans hy_eq⟩

theorem mem_gpsSqSolSet_iff_of_diffRank {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) {p : ℝ × Eucl n} :
    p ∈ gpsSqSolSet s t ↔
      p.1 = diffRankB0 s t ∧ ∃ y ∈ (satDirSubspace s)ᗮ,
        p.2 = diffRankV s t + y ∧ ‖y‖ ^ 2 = diffRankBeta s t - ‖diffRankV s t‖ ^ 2 := by
  rw [gpsSqSolSet_eq_of_diffRank hA hB]; rfl

/-- When `diffRankBeta s t - ‖diffRankV s t‖ ^ 2 ≥ 0`, `solQuadric s t` is the sphere inside
`diffRankV s t + (satDirSubspace s)ᗮ` of center `diffRankV s t` and radius
`√(diffRankBeta s t - ‖diffRankV s t‖ ^ 2)`. -/
theorem solQuadric_eq_affineSphere_of_diffRank {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m)
    (hr : 0 ≤ diffRankBeta s t - ‖diffRankV s t‖ ^ 2) :
    solQuadric s t =
      affineSphere (AffineSubspace.mk' (diffRankV s t) (satDirSubspace s)ᗮ)
        (diffRankV s t) (Real.sqrt (diffRankBeta s t - ‖diffRankV s t‖ ^ 2)) := by
  ext x
  rw [mem_solQuadric_iff, gpsSqSolSet_eq_of_diffRank hA hB, affineSphere_mk'_eq]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, _, y, hy, hx, hnorm⟩
    have hsub : x - diffRankV s t = y := by rw [hx]; abel
    refine ⟨hsub ▸ hy, ?_⟩
    rw [hsub, ← Real.sqrt_sq (norm_nonneg y), hnorm]
  · rintro ⟨hx, hnorm⟩
    refine ⟨diffRankB0 s t, rfl, x - diffRankV s t, hx, by abel, ?_⟩
    rw [hnorm, Real.sq_sqrt hr]

/-- When `diffRankBeta s t - ‖diffRankV s t‖ ^ 2 < 0`, `solQuadric s t` is empty. -/
theorem solQuadric_eq_empty_of_diffRank_lt {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m)
    (hr : diffRankBeta s t - ‖diffRankV s t‖ ^ 2 < 0) :
    solQuadric s t = ∅ := by
  ext x
  simp only [mem_solQuadric_iff, gpsSqSolSet_eq_of_diffRank hA hB, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨b, _, y, _, _, hnorm⟩
  linarith [sq_nonneg ‖y‖]

/-- When `n + 2 - m = 0` and `0 < diffRankBeta s t - ‖diffRankV s t‖ ^ 2`, `solQuadric s t` is
empty. -/
theorem solQuadric_eq_empty_of_diffRank_dim_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) (hdim : n + 2 - m = 0)
    (hr : 0 < diffRankBeta s t - ‖diffRankV s t‖ ^ 2) :
    solQuadric s t = ∅ := by
  have hbot : (satDirSubspace s)ᗮ = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [finrank_satDirSubspace_orthogonal_of_diffRank hA hB, hdim])
  ext x
  simp only [mem_solQuadric_iff, gpsSqSolSet_eq_of_diffRank hA hB, hbot, Submodule.mem_bot,
    Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨b, _, y, rfl, _, hnorm⟩
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hnorm
  linarith

/-- When `diffRankBeta s t - ‖diffRankV s t‖ ^ 2 = 0`, `solQuadric s t` is `{diffRankV s t}`. -/
theorem solQuadric_eq_singleton_of_diffRank_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m)
    (hr : diffRankBeta s t - ‖diffRankV s t‖ ^ 2 = 0) :
    solQuadric s t = {diffRankV s t} := by
  rw [solQuadric_eq_affineSphere_of_diffRank hA hB hr.ge, hr, Real.sqrt_zero,
    affineSphere_zero_radius (AffineSubspace.self_mem_mk' _ _)]

private theorem satAffSubspace_eq_mk'_of_mem {s : Fin m → Eucl n} {v : Eucl n}
    (hv : v ∈ satAffSubspace s) :
    satAffSubspace s = AffineSubspace.mk' v (satDirSubspace s) := by
  ext x
  change x ∈ satAffSubspace s ↔ x ∈ AffineSubspace.mk' v (satDirSubspace s)
  rw [AffineSubspace.mem_mk', vsub_eq_sub, ← satAffSubspace_direction]
  refine ⟨fun hx ↦ AffineSubspace.vsub_mem_direction hx hv, fun hx ↦ ?_⟩
  simpa [vadd_eq_add, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hx hv

/-- The affine span of the satellites equals `diffRankV s t +ᵥ satDirSubspace s`. -/
theorem satAffSubspace_eq_mk'_diffRankV {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    satAffSubspace s = AffineSubspace.mk' (diffRankV s t) (satDirSubspace s) :=
  satAffSubspace_eq_mk'_of_mem (diffRankV_mem_satAffSubspace hA hB)

end SolutionQuadric

/-! ## Locus of satellites, enlarged system, and pseudorange inequalities -/

section LocusAndInequalities
variable {n m k : ℕ}

/-- The explicit quadric locus `𝒮' ⊆ ℝ × Eucl n` in the different-rank setting. -/
@[expose] def diffRankSatLocusQuad (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (ℝ × Eucl n) :=
  {q | q.2 ∈ satAffSubspace s ∧
    (q.1 - diffRankB0 s t) ^ 2 =
      ‖q.2 - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2}

theorem diffRankSatLocusQuad_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    diffRankSatLocusQuad s t =
      {q | q.2 ∈ satAffSubspace s ∧
        (q.1 - diffRankB0 s t) ^ 2 =
          ‖q.2 - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2} := rfl

@[simp, grind =] theorem mem_diffRankSatLocusQuad_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    {q : ℝ × Eucl n} :
    q ∈ diffRankSatLocusQuad s t ↔
      q.2 ∈ satAffSubspace s ∧
        (q.1 - diffRankB0 s t) ^ 2 =
          ‖q.2 - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2 := Iff.rfl

/-- Orthonormal-basis form of `diffRankSatLocusQuad`. -/
theorem diffRankSatLocusQuad_eq_of_orthonormalBasis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) :
    diffRankSatLocusQuad s t =
      {q : ℝ × Eucl n | (∀ j : Fin k, inner ℝ q.2 (w j : Eucl n) = gpsGamma s w hm j) ∧
        (q.1 - diffRankB0 s t) ^ 2 =
          ‖q.2 - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2} := by
  ext q
  simp only [mem_diffRankSatLocusQuad_iff, Set.mem_ofPred_eq,
    mem_satAffSubspace_iff_forall_inner_eq_gpsGamma w hm]

private theorem gpsSqSolSet_snoc_eq_ite_of_diffRank_mem {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) {s' : Eucl n} {t' : ℝ}
    (hs' : s' ∈ satAffSubspace s) :
    gpsSqSolSet (Fin.snoc s s') (Fin.snoc t t') =
      if (t' - diffRankB0 s t) ^ 2 =
          ‖s' - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2
        then gpsSqSolSet s t else ∅ := by
  have hval : ∀ p ∈ gpsSqSolSet s t,
      ‖s' - p.2‖ ^ 2 - (t' - p.1) ^ 2 =
        (‖s' - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2) -
          (t' - diffRankB0 s t) ^ 2 := by
    intro p hp
    obtain ⟨hb, y, hy, hx, hy_sq⟩ := (mem_gpsSqSolSet_iff_of_diffRank hA hB).mp hp
    have hdir : s' - diffRankV s t ∈ satDirSubspace s := by
      rw [← satAffSubspace_direction]
      exact AffineSubspace.vsub_mem_direction hs' (diffRankV_mem_satAffSubspace hA hB)
    have horth : inner ℝ (s' - diffRankV s t) y = 0 :=
      Submodule.inner_right_of_mem_orthogonal hdir hy
    have hdiff : s' - p.2 = (s' - diffRankV s t) - y := by rw [hx]; abel
    rw [hdiff, norm_sub_sq_real, horth, hy_sq, hb]
    ring
  split_ifs with heq
  · rw [gpsSqSolSet_snoc]
    ext p
    simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
    intro hp
    have h0 := hval p hp
    linarith
  · rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    rw [gpsSqSolSet_snoc] at hp
    have h0 := hval p hp.1
    exact heq (by linarith [hp.2])

/-- Appending a satellite `s'` such that `(gpsB (Fin.snoc s s')).rank = m - 1` forces
`s' ∈ satAffSubspace s`. -/
theorem mem_satAffSubspace_of_rank_gpsB_snoc_eq {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) {s' : Eucl n}
    (hrank : (gpsB (Fin.snoc s s')).rank = m - 1) :
    s' ∈ satAffSubspace s := by
  have hm : 0 < m := by have := two_le_of_diffRank hB; omega
  have hle : satDirSubspace s ≤ satDirSubspace (Fin.snoc s s') := by
    rw [satDirSubspace_def, satDirSubspace_def]
    refine vectorSpan_mono ℝ ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, by simp⟩
  have hfin : Module.finrank ℝ (satDirSubspace (Fin.snoc s s')) =
      Module.finrank ℝ (satDirSubspace s) := by
    have h1 := rank_gpsB_eq_finrank_satDirSubspace_add_one (Fin.snoc s s') (Nat.succ_pos m)
    have h2 := rank_gpsB_eq_finrank_satDirSubspace_add_one s hm
    have hB1 := rank_gpsB_eq_sub_one_of_rank_gpsA_eq hA hB
    omega
  have heq : satDirSubspace (Fin.snoc s s') = satDirSubspace s :=
    (Submodule.eq_of_le_of_finrank_eq hle hfin.symm).symm
  rw [mem_satAffSubspace_iff_sub_mem ⟨0, hm⟩, ← heq]
  simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
    sat_sub_mem_satDirSubspace (Fin.snoc s s') (Fin.last m) (⟨0, hm⟩ : Fin m).castSucc

/-- If the enlarged matrix `B'` has rank `m - 1`, then the enlarged solution set either equals
`gpsSqSolSet s t` or is empty according to whether `(t', s')` satisfies the quadric equation. -/
theorem gpsSqSolSet_snoc_of_rank_gpsB_snoc_eq {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) {s' : Eucl n} {t' : ℝ}
    (hrank : (gpsB (Fin.snoc s s')).rank = m - 1) :
    gpsSqSolSet (Fin.snoc s s') (Fin.snoc t t') =
      if (t' - diffRankB0 s t) ^ 2 =
          ‖s' - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2
        then gpsSqSolSet s t else ∅ :=
  gpsSqSolSet_snoc_eq_ite_of_diffRank_mem hA hB
    (mem_satAffSubspace_of_rank_gpsB_snoc_eq hA hB hrank)

/-- Every original pair `(t i, s i)` belongs to `diffRankSatLocusQuad s t`. -/
theorem sat_mem_diffRankSatLocusQuad {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) (i : Fin m) :
    (t i, s i) ∈ diffRankSatLocusQuad s t := by
  rw [mem_diffRankSatLocusQuad_iff]
  refine ⟨sat_mem_satAffSubspace s i, ?_⟩
  have hv := two_inner_sat_diffRankV_sub_diffRankBeta hA hB i
  rw [norm_sub_sq_real]; linarith

/-- `diffRankSatLocusQuad s t` is always contained in `satLocus s t`. -/
theorem diffRankSatLocusQuad_subset_satLocus {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    diffRankSatLocusQuad s t ⊆ satLocus s t := by
  rintro ⟨t', s'⟩ ⟨hs', heq⟩ p hp
  dsimp only at hs' heq ⊢
  have hsnoc : gpsSqSolSet (Fin.snoc s s') (Fin.snoc t t') = gpsSqSolSet s t := by
    simpa [heq] using gpsSqSolSet_snoc_eq_ite_of_diffRank_mem hA hB hs' (t' := t')
  have hp_snoc : p ∈ gpsSqSolSet (Fin.snoc s s') (Fin.snoc t t') := hsnoc.symm ▸ hp
  rw [gpsSqSolSet_snoc] at hp_snoc; exact hp_snoc.2

/-- When `gpsSqSolSet s t` is nontrivial in the different-rank setting, both
`diffRankBeta s t - ‖diffRankV s t‖ ^ 2` and `finrank (satDirSubspace s)ᗮ` are strictly
positive. -/
theorem diffRank_radiusSq_pos_and_orth_pos_of_nontrivial {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m)
    (hX : (gpsSqSolSet s t).Nontrivial) :
    0 < diffRankBeta s t - ‖diffRankV s t‖ ^ 2 ∧
      0 < Module.finrank ℝ ↥(satDirSubspace s)ᗮ := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hX
  obtain ⟨hb₁, y₁, hy₁, hx₁, hnorm₁⟩ := (mem_gpsSqSolSet_iff_of_diffRank hA hB).mp hp₁
  obtain ⟨hb₂, y₂, hy₂, hx₂, hnorm₂⟩ := (mem_gpsSqSolSet_iff_of_diffRank hA hB).mp hp₂
  have hy_ne : y₁ ≠ y₂ := fun heq ↦ hne (Prod.ext (hb₁.trans hb₂.symm) (by rw [hx₁, hx₂, heq]))
  have hnotboth : y₁ ≠ 0 ∨ y₂ ≠ 0 := by
    by_contra h; push Not at h; exact hy_ne (h.1.trans h.2.symm)
  rcases hnotboth with h1 | h2
  · have hpos : 0 < ‖y₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
    have hbot : (satDirSubspace s)ᗮ ≠ ⊥ := fun hb ↦ h1 (by rwa [hb, Submodule.mem_bot] at hy₁)
    exact ⟨by linarith, Submodule.one_le_finrank_iff.mpr hbot⟩
  · have hpos : 0 < ‖y₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
    have hbot : (satDirSubspace s)ᗮ ≠ ⊥ := fun hb ↦ h2 (by rwa [hb, Submodule.mem_bot] at hy₂)
    exact ⟨by linarith, Submodule.one_le_finrank_iff.mpr hbot⟩

/-- If `gpsSqSolSet s t` has at least two solutions in the different-rank setting, then
`satLocus s t = diffRankSatLocusQuad s t`. -/
theorem satLocus_eq_diffRankSatLocusQuad_of_nontrivial {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m)
    (hX : (gpsSqSolSet s t).Nontrivial) :
    satLocus s t = diffRankSatLocusQuad s t := by
  refine le_antisymm ?_ (diffRankSatLocusQuad_subset_satLocus hA hB)
  obtain ⟨hr_pos, hdim_pos⟩ := diffRank_radiusSq_pos_and_orth_pos_of_nontrivial hA hB hX
  let r : ℝ := Real.sqrt (diffRankBeta s t - ‖diffRankV s t‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hr_pos
  have hr_sq : r ^ 2 = diffRankBeta s t - ‖diffRankV s t‖ ^ 2 := Real.sq_sqrt hr_pos.le
  rintro ⟨t', s'⟩ hmem
  rw [mem_satLocus_iff] at hmem; rw [mem_diffRankSatLocusQuad_iff]; dsimp only at hmem ⊢
  have hs'_orth : ∀ z ∈ (satDirSubspace s)ᗮ, inner ℝ (s' - diffRankV s t) z = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, inner_zero_right]
    · let u : Eucl n := ‖z‖⁻¹ • z
      have hu_mem : u ∈ (satDirSubspace s)ᗮ := (satDirSubspace s)ᗮ.smul_mem _ hz
      have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hz0
      have hru_norm : ‖r • u‖ ^ 2 = diffRankBeta s t - ‖diffRankV s t‖ ^ 2 := by
        rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs, hr_sq]
      have hp_pos : (diffRankB0 s t, diffRankV s t + r • u) ∈ gpsSqSolSet s t := by
        rw [mem_gpsSqSolSet_iff_of_diffRank hA hB]
        exact ⟨rfl, r • u, (satDirSubspace s)ᗮ.smul_mem _ hu_mem, rfl, hru_norm⟩
      have hp_neg : (diffRankB0 s t, diffRankV s t + (-(r • u))) ∈ gpsSqSolSet s t := by
        rw [mem_gpsSqSolSet_iff_of_diffRank hA hB]
        exact ⟨rfl, -(r • u), (satDirSubspace s)ᗮ.neg_mem ((satDirSubspace s)ᗮ.smul_mem _ hu_mem),
          rfl, by rw [norm_neg]; exact hru_norm⟩
      have h1 := hmem _ hp_pos; have h2 := hmem _ hp_neg
      dsimp only at h1 h2
      have h1' : ‖(s' - diffRankV s t) - r • u‖ ^ 2 = (t' - diffRankB0 s t) ^ 2 := by
        simpa [sub_add_eq_sub_sub] using h1
      have h2' : ‖(s' - diffRankV s t) + r • u‖ ^ 2 = (t' - diffRankB0 s t) ^ 2 := by
        simpa [sub_add_eq_sub_sub, sub_neg_eq_add] using h2
      rw [norm_sub_sq_real] at h1'; rw [norm_add_sq_real] at h2'
      have hru0 : inner ℝ (s' - diffRankV s t) (r • u) = 0 := by linarith
      rw [real_inner_smul_right] at hru0
      have hu0 : inner ℝ (s' - diffRankV s t) u = 0 := (mul_eq_zero.mp hru0).resolve_left hr.ne'
      dsimp only [u] at hu0; rw [real_inner_smul_right] at hu0
      exact (mul_eq_zero.mp hu0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hz0))
  have hs'_aff : s' ∈ satAffSubspace s := by
    rw [satAffSubspace_eq_mk'_diffRankV hA hB, AffineSubspace.mem_mk', vsub_eq_sub,
      ← Submodule.orthogonal_orthogonal (satDirSubspace s)]
    intro z hz; rw [real_inner_comm]; exact hs'_orth z hz
  have hnt : Nontrivial ↥(satDirSubspace s)ᗮ := Module.finrank_pos_iff.mp hdim_pos
  obtain ⟨⟨z₀, hz₀_mem⟩, hz₀_ne⟩ := exists_ne (0 : ↥(satDirSubspace s)ᗮ)
  let u₀ : Eucl n := ‖z₀‖⁻¹ • z₀
  have hu₀_mem : u₀ ∈ (satDirSubspace s)ᗮ := (satDirSubspace s)ᗮ.smul_mem _ hz₀_mem
  have hu₀_norm : ‖u₀‖ = 1 := norm_smul_inv_norm (fun h ↦ hz₀_ne (Subtype.ext h))
  have hru₀_norm : ‖r • u₀‖ ^ 2 = diffRankBeta s t - ‖diffRankV s t‖ ^ 2 := by
    rw [norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs, sq_abs, hr_sq]
  have hp₀ : (diffRankB0 s t, diffRankV s t + r • u₀) ∈ gpsSqSolSet s t := by
    rw [mem_gpsSqSolSet_iff_of_diffRank hA hB]
    exact ⟨rfl, r • u₀, (satDirSubspace s)ᗮ.smul_mem _ hu₀_mem, rfl, hru₀_norm⟩
  have h0 := hmem _ hp₀; dsimp only at h0
  have h0' : ‖(s' - diffRankV s t) - r • u₀‖ ^ 2 = (t' - diffRankB0 s t) ^ 2 := by
    simpa [sub_add_eq_sub_sub] using h0
  rw [norm_sub_sq_real, hs'_orth _ ((satDirSubspace s)ᗮ.smul_mem _ hu₀_mem), hru₀_norm] at h0'
  exact ⟨hs'_aff, by linarith⟩

/-- In the different-rank setting with at least two solutions, `satQuadric s t` equals
`satAffSubspace s`. -/
theorem satQuadric_eq_satAffSubspace_of_diffRank_of_nontrivial {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m)
    (hX : (gpsSqSolSet s t).Nontrivial) :
    satQuadric s t = (satAffSubspace s : Set (Eucl n)) := by
  obtain ⟨hr_pos, _⟩ := diffRank_radiusSq_pos_and_orth_pos_of_nontrivial hA hB hX
  ext s'
  rw [mem_satQuadric_iff, satLocus_eq_diffRankSatLocusQuad_of_nontrivial hA hB hX]
  simp only [mem_diffRankSatLocusQuad_iff, SetLike.mem_coe]
  refine ⟨fun ⟨_, hs', _⟩ ↦ hs', fun hs' ↦ ?_⟩
  have hnonneg : 0 ≤ ‖s' - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2 := by
    linarith [sq_nonneg ‖s' - diffRankV s t‖]
  refine ⟨diffRankB0 s t +
      Real.sqrt (‖s' - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2),
    hs', ?_⟩
  rw [add_sub_cancel_left, Real.sq_sqrt hnonneg]

/-- Square-root dichotomy for the pseudorange shift `t i - diffRankB0 s t` in the different-rank
setting. -/
theorem sub_diffRankB0_eq_sqrt_or_neg_sqrt {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) (i : Fin m) :
    t i - diffRankB0 s t =
        Real.sqrt (‖s i - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2) ∨
      t i - diffRankB0 s t =
        -Real.sqrt (‖s i - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2) := by
  have hi := ((mem_diffRankSatLocusQuad_iff.mp (sat_mem_diffRankSatLocusQuad hA hB i))).2
  dsimp only at hi; rw [← hi, Real.sqrt_sq_eq_abs]
  exact abs_cases (t i - diffRankB0 s t) |>.imp (fun h ↦ h.1.symm) (fun h ↦ by linarith [h.1])

/-- Sign characterization: `diffRankB0 s t ≤ t i` iff `t i - diffRankB0 s t` takes the `+`
square-root branch. -/
theorem diffRankB0_le_iff_sub_eq_sqrt {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) (i : Fin m) :
    diffRankB0 s t ≤ t i ↔
      t i - diffRankB0 s t =
        Real.sqrt (‖s i - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2) := by
  have hi := ((mem_diffRankSatLocusQuad_iff.mp (sat_mem_diffRankSatLocusQuad hA hB i))).2
  dsimp only at hi; rw [← hi, Real.sqrt_sq_eq_abs]
  exact ⟨fun hle ↦ (abs_of_nonneg (sub_nonneg.mpr hle)).symm,
    fun heq ↦ by linarith [abs_nonneg (t i - diffRankB0 s t)]⟩

/-- In the different-rank setting, `gpsSolSet s t` equals `gpsSqSolSet s t` if every
`t i - diffRankB0 s t` takes the `+` square-root branch, and `∅` otherwise. -/
theorem gpsSolSet_eq_ite_of_diffRank {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) :
    gpsSolSet s t =
      if (∀ i : Fin m, t i - diffRankB0 s t =
          Real.sqrt (‖s i - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2))
        then gpsSqSolSet s t else ∅ := by
  split_ifs with hplus
  · ext p; rw [mem_gpsSolSet_iff]
    refine ⟨And.left, fun hp ↦ ⟨hp, fun i ↦ ?_⟩⟩
    rw [eq_diffRankB0_of_mem_gpsSqSolSet hA hB hp]
    exact (diffRankB0_le_iff_sub_eq_sqrt hA hB i).mpr (hplus i)
  · rw [Set.eq_empty_iff_forall_notMem]; intro p hp
    obtain ⟨hp_sq, hp_ineq⟩ := mem_gpsSolSet_iff.mp hp
    rw [eq_diffRankB0_of_mem_gpsSqSolSet hA hB hp_sq] at hp_ineq
    exact hplus fun i ↦ (diffRankB0_le_iff_sub_eq_sqrt hA hB i).mp (hp_ineq i)

/-- Solvability criterion for the unsquared system in terms of `diffRankB0 s t ≤ t i`. -/
theorem gpsSolSet_nonempty_iff_le_of_diffRank {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) (hXne : (gpsSqSolSet s t).Nonempty) :
    (gpsSolSet s t).Nonempty ↔ ∀ i : Fin m, diffRankB0 s t ≤ t i := by
  simp only [diffRankB0_le_iff_sub_eq_sqrt hA hB]
  rw [gpsSolSet_eq_ite_of_diffRank hA hB]
  split_ifs with h <;> simp [h, hXne]

/-- Solvability criterion for the unsquared system in terms of the `+` square-root branch. -/
theorem gpsSolSet_nonempty_iff_eq_sqrt_of_diffRank {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hB : (gpsB s).rank < m) (hXne : (gpsSqSolSet s t).Nonempty) :
    (gpsSolSet s t).Nonempty ↔
      ∀ i : Fin m, t i - diffRankB0 s t =
        Real.sqrt (‖s i - diffRankV s t‖ ^ 2 + diffRankBeta s t - ‖diffRankV s t‖ ^ 2) := by
  rw [gpsSolSet_nonempty_iff_le_of_diffRank hA hB hXne]
  exact forall_congr' fun i ↦ diffRankB0_le_iff_sub_eq_sqrt hA hB i

end LocusAndInequalities

/-! ## Duality summary for non-generic satellites and equal pseudoranges -/

section Theorem65
variable {n m : ℕ}

/-- If `(gpsA s t).rank = m` and `gpsSqSolSet s t` has at least two solutions, then `m ≤ n + 1`. -/
theorem card_le_add_one_of_rank_gpsA_nontrivial {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hX : (gpsSqSolSet s t).Nontrivial) : m ≤ n + 1 := by
  have hle : m ≤ n + 2 := card_le_add_two_of_rank_gpsA_eq hA
  by_contra hlt
  have hm : m = n + 2 := by omega
  have hfull : (gpsA s t).rank = Fintype.card (Unit ⊕ (Fin n ⊕ Unit)) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
  have hinj : Function.Injective (gpsA s t).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (gpsA s t)).mp hfull
  obtain ⟨⟨b₁, x₁⟩, hp₁, ⟨b₂, x₂⟩, hp₂, hne⟩ := hX
  have h1 := (mem_gpsSqSolSet_iff_gpsA_mulVec s t b₁ x₁).mp hp₁
  have h2 := (mem_gpsSqSolSet_iff_gpsA_mulVec s t b₂ x₂).mp hp₂
  have hvec := hinj (h1.trans h2.symm)
  have hb : b₁ = b₂ := by simpa using congrFun hvec (Sum.inl ())
  have hx : x₁ = x₂ := by ext j; simpa using congrFun hvec (Sum.inr (Sum.inl j))
  exact hne (Prod.ext hb hx)

/-- If `(gpsA s t).rank = m` and `s` is not affinely independent, then `(gpsB s).rank < m`. -/
theorem rank_gpsB_lt_of_not_affineIndependent {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hnot : ¬ AffineIndependent ℝ s) : (gpsB s).rank < m := by
  have hle : (gpsB s).rank ≤ m := (rank_gpsB_le_rank_gpsA s t).trans hA.le
  have hne : (gpsB s).rank ≠ m := fun h ↦ hnot ((rank_gpsB_eq_iff_affineIndependent s).mp h)
  omega

/-- When `rank A = m`, `|X| ≥ 2`, and the satellites are not affinely independent (which forces
`m ≥ 2`), `satQuadric s t` is the `(m - 2)`-dimensional affine subspace `satAffSubspace s` with
`m - 2 < n`. -/
theorem satQuadric_of_not_affineIndependent {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnot : ¬ AffineIndependent ℝ s) :
    satQuadric s t = (satAffSubspace s : Set (Eucl n)) ∧
      Module.finrank ℝ (satAffSubspace s).direction = m - 2 ∧ m - 2 < n := by
  have hB : (gpsB s).rank < m := rank_gpsB_lt_of_not_affineIndependent hA hnot
  have hm2 : 2 ≤ m := two_le_of_diffRank hB
  have hmn : m ≤ n + 1 := card_le_add_one_of_rank_gpsA_nontrivial hA hX
  refine ⟨satQuadric_eq_satAffSubspace_of_diffRank_of_nontrivial hA hB hX, ?_, by omega⟩
  rw [satAffSubspace_direction, finrank_satDirSubspace_of_diffRank hA hB]

/-- When `rank A = m`, `|X| ≥ 2`, and the satellites are not affinely independent, `solQuadric s t`
is a positive-radius sphere centered at `diffRankV s t` inside the perpendicular
`(n + 2 - m)`-dimensional affine subspace `diffRankV s t +ᵥ (satDirSubspace s)ᗮ`, consisting of
two points when `n + 2 - m = 1`, and meeting `satQuadric s t` uniquely at `diffRankV s t`. -/
theorem solQuadric_of_not_affineIndependent {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hX : (gpsSqSolSet s t).Nontrivial)
    (hnot : ¬ AffineIndependent ℝ s) :
    0 < Real.sqrt (diffRankBeta s t - ‖diffRankV s t‖ ^ 2) ∧
      solQuadric s t = affineSphere (AffineSubspace.mk' (diffRankV s t) (satDirSubspace s)ᗮ)
        (diffRankV s t) (Real.sqrt (diffRankBeta s t - ‖diffRankV s t‖ ^ 2)) ∧
      affineSpan ℝ (solQuadric s t) = AffineSubspace.mk' (diffRankV s t) (satDirSubspace s)ᗮ ∧
      Module.finrank ℝ (AffineSubspace.mk' (diffRankV s t) (satDirSubspace s)ᗮ).direction =
        n + 2 - m ∧
      ArePerpAffineSubspaces (AffineSubspace.mk' (diffRankV s t) (satDirSubspace s)ᗮ)
        (satAffSubspace s) ∧
      (n + 2 - m = 1 → ∃ x₁ x₂ : Eucl n, x₁ ≠ x₂ ∧ solQuadric s t = {x₁, x₂}) ∧
      (AffineSubspace.mk' (diffRankV s t) (satDirSubspace s)ᗮ : Set (Eucl n)) ∩ satQuadric s t =
        {diffRankV s t} := by
  have hB : (gpsB s).rank < m := rank_gpsB_lt_of_not_affineIndependent hA hnot
  obtain ⟨hr_pos, hdim_pos⟩ := diffRank_radiusSq_pos_and_orth_pos_of_nontrivial hA hB hX
  let Asol := AffineSubspace.mk' (diffRankV s t) (satDirSubspace s)ᗮ
  let r := Real.sqrt (diffRankBeta s t - ‖diffRankV s t‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hr_pos
  have hsol : solQuadric s t = affineSphere Asol (diffRankV s t) r :=
    solQuadric_eq_affineSphere_of_diffRank hA hB hr_pos.le
  have hdim : Module.finrank ℝ Asol.direction = n + 2 - m := by
    rw [AffineSubspace.direction_mk', finrank_satDirSubspace_orthogonal_of_diffRank hA hB]
  have hspan : affineSpan ℝ (solQuadric s t) = Asol := by
    rw [hsol]
    exact affineSpan_affineSphere_eq (AffineSubspace.self_mem_mk' _ _) hr
      (by rwa [AffineSubspace.direction_mk'])
  have hperp : ArePerpAffineSubspaces Asol (satAffSubspace s) := by
    rw [satAffSubspace_eq_mk'_diffRankV hA hB]
    exact (arePerpAffineSubspaces_mk'_orthogonal (diffRankV s t) (satDirSubspace s)).symm
  have hpair : n + 2 - m = 1 → ∃ x₁ x₂ : Eucl n, x₁ ≠ x₂ ∧ solQuadric s t = {x₁, x₂} := by
    intro h1; rw [hsol]
    exact exists_pair_eq_affineSphere_of_finrank_eq_one (AffineSubspace.self_mem_mk' _ _) hr
      (hdim.trans h1)
  have hinter : (Asol : Set (Eucl n)) ∩ satQuadric s t = {diffRankV s t} := by
    rw [satQuadric_eq_satAffSubspace_of_diffRank_of_nontrivial hA hB hX,
      satAffSubspace_eq_mk'_diffRankV hA hB, Set.inter_comm]
    exact inter_mk'_orthogonal_eq_singleton (diffRankV s t) (satDirSubspace s)
  exact ⟨hr, hsol, hspan, hdim, hperp, hpair, hinter⟩

/-- When `(gpsA s t).rank = m` and all pseudoranges `t i` are equal, `(gpsB s).rank = m`. -/
theorem rank_gpsB_eq_of_rank_gpsA_of_all_eq {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (ht : ∀ i j : Fin m, t i = t j) : (gpsB s).rank = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact le_antisymm (by simpa using Matrix.rank_le_card_height (gpsB s)) (Nat.zero_le _)
  · have hle : LinearMap.range (gpsA s t).mulVecLin ≤ LinearMap.range (gpsB s).mulVecLin := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨b, v, lam, rfl⟩ := vecTriple_surjective z
      refine ⟨vecPair v (lam + 2 * t ⟨0, hm⟩ * b), ?_⟩
      ext i
      simp only [mulVecLin_apply, gpsB_mulVec_vecPair, gpsA_mulVec_vecTriple, ht i ⟨0, hm⟩]
      ring
    have hrk : (gpsA s t).rank ≤ (gpsB s).rank := Submodule.finrank_mono hle
    have hge := rank_gpsB_le_rank_gpsA s t
    omega

/-- When `(gpsA s t).rank = m` and all pseudoranges `t i` are equal, the satellite positions
`s` are affinely independent. -/
theorem affineIndependent_of_rank_gpsA_of_all_eq {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (ht : ∀ i j : Fin m, t i = t j) : AffineIndependent ℝ s :=
  (rank_gpsB_eq_iff_affineIndependent s).mp (rank_gpsB_eq_of_rank_gpsA_of_all_eq hA ht)

/-- When `rank A = m ≥ 2` and all `t i` are equal, `satQuadric s t` is a positive-radius sphere
centered at `gpsV s t` inside the `(m - 1)`-dimensional affine subspace `satAffSubspace s`,
reducing to `{s 0, s 1}` when `m = 2`. -/
theorem satQuadric_of_rank_gpsA_of_all_eq {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hm2 : 2 ≤ m) (ht : ∀ i j : Fin m, t i = t j) :
    0 < eqTimeRadius s t ∧
      satQuadric s t = affineSphere (satAffSubspace s) (gpsV s t) (eqTimeRadius s t) ∧
      affineSpan ℝ (satQuadric s t) = satAffSubspace s ∧
      Module.finrank ℝ (satAffSubspace s).direction = m - 1 ∧
      (∀ h2 : m = 2, satQuadric s t = {s (Fin.cast h2.symm 0), s (Fin.cast h2.symm 1)}) := by
  have hm : 0 < m := by omega
  have hs : AffineIndependent ℝ s := affineIndependent_of_rank_gpsA_of_all_eq hA ht
  have hu : gpsU s t = 0 := (gpsU_eq_zero_iff hm hs).mpr ht
  have hr : 0 < eqTimeRadius s t := (eqTimeRadius_pos_iff hm hs hu).mpr (by omega)
  have hsat : satQuadric s t = affineSphere (satAffSubspace s) (gpsV s t) (eqTimeRadius s t) := by
    rw [satQuadric_of_gpsU_eq_zero hm hs hu]; ext s'; simp [mem_affineSphere_iff]
  have hdim : Module.finrank ℝ (satAffSubspace s).direction = m - 1 :=
    (finrank_satAffSubspace_direction_eq_iff s hm).mpr hs
  have hspan : affineSpan ℝ (satQuadric s t) = satAffSubspace s := by
    rw [hsat]; exact affineSpan_affineSphere_eq (gpsV_mem_satAffSubspace hm hs) hr (by omega)
  have hpair : ∀ h2 : m = 2,
      satQuadric s t = {s (Fin.cast h2.symm 0), s (Fin.cast h2.symm 1)} := by
    intro h2; subst h2
    have hsat' : satQuadric s t =
        affineSphere (satAffSubspace s) (gpsV s t) (eqTimeRadius s t) := hsat
    obtain ⟨p, q, hpq, hsp⟩ := exists_pair_eq_affineSphere_of_finrank_eq_one
      (gpsV_mem_satAffSubspace Nat.two_pos hs) hr hdim
    have h0 : s 0 ∈ ({p, q} : Set (Eucl n)) := hsp ▸ hsat' ▸ sat_mem_satQuadric 0
    have h1 : s 1 ∈ ({p, q} : Set (Eucl n)) := hsp ▸ hsat' ▸ sat_mem_satQuadric 1
    have hne : s 0 ≠ s 1 := (affineIndependent_fin2_iff s).mp hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
    rw [hsat', hsp]
    change ({p, q} : Set (Eucl n)) = {s 0, s 1}
    rcases h0 with rfl | rfl <;> rcases h1 with h1' | h1'
    · exact absurd h1'.symm hne
    · rw [h1']
    · rw [h1', Set.pair_comm]
    · exact absurd h1'.symm hne
  exact ⟨hr, hsat, hspan, hdim, hpair⟩

/-- When `rank A = m ≥ 2` and all `t i` are equal, `solQuadric s t` is the `(n + 1 - m)`-
dimensional affine subspace `gpsV s t +ᵥ (satDirSubspace s)ᗮ`, perpendicular to `satAffSubspace s`
and meeting it uniquely at the center `gpsV s t`. -/
theorem solQuadric_of_rank_gpsA_of_all_eq {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hm2 : 2 ≤ m) (ht : ∀ i j : Fin m, t i = t j) :
    solQuadric s t = (AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ : Set (Eucl n)) ∧
      Module.finrank ℝ (AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ).direction =
        n + 1 - m ∧
      ArePerpAffineSubspaces (AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ)
        (satAffSubspace s) ∧
      solQuadric s t ∩ (satAffSubspace s : Set (Eucl n)) = {gpsV s t} := by
  have hm : 0 < m := by omega
  have hs : AffineIndependent ℝ s := affineIndependent_of_rank_gpsA_of_all_eq hA ht
  have hu : gpsU s t = 0 := (gpsU_eq_zero_iff hm hs).mpr ht
  have hsol : solQuadric s t =
      (AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ : Set (Eucl n)) :=
    solQuadric_of_gpsU_eq_zero hm hs hu
  have hdim : Module.finrank ℝ
      (AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ).direction = n + 1 - m := by
    rw [AffineSubspace.direction_mk', finrank_satDirSubspace_orthogonal hm hs]
  have hsat : satAffSubspace s = AffineSubspace.mk' (gpsV s t) (satDirSubspace s) :=
    satAffSubspace_eq_mk'_of_mem (gpsV_mem_satAffSubspace hm hs)
  have hperp : ArePerpAffineSubspaces (AffineSubspace.mk' (gpsV s t) (satDirSubspace s)ᗮ)
      (satAffSubspace s) := by
    rw [hsat]; exact (arePerpAffineSubspaces_mk'_orthogonal (gpsV s t) (satDirSubspace s)).symm
  have hinter : solQuadric s t ∩ (satAffSubspace s : Set (Eucl n)) = {gpsV s t} := by
    rw [hsol, hsat, Set.inter_comm]
    exact inter_mk'_orthogonal_eq_singleton (gpsV s t) (satDirSubspace s)
  exact ⟨hsol, hdim, hperp, hinter⟩

/-- Closing trichotomy: if neither the non-independent satellite condition nor the equal-pseudorange
condition holds under `rank A = m` and `|X| ≥ 2`, then the configuration satisfies all the
general-position hypotheses (`AffineIndependent ℝ s`, `m ≤ n + 1`, non-equal `t i`, and
nontrivial `gpsSqSolSet s t`). -/
theorem trichotomy_of_rank_gpsA_nontrivial {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hA : (gpsA s t).rank = m) (hX : (gpsSqSolSet s t).Nontrivial)
    (haff : ¬ ¬ AffineIndependent ℝ s) (ht : ¬ ∀ i j : Fin m, t i = t j) :
    AffineIndependent ℝ s ∧ m ≤ n + 1 ∧ (∃ i j : Fin m, t i ≠ t j) ∧
      (gpsSqSolSet s t).Nontrivial := by
  have hs : AffineIndependent ℝ s := not_not.mp haff
  have hmn : m ≤ n + 1 := card_le_add_one_of_rank_gpsA_nontrivial hA hX
  push Not at ht
  exact ⟨hs, hmn, ht, hX⟩

end Theorem65

end

end Papers.arxiv_2605_28436
