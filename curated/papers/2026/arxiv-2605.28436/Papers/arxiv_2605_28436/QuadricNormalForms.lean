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
public import Mathlib.Basic.Real.Sign

/-!
# Normal Forms and Eccentricity Sign Law for Solution and Satellite Quadrics

Formalization of the Section 4a parameters, transverse satellite subspace, normal-form equations
for `gpsG` and `gpsH`, and eccentricity sign law from Mireille Boutin and Gregor Kemper,
"Localization from Pseudoranges: Quadrics and Duality" (`arXiv:2605.28436`), under standard
Lean axioms.

## Main declarations

* `gpsEcc`, `gpsUnitAxis`, `gpsMu`, `gpsRho`, `gpsCenter`, `gpsLambda1`, `gpsLambda2`,
  `satTransSubspace`, `satCanonicalTransBasis`: quadric parameters and transverse satellite
  subspace.
* `gpsH`, `tildeH_gpsV_add_smul_gpsU_add_mem`, `tildeH_gpsV_add_smul_gpsU_add_sum`:
  coordinate representation of the satellite residual `tildeH` inside `v + U`.
* `gpsG_eq_normalForm`, `gpsH_eq_normalForm`, `sign_gpsEcc_sq_sub_one_eq_sign_gpsRho`,
  `gpsG_eq_cylinder`, `gpsH_eq_cylinder`, `gpsG_eq_paraboloidForm`, `gpsH_eq_paraboloidForm`,
  `three_le_and_le_of_gpsEcc_eq_one`: normal-form identities, sign law, and paraboloid bounds.

## Source correspondence

* `\label{sShape}`, `\label{eqLambda}`: parameters and
  transverse subspace declarations.
* `\label{eqG}`,
  `\label{eqH3}`: normal-form and sign-law declarations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Matrix Submodule

/-! ## Parameters and transverse satellite subspace -/

section ParametersAndTransverseSubspace
variable {n m k l : ℕ}

/-- Eccentricity parameter `e = ‖gpsU s t‖` of the satellite quadric. -/
@[expose] def gpsEcc (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ := ‖gpsU s t‖
/-- Unit direction vector `e⁻¹ • gpsU s t` along the axis of symmetry when `gpsU s t ≠ 0`. -/
@[expose] def gpsUnitAxis (s : Fin m → Eucl n) (t : Fin m → ℝ) : Eucl n :=
  (gpsEcc s t)⁻¹ • gpsU s t
/-- Axial shift parameter `μ = (⟨u, v⟩ - α) / (e² - 1)` when `e ≠ 1`. -/
@[expose] def gpsMu (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ :=
  (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) / (gpsEcc s t ^ 2 - 1)
/-- Normal-form constant parameter `ρ = (⟨u, v⟩ - α)² / (e² - 1) - ‖v‖² + β` when `e ≠ 1`. -/
@[expose] def gpsRho (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ :=
  (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) ^ 2 / (gpsEcc s t ^ 2 - 1) -
    ‖gpsV s t‖ ^ 2 + gpsBeta s t
/-- Common center `c = v - μ • u` of `solQuadric` and `satQuadric` when `e ≠ 1`. -/
@[expose] def gpsCenter (s : Fin m → Eucl n) (t : Fin m → ℝ) : Eucl n :=
  gpsV s t - gpsMu s t • gpsU s t
/-- Vertex axial coordinate `λ₁ = (β - ‖v‖²) / (2(⟨u, v⟩ - α))` of `solQuadric` when `e = 1`. -/
@[expose] def gpsLambda1 (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ :=
  (gpsBeta s t - ‖gpsV s t‖ ^ 2) / (2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t))
/-- Vertex axial coordinate `λ₂ = λ₁ - (⟨u, v⟩ - α) / 2` of `satQuadric` when `e = 1`. -/
@[expose] def gpsLambda2 (s : Fin m → Eucl n) (t : Fin m → ℝ) : ℝ :=
  gpsLambda1 s t - (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) / 2
/-- Orthogonal complement of `ℝ • gpsU s t` inside `satDirSubspace s`. -/
@[expose] def satTransSubspace (s : Fin m → Eucl n) (t : Fin m → ℝ) : Submodule ℝ (Eucl n) :=
  satDirSubspace s ⊓ (Submodule.span ℝ {gpsU s t})ᗮ

theorem gpsEcc_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : gpsEcc s t = ‖gpsU s t‖ := rfl
theorem gpsUnitAxis_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsUnitAxis s t = (gpsEcc s t)⁻¹ • gpsU s t := rfl
theorem gpsMu_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsMu s t = (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) / (gpsEcc s t ^ 2 - 1) := rfl
theorem gpsRho_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsRho s t = (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) ^ 2 / (gpsEcc s t ^ 2 - 1) -
      ‖gpsV s t‖ ^ 2 + gpsBeta s t := rfl
theorem gpsCenter_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsCenter s t = gpsV s t - gpsMu s t • gpsU s t := rfl
theorem gpsLambda1_def (s : Fin m → Eucl n) (t : Fin m → ℝ) : gpsLambda1 s t =
    (gpsBeta s t - ‖gpsV s t‖ ^ 2) / (2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t)) := rfl
theorem gpsLambda2_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsLambda2 s t = gpsLambda1 s t - (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) / 2 := rfl
theorem satTransSubspace_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satTransSubspace s t = satDirSubspace s ⊓ (Submodule.span ℝ {gpsU s t})ᗮ := rfl

section
variable {s : Fin m → Eucl n} {t : Fin m → ℝ}

/-- Distinct pseudoranges on an affinely independent satellite configuration imply `gpsU s t ≠ 0`.
-/
theorem gpsU_ne_zero_of_exists_ne (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) : gpsU s t ≠ 0 :=
  let ⟨i, j, hij⟩ := ht; fun hu ↦ hij ((gpsU_eq_zero_iff hm hs).mp hu i j)

/-- Distinct pseudoranges on an affinely independent satellite configuration imply `0 < gpsEcc s t`.
-/
theorem gpsEcc_pos_of_exists_ne (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) : 0 < gpsEcc s t :=
  norm_pos_iff.mpr (gpsU_ne_zero_of_exists_ne hm hs ht)

/-- Distinct pseudoranges on an affinely independent satellite configuration imply `gpsEcc s t ≠ 0`.
-/
theorem gpsEcc_ne_zero_of_exists_ne (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) : gpsEcc s t ≠ 0 := (gpsEcc_pos_of_exists_ne hm hs ht).ne'

/-- Existence of two distinct pseudoranges implies `2 ≤ m`. -/
theorem two_le_of_exists_ne (ht : ∃ i j : Fin m, t i ≠ t j) : 2 ≤ m := by
  obtain ⟨i, j, hij⟩ := ht
  have h1 : 1 < Fintype.card (Fin m) :=
    Fintype.one_lt_card_iff.mpr ⟨i, j, fun h ↦ hij (congrArg t h)⟩
  rw [Fintype.card_fin] at h1; omega

/-- When `gpsU s t ≠ 0`, `gpsUnitAxis s t` has unit Euclidean norm. -/
theorem norm_gpsUnitAxis (hu : gpsU s t ≠ 0) : ‖gpsUnitAxis s t‖ = 1 := by
  rw [gpsUnitAxis_def, gpsEcc_def]; exact norm_smul_inv_norm hu

/-- Scaling `gpsUnitAxis s t` by `gpsEcc s t` recovers `gpsU s t` whenever `gpsU s t ≠ 0`. -/
theorem gpsEcc_smul_gpsUnitAxis (hu : gpsU s t ≠ 0) : gpsEcc s t • gpsUnitAxis s t = gpsU s t := by
  rw [gpsUnitAxis_def, smul_smul,
    mul_inv_cancel₀ (by rw [gpsEcc_def]; exact norm_ne_zero_iff.mpr hu), one_smul]

/-- The unit axis vector `gpsUnitAxis s t` lies in `satDirSubspace s`. -/
theorem gpsUnitAxis_mem_satDirSubspace (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    gpsUnitAxis s t ∈ satDirSubspace s :=
  (satDirSubspace s).smul_mem _ (gpsU_mem_satDirSubspace hm hs)

/-- Every vector in `satTransSubspace s t` is orthogonal to `gpsU s t`. -/
theorem inner_gpsU_eq_zero_of_mem_satTrans {w : Eucl n} (hw : w ∈ satTransSubspace s t) :
    inner ℝ (gpsU s t) w = 0 := (Submodule.mem_orthogonal _ _).mp hw.2 _ (Submodule.subset_span rfl)

/-- Every vector in `satTransSubspace s t` is orthogonal to `gpsUnitAxis s t`. -/
theorem inner_gpsUnitAxis_eq_zero_of_mem_satTrans {w : Eucl n} (hw : w ∈ satTransSubspace s t) :
    inner ℝ (gpsUnitAxis s t) w = 0 := by
  rw [gpsUnitAxis_def, real_inner_smul_left, inner_gpsU_eq_zero_of_mem_satTrans hw, mul_zero]

/-- When `gpsU s t ≠ 0`, `gpsUnitAxis s t` spans the same line as `gpsU s t`. -/
theorem span_gpsUnitAxis_eq_span_gpsU (hu : gpsU s t ≠ 0) :
    Submodule.span ℝ {gpsUnitAxis s t} = Submodule.span ℝ {gpsU s t} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ rfl; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro _ rfl; rw [← gpsEcc_smul_gpsUnitAxis hu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Orthogonal decomposition of `satDirSubspace s` along `gpsU s t` and `satTransSubspace s t`. -/
theorem satDirSubspace_eq_span_gpsU_sup_satTransSubspace (hm : 0 < m)
    (hs : AffineIndependent ℝ s) :
    satDirSubspace s = Submodule.span ℝ {gpsU s t} ⊔ satTransSubspace s t := by
  have hle : Submodule.span ℝ {gpsU s t} ≤ satDirSubspace s :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (gpsU_mem_satDirSubspace hm hs))
  rw [satTransSubspace_def, inf_comm]
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle).symm

/-- Orthogonal decomposition of `satDirSubspace s` along `gpsUnitAxis s t` and
`satTransSubspace s t`. -/
theorem satDirSubspace_eq_span_gpsUnitAxis_sup_satTransSubspace (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (hu : gpsU s t ≠ 0) :
    satDirSubspace s = Submodule.span ℝ {gpsUnitAxis s t} ⊔ satTransSubspace s t := by
  rw [span_gpsUnitAxis_eq_span_gpsU hu]
  exact satDirSubspace_eq_span_gpsU_sup_satTransSubspace hm hs

/-- The transverse satellite subspace `satTransSubspace s t` has dimension `m - 2`. -/
theorem finrank_satTransSubspace (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) : Module.finrank ℝ ↥(satTransSubspace s t) = m - 2 := by
  have hu := gpsU_ne_zero_of_exists_ne hm hs ht
  have hinf : Submodule.span ℝ {gpsU s t} ⊓ satTransSubspace s t = ⊥ := eq_bot_iff.mpr
    fun x ⟨hx₁, hx₂⟩ ↦ (Submodule.disjoint_def.mp
      (Submodule.span ℝ {gpsU s t}).orthogonal_disjoint) x hx₁ hx₂.2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ {gpsU s t}) (satTransSubspace s t)
  rw [← satDirSubspace_eq_span_gpsU_sup_satTransSubspace hm hs,
    (finrank_satDirSubspace_eq_iff_affineIndependent s hm).mpr hs,
    hinf, finrank_bot, add_zero, finrank_span_singleton hu] at hsum
  have hm2 : 2 ≤ m := two_le_of_exists_ne ht; omega

/-- Canonical orthonormal basis of `satTransSubspace s t` indexed by `Fin (m - 2)`. -/
def satCanonicalTransBasis (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) : OrthonormalBasis (Fin (m - 2)) ℝ ↥(satTransSubspace s t) :=
  (stdOrthonormalBasis ℝ ↥(satTransSubspace s t)).reindex
    (finCongr (finrank_satTransSubspace hm hs ht))

/-- `gpsU s t` together with any orthonormal basis of `satTransSubspace s t` spans
`satDirSubspace s`. -/
theorem span_insert_gpsU_satTrans_eq_satDirSubspace
    (w' : OrthonormalBasis (Fin l) ℝ ↥(satTransSubspace s t))
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    Submodule.span ℝ (insert (gpsU s t) (Set.range fun i : Fin l ↦ (w' i : Eucl n))) =
      satDirSubspace s := by
  rw [Set.singleton_union.symm, Submodule.span_union,
    span_orthonormalBasis_eq (satTransSubspace s t) w']
  exact (satDirSubspace_eq_span_gpsU_sup_satTransSubspace hm hs).symm

/-- `gpsUnitAxis s t` together with any orthonormal basis of `satTransSubspace s t` spans
`satDirSubspace s`. -/
theorem span_insert_gpsUnitAxis_satTrans_eq_satDirSubspace
    (w' : OrthonormalBasis (Fin l) ℝ ↥(satTransSubspace s t))
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t ≠ 0) :
    Submodule.span ℝ (insert (gpsUnitAxis s t) (Set.range fun i : Fin l ↦ (w' i : Eucl n))) =
      satDirSubspace s := by
  rw [← Set.singleton_union, Submodule.span_union,
    span_orthonormalBasis_eq (satTransSubspace s t) w']
  exact (satDirSubspace_eq_span_gpsUnitAxis_sup_satTransSubspace hm hs hu).symm

/-- Adjoining `gpsUnitAxis s t` to an orthonormal basis of `satTransSubspace s t` yields an
orthonormal family. -/
theorem orthonormal_gpsUnitAxis_sum_elim
    (w' : OrthonormalBasis (Fin l) ℝ ↥(satTransSubspace s t)) (hu : gpsU s t ≠ 0) :
    Orthonormal ℝ
      (Sum.elim (fun _ : Unit ↦ gpsUnitAxis s t) (fun i : Fin l ↦ (w' i : Eucl n))) := by
  rw [orthonormal_iff_ite]; rintro (⟨⟩ | i) (⟨⟩ | j)
  · simp [norm_gpsUnitAxis hu]
  · simp [inner_gpsUnitAxis_eq_zero_of_mem_satTrans (w' j).2]
  · simp [real_inner_comm, inner_gpsUnitAxis_eq_zero_of_mem_satTrans (w' i).2]
  · simp [show inner ℝ (w' i : Eucl n) (w' j : Eucl n) = inner ℝ (w' i) (w' j) from rfl,
      w'.inner_eq_ite i j]

/-- Decomposition of points in `satAffSubspace s` along `gpsV s t`, `gpsU s t`, and
`satTransSubspace s t`. -/
theorem mem_satAffSubspace_iff_exists_satTrans (hm : 0 < m) (hs : AffineIndependent ℝ s)
    {s' : Eucl n} : s' ∈ satAffSubspace s ↔
      ∃ z₀ : ℝ, ∃ w' ∈ satTransSubspace s t, s' = gpsV s t + z₀ • gpsU s t + w' := by
  have hv := gpsV_mem_satAffSubspace (t := t) hm hs
  have hmem_dir : s' ∈ satAffSubspace s ↔ s' - gpsV s t ∈ satDirSubspace s := by
    rw [← satAffSubspace_direction]
    exact ⟨fun hs' ↦ AffineSubspace.vsub_mem_direction hs' hv, fun hdir ↦ by
      simpa [vadd_eq_add, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hdir hv⟩
  rw [hmem_dir, satDirSubspace_eq_span_gpsU_sup_satTransSubspace hm hs, Submodule.mem_sup]
  exact ⟨fun ⟨_, hx₁, w', hw', hsum⟩ ↦ let ⟨z₀, hz₀⟩ := Submodule.mem_span_singleton.mp hx₁
      ⟨z₀, w', hw', by rw [eq_add_of_sub_eq' hsum.symm, hz₀]; abel⟩,
    fun ⟨z₀, w', hw', heq⟩ ↦ ⟨z₀ • gpsU s t, Submodule.mem_span_singleton.mpr ⟨z₀, rfl⟩,
      w', hw', by rw [heq]; abel⟩⟩

/-- Coordinate parameterization of `satAffSubspace s` using an orthonormal basis of
`satTransSubspace s t`. -/
theorem mem_satAffSubspace_iff_exists_satTransBasis
    (w' : OrthonormalBasis (Fin l) ℝ ↥(satTransSubspace s t))
    (hm : 0 < m) (hs : AffineIndependent ℝ s) {s' : Eucl n} : s' ∈ satAffSubspace s ↔
      ∃ z₀ : ℝ, ∃ z : Fin l → ℝ,
        s' = gpsV s t + z₀ • gpsU s t + ∑ i : Fin l, z i • (w' i : Eucl n) := by
  rw [mem_satAffSubspace_iff_exists_satTrans (t := t) hm hs]
  refine exists_congr fun z₀ ↦ ⟨fun ⟨w, hw, heq⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨∑ i, z i • (w' i : Eucl n),
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (z i) (w' i).2, hz⟩⟩
  rw [← span_orthonormalBasis_eq (satTransSubspace s t) w',
    Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨z, rfl⟩ := hw; exact ⟨z, heq⟩

end

/-- The axis vector `gpsU s t` is orthogonal to `satTransSubspace s t`. -/
theorem gpsU_mem_satTransSubspace_orthogonal (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsU s t ∈ (satTransSubspace s t)ᗮ := fun _ hw ↦ by
  rw [real_inner_comm]; exact inner_gpsU_eq_zero_of_mem_satTrans hw

/-- The unit axis vector `gpsUnitAxis s t` is orthogonal to `satTransSubspace s t`. -/
theorem gpsUnitAxis_mem_satTransSubspace_orthogonal (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    gpsUnitAxis s t ∈ (satTransSubspace s t)ᗮ :=
  (satTransSubspace s t)ᗮ.smul_mem _ (gpsU_mem_satTransSubspace_orthogonal s t)

end ParametersAndTransverseSubspace

/-! ## Normal forms, sign law, and eccentricity cases -/

section NormalFormsAndSignLaw
variable {n m k l : ℕ}

/-- Coordinate quadratic polynomial `h(z₀, z)` defining the satellite quadric inside `v + U`. -/
@[expose] def gpsH {n m l : ℕ} (s : Fin m → Eucl n) (t : Fin m → ℝ) (z₀ : ℝ) (z : Fin l → ℝ) :
    ℝ :=
  (∑ i : Fin l, z i ^ 2) - gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * z₀ ^ 2 -
    2 * gpsEcc s t ^ 2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * z₀ -
    (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) ^ 2 - ‖gpsV s t‖ ^ 2 + gpsBeta s t

theorem gpsH_def {n m l : ℕ} (s : Fin m → Eucl n) (t : Fin m → ℝ) (z₀ : ℝ) (z : Fin l → ℝ) :
    gpsH s t z₀ z =
      (∑ i : Fin l, z i ^ 2) - gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * z₀ ^ 2 -
        2 * gpsEcc s t ^ 2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * z₀ -
        (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) ^ 2 - ‖gpsV s t‖ ^ 2 + gpsBeta s t := rfl

private theorem norm_sq_sum_orthonormalBasis_trans {S : Submodule ℝ (Eucl n)}
    (w : OrthonormalBasis (Fin l) ℝ ↥S) (c : Fin l → ℝ) :
    ‖∑ j : Fin l, c j • (w j : Eucl n)‖ ^ 2 = ∑ j : Fin l, c j ^ 2 := by
  let ysub : ↥S := ∑ j : Fin l, c j • w j
  rw [show ‖∑ j : Fin l, c j • (w j : Eucl n)‖ = ‖ysub‖ by
    change _ = ‖(ysub : Eucl n)‖; simp [ysub], ← w.sum_sq_inner_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : inner ℝ ysub (w j) = c j := by
    simp only [ysub, sum_inner]
    have ht : ∀ i : Fin l, inner ℝ (c i • w i) (w j) = if i = j then c i else 0 := fun i ↦ by
      rw [real_inner_smul_left, w.inner_eq_ite i j]; by_cases h : i = j <;> simp [h]
    simp [ht]
  rw [hij]

variable {s : Fin m → Eucl n} {t : Fin m → ℝ}

/-- Evaluation of `tildeH s t` at `gpsV s t + z₀ • gpsU s t + w'` for `w' ∈ satTransSubspace s t`.
-/
theorem tildeH_gpsV_add_smul_gpsU_add_mem (z₀ : ℝ) {w' : Eucl n} (hw' : w' ∈ satTransSubspace s t) :
    tildeH s t (gpsV s t + z₀ • gpsU s t + w') =
      ‖w'‖ ^ 2 - gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * z₀ ^ 2 -
        2 * gpsEcc s t ^ 2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * z₀ -
        (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) ^ 2 - ‖gpsV s t‖ ^ 2 + gpsBeta s t := by
  have huw' := inner_gpsU_eq_zero_of_mem_satTrans hw'
  have h1 : inner ℝ (gpsU s t) (gpsV s t + z₀ • gpsU s t + w') =
      inner ℝ (gpsU s t) (gpsV s t) + z₀ * ‖gpsU s t‖ ^ 2 := by
    rw [inner_add_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, huw']; ring
  have h2 : ‖gpsV s t + z₀ • gpsU s t + w'‖ ^ 2 = ‖gpsV s t‖ ^ 2 +
      2 * z₀ * inner ℝ (gpsU s t) (gpsV s t) + z₀ ^ 2 * ‖gpsU s t‖ ^ 2 +
      2 * inner ℝ (gpsV s t) w' + ‖w'‖ ^ 2 := by
    have ha : ‖gpsV s t + z₀ • gpsU s t‖ ^ 2 = ‖gpsV s t‖ ^ 2 +
        2 * z₀ * inner ℝ (gpsU s t) (gpsV s t) + z₀ ^ 2 * ‖gpsU s t‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm (gpsV s t) (gpsU s t)]; ring
    rw [norm_add_sq_real, ha, inner_add_left, inner_smul_left, huw']; ring
  have h3 : inner ℝ (gpsAlpha s t • gpsU s t - gpsV s t) (gpsV s t + z₀ • gpsU s t + w') =
      gpsAlpha s t * (inner ℝ (gpsU s t) (gpsV s t) + z₀ * ‖gpsU s t‖ ^ 2) -
        (‖gpsV s t‖ ^ 2 + z₀ * inner ℝ (gpsU s t) (gpsV s t) + inner ℝ (gpsV s t) w') := by
    rw [inner_sub_left, real_inner_smul_left, h1, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, inner_smul_right, real_inner_comm (gpsV s t) (gpsU s t)]
  rw [tildeH_def, h1, h2, h3, gpsEcc_def]; ring

/-- In coordinates with respect to an orthonormal basis `w'` of `satTransSubspace s t`,
`tildeH s t` coincides with `gpsH s t`. -/
theorem tildeH_gpsV_add_smul_gpsU_add_sum
    (w' : OrthonormalBasis (Fin l) ℝ ↥(satTransSubspace s t)) (z₀ : ℝ) (z : Fin l → ℝ) :
    tildeH s t (gpsV s t + z₀ • gpsU s t + ∑ i : Fin l, z i • (w' i : Eucl n)) =
      gpsH s t z₀ z := by
  have hw'_mem : (∑ i : Fin l, z i • (w' i : Eucl n)) ∈ satTransSubspace s t :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (z i) (w' i).2
  rw [tildeH_gpsV_add_smul_gpsU_add_mem z₀ hw'_mem, norm_sq_sum_orthonormalBasis_trans w' z,
    gpsH_def]

/-- When `1 < gpsEcc s t`, we have `0 < gpsEcc s t ^ 2 - 1`. -/
theorem gpsEcc_sq_sub_one_pos (he : 1 < gpsEcc s t) : 0 < gpsEcc s t ^ 2 - 1 := by
  have : 0 ≤ gpsEcc s t := norm_nonneg _; nlinarith

/-- When `gpsEcc s t < 1`, we have `0 < 1 - gpsEcc s t ^ 2`. -/
theorem one_sub_gpsEcc_sq_pos (he : gpsEcc s t < 1) : 0 < 1 - gpsEcc s t ^ 2 := by
  have : 0 ≤ gpsEcc s t := norm_nonneg _; nlinarith

/-- When `gpsEcc s t ≠ 1`, we have `gpsEcc s t ^ 2 - 1 ≠ 0`. -/
theorem gpsEcc_sq_sub_one_ne_zero (he : gpsEcc s t ≠ 1) : gpsEcc s t ^ 2 - 1 ≠ 0 :=
  (lt_or_gt_of_ne he).elim (fun h ↦ (sub_neg.mpr (by linarith [one_sub_gpsEcc_sq_pos h])).ne)
    fun h ↦ (gpsEcc_sq_sub_one_pos h).ne'

private theorem sign_mul_sqrt_abs_sq (x r : ℝ) :
    Real.sign x * (Real.sqrt |x| * r) ^ 2 = x * r ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (abs_nonneg x), ← mul_assoc]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

/-- Algebraic normal form of `gpsG s t` obtained by completing the square when `gpsEcc s t ≠ 1`. -/
theorem gpsG_eq_alg_normalForm (he : gpsEcc s t ≠ 1) (y₀ : ℝ) (y : Fin k → ℝ) : gpsG s t y₀ y =
    (∑ j : Fin k, y j ^ 2) + (gpsEcc s t ^ 2 - 1) * (y₀ + gpsMu s t) ^ 2 - gpsRho s t := by
  rw [gpsG_def, ← gpsEcc_def, gpsMu_def, gpsRho_def]
  field_simp [gpsEcc_sq_sub_one_ne_zero he]; ring

/-- Signed normal form of `gpsG s t` when `gpsEcc s t ≠ 1`, separating `Real.sign (e² - 1)` and
the squared axial term `(√|e² - 1| * (y₀ + μ))²`. -/
theorem gpsG_eq_normalForm (he : gpsEcc s t ≠ 1) (y₀ : ℝ) (y : Fin k → ℝ) : gpsG s t y₀ y =
    (∑ j : Fin k, y j ^ 2) + Real.sign (gpsEcc s t ^ 2 - 1) *
      (Real.sqrt |gpsEcc s t ^ 2 - 1| * (y₀ + gpsMu s t)) ^ 2 - gpsRho s t := by
  rw [gpsG_eq_alg_normalForm he, sign_mul_sqrt_abs_sq]

/-- Algebraic normal form of the zero-transverse solution polynomial `gpsG0 s t` when
`gpsEcc s t ≠ 1`. -/
theorem gpsG0_eq_alg_normalForm (he : gpsEcc s t ≠ 1) (b : ℝ) :
    gpsG0 s t b = (gpsEcc s t ^ 2 - 1) * (b + gpsMu s t) ^ 2 - gpsRho s t := by
  rw [← gpsG_zero (k := 0), gpsG_eq_alg_normalForm he]; simp

/-- Algebraic normal form of `gpsH s t` obtained by completing the square when `gpsEcc s t ≠ 1`. -/
theorem gpsH_eq_alg_normalForm (he : gpsEcc s t ≠ 1) (z₀ : ℝ) (z : Fin l → ℝ) :
    gpsH s t z₀ z = (∑ i : Fin l, z i ^ 2) -
      gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * (z₀ + gpsMu s t) ^ 2 + gpsRho s t := by
  rw [gpsH_def, gpsMu_def, gpsRho_def]; field_simp [gpsEcc_sq_sub_one_ne_zero he]; ring

/-- Signed normal form of `gpsH s t` when `gpsEcc s t ≠ 1`, separating `Real.sign (e² - 1)` and
the squared axial term `(e √|e² - 1| * (z₀ + μ))²`. -/
theorem gpsH_eq_normalForm (he : gpsEcc s t ≠ 1) (z₀ : ℝ) (z : Fin l → ℝ) :
    gpsH s t z₀ z = (∑ i : Fin l, z i ^ 2) - Real.sign (gpsEcc s t ^ 2 - 1) *
      (gpsEcc s t * Real.sqrt |gpsEcc s t ^ 2 - 1| * (z₀ + gpsMu s t)) ^ 2 + gpsRho s t := by
  rw [gpsH_eq_alg_normalForm he,
    show Real.sign (gpsEcc s t ^ 2 - 1) *
        (gpsEcc s t * Real.sqrt |gpsEcc s t ^ 2 - 1| * (z₀ + gpsMu s t)) ^ 2 =
      gpsEcc s t ^ 2 * (Real.sign (gpsEcc s t ^ 2 - 1) *
        (Real.sqrt |gpsEcc s t ^ 2 - 1| * (z₀ + gpsMu s t)) ^ 2) by ring,
    sign_mul_sqrt_abs_sq]; ring

/-- Algebraic normal form of `tildeH s t` at `gpsV s t + z₀ • gpsU s t + w'` when
`gpsEcc s t ≠ 1` and `w' ∈ satTransSubspace s t`. -/
theorem tildeH_eq_alg_normalForm_of_mem (he : gpsEcc s t ≠ 1) (z₀ : ℝ) {w' : Eucl n}
    (hw' : w' ∈ satTransSubspace s t) : tildeH s t (gpsV s t + z₀ • gpsU s t + w') =
      ‖w'‖ ^ 2 - gpsEcc s t ^ 2 * (gpsEcc s t ^ 2 - 1) * (z₀ + gpsMu s t) ^ 2 + gpsRho s t := by
  rw [tildeH_gpsV_add_smul_gpsU_add_mem z₀ hw', gpsMu_def, gpsRho_def]
  field_simp [gpsEcc_sq_sub_one_ne_zero he]; ring

/-- When `1 < gpsEcc s t` and `gpsSqSolSet s t` is nontrivial, `0 < gpsRho s t`. -/
theorem gpsRho_pos_of_one_lt_gpsEcc (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : 1 < gpsEcc s t) : 0 < gpsRho s t := by
  by_contra hle; push Not at hle; have he2 := gpsEcc_sq_sub_one_pos he
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := hX
  obtain ⟨y₁, _, hx₁, hg₁⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp₁
  obtain ⟨y₂, _, hx₂, hg₂⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp₂
  have hg₀₁ : ‖y₁‖ ^ 2 + gpsG0 s t p₁.1 = 0 := by rw [gpsG0_def]; linarith [hg₁]
  have hg₀₂ : ‖y₂‖ ^ 2 + gpsG0 s t p₂.1 = 0 := by rw [gpsG0_def]; linarith [hg₂]
  rw [gpsG0_eq_alg_normalForm (ne_of_gt he)] at hg₀₁ hg₀₂
  have hy₁0 : y₁ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg (p₁.1 + gpsMu s t)])
  have hy₂0 : y₂ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg (p₂.1 + gpsMu s t)])
  have hb₁ : p₁.1 = -gpsMu s t := by
    linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y₁‖] : (p₁.1 + gpsMu s t) ^ 2 = 0)]
  have hb₂ : p₂.1 = -gpsMu s t := by
    linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y₂‖] : (p₂.1 + gpsMu s t) ^ 2 = 0)]
  exact hp_ne (Prod.ext (hb₁.trans hb₂.symm) (by rw [hx₁, hx₂, hy₁0, hy₂0, hb₁, hb₂]))

/-- When `gpsEcc s t < 1` and pseudoranges are not all equal, `gpsRho s t < 0`. -/
theorem gpsRho_neg_of_gpsEcc_lt_one (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (he : gpsEcc s t < 1) : gpsRho s t < 0 := by
  by_contra hge; push Not at hge
  have he2 := mul_pos (sq_pos_of_pos (gpsEcc_pos_of_exists_ne hm hs ht)) (one_sub_gpsEcc_sq_pos he)
  have sat_eq : ∀ k : Fin m, s k = gpsCenter s t := fun k ↦ by
    have hk_h : tildeH s t (s k) = 0 := (satQuadricPrime_eq s t ▸ sat_mem_satQuadricPrime hm hs k).2
    obtain ⟨z₀, w', hw', hsk⟩ := (mem_satAffSubspace_iff_exists_satTrans hm hs).mp
      (sat_mem_satAffSubspace s k)
    rw [hsk, tildeH_eq_alg_normalForm_of_mem (ne_of_lt he) z₀ hw'] at hk_h
    have hw'0 : w' = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg (z₀ + gpsMu s t)])
    have hz0 : z₀ = -gpsMu s t := by
      linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w'‖] : (z₀ + gpsMu s t) ^ 2 = 0)]
    rw [hsk, hw'0, hz0, add_zero, neg_smul, ← sub_eq_add_neg, gpsCenter_def]
  obtain ⟨i, j, hij⟩ := ht
  exact (fun h ↦ hij (congrArg t h)) (hs.injective ((sat_eq i).trans (sat_eq j).symm))

/-- Sign law for non-unit eccentricity: when pseudoranges are not all equal, `gpsSqSolSet s t` is
nontrivial, and `gpsEcc s t ≠ 1`, `gpsRho s t` has the exact same sign as `gpsEcc s t ^ 2 - 1`. -/
theorem sign_gpsEcc_sq_sub_one_eq_sign_gpsRho (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t ≠ 1) :
    Real.sign (gpsEcc s t ^ 2 - 1) = Real.sign (gpsRho s t) :=
  (lt_or_gt_of_ne he).elim
    (fun h ↦ by rw [Real.sign_of_neg (by linarith [one_sub_gpsEcc_sq_pos h]),
      Real.sign_of_neg (gpsRho_neg_of_gpsEcc_lt_one hm hs ht h)])
    fun h ↦ by rw [Real.sign_of_pos (gpsEcc_sq_sub_one_pos h),
      Real.sign_of_pos (gpsRho_pos_of_one_lt_gpsEcc hm hs hX h)]

/-- Positivity of `gpsRho s t / (gpsEcc s t ^ 2 - 1)` when `gpsEcc s t ≠ 1` and `gpsSqSolSet s t`
is nontrivial. -/
theorem gpsRho_div_gpsEcc_sq_sub_one_pos (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t ≠ 1) :
    0 < gpsRho s t / (gpsEcc s t ^ 2 - 1) :=
  (lt_or_gt_of_ne he).elim (fun h ↦ div_pos_of_neg_of_neg (gpsRho_neg_of_gpsEcc_lt_one hm hs ht h)
      (by linarith [one_sub_gpsEcc_sq_pos h]))
    fun h ↦ div_pos (gpsRho_pos_of_one_lt_gpsEcc hm hs hX h) (gpsEcc_sq_sub_one_pos h)

/-- Positivity of `gpsRho s t * (gpsEcc s t ^ 2 - 1)` when `gpsEcc s t ≠ 1` and `gpsSqSolSet s t`
is nontrivial. -/
theorem gpsRho_mul_gpsEcc_sq_sub_one_pos (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (ht : ∃ i j : Fin m, t i ≠ t j) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t ≠ 1) :
    0 < gpsRho s t * (gpsEcc s t ^ 2 - 1) :=
  (lt_or_gt_of_ne he).elim (fun h ↦ mul_pos_of_neg_of_neg (gpsRho_neg_of_gpsEcc_lt_one hm hs ht h)
      (by linarith [one_sub_gpsEcc_sq_pos h]))
    fun h ↦ mul_pos (gpsRho_pos_of_one_lt_gpsEcc hm hs hX h) (gpsEcc_sq_sub_one_pos h)

/-- Cylinder form of `gpsG s t` when `gpsEcc s t = 1` and `⟨gpsU s t, gpsV s t⟩ = gpsAlpha s t`. -/
theorem gpsG_eq_cylinder (he : gpsEcc s t = 1)
    (hα : inner ℝ (gpsU s t) (gpsV s t) = gpsAlpha s t) (y₀ : ℝ) (y : Fin k → ℝ) :
    gpsG s t y₀ y = (∑ j : Fin k, y j ^ 2) + ‖gpsV s t‖ ^ 2 - gpsBeta s t := by
  rw [gpsG_def, ← gpsEcc_def, he, hα]; ring

/-- Cylinder form of `gpsH s t` when `gpsEcc s t = 1` and `⟨gpsU s t, gpsV s t⟩ = gpsAlpha s t`. -/
theorem gpsH_eq_cylinder (he : gpsEcc s t = 1)
    (hα : inner ℝ (gpsU s t) (gpsV s t) = gpsAlpha s t) (z₀ : ℝ) (z : Fin l → ℝ) :
    gpsH s t z₀ z = (∑ i : Fin l, z i ^ 2) - ‖gpsV s t‖ ^ 2 + gpsBeta s t := by
  rw [gpsH_def, he, hα]; ring

/-- When `gpsEcc s t = 1`, `⟨gpsU s t, gpsV s t⟩ = gpsAlpha s t`, and `gpsSqSolSet s t` is
nonempty, the constant term `‖gpsV s t‖ ^ 2 - gpsBeta s t` vanishes. -/
theorem norm_gpsV_sq_sub_gpsBeta_eq_zero_of_gpsEcc_eq_one (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nonempty) (he : gpsEcc s t = 1)
    (hα : inner ℝ (gpsU s t) (gpsV s t) = gpsAlpha s t) : ‖gpsV s t‖ ^ 2 - gpsBeta s t = 0 := by
  obtain ⟨p, hp⟩ := hX; obtain ⟨y, _, _, hg⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp
  have hu : ‖gpsU s t‖ = 1 := by rwa [← gpsEcc_def]
  have hle : ‖gpsV s t‖ ^ 2 - gpsBeta s t ≤ 0 := by rw [hu, hα] at hg; nlinarith [sq_nonneg ‖y‖]
  have h0_h : tildeH s t (s ⟨0, hm⟩) = 0 :=
    (satQuadricPrime_eq s t ▸ sat_mem_satQuadricPrime hm hs ⟨0, hm⟩).2
  obtain ⟨z₀, w', hw', hs0⟩ :=
    (mem_satAffSubspace_iff_exists_satTrans hm hs).mp (sat_mem_satAffSubspace s ⟨0, hm⟩)
  rw [hs0, tildeH_gpsV_add_smul_gpsU_add_mem z₀ hw', he, hα] at h0_h
  linarith [show 0 ≤ ‖gpsV s t‖ ^ 2 - gpsBeta s t by nlinarith [sq_nonneg ‖w'‖]]

/-- When `gpsEcc s t = 1`, `⟨gpsU s t, gpsV s t⟩ = gpsAlpha s t`, and `gpsSqSolSet s t` is
nonempty, the configuration falls into the collinear two-satellite degenerate case. -/
theorem exists_fin2_eq_of_gpsEcc_eq_one_and_inner_eq (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nonempty) (he : gpsEcc s t = 1)
    (hα : inner ℝ (gpsU s t) (gpsV s t) = gpsAlpha s t) :
    ∃ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| =
        ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖ :=
  (forall_gpsG0_eq_zero_iff hm hs).mp ((forall_gpsG0_eq_zero_iff_coeffs s t).mpr
    ⟨by rwa [← gpsEcc_def], hα,
      sub_eq_zero.mp (norm_gpsV_sq_sub_gpsBeta_eq_zero_of_gpsEcc_eq_one hm hs hX he hα)⟩)

/-- Characterization of the non-collinear assumption `¬ ∀ b, gpsG0 s t b = 0`. -/
theorem not_forall_gpsG0_eq_zero_iff (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    (¬ ∀ b : ℝ, gpsG0 s t b = 0) ↔ 2 < m ∨ ∀ h2 : m = 2,
      |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
        ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖ := by
  rw [forall_gpsG0_eq_zero_iff hm hs]; push Not
  exact ⟨Or.inr, fun h h2 ↦ h.elim (fun hm2 ↦ absurd h2 (by omega)) (fun hne ↦ hne h2)⟩

/-- In the non-collinear unit-eccentricity regime with nontrivial `gpsSqSolSet s t`,
`⟨gpsU s t, gpsV s t⟩ - gpsAlpha s t` is nonzero. -/
theorem inner_gpsU_gpsV_sub_gpsAlpha_ne_zero_of_gpsEcc_eq_one (hm : 0 < m)
    (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t = 1)
    (hnc : 2 < m ∨ ∀ h2 : m = 2, |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
      ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) :
    inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t ≠ 0 := fun hsub ↦ by
  obtain ⟨h2, heq⟩ := exists_fin2_eq_of_gpsEcc_eq_one_and_inner_eq hm hs hX.nonempty he
    (sub_eq_zero.mp hsub)
  exact hnc.elim (fun hm2 ↦ absurd h2 (by omega)) (fun hne ↦ hne h2 heq)

/-- Paraboloid normal form of `gpsG s t` when `gpsEcc s t = 1` and
`⟨gpsU s t, gpsV s t⟩ - gpsAlpha s t ≠ 0`. -/
theorem gpsG_eq_paraboloidForm (he : gpsEcc s t = 1)
    (hδ : inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t ≠ 0) (y₀ : ℝ) (y : Fin k → ℝ) :
    gpsG s t y₀ y = (∑ j : Fin k, y j ^ 2) +
      2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * (y₀ - gpsLambda1 s t) := by
  rw [gpsG_def, ← gpsEcc_def, he, gpsLambda1_def]; field_simp [hδ]; ring

/-- Paraboloid normal form of `gpsH s t` when `gpsEcc s t = 1` and
`⟨gpsU s t, gpsV s t⟩ - gpsAlpha s t ≠ 0`. -/
theorem gpsH_eq_paraboloidForm (he : gpsEcc s t = 1)
    (hδ : inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t ≠ 0) (z₀ : ℝ) (z : Fin l → ℝ) :
    gpsH s t z₀ z = (∑ i : Fin l, z i ^ 2) -
      2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * (z₀ - gpsLambda2 s t) := by
  rw [gpsH_def, he, gpsLambda2_def, gpsLambda1_def]; field_simp [hδ]; ring

/-- Paraboloid normal form of `tildeH s t` at `gpsV s t + z₀ • gpsU s t + w'` when
`gpsEcc s t = 1`, `⟨gpsU s t, gpsV s t⟩ - gpsAlpha s t ≠ 0`, and `w' ∈ satTransSubspace s t`. -/
theorem tildeH_eq_paraboloidForm_of_mem (he : gpsEcc s t = 1)
    (hδ : inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t ≠ 0) (z₀ : ℝ) {w' : Eucl n}
    (hw' : w' ∈ satTransSubspace s t) : tildeH s t (gpsV s t + z₀ • gpsU s t + w') =
      ‖w'‖ ^ 2 - 2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * (z₀ - gpsLambda2 s t) := by
  rw [tildeH_gpsV_add_smul_gpsU_add_mem z₀ hw', he, gpsLambda2_def, gpsLambda1_def]
  field_simp [hδ]; ring

/-- In the non-collinear paraboloid regime (`gpsEcc s t = 1`, `gpsSqSolSet s t` nontrivial),
the number of satellites satisfies `3 ≤ m ≤ n`. -/
theorem three_le_and_le_of_gpsEcc_eq_one (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (he : gpsEcc s t = 1) (hnc : 2 < m ∨ ∀ h2 : m = 2,
      |t (Fin.cast h2.symm 0) - t (Fin.cast h2.symm 1)| ≠
        ‖s (Fin.cast h2.symm 0) - s (Fin.cast h2.symm 1)‖) : 3 ≤ m ∧ m ≤ n := by
  have hm_le := card_le_add_one_of_affineIndependent hs
  have hm_ne_1 : m ≠ 1 := fun hm1 ↦ by
    have h0 : gpsEcc s t = 0 := by rw [gpsEcc_def, gpsU_eq_zero_of_card_eq_one hm1, norm_zero]
    linarith
  have hm_ne_2 : m ≠ 2 := fun hm2 ↦ hnc.elim (fun hgt ↦ absurd hm2 (by omega)) fun hne ↦ by
    subst hm2; have hnorm := norm_gpsU_fin2 hs t; rw [← gpsEcc_def, he] at hnorm
    exact hne rfl ((div_eq_one_iff_eq (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr ((affineIndependent_fin2_iff s).mp hs)))).mp hnorm.symm)
  have hm_ne_n1 : m ≠ n + 1 := fun hmn ↦ by
    have hδ := inner_gpsU_gpsV_sub_gpsAlpha_ne_zero_of_gpsEcc_eq_one hm hs hX he hnc
    have hbot : (satDirSubspace s)ᗮ = ⊥ := Submodule.finrank_eq_zero.mp (by
      rw [finrank_satDirSubspace_orthogonal hm hs, hmn]; omega)
    obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := hX
    obtain ⟨y₁, hy₁, hx₁, hg₁⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp₁
    obtain ⟨y₂, hy₂, hx₂, hg₂⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp₂
    rw [hbot, Submodule.mem_bot] at hy₁ hy₂
    have hpar : ∀ b : ℝ, gpsG0 s t b =
        2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * (b - gpsLambda1 s t) := fun b ↦ by
      rw [← gpsG_zero (k := 0), gpsG_eq_paraboloidForm he hδ]; simp
    have hg0₁ : gpsG0 s t p₁.1 = 0 := by
      rw [gpsG0_def]; rw [hy₁, norm_zero, zero_pow two_ne_zero, zero_add] at hg₁; exact hg₁
    have hg0₂ : gpsG0 s t p₂.1 = 0 := by
      rw [gpsG0_def]; rw [hy₂, norm_zero, zero_pow two_ne_zero, zero_add] at hg₂; exact hg₂
    rw [hpar] at hg0₁ hg0₂
    have hb₁ : p₁.1 = gpsLambda1 s t := sub_eq_zero.mp
      ((mul_eq_zero.mp hg0₁).resolve_left (mul_ne_zero two_ne_zero hδ))
    have hb₂ : p₂.1 = gpsLambda1 s t := sub_eq_zero.mp
      ((mul_eq_zero.mp hg0₂).resolve_left (mul_ne_zero two_ne_zero hδ))
    exact hp_ne (Prod.ext (hb₁.trans hb₂.symm) (by rw [hx₁, hx₂, hy₁, hy₂, hb₁, hb₂]))
  exact ⟨by omega, by omega⟩

end NormalFormsAndSignLaw

end

end Papers.arxiv_2605_28436
