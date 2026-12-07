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

public import Papers.arxiv_2605_28436.DegenerateCases

/-!
# The Quadric of Satellites

This module formalizes the dual locus and quadric of satellites from Mireille Boutin and Gregor
Kemper, "Localization from Pseudoranges: Quadrics and Duality" (`arXiv:2605.28436`), under
standard Lean axioms.

## Main declarations

* `satLocus`, `tildeH`, `satLocusQuad`, `satQuadric`, `satQuadricPrime`: the dual locus of
  satellites, its defining quadratic polynomial `\tilde h`, its explicit quadric candidate, and
  their spatial projections.
* `satLocus_of_eq_singleton`, `satLocus_of_eq_empty`: degenerate descriptions of `satLocus` and
  `satQuadric` when `gpsSqSolSet s t` is a singleton or empty.
* `gpsSqSolSet_snoc`, `norm_sub_sq_sub_sq_eq_gpsG_add_tildeH`,
  `mem_satAffSubspace_and_eq_of_rank_gpsA_snoc`, `gpsSqSolSet_snoc_eq_ite`: row-appended
  satellite matrices and solution sets, including the key algebraic splitting and rank lemma.
* `sat_mem_satLocusQuad`, `satLocusQuad_subset_satLocus`, `satLocus_eq_satLocusQuad_of_nontrivial`,
  `satQuadric_eq_of_nontrivial`: characterization of `satLocus` and `satQuadric` whenever at least
  two squared GPS solutions exist, together with the collinear specialization.
* `tildeH_of_gpsU_eq_zero`, `gpsSqSolSet_nontrivial_of_gpsU_eq_zero`,
  `satQuadric_of_gpsU_eq_zero`, `satLocus_of_gpsU_eq_zero`: equal-pseudorange spherical locus
  specialization.
* `exConeS`, `exConeT`, `satLocusQuad_exCone_ssubset_satLocus`: explicit three-satellite
  counterexample with a unique squared GPS solution showing that `satLocusQuad ⊂ satLocus` can
  be strict.

## Source correspondence

* `\label{eqS}`: `satLocus`, `sat_mem_satLocus`.
* `\label{tSat}`, `\label{tSatC}`: `tildeH`, `satLocusQuad`,
  `satLocusQuad_eq_of_orthonormalBasis`, `sat_mem_satLocusQuad`,
  `satLocusQuad_subset_satLocus`, `satLocus_eq_satLocusQuad_of_nontrivial`.
* `\label{rX1}`: `satLocus_of_eq_singleton`, `satQuadric_of_eq_singleton`,
  `satLocus_of_eq_empty`, `satQuadric_of_eq_empty`.
* `\label{lSat}`, `\label{eqGh}`: `gpsSqSolSet_snoc`,
  `mem_satAffSubspace_and_eq_of_rank_gpsA_snoc`, `norm_sub_sq_sub_sq_eq_gpsG_add_tildeH`,
  `gpsSqSolSet_snoc_eq_ite`.
* `\label{eqQsat}`: `satQuadric`, `satQuadricPrime`, `satQuadricPrime_eq`,
  `satQuadric_eq_of_nontrivial`, `satQuadric_of_forall_gpsG0_eq_zero`.
* `\label{exSphere2}`: `tildeH_of_gpsU_eq_zero`, `gpsSqSolSet_nontrivial_of_gpsU_eq_zero`,
  `satQuadric_of_gpsU_eq_zero`, `satLocus_of_gpsU_eq_zero`.
* `\label{exCone}`: `exConeS`, `exConeT`, `gpsSqSolSet_exCone`, `satLocus_exCone`,
  `tildeH_exCone`, `satLocusQuad_exCone`, `satLocusQuad_exCone_ssubset_satLocus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28436

noncomputable section

open Matrix Submodule

/-! ## Core definitions for the satellite locus and quadric -/

section CoreDefinitions
variable {n m k : ℕ}

/-- The dual locus `𝒮 ⊆ ℝ × Eucl n` of pairs `(t', s')` compatible with every solution in
`gpsSqSolSet s t`. -/
@[expose] def satLocus (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (ℝ × Eucl n) :=
  {q | ∀ p ∈ gpsSqSolSet s t, ‖q.2 - p.2‖ ^ 2 = (q.1 - p.1) ^ 2}

theorem satLocus_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satLocus s t = {q | ∀ p ∈ gpsSqSolSet s t, ‖q.2 - p.2‖ ^ 2 = (q.1 - p.1) ^ 2} := rfl

@[simp, grind =] theorem mem_satLocus_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    {q : ℝ × Eucl n} :
    q ∈ satLocus s t ↔ ∀ p ∈ gpsSqSolSet s t, ‖q.2 - p.2‖ ^ 2 = (q.1 - p.1) ^ 2 :=
  Iff.rfl

/-- Every original pseudorange-satellite pair `(t i, s i)` lies in `satLocus s t`. -/
theorem sat_mem_satLocus {s : Fin m → Eucl n} {t : Fin m → ℝ} (i : Fin m) :
    (t i, s i) ∈ satLocus s t :=
  fun _ hp ↦ (mem_gpsSqSolSet_iff.mp hp) i

/-- The quadratic polynomial defining the quadric of satellites. -/
@[expose] def tildeH (s : Fin m → Eucl n) (t : Fin m → ℝ) (s' : Eucl n) : ℝ :=
  ‖s'‖ ^ 2 - inner ℝ (gpsU s t) s' ^ 2 +
    2 * inner ℝ (gpsAlpha s t • gpsU s t - gpsV s t) s' + gpsBeta s t - gpsAlpha s t ^ 2

theorem tildeH_def (s : Fin m → Eucl n) (t : Fin m → ℝ) (s' : Eucl n) :
    tildeH s t s' = ‖s'‖ ^ 2 - inner ℝ (gpsU s t) s' ^ 2 +
      2 * inner ℝ (gpsAlpha s t • gpsU s t - gpsV s t) s' + gpsBeta s t - gpsAlpha s t ^ 2 :=
  rfl

/-- The quadric locus `𝒮' ⊆ ℝ × Eucl n` of pairs `(t', s')` with `s' ∈ satAffSubspace s`,
`t' = ⟨gpsU s t, s'⟩ - gpsAlpha s t`, and `tildeH s t s' = 0`. -/
@[expose] def satLocusQuad (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (ℝ × Eucl n) :=
  {q | q.2 ∈ satAffSubspace s ∧ q.1 = inner ℝ (gpsU s t) q.2 - gpsAlpha s t ∧
    tildeH s t q.2 = 0}

theorem satLocusQuad_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satLocusQuad s t = {q | q.2 ∈ satAffSubspace s ∧
      q.1 = inner ℝ (gpsU s t) q.2 - gpsAlpha s t ∧ tildeH s t q.2 = 0} :=
  rfl

@[simp, grind =] theorem mem_satLocusQuad_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    {q : ℝ × Eucl n} :
    q ∈ satLocusQuad s t ↔
      q.2 ∈ satAffSubspace s ∧ q.1 = inner ℝ (gpsU s t) q.2 - gpsAlpha s t ∧
        tildeH s t q.2 = 0 :=
  Iff.rfl

/-- Basis presentation of `satLocusQuad s t` using an orthonormal basis `w` of
`(satDirSubspace s)ᗮ`. -/
theorem satLocusQuad_eq_of_orthonormalBasis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m) :
    satLocusQuad s t =
      {q : ℝ × Eucl n | (∀ j : Fin k, inner ℝ q.2 (w j : Eucl n) = gpsGamma s w hm j) ∧
        q.1 = inner ℝ (gpsU s t) q.2 - gpsAlpha s t ∧ tildeH s t q.2 = 0} := by
  ext q
  simp only [mem_satLocusQuad_iff, Set.mem_ofPred_eq,
    mem_satAffSubspace_iff_forall_inner_eq_gpsGamma w hm]

/-- The quadric of satellites `Q_sat ⊆ Eucl n`, i.e., the spatial projection of `satLocus s t`. -/
@[expose] def satQuadric (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  {s' : Eucl n | ∃ t' : ℝ, (t', s') ∈ satLocus s t}

theorem satQuadric_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satQuadric s t = {s' : Eucl n | ∃ t' : ℝ, (t', s') ∈ satLocus s t} := rfl

@[simp, grind =] theorem mem_satQuadric_iff {s : Fin m → Eucl n} {t : Fin m → ℝ} {s' : Eucl n} :
    s' ∈ satQuadric s t ↔ ∃ t' : ℝ, (t', s') ∈ satLocus s t := Iff.rfl

/-- Every original satellite position `s i` belongs to `satQuadric s t`. -/
theorem sat_mem_satQuadric {s : Fin m → Eucl n} {t : Fin m → ℝ} (i : Fin m) :
    s i ∈ satQuadric s t :=
  ⟨t i, sat_mem_satLocus i⟩

/-- The spatial projection `Q_sat' ⊆ Eucl n` of `satLocusQuad s t`. -/
@[expose] def satQuadricPrime (s : Fin m → Eucl n) (t : Fin m → ℝ) : Set (Eucl n) :=
  {s' : Eucl n | ∃ t' : ℝ, (t', s') ∈ satLocusQuad s t}

theorem satQuadricPrime_def (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satQuadricPrime s t = {s' : Eucl n | ∃ t' : ℝ, (t', s') ∈ satLocusQuad s t} := rfl

@[simp, grind =] theorem mem_satQuadricPrime_iff {s : Fin m → Eucl n} {t : Fin m → ℝ}
    {s' : Eucl n} :
    s' ∈ satQuadricPrime s t ↔ ∃ t' : ℝ, (t', s') ∈ satLocusQuad s t := Iff.rfl

/-- `satQuadricPrime s t` consists precisely of all `s' ∈ satAffSubspace s` satisfying
`tildeH s t s' = 0`. -/
theorem satQuadricPrime_eq (s : Fin m → Eucl n) (t : Fin m → ℝ) :
    satQuadricPrime s t = {s' ∈ satAffSubspace s | tildeH s t s' = 0} := by
  ext s'
  simp only [mem_satQuadricPrime_iff, mem_satLocusQuad_iff]
  exact ⟨fun ⟨_, hs', _, hh⟩ ↦ ⟨hs', hh⟩,
    fun ⟨hs', hh⟩ ↦ ⟨inner ℝ (gpsU s t) s' - gpsAlpha s t, hs', rfl, hh⟩⟩

end CoreDefinitions

/-! ## Singleton and empty solution sets -/

section SingletonAndEmpty
variable {n m : ℕ}

/-- When `gpsSqSolSet s t = {(b₀, x₀)}`, `satLocus s t` is the light cone `t' = b₀ ± ‖s' - x₀‖`. -/
theorem satLocus_of_eq_singleton {s : Fin m → Eucl n} {t : Fin m → ℝ} {b₀ : ℝ} {x₀ : Eucl n}
    (hX : gpsSqSolSet s t = {(b₀, x₀)}) :
    satLocus s t = {q : ℝ × Eucl n | q.1 = b₀ + ‖q.2 - x₀‖ ∨ q.1 = b₀ - ‖q.2 - x₀‖} := by
  ext ⟨t', s'⟩
  simp only [mem_satLocus_iff, hX, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
  rw [eq_comm, sq_eq_sq_iff_eq_or_eq_neg]
  exact ⟨by rintro (h | h) <;> [left; right] <;> linarith,
    by rintro (h | h) <;> [left; right] <;> linarith⟩

/-- When `gpsSqSolSet s t` is a singleton, `satQuadric s t` is the entire space `Eucl n`. -/
theorem satQuadric_of_eq_singleton {s : Fin m → Eucl n} {t : Fin m → ℝ} {b₀ : ℝ} {x₀ : Eucl n}
    (hX : gpsSqSolSet s t = {(b₀, x₀)}) :
    satQuadric s t = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun s' ↦ ⟨b₀ + ‖s' - x₀‖, ?_⟩
  rw [satLocus_of_eq_singleton hX]; exact Or.inl rfl

/-- When `gpsSqSolSet s t = ∅`, `satLocus s t` is the entire space `ℝ × Eucl n`. -/
theorem satLocus_of_eq_empty {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hX : gpsSqSolSet s t = ∅) :
    satLocus s t = Set.univ := by ext q; simp [mem_satLocus_iff, hX]

/-- When `gpsSqSolSet s t = ∅`, `satQuadric s t` is the entire space `Eucl n`. -/
theorem satQuadric_of_eq_empty {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hX : gpsSqSolSet s t = ∅) :
    satQuadric s t = Set.univ := by ext s'; simp [mem_satQuadric_iff, satLocus_of_eq_empty hX]

end SingletonAndEmpty

/-! ## Row-appended matrices and algebraic splitting -/

section EnlargedSystem
variable {n m k : ℕ}

@[simp] theorem gpsB_snoc_castSucc (s : Fin m → Eucl n) (s' : Eucl n) (i : Fin m)
    (c : Fin n ⊕ Unit) :
    gpsB (Fin.snoc s s') i.castSucc c = gpsB s i c := by
  rcases c with j | ⟨⟩ <;> simp [Fin.snoc_castSucc]

/-- Evaluation of the appended row of `gpsB` at a spatial column. -/
theorem gpsB_snoc_last_inl (s : Fin m → Eucl n) (s' : Eucl n) (j : Fin n) :
    gpsB (Fin.snoc s s') (Fin.last m) (Sum.inl j) = 2 * s' j := by simp [Fin.snoc_last]

/-- Evaluation of the appended row of `gpsB` at the constant column. -/
theorem gpsB_snoc_last_inr (s : Fin m → Eucl n) (s' : Eucl n) (u : Unit) :
    gpsB (Fin.snoc s s') (Fin.last m) (Sum.inr u) = -1 := by simp

@[simp] theorem gpsA_snoc_castSucc (s : Fin m → Eucl n) (t : Fin m → ℝ) (s' : Eucl n)
    (t' : ℝ) (i : Fin m) (c : Unit ⊕ (Fin n ⊕ Unit)) :
    gpsA (Fin.snoc s s') (Fin.snoc t t') i.castSucc c = gpsA s t i c := by
  rcases c with ⟨⟩ | c' <;> simp [Fin.snoc_castSucc]

/-- Evaluation of the appended row of `gpsA` at the pseudorange column. -/
theorem gpsA_snoc_last_inl (s : Fin m → Eucl n) (t : Fin m → ℝ) (s' : Eucl n)
    (t' : ℝ) (u : Unit) :
    gpsA (Fin.snoc s s') (Fin.snoc t t') (Fin.last m) (Sum.inl u) = -2 * t' := by
  simp [Fin.snoc_last]

/-- Evaluation of the appended row of `gpsA` at a `gpsB` column. -/
theorem gpsA_snoc_last_inr (s : Fin m → Eucl n) (t : Fin m → ℝ) (s' : Eucl n)
    (t' : ℝ) (c : Fin n ⊕ Unit) :
    gpsA (Fin.snoc s s') (Fin.snoc t t') (Fin.last m) (Sum.inr c) =
      gpsB (Fin.snoc s s') (Fin.last m) c := by simp

theorem gpsB_eq_submatrix_gpsB_snoc (s : Fin m → Eucl n) (s' : Eucl n) :
    gpsB s = (gpsB (Fin.snoc s s')).submatrix Fin.castSucc id := by ext i c; simp

theorem gpsA_eq_submatrix_gpsA_snoc (s : Fin m → Eucl n) (t : Fin m → ℝ) (s' : Eucl n)
    (t' : ℝ) :
    gpsA s t = (gpsA (Fin.snoc s s') (Fin.snoc t t')).submatrix Fin.castSucc id := by ext i c; simp

@[simp] theorem gpsB_snoc_mulVec_castSucc (s : Fin m → Eucl n) (s' : Eucl n)
    (z : Fin n ⊕ Unit → ℝ) (i : Fin m) :
    (gpsB (Fin.snoc s s')).mulVec z i.castSucc = (gpsB s).mulVec z i := by simp [mulVec, dotProduct]

/-- Evaluation of `gpsB (Fin.snoc s s') *ᵥ vecPair v β` at the appended row. -/
theorem gpsB_snoc_mulVec_vecPair_last (s : Fin m → Eucl n) (s' : Eucl n)
    (v : Eucl n) (β : ℝ) :
    (gpsB (Fin.snoc s s')).mulVec (vecPair v β) (Fin.last m) = 2 * inner ℝ s' v - β := by
  rw [gpsB_mulVec_vecPair, Fin.snoc_last]

@[simp] theorem gpsA_snoc_mulVec_castSucc (s : Fin m → Eucl n) (t : Fin m → ℝ) (s' : Eucl n)
    (t' : ℝ) (z : Unit ⊕ (Fin n ⊕ Unit) → ℝ) (i : Fin m) :
    (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVec z i.castSucc = (gpsA s t).mulVec z i := by
  simp [mulVec, dotProduct]

/-- Evaluation of `gpsA (Fin.snoc s s') (Fin.snoc t t') *ᵥ vecTriple b v lam` at the appended
row. -/
theorem gpsA_snoc_mulVec_vecTriple_last (s : Fin m → Eucl n) (t : Fin m → ℝ)
    (s' : Eucl n) (t' : ℝ) (b : ℝ) (v : Eucl n) (lam : ℝ) :
    (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVec (vecTriple b v lam) (Fin.last m) =
      -2 * t' * b + 2 * inner ℝ s' v - lam := by
  rw [gpsA_mulVec_vecTriple, Fin.snoc_last, Fin.snoc_last]

/-- The squared solution set of the enlarged system `(Fin.snoc s s', Fin.snoc t t')` consists
of all solutions in `gpsSqSolSet s t` satisfying the equation `‖s' - x‖^2 = (t' - b)^2`. -/
theorem gpsSqSolSet_snoc (s : Fin m → Eucl n) (t : Fin m → ℝ) (s' : Eucl n) (t' : ℝ) :
    gpsSqSolSet (Fin.snoc s s') (Fin.snoc t t') =
      {p ∈ gpsSqSolSet s t | ‖s' - p.2‖ ^ 2 = (t' - p.1) ^ 2} := by
  ext p; simp only [mem_gpsSqSolSet_iff]
  constructor
  · exact fun h ↦ ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h i.castSucc,
      by simpa [Fin.snoc_last] using h (Fin.last m)⟩
  · rintro ⟨hp, hlast⟩ i
    induction i using Fin.lastCases with
    | last => simpa [Fin.snoc_last] using hlast
    | cast j => simpa [Fin.snoc_castSucc] using hp j

private theorem ker_gpsA_snoc_le_ker_gpsA (s : Fin m → Eucl n) (t : Fin m → ℝ) (s' : Eucl n)
    (t' : ℝ) :
    LinearMap.ker (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVecLin ≤
      LinearMap.ker (gpsA s t).mulVecLin := by
  intro z hz; rw [LinearMap.mem_ker, mulVecLin_apply] at hz ⊢
  ext i; rw [← gpsA_snoc_mulVec_castSucc s t s' t' z i, hz, Pi.zero_apply, Pi.zero_apply]

private theorem ker_gpsA_snoc_eq_ker_gpsA {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hs : AffineIndependent ℝ s) {s' : Eucl n} {t' : ℝ}
    (hrank : (gpsA (Fin.snoc s s') (Fin.snoc t t')).rank = m) :
    LinearMap.ker (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVecLin =
      LinearMap.ker (gpsA s t).mulVecLin := by
  let L' := (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVecLin
  let L := (gpsA s t).mulVecLin
  have hrk' : Module.finrank ℝ (LinearMap.range L') = m := by simpa [L', Matrix.rank] using hrank
  have hrk : Module.finrank ℝ (LinearMap.range L) = m := by
    simpa [L, Matrix.rank] using rank_gpsA_eq_of_affineIndependent t hs
  have hsum' := LinearMap.finrank_range_add_finrank_ker L'
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  have hfin : Module.finrank ℝ (LinearMap.ker L') = Module.finrank ℝ (LinearMap.ker L) := by omega
  exact Submodule.eq_of_le_of_finrank_eq (ker_gpsA_snoc_le_ker_gpsA s t s' t') hfin

/-- If the row-appended matrix `gpsA (Fin.snoc s s') (Fin.snoc t t')` still has rank `m`, then
`s' ∈ satAffSubspace s` and `t' = ⟨gpsU s t, s'⟩ - gpsAlpha s t`. -/
theorem mem_satAffSubspace_and_eq_of_rank_gpsA_snoc {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) {s' : Eucl n} {t' : ℝ}
    (hrank : (gpsA (Fin.snoc s s') (Fin.snoc t t')).rank = m) :
    s' ∈ satAffSubspace s ∧ t' = inner ℝ (gpsU s t) s' - gpsAlpha s t := by
  have hker := ker_gpsA_snoc_eq_ker_gpsA hs hrank
  have hker0 : vecTriple 1 (gpsU s t) (2 * gpsAlpha s t) ∈
      LinearMap.ker (gpsA s t).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]; exact gpsA_mulVec_gpsU_gpsAlpha hm hs
  have h0 : vecTriple 1 (gpsU s t) (2 * gpsAlpha s t) ∈
      LinearMap.ker (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVecLin := hker ▸ hker0
  rw [LinearMap.mem_ker, mulVecLin_apply] at h0
  have hlast0 := congrFun h0 (Fin.last m)
  rw [gpsA_snoc_mulVec_vecTriple_last, mul_one, Pi.zero_apply] at hlast0
  have ht' : t' = inner ℝ (gpsU s t) s' - gpsAlpha s t := by rw [real_inner_comm]; linarith
  let w := gpsCanonicalOrthBasis hm hs
  refine ⟨(mem_satAffSubspace_iff_forall_inner_eq_gpsGamma w hm).mpr fun j ↦ ?_, ht'⟩
  have hkerj : vecTriple 0 (w j : Eucl n) (2 * gpsGamma s w hm j) ∈
      LinearMap.ker (gpsA s t).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext i
    rw [gpsA_mulVec_vecTriple, Pi.zero_apply, inner_sat_orth_eq_gpsGamma w hm i j]; ring
  have hj : vecTriple 0 (w j : Eucl n) (2 * gpsGamma s w hm j) ∈
      LinearMap.ker (gpsA (Fin.snoc s s') (Fin.snoc t t')).mulVecLin := hker ▸ hkerj
  rw [LinearMap.mem_ker, mulVecLin_apply] at hj
  have hlastj := congrFun hj (Fin.last m)
  rw [gpsA_snoc_mulVec_vecTriple_last, Pi.zero_apply] at hlastj
  linarith

/-- Orthonormal-basis form of `mem_satAffSubspace_and_eq_of_rank_gpsA_snoc`. -/
theorem inner_orth_and_eq_of_rank_gpsA_snoc {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) {s' : Eucl n} {t' : ℝ}
    (hrank : (gpsA (Fin.snoc s s') (Fin.snoc t t')).rank = m) :
    (∀ j : Fin k, inner ℝ s' (w j : Eucl n) = gpsGamma s w hm j) ∧
      t' = inner ℝ (gpsU s t) s' - gpsAlpha s t := by
  obtain ⟨hs', ht'⟩ := mem_satAffSubspace_and_eq_of_rank_gpsA_snoc hm hs hrank
  exact ⟨(mem_satAffSubspace_iff_forall_inner_eq_gpsGamma w hm).mp hs', ht'⟩

private theorem norm_sq_sum_orthonormalBasis_snoc {S : Submodule ℝ (Eucl n)}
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

/-- General algebraic expansion of `‖s' - x‖^2 - (t' - b)^2 - (‖y‖^2 + gpsG0 s t b)` for
`x = gpsV s t + b • gpsU s t + y` with `y ∈ (satDirSubspace s)ᗮ`. -/
private theorem satLocus_diff_identity {s : Fin m → Eucl n} (t : Fin m → ℝ)
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (s' : Eucl n) (t' b : ℝ)
    {y : Eucl n} (hy : y ∈ (satDirSubspace s)ᗮ) :
    ‖s' - (gpsV s t + b • gpsU s t + y)‖ ^ 2 - (t' - b) ^ 2 - (‖y‖ ^ 2 + gpsG0 s t b) =
      -2 * inner ℝ (s' - gpsV s t) y +
        2 * (t' - inner ℝ (gpsU s t) s' + gpsAlpha s t) * b +
        (‖s'‖ ^ 2 - 2 * inner ℝ (gpsV s t) s' + gpsBeta s t - t' ^ 2) := by
  have huy : inner ℝ (gpsU s t) y = 0 := inner_gpsU_eq_zero_of_mem_orthogonal hm hs hy
  have h1 : s' - (gpsV s t + b • gpsU s t + y) = (s' - gpsV s t - b • gpsU s t) - y := by abel
  have h2 : inner ℝ (s' - gpsV s t - b • gpsU s t) y = inner ℝ (s' - gpsV s t) y := by
    rw [inner_sub_left, real_inner_smul_left, huy, mul_zero, sub_zero]
  have h3 : ‖s' - gpsV s t - b • gpsU s t‖ ^ 2 =
      ‖s' - gpsV s t‖ ^ 2 - 2 * inner ℝ (s' - gpsV s t) (b • gpsU s t) +
        ‖b • gpsU s t‖ ^ 2 := norm_sub_sq_real _ _
  have h4 : inner ℝ (s' - gpsV s t) (b • gpsU s t) =
      b * (inner ℝ (gpsU s t) s' - inner ℝ (gpsU s t) (gpsV s t)) := by
    rw [real_inner_smul_right, inner_sub_left, real_inner_comm s', real_inner_comm (gpsV s t)]
  have h5 : ‖b • gpsU s t‖ ^ 2 = b ^ 2 * ‖gpsU s t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h6 : ‖s' - gpsV s t‖ ^ 2 = ‖s'‖ ^ 2 - 2 * inner ℝ (gpsV s t) s' + ‖gpsV s t‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm s']
  rw [h1, norm_sub_sq_real, h2, h3, h4, h5, h6, gpsG0_def]; ring

private theorem tildeH_eq_sub_sq_of_eq {s : Fin m → Eucl n} {t : Fin m → ℝ}
    {s' : Eucl n} {t' : ℝ} (ht' : t' = inner ℝ (gpsU s t) s' - gpsAlpha s t) :
    tildeH s t s' = ‖s'‖ ^ 2 - 2 * inner ℝ (gpsV s t) s' + gpsBeta s t - t' ^ 2 := by
  rw [tildeH_def, ht', inner_sub_left, real_inner_smul_left]
  ring

/-- Basis-free form of the key algebraic splitting for `‖s' - x‖^2 - (t' - b)^2`. -/
theorem norm_sub_sq_sub_sq_eq_orth_add_tildeH {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) {s' : Eucl n} {t' : ℝ}
    (hs' : s' ∈ satAffSubspace s) (ht' : t' = inner ℝ (gpsU s t) s' - gpsAlpha s t)
    (b : ℝ) {y : Eucl n} (hy : y ∈ (satDirSubspace s)ᗮ) :
    ‖s' - (gpsV s t + b • gpsU s t + y)‖ ^ 2 - (t' - b) ^ 2 =
      (‖y‖ ^ 2 + gpsG0 s t b) + tildeH s t s' := by
  have hdir : s' - gpsV s t ∈ satDirSubspace s := by
    rw [← satAffSubspace_direction]
    exact AffineSubspace.vsub_mem_direction hs' (gpsV_mem_satAffSubspace hm hs)
  have hy_orth : inner ℝ (s' - gpsV s t) y = 0 :=
    Submodule.inner_right_of_mem_orthogonal hdir hy
  have hdiff := satLocus_diff_identity t hm hs s' t' b hy
  rw [hy_orth, ht'] at hdiff
  rw [tildeH_eq_sub_sq_of_eq ht', ht']
  linarith [hdiff]

/-- Key algebraic splitting: for `s' ∈ satAffSubspace s`, `t' = ⟨gpsU s t, s'⟩ - gpsAlpha s t`,
and `x = gpsV s t + b • gpsU s t + ∑ j, y j • w j`,
`‖s' - x‖^2 - (t' - b)^2 = gpsG s t b y + tildeH s t s'`. -/
theorem norm_sub_sq_sub_sq_eq_gpsG_add_tildeH {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) {s' : Eucl n} {t' : ℝ}
    (hs' : s' ∈ satAffSubspace s) (ht' : t' = inner ℝ (gpsU s t) s' - gpsAlpha s t)
    (b : ℝ) (y : Fin k → ℝ) :
    ‖s' - (gpsV s t + b • gpsU s t + ∑ j : Fin k, y j • (w j : Eucl n))‖ ^ 2 - (t' - b) ^ 2 =
      gpsG s t b y + tildeH s t s' := by
  let yvec : Eucl n := ∑ j : Fin k, y j • (w j : Eucl n)
  have hy_mem : yvec ∈ (satDirSubspace s)ᗮ :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (y j) (w j).2
  have h := norm_sub_sq_sub_sq_eq_orth_add_tildeH hm hs hs' ht' b hy_mem
  have hnorm : ‖yvec‖ ^ 2 = ∑ j : Fin k, y j ^ 2 := norm_sq_sum_orthonormalBasis_snoc w y
  rw [h, hnorm, gpsG_def, gpsG0_def]
  ring

/-- For `s' ∈ satAffSubspace s` and `t' = ⟨gpsU s t, s'⟩ - gpsAlpha s t`,
`gpsSqSolSet (Fin.snoc s s') (Fin.snoc t t')` equals `gpsSqSolSet s t` if `tildeH s t s' = 0`, and
`∅` otherwise. -/
theorem gpsSqSolSet_snoc_eq_ite {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) {s' : Eucl n} {t' : ℝ}
    (hs' : s' ∈ satAffSubspace s) (ht' : t' = inner ℝ (gpsU s t) s' - gpsAlpha s t) :
    gpsSqSolSet (Fin.snoc s s') (Fin.snoc t t') =
      if tildeH s t s' = 0 then gpsSqSolSet s t else ∅ := by
  have hval : ∀ p ∈ gpsSqSolSet s t, ‖s' - p.2‖ ^ 2 - (t' - p.1) ^ 2 = tildeH s t s' := by
    intro p hp
    obtain ⟨y, hy_mem, hx, hg0⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp
    have hg0' : ‖y‖ ^ 2 + gpsG0 s t p.1 = 0 := by rw [gpsG0_def]; linarith [hg0]
    have hsplit := norm_sub_sq_sub_sq_eq_orth_add_tildeH hm hs hs' ht' p.1 hy_mem
    rwa [← hx, hg0', zero_add] at hsplit
  split_ifs with hh
  · rw [gpsSqSolSet_snoc]; ext p; simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
    exact fun hp ↦ sub_eq_zero.mp ((hval p hp).trans hh)
  · rw [Set.eq_empty_iff_forall_notMem]
    intro p hp; rw [gpsSqSolSet_snoc] at hp
    exact hh ((hval p hp.1).symm.trans (sub_eq_zero.mpr hp.2))

/-- Orthonormal-basis form of `gpsSqSolSet_snoc_eq_ite`. -/
theorem gpsSqSolSet_snoc_eq_ite_of_orthonormalBasis {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (w : OrthonormalBasis (Fin k) ℝ ↥(satDirSubspace s)ᗮ) (hm : 0 < m)
    (hs : AffineIndependent ℝ s) {s' : Eucl n} {t' : ℝ}
    (hs' : ∀ j : Fin k, inner ℝ s' (w j : Eucl n) = gpsGamma s w hm j)
    (ht' : t' = inner ℝ (gpsU s t) s' - gpsAlpha s t) :
    gpsSqSolSet (Fin.snoc s s') (Fin.snoc t t') =
      if tildeH s t s' = 0 then gpsSqSolSet s t else ∅ :=
  gpsSqSolSet_snoc_eq_ite hm hs
    ((mem_satAffSubspace_iff_forall_inner_eq_gpsGamma w hm).mpr hs') ht'

end EnlargedSystem

/-! ## Characterization of the locus and quadric of satellites -/

section LocusOfSatellites
variable {n m k : ℕ}

/-- Every original pair `(t i, s i)` belongs to `satLocusQuad s t`. -/
theorem sat_mem_satLocusQuad {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (i : Fin m) :
    (t i, s i) ∈ satLocusQuad s t := by
  rw [mem_satLocusQuad_iff]
  have hi_u := inner_sat_gpsU_sub_gpsAlpha (t := t) hm hs i
  have hi_v := two_inner_sat_gpsV_sub_gpsBeta (t := t) hm hs i
  have hu : inner ℝ (gpsU s t) (s i) = t i + gpsAlpha s t := by
    rw [real_inner_comm]; linarith
  have ht_eq : t i = inner ℝ (gpsU s t) (s i) - gpsAlpha s t := by linarith
  have hv : inner ℝ (gpsV s t) (s i) = (‖s i‖ ^ 2 - t i ^ 2 + gpsBeta s t) / 2 := by
    rw [real_inner_comm]; linarith
  refine ⟨sat_mem_satAffSubspace s i, ht_eq, ?_⟩
  rw [tildeH_def, inner_sub_left, real_inner_smul_left, hu, hv]
  ring

/-- The explicit quadric locus `satLocusQuad s t` is always contained in `satLocus s t`. -/
theorem satLocusQuad_subset_satLocus {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    satLocusQuad s t ⊆ satLocus s t := by
  rintro ⟨t', s'⟩ ⟨hs', ht', hh⟩ p hp
  dsimp only at hs' ht' hh ⊢
  have hsnoc : gpsSqSolSet (Fin.snoc s s') (Fin.snoc t t') = gpsSqSolSet s t := by
    simpa [hh] using gpsSqSolSet_snoc_eq_ite hm hs hs' ht'
  have hp_snoc : p ∈ gpsSqSolSet (Fin.snoc s s') (Fin.snoc t t') := hsnoc.symm ▸ hp
  rw [gpsSqSolSet_snoc] at hp_snoc
  exact hp_snoc.2

/-- Spatial projection inclusion `satQuadricPrime s t ⊆ satQuadric s t`. -/
theorem satQuadricPrime_subset_satQuadric {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) :
    satQuadricPrime s t ⊆ satQuadric s t :=
  fun _ ⟨t', ht'⟩ ↦ ⟨t', satLocusQuad_subset_satLocus hm hs ht'⟩

/-- Every original satellite position `s i` lies in `satQuadricPrime s t`. -/
theorem sat_mem_satQuadricPrime {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (i : Fin m) :
    s i ∈ satQuadricPrime s t :=
  ⟨t i, sat_mem_satLocusQuad hm hs i⟩

private theorem exists_gpsG0_lt_zero_of_nontrivial {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s)
    (hX : (gpsSqSolSet s t).Nontrivial) (hg0_ne : ∃ b : ℝ, gpsG0 s t b ≠ 0) :
    ∃ b₀ : ℝ, gpsG0 s t b₀ < 0 := by
  by_contra hnonneg
  push Not at hnonneg
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := hX
  obtain ⟨y₁, _, hx₁, hy₁⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp₁
  obtain ⟨y₂, _, hx₂, hy₂⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp₂
  have hy₁' : ‖y₁‖ ^ 2 + gpsG0 s t p₁.1 = 0 := by rw [gpsG0_def]; linarith [hy₁]
  have hy₂' : ‖y₂‖ ^ 2 + gpsG0 s t p₂.1 = 0 := by rw [gpsG0_def]; linarith [hy₂]
  have hy₁_zero : y₁ = 0 := norm_eq_zero.mp (by nlinarith [hnonneg p₁.1])
  have hy₂_zero : y₂ = 0 := norm_eq_zero.mp (by nlinarith [hnonneg p₂.1])
  have hg₁ : gpsG0 s t p₁.1 = 0 := by
    rw [hy₁_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hy₁'; exact hy₁'
  have hg₂ : gpsG0 s t p₂.1 = 0 := by
    rw [hy₂_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hy₂'; exact hy₂'
  have hb_ne : p₁.1 ≠ p₂.1 := fun hbeq ↦
    hp_ne (Prod.ext hbeq (by rw [hx₁, hx₂, hy₁_zero, hy₂_zero, hbeq]))
  set A := ‖gpsU s t‖ ^ 2 - 1
  set B := 2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t)
  set D := ‖gpsV s t‖ ^ 2 - gpsBeta s t
  have hg_fact : ∀ b : ℝ, gpsG0 s t b = A * (b - p₁.1) * (b - p₂.1) := by
    have h1 : A * p₁.1 ^ 2 + B * p₁.1 + D = 0 := by rw [gpsG0_def] at hg₁; linarith [hg₁]
    have h2 : A * p₂.1 ^ 2 + B * p₂.1 + D = 0 := by rw [gpsG0_def] at hg₂; linarith [hg₂]
    have hsub : (A * (p₁.1 + p₂.1) + B) * (p₁.1 - p₂.1) = 0 := by linarith
    have hB : B = -A * (p₁.1 + p₂.1) := by
      have hlin := (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hb_ne); linarith
    have hD : D = A * p₁.1 * p₂.1 := by rw [hB] at h1; linarith
    intro b
    have hg_def : gpsG0 s t b = A * b ^ 2 + B * b + D := by
      rw [gpsG0_def]; dsimp only [A, B, D]; ring
    rw [hg_def, hB, hD]; ring
  rcases lt_trichotomy A 0 with hA | hA0 | hA
  · let b₀ := max p₁.1 p₂.1 + 1
    have hlt : gpsG0 s t b₀ < 0 := by
      rw [hg_fact b₀]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hA (by linarith [le_max_left p₁.1 p₂.1]))
        (by linarith [le_max_right p₁.1 p₂.1])
    linarith [hnonneg b₀]
  · obtain ⟨b, hb⟩ := hg0_ne; apply hb; rw [hg_fact b, hA0, zero_mul, zero_mul]
  · let b₀ := (p₁.1 + p₂.1) / 2
    have hlt : gpsG0 s t b₀ < 0 := by
      rw [hg_fact b₀, show A * (b₀ - p₁.1) * (b₀ - p₂.1) = -A * ((p₁.1 - p₂.1) / 2) ^ 2 by
        dsimp [b₀]; ring]
      have hsq : 0 < ((p₁.1 - p₂.1) / 2) ^ 2 :=
        sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hb_ne) two_ne_zero)
      nlinarith
    linarith [hnonneg b₀]

private theorem eq_and_tildeH_zero_of_two_orth {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) {t' : ℝ} {s' : Eucl n}
    (hs'_aff : s' ∈ satAffSubspace s) {b₀ b₁ : ℝ} (hb_ne : b₀ ≠ b₁) {y₀ y₁ : Eucl n}
    (hy₀ : y₀ ∈ (satDirSubspace s)ᗮ) (hy₁ : y₁ ∈ (satDirSubspace s)ᗮ)
    (hL0 : ‖s' - (gpsV s t + b₀ • gpsU s t + y₀)‖ ^ 2 = (t' - b₀) ^ 2)
    (hL1 : ‖s' - (gpsV s t + b₁ • gpsU s t + y₁)‖ ^ 2 = (t' - b₁) ^ 2)
    (hR0 : ‖y₀‖ ^ 2 + gpsG0 s t b₀ = 0) (hR1 : ‖y₁‖ ^ 2 + gpsG0 s t b₁ = 0) :
    t' = inner ℝ (gpsU s t) s' - gpsAlpha s t ∧ tildeH s t s' = 0 := by
  have hdir : s' - gpsV s t ∈ satDirSubspace s := by
    rw [← satAffSubspace_direction]
    exact AffineSubspace.vsub_mem_direction hs'_aff (gpsV_mem_satAffSubspace hm hs)
  have hid0 := satLocus_diff_identity t hm hs s' t' b₀ hy₀
  have hid1 := satLocus_diff_identity t hm hs s' t' b₁ hy₁
  have hL0' : ‖s' - (gpsV s t + b₀ • gpsU s t + y₀)‖ ^ 2 - (t' - b₀) ^ 2 = 0 := sub_eq_zero.mpr hL0
  have hL1' : ‖s' - (gpsV s t + b₁ • gpsU s t + y₁)‖ ^ 2 - (t' - b₁) ^ 2 = 0 := sub_eq_zero.mpr hL1
  have ho0 : inner ℝ (s' - gpsV s t) y₀ = 0 := Submodule.inner_right_of_mem_orthogonal hdir hy₀
  have ho1 : inner ℝ (s' - gpsV s t) y₁ = 0 := Submodule.inner_right_of_mem_orthogonal hdir hy₁
  rw [hL0', hR0, sub_self, ho0] at hid0
  rw [hL1', hR1, sub_self, ho1] at hid1
  have hprod : 2 * (t' - inner ℝ (gpsU s t) s' + gpsAlpha s t) * (b₀ - b₁) = 0 := by linarith
  have ht'_eq : t' = inner ℝ (gpsU s t) s' - gpsAlpha s t := by
    have hfac := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hb_ne)
    linarith
  refine ⟨ht'_eq, ?_⟩
  rw [tildeH_eq_sub_sq_of_eq ht'_eq, ht'_eq]
  rw [ht'_eq] at hid0
  linarith [hid0]

/-- If `gpsSqSolSet s t` has at least two solutions, then `satLocus s t = satLocusQuad s t`. -/
theorem satLocus_eq_satLocusQuad_of_nontrivial {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nontrivial) :
    satLocus s t = satLocusQuad s t := by
  refine le_antisymm ?_ (satLocusQuad_subset_satLocus hm hs)
  rintro ⟨t', s'⟩ hmem
  rw [mem_satLocus_iff] at hmem
  rw [mem_satLocusQuad_iff]
  dsimp only at hmem ⊢
  by_cases hg0 : ∀ b : ℝ, gpsG0 s t b = 0
  · have hmem' : ∀ p ∈ gpsSqSolSet s t, ‖s' - p.2‖ ^ 2 - (t' - p.1) ^ 2 = 0 :=
      fun p hp ↦ sub_eq_zero.mpr (hmem p hp)
    have hs'_eq := (mem_dual_gpsSqSolSet_iff_of_forall_gpsG0_eq_zero hm hs hg0 t' s').mp hmem'
    have hu := norm_gpsU_eq_one_of_forall_gpsG0_eq_zero hg0
    have hα := inner_gpsU_gpsV_eq_gpsAlpha_of_forall_gpsG0_eq_zero hg0
    have hv_u : inner ℝ (gpsV s t) (gpsU s t) = gpsAlpha s t := by rw [real_inner_comm, hα]
    have hβ := norm_gpsV_sq_eq_gpsBeta_of_forall_gpsG0_eq_zero hg0
    have hs'_aff : s' ∈ satAffSubspace s := by
      have hdir : s' - gpsV s t ∈ (satAffSubspace s).direction := by
        rw [satAffSubspace_direction, hs'_eq, add_sub_cancel_left]
        exact (satDirSubspace s).smul_mem t' (gpsU_mem_satDirSubspace hm hs)
      simpa only [vadd_eq_add, sub_add_cancel] using
        AffineSubspace.vadd_mem_of_mem_direction hdir (gpsV_mem_satAffSubspace (t := t) hm hs)
    have ht'_eq : t' = inner ℝ (gpsU s t) s' - gpsAlpha s t := by
      rw [hs'_eq, inner_add_right, real_inner_smul_right, hα, real_inner_self_eq_norm_sq, hu]; ring
    have hh : tildeH s t s' = 0 := by
      rw [tildeH_def, hs'_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, hv_u, hβ, hu, inner_add_right, real_inner_smul_right, hα,
        real_inner_self_eq_norm_sq, hu, inner_sub_left, real_inner_smul_left, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hα, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hv_u, hβ]
      ring
    exact ⟨hs'_aff, ht'_eq, hh⟩
  · push Not at hg0
    by_cases horth : (satDirSubspace s)ᗮ = ⊥
    · have hs'_aff : s' ∈ satAffSubspace s := by
        have htop : satDirSubspace s = ⊤ := by
          rw [← Submodule.orthogonal_orthogonal (satDirSubspace s), horth,
            Submodule.bot_orthogonal_eq_top]
        rw [mem_satAffSubspace_iff_sub_mem ⟨0, hm⟩, htop]; exact Submodule.mem_top
      obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := hX
      obtain ⟨y₁, hy₁, hx₁, hg₁⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp₁
      obtain ⟨y₂, hy₂, hx₂, hg₂⟩ := (mem_gpsSqSolSet_iff_orth hm hs).mp hp₂
      have hy₁_z : y₁ = 0 := by rwa [horth, Submodule.mem_bot] at hy₁
      have hy₂_z : y₂ = 0 := by rwa [horth, Submodule.mem_bot] at hy₂
      have hb_ne : p₁.1 ≠ p₂.1 := fun hbeq ↦
        hp_ne (Prod.ext hbeq (by rw [hx₁, hx₂, hy₁_z, hy₂_z, hbeq]))
      have hL1 : ‖s' - (gpsV s t + p₁.1 • gpsU s t + y₁)‖ ^ 2 = (t' - p₁.1) ^ 2 := by
        rw [← hx₁]; exact hmem p₁ hp₁
      have hL2 : ‖s' - (gpsV s t + p₂.1 • gpsU s t + y₂)‖ ^ 2 = (t' - p₂.1) ^ 2 := by
        rw [← hx₂]; exact hmem p₂ hp₂
      have hR1 : ‖y₁‖ ^ 2 + gpsG0 s t p₁.1 = 0 := by rw [gpsG0_def]; linarith [hg₁]
      have hR2 : ‖y₂‖ ^ 2 + gpsG0 s t p₂.1 = 0 := by rw [gpsG0_def]; linarith [hg₂]
      obtain ⟨ht'_eq, hh⟩ :=
        eq_and_tildeH_zero_of_two_orth hm hs hs'_aff hb_ne hy₁ hy₂ hL1 hL2 hR1 hR2
      exact ⟨hs'_aff, ht'_eq, hh⟩
    · obtain ⟨b₀, hb₀⟩ := exists_gpsG0_lt_zero_of_nontrivial hm hs hX hg0
      have hnorm_sq : ∀ {c : ℝ} {u : Eucl n}, 0 ≤ c → ‖u‖ = 1 →
          ‖Real.sqrt c • u‖ ^ 2 = c := fun hc hu ↦ by
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc]
      have mem_of_orth_unit : ∀ {b : ℝ} {u : Eucl n}, gpsG0 s t b < 0 →
          u ∈ (satDirSubspace s)ᗮ → ‖u‖ = 1 → ∀ {ε : ℝ}, ε ^ 2 = 1 →
            (b, gpsV s t + b • gpsU s t + (ε * Real.sqrt (-gpsG0 s t b)) • u) ∈
              gpsSqSolSet s t := by
        intro b u hb hu_mem hu_norm ε hε
        rw [mem_gpsSqSolSet_iff_orth hm hs]
        refine ⟨(ε * Real.sqrt (-gpsG0 s t b)) • u, (satDirSubspace s)ᗮ.smul_mem _ hu_mem, rfl, ?_⟩
        rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, hε, one_mul,
          Real.sq_sqrt (by linarith), gpsG0_def]
        ring
      have hs'_orth : ∀ z ∈ (satDirSubspace s)ᗮ, inner ℝ (s' - gpsV s t) z = 0 := by
        intro z hz
        by_cases hz0 : z = 0
        · rw [hz0, inner_zero_right]
        · let u : Eucl n := ‖z‖⁻¹ • z
          have hu_mem : u ∈ (satDirSubspace s)ᗮ := (satDirSubspace s)ᗮ.smul_mem _ hz
          have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hz0
          let r : ℝ := Real.sqrt (-gpsG0 s t b₀)
          let y : Eucl n := r • u
          have hy_mem : y ∈ (satDirSubspace s)ᗮ := (satDirSubspace s)ᗮ.smul_mem r hu_mem
          have hy_neg_mem : (-y) ∈ (satDirSubspace s)ᗮ := (satDirSubspace s)ᗮ.neg_mem hy_mem
          have hp_pos : (b₀, gpsV s t + b₀ • gpsU s t + y) ∈ gpsSqSolSet s t := by
            simpa [y, r, one_mul] using mem_of_orth_unit hb₀ hu_mem hu_norm (ε := 1) (one_pow 2)
          have hp_neg : (b₀, gpsV s t + b₀ • gpsU s t + (-y)) ∈ gpsSqSolSet s t := by
            simpa [y, r, neg_one_mul, neg_smul] using
              mem_of_orth_unit hb₀ hu_mem hu_norm (ε := -1) (by norm_num)
          have hid_pos := satLocus_diff_identity t hm hs s' t' b₀ hy_mem
          have hid_neg := satLocus_diff_identity t hm hs s' t' b₀ hy_neg_mem
          have hmem_pos := hmem (b₀, gpsV s t + b₀ • gpsU s t + y) hp_pos
          have hmem_neg := hmem (b₀, gpsV s t + b₀ • gpsU s t + (-y)) hp_neg
          dsimp only at hmem_pos hmem_neg
          have hsq : ‖y‖ ^ 2 + gpsG0 s t b₀ = 0 := by
            dsimp [y, r]; rw [hnorm_sq (by linarith) hu_norm]; ring
          have hsq' : ‖-y‖ ^ 2 + gpsG0 s t b₀ = 0 := by rw [norm_neg]; exact hsq
          rw [sub_eq_zero.mpr hmem_pos, hsq, sub_self] at hid_pos
          rw [sub_eq_zero.mpr hmem_neg, hsq', sub_self, inner_neg_right] at hid_neg
          have hiy : inner ℝ (s' - gpsV s t) y = 0 := by linarith
          have hiu : inner ℝ (s' - gpsV s t) u = 0 := by
            dsimp [y] at hiy; rw [real_inner_smul_right] at hiy
            exact (mul_eq_zero.mp hiy).resolve_left (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))
          dsimp [u] at hiu; rw [real_inner_smul_right] at hiu
          exact (mul_eq_zero.mp hiu).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hz0))
      have hs'_aff : s' ∈ satAffSubspace s := by
        have hdir : s' - gpsV s t ∈ satDirSubspace s := by
          rw [← Submodule.orthogonal_orthogonal (satDirSubspace s)]
          exact fun z hz ↦ by rw [real_inner_comm]; exact hs'_orth z hz
        rw [← satAffSubspace_direction] at hdir
        simpa only [vadd_eq_add, sub_add_cancel] using
          AffineSubspace.vadd_mem_of_mem_direction hdir (gpsV_mem_satAffSubspace (t := t) hm hs)
      obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ : ∃ z₀ ∈ (satDirSubspace s)ᗮ, z₀ ≠ 0 := by
        by_contra hnone; push Not at hnone; exact horth (eq_bot_iff.mpr fun z hz ↦ hnone z hz)
      let u₀ : Eucl n := ‖z₀‖⁻¹ • z₀
      have hu₀_mem : u₀ ∈ (satDirSubspace s)ᗮ := (satDirSubspace s)ᗮ.smul_mem _ hz₀_mem
      have hu₀_norm : ‖u₀‖ = 1 := norm_smul_inv_norm hz₀_ne
      have hcont : Continuous (gpsG0 s t) := by
        change Continuous fun b : ℝ ↦
          (‖gpsU s t‖ ^ 2 - 1) * b ^ 2 +
            2 * (inner ℝ (gpsU s t) (gpsV s t) - gpsAlpha s t) * b +
            ‖gpsV s t‖ ^ 2 - gpsBeta s t
        fun_prop
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hcont.continuousAt.eventually_lt continuous_const.continuousAt hb₀)
      let b₁ := b₀ + δ / 2
      have hb₁_ne : b₀ ≠ b₁ := by dsimp [b₁]; linarith
      have hb₁_lt : gpsG0 s t b₁ < 0 := hδ (by
        rw [Real.dist_eq, show b₁ - b₀ = δ / 2 by dsimp [b₁]; ring, abs_of_pos (half_pos hδ_pos)]
        linarith)
      let y₀ := Real.sqrt (-gpsG0 s t b₀) • u₀
      let y₁ := Real.sqrt (-gpsG0 s t b₁) • u₀
      have hp₀ : (b₀, gpsV s t + b₀ • gpsU s t + y₀) ∈ gpsSqSolSet s t := by
        simpa [y₀, one_mul] using mem_of_orth_unit hb₀ hu₀_mem hu₀_norm (ε := 1) (one_pow 2)
      have hp₁ : (b₁, gpsV s t + b₁ • gpsU s t + y₁) ∈ gpsSqSolSet s t := by
        simpa [y₁, one_mul] using mem_of_orth_unit hb₁_lt hu₀_mem hu₀_norm (ε := 1) (one_pow 2)
      have hmem0 := hmem (b₀, gpsV s t + b₀ • gpsU s t + y₀) hp₀
      have hmem1 := hmem (b₁, gpsV s t + b₁ • gpsU s t + y₁) hp₁
      dsimp only at hmem0 hmem1
      have hR0 : ‖y₀‖ ^ 2 + gpsG0 s t b₀ = 0 := by
        dsimp [y₀]; rw [hnorm_sq (by linarith) hu₀_norm]; ring
      have hR1 : ‖y₁‖ ^ 2 + gpsG0 s t b₁ = 0 := by
        dsimp [y₁]; rw [hnorm_sq (by linarith) hu₀_norm]; ring
      obtain ⟨ht'_eq, hh⟩ := eq_and_tildeH_zero_of_two_orth hm hs hs'_aff hb₁_ne
        ((satDirSubspace s)ᗮ.smul_mem _ hu₀_mem) ((satDirSubspace s)ᗮ.smul_mem _ hu₀_mem)
        hmem0 hmem1 hR0 hR1
      exact ⟨hs'_aff, ht'_eq, hh⟩

/-- `encard` formulation: if `1 < (gpsSqSolSet s t).encard`, then
`satLocus s t = satLocusQuad s t`. -/
theorem satLocus_eq_satLocusQuad_of_one_lt_encard {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hX : 1 < (gpsSqSolSet s t).encard) :
    satLocus s t = satLocusQuad s t :=
  satLocus_eq_satLocusQuad_of_nontrivial hm hs (Set.one_lt_encard_iff_nontrivial.mp hX)

/-- When `gpsSqSolSet s t` is nontrivial,
`satQuadric s t = {s' ∈ satAffSubspace s | tildeH s t s' = 0}`. -/
theorem satQuadric_eq_of_nontrivial {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nontrivial) :
    satQuadric s t = {s' ∈ satAffSubspace s | tildeH s t s' = 0} := by
  rw [← satQuadricPrime_eq]
  ext s'
  simp only [mem_satQuadric_iff, mem_satQuadricPrime_iff,
    satLocus_eq_satLocusQuad_of_nontrivial hm hs hX]

/-- `satQuadric s t = satQuadricPrime s t` whenever `gpsSqSolSet s t` is nontrivial. -/
theorem satQuadric_eq_satQuadricPrime_of_nontrivial {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hX : (gpsSqSolSet s t).Nontrivial) :
    satQuadric s t = satQuadricPrime s t := by
  rw [satQuadric_eq_of_nontrivial hm hs hX, satQuadricPrime_eq]

/-- In the idiosyncratic collinear case (`∀ b, gpsG0 s t b = 0`), `satLocus s t` is the line
`{(t', gpsV s t + t' • gpsU s t)}`. -/
theorem satLocus_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0) :
    satLocus s t = {q : ℝ × Eucl n | q.2 = gpsV s t + q.1 • gpsU s t} := by
  ext ⟨t', s'⟩
  rw [mem_satLocus_iff]
  change (∀ p ∈ gpsSqSolSet s t, ‖s' - p.2‖ ^ 2 = (t' - p.1) ^ 2) ↔
    s' = gpsV s t + t' • gpsU s t
  rw [← mem_dual_gpsSqSolSet_iff_of_forall_gpsG0_eq_zero hm hs hg t' s']
  exact forall₂_congr fun _ _ ↦ sub_eq_zero.symm

/-- In the idiosyncratic collinear case (`∀ b, gpsG0 s t b = 0`), `satQuadric s t` coincides with
`solQuadric s t` and equals the affine line `gpsV s t +ᵥ span {gpsU s t}`. -/
theorem satQuadric_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0) :
    satQuadric s t =
      (AffineSubspace.mk' (gpsV s t) (Submodule.span ℝ {gpsU s t}) : Set (Eucl n)) := by
  rw [← solQuadric_eq_mk'_span_gpsU_of_forall_gpsG0_eq_zero hm hs hg,
    solQuadric_of_forall_gpsG0_eq_zero hm hs hg]
  ext s'
  simp [mem_satQuadric_iff, satLocus_of_forall_gpsG0_eq_zero hm hs hg]

/-- `satQuadric s t = solQuadric s t` in the collinear degenerate case `∀ b, gpsG0 s t b = 0`. -/
theorem satQuadric_eq_solQuadric_of_forall_gpsG0_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hg : ∀ b : ℝ, gpsG0 s t b = 0) :
    satQuadric s t = solQuadric s t := by
  rw [satQuadric_of_forall_gpsG0_eq_zero hm hs hg,
    solQuadric_eq_mk'_span_gpsU_of_forall_gpsG0_eq_zero hm hs hg]

end LocusOfSatellites

/-! ## Equal pseudoranges (`gpsU s t = 0`) -/

section ExampleSphere
variable {n m : ℕ}

/-- When `gpsU s t = 0`, `tildeH s t s'` simplifies to `‖s' - gpsV s t‖^2 - eqTimeRadiusSq s t`. -/
theorem tildeH_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hu : gpsU s t = 0) (s' : Eucl n) :
    tildeH s t s' = ‖s' - gpsV s t‖ ^ 2 - eqTimeRadiusSq s t := by
  rw [tildeH_def, eqTimeRadiusSq_def, hu, inner_zero_left, smul_zero, zero_sub, inner_neg_left,
    norm_sub_sq_real, real_inner_comm s' (gpsV s t)]
  ring

/-- When `gpsU s t = 0`, `tildeH s t s' = 0` iff `‖s' - gpsV s t‖ = eqTimeRadius s t`. -/
theorem tildeH_eq_zero_iff_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) (s' : Eucl n) :
    tildeH s t s' = 0 ↔ ‖s' - gpsV s t‖ = eqTimeRadius s t := by
  rw [tildeH_of_gpsU_eq_zero hu, sub_eq_zero, ← eqTimeRadius_sq_of_gpsU_eq_zero hm hs hu,
    sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (by rw [eqTimeRadius_def]; exact Real.sqrt_nonneg _)]

/-- When `gpsU s t = 0` and `1 < m`, `gpsSqSolSet s t` has at least two distinct solutions
`(-α ± r, v)`. -/
theorem gpsSqSolSet_nontrivial_of_gpsU_eq_zero_of_one_lt {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm1 : 1 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    (gpsSqSolSet s t).Nontrivial := by
  have hm : 0 < m := by omega
  have hr : 0 < eqTimeRadius s t := (eqTimeRadius_pos_iff hm hs hu).mpr hm1
  have h1 : (-gpsAlpha s t + eqTimeRadius s t, gpsV s t) ∈ gpsSqSolSet s t := by
    rw [gpsSqSolSet_orth_of_gpsU_eq_zero hm hs hu]
    exact ⟨0, Submodule.zero_mem _, by simp, Or.inl (by simp [eqTimeRadius_def])⟩
  have h2 : (-gpsAlpha s t - eqTimeRadius s t, gpsV s t) ∈ gpsSqSolSet s t := by
    rw [gpsSqSolSet_orth_of_gpsU_eq_zero hm hs hu]
    exact ⟨0, Submodule.zero_mem _, by simp, Or.inr (by simp [eqTimeRadius_def])⟩
  refine ⟨_, h1, _, h2, fun h ↦ ?_⟩
  linarith [congrArg Prod.fst h]

/-- When `gpsU s t = 0` and `0 < n ∨ 1 < m`, `gpsSqSolSet s t` is nontrivial. -/
theorem gpsSqSolSet_nontrivial_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) (hnm : 0 < n ∨ 1 < m) :
    (gpsSqSolSet s t).Nontrivial := by
  rcases hnm with hn | hm1
  · by_cases hm1 : 1 < m
    · exact gpsSqSolSet_nontrivial_of_gpsU_eq_zero_of_one_lt hm1 hs hu
    · have hm_eq : m = 1 := by omega
      have hdim : 0 < Module.finrank ℝ ↥(satDirSubspace s)ᗮ := by
        rw [finrank_satDirSubspace_orthogonal hm hs, hm_eq]; omega
      obtain ⟨y, hy_mem, hy_ne⟩ : ∃ y ∈ (satDirSubspace s)ᗮ, y ≠ 0 := by
        by_contra hnone; push Not at hnone
        have hbot : (satDirSubspace s)ᗮ = ⊥ := eq_bot_iff.mpr fun z hz ↦ hnone z hz
        rw [hbot, finrank_bot] at hdim; exact lt_irrefl 0 hdim
      have h1 : (-gpsAlpha s t - Real.sqrt (eqTimeRadiusSq s t), gpsV s t) ∈
          gpsSqSolSet s t := by
        rw [gpsSqSolSet_orth_of_gpsU_eq_zero hm hs hu]
        exact ⟨0, Submodule.zero_mem _, by simp, Or.inr (by simp)⟩
      have h2 : (-gpsAlpha s t - Real.sqrt (eqTimeRadiusSq s t + ‖y‖ ^ 2), gpsV s t + y) ∈
          gpsSqSolSet s t := by
        rw [gpsSqSolSet_orth_of_gpsU_eq_zero hm hs hu]
        exact ⟨y, hy_mem, rfl, Or.inr rfl⟩
      refine ⟨_, h1, _, h2, fun h ↦ hy_ne ?_⟩
      have hsnd : gpsV s t = gpsV s t + y := congrArg Prod.snd h
      simpa using hsnd.symm
  · exact gpsSqSolSet_nontrivial_of_gpsU_eq_zero_of_one_lt hm1 hs hu

/-- Under the standing assumption `0 < n` (as well as `0 < m`), equal pseudoranges `gpsU s t = 0`
always yield a nontrivial `gpsSqSolSet s t`. -/
theorem gpsSqSolSet_nontrivial_of_gpsU_eq_zero_of_dim_pos {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hn : 0 < n) (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    (gpsSqSolSet s t).Nontrivial :=
  gpsSqSolSet_nontrivial_of_gpsU_eq_zero hm hs hu (Or.inl hn)

/-- When `gpsU s t = 0`, `satLocus s t` consists of all pairs `(-α, s')` with
`s' ∈ satAffSubspace s` and `‖s' - gpsV s t‖ = eqTimeRadius s t`. -/
theorem satLocus_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    satLocus s t =
      {q : ℝ × Eucl n | q.1 = -gpsAlpha s t ∧ q.2 ∈ satAffSubspace s ∧
        ‖q.2 - gpsV s t‖ = eqTimeRadius s t} := by
  by_cases hnm : 0 < n ∨ 1 < m
  · rw [satLocus_eq_satLocusQuad_of_nontrivial hm hs
      (gpsSqSolSet_nontrivial_of_gpsU_eq_zero hm hs hu hnm)]
    ext ⟨t', s'⟩
    simp only [mem_satLocusQuad_iff, Set.mem_ofPred_eq, hu, inner_zero_left, zero_sub,
      tildeH_eq_zero_iff_of_gpsU_eq_zero hm hs hu]
    tauto
  · have hn0 : n = 0 := by omega
    have hm_le := card_le_add_one_of_affineIndependent hs
    have hm1 : m = 1 := by omega
    subst hn0
    have hr0 : eqTimeRadius s t = 0 := (eqTimeRadius_eq_zero_iff hm hs hu).mpr hm1
    have hsq0 : eqTimeRadiusSq s t = 0 := by
      rw [← eqTimeRadius_sq_of_gpsU_eq_zero hm hs hu, hr0, zero_pow two_ne_zero]
    have hs_eq : gpsSqSolSet s t = {(-gpsAlpha s t, (0 : Eucl 0))} := by
      ext ⟨b, x⟩
      rw [gpsSqSolSet_orth_of_gpsU_eq_zero hm hs hu]
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      have hx0 : x = 0 := Subsingleton.elim x 0
      have hv0 : gpsV s t = 0 := Subsingleton.elim _ 0
      constructor
      · rintro ⟨y, _, _, hb | hb⟩ <;>
          [have hy0 : y = 0 := Subsingleton.elim y 0;
            have hy0 : y = 0 := Subsingleton.elim y 0] <;>
          · rw [hy0, norm_zero, zero_pow two_ne_zero, add_zero, hsq0, Real.sqrt_zero] at hb
            exact ⟨by linarith, hx0⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨0, Submodule.zero_mem _, by rw [hv0, add_zero], Or.inl ?_⟩
        rw [norm_zero, zero_pow two_ne_zero, add_zero, hsq0, Real.sqrt_zero, add_zero]
    rw [satLocus_of_eq_singleton hs_eq]
    ext ⟨t', s'⟩
    have hs'0 : s' = 0 := Subsingleton.elim s' 0
    have hv0 : gpsV s t = 0 := Subsingleton.elim _ 0
    have hs'_aff : (0 : Eucl 0) ∈ satAffSubspace s := by
      rw [Subsingleton.elim (0 : Eucl 0) (s ⟨0, hm⟩)]; exact sat_mem_satAffSubspace s ⟨0, hm⟩
    simp only [Set.mem_ofPred_eq, hs'0, hv0, sub_zero, norm_zero, add_zero, hr0, or_self,
      hs'_aff, and_true]

/-- When `gpsU s t = 0`, `satQuadric s t` is the sphere inside `satAffSubspace s` with center
`gpsV s t` and radius `eqTimeRadius s t`. -/
theorem satQuadric_of_gpsU_eq_zero {s : Fin m → Eucl n} {t : Fin m → ℝ}
    (hm : 0 < m) (hs : AffineIndependent ℝ s) (hu : gpsU s t = 0) :
    satQuadric s t = {s' ∈ satAffSubspace s | ‖s' - gpsV s t‖ = eqTimeRadius s t} := by
  ext s'
  rw [mem_satQuadric_iff, satLocus_of_gpsU_eq_zero hm hs hu]
  simp only [Set.mem_ofPred_eq, exists_eq_left]

end ExampleSphere

/-! ## Strict inclusion `satLocusQuad ⊂ satLocus` when `|X| = 1` -/

section ExampleCone

/-- Satellite positions for the three-satellite double-cone sharpness witness:
`s₀ = (1, 0, 0)`, `s₁ = (2, 0, 0)`, `s₂ = (0, 1, 0)`. -/
@[expose] def exConeS : Fin 3 → Eucl 3 :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![2, 0, 0], WithLp.toLp 2 ![0, 1, 0]]

/-- Pseudoranges for the three-satellite double-cone sharpness witness: `t = (1, 2, 1)`. -/
@[expose] def exConeT : Fin 3 → ℝ := ![1, 2, 1]

@[simp] theorem exConeS_zero : exConeS 0 = WithLp.toLp 2 ![1, 0, 0] := rfl
@[simp] theorem exConeS_one : exConeS 1 = WithLp.toLp 2 ![2, 0, 0] := rfl
@[simp] theorem exConeS_two : exConeS 2 = WithLp.toLp 2 ![0, 1, 0] := rfl
@[simp] theorem exConeT_zero : exConeT 0 = 1 := rfl
@[simp] theorem exConeT_one : exConeT 1 = 2 := rfl
@[simp] theorem exConeT_two : exConeT 2 = 1 := rfl

theorem affineIndependent_exConeS : AffineIndependent ℝ exConeS := by
  rw [affineIndependent_iff]
  intro S w hwsum hwcomb i hi
  let w' : Fin 3 → ℝ := fun k ↦ if k ∈ S then w k else 0
  have hsum : ∑ k : Fin 3, w' k = 0 := by
    simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hwsum
  have hcomb : ∑ k : Fin 3, w' k • exConeS k = 0 := by
    simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hwcomb
  rw [Fin.sum_univ_three] at hsum hcomb
  have hc0 : w' 0 + 2 * w' 1 = 0 := by
    have h := congrArg (fun x : Eucl 3 ↦ x 0) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exConeS_zero, exConeS_one,
      exConeS_two, Matrix.cons_val_zero, mul_one, mul_zero, add_zero, PiLp.zero_apply] at h
    linarith
  have hc1 : w' 2 = 0 := by
    have h := congrArg (fun x : Eucl 3 ↦ x 1) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exConeS_zero, exConeS_one,
      exConeS_two, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero, zero_add,
      mul_one, PiLp.zero_apply] at h
    exact h
  have hw0 : w' 0 = 0 := by linarith
  have hw1 : w' 1 = 0 := by linarith
  have hmem : ∀ k ∈ S, w' k = w k := fun k hk ↦ by simp [w', hk]
  rw [← hmem i hi]
  fin_cases i
  · exact hw0
  · exact hw1
  · exact hc1

theorem mem_satDirSubspace_exConeS_iff {x : Eucl 3} :
    x ∈ satDirSubspace exConeS ↔ x 2 = 0 := by
  rw [satDirSubspace_eq_span_sub exConeS (by decide : 0 < 3)]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      fin_cases i <;> simp
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul a _ _ h1 => simp [h1]
  · intro hx2
    have hdecomp : x = (x 0 + x 1) • (exConeS 1 - exConeS 0) +
        x 1 • (exConeS 2 - exConeS 0) := by
      ext j
      fin_cases j
      · simp; ring
      · simp
      · simp [hx2]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

theorem mem_satAffSubspace_exConeS_iff {x : Eucl 3} :
    x ∈ satAffSubspace exConeS ↔ x 2 = 0 := by
  rw [mem_satAffSubspace_iff_sub_mem (0 : Fin 3), mem_satDirSubspace_exConeS_iff]
  simp

private theorem exCone_gpsB :
    (gpsB exConeS).mulVec (vecPair 0 0) = fun i ↦ ‖exConeS i‖ ^ 2 - exConeT i ^ 2 := by
  ext i
  rw [gpsB_mulVec_vecPair, inner_zero_right, mul_zero, sub_zero]
  fin_cases i <;> simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]

private theorem exCone_gpsA :
    (gpsA exConeS exConeT).mulVec (vecTriple 1 (WithLp.toLp 2 ![1, 1, 0]) (2 * 0)) = 0 := by
  ext i
  rw [gpsA_mulVec_vecTriple, mul_one, mul_zero, sub_zero]
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three]

theorem gpsV_exCone : gpsV exConeS exConeT = 0 :=
  (gpsV_eq_of_spec (by decide : 0 < 3) affineIndependent_exConeS exCone_gpsB
    (mem_satAffSubspace_exConeS_iff.mpr rfl)).symm

theorem gpsBeta_exCone : gpsBeta exConeS exConeT = 0 :=
  (gpsBeta_eq_of_spec (by decide : 0 < 3) affineIndependent_exConeS exCone_gpsB
    (mem_satAffSubspace_exConeS_iff.mpr rfl)).symm

theorem gpsU_exCone : gpsU exConeS exConeT = WithLp.toLp 2 ![1, 1, 0] :=
  (gpsU_eq_of_spec (by decide : 0 < 3) affineIndependent_exConeS exCone_gpsA
    (mem_satDirSubspace_exConeS_iff.mpr rfl)).symm

theorem gpsAlpha_exCone : gpsAlpha exConeS exConeT = 0 :=
  (gpsAlpha_eq_of_spec (by decide : 0 < 3) affineIndependent_exConeS exCone_gpsA
    (mem_satDirSubspace_exConeS_iff.mpr rfl)).symm

/-- In the three-satellite double-cone counterexample, `gpsSqSolSet exConeS exConeT = {(0, 0)}`. -/
theorem gpsSqSolSet_exCone : gpsSqSolSet exConeS exConeT = {(0, (0 : Eucl 3))} := by
  ext ⟨b, x⟩
  simp only [mem_gpsSqSolSet_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [exConeS_zero, exConeS_one, exConeS_two, exConeT_zero, exConeT_one, exConeT_two,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs] at h0 h1 h2
    have hbx : x 0 = b := by linarith
    have hx12 : x 1 ^ 2 + x 2 ^ 2 = 0 := by rw [hbx] at h0; linarith
    have hx1 : x 1 = 0 := by nlinarith
    have hx2 : x 2 = 0 := by nlinarith
    have hb0 : b = 0 := by rw [hbx, hx1, hx2] at h2; linarith
    have hx0 : x 0 = 0 := by rw [hbx, hb0]
    refine ⟨hb0, ?_⟩
    ext j; fin_cases j <;> simp [hx0, hx1, hx2]
  · rintro ⟨rfl, rfl⟩ i; fin_cases i <;> simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]

theorem gpsSqSolSet_exCone_nonempty : (gpsSqSolSet exConeS exConeT).Nonempty := by
  rw [gpsSqSolSet_exCone]; exact Set.singleton_nonempty _

theorem gpsSqSolSet_exCone_not_nontrivial : ¬ (gpsSqSolSet exConeS exConeT).Nontrivial := by
  rw [gpsSqSolSet_exCone]; exact Set.not_nontrivial_singleton

/-- In the three-satellite double-cone counterexample, `satLocus exConeS exConeT` is the double
cone `t = ± ‖s‖`. -/
theorem satLocus_exCone :
    satLocus exConeS exConeT = {q : ℝ × Eucl 3 | q.1 = ‖q.2‖ ∨ q.1 = -‖q.2‖} := by
  simpa using satLocus_of_eq_singleton gpsSqSolSet_exCone

/-- Explicit formula for `tildeH exConeS exConeT`. -/
theorem tildeH_exCone (s' : Eucl 3) :
    tildeH exConeS exConeT s' = s' 2 ^ 2 - 2 * s' 0 * s' 1 := by
  rw [tildeH_def, gpsU_exCone, gpsAlpha_exCone, gpsV_exCone, gpsBeta_exCone]
  simp only [zero_smul, sub_zero, inner_zero_left, mul_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Explicit characterization of `satLocusQuad exConeS exConeT`. -/
theorem satLocusQuad_exCone :
    satLocusQuad exConeS exConeT =
      {q : ℝ × Eucl 3 | q.1 = q.2 0 + q.2 1 ∧ q.2 2 = 0 ∧ q.2 0 * q.2 1 = 0} := by
  ext ⟨t', s'⟩
  simp only [mem_satLocusQuad_iff, mem_satAffSubspace_exConeS_iff, tildeH_exCone, gpsU_exCone,
    gpsAlpha_exCone, Set.mem_ofPred_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨hs2, ht', hh⟩; rw [hs2, zero_pow two_ne_zero, zero_sub] at hh
    exact ⟨by linarith, hs2, by linarith⟩
  · rintro ⟨ht', hs2, hmul⟩; refine ⟨hs2, by linarith, ?_⟩
    rw [hs2, zero_pow two_ne_zero, zero_sub, mul_assoc]
    change -(2 * (s' 0 * s' 1)) = 0; rw [hmul, mul_zero, neg_zero]

/-- Strict inclusion `satLocusQuad exConeS exConeT ⊂ satLocus exConeS exConeT`, showing that
the two loci can fail to coincide when `(gpsSqSolSet s t).Nontrivial` is weakened to
`.Nonempty`. -/
theorem satLocusQuad_exCone_ssubset_satLocus :
    satLocusQuad exConeS exConeT ⊂ satLocus exConeS exConeT := by
  refine ssubset_iff_subset_ne.mpr ⟨satLocusQuad_subset_satLocus (by decide : 0 < 3)
    affineIndependent_exConeS, fun heq ↦ ?_⟩
  let q : ℝ × Eucl 3 := (1, WithLp.toLp 2 ![0, 0, 1])
  have hmem_loc : q ∈ satLocus exConeS exConeT := by
    rw [satLocus_exCone]; left
    have hnorm : ‖(WithLp.toLp 2 ![0, 0, 1] : Eucl 3)‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_three]
    exact hnorm.symm
  have hmem_quad : q ∈ satLocusQuad exConeS exConeT := heq ▸ hmem_loc
  rw [satLocusQuad_exCone] at hmem_quad
  have h0 : (WithLp.toLp 2 ![0, 0, 1] : Eucl 3) 2 = 0 := hmem_quad.2.1
  simp at h0

end ExampleCone

end

end Papers.arxiv_2605_28436
