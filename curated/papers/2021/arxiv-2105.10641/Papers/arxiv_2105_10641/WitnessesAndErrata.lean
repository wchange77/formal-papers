module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Themistoklis
   Charalambous, Miadreza Shafie-khah, Hamid R. Rabiee, Usman A. Khan, "Analysis of Contractions
   in System Graphs: Application to State Estimation", arXiv:2105.10641 (v1),
   https://arxiv.org/abs/2105.10641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10641.StructuralObservability

/-!
# Intended-Domain Witnesses and Source-Errata Counterexamples

This module supplies concrete intended-domain witnesses and compiling Lean counterexamples on
genuine strongly connected system digraphs for Doostmohammadian et al., *Analysis of Contractions in
System Graphs: Application to State Estimation* (`arXiv:2105.10641v1`), under standard Lean axioms:

1. **Symmetric strongly connected 4-node star system witness (`starDigraph4`)**:
   Certifies joint non-vacuity of the main theorems (`starDigraph4_observability_recovery_witness`)
   and also witnesses that Theorem 1 requires existential quantification
   over maximum matchings rather than holding for an arbitrary fixed maximum matching
   (`theorem1_fixed_matching_counterexample_starDigraph4`).
2. **Erratum 1 counterexample (`asymmetricSCDigraph5`)**:
   A 5-vertex loopless strongly connected asymmetric system digraph $\mathcal{G}_A$ on `Fin 5`
   together with a real system matrix `asymmetricRealization5` satisfying
   `systemGraphOfMatrix asymmetricRealization5 = asymmetricSCDigraph5` and a single-sensor matrix
   measuring `{1}` (`Matrix.IsObservable asymmetricRealization5 (sensorIndicatorMatrix ℝ {1})`).
   Under the literal head-side convention of Section 2 (`\label{sec_cont}`, line 94), every maximum
   matching has its head-unmatched vertex in `{3, 4}` (disjoint from `{1}`), and the head-side
   alternating set is `{3, 4}` (disjoint from `{1}`), whereas the repaired tail-side contraction is
   `{1, 2}` (which `{1}` intersects).
3. **Erratum 2 counterexample (`starNonMaxMatching4`)**:
   A non-maximum matching on `starDigraph4` possessing a valid augmenting path from
   `unmatchedPlus` to `unmatchedMinus`, while no nonempty alternating path starts and ends in
   `unmatchedPlus`.

## Main declarations

- `Papers.arxiv_2105_10641.starDigraph4`, `Papers.arxiv_2105_10641.starMaxMatching4`,
  `Papers.arxiv_2105_10641.starDigraph4_observability_recovery_witness`,
  `Papers.arxiv_2105_10641.theorem1_fixed_matching_counterexample_starDigraph4`
- `Papers.arxiv_2105_10641.asymmetricSCDigraph5`,
  `Papers.arxiv_2105_10641.asymmetricRealization5`,
  `Papers.arxiv_2105_10641.erratum1_head_convention_counterexample`
- `Papers.arxiv_2105_10641.erratum2_augmenting_path_endpoint_counterexample`

## Source correspondence

- `Contraction_conf2.tex`: Section 2 (`\label{sec_cont}`, lines
  94–96) and Section 3 (`\label{sec_sys}`, lines 140–156).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Function Matrix Relation
open scoped Matrix

namespace Papers.arxiv_2105_10641

/-! ### 1. Strongly Connected Symmetric Star System Graph Witness (`Fin 4`) -/

section StarGraphWitness

/-- The undirected (symmetric) strongly connected 4-node star system digraph on `Fin 4`, with hub
node `0` bidirectionally linked to leaf nodes `1, 2, 3`. -/
def starDigraph4 : Digraph (Fin 4) where Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)

/-- Definitional unfolding of `starDigraph4`. -/
lemma starDigraph4_def :
    starDigraph4 = { Adj := fun (u v : Fin 4) ↦ (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) } := rfl

/-- Adjacency characterization for `starDigraph4`. -/
@[simp, grind =] theorem starDigraph4_adj (u v : Fin 4) :
    starDigraph4.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) := .rfl

/-- Decidability of adjacency in `starDigraph4`. -/
instance instDecidableRelStarDigraph4Adj : DecidableRel starDigraph4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)))

/-- `starDigraph4` is symmetric (represents an undirected system graph). -/
theorem isSymmetric_starDigraph4 : starDigraph4.IsSymmetric := by
  intro u v h; rcases h with ⟨rfl, hv⟩ | ⟨hu, rfl⟩; exacts [.inr ⟨hv, rfl⟩, .inl ⟨rfl, hu⟩]

/-- `starDigraph4` is loopless. -/
theorem isLoopless_starDigraph4 : starDigraph4.IsLoopless := by
  intro u h; rcases h with ⟨rfl, hu⟩ | ⟨hu, rfl⟩ <;> exact hu rfl

/-- `starDigraph4` is strongly connected. -/
theorem isStronglyConnected_starDigraph4 : starDigraph4.IsStronglyConnected := by
  intro u v
  have hu0 : ReflTransGen starDigraph4.Adj u 0 := by
    by_cases hu : u = 0; · subst hu; exact .refl
    · exact ReflTransGen.single (Or.inr ⟨hu, rfl⟩)
  have h0v : ReflTransGen starDigraph4.Adj 0 v := by
    by_cases hv : v = 0; · subst hv; exact .refl
    · exact ReflTransGen.single (Or.inl ⟨rfl, hv⟩)
  exact hu0.trans h0v

/-- The canonical maximum system matching `{(0, 1), (1, 0)}` of `starDigraph4`. -/
def starMaxMatching4 : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 0)}

/-- `starMaxMatching4` has cardinality `2`. -/
@[simp] theorem card_starMaxMatching4 : starMaxMatching4.card = 2 := by decide

/-- `starMaxMatching4` is a valid system matching of `starDigraph4`. -/
theorem isSystemMatching_starMaxMatching4 :
    IsSystemMatching starDigraph4 starMaxMatching4 := by decide

/-- Every system matching of `starDigraph4` has cardinality at most `2`, so `starMaxMatching4` is
a maximum system matching of `starDigraph4`. -/
theorem isMaxSystemMatching_starMaxMatching4 :
    IsMaxSystemMatching starDigraph4 starMaxMatching4 := by
  refine ⟨isSystemMatching_starMaxMatching4, fun M' hM' ↦ ?_⟩
  have hle := hM'.card_le_of_outAdj_mem ({1, 2, 3} : Finset (Fin 4)) ({0} : Finset (Fin 4))
    (by decide)
  exact hle.trans (by decide)

/-- The structural rank of `starDigraph4` is `2`. -/
theorem structuralRank_starDigraph4 : structuralRank starDigraph4 = 2 := by
  rw [← isMaxSystemMatching_starMaxMatching4.card_eq_structuralRank, card_starMaxMatching4]

/-- The structural rank deficiency of `starDigraph4` is `2`. -/
theorem structuralRankDeficiency_starDigraph4 : structuralRankDeficiency starDigraph4 = 2 := by
  rw [structuralRankDeficiency_def, Fintype.card_fin, structuralRank_starDigraph4]

/-- The set of unmatched nodes $\delta \mathcal{M}$ of `starMaxMatching4` is `{2, 3}`. -/
theorem unmatchedPlus_starMaxMatching4 :
    unmatchedPlus starMaxMatching4 = ({2, 3} : Finset (Fin 4)) := by decide

/-- In `starDigraph4` with matching `starMaxMatching4`, the contraction associated to `2` is
`{1, 2}`. -/
theorem contractionFinset_starDigraph4_two :
    contractionFinset starDigraph4 starMaxMatching4 2 = ({1, 2} : Finset (Fin 4)) := by
  refine Finset.Subset.antisymm (contractionFinset_subset_of_closed (by decide) (by decide)) ?_
  intro x hx
  have h2 : (2 : Fin 4) ∈ contractionFinset starDigraph4 starMaxMatching4 2 :=
    self_mem_contractionFinset _ _ 2
  have h1 : (1 : Fin 4) ∈ contractionFinset starDigraph4 starMaxMatching4 2 :=
    mem_contractionFinset_of_mem h2 (v := 0) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [h1, h2]

/-- In `starDigraph4` with matching `starMaxMatching4`, the contraction associated to `3` is
`{1, 3}`. -/
theorem contractionFinset_starDigraph4_three :
    contractionFinset starDigraph4 starMaxMatching4 3 = ({1, 3} : Finset (Fin 4)) := by
  refine Finset.Subset.antisymm (contractionFinset_subset_of_closed (by decide) (by decide)) ?_
  intro x hx
  have h3 : (3 : Fin 4) ∈ contractionFinset starDigraph4 starMaxMatching4 3 :=
    self_mem_contractionFinset _ _ 3
  have h1 : (1 : Fin 4) ∈ contractionFinset starDigraph4 starMaxMatching4 3 :=
    mem_contractionFinset_of_mem h3 (v := 0) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [h1, h3]

/-- The family of contractions of `starDigraph4` with respect to `starMaxMatching4` is
`{{1, 2}, {1, 3}}`. -/
theorem contractionFamily_starDigraph4 :
    contractionFamily starDigraph4 starMaxMatching4 =
      ({{1, 2}, {1, 3}} : Finset (Finset (Fin 4))) := by
  rw [contractionFamily_def, unmatchedPlus_starMaxMatching4, Finset.image_insert,
    Finset.image_singleton, contractionFinset_starDigraph4_two,
    contractionFinset_starDigraph4_three]

/-- Exact real adjacency matrix realization `A` whose system graph `systemGraphOfMatrix A` equals
`starDigraph4` (all 6 directed arcs of `starDigraph4` are nonzero). -/
def starAdjRealization4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if starDigraph4.Adj j i then 1 else 0

/-- `systemGraphOfMatrix starAdjRealization4` equals `starDigraph4` exactly. -/
theorem systemGraphOfMatrix_starAdjRealization4 :
    systemGraphOfMatrix starAdjRealization4 = starDigraph4 := by
  ext j i; simp only [systemGraphOfMatrix_adj, starAdjRealization4, Matrix.of_apply]
  split_ifs with h
  · exact iff_of_true one_ne_zero h
  · exact iff_of_false (not_not.mpr rfl) h

/-- `starAdjRealization4` has structure invariance on `starDigraph4`. -/
theorem hasStructureInvariance_starAdjRealization4 :
    HasStructureInvariance starDigraph4 starAdjRealization4 := by
  rw [hasStructureInvariance_iff_systemGraphOfMatrix_le, systemGraphOfMatrix_starAdjRealization4]

/-- `(starAdjRealization4, sensorIndicatorMatrix ℝ {1, 3})` is Kalman observable over `ℝ`. -/
theorem isObservable_starAdjRealization4 :
    Matrix.IsObservable starAdjRealization4
      (sensorIndicatorMatrix ℝ ({1, 3} : Finset (Fin 4))) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx
  have h0 := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp (by simpa using hx 0)
  have h1 := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp
    (by have h := hx 1; rwa [pow_one, ← Matrix.mulVec_mulVec] at h)
  have h2 := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp
    (by
      have h := hx 2
      rwa [pow_succ, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h)
  have hA : ∀ z : Fin 4 → ℝ,
      (starAdjRealization4 *ᵥ z) 0 = z 1 + z 2 + z 3 ∧
      (starAdjRealization4 *ᵥ z) 1 = z 0 := fun z ↦ by
    refine ⟨?_, ?_⟩ <;>
      simp [starAdjRealization4, starDigraph4_adj, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hx1 : x 1 = 0 := h0 1 (by decide)
  have hx3 : x 3 = 0 := h0 3 (by decide)
  have hx0 : x 0 = 0 := by simpa [(hA x).2] using h1 1 (by decide)
  have hx2 : x 2 = 0 := by
    have h := h2 1 (by decide)
    rw [(hA (starAdjRealization4 *ᵥ x)).2, (hA x).1, hx1, hx3, zero_add, add_zero] at h
    exact h
  ext i; fin_cases i <;> assumption

/-- Joint intended-domain non-vacuity witness on `starDigraph4` certifying symmetry, strong
connectivity, structural rank deficiency, contraction structure, loss of observability under
critical sensor failure, and exact Kalman-observability recovery within `{1, 2}`. -/
theorem starDigraph4_observability_recovery_witness :
    starDigraph4.IsSymmetric ∧ starDigraph4.IsStronglyConnected ∧
    IsMaxSystemMatching starDigraph4 starMaxMatching4 ∧
    structuralRankDeficiency starDigraph4 = 2 ∧ unmatchedPlus starMaxMatching4 = {2, 3} ∧
    contractionFinset starDigraph4 starMaxMatching4 2 = {1, 2} ∧
    contractionFinset starDigraph4 starMaxMatching4 3 = {1, 3} ∧
    (∀ A : Matrix (Fin 4) (Fin 4) ℝ, HasStructureInvariance starDigraph4 A →
      ¬ Matrix.IsObservable A
        (sensorIndicatorMatrix ℝ ((unmatchedPlus starMaxMatching4).erase 2))) ∧
    (∀ w : Fin 4,
      (∃ A : Matrix (Fin 4) (Fin 4) ℝ, HasStructureInvariance starDigraph4 A ∧
        Matrix.IsObservable A
          (sensorIndicatorMatrix ℝ (insert w ((unmatchedPlus starMaxMatching4).erase 2)))) ↔
        w ∈ ({1, 2} : Finset (Fin 4))) := by
  have hv2 : (2 : Fin 4) ∈ unmatchedPlus starMaxMatching4 := by
    rw [unmatchedPlus_starMaxMatching4]; decide
  refine ⟨isSymmetric_starDigraph4, isStronglyConnected_starDigraph4,
    isMaxSystemMatching_starMaxMatching4, structuralRankDeficiency_starDigraph4,
    unmatchedPlus_starMaxMatching4, contractionFinset_starDigraph4_two,
    contractionFinset_starDigraph4_three,
    fun A hA ↦ not_isObservable_erase_of_isMaxSystemMatching
      isMaxSystemMatching_starMaxMatching4 hv2 hA (isSupportedOnSensors_sensorIndicatorMatrix ℝ _),
    fun w ↦ ?_⟩
  rw [← contractionFinset_starDigraph4_two]
  exact exists_isObservable_insert_erase_iff_mem_contractionFinset
    isStronglyConnected_starDigraph4 isMaxSystemMatching_starMaxMatching4 hv2

/-- Fixed-matching quantifier counterexample on the symmetric strongly connected graph
`starDigraph4`: `starAdjRealization4` realizes `starDigraph4` exactly
(`systemGraphOfMatrix starAdjRealization4 = starDigraph4`), and
`(starAdjRealization4, sensorIndicatorMatrix ℝ {1, 3})` is Kalman observable even though
`unmatchedPlus starMaxMatching4 = {2, 3}` is not contained in `{1, 3}` (instead, another maximum
matching of `starDigraph4` has unmatched set `{1, 3}`). -/
theorem theorem1_fixed_matching_counterexample_starDigraph4 :
    starDigraph4.IsSymmetric ∧ starDigraph4.IsStronglyConnected ∧
    IsMaxSystemMatching starDigraph4 starMaxMatching4 ∧
    systemGraphOfMatrix starAdjRealization4 = starDigraph4 ∧
    Matrix.IsObservable starAdjRealization4
      (sensorIndicatorMatrix ℝ ({1, 3} : Finset (Fin 4))) ∧
    ¬ unmatchedPlus starMaxMatching4 ⊆ ({1, 3} : Finset (Fin 4)) := by
  refine ⟨isSymmetric_starDigraph4, isStronglyConnected_starDigraph4,
    isMaxSystemMatching_starMaxMatching4, systemGraphOfMatrix_starAdjRealization4,
    isObservable_starAdjRealization4, ?_⟩
  rw [unmatchedPlus_starMaxMatching4]; decide

end StarGraphWitness

/-! ### 2. Erratum 1 Counterexample: Asymmetric Strongly Connected Digraph (`Fin 5`) -/

section Erratum1Counterexample

/-- The 5-vertex loopless strongly connected asymmetric system digraph on `Fin 5` with directed
arcs `1 → 0`, `2 → 0`, `3 → 1`, `4 → 2`, `0 → 3`, `0 → 4`. Here `{1, 2}` contracts to `{0}`
(out-neighborhood `{0}`), while `{3, 4}` dilates from `{0}` (in-neighborhood `{0}`). -/
def asymmetricSCDigraph5 : Digraph (Fin 5) where
  Adj u v :=
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4)

/-- Definitional unfolding of `asymmetricSCDigraph5`. -/
lemma asymmetricSCDigraph5_def :
    asymmetricSCDigraph5 =
      { Adj := fun (u v : Fin 5) ↦
          (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨
          (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 2) ∨
          (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) } := rfl

/-- Adjacency characterization for `asymmetricSCDigraph5`. -/
@[simp, grind =] theorem asymmetricSCDigraph5_adj (u v : Fin 5) :
    asymmetricSCDigraph5.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨
      (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 2) ∨
      (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) := .rfl

/-- Decidability of adjacency in `asymmetricSCDigraph5`. -/
instance instDecidableRelAsymmetricSCDigraph5Adj : DecidableRel asymmetricSCDigraph5.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4)))

/-- `asymmetricSCDigraph5` is loopless. -/
theorem isLoopless_asymmetricSCDigraph5 : asymmetricSCDigraph5.IsLoopless := by
  intro u; fin_cases u <;> decide

/-- `asymmetricSCDigraph5` is strongly connected (via the two directed 3-cycles `0 → 3 → 1 → 0`
and `0 → 4 → 2 → 0`). -/
theorem isStronglyConnected_asymmetricSCDigraph5 : asymmetricSCDigraph5.IsStronglyConnected := by
  have h03 : ReflTransGen asymmetricSCDigraph5.Adj 0 3 := .single (by decide)
  have h31 : ReflTransGen asymmetricSCDigraph5.Adj 3 1 := .single (by decide)
  have h10 : ReflTransGen asymmetricSCDigraph5.Adj 1 0 := .single (by decide)
  have h04 : ReflTransGen asymmetricSCDigraph5.Adj 0 4 := .single (by decide)
  have h42 : ReflTransGen asymmetricSCDigraph5.Adj 4 2 := .single (by decide)
  have h20 : ReflTransGen asymmetricSCDigraph5.Adj 2 0 := .single (by decide)
  have hto0 : ∀ u : Fin 5, ReflTransGen asymmetricSCDigraph5.Adj u 0 := fun u ↦ by
    fin_cases u
    · exact .refl
    · exact h10
    · exact h20
    · exact h31.trans h10
    · exact h42.trans h20
  have hfrom0 : ∀ v : Fin 5, ReflTransGen asymmetricSCDigraph5.Adj 0 v := fun v ↦ by
    fin_cases v
    · exact .refl
    · exact h03.trans h31
    · exact h04.trans h42
    · exact h03
    · exact h04
  intro u v; exact (hto0 u).trans (hfrom0 v)

/-- Exact real linear system matrix realization `A` whose system graph `systemGraphOfMatrix A`
equals `asymmetricSCDigraph5` (with `A i j = 1` iff `asymmetricSCDigraph5.Adj j i`). -/
def asymmetricRealization5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if asymmetricSCDigraph5.Adj j i then 1 else 0

/-- `systemGraphOfMatrix asymmetricRealization5` equals `asymmetricSCDigraph5` exactly. -/
theorem systemGraphOfMatrix_asymmetricRealization5 :
    systemGraphOfMatrix asymmetricRealization5 = asymmetricSCDigraph5 := by
  ext j i; simp only [systemGraphOfMatrix_adj, asymmetricRealization5, Matrix.of_apply]
  split_ifs with h
  · exact iff_of_true one_ne_zero h
  · exact iff_of_false (not_not.mpr rfl) h

/-- `asymmetricRealization5` has structure invariance on `asymmetricSCDigraph5`. -/
theorem hasStructureInvariance_asymmetricRealization5 :
    HasStructureInvariance asymmetricSCDigraph5 asymmetricRealization5 := by
  rw [hasStructureInvariance_iff_systemGraphOfMatrix_le,
    systemGraphOfMatrix_asymmetricRealization5]

/-- Measuring the single state node `{1}` makes `asymmetricRealization5` Kalman observable over
`ℝ`. -/
theorem isObservable_asymmetricRealization5_singleton_one :
    Matrix.IsObservable asymmetricRealization5
      (sensorIndicatorMatrix ℝ ({1} : Finset (Fin 5))) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx
  have h0 := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp (by simpa using hx 0)
  have h1 := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp
    (by have h := hx 1; rwa [pow_one, ← Matrix.mulVec_mulVec] at h)
  have h2 := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp
    (by
      have h := hx 2
      rwa [pow_succ, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h)
  have h3 := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp
    (by
      have h := hx 3
      have hpow : asymmetricRealization5 ^ 3 =
          asymmetricRealization5 * (asymmetricRealization5 * asymmetricRealization5) := by
        simp [pow_succ, Matrix.mul_assoc]
      rwa [hpow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h)
  have h4 := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp
    (by
      have h := hx 4
      have hpow : asymmetricRealization5 ^ 4 =
          asymmetricRealization5 * (asymmetricRealization5 *
            (asymmetricRealization5 * asymmetricRealization5)) := by
        simp [pow_succ, Matrix.mul_assoc]
      rwa [hpow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec] at h)
  have hA : ∀ z : Fin 5 → ℝ,
      (asymmetricRealization5 *ᵥ z) 0 = z 1 + z 2 ∧
      (asymmetricRealization5 *ᵥ z) 1 = z 3 ∧
      (asymmetricRealization5 *ᵥ z) 2 = z 4 ∧
      (asymmetricRealization5 *ᵥ z) 3 = z 0 ∧
      (asymmetricRealization5 *ᵥ z) 4 = z 0 := fun z ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [asymmetricRealization5, asymmetricSCDigraph5_adj, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five]
  have hx1 : x 1 = 0 := h0 1 (by decide)
  have hx3 : x 3 = 0 := by simpa [(hA x).2.1] using h1 1 (by decide)
  have hx0 : x 0 = 0 := by
    have h := h2 1 (by decide)
    rw [(hA (asymmetricRealization5 *ᵥ x)).2.1, (hA x).2.2.2.1] at h; exact h
  have hx2 : x 2 = 0 := by
    have h := h3 1 (by decide)
    rw [(hA _).2.1, (hA _).2.2.2.1, (hA x).1, hx1, zero_add] at h; exact h
  have hx4 : x 4 = 0 := by
    have h := h4 1 (by decide)
    rw [(hA _).2.1, (hA _).2.2.2.1, (hA _).1, (hA x).2.1, (hA x).2.2.1, hx3, zero_add] at h
    exact h
  ext i; fin_cases i <;> assumption

/-- A canonical maximum system matching of `asymmetricSCDigraph5` of cardinality `4`:
`{(1, 0), (3, 1), (4, 2), (0, 3)}`. -/
def asymmetricMaxMatching5 : Finset (Fin 5 × Fin 5) := {(1, 0), (3, 1), (4, 2), (0, 3)}

/-- `asymmetricMaxMatching5` is a maximum system matching of `asymmetricSCDigraph5`. -/
theorem isMaxSystemMatching_asymmetricMaxMatching5 :
    IsMaxSystemMatching asymmetricSCDigraph5 asymmetricMaxMatching5 := by
  refine ⟨by decide, fun M' hM' ↦ ?_⟩
  have hle := hM'.card_le_of_outAdj_mem ({1, 2} : Finset (Fin 5)) ({0} : Finset (Fin 5))
    (by decide)
  exact hle.trans (by decide)

/-- Under the repaired tail-side convention, the contraction of `2 ∈ unmatchedPlus` is `{1, 2}`
(whose out-neighborhood is `{0}`). -/
theorem contractionFinset_asymmetricSCDigraph5_two :
    contractionFinset asymmetricSCDigraph5 asymmetricMaxMatching5 2 =
      ({1, 2} : Finset (Fin 5)) := by
  refine Finset.Subset.antisymm (contractionFinset_subset_of_closed (by decide) (by decide)) ?_
  intro x hx
  have h2 : (2 : Fin 5) ∈ contractionFinset asymmetricSCDigraph5 asymmetricMaxMatching5 2 :=
    self_mem_contractionFinset _ _ 2
  have h1 : (1 : Fin 5) ∈ contractionFinset asymmetricSCDigraph5 asymmetricMaxMatching5 2 :=
    mem_contractionFinset_of_mem h2 (v := 0) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [h1, h2]

/-- Head-side convention counterexample on the loopless strongly connected digraph
`asymmetricSCDigraph5` with exact realization `asymmetricRealization5`: measuring `{1}` yields a
Kalman-observable system (`Matrix.IsObservable`), yet under the head-side convention
(`unmatchedMinus M` and `contractionFinset asymmetricSCDigraph5.reverse (M.image Prod.swap)`),
for *every* maximum matching `M` of `asymmetricSCDigraph5`, `unmatchedMinus M ⊆ {3, 4}` is
disjoint from `{1}` (and on `asymmetricMaxMatching5`, the head-side alternating set from `4` is
`{3, 4}`, disjoint from `{1}`), whereas the tail-side contraction `{1, 2}` is intersected by
`{1}`. -/
theorem erratum1_head_convention_counterexample :
    asymmetricSCDigraph5.IsLoopless ∧
    asymmetricSCDigraph5.IsStronglyConnected ∧
    systemGraphOfMatrix asymmetricRealization5 = asymmetricSCDigraph5 ∧
    Matrix.IsObservable asymmetricRealization5
      (sensorIndicatorMatrix ℝ ({1} : Finset (Fin 5))) ∧
    (∀ M : Finset (Fin 5 × Fin 5), IsMaxSystemMatching asymmetricSCDigraph5 M →
      unmatchedMinus M ∩ ({1} : Finset (Fin 5)) = ∅) ∧
    (contractionFinset asymmetricSCDigraph5.reverse
      (asymmetricMaxMatching5.image Prod.swap) 4 = ({3, 4} : Finset (Fin 5))) ∧
    (({3, 4} : Finset (Fin 5)) ∩ ({1} : Finset (Fin 5)) = ∅) ∧
    ((contractionFinset asymmetricSCDigraph5 asymmetricMaxMatching5 2 ∩
      ({1} : Finset (Fin 5))).Nonempty) := by
  have hhead_disj : ∀ M : Finset (Fin 5 × Fin 5), IsMaxSystemMatching asymmetricSCDigraph5 M →
      unmatchedMinus M ∩ ({1} : Finset (Fin 5)) = ∅ := by
    intro M hM
    have hcard4 : M.card = 4 :=
      hM.card_eq_of_isMaxSystemMatching isMaxSystemMatching_asymmetricMaxMatching5
    have h34 : ¬ ((0, 3) ∈ M ∧ (0, 4) ∈ M) := fun ⟨h3, h4⟩ ↦ by
      have h := hM.1.snd_eq_of_mem h3 h4; exact absurd h (by decide)
    -- At least one of `3` or `4` is unmatched in `unmatchedMinus M`, and `|unmatchedMinus M| = 1`,
    -- so `1` cannot belong to `unmatchedMinus M`.
    have hcard_unm : (unmatchedMinus M).card = 1 := by
      rw [hM.1.card_unmatchedMinus, Fintype.card_fin, hcard4]
    have h3_or_4 : (3 : Fin 5) ∈ unmatchedMinus M ∨ (4 : Fin 5) ∈ unmatchedMinus M := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h3, h4⟩
      obtain ⟨u3, hu3⟩ := mem_matchedMinus.mp (not_not.mp (mem_unmatchedMinus.not.mp h3))
      obtain ⟨u4, hu4⟩ := mem_matchedMinus.mp (not_not.mp (mem_unmatchedMinus.not.mp h4))
      have hu3_0 : u3 = 0 := by
        have hadj := hM.1.adj_of_mem hu3; revert hadj; fin_cases u3 <;> decide
      have hu4_0 : u4 = 0 := by
        have hadj := hM.1.adj_of_mem hu4; revert hadj; fin_cases u4 <;> decide
      subst hu3_0; subst hu4_0; exact h34 ⟨hu3, hu4⟩
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]
    intro hx rfl
    rcases h3_or_4 with h3 | h4
    · have heq : (1 : Fin 5) = 3 := Finset.card_le_one.mp hcard_unm.le (1 : Fin 5) hx 3 h3
      exact absurd heq (by decide)
    · have heq : (1 : Fin 5) = 4 := Finset.card_le_one.mp hcard_unm.le (1 : Fin 5) hx 4 h4
      exact absurd heq (by decide)
  have hhead_contr :
      contractionFinset asymmetricSCDigraph5.reverse
        (asymmetricMaxMatching5.image Prod.swap) 4 = ({3, 4} : Finset (Fin 5)) := by
    let _ : DecidableRel asymmetricSCDigraph5.reverse.Adj := fun u v ↦
      inferInstanceAs (Decidable (asymmetricSCDigraph5.Adj v u))
    refine Finset.Subset.antisymm (contractionFinset_subset_of_closed (by decide) (by decide)) ?_
    intro x hx
    have h4 : (4 : Fin 5) ∈ contractionFinset asymmetricSCDigraph5.reverse
        (asymmetricMaxMatching5.image Prod.swap) 4 := self_mem_contractionFinset _ _ 4
    have h3 : (3 : Fin 5) ∈ contractionFinset asymmetricSCDigraph5.reverse
        (asymmetricMaxMatching5.image Prod.swap) 4 :=
      mem_contractionFinset_of_mem h4 (v := 0) (by decide) (by decide) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [h3, h4]
  refine ⟨isLoopless_asymmetricSCDigraph5, isStronglyConnected_asymmetricSCDigraph5,
    systemGraphOfMatrix_asymmetricRealization5, isObservable_asymmetricRealization5_singleton_one,
    hhead_disj, hhead_contr, by decide, ?_⟩
  rw [contractionFinset_asymmetricSCDigraph5_two]; exact ⟨1, by decide⟩

end Erratum1Counterexample

/-! ### 3. Erratum 2 Counterexample: Augmenting Path Endpoint in `unmatchedMinus` -/

section Erratum2Counterexample

/-- A non-maximum system matching `{(0, 1)}` of `starDigraph4`. -/
def starNonMaxMatching4 : Finset (Fin 4 × Fin 4) := {(0, 1)}

/-- Augmenting-path endpoint witness: on `starDigraph4`, `starNonMaxMatching4 = {(0, 1)}` is a
non-maximum system matching admitting a valid augmenting path from `unmatchedPlus` to
`unmatchedMinus` (`HasAugmentingPath`), whereas no nonempty alternating path in
`auxBipartiteDigraph` starts and ends in `unmatchedPlus`. -/
theorem erratum2_augmenting_path_endpoint_counterexample :
    starDigraph4.IsSymmetric ∧ starDigraph4.IsStronglyConnected ∧
    IsSystemMatching starDigraph4 starNonMaxMatching4 ∧
    ¬ IsMaxSystemMatching starDigraph4 starNonMaxMatching4 ∧
    HasAugmentingPath starDigraph4 starNonMaxMatching4 ∧
    ¬ ∃ u ∈ unmatchedPlus starNonMaxMatching4, ∃ w ∈ unmatchedPlus starNonMaxMatching4,
        TransGen (auxBipartiteDigraph starDigraph4 starNonMaxMatching4).Adj
          (Sum.inl u) (Sum.inl w) := by
  have hsys : IsSystemMatching starDigraph4 starNonMaxMatching4 := by decide
  have hnotmax : ¬ IsMaxSystemMatching starDigraph4 starNonMaxMatching4 := fun hmax ↦ by
    have hle := hmax.2 starMaxMatching4 isSystemMatching_starMaxMatching4
    exact absurd hle (by decide)
  have haug : HasAugmentingPath starDigraph4 starNonMaxMatching4 :=
    ⟨1, by decide, 0, by decide, .single (by decide)⟩
  refine ⟨isSymmetric_starDigraph4, isStronglyConnected_starDigraph4, hsys, hnotmax, haug, ?_⟩
  rintro ⟨u, -, w, hw, hpath⟩
  exact not_exists_transGen_in_unmatchedPlus starDigraph4 starNonMaxMatching4 ⟨w, hw, hpath⟩

end Erratum2Counterexample

end Papers.arxiv_2105_10641
