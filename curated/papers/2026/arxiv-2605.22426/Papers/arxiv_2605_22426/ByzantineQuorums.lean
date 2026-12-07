module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22426.LinearCodes

/-!
# Byzantine Quorum Systems, Kernels, and Reliable Systems

This module formalizes Section 8.1 (and the access-structure observations at the start of
Section 8.2) of Vivien Bammert, Annalisa Cimatti, Orestis Alpos, Giuliano Losa, and Christian
Cachin, *"Monotone Erasure Codes"*, `arXiv:2605.22426v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_22426.IsFailProneSystem`,
  `Papers.arxiv_2605_22426.IsAdmissibleFaultSet`,
  `Papers.arxiv_2605_22426.canonicalFailProne`,
  `Papers.arxiv_2605_22426.IsByzantineQuorumSystem`: fail-prone systems as nonempty
  `⊆`-antichains of maximal faulty sets, admissible fault sets, canonical fail-prone systems
  `{P \ Q | Q ∈ 𝒬}`, and Byzantine quorum systems (consistency and disjoint-quorum availability).
* `Papers.arxiv_2605_22426.IntersectsAllQuorums`, `Papers.arxiv_2605_22426.IsKernel`,
  `Papers.arxiv_2605_22426.kernelSystem`: kernels as `⊆`-minimal quorum-intersecting sets,
  access-structure and nontriviality properties, existence of a kernel inside every quorum, and
  existence of an honest server inside every kernel.
* `Papers.arxiv_2605_22426.IsReliableSet`, `Papers.arxiv_2605_22426.reliableSets`,
  `Papers.arxiv_2605_22426.minimalReliableSystem`: reliable sets `R` whose difference `R \ F`
  contains a kernel for every `F ∈ ℱ`, reliability of every quorum, reliability of the set of all
  honest servers, and reliability of unions of fault-disjoint kernels.
* `Papers.arxiv_2605_22426.kernelSystem_thresholdAccessStructure`,
  `Papers.arxiv_2605_22426.minimalReliableSystem_thresholdAccessStructure`,
  `Papers.arxiv_2605_22426.exists_reliableSet_not_quorum_fin10`: closed-form threshold
  characterizations (recovering `f + 1` kernels and `2f + 1` minimal reliable sets when
  `q = n - f`) and the `n = 10, f = 1` separation between reliable sets and quorums.

## Source correspondence

* Section 8.1, fail-prone and Byzantine quorum systems (lines 1746–1766):
  `IsFailProneSystem`, `canonicalFailProne`, `IsByzantineQuorumSystem`,
  `isByzantineQuorumSystem_canonicalFailProne_iff`,
  `isByzantineQuorumSystem_thresholdAccessStructure`, `availability_nonempty_inter_discrepancy`.
* Section 8.1, kernels and kernel systems (lines 1767–1781) and Section 8.2 (lines 1805–1810):
  `IntersectsAllQuorums`, `IsKernel`, `isKernel_iff_forall_ssubset`, `kernelSystem`,
  `isAccessStructure_kernelSystem`, `exists_kernel_subset_of_mem_quorum`,
  `exists_honest_of_mem_kernel`, `isNontrivialAccessStructure_kernelSystem`.
* Section 8.1, Definition 8 (lines 1784–1801) and Theorem 13 union-of-kernels construction
  (lines 2007–2010): `IsReliableSet`, `reliableSets`, `minimalReliableSystem`,
  `isAccessStructure_minimalReliableSystem`, `isReliableSet_of_mem_quorum`,
  `isReliableSet_compl_of_subset`, `isReliableSet_biUnion_kernels`,
  `exists_reliableSet_not_quorum_fin10`.

## Formalization Notes

* In `arXiv:2605.22426v1`, Section 8.1, page 18 (source line 1764), the displayed formula for the
  availability condition of a Byzantine quorum system writes
  `∀ F ∈ ℱ : ∃ Q ∈ 𝒬 : F ∩ Q ≠ ∅`, whereas the immediately preceding prose states *"for any set
  of processes that may fail together, there exists a disjoint quorum"* and the proof of
  Theorem 13 (page 21, source line 2008) explicitly invokes availability in the form
  `Q_F ∩ F = ∅`. `IsByzantineQuorumSystem` formalizes disjoint availability `Disjoint F Q`
  (`F ∩ Q = ∅`), and `availability_nonempty_inter_discrepancy` exhibits multi-quorum access
  structures and fail-prone systems with nonempty fault sets on `Fin 5` and `Fin 4` separating the
  two conditions in both directions.
-/

public section

namespace Papers.arxiv_2605_22426

/-! ### Section 8.1: Fail-prone systems and Byzantine quorum systems -/

/-- A fail-prone system `ℱ` on server set `P` is a nonempty `⊆`-antichain specifying the maximal
sets of servers that may be jointly faulty during an execution. -/
@[expose]
def IsFailProneSystem {P : Type*} (ℱ : Set (Set P)) : Prop :=
  IsAntichain (· ⊆ ·) ℱ ∧ ℱ.Nonempty

theorem isFailProneSystem_def {P : Type*} (ℱ : Set (Set P)) :
    IsFailProneSystem ℱ = (IsAntichain (· ⊆ ·) ℱ ∧ ℱ.Nonempty) := rfl

@[simp, grind =]
theorem isFailProneSystem_iff {P : Type*} {ℱ : Set (Set P)} :
    IsFailProneSystem ℱ ↔ IsAntichain (· ⊆ ·) ℱ ∧ ℱ.Nonempty := Iff.rfl

/-- Every fail-prone system is an access structure (`⊆`-antichain). -/
theorem IsFailProneSystem.isAccessStructure {P : Type*} {ℱ : Set (Set P)}
    (hℱ : IsFailProneSystem ℱ) : IsAccessStructure ℱ := hℱ.1

/-- Nonemptiness of a fail-prone system. -/
theorem IsFailProneSystem.nonempty {P : Type*} {ℱ : Set (Set P)}
    (hℱ : IsFailProneSystem ℱ) : ℱ.Nonempty := hℱ.2

/-- Over a finite server set `P`, the `f`-threshold family `thresholdAccessStructure P f` is a
fail-prone system whenever `f ≤ Nat.card P`. -/
theorem isFailProneSystem_thresholdAccessStructure {P : Type*} [Finite P] {f : ℕ}
    (hf : f ≤ Nat.card P) : IsFailProneSystem (thresholdAccessStructure P f) := by
  refine ⟨isAccessStructure_thresholdAccessStructure P f, ?_⟩
  obtain ⟨F, _, hFc⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set P)) (by simpa using hf)
  exact ⟨F, mem_thresholdAccessStructure_of_finite.mpr hFc⟩

/-- A subset `B ⊆ P` is an admissible fault set for `ℱ` when `B ⊆ F` for some `F ∈ ℱ`. -/
@[expose]
def IsAdmissibleFaultSet {P : Type*} (ℱ : Set (Set P)) (B : Set P) : Prop :=
  ∃ F ∈ ℱ, B ⊆ F

@[simp, grind =]
theorem isAdmissibleFaultSet_iff {P : Type*} {ℱ : Set (Set P)} {B : Set P} :
    IsAdmissibleFaultSet ℱ B ↔ ∃ F ∈ ℱ, B ⊆ F := Iff.rfl

/-- Every member of `ℱ` is an admissible fault set for `ℱ`. -/
theorem IsAdmissibleFaultSet.of_mem {P : Type*} {ℱ : Set (Set P)} {F : Set P} (hF : F ∈ ℱ) :
    IsAdmissibleFaultSet ℱ F := ⟨F, hF, Set.Subset.rfl⟩

/-- Subsets of admissible fault sets remain admissible fault sets. -/
theorem IsAdmissibleFaultSet.mono {P : Type*} {ℱ : Set (Set P)} {B₁ B₂ : Set P}
    (hsub : B₁ ⊆ B₂) : IsAdmissibleFaultSet ℱ B₂ → IsAdmissibleFaultSet ℱ B₁ :=
  fun ⟨F, hF, hB₂F⟩ ↦ ⟨F, hF, hsub.trans hB₂F⟩

/-- When `ℱ` is nonempty, the empty fault set `∅` is admissible. -/
theorem isAdmissibleFaultSet_empty {P : Type*} {ℱ : Set (Set P)} (hℱ : ℱ.Nonempty) :
    IsAdmissibleFaultSet ℱ ∅ :=
  let ⟨F, hF⟩ := hℱ
  ⟨F, hF, Set.empty_subset F⟩

/-- The canonical fail-prone system `{P \ Q | Q ∈ 𝒬}` associated with a quorum system `𝒬`. -/
@[expose]
def canonicalFailProne {P : Type*} (𝒬 : Set (Set P)) : Set (Set P) :=
  (fun Q ↦ Set.univ \ Q) '' 𝒬

@[simp]
theorem mem_canonicalFailProne {P : Type*} {𝒬 : Set (Set P)} {F : Set P} :
    F ∈ canonicalFailProne 𝒬 ↔ ∃ Q ∈ 𝒬, Set.univ \ Q = F := Iff.rfl

@[simp]
theorem canonicalFailProne_nonempty_iff {P : Type*} {𝒬 : Set (Set P)} :
    (canonicalFailProne 𝒬).Nonempty ↔ 𝒬.Nonempty := Set.image_nonempty

/-- If `𝒬` is a nonempty access structure, `canonicalFailProne 𝒬` is a fail-prone system. -/
theorem isFailProneSystem_canonicalFailProne {P : Type*} {𝒬 : Set (Set P)}
    (h𝒜 : IsAccessStructure 𝒬) (h𝒬 : 𝒬.Nonempty) :
    IsFailProneSystem (canonicalFailProne 𝒬) := by
  refine ⟨fun F₁ h₁ F₂ h₂ hne hsub ↦ ?_, canonicalFailProne_nonempty_iff.mpr h𝒬⟩
  rcases h₁ with ⟨Q₁, hQ₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, rfl⟩
  have hQsub : Q₂ ⊆ Q₁ := fun p hp₂ ↦ by
    by_contra hp₁
    exact (hsub ⟨ trivial, hp₁ ⟩).2 hp₂
  exact hne (congrArg (Set.univ \ ·) (h𝒜.eq_of_subset hQ₂ hQ₁ hQsub).symm)

/-- Over a finite server set `P`, the canonical fail-prone system of
`thresholdAccessStructure P q` (`q ≤ Nat.card P`) is
`thresholdAccessStructure P (Nat.card P - q)`. -/
theorem canonicalFailProne_thresholdAccessStructure {P : Type*} [Finite P] {q : ℕ}
    (hq : q ≤ Nat.card P) :
    canonicalFailProne (thresholdAccessStructure P q) =
      thresholdAccessStructure P (Nat.card P - q) := by
  ext F
  simp only [mem_canonicalFailProne, mem_thresholdAccessStructure_of_finite]
  refine ⟨fun ⟨Q, hQc, hQF⟩ ↦ ?_, fun hFc ↦ ?_⟩
  · subst hQF
    rw [Set.ncard_sdiff (Set.subset_univ Q), Set.ncard_univ, hQc]
  · refine ⟨Set.univ \ F, ?_, by ext p; simp⟩
    have hF_le : F.ncard ≤ Nat.card P := Set.ncard_univ P ▸ Set.ncard_le_ncard (Set.subset_univ F)
    rw [Set.ncard_sdiff (Set.subset_univ F), Set.ncard_univ, hFc]
    omega

/-- A Byzantine quorum system `𝒬` for a fail-prone system `ℱ` on `P`: `ℱ` is nonempty, every two
quorums intersect outside every faulty set `F ∈ ℱ` (consistency), and every faulty set `F ∈ ℱ`
admits a disjoint quorum `Q ∈ 𝒬` (availability). -/
@[expose]
def IsByzantineQuorumSystem {P : Type*} (𝒬 ℱ : Set (Set P)) : Prop :=
  ℱ.Nonempty ∧
    (∀ F ∈ ℱ, ∀ Q₁ ∈ 𝒬, ∀ Q₂ ∈ 𝒬, ¬ (Q₁ ∩ Q₂ ⊆ F)) ∧
    (∀ F ∈ ℱ, ∃ Q ∈ 𝒬, Disjoint F Q)

@[simp, grind =]
theorem isByzantineQuorumSystem_iff {P : Type*} {𝒬 ℱ : Set (Set P)} :
    IsByzantineQuorumSystem 𝒬 ℱ ↔
      ℱ.Nonempty ∧
        (∀ F ∈ ℱ, ∀ Q₁ ∈ 𝒬, ∀ Q₂ ∈ 𝒬, ¬ (Q₁ ∩ Q₂ ⊆ F)) ∧
        (∀ F ∈ ℱ, ∃ Q ∈ 𝒬, Disjoint F Q) := Iff.rfl

/-- Nonemptiness of the fail-prone system in a Byzantine quorum system. -/
theorem IsByzantineQuorumSystem.failProne_nonempty {P : Type*} {𝒬 ℱ : Set (Set P)}
    (h : IsByzantineQuorumSystem 𝒬 ℱ) : ℱ.Nonempty := h.1

/-- Consistency of a Byzantine quorum system: no two quorums have intersection contained in a
faulty set `F ∈ ℱ`. -/
theorem IsByzantineQuorumSystem.consistency {P : Type*} {𝒬 ℱ : Set (Set P)}
    (h : IsByzantineQuorumSystem 𝒬 ℱ) {F Q₁ Q₂ : Set P}
    (hF : F ∈ ℱ) (hQ₁ : Q₁ ∈ 𝒬) (hQ₂ : Q₂ ∈ 𝒬) : ¬ (Q₁ ∩ Q₂ ⊆ F) :=
  h.2.1 F hF Q₁ hQ₁ Q₂ hQ₂

/-- Availability of a Byzantine quorum system: for every faulty set `F ∈ ℱ`, some quorum `Q ∈ 𝒬`
is disjoint from `F`. -/
theorem IsByzantineQuorumSystem.availability {P : Type*} {𝒬 ℱ : Set (Set P)}
    (h : IsByzantineQuorumSystem 𝒬 ℱ) {F : Set P} (hF : F ∈ ℱ) :
    ∃ Q ∈ 𝒬, Disjoint F Q :=
  h.2.2 F hF

/-- Every Byzantine quorum system contains at least one quorum. -/
theorem IsByzantineQuorumSystem.quorum_nonempty {P : Type*} {𝒬 ℱ : Set (Set P)}
    (h : IsByzantineQuorumSystem 𝒬 ℱ) : 𝒬.Nonempty := by
  rcases h.failProne_nonempty with ⟨F, hF⟩
  rcases h.availability hF with ⟨Q, hQ, _⟩
  exact ⟨Q, hQ⟩

/-- Every quorum in a Byzantine quorum system is nonempty. -/
theorem IsByzantineQuorumSystem.nonempty_of_mem_quorum {P : Type*} {𝒬 ℱ : Set (Set P)}
    (h : IsByzantineQuorumSystem 𝒬 ℱ) {Q : Set P} (hQ : Q ∈ 𝒬) : Q.Nonempty := by
  rcases h.failProne_nonempty with ⟨F, hF⟩
  rw [Set.nonempty_iff_ne_empty]
  intro hEmpty
  exact h.consistency hF hQ hQ (by simp [hEmpty])

/-- The full server set `Set.univ` never belongs to `ℱ` in a Byzantine quorum system. -/
theorem IsByzantineQuorumSystem.univ_notMem_failProne {P : Type*} {𝒬 ℱ : Set (Set P)}
    (h : IsByzantineQuorumSystem 𝒬 ℱ) : Set.univ ∉ ℱ := by
  intro hUniv
  rcases h.quorum_nonempty with ⟨Q, hQ⟩
  exact h.consistency hUniv hQ hQ (Set.subset_univ _)

/-- Consistency extends to every admissible fault set `B`: the intersection of any two quorums
contains at least one honest server outside `B`. -/
theorem IsByzantineQuorumSystem.exists_honest_mem_inter {P : Type*} {𝒬 ℱ : Set (Set P)}
    (h : IsByzantineQuorumSystem 𝒬 ℱ) {B Q₁ Q₂ : Set P}
    (hB : IsAdmissibleFaultSet ℱ B) (hQ₁ : Q₁ ∈ 𝒬) (hQ₂ : Q₂ ∈ 𝒬) :
    ∃ p ∈ Q₁ ∩ Q₂, p ∉ B := by
  rcases hB with ⟨F, hF, hBF⟩
  have hnot : ¬ (Q₁ ∩ Q₂ ⊆ B) := fun hsub ↦ h.consistency hF hQ₁ hQ₂ (hsub.trans hBF)
  rw [Set.not_subset] at hnot
  exact hnot

/-- Availability extends to every admissible fault set `B`: there exists a quorum consisting
entirely of honest servers outside `B`. -/
theorem IsByzantineQuorumSystem.exists_quorum_disjoint {P : Type*} {𝒬 ℱ : Set (Set P)}
    (h : IsByzantineQuorumSystem 𝒬 ℱ) {B : Set P} (hB : IsAdmissibleFaultSet ℱ B) :
    ∃ Q ∈ 𝒬, Disjoint B Q := by
  rcases hB with ⟨F, hF, hBF⟩
  rcases h.availability hF with ⟨Q, hQ, hdisj⟩
  exact ⟨Q, hQ, Set.disjoint_of_subset_left hBF hdisj⟩

/-- Three-quorum intersection characterization for the canonical fail-prone system: a nonempty
family `𝒬` is a Byzantine quorum system for `canonicalFailProne 𝒬` iff every three quorums in `𝒬`
have nonempty common intersection. -/
theorem isByzantineQuorumSystem_canonicalFailProne_iff {P : Type*} {𝒬 : Set (Set P)}
    (h𝒬 : 𝒬.Nonempty) :
    IsByzantineQuorumSystem 𝒬 (canonicalFailProne 𝒬) ↔
      ∀ Q₁ ∈ 𝒬, ∀ Q₂ ∈ 𝒬, ∀ Q₃ ∈ 𝒬, (Q₁ ∩ Q₂ ∩ Q₃).Nonempty := by
  refine ⟨fun h Q₁ hQ₁ Q₂ hQ₂ Q₃ hQ₃ ↦ ?_, fun h3 ↦ ?_⟩
  · have hnot := h.consistency ⟨Q₃, hQ₃, rfl⟩ hQ₁ hQ₂
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨p, hp12, hp3⟩
    exact ⟨p, hp12, by simpa using hp3⟩
  · refine ⟨canonicalFailProne_nonempty_iff.mpr h𝒬, ?_, ?_⟩
    · rintro _ ⟨Q₃, hQ₃, rfl⟩ Q₁ hQ₁ Q₂ hQ₂ hsub
      rcases h3 Q₁ hQ₁ Q₂ hQ₂ Q₃ hQ₃ with ⟨p, hp12, hp3⟩
      exact (hsub hp12).2 hp3
    · rintro _ ⟨Q, hQ, rfl⟩
      exact ⟨Q, hQ, disjoint_sdiff_self_left⟩

/-- Threshold quorum system alias for `thresholdAccessStructure P q`. -/
abbrev thresholdQuorumSystem (P : Type*) (q : ℕ) : Set (Set P) :=
  thresholdAccessStructure P q

/-- Over a finite server set `P`, `thresholdAccessStructure P q` is a Byzantine quorum system for
`thresholdAccessStructure P f` whenever `Fintype.card P + f < 2 * q` and
`q + f ≤ Fintype.card P`. -/
theorem isByzantineQuorumSystem_thresholdAccessStructure {P : Type*} [Fintype P] {f q : ℕ}
    (hcons : Fintype.card P + f < 2 * q) (havail : q + f ≤ Fintype.card P) :
    IsByzantineQuorumSystem (thresholdAccessStructure P q) (thresholdAccessStructure P f) := by
  have hf_le : f ≤ Nat.card P := by rw [Nat.card_eq_fintype_card]; omega
  refine ⟨(isFailProneSystem_thresholdAccessStructure hf_le).nonempty, ?_, ?_⟩
  · intro F hF Q₁ hQ₁ Q₂ hQ₂ hsub
    rw [mem_thresholdAccessStructure_of_finite] at hF hQ₁ hQ₂
    have hcard_union : (Q₁ ∪ Q₂).ncard ≤ Fintype.card P := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ (Q₁ ∪ Q₂))
    have hcard_inter := Set.ncard_union_add_ncard_inter Q₁ Q₂
    have hle_F : (Q₁ ∩ Q₂).ncard ≤ F.ncard := Set.ncard_le_ncard hsub
    omega
  · intro F hF
    rw [mem_thresholdAccessStructure_of_finite] at hF
    have hcompl : q ≤ (Set.univ \ F).ncard := by
      rw [Set.ncard_sdiff (Set.subset_univ F), Set.ncard_univ, Nat.card_eq_fintype_card, hF]
      omega
    obtain ⟨Q, hQsub, hQc⟩ := Set.exists_subset_card_eq hcompl
    refine ⟨Q, mem_thresholdAccessStructure_of_finite.mpr hQc, ?_⟩
    rw [Set.disjoint_left]
    exact fun p hpF hpQ ↦ (hQsub hpQ).2 hpF

/-- Canonical asynchronous threshold Byzantine quorum system: when `3 * f < Fintype.card P`,
quorums of size `Fintype.card P - f` form a Byzantine quorum system for `f` faults. -/
theorem isByzantineQuorumSystem_threshold_sub {P : Type*} [Fintype P] {f : ℕ}
    (hf : 3 * f < Fintype.card P) :
    IsByzantineQuorumSystem (thresholdAccessStructure P (Fintype.card P - f))
      (thresholdAccessStructure P f) :=
  isByzantineQuorumSystem_thresholdAccessStructure (by omega) (by omega)

/-- Minimal-quorum-size threshold Byzantine quorum system: when `3 * f < Fintype.card P`, quorums
of size `(Fintype.card P + f + 2) / 2` form a Byzantine quorum system for `f` faults. -/
theorem isByzantineQuorumSystem_threshold_half {P : Type*} [Fintype P] {f : ℕ}
    (hf : 3 * f < Fintype.card P) :
    IsByzantineQuorumSystem (thresholdAccessStructure P ((Fintype.card P + f + 2) / 2))
      (thresholdAccessStructure P f) :=
  isByzantineQuorumSystem_thresholdAccessStructure (by omega) (by omega)

/-! ### Source discrepancy witness: disjoint availability vs. nonempty-intersection display -/

/-- Bidirectional separation between disjoint-quorum availability (`∀ F ∈ ℱ, ∃ Q ∈ 𝒬, Disjoint F Q`)
and the nonempty-intersection condition (`∀ F ∈ ℱ, ∃ Q ∈ 𝒬, (F ∩ Q).Nonempty`) on multi-quorum
systems with nonempty fault sets:
(1) on `Fin 5`, the four `3`-server subsets of `{0, 1, 2, 3}` and
`thresholdAccessStructure (Fin 5) 1` satisfy `IsByzantineQuorumSystem 𝒬 ℱ`, `∀ F ∈ ℱ, F.Nonempty`,
and `1 < 𝒬.ncard`, while `{4} ∈ ℱ` is disjoint from every quorum in `𝒬`;
(2) on `Fin 4`, `𝒬 = {{0, 1, 2}, {0, 1, 3}}` and `ℱ = {{0}, {2, 3}}` satisfy `IsAccessStructure 𝒬`,
`IsFailProneSystem ℱ`, `∀ F ∈ ℱ, F.Nonempty`, `1 < 𝒬.ncard`, consistency, and
`∀ F ∈ ℱ, ∃ Q ∈ 𝒬, (F ∩ Q).Nonempty`, while `{0} ∈ ℱ` intersects every quorum so
`IsByzantineQuorumSystem 𝒬 ℱ` fails. -/
theorem availability_nonempty_inter_discrepancy :
    (∃ 𝒬 ℱ : Set (Set (Fin 5)),
      IsAccessStructure 𝒬 ∧ IsFailProneSystem ℱ ∧ IsByzantineQuorumSystem 𝒬 ℱ ∧
        (∀ F ∈ ℱ, F.Nonempty) ∧ 1 < 𝒬.ncard ∧
        ¬ (∀ F ∈ ℱ, ∃ Q ∈ 𝒬, (F ∩ Q).Nonempty)) ∧
    (∃ 𝒬 ℱ : Set (Set (Fin 4)),
      IsAccessStructure 𝒬 ∧ IsFailProneSystem ℱ ∧
        (∀ F ∈ ℱ, F.Nonempty) ∧ 1 < 𝒬.ncard ∧
        (∀ F ∈ ℱ, ∀ Q₁ ∈ 𝒬, ∀ Q₂ ∈ 𝒬, ¬ (Q₁ ∩ Q₂ ⊆ F)) ∧
        (∀ F ∈ ℱ, ∃ Q ∈ 𝒬, (F ∩ Q).Nonempty) ∧
        ¬ IsByzantineQuorumSystem 𝒬 ℱ) := by
  constructor
  · let S : Set (Fin 5) := {0, 1, 2, 3}
    have hScard : S.ncard = 4 := by
      dsimp [S]
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
    let 𝒬 : Set (Set (Fin 5)) := {Q | Q ⊆ S ∧ Q.ncard = 3}
    let ℱ : Set (Set (Fin 5)) := thresholdAccessStructure (Fin 5) 1
    have hFPS : IsFailProneSystem ℱ :=
      isFailProneSystem_thresholdAccessStructure (by simp)
    refine ⟨𝒬, ℱ,
      fun Q₁ h₁ Q₂ h₂ hne hsub ↦
        hne (Set.eq_of_subset_of_ncard_le hsub (by have := h₁.2; have := h₂.2; omega) Q₂.toFinite),
      hFPS, ⟨hFPS.nonempty, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro F hF Q₁ h₁ Q₂ h₂ hsub
      rw [mem_thresholdAccessStructure_of_finite] at hF
      have hunion : (Q₁ ∪ Q₂).ncard ≤ 4 :=
        hScard ▸ Set.ncard_le_ncard (Set.union_subset h₁.1 h₂.1)
      have hinter := Set.ncard_union_add_ncard_inter Q₁ Q₂
      have hleF : (Q₁ ∩ Q₂).ncard ≤ F.ncard := Set.ncard_le_ncard hsub
      have h1c := h₁.2
      have h2c := h₂.2
      omega
    · intro F hF
      rw [mem_thresholdAccessStructure_of_finite] at hF
      have hsdiff : 3 ≤ (S \ F).ncard := by
        have hle : S.ncard ≤ (S \ F).ncard + F.ncard := by
          calc S.ncard = ((S \ F) ∪ (S ∩ F)).ncard := by rw [Set.sdiff_union_inter]
            _ ≤ (S \ F).ncard + (S ∩ F).ncard := Set.ncard_union_le _ _
            _ ≤ (S \ F).ncard + F.ncard :=
                Nat.add_le_add_left (Set.ncard_le_ncard Set.inter_subset_right) _
        omega
      obtain ⟨Q, hQsub, hQc⟩ := Set.exists_subset_card_eq hsdiff
      exact ⟨Q, ⟨hQsub.trans Set.sdiff_subset, hQc⟩,
        Set.disjoint_left.mpr fun x hxF hxQ ↦ (hQsub hxQ).2 hxF⟩
    · intro F hF
      rw [mem_thresholdAccessStructure_of_finite] at hF
      exact (Set.ncard_pos F.toFinite).mp (by omega)
    · let Q_a : Set (Fin 5) := {0, 1, 2}
      let Q_b : Set (Fin 5) := {0, 1, 3}
      have hQa : Q_a ∈ 𝒬 := ⟨by intro x hx; simp [Q_a, S] at hx ⊢; omega, by
        dsimp [Q_a]
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
          Set.ncard_singleton]⟩
      have hQb : Q_b ∈ 𝒬 := ⟨by intro x hx; simp [Q_b, S] at hx ⊢; omega, by
        dsimp [Q_b]
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
          Set.ncard_singleton]⟩
      have hne : Q_a ≠ Q_b := fun h ↦ by
        have hmem : (2 : Fin 5) ∈ Q_b := h ▸ by simp [Q_a]
        simp [Q_b] at hmem
      have hsub2 : ({Q_a, Q_b} : Set (Set (Fin 5))) ⊆ 𝒬 := by
        rintro Q (rfl | rfl)
        · exact hQa
        · exact hQb
      have hle2 := Set.ncard_le_ncard hsub2
      rw [Set.ncard_insert_of_notMem (by simpa using hne), Set.ncard_singleton] at hle2
      omega
    · intro hbad
      have h4 : ({4} : Set (Fin 5)) ∈ ℱ :=
        mem_thresholdAccessStructure_of_finite.mpr (Set.ncard_singleton 4)
      rcases hbad {4} h4 with ⟨Q, hQ, x, hx4, hxQ⟩
      rcases Set.mem_singleton_iff.mp hx4 with rfl
      have h4S := hQ.1 hxQ
      simp [S] at h4S
  · let Q₁ : Set (Fin 4) := {0, 1, 2}
    let Q₂ : Set (Fin 4) := {0, 1, 3}
    let 𝒬 : Set (Set (Fin 4)) := {Q₁, Q₂}
    let F₁ : Set (Fin 4) := {0}
    let F₂ : Set (Fin 4) := {2, 3}
    let ℱ : Set (Set (Fin 4)) := {F₁, F₂}
    have hneQ : Q₁ ≠ Q₂ := fun h ↦ by
      have hmem : (2 : Fin 4) ∈ Q₂ := h ▸ by simp [Q₁]
      simp [Q₂] at hmem
    refine ⟨𝒬, ℱ, ?_, ⟨?_, ⟨F₁, Or.inl rfl⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro A (rfl | rfl) B (rfl | rfl) hne hsub
      · exact hne rfl
      · have h2 : (2 : Fin 4) ∈ Q₂ := hsub (by simp [Q₁])
        simp [Q₂] at h2
      · have h3 : (3 : Fin 4) ∈ Q₁ := hsub (by simp [Q₂])
        simp [Q₁] at h3
      · exact hne rfl
    · rintro A (rfl | rfl) B (rfl | rfl) hne hsub
      · exact hne rfl
      · have h0 : (0 : Fin 4) ∈ F₂ := hsub (by simp [F₁])
        simp [F₂] at h0
      · have h2 : (2 : Fin 4) ∈ F₁ := hsub (by simp [F₂])
        simp [F₁] at h2
      · exact hne rfl
    · rintro F (rfl | rfl)
      · exact ⟨0, by simp [F₁]⟩
      · exact ⟨2, by simp [F₂]⟩
    · have hcardQ : 𝒬.ncard = 2 := by
        dsimp [𝒬]
        rw [Set.ncard_insert_of_notMem (by simpa using hneQ), Set.ncard_singleton]
      omega
    · have h0Q : ∀ Q ∈ 𝒬, (0 : Fin 4) ∈ Q := by rintro Q (rfl | rfl) <;> simp [Q₁, Q₂]
      have h1Q : ∀ Q ∈ 𝒬, (1 : Fin 4) ∈ Q := by rintro Q (rfl | rfl) <;> simp [Q₁, Q₂]
      rintro F (rfl | rfl) A hA B hB hsub
      · have h1 : (1 : Fin 4) ∈ F₁ := hsub ⟨h1Q A hA, h1Q B hB⟩
        simp [F₁] at h1
      · have h0 : (0 : Fin 4) ∈ F₂ := hsub ⟨h0Q A hA, h0Q B hB⟩
        simp [F₂] at h0
    · rintro F (rfl | rfl)
      · exact ⟨Q₁, Or.inl rfl, 0, by simp [F₁, Q₁]⟩
      · exact ⟨Q₁, Or.inl rfl, 2, by simp [F₂, Q₁]⟩
    · intro hBQS
      rcases hBQS.availability (Or.inl rfl) with ⟨Q, rfl | rfl, hdisj⟩
      · exact Set.disjoint_left.mp hdisj (by simp [F₁] : (0 : Fin 4) ∈ F₁) (by simp [Q₁])
      · exact Set.disjoint_left.mp hdisj (by simp [F₁] : (0 : Fin 4) ∈ F₁) (by simp [Q₂])

/-! ### Section 8.1: Kernels and kernel systems -/

/-- A subset `K ⊆ P` intersects all quorums in `𝒬` when `(K ∩ Q).Nonempty` for every `Q ∈ 𝒬`. -/
@[expose]
def IntersectsAllQuorums {P : Type*} (𝒬 : Set (Set P)) (K : Set P) : Prop :=
  ∀ Q ∈ 𝒬, (K ∩ Q).Nonempty

theorem intersectsAllQuorums_def {P : Type*} (𝒬 : Set (Set P)) (K : Set P) :
    IntersectsAllQuorums 𝒬 K = ∀ Q ∈ 𝒬, (K ∩ Q).Nonempty := rfl

@[simp, grind =]
theorem intersectsAllQuorums_iff {P : Type*} {𝒬 : Set (Set P)} {K : Set P} :
    IntersectsAllQuorums 𝒬 K ↔ ∀ Q ∈ 𝒬, (K ∩ Q).Nonempty := Iff.rfl

/-- `IntersectsAllQuorums 𝒬` is upward-closed under set inclusion. -/
theorem IntersectsAllQuorums.mono {P : Type*} {𝒬 : Set (Set P)} {K₁ K₂ : Set P}
    (hsub : K₁ ⊆ K₂) (hK₁ : IntersectsAllQuorums 𝒬 K₁) : IntersectsAllQuorums 𝒬 K₂ :=
  fun Q hQ ↦ (hK₁ Q hQ).mono (Set.inter_subset_inter_left Q hsub)

/-- A kernel of `𝒬` is a `⊆`-minimal subset of `P` intersecting every quorum in `𝒬`. -/
@[expose]
def IsKernel {P : Type*} (𝒬 : Set (Set P)) (K : Set P) : Prop :=
  Minimal (IntersectsAllQuorums 𝒬) K

theorem isKernel_def {P : Type*} (𝒬 : Set (Set P)) (K : Set P) :
    IsKernel 𝒬 K = Minimal (IntersectsAllQuorums 𝒬) K := rfl

@[simp]
theorem isKernel_iff {P : Type*} {𝒬 : Set (Set P)} {K : Set P} :
    IsKernel 𝒬 K ↔ Minimal (IntersectsAllQuorums 𝒬) K := Iff.rfl

/-- Characterization of `IsKernel 𝒬 K` by quorum intersection together with strict-subset
minimality: every `K' ⊂ K` is disjoint from at least one quorum `Q' ∈ 𝒬`. -/
theorem isKernel_iff_forall_ssubset {P : Type*} {𝒬 : Set (Set P)} {K : Set P} :
    IsKernel 𝒬 K ↔
      (∀ Q' ∈ 𝒬, (K ∩ Q').Nonempty) ∧ ∀ K', K' ⊂ K → ∃ Q' ∈ 𝒬, Q' ∩ K' = ∅ := by
  rw [isKernel_iff, Minimal, intersectsAllQuorums_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin K' hssub ↦ ?_, fun hss K' hK' hsub ↦ ?_⟩
  · by_contra! hall
    have hK' : IntersectsAllQuorums 𝒬 K' := fun Q' hQ' ↦ Set.inter_comm K' Q' ▸ hall Q' hQ'
    exact hssub.2 (hmin hK' hssub.1)
  · by_contra hnot
    rcases hss K' ⟨hsub, hnot⟩ with ⟨Q', hQ', hEmpty⟩
    exact (Set.nonempty_iff_ne_empty.mp (hK' Q' hQ')) (Set.inter_comm K' Q' ▸ hEmpty)

/-- The kernel system `𝓚` of `𝒬`, consisting of all kernels of `𝒬`. -/
@[expose]
def kernelSystem {P : Type*} (𝒬 : Set (Set P)) : Set (Set P) :=
  {K | IsKernel 𝒬 K}

@[simp]
theorem mem_kernelSystem {P : Type*} {𝒬 : Set (Set P)} {K : Set P} :
    K ∈ kernelSystem 𝒬 ↔ IsKernel 𝒬 K := Iff.rfl

/-- Every kernel in `kernelSystem 𝒬` intersects every quorum in `𝒬`. -/
theorem intersectsAllQuorums_of_mem_kernelSystem {P : Type*} {𝒬 : Set (Set P)} {K : Set P}
    (hK : K ∈ kernelSystem 𝒬) : IntersectsAllQuorums 𝒬 K := hK.prop

/-- The kernel system `kernelSystem 𝒬` is an access structure (`⊆`-antichain). -/
theorem isAccessStructure_kernelSystem {P : Type*} (𝒬 : Set (Set P)) :
    IsAccessStructure (kernelSystem 𝒬) :=
  fun _ h₁ _ h₂ hne hsub ↦ hne (hsub.antisymm (h₂.2 h₁.prop hsub))

/-- Over a finite server set `P`, a set `S ⊆ P` intersects all quorums in `𝒬` iff `S` contains a
kernel in `kernelSystem 𝒬`. -/
theorem intersectsAllQuorums_iff_satisfiesAccessStructure {P : Type*} [Finite P]
    {𝒬 : Set (Set P)} {S : Set P} :
    IntersectsAllQuorums 𝒬 S ↔ SatisfiesAccessStructure (kernelSystem 𝒬) S := by
  refine ⟨fun hS ↦ ?_, fun ⟨K, hK, hKS⟩ ↦ hK.prop.mono hKS⟩
  have : WellFoundedLT (Set P) := Finite.to_wellFoundedLT
  rcases exists_minimal_le_of_wellFoundedLT (IntersectsAllQuorums 𝒬) S hS with ⟨K, hKS, hMin⟩
  exact ⟨K, hMin, hKS⟩

/-- In any Byzantine quorum system over a finite server set `P`, every quorum `Q ∈ 𝒬` contains a
kernel `K ∈ kernelSystem 𝒬`. -/
theorem exists_kernel_subset_of_mem_quorum {P : Type*} [Finite P] {𝒬 ℱ : Set (Set P)}
    (hBQS : IsByzantineQuorumSystem 𝒬 ℱ) {Q : Set P} (hQ : Q ∈ 𝒬) :
    ∃ K ∈ kernelSystem 𝒬, K ⊆ Q := by
  rw [← satisfiesAccessStructure_iff, ← intersectsAllQuorums_iff_satisfiesAccessStructure]
  rcases hBQS.failProne_nonempty with ⟨F, hF⟩
  intro Q' hQ'
  rw [Set.nonempty_iff_ne_empty]
  intro hEmpty
  exact hBQS.consistency hF hQ hQ' (hEmpty ▸ Set.empty_subset F)

/-- Every kernel of a Byzantine quorum system contains at least one honest server outside any
admissible fault set `B`. -/
theorem exists_honest_of_mem_kernel {P : Type*} {𝒬 ℱ : Set (Set P)}
    (hBQS : IsByzantineQuorumSystem 𝒬 ℱ) {B K : Set P}
    (hB : IsAdmissibleFaultSet ℱ B) (hK : K ∈ kernelSystem 𝒬) :
    ∃ p ∈ K, p ∉ B := by
  rcases hBQS.exists_quorum_disjoint hB with ⟨Q, hQ, hdisj⟩
  rcases hK.prop Q hQ with ⟨p, hpK, hpQ⟩
  exact ⟨p, hpK, fun hpB ↦ Set.disjoint_left.mp hdisj hpB hpQ⟩

/-- Over a finite server set `P`, the kernel system of any Byzantine quorum system is a nontrivial
access structure. -/
theorem isNontrivialAccessStructure_kernelSystem {P : Type*} [Finite P] {𝒬 ℱ : Set (Set P)}
    (hBQS : IsByzantineQuorumSystem 𝒬 ℱ) :
    IsNontrivialAccessStructure (kernelSystem 𝒬) := by
  refine ⟨isAccessStructure_kernelSystem 𝒬, ?_, fun hEmpty ↦ ?_⟩
  · rcases hBQS.quorum_nonempty with ⟨Q, hQ⟩
    rcases exists_kernel_subset_of_mem_quorum hBQS hQ with ⟨K, hK, _⟩
    exact ⟨K, hK⟩
  · rcases hBQS.quorum_nonempty with ⟨Q, hQ⟩
    rcases hEmpty.prop Q hQ with ⟨p, hp, _⟩
    exact hp

/-- If an `[m, k]`-linear monotone erasure code `C` over a finite server set `P` is complete for
`kernelSystem 𝒬` in a Byzantine quorum system, then every quorum-intersecting set (and in
particular every quorum in `𝒬`) is sufficient for `C`. -/
theorem LinearMonotoneErasureCode.isSufficient_of_intersectsAllQuorums {F P : Type*} [Field F]
    [Finite P] {k m : ℕ} {𝒬 : Set (Set P)} (C : LinearMonotoneErasureCode F P k m)
    (hcomp : C.IsComplete (kernelSystem 𝒬)) {S : Set P} (hS : IntersectsAllQuorums 𝒬 S) :
    C.IsSufficient S := by
  rcases intersectsAllQuorums_iff_satisfiesAccessStructure.mp hS with ⟨K, hK, hKS⟩
  exact LinearMonotoneErasureCode.IsSufficient.mono hKS
    ((C.isComplete_iff_forall_isSufficient _).mp hcomp K hK)

/-- Completeness of a linear monotone erasure code `C` for `kernelSystem 𝒬` implies completeness
for `𝒬` in any Byzantine quorum system over a finite server set `P`. -/
theorem LinearMonotoneErasureCode.isComplete_quorum_of_kernelSystem {F P : Type*} [Field F]
    [Finite P] {k m : ℕ} {𝒬 ℱ : Set (Set P)} (hBQS : IsByzantineQuorumSystem 𝒬 ℱ)
    (C : LinearMonotoneErasureCode F P k m) (hcomp : C.IsComplete (kernelSystem 𝒬)) :
    C.IsComplete 𝒬 := by
  rw [C.isComplete_iff_forall_isSufficient]
  intro Q hQ
  rcases exists_kernel_subset_of_mem_quorum hBQS hQ with ⟨K, hK, hKQ⟩
  exact LinearMonotoneErasureCode.IsSufficient.mono hKQ
    ((C.isComplete_iff_forall_isSufficient _).mp hcomp K hK)

/-- Over a finite server set `P` with `q ≤ Fintype.card P`, `K ⊆ P` intersects all `q`-server
quorums iff `Fintype.card P + 1 - q ≤ K.ncard`. -/
theorem intersectsAllQuorums_thresholdAccessStructure_iff {P : Type*} [Fintype P] {q : ℕ}
    (hqn : q ≤ Fintype.card P) {K : Set P} :
    IntersectsAllQuorums (thresholdAccessStructure P q) K ↔
      Fintype.card P + 1 - q ≤ K.ncard := by
  have hK_le : K.ncard ≤ Fintype.card P := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ K)
  refine ⟨fun hInt ↦ ?_, fun hcard Q hQ ↦ ?_⟩
  · by_contra! hlt
    have hcompl : q ≤ (Set.univ \ K).ncard := by
      rw [Set.ncard_sdiff (Set.subset_univ K), Set.ncard_univ, Nat.card_eq_fintype_card]
      omega
    obtain ⟨Q, hQsub, hQc⟩ := Set.exists_subset_card_eq hcompl
    rcases hInt Q (mem_thresholdAccessStructure_of_finite.mpr hQc) with ⟨p, hpK, hpQ⟩
    exact (hQsub hpQ).2 hpK
  · rw [mem_thresholdAccessStructure_of_finite] at hQ
    have hunion : (K ∪ Q).ncard ≤ Fintype.card P := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ (K ∪ Q))
    have hinter := Set.ncard_union_add_ncard_inter K Q
    exact (Set.ncard_pos (K ∩ Q).toFinite).mp (by omega)

/-- Closed-form kernel system of a threshold quorum system: for `q ≤ Fintype.card P`,
`kernelSystem (thresholdAccessStructure P q) =
thresholdAccessStructure P (Fintype.card P + 1 - q)`. -/
theorem kernelSystem_thresholdAccessStructure {P : Type*} [Fintype P] {q : ℕ}
    (hqn : q ≤ Fintype.card P) :
    kernelSystem (thresholdAccessStructure P q) =
      thresholdAccessStructure P (Fintype.card P + 1 - q) := by
  ext K
  simp only [mem_kernelSystem, isKernel_iff, Minimal,
    intersectsAllQuorums_thresholdAccessStructure_iff hqn,
    mem_thresholdAccessStructure_of_finite]
  refine ⟨fun ⟨hle, hmin⟩ ↦ le_antisymm ?_ hle, fun hEq ↦ ⟨hEq.ge, fun K' hle' hsub ↦ ?_⟩⟩
  · obtain ⟨K', hK'sub, hK'c⟩ := Set.exists_subset_card_eq hle
    exact hK'c ▸ Set.ncard_le_ncard (hmin hK'c.ge hK'sub)
  · exact (Set.eq_of_subset_of_ncard_le hsub (hEq ▸ hle') K.toFinite).symm.subset

/-! ### Section 8.1: Reliable sets and reliable systems -/

/-- A subset `R ⊆ P` is a reliable set for `(𝒬, ℱ)` when removing any faulty set `F ∈ ℱ` from `R`
still leaves a kernel `K ∈ kernelSystem 𝒬` inside `R \ F`. -/
@[expose]
def IsReliableSet {P : Type*} (𝒬 ℱ : Set (Set P)) (R : Set P) : Prop :=
  ∀ F ∈ ℱ, ∃ K ∈ kernelSystem 𝒬, K ⊆ R \ F

theorem isReliableSet_def {P : Type*} (𝒬 ℱ : Set (Set P)) (R : Set P) :
    IsReliableSet 𝒬 ℱ R = ∀ F ∈ ℱ, ∃ K ∈ kernelSystem 𝒬, K ⊆ R \ F := rfl

@[simp, grind =]
theorem isReliableSet_iff {P : Type*} {𝒬 ℱ : Set (Set P)} {R : Set P} :
    IsReliableSet 𝒬 ℱ R ↔ ∀ F ∈ ℱ, ∃ K ∈ kernelSystem 𝒬, K ⊆ R \ F := Iff.rfl

/-- Equivalent disjointness formulation of `IsReliableSet`: for every `F ∈ ℱ`, `R` contains a
kernel `K ∈ kernelSystem 𝒬` disjoint from `F`. -/
theorem isReliableSet_iff_disjoint {P : Type*} {𝒬 ℱ : Set (Set P)} {R : Set P} :
    IsReliableSet 𝒬 ℱ R ↔ ∀ F ∈ ℱ, ∃ K ∈ kernelSystem 𝒬, K ⊆ R ∧ Disjoint K F := by
  simp [IsReliableSet, Set.subset_sdiff]

/-- Every reliable set `R` retains a kernel of honest servers `K ⊆ R \ B` after removing any
admissible fault set `B`. -/
theorem IsReliableSet.exists_kernel_subset_diff {P : Type*} {𝒬 ℱ : Set (Set P)} {R B : Set P}
    (hR : IsReliableSet 𝒬 ℱ R) (hB : IsAdmissibleFaultSet ℱ B) :
    ∃ K ∈ kernelSystem 𝒬, K ⊆ R \ B := by
  rcases hB with ⟨F, hF, hBF⟩
  rcases hR F hF with ⟨K, hK, hKsub⟩
  exact ⟨K, hK, hKsub.trans (Set.sdiff_subset_sdiff_right hBF)⟩

/-- Reliability is upward-closed under set inclusion. -/
theorem IsReliableSet.mono {P : Type*} {𝒬 ℱ : Set (Set P)} {R₁ R₂ : Set P}
    (hsub : R₁ ⊆ R₂) (hR₁ : IsReliableSet 𝒬 ℱ R₁) : IsReliableSet 𝒬 ℱ R₂ := by
  intro F hF
  rcases hR₁ F hF with ⟨K, hK, hKR₁⟩
  exact ⟨K, hK, hKR₁.trans (Set.sdiff_subset_sdiff_left hsub)⟩

/-- Collection of all reliable sets for `(𝒬, ℱ)`. -/
@[expose]
def reliableSets {P : Type*} (𝒬 ℱ : Set (Set P)) : Set (Set P) :=
  {R | IsReliableSet 𝒬 ℱ R}

@[simp]
theorem mem_reliableSets {P : Type*} {𝒬 ℱ : Set (Set P)} {R : Set P} :
    R ∈ reliableSets 𝒬 ℱ ↔ IsReliableSet 𝒬 ℱ R := Iff.rfl

/-- Access structure of `⊆`-minimal reliable sets for `(𝒬, ℱ)`. -/
@[expose]
def minimalReliableSystem {P : Type*} (𝒬 ℱ : Set (Set P)) : Set (Set P) :=
  {R | Minimal (IsReliableSet 𝒬 ℱ) R}

@[simp]
theorem mem_minimalReliableSystem {P : Type*} {𝒬 ℱ : Set (Set P)} {R : Set P} :
    R ∈ minimalReliableSystem 𝒬 ℱ ↔ Minimal (IsReliableSet 𝒬 ℱ) R := Iff.rfl

/-- `minimalReliableSystem 𝒬 ℱ` is an access structure (`⊆`-antichain). -/
theorem isAccessStructure_minimalReliableSystem {P : Type*} (𝒬 ℱ : Set (Set P)) :
    IsAccessStructure (minimalReliableSystem 𝒬 ℱ) :=
  fun _ h₁ _ h₂ hne hsub ↦ hne (hsub.antisymm (h₂.2 h₁.prop hsub))

/-- Over a finite server set `P`, `R` is a reliable set iff `R` satisfies
`minimalReliableSystem 𝒬 ℱ`. -/
theorem isReliableSet_iff_satisfiesAccessStructure {P : Type*} [Finite P]
    {𝒬 ℱ : Set (Set P)} {R : Set P} :
    IsReliableSet 𝒬 ℱ R ↔ SatisfiesAccessStructure (minimalReliableSystem 𝒬 ℱ) R := by
  refine ⟨fun hR ↦ ?_, fun ⟨M, hM, hMR⟩ ↦ hM.prop.mono hMR⟩
  have : WellFoundedLT (Set P) := Finite.to_wellFoundedLT
  rcases exists_minimal_le_of_wellFoundedLT (IsReliableSet 𝒬 ℱ) R hR with ⟨M, hMR, hMin⟩
  exact ⟨M, hMin, hMR⟩

/-- Every quorum in a Byzantine quorum system over a finite server set `P` is a reliable set. -/
theorem isReliableSet_of_mem_quorum {P : Type*} [Finite P] {𝒬 ℱ : Set (Set P)}
    (hBQS : IsByzantineQuorumSystem 𝒬 ℱ) {Q : Set P} (hQ : Q ∈ 𝒬) :
    IsReliableSet 𝒬 ℱ Q := by
  intro F hF
  rw [← satisfiesAccessStructure_iff, ← intersectsAllQuorums_iff_satisfiesAccessStructure]
  intro Q' hQ'
  have hnot := hBQS.consistency hF hQ hQ'
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨p, ⟨hpQ, hpQ'⟩, hpF⟩
  exact ⟨p, ⟨hpQ, hpF⟩, hpQ'⟩

/-- For any admissible fault set `B` in a Byzantine quorum system over a finite server set `P`,
the set `Set.univ \ B` of all honest servers is a reliable set. -/
theorem isReliableSet_compl_of_subset {P : Type*} [Finite P] {𝒬 ℱ : Set (Set P)}
    (hBQS : IsByzantineQuorumSystem 𝒬 ℱ) {B : Set P} (hB : IsAdmissibleFaultSet ℱ B) :
    IsReliableSet 𝒬 ℱ (Set.univ \ B) := by
  rcases hBQS.exists_quorum_disjoint hB with ⟨Q, hQ, hdisj⟩
  have hQsub : Q ⊆ Set.univ \ B :=
    fun p hpQ ↦ ⟨trivial, fun hpB ↦ Set.disjoint_left.mp hdisj hpB hpQ⟩
  exact (isReliableSet_of_mem_quorum hBQS hQ).mono hQsub

/-- The full server set `Set.univ` is a reliable set in any Byzantine quorum system over finite
`P`. -/
theorem isReliableSet_univ {P : Type*} [Finite P] {𝒬 ℱ : Set (Set P)}
    (hBQS : IsByzantineQuorumSystem 𝒬 ℱ) : IsReliableSet 𝒬 ℱ Set.univ := by
  simpa using isReliableSet_compl_of_subset hBQS
    (isAdmissibleFaultSet_empty hBQS.failProne_nonempty)

/-- In any Byzantine quorum system over a finite server set `P`, every faulty set `F ∈ ℱ` admits a
disjoint kernel `K ∈ kernelSystem 𝒬`. -/
theorem exists_kernel_disjoint {P : Type*} [Finite P] {𝒬 ℱ : Set (Set P)}
    (hBQS : IsByzantineQuorumSystem 𝒬 ℱ) {F : Set P} (hF : F ∈ ℱ) :
    ∃ K ∈ kernelSystem 𝒬, Disjoint K F := by
  rcases hBQS.availability hF with ⟨Q, hQ, hdisj⟩
  rcases exists_kernel_subset_of_mem_quorum hBQS hQ with ⟨K, hK, hKQ⟩
  exact ⟨K, hK, Set.disjoint_of_subset_left hKQ hdisj.symm⟩

/-- Union-of-kernels reliability construction: if `K_of F hF` is a kernel disjoint from `F` for
each `F ∈ ℱ`, then `⋃ F ∈ ℱ, K_of F hF` is a reliable set. -/
theorem isReliableSet_biUnion_kernels {P : Type*} {𝒬 ℱ : Set (Set P)}
    (K_of : ∀ F ∈ ℱ, Set P)
    (hK : ∀ F (hF : F ∈ ℱ), K_of F hF ∈ kernelSystem 𝒬 ∧ Disjoint (K_of F hF) F) :
    IsReliableSet 𝒬 ℱ (⋃ F, ⋃ hF : F ∈ ℱ, K_of F hF) := by
  rw [isReliableSet_iff_disjoint]
  intro F hF
  refine ⟨K_of F hF, (hK F hF).1, ?_, (hK F hF).2⟩
  exact fun p hp ↦ Set.mem_iUnion₂.mpr ⟨F, hF, hp⟩

/-- Over a finite server set `P`, `minimalReliableSystem 𝒬 ℱ` is a nontrivial access structure for
every Byzantine quorum system `(𝒬, ℱ)`. -/
theorem isNontrivialAccessStructure_minimalReliableSystem {P : Type*} [Finite P]
    {𝒬 ℱ : Set (Set P)} (hBQS : IsByzantineQuorumSystem 𝒬 ℱ) :
    IsNontrivialAccessStructure (minimalReliableSystem 𝒬 ℱ) := by
  refine ⟨isAccessStructure_minimalReliableSystem 𝒬 ℱ, ?_, fun hEmpty ↦ ?_⟩
  · rcases isReliableSet_iff_satisfiesAccessStructure.mp (isReliableSet_univ hBQS) with
      ⟨M, hM, _⟩
    exact ⟨M, hM⟩
  · rcases hBQS.failProne_nonempty with ⟨F, hF⟩
    rcases hEmpty.prop F hF with ⟨K, hK, hKsub⟩
    have hKempty : K = ∅ := Set.eq_empty_of_subset (hKsub.trans Set.sdiff_subset) rfl
    exact (isNontrivialAccessStructure_kernelSystem hBQS).empty_notMem (hKempty ▸ hK)

/-- Threshold characterization of reliable sets: over `Fintype P` with `q ≤ Fintype.card P` and
`f < q`, `R` is reliable for `(thresholdAccessStructure P q, thresholdAccessStructure P f)` iff
`Fintype.card P + 1 - q + f ≤ R.ncard`. -/
theorem isReliableSet_thresholdAccessStructure_iff {P : Type*} [Fintype P] {f q : ℕ}
    (hqn : q ≤ Fintype.card P) (hfq : f < q) {R : Set P} :
    IsReliableSet (thresholdAccessStructure P q) (thresholdAccessStructure P f) R ↔
      Fintype.card P + 1 - q + f ≤ R.ncard := by
  rw [IsReliableSet, kernelSystem_thresholdAccessStructure hqn]
  set k_ker := Fintype.card P + 1 - q
  have hk_pos : 1 ≤ k_ker := by omega
  have hf_le_n : f ≤ Fintype.card P := by omega
  refine ⟨fun hRel ↦ ?_, fun hcard F hF ↦ ?_⟩
  · by_contra! hlt
    by_cases hfR : f ≤ R.ncard
    · obtain ⟨F, hFR, hFc⟩ := Set.exists_subset_card_eq hfR
      rcases hRel F (mem_thresholdAccessStructure_of_finite.mpr hFc) with ⟨K, hK, hKsub⟩
      rw [mem_thresholdAccessStructure_of_finite] at hK
      have hdiff : (R \ F).ncard = R.ncard - f := by
        rw [Set.ncard_sdiff hFR, hFc]
      have hle := Set.ncard_le_ncard hKsub
      omega
    · push Not at hfR
      have hcompl : f - R.ncard ≤ (Set.univ \ R).ncard := by
        rw [Set.ncard_sdiff (Set.subset_univ R), Set.ncard_univ, Nat.card_eq_fintype_card]
        omega
      obtain ⟨E, hEsub, hEc⟩ := Set.exists_subset_card_eq hcompl
      have hdisj : Disjoint R E := Set.disjoint_left.mpr fun p hpR hpE ↦ (hEsub hpE).2 hpR
      have hFc : (R ∪ E).ncard = f := by
        rw [Set.ncard_union_eq hdisj, hEc]
        omega
      rcases hRel (R ∪ E) (mem_thresholdAccessStructure_of_finite.mpr hFc) with ⟨K, hK, hKsub⟩
      rw [mem_thresholdAccessStructure_of_finite] at hK
      have hEmpty : R \ (R ∪ E) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx.2 (Or.inl hx.1)
      rw [hEmpty] at hKsub
      have hK0 : K.ncard = 0 := by rw [Set.eq_empty_of_subset hKsub rfl, Set.ncard_empty]
      omega
  · rw [mem_thresholdAccessStructure_of_finite] at hF
    have hdiff : k_ker ≤ (R \ F).ncard := by
      have hle : R.ncard ≤ (R \ F).ncard + F.ncard := by
        calc R.ncard = ((R \ F) ∪ (R ∩ F)).ncard := by rw [Set.sdiff_union_inter]
          _ ≤ (R \ F).ncard + (R ∩ F).ncard := Set.ncard_union_le (R \ F) (R ∩ F)
          _ ≤ (R \ F).ncard + F.ncard :=
              Nat.add_le_add_left (Set.ncard_le_ncard Set.inter_subset_right) _
      omega
    obtain ⟨K, hKsub, hKc⟩ := Set.exists_subset_card_eq hdiff
    exact ⟨K, mem_thresholdAccessStructure_of_finite.mpr hKc, hKsub⟩

/-- Closed-form minimal reliable system of a threshold quorum system: for `q ≤ Fintype.card P` and
`f < q`, `minimalReliableSystem (thresholdAccessStructure P q) (thresholdAccessStructure P f) =
thresholdAccessStructure P (Fintype.card P + 1 - q + f)`. -/
theorem minimalReliableSystem_thresholdAccessStructure {P : Type*} [Fintype P] {f q : ℕ}
    (hqn : q ≤ Fintype.card P) (hfq : f < q) :
    minimalReliableSystem (thresholdAccessStructure P q) (thresholdAccessStructure P f) =
      thresholdAccessStructure P (Fintype.card P + 1 - q + f) := by
  ext R
  simp only [mem_minimalReliableSystem, Minimal,
    isReliableSet_thresholdAccessStructure_iff hqn hfq,
    mem_thresholdAccessStructure_of_finite]
  refine ⟨fun ⟨hle, hmin⟩ ↦ le_antisymm ?_ hle, fun hEq ↦ ⟨hEq.ge, fun R' hle' hsub ↦ ?_⟩⟩
  · obtain ⟨R', hR'sub, hR'c⟩ := Set.exists_subset_card_eq hle
    exact hR'c ▸ Set.ncard_le_ncard (hmin hR'c.ge hR'sub)
  · exact (Set.eq_of_subset_of_ncard_le hsub (hEq ▸ hle') R.toFinite).symm.subset

/-- Explicit separation on `n = 10` servers with `f = 1` fault (`𝒬 = thresholdAccessStructure
(Fin 10) 9`, `ℱ = canonicalFailProne 𝒬 = thresholdAccessStructure (Fin 10) 1`): `kernelSystem 𝒬`
consists of `2`-server sets, `minimalReliableSystem 𝒬 ℱ` consists of `3`-server sets, and the
`3`-server set `{0, 1, 2}` is a minimal reliable set that neither belongs to `𝒬` nor contains any
quorum in `𝒬`. -/
theorem exists_reliableSet_not_quorum_fin10 :
    let 𝒬 := thresholdAccessStructure (Fin 10) 9
    let ℱ := thresholdAccessStructure (Fin 10) 1
    let R : Set (Fin 10) := {0, 1, 2}
    canonicalFailProne 𝒬 = ℱ ∧
      IsByzantineQuorumSystem 𝒬 ℱ ∧
      kernelSystem 𝒬 = thresholdAccessStructure (Fin 10) 2 ∧
      minimalReliableSystem 𝒬 ℱ = thresholdAccessStructure (Fin 10) 3 ∧
      R ∈ minimalReliableSystem 𝒬 ℱ ∧
      IsReliableSet 𝒬 ℱ R ∧
      R ∉ 𝒬 ∧
      ¬ SatisfiesAccessStructure 𝒬 R := by
  dsimp only
  have hcard10 : Nat.card (Fin 10) = 10 := by simp
  have hcanon : canonicalFailProne (thresholdAccessStructure (Fin 10) 9) =
      thresholdAccessStructure (Fin 10) 1 := by
    simpa [hcard10] using
      canonicalFailProne_thresholdAccessStructure (P := Fin 10) (q := 9) (by omega)
  have hBQS : IsByzantineQuorumSystem (thresholdAccessStructure (Fin 10) 9)
      (thresholdAccessStructure (Fin 10) 1) :=
    isByzantineQuorumSystem_thresholdAccessStructure (by decide) (by decide)
  have hKer : kernelSystem (thresholdAccessStructure (Fin 10) 9) =
      thresholdAccessStructure (Fin 10) 2 := by
    simpa using kernelSystem_thresholdAccessStructure (P := Fin 10) (q := 9) (by decide)
  have hRel : minimalReliableSystem (thresholdAccessStructure (Fin 10) 9)
      (thresholdAccessStructure (Fin 10) 1) = thresholdAccessStructure (Fin 10) 3 := by
    simpa using minimalReliableSystem_thresholdAccessStructure (P := Fin 10) (f := 1) (q := 9)
      (by decide) (by decide)
  have hRcard : ({0, 1, 2} : Set (Fin 10)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]
  have hRmem : ({0, 1, 2} : Set (Fin 10)) ∈
      minimalReliableSystem (thresholdAccessStructure (Fin 10) 9)
        (thresholdAccessStructure (Fin 10) 1) := by
    rw [hRel, mem_thresholdAccessStructure_of_finite]
    exact hRcard
  refine ⟨hcanon, hBQS, hKer, hRel, hRmem, hRmem.prop, ?_, ?_⟩
  · rw [mem_thresholdAccessStructure_of_finite, hRcard]
    omega
  · rintro ⟨Q, hQ, hQR⟩
    rw [mem_thresholdAccessStructure_of_finite] at hQ
    have hle := Set.ncard_le_ncard hQR
    omega

end Papers.arxiv_2605_22426
