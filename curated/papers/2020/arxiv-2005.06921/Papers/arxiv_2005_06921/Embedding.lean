module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myna Vajha, Vinayak Ramkumar, Mayank
   Jhamtani, P. Vijay Kumar, "On the Performance Analysis of Streaming Codes over the
   Gilbert-Elliott Channel", arXiv:2005.06921 (v1), https://arxiv.org/abs/2005.06921v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06921.Defs
public import PaperLib.InformationTheory.Coding.StreamingCode.DiagonalEmbedding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Embedded Scalar Codes, Horizontal Embedding, and Diagonal Embedding (`arXiv:2005.06921v1`)

Formalization of Sections 2.2–2.3 of Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani, and P. Vijay
Kumar, *On the Performance Analysis of Streaming Codes over the Gilbert-Elliott Channel*
(`arXiv:2005.06921v1`, `GE_rev_v11_full.tex`, lines 212–275):

- **Embedded scalar codes (ESC)**: `IsEmbeddedScalarCode`, `IsBlockDelayRecoverable`,
  `isSubsetRecoverableFromCompl_of_isBlockDelayRecoverable`, AEP equivalence
  `isEmbeddedScalarCode_iff_forall_isAEP_blockDelayRecoverable`, and bridge
  `isEmbeddedScalarCode_iff_isScalarStreamingRecoverable` to `IsScalarStreamingRecoverable`.
- **Horizontal embedding (HE)**: `horizontalEmbedBlock`, `horizontalEmbedStream`,
  `horizontalEmbedStream_block_eq`, `horizontalEmbedBlock_recoverable_iff`,
  `horizontalEmbedBlock_delayRecoverable_iff`, `horizontalEmbedBlock_msg_delayRecoverable_iff`,
  and `bep_horizontalEmbedBlock_eq_escBlockErasureProb`.
- **Diagonal embedding (DE) PEP bound (`\eqref{eq:aep_bound}`)**: `sliceErasure`,
  `measurable_sliceErasure`, `stationaryProcessLaw_map_sliceErasure`,
  `dePacketRecoveryFailureEvent`, `diagonalEmbed_recover_of_notMem_dePacketRecoveryFailureEvent`,
  `diagonalEmbed_pep_le_mul_escBlockErasureProb`, and
  `diagonalEmbed_actualPEP_le_mul_escBlockErasureProb`.

## Source correspondence

In `GE_rev_v11_full.tex` (up to `\end{document}` at line 787):
- Sec. 2.2 (lines 215–221): `IsEmbeddedScalarCode`, `IsBlockDelayRecoverable`,
  `isSubsetRecoverableFromCompl_of_isBlockDelayRecoverable`,
  `isEmbeddedScalarCode_iff_forall_isAEP_blockDelayRecoverable`,
  `isEmbeddedScalarCode_iff_isScalarStreamingRecoverable`.
- Sec. 2.3 (lines 233–235, 247–249, Fig. 2(b)): `horizontalEmbedBlock`, `horizontalEmbedStream`,
  `horizontalEmbedBlock_recoverable_iff`, `horizontalEmbedBlock_delayRecoverable_iff`,
  `bep_horizontalEmbedBlock_eq_escBlockErasureProb`.
- Sec. 2.3 (`\eqref{eq:aep_bound}`, lines 257–268, Fig. 3): `sliceErasure`,
  `stationaryProcessLaw_map_sliceErasure`, `dePacketRecoveryFailureEvent`,
  `diagonalEmbed_recover_of_notMem_dePacketRecoveryFailureEvent`,
  `diagonalEmbed_pep_le_mul_escBlockErasureProb`,
  `diagonalEmbed_actualPEP_le_mul_escBlockErasureProb`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_06921

open scoped BigOperators ENNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory Set
open PaperLib.InformationTheory

/-! ### 1. Embedded scalar codes (ESC) and sequential delay-`τ` recovery -/

section EmbeddedScalarCode

/-- An `[n, k]` scalar linear code `C` is an `(a, b, τ)` **Embedded Scalar Code** (ESC) if for
every coordinate `i : Fin n` and every future erasure set `E ⊆ {j | i.1 ≤ j.1}` with `i ∈ E`
satisfying either `E.ncard ≤ a` or a burst bound `∃ s₀, E ⊆ {j | s₀ ≤ j.1 ∧ j.1 < s₀ + b}`,
symbol `c_i` is recoverable from `{j | j.1 < i.1} ∪ ({j | j.1 ≤ i.1 + τ} \ E)`. -/
def IsEmbeddedScalarCode (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ E : Set (Fin n),
    i ∈ E → (∀ j ∈ E, i.1 ≤ j.1) →
    (E.ncard ≤ a ∨ ∃ s₀ : ℕ, E ⊆ {j : Fin n | s₀ ≤ j.1 ∧ j.1 < s₀ + b}) →
    IsCoordRecoverableFrom C i {j : Fin n | j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ j ∉ E)}

/-- Definitional unfolding of `IsEmbeddedScalarCode`. -/
lemma isEmbeddedScalarCode_def (a b τ : ℕ) {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsEmbeddedScalarCode a b τ C =
      ∀ i : Fin n, ∀ E : Set (Fin n),
        i ∈ E → (∀ j ∈ E, i.1 ≤ j.1) →
        (E.ncard ≤ a ∨ ∃ s₀ : ℕ, E ⊆ {j : Fin n | s₀ ≤ j.1 ∧ j.1 < s₀ + b}) →
        IsCoordRecoverableFrom C i {j : Fin n | j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ j ∉ E)} := by
  rfl

/-- A linear block code `C` sequentially recovers erasure pattern `e : Fin n → Fin 2` with delay
`τ` (`IsBlockDelayRecoverable C τ e`) if every symbol `c_i` is recoverable from previously
recovered symbols `{j | j.1 < i.1}` and non-erased symbols `{j | j.1 ≤ i.1 + τ ∧ e j ≠ 1}`. -/
def IsBlockDelayRecoverable {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (τ : ℕ) (e : Fin n → Fin 2) : Prop :=
  ∀ i : Fin n, IsCoordRecoverableFrom C i {j : Fin n | j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ e j ≠ 1)}

/-- Definitional unfolding of `IsBlockDelayRecoverable`. -/
lemma isBlockDelayRecoverable_def {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (τ : ℕ) (e : Fin n → Fin 2) :
    IsBlockDelayRecoverable C τ e =
      ∀ i : Fin n,
        IsCoordRecoverableFrom C i {j : Fin n | j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ e j ≠ 1)} := by
  rfl

/-- Sequential delay-`τ` recoverability against `e` implies full block recoverability of
`erasureSupport e` from its complement (`erasureSupport e`)ᶜ. -/
theorem isSubsetRecoverableFromCompl_of_isBlockDelayRecoverable {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {τ : ℕ} {e : Fin n → Fin 2}
    (h : IsBlockDelayRecoverable C τ e) :
    IsSubsetRecoverableFromCompl C (erasureSupport e) := by
  rw [isSubsetRecoverableFromCompl_iff_ker]
  intro c hc hcompl
  have hzero : ∀ k : ℕ, ∀ hk : k < n, c ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      refine (h ⟨k, hk⟩).eq_zero hc fun j hj ↦ ?_
      rcases hj with hj_lt | ⟨_, hj_ne⟩
      · exact ih j.1 hj_lt j.2
      · exact hcompl j fun hjE ↦ hj_ne ((mem_erasureSupport_iff e j).mp hjE)
  ext i
  exact hzero i.1 i.2

/-- Equivalence between `IsEmbeddedScalarCode a b τ C` and sequential delay-`τ` recovery over all
admissible erasure patterns `isAEP a b τ e` (lines 216–220) when `τ + 1 ≤ n`. -/
theorem isEmbeddedScalarCode_iff_forall_isAEP_blockDelayRecoverable {F : Type*} [Field F]
    {a b τ n : ℕ} (hn : τ + 1 ≤ n) (C : TauCeti.LinearCode F (Fin n)) :
    IsEmbeddedScalarCode a b τ C ↔
      ∀ e : Fin n → Fin 2, isAEP a b τ e → IsBlockDelayRecoverable C τ e := by
  classical
  constructor
  · intro hESC e he i
    rw [isAEP_def] at he
    by_cases hei : e i = 1
    · let s : ℕ := if i.1 + τ < n then i.1 else n - (τ + 1)
      have hs_lt : s + τ < n := by dsimp only [s]; split_ifs <;> omega
      have hsi : s ≤ i.1 := by dsimp only [s]; split_ifs <;> omega
      have his : ∀ j : Fin n, j.1 ≤ i.1 + τ → j.1 < s + τ + 1 := by
        intro j hj; dsimp only [s]; split_ifs <;> have := j.2 <;> omega
      let E : Set (Fin n) := {j : Fin n | i.1 ≤ j.1 ∧ j.1 ≤ i.1 + τ ∧ e j = 1}
      have hcond : E.ncard ≤ a ∨ ∃ s₀ : ℕ, E ⊆ {j : Fin n | s₀ ≤ j.1 ∧ j.1 < s₀ + b} := by
        rcases he s hs_lt with hwt | hsp
        · left
          have hsub : E ⊆ (windowErasureFinset e s (s + τ + 1) : Set (Fin n)) := fun j hj ↦
            (mem_windowErasureFinset_iff e s (s + τ + 1) j).mpr
              ⟨hsi.trans hj.1, his j hj.2.1, hj.2.2⟩
          have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          rw [Set.ncard_coe_finset, ← windowWeight_def] at hcard
          exact hcard.trans hwt
        · right
          obtain ⟨s₀, hs₀⟩ := exists_Ico_of_windowSpan_le e hsp
          exact ⟨s₀, fun j hj ↦ hs₀ j (hsi.trans hj.1) (his j hj.2.1) hj.2.2⟩
      refine (hESC i E ⟨le_rfl, Nat.le_add_right i.1 τ, hei⟩ (fun _ hj ↦ hj.1) hcond).mono
        fun j hj ↦ ?_
      rcases hj with hj_lt | ⟨hj_le, hj_notE⟩
      · exact Or.inl hj_lt
      · by_cases hlt : j.1 < i.1
        · exact Or.inl hlt
        · exact Or.inr ⟨hj_le, fun hej ↦ hj_notE ⟨Nat.le_of_not_lt hlt, hj_le, hej⟩⟩
    · exact isCoordRecoverableFrom_of_mem C (Or.inr ⟨Nat.le_add_right i.1 τ, hei⟩)
  · intro hAEP i E hiE hge hcond
    let e : Fin n → Fin 2 := fun j ↦ if j ∈ E then 1 else 0
    have he_eq : ∀ j : Fin n, e j = 1 ↔ j ∈ E := fun j ↦ by simp [e]
    have heAEP : isAEP a b τ e := by
      rw [isAEP_def]
      intro s _
      rcases hcond with hcard | ⟨s₀, hs₀⟩
      · left
        have hsub : (windowErasureFinset e s (s + τ + 1) : Set (Fin n)) ⊆ E := fun j hj ↦ by
          rw [Finset.mem_coe, mem_windowErasureFinset_iff] at hj; exact (he_eq j).mp hj.2.2
        rw [windowWeight_def, ← Set.ncard_coe_finset]
        exact (Set.ncard_le_ncard hsub E.toFinite).trans hcard
      · right; exact windowSpan_le_of_subset_Ico e fun j _ _ hej ↦ hs₀ ((he_eq j).mp hej)
    have hset :
        {j : Fin n | j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ e j ≠ 1)} =
          {j : Fin n | j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ j ∉ E)} := by
      ext j; simp only [Set.mem_ofPred_eq, ne_eq, he_eq]
    exact hset ▸ hAEP e heAEP i

private lemma esc_subsetRecoverableFromCompl {F : Type*} [Field F] {a b τ n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hESC : IsEmbeddedScalarCode a b τ C) (A : Set (Fin n))
    (hA : ∀ i ∈ A, {j : Fin n | i.1 ≤ j.1 ∧ j ∈ A}.ncard ≤ a ∨
      ∃ s₀ : ℕ, {j : Fin n | i.1 ≤ j.1 ∧ j ∈ A} ⊆ {j : Fin n | s₀ ≤ j.1 ∧ j.1 < s₀ + b}) :
    IsSubsetRecoverableFromCompl C A := by
  rw [isSubsetRecoverableFromCompl_iff_ker]
  intro c hc hcompl
  have hzero : ∀ m : ℕ, ∀ hm : m < n, c ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let i : Fin n := ⟨m, hm⟩
      by_cases hiA : i ∈ A
      · let E : Set (Fin n) := {j : Fin n | i.1 ≤ j.1 ∧ j ∈ A}
        refine (hESC i E ⟨le_rfl, hiA⟩ (fun _ hj ↦ hj.1) (hA i hiA)).eq_zero hc fun j hj ↦ ?_
        rcases hj with hj_lt | ⟨_, hj_notE⟩
        · exact ih j.1 hj_lt j.2
        · by_cases hlt : j.1 < i.1
          · exact ih j.1 hlt j.2
          · exact hcompl j fun hjA ↦ hj_notE ⟨Nat.le_of_not_lt hlt, hjA⟩
      · exact hcompl i hiA
  ext i; exact hzero i.1 i.2

/-- Equivalence between `IsEmbeddedScalarCode a b τ C` and
`InformationTheory.IsScalarStreamingRecoverable a b τ C` (`B1 ∧ R1 ∧ B2 ∧ R2`) when
`a ≤ b ≤ τ` and `n = τ + 1 + (b - a)`. -/
theorem isEmbeddedScalarCode_iff_isScalarStreamingRecoverable {F : Type*} [Field F]
    {a b τ n : ℕ} (hab : a ≤ b) (hbτ : b ≤ τ) (hn : n = τ + 1 + (b - a))
    (C : TauCeti.LinearCode F (Fin n)) :
    IsEmbeddedScalarCode a b τ C ↔ IsScalarStreamingRecoverable a b τ C := by
  rw [isScalarStreamingRecoverable_def, isScalarRecoveryB1_def, isScalarRecoveryR1_def,
    isScalarRecoveryB2_def, isScalarRecoveryR2_def]
  constructor
  · intro hESC
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      let E : Set (Fin n) := {i : Fin n | j.1 ≤ i.1 ∧ i.1 < j.1 + b}
      have hjE : j ∈ E := ⟨le_rfl, Nat.lt_add_of_pos_right (by omega)⟩
      refine (hESC j E hjE (fun _ hi ↦ hi.1) (Or.inr ⟨j.1, fun _ hi ↦ hi⟩)).mono fun i hi ↦ ?_
      rcases hi with hi_lt | ⟨hi_le, hi_notE⟩
      · exact Or.inl hi_lt
      · by_cases hlt : i.1 < j.1
        · exact Or.inl hlt
        · refine Or.inr ⟨?_, hi_le⟩
          by_contra hlt_b; push Not at hlt_b; exact hi_notE ⟨Nat.le_of_not_lt hlt, hlt_b⟩
    · intro j _ A hjA hA hcard
      have hset :
          {i : Fin n | i.1 < j.1 ∨ (i.1 ≤ j.1 + τ ∧ i ∉ A)} =
            {i : Fin n | i.1 ≤ j.1 + τ ∧ i ∉ A} := by
        ext i; simp only [Set.mem_ofPred_eq, or_iff_right_iff_imp]
        intro hi_lt
        exact ⟨hi_lt.le.trans (Nat.le_add_right j.1 τ), fun hiA ↦
          Nat.not_lt_of_ge (hA i hiA).1 hi_lt⟩
      exact hset ▸ hESC j A hjA (fun i hi ↦ (hA i hi).1) (Or.inl hcard)
    · intro t _ _
      exact esc_subsetRecoverableFromCompl hESC _ fun _ _ ↦ Or.inr ⟨t, fun _ hj ↦ hj.2⟩
    · intro A _ hcard
      refine esc_subsetRecoverableFromCompl hESC A fun i _ ↦ Or.inl ?_
      have hEA : {j : Fin n | i.1 ≤ j.1 ∧ j ∈ A} ⊆ A := fun _ hj ↦ hj.2
      exact (Set.ncard_le_ncard hEA A.toFinite).trans hcard
  · rintro ⟨hb1, hr1, hb2, hr2⟩ i E hiE hge hcond
    by_cases hi_lt : i.1 < b - a
    · rcases hcond with hcard | ⟨s₀, hs₀⟩
      · let A : Set (Fin n) := {j : Fin n | j ∈ E ∧ j.1 ≤ i.1 + τ}
        have hAE : A ⊆ E := fun _ hj ↦ hj.1
        have hrec := hr1 i hi_lt A ⟨hiE, Nat.le_add_right i.1 τ⟩
          (fun j hj ↦ ⟨hge j hj.1, hj.2⟩) ((Set.ncard_le_ncard hAE E.toFinite).trans hcard)
        refine hrec.mono fun j ⟨hj_le, hj_notA⟩ ↦ ?_
        by_cases hj_lt : j.1 < i.1
        · exact Or.inl hj_lt
        · exact Or.inr ⟨hj_le, fun hjE ↦ hj_notA ⟨hjE, hj_le⟩⟩
      · have hs₀_le : s₀ ≤ i.1 := (hs₀ hiE).1
        refine (hb1 i hi_lt).mono fun j hj ↦ ?_
        rcases hj with hj_lt | ⟨hj_ge, hj_le⟩
        · exact Or.inl hj_lt
        · exact Or.inr ⟨hj_le, fun hjE ↦ by have := (hs₀ hjE).2; omega⟩
    · have hi_ge : b - a ≤ i.1 := Nat.le_of_not_lt hi_lt
      have hcompl_sub :
          Eᶜ ⊆ {j : Fin n | j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ j ∉ E)} := fun j hj ↦
        Or.inr ⟨by have := j.2; omega, hj⟩
      rcases hcond with hcard | ⟨s₀, hs₀⟩
      · have hrec := hr2 E (fun j hj ↦ hi_ge.trans (hge j hj)) hcard
        rw [isSubsetRecoverableFromCompl_def] at hrec
        exact (hrec i hiE).mono hcompl_sub
      · let t₀ : ℕ := min i.1 (τ + 1 - a)
        have hsubB : E ⊆ {j : Fin n | t₀ ≤ j.1 ∧ j.1 < t₀ + b} := by
          intro j hj
          have hs₀_le : s₀ ≤ i.1 := (hs₀ hiE).1
          have hj_s₀ : j.1 < s₀ + b := (hs₀ hj).2
          have hj_i : i.1 ≤ j.1 := hge j hj
          have hj_n : j.1 < n := j.2
          refine ⟨(min_le_left _ _).trans hj_i, ?_⟩
          by_cases hcase : i.1 ≤ τ + 1 - a
          · have ht₀_eq : t₀ = i.1 := min_eq_left hcase; omega
          · have ht₀_eq : t₀ = τ + 1 - a := min_eq_right (le_of_not_ge hcase); omega
        have hrec := (hb2 t₀ (le_min hi_ge (by omega)) (min_le_right _ _)).anti hsubB
        rw [isSubsetRecoverableFromCompl_def] at hrec
        exact (hrec i hiE).mono hcompl_sub

/-- Concrete `(1, 2, 2)` non-vacuity witness: `(oneTwoTwoParityCheck F).checkedBy` is a
`(1, 2, 2)` embedded scalar code over every field `F`. -/
theorem isEmbeddedScalarCode_oneTwoTwoParityCheck (F : Type*) [Field F] :
    IsEmbeddedScalarCode 1 2 2 (oneTwoTwoParityCheck F).checkedBy :=
  (isEmbeddedScalarCode_iff_isScalarStreamingRecoverable (a := 1) (b := 2) (τ := 2)
    (by decide) (by decide) rfl (oneTwoTwoParityCheck F).checkedBy).mpr
    (isScalarStreamingRecoverable_oneTwoTwoParityCheck F)

end EmbeddedScalarCode

/-! ### 2. Horizontal embedding (HE) and BEP equivalence -/

section HorizontalEmbedding

/-- Horizontal embedding of `ℓ` codewords of a scalar linear encoder `σ : (Fin k → F) →ₗ[F]
(Fin n → F)` across `k` message packets of length `ℓ` to form `n` coded packets of length `ℓ`. -/
def horizontalEmbedBlock {F : Type*} [Semiring F] {k n ℓ : ℕ}
    (σ : (Fin k → F) →ₗ[F] (Fin n → F)) :
    (Fin k → Fin ℓ → F) →ₗ[F] (Fin n → Fin ℓ → F) where
  toFun u i j := σ (fun r ↦ u r j) i
  map_add' u₁ u₂ := by ext i j; exact congr_fun (σ.map_add (fun r ↦ u₁ r j) (fun r ↦ u₂ r j)) i
  map_smul' c u := by ext i j; exact congr_fun (σ.map_smul c (fun r ↦ u r j)) i

/-- Definitional unfolding of `horizontalEmbedBlock`. -/
lemma horizontalEmbedBlock_def {F : Type*} [Semiring F] {k n ℓ : ℕ}
    (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (u : Fin k → Fin ℓ → F) (i : Fin n) (j : Fin ℓ) :
    horizontalEmbedBlock (ℓ := ℓ) σ u i j = σ (fun r ↦ u r j) i := by rfl

@[simp]
theorem horizontalEmbedBlock_apply {F : Type*} [Semiring F] {k n ℓ : ℕ}
    (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (u : Fin k → Fin ℓ → F) (i : Fin n) (j : Fin ℓ) :
    horizontalEmbedBlock (ℓ := ℓ) σ u i j = σ (fun r ↦ u r j) i := by rfl

/-- Packet-stream horizontal embedding repeating `horizontalEmbedBlock σ` on each block of `k`
message packets (`Fin k → Fin ℓ → F`) to produce `n` coded packets (`Fin n → Fin ℓ → F`). -/
def horizontalEmbedStream {F : Type*} [Semiring F] {k n ℓ : ℕ} [NeZero n]
    (σ : (Fin k → F) →ₗ[F] (Fin n → F)) :
    (ℕ → Fin ℓ → F) →ₗ[F] (ℕ → Fin ℓ → F) where
  toFun u t :=
    horizontalEmbedBlock (ℓ := ℓ) σ
      (fun r : Fin k ↦ u ((t / n) * k + r.1)) ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩
  map_add' u₁ u₂ := by
    ext t j
    exact congr_fun (congr_fun ((horizontalEmbedBlock (ℓ := ℓ) σ).map_add
      (fun r : Fin k ↦ u₁ ((t / n) * k + r.1)) (fun r : Fin k ↦ u₂ ((t / n) * k + r.1))) _) j
  map_smul' c u := by
    ext t j
    exact congr_fun (congr_fun ((horizontalEmbedBlock (ℓ := ℓ) σ).map_smul c
      (fun r : Fin k ↦ u ((t / n) * k + r.1))) _) j

/-- Definitional unfolding of `horizontalEmbedStream`. -/
lemma horizontalEmbedStream_def {F : Type*} [Semiring F] {k n ℓ : ℕ} [NeZero n]
    (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (u : ℕ → Fin ℓ → F) (t : ℕ) :
    horizontalEmbedStream (ℓ := ℓ) σ u t =
      horizontalEmbedBlock (ℓ := ℓ) σ
        (fun r : Fin k ↦ u ((t / n) * k + r.1)) ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩ := by rfl

@[simp]
theorem horizontalEmbedStream_apply {F : Type*} [Semiring F] {k n ℓ : ℕ} [NeZero n]
    (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (u : ℕ → Fin ℓ → F) (t : ℕ) :
    horizontalEmbedStream (ℓ := ℓ) σ u t =
      horizontalEmbedBlock (ℓ := ℓ) σ
        (fun r : Fin k ↦ u ((t / n) * k + r.1)) ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩ := by rfl

/-- Block-partition property of `horizontalEmbedStream` (line 248): block `m` of `n` coded
packets (`m * n + i.1`) depends exclusively on the `m`-th block of `k` message packets. -/
theorem horizontalEmbedStream_block_eq {F : Type*} [Semiring F] {k n ℓ : ℕ} [NeZero n]
    (σ : (Fin k → F) →ₗ[F] (Fin n → F)) (u : ℕ → Fin ℓ → F) (m : ℕ) (i : Fin n) :
    horizontalEmbedStream (ℓ := ℓ) σ u (m * n + i.1) =
      horizontalEmbedBlock (ℓ := ℓ) σ (fun r : Fin k ↦ u (m * k + r.1)) i := by
  have hn : 0 < n := NeZero.pos n
  have hdiv : (m * n + i.1) / n = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt i.2, Nat.zero_add]
  have hmod : (m * n + i.1) % n = i.1 := by
    rw [Nat.mul_comm m n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  rw [horizontalEmbedStream_apply, hdiv]
  exact congrArg (horizontalEmbedBlock (ℓ := ℓ) σ _) (Fin.ext hmod)

private lemma systematicScalarEncoder_repr {F : Type*} [Field F] {k n : ℕ} (hkn : k ≤ n)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : k ≤ Module.finrank F C)
    (hsys_rec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.1})
    {c : Fin n → F} (hc : c ∈ C) :
    systematicScalarEncoder hkn hdim hsys_rec (fun r : Fin k ↦ c (Fin.castLE hkn r)) = c := by
  refine sub_eq_zero.mp ((isSubsetRecoverableFromCompl_iff_ker.mp hsys_rec)
    (C.sub_mem (systematicScalarEncoder_mem hkn hdim hsys_rec _) hc) fun i hi ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_le] at hi
  simp [systematicScalarEncoder_apply_lt hkn hdim hsys_rec _ hi]

private lemma horizontalEmbedBlock_singleCol {F : Type*} [Field F] {k n ℓ : ℕ}
    (hkn : k ≤ n) {C : TauCeti.LinearCode F (Fin n)} (hdim : k ≤ Module.finrank F C)
    (hsys_rec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.1})
    {c : Fin n → F} (hc : c ∈ C) (j₀ : Fin ℓ) (i : Fin n) (s : Fin ℓ) :
    horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec)
      (fun r t ↦ if t = j₀ then c (Fin.castLE hkn r) else 0) i s =
      if s = j₀ then c i else 0 := by
  rw [horizontalEmbedBlock_apply]
  split_ifs with hs
  · subst hs; simpa using congr_fun (systematicScalarEncoder_repr hkn hdim hsys_rec hc) i
  · change (systematicScalarEncoder hkn hdim hsys_rec) 0 i = 0
    rw [map_zero, Pi.zero_apply]

/-- Within a single block of `n` packets, horizontal embedding of a systematic scalar encoder
`σ` for a linear block code `C` recovers all `k` message packets from the non-erased packets
`Aᶜ` if and only if `A` is recoverable from `Aᶜ` in `C`. -/
theorem horizontalEmbedBlock_recoverable_iff {F : Type*} [Field F] {k n ℓ : ℕ}
    (hℓ : 0 < ℓ) (hkn : k ≤ n) {C : TauCeti.LinearCode F (Fin n)}
    (hdim : k ≤ Module.finrank F C)
    (hsys_rec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.1})
    (A : Set (Fin n)) :
    (∀ u : Fin k → Fin ℓ → F,
      (∀ i : Fin n, i ∉ A →
        horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec) u i = 0) →
      u = 0) ↔
    IsSubsetRecoverableFromCompl C A := by
  classical
  let σ := systematicScalarEncoder hkn hdim hsys_rec
  rw [isSubsetRecoverableFromCompl_iff_ker]
  constructor
  · intro hrec c hc hcompl
    let j₀ : Fin ℓ := ⟨0, hℓ⟩
    let u : Fin k → Fin ℓ → F := fun r j ↦ if j = j₀ then c (Fin.castLE hkn r) else 0
    have hobs : ∀ i : Fin n, i ∉ A → horizontalEmbedBlock (ℓ := ℓ) σ u i = 0 := by
      intro i hiA; ext s
      simp [σ, u, horizontalEmbedBlock_singleCol hkn hdim hsys_rec hc j₀ i s, hcompl i hiA]
    have hu0 := hrec u hobs
    refine (isSubsetRecoverableFromCompl_iff_ker.mp hsys_rec) hc fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hi
    have hci0 := congr_fun (congr_fun hu0 ⟨i.1, hi⟩) j₀
    simpa [u, show c (Fin.castLE hkn ⟨i.1, hi⟩) = c i from congrArg c (Fin.ext rfl)] using hci0
  · intro hker u hobs
    ext r j
    have hc : σ (fun r' ↦ u r' j) ∈ C := systematicScalarEncoder_mem hkn hdim hsys_rec _
    have h0 := hker hc fun i hiA ↦ congr_fun (hobs i hiA) j
    have hr := congr_fun h0 (Fin.castLE hkn r)
    rwa [systematicScalarEncoder_apply_castLE hkn hdim hsys_rec] at hr

/-- Sequential delay-`τ` recovery of every packet `i : Fin n` in `horizontalEmbedBlock` equals
`IsBlockDelayRecoverable C τ e` for `C`. -/
theorem horizontalEmbedBlock_delayRecoverable_iff {F : Type*} [Field F] {k n ℓ : ℕ}
    (hℓ : 0 < ℓ) (hkn : k ≤ n) {C : TauCeti.LinearCode F (Fin n)}
    (hdim : k ≤ Module.finrank F C)
    (hsys_rec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.1})
    (τ : ℕ) (e : Fin n → Fin 2) :
    (∀ (u : Fin k → Fin ℓ → F) (i : Fin n),
      (∀ j : Fin n, j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ e j ≠ 1) →
        horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec) u j = 0) →
      horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec) u i = 0) ↔
    IsBlockDelayRecoverable C τ e := by
  classical
  let σ := systematicScalarEncoder hkn hdim hsys_rec
  constructor
  · intro hhe i
    rw [isCoordRecoverableFrom_iff_ker]
    intro c hc hobs
    let j₀ : Fin ℓ := ⟨0, hℓ⟩
    let u : Fin k → Fin ℓ → F := fun r j ↦ if j = j₀ then c (Fin.castLE hkn r) else 0
    have hu_obs : ∀ j : Fin n, j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ e j ≠ 1) →
        horizontalEmbedBlock (ℓ := ℓ) σ u j = 0 := by
      intro j hj; ext s
      simp [σ, u, horizontalEmbedBlock_singleCol hkn hdim hsys_rec hc j₀ j s, hobs j hj]
    have hi0 := congr_fun (hhe u i hu_obs) j₀
    simpa [u, horizontalEmbedBlock_singleCol hkn hdim hsys_rec hc j₀ i j₀] using hi0
  · intro hblk u i hu_obs
    ext s
    exact (hblk i).eq_zero (systematicScalarEncoder_mem hkn hdim hsys_rec _)
      fun j hj ↦ congr_fun (hu_obs j hj) s

/-- Message-packet formulation of `horizontalEmbedBlock_delayRecoverable_iff`: sequential
delay-`τ` recovery of every message packet `r : Fin k` in `horizontalEmbedBlock` equals
`IsBlockDelayRecoverable C τ e`. -/
theorem horizontalEmbedBlock_msg_delayRecoverable_iff {F : Type*} [Field F] {k n ℓ : ℕ}
    (hℓ : 0 < ℓ) (hkn : k ≤ n) {C : TauCeti.LinearCode F (Fin n)}
    (hdim : k ≤ Module.finrank F C)
    (hsys_rec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.1})
    (τ : ℕ) (e : Fin n → Fin 2) :
    (∀ (u : Fin k → Fin ℓ → F) (r : Fin k),
      (∀ j : Fin n, j.1 < r.1 ∨ (j.1 ≤ r.1 + τ ∧ e j ≠ 1) →
        horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec) u j = 0) →
      u r = 0) ↔
    IsBlockDelayRecoverable C τ e := by
  classical
  let σ := systematicScalarEncoder hkn hdim hsys_rec
  constructor
  · intro hmsg i
    rw [isCoordRecoverableFrom_iff_ker]
    intro c hc hobs
    by_cases hi : i.1 < k
    · let r : Fin k := ⟨i.1, hi⟩
      let j₀ : Fin ℓ := ⟨0, hℓ⟩
      let u : Fin k → Fin ℓ → F := fun r' j ↦ if j = j₀ then c (Fin.castLE hkn r') else 0
      have hu_obs : ∀ j : Fin n, j.1 < r.1 ∨ (j.1 ≤ r.1 + τ ∧ e j ≠ 1) →
          horizontalEmbedBlock (ℓ := ℓ) σ u j = 0 := by
        intro j hj; ext s
        simp [σ, u, horizontalEmbedBlock_singleCol hkn hdim hsys_rec hc j₀ j s, hobs j hj]
      have hr0 := congr_fun (hmsg u r hu_obs) j₀
      simpa [u, show c (Fin.castLE hkn r) = c i from congrArg c (Fin.ext rfl)] using hr0
    · have hc0 : c = 0 := (isSubsetRecoverableFromCompl_iff_ker.mp hsys_rec) hc fun j hj ↦ by
        simp only [Set.mem_ofPred_eq, not_le] at hj
        exact hobs j (Or.inl (by omega))
      rw [hc0, Pi.zero_apply]
  · intro hblk u r hu_obs
    have hi0 := (horizontalEmbedBlock_delayRecoverable_iff hℓ hkn hdim hsys_rec τ e).mpr
      hblk u (Fin.castLE hkn r) hu_obs
    ext s
    have hs := congr_fun hi0 s
    rwa [horizontalEmbedBlock_apply, systematicScalarEncoder_apply_castLE hkn hdim hsys_rec] at hs

/-- For any `(a, b, τ)` ESC, the delay-`τ` block-erasure probability of horizontally embedding
`ℓ` codewords is bounded above by `escBlockErasureProb ch hαβ n a b τ` (lines 233–235, 248–249).
-/
theorem bep_horizontalEmbedBlock_le_escBlockErasureProb {F : Type*} [Field F]
    (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {a b τ k n ℓ : ℕ} (hn : τ + 1 ≤ n) (hℓ : 0 < ℓ) (hkn : k ≤ n)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : k ≤ Module.finrank F C)
    (hsys_rec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.1})
    (hESC : IsEmbeddedScalarCode a b τ C) :
    blockErasureProb ch hαβ
      {e : Fin n → Fin 2 | ∀ (u : Fin k → Fin ℓ → F) (i : Fin n),
        (∀ j : Fin n, j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ e j ≠ 1) →
          horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec) u j = 0) →
        horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec) u i = 0} ≤
      escBlockErasureProb ch hαβ n a b τ := by
  rw [escBlockErasureProb_def]
  refine blockErasureProb_anti ch hαβ fun e he ↦ ?_
  rw [mem_aepSet_iff] at he
  exact (horizontalEmbedBlock_delayRecoverable_iff hℓ hkn hdim hsys_rec τ e).mpr
    ((isEmbeddedScalarCode_iff_forall_isAEP_blockDelayRecoverable hn C).mp hESC e he)

/-- **BEP of Horizontal Embedding (lines 233–235, 248–249)**: under the assumption that an
`(a, b, τ)` ESC recovers only the admissible erasure patterns `aepSet n a b τ` within delay `τ`,
the block-erasure probability of the horizontally embedded block equals
`escBlockErasureProb ch hαβ n a b τ`. -/
theorem bep_horizontalEmbedBlock_eq_escBlockErasureProb {F : Type*} [Field F]
    (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {a b τ k n ℓ : ℕ} (hn : τ + 1 ≤ n) (hℓ : 0 < ℓ) (hkn : k ≤ n)
    {C : TauCeti.LinearCode F (Fin n)} (hdim : k ≤ Module.finrank F C)
    (hsys_rec : IsSubsetRecoverableFromCompl C {i : Fin n | k ≤ i.1})
    (hESC : IsEmbeddedScalarCode a b τ C)
    (honly : ∀ e : Fin n → Fin 2, IsBlockDelayRecoverable C τ e → isAEP a b τ e) :
    blockErasureProb ch hαβ
      {e : Fin n → Fin 2 | ∀ (u : Fin k → Fin ℓ → F) (i : Fin n),
        (∀ j : Fin n, j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ e j ≠ 1) →
          horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec) u j = 0) →
        horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec) u i = 0} =
      escBlockErasureProb ch hαβ n a b τ := by
  have heq :
      {e : Fin n → Fin 2 | ∀ (u : Fin k → Fin ℓ → F) (i : Fin n),
        (∀ j : Fin n, j.1 < i.1 ∨ (j.1 ≤ i.1 + τ ∧ e j ≠ 1) →
          horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec) u j = 0) →
        horizontalEmbedBlock (ℓ := ℓ) (systematicScalarEncoder hkn hdim hsys_rec) u i = 0} =
        aepSet n a b τ := by
    ext e
    rw [mem_aepSet_iff, Set.mem_ofPred_eq,
      horizontalEmbedBlock_delayRecoverable_iff hℓ hkn hdim hsys_rec τ e]
    exact ⟨honly e, fun he ↦
      (isEmbeddedScalarCode_iff_forall_isAEP_blockDelayRecoverable hn C).mp hESC e he⟩
  rw [heq, escBlockErasureProb_def]

end HorizontalEmbedding

/-! ### 3. Diagonal embedding (DE) PEP union bound (`\eqref{eq:aep_bound}`) -/

section DiagonalEmbeddingPEP

/-- Contiguous length-`n` erasure slice `(E_{t₀}, E_{t₀+1}, ..., E_{t₀+n-1})` extracted from a
joint Gilbert–Elliott process trajectory `ω : ℕ → Fin 2 × Fin 2`. -/
def sliceErasure (ω : ℕ → Fin 2 × Fin 2) (t₀ n : ℕ) : Fin n → Fin 2 :=
  fun i : Fin n ↦ (ω (t₀ + i.1)).2

/-- Definitional unfolding of `sliceErasure`. -/
lemma sliceErasure_def (ω : ℕ → Fin 2 × Fin 2) (t₀ n : ℕ) :
    sliceErasure ω t₀ n = fun i : Fin n ↦ (ω (t₀ + i.1)).2 := by rfl

@[simp]
theorem sliceErasure_apply (ω : ℕ → Fin 2 × Fin 2) (t₀ n : ℕ) (i : Fin n) :
    sliceErasure ω t₀ n i = (ω (t₀ + i.1)).2 := by rfl

@[fun_prop]
theorem measurable_sliceErasure (t₀ n : ℕ) :
    Measurable (fun ω : ℕ → Fin 2 × Fin 2 ↦ sliceErasure ω t₀ n) :=
  measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply (t₀ + i.1))

/-- Under the stationary Gilbert–Elliott process law, every contiguous length-`n` erasure slice
`sliceErasure ω t₀ n` is distributed according to `ch.stationaryErasureWindowMeasure hαβ n`. -/
theorem stationaryProcessLaw_map_sliceErasure (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (t₀ n : ℕ) :
    (ch.stationaryProcessLaw hαβ).map (fun ω ↦ sliceErasure ω t₀ n) =
      ch.stationaryErasureWindowMeasure hαβ n := by
  rw [GilbertElliottChannel.stationaryErasureWindowMeasure_def,
    GilbertElliottChannel.erasureWindowMeasure_def]
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    calc
      (ch.stationaryProcessLaw hαβ).map (fun ω ↦ sliceErasure ω 0 n)
        = (ch.stationaryProcessLaw hαβ).map (fun ω (i : Fin n) ↦ (ω i.1).2) := by
          congr 1; funext ω i; simp [sliceErasure_apply]
      _ = ((ch.stationaryProcessLaw hαβ).map (fun ω k ↦ ω (k + 1))).map
            (fun ω (i : Fin n) ↦ (ω i.1).2) := by
          rw [ch.stationaryProcessLaw_map_shift hαβ 1]
      _ = (ch.stationaryProcessLaw hαβ).map (fun ω (i : Fin n) ↦ (ω (i.1 + 1)).2) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      _ = _ := by rw [GilbertElliottChannel.stationaryProcessLaw_def]
  · calc
      (ch.stationaryProcessLaw hαβ).map (fun ω ↦ sliceErasure ω t₀ n)
        = ((ch.stationaryProcessLaw hαβ).map (fun ω k ↦ ω (k + (t₀ - 1)))).map
            (fun ω (i : Fin n) ↦ (ω (i.1 + 1)).2) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
          congr 1; funext ω i
          simp only [Function.comp_apply, sliceErasure_apply]; congr 2; omega
      _ = (ch.stationaryProcessLaw hαβ).map (fun ω (i : Fin n) ↦ (ω (i.1 + 1)).2) := by
          rw [ch.stationaryProcessLaw_map_shift hαβ (t₀ - 1)]
      _ = _ := by rw [GilbertElliottChannel.stationaryProcessLaw_def]

/-- Conservative AEP-based packet recovery failure event (`\eqref{eq:aep_bound}`) for diagonal
embedding of an `[n, k]` scalar code at packet index `k - 1`: packet `k - 1` is erased and at
least one of the `k` diagonal codewords passing through packet `k - 1` encounters an erasure
pattern outside `aepSet n a b τ`. -/
def dePacketRecoveryFailureEvent (k n a b τ : ℕ) : Set (ℕ → Fin 2 × Fin 2) :=
  {ω : ℕ → Fin 2 × Fin 2 | (ω (k - 1)).2 = 1} ∩
    ⋃ i : Fin k, {ω : ℕ → Fin 2 × Fin 2 | sliceErasure ω (k - 1 - i.1) n ∉ aepSet n a b τ}

/-- Definitional unfolding of `dePacketRecoveryFailureEvent`. -/
lemma dePacketRecoveryFailureEvent_def (k n a b τ : ℕ) :
    dePacketRecoveryFailureEvent k n a b τ =
      {ω : ℕ → Fin 2 × Fin 2 | (ω (k - 1)).2 = 1} ∩
        ⋃ i : Fin k,
          {ω : ℕ → Fin 2 × Fin 2 | sliceErasure ω (k - 1 - i.1) n ∉ aepSet n a b τ} := by rfl

/-- Soundness of `dePacketRecoveryFailureEvent`: for a systematic linear encoder `σ` into an
`(a, b, τ)` ESC `C`, whenever `ω ∉ dePacketRecoveryFailureEvent k n a b τ`, packet `u (k - 1)` is
uniquely recovered with delay `τ` from the non-erased coded packets of `diagonalEmbed σ u` on
`[0, (k - 1) + τ]`. -/
theorem diagonalEmbed_recover_of_notMem_dePacketRecoveryFailureEvent {F : Type*} [Field F]
    {a b τ k n : ℕ} (hn : τ + 1 ≤ n) (hkn : k ≤ n)
    {C : TauCeti.LinearCode F (Fin n)} {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hmem : ∀ m, σ m ∈ C)
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i)
    (hESC : IsEmbeddedScalarCode a b τ C) {ω : ℕ → Fin 2 × Fin 2}
    (hω : ω ∉ dePacketRecoveryFailureEvent k n a b τ) (u₁ u₂ : ℕ → Fin k → F)
    (hobs : ∀ t ≤ (k - 1) + τ, (ω t).2 ≠ 1 → diagonalEmbed σ u₁ t = diagonalEmbed σ u₂ t) :
    u₁ (k - 1) = u₂ (k - 1) := by
  by_cases hek : (ω (k - 1)).2 = 1
  · rw [dePacketRecoveryFailureEvent_def, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and] at hω
    have hAEP_all : ∀ i : Fin k, sliceErasure ω (k - 1 - i.1) n ∈ aepSet n a b τ := by
      simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] using hω hek
    ext i
    have hblk := (isEmbeddedScalarCode_iff_forall_isAEP_blockDelayRecoverable hn C).mp hESC
      (sliceErasure ω (k - 1 - i.1) n) ((mem_aepSet_iff).mp (hAEP_all i))
    let d : ℕ := k - 1 - i.1
    have hdk : d + i.1 = k - 1 := by have := i.2; dsimp only [d]; omega
    let c : Fin n → F := fun j ↦ diagonalEmbed σ (u₁ - u₂) (d + j.1) j
    have hc_mem : c ∈ C := diagonalEmbed_add_val_mem hmem (u₁ - u₂) d
    have hc_zero : ∀ m : ℕ, ∀ hm : m < n, m ≤ i.1 → c ⟨m, hm⟩ = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm hmi
        refine (hblk ⟨m, hm⟩).eq_zero hc_mem fun j hj ↦ ?_
        rcases hj with hj_lt | ⟨hj_le, hj_ne⟩
        · exact ih j.1 hj_lt j.2 (hj_lt.le.trans hmi)
        · have hj_le' : j.1 ≤ m + τ := hj_le
          have hdiag := hobs (d + j.1) (by omega) (by simpa [sliceErasure_apply] using hj_ne)
          change diagonalEmbed σ (u₁ - u₂) (d + j.1) j = 0
          rw [map_sub, Pi.sub_apply, Pi.sub_apply, hdiag, sub_self]
    have hi_zero : c (Fin.castLE hkn i) = 0 := hc_zero i.1 (i.2.trans_le hkn) le_rfl
    have h1 : diagonalEmbed σ (u₁ - u₂) (d + i.1) (Fin.castLE hkn i) = (u₁ - u₂) (k - 1) i := by
      rw [hdk]; exact isSystematicPacketEncoder_diagonalEmbed hsys (k - 1) (u₁ - u₂) i
    change diagonalEmbed σ (u₁ - u₂) (d + i.1) (Fin.castLE hkn i) = 0 at hi_zero
    rw [h1, Pi.sub_apply] at hi_zero
    exact sub_eq_zero.mp hi_zero
  · exact (isSystematicPacketEncoder_diagonalEmbed hsys).msg_eq_of_enc_eq
      (hobs (k - 1) (Nat.le_add_right (k - 1) τ) hek)

/-- **Equation (1) (`\eqref{eq:aep_bound}`)**: Packet-erasure probability union bound for
diagonal embedding of an `[n, k]` ESC over a stationary Gilbert–Elliott channel:
$$\mathrm{PEP} \le P\Bigl((E_k = 1) \cap
  \bigcup_{i=1}^k (E_{k-i+1}^{k-i+n} \notin \mathrm{AEP})\Bigr)
\le k \cdot P_{\mathrm{ESC}}(n, a, b, \tau).$$ -/
theorem diagonalEmbed_pep_le_mul_escBlockErasureProb (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (k n a b τ : ℕ) :
    (ch.stationaryProcessLaw hαβ).real (dePacketRecoveryFailureEvent k n a b τ) ≤
      (k : ℝ) * escBlockErasureProb ch hαβ n a b τ := by
  let μ := ch.stationaryProcessLaw hαβ
  have h1 : μ.real (dePacketRecoveryFailureEvent k n a b τ) ≤
      μ.real (⋃ i : Fin k,
        {ω : ℕ → Fin 2 × Fin 2 | sliceErasure ω (k - 1 - i.1) n ∉ aepSet n a b τ}) :=
    measureReal_mono Set.inter_subset_right
  have h2 : μ.real (⋃ i : Fin k,
      {ω : ℕ → Fin 2 × Fin 2 | sliceErasure ω (k - 1 - i.1) n ∉ aepSet n a b τ}) ≤
      ∑ i : Fin k,
        μ.real {ω : ℕ → Fin 2 × Fin 2 | sliceErasure ω (k - 1 - i.1) n ∉ aepSet n a b τ} :=
    measureReal_iUnion_fintype_le _
  have hterm : ∀ i : Fin k,
      μ.real {ω : ℕ → Fin 2 × Fin 2 | sliceErasure ω (k - 1 - i.1) n ∉ aepSet n a b τ} =
        escBlockErasureProb ch hαβ n a b τ := fun i ↦ by
    have hmap :
        μ.real ((fun ω ↦ sliceErasure ω (k - 1 - i.1) n) ⁻¹' (aepSet n a b τ)ᶜ) =
          (μ.map (fun ω ↦ sliceErasure ω (k - 1 - i.1) n)).real (aepSet n a b τ)ᶜ := by
      rw [Measure.real, Measure.real,
        Measure.map_apply (measurable_sliceErasure (k - 1 - i.1) n) MeasurableSet.of_discrete]
    change μ.real ((fun ω ↦ sliceErasure ω (k - 1 - i.1) n) ⁻¹' (aepSet n a b τ)ᶜ) = _
    rw [hmap, stationaryProcessLaw_map_sliceErasure ch hαβ (k - 1 - i.1) n,
      ← blockErasureProb_compl_eq, escBlockErasureProb_def]
  calc
    μ.real (dePacketRecoveryFailureEvent k n a b τ)
      ≤ ∑ i : Fin k,
          μ.real {ω : ℕ → Fin 2 × Fin 2 | sliceErasure ω (k - 1 - i.1) n ∉ aepSet n a b τ} :=
        h1.trans h2
    _ = (k : ℝ) * escBlockErasureProb ch hαβ n a b τ := by
        simp_rw [hterm]; simp

/-- Full two-step bound `\eqref{eq:aep_bound}` for the actual packet-(k-1) delay-`τ` recovery
failure event of `diagonalEmbed σ` under an `(a, b, τ)` ESC `C`. -/
theorem diagonalEmbed_actualPEP_le_mul_escBlockErasureProb {F : Type*} [Field F]
    (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {a b τ k n : ℕ} (hn : τ + 1 ≤ n) (hkn : k ≤ n)
    {C : TauCeti.LinearCode F (Fin n)} {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hmem : ∀ m, σ m ∈ C)
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i)
    (hESC : IsEmbeddedScalarCode a b τ C) :
    (ch.stationaryProcessLaw hαβ).real
      {ω : ℕ → Fin 2 × Fin 2 | ¬ ∀ (u₁ u₂ : ℕ → Fin k → F),
        (∀ t ≤ (k - 1) + τ, (ω t).2 ≠ 1 → diagonalEmbed σ u₁ t = diagonalEmbed σ u₂ t) →
        u₁ (k - 1) = u₂ (k - 1)} ≤
      (k : ℝ) * escBlockErasureProb ch hαβ n a b τ := by
  refine (measureReal_mono fun ω hfail ↦ ?_).trans
    (diagonalEmbed_pep_le_mul_escBlockErasureProb ch hαβ k n a b τ)
  by_contra hnot
  exact hfail (diagonalEmbed_recover_of_notMem_dePacketRecoveryFailureEvent
    hn hkn hmem hsys hESC hnot)

end DiagonalEmbeddingPEP

end Papers.arxiv_2005_06921
