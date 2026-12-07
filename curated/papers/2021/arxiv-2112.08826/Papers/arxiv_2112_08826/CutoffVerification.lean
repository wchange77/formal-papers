module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh-Hai Tran, Igor Konnov, Josef Widder,
   "A case study on parametric verification of failure detectors", arXiv:2112.08826,
   https://arxiv.org/abs/2112.08826, DOI: https://doi.org/10.46298/lmcs-19(1:17)2023. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08826.TraceRefilling
public import Papers.arxiv_2112_08826.ChandraTouegModel
public import Papers.arxiv_2112_08826.ChandraTouegLiveness

/-!
# Parametric Cutoff Theorems and Chandra–Toueg Cutoffs

This module formalizes, proved under standard Lean axioms, the one-index and two-index cutoff
theorems for arbitrary symmetric point-to-point algorithms (`SymPointToPointAlg`) across all
timing regimes (unrestricted, synchronous, asynchronous, unconstrained timed, and partial
synchrony with unknown bounds `Δ` and `Φ`), their quantifier-movement equivalences, the
crash-permanence vs. always-correct trace equivalence, and the resulting cutoff and `(1, 0)`
symmetry-reduction theorems for the Chandra–Toueg failure detector (`chandraTouegAlg`,
`arXiv:2112.08826v1`).

## Main declarations

- **Indexed observation schemas and transport**: `instOneFormula`, `instTwoFormula`,
  `pairTransport`, `satisfies_instOneFormula_swap`, `satisfies_instTwoFormula_pairTransport`.
- **Quantifier movement**: `propMoveQuantifiersOne`, `propMoveQuantifiersTwo`,
  `propMoveQuantifiers`.
- **One-index and two-index cutoff theorems**: `thmNCutoffOneIndex_U`, `thmNCutoffOneIndex_Sync`,
  `thmNCutoffOneIndex_Async`, `thmNCutoffOneIndex_Timed`, `thmNCutoffOneIndex`,
  `thmNCutoffOneIndex_partialSync_allBounds`, `thmNCutoffOneIndex_partialSync_existsBounds`,
  `thmNCutoffOneIndex_subround`, `thmNCutoffTwoIndexes_U`, `thmNCutoffTwoIndexes_Sync`,
  `thmNCutoffTwoIndexes_Async`, `thmNCutoffTwoIndexes_Timed`, `thmNCutoffTwoIndexes`,
  `thmNCutoffTwoIndexes_partialSync_allBounds`, `thmNCutoffTwoIndexes_partialSync_existsBounds`,
  `thmNCutoffTwoIndexes_subround`.
- **Crash-permanence vs. always-correct equivalence**: `AlwaysCorrect`,
  `ct_eventualStrongAccuracy_alwaysCorrect_iff`, `ct_strongCompleteness_alwaysCorrect_iff`.
- **Chandra–Toueg cutoffs and `(1, 0)` symmetry reduction**:
  `ct_strongCompleteness_cutoff_U`, `ct_strongCompleteness_cutoff_Sync`,
  `ct_strongCompleteness_cutoff_Async`, `ct_strongCompleteness_cutoff_PartialSync`,
  `ct_strongCompleteness_cutoff_simpleSC_U`, `ct_strongCompleteness_cutoff_simpleSC_PartialSync`,
  `ct_eventuallyStrongAccuracy_cutoff2_and_1_U`, `ct_eventuallyStrongAccuracy_cutoff_U`,
  `ct_eventuallyStrongAccuracy_cutoff_Sync`, `ct_eventuallyStrongAccuracy_cutoff_Async`,
  `ct_eventuallyStrongAccuracy_cutoff_PartialSync`,
  `ct_eventuallyStrongAccuracy_cutoff2_and_1_PartialSync`,
  `ct_strongAccuracy_cutoff_PartialSync`, `ct_strongAccuracy_two_iff_simpleSA_and_diag`,
  `ct_eventuallyStrongAccuracy_two_iff_simpleESA_and_diag`,
  `ct_strongCompleteness_sync_of_cutoff`.

## Source correspondence

- `preliminaries.tex` Footnote 1: `AlwaysCorrect`, `ct_eventualStrongAccuracy_alwaysCorrect_iff`,
  `ct_strongCompleteness_alwaysCorrect_iff`.
- `netys20/cutoffs_intro.tex` & `netys20/netys20-appendix.tex`:
  `\label{prop:MoveQuantifiersOne}`,
  `\label{lem:EventuallyStrongAccuracy}`.
- `netys20/forte21-cutoff.tex`: `\label{thm:NCutoffOneIndex}`, `\label{thm:NCutoffTwoIndexes}`.
- `forte21/encoding.tex` §7.1: `\label{eq:simpleSA}`, `\label{eq:simpleSC}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_08826

/-! ### Indexed observation schemas and permutation transport -/

section IndexedSchemas

variable {Loc Msg BufElem D AP : Type*} {N : ℕ}

/-- Instantiate an `LTL.Formula` over 1-process atomic propositions `L₁` at process index `i`,
capturing predicates of the forms `P₁(i)` and `P₂(i, i)`. -/
def instOneFormula (L₁ : GlobalConfig Loc Msg BufElem D 1 → AP → Prop) (i : Fin N)
    (φ : LTL.Formula AP) : LTL.Formula (GlobalConfig Loc Msg BufElem D N → Prop) :=
  mapFormula (fun a κ ↦ L₁ (projGlobalSingle i κ) a) φ

/-- Definitional unfolding of `instOneFormula`. -/
lemma instOneFormula_def (L₁ : GlobalConfig Loc Msg BufElem D 1 → AP → Prop) (i : Fin N)
    (φ : LTL.Formula AP) :
    instOneFormula L₁ i φ = mapFormula (fun a κ ↦ L₁ (projGlobalSingle i κ) a) φ := rfl

/-- Instantiate an `LTL.Formula` over 2-process atomic propositions `L₂` at ordered process pair
`(i, j)`, capturing predicates of the forms `P₁(i)`, `P₂(j)`, `P₃(i, j)`, and `P₄(j, i)`. -/
def instTwoFormula (L₂ : GlobalConfig Loc Msg BufElem D 2 → AP → Prop) (i j : Fin N)
    (φ : LTL.Formula AP) : LTL.Formula (GlobalConfig Loc Msg BufElem D N → Prop) :=
  mapFormula (fun a κ ↦ L₂ (projGlobalPair i j κ) a) φ

/-- Definitional unfolding of `instTwoFormula`. -/
lemma instTwoFormula_def (L₂ : GlobalConfig Loc Msg BufElem D 2 → AP → Prop) (i j : Fin N)
    (φ : LTL.Formula AP) :
    instTwoFormula L₂ i j φ = mapFormula (fun a κ ↦ L₂ (projGlobalPair i j κ) a) φ := rfl

@[simp]
theorem isNextFree_instOneFormula (L₁ : GlobalConfig Loc Msg BufElem D 1 → AP → Prop)
    (i : Fin N) (φ : LTL.Formula AP) :
    IsNextFree (instOneFormula L₁ i φ) ↔ IsNextFree φ :=
  isNextFree_mapFormula _ φ

@[simp]
theorem isNextFree_instTwoFormula (L₂ : GlobalConfig Loc Msg BufElem D 2 → AP → Prop)
    (i j : Fin N) (φ : LTL.Formula AP) :
    IsNextFree (instTwoFormula L₂ i j φ) ↔ IsNextFree φ :=
  isNextFree_mapFormula _ φ

theorem satisfies_instOneFormula_iff_of_one (L₁ : GlobalConfig Loc Msg BufElem D 1 → AP → Prop)
    (π : ℕ → GlobalConfig Loc Msg BufElem D 1) (φ : LTL.Formula AP) :
    LTL.Formula.Satisfies stateVal π (instOneFormula L₁ 0 φ) ↔ LTL.Formula.Satisfies L₁ π φ := by
  simp [instOneFormula]

theorem satisfies_instTwoFormula_iff_of_two (L₂ : GlobalConfig Loc Msg BufElem D 2 → AP → Prop)
    (π : ℕ → GlobalConfig Loc Msg BufElem D 2) (φ : LTL.Formula AP) :
    LTL.Formula.Satisfies stateVal π (instTwoFormula L₂ 0 1 φ) ↔ LTL.Formula.Satisfies L₂ π φ := by
  simp [instTwoFormula]

theorem satisfies_instOneFormula_globalPerm (L₁ : GlobalConfig Loc Msg BufElem D 1 → AP → Prop)
    (α : Equiv.Perm (Fin N)) (i : Fin N) (π : ℕ → GlobalConfig Loc Msg BufElem D N)
    (φ : LTL.Formula AP) :
    LTL.Formula.Satisfies stateVal (fun t ↦ globalPerm α (π t)) (instOneFormula L₁ (α i) φ) ↔
      LTL.Formula.Satisfies stateVal π (instOneFormula L₁ i φ) := by
  rw [instOneFormula, satisfies_mapFormula, instOneFormula, satisfies_mapFormula]
  exact satisfies_congr_of_val_eq (fun t a ↦ by simp) φ

theorem satisfies_instTwoFormula_globalPerm (L₂ : GlobalConfig Loc Msg BufElem D 2 → AP → Prop)
    (α : Equiv.Perm (Fin N)) (i j : Fin N) (π : ℕ → GlobalConfig Loc Msg BufElem D N)
    (φ : LTL.Formula AP) :
    LTL.Formula.Satisfies stateVal (fun t ↦ globalPerm α (π t))
        (instTwoFormula L₂ (α i) (α j) φ) ↔
      LTL.Formula.Satisfies stateVal π (instTwoFormula L₂ i j φ) := by
  rw [instTwoFormula, satisfies_mapFormula, instTwoFormula, satisfies_mapFormula]
  exact satisfies_congr_of_val_eq (fun t a ↦ by simp) φ

/-- Composition of two index transpositions mapping distinct `(i, j)` to `(0, 1)` when `2 ≤ N`. -/
def pairTransport (hN : 2 ≤ N) (i j : Fin N) : Equiv.Perm (Fin N) :=
  let α₁ := Equiv.swap i ⟨0, by omega⟩
  α₁.trans (Equiv.swap (α₁ j) ⟨1, by omega⟩)

theorem pairTransport_left (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    pairTransport hN i j i = ⟨0, by omega⟩ := by
  dsimp only [pairTransport]
  have hne0 : Equiv.swap i ⟨0, by omega⟩ j ≠ ⟨0, by omega⟩ := fun heq ↦
    hij ((Equiv.swap i ⟨0, by omega⟩).injective (by simpa using heq.symm))
  have hne1 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  simp [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne0.symm hne1]

theorem pairTransport_right (hN : 2 ≤ N) (i j : Fin N) :
    pairTransport hN i j j = ⟨1, by omega⟩ := by
  simp [pairTransport, Equiv.trans_apply]

theorem satisfies_instOneFormula_swap (hN : 1 ≤ N)
    (L₁ : GlobalConfig Loc Msg BufElem D 1 → AP → Prop) (i : Fin N)
    (π : ℕ → GlobalConfig Loc Msg BufElem D N) (φ : LTL.Formula AP) :
    LTL.Formula.Satisfies stateVal (fun t ↦ globalPerm (Equiv.swap i ⟨0, hN⟩) (π t))
        (instOneFormula L₁ ⟨0, hN⟩ φ) ↔
      LTL.Formula.Satisfies stateVal π (instOneFormula L₁ i φ) := by
  have h := satisfies_instOneFormula_globalPerm L₁ (Equiv.swap i ⟨0, hN⟩) i π φ
  simpa using h

theorem satisfies_instTwoFormula_pairTransport (hN : 2 ≤ N)
    (L₂ : GlobalConfig Loc Msg BufElem D 2 → AP → Prop) {i j : Fin N} (hij : i ≠ j)
    (π : ℕ → GlobalConfig Loc Msg BufElem D N) (φ : LTL.Formula AP) :
    LTL.Formula.Satisfies stateVal (fun t ↦ globalPerm (pairTransport hN i j) (π t))
        (instTwoFormula L₂ ⟨0, by omega⟩ ⟨1, by omega⟩ φ) ↔
      LTL.Formula.Satisfies stateVal π (instTwoFormula L₂ i j φ) := by
  have h := satisfies_instTwoFormula_globalPerm L₂ (pairTransport hN i j) i j π φ
  rwa [pairTransport_left hN hij, pairTransport_right hN i j] at h

theorem oneIndexObs_instOneFormula (hN : 1 ≤ N)
    (L₁ : GlobalConfig Loc Msg BufElem D 1 → AP → Prop) :
    OneIndexObs hN L₁ (fun κ a ↦ stateVal κ (fun κ' ↦ L₁ (projGlobalSingle ⟨0, hN⟩ κ') a)) :=
  fun _ _ ↦ Iff.rfl

theorem twoIndexObs_instTwoFormula (hN : 2 ≤ N)
    (L₂ : GlobalConfig Loc Msg BufElem D 2 → AP → Prop) :
    TwoIndexObs hN L₂ (fun κ a ↦ stateVal κ
      (fun κ' ↦ L₂ (projGlobalPair ⟨0, by omega⟩ ⟨1, by omega⟩ κ') a)) :=
  fun _ _ ↦ Iff.rfl

end IndexedSchemas

/-! ### Quantifier movement and general cutoff theorems -/

section GeneralCutoffs

section QuantifierMovement

variable {α AP : Type*}

/-- Proposition (`prop:MoveQuantifiersOne`): universal path quantification commutes with
`finAllConj` over `Fin N`. -/
theorem propMoveQuantifiersOne (val : α → AP → Prop) (PathN : Set (ℕ → α)) (N : ℕ)
    (ω : Fin N → LTL.Formula AP) :
    (∀ π ∈ PathN, LTL.Formula.Satisfies val π (finAllConj N ω)) ↔
      ∀ i : Fin N, ∀ π ∈ PathN, LTL.Formula.Satisfies val π (ω i) :=
  forall_satisfies_finAllConj_iff val PathN N ω

/-- Proposition (`prop:MoveQuantifiersTwo`): universal path quantification commutes with
`finNeqConj` over ordered distinct pairs in `Fin N`. -/
theorem propMoveQuantifiersTwo (val : α → AP → Prop) (PathN : Set (ℕ → α)) (N : ℕ)
    (ψ : Fin N → Fin N → LTL.Formula AP) :
    (∀ π ∈ PathN, LTL.Formula.Satisfies val π (finNeqConj N ψ)) ↔
      ∀ i j : Fin N, i ≠ j → ∀ π ∈ PathN, LTL.Formula.Satisfies val π (ψ i j) :=
  forall_satisfies_finNeqConj_iff val PathN N ψ

/-- Proposition (`prop:MoveQuantifiers`): `◇ □` commutes with finite pair conjunctions, preserving
next-freedom. -/
theorem propMoveQuantifiers (val : α → AP → Prop) (π : ℕ → α) (N : ℕ)
    (μ : Fin N → Fin N → LTL.Formula AP) (hμ : ∀ i j : Fin N, IsNextFree (μ i j)) :
    IsNextFree (finPairConj N μ).always.eventually ∧
      IsNextFree (finPairConj N (fun i j ↦ (μ i j).always.eventually)) ∧
      (LTL.Formula.Satisfies val π (finPairConj N μ).always.eventually ↔
        LTL.Formula.Satisfies val π (finPairConj N (fun i j ↦ (μ i j).always.eventually))) :=
  ⟨isNextFree_eventually_always_finPairConj N μ hμ,
    isNextFree_finPairConj_eventually_always N μ hμ,
    satisfies_eventually_always_finPairConj_iff val π N μ⟩

end QuantifierMovement

section CutoffEngine

variable {Loc Msg BufElem D AP : Type*} {N : ℕ}

private lemma nCutoffOneIndex_of_sym_te
    (Path : (n : ℕ) → (ℕ → GlobalConfig Loc Msg BufElem D n) → Prop) (hN : 1 ≤ N)
    (hsym : ∀ (α : Equiv.Perm (Fin N)) (π),
      Path N (fun t ↦ globalPerm α (π t)) ↔ Path N π)
    {L₁ : GlobalConfig Loc Msg BufElem D 1 → AP → Prop}
    (hte : TraceEquiv {π | Path N π} {π | Path 1 π}
      (fun κ a ↦ stateVal κ (fun κ' ↦ L₁ (projGlobalSingle ⟨0, hN⟩ κ') a)) L₁)
    (φ : LTL.Formula AP) :
    (∀ πₙ, Path N πₙ → LTL.Formula.Satisfies stateVal πₙ (finAllConj N (instOneFormula L₁ · φ))) ↔
      (∀ π₁, Path 1 π₁ → LTL.Formula.Satisfies L₁ π₁ φ) := by
  have hmq := propMoveQuantifiersOne stateVal {π | Path N π} N (instOneFormula L₁ · φ)
  simp only [Set.mem_ofPred_eq] at hmq
  rw [hmq]
  have h0 : (∀ i : Fin N, ∀ πₙ, Path N πₙ → LTL.Formula.Satisfies stateVal πₙ
      (instOneFormula L₁ i φ)) ↔ ∀ πₙ, Path N πₙ →
        LTL.Formula.Satisfies stateVal πₙ (instOneFormula L₁ ⟨0, hN⟩ φ) := by
    refine ⟨fun h ↦ h ⟨0, hN⟩, fun h i πₙ hπ ↦ ?_⟩
    exact (satisfies_instOneFormula_swap hN L₁ i πₙ φ).mp
      (h _ ((hsym (Equiv.swap i ⟨0, hN⟩) πₙ).mpr hπ))
  rw [h0]
  have hte' := hte.satisfies_iff φ
  simp only [Set.mem_ofPred_eq] at hte'
  convert hte' using 2 with πₙ
  rw [instOneFormula, satisfies_mapFormula]

private lemma nCutoffTwoIndexes_of_sym_te
    (Path : (n : ℕ) → (ℕ → GlobalConfig Loc Msg BufElem D n) → Prop) (hN : 2 ≤ N)
    (hsym : ∀ (α : Equiv.Perm (Fin N)) (π),
      Path N (fun t ↦ globalPerm α (π t)) ↔ Path N π)
    {L₂ : GlobalConfig Loc Msg BufElem D 2 → AP → Prop}
    (hte : TraceEquiv {π | Path N π} {π | Path 2 π}
      (fun κ a ↦ stateVal κ (fun κ' ↦ L₂ (projGlobalPair ⟨0, by omega⟩ ⟨1, by omega⟩ κ') a)) L₂)
    (φ : LTL.Formula AP) :
    (∀ πₙ, Path N πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finNeqConj N (fun i j ↦ instTwoFormula L₂ i j φ))) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies L₂ π₂ φ) := by
  have hmq := propMoveQuantifiersTwo stateVal {π | Path N π} N (fun i j ↦ instTwoFormula L₂ i j φ)
  simp only [Set.mem_ofPred_eq] at hmq
  rw [hmq]
  have h0 : (∀ i j : Fin N, i ≠ j → ∀ πₙ, Path N πₙ →
        LTL.Formula.Satisfies stateVal πₙ (instTwoFormula L₂ i j φ)) ↔
      ∀ πₙ, Path N πₙ → LTL.Formula.Satisfies stateVal πₙ
        (instTwoFormula L₂ ⟨0, by omega⟩ ⟨1, by omega⟩ φ) := by
    refine ⟨fun h ↦ h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]),
      fun h i j hij πₙ hπ ↦ ?_⟩
    exact (satisfies_instTwoFormula_pairTransport hN L₂ hij πₙ φ).mp
      (h _ ((hsym (pairTransport hN i j) πₙ).mpr hπ))
  rw [h0]
  have hte' := hte.satisfies_iff φ
  simp only [Set.mem_ofPred_eq] at hte'
  convert hte' using 2 with πₙ
  rw [instTwoFormula, satisfies_mapFormula]

end CutoffEngine

section CutoffTheorems

variable {Loc Msg D AP : Type*} (A : SymPointToPointAlg Loc Msg D) {N : ℕ}

private theorem teOne_symm {α₁ α₂ : Type*} {P₁ : (ℕ → α₁) → Prop} {P₂ : (ℕ → α₂) → Prop}
    {L₁ : α₁ → AP → Prop} {L₂ : α₂ → AP → Prop}
    (hte : TraceEquiv {π | P₁ π} {π | P₂ π} L₁ L₂) :
    TraceEquiv {π | P₂ π} {π | P₁ π} L₂ L₁ :=
  ⟨fun _ h ↦ let ⟨π₁, h1, hv⟩ := hte.2 _ h; ⟨π₁, h1, fun t p ↦ (hv t p).symm⟩,
   fun _ h ↦ let ⟨π₂, h2, hv⟩ := hte.1 _ h; ⟨π₂, h2, fun t p ↦ (hv t p).symm⟩⟩

/-- Theorem (`thm:NCutoffOneIndexNetysA`), unrestricted untimed admissible traces (`1 ≤ N`). -/
theorem thmNCutoffOneIndex_U (hN : 1 ≤ N) (L₁ : UntimedConfig Loc Msg D 1 → AP → Prop)
    (φ : LTL.Formula AP) :
    (∀ πₙ, IsAdmissibleU A πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finAllConj N (instOneFormula L₁ · φ))) ↔
      (∀ π₁, IsAdmissibleU A π₁ → LTL.Formula.Satisfies L₁ π₁ φ) :=
  nCutoffOneIndex_of_sym_te (fun _ π ↦ IsAdmissibleU A π) hN
    (fun α ↦ isAdmissibleU_globalPerm_iff A α)
    (teOne_symm (traceEquivOne_isAdmissibleU A hN (oneIndexObs_instOneFormula hN L₁))) φ

/-- One-index cutoff under synchronous admissible traces (`1 ≤ N`). -/
theorem thmNCutoffOneIndex_Sync (hN : 1 ≤ N) (L₁ : UntimedConfig Loc Msg D 1 → AP → Prop)
    (φ : LTL.Formula AP) :
    (∀ πₙ, IsAdmissibleSync A πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finAllConj N (instOneFormula L₁ · φ))) ↔
      (∀ π₁, IsAdmissibleSync A π₁ → LTL.Formula.Satisfies L₁ π₁ φ) :=
  nCutoffOneIndex_of_sym_te (fun _ π ↦ IsAdmissibleSync A π) hN
    (fun α ↦ isAdmissibleSync_globalPerm_iff A α)
    (teOne_symm (traceEquivOne_isAdmissibleSync A hN (oneIndexObs_instOneFormula hN L₁))) φ

/-- One-index cutoff under asynchronous admissible traces (`1 ≤ N`). -/
theorem thmNCutoffOneIndex_Async (hN : 1 ≤ N) (L₁ : UntimedConfig Loc Msg D 1 → AP → Prop)
    (φ : LTL.Formula AP) :
    (∀ πₙ, IsAdmissibleAsync A πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finAllConj N (instOneFormula L₁ · φ))) ↔
      (∀ π₁, IsAdmissibleAsync A π₁ → LTL.Formula.Satisfies L₁ π₁ φ) :=
  nCutoffOneIndex_of_sym_te (fun _ π ↦ IsAdmissibleAsync A π) hN
    (fun α ↦ isAdmissibleAsync_globalPerm_iff A α)
    (teOne_symm (traceEquivOne_isAdmissibleAsync A hN (oneIndexObs_instOneFormula hN L₁))) φ

/-- One-index cutoff under unconstrained timed admissible traces (`1 ≤ N`). -/
theorem thmNCutoffOneIndex_Timed (hN : 1 ≤ N) (L₁ : TimedConfig Loc Msg D 1 → AP → Prop)
    (φ : LTL.Formula AP) :
    (∀ πₙ, IsAdmissibleTimed A πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finAllConj N (instOneFormula L₁ · φ))) ↔
      (∀ π₁, IsAdmissibleTimed A π₁ → LTL.Formula.Satisfies L₁ π₁ φ) :=
  nCutoffOneIndex_of_sym_te (fun _ π ↦ IsAdmissibleTimed A π) hN
    (fun α ↦ isAdmissibleTimed_globalPerm_iff A α)
    (teOne_symm (traceEquivOne_isAdmissibleTimed A hN (oneIndexObs_instOneFormula hN L₁))) φ

/-- Theorem (`thm:NCutoffOneIndex`), partial synchrony admissible traces for arbitrary fixed
bounds `(Δ, Φ)` (`1 ≤ N`). -/
theorem thmNCutoffOneIndex (hN : 1 ≤ N) (Δ Φ : ℕ) (L₁ : TimedConfig Loc Msg D 1 → AP → Prop)
    (φ : LTL.Formula AP) :
    (∀ πₙ, IsAdmissiblePartialSync A Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finAllConj N (instOneFormula L₁ · φ))) ↔
      (∀ π₁, IsAdmissiblePartialSync A Δ Φ π₁ → LTL.Formula.Satisfies L₁ π₁ φ) :=
  nCutoffOneIndex_of_sym_te (fun _ π ↦ IsAdmissiblePartialSync A Δ Φ π) hN
    (fun α ↦ isAdmissiblePartialSync_globalPerm_iff A α Δ Φ)
    (teOne_symm (traceEquivOne_isAdmissiblePartialSync A hN Δ Φ
      (oneIndexObs_instOneFormula hN L₁))) φ

/-- One-index cutoff universally quantified over all unknown bounds `(Δ, Φ)`. -/
theorem thmNCutoffOneIndex_partialSync_allBounds (hN : 1 ≤ N)
    (L₁ : TimedConfig Loc Msg D 1 → AP → Prop) (φ : LTL.Formula AP) :
    (∀ Δ Φ πₙ, IsAdmissiblePartialSync A Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finAllConj N (instOneFormula L₁ · φ))) ↔
      (∀ Δ Φ π₁, IsAdmissiblePartialSync A Δ Φ π₁ → LTL.Formula.Satisfies L₁ π₁ φ) :=
  ⟨fun h Δ Φ ↦ (thmNCutoffOneIndex A hN Δ Φ L₁ φ).mp (h Δ Φ),
   fun h Δ Φ ↦ (thmNCutoffOneIndex A hN Δ Φ L₁ φ).mpr (h Δ Φ)⟩

/-- One-index cutoff over executions admitting some partial-synchrony bounds `(Δ, Φ)`. -/
theorem thmNCutoffOneIndex_partialSync_existsBounds (hN : 1 ≤ N)
    (L₁ : TimedConfig Loc Msg D 1 → AP → Prop) (φ : LTL.Formula AP) :
    (∀ πₙ, (∃ Δ Φ, IsAdmissiblePartialSync A Δ Φ πₙ) →
        LTL.Formula.Satisfies stateVal πₙ (finAllConj N (instOneFormula L₁ · φ))) ↔
      (∀ π₁, (∃ Δ Φ, IsAdmissiblePartialSync A Δ Φ π₁) → LTL.Formula.Satisfies L₁ π₁ φ) := by
  have h := thmNCutoffOneIndex_partialSync_allBounds A hN L₁ φ
  constructor
  · rintro H π₁ ⟨Δ, Φ, hπ⟩
    exact h.mp (fun Δ' Φ' πₙ hₙ ↦ H πₙ ⟨Δ', Φ', hₙ⟩) Δ Φ π₁ hπ
  · rintro H πₙ ⟨Δ, Φ, hπ⟩
    exact h.mpr (fun Δ' Φ' π₁ h₁ ↦ H π₁ ⟨Δ', Φ', h₁⟩) Δ Φ πₙ hπ

/-- Theorem (`thm:NCutoffTwoIndexesNetysA`), unrestricted untimed admissible traces (`2 ≤ N`). -/
theorem thmNCutoffTwoIndexes_U (hN : 2 ≤ N) (L₂ : UntimedConfig Loc Msg D 2 → AP → Prop)
    (φ : LTL.Formula AP) :
    (∀ πₙ, IsAdmissibleU A πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finNeqConj N (fun i j ↦ instTwoFormula L₂ i j φ))) ↔
      (∀ π₂, IsAdmissibleU A π₂ → LTL.Formula.Satisfies L₂ π₂ φ) :=
  nCutoffTwoIndexes_of_sym_te (fun _ π ↦ IsAdmissibleU A π) hN
    (fun α ↦ isAdmissibleU_globalPerm_iff A α)
    (teOne_symm (traceEquivTwo_isAdmissibleU A hN (twoIndexObs_instTwoFormula hN L₂))) φ

/-- Two-index cutoff under synchronous admissible traces (`2 ≤ N`). -/
theorem thmNCutoffTwoIndexes_Sync (hN : 2 ≤ N) (L₂ : UntimedConfig Loc Msg D 2 → AP → Prop)
    (φ : LTL.Formula AP) :
    (∀ πₙ, IsAdmissibleSync A πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finNeqConj N (fun i j ↦ instTwoFormula L₂ i j φ))) ↔
      (∀ π₂, IsAdmissibleSync A π₂ → LTL.Formula.Satisfies L₂ π₂ φ) :=
  nCutoffTwoIndexes_of_sym_te (fun _ π ↦ IsAdmissibleSync A π) hN
    (fun α ↦ isAdmissibleSync_globalPerm_iff A α)
    (teOne_symm (traceEquivTwo_isAdmissibleSync A hN (twoIndexObs_instTwoFormula hN L₂))) φ

/-- Two-index cutoff under asynchronous admissible traces (`2 ≤ N`). -/
theorem thmNCutoffTwoIndexes_Async (hN : 2 ≤ N) (L₂ : UntimedConfig Loc Msg D 2 → AP → Prop)
    (φ : LTL.Formula AP) :
    (∀ πₙ, IsAdmissibleAsync A πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finNeqConj N (fun i j ↦ instTwoFormula L₂ i j φ))) ↔
      (∀ π₂, IsAdmissibleAsync A π₂ → LTL.Formula.Satisfies L₂ π₂ φ) :=
  nCutoffTwoIndexes_of_sym_te (fun _ π ↦ IsAdmissibleAsync A π) hN
    (fun α ↦ isAdmissibleAsync_globalPerm_iff A α)
    (teOne_symm (traceEquivTwo_isAdmissibleAsync A hN (twoIndexObs_instTwoFormula hN L₂))) φ

/-- Two-index cutoff under unconstrained timed admissible traces (`2 ≤ N`). -/
theorem thmNCutoffTwoIndexes_Timed (hN : 2 ≤ N) (L₂ : TimedConfig Loc Msg D 2 → AP → Prop)
    (φ : LTL.Formula AP) :
    (∀ πₙ, IsAdmissibleTimed A πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finNeqConj N (fun i j ↦ instTwoFormula L₂ i j φ))) ↔
      (∀ π₂, IsAdmissibleTimed A π₂ → LTL.Formula.Satisfies L₂ π₂ φ) :=
  nCutoffTwoIndexes_of_sym_te (fun _ π ↦ IsAdmissibleTimed A π) hN
    (fun α ↦ isAdmissibleTimed_globalPerm_iff A α)
    (teOne_symm (traceEquivTwo_isAdmissibleTimed A hN (twoIndexObs_instTwoFormula hN L₂))) φ

/-- Theorem (`thm:NCutoffTwoIndexes`), partial synchrony admissible traces for arbitrary fixed
bounds `(Δ, Φ)` (`2 ≤ N`). -/
theorem thmNCutoffTwoIndexes (hN : 2 ≤ N) (Δ Φ : ℕ) (L₂ : TimedConfig Loc Msg D 2 → AP → Prop)
    (φ : LTL.Formula AP) :
    (∀ πₙ, IsAdmissiblePartialSync A Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finNeqConj N (fun i j ↦ instTwoFormula L₂ i j φ))) ↔
      (∀ π₂, IsAdmissiblePartialSync A Δ Φ π₂ → LTL.Formula.Satisfies L₂ π₂ φ) :=
  nCutoffTwoIndexes_of_sym_te (fun _ π ↦ IsAdmissiblePartialSync A Δ Φ π) hN
    (fun α ↦ isAdmissiblePartialSync_globalPerm_iff A α Δ Φ)
    (teOne_symm (traceEquivTwo_isAdmissiblePartialSync A hN Δ Φ
      (twoIndexObs_instTwoFormula hN L₂))) φ

/-- Two-index cutoff universally quantified over all unknown bounds `(Δ, Φ)`. -/
theorem thmNCutoffTwoIndexes_partialSync_allBounds (hN : 2 ≤ N)
    (L₂ : TimedConfig Loc Msg D 2 → AP → Prop) (φ : LTL.Formula AP) :
    (∀ Δ Φ πₙ, IsAdmissiblePartialSync A Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finNeqConj N (fun i j ↦ instTwoFormula L₂ i j φ))) ↔
      (∀ Δ Φ π₂, IsAdmissiblePartialSync A Δ Φ π₂ → LTL.Formula.Satisfies L₂ π₂ φ) :=
  ⟨fun h Δ Φ ↦ (thmNCutoffTwoIndexes A hN Δ Φ L₂ φ).mp (h Δ Φ),
   fun h Δ Φ ↦ (thmNCutoffTwoIndexes A hN Δ Φ L₂ φ).mpr (h Δ Φ)⟩

/-- Two-index cutoff over executions admitting some partial-synchrony bounds `(Δ, Φ)`. -/
theorem thmNCutoffTwoIndexes_partialSync_existsBounds (hN : 2 ≤ N)
    (L₂ : TimedConfig Loc Msg D 2 → AP → Prop) (φ : LTL.Formula AP) :
    (∀ πₙ, (∃ Δ Φ, IsAdmissiblePartialSync A Δ Φ πₙ) →
        LTL.Formula.Satisfies stateVal πₙ (finNeqConj N (fun i j ↦ instTwoFormula L₂ i j φ))) ↔
      (∀ π₂, (∃ Δ Φ, IsAdmissiblePartialSync A Δ Φ π₂) → LTL.Formula.Satisfies L₂ π₂ φ) := by
  have h := thmNCutoffTwoIndexes_partialSync_allBounds A hN L₂ φ
  constructor
  · rintro H π₂ ⟨Δ, Φ, hπ⟩
    exact h.mp (fun Δ' Φ' πₙ hₙ ↦ H πₙ ⟨Δ', Φ', hₙ⟩) Δ Φ π₂ hπ
  · rintro H πₙ ⟨Δ, Φ, hπ⟩
    exact h.mpr (fun Δ' Φ' π₂ h₂ ↦ H π₂ ⟨Δ', Φ', h₂⟩) Δ Φ πₙ hπ

/-! #### Equivalence with direct sub-round runs for `LTL\X` (`IsNextFree`) formulas -/

private theorem forall_admissible_iff_subround_aux {State : Type*} {val : State → AP → Prop}
    {Adm Sub : (ℕ → State) → Prop} (hof : ∀ {π}, Sub π → Adm π)
    (hwit : ∀ {π}, Adm π → ∃ π', StutterEquiv π π' ∧ Sub π')
    {φ : LTL.Formula AP} (hxf : IsNextFree φ) :
    (∀ π, Adm π → LTL.Formula.Satisfies val π φ) ↔
      (∀ π', Sub π' → LTL.Formula.Satisfies val π' φ) :=
  ⟨fun h π' hs ↦ h π' (hof hs), fun h _ ha ↦ by
    obtain ⟨π', hse, hs⟩ := hwit ha
    exact (hxf.satisfies_congr_of_stutterEquiv_trace val hse).mpr (h π' hs)⟩

theorem forall_isAdmissibleU_iff_subround (val : UntimedConfig Loc Msg D N → AP → Prop)
    {φ : LTL.Formula AP} (hxf : IsNextFree φ) :
    (∀ π, IsAdmissibleU A π → LTL.Formula.Satisfies val π φ) ↔
      (∀ π', IsUntimedSubroundRun A π' → LTL.Formula.Satisfies val π' φ) :=
  forall_admissible_iff_subround_aux isAdmissibleU_of_subround (fun h ↦ h.2) hxf

theorem forall_isAdmissibleSync_iff_subround (val : UntimedConfig Loc Msg D N → AP → Prop)
    {φ : LTL.Formula AP} (hxf : IsNextFree φ) :
    (∀ π, IsAdmissibleSync A π → LTL.Formula.Satisfies val π φ) ↔
      (∀ π', IsSyncSubroundRun A π' → LTL.Formula.Satisfies val π' φ) :=
  forall_admissible_iff_subround_aux isAdmissibleSync_of_subround (fun h ↦ h.2) hxf

theorem forall_isAdmissibleAsync_iff_subround (val : UntimedConfig Loc Msg D N → AP → Prop)
    {φ : LTL.Formula AP} (hxf : IsNextFree φ) :
    (∀ π, IsAdmissibleAsync A π → LTL.Formula.Satisfies val π φ) ↔
      (∀ π', IsAsyncSubroundRun A π' → LTL.Formula.Satisfies val π' φ) :=
  forall_admissible_iff_subround_aux isAdmissibleAsync_of_subround (fun h ↦ h.2) hxf

theorem forall_isAdmissibleTimed_iff_subround (val : TimedConfig Loc Msg D N → AP → Prop)
    {φ : LTL.Formula AP} (hxf : IsNextFree φ) :
    (∀ π, IsAdmissibleTimed A π → LTL.Formula.Satisfies val π φ) ↔
      (∀ π', IsTimedSubroundRun A π' → LTL.Formula.Satisfies val π' φ) :=
  forall_admissible_iff_subround_aux isAdmissibleTimed_of_subround (fun h ↦ h.2) hxf

theorem forall_isAdmissiblePartialSync_iff_subround (Δ Φ : ℕ)
    (val : TimedConfig Loc Msg D N → AP → Prop) {φ : LTL.Formula AP} (hxf : IsNextFree φ) :
    (∀ π, IsAdmissiblePartialSync A Δ Φ π → LTL.Formula.Satisfies val π φ) ↔
      (∀ π', IsAdmissiblePartialSyncSubround A Δ Φ π' → LTL.Formula.Satisfies val π' φ) :=
  forall_admissible_iff_subround_aux isAdmissiblePartialSync_of_subround (fun h ↦ h.2) hxf

/-- Sub-round one-index cutoff for next-free formulas under partial synchrony (`1 ≤ N`). -/
theorem thmNCutoffOneIndex_subround (hN : 1 ≤ N) (Δ Φ : ℕ)
    (L₁ : TimedConfig Loc Msg D 1 → AP → Prop) {φ : LTL.Formula AP} (hxf : IsNextFree φ) :
    (∀ πₙ, IsAdmissiblePartialSyncSubround A Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finAllConj N (instOneFormula L₁ · φ))) ↔
      (∀ π₁, IsAdmissiblePartialSyncSubround A Δ Φ π₁ → LTL.Formula.Satisfies L₁ π₁ φ) := by
  have hxfN : IsNextFree (finAllConj N (instOneFormula L₁ · φ)) := by simp [hxf]
  rw [← forall_isAdmissiblePartialSync_iff_subround A Δ Φ stateVal hxfN,
      ← forall_isAdmissiblePartialSync_iff_subround A Δ Φ L₁ hxf]
  exact thmNCutoffOneIndex A hN Δ Φ L₁ φ

/-- Sub-round two-index cutoff for next-free formulas under partial synchrony (`2 ≤ N`). -/
theorem thmNCutoffTwoIndexes_subround (hN : 2 ≤ N) (Δ Φ : ℕ)
    (L₂ : TimedConfig Loc Msg D 2 → AP → Prop) {φ : LTL.Formula AP} (hxf : IsNextFree φ) :
    (∀ πₙ, IsAdmissiblePartialSyncSubround A Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finNeqConj N (fun i j ↦ instTwoFormula L₂ i j φ))) ↔
      (∀ π₂, IsAdmissiblePartialSyncSubround A Δ Φ π₂ → LTL.Formula.Satisfies L₂ π₂ φ) := by
  have hxfN : IsNextFree (finNeqConj N (fun i j ↦ instTwoFormula L₂ i j φ)) := by simp [hxf]
  rw [← forall_isAdmissiblePartialSync_iff_subround A Δ Φ stateVal hxfN,
      ← forall_isAdmissiblePartialSync_iff_subround A Δ Φ L₂ hxf]
  exact thmNCutoffTwoIndexes A hN Δ Φ L₂ φ

end CutoffTheorems

end GeneralCutoffs

/-! ### Crash permanence vs. always-correct semantics (`preliminaries.tex` Footnote 1) -/

section AlwaysCorrectEquivalence

/-- Trace-level correctness predicate from `[CT96]`: process `p` never crashes at any step. -/
def AlwaysCorrect {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) (p : Fin N) : Prop :=
  ∀ t, IsCorrectProc (π t) p

/-- Definitional unfolding of `AlwaysCorrect`. -/
lemma alwaysCorrect_def {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) (p : Fin N) :
    AlwaysCorrect π p = ∀ t, IsCorrectProc (π t) p := rfl

private lemma exists_stabilized_correct_pair {BufElem : Type*} {N : ℕ}
    {π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N}
    (hperm : ∀ p t t', t ≤ t' → ¬ IsCorrectProc (π t) p → ¬ IsCorrectProc (π t') p)
    (p q : Fin N) :
    ∃ T, ∀ t ≥ T,
      (IsCorrectProc (π t) p ↔ AlwaysCorrect π p) ∧
      (IsCorrectProc (π t) q ↔ AlwaysCorrect π q) := by
  classical
  have h1 : ∃ T₁, ∀ t ≥ T₁, IsCorrectProc (π t) p ↔ AlwaysCorrect π p := by
    by_cases hp : AlwaysCorrect π p
    · exact ⟨0, fun t _ ↦ ⟨fun _ ↦ hp, fun _ ↦ hp t⟩⟩
    · simp only [AlwaysCorrect, not_forall] at hp
      obtain ⟨T₁, hT₁⟩ := hp
      exact ⟨T₁, fun t ht ↦
        ⟨fun hcp _ ↦ False.elim (hperm p T₁ t ht hT₁ hcp), fun ha ↦ ha t⟩⟩
  have h2 : ∃ T₂, ∀ t ≥ T₂, IsCorrectProc (π t) q ↔ AlwaysCorrect π q := by
    by_cases hq : AlwaysCorrect π q
    · exact ⟨0, fun t _ ↦ ⟨fun _ ↦ hq, fun _ ↦ hq t⟩⟩
    · simp only [AlwaysCorrect, not_forall] at hq
      obtain ⟨T₂, hT₂⟩ := hq
      exact ⟨T₂, fun t ht ↦
        ⟨fun hcq _ ↦ False.elim (hperm q T₂ t ht hT₂ hcq), fun ha ↦ ha t⟩⟩
  obtain ⟨T₁, hT₁⟩ := h1
  obtain ⟨T₂, hT₂⟩ := h2
  exact ⟨max T₁ T₂, fun t ht ↦ ⟨hT₁ t (le_trans (le_max_left _ _) ht),
    hT₂ t (le_trans (le_max_right _ _) ht)⟩⟩

/-- For any trace with permanent crashes (`preliminaries.tex` Footnote 1), state-based Eventual
Strong Accuracy coincides with the always-correct formulation. -/
theorem ct_eventualStrongAccuracy_alwaysCorrect_iff {BufElem : Type*} {N : ℕ}
    {π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N}
    (hperm : ∀ p t t', t ≤ t' → ¬ IsCorrectProc (π t) p → ¬ IsCorrectProc (π t') p) :
    LTL.Formula.Satisfies stateVal π (eventualStrongAccuracyLTL BufElem N) ↔
      ∀ p q : Fin N, ∃ t₀, ∀ t ≥ t₀,
        AlwaysCorrect π p ∧ AlwaysCorrect π q → ¬ IsSuspected (π t) p q := by
  rw [satisfies_eventualStrongAccuracyLTL_iff]
  refine ⟨fun h p q ↦ ?_, fun h p q ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := (satisfies_pairESAFormula_iff π p q).mp (h p q)
    obtain ⟨T, hT⟩ := exists_stabilized_correct_pair hperm p q
    exact ⟨max t₀ T, fun t ht ⟨hp, hq⟩ ↦ ht₀ t (le_trans (le_max_left _ _) ht)
      ⟨(hT t (le_trans (le_max_right _ _) ht)).1.mpr hp,
       (hT t (le_trans (le_max_right _ _) ht)).2.mpr hq⟩⟩
  · rw [satisfies_pairESAFormula_iff]
    obtain ⟨t₀, ht₀⟩ := h p q
    obtain ⟨T, hT⟩ := exists_stabilized_correct_pair hperm p q
    exact ⟨max t₀ T, fun t ht ⟨hp, hq⟩ ↦ ht₀ t (le_trans (le_max_left _ _) ht)
      ⟨(hT t (le_trans (le_max_right _ _) ht)).1.mp hp,
       (hT t (le_trans (le_max_right _ _) ht)).2.mp hq⟩⟩

/-- For any trace with permanent crashes (`preliminaries.tex` Footnote 1), state-based Strong
Completeness coincides with the always-correct formulation. -/
theorem ct_strongCompleteness_alwaysCorrect_iff {BufElem : Type*} {N : ℕ}
    {π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N}
    (hperm : ∀ p t t', t ≤ t' → ¬ IsCorrectProc (π t) p → ¬ IsCorrectProc (π t') p) :
    LTL.Formula.Satisfies stateVal π (strongCompletenessLTL BufElem N) ↔
      ∀ p q : Fin N, ∃ t₀, ∀ t ≥ t₀,
        AlwaysCorrect π p ∧ ¬ AlwaysCorrect π q → IsSuspected (π t) p q := by
  rw [satisfies_strongCompletenessLTL_iff]
  refine ⟨fun h p q ↦ ?_, fun h p q ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := (satisfies_pairSCFormula_iff π p q).mp (h p q)
    obtain ⟨T, hT⟩ := exists_stabilized_correct_pair hperm p q
    exact ⟨max t₀ T, fun t ht ⟨hp, hnq⟩ ↦ ht₀ t (le_trans (le_max_left _ _) ht)
      ⟨(hT t (le_trans (le_max_right _ _) ht)).1.mpr hp,
       fun hcq ↦ hnq ((hT t (le_trans (le_max_right _ _) ht)).2.mp hcq)⟩⟩
  · rw [satisfies_pairSCFormula_iff]
    obtain ⟨t₀, ht₀⟩ := h p q
    obtain ⟨T, hT⟩ := exists_stabilized_correct_pair hperm p q
    exact ⟨max t₀ T, fun t ht ⟨hp, hnq⟩ ↦ ht₀ t (le_trans (le_max_left _ _) ht)
      ⟨(hT t (le_trans (le_max_right _ _) ht)).1.mp hp,
       fun hq ↦ hnq ((hT t (le_trans (le_max_right _ _) ht)).2.mpr hq)⟩⟩

end AlwaysCorrectEquivalence

/-! ### Chandra–Toueg cutoff verification and `(1, 0)` symmetry reduction -/

section ChandraTouegCutoffs

section BridgeLemmas

private lemma satisfies_precomp {α β AP : Type*} (val : β → AP → Prop) (f : α → β)
    (π : ℕ → α) (φ : LTL.Formula AP) :
    LTL.Formula.Satisfies (fun s p ↦ val (f s) p) π φ ↔
      LTL.Formula.Satisfies val (fun t ↦ f (π t)) φ := by
  induction φ generalizing π with
  | top | bot | atom _ => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | next _ ih =>
    simp only [LTL.Formula.satisfies_next]
    exact ih (fun t ↦ π (t + 1))
  | untilOp _ _ ih₁ ih₂ =>
    simp only [LTL.Formula.satisfies_untilOp]
    constructor
    · rintro ⟨j, hj, hprev⟩
      exact ⟨j, (ih₂ (fun t ↦ π (t + j))).mp hj, fun i hi ↦ (ih₁ (fun t ↦ π (t + i))).mp
        (hprev i hi)⟩
    · rintro ⟨j, hj, hprev⟩
      exact ⟨j, (ih₂ (fun t ↦ π (t + j))).mpr hj, fun i hi ↦ (ih₁ (fun t ↦ π (t + i))).mpr
        (hprev i hi)⟩

private lemma satisfies_instOneFormula_stateVal {Loc Msg BufElem D : Type*} {N : ℕ}
    (i : Fin N) (π : ℕ → GlobalConfig Loc Msg BufElem D N)
    (φ : LTL.Formula (GlobalConfig Loc Msg BufElem D 1 → Prop)) :
    LTL.Formula.Satisfies (AP := GlobalConfig Loc Msg BufElem D N → Prop) stateVal π
        (instOneFormula stateVal i φ) ↔
      LTL.Formula.Satisfies stateVal (fun t ↦ projGlobalSingle i (π t)) φ := by
  rw [instOneFormula, satisfies_mapFormula]
  exact satisfies_precomp stateVal (projGlobalSingle i) π φ

private lemma satisfies_instTwoFormula_stateVal {Loc Msg BufElem D : Type*} {N : ℕ}
    (i j : Fin N) (π : ℕ → GlobalConfig Loc Msg BufElem D N)
    (φ : LTL.Formula (GlobalConfig Loc Msg BufElem D 2 → Prop)) :
    LTL.Formula.Satisfies stateVal π (instTwoFormula stateVal i j φ) ↔
      LTL.Formula.Satisfies stateVal (fun t ↦ projGlobalPair i j (π t)) φ := by
  rw [instTwoFormula, satisfies_mapFormula]
  exact satisfies_precomp stateVal (projGlobalPair i j) π φ

private lemma isCorrectProc_projGlobalPair_zero {BufElem : Type*} {N : ℕ} (i j : Fin N)
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) :
    IsCorrectProc (projGlobalPair i j κ) 0 ↔ IsCorrectProc κ i := Iff.rfl

private lemma isCorrectProc_projGlobalPair_one {BufElem : Type*} {N : ℕ} (i j : Fin N)
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) :
    IsCorrectProc (projGlobalPair i j κ) 1 ↔ IsCorrectProc κ j := Iff.rfl

private lemma isSuspected_projGlobalPair_zero_one {BufElem : Type*} {N : ℕ} (i j : Fin N)
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) :
    IsSuspected (projGlobalPair i j κ) 0 1 ↔ IsSuspected κ i j := Iff.rfl

private lemma isCorrectProc_projGlobalSingle_zero {BufElem : Type*} {N : ℕ} (i : Fin N)
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) :
    IsCorrectProc (projGlobalSingle i κ) 0 ↔ IsCorrectProc κ i := Iff.rfl

private lemma isSuspected_projGlobalSingle_zero {BufElem : Type*} {N : ℕ} (i : Fin N)
    (κ : GlobalConfig CTLoc Unit BufElem CTDatum N) :
    IsSuspected (projGlobalSingle i κ) 0 0 ↔ IsSuspected κ i i := Iff.rfl

private lemma satisfies_instOne_pairSA {BufElem : Type*} {N : ℕ} (i : Fin N)
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) :
    LTL.Formula.Satisfies stateVal π
        (instOneFormula stateVal i (pairSAFormula (BufElem := BufElem) 0 0)) ↔
      LTL.Formula.Satisfies stateVal π (pairSAFormula i i) := by
  rw [satisfies_instOneFormula_stateVal, satisfies_pairSAFormula_iff, satisfies_pairSAFormula_iff]
  simp only [isCorrectProc_projGlobalSingle_zero, isSuspected_projGlobalSingle_zero]

private lemma satisfies_instOne_pairESA {BufElem : Type*} {N : ℕ} (i : Fin N)
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) :
    LTL.Formula.Satisfies stateVal π
        (instOneFormula stateVal i (pairESAFormula (BufElem := BufElem) 0 0)) ↔
      LTL.Formula.Satisfies stateVal π (pairESAFormula i i) := by
  rw [satisfies_instOneFormula_stateVal, satisfies_pairESAFormula_iff, satisfies_pairESAFormula_iff]
  simp only [isCorrectProc_projGlobalSingle_zero, isSuspected_projGlobalSingle_zero]

private lemma satisfies_instTwo_pairSA {BufElem : Type*} {N : ℕ} (i j : Fin N)
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) :
    LTL.Formula.Satisfies stateVal π
        (instTwoFormula stateVal i j (pairSAFormula (BufElem := BufElem) 0 1)) ↔
      LTL.Formula.Satisfies stateVal π (pairSAFormula i j) := by
  rw [satisfies_instTwoFormula_stateVal, satisfies_pairSAFormula_iff, satisfies_pairSAFormula_iff]
  simp only [isCorrectProc_projGlobalPair_zero, isCorrectProc_projGlobalPair_one,
    isSuspected_projGlobalPair_zero_one]

private lemma satisfies_instTwo_pairESA {BufElem : Type*} {N : ℕ} (i j : Fin N)
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) :
    LTL.Formula.Satisfies stateVal π
        (instTwoFormula stateVal i j (pairESAFormula (BufElem := BufElem) 0 1)) ↔
      LTL.Formula.Satisfies stateVal π (pairESAFormula i j) := by
  rw [satisfies_instTwoFormula_stateVal, satisfies_pairESAFormula_iff, satisfies_pairESAFormula_iff]
  simp only [isCorrectProc_projGlobalPair_zero, isCorrectProc_projGlobalPair_one,
    isSuspected_projGlobalPair_zero_one]

private lemma satisfies_instTwo_pairSC {BufElem : Type*} {N : ℕ} (i j : Fin N)
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) :
    LTL.Formula.Satisfies stateVal π
        (instTwoFormula stateVal i j (pairSCFormula (BufElem := BufElem) 0 1)) ↔
      LTL.Formula.Satisfies stateVal π (pairSCFormula i j) := by
  rw [satisfies_instTwoFormula_stateVal, satisfies_pairSCFormula_iff, satisfies_pairSCFormula_iff]
  simp only [isCorrectProc_projGlobalPair_zero, isCorrectProc_projGlobalPair_one,
    isSuspected_projGlobalPair_zero_one]

private lemma sc_diag_taut {BufElem : Type*} {N : ℕ}
    (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum N) (p : Fin N) :
    LTL.Formula.Satisfies stateVal π (pairSCFormula p p) := by
  rw [satisfies_pairSCFormula_iff]
  exact ⟨0, fun _ _ ⟨hc, hnc⟩ ↦ False.elim (hnc hc)⟩

end BridgeLemmas

section GenericCTCutoffs

private lemma ct_sc_cutoff_engine {BufElem : Type*} {N : ℕ} (hN : 2 ≤ N)
    (Path : (n : ℕ) → (ℕ → GlobalConfig CTLoc Unit BufElem CTDatum n) → Prop)
    (hsym2 : ∀ (α : Equiv.Perm (Fin 2)) (π), Path 2 (fun t ↦ globalPerm α (π t)) ↔ Path 2 π)
    (hcut2 : ∀ n, 2 ≤ n → ∀ φ,
      (∀ πₙ, Path n πₙ →
        LTL.Formula.Satisfies stateVal πₙ
          (finNeqConj n (fun i j ↦ instTwoFormula stateVal i j φ))) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ φ)) :
    ((∀ πₙ, Path N πₙ → LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL BufElem N)) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (strongCompletenessLTL BufElem 2))) ∧
    ((∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (strongCompletenessLTL BufElem 2)) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (pairSCFormula 1 0))) := by
  have hneq : ∀ n, 2 ≤ n →
      ((∀ πₙ, Path n πₙ → LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL BufElem n)) ↔
        (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (pairSCFormula 0 1))) := fun n hn ↦ by
    have hs1 : (∀ πₙ, Path n πₙ → LTL.Formula.Satisfies stateVal πₙ
        (strongCompletenessLTL BufElem n)) ↔
        ∀ πₙ, Path n πₙ → LTL.Formula.Satisfies stateVal πₙ
          (finNeqConj n (fun i j ↦ instTwoFormula stateVal i j (pairSCFormula 0 1))) := by
      refine forall₂_congr fun πₙ _ ↦ ?_
      rw [satisfies_strongCompletenessLTL_iff, satisfies_finNeqConj]
      constructor
      · intro h i j _
        exact (satisfies_instTwo_pairSC i j πₙ).mpr (h i j)
      · intro h i j
        by_cases hij : i = j
        · subst hij; exact sc_diag_taut πₙ i
        · exact (satisfies_instTwo_pairSC i j πₙ).mp (h i j hij)
    exact hs1.trans (hcut2 n hn (pairSCFormula 0 1))
  have hswap : (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (pairSCFormula 0 1)) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (pairSCFormula 1 0)) := by
    refine ⟨fun h π₂ hπ₂ ↦ ?_, fun h π₂ hπ₂ ↦ ?_⟩
    · have hp := h _ ((hsym2 (Equiv.swap 0 1) π₂).mpr hπ₂)
      rw [satisfies_pairSCFormula_iff] at hp ⊢
      simpa [isCorrectProc_iff, isSuspected_iff] using hp
    · have hp := h _ ((hsym2 (Equiv.swap 0 1) π₂).mpr hπ₂)
      rw [satisfies_pairSCFormula_iff] at hp ⊢
      simpa [isCorrectProc_iff, isSuspected_iff] using hp
  exact ⟨(hneq N hN).trans (hneq 2 le_rfl).symm, (hneq 2 le_rfl).trans hswap⟩

private lemma ct_sa_or_esa_cutoff_engine {BufElem : Type*} {N : ℕ} (hN : 2 ≤ N)
    (Path : (n : ℕ) → (ℕ → GlobalConfig CTLoc Unit BufElem CTDatum n) → Prop)
    (hsym2 : ∀ (α : Equiv.Perm (Fin 2)) (π), Path 2 (fun t ↦ globalPerm α (π t)) ↔ Path 2 π)
    (hcut1 : ∀ n, 1 ≤ n → ∀ φ,
      (∀ πₙ, Path n πₙ →
        LTL.Formula.Satisfies stateVal πₙ (finAllConj n (instOneFormula stateVal · φ))) ↔
      (∀ π₁, Path 1 π₁ → LTL.Formula.Satisfies stateVal π₁ φ))
    (hcut2 : ∀ n, 2 ≤ n → ∀ φ,
      (∀ πₙ, Path n πₙ →
        LTL.Formula.Satisfies stateVal πₙ
          (finNeqConj n (fun i j ↦ instTwoFormula stateVal i j φ))) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ φ))
    (globalF : ∀ n, LTL.Formula (GlobalConfig CTLoc Unit BufElem CTDatum n → Prop))
    (pairF : ∀ {n}, Fin n → Fin n → LTL.Formula (GlobalConfig CTLoc Unit BufElem CTDatum n → Prop))
    (hglobal : ∀ {n} (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum n),
      LTL.Formula.Satisfies stateVal π (globalF n) ↔
        ∀ p q, LTL.Formula.Satisfies stateVal π (pairF p q))
    (hinst1 : ∀ {n} (i : Fin n) (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum n),
      LTL.Formula.Satisfies stateVal π (instOneFormula stateVal i (pairF 0 0)) ↔
        LTL.Formula.Satisfies stateVal π (pairF i i))
    (hinst2 : ∀ {n} (i j : Fin n) (π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum n),
      LTL.Formula.Satisfies stateVal π (instTwoFormula stateVal i j (pairF 0 1)) ↔
        LTL.Formula.Satisfies stateVal π (pairF i j))
    (hswap_pair : ∀ π : ℕ → GlobalConfig CTLoc Unit BufElem CTDatum 2,
      LTL.Formula.Satisfies stateVal (fun t ↦ globalPerm (Equiv.swap 0 1) (π t)) (pairF 0 1) ↔
        LTL.Formula.Satisfies stateVal π (pairF 1 0)) :
    ((∀ πₙ, Path N πₙ → LTL.Formula.Satisfies stateVal πₙ (globalF N)) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (globalF 2)) ∧
      (∀ π₁, Path 1 π₁ → LTL.Formula.Satisfies stateVal π₁ (globalF 1))) ∧
    ((∀ πₙ, Path N πₙ → LTL.Formula.Satisfies stateVal πₙ (globalF N)) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (globalF 2))) ∧
    ((∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (globalF 2)) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (pairF 1 0)) ∧
      (∀ π₁, Path 1 π₁ → LTL.Formula.Satisfies stateVal π₁ (pairF 0 0))) := by
  have hsplit : ∀ n, 2 ≤ n →
      ((∀ πₙ, Path n πₙ → LTL.Formula.Satisfies stateVal πₙ (globalF n)) ↔
        (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (pairF 0 1)) ∧
        (∀ π₁, Path 1 π₁ → LTL.Formula.Satisfies stateVal π₁ (pairF 0 0))) := fun n hn ↦ by
    have h1 : (∀ πₙ, Path n πₙ → LTL.Formula.Satisfies stateVal πₙ (globalF n)) ↔
        (∀ πₙ, Path n πₙ → LTL.Formula.Satisfies stateVal πₙ
          (finNeqConj n (fun i j ↦ instTwoFormula stateVal i j (pairF 0 1)))) ∧
        (∀ πₙ, Path n πₙ → LTL.Formula.Satisfies stateVal πₙ
          (finAllConj n (instOneFormula stateVal · (pairF 0 0)))) := by
      simp only [hglobal, satisfies_finNeqConj, satisfies_finAllConj, hinst1, hinst2]
      constructor
      · intro h
        exact ⟨fun πₙ hπ i j _ ↦ h πₙ hπ i j, fun πₙ hπ i ↦ h πₙ hπ i i⟩
      · rintro ⟨hne, hd⟩ πₙ hπ i j
        by_cases hij : i = j
        · subst hij; exact hd πₙ hπ i
        · exact hne πₙ hπ i j hij
    rw [h1, hcut2 n hn (pairF 0 1), hcut1 n (by omega) (pairF 0 0)]
  have h1_pair : (∀ π₁, Path 1 π₁ → LTL.Formula.Satisfies stateVal π₁ (globalF 1)) ↔
      (∀ π₁, Path 1 π₁ → LTL.Formula.Satisfies stateVal π₁ (pairF 0 0)) := by
    refine forall₂_congr fun π₁ _ ↦ ?_
    rw [hglobal]
    exact ⟨fun h ↦ h 0 0, fun h p q ↦ by
      rw [Subsingleton.elim p 0, Subsingleton.elim q 0]; exact h⟩
  have hswap : (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (pairF 0 1)) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (pairF 1 0)) := by
    refine ⟨fun h π₂ hπ₂ ↦ ?_, fun h π₂ hπ₂ ↦ ?_⟩
    · exact (hswap_pair π₂).mp (h _ ((hsym2 (Equiv.swap 0 1) π₂).mpr hπ₂))
    · have h' := h _ ((hsym2 (Equiv.swap 0 1) π₂).mpr hπ₂)
      have hinvol : (fun t ↦ globalPerm (Equiv.swap (0 : Fin 2) 1)
          (globalPerm (Equiv.swap (0 : Fin 2) 1) (π₂ t))) = π₂ := by
        funext t; exact globalPerm_swap_involutive 0 1 (π₂ t)
      have hp := (hswap_pair (fun t ↦ globalPerm (Equiv.swap 0 1) (π₂ t))).mpr h'
      rwa [hinvol] at hp
  have h2only : (∀ πₙ, Path N πₙ → LTL.Formula.Satisfies stateVal πₙ (globalF N)) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (globalF 2)) :=
    (hsplit N hN).trans (hsplit 2 le_rfl).symm
  have h2and1 : (∀ πₙ, Path N πₙ → LTL.Formula.Satisfies stateVal πₙ (globalF N)) ↔
      (∀ π₂, Path 2 π₂ → LTL.Formula.Satisfies stateVal π₂ (globalF 2)) ∧
      (∀ π₁, Path 1 π₁ → LTL.Formula.Satisfies stateVal π₁ (globalF 1)) := by
    constructor
    · intro hN'
      exact ⟨h2only.mp hN', h1_pair.mpr ((hsplit N hN).mp hN').2⟩
    · exact fun h ↦ h2only.mpr h.1
  exact ⟨h2and1, h2only, (hsplit 2 le_rfl).trans (and_congr hswap Iff.rfl)⟩

end GenericCTCutoffs

section RegimesAndSymmetryReduction

variable (timeoutInit : ℕ) {N : ℕ}

private theorem ct_sc_partialSync_pair (hN : 2 ≤ N) (Δ Φ : ℕ) :
    ((∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL (Unit × ℕ) N)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongCompletenessLTL (Unit × ℕ) 2))) ∧
    ((∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongCompletenessLTL (Unit × ℕ) 2)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (pairSCFormula (N := 2) 1 0))) :=
  ct_sc_cutoff_engine hN (fun _ π ↦ IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π)
    (fun α ↦ isAdmissiblePartialSync_globalPerm_iff (chandraTouegAlg timeoutInit) α Δ Φ)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes (chandraTouegAlg timeoutInit) hn Δ Φ stateVal φ)

private theorem ct_esa_partialSync_triple (hN : 2 ≤ N) (Δ Φ : ℕ) :
    ((∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (eventualStrongAccuracyLTL (Unit × ℕ) N)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (eventualStrongAccuracyLTL (Unit × ℕ) 2)) ∧
      (∀ π₁, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₁ →
        LTL.Formula.Satisfies stateVal π₁ (eventualStrongAccuracyLTL (Unit × ℕ) 1))) ∧
    ((∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (eventualStrongAccuracyLTL (Unit × ℕ) N)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (eventualStrongAccuracyLTL (Unit × ℕ) 2))) ∧
    ((∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (eventualStrongAccuracyLTL (Unit × ℕ) 2)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (pairESAFormula (N := 2) 1 0)) ∧
      (∀ π₁, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₁ →
        LTL.Formula.Satisfies stateVal π₁ (pairESAFormula (N := 1) 0 0))) :=
  ct_sa_or_esa_cutoff_engine hN
    (fun _ π ↦ IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π)
    (fun α ↦ isAdmissiblePartialSync_globalPerm_iff (chandraTouegAlg timeoutInit) α Δ Φ)
    (fun _ hn φ ↦ thmNCutoffOneIndex (chandraTouegAlg timeoutInit) hn Δ Φ stateVal φ)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes (chandraTouegAlg timeoutInit) hn Δ Φ stateVal φ)
    (eventualStrongAccuracyLTL (Unit × ℕ)) pairESAFormula
    satisfies_eventualStrongAccuracyLTL_iff satisfies_instOne_pairESA satisfies_instTwo_pairESA
    (fun π ↦ by
      rw [satisfies_pairESAFormula_iff, satisfies_pairESAFormula_iff]
      simp [isCorrectProc_iff, isSuspected_iff])

private theorem ct_sa_partialSync_triple (hN : 2 ≤ N) (Δ Φ : ℕ) :
    ((∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongAccuracyLTL (Unit × ℕ) N)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongAccuracyLTL (Unit × ℕ) 2)) ∧
      (∀ π₁, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₁ →
        LTL.Formula.Satisfies stateVal π₁ (strongAccuracyLTL (Unit × ℕ) 1))) ∧
    ((∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongAccuracyLTL (Unit × ℕ) N)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongAccuracyLTL (Unit × ℕ) 2))) ∧
    ((∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongAccuracyLTL (Unit × ℕ) 2)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (pairSAFormula (N := 2) 1 0)) ∧
      (∀ π₁, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₁ →
        LTL.Formula.Satisfies stateVal π₁ (pairSAFormula (N := 1) 0 0))) :=
  ct_sa_or_esa_cutoff_engine hN
    (fun _ π ↦ IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π)
    (fun α ↦ isAdmissiblePartialSync_globalPerm_iff (chandraTouegAlg timeoutInit) α Δ Φ)
    (fun _ hn φ ↦ thmNCutoffOneIndex (chandraTouegAlg timeoutInit) hn Δ Φ stateVal φ)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes (chandraTouegAlg timeoutInit) hn Δ Φ stateVal φ)
    (strongAccuracyLTL (Unit × ℕ)) pairSAFormula
    satisfies_strongAccuracyLTL_iff satisfies_instOne_pairSA satisfies_instTwo_pairSA
    (fun π ↦ by
      rw [satisfies_pairSAFormula_iff, satisfies_pairSAFormula_iff]
      simp [isCorrectProc_iff, isSuspected_iff])

/-- Lemma (`lem:StrongCompletness`), unrestricted untimed system (`2 ≤ N`). -/
theorem ct_strongCompleteness_cutoff_U (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissibleU (chandraTouegAlg timeoutInit) πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL Unit N)) ↔
      (∀ π₂, IsAdmissibleU (chandraTouegAlg timeoutInit) π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongCompletenessLTL Unit 2)) :=
  (ct_sc_cutoff_engine hN (fun _ π ↦ IsAdmissibleU (chandraTouegAlg timeoutInit) π)
    (fun α ↦ isAdmissibleU_globalPerm_iff (chandraTouegAlg timeoutInit) α)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes_U (chandraTouegAlg timeoutInit) hn stateVal φ)).1

/-- Strong Completeness cutoff under synchrony (`2 ≤ N`). -/
theorem ct_strongCompleteness_cutoff_Sync (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissibleSync (chandraTouegAlg timeoutInit) πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL Unit N)) ↔
      (∀ π₂, IsAdmissibleSync (chandraTouegAlg timeoutInit) π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongCompletenessLTL Unit 2)) :=
  (ct_sc_cutoff_engine hN (fun _ π ↦ IsAdmissibleSync (chandraTouegAlg timeoutInit) π)
    (fun α ↦ isAdmissibleSync_globalPerm_iff (chandraTouegAlg timeoutInit) α)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes_Sync (chandraTouegAlg timeoutInit) hn stateVal φ)).1

/-- Strong Completeness cutoff under asynchrony (`2 ≤ N`). -/
theorem ct_strongCompleteness_cutoff_Async (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissibleAsync (chandraTouegAlg timeoutInit) πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL Unit N)) ↔
      (∀ π₂, IsAdmissibleAsync (chandraTouegAlg timeoutInit) π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongCompletenessLTL Unit 2)) :=
  (ct_sc_cutoff_engine hN (fun _ π ↦ IsAdmissibleAsync (chandraTouegAlg timeoutInit) π)
    (fun α ↦ isAdmissibleAsync_globalPerm_iff (chandraTouegAlg timeoutInit) α)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes_Async (chandraTouegAlg timeoutInit) hn stateVal φ)).1

/-- Strong Completeness cutoff under partial synchrony with fixed `(Δ, Φ)` (`2 ≤ N`). -/
theorem ct_strongCompleteness_cutoff_PartialSync (hN : 2 ≤ N) (Δ Φ : ℕ) :
    (∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL (Unit × ℕ) N)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongCompletenessLTL (Unit × ℕ) 2)) :=
  (ct_sc_partialSync_pair timeoutInit hN Δ Φ).1

/-- Strong Completeness `(1, 0)` symmetry reduction under unrestricted untimed runs
(`eq:simpleSC`). -/
theorem ct_strongCompleteness_cutoff_simpleSC_U (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissibleU (chandraTouegAlg timeoutInit) πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL Unit N)) ↔
      (∀ π₂, IsAdmissibleU (chandraTouegAlg timeoutInit) π₂ →
        LTL.Formula.Satisfies stateVal π₂ (pairSCFormula (N := 2) 1 0)) :=
  let h := ct_sc_cutoff_engine hN (fun _ π ↦ IsAdmissibleU (chandraTouegAlg timeoutInit) π)
    (fun α ↦ isAdmissibleU_globalPerm_iff (chandraTouegAlg timeoutInit) α)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes_U (chandraTouegAlg timeoutInit) hn stateVal φ)
  h.1.trans h.2

/-- Strong Completeness `(1, 0)` symmetry reduction under partial synchrony (`eq:simpleSC`). -/
theorem ct_strongCompleteness_cutoff_simpleSC_PartialSync (hN : 2 ≤ N) (Δ Φ : ℕ) :
    (∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL (Unit × ℕ) N)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (pairSCFormula (N := 2) 1 0)) :=
  (ct_sc_partialSync_pair timeoutInit hN Δ Φ).1.trans
    (ct_sc_partialSync_pair timeoutInit hN Δ Φ).2

/-- Lemma (`lem:EventuallyStrongAccuracy`), `(2 ∧ 1)` cutoff under unrestricted untimed runs. -/
theorem ct_eventuallyStrongAccuracy_cutoff2_and_1_U (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissibleU (chandraTouegAlg timeoutInit) πₙ →
        LTL.Formula.Satisfies stateVal πₙ (eventualStrongAccuracyLTL Unit N)) ↔
      (∀ π₂, IsAdmissibleU (chandraTouegAlg timeoutInit) π₂ →
        LTL.Formula.Satisfies stateVal π₂ (eventualStrongAccuracyLTL Unit 2)) ∧
      (∀ π₁, IsAdmissibleU (chandraTouegAlg timeoutInit) π₁ →
        LTL.Formula.Satisfies stateVal π₁ (eventualStrongAccuracyLTL Unit 1)) :=
  (ct_sa_or_esa_cutoff_engine hN (fun _ π ↦ IsAdmissibleU (chandraTouegAlg timeoutInit) π)
    (fun α ↦ isAdmissibleU_globalPerm_iff (chandraTouegAlg timeoutInit) α)
    (fun _ hn φ ↦ thmNCutoffOneIndex_U (chandraTouegAlg timeoutInit) hn stateVal φ)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes_U (chandraTouegAlg timeoutInit) hn stateVal φ)
    (eventualStrongAccuracyLTL Unit) pairESAFormula
    satisfies_eventualStrongAccuracyLTL_iff satisfies_instOne_pairESA satisfies_instTwo_pairESA
    (fun π ↦ by
      rw [satisfies_pairESAFormula_iff, satisfies_pairESAFormula_iff]
      simp [isCorrectProc_iff, isSuspected_iff])).1

/-- Two-process cutoff for Eventual Strong Accuracy under unrestricted untimed runs (`2 ≤ N`). -/
theorem ct_eventuallyStrongAccuracy_cutoff_U (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissibleU (chandraTouegAlg timeoutInit) πₙ →
        LTL.Formula.Satisfies stateVal πₙ (eventualStrongAccuracyLTL Unit N)) ↔
      (∀ π₂, IsAdmissibleU (chandraTouegAlg timeoutInit) π₂ →
        LTL.Formula.Satisfies stateVal π₂ (eventualStrongAccuracyLTL Unit 2)) :=
  (ct_sa_or_esa_cutoff_engine hN (fun _ π ↦ IsAdmissibleU (chandraTouegAlg timeoutInit) π)
    (fun α ↦ isAdmissibleU_globalPerm_iff (chandraTouegAlg timeoutInit) α)
    (fun _ hn φ ↦ thmNCutoffOneIndex_U (chandraTouegAlg timeoutInit) hn stateVal φ)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes_U (chandraTouegAlg timeoutInit) hn stateVal φ)
    (eventualStrongAccuracyLTL Unit) pairESAFormula
    satisfies_eventualStrongAccuracyLTL_iff satisfies_instOne_pairESA satisfies_instTwo_pairESA
    (fun π ↦ by
      rw [satisfies_pairESAFormula_iff, satisfies_pairESAFormula_iff]
      simp [isCorrectProc_iff, isSuspected_iff])).2.1

/-- Two-process cutoff for Eventual Strong Accuracy under synchrony (`2 ≤ N`). -/
theorem ct_eventuallyStrongAccuracy_cutoff_Sync (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissibleSync (chandraTouegAlg timeoutInit) πₙ →
        LTL.Formula.Satisfies stateVal πₙ (eventualStrongAccuracyLTL Unit N)) ↔
      (∀ π₂, IsAdmissibleSync (chandraTouegAlg timeoutInit) π₂ →
        LTL.Formula.Satisfies stateVal π₂ (eventualStrongAccuracyLTL Unit 2)) :=
  (ct_sa_or_esa_cutoff_engine hN (fun _ π ↦ IsAdmissibleSync (chandraTouegAlg timeoutInit) π)
    (fun α ↦ isAdmissibleSync_globalPerm_iff (chandraTouegAlg timeoutInit) α)
    (fun _ hn φ ↦ thmNCutoffOneIndex_Sync (chandraTouegAlg timeoutInit) hn stateVal φ)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes_Sync (chandraTouegAlg timeoutInit) hn stateVal φ)
    (eventualStrongAccuracyLTL Unit) pairESAFormula
    satisfies_eventualStrongAccuracyLTL_iff satisfies_instOne_pairESA satisfies_instTwo_pairESA
    (fun π ↦ by
      rw [satisfies_pairESAFormula_iff, satisfies_pairESAFormula_iff]
      simp [isCorrectProc_iff, isSuspected_iff])).2.1

/-- Two-process cutoff for Eventual Strong Accuracy under asynchrony (`2 ≤ N`). -/
theorem ct_eventuallyStrongAccuracy_cutoff_Async (hN : 2 ≤ N) :
    (∀ πₙ, IsAdmissibleAsync (chandraTouegAlg timeoutInit) πₙ →
        LTL.Formula.Satisfies stateVal πₙ (eventualStrongAccuracyLTL Unit N)) ↔
      (∀ π₂, IsAdmissibleAsync (chandraTouegAlg timeoutInit) π₂ →
        LTL.Formula.Satisfies stateVal π₂ (eventualStrongAccuracyLTL Unit 2)) :=
  (ct_sa_or_esa_cutoff_engine hN (fun _ π ↦ IsAdmissibleAsync (chandraTouegAlg timeoutInit) π)
    (fun α ↦ isAdmissibleAsync_globalPerm_iff (chandraTouegAlg timeoutInit) α)
    (fun _ hn φ ↦ thmNCutoffOneIndex_Async (chandraTouegAlg timeoutInit) hn stateVal φ)
    (fun _ hn φ ↦ thmNCutoffTwoIndexes_Async (chandraTouegAlg timeoutInit) hn stateVal φ)
    (eventualStrongAccuracyLTL Unit) pairESAFormula
    satisfies_eventualStrongAccuracyLTL_iff satisfies_instOne_pairESA satisfies_instTwo_pairESA
    (fun π ↦ by
      rw [satisfies_pairESAFormula_iff, satisfies_pairESAFormula_iff]
      simp [isCorrectProc_iff, isSuspected_iff])).2.1

/-- Two-process cutoff for Eventual Strong Accuracy under partial synchrony (`2 ≤ N`). -/
theorem ct_eventuallyStrongAccuracy_cutoff_PartialSync (hN : 2 ≤ N) (Δ Φ : ℕ) :
    (∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (eventualStrongAccuracyLTL (Unit × ℕ) N)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (eventualStrongAccuracyLTL (Unit × ℕ) 2)) :=
  (ct_esa_partialSync_triple timeoutInit hN Δ Φ).2.1

/-- Two-process `(2 ∧ 1)` cutoff for Eventual Strong Accuracy under partial synchrony (`2 ≤ N`). -/
theorem ct_eventuallyStrongAccuracy_cutoff2_and_1_PartialSync (hN : 2 ≤ N) (Δ Φ : ℕ) :
    (∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (eventualStrongAccuracyLTL (Unit × ℕ) N)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (eventualStrongAccuracyLTL (Unit × ℕ) 2)) ∧
      (∀ π₁, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₁ →
        LTL.Formula.Satisfies stateVal π₁ (eventualStrongAccuracyLTL (Unit × ℕ) 1)) :=
  (ct_esa_partialSync_triple timeoutInit hN Δ Φ).1

/-- Two-process cutoff for Strong Accuracy under partial synchrony (`2 ≤ N`). -/
theorem ct_strongAccuracy_cutoff_PartialSync (hN : 2 ≤ N) (Δ Φ : ℕ) :
    (∀ πₙ, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ πₙ →
        LTL.Formula.Satisfies stateVal πₙ (strongAccuracyLTL (Unit × ℕ) N)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongAccuracyLTL (Unit × ℕ) 2)) :=
  (ct_sa_partialSync_triple timeoutInit hN Δ Φ).2.1

/-- Symmetry reduction (`eq:simpleSA`) for 2-process Strong Accuracy under partial synchrony. -/
theorem ct_strongAccuracy_two_iff_simpleSA_and_diag (Δ Φ : ℕ) :
    (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (strongAccuracyLTL (Unit × ℕ) 2)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (pairSAFormula (N := 2) 1 0)) ∧
      (∀ π₁, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₁ →
        LTL.Formula.Satisfies stateVal π₁ (pairSAFormula (N := 1) 0 0)) :=
  (ct_sa_partialSync_triple timeoutInit le_rfl Δ Φ).2.2

/-- Symmetry reduction (`eq:simpleESA`) for 2-process Eventual Strong Accuracy under partial
synchrony. -/
theorem ct_eventuallyStrongAccuracy_two_iff_simpleESA_and_diag (Δ Φ : ℕ) :
    (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (eventualStrongAccuracyLTL (Unit × ℕ) 2)) ↔
      (∀ π₂, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₂ →
        LTL.Formula.Satisfies stateVal π₂ (pairESAFormula (N := 2) 1 0)) ∧
      (∀ π₁, IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π₁ →
        LTL.Formula.Satisfies stateVal π₁ (pairESAFormula (N := 1) 0 0)) :=
  (ct_esa_partialSync_triple timeoutInit le_rfl Δ Φ).2.2

/-- End-to-end synchronous Strong Completeness for all `N ≥ 2` via the 2-process cutoff. -/
theorem ct_strongCompleteness_sync_of_cutoff (hN : 2 ≤ N) :
    ∀ πₙ, IsAdmissibleSync (chandraTouegAlg timeoutInit) πₙ →
      LTL.Formula.Satisfies stateVal πₙ (strongCompletenessLTL Unit N) :=
  (ct_strongCompleteness_cutoff_Sync timeoutInit hN).mpr
    fun _ h2 ↦ ct_sync_strongCompleteness_admissible h2

end RegimesAndSymmetryReduction

end ChandraTouegCutoffs

end Papers.arxiv_2112_08826
