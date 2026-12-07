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

public import Papers.arxiv_2112_08826.TemporalStutter
public import Papers.arxiv_2112_08826.ProcessModel

import Mathlib.Data.Nat.Find

/-!
# Admissible Sequences, Index Projections, and Partial Synchrony Preservation

This module formalizes admissible execution sequences across all timing regimes, two-index and
one-index process projections, preservation of partial synchrony constraints `(PS1)` and `(PS2)`
and admissible execution classes under index projection, and the admissible-execution
counterexample showing that the literal biconditional sub-round specification fails index
projection (`arXiv:2112.08826v1`). All results are proved under standard Lean axioms.

## Main declarations

- **Admissible sequences**: `IsAdmissibleU`, `IsAdmissibleSync`, `IsAdmissibleAsync`,
  `IsAdmissibleTimed`, `IsAdmissiblePartialSyncSubround`, `IsAdmissiblePartialSync`, and their
  invariance under global process-index permutations (`isAdmissibleU_globalPerm_iff`,
  `isAdmissibleSync_globalPerm_iff`, `isAdmissibleAsync_globalPerm_iff`,
  `isAdmissibleTimed_globalPerm_iff`, `isAdmissiblePartialSync_globalPerm_iff`).
- **Index projections**: `projTempPair`, `projGlobalPair`, `tempProjTwo`, `globalProjTwo`,
  `projTempSingle`, `projGlobalSingle`, `tempProjOne`, `globalProjOne`, together with identity
  laws on `N = 2`/`N = 1` and permutation equivariance.
- **Projection preservation (`lem:IDProjPath`, `lem:ps1`)**: `projTempPair_templateInit`,
  `projTempPair_crcv`, `projTempPair_other`, `projGlobalPair_globalInit`,
  `globalProjTwo_untimedInternalStep`, `globalProjTwo_untimedRoundStep`,
  `globalProjTwo_timedInternalStep`, `globalProjTwo_timedRoundStep`, `globalProjTwo_holdsPS1`,
  `globalProjTwo_holdsPS2`, `globalProjTwo_isAdmissibleU`, `globalProjTwo_isAdmissibleSync`,
  `globalProjTwo_isAdmissibleAsync`, `globalProjTwo_isAdmissibleTimed`,
  `globalProjTwo_isAdmissiblePartialSync`, their one-index counterparts (`globalProjOne_*`), and
  `exists_admissible_literal_proj_fails`.

## Source correspondence

- `netys20/models.tex` §3.2–3.3: `IsAdmissibleU`, `IsAdmissibleSync`, `IsAdmissibleAsync`,
  `IsAdmissibleTimed`, `IsAdmissiblePartialSyncSubround`, `IsAdmissiblePartialSync`.
- `netys20/cutoffswithtranspositions.tex` §4.2: `tempProjTwo`,
  `globalProjTwo`, `\label{lem:IDProjPath}`.
- `netys20/netys20-appendix.tex` §5.3–5.4: Propositions 5.9–5.16
  (`\label{prop:IndexTempConfProjTypeOK}` through `\label{prop:ProjGlobalObservableTransitions}`),
  `tempProjOne`, `globalProjOne`.
- `netys20/forte21-cutoff.tex`: `\label{lem:ps1}`.

## Formalization Notes

In `netys20/models.tex` Section 3.2, the literal biconditional formulas (`SndStepLiteral`,
`RcvStepLiteral`, `CompStepLiteral`) fail admissible-execution index projection: there is a
well-formed 3-process algorithm and asynchronous literal sub-round run (`IsLiteralSubroundRun`)
whose `{0, 1}`-projection has no stuttering-equivalent literal sub-round run in `𝒢_2`
(`exists_admissible_literal_proj_fails`), whereas the guarded semantics satisfies `lem:IDProjPath`
unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2112_08826

/-! ### Admissible execution sequences and permutation invariance -/

section AdmissibleSequences

variable {Loc Msg D : Type*} {N : ℕ}

/-- Admissible infinite sequence in the unrestricted untimed system: starts at `globalInit A N`
and is stuttering-equivalent to an untimed sub-round run. -/
def IsAdmissibleU (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → UntimedConfig Loc Msg D N) : Prop :=
  π 0 = globalInit A N ∧ ∃ π', StutterEquiv π π' ∧ IsUntimedSubroundRun A π'

/-- Definitional unfolding of `IsAdmissibleU`. -/
lemma isAdmissibleU_def (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → UntimedConfig Loc Msg D N) :
    IsAdmissibleU A π ↔
      π 0 = globalInit A N ∧ ∃ π', StutterEquiv π π' ∧ IsUntimedSubroundRun A π' :=
  Iff.rfl

/-- Admissible infinite sequence under synchrony. -/
def IsAdmissibleSync (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → UntimedConfig Loc Msg D N) : Prop :=
  π 0 = globalInit A N ∧ ∃ π', StutterEquiv π π' ∧ IsSyncSubroundRun A π'

/-- Definitional unfolding of `IsAdmissibleSync`. -/
lemma isAdmissibleSync_def (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → UntimedConfig Loc Msg D N) :
    IsAdmissibleSync A π ↔
      π 0 = globalInit A N ∧ ∃ π', StutterEquiv π π' ∧ IsSyncSubroundRun A π' :=
  Iff.rfl

/-- Admissible infinite sequence under asynchrony. -/
def IsAdmissibleAsync (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → UntimedConfig Loc Msg D N) : Prop :=
  π 0 = globalInit A N ∧ ∃ π', StutterEquiv π π' ∧ IsAsyncSubroundRun A π'

/-- Definitional unfolding of `IsAdmissibleAsync`. -/
lemma isAdmissibleAsync_def (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → UntimedConfig Loc Msg D N) :
    IsAdmissibleAsync A π ↔
      π 0 = globalInit A N ∧ ∃ π', StutterEquiv π π' ∧ IsAsyncSubroundRun A π' :=
  Iff.rfl

/-- Admissible infinite sequence in the unconstrained age-tagged timed system. -/
def IsAdmissibleTimed (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → TimedConfig Loc Msg D N) : Prop :=
  π 0 = globalInit A N ∧ ∃ π', StutterEquiv π π' ∧ IsTimedSubroundRun A π'

/-- Definitional unfolding of `IsAdmissibleTimed`. -/
lemma isAdmissibleTimed_def (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → TimedConfig Loc Msg D N) :
    IsAdmissibleTimed A π ↔
      π 0 = globalInit A N ∧ ∃ π', StutterEquiv π π' ∧ IsTimedSubroundRun A π' :=
  Iff.rfl

/-- Direct sub-round admissible sequence under partial synchrony constraints `(PS1)` and `(PS2)`. -/
def IsAdmissiblePartialSyncSubround (A : SymPointToPointAlg Loc Msg D) (Δ Φ : ℕ)
    (π : ℕ → TimedConfig Loc Msg D N) : Prop :=
  IsTimedSubroundRun A π ∧ HoldsPS1 A Δ π ∧ HoldsPS2 A Φ π

/-- Definitional unfolding of `IsAdmissiblePartialSyncSubround`. -/
lemma isAdmissiblePartialSyncSubround_def (A : SymPointToPointAlg Loc Msg D) (Δ Φ : ℕ)
    (π : ℕ → TimedConfig Loc Msg D N) :
    IsAdmissiblePartialSyncSubround A Δ Φ π ↔
      IsTimedSubroundRun A π ∧ HoldsPS1 A Δ π ∧ HoldsPS2 A Φ π :=
  Iff.rfl

/-- Stuttered admissible infinite sequence under partial synchrony `(PS1)` and `(PS2)`. -/
def IsAdmissiblePartialSync (A : SymPointToPointAlg Loc Msg D) (Δ Φ : ℕ)
    (π : ℕ → TimedConfig Loc Msg D N) : Prop :=
  π 0 = globalInit A N ∧ ∃ π', StutterEquiv π π' ∧ IsAdmissiblePartialSyncSubround A Δ Φ π'

/-- Definitional unfolding of `IsAdmissiblePartialSync`. -/
lemma isAdmissiblePartialSync_def (A : SymPointToPointAlg Loc Msg D) (Δ Φ : ℕ)
    (π : ℕ → TimedConfig Loc Msg D N) :
    IsAdmissiblePartialSync A Δ Φ π ↔
      π 0 = globalInit A N ∧
        ∃ π', StutterEquiv π π' ∧ IsAdmissiblePartialSyncSubround A Δ Φ π' :=
  Iff.rfl

theorem isAdmissibleU_of_subround {A : SymPointToPointAlg Loc Msg D}
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsUntimedSubroundRun A π) : IsAdmissibleU A π :=
  ⟨h.1, π, StutterEquiv.refl π, h⟩

theorem isAdmissibleSync_of_subround {A : SymPointToPointAlg Loc Msg D}
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsSyncSubroundRun A π) : IsAdmissibleSync A π :=
  ⟨h.1.1, π, StutterEquiv.refl π, h⟩

theorem isAdmissibleAsync_of_subround {A : SymPointToPointAlg Loc Msg D}
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAsyncSubroundRun A π) : IsAdmissibleAsync A π :=
  ⟨h.1.1, π, StutterEquiv.refl π, h⟩

theorem isAdmissibleTimed_of_subround {A : SymPointToPointAlg Loc Msg D}
    {π : ℕ → TimedConfig Loc Msg D N} (h : IsTimedSubroundRun A π) : IsAdmissibleTimed A π :=
  ⟨h.1, π, StutterEquiv.refl π, h⟩

theorem isAdmissiblePartialSync_of_subround {A : SymPointToPointAlg Loc Msg D} {Δ Φ : ℕ}
    {π : ℕ → TimedConfig Loc Msg D N} (h : IsAdmissiblePartialSyncSubround A Δ Φ π) :
    IsAdmissiblePartialSync A Δ Φ π :=
  ⟨h.1.1, π, StutterEquiv.refl π, h⟩

theorem IsAdmissibleSync.isAdmissibleU {A : SymPointToPointAlg Loc Msg D}
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleSync A π) : IsAdmissibleU A π :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.1⟩

theorem IsAdmissibleAsync.isAdmissibleU {A : SymPointToPointAlg Loc Msg D}
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleAsync A π) : IsAdmissibleU A π :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.1⟩

theorem IsAdmissiblePartialSync.isAdmissibleTimed {A : SymPointToPointAlg Loc Msg D} {Δ Φ : ℕ}
    {π : ℕ → TimedConfig Loc Msg D N} (h : IsAdmissiblePartialSync A Δ Φ π) :
    IsAdmissibleTimed A π :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.1⟩

theorem isAdmissibleU_of_stutterEquiv {A : SymPointToPointAlg Loc Msg D}
    {π₁ π₂ : ℕ → UntimedConfig Loc Msg D N} (hse : StutterEquiv π₁ π₂)
    (h : IsAdmissibleU A π₂) : IsAdmissibleU A π₁ :=
  ⟨hse.head_eq.trans h.1, h.2.choose, hse.trans h.2.choose_spec.1, h.2.choose_spec.2⟩

theorem isAdmissibleSync_of_stutterEquiv {A : SymPointToPointAlg Loc Msg D}
    {π₁ π₂ : ℕ → UntimedConfig Loc Msg D N} (hse : StutterEquiv π₁ π₂)
    (h : IsAdmissibleSync A π₂) : IsAdmissibleSync A π₁ :=
  ⟨hse.head_eq.trans h.1, h.2.choose, hse.trans h.2.choose_spec.1, h.2.choose_spec.2⟩

theorem isAdmissibleAsync_of_stutterEquiv {A : SymPointToPointAlg Loc Msg D}
    {π₁ π₂ : ℕ → UntimedConfig Loc Msg D N} (hse : StutterEquiv π₁ π₂)
    (h : IsAdmissibleAsync A π₂) : IsAdmissibleAsync A π₁ :=
  ⟨hse.head_eq.trans h.1, h.2.choose, hse.trans h.2.choose_spec.1, h.2.choose_spec.2⟩

theorem isAdmissibleTimed_of_stutterEquiv {A : SymPointToPointAlg Loc Msg D}
    {π₁ π₂ : ℕ → TimedConfig Loc Msg D N} (hse : StutterEquiv π₁ π₂)
    (h : IsAdmissibleTimed A π₂) : IsAdmissibleTimed A π₁ :=
  ⟨hse.head_eq.trans h.1, h.2.choose, hse.trans h.2.choose_spec.1, h.2.choose_spec.2⟩

theorem isAdmissiblePartialSync_of_stutterEquiv {A : SymPointToPointAlg Loc Msg D} {Δ Φ : ℕ}
    {π₁ π₂ : ℕ → TimedConfig Loc Msg D N} (hse : StutterEquiv π₁ π₂)
    (h : IsAdmissiblePartialSync A Δ Φ π₂) : IsAdmissiblePartialSync A Δ Φ π₁ :=
  ⟨hse.head_eq.trans h.1, h.2.choose, hse.trans h.2.choose_spec.1, h.2.choose_spec.2⟩

theorem isAdmissibleU_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleU A π) :
    IsAdmissibleU A (fun t ↦ globalPerm α (π t)) :=
  ⟨by dsimp only; rw [h.1, globalPerm_globalInit], fun t ↦ globalPerm α (h.2.choose t),
    h.2.choose_spec.1.map (globalPerm α), isUntimedSubroundRun_globalPerm A α h.2.choose_spec.2⟩

@[simp] theorem isAdmissibleU_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (π : ℕ → UntimedConfig Loc Msg D N) :
    IsAdmissibleU A (fun t ↦ globalPerm α (π t)) ↔ IsAdmissibleU A π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using isAdmissibleU_globalPerm A α.symm h,
    isAdmissibleU_globalPerm A α⟩

theorem isAdmissibleSync_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleSync A π) :
    IsAdmissibleSync A (fun t ↦ globalPerm α (π t)) :=
  ⟨by dsimp only; rw [h.1, globalPerm_globalInit], fun t ↦ globalPerm α (h.2.choose t),
    h.2.choose_spec.1.map (globalPerm α), isSyncSubroundRun_globalPerm A α h.2.choose_spec.2⟩

@[simp] theorem isAdmissibleSync_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (π : ℕ → UntimedConfig Loc Msg D N) :
    IsAdmissibleSync A (fun t ↦ globalPerm α (π t)) ↔ IsAdmissibleSync A π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using isAdmissibleSync_globalPerm A α.symm h,
    isAdmissibleSync_globalPerm A α⟩

theorem isAdmissibleAsync_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleAsync A π) :
    IsAdmissibleAsync A (fun t ↦ globalPerm α (π t)) :=
  ⟨by dsimp only; rw [h.1, globalPerm_globalInit], fun t ↦ globalPerm α (h.2.choose t),
    h.2.choose_spec.1.map (globalPerm α), isAsyncSubroundRun_globalPerm A α h.2.choose_spec.2⟩

@[simp] theorem isAdmissibleAsync_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (π : ℕ → UntimedConfig Loc Msg D N) :
    IsAdmissibleAsync A (fun t ↦ globalPerm α (π t)) ↔ IsAdmissibleAsync A π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using isAdmissibleAsync_globalPerm A α.symm h,
    isAdmissibleAsync_globalPerm A α⟩

theorem isAdmissibleTimed_globalPerm (A : SymPointToPointAlg Loc Msg D) (α : Equiv.Perm (Fin N))
    {π : ℕ → TimedConfig Loc Msg D N} (h : IsAdmissibleTimed A π) :
    IsAdmissibleTimed A (fun t ↦ globalPerm α (π t)) :=
  ⟨by dsimp only; rw [h.1, globalPerm_globalInit], fun t ↦ globalPerm α (h.2.choose t),
    h.2.choose_spec.1.map (globalPerm α), isTimedSubroundRun_globalPerm A α h.2.choose_spec.2⟩

@[simp] theorem isAdmissibleTimed_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (π : ℕ → TimedConfig Loc Msg D N) :
    IsAdmissibleTimed A (fun t ↦ globalPerm α (π t)) ↔ IsAdmissibleTimed A π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using isAdmissibleTimed_globalPerm A α.symm h,
    isAdmissibleTimed_globalPerm A α⟩

theorem isAdmissiblePartialSyncSubround_globalPerm (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) {Δ Φ : ℕ} {π : ℕ → TimedConfig Loc Msg D N}
    (h : IsAdmissiblePartialSyncSubround A Δ Φ π) :
    IsAdmissiblePartialSyncSubround A Δ Φ (fun t ↦ globalPerm α (π t)) :=
  ⟨isTimedSubroundRun_globalPerm A α h.1, holdsPS1_globalPerm A α h.2.1,
    holdsPS2_globalPerm A α h.2.2⟩

@[simp] theorem isAdmissiblePartialSyncSubround_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (Δ Φ : ℕ) (π : ℕ → TimedConfig Loc Msg D N) :
    IsAdmissiblePartialSyncSubround A Δ Φ (fun t ↦ globalPerm α (π t)) ↔
      IsAdmissiblePartialSyncSubround A Δ Φ π :=
  ⟨fun h ↦ by
      simpa [globalPerm_symm_cancel] using isAdmissiblePartialSyncSubround_globalPerm A α.symm h,
    isAdmissiblePartialSyncSubround_globalPerm A α⟩

theorem isAdmissiblePartialSync_globalPerm (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) {Δ Φ : ℕ} {π : ℕ → TimedConfig Loc Msg D N}
    (h : IsAdmissiblePartialSync A Δ Φ π) :
    IsAdmissiblePartialSync A Δ Φ (fun t ↦ globalPerm α (π t)) :=
  ⟨by dsimp only; rw [h.1, globalPerm_globalInit], fun t ↦ globalPerm α (h.2.choose t),
    h.2.choose_spec.1.map (globalPerm α),
    isAdmissiblePartialSyncSubround_globalPerm A α h.2.choose_spec.2⟩

@[simp] theorem isAdmissiblePartialSync_globalPerm_iff (A : SymPointToPointAlg Loc Msg D)
    (α : Equiv.Perm (Fin N)) (Δ Φ : ℕ) (π : ℕ → TimedConfig Loc Msg D N) :
    IsAdmissiblePartialSync A Δ Φ (fun t ↦ globalPerm α (π t)) ↔
      IsAdmissiblePartialSync A Δ Φ π :=
  ⟨fun h ↦ by simpa [globalPerm_symm_cancel] using isAdmissiblePartialSync_globalPerm A α.symm h,
    isAdmissiblePartialSync_globalPerm A α⟩

end AdmissibleSequences

/-! ### Two-index and one-index process projections -/

section IndexProjections

variable {Loc Msg BufElem D : Type*} {N : ℕ}

/-- Two-index template state projection onto ordered pair `(i, j)`. -/
def projTempPair (i j : Fin N) (ρ : TemplateState Loc Msg D N) : TemplateState Loc Msg D 2 where
  pc := ρ.pc
  rcvd k := ρ.rcvd (if k.val = 0 then i else j)
  lvar k := ρ.lvar (if k.val = 0 then i else j)

@[simp] theorem projTempPair_pc (i j : Fin N) (ρ : TemplateState Loc Msg D N) :
    (projTempPair i j ρ).pc = ρ.pc := rfl
@[simp] theorem projTempPair_rcvd (i j : Fin N) (ρ : TemplateState Loc Msg D N) (k : Fin 2) :
    (projTempPair i j ρ).rcvd k = ρ.rcvd (if k.val = 0 then i else j) := rfl
@[simp] theorem projTempPair_lvar (i j : Fin N) (ρ : TemplateState Loc Msg D N) (k : Fin 2) :
    (projTempPair i j ρ).lvar k = ρ.lvar (if k.val = 0 then i else j) := rfl

/-- Two-index global configuration projection onto ordered pair `(i, j)`. -/
def projGlobalPair (i j : Fin N) (κ : GlobalConfig Loc Msg BufElem D N) :
    GlobalConfig Loc Msg BufElem D 2 where
  lstate k := projTempPair i j (κ.lstate (if k.val = 0 then i else j))
  buf s r := κ.buf (if s.val = 0 then i else j) (if r.val = 0 then i else j)
  active k := κ.active (if k.val = 0 then i else j)

@[simp] theorem projGlobalPair_lstate (i j : Fin N) (κ : GlobalConfig Loc Msg BufElem D N)
    (k : Fin 2) :
    (projGlobalPair i j κ).lstate k = projTempPair i j (κ.lstate (if k.val = 0 then i else j)) :=
  rfl
@[simp] theorem projGlobalPair_buf (i j : Fin N) (κ : GlobalConfig Loc Msg BufElem D N)
    (s r : Fin 2) :
    (projGlobalPair i j κ).buf s r =
      κ.buf (if s.val = 0 then i else j) (if r.val = 0 then i else j) := rfl
@[simp] theorem projGlobalPair_active (i j : Fin N) (κ : GlobalConfig Loc Msg BufElem D N)
    (k : Fin 2) :
    (projGlobalPair i j κ).active k = κ.active (if k.val = 0 then i else j) := rfl

/-- Canonical `{0, 1}` template state projection (`const:TempConfProj`) for `2 ≤ N`. -/
def tempProjTwo (hN : 2 ≤ N) (ρ : TemplateState Loc Msg D N) : TemplateState Loc Msg D 2 :=
  projTempPair ⟨0, by omega⟩ ⟨1, by omega⟩ ρ

/-- Canonical `{0, 1}` global configuration projection (`const:GlobalConfProj`) for `2 ≤ N`. -/
def globalProjTwo (hN : 2 ≤ N) (κ : GlobalConfig Loc Msg BufElem D N) :
    GlobalConfig Loc Msg BufElem D 2 :=
  projGlobalPair ⟨0, by omega⟩ ⟨1, by omega⟩ κ

lemma tempProjTwo_def (hN : 2 ≤ N) (ρ : TemplateState Loc Msg D N) :
    tempProjTwo hN ρ = projTempPair ⟨0, by omega⟩ ⟨1, by omega⟩ ρ := rfl

lemma globalProjTwo_def (hN : 2 ≤ N) (κ : GlobalConfig Loc Msg BufElem D N) :
    globalProjTwo hN κ = projGlobalPair ⟨0, by omega⟩ ⟨1, by omega⟩ κ := rfl

@[simp] theorem tempProjTwo_pc (hN : 2 ≤ N) (ρ : TemplateState Loc Msg D N) :
    (tempProjTwo hN ρ).pc = ρ.pc := rfl
@[simp] theorem tempProjTwo_rcvd (hN : 2 ≤ N) (ρ : TemplateState Loc Msg D N) (k : Fin 2) :
    (tempProjTwo hN ρ).rcvd k = ρ.rcvd (Fin.castLE hN k) := by
  rcases k with ⟨_ | _ | _, hk⟩ <;> first | rfl | omega
@[simp] theorem tempProjTwo_lvar (hN : 2 ≤ N) (ρ : TemplateState Loc Msg D N) (k : Fin 2) :
    (tempProjTwo hN ρ).lvar k = ρ.lvar (Fin.castLE hN k) := by
  rcases k with ⟨_ | _ | _, hk⟩ <;> first | rfl | omega
@[simp] theorem globalProjTwo_lstate (hN : 2 ≤ N) (κ : GlobalConfig Loc Msg BufElem D N)
    (k : Fin 2) :
    (globalProjTwo hN κ).lstate k = tempProjTwo hN (κ.lstate (Fin.castLE hN k)) := by
  rcases k with ⟨_ | _ | _, hk⟩ <;> first | rfl | omega
@[simp] theorem globalProjTwo_buf (hN : 2 ≤ N) (κ : GlobalConfig Loc Msg BufElem D N)
    (s r : Fin 2) :
    (globalProjTwo hN κ).buf s r = κ.buf (Fin.castLE hN s) (Fin.castLE hN r) := by
  rcases s with ⟨_ | _ | _, hs⟩ <;> rcases r with ⟨_ | _ | _, hr⟩ <;> first | rfl | omega
@[simp] theorem globalProjTwo_active (hN : 2 ≤ N) (κ : GlobalConfig Loc Msg BufElem D N)
    (k : Fin 2) : (globalProjTwo hN κ).active k = κ.active (Fin.castLE hN k) := by
  rcases k with ⟨_ | _ | _, hk⟩ <;> first | rfl | omega

/-- One-index template state projection onto index `i`. -/
def projTempSingle (i : Fin N) (ρ : TemplateState Loc Msg D N) : TemplateState Loc Msg D 1 where
  pc := ρ.pc
  rcvd _ := ρ.rcvd i
  lvar _ := ρ.lvar i

@[simp] theorem projTempSingle_pc (i : Fin N) (ρ : TemplateState Loc Msg D N) :
    (projTempSingle i ρ).pc = ρ.pc := rfl
@[simp] theorem projTempSingle_rcvd (i : Fin N) (ρ : TemplateState Loc Msg D N) (k : Fin 1) :
    (projTempSingle i ρ).rcvd k = ρ.rcvd i := rfl
@[simp] theorem projTempSingle_lvar (i : Fin N) (ρ : TemplateState Loc Msg D N) (k : Fin 1) :
    (projTempSingle i ρ).lvar k = ρ.lvar i := rfl

/-- One-index global configuration projection onto index `i`. -/
def projGlobalSingle (i : Fin N) (κ : GlobalConfig Loc Msg BufElem D N) :
    GlobalConfig Loc Msg BufElem D 1 where
  lstate _ := projTempSingle i (κ.lstate i)
  buf _ _ := κ.buf i i
  active _ := κ.active i

@[simp] theorem projGlobalSingle_lstate (i : Fin N) (κ : GlobalConfig Loc Msg BufElem D N)
    (k : Fin 1) : (projGlobalSingle i κ).lstate k = projTempSingle i (κ.lstate i) := rfl
@[simp] theorem projGlobalSingle_buf (i : Fin N) (κ : GlobalConfig Loc Msg BufElem D N)
    (s r : Fin 1) : (projGlobalSingle i κ).buf s r = κ.buf i i := rfl
@[simp] theorem projGlobalSingle_active (i : Fin N) (κ : GlobalConfig Loc Msg BufElem D N)
    (k : Fin 1) : (projGlobalSingle i κ).active k = κ.active i := rfl

/-- Canonical `{0}` template state projection (`const:TempConfProjOne`) for `1 ≤ N`. -/
def tempProjOne (hN : 1 ≤ N) (ρ : TemplateState Loc Msg D N) : TemplateState Loc Msg D 1 :=
  projTempSingle ⟨0, by omega⟩ ρ

/-- Canonical `{0}` global configuration projection (`const:GlobalConfProjOne`) for `1 ≤ N`. -/
def globalProjOne (hN : 1 ≤ N) (κ : GlobalConfig Loc Msg BufElem D N) :
    GlobalConfig Loc Msg BufElem D 1 :=
  projGlobalSingle ⟨0, by omega⟩ κ

lemma tempProjOne_def (hN : 1 ≤ N) (ρ : TemplateState Loc Msg D N) :
    tempProjOne hN ρ = projTempSingle ⟨0, by omega⟩ ρ := rfl
lemma globalProjOne_def (hN : 1 ≤ N) (κ : GlobalConfig Loc Msg BufElem D N) :
    globalProjOne hN κ = projGlobalSingle ⟨0, by omega⟩ κ := rfl

@[simp] theorem tempProjOne_pc (hN : 1 ≤ N) (ρ : TemplateState Loc Msg D N) :
    (tempProjOne hN ρ).pc = ρ.pc := rfl
@[simp] theorem tempProjOne_rcvd (hN : 1 ≤ N) (ρ : TemplateState Loc Msg D N) (k : Fin 1) :
    (tempProjOne hN ρ).rcvd k = ρ.rcvd ⟨0, by omega⟩ := rfl
@[simp] theorem tempProjOne_lvar (hN : 1 ≤ N) (ρ : TemplateState Loc Msg D N) (k : Fin 1) :
    (tempProjOne hN ρ).lvar k = ρ.lvar ⟨0, by omega⟩ := rfl
@[simp] theorem globalProjOne_lstate (hN : 1 ≤ N) (κ : GlobalConfig Loc Msg BufElem D N)
    (k : Fin 1) : (globalProjOne hN κ).lstate k = tempProjOne hN (κ.lstate ⟨0, by omega⟩) := rfl
@[simp] theorem globalProjOne_buf (hN : 1 ≤ N) (κ : GlobalConfig Loc Msg BufElem D N)
    (s r : Fin 1) : (globalProjOne hN κ).buf s r = κ.buf ⟨0, by omega⟩ ⟨0, by omega⟩ := rfl
@[simp] theorem globalProjOne_active (hN : 1 ≤ N) (κ : GlobalConfig Loc Msg BufElem D N)
    (k : Fin 1) : (globalProjOne hN κ).active k = κ.active ⟨0, by omega⟩ := rfl

@[simp] theorem projTempPair_zero_one (ρ : TemplateState Loc Msg D 2) :
    projTempPair (0 : Fin 2) 1 ρ = ρ := by
  ext k
  · rfl
  · rcases k with ⟨_ | _ | _, hk⟩ <;> first | rfl | omega
  · rcases k with ⟨_ | _ | _, hk⟩ <;> first | rfl | omega

@[simp] theorem projGlobalPair_zero_one (κ : GlobalConfig Loc Msg BufElem D 2) :
    projGlobalPair (0 : Fin 2) 1 κ = κ := by
  apply GlobalConfig.ext
  · funext k; rcases k with ⟨_ | _ | _, hk⟩ <;>
      first | exact projTempPair_zero_one (κ.lstate _) | omega
  · funext s r; rcases s with ⟨_ | _ | _, hs⟩ <;> rcases r with ⟨_ | _ | _, hr⟩ <;>
      first | rfl | omega
  · funext k; rcases k with ⟨_ | _ | _, hk⟩ <;> first | rfl | omega

@[simp] theorem tempProjTwo_two (ρ : TemplateState Loc Msg D 2) :
    tempProjTwo (le_refl 2) ρ = ρ := projTempPair_zero_one ρ
@[simp] theorem globalProjTwo_two (κ : GlobalConfig Loc Msg BufElem D 2) :
    globalProjTwo (le_refl 2) κ = κ := projGlobalPair_zero_one κ

@[simp] theorem projTempSingle_zero (ρ : TemplateState Loc Msg D 1) :
    projTempSingle (0 : Fin 1) ρ = ρ := by
  ext k
  · rfl
  · rw [Subsingleton.elim k 0]; rfl
  · rw [Subsingleton.elim k 0]; rfl

@[simp] theorem projGlobalSingle_zero (κ : GlobalConfig Loc Msg BufElem D 1) :
    projGlobalSingle (0 : Fin 1) κ = κ := by
  apply GlobalConfig.ext
  · funext k; rw [Subsingleton.elim k 0]; exact projTempSingle_zero (κ.lstate 0)
  · funext s r; rw [Subsingleton.elim s 0, Subsingleton.elim r 0]; rfl
  · funext k; rw [Subsingleton.elim k 0]; rfl

@[simp] theorem tempProjOne_one (ρ : TemplateState Loc Msg D 1) :
    tempProjOne (le_refl 1) ρ = ρ := projTempSingle_zero ρ
@[simp] theorem globalProjOne_one (κ : GlobalConfig Loc Msg BufElem D 1) :
    globalProjOne (le_refl 1) κ = κ := projGlobalSingle_zero κ

@[simp] theorem projTempPair_localPerm (α : Equiv.Perm (Fin N)) (i j : Fin N)
    (ρ : TemplateState Loc Msg D N) :
    projTempPair (α i) (α j) (localPerm α ρ) = projTempPair i j ρ := by
  ext k <;> try rfl
  · by_cases hk : k.val = 0 <;> simp [hk]
  · by_cases hk : k.val = 0 <;> simp [hk]

@[simp] theorem projGlobalPair_globalPerm (α : Equiv.Perm (Fin N)) (i j : Fin N)
    (κ : GlobalConfig Loc Msg BufElem D N) :
    projGlobalPair (α i) (α j) (globalPerm α κ) = projGlobalPair i j κ := by
  apply GlobalConfig.ext
  · funext k; by_cases hk : k.val = 0 <;> simp [hk]
  · funext s r; by_cases hs : s.val = 0 <;> by_cases hr : r.val = 0 <;> simp [hs, hr]
  · funext k; by_cases hk : k.val = 0 <;> simp [hk]

@[simp] theorem projTempSingle_localPerm (α : Equiv.Perm (Fin N)) (i : Fin N)
    (ρ : TemplateState Loc Msg D N) :
    projTempSingle (α i) (localPerm α ρ) = projTempSingle i ρ := by
  ext k <;> simp

@[simp] theorem projGlobalSingle_globalPerm (α : Equiv.Perm (Fin N)) (i : Fin N)
    (κ : GlobalConfig Loc Msg BufElem D N) :
    projGlobalSingle (α i) (globalPerm α κ) = projGlobalSingle i κ := by
  apply GlobalConfig.ext <;> funext <;> simp

end IndexProjections

/-! ### Projection preservation (`lem:IDProjPath`, `lem:ps1`) and literal erratum -/

section ProjectionPreservation

variable {Loc Msg BufElem D : Type*} {N : ℕ}

/-- Projection of template transitions onto `(i, j)`. -/
def projTransPair (i j : Fin N) : TemplateTrans Msg N → TemplateTrans Msg 2
  | .csnd m => .csnd m
  | .crcv S => .crcv (fun k ↦ if k.val = 0 then S i else S j)
  | .comp => .comp
  | .crash => .crash
  | .stutter => .stutter

/-- Projection of template transitions onto `i`. -/
def projTransSingle (i : Fin N) : TemplateTrans Msg N → TemplateTrans Msg 1
  | .csnd m => .csnd m
  | .crcv S => .crcv (fun _ ↦ S i)
  | .comp => .comp
  | .crash => .crash
  | .stutter => .stutter

private def projTempMap {K : ℕ} (f : Fin K → Fin N) (ρ : TemplateState Loc Msg D N) :
    TemplateState Loc Msg D K where
  pc := ρ.pc
  rcvd k := ρ.rcvd (f k)
  lvar k := ρ.lvar (f k)

private def projGlobalMap {K : ℕ} (f : Fin K → Fin N)
    (κ : GlobalConfig Loc Msg BufElem D N) : GlobalConfig Loc Msg BufElem D K where
  lstate k := projTempMap f (κ.lstate (f k))
  buf s r := κ.buf (f s) (f r)
  active k := κ.active (f k)

private def projTransMap {K : ℕ} (f : Fin K → Fin N) :
    TemplateTrans Msg N → TemplateTrans Msg K
  | .csnd m => .csnd m
  | .crcv S => .crcv (fun k ↦ S (f k))
  | .comp => .comp
  | .crash => .crash
  | .stutter => .stutter

private lemma projTempMap_templateInit {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) : projTempMap f (templateInit A N) = templateInit A K := by ext <;> rfl

private lemma projGlobalMap_globalInit {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) :
    projGlobalMap f (globalInit (BufElem := BufElem) A N) = globalInit A K := by
  apply GlobalConfig.ext <;> funext <;> rfl

private lemma procEnabled_projGlobalMap_iff {K : ℕ} (f : Fin K → Fin N)
    (κ : GlobalConfig Loc Msg BufElem D N) (k : Fin K) (L : Set Loc) :
    ProcEnabled (projGlobalMap f κ) k L ↔ ProcEnabled κ (f k) L := by
  rw [procEnabled_def, procEnabled_def]; rfl

private lemma projTempMap_crcv {K : ℕ} (A : SymPointToPointAlg Loc Msg D) (f : Fin K → Fin N)
    {ρ ρ' : TemplateState Loc Msg D N} {S : Fin N → Set Msg}
    (h : TemplateStep A ρ (.crcv S) ρ') :
    TemplateStep A (projTempMap f ρ) (.crcv (fun k ↦ S (f k))) (projTempMap f ρ') :=
  ⟨h.1, h.2.1, h.2.2.1, fun k ↦ h.2.2.2.1 (f k), fun k ↦ h.2.2.2.2 (f k)⟩

private lemma projTempMap_other {K : ℕ} (A : SymPointToPointAlg Loc Msg D) (f : Fin K → Fin N)
    {ρ ρ' : TemplateState Loc Msg D N} {tr : TemplateTrans Msg N} (hne : ∀ S, tr ≠ .crcv S)
    (h : TemplateStep A ρ tr ρ') :
    TemplateStep A (projTempMap f ρ) (projTransMap f tr) (projTempMap f ρ') := by
  cases tr with
  | crcv S => exact False.elim (hne S rfl)
  | csnd m => exact ⟨h.1, h.2.1, h.2.2.1, fun k ↦ h.2.2.2.1 (f k), fun k ↦ h.2.2.2.2 (f k)⟩
  | comp => exact ⟨h.1, h.2.1, h.2.2.1, fun k ↦ h.2.2.2.1 (f k), fun k ↦ h.2.2.2.2 (f k)⟩
  | crash => exact ⟨h.1, h.2.1, fun k ↦ h.2.2 (f k)⟩
  | stutter =>
    change TemplateStep A (projTempMap f ρ) .stutter (projTempMap f ρ')
    rw [templateStep_stutter_iff] at h ⊢; exact congrArg (projTempMap f) h

private lemma projTempMap_step {K : ℕ} (A : SymPointToPointAlg Loc Msg D) (f : Fin K → Fin N)
    {ρ ρ' : TemplateState Loc Msg D N} {tr : TemplateTrans Msg N}
    (h : TemplateStep A ρ tr ρ') :
    TemplateStep A (projTempMap f ρ) (projTransMap f tr) (projTempMap f ρ') := by
  cases tr with
  | crcv S => exact projTempMap_crcv A f h
  | _ => exact projTempMap_other A f (fun _ heq ↦ by cases heq) h

private lemma projGlobalMap_frozenS {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : GlobalConfig Loc Msg BufElem D N} {k : Fin K}
    (h : FrozenS A κ κ' (f k)) : FrozenS A (projGlobalMap f κ) (projGlobalMap f κ') k :=
  ⟨projTempMap_step A f h.1, h.2.1, fun r ↦ h.2.2 (f r)⟩

private lemma projGlobalMap_frozenR {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : GlobalConfig Loc Msg BufElem D N} {k : Fin K}
    (h : FrozenR A κ κ' (f k)) : FrozenR A (projGlobalMap f κ) (projGlobalMap f κ') k :=
  ⟨projTempMap_step A f h.1, h.2.1, fun s ↦ h.2.2 (f s)⟩

private lemma projGlobalMap_schedStepU {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : UntimedConfig Loc Msg D N} (h : SchedStepU A κ κ') :
    SchedStepU A (projGlobalMap f κ) (projGlobalMap f κ') :=
  ⟨fun k ↦ h.1 (f k), fun k ↦ (h.2.1 (f k)).elim (Or.inl ∘ projTempMap_step A f)
      (Or.inr ∘ projTempMap_step A f),
    fun k hpc ↦ h.2.2.1 (f k) hpc, fun s r hpc ↦ h.2.2.2.1 (f s) (f r) hpc,
    fun r hpc s ↦ h.2.2.2.2 (f r) hpc (f s)⟩

private lemma projGlobalMap_sndStepU {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : UntimedConfig Loc Msg D N} (h : SndStepU A κ κ') :
    SndStepU A (projGlobalMap f κ) (projGlobalMap f κ') :=
  ⟨fun k hk ↦ projGlobalMap_frozenS A f
      (h.1 (f k) ((procEnabled_projGlobalMap_iff f κ k _).not.mp hk)),
    fun k hk ↦ let ⟨⟨m, hm⟩, hact⟩ := h.2 (f k) ((procEnabled_projGlobalMap_iff f κ k _).mp hk)
      ⟨⟨m, fun r ↦ hm.1 (f r), fun r ↦ hm.2.1 (f r), projTempMap_step A f hm.2.2⟩, hact⟩⟩

private lemma projGlobalMap_rcvStepU {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : UntimedConfig Loc Msg D N} (h : RcvStepU A κ κ') :
    RcvStepU A (projGlobalMap f κ) (projGlobalMap f κ') :=
  ⟨fun k hk ↦ projGlobalMap_frozenR A f
      (h.1 (f k) ((procEnabled_projGlobalMap_iff f κ k _).not.mp hk)),
    fun k hk ↦ let ⟨⟨S, hS⟩, hact⟩ := h.2 (f k) ((procEnabled_projGlobalMap_iff f κ k _).mp hk)
      ⟨⟨fun s ↦ S (f s), fun s ↦ hS.1 (f s), fun s ↦ hS.2.1 (f s), projTempMap_crcv A f hS.2.2⟩,
        hact⟩⟩

private lemma projGlobalMap_compStep {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : GlobalConfig Loc Msg BufElem D N} (h : CompStep A κ κ') :
    CompStep A (projGlobalMap f κ) (projGlobalMap f κ') :=
  ⟨fun k hk ↦ let ⟨hc, ha⟩ := h.1 (f k) ((procEnabled_projGlobalMap_iff f κ k _).mp hk)
      ⟨projTempMap_step A f hc, ha⟩,
    fun k hk ↦ let ⟨hs, ha⟩ := h.2.1 (f k) ((procEnabled_projGlobalMap_iff f κ k _).not.mp hk)
      ⟨projTempMap_step A f hs, ha⟩,
    fun s r ↦ h.2.2 (f s) (f r)⟩

private lemma projGlobalMap_untimedInternalStep {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : UntimedConfig Loc Msg D N} {tag : SubroundTag}
    (h : UntimedInternalStep A κ tag κ') :
    UntimedInternalStep A (projGlobalMap f κ) tag (projGlobalMap f κ') := by
  cases tag with
  | sched => exact projGlobalMap_schedStepU A f h
  | snd => exact projGlobalMap_sndStepU A f h
  | rcv => exact projGlobalMap_rcvStepU A f h
  | comp => exact projGlobalMap_compStep A f h

private lemma projGlobalMap_untimedRoundStep {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ₀ κ₄ : UntimedConfig Loc Msg D N} (h : UntimedRoundStep A κ₀ κ₄) :
    UntimedRoundStep A (projGlobalMap f κ₀) (projGlobalMap f κ₄) :=
  ⟨projGlobalMap f h.choose, projGlobalMap f h.choose_spec.choose,
    projGlobalMap f h.choose_spec.choose_spec.choose,
    projGlobalMap_schedStepU A f h.choose_spec.choose_spec.choose_spec.1,
    projGlobalMap_sndStepU A f h.choose_spec.choose_spec.choose_spec.2.1,
    projGlobalMap_rcvStepU A f h.choose_spec.choose_spec.choose_spec.2.2.1,
    projGlobalMap_compStep A f h.choose_spec.choose_spec.choose_spec.2.2.2⟩

private lemma projGlobalMap_schedStepT {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : TimedConfig Loc Msg D N} (h : SchedStepT A κ κ') :
    SchedStepT A (projGlobalMap f κ) (projGlobalMap f κ') :=
  ⟨fun k ↦ h.1 (f k), fun k ↦ (h.2.1 (f k)).elim (Or.inl ∘ projTempMap_step A f)
      (Or.inr ∘ projTempMap_step A f),
    fun k hpc ↦ h.2.2.1 (f k) hpc, fun s r hpc ↦ h.2.2.2.1 (f s) (f r) hpc,
    fun r hpc s ↦ h.2.2.2.2 (f r) hpc (f s)⟩

private lemma projGlobalMap_sndStepT {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : TimedConfig Loc Msg D N} (h : SndStepT A κ κ') :
    SndStepT A (projGlobalMap f κ) (projGlobalMap f κ') :=
  ⟨fun k hk ↦ projGlobalMap_frozenS A f
      (h.1 (f k) ((procEnabled_projGlobalMap_iff f κ k _).not.mp hk)),
    fun k hk ↦ let ⟨⟨m, hm⟩, hact⟩ := h.2 (f k) ((procEnabled_projGlobalMap_iff f κ k _).mp hk)
      ⟨⟨m, fun r ↦ hm.1 (f r), fun r ↦ hm.2.1 (f r), projTempMap_step A f hm.2.2⟩, hact⟩⟩

private lemma projGlobalMap_rcvStepT {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : TimedConfig Loc Msg D N} (h : RcvStepT A κ κ') :
    RcvStepT A (projGlobalMap f κ) (projGlobalMap f κ') :=
  ⟨fun k hk ↦ projGlobalMap_frozenR A f
      (h.1 (f k) ((procEnabled_projGlobalMap_iff f κ k _).not.mp hk)),
    fun k hk ↦ let ⟨⟨S, hS⟩, hact⟩ := h.2 (f k) ((procEnabled_projGlobalMap_iff f κ k _).mp hk)
      ⟨⟨fun s ↦ S (f s), fun s ↦ hS.1 (f s), fun s ↦ hS.2.1 (f s), projTempMap_crcv A f hS.2.2⟩,
        hact⟩⟩

private lemma projGlobalMap_timedInternalStep {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ κ' : TimedConfig Loc Msg D N} {tag : SubroundTag}
    (h : TimedInternalStep A κ tag κ') :
    TimedInternalStep A (projGlobalMap f κ) tag (projGlobalMap f κ') := by
  cases tag with
  | sched => exact projGlobalMap_schedStepT A f h
  | snd => exact projGlobalMap_sndStepT A f h
  | rcv => exact projGlobalMap_rcvStepT A f h
  | comp => exact projGlobalMap_compStep A f h

private lemma projGlobalMap_timedRoundStep {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {κ₀ κ₄ : TimedConfig Loc Msg D N} (h : TimedRoundStep A κ₀ κ₄) :
    TimedRoundStep A (projGlobalMap f κ₀) (projGlobalMap f κ₄) :=
  ⟨projGlobalMap f h.choose, projGlobalMap f h.choose_spec.choose,
    projGlobalMap f h.choose_spec.choose_spec.choose,
    projGlobalMap_schedStepT A f h.choose_spec.choose_spec.choose_spec.1,
    projGlobalMap_sndStepT A f h.choose_spec.choose_spec.choose_spec.2.1,
    projGlobalMap_rcvStepT A f h.choose_spec.choose_spec.choose_spec.2.2.1,
    projGlobalMap_compStep A f h.choose_spec.choose_spec.choose_spec.2.2.2⟩

private lemma projGlobalMap_isUntimedSubroundRun {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {π : ℕ → UntimedConfig Loc Msg D N} (h : IsUntimedSubroundRun A π) :
    IsUntimedSubroundRun A (fun k ↦ projGlobalMap f (π k)) :=
  ⟨by dsimp only; rw [h.1, projGlobalMap_globalInit], fun k ↦
    ⟨projGlobalMap_schedStepU A f (h.2 k).1, projGlobalMap_sndStepU A f (h.2 k).2.1,
      projGlobalMap_rcvStepU A f (h.2 k).2.2.1, projGlobalMap_compStep A f (h.2 k).2.2.2⟩⟩

private lemma projGlobalMap_isSyncSubroundRun {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {π : ℕ → UntimedConfig Loc Msg D N} (h : IsSyncSubroundRun A π) :
    IsSyncSubroundRun A (fun k ↦ projGlobalMap f (π k)) :=
  ⟨projGlobalMap_isUntimedSubroundRun A f h.1, fun k a hnc ↦ h.2 k (f a) hnc⟩

private lemma projGlobalMap_isAsyncSubroundRun {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    {f : Fin K → Fin N} (hf : Function.Injective f) {π : ℕ → UntimedConfig Loc Msg D N}
    (h : IsAsyncSubroundRun A π) :
    IsAsyncSubroundRun A (fun k ↦ projGlobalMap f (π k)) :=
  ⟨projGlobalMap_isUntimedSubroundRun A f h.1, fun k a b ha hb ↦ hf (h.2 k (f a) (f b) ha hb)⟩

private lemma projGlobalMap_isTimedSubroundRun {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) {π : ℕ → TimedConfig Loc Msg D N} (h : IsTimedSubroundRun A π) :
    IsTimedSubroundRun A (fun k ↦ projGlobalMap f (π k)) :=
  ⟨by dsimp only; rw [h.1, projGlobalMap_globalInit], fun k ↦
    ⟨projGlobalMap_schedStepT A f (h.2 k).1, projGlobalMap_sndStepT A f (h.2 k).2.1,
      projGlobalMap_rcvStepT A f (h.2 k).2.2.1, projGlobalMap_compStep A f (h.2 k).2.2.2⟩⟩

private lemma projGlobalMap_holdsPS1 {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) (Δ : ℕ) {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS1 A Δ π) :
    HoldsPS1 A Δ (fun k ↦ projGlobalMap f (π k)) := fun r k hk hrun s m age hmem ↦
  h (f r) k hk ((procEnabled_projGlobalMap_iff f (π (4 * k - 2)) r _).mp hrun) (f s) m age hmem

private lemma projGlobalMap_holdsPS2 {K : ℕ} (A : SymPointToPointAlg Loc Msg D)
    (f : Fin K → Fin N) (Φ : ℕ) {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS2 A Φ π) :
    HoldsPS2 A Φ (fun k ↦ projGlobalMap f (π k)) := fun a k hk hcorr ↦
  let ⟨t, ht1, ht2, hen⟩ := h (f a) k hk (fun l hl1 hl2 ↦ hcorr l hl1 hl2)
  ⟨t, ht1, ht2, hen.elim (Or.inl ∘ (procEnabled_projGlobalMap_iff f (π t) a _).mpr)
    (fun h ↦ h.elim (Or.inr ∘ Or.inl ∘ (procEnabled_projGlobalMap_iff f (π t) a _).mpr)
      (Or.inr ∘ Or.inr ∘ (procEnabled_projGlobalMap_iff f (π t) a _).mpr))⟩

private lemma pairIdx_inj {i j : Fin N} (hij : i ≠ j) :
    Function.Injective (fun k : Fin 2 ↦ if k.val = 0 then i else j) := by
  intro a b hab
  rcases a with ⟨_ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _, hb⟩ <;>
    first | rfl | exact absurd hab hij | exact absurd hab.symm hij | omega

/-- Proposition (`prop:ProjInitTempConf`): two-index projection preserves `templateInit`. -/
@[simp] theorem projTempPair_templateInit (A : SymPointToPointAlg Loc Msg D) (i j : Fin N) :
    projTempPair i j (templateInit A N) = templateInit A 2 := projTempMap_templateInit A _
@[simp] theorem tempProjTwo_templateInit (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N) :
    tempProjTwo hN (templateInit A N) = templateInit A 2 :=
  projTempPair_templateInit A ⟨0, by omega⟩ ⟨1, by omega⟩
@[simp] theorem projTempSingle_templateInit (A : SymPointToPointAlg Loc Msg D) (i : Fin N) :
    projTempSingle i (templateInit A N) = templateInit A 1 := projTempMap_templateInit A _
@[simp] theorem tempProjOne_templateInit (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N) :
    tempProjOne hN (templateInit A N) = templateInit A 1 :=
  projTempSingle_templateInit A ⟨0, by omega⟩

/-- Proposition (`prop:ProjTempReceive`): two-index projection preserves `.crcv` steps. -/
theorem projTempPair_crcv (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {ρ ρ' : TemplateState Loc Msg D N} {S : Fin N → Set Msg}
    (h : TemplateStep A ρ (.crcv S) ρ') :
    TemplateStep A (projTempPair i j ρ) (.crcv (fun k ↦ if k.val = 0 then S i else S j))
      (projTempPair i j ρ') := by
  have heq : (fun k : Fin 2 ↦ if k.val = 0 then S i else S j) =
      (fun k ↦ S (if k.val = 0 then i else j)) := by
    funext k; by_cases hk : k.val = 0 <;> simp [hk]
  rw [heq]; exact projTempMap_crcv A (fun k ↦ if k.val = 0 then i else j) h

/-- Proposition (`prop:ProjTempOtherActions`): two-index projection preserves non-receive
template transitions. -/
theorem projTempPair_other (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {ρ ρ' : TemplateState Loc Msg D N} {tr : TemplateTrans Msg N} (hne : ∀ S, tr ≠ .crcv S)
    (h : TemplateStep A ρ tr ρ') :
    TemplateStep A (projTempPair i j ρ) (projTransPair i j tr) (projTempPair i j ρ') := by
  have heq : projTransPair i j tr =
      projTransMap (fun k : Fin 2 ↦ if k.val = 0 then i else j) tr := by
    cases tr with | crcv S => exact False.elim (hne S rfl) | _ => rfl
  rw [heq]; exact projTempMap_other A _ hne h

theorem projTempPair_step (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {ρ ρ' : TemplateState Loc Msg D N} {tr : TemplateTrans Msg N}
    (h : TemplateStep A ρ tr ρ') :
    TemplateStep A (projTempPair i j ρ) (projTransPair i j tr) (projTempPair i j ρ') := by
  cases tr with
  | crcv S => exact projTempPair_crcv A i j h
  | _ => exact projTempPair_other A i j (fun _ heq ↦ by cases heq) h

theorem projTempSingle_crcv (A : SymPointToPointAlg Loc Msg D) (i : Fin N)
    {ρ ρ' : TemplateState Loc Msg D N} {S : Fin N → Set Msg}
    (h : TemplateStep A ρ (.crcv S) ρ') :
    TemplateStep A (projTempSingle i ρ) (.crcv (fun _ ↦ S i)) (projTempSingle i ρ') :=
  projTempMap_crcv A (fun _ ↦ i) h

theorem projTempSingle_step (A : SymPointToPointAlg Loc Msg D) (i : Fin N)
    {ρ ρ' : TemplateState Loc Msg D N} {tr : TemplateTrans Msg N}
    (h : TemplateStep A ρ tr ρ') :
    TemplateStep A (projTempSingle i ρ) (projTransSingle i tr) (projTempSingle i ρ') :=
  projTempMap_step A (fun _ ↦ i) h

/-- Proposition (`prop:ProjInitGlobalConf`): two-index projection preserves `globalInit`. -/
@[simp] theorem projGlobalPair_globalInit (A : SymPointToPointAlg Loc Msg D) (i j : Fin N) :
    projGlobalPair i j (globalInit (BufElem := BufElem) A N) = globalInit A 2 :=
  projGlobalMap_globalInit A _
@[simp] theorem globalProjTwo_globalInit (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N) :
    globalProjTwo hN (globalInit (BufElem := BufElem) A N) = globalInit A 2 :=
  projGlobalPair_globalInit A ⟨0, by omega⟩ ⟨1, by omega⟩
@[simp] theorem projGlobalSingle_globalInit (A : SymPointToPointAlg Loc Msg D) (i : Fin N) :
    projGlobalSingle i (globalInit (BufElem := BufElem) A N) = globalInit A 1 :=
  projGlobalMap_globalInit A _
@[simp] theorem globalProjOne_globalInit (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N) :
    globalProjOne hN (globalInit (BufElem := BufElem) A N) = globalInit A 1 :=
  projGlobalSingle_globalInit A ⟨0, by omega⟩

/-- Proposition (`prop:ProjGlobalInternalTransitions`), untimed two-index case. -/
theorem projGlobalPair_untimedInternalStep (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {κ κ' : UntimedConfig Loc Msg D N} {tag : SubroundTag}
    (h : UntimedInternalStep A κ tag κ') :
    UntimedInternalStep A (projGlobalPair i j κ) tag (projGlobalPair i j κ') :=
  projGlobalMap_untimedInternalStep A _ h

/-- Proposition (`prop:ProjGlobalObservableTransitions`), untimed two-index case. -/
theorem projGlobalPair_untimedRoundStep (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {κ₀ κ₄ : UntimedConfig Loc Msg D N} (h : UntimedRoundStep A κ₀ κ₄) :
    UntimedRoundStep A (projGlobalPair i j κ₀) (projGlobalPair i j κ₄) :=
  projGlobalMap_untimedRoundStep A _ h

theorem globalProjTwo_untimedInternalStep (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N)
    {κ κ' : UntimedConfig Loc Msg D N} {tag : SubroundTag} (h : UntimedInternalStep A κ tag κ') :
    UntimedInternalStep A (globalProjTwo hN κ) tag (globalProjTwo hN κ') :=
  projGlobalPair_untimedInternalStep A ⟨0, by omega⟩ ⟨1, by omega⟩ h

theorem globalProjTwo_untimedRoundStep (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N)
    {κ₀ κ₄ : UntimedConfig Loc Msg D N} (h : UntimedRoundStep A κ₀ κ₄) :
    UntimedRoundStep A (globalProjTwo hN κ₀) (globalProjTwo hN κ₄) :=
  projGlobalPair_untimedRoundStep A ⟨0, by omega⟩ ⟨1, by omega⟩ h

theorem projGlobalPair_timedInternalStep (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {κ κ' : TimedConfig Loc Msg D N} {tag : SubroundTag} (h : TimedInternalStep A κ tag κ') :
    TimedInternalStep A (projGlobalPair i j κ) tag (projGlobalPair i j κ') :=
  projGlobalMap_timedInternalStep A _ h

theorem projGlobalPair_timedRoundStep (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {κ₀ κ₄ : TimedConfig Loc Msg D N} (h : TimedRoundStep A κ₀ κ₄) :
    TimedRoundStep A (projGlobalPair i j κ₀) (projGlobalPair i j κ₄) :=
  projGlobalMap_timedRoundStep A _ h

theorem globalProjTwo_timedInternalStep (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N)
    {κ κ' : TimedConfig Loc Msg D N} {tag : SubroundTag} (h : TimedInternalStep A κ tag κ') :
    TimedInternalStep A (globalProjTwo hN κ) tag (globalProjTwo hN κ') :=
  projGlobalPair_timedInternalStep A ⟨0, by omega⟩ ⟨1, by omega⟩ h

theorem globalProjTwo_timedRoundStep (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N)
    {κ₀ κ₄ : TimedConfig Loc Msg D N} (h : TimedRoundStep A κ₀ κ₄) :
    TimedRoundStep A (globalProjTwo hN κ₀) (globalProjTwo hN κ₄) :=
  projGlobalPair_timedRoundStep A ⟨0, by omega⟩ ⟨1, by omega⟩ h

theorem projGlobalPair_isUntimedSubroundRun (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsUntimedSubroundRun A π) :
    IsUntimedSubroundRun A (fun k ↦ projGlobalPair i j (π k)) :=
  projGlobalMap_isUntimedSubroundRun A _ h

theorem projGlobalPair_isSyncSubroundRun (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsSyncSubroundRun A π) :
    IsSyncSubroundRun A (fun k ↦ projGlobalPair i j (π k)) :=
  projGlobalMap_isSyncSubroundRun A _ h

theorem projGlobalPair_isAsyncSubroundRun (A : SymPointToPointAlg Loc Msg D)
    {i j : Fin N} (hij : i ≠ j) {π : ℕ → UntimedConfig Loc Msg D N}
    (h : IsAsyncSubroundRun A π) : IsAsyncSubroundRun A (fun k ↦ projGlobalPair i j (π k)) :=
  projGlobalMap_isAsyncSubroundRun A (pairIdx_inj hij) h

theorem projGlobalPair_isTimedSubroundRun (A : SymPointToPointAlg Loc Msg D) (i j : Fin N)
    {π : ℕ → TimedConfig Loc Msg D N} (h : IsTimedSubroundRun A π) :
    IsTimedSubroundRun A (fun k ↦ projGlobalPair i j (π k)) :=
  projGlobalMap_isTimedSubroundRun A _ h

/-- Lemma (`lem:ps1` part a), generalized to any `(i, j)` pair projection. -/
theorem projGlobalPair_holdsPS1 (A : SymPointToPointAlg Loc Msg D) (i j : Fin N) (Δ : ℕ)
    {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS1 A Δ π) :
    HoldsPS1 A Δ (fun k ↦ projGlobalPair i j (π k)) := projGlobalMap_holdsPS1 A _ Δ h

/-- Lemma (`lem:ps1` part b), generalized to any `(i, j)` pair projection. -/
theorem projGlobalPair_holdsPS2 (A : SymPointToPointAlg Loc Msg D) (i j : Fin N) (Φ : ℕ)
    {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS2 A Φ π) :
    HoldsPS2 A Φ (fun k ↦ projGlobalPair i j (π k)) := projGlobalMap_holdsPS2 A _ Φ h

/-- Lemma (`lem:ps1` part a): `globalProjTwo` preserves `(PS1)`. -/
theorem globalProjTwo_holdsPS1 (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N) (Δ : ℕ)
    {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS1 A Δ π) :
    HoldsPS1 A Δ (fun k ↦ globalProjTwo hN (π k)) :=
  projGlobalPair_holdsPS1 A ⟨0, by omega⟩ ⟨1, by omega⟩ Δ h

/-- Lemma (`lem:ps1` part b): `globalProjTwo` preserves `(PS2)`. -/
theorem globalProjTwo_holdsPS2 (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N) (Φ : ℕ)
    {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS2 A Φ π) :
    HoldsPS2 A Φ (fun k ↦ globalProjTwo hN (π k)) :=
  projGlobalPair_holdsPS2 A ⟨0, by omega⟩ ⟨1, by omega⟩ Φ h

/-- Lemma (`lem:IDProjPath`), unrestricted untimed admissible paths (`2 ≤ N`). -/
theorem globalProjTwo_isAdmissibleU (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleU A π) :
    IsAdmissibleU A (fun k ↦ globalProjTwo hN (π k)) :=
  ⟨by dsimp only; rw [h.1, globalProjTwo_globalInit], fun k ↦ globalProjTwo hN (h.2.choose k),
    h.2.choose_spec.1.map _, projGlobalPair_isUntimedSubroundRun A _ _ h.2.choose_spec.2⟩

/-- Lemma (`lem:IDProjPath`), synchronous untimed admissible paths (`2 ≤ N`). -/
theorem globalProjTwo_isAdmissibleSync (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleSync A π) :
    IsAdmissibleSync A (fun k ↦ globalProjTwo hN (π k)) :=
  ⟨by dsimp only; rw [h.1, globalProjTwo_globalInit], fun k ↦ globalProjTwo hN (h.2.choose k),
    h.2.choose_spec.1.map _, projGlobalPair_isSyncSubroundRun A _ _ h.2.choose_spec.2⟩

/-- Lemma (`lem:IDProjPath`), asynchronous untimed admissible paths (`2 ≤ N`). -/
theorem globalProjTwo_isAdmissibleAsync (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleAsync A π) :
    IsAdmissibleAsync A (fun k ↦ globalProjTwo hN (π k)) :=
  ⟨by dsimp only; rw [h.1, globalProjTwo_globalInit], fun k ↦ globalProjTwo hN (h.2.choose k),
    h.2.choose_spec.1.map _,
    projGlobalPair_isAsyncSubroundRun A (by intro heq; cases heq) h.2.choose_spec.2⟩

/-- Lemma (`lem:IDProjPath`), unconstrained timed admissible paths (`2 ≤ N`). -/
theorem globalProjTwo_isAdmissibleTimed (A : SymPointToPointAlg Loc Msg D) (hN : 2 ≤ N)
    {π : ℕ → TimedConfig Loc Msg D N} (h : IsAdmissibleTimed A π) :
    IsAdmissibleTimed A (fun k ↦ globalProjTwo hN (π k)) :=
  ⟨by dsimp only; rw [h.1, globalProjTwo_globalInit], fun k ↦ globalProjTwo hN (h.2.choose k),
    h.2.choose_spec.1.map _, projGlobalPair_isTimedSubroundRun A _ _ h.2.choose_spec.2⟩

/-- Lemma (`lem:IDProjPath`), partial synchrony direct sub-round paths (`2 ≤ N`). -/
theorem globalProjTwo_isAdmissiblePartialSyncSubround (A : SymPointToPointAlg Loc Msg D)
    (hN : 2 ≤ N) (Δ Φ : ℕ) {π : ℕ → TimedConfig Loc Msg D N}
    (h : IsAdmissiblePartialSyncSubround A Δ Φ π) :
    IsAdmissiblePartialSyncSubround A Δ Φ (fun k ↦ globalProjTwo hN (π k)) :=
  ⟨projGlobalPair_isTimedSubroundRun A _ _ h.1,
    globalProjTwo_holdsPS1 A hN Δ h.2.1, globalProjTwo_holdsPS2 A hN Φ h.2.2⟩

/-- Lemma (`lem:IDProjPath`), stuttered partial synchrony admissible paths (`2 ≤ N`). -/
theorem globalProjTwo_isAdmissiblePartialSync (A : SymPointToPointAlg Loc Msg D)
    (hN : 2 ≤ N) (Δ Φ : ℕ) {π : ℕ → TimedConfig Loc Msg D N}
    (h : IsAdmissiblePartialSync A Δ Φ π) :
    IsAdmissiblePartialSync A Δ Φ (fun k ↦ globalProjTwo hN (π k)) :=
  ⟨by dsimp only; rw [h.1, globalProjTwo_globalInit], fun k ↦ globalProjTwo hN (h.2.choose k),
    h.2.choose_spec.1.map _,
    globalProjTwo_isAdmissiblePartialSyncSubround A hN Δ Φ h.2.choose_spec.2⟩

theorem projGlobalSingle_untimedInternalStep (A : SymPointToPointAlg Loc Msg D) (i : Fin N)
    {κ κ' : UntimedConfig Loc Msg D N} {tag : SubroundTag} (h : UntimedInternalStep A κ tag κ') :
    UntimedInternalStep A (projGlobalSingle i κ) tag (projGlobalSingle i κ') :=
  projGlobalMap_untimedInternalStep A _ h

theorem projGlobalSingle_untimedRoundStep (A : SymPointToPointAlg Loc Msg D) (i : Fin N)
    {κ₀ κ₄ : UntimedConfig Loc Msg D N} (h : UntimedRoundStep A κ₀ κ₄) :
    UntimedRoundStep A (projGlobalSingle i κ₀) (projGlobalSingle i κ₄) :=
  projGlobalMap_untimedRoundStep A _ h

theorem projGlobalSingle_timedInternalStep (A : SymPointToPointAlg Loc Msg D) (i : Fin N)
    {κ κ' : TimedConfig Loc Msg D N} {tag : SubroundTag} (h : TimedInternalStep A κ tag κ') :
    TimedInternalStep A (projGlobalSingle i κ) tag (projGlobalSingle i κ') :=
  projGlobalMap_timedInternalStep A _ h

theorem projGlobalSingle_timedRoundStep (A : SymPointToPointAlg Loc Msg D) (i : Fin N)
    {κ₀ κ₄ : TimedConfig Loc Msg D N} (h : TimedRoundStep A κ₀ κ₄) :
    TimedRoundStep A (projGlobalSingle i κ₀) (projGlobalSingle i κ₄) :=
  projGlobalMap_timedRoundStep A _ h

theorem projGlobalSingle_isUntimedSubroundRun (A : SymPointToPointAlg Loc Msg D) (i : Fin N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsUntimedSubroundRun A π) :
    IsUntimedSubroundRun A (fun k ↦ projGlobalSingle i (π k)) :=
  projGlobalMap_isUntimedSubroundRun A _ h

theorem projGlobalSingle_isSyncSubroundRun (A : SymPointToPointAlg Loc Msg D) (i : Fin N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsSyncSubroundRun A π) :
    IsSyncSubroundRun A (fun k ↦ projGlobalSingle i (π k)) :=
  projGlobalMap_isSyncSubroundRun A _ h

theorem projGlobalSingle_isAsyncSubroundRun (A : SymPointToPointAlg Loc Msg D) (i : Fin N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAsyncSubroundRun A π) :
    IsAsyncSubroundRun A (fun k ↦ projGlobalSingle i (π k)) :=
  projGlobalMap_isAsyncSubroundRun A (fun a b _ ↦ Subsingleton.elim a b) h

theorem projGlobalSingle_isTimedSubroundRun (A : SymPointToPointAlg Loc Msg D) (i : Fin N)
    {π : ℕ → TimedConfig Loc Msg D N} (h : IsTimedSubroundRun A π) :
    IsTimedSubroundRun A (fun k ↦ projGlobalSingle i (π k)) :=
  projGlobalMap_isTimedSubroundRun A _ h

theorem projGlobalSingle_holdsPS1 (A : SymPointToPointAlg Loc Msg D) (i : Fin N) (Δ : ℕ)
    {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS1 A Δ π) :
    HoldsPS1 A Δ (fun k ↦ projGlobalSingle i (π k)) := projGlobalMap_holdsPS1 A _ Δ h

theorem projGlobalSingle_holdsPS2 (A : SymPointToPointAlg Loc Msg D) (i : Fin N) (Φ : ℕ)
    {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS2 A Φ π) :
    HoldsPS2 A Φ (fun k ↦ projGlobalSingle i (π k)) := projGlobalMap_holdsPS2 A _ Φ h

theorem globalProjOne_untimedInternalStep (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N)
    {κ κ' : UntimedConfig Loc Msg D N} {tag : SubroundTag} (h : UntimedInternalStep A κ tag κ') :
    UntimedInternalStep A (globalProjOne hN κ) tag (globalProjOne hN κ') :=
  projGlobalSingle_untimedInternalStep A ⟨0, by omega⟩ h

theorem globalProjOne_untimedRoundStep (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N)
    {κ₀ κ₄ : UntimedConfig Loc Msg D N} (h : UntimedRoundStep A κ₀ κ₄) :
    UntimedRoundStep A (globalProjOne hN κ₀) (globalProjOne hN κ₄) :=
  projGlobalSingle_untimedRoundStep A ⟨0, by omega⟩ h

theorem globalProjOne_timedInternalStep (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N)
    {κ κ' : TimedConfig Loc Msg D N} {tag : SubroundTag} (h : TimedInternalStep A κ tag κ') :
    TimedInternalStep A (globalProjOne hN κ) tag (globalProjOne hN κ') :=
  projGlobalSingle_timedInternalStep A ⟨0, by omega⟩ h

theorem globalProjOne_timedRoundStep (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N)
    {κ₀ κ₄ : TimedConfig Loc Msg D N} (h : TimedRoundStep A κ₀ κ₄) :
    TimedRoundStep A (globalProjOne hN κ₀) (globalProjOne hN κ₄) :=
  projGlobalSingle_timedRoundStep A ⟨0, by omega⟩ h

theorem globalProjOne_holdsPS1 (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N) (Δ : ℕ)
    {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS1 A Δ π) :
    HoldsPS1 A Δ (fun k ↦ globalProjOne hN (π k)) :=
  projGlobalSingle_holdsPS1 A ⟨0, by omega⟩ Δ h

theorem globalProjOne_holdsPS2 (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N) (Φ : ℕ)
    {π : ℕ → TimedConfig Loc Msg D N} (h : HoldsPS2 A Φ π) :
    HoldsPS2 A Φ (fun k ↦ globalProjOne hN (π k)) :=
  projGlobalSingle_holdsPS2 A ⟨0, by omega⟩ Φ h

theorem globalProjOne_isAdmissibleU (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleU A π) :
    IsAdmissibleU A (fun k ↦ globalProjOne hN (π k)) :=
  ⟨by dsimp only; rw [h.1, globalProjOne_globalInit], fun k ↦ globalProjOne hN (h.2.choose k),
    h.2.choose_spec.1.map _,
    projGlobalSingle_isUntimedSubroundRun A ⟨0, by omega⟩ h.2.choose_spec.2⟩

theorem globalProjOne_isAdmissibleSync (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleSync A π) :
    IsAdmissibleSync A (fun k ↦ globalProjOne hN (π k)) :=
  ⟨by dsimp only; rw [h.1, globalProjOne_globalInit], fun k ↦ globalProjOne hN (h.2.choose k),
    h.2.choose_spec.1.map _, projGlobalSingle_isSyncSubroundRun A ⟨0, by omega⟩ h.2.choose_spec.2⟩

theorem globalProjOne_isAdmissibleAsync (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N)
    {π : ℕ → UntimedConfig Loc Msg D N} (h : IsAdmissibleAsync A π) :
    IsAdmissibleAsync A (fun k ↦ globalProjOne hN (π k)) :=
  ⟨by dsimp only; rw [h.1, globalProjOne_globalInit], fun k ↦ globalProjOne hN (h.2.choose k),
    h.2.choose_spec.1.map _, projGlobalSingle_isAsyncSubroundRun A ⟨0, by omega⟩ h.2.choose_spec.2⟩

theorem globalProjOne_isAdmissibleTimed (A : SymPointToPointAlg Loc Msg D) (hN : 1 ≤ N)
    {π : ℕ → TimedConfig Loc Msg D N} (h : IsAdmissibleTimed A π) :
    IsAdmissibleTimed A (fun k ↦ globalProjOne hN (π k)) :=
  ⟨by dsimp only; rw [h.1, globalProjOne_globalInit], fun k ↦ globalProjOne hN (h.2.choose k),
    h.2.choose_spec.1.map _, projGlobalSingle_isTimedSubroundRun A ⟨0, by omega⟩ h.2.choose_spec.2⟩

theorem globalProjOne_isAdmissiblePartialSyncSubround (A : SymPointToPointAlg Loc Msg D)
    (hN : 1 ≤ N) (Δ Φ : ℕ) {π : ℕ → TimedConfig Loc Msg D N}
    (h : IsAdmissiblePartialSyncSubround A Δ Φ π) :
    IsAdmissiblePartialSyncSubround A Δ Φ (fun k ↦ globalProjOne hN (π k)) :=
  ⟨projGlobalSingle_isTimedSubroundRun A ⟨0, by omega⟩ h.1,
    globalProjOne_holdsPS1 A hN Δ h.2.1, globalProjOne_holdsPS2 A hN Φ h.2.2⟩

theorem globalProjOne_isAdmissiblePartialSync (A : SymPointToPointAlg Loc Msg D)
    (hN : 1 ≤ N) (Δ Φ : ℕ) {π : ℕ → TimedConfig Loc Msg D N}
    (h : IsAdmissiblePartialSync A Δ Φ π) :
    IsAdmissiblePartialSync A Δ Φ (fun k ↦ globalProjOne hN (π k)) :=
  ⟨by dsimp only; rw [h.1, globalProjOne_globalInit], fun k ↦ globalProjOne hN (h.2.choose k),
    h.2.choose_spec.1.map _,
    globalProjOne_isAdmissiblePartialSyncSubround A hN Δ Φ h.2.choose_spec.2⟩

end ProjectionPreservation

/-! ### Admissible-execution erratum counterexample for literal sub-round rules -/

section AdmissibleLiteralErrata

variable {Loc Msg D : Type*} {N : ℕ}

/-- Untimed sub-round run under the literal biconditional formulas of `models.tex` §3.2. -/
def IsLiteralSubroundRun (A : SymPointToPointAlg Loc Msg D)
    (π : ℕ → UntimedConfig Loc Msg D N) : Prop :=
  π 0 = globalInit A N ∧
    ∀ k, SchedStepU A (π (4 * k)) (π (4 * k + 1)) ∧
      SndStepLiteral A (π (4 * k + 1)) (π (4 * k + 2)) ∧
      RcvStepLiteral A (π (4 * k + 2)) (π (4 * k + 3)) ∧
      CompStepLiteral A (π (4 * k + 3)) (π (4 * k + 4))

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private noncomputable def litErrAlg : SymPointToPointAlg (Fin 4) Bool (Fin 3) where
  locSnd := {0}
  locRcv := {1}
  locComp := {2}
  locCrash := 3
  locInit := 0
  datumInit := 0
  nextLoc l := if l = 0 then 1 else if l = 1 then 2 else l
  genMsg l := if l = 0 then {true} else ∅
  nextVal l S d :=
    if l = 1 then (@ite _ (S = ∅) (Classical.propDecidable _) d 1)
    else if l = 2 then (if d = 0 then 0 else if d = 1 then 2 else 1)
    else d

private lemma litErrAlg_wellFormed : IsWellFormedLoc litErrAlg := by
  refine ⟨?_, ?_, ?_, ?_, by simp [litErrAlg], by simp [litErrAlg], by simp [litErrAlg]⟩
  · ext ⟨v, hv⟩
    simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_singleton_iff, litErrAlg]
    rcases v with _ | _ | _ | _ | _ <;> simp_all; omega
  · rw [Set.disjoint_iff]; intro x hx; simp [litErrAlg] at hx
  · rw [Set.disjoint_iff]; intro x hx; simp [litErrAlg] at hx
  · rw [Set.disjoint_iff]; intro x hx; simp [litErrAlg] at hx

private abbrev LitCfg := UntimedConfig (Fin 4) Bool (Fin 3) 3

private noncomputable def litK0 : LitCfg := globalInit litErrAlg 3
private noncomputable def litK1 : LitCfg := { litK0 with active := fun i ↦ decide (i = 2) }
private noncomputable def litK2 : LitCfg :=
  { lstate := fun i ↦ if i = 2 then ⟨1, fun _ ↦ ∅, fun _ ↦ 0⟩ else litK0.lstate i
    buf := fun s _ ↦ if s = 2 then {true} else ∅
    active := fun _ ↦ false }
private noncomputable def litK5 : LitCfg := { litK2 with active := fun i ↦ decide (i = 0) }
private noncomputable def litK6 : LitCfg :=
  { lstate := fun i ↦ if i = 0 ∨ i = 2 then ⟨1, fun _ ↦ ∅, fun _ ↦ 0⟩ else litK0.lstate i
    buf := fun s _ ↦ if s = 0 ∨ s = 2 then {true} else ∅
    active := fun _ ↦ false }
private noncomputable def litK9 : LitCfg := { litK6 with active := fun i ↦ decide (i = 0) }
private noncomputable def litK11 : LitCfg :=
  { lstate := fun i ↦
      if i = 0 then ⟨2, fun s ↦ if s = 2 then {true} else ∅, fun s ↦ if s = 2 then 1 else 0⟩
      else litK6.lstate i
    buf := fun s r ↦ if s = 2 ∧ r = 0 then ∅ else litK6.buf s r
    active := fun _ ↦ false }
private noncomputable def litK13 : LitCfg := { litK11 with active := fun i ↦ decide (i = 0) }
private noncomputable def litK16 : LitCfg :=
  { lstate := fun i ↦
      if i = 0 then ⟨2, fun s ↦ if s = 2 then {true} else ∅, fun s ↦ if s = 2 then 2 else 0⟩
      else litK11.lstate i
    buf := litK11.buf
    active := fun _ ↦ false }

private noncomputable def litPi3 : ℕ → LitCfg
  | 0 => litK0
  | 1 => litK1
  | 2 | 3 | 4 => litK2
  | 5 => litK5
  | 6 | 7 | 8 => litK6
  | 9 | 10 => litK9
  | 11 | 12 => litK11
  | 13 | 14 | 15 => litK13
  | _ + 16 => litK16

private lemma lit_sched_stutter {κ κ' : LitCfg} (hact : ∀ i, κ.active i = false)
    (hl : ∀ i, κ'.lstate i = κ.lstate i) (hnc : ∀ i, (κ'.lstate i).pc ≠ 3)
    (hb : ∀ s r, κ'.buf s r = κ.buf s r) : SchedStepU litErrAlg κ κ' :=
  ⟨hact, fun i ↦ Or.inl (by simp [hl i]), fun i hpc ↦ False.elim (hnc i hpc),
    fun s r _ ↦ (hb s r).symm, fun r hpc _ ↦ False.elim (hnc r hpc)⟩

private lemma lit_snd_no_enabled {κ : LitCfg}
    (hact : ∀ i, ¬ ProcEnabled κ i litErrAlg.locSnd)
    (hdis : ∀ i, (κ.lstate i).pc ≠ 0 ∨ ∀ r, κ.buf i r = ∅) :
    SndStepLiteral litErrAlg κ κ := by
  refine ⟨fun i ↦ ⟨fun _ ↦ ⟨rfl, rfl, fun _ ↦ rfl⟩, fun _ h ↦ hact i h⟩,
    fun i ↦ ⟨fun h ↦ False.elim (hact i h), fun ⟨m, _, hadd, hst⟩ ↦ ?_⟩,
    fun i h ↦ False.elim (hact i h)⟩
  rcases hdis i with hpc | hbuf
  · exact False.elim (hpc hst.1)
  · have hm : m ∈ κ.buf i 0 := (hadd 0).symm ▸ Or.inl rfl
    rw [hbuf 0] at hm; simp at hm

private lemma lit_rcv_no_enabled {κ : LitCfg}
    (hact : ∀ i, ¬ ProcEnabled κ i litErrAlg.locRcv) :
    RcvStepLiteral litErrAlg κ κ := by
  refine ⟨fun i ↦ ⟨fun _ ↦ ⟨rfl, rfl, fun _ ↦ rfl⟩, fun _ h ↦ hact i h⟩,
    fun i ↦ ⟨fun h ↦ False.elim (hact i h), fun ⟨S, _, _, hst⟩ ↦ ?_⟩,
    fun i h ↦ False.elim (hact i h)⟩
  have h1 : (κ.lstate i).pc = 1 := hst.1
  have h2 := hst.2.1
  rw [h1] at h2
  simp [litErrAlg] at h2

private lemma lit_comp_idle {κ : LitCfg} (hact : ∀ i, κ.active i = false)
    (hdis : ∀ i, (κ.lstate i).pc ≠ 2 ∨ ∃ j, (κ.lstate i).lvar j ≠
      litErrAlg.nextVal 2 ∅ ((κ.lstate i).lvar j)) :
    CompStepLiteral litErrAlg κ κ := by
  refine ⟨fun i ↦ ⟨fun h ↦ by simp [procEnabled_def, hact i] at h, fun h ↦ ?_⟩,
    fun i ↦ ⟨fun _ ↦ rfl, fun _ h ↦ by simp [procEnabled_def, hact i] at h⟩,
    fun _ _ ↦ rfl, fun i h ↦ by simp [procEnabled_def, hact i] at h⟩
  rcases hdis i with hpc | ⟨j, hj⟩
  · exact False.elim (hpc h.1)
  · exact False.elim (hj (h.1 ▸ h.2.2.2.2 j))

private lemma litK1_snd_litK2 : SndStepLiteral litErrAlg litK1 litK2 := by
  refine ⟨fun i ↦ ⟨fun hnot ↦ ?_, fun hfrz hen ↦ ?_⟩,
    fun i ↦ ⟨fun hen ↦ ?_, fun ⟨m, _, hm2, hm3⟩ ↦ ?_⟩, fun i _ ↦ rfl⟩
  · rcases fin3_cases i with rfl | rfl | rfl
    · refine ⟨?_, rfl, ?_⟩ <;> simp [litK1, litK2, litK0]
    · refine ⟨?_, rfl, ?_⟩ <;> simp [litK1, litK2, litK0]
    · simp [procEnabled_def, litK1, litK0, litErrAlg] at hnot
  · rcases fin3_cases i with rfl | rfl | rfl
    · simp [procEnabled_def, litK1] at hen
    · simp [procEnabled_def, litK1] at hen
    · have hpc := congrArg TemplateState.pc hfrz.1
      simp [litK1, litK2, litK0, litErrAlg] at hpc
  · rcases fin3_cases i with rfl | rfl | rfl
    · simp [procEnabled_def, litK1] at hen
    · simp [procEnabled_def, litK1] at hen
    · refine ⟨true, fun _ ↦ by simp [litK1, litK0], fun _ ↦ by simp [litK1, litK2, litK0],
        ⟨by simp [litK1, litK0, litErrAlg], by simp [litK1, litK2, litK0, litErrAlg],
          by simp [litK1, litK0, litErrAlg], fun _ ↦ by simp [litK1, litK2, litK0],
          fun _ ↦ by simp [litK1, litK2, litK0, litErrAlg]⟩⟩
  · rcases fin3_cases i with rfl | rfl | rfl
    · have hm : m ∈ litK2.buf 0 0 := (hm2 0).symm ▸ Or.inl rfl; simp [litK2] at hm
    · have hm : m ∈ litK2.buf 1 0 := (hm2 0).symm ▸ Or.inl rfl; simp [litK2] at hm
    · simp [procEnabled_def, litK1, litK0, litErrAlg]

private lemma litK5_snd_litK6 : SndStepLiteral litErrAlg litK5 litK6 := by
  refine ⟨fun i ↦ ⟨fun hnot ↦ ?_, fun hfrz hen ↦ ?_⟩,
    fun i ↦ ⟨fun hen ↦ ?_, fun ⟨m, _, hm2, hm3⟩ ↦ ?_⟩, fun i _ ↦ rfl⟩
  · rcases fin3_cases i with rfl | rfl | rfl
    · simp [procEnabled_def, litK5, litK2, litK0, litErrAlg] at hnot
    · refine ⟨?_, rfl, ?_⟩ <;> simp [litK5, litK6, litK2, litK0]
    · refine ⟨?_, rfl, ?_⟩ <;> simp [litK5, litK6, litK2, litK0]
  · rcases fin3_cases i with rfl | rfl | rfl
    · have hpc := congrArg TemplateState.pc hfrz.1
      simp [litK5, litK6, litK2, litK0, litErrAlg] at hpc
    · simp [procEnabled_def, litK5, litK2] at hen
    · simp [procEnabled_def, litK5, litK2] at hen
  · rcases fin3_cases i with rfl | rfl | rfl
    · refine ⟨true, fun _ ↦ by simp [litK5, litK2], fun _ ↦ by simp [litK5, litK6, litK2],
        ⟨by simp [litK5, litK2, litK0, litErrAlg], by simp [litK5, litK6, litK2, litK0, litErrAlg],
          by simp [litK5, litK2, litK0, litErrAlg], fun _ ↦ by simp [litK5, litK6, litK2, litK0],
          fun _ ↦ by simp [litK5, litK6, litK2, litK0, litErrAlg]⟩⟩
    · simp [procEnabled_def, litK5, litK2] at hen
    · simp [procEnabled_def, litK5, litK2] at hen
  · rcases fin3_cases i with rfl | rfl | rfl
    · simp [procEnabled_def, litK5, litK2, litK0, litErrAlg]
    · have hm : m ∈ litK6.buf 1 0 := (hm2 0).symm ▸ Or.inl rfl; simp [litK6] at hm
    · simp [litK5, litK2, litErrAlg] at hm3

private lemma litK9_rcv_litK11 : RcvStepLiteral litErrAlg litK9 litK11 := by
  refine ⟨fun i ↦ ⟨fun hnot ↦ ?_, fun hfrz hen ↦ ?_⟩,
    fun i ↦ ⟨fun hen ↦ ?_, fun ⟨S, _, _, hst⟩ ↦ ?_⟩, fun i _ ↦ rfl⟩
  · rcases fin3_cases i with rfl | rfl | rfl
    · simp [procEnabled_def, litK9, litK6, litErrAlg] at hnot
    · refine ⟨by simp [litK9, litK11, litK6], rfl, fun s ↦ ?_⟩
      rcases fin3_cases s with rfl | rfl | rfl <;> simp [litK9, litK11, litK6]
    · refine ⟨by simp [litK9, litK11, litK6], rfl, fun s ↦ ?_⟩
      rcases fin3_cases s with rfl | rfl | rfl <;> simp [litK9, litK11, litK6]
  · rcases fin3_cases i with rfl | rfl | rfl
    · have hpc := congrArg TemplateState.pc hfrz.1
      simp [litK9, litK11, litK6] at hpc
    · simp [procEnabled_def, litK9] at hen
    · simp [procEnabled_def, litK9] at hen
  · rcases fin3_cases i with rfl | rfl | rfl
    · refine ⟨fun s ↦ if s = 2 then {true} else ∅, fun s ↦ ?_, fun s ↦ ?_, ?_⟩
      · rcases fin3_cases s with rfl | rfl | rfl <;> simp [litK11]
      · rcases fin3_cases s with rfl | rfl | rfl <;> simp [litK9, litK11, litK6]
      · refine ⟨by simp [litK9, litK6, litErrAlg], by simp [litK9, litK11, litK6, litErrAlg],
          by simp [litK9, litK6, litErrAlg], fun s ↦ ?_, fun s ↦ ?_⟩
        · rcases fin3_cases s with rfl | rfl | rfl <;> simp [litK9, litK11, litK6]
        · rcases fin3_cases s with rfl | rfl | rfl <;> simp [litK9, litK11, litK6, litErrAlg]
    · simp [procEnabled_def, litK9] at hen
    · simp [procEnabled_def, litK9] at hen
  · rcases fin3_cases i with rfl | rfl | rfl
    · simp [procEnabled_def, litK9, litK6, litErrAlg]
    · simp [litK9, litK6, litK0, litErrAlg] at hst
    · have hpc := hst.2.1; simp [litK9, litK11, litK6, litErrAlg] at hpc

private lemma litK13_comp_litK16 : CompStepLiteral litErrAlg litK13 litK16 := by
  refine ⟨fun i ↦ ⟨fun hen ↦ ?_, fun hstep ↦ ?_⟩,
    fun i ↦ ⟨fun hnot ↦ ?_, fun hst hen ↦ ?_⟩, fun _ _ ↦ rfl, fun i _ ↦ rfl⟩
  · rcases fin3_cases i with rfl | rfl | rfl
    · refine ⟨by simp [litK13, litK11, litErrAlg], by simp [litK13, litK16, litK11, litErrAlg],
        by simp [litK13, litK11, litErrAlg], fun s ↦ by simp [litK13, litK16, litK11], fun s ↦ ?_⟩
      rcases fin3_cases s with rfl | rfl | rfl <;> simp [litK13, litK16, litK11, litErrAlg]
    · simp [procEnabled_def, litK13, litK11] at hen
    · simp [procEnabled_def, litK13, litK11] at hen
  · rcases fin3_cases i with rfl | rfl | rfl
    · simp [procEnabled_def, litK13, litK11, litErrAlg]
    · simp [litK13, litK11, litK6, litK0, litErrAlg] at hstep
    · simp [litK13, litK11, litK6, litErrAlg] at hstep
  · rcases fin3_cases i with rfl | rfl | rfl
    · simp [procEnabled_def, litK13, litK11, litErrAlg] at hnot
    · simp [litK13, litK16, litK11]
    · simp [litK13, litK16, litK11]
  · rcases fin3_cases i with rfl | rfl | rfl
    · have hv := congrFun (congrArg TemplateState.lvar hst) 2
      simp [litK13, litK16, litK11] at hv
    · simp [procEnabled_def, litK13, litK11] at hen
    · simp [procEnabled_def, litK13, litK11] at hen

private lemma litPi3_ge16 {n : ℕ} (hn : 16 ≤ n) : litPi3 n = litK16 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 16 m]; rfl

private lemma litPi3_isLiteralSubroundRun : IsLiteralSubroundRun litErrAlg litPi3 := by
  refine ⟨rfl, fun k ↦ ?_⟩
  rcases k with _ | _ | _ | _ | k
  · dsimp only [litPi3]
    refine ⟨lit_sched_stutter (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp [litK1, litK0, litErrAlg])
      (fun _ _ ↦ rfl), litK1_snd_litK2, lit_rcv_no_enabled (fun i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;>
          simp [procEnabled_def, litK2, litK0, litErrAlg]),
      lit_comp_idle (fun _ ↦ rfl) fun i ↦ Or.inl (by
        rcases fin3_cases i with rfl | rfl | rfl <;> simp [litK2, litK0, litErrAlg])⟩
  · dsimp only [litPi3]
    refine ⟨lit_sched_stutter (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [litK5, litK2, litK0, litErrAlg])
      (fun _ _ ↦ rfl), litK5_snd_litK6, lit_rcv_no_enabled (fun i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;>
          simp [procEnabled_def, litK6, litK0, litErrAlg]),
      lit_comp_idle (fun _ ↦ rfl) fun i ↦ Or.inl (by
        rcases fin3_cases i with rfl | rfl | rfl <;> simp [litK6, litK0, litErrAlg])⟩
  · dsimp only [litPi3]
    refine ⟨lit_sched_stutter (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [litK9, litK6, litK0, litErrAlg])
      (fun _ _ ↦ rfl), lit_snd_no_enabled (fun i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;>
          simp [procEnabled_def, litK9, litK6, litK0, litErrAlg])
      (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl
                  · exact Or.inl (by simp [litK9, litK6])
                  · exact Or.inr (fun _ ↦ by simp [litK9, litK6])
                  · exact Or.inl (by simp [litK9, litK6])), litK9_rcv_litK11, ?_⟩
    refine lit_comp_idle (fun _ ↦ rfl) fun i ↦ ?_
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inr ⟨2, by simp [litK11, litErrAlg]⟩
    · exact Or.inl (by simp [litK11, litK6, litK0, litErrAlg])
    · exact Or.inl (by simp [litK11, litK6])
  · dsimp only [litPi3]
    refine ⟨lit_sched_stutter (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [litK13, litK11, litK6, litK0, litErrAlg])
      (fun _ _ ↦ rfl), lit_snd_no_enabled (fun i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;>
          simp [procEnabled_def, litK13, litK11, litK6, litK0, litErrAlg])
      (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl
                  · exact Or.inl (by simp [litK13, litK11])
                  · exact Or.inr (fun _ ↦ by simp [litK13, litK11, litK6])
                  · exact Or.inl (by simp [litK13, litK11, litK6])),
      lit_rcv_no_enabled (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [procEnabled_def, litK13, litK11, litK6, litK0, litErrAlg]), litK13_comp_litK16⟩
  · rw [litPi3_ge16 (by omega), litPi3_ge16 (by omega), litPi3_ge16 (by omega),
      litPi3_ge16 (by omega), litPi3_ge16 (by omega)]
    refine ⟨lit_sched_stutter (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [litK16, litK11, litK6, litK0, litErrAlg]) (fun _ _ ↦ rfl), ?_, ?_, ?_⟩
    · refine lit_snd_no_enabled (fun i h ↦ by simp [procEnabled_def, litK16] at h) fun i ↦ ?_
      rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl (by simp [litK16, litK11])
      · exact Or.inr (fun _ ↦ by simp [litK16, litK11, litK6])
      · exact Or.inl (by simp [litK16, litK11, litK6])
    · exact lit_rcv_no_enabled (fun i h ↦ by simp [procEnabled_def, litK16] at h)
    · refine lit_comp_idle (fun _ ↦ rfl) fun i ↦ ?_
      rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inr ⟨2, by simp [litK16, litErrAlg]⟩
      · exact Or.inl (by simp [litK16, litK11, litK6, litK0, litErrAlg])
      · exact Or.inl (by simp [litK16, litK11, litK6])

/-- Erratum witness showing that literal biconditional sub-round semantics (`models.tex` §3.2)
fails admissible-execution index projection (`lem:IDProjPath`): there is a well-formed
algorithm and an asynchronous literal sub-round run in `𝒢_3` whose `{0, 1}`-projection has no
stuttering-equivalent literal sub-round run in `𝒢_2`. -/
theorem exists_admissible_literal_proj_fails :
    ∃ (A : SymPointToPointAlg (Fin 4) Bool (Fin 3))
      (π3 : ℕ → UntimedConfig (Fin 4) Bool (Fin 3) 3),
      IsWellFormedLoc A ∧ IsLiteralSubroundRun A π3 ∧
        (∀ k i j, (π3 (4 * k + 1)).active i = true →
          (π3 (4 * k + 1)).active j = true → i = j) ∧
        ¬ ∃ π2', StutterEquiv (fun t ↦ globalProjTwo (by omega) (π3 t)) π2' ∧
          IsLiteralSubroundRun A π2' := by
  let π2 := fun t ↦ globalProjTwo (by omega : 2 ≤ 3) (litPi3 t)
  refine ⟨litErrAlg, litPi3, litErrAlg_wellFormed, litPi3_isLiteralSubroundRun, ?_, ?_⟩
  · intro k i j hi hj
    rcases k with _ | _ | _ | _ | k
    · simp only [litPi3, litK1, decide_eq_true_eq] at hi hj; exact hi.trans hj.symm
    · simp only [litPi3, litK5, decide_eq_true_eq] at hi hj; exact hi.trans hj.symm
    · simp only [litPi3, litK9, decide_eq_true_eq] at hi hj; exact hi.trans hj.symm
    · simp only [litPi3, litK13, decide_eq_true_eq] at hi hj; exact hi.trans hj.symm
    · rw [litPi3_ge16 (by omega)] at hi; simp [litK16] at hi
  · rintro ⟨π2', hse, _, hrun'⟩
    rw [stutterEquiv_iff_partition] at hse
    obtain ⟨idx, idx', hidx, hidx', hb⟩ := hse
    obtain ⟨l, hl1, hl2⟩ := hidx.exists_block 15
    have h15_16 : π2 15 ≠ π2 16 := by
      intro heq
      have hact := congrFun (congrArg GlobalConfig.active heq) 0
      simp [π2, litPi3, litK13, litK16] at hact
    have hidx_le : idx (l + 1) ≤ 16 := by
      by_contra hgt
      have h1 := hb l 15 hl1 hl2 (idx' l) le_rfl (hidx'.lt_succ l)
      have h2 := hb l 16 (by omega) (Nat.lt_of_not_ge hgt) (idx' l) le_rfl (hidx'.lt_succ l)
      exact h15_16 (h1.trans h2.symm)
    have hidx_eq : idx (l + 1) = 16 := by omega
    have hlt' : idx' l < idx' (l + 1) := hidx'.lt_succ l
    let m := idx' (l + 1) - 1
    have hm_succ : m + 1 = idx' (l + 1) := by omega
    have hpm : π2' m = π2 15 := (hb l 15 hl1 hl2 m (by omega) (by omega)).symm
    have hpm1 : π2' (m + 1) = π2 16 := by
      rw [hm_succ]
      exact (hb (l + 1) 16 (by omega) (by rw [← hidx_eq]; exact hidx.lt_succ (l + 1))
        (idx' (l + 1)) le_rfl (hidx'.lt_succ (l + 1))).symm
    obtain ⟨hsched, hsnd, hrcv, hcomp⟩ := hrun' (m / 4)
    rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with hr | hr | hr | hr
    · have hm_eq : m = 4 * (m / 4) := by omega
      rw [← hm_eq] at hsched
      have hact0 := hsched.1 0
      rw [hpm] at hact0; simp [π2, litPi3, litK13] at hact0
    · have hm_eq : m = 4 * (m / 4) + 1 := by omega
      have hm1_eq : m + 1 = 4 * (m / 4) + 2 := by omega
      rw [← hm_eq, ← hm1_eq] at hsnd
      have hnot : ¬ ProcEnabled (π2' m) 0 litErrAlg.locSnd := by
        rw [hpm, procEnabled_def]; simp [π2, litPi3, litK13, litK11, litErrAlg]
      have hact0 := ((hsnd.1 0).mp hnot).2.1
      rw [hpm, hpm1] at hact0; simp [π2, litPi3, litK13, litK16] at hact0
    · have hm_eq : m = 4 * (m / 4) + 2 := by omega
      have hm1_eq : m + 1 = 4 * (m / 4) + 3 := by omega
      rw [← hm_eq, ← hm1_eq] at hrcv
      have hnot : ¬ ProcEnabled (π2' m) 0 litErrAlg.locRcv := by
        rw [hpm, procEnabled_def]; simp [π2, litPi3, litK13, litK11, litErrAlg]
      have hact0 := ((hrcv.1 0).mp hnot).2.1
      rw [hpm, hpm1] at hact0; simp [π2, litPi3, litK13, litK16] at hact0
    · have hm_eq : m = 4 * (m / 4) + 3 := by omega
      have hm1_eq : m + 1 = 4 * (m / 4) + 4 := by omega
      rw [← hm_eq, ← hm1_eq] at hcomp
      have hen : ProcEnabled (π2' m) 0 litErrAlg.locComp := by
        rw [hpm, procEnabled_def]; simp [π2, litPi3, litK13, litK11, litErrAlg]
      have hst : TemplateStep litErrAlg ((π2' m).lstate 0) .stutter ((π2' (m + 1)).lstate 0) := by
        rw [hpm, hpm1, templateStep_stutter_iff]
        ext k
        · simp [π2, litPi3, litK13, litK16, litK11]
        · rcases k with ⟨_ | _ | _, hk⟩
          · simp [π2, litPi3, litK13, litK16, litK11]
          · simp [π2, litPi3, litK13, litK16, litK11]
          · omega
        · rcases k with ⟨_ | _ | _, hk⟩
          · simp [π2, litPi3, litK13, litK16, litK11]
          · simp [π2, litPi3, litK13, litK16, litK11]
          · omega
      exact ((hcomp.2.1 0).mpr hst) hen

end AdmissibleLiteralErrata

end Papers.arxiv_2112_08826
