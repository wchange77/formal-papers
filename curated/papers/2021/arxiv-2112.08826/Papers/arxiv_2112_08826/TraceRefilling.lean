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
public import Papers.arxiv_2112_08826.TraceEquivalence

import Mathlib.Data.Nat.Find

/-!
# Trace Refilling, Partial Synchrony Preservation, and Trace Equivalence

This module formalizes, proved under standard Lean axioms, configuration and transition refilling
(`K → N` with extra processes crashed from the start), preservation of `(PS1)` and `(PS2)`,
admissible-execution lifting across all timing regimes, and trace equivalence between `𝒢_1`/`𝒢_2`
and `𝒢_N` for arbitrary symmetric point-to-point algorithms (`arXiv:2112.08826v1`).

## Main declarations

- **Configuration and transition refilling**: `refillTemp`, `refillTempTwo`, `refillTempOne`,
  `refillGlobalWith`, `refillGlobal`, `refillGlobalTwo`, `refillGlobalOne`,
  `exists_refilledConf_two`, `exists_refilledConf_one`, `exists_refilledTrans_untimed_two`,
  `exists_refilledTrans_untimed_one`, `exists_refilledTrans_timed_two`,
  `exists_refilledTrans_timed_one`.
- **Admissible path refilling and `(PS1)`/`(PS2)` preservation**:
  `exists_refilled_isAdmissibleU_two`, `exists_refilled_isAdmissibleU_one`,
  `exists_refilled_isAdmissibleSync_two`, `exists_refilled_isAdmissibleSync_one`,
  `exists_refilled_isAdmissibleAsync_two`, `exists_refilled_isAdmissibleAsync_one`,
  `exists_refilled_isAdmissibleTimed_two`, `exists_refilled_isAdmissibleTimed_one`,
  `exists_refilled_isAdmissiblePartialSync_two`, `exists_refilled_isAdmissiblePartialSync_one`.
- **Trace equivalence**: `TraceEquiv`, `TwoIndexObs`, `OneIndexObs`, `TraceEquiv.satisfies_iff`,
  `traceEquiv_of_proj_refill`, `traceEquivTwo_isAdmissibleU`, `traceEquivTwo_isAdmissibleSync`,
  `traceEquivTwo_isAdmissibleAsync`, `traceEquivTwo_isAdmissibleTimed`,
  `traceEquivTwo_isAdmissiblePartialSync`, `traceEquivOne_isAdmissibleU`,
  `traceEquivOne_isAdmissibleSync`, `traceEquivOne_isAdmissibleAsync`,
  `traceEquivOne_isAdmissibleTimed`, `traceEquivOne_isAdmissiblePartialSync`.

## Source correspondence

- `netys20/cutoffswithtranspositions.tex` & `netys20/netys20-appendix.tex`:
  `\label{prop:IDRefilledConf}`, `\label{lem:TraceEquivOne}`.
- `netys20/forte21-cutoff.tex`: `\label{lem:ps2}`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2112_08826

section
variable {Loc Msg BufElem D : Type*} {K : ℕ}
local notation "GC" => GlobalConfig Loc Msg BufElem D
local notation "UC" => UntimedConfig Loc Msg D
local notation "TC" => TimedConfig Loc Msg D

/-! ### Configuration refilling (`prop:IDRefilledConf`) -/
section ConfigurationRefilling
variable (A : SymPointToPointAlg Loc Msg D) {N : ℕ}
private def projLe (hKN : K ≤ N) (κ : GC N) : GC K := let c := Fin.castLE hKN
  ⟨fun i ↦ ⟨(κ.lstate (c i)).pc, fun j ↦ (κ.lstate (c i)).rcvd (c j), fun j ↦
    (κ.lstate (c i)).lvar (c j)⟩, fun s r ↦ κ.buf (c s) (c r), fun i ↦ κ.active (c i)⟩
private lemma projLe_two (hN : 2 ≤ N) (κ : GC N) : projLe hN κ = globalProjTwo hN κ := by
  apply GlobalConfig.ext <;> funext <;> first | (ext j <;> simp [projLe]) | simp [projLe]
private lemma projLe_one (hN : 1 ≤ N) (κ : GC N) : projLe hN κ = globalProjOne hN κ := by
  have hz (x : Fin 1) : x = 0 := Subsingleton.elim x 0
  apply GlobalConfig.ext <;> funext <;> first
    | (ext j <;> simp [projLe, hz] <;> rfl) | (simp [projLe, hz]; rfl)
/-- Lift a `K`-process template state to `N` processes (`K ≤ N`). -/
def refillTemp (_hKN : K ≤ N) (ρ : TemplateState Loc Msg D K) (extraD : D) :
    TemplateState Loc Msg D N := ⟨ρ.pc, fun j ↦ if hj : j.val < K then ρ.rcvd ⟨j.val, hj⟩
  else ∅, fun j ↦ if hj : j.val < K then ρ.lvar ⟨j.val, hj⟩ else extraD⟩
/-- Lift a 2-process template state to `N` processes (`2 ≤ N`). -/
def refillTempTwo (hN : 2 ≤ N) (ρ : TemplateState Loc Msg D 2) (extraD : D) :
    TemplateState Loc Msg D N := refillTemp hN ρ extraD
/-- Lift a 1-process template state to `N` processes (`1 ≤ N`). -/
def refillTempOne (hN : 1 ≤ N) (ρ : TemplateState Loc Msg D 1) (extraD : D) :
    TemplateState Loc Msg D N := refillTemp hN ρ extraD
/-- Parameterized `K`-to-`N` global configuration refilling helper. -/
def refillGlobalWith (hKN : K ≤ N) (κ : GlobalConfig Loc Msg BufElem D K) (extraPC : Loc)
    (extraD : Fin K → D) (outBuf : Fin K → Set BufElem) : GlobalConfig Loc Msg BufElem D N :=
  ⟨fun i ↦ if hi : i.val < K then refillTemp hKN (κ.lstate ⟨i.val, hi⟩) (extraD ⟨i.val, hi⟩)
    else ⟨extraPC, fun _ ↦ ∅, fun _ ↦ A.datumInit⟩, fun s r ↦ if hs : s.val < K then
    (if hr : r.val < K then κ.buf ⟨s.val, hs⟩ ⟨r.val, hr⟩ else outBuf ⟨s.val, hs⟩) else ∅,
   fun i ↦ if hi : i.val < K then κ.active ⟨i.val, hi⟩ else false⟩
/-- Lift a `K`-process global config to `N` processes (`K ≤ N`), setting `≥ K` crashed. -/
def refillGlobal (hKN : K ≤ N) (κ : GlobalConfig Loc Msg BufElem D K) (extraD : D) :
    GlobalConfig Loc Msg BufElem D N :=
  refillGlobalWith A hKN κ A.locCrash (fun _ ↦ extraD) (fun _ ↦ ∅)
/-- Lift a 2-process global config to `N` processes (`2 ≤ N`), setting `≥ 2` crashed. -/
def refillGlobalTwo (hN : 2 ≤ N) (κ₂ : GlobalConfig Loc Msg BufElem D 2) (extraD : D) :
    GlobalConfig Loc Msg BufElem D N := refillGlobal A hN κ₂ extraD
/-- Lift a 1-process global config to `N` processes (`1 ≤ N`), setting `≥ 1` crashed. -/
def refillGlobalOne (hN : 1 ≤ N) (κ₁ : GlobalConfig Loc Msg BufElem D 1) (extraD : D) :
    GlobalConfig Loc Msg BufElem D N := refillGlobal A hN κ₁ extraD
/-- Projecting `refillTempTwo` onto `2` processes recovers the original template state. -/
@[simp] theorem tempProjTwo_refillTempTwo (hN : 2 ≤ N) (ρ : TemplateState Loc Msg D 2)
    (extraD : D) : tempProjTwo hN (refillTempTwo hN ρ extraD) = ρ := by
  ext j <;> simp [refillTempTwo, refillTemp]
/-- Projecting `refillTempOne` onto `1` process recovers the original template state. -/
@[simp] theorem tempProjOne_refillTempOne (hN : 1 ≤ N) (ρ : TemplateState Loc Msg D 1)
    (extraD : D) : tempProjOne hN (refillTempOne hN ρ extraD) = ρ := by
  ext j <;> first | rfl | (rw [Subsingleton.elim j 0]; simp [refillTempOne, refillTemp])
private lemma projLe_refill (hKN : K ≤ N) (κ : GC K) (p d o) :
    projLe hKN (refillGlobalWith A hKN κ p d o) = κ := by
  apply GlobalConfig.ext <;> funext <;> first
    | (ext j <;> simp [projLe, refillGlobalWith, refillTemp]) | simp [projLe, refillGlobalWith]
/-- Projecting `refillGlobalTwo` onto `2` processes recovers the original global config. -/
@[simp] theorem globalProjTwo_refillGlobalTwo (hN : 2 ≤ N) (κ₂ : GlobalConfig Loc Msg BufElem D 2)
    (extraD : D) : globalProjTwo hN (refillGlobalTwo A hN κ₂ extraD) = κ₂ :=
  (projLe_two hN _).symm.trans (projLe_refill A hN κ₂ A.locCrash (fun _ ↦ extraD) (fun _ ↦ ∅))
/-- Projecting `refillGlobalOne` onto `1` process recovers the original global config. -/
@[simp] theorem globalProjOne_refillGlobalOne (hN : 1 ≤ N) (κ₁ : GlobalConfig Loc Msg BufElem D 1)
    (extraD : D) : globalProjOne hN (refillGlobalOne A hN κ₁ extraD) = κ₁ :=
  (projLe_one hN _).symm.trans (projLe_refill A hN κ₁ A.locCrash (fun _ ↦ extraD) (fun _ ↦ ∅))
private theorem refillConf (hKN : K ≤ N) (κ : GC K) : ∃ κN : GC N, projLe hKN κN = κ ∧
    (∀ i : Fin N, K ≤ i.val → (κN.lstate i).pc = A.locCrash ∧ κN.active i = false ∧
    ∀ j, (κN.lstate i).rcvd j = ∅) ∧ (∀ i j : Fin N, i.val < K → K ≤ j.val →
    (κN.lstate i).rcvd j = ∅) ∧ (∀ s r : Fin N, K ≤ s.val ∨ K ≤ r.val → κN.buf s r = ∅) :=
  ⟨refillGlobal A hKN κ A.datumInit, projLe_refill .., fun i hi ↦ by simp [refillGlobal,
    refillGlobalWith, not_lt.mpr hi], fun _ j hi hj ↦ by simp [refillGlobal, refillGlobalWith,
    refillTemp, hi, not_lt.mpr hj], fun _ _ _ ↦ by
    dsimp only [refillGlobal, refillGlobalWith]; split_ifs <;> first | omega | rfl⟩
/-- Proposition (`prop:IDRefilledConf`), 2-to-`N` case. -/
theorem exists_refilledConf_two (hN : 2 ≤ N) (κ₂ : GlobalConfig Loc Msg BufElem D 2) :
    ∃ κN : GlobalConfig Loc Msg BufElem D N, globalProjTwo hN κN = κ₂ ∧ (∀ i : Fin N, 2 ≤ i.val →
      (κN.lstate i).pc = A.locCrash ∧ κN.active i = false ∧ ∀ j : Fin N, (κN.lstate i).rcvd j = ∅)
      ∧ (∀ i j : Fin N, i.val < 2 → 2 ≤ j.val → (κN.lstate i).rcvd j = ∅) ∧
      (∀ s r : Fin N, 2 ≤ s.val ∨ 2 ≤ r.val → κN.buf s r = ∅) := by
  simpa [projLe_two hN] using refillConf A hN κ₂
/-- Proposition (`prop:IDRefilledConf`), 1-to-`N` case. -/
theorem exists_refilledConf_one (hN : 1 ≤ N) (κ₁ : GlobalConfig Loc Msg BufElem D 1) :
    ∃ κN : GlobalConfig Loc Msg BufElem D N, globalProjOne hN κN = κ₁ ∧ (∀ i : Fin N, 1 ≤ i.val →
      (κN.lstate i).pc = A.locCrash ∧ κN.active i = false ∧ ∀ j : Fin N, (κN.lstate i).rcvd j = ∅)
      ∧ (∀ i j : Fin N, i.val < 1 → 1 ≤ j.val → (κN.lstate i).rcvd j = ∅) ∧
      (∀ s r : Fin N, 1 ≤ s.val ∨ 1 ≤ r.val → κN.buf s r = ∅) := by
  simpa [projLe_one hN] using refillConf A hN κ₁
end ConfigurationRefilling

/-! ### Single internal transition refilling (`prop:IDRefilledTrans`) -/
section TransitionRefilling
private def GenStep (stepB : Set BufElem → Set BufElem) (mkE : Msg → BufElem)
    (detag : Set BufElem → Set Msg) (A : SymPointToPointAlg Loc Msg D) (κ : GC K)
    (tag : SubroundTag) (κ' : GC K) : Prop := match tag with
  | .sched => (∀ i, κ.active i = false) ∧ (∀ i, TemplateStep A (κ.lstate i) .stutter (κ'.lstate i)
      ∨ TemplateStep A (κ.lstate i) .crash (κ'.lstate i)) ∧ (∀ i, (κ'.lstate i).pc = A.locCrash
      → κ'.active i = false) ∧ (∀ s r, (κ'.lstate r).pc ≠ A.locCrash → κ'.buf s r =
      stepB (κ.buf s r)) ∧ (∀ r, (κ'.lstate r).pc = A.locCrash → ∀ s, κ'.buf s r = ∅)
  | .snd => (∀ i, ¬ ProcEnabled κ i A.locSnd → FrozenS A κ κ' i) ∧ (∀ i, ProcEnabled κ i A.locSnd
      → (∃ m, (∀ r, mkE m ∉ κ.buf i r) ∧ (∀ r, κ'.buf i r = {mkE m} ∪ κ.buf i r) ∧
      TemplateStep A (κ.lstate i) (.csnd m) (κ'.lstate i)) ∧ κ'.active i = false)
  | .rcv => (∀ i, ¬ ProcEnabled κ i A.locRcv → FrozenR A κ κ' i) ∧ (∀ i, ProcEnabled κ i A.locRcv
      → (∃ S : Fin K → Set BufElem, (∀ s, S s ∩ κ'.buf s i = ∅) ∧ (∀ s, κ'.buf s i ∪ S s =
      κ.buf s i) ∧ TemplateStep A (κ.lstate i) (.crcv fun s ↦ detag (S s)) (κ'.lstate i))
      ∧ κ'.active i = false)
  | .comp => CompStep A κ κ'
private lemma untimed_iff_gen {A} {κ κ' : UC K} {tag} : UntimedInternalStep A κ tag κ' ↔
    GenStep id id id A κ tag κ' := by cases tag <;> [exact ⟨fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c,
  fun s r h ↦ (d s r h).symm, e⟩, fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, fun s r h ↦ (d s r h).symm,
  e⟩⟩; rfl; rfl; rfl]
private lemma timed_iff_gen {A} {κ κ' : TC K} {tag} : TimedInternalStep A κ tag κ' ↔
    GenStep incBufAges (fun m ↦ (m, 0)) detagMsgs A κ tag κ' := by cases tag <;> rfl
private abbrev NextD (A : SymPointToPointAlg Loc Msg D) {K : ℕ} (κ : GC K) (L : Set Loc)
    (d₀ d₁ : Fin K → D) : Prop := ∀ i, (¬ ProcEnabled κ i L → d₁ i = d₀ i) ∧
  (ProcEnabled κ i L → d₁ i = A.nextVal (κ.lstate i).pc ∅ (d₀ i))
section
variable {A : SymPointToPointAlg Loc Msg D} {N : ℕ}
local notation "RGW" => refillGlobalWith A
private lemma en_refill_iff {hKN : K ≤ N} {κ : GC K} {p d o i L} (hi : i.val < K) :
    ProcEnabled (RGW hKN κ p d o) i L ↔ ProcEnabled κ ⟨i.val, hi⟩ L := by
  simp [procEnabled_def, refillGlobalWith, refillTemp, hi]
private lemma en_refill_lt {hKN : K ≤ N} {κ : GC K} {p d o i L}
    (hi : ProcEnabled (RGW hKN κ p d o) i L) : i.val < K :=
  by_contra fun h ↦ absurd ((procEnabled_def ..).mp hi).1 (by simp [refillGlobalWith, h])
private lemma rg_frozen {hKN : K ≤ N} {κ₀ κ₁ : GC K} {L p d₀ d₁ o₀} (o₁ : Fin K → Set BufElem)
    {i : Fin N} (hi : ¬ ProcEnabled (RGW hKN κ₀ p d₀ o₀) i L) (hD : NextD A κ₀ L d₀ d₁)
    (hs : ∀ h : i.val < K, ¬ ProcEnabled κ₀ ⟨i.val, h⟩ L → TemplateStep A (κ₀.lstate ⟨i.val, h⟩)
      .stutter (κ₁.lstate ⟨i.val, h⟩) ∧ κ₀.active ⟨i.val, h⟩ = κ₁.active ⟨i.val, h⟩) :
    TemplateStep A ((RGW hKN κ₀ p d₀ o₀).lstate i) .stutter ((RGW hKN κ₁ p d₁ o₁).lstate i) ∧
    (RGW hKN κ₀ p d₀ o₀).active i = (RGW hKN κ₁ p d₁ o₁).active i :=
  if h : i.val < K then let hk := (en_refill_iff h).not.1 hi; ⟨by simp [refillGlobalWith, h,
    (templateStep_stutter_iff ..).mp (hs h hk).1, (hD _).1 hk], by simp [refillGlobalWith, h,
      (hs h hk).2]⟩ else by simp [refillGlobalWith, h]
private lemma refillTemp_step (hKN : K ≤ N) {ρ₀ ρ₁ : TemplateState Loc Msg D K} {d₀ d₁ : D}
    (hd : d₁ = A.nextVal ρ₀.pc ∅ d₀) : (∀ m, TemplateStep A ρ₀ (.csnd m) ρ₁ → TemplateStep A
      (refillTemp hKN ρ₀ d₀) (.csnd m) (refillTemp hKN ρ₁ d₁)) ∧ (∀ S, TemplateStep A ρ₀ (.crcv S)
      ρ₁ → TemplateStep A (refillTemp hKN ρ₀ d₀) (.crcv fun j ↦ if hj : j.val < K then
      S ⟨j.val, hj⟩ else ∅) (refillTemp hKN ρ₁ d₁)) ∧ (TemplateStep A ρ₀ .comp ρ₁ →
      TemplateStep A (refillTemp hKN ρ₀ d₀) .comp (refillTemp hKN ρ₁ d₁)) := by
  refine ⟨fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ ↦ ?_, fun _ ↦ ?_⟩, fun _ h ↦ ⟨h.1, h.2.1,
    h.2.2.1, fun _ ↦ ?_, fun _ ↦ ?_⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ ↦ ?_, fun _ ↦ ?_⟩⟩ <;>
    (dsimp [refillTemp]; split_ifs <;> first | simp [h.2.2.2.1] | simp [h.2.2.2.2, hd])
private lemma refill_sched {hKN : K ≤ N} {κ₀ κ₁ : GC K} {stepB mkE detag} (h0 : stepB ∅ = ∅)
    (hs : GenStep stepB mkE detag A κ₀ .sched κ₁) {p₀ p₁ : Loc} (hpc : p₀ = p₁ ∨ (p₀ ≠ A.locCrash
    ∧ p₁ = A.locCrash)) {d o₀ o₁} (hb : ∀ s, (p₁ = A.locCrash → o₁ s = ∅) ∧ (p₁ ≠ A.locCrash →
    o₁ s = stepB (o₀ s))) : GenStep stepB mkE detag A (RGW hKN κ₀ p₀ d o₀) .sched (RGW hKN κ₁ p₁ d
    o₁) := by
  refine ⟨fun i ↦ by by_cases hi : i.val < K <;> simp [refillGlobalWith, hs.1], fun i ↦ ?_,
    fun _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ h _ ↦ ?_⟩
  · by_cases hi : i.val < K <;> simp only [refillGlobalWith, hi, ↓reduceDIte]
    · rcases hs.2.1 ⟨i.val, hi⟩ with hst | hc
      · exact .inl (by simp [(templateStep_stutter_iff ..).mp hst])
      · exact .inr ⟨hc.1, hc.2.1, fun _ ↦ by dsimp [refillTemp]; split_ifs <;> simp [hc.2.2]⟩
    · rcases hpc with rfl | ⟨hne, rfl⟩; exacts [.inl rfl, .inr ⟨hne, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩]
  all_goals dsimp only [refillGlobalWith] at *; split_ifs at *
  exacts [hs.2.2.1 _ ‹_›, rfl, hs.2.2.2.1 _ _ ‹_›, (hb _).2 ‹_›, h0.symm, h0.symm,
    hs.2.2.2.2 _ ‹_› _, (hb _).1 ‹_›, rfl, rfl]
private lemma refill_snd {hKN : K ≤ N} {κ₀ κ₁ : GC K} {stepB mkE detag} (hsnd : GenStep stepB mkE
    detag A κ₀ .snd κ₁) {p d₀ d₁ o₁} (hD : NextD A κ₀ A.locSnd d₀ d₁) (ho : ∀ i, (¬ ProcEnabled
    κ₀ i A.locSnd → o₁ i = ∅) ∧ (ProcEnabled κ₀ i A.locSnd → o₁ i = mkE '' A.genMsg (κ₀.lstate
    i).pc)) : GenStep stepB mkE detag A (RGW hKN κ₀ p d₀ fun _ ↦ ∅) .snd (RGW hKN κ₁ p d₁ o₁) :=
  ⟨fun i hi ↦ let hs := rg_frozen o₁ hi hD fun _ hk ↦ ⟨(hsnd.1 _ hk).1, (hsnd.1 _ hk).2.1⟩
    ⟨hs.1, hs.2, fun _ ↦ by dsimp only [refillGlobalWith]; split_ifs <;>
      [exact (hsnd.1 _ ((en_refill_iff ‹_›).not.mp hi)).2.2 _;
       exact ((ho _).1 ((en_refill_iff ‹_›).not.mp hi)).symm; rfl]⟩, fun i hi ↦ by
    have hik := en_refill_lt hi; have hk' := (en_refill_iff hik).mp hi
    obtain ⟨⟨m, h1, h2, h3⟩, ha⟩ := hsnd.2 ⟨i.val, hik⟩ hk'; simp only [refillGlobalWith, hik,
      ↓reduceDIte]; refine ⟨⟨m, fun _ ↦ by split_ifs <;> [exact h1 _; simp], fun _ ↦ by
        split_ifs <;> [exact h2 _; simp [(ho _).2 hk', ← h3.2.2.1]],
      (refillTemp_step hKN ((hD _).2 hk')).1 m h3⟩, by simp [ha]⟩⟩
private lemma refill_rcv {hKN : K ≤ N} {κ₀ κ₁ : GC K} {stepB mkE detag} (hdet0 : detag ∅ = ∅)
    (hrcv : GenStep stepB mkE detag A κ₀ .rcv κ₁) {p d₀ d₁ o} (hD : NextD A κ₀ A.locRcv d₀ d₁) :
    GenStep stepB mkE detag A (RGW hKN κ₀ p d₀ o) .rcv (RGW hKN κ₁ p d₁ o) := ⟨fun i hi ↦
  let hs := rg_frozen o hi hD fun _ hk ↦ ⟨(hrcv.1 _ hk).1, (hrcv.1 _ hk).2.1⟩
  ⟨hs.1, hs.2, fun _ ↦ by dsimp only [refillGlobalWith]; split_ifs <;>
    [exact (hrcv.1 _ ((en_refill_iff ‹_›).not.mp hi)).2.2 _; rfl; rfl]⟩, fun i hi ↦ by
  have hik := en_refill_lt hi; have hk' := (en_refill_iff hik).mp hi
  rcases hrcv.2 ⟨i.val, hik⟩ hk' with ⟨⟨S, h1, h2, h3⟩, ha⟩; simp only [refillGlobalWith, hik,
    ↓reduceDIte]; let S' : Fin N → Set BufElem := fun s ↦ if hs : s.val < K then S ⟨s.val, hs⟩
    else ∅; have hdet : (fun s ↦ detag (S' s)) = fun s ↦ if hs : s.val < K then detag (S ⟨s.val,
    hs⟩) else ∅ := funext fun s ↦ by dsimp only [S']; split_ifs <;> [rfl; exact hdet0]
  refine ⟨⟨S', fun _ ↦ by dsimp only [S']; split_ifs <;> [exact h1 _; simp], fun _ ↦ by
    dsimp only [S']; split_ifs <;> [exact h2 _; simp], by
    rw [hdet]; exact (refillTemp_step hKN ((hD _).2 hk')).2.1 _ h3⟩, by simp [ha]⟩⟩
private lemma refill_comp {hKN : K ≤ N} {κ₀ κ₁ : GC K} (h : CompStep A κ₀ κ₁) {p d₀ d₁ o}
    (hD : NextD A κ₀ A.locComp d₀ d₁) : CompStep A (RGW hKN κ₀ p d₀ o) (RGW hKN κ₁ p d₁ o) :=
  ⟨fun i hi ↦ by
    have hik := en_refill_lt hi; have hk' := (en_refill_iff hik).mp hi
    rcases h.1 ⟨i.val, hik⟩ hk' with ⟨hc, ha⟩; simp only [refillGlobalWith, hik, ↓reduceDIte]
    exact ⟨(refillTemp_step hKN ((hD _).2 hk')).2.2 hc, ha⟩,
   fun i hi ↦ let hs := rg_frozen o hi hD fun _ hk ↦ ⟨(h.2.1 _ hk).1, (h.2.1 _ hk).2.symm⟩
     ⟨hs.1, hs.2.symm⟩, fun _ _ ↦ by
       simp only [refillGlobalWith]; split_ifs <;> [exact h.2.2 _ _; rfl; rfl]⟩
private theorem refillTrans (hKN : K ≤ N) {stepB} (hstep0 : stepB ∅ = ∅) (mkE : Msg → BufElem)
    (detag) (hdetag0 : detag ∅ = ∅) {κ₀ κ₁ : GC K} {tag} (hstep : GenStep stepB mkE detag A κ₀
    tag κ₁) : ∃ κ₀' κ₁' : GC N, projLe hKN κ₀' = κ₀ ∧ projLe hKN κ₁' = κ₁ ∧ GenStep stepB mkE
    detag A κ₀' tag κ₁' := by classical
  let nextD L i : D := if ProcEnabled κ₀ i L then A.nextVal (κ₀.lstate i).pc ∅ A.datumInit else
    A.datumInit
  have hD L : NextD A κ₀ L (fun _ ↦ A.datumInit) (nextD L) :=
    fun _ ↦ ⟨fun h ↦ by simp [nextD, h], fun h ↦ by simp [nextD, h]⟩
  have go {d o} (h : GenStep stepB mkE detag A (refillGlobal A hKN κ₀ A.datumInit) tag
      (RGW hKN κ₁ A.locCrash d o)) : ∃ κ₀' κ₁' : GC N, projLe hKN κ₀' = κ₀ ∧
      projLe hKN κ₁' = κ₁ ∧ GenStep stepB mkE detag A κ₀' tag κ₁' :=
    ⟨_, _, projLe_refill .., projLe_refill .., h⟩
  cases tag with
  | sched => exact go (refill_sched hstep0 hstep (.inl rfl) fun _ ↦ ⟨fun _ ↦ rfl, absurd rfl⟩)
  | snd => exact go (refill_snd hstep (hD _) (o₁ := fun s ↦ if ProcEnabled κ₀ s A.locSnd then
      mkE '' A.genMsg (κ₀.lstate s).pc else ∅) fun _ ↦ ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩)
  | rcv => exact go (refill_rcv hdetag0 hstep (hD _))
  | comp => exact go (refill_comp hstep (hD _))
end
section
variable (A : SymPointToPointAlg Loc Msg D) {N : ℕ}
/-- Proposition (`prop:IDRefilledTrans`), untimed 2-to-`N` case. -/
theorem exists_refilledTrans_untimed_two (hN : 2 ≤ N) {κ₀ κ₁} {tag : SubroundTag}
    (h : UntimedInternalStep A κ₀ tag κ₁) : ∃ κ₀N κ₁N, globalProjTwo hN κ₀N = κ₀ ∧
      globalProjTwo hN κ₁N = κ₁ ∧ UntimedInternalStep A κ₀N tag κ₁N := by
  simpa [projLe_two hN, untimed_iff_gen] using refillTrans hN (stepB := id) rfl id id rfl
    (untimed_iff_gen.mp h)
/-- Proposition (`prop:IDRefilledTrans`), untimed 1-to-`N` case. -/
theorem exists_refilledTrans_untimed_one (hN : 1 ≤ N) {κ₀ κ₁} {tag : SubroundTag}
    (h : UntimedInternalStep A κ₀ tag κ₁) : ∃ κ₀N κ₁N, globalProjOne hN κ₀N = κ₀ ∧
      globalProjOne hN κ₁N = κ₁ ∧ UntimedInternalStep A κ₀N tag κ₁N := by
  simpa [projLe_one hN, untimed_iff_gen] using refillTrans hN (stepB := id) rfl id id rfl
    (untimed_iff_gen.mp h)
/-- Proposition (`prop:IDRefilledTrans`), timed 2-to-`N` case. -/
theorem exists_refilledTrans_timed_two (hN : 2 ≤ N) {κ₀ κ₁} {tag : SubroundTag}
    (h : TimedInternalStep A κ₀ tag κ₁) : ∃ κ₀N κ₁N, globalProjTwo hN κ₀N = κ₀ ∧
      globalProjTwo hN κ₁N = κ₁ ∧ TimedInternalStep A κ₀N tag κ₁N := by
  simpa [projLe_two hN, timed_iff_gen] using refillTrans hN incBufAges_empty (fun m ↦ (m, 0))
    detagMsgs detagMsgs_empty (timed_iff_gen.mp h)
/-- Proposition (`prop:IDRefilledTrans`), timed 1-to-`N` case. -/
theorem exists_refilledTrans_timed_one (hN : 1 ≤ N) {κ₀ κ₁} {tag : SubroundTag}
    (h : TimedInternalStep A κ₀ tag κ₁) : ∃ κ₀N κ₁N, globalProjOne hN κ₀N = κ₀ ∧
      globalProjOne hN κ₁N = κ₁ ∧ TimedInternalStep A κ₀N tag κ₁N := by
  simpa [projLe_one hN, timed_iff_gen] using refillTrans hN incBufAges_empty (fun m ↦ (m, 0))
    detagMsgs detagMsgs_empty (timed_iff_gen.mp h)
end
end TransitionRefilling

/-! ### Sub-round run refilling and `(PS1)`/`(PS2)` preservation (`lem:ps2`) -/
section SubroundRunRefilling
private def IsGenRun (stepB : Set BufElem → Set BufElem) (mkE : Msg → BufElem)
    (detag : Set BufElem → Set Msg) (A : SymPointToPointAlg Loc Msg D) (π : ℕ → GC K) : Prop :=
  π 0 = globalInit A K ∧ ∀ k, GenStep stepB mkE detag A (π (4 * k)) .sched (π (4 * k + 1)) ∧
    GenStep stepB mkE detag A (π (4 * k + 1)) .snd (π (4 * k + 2)) ∧ GenStep stepB mkE detag A
    (π (4 * k + 2)) .rcv (π (4 * k + 3)) ∧ CompStep A (π (4 * k + 3)) (π (4 * k + 4))
private lemma untimedRun_iff_gen {A} {π : ℕ → UC K} : IsUntimedSubroundRun A π ↔
    IsGenRun id id id A π := ⟨fun ⟨h0, hs⟩ ↦ ⟨h0, fun k ↦ ⟨untimed_iff_gen.1 (hs k).1,
  (hs k).2⟩⟩, fun ⟨h0, hs⟩ ↦ ⟨h0, fun k ↦ ⟨untimed_iff_gen.2 (hs k).1, (hs k).2⟩⟩⟩
/-- Tracked local variables for `i < K` referencing extra processes `j ≥ K` along `π'`. -/
noncomputable def refillExtraVar (A : SymPointToPointAlg Loc Msg D) {K : ℕ}
    (π' : ℕ → GlobalConfig Loc Msg BufElem D K) : ℕ → Fin K → D
  | 0, _ => A.datumInit
  | t + 1, i => @ite _ ((t % 4 = 1 ∧ ProcEnabled (π' t) i A.locSnd) ∨ (t % 4 = 2 ∧ ProcEnabled
      (π' t) i A.locRcv) ∨ (t % 4 = 3 ∧ ProcEnabled (π' t) i A.locComp)) (Classical.propDecidable
      _) (A.nextVal ((π' t).lstate i).pc ∅ (refillExtraVar A π' t i)) (refillExtraVar A π' t i)
/-- Tracked outgoing buffers from `s < K` to extra processes `r ≥ K` along `π'`. -/
noncomputable def refillOutBuf (A : SymPointToPointAlg Loc Msg D) {K : ℕ}
    (mkElem : Msg → BufElem) (π' : ℕ → GlobalConfig Loc Msg BufElem D K) : ℕ → Fin K → Set BufElem
  | 0, _ => ∅
  | t + 1, s => if t % 4 = 0 then ∅ else @ite _ (t % 4 = 1 ∧ ProcEnabled (π' t) s A.locSnd)
      (Classical.propDecidable _) (mkElem '' A.genMsg ((π' t).lstate s).pc)
      (refillOutBuf A mkElem π' t s)
/-- Functional `K`-to-`N` refilled sub-round run, crashing `≥ K` at round `T_crash`. -/
noncomputable def refillRun (A : SymPointToPointAlg Loc Msg D) {N : ℕ} (hKN : K ≤ N)
    (mkElem : Msg → BufElem) (T_crash : ℕ := 0)
    (π' : ℕ → GlobalConfig Loc Msg BufElem D K) (t : ℕ) : GlobalConfig Loc Msg BufElem D N :=
  refillGlobalWith A hKN (π' t) (if 4 * T_crash < t then A.locCrash else A.locInit)
    (refillExtraVar A π' t) (refillOutBuf A mkElem π' t)
/-- Functional 2-to-`N` refilled sub-round run (`T_crash = 0` by default). -/
noncomputable def refillRunTwo (A : SymPointToPointAlg Loc Msg D) {N : ℕ} (hN : 2 ≤ N)
    (mkElem : Msg → BufElem) (T_crash : ℕ := 0) (π₂' : ℕ → GlobalConfig Loc Msg BufElem D 2) :
    ℕ → GlobalConfig Loc Msg BufElem D N := refillRun A hN mkElem T_crash π₂'
/-- Functional 1-to-`N` refilled sub-round run (`T_crash = 0` by default). -/
noncomputable def refillRunOne (A : SymPointToPointAlg Loc Msg D) {N : ℕ} (hN : 1 ≤ N)
    (mkElem : Msg → BufElem) (T_crash : ℕ := 0) (π₁' : ℕ → GlobalConfig Loc Msg BufElem D 1) :
    ℕ → GlobalConfig Loc Msg BufElem D N := refillRun A hN mkElem T_crash π₁'
/-- Projecting `refillRunTwo` onto `2` processes recovers `π₂'`. -/
@[simp] theorem globalProjTwo_refillRunTwo (A : SymPointToPointAlg Loc Msg D) {N : ℕ} (hN : 2 ≤ N)
    (mkElem : Msg → BufElem) (T_crash : ℕ) (π₂' : ℕ → GlobalConfig Loc Msg BufElem D 2) (t : ℕ) :
    globalProjTwo hN (refillRunTwo A hN mkElem T_crash π₂' t) = π₂' t :=
  (projLe_two hN _).symm.trans (projLe_refill ..)
/-- Projecting `refillRunOne` onto `1` process recovers `π₁'`. -/
@[simp] theorem globalProjOne_refillRunOne (A : SymPointToPointAlg Loc Msg D) {N : ℕ} (hN : 1 ≤ N)
    (mkElem : Msg → BufElem) (T_crash : ℕ) (π₁' : ℕ → GlobalConfig Loc Msg BufElem D 1) (t : ℕ) :
    globalProjOne hN (refillRunOne A hN mkElem T_crash π₁' t) = π₁' t :=
  (projLe_one hN _).symm.trans (projLe_refill ..)
section
variable {A : SymPointToPointAlg Loc Msg D} {N : ℕ}
local notation "EV" => refillExtraVar A
local notation "OB" => refillOutBuf A
private lemma refillRun_zero {hKN : K ≤ N} {mkE : Msg → BufElem} {T_crash : ℕ} {π' : ℕ → GC K}
    (h0 : π' 0 = globalInit A K) : refillRun A hKN mkE T_crash π' 0 = globalInit A N :=
  GlobalConfig.ext (funext fun i ↦ by by_cases hi : i.val < K <;> simp only [refillRun,
    refillGlobalWith, hi, ↓reduceDIte] <;> ext <;> simp [h0, refillTemp, refillExtraVar])
    (funext fun _ ↦ funext fun _ ↦ by simp [refillRun, refillGlobalWith, refillOutBuf, h0])
    (funext fun _ ↦ by simp [refillRun, refillGlobalWith, h0])
private lemma extraVar_sched {π' : ℕ → GC K} (k : ℕ) : EV π' (4 * k + 1) = EV π' (4 * k) :=
  funext fun _ ↦ by rw [refillExtraVar.eq_2]; simp
private lemma extraVar_mod {π' : ℕ → GC K} {t i L} (hm : (t % 4 = 1 ∧ L = A.locSnd) ∨ (t % 4 = 2
    ∧ L = A.locRcv) ∨ (t % 4 = 3 ∧ L = A.locComp)) : (¬ ProcEnabled (π' t) i L → EV π' (t + 1) i =
    EV π' t i) ∧ (ProcEnabled (π' t) i L → EV π' (t + 1) i = A.nextVal ((π' t).lstate i).pc ∅
    (EV π' t i)) := by rw [refillExtraVar.eq_2]; rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  <;> exact ⟨fun h ↦ by split_ifs <;> simp_all, fun h ↦ by split_ifs <;> simp_all⟩
private lemma outBuf_sched {mkE : Msg → BufElem} {π' : ℕ → GC K} (k : ℕ) :
    OB mkE π' (4 * k + 1) = fun _ ↦ ∅ := funext fun _ ↦ by rw [refillOutBuf.eq_2]; simp
private lemma outBuf_snd_eq {mkE : Msg → BufElem} {π' : ℕ → GC K} (k : ℕ) (s : Fin K) :
    (¬ ProcEnabled (π' (4 * k + 1)) s A.locSnd → OB mkE π' (4 * k + 2) s = ∅) ∧
    (ProcEnabled (π' (4 * k + 1)) s A.locSnd → OB mkE π' (4 * k + 2) s =
      mkE '' A.genMsg ((π' (4 * k + 1)).lstate s).pc) := by
  rw [refillOutBuf.eq_2]; split_ifs with _ h1; exacts [by omega, ⟨fun h ↦ absurd h1.2 h,
    fun _ ↦ rfl⟩, ⟨fun _ ↦ congrFun (outBuf_sched k) s, fun h ↦ absurd ⟨by omega, h⟩ h1⟩]
private lemma outBuf_rcv_comp {mkE : Msg → BufElem} {π' : ℕ → GC K} {t : ℕ}
    (ht : t % 4 = 2 ∨ t % 4 = 3) : OB mkE π' (t + 1) = OB mkE π' t :=
  funext fun s ↦ by rw [refillOutBuf.eq_2]; split_ifs <;> first | omega | rfl
private lemma outBuf_empty {mkE : Msg → BufElem} {π' : ℕ → GC K} (s : Fin K) {a b : ℕ}
    (hab : a ≤ b) (ha : OB mkE π' a s = ∅) (hact : ∀ t, a ≤ t → t < b → (π' t).active s = false) :
    OB mkE π' b s = ∅ := by
  induction b, hab using Nat.le_induction with
  | base => exact ha
  | succ t hle ih =>
    rw [refillOutBuf.eq_2]; split_ifs with _ h1; exacts [rfl,
      absurd h1.2 (by simp [procEnabled_def, hact t hle (Nat.lt_succ_self t)]),
      ih fun u h1 h2 ↦ hact u h1 (Nat.lt_succ_of_lt h2)]
private lemma genRun_refill (hKN : K ≤ N) {stepB} (hstep0 : stepB ∅ = ∅) (mkE : Msg → BufElem)
    (detag) (hdetag0 : detag ∅ = ∅) {T_crash : ℕ} {π' : ℕ → GC K} (hrun : IsGenRun stepB mkE detag
    A π') (hpre : ∀ t ≤ 4 * T_crash, π' t = globalInit A K) :
    IsGenRun stepB mkE detag A (refillRun A hKN mkE T_crash π') := by
  refine ⟨refillRun_zero hrun.1, fun k ↦ ?_⟩; rcases hrun.2 k with ⟨hsched, hsnd, hrcv, hcomp⟩
  have hpc {a : ℕ} (ha : a % 4 ≠ 0) : (if 4 * T_crash < a then A.locCrash else A.locInit) =
      if 4 * T_crash < a + 1 then A.locCrash else A.locInit := by split_ifs <;> first | rfl | omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [refillRun]
  · rw [extraVar_sched k]
    refine refill_sched hstep0 hsched (by by_cases hc : A.locInit = A.locCrash <;> split_ifs <;>
        first | exact .inl rfl | exact .inl hc | exact .inr ⟨hc, rfl⟩ | omega) fun s ↦ ⟨fun _ ↦
      congrFun (outBuf_sched k) s, fun hn ↦ by
        have : 4 * k ≤ 4 * T_crash := not_lt.mp fun h ↦ hn (by simp [Nat.lt_succ_of_lt h])
        rw [outBuf_sched, outBuf_empty s (Nat.zero_le _) rfl fun t _ ht ↦ by
          simp [hpre t (by omega)], hstep0]⟩
  · rw [← hpc (a := 4 * k + 1) (by omega), outBuf_sched]
    exact refill_snd hsnd (fun _ ↦ extraVar_mod (.inl ⟨by omega, rfl⟩)) (outBuf_snd_eq k)
  · rw [← outBuf_rcv_comp (t := 4 * k + 2) (.inl (by omega)), ← hpc (a := 4 * k + 2) (by omega)]
    exact refill_rcv hdetag0 hrcv (fun _ ↦ extraVar_mod (.inr (.inl ⟨by omega, rfl⟩)))
  · rw [← outBuf_rcv_comp (t := 4 * k + 3) (.inr (by omega)), ← hpc (a := 4 * k + 3) (by omega)]
    exact refill_comp hcomp (fun _ ↦ extraVar_mod (.inr (.inr ⟨by omega, rfl⟩)))
private lemma untimedRun_refill (hKN : K ≤ N) {π' : ℕ → UC K} (hrun : IsUntimedSubroundRun A π') :
    IsUntimedSubroundRun A (refillRun A hKN id 0 π') := untimedRun_iff_gen.mpr <| genRun_refill hKN
  rfl id id rfl (untimedRun_iff_gen.mp hrun) fun t ht ↦ (by omega : t = 0) ▸ hrun.1
private lemma syncRun_refill (hKN : K ≤ N) {π' : ℕ → UC K} (hrun : IsSyncSubroundRun A π') :
    IsSyncSubroundRun A (refillRun A hKN id 0 π') :=
  ⟨untimedRun_refill hKN hrun.1, fun k i hnc ↦ by
    by_cases hi : i.val < K
    · simpa [refillRun, refillGlobalWith, refillTemp, hi] using
        hrun.2 k ⟨i.val, hi⟩ (by simpa [refillRun, refillGlobalWith, refillTemp, hi] using hnc)
    · simp [refillRun, refillGlobalWith, hi, show 0 < 4 * k + 1 by omega] at hnc⟩
private lemma asyncRun_refill (hKN : K ≤ N) {π' : ℕ → UC K} (hrun : IsAsyncSubroundRun A π') :
    IsAsyncSubroundRun A (refillRun A hKN id 0 π') :=
  ⟨untimedRun_refill hKN hrun.1, fun k i j hi hj ↦ by
    by_cases hi' : i.val < K <;> by_cases hj' : j.val < K
    · simp only [refillRun, refillGlobalWith, hi', hj', ↓reduceDIte] at hi hj
      exact Fin.ext (Fin.mk.inj (hrun.2 k ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ hi hj))
    · simp [refillRun, refillGlobalWith, hj'] at hj
    · simp [refillRun, refillGlobalWith, hi'] at hi
    · simp [refillRun, refillGlobalWith, hi'] at hi⟩
private lemma timedRun_refill (hKN : K ≤ N) {π' : ℕ → TC K} (h : IsTimedSubroundRun A π') :
    IsTimedSubroundRun A (refillRun A hKN (fun m ↦ (m, 0)) 0 π') := genRun_refill hKN
  incBufAges_empty (fun m ↦ (m, 0)) detagMsgs detagMsgs_empty h fun t ht ↦ (by omega : t = 0) ▸ h.1
private lemma ps1_refill (hKN : K ≤ N) (Δ T_crash : ℕ) {π' : ℕ → TC K} (h : HoldsPS1 A Δ π') :
    HoldsPS1 A Δ (refillRun A hKN (fun m ↦ (m, 0)) T_crash π') := fun r k hk hrun s m _ hm ↦ by
  have hr := en_refill_lt hrun; have hs : s.val < K := by_contra fun hn ↦ by
    simp [refillRun, refillGlobalWith, hn] at hm
  simp only [refillRun, refillGlobalWith, hs, hr, ↓reduceDIte] at hm
  exact h ⟨r.val, hr⟩ k hk ((en_refill_iff hr).mp hrun) ⟨s.val, hs⟩ _ _ hm
private lemma ps2_refill (hKN : K ≤ N) (Φ T_crash : ℕ) {π' : ℕ → TC K} (h : HoldsPS2 A Φ π')
    (hT : A.locInit = A.locCrash ∨ T_crash ≤ Φ) : HoldsPS2 A Φ (refillRun A hKN (fun m ↦ (m, 0))
    T_crash π') := fun i k hk hcorr ↦ if hi : i.val < K then
  let ⟨t, ht1, ht2, hen⟩ := h ⟨i.val, hi⟩ k hk fun l hl1 hl2 ↦ by
    simpa [refillRun, refillGlobalWith, refillTemp, hi] using hcorr l hl1 hl2
  ⟨t, ht1, ht2, by rcases hen with hen | hen | hen <;> simp [refillRun, en_refill_iff hi, hen]⟩
else by have hb := hcorr (4 * (k + Φ)) (by omega) le_rfl; rcases hT with h | h <;>
  [simp [refillRun, refillGlobalWith, hi, h] at hb;
   simp [refillRun, refillGlobalWith, hi, show 4 * T_crash < 4 * (k + Φ) by omega] at hb]
end
section
variable (A : SymPointToPointAlg Loc Msg D) {N : ℕ}
/-- `refillRunTwo` lifts untimed sub-round runs from `2` to `N` processes. -/
theorem isUntimedSubroundRun_refillRunTwo (hN : 2 ≤ N) {π₂'} (h : IsUntimedSubroundRun A π₂') :
    IsUntimedSubroundRun A (refillRunTwo A hN id 0 π₂') := untimedRun_refill hN h
/-- `refillRunOne` lifts untimed sub-round runs from `1` to `N` processes. -/
theorem isUntimedSubroundRun_refillRunOne (hN : 1 ≤ N) {π₁'} (h : IsUntimedSubroundRun A π₁') :
    IsUntimedSubroundRun A (refillRunOne A hN id 0 π₁') := untimedRun_refill hN h
/-- `refillRunTwo` lifts synchronous sub-round runs from `2` to `N` processes. -/
theorem isSyncSubroundRun_refillRunTwo (hN : 2 ≤ N) {π₂'} (h : IsSyncSubroundRun A π₂') :
    IsSyncSubroundRun A (refillRunTwo A hN id 0 π₂') := syncRun_refill hN h
/-- `refillRunOne` lifts synchronous sub-round runs from `1` to `N` processes. -/
theorem isSyncSubroundRun_refillRunOne (hN : 1 ≤ N) {π₁'} (h : IsSyncSubroundRun A π₁') :
    IsSyncSubroundRun A (refillRunOne A hN id 0 π₁') := syncRun_refill hN h
/-- `refillRunTwo` lifts asynchronous sub-round runs from `2` to `N` processes. -/
theorem isAsyncSubroundRun_refillRunTwo (hN : 2 ≤ N) {π₂'} (h : IsAsyncSubroundRun A π₂') :
    IsAsyncSubroundRun A (refillRunTwo A hN id 0 π₂') := asyncRun_refill hN h
/-- `refillRunOne` lifts asynchronous sub-round runs from `1` to `N` processes. -/
theorem isAsyncSubroundRun_refillRunOne (hN : 1 ≤ N) {π₁'} (h : IsAsyncSubroundRun A π₁') :
    IsAsyncSubroundRun A (refillRunOne A hN id 0 π₁') := asyncRun_refill hN h
/-- `refillRunTwo` lifts timed sub-round runs from `2` to `N` processes. -/
theorem isTimedSubroundRun_refillRunTwo (hN : 2 ≤ N) {π₂'} (h : IsTimedSubroundRun A π₂') :
    IsTimedSubroundRun A (refillRunTwo A hN (fun m ↦ (m, 0)) 0 π₂') := timedRun_refill hN h
/-- `refillRunOne` lifts timed sub-round runs from `1` to `N` processes. -/
theorem isTimedSubroundRun_refillRunOne (hN : 1 ≤ N) {π₁'} (h : IsTimedSubroundRun A π₁') :
    IsTimedSubroundRun A (refillRunOne A hN (fun m ↦ (m, 0)) 0 π₁') := timedRun_refill hN h
/-- Lemma (`lem:ps2` part a), 2-to-`N` case: `refillRunTwo` preserves `(PS1)`. -/
theorem holdsPS1_refillRunTwo (hN : 2 ≤ N) (Δ : ℕ) (T_crash : ℕ := 0) {π₂'} (h : HoldsPS1 A Δ π₂')
    : HoldsPS1 A Δ (refillRunTwo A hN (fun m ↦ (m, 0)) T_crash π₂') := ps1_refill hN Δ T_crash h
/-- Lemma (`lem:ps2` part a), 1-to-`N` case: `refillRunOne` preserves `(PS1)`. -/
theorem holdsPS1_refillRunOne (hN : 1 ≤ N) (Δ : ℕ) (T_crash : ℕ := 0) {π₁'} (h : HoldsPS1 A Δ π₁')
    : HoldsPS1 A Δ (refillRunOne A hN (fun m ↦ (m, 0)) T_crash π₁') := ps1_refill hN Δ T_crash h
/-- Lemma (`lem:ps2` part b), 2-to-`N` case: `refillRunTwo` preserves `(PS2)`. -/
theorem holdsPS2_refillRunTwo (hN : 2 ≤ N) (Φ : ℕ) {π₂'} (h : HoldsPS2 A Φ π₂') :
    HoldsPS2 A Φ (refillRunTwo A hN (fun m ↦ (m, 0)) 0 π₂') := ps2_refill hN Φ 0 h (by omega)
/-- Lemma (`lem:ps2` part b), 1-to-`N` case: `refillRunOne` preserves `(PS2)`. -/
theorem holdsPS2_refillRunOne (hN : 1 ≤ N) (Φ : ℕ) {π₁'} (h : HoldsPS2 A Φ π₁') :
    HoldsPS2 A Φ (refillRunOne A hN (fun m ↦ (m, 0)) 0 π₁') := ps2_refill hN Φ 0 h (by omega)
end
end SubroundRunRefilling

/-! ### Stuttered admissible path refilling (`lem:IDRefilledPath`) -/
section AdmissiblePathRefilling
section
variable {A : SymPointToPointAlg Loc Msg D} {N : ℕ}
local notation "EV" => refillExtraVar A
local notation "OB" => refillOutBuf A
private lemma idle_step_ne_zero {stepB mkE detag} {π' : ℕ → GC K}
    (hrun : IsGenRun stepB mkE detag A π') {t : ℕ} (hmod : t % 4 ≠ 0)
    (hact : ∀ i, (π' t).active i = false) : π' t = π' (t + 1) := by
  have hd {L} i : ¬ ProcEnabled (π' t) i L := by simp [procEnabled_def, hact i]
  obtain ⟨k, hm⟩ : ∃ k, t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := ⟨t / 4, by omega⟩
  rcases hm with rfl | rfl | rfl <;> obtain ⟨_, hs, hr, hc⟩ := hrun.2 k <;> refine GlobalConfig.ext
    (funext fun _ ↦ ?_) (funext fun _ ↦ funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
  exacts [(hs.1 _ (hd _)).1, (hs.1 _ (hd _)).2.2 _, (hs.1 _ (hd _)).2.1, (hr.1 _ (hd _)).1,
    (hr.1 _ (hd _)).2.2 _, (hr.1 _ (hd _)).2.1, (hc.2.1 _ (hd _)).1, hc.2.2 _ _,
    (hc.2.1 _ (hd _)).2.symm]
private lemma adj_ne_zero (hKN : K ≤ N) {stepB} (mkE : Msg → BufElem) (detag) (T_crash : ℕ)
    {π' : ℕ → GC K} (hrun : IsGenRun stepB mkE detag A π') {t : ℕ} (hmod : t % 4 ≠ 0)
    (heq : π' t = π' (t + 1)) :
    refillRun A hKN mkE T_crash π' t = refillRun A hKN mkE T_crash π' (t + 1) := by
  have hcond i : ¬ ((t % 4 = 1 ∧ ProcEnabled (π' t) i A.locSnd) ∨ (t % 4 = 2 ∧
      ProcEnabled (π' t) i A.locRcv) ∨ (t % 4 = 3 ∧ ProcEnabled (π' t) i A.locComp)) := fun h ↦ by
    obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 :=
      ⟨t / 4, by omega⟩ <;> rcases h with ⟨_, hen⟩ | ⟨_, hen⟩ | ⟨_, hen⟩ <;> first | omega |
      exact absurd (heq ▸ ((procEnabled_def ..).mp hen).1) (by
        first | simp [((hrun.2 k).2.1.2 i hen).2] | simp [((hrun.2 k).2.2.1.2 i hen).2] |
          simp [((hrun.2 k).2.2.2.1 i hen).2])
  have hEV : EV π' (t + 1) = EV π' t := funext fun i ↦ by
    rw [refillExtraVar.eq_2]; split_ifs with hc
    · exact False.elim (hcond i hc)
    · rfl
  have hOB : OB mkE π' (t + 1) = OB mkE π' t := funext fun s ↦ by
    rw [refillOutBuf.eq_2]; split_ifs with h0 h1
    · exact False.elim (hmod h0)
    · exact False.elim (hcond s (Or.inl h1))
    · rfl
  have hpc : (if 4 * T_crash < t then A.locCrash else A.locInit) =
      if 4 * T_crash < t + 1 then A.locCrash else A.locInit := by
    split_ifs <;> first | rfl | omega
  dsimp only [refillRun]; rw [heq, hEV, hOB, hpc]
private lemma idle_const {π' : ℕ → UC K} (hrun : IsUntimedSubroundRun A π') {a b : ℕ}
    (hidle : ∀ k, a ≤ k → k < b → π' (4 * k) = π' (4 * k + 1)) :
    ∀ t, 4 * a ≤ t → t ≤ 4 * b → π' t = π' (4 * a) := fun t ht1 _ ↦ by
  induction t, ht1 using Nat.le_induction with
  | base => rfl
  | succ t _ ih => exact (if h0 : t % 4 = 0 then ((by omega : 4 * (t / 4) = t) ▸ hidle (t / 4)
      (by omega) (by omega)).symm else (idle_step_ne_zero (untimedRun_iff_gen.mp hrun) h0 fun i ↦
        ih (by omega) ▸ (hrun.2 a).1.1 i).symm).trans (ih (by omega))
private lemma const_timedRun : IsTimedSubroundRun A (fun _ : ℕ ↦ globalInit A N) := ⟨rfl, fun _ ↦
  ⟨⟨fun _ ↦ rfl, fun _ ↦ .inl rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ incBufAges_empty.symm, fun _ _ _ ↦
    rfl⟩, ⟨fun _ _ ↦ ⟨rfl, rfl, fun _ ↦ rfl⟩, fun _ hi ↦ by simp [procEnabled_def] at hi⟩,
   ⟨fun _ _ ↦ ⟨rfl, rfl, fun _ ↦ rfl⟩, fun _ hi ↦ by simp [procEnabled_def] at hi⟩,
   ⟨fun _ hi ↦ by simp [procEnabled_def] at hi, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl⟩⟩⟩
private lemma adj_of_sched (hKN : K ≤ N) {stepB} (mkE : Msg → BufElem) (detag) (T_crash : ℕ)
    {π' : ℕ → GC K} (hrun : IsGenRun stepB mkE detag A π') (hpc : ∀ k, π' (4 * k) = π' (4 * k + 1)
    → (if 4 * T_crash < 4 * k then A.locCrash else A.locInit) = if 4 * T_crash < 4 * k + 1 then
    A.locCrash else A.locInit) (hnc : ∀ k s, π' (4 * (k + 1)) = π' (4 * (k + 1) + 1) →
    ProcEnabled (π' (4 * k + 1)) s A.locSnd → ((π' (4 * (k + 1) + 1)).lstate s).pc ≠ A.locCrash
    → ∀ m, mkE m ∈ (π' (4 * (k + 1))).buf s s → False) (t : ℕ) (heq : π' t = π' (t + 1)) :
    refillRun A hKN mkE T_crash π' t = refillRun A hKN mkE T_crash π' (t + 1) := by
  classical
  if hmod : t % 4 = 0 then
    obtain ⟨k, rfl⟩ : ∃ k, t = 4 * k := ⟨t / 4, by omega⟩
    have hout : OB mkE π' (4 * k) = OB mkE π' (4 * k + 1) := by
      rcases k with _ | k; · simp [refillOutBuf]
      funext s; rw [outBuf_sched, show 4 * (k + 1) = 4 * k + 4 by omega, outBuf_rcv_comp
        (t := 4 * k + 3) (.inr (by omega)), outBuf_rcv_comp (t := 4 * k + 2) (.inl (by omega))]
      exact if hsnd : ProcEnabled (π' (4 * k + 1)) s A.locSnd then False.elim <| by
        rcases hrun.2 k with ⟨_, hs, hr, hc⟩; obtain ⟨⟨m, _, ha, _⟩, ha2⟩ := hs.2 s hsnd
        have hm : mkE m ∈ (π' (4 * (k + 1))).buf s s := by rw [show 4 * (k + 1) = 4 * k + 4 by
          omega, ← hc.2.2 s s, ← (hr.1 s (by simp [procEnabled_def, ha2])).2.2 s, ha s]; simp
        exact if hpc' : ((π' (4 * (k + 1) + 1)).lstate s).pc = A.locCrash then by
          simp [heq, (hrun.2 (k + 1)).1.2.2.2.2 s hpc' s] at hm else hnc k s heq hsnd hpc' m hm
      else (outBuf_snd_eq k s).1 hsnd
    dsimp only [refillRun]; rw [heq, hpc k heq, extraVar_sched, hout]
  else exact adj_ne_zero hKN mkE detag T_crash hrun hmod heq
private theorem refillAdmSync (hKN : K ≤ N) (hK : 1 ≤ K) {π π' : ℕ → UC K}
    (hse : StutterEquiv π π') (hsync : IsSyncSubroundRun A π') :
    ∃ πN : ℕ → UC N, (∀ t, projLe hKN (πN t) = π t) ∧ IsAdmissibleSync A πN := by
  classical
  have hadj := adj_of_sched hKN id id 0 (untimedRun_iff_gen.mp hsync.1)
    (fun k heq ↦ match k with
      | _ + 1 => by simp
      | 0 => if hcr : A.locInit = A.locCrash then by simp [hcr] else False.elim <| by
        have hpc0 : ((π' 1).lstate ⟨0, hK⟩).pc ≠ A.locCrash := by
          rw [← heq, hsync.1.1]; simpa using hcr
        have ha1 := hsync.2 0 ⟨0, hK⟩ hpc0
        have ha0 : (π' 0).active ⟨0, hK⟩ = false := (hsync.1.2 0).1.1 ⟨0, hK⟩
        have hact := congrArg (fun κ : UC K ↦ κ.active ⟨0, hK⟩) heq
        rw [ha0, ha1] at hact; cases hact)
    (fun k s heq _ hpc _ _ ↦ by
      have ha1 := hsync.2 (k + 1) s hpc
      have ha0 : (π' (4 * (k + 1))).active s = false := (hsync.1.2 (k + 1)).1.1 s
      have hact := congrArg (fun κ : UC K ↦ κ.active s) heq
      rw [ha0, ha1] at hact; cases hact)
  let ⟨πN, hproj, hseN⟩ := StutterEquiv.lift_of_same_adj_eq (projLe hKN) (fun _ ↦ projLe_refill ..)
    hadj hse
  let hsyncN := syncRun_refill hKN hsync
  exact ⟨πN, hproj, hseN.head_eq.trans hsyncN.1.1, _, hseN, hsyncN⟩
private noncomputable def nextIdx (P : ℕ → Prop) (hinf : ∀ N₀ : ℕ, ∃ k ≥ N₀, P k) : ℕ → ℕ
  | 0 => @Nat.find _ (Classical.decPred _) (hinf 0)
  | j + 1 => @Nat.find _ (Classical.decPred _) (hinf (nextIdx P hinf j + 1))
private lemma nextIdx_props (P : ℕ → Prop) (hinf : ∀ N₀ : ℕ, ∃ k ≥ N₀, P k) :
    StrictMono (nextIdx P hinf) ∧ (∀ j, P (nextIdx P hinf j)) ∧ (∀ k < nextIdx P hinf 0, ¬ P k) ∧
    ∀ j k, nextIdx P hinf j < k → k < nextIdx P hinf (j + 1) → ¬ P k := let r := nextIdx P hinf
  ⟨strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (@Nat.find_spec _
    (Classical.decPred _) (hinf (r j + 1))).1, Nat.rec (@Nat.find_spec _ (Classical.decPred _)
    (hinf 0)).2 fun j _ ↦ (@Nat.find_spec _ (Classical.decPred _) (hinf (r j + 1))).2,
    fun k hk hp ↦ @Nat.find_min _ (Classical.decPred _) (hinf 0) k hk ⟨Nat.zero_le k, hp⟩,
    fun j k h1 h2 hp ↦ @Nat.find_min _ (Classical.decPred _) (hinf (r j + 1)) k h2 ⟨h1, hp⟩⟩
private lemma comp_at0 {α : Type*} (f : ℕ → α) (r : ℕ → ℕ) (j : ℕ) :
    f (4 * r ((4 * j) / 4) + (4 * j) % 4) = f (4 * r j) := by simp
private lemma comp_at {α : Type*} (f : ℕ → α) (r : ℕ → ℕ) (j c : ℕ) (hc : c < 4) : f (4 * r
    ((4 * j + c) / 4) + (4 * j + c) % 4) = f (4 * r j + c) := by
  rw [show (4 * j + c) / 4 = j by omega, show (4 * j + c) % 4 = c by omega]
private lemma compress_rounds {π' : ℕ → UC K} (hrun : IsUntimedSubroundRun A π') {r : ℕ → ℕ}
    (hmono : StrictMono r) (h0 : ∀ k < r 0, π' (4 * k) = π' (4 * k + 1))
    (hgap : ∀ j k, r j < k → k < r (j + 1) → π' (4 * k) = π' (4 * k + 1)) :
    let π'' : ℕ → UC K := fun t ↦ π' (4 * r (t / 4) + t % 4)
    StutterEquiv π' π'' ∧ IsUntimedSubroundRun A π'' ∧
      (IsAsyncSubroundRun A π' → IsAsyncSubroundRun A π'') := by
  intro π''
  have hp t (ht : t ≤ 4 * r 0) :=
    idle_const hrun (a := 0) (b := r 0) (fun k _ ↦ h0 k) t (Nat.zero_le _) ht
  have hg j t h1 h2 := idle_const hrun (hgap j) t h1 h2
  let idx : ℕ → ℕ | 0 => 0 | m + 1 => 4 * r (m / 4) + m % 4 + 1
  have hidx_sm : StrictMono idx := strictMono_nat_of_lt_succ fun
    | 0 => Nat.succ_pos _
    | m + 1 => by
      have := hmono (by omega : m / 4 < m / 4 + 1)
      dsimp only [idx]
      by_cases hm : (m + 1) % 4 = 0
      · rw [show (m + 1) / 4 = m / 4 + 1 by omega, hm]; omega
      · rw [show (m + 1) / 4 = m / 4 by omega]; omega
  have hse : StutterEquiv π' π'' := (stutterEquiv_iff_partition _ _).mpr ⟨idx, id, ⟨rfl,
    hidx_sm⟩, ⟨rfl, strictMono_id⟩,
    fun m n hn1 hn2 m' hm1 hm2 ↦ by
      rw [show m' = m by dsimp at hm1 hm2; omega]; rcases m with _ | m
      · exact (hp n (by dsimp [idx] at hn2; omega)).trans (hp _ le_rfl).symm
      · dsimp only [idx, π''] at hn1 hn2 ⊢; by_cases hm : (m + 1) % 4 = 0
        · have := hmono (by omega : m / 4 < m / 4 + 1)
          rw [show (m + 1) / 4 = m / 4 + 1 by omega, hm, Nat.add_zero] at hn2 ⊢
          exact (hg _ n (by omega) (by omega)).trans (hg _ _ (by omega) le_rfl).symm
        · rw [show n = 4 * r ((m + 1) / 4) + (m + 1) % 4 by
            rw [show (m + 1) / 4 = m / 4 by omega] at hn2 ⊢; omega]⟩
  have hr : IsUntimedSubroundRun A π'' := ⟨by
    change π' (4 * r 0) = _; rw [hp _ le_rfl, hrun.1], fun j ↦ by
    have := hmono (by omega : j < j + 1); dsimp only [π'']
    rw [comp_at0 π' r j, comp_at π' r j 1 (by omega), comp_at π' r j 2 (by omega), comp_at π' r j
      3 (by omega), show 4 * j + 4 = 4 * (j + 1) by omega, comp_at0 π' r (j + 1), hg j _ (by omega)
      le_rfl]; exact hrun.2 (r j)⟩
  exact ⟨hse, hr, fun ha ↦ ⟨hr, fun j a b ha' hb' ↦
    ha.2 (r j) a b (comp_at π' r j 1 (by omega) ▸ ha') (comp_at π' r j 1 (by omega) ▸ hb')⟩⟩
private lemma adj_of_act (hKN : K ≤ N) {π'' : ℕ → UC K} (hrun'' : IsUntimedSubroundRun A π'')
    (t : ℕ) (hact : t % 4 = 0 → π'' (4 * (t / 4)) ≠ π'' (4 * (t / 4) + 1)) (heq : π'' t =
    π'' (t + 1)) : refillRun A hKN id 0 π'' t = refillRun A hKN id 0 π'' (t + 1) :=
  if hm : t % 4 = 0 then absurd ((by omega : t = 4 * (t / 4)) ▸ heq) (hact hm) else
    adj_ne_zero hKN id id 0 (untimedRun_iff_gen.mp hrun'') hm heq
private theorem refillAdmUA (hKN : K ≤ N) {π π' : ℕ → UC K} (hse : StutterEquiv π π')
    (hrun : IsUntimedSubroundRun A π') :
    (∃ πN, (∀ t, projLe hKN (πN t) = π t) ∧ IsAdmissibleU A πN) ∧
    (IsAsyncSubroundRun A π' → ∃ πN, (∀ t, projLe hKN (πN t) = π t) ∧ IsAdmissibleAsync A πN) := by
  classical
  let I k := π' (4 * k) = π' (4 * k + 1); let P k := ¬ I k ∨ ∀ m ≥ k, I m
  have hinfP N₀ : ∃ k ≥ N₀, P k := by
    by_cases h : ∀ m ≥ N₀, I m; · exact ⟨N₀, le_rfl, .inr h⟩
    push Not at h; obtain ⟨k, hk, hnk⟩ := h; exact ⟨k, hk, .inl hnk⟩
  let r := nextIdx P hinfP; obtain ⟨hmono, hr_spec, hr0, hrgap⟩ := nextIdx_props P hinfP
  obtain ⟨hse'', hrun'', hasync''⟩ := compress_rounds hrun hmono (fun _ hk ↦ not_not.mp fun h ↦
    hr0 _ hk (.inl h)) fun _ _ h1 h2 ↦ not_not.mp fun h ↦ hrgap _ _ h1 h2 (.inl h)
  let π'' : ℕ → UC K := fun t ↦ π' (4 * r (t / 4) + t % 4)
  have hc j (h : π'' (4 * j) = π'' (4 * j + 1)) : I (r j) :=
    (comp_at0 π' r j).symm.trans (h.trans (comp_at π' r j 1 (by omega)))
  obtain ⟨πN, hproj, hseN⟩ : ∃ πN, (∀ t, projLe hKN (πN t) = π t) ∧
      StutterEquiv πN (refillRun A hKN id 0 π'') := by
    by_cases hinf : ∀ N₀, ∃ k ≥ N₀, ¬ I k
    · exact StutterEquiv.lift_of_same_adj_eq (projLe hKN) (fun _ ↦ projLe_refill ..)
        (fun t ↦ adj_of_act hKN hrun'' t fun _ h ↦ (hr_spec (t / 4)).elim (fun h' ↦ h' (hc _ h))
          fun h' ↦ let ⟨k, hk, hnk⟩ := hinf (r (t / 4)); hnk (h' k hk)) (hse.trans hse'')
    · push Not at hinf; obtain ⟨M, hM⟩ := hinf
      have hid_le : ∀ n, n ≤ r n := fun n ↦ by
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hmono (Nat.lt_succ_self n)))
      have hex : ∃ j, ∀ k ≥ r j, I k := ⟨M, fun k hk ↦ hM k (le_trans (hid_le M) hk)⟩
      let c := Nat.find hex
      have hspec : ∀ k ≥ r c, I k := Nat.find_spec hex
      have hct t (ht : 4 * c ≤ t) : π'' t = π'' (4 * c) :=
        have hle4 : 4 * r c ≤ 4 * r (t / 4) := Nat.mul_le_mul_left 4 (hmono.monotone (by omega))
        have hle_b : 4 * r (t / 4) + t % 4 ≤ 4 * (r (t / 4) + 1) := by omega
        (idle_const hrun (a := r c) (b := r (t / 4) + 1) (fun k hk _ ↦ hspec k hk)
          (4 * r (t / 4) + t % 4) (by omega) hle_b).trans (comp_at0 π' r c).symm
      refine StutterEquiv.lift_of_same_adj_eq_tail_split (projLe hKN) le_rfl (fun _ ↦
        projLe_refill ..) hct (fun t hne heq ↦ ?_) (hse.trans hse'')
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact adj_of_act hKN hrun'' t (fun _ h ↦ (hr_spec (t / 4)).elim (fun h' ↦ h' (hc _ h))
          (Nat.find_min hex (by omega))) heq
      · have ha i : (π'' t).active i = false := hct t (by omega) ▸ (hrun''.2 c).1.1 i
        have hb u (hu : 4 * c + 1 ≤ u) s : OB id π'' u s = ∅ := outBuf_empty s hu
          (congrFun (outBuf_sched c) s) fun n hn _ ↦ hct n (by omega) ▸ (hrun''.2 c).1.1 s
        dsimp only [refillRun]; rw [heq, ← show EV π'' (t + 1) = EV π'' t from funext fun i ↦ by
          rw [refillExtraVar.eq_2]; simp [procEnabled_def, ha i], ← show OB id π'' (t + 1) = OB id
          π'' t from funext fun s ↦ by rw [hb (t + 1) (by omega) s, hb t (by omega) s]]
        simp [show 0 < t by omega]
  have hrunN := untimedRun_refill hKN hrun''
  exact ⟨⟨πN, hproj, hseN.head_eq.trans hrunN.1, _, hseN, hrunN⟩, fun ha ↦
    ⟨πN, hproj, hseN.head_eq.trans hrunN.1, _, hseN, asyncRun_refill hKN (hasync'' ha)⟩⟩
private lemma locCrash_of_pre_ps2 (hK : 1 ≤ K) {Φ : ℕ} {π' : ℕ → TC K} (h2 : HoldsPS2 A Φ π')
    (hpre : ∀ t ≤ 4 * (1 + Φ), π' t = globalInit A K) : A.locInit = A.locCrash := by
  by_contra hne; obtain ⟨t, _, ht2, hen⟩ := h2 ⟨0, hK⟩ 1 Nat.one_pos fun l _ hl2 ↦ by
    rw [hpre l (by omega)]; simpa using hne
  rw [hpre t (by omega)] at hen; rcases hen with h | h | h <;> simp [procEnabled_def] at h
private theorem refillAdmTimed (hKN : K ≤ N) (hK : 1 ≤ K) {π π' : ℕ → TC K}
    (hse : StutterEquiv π π') (hrun : IsTimedSubroundRun A π') :
    (∃ πN, (∀ t, projLe hKN (πN t) = π t) ∧ IsAdmissibleTimed A πN) ∧ (∀ Δ Φ, HoldsPS1 A Δ π' →
    HoldsPS2 A Φ π' → ∃ πN, (∀ t, projLe hKN (πN t) = π t) ∧ IsAdmissiblePartialSync A Δ Φ πN) := by
  classical
  by_cases hall : ∀ t, π' t = globalInit A K
  · have hpi : projLe hKN (globalInit (BufElem := Msg × ℕ) A N) = globalInit A K :=
      GlobalConfig.ext rfl rfl rfl
    obtain ⟨πN, hproj, hseN⟩ := StutterEquiv.lift_of_same_adj_eq (projLe hKN)
      (fun t ↦ hpi.trans (hall t).symm) (fun _ _ ↦ rfl) hse
    exact ⟨⟨πN, hproj, hseN.head_eq, _, hseN, const_timedRun⟩, fun Δ Φ _ h2 ↦ ⟨πN, hproj,
      hseN.head_eq, _, hseN, const_timedRun, fun _ _ _ hr ↦ False.elim (by cases hr.1),
      fun _ k _ hc ↦ False.elim (hc (4 * k) (by omega) (by omega)
        (by simp [locCrash_of_pre_ps2 hK h2 fun l _ ↦ hall l]))⟩⟩
  · have hex : ∃ t, π' t ≠ globalInit A K := not_forall.mp hall
    let t₀ := Nat.find hex; have ht₀ : π' t₀ ≠ globalInit A K := Nat.find_spec hex
    have hpos : 0 < t₀ := Nat.pos_of_ne_zero fun h0 ↦ ht₀ (h0 ▸ hrun.1)
    have hpred : π' (t₀ - 1) = globalInit A K := not_not.mp (Nat.find_min hex (by omega))
    have hmod1 : t₀ % 4 = 1 := by_contra fun hne ↦ ht₀ <| (show t₀ = t₀ - 1 + 1 by omega) ▸
      (idle_step_ne_zero hrun (by omega) fun _ ↦ by rw [hpred]; simp).symm.trans hpred
    let m := (t₀ - 1) / 4
    have hpre t (ht : t ≤ 4 * m) : π' t = globalInit A K := not_not.mp (Nat.find_min hex (by omega))
    have hadj := adj_of_sched hKN (fun msg ↦ (msg, 0)) detagMsgs m hrun (fun k heq ↦ by
        have : k ≠ m := fun h ↦ ht₀ (by rw [show t₀ = 4 * m + 1 by omega, ← h, ← heq,
          hpre (4 * k) (by omega)]); split_ifs <;> first | rfl | omega) (fun k s heq _ hcr _ hm ↦
      by have he := (hrun.2 (k + 1)).1.2.2.2.1 s s hcr; rw [heq, he] at hm
         rcases mem_incBufAges_iff.mp hm with ⟨_, _, h0⟩; omega)
    obtain ⟨πN, hproj, hseN⟩ := StutterEquiv.lift_of_same_adj_eq (projLe hKN)
      (fun _ ↦ projLe_refill ..) hadj hse
    have hrunN := genRun_refill hKN incBufAges_empty (fun msg ↦ (msg, 0)) detagMsgs
      detagMsgs_empty hrun hpre
    exact ⟨⟨πN, hproj, hseN.head_eq.trans hrunN.1, _, hseN, hrunN⟩, fun Δ Φ h1 h2 ↦ ⟨πN, hproj,
      hseN.head_eq.trans hrunN.1, _, hseN, hrunN, ps1_refill hKN Δ m h1, ps2_refill hKN Φ m h2
      (if hcr : A.locInit = A.locCrash then .inl hcr else .inr (not_lt.mp fun _ ↦ hcr
        (locCrash_of_pre_ps2 hK h2 fun t ht ↦ hpre t (by omega))))⟩⟩
end
section
variable (A : SymPointToPointAlg Loc Msg D) {N : ℕ}
/-- Lemma (`lem:IDRefilledPath`), unrestricted untimed 2-to-`N` case. -/
theorem exists_refilled_isAdmissibleU_two (hN : 2 ≤ N) {π₂} (h : IsAdmissibleU A π₂) :
    ∃ πN, (∀ t, globalProjTwo hN (πN t) = π₂ t) ∧ IsAdmissibleU A πN := by
  simpa [projLe_two hN] using (refillAdmUA hN h.2.choose_spec.1 h.2.choose_spec.2).1
/-- Lemma (`lem:IDRefilledPath`), unrestricted untimed 1-to-`N` case. -/
theorem exists_refilled_isAdmissibleU_one (hN : 1 ≤ N) {π₁} (h : IsAdmissibleU A π₁) :
    ∃ πN, (∀ t, globalProjOne hN (πN t) = π₁ t) ∧ IsAdmissibleU A πN := by
  simpa [projLe_one hN] using (refillAdmUA hN h.2.choose_spec.1 h.2.choose_spec.2).1
/-- Lemma (`lem:IDRefilledPath`), synchronous untimed 2-to-`N` case. -/
theorem exists_refilled_isAdmissibleSync_two (hN : 2 ≤ N) {π₂} (h : IsAdmissibleSync A π₂) :
    ∃ πN, (∀ t, globalProjTwo hN (πN t) = π₂ t) ∧ IsAdmissibleSync A πN := by
  simpa [projLe_two hN] using refillAdmSync hN (by omega) h.2.choose_spec.1 h.2.choose_spec.2
/-- Lemma (`lem:IDRefilledPath`), synchronous untimed 1-to-`N` case. -/
theorem exists_refilled_isAdmissibleSync_one (hN : 1 ≤ N) {π₁} (h : IsAdmissibleSync A π₁) :
    ∃ πN, (∀ t, globalProjOne hN (πN t) = π₁ t) ∧ IsAdmissibleSync A πN := by
  simpa [projLe_one hN] using refillAdmSync hN (by omega) h.2.choose_spec.1 h.2.choose_spec.2
/-- Lemma (`lem:IDRefilledPath`), asynchronous untimed 2-to-`N` case. -/
theorem exists_refilled_isAdmissibleAsync_two (hN : 2 ≤ N) {π₂} (h : IsAdmissibleAsync A π₂) :
    ∃ πN, (∀ t, globalProjTwo hN (πN t) = π₂ t) ∧ IsAdmissibleAsync A πN := by
  let s := h.2.choose_spec; simpa [projLe_two hN] using (refillAdmUA hN s.1 s.2.1).2 s.2
/-- Lemma (`lem:IDRefilledPath`), asynchronous untimed 1-to-`N` case. -/
theorem exists_refilled_isAdmissibleAsync_one (hN : 1 ≤ N) {π₁} (h : IsAdmissibleAsync A π₁) :
    ∃ πN, (∀ t, globalProjOne hN (πN t) = π₁ t) ∧ IsAdmissibleAsync A πN := by
  let s := h.2.choose_spec; simpa [projLe_one hN] using (refillAdmUA hN s.1 s.2.1).2 s.2
/-- Lemma (`lem:IDRefilledPath`), unconstrained timed 2-to-`N` case. -/
theorem exists_refilled_isAdmissibleTimed_two (hN : 2 ≤ N) {π₂} (h : IsAdmissibleTimed A π₂) :
    ∃ πN, (∀ t, globalProjTwo hN (πN t) = π₂ t) ∧ IsAdmissibleTimed A πN := by
  simpa [projLe_two hN] using (refillAdmTimed hN (by omega) h.2.choose_spec.1 h.2.choose_spec.2).1
/-- Lemma (`lem:IDRefilledPath`), unconstrained timed 1-to-`N` case. -/
theorem exists_refilled_isAdmissibleTimed_one (hN : 1 ≤ N) {π₁} (h : IsAdmissibleTimed A π₁) :
    ∃ πN, (∀ t, globalProjOne hN (πN t) = π₁ t) ∧ IsAdmissibleTimed A πN := by
  simpa [projLe_one hN] using (refillAdmTimed hN (by omega) h.2.choose_spec.1 h.2.choose_spec.2).1
/-- Lemma (`lem:IDRefilledPath`), partial synchrony 2-to-`N` case. -/
theorem exists_refilled_isAdmissiblePartialSync_two (hN : 2 ≤ N) {Δ Φ : ℕ} {π₂}
    (h : IsAdmissiblePartialSync A Δ Φ π₂) : ∃ πN, (∀ t, globalProjTwo hN (πN t) = π₂ t) ∧
    IsAdmissiblePartialSync A Δ Φ πN := by
  let s := h.2.choose_spec
  simpa [projLe_two hN] using (refillAdmTimed hN (by omega) s.1 s.2.1).2 Δ Φ s.2.2.1 s.2.2.2
/-- Lemma (`lem:IDRefilledPath`), partial synchrony 1-to-`N` case. -/
theorem exists_refilled_isAdmissiblePartialSync_one (hN : 1 ≤ N) {Δ Φ : ℕ} {π₁}
    (h : IsAdmissiblePartialSync A Δ Φ π₁) : ∃ πN, (∀ t, globalProjOne hN (πN t) = π₁ t) ∧
    IsAdmissiblePartialSync A Δ Φ πN := by
  let s := h.2.choose_spec
  simpa [projLe_one hN] using (refillAdmTimed hN (by omega) s.1 s.2.1).2 Δ Φ s.2.2.1 s.2.2.2
end
end AdmissiblePathRefilling
end

/-! ### Trace equivalence (`def:traceEquivalence`, `lem:TraceEquivTwo`, `lem:TraceEquivOne`) -/
section TraceEquivalence
/-- Trace equivalence (`def:traceEquivalence`) between path sets `Path₁` and `Path₂`. -/
def TraceEquiv {α₁ α₂ AP : Type*} (Path₁ : Set (ℕ → α₁)) (Path₂ : Set (ℕ → α₂))
    (L₁ : α₁ → AP → Prop) (L₂ : α₂ → AP → Prop) : Prop :=
  (∀ π₁ ∈ Path₁, ∃ π₂ ∈ Path₂, ∀ t p, L₁ (π₁ t) p ↔ L₂ (π₂ t) p) ∧
  (∀ π₂ ∈ Path₂, ∃ π₁ ∈ Path₁, ∀ t p, L₁ (π₁ t) p ↔ L₂ (π₂ t) p)
/-- Definitional unfolding of `TraceEquiv`. -/
lemma traceEquiv_def {α₁ α₂ AP : Type*} (Path₁ : Set (ℕ → α₁)) (Path₂ : Set (ℕ → α₂))
    (L₁ : α₁ → AP → Prop) (L₂ : α₂ → AP → Prop) : TraceEquiv Path₁ Path₂ L₁ L₂ ↔
      (∀ π₁ ∈ Path₁, ∃ π₂ ∈ Path₂, ∀ t p, L₁ (π₁ t) p ↔ L₂ (π₂ t) p) ∧
      (∀ π₂ ∈ Path₂, ∃ π₁ ∈ Path₁, ∀ t p, L₁ (π₁ t) p ↔ L₂ (π₂ t) p) := Iff.rfl
/-- Pointwise-equivalent observations preserve satisfaction of arbitrary LTL formulas. -/
theorem satisfies_congr_of_val_eq {α₁ α₂ AP : Type*} {L₁ : α₁ → AP → Prop} {L₂ : α₂ → AP → Prop}
    {π₁ : ℕ → α₁} {π₂ : ℕ → α₂} (h : ∀ t p, L₁ (π₁ t) p ↔ L₂ (π₂ t) p) (φ : LTL.Formula AP) :
    LTL.Formula.Satisfies L₁ π₁ φ ↔ LTL.Formula.Satisfies L₂ π₂ φ := by
  induction φ generalizing π₁ π₂ with
  | top | bot => exact Iff.rfl
  | atom p => simpa [LTL.Formula.satisfies_atom] using h 0 p
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ => simp [i₁ h, i₂ h]
  | neg _ ih => simp [ih h]
  | next _ ih => simp only [LTL.Formula.satisfies_next]; exact ih fun t ↦ h (t + 1)
  | untilOp _ _ i₁ i₂ =>
    simp only [LTL.Formula.satisfies_untilOp]
    exact ⟨fun ⟨j, hj, hi⟩ ↦ ⟨j, (i₂ fun t ↦ h (t + j)).1 hj, fun i k ↦ (i₁ fun t ↦ h (t + i)).1
      (hi i k)⟩, fun ⟨j, hj, hi⟩ ↦ ⟨j, (i₂ fun t ↦ h (t + j)).2 hj, fun i k ↦
      (i₁ fun t ↦ h (t + i)).2 (hi i k)⟩⟩
/-- Trace equivalence preserves universal satisfaction of every LTL formula `φ`. -/
theorem TraceEquiv.satisfies_iff {α₁ α₂ AP : Type*} {Path₁ : Set (ℕ → α₁)}
    {Path₂ : Set (ℕ → α₂)} {L₁ : α₁ → AP → Prop} {L₂ : α₂ → AP → Prop}
    (heq : TraceEquiv Path₁ Path₂ L₁ L₂) (φ : LTL.Formula AP) : (∀ π₁ ∈ Path₁,
      LTL.Formula.Satisfies L₁ π₁ φ) ↔ (∀ π₂ ∈ Path₂, LTL.Formula.Satisfies L₂ π₂ φ) :=
  ⟨fun h1 _ h2 ↦ let ⟨_, h, v⟩ := heq.2 _ h2; (satisfies_congr_of_val_eq v φ).1 (h1 _ h),
   fun h2 _ h1 ↦ let ⟨_, h, v⟩ := heq.1 _ h1; (satisfies_congr_of_val_eq v φ).2 (h2 _ h)⟩
/-- Two-index observability predicate (`AP_{1,2}`): `Lₙ` factors through `globalProjTwo hN`. -/
def TwoIndexObs {Loc Msg BufElem D AP : Type*} {N : ℕ} (hN : 2 ≤ N)
    (L₂ : GlobalConfig Loc Msg BufElem D 2 → AP → Prop)
    (Lₙ : GlobalConfig Loc Msg BufElem D N → AP → Prop) : Prop :=
  ∀ κ p, Lₙ κ p ↔ L₂ (globalProjTwo hN κ) p
/-- Definitional unfolding of `TwoIndexObs`. -/
lemma twoIndexObs_def {Loc Msg BufElem D AP : Type*} {N : ℕ} (hN : 2 ≤ N)
    (L₂ : GlobalConfig Loc Msg BufElem D 2 → AP → Prop)
    (Lₙ : GlobalConfig Loc Msg BufElem D N → AP → Prop) :
    TwoIndexObs hN L₂ Lₙ ↔ ∀ κ p, Lₙ κ p ↔ L₂ (globalProjTwo hN κ) p := Iff.rfl
/-- One-index observability predicate (`AP_{1}`): `Lₙ` factors through `globalProjOne hN`. -/
def OneIndexObs {Loc Msg BufElem D AP : Type*} {N : ℕ} (hN : 1 ≤ N)
    (L₁ : GlobalConfig Loc Msg BufElem D 1 → AP → Prop)
    (Lₙ : GlobalConfig Loc Msg BufElem D N → AP → Prop) : Prop :=
  ∀ κ p, Lₙ κ p ↔ L₁ (globalProjOne hN κ) p
/-- Definitional unfolding of `OneIndexObs`. -/
lemma oneIndexObs_def {Loc Msg BufElem D AP : Type*} {N : ℕ} (hN : 1 ≤ N)
    (L₁ : GlobalConfig Loc Msg BufElem D 1 → AP → Prop)
    (Lₙ : GlobalConfig Loc Msg BufElem D N → AP → Prop) :
    OneIndexObs hN L₁ Lₙ ↔ ∀ κ p, Lₙ κ p ↔ L₁ (globalProjOne hN κ) p := Iff.rfl
/-- General trace equivalence from projection and refilling of admissible execution sets. -/
theorem traceEquiv_of_proj_refill {α₁ α₂ AP : Type*} (proj : α₂ → α₁) {Path₁ : Set (ℕ → α₁)}
    {Path₂ : Set (ℕ → α₂)} {L₁ : α₁ → AP → Prop} {L₂ : α₂ → AP → Prop} (hobs : ∀ κ p, L₂ κ p ↔
    L₁ (proj κ) p) (hproj : ∀ π₂ ∈ Path₂, (fun t ↦ proj (π₂ t)) ∈ Path₁) (href : ∀ π₁ ∈ Path₁,
    ∃ π₂, (∀ t, proj (π₂ t) = π₁ t) ∧ π₂ ∈ Path₂) : TraceEquiv Path₁ Path₂ L₁ L₂ :=
  ⟨fun _ h1 ↦ let ⟨π₂, e, h2⟩ := href _ h1; ⟨π₂, h2, fun t p ↦ e t ▸ (hobs (π₂ t) p).symm⟩,
   fun π₂ h2 ↦ ⟨fun t ↦ proj (π₂ t), hproj π₂ h2, fun t p ↦ (hobs (π₂ t) p).symm⟩⟩
variable {Loc Msg D : Type*} (A : SymPointToPointAlg Loc Msg D) {N : ℕ} {AP : Type*}
private lemma te {α₁ α₂ : Type*} {p : α₂ → α₁} {P₁ : (ℕ → α₁) → Prop} {P₂ : (ℕ → α₂) → Prop}
    {L₁ : α₁ → AP → Prop} {L₂ : α₂ → AP → Prop} (ho : ∀ κ q, L₂ κ q ↔ L₁ (p κ) q) (hp : ∀ {π}, P₂ π
    → P₁ fun t ↦ p (π t)) (hr : ∀ {π}, P₁ π → ∃ π', (∀ t, p (π' t) = π t) ∧ P₂ π') : TraceEquiv
    {π | P₁ π} {π | P₂ π} L₁ L₂ := traceEquiv_of_proj_refill p ho (fun _ ↦ hp) (fun _ ↦ hr)
/-- Lemma (`lem:TraceEquivTwo`), unrestricted untimed system. -/
theorem traceEquivTwo_isAdmissibleU (hN : 2 ≤ N) {L₂ Lₙ : _ → AP → Prop}
    (h : TwoIndexObs hN L₂ Lₙ) : TraceEquiv {π | IsAdmissibleU A π} {π | IsAdmissibleU A π} L₂ Lₙ :=
  te h (globalProjTwo_isAdmissibleU A hN) (exists_refilled_isAdmissibleU_two A hN)
/-- Lemma (`lem:TraceEquivTwo`), synchronous untimed system. -/
theorem traceEquivTwo_isAdmissibleSync (hN : 2 ≤ N) {L₂ Lₙ : _ → AP → Prop}
    (h : TwoIndexObs hN L₂ Lₙ) :
    TraceEquiv {π | IsAdmissibleSync A π} {π | IsAdmissibleSync A π} L₂ Lₙ :=
  te h (globalProjTwo_isAdmissibleSync A hN) (exists_refilled_isAdmissibleSync_two A hN)
/-- Lemma (`lem:TraceEquivTwo`), asynchronous untimed system. -/
theorem traceEquivTwo_isAdmissibleAsync (hN : 2 ≤ N) {L₂ Lₙ : _ → AP → Prop}
    (h : TwoIndexObs hN L₂ Lₙ) :
    TraceEquiv {π | IsAdmissibleAsync A π} {π | IsAdmissibleAsync A π} L₂ Lₙ :=
  te h (globalProjTwo_isAdmissibleAsync A hN) (exists_refilled_isAdmissibleAsync_two A hN)
/-- Lemma (`lem:TraceEquivTwo`), unconstrained timed system. -/
theorem traceEquivTwo_isAdmissibleTimed (hN : 2 ≤ N) {L₂ Lₙ : _ → AP → Prop}
    (h : TwoIndexObs hN L₂ Lₙ) :
    TraceEquiv {π | IsAdmissibleTimed A π} {π | IsAdmissibleTimed A π} L₂ Lₙ :=
  te h (globalProjTwo_isAdmissibleTimed A hN) (exists_refilled_isAdmissibleTimed_two A hN)
/-- Lemma (`lem:TraceEquivTwo`), partial synchrony system. -/
theorem traceEquivTwo_isAdmissiblePartialSync (hN : 2 ≤ N) (Δ Φ : ℕ) {L₂ Lₙ : _ → AP → Prop}
    (h : TwoIndexObs hN L₂ Lₙ) :
    TraceEquiv {π | IsAdmissiblePartialSync A Δ Φ π} {π | IsAdmissiblePartialSync A Δ Φ π} L₂ Lₙ :=
  te h (globalProjTwo_isAdmissiblePartialSync A hN Δ Φ)
    (exists_refilled_isAdmissiblePartialSync_two A hN)
/-- Lemma (`lem:TraceEquivOne`), unrestricted untimed system. -/
theorem traceEquivOne_isAdmissibleU (hN : 1 ≤ N) {L₁ Lₙ : _ → AP → Prop}
    (h : OneIndexObs hN L₁ Lₙ) : TraceEquiv {π | IsAdmissibleU A π} {π | IsAdmissibleU A π} L₁ Lₙ :=
  te h (globalProjOne_isAdmissibleU A hN) (exists_refilled_isAdmissibleU_one A hN)
/-- Lemma (`lem:TraceEquivOne`), synchronous untimed system. -/
theorem traceEquivOne_isAdmissibleSync (hN : 1 ≤ N) {L₁ Lₙ : _ → AP → Prop}
    (h : OneIndexObs hN L₁ Lₙ) :
    TraceEquiv {π | IsAdmissibleSync A π} {π | IsAdmissibleSync A π} L₁ Lₙ :=
  te h (globalProjOne_isAdmissibleSync A hN) (exists_refilled_isAdmissibleSync_one A hN)
/-- Lemma (`lem:TraceEquivOne`), asynchronous untimed system. -/
theorem traceEquivOne_isAdmissibleAsync (hN : 1 ≤ N) {L₁ Lₙ : _ → AP → Prop}
    (h : OneIndexObs hN L₁ Lₙ) :
    TraceEquiv {π | IsAdmissibleAsync A π} {π | IsAdmissibleAsync A π} L₁ Lₙ :=
  te h (globalProjOne_isAdmissibleAsync A hN) (exists_refilled_isAdmissibleAsync_one A hN)
/-- Lemma (`lem:TraceEquivOne`), unconstrained timed system. -/
theorem traceEquivOne_isAdmissibleTimed (hN : 1 ≤ N) {L₁ Lₙ : _ → AP → Prop}
    (h : OneIndexObs hN L₁ Lₙ) :
    TraceEquiv {π | IsAdmissibleTimed A π} {π | IsAdmissibleTimed A π} L₁ Lₙ :=
  te h (globalProjOne_isAdmissibleTimed A hN) (exists_refilled_isAdmissibleTimed_one A hN)
/-- Lemma (`lem:TraceEquivOne`), partial synchrony system. -/
theorem traceEquivOne_isAdmissiblePartialSync (hN : 1 ≤ N) (Δ Φ : ℕ) {L₁ Lₙ : _ → AP → Prop}
    (h : OneIndexObs hN L₁ Lₙ) :
    TraceEquiv {π | IsAdmissiblePartialSync A Δ Φ π} {π | IsAdmissiblePartialSync A Δ Φ π} L₁ Lₙ :=
  te h (globalProjOne_isAdmissiblePartialSync A hN Δ Φ)
    (exists_refilled_isAdmissiblePartialSync_one A hN)
end TraceEquivalence

end Papers.arxiv_2112_08826
