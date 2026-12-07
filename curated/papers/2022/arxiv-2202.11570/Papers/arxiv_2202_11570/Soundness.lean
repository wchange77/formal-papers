module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Aceto, Antonios Achilleos, Elli
   Anastasiadi, Adrian Francalanza, "Monitoring hyperproperties with circuits",
   arXiv:2202.11570, https://arxiv.org/abs/2202.11570. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2202_11570.CircuitMonitor
public import Papers.arxiv_2202_11570.Logic
public import Papers.arxiv_2202_11570.RegularMonitor

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Nat.Bitwise

/-!
# Soundness of Synthesized Circuit Monitors and Appendix Lemma 1

Formalizes soundness of `Syn(φ)` (Proposition 1, `main.tex:587-588`) and Appendix Lemma 1
(`main.tex:639-659`, ) for Aceto, Achilleos, Anastasiadi, and
Francalanza, "Monitoring hyperproperties with circuits" (`arXiv:2202.11570`).

## Main definitions

- `Papers.arxiv_2202_11570.LeafInv`: Reachability invariant linking circuit-monitor runs back to
  single-trace regular-monitor runs in `regInstrLTS`.
- `Papers.arxiv_2202_11570.combineOrMons` and `Papers.arxiv_2202_11570.combineAndMons`:
  Regular-monitor vector combination (`m⃗₁ ∪ m⃗₂`, `main.tex:650`).

## Main results

- `Papers.arxiv_2202_11570.instrReach_leafInv`: Invariance of `LeafInv` along `M(T) →* ic`.
- `Papers.arxiv_2202_11570.syn_sound_tuple` and `Papers.arxiv_2202_11570.syn_sound`: Soundness
  of `Syn(φ)` for every closed `φ ∈ Hyper¹-sHML` (Proposition 1, `main.tex:587-588`).
- `Papers.arxiv_2202_11570.appendix_lemma_sync_or` and
  `Papers.arxiv_2202_11570.appendix_lemma_sync_and`: Synchronous 1-step composition matching
  the proof of Appendix Lemma 1 (`main.tex:653-659`).
- `Papers.arxiv_2202_11570.appendix_lemma_unrestricted_counterexample`: Counterexample showing
  that unrestricted single `InstrStep` transitions (two `GateStep` updates) cannot in general be
  combined in a single `InstrStep` of `M₁ ∨ M₂` or `M₁ ∧ M₂`.
-/

public section

namespace Papers.arxiv_2202_11570

open Cslib

universe u v w

/-! ### 1. Leaf Reachability and Soundness of `Syn(φ)` -/

/-- Invariant holding along every instrumentation run `M(T) →* ic`: every running leaf monitor is
reachable in `regInstrLTS` from its initial regular monitor on `T i`, and every recorded leaf
verdict `some v` is witnessed reachable. -/
def LeafInv {Act : Type u} {Var : Type v} {M : CircuitMonitor Act Var} {k : ℕ}
    (T : Fin k → ωSequence Act) (ic : InstrConfig M k) : Prop :=
  (∀ l i, (regInstrLTS Act Var).CanReach (l.initMon, T i) (ic.mons l i, ic.traces i)) ∧
  (∀ l i v, ic.cfg.getLeaf l i = some v →
    ∃ t', (regInstrLTS Act Var).CanReach (l.initMon, T i) (.verdict v, t'))

private theorem leafInv_step {Act : Type u} {Var : Type v} {M : CircuitMonitor Act Var} {k : ℕ}
    {T : Fin k → ωSequence Act} {ic ic' : InstrConfig M k}
    (hstep : InstrStep ic ic') (hinv : LeafInv T ic) : LeafInv T ic' := by
  induction hstep with
  | tau l i m' hτ =>
    refine ⟨fun l' j ↦ ?_, hinv.2⟩
    dsimp only
    by_cases hlj : l' = l ∧ j = i
    · rcases hlj with ⟨rfl, rfl⟩
      rcases hinv.1 l' j with ⟨μs, hmtr⟩
      refine ⟨μs ++ [.tau], ?_⟩
      simpa only [updateMon_self] using LTS.MTr.stepR (lts := regInstrLTS Act Var) hmtr hτ
    · have hne : l' ≠ l ∨ j ≠ i := by
        by_cases hl : l' = l
        · exact Or.inr fun hj ↦ hlj ⟨hl, hj⟩
        · exact Or.inl hl
      simpa only [updateMon_ne _ hne] using hinv.1 l' j
  | syncAct i a ms' hsteps =>
    refine ⟨fun l j ↦ ?_, hinv.2⟩
    dsimp only
    by_cases hji : j = i
    · subst hji
      rcases hinv.1 l j with ⟨μs, hmtr⟩
      refine ⟨μs ++ [.act a], ?_⟩
      simpa only [updateTraceMons_self, updateTrace_self] using
        LTS.MTr.stepR (lts := regInstrLTS Act Var) hmtr (hsteps l)
    · simpa only [updateTraceMons_ne _ hji, updateTrace_ne _ hji] using hinv.1 l j
  | gate cfg' hgate =>
    refine ⟨hinv.1, fun l i v hleaf ↦ ?_⟩
    dsimp only at hleaf
    rw [gateStep_getLeaf hgate] at hleaf
    exact hinv.2 l i v hleaf
  | verdictProp ic₁ l i v _ hcfg hmon ih =>
    refine ⟨ih.1, fun l' j w hleaf ↦ ?_⟩
    dsimp only at hleaf
    by_cases hlj : l' = l ∧ j = i
    · rcases hlj with ⟨rfl, rfl⟩
      rw [Config.getLeaf_setLeaf_self] at hleaf
      cases hleaf
      exact ⟨ic₁.traces j, hmon ▸ ih.1 l' j⟩
    · have hne : l' ≠ l ∨ j ≠ i := by
        by_cases hl : l' = l
        · exact Or.inr fun hj ↦ hlj ⟨hl, hj⟩
        · exact Or.inl hl
      rw [Config.getLeaf_setLeaf_ne _ hne] at hleaf
      exact hinv.2 l' j w hleaf

/-- Along any run `M(T) →* ic`, every running monitor and recorded leaf verdict is faithfully
reachable in the single-trace instrumentation LTS `regInstrLTS`. -/
theorem instrReach_leafInv {Act : Type u} {Var : Type v} {M : CircuitMonitor Act Var} {k : ℕ}
    {T : Fin k → ωSequence Act} {ic : InstrConfig M k}
    (hreach : InstrReach (initInstrConfig M T) ic) : LeafInv T ic := by
  rw [instrReach_iff] at hreach
  induction hreach with
  | refl =>
    refine ⟨fun l i ↦ ⟨[], ?_⟩, fun l i v hleaf ↦ by simp at hleaf⟩
    simp only [initInstrConfig_mons, initInstrConfig_traces]
    exact .refl
  | tail _ hstep ih =>
    exact leafInv_step hstep ih

/-- Any leaf verdict recorded in a reachable circuit-monitor configuration is reachable in
`regInstrLTS` from that leaf's initial regular monitor on the corresponding trace. -/
theorem instrReach_leafVerdict {Act : Type u} {Var : Type v} {M : CircuitMonitor Act Var} {k : ℕ}
    {T : Fin k → ωSequence Act} {ic : InstrConfig M k}
    (hreach : InstrReach (initInstrConfig M T) ic)
    {l : LeafPos M} {i : Fin k} {v : Verdict} (hleaf : ic.cfg.getLeaf l i = some v) :
    ∃ t', (regInstrLTS Act Var).CanReach (l.initMon, T i) (.verdict v, t') :=
  (instrReach_leafInv hreach).2 l i v hleaf

private def GateSound {Act : Type u} {Var : Type v} {TraceVar : Type w} {k : ℕ}
    (T : Fin k → ωSequence Act) :
    (φ : Hyper1SHML Act Var TraceVar) → Config (syn φ) k → Prop
  | .existsTrace _ ψ, .bigOr val leaves =>
      (∀ i, leaves i = some .yes → ψ.Satisfies (T i)) ∧
      (∀ i, leaves i = some .no → ¬ ψ.Satisfies (T i)) ∧
      match val with
      | .verdict .yes => ∃ i : Fin k, ψ.Satisfies (T i)
      | .verdict .no => ∀ i : Fin k, ¬ ψ.Satisfies (T i)
      | .verdict .endV => True
      | .code j =>
          j.val.testBit k = false →
            ∀ i : Fin k, j.val.testBit i.val = false → ¬ ψ.Satisfies (T i)
  | .forallTrace _ ψ, .bigAnd val leaves =>
      (∀ i, leaves i = some .yes → ψ.Satisfies (T i)) ∧
      (∀ i, leaves i = some .no → ¬ ψ.Satisfies (T i)) ∧
      match val with
      | .verdict .yes => ∀ i : Fin k, ψ.Satisfies (T i)
      | .verdict .no => ∃ i : Fin k, ¬ ψ.Satisfies (T i)
      | .verdict .endV => True
      | .code j =>
          j.val.testBit k = false →
            ∀ i : Fin k, j.val.testBit i.val = false → ψ.Satisfies (T i)
  | .sup φ₁ φ₂, .or val s₁ s₂ =>
      GateSound T φ₁ s₁ ∧ GateSound T φ₂ s₂ ∧
      match val with
      | .verdict .yes => φ₁.SatisfiesTuple T ∨ φ₂.SatisfiesTuple T
      | .verdict .no => ¬ φ₁.SatisfiesTuple T ∧ ¬ φ₂.SatisfiesTuple T
      | .verdict .endV => True
      | .code j =>
          j.val.testBit 2 = false →
            (j.val.testBit 0 = false → ¬ φ₁.SatisfiesTuple T) ∧
            (j.val.testBit 1 = false → ¬ φ₂.SatisfiesTuple T)
  | .inf φ₁ φ₂, .and val s₁ s₂ =>
      GateSound T φ₁ s₁ ∧ GateSound T φ₂ s₂ ∧
      match val with
      | .verdict .yes => φ₁.SatisfiesTuple T ∧ φ₂.SatisfiesTuple T
      | .verdict .no => ¬ φ₁.SatisfiesTuple T ∨ ¬ φ₂.SatisfiesTuple T
      | .verdict .endV => True
      | .code j =>
          j.val.testBit 2 = false →
            (j.val.testBit 0 = false → φ₁.SatisfiesTuple T) ∧
            (j.val.testBit 1 = false → φ₂.SatisfiesTuple T)

private theorem gateSound_root_yes {Act : Type u} {Var : Type v} {TraceVar : Type w} {k : ℕ}
    {T : Fin k → ωSequence Act} {φ : Hyper1SHML Act Var TraceVar} {s : Config (syn φ) k}
    (hs : GateSound T φ s) (hroot : s.rootVerdict = some .yes) : φ.SatisfiesTuple T := by
  cases φ with
  | existsTrace π ψ =>
    rw [Hyper1SHML.satisfiesTuple_existsTrace_iff]
    cases s with
    | bigOr val leaves =>
      cases val with
      | code j =>
        have hnone := Config.rootVerdict_bigOr_code (m := regSyn ψ) j leaves
        exact absurd (hnone.symm.trans hroot) (by decide)
      | verdict v =>
        have hv := (Config.rootVerdict_bigOr_verdict (m := regSyn ψ) v leaves).symm.trans hroot
        cases Option.some.inj hv
        exact hs.2.2
  | forallTrace π ψ =>
    rw [Hyper1SHML.satisfiesTuple_forallTrace_iff]
    cases s with
    | bigAnd val leaves =>
      cases val with
      | code j =>
        have hnone := Config.rootVerdict_bigAnd_code (m := regSyn ψ) j leaves
        exact absurd (hnone.symm.trans hroot) (by decide)
      | verdict v =>
        have hv := (Config.rootVerdict_bigAnd_verdict (m := regSyn ψ) v leaves).symm.trans hroot
        cases Option.some.inj hv
        exact hs.2.2
  | sup φ₁ φ₂ =>
    rw [Hyper1SHML.satisfiesTuple_sup_iff]
    cases s with
    | or val s₁ s₂ =>
      cases val with
      | code j =>
        have hnone := Config.rootVerdict_or_code j s₁ s₂
        exact absurd (hnone.symm.trans hroot) (by decide)
      | verdict v =>
        have hv := (Config.rootVerdict_or_verdict v s₁ s₂).symm.trans hroot
        cases Option.some.inj hv
        exact hs.2.2
  | inf φ₁ φ₂ =>
    rw [Hyper1SHML.satisfiesTuple_inf_iff]
    cases s with
    | and val s₁ s₂ =>
      cases val with
      | code j =>
        have hnone := Config.rootVerdict_and_code j s₁ s₂
        exact absurd (hnone.symm.trans hroot) (by decide)
      | verdict v =>
        have hv := (Config.rootVerdict_and_verdict v s₁ s₂).symm.trans hroot
        cases Option.some.inj hv
        exact hs.2.2

private theorem gateSound_root_no {Act : Type u} {Var : Type v} {TraceVar : Type w} {k : ℕ}
    {T : Fin k → ωSequence Act} {φ : Hyper1SHML Act Var TraceVar} {s : Config (syn φ) k}
    (hs : GateSound T φ s) (hroot : s.rootVerdict = some .no) : ¬ φ.SatisfiesTuple T := by
  cases φ with
  | existsTrace π ψ =>
    rw [Hyper1SHML.satisfiesTuple_existsTrace_iff]
    cases s with
    | bigOr val leaves =>
      cases val with
      | code j =>
        have hnone := Config.rootVerdict_bigOr_code (m := regSyn ψ) j leaves
        exact absurd (hnone.symm.trans hroot) (by decide)
      | verdict v =>
        have hv := (Config.rootVerdict_bigOr_verdict (m := regSyn ψ) v leaves).symm.trans hroot
        cases Option.some.inj hv
        rintro ⟨i, hi⟩
        exact hs.2.2 i hi
  | forallTrace π ψ =>
    rw [Hyper1SHML.satisfiesTuple_forallTrace_iff]
    cases s with
    | bigAnd val leaves =>
      cases val with
      | code j =>
        have hnone := Config.rootVerdict_bigAnd_code (m := regSyn ψ) j leaves
        exact absurd (hnone.symm.trans hroot) (by decide)
      | verdict v =>
        have hv := (Config.rootVerdict_bigAnd_verdict (m := regSyn ψ) v leaves).symm.trans hroot
        cases Option.some.inj hv
        intro hsat
        rcases hs.2.2 with ⟨i, hi⟩
        exact hi (hsat i)
  | sup φ₁ φ₂ =>
    rw [Hyper1SHML.satisfiesTuple_sup_iff]
    cases s with
    | or val s₁ s₂ =>
      cases val with
      | code j =>
        have hnone := Config.rootVerdict_or_code j s₁ s₂
        exact absurd (hnone.symm.trans hroot) (by decide)
      | verdict v =>
        have hv := (Config.rootVerdict_or_verdict v s₁ s₂).symm.trans hroot
        cases Option.some.inj hv
        rintro (h₁ | h₂)
        · exact hs.2.2.1 h₁
        · exact hs.2.2.2 h₂
  | inf φ₁ φ₂ =>
    rw [Hyper1SHML.satisfiesTuple_inf_iff]
    cases s with
    | and val s₁ s₂ =>
      cases val with
      | code j =>
        have hnone := Config.rootVerdict_and_code j s₁ s₂
        exact absurd (hnone.symm.trans hroot) (by decide)
      | verdict v =>
        have hv := (Config.rootVerdict_and_verdict v s₁ s₂).symm.trans hroot
        cases Option.some.inj hv
        rintro ⟨h₁, h₂⟩
        rcases hs.2.2 with hn₁ | hn₂
        · exact hn₁ h₁
        · exact hn₂ h₂

private theorem gateSound_init {Act : Type u} {Var : Type v} {TraceVar : Type w} {k : ℕ}
    (T : Fin k → ωSequence Act) (φ : Hyper1SHML Act Var TraceVar) :
    GateSound T φ (Config.init (syn φ) k) := by
  induction φ with
  | existsTrace π ψ =>
    change GateSound T (.existsTrace π ψ) (Config.init (.bigOr (regSyn ψ)) k)
    rw [Config.init_bigOr]
    refine ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ i hbit ↦ ?_⟩
    rw [GateVal.testBit_initCode] at hbit
    simp [i.isLt] at hbit
  | forallTrace π ψ =>
    change GateSound T (.forallTrace π ψ) (Config.init (.bigAnd (regSyn ψ)) k)
    rw [Config.init_bigAnd]
    refine ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ i hbit ↦ ?_⟩
    rw [GateVal.testBit_initCode] at hbit
    simp [i.isLt] at hbit
  | sup φ₁ φ₂ ih₁ ih₂ =>
    change GateSound T (.sup φ₁ φ₂) (Config.init (.or (syn φ₁) (syn φ₂)) k)
    rw [Config.init_or]
    refine ⟨ih₁, ih₂, fun _ ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩⟩
    · rw [GateVal.testBit_initCode] at h0; simp at h0
    · rw [GateVal.testBit_initCode] at h1; simp at h1
  | inf φ₁ φ₂ ih₁ ih₂ =>
    change GateSound T (.inf φ₁ φ₂) (Config.init (.and (syn φ₁) (syn φ₂)) k)
    rw [Config.init_and]
    refine ⟨ih₁, ih₂, fun _ ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩⟩
    · rw [GateVal.testBit_initCode] at h0; simp at h0
    · rw [GateVal.testBit_initCode] at h1; simp at h1

private theorem gateSound_gateStep {Act : Type u} {Var : Type v} {TraceVar : Type w} {k : ℕ}
    {T : Fin k → ωSequence Act} {φ : Hyper1SHML Act Var TraceVar}
    {s s' : Config (syn φ) k} (hs : GateSound T φ s) (hstep : GateStep s s') :
    GateSound T φ s' := by
  induction φ with
  | existsTrace _ ψ =>
    cases hstep with
    | bigOr_yes i hi => exact ⟨hs.1, hs.2.1, ⟨i, hs.1 i hi⟩⟩
    | bigOr_no i hi =>
      refine ⟨hs.1, hs.2.1, fun hend r hr ↦ ?_⟩
      rw [GateVal.testBit_clearBit] at hend hr
      have hki : k ≠ i.val := Nat.ne_of_gt i.isLt
      simp only [hki, ↓reduceIte] at hend
      by_cases hri : r.val = i.val
      · have heq : r = i := Fin.ext hri
        subst heq
        exact hs.2.1 r hi
      · simp only [hri, ↓reduceIte] at hr
        exact hs.2.2 hend r hr
    | bigOr_end i _ =>
      refine ⟨hs.1, hs.2.1, fun hend ↦ ?_⟩
      rw [GateVal.testBit_clearBitEnd] at hend
      simp at hend
    | bigOr_zero h0 =>
      refine ⟨hs.1, hs.2.1, fun i ↦ ?_⟩
      have ⟨hlow, hend⟩ := (GateVal.val_eq_zero_iff _).mp h0
      exact hs.2.2 hend i (hlow i.val i.isLt)
    | bigOr_allEnd _ => exact ⟨hs.1, hs.2.1, trivial⟩
  | forallTrace _ ψ =>
    cases hstep with
    | bigAnd_no i hi => exact ⟨hs.1, hs.2.1, ⟨i, hs.2.1 i hi⟩⟩
    | bigAnd_yes i hi =>
      refine ⟨hs.1, hs.2.1, fun hend r hr ↦ ?_⟩
      rw [GateVal.testBit_clearBit] at hend hr
      have hki : k ≠ i.val := Nat.ne_of_gt i.isLt
      simp only [hki, ↓reduceIte] at hend
      by_cases hri : r.val = i.val
      · have heq : r = i := Fin.ext hri
        subst heq
        exact hs.1 r hi
      · simp only [hri, ↓reduceIte] at hr
        exact hs.2.2 hend r hr
    | bigAnd_end i _ =>
      refine ⟨hs.1, hs.2.1, fun hend ↦ ?_⟩
      rw [GateVal.testBit_clearBitEnd] at hend
      simp at hend
    | bigAnd_zero h0 =>
      refine ⟨hs.1, hs.2.1, fun i ↦ ?_⟩
      have ⟨hlow, hend⟩ := (GateVal.val_eq_zero_iff _).mp h0
      exact hs.2.2 hend i (hlow i.val i.isLt)
    | bigAnd_allEnd _ => exact ⟨hs.1, hs.2.1, trivial⟩
  | sup φ₁ φ₂ ih₁ ih₂ =>
    cases hstep with
    | or_yesL h1 => exact ⟨hs.1, hs.2.1, Or.inl (gateSound_root_yes hs.1 h1)⟩
    | or_yesR h2 => exact ⟨hs.1, hs.2.1, Or.inr (gateSound_root_yes hs.2.1 h2)⟩
    | or_noL h1 =>
      refine ⟨hs.1, hs.2.1, fun hend ↦ ?_⟩
      rw [GateVal.testBit_clearBit] at hend
      simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte] at hend
      refine ⟨fun _ ↦ gateSound_root_no hs.1 h1, fun h1b ↦ ?_⟩
      rw [GateVal.testBit_clearBit] at h1b
      simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h1b
      exact (hs.2.2 hend).2 h1b
    | or_noR h2 =>
      refine ⟨hs.1, hs.2.1, fun hend ↦ ?_⟩
      rw [GateVal.testBit_clearBit] at hend
      simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hend
      refine ⟨fun h0b ↦ ?_, fun _ ↦ gateSound_root_no hs.2.1 h2⟩
      rw [GateVal.testBit_clearBit] at h0b
      simp only [show (0 : ℕ) ≠ 1 by omega, ↓reduceIte] at h0b
      exact (hs.2.2 hend).1 h0b
    | or_endL _ =>
      refine ⟨hs.1, hs.2.1, fun hend ↦ ?_⟩
      rw [GateVal.testBit_clearBitEnd] at hend
      simp at hend
    | or_endR _ =>
      refine ⟨hs.1, hs.2.1, fun hend ↦ ?_⟩
      rw [GateVal.testBit_clearBitEnd] at hend
      simp at hend
    | or_zero h0 =>
      have ⟨hlow, hend⟩ := (GateVal.val_eq_zero_iff (ℓ := 2) _).mp h0
      exact ⟨hs.1, hs.2.1,
        ⟨(hs.2.2 hend).1 (hlow 0 (by omega)), (hs.2.2 hend).2 (hlow 1 (by omega))⟩⟩
    | or_allEnd _ => exact ⟨hs.1, hs.2.1, trivial⟩
    | or_left hsub => exact ⟨ih₁ hs.1 hsub, hs.2.1, hs.2.2⟩
    | or_right hsub => exact ⟨hs.1, ih₂ hs.2.1 hsub, hs.2.2⟩
  | inf φ₁ φ₂ ih₁ ih₂ =>
    cases hstep with
    | and_noL h1 => exact ⟨hs.1, hs.2.1, Or.inl (gateSound_root_no hs.1 h1)⟩
    | and_noR h2 => exact ⟨hs.1, hs.2.1, Or.inr (gateSound_root_no hs.2.1 h2)⟩
    | and_yesL h1 =>
      refine ⟨hs.1, hs.2.1, fun hend ↦ ?_⟩
      rw [GateVal.testBit_clearBit] at hend
      simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte] at hend
      refine ⟨fun _ ↦ gateSound_root_yes hs.1 h1, fun h1b ↦ ?_⟩
      rw [GateVal.testBit_clearBit] at h1b
      simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h1b
      exact (hs.2.2 hend).2 h1b
    | and_yesR h2 =>
      refine ⟨hs.1, hs.2.1, fun hend ↦ ?_⟩
      rw [GateVal.testBit_clearBit] at hend
      simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hend
      refine ⟨fun h0b ↦ ?_, fun _ ↦ gateSound_root_yes hs.2.1 h2⟩
      rw [GateVal.testBit_clearBit] at h0b
      simp only [show (0 : ℕ) ≠ 1 by omega, ↓reduceIte] at h0b
      exact (hs.2.2 hend).1 h0b
    | and_endL _ =>
      refine ⟨hs.1, hs.2.1, fun hend ↦ ?_⟩
      rw [GateVal.testBit_clearBitEnd] at hend
      simp at hend
    | and_endR _ =>
      refine ⟨hs.1, hs.2.1, fun hend ↦ ?_⟩
      rw [GateVal.testBit_clearBitEnd] at hend
      simp at hend
    | and_zero h0 =>
      have ⟨hlow, hend⟩ := (GateVal.val_eq_zero_iff (ℓ := 2) _).mp h0
      exact ⟨hs.1, hs.2.1,
        ⟨(hs.2.2 hend).1 (hlow 0 (by omega)), (hs.2.2 hend).2 (hlow 1 (by omega))⟩⟩
    | and_allEnd _ => exact ⟨hs.1, hs.2.1, trivial⟩
    | and_left hsub => exact ⟨ih₁ hs.1 hsub, hs.2.1, hs.2.2⟩
    | and_right hsub => exact ⟨hs.1, ih₂ hs.2.1 hsub, hs.2.2⟩

private theorem gateSound_setLeaf {Act : Type u} {Var : Type v} {TraceVar : Type w} {k : ℕ}
    {T : Fin k → ωSequence Act} {φ : Hyper1SHML Act Var TraceVar}
    (hclosed : φ.IsClosed) {s : Config (syn φ) k} (hs : GateSound T φ s)
    (l : LeafPos (syn φ)) (i : Fin k) (v : Verdict)
    (hreach : ∃ t', (regInstrLTS Act Var).CanReach (l.initMon, T i) (.verdict v, t')) :
    GateSound T φ (s.setLeaf l i v) := by
  induction φ with
  | existsTrace π ψ =>
    cases s with
    | bigOr val leaves =>
      cases l
      change ∃ t', (regInstrLTS Act Var).CanReach
        ((LeafPos.hereOr (m := regSyn ψ)).initMon, T i) (.verdict v, t') at hreach
      rw [LeafPos.initMon_hereOr] at hreach
      change GateSound T (.existsTrace π ψ)
        ((Config.bigOr (m := regSyn ψ) val leaves).setLeaf .hereOr i v)
      rw [Config.setLeaf_bigOr]
      have hψ : ψ.IsClosed := (Hyper1SHML.isClosed_existsTrace_iff _ _).mp hclosed
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, hs.2.2⟩
      · by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, Option.some.injEq] at hj
          subst hj
          rcases hreach with ⟨t', htr⟩
          exact False.elim (regSyn_never_accepts ψ (T j) t' htr)
        · simp only [hji, ↓reduceIte] at hj
          exact hs.1 j hj
      · by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, Option.some.injEq] at hj
          subst hj
          rcases hreach with ⟨t', htr⟩
          exact regSyn_sound_reject hψ htr
        · simp only [hji, ↓reduceIte] at hj
          exact hs.2.1 j hj
  | forallTrace π ψ =>
    cases s with
    | bigAnd val leaves =>
      cases l
      change ∃ t', (regInstrLTS Act Var).CanReach
        ((LeafPos.hereAnd (m := regSyn ψ)).initMon, T i) (.verdict v, t') at hreach
      rw [LeafPos.initMon_hereAnd] at hreach
      change GateSound T (.forallTrace π ψ)
        ((Config.bigAnd (m := regSyn ψ) val leaves).setLeaf .hereAnd i v)
      rw [Config.setLeaf_bigAnd]
      have hψ : ψ.IsClosed := (Hyper1SHML.isClosed_forallTrace_iff _ _).mp hclosed
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, hs.2.2⟩
      · by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, Option.some.injEq] at hj
          subst hj
          rcases hreach with ⟨t', htr⟩
          exact False.elim (regSyn_never_accepts ψ (T j) t' htr)
        · simp only [hji, ↓reduceIte] at hj
          exact hs.1 j hj
      · by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, Option.some.injEq] at hj
          subst hj
          rcases hreach with ⟨t', htr⟩
          exact regSyn_sound_reject hψ htr
        · simp only [hji, ↓reduceIte] at hj
          exact hs.2.1 j hj
  | sup φ₁ φ₂ ih₁ ih₂ =>
    cases s with
    | or val s₁ s₂ =>
      have ⟨hc₁, hc₂⟩ := (Hyper1SHML.isClosed_sup_iff _ _).mp hclosed
      cases l with
      | orLeft l₁ =>
        change ∃ t', (regInstrLTS Act Var).CanReach
          ((LeafPos.orLeft (M₂ := syn φ₂) l₁).initMon, T i) (.verdict v, t') at hreach
        rw [LeafPos.initMon_orLeft] at hreach
        change GateSound T (.sup φ₁ φ₂) ((Config.or val s₁ s₂).setLeaf (.orLeft l₁) i v)
        rw [Config.setLeaf_orLeft]
        exact ⟨ih₁ hc₁ hs.1 l₁ hreach, hs.2.1, hs.2.2⟩
      | orRight l₂ =>
        change ∃ t', (regInstrLTS Act Var).CanReach
          ((LeafPos.orRight (M₁ := syn φ₁) l₂).initMon, T i) (.verdict v, t') at hreach
        rw [LeafPos.initMon_orRight] at hreach
        change GateSound T (.sup φ₁ φ₂) ((Config.or val s₁ s₂).setLeaf (.orRight l₂) i v)
        rw [Config.setLeaf_orRight]
        exact ⟨hs.1, ih₂ hc₂ hs.2.1 l₂ hreach, hs.2.2⟩
  | inf φ₁ φ₂ ih₁ ih₂ =>
    cases s with
    | and val s₁ s₂ =>
      have ⟨hc₁, hc₂⟩ := (Hyper1SHML.isClosed_inf_iff _ _).mp hclosed
      cases l with
      | andLeft l₁ =>
        change ∃ t', (regInstrLTS Act Var).CanReach
          ((LeafPos.andLeft (M₂ := syn φ₂) l₁).initMon, T i) (.verdict v, t') at hreach
        rw [LeafPos.initMon_andLeft] at hreach
        change GateSound T (.inf φ₁ φ₂) ((Config.and val s₁ s₂).setLeaf (.andLeft l₁) i v)
        rw [Config.setLeaf_andLeft]
        exact ⟨ih₁ hc₁ hs.1 l₁ hreach, hs.2.1, hs.2.2⟩
      | andRight l₂ =>
        change ∃ t', (regInstrLTS Act Var).CanReach
          ((LeafPos.andRight (M₁ := syn φ₁) l₂).initMon, T i) (.verdict v, t') at hreach
        rw [LeafPos.initMon_andRight] at hreach
        change GateSound T (.inf φ₁ φ₂) ((Config.and val s₁ s₂).setLeaf (.andRight l₂) i v)
        rw [Config.setLeaf_andRight]
        exact ⟨hs.1, ih₂ hc₂ hs.2.1 l₂ hreach, hs.2.2⟩

private theorem gateSound_instrStep {Act : Type u} {Var : Type v} {TraceVar : Type w} {k : ℕ}
    {T : Fin k → ωSequence Act} {φ : Hyper1SHML Act Var TraceVar} (hclosed : φ.IsClosed)
    {ic ic' : InstrConfig (syn φ) k} (hstep : InstrStep ic ic')
    (hinv : LeafInv T ic) (hs : GateSound T φ ic.cfg) : GateSound T φ ic'.cfg := by
  induction hstep with
  | tau _ _ _ _ => exact hs
  | syncAct _ _ _ _ => exact hs
  | gate _ hgate => exact gateSound_gateStep hs hgate
  | verdictProp ic₁ l i v hsub _ hmon _ =>
    have hinv' := leafInv_step hsub hinv
    exact gateSound_setLeaf hclosed hs l i v ⟨ic₁.traces i, hmon ▸ hinv'.1 l i⟩

/-- Tuple soundness of `Syn(φ)` for every closed `φ ∈ Hyper¹-sHML` (Proposition 1,
`main.tex:587-588`). -/
theorem syn_sound_tuple {Act : Type u} {Var : Type v} {TraceVar : Type w}
    {φ : Hyper1SHML Act Var TraceVar} (hclosed : φ.IsClosed) :
    (syn φ).IsSoundTuple φ := by
  rw [CircuitMonitor.isSoundTuple_iff]
  intro k T
  have hsound_reach : ∀ ic : InstrConfig (syn φ) k,
      InstrReach (initInstrConfig (syn φ) T) ic → GateSound T φ ic.cfg := by
    intro ic hreach
    rw [instrReach_iff] at hreach
    induction hreach with
    | refl =>
      rw [initInstrConfig_cfg]
      exact gateSound_init T φ
    | @tail ic₁ ic₂ hpre hstep ih =>
      exact gateSound_instrStep hclosed hstep
        (instrReach_leafInv (instrReach_iff.mpr hpre)) ih
  constructor
  · intro hacc
    rw [CircuitMonitor.accepts_iff] at hacc
    rcases hacc with ⟨ic, hreach, hroot⟩
    exact gateSound_root_yes (hsound_reach ic hreach) hroot
  · intro hrej
    rw [CircuitMonitor.rejects_iff] at hrej
    rcases hrej with ⟨ic, hreach, hroot⟩
    exact gateSound_root_no (hsound_reach ic hreach) hroot

/-- Soundness of `Syn(φ)` over finite sets of infinite traces (Proposition 1,
`main.tex:587-588`). -/
theorem syn_sound {Act : Type u} {Var : Type v} {TraceVar : Type w}
    {φ : Hyper1SHML Act Var TraceVar} (hclosed : φ.IsClosed) :
    (syn φ).IsSound φ :=
  CircuitMonitor.isSound_of_isSoundTuple (syn_sound_tuple hclosed)

/-! ### 2. Appendix Lemma 1 (`main.tex:639-659`): Synchronous Composition and Counterexample -/

/-- Combine regular-monitor vectors `ms₁` (for `M₁`) and `ms₂` (for `M₂`) into a monitor vector
for `M₁ ∨ M₂` (`m⃗₁₂ = m⃗₁ ∪ m⃗₂`, `main.tex:650`). -/
def combineOrMons {Act : Type u} {Var : Type v} {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ}
    (ms₁ : LeafPos M₁ → Fin k → RegMon Act Var) (ms₂ : LeafPos M₂ → Fin k → RegMon Act Var) :
    LeafPos (.or M₁ M₂) → Fin k → RegMon Act Var
  | .orLeft l₁, i => ms₁ l₁ i
  | .orRight l₂, i => ms₂ l₂ i

/-- Combine regular-monitor vectors `ms₁` (for `M₁`) and `ms₂` (for `M₂`) into a monitor vector
for `M₁ ∧ M₂` (`m⃗₁₂ = m⃗₁ ∪ m⃗₂`, `main.tex:650`). -/
def combineAndMons {Act : Type u} {Var : Type v} {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ}
    (ms₁ : LeafPos M₁ → Fin k → RegMon Act Var) (ms₂ : LeafPos M₂ → Fin k → RegMon Act Var) :
    LeafPos (.and M₁ M₂) → Fin k → RegMon Act Var
  | .andLeft l₁, i => ms₁ l₁ i
  | .andRight l₂, i => ms₂ l₂ i

/-- Appendix Lemma 1 (`main.tex:639-659`, disjunction part, exact synchronous trace-step
formulation proved at `main.tex:656-658`): if all leaf monitors of `M₁` and all leaf monitors of
`M₂` assigned to trace `i` take a synchronous `a`-transition on `T i`, then `M₁ ∨ M₂` takes the
combined single `InstrStep.syncAct` transition. -/
theorem appendix_lemma_sync_or {Act : Type u} {Var : Type v}
    {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ} (rootVal : GateVal 2)
    (s₁ : Config M₁ k) (s₂ : Config M₂ k)
    (ms₁ : LeafPos M₁ → Fin k → RegMon Act Var) (ms₂ : LeafPos M₂ → Fin k → RegMon Act Var)
    (T : Fin k → ωSequence Act) (i : Fin k) (a : Act)
    (ms₁' : LeafPos M₁ → RegMon Act Var) (ms₂' : LeafPos M₂ → RegMon Act Var)
    (h₁ : ∀ l₁ : LeafPos M₁, RegInstrStep (ms₁ l₁ i, T i) (.act a) (ms₁' l₁, (T i).tail))
    (h₂ : ∀ l₂ : LeafPos M₂, RegInstrStep (ms₂ l₂ i, T i) (.act a) (ms₂' l₂, (T i).tail)) :
    InstrStep
      ⟨Config.or rootVal s₁ s₂, combineOrMons ms₁ ms₂, T⟩
      ⟨Config.or rootVal s₁ s₂,
        combineOrMons (updateTraceMons ms₁ i ms₁') (updateTraceMons ms₂ i ms₂'),
        updateTrace T i (T i).tail⟩ := by
  have hstep := InstrStep.syncAct
    ⟨Config.or rootVal s₁ s₂, combineOrMons ms₁ ms₂, T⟩ i a
    (fun l ↦ match l with | .orLeft l₁ => ms₁' l₁ | .orRight l₂ => ms₂' l₂)
    (fun l ↦ by
      cases l with
      | orLeft l₁ => exact h₁ l₁
      | orRight l₂ => exact h₂ l₂)
  have heq :
      updateTraceMons (combineOrMons ms₁ ms₂) i
        (fun l ↦ match l with | .orLeft l₁ => ms₁' l₁ | .orRight l₂ => ms₂' l₂) =
      combineOrMons (updateTraceMons ms₁ i ms₁') (updateTraceMons ms₂ i ms₂') := by
    funext l j
    cases l with
    | orLeft l₁ =>
      by_cases hji : j = i
      · subst hji; simp [combineOrMons]
      · simp [updateTraceMons_ne _ hji, combineOrMons]
    | orRight l₂ =>
      by_cases hji : j = i
      · subst hji; simp [combineOrMons]
      · simp [updateTraceMons_ne _ hji, combineOrMons]
  simpa only [heq] using hstep

/-- Appendix Lemma 1 (`main.tex:639-659`, conjunction part, exact synchronous trace-step
formulation proved at `main.tex:656-658`). -/
theorem appendix_lemma_sync_and {Act : Type u} {Var : Type v}
    {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ} (rootVal : GateVal 2)
    (s₁ : Config M₁ k) (s₂ : Config M₂ k)
    (ms₁ : LeafPos M₁ → Fin k → RegMon Act Var) (ms₂ : LeafPos M₂ → Fin k → RegMon Act Var)
    (T : Fin k → ωSequence Act) (i : Fin k) (a : Act)
    (ms₁' : LeafPos M₁ → RegMon Act Var) (ms₂' : LeafPos M₂ → RegMon Act Var)
    (h₁ : ∀ l₁ : LeafPos M₁, RegInstrStep (ms₁ l₁ i, T i) (.act a) (ms₁' l₁, (T i).tail))
    (h₂ : ∀ l₂ : LeafPos M₂, RegInstrStep (ms₂ l₂ i, T i) (.act a) (ms₂' l₂, (T i).tail)) :
    InstrStep
      ⟨Config.and rootVal s₁ s₂, combineAndMons ms₁ ms₂, T⟩
      ⟨Config.and rootVal s₁ s₂,
        combineAndMons (updateTraceMons ms₁ i ms₁') (updateTraceMons ms₂ i ms₂'),
        updateTrace T i (T i).tail⟩ := by
  have hstep := InstrStep.syncAct
    ⟨Config.and rootVal s₁ s₂, combineAndMons ms₁ ms₂, T⟩ i a
    (fun l ↦ match l with | .andLeft l₁ => ms₁' l₁ | .andRight l₂ => ms₂' l₂)
    (fun l ↦ by
      cases l with
      | andLeft l₁ => exact h₁ l₁
      | andRight l₂ => exact h₂ l₂)
  have heq :
      updateTraceMons (combineAndMons ms₁ ms₂) i
        (fun l ↦ match l with | .andLeft l₁ => ms₁' l₁ | .andRight l₂ => ms₂' l₂) =
      combineAndMons (updateTraceMons ms₁ i ms₁') (updateTraceMons ms₂ i ms₂') := by
    funext l j
    cases l with
    | andLeft l₁ =>
      by_cases hji : j = i
      · subst hji; simp [combineAndMons]
      · simp [updateTraceMons_ne _ hji, combineAndMons]
    | andRight l₂ =>
      by_cases hji : j = i
      · subst hji; simp [combineAndMons]
      · simp [updateTraceMons_ne _ hji, combineAndMons]
  simpa only [heq] using hstep

private theorem not_instrStep_or_both_changed {Act : Type u} {Var : Type v}
    {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ}
    {rootVal rootVal' : GateVal 2} {s₁ s₁' : Config M₁ k} {s₂ s₂' : Config M₂ k}
    {ms₁ ms₁' : LeafPos M₁ → Fin k → RegMon Act Var}
    {ms₂ ms₂' : LeafPos M₂ → Fin k → RegMon Act Var}
    {T T' : Fin k → ωSequence Act} (h1 : s₁ ≠ s₁') (h2 : s₂ ≠ s₂') :
    ¬ InstrStep
        ⟨Config.or rootVal s₁ s₂, combineOrMons ms₁ ms₂, T⟩
        ⟨Config.or rootVal' s₁' s₂', combineOrMons ms₁' ms₂', T'⟩ := by
  intro hstep
  generalize ha : (⟨Config.or rootVal s₁ s₂, combineOrMons ms₁ ms₂, T⟩ :
      InstrConfig (.or M₁ M₂) k) = ic at hstep
  generalize hb : (⟨Config.or rootVal' s₁' s₂', combineOrMons ms₁' ms₂', T'⟩ :
      InstrConfig (.or M₁ M₂) k) = ic' at hstep
  cases hstep with
  | tau _ _ _ _ =>
    have hcfg := congrArg InstrConfig.cfg hb
    dsimp only at hcfg
    rw [← ha] at hcfg
    cases hcfg
    exact h1 rfl
  | syncAct _ _ _ _ =>
    have hcfg := congrArg InstrConfig.cfg hb
    dsimp only at hcfg
    rw [← ha] at hcfg
    cases hcfg
    exact h1 rfl
  | gate cfg' hgate =>
    have hcfg := congrArg InstrConfig.cfg hb
    dsimp only at hcfg
    rw [← ha] at hgate
    rw [← hcfg] at hgate
    cases hgate with
    | or_left _ => exact h2 rfl
    | or_right _ => exact h1 rfl
    | or_yesL _ | or_yesR _ | or_noL _ | or_noR _ | or_endL _ | or_endR _
    | or_zero _ | or_allEnd _ => exact h1 rfl
  | verdictProp _ l i v _ _ _ =>
    have hcfg := congrArg InstrConfig.cfg hb
    dsimp only at hcfg
    rw [← ha] at hcfg
    cases l with
    | orLeft l₁ =>
      rw [Config.setLeaf_orLeft] at hcfg
      cases hcfg
      exact h2 rfl
    | orRight l₂ =>
      rw [Config.setLeaf_orRight] at hcfg
      cases hcfg
      exact h1 rfl

private theorem not_instrStep_and_both_changed {Act : Type u} {Var : Type v}
    {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ}
    {rootVal rootVal' : GateVal 2} {s₁ s₁' : Config M₁ k} {s₂ s₂' : Config M₂ k}
    {ms₁ ms₁' : LeafPos M₁ → Fin k → RegMon Act Var}
    {ms₂ ms₂' : LeafPos M₂ → Fin k → RegMon Act Var}
    {T T' : Fin k → ωSequence Act} (h1 : s₁ ≠ s₁') (h2 : s₂ ≠ s₂') :
    ¬ InstrStep
        ⟨Config.and rootVal s₁ s₂, combineAndMons ms₁ ms₂, T⟩
        ⟨Config.and rootVal' s₁' s₂', combineAndMons ms₁' ms₂', T'⟩ := by
  intro hstep
  generalize ha : (⟨Config.and rootVal s₁ s₂, combineAndMons ms₁ ms₂, T⟩ :
      InstrConfig (.and M₁ M₂) k) = ic at hstep
  generalize hb : (⟨Config.and rootVal' s₁' s₂', combineAndMons ms₁' ms₂', T'⟩ :
      InstrConfig (.and M₁ M₂) k) = ic' at hstep
  cases hstep with
  | tau _ _ _ _ =>
    have hcfg := congrArg InstrConfig.cfg hb
    dsimp only at hcfg
    rw [← ha] at hcfg
    cases hcfg
    exact h1 rfl
  | syncAct _ _ _ _ =>
    have hcfg := congrArg InstrConfig.cfg hb
    dsimp only at hcfg
    rw [← ha] at hcfg
    cases hcfg
    exact h1 rfl
  | gate cfg' hgate =>
    have hcfg := congrArg InstrConfig.cfg hb
    dsimp only at hcfg
    rw [← ha] at hgate
    rw [← hcfg] at hgate
    cases hgate with
    | and_left _ => exact h2 rfl
    | and_right _ => exact h1 rfl
    | and_noL _ | and_noR _ | and_yesL _ | and_yesR _ | and_endL _ | and_endR _
    | and_zero _ | and_allEnd _ => exact h1 rfl
  | verdictProp _ l i v _ _ _ =>
    have hcfg := congrArg InstrConfig.cfg hb
    dsimp only at hcfg
    rw [← ha] at hcfg
    cases l with
    | andLeft l₁ =>
      rw [Config.setLeaf_andLeft] at hcfg
      cases hcfg
      exact h2 rfl
    | andRight l₂ =>
      rw [Config.setLeaf_andRight] at hcfg
      cases hcfg
      exact h1 rfl

/-- Counterexample showing that the literal unrestricted single-step statement of Appendix Lemma 1
(`main.tex:639-651`) fails if the two premise transitions are not restricted to synchronous
trace-action steps (`InstrStep.syncAct`): two single `InstrStep.gate` updates (`s₁ → s₁'` and
`s₂ → s₂'` with `s₁' ≠ s₁` and `s₂' ≠ s₂`) cannot happen in a single `InstrStep` of `M₁ ∨ M₂`
or `M₁ ∧ M₂`, because each single gate update alters at most one child configuration. -/
theorem appendix_lemma_unrestricted_counterexample :
    ∃ (M₁ M₂ : CircuitMonitor TwoAct Unit)
      (s₁ s₁' : Config M₁ 1) (s₂ s₂' : Config M₂ 1)
      (ms₁ : LeafPos M₁ → Fin 1 → RegMon TwoAct Unit)
      (ms₂ : LeafPos M₂ → Fin 1 → RegMon TwoAct Unit)
      (T : Fin 1 → ωSequence TwoAct),
      InstrStep ⟨s₁, ms₁, T⟩ ⟨s₁', ms₁, T⟩ ∧
      InstrStep ⟨s₂, ms₂, T⟩ ⟨s₂', ms₂, T⟩ ∧
      (∀ rootVal rootVal' : GateVal 2,
        ¬ InstrStep
            ⟨Config.or rootVal s₁ s₂, combineOrMons ms₁ ms₂, T⟩
            ⟨Config.or rootVal' s₁' s₂', combineOrMons ms₁ ms₂, T⟩) ∧
      (∀ rootVal rootVal' : GateVal 2,
        ¬ InstrStep
            ⟨Config.and rootVal s₁ s₂, combineAndMons ms₁ ms₂, T⟩
            ⟨Config.and rootVal' s₁' s₂', combineAndMons ms₁ ms₂, T⟩) := by
  let M : CircuitMonitor TwoAct Unit := .bigAnd (.verdict .no)
  let s : Config M 1 := .bigAnd (.code (GateVal.initCode 1)) (fun _ ↦ some .no)
  let s' : Config M 1 := .bigAnd (.verdict .no) (fun _ ↦ some .no)
  let ms : LeafPos M → Fin 1 → RegMon TwoAct Unit := fun _ _ ↦ .verdict .no
  let T : Fin 1 → ωSequence TwoAct := fun _ ↦ ωSequence.const .a
  have hstep : InstrStep ⟨s, ms, T⟩ ⟨s', ms, T⟩ :=
    InstrStep.gate ⟨s, ms, T⟩ s' (GateStep.bigAnd_no ⟨0, by omega⟩ rfl)
  have hne : s ≠ s' := by
    intro heq
    have hroot := congrArg Config.rootVerdict heq
    simp [s, s'] at hroot
  exact ⟨M, M, s, s', s, s', ms, ms, T, hstep, hstep,
    fun _ _ ↦ not_instrStep_or_both_changed hne hne,
    fun _ _ ↦ not_instrStep_and_both_changed hne hne⟩

end Papers.arxiv_2202_11570
