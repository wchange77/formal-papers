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

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise

/-!
# Trace-Permutation Invariance of Circuit Monitors

Establishes that the operational semantics of `Cmon` circuit monitors (`GateStep` and `InstrStep`)
is equivariant under arbitrary permutations `σ : Fin k ≃ Fin k` of the trace indices. As a
corollary, acceptance (`AcceptsFinset`) and rejection (`RejectsFinset`) over a finite set of
infinite traces `T : Finset (Cslib.ωSequence Act)` are independent of the chosen enumeration of
`T` (`main.tex:336, 566-573`).

## Main definitions

- `Papers.arxiv_2202_11570.Config.permuteCode` and `Papers.arxiv_2202_11570.Config.permute`:
  Reindexing pending gate bitmasks and configurations along `σ : Fin k ≃ Fin k`.
- `Papers.arxiv_2202_11570.InstrConfig.permute`: Reindexing instrumented configurations along `σ`.

## Main results

- `Papers.arxiv_2202_11570.gateStep_permute` and `Papers.arxiv_2202_11570.instrStep_permute`:
  Equivariance of gate updates and circuit instrumentation steps under trace permutations.
- `Papers.arxiv_2202_11570.CircuitMonitor.accepts_comp_equiv` and
  `Papers.arxiv_2202_11570.CircuitMonitor.rejects_comp_equiv`: Permutation invariance of tuple
  acceptance and rejection.
- `Papers.arxiv_2202_11570.CircuitMonitor.acceptsFinset_iff_forall` and
  `Papers.arxiv_2202_11570.CircuitMonitor.rejectsFinset_iff_forall`: Enumeration independence
  of finite-set acceptance and rejection.
-/

public section

namespace Papers.arxiv_2202_11570

open Cslib

universe u v

namespace Config

variable {Act : Type u} {Var : Type v}

private def foldBits {k : ℕ} (f : Fin k → Bool) : List (Fin k) → ℕ → ℕ
  | [], acc => acc
  | i :: is, acc => foldBits f is (if f i then acc ||| 2 ^ i.val else acc)

private theorem foldBits_lt {k : ℕ} (f : Fin k → Bool) (l : List (Fin k)) {acc : ℕ}
    (hacc : acc < 2 ^ (k + 1)) : foldBits f l acc < 2 ^ (k + 1) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons i is ih =>
    apply ih
    split_ifs
    · exact Nat.or_lt_two_pow hacc
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_of_lt i.isLt))
    · exact hacc

private theorem testBit_foldBits {k : ℕ} (f : Fin k → Bool) (l : List (Fin k))
    (acc m : ℕ) :
    (foldBits f l acc).testBit m =
      (acc.testBit m || (l.any fun i ↦ decide (i.val = m) && f i)) := by
  induction l generalizing acc with
  | nil => simp [foldBits]
  | cons i is ih =>
    simp only [foldBits, ih, List.any_cons]
    split_ifs with hfi
    · rw [Nat.testBit_lor, Nat.testBit_two_pow, hfi]
      simp [Bool.or_assoc]
    · simp [hfi]

/-- Reindex the bits of a pending `k`-ary code `j` along a permutation `σ : Fin k ≃ Fin k`
(bit `i` of the output equals bit `σ i` of `j`, preserving the `end`-flag bit `k`). -/
def permuteCode {k : ℕ} (σ : Fin k ≃ Fin k) (j : Fin (2 ^ (k + 1))) :
    Fin (2 ^ (k + 1)) :=
  ⟨foldBits (fun i : Fin k ↦ j.val.testBit (σ i).val) (List.finRange k)
      (if j.val.testBit k then 2 ^ k else 0),
    foldBits_lt _ _ (by
      split_ifs
      · exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
      · exact Nat.two_pow_pos (k + 1))⟩

/-- Bit characterization of `permuteCode σ j`. -/
theorem testBit_permuteCode {k : ℕ} (σ : Fin k ≃ Fin k) (j : Fin (2 ^ (k + 1))) (m : ℕ) :
    (permuteCode σ j).val.testBit m =
      if h : m < k then j.val.testBit (σ ⟨m, h⟩).val
      else if m = k then j.val.testBit k
      else false := by
  simp only [permuteCode, testBit_foldBits]
  have hany :
      ((List.finRange k).any fun i : Fin k ↦ decide (i.val = m) && j.val.testBit (σ i).val) =
        if h : m < k then j.val.testBit (σ ⟨m, h⟩).val else false := by
    by_cases hm : m < k
    · simp only [hm, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨i, rfl, hi⟩
        exact hi
      · intro hi
        exact ⟨⟨m, hm⟩, rfl, hi⟩
    · simp only [hm, ↓reduceDIte]
      apply Bool.eq_false_iff.mpr
      intro h
      rw [List.any_eq_true] at h
      rcases h with ⟨i, _, hi⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hm (hi.1 ▸ i.isLt)
  rw [hany]
  by_cases hm : m < k
  · have hkm : k ≠ m := by omega
    simp only [hm, ↓reduceDIte]
    split_ifs <;> simp [hkm]
  · by_cases hmk : m = k
    · subst hmk
      simp only [hm, ↓reduceDIte, ↓reduceIte, Bool.or_false]
      split_ifs with hbit <;> simp [hbit]
    · have hkm : k ≠ m := fun h ↦ hmk h.symm
      simp only [hm, ↓reduceDIte, hmk, ↓reduceIte, Bool.or_false]
      split_ifs <;> simp [hkm]

/-- Permuting `GateVal.initCode k` leaves it unchanged. -/
theorem permuteCode_initCode {k : ℕ} (σ : Fin k ≃ Fin k) :
    permuteCode σ (GateVal.initCode k) = GateVal.initCode k := by
  ext
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < k
  · simp [testBit_permuteCode, GateVal.testBit_initCode, hm, (σ ⟨m, hm⟩).isLt]
  · by_cases hmk : m = k
    · subst hmk; simp [testBit_permuteCode, GateVal.testBit_initCode]
    · simp [testBit_permuteCode, GateVal.testBit_initCode, hm, hmk]

/-- Permuting a code commutes with `clearBit`. -/
theorem permuteCode_clearBit {k : ℕ} (σ : Fin k ≃ Fin k) (j : Fin (2 ^ (k + 1))) (i : Fin k) :
    permuteCode σ (GateVal.clearBit j (σ i)) = GateVal.clearBit (permuteCode σ j) i := by
  ext
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < k
  · simp only [testBit_permuteCode, GateVal.testBit_clearBit, hm, ↓reduceDIte]
    by_cases hmi : m = i.val
    · subst hmi
      have heq : (⟨i.val, hm⟩ : Fin k) = i := rfl
      simp [heq]
    · have hne : (σ ⟨m, hm⟩).val ≠ (σ i).val := by
        intro hval
        exact hmi (congrArg Fin.val (σ.injective (Fin.ext hval)))
      simp [hmi, hne]
  · have hmi : m ≠ i.val := fun h ↦ hm (h ▸ i.isLt)
    by_cases hmk : m = k
    · subst hmk
      have hmi' : m ≠ (σ i).val := Nat.ne_of_gt (σ i).isLt
      simp [testBit_permuteCode, GateVal.testBit_clearBit, hmi, hmi']
    · simp [testBit_permuteCode, GateVal.testBit_clearBit, hm, hmk]

/-- Permuting a code commutes with `clearBitEnd`. -/
theorem permuteCode_clearBitEnd {k : ℕ} (σ : Fin k ≃ Fin k) (j : Fin (2 ^ (k + 1))) (i : Fin k) :
    permuteCode σ (GateVal.clearBitEnd j (σ i)) = GateVal.clearBitEnd (permuteCode σ j) i := by
  ext
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < k
  · have hmk : m ≠ k := by omega
    have hσk : (σ ⟨m, hm⟩).val ≠ k := Nat.ne_of_lt (σ ⟨m, hm⟩).isLt
    simp only [testBit_permuteCode, GateVal.testBit_clearBitEnd, hm, ↓reduceDIte, hmk, ↓reduceIte,
      hσk]
    by_cases hmi : m = i.val
    · subst hmi
      have heq : (⟨i.val, hm⟩ : Fin k) = i := rfl
      simp [heq]
    · have hne : (σ ⟨m, hm⟩).val ≠ (σ i).val := by
        intro hval
        exact hmi (congrArg Fin.val (σ.injective (Fin.ext hval)))
      simp [hmi, hne]
  · by_cases hmk : m = k
    · subst hmk
      simp [testBit_permuteCode, GateVal.testBit_clearBitEnd]
    · simp [testBit_permuteCode, GateVal.testBit_clearBitEnd, hm, hmk]

/-- Permuting a code preserves equality with `0`. -/
theorem permuteCode_eq_zero_iff {k : ℕ} (σ : Fin k ≃ Fin k) (j : Fin (2 ^ (k + 1))) :
    (permuteCode σ j).val = 0 ↔ j.val = 0 := by
  rw [GateVal.val_eq_zero_iff, GateVal.val_eq_zero_iff]
  constructor
  · rintro ⟨hlow, hend⟩
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · have h := hlow (σ.symm ⟨m, hm⟩).val (σ.symm ⟨m, hm⟩).isLt
      rw [testBit_permuteCode] at h
      simpa [(σ.symm ⟨m, hm⟩).isLt] using h
    · rw [testBit_permuteCode] at hend
      simpa using hend
  · rintro ⟨hlow, hend⟩
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [testBit_permuteCode]
      simpa [hm] using hlow (σ ⟨m, hm⟩).val (σ ⟨m, hm⟩).isLt
    · rw [testBit_permuteCode]
      simpa using hend

/-- Permuting a code preserves equality with `2^k`. -/
theorem permuteCode_eq_two_pow_iff {k : ℕ} (σ : Fin k ≃ Fin k) (j : Fin (2 ^ (k + 1))) :
    (permuteCode σ j).val = 2 ^ k ↔ j.val = 2 ^ k := by
  have hchar : ∀ (x : Fin (2 ^ (k + 1))),
      x.val = 2 ^ k ↔ (∀ m < k, x.val.testBit m = false) ∧ x.val.testBit k = true := by
    intro x
    constructor
    · intro hx
      rw [hx]
      exact ⟨fun m hm ↦ by simp [Nat.ne_of_gt hm], by simp⟩
    · rintro ⟨hlow, hend⟩
      apply Nat.eq_of_testBit_eq
      intro m
      rw [Nat.testBit_two_pow]
      by_cases hm : m < k
      · simp [hlow m hm, Nat.ne_of_gt hm]
      · by_cases hmk : m = k
        · subst hmk; simp [hend]
        · have hkm : k ≠ m := fun h ↦ hmk h.symm
          have hge : k + 1 ≤ m := by omega
          simp [hkm, Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt
            (Nat.pow_le_pow_right (by omega) hge))]
  rw [hchar, hchar]
  constructor
  · rintro ⟨hlow, hend⟩
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · have h := hlow (σ.symm ⟨m, hm⟩).val (σ.symm ⟨m, hm⟩).isLt
      rw [testBit_permuteCode] at h
      simpa [(σ.symm ⟨m, hm⟩).isLt] using h
    · rw [testBit_permuteCode] at hend
      simpa using hend
  · rintro ⟨hlow, hend⟩
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [testBit_permuteCode]
      simpa [hm] using hlow (σ ⟨m, hm⟩).val (σ ⟨m, hm⟩).isLt
    · rw [testBit_permuteCode]
      simpa using hend

/-- Permute trace indices in a gate value of arity `k`. -/
def permuteGateVal {k : ℕ} (σ : Fin k ≃ Fin k) : GateVal k → GateVal k
  | .verdict v => .verdict v
  | .code j => .code (permuteCode σ j)

/-- Permute trace indices across a configuration `Config M k`. -/
def permute {k : ℕ} (σ : Fin k ≃ Fin k) :
    {M : CircuitMonitor Act Var} → Config M k → Config M k
  | _, .bigOr val leaves => .bigOr (permuteGateVal σ val) (leaves ∘ σ)
  | _, .bigAnd val leaves => .bigAnd (permuteGateVal σ val) (leaves ∘ σ)
  | _, .or val left right => .or val (permute σ left) (permute σ right)
  | _, .and val left right => .and val (permute σ left) (permute σ right)

/-- `permute σ` preserves `Config.init`. -/
theorem permute_init {M : CircuitMonitor Act Var} {k : ℕ} (σ : Fin k ≃ Fin k) :
    (init M k).permute σ = init M k := by
  induction M with
  | bigOr _ =>
    simp [permute, permuteGateVal, permuteCode_initCode, Function.comp_def]
  | bigAnd _ =>
    simp [permute, permuteGateVal, permuteCode_initCode, Function.comp_def]
  | or _ _ ih₁ ih₂ =>
    simp [permute, ih₁, ih₂]
  | and _ _ ih₁ ih₂ =>
    simp [permute, ih₁, ih₂]

/-- `permute σ` preserves `rootVerdict`. -/
@[simp] theorem rootVerdict_permute {M : CircuitMonitor Act Var} {k : ℕ}
    (σ : Fin k ≃ Fin k) (s : Config M k) :
    (s.permute σ).rootVerdict = s.rootVerdict := by
  cases s with
  | bigOr val _ | bigAnd val _ => cases val <;> simp [permute, permuteGateVal]
  | or val _ _ | and val _ _ => cases val <;> simp [permute]

/-- `permute σ` commutes with `setLeaf`. -/
theorem permute_setLeaf {M : CircuitMonitor Act Var} {k : ℕ}
    (σ : Fin k ≃ Fin k) (s : Config M k) (l : LeafPos M) (i : Fin k) (v : Verdict) :
    (s.setLeaf l (σ i) v).permute σ = (s.permute σ).setLeaf l i v := by
  induction s with
  | bigOr _ _ =>
    cases l
    simp only [setLeaf_bigOr, permute]
    congr 1
    funext j
    simp [σ.injective.eq_iff]
  | bigAnd _ _ =>
    cases l
    simp only [setLeaf_bigAnd, permute]
    congr 1
    funext j
    simp [σ.injective.eq_iff]
  | or _ _ _ ihl ihr =>
    cases l with
    | orLeft l' => simp [permute, ihl]
    | orRight l' => simp [permute, ihr]
  | and _ _ _ ihl ihr =>
    cases l with
    | andLeft l' => simp [permute, ihl]
    | andRight l' => simp [permute, ihr]

end Config

/-- Permuting trace indices preserves `GateStep`. -/
theorem gateStep_permute {Act : Type u} {Var : Type v} {M : CircuitMonitor Act Var} {k : ℕ}
    (σ : Fin k ≃ Fin k) {s s' : Config M k} (h : GateStep s s') :
    GateStep (s.permute σ) (s'.permute σ) := by
  induction h with
  | bigOr_yes i hi =>
    exact GateStep.bigOr_yes (σ.symm i) (by simpa [Function.comp_def] using hi)
  | @bigOr_no m j leaves i hi =>
    have hstep := GateStep.bigOr_no (m := m) (j := Config.permuteCode σ j) (leaves := leaves ∘ σ)
      (σ.symm i) (by simpa [Function.comp_def] using hi)
    simpa [Config.permute, Config.permuteGateVal, ← Config.permuteCode_clearBit σ j (σ.symm i)]
      using hstep
  | @bigOr_end m j leaves i hi =>
    have hstep := GateStep.bigOr_end (m := m) (j := Config.permuteCode σ j) (leaves := leaves ∘ σ)
      (σ.symm i) (by simpa [Function.comp_def] using hi)
    simpa [Config.permute, Config.permuteGateVal, ← Config.permuteCode_clearBitEnd σ j (σ.symm i)]
      using hstep
  | bigOr_zero h0 =>
    exact GateStep.bigOr_zero ((Config.permuteCode_eq_zero_iff σ _).mpr h0)
  | bigOr_allEnd h2 =>
    exact GateStep.bigOr_allEnd ((Config.permuteCode_eq_two_pow_iff σ _).mpr h2)
  | bigAnd_no i hi =>
    exact GateStep.bigAnd_no (σ.symm i) (by simpa [Function.comp_def] using hi)
  | @bigAnd_yes m j leaves i hi =>
    have hstep := GateStep.bigAnd_yes (m := m) (j := Config.permuteCode σ j) (leaves := leaves ∘ σ)
      (σ.symm i) (by simpa [Function.comp_def] using hi)
    simpa [Config.permute, Config.permuteGateVal, ← Config.permuteCode_clearBit σ j (σ.symm i)]
      using hstep
  | @bigAnd_end m j leaves i hi =>
    have hstep := GateStep.bigAnd_end (m := m) (j := Config.permuteCode σ j) (leaves := leaves ∘ σ)
      (σ.symm i) (by simpa [Function.comp_def] using hi)
    simpa [Config.permute, Config.permuteGateVal, ← Config.permuteCode_clearBitEnd σ j (σ.symm i)]
      using hstep
  | bigAnd_zero h0 =>
    exact GateStep.bigAnd_zero ((Config.permuteCode_eq_zero_iff σ _).mpr h0)
  | bigAnd_allEnd h2 =>
    exact GateStep.bigAnd_allEnd ((Config.permuteCode_eq_two_pow_iff σ _).mpr h2)
  | or_yesL h => exact GateStep.or_yesL (by simpa using h)
  | or_yesR h => exact GateStep.or_yesR (by simpa using h)
  | or_noL h => exact GateStep.or_noL (by simpa using h)
  | or_noR h => exact GateStep.or_noR (by simpa using h)
  | or_endL h => exact GateStep.or_endL (by simpa using h)
  | or_endR h => exact GateStep.or_endR (by simpa using h)
  | or_zero h => exact GateStep.or_zero h
  | or_allEnd h => exact GateStep.or_allEnd h
  | or_left _ ih => exact GateStep.or_left ih
  | or_right _ ih => exact GateStep.or_right ih
  | and_noL h => exact GateStep.and_noL (by simpa using h)
  | and_noR h => exact GateStep.and_noR (by simpa using h)
  | and_yesL h => exact GateStep.and_yesL (by simpa using h)
  | and_yesR h => exact GateStep.and_yesR (by simpa using h)
  | and_endL h => exact GateStep.and_endL (by simpa using h)
  | and_endR h => exact GateStep.and_endR (by simpa using h)
  | and_zero h => exact GateStep.and_zero h
  | and_allEnd h => exact GateStep.and_allEnd h
  | and_left _ ih => exact GateStep.and_left ih
  | and_right _ ih => exact GateStep.and_right ih

/-- Permute trace indices in an `InstrConfig M k`. -/
def InstrConfig.permute {Act : Type u} {Var : Type v} {M : CircuitMonitor Act Var}
    {k : ℕ} (σ : Fin k ≃ Fin k) (ic : InstrConfig M k) : InstrConfig M k where
  cfg := ic.cfg.permute σ
  mons := fun l i ↦ ic.mons l (σ i)
  traces := ic.traces ∘ σ

/-- Permuting `initInstrConfig M T` equals `initInstrConfig M (T ∘ σ)`. -/
theorem initInstrConfig_permute {Act : Type u} {Var : Type v} {M : CircuitMonitor Act Var}
    {k : ℕ} (σ : Fin k ≃ Fin k) (T : Fin k → ωSequence Act) :
    (initInstrConfig M T).permute σ = initInstrConfig M (T ∘ σ) := by
  ext
  · simp [InstrConfig.permute, Config.permute_init]
  · simp [InstrConfig.permute]
  · simp [InstrConfig.permute]

/-- Permuting trace indices preserves `InstrStep`. -/
theorem instrStep_permute {Act : Type u} {Var : Type v} {M : CircuitMonitor Act Var} {k : ℕ}
    (σ : Fin k ≃ Fin k) {ic ic' : InstrConfig M k} (h : InstrStep ic ic') :
    InstrStep (ic.permute σ) (ic'.permute σ) := by
  induction h with
  | tau l i m' hstep =>
    have hτ := InstrStep.tau (ic.permute σ) l (σ.symm i) m'
      (by simpa [InstrConfig.permute, Function.comp_def] using hstep)
    have heq : { ic.permute σ with mons := updateMon (ic.permute σ).mons l (σ.symm i) m' } =
        { ic with mons := updateMon ic.mons l i m' }.permute σ := by
      ext
      · rfl
      · rename_i l' j
        simp only [InstrConfig.permute]
        by_cases hlj : l' = l ∧ σ j = i
        · have hj : j = σ.symm i := σ.eq_symm_apply.mpr hlj.2
          rw [hlj.1, hlj.2, hj, updateMon_self, updateMon_self]
        · have hne1 : l' ≠ l ∨ j ≠ σ.symm i := by
            by_cases hl : l' = l
            · right; intro hj; exact hlj ⟨hl, by simp [hj]⟩
            · exact Or.inl hl
          have hne2 : l' ≠ l ∨ σ j ≠ i := by
            by_cases hl : l' = l
            · right; intro hj; exact hlj ⟨hl, hj⟩
            · exact Or.inl hl
          rw [updateMon_ne _ hne1, updateMon_ne _ hne2]
      · rfl
    rwa [heq] at hτ
  | syncAct i a ms' hsteps =>
    have hs := InstrStep.syncAct (ic.permute σ) (σ.symm i) a ms' (fun l ↦ by
      simpa [InstrConfig.permute, Function.comp_def] using hsteps l)
    have heq :
        { ic.permute σ with
          mons := updateTraceMons (ic.permute σ).mons (σ.symm i) ms'
          traces := updateTrace (ic.permute σ).traces (σ.symm i)
            ((ic.permute σ).traces (σ.symm i)).tail } =
        { ic with
          mons := updateTraceMons ic.mons i ms'
          traces := updateTrace ic.traces i (ic.traces i).tail }.permute σ := by
      ext
      · rfl
      · rename_i l j
        simp only [InstrConfig.permute]
        by_cases hj : σ j = i
        · have hj' : j = σ.symm i := σ.eq_symm_apply.mpr hj
          rw [hj, hj', updateTraceMons_self, updateTraceMons_self]
        · have hj' : j ≠ σ.symm i := fun h ↦ hj (σ.eq_symm_apply.mp h)
          rw [updateTraceMons_ne _ hj', updateTraceMons_ne _ hj]
      · rename_i j
        simp only [InstrConfig.permute, Function.comp_def]
        by_cases hj : σ j = i
        · have hj' : j = σ.symm i := σ.eq_symm_apply.mpr hj
          rw [hj, hj', updateTrace_self, updateTrace_self]
          simp
        · have hj' : j ≠ σ.symm i := fun h ↦ hj (σ.eq_symm_apply.mp h)
          rw [updateTrace_ne _ hj', updateTrace_ne _ hj]
    rwa [heq] at hs
  | gate cfg' hstep =>
    exact InstrStep.gate (ic.permute σ) (cfg'.permute σ) (gateStep_permute σ hstep)
  | verdictProp ic₁ l i v hsub hcfg hmon ih =>
    have hvp := InstrStep.verdictProp (ic.permute σ) (ic₁.permute σ) l (σ.symm i) v ih
      (by simp [InstrConfig.permute, hcfg])
      (by simpa [InstrConfig.permute] using hmon)
    have heq :
        { ic₁.permute σ with cfg := (ic.permute σ).cfg.setLeaf l (σ.symm i) v } =
        { ic₁ with cfg := ic.cfg.setLeaf l i v }.permute σ := by
      ext
      · simp only [InstrConfig.permute]
        have hset := Config.permute_setLeaf σ ic.cfg l (σ.symm i) v
        simpa using hset.symm
      · rfl
      · rfl
    rwa [heq] at hvp

/-- Permuting trace indices preserves `InstrReach`. -/
theorem instrReach_permute {Act : Type u} {Var : Type v} {M : CircuitMonitor Act Var} {k : ℕ}
    (σ : Fin k ≃ Fin k) {ic ic' : InstrConfig M k} (h : InstrReach ic ic') :
    InstrReach (ic.permute σ) (ic'.permute σ) := by
  rw [instrReach_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (instrStep_permute σ hstep)

namespace CircuitMonitor

variable {Act : Type u} {Var : Type v}

/-- Acceptance on tuples is invariant under permuting the trace indices. -/
theorem accepts_comp_equiv (M : CircuitMonitor Act Var) {k : ℕ}
    (T : Fin k → ωSequence Act) (σ : Fin k ≃ Fin k) :
    M.Accepts (T ∘ σ) ↔ M.Accepts T := by
  rw [accepts_iff, accepts_iff]
  constructor
  · rintro ⟨ic, hreach, hroot⟩
    refine ⟨ic.permute σ.symm, ?_, ?_⟩
    · have h := instrReach_permute σ.symm hreach
      rw [initInstrConfig_permute] at h
      have hT : (T ∘ σ) ∘ σ.symm = T := by funext i; simp
      rwa [hT] at h
    · simpa [InstrConfig.permute] using hroot
  · rintro ⟨ic, hreach, hroot⟩
    refine ⟨ic.permute σ, ?_, ?_⟩
    · have h := instrReach_permute σ hreach
      rwa [initInstrConfig_permute] at h
    · simpa [InstrConfig.permute] using hroot

/-- Rejection on tuples is invariant under permuting the trace indices. -/
theorem rejects_comp_equiv (M : CircuitMonitor Act Var) {k : ℕ}
    (T : Fin k → ωSequence Act) (σ : Fin k ≃ Fin k) :
    M.Rejects (T ∘ σ) ↔ M.Rejects T := by
  rw [rejects_iff, rejects_iff]
  constructor
  · rintro ⟨ic, hreach, hroot⟩
    refine ⟨ic.permute σ.symm, ?_, ?_⟩
    · have h := instrReach_permute σ.symm hreach
      rw [initInstrConfig_permute] at h
      have hT : (T ∘ σ) ∘ σ.symm = T := by funext i; simp
      rwa [hT] at h
    · simpa [InstrConfig.permute] using hroot
  · rintro ⟨ic, hreach, hroot⟩
    refine ⟨ic.permute σ, ?_, ?_⟩
    · have h := instrReach_permute σ hreach
      rwa [initInstrConfig_permute] at h
    · simpa [InstrConfig.permute] using hroot

/-- Finite-set acceptance is independent of the chosen enumeration of `T`. -/
theorem acceptsFinset_iff_forall (M : CircuitMonitor Act Var) (T : Finset (ωSequence Act)) :
    M.AcceptsFinset T ↔ ∀ e : Fin T.card ≃ T, M.Accepts (fun i ↦ (e i).1) := by
  rw [acceptsFinset_iff]
  constructor
  · rintro ⟨e₀, h₀⟩ e
    have hcomp : (fun i ↦ (e i).1) = (fun i ↦ (e₀ i).1) ∘ (e.trans e₀.symm) := by
      funext i; simp
    rw [hcomp, accepts_comp_equiv]
    exact h₀
  · intro h
    obtain ⟨e⟩ : Nonempty (Fin T.card ≃ T) :=
      ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm⟩
    exact ⟨e, h e⟩

/-- Finite-set rejection is independent of the chosen enumeration of `T`. -/
theorem rejectsFinset_iff_forall (M : CircuitMonitor Act Var) (T : Finset (ωSequence Act)) :
    M.RejectsFinset T ↔ ∀ e : Fin T.card ≃ T, M.Rejects (fun i ↦ (e i).1) := by
  rw [rejectsFinset_iff]
  constructor
  · rintro ⟨e₀, h₀⟩ e
    have hcomp : (fun i ↦ (e i).1) = (fun i ↦ (e₀ i).1) ∘ (e.trans e₀.symm) := by
      funext i; simp
    rw [hcomp, rejects_comp_equiv]
    exact h₀
  · intro h
    obtain ⟨e⟩ : Nonempty (Fin T.card ≃ T) :=
      ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm⟩
    exact ⟨e, h e⟩

end CircuitMonitor

end Papers.arxiv_2202_11570
