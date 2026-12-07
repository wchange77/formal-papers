module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Bard, Swen Jacobs, Yakir Vizel,
   "Automatic and Incremental Repair for Speculative Information Leaks", arXiv:2305.10092,
   https://arxiv.org/abs/2305.10092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10092.CureSpec

/-!
# Motivating Spectre Example, Joint Non-Vacuity Witnesses, and Formalization-Note Counterexamples

This module provides concrete, intended-domain instantiations of the framework formalized from
Bard, Jacobs, and Vizel, "Automatic and Incremental Repair for Speculative Information Leaks"
(`arXiv:2305.10092`):

## Main definitions

- `SpectreVar`, `SpectreSort`, `SpectreLoc`, `spectreProgram`, `spectreHigh`,
  `spectreThreatModel`: the motivating Spectre v1 bounds-check bypass program from Figure 1
  (`fig:spec_fence_semantics`, `main.tex:245-289`).
- `DirectVar`, `DirectSort`, `directBranchProgram`, `directHigh`, `directThreatModel`:
  a constant-time-secure 3-location program whose conditional branch jumps directly to a
  vulnerable memory instruction.

## Main results

- `spectreProgram_standard_safe`, `spectreProgram_constant_time_secure`: the motivating Spectre
  program is safe and genuinely constant-time secure in standard semantics `M` (because the
  bounds check `0 ≤ i < size_a` ensures `k` never depends on `secretMem`).
- `spectreProgram_unfenced_unsafe`, `spectreProgram_unfenced_not_spec_ct`: without fences,
  speculative execution reaches `Bad̂` and leaks `secretMem` via `b[k]` (also witnessing
  sharpness of the safety hypothesis in Lemma 3, `lemma:soundness`).
- `spectreProgram_fenced_safe`, `spectreProgram_fenced_spec_ct`: activating `fence` at `readA`
  (`fence2 = true, fence3 = false`, Figure 1(c), `main.tex:273-274, 315`) makes `M̂` SAFE
  (with an explicit inductive invariant) and speculative constant-time secure.
- `unfenced_assert_counterexample`: Formalization Note 1 counterexample proving that under the
  literal unfenced `τ̂_{a_i}` of `main.tex:773`, even fencing every instruction (`B = Set.univ`)
  fails to make `directBranchProgram` SAFE, whereas `directBranch_repaired_safe` succeeds under
  the Figure 1(c) fenced `τ̂_{a_i}`.
- `literal_init_frame_broken_by_addFence`: Formalization Note 2 counterexample proving that
  initializing `F_0 = Init̂` over full `SpecState` (`main.tex:889`) breaks `Init̂_i → F_0` after
  `AddFence` (`main.tex:869, 905-907`).
- `directBranch_spacer_terminates`, `thm_correctness_joint_nonvacuity`: unconditional
  constructive inhabitation of all hypotheses of Theorem 1 (`thm:correctness`),
  `thm_correctness_security`, `thm_correctness_afterBranch`, and `thm_correctness_beforeMemory`.
-/

public section

namespace Papers.arxiv_2305_10092

/-!
## 1. Motivating Spectre v1 Example (Figure 1, `fig:spec_fence_semantics`, `main.tex:245-289`)
-/

/-- Program variables of the motivating Spectre v1 example (`fig:original_program`,
`main.tex:247-251`). -/
inductive SpectreVar : Type where
  /-- Public array index `i`. -/
  | idx
  /-- Public array bound `size_a`. -/
  | sizeA
  /-- Internal register `k = a[i] * 512`. -/
  | k
  /-- Internal register `tmp = b[k]`. -/
  | tmp
  /-- In-bounds public array contents of `a`. -/
  | arrPub
  /-- Out-of-bounds secret memory adjacent to `a`. -/
  | secretMem
  deriving DecidableEq

/-- Dependent variable sorts for `SpectreVar` (integers and integer-indexed arrays). -/
abbrev SpectreSort : SpectreVar → Type
  | .idx => ℤ
  | .sizeA => ℤ
  | .k => ℤ
  | .tmp => ℤ
  | .arrPub => ℤ → ℤ
  | .secretMem => ℤ → ℤ

/-- Program locations of the motivating Spectre v1 example (`main.tex:248-251`). -/
inductive SpectreLoc : Type where
  /-- Line 1 (`line:branch-orig`): `if (i < size_a)`. -/
  | branch
  /-- Line 2 (`line:fence-orig`): `k = a[i] * 512`. -/
  | readA
  /-- Line 3 (`line:nested-read`): `tmp = b[k]` (vulnerable memory instruction). -/
  | readB
  /-- Exit / stuttering halt location. -/
  | halt
  deriving DecidableEq

/-- `Fintype` instance for `SpectreLoc`. -/
instance instFintypeSpectreLoc : Fintype SpectreLoc where
  elems := {.branch, .readA, .readB, .halt}
  complete x := by cases x <;> simp

/-- Update helper setting variable `k` while preserving all other variables. -/
@[expose]
def spectreUpdateK (v : Valuation SpectreVar SpectreSort) : Valuation SpectreVar SpectreSort
  | .k =>
      (if 0 ≤ v .idx ∧ v .idx < v .sizeA then v .arrPub (v .idx) else v .secretMem (v .idx)) * 512
  | x => v x

/-- Update helper setting variable `tmp` to `k` while preserving all other variables. -/
@[expose]
def spectreUpdateTmp (v : Valuation SpectreVar SpectreSort) : Valuation SpectreVar SpectreSort
  | .tmp => v .k
  | x => v x

/-- The motivating Spectre v1 program from Figure 1(a) (`fig:original_program`,
`main.tex:247-251`). -/
@[expose]
def spectreProgram : Program SpectreVar SpectreSort SpectreLoc where
  init := { s | s.pc = .inst .branch ∧ s.vars .k = 0 ∧ s.vars .tmp = 0 }
  instr
    | .branch =>
        .condBranch (fun v ↦ 0 ≤ v .idx ∧ v .idx < v .sizeA)
          (fun _ ↦ .readA) (fun _ ↦ .halt)
    | .readA => .uncond spectreUpdateK (fun _ ↦ .readB)
    | .readB => .uncond spectreUpdateTmp (fun _ ↦ .halt)
    | .halt => .uncond id (fun _ ↦ .halt)

/-- High-security / non-public variable set for `spectreProgram`: `secretMem`, `k`, and `tmp`
(so the public low-security variables are `idx`, `sizeA`, and `arrPub`). -/
@[expose]
def spectreHigh : Set SpectreVar :=
  {SpectreVar.secretMem, SpectreVar.k, SpectreVar.tmp}

/-- Threat model for `spectreProgram` (`main.tex:307-308`): the nested read `readB` (`tmp = b[k]`)
is vulnerable, leaking the index `k` to a cache-timing attacker. -/
@[expose]
def spectreThreatModel : ThreatModel SpectreVar SpectreSort SpectreLoc ℤ where
  vinst := {SpectreLoc.readB}
  memObs _ v := v .k

/-- `spectreProgram` has no original `assert` instructions. -/
theorem spectreProgram_noAssert (i : SpectreLoc) : ¬ (spectreProgram.instr i).isAssert := by
  cases i <;> simp [spectreProgram]

/-- `spectreProgram` is SAFE in standard semantics `M`. -/
theorem spectreProgram_standard_safe :
    spectreProgram.toTransitionSystem.IsSafe Program.bad := by
  refine TransitionSystem.safe_of_safeInductiveInvariant
    (inv := fun s ↦ s.pc ≠ .bot) ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [Program.init_toTransitionSystem, spectreProgram] at hs
    rw [hs.1]
    intro h; cases h
  · intro s s' hne htr
    rw [Program.tr_toTransitionSystem] at htr
    cases hpc : s.pc with
    | bot => exact absurd hpc hne
    | inst i =>
      have hst := (spectreProgram.tr_iff_instStep hpc).mp htr
      cases i with
      | branch =>
        rw [spectreProgram.instStep_condBranch rfl] at hst
        rcases hst.2 with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] <;> intro h <;> cases h
      | readA =>
        rw [spectreProgram.instStep_uncond rfl] at hst
        rw [hst.2]; intro h; cases h
      | readB =>
        rw [spectreProgram.instStep_uncond rfl] at hst
        rw [hst.2]; intro h; cases h
      | halt =>
        rw [spectreProgram.instStep_uncond rfl] at hst
        rw [hst.2]; intro h; cases h
  · intro s hne hbad
    exact hne hbad

/-- `spectreProgram` is genuinely Constant-Time Secure in standard semantics `M` with respect to
`spectreHigh` and `spectreThreatModel` (`main.tex:683`): the bounds check `0 ≤ i < size_a` ensures
that whenever `readB` executes in `M`, `k = arrPub idx * 512`, independent of `secretMem`. -/
theorem spectreProgram_constant_time_secure :
    spectreProgram.IsConstantTimeSecure spectreHigh spectreThreatModel := by
  have hinv_M : ∀ s, spectreProgram.toTransitionSystem.Reachable s →
      (s.pc = .inst .readA → 0 ≤ s.vars .idx ∧ s.vars .idx < s.vars .sizeA) ∧
      (s.pc = .inst .readB → s.vars .k = s.vars .arrPub (s.vars .idx) * 512) := by
    have hsi : spectreProgram.toTransitionSystem.IsSafeInductiveInvariant (fun _ ↦ False)
        (fun s ↦
          (s.pc = .inst .readA → 0 ≤ s.vars .idx ∧ s.vars .idx < s.vars .sizeA) ∧
          (s.pc = .inst .readB → s.vars .k = s.vars .arrPub (s.vars .idx) * 512)) := by
      refine ⟨?_, ?_, fun _ _ h ↦ h⟩
      · intro s hs
        simp only [Program.init_toTransitionSystem, spectreProgram] at hs
        rw [hs.1]; constructor <;> (intro h; cases h)
      · intro s s' ⟨hA, hB⟩ htr
        rw [Program.tr_toTransitionSystem] at htr
        cases hpc : s.pc with
        | bot =>
          rw [(spectreProgram.tr_iff_eq_of_bot hpc).mp htr]
          exact ⟨hA, hB⟩
        | inst i =>
          have hst := (spectreProgram.tr_iff_instStep hpc).mp htr
          cases i with
          | branch =>
            rw [spectreProgram.instStep_condBranch rfl] at hst
            rcases hst.2 with ⟨hc, hp⟩ | ⟨_, hp⟩
            · rw [hp, hst.1]
              exact ⟨fun _ ↦ hc, (by intro h; cases h)⟩
            · rw [hp]
              exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
          | readA =>
            rw [spectreProgram.instStep_uncond rfl] at hst
            have hbd := hA hpc
            rw [hst.2, hst.1]
            refine ⟨(by intro h; cases h), fun _ ↦ ?_⟩
            simp only [spectreUpdateK, hbd, and_self, ↓reduceIte]
          | readB =>
            rw [spectreProgram.instStep_uncond rfl] at hst
            rw [hst.2]
            exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
          | halt =>
            rw [spectreProgram.instStep_uncond rfl] at hst
            rw [hst.2]
            exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    exact fun s hr ↦ hsi.reachable_imp hr
  have hstep_pc : ∀ {s₁ s₂ s₁' s₂' : ProgramState SpectreVar SpectreSort SpectreLoc},
      spectreProgram.tr s₁ s₁' → spectreProgram.tr s₂ s₂' →
      s₁.pc = s₂.pc →
      LowEquiv spectreHigh s₁.vars s₂.vars →
      s₁'.pc = s₂'.pc := by
    intro s₁ s₂ s₁' s₂' htr₁ htr₂ hpc hlow
    have hidx : s₁.vars .idx = s₂.vars .idx :=
      (lowEquiv_iff.mp hlow) .idx (by simp [spectreHigh])
    have hsize : s₁.vars .sizeA = s₂.vars .sizeA :=
      (lowEquiv_iff.mp hlow) .sizeA (by simp [spectreHigh])
    cases hpc₁ : s₁.pc with
    | bot =>
      rw [(spectreProgram.tr_iff_eq_of_bot hpc₁).mp htr₁,
        (spectreProgram.tr_iff_eq_of_bot (hpc.symm.trans hpc₁)).mp htr₂, hpc]
    | inst i =>
      have hst₁ := (spectreProgram.tr_iff_instStep hpc₁).mp htr₁
      have hst₂ := (spectreProgram.tr_iff_instStep (hpc.symm.trans hpc₁)).mp htr₂
      cases i with
      | branch =>
        rw [spectreProgram.instStep_condBranch rfl] at hst₁ hst₂
        rcases hst₁.2 with ⟨hc₁, hp₁⟩ | ⟨hnc₁, hp₁⟩ <;>
          rcases hst₂.2 with ⟨hc₂, hp₂⟩ | ⟨hnc₂, hp₂⟩
        · rw [hp₁, hp₂]
        · exact absurd (by simpa [hidx, hsize] using hc₁) hnc₂
        · exact absurd (by simpa [hidx, hsize] using hc₂) hnc₁
        · rw [hp₁, hp₂]
      | readA =>
        rw [spectreProgram.instStep_uncond rfl] at hst₁ hst₂
        rw [hst₁.2, hst₂.2]
      | readB =>
        rw [spectreProgram.instStep_uncond rfl] at hst₁ hst₂
        rw [hst₁.2, hst₂.2]
      | halt =>
        rw [spectreProgram.instStep_uncond rfl] at hst₁ hst₂
        rw [hst₁.2, hst₂.2]
  rw [Program.isConstantTimeSecure_iff]
  intro π₁ π₂ hex₁ hex₂ hlen hlow
  have hpc_all : ∀ (t : ℕ) (ht₁ : t < π₁.length) (ht₂ : t < π₂.length), π₁[t].pc = π₂[t].pc := by
    intro t
    induction t with
    | zero =>
      intro ht₁ ht₂
      have hi₁ := hex₁.head_init
      have hi₂ := hex₂.head_init
      rw [List.head_eq_getElem] at hi₁ hi₂
      simp only [Program.init_toTransitionSystem, spectreProgram] at hi₁ hi₂
      rw [hi₁.1, hi₂.1]
    | succ t ih =>
      intro ht₁ ht₂
      have hs₁ := (TransitionSystem.isPath_iff_index.mp hex₁.isPath).2 t ht₁
      have hs₂ := (TransitionSystem.isPath_iff_index.mp hex₂.isPath).2 t ht₂
      rw [Program.tr_toTransitionSystem] at hs₁ hs₂
      exact hstep_pc hs₁ hs₂ (ih (by omega) (by omega)) (hlow t (by omega) (by omega))
  intro t ht₁ ht₂
  rw [stateIndistinguishable_iff]
  refine ⟨hpc_all t ht₁ ht₂, fun i hpc hi ↦ ?_⟩
  have hi_eq : i = .readB := Set.mem_singleton_iff.mp hi
  subst hi_eq
  have hpc₂ : π₂[t].pc = .inst .readB := (hpc_all t ht₁ ht₂).symm.trans hpc
  have hk₁ := (hinv_M _ (hex₁.mem_reachable ht₁)).2 hpc
  have hk₂ := (hinv_M _ (hex₂.mem_reachable ht₂)).2 hpc₂
  have hidx : π₁[t].vars .idx = π₂[t].vars .idx :=
    (lowEquiv_iff.mp (hlow t ht₁ ht₂)) .idx (by simp [spectreHigh])
  have harr : π₁[t].vars .arrPub = π₂[t].vars .arrPub :=
    (lowEquiv_iff.mp (hlow t ht₁ ht₂)) .arrPub (by simp [spectreHigh])
  simp only [spectreThreatModel, hk₁, hk₂, hidx, harr]

/-- Concrete initial valuation for `spectreProgram` with out-of-bounds index `idx = 10`,
`sizeA = 5`, and secret value `sec : ℤ` in `secretMem`. -/
@[expose]
def spectreLeakVal (sec : ℤ) : Valuation SpectreVar SpectreSort
  | .idx => 10
  | .sizeA => 5
  | .k => 0
  | .tmp => 0
  | .arrPub => fun _ ↦ 0
  | .secretMem => fun _ ↦ sec

/-- Concrete 4-state leaking execution of `spectreProgram` under speculation bound `k = 10`
with no fences (`B = ∅`) and secret value `sec : ℤ`. -/
@[expose]
def spectreLeakTrace (sec : ℤ) : List (SpecState SpectreVar SpectreSort SpectreLoc) :=
  let v₀ := spectreLeakVal sec
  let v₁ := spectreUpdateK v₀
  let f : SpectreLoc → Bool := fun _ ↦ false
  [ ⟨v₀, .inst .branch, 0, f⟩,
    ⟨v₀, .inst .readA, 1, f⟩,
    ⟨v₁, .check .readB, 2, f⟩,
    ⟨v₁, .bot, 2, f⟩ ]

/-- `spectreLeakTrace sec` is a valid execution of `specTS spectreProgram ... 10 ∅`. -/
theorem spectreLeakTrace_isExecution (sec : ℤ) :
    (specTS spectreProgram spectreThreatModel.vinst (10 : ℕ) ∅).IsExecution
      (spectreLeakTrace sec) := by
  let M := specTS spectreProgram spectreThreatModel.vinst (10 : ℕ) ∅
  have hlt0 : ((0 : ℕ) : WithTop ℕ) < (10 : ℕ) := by norm_cast
  have hlt1 : ((1 : ℕ) : WithTop ℕ) < (10 : ℕ) := by norm_cast
  have hlt2 : ((2 : ℕ) : WithTop ℕ) < (10 : ℕ) := by norm_cast
  have hstep2 : M.tr
      ⟨spectreUpdateK (spectreLeakVal sec), .check .readB, 2, fun _ ↦ false⟩
      ⟨spectreUpdateK (spectreLeakVal sec), .bot, 2, fun _ ↦ false⟩ :=
    ⟨.step, Or.inr ⟨hlt2, Or.inr (Or.inr ⟨rfl, Nat.zero_lt_succ 1, rfl, rfl⟩)⟩⟩
  have hstep1 : M.tr
      ⟨spectreLeakVal sec, .inst .readA, 1, fun _ ↦ false⟩
      ⟨spectreUpdateK (spectreLeakVal sec), .check .readB, 2, fun _ ↦ false⟩ := by
    refine ⟨.step, Or.inr ⟨hlt1, Or.inr ⟨by simp, rfl, ?_⟩⟩⟩
    rw [specInstStep_uncond rfl]
    exact ⟨rfl, rfl, SpecPC.isRedirect_check_of_mem (by simp [spectreThreatModel]), by simp⟩
  have hstep0 : M.tr
      ⟨spectreLeakVal sec, .inst .branch, 0, fun _ ↦ false⟩
      ⟨spectreLeakVal sec, .inst .readA, 1, fun _ ↦ false⟩ := by
    refine ⟨.step, Or.inr ⟨hlt0, Or.inr ⟨by simp, rfl, ?_⟩⟩⟩
    rw [specInstStep_condBranch rfl]
    refine ⟨rfl, rfl, Or.inl ⟨SpecPC.isRedirect_inst_of_notMem (by simp [spectreThreatModel]),
      Or.inr ⟨Or.inl (by simp [spectreLeakVal]), rfl⟩⟩⟩
  refine TransitionSystem.IsExecution.mk (by simp [spectreLeakTrace]) ?_ ?_
  · change specInit spectreProgram ∅ _
    refine ⟨⟨spectreLeakVal sec, .inst .branch⟩, by simp [spectreProgram, spectreLeakVal],
      rfl, rfl, rfl, fun i ↦ by simp [spectreLeakTrace]⟩
  · exact ((M.isPath_singleton _).cons hstep2 |>.cons hstep1).cons hstep0

/-- Without fences (`B = ∅`), `spectreProgram` is UNSAFE under speculative execution (`k = 10`). -/
theorem spectreProgram_unfenced_unsafe :
    (specTS spectreProgram spectreThreatModel.vinst (10 : ℕ) ∅).IsUnsafe specBad := by
  rw [TransitionSystem.isUnsafe_iff_exists_counterexample]
  refine ⟨3, TransitionSystem.hasCounterexample_iff.mpr
    ⟨spectreLeakTrace 1, spectreLeakTrace_isExecution 1, rfl, rfl⟩⟩

/-- Without fences (`B = ∅`), `spectreProgram` genuinely violates Speculative Constant-Time
Security (`¬ IsSpecConstantTimeSecure`): secret values `1` vs `2` produce distinct cache
observations (`512 ≠ 1024`) at `.check .readB` while agreeing on all low variables and `spec`.
This also witnesses sharpness of the safety hypothesis in Lemma 3 (`lemma:soundness`). -/
theorem spectreProgram_unfenced_not_spec_ct :
    ¬ IsSpecConstantTimeSecure spectreProgram spectreHigh spectreThreatModel (10 : ℕ) ∅ := by
  intro hsct
  have h1 := spectreLeakTrace_isExecution 1
  have h2 := spectreLeakTrace_isExecution 2
  have hlow_val : LowEquiv spectreHigh (spectreLeakVal 1) (spectreLeakVal 2) := by
    rw [lowEquiv_iff]
    intro x hx
    cases x with
    | secretMem => exact absurd (by simp [spectreHigh]) hx
    | k => exact absurd (by simp [spectreHigh]) hx
    | tmp => exact absurd (by simp [spectreHigh]) hx
    | idx => rfl
    | sizeA => rfl
    | arrPub => rfl
  have hlow_upd : LowEquiv spectreHigh (spectreUpdateK (spectreLeakVal 1))
      (spectreUpdateK (spectreLeakVal 2)) := by
    rw [lowEquiv_iff]
    intro x hx
    cases x with
    | secretMem => exact absurd (by simp [spectreHigh]) hx
    | k => exact absurd (by simp [spectreHigh]) hx
    | tmp => exact absurd (by simp [spectreHigh]) hx
    | idx => rfl
    | sizeA => rfl
    | arrPub => rfl
  have hlow : ∀ (t : ℕ) (ht₁ : t < (spectreLeakTrace 1).length)
      (ht₂ : t < (spectreLeakTrace 2).length),
      LowEquiv spectreHigh (spectreLeakTrace 1)[t].vars (spectreLeakTrace 2)[t].vars ∧
        (spectreLeakTrace 1)[t].spec = (spectreLeakTrace 2)[t].spec := by
    intro t ht₁ ht₂
    simp only [spectreLeakTrace, List.length_cons, List.length_nil] at ht₁
    match t with
    | 0 => exact ⟨hlow_val, rfl⟩
    | 1 => exact ⟨hlow_val, rfl⟩
    | 2 => exact ⟨hlow_upd, rfl⟩
    | 3 => exact ⟨hlow_upd, rfl⟩
    | t + 4 => omega
  have hres := (isSpecConstantTimeSecure_iff.mp hsct) (spectreLeakTrace 1) (spectreLeakTrace 2)
    h1 h2 rfl hlow 2 (by simp [spectreLeakTrace]) (by simp [spectreLeakTrace])
  have hvuln : IsVulnerableExec spectreThreatModel (10 : ℕ)
      ((spectreLeakTrace 1)[2]'(by simp [spectreLeakTrace])) .readB := by
    rw [isVulnerableExec_iff]
    refine ⟨Set.mem_singleton _, Or.inr ⟨rfl, by simp [spectreLeakTrace], ?_, rfl⟩⟩
    change ((2 : ℕ) : WithTop ℕ) < (10 : ℕ)
    norm_cast
  have hobs := ((specMemIndistinguishable_iff.mp hres.1).1 .readB hvuln).2
  simp [spectreThreatModel, spectreLeakTrace, spectreUpdateK, spectreLeakVal] at hobs

/-- Placing a fence at line 2 (`readA`, matching `fence2 = true, fence3 = false` in Figure 1(c),
`main.tex:273-274, 315`) makes `spectreProgram` SAFE under speculative execution (`k = 10`),
witnessed by an explicit safe inductive invariant. -/
theorem spectreProgram_fenced_safe :
    (specTS spectreProgram spectreThreatModel.vinst (10 : ℕ) {SpectreLoc.readA}).IsSafe
      specBad := by
  let inv : SpecState SpectreVar SpectreSort SpectreLoc → Prop := fun s ↦
    s.fences .readA = true ∧
    s.pc ≠ .bot ∧
    (s.pc = .check .readB → s.spec = 0) ∧
    (s.pc = .inst .readB → s.spec = 0) ∧
    (s.pc = .inst .branch → s.spec = 0) ∧
    (s.pc ≠ .check .branch ∧ s.pc ≠ .check .readA ∧ s.pc ≠ .check .halt)
  refine TransitionSystem.safe_of_safeInductiveInvariant (inv := inv) ⟨?_, ?_, ?_⟩
  · intro s hs
    change specInit spectreProgram {SpectreLoc.readA} s at hs
    rcases hs with ⟨s₀, hs₀, _, hpc, hsp, hf⟩
    simp only [spectreProgram] at hs₀
    have hfA : s.fences .readA = true := (hf .readA).mpr (Set.mem_singleton _)
    have hpcB : s.pc = .inst .branch := by rw [hpc, hs₀.1]; rfl
    simp [inv, hfA, hpcB, hsp]
  · intro s s' ⟨hf, hnbot, hchkB, hinstB, hbr, hnc1, hnc2, hnc3⟩ ⟨μ, hμ⟩
    rcases hμ with ⟨_, _, rfl⟩ | ⟨_, hbody⟩
    · exact ⟨hf, hnbot, hchkB, hinstB, hbr, hnc1, hnc2, hnc3⟩
    · cases hpc : s.pc with
      | bot => exact absurd hpc hnbot
      | check i =>
        cases i with
        | branch => exact absurd hpc hnc1
        | readA => exact absurd hpc hnc2
        | halt => exact absurd hpc hnc3
        | readB =>
          have hsp0 : s.spec = 0 := hchkB hpc
          simp only [hpc] at hbody
          rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hpos, _, _⟩
          · omega
          · simp [inv, hf, hsp0]
          · omega
      | inst i =>
        simp only [hpc] at hbody
        rcases hbody with ⟨_, _, _, rfl⟩ | ⟨hng, _, hst⟩
        · exact ⟨hf, hnbot, hchkB, hinstB, hbr, hnc1, hnc2, hnc3⟩
        · cases i with
          | branch =>
            rw [specInstStep_condBranch rfl] at hst
            have hf' : s'.fences .readA = true := by rw [hst.2.1]; exact hf
            rcases hst.2.2 with ⟨hred, _⟩ | ⟨hred, _⟩
            · rcases hred with ⟨hm, _⟩ | ⟨_, hpc'⟩
              · simp [spectreThreatModel] at hm
              · simp [inv, hf', hpc']
            · rcases hred with ⟨hm, _⟩ | ⟨_, hpc'⟩
              · simp [spectreThreatModel] at hm
              · simp [inv, hf', hpc']
          | readA =>
            have hsp0 : s.spec = 0 := by
              by_contra hne
              exact hng ⟨hf, Nat.pos_of_ne_zero hne⟩
            rw [specInstStep_uncond rfl] at hst
            have hf' : s'.fences .readA = true := by rw [hst.2.1]; exact hf
            have hsp' : s'.spec = 0 := by
              have h := hst.2.2.2
              simp only [hsp0, lt_self_iff_false, ↓reduceIte] at h
              exact h
            rcases hst.2.2.1 with ⟨_, hpc'⟩ | ⟨hnm, _⟩
            · simp [inv, hf', hpc', hsp']
            · exact absurd (Set.mem_singleton _) hnm
          | readB =>
            rw [specInstStep_uncond rfl] at hst
            have hf' : s'.fences .readA = true := by rw [hst.2.1]; exact hf
            rcases hst.2.2.1 with ⟨hm, _⟩ | ⟨_, hpc'⟩
            · simp [spectreThreatModel] at hm
            · simp [inv, hf', hpc']
          | halt =>
            rw [specInstStep_uncond rfl] at hst
            have hf' : s'.fences .readA = true := by rw [hst.2.1]; exact hf
            rcases hst.2.2.1 with ⟨hm, _⟩ | ⟨_, hpc'⟩
            · simp [spectreThreatModel] at hm
            · simp [inv, hf', hpc']
  · intro s ⟨_, hnbot, _, _, _, _, _, _⟩ hbad
    exact hnbot hbad

/-- By Lemma 3 (`lemma:soundness`), fencing `readA` makes `spectreProgram` Speculative
Constant-Time Secure (`main.tex:315, 811-818`). -/
theorem spectreProgram_fenced_spec_ct :
    IsSpecConstantTimeSecure spectreProgram spectreHigh spectreThreatModel (10 : ℕ)
      {SpectreLoc.readA} :=
  lemma_soundness (by norm_cast) spectreProgram_constant_time_secure spectreProgram_fenced_safe

/-!
## 2. Formalization Note 1 Counterexample and Joint Non-Vacuity of Theorem 1
-/

/-- Variables for the direct-branch-to-memory program `directBranchProgram`. -/
inductive DirectVar : Type where
  /-- Public variable `x` controlling the branch condition `x = 0`. -/
  | pubX
  /-- High-security secret variable `h`. -/
  | secretH
  deriving DecidableEq

/-- Dependent sorts for `DirectVar`. -/
abbrev DirectSort (_ : DirectVar) : Type := ℤ

/-- A 3-location program whose conditional branch (`0`) jumps directly to a vulnerable memory
instruction (`2 ∈ VInst`) on the false branch:
- `0`: `if (pubX = 0) goto 1 else goto 2`
- `1`: `goto 1`
- `2`: `goto 1` (vulnerable memory instruction). -/
@[expose]
def directBranchProgram : Program DirectVar DirectSort (Fin 3) where
  init := { s | s.pc = .inst 0 ∧ s.vars .pubX = 0 }
  instr
    | ⟨0, _⟩ => .condBranch (fun v ↦ v .pubX = 0) (fun _ ↦ 1) (fun _ ↦ 2)
    | ⟨1, _⟩ => .uncond id (fun _ ↦ 1)
    | ⟨2, _⟩ => .uncond id (fun _ ↦ 1)

/-- High-security variable set `{secretH}` for `directBranchProgram`. -/
@[expose]
def directHigh : Set DirectVar := {DirectVar.secretH}

/-- Threat model marking instruction `2` as vulnerable and observing `secretH`. -/
@[expose]
def directThreatModel : ThreatModel DirectVar DirectSort (Fin 3) ℤ where
  vinst := {(2 : Fin 3)}
  memObs _ v := v .secretH

/-- `directBranchProgram` has no original `assert` instructions. -/
theorem directBranch_noAssert (i : Fin 3) : ¬ (directBranchProgram.instr i).isAssert := by
  match i with
  | ⟨0, _⟩ => simp [directBranchProgram]
  | ⟨1, _⟩ => simp [directBranchProgram]
  | ⟨2, _⟩ => simp [directBranchProgram]

/-- `directBranchProgram` is SAFE in standard semantics `M`. -/
theorem directBranch_standard_safe :
    directBranchProgram.toTransitionSystem.IsSafe Program.bad := by
  refine TransitionSystem.safe_of_safeInductiveInvariant (inv := fun s ↦ s.pc ≠ .bot) ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [Program.init_toTransitionSystem, directBranchProgram] at hs
    rw [hs.1]; intro h; cases h
  · intro s s' hne htr
    rw [Program.tr_toTransitionSystem] at htr
    cases hpc : s.pc with
    | bot => exact absurd hpc hne
    | inst i =>
      have hst := (directBranchProgram.tr_iff_instStep hpc).mp htr
      match i with
      | ⟨0, _⟩ =>
        rw [directBranchProgram.instStep_condBranch rfl] at hst
        rcases hst.2 with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] <;> intro h <;> cases h
      | ⟨1, _⟩ =>
        rw [directBranchProgram.instStep_uncond rfl] at hst
        rw [hst.2]; intro h; cases h
      | ⟨2, _⟩ =>
        rw [directBranchProgram.instStep_uncond rfl] at hst
        rw [hst.2]; intro h; cases h
  · intro s hne hbad; exact hne hbad

/-- `directBranchProgram` is Constant-Time Secure in standard semantics `M`: in `M`, `pubX = 0`
always holds, so the branch always takes location `1` and location `2` is unreachable. -/
theorem directBranch_constant_time_secure :
    directBranchProgram.IsConstantTimeSecure directHigh directThreatModel := by
  have hinv_M : ∀ s, directBranchProgram.toTransitionSystem.Reachable s →
      (s.pc = .inst 0 ∨ s.pc = .inst 1) ∧ s.vars .pubX = 0 := by
    have hsi : directBranchProgram.toTransitionSystem.IsSafeInductiveInvariant (fun _ ↦ False)
        (fun s ↦ (s.pc = .inst 0 ∨ s.pc = .inst 1) ∧ s.vars .pubX = 0) := by
      refine ⟨?_, ?_, fun _ _ h ↦ h⟩
      · intro s hs
        simp only [Program.init_toTransitionSystem, directBranchProgram] at hs
        exact ⟨Or.inl hs.1, hs.2⟩
      · intro s s' ⟨hpc_or, hx⟩ htr
        rw [Program.tr_toTransitionSystem] at htr
        rcases hpc_or with hpc | hpc
        · have hst := (directBranchProgram.tr_iff_instStep hpc).mp htr
          rw [directBranchProgram.instStep_condBranch rfl] at hst
          rcases hst.2 with ⟨_, hp⟩ | ⟨hnc, _⟩
          · exact ⟨Or.inr hp, by rw [hst.1]; exact hx⟩
          · exact absurd hx hnc
        · have hst := (directBranchProgram.tr_iff_instStep hpc).mp htr
          rw [directBranchProgram.instStep_uncond rfl] at hst
          exact ⟨Or.inr hst.2, by rw [hst.1]; exact hx⟩
    exact fun s hr ↦ hsi.reachable_imp hr
  rw [Program.isConstantTimeSecure_iff]
  intro π₁ π₂ hex₁ hex₂ hlen _
  have hpc_all : ∀ (t : ℕ) (ht₁ : t < π₁.length) (ht₂ : t < π₂.length), π₁[t].pc = π₂[t].pc := by
    intro t
    cases t with
    | zero =>
      intro ht₁ ht₂
      have hi₁ := hex₁.head_init; have hi₂ := hex₂.head_init
      rw [List.head_eq_getElem] at hi₁ hi₂
      simp only [Program.init_toTransitionSystem, directBranchProgram] at hi₁ hi₂
      rw [hi₁.1, hi₂.1]
    | succ t =>
      intro ht₁ ht₂
      have h1 := hinv_M _ (hex₁.mem_reachable (by omega : t < π₁.length))
      have h2 := hinv_M _ (hex₂.mem_reachable (by omega : t < π₂.length))
      have hs₁ := (TransitionSystem.isPath_iff_index.mp hex₁.isPath).2 t ht₁
      have hs₂ := (TransitionSystem.isPath_iff_index.mp hex₂.isPath).2 t ht₂
      rw [Program.tr_toTransitionSystem] at hs₁ hs₂
      have hnext : ∀ {s s' : ProgramState DirectVar DirectSort (Fin 3)},
          directBranchProgram.tr s s' → (s.pc = .inst 0 ∨ s.pc = .inst 1) →
          s.vars .pubX = 0 → s'.pc = .inst 1 := by
        intro s s' htr hp hx
        rcases hp with hp | hp
        · have hst := (directBranchProgram.tr_iff_instStep hp).mp htr
          rw [directBranchProgram.instStep_condBranch rfl] at hst
          rcases hst.2 with ⟨_, hp'⟩ | ⟨hnc, _⟩
          · exact hp'
          · exact absurd hx hnc
        · have hst := (directBranchProgram.tr_iff_instStep hp).mp htr
          rw [directBranchProgram.instStep_uncond rfl] at hst
          exact hst.2
      rw [hnext hs₁ h1.1 h1.2, hnext hs₂ h2.1 h2.2]
  intro t ht₁ ht₂
  rw [stateIndistinguishable_iff]
  refine ⟨hpc_all t ht₁ ht₂, fun i hpc hi ↦ ?_⟩
  have hi2 : i = 2 := Set.mem_singleton_iff.mp hi
  subst hi2
  rcases (hinv_M _ (hex₁.mem_reachable ht₁)).1 with h | h <;> rw [h] at hpc <;> cases hpc

/-- **Formalization Note 1 counterexample (`main.tex:773` vs. `thm:correctness`)**:
Under the literal unfenced assertion formula `τ̂_{a_i}` of `main.tex:773` (`specTSUnfenced`),
for every speculation bound `k > 1` (including unbounded speculation `k = ⊤`) and **every**
fence set `B : Set (Fin 3)` (even fencing every instruction `B = Set.univ`),
`directBranchProgram` remains UNSAFE via a 2-step execution reaching `pc = ⊥`. -/
theorem unfenced_assert_counterexample {k : WithTop ℕ} (hk : (1 : WithTop ℕ) < k)
    (B : Set (Fin 3)) :
    (specTSUnfenced directBranchProgram directThreatModel.vinst k B).IsUnsafe specBad := by
  classical
  let M := specTSUnfenced directBranchProgram directThreatModel.vinst k B
  let v₀ : Valuation DirectVar DirectSort := fun _ ↦ (0 : ℤ)
  let fB : Fin 3 → Bool := fun i ↦ decide (i ∈ B)
  let π : List (SpecState DirectVar DirectSort (Fin 3)) :=
    [ ⟨v₀, .inst 0, 0, fB⟩, ⟨v₀, .check 2, 1, fB⟩, ⟨v₀, .bot, 1, fB⟩ ]
  have hlt0 : ((0 : ℕ) : WithTop ℕ) < k := lt_trans (by norm_cast) hk
  have hlt1 : ((1 : ℕ) : WithTop ℕ) < k := hk
  have hstep1 : M.tr ⟨v₀, .check 2, 1, fB⟩ ⟨v₀, .bot, 1, fB⟩ :=
    ⟨.step, Or.inr ⟨hlt1, Or.inr ⟨Nat.zero_lt_succ 0, rfl, rfl⟩⟩⟩
  have hstep0 : M.tr ⟨v₀, .inst 0, 0, fB⟩ ⟨v₀, .check 2, 1, fB⟩ := by
    refine ⟨.step, Or.inr ⟨hlt0, Or.inr ⟨by simp, rfl, ?_⟩⟩⟩
    rw [specInstStep_condBranch rfl]
    exact ⟨rfl, rfl, Or.inr ⟨SpecPC.isRedirect_check_of_mem (Set.mem_singleton _),
      Or.inr ⟨Or.inl rfl, rfl⟩⟩⟩
  have hex : M.IsExecution π := by
    refine TransitionSystem.IsExecution.mk (by simp [π]) ?_ ?_
    · change specInit directBranchProgram B _
      exact ⟨⟨v₀, .inst 0⟩, by simp [directBranchProgram, v₀], rfl, rfl, rfl,
        fun i ↦ by simp [π, fB]⟩
    · exact ((M.isPath_singleton _).cons hstep1).cons hstep0
  rw [TransitionSystem.isUnsafe_iff_exists_counterexample]
  exact ⟨2, TransitionSystem.hasCounterexample_iff.mpr ⟨π, hex, rfl, rfl⟩⟩

/-- Under the repaired fenced `τ̂_{a_i}` (matching Figure 1(c), `main.tex:279-280`), fencing
location `2` makes `directBranchProgram` SAFE for every speculation bound `k`. -/
theorem directBranch_repaired_safe (k : WithTop ℕ) :
    (specTS directBranchProgram directThreatModel.vinst k {(2 : Fin 3)}).IsSafe specBad :=
  specTS_safe_of_beforeMemory_fenced directBranch_standard_safe directBranch_noAssert Set.Subset.rfl

/-- Constructive SPACER termination witness on `directBranchProgram` (`k = ⊤`): for every fence
set `B : Finset (Fin 3)` and every valid incremental `SpacerState`, the SPACER rule calculus
reaches either `CanReturnSafe` (when `2 ∈ B`) or `CanReturnCex` (when `2 ∉ B`). -/
theorem directBranch_spacer_terminates :
    ∀ (B : Finset (Fin 3)) (sp : SpacerState (CoreSpecState DirectVar DirectSort (Fin 3))),
      SpacerInvariant (coreSpecTS directBranchProgram directThreatModel.vinst ⊤ (B : Set (Fin 3)))
        coreSpecBad sp →
      ∃ sp', Relation.ReflTransGen
        (SpacerStep (coreSpecTS directBranchProgram directThreatModel.vinst ⊤ (B : Set (Fin 3)))
          coreSpecBad) sp sp' ∧
        (sp'.CanReturnSafe coreSpecBad ∨ sp'.CanReturnCex) := by
  intro B sp hinv
  let M := coreSpecTS directBranchProgram directThreatModel.vinst ⊤ (B : Set (Fin 3))
  by_cases h2 : (2 : Fin 3) ∈ B
  · have hsafe_spec :
        (specTS directBranchProgram directThreatModel.vinst ⊤ (B : Set (Fin 3))).IsSafe
          specBad :=
      specTS_safe_of_beforeMemory_fenced directBranch_standard_safe directBranch_noAssert
        (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr h2))
    have hsafe_core : M.IsSafe coreSpecBad := coreSpecTS_isSafe_iff.mpr hsafe_spec
    obtain ⟨sp', hrun, hs⟩ := spacer_terminates_on_safe hsafe_core hinv
    exact ⟨sp', hrun, Or.inl hs⟩
  · -- When `2 ∉ B`, `(0, 0) → (.check 2, 1) → (.bot, 1)` is a 2-step counterexample in `M`.
    let v₀ : Valuation DirectVar DirectSort := fun _ ↦ (0 : ℤ)
    let s₀ : CoreSpecState DirectVar DirectSort (Fin 3) := ⟨v₀, .inst 0, 0⟩
    let s₁ : CoreSpecState DirectVar DirectSort (Fin 3) := ⟨v₀, .check 2, 1⟩
    let s₂ : CoreSpecState DirectVar DirectSort (Fin 3) := ⟨v₀, .bot, 1⟩
    let fB : Fin 3 → Bool := fun i ↦ decide (i ∈ B)
    have hfB : ∀ l, fB l = true ↔ l ∈ (B : Set (Fin 3)) := fun l ↦ by simp [fB]
    have hinit0 : s₀ ∈ M.init := ⟨⟨v₀, .inst 0⟩, by simp [directBranchProgram, v₀], rfl, rfl, rfl⟩
    have htr01 : M.tr s₀ s₁ := by
      refine ⟨.step, fB, hfB, Or.inr ⟨WithTop.coe_lt_top _, ?_⟩⟩
      simp only [CoreSpecState.toSpec_pc, CoreSpecState.toSpec_spec, s₀]
      refine Or.inr ⟨by simp, trivial, ?_⟩
      rw [specInstStep_condBranch rfl]
      exact ⟨rfl, rfl, Or.inr ⟨SpecPC.isRedirect_check_of_mem (Set.mem_singleton _),
        Or.inr ⟨Or.inl rfl, rfl⟩⟩⟩
    have htr12 : M.tr s₁ s₂ := by
      refine ⟨.step, fB, hfB, Or.inr ⟨WithTop.coe_lt_top _, ?_⟩⟩
      simp only [CoreSpecState.toSpec_pc, CoreSpecState.toSpec_spec,
        CoreSpecState.toSpec_fences, s₁]
      refine Or.inr (Or.inr ⟨by simp [fB, h2], by omega, trivial, ?_⟩)
      ext <;> simp [s₂]
    -- Once `sp.level ≥ 2`, `candidate` + 2 `predecessor` steps reach `CanReturnCex`.
    have hfrom_ge2 : ∀ spA, SpacerInvariant M coreSpecBad spA → 2 ≤ spA.level →
        ∃ sp', Relation.ReflTransGen (SpacerStep M coreSpecBad) spA sp' ∧ sp'.CanReturnCex := by
      intro spA hinvA hlevA
      have hr0 : M.ReachableIn 0 s₀ := .init hinit0
      have hr1 : M.ReachableIn 1 s₁ := hr0.step htr01
      have hr2 : M.ReachableIn 2 s₂ := hr1.step htr12
      let sp1 : SpacerState (CoreSpecState DirectVar DirectSort (Fin 3)) :=
        { spA with queue := insert (fun c ↦ c = s₂, spA.level) spA.queue }
      have hst1 : SpacerStep M coreSpecBad spA sp1 := by
        refine .candidate ⟨s₂, rfl⟩ (fun c hc ↦ ?_)
        subst hc
        exact ⟨hinvA.frame_overapprox (hr2.le_mono hlevA), rfl⟩
      have hq1 : (fun c ↦ c = s₂, (spA.level - 1) + 1) ∈ sp1.queue := by
        have hidx : (spA.level - 1) + 1 = spA.level := by omega
        rw [hidx]; exact Set.mem_insert _ _
      let sp2 : SpacerState (CoreSpecState DirectVar DirectSort (Fin 3)) :=
        { sp1 with queue := insert (fun c ↦ c = s₁, spA.level - 1) sp1.queue }
      have hst2 : SpacerStep M coreSpecBad sp1 sp2 := by
        refine .predecessor hq1 (m₁ := fun c ↦ c = s₂) (fun _ h ↦ h) ⟨s₁, s₂, rfl, rfl⟩ ?_
        rintro c₀ c₁ rfl rfl
        exact ⟨hinvA.frame_overapprox (hr1.le_mono (by omega)), htr12, rfl⟩
      have hq2 : (fun c ↦ c = s₁, (spA.level - 2) + 1) ∈ sp2.queue := by
        have hidx : (spA.level - 2) + 1 = spA.level - 1 := by omega
        rw [hidx]; exact Set.mem_insert _ _
      let sp3 : SpacerState (CoreSpecState DirectVar DirectSort (Fin 3)) :=
        { sp2 with queue := insert (fun c ↦ c = s₀, spA.level - 2) sp2.queue }
      have hst3 : SpacerStep M coreSpecBad sp2 sp3 := by
        refine .predecessor hq2 (m₁ := fun c ↦ c = s₁) (fun _ h ↦ h) ⟨s₀, s₁, rfl, rfl⟩ ?_
        rintro c₀ c₁ rfl rfl
        exact ⟨hinvA.frame_overapprox (hr0.le_mono (by omega)), htr01, rfl⟩
      refine ⟨sp3, ((Relation.ReflTransGen.single hst1).tail hst2).tail hst3, ?_⟩
      rw [SpacerState.canReturnCex_iff]
      exact ⟨fun c ↦ c = s₀, spA.level - 2, s₀, Set.mem_insert _ _, rfl,
        hinvA.init_le_reach s₀ hinit0⟩
    -- From `sp.level = 1`, either `unfold` fires directly or
    -- `candidate` + `newLemma` + `unfold` reaches `level = 2`.
    have hfrom_eq1 : ∀ spA, SpacerInvariant M coreSpecBad spA → spA.level = 1 →
        ∃ spB, Relation.ReflTransGen (SpacerStep M coreSpecBad) spA spB ∧ spB.level = 2 := by
      intro spA hinvA hlev1
      by_cases hsafe1 : ∀ c, c ∈ spA.frames spA.level → ¬ coreSpecBad c
      · exact ⟨{ spA with level := spA.level + 1 }, .single (.unfold hsafe1),
          by dsimp; omega⟩
      · push Not at hsafe1
        rcases hsafe1 with ⟨c₀, hfr₀, hbad₀⟩
        let spR : SpacerState (CoreSpecState DirectVar DirectSort (Fin 3)) :=
          { spA with reach := M.init }
        have hstR : SpacerStep M coreSpecBad spA spR := .resetReach
        let spC : SpacerState (CoreSpecState DirectVar DirectSort (Fin 3)) :=
          { spR with queue := insert (fun c ↦ c = c₀, spR.level) spR.queue }
        have hstC : SpacerStep M coreSpecBad spR spC :=
          .candidate ⟨c₀, rfl⟩ (fun c hc ↦ hc ▸ ⟨hfr₀, hbad₀⟩)
        have hqC : (fun c ↦ c = c₀, 0 + 1) ∈ spC.queue := by
          simp only [spC, spR, hlev1, Nat.zero_add, Set.mem_insert_iff, true_or]
        let spL : SpacerState (CoreSpecState DirectVar DirectSort (Fin 3)) :=
          { spC with
            frames := fun j ↦
              if j ≤ 1 then { c | c ∈ spC.frames j ∧ c.pc ≠ .bot } else spC.frames j }
        have hstL : SpacerStep M coreSpecBad spC spL := by
          refine .newLemma (j := 0) (by dsimp [spC, spR]; omega) hqC ?_ ?_ ?_
          · intro c hpc heq
            exact hpc (heq ▸ hbad₀)
          · rintro c ⟨s', hs', _, hpc, _⟩
            simp only [directBranchProgram] at hs'
            rw [hpc, hs'.1]; intro h; cases h
          · intro c c' _ hf0 ⟨μ, f, _, hμ⟩
            rcases hinvA.frame0_le_init c hf0 with ⟨s', hs', _, hpc, hsp0⟩
            simp only [directBranchProgram] at hs'
            have hpc0 : c.pc = .inst 0 := by rw [hpc, hs'.1]; rfl
            rcases hμ with ⟨hle, _, _⟩ | ⟨_, hbody⟩
            · exact absurd (WithTop.coe_lt_top c.spec) (not_lt_of_ge hle)
            · simp only [CoreSpecState.toSpec_pc, CoreSpecState.toSpec_spec, hpc0] at hbody
              rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, hst⟩
              · omega
              · rw [specInstStep_condBranch rfl] at hst
                rcases hst.2.2 with ⟨hred, _⟩ | ⟨hred, _⟩ <;>
                  exact SpecPC.ne_bot_of_isRedirect hred
        have hsafe1' : ∀ c, c ∈ spL.frames spL.level → ¬ coreSpecBad c := by
          intro c hc
          have hlevL : spL.level = 1 := hlev1
          rw [hlevL] at hc
          simp only [spL, le_refl, ↓reduceIte, Set.mem_ofPred_eq] at hc
          exact hc.2
        exact ⟨{ spL with level := spL.level + 1 },
          (((Relation.ReflTransGen.single hstR).tail hstC).tail hstL).tail (.unfold hsafe1'),
          by dsimp [spL, spC, spR]; omega⟩
    by_cases hge2 : 2 ≤ sp.level
    · obtain ⟨sp', hrun, hcex⟩ := hfrom_ge2 sp hinv hge2
      exact ⟨sp', hrun, Or.inr hcex⟩
    · by_cases h1 : sp.level = 1
      · obtain ⟨spB, hrun1, hlevB⟩ := hfrom_eq1 sp hinv h1
        obtain ⟨sp', hrun2, hcex⟩ := hfrom_ge2 spB (hinv.rtc_step hrun1) (by omega)
        exact ⟨sp', hrun1.trans hrun2, Or.inr hcex⟩
      · have h0 : sp.level = 0 := by omega
        have hsafe0 : ∀ c, c ∈ sp.frames sp.level → ¬ coreSpecBad c := by
          intro c hc
          rw [h0] at hc
          rcases hinv.frame0_le_init c hc with ⟨s', hs', _, hpc, _⟩
          simp only [directBranchProgram] at hs'
          rw [hs'.1] at hpc
          simp only [coreSpecBad_iff, hpc]; intro h; cases h
        let sp1 := { sp with level := sp.level + 1 }
        have hst0 : SpacerStep M coreSpecBad sp sp1 := .unfold hsafe0
        obtain ⟨spB, hrun1, hlevB⟩ := hfrom_eq1 sp1 (hinv.step hst0) (by dsimp [sp1]; omega)
        obtain ⟨sp', hrun2, hcex⟩ :=
          hfrom_ge2 spB ((hinv.step hst0).rtc_step hrun1) (by omega)
        exact ⟨sp', ((Relation.ReflTransGen.single hst0).trans hrun1).trans hrun2, Or.inr hcex⟩

/-- Joint non-vacuity witness instantiating Theorem 1 (`thm_correctness`),
`thm_correctness_security`, `thm_correctness_afterBranch`, and `thm_correctness_beforeMemory`
unconditionally on `directBranchProgram` (`B₀ = ∅`, `k = ⊤`). -/
theorem thm_correctness_joint_nonvacuity :
    (∃ st_final,
      Relation.ReflTransGen (CureSpecStep directBranchProgram directThreatModel.vinst ⊤ Set.univ)
        (CureSpecState.init directBranchProgram directThreatModel.vinst ⊤ ∅) st_final ∧
      (specTS directBranchProgram directThreatModel.vinst ⊤ (st_final.fences : Set (Fin 3))).IsSafe
        specBad ∧
      IsSpecConstantTimeSecure directBranchProgram directHigh directThreatModel ⊤
        (st_final.fences : Set (Fin 3))) ∧
    (∃ st_ab,
      Relation.ReflTransGen
        (CureSpecStep directBranchProgram directThreatModel.vinst ⊤
          (afterBranchTargets directBranchProgram))
        (CureSpecState.init directBranchProgram directThreatModel.vinst ⊤ ∅) st_ab ∧
      (specTS directBranchProgram directThreatModel.vinst ⊤ (st_ab.fences : Set (Fin 3))).IsSafe
        specBad) ∧
    (∃ st_bm,
      Relation.ReflTransGen
        (CureSpecStep directBranchProgram directThreatModel.vinst ⊤ directThreatModel.vinst)
        (CureSpecState.init directBranchProgram directThreatModel.vinst ⊤ ∅) st_bm ∧
      (specTS directBranchProgram directThreatModel.vinst ⊤ (st_bm.fences : Set (Fin 3))).IsSafe
        specBad) := by
  have hk : (0 : WithTop ℕ) < ⊤ := WithTop.coe_lt_top 0
  obtain ⟨st₁, hr₁, hs₁, hct₁⟩ := thm_correctness_security hk ∅
    directBranch_standard_safe directBranch_constant_time_secure directBranch_spacer_terminates
  obtain ⟨st₂, hr₂, _, _, hs₂⟩ := thm_correctness_afterBranch hk ∅
    directBranch_standard_safe directBranch_spacer_terminates
  obtain ⟨st₃, hr₃, _, _, hs₃⟩ := thm_correctness_beforeMemory ∅
    directBranch_standard_safe directBranch_noAssert directBranch_spacer_terminates
  exact ⟨⟨st₁, hr₁, hs₁, hct₁⟩, ⟨st₂, hr₂, hs₂⟩, ⟨st₃, hr₃, hs₃⟩⟩

/-!
## 3. Formalization Note 2 Counterexample: Literal `F_0 = Init̂` Over Full `SpecState`
-/

/-- **Formalization Note 2 counterexample (`main.tex:889, 869, 905-907`)**:
If SPACER initializes `F_0 := specInit P B` over full `SpecState` (retaining `¬fence_i` for
`i ∉ B`) and `AddFence` updates `Init̂` to `specInit P (insert i B)` without updating `F_0`,
then `Init̂_i` and `F_0` are disjoint; in particular, whenever `P.init` is nonempty,
`Init̂_i → F_0` fails. This justifies maintaining incremental PDR frames over the fence-independent
projection `CoreSpecState` (`spacerInvariant_addFence`). -/
theorem literal_init_frame_broken_by_addFence {Var : Type*} {SortOf : Var → Type*} {Loc : Type*}
    {P : Program Var SortOf Loc} {B : Set Loc} {i : Loc}
    (hne : ∃ s₀, s₀ ∈ P.init) (hni : i ∉ B) :
    (∀ s, ¬ (specInit P (insert i B) s ∧ specInit P B s)) ∧
    ¬ (∀ s, specInit P (insert i B) s → specInit P B s) := by
  have hdisj : ∀ s, ¬ (specInit P (insert i B) s ∧ specInit P B s) := by
    rintro s ⟨h₁, h₂⟩
    have htrue : s.fences i = true := specInit_addFence_self h₁
    rcases h₂ with ⟨_, _, _, _, _, hf₂⟩
    exact hni ((hf₂ i).mp htrue)
  refine ⟨hdisj, fun himp ↦ ?_⟩
  rcases hne with ⟨s₀, hs₀⟩
  obtain ⟨shat, hinit_ins, _⟩ := simRel_init P (insert i B) hs₀
  exact hdisj shat ⟨hinit_ins, himp shat hinit_ins⟩

/-- Concrete instantiation of `literal_init_frame_broken_by_addFence` on `spectreProgram` when
adding the fence at `readA` (`B = ∅`, `i = .readA`). -/
theorem spectre_literal_init_frame_broken :
    ¬ (∀ s, specInit spectreProgram {SpectreLoc.readA} s → specInit spectreProgram ∅ s) := by
  simpa using (literal_init_frame_broken_by_addFence (P := spectreProgram) (B := ∅) (i := .readA)
    ⟨⟨spectreLeakVal 1, .inst .branch⟩, by simp [spectreProgram, spectreLeakVal]⟩
    (Set.notMem_empty _)).2

end Papers.arxiv_2305_10092
