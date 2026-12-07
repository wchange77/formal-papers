module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31030.EnumeratorNextProg
public import Papers.arxiv_2606_31030.EnumeratorExample2

/-!
# Optimal Compressed-Space Contextual Pattern Matching Enumerator (Theorem 2, Section 4)

This module proves **Theorem 2** (`thm:enumerate`, Navarro & Olivares, `arXiv:2606.31030`,
Section 4, `main.tex:564-566`): on a static compressed index of size `≤ 3491 * ē_T + 201` machine
words (`O(ē_T)` space, without storing `T`), for every non-empty sentinel-free pattern `P[1..m]`
and context length `λ`, `enumInitCode w` preprocesses `P` in `O(m)` worst-case time
(`≤ 400700 * m + 260` instructions, zero weighted-ancestor queries) into an `O(λ + 1)`-word
persistent state buffer (`enumStateSize λ = 10 * λ + 32` words), after which successive calls to
`enumNextCode w` enumerate all `occ` contextual occurrences of `P` with worst-case delay
`O(1 + log log(λ + 2))` (`≤ 26000600 + 320 * (Nat.log 2 (Nat.log 2 (λ + 2) + 2) + 1)` instructions
per call), touching only `[statePtr, statePtr + enumStateSize λ)` on every step, and terminate with
`hasNext = 0` on the `(occ + 1)`-st call.

## Main results

* `Papers.arxiv_2606_31030.Enumerator.contextual_pattern_matching_enumerator`: **Theorem 2**
  (`thm:enumerate`, `main.tex:564-566`).
* `Papers.arxiv_2606_31030.Enumerator.contextual_enumerator_witness`: unconditional
  non-degenerate joint witness on `"alabaralalabarda$"` (`P = "a"`, `λ = 2`, `occ = 7`).
-/

public section

namespace Papers.arxiv_2606_31030.Enumerator

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.CDAWGGrammar
open Papers.arxiv_2606_31030.Contextual

/-! ## Section 1: Multi-step iterator execution lemma -/

private theorem enumRunLoop {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel lam baseAddr statePtr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    (hdisj_ist : baseAddr + idx.span ≤ statePtr ∨ statePtr + enumStateSize lam ≤ baseAddr) :
    ∀ (k : ℕ) (x : Data 1200) (st : EnumModelState S sentinel),
      st.Valid hno P lam →
      (st.remOut hno P.length lam).length = k →
      x.regs EnumReg.base = baseAddr →
      x.regs EnumReg.statePtr = statePtr →
      idx.Rep baseAddr x.mem →
      EnumStateRep P.length lam statePtr st x.mem →
      ∃ (step : Fin (k + 1) → Data 1200) (yEnd : Data 1200),
        step 0 = x ∧
        (∀ i : Fin k,
          ExecWithin w (enumNextCode w) (step i.castSucc) (step i.succ)
            (26000600 + 320 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
          (∀ a, a < statePtr ∨ statePtr + enumStateSize lam ≤ a →
            (step i.succ).mem a = (step i.castSucc).mem a) ∧
          (step i.succ).regs EnumReg.hasNext = 1) ∧
        (st.remOut hno P.length lam).Perm
          (List.ofFn fun i : Fin k => (step i.succ).regs EnumReg.outPos) ∧
        ExecWithin w (enumNextCode w) (step (Fin.last k)) yEnd
          (26000600 + 320 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
        (∀ a, a < statePtr ∨ statePtr + enumStateSize lam ≤ a →
          yEnd.mem a = (step (Fin.last k)).mem a) ∧
        yEnd.regs EnumReg.hasNext = 0 := by
  intro k; induction k with
  | zero =>
    intro x st hval hlen hxb hxst hrep hsrep
    have hnil : st.remOut hno P.length lam = [] := List.eq_nil_of_length_eq_zero hlen
    obtain ⟨yEnd, _, hex, hyout, _, _, _, _, _, hdone, _⟩ :=
      enumNextCode_spec hw idx hSlen hidx_arena hst_arena hdisj_ist hval hxb hxst hrep hsrep
    refine ⟨fun _ => x, yEnd, rfl, fun i => Fin.elim0 i, ?_, hex, hyout, (hdone hnil).1⟩
    rw [hnil]; simp
  | succ k' ih =>
    intro x st hval hlen hxb hxst hrep hsrep
    have hne : st.remOut hno P.length lam ≠ [] := by
      intro hn; rw [hn] at hlen; simp at hlen
    obtain ⟨x₁, st₁, hex1, hx1out, hx1b, hx1st, hx1rep, hx1srep, hx1val, _, hstep1⟩ :=
      enumNextCode_spec hw idx hSlen hidx_arena hst_arena hdisj_ist hval hxb hxst hrep hsrep
    obtain ⟨hx1has, hperm1⟩ := hstep1 hne
    have hlen1 : (st₁.remOut hno P.length lam).length = k' := by
      have := hperm1.length_eq; simp only [List.length_cons] at this; omega
    obtain ⟨step₁, yEnd, hstep₁0, hsteps₁, hperm₁, hexEnd, houtEnd, hhasEnd⟩ :=
      ih x₁ st₁ hx1val hlen1 hx1b hx1st hx1rep hx1srep
    refine ⟨Fin.cons x step₁, yEnd, by simp, fun i => ?_, ?_, ?_, ?_, hhasEnd⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa [Fin.cons_zero, Fin.cons_succ, hstep₁0] using ⟨hex1, hx1out, hx1has⟩
      · simpa [Fin.cons_succ] using hsteps₁ j
    · rw [List.ofFn_succ]
      simp only [Fin.cons_succ, hstep₁0]
      exact hperm1.trans (hperm₁.cons _)
    · have hlast : Fin.last (k' + 1) = (Fin.last k').succ := rfl
      simpa only [hlast, Fin.cons_succ] using hexEnd
    · have hlast : Fin.last (k' + 1) = (Fin.last k').succ := rfl
      simpa only [hlast, Fin.cons_succ] using houtEnd

/-! ## Section 2: Theorem 2 (`thm:enumerate`, `main.tex:564-566`) -/

/-- **Theorem 2 (`thm:enumerate`, Navarro & Olivares, `arXiv:2606.31030`, `main.tex:564-566`)**:
For any sentinel-terminated text `T` (`1 < T.length`), there exists a static compressed index of
size `span ≤ 3491 * eBar (body T) sentinel + 201` machine words (`O(ē_T)` space, without storing
`T`) such that for every non-empty sentinel-free pattern `P[1..m]` and context length `λ`:
1. `enumInitCode w` preprocesses `P` in `O(m)` worst-case time (`≤ 400700 * m + 260` instructions,
   zero weighted-ancestor queries) into an `O(λ + 1)`-word persistent state buffer
   `[statePtr, statePtr + enumStateSize λ)` (`enumStateSize λ = 10 * λ + 32`).
2. `occ T P sentinel λ` successive calls to `enumNextCode w` each run in worst-case delay
   `O(1 + log log(λ + 2))` (`≤ 26000600 + 320 * (Nat.log 2 (Nat.log 2 (λ + 2) + 2) + 1)`
   instructions), modify ONLY `[statePtr, statePtr + enumStateSize λ)`, and return `hasNext = 1`,
   yielding a list `out` satisfying `SolvesContextualPM T P sentinel λ out` with
   `out.length = occ T P sentinel λ`.
3. One final call to `enumNextCode w` runs in the same worst-case delay, modifies ONLY
   `[statePtr, statePtr + enumStateSize λ)`, and signals exhaustion with `hasNext = 0`. -/
theorem contextual_pattern_matching_enumerator {w baseAddr sentinel : ℕ} (hw : 4 ≤ w)
    (T : List ℕ) (hT : HasSentinel T sentinel) (hbody_pos : 0 < (body T).length)
    (hTfit : ∀ c ∈ T, Fits w c) (hTlen : Fits w (T.length + 1))
    (hidx_bound : Fits w (baseAddr + (3491 * eBar (body T) sentinel + 201)))
    (bg : ℕ → ℕ) (hbg : ∀ a, Fits w (bg a)) :
    ∃ (span : ℕ) (mem : ℕ → ℕ),
      span ≤ 3491 * eBar (body T) sentinel + 201 ∧
      (∀ a, a < baseAddr ∨ baseAddr + span ≤ a → mem a = bg a) ∧
      (∀ a, Fits w (mem a)) ∧
      ∀ (P : List ℕ) (lam patPtr scratchAddr statePtr : ℕ),
        0 < P.length → sentinel ∉ P → (∀ c ∈ P, Fits w c) →
        Fits w (P.length + lam + T.length + 1) →
        Fits w (patPtr + P.length) →
        Fits w (scratchAddr + 5 * P.length + 16) →
        Fits w (statePtr + enumStateSize lam) →
        (baseAddr + span ≤ scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ baseAddr) →
        (patPtr + P.length ≤ scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ patPtr) →
        (baseAddr + span ≤ statePtr ∨ statePtr + enumStateSize lam ≤ baseAddr) →
        ∀ (x : Data 1200),
          (∀ a, baseAddr ≤ a → a < baseAddr + span → x.mem a = mem a) →
          (∀ i (hi : i < P.length), x.mem (patPtr + i) = P[i]'hi) →
          x.regs EnumReg.base = baseAddr →
          x.regs EnumReg.statePtr = statePtr →
          x.regs EnumReg.patPtr = patPtr →
          x.regs EnumReg.patLen = P.length →
          x.regs EnumReg.lam = lam →
          x.regs EnumReg.scratch = scratchAddr →
          ∃ (yInit : Data 1200) (step : Fin (occ T P sentinel lam + 1) → Data 1200)
            (yEnd : Data 1200),
            ExecWithin w (enumInitCode w) x yInit (400700 * P.length + 260) ∧
            (∀ a, (a < scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ a) →
              (a < statePtr ∨ statePtr + enumStateSize lam ≤ a) → yInit.mem a = x.mem a) ∧
            step 0 = yInit ∧
            (∀ i : Fin (occ T P sentinel lam),
              ExecWithin w (enumNextCode w) (step i.castSucc) (step i.succ)
                (26000600 + 320 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
              (∀ a, a < statePtr ∨ statePtr + enumStateSize lam ≤ a →
                (step i.succ).mem a = (step i.castSucc).mem a) ∧
              (step i.succ).regs EnumReg.hasNext = 1) ∧
            SolvesContextualPM T P sentinel lam
              (List.ofFn fun i : Fin (occ T P sentinel lam) =>
                (step i.succ).regs EnumReg.outPos) ∧
            ExecWithin w (enumNextCode w) (step (Fin.last (occ T P sentinel lam))) yEnd
              (26000600 + 320 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
            (∀ a, a < statePtr ∨ statePtr + enumStateSize lam ≤ a →
              yEnd.mem a = (step (Fin.last (occ T P sentinel lam))).mem a) ∧
            yEnd.regs EnumReg.hasNext = 0 := by
  have hno : sentinel ∉ body T := sentinel_not_mem_body hT
  have happ : body T ++ [sentinel] = T := body_append_sentinel hT
  have hSfit : ∀ c ∈ body T, Fits w c := fun c hc => hTfit c (by rw [← happ]; simp [hc])
  have hSentFit : Fits w sentinel := hTfit sentinel (by rw [← happ]; simp)
  have h6 : 6 * eRight (body T) sentinel ≤ 2 ^ w := by
    have h1 : eRight (body T) sentinel ≤ eBar (body T) sentinel := eRight_le_eBar _ _
    unfold Fits at hidx_bound; omega
  have hSlen_fit : Fits w ((body T).length + 1) := by
    have := body_length T; have := hT.1; exact hTlen.of_le (by omega)
  obtain ⟨idx⟩ := EnumeratorIndex.exists_index (w := w) (hno := hno) (hpos := hbody_pos)
    (hw_pos := by omega) hw h6 hSlen_fit hSfit hSentFit
  have hsp : idx.span ≤ 3491 * eBar (body T) sentinel + 201 := idx.span_le
  have hidx_arena : Fits w (baseAddr + idx.span) := hidx_bound.of_le (by omega)
  refine ⟨idx.span, idx.writeMem baseAddr bg, hsp,
    fun a ha => idx.writeMem_outside baseAddr bg ha,
    idx.writeMem_fits hw baseAddr bg hbg hidx_arena hSlen_fit hSfit hSentFit, ?_⟩
  intro P lam patPtr scratchAddr statePtr hPpos hPno hPfit hQlen hpat_arena hscr_arena hst_arena
    hdisj_is hdisj_ps hdisj_ist x hxmem hxpat hxb hxst hxp hxm hxlam hxs
  have hrep : idx.Rep baseAddr x.mem :=
    (idx.rep_writeMem baseAddr bg).congr fun a ha1 ha2 => hxmem a ha1 ha2
  have hbl := body_length T
  have hT1 := hT.1
  have hSlen' : Fits w (P.length + lam + (body T).length + 2) := hQlen.of_le (by omega)
  obtain ⟨yInit, st, hexInit, hyoutInit, hyrep, hysrep, hval, hsol0, hlen0, hycall⟩ :=
    enumInitCode_spec hw hPpos hPno hPfit idx hSlen' hidx_arena hst_arena hpat_arena hscr_arena
      hdisj_is hdisj_ps hdisj_ist hxb hxst hxp hxm hxlam hxs hrep hxpat
  rw [happ] at hsol0 hlen0
  obtain ⟨step, yEnd, hstep0, hsteps, hperm, hexEnd, houtEnd, hhasEnd⟩ :=
    enumRunLoop hw idx hSlen' hidx_arena hst_arena hdisj_ist (occ T P sentinel lam) yInit st hval
      hlen0 ((hycall EnumReg.base (by decide)).trans hxb)
      ((hycall EnumReg.statePtr (by decide)).trans hxst) hyrep hysrep
  exact ⟨yInit, step, yEnd, hexInit, hyoutInit, hstep0, hsteps,
    solvesContextualPM_of_perm hsol0 hperm, hexEnd, houtEnd, hhasEnd⟩

/-! ## Section 3: Unconditional non-degenerate joint witness for Theorem 2 -/

/-- **Non-degenerate joint witness for `contextual_pattern_matching_enumerator`**: on the paper's
running example `T = "alabaralalabarda$"` (`ex1Text`, length 17) with `P = "a"` (`[1]`) and
`λ = 2`, all hypotheses of `contextual_pattern_matching_enumerator` hold unconditionally under
`w = 24`, preprocessing runs in `≤ 400700 * 1 + 260` instructions into `52` state words
(`enumStateSize 2 = 52`), and `7` successive calls to `enumNextCode 24` enumerate all `7`
distinct 2-contexts of `"a"` (with worst-case delay bound `26000600 + 320 * 3` per call) followed
by a clean termination call returning `hasNext = 0`. -/
theorem contextual_enumerator_witness :
    occ ex1Text [1] 0 2 = 7 ∧
    ∃ (span : ℕ) (mem : ℕ → ℕ),
      span ≤ 3491 * eBar ex1Body 0 + 201 ∧
      (∀ a, Fits 24 (mem a)) ∧
      ∃ (yInit : Data 1200) (step : Fin 8 → Data 1200) (yEnd : Data 1200),
        let initMem := Function.update mem 13000000 1
        let x : Data 1200 :=
          { regs := fun r =>
              if r = EnumReg.base then 100
              else if r = EnumReg.statePtr then 15000000
              else if r = EnumReg.patPtr then 13000000
              else if r = EnumReg.patLen then 1
              else if r = EnumReg.lam then 2
              else if r = EnumReg.scratch then 14000000
              else 0
            mem := initMem }
        ExecWithin 24 (enumInitCode 24) x yInit (400700 * 1 + 260) ∧
        step 0 = yInit ∧
        (∀ i : Fin 7,
          ExecWithin 24 (enumNextCode 24) (step i.castSucc) (step i.succ)
            (26000600 + 320 * (Nat.log 2 (Nat.log 2 (2 + 2) + 2) + 1)) ∧
          (step i.succ).regs EnumReg.hasNext = 1) ∧
        SolvesContextualPM ex1Text [1] 0 2
          (List.ofFn fun i : Fin 7 => (step i.succ).regs EnumReg.outPos) ∧
        ExecWithin 24 (enumNextCode 24) (step (Fin.last 7)) yEnd
          (26000600 + 320 * (Nat.log 2 (Nat.log 2 (2 + 2) + 2) + 1)) ∧
        yEnd.regs EnumReg.hasNext = 0 := by
  have hocc7 : occ ex1Text [1] 0 2 = 7 := by decide
  have hT : HasSentinel ex1Text 0 := example1_alabaralalabarda.1
  have hbody : body ex1Text = ex1Body := body_append_sentinel_eq ex1Body 0
  have hmcard : (maximalFinset ex1Body 0).card ≤ 289 := by
    have h1 : (maximalFinset ex1Body 0).card ≤ (allSubstrings ex1Body).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (allSubstrings ex1Body).card ≤
        (Finset.range (ex1Body.length + 1) ×ˢ Finset.range (ex1Body.length + 1)).card :=
      Finset.card_image_le
    rw [Finset.card_product, Finset.card_range] at h2
    have hlen : ex1Body.length = 16 := rfl
    rw [hlen] at h2
    omega
  have hall_alph : ∀ c ∈ ex1Body, c ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ) := by decide
  have heBar_le : eBar (body ex1Text) 0 ≤ 3500 := by
    rw [hbody, eBar_eq, eRight_eq_sum_maximal, eLeft_eq_sum_maximal]
    have hR : ∑ w ∈ maximalFinset ex1Body 0, (rightExts ex1Body 0 w).card ≤ 289 * 6 := by
      have hle : ∀ w ∈ maximalFinset ex1Body 0, (rightExts ex1Body 0 w).card ≤ 6 := by
        intro w _
        have hsub : rightExts ex1Body 0 w ⊆ {0, 1, 2, 3, 4, 5} := by
          intro c hc
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
          rw [rightExtChar_eq_dite]
          split_ifs with hlt
          · exact hall_alph _ (List.getElem_mem hlt)
          · decide
        exact le_trans (Finset.card_le_card hsub) (by decide)
      calc ∑ w ∈ maximalFinset ex1Body 0, (rightExts ex1Body 0 w).card
          ≤ ∑ _w ∈ maximalFinset ex1Body 0, 6 := Finset.sum_le_sum hle
        _ = (maximalFinset ex1Body 0).card * 6 := by simp
        _ ≤ 289 * 6 := Nat.mul_le_mul_right 6 hmcard
    have hL : ∑ w ∈ maximalFinset ex1Body 0, (leftExts ex1Body 0 w).card ≤ 289 * 6 := by
      have hle : ∀ w ∈ maximalFinset ex1Body 0, (leftExts ex1Body 0 w).card ≤ 6 := by
        intro w _
        have hsub : leftExts ex1Body 0 w ⊆ {0, 1, 2, 3, 4, 5} := by
          intro c hc
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
          rw [leftExtChar_eq_dite]
          split_ifs with hpos
          · exact hall_alph _ (List.getElem_mem (by have := (mem_occursPos.mp hj).1; omega))
          · decide
        exact le_trans (Finset.card_le_card hsub) (by decide)
      calc ∑ w ∈ maximalFinset ex1Body 0, (leftExts ex1Body 0 w).card
          ≤ ∑ _w ∈ maximalFinset ex1Body 0, 6 := Finset.sum_le_sum hle
        _ = (maximalFinset ex1Body 0).card * 6 := by simp
        _ ≤ 289 * 6 := Nat.mul_le_mul_right 6 hmcard
    omega
  have hidx_bound : Fits 24 (100 + (3491 * eBar (body ex1Text) 0 + 201)) := by
    unfold Fits; omega
  have hTfit : ∀ c ∈ ex1Text, Fits 24 c := by decide
  obtain ⟨span, mem, hsp, _, hmem_fit, hq⟩ :=
    contextual_pattern_matching_enumerator (w := 24) (baseAddr := 100) (by decide) ex1Text hT
      (by rw [hbody]; decide) hTfit (by decide) hidx_bound (fun _ => 0) (fun _ => by decide)
  have hsp_lt : 100 + span ≤ 13000000 := by omega
  let initMem := Function.update mem 13000000 1
  let x : Data 1200 :=
    { regs := fun r =>
        if r = EnumReg.base then 100
        else if r = EnumReg.statePtr then 15000000
        else if r = EnumReg.patPtr then 13000000
        else if r = EnumReg.patLen then 1
        else if r = EnumReg.lam then 2
        else if r = EnumReg.scratch then 14000000
        else 0
      mem := initMem }
  have hrun :=
    hq [1] 2 13000000 14000000 15000000 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (Or.inl (by omega)) (Or.inl (by decide)) (Or.inl (by omega)) x
      (fun a ha1 ha2 => by
        change Function.update mem 13000000 1 a = mem a
        exact Function.update_of_ne (by omega : a ≠ 13000000) 1 mem)
      (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp [x, initMem])
      (by dsimp only [x]; rw [ite_eq_left rfl])
      (by dsimp only [x]; rw [ite_eq_right (by decide), ite_eq_left rfl])
      (by dsimp only [x]; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl])
      (by dsimp only [x]; rw [ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left rfl]; rfl)
      (by dsimp only [x]; rw [ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl])
      (by dsimp only [x]; rw [ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl])
  rw [hocc7] at hrun
  obtain ⟨yInit, step, yEnd, hexInit, _, hstep0, hsteps, hsol, hexEnd, _, hhasEnd⟩ := hrun
  exact ⟨hocc7, span, mem, by rwa [hbody] at hsp, hmem_fit, yInit, step, yEnd, hexInit, hstep0,
    fun i => ⟨(hsteps i).1, (hsteps i).2.2⟩, hsol, hexEnd, hhasEnd⟩

end Papers.arxiv_2606_31030.Enumerator
