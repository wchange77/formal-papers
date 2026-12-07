module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.RMCPrimcodable
public import Papers.arxiv_1910_09072.TM0ToCounterMachine

import Mathlib.Tactic.Ring

/-!
# Minsky Machine Simulation Transducer (`minskyNBT`, Appendix B)

This module constructs the binary configuration encoding `encodeCfg` and the deterministic,
copyless, append-only streaming ω-string transducer `minskyNBT M : FinNBT 2 2` simulating a
two-counter machine `M` step-for-step (Appendix B, `main.tex:1151-1242`, with repaired zero-test
branches), and proves exact single-step and `n`-step bisimulation with `M.step`.

## Main definitions
- `Papers.arxiv_1910_09072.encodeCfg`: encoding `(pc, c, d) ↦ 0^{pc+1} 1 0^c 1 0^d 1^ω`.
- `Papers.arxiv_1910_09072.minskyNBT`: concrete `FinNBT 2 2` simulating `M.step`.

## Main results
- `Papers.arxiv_1910_09072.minskyNBT_rel_encodeCfg`: exact single-step bisimulation.
- `Papers.arxiv_1910_09072.minskyNBT_relPow_encodeCfg`: exact `n`-step bisimulation.
-/

namespace Papers.arxiv_1910_09072

open Cslib Filter Set

public section

/-! ### Prefix-Prepend Helper and Configuration Encoding `encodeCfg` -/

/-- Prepend a finite list `p` to an ω-sequence `s`. -/
@[expose] def prependSeq {A : Type*} (p : List A) (s : ωSequence A) : ωSequence A :=
  ⟨fun n => if h : n < p.length then p[n] else s (n - p.length)⟩

theorem prependSeq_append {A : Type*} (p q : List A) (s : ωSequence A) :
    prependSeq (p ++ q) s = prependSeq p (prependSeq q s) := by
  apply ωSequence.ext; intro n
  change (if h : n < (p ++ q).length then (p ++ q)[n] else s (n - (p ++ q).length)) =
    if h : n < p.length then p[n] else
      if h' : n - p.length < q.length then q[n - p.length] else s (n - p.length - q.length)
  by_cases h1 : n < p.length
  · have h1' : n < p.length + q.length := by omega
    simp [h1, h1', List.getElem_append_left h1]
  · by_cases h2 : n - p.length < q.length
    · have h2' : n < p.length + q.length := by omega
      simp [h1, h2, h2', List.getElem_append_right (Nat.not_lt.mp h1)]
    · have h3' : ¬ (n < p.length + q.length) := by omega
      simp [h1, h2, h3', Nat.sub_sub]

theorem prependSeq_drop_eq {A : Type*} (p₁ p₂ q : List A) (s : ωSequence A) :
    prependSeq (p₂ ++ q) s =
      prependSeq p₂ ⟨fun j => prependSeq (p₁ ++ q) s (p₁.length + j)⟩ := by
  rw [prependSeq_append, prependSeq_append]
  congr 1
  apply ωSequence.ext; intro j
  change prependSeq q s j =
    (if h : p₁.length + j < p₁.length then p₁[p₁.length + j]
      else prependSeq q s (p₁.length + j - p₁.length))
  simp

theorem prependSeq_ones_cons :
    prependSeq [(1 : Fin 2)] ⟨fun _ => 1⟩ = ⟨fun _ => 1⟩ := by
  apply ωSequence.ext; intro n
  change (if h : n < 1 then [(1 : Fin 2)][n] else (1 : Fin 2)) = 1
  split_ifs with h
  · have : n = 0 := by omega
    subst this; rfl
  · rfl

/-- Unary header `0^{k+1} 1` encoding program counter `k`. -/
@[expose] def cfgHdr (k : ℕ) : List (Fin 2) :=
  List.replicate (k + 1) 0 ++ [1]

theorem cfgHdr_eq_append (k : ℕ) : cfgHdr k = List.replicate (k + 1) 0 ++ [1] := rfl

/-- Finite prefix `0^{pc+1} 1 0^c 1 0^d` of `encodeCfg (pc, c, d)`. -/
@[expose] def cfgPrefix (pc c d : ℕ) : List (Fin 2) :=
  cfgHdr pc ++ List.replicate c 0 ++ [1] ++ List.replicate d 0

theorem cfgPrefix_eq_append (pc c d : ℕ) :
    cfgPrefix pc c d = cfgHdr pc ++ List.replicate c 0 ++ [1] ++ List.replicate d 0 := rfl

/-- Encode a two-counter machine configuration `(pc, c, d)` as the binary ω-string
`0^{pc+1} 1 0^c 1 0^d 1^ω` (Appendix B, `main.tex:1151-1154`, padded with `1^ω`). -/
@[expose] def encodeCfg (cfg : ℕ × ℕ × ℕ) : ωSequence (Fin 2) :=
  ⟨fun n =>
    if n < cfg.1 + 1 then 0
    else if n = cfg.1 + 1 then 1
    else if n < cfg.1 + 2 + cfg.2.1 then 0
    else if n = cfg.1 + 2 + cfg.2.1 then 1
    else if n < cfg.1 + 3 + cfg.2.1 + cfg.2.2 then 0
    else 1⟩

private theorem ωSeq_mk_apply {A : Type*} (f : ℕ → A) (n : ℕ) :
    (⟨f⟩ : ωSequence A) n = f n := rfl

private theorem encodeCfg_apply (pc c d n : ℕ) :
    encodeCfg (pc, c, d) n =
      if n < pc + 1 then 0
      else if n = pc + 1 then 1
      else if n < pc + 2 + c then 0
      else if n = pc + 2 + c then 1
      else if n < pc + 3 + c + d then 0
      else 1 := rfl

theorem encodeCfg_eq_zero_of (pc c d n : ℕ)
    (h : n < pc + 1 ∨ (pc + 1 < n ∧ n < pc + 2 + c) ∨
      (pc + 2 + c < n ∧ n < pc + 3 + c + d)) : encodeCfg (pc, c, d) n = 0 := by
  rw [encodeCfg_apply]; split_ifs <;> first | rfl | omega

theorem encodeCfg_eq_one_of (pc c d n : ℕ)
    (h : n = pc + 1 ∨ n = pc + 2 + c ∨ pc + 3 + c + d ≤ n) : encodeCfg (pc, c, d) n = 1 := by
  rw [encodeCfg_apply]; split_ifs <;> first | rfl | omega

theorem encodeCfg_eq_prepend (pc c d : ℕ) :
    encodeCfg (pc, c, d) = prependSeq (cfgPrefix pc c d) ⟨fun _ => 1⟩ := by
  apply ωSequence.ext; intro n
  simp only [encodeCfg, prependSeq, ωSeq_mk_apply]
  have hlen : (cfgPrefix pc c d).length = pc + 3 + c + d := by
    simp [cfgPrefix, cfgHdr]; omega
  by_cases h1 : n < pc + 1
  · have hlt : n < (cfgPrefix pc c d).length := by omega
    simp only [h1, hlt, ↓reduceIte, ↓reduceDIte]
    simp only [cfgPrefix, cfgHdr]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_replicate]
  · by_cases h2 : n = pc + 1
    · subst h2
      have hlt : pc + 1 < (cfgPrefix pc c d).length := by omega
      simp only [h1, hlt, ↓reduceIte, ↓reduceDIte]
      simp only [cfgPrefix, cfgHdr]
      rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
        List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    · by_cases h3 : n < pc + 2 + c
      · have hlt : n < (cfgPrefix pc c d).length := by omega
        simp only [h1, h2, h3, hlt, ↓reduceIte, ↓reduceDIte]
        simp only [cfgPrefix, cfgHdr]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega), List.getElem_replicate]
      · by_cases h4 : n = pc + 2 + c
        · subst h4
          have hlt : pc + 2 + c < (cfgPrefix pc c d).length := by omega
          simp only [h1, h2, h3, hlt, ↓reduceIte, ↓reduceDIte]
          simp only [cfgPrefix, cfgHdr]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp
        · by_cases h5 : n < pc + 3 + c + d
          · have hlt : n < (cfgPrefix pc c d).length := by omega
            simp only [h1, h2, h3, h4, h5, hlt, ↓reduceIte, ↓reduceDIte]
            simp only [cfgPrefix, cfgHdr]
            rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
          · have hge : ¬ (n < (cfgPrefix pc c d).length) := by omega
            simp [h1, h2, h3, h4, h5, hge]

/-! ### Deterministic Copyless `minskyNBT` Transducer (Appendix B, Repaired Zero-Test) -/

/-- Two-variable update leaving output variable `0` unchanged and clearing buffer `1`. -/
@[expose] def uId2 : VarUpdate (Fin 2) (Fin 2) :=
  fun y => if y = 0 then [Sum.inl 0] else []

/-- Two-variable update appending `w` to output variable `0` and clearing buffer `1`. -/
@[expose] def uEmit2 (w : List (Fin 2)) : VarUpdate (Fin 2) (Fin 2) :=
  fun y => if y = 0 then Sum.inl 0 :: w.map Sum.inr else []

theorem uEmit2_zero (w : List (Fin 2)) : uEmit2 w 0 = Sum.inl 0 :: w.map Sum.inr := rfl
theorem uEmit2_one (w : List (Fin 2)) : uEmit2 w 1 = [] := rfl

/-- Two-variable update keeping output `0` unchanged and appending `c` to buffer `1`. -/
@[expose] def uBuf2 (c : Fin 2) : VarUpdate (Fin 2) (Fin 2) :=
  fun y => if y = 0 then [Sum.inl 0] else [Sum.inl 1, Sum.inr c]

/-- Two-variable update flushing `pre`, buffer `1`, and `c` into output `0`, clearing buffer `1`. -/
@[expose] def uFlush2 (pre : List (Fin 2)) (c : Fin 2) : VarUpdate (Fin 2) (Fin 2) :=
  fun y => if y = 0 then Sum.inl 0 :: pre.map Sum.inr ++ [Sum.inl 1, Sum.inr c] else []

theorem uFlush2_zero (pre : List (Fin 2)) (c : Fin 2) :
    uFlush2 pre c 0 = Sum.inl 0 :: pre.map Sum.inr ++ [Sum.inl 1, Sum.inr c] := rfl
theorem uFlush2_one (pre : List (Fin 2)) (c : Fin 2) : uFlush2 pre c 1 = [] := rfl

private theorem fin2_eq_zero_or_one (y : Fin 2) : y = 0 ∨ y = 1 := by
  fin_cases y <;> simp

theorem isCopyless_uEmit2 (w : List (Fin 2)) : (uEmit2 w).IsCopyless := by
  intro y₁ y₂ i₁ i₂ x h₁ h₂
  rcases fin2_eq_zero_or_one y₁ with rfl | rfl <;> rcases fin2_eq_zero_or_one y₂ with rfl | rfl
  · have hzero : ∀ (i : Fin (uEmit2 w 0).length), (uEmit2 w 0)[i] = Sum.inl x → i.val = 0 := by
      intro i hi
      by_contra hnz
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hnz
      have hjlt : j < w.length := by
        have := i.isLt; simp only [uEmit2, ↓reduceIte, List.length_cons, List.length_map] at this
        omega
      have hi' : i = ⟨j + 1, by simp [uEmit2, hjlt]⟩ := Fin.ext hj
      subst hi'
      simp [uEmit2] at hi
    exact ⟨rfl, (hzero i₁ h₁).trans (hzero i₂ h₂).symm⟩
  · exact absurd i₂.isLt (by simp [uEmit2])
  · exact absurd i₁.isLt (by simp [uEmit2])
  · exact absurd i₁.isLt (by simp [uEmit2])

private theorem isCopyless_uId2 : uId2.IsCopyless := isCopyless_uEmit2 []

private theorem isCopyless_uBuf2 (c : Fin 2) : (uBuf2 c).IsCopyless := by
  intro y₁ y₂ i₁ i₂ x h₁ h₂
  have hpos : ∀ (y : Fin 2) (i : Fin (uBuf2 c y).length),
      (uBuf2 c y)[i] = Sum.inl x → i.val = 0 ∧ y = x := by
    intro y i hi
    rcases fin2_eq_zero_or_one y with rfl | rfl
    · have h0 : i.val = 0 := by have := i.isLt; simp [uBuf2] at this; omega
      have hi' : i = ⟨0, by simp [uBuf2]⟩ := Fin.ext h0
      subst hi'
      exact ⟨rfl, by simpa [uBuf2] using hi⟩
    · have hlt : i.val < 2 := by
        have := i.isLt; simp [uBuf2] at this; omega
      rcases h0 : i.val with _ | _ | k
      · have hi' : i = ⟨0, by simp [uBuf2]⟩ := Fin.ext h0
        subst hi'
        exact ⟨rfl, by simpa [uBuf2] using hi⟩
      · have hi' : i = ⟨1, by simp [uBuf2]⟩ := Fin.ext h0
        subst hi'
        simp [uBuf2] at hi
      · omega
  obtain ⟨hi1, hy1⟩ := hpos y₁ i₁ h₁
  obtain ⟨hi2, hy2⟩ := hpos y₂ i₂ h₂
  exact ⟨hy1.trans hy2.symm, hi1.trans hi2.symm⟩

private theorem isCopyless_uFlush2 (pre : List (Fin 2)) (c : Fin 2) :
    (uFlush2 pre c).IsCopyless := by
  intro y₁ y₂ i₁ i₂ x h₁ h₂
  rcases fin2_eq_zero_or_one y₁ with rfl | rfl <;> rcases fin2_eq_zero_or_one y₂ with rfl | rfl
  · have hpos : ∀ (i : Fin (uFlush2 pre c 0).length),
        (uFlush2 pre c 0)[i] = Sum.inl x →
          (i.val = 0 ∧ x = 0) ∨ (i.val = pre.length + 1 ∧ x = 1) := by
      intro i hi
      by_cases h0 : i.val = 0
      · have hi' : i = ⟨0, by simp [uFlush2]⟩ := Fin.ext h0
        subst hi'
        exact Or.inl ⟨rfl, (by simpa [uFlush2] using hi : (0 : Fin 2) = x).symm⟩
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hjlt :
            j < (pre.map (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2) ++ [Sum.inl 1, Sum.inr c]).length := by
          have := i.isLt; simp [uFlush2] at this; simp; omega
        have hi' : (pre.map (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2) ++ [Sum.inl 1, Sum.inr c])[j]'hjlt =
            Sum.inl x := by
          have h2 : (uFlush2 pre c 0)[i.val]'i.isLt = Sum.inl x := hi
          have h1 : (Sum.inl 0 :: (pre.map (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2) ++
              [Sum.inl 1, Sum.inr c]))[j + 1]'(by simp at hjlt ⊢; omega) = Sum.inl x := by
            simpa [uFlush2, hj] using h2
          simpa only [List.getElem_cons_succ] using h1
        by_cases hjp : j < pre.length
        · rw [List.getElem_append_left (by simpa using hjp)] at hi'; simp at hi'
        · rw [List.getElem_append_right (by simp; omega)] at hi'
          simp only [List.length_map] at hi'
          have hsub : j - pre.length < 2 := by simp at hjlt; omega
          rcases hs : j - pre.length with _ | _ | k
          · simp only [hs, List.getElem_cons_zero, Sum.inl.injEq] at hi'
            exact Or.inr ⟨by omega, hi'.symm⟩
          · simp [hs] at hi'
          · omega
    rcases hpos i₁ h₁ with ⟨ha, hx1⟩ | ⟨ha, hx1⟩ <;> rcases hpos i₂ h₂ with ⟨hb, hx2⟩ | ⟨hb, hx2⟩
    · exact ⟨rfl, ha.trans hb.symm⟩
    · rw [hx1] at hx2; exact absurd hx2 (by decide)
    · rw [hx1] at hx2; exact absurd hx2 (by decide)
    · exact ⟨rfl, ha.trans hb.symm⟩
  · exact absurd i₂.isLt (by simp [uFlush2])
  · exact absurd i₁.isLt (by simp [uFlush2])
  · exact absurd i₁.isLt (by simp [uFlush2])

theorem isAppendOnly_uEmit2 (w : List (Fin 2)) : (uEmit2 w).IsAppendOnly 0 :=
  ⟨w.map Sum.inr, rfl⟩

private theorem isAppendOnly_uId2 : uId2.IsAppendOnly 0 := ⟨[], rfl⟩
private theorem isAppendOnly_uBuf2 (c : Fin 2) : (uBuf2 c).IsAppendOnly 0 := ⟨[], rfl⟩

private theorem isAppendOnly_uFlush2 (pre : List (Fin 2)) (c : Fin 2) :
    (uFlush2 pre c).IsAppendOnly 0 :=
  ⟨pre.map Sum.inr ++ [Sum.inl 1, Sum.inr c], rfl⟩

/-- Transition gadget implementing instruction `ins` at program counter `i < m` in `minskyNBT`. -/
@[expose] def minskyInstrTrans (m i : ℕ) (hi : i < m) (ins : TwoCounterInstr) :
    List (Fin (3 * m + 2) × Fin 2 × VarUpdate (Fin 2) (Fin 2) × Fin (3 * m + 2)) :=
  let st : Fin (3 * m + 2) := ⟨i + 1, by omega⟩
  let subA : Fin (3 * m + 2) := ⟨m + 1 + 2 * i, by omega⟩
  let subB : Fin (3 * m + 2) := ⟨m + 1 + 2 * i + 1, by omega⟩
  let copySt : Fin (3 * m + 2) := ⟨3 * m + 1, by omega⟩
  match ins with
  | .inc .c₁ k => [(st, 1, uEmit2 (cfgHdr k ++ [0]), copySt)]
  | .dec .c₁ k => [(st, 1, uEmit2 (cfgHdr k), subA), (subA, 0, uId2, copySt)]
  | .zeroTest .c₁ k l =>
      [(st, 1, uId2, subA),
       (subA, 0, uEmit2 (cfgHdr k ++ [0]), copySt),
       (subA, 1, uEmit2 (cfgHdr l ++ [1]), copySt)]
  | .inc .c₂ k =>
      [(st, 1, uEmit2 (cfgHdr k), subA),
       (subA, 0, uEmit2 [0], subA),
       (subA, 1, uEmit2 [1, 0], copySt)]
  | .dec .c₂ k =>
      [(st, 1, uEmit2 (cfgHdr k), subA),
       (subA, 0, uEmit2 [0], subA),
       (subA, 1, uEmit2 [1], subB),
       (subB, 0, uId2, copySt)]
  | .zeroTest .c₂ k l =>
      [(st, 1, uId2, subA),
       (subA, 0, uBuf2 0, subA),
       (subA, 1, uBuf2 1, subB),
       (subB, 0, uFlush2 (cfgHdr k) 0, copySt),
       (subB, 1, uFlush2 (cfgHdr l) 1, copySt)]

theorem minskyInstrTrans_inc_c₁ (m i : ℕ) (hi : i < m) (k : ℕ) :
    minskyInstrTrans m i hi (.inc .c₁ k) =
      [(⟨i + 1, by omega⟩, 1, uEmit2 (cfgHdr k ++ [0]), ⟨3 * m + 1, by omega⟩)] := rfl

theorem minskyInstrTrans_inc_c₂ (m i : ℕ) (hi : i < m) (k : ℕ) :
    minskyInstrTrans m i hi (.inc .c₂ k) =
      [(⟨i + 1, by omega⟩, 1, uEmit2 (cfgHdr k), ⟨m + 1 + 2 * i, by omega⟩),
       (⟨m + 1 + 2 * i, by omega⟩, 0, uEmit2 [0], ⟨m + 1 + 2 * i, by omega⟩),
       (⟨m + 1 + 2 * i, by omega⟩, 1, uEmit2 [1, 0], ⟨3 * m + 1, by omega⟩)] := rfl

theorem minskyInstrTrans_dec_c₁ (m i : ℕ) (hi : i < m) (k : ℕ) :
    minskyInstrTrans m i hi (.dec .c₁ k) =
      [(⟨i + 1, by omega⟩, 1, uEmit2 (cfgHdr k), ⟨m + 1 + 2 * i, by omega⟩),
       (⟨m + 1 + 2 * i, by omega⟩, 0, uId2, ⟨3 * m + 1, by omega⟩)] := rfl

theorem minskyInstrTrans_dec_c₂ (m i : ℕ) (hi : i < m) (k : ℕ) :
    minskyInstrTrans m i hi (.dec .c₂ k) =
      [(⟨i + 1, by omega⟩, 1, uEmit2 (cfgHdr k), ⟨m + 1 + 2 * i, by omega⟩),
       (⟨m + 1 + 2 * i, by omega⟩, 0, uEmit2 [0], ⟨m + 1 + 2 * i, by omega⟩),
       (⟨m + 1 + 2 * i, by omega⟩, 1, uEmit2 [1], ⟨m + 1 + 2 * i + 1, by omega⟩),
       (⟨m + 1 + 2 * i + 1, by omega⟩, 0, uId2, ⟨3 * m + 1, by omega⟩)] := rfl

theorem minskyInstrTrans_zeroTest_c₁ (m i : ℕ) (hi : i < m) (k l : ℕ) :
    minskyInstrTrans m i hi (.zeroTest .c₁ k l) =
      [(⟨i + 1, by omega⟩, 1, uId2, ⟨m + 1 + 2 * i, by omega⟩),
       (⟨m + 1 + 2 * i, by omega⟩, 0, uEmit2 (cfgHdr k ++ [0]), ⟨3 * m + 1, by omega⟩),
       (⟨m + 1 + 2 * i, by omega⟩, 1, uEmit2 (cfgHdr l ++ [1]), ⟨3 * m + 1, by omega⟩)] := rfl

theorem minskyInstrTrans_zeroTest_c₂ (m i : ℕ) (hi : i < m) (k l : ℕ) :
    minskyInstrTrans m i hi (.zeroTest .c₂ k l) =
      [(⟨i + 1, by omega⟩, 1, uId2, ⟨m + 1 + 2 * i, by omega⟩),
       (⟨m + 1 + 2 * i, by omega⟩, 0, uBuf2 0, ⟨m + 1 + 2 * i, by omega⟩),
       (⟨m + 1 + 2 * i, by omega⟩, 1, uBuf2 1, ⟨m + 1 + 2 * i + 1, by omega⟩),
       (⟨m + 1 + 2 * i + 1, by omega⟩, 0, uFlush2 (cfgHdr k) 0, ⟨3 * m + 1, by omega⟩),
       (⟨m + 1 + 2 * i + 1, by omega⟩, 1, uFlush2 (cfgHdr l) 1, ⟨3 * m + 1, by omega⟩)] := rfl

private theorem minskyInstrTrans_src {m i : ℕ} {hi : i < m} {ins : TwoCounterInstr}
    {t : Fin (3 * m + 2) × Fin 2 × VarUpdate (Fin 2) (Fin 2) × Fin (3 * m + 2)}
    (ht : t ∈ minskyInstrTrans m i hi ins) :
    (t.1.val = i + 1 ∧ t.2.1 = 1) ∨ t.1.val = m + 1 + 2 * i ∨ t.1.val = m + 1 + 2 * i + 1 := by
  cases ins with
  | inc r k =>
    cases r <;> simp only [minskyInstrTrans, List.mem_cons, List.not_mem_nil, or_false] at ht
    · subst ht; exact Or.inl ⟨rfl, rfl⟩
    · rcases ht with rfl | rfl | rfl <;> simp
  | dec r k =>
    cases r <;> simp only [minskyInstrTrans, List.mem_cons, List.not_mem_nil, or_false] at ht
    · rcases ht with rfl | rfl <;> simp
    · rcases ht with rfl | rfl | rfl | rfl <;> simp
  | zeroTest r k l =>
    cases r <;> simp only [minskyInstrTrans, List.mem_cons, List.not_mem_nil, or_false] at ht
    · rcases ht with rfl | rfl | rfl <;> simp
    · rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Concrete `FinNBT 2 2` simulating one step of two-counter machine `M` on `encodeCfg`
(Appendix B, `main.tex:1151-1242`, with repaired zero-test branches). -/
@[expose] def minskyNBT (M : TwoCounterMachine) : FinNBT 2 2 :=
  let m := M.body.length
  let copySt : Fin (3 * m + 2) := ⟨3 * m + 1, by omega⟩
  let prefTrans : List (Fin (3 * m + 2) × Fin 2 × VarUpdate (Fin 2) (Fin 2) × Fin (3 * m + 2)) :=
    (List.finRange m).map fun i => (⟨i.val, by omega⟩, 0, uId2, ⟨i.val + 1, by omega⟩)
  let bodyTrans : List (Fin (3 * m + 2) × Fin 2 × VarUpdate (Fin 2) (Fin 2) × Fin (3 * m + 2)) :=
    (List.finRange m).flatMap fun i => minskyInstrTrans m i.val i.isLt M.body[i.val]
  let copyTrans : List (Fin (3 * m + 2) × Fin 2 × VarUpdate (Fin 2) (Fin 2) × Fin (3 * m + 2)) :=
    [(copySt, 0, uEmit2 [0], copySt), (copySt, 1, uEmit2 [1], copySt)]
  { numStates := 3 * m + 2
    numVars := 2
    outVar := 0
    init := [⟨0, by omega⟩]
    accept := [copySt]
    trans := prefTrans ++ bodyTrans ++ copyTrans
    copyless := by
      intro t ht
      simp only [List.mem_append, prefTrans, bodyTrans, copyTrans, List.mem_map,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (⟨i, _, rfl⟩ | ⟨i, _, hmem⟩) | (rfl | rfl)
      · exact isCopyless_uId2
      · cases h : M.body[i.val] with
        | inc r k =>
          rw [h] at hmem; cases r <;> simp only [minskyInstrTrans, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          · subst hmem; exact isCopyless_uEmit2 _
          · rcases hmem with rfl | rfl | rfl <;> exact isCopyless_uEmit2 _
        | dec r k =>
          rw [h] at hmem; cases r <;> simp only [minskyInstrTrans, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          · rcases hmem with rfl | rfl
            · exact isCopyless_uEmit2 _
            · exact isCopyless_uId2
          · rcases hmem with rfl | rfl | rfl | rfl
            · exact isCopyless_uEmit2 _
            · exact isCopyless_uEmit2 _
            · exact isCopyless_uEmit2 _
            · exact isCopyless_uId2
        | zeroTest r k l =>
          rw [h] at hmem; cases r <;> simp only [minskyInstrTrans, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          · rcases hmem with rfl | rfl | rfl
            · exact isCopyless_uId2
            · exact isCopyless_uEmit2 _
            · exact isCopyless_uEmit2 _
          · rcases hmem with rfl | rfl | rfl | rfl | rfl
            · exact isCopyless_uId2
            · exact isCopyless_uBuf2 _
            · exact isCopyless_uBuf2 _
            · exact isCopyless_uFlush2 _ _
            · exact isCopyless_uFlush2 _ _
      · exact isCopyless_uEmit2 _
      · exact isCopyless_uEmit2 _
    appendOnly := by
      intro t ht
      simp only [List.mem_append, prefTrans, bodyTrans, copyTrans, List.mem_map,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (⟨i, _, rfl⟩ | ⟨i, _, hmem⟩) | (rfl | rfl)
      · exact isAppendOnly_uId2
      · cases h : M.body[i.val] with
        | inc r k =>
          rw [h] at hmem; cases r <;> simp only [minskyInstrTrans, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          · subst hmem; exact isAppendOnly_uEmit2 _
          · rcases hmem with rfl | rfl | rfl <;> exact isAppendOnly_uEmit2 _
        | dec r k =>
          rw [h] at hmem; cases r <;> simp only [minskyInstrTrans, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          · rcases hmem with rfl | rfl
            · exact isAppendOnly_uEmit2 _
            · exact isAppendOnly_uId2
          · rcases hmem with rfl | rfl | rfl | rfl
            · exact isAppendOnly_uEmit2 _
            · exact isAppendOnly_uEmit2 _
            · exact isAppendOnly_uEmit2 _
            · exact isAppendOnly_uId2
        | zeroTest r k l =>
          rw [h] at hmem; cases r <;> simp only [minskyInstrTrans, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          · rcases hmem with rfl | rfl | rfl
            · exact isAppendOnly_uId2
            · exact isAppendOnly_uEmit2 _
            · exact isAppendOnly_uEmit2 _
          · rcases hmem with rfl | rfl | rfl | rfl | rfl
            · exact isAppendOnly_uId2
            · exact isAppendOnly_uBuf2 _
            · exact isAppendOnly_uBuf2 _
            · exact isAppendOnly_uFlush2 _ _
            · exact isAppendOnly_uFlush2 _ _
      · exact isAppendOnly_uEmit2 _
      · exact isAppendOnly_uEmit2 _ }

theorem minskyNBT_numStates (M : TwoCounterMachine) :
    (minskyNBT M).numStates = 3 * M.body.length + 2 := rfl

theorem minskyNBT_numVars (M : TwoCounterMachine) : (minskyNBT M).numVars = 2 := rfl

theorem minskyNBT_outVar_val (M : TwoCounterMachine) : (minskyNBT M).outVar.val = 0 := rfl

theorem minskyNBT_init_map_val (M : TwoCounterMachine) :
    (minskyNBT M).init.map Fin.val = [0] := rfl

theorem minskyNBT_accept_map_val (M : TwoCounterMachine) :
    (minskyNBT M).accept.map Fin.val = [3 * M.body.length + 1] := rfl

theorem minskyNBT_trans_eq (M : TwoCounterMachine) :
    (minskyNBT M).trans =
      ((List.finRange M.body.length).map fun i =>
        (⟨i.val, by omega⟩, (0 : Fin 2), uId2, ⟨i.val + 1, by omega⟩)) ++
      ((List.finRange M.body.length).flatMap fun i =>
        minskyInstrTrans M.body.length i.val i.isLt M.body[i.val]) ++
      [(⟨3 * M.body.length + 1, by omega⟩, (0 : Fin 2), uEmit2 [0],
          ⟨3 * M.body.length + 1, by omega⟩),
       (⟨3 * M.body.length + 1, by omega⟩, (1 : Fin 2), uEmit2 [1],
          ⟨3 * M.body.length + 1, by omega⟩)] := rfl

private theorem mem_minskyNBT_trans (M : TwoCounterMachine)
    (t : Fin (3 * M.body.length + 2) × Fin 2 × VarUpdate (Fin 2) (Fin 2) ×
      Fin (3 * M.body.length + 2)) :
    t ∈ (minskyNBT M).trans ↔
      ((∃ i : Fin M.body.length, t = (⟨i.val, by omega⟩, 0, uId2, ⟨i.val + 1, by omega⟩)) ∨
       (∃ i : Fin M.body.length, t ∈ minskyInstrTrans M.body.length i.val i.isLt M.body[i.val])) ∨
      (t = (⟨3 * M.body.length + 1, by omega⟩, 0, uEmit2 [0], ⟨3 * M.body.length + 1, by omega⟩) ∨
       t = (⟨3 * M.body.length + 1, by omega⟩, 1, uEmit2 [1],
         ⟨3 * M.body.length + 1, by omega⟩)) := by
  let T := Fin (3 * M.body.length + 2) × Fin 2 × VarUpdate (Fin 2) (Fin 2) ×
    Fin (3 * M.body.length + 2)
  change @Membership.mem T (List T) List.instMembership
      (((List.finRange M.body.length).map _ ++ (List.finRange M.body.length).flatMap _) ++
        [_, _]) t ↔ _
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨i, h⟩) | (rfl | rfl))
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, h⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro ((⟨i, rfl⟩ | ⟨i, h⟩) | (rfl | rfl))
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, h⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem minskyNBT_trans_det (M : TwoCounterMachine)
    {s : Fin (3 * M.body.length + 2)} {a : Fin 2}
    {u₁ u₂ : VarUpdate (Fin 2) (Fin 2)} {s₁ s₂ : Fin (3 * M.body.length + 2)}
    (h₁ : (s, a, u₁, s₁) ∈ (minskyNBT M).trans)
    (h₂ : (s, a, u₂, s₂) ∈ (minskyNBT M).trans) :
    u₁ = u₂ ∧ s₁ = s₂ := by
  let m := M.body.length
  replace h₁ := (mem_minskyNBT_trans M _).mp h₁
  replace h₂ := (mem_minskyNBT_trans M _).mp h₂
  rcases h₁ with (⟨i₁, h₁⟩ | ⟨i₁, h₁⟩) | (h₁ | h₁) <;>
  rcases h₂ with (⟨i₂, h₂⟩ | ⟨i₂, h₂⟩) | (h₂ | h₂)
  · simp only [Prod.mk.injEq] at h₁ h₂
    have hi : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val h₁.1; have := congrArg Fin.val h₂.1
                                     simp at *; omega)
    subst hi; exact ⟨h₁.2.2.1.trans h₂.2.2.1.symm, h₁.2.2.2.trans h₂.2.2.2.symm⟩
  · simp only [Prod.mk.injEq] at h₁
    have hs := minskyInstrTrans_src h₂; dsimp only at hs
    have : s.val = i₁.val := congrArg Fin.val h₁.1
    rcases hs with ⟨_, ha1⟩ | hs | hs
    · rw [h₁.2.1] at ha1; exact absurd ha1 (by decide)
    · omega
    · omega
  · simp only [Prod.mk.injEq] at h₁ h₂
    have : s.val = i₁.val := congrArg Fin.val h₁.1
    have : s.val = 3 * m + 1 := congrArg Fin.val h₂.1; omega
  · simp only [Prod.mk.injEq] at h₁ h₂
    have : s.val = i₁.val := congrArg Fin.val h₁.1
    have : s.val = 3 * m + 1 := congrArg Fin.val h₂.1; omega
  · simp only [Prod.mk.injEq] at h₂
    have hs := minskyInstrTrans_src h₁; dsimp only at hs
    have : s.val = i₂.val := congrArg Fin.val h₂.1
    rcases hs with ⟨_, ha1⟩ | hs | hs
    · rw [h₂.2.1] at ha1; exact absurd ha1 (by decide)
    · omega
    · omega
  · have hi : i₁ = i₂ := by
      have hs1 := minskyInstrTrans_src h₁; dsimp only at hs1
      have hs2 := minskyInstrTrans_src h₂; dsimp only at hs2
      apply Fin.ext
      rcases hs1 with ⟨h1, _⟩ | h1 | h1 <;> rcases hs2 with ⟨h2, _⟩ | h2 | h2 <;> omega
    subst hi
    cases hins : M.body[i₁.val] with
    | inc r k =>
      rw [hins] at h₁ h₂
      cases r <;> simp only [minskyInstrTrans, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h₁ h₂
      · exact ⟨h₁.2.2.1.trans h₂.2.2.1.symm, h₁.2.2.2.trans h₂.2.2.2.symm⟩
      · rcases h₁ with ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ <;>
        rcases h₂ with ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩
        all_goals first
          | exact ⟨hu1.trans hu2.symm, ht1.trans ht2.symm⟩
          | (exfalso; have := congrArg Fin.val (hs1.symm.trans hs2); dsimp only at this; omega)
    | dec r k =>
      rw [hins] at h₁ h₂
      cases r <;> simp only [minskyInstrTrans, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h₁ h₂
      · rcases h₁ with ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ <;>
        rcases h₂ with ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩
        all_goals first
          | exact ⟨hu1.trans hu2.symm, ht1.trans ht2.symm⟩
          | (exfalso; have := congrArg Fin.val (hs1.symm.trans hs2); dsimp only at this; omega)
      · rcases h₁ with ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ |
          ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ <;>
        rcases h₂ with ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩ |
          ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩
        all_goals first
          | exact ⟨hu1.trans hu2.symm, ht1.trans ht2.symm⟩
          | (exfalso; have := congrArg Fin.val (hs1.symm.trans hs2); dsimp only at this; omega)
    | zeroTest r k l =>
      rw [hins] at h₁ h₂
      cases r <;> simp only [minskyInstrTrans, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at h₁ h₂
      · rcases h₁ with ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ <;>
        rcases h₂ with ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩
        all_goals first
          | exact ⟨hu1.trans hu2.symm, ht1.trans ht2.symm⟩
          | (exfalso; have := congrArg Fin.val (hs1.symm.trans hs2); dsimp only at this; omega)
      · rcases h₁ with ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ |
          ⟨hs1, ha1, hu1, ht1⟩ | ⟨hs1, ha1, hu1, ht1⟩ <;>
        rcases h₂ with ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩ |
          ⟨hs2, ha2, hu2, ht2⟩ | ⟨hs2, ha2, hu2, ht2⟩
        all_goals first
          | exact ⟨hu1.trans hu2.symm, ht1.trans ht2.symm⟩
          | (exfalso; have := congrArg Fin.val (hs1.symm.trans hs2); dsimp only at this; omega)
  · simp only [Prod.mk.injEq] at h₂
    have hs := minskyInstrTrans_src h₁; dsimp only at hs
    have : s.val = 3 * m + 1 := congrArg Fin.val h₂.1
    rcases hs with ⟨h1, _⟩ | h1 | h1 <;> omega
  · simp only [Prod.mk.injEq] at h₂
    have hs := minskyInstrTrans_src h₁; dsimp only at hs
    have : s.val = 3 * m + 1 := congrArg Fin.val h₂.1
    rcases hs with ⟨h1, _⟩ | h1 | h1 <;> omega
  · simp only [Prod.mk.injEq] at h₁ h₂
    have : s.val = 3 * m + 1 := congrArg Fin.val h₁.1
    have : s.val = i₂.val := congrArg Fin.val h₂.1; omega
  · simp only [Prod.mk.injEq] at h₁
    have hs := minskyInstrTrans_src h₂; dsimp only at hs
    have : s.val = 3 * m + 1 := congrArg Fin.val h₁.1
    rcases hs with ⟨h2, _⟩ | h2 | h2 <;> omega
  · simp only [Prod.mk.injEq] at h₁ h₂
    exact ⟨h₁.2.2.1.trans h₂.2.2.1.symm, h₁.2.2.2.trans h₂.2.2.2.symm⟩
  · simp only [Prod.mk.injEq] at h₁ h₂
    exact absurd (h₁.2.1.symm.trans h₂.2.1) (by decide)
  · simp only [Prod.mk.injEq] at h₁ h₂
    have : s.val = 3 * m + 1 := congrArg Fin.val h₁.1
    have : s.val = i₂.val := congrArg Fin.val h₂.1; omega
  · simp only [Prod.mk.injEq] at h₁
    have hs := minskyInstrTrans_src h₂; dsimp only at hs
    have : s.val = 3 * m + 1 := congrArg Fin.val h₁.1
    rcases hs with ⟨h2, _⟩ | h2 | h2 <;> omega
  · simp only [Prod.mk.injEq] at h₁ h₂
    exact absurd (h₁.2.1.symm.trans h₂.2.1) (by decide)
  · simp only [Prod.mk.injEq] at h₁ h₂
    exact ⟨h₁.2.2.1.trans h₂.2.2.1.symm, h₁.2.2.2.trans h₂.2.2.2.symm⟩

private theorem minskyNBT_isFunctional (M : TwoCounterMachine) :
    IsFunctionalRel (minskyNBT M).rel := by
  rintro w v₁ v₂ ⟨ρ₁, us₁, ⟨hr₁, _⟩, hconv₁⟩ ⟨ρ₂, us₂, ⟨hr₂, _⟩, hconv₂⟩
  have hρ : ∀ n, ρ₁ n = ρ₂ n := by
    intro n
    induction n with
    | zero =>
      have h1 : ρ₁ 0 = ⟨0, Nat.zero_lt_succ (3 * M.body.length + 1)⟩ := by
        have := hr₁.start
        change ρ₁ 0 ∈ [⟨0, Nat.zero_lt_succ (3 * M.body.length + 1)⟩] at this
        exact List.mem_singleton.mp this
      have h2 : ρ₂ 0 = ⟨0, Nat.zero_lt_succ (3 * M.body.length + 1)⟩ := by
        have := hr₂.start
        change ρ₂ 0 ∈ [⟨0, Nat.zero_lt_succ (3 * M.body.length + 1)⟩] at this
        exact List.mem_singleton.mp this
      exact h1.trans h2.symm
    | succ n ih =>
      have hs1 := hr₁.step n; have hs2 := hr₂.step n
      rw [← ih] at hs2
      exact (minskyNBT_trans_det M hs1 hs2).2
  have hus : us₁ = us₂ := ωSequence.ext fun n => by
    have hs1 := hr₁.step n; have hs2 := hr₂.step n
    rw [← hρ n] at hs2
    exact (minskyNBT_trans_det M hs1 hs2).1
  rw [hus] at hconv₁
  exact hconv₁.unique hconv₂

private theorem apply_uId2 (val : Valuation (Fin 2) (Fin 2)) :
    val.apply uId2 0 = val 0 ∧ val.apply uId2 1 = [] := by
  constructor <;> simp [Valuation.apply_var, uId2]

theorem apply_uEmit2 (val : Valuation (Fin 2) (Fin 2)) (w : List (Fin 2)) :
    val.apply (uEmit2 w) 0 = val 0 ++ w ∧ val.apply (uEmit2 w) 1 = [] := by
  constructor
  · simp [Valuation.apply_var, uEmit2, Valuation.evalWord_map_inr]
  · simp [Valuation.apply_var, uEmit2]

private theorem apply_uBuf2 (val : Valuation (Fin 2) (Fin 2)) (c : Fin 2) :
    val.apply (uBuf2 c) 0 = val 0 ∧ val.apply (uBuf2 c) 1 = val 1 ++ [c] := by
  constructor <;> simp [Valuation.apply_var, uBuf2]

private theorem apply_uFlush2 (val : Valuation (Fin 2) (Fin 2)) (pre : List (Fin 2)) (c : Fin 2) :
    val.apply (uFlush2 pre c) 0 = val 0 ++ pre ++ val 1 ++ [c] ∧
    val.apply (uFlush2 pre c) 1 = [] := by
  constructor
  · simp [Valuation.apply_var, uFlush2, Valuation.evalWord_map_inr, List.append_assoc]
  · simp [Valuation.apply_var, uFlush2]

theorem convergesTo_of_copy_prepend {w v : ωSequence (Fin 2)}
    {us : ωSequence (VarUpdate (Fin 2) (Fin 2))}
    (N : ℕ) (pre : List (Fin 2))
    (hpref : runVal us N 0 = pre)
    (hmono : ∀ n, runVal us n 0 <+: runVal us (n + 1) 0)
    (htail : ∀ k, us (N + k) = uEmit2 [w (N + k)])
    (hv : v = prependSeq pre ⟨fun j => w (N + j)⟩) :
    ConvergesTo (fun n => runVal us n 0) v := by
  have hval_ge : ∀ k, runVal us (N + k) 0 = pre ++ (List.range k).map fun j => w (N + j) := by
    intro k
    induction k with
    | zero => simpa using hpref
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega, runVal_succ, htail k, (apply_uEmit2 _ _).1,
        ih, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
  have htake : ∀ k, v.take (pre.length + k) = pre ++ (List.range k).map fun j => w (N + j) := by
    intro k
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have h1' : (v.take (pre.length + k))[i]'h1 = v i := by simp
    rw [h1', hv]
    change (if h : i < pre.length then pre[i] else w (N + (i - pre.length))) = _
    by_cases hi : i < pre.length
    · simp [hi, List.getElem_append_left hi]
    · simp [hi, List.getElem_append_right (Nat.not_lt.mp hi)]
  have hpref_le : ∀ a b, a ≤ b → runVal us a 0 <+: runVal us b 0 := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih => exact ih.trans (hmono (a + d))
  refine ⟨fun n => ?_, fun k => ?_⟩
  · dsimp only
    by_cases hle : N ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [hval_ge k, List.length_append, List.length_map, List.length_range, htake k]
    · have hpr := hpref_le n N (by omega)
      have hN : runVal us N 0 = v.take (runVal us N 0).length := by
        simpa [hpref] using (htake 0).symm
      obtain ⟨t, ht⟩ := hpr
      have hlen : (runVal us n 0).length ≤ (runVal us N 0).length := by rw [← ht]; simp
      have htk := congrArg (List.take (runVal us n 0).length) hN
      conv_lhs at htk => rw [← ht, List.take_left]
      conv_rhs at htk => rw [ωSequence.take_take, Nat.min_eq_right hlen]
      exact htk
  · refine ⟨N + k, ?_⟩
    dsimp only
    rw [hval_ge k, List.length_append, List.length_map, List.length_range]; omega

private theorem minskyNBT_rel_of_step (M : TwoCounterMachine)
    {cfg cfg' : ℕ × ℕ × ℕ} (hstep : M.step cfg = some cfg') :
    (encodeCfg cfg, encodeCfg cfg') ∈ (minskyNBT M).rel := by
  rcases cfg with ⟨pc, c, d⟩
  let m := M.body.length
  let copySt : Fin (3 * m + 2) := ⟨3 * m + 1, by omega⟩
  rw [TwoCounterMachine.step_eq_match] at hstep
  cases hget : M.body[pc]? with
  | none => rw [hget] at hstep; cases hstep
  | some ins =>
    rw [hget] at hstep
    have hpc : pc < m := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
    have hins : M.body[pc] = ins := by
      rw [List.getElem?_eq_getElem hpc] at hget; exact Option.some.inj hget
    let w := encodeCfg (pc, c, d)
    have hpref_mem : ∀ k (hk : k < m),
        ((⟨k, by omega⟩ : Fin (3 * m + 2)), (0 : Fin 2), uId2,
          (⟨k + 1, by omega⟩ : Fin (3 * m + 2))) ∈ (minskyNBT M).trans := fun k hk =>
      (mem_minskyNBT_trans M _).mpr (Or.inl (Or.inl ⟨⟨k, hk⟩, rfl⟩))
    have hbody_mem : ∀ t, t ∈ minskyInstrTrans m pc hpc ins → t ∈ (minskyNBT M).trans :=
      fun t ht => (mem_minskyNBT_trans M _).mpr (Or.inl (Or.inr ⟨⟨pc, hpc⟩, by rwa [hins]⟩))
    have hcopy_mem : ∀ a : Fin 2, (copySt, a, uEmit2 [a], copySt) ∈ (minskyNBT M).trans := by
      intro a
      apply (mem_minskyNBT_trans M _).mpr
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hrun_finish : ∀ (N : ℕ) (ρ : ωSequence (Fin (3 * m + 2)))
        (us : ωSequence (VarUpdate (Fin 2) (Fin 2))) (pre : List (Fin 2)),
        ρ 0 = ⟨0, by omega⟩ →
        (∀ k < N, (ρ k, w k, us k, ρ (k + 1)) ∈ (minskyNBT M).trans) →
        (∀ k ≥ N, ρ k = copySt ∧ us k = uEmit2 [w k]) →
        runVal us N 0 = pre →
        encodeCfg cfg' = prependSeq pre ⟨fun j => w (N + j)⟩ →
        (w, encodeCfg cfg') ∈ (minskyNBT M).rel := by
      intro N ρ us pre h0 hlt hge hval hpeq
      have hrun : (minskyNBT M).toOmegaNBT.toOmegaNSSTBase.Run w ρ us := by
        refine ⟨by change ρ 0 ∈ [⟨0, by omega⟩]; rw [h0]; exact List.mem_singleton_self _,
          fun k => ?_⟩
        by_cases hk : k < N
        · exact hlt k hk
        · have hk' : k ≥ N := Nat.not_lt.mp hk
          change (ρ k, w k, us k, ρ (k + 1)) ∈ (minskyNBT M).trans
          rw [(hge k hk').1, (hge k hk').2, (hge (k + 1) (by omega)).1]
          exact hcopy_mem (w k)
      have hacc : (ρ.infOcc ∩ (minskyNBT M).toOmegaNBT.accept).Nonempty := by
        refine ⟨copySt, ?_, by change copySt ∈ [copySt]; exact List.mem_singleton_self _⟩
        change ∃ᶠ k in atTop, ρ k = copySt
        rw [Filter.frequently_atTop]
        intro K
        exact ⟨max K N, le_max_left _ _, (hge _ (le_max_right _ _)).1⟩
      exact ⟨ρ, us, ⟨hrun, hacc⟩, convergesTo_of_copy_prepend N pre hval
        (fun n => (minskyNBT M).toOmegaNBT.toOmegaNSSTBase.outputSeq_prefix_succ hrun n)
        (fun k => (hge (N + k) (by omega)).2) hpeq⟩
    have hrun_uId : ∀ (us : ωSequence (VarUpdate (Fin 2) (Fin 2))) (K : ℕ),
        (∀ k < K, us k = uId2) → runVal us K 0 = [] ∧ runVal us K 1 = [] := by
      intro us K hu
      induction K with
      | zero => exact ⟨rfl, rfl⟩
      | succ K ih =>
        obtain ⟨h0', h1'⟩ := ih fun k hk => hu k (by omega)
        rw [runVal_succ, hu K (by omega)]
        exact ⟨by rw [(apply_uId2 _).1, h0'], (apply_uId2 _).2⟩
    let subA : Fin (3 * m + 2) := ⟨m + 1 + 2 * pc, by omega⟩
    let subB : Fin (3 * m + 2) := ⟨m + 1 + 2 * pc + 1, by omega⟩
    cases ins with
    | inc r k =>
      cases r with
      | c₁ =>
        simp only [Option.some.injEq] at hstep; subst hstep
        let ρ : ωSequence (Fin (3 * m + 2)) :=
          ⟨fun n => if h : n ≤ pc + 1 then ⟨n, by omega⟩ else copySt⟩
        let us : ωSequence (VarUpdate (Fin 2) (Fin 2)) :=
          ⟨fun n => if n < pc + 1 then uId2
            else if n = pc + 1 then uEmit2 (cfgHdr k ++ [0]) else uEmit2 [w n]⟩
        apply hrun_finish (pc + 2) ρ us (cfgHdr k ++ [0]) (by simp [ρ])
        · intro n hn
          by_cases h1 : n < pc + 1
          · have hw : w n = 0 := encodeCfg_eq_zero_of pc c d n (by omega)
            simp only [ρ, us, ωSeq_mk_apply, h1, ↓reduceIte, show n ≤ pc + 1 by omega,
              show n + 1 ≤ pc + 1 by omega, ↓reduceDIte, hw]
            exact hpref_mem n (by omega)
          · have h2 : n = pc + 1 := by omega
            subst h2
            have hw : w (pc + 1) = 1 := encodeCfg_eq_one_of pc c d _ (by omega)
            simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 1 < pc + 1) by omega, ↓reduceIte, le_rfl,
              show ¬ (pc + 1 + 1 ≤ pc + 1) by omega, ↓reduceDIte, hw]
            exact hbody_mem _ (by simp [minskyInstrTrans, copySt])
        · intro n hn
          exact ⟨by change (if h : n ≤ pc + 1 then _ else copySt) = copySt
                    simp [show ¬ (n ≤ pc + 1) by omega],
                 by change (if n < pc + 1 then _ else if n = pc + 1 then _ else _) = _
                    simp [show ¬ (n < pc + 1) by omega, show n ≠ pc + 1 by omega]⟩
        · have hid := hrun_uId us (pc + 1) (fun n hn => by
            change (if n < pc + 1 then uId2 else _) = uId2; simp [hn])
          rw [show pc + 2 = (pc + 1) + 1 by omega, runVal_succ]
          have hus : us (pc + 1) = uEmit2 (cfgHdr k ++ [0]) := by
            change (if pc + 1 < pc + 1 then _ else if pc + 1 = pc + 1 then _ else _) = _; simp
          rw [hus, (apply_uEmit2 _ _).1, hid.1, List.nil_append]
        · rw [encodeCfg_eq_prepend, show w = prependSeq (cfgPrefix pc c d) ⟨fun _ => 1⟩ from
            encodeCfg_eq_prepend pc c d]
          have h1 : cfgPrefix pc c d =
              cfgHdr pc ++ (List.replicate c 0 ++ [1] ++ List.replicate d 0) := by
            simp [cfgPrefix, List.append_assoc]
          have h2 : cfgPrefix k (c + 1) d =
              (cfgHdr k ++ [0]) ++ (List.replicate c 0 ++ [1] ++ List.replicate d 0) := by
            simp [cfgPrefix, List.replicate_succ, List.append_assoc]
          have hlen : (cfgHdr pc).length = pc + 2 := by simp [cfgHdr]
          rw [h1, h2, ← hlen]
          exact prependSeq_drop_eq _ _ _ _
      | c₂ =>
        simp only [Option.some.injEq] at hstep; subst hstep
        let ρ : ωSequence (Fin (3 * m + 2)) :=
          ⟨fun n => if h : n ≤ pc + 1 then ⟨n, by omega⟩
            else if n ≤ pc + 2 + c then subA else copySt⟩
        let us : ωSequence (VarUpdate (Fin 2) (Fin 2)) :=
          ⟨fun n => if n < pc + 1 then uId2
            else if n = pc + 1 then uEmit2 (cfgHdr k)
            else if n < pc + 2 + c then uEmit2 [0]
            else if n = pc + 2 + c then uEmit2 [1, 0] else uEmit2 [w n]⟩
        have hval_c : ∀ t ≤ c, runVal us (pc + 2 + t) 0 = cfgHdr k ++ List.replicate t 0 := by
          intro t
          induction t with
          | zero =>
            intro _
            have hid := hrun_uId us (pc + 1) (fun n hn => by
              change (if n < pc + 1 then uId2 else _) = uId2; simp [hn])
            rw [show pc + 2 + 0 = (pc + 1) + 1 by omega, runVal_succ]
            have hu : us (pc + 1) = uEmit2 (cfgHdr k) := by
              change (if pc + 1 < pc + 1 then _ else if pc + 1 = pc + 1 then _ else _) = _; simp
            rw [hu, (apply_uEmit2 _ _).1, hid.1]; simp
          | succ t ih =>
            intro ht
            rw [show pc + 2 + (t + 1) = (pc + 2 + t) + 1 by omega, runVal_succ]
            have hu : us (pc + 2 + t) = uEmit2 [0] := by
              change (if pc + 2 + t < pc + 1 then _ else if pc + 2 + t = pc + 1 then _
                else if pc + 2 + t < pc + 2 + c then _ else _) = _
              simp [show ¬ (pc + 2 + t < pc + 1) by omega, show pc + 2 + t ≠ pc + 1 by omega,
                show pc + 2 + t < pc + 2 + c by omega]
            rw [hu, (apply_uEmit2 _ _).1, ih (by omega), List.replicate_succ', List.append_assoc]
        apply hrun_finish (pc + 3 + c) ρ us (cfgHdr k ++ List.replicate c 0 ++ [1, 0])
          (by simp [ρ])
        · intro n hn
          by_cases h1 : n < pc + 1
          · have hw : w n = 0 := encodeCfg_eq_zero_of pc c d n (by omega)
            simp only [ρ, us, ωSeq_mk_apply, h1, ↓reduceIte, show n ≤ pc + 1 by omega,
              show n + 1 ≤ pc + 1 by omega, ↓reduceDIte, hw]
            exact hpref_mem n (by omega)
          · by_cases h2 : n = pc + 1
            · subst h2
              have hw : w (pc + 1) = 1 := encodeCfg_eq_one_of pc c d _ (by omega)
              simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 1 < pc + 1) by omega, ↓reduceIte,
                le_rfl, show ¬ (pc + 1 + 1 ≤ pc + 1) by omega,
                show pc + 1 + 1 ≤ pc + 2 + c by omega, ↓reduceDIte, hw]
              exact hbody_mem _ (by simp [minskyInstrTrans, subA])
            · by_cases h3 : n < pc + 2 + c
              · have hw : w n = 0 := encodeCfg_eq_zero_of pc c d n (by omega)
                simp only [ρ, us, ωSeq_mk_apply, h1, h2, h3, ↓reduceIte,
                  show ¬ (n ≤ pc + 1) by omega, show n ≤ pc + 2 + c by omega,
                  show ¬ (n + 1 ≤ pc + 1) by omega, show n + 1 ≤ pc + 2 + c by omega,
                  ↓reduceDIte, hw]
                exact hbody_mem _ (by simp [minskyInstrTrans, subA])
              · have h4 : n = pc + 2 + c := by omega
                subst h4
                have hw : w (pc + 2 + c) = 1 := encodeCfg_eq_one_of pc c d _ (by omega)
                simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 2 + c < pc + 1) by omega,
                  show pc + 2 + c ≠ pc + 1 by omega, show ¬ (pc + 2 + c < pc + 2 + c) by omega,
                  ↓reduceIte, show ¬ (pc + 2 + c ≤ pc + 1) by omega, le_rfl,
                  show ¬ (pc + 2 + c + 1 ≤ pc + 1) by omega,
                  show ¬ (pc + 2 + c + 1 ≤ pc + 2 + c) by omega, ↓reduceDIte, hw]
                exact hbody_mem _ (by simp [minskyInstrTrans, subA, copySt])
        · intro n hn
          exact ⟨by change (if h : n ≤ pc + 1 then _ else if n ≤ pc + 2 + c then _ else _) = _
                    simp [show ¬ (n ≤ pc + 1) by omega, show ¬ (n ≤ pc + 2 + c) by omega],
                 by change (if n < pc + 1 then _ else if n = pc + 1 then _
                      else if n < pc + 2 + c then _ else if n = pc + 2 + c then _ else _) = _
                    simp [show ¬ (n < pc + 1) by omega, show n ≠ pc + 1 by omega,
                      show ¬ (n < pc + 2 + c) by omega, show n ≠ pc + 2 + c by omega]⟩
        · rw [show pc + 3 + c = (pc + 2 + c) + 1 by omega, runVal_succ]
          have hu : us (pc + 2 + c) = uEmit2 [1, 0] := by
            change (if pc + 2 + c < pc + 1 then _ else if pc + 2 + c = pc + 1 then _
              else if pc + 2 + c < pc + 2 + c then _ else if pc + 2 + c = pc + 2 + c then _
              else _) = _
            simp [show ¬ (pc + 2 + c < pc + 1) by omega, show pc + 2 + c ≠ pc + 1 by omega]
          rw [hu, (apply_uEmit2 _ _).1, hval_c c le_rfl]
        · rw [encodeCfg_eq_prepend, show w = prependSeq (cfgPrefix pc c d) ⟨fun _ => 1⟩ from
            encodeCfg_eq_prepend pc c d]
          have h1 : cfgPrefix pc c d =
              (cfgHdr pc ++ List.replicate c 0 ++ [1]) ++ List.replicate d 0 := rfl
          have h2 : cfgPrefix k c (d + 1) =
              (cfgHdr k ++ List.replicate c 0 ++ [1, 0]) ++ List.replicate d 0 := by
            simp [cfgPrefix, List.replicate_succ, List.append_assoc]
          have hlen : (cfgHdr pc ++ List.replicate c 0 ++ [1]).length = pc + 3 + c := by
            simp [cfgHdr]; omega
          rw [h1, h2, ← hlen]
          exact prependSeq_drop_eq _ _ _ _
    | dec r k =>
      cases r with
      | c₁ =>
        cases c with
        | zero => cases hstep
        | succ c' =>
          simp only [Option.some.injEq] at hstep; subst hstep
          let ρ : ωSequence (Fin (3 * m + 2)) :=
            ⟨fun n => if h : n ≤ pc + 1 then ⟨n, by omega⟩
              else if n = pc + 2 then subA else copySt⟩
          let us : ωSequence (VarUpdate (Fin 2) (Fin 2)) :=
            ⟨fun n => if n < pc + 1 then uId2
              else if n = pc + 1 then uEmit2 (cfgHdr k)
              else if n = pc + 2 then uId2 else uEmit2 [w n]⟩
          apply hrun_finish (pc + 3) ρ us (cfgHdr k) (by simp [ρ])
          · intro n hn
            by_cases h1 : n < pc + 1
            · have hw : w n = 0 := encodeCfg_eq_zero_of pc (c' + 1) d n (by omega)
              simp only [ρ, us, ωSeq_mk_apply, h1, ↓reduceIte, show n ≤ pc + 1 by omega,
                show n + 1 ≤ pc + 1 by omega, ↓reduceDIte, hw]
              exact hpref_mem n (by omega)
            · by_cases h2 : n = pc + 1
              · subst h2
                have hw : w (pc + 1) = 1 := encodeCfg_eq_one_of pc (c' + 1) d _ (by omega)
                simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 1 < pc + 1) by omega, ↓reduceIte,
                  le_rfl, show ¬ (pc + 1 + 1 ≤ pc + 1) by omega, ↓reduceDIte, hw]
                exact hbody_mem _ (by simp [minskyInstrTrans, subA])
              · have h3 : n = pc + 2 := by omega
                subst h3
                have hw : w (pc + 2) = 0 := encodeCfg_eq_zero_of pc (c' + 1) d _ (by omega)
                simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 2 < pc + 1) by omega,
                  show pc + 2 ≠ pc + 1 by omega, ↓reduceIte, show ¬ (pc + 2 ≤ pc + 1) by omega,
                  show ¬ (pc + 2 + 1 ≤ pc + 1) by omega, show pc + 2 + 1 ≠ pc + 2 by omega,
                  ↓reduceDIte, hw]
                exact hbody_mem _ (by simp [minskyInstrTrans, subA, copySt])
          · intro n hn
            exact ⟨by change (if h : n ≤ pc + 1 then _ else if n = pc + 2 then _ else _) = _
                      simp [show ¬ (n ≤ pc + 1) by omega, show n ≠ pc + 2 by omega],
                   by change (if n < pc + 1 then _ else if n = pc + 1 then _
                        else if n = pc + 2 then _ else _) = _
                      simp [show ¬ (n < pc + 1) by omega, show n ≠ pc + 1 by omega,
                        show n ≠ pc + 2 by omega]⟩
          · have hid := hrun_uId us (pc + 1) (fun n hn => by
              change (if n < pc + 1 then uId2 else _) = uId2; simp [hn])
            have hu2 : us (pc + 2) = uId2 := by
              change (if pc + 2 < pc + 1 then _ else if pc + 2 = pc + 1 then _
                else if pc + 2 = pc + 2 then _ else _) = _
              simp [show ¬ (pc + 2 < pc + 1) by omega]
            have hu1 : us (pc + 1) = uEmit2 (cfgHdr k) := by
              change (if pc + 1 < pc + 1 then _ else if pc + 1 = pc + 1 then _ else _) = _; simp
            rw [show pc + 3 = (pc + 2) + 1 by omega, runVal_succ, hu2, (apply_uId2 _).1,
              show pc + 2 = (pc + 1) + 1 by omega, runVal_succ, hu1, (apply_uEmit2 _ _).1,
              hid.1, List.nil_append]
          · rw [encodeCfg_eq_prepend, show w = prependSeq (cfgPrefix pc (c' + 1) d) ⟨fun _ => 1⟩
              from encodeCfg_eq_prepend pc (c' + 1) d]
            have h1 : cfgPrefix pc (c' + 1) d =
                (cfgHdr pc ++ [0]) ++ (List.replicate c' 0 ++ [1] ++ List.replicate d 0) := by
              simp [cfgPrefix, List.replicate_succ, List.append_assoc]
            have h2 : cfgPrefix k c' d =
                cfgHdr k ++ (List.replicate c' 0 ++ [1] ++ List.replicate d 0) := by
              simp [cfgPrefix, List.append_assoc]
            have hlen : (cfgHdr pc ++ [0]).length = pc + 3 := by simp [cfgHdr]
            rw [h1, h2, ← hlen]
            exact prependSeq_drop_eq _ _ _ _
      | c₂ =>
        cases d with
        | zero => cases hstep
        | succ d' =>
          simp only [Option.some.injEq] at hstep; subst hstep
          let ρ : ωSequence (Fin (3 * m + 2)) :=
            ⟨fun n => if h : n ≤ pc + 1 then ⟨n, by omega⟩
              else if n ≤ pc + 2 + c then subA
              else if n = pc + 3 + c then subB else copySt⟩
          let us : ωSequence (VarUpdate (Fin 2) (Fin 2)) :=
            ⟨fun n => if n < pc + 1 then uId2
              else if n = pc + 1 then uEmit2 (cfgHdr k)
              else if n < pc + 2 + c then uEmit2 [0]
              else if n = pc + 2 + c then uEmit2 [1]
              else if n = pc + 3 + c then uId2 else uEmit2 [w n]⟩
          have hval_c : ∀ t ≤ c, runVal us (pc + 2 + t) 0 = cfgHdr k ++ List.replicate t 0 := by
            intro t
            induction t with
            | zero =>
              intro _
              have hid := hrun_uId us (pc + 1) (fun n hn => by
                change (if n < pc + 1 then uId2 else _) = uId2; simp [hn])
              rw [show pc + 2 + 0 = (pc + 1) + 1 by omega, runVal_succ]
              have hu : us (pc + 1) = uEmit2 (cfgHdr k) := by
                change (if pc + 1 < pc + 1 then _ else if pc + 1 = pc + 1 then _ else _) = _; simp
              rw [hu, (apply_uEmit2 _ _).1, hid.1]; simp
            | succ t ih =>
              intro ht
              rw [show pc + 2 + (t + 1) = (pc + 2 + t) + 1 by omega, runVal_succ]
              have hu : us (pc + 2 + t) = uEmit2 [0] := by
                change (if pc + 2 + t < pc + 1 then _ else if pc + 2 + t = pc + 1 then _
                  else if pc + 2 + t < pc + 2 + c then _ else _) = _
                simp [show ¬ (pc + 2 + t < pc + 1) by omega, show pc + 2 + t ≠ pc + 1 by omega,
                  show pc + 2 + t < pc + 2 + c by omega]
              rw [hu, (apply_uEmit2 _ _).1, ih (by omega), List.replicate_succ', List.append_assoc]
          apply hrun_finish (pc + 4 + c) ρ us (cfgHdr k ++ List.replicate c 0 ++ [1])
            (by simp [ρ])
          · intro n hn
            by_cases h1 : n < pc + 1
            · have hw : w n = 0 := encodeCfg_eq_zero_of pc c (d' + 1) n (by omega)
              simp only [ρ, us, ωSeq_mk_apply, h1, ↓reduceIte, show n ≤ pc + 1 by omega,
                show n + 1 ≤ pc + 1 by omega, ↓reduceDIte, hw]
              exact hpref_mem n (by omega)
            · by_cases h2 : n = pc + 1
              · subst h2
                have hw : w (pc + 1) = 1 := encodeCfg_eq_one_of pc c (d' + 1) _ (by omega)
                simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 1 < pc + 1) by omega, ↓reduceIte,
                  le_rfl, show ¬ (pc + 1 + 1 ≤ pc + 1) by omega,
                  show pc + 1 + 1 ≤ pc + 2 + c by omega, ↓reduceDIte, hw]
                exact hbody_mem _ (by simp [minskyInstrTrans, subA])
              · by_cases h3 : n < pc + 2 + c
                · have hw : w n = 0 := encodeCfg_eq_zero_of pc c (d' + 1) n (by omega)
                  simp only [ρ, us, ωSeq_mk_apply, h1, h2, h3, ↓reduceIte,
                    show ¬ (n ≤ pc + 1) by omega, show n ≤ pc + 2 + c by omega,
                    show ¬ (n + 1 ≤ pc + 1) by omega, show n + 1 ≤ pc + 2 + c by omega,
                    ↓reduceDIte, hw]
                  exact hbody_mem _ (by simp [minskyInstrTrans, subA])
                · by_cases h4 : n = pc + 2 + c
                  · subst h4
                    have hw : w (pc + 2 + c) = 1 :=
                      encodeCfg_eq_one_of pc c (d' + 1) _ (by omega)
                    simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 2 + c < pc + 1) by omega,
                      show pc + 2 + c ≠ pc + 1 by omega, show ¬ (pc + 2 + c < pc + 2 + c) by omega,
                      ↓reduceIte, show ¬ (pc + 2 + c ≤ pc + 1) by omega, le_rfl,
                      show pc + 2 + c + 1 = pc + 3 + c by omega,
                      show ¬ (pc + 3 + c ≤ pc + 1) by omega,
                      show ¬ (pc + 3 + c ≤ pc + 2 + c) by omega, ↓reduceDIte, hw]
                    exact hbody_mem _ (by simp [minskyInstrTrans, subA, subB])
                  · have h5 : n = pc + 3 + c := by omega
                    subst h5
                    have hw : w (pc + 3 + c) = 0 :=
                      encodeCfg_eq_zero_of pc c (d' + 1) _ (by omega)
                    simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 3 + c < pc + 1) by omega,
                      show pc + 3 + c ≠ pc + 1 by omega, show ¬ (pc + 3 + c < pc + 2 + c) by omega,
                      show pc + 3 + c ≠ pc + 2 + c by omega, ↓reduceIte,
                      show ¬ (pc + 3 + c ≤ pc + 1) by omega,
                      show ¬ (pc + 3 + c ≤ pc + 2 + c) by omega,
                      show ¬ (pc + 3 + c + 1 ≤ pc + 1) by omega,
                      show ¬ (pc + 3 + c + 1 ≤ pc + 2 + c) by omega,
                      show pc + 3 + c + 1 ≠ pc + 3 + c by omega, ↓reduceDIte, hw]
                    exact hbody_mem _ (by simp [minskyInstrTrans, subB, copySt])
          · intro n hn
            exact ⟨by change (if h : n ≤ pc + 1 then _ else if n ≤ pc + 2 + c then _
                        else if n = pc + 3 + c then _ else _) = _
                      simp [show ¬ (n ≤ pc + 1) by omega, show ¬ (n ≤ pc + 2 + c) by omega,
                        show n ≠ pc + 3 + c by omega],
                   by change (if n < pc + 1 then _ else if n = pc + 1 then _
                        else if n < pc + 2 + c then _ else if n = pc + 2 + c then _
                        else if n = pc + 3 + c then _ else _) = _
                      simp [show ¬ (n < pc + 1) by omega, show n ≠ pc + 1 by omega,
                        show ¬ (n < pc + 2 + c) by omega, show n ≠ pc + 2 + c by omega,
                        show n ≠ pc + 3 + c by omega]⟩
          · rw [show pc + 4 + c = (pc + 3 + c) + 1 by omega, runVal_succ]
            have hu1 : us (pc + 3 + c) = uId2 := by
              change (if pc + 3 + c < pc + 1 then _ else if pc + 3 + c = pc + 1 then _
                else if pc + 3 + c < pc + 2 + c then _ else if pc + 3 + c = pc + 2 + c then _
                else if pc + 3 + c = pc + 3 + c then _ else _) = _
              simp [show ¬ (pc + 3 + c < pc + 1) by omega, show pc + 3 + c ≠ pc + 1 by omega,
                show ¬ (pc + 3 + c < pc + 2 + c) by omega]
            have hu2 : us (pc + 2 + c) = uEmit2 [1] := by
              change (if pc + 2 + c < pc + 1 then _ else if pc + 2 + c = pc + 1 then _
                else if pc + 2 + c < pc + 2 + c then _ else if pc + 2 + c = pc + 2 + c then _
                else _) = _
              simp [show ¬ (pc + 2 + c < pc + 1) by omega, show pc + 2 + c ≠ pc + 1 by omega]
            rw [hu1, (apply_uId2 _).1, show pc + 3 + c = (pc + 2 + c) + 1 by omega, runVal_succ,
              hu2, (apply_uEmit2 _ _).1, hval_c c le_rfl]
          · rw [encodeCfg_eq_prepend, show w = prependSeq (cfgPrefix pc c (d' + 1)) ⟨fun _ => 1⟩
              from encodeCfg_eq_prepend pc c (d' + 1)]
            have h1 : cfgPrefix pc c (d' + 1) =
                (cfgHdr pc ++ List.replicate c 0 ++ [1, 0]) ++ List.replicate d' 0 := by
              simp [cfgPrefix, List.replicate_succ, List.append_assoc]
            have h2 : cfgPrefix k c d' =
                (cfgHdr k ++ List.replicate c 0 ++ [1]) ++ List.replicate d' 0 := rfl
            have hlen : (cfgHdr pc ++ List.replicate c 0 ++ [1, 0]).length = pc + 4 + c := by
              simp [cfgHdr]; omega
            rw [h1, h2, ← hlen]
            exact prependSeq_drop_eq _ _ _ _
    | zeroTest r k l =>
      cases r with
      | c₁ =>
        simp only [Option.some.injEq] at hstep; subst hstep
        let tgt := if c > 0 then k else l
        let bit : Fin 2 := if c > 0 then 0 else 1
        let ρ : ωSequence (Fin (3 * m + 2)) :=
          ⟨fun n => if h : n ≤ pc + 1 then ⟨n, by omega⟩
            else if n = pc + 2 then subA else copySt⟩
        let us : ωSequence (VarUpdate (Fin 2) (Fin 2)) :=
          ⟨fun n => if n < pc + 2 then uId2
            else if n = pc + 2 then uEmit2 (cfgHdr tgt ++ [bit]) else uEmit2 [w n]⟩
        apply hrun_finish (pc + 3) ρ us (cfgHdr tgt ++ [bit]) (by simp [ρ])
        · intro n hn
          by_cases h1 : n < pc + 1
          · have hw : w n = 0 := encodeCfg_eq_zero_of pc c d n (by omega)
            simp only [ρ, us, ωSeq_mk_apply, show n < pc + 2 by omega, ↓reduceIte,
              show n ≤ pc + 1 by omega, show n + 1 ≤ pc + 1 by omega, ↓reduceDIte, hw]
            exact hpref_mem n (by omega)
          · by_cases h2 : n = pc + 1
            · subst h2
              have hw : w (pc + 1) = 1 := encodeCfg_eq_one_of pc c d _ (by omega)
              simp only [ρ, us, ωSeq_mk_apply, show pc + 1 < pc + 2 by omega, ↓reduceIte, le_rfl,
                show ¬ (pc + 1 + 1 ≤ pc + 1) by omega, ↓reduceDIte, hw]
              exact hbody_mem _ (by simp [minskyInstrTrans, subA])
            · have h3 : n = pc + 2 := by omega
              subst h3
              simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 2 < pc + 2) by omega, ↓reduceIte,
                show ¬ (pc + 2 ≤ pc + 1) by omega, show ¬ (pc + 2 + 1 ≤ pc + 1) by omega,
                show pc + 2 + 1 ≠ pc + 2 by omega, ↓reduceDIte]
              by_cases hc : c > 0
              · have hw : w (pc + 2) = 0 := encodeCfg_eq_zero_of pc c d _ (by omega)
                rw [hw]; simp only [tgt, bit, hc, ↓reduceIte]
                exact hbody_mem _ (by simp [minskyInstrTrans, subA, copySt])
              · have hw : w (pc + 2) = 1 := encodeCfg_eq_one_of pc c d _ (by omega)
                rw [hw]; simp only [tgt, bit, hc, ↓reduceIte]
                exact hbody_mem _ (by simp [minskyInstrTrans, subA, copySt])
        · intro n hn
          exact ⟨by change (if h : n ≤ pc + 1 then _ else if n = pc + 2 then _ else _) = _
                    simp [show ¬ (n ≤ pc + 1) by omega, show n ≠ pc + 2 by omega],
                 by change (if n < pc + 2 then _ else if n = pc + 2 then _ else _) = _
                    simp [show ¬ (n < pc + 2) by omega, show n ≠ pc + 2 by omega]⟩
        · have hid := hrun_uId us (pc + 2) (fun n hn => by
            change (if n < pc + 2 then uId2 else _) = uId2; simp [hn])
          rw [show pc + 3 = (pc + 2) + 1 by omega, runVal_succ]
          have hu : us (pc + 2) = uEmit2 (cfgHdr tgt ++ [bit]) := by
            change (if pc + 2 < pc + 2 then _ else if pc + 2 = pc + 2 then _ else _) = _; simp
          rw [hu, (apply_uEmit2 _ _).1, hid.1, List.nil_append]
        · rw [encodeCfg_eq_prepend, show w = prependSeq (cfgPrefix pc c d) ⟨fun _ => 1⟩ from
            encodeCfg_eq_prepend pc c d]
          cases c with
          | zero =>
            have h1 : cfgPrefix pc 0 d = (cfgHdr pc ++ [1]) ++ List.replicate d 0 := by
              simp [cfgPrefix]
            have h2 : cfgPrefix tgt 0 d = (cfgHdr tgt ++ [bit]) ++ List.replicate d 0 := by
              simp [cfgPrefix, bit]
            have hlen : (cfgHdr pc ++ [1]).length = pc + 3 := by simp [cfgHdr]
            rw [h1, h2, ← hlen]; exact prependSeq_drop_eq _ _ _ _
          | succ c' =>
            have h1 : cfgPrefix pc (c' + 1) d =
                (cfgHdr pc ++ [0]) ++ (List.replicate c' 0 ++ [1] ++ List.replicate d 0) := by
              simp [cfgPrefix, List.replicate_succ, List.append_assoc]
            have h2 : cfgPrefix tgt (c' + 1) d =
                (cfgHdr tgt ++ [bit]) ++ (List.replicate c' 0 ++ [1] ++ List.replicate d 0) := by
              simp [cfgPrefix, bit, List.replicate_succ, List.append_assoc]
            have hlen : (cfgHdr pc ++ [0]).length = pc + 3 := by simp [cfgHdr]
            rw [h1, h2, ← hlen]; exact prependSeq_drop_eq _ _ _ _
      | c₂ =>
        simp only [Option.some.injEq] at hstep; subst hstep
        let tgt := if d > 0 then k else l
        let bit : Fin 2 := if d > 0 then 0 else 1
        let ρ : ωSequence (Fin (3 * m + 2)) :=
          ⟨fun n => if h : n ≤ pc + 1 then ⟨n, by omega⟩
            else if n ≤ pc + 2 + c then subA
            else if n = pc + 3 + c then subB else copySt⟩
        let us : ωSequence (VarUpdate (Fin 2) (Fin 2)) :=
          ⟨fun n => if n < pc + 2 then uId2
            else if n < pc + 2 + c then uBuf2 0
            else if n = pc + 2 + c then uBuf2 1
            else if n = pc + 3 + c then uFlush2 (cfgHdr tgt) bit else uEmit2 [w n]⟩
        have hbuf_c : ∀ t ≤ c,
            runVal us (pc + 2 + t) 0 = [] ∧ runVal us (pc + 2 + t) 1 = List.replicate t 0 := by
          intro t
          induction t with
          | zero =>
            intro _
            simpa using hrun_uId us (pc + 2) (fun n hn => by
              change (if n < pc + 2 then uId2 else _) = uId2; simp [hn])
          | succ t ih =>
            intro ht
            obtain ⟨h0', h1'⟩ := ih (by omega)
            rw [show pc + 2 + (t + 1) = (pc + 2 + t) + 1 by omega, runVal_succ]
            have hu : us (pc + 2 + t) = uBuf2 0 := by
              change (if pc + 2 + t < pc + 2 then _ else if pc + 2 + t < pc + 2 + c then _
                else _) = _
              simp [show ¬ (pc + 2 + t < pc + 2) by omega, show pc + 2 + t < pc + 2 + c by omega]
            rw [hu]
            exact ⟨by rw [(apply_uBuf2 _ _).1, h0'],
              by rw [(apply_uBuf2 _ _).2, h1', List.replicate_succ']⟩
        apply hrun_finish (pc + 4 + c) ρ us (cfgHdr tgt ++ List.replicate c 0 ++ [1, bit])
          (by simp [ρ])
        · intro n hn
          by_cases h1 : n < pc + 1
          · have hw : w n = 0 := encodeCfg_eq_zero_of pc c d n (by omega)
            simp only [ρ, us, ωSeq_mk_apply, show n < pc + 2 by omega, ↓reduceIte,
              show n ≤ pc + 1 by omega, show n + 1 ≤ pc + 1 by omega, ↓reduceDIte, hw]
            exact hpref_mem n (by omega)
          · by_cases h2 : n = pc + 1
            · subst h2
              have hw : w (pc + 1) = 1 := encodeCfg_eq_one_of pc c d _ (by omega)
              simp only [ρ, us, ωSeq_mk_apply, show pc + 1 < pc + 2 by omega, ↓reduceIte, le_rfl,
                show ¬ (pc + 1 + 1 ≤ pc + 1) by omega, show pc + 1 + 1 ≤ pc + 2 + c by omega,
                ↓reduceDIte, hw]
              exact hbody_mem _ (by simp [minskyInstrTrans, subA])
            · by_cases h3 : n < pc + 2 + c
              · have hw : w n = 0 := encodeCfg_eq_zero_of pc c d n (by omega)
                simp only [ρ, us, ωSeq_mk_apply, show ¬ (n < pc + 2) by omega, h3, ↓reduceIte,
                  show ¬ (n ≤ pc + 1) by omega, show n ≤ pc + 2 + c by omega,
                  show ¬ (n + 1 ≤ pc + 1) by omega, show n + 1 ≤ pc + 2 + c by omega,
                  ↓reduceDIte, hw]
                exact hbody_mem _ (by simp [minskyInstrTrans, subA])
              · by_cases h4 : n = pc + 2 + c
                · subst h4
                  have hw : w (pc + 2 + c) = 1 := encodeCfg_eq_one_of pc c d _ (by omega)
                  simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 2 + c < pc + 2) by omega,
                    show ¬ (pc + 2 + c < pc + 2 + c) by omega, ↓reduceIte,
                    show ¬ (pc + 2 + c ≤ pc + 1) by omega, le_rfl,
                    show pc + 2 + c + 1 = pc + 3 + c by omega,
                    show ¬ (pc + 3 + c ≤ pc + 1) by omega,
                    show ¬ (pc + 3 + c ≤ pc + 2 + c) by omega, ↓reduceDIte, hw]
                  exact hbody_mem _ (by simp [minskyInstrTrans, subA, subB])
                · have h5 : n = pc + 3 + c := by omega
                  subst h5
                  simp only [ρ, us, ωSeq_mk_apply, show ¬ (pc + 3 + c < pc + 2) by omega,
                    show ¬ (pc + 3 + c < pc + 2 + c) by omega,
                    show pc + 3 + c ≠ pc + 2 + c by omega, ↓reduceIte,
                    show ¬ (pc + 3 + c ≤ pc + 1) by omega,
                    show ¬ (pc + 3 + c ≤ pc + 2 + c) by omega,
                    show ¬ (pc + 3 + c + 1 ≤ pc + 1) by omega,
                    show ¬ (pc + 3 + c + 1 ≤ pc + 2 + c) by omega,
                    show pc + 3 + c + 1 ≠ pc + 3 + c by omega, ↓reduceDIte]
                  by_cases hd : d > 0
                  · have hw : w (pc + 3 + c) = 0 := encodeCfg_eq_zero_of pc c d _ (by omega)
                    rw [hw]; simp only [tgt, bit, hd, ↓reduceIte]
                    exact hbody_mem _ (by simp [minskyInstrTrans, subB, copySt])
                  · have hw : w (pc + 3 + c) = 1 := encodeCfg_eq_one_of pc c d _ (by omega)
                    rw [hw]; simp only [tgt, bit, hd, ↓reduceIte]
                    exact hbody_mem _ (by simp [minskyInstrTrans, subB, copySt])
        · intro n hn
          exact ⟨by change (if h : n ≤ pc + 1 then _ else if n ≤ pc + 2 + c then _
                      else if n = pc + 3 + c then _ else _) = _
                    simp [show ¬ (n ≤ pc + 1) by omega, show ¬ (n ≤ pc + 2 + c) by omega,
                      show n ≠ pc + 3 + c by omega],
                 by change (if n < pc + 2 then _ else if n < pc + 2 + c then _
                      else if n = pc + 2 + c then _ else if n = pc + 3 + c then _ else _) = _
                    simp [show ¬ (n < pc + 2) by omega, show ¬ (n < pc + 2 + c) by omega,
                      show n ≠ pc + 2 + c by omega, show n ≠ pc + 3 + c by omega]⟩
        · obtain ⟨h0', h1'⟩ := hbuf_c c le_rfl
          have hu1 : us (pc + 3 + c) = uFlush2 (cfgHdr tgt) bit := by
            change (if pc + 3 + c < pc + 2 then _ else if pc + 3 + c < pc + 2 + c then _
              else if pc + 3 + c = pc + 2 + c then _ else if pc + 3 + c = pc + 3 + c then _
              else _) = _
            simp [show ¬ (pc + 3 + c < pc + 2) by omega,
              show ¬ (pc + 3 + c < pc + 2 + c) by omega]
          have hu2 : us (pc + 2 + c) = uBuf2 1 := by
            change (if pc + 2 + c < pc + 2 then _ else if pc + 2 + c < pc + 2 + c then _
              else if pc + 2 + c = pc + 2 + c then _ else _) = _
            simp [show ¬ (pc + 2 + c < pc + 2) by omega]
          rw [show pc + 4 + c = (pc + 3 + c) + 1 by omega, runVal_succ, hu1,
            (apply_uFlush2 _ _ _).1, show pc + 3 + c = (pc + 2 + c) + 1 by omega, runVal_succ,
            hu2, (apply_uBuf2 _ _).1, (apply_uBuf2 _ _).2, h0', h1']
          simp [List.append_assoc]
        · rw [encodeCfg_eq_prepend, show w = prependSeq (cfgPrefix pc c d) ⟨fun _ => 1⟩ from
            encodeCfg_eq_prepend pc c d]
          cases d with
          | zero =>
            have h1 : prependSeq (cfgPrefix pc c 0) ⟨fun _ => 1⟩ =
                prependSeq ((cfgHdr pc ++ List.replicate c 0 ++ [1, 1]) ++ []) ⟨fun _ => 1⟩ := by
              rw [List.append_nil, show cfgHdr pc ++ List.replicate c 0 ++ [1, 1] =
                cfgPrefix pc c 0 ++ [1] by simp [cfgPrefix, List.append_assoc],
                prependSeq_append, prependSeq_ones_cons]
            have h2 : prependSeq (cfgPrefix tgt c 0) ⟨fun _ => 1⟩ =
                prependSeq ((cfgHdr tgt ++ List.replicate c 0 ++ [1, bit]) ++ []) ⟨fun _ => 1⟩ := by
              rw [List.append_nil, show cfgHdr tgt ++ List.replicate c 0 ++ [1, bit] =
                cfgPrefix tgt c 0 ++ [1] by simp [cfgPrefix, bit, List.append_assoc],
                prependSeq_append, prependSeq_ones_cons]
            have hlen : (cfgHdr pc ++ List.replicate c 0 ++ [1, 1]).length = pc + 4 + c := by
              simp [cfgHdr]; omega
            rw [h1, h2, ← hlen]; exact prependSeq_drop_eq _ _ _ _
          | succ d' =>
            have h1 : cfgPrefix pc c (d' + 1) =
                (cfgHdr pc ++ List.replicate c 0 ++ [1, 0]) ++ List.replicate d' 0 := by
              simp [cfgPrefix, List.replicate_succ, List.append_assoc]
            have h2 : cfgPrefix tgt c (d' + 1) =
                (cfgHdr tgt ++ List.replicate c 0 ++ [1, bit]) ++ List.replicate d' 0 := by
              simp [cfgPrefix, bit, List.replicate_succ, List.append_assoc]
            have hlen : (cfgHdr pc ++ List.replicate c 0 ++ [1, 0]).length = pc + 4 + c := by
              simp [cfgHdr]; omega
            rw [h1, h2, ← hlen]; exact prependSeq_drop_eq _ _ _ _

private theorem minskyNBT_no_run_of_step_none (M : TwoCounterMachine)
    {cfg : ℕ × ℕ × ℕ} (hnone : M.step cfg = none) (v : ωSequence (Fin 2)) :
    (encodeCfg cfg, v) ∉ (minskyNBT M).rel := by
  rintro ⟨ρ, us, ⟨hr, _⟩, _⟩
  rcases cfg with ⟨pc, c, d⟩
  let m := M.body.length
  have hρ_pref : ∀ k ≤ min (pc + 1) m, (ρ k).val = k := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : ρ 0 ∈ [⟨0, Nat.zero_lt_succ (3 * m + 1)⟩] := hr.start
      rw [List.mem_singleton] at h0; rw [h0]
    | succ k ih =>
      intro hk
      have hpk : (ρ k).val = k := ih (by omega)
      have htr : (ρ k, encodeCfg (pc, c, d) k, us k, ρ (k + 1)) ∈ (minskyNBT M).trans := hr.step k
      have hw : encodeCfg (pc, c, d) k = 0 := encodeCfg_eq_zero_of pc c d k (by omega)
      rw [hw] at htr
      have hdet := minskyNBT_trans_det M htr ((mem_minskyNBT_trans M _).mpr
        (Or.inl (Or.inl ⟨⟨k, by omega⟩, Prod.ext (Fin.ext hpk) rfl⟩)))
      exact congrArg Fin.val hdet.2
  have hno_trans : ∀ {s : Fin (3 * m + 2)} {a : Fin 2}
      {u : VarUpdate (Fin 2) (Fin 2)} {s' : Fin (3 * m + 2)},
      (s, a, u, s') ∈ (minskyNBT M).trans →
      (s.val < m ∧ a = 0) ∨
      (∃ i : Fin m, (s, a, u, s') ∈ minskyInstrTrans m i.val i.isLt M.body[i.val]) ∨
      s.val = 3 * m + 1 := by
    intro s a u s' hmem
    replace hmem := (mem_minskyNBT_trans M _).mp hmem
    rcases hmem with (⟨i, h⟩ | ⟨i, h⟩) | (h | h)
    · simp only [Prod.mk.injEq] at h
      exact Or.inl ⟨by rw [h.1]; exact i.isLt, h.2.1⟩
    · exact Or.inr (Or.inl ⟨i, h⟩)
    · simp only [Prod.mk.injEq] at h; exact Or.inr (Or.inr (congrArg Fin.val h.1))
    · simp only [Prod.mk.injEq] at h; exact Or.inr (Or.inr (congrArg Fin.val h.1))
  rw [TwoCounterMachine.step_eq_match] at hnone
  cases hget : M.body[pc]? with
  | none =>
    have hge : m ≤ pc := by
      by_contra hlt; rw [List.getElem?_eq_getElem (Nat.not_le.mp hlt)] at hget; cases hget
    have hρm : (ρ m).val = m := hρ_pref m (by omega)
    have hwm : encodeCfg (pc, c, d) m = 0 := encodeCfg_eq_zero_of pc c d m (by omega)
    have htr := hr.step m; rw [hwm] at htr
    rcases hno_trans htr with ⟨hlt, _⟩ | ⟨i, hmem⟩ | hcopy
    · omega
    · rcases minskyInstrTrans_src hmem with ⟨_, ha1⟩ | hs | hs
      · dsimp only at ha1; exact absurd ha1 (by decide)
      · dsimp only at hs; omega
      · dsimp only at hs; omega
    · omega
  | some ins =>
    rw [hget] at hnone
    have hpc : pc < m := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
    have hins : M.body[pc] = ins := by
      rw [List.getElem?_eq_getElem hpc] at hget; exact Option.some.inj hget
    have hρpc : (ρ (pc + 1)).val = pc + 1 := hρ_pref (pc + 1) (by omega)
    have hbody_mem : ∀ t, t ∈ minskyInstrTrans m pc hpc ins → t ∈ (minskyNBT M).trans :=
      fun t ht => (mem_minskyNBT_trans M _).mpr (Or.inl (Or.inr ⟨⟨pc, hpc⟩, by rwa [hins]⟩))
    cases ins with
    | inc r k => cases r <;> cases hnone
    | zeroTest r k l => cases r <;> cases hnone
    | dec r k =>
      cases r with
      | c₁ =>
        cases c with
        | succ _ => cases hnone
        | zero =>
          have hstep1 := hr.step (pc + 1)
          rw [encodeCfg_eq_one_of pc 0 d (pc + 1) (by omega)] at hstep1
          have hdet1 := minskyNBT_trans_det M hstep1 (hbody_mem _ (by
            simp only [minskyInstrTrans, List.mem_cons]
            exact Or.inl (Prod.ext (Fin.ext hρpc) rfl)))
          have hρ2 : (ρ (pc + 2)).val = m + 1 + 2 * pc := by
            simpa using congrArg Fin.val hdet1.2
          have hstep2 := hr.step (pc + 2)
          rw [encodeCfg_eq_one_of pc 0 d (pc + 2) (by omega)] at hstep2
          rcases hno_trans hstep2 with ⟨hlt, _⟩ | ⟨i, hmem⟩ | hcopy
          · omega
          · have hi : i = ⟨pc, hpc⟩ := Fin.ext (by
              dsimp only
              rcases minskyInstrTrans_src hmem with ⟨hs, _⟩ | hs | hs <;> (dsimp only at hs; omega))
            subst hi; rw [hins] at hmem
            simp only [minskyInstrTrans, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · have hs := congrArg (fun t => t.1.val) h; dsimp only at hs; omega
            · have ha := congrArg (fun t => t.2.1) h; dsimp only at ha; exact absurd ha (by decide)
          · omega
      | c₂ =>
        cases d with
        | succ _ => cases hnone
        | zero =>
          have hρA : ∀ t ≤ c, (ρ (pc + 2 + t)).val = m + 1 + 2 * pc := by
            intro t
            induction t with
            | zero =>
              intro _
              have hstep1 := hr.step (pc + 1)
              rw [encodeCfg_eq_one_of pc c 0 (pc + 1) (by omega)] at hstep1
              have hdet1 := minskyNBT_trans_det M hstep1 (hbody_mem _ (by
                simp only [minskyInstrTrans, List.mem_cons]
                exact Or.inl (Prod.ext (Fin.ext hρpc) rfl)))
              exact congrArg Fin.val hdet1.2
            | succ t ih =>
              intro ht
              have hprev := ih (by omega)
              have hst := hr.step (pc + 2 + t)
              rw [encodeCfg_eq_zero_of pc c 0 (pc + 2 + t) (by omega)] at hst
              have hdet := minskyNBT_trans_det M hst (hbody_mem _ (by
                simp only [minskyInstrTrans, List.mem_cons]
                exact Or.inr (Or.inl (Prod.ext (Fin.ext hprev) rfl))))
              exact congrArg Fin.val hdet.2
          have hρAc : (ρ (pc + 2 + c)).val = m + 1 + 2 * pc := hρA c le_rfl
          have hstB := hr.step (pc + 2 + c)
          rw [encodeCfg_eq_one_of pc c 0 (pc + 2 + c) (by omega)] at hstB
          have hdetB := minskyNBT_trans_det M hstB (hbody_mem _ (by
            simp only [minskyInstrTrans, List.mem_cons]
            exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext hρAc) rfl)))))
          have hρB : (ρ (pc + 3 + c)).val = m + 1 + 2 * pc + 1 := by
            simpa [show pc + 2 + c + 1 = pc + 3 + c by omega] using congrArg Fin.val hdetB.2
          have hstEnd := hr.step (pc + 3 + c)
          rw [encodeCfg_eq_one_of pc c 0 (pc + 3 + c) (by omega)] at hstEnd
          rcases hno_trans hstEnd with ⟨hlt, _⟩ | ⟨i, hmem⟩ | hcopy
          · omega
          · have hi : i = ⟨pc, hpc⟩ := Fin.ext (by
              dsimp only
              rcases minskyInstrTrans_src hmem with ⟨hs, _⟩ | hs | hs <;> (dsimp only at hs; omega))
            subst hi; rw [hins] at hmem
            simp only [minskyInstrTrans, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h | h
            · have hs := congrArg (fun t => t.1.val) h; dsimp only at hs; omega
            · have hs := congrArg (fun t => t.1.val) h; dsimp only at hs; omega
            · have hs := congrArg (fun t => t.1.val) h; dsimp only at hs; omega
            · have ha := congrArg (fun t => t.2.1) h; dsimp only at ha; exact absurd ha (by decide)
          · omega

/-- Exact single-step bisimulation between `M.step` and `(minskyNBT M).rel` on encoded
configurations (Appendix B, `main.tex:1155-1158`). -/
theorem minskyNBT_rel_encodeCfg (M : TwoCounterMachine) (cfg : ℕ × ℕ × ℕ) (v : ωSequence (Fin 2)) :
    (encodeCfg cfg, v) ∈ (minskyNBT M).rel ↔
      ∃ cfg', M.step cfg = some cfg' ∧ v = encodeCfg cfg' := by
  constructor
  · intro hv
    cases hs : M.step cfg with
    | none => exact absurd hv (minskyNBT_no_run_of_step_none M hs v)
    | some cfg' =>
      exact ⟨cfg', rfl, minskyNBT_isFunctional M _ _ _ hv (minskyNBT_rel_of_step M hs)⟩
  · rintro ⟨cfg', hs, rfl⟩
    exact minskyNBT_rel_of_step M hs

theorem minskyNBT_relPow_encodeCfg (M : TwoCounterMachine) (n : ℕ)
    (cfg : ℕ × ℕ × ℕ) (v : ωSequence (Fin 2)) :
    (encodeCfg cfg, v) ∈ relPow (minskyNBT M).rel n ↔
      ∃ cfg', stepN M.step n cfg = some cfg' ∧ v = encodeCfg cfg' := by
  induction n generalizing v with
  | zero =>
    simp only [relPow_zero, mem_relId, stepN_zero, Option.some.injEq]
    exact ⟨fun h => ⟨cfg, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => by subst h1; exact h2.symm⟩
  | succ n ih =>
    simp only [relPow_succ, mem_relComp]
    constructor
    · rintro ⟨y, hy, hv⟩
      obtain ⟨mid, hmid, rfl⟩ := (ih y).mp hy
      obtain ⟨cfg', hstep, rfl⟩ := (minskyNBT_rel_encodeCfg M mid v).mp hv
      exact ⟨cfg', by rw [stepN_add, hmid]; simpa [stepN_one], rfl⟩
    · rintro ⟨cfg', hstep, rfl⟩
      rw [stepN_add] at hstep
      cases hmid : stepN M.step n cfg with
      | none => rw [hmid] at hstep; cases hstep
      | some mid =>
        rw [hmid, Option.bind_some, stepN_one] at hstep
        exact ⟨encodeCfg mid, (ih _).mpr ⟨mid, hmid, rfl⟩,
          (minskyNBT_rel_encodeCfg M mid _).mpr ⟨cfg', hstep, rfl⟩⟩


end

end Papers.arxiv_1910_09072
