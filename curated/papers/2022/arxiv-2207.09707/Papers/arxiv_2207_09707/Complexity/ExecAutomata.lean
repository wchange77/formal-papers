module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Complexity.Instance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Executable Plain-Table Vardi–Wolper NBA Builder and LTL Compiler

Provides plain-list executable implementations of:
1. `cappedPow`: cap-guarded unary exponentiation (`ComputableInPolyTime`),
2. `computableInPolyTime_compileTokens`: polynomial-time Polish-to-post-order LTL compilation,
3. `buildVWNBATable`: Vardi–Wolper Büchi automaton table (`TableNBA`) over a finite label set,

together with exact semantic correspondence to `vwNBA` and unconditional `ComputableInPolyTime`
certificates.

## Main definitions

* `Papers.arxiv_2207_09707.cappedPow`: unary exponentiation capped at `cap + 1`.
* `Papers.arxiv_2207_09707.TableNBA`, `encTableNBA`, `tableToFinNBA`, `buildVWNBATable`.

## Main results

* `Papers.arxiv_2207_09707.computableInPolyTime_cappedPow`: capped unary exponentiation is
  polynomial time.
* `Papers.arxiv_2207_09707.computableInPolyTime_compileTokens`: Polish compilation is polytime.
* `Papers.arxiv_2207_09707.tableToFinNBA_buildVWNBATable_accepts_iff`: `buildVWNBATable` matches
  `vwNBA` whenever `(L + 1) * 2 ^ L ≤ pad`.
* `Papers.arxiv_2207_09707.computableInPolyTime_buildVWNBATable`: `buildVWNBATable` is
  polynomial time in unary `pad`.

## References

* M. Y. Vardi and P. Wolper, *Reasoning about infinite computations*, Inf. Comput. 115(1):1–37,
  1994.
* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing.MultiTapeTM

/-! ### Capped Unary Exponentiation -/

/-- Unary exponentiation `base ^ exp`, capped at `cap + 1` at every step to stay polynomial in
unary `cap`. -/
def cappedPow (base exp cap : ℕ) : ℕ :=
  (fun x => min (base * x) (cap + 1))^[exp] 1

theorem cappedPow_le (base exp cap : ℕ) : cappedPow base exp cap ≤ cap + 1 := by
  unfold cappedPow
  induction exp with
  | zero => simp
  | succ exp _ => rw [Function.iterate_succ_apply']; exact min_le_right _ _

theorem cappedPow_eq {base exp cap : ℕ} (h : base ^ exp ≤ cap) :
    cappedPow base exp cap = base ^ exp := by
  unfold cappedPow
  induction exp with
  | zero => rfl
  | succ exp ih =>
    rw [Function.iterate_succ_apply']
    by_cases hb : base = 0
    · subst hb
      simp only [Nat.zero_mul, Nat.zero_min, Nat.zero_pow (Nat.succ_pos exp)]
    · have hb1 : 1 ≤ base := Nat.pos_of_ne_zero hb
      have hprev : base ^ exp ≤ cap :=
        le_trans (Nat.pow_le_pow_right hb1 (Nat.le_succ exp)) h
      rw [ih hprev, ← Nat.pow_succ']
      exact min_eq_left (Nat.le_succ_of_le h)

theorem computableInPolyTime_cappedPow :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => cappedPow p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  let encIn := encPair encUnary (encPair encUnary encUnary)
  let par : ℕ × ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2.2)
  have hpar : ComputableInPolyTime par encIn (encPair encUnary encUnary) :=
    (ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcnt : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => min (q.1.1 * q.2) (q.1.2 + 1))
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.unary_mul.comp
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))).prod
        (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.const 1)))
  refine ComputableInPolyTime.iterateWith (par := par) (count := fun p => p.2.1)
    (init := fun _ => 1) (step := fun pa x => min (pa.1 * x) (pa.2 + 1))
    hpar hcnt (ComputableInPolyTime.const 1) hstep
    (bound := fun p => (encIn p).length + 1)
    (PolyBounded.of_forall_le 1 1 fun _ => by
      dsimp only [encIn]; simp only [one_mul, pow_one]; exact le_rfl)
    (fun p i _ => ?_)
  dsimp only [par]
  have hle : (fun x => min (p.1 * x) (p.2.2 + 1))^[i] 1 ≤ p.2.2 + 1 := cappedPow_le p.1 i p.2.2
  have hp2 : p.2.2 ≤ (encIn p).length := by
    simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
  simp only [encUnary_apply, List.length_replicate]
  omega

/-! ### Polynomial-Time Polish-to-Post-Order LTL Compiler -/

/-- Inverse of `LTLOp.toTriple` (totalized on invalid tags). -/
@[expose] def LTLOp.ofTriple (t : ℕ × ℕ × ℕ) : LTLOp :=
  if t.1 = 0 then .atom t.2.1
  else if t.1 = 1 then .not t.2.1
  else if t.1 = 2 then .or t.2.1 t.2.2
  else if t.1 = 3 then .next t.2.1
  else .untl t.2.1 t.2.2

theorem LTLOp.ofTriple_toTriple (op : LTLOp) : LTLOp.ofTriple op.toTriple = op := by
  cases op <;> rfl

theorem computableInPolyTime_ltlOp_toTriple :
    ComputableInPolyTime LTLOp.toTriple encLTLOp (encPair encNat (encPair encNat encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_mkLTLOp (tag : ℕ) (htag : tag ≤ 4) :
    ComputableInPolyTime (fun p : ℕ × ℕ => LTLOp.ofTriple (tag, p.1, p.2))
      (encPair encNat encNat) encLTLOp := by
  have hEq : ∀ p : ℕ × ℕ,
      encLTLOp (LTLOp.ofTriple (tag, p.1, p.2)) =
        encPair encNat (encPair encNat encNat)
          (if tag = 0 then (0, p.1, 0)
           else if tag = 1 then (1, p.1, 0)
           else if tag = 2 then (2, p.1, p.2)
           else if tag = 3 then (3, p.1, 0)
           else (4, p.1, p.2)) := by
    intro p
    interval_cases tag <;> rfl
  have htrip : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        if tag = 0 then (0, p.1, 0)
        else if tag = 1 then (1, p.1, 0)
        else if tag = 2 then (2, p.1, p.2)
        else if tag = 3 then (3, p.1, 0)
        else (4, p.1, p.2))
      (encPair encNat encNat) (encPair encNat (encPair encNat encNat)) := by
    interval_cases tag
    · exact (ComputableInPolyTime.const 0).prod
        ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const 0))
    · exact (ComputableInPolyTime.const 1).prod
        ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const 0))
    · exact (ComputableInPolyTime.const 2).prod
        ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _))
    · exact (ComputableInPolyTime.const 3).prod
        ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const 0))
    · exact (ComputableInPolyTime.const 4).prod
        ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _))
  exact htrip.of_enc_eq fun p => hEq p

private theorem length_bits_le (n : ℕ) : n.bits.length ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rcases Nat.even_or_odd' (m + 1) with ⟨k, hk | hk⟩
      · have hk0 : k ≠ 0 := by omega
        rw [hk, Nat.bit0_bits k hk0, List.length_cons]
        have := ih k (by omega)
        omega
      · rw [hk, Nat.bit1_bits k, List.length_cons]
        have := ih k (by omega)
        omega

/-- `compileTokens` is computable in polynomial time. -/
theorem computableInPolyTime_compileTokens :
    ComputableInPolyTime compileTokens (encList (encPair encNat encNat)) (encList encLTLOp) := by
  let encTok := encPair encNat encNat
  let encSt := encPair (encList encLTLOp) (encList encNat)
  let encIn := encList encTok
  have hstep : ComputableInPolyTime
      (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => compileTokensStep p.1.2 p.2)
      (encPair (encPair encBool encSt) encTok) encSt := by
    let encP := encPair (encPair encBool encSt) encTok
    have hprog : ComputableInPolyTime
        (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => p.1.2.1) encP (encList encLTLOp) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hstk : ComputableInPolyTime
        (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => p.1.2.2) encP (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have htok1 : ComputableInPolyTime
        (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => p.2.1) encP encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have htok2 : ComputableInPolyTime
        (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => p.2.2) encP encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hidx : ComputableInPolyTime
        (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => p.1.2.1.length) encP encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encLTLOp).comp hprog)
    have hst : ComputableInPolyTime
        (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => p.1.2) encP encSt :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have appendOp : ∀ (f : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) → LTLOp),
        ComputableInPolyTime f encP encLTLOp →
        ComputableInPolyTime (fun p => p.1.2.1 ++ [f p]) encP (encList encLTLOp) := fun f hf =>
      (ComputableInPolyTime.listAppend encLTLOp).comp
        (hprog.prod ((ComputableInPolyTime.cons encLTLOp).comp
          (hf.prod (ComputableInPolyTime.const []))))
    have hhd : ComputableInPolyTime
        (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => p.1.2.2.headD 0) encP encNat :=
      ComputableInPolyTime.listHeadDWithInput hstk (ComputableInPolyTime.const 0)
    have htl1 : ComputableInPolyTime
        (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => p.1.2.2.tail) encP (encList encNat) :=
      (ComputableInPolyTime.listTail encNat).comp hstk
    have hhd2 : ComputableInPolyTime
        (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => p.1.2.2.tail.headD 0) encP encNat :=
      ComputableInPolyTime.listHeadDWithInput htl1 (ComputableInPolyTime.const 0)
    have htl2 : ComputableInPolyTime
        (fun p : (Bool × (List LTLOp × List ℕ)) × (ℕ × ℕ) => p.1.2.2.tail.tail)
        encP (encList encNat) :=
      (ComputableInPolyTime.listTail encNat).comp htl1
    have hlen1 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.const 1).prod ((ComputableInPolyTime.length_list encNat).comp hstk))
    have hlen2 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.const 2).prod ((ComputableInPolyTime.length_list encNat).comp hstk))
    have b0 := (appendOp _ ((computableInPolyTime_mkLTLOp 0 (by omega)).comp
        (htok2.prod (ComputableInPolyTime.const 0)))).prod
      ((ComputableInPolyTime.cons encNat).comp (hidx.prod hstk))
    have b1 := hlen1.ite'
      ((appendOp _ ((computableInPolyTime_mkLTLOp 1 (by omega)).comp
        (hhd.prod (ComputableInPolyTime.const 0)))).prod
        ((ComputableInPolyTime.cons encNat).comp (hidx.prod htl1)))
      hst
    have b2 := hlen2.ite'
      ((appendOp _ ((computableInPolyTime_mkLTLOp 2 (by omega)).comp (hhd.prod hhd2))).prod
        ((ComputableInPolyTime.cons encNat).comp (hidx.prod htl2)))
      hst
    have b3 := hlen1.ite'
      ((appendOp _ ((computableInPolyTime_mkLTLOp 3 (by omega)).comp
        (hhd.prod (ComputableInPolyTime.const 0)))).prod
        ((ComputableInPolyTime.cons encNat).comp (hidx.prod htl1)))
      hst
    have b4 := hlen2.ite'
      ((appendOp _ ((computableInPolyTime_mkLTLOp 4 (by omega)).comp (hhd.prod hhd2))).prod
        ((ComputableInPolyTime.cons encNat).comp (hidx.prod htl2)))
      hst
    have hall :=
      (ComputableInPolyTime.decide_eq' htok1 (ComputableInPolyTime.const 0)).ite' b0
        ((ComputableInPolyTime.decide_eq' htok1 (ComputableInPolyTime.const 1)).ite' b1
          ((ComputableInPolyTime.decide_eq' htok1 (ComputableInPolyTime.const 2)).ite' b2
            ((ComputableInPolyTime.decide_eq' htok1 (ComputableInPolyTime.const 3)).ite' b3 b4)))
    convert hall using 1
    funext ⟨⟨_, ⟨prog, stk⟩⟩, ⟨t1, t2⟩⟩
    rw [compileTokensStep_eq]
    dsimp only [LTLOp.ofTriple, Function.comp_apply]
    by_cases h0 : t1 = 0
    · simp [h0]
    · by_cases h1 : t1 = 1
      · cases stk <;> simp [h1]
      · by_cases h2 : t1 = 2
        · cases stk with
          | nil => simp [h2]
          | cons a rest => cases rest <;> simp [h2]
        · by_cases h3 : t1 = 3
          · cases stk <;> simp [h3]
          · cases stk with
            | nil => simp [h0, h1, h2, h3]
            | cons a rest => cases rest <;> simp [h0, h1, h2, h3]
  have hrev : ComputableInPolyTime List.reverse encIn encIn :=
    ComputableInPolyTime.listReverse encTok
  have hinv : ∀ (toks : List (ℕ × ℕ)) (i : ℕ), i ≤ toks.length →
      let st := (toks.reverse.take i).foldl compileTokensStep ([], [])
      st.1.length ≤ i ∧ st.2.length ≤ i ∧
      (∀ x ∈ st.2, x ≤ i) ∧
      (∀ op ∈ st.1, (encLTLOp op).length ≤ 10 * ((encIn toks).length + 4)) := by
    intro toks i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < toks.reverse.length := by simp; omega
      have htake : toks.reverse.take (i + 1) = toks.reverse.take i ++ [toks.reverse[i]'hi'] :=
        List.take_succ_eq_append_getElem hi'
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      set st := (toks.reverse.take i).foldl compileTokensStep ([], [])
      set tok := toks.reverse[i]'hi'
      have htok_mem : tok ∈ toks := List.mem_reverse.mp (List.getElem_mem hi')
      have htok_len : (encTok tok).length ≤ (encIn toks).length :=
        (inferInstance : SizedListEncoding encTok encIn).length_elem_le toks tok htok_mem
      have ht2_len : (encNat tok.2).length ≤ (encIn toks).length := by
        have : (encNat tok.2).length ≤ (encTok tok).length := by
          dsimp only [encTok]; rw [length_encPair]; omega
        omega
      have hlen_nat_le : ∀ x ≤ toks.length, (encNat x).length ≤ (encIn toks).length + 1 := by
        intro x hx
        have hlen_toks : toks.length ≤ (encIn toks).length :=
          (inferInstance : SizedListEncoding encTok encIn).length_le toks
        have hbits := length_bits_le x
        simp only [encNat_apply]
        omega
      have hlen_zero : (encNat 0).length ≤ (encIn toks).length + 1 := by
        simp [encNat_apply]
      have hstep_op : ∀ op, (encLTLOp op).length ≤ 10 * ((encIn toks).length + 4) →
          ∀ (stk' : List ℕ), stk'.length ≤ i + 1 → (∀ x ∈ stk', x ≤ i + 1) →
          (st.1 ++ [op]).length ≤ i + 1 ∧ stk'.length ≤ i + 1 ∧
          (∀ x ∈ stk', x ≤ i + 1) ∧
          (∀ o ∈ st.1 ++ [op], (encLTLOp o).length ≤ 10 * ((encIn toks).length + 4)) := by
        intro op hop stk' hsk hskx
        refine ⟨by simp; omega, hsk, hskx, fun o ho => ?_⟩
        rcases List.mem_append.mp ho with ho | ho
        · exact h4 o ho
        · rw [List.mem_singleton.mp ho]; exact hop
      have hlen_trip : ∀ t0 t1 t2, t0 ≤ 4 →
          (encNat t1).length ≤ (encIn toks).length + 1 →
          (encNat t2).length ≤ (encIn toks).length + 1 →
          (encPair encNat (encPair encNat encNat) (t0, t1, t2)).length ≤
            10 * ((encIn toks).length + 4) := by
        intro t0 t1 t2 ht0 ht1 ht2
        have h0 : (encNat t0).length ≤ 3 := by interval_cases t0 <;> decide
        simp only [length_encPair]
        omega
      rw [compileTokensStep_eq]
      split_ifs with c0 c1 c2 c3
      · apply hstep_op
        · exact hlen_trip 0 tok.2 0 (by omega) (by omega) hlen_zero
        · simp; omega
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact Nat.le_succ_of_le (h3 x hx)
      · cases hst2 : st.2 with
        | nil => dsimp only; exact ⟨by omega, by simp [hst2], by simp [hst2], h4⟩
        | cons a rest =>
          dsimp only
          apply hstep_op
          · exact hlen_trip 1 a 0 (by omega)
              (hlen_nat_le a (by have := h3 a (by simp [hst2]); omega)) hlen_zero
          · simp only [hst2, List.length_cons] at h2 ⊢; omega
          · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact Nat.le_succ_of_le (h3 x (by simp [hst2, hx]))
      · cases hst2 : st.2 with
        | nil => dsimp only; exact ⟨by omega, by simp [hst2], by simp [hst2], h4⟩
        | cons a rest =>
          cases rest with
          | nil =>
            dsimp only
            exact ⟨by omega, by omega, fun x hx => Nat.le_succ_of_le (h3 x hx), h4⟩
          | cons b rest' =>
            dsimp only
            apply hstep_op
            · exact hlen_trip 2 a b (by omega)
                (hlen_nat_le a (by have := h3 a (by simp [hst2]); omega))
                (hlen_nat_le b (by have := h3 b (by simp [hst2]); omega))
            · simp only [hst2, List.length_cons] at h2 ⊢; omega
            · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · exact Nat.le_succ_of_le (h3 x (by simp [hst2, hx]))
      · cases hst2 : st.2 with
        | nil => dsimp only; exact ⟨by omega, by simp [hst2], by simp [hst2], h4⟩
        | cons a rest =>
          dsimp only
          apply hstep_op
          · exact hlen_trip 3 a 0 (by omega)
              (hlen_nat_le a (by have := h3 a (by simp [hst2]); omega)) hlen_zero
          · simp only [hst2, List.length_cons] at h2 ⊢; omega
          · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact Nat.le_succ_of_le (h3 x (by simp [hst2, hx]))
      · cases hst2 : st.2 with
        | nil => dsimp only; exact ⟨by omega, by simp [hst2], by simp [hst2], h4⟩
        | cons a rest =>
          cases rest with
          | nil =>
            dsimp only
            exact ⟨by omega, by omega, fun x hx => Nat.le_succ_of_le (h3 x hx), h4⟩
          | cons b rest' =>
            dsimp only
            apply hstep_op
            · exact hlen_trip 4 a b (by omega)
                (hlen_nat_le a (by have := h3 a (by simp [hst2]); omega))
                (hlen_nat_le b (by have := h3 b (by simp [hst2]); omega))
            · simp only [hst2, List.length_cons] at h2 ⊢; omega
            · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · exact Nat.le_succ_of_le (h3 x (by simp [hst2, hx]))
  have hfold : ComputableInPolyTime
      (fun toks : List (ℕ × ℕ) => toks.reverse.foldl compileTokensStep ([], [])) encIn encSt := by
    refine ComputableInPolyTime.foldlWith (par := fun _ : List (ℕ × ℕ) => false) (encP := encBool)
      (step := fun _ => compileTokensStep) (ComputableInPolyTime.const false) hrev
      (ComputableInPolyTime.const ([], [])) hstep
      (B := fun toks => 100 * ((encIn toks).length + 4) ^ 2)
      (PolyBounded.of_forall_le 1600 2 fun toks => by
        have h : ((encIn toks).length + 4) ^ 2 ≤ 16 * ((encIn toks).length + 1) ^ 2 := by
          have : (encIn toks).length + 4 ≤ 4 * ((encIn toks).length + 1) := by omega
          calc ((encIn toks).length + 4) ^ 2
              ≤ (4 * ((encIn toks).length + 1)) ^ 2 := Nat.pow_le_pow_left this 2
            _ = 16 * ((encIn toks).length + 1) ^ 2 := by rw [Nat.mul_pow]
        calc 100 * ((encIn toks).length + 4) ^ 2
            ≤ 100 * (16 * ((encIn toks).length + 1) ^ 2) := Nat.mul_le_mul_left 100 h
          _ = 1600 * ((encIn toks).length + 1) ^ 2 := by rw [← Nat.mul_assoc])
      (fun toks i hi => ?_)
    have hi' : i ≤ toks.length := by simpa using hi
    obtain ⟨h1, h2, h3, h4⟩ := hinv toks i hi'
    set st := (toks.reverse.take i).foldl compileTokensStep ([], [])
    have hlen_toks : toks.length ≤ (encIn toks).length :=
      (inferInstance : SizedListEncoding encTok encIn).length_le toks
    have hp1 : (encList encLTLOp st.1).length ≤
        st.1.length * (2 * (10 * ((encIn toks).length + 4)) + 1) :=
      length_encList_le encLTLOp st.1 h4
    have hp2 : (encList encNat st.2).length ≤
        st.2.length * (2 * ((encIn toks).length + 1) + 1) := by
      refine length_encList_le encNat st.2 fun x hx => ?_
      have hxi : x ≤ toks.length := (h3 x hx).trans hi'
      have hbits := length_bits_le x
      simp only [encNat_apply]; omega
    have hst1_le : st.1.length ≤ (encIn toks).length + 4 := by omega
    have hst2_le : st.2.length ≤ (encIn toks).length + 4 := by omega
    have ha : st.1.length * (2 * (10 * ((encIn toks).length + 4)) + 1) ≤
        21 * ((encIn toks).length + 4) ^ 2 := by
      have : 2 * (10 * ((encIn toks).length + 4)) + 1 ≤ 21 * ((encIn toks).length + 4) := by omega
      calc st.1.length * (2 * (10 * ((encIn toks).length + 4)) + 1)
          ≤ ((encIn toks).length + 4) * (21 * ((encIn toks).length + 4)) :=
            Nat.mul_le_mul hst1_le this
        _ = 21 * ((encIn toks).length + 4) ^ 2 := by
            rw [sq, Nat.mul_left_comm]
    have hb : st.2.length * (2 * ((encIn toks).length + 1) + 1) ≤
        3 * ((encIn toks).length + 4) ^ 2 := by
      have : 2 * ((encIn toks).length + 1) + 1 ≤ 3 * ((encIn toks).length + 4) := by omega
      calc st.2.length * (2 * ((encIn toks).length + 1) + 1)
          ≤ ((encIn toks).length + 4) * (3 * ((encIn toks).length + 4)) :=
            Nat.mul_le_mul hst2_le this
        _ = 3 * ((encIn toks).length + 4) ^ 2 := by
            rw [sq, Nat.mul_left_comm]
    have hsq1 : 1 ≤ ((encIn toks).length + 4) ^ 2 := Nat.pow_pos (by omega)
    dsimp only [encSt]
    rw [length_encPair]
    omega
  exact (ComputableInPolyTime.fst _ _).comp hfold

/-! ### Plain-Table Vardi–Wolper NBA -/

/-- Plain-list representation of a finite NBA over finite alphabet `Fin numLabels`:
`(numStates, init, accept, trans)` where `trans[a][s][s']` is the transition bit. -/
abbrev TableNBA : Type := ℕ × List Bool × List Bool × List (List (List Bool))

/-- Canonical encoding of `TableNBA` with unary state count. -/
@[expose] def encTableNBA : TableNBA ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits (encList (encList encBits))))

theorem encTableNBA_eq :
    encTableNBA =
      encPair encUnary (encPair encBits (encPair encBits (encList (encList encBits)))) := by
  rfl

/-- Interpret a `TableNBA` as a `FinNBA (Fin numLabels)`. -/
@[expose] def tableToFinNBA (T : TableNBA) (numLabels : ℕ) : FinNBA (Fin numLabels) where
  numStates := T.1
  init s := T.2.1.getD s.val false
  accept s := T.2.2.1.getD s.val false
  step s a s' := ((T.2.2.2.getD a.val []).getD s.val []).getD s'.val false

theorem tableToFinNBA_numStates (T : TableNBA) (numLabels : ℕ) :
    (tableToFinNBA T numLabels).numStates = T.1 := by rfl

theorem tableToFinNBA_init (T : TableNBA) (numLabels : ℕ)
    (s : Fin (tableToFinNBA T numLabels).numStates) :
    (tableToFinNBA T numLabels).init s = T.2.1.getD s.val false := by rfl

theorem tableToFinNBA_accept (T : TableNBA) (numLabels : ℕ)
    (s : Fin (tableToFinNBA T numLabels).numStates) :
    (tableToFinNBA T numLabels).accept s = T.2.2.1.getD s.val false := by rfl

theorem tableToFinNBA_step (T : TableNBA) (numLabels : ℕ)
    (s : Fin (tableToFinNBA T numLabels).numStates) (a : Fin numLabels)
    (s' : Fin (tableToFinNBA T numLabels).numStates) :
    (tableToFinNBA T numLabels).step s a s' =
      ((T.2.2.2.getD a.val []).getD s.val []).getD s'.val false := by rfl

/-- Executable Vardi–Wolper NBA table over a finite list of proposition-label sets `labelLists`,
guarded by unary `pad`. -/
def buildVWNBATable (prog : List LTLOp) (labelLists : List (List ℕ)) (pad : ℕ) : TableNBA :=
  let L := prog.length
  let pow2L := cappedPow 2 L pad
  let q := if (L + 1) * pow2L ≤ pad then (L + 1) * pow2L else 0
  let init := (List.range q).map fun s =>
    let m := s / (L + 1)
    let c := s % (L + 1)
    (c == 0) && (if L == 0 then false else testBitNat m (L - 1))
  let accept := (List.range q).map fun s => (s % (L + 1) == L)
  let trans := labelLists.map fun lbl =>
    (List.range q).map fun s =>
      (List.range q).map fun s' =>
        let m := s / (L + 1)
        let c := s % (L + 1)
        let m' := s' / (L + 1)
        let c' := s' % (L + 1)
        vwLocalOk prog m (fun p => lbl.contains p) &&
          vwNextOk prog m m' && (c' == vwNextCounter prog m c)
  (q, init, accept, trans)

theorem buildVWNBATable_numStates_eq (prog : List LTLOp) (labelLists : List (List ℕ)) (pad : ℕ)
    (hpad : (prog.length + 1) * 2 ^ prog.length ≤ pad) :
    (buildVWNBATable prog labelLists pad).1 = (prog.length + 1) * 2 ^ prog.length := by
  have h2 : 2 ^ prog.length ≤ pad :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hpad
  simp only [buildVWNBATable, cappedPow_eq h2, hpad, ↓reduceIte]

theorem buildVWNBATable_lengths (prog : List LTLOp) (labelLists : List (List ℕ)) (pad : ℕ) :
    let T := buildVWNBATable prog labelLists pad
    T.1 ≤ pad ∧ T.2.1.length = T.1 ∧ T.2.2.1.length = T.1 ∧
      T.2.2.2.length = labelLists.length := by
  dsimp only [buildVWNBATable]
  refine ⟨?_, by simp, by simp, by simp⟩
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

/-- Exact language equivalence between `tableToFinNBA (buildVWNBATable prog labelLists pad)` and
`vwNBA prog` evaluated on the finite label table `labelLists`. -/
theorem tableToFinNBA_buildVWNBATable_accepts_iff (prog : List LTLOp)
    (labelLists : List (List ℕ)) (pad : ℕ)
    (hpad : (prog.length + 1) * 2 ^ prog.length ≤ pad)
    (w : ℕ → Fin labelLists.length) :
    (tableToFinNBA (buildVWNBATable prog labelLists pad) labelLists.length).Accepts w ↔
      (vwNBA prog).Accepts (fun t p => (labelLists[w t]).contains p) := by
  set T := buildVWNBATable prog labelLists pad
  have hq : (tableToFinNBA T labelLists.length).numStates = (vwNBA prog).numStates :=
    buildVWNBATable_numStates_eq prog labelLists pad hpad
  have hinit_eq : ∀ s : Fin (tableToFinNBA T labelLists.length).numStates,
      (tableToFinNBA T labelLists.length).init s = (vwNBA prog).init (s.cast hq) := by
    intro s
    have hs : s.val < T.1 := s.isLt
    rw [vwNBA_init]
    dsimp only [tableToFinNBA, T, buildVWNBATable]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hs),
      Option.getD_some, List.getElem_map, List.getElem_range]
    rfl
  have hacc_eq : ∀ s : Fin (tableToFinNBA T labelLists.length).numStates,
      (tableToFinNBA T labelLists.length).accept s = (vwNBA prog).accept (s.cast hq) := by
    intro s
    have hs : s.val < T.1 := s.isLt
    rw [vwNBA_accept]
    dsimp only [tableToFinNBA, T, buildVWNBATable]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hs),
      Option.getD_some, List.getElem_map, List.getElem_range]
    rfl
  have hstep_eq : ∀ (s s' : Fin (tableToFinNBA T labelLists.length).numStates)
      (a : Fin labelLists.length),
      (tableToFinNBA T labelLists.length).step s a s' =
        (vwNBA prog).step (s.cast hq) (fun p => (labelLists[a]).contains p) (s'.cast hq) := by
    intro s s' a
    have ha : a.val < labelLists.length := a.isLt
    have hs : s.val < T.1 := s.isLt
    have hs' : s'.val < T.1 := s'.isLt
    rw [vwNBA_step]
    dsimp only [tableToFinNBA, T, buildVWNBATable] at hs hs' ⊢
    have h1 : (labelLists.map fun lbl =>
        (List.range (if (prog.length + 1) * cappedPow 2 prog.length pad ≤ pad then
          (prog.length + 1) * cappedPow 2 prog.length pad else 0)).map fun s =>
          (List.range (if (prog.length + 1) * cappedPow 2 prog.length pad ≤ pad then
            (prog.length + 1) * cappedPow 2 prog.length pad else 0)).map fun s' =>
            vwLocalOk prog (s / (prog.length + 1)) (fun p => lbl.contains p) &&
              vwNextOk prog (s / (prog.length + 1)) (s' / (prog.length + 1)) &&
              (s' % (prog.length + 1) ==
                vwNextCounter prog (s / (prog.length + 1)) (s % (prog.length + 1))))[a.val]? =
        some ((List.range (if (prog.length + 1) * cappedPow 2 prog.length pad ≤ pad then
          (prog.length + 1) * cappedPow 2 prog.length pad else 0)).map fun s =>
          (List.range (if (prog.length + 1) * cappedPow 2 prog.length pad ≤ pad then
            (prog.length + 1) * cappedPow 2 prog.length pad else 0)).map fun s' =>
            vwLocalOk prog (s / (prog.length + 1)) (fun p => labelLists[a.val].contains p) &&
              vwNextOk prog (s / (prog.length + 1)) (s' / (prog.length + 1)) &&
              (s' % (prog.length + 1) ==
                vwNextCounter prog (s / (prog.length + 1)) (s % (prog.length + 1)))) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact ha), List.getElem_map]
    have h2 : ((List.range (if (prog.length + 1) * cappedPow 2 prog.length pad ≤ pad then
          (prog.length + 1) * cappedPow 2 prog.length pad else 0)).map fun s =>
          (List.range (if (prog.length + 1) * cappedPow 2 prog.length pad ≤ pad then
            (prog.length + 1) * cappedPow 2 prog.length pad else 0)).map fun s' =>
            vwLocalOk prog (s / (prog.length + 1)) (fun p => labelLists[a.val].contains p) &&
              vwNextOk prog (s / (prog.length + 1)) (s' / (prog.length + 1)) &&
              (s' % (prog.length + 1) ==
                vwNextCounter prog (s / (prog.length + 1)) (s % (prog.length + 1))))[s.val]? =
        some ((List.range (if (prog.length + 1) * cappedPow 2 prog.length pad ≤ pad then
            (prog.length + 1) * cappedPow 2 prog.length pad else 0)).map fun s' =>
            vwLocalOk prog (s.val / (prog.length + 1)) (fun p => labelLists[a.val].contains p) &&
              vwNextOk prog (s.val / (prog.length + 1)) (s' / (prog.length + 1)) &&
              (s' % (prog.length + 1) ==
                vwNextCounter prog (s.val / (prog.length + 1)) (s.val % (prog.length + 1)))) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hs),
        List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      h1, Option.getD_some, h2, Option.getD_some,
      List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hs'),
      Option.getD_some, List.getElem_map, List.getElem_range]
    rfl
  rw [FinNBA.accepts_iff, FinNBA.accepts_iff]
  constructor
  · rintro ⟨ρ, hrun⟩
    rw [FinNBA.isAcceptingRun_iff] at hrun
    refine ⟨fun t => (ρ t).cast hq, (FinNBA.isAcceptingRun_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [← hinit_eq]; exact hrun.1
    · intro t; rw [← hstep_eq]; exact hrun.2.1 t
    · intro N; obtain ⟨t, ht, ha⟩ := hrun.2.2 N; exact ⟨t, ht, by rw [← hacc_eq]; exact ha⟩
  · rintro ⟨ρ, hrun⟩
    rw [FinNBA.isAcceptingRun_iff] at hrun
    refine ⟨fun t => (ρ t).cast hq.symm, (FinNBA.isAcceptingRun_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [hinit_eq]; simpa using hrun.1
    · intro t; rw [hstep_eq]; simpa using hrun.2.1 t
    · intro N; obtain ⟨t, ht, ha⟩ := hrun.2.2 N; exact ⟨t, ht, by rw [hacc_eq]; simpa using ha⟩

private theorem testBitNat_eq_testBit (m i : ℕ) : testBitNat m i = m.testBit i := by
  rw [testBitNat_eq_decide, Nat.testBit_eq_decide_div_mod_eq]

private theorem computableInPolyTime_testBitNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => testBitNat p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.binary_testBit
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary)
  convert h using 1
  funext p
  exact testBitNat_eq_testBit p.1 p.2

/-- `buildVWNBATable` is computable in polynomial time (with `pad` in unary). -/
theorem computableInPolyTime_buildVWNBATable :
    ComputableInPolyTime
      (fun p : List LTLOp × List (List ℕ) × ℕ => buildVWNBATable p.1 p.2.1 p.2.2)
      (encPair (encList encLTLOp) (encPair (encList (encList encNat)) encUnary)) encTableNBA := by
  let encIn := encPair (encList encLTLOp) (encPair (encList (encList encNat)) encUnary)
  have hprog : ComputableInPolyTime (fun p : List LTLOp × List (List ℕ) × ℕ => p.1)
      encIn (encList encLTLOp) := ComputableInPolyTime.fst _ _
  have hlbls : ComputableInPolyTime (fun p : List LTLOp × List (List ℕ) × ℕ => p.2.1)
      encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hpad : ComputableInPolyTime (fun p : List LTLOp × List (List ℕ) × ℕ => p.2.2)
      encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hL : ComputableInPolyTime (fun p : List LTLOp × List (List ℕ) × ℕ => p.1.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encLTLOp).comp hprog
  have hpow : ComputableInPolyTime
      (fun p : List LTLOp × List (List ℕ) × ℕ => cappedPow 2 p.1.length p.2.2) encIn encUnary :=
    computableInPolyTime_cappedPow.comp
      ((ComputableInPolyTime.const 2).prod (hL.prod hpad))
  have hq : ComputableInPolyTime
      (fun p : List LTLOp × List (List ℕ) × ℕ =>
        let L := p.1.length
        let pow2L := cappedPow 2 L p.2.2
        if (L + 1) * pow2L ≤ p.2.2 then (L + 1) * pow2L else 0) encIn encUnary := by
    have hmul : ComputableInPolyTime
        (fun p : List LTLOp × List (List ℕ) × ℕ =>
          (p.1.length + 1) * cappedPow 2 p.1.length p.2.2) encIn encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)).prod hpow)
    have hraw := (ComputableInPolyTime.unary_le.comp (hmul.prod hpad)).ite' hmul
      (ComputableInPolyTime.const 0)
    convert hraw using 1
    funext p
    simp
  have hL1 : ComputableInPolyTime (fun p : List LTLOp × List (List ℕ) × ℕ => p.1.length + 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime
      (fun p : List LTLOp × List (List ℕ) × ℕ => (buildVWNBATable p.1 p.2.1 p.2.2).2.1)
      encIn encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hq) ?_
    have hL' := hL.comp (ComputableInPolyTime.fst encIn encUnary)
    have hL1' := hL1.comp (ComputableInPolyTime.fst encIn encUnary)
    have hs := ComputableInPolyTime.snd encIn encUnary
    have hm := ComputableInPolyTime.unary_div' hs hL1'
    have hc := ComputableInPolyTime.unary_mod' hs hL1'
    have htest := computableInPolyTime_testBitNat.comp
      (hm.prod (ComputableInPolyTime.unary_sub.comp (hL'.prod (ComputableInPolyTime.const 1))))
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 0))
      ((ComputableInPolyTime.unary_beq hL' (ComputableInPolyTime.const 0)).ite'
        (ComputableInPolyTime.const false) htest)
  have hacc : ComputableInPolyTime
      (fun p : List LTLOp × List (List ℕ) × ℕ => (buildVWNBATable p.1 p.2.1 p.2.2).2.2.1)
      encIn encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hq) ?_
    have hL' := hL.comp (ComputableInPolyTime.fst encIn encUnary)
    have hL1' := hL1.comp (ComputableInPolyTime.fst encIn encUnary)
    have hs := ComputableInPolyTime.snd encIn encUnary
    exact ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_mod' hs hL1') hL'
  have htbBin : ComputableInPolyTime (fun p : ℕ × ℕ => testBitNat p.1 p.2)
      (encPair encUnary encNat) encBool := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => min (p.1 + 1) p.2)
        (encPair encUnary encNat) encUnary :=
      ComputableInPolyTime.binary_min_unary'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encNat)
          (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.snd encUnary encNat)
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => testBitNat p.1 (min (p.1 + 1) p.2))
        (encPair encUnary encNat) encBool :=
      computableInPolyTime_testBitNat.comp ((ComputableInPolyTime.fst encUnary encNat).prod h1)
    convert h2 using 1
    funext ⟨m, i⟩
    by_cases hi : i ≤ m + 1
    · rw [min_eq_right hi]
    · rw [min_eq_left (by omega), testBitNat_eq, testBitNat_eq]
      have hm1 : m < 2 ^ (m + 1) := lt_trans m.lt_two_pow_self (Nat.pow_lt_pow_right (by omega)
        (Nat.lt_succ_self m))
      have hmi : m < 2 ^ i := lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.div_eq_of_lt hm1, Nat.div_eq_of_lt hmi]
  have hloc : ComputableInPolyTime
      (fun p : (List LTLOp × List ℕ) × ℕ => vwLocalOk p.1.1 p.2 (fun a => p.1.2.contains a))
      (encPair (encPair (encList encLTLOp) (encList encNat)) encUnary) encBool := by
    let encLoc := encPair (encPair (encList encLTLOp) (encList encNat)) encUnary
    have hpr : ComputableInPolyTime (fun p : (List LTLOp × List ℕ) × ℕ => p.1.1)
        encLoc (encList encLTLOp) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hlb : ComputableInPolyTime (fun p : (List LTLOp × List ℕ) × ℕ => p.1.2)
        encLoc (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hm : ComputableInPolyTime (fun p : (List LTLOp × List ℕ) × ℕ => p.2)
        encLoc encUnary := ComputableInPolyTime.snd _ _
    simp_rw [vwLocalOk_eq]
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encLTLOp).comp hpr)) ?_
    let encQ := encPair encLoc encUnary
    have hpr' := hpr.comp (ComputableInPolyTime.fst encLoc encUnary)
    have hlb' := hlb.comp (ComputableInPolyTime.fst encLoc encUnary)
    have hm' := hm.comp (ComputableInPolyTime.fst encLoc encUnary)
    have hi := ComputableInPolyTime.snd encLoc encUnary
    have hlt_i : ComputableInPolyTime
        (fun q : ((List LTLOp × List ℕ) × ℕ) × ℕ => decide (q.2 < q.1.1.1.length)) encQ encBool :=
      ComputableInPolyTime.unary_lt.comp
        (hi.prod ((ComputableInPolyTime.length_list encLTLOp).comp hpr'))
    have hop := ComputableInPolyTime.listGetDWithInput hpr' hi (LTLOp.atom 0)
    have htr := computableInPolyTime_ltlOp_toTriple.comp hop
    have htag := (ComputableInPolyTime.fst _ _).comp htr
    have ha1 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htr)
    have ha2 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htr)
    have hbi := computableInPolyTime_testBitNat.comp (hm'.prod hi)
    have hba1 := htbBin.comp (hm'.prod ha1)
    have hba2 := htbBin.comp (hm'.prod ha2)
    have hcont : ComputableInPolyTime
        (fun q : ((List LTLOp × List ℕ) × ℕ) × ℕ =>
          q.1.1.2.contains (q.1.1.1.getD q.2 (.atom 0)).toTriple.2.1)
        encQ encBool := by
      have h := ComputableInPolyTime.anyWithInput
        (test := fun (q : ((List LTLOp × List ℕ) × ℕ) × ℕ) (x : ℕ) =>
          (q.1.1.1.getD q.2 (.atom 0)).toTriple.2.1 == x)
        hlb'
        (ComputableInPolyTime.beq (ha1.comp (ComputableInPolyTime.fst encQ encNat))
          (ComputableInPolyTime.snd encQ encNat))
      convert h using 1
      funext q
      rw [List.contains_eq_any_beq]
      rfl
    have c0 := ComputableInPolyTime.beq hbi hcont
    have c1 := ComputableInPolyTime.beq hbi (ComputableInPolyTime.bool_not.comp hba1)
    have c2 := ComputableInPolyTime.beq hbi (ComputableInPolyTime.bool_or' hba1 hba2)
    have c3 := ComputableInPolyTime.const (encIn := encQ) (encOut := encBool) true
    have c4 := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hba2) hbi)
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hbi)
        (ComputableInPolyTime.bool_or' hba2 hba1))
    have hbody := hlt_i.ite'
      ((ComputableInPolyTime.decide_eq' htag (ComputableInPolyTime.const 0)).ite' c0
        ((ComputableInPolyTime.decide_eq' htag (ComputableInPolyTime.const 1)).ite' c1
          ((ComputableInPolyTime.decide_eq' htag (ComputableInPolyTime.const 2)).ite' c2
            ((ComputableInPolyTime.decide_eq' htag (ComputableInPolyTime.const 3)).ite' c3 c4))))
      (ComputableInPolyTime.const true)
    convert hbody using 1
    funext ⟨⟨⟨pr, lb⟩, m⟩, i⟩
    dsimp only [Function.comp_apply]
    by_cases hlt : i < pr.length
    · rw [List.getElem?_eq_getElem hlt]
      simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
      cases pr[i] <;> simp [Bool.or_assoc]
    · rw [List.getElem?_eq_none (by omega)]
      simp [hlt]
  have hnxt : ComputableInPolyTime
      (fun p : List LTLOp × ℕ × ℕ => vwNextOk p.1 p.2.1 p.2.2)
      (encPair (encList encLTLOp) (encPair encUnary encUnary)) encBool := by
    let encN := encPair (encList encLTLOp) (encPair encUnary encUnary)
    have hpr : ComputableInPolyTime (fun p : List LTLOp × ℕ × ℕ => p.1)
        encN (encList encLTLOp) := ComputableInPolyTime.fst _ _
    have hm1 : ComputableInPolyTime (fun p : List LTLOp × ℕ × ℕ => p.2.1)
        encN encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hm2 : ComputableInPolyTime (fun p : List LTLOp × ℕ × ℕ => p.2.2)
        encN encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    simp_rw [vwNextOk_eq]
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encLTLOp).comp hpr)) ?_
    let encQ := encPair encN encUnary
    have hpr' := hpr.comp (ComputableInPolyTime.fst encN encUnary)
    have hm1' := hm1.comp (ComputableInPolyTime.fst encN encUnary)
    have hm2' := hm2.comp (ComputableInPolyTime.fst encN encUnary)
    have hi := ComputableInPolyTime.snd encN encUnary
    have hlt_i := ComputableInPolyTime.unary_lt.comp
      (hi.prod ((ComputableInPolyTime.length_list encLTLOp).comp hpr'))
    have hop := ComputableInPolyTime.listGetDWithInput hpr' hi (LTLOp.atom 0)
    have htr := computableInPolyTime_ltlOp_toTriple.comp hop
    have htag := (ComputableInPolyTime.fst _ _).comp htr
    have ha1 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htr)
    have ha2 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htr)
    have hb1i := computableInPolyTime_testBitNat.comp (hm1'.prod hi)
    have hb2i := computableInPolyTime_testBitNat.comp (hm2'.prod hi)
    have hb1a1 := htbBin.comp (hm1'.prod ha1)
    have hb1a2 := htbBin.comp (hm1'.prod ha2)
    have hb2a1 := htbBin.comp (hm2'.prod ha1)
    have c3 := ComputableInPolyTime.beq hb1i hb2a1
    have c4 := ComputableInPolyTime.beq hb1i
      (ComputableInPolyTime.bool_or' hb1a2 (ComputableInPolyTime.bool_and' hb1a1 hb2i))
    have hbody := hlt_i.ite'
      ((ComputableInPolyTime.decide_eq' htag (ComputableInPolyTime.const 3)).ite' c3
        ((ComputableInPolyTime.decide_eq' htag (ComputableInPolyTime.const 4)).ite' c4
          (ComputableInPolyTime.const true)))
      (ComputableInPolyTime.const true)
    convert hbody using 1
    funext ⟨⟨pr, m1, m2⟩, i⟩
    dsimp only [Function.comp_apply]
    by_cases hlt : i < pr.length
    · rw [List.getElem?_eq_getElem hlt]
      simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
      cases pr[i] <;> simp
    · rw [List.getElem?_eq_none (by omega)]
      simp [hlt]
  have hcnt : ComputableInPolyTime
      (fun p : List LTLOp × ℕ × ℕ => vwNextCounter p.1 p.2.1 p.2.2)
      (encPair (encList encLTLOp) (encPair encUnary encUnary)) encUnary := by
    let encC := encPair (encList encLTLOp) (encPair encUnary encUnary)
    have hpr : ComputableInPolyTime (fun p : List LTLOp × ℕ × ℕ => p.1)
        encC (encList encLTLOp) := ComputableInPolyTime.fst _ _
    have hm : ComputableInPolyTime (fun p : List LTLOp × ℕ × ℕ => p.2.1)
        encC encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hc : ComputableInPolyTime (fun p : List LTLOp × ℕ × ℕ => p.2.2)
        encC encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hge := ComputableInPolyTime.unary_le.comp
      (((ComputableInPolyTime.length_list encLTLOp).comp hpr).prod hc)
    have hop := ComputableInPolyTime.listGetDWithInput hpr hc (LTLOp.atom 0)
    have htr := computableInPolyTime_ltlOp_toTriple.comp hop
    have htag := (ComputableInPolyTime.fst _ _).comp htr
    have ha2 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htr)
    have hbc := computableInPolyTime_testBitNat.comp (hm.prod hc)
    have hba2 := htbBin.comp (hm.prod ha2)
    have hc1 := ComputableInPolyTime.unary_add' hc (ComputableInPolyTime.const 1)
    have hbody := hge.ite' (ComputableInPolyTime.const 0)
      ((ComputableInPolyTime.decide_eq' htag (ComputableInPolyTime.const 4)).ite'
        ((ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hbc) hba2).ite' hc1 hc)
        hc1)
    convert hbody using 1
    funext ⟨pr, m, c⟩
    rw [vwNextCounter_eq]
    dsimp only [Function.comp_apply]
    by_cases hlt : pr.length ≤ c
    · simp [hlt]
    · have hc_lt : c < pr.length := by omega
      rw [List.getElem?_eq_getElem hc_lt]
      simp only [show ¬ c ≥ pr.length by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, Option.getD_some]
      cases pr[c] <;> simp
  have htrans : ComputableInPolyTime
      (fun p : List LTLOp × List (List ℕ) × ℕ => (buildVWNBATable p.1 p.2.1 p.2.2).2.2.2)
      encIn (encList (encList encBits)) := by
    refine ComputableInPolyTime.mapWithInput hlbls ?_
    let enc1 := encPair encIn (encList encNat)
    have hq1 := hq.comp (ComputableInPolyTime.fst encIn (encList encNat))
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hq1) ?_
    let enc2 := encPair enc1 encUnary
    have hq2 := hq1.comp (ComputableInPolyTime.fst enc1 encUnary)
    refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hq2) ?_
    have hbase := (ComputableInPolyTime.fst encIn (encList encNat)).comp
      ((ComputableInPolyTime.fst enc1 encUnary).comp (ComputableInPolyTime.fst enc2 encUnary))
    have hpr3 := hprog.comp hbase
    have hlb3 := (ComputableInPolyTime.snd encIn (encList encNat)).comp
      ((ComputableInPolyTime.fst enc1 encUnary).comp (ComputableInPolyTime.fst enc2 encUnary))
    have hL13 := hL1.comp hbase
    have hs3 := (ComputableInPolyTime.snd enc1 encUnary).comp
      (ComputableInPolyTime.fst enc2 encUnary)
    have hs3' := ComputableInPolyTime.snd enc2 encUnary
    have hm3 := ComputableInPolyTime.unary_div' hs3 hL13
    have hc3 := ComputableInPolyTime.unary_mod' hs3 hL13
    have hm3' := ComputableInPolyTime.unary_div' hs3' hL13
    have hc3' := ComputableInPolyTime.unary_mod' hs3' hL13
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (hloc.comp ((hpr3.prod hlb3).prod hm3))
        (hnxt.comp (hpr3.prod (hm3.prod hm3'))))
      (ComputableInPolyTime.unary_beq hc3' (hcnt.comp (hpr3.prod (hm3.prod hc3))))
  exact hq.prod (hinit.prod (hacc.prod htrans))

end Papers.arxiv_2207_09707
