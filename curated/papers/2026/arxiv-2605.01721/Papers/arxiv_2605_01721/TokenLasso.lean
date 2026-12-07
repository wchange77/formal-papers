module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, Max von Hippel, Cristina
   Nita-Rotaru, "Automated Channel Fault Analysis with Tofu", arXiv:2605.01721,
   https://arxiv.org/abs/2605.01721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01721.TokenAutomaton
import Mathlib.Data.List.GetD
import Mathlib.Logic.Relation

/-!
# Soundness and Completeness of the Prefix-Token Breakpoint Lasso

This module proves that the single-pass prefix-token breakpoint transition checker
`checkProdStep` from `Papers.arxiv_2605_01721.TokenAutomaton` characterizes LTL
model-checking violations exactly via accepting lassos (`mem_ltlModelCheckViolation_iff_lasso`).

## Main results

* `Papers.arxiv_2605_01721.mem_ltlModelCheckViolation_iff_lasso`:
  `(P, φ) ∈ LTLModelCheckViolation` if and only if `P` is well-formed and `checkProdStep` admits
  an accepting configuration reachable from `initCfg` with a non-empty cycle back to itself.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib

/-! ### Soundness: Accepting `ProdCfg` Lasso Implies LTL Violation -/

private lemma dEmpty_getD_false {d : List Bool} (hd : (d.all fun b => !b) = true) (r : ℕ) :
    d.getD r false = false := by
  rw [List.all_eq_true] at hd
  by_cases hr : r < d.length
  · rw [List.getD_eq_getElem _ _ hr]
    have hmem := hd d[r] (List.getElem_mem hr)
    simpa using hmem
  · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hr)]

/-- Along any infinite `tokStepOk`-valid sequence with infinitely many debt-empty states,
`tokEval` agrees identically with `LTLFormula.Sat` for every subformula `θ` at offset `off`. -/
lemma tokEval_eq_true_iff_sat
    (L : ℕ → List ℕ) (x u d : ℕ → List Bool)
    (hinf : ∀ n, ∃ k ≥ n, ((d k).all fun b => !b) = true)
    (θ : LTLFormula ℕ) (off : ℕ)
    (hstep : ∀ i, tokStepOk (L i) (L (i + 1)) (x i) (u i) (d i)
      (x (i + 1)) (u (i + 1)) (d (i + 1)) ((d i).all fun b => !b) θ off = true) :
    ∀ i, tokEval (L i) (x i) (u i) θ off = true ↔
      LTLFormula.Sat ⟨fun k => { p | p ∈ L k }⟩ i θ := by
  induction θ generalizing off with
  | top =>
    intro i
    simp
  | atom p =>
    intro i
    simp
  | neg θ₁ ih =>
    have hstep₁ : ∀ i, tokStepOk (L i) (L (i + 1)) (x i) (u i) (d i)
        (x (i + 1)) (u (i + 1)) (d (i + 1)) ((d i).all fun b => !b) θ₁ off = true := fun i => by
      have h := hstep i
      rw [tokStepOk_neg] at h
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1.1.1.1
    intro i
    simp only [tokEval_neg, Bool.not_eq_true', Bool.eq_false_iff, LTLFormula.sat_neg_iff]
    exact not_congr (ih off hstep₁ i)
  | and θ₁ θ₂ ih₁ ih₂ =>
    have hstep₂ : ∀ i, tokStepOk (L i) (L (i + 1)) (x i) (u i) (d i)
        (x (i + 1)) (u (i + 1)) (d (i + 1)) ((d i).all fun b => !b) θ₂ off = true := fun i => by
      have h := hstep i
      rw [tokStepOk_and] at h
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1.1.1.1.1
    have hstep₁ : ∀ i, tokStepOk (L i) (L (i + 1)) (x i) (u i) (d i)
        (x (i + 1)) (u (i + 1)) (d (i + 1)) ((d i).all fun b => !b)
        θ₁ (off + θ₂.tokens.length) = true := fun i => by
      have h := hstep i
      rw [tokStepOk_and] at h
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1.1.1.1.2
    intro i
    simp only [tokEval_and, Bool.and_eq_true, LTLFormula.sat_and_iff]
    exact and_congr (ih₁ _ hstep₁ i) (ih₂ _ hstep₂ i)
  | next θ₁ ih =>
    have hstep₁ : ∀ i, tokStepOk (L i) (L (i + 1)) (x i) (u i) (d i)
        (x (i + 1)) (u (i + 1)) (d (i + 1)) ((d i).all fun b => !b) θ₁ off = true := fun i => by
      have h := hstep i
      rw [tokStepOk_next] at h
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1.1.1
    have hnext : ∀ i, (x i).getD (off + θ₁.tokens.length) false =
        tokEval (L (i + 1)) (x (i + 1)) (u (i + 1)) θ₁ off := fun i => by
      have h := hstep i
      rw [tokStepOk_next] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1.1.1.2
    intro i
    simp only [tokEval_next, hnext i, LTLFormula.sat_next_iff]
    exact ih off hstep₁ (i + 1)
  | «until» θ₁ θ₂ ih₁ ih₂ =>
    let r := off + θ₂.tokens.length + θ₁.tokens.length
    have hstep₂ : ∀ i, tokStepOk (L i) (L (i + 1)) (x i) (u i) (d i)
        (x (i + 1)) (u (i + 1)) (d (i + 1)) ((d i).all fun b => !b) θ₂ off = true := fun i => by
      have h := hstep i
      rw [tokStepOk_until] at h
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1.1.1
    have hstep₁ : ∀ i, tokStepOk (L i) (L (i + 1)) (x i) (u i) (d i)
        (x (i + 1)) (u (i + 1)) (d (i + 1)) ((d i).all fun b => !b)
        θ₁ (off + θ₂.tokens.length) = true := fun i => by
      have h := hstep i
      rw [tokStepOk_until] at h
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1.1.2
    have hunfold : ∀ i, (u i).getD r false =
        (tokEval (L i) (x i) (u i) θ₂ off ||
          (tokEval (L i) (x i) (u i) θ₁ (off + θ₂.tokens.length) &&
            (u (i + 1)).getD r false)) := fun i => by
      have h := hstep i
      rw [tokStepOk_until] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.2
    have hdebt : ∀ i, (d (i + 1)).getD r false =
        if ((d i).all fun b => !b) then (u (i + 1)).getD r false
        else ((d i).getD r false && !tokEval (L i) (x i) (u i) θ₂ off) := fun i => by
      have h := hstep i
      rw [tokStepOk_until] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    intro i
    simp only [tokEval_until, LTLFormula.sat_until_iff]
    constructor
    · intro hui
      have hex : ∃ k, tokEval (L (i + k)) (x (i + k)) (u (i + k)) θ₂ off = true := by
        refine Classical.byContradiction fun hno => ?_
        have hfalse : ∀ k, tokEval (L (i + k)) (x (i + k)) (u (i + k)) θ₂ off = false := by
          intro k
          cases hv : tokEval (L (i + k)) (x (i + k)) (u (i + k)) θ₂ off
          · rfl
          · exact (hno ⟨k, hv⟩).elim
        have hu_all : ∀ k, (u (i + k)).getD r false = true := by
          intro k
          induction k with
          | zero => simpa [r] using hui
          | succ k ihk =>
            have h := hunfold (i + k)
            rw [ihk, hfalse k] at h
            simp only [Bool.false_or] at h
            exact (Bool.and_eq_true _ _ |>.mp h.symm).2
        obtain ⟨m, hmi, hm_empty⟩ := hinf i
        have hd_succ : (d (m + 1)).getD r false = true := by
          simp only [hdebt m, hm_empty, ite_true]
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmi
          exact hu_all (t + 1)
        have hd_stuck : ∀ t, (d (m + 1 + t)).getD r false = true := by
          intro t
          induction t with
          | zero => simpa using hd_succ
          | succ t iht =>
            have hne : ((d (m + 1 + t)).all fun b => !b) = false := by
              cases hall : ((d (m + 1 + t)).all fun b => !b)
              · rfl
              · have := dEmpty_getD_false hall r
                rw [iht] at this
                exact absurd this (by decide)
            simp only [Nat.add_succ, hdebt (m + 1 + t), hne, Bool.false_eq_true, ite_false, iht]
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmi
            have hf := hfalse (s + 1 + t)
            rw [show i + (s + 1 + t) = i + s + 1 + t by omega] at hf
            rw [hf]
            rfl
        obtain ⟨k, hk, hk_empty⟩ := hinf (m + 1)
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
        have h1 := dEmpty_getD_false hk_empty r
        rw [hd_stuck t] at h1
        exact absurd h1 (by decide)
      classical
      let k := Nat.find hex
      have hk_true : tokEval (L (i + k)) (x (i + k)) (u (i + k)) θ₂ off = true :=
        Nat.find_spec hex
      have hk_min : ∀ j < k, tokEval (L (i + j)) (x (i + j)) (u (i + j)) θ₂ off = false := by
        intro j hj
        cases hv : tokEval (L (i + j)) (x (i + j)) (u (i + j)) θ₂ off
        · rfl
        · exact (Nat.find_min hex hj hv).elim
      have hu_prefix : ∀ j ≤ k, (u (i + j)).getD r false = true := by
        intro j hj
        induction j with
        | zero => simpa [r] using hui
        | succ j ihj =>
          have h := hunfold (i + j)
          rw [ihj (Nat.le_of_succ_le hj), hk_min j hj] at h
          simp only [Bool.false_or] at h
          exact (Bool.and_eq_true _ _ |>.mp h.symm).2
      refine ⟨i + k, Nat.le_add_right i k, (ih₂ off hstep₂ (i + k)).mp hk_true,
        fun m him hmk => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le him
      have hjk : j < k := by omega
      apply (ih₁ (off + θ₂.tokens.length) hstep₁ (i + j)).mp
      have h := hunfold (i + j)
      rw [hu_prefix j (Nat.le_of_lt hjk), hk_min j hjk] at h
      simp only [Bool.false_or] at h
      exact (Bool.and_eq_true _ _ |>.mp h.symm).1
    · rintro ⟨j, hij, hsat₂, hsat₁⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      clear hij
      induction k generalizing i with
      | zero =>
        rw [show off + θ₂.tokens.length + θ₁.tokens.length = r from rfl,
          hunfold i, (ih₂ off hstep₂ i).mpr (by simpa using hsat₂), Bool.true_or]
      | succ k ihk =>
        have h1 : tokEval (L i) (x i) (u i) θ₁ (off + θ₂.tokens.length) = true :=
          (ih₁ (off + θ₂.tokens.length) hstep₁ i).mpr (hsat₁ i le_rfl (by omega))
        have h2 : (u (i + 1)).getD r false = true :=
          ihk (i + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsat₂)
            (fun m hm1 hm2 => hsat₁ m (by omega) (by omega))
        rw [show off + θ₂.tokens.length + θ₁.tokens.length = r from rfl, hunfold i, h1, h2]
        simp

/-- Extract a concrete state list witnessing `Relation.ReflTransGen R a b`. -/
lemma list_of_reflTransGen {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, l.length ≥ 1 ∧ l.head? = some a ∧ l.getLast? = some b ∧
      ∀ (i : ℕ) (hi : i + 1 < l.length), R l[i] l[i + 1] := by
  induction h with
  | refl =>
    exact ⟨[a], by simp, rfl, rfl, fun i hi => by simp at hi⟩
  | @tail c d _ hcd ih =>
    obtain ⟨l, hlen, hhead, hlast, hstep⟩ := ih
    refine ⟨l ++ [d], by simp, ?_, by simp, ?_⟩
    · cases l with
      | nil => simp at hlen
      | cons x xs => simpa using hhead
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < l.length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
        exact hstep i hlt
      · have heq : i + 1 = l.length := by omega
        have hi_lt : i < l.length := by omega
        rw [List.getElem_append_left hi_lt, List.getElem_append_right (Nat.le_of_eq heq.symm)]
        have hidx : i + 1 - l.length = 0 := by omega
        simp only [hidx, List.getElem_cons_zero]
        have hlc : l[i] = c := by
          have hl : l[l.length - 1]'(by omega) = c := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
            exact Option.some.inj hlast
          have hsub : i = l.length - 1 := by omega
          simpa [hsub] using hl
        rw [hlc]
        exact hcd

/-- Extract a non-empty cyclic state list witnessing `Relation.TransGen R c c`. -/
lemma cycle_of_transGen {α : Type*} {R : α → α → Prop} {c : α}
    (h : Relation.TransGen R c c) :
    ∃ cyc : List α, cyc.length ≥ 1 ∧ cyc.head? = some c ∧
      ∀ (i : ℕ) (hi : i < cyc.length),
        R cyc[i] (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
  cases h with
  | single hcc =>
    exact ⟨[c], by simp, rfl, fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this
      simpa using hcc⟩
  | @tail b _ hcb hbc =>
    obtain ⟨l, hlen, hhead, hlast, hstep⟩ :=
      list_of_reflTransGen (Relation.TransGen.to_reflTransGen hcb)
    refine ⟨l, hlen, hhead, fun i hi => ?_⟩
    by_cases hlt : i + 1 < l.length
    · have hmod : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt hlt
      simpa only [hmod] using hstep i hlt
    · have heq : i + 1 = l.length := by omega
      have hmod : (i + 1) % l.length = 0 := by rw [heq, Nat.mod_self]
      have hl0 : l[0]'(by omega) = c := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
        exact Option.some.inj hhead
      have hllast : l[l.length - 1]'(by omega) = b := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
        exact Option.some.inj hlast
      have hli : l[i] = b := by
        have hsub : i = l.length - 1 := by omega
        simpa [hsub] using hllast
      simp only [hmod, hl0, hli]
      exact hbc

/-! ### Completeness: LTL Violation Implies Accepting `ProdCfg` Lasso -/

section Completeness

/-- Semantic `X`-token bit vector for an infinite word `w` at position `i`. -/
@[expose] noncomputable def mkXBits (w : ωSequence (Set ℕ)) (i : ℕ) : LTLFormula ℕ → List Bool
  | .top => [false]
  | .atom _ => [false]
  | .neg θ₁ => mkXBits w i θ₁ ++ [false]
  | .and θ₁ θ₂ => mkXBits w i θ₂ ++ mkXBits w i θ₁ ++ [false]
  | .next θ₁ =>
    mkXBits w i θ₁ ++ [@decide (LTLFormula.Sat w i (.next θ₁)) (Classical.propDecidable _)]
  | .until θ₁ θ₂ => mkXBits w i θ₂ ++ mkXBits w i θ₁ ++ [false]

/-- Semantic `U`-token bit vector for an infinite word `w` at position `i`. -/
@[expose] noncomputable def mkUBits (w : ωSequence (Set ℕ)) (i : ℕ) : LTLFormula ℕ → List Bool
  | .top => [false]
  | .atom _ => [false]
  | .neg θ₁ => mkUBits w i θ₁ ++ [false]
  | .and θ₁ θ₂ => mkUBits w i θ₂ ++ mkUBits w i θ₁ ++ [false]
  | .next θ₁ => mkUBits w i θ₁ ++ [false]
  | .until θ₁ θ₂ =>
    mkUBits w i θ₂ ++ mkUBits w i θ₁ ++
      [@decide (LTLFormula.Sat w i (.until θ₁ θ₂)) (Classical.propDecidable _)]

/-- One-step semantic Miyano–Hayashi breakpoint debt bit vector update. -/
@[expose] noncomputable def mkDBitsStep (w : ωSequence (Set ℕ)) (i : ℕ)
    (dPrev : List Bool) (dEmpty : Bool) : LTLFormula ℕ → ℕ → List Bool
  | .top, _ => [false]
  | .atom _, _ => [false]
  | .neg θ₁, off => mkDBitsStep w i dPrev dEmpty θ₁ off ++ [false]
  | .and θ₁ θ₂, off =>
    mkDBitsStep w i dPrev dEmpty θ₂ off ++
      mkDBitsStep w i dPrev dEmpty θ₁ (off + θ₂.tokens.length) ++ [false]
  | .next θ₁, off => mkDBitsStep w i dPrev dEmpty θ₁ off ++ [false]
  | .until θ₁ θ₂, off =>
    let r := off + θ₂.tokens.length + θ₁.tokens.length
    mkDBitsStep w i dPrev dEmpty θ₂ off ++
      mkDBitsStep w i dPrev dEmpty θ₁ (off + θ₂.tokens.length) ++
      [if dEmpty then @decide (LTLFormula.Sat w (i + 1) (.until θ₁ θ₂)) (Classical.propDecidable _)
       else (dPrev.getD r false && !@decide (LTLFormula.Sat w i θ₂) (Classical.propDecidable _))]

/-- Sequence of semantic Miyano–Hayashi breakpoint debt bit vectors along `w`. -/
@[expose] noncomputable def mkDBitsSeq (w : ωSequence (Set ℕ)) (φ : LTLFormula ℕ) : ℕ → List Bool
  | 0 => List.replicate φ.tokens.length false
  | i + 1 =>
    let dPrev := mkDBitsSeq w φ i
    mkDBitsStep w i dPrev (dPrev.all fun b => !b) φ 0

/-- Length of `mkXBits` equals token length. -/
lemma length_mkXBits (w : ωSequence (Set ℕ)) (i : ℕ) (θ : LTLFormula ℕ) :
    (mkXBits w i θ).length = θ.tokens.length := by
  induction θ <;> simp [mkXBits, *] <;> omega

/-- Length of `mkUBits` equals token length. -/
lemma length_mkUBits (w : ωSequence (Set ℕ)) (i : ℕ) (θ : LTLFormula ℕ) :
    (mkUBits w i θ).length = θ.tokens.length := by
  induction θ <;> simp [mkUBits, *] <;> omega

private lemma length_mkDBitsStep (w : ωSequence (Set ℕ)) (i : ℕ)
    (dPrev : List Bool) (dEmpty : Bool) (θ : LTLFormula ℕ) (off : ℕ) :
    (mkDBitsStep w i dPrev dEmpty θ off).length = θ.tokens.length := by
  induction θ generalizing off <;> simp [mkDBitsStep, *] <;> omega

/-- Length of `mkDBitsSeq` equals token length. -/
lemma length_mkDBitsSeq (w : ωSequence (Set ℕ)) (φ : LTLFormula ℕ) (i : ℕ) :
    (mkDBitsSeq w φ i).length = φ.tokens.length := by
  cases i with
  | zero => simp [mkDBitsSeq]
  | succ i => exact length_mkDBitsStep w i _ _ φ 0

private lemma getD_append_mid {α : Type*} (pre mid post : List α) (k : ℕ) (hk : k < mid.length)
    (d : α) : (pre ++ mid ++ post).getD (pre.length + k) d = mid.getD k d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hk]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

private lemma getD_append_right_zero {α : Type*} (pre : List α) (a : α) (post : List α) (d : α) :
    (pre ++ [a] ++ post).getD pre.length d = a := by
  have h := getD_append_mid pre [a] post 0 (by simp) d
  simp only [Nat.add_zero, List.getD_cons_zero] at h
  exact h

/-- Semantic `tokEval` agrees with `LTLFormula.Sat` on `mkXBits`/`mkUBits`. -/
lemma tokEval_mkBits
    (w : ωSequence (Set ℕ)) (L : List ℕ) (i : ℕ)
    (hL : ∀ p, L.contains p = true ↔ p ∈ w i)
    (θ : LTLFormula ℕ) (preX postX preU postU : List Bool)
    (hpreX : preX.length = preU.length) :
    tokEval L (preX ++ mkXBits w i θ ++ postX) (preU ++ mkUBits w i θ ++ postU) θ preX.length =
      @decide (LTLFormula.Sat w i θ) (Classical.propDecidable _) := by
  classical
  induction θ generalizing preX postX preU postU with
  | top =>
    simp
  | atom p =>
    simp only [tokEval_atom, LTLFormula.sat_atom_iff]
    cases hc : L.contains p
    · have hnot : p ∉ w i := fun h => by
        have := (hL p).mpr h
        rw [hc] at this
        exact absurd this (by decide)
      exact (decide_eq_false hnot).symm
    · exact (decide_eq_true ((hL p).mp hc)).symm
  | neg θ₁ ih =>
    have h1 := ih preX (false :: postX) preU (false :: postU) hpreX
    simp only [mkXBits, mkUBits, List.append_assoc, List.cons_append, List.nil_append] at h1 ⊢
    simp only [tokEval_neg, h1, LTLFormula.sat_neg_iff, decide_not]
  | and θ₁ θ₂ ih₁ ih₂ =>
    have h2 := ih₂ preX (mkXBits w i θ₁ ++ false :: postX)
      preU (mkUBits w i θ₁ ++ false :: postU) hpreX
    have h1 := ih₁ (preX ++ mkXBits w i θ₂) (false :: postX)
      (preU ++ mkUBits w i θ₂) (false :: postU)
      (by simp [length_mkXBits, length_mkUBits, hpreX])
    simp only [List.length_append, length_mkXBits, List.append_assoc] at h1 h2
    simp only [mkXBits, mkUBits, tokEval_and, List.append_assoc, List.cons_append, List.nil_append,
      LTLFormula.sat_and_iff]
    rw [h1, h2]
    by_cases hA : LTLFormula.Sat w i θ₁ <;> by_cases hB : LTLFormula.Sat w i θ₂ <;> simp [hA, hB]
  | next θ₁ _ =>
    simp only [tokEval_next, mkXBits]
    have hlen : (preX ++ mkXBits w i θ₁).length = preX.length + θ₁.tokens.length := by
      simp [length_mkXBits]
    rw [← hlen, ← List.append_assoc, getD_append_right_zero]
  | «until» θ₁ θ₂ _ _ =>
    simp only [tokEval_until, mkUBits]
    have hlen : (preU ++ mkUBits w i θ₂ ++ mkUBits w i θ₁).length =
        preX.length + θ₂.tokens.length + θ₁.tokens.length := by
      simp [length_mkUBits, hpreX, Nat.add_assoc]
    rw [← hlen, ← List.append_assoc, ← List.append_assoc, getD_append_right_zero]

/-- Semantic `mkXBits`/`mkUBits` satisfies `tokCanonOk`. -/
lemma tokCanonOk_mkBits (w : ωSequence (Set ℕ)) (i : ℕ) (θ : LTLFormula ℕ)
    (preX postX preU postU : List Bool) (hpreX : preX.length = preU.length) :
    tokCanonOk (preX ++ mkXBits w i θ ++ postX) (preU ++ mkUBits w i θ ++ postU) θ preX.length =
      true := by
  classical
  induction θ generalizing preX postX preU postU with
  | top =>
    simp only [tokCanonOk_top, mkXBits, mkUBits]
    rw [getD_append_right_zero, hpreX, getD_append_right_zero]
    rfl
  | atom _ =>
    simp only [tokCanonOk_atom, mkXBits, mkUBits]
    rw [getD_append_right_zero, hpreX, getD_append_right_zero]
    rfl
  | neg θ₁ ih =>
    have h1 := ih preX (false :: postX) preU (false :: postU) hpreX
    simp only [tokCanonOk_neg, mkXBits, mkUBits, List.append_assoc, List.cons_append,
      List.nil_append] at h1 ⊢
    rw [h1, Bool.true_and]
    have hx : (preX ++ mkXBits w i θ₁ ++ [false] ++ postX).getD
        (preX.length + θ₁.tokens.length) false = false := by
      rw [show preX.length + θ₁.tokens.length = (preX ++ mkXBits w i θ₁).length by
        simp [length_mkXBits]]
      exact getD_append_right_zero _ _ _ _
    have hu : (preU ++ mkUBits w i θ₁ ++ [false] ++ postU).getD
        (preX.length + θ₁.tokens.length) false = false := by
      rw [show preX.length + θ₁.tokens.length = (preU ++ mkUBits w i θ₁).length by
        simp [length_mkUBits, hpreX]]
      exact getD_append_right_zero _ _ _ _
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hx hu
    rw [hx, hu]
    rfl
  | and θ₁ θ₂ ih₁ ih₂ =>
    have h2 := ih₂ preX (mkXBits w i θ₁ ++ false :: postX)
      preU (mkUBits w i θ₁ ++ false :: postU) hpreX
    have h1 := ih₁ (preX ++ mkXBits w i θ₂) (false :: postX)
      (preU ++ mkUBits w i θ₂) (false :: postU)
      (by simp [length_mkXBits, length_mkUBits, hpreX])
    simp only [List.length_append, length_mkXBits, List.append_assoc] at h1 h2
    simp only [tokCanonOk_and, mkXBits, mkUBits, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [h2, h1, Bool.true_and, Bool.true_and]
    have hx : (preX ++ mkXBits w i θ₂ ++ mkXBits w i θ₁ ++ [false] ++ postX).getD
        (preX.length + θ₂.tokens.length + θ₁.tokens.length) false = false := by
      rw [show preX.length + θ₂.tokens.length + θ₁.tokens.length =
        (preX ++ mkXBits w i θ₂ ++ mkXBits w i θ₁).length by simp [length_mkXBits, Nat.add_assoc]]
      exact getD_append_right_zero _ _ _ _
    have hu : (preU ++ mkUBits w i θ₂ ++ mkUBits w i θ₁ ++ [false] ++ postU).getD
        (preX.length + θ₂.tokens.length + θ₁.tokens.length) false = false := by
      rw [show preX.length + θ₂.tokens.length + θ₁.tokens.length =
        (preU ++ mkUBits w i θ₂ ++ mkUBits w i θ₁).length by
          simp [length_mkUBits, hpreX, Nat.add_assoc]]
      exact getD_append_right_zero _ _ _ _
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hx hu
    rw [hx, hu]
    rfl
  | next θ₁ ih =>
    have h1 := ih preX (decide (LTLFormula.Sat w i (.next θ₁)) :: postX)
      preU (false :: postU) hpreX
    simp only [tokCanonOk_next, mkXBits, mkUBits, List.append_assoc, List.cons_append,
      List.nil_append] at h1 ⊢
    rw [h1, Bool.true_and]
    have hu : (preU ++ mkUBits w i θ₁ ++ [false] ++ postU).getD
        (preX.length + θ₁.tokens.length) false = false := by
      rw [show preX.length + θ₁.tokens.length = (preU ++ mkUBits w i θ₁).length by
        simp [length_mkUBits, hpreX]]
      exact getD_append_right_zero _ _ _ _
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hu
    rw [hu]
    rfl
  | «until» θ₁ θ₂ ih₁ ih₂ =>
    have h2 := ih₂ preX (mkXBits w i θ₁ ++ false :: postX)
      preU (mkUBits w i θ₁ ++ decide (LTLFormula.Sat w i (.until θ₁ θ₂)) :: postU) hpreX
    have h1 := ih₁ (preX ++ mkXBits w i θ₂) (false :: postX)
      (preU ++ mkUBits w i θ₂) (decide (LTLFormula.Sat w i (.until θ₁ θ₂)) :: postU)
      (by simp [length_mkXBits, length_mkUBits, hpreX])
    simp only [List.length_append, length_mkXBits, List.append_assoc] at h1 h2
    simp only [tokCanonOk_until, mkXBits, mkUBits, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [h2, h1, Bool.true_and, Bool.true_and]
    have hx : (preX ++ mkXBits w i θ₂ ++ mkXBits w i θ₁ ++ [false] ++ postX).getD
        (preX.length + θ₂.tokens.length + θ₁.tokens.length) false = false := by
      rw [show preX.length + θ₂.tokens.length + θ₁.tokens.length =
        (preX ++ mkXBits w i θ₂ ++ mkXBits w i θ₁).length by simp [length_mkXBits, Nat.add_assoc]]
      exact getD_append_right_zero _ _ _ _
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hx
    rw [hx]
    rfl

/-- Breakpoint debt invariant for `mkDBitsSeq`. -/
def DebtValid (w : ωSequence (Set ℕ)) (i : ℕ) (d : List Bool) : LTLFormula ℕ → ℕ → Prop
  | .top, off => d.getD off false = false
  | .atom _, off => d.getD off false = false
  | .neg θ₁, off => DebtValid w i d θ₁ off ∧ d.getD (off + θ₁.tokens.length) false = false
  | .and θ₁ θ₂, off =>
    DebtValid w i d θ₂ off ∧ DebtValid w i d θ₁ (off + θ₂.tokens.length) ∧
      d.getD (off + θ₂.tokens.length + θ₁.tokens.length) false = false
  | .next θ₁, off => DebtValid w i d θ₁ off ∧ d.getD (off + θ₁.tokens.length) false = false
  | .until θ₁ θ₂, off =>
    DebtValid w i d θ₂ off ∧ DebtValid w i d θ₁ (off + θ₂.tokens.length) ∧
      (d.getD (off + θ₂.tokens.length + θ₁.tokens.length) false = true →
        LTLFormula.Sat w i (.until θ₁ θ₂))

private lemma debtValid_replicate_false (w : ωSequence (Set ℕ)) (i : ℕ) (N : ℕ)
    (θ : LTLFormula ℕ) (off : ℕ) :
    DebtValid w i (List.replicate N false) θ off := by
  have hget : ∀ k, (List.replicate N false).getD k false = false := fun k => by
    by_cases hk : k < N
    · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
  induction θ generalizing off with
  | top | atom _ => exact hget off
  | neg _ ih | next _ ih => exact ⟨ih off, hget _⟩
  | and _ _ ih₁ ih₂ => exact ⟨ih₂ off, ih₁ _, hget _⟩
  | «until» _ _ ih₁ ih₂ =>
    exact ⟨ih₂ off, ih₁ _, fun h => by rw [hget] at h; exact absurd h (by decide)⟩

private lemma debtValid_mkDBitsStep (w : ωSequence (Set ℕ)) (i : ℕ)
    (dPrev : List Bool) (dEmpty : Bool) (θ : LTLFormula ℕ) (preD postD : List Bool)
    (hprev : DebtValid w i dPrev θ preD.length) :
    DebtValid w (i + 1)
      (preD ++ mkDBitsStep w i dPrev dEmpty θ preD.length ++ postD) θ preD.length := by
  classical
  induction θ generalizing preD postD with
  | top | atom _ =>
    simp only [DebtValid, mkDBitsStep]
    exact getD_append_right_zero preD false postD false
  | neg θ₁ ih =>
    have h1 := ih preD (false :: postD) hprev.1
    simp only [DebtValid, mkDBitsStep, List.append_assoc, List.cons_append,
      List.nil_append] at h1 ⊢
    refine ⟨h1, ?_⟩
    have h := getD_append_right_zero (preD ++ mkDBitsStep w i dPrev dEmpty θ₁ preD.length)
      false postD false
    simp only [List.length_append, length_mkDBitsStep, List.append_assoc, List.cons_append,
      List.nil_append] at h
    exact h
  | and θ₁ θ₂ ih₁ ih₂ =>
    have h2 := ih₂ preD
      (mkDBitsStep w i dPrev dEmpty θ₁ (preD.length + θ₂.tokens.length) ++ false :: postD)
      hprev.1
    have h1 := ih₁ (preD ++ mkDBitsStep w i dPrev dEmpty θ₂ preD.length) (false :: postD)
      (by simpa [length_mkDBitsStep] using hprev.2.1)
    simp only [List.length_append, length_mkDBitsStep, List.append_assoc] at h1 h2
    simp only [DebtValid, mkDBitsStep, List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨h2, h1, ?_⟩
    have h := getD_append_right_zero
      (preD ++ mkDBitsStep w i dPrev dEmpty θ₂ preD.length ++
        mkDBitsStep w i dPrev dEmpty θ₁ (preD.length + θ₂.tokens.length))
      false postD false
    simp only [List.length_append, length_mkDBitsStep, List.append_assoc, List.cons_append,
      List.nil_append, ← Nat.add_assoc] at h
    exact h
  | next θ₁ ih =>
    have h1 := ih preD (false :: postD) hprev.1
    simp only [DebtValid, mkDBitsStep, List.append_assoc, List.cons_append,
      List.nil_append] at h1 ⊢
    refine ⟨h1, ?_⟩
    have h := getD_append_right_zero (preD ++ mkDBitsStep w i dPrev dEmpty θ₁ preD.length)
      false postD false
    simp only [List.length_append, length_mkDBitsStep, List.append_assoc, List.cons_append,
      List.nil_append] at h
    exact h
  | «until» θ₁ θ₂ ih₁ ih₂ =>
    let r := preD.length + θ₂.tokens.length + θ₁.tokens.length
    let bit :=
      if dEmpty then decide (LTLFormula.Sat w (i + 1) (.until θ₁ θ₂))
      else (dPrev.getD r false && !decide (LTLFormula.Sat w i θ₂))
    have h2 := ih₂ preD
      (mkDBitsStep w i dPrev dEmpty θ₁ (preD.length + θ₂.tokens.length) ++ bit :: postD)
      hprev.1
    have h1 := ih₁ (preD ++ mkDBitsStep w i dPrev dEmpty θ₂ preD.length) (bit :: postD)
      (by simpa [length_mkDBitsStep] using hprev.2.1)
    simp only [List.length_append, length_mkDBitsStep, List.append_assoc] at h1 h2
    simp only [DebtValid, mkDBitsStep, List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨h2, h1, ?_⟩
    have hget : (preD ++ mkDBitsStep w i dPrev dEmpty θ₂ preD.length ++
        mkDBitsStep w i dPrev dEmpty θ₁ (preD.length + θ₂.tokens.length) ++ [bit] ++ postD).getD
        r false = bit := by
      rw [show r = (preD ++ mkDBitsStep w i dPrev dEmpty θ₂ preD.length ++
        mkDBitsStep w i dPrev dEmpty θ₁ (preD.length + θ₂.tokens.length)).length by
          simp [r, length_mkDBitsStep, Nat.add_assoc]]
      exact getD_append_right_zero _ _ _ _
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hget
    intro hb
    rw [show preD.length + θ₂.tokens.length + θ₁.tokens.length = r from rfl, hget] at hb
    dsimp only [bit] at hb
    cases hdE : dEmpty
    · simp only [hdE, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hb
      have hsat := hprev.2.2 hb.1
      rw [LTLFormula.sat_until_unfold] at hsat
      exact (hsat.resolve_left hb.2).2
    · simp only [hdE, ite_true, decide_eq_true_eq] at hb
      exact hb

/-- `mkDBitsSeq` satisfies `DebtValid` at every step `i`. -/
lemma debtValid_mkDBitsSeq (w : ωSequence (Set ℕ)) (φ : LTLFormula ℕ) (i : ℕ) :
    DebtValid w i (mkDBitsSeq w φ i) φ 0 := by
  induction i with
  | zero => exact debtValid_replicate_false w 0 φ.tokens.length φ 0
  | succ i ih =>
    simpa [mkDBitsSeq] using
      debtValid_mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b) φ [] [] ih

/-- Semantic `mkXBits`/`mkUBits`/`mkDBitsStep` satisfies `tokStepOk`. -/
lemma tokStepOk_mkBits
    (w : ωSequence (Set ℕ)) (L L' : List ℕ) (i : ℕ)
    (hL : ∀ p, L.contains p = true ↔ p ∈ w i)
    (hL' : ∀ p, L'.contains p = true ↔ p ∈ w (i + 1))
    (dPrev : List Bool) (dEmpty : Bool)
    (θ : LTLFormula ℕ)
    (preX postX preU postU preX' postX' preU' postU' preD' postD' : List Bool)
    (hpreU : preU.length = preX.length)
    (hpreX' : preX'.length = preX.length)
    (hpreU' : preU'.length = preX.length)
    (hpreD' : preD'.length = preX.length)
    (hprev : DebtValid w i dPrev θ preX.length) :
    tokStepOk L L'
      (preX ++ mkXBits w i θ ++ postX)
      (preU ++ mkUBits w i θ ++ postU)
      dPrev
      (preX' ++ mkXBits w (i + 1) θ ++ postX')
      (preU' ++ mkUBits w (i + 1) θ ++ postU')
      (preD' ++ mkDBitsStep w i dPrev dEmpty θ preX.length ++ postD')
      dEmpty θ preX.length = true := by
  classical
  induction θ generalizing preX postX preU postU preX' postX' preU' postU' preD' postD' with
  | top | atom _ =>
    simp only [tokStepOk_top, tokStepOk_atom, mkXBits, mkUBits, mkDBitsStep]
    have hx := getD_append_right_zero preX false postX false
    have hu : (preU ++ [false] ++ postU).getD preX.length false = false := by
      rw [← hpreU]; exact getD_append_right_zero preU false postU false
    have hx' : (preX' ++ [false] ++ postX').getD preX.length false = false := by
      rw [← hpreX']; exact getD_append_right_zero preX' false postX' false
    have hu' : (preU' ++ [false] ++ postU').getD preX.length false = false := by
      rw [← hpreU']; exact getD_append_right_zero preU' false postU' false
    have hd' : (preD' ++ [false] ++ postD').getD preX.length false = false := by
      rw [← hpreD']; exact getD_append_right_zero preD' false postD' false
    rw [hx, hu, hprev, hx', hu', hd']
    rfl
  | neg θ₁ ih =>
    have h1 := ih preX (false :: postX) preU (false :: postU)
      preX' (false :: postX') preU' (false :: postU') preD' (false :: postD')
      hpreU hpreX' hpreU' hpreD' hprev.1
    simp only [tokStepOk_neg, mkXBits, mkUBits, mkDBitsStep, List.append_assoc, List.cons_append,
      List.nil_append] at h1 ⊢
    rw [h1, Bool.true_and]
    have hx := getD_append_right_zero (preX ++ mkXBits w i θ₁) false postX false
    have hu := getD_append_right_zero (preU ++ mkUBits w i θ₁) false postU false
    have hx' := getD_append_right_zero (preX' ++ mkXBits w (i + 1) θ₁) false postX' false
    have hu' := getD_append_right_zero (preU' ++ mkUBits w (i + 1) θ₁) false postU' false
    have hd' := getD_append_right_zero
      (preD' ++ mkDBitsStep w i dPrev dEmpty θ₁ preX.length) false postD' false
    simp only [List.length_append, length_mkXBits, length_mkUBits, length_mkDBitsStep,
      hpreU, hpreX', hpreU', hpreD', List.append_assoc, List.cons_append, List.nil_append]
      at hx hu hx' hu' hd'
    rw [hx, hu, hprev.2, hx', hu', hd']
    rfl
  | and θ₁ θ₂ ih₁ ih₂ =>
    have h2 := ih₂
      preX (mkXBits w i θ₁ ++ false :: postX)
      preU (mkUBits w i θ₁ ++ false :: postU)
      preX' (mkXBits w (i + 1) θ₁ ++ false :: postX')
      preU' (mkUBits w (i + 1) θ₁ ++ false :: postU')
      preD' (mkDBitsStep w i dPrev dEmpty θ₁ (preX.length + θ₂.tokens.length) ++ false :: postD')
      hpreU hpreX' hpreU' hpreD' hprev.1
    have h1 := ih₁
      (preX ++ mkXBits w i θ₂) (false :: postX)
      (preU ++ mkUBits w i θ₂) (false :: postU)
      (preX' ++ mkXBits w (i + 1) θ₂) (false :: postX')
      (preU' ++ mkUBits w (i + 1) θ₂) (false :: postU')
      (preD' ++ mkDBitsStep w i dPrev dEmpty θ₂ preX.length) (false :: postD')
      (by simp [length_mkXBits, length_mkUBits, hpreU])
      (by simp [length_mkXBits, hpreX'])
      (by simp [length_mkXBits, length_mkUBits, hpreU'])
      (by simp [length_mkXBits, length_mkDBitsStep, hpreD'])
      (by simpa [length_mkXBits] using hprev.2.1)
    simp only [List.length_append, length_mkXBits, List.append_assoc] at h1 h2
    simp only [tokStepOk_and, mkXBits, mkUBits, mkDBitsStep, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [h2, h1, Bool.true_and, Bool.true_and]
    have hx := getD_append_right_zero (preX ++ mkXBits w i θ₂ ++ mkXBits w i θ₁) false postX false
    have hu := getD_append_right_zero (preU ++ mkUBits w i θ₂ ++ mkUBits w i θ₁) false postU false
    have hx' := getD_append_right_zero
      (preX' ++ mkXBits w (i + 1) θ₂ ++ mkXBits w (i + 1) θ₁) false postX' false
    have hu' := getD_append_right_zero
      (preU' ++ mkUBits w (i + 1) θ₂ ++ mkUBits w (i + 1) θ₁) false postU' false
    have hd' := getD_append_right_zero
      (preD' ++ mkDBitsStep w i dPrev dEmpty θ₂ preX.length ++
        mkDBitsStep w i dPrev dEmpty θ₁ (preX.length + θ₂.tokens.length)) false postD' false
    simp only [List.length_append, length_mkXBits, length_mkUBits, length_mkDBitsStep,
      hpreU, hpreX', hpreU', hpreD', List.append_assoc, List.cons_append, List.nil_append,
      ← Nat.add_assoc] at hx hu hx' hu' hd'
    rw [hx, hu, hprev.2.2, hx', hu', hd']
    rfl
  | next θ₁ ih =>
    have h1 := ih
      preX (decide (LTLFormula.Sat w i (.next θ₁)) :: postX)
      preU (false :: postU)
      preX' (decide (LTLFormula.Sat w (i + 1) (.next θ₁)) :: postX')
      preU' (false :: postU')
      preD' (false :: postD')
      hpreU hpreX' hpreU' hpreD' hprev.1
    have hev' := tokEval_mkBits w L' (i + 1) hL' θ₁
      preX' (decide (LTLFormula.Sat w (i + 1) (.next θ₁)) :: postX')
      preU' (false :: postU') (by omega)
    rw [hpreX'] at hev'
    simp only [tokStepOk_next, mkXBits, mkUBits, mkDBitsStep, List.append_assoc, List.cons_append,
      List.nil_append] at h1 hev' ⊢
    rw [h1, hev', Bool.true_and]
    have hx := getD_append_right_zero (preX ++ mkXBits w i θ₁)
      (decide (LTLFormula.Sat w i (.next θ₁))) postX false
    have hu := getD_append_right_zero (preU ++ mkUBits w i θ₁) false postU false
    have hu' := getD_append_right_zero (preU' ++ mkUBits w (i + 1) θ₁) false postU' false
    have hd' := getD_append_right_zero
      (preD' ++ mkDBitsStep w i dPrev dEmpty θ₁ preX.length) false postD' false
    simp only [List.length_append, length_mkXBits, length_mkUBits, length_mkDBitsStep,
      hpreU, hpreU', hpreD', List.append_assoc, List.cons_append, List.nil_append]
      at hx hu hu' hd'
    rw [hx, hu, hprev.2, hu', hd']
    simp [LTLFormula.sat_next_iff]
  | «until» θ₁ θ₂ ih₁ ih₂ =>
    let r := preX.length + θ₂.tokens.length + θ₁.tokens.length
    let bit :=
      if dEmpty then decide (LTLFormula.Sat w (i + 1) (.until θ₁ θ₂))
      else (dPrev.getD r false && !decide (LTLFormula.Sat w i θ₂))
    have h2 := ih₂
      preX (mkXBits w i θ₁ ++ false :: postX)
      preU (mkUBits w i θ₁ ++ decide (LTLFormula.Sat w i (.until θ₁ θ₂)) :: postU)
      preX' (mkXBits w (i + 1) θ₁ ++ false :: postX')
      preU' (mkUBits w (i + 1) θ₁ ++ decide (LTLFormula.Sat w (i + 1) (.until θ₁ θ₂)) :: postU')
      preD' (mkDBitsStep w i dPrev dEmpty θ₁ (preX.length + θ₂.tokens.length) ++ bit :: postD')
      hpreU hpreX' hpreU' hpreD' hprev.1
    have h1 := ih₁
      (preX ++ mkXBits w i θ₂) (false :: postX)
      (preU ++ mkUBits w i θ₂) (decide (LTLFormula.Sat w i (.until θ₁ θ₂)) :: postU)
      (preX' ++ mkXBits w (i + 1) θ₂) (false :: postX')
      (preU' ++ mkUBits w (i + 1) θ₂) (decide (LTLFormula.Sat w (i + 1) (.until θ₁ θ₂)) :: postU')
      (preD' ++ mkDBitsStep w i dPrev dEmpty θ₂ preX.length) (bit :: postD')
      (by simp [length_mkXBits, length_mkUBits, hpreU])
      (by simp [length_mkXBits, hpreX'])
      (by simp [length_mkXBits, length_mkUBits, hpreU'])
      (by simp [length_mkXBits, length_mkDBitsStep, hpreD'])
      (by simpa [length_mkXBits] using hprev.2.1)
    have hev₂ := tokEval_mkBits w L i hL θ₂
      preX (mkXBits w i θ₁ ++ false :: postX)
      preU (mkUBits w i θ₁ ++ decide (LTLFormula.Sat w i (.until θ₁ θ₂)) :: postU) hpreU.symm
    have hev₁ := tokEval_mkBits w L i hL θ₁
      (preX ++ mkXBits w i θ₂) (false :: postX)
      (preU ++ mkUBits w i θ₂) (decide (LTLFormula.Sat w i (.until θ₁ θ₂)) :: postU)
      (by simp [length_mkXBits, length_mkUBits, hpreU])
    simp only [List.length_append, length_mkXBits, List.append_assoc] at h1 h2 hev₁ hev₂
    simp only [tokStepOk_until, mkXBits, mkUBits, mkDBitsStep, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [h2, h1, hev₂, hev₁, Bool.true_and, Bool.true_and]
    have hx := getD_append_right_zero (preX ++ mkXBits w i θ₂ ++ mkXBits w i θ₁) false postX false
    have hx' := getD_append_right_zero
      (preX' ++ mkXBits w (i + 1) θ₂ ++ mkXBits w (i + 1) θ₁) false postX' false
    have hu := getD_append_right_zero (preU ++ mkUBits w i θ₂ ++ mkUBits w i θ₁)
      (decide (LTLFormula.Sat w i (.until θ₁ θ₂))) postU false
    have hu' := getD_append_right_zero (preU' ++ mkUBits w (i + 1) θ₂ ++ mkUBits w (i + 1) θ₁)
      (decide (LTLFormula.Sat w (i + 1) (.until θ₁ θ₂))) postU' false
    have hd' := getD_append_right_zero
      (preD' ++ mkDBitsStep w i dPrev dEmpty θ₂ preX.length ++
        mkDBitsStep w i dPrev dEmpty θ₁ (preX.length + θ₂.tokens.length)) bit postD' false
    simp only [List.length_append, length_mkXBits, length_mkUBits, length_mkDBitsStep,
      hpreU, hpreX', hpreU', hpreD', List.append_assoc, List.cons_append, List.nil_append,
      ← Nat.add_assoc] at hx hx' hu hu' hd'
    rw [hx, hx', hu, hu', hd']
    have hunf : decide (LTLFormula.Sat w i (.until θ₁ θ₂)) =
        (decide (LTLFormula.Sat w i θ₂) ||
          (decide (LTLFormula.Sat w i θ₁) &&
            decide (LTLFormula.Sat w (i + 1) (.until θ₁ θ₂)))) := by
      rw [LTLFormula.sat_until_unfold]
      by_cases h2' : LTLFormula.Sat w i θ₂ <;>
        by_cases h1' : LTLFormula.Sat w i θ₁ <;>
        by_cases hU' : LTLFormula.Sat w (i + 1) (.until θ₁ θ₂) <;>
        simp [h2', h1', hU']
    simp only [Bool.not_false, Bool.true_and, hunf, beq_self_eq_true, bit, r]

private lemma exists_slice_debt_cleared (w : ωSequence (Set ℕ)) (φ : LTLFormula ℕ) (n : ℕ)
    (θ : LTLFormula ℕ) (off : ℕ)
    (hslice : ∀ i,
      ∃ pre post : List Bool, pre.length = off ∧
        mkDBitsSeq w φ (i + 1) =
          pre ++ mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b) θ off ++
            post)
    (hvalid : ∀ i, DebtValid w i (mkDBitsSeq w φ i) θ off) :
    ∃ M ≥ n, ∀ k ≥ M,
      (∀ j, n ≤ j → j < k → ((mkDBitsSeq w φ j).all fun b => !b) = false) →
      ∀ idx < θ.tokens.length, (mkDBitsSeq w φ k).getD (off + idx) false = false := by
  induction θ generalizing off with
  | top | atom _ =>
    refine ⟨n + 1, Nat.le_succ n, fun k hk _ idx hidx => ?_⟩
    have hidx0 : idx = 0 := by
      simp only [LTLFormula.length_tokens_top, LTLFormula.length_tokens_atom] at hidx
      omega
    subst hidx0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show n + 1 + m = (n + m) + 1 by omega]
    obtain ⟨pre, post, hpre, heq⟩ := hslice (n + m)
    rw [heq, mkDBitsStep, Nat.add_zero, ← hpre]
    exact getD_append_right_zero pre false post false
  | neg θ₁ ih =>
    have hslice₁ : ∀ i, ∃ pre post : List Bool, pre.length = off ∧
        mkDBitsSeq w φ (i + 1) =
          pre ++ mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b) θ₁ off ++
            post := fun i => by
      obtain ⟨pre, post, hpre, heq⟩ := hslice i
      exact ⟨pre, false :: post, hpre, by simpa [mkDBitsStep, List.append_assoc] using heq⟩
    obtain ⟨M₁, hM₁, hclr₁⟩ := ih off hslice₁ (fun i => (hvalid i).1)
    refine ⟨max M₁ (n + 1), le_trans hM₁ (le_max_left _ _), fun k hk hno idx hidx => ?_⟩
    rw [LTLFormula.length_tokens_neg] at hidx
    by_cases hlt : idx < θ₁.tokens.length
    · exact hclr₁ k (le_trans (le_max_left _ _) hk) hno idx hlt
    · have heq : idx = θ₁.tokens.length := by omega
      subst heq
      exact (hvalid k).2
  | next θ₁ ih =>
    have hslice₁ : ∀ i, ∃ pre post : List Bool, pre.length = off ∧
        mkDBitsSeq w φ (i + 1) =
          pre ++ mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b) θ₁ off ++
            post := fun i => by
      obtain ⟨pre, post, hpre, heq⟩ := hslice i
      exact ⟨pre, false :: post, hpre, by simpa [mkDBitsStep, List.append_assoc] using heq⟩
    obtain ⟨M₁, hM₁, hclr₁⟩ := ih off hslice₁ (fun i => (hvalid i).1)
    refine ⟨max M₁ (n + 1), le_trans hM₁ (le_max_left _ _), fun k hk hno idx hidx => ?_⟩
    rw [LTLFormula.length_tokens_next] at hidx
    by_cases hlt : idx < θ₁.tokens.length
    · exact hclr₁ k (le_trans (le_max_left _ _) hk) hno idx hlt
    · have heq : idx = θ₁.tokens.length := by omega
      subst heq
      exact (hvalid k).2
  | and θ₁ θ₂ ih₁ ih₂ =>
    have hslice₂ : ∀ i, ∃ pre post : List Bool, pre.length = off ∧
        mkDBitsSeq w φ (i + 1) =
          pre ++ mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b) θ₂ off ++
            post := fun i => by
      obtain ⟨pre, post, hpre, heq⟩ := hslice i
      exact ⟨pre,
        mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b)
          θ₁ (off + θ₂.tokens.length) ++ false :: post,
        hpre, by simpa [mkDBitsStep, List.append_assoc] using heq⟩
    have hslice₁ : ∀ i, ∃ pre post : List Bool, pre.length = off + θ₂.tokens.length ∧
        mkDBitsSeq w φ (i + 1) =
          pre ++ mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b)
            θ₁ (off + θ₂.tokens.length) ++ post := fun i => by
      obtain ⟨pre, post, hpre, heq⟩ := hslice i
      exact ⟨pre ++ mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b) θ₂ off,
        false :: post, by simp [hpre, length_mkDBitsStep],
        by simpa [mkDBitsStep, List.append_assoc] using heq⟩
    obtain ⟨M₂, hM₂, hclr₂⟩ := ih₂ off hslice₂ (fun i => (hvalid i).1)
    obtain ⟨M₁, hM₁, hclr₁⟩ := ih₁ (off + θ₂.tokens.length) hslice₁ (fun i => (hvalid i).2.1)
    refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun k hk hno idx hidx => ?_⟩
    rw [LTLFormula.length_tokens_and] at hidx
    by_cases hlt₂ : idx < θ₂.tokens.length
    · exact hclr₂ k (le_trans (le_max_right _ _) hk) hno idx hlt₂
    · by_cases hlt₁ : idx < θ₂.tokens.length + θ₁.tokens.length
      · have := hclr₁ k (le_trans (le_max_left _ _) hk) hno (idx - θ₂.tokens.length) (by omega)
        rwa [show off + θ₂.tokens.length + (idx - θ₂.tokens.length) = off + idx by omega] at this
      · have heq : idx = θ₂.tokens.length + θ₁.tokens.length := by omega
        subst heq
        simpa [Nat.add_assoc] using (hvalid k).2.2
  | «until» θ₁ θ₂ ih₁ ih₂ =>
    classical
    let r := off + θ₂.tokens.length + θ₁.tokens.length
    have hslice₂ : ∀ i, ∃ pre post : List Bool, pre.length = off ∧
        mkDBitsSeq w φ (i + 1) =
          pre ++ mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b) θ₂ off ++
            post := fun i => by
      obtain ⟨pre, post, hpre, heq⟩ := hslice i
      let bit :=
        if ((mkDBitsSeq w φ i).all fun b => !b) then
          decide (LTLFormula.Sat w (i + 1) (.until θ₁ θ₂))
        else ((mkDBitsSeq w φ i).getD r false && !decide (LTLFormula.Sat w i θ₂))
      refine ⟨pre,
        mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b)
          θ₁ (off + θ₂.tokens.length) ++ bit :: post,
        hpre, ?_⟩
      simpa [mkDBitsStep, List.append_assoc, bit, r] using heq
    have hslice₁ : ∀ i, ∃ pre post : List Bool, pre.length = off + θ₂.tokens.length ∧
        mkDBitsSeq w φ (i + 1) =
          pre ++ mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b)
            θ₁ (off + θ₂.tokens.length) ++ post := fun i => by
      obtain ⟨pre, post, hpre, heq⟩ := hslice i
      let bit :=
        if ((mkDBitsSeq w φ i).all fun b => !b) then
          decide (LTLFormula.Sat w (i + 1) (.until θ₁ θ₂))
        else ((mkDBitsSeq w φ i).getD r false && !decide (LTLFormula.Sat w i θ₂))
      refine ⟨pre ++ mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b) θ₂ off,
        bit :: post, by simp [hpre, length_mkDBitsStep], ?_⟩
      simpa [mkDBitsStep, List.append_assoc, bit, r] using heq
    obtain ⟨M₂, hM₂, hclr₂⟩ := ih₂ off hslice₂ (fun i => (hvalid i).1)
    obtain ⟨M₁, hM₁, hclr₁⟩ := ih₁ (off + θ₂.tokens.length) hslice₁ (fun i => (hvalid i).2.1)
    have hstep_r : ∀ i,
        (mkDBitsSeq w φ (i + 1)).getD r false =
          if ((mkDBitsSeq w φ i).all fun b => !b) then
            decide (LTLFormula.Sat w (i + 1) (.until θ₁ θ₂))
          else
            ((mkDBitsSeq w φ i).getD r false && !decide (LTLFormula.Sat w i θ₂)) := by
      intro i
      obtain ⟨pre, post, hpre, heq⟩ := hslice i
      rw [heq, mkDBitsStep]
      have hlen : (pre ++
          mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b) θ₂ off ++
          mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b)
            θ₁ (off + θ₂.tokens.length)).length = r := by
        simp [r, hpre, length_mkDBitsStep, Nat.add_assoc]
      conv_lhs => rw [← hlen, ← List.append_assoc, ← List.append_assoc]
      exact getD_append_right_zero _ _ _ _
    have hroot : ∃ Mr ≥ n, ∀ k ≥ Mr,
        (∀ j, n ≤ j → j < k → ((mkDBitsSeq w φ j).all fun b => !b) = false) →
        (mkDBitsSeq w φ k).getD r false = false := by
      have hstay : ∀ m k, n ≤ m → m ≤ k →
          (∀ j, n ≤ j → j < k → ((mkDBitsSeq w φ j).all fun b => !b) = false) →
          (mkDBitsSeq w φ m).getD r false = false →
          (mkDBitsSeq w φ k).getD r false = false := by
        intro m k hnm hmk hno hm
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmk
        induction t with
        | zero => simpa using hm
        | succ t iht =>
          simp only [← Nat.add_assoc, hstep_r (m + t), hno (m + t) (by omega) (by omega),
            Bool.false_eq_true, ite_false]
          rw [iht (by omega) (fun j h1 h2 => hno j h1 (by omega))]
          rfl
      cases hdn : (mkDBitsSeq w φ n).getD r false
      · exact ⟨n, le_rfl, fun k hk hno => hstay n k le_rfl hk hno hdn⟩
      · have hsatU := (hvalid n).2.2 hdn
        rw [LTLFormula.sat_until_iff] at hsatU
        obtain ⟨j₀, hnj₀, hsat₂, _⟩ := hsatU
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnj₀
        refine ⟨n + t + 1, by omega, fun k hk hno => ?_⟩
        have hclr_at : (mkDBitsSeq w φ (n + t + 1)).getD r false = false := by
          simp only [hstep_r (n + t), hno (n + t) (by omega) (by omega),
            Bool.false_eq_true, ite_false]
          simp [hsat₂]
        exact hstay (n + t + 1) k (by omega) hk hno hclr_at
    obtain ⟨Mr, hMr, hclrR⟩ := hroot
    refine ⟨max (max M₁ M₂) Mr, le_trans hMr (le_max_right _ _), fun k hk hno idx hidx => ?_⟩
    rw [LTLFormula.length_tokens_until] at hidx
    by_cases hlt₂ : idx < θ₂.tokens.length
    · exact hclr₂ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk) hno idx hlt₂
    · by_cases hlt₁ : idx < θ₂.tokens.length + θ₁.tokens.length
      · have := hclr₁ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk) hno
          (idx - θ₂.tokens.length) (by omega)
        rwa [show off + θ₂.tokens.length + (idx - θ₂.tokens.length) = off + idx by omega] at this
      · have heq : idx = θ₂.tokens.length + θ₁.tokens.length := by omega
        subst heq
        simpa [r, Nat.add_assoc] using hclrR k (le_trans (le_max_right _ _) hk) hno

/-- The semantic debt vector `mkDBitsSeq` empties infinitely often along any word `w`. -/
lemma mkDBitsSeq_inf_empty (w : ωSequence (Set ℕ)) (φ : LTLFormula ℕ) :
    ∀ n, ∃ k ≥ n, ((mkDBitsSeq w φ k).all fun b => !b) = true := by
  intro n
  have hslice : ∀ i, ∃ pre post : List Bool, pre.length = 0 ∧
      mkDBitsSeq w φ (i + 1) =
        pre ++ mkDBitsStep w i (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b) φ 0 ++
          post := fun i => ⟨[], [], rfl, by simp [mkDBitsSeq]⟩
  obtain ⟨M, hM, hclr⟩ := exists_slice_debt_cleared w φ n φ 0 hslice (debtValid_mkDBitsSeq w φ)
  refine Classical.byContradiction fun hno => ?_
  have hall_false : ∀ j, n ≤ j → ((mkDBitsSeq w φ j).all fun b => !b) = false := by
    intro j hj
    cases hv : (mkDBitsSeq w φ j).all fun b => !b
    · rfl
    · exact (hno ⟨j, hj, hv⟩).elim
  have hM_empty : ((mkDBitsSeq w φ M).all fun b => !b) = true := by
    rw [List.all_eq_true]
    intro b hb
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb
    have hidx' : idx < φ.tokens.length := by rwa [length_mkDBitsSeq] at hidx
    have h0 := hclr M le_rfl (fun j hnj _ => hall_false j hnj) idx hidx'
    rw [Nat.zero_add, List.getD_eq_getElem _ _ hidx] at h0
    simp [h0]
  have := hall_false M hM
  rw [hM_empty] at this
  exact absurd this (by decide)

end Completeness

/-! ### Main Equivalence Theorem -/

/-- **Lasso Characterization of LTL Model-Checking Violation**:
`(P, φ) ∈ LTLModelCheckViolation` if and only if `P` is well-formed and the single-pass
breakpoint transition relation `checkProdStep` admits an accepting lasso from `initCfg`. -/
theorem mem_ltlModelCheckViolation_iff_lasso (I : MCInstance) :
    I ∈ LTLModelCheckViolation ↔
      I.1.WellFormed ∧
        ∃ c : ProdCfg,
          isAcceptCfg I c = true ∧
          Relation.ReflTransGen (fun a b => checkProdStep I a b = true) initCfg c ∧
          Relation.TransGen (fun a b => checkProdStep I a b = true) c c := by
  classical
  rcases I with ⟨P, φ⟩
  constructor
  · rintro ⟨hWF, hnot⟩
    refine ⟨hWF, ?_⟩
    rw [Process.models_iff] at hnot
    push Not at hnot
    obtain ⟨ss, αs, hrun, hnotMod⟩ := hnot
    let w : ωSequence (Set ℕ) := (P.toProcess hWF).labelTrace ss
    have hL : ∀ i p, (P.labels.getD (ss i).val []).contains p = true ↔ p ∈ w i := by
      intro i p
      rw [Process.labelTrace_apply, FinProcess.toProcess_label,
        List.getD_eq_getElem _ _ (ss i).isLt]
      simp
    let cfg : ℕ → ProdCfg := fun i =>
      ⟨false, (ss i).val, mkXBits w i φ, mkUBits w i φ, mkDBitsSeq w φ i⟩
    have h0 : checkProdStep (P, φ) initCfg (cfg 0) = true := by
      rw [checkProdStep_init_iff (P, φ) initCfg (cfg 0) rfl]
      have hss0 : (ss 0).val = P.init := by
        have h := congrArg Fin.val hrun.init_eq
        rwa [FinProcess.toProcess_init] at h
      refine ⟨rfl, rfl, hss0, hWF.1, length_mkXBits w 0 φ, length_mkUBits w 0 φ,
        length_mkDBitsSeq w φ 0, ?_, ?_, ?_⟩
      · simp [cfg, mkDBitsSeq]
      · simpa [cfg] using tokCanonOk_mkBits w 0 φ [] [] [] [] rfl
      · have hev := tokEval_mkBits w (P.labels.getD (ss 0).val []) 0 (hL 0) φ [] [] [] [] rfl
        simp only [cfg, List.nil_append, List.append_nil, List.length_nil] at hev ⊢
        rw [hev]
        rw [LTLFormula.modelsWord_iff] at hnotMod
        exact decide_eq_false hnotMod
    have hstep : ∀ i, checkProdStep (P, φ) (cfg i) (cfg (i + 1)) = true := by
      intro i
      rw [checkProdStep_nonInit_iff (P, φ) (cfg i) (cfg (i + 1)) rfl]
      refine ⟨rfl, (ss i).isLt, (ss (i + 1)).isLt, ?_,
        length_mkXBits w i φ, length_mkUBits w i φ, length_mkDBitsSeq w φ i,
        length_mkXBits w (i + 1) φ, length_mkUBits w (i + 1) φ, length_mkDBitsSeq w φ (i + 1), ?_⟩
      · exact ⟨((ss i).val, αs i, (ss (i + 1)).val),
          (FinProcess.toProcess_tr_iff P hWF _ _ _).mp (hrun.tr i), rfl, rfl⟩
      · have htk := tokStepOk_mkBits w
          (P.labels.getD (ss i).val []) (P.labels.getD (ss (i + 1)).val []) i
          (hL i) (hL (i + 1)) (mkDBitsSeq w φ i) ((mkDBitsSeq w φ i).all fun b => !b)
          φ [] [] [] [] [] [] [] [] [] [] rfl rfl rfl rfl (debtValid_mkDBitsSeq w φ i)
        simpa only [cfg, mkDBitsSeq, List.nil_append, List.append_nil, List.length_nil] using htk
    let S := { c : ProdCfg |
      c.isInit = false ∧ c.stateIdx < P.labels.length ∧
        c.xBits.length = φ.tokens.length ∧
        c.uBits.length = φ.tokens.length ∧
        c.dBits.length = φ.tokens.length }
    have hS_fin : S.Finite := by
      let f : Fin P.labels.length ×
          (Fin φ.tokens.length → Bool) × (Fin φ.tokens.length → Bool) ×
          (Fin φ.tokens.length → Bool) → ProdCfg :=
        fun ⟨s, x, u, d⟩ => ⟨false, s.val, List.ofFn x, List.ofFn u, List.ofFn d⟩
      refine (Set.finite_range f).subset fun c hc => ?_
      rcases hc with ⟨hi, hs, hx, hu, hd⟩
      refine ⟨⟨⟨c.stateIdx, hs⟩,
        fun j => c.xBits[j.val]'(by omega),
        fun j => c.uBits[j.val]'(by omega),
        fun j => c.dBits[j.val]'(by omega)⟩, ?_⟩
      cases c
      simp only [f, ProdCfg.mk.injEq]
      refine ⟨hi.symm, trivial, ?_, ?_, ?_⟩ <;>
        exact List.ext_getElem (by simp [*]) (fun _ _ _ => by simp)
    have hacc_inf : ∀ n, ∃ k ≥ n, isAcceptCfg (P, φ) (cfg k) = true := by
      intro n
      obtain ⟨k, hk, hemp⟩ := mkDBitsSeq_inf_empty w φ n
      refine ⟨k, hk, (isAcceptCfg_eq_true_iff (P, φ) (cfg k)).mpr ?_⟩
      exact ⟨rfl, (ss k).isLt, length_mkXBits w k φ, length_mkUBits w k φ,
        length_mkDBitsSeq w φ k, hemp⟩
    let accSet : Set ℕ := { k | isAcceptCfg (P, φ) (cfg k) = true }
    have hacc_infinite : accSet.Infinite := Set.infinite_of_forall_exists_gt fun n => by
      obtain ⟨k, hk, hka⟩ := hacc_inf (n + 1)
      exact ⟨k, hka, by omega⟩
    have hmaps : Set.MapsTo cfg accSet S := fun k _ =>
      ⟨rfl, (ss k).isLt, length_mkXBits w k φ, length_mkUBits w k φ, length_mkDBitsSeq w φ k⟩
    have hnotInj : ¬ Set.InjOn cfg accSet := fun hinj =>
      hacc_infinite
        (Set.Finite.of_finite_image (hS_fin.subset (Set.image_subset_iff.mpr hmaps)) hinj)
    rw [Set.InjOn] at hnotInj
    push Not at hnotInj
    obtain ⟨i, hi, j, hj, heq, hne⟩ := hnotInj
    have hab : ∃ a b, a < b ∧ cfg a = cfg b ∧ isAcceptCfg (P, φ) (cfg a) = true := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨i, j, hlt, heq, hi⟩
      · exact ⟨j, i, hgt, heq.symm, hj⟩
    obtain ⟨a, b, hlt, heq, ha_acc⟩ := hab
    have hreach : ∀ m,
        Relation.ReflTransGen (fun u v => checkProdStep (P, φ) u v = true) initCfg (cfg m) := by
      intro m
      induction m with
      | zero => exact Relation.ReflTransGen.single h0
      | succ m ihm => exact ihm.tail (hstep m)
    have htrans : ∀ m t, t ≥ 1 →
        Relation.TransGen (fun u v => checkProdStep (P, φ) u v = true) (cfg m) (cfg (m + t)) := by
      intro m t ht
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
      clear ht
      induction t' with
      | zero => exact Relation.TransGen.single (hstep m)
      | succ t' iht =>
        rw [show m + (1 + (t' + 1)) = m + (1 + t') + 1 by omega]
        exact iht.tail (hstep (m + (1 + t')))
    refine ⟨cfg a, ha_acc, hreach a, ?_⟩
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hlt
    have htg := htrans a (t + 1) (by omega)
    rw [show a + (t + 1) = b by omega, ← heq] at htg
    exact htg
  · rintro ⟨hWF, c, hacc, hreach, hcyc⟩
    refine ⟨hWF, ?_⟩
    have hc_nonInit : c.isInit = false :=
      ((isAcceptCfg_eq_true_iff (P, φ) c).mp hacc).1
    rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨c₀, hinit_c₀, hc₀_c⟩
    · have : initCfg.isInit = c.isInit := congrArg ProdCfg.isInit heq
      rw [hc_nonInit] at this
      exact absurd this (by decide)
    · obtain ⟨stem, hstem_len, hstem_head, hstem_last, hstem_step⟩ := list_of_reflTransGen hc₀_c
      obtain ⟨cyc, hcyc_len, hcyc_head, hcyc_step⟩ := cycle_of_transGen hcyc
      let pref := stem.dropLast
      let seq : ℕ → ProdCfg := fun i =>
        if hi : i < pref.length then pref[i]
        else cyc[(i - pref.length) % cyc.length]'(Nat.mod_lt _ (by omega))
      have hstem0 : stem[0]'(by omega) = c₀ := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hstem_head
        exact Option.some.inj hstem_head
      have hstemLast : stem[stem.length - 1]'(by omega) = c := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hstem_last
        exact Option.some.inj hstem_last
      have hcyc0 : cyc[0]'(by omega) = c := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hcyc_head
        exact Option.some.inj hcyc_head
      have hpref_len : pref.length = stem.length - 1 := by
        simp [pref, List.length_dropLast]
      have hseq0 : seq 0 = c₀ := by
        dsimp only [seq]
        by_cases h0 : 0 < pref.length
        · simp only [h0, dite_true, pref, List.getElem_dropLast, hstem0]
        · have hlen1 : stem.length = 1 := by omega
          simp only [h0, dite_false, Nat.zero_sub, Nat.zero_mod, hcyc0]
          have h1 := hstemLast
          simp only [hlen1, Nat.sub_self] at h1
          exact h1.symm.trans hstem0
      have hseq_step : ∀ i, checkProdStep (P, φ) (seq i) (seq (i + 1)) = true := by
        intro i
        dsimp only [seq]
        by_cases h1 : i + 1 < pref.length
        · have h0 : i < pref.length := by omega
          simp only [h0, h1, dite_true, pref, List.getElem_dropLast]
          exact hstem_step i (by omega)
        · by_cases h0 : i < pref.length
          · have heq : i + 1 = pref.length := by omega
            have hseq_i : (if hi : i < pref.length then pref[i]
                else cyc[(i - pref.length) % cyc.length]'(Nat.mod_lt _ (by omega))) =
                stem[i]'(by omega) := by
              simp only [h0, dite_true, pref, List.getElem_dropLast]
            have hseq_i1 : (if hi : i + 1 < pref.length then pref[i + 1]
                else cyc[(i + 1 - pref.length) % cyc.length]'(Nat.mod_lt _ (by omega))) =
                stem[stem.length - 1]'(by omega) := by
              rw [dite_eq_right (fun h => absurd h h1)]
              simp only [heq, Nat.sub_self, Nat.zero_mod, hcyc0, ← hstemLast]
            rw [hseq_i, hseq_i1]
            have hst := hstem_step i (by omega)
            have hidx : i + 1 = stem.length - 1 := by omega
            simpa [hidx] using hst
          · simp only [h0, h1, dite_false]
            have hmod : (i + 1 - pref.length) % cyc.length =
                ((i - pref.length) % cyc.length + 1) % cyc.length := by
              rw [show i + 1 - pref.length = (i - pref.length) + 1 by omega]
              simp [Nat.add_mod]
            simpa only [hmod] using
              hcyc_step ((i - pref.length) % cyc.length) (Nat.mod_lt _ (by omega))
      have hseq_nonInit : ∀ i, (seq i).isInit = false := by
        intro i
        cases i with
        | zero =>
          rw [hseq0]
          exact checkProdStep_target_isInit_false hinit_c₀
        | succ i =>
          exact checkProdStep_target_isInit_false (hseq_step i)
      have hseq_step_info : ∀ i,
          (seq i).stateIdx < P.labels.length ∧
            (∃ t ∈ P.transitions, t.1 = (seq i).stateIdx ∧ t.2.2 = (seq (i + 1)).stateIdx) ∧
            tokStepOk
              (P.labels.getD (seq i).stateIdx []) (P.labels.getD (seq (i + 1)).stateIdx [])
              (seq i).xBits (seq i).uBits (seq i).dBits
              (seq (i + 1)).xBits (seq (i + 1)).uBits (seq (i + 1)).dBits
              ((seq i).dBits.all fun b => !b) φ 0 = true := by
        intro i
        have h := (checkProdStep_nonInit_iff (P, φ) (seq i) (seq (i + 1)) (hseq_nonInit i)).mp
          (hseq_step i)
        exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
      have hinf_empty : ∀ n, ∃ k ≥ n, ((seq k).dBits.all fun b => !b) = true := by
        intro n
        have hc_empty : (c.dBits.all fun b => !b) = true :=
          ((isAcceptCfg_eq_true_iff (P, φ) c).mp hacc).2.2.2.2.2
        let q := (n + cyc.length) / cyc.length + 1
        let k := pref.length + q * cyc.length
        refine ⟨k, ?_, ?_⟩
        · have : n < q * cyc.length := by
            have hdiv := Nat.lt_mul_div_succ (n + cyc.length) (by omega : 0 < cyc.length)
            have h1 : q * cyc.length = ((n + cyc.length) / cyc.length + 1) * cyc.length := rfl
            rw [h1, Nat.mul_comm]
            omega
          omega
        · have hk : ¬ k < pref.length := by omega
          have hmod : (k - pref.length) % cyc.length = 0 := by
            rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]
          have hseqk : seq k = c := by
            dsimp only [seq]
            simp only [hk, dite_false, hmod, hcyc0]
          rw [hseqk]
          exact hc_empty
      let ss : ωSequence (Fin P.labels.length) :=
        ⟨fun i => ⟨(seq i).stateIdx, (hseq_step_info i).1⟩⟩
      let αs : ωSequence (Option ℕ) :=
        ⟨fun i => ((hseq_step_info i).2.1.choose).2.1⟩
      have hrun : (P.toProcess hWF).Run ss αs := by
        refine Process.Run.mk ?_ fun i => ?_
        · apply Fin.ext
          rw [FinProcess.toProcess_init]
          change (seq 0).stateIdx = P.init
          rw [hseq0]
          exact ((checkProdStep_init_iff (P, φ) initCfg c₀ rfl).mp hinit_c₀).2.2.1
        · rw [FinProcess.toProcess_tr_iff]
          have hspec := (hseq_step_info i).2.1.choose_spec
          change ((seq i).stateIdx, ((hseq_step_info i).2.1.choose).2.1,
            (seq (i + 1)).stateIdx) ∈ P.transitions
          rcases hch : (hseq_step_info i).2.1.choose with ⟨s₁, α, s₂⟩
          rw [hch] at hspec
          rcases hspec with ⟨hmem, rfl, rfl⟩
          exact hmem
      rw [Process.models_iff]
      intro hmod
      have hsat0 := (LTLFormula.modelsWord_iff _ _).mp (hmod ss αs hrun)
      have htrace_eq : (P.toProcess hWF).labelTrace ss =
          ⟨fun k => { p | p ∈ P.labels.getD (seq k).stateIdx [] }⟩ := by
        ext k p
        rw [Process.labelTrace_apply, FinProcess.toProcess_label]
        have hlt : (seq k).stateIdx < P.labels.length := (hseq_step_info k).1
        change p ∈ P.labels[(seq k).stateIdx]'hlt ↔ p ∈ P.labels.getD (seq k).stateIdx []
        rw [List.getD_eq_getElem _ _ hlt]
      rw [htrace_eq] at hsat0
      have hev_iff := tokEval_eq_true_iff_sat
        (fun k => P.labels.getD (seq k).stateIdx [])
        (fun k => (seq k).xBits) (fun k => (seq k).uBits) (fun k => (seq k).dBits)
        hinf_empty φ 0 (fun i => (hseq_step_info i).2.2) 0
      have hev0_true := hev_iff.mpr hsat0
      have hev0_false :=
        ((checkProdStep_init_iff (P, φ) initCfg c₀ rfl).mp hinit_c₀).2.2.2.2.2.2.2.2.2
      rw [hseq0, hev0_false] at hev0_true
      exact absurd hev0_true (by decide)

end Papers.arxiv_2605_01721
