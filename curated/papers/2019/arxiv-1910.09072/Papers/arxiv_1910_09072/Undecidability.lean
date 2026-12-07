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

public import Papers.arxiv_1910_09072.MinskyNBT

import Mathlib.Tactic.Ring

/-!
# Undecidability of Unbounded Regular Model Checking (Appendix B)

This module completes the formalization of Appendix B (`sec:undec_proof`, `main.tex:1102-1245`)
of *Regular Model Checking with Regular Relations*: unbounded regular model checking for `ω-NSST`
transition relations and `ω-regular` languages is undecidable.

We construct `minskyInitNBA`, `minskyBadNBA`, and the primitive-recursive reduction `minskyRMC`,
prove `twoCounterHalts_iff_unboundedRMC`, and deduce `not_computablePred_unboundedRMC`
unconditionally under standard Lean axioms. We also provide `literalAppendixBZeroTest` and
`literalAppendixBZeroTest_swaps_branches`, witnessing that the zero-test diagram in Appendix B
(`main.tex:1201-1206`) swaps its `c > 0` (`k`) and `c = 0` (`m`) branches.

## Main definitions
- `Papers.arxiv_1910_09072.minskyInitNBA`, `minskyBadNBA`, `minskyRMC`: Appendix B reduction.
- `Papers.arxiv_1910_09072.literalAppendixBZeroTest`: literal zero-test gadget of
  `main.tex:1201-1206`.

## Main results
- `Papers.arxiv_1910_09072.twoCounterHalts_iff_unboundedRMC`:
  `M.Halts ↔ UnboundedRMCUnsafe (minskyRMC M)`.
- `Papers.arxiv_1910_09072.primrec_minskyRMC`, `not_computablePred_unboundedRMC`:
  `¬ ComputablePred UnboundedRMCUnsafe`.
- `Papers.arxiv_1910_09072.literalAppendixBZeroTest_swaps_branches`: compiling witness for the
  swapped branches in `main.tex:1201-1206`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Filter Set

public section


/-- Concrete `FinNBA 2` recognizing the singleton `{encodeCfg (0, 0, 0)} = {0 1 1 1^ω}`. -/
@[expose] def minskyInitNBA : FinNBA 2 where
  numStates := 4
  init q := decide (q.val = 0)
  accept q := decide (q.val = 3)
  trans q a q' :=
    (decide (q.val = 0) && decide (a = 0) && decide (q'.val = 1)) ||
    (decide (q.val = 1) && decide (a = 1) && decide (q'.val = 2)) ||
    (decide (q.val = 2) && decide (a = 1) && decide (q'.val = 3)) ||
    (decide (q.val = 3) && decide (a = 1) && decide (q'.val = 3))

theorem minskyInitNBA_lang : minskyInitNBA.lang = {encodeCfg (0, 0, 0)} := by
  ext w
  simp only [FinNBA.mem_lang, FinNBA.accepts_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ρ, h0, htr, _⟩
    have hρ0 : (ρ 0).val = 0 := by simpa [minskyInitNBA] using h0
    have htr_iff : ∀ k, ((ρ k).val = 0 ∧ w k = 0 ∧ (ρ (k + 1)).val = 1) ∨
        ((ρ k).val = 1 ∧ w k = 1 ∧ (ρ (k + 1)).val = 2) ∨
        ((ρ k).val = 2 ∧ w k = 1 ∧ (ρ (k + 1)).val = 3) ∨
        ((ρ k).val = 3 ∧ w k = 1 ∧ (ρ (k + 1)).val = 3) := fun k => by
      have h := htr k
      simp only [minskyInitNBA, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
    have hstep0 : w 0 = 0 ∧ (ρ 1).val = 1 := by
      rcases htr_iff 0 with ⟨_, hw, h1⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
      · exact ⟨hw, h1⟩
      all_goals omega
    have hstep1 : w 1 = 1 ∧ (ρ 2).val = 2 := by
      rcases htr_iff 1 with ⟨hs, _⟩ | ⟨_, hw, h2⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
      · omega
      · exact ⟨hw, h2⟩
      all_goals omega
    have hstep2 : w 2 = 1 ∧ (ρ 3).val = 3 := by
      rcases htr_iff 2 with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨_, hw, h3⟩ | ⟨hs, _⟩
      · omega
      · omega
      · exact ⟨hw, h3⟩
      · omega
    have hge3 : ∀ j, (ρ (3 + j)).val = 3 ∧ w (3 + j) = 1 := by
      intro j
      induction j with
      | zero =>
        rcases htr_iff 3 with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨_, hw, _⟩
        · omega
        · omega
        · omega
        · exact ⟨hstep2.2, hw⟩
      | succ j ih =>
        have hprev : (ρ (3 + j + 1)).val = 3 := by
          rcases htr_iff (3 + j) with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨_, _, h3⟩
          · omega
          · omega
          · omega
          · exact h3
        rcases htr_iff (3 + j + 1) with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨_, hw, _⟩
        · omega
        · omega
        · omega
        · exact ⟨hprev, hw⟩
    apply ωSequence.ext; intro k
    rcases k with _ | _ | _ | k'
    · rw [encodeCfg_eq_zero_of 0 0 0 0 (by omega)]; exact hstep0.1
    · rw [encodeCfg_eq_one_of 0 0 0 1 (by omega)]; exact hstep1.1
    · rw [encodeCfg_eq_one_of 0 0 0 2 (by omega)]; exact hstep2.1
    · rw [encodeCfg_eq_one_of 0 0 0 (k' + 1 + 1 + 1) (by omega),
        show k' + 1 + 1 + 1 = 3 + k' by omega]
      exact (hge3 k').2
  · rintro rfl
    let ρ : ωSequence (Fin 4) :=
      ⟨fun k => if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 2 else 3⟩
    refine ⟨ρ, by decide, fun k => ?_, ?_⟩
    · rcases k with _ | _ | _ | k'
      · decide
      · decide
      · decide
      · rw [encodeCfg_eq_one_of 0 0 0 (k' + 1 + 1 + 1) (by omega)]
        let q₁ : Fin 4 := if k' + 1 + 1 + 1 = 0 then 0 else if k' + 1 + 1 + 1 = 1 then 1
          else if k' + 1 + 1 + 1 = 2 then 2 else 3
        let q₂ : Fin 4 := if k' + 1 + 1 + 1 + 1 = 0 then 0 else if k' + 1 + 1 + 1 + 1 = 1 then 1
          else if k' + 1 + 1 + 1 + 1 = 2 then 2 else 3
        change minskyInitNBA.trans q₁ 1 q₂ = true
        simp [minskyInitNBA, q₁, q₂]
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨max N 3, le_max_left _ _, ?_⟩
      have hge : 3 ≤ max N 3 := le_max_right _ _
      change decide ((if max N 3 = 0 then (0 : Fin 4) else if max N 3 = 1 then 1
        else if max N 3 = 2 then 2 else 3).val = 3) = true
      simp [show max N 3 ≠ 0 by omega, show max N 3 ≠ 1 by omega, show max N 3 ≠ 2 by omega]

/-- Concrete `FinNBA 2` recognizing halting configurations `0^{m+1} 1 0^* 1 0^* 1^ω`. -/
@[expose] def minskyBadNBA (m : ℕ) : FinNBA 2 where
  numStates := m + 5
  init q := decide (q.val = 0)
  accept q := decide (q.val = m + 4)
  trans q a q' :=
    (decide (q.val < m + 1) && decide (a = 0) && decide (q'.val = q.val + 1)) ||
    (decide (q.val = m + 1) && decide (a = 1) && decide (q'.val = m + 2)) ||
    (decide (q.val = m + 2) && decide (a = 0) && decide (q'.val = m + 2)) ||
    (decide (q.val = m + 2) && decide (a = 1) && decide (q'.val = m + 3)) ||
    (decide (q.val = m + 3) && decide (a = 0) && decide (q'.val = m + 3)) ||
    (decide (q.val = m + 3) && decide (a = 1) && decide (q'.val = m + 4)) ||
    (decide (q.val = m + 4) && decide (a = 1) && decide (q'.val = m + 4))

theorem encodeCfg_mem_minskyBadNBA_iff (m pc c d : ℕ) :
    encodeCfg (pc, c, d) ∈ (minskyBadNBA m).lang ↔ pc = m := by
  simp only [FinNBA.mem_lang, FinNBA.accepts_iff]
  constructor
  · rintro ⟨ρ, h0, htr, _⟩
    have htr_cases : ∀ k, ((ρ k).val < m + 1 ∧ encodeCfg (pc, c, d) k = 0 ∧
          (ρ (k + 1)).val = (ρ k).val + 1) ∨
        ((ρ k).val = m + 1 ∧ encodeCfg (pc, c, d) k = 1 ∧ (ρ (k + 1)).val = m + 2) ∨
        ((ρ k).val = m + 2 ∧ encodeCfg (pc, c, d) k = 0 ∧ (ρ (k + 1)).val = m + 2) ∨
        ((ρ k).val = m + 2 ∧ encodeCfg (pc, c, d) k = 1 ∧ (ρ (k + 1)).val = m + 3) ∨
        ((ρ k).val = m + 3 ∧ encodeCfg (pc, c, d) k = 0 ∧ (ρ (k + 1)).val = m + 3) ∨
        ((ρ k).val = m + 3 ∧ encodeCfg (pc, c, d) k = 1 ∧ (ρ (k + 1)).val = m + 4) ∨
        ((ρ k).val = m + 4 ∧ encodeCfg (pc, c, d) k = 1 ∧ (ρ (k + 1)).val = m + 4) := fun k => by
      have ht := htr k
      simp only [minskyBadNBA, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases ht with ((((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
        ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩)))))
    have hpref : ∀ k ≤ min (pc + 1) (m + 1), (ρ k).val = k := by
      intro k
      induction k with
      | zero => intro _; simpa [minskyBadNBA] using h0
      | succ k ih =>
        intro hk
        have hpk : (ρ k).val = k := ih (by omega)
        rcases htr_cases k with ⟨_, _, hnext⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ |
          ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
        · omega
        all_goals omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hρ : (ρ (pc + 1)).val = pc + 1 := hpref (pc + 1) (by omega)
      have hw : encodeCfg (pc, c, d) (pc + 1) = 1 := encodeCfg_eq_one_of pc c d _ (by omega)
      rcases htr_cases (pc + 1) with ⟨_, ha, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ |
        ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
      · rw [hw] at ha; exact absurd ha (by decide)
      all_goals omega
    · have hρ : (ρ (m + 1)).val = m + 1 := hpref (m + 1) (by omega)
      have hw : encodeCfg (pc, c, d) (m + 1) = 0 := encodeCfg_eq_zero_of pc c d _ (by omega)
      rcases htr_cases (m + 1) with ⟨hs, _⟩ | ⟨_, ha, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩ |
        ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
      · omega
      · rw [hw] at ha; exact absurd ha (by decide)
      all_goals omega
  · rintro rfl
    let ρ : ωSequence (Fin (minskyBadNBA pc).numStates) :=
      ⟨fun n =>
        if h : n ≤ pc + 1 then ⟨n, by change n < pc + 5; omega⟩
        else if n ≤ pc + 2 + c then ⟨pc + 2, by change pc + 2 < pc + 5; omega⟩
        else if n ≤ pc + 3 + c + d then ⟨pc + 3, by change pc + 3 < pc + 5; omega⟩
        else ⟨pc + 4, by change pc + 4 < pc + 5; omega⟩⟩
    refine ⟨ρ, by change decide ((⟨0, _⟩ : Fin (pc + 5)).val = 0) = true; rfl, fun k => ?_, ?_⟩
    · simp only [minskyBadNBA, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have hρ_val : ∀ n, (ρ n).val =
          if n ≤ pc + 1 then n
          else if n ≤ pc + 2 + c then pc + 2
          else if n ≤ pc + 3 + c + d then pc + 3
          else pc + 4 := fun n => by
        change (if h : n ≤ pc + 1 then (⟨n, by omega⟩ : Fin (pc + 5))
          else if n ≤ pc + 2 + c then ⟨pc + 2, by omega⟩
          else if n ≤ pc + 3 + c + d then ⟨pc + 3, by omega⟩
          else ⟨pc + 4, by omega⟩).val = _
        split_ifs <;> rfl
      have hk := hρ_val k
      have hk1 := hρ_val (k + 1)
      let P (a b : ℕ) : Prop :=
        ((((((a < pc + 1 ∧ encodeCfg (pc, c, d) k = 0) ∧ b = a + 1 ∨
          (a = pc + 1 ∧ encodeCfg (pc, c, d) k = 1) ∧ b = pc + 2) ∨
          (a = pc + 2 ∧ encodeCfg (pc, c, d) k = 0) ∧ b = pc + 2) ∨
          (a = pc + 2 ∧ encodeCfg (pc, c, d) k = 1) ∧ b = pc + 3) ∨
          (a = pc + 3 ∧ encodeCfg (pc, c, d) k = 0) ∧ b = pc + 3) ∨
          (a = pc + 3 ∧ encodeCfg (pc, c, d) k = 1) ∧ b = pc + 4) ∨
          (a = pc + 4 ∧ encodeCfg (pc, c, d) k = 1) ∧ b = pc + 4
      suffices hP : P (if k ≤ pc + 1 then k else if k ≤ pc + 2 + c then pc + 2
          else if k ≤ pc + 3 + c + d then pc + 3 else pc + 4)
        (if k + 1 ≤ pc + 1 then k + 1 else if k + 1 ≤ pc + 2 + c then pc + 2
          else if k + 1 ≤ pc + 3 + c + d then pc + 3 else pc + 4) by
        rw [← hk, ← hk1] at hP; exact hP
      dsimp only [P]
      by_cases h1 : k < pc + 1
      · rw [encodeCfg_eq_zero_of pc c d k (by omega)]
        left; left; left; left; left; left
        split_ifs <;> exact ⟨⟨by omega, rfl⟩, by omega⟩
      · by_cases h2 : k = pc + 1
        · subst h2
          rw [encodeCfg_eq_one_of pc c d _ (by omega)]
          left; left; left; left; left; right
          split_ifs <;> exact ⟨⟨by omega, rfl⟩, by omega⟩
        · by_cases h3 : k < pc + 2 + c
          · rw [encodeCfg_eq_zero_of pc c d k (by omega)]
            left; left; left; left; right
            split_ifs <;> exact ⟨⟨by omega, rfl⟩, by omega⟩
          · by_cases h4 : k = pc + 2 + c
            · subst h4
              rw [encodeCfg_eq_one_of pc c d _ (by omega)]
              left; left; left; right
              split_ifs <;> exact ⟨⟨by omega, rfl⟩, by omega⟩
            · by_cases h5 : k < pc + 3 + c + d
              · rw [encodeCfg_eq_zero_of pc c d k (by omega)]
                left; left; right
                split_ifs <;> exact ⟨⟨by omega, rfl⟩, by omega⟩
              · by_cases h6 : k = pc + 3 + c + d
                · subst h6
                  rw [encodeCfg_eq_one_of pc c d _ (by omega)]
                  left; right
                  split_ifs <;> exact ⟨⟨by omega, rfl⟩, by omega⟩
                · rw [encodeCfg_eq_one_of pc c d k (by omega)]
                  right
                  split_ifs <;> exact ⟨⟨by omega, rfl⟩, by omega⟩
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨max N (pc + 4 + c + d), le_max_left _ _, ?_⟩
      have hge : pc + 4 + c + d ≤ max N (pc + 4 + c + d) := le_max_right _ _
      change decide ((if h : max N (pc + 4 + c + d) ≤ pc + 1 then (⟨_, _⟩ : Fin (pc + 5))
        else if max N (pc + 4 + c + d) ≤ pc + 2 + c then ⟨pc + 2, by omega⟩
        else if max N (pc + 4 + c + d) ≤ pc + 3 + c + d then ⟨pc + 3, by omega⟩
        else ⟨pc + 4, by omega⟩).val = pc + 4) = true
      simp [show ¬ (max N (pc + 4 + c + d) ≤ pc + 1) by omega,
        show ¬ (max N (pc + 4 + c + d) ≤ pc + 2 + c) by omega,
        show ¬ (max N (pc + 4 + c + d) ≤ pc + 3 + c + d) by omega]

/-- Reduction from a two-counter machine `M` to an unbounded RMC instance (Appendix B). -/
@[expose] def minskyRMC (M : TwoCounterMachine) : UnboundedRMCInstance where
  initNBA := minskyInitNBA
  badNBA := minskyBadNBA M.haltPC
  transNBT := minskyNBT M

/-- Exact equivalence between two-counter machine halting and unbounded RMC unsafety
(Appendix B, `main.tex:1243-1244`). -/
theorem twoCounterHalts_iff_unboundedRMC (M : TwoCounterMachine) :
    M.Halts ↔ UnboundedRMCUnsafe (minskyRMC M) := by
  have hinit : ∀ w, w ∈ minskyInitNBA.lang ↔ w = encodeCfg (0, 0, 0) := fun w => by
    rw [minskyInitNBA_lang]; rfl
  constructor
  · rintro ⟨c, d, hr⟩
    obtain ⟨n, hn⟩ := (reaches_iff_exists_stepN M.step _ _).mp hr
    refine ⟨encodeCfg (M.haltPC, c, d),
      ⟨encodeCfg (0, 0, 0), (hinit _).mpr rfl,
        mem_relStar.mpr ⟨n, (minskyNBT_relPow_encodeCfg M n _ _).mpr
          ⟨(M.haltPC, c, d), hn, rfl⟩⟩⟩,
      (encodeCfg_mem_minskyBadNBA_iff _ _ _ _).mpr rfl⟩
  · rintro ⟨v, ⟨u, hu, hstar⟩, hbad⟩
    have hu' : u = encodeCfg (0, 0, 0) := (hinit u).mp hu
    subst hu'
    obtain ⟨n, hpow⟩ := mem_relStar.mp hstar
    obtain ⟨⟨pc, c, d⟩, hstep, rfl⟩ := (minskyNBT_relPow_encodeCfg M n _ _).mp hpow
    have hpc : pc = M.haltPC := (encodeCfg_mem_minskyBadNBA_iff _ _ _ _).mp hbad
    subst hpc
    exact ⟨c, d, (reaches_iff_exists_stepN M.step _ _).mpr ⟨n, hstep⟩⟩

/-! ### Primrec Proof for `minskyRMC` and Undecidability Theorem -/

private def badCellBool (m q a q' : ℕ) : Bool :=
  (decide (q < m + 1) && decide (a = 0) && decide (q' = q + 1)) ||
  (decide (q = m + 1) && decide (a = 1) && decide (q' = m + 2)) ||
  (decide (q = m + 2) && decide (a = 0) && decide (q' = m + 2)) ||
  (decide (q = m + 2) && decide (a = 1) && decide (q' = m + 3)) ||
  (decide (q = m + 3) && decide (a = 0) && decide (q' = m + 3)) ||
  (decide (q = m + 3) && decide (a = 1) && decide (q' = m + 4)) ||
  (decide (q = m + 4) && decide (a = 1) && decide (q' = m + 4))

private theorem primrec_badCellBool :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => badCellBool p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hlt := PrimrecRel.decide Primrec.nat_lt
  have heq := PrimrecRel.decide (Primrec.eq (α := ℕ))
  have pm : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pq : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pa : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have pq' : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) := Primrec.snd
  have padd (k : ℕ) := Primrec.nat_add.comp pm (Primrec.const k)
  have ha0 := heq.comp pa (Primrec.const 0)
  have ha1 := heq.comp pa (Primrec.const 1)
  have c1 := Primrec.and.comp (Primrec.and.comp (hlt.comp pq (padd 1)) ha0)
    (heq.comp pq' (Primrec.succ.comp pq))
  have c2 := Primrec.and.comp (Primrec.and.comp (heq.comp pq (padd 1)) ha1) (heq.comp pq' (padd 2))
  have c3 := Primrec.and.comp (Primrec.and.comp (heq.comp pq (padd 2)) ha0) (heq.comp pq' (padd 2))
  have c4 := Primrec.and.comp (Primrec.and.comp (heq.comp pq (padd 2)) ha1) (heq.comp pq' (padd 3))
  have c5 := Primrec.and.comp (Primrec.and.comp (heq.comp pq (padd 3)) ha0) (heq.comp pq' (padd 3))
  have c6 := Primrec.and.comp (Primrec.and.comp (heq.comp pq (padd 3)) ha1) (heq.comp pq' (padd 4))
  have c7 := Primrec.and.comp (Primrec.and.comp (heq.comp pq (padd 4)) ha1) (heq.comp pq' (padd 4))
  exact Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (Primrec.or.comp (Primrec.or.comp c1 c2) c3) c4) c5) c6) c7

private theorem primrec_minskyBadNBA : Primrec minskyBadNBA := by
  have hn : Primrec (fun m : ℕ => m + 5) := Primrec.nat_add.comp Primrec.id (Primrec.const 5)
  have heq := PrimrecRel.decide (Primrec.eq (α := ℕ))
  have hinit : Primrec (fun m : ℕ => (List.range (m + 5)).map (fun q => decide (q = 0))) :=
    Primrec.list_map (Primrec.list_range.comp hn) (heq.comp Primrec.snd (Primrec.const 0))
  have hacc : Primrec (fun m : ℕ => (List.range (m + 5)).map (fun q => decide (q = m + 4))) :=
    Primrec.list_map (Primrec.list_range.comp hn)
      (heq.comp Primrec.snd (Primrec.nat_add.comp Primrec.fst (Primrec.const 4)))
  have htr2 : Primrec₂ (fun (p : ℕ × ℕ) (a : ℕ) =>
      (List.range (p.1 + 5)).map fun q' => badCellBool p.1 p.2 a q') :=
    Primrec.list_map (Primrec.list_range.comp (hn.comp (Primrec.fst.comp Primrec.fst)))
      primrec_badCellBool
  have htr1 : Primrec₂ (fun (m : ℕ) (q : ℕ) =>
      (List.range 2).flatMap fun a =>
        (List.range (m + 5)).map fun q' => badCellBool m q a q') :=
    Primrec.list_flatMap (Primrec.const (List.range 2)) htr2
  have htr := Primrec.list_flatMap (Primrec.list_range.comp hn) htr1
  have hraw : Primrec (fun m => toRawNBA2 (minskyBadNBA m)) := by
    refine (hn.pair (hinit.pair (hacc.pair htr))).of_eq fun m => ?_
    have hmap_eq : ∀ n (f : ℕ → Bool), (List.finRange n).map (fun x => f x.val) =
        (List.range n).map f := fun n f => by
      have h : (List.finRange n).map Fin.val = List.range n :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      rw [← h, List.map_map]; rfl
    have hflat_eq : ∀ {α : Type} (n : ℕ) (f : ℕ → List α),
        (List.finRange n).flatMap (fun x => f x.val) = (List.range n).flatMap f := fun n f => by
      have h : (List.finRange n).map Fin.val = List.range n :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      rw [← h, List.flatMap_map]
    simp only [toRawNBA2_eq_tuple, minskyBadNBA, Prod.mk.injEq, true_and]
    refine ⟨(hmap_eq _ _).symm, (hmap_eq _ _).symm, ?_⟩
    have ha_eq : ∀ (a : Fin 2), (a = 0 ↔ a.val = 0) ∧ (a = 1 ↔ a.val = 1) := by
      intro a; fin_cases a <;> decide
    have hcell : ∀ (q : Fin (m + 5)) (a : Fin 2) (q' : Fin (m + 5)),
        ((decide (q.val < m + 1) && decide (a = 0) && decide (q'.val = q.val + 1)) ||
         (decide (q.val = m + 1) && decide (a = 1) && decide (q'.val = m + 2)) ||
         (decide (q.val = m + 2) && decide (a = 0) && decide (q'.val = m + 2)) ||
         (decide (q.val = m + 2) && decide (a = 1) && decide (q'.val = m + 3)) ||
         (decide (q.val = m + 3) && decide (a = 0) && decide (q'.val = m + 3)) ||
         (decide (q.val = m + 3) && decide (a = 1) && decide (q'.val = m + 4)) ||
         (decide (q.val = m + 4) && decide (a = 1) && decide (q'.val = m + 4))) =
        badCellBool m q.val a.val q'.val := by
      intro q a q'; simp only [badCellBool, (ha_eq a).1, (ha_eq a).2]
    have hrew : ((List.finRange (m + 5)).flatMap fun q =>
        (List.finRange 2).flatMap fun a =>
          (List.finRange (m + 5)).map fun q' => badCellBool m q.val a.val q'.val) =
        (List.range (m + 5)).flatMap fun q =>
          (List.range 2).flatMap fun a =>
            (List.range (m + 5)).map fun q' => badCellBool m q a q' := by
      rw [← hflat_eq (m + 5) (fun q => (List.range 2).flatMap fun a =>
        (List.range (m + 5)).map fun q' => badCellBool m q a q')]
      apply List.flatMap_congr; intro q _
      rw [← hflat_eq 2 (fun a => (List.range (m + 5)).map fun q' => badCellBool m q.val a q')]
      apply List.flatMap_congr; intro a _
      exact hmap_eq (m + 5) (fun q' => badCellBool m q.val a.val q')
    rw [← hrew]
    apply List.flatMap_congr; intro q _
    apply List.flatMap_congr; intro a _
    apply List.map_congr_left; intro q' _
    exact (hcell q a q').symm
  let _ : DecidablePred isValidRawNBA2 := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  let _ : Primcodable { r : RawNBA2 // isValidRawNBA2 r } :=
    Primcodable.subtype primrecPred_isValidRawNBA2
  have hsub : Primrec (fun m => finNBA2Equiv (minskyBadNBA m)) :=
    Primrec.subtype_mk hraw
  exact ((Primrec.of_equiv_symm (e := finNBA2Equiv)).comp hsub).of_eq fun m => by simp

private def rawHdr (k : ℕ) : List RawTok2 :=
  List.replicate (k + 1) (Sum.inr false) ++ [Sum.inr true]

private def rawEmit (w : List RawTok2) : List (List RawTok2) :=
  [Sum.inl 0 :: w, []]

private def rawId : List (List RawTok2) := [[Sum.inl 0], []]
private def rawBuf (b : Bool) : List (List RawTok2) := [[Sum.inl 0], [Sum.inl 1, Sum.inr b]]

private def rawFlush (k : ℕ) (b : Bool) : List (List RawTok2) :=
  [Sum.inl 0 :: rawHdr k ++ [Sum.inl 1, Sum.inr b], []]

private def rawIncBranch (m i : ℕ) (x : Bool × ℕ) : List RawTrans2 :=
  if x.1 = false then [(i + 1, true, rawEmit (rawHdr x.2 ++ [Sum.inr false]), 3 * m + 1)]
  else [(i + 1, true, rawEmit (rawHdr x.2), m + 1 + 2 * i),
        (m + 1 + 2 * i, false, rawEmit [Sum.inr false], m + 1 + 2 * i),
        (m + 1 + 2 * i, true, rawEmit [Sum.inr true, Sum.inr false], 3 * m + 1)]

private def rawDecBranch (m i : ℕ) (x : Bool × ℕ) : List RawTrans2 :=
  if x.1 = false then
    [(i + 1, true, rawEmit (rawHdr x.2), m + 1 + 2 * i),
     (m + 1 + 2 * i, false, rawId, 3 * m + 1)]
  else
    [(i + 1, true, rawEmit (rawHdr x.2), m + 1 + 2 * i),
     (m + 1 + 2 * i, false, rawEmit [Sum.inr false], m + 1 + 2 * i),
     (m + 1 + 2 * i, true, rawEmit [Sum.inr true], m + 1 + 2 * i + 1),
     (m + 1 + 2 * i + 1, false, rawId, 3 * m + 1)]

private def rawZTBranch (m i : ℕ) (x : Bool × ℕ × ℕ) : List RawTrans2 :=
  if x.1 = false then
    [(i + 1, true, rawId, m + 1 + 2 * i),
     (m + 1 + 2 * i, false, rawEmit (rawHdr x.2.1 ++ [Sum.inr false]), 3 * m + 1),
     (m + 1 + 2 * i, true, rawEmit (rawHdr x.2.2 ++ [Sum.inr true]), 3 * m + 1)]
  else
    [(i + 1, true, rawId, m + 1 + 2 * i),
     (m + 1 + 2 * i, false, rawBuf false, m + 1 + 2 * i),
     (m + 1 + 2 * i, true, rawBuf true, m + 1 + 2 * i + 1),
     (m + 1 + 2 * i + 1, false, rawFlush x.2.1 false, 3 * m + 1),
     (m + 1 + 2 * i + 1, true, rawFlush x.2.2 true, 3 * m + 1)]

private def rawInstrTrans (m i : ℕ) (ins : TwoCounterInstr) : List RawTrans2 :=
  match ins with
  | .inc r k => rawIncBranch m i (counterIdEquivBool r, k)
  | .dec r k => rawDecBranch m i (counterIdEquivBool r, k)
  | .zeroTest r k l => rawZTBranch m i (counterIdEquivBool r, k, l)

private theorem primrec_rawInstrTrans :
    Primrec (fun p : (ℕ × ℕ) × TwoCounterInstr => rawInstrTrans p.1.1 p.1.2 p.2) := by
  have hrawHdr : Primrec rawHdr :=
    Primrec.list_append.comp
      (primrec_list_replicate Primrec.succ (Primrec.const (Sum.inr false)))
      (Primrec.const [Sum.inr true])
  have hrawEmit : Primrec rawEmit :=
    Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const (Sum.inl 0)) Primrec.id)
      (Primrec.const [[]])
  have hrawFlush : Primrec₂ rawFlush := by
    have h1 : Primrec (fun p : ℕ × Bool => rawHdr p.1 ++ [Sum.inl 1, Sum.inr p.2]) :=
      Primrec.list_append.comp (hrawHdr.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.const (Sum.inl 1))
          (Primrec.list_cons.comp (Primrec.sumInr.comp Primrec.snd) (Primrec.const [])))
    exact Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const (Sum.inl 0)) h1)
      (Primrec.const [[]])
  have hmkTr {α : Type} [Primcodable α] {fs ft : α → ℕ} {fb : α → Bool}
      {fu : α → List (List RawTok2)} (hfs : Primrec fs) (hfb : Primrec fb)
      (hfu : Primrec fu) (hft : Primrec ft) :
      Primrec (fun a => (fs a, fb a, fu a, ft a)) :=
    hfs.pair (hfb.pair (hfu.pair hft))
  have hInc : Primrec₂ (fun (mi : ℕ × ℕ) (x : Bool × ℕ) => rawIncBranch mi.1 mi.2 x) := by
    have pm : Primrec (fun u : (ℕ × ℕ) × (Bool × ℕ) => u.1.1) := Primrec.fst.comp Primrec.fst
    have pi : Primrec (fun u : (ℕ × ℕ) × (Bool × ℕ) => u.1.2) := Primrec.snd.comp Primrec.fst
    have pk : Primrec (fun u : (ℕ × ℕ) × (Bool × ℕ) => u.2.2) := Primrec.snd.comp Primrec.snd
    have pst := Primrec.succ.comp pi
    have psubA := Primrec.nat_add.comp (Primrec.succ.comp pm)
      (Primrec.nat_mul.comp (Primrec.const 2) pi)
    have pcopy := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) pm)
    have hcond : PrimrecPred (fun u : (ℕ × ℕ) × (Bool × ℕ) => u.2.1 = false) :=
      Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const false)
    have ht := Primrec.list_cons.comp
      (hmkTr pst (Primrec.const true)
        (hrawEmit.comp (Primrec.list_append.comp (hrawHdr.comp pk)
          (Primrec.const [Sum.inr false]))) pcopy) (Primrec.const [])
    have hf := Primrec.list_cons.comp
      (hmkTr pst (Primrec.const true) (hrawEmit.comp (hrawHdr.comp pk)) psubA)
      (Primrec.list_cons.comp
        (hmkTr psubA (Primrec.const false) (Primrec.const (rawEmit [Sum.inr false])) psubA)
        (Primrec.list_cons.comp
          (hmkTr psubA (Primrec.const true)
            (Primrec.const (rawEmit [Sum.inr true, Sum.inr false])) pcopy) (Primrec.const [])))
    exact Primrec.ite hcond ht hf
  have hDec : Primrec₂ (fun (mi : ℕ × ℕ) (x : Bool × ℕ) => rawDecBranch mi.1 mi.2 x) := by
    have pm : Primrec (fun u : (ℕ × ℕ) × (Bool × ℕ) => u.1.1) := Primrec.fst.comp Primrec.fst
    have pi : Primrec (fun u : (ℕ × ℕ) × (Bool × ℕ) => u.1.2) := Primrec.snd.comp Primrec.fst
    have pk : Primrec (fun u : (ℕ × ℕ) × (Bool × ℕ) => u.2.2) := Primrec.snd.comp Primrec.snd
    have pst := Primrec.succ.comp pi
    have psubA := Primrec.nat_add.comp (Primrec.succ.comp pm)
      (Primrec.nat_mul.comp (Primrec.const 2) pi)
    have psubB := Primrec.succ.comp psubA
    have pcopy := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) pm)
    have hcond : PrimrecPred (fun u : (ℕ × ℕ) × (Bool × ℕ) => u.2.1 = false) :=
      Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const false)
    have ht := Primrec.list_cons.comp
      (hmkTr pst (Primrec.const true) (hrawEmit.comp (hrawHdr.comp pk)) psubA)
      (Primrec.list_cons.comp (hmkTr psubA (Primrec.const false) (Primrec.const rawId) pcopy)
        (Primrec.const []))
    have hf := Primrec.list_cons.comp
      (hmkTr pst (Primrec.const true) (hrawEmit.comp (hrawHdr.comp pk)) psubA)
      (Primrec.list_cons.comp
        (hmkTr psubA (Primrec.const false) (Primrec.const (rawEmit [Sum.inr false])) psubA)
        (Primrec.list_cons.comp
          (hmkTr psubA (Primrec.const true) (Primrec.const (rawEmit [Sum.inr true])) psubB)
          (Primrec.list_cons.comp (hmkTr psubB (Primrec.const false) (Primrec.const rawId) pcopy)
            (Primrec.const []))))
    exact Primrec.ite hcond ht hf
  have hZT : Primrec₂ (fun (mi : ℕ × ℕ) (x : Bool × ℕ × ℕ) => rawZTBranch mi.1 mi.2 x) := by
    have pm : Primrec (fun u : (ℕ × ℕ) × (Bool × ℕ × ℕ) => u.1.1) := Primrec.fst.comp Primrec.fst
    have pi : Primrec (fun u : (ℕ × ℕ) × (Bool × ℕ × ℕ) => u.1.2) := Primrec.snd.comp Primrec.fst
    have pk : Primrec (fun u : (ℕ × ℕ) × (Bool × ℕ × ℕ) => u.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have pl : Primrec (fun u : (ℕ × ℕ) × (Bool × ℕ × ℕ) => u.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have pst := Primrec.succ.comp pi
    have psubA := Primrec.nat_add.comp (Primrec.succ.comp pm)
      (Primrec.nat_mul.comp (Primrec.const 2) pi)
    have psubB := Primrec.succ.comp psubA
    have pcopy := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) pm)
    have hcond : PrimrecPred (fun u : (ℕ × ℕ) × (Bool × ℕ × ℕ) => u.2.1 = false) :=
      Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const false)
    have ht := Primrec.list_cons.comp
      (hmkTr pst (Primrec.const true) (Primrec.const rawId) psubA)
      (Primrec.list_cons.comp
        (hmkTr psubA (Primrec.const false)
          (hrawEmit.comp (Primrec.list_append.comp (hrawHdr.comp pk)
            (Primrec.const [Sum.inr false]))) pcopy)
        (Primrec.list_cons.comp
          (hmkTr psubA (Primrec.const true)
            (hrawEmit.comp (Primrec.list_append.comp (hrawHdr.comp pl)
              (Primrec.const [Sum.inr true]))) pcopy) (Primrec.const [])))
    have hf := Primrec.list_cons.comp
      (hmkTr pst (Primrec.const true) (Primrec.const rawId) psubA)
      (Primrec.list_cons.comp
        (hmkTr psubA (Primrec.const false) (Primrec.const (rawBuf false)) psubA)
        (Primrec.list_cons.comp
          (hmkTr psubA (Primrec.const true) (Primrec.const (rawBuf true)) psubB)
          (Primrec.list_cons.comp
            (hmkTr psubB (Primrec.const false) (hrawFlush.comp pk (Primrec.const false)) pcopy)
            (Primrec.list_cons.comp
              (hmkTr psubB (Primrec.const true) (hrawFlush.comp pl (Primrec.const true)) pcopy)
              (Primrec.const [])))))
    exact Primrec.ite hcond ht hf
  let R2 := (Bool × ℕ) ⊕ (Bool × ℕ × ℕ)
  let R1 := (Bool × ℕ) ⊕ R2
  have hDec' : Primrec₂ (fun (q : (ℕ × ℕ) × R2) (x : Bool × ℕ) => rawDecBranch q.1.1 q.1.2 x) :=
    hDec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hZT' : Primrec₂ (fun (q : (ℕ × ℕ) × R2) (x : Bool × ℕ × ℕ) => rawZTBranch q.1.1 q.1.2 x) :=
    hZT.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hright : Primrec₂ (fun (mi : ℕ × ℕ) (y : R2) =>
      Sum.casesOn (motive := fun _ => List RawTrans2) y
        (rawDecBranch mi.1 mi.2) (rawZTBranch mi.1 mi.2)) :=
    Primrec.sumCasesOn (f := fun q : (ℕ × ℕ) × R2 => q.2) Primrec.snd hDec' hZT'
  have hInc' : Primrec₂ (fun (q : (ℕ × ℕ) × R1) (x : Bool × ℕ) => rawIncBranch q.1.1 q.1.2 x) :=
    hInc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hright' : Primrec₂ (fun (q : (ℕ × ℕ) × R1) (y : R2) =>
      Sum.casesOn (motive := fun _ => List RawTrans2) y
        (rawDecBranch q.1.1 q.1.2) (rawZTBranch q.1.1 q.1.2)) :=
    hright.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hrawAll := Primrec.sumCasesOn (f := fun q : (ℕ × ℕ) × R1 => q.2) Primrec.snd hInc' hright'
  have hcomp := hrawAll.comp
    ((Primrec.fst (α := ℕ × ℕ) (β := TwoCounterInstr)).pair
      ((Primrec.of_equiv (e := twoCounterInstrEquiv)).comp Primrec.snd))
  exact hcomp.of_eq fun p => by
    rcases p with ⟨⟨m, i⟩, ins⟩
    cases ins <;> rfl

private theorem primrec_minskyNBT : Primrec minskyNBT := by
  have hmkTr {α : Type} [Primcodable α] {fs ft : α → ℕ} {fb : α → Bool}
      {fu : α → List (List RawTok2)} (hfs : Primrec fs) (hfb : Primrec fb)
      (hfu : Primrec fu) (hft : Primrec ft) :
      Primrec (fun a => (fs a, fb a, fu a, ft a)) :=
    hfs.pair (hfb.pair (hfu.pair hft))
  have hbody : Primrec (fun M : TwoCounterMachine => M.body) :=
    Primrec.of_equiv (e := twoCounterMachineEquiv)
  have hm : Primrec (fun M : TwoCounterMachine => M.body.length) := Primrec.list_length.comp hbody
  have hns : Primrec (fun M : TwoCounterMachine => 3 * M.body.length + 2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hm) (Primrec.const 2)
  have hcopySt : Primrec (fun M : TwoCounterMachine => 3 * M.body.length + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) hm)
  have hpref : Primrec (fun M : TwoCounterMachine =>
      (List.range M.body.length).map fun i => (i, false, rawId, i + 1)) :=
    Primrec.list_map (Primrec.list_range.comp hm)
      (hmkTr (α := TwoCounterMachine × ℕ) Primrec.snd (Primrec.const false)
        (Primrec.const rawId) (Primrec.succ.comp Primrec.snd))
  have hbodyTr : Primrec (fun M : TwoCounterMachine =>
      (List.range M.body.length).flatMap fun i =>
        match M.body[i]? with
        | some ins => rawInstrTrans M.body.length i ins
        | none => []) := by
    have hget : Primrec (fun p : TwoCounterMachine × ℕ => p.1.body[p.2]?) :=
      Primrec.list_getElem?.comp (hbody.comp Primrec.fst) Primrec.snd
    have hbranch : Primrec₂ (fun (p : TwoCounterMachine × ℕ) (ins : TwoCounterInstr) =>
        rawInstrTrans p.1.body.length p.2 ins) :=
      primrec_rawInstrTrans.comp (((hm.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
    have hfn : Primrec₂ (fun (M : TwoCounterMachine) (i : ℕ) =>
        match M.body[i]? with | some ins => rawInstrTrans M.body.length i ins | none => []) :=
      (Primrec.option_casesOn hget (Primrec.const []) hbranch).of_eq fun p => by
        dsimp only
        cases h : p.1.body[p.2]? with
        | none => rfl
        | some ins => rfl
    exact Primrec.list_flatMap (Primrec.list_range.comp hm) hfn
  have hcopyTr : Primrec (fun M : TwoCounterMachine =>
      [(3 * M.body.length + 1, false, rawEmit [Sum.inr false], 3 * M.body.length + 1),
       (3 * M.body.length + 1, true, rawEmit [Sum.inr true], 3 * M.body.length + 1)]) :=
    Primrec.list_cons.comp
      (hmkTr hcopySt (Primrec.const false) (Primrec.const (rawEmit [Sum.inr false])) hcopySt)
      (Primrec.list_cons.comp
        (hmkTr hcopySt (Primrec.const true) (Primrec.const (rawEmit [Sum.inr true])) hcopySt)
        (Primrec.const []))
  have hallTr := Primrec.list_append.comp (Primrec.list_append.comp hpref hbodyTr) hcopyTr
  have hraw : Primrec (fun M : TwoCounterMachine => toRawNBT2 (minskyNBT M)) := by
    refine (hns.pair ((Primrec.const 2).pair ((Primrec.const 0).pair
      ((Primrec.const [0]).pair ((Primrec.list_cons.comp hcopySt (Primrec.const [])).pair
        hallTr))))).of_eq fun M => ?_
    rw [toRawNBT2_eq_tuple, minskyNBT_init_map_val, minskyNBT_accept_map_val, minskyNBT_trans_eq]
    simp only [minskyNBT_numStates, minskyNBT_numVars, minskyNBT_outVar_val, Prod.mk.injEq,
      List.map_cons, List.map_nil, true_and, List.map_append, List.map_map, List.map_flatMap]
    have hmap_hdr : ∀ k, (cfgHdr k).map (Sum.inr ∘ fin2ToBool) = rawHdr k := fun k => by
      simp [cfgHdr_eq_append, rawHdr, fin2ToBool_zero, fin2ToBool_one]
    have hmap_emit : ∀ w : List (Fin 2),
        (List.finRange 2).map (fun y => (uEmit2 w y).map (Sum.map Fin.val fin2ToBool)) =
          rawEmit (w.map (Sum.inr ∘ fin2ToBool)) := fun w => by
      simp [List.finRange_succ, uEmit2_zero, uEmit2_one, rawEmit, List.map_map]
    have hmap_id : (List.finRange 2).map (fun y => (uId2 y).map (Sum.map Fin.val fin2ToBool)) =
        rawId := by decide
    have hmap_buf : ∀ c : Fin 2,
        (List.finRange 2).map (fun y => (uBuf2 c y).map (Sum.map Fin.val fin2ToBool)) =
          rawBuf (fin2ToBool c) := fun c => by fin_cases c <;> decide
    have hmap_flush : ∀ k (c : Fin 2),
        (List.finRange 2).map (fun y => (uFlush2 (cfgHdr k) c y).map (Sum.map Fin.val fin2ToBool)) =
          rawFlush k (fin2ToBool c) := fun k c => by
      have hcomp : (Sum.map (Fin.val (n := 2)) fin2ToBool ∘ Sum.inr : Fin 2 → RawTok2) =
          Sum.inr ∘ fin2ToBool := rfl
      fin_cases c <;> simp [List.finRange_succ, uFlush2_zero, uFlush2_one, rawFlush, List.map_map,
        hcomp, hmap_hdr, fin2ToBool_zero, fin2ToBool_one]
    have hfinRange : (List.finRange M.body.length).map Fin.val = List.range M.body.length :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · rw [← hfinRange, List.map_map]
      apply List.map_congr_left; intro i _
      simp [toRawTrans2_mk, fin2ToBool_zero, hmap_id]
    · rw [← hfinRange, List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      rw [List.getElem?_eq_getElem i.isLt]
      cases h : M.body[i.val] with
      | inc r k =>
        cases r <;> simp [minskyInstrTrans_inc_c₁, minskyInstrTrans_inc_c₂, rawInstrTrans,
          rawIncBranch, counterIdEquivBool_c₁, counterIdEquivBool_c₂, toRawTrans2_mk,
          fin2ToBool_zero, fin2ToBool_one, hmap_emit, hmap_hdr]
      | dec r k =>
        cases r <;> simp [minskyInstrTrans_dec_c₁, minskyInstrTrans_dec_c₂, rawInstrTrans,
          rawDecBranch, counterIdEquivBool_c₁, counterIdEquivBool_c₂, toRawTrans2_mk,
          fin2ToBool_zero, fin2ToBool_one, hmap_emit, hmap_id, hmap_hdr]
      | zeroTest r k l =>
        cases r <;> simp [minskyInstrTrans_zeroTest_c₁, minskyInstrTrans_zeroTest_c₂,
          rawInstrTrans, rawZTBranch, counterIdEquivBool_c₁, counterIdEquivBool_c₂,
          toRawTrans2_mk, fin2ToBool_zero, fin2ToBool_one, hmap_emit, hmap_id, hmap_buf,
          hmap_flush, hmap_hdr]
    · simp [toRawTrans2_mk, fin2ToBool_zero, fin2ToBool_one, hmap_emit]
  let _ : DecidablePred isValidRawNBT2 := fun _ => inferInstanceAs (Decidable (_ = true))
  let _ : Primcodable { r : RawNBT2 // isValidRawNBT2 r } :=
    Primcodable.subtype primrecPred_isValidRawNBT2
  have hsub : Primrec (fun M => finNBT2Equiv (minskyNBT M)) :=
    Primrec.subtype_mk hraw
  exact ((Primrec.of_equiv_symm (e := finNBT2Equiv)).comp hsub).of_eq fun M => by simp

/-- The Appendix B reduction `minskyRMC` is primitive recursive (hence computable). -/
theorem primrec_minskyRMC : Primrec minskyRMC := by
  have hbad : Primrec (fun M : TwoCounterMachine => minskyBadNBA M.haltPC) :=
    primrec_minskyBadNBA.comp
      (Primrec.list_length.comp (Primrec.of_equiv (e := twoCounterMachineEquiv)))
  have hpair := (Primrec.const minskyInitNBA).pair (hbad.pair primrec_minskyNBT)
  exact (Primrec.of_equiv_symm (e := rmcInstanceEquiv)).comp hpair

/-- **Appendix B (`sec:undec_proof`, `main.tex:1102-1244`)**: Unbounded regular model checking
for `ω-NSST` transition relations is undecidable (`¬ ComputablePred UnboundedRMCUnsafe`). -/
theorem not_computablePred_unboundedRMC :
    ¬ ComputablePred UnboundedRMCUnsafe := by
  intro hcomp
  rcases hcomp with ⟨inst, hc⟩
  have hhalts : ComputablePred TwoCounterMachine.Halts := by
    have hdec : DecidablePred TwoCounterMachine.Halts :=
      fun M => decidable_of_iff (UnboundedRMCUnsafe (minskyRMC M))
        (twoCounterHalts_iff_unboundedRMC M).symm
    refine ⟨hdec, (hc.comp primrec_minskyRMC.to_comp).of_eq fun M => ?_⟩
    simp only [decide_eq_decide]
    exact (twoCounterHalts_iff_unboundedRMC M).symm
  exact not_computablePred_twoCounterHalts hhalts

/-! ### Formalization Note Witness: Swapped Zero-Test Branches in `main.tex:1201-1206` -/

/-- Literal zero-test sub-transducer drawn in Appendix B (`main.tex:1201-1206`), reading the
suffix `0^c 1 0^d 1^ω` after the first `1`:
* on `1` (`c = 0`), moves from state `0` to state `1` and prepends `0^{k+1} 1`;
* on `0` (`c > 0`), moves from state `0` to state `2` and prepends `0^{m+1} 1`. -/
@[expose] def literalAppendixBZeroTest (k m : ℕ) : FinNBT 2 2 where
  numStates := 3
  numVars := 2
  outVar := 0
  init := [0]
  accept := [1, 2]
  trans :=
    [(0, 1, uEmit2 (cfgHdr k ++ [1]), 1),
     (0, 0, uEmit2 (cfgHdr m ++ [0]), 2),
     (1, 0, uEmit2 [0], 1), (1, 1, uEmit2 [1], 1),
     (2, 0, uEmit2 [0], 2), (2, 1, uEmit2 [1], 2)]
  copyless := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact isCopyless_uEmit2 _
  appendOnly := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact isAppendOnly_uEmit2 _

/-- Witness documenting that the TikZ zero-test gadget in Appendix B (`main.tex:1201-1206`)
swaps its `c > 0` (`k`) and `c = 0` (`m`) branches relative to `if (c > 0) then goto ℓ_k else
goto ℓ_m` (`main.tex:1191-1192`):
* on `c = 1, d = 0` (`0 1 1^ω`), it outputs `encodeCfg (m, 1, 0)` (not `encodeCfg (k, 1, 0)`);
* on `c = 0, d = 0` (`1 1^ω`), it outputs `encodeCfg (k, 0, 0)` (not `encodeCfg (m, 0, 0)`). -/
theorem literalAppendixBZeroTest_swaps_branches (k m : ℕ) (hne : k ≠ m) :
    let wPos : ωSequence (Fin 2) := ⟨fun n => if n = 0 then 0 else 1⟩
    let wZero : ωSequence (Fin 2) := ⟨fun _ => 1⟩
    (wPos, encodeCfg (m, 1, 0)) ∈ (literalAppendixBZeroTest k m).rel ∧
    (wZero, encodeCfg (k, 0, 0)) ∈ (literalAppendixBZeroTest k m).rel ∧
    encodeCfg (m, 1, 0) ≠ encodeCfg (k, 1, 0) ∧
    encodeCfg (k, 0, 0) ≠ encodeCfg (m, 0, 0) := by
  intro wPos wZero
  have hneCfg : ∀ c d, encodeCfg (k, c, d) ≠ encodeCfg (m, c, d) := by
    intro c d heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := congrArg (fun w => w (k + 1)) heq
      rw [encodeCfg_eq_one_of k c d _ (by omega),
        encodeCfg_eq_zero_of m c d _ (by omega)] at this
      exact absurd this (by decide)
    · have := congrArg (fun w => w (m + 1)) heq
      rw [encodeCfg_eq_zero_of k c d _ (by omega),
        encodeCfg_eq_one_of m c d _ (by omega)] at this
      exact absurd this (by decide)
  refine ⟨?_, ?_, (hneCfg 1 0).symm, hneCfg 0 0⟩
  · let ρ : ωSequence (Fin 3) := ⟨fun n => if n = 0 then 0 else 2⟩
    let us : ωSequence (VarUpdate (Fin 2) (Fin 2)) :=
      ⟨fun n => if n = 0 then uEmit2 (cfgHdr m ++ [0]) else uEmit2 [wPos n]⟩
    have hrun : (literalAppendixBZeroTest k m).toOmegaNBT.toOmegaNSSTBase.Run wPos ρ us := by
      refine ⟨by change (0 : Fin 3) ∈ [0]; decide, fun n => ?_⟩
      cases n with
      | zero =>
        change ((0 : Fin 3), (0 : Fin 2), uEmit2 (cfgHdr m ++ [0]), (2 : Fin 3)) ∈
          [(0, 1, uEmit2 (cfgHdr k ++ [1]), 1), (0, 0, uEmit2 (cfgHdr m ++ [0]), 2),
           (1, 0, uEmit2 [0], 1), (1, 1, uEmit2 [1], 1),
           (2, 0, uEmit2 [0], 2), (2, 1, uEmit2 [1], 2)]
        simp
      | succ n =>
        change ((2 : Fin 3), (1 : Fin 2), uEmit2 [1], (2 : Fin 3)) ∈
          [(0, 1, uEmit2 (cfgHdr k ++ [1]), 1), (0, 0, uEmit2 (cfgHdr m ++ [0]), 2),
           (1, 0, uEmit2 [0], 1), (1, 1, uEmit2 [1], 1),
           (2, 0, uEmit2 [0], 2), (2, 1, uEmit2 [1], 2)]
        simp
    have hacc : (ρ.infOcc ∩ (literalAppendixBZeroTest k m).toOmegaNBT.accept).Nonempty := by
      refine ⟨2, ?_, by change (2 : Fin 3) ∈ [1, 2]; decide⟩
      change ∃ᶠ n in atTop, ρ n = 2
      rw [Filter.frequently_atTop]; intro N
      exact ⟨N + 1, by omega, by change (if N + 1 = 0 then (0 : Fin 3) else 2) = 2; simp⟩
    have hpeq : encodeCfg (m, 1, 0) = prependSeq (cfgHdr m ++ [0]) ⟨fun j => wPos (1 + j)⟩ := by
      rw [encodeCfg_eq_prepend]
      have hw : wPos = prependSeq ([0] ++ []) ⟨fun _ => 1⟩ := by
        apply ωSequence.ext; intro n; cases n <;> rfl
      have hpre : cfgPrefix m 1 0 = (cfgHdr m ++ [0]) ++ [1] := by
        simp [cfgPrefix_eq_append, List.append_assoc]
      rw [hw, hpre, prependSeq_append, prependSeq_ones_cons]
      simpa using prependSeq_drop_eq [0] (cfgHdr m ++ [0]) [] ⟨fun _ => 1⟩
    exact ⟨ρ, us, ⟨hrun, hacc⟩, convergesTo_of_copy_prepend 1 (cfgHdr m ++ [0])
      (by rw [runVal_succ, runVal_zero]; simp [us, (apply_uEmit2 _ _).1, Valuation.empty_var])
      (fun n => (literalAppendixBZeroTest k m).toOmegaNBT.toOmegaNSSTBase.outputSeq_prefix_succ
        hrun n)
      (fun j => by change (if 1 + j = 0 then _ else _) = _; simp)
      hpeq⟩
  · let ρ : ωSequence (Fin 3) := ⟨fun n => if n = 0 then 0 else 1⟩
    let us : ωSequence (VarUpdate (Fin 2) (Fin 2)) :=
      ⟨fun n => if n = 0 then uEmit2 (cfgHdr k ++ [1]) else uEmit2 [wZero n]⟩
    have hrun : (literalAppendixBZeroTest k m).toOmegaNBT.toOmegaNSSTBase.Run wZero ρ us := by
      refine ⟨by change (0 : Fin 3) ∈ [0]; decide, fun n => ?_⟩
      cases n with
      | zero =>
        change ((0 : Fin 3), (1 : Fin 2), uEmit2 (cfgHdr k ++ [1]), (1 : Fin 3)) ∈
          [(0, 1, uEmit2 (cfgHdr k ++ [1]), 1), (0, 0, uEmit2 (cfgHdr m ++ [0]), 2),
           (1, 0, uEmit2 [0], 1), (1, 1, uEmit2 [1], 1),
           (2, 0, uEmit2 [0], 2), (2, 1, uEmit2 [1], 2)]
        simp
      | succ n =>
        change ((1 : Fin 3), (1 : Fin 2), uEmit2 [1], (1 : Fin 3)) ∈
          [(0, 1, uEmit2 (cfgHdr k ++ [1]), 1), (0, 0, uEmit2 (cfgHdr m ++ [0]), 2),
           (1, 0, uEmit2 [0], 1), (1, 1, uEmit2 [1], 1),
           (2, 0, uEmit2 [0], 2), (2, 1, uEmit2 [1], 2)]
        simp
    have hacc : (ρ.infOcc ∩ (literalAppendixBZeroTest k m).toOmegaNBT.accept).Nonempty := by
      refine ⟨1, ?_, by change (1 : Fin 3) ∈ [1, 2]; decide⟩
      change ∃ᶠ n in atTop, ρ n = 1
      rw [Filter.frequently_atTop]; intro N
      exact ⟨N + 1, by omega, by change (if N + 1 = 0 then (0 : Fin 3) else 1) = 1; simp⟩
    have hpeq : encodeCfg (k, 0, 0) = prependSeq (cfgHdr k ++ [1]) ⟨fun j => wZero (1 + j)⟩ := by
      rw [encodeCfg_eq_prepend]
      have hw : wZero = prependSeq ([1] ++ []) ⟨fun _ => 1⟩ := by
        apply ωSequence.ext; intro n; cases n <;> rfl
      have hpre : cfgPrefix k 0 0 = (cfgHdr k ++ [1]) ++ [] := by simp [cfgPrefix_eq_append]
      rw [hw, hpre]
      exact prependSeq_drop_eq [1] (cfgHdr k ++ [1]) [] ⟨fun _ => 1⟩
    exact ⟨ρ, us, ⟨hrun, hacc⟩, convergesTo_of_copy_prepend 1 (cfgHdr k ++ [1])
      (by rw [runVal_succ, runVal_zero]; simp [us, (apply_uEmit2 _ _).1, Valuation.empty_var])
      (fun n => (literalAppendixBZeroTest k m).toOmegaNBT.toOmegaNSSTBase.outputSeq_prefix_succ
        hrun n)
      (fun j => by change (if 1 + j = 0 then _ else _) = _; simp)
      hpeq⟩

end

end Papers.arxiv_1910_09072
