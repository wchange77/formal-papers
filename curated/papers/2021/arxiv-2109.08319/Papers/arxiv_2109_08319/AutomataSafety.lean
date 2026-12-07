module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Cimatti, Luca Geatti, Nicola
   Gigante, Angelo Montanari, Stefano Tonetta, "Expressiveness of Extended Bounded Response
   LTL", arXiv:2109.08319, https://arxiv.org/abs/2109.08319, DOI:
   https://doi.org/10.4204/EPTCS.346.10. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08319.Separation

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push

/-!
# Büchi Automata, Safety Language Characterization, and Sistla's Theorem (`arXiv:2109.08319`)

This module proves:
1. Every `StrictLTLP` and `LTLP` formula defines an `ω`-regular language via an explicit
   finite-state Hintikka–Büchi automaton (`isRegular_lang_strict`, `isRegular_lang_ltlp`).
2. The regular bad-prefix characterization of safety and co-safety `ω`-languages
   (`main.tex:447-450`): `L ∈ SafetyClass α ↔ ∃ K, K.IsRegular ∧ Lᶜ = K * ⊤` and
   `L ∈ CoSafetyClass α ↔ ∃ K, K.IsRegular ∧ L = K * ⊤`.
3. Sistla's Safety Theorem (`main.tex:441-445, 670-672`) and safety of `LTLEBRP` and `G α`:
   every `SafetyLTL`, `LTLEBRP`, and `G α` (`α ∈ LTLFP`) formula defines a safety `ω`-language.

## Main results

* `isRegular_lang_ltlp`
* `mem_safetyClass_iff_compl_eq_mul_top`, `mem_coSafetyClass_iff_eq_mul_top`
* `isSafety_safetyLTL`, `safetyLTL_mem_safetyClass`, `semSafetyLTL_subset_inter_safety`
* `isSafety_ltlebrp`, `ltlebrp_mem_safetyClass`, `semLTLEBRP_subset_inter_safety`
* `isSafety_globally_purePast`, `semGAlpha_subset_inter_safety`
-/

public section

namespace Papers.arxiv_2109_08319

open Cslib Cslib.Automata Cslib.ωSequence Cslib.ωLanguage Cslib.Language Filter

universe u

variable {AP : Type u}

/-! ### Prefix Helpers on `ωSequence` -/

private theorem extract_zero_eq_take {α : Type u} (σ : ωSequence α) (n : ℕ) :
    σ.extract 0 n = σ.take n := by
  apply List.ext_getElem
  · simp [ωSequence.length_extract, ωSequence.length_take]
  · intro i h₁ h₂
    rw [ωSequence.take_get, ωSequence.get_extract]
    · simp
    · rw [ωSequence.length_extract] at h₁; omega

private theorem take_append_eq_self {α : Type u} (w : List α) (ys : ωSequence α) :
    (w ++ω ys).take w.length = w := by
  apply List.ext_getElem
  · simp [ωSequence.length_take]
  · intro i h₁ h₂
    rw [ωSequence.take_get]
    exact ωSequence.get_append_left i w ys h₂

private theorem extract_zero_append_eq_self {α : Type u} (w : List α) (ys : ωSequence α) :
    (w ++ω ys).extract 0 w.length = w := by
  rw [extract_zero_eq_take, take_append_eq_self]

private theorem take_append_eq_take_append_of_le {α : Type u} (σ ys : ωSequence α)
    {m n : ℕ} (hmn : m ≤ n) :
    (σ.take n) ++ω ys = (σ.take m) ++ω ((σ.extract m n) ++ω ys) := by
  ext k
  by_cases hkm : k < m
  · have hkn : k < n := lt_of_lt_of_le hkm hmn
    rw [ωSequence.get_append_left k (σ.take n) ys (by simpa [ωSequence.length_take] using hkn),
      ωSequence.get_append_left k (σ.take m) _ (by simpa [ωSequence.length_take] using hkm),
      ωSequence.take_get, ωSequence.take_get]
  · by_cases hkn : k < n
    · rw [ωSequence.get_append_left k (σ.take n) ys (by simpa [ωSequence.length_take] using hkn),
        ωSequence.take_get,
        ωSequence.get_append_right' (by rw [ωSequence.length_take]; omega)]
      have hlen : (σ.take m).length = m := ωSequence.length_take m σ
      rw [hlen, ωSequence.get_append_left (k - m) (σ.extract m n) ys
        (by rw [ωSequence.length_extract]; omega),
        ωSequence.get_extract]
      · congr 1; omega
      · omega
    · rw [ωSequence.get_append_right' (by rw [ωSequence.length_take]; omega),
        ωSequence.get_append_right' (by rw [ωSequence.length_take]; omega)]
      have hlenm : (σ.take m).length = m := ωSequence.length_take m σ
      have hlenn : (σ.take n).length = n := ωSequence.length_take n σ
      rw [hlenm, hlenn, ωSequence.get_append_right' (by rw [ωSequence.length_extract]; omega),
        ωSequence.length_extract]
      congr 1; omega

/-! ### Part 1: Regular Bad-Prefix Characterization of Safety and Co-Safety Languages -/

/-- Alternative characterization of regular safety `ω`-languages (`main.tex:447-450`):
`L ∈ SafetyClass α` iff `Lᶜ = K * ⊤` for some regular finite-word language `K`. -/
theorem mem_safetyClass_iff_compl_eq_mul_top {α : Type u} (L : ωLanguage α) :
    L ∈ SafetyClass α ↔ ∃ K : _root_.Language α, K.IsRegular ∧ Lᶜ = K * (⊤ : ωLanguage α) := by
  classical
  rw [mem_safetyClass_iff, isSafetyLang_iff]
  constructor
  · rintro ⟨hreg, hsafe⟩
    obtain ⟨State, hfin, na, hna⟩ := hreg
    let Good : Set State :=
      { s | ∃ (ys : ωSequence α) (ss : ωSequence State),
          ss 0 = s ∧ na.OmegaExecution ss ys ∧ ∃ᶠ k in atTop, ss k ∈ na.accept }
    let nfa : NA.FinAcc State α := ⟨na.toNA, Good⟩
    let M : _root_.Language α := Acceptor.language nfa
    have hM_reg : M.IsRegular := Language.IsRegular.iff_nfa.2 ⟨State, hfin, nfa, rfl⟩
    have hM_iff : ∀ w : List α, w ∈ M ↔ ∃ ys : ωSequence α, w ++ω ys ∈ L := by
      intro w
      constructor
      · rintro ⟨s, hs, s', ⟨ys, ss, hss0, hexec, hinf⟩, hmtr⟩
        obtain ⟨ss', hexec', hss'0, _, hdrop⟩ := hexec.append hmtr hss0
        refine ⟨ys, ?_⟩
        rw [← hna]
        refine ⟨ss', ⟨by rwa [hss'0], hexec'⟩, ?_⟩
        rw [Filter.frequently_atTop] at hinf ⊢
        intro N
        obtain ⟨k, hk, hacc⟩ := hinf N
        refine ⟨w.length + k, by omega, ?_⟩
        have hget : ss' (w.length + k) = ss k := by
          have := congrArg (fun f : ωSequence State => f k) hdrop
          simpa [ωSequence.get_drop] using this
        rwa [hget]
      · rintro ⟨ys, hmem⟩
        rw [← hna] at hmem
        obtain ⟨ss, hrun, hinf⟩ := hmem
        refine ⟨ss 0, hrun.start, ss w.length, ?_, ?_⟩
        · refine ⟨ys, ss.drop w.length, by simp [ωSequence.get_drop], ?_, ?_⟩
          · intro i
            have htr := hrun.trans (w.length + i)
            have hys : (w ++ω ys) (w.length + i) = ys i := ωSequence.get_append_right i w ys
            simpa [ωSequence.get_drop, hys, Nat.add_assoc] using htr
          · rw [Filter.frequently_atTop] at hinf ⊢
            intro N
            obtain ⟨k, hk, hacc⟩ := hinf (w.length + N)
            refine ⟨k - w.length, by omega, ?_⟩
            simpa [ωSequence.get_drop, show w.length + (k - w.length) = k by omega] using hacc
        · have hm := hrun.trans.extract_mTr (Nat.zero_le w.length)
          rwa [extract_zero_append_eq_self] at hm
    refine ⟨Mᶜ, hM_reg.compl, ?_⟩
    apply ωLanguage.mem_ext
    intro xs
    rw [ωLanguage.mem_compl, ωLanguage.mem_hmul]
    constructor
    · intro hnotL
      obtain ⟨n, hn⟩ := (ωLanguage.isSafety_iff L).1 hsafe xs hnotL
      refine ⟨xs.take n, ?_, xs.drop n, ωLanguage.mem_top _, ωSequence.append_take_drop n xs⟩
      intro hmemM
      obtain ⟨ys, hys⟩ := (hM_iff (xs.take n)).1 hmemM
      exact hn ys hys
    · rintro ⟨w, hw, ys, _, rfl⟩ hmemL
      exact hw ((hM_iff w).2 ⟨ys, hmemL⟩)
  · rintro ⟨K, hKreg, hcompl⟩
    have hL_iff : ∀ xs : ωSequence α, xs ∈ L ↔ ∀ n : ℕ, xs.take n ∉ K := by
      intro xs
      have h1 : xs ∈ L ↔ xs ∉ Lᶜ := by simp
      rw [h1, hcompl, ωLanguage.mem_hmul]
      constructor
      · intro h n hn
        exact h ⟨xs.take n, hn, xs.drop n, ωLanguage.mem_top _, ωSequence.append_take_drop n xs⟩
      · rintro h ⟨w, hw, ys, _, rfl⟩
        exact h w.length (by rwa [take_append_eq_self])
    constructor
    · obtain ⟨State, hfin, dfa, hdfa⟩ := Language.IsRegular.iff_dfa.1 hKreg
      let da' : DA (State × Bool) α :=
        { tr := fun st a =>
            let q' := dfa.tr st.1 a
            (q', st.2 || decide (q' ∈ dfa.accept))
          start := (dfa.start, decide (dfa.start ∈ dfa.accept)) }
      let buchi : DA.Buchi (State × Bool) α := ⟨da', { st | st.2 = false }⟩
      have hrun_fst : ∀ (xs : ωSequence α) (n : ℕ),
          (da'.run xs n).1 = dfa.mtr dfa.start (xs.take n) := by
        intro xs n
        rw [← extract_zero_eq_take, DA.mtr_extract_eq_run]
        induction n with
        | zero => rfl
        | succ n ih => simp [da', DA.run_succ, ih]
      have hrun_snd_iff : ∀ (xs : ωSequence α) (n : ℕ),
          (da'.run xs n).2 = false ↔ ∀ m ≤ n, xs.take m ∉ K := by
        intro xs n
        induction n with
        | zero =>
          have hmem0 : ([] : List α) ∈ K ↔ dfa.start ∈ dfa.accept := by
            rw [← hdfa]
            change dfa.mtr dfa.start [] ∈ dfa.accept ↔ dfa.start ∈ dfa.accept
            rfl
          simp [da', DA.run_zero, hmem0]
        | succ n ih =>
          have hmem_succ : xs.take (n + 1) ∈ K ↔ dfa.tr (da'.run xs n).1 (xs n) ∈ dfa.accept := by
            rw [← hdfa, ← extract_zero_eq_take]
            change dfa.mtr dfa.start (xs.extract 0 (n + 1)) ∈ dfa.accept ↔ _
            rw [DA.mtr_extract_eq_run, DA.run_succ]
            have hf := hrun_fst xs n
            rw [← extract_zero_eq_take, DA.mtr_extract_eq_run] at hf
            rw [hf]
          simp only [da', DA.run_succ, Bool.or_eq_false_iff, decide_eq_false_iff_not, ih,
            ← hmem_succ]
          constructor
          · rintro ⟨hprev, hcurr⟩ m hm
            rcases Nat.of_le_succ hm with hle | rfl
            · exact hprev m hle
            · exact hcurr
          · intro hall
            exact ⟨fun m hm => hall m (Nat.le_succ_of_le hm), hall (n + 1) le_rfl⟩
      have hlang : ωAcceptor.language buchi = L := by
        apply ωLanguage.mem_ext
        intro xs
        rw [hL_iff]
        change (∃ᶠ n in atTop, (da'.run xs n).2 = false) ↔ ∀ n, xs.take n ∉ K
        rw [Filter.frequently_atTop]
        constructor
        · intro hfreq n
          obtain ⟨m, hnm, hm⟩ := hfreq n
          exact (hrun_snd_iff xs m).1 hm n hnm
        · intro hall N
          exact ⟨N, le_rfl, (hrun_snd_iff xs N).2 fun m _ => hall m⟩
      rw [← hlang]
      exact ωLanguage.IsRegular.of_da_buchi buchi
    · rw [ωLanguage.isSafety_iff]
      intro xs hnotL
      rw [hL_iff] at hnotL
      push Not at hnotL
      obtain ⟨n, hn⟩ := hnotL
      refine ⟨n, fun ys hmem => ?_⟩
      have htake : ((xs.take n) ++ω ys).take n = xs.take n := by
        have hlen : (xs.take n).length = n := ωSequence.length_take n xs
        nth_rw 1 [← hlen]
        exact take_append_eq_self (xs.take n) ys
      exact (hL_iff _).1 hmem n (by rwa [htake])

/-- Dual characterization of regular co-safety `ω`-languages (`main.tex:447-450`):
`L ∈ CoSafetyClass α` iff `L = K * ⊤` for some regular finite-word language `K`. -/
theorem mem_coSafetyClass_iff_eq_mul_top {α : Type u} (L : ωLanguage α) :
    L ∈ CoSafetyClass α ↔ ∃ K : _root_.Language α, K.IsRegular ∧ L = K * (⊤ : ωLanguage α) := by
  rw [mem_coSafetyClass_iff, isCoSafetyLang_iff, ← mem_safetyClass_iff,
    mem_safetyClass_iff_compl_eq_mul_top]
  simp only [compl_compl]

/-! ### Part 2: Finite-State Hintikka–Büchi Automaton for `StrictLTLP` and `LTLP` -/

section BuchiForLTLP

variable [DecidableEq AP]

/-- Finite set of all subformulas of a `StrictLTLP` formula. -/
private def subformulas : StrictLTLP AP → Finset (StrictLTLP AP)
  | .bot => {.bot}
  | .top => {.top}
  | .atom p => {.atom p}
  | .not φ => insert (.not φ) (subformulas φ)
  | .or φ₁ φ₂ => insert (.or φ₁ φ₂) (subformulas φ₁ ∪ subformulas φ₂)
  | .and φ₁ φ₂ => insert (.and φ₁ φ₂) (subformulas φ₁ ∪ subformulas φ₂)
  | .sUntil φ₁ φ₂ => insert (.sUntil φ₁ φ₂) (subformulas φ₁ ∪ subformulas φ₂)
  | .sSince φ₁ φ₂ => insert (.sSince φ₁ φ₂) (subformulas φ₁ ∪ subformulas φ₂)

private theorem mem_subformulas_self (φ : StrictLTLP AP) : φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

private theorem subformulas_subset_of_mem {ψ φ : StrictLTLP AP} (h : ψ ∈ subformulas φ) :
    subformulas ψ ⊆ subformulas φ := by
  induction φ with
  | bot | top | atom _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    rw [h]
  | not φ₁ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ | sUntil φ₁ φ₂ ih₁ ih₂ | sSince φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

private theorem mem_subformulas_not {φ ψ : StrictLTLP AP} (h : StrictLTLP.not ψ ∈ subformulas φ) :
    ψ ∈ subformulas φ :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

private theorem mem_subformulas_or_left {φ ψ₁ ψ₂ : StrictLTLP AP}
    (h : StrictLTLP.or ψ₁ ψ₂ ∈ subformulas φ) : ψ₁ ∈ subformulas φ :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

private theorem mem_subformulas_or_right {φ ψ₁ ψ₂ : StrictLTLP AP}
    (h : StrictLTLP.or ψ₁ ψ₂ ∈ subformulas φ) : ψ₂ ∈ subformulas φ :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

private theorem mem_subformulas_and_left {φ ψ₁ ψ₂ : StrictLTLP AP}
    (h : StrictLTLP.and ψ₁ ψ₂ ∈ subformulas φ) : ψ₁ ∈ subformulas φ :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

private theorem mem_subformulas_and_right {φ ψ₁ ψ₂ : StrictLTLP AP}
    (h : StrictLTLP.and ψ₁ ψ₂ ∈ subformulas φ) : ψ₂ ∈ subformulas φ :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

private theorem mem_subformulas_sUntil_left {φ ψ₁ ψ₂ : StrictLTLP AP}
    (h : StrictLTLP.sUntil ψ₁ ψ₂ ∈ subformulas φ) : ψ₁ ∈ subformulas φ :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

private theorem mem_subformulas_sUntil_right {φ ψ₁ ψ₂ : StrictLTLP AP}
    (h : StrictLTLP.sUntil ψ₁ ψ₂ ∈ subformulas φ) : ψ₂ ∈ subformulas φ :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

private theorem mem_subformulas_sSince_left {φ ψ₁ ψ₂ : StrictLTLP AP}
    (h : StrictLTLP.sSince ψ₁ ψ₂ ∈ subformulas φ) : ψ₁ ∈ subformulas φ :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

private theorem mem_subformulas_sSince_right {φ ψ₁ ψ₂ : StrictLTLP AP}
    (h : StrictLTLP.sSince ψ₁ ψ₂ ∈ subformulas φ) : ψ₂ ∈ subformulas φ :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

end BuchiForLTLP

/-- Step-1 unfolding of `sUntil` on infinite words. -/
private theorem satOpt_none_sUntil_step (σ : ωSequence (Set AP)) (i : ℕ)
    (ψ₁ ψ₂ : StrictLTLP AP) :
    StrictLTLP.satOpt none σ i (.sUntil ψ₁ ψ₂) ↔
      StrictLTLP.satOpt none σ (i + 1) ψ₂ ∨
        (StrictLTLP.satOpt none σ (i + 1) ψ₁ ∧
          StrictLTLP.satOpt none σ (i + 1) (.sUntil ψ₁ ψ₂)) := by
  simp only [StrictLTLP.satOpt_sUntil, StrictLTLP.within_none, true_and]
  constructor
  · rintro ⟨j, hij, hj₂, hmid⟩
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hlt
    · exact Or.inl hj₂
    · exact Or.inr ⟨hmid (i + 1) (Nat.lt_succ_self i) hlt,
        j, hlt, hj₂, fun k hk₁ hk₂ => hmid k (by omega) hk₂⟩
  · rintro (h₂ | ⟨h₁, j, hlt, hj₂, hmid⟩)
    · exact ⟨i + 1, Nat.lt_succ_self i, h₂, fun k hk₁ hk₂ => by omega⟩
    · refine ⟨j, by omega, hj₂, fun k hk₁ hk₂ => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk₁) with rfl | hgt
      · exact h₁
      · exact hmid k hgt hk₂

/-- Step-1 unfolding of `sSince` on infinite words. -/
private theorem satOpt_none_sSince_step (σ : ωSequence (Set AP)) (i : ℕ)
    (ψ₁ ψ₂ : StrictLTLP AP) :
    StrictLTLP.satOpt none σ (i + 1) (.sSince ψ₁ ψ₂) ↔
      StrictLTLP.satOpt none σ i ψ₂ ∨
        (StrictLTLP.satOpt none σ i ψ₁ ∧
          StrictLTLP.satOpt none σ i (.sSince ψ₁ ψ₂)) := by
  simp only [StrictLTLP.satOpt_sSince]
  constructor
  · rintro ⟨j, hji, hj₂, hmid⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hji) with rfl | hlt
    · exact Or.inl hj₂
    · exact Or.inr ⟨hmid i hlt (Nat.lt_succ_self i),
        j, hlt, hj₂, fun k hk₁ hk₂ => hmid k hk₁ (by omega)⟩
  · rintro (h₂ | ⟨h₁, j, hlt, hj₂, hmid⟩)
    · exact ⟨i, Nat.lt_succ_self i, h₂, fun k hk₁ hk₂ => by omega⟩
    · refine ⟨j, by omega, hj₂, fun k hk₁ hk₂ => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk₂) with rfl | hlt'
      · exact h₁
      · exact hmid k hk₁ hlt'

/-- Discrete intermediate value lemma for a counter that increments by at most `1` per step. -/
private theorem exists_step_of_counter_reach {f : ℕ → ℕ}
    (hstep : ∀ t, f (t + 1) ≤ f t + 1) {a b m : ℕ} (hab : a ≤ b)
    (ha : f a ≤ m) (hb : m < f b) :
    ∃ t, a ≤ t ∧ t < b ∧ f t = m ∧ f (t + 1) = m + 1 := by
  have hex : ∃ d, m < f (a + d) := ⟨b - a, by rwa [Nat.add_sub_cancel' hab]⟩
  let d₀ := Nat.find hex
  have hd₀_spec : m < f (a + d₀) := Nat.find_spec hex
  have hd₀_le : d₀ ≤ b - a := Nat.find_min' hex (by rwa [Nat.add_sub_cancel' hab])
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have heq : d₀ = 0 := by omega
    rw [heq, Nat.add_zero] at hd₀_spec
    omega
  have hprev : f (a + (d₀ - 1)) ≤ m := by
    by_contra hgt
    have := Nat.find_min' hex (show m < f (a + (d₀ - 1)) by omega)
    omega
  have hinc := hstep (a + (d₀ - 1))
  have hadd : a + (d₀ - 1) + 1 = a + d₀ := by omega
  rw [hadd] at hinc
  refine ⟨a + (d₀ - 1), by omega, by omega, by omega, by rw [hadd]; omega⟩

/-- Every `StrictLTLP` formula defines an `ω`-regular language via an explicit Hintikka–Büchi
automaton with round-robin eventuality counter. -/
theorem isRegular_lang_strict (φ : StrictLTLP AP) :
    (ωLanguage.ofSet { σ : ωSequence (Set AP) | StrictLTLP.satOpt none σ 0 φ }).IsRegular := by
  classical
  let C : Finset (StrictLTLP AP) := subformulas φ
  let uFin : Finset (StrictLTLP AP) :=
    C.filter fun ψ => match ψ with | .sUntil _ _ => true | _ => false
  let uList : List (StrictLTLP AP) := uFin.toList
  let k : ℕ := uList.length
  let Val := { ψ : StrictLTLP AP // ψ ∈ C } → Bool
  let State := Val × Fin (k + 1)
  have hfin : Finite State := inferInstance
  let propOk (v : Val) (a : Set AP) : Prop :=
    (∀ h, v ⟨.bot, h⟩ = false) ∧
    (∀ h, v ⟨.top, h⟩ = true) ∧
    (∀ p h, v ⟨.atom p, h⟩ = true ↔ p ∈ a) ∧
    (∀ ψ h, v ⟨.not ψ, h⟩ = !v ⟨ψ, mem_subformulas_not h⟩) ∧
    (∀ ψ₁ ψ₂ h, v ⟨.or ψ₁ ψ₂, h⟩ =
      (v ⟨ψ₁, mem_subformulas_or_left h⟩ || v ⟨ψ₂, mem_subformulas_or_right h⟩)) ∧
    (∀ ψ₁ ψ₂ h, v ⟨.and ψ₁ ψ₂, h⟩ =
      (v ⟨ψ₁, mem_subformulas_and_left h⟩ && v ⟨ψ₂, mem_subformulas_and_right h⟩))
  let untilOk (v v' : Val) : Prop :=
    ∀ ψ₁ ψ₂ h, v ⟨.sUntil ψ₁ ψ₂, h⟩ =
      (v' ⟨ψ₂, mem_subformulas_sUntil_right h⟩ ||
        (v' ⟨ψ₁, mem_subformulas_sUntil_left h⟩ && v' ⟨.sUntil ψ₁ ψ₂, h⟩))
  let sinceOk (v v' : Val) : Prop :=
    ∀ ψ₁ ψ₂ h, v' ⟨.sSince ψ₁ ψ₂, h⟩ =
      (v ⟨ψ₂, mem_subformulas_sSince_right h⟩ ||
        (v ⟨ψ₁, mem_subformulas_sSince_left h⟩ && v ⟨.sSince ψ₁ ψ₂, h⟩))
  let fulfilled (v v' : Val) (m : Fin k) : Prop :=
    ∀ ψ₁ ψ₂ h, uList[m.val]'m.isLt = StrictLTLP.sUntil ψ₁ ψ₂ →
      v ⟨.sUntil ψ₁ ψ₂, h⟩ = false ∨ v' ⟨ψ₂, mem_subformulas_sUntil_right h⟩ = true
  let nextIdx (v v' : Val) (idx : Fin (k + 1)) : Fin (k + 1) :=
    if hlt : idx.val < k then
      if fulfilled v v' ⟨idx.val, hlt⟩ then ⟨idx.val + 1, by omega⟩ else idx
    else ⟨0, Nat.zero_lt_succ k⟩
  let na : NA.Buchi State (Set AP) :=
    { Tr := fun st a st' =>
        propOk st.1 a ∧ untilOk st.1 st'.1 ∧ sinceOk st.1 st'.1 ∧
          st'.2 = nextIdx st.1 st'.1 st.2
      start := { st | st.1 ⟨φ, mem_subformulas_self φ⟩ = true ∧
        (∀ ψ₁ ψ₂ h, st.1 ⟨.sSince ψ₁ ψ₂, h⟩ = false) ∧ st.2 = ⟨0, Nat.zero_lt_succ k⟩ }
      accept := { st | st.2.val = k } }
  rw [ωLanguage.isRegular_iff.{u}]
  refine ⟨State, hfin, na, ?_⟩
  apply ωLanguage.mem_ext
  intro σ
  change (∃ ss, na.Run σ ss ∧ ∃ᶠ t in atTop, (ss t).2.val = k) ↔ StrictLTLP.satOpt none σ 0 φ
  constructor
  · rintro ⟨ss, hrun, hinf⟩
    have htr : ∀ t, propOk (ss t).1 (σ t) ∧ untilOk (ss t).1 (ss (t + 1)).1 ∧
        sinceOk (ss t).1 (ss (t + 1)).1 ∧
        (ss (t + 1)).2 = nextIdx (ss t).1 (ss (t + 1)).1 (ss t).2 := fun t => hrun.trans t
    have hsat : ∀ ψ (hψ : ψ ∈ C) (i : ℕ),
        (ss i).1 ⟨ψ, hψ⟩ = true ↔ StrictLTLP.satOpt none σ i ψ := by
      intro ψ
      induction ψ with
      | bot =>
        intro hψ i
        simp [(htr i).1.1 hψ, StrictLTLP.satOpt_bot]
      | top =>
        intro hψ i
        simp [(htr i).1.2.1 hψ, StrictLTLP.satOpt_top]
      | atom p =>
        intro hψ i
        rw [StrictLTLP.satOpt_atom]
        exact (htr i).1.2.2.1 p hψ
      | not ψ ih =>
        intro hψ i
        rw [(htr i).1.2.2.2.1 ψ hψ, StrictLTLP.satOpt_not, Bool.not_eq_true',
          Bool.eq_false_iff, ← ih (mem_subformulas_not hψ) i]
      | or ψ₁ ψ₂ ih₁ ih₂ =>
        intro hψ i
        rw [(htr i).1.2.2.2.2.1 ψ₁ ψ₂ hψ, Bool.or_eq_true, StrictLTLP.satOpt_or,
          ih₁ (mem_subformulas_or_left hψ) i, ih₂ (mem_subformulas_or_right hψ) i]
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        intro hψ i
        rw [(htr i).1.2.2.2.2.2 ψ₁ ψ₂ hψ, Bool.and_eq_true, StrictLTLP.satOpt_and,
          ih₁ (mem_subformulas_and_left hψ) i, ih₂ (mem_subformulas_and_right hψ) i]
      | sSince ψ₁ ψ₂ ih₁ ih₂ =>
        intro hψ i
        induction i with
        | zero =>
          have h0 := hrun.start.2.1 ψ₁ ψ₂ hψ
          simp [h0, StrictLTLP.satOpt_sSince]
        | succ i ihi =>
          rw [(htr i).2.2.1 ψ₁ ψ₂ hψ, Bool.or_eq_true, Bool.and_eq_true,
            satOpt_none_sSince_step, ih₁ (mem_subformulas_sSince_left hψ) i,
            ih₂ (mem_subformulas_sSince_right hψ) i, ihi]
      | sUntil ψ₁ ψ₂ ih₁ ih₂ =>
        intro hψ i
        have h₁ : ψ₁ ∈ C := mem_subformulas_sUntil_left hψ
        have h₂ : ψ₂ ∈ C := mem_subformulas_sUntil_right hψ
        constructor
        · intro hi_true
          have hu_mem : StrictLTLP.sUntil ψ₁ ψ₂ ∈ uList :=
            Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hψ, rfl⟩)
          obtain ⟨m, hmk, hgetm⟩ := List.getElem_of_mem hu_mem
          rw [Filter.frequently_atTop] at hinf
          obtain ⟨t₁, ht₁, hkt₁⟩ := hinf i
          have hreset : (ss (t₁ + 1)).2.val = 0 := by
            have hstep := (htr t₁).2.2.2
            have hnotlt : ¬ (ss t₁).2.val < k := by omega
            simp only [nextIdx, hnotlt, ↓reduceDIte] at hstep
            rw [hstep]
          obtain ⟨t₂, ht₂, hkt₂⟩ := hinf (t₁ + 1)
          have hstep_le : ∀ t, (ss (t + 1)).2.val ≤ (ss t).2.val + 1 := by
            intro t
            have hs := (htr t).2.2.2
            dsimp only [nextIdx] at hs
            split_ifs at hs <;> simp [hs]
          obtain ⟨t, ht1, ht2, htm, htm1⟩ :=
            exists_step_of_counter_reach (f := fun r => (ss r).2.val) (m := m) hstep_le ht₂
              (by omega) (by omega)
          have hful : fulfilled (ss t).1 (ss (t + 1)).1 ⟨m, hmk⟩ := by
            have hs := (htr t).2.2.2
            have hlt : (ss t).2.val < k := by omega
            dsimp only [nextIdx] at hs
            rw [dite_eq_left hlt] at hs
            split_ifs at hs with hf
            · have hidx : (⟨(ss t).2.val, hlt⟩ : Fin k) = ⟨m, hmk⟩ := Fin.ext htm
              rwa [← hidx]
            · have := congrArg Fin.val hs
              omega
          have hful_disj : (ss t).1 ⟨.sUntil ψ₁ ψ₂, hψ⟩ = false ∨
              (ss (t + 1)).1 ⟨ψ₂, h₂⟩ = true :=
            hful ψ₁ ψ₂ hψ hgetm
          have hex_ψ₂ : ∃ r, i < r ∧ (ss r).1 ⟨ψ₂, h₂⟩ = true := by
            by_contra hno
            push Not at hno
            have hprop : ∀ d, i + d ≤ t → (ss (i + d)).1 ⟨.sUntil ψ₁ ψ₂, hψ⟩ = true := by
              intro d
              induction d with
              | zero => intro _; exact hi_true
              | succ d ihd =>
                intro hle
                have hprev := ihd (by omega)
                have hstep := (htr (i + d)).2.1 ψ₁ ψ₂ hψ
                rw [hprev] at hstep
                have hno2 : (ss (i + d + 1)).1 ⟨ψ₂, h₂⟩ = false :=
                  Bool.eq_false_iff.2 (hno (i + d + 1) (by omega))
                simp only [hno2, Bool.false_or] at hstep
                exact (Bool.and_eq_true_iff.1 hstep.symm).2
            have ht_true := hprop (t - i) (by omega)
            rw [show i + (t - i) = t by omega] at ht_true
            rcases hful_disj with hf | h2t
            · rw [ht_true] at hf; cases hf
            · exact hno (t + 1) (by omega) h2t
          let j := Nat.find hex_ψ₂
          have hj : i < j ∧ (ss j).1 ⟨ψ₂, h₂⟩ = true := Nat.find_spec hex_ψ₂
          have hno_mid : ∀ r, i < r → r < j → (ss r).1 ⟨ψ₂, h₂⟩ = false := fun r hr1 hr2 => by
            by_contra hnt
            have htrue : (ss r).1 ⟨ψ₂, h₂⟩ = true := by cases h : (ss r).1 ⟨ψ₂, h₂⟩ <;> simp_all
            have := Nat.find_min' hex_ψ₂ ⟨hr1, htrue⟩
            omega
          have hchain : ∀ d, i + d < j →
              (ss (i + d)).1 ⟨.sUntil ψ₁ ψ₂, hψ⟩ = true ∧
                (0 < d → (ss (i + d)).1 ⟨ψ₁, h₁⟩ = true) := by
            intro d
            induction d with
            | zero => intro _; exact ⟨hi_true, fun h => by omega⟩
            | succ d ihd =>
              intro hlt
              have hprev := (ihd (by omega)).1
              have hstep := (htr (i + d)).2.1 ψ₁ ψ₂ hψ
              rw [hprev] at hstep
              have hno2 := hno_mid (i + d + 1) (by omega) hlt
              simp only [hno2, Bool.false_or] at hstep
              have hs' := Bool.and_eq_true_iff.1 hstep.symm
              exact ⟨hs'.2, fun _ => hs'.1⟩
          rw [StrictLTLP.satOpt_sUntil]
          refine ⟨j, hj.1, StrictLTLP.within_none j, (ih₂ h₂ j).1 hj.2, fun r hr1 hr2 => ?_⟩
          have hr := (hchain (r - i) (by omega)).2 (by omega)
          rw [show i + (r - i) = r by omega] at hr
          exact (ih₁ h₁ r).1 hr
        · intro hsat_u
          rw [StrictLTLP.satOpt_sUntil] at hsat_u
          obtain ⟨j, hij, _, hj₂, hmid⟩ := hsat_u
          have hback : ∀ d r, r < j → j - r = d →
              (∀ t, r < t → t < j → StrictLTLP.satOpt none σ t ψ₁) →
              (ss r).1 ⟨.sUntil ψ₁ ψ₂, hψ⟩ = true := by
            intro d
            induction d using Nat.strongRecOn with
            | ind d ihd =>
              intro r hrj hd hmidr
              rw [(htr r).2.1 ψ₁ ψ₂ hψ, Bool.or_eq_true, Bool.and_eq_true]
              rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hrj) with rfl | hlt
              · exact Or.inl ((ih₂ h₂ (r + 1)).2 hj₂)
              · exact Or.inr ⟨(ih₁ h₁ (r + 1)).2 (hmidr (r + 1) (Nat.lt_succ_self r) hlt),
                  ihd (j - (r + 1)) (by omega) (r + 1) hlt rfl
                    fun t ht1 ht2 => hmidr t (by omega) ht2⟩
          exact hback (j - i) i hij rfl hmid
    exact (hsat φ (mem_subformulas_self φ) 0).1 hrun.start.1
  · intro hsat0
    let vTrue (t : ℕ) : Val := fun ⟨ψ, _⟩ => decide (StrictLTLP.satOpt none σ t ψ)
    let idxSeq : ℕ → Fin (k + 1) :=
      Nat.rec ⟨0, Nat.zero_lt_succ k⟩ fun t cur => nextIdx (vTrue t) (vTrue (t + 1)) cur
    let ss : ωSequence State := fun t => (vTrue t, idxSeq t)
    refine ⟨ss, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨by simp [ss, vTrue, hsat0], fun ψ₁ ψ₂ h => ?_, rfl⟩
      simp [ss, vTrue, StrictLTLP.satOpt_sSince]
    · intro t
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, rfl⟩
      · intro h; simp [ss, vTrue, StrictLTLP.satOpt_bot]
      · intro h; simp [ss, vTrue, StrictLTLP.satOpt_top]
      · intro p h; simp [ss, vTrue, StrictLTLP.satOpt_atom]
      · intro ψ h; simp [ss, vTrue, StrictLTLP.satOpt_not]
      · intro ψ₁ ψ₂ h; simp [ss, vTrue, StrictLTLP.satOpt_or]
      · intro ψ₁ ψ₂ h; simp [ss, vTrue, StrictLTLP.satOpt_and]
      · intro ψ₁ ψ₂ h
        simp only [ss, vTrue, ωSequence.get_fun]
        rw [satOpt_none_sUntil_step]
        simp
      · intro ψ₁ ψ₂ h
        simp only [ss, vTrue, ωSequence.get_fun]
        rw [satOpt_none_sSince_step]
        simp
    · rw [Filter.frequently_atTop]
      have hreach : ∀ d t, k - (idxSeq t).val = d → ∃ t', t ≤ t' ∧ (idxSeq t').val = k := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ihd =>
          intro t hd
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (idxSeq t).isLt) with hEq | hlt
          · exact ⟨t, le_rfl, hEq⟩
          · have hmem : uList[(idxSeq t).val] ∈ uFin :=
              Finset.mem_toList.1 (List.getElem_mem hlt)
            have hisU := (Finset.mem_filter.1 hmem).2
            cases hu : uList[(idxSeq t).val] with
            | sUntil ψ₁ ψ₂ =>
              by_cases hsat_u : StrictLTLP.satOpt none σ t (.sUntil ψ₁ ψ₂)
              · rw [StrictLTLP.satOpt_sUntil] at hsat_u
                obtain ⟨j, htj, _, hj₂, _⟩ := hsat_u
                have hadv : ∃ r, t < r ∧ r ≤ j ∧ (idxSeq r).val = (idxSeq t).val + 1 := by
                  by_contra hno
                  push Not at hno
                  have hstay : ∀ r, t ≤ r → r < j → (idxSeq r).val = (idxSeq t).val := by
                    intro r htr hrj
                    induction r with
                    | zero =>
                      have ht0 : t = 0 := by omega
                      subst ht0; rfl
                    | succ r ihr =>
                      rcases Nat.eq_or_lt_of_le htr with rfl | hlt'
                      · rfl
                      · have hprev := ihr (by omega) (by omega)
                        have hstep : idxSeq (r + 1) =
                            nextIdx (vTrue r) (vTrue (r + 1)) (idxSeq r) := rfl
                        have hlt_r : (idxSeq r).val < k := by omega
                        dsimp only [nextIdx] at hstep
                        rw [dite_eq_left hlt_r] at hstep
                        split_ifs at hstep with hf
                        · exfalso
                          exact hno (r + 1) (by omega) (by omega) (by simp [hstep, hprev])
                        · rw [hstep, hprev]
                  have hjprev := hstay (j - 1) (by omega) (by omega)
                  have hstep : idxSeq j = nextIdx (vTrue (j - 1)) (vTrue j) (idxSeq (j - 1)) := by
                    rw [show j = (j - 1) + 1 by omega]; rfl
                  have hlt_j : (idxSeq (j - 1)).val < k := by omega
                  dsimp only [nextIdx] at hstep
                  rw [dite_eq_left hlt_j] at hstep
                  have hful :
                      fulfilled (vTrue (j - 1)) (vTrue j) ⟨(idxSeq (j - 1)).val, hlt_j⟩ := by
                    intro a b hab heq
                    have hget : uList[(idxSeq (j - 1)).val]'hlt_j = StrictLTLP.sUntil ψ₁ ψ₂ := by
                      have : (idxSeq (j - 1)).val = (idxSeq t).val := hjprev
                      simp only [this, hu]
                    rw [hget] at heq
                    injection heq with ha hb
                    subst ha; subst hb
                    exact Or.inr (by simp [vTrue, hj₂])
                  rw [ite_eq_left_iff.2 (fun h => absurd hful h)] at hstep
                  exact hno j htj le_rfl (by simp [hstep, hjprev])
                obtain ⟨r, htr, _, hrval⟩ := hadv
                obtain ⟨t', hrt', ht'⟩ := ihd (k - (idxSeq r).val) (by omega) r rfl
                exact ⟨t', by omega, ht'⟩
              · have hstep : idxSeq (t + 1) = nextIdx (vTrue t) (vTrue (t + 1)) (idxSeq t) := rfl
                dsimp only [nextIdx] at hstep
                rw [dite_eq_left hlt] at hstep
                have hful : fulfilled (vTrue t) (vTrue (t + 1)) ⟨(idxSeq t).val, hlt⟩ := by
                  intro a b hab heq
                  rw [hu] at heq
                  injection heq with ha hb
                  subst ha; subst hb
                  exact Or.inl (by simp [vTrue, hsat_u])
                rw [ite_eq_left_iff.2 (fun h => absurd hful h)] at hstep
                obtain ⟨t', ht'1, ht'2⟩ :=
                  ihd (k - (idxSeq (t + 1)).val) (by simp [hstep]; omega) (t + 1) rfl
                exact ⟨t', by omega, ht'2⟩
            | bot | top | atom _ | not _ | or _ _ | and _ _ | sSince _ _ =>
              rw [hu] at hisU; simp at hisU
      intro N
      exact hreach (k - (idxSeq N).val) N rfl

/-- Every `LTLP` formula defines an `ω`-regular language (unconditionally over any alphabet
`AP : Type u`). -/
theorem isRegular_lang_ltlp (φ : LTLP AP) : φ.lang.IsRegular := by
  classical
  have h := isRegular_lang_strict (StrictLTLP.ofLTLP φ)
  have heq : ωLanguage.ofSet { σ : ωSequence (Set AP) |
      StrictLTLP.satOpt none σ 0 (StrictLTLP.ofLTLP φ) } = φ.lang := by
    apply ωLanguage.mem_ext
    intro σ
    rw [LTLP.mem_lang_iff, LTLP.models_iff]
    exact StrictLTLP.satOpt_none_ofLTLP σ 0 φ
  rwa [heq] at h

/-! ### Part 3: Sistla's Safety Theorem and Safety of `LTLEBRP` and `G α` -/

/-- Auxiliary inductive bad-prefix property for `SafetyLTL` at arbitrary time `i`. -/
private theorem safetyLTL_badPrefix (φ : SafetyLTL AP) :
    ∀ (σ : ωSequence (Set AP)) (i : ℕ), ¬ LTLP.sat σ i φ.toLTLP →
      ∃ n : ℕ, ∀ ys : ωSequence (Set AP), ¬ LTLP.sat ((σ.take n) ++ω ys) i φ.toLTLP := by
  induction φ with
  | atom p =>
    intro σ i hnot
    refine ⟨i + 1, fun ys hsat => hnot ?_⟩
    simp only [SafetyLTL.toLTLP_atom, LTLP.sat_atom] at hsat ⊢
    rwa [ωSequence.get_append_left i (σ.take (i + 1)) ys (by simp [ωSequence.length_take]),
      ωSequence.take_get] at hsat
  | negAtom p =>
    intro σ i hnot
    refine ⟨i + 1, fun ys hsat => hnot ?_⟩
    simp only [SafetyLTL.toLTLP_negAtom, LTLP.sat_not, LTLP.sat_atom] at hsat ⊢
    rwa [ωSequence.get_append_left i (σ.take (i + 1)) ys (by simp [ωSequence.length_take]),
      ωSequence.take_get] at hsat
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro σ i hnot
    simp only [SafetyLTL.toLTLP_and, LTLP.sat_and, not_and_or] at hnot
    rcases hnot with h₁ | h₂
    · obtain ⟨n, hn⟩ := ih₁ σ i h₁
      exact ⟨n, fun ys hsat =>
        hn ys ((LTLP.sat_and ..).1 (by rwa [SafetyLTL.toLTLP_and] at hsat)).1⟩
    · obtain ⟨n, hn⟩ := ih₂ σ i h₂
      exact ⟨n, fun ys hsat =>
        hn ys ((LTLP.sat_and ..).1 (by rwa [SafetyLTL.toLTLP_and] at hsat)).2⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro σ i hnot
    simp only [SafetyLTL.toLTLP_or, LTLP.sat_or, not_or] at hnot
    obtain ⟨n₁, hn₁⟩ := ih₁ σ i hnot.1
    obtain ⟨n₂, hn₂⟩ := ih₂ σ i hnot.2
    refine ⟨max n₁ n₂, fun ys hsat => ?_⟩
    rw [SafetyLTL.toLTLP_or, LTLP.sat_or] at hsat
    rcases hsat with h₁ | h₂
    · rw [take_append_eq_take_append_of_le σ ys (le_max_left n₁ n₂)] at h₁
      exact hn₁ _ h₁
    · rw [take_append_eq_take_append_of_le σ ys (le_max_right n₁ n₂)] at h₂
      exact hn₂ _ h₂
  | next φ ih =>
    intro σ i hnot
    rw [SafetyLTL.toLTLP_next, LTLP.sat_next] at hnot
    obtain ⟨n, hn⟩ := ih σ (i + 1) hnot
    exact ⟨n, fun ys hsat => hn ys ((LTLP.sat_next ..).1 (by rwa [SafetyLTL.toLTLP_next] at hsat))⟩
  | globally φ ih =>
    intro σ i hnot
    rw [SafetyLTL.toLTLP_globally, LTLP.sat_globally] at hnot
    push Not at hnot
    obtain ⟨j, hij, hj⟩ := hnot
    obtain ⟨n, hn⟩ := ih σ j hj
    exact ⟨n, fun ys hsat =>
      hn ys (((LTLP.sat_globally ..).1 (by rwa [SafetyLTL.toLTLP_globally] at hsat)) j hij)⟩
  | release φ₁ φ₂ ih₁ ih₂ =>
    intro σ i hnot
    rw [SafetyLTL.toLTLP_release, LTLP.sat_release_iff_forall] at hnot
    push Not at hnot
    obtain ⟨j, hij, hj₂, hmid⟩ := hnot
    obtain ⟨nj, hnj⟩ := ih₂ σ j hj₂
    have hpre : ∀ k, k ∈ Finset.Ico i j →
        ∃ n : ℕ, ∀ ys : ωSequence (Set AP), ¬ LTLP.sat ((σ.take n) ++ω ys) k φ₁.toLTLP := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact ih₁ σ k (hmid k hk.1 hk.2)
    choose nf hnf using hpre
    let n := max nj ((Finset.Ico i j).attach.sup fun x => nf x.1 x.2)
    refine ⟨n, fun ys hsat => ?_⟩
    rw [SafetyLTL.toLTLP_release, LTLP.sat_release_iff_forall] at hsat
    rcases hsat j hij with h2 | ⟨k, hik, hkj, h1⟩
    · rw [take_append_eq_take_append_of_le σ ys (le_max_left nj _)] at h2
      exact hnj _ h2
    · have hkmem : k ∈ Finset.Ico i j := Finset.mem_Ico.2 ⟨hik, hkj⟩
      have hle : nf k hkmem ≤ n := le_trans
        (Finset.le_sup (f := fun x : { x // x ∈ Finset.Ico i j } => nf x.1 x.2)
          (Finset.mem_attach _ ⟨k, hkmem⟩))
        (le_max_right nj _)
      rw [take_append_eq_take_append_of_le σ ys hle] at h1
      exact hnf k hkmem _ h1

/-- **Sistla's Safety Theorem** (`main.tex:441-445, 670-672`): every `SafetyLTL` formula defines a
topological safety property (`φ.lang.IsSafety`). -/
theorem isSafety_safetyLTL (φ : SafetyLTL AP) : φ.lang.IsSafety := by
  rw [ωLanguage.isSafety_iff]
  intro σ hnot
  rw [SafetyLTL.mem_lang_iff, LTLP.models_iff] at hnot
  obtain ⟨n, hn⟩ := safetyLTL_badPrefix φ σ 0 hnot
  exact ⟨n, fun ys hmem => hn ys ((LTLP.models_iff _ _).1 ((SafetyLTL.mem_lang_iff φ _).1 hmem))⟩

/-- Every `SafetyLTL` formula defines a regular safety `ω`-language (`SafetyClass`). -/
theorem safetyLTL_mem_safetyClass (φ : SafetyLTL AP) : φ.lang ∈ SafetyClass (Set AP) := by
  have heq : φ.lang = φ.toLTLP.lang :=
    ωLanguage.mem_ext fun σ => by rw [SafetyLTL.mem_lang_iff, LTLP.mem_lang_iff]
  rw [mem_safetyClass_iff, isSafetyLang_iff]
  exact ⟨heq ▸ isRegular_lang_ltlp φ.toLTLP, isSafety_safetyLTL φ⟩

/-- `⟦Safety-LTL⟧ ⊆ ⟦LTL⟧ ∩ Safety`. -/
theorem semSafetyLTL_subset_inter_safety :
    semSafetyLTL AP ⊆ semLTL AP ∩ SafetyClass (Set AP) := by
  intro L hL
  rw [mem_semSafetyLTL_iff] at hL
  obtain ⟨φ, rfl⟩ := hL
  have heq : φ.lang = φ.toLTLP.lang :=
    ωLanguage.mem_ext fun σ => by rw [SafetyLTL.mem_lang_iff, LTLP.mem_lang_iff]
  exact ⟨(mem_semLTL_iff _).2 ⟨φ.toLTLP, φ.isFuture_toLTLP, heq⟩, safetyLTL_mem_safetyClass φ⟩

/-- Every `BoundedFutureLayer` formula has a finite future lookahead bound `d`. -/
theorem boundedFutureLayer_lookahead (ψ : BoundedFutureLayer AP) :
    ∃ d : ℕ, ∀ (σ τ : ωSequence (Set AP)) (i : ℕ),
      (∀ k ≤ i + d, σ k = τ k) →
      (LTLP.sat σ i ψ.toLTLP ↔ LTLP.sat τ i ψ.toLTLP) := by
  induction ψ with
  | past η =>
    refine ⟨0, fun σ τ i h => ?_⟩
    rw [BoundedFutureLayer.toLTLP_past]
    exact LTLP.sat_congr_of_isPurePast η.isPurePast_toLTLP (fun k hk => h k (by omega))
  | not ψ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d, fun σ τ i h => by
      simp only [BoundedFutureLayer.toLTLP_not, LTLP.sat_not]
      exact not_congr (hd σ τ i h)⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁⟩ := ih₁
    obtain ⟨d₂, hd₂⟩ := ih₂
    exact ⟨max d₁ d₂, fun σ τ i h => by
      simp only [BoundedFutureLayer.toLTLP_or, LTLP.sat_or]
      exact or_congr (hd₁ σ τ i fun k hk => h k (by omega))
        (hd₂ σ τ i fun k hk => h k (by omega))⟩
  | next ψ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, fun σ τ i h => by
      rw [BoundedFutureLayer.toLTLP_next, LTLP.sat_next, LTLP.sat_next]
      exact hd σ τ (i + 1) fun k hk => h k (by omega)⟩
  | boundedUntil a b ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁⟩ := ih₁
    obtain ⟨d₂, hd₂⟩ := ih₂
    refine ⟨b + max d₁ d₂, fun σ τ i h => ?_⟩
    simp only [BoundedFutureLayer.toLTLP_boundedUntil, sat_boundedUntilToLTLP]
    exact exists_congr fun m => and_congr_right fun _ => and_congr_right fun hmb =>
      and_congr (hd₂ σ τ (i + m) fun k hk => h k (by omega))
        (forall_congr' fun j => imp_congr_right fun hjm =>
          hd₁ σ τ (i + j) fun k hk => h k (by omega))

private theorem futureLayer_badPrefix (φ : FutureLayer AP) :
    ∀ (σ : ωSequence (Set AP)) (i : ℕ), ¬ LTLP.sat σ i φ.toLTLP →
      ∃ n : ℕ, ∀ ys : ωSequence (Set AP), ¬ LTLP.sat ((σ.take n) ++ω ys) i φ.toLTLP := by
  induction φ with
  | bounded ψ =>
    intro σ i hnot
    rw [FutureLayer.toLTLP_bounded] at hnot
    obtain ⟨d, hd⟩ := boundedFutureLayer_lookahead ψ
    refine ⟨i + d + 1, fun ys hsat => hnot ?_⟩
    rw [FutureLayer.toLTLP_bounded] at hsat
    refine (hd σ ((σ.take (i + d + 1)) ++ω ys) i fun k hk => ?_).2 hsat
    rw [ωSequence.get_append_left k (σ.take (i + d + 1)) ys
      (by simp [ωSequence.length_take]; omega), ωSequence.take_get]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro σ i hnot
    simp only [FutureLayer.toLTLP_and, LTLP.sat_and, not_and_or] at hnot
    rcases hnot with h₁ | h₂
    · obtain ⟨n, hn⟩ := ih₁ σ i h₁
      exact ⟨n, fun ys hsat =>
        hn ys ((LTLP.sat_and ..).1 (by rwa [FutureLayer.toLTLP_and] at hsat)).1⟩
    · obtain ⟨n, hn⟩ := ih₂ σ i h₂
      exact ⟨n, fun ys hsat =>
        hn ys ((LTLP.sat_and ..).1 (by rwa [FutureLayer.toLTLP_and] at hsat)).2⟩
  | next φ ih =>
    intro σ i hnot
    rw [FutureLayer.toLTLP_next, LTLP.sat_next] at hnot
    obtain ⟨n, hn⟩ := ih σ (i + 1) hnot
    exact ⟨n, fun ys hsat =>
      hn ys ((LTLP.sat_next ..).1 (by rwa [FutureLayer.toLTLP_next] at hsat))⟩
  | globally φ ih =>
    intro σ i hnot
    rw [FutureLayer.toLTLP_globally, LTLP.sat_globally] at hnot
    push Not at hnot
    obtain ⟨j, hij, hj⟩ := hnot
    obtain ⟨n, hn⟩ := ih σ j hj
    exact ⟨n, fun ys hsat =>
      hn ys (((LTLP.sat_globally ..).1 (by rwa [FutureLayer.toLTLP_globally] at hsat)) j hij)⟩
  | release ψ φ ih =>
    intro σ i hnot
    rw [FutureLayer.toLTLP_release, LTLP.sat_release_iff_forall] at hnot
    push Not at hnot
    obtain ⟨j, hij, hj₂, hmid⟩ := hnot
    obtain ⟨nj, hnj⟩ := ih σ j hj₂
    obtain ⟨d, hd⟩ := boundedFutureLayer_lookahead ψ
    let n := max nj (j + d + 1)
    refine ⟨n, fun ys hsat => ?_⟩
    rw [FutureLayer.toLTLP_release, LTLP.sat_release_iff_forall] at hsat
    rcases hsat j hij with h2 | ⟨k, hik, hkj, h1⟩
    · rw [take_append_eq_take_append_of_le σ ys (le_max_left nj _)] at h2
      exact hnj _ h2
    · refine hmid k hik hkj ((hd σ ((σ.take n) ++ω ys) k fun t ht => ?_).2 h1)
      rw [ωSequence.get_append_left t (σ.take n) ys
        (by rw [ωSequence.length_take]; omega), ωSequence.take_get]

private theorem ltlebrp_badPrefix (χ : LTLEBRP AP) :
    ∀ (σ : ωSequence (Set AP)) (i : ℕ), ¬ LTLP.sat σ i χ.toLTLP →
      ∃ n : ℕ, ∀ ys : ωSequence (Set AP), ¬ LTLP.sat ((σ.take n) ++ω ys) i χ.toLTLP := by
  induction χ with
  | future φ =>
    intro σ i hnot
    rw [LTLEBRP.toLTLP_future] at hnot
    obtain ⟨n, hn⟩ := futureLayer_badPrefix φ σ i hnot
    exact ⟨n, fun ys hsat => hn ys (by rwa [LTLEBRP.toLTLP_future] at hsat)⟩
  | or χ₁ χ₂ ih₁ ih₂ =>
    intro σ i hnot
    simp only [LTLEBRP.toLTLP_or, LTLP.sat_or, not_or] at hnot
    obtain ⟨n₁, hn₁⟩ := ih₁ σ i hnot.1
    obtain ⟨n₂, hn₂⟩ := ih₂ σ i hnot.2
    refine ⟨max n₁ n₂, fun ys hsat => ?_⟩
    rw [LTLEBRP.toLTLP_or, LTLP.sat_or] at hsat
    rcases hsat with h₁ | h₂
    · rw [take_append_eq_take_append_of_le σ ys (le_max_left n₁ n₂)] at h₁
      exact hn₁ _ h₁
    · rw [take_append_eq_take_append_of_le σ ys (le_max_right n₁ n₂)] at h₂
      exact hn₂ _ h₂
  | and χ₁ χ₂ ih₁ ih₂ =>
    intro σ i hnot
    simp only [LTLEBRP.toLTLP_and, LTLP.sat_and, not_and_or] at hnot
    rcases hnot with h₁ | h₂
    · obtain ⟨n, hn⟩ := ih₁ σ i h₁
      exact ⟨n, fun ys hsat => hn ys ((LTLP.sat_and ..).1 (by rwa [LTLEBRP.toLTLP_and] at hsat)).1⟩
    · obtain ⟨n, hn⟩ := ih₂ σ i h₂
      exact ⟨n, fun ys hsat => hn ys ((LTLP.sat_and ..).1 (by rwa [LTLEBRP.toLTLP_and] at hsat)).2⟩

/-- Every `LTLEBRP` formula defines a topological safety property (`χ.lang.IsSafety`). -/
theorem isSafety_ltlebrp (χ : LTLEBRP AP) : χ.lang.IsSafety := by
  rw [ωLanguage.isSafety_iff]
  intro σ hnot
  rw [LTLEBRP.mem_lang_iff, LTLP.models_iff] at hnot
  obtain ⟨n, hn⟩ := ltlebrp_badPrefix χ σ 0 hnot
  exact ⟨n, fun ys hmem => hn ys ((LTLP.models_iff _ _).1 ((LTLEBRP.mem_lang_iff χ _).1 hmem))⟩

/-- Every `LTLEBRP` formula defines a regular safety `ω`-language (`SafetyClass`). -/
theorem ltlebrp_mem_safetyClass (χ : LTLEBRP AP) : χ.lang ∈ SafetyClass (Set AP) := by
  have heq : χ.lang = χ.toLTLP.lang :=
    ωLanguage.mem_ext fun σ => by rw [LTLEBRP.mem_lang_iff, LTLP.mem_lang_iff]
  rw [mem_safetyClass_iff, isSafetyLang_iff]
  exact ⟨heq ▸ isRegular_lang_ltlp χ.toLTLP, isSafety_ltlebrp χ⟩

/-- `⟦LTL_{EBR+P}⟧ ⊆ ⟦LTL⟧ ∩ Safety`. -/
theorem semLTLEBRP_subset_inter_safety [Nonempty AP] :
    semLTLEBRP AP ⊆ semLTL AP ∩ SafetyClass (Set AP) := by
  intro L hL
  rw [mem_semLTLEBRP_iff] at hL
  obtain ⟨χ, rfl⟩ := hL
  have heq : χ.lang = χ.toLTLP.lang :=
    ωLanguage.mem_ext fun σ => by rw [LTLEBRP.mem_lang_iff, LTLP.mem_lang_iff]
  refine ⟨?_, ltlebrp_mem_safetyClass χ⟩
  rw [← semLTLP_eq_semLTL]
  exact (mem_semLTLP_iff _).2 ⟨χ.toLTLP, heq⟩

/-- Every formula `G α` with pure-past `α ∈ LTLFP` defines a safety `ω`-language. -/
theorem isSafety_globally_purePast {α : LTLP AP} (hα : α.IsPurePast) :
    (LTLP.globally α).lang.IsSafety := by
  rw [ωLanguage.isSafety_iff]
  intro σ hnot
  rw [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_globally] at hnot
  push Not at hnot
  obtain ⟨j, _, hj⟩ := hnot
  refine ⟨j + 1, fun ys hmem => hj ?_⟩
  rw [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_globally] at hmem
  have hj' := hmem j (Nat.zero_le j)
  refine (LTLP.sat_congr_of_isPurePast hα (fun k hk => ?_)).2 hj'
  rw [ωSequence.get_append_left k (σ.take (j + 1)) ys
    (by rw [ωSequence.length_take]; omega), ωSequence.take_get]

/-- `⟦G α⟧ ⊆ ⟦LTL⟧ ∩ Safety`. -/
theorem semGAlpha_subset_inter_safety [Nonempty AP] :
    semGAlpha AP ⊆ semLTL AP ∩ SafetyClass (Set AP) := by
  intro L hL
  rw [mem_semGAlpha_iff] at hL
  obtain ⟨α, hα, rfl⟩ := hL
  refine ⟨?_, (mem_safetyClass_iff _).2 ((isSafetyLang_iff _).2
    ⟨isRegular_lang_ltlp _, isSafety_globally_purePast hα⟩)⟩
  rw [← semLTLP_eq_semLTL]
  exact (mem_semLTLP_iff _).2 ⟨.globally α, rfl⟩

end Papers.arxiv_2109_08319
