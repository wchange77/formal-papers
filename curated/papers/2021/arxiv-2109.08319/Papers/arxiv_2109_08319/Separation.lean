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

public import Papers.arxiv_2109_08319.StrictLTLP

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push

/-!
# Unified Gabbay Separation Theorem for Finite and Infinite Words

This module proves Gabbay's Separation Theorem for Linear Temporal Logic with Past uniformly over
both finite words (`bound = some N`) and infinite `ω`-words (`bound = none`), using a 2-state
reset-monoid elimination of maximal strict-since (`S_s`) subformulas from strict-until (`U_s`) and
its time-reversed dual.

Because eliminating `S_s` from `U_s` introduces zero negations around `U_s`, it preserves the
positive-future fragment (`IsPosFutPast`), yielding four main results simultaneously under
standard Lean axioms:

* `semLTLP_eq_semLTL`: `⟦LTLP⟧ = ⟦LTL⟧` (`main.tex:395-397`, Gabbay–Pnueli–Shelah–Stavi 1980,
  Lichtenstein–Pnueli–Zuck 1985).
* `exists_purePast_of_strict_fin`: every finite-word `StrictLTLP` formula evaluated at the last
  position is equivalent to a pure-past `LTLFP` formula.
* `exists_pureFuture_of_strict_fin_zero`: every finite-word `StrictLTLP` formula evaluated at
  position `0` is equivalent to a pure-future `StrictLTLP` formula.
* `exists_safetyLTL_of_globally_purePast` / `semGAlpha_subset_semSafetyLTL`: every `G α`
  (`α ∈ LTLFP`) is equivalent to a `SafetyLTL` formula (Chang–Manna–Pnueli 1992).
-/

public section

namespace Papers.arxiv_2109_08319

open Cslib Cslib.ωSequence Cslib.ωLanguage

universe u

variable {AP : Type u}

namespace StrictLTLP

/-! ### 2-State Reset-Monoid Elimination of `sSince` from `sUntil` -/

/-- One-step recurrence for `sSince`: `(γ₁ S_s γ₂)(k + 1) ↔ γ₂(k) ∨ (γ₁(k) ∧ (γ₁ S_s γ₂)(k))`. -/
private theorem satOpt_sSince_succ (b : Option ℕ) (σ : ωSequence (Set AP)) (k : ℕ)
    (γ₁ γ₂ : StrictLTLP AP) :
    satOpt b σ (k + 1) (.sSince γ₁ γ₂) ↔
      satOpt b σ k γ₂ ∨ (satOpt b σ k γ₁ ∧ satOpt b σ k (.sSince γ₁ γ₂)) := by
  simp only [satOpt_sSince]
  constructor
  · rintro ⟨j, hjk, hj₂, hk₁⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hjk) with hlt | rfl
    · exact Or.inr ⟨hk₁ k hlt (Nat.lt_succ_self k), j, hlt, hj₂, fun r hr1 hr2 =>
        hk₁ r hr1 (Nat.lt_trans hr2 (Nat.lt_succ_self k))⟩
    · exact Or.inl hj₂
  · rintro (hk₂ | ⟨hk₁, j, hjk, hj₂, hr₁⟩)
    · exact ⟨k, Nat.lt_succ_self k, hk₂, fun r h1 h2 => by omega⟩
    · refine ⟨j, by omega, hj₂, fun r h1 h2 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h2) with hlt | rfl
      · exact hr₁ r h1 hlt
      · exact hk₁

/-- If no switch (`γ₂ ∨ ¬ γ₁`) occurs strictly between `x` and `k`, then `γ₁ S_s γ₂` maintains the
same truth value on `(x, k]` as at `x + 1`. -/
private theorem sSince_const_on_noSwitch (b : Option ℕ) (σ : ωSequence (Set AP))
    (γ₁ γ₂ : StrictLTLP AP) {x k : ℕ} (hxk : x < k)
    (hno : ∀ t, x < t → t < k → satOpt b σ t γ₁ ∧ ¬ satOpt b σ t γ₂) :
    satOpt b σ k (.sSince γ₁ γ₂) ↔ satOpt b σ (x + 1) (.sSince γ₁ γ₂) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxk
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : satOpt b σ (x + (d + 1)) γ₁ ∧ ¬ satOpt b σ (x + (d + 1)) γ₂ :=
      hno (x + (d + 1)) (by omega) (by omega)
    rw [show x.succ + (d + 1) = (x + (d + 1)) + 1 by omega, satOpt_sSince_succ]
    have hprev := ih (by omega) fun t ht1 ht2 => hno t ht1 (by omega)
    rw [show x.succ + d = x + (d + 1) by omega] at hprev
    tauto

/-- One-step leftward recurrence for `sUntil` at any `k` with `Within b (k + 1)`. -/
private theorem satOpt_sUntil_pred {b : Option ℕ} (σ : ωSequence (Set AP)) {k : ℕ}
    (hk1 : Within b (k + 1)) (γ₁ γ₂ : StrictLTLP AP) :
    satOpt b σ k (.sUntil γ₁ γ₂) ↔
      satOpt b σ (k + 1) γ₂ ∨ (satOpt b σ (k + 1) γ₁ ∧ satOpt b σ (k + 1) (.sUntil γ₁ γ₂)) := by
  simp only [satOpt_sUntil]
  constructor
  · rintro ⟨j, hkj, hjb, hj₂, hr₁⟩
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hkj) with hlt | heq
    · exact Or.inr ⟨hr₁ (k + 1) (Nat.lt_succ_self k) hlt, j, hlt, hjb, hj₂,
        fun r hr1 hr2 => hr₁ r (by omega) hr2⟩
    · subst heq; exact Or.inl hj₂
  · rintro (hk₂ | ⟨hk₁, j, hkj, hjb, hj₂, hr₁⟩)
    · exact ⟨k + 1, Nat.lt_succ_self k, hk1, hk₂, fun r h1 h2 => by omega⟩
    · refine ⟨j, by omega, hjb, hj₂, fun r h1 h2 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h1) with hlt | heq
      · exact hr₁ r hlt h2
      · subst heq; exact hk₁

/-- If no switch (`γ₂ ∨ ¬ γ₁`) occurs strictly between `k` and `x`, then `γ₁ U_s γ₂` maintains the
same truth value on `[k, x)` as at `x - 1`. -/
private theorem sUntil_const_on_noSwitch {b : Option ℕ} (σ : ωSequence (Set AP))
    (γ₁ γ₂ : StrictLTLP AP) {k x : ℕ} (hkx : k < x) (hxb : Within b x)
    (hno : ∀ t, k < t → t < x → satOpt b σ t γ₁ ∧ ¬ satOpt b σ t γ₂) :
    satOpt b σ k (.sUntil γ₁ γ₂) ↔ satOpt b σ (x - 1) (.sUntil γ₁ γ₂) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkx)
  induction d generalizing k with
  | zero =>
    have : k = x - 1 := by omega
    subst this; rfl
  | succ d ih =>
    have hstep : satOpt b σ (k + 1) γ₁ ∧ ¬ satOpt b σ (k + 1) γ₂ :=
      hno (k + 1) (by omega) (by omega)
    rw [satOpt_sUntil_pred σ (within_of_le (by omega) hxb)]
    have hnext := ih (k := k + 1) (by omega) (fun t ht1 ht2 => hno t (by omega) ht2) (by omega)
    tauto

section Elimination

variable [DecidableEq AP]

/-- Core 2-state reset-monoid equivalence for eliminating a single `sSince γ₁ γ₂` from
`sUntil α β`. -/
private theorem satOpt_sUntil_twoState (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ)
    (α β γ₁ γ₂ : StrictLTLP AP) :
    let γ := StrictLTLP.sSince γ₁ γ₂
    let A₁ := substTop γ top α
    let A₀ := substTop γ bot α
    let B₁ := substTop γ top β
    let B₀ := substTop γ bot β
    let trig := StrictLTLP.or γ₂ (.and γ₁ γ)
    let sw := StrictLTLP.or γ₂ (.not γ₁)
    let noSw := StrictLTLP.and γ₁ (.not γ₂)
    let bw₁ := StrictLTLP.sUntil (.and A₁ noSw) B₁
    let bw₀ := StrictLTLP.sUntil (.and A₀ noSw) B₀
    let bs₁ := StrictLTLP.sUntil (.and A₁ noSw) (.and A₁ sw)
    let bs₀ := StrictLTLP.sUntil (.and A₀ noSw) (.and A₀ sw)
    let goodSw := StrictLTLP.or (.and γ₂ bs₁) (.and (.and (.not γ₂) (.not γ₁)) bs₀)
    let winSw := StrictLTLP.or (.and γ₂ bw₁) (.and (.and (.not γ₂) (.not γ₁)) bw₀)
    let swWin := StrictLTLP.or winSw (.and goodSw
      (.sUntil (.or noSw goodSw) (.and sw winSw)))
    let r₁ := StrictLTLP.or bw₁ (.sUntil (.and A₁ noSw) (.and (.and A₁ sw) swWin))
    let r₀ := StrictLTLP.or bw₀ (.sUntil (.and A₀ noSw) (.and (.and A₀ sw) swWin))
    satOpt b σ i (.sUntil α β) ↔
      satOpt b σ i (.or (.and trig r₁) (.and (.not trig) r₀)) := by
  classical
  intro γ A₁ A₀ B₁ B₀ trig sw noSw bw₁ bw₀ bs₁ bs₀ goodSw winSw swWin r₁ r₀
  have htrig : ∀ k, satOpt b σ k trig ↔ satOpt b σ (k + 1) γ := fun k => by
    simpa [trig, γ, satOpt_or, satOpt_and] using (satOpt_sSince_succ b σ k γ₁ γ₂).symm
  have hnoSw_iff : ∀ k, satOpt b σ k noSw ↔ satOpt b σ k γ₁ ∧ ¬ satOpt b σ k γ₂ := fun k => by
    simp [noSw, satOpt_and]
  have hsw_iff : ∀ k, satOpt b σ k sw ↔ satOpt b σ k γ₂ ∨ ¬ satOpt b σ k γ₁ := fun k => by
    simp [sw, satOpt_or]
  have hnot_noSw : ∀ k, ¬ satOpt b σ k noSw ↔ satOpt b σ k sw := fun k => by
    rw [hnoSw_iff, hsw_iff]; tauto
  have hA₁ : ∀ k, satOpt b σ k γ → (satOpt b σ k A₁ ↔ satOpt b σ k α) :=
    fun k hk => satOpt_substTop_top hk α
  have hA₀ : ∀ k, ¬ satOpt b σ k γ → (satOpt b σ k A₀ ↔ satOpt b σ k α) :=
    fun k hk => satOpt_substTop_bot hk α
  have hB₁ : ∀ k, satOpt b σ k γ → (satOpt b σ k B₁ ↔ satOpt b σ k β) :=
    fun k hk => satOpt_substTop_top hk β
  have hB₀ : ∀ k, ¬ satOpt b σ k γ → (satOpt b σ k B₀ ↔ satOpt b σ k β) :=
    fun k hk => satOpt_substTop_bot hk β
  have hwinSw_sound : ∀ x, satOpt b σ x sw → satOpt b σ x winSw →
      ∃ j, x < j ∧ Within b j ∧ satOpt b σ j β ∧ ∀ k, x < k → k < j → satOpt b σ k α := by
    intro x _ hw
    simp only [winSw, bw₁, bw₀, satOpt_or, satOpt_and, satOpt_sUntil] at hw
    rcases hw with ⟨hx₂, j, hxj, hjb, hjB, hmid⟩ | ⟨⟨hx₂, hx₁⟩, j, hxj, hjb, hjB, hmid⟩
    · have hq : satOpt b σ (x + 1) γ := (htrig x).1 ((satOpt_or ..).2 (Or.inl hx₂))
      have hconst : ∀ k, x < k → k ≤ j → satOpt b σ k γ := fun k h1 h2 =>
        (sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
          (hnoSw_iff t).1 (hmid t ht1 (by omega)).2).2 hq
      exact ⟨j, hxj, hjb, (hB₁ j (hconst j hxj le_rfl)).1 hjB,
        fun k h1 h2 => (hA₁ k (hconst k h1 (le_of_lt h2))).1 (hmid k h1 h2).1⟩
    · rw [satOpt_not] at hx₂ hx₁
      have hq : ¬ satOpt b σ (x + 1) γ := by
        rw [← htrig]; simp only [trig, satOpt_or, satOpt_and]; tauto
      have hconst : ∀ k, x < k → k ≤ j → ¬ satOpt b σ k γ := fun k h1 h2 => by
        rw [sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
          (hnoSw_iff t).1 (hmid t ht1 (by omega)).2]
        exact hq
      exact ⟨j, hxj, hjb, (hB₀ j (hconst j hxj le_rfl)).1 hjB,
        fun k h1 h2 => (hA₀ k (hconst k h1 (le_of_lt h2))).1 (hmid k h1 h2).1⟩
  have hgoodSw_sound : ∀ x, satOpt b σ x goodSw →
      ∃ x', x < x' ∧ Within b x' ∧ satOpt b σ x' sw ∧
        (∀ t, x < t → t < x' → satOpt b σ t noSw) ∧
        (∀ k, x < k → k ≤ x' → satOpt b σ k α) := by
    intro x hg
    simp only [goodSw, bs₁, bs₀, satOpt_or, satOpt_and, satOpt_sUntil] at hg
    rcases hg with ⟨hx₂, x', hxx', hx'b, ⟨hx'A, hx'sw⟩, hmid⟩ |
      ⟨⟨hx₂, hx₁⟩, x', hxx', hx'b, ⟨hx'A, hx'sw⟩, hmid⟩
    · have hq : satOpt b σ (x + 1) γ := (htrig x).1 ((satOpt_or ..).2 (Or.inl hx₂))
      have hconst : ∀ k, x < k → k ≤ x' → satOpt b σ k γ := fun k h1 h2 =>
        (sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
          (hnoSw_iff t).1 (hmid t ht1 (by omega)).2).2 hq
      refine ⟨x', hxx', hx'b, hx'sw, fun t ht1 ht2 => (hmid t ht1 ht2).2, fun k hk1 hk2 => ?_⟩
      rcases lt_or_eq_of_le hk2 with hlt | heq
      · exact (hA₁ k (hconst k hk1 hk2)).1 (hmid k hk1 hlt).1
      · rw [heq]; exact (hA₁ x' (hconst x' hxx' le_rfl)).1 hx'A
    · rw [satOpt_not] at hx₂ hx₁
      have hq : ¬ satOpt b σ (x + 1) γ := by
        rw [← htrig]; simp only [trig, satOpt_or, satOpt_and]; tauto
      have hconst : ∀ k, x < k → k ≤ x' → ¬ satOpt b σ k γ := fun k h1 h2 => by
        rw [sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
          (hnoSw_iff t).1 (hmid t ht1 (by omega)).2]
        exact hq
      refine ⟨x', hxx', hx'b, hx'sw, fun t ht1 ht2 => (hmid t ht1 ht2).2, fun k hk1 hk2 => ?_⟩
      rcases lt_or_eq_of_le hk2 with hlt | heq
      · exact (hA₀ k (hconst k hk1 hk2)).1 (hmid k hk1 hlt).1
      · rw [heq]; exact (hA₀ x' (hconst x' hxx' le_rfl)).1 hx'A
  have hswWin_sound : ∀ x, satOpt b σ x sw → satOpt b σ x swWin →
      ∃ j, x < j ∧ Within b j ∧ satOpt b σ j β ∧ ∀ k, x < k → k < j → satOpt b σ k α := by
    intro x hxsw hsw
    simp only [swWin, satOpt_or, satOpt_and, satOpt_sUntil] at hsw
    rcases hsw with hw | ⟨hg, xstar, hxxs, hxsb, ⟨hxssw, hxswin⟩, hmid⟩
    · exact hwinSw_sound x hxsw hw
    · have hchain : ∀ d y, y ≤ xstar → xstar - y = d → x ≤ y →
          satOpt b σ y sw → (y < xstar → satOpt b σ y goodSw) →
          ∀ k, y < k → k ≤ xstar → satOpt b σ k α := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro y hyxs hd hxy hysw hygood k hyk hkxs
          rcases lt_or_eq_of_le hyxs with hlt | rfl
          · obtain ⟨y', hyy', _, hy'sw, hno, hα⟩ := hgoodSw_sound y (hygood hlt)
            have hy'le : y' ≤ xstar := by
              by_contra hgt
              have hnoxs := hno xstar hlt (by omega)
              exact ((hnot_noSw xstar).2 hxssw) hnoxs
            rcases le_or_gt k y' with hky' | hy'k
            · exact hα k hyk hky'
            · refine ih (xstar - y') (by omega) y' hy'le rfl (by omega) hy'sw ?_ k hy'k hkxs
              intro hy'lt
              have hmidy' := hmid y' (by omega) hy'lt
              rcases hmidy' with hnoy' | hgy'
              · exact absurd hnoy' ((hnot_noSw y').2 hy'sw)
              · exact hgy'
          · omega
      obtain ⟨j, hxsj, hjb, hjβ, hα₂⟩ := hwinSw_sound xstar hxssw hxswin
      refine ⟨j, by omega, hjb, hjβ, fun k hxk hkj => ?_⟩
      rcases le_or_gt k xstar with hkxs | hxsk
      · exact hchain (xstar - x) x (le_of_lt hxxs) rfl le_rfl hxsw (fun _ => hg) k hxk hkxs
      · exact hα₂ k hxsk hkj
  constructor
  · rw [satOpt_sUntil]
    rintro ⟨j, hij, hjb, hjβ, hα⟩
    have hswWin_of_seg : ∀ d x, x < j → j - x = d → satOpt b σ x sw →
        (∀ k, x < k → k < j → satOpt b σ k α) → satOpt b σ x swWin := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro x hxj hd hxsw hαx
        by_cases hhas : ∃ y, x < y ∧ y < j ∧ satOpt b σ y sw
        · let y₀ := Nat.find hhas
          have hy₀ : x < y₀ ∧ y₀ < j ∧ satOpt b σ y₀ sw := Nat.find_spec hhas
          have hno : ∀ t, x < t → t < y₀ → satOpt b σ t noSw := fun t ht1 ht2 => by
            by_contra hnt
            have hle : y₀ ≤ t := Nat.find_min' hhas ⟨ht1, by omega, (hnot_noSw t).1 hnt⟩
            omega
          have hgoodx : satOpt b σ x goodSw := by
            simp only [goodSw, bs₁, bs₀, satOpt_or, satOpt_and, satOpt_not, satOpt_sUntil]
            by_cases hx₂ : satOpt b σ x γ₂
            · left
              have hq : satOpt b σ (x + 1) γ := (htrig x).1 ((satOpt_or ..).2 (Or.inl hx₂))
              have hconst : ∀ k, x < k → k ≤ y₀ → satOpt b σ k γ := fun k h1 h2 =>
                (sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
                  (hnoSw_iff t).1 (hno t ht1 (by omega))).2 hq
              refine ⟨hx₂, y₀, hy₀.1, within_of_lt hy₀.2.1 hjb,
                ⟨(hA₁ y₀ (hconst y₀ hy₀.1 le_rfl)).2 (hαx y₀ hy₀.1 hy₀.2.1), hy₀.2.2⟩,
                fun k hk1 hk2 => ⟨(hA₁ k (hconst k hk1 (le_of_lt hk2))).2 (hαx k hk1 (by omega)),
                  hno k hk1 hk2⟩⟩
            · have hx₁ : ¬ satOpt b σ x γ₁ := ((hsw_iff x).1 hxsw).resolve_left hx₂
              right
              have hq : ¬ satOpt b σ (x + 1) γ := by
                rw [← htrig]; simp only [trig, satOpt_or, satOpt_and]; tauto
              have hconst : ∀ k, x < k → k ≤ y₀ → ¬ satOpt b σ k γ := fun k h1 h2 => by
                rw [sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
                  (hnoSw_iff t).1 (hno t ht1 (by omega))]
                exact hq
              refine ⟨⟨hx₂, hx₁⟩, y₀, hy₀.1, within_of_lt hy₀.2.1 hjb,
                ⟨(hA₀ y₀ (hconst y₀ hy₀.1 le_rfl)).2 (hαx y₀ hy₀.1 hy₀.2.1), hy₀.2.2⟩,
                fun k hk1 hk2 => ⟨(hA₀ k (hconst k hk1 (le_of_lt hk2))).2 (hαx k hk1 (by omega)),
                  hno k hk1 hk2⟩⟩
          have hswy₀ := ih (j - y₀) (by omega) y₀ hy₀.2.1 rfl hy₀.2.2
            (fun k hk1 hk2 => hαx k (by omega) hk2)
          simp only [swWin, satOpt_or, satOpt_and, satOpt_sUntil] at hswy₀ ⊢
          right
          refine ⟨hgoodx, ?_⟩
          rcases hswy₀ with hwin₀ | ⟨hgood₀, xstar, hy₀xs, hxsb, hxsend, hmid₀⟩
          · exact ⟨y₀, hy₀.1, within_of_lt hy₀.2.1 hjb, ⟨hy₀.2.2, hwin₀⟩,
              fun k hk1 hk2 => Or.inl (hno k hk1 hk2)⟩
          · refine ⟨xstar, by omega, hxsb, hxsend, fun k hk1 hk2 => ?_⟩
            rcases lt_trichotomy k y₀ with hlt | rfl | hgt
            · exact Or.inl (hno k hk1 hlt)
            · exact Or.inr hgood₀
            · exact hmid₀ k hgt hk2
        · have hno : ∀ t, x < t → t < j → satOpt b σ t noSw := fun t ht1 ht2 => by
            by_contra hnt
            exact hhas ⟨t, ht1, ht2, (hnot_noSw t).1 hnt⟩
          simp only [swWin, winSw, bw₁, bw₀, satOpt_or, satOpt_and, satOpt_not, satOpt_sUntil]
          left
          by_cases hx₂ : satOpt b σ x γ₂
          · left
            have hq : satOpt b σ (x + 1) γ := (htrig x).1 ((satOpt_or ..).2 (Or.inl hx₂))
            have hconst : ∀ k, x < k → k ≤ j → satOpt b σ k γ := fun k h1 h2 =>
              (sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
                (hnoSw_iff t).1 (hno t ht1 (by omega))).2 hq
            exact ⟨hx₂, j, hxj, hjb, (hB₁ j (hconst j hxj le_rfl)).2 hjβ,
              fun k hk1 hk2 => ⟨(hA₁ k (hconst k hk1 (le_of_lt hk2))).2 (hαx k hk1 hk2),
                hno k hk1 hk2⟩⟩
          · have hx₁ : ¬ satOpt b σ x γ₁ := ((hsw_iff x).1 hxsw).resolve_left hx₂
            right
            have hq : ¬ satOpt b σ (x + 1) γ := by
              rw [← htrig]; simp only [trig, satOpt_or, satOpt_and]; tauto
            have hconst : ∀ k, x < k → k ≤ j → ¬ satOpt b σ k γ := fun k h1 h2 => by
              rw [sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
                (hnoSw_iff t).1 (hno t ht1 (by omega))]
              exact hq
            exact ⟨⟨hx₂, hx₁⟩, j, hxj, hjb, (hB₀ j (hconst j hxj le_rfl)).2 hjβ,
              fun k hk1 hk2 => ⟨(hA₀ k (hconst k hk1 (le_of_lt hk2))).2 (hαx k hk1 hk2),
                hno k hk1 hk2⟩⟩
    simp only [r₁, r₀, bw₁, bw₀, satOpt_or, satOpt_and, satOpt_not, satOpt_sUntil]
    by_cases ht : satOpt b σ i trig
    · left
      refine ⟨ht, ?_⟩
      have hq : satOpt b σ (i + 1) γ := (htrig i).1 ht
      by_cases hhas : ∃ x, i < x ∧ x < j ∧ satOpt b σ x sw
      · right
        let x₀ := Nat.find hhas
        have hx₀ : i < x₀ ∧ x₀ < j ∧ satOpt b σ x₀ sw := Nat.find_spec hhas
        have hno : ∀ t, i < t → t < x₀ → satOpt b σ t noSw := fun t ht1 ht2 => by
          by_contra hnt
          have hle : x₀ ≤ t := Nat.find_min' hhas ⟨ht1, by omega, (hnot_noSw t).1 hnt⟩
          omega
        have hconst : ∀ k, i < k → k ≤ x₀ → satOpt b σ k γ := fun k h1 h2 =>
          (sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hno t ht1 (by omega))).2 hq
        exact ⟨x₀, hx₀.1, within_of_lt hx₀.2.1 hjb,
          ⟨⟨(hA₁ x₀ (hconst x₀ hx₀.1 le_rfl)).2 (hα x₀ hx₀.1 hx₀.2.1), hx₀.2.2⟩,
            hswWin_of_seg (j - x₀) x₀ hx₀.2.1 rfl hx₀.2.2 fun k hk1 hk2 => hα k (by omega) hk2⟩,
          fun k hk1 hk2 => ⟨(hA₁ k (hconst k hk1 (le_of_lt hk2))).2 (hα k hk1 (by omega)),
            hno k hk1 hk2⟩⟩
      · left
        have hno : ∀ t, i < t → t < j → satOpt b σ t noSw := fun t ht1 ht2 => by
          by_contra hnt
          exact hhas ⟨t, ht1, ht2, (hnot_noSw t).1 hnt⟩
        have hconst : ∀ k, i < k → k ≤ j → satOpt b σ k γ := fun k h1 h2 =>
          (sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hno t ht1 (by omega))).2 hq
        exact ⟨j, hij, hjb, (hB₁ j (hconst j hij le_rfl)).2 hjβ,
          fun k hk1 hk2 => ⟨(hA₁ k (hconst k hk1 (le_of_lt hk2))).2 (hα k hk1 hk2),
            hno k hk1 hk2⟩⟩
    · right
      refine ⟨ht, ?_⟩
      have hq : ¬ satOpt b σ (i + 1) γ := fun h => ht ((htrig i).2 h)
      by_cases hhas : ∃ x, i < x ∧ x < j ∧ satOpt b σ x sw
      · right
        let x₀ := Nat.find hhas
        have hx₀ : i < x₀ ∧ x₀ < j ∧ satOpt b σ x₀ sw := Nat.find_spec hhas
        have hno : ∀ t, i < t → t < x₀ → satOpt b σ t noSw := fun t ht1 ht2 => by
          by_contra hnt
          have hle : x₀ ≤ t := Nat.find_min' hhas ⟨ht1, by omega, (hnot_noSw t).1 hnt⟩
          omega
        have hconst : ∀ k, i < k → k ≤ x₀ → ¬ satOpt b σ k γ := fun k h1 h2 => by
          rw [sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hno t ht1 (by omega))]
          exact hq
        exact ⟨x₀, hx₀.1, within_of_lt hx₀.2.1 hjb,
          ⟨⟨(hA₀ x₀ (hconst x₀ hx₀.1 le_rfl)).2 (hα x₀ hx₀.1 hx₀.2.1), hx₀.2.2⟩,
            hswWin_of_seg (j - x₀) x₀ hx₀.2.1 rfl hx₀.2.2 fun k hk1 hk2 => hα k (by omega) hk2⟩,
          fun k hk1 hk2 => ⟨(hA₀ k (hconst k hk1 (le_of_lt hk2))).2 (hα k hk1 (by omega)),
            hno k hk1 hk2⟩⟩
      · left
        have hno : ∀ t, i < t → t < j → satOpt b σ t noSw := fun t ht1 ht2 => by
          by_contra hnt
          exact hhas ⟨t, ht1, ht2, (hnot_noSw t).1 hnt⟩
        have hconst : ∀ k, i < k → k ≤ j → ¬ satOpt b σ k γ := fun k h1 h2 => by
          rw [sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hno t ht1 (by omega))]
          exact hq
        exact ⟨j, hij, hjb, (hB₀ j (hconst j hij le_rfl)).2 hjβ,
          fun k hk1 hk2 => ⟨(hA₀ k (hconst k hk1 (le_of_lt hk2))).2 (hα k hk1 hk2),
            hno k hk1 hk2⟩⟩
  · simp only [r₁, r₀, bw₁, bw₀, satOpt_or, satOpt_and, satOpt_not, satOpt_sUntil]
    rintro (⟨ht, hr₁⟩ | ⟨ht, hr₀⟩)
    · have hq : satOpt b σ (i + 1) γ := (htrig i).1 ht
      rcases hr₁ with ⟨j, hij, hjb, hjB, hmid⟩ | ⟨x₀, hix₀, _, ⟨⟨hx₀A, hx₀sw⟩, hx₀win⟩, hmid⟩
      · have hconst : ∀ k, i < k → k ≤ j → satOpt b σ k γ := fun k h1 h2 =>
          (sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hmid t ht1 (by omega)).2).2 hq
        exact ⟨j, hij, hjb, (hB₁ j (hconst j hij le_rfl)).1 hjB,
          fun k h1 h2 => (hA₁ k (hconst k h1 (le_of_lt h2))).1 (hmid k h1 h2).1⟩
      · have hconst : ∀ k, i < k → k ≤ x₀ → satOpt b σ k γ := fun k h1 h2 =>
          (sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hmid t ht1 (by omega)).2).2 hq
        obtain ⟨j, hx₀j, hjb, hjβ, hα₂⟩ := hswWin_sound x₀ hx₀sw hx₀win
        refine ⟨j, by omega, hjb, hjβ, fun k hk1 hk2 => ?_⟩
        rcases lt_trichotomy k x₀ with hlt | heq | hgt
        · exact (hA₁ k (hconst k hk1 (le_of_lt hlt))).1 (hmid k hk1 hlt).1
        · rw [heq]; exact (hA₁ x₀ (hconst x₀ hix₀ le_rfl)).1 hx₀A
        · exact hα₂ k hgt hk2
    · have hq : ¬ satOpt b σ (i + 1) γ := fun h => ht ((htrig i).2 h)
      rcases hr₀ with ⟨j, hij, hjb, hjB, hmid⟩ | ⟨x₀, hix₀, _, ⟨⟨hx₀A, hx₀sw⟩, hx₀win⟩, hmid⟩
      · have hconst : ∀ k, i < k → k ≤ j → ¬ satOpt b σ k γ := fun k h1 h2 => by
          rw [sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hmid t ht1 (by omega)).2]
          exact hq
        exact ⟨j, hij, hjb, (hB₀ j (hconst j hij le_rfl)).1 hjB,
          fun k h1 h2 => (hA₀ k (hconst k h1 (le_of_lt h2))).1 (hmid k h1 h2).1⟩
      · have hconst : ∀ k, i < k → k ≤ x₀ → ¬ satOpt b σ k γ := fun k h1 h2 => by
          rw [sSince_const_on_noSwitch b σ γ₁ γ₂ h1 fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hmid t ht1 (by omega)).2]
          exact hq
        obtain ⟨j, hx₀j, hjb, hjβ, hα₂⟩ := hswWin_sound x₀ hx₀sw hx₀win
        refine ⟨j, by omega, hjb, hjβ, fun k hk1 hk2 => ?_⟩
        rcases lt_trichotomy k x₀ with hlt | heq | hgt
        · exact (hA₀ k (hconst k hk1 (le_of_lt hlt))).1 (hmid k hk1 hlt).1
        · rw [heq]; exact (hA₀ x₀ (hconst x₀ hix₀ le_rfl)).1 hx₀A
        · exact hα₂ k hgt hk2

/-- Separation of `sUntil α β` for separated `α, β`, preserving `IsPosFutPast`. -/
private theorem separate_sUntil :
    ∀ n (α β : StrictLTLP AP), α.IsSeparated → β.IsSeparated →
      (α.sinceSet ∪ β.sinceSet).card ≤ n →
      ∃ ψ : StrictLTLP AP, ψ.IsSeparated ∧ ψ.sinceSet ⊆ α.sinceSet ∪ β.sinceSet ∧
        (α.IsPosFutPast → β.IsPosFutPast → ψ.IsPosFutPast) ∧ EquivOpt ψ (.sUntil α β) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α β hα hβ hcard
    set S := α.sinceSet ∪ β.sinceSet
    by_cases hS : S = ∅
    · have hαf : α.IsPureFuture := (sinceSet_eq_empty_iff α).1 (Finset.union_eq_empty.1 hS).1
      have hβf : β.IsPureFuture := (sinceSet_eq_empty_iff β).1 (Finset.union_eq_empty.1 hS).2
      refine ⟨.sUntil α β, isSeparated_sUntil_iff.2 ⟨hαf, hβf⟩, ?_,
        fun hpα hpβ => isPosFutPast_sUntil_iff.2 ⟨hpα, hpβ⟩, EquivOpt.refl _⟩
      simp [S]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
      obtain ⟨γ, hγS, hγmax⟩ := Finset.exists_max_image S size hne
      have hγspec : (∃ γ₁ γ₂, γ = StrictLTLP.sSince γ₁ γ₂) ∧ γ.IsPurePast := by
        rw [Finset.mem_union] at hγS
        rcases hγS with h | h
        · have s := mem_sinceSet_spec h; exact ⟨s.1, s.2.2 hα⟩
        · have s := mem_sinceSet_spec h; exact ⟨s.1, s.2.2 hβ⟩
      obtain ⟨⟨γ₁, γ₂, rfl⟩, hγp⟩ := hγspec
      have hγ₁p : γ₁.IsPurePast := (isPurePast_sSince_iff.1 hγp).1
      have hγ₂p : γ₂.IsPurePast := (isPurePast_sSince_iff.1 hγp).2
      have hγ₁sep : γ₁.IsSeparated := hγ₁p.isSeparated
      have hγ₂sep : γ₂.IsSeparated := hγ₂p.isSeparated
      have hγ₁pos : γ₁.IsPosFutPast := hγ₁p.isPosFutPast
      have hγ₂pos : γ₂.IsPosFutPast := hγ₂p.isPosFutPast
      set S' := S.erase (StrictLTLP.sSince γ₁ γ₂)
      have hS'card : S'.card < n :=
        lt_of_lt_of_le (Finset.card_erase_lt_of_mem hγS) hcard
      have hsub_γ : (StrictLTLP.sSince γ₁ γ₂).sinceSet ⊆ S := by
        intro x hx
        have hsub : ∀ φ : StrictLTLP AP, StrictLTLP.sSince γ₁ γ₂ ∈ φ.sinceSet →
            (StrictLTLP.sSince γ₁ γ₂).sinceSet ⊆ φ.sinceSet := by
          intro φ
          induction φ with
          | bot | top | atom _ => simp
          | not φ ihφ => simpa only [sinceSet_not] using ihφ
          | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ | sUntil φ₁ φ₂ ih₁ ih₂ =>
            intro hm
            simp only [sinceSet_or, sinceSet_and, sinceSet_sUntil, Finset.mem_union] at hm ⊢
            rcases hm with hm | hm
            · exact (ih₁ hm).trans Finset.subset_union_left
            · exact (ih₂ hm).trans Finset.subset_union_right
          | sSince φ₁ φ₂ ih₁ ih₂ =>
            intro hm
            rw [sinceSet_sSince] at hm
            simp only [Finset.mem_insert, Finset.mem_union] at hm
            rcases hm with heq | hm | hm
            · rw [heq]
            · rw [sinceSet_sSince φ₁ φ₂]
              exact (ih₁ hm).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
            · rw [sinceSet_sSince φ₁ φ₂]
              exact (ih₂ hm).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
        rw [Finset.mem_union] at hγS
        rcases hγS with h | h
        · exact Finset.mem_union_left _ (hsub α h hx)
        · exact Finset.mem_union_right _ (hsub β h hx)
      have hγ₁sub : γ₁.sinceSet ⊆ S' := by
        intro x hx
        refine Finset.mem_erase.2 ⟨?_, hsub_γ (by simp [hx])⟩
        rintro rfl
        have hs := (mem_sinceSet_spec hx).2.1
        simp only [size_sSince] at hs; omega
      have hγ₂sub : γ₂.sinceSet ⊆ S' := by
        intro x hx
        refine Finset.mem_erase.2 ⟨?_, hsub_γ (by simp [hx])⟩
        rintro rfl
        have hs := (mem_sinceSet_spec hx).2.1
        simp only [size_sSince] at hs; omega
      let A₁ := substTop (StrictLTLP.sSince γ₁ γ₂) top α
      let A₀ := substTop (StrictLTLP.sSince γ₁ γ₂) bot α
      let B₁ := substTop (StrictLTLP.sSince γ₁ γ₂) top β
      let B₀ := substTop (StrictLTLP.sSince γ₁ γ₂) bot β
      have hA₁sub : A₁.sinceSet ⊆ S' :=
        (sinceSet_substTop_subset (Or.inl rfl) hα fun x hx =>
          hγmax x (Finset.mem_union_left _ hx)).trans
          (Finset.erase_subset_erase _ Finset.subset_union_left)
      have hA₀sub : A₀.sinceSet ⊆ S' :=
        (sinceSet_substTop_subset (Or.inr rfl) hα fun x hx =>
          hγmax x (Finset.mem_union_left _ hx)).trans
          (Finset.erase_subset_erase _ Finset.subset_union_left)
      have hB₁sub : B₁.sinceSet ⊆ S' :=
        (sinceSet_substTop_subset (Or.inl rfl) hβ fun x hx =>
          hγmax x (Finset.mem_union_right _ hx)).trans
          (Finset.erase_subset_erase _ Finset.subset_union_right)
      have hB₀sub : B₀.sinceSet ⊆ S' :=
        (sinceSet_substTop_subset (Or.inr rfl) hβ fun x hx =>
          hγmax x (Finset.mem_union_right _ hx)).trans
          (Finset.erase_subset_erase _ Finset.subset_union_right)
      have hA₁sep : A₁.IsSeparated := isSeparated_substTop_const (Or.inl rfl) hα
      have hA₀sep : A₀.IsSeparated := isSeparated_substTop_const (Or.inr rfl) hα
      have hB₁sep : B₁.IsSeparated := isSeparated_substTop_const (Or.inl rfl) hβ
      have hB₀sep : B₀.IsSeparated := isSeparated_substTop_const (Or.inr rfl) hβ
      have callIH : ∀ u v : StrictLTLP AP, u.IsSeparated → v.IsSeparated →
          u.sinceSet ⊆ S' → v.sinceSet ⊆ S' →
          ∃ w : StrictLTLP AP, w.IsSeparated ∧ w.sinceSet ⊆ S' ∧
            (u.IsPosFutPast → v.IsPosFutPast → w.IsPosFutPast) ∧ EquivOpt w (.sUntil u v) := by
        intro u v hu hv hus hvs
        have hsub : u.sinceSet ∪ v.sinceSet ⊆ S' := Finset.union_subset hus hvs
        obtain ⟨w, hwsep, hwsub, hwpos, hweq⟩ :=
          ih S'.card hS'card u v hu hv (Finset.card_le_card hsub)
        exact ⟨w, hwsep, hwsub.trans hsub, hwpos, hweq⟩
      let sw := StrictLTLP.or γ₂ (.not γ₁)
      let noSw := StrictLTLP.and γ₁ (.not γ₂)
      have hsw_sep : sw.IsSeparated :=
        isSeparated_or_iff.2 ⟨hγ₂sep, isSeparated_not_iff.2 hγ₁sep⟩
      have hnoSw_sep : noSw.IsSeparated :=
        isSeparated_and_iff.2 ⟨hγ₁sep, isSeparated_not_iff.2 hγ₂sep⟩
      have hsw_sub : sw.sinceSet ⊆ S' := by
        simp only [sw, sinceSet_or, sinceSet_not]; exact Finset.union_subset hγ₂sub hγ₁sub
      have hnoSw_sub : noSw.sinceSet ⊆ S' := by
        simp only [noSw, sinceSet_and, sinceSet_not]; exact Finset.union_subset hγ₁sub hγ₂sub
      have hsw_pos : sw.IsPosFutPast :=
        isPosFutPast_or_iff.2 ⟨hγ₂pos, isPosFutPast_not_iff.2 hγ₁p⟩
      have hnoSw_pos : noSw.IsPosFutPast :=
        isPosFutPast_and_iff.2 ⟨hγ₁pos, isPosFutPast_not_iff.2 hγ₂p⟩
      obtain ⟨bw₁, hbw₁s, hbw₁sub, hbw₁p, hbw₁e⟩ :=
        callIH (.and A₁ noSw) B₁ (isSeparated_and_iff.2 ⟨hA₁sep, hnoSw_sep⟩) hB₁sep
          (by rw [sinceSet_and]; exact Finset.union_subset hA₁sub hnoSw_sub) hB₁sub
      obtain ⟨bw₀, hbw₀s, hbw₀sub, hbw₀p, hbw₀e⟩ :=
        callIH (.and A₀ noSw) B₀ (isSeparated_and_iff.2 ⟨hA₀sep, hnoSw_sep⟩) hB₀sep
          (by rw [sinceSet_and]; exact Finset.union_subset hA₀sub hnoSw_sub) hB₀sub
      obtain ⟨bs₁, hbs₁s, hbs₁sub, hbs₁p, hbs₁e⟩ :=
        callIH (.and A₁ noSw) (.and A₁ sw)
          (isSeparated_and_iff.2 ⟨hA₁sep, hnoSw_sep⟩) (isSeparated_and_iff.2 ⟨hA₁sep, hsw_sep⟩)
          (by rw [sinceSet_and]; exact Finset.union_subset hA₁sub hnoSw_sub)
          (by rw [sinceSet_and]; exact Finset.union_subset hA₁sub hsw_sub)
      obtain ⟨bs₀, hbs₀s, hbs₀sub, hbs₀p, hbs₀e⟩ :=
        callIH (.and A₀ noSw) (.and A₀ sw)
          (isSeparated_and_iff.2 ⟨hA₀sep, hnoSw_sep⟩) (isSeparated_and_iff.2 ⟨hA₀sep, hsw_sep⟩)
          (by rw [sinceSet_and]; exact Finset.union_subset hA₀sub hnoSw_sub)
          (by rw [sinceSet_and]; exact Finset.union_subset hA₀sub hsw_sub)
      let goodSw' := StrictLTLP.or (.and γ₂ bs₁) (.and (.and (.not γ₂) (.not γ₁)) bs₀)
      let winSw' := StrictLTLP.or (.and γ₂ bw₁) (.and (.and (.not γ₂) (.not γ₁)) bw₀)
      have hgood_sep : goodSw'.IsSeparated :=
        isSeparated_or_iff.2 ⟨isSeparated_and_iff.2 ⟨hγ₂sep, hbs₁s⟩,
          isSeparated_and_iff.2 ⟨isSeparated_and_iff.2
            ⟨isSeparated_not_iff.2 hγ₂sep, isSeparated_not_iff.2 hγ₁sep⟩, hbs₀s⟩⟩
      have hwin_sep : winSw'.IsSeparated :=
        isSeparated_or_iff.2 ⟨isSeparated_and_iff.2 ⟨hγ₂sep, hbw₁s⟩,
          isSeparated_and_iff.2 ⟨isSeparated_and_iff.2
            ⟨isSeparated_not_iff.2 hγ₂sep, isSeparated_not_iff.2 hγ₁sep⟩, hbw₀s⟩⟩
      have hgood_sub : goodSw'.sinceSet ⊆ S' := by
        simp only [goodSw', sinceSet_or, sinceSet_and, sinceSet_not]
        exact Finset.union_subset (Finset.union_subset hγ₂sub hbs₁sub)
          (Finset.union_subset (Finset.union_subset hγ₂sub hγ₁sub) hbs₀sub)
      have hwin_sub : winSw'.sinceSet ⊆ S' := by
        simp only [winSw', sinceSet_or, sinceSet_and, sinceSet_not]
        exact Finset.union_subset (Finset.union_subset hγ₂sub hbw₁sub)
          (Finset.union_subset (Finset.union_subset hγ₂sub hγ₁sub) hbw₀sub)
      obtain ⟨swUntil, hswUs, hswUsub, hswUp, hswUe⟩ :=
        callIH (.or noSw goodSw') (.and sw winSw')
          (isSeparated_or_iff.2 ⟨hnoSw_sep, hgood_sep⟩) (isSeparated_and_iff.2 ⟨hsw_sep, hwin_sep⟩)
          (by rw [sinceSet_or]; exact Finset.union_subset hnoSw_sub hgood_sub)
          (by rw [sinceSet_and]; exact Finset.union_subset hsw_sub hwin_sub)
      let swWin' := StrictLTLP.or winSw' (.and goodSw' swUntil)
      have hswWin_sep : swWin'.IsSeparated :=
        isSeparated_or_iff.2 ⟨hwin_sep, isSeparated_and_iff.2 ⟨hgood_sep, hswUs⟩⟩
      have hswWin_sub : swWin'.sinceSet ⊆ S' := by
        simp only [swWin', sinceSet_or, sinceSet_and]
        exact Finset.union_subset hwin_sub (Finset.union_subset hgood_sub hswUsub)
      obtain ⟨r₁Tail, hr₁Ts, hr₁Tsub, hr₁Tp, hr₁Te⟩ :=
        callIH (.and A₁ noSw) (.and (.and A₁ sw) swWin')
          (isSeparated_and_iff.2 ⟨hA₁sep, hnoSw_sep⟩)
          (isSeparated_and_iff.2 ⟨isSeparated_and_iff.2 ⟨hA₁sep, hsw_sep⟩, hswWin_sep⟩)
          (by rw [sinceSet_and]; exact Finset.union_subset hA₁sub hnoSw_sub)
          (by simp only [sinceSet_and]
              exact Finset.union_subset (Finset.union_subset hA₁sub hsw_sub) hswWin_sub)
      obtain ⟨r₀Tail, hr₀Ts, hr₀Tsub, hr₀Tp, hr₀Te⟩ :=
        callIH (.and A₀ noSw) (.and (.and A₀ sw) swWin')
          (isSeparated_and_iff.2 ⟨hA₀sep, hnoSw_sep⟩)
          (isSeparated_and_iff.2 ⟨isSeparated_and_iff.2 ⟨hA₀sep, hsw_sep⟩, hswWin_sep⟩)
          (by rw [sinceSet_and]; exact Finset.union_subset hA₀sub hnoSw_sub)
          (by simp only [sinceSet_and]
              exact Finset.union_subset (Finset.union_subset hA₀sub hsw_sub) hswWin_sub)
      let trig := StrictLTLP.or γ₂ (.and γ₁ (.sSince γ₁ γ₂))
      let res := StrictLTLP.or (.and trig (.or bw₁ r₁Tail)) (.and (.not trig) (.or bw₀ r₀Tail))
      have htrig_p : trig.IsPurePast :=
        isPurePast_or_iff.2 ⟨hγ₂p, isPurePast_and_iff.2 ⟨hγ₁p, hγp⟩⟩
      have htrig_sub : trig.sinceSet ⊆ S := by
        simp only [trig, sinceSet_or, sinceSet_and]
        exact Finset.union_subset (hγ₂sub.trans (Finset.erase_subset _ _))
          (Finset.union_subset (hγ₁sub.trans (Finset.erase_subset _ _)) hsub_γ)
      refine ⟨res, ?_, ?_, ?_, ?_⟩
      · exact isSeparated_or_iff.2
          ⟨isSeparated_and_iff.2 ⟨htrig_p.isSeparated, isSeparated_or_iff.2 ⟨hbw₁s, hr₁Ts⟩⟩,
           isSeparated_and_iff.2 ⟨isSeparated_not_iff.2 htrig_p.isSeparated,
             isSeparated_or_iff.2 ⟨hbw₀s, hr₀Ts⟩⟩⟩
      · simp only [res, sinceSet_or, sinceSet_and, sinceSet_not]
        exact Finset.union_subset
          (Finset.union_subset htrig_sub
            ((Finset.union_subset hbw₁sub hr₁Tsub).trans (Finset.erase_subset _ _)))
          (Finset.union_subset htrig_sub
            ((Finset.union_subset hbw₀sub hr₀Tsub).trans (Finset.erase_subset _ _)))
      · intro hpα hpβ
        have hA₁p : A₁.IsPosFutPast := isPosFutPast_substTop_const (Or.inl rfl) hpα
        have hA₀p : A₀.IsPosFutPast := isPosFutPast_substTop_const (Or.inr rfl) hpα
        have hB₁p : B₁.IsPosFutPast := isPosFutPast_substTop_const (Or.inl rfl) hpβ
        have hB₀p : B₀.IsPosFutPast := isPosFutPast_substTop_const (Or.inr rfl) hpβ
        have hbw₁p' := hbw₁p (isPosFutPast_and_iff.2 ⟨hA₁p, hnoSw_pos⟩) hB₁p
        have hbw₀p' := hbw₀p (isPosFutPast_and_iff.2 ⟨hA₀p, hnoSw_pos⟩) hB₀p
        have hbs₁p' := hbs₁p (isPosFutPast_and_iff.2 ⟨hA₁p, hnoSw_pos⟩)
          (isPosFutPast_and_iff.2 ⟨hA₁p, hsw_pos⟩)
        have hbs₀p' := hbs₀p (isPosFutPast_and_iff.2 ⟨hA₀p, hnoSw_pos⟩)
          (isPosFutPast_and_iff.2 ⟨hA₀p, hsw_pos⟩)
        have hgood_p : goodSw'.IsPosFutPast :=
          isPosFutPast_or_iff.2 ⟨isPosFutPast_and_iff.2 ⟨hγ₂pos, hbs₁p'⟩,
            isPosFutPast_and_iff.2 ⟨isPosFutPast_and_iff.2
              ⟨isPosFutPast_not_iff.2 hγ₂p, isPosFutPast_not_iff.2 hγ₁p⟩, hbs₀p'⟩⟩
        have hwin_p : winSw'.IsPosFutPast :=
          isPosFutPast_or_iff.2 ⟨isPosFutPast_and_iff.2 ⟨hγ₂pos, hbw₁p'⟩,
            isPosFutPast_and_iff.2 ⟨isPosFutPast_and_iff.2
              ⟨isPosFutPast_not_iff.2 hγ₂p, isPosFutPast_not_iff.2 hγ₁p⟩, hbw₀p'⟩⟩
        have hswUp' := hswUp (isPosFutPast_or_iff.2 ⟨hnoSw_pos, hgood_p⟩)
          (isPosFutPast_and_iff.2 ⟨hsw_pos, hwin_p⟩)
        have hswWin_p : swWin'.IsPosFutPast :=
          isPosFutPast_or_iff.2 ⟨hwin_p, isPosFutPast_and_iff.2 ⟨hgood_p, hswUp'⟩⟩
        have hr₁Tp' := hr₁Tp (isPosFutPast_and_iff.2 ⟨hA₁p, hnoSw_pos⟩)
          (isPosFutPast_and_iff.2 ⟨isPosFutPast_and_iff.2 ⟨hA₁p, hsw_pos⟩, hswWin_p⟩)
        have hr₀Tp' := hr₀Tp (isPosFutPast_and_iff.2 ⟨hA₀p, hnoSw_pos⟩)
          (isPosFutPast_and_iff.2 ⟨isPosFutPast_and_iff.2 ⟨hA₀p, hsw_pos⟩, hswWin_p⟩)
        exact isPosFutPast_or_iff.2
          ⟨isPosFutPast_and_iff.2 ⟨htrig_p.isPosFutPast, isPosFutPast_or_iff.2 ⟨hbw₁p', hr₁Tp'⟩⟩,
           isPosFutPast_and_iff.2 ⟨isPosFutPast_not_iff.2 htrig_p,
             isPosFutPast_or_iff.2 ⟨hbw₀p', hr₀Tp'⟩⟩⟩
      · have hgood_eq : EquivOpt goodSw'
            (.or (.and γ₂ (.sUntil (.and A₁ noSw) (.and A₁ sw)))
              (.and (.and (.not γ₂) (.not γ₁)) (.sUntil (.and A₀ noSw) (.and A₀ sw)))) :=
          EquivOpt.or (EquivOpt.and (EquivOpt.refl _) hbs₁e)
            (EquivOpt.and (EquivOpt.refl _) hbs₀e)
        have hwin_eq : EquivOpt winSw'
            (.or (.and γ₂ (.sUntil (.and A₁ noSw) B₁))
              (.and (.and (.not γ₂) (.not γ₁)) (.sUntil (.and A₀ noSw) B₀))) :=
          EquivOpt.or (EquivOpt.and (EquivOpt.refl _) hbw₁e)
            (EquivOpt.and (EquivOpt.refl _) hbw₀e)
        have hswU_eq := hswUe.trans
          (EquivOpt.sUntil (EquivOpt.or (EquivOpt.refl _) hgood_eq)
            (EquivOpt.and (EquivOpt.refl _) hwin_eq))
        have hswWin_eq := EquivOpt.or hwin_eq (EquivOpt.and hgood_eq hswU_eq)
        have hr₁_eq := EquivOpt.or hbw₁e
          (hr₁Te.trans (EquivOpt.sUntil (EquivOpt.refl _)
            (EquivOpt.and (EquivOpt.refl _) hswWin_eq)))
        have hr₀_eq := EquivOpt.or hbw₀e
          (hr₀Te.trans (EquivOpt.sUntil (EquivOpt.refl _)
            (EquivOpt.and (EquivOpt.refl _) hswWin_eq)))
        have hres_eq := EquivOpt.or (EquivOpt.and (EquivOpt.refl trig) hr₁_eq)
          (EquivOpt.and (EquivOpt.refl trig.not) hr₀_eq)
        exact EquivOpt.of_iff fun b σ i hi =>
          (hres_eq.apply b σ i hi).trans (satOpt_sUntil_twoState b σ i α β γ₁ γ₂).symm

/-- Dual 2-state reset-monoid equivalence for eliminating a single `sUntil γ₁ γ₂` from
`sSince α β` at any in-bounds position `i`. -/
private theorem satOpt_sSince_twoState {b : Option ℕ} (σ : ωSequence (Set AP)) {i : ℕ}
    (hib : Within b i) (α β γ₁ γ₂ : StrictLTLP AP) :
    let γ := StrictLTLP.sUntil γ₁ γ₂
    let A₁ := substTop γ top α
    let A₀ := substTop γ bot α
    let B₁ := substTop γ top β
    let B₀ := substTop γ bot β
    let trig := StrictLTLP.or γ₂ (.and γ₁ γ)
    let sw := StrictLTLP.or γ₂ (.not γ₁)
    let noSw := StrictLTLP.and γ₁ (.not γ₂)
    let bw₁ := StrictLTLP.sSince (.and A₁ noSw) B₁
    let bw₀ := StrictLTLP.sSince (.and A₀ noSw) B₀
    let bs₁ := StrictLTLP.sSince (.and A₁ noSw) (.and A₁ sw)
    let bs₀ := StrictLTLP.sSince (.and A₀ noSw) (.and A₀ sw)
    let goodSw := StrictLTLP.or (.and γ₂ bs₁) (.and (.and (.not γ₂) (.not γ₁)) bs₀)
    let winSw := StrictLTLP.or (.and γ₂ bw₁) (.and (.and (.not γ₂) (.not γ₁)) bw₀)
    let swWin := StrictLTLP.or winSw (.and goodSw
      (.sSince (.or noSw goodSw) (.and sw winSw)))
    let r₁ := StrictLTLP.or bw₁ (.sSince (.and A₁ noSw) (.and (.and A₁ sw) swWin))
    let r₀ := StrictLTLP.or bw₀ (.sSince (.and A₀ noSw) (.and (.and A₀ sw) swWin))
    satOpt b σ i (.sSince α β) ↔
      satOpt b σ i (.or (.and trig r₁) (.and (.not trig) r₀)) := by
  classical
  intro γ A₁ A₀ B₁ B₀ trig sw noSw bw₁ bw₀ bs₁ bs₀ goodSw winSw swWin r₁ r₀
  have htrig : ∀ k, 0 < k → Within b k → (satOpt b σ k trig ↔ satOpt b σ (k - 1) γ) := by
    intro k hk hkb
    have := satOpt_sUntil_pred σ (k := k - 1) (by rwa [show k - 1 + 1 = k by omega]) γ₁ γ₂
    simpa [trig, γ, satOpt_or, satOpt_and, show k - 1 + 1 = k by omega] using this.symm
  have hnoSw_iff : ∀ k, satOpt b σ k noSw ↔ satOpt b σ k γ₁ ∧ ¬ satOpt b σ k γ₂ := fun k => by
    simp [noSw, satOpt_and]
  have hsw_iff : ∀ k, satOpt b σ k sw ↔ satOpt b σ k γ₂ ∨ ¬ satOpt b σ k γ₁ := fun k => by
    simp [sw, satOpt_or]
  have hnot_noSw : ∀ k, ¬ satOpt b σ k noSw ↔ satOpt b σ k sw := fun k => by
    rw [hnoSw_iff, hsw_iff]; tauto
  have hA₁ : ∀ k, satOpt b σ k γ → (satOpt b σ k A₁ ↔ satOpt b σ k α) :=
    fun k hk => satOpt_substTop_top hk α
  have hA₀ : ∀ k, ¬ satOpt b σ k γ → (satOpt b σ k A₀ ↔ satOpt b σ k α) :=
    fun k hk => satOpt_substTop_bot hk α
  have hB₁ : ∀ k, satOpt b σ k γ → (satOpt b σ k B₁ ↔ satOpt b σ k β) :=
    fun k hk => satOpt_substTop_top hk β
  have hB₀ : ∀ k, ¬ satOpt b σ k γ → (satOpt b σ k B₀ ↔ satOpt b σ k β) :=
    fun k hk => satOpt_substTop_bot hk β
  have hwinSw_sound : ∀ x, Within b x → satOpt b σ x sw → satOpt b σ x winSw →
      ∃ j, j < x ∧ satOpt b σ j β ∧ ∀ k, j < k → k < x → satOpt b σ k α := by
    intro x hxb _ hw
    simp only [winSw, bw₁, bw₀, satOpt_or, satOpt_and, satOpt_sSince] at hw
    rcases hw with ⟨hx₂, j, hjx, hjB, hmid⟩ | ⟨⟨hx₂, hx₁⟩, j, hjx, hjB, hmid⟩
    · have hq : satOpt b σ (x - 1) γ :=
        (htrig x (by omega) hxb).1 ((satOpt_or ..).2 (Or.inl hx₂))
      have hconst : ∀ k, j ≤ k → k < x → satOpt b σ k γ := fun k h1 h2 =>
        (sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hxb fun t ht1 ht2 =>
          (hnoSw_iff t).1 (hmid t (by omega) ht2).2).2 hq
      exact ⟨j, hjx, (hB₁ j (hconst j le_rfl hjx)).1 hjB,
        fun k h1 h2 => (hA₁ k (hconst k (le_of_lt h1) h2)).1 (hmid k h1 h2).1⟩
    · rw [satOpt_not] at hx₂ hx₁
      have hq : ¬ satOpt b σ (x - 1) γ := by
        rw [← htrig x (by omega) hxb]; simp only [trig, satOpt_or, satOpt_and]; tauto
      have hconst : ∀ k, j ≤ k → k < x → ¬ satOpt b σ k γ := fun k h1 h2 => by
        rw [sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hxb fun t ht1 ht2 =>
          (hnoSw_iff t).1 (hmid t (by omega) ht2).2]
        exact hq
      exact ⟨j, hjx, (hB₀ j (hconst j le_rfl hjx)).1 hjB,
        fun k h1 h2 => (hA₀ k (hconst k (le_of_lt h1) h2)).1 (hmid k h1 h2).1⟩
  have hgoodSw_sound : ∀ x, Within b x → satOpt b σ x goodSw →
      ∃ x', x' < x ∧ satOpt b σ x' sw ∧
        (∀ t, x' < t → t < x → satOpt b σ t noSw) ∧
        (∀ k, x' ≤ k → k < x → satOpt b σ k α) := by
    intro x hxb hg
    simp only [goodSw, bs₁, bs₀, satOpt_or, satOpt_and, satOpt_sSince] at hg
    rcases hg with ⟨hx₂, x', hx'x, ⟨hx'A, hx'sw⟩, hmid⟩ |
      ⟨⟨hx₂, hx₁⟩, x', hx'x, ⟨hx'A, hx'sw⟩, hmid⟩
    · have hq : satOpt b σ (x - 1) γ :=
        (htrig x (by omega) hxb).1 ((satOpt_or ..).2 (Or.inl hx₂))
      have hconst : ∀ k, x' ≤ k → k < x → satOpt b σ k γ := fun k h1 h2 =>
        (sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hxb fun t ht1 ht2 =>
          (hnoSw_iff t).1 (hmid t (by omega) ht2).2).2 hq
      refine ⟨x', hx'x, hx'sw, fun t ht1 ht2 => (hmid t ht1 ht2).2, fun k hk1 hk2 => ?_⟩
      rcases lt_or_eq_of_le hk1 with hlt | heq
      · exact (hA₁ k (hconst k hk1 hk2)).1 (hmid k hlt hk2).1
      · rw [← heq]; exact (hA₁ x' (hconst x' le_rfl hx'x)).1 hx'A
    · rw [satOpt_not] at hx₂ hx₁
      have hq : ¬ satOpt b σ (x - 1) γ := by
        rw [← htrig x (by omega) hxb]; simp only [trig, satOpt_or, satOpt_and]; tauto
      have hconst : ∀ k, x' ≤ k → k < x → ¬ satOpt b σ k γ := fun k h1 h2 => by
        rw [sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hxb fun t ht1 ht2 =>
          (hnoSw_iff t).1 (hmid t (by omega) ht2).2]
        exact hq
      refine ⟨x', hx'x, hx'sw, fun t ht1 ht2 => (hmid t ht1 ht2).2, fun k hk1 hk2 => ?_⟩
      rcases lt_or_eq_of_le hk1 with hlt | heq
      · exact (hA₀ k (hconst k hk1 hk2)).1 (hmid k hlt hk2).1
      · rw [← heq]; exact (hA₀ x' (hconst x' le_rfl hx'x)).1 hx'A
  have hswWin_sound : ∀ x, Within b x → satOpt b σ x sw → satOpt b σ x swWin →
      ∃ j, j < x ∧ satOpt b σ j β ∧ ∀ k, j < k → k < x → satOpt b σ k α := by
    intro x hxb hxsw hsw
    simp only [swWin, satOpt_or, satOpt_and, satOpt_sSince] at hsw
    rcases hsw with hw | ⟨hg, xstar, hxsx, ⟨hxssw, hxswin⟩, hmid⟩
    · exact hwinSw_sound x hxb hxsw hw
    · have hchain : ∀ d y, xstar ≤ y → y - xstar = d → y ≤ x →
          satOpt b σ y sw → (xstar < y → satOpt b σ y goodSw) →
          ∀ k, xstar ≤ k → k < y → satOpt b σ k α := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro y hxsy hd hyx hysw hygood k hxsk hky
          rcases lt_or_eq_of_le hxsy with hlt | rfl
          · obtain ⟨y', hy'y, hy'sw, hno, hα⟩ := hgoodSw_sound y (within_of_le hyx hxb) (hygood hlt)
            have hxsle : xstar ≤ y' := by
              by_contra hgt
              have hnoxs := hno xstar (by omega) hlt
              exact ((hnot_noSw xstar).2 hxssw) hnoxs
            rcases le_or_gt y' k with hy'k | hky'
            · exact hα k hy'k hky
            · refine ih (y' - xstar) (by omega) y' hxsle rfl (by omega) hy'sw ?_ k hxsk hky'
              intro hxsy'
              have hmidy' := hmid y' hxsy' (by omega)
              rcases hmidy' with hnoy' | hgy'
              · exact absurd hnoy' ((hnot_noSw y').2 hy'sw)
              · exact hgy'
          · omega
      obtain ⟨j, hjxs, hjβ, hα₂⟩ := hwinSw_sound xstar (within_of_lt hxsx hxb) hxssw hxswin
      refine ⟨j, by omega, hjβ, fun k hjk hkx => ?_⟩
      rcases le_or_gt xstar k with hxsk | hkxs
      · exact hchain (x - xstar) x (le_of_lt hxsx) rfl le_rfl hxsw (fun _ => hg) k hxsk hkx
      · exact hα₂ k hjk hkxs
  constructor
  · rw [satOpt_sSince]
    rintro ⟨j, hji, hjβ, hα⟩
    have hswWin_of_seg : ∀ d x, j < x → x - j = d → x ≤ i → satOpt b σ x sw →
        (∀ k, j < k → k < x → satOpt b σ k α) → satOpt b σ x swWin := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro x hjx hd hxi hxsw hαx
        have hxb : Within b x := within_of_le hxi hib
        by_cases hhas : ∃ c, c < x - j - 1 ∧ satOpt b σ (x - 1 - c) sw
        · let c₀ := Nat.find hhas
          have hc₀ : c₀ < x - j - 1 ∧ satOpt b σ (x - 1 - c₀) sw := Nat.find_spec hhas
          let y₀ := x - 1 - c₀
          have hy₀ : j < y₀ ∧ y₀ < x ∧ satOpt b σ y₀ sw := ⟨by omega, by omega, hc₀.2⟩
          have hno : ∀ t, y₀ < t → t < x → satOpt b σ t noSw := fun t ht1 ht2 => by
            by_contra hnt
            have hsw_t : satOpt b σ (x - 1 - (x - 1 - t)) sw := by
              rw [show x - 1 - (x - 1 - t) = t by omega]; exact (hnot_noSw t).1 hnt
            have hle : c₀ ≤ x - 1 - t := Nat.find_min' hhas ⟨by omega, hsw_t⟩
            omega
          have hgoodx : satOpt b σ x goodSw := by
            simp only [goodSw, bs₁, bs₀, satOpt_or, satOpt_and, satOpt_not, satOpt_sSince]
            by_cases hx₂ : satOpt b σ x γ₂
            · left
              have hq : satOpt b σ (x - 1) γ :=
        (htrig x (by omega) hxb).1 ((satOpt_or ..).2 (Or.inl hx₂))
              have hconst : ∀ k, y₀ ≤ k → k < x → satOpt b σ k γ := fun k h1 h2 =>
                (sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hxb fun t ht1 ht2 =>
                  (hnoSw_iff t).1 (hno t (by omega) ht2)).2 hq
              refine ⟨hx₂, y₀, hy₀.2.1,
                ⟨(hA₁ y₀ (hconst y₀ le_rfl hy₀.2.1)).2 (hαx y₀ hy₀.1 hy₀.2.1), hy₀.2.2⟩,
                fun k hk1 hk2 => ⟨(hA₁ k (hconst k (le_of_lt hk1) hk2)).2 (hαx k (by omega) hk2),
                  hno k hk1 hk2⟩⟩
            · have hx₁ : ¬ satOpt b σ x γ₁ := ((hsw_iff x).1 hxsw).resolve_left hx₂
              right
              have hq : ¬ satOpt b σ (x - 1) γ := by
                rw [← htrig x (by omega) hxb]; simp only [trig, satOpt_or, satOpt_and]; tauto
              have hconst : ∀ k, y₀ ≤ k → k < x → ¬ satOpt b σ k γ := fun k h1 h2 => by
                rw [sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hxb fun t ht1 ht2 =>
                  (hnoSw_iff t).1 (hno t (by omega) ht2)]
                exact hq
              refine ⟨⟨hx₂, hx₁⟩, y₀, hy₀.2.1,
                ⟨(hA₀ y₀ (hconst y₀ le_rfl hy₀.2.1)).2 (hαx y₀ hy₀.1 hy₀.2.1), hy₀.2.2⟩,
                fun k hk1 hk2 => ⟨(hA₀ k (hconst k (le_of_lt hk1) hk2)).2 (hαx k (by omega) hk2),
                  hno k hk1 hk2⟩⟩
          have hswy₀ := ih (y₀ - j) (by omega) y₀ hy₀.1 rfl (by omega) hy₀.2.2
            (fun k hk1 hk2 => hαx k hk1 (by omega))
          simp only [swWin, satOpt_or, satOpt_and, satOpt_sSince] at hswy₀ ⊢
          right
          refine ⟨hgoodx, ?_⟩
          rcases hswy₀ with hwin₀ | ⟨hgood₀, xstar, hxsy₀, hxsend, hmid₀⟩
          · exact ⟨y₀, hy₀.2.1, ⟨hy₀.2.2, hwin₀⟩, fun k hk1 hk2 => Or.inl (hno k hk1 hk2)⟩
          · refine ⟨xstar, by omega, hxsend, fun k hk1 hk2 => ?_⟩
            rcases lt_trichotomy k y₀ with hlt | rfl | hgt
            · exact hmid₀ k hk1 hlt
            · exact Or.inr hgood₀
            · exact Or.inl (hno k hgt hk2)
        · have hno : ∀ t, j < t → t < x → satOpt b σ t noSw := fun t ht1 ht2 => by
            by_contra hnt
            exact hhas ⟨x - 1 - t, by omega, by
              rw [show x - 1 - (x - 1 - t) = t by omega]; exact (hnot_noSw t).1 hnt⟩
          simp only [swWin, winSw, bw₁, bw₀, satOpt_or, satOpt_and, satOpt_not, satOpt_sSince]
          left
          by_cases hx₂ : satOpt b σ x γ₂
          · left
            have hq : satOpt b σ (x - 1) γ :=
        (htrig x (by omega) hxb).1 ((satOpt_or ..).2 (Or.inl hx₂))
            have hconst : ∀ k, j ≤ k → k < x → satOpt b σ k γ := fun k h1 h2 =>
              (sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hxb fun t ht1 ht2 =>
                (hnoSw_iff t).1 (hno t (by omega) ht2)).2 hq
            exact ⟨hx₂, j, hjx, (hB₁ j (hconst j le_rfl hjx)).2 hjβ,
              fun k hk1 hk2 => ⟨(hA₁ k (hconst k (le_of_lt hk1) hk2)).2 (hαx k hk1 hk2),
                hno k hk1 hk2⟩⟩
          · have hx₁ : ¬ satOpt b σ x γ₁ := ((hsw_iff x).1 hxsw).resolve_left hx₂
            right
            have hq : ¬ satOpt b σ (x - 1) γ := by
              rw [← htrig x (by omega) hxb]; simp only [trig, satOpt_or, satOpt_and]; tauto
            have hconst : ∀ k, j ≤ k → k < x → ¬ satOpt b σ k γ := fun k h1 h2 => by
              rw [sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hxb fun t ht1 ht2 =>
                (hnoSw_iff t).1 (hno t (by omega) ht2)]
              exact hq
            exact ⟨⟨hx₂, hx₁⟩, j, hjx, (hB₀ j (hconst j le_rfl hjx)).2 hjβ,
              fun k hk1 hk2 => ⟨(hA₀ k (hconst k (le_of_lt hk1) hk2)).2 (hαx k hk1 hk2),
                hno k hk1 hk2⟩⟩
    simp only [r₁, r₀, bw₁, bw₀, satOpt_or, satOpt_and, satOpt_not, satOpt_sSince]
    by_cases ht : satOpt b σ i trig
    · left
      refine ⟨ht, ?_⟩
      have hq : satOpt b σ (i - 1) γ := (htrig i (by omega) hib).1 ht
      by_cases hhas : ∃ c, c < i - j - 1 ∧ satOpt b σ (i - 1 - c) sw
      · right
        let c₀ := Nat.find hhas
        have hc₀ : c₀ < i - j - 1 ∧ satOpt b σ (i - 1 - c₀) sw := Nat.find_spec hhas
        let x₀ := i - 1 - c₀
        have hx₀ : j < x₀ ∧ x₀ < i ∧ satOpt b σ x₀ sw := ⟨by omega, by omega, hc₀.2⟩
        have hno : ∀ t, x₀ < t → t < i → satOpt b σ t noSw := fun t ht1 ht2 => by
          by_contra hnt
          have hsw_t : satOpt b σ (i - 1 - (i - 1 - t)) sw := by
            rw [show i - 1 - (i - 1 - t) = t by omega]; exact (hnot_noSw t).1 hnt
          have hle : c₀ ≤ i - 1 - t := Nat.find_min' hhas ⟨by omega, hsw_t⟩
          omega
        have hconst : ∀ k, x₀ ≤ k → k < i → satOpt b σ k γ := fun k h1 h2 =>
          (sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hib fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hno t (by omega) ht2)).2 hq
        exact ⟨x₀, hx₀.2.1,
          ⟨⟨(hA₁ x₀ (hconst x₀ le_rfl hx₀.2.1)).2 (hα x₀ hx₀.1 hx₀.2.1), hx₀.2.2⟩,
            hswWin_of_seg (x₀ - j) x₀ hx₀.1 rfl (le_of_lt hx₀.2.1) hx₀.2.2
              fun k hk1 hk2 => hα k hk1 (by omega)⟩,
          fun k hk1 hk2 => ⟨(hA₁ k (hconst k (le_of_lt hk1) hk2)).2 (hα k (by omega) hk2),
            hno k hk1 hk2⟩⟩
      · left
        have hno : ∀ t, j < t → t < i → satOpt b σ t noSw := fun t ht1 ht2 => by
          by_contra hnt
          exact hhas ⟨i - 1 - t, by omega, by
            rw [show i - 1 - (i - 1 - t) = t by omega]; exact (hnot_noSw t).1 hnt⟩
        have hconst : ∀ k, j ≤ k → k < i → satOpt b σ k γ := fun k h1 h2 =>
          (sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hib fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hno t (by omega) ht2)).2 hq
        exact ⟨j, hji, (hB₁ j (hconst j le_rfl hji)).2 hjβ,
          fun k hk1 hk2 => ⟨(hA₁ k (hconst k (le_of_lt hk1) hk2)).2 (hα k hk1 hk2),
            hno k hk1 hk2⟩⟩
    · right
      refine ⟨ht, ?_⟩
      have hq : ¬ satOpt b σ (i - 1) γ := fun h => ht ((htrig i (by omega) hib).2 h)
      by_cases hhas : ∃ c, c < i - j - 1 ∧ satOpt b σ (i - 1 - c) sw
      · right
        let c₀ := Nat.find hhas
        have hc₀ : c₀ < i - j - 1 ∧ satOpt b σ (i - 1 - c₀) sw := Nat.find_spec hhas
        let x₀ := i - 1 - c₀
        have hx₀ : j < x₀ ∧ x₀ < i ∧ satOpt b σ x₀ sw := ⟨by omega, by omega, hc₀.2⟩
        have hno : ∀ t, x₀ < t → t < i → satOpt b σ t noSw := fun t ht1 ht2 => by
          by_contra hnt
          have hsw_t : satOpt b σ (i - 1 - (i - 1 - t)) sw := by
            rw [show i - 1 - (i - 1 - t) = t by omega]; exact (hnot_noSw t).1 hnt
          have hle : c₀ ≤ i - 1 - t := Nat.find_min' hhas ⟨by omega, hsw_t⟩
          omega
        have hconst : ∀ k, x₀ ≤ k → k < i → ¬ satOpt b σ k γ := fun k h1 h2 => by
          rw [sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hib fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hno t (by omega) ht2)]
          exact hq
        exact ⟨x₀, hx₀.2.1,
          ⟨⟨(hA₀ x₀ (hconst x₀ le_rfl hx₀.2.1)).2 (hα x₀ hx₀.1 hx₀.2.1), hx₀.2.2⟩,
            hswWin_of_seg (x₀ - j) x₀ hx₀.1 rfl (le_of_lt hx₀.2.1) hx₀.2.2
              fun k hk1 hk2 => hα k hk1 (by omega)⟩,
          fun k hk1 hk2 => ⟨(hA₀ k (hconst k (le_of_lt hk1) hk2)).2 (hα k (by omega) hk2),
            hno k hk1 hk2⟩⟩
      · left
        have hno : ∀ t, j < t → t < i → satOpt b σ t noSw := fun t ht1 ht2 => by
          by_contra hnt
          exact hhas ⟨i - 1 - t, by omega, by
            rw [show i - 1 - (i - 1 - t) = t by omega]; exact (hnot_noSw t).1 hnt⟩
        have hconst : ∀ k, j ≤ k → k < i → ¬ satOpt b σ k γ := fun k h1 h2 => by
          rw [sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hib fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hno t (by omega) ht2)]
          exact hq
        exact ⟨j, hji, (hB₀ j (hconst j le_rfl hji)).2 hjβ,
          fun k hk1 hk2 => ⟨(hA₀ k (hconst k (le_of_lt hk1) hk2)).2 (hα k hk1 hk2),
            hno k hk1 hk2⟩⟩
  · simp only [r₁, r₀, bw₁, bw₀, satOpt_or, satOpt_and, satOpt_not, satOpt_sSince]
    rintro (⟨ht, hr₁⟩ | ⟨ht, hr₀⟩)
    · rcases hr₁ with ⟨j, hji, hjB, hmid⟩ | ⟨x₀, hx₀i, ⟨⟨hx₀A, hx₀sw⟩, hx₀win⟩, hmid⟩
      · have hq : satOpt b σ (i - 1) γ := (htrig i (by omega) hib).1 ht
        have hconst : ∀ k, j ≤ k → k < i → satOpt b σ k γ := fun k h1 h2 =>
          (sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hib fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hmid t (by omega) ht2).2).2 hq
        exact ⟨j, hji, (hB₁ j (hconst j le_rfl hji)).1 hjB,
          fun k h1 h2 => (hA₁ k (hconst k (le_of_lt h1) h2)).1 (hmid k h1 h2).1⟩
      · have hq : satOpt b σ (i - 1) γ := (htrig i (by omega) hib).1 ht
        have hconst : ∀ k, x₀ ≤ k → k < i → satOpt b σ k γ := fun k h1 h2 =>
          (sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hib fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hmid t (by omega) ht2).2).2 hq
        obtain ⟨j, hjx₀, hjβ, hα₂⟩ := hswWin_sound x₀ (within_of_lt hx₀i hib) hx₀sw hx₀win
        refine ⟨j, by omega, hjβ, fun k hk1 hk2 => ?_⟩
        rcases lt_trichotomy k x₀ with hlt | heq | hgt
        · exact hα₂ k hk1 hlt
        · rw [heq]; exact (hA₁ x₀ (hconst x₀ le_rfl hx₀i)).1 hx₀A
        · exact (hA₁ k (hconst k (le_of_lt hgt) hk2)).1 (hmid k hgt hk2).1
    · rcases hr₀ with ⟨j, hji, hjB, hmid⟩ | ⟨x₀, hx₀i, ⟨⟨hx₀A, hx₀sw⟩, hx₀win⟩, hmid⟩
      · have hq : ¬ satOpt b σ (i - 1) γ := fun h => ht ((htrig i (by omega) hib).2 h)
        have hconst : ∀ k, j ≤ k → k < i → ¬ satOpt b σ k γ := fun k h1 h2 => by
          rw [sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hib fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hmid t (by omega) ht2).2]
          exact hq
        exact ⟨j, hji, (hB₀ j (hconst j le_rfl hji)).1 hjB,
          fun k h1 h2 => (hA₀ k (hconst k (le_of_lt h1) h2)).1 (hmid k h1 h2).1⟩
      · have hq : ¬ satOpt b σ (i - 1) γ := fun h => ht ((htrig i (by omega) hib).2 h)
        have hconst : ∀ k, x₀ ≤ k → k < i → ¬ satOpt b σ k γ := fun k h1 h2 => by
          rw [sUntil_const_on_noSwitch σ γ₁ γ₂ h2 hib fun t ht1 ht2 =>
            (hnoSw_iff t).1 (hmid t (by omega) ht2).2]
          exact hq
        obtain ⟨j, hjx₀, hjβ, hα₂⟩ := hswWin_sound x₀ (within_of_lt hx₀i hib) hx₀sw hx₀win
        refine ⟨j, by omega, hjβ, fun k hk1 hk2 => ?_⟩
        rcases lt_trichotomy k x₀ with hlt | heq | hgt
        · exact hα₂ k hk1 hlt
        · rw [heq]; exact (hA₀ x₀ (hconst x₀ le_rfl hx₀i)).1 hx₀A
        · exact (hA₀ k (hconst k (le_of_lt hgt) hk2)).1 (hmid k hgt hk2).1

/-- Separation of `sSince α β` for separated `α, β`. -/
private theorem separate_sSince :
    ∀ n (α β : StrictLTLP AP), α.IsSeparated → β.IsSeparated →
      (α.untilSet ∪ β.untilSet).card ≤ n →
      ∃ ψ : StrictLTLP AP, ψ.IsSeparated ∧ ψ.untilSet ⊆ α.untilSet ∪ β.untilSet ∧
        EquivOpt ψ (.sSince α β) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α β hα hβ hcard
    set S := α.untilSet ∪ β.untilSet
    by_cases hS : S = ∅
    · have hαp : α.IsPurePast := (untilSet_eq_empty_iff α).1 (Finset.union_eq_empty.1 hS).1
      have hβp : β.IsPurePast := (untilSet_eq_empty_iff β).1 (Finset.union_eq_empty.1 hS).2
      refine ⟨.sSince α β, isSeparated_sSince_iff.2 ⟨hαp, hβp⟩, ?_, EquivOpt.refl _⟩
      simp [S]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
      obtain ⟨γ, hγS, hγmax⟩ := Finset.exists_max_image S size hne
      have hγspec : (∃ γ₁ γ₂, γ = StrictLTLP.sUntil γ₁ γ₂) ∧ γ.IsPureFuture := by
        rw [Finset.mem_union] at hγS
        rcases hγS with h | h
        · have s := mem_untilSet_spec h; exact ⟨s.1, s.2.2 hα⟩
        · have s := mem_untilSet_spec h; exact ⟨s.1, s.2.2 hβ⟩
      obtain ⟨⟨γ₁, γ₂, rfl⟩, hγf⟩ := hγspec
      have hγ₁f : γ₁.IsPureFuture := (isPureFuture_sUntil_iff.1 hγf).1
      have hγ₂f : γ₂.IsPureFuture := (isPureFuture_sUntil_iff.1 hγf).2
      have hγ₁sep : γ₁.IsSeparated := hγ₁f.isSeparated
      have hγ₂sep : γ₂.IsSeparated := hγ₂f.isSeparated
      set S' := S.erase (StrictLTLP.sUntil γ₁ γ₂)
      have hS'card : S'.card < n :=
        lt_of_lt_of_le (Finset.card_erase_lt_of_mem hγS) hcard
      have hsub_γ : (StrictLTLP.sUntil γ₁ γ₂).untilSet ⊆ S := by
        intro x hx
        have hsub : ∀ φ : StrictLTLP AP, StrictLTLP.sUntil γ₁ γ₂ ∈ φ.untilSet →
            (StrictLTLP.sUntil γ₁ γ₂).untilSet ⊆ φ.untilSet := by
          intro φ
          induction φ with
          | bot | top | atom _ => simp
          | not φ ihφ => simpa only [untilSet_not] using ihφ
          | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ | sSince φ₁ φ₂ ih₁ ih₂ =>
            intro hm
            simp only [untilSet_or, untilSet_and, untilSet_sSince, Finset.mem_union] at hm ⊢
            rcases hm with hm | hm
            · exact (ih₁ hm).trans Finset.subset_union_left
            · exact (ih₂ hm).trans Finset.subset_union_right
          | sUntil φ₁ φ₂ ih₁ ih₂ =>
            intro hm
            rw [untilSet_sUntil] at hm
            simp only [Finset.mem_insert, Finset.mem_union] at hm
            rcases hm with heq | hm | hm
            · rw [heq]
            · rw [untilSet_sUntil φ₁ φ₂]
              exact (ih₁ hm).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
            · rw [untilSet_sUntil φ₁ φ₂]
              exact (ih₂ hm).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
        rw [Finset.mem_union] at hγS
        rcases hγS with h | h
        · exact Finset.mem_union_left _ (hsub α h hx)
        · exact Finset.mem_union_right _ (hsub β h hx)
      have hγ₁sub : γ₁.untilSet ⊆ S' := by
        intro x hx
        refine Finset.mem_erase.2 ⟨?_, hsub_γ (by simp [hx])⟩
        rintro rfl
        have hs := (mem_untilSet_spec hx).2.1
        simp only [size_sUntil] at hs; omega
      have hγ₂sub : γ₂.untilSet ⊆ S' := by
        intro x hx
        refine Finset.mem_erase.2 ⟨?_, hsub_γ (by simp [hx])⟩
        rintro rfl
        have hs := (mem_untilSet_spec hx).2.1
        simp only [size_sUntil] at hs; omega
      let A₁ := substTop (StrictLTLP.sUntil γ₁ γ₂) top α
      let A₀ := substTop (StrictLTLP.sUntil γ₁ γ₂) bot α
      let B₁ := substTop (StrictLTLP.sUntil γ₁ γ₂) top β
      let B₀ := substTop (StrictLTLP.sUntil γ₁ γ₂) bot β
      have hA₁sub : A₁.untilSet ⊆ S' :=
        (untilSet_substTop_subset (Or.inl rfl) hα fun x hx =>
          hγmax x (Finset.mem_union_left _ hx)).trans
          (Finset.erase_subset_erase _ Finset.subset_union_left)
      have hA₀sub : A₀.untilSet ⊆ S' :=
        (untilSet_substTop_subset (Or.inr rfl) hα fun x hx =>
          hγmax x (Finset.mem_union_left _ hx)).trans
          (Finset.erase_subset_erase _ Finset.subset_union_left)
      have hB₁sub : B₁.untilSet ⊆ S' :=
        (untilSet_substTop_subset (Or.inl rfl) hβ fun x hx =>
          hγmax x (Finset.mem_union_right _ hx)).trans
          (Finset.erase_subset_erase _ Finset.subset_union_right)
      have hB₀sub : B₀.untilSet ⊆ S' :=
        (untilSet_substTop_subset (Or.inr rfl) hβ fun x hx =>
          hγmax x (Finset.mem_union_right _ hx)).trans
          (Finset.erase_subset_erase _ Finset.subset_union_right)
      have hA₁sep : A₁.IsSeparated := isSeparated_substTop_const (Or.inl rfl) hα
      have hA₀sep : A₀.IsSeparated := isSeparated_substTop_const (Or.inr rfl) hα
      have hB₁sep : B₁.IsSeparated := isSeparated_substTop_const (Or.inl rfl) hβ
      have hB₀sep : B₀.IsSeparated := isSeparated_substTop_const (Or.inr rfl) hβ
      have callIH : ∀ u v : StrictLTLP AP, u.IsSeparated → v.IsSeparated →
          u.untilSet ⊆ S' → v.untilSet ⊆ S' →
          ∃ w : StrictLTLP AP, w.IsSeparated ∧ w.untilSet ⊆ S' ∧ EquivOpt w (.sSince u v) := by
        intro u v hu hv hus hvs
        have hsub : u.untilSet ∪ v.untilSet ⊆ S' := Finset.union_subset hus hvs
        obtain ⟨w, hwsep, hwsub, hweq⟩ :=
          ih S'.card hS'card u v hu hv (Finset.card_le_card hsub)
        exact ⟨w, hwsep, hwsub.trans hsub, hweq⟩
      let sw := StrictLTLP.or γ₂ (.not γ₁)
      let noSw := StrictLTLP.and γ₁ (.not γ₂)
      have hsw_sep : sw.IsSeparated :=
        isSeparated_or_iff.2 ⟨hγ₂sep, isSeparated_not_iff.2 hγ₁sep⟩
      have hnoSw_sep : noSw.IsSeparated :=
        isSeparated_and_iff.2 ⟨hγ₁sep, isSeparated_not_iff.2 hγ₂sep⟩
      have hsw_sub : sw.untilSet ⊆ S' := by
        simp only [sw, untilSet_or, untilSet_not]; exact Finset.union_subset hγ₂sub hγ₁sub
      have hnoSw_sub : noSw.untilSet ⊆ S' := by
        simp only [noSw, untilSet_and, untilSet_not]; exact Finset.union_subset hγ₁sub hγ₂sub
      obtain ⟨bw₁, hbw₁s, hbw₁sub, hbw₁e⟩ :=
        callIH (.and A₁ noSw) B₁ (isSeparated_and_iff.2 ⟨hA₁sep, hnoSw_sep⟩) hB₁sep
          (by rw [untilSet_and]; exact Finset.union_subset hA₁sub hnoSw_sub) hB₁sub
      obtain ⟨bw₀, hbw₀s, hbw₀sub, hbw₀e⟩ :=
        callIH (.and A₀ noSw) B₀ (isSeparated_and_iff.2 ⟨hA₀sep, hnoSw_sep⟩) hB₀sep
          (by rw [untilSet_and]; exact Finset.union_subset hA₀sub hnoSw_sub) hB₀sub
      obtain ⟨bs₁, hbs₁s, hbs₁sub, hbs₁e⟩ :=
        callIH (.and A₁ noSw) (.and A₁ sw)
          (isSeparated_and_iff.2 ⟨hA₁sep, hnoSw_sep⟩) (isSeparated_and_iff.2 ⟨hA₁sep, hsw_sep⟩)
          (by rw [untilSet_and]; exact Finset.union_subset hA₁sub hnoSw_sub)
          (by rw [untilSet_and]; exact Finset.union_subset hA₁sub hsw_sub)
      obtain ⟨bs₀, hbs₀s, hbs₀sub, hbs₀e⟩ :=
        callIH (.and A₀ noSw) (.and A₀ sw)
          (isSeparated_and_iff.2 ⟨hA₀sep, hnoSw_sep⟩) (isSeparated_and_iff.2 ⟨hA₀sep, hsw_sep⟩)
          (by rw [untilSet_and]; exact Finset.union_subset hA₀sub hnoSw_sub)
          (by rw [untilSet_and]; exact Finset.union_subset hA₀sub hsw_sub)
      let goodSw' := StrictLTLP.or (.and γ₂ bs₁) (.and (.and (.not γ₂) (.not γ₁)) bs₀)
      let winSw' := StrictLTLP.or (.and γ₂ bw₁) (.and (.and (.not γ₂) (.not γ₁)) bw₀)
      have hgood_sep : goodSw'.IsSeparated :=
        isSeparated_or_iff.2 ⟨isSeparated_and_iff.2 ⟨hγ₂sep, hbs₁s⟩,
          isSeparated_and_iff.2 ⟨isSeparated_and_iff.2
            ⟨isSeparated_not_iff.2 hγ₂sep, isSeparated_not_iff.2 hγ₁sep⟩, hbs₀s⟩⟩
      have hwin_sep : winSw'.IsSeparated :=
        isSeparated_or_iff.2 ⟨isSeparated_and_iff.2 ⟨hγ₂sep, hbw₁s⟩,
          isSeparated_and_iff.2 ⟨isSeparated_and_iff.2
            ⟨isSeparated_not_iff.2 hγ₂sep, isSeparated_not_iff.2 hγ₁sep⟩, hbw₀s⟩⟩
      have hgood_sub : goodSw'.untilSet ⊆ S' := by
        simp only [goodSw', untilSet_or, untilSet_and, untilSet_not]
        exact Finset.union_subset (Finset.union_subset hγ₂sub hbs₁sub)
          (Finset.union_subset (Finset.union_subset hγ₂sub hγ₁sub) hbs₀sub)
      have hwin_sub : winSw'.untilSet ⊆ S' := by
        simp only [winSw', untilSet_or, untilSet_and, untilSet_not]
        exact Finset.union_subset (Finset.union_subset hγ₂sub hbw₁sub)
          (Finset.union_subset (Finset.union_subset hγ₂sub hγ₁sub) hbw₀sub)
      obtain ⟨swSince, hswSs, hswSsub, hswSe⟩ :=
        callIH (.or noSw goodSw') (.and sw winSw')
          (isSeparated_or_iff.2 ⟨hnoSw_sep, hgood_sep⟩) (isSeparated_and_iff.2 ⟨hsw_sep, hwin_sep⟩)
          (by rw [untilSet_or]; exact Finset.union_subset hnoSw_sub hgood_sub)
          (by rw [untilSet_and]; exact Finset.union_subset hsw_sub hwin_sub)
      let swWin' := StrictLTLP.or winSw' (.and goodSw' swSince)
      have hswWin_sep : swWin'.IsSeparated :=
        isSeparated_or_iff.2 ⟨hwin_sep, isSeparated_and_iff.2 ⟨hgood_sep, hswSs⟩⟩
      have hswWin_sub : swWin'.untilSet ⊆ S' := by
        simp only [swWin', untilSet_or, untilSet_and]
        exact Finset.union_subset hwin_sub (Finset.union_subset hgood_sub hswSsub)
      obtain ⟨r₁Tail, hr₁Ts, hr₁Tsub, hr₁Te⟩ :=
        callIH (.and A₁ noSw) (.and (.and A₁ sw) swWin')
          (isSeparated_and_iff.2 ⟨hA₁sep, hnoSw_sep⟩)
          (isSeparated_and_iff.2 ⟨isSeparated_and_iff.2 ⟨hA₁sep, hsw_sep⟩, hswWin_sep⟩)
          (by rw [untilSet_and]; exact Finset.union_subset hA₁sub hnoSw_sub)
          (by simp only [untilSet_and]
              exact Finset.union_subset (Finset.union_subset hA₁sub hsw_sub) hswWin_sub)
      obtain ⟨r₀Tail, hr₀Ts, hr₀Tsub, hr₀Te⟩ :=
        callIH (.and A₀ noSw) (.and (.and A₀ sw) swWin')
          (isSeparated_and_iff.2 ⟨hA₀sep, hnoSw_sep⟩)
          (isSeparated_and_iff.2 ⟨isSeparated_and_iff.2 ⟨hA₀sep, hsw_sep⟩, hswWin_sep⟩)
          (by rw [untilSet_and]; exact Finset.union_subset hA₀sub hnoSw_sub)
          (by simp only [untilSet_and]
              exact Finset.union_subset (Finset.union_subset hA₀sub hsw_sub) hswWin_sub)
      let trig := StrictLTLP.or γ₂ (.and γ₁ (.sUntil γ₁ γ₂))
      let res := StrictLTLP.or (.and trig (.or bw₁ r₁Tail)) (.and (.not trig) (.or bw₀ r₀Tail))
      have htrig_f : trig.IsPureFuture :=
        isPureFuture_or_iff.2 ⟨hγ₂f, isPureFuture_and_iff.2 ⟨hγ₁f, hγf⟩⟩
      have htrig_sub : trig.untilSet ⊆ S := by
        simp only [trig, untilSet_or, untilSet_and]
        exact Finset.union_subset (hγ₂sub.trans (Finset.erase_subset _ _))
          (Finset.union_subset (hγ₁sub.trans (Finset.erase_subset _ _)) hsub_γ)
      refine ⟨res, ?_, ?_, ?_⟩
      · exact isSeparated_or_iff.2
          ⟨isSeparated_and_iff.2 ⟨htrig_f.isSeparated, isSeparated_or_iff.2 ⟨hbw₁s, hr₁Ts⟩⟩,
           isSeparated_and_iff.2 ⟨isSeparated_not_iff.2 htrig_f.isSeparated,
             isSeparated_or_iff.2 ⟨hbw₀s, hr₀Ts⟩⟩⟩
      · simp only [res, untilSet_or, untilSet_and, untilSet_not]
        exact Finset.union_subset
          (Finset.union_subset htrig_sub
            ((Finset.union_subset hbw₁sub hr₁Tsub).trans (Finset.erase_subset _ _)))
          (Finset.union_subset htrig_sub
            ((Finset.union_subset hbw₀sub hr₀Tsub).trans (Finset.erase_subset _ _)))
      · have hgood_eq : EquivOpt goodSw'
            (.or (.and γ₂ (.sSince (.and A₁ noSw) (.and A₁ sw)))
              (.and (.and (.not γ₂) (.not γ₁)) (.sSince (.and A₀ noSw) (.and A₀ sw)))) :=
          EquivOpt.or (EquivOpt.and (EquivOpt.refl _) hbs₁e)
            (EquivOpt.and (EquivOpt.refl _) hbs₀e)
        have hwin_eq : EquivOpt winSw'
            (.or (.and γ₂ (.sSince (.and A₁ noSw) B₁))
              (.and (.and (.not γ₂) (.not γ₁)) (.sSince (.and A₀ noSw) B₀))) :=
          EquivOpt.or (EquivOpt.and (EquivOpt.refl _) hbw₁e)
            (EquivOpt.and (EquivOpt.refl _) hbw₀e)
        have hswS_eq := hswSe.trans
          (EquivOpt.sSince (EquivOpt.or (EquivOpt.refl _) hgood_eq)
            (EquivOpt.and (EquivOpt.refl _) hwin_eq))
        have hswWin_eq := EquivOpt.or hwin_eq (EquivOpt.and hgood_eq hswS_eq)
        have hr₁_eq := EquivOpt.or hbw₁e
          (hr₁Te.trans (EquivOpt.sSince (EquivOpt.refl _)
            (EquivOpt.and (EquivOpt.refl _) hswWin_eq)))
        have hr₀_eq := EquivOpt.or hbw₀e
          (hr₀Te.trans (EquivOpt.sSince (EquivOpt.refl _)
            (EquivOpt.and (EquivOpt.refl _) hswWin_eq)))
        have hres_eq := EquivOpt.or (EquivOpt.and (EquivOpt.refl trig) hr₁_eq)
          (EquivOpt.and (EquivOpt.refl trig.not) hr₀_eq)
        exact EquivOpt.of_iff fun b σ i hi =>
          (hres_eq.apply b σ i hi).trans (satOpt_sSince_twoState σ hi α β γ₁ γ₂).symm

end Elimination

/-- **Gabbay's Separation Theorem** (unified for finite and infinite words): every `StrictLTLP`
formula is equivalent (at all in-bounds positions of all finite and infinite traces) to a separated
Boolean combination of pure-future and pure-past formulas, preserving the positive-future fragment
`IsPosFutPast`. -/
theorem gabbay_separation (φ : StrictLTLP AP) :
    ∃ ψ : StrictLTLP AP, ψ.IsSeparated ∧ (φ.IsPosFutPast → ψ.IsPosFutPast) ∧ EquivOpt ψ φ := by
  classical
  induction φ with
  | bot => exact ⟨.bot, isSeparated_bot, fun _ => isPosFutPast_bot, EquivOpt.refl _⟩
  | top => exact ⟨.top, isSeparated_top, fun _ => isPosFutPast_top, EquivOpt.refl _⟩
  | atom p => exact ⟨.atom p, isSeparated_atom p, fun _ => isPosFutPast_atom p, EquivOpt.refl _⟩
  | not φ ih =>
    by_cases hp : φ.IsPurePast
    · exact ⟨.not φ, isSeparated_not_iff.2 hp.isSeparated,
        fun _ => isPosFutPast_not_iff.2 hp, EquivOpt.refl _⟩
    · obtain ⟨ψ, hsep, _, heq⟩ := ih
      exact ⟨.not ψ, isSeparated_not_iff.2 hsep,
        fun h => False.elim (hp (isPosFutPast_not_iff.1 h)), heq.not⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, hs₁, hp₁, he₁⟩ := ih₁
    obtain ⟨ψ₂, hs₂, hp₂, he₂⟩ := ih₂
    exact ⟨.or ψ₁ ψ₂, isSeparated_or_iff.2 ⟨hs₁, hs₂⟩,
      fun h => isPosFutPast_or_iff.2 ⟨hp₁ (isPosFutPast_or_iff.1 h).1,
        hp₂ (isPosFutPast_or_iff.1 h).2⟩, he₁.or he₂⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, hs₁, hp₁, he₁⟩ := ih₁
    obtain ⟨ψ₂, hs₂, hp₂, he₂⟩ := ih₂
    exact ⟨.and ψ₁ ψ₂, isSeparated_and_iff.2 ⟨hs₁, hs₂⟩,
      fun h => isPosFutPast_and_iff.2 ⟨hp₁ (isPosFutPast_and_iff.1 h).1,
        hp₂ (isPosFutPast_and_iff.1 h).2⟩, he₁.and he₂⟩
  | sUntil φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, hs₁, hp₁, he₁⟩ := ih₁
    obtain ⟨ψ₂, hs₂, hp₂, he₂⟩ := ih₂
    obtain ⟨θ, hθs, _, hθp, hθe⟩ := separate_sUntil (ψ₁.sinceSet ∪ ψ₂.sinceSet).card ψ₁ ψ₂
      hs₁ hs₂ le_rfl
    exact ⟨θ, hθs,
      fun h => hθp (hp₁ (isPosFutPast_sUntil_iff.1 h).1) (hp₂ (isPosFutPast_sUntil_iff.1 h).2),
      hθe.trans (he₁.sUntil he₂)⟩
  | sSince φ₁ φ₂ ih₁ ih₂ =>
    by_cases hp : φ₁.IsPurePast ∧ φ₂.IsPurePast
    · exact ⟨.sSince φ₁ φ₂, isSeparated_sSince_iff.2 hp,
        fun _ => isPosFutPast_sSince_iff.2 hp, EquivOpt.refl _⟩
    · obtain ⟨ψ₁, hs₁, _, he₁⟩ := ih₁
      obtain ⟨ψ₂, hs₂, _, he₂⟩ := ih₂
      obtain ⟨θ, hθs, _, hθe⟩ := separate_sSince (ψ₁.untilSet ∪ ψ₂.untilSet).card ψ₁ ψ₂
        hs₁ hs₂ le_rfl
      exact ⟨θ, hθs, fun h => False.elim (hp (isPosFutPast_sSince_iff.1 h)),
        hθe.trans (he₁.sSince he₂)⟩

end StrictLTLP

/-! ### Main Corollaries of Unified Gabbay Separation -/

/-- Past modalities do not add expressive power to full `LTL` (`main.tex:395-397`,
Gabbay–Pnueli–Shelah–Stavi 1980, Lichtenstein–Pnueli–Zuck 1985): `⟦LTLP⟧ = ⟦LTL⟧`. -/
theorem semLTLP_eq_semLTL [Nonempty AP] : semLTLP AP = semLTL AP := by
  ext L
  rw [mem_semLTLP_iff, mem_semLTL_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨p₀⟩ := ‹Nonempty AP›
    obtain ⟨ψ, hsep, _, heq⟩ := StrictLTLP.gabbay_separation (StrictLTLP.ofLTLP φ)
    let θ := StrictLTLP.collapsePastAtZero ψ
    refine ⟨StrictLTLP.toLTLP p₀ θ,
      StrictLTLP.isFuture_toLTLP p₀ (StrictLTLP.isPureFuture_collapsePastAtZero hsep), ?_⟩
    apply ωLanguage.mem_ext
    intro σ
    simp only [LTLP.mem_lang_iff, LTLP.models_iff, StrictLTLP.sat_toLTLP, θ,
      StrictLTLP.satOpt_collapsePastAtZero]
    exact ((heq.apply none σ 0 (StrictLTLP.within_none 0)).trans
      (StrictLTLP.satOpt_none_ofLTLP σ 0 φ)).symm
  · rintro ⟨φ, _, rfl⟩
    exact ⟨φ, rfl⟩

/-- Every finite-word `StrictLTLP` formula evaluated at the last position `w.length - 1` is
equivalent on nonempty finite words to a pure-past `LTLFP` formula. -/
theorem exists_purePast_of_strict_fin [Nonempty AP] (φ : StrictLTLP AP) :
    ∃ α : LTLP AP, α.IsPurePast ∧
      ∀ (w : List (Set AP)) (ys : ωSequence (Set AP)), 0 < w.length →
        (w ∈ α.finLang ↔ StrictLTLP.satOpt (some w.length) (w ++ω ys) (w.length - 1) φ) := by
  obtain ⟨p₀⟩ := ‹Nonempty AP›
  obtain ⟨ψ, hsep, _, heq⟩ := StrictLTLP.gabbay_separation φ
  let θ := StrictLTLP.collapseFutureAtLast ψ
  have hθp : θ.IsPurePast := StrictLTLP.isPurePast_collapseFutureAtLast hsep
  refine ⟨StrictLTLP.toLTLP p₀ θ, StrictLTLP.isPurePast_toLTLP p₀ hθp, fun w ys hw => ?_⟩
  rw [LTLP.mem_finLang_iff]
  simp only [hw, true_and]
  rw [LTLP.finPastSat_iff_sat_append (StrictLTLP.isPurePast_toLTLP p₀ hθp) w ys (by omega),
    StrictLTLP.sat_toLTLP, ← StrictLTLP.satOpt_some_iff_none_of_isPurePast hθp w.length,
    StrictLTLP.satOpt_collapseFutureAtLast hw]
  exact heq.apply (some w.length) (w ++ω ys) (w.length - 1)
    (by rw [StrictLTLP.within_some_iff]; omega)

/-- Every finite-word `StrictLTLP` formula evaluated at position `0` is equivalent on all nonempty
finite words to a pure-future `StrictLTLP` formula. -/
theorem exists_pureFuture_of_strict_fin_zero (φ : StrictLTLP AP) :
    ∃ ψ : StrictLTLP AP, ψ.IsPureFuture ∧
      ∀ (N : ℕ) (σ : ωSequence (Set AP)), 0 < N →
        (StrictLTLP.satOpt (some N) σ 0 ψ ↔ StrictLTLP.satOpt (some N) σ 0 φ) := by
  obtain ⟨ψ, hsep, _, heq⟩ := StrictLTLP.gabbay_separation φ
  refine ⟨StrictLTLP.collapsePastAtZero ψ, StrictLTLP.isPureFuture_collapsePastAtZero hsep,
    fun N σ hN => ?_⟩
  rw [StrictLTLP.satOpt_collapsePastAtZero]
  exact heq.apply (some N) σ 0 (by rw [StrictLTLP.within_some_iff]; exact hN)

/-- **Chang–Manna–Pnueli `G α → SafetyLTL` theorem**: every formula `G α` with pure-past
`α ∈ LTLFP` is equivalent to a `SafetyLTL` formula (`semGAlpha ⊆ semSafetyLTL`). -/
theorem exists_safetyLTL_of_globally_purePast [Nonempty AP] {α : LTLP AP} (hα : α.IsPurePast) :
    ∃ φ : SafetyLTL AP, φ.lang = (LTLP.globally α).lang := by
  obtain ⟨p₀⟩ := ‹Nonempty AP›
  let nα : StrictLTLP AP := .not (StrictLTLP.ofLTLP α)
  let ev : StrictLTLP AP := .or nα (.sUntil .top nα)
  have hαp : (StrictLTLP.ofLTLP α).IsPurePast := StrictLTLP.isPurePast_ofLTLP hα
  have hnαp : nα.IsPosFutPast := StrictLTLP.isPosFutPast_not_iff.2 hαp
  have hev_pos : ev.IsPosFutPast :=
    StrictLTLP.isPosFutPast_or_iff.2 ⟨hnαp,
      StrictLTLP.isPosFutPast_sUntil_iff.2 ⟨StrictLTLP.isPosFutPast_top, hnαp⟩⟩
  obtain ⟨ψ, hsep, hpos, heq⟩ := StrictLTLP.gabbay_separation ev
  let θ := StrictLTLP.collapsePastAtZero ψ
  have hθf : θ.IsPureFuture := StrictLTLP.isPureFuture_collapsePastAtZero hsep
  have hθpos : θ.IsPosFutPast := StrictLTLP.isPosFutPast_collapsePastAtZero (hpos hev_pos)
  refine ⟨StrictLTLP.negPosFutureToSafetyLTL p₀ θ, ?_⟩
  apply ωLanguage.mem_ext
  intro σ
  rw [SafetyLTL.mem_lang_iff, LTLP.mem_lang_iff, LTLP.models_iff, LTLP.models_iff,
    StrictLTLP.sat_negPosFutureToSafetyLTL p₀ σ 0 hθf hθpos]
  rw [StrictLTLP.satOpt_collapsePastAtZero, heq.apply none σ 0 (StrictLTLP.within_none 0)]
  simp only [ev, nα, StrictLTLP.satOpt_or, StrictLTLP.satOpt_sUntil, StrictLTLP.within_none,
    StrictLTLP.satOpt_top, true_and, imp_true_iff, and_true, StrictLTLP.satOpt_not,
    StrictLTLP.satOpt_none_ofLTLP, LTLP.sat_globally]
  push Not
  constructor
  · rintro ⟨h0, hgt⟩ j _
    rcases Nat.eq_zero_or_pos j with rfl | hposj
    · exact h0
    · exact hgt j hposj
  · intro h
    exact ⟨h 0 le_rfl, fun j _ => h j (Nat.zero_le j)⟩

/-- `⟦G α⟧ ⊆ ⟦Safety-LTL⟧`. -/
theorem semGAlpha_subset_semSafetyLTL [Nonempty AP] : semGAlpha AP ⊆ semSafetyLTL AP := by
  intro L hL
  rw [mem_semGAlpha_iff] at hL
  rw [mem_semSafetyLTL_iff]
  obtain ⟨α, hα, rfl⟩ := hL
  obtain ⟨φ, hφ⟩ := exists_safetyLTL_of_globally_purePast hα
  exact ⟨φ, hφ.symm⟩

end Papers.arxiv_2109_08319
