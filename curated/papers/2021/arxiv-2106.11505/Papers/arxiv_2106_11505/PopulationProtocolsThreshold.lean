module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ramanujam, "Reasoning about Emergence of
   Collective Memory", arXiv:2106.11505v1, https://arxiv.org/abs/2106.11505v1, DOI:
   https://doi.org/10.4204/EPTCS.335.26. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2106_11505.Defs

import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_11505.PopulationProtocolsBool

/-!
# Population Protocols: Linear Threshold Predicates (Theorem 1, Part 2)

This module proves that every linear threshold predicate `c_thr ≤ ∑ a, α a * x a` is stably
computable by a population protocol, using the bounded-token halving-split construction of
Angluin–Aspnes–Eisenstat (2006/2007).
-/

public section

namespace Papers.arxiv_2106_11505

section PopulationProtocolThreshold

variable {Α : Type*} [Fintype Α] [DecidableEq Α]

/-! ### Linear threshold predicates (`c ≤ ∑ a, α a * x a`) -/

/-- Bounded integer token range `[-2L, 2L]` for the halving-split threshold protocol. -/
private abbrev ThrTok (L : ℕ) := { z : ℤ // -2 * (L : ℤ) ≤ z ∧ z ≤ 2 * (L : ℤ) }

private instance instFintypeThrTok (L : ℕ) : Fintype (ThrTok L) :=
  Fintype.subtype (Finset.Icc (-2 * (L : ℤ)) (2 * (L : ℤ))) (fun z ↦ by simp)

/-- Extract a pair of indices (possibly equal) from any multiset of total size `≥ 2`. -/
private theorem exists_pair_of_two_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℕ} (h2 : 2 ≤ ∑ i : ι, f i) :
    ∃ a b : ι, Pi.single a 1 + Pi.single b 1 ≤ f := by
  have hex1 : ∃ a : ι, 0 < f a := by
    by_contra hn; push Not at hn
    have : ∑ i : ι, f i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (hn i)
    omega
  obtain ⟨a, ha⟩ := hex1
  by_cases ha2 : 2 ≤ f a
  · refine ⟨a, a, fun i ↦ ?_⟩
    by_cases hi : i = a
    · subst hi; simp [ha2]
    · simp [Pi.single_eq_of_ne hi]
  · have ha1 : f a = 1 := by omega
    have hex2 : ∃ b : ι, b ≠ a ∧ 0 < f b := by
      by_contra hn; push Not at hn
      have : ∑ i : ι, f i = 1 := by
        rw [Finset.sum_eq_single a]
        · exact ha1
        · intro b _ hb; exact Nat.le_zero.mp (hn b hb)
        · intro h; exact absurd (Finset.mem_univ a) h
      omega
    obtain ⟨b, hba, hb⟩ := hex2
    refine ⟨a, b, fun i ↦ ?_⟩
    by_cases hia : i = a
    · subst hia; simp [Pi.single_eq_of_ne hba.symm]; omega
    · by_cases hib : i = b
      · subst hib; simp [Pi.single_eq_of_ne hba]; omega
      · simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]

/-- **Threshold Predicate Protocol**: every linear threshold predicate `c_thr ≤ ∑ a, α a * x a`
is stably computable by a population protocol. -/
theorem computableByPopulationProtocol_threshold (α : Α → ℤ) (c_thr : ℤ) :
    ComputableByPopulationProtocol
      { x : Α → ℕ | c_thr ≤ ∑ a : Α, α a * (x a : ℤ) } := by
  let L : ℕ := max 1 (max c_thr.natAbs (Finset.univ.sup fun a : Α ↦ (α a).natAbs) + 1)
  have hL_pos : 1 ≤ L := le_max_left _ _
  have hc_lt_L : |c_thr| < (L : ℤ) := by
    have h1 : c_thr.natAbs + 1 ≤ L :=
      le_trans (Nat.add_le_add_right (le_max_left _ _) 1) (le_max_right _ _)
    have h2 : |c_thr| = (c_thr.natAbs : ℤ) := Int.abs_eq_natAbs c_thr
    omega
  have hα_lt_L : ∀ a : Α, |α a| < (L : ℤ) := by
    intro a
    have h1 : (α a).natAbs + 1 ≤ L :=
      le_trans (Nat.add_le_add_right
        (le_trans (Finset.le_sup (f := fun b : Α ↦ (α b).natAbs) (Finset.mem_univ a))
          (le_max_right _ _)) 1) (le_max_right _ _)
    have h2 : |α a| = ((α a).natAbs : ℤ) := Int.abs_eq_natAbs (α a)
    omega
  let Q := Option (ThrTok L) × Bool
  let P : PopulationProtocol Α Q :=
    { input := fun a ↦
        (some ⟨α a, by have := hα_lt_L a; rw [abs_lt] at this; omega⟩, decide (c_thr ≤ α a))
      output := Prod.snd
      delta := fun p q p' q' ↦
        (∃ (v₁ v₂ : ThrTok L), p.1 = some v₁ ∧ q.1 = some v₂ ∧
          ∃ h : -2 * (L : ℤ) ≤ v₁.1 + v₂.1 ∧ v₁.1 + v₂.1 ≤ 2 * (L : ℤ),
            p' = (some ⟨v₁.1 + v₂.1, h⟩, decide (c_thr ≤ v₁.1 + v₂.1)) ∧
            q' = (none, decide (c_thr ≤ v₁.1 + v₂.1))) ∨
        (∃ (v₁ v₂ : ThrTok L), p.1 = some v₁ ∧ q.1 = some v₂ ∧
          2 * (L : ℤ) < v₁.1 + v₂.1 ∧
          ∃ (h₁ : -2 * (L : ℤ) ≤ (v₁.1 + v₂.1) / 2 ∧ (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ))
            (h₂ : -2 * (L : ℤ) ≤ (v₁.1 + v₂.1) - (v₁.1 + v₂.1) / 2 ∧
                  (v₁.1 + v₂.1) - (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ)),
            p' = (some ⟨(v₁.1 + v₂.1) / 2, h₁⟩, true) ∧
            q' = (some ⟨(v₁.1 + v₂.1) - (v₁.1 + v₂.1) / 2, h₂⟩, true)) ∨
        (∃ (v₁ v₂ : ThrTok L), p.1 = some v₁ ∧ q.1 = some v₂ ∧
          v₁.1 + v₂.1 < -2 * (L : ℤ) ∧
          ∃ (h₁ : -2 * (L : ℤ) ≤ (v₁.1 + v₂.1) / 2 ∧ (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ))
            (h₂ : -2 * (L : ℤ) ≤ (v₁.1 + v₂.1) - (v₁.1 + v₂.1) / 2 ∧
                  (v₁.1 + v₂.1) - (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ)),
            p' = (some ⟨(v₁.1 + v₂.1) / 2, h₁⟩, false) ∧
            q' = (some ⟨(v₁.1 + v₂.1) - (v₁.1 + v₂.1) / 2, h₂⟩, false)) ∨
        (∃ (v : ThrTok L), p.1 = some v ∧ q.1 = none ∧
          p' = (some v, decide (c_thr ≤ v.1)) ∧ q' = (none, decide (c_thr ≤ v.1))) }
  apply computableByPopulationProtocol_of_fintype P
  let actCount : (Q → ℕ) → ℕ := fun c ↦ ∑ v : ThrTok L, ∑ b : Bool, c (some v, b)
  let actSum : (Q → ℕ) → ℤ := fun c ↦ ∑ v : ThrTok L, ∑ b : Bool, (c (some v, b) : ℤ) * v.1
  have hsingle_actCount : ∀ (p : Q),
      actCount (Pi.single p 1) = match p.1 with | some _ => 1 | none => 0 := by
    intro ⟨opt, b⟩
    cases opt with
    | none =>
      simp only [actCount]
      exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun b' _ ↦
        Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (fun h ↦ by cases congrArg Prod.fst h) 1
    | some v =>
      simp only [actCount]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hbb'
          exact Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (fun h ↦ hbb' (congrArg Prod.snd h)) 1
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro v' _ hv'
        exact Finset.sum_eq_zero fun b' _ ↦
          Pi.single_eq_of_ne (M := fun _ ↦ ℕ)
            (fun h ↦ hv' (Option.some.inj (congrArg Prod.fst h))) 1
      · intro hv; exact absurd (Finset.mem_univ v) hv
  have hsingle_actSum : ∀ (p : Q),
      actSum (Pi.single p 1) = match p.1 with | some v => v.1 | none => 0 := by
    intro ⟨opt, b⟩
    cases opt with
    | none =>
      simp only [actSum]
      exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun b' _ ↦ by
        rw [Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (fun h ↦ by cases congrArg Prod.fst h) 1]
        simp
    | some v =>
      simp only [actSum]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hbb'
          rw [Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (fun h ↦ hbb' (congrArg Prod.snd h)) 1]
          simp
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro v' _ hv'
        exact Finset.sum_eq_zero fun b' _ ↦ by
          rw [Pi.single_eq_of_ne (M := fun _ ↦ ℕ)
            (fun h ↦ hv' (Option.some.inj (congrArg Prod.fst h))) 1]
          simp
      · intro hv; exact absurd (Finset.mem_univ v) hv
  have hstep_inv : ∀ c c', P.Step c c' →
      actCount c' ≤ actCount c ∧ (0 < actCount c → 0 < actCount c') ∧ actSum c' = actSum c := by
    rintro c c' ⟨p, q, p', q', hdelta, hle, heq⟩
    have hc : actCount c' + actCount (Pi.single p 1) + actCount (Pi.single q 1) =
        actCount c + actCount (Pi.single p' 1) + actCount (Pi.single q' 1) := by
      have h := congrArg actCount heq
      simp only [actCount, Pi.add_apply, Finset.sum_add_distrib] at h ⊢
      omega
    have hle_ac : actCount (Pi.single p 1) + actCount (Pi.single q 1) ≤ actCount c := by
      have hsum_le : actCount (Pi.single p 1 + Pi.single q 1) ≤ actCount c :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun b _ ↦ hle (some v, b)
      simp only [actCount, Pi.add_apply, Finset.sum_add_distrib] at hsum_le ⊢
      exact hsum_le
    have hs : actSum c' + actSum (Pi.single p 1) + actSum (Pi.single q 1) =
        actSum c + actSum (Pi.single p' 1) + actSum (Pi.single q' 1) := by
      have h := congrArg actSum heq
      simp only [actSum, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib] at h ⊢
      linarith
    rw [hsingle_actCount p, hsingle_actCount q, hsingle_actCount p', hsingle_actCount q'] at hc
    rw [hsingle_actCount p, hsingle_actCount q] at hle_ac
    rw [hsingle_actSum p, hsingle_actSum q, hsingle_actSum p', hsingle_actSum q'] at hs
    rcases hdelta with ⟨v₁, v₂, hp1, hq1, h, rfl, rfl⟩ |
      ⟨v₁, v₂, hp1, hq1, _, h₁, h₂, rfl, rfl⟩ |
      ⟨v₁, v₂, hp1, hq1, _, h₁, h₂, rfl, rfl⟩ |
      ⟨v, hp1, hq1, rfl, rfl⟩
    · simp only [hp1, hq1] at hc hle_ac hs
      exact ⟨by omega, fun _ ↦ by omega, by linarith⟩
    · simp only [hp1, hq1] at hc hle_ac hs
      exact ⟨by omega, fun h ↦ by omega, by linarith⟩
    · simp only [hp1, hq1] at hc hle_ac hs
      exact ⟨by omega, fun h ↦ by omega, by linarith⟩
    · simp only [hp1, hq1] at hc hle_ac hs
      exact ⟨by omega, fun h ↦ by omega, by linarith⟩
  have hreach_inv : ∀ c c', P.Reach c c' →
      actCount c' ≤ actCount c ∧ (0 < actCount c → 0 < actCount c') ∧ actSum c' = actSum c := by
    intro c c' hr
    induction hr with
    | refl => exact ⟨le_rfl, id, rfl⟩
    | tail _ hs ih =>
      obtain ⟨h1, h2, h3⟩ := hstep_inv _ _ hs
      exact ⟨le_trans h1 ih.1, fun h0 ↦ h2 (ih.2.1 h0), h3.trans ih.2.2⟩
  have hinit_actCount : ∀ x : Α → ℕ, actCount (P.initConfig x) = ∑ a : Α, x a := by
    intro x
    have hnone0 : ∑ b : Bool, P.initConfig x (none, b) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a ha ↦ by
        cases congrArg Prod.fst (Finset.mem_filter.mp ha).2
    have htot := P.sum_initConfig x
    have : ∑ q : Q, P.initConfig x q =
        actCount (P.initConfig x) + ∑ b : Bool, P.initConfig x (none, b) := by
      rw [Fintype.sum_prod_type, Fintype.sum_option, add_comm]
    omega
  have hinit_actSum : ∀ x : Α → ℕ, actSum (P.initConfig x) = ∑ a : Α, α a * (x a : ℤ) := by
    intro x
    have h := P.sum_initConfig_int_mul x (fun q ↦ match q.1 with | some v => v.1 | none => 0)
    rw [Fintype.sum_prod_type, Fintype.sum_option] at h
    simp only [mul_zero, Finset.sum_const_zero, zero_add] at h
    exact h.trans (Finset.sum_congr rfl fun a _ ↦ by simp [P, mul_comm])
  -- Phase 1: from any `c`, merge pairs `(v₁, v₂)` with `|v₁ + v₂| ≤ 2L` until no such pair exists!
  have hmerge_maximal : ∀ c : Q → ℕ,
      ∃ c₁ : Q → ℕ, P.Reach c c₁ ∧
        ∀ (v₁ v₂ : ThrTok L) (b₁ b₂ : Bool),
          Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1 ≤ c₁ →
          2 * (L : ℤ) < v₁.1 + v₂.1 ∨ v₁.1 + v₂.1 < -2 * (L : ℤ) := by
    intro c
    induction hn : actCount c using Nat.strong_induction_on generalizing c with
    | _ n ih =>
      by_cases hex : ∃ (v₁ v₂ : ThrTok L) (b₁ b₂ : Bool),
          Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1 ≤ c ∧
          -2 * (L : ℤ) ≤ v₁.1 + v₂.1 ∧ v₁.1 + v₂.1 ≤ 2 * (L : ℤ)
      · obtain ⟨v₁, v₂, b₁, b₂, hle, hlo, hhi⟩ := hex
        let p : Q := (some v₁, b₁)
        let q : Q := (some v₂, b₂)
        let p' : Q := (some ⟨v₁.1 + v₂.1, ⟨hlo, hhi⟩⟩, decide (c_thr ≤ v₁.1 + v₂.1))
        let q' : Q := (none, decide (c_thr ≤ v₁.1 + v₂.1))
        let c1 : Q → ℕ := fun x ↦
          c x + (Pi.single (M := fun _ ↦ ℕ) p' 1 x + Pi.single (M := fun _ ↦ ℕ) q' 1 x) -
            (Pi.single (M := fun _ ↦ ℕ) p 1 x + Pi.single (M := fun _ ↦ ℕ) q 1 x)
        have hc1_eq : c1 + (Pi.single p 1 + Pi.single q 1) =
            c + (Pi.single p' 1 + Pi.single q' 1) := by
          funext x; have hx := hle x
          simp only [c1, p, q, Pi.add_apply] at hx ⊢; omega
        have hst : P.Step c c1 :=
          ⟨p, q, p', q', Or.inl ⟨v₁, v₂, rfl, rfl, ⟨hlo, hhi⟩, rfl, rfl⟩, hle, hc1_eq⟩
        have hadd_ac : ∀ a b : Q → ℕ, actCount (a + b) = actCount a + actCount b := fun a b ↦ by
          simp only [actCount, Pi.add_apply, Finset.sum_add_distrib]
        have h2 : 2 ≤ actCount c := by
          have hle_s : actCount (Pi.single p 1 + Pi.single q 1) ≤ actCount c :=
            Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun b _ ↦ hle (some v, b)
          rw [hadd_ac, hsingle_actCount p, hsingle_actCount q] at hle_s
          simp only [p, q] at hle_s
          omega
        have hac1 : actCount c1 = n - 1 := by
          have h := congrArg actCount hc1_eq
          rw [hadd_ac, hadd_ac, hadd_ac, hadd_ac, hsingle_actCount p, hsingle_actCount q,
            hsingle_actCount p', hsingle_actCount q'] at h
          simp only [p, q, p', q'] at h
          omega
        have hlt : n - 1 < n := by omega
        obtain ⟨cf, hrcf, hmax⟩ := ih (n - 1) hlt c1 hac1
        exact ⟨cf, Relation.ReflTransGen.head hst hrcf, hmax⟩
      · refine ⟨c, Relation.ReflTransGen.refl, fun v₁ v₂ b₁ b₂ hle ↦ ?_⟩
        by_contra hnot
        push Not at hnot
        exact hex ⟨v₁, v₂, b₁, b₂, hle, hnot.2, hnot.1⟩
  -- Helper: broadcast from an active agent `v` (holding output `b* = decide (c_thr ≤ v)`) to all
  -- passive agents whose bit differs from `b*`!
  have hbroadcast_passive : ∀ (c : Q → ℕ) (bstar : Bool),
      (∀ v : ThrTok L, ∀ b : Bool, 0 < c (some v, b) → decide (c_thr ≤ v.1) = bstar ∧ b = bstar) →
      0 < actCount c →
      ∃ c' : Q → ℕ, P.Reach c c' ∧
        (∀ v : ThrTok L, ∀ b : Bool, 0 < c' (some v, b) → 0 < c (some v, b)) ∧
        (∀ q : Q, 0 < c' q → q.2 = bstar) := by
    intro c bstar hact_ok hac_pos
    let badPass : (Q → ℕ) → ℕ := fun d ↦ d (none, !bstar)
    suffices hdec : ∀ (k : ℕ) (d : Q → ℕ), badPass d = k →
        (∀ v : ThrTok L, ∀ b : Bool, 0 < d (some v, b) → 0 < c (some v, b)) →
        0 < actCount d →
        ∃ c' : Q → ℕ, P.Reach d c' ∧
          (∀ v : ThrTok L, ∀ b : Bool, 0 < c' (some v, b) → 0 < c (some v, b)) ∧
          badPass c' = 0 by
      obtain ⟨c', hrc', hsub, hbad0⟩ := hdec (badPass c) c rfl (fun _ _ h ↦ h) hac_pos
      refine ⟨c', hrc', hsub, fun ⟨opt, b⟩ hpos ↦ ?_⟩
      cases opt with
      | some v => exact (hact_ok v b (hsub v b hpos)).2
      | none =>
        by_contra hne
        have hbe : b = !bstar := by
          cases b <;> cases bstar <;> first | rfl | exact absurd rfl hne
        subst hbe
        dsimp only [badPass] at hbad0
        omega
    intro k
    induction k with
    | zero =>
      intro d hbad hsub _
      exact ⟨d, Relation.ReflTransGen.refl, hsub, hbad⟩
    | succ k ih =>
      intro d hbad hsub hac_d
      have hex_act : ∃ v b, 0 < d (some v, b) := by
        by_contra hn; push Not at hn
        have : actCount d = 0 := Finset.sum_eq_zero fun v _ ↦
          Finset.sum_eq_zero fun b _ ↦ Nat.le_zero.mp (hn v b)
        omega
      obtain ⟨v, b, hv_pos⟩ := hex_act
      have ⟨hvb_dec, hvb_eq⟩ := hact_ok v b (hsub v b hv_pos)
      subst b
      let p : Q := (some v, bstar)
      let q : Q := (none, !bstar)
      let p' : Q := (some v, bstar)
      let q' : Q := (none, bstar)
      have hpq_ne : p ≠ q := fun h ↦ by cases congrArg Prod.fst h
      have hq_pos : 0 < d q := by dsimp only [badPass] at hbad; dsimp only [q]; omega
      have hleQ : Pi.single p 1 + Pi.single q 1 ≤ d := by
        intro x
        by_cases hxp : x = p
        · subst hxp; simp [Pi.single_eq_of_ne hpq_ne]; dsimp only [p]; omega
        · by_cases hxq : x = q
          · subst hxq; simp [Pi.single_eq_of_ne hpq_ne.symm]; omega
          · simp [Pi.single_eq_of_ne hxp, Pi.single_eq_of_ne hxq]
      let d1 : Q → ℕ := fun x ↦
        d x + (Pi.single (M := fun _ ↦ ℕ) p' 1 x + Pi.single (M := fun _ ↦ ℕ) q' 1 x) -
          (Pi.single (M := fun _ ↦ ℕ) p 1 x + Pi.single (M := fun _ ↦ ℕ) q 1 x)
      have hd1_eq : d1 + (Pi.single p 1 + Pi.single q 1) =
          d + (Pi.single p' 1 + Pi.single q' 1) := by
        funext x; have hx := hleQ x; simp only [d1, Pi.add_apply] at hx ⊢; omega
      have hst : P.Step d d1 :=
        ⟨p, q, p', q', Or.inr (Or.inr (Or.inr ⟨v, rfl, rfl, by simp [p', hvb_dec],
          by simp [q', hvb_dec]⟩)), hleQ, hd1_eq⟩
      have hsub1 : ∀ v' b', 0 < d1 (some v', b') → 0 < c (some v', b') := by
        intro v' b' hpos'
        have hx := congrFun hd1_eq (some v', b')
        simp only [p, q, p', q', Pi.add_apply] at hx
        have h1 : Pi.single (M := fun _ : Q ↦ ℕ) (none, !bstar) 1 (some v', b') = 0 :=
          Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.fst h) 1
        have h2 : Pi.single (M := fun _ : Q ↦ ℕ) (none, bstar) 1 (some v', b') = 0 :=
          Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.fst h) 1
        rw [h1, h2] at hx
        exact hsub v' b' (by omega)
      have hbad1 : badPass d1 = k := by
        have hx := congrFun hd1_eq (none, !bstar)
        simp only [p, q, p', q', Pi.add_apply] at hx
        have h1 : Pi.single (M := fun _ : Q ↦ ℕ) (some v, bstar) 1 (none, !bstar) = 0 :=
          Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.fst h) 1
        have h2 : Pi.single (M := fun _ : Q ↦ ℕ) (none, bstar) 1 (none, !bstar) = 0 :=
          Pi.single_eq_of_ne (fun h ↦ by cases bstar <;> cases congrArg Prod.snd h) 1
        have h3 : Pi.single (M := fun _ : Q ↦ ℕ) (none, !bstar) 1 (none, !bstar) = 1 :=
          Pi.single_eq_same _ _
        rw [h1, h2, h3] at hx
        dsimp only [badPass] at hbad ⊢
        omega
      obtain ⟨_, hac_d1, _⟩ := hstep_inv d d1 hst
      obtain ⟨cf, hrcf, hsubf, hbadf⟩ := ih d1 hbad1 hsub1 (hac_d1 hac_d)
      exact ⟨cf, Relation.ReflTransGen.head hst hrcf, hsubf, hbadf⟩
  -- Helper: when every active token in `c` lies in `[L, 2L]` (resp. `[-2L, -L]`) and every
  -- agent outputs `true` (resp. `false`), `c` is output-stable!
  have hstable_high : ∀ c : Q → ℕ,
      (∀ v : ThrTok L, ∀ b : Bool, 0 < c (some v, b) → (L : ℤ) ≤ v.1 ∧ b = true) →
      (∀ b : Bool, 0 < c (none, b) → b = true) →
      P.IsOutputStable true c := by
    intro c hact hpass d hrd
    suffices hinv : (∀ v : ThrTok L, ∀ b : Bool, 0 < d (some v, b) → (L : ℤ) ≤ v.1 ∧ b = true) ∧
        (∀ b : Bool, 0 < d (none, b) → b = true) by
      intro ⟨opt, b⟩ hpos
      cases opt with
      | some v => exact (hinv.1 v b hpos).2
      | none => exact hinv.2 b hpos
    induction hrd with
    | refl => exact ⟨hact, hpass⟩
    | @tail d₁ d₂ _ hst ih =>
      rcases hst with ⟨p, q, p', q', hdelta, hle, heq⟩
      have hp_pos : 0 < d₁ p := by have := hle p; simp at this; omega
      have hq_pos : 0 < d₁ q := by have := hle q; simp at this; omega
      have hkeep : ∀ x : Q, 0 < d₂ x → 0 < d₁ x ∨ x = p' ∨ x = q' := by
        intro x hx
        by_cases h1 : x = p'
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : x = q'
          · exact Or.inr (Or.inr h2)
          · left
            have he := congrFun heq x
            simp only [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero] at he
            omega
      rcases hdelta with ⟨v₁, v₂, hp1, hq1, h, rfl, rfl⟩ |
        ⟨v₁, v₂, hp1, hq1, hgt, h₁, h₂, rfl, rfl⟩ |
        ⟨v₁, v₂, hp1, hq1, hlt, _, _, rfl, rfl⟩ |
        ⟨v, hp1, hq1, rfl, rfl⟩
      · have hp_eq : p = (some v₁, p.2) := Prod.ext hp1 rfl
        have hq_eq : q = (some v₂, q.2) := Prod.ext hq1 rfl
        have hv1 : (L : ℤ) ≤ v₁.1 := (ih.1 v₁ p.2 (hp_eq ▸ hp_pos)).1
        have hv2 : (L : ℤ) ≤ v₂.1 := (ih.1 v₂ q.2 (hq_eq ▸ hq_pos)).1
        have hdec : decide (c_thr ≤ v₁.1 + v₂.1) = true := by
          rw [decide_eq_true_eq]; rw [abs_lt] at hc_lt_L; omega
        constructor
        · intro v b hpos
          rcases hkeep (some v, b) hpos with hprev | h1 | h2
          · exact ih.1 v b hprev
          · injection h1 with hv hb
            have hv' : v.1 = v₁.1 + v₂.1 := congrArg Subtype.val (Option.some.inj hv)
            exact ⟨by omega, hb.trans hdec⟩
          · cases h2
        · intro b hpos
          rcases hkeep (none, b) hpos with hprev | h1 | h2
          · exact ih.2 b hprev
          · cases h1
          · injection h2 with _ hb; exact hb.trans hdec
      · constructor
        · intro v b hpos
          rcases hkeep (some v, b) hpos with hprev | h1 | h2
          · exact ih.1 v b hprev
          · injection h1 with hv hb
            have hv' : v.1 = (v₁.1 + v₂.1) / 2 := congrArg Subtype.val (Option.some.inj hv)
            exact ⟨by omega, hb⟩
          · injection h2 with hv hb
            have hv' : v.1 = v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 :=
              congrArg Subtype.val (Option.some.inj hv)
            exact ⟨by omega, hb⟩
        · intro b hpos
          rcases hkeep (none, b) hpos with hprev | h1 | h2
          · exact ih.2 b hprev
          · cases h1
          · cases h2
      · exfalso
        have hp_eq : p = (some v₁, p.2) := Prod.ext hp1 rfl
        have hq_eq : q = (some v₂, q.2) := Prod.ext hq1 rfl
        have hv1 : (L : ℤ) ≤ v₁.1 := (ih.1 v₁ p.2 (hp_eq ▸ hp_pos)).1
        have hv2 : (L : ℤ) ≤ v₂.1 := (ih.1 v₂ q.2 (hq_eq ▸ hq_pos)).1
        omega
      · have hp_eq : p = (some v, p.2) := Prod.ext hp1 rfl
        have hv : (L : ℤ) ≤ v.1 := (ih.1 v p.2 (hp_eq ▸ hp_pos)).1
        have hdec : decide (c_thr ≤ v.1) = true := by
          rw [decide_eq_true_eq]; rw [abs_lt] at hc_lt_L; omega
        constructor
        · intro v' b hpos
          rcases hkeep (some v', b) hpos with hprev | h1 | h2
          · exact ih.1 v' b hprev
          · injection h1 with hv' hb
            have hv'' := Option.some.inj hv'
            exact ⟨hv'' ▸ hv, hb.trans hdec⟩
          · cases h2
        · intro b hpos
          rcases hkeep (none, b) hpos with hprev | h1 | h2
          · exact ih.2 b hprev
          · cases h1
          · injection h2 with _ hb; exact hb.trans hdec
  have hstable_low : ∀ c : Q → ℕ,
      (∀ v : ThrTok L, ∀ b : Bool, 0 < c (some v, b) → v.1 ≤ -(L : ℤ) ∧ b = false) →
      (∀ b : Bool, 0 < c (none, b) → b = false) →
      P.IsOutputStable false c := by
    intro c hact hpass d hrd
    suffices hinv : (∀ v : ThrTok L, ∀ b : Bool, 0 < d (some v, b) → v.1 ≤ -(L : ℤ) ∧ b = false) ∧
        (∀ b : Bool, 0 < d (none, b) → b = false) by
      intro ⟨opt, b⟩ hpos
      cases opt with
      | some v => exact (hinv.1 v b hpos).2
      | none => exact hinv.2 b hpos
    induction hrd with
    | refl => exact ⟨hact, hpass⟩
    | @tail d₁ d₂ _ hst ih =>
      rcases hst with ⟨p, q, p', q', hdelta, hle, heq⟩
      have hp_pos : 0 < d₁ p := by have := hle p; simp at this; omega
      have hq_pos : 0 < d₁ q := by have := hle q; simp at this; omega
      have hkeep : ∀ x : Q, 0 < d₂ x → 0 < d₁ x ∨ x = p' ∨ x = q' := by
        intro x hx
        by_cases h1 : x = p'
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : x = q'
          · exact Or.inr (Or.inr h2)
          · left
            have he := congrFun heq x
            simp only [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero] at he
            omega
      rcases hdelta with ⟨v₁, v₂, hp1, hq1, h, rfl, rfl⟩ |
        ⟨v₁, v₂, hp1, hq1, hgt, _, _, rfl, rfl⟩ |
        ⟨v₁, v₂, hp1, hq1, hlt, h₁, h₂, rfl, rfl⟩ |
        ⟨v, hp1, hq1, rfl, rfl⟩
      · have hp_eq : p = (some v₁, p.2) := Prod.ext hp1 rfl
        have hq_eq : q = (some v₂, q.2) := Prod.ext hq1 rfl
        have hv1 : v₁.1 ≤ -(L : ℤ) := (ih.1 v₁ p.2 (hp_eq ▸ hp_pos)).1
        have hv2 : v₂.1 ≤ -(L : ℤ) := (ih.1 v₂ q.2 (hq_eq ▸ hq_pos)).1
        have hdec : decide (c_thr ≤ v₁.1 + v₂.1) = false := by
          rw [decide_eq_false_iff_not]; rw [abs_lt] at hc_lt_L; omega
        constructor
        · intro v b hpos
          rcases hkeep (some v, b) hpos with hprev | h1 | h2
          · exact ih.1 v b hprev
          · injection h1 with hv hb
            have hv' : v.1 = v₁.1 + v₂.1 := congrArg Subtype.val (Option.some.inj hv)
            exact ⟨by omega, hb.trans hdec⟩
          · cases h2
        · intro b hpos
          rcases hkeep (none, b) hpos with hprev | h1 | h2
          · exact ih.2 b hprev
          · cases h1
          · injection h2 with _ hb; exact hb.trans hdec
      · exfalso
        have hp_eq : p = (some v₁, p.2) := Prod.ext hp1 rfl
        have hq_eq : q = (some v₂, q.2) := Prod.ext hq1 rfl
        have hv1 : v₁.1 ≤ -(L : ℤ) := (ih.1 v₁ p.2 (hp_eq ▸ hp_pos)).1
        have hv2 : v₂.1 ≤ -(L : ℤ) := (ih.1 v₂ q.2 (hq_eq ▸ hq_pos)).1
        omega
      · constructor
        · intro v b hpos
          rcases hkeep (some v, b) hpos with hprev | h1 | h2
          · exact ih.1 v b hprev
          · injection h1 with hv hb
            have hv' : v.1 = (v₁.1 + v₂.1) / 2 := congrArg Subtype.val (Option.some.inj hv)
            exact ⟨by omega, hb⟩
          · injection h2 with hv hb
            have hv' : v.1 = v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 :=
              congrArg Subtype.val (Option.some.inj hv)
            exact ⟨by omega, hb⟩
        · intro b hpos
          rcases hkeep (none, b) hpos with hprev | h1 | h2
          · exact ih.2 b hprev
          · cases h1
          · cases h2
      · have hp_eq : p = (some v, p.2) := Prod.ext hp1 rfl
        have hv : v.1 ≤ -(L : ℤ) := (ih.1 v p.2 (hp_eq ▸ hp_pos)).1
        have hdec : decide (c_thr ≤ v.1) = false := by
          rw [decide_eq_false_iff_not]; rw [abs_lt] at hc_lt_L; omega
        constructor
        · intro v' b hpos
          rcases hkeep (some v', b) hpos with hprev | h1 | h2
          · exact ih.1 v' b hprev
          · injection h1 with hv' hb
            have hv'' := Option.some.inj hv'
            exact ⟨hv'' ▸ hv, hb.trans hdec⟩
          · cases h2
        · intro b hpos
          rcases hkeep (none, b) hpos with hprev | h1 | h2
          · exact ih.2 b hprev
          · cases h1
          · injection h2 with _ hb; exact hb.trans hdec
  -- Main proof for any `x ≠ 0`!
  have hmain : ∀ x : Α → ℕ, x ≠ 0 →
      P.StablyComputesFrom (P.initConfig x) (decide (c_thr ≤ ∑ a : Α, α a * (x a : ℤ))) := by
    intro x hx c hrc
    let S : ℤ := ∑ a : Α, α a * (x a : ℤ)
    have hsum_pos : 0 < ∑ a : Α, x a := by
      by_contra h0; apply hx; funext a
      exact (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp (not_lt.mp h0))) a (Finset.mem_univ a)
    obtain ⟨c₁, hrc₁, hmax⟩ := hmerge_maximal c
    have hrc_tot : P.Reach (P.initConfig x) c₁ := Relation.ReflTransGen.trans hrc hrc₁
    obtain ⟨_, hac₁_pos_fn, hsum₁⟩ := hreach_inv _ _ hrc_tot
    have hac₁_pos : 0 < actCount c₁ := hac₁_pos_fn (by rw [hinit_actCount]; exact hsum_pos)
    rw [hinit_actSum] at hsum₁
    -- Since `hmax` holds, all active tokens in `c₁` have the SAME sign!
    have hsame_sign : (∀ v b, 0 < c₁ (some v, b) → 0 ≤ v.1) ∨
        (∀ v b, 0 < c₁ (some v, b) → v.1 ≤ 0) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨v₁, b₁, hpos1, hlt0⟩, ⟨v₂, b₂, hpos2, hgt0⟩⟩ := hnot
      have hne : (some v₁, b₁) ≠ (some v₂, b₂) := fun h ↦ by
        have := congrArg (fun x : Q ↦ match x.1 with | some v => v.1 | none => 0) h
        dsimp at this; omega
      have hle : Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1 ≤ c₁ := by
        intro z
        by_cases hz1 : z = (some v₁, b₁)
        · subst hz1; simp [Pi.single_eq_of_ne hne]; omega
        · by_cases hz2 : z = (some v₂, b₂)
          · subst hz2; simp [Pi.single_eq_of_ne hne.symm]; omega
          · simp [Pi.single_eq_of_ne hz1, Pi.single_eq_of_ne hz2]
      have hbad := hmax v₁ v₂ b₁ b₂ hle
      have hv1b := v₁.2
      have hv2b := v₂.2
      omega
    -- Split into 3 cases on `S`: `S > 2L`, `S < -2L`, and `-2L ≤ S ≤ 2L`!
    by_cases hShi : 2 * (L : ℤ) < S
    · -- Case 1: `S > 2L` (output = `true`).
      have hdecS : decide (c_thr ≤ S) = true := by
        rw [decide_eq_true_eq]; rw [abs_lt] at hc_lt_L; omega
      rw [hdecS]
      -- All active tokens in `c₁` must be `≥ 0` (otherwise `actSum c₁ ≤ 0 < 2L < S`).
      have hall_nonneg : ∀ v b, 0 < c₁ (some v, b) → 0 ≤ v.1 := by
        rcases hsame_sign with h | h
        · exact h
        · exfalso
          have hle0 : actSum c₁ ≤ 0 := Finset.sum_nonpos fun v _ ↦ Finset.sum_nonpos fun b _ ↦ by
            by_cases hpos : 0 < c₁ (some v, b)
            · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (h v b hpos)
            · have hz : c₁ (some v, b) = 0 := by omega
              simp [hz]
          omega
      -- Every pair of active tokens in `c₁` has `v₁ + v₂ > 2L`!
      have hpair_gt : ∀ v₁ v₂ b₁ b₂,
          Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1 ≤ c₁ →
          2 * (L : ℤ) < v₁.1 + v₂.1 := by
        intro v₁ v₂ b₁ b₂ hle
        rcases hmax v₁ v₂ b₁ b₂ hle with h | h
        · exact h
        · have h1 := hall_nonneg v₁ b₁ (by have := hle (some v₁, b₁); simp at this; omega)
          have h2 := hall_nonneg v₂ b₂ (by have := hle (some v₂, b₂); simp at this; omega)
          omega
      -- First eliminate the at-most-one active token `< L` (if any) by one halving split!
      have hgeL_reach : ∃ c₂ : Q → ℕ, P.Reach c₁ c₂ ∧
          ∀ v b, 0 < c₂ (some v, b) → (L : ℤ) ≤ v.1 := by
        by_cases hex_lt : ∃ v₁ b₁, 0 < c₁ (some v₁, b₁) ∧ v₁.1 < (L : ℤ)
        · obtain ⟨v₁, b₁, hpos1, hv1_lt⟩ := hex_lt
          -- Since `v₁ < L`, `c₁ (some v₁, b₁) = 1`, and `S > 2L > v₁` gives another active token.
          have h1eq : c₁ (some v₁, b₁) = 1 := by
            by_contra hne
            have hge2 : 2 ≤ c₁ (some v₁, b₁) := by omega
            have hle : Pi.single (some v₁, b₁) 1 + Pi.single (some v₁, b₁) 1 ≤ c₁ := by
              intro z; by_cases hz : z = (some v₁, b₁)
              · subst hz; simp [hge2]
              · simp [Pi.single_eq_of_ne hz]
            have := hpair_gt v₁ v₁ b₁ b₁ hle; omega
          have hex2 : ∃ v₂ b₂, (v₂, b₂) ≠ (v₁, b₁) ∧ 0 < c₁ (some v₂, b₂) := by
            by_contra hn; push Not at hn
            have hsum_eq : actSum c₁ = v₁.1 := by
              simp only [actSum]
              rw [Finset.sum_eq_single v₁]
              · rw [Finset.sum_eq_single b₁]
                · simp [h1eq]
                · intro b' _ hb'; have := hn v₁ b' (by simp [hb']); simp [Nat.le_zero.mp this]
                · intro h; exact absurd (Finset.mem_univ b₁) h
              · intro v' _ hv'
                exact Finset.sum_eq_zero fun b' _ ↦ by
                  have := hn v' b' (by simp [hv']); simp [Nat.le_zero.mp this]
              · intro h; exact absurd (Finset.mem_univ v₁) h
            omega
          obtain ⟨v₂, b₂, hne2, hpos2⟩ := hex2
          have hneQ : (some v₁, b₁) ≠ (some v₂, b₂) := fun h ↦ hne2 (by
            have h1 := Option.some.inj (congrArg Prod.fst h)
            have h2 := congrArg Prod.snd h
            exact Prod.ext h1.symm h2.symm)
          have hleQ : Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1 ≤ c₁ := by
            intro z
            by_cases hz1 : z = (some v₁, b₁)
            · subst hz1; simp [Pi.single_eq_of_ne hneQ]; omega
            · by_cases hz2 : z = (some v₂, b₂)
              · subst hz2; simp [Pi.single_eq_of_ne hneQ.symm]; omega
              · simp [Pi.single_eq_of_ne hz1, Pi.single_eq_of_ne hz2]
          have hgt2L : 2 * (L : ℤ) < v₁.1 + v₂.1 := hpair_gt v₁ v₂ b₁ b₂ hleQ
          have hv1b := v₁.2; have hv2b := v₂.2
          have h1b : -2 * (L : ℤ) ≤ (v₁.1 + v₂.1) / 2 ∧ (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ) := by omega
          have h2b : -2 * (L : ℤ) ≤ v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 ∧
              v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ) := by omega
          let p' : Q := (some ⟨(v₁.1 + v₂.1) / 2, h1b⟩, true)
          let q' : Q := (some ⟨v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2, h2b⟩, true)
          let c₂ : Q → ℕ := fun x ↦
            c₁ x + (Pi.single (M := fun _ ↦ ℕ) p' 1 x + Pi.single (M := fun _ ↦ ℕ) q' 1 x) -
              (Pi.single (M := fun _ ↦ ℕ) (some v₁, b₁) 1 x +
                Pi.single (M := fun _ ↦ ℕ) (some v₂, b₂) 1 x)
          have hc₂_eq : c₂ + (Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1) =
              c₁ + (Pi.single p' 1 + Pi.single q' 1) := by
            funext x; have hx := hleQ x; simp only [c₂, Pi.add_apply] at hx ⊢; omega
          have hst : P.Step c₁ c₂ :=
            ⟨(some v₁, b₁), (some v₂, b₂), p', q',
             Or.inr (Or.inl ⟨v₁, v₂, rfl, rfl, hgt2L, h1b, h2b, rfl, rfl⟩), hleQ, hc₂_eq⟩
          refine ⟨c₂, Relation.ReflTransGen.single hst, fun v b hpos ↦ ?_⟩
          by_cases h1 : (some v, b) = p'
          · dsimp only [p'] at h1
            injection h1 with hv _
            have hv_eq : v.1 = (v₁.1 + v₂.1) / 2 := congrArg Subtype.val (Option.some.inj hv)
            omega
          · by_cases h2 : (some v, b) = q'
            · dsimp only [q'] at h2
              injection h2 with hv _
              have hv_eq : v.1 = v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 :=
                congrArg Subtype.val (Option.some.inj hv)
              omega
            · have hx := congrFun hc₂_eq (some v, b)
              simp only [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
                add_zero] at hx
              have hne1 : (some v, b) ≠ (some v₁, b₁) := by
                intro heq
                rw [heq] at hx hpos
                simp only [Pi.single_eq_same, Pi.single_eq_of_ne hneQ] at hx
                omega
              have hpos_c1 : 0 < c₁ (some v, b) := by omega
              -- Any OTHER active token in `c₁` must be `≥ L` (else `v₁ + v < 2L`!)
              have hle_v : Pi.single (some v₁, b₁) 1 + Pi.single (some v, b) 1 ≤ c₁ := by
                intro z
                by_cases hz1 : z = (some v₁, b₁)
                · subst hz1; simp [Pi.single_eq_of_ne hne1.symm]; omega
                · by_cases hz2 : z = (some v, b)
                  · subst hz2; simp [Pi.single_eq_of_ne hne1]; omega
                  · simp [Pi.single_eq_of_ne hz1, Pi.single_eq_of_ne hz2]
              have := hpair_gt v₁ v b₁ b hle_v
              omega
        · push Not at hex_lt
          exact ⟨c₁, Relation.ReflTransGen.refl, hex_lt⟩
      obtain ⟨c₂, hrc₂, hgeL₂⟩ := hgeL_reach
      -- Next flip all active agents with `b = false` to `true` (since `actSum = S > 2L`, there are
      -- always `≥ 2` active agents, so any `(some v, false)` can pair with another active agent,
      -- merging or splitting into `[L, 2L]` with `out = true`!).
      have hfix_act : ∀ (k : ℕ) (d : Q → ℕ), (∑ v : ThrTok L, d (some v, false)) = k →
          actSum d = S → (∀ v b, 0 < d (some v, b) → (L : ℤ) ≤ v.1) →
          ∃ d' : Q → ℕ, P.Reach d d' ∧
            (∀ v b, 0 < d' (some v, b) → (L : ℤ) ≤ v.1 ∧ b = true) := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro d hkf hsumd hgeL
          by_cases hk0 : k = 0
          · refine ⟨d, Relation.ReflTransGen.refl, fun v b hpos ↦ ⟨hgeL v b hpos, ?_⟩⟩
            cases b with
            | true => rfl
            | false =>
              have hle := Finset.single_le_sum (f := fun v ↦ d (some v, false))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
              omega
          · -- Pick an active agent `(some v₁, false)` and another active agent `(some v₂, b₂)`.
            have hex1 : ∃ v₁, 0 < d (some v₁, false) := by
              by_contra hn; push Not at hn
              have : ∑ v : ThrTok L, d (some v, false) = 0 :=
                Finset.sum_eq_zero fun v _ ↦ Nat.le_zero.mp (hn v)
              omega
            obtain ⟨v₁, hv1_pos⟩ := hex1
            have hac_ge2 : 2 ≤ actCount d := by
              have hle_2L : actSum d ≤ (actCount d : ℤ) * (2 * (L : ℤ)) := by
                simp only [actSum, actCount, Nat.cast_sum, Finset.sum_mul]
                refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
                exact mul_le_mul_of_nonneg_left v.2.2 (Nat.cast_nonneg _)
              nlinarith
            have hex2 : ∃ v₂ b₂, Pi.single (some v₁, false) 1 + Pi.single (some v₂, b₂) 1 ≤ d := by
              by_cases h2self : 2 ≤ d (some v₁, false)
              · refine ⟨v₁, false, fun z ↦ ?_⟩
                by_cases hz : z = (some v₁, false)
                · subst hz; simp [h2self]
                · simp [Pi.single_eq_of_ne hz]
              · have h1eq : d (some v₁, false) = 1 := by omega
                have hex_other : ∃ v₂ b₂, (v₂, b₂) ≠ (v₁, false) ∧ 0 < d (some v₂, b₂) := by
                  by_contra hn; push Not at hn
                  have hac1 : actCount d = 1 := by
                    simp only [actCount]
                    rw [Finset.sum_eq_single v₁]
                    · rw [Finset.sum_eq_single false]
                      · exact h1eq
                      · intro b' _ hb'; exact Nat.le_zero.mp (hn v₁ b' (by simp [hb']))
                      · intro h; exact absurd (Finset.mem_univ false) h
                    · intro v' _ hv'
                      exact Finset.sum_eq_zero fun b' _ ↦ Nat.le_zero.mp (hn v' b' (by simp [hv']))
                    · intro h; exact absurd (Finset.mem_univ v₁) h
                  omega
                obtain ⟨v₂, b₂, hne, hpos2⟩ := hex_other
                have hneQ : (some v₁, false) ≠ (some v₂, b₂) := fun h ↦ hne (Prod.ext
                  (Option.some.inj (congrArg Prod.fst h)).symm (congrArg Prod.snd h).symm)
                refine ⟨v₂, b₂, fun z ↦ ?_⟩
                by_cases hz1 : z = (some v₁, false)
                · subst hz1; simp [Pi.single_eq_of_ne hneQ]; omega
                · by_cases hz2 : z = (some v₂, b₂)
                  · subst hz2; simp [Pi.single_eq_of_ne hneQ.symm]; omega
                  · simp [Pi.single_eq_of_ne hz1, Pi.single_eq_of_ne hz2]
            obtain ⟨v₂, b₂, hleQ⟩ := hex2
            have hv1L : (L : ℤ) ≤ v₁.1 := hgeL v₁ false hv1_pos
            have hv2L := hgeL v₂ b₂ (by have := hleQ (some v₂, b₂); simp at this; omega)
            have hv1b := v₁.2; have hv2b := v₂.2
            by_cases hle2L : v₁.1 + v₂.1 ≤ 2 * (L : ℤ)
            · -- Merge: produces `(some (v₁ + v₂), true)` and `(none, true)`!
              have hdec : decide (c_thr ≤ v₁.1 + v₂.1) = true := by
                rw [decide_eq_true_eq]; rw [abs_lt] at hc_lt_L; omega
              let p' : Q := (some ⟨v₁.1 + v₂.1, by omega⟩, true)
              let q' : Q := (none, true)
              let d1 : Q → ℕ := fun x ↦
                d x + (Pi.single (M := fun _ ↦ ℕ) p' 1 x + Pi.single (M := fun _ ↦ ℕ) q' 1 x) -
                  (Pi.single (M := fun _ ↦ ℕ) (some v₁, false) 1 x +
                    Pi.single (M := fun _ ↦ ℕ) (some v₂, b₂) 1 x)
              have hd1_eq : d1 + (Pi.single (some v₁, false) 1 + Pi.single (some v₂, b₂) 1) =
                  d + (Pi.single p' 1 + Pi.single q' 1) := by
                funext x; have hx := hleQ x; simp only [d1, Pi.add_apply] at hx ⊢; omega
              have hst : P.Step d d1 :=
                ⟨(some v₁, false), (some v₂, b₂), p', q',
                 Or.inl ⟨v₁, v₂, rfl, rfl, by omega, by simp [p', hdec], by simp [q', hdec]⟩,
                 hleQ, hd1_eq⟩
              have hk_lt : (∑ v : ThrTok L, d1 (some v, false)) < k := by
                have h := congrArg (fun f : Q → ℕ ↦ ∑ v : ThrTok L, f (some v, false)) hd1_eq
                simp only [Pi.add_apply, Finset.sum_add_distrib] at h
                have hp'_0 : ∑ v : ThrTok L,
                    Pi.single (M := fun _ : Q ↦ ℕ) p' 1 (some v, false) = 0 :=
                  Finset.sum_eq_zero fun v _ ↦
                    Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.snd h) 1
                have hq'_0 : ∑ v : ThrTok L,
                    Pi.single (M := fun _ : Q ↦ ℕ) q' 1 (some v, false) = 0 :=
                  Finset.sum_eq_zero fun v _ ↦
                    Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.fst h) 1
                have hp_1 : ∑ v : ThrTok L,
                    Pi.single (M := fun _ : Q ↦ ℕ) (some v₁, false) 1 (some v, false) = 1 := by
                  rw [Finset.sum_eq_single v₁]; · simp
                  · intro v _ hv
                    exact Pi.single_eq_of_ne (fun h ↦ hv (Option.some.inj (congrArg Prod.fst h))) 1
                  · intro hm; exact absurd (Finset.mem_univ v₁) hm
                rw [hp'_0, hq'_0, hp_1] at h
                omega
              have hgeL1 : ∀ v b, 0 < d1 (some v, b) → (L : ℤ) ≤ v.1 := by
                intro v b hpos
                by_cases h1 : (some v, b) = p'
                · dsimp only [p'] at h1
                  injection h1 with hv _
                  have hv_eq : v.1 = v₁.1 + v₂.1 := congrArg Subtype.val (Option.some.inj hv)
                  omega
                · have hx := congrFun hd1_eq (some v, b)
                  have hq0 : Pi.single (M := fun _ : Q ↦ ℕ) q' 1 (some v, b) = 0 :=
                    Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.fst h) 1
                  simp only [Pi.add_apply, Pi.single_eq_of_ne h1, hq0, add_zero] at hx
                  exact hgeL v b (by omega)
              obtain ⟨df, hrdf, hokf⟩ :=
                ih _ hk_lt d1 rfl ((hstep_inv d d1 hst).2.2.trans hsumd) hgeL1
              exact ⟨df, Relation.ReflTransGen.head hst hrdf, hokf⟩
            · -- Halving split: produces two active tokens in `[L, 2L]` both with `out = true`!
              have hgt2L : 2 * (L : ℤ) < v₁.1 + v₂.1 := by omega
              have h1b : -2 * (L : ℤ) ≤ (v₁.1 + v₂.1) / 2 ∧
                  (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ) := by omega
              have h2b : -2 * (L : ℤ) ≤ v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 ∧
                  v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ) := by omega
              let p' : Q := (some ⟨(v₁.1 + v₂.1) / 2, h1b⟩, true)
              let q' : Q := (some ⟨v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2, h2b⟩, true)
              let d1 : Q → ℕ := fun x ↦
                d x + (Pi.single (M := fun _ ↦ ℕ) p' 1 x + Pi.single (M := fun _ ↦ ℕ) q' 1 x) -
                  (Pi.single (M := fun _ ↦ ℕ) (some v₁, false) 1 x +
                    Pi.single (M := fun _ ↦ ℕ) (some v₂, b₂) 1 x)
              have hd1_eq : d1 + (Pi.single (some v₁, false) 1 + Pi.single (some v₂, b₂) 1) =
                  d + (Pi.single p' 1 + Pi.single q' 1) := by
                funext x; have hx := hleQ x; simp only [d1, Pi.add_apply] at hx ⊢; omega
              have hst : P.Step d d1 :=
                ⟨(some v₁, false), (some v₂, b₂), p', q',
                 Or.inr (Or.inl ⟨v₁, v₂, rfl, rfl, hgt2L, h1b, h2b, rfl, rfl⟩), hleQ, hd1_eq⟩
              have hk_lt : (∑ v : ThrTok L, d1 (some v, false)) < k := by
                have h := congrArg (fun f : Q → ℕ ↦ ∑ v : ThrTok L, f (some v, false)) hd1_eq
                simp only [Pi.add_apply, Finset.sum_add_distrib] at h
                have hp'_0 : ∑ v : ThrTok L,
                    Pi.single (M := fun _ : Q ↦ ℕ) p' 1 (some v, false) = 0 :=
                  Finset.sum_eq_zero fun v _ ↦
                    Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.snd h) 1
                have hq'_0 : ∑ v : ThrTok L,
                    Pi.single (M := fun _ : Q ↦ ℕ) q' 1 (some v, false) = 0 :=
                  Finset.sum_eq_zero fun v _ ↦
                    Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.snd h) 1
                have hp_1 : ∑ v : ThrTok L,
                    Pi.single (M := fun _ : Q ↦ ℕ) (some v₁, false) 1 (some v, false) = 1 := by
                  rw [Finset.sum_eq_single v₁]; · simp
                  · intro v _ hv
                    exact Pi.single_eq_of_ne (fun h ↦ hv (Option.some.inj (congrArg Prod.fst h))) 1
                  · intro hm; exact absurd (Finset.mem_univ v₁) hm
                rw [hp'_0, hq'_0, hp_1] at h
                omega
              have hgeL1 : ∀ v b, 0 < d1 (some v, b) → (L : ℤ) ≤ v.1 := by
                intro v b hpos
                by_cases h1 : (some v, b) = p'
                · dsimp only [p'] at h1
                  injection h1 with hv _
                  have hv_eq : v.1 = (v₁.1 + v₂.1) / 2 :=
                    congrArg Subtype.val (Option.some.inj hv)
                  omega
                · by_cases h2 : (some v, b) = q'
                  · dsimp only [q'] at h2
                    injection h2 with hv _
                    have hv_eq : v.1 = v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 :=
                      congrArg Subtype.val (Option.some.inj hv)
                    omega
                  · have hx := congrFun hd1_eq (some v, b)
                    simp only [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
                      add_zero] at hx
                    exact hgeL v b (by omega)
              obtain ⟨df, hrdf, hokf⟩ :=
                ih _ hk_lt d1 rfl ((hstep_inv d d1 hst).2.2.trans hsumd) hgeL1
              exact ⟨df, Relation.ReflTransGen.head hst hrdf, hokf⟩
      obtain ⟨c₃, hrc₃, hact₃⟩ :=
        hfix_act _ c₂ rfl ((hreach_inv c₁ c₂ hrc₂).2.2.trans hsum₁) hgeL₂
      have hac₃ : 0 < actCount c₃ :=
        (hreach_inv c₁ c₃ (Relation.ReflTransGen.trans hrc₂ hrc₃)).2.1 hac₁_pos
      obtain ⟨c₄, hrc₄, hsub₄, hall₄⟩ :=
        hbroadcast_passive c₃ true (fun v b hpos ↦ by
          obtain ⟨hvL, hb⟩ := hact₃ v b hpos
          exact ⟨by rw [decide_eq_true_eq]; rw [abs_lt] at hc_lt_L; omega, hb⟩) hac₃
      refine ⟨c₄, Relation.ReflTransGen.trans hrc₁ (Relation.ReflTransGen.trans hrc₂
        (Relation.ReflTransGen.trans hrc₃ hrc₄)),
        hstable_high c₄ (fun v b h ↦ hact₃ v b (hsub₄ v b h)) (fun b h ↦ hall₄ (none, b) h)⟩
    · by_cases hSlo : S < -2 * (L : ℤ)
      · -- Case 2: `S < -2L` (output = `false`), exact mirror image of Case 1!
        have hdecS : decide (c_thr ≤ S) = false := by
          rw [decide_eq_false_iff_not]; rw [abs_lt] at hc_lt_L; omega
        rw [hdecS]
        have hall_nonpos : ∀ v b, 0 < c₁ (some v, b) → v.1 ≤ 0 := by
          rcases hsame_sign with h | h
          · exfalso
            have hge0 : 0 ≤ actSum c₁ := Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun b _ ↦ by
              by_cases hpos : 0 < c₁ (some v, b)
              · exact mul_nonneg (Nat.cast_nonneg _) (h v b hpos)
              · have hz : c₁ (some v, b) = 0 := by omega
                simp [hz]
            omega
          · exact h
        have hpair_lt : ∀ v₁ v₂ b₁ b₂,
            Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1 ≤ c₁ →
            v₁.1 + v₂.1 < -2 * (L : ℤ) := by
          intro v₁ v₂ b₁ b₂ hle
          rcases hmax v₁ v₂ b₁ b₂ hle with h | h
          · have h1 := hall_nonpos v₁ b₁ (by have := hle (some v₁, b₁); simp at this; omega)
            have h2 := hall_nonpos v₂ b₂ (by have := hle (some v₂, b₂); simp at this; omega)
            omega
          · exact h
        have hleL_reach : ∃ c₂ : Q → ℕ, P.Reach c₁ c₂ ∧
            ∀ v b, 0 < c₂ (some v, b) → v.1 ≤ -(L : ℤ) := by
          by_cases hex_gt : ∃ v₁ b₁, 0 < c₁ (some v₁, b₁) ∧ -(L : ℤ) < v₁.1
          · obtain ⟨v₁, b₁, hpos1, hv1_gt⟩ := hex_gt
            have h1eq : c₁ (some v₁, b₁) = 1 := by
              by_contra hne
              have hge2 : 2 ≤ c₁ (some v₁, b₁) := by omega
              have hle : Pi.single (some v₁, b₁) 1 + Pi.single (some v₁, b₁) 1 ≤ c₁ := by
                intro z; by_cases hz : z = (some v₁, b₁)
                · subst hz; simp [hge2]
                · simp [Pi.single_eq_of_ne hz]
              have := hpair_lt v₁ v₁ b₁ b₁ hle; omega
            have hex2 : ∃ v₂ b₂, (v₂, b₂) ≠ (v₁, b₁) ∧ 0 < c₁ (some v₂, b₂) := by
              by_contra hn; push Not at hn
              have hsum_eq : actSum c₁ = v₁.1 := by
                simp only [actSum]
                rw [Finset.sum_eq_single v₁]
                · rw [Finset.sum_eq_single b₁]
                  · simp [h1eq]
                  · intro b' _ hb'; have := hn v₁ b' (by simp [hb']); simp [Nat.le_zero.mp this]
                  · intro h; exact absurd (Finset.mem_univ b₁) h
                · intro v' _ hv'
                  exact Finset.sum_eq_zero fun b' _ ↦ by
                    have := hn v' b' (by simp [hv']); simp [Nat.le_zero.mp this]
                · intro h; exact absurd (Finset.mem_univ v₁) h
              omega
            obtain ⟨v₂, b₂, hne2, hpos2⟩ := hex2
            have hneQ : (some v₁, b₁) ≠ (some v₂, b₂) := fun h ↦ hne2 (
              Prod.ext (Option.some.inj (congrArg Prod.fst h)).symm (congrArg Prod.snd h).symm)
            have hleQ : Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1 ≤ c₁ := by
              intro z
              by_cases hz1 : z = (some v₁, b₁)
              · subst hz1; simp [Pi.single_eq_of_ne hneQ]; omega
              · by_cases hz2 : z = (some v₂, b₂)
                · subst hz2; simp [Pi.single_eq_of_ne hneQ.symm]; omega
                · simp [Pi.single_eq_of_ne hz1, Pi.single_eq_of_ne hz2]
            have hlt2L : v₁.1 + v₂.1 < -2 * (L : ℤ) := hpair_lt v₁ v₂ b₁ b₂ hleQ
            have hv1b := v₁.2; have hv2b := v₂.2
            have h1b : -2 * (L : ℤ) ≤ (v₁.1 + v₂.1) / 2 ∧
                (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ) := by omega
            have h2b : -2 * (L : ℤ) ≤ v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 ∧
                v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ) := by omega
            let p' : Q := (some ⟨(v₁.1 + v₂.1) / 2, h1b⟩, false)
            let q' : Q := (some ⟨v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2, h2b⟩, false)
            let c₂ : Q → ℕ := fun x ↦
              c₁ x + (Pi.single (M := fun _ ↦ ℕ) p' 1 x + Pi.single (M := fun _ ↦ ℕ) q' 1 x) -
                (Pi.single (M := fun _ ↦ ℕ) (some v₁, b₁) 1 x +
                  Pi.single (M := fun _ ↦ ℕ) (some v₂, b₂) 1 x)
            have hc₂_eq : c₂ + (Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1) =
                c₁ + (Pi.single p' 1 + Pi.single q' 1) := by
              funext x; have hx := hleQ x; simp only [c₂, Pi.add_apply] at hx ⊢; omega
            have hst : P.Step c₁ c₂ :=
              ⟨(some v₁, b₁), (some v₂, b₂), p', q',
               Or.inr (Or.inr (Or.inl ⟨v₁, v₂, rfl, rfl, hlt2L, h1b, h2b, rfl, rfl⟩)), hleQ, hc₂_eq⟩
            refine ⟨c₂, Relation.ReflTransGen.single hst, fun v b hpos ↦ ?_⟩
            by_cases h1 : (some v, b) = p'
            · dsimp only [p'] at h1
              injection h1 with hv _
              have hv_eq : v.1 = (v₁.1 + v₂.1) / 2 := congrArg Subtype.val (Option.some.inj hv)
              omega
            · by_cases h2 : (some v, b) = q'
              · dsimp only [q'] at h2
                injection h2 with hv _
                have hv_eq : v.1 = v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 :=
                  congrArg Subtype.val (Option.some.inj hv)
                omega
              · have hx := congrFun hc₂_eq (some v, b)
                simp only [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
                  add_zero] at hx
                have hne1 : (some v, b) ≠ (some v₁, b₁) := by
                  intro heq
                  rw [heq] at hx hpos
                  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hneQ] at hx
                  omega
                have hpos_c1 : 0 < c₁ (some v, b) := by omega
                have hle_v : Pi.single (some v₁, b₁) 1 + Pi.single (some v, b) 1 ≤ c₁ := by
                  intro z
                  by_cases hz1 : z = (some v₁, b₁)
                  · subst hz1; simp [Pi.single_eq_of_ne hne1.symm]; omega
                  · by_cases hz2 : z = (some v, b)
                    · subst hz2; simp [Pi.single_eq_of_ne hne1]; omega
                    · simp [Pi.single_eq_of_ne hz1, Pi.single_eq_of_ne hz2]
                have := hpair_lt v₁ v b₁ b hle_v
                omega
          · push Not at hex_gt
            exact ⟨c₁, Relation.ReflTransGen.refl, hex_gt⟩
        obtain ⟨c₂, hrc₂, hleL₂⟩ := hleL_reach
        have hfix_act : ∀ (k : ℕ) (d : Q → ℕ), (∑ v : ThrTok L, d (some v, true)) = k →
            actSum d = S → (∀ v b, 0 < d (some v, b) → v.1 ≤ -(L : ℤ)) →
            ∃ d' : Q → ℕ, P.Reach d d' ∧
              (∀ v b, 0 < d' (some v, b) → v.1 ≤ -(L : ℤ) ∧ b = false) := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro d hkf hsumd hleL
            by_cases hk0 : k = 0
            · refine ⟨d, Relation.ReflTransGen.refl, fun v b hpos ↦ ⟨hleL v b hpos, ?_⟩⟩
              cases b with
              | false => rfl
              | true =>
                have hle := Finset.single_le_sum (f := fun v ↦ d (some v, true))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
                omega
            · have hex1 : ∃ v₁, 0 < d (some v₁, true) := by
                by_contra hn; push Not at hn
                have : ∑ v : ThrTok L, d (some v, true) = 0 :=
                  Finset.sum_eq_zero fun v _ ↦ Nat.le_zero.mp (hn v)
                omega
              obtain ⟨v₁, hv1_pos⟩ := hex1
              have hac_ge2 : 2 ≤ actCount d := by
                have hge_2L : (actCount d : ℤ) * (-2 * (L : ℤ)) ≤ actSum d := by
                  simp only [actSum, actCount, Nat.cast_sum, Finset.sum_mul]
                  refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
                  exact mul_le_mul_of_nonneg_left v.2.1 (Nat.cast_nonneg _)
                nlinarith
              have hex2 : ∃ v₂ b₂, Pi.single (some v₁, true) 1 + Pi.single (some v₂, b₂) 1 ≤ d := by
                by_cases h2self : 2 ≤ d (some v₁, true)
                · refine ⟨v₁, true, fun z ↦ ?_⟩
                  by_cases hz : z = (some v₁, true)
                  · subst hz; simp [h2self]
                  · simp [Pi.single_eq_of_ne hz]
                · have h1eq : d (some v₁, true) = 1 := by omega
                  have hex_other : ∃ v₂ b₂, (v₂, b₂) ≠ (v₁, true) ∧ 0 < d (some v₂, b₂) := by
                    by_contra hn; push Not at hn
                    have hac1 : actCount d = 1 := by
                      simp only [actCount]
                      rw [Finset.sum_eq_single v₁]
                      · rw [Finset.sum_eq_single true]
                        · exact h1eq
                        · intro b' _ hb'; exact Nat.le_zero.mp (hn v₁ b' (by simp [hb']))
                        · intro h; exact absurd (Finset.mem_univ true) h
                      · intro v' _ hv'
                        exact Finset.sum_eq_zero fun b' _ ↦ Nat.le_zero.mp (hn _ _ (by simp [hv']))
                      · intro h; exact absurd (Finset.mem_univ v₁) h
                    omega
                  obtain ⟨v₂, b₂, hne, hpos2⟩ := hex_other
                  have hneQ : (some v₁, true) ≠ (some v₂, b₂) := fun h ↦ hne (Prod.ext
                    (Option.some.inj (congrArg Prod.fst h)).symm (congrArg Prod.snd h).symm)
                  refine ⟨v₂, b₂, fun z ↦ ?_⟩
                  by_cases hz1 : z = (some v₁, true)
                  · subst hz1; simp [Pi.single_eq_of_ne hneQ]; omega
                  · by_cases hz2 : z = (some v₂, b₂)
                    · subst hz2; simp [Pi.single_eq_of_ne hneQ.symm]; omega
                    · simp [Pi.single_eq_of_ne hz1, Pi.single_eq_of_ne hz2]
              obtain ⟨v₂, b₂, hleQ⟩ := hex2
              have hv1L : v₁.1 ≤ -(L : ℤ) := hleL v₁ true hv1_pos
              have hv2L := hleL v₂ b₂ (by have := hleQ (some v₂, b₂); simp at this; omega)
              have hv1b := v₁.2; have hv2b := v₂.2
              by_cases hge2L : -2 * (L : ℤ) ≤ v₁.1 + v₂.1
              · have hdec : decide (c_thr ≤ v₁.1 + v₂.1) = false := by
                  rw [decide_eq_false_iff_not]; rw [abs_lt] at hc_lt_L; omega
                let p' : Q := (some ⟨v₁.1 + v₂.1, by omega⟩, false)
                let q' : Q := (none, false)
                let d1 : Q → ℕ := fun x ↦
                  d x + (Pi.single (M := fun _ ↦ ℕ) p' 1 x + Pi.single (M := fun _ ↦ ℕ) q' 1 x) -
                    (Pi.single (M := fun _ ↦ ℕ) (some v₁, true) 1 x +
                      Pi.single (M := fun _ ↦ ℕ) (some v₂, b₂) 1 x)
                have hd1_eq : d1 + (Pi.single (some v₁, true) 1 + Pi.single (some v₂, b₂) 1) =
                    d + (Pi.single p' 1 + Pi.single q' 1) := by
                  funext x; have hx := hleQ x; simp only [d1, Pi.add_apply] at hx ⊢; omega
                have hst : P.Step d d1 :=
                  ⟨(some v₁, true), (some v₂, b₂), p', q',
                   Or.inl ⟨v₁, v₂, rfl, rfl, by omega, by simp [p', hdec], by simp [q', hdec]⟩,
                   hleQ, hd1_eq⟩
                have hk_lt : (∑ v : ThrTok L, d1 (some v, true)) < k := by
                  have h := congrArg (fun f : Q → ℕ ↦ ∑ v : ThrTok L, f (some v, true)) hd1_eq
                  simp only [Pi.add_apply, Finset.sum_add_distrib] at h
                  have hp'_0 : ∑ v : ThrTok L,
                      Pi.single (M := fun _ : Q ↦ ℕ) p' 1 (some v, true) = 0 :=
                    Finset.sum_eq_zero fun v _ ↦
                      Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.snd h) 1
                  have hq'_0 : ∑ v : ThrTok L,
                      Pi.single (M := fun _ : Q ↦ ℕ) q' 1 (some v, true) = 0 :=
                    Finset.sum_eq_zero fun v _ ↦
                      Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.fst h) 1
                  have hp_1 : ∑ v : ThrTok L,
                      Pi.single (M := fun _ : Q ↦ ℕ) (some v₁, true) 1 (some v, true) = 1 := by
                    rw [Finset.sum_eq_single v₁]; · simp
                    · intro v _ hv
                      exact Pi.single_eq_of_ne
                        (fun h ↦ hv (Option.some.inj (congrArg Prod.fst h))) 1
                    · intro hm; exact absurd (Finset.mem_univ v₁) hm
                  rw [hp'_0, hq'_0, hp_1] at h
                  omega
                have hleL1 : ∀ v b, 0 < d1 (some v, b) → v.1 ≤ -(L : ℤ) := by
                  intro v b hpos
                  by_cases h1 : (some v, b) = p'
                  · dsimp only [p'] at h1
                    injection h1 with hv _
                    have hv_eq : v.1 = v₁.1 + v₂.1 := congrArg Subtype.val (Option.some.inj hv)
                    omega
                  · have hx := congrFun hd1_eq (some v, b)
                    have hq0 : Pi.single (M := fun _ : Q ↦ ℕ) q' 1 (some v, b) = 0 :=
                      Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.fst h) 1
                    simp only [Pi.add_apply, Pi.single_eq_of_ne h1, hq0, add_zero] at hx
                    exact hleL v b (by omega)
                obtain ⟨df, hrdf, hokf⟩ :=
                  ih _ hk_lt d1 rfl ((hstep_inv d d1 hst).2.2.trans hsumd) hleL1
                exact ⟨df, Relation.ReflTransGen.head hst hrdf, hokf⟩
              · have hlt2L : v₁.1 + v₂.1 < -2 * (L : ℤ) := by omega
                have h1b : -2 * (L : ℤ) ≤ (v₁.1 + v₂.1) / 2 ∧
                    (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ) := by omega
                have h2b : -2 * (L : ℤ) ≤ v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 ∧
                    v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 ≤ 2 * (L : ℤ) := by omega
                let p' : Q := (some ⟨(v₁.1 + v₂.1) / 2, h1b⟩, false)
                let q' : Q := (some ⟨v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2, h2b⟩, false)
                let d1 : Q → ℕ := fun x ↦
                  d x + (Pi.single (M := fun _ ↦ ℕ) p' 1 x + Pi.single (M := fun _ ↦ ℕ) q' 1 x) -
                    (Pi.single (M := fun _ ↦ ℕ) (some v₁, true) 1 x +
                      Pi.single (M := fun _ ↦ ℕ) (some v₂, b₂) 1 x)
                have hd1_eq : d1 + (Pi.single (some v₁, true) 1 + Pi.single (some v₂, b₂) 1) =
                    d + (Pi.single p' 1 + Pi.single q' 1) := by
                  funext x; have hx := hleQ x; simp only [d1, Pi.add_apply] at hx ⊢; omega
                have hst : P.Step d d1 :=
                  ⟨(some v₁, true), (some v₂, b₂), p', q',
                   Or.inr (Or.inr (Or.inl ⟨v₁, v₂, rfl, rfl, hlt2L, h1b, h2b, rfl, rfl⟩)),
                   hleQ, hd1_eq⟩
                have hk_lt : (∑ v : ThrTok L, d1 (some v, true)) < k := by
                  have h := congrArg (fun f : Q → ℕ ↦ ∑ v : ThrTok L, f (some v, true)) hd1_eq
                  simp only [Pi.add_apply, Finset.sum_add_distrib] at h
                  have hp'_0 : ∑ v : ThrTok L,
                      Pi.single (M := fun _ : Q ↦ ℕ) p' 1 (some v, true) = 0 :=
                    Finset.sum_eq_zero fun v _ ↦
                      Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.snd h) 1
                  have hq'_0 : ∑ v : ThrTok L,
                      Pi.single (M := fun _ : Q ↦ ℕ) q' 1 (some v, true) = 0 :=
                    Finset.sum_eq_zero fun v _ ↦
                      Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.snd h) 1
                  have hp_1 : ∑ v : ThrTok L,
                      Pi.single (M := fun _ : Q ↦ ℕ) (some v₁, true) 1 (some v, true) = 1 := by
                    rw [Finset.sum_eq_single v₁]; · simp
                    · intro v _ hv
                      exact Pi.single_eq_of_ne
                        (fun h ↦ hv (Option.some.inj (congrArg Prod.fst h))) 1
                    · intro hm; exact absurd (Finset.mem_univ v₁) hm
                  rw [hp'_0, hq'_0, hp_1] at h
                  omega
                have hleL1 : ∀ v b, 0 < d1 (some v, b) → v.1 ≤ -(L : ℤ) := by
                  intro v b hpos
                  by_cases h1 : (some v, b) = p'
                  · dsimp only [p'] at h1
                    injection h1 with hv _
                    have hv_eq : v.1 = (v₁.1 + v₂.1) / 2 :=
                      congrArg Subtype.val (Option.some.inj hv)
                    omega
                  · by_cases h2 : (some v, b) = q'
                    · dsimp only [q'] at h2
                      injection h2 with hv _
                      have hv_eq : v.1 = v₁.1 + v₂.1 - (v₁.1 + v₂.1) / 2 :=
                        congrArg Subtype.val (Option.some.inj hv)
                      omega
                    · have hx := congrFun hd1_eq (some v, b)
                      simp only [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
                        add_zero] at hx
                      exact hleL v b (by omega)
                obtain ⟨df, hrdf, hokf⟩ :=
                  ih _ hk_lt d1 rfl ((hstep_inv d d1 hst).2.2.trans hsumd) hleL1
                exact ⟨df, Relation.ReflTransGen.head hst hrdf, hokf⟩
        obtain ⟨c₃, hrc₃, hact₃⟩ :=
          hfix_act _ c₂ rfl ((hreach_inv c₁ c₂ hrc₂).2.2.trans hsum₁) hleL₂
        have hac₃ : 0 < actCount c₃ :=
          (hreach_inv c₁ c₃ (Relation.ReflTransGen.trans hrc₂ hrc₃)).2.1 hac₁_pos
        obtain ⟨c₄, hrc₄, hsub₄, hall₄⟩ :=
          hbroadcast_passive c₃ false (fun v b hpos ↦ by
            obtain ⟨hvL, hb⟩ := hact₃ v b hpos
            exact ⟨by rw [decide_eq_false_iff_not]; rw [abs_lt] at hc_lt_L; omega, hb⟩) hac₃
        refine ⟨c₄, Relation.ReflTransGen.trans hrc₁ (Relation.ReflTransGen.trans hrc₂
          (Relation.ReflTransGen.trans hrc₃ hrc₄)),
          hstable_low c₄ (fun v b h ↦ hact₃ v b (hsub₄ v b h)) (fun b h ↦ hall₄ (none, b) h)⟩
      · -- Case 3: `-2L ≤ S ≤ 2L`: there is a UNIQUE active token holding `v* = S`!
        have hac1_eq : actCount c₁ = 1 := by
          by_contra hne
          have h2 : 2 ≤ ∑ p : ThrTok L × Bool, c₁ (some p.1, p.2) := by
            rw [Fintype.sum_prod_type]
            dsimp only [actCount] at hac₁_pos hne ⊢
            omega
          obtain ⟨⟨v₁, b₁⟩, ⟨v₂, b₂⟩, hle⟩ := exists_pair_of_two_le_sum h2
          have hleQ : Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1 ≤ c₁ := by
            intro ⟨opt, b⟩
            cases opt with
            | none => simp
            | some v =>
              have := hle (v, b)
              simp only [Pi.add_apply, Pi.single_apply, Prod.mk.injEq, Option.some.injEq] at this ⊢
              exact this
          have hbad := hmax v₁ v₂ b₁ b₂ hleQ
          -- Since all active tokens have the same sign, `|v₁ + v₂| ≤ |actSum c₁| = |S| ≤ 2L`!
          rcases hsame_sign with hpos | hneg
          · have hle_sum : v₁.1 + v₂.1 ≤ actSum c₁ := by
              have hle_s :
                  actSum (Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1) ≤ actSum c₁ := by
                simp only [actSum]
                refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
                by_cases hp : 0 < c₁ (some v, b)
                · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hleQ _)) (hpos v b hp)
                · have hz : c₁ (some v, b) = 0 := by omega
                  have hz' : Pi.single (M := fun _ : Q ↦ ℕ) (some v₁, b₁) 1 (some v, b) +
                      Pi.single (M := fun _ : Q ↦ ℕ) (some v₂, b₂) 1 (some v, b) = 0 :=
                    Nat.le_zero.mp (hz ▸ hleQ (some v, b))
                  simp only [Pi.add_apply, hz, hz', Nat.cast_zero, zero_mul, le_refl]
              have hadd :
                  actSum (Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1) = v₁.1 + v₂.1 := by
                have h1 := hsingle_actSum (some v₁, b₁)
                have h2 := hsingle_actSum (some v₂, b₂)
                simp only [actSum, Pi.add_apply, Nat.cast_add, add_mul,
                  Finset.sum_add_distrib] at h1 h2 ⊢
                linarith
              linarith
            have h1 : 0 ≤ v₁.1 := hpos v₁ b₁ (by have := hleQ (some v₁, b₁); simp at this; omega)
            have h2 : 0 ≤ v₂.1 := hpos v₂ b₂ (by have := hleQ (some v₂, b₂); simp at this; omega)
            omega
          · have hge_sum : actSum c₁ ≤ v₁.1 + v₂.1 := by
              have hge_s :
                  actSum c₁ ≤ actSum (Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1) := by
                simp only [actSum]
                refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
                by_cases hp : 0 < c₁ (some v, b)
                · exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (hleQ _)) (hneg v b hp)
                · have hz : c₁ (some v, b) = 0 := by omega
                  have hz' : Pi.single (M := fun _ : Q ↦ ℕ) (some v₁, b₁) 1 (some v, b) +
                      Pi.single (M := fun _ : Q ↦ ℕ) (some v₂, b₂) 1 (some v, b) = 0 :=
                    Nat.le_zero.mp (hz ▸ hleQ (some v, b))
                  simp only [Pi.add_apply, hz, hz', Nat.cast_zero, zero_mul, le_refl]
              have hadd :
                  actSum (Pi.single (some v₁, b₁) 1 + Pi.single (some v₂, b₂) 1) = v₁.1 + v₂.1 := by
                have h1 := hsingle_actSum (some v₁, b₁)
                have h2 := hsingle_actSum (some v₂, b₂)
                simp only [actSum, Pi.add_apply, Nat.cast_add, add_mul,
                  Finset.sum_add_distrib] at h1 h2 ⊢
                linarith
              linarith
            have h1 : v₁.1 ≤ 0 := hneg v₁ b₁ (by have := hleQ (some v₁, b₁); simp at this; omega)
            have h2 : v₂.1 ≤ 0 := hneg v₂ b₂ (by have := hleQ (some v₂, b₂); simp at this; omega)
            omega
        let vS : ThrTok L := ⟨S, by omega⟩
        let bS : Bool := decide (c_thr ≤ S)
        -- The unique active token in `c₁` MUST have value `vS = S`!
        have huniq_vS : ∀ d : Q → ℕ, actCount d = 1 → actSum d = S →
            ∀ v b, 0 < d (some v, b) → v = vS := by
          intro d hacd hsumd v b hpos
          have hle1 : d (some v, b) ≤ actCount d := by
            dsimp only [actCount]
            exact le_trans
              (Finset.single_le_sum (f := fun b' : Bool ↦ d (some v, b'))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))
              (Finset.single_le_sum (f := fun v' : ThrTok L ↦ ∑ b' : Bool, d (some v', b'))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))
          have hEq1 : d (some v, b) = 1 := by omega
          have hother : ∀ v' b', (v', b') ≠ (v, b) → d (some v', b') = 0 := by
            intro v' b' hne; by_contra hnz
            have hpos' : 1 ≤ d (some v', b') := Nat.pos_of_ne_zero hnz
            have h2 : 2 ≤ ∑ z : ThrTok L × Bool, d (some z.1, z.2) := by
              have hsub : ({(v, b), (v', b')} : Finset (ThrTok L × Bool)) ⊆ Finset.univ :=
                Finset.subset_univ _
              have := Finset.sum_le_sum_of_subset
                (f := fun z : ThrTok L × Bool ↦ d (some z.1, z.2)) hsub
              rw [Finset.sum_pair (Ne.symm hne)] at this
              dsimp only at this
              omega
            rw [Fintype.sum_prod_type] at h2
            dsimp only [actCount] at hacd h2
            omega
          have hsum_v : actSum d = v.1 := by
            simp only [actSum]
            rw [Finset.sum_eq_single v]
            · rw [Finset.sum_eq_single b]
              · simp [hEq1]
              · intro b' _ hb'; simp [hother v b' (by simp [hb'])]
              · intro h; exact absurd (Finset.mem_univ b) h
            · intro v' _ hv'
              exact Finset.sum_eq_zero fun b' _ ↦ by simp [hother v' b' (by simp [hv'])]
            · intro h; exact absurd (Finset.mem_univ v) h
          exact Subtype.ext (by linarith)
        -- Ensure the unique active agent has `b = bS` (for `n = 1`, it already does from `init`;
        -- if `n ≥ 2`, there is a passive agent so 1 broadcast fixes it!).
        have hfix_leader : ∃ c₂ : Q → ℕ, P.Reach c₁ c₂ ∧
            (∀ v b, 0 < c₂ (some v, b) → v = vS ∧ b = bS) := by
          have hex : ∃ v b, 0 < c₁ (some v, b) := by
            by_contra hn; push Not at hn
            have : actCount c₁ = 0 := Finset.sum_eq_zero fun v _ ↦
              Finset.sum_eq_zero fun b _ ↦ Nat.le_zero.mp (hn v b)
            omega
          obtain ⟨v₀, b₀, hv0_pos⟩ := hex
          have hv0_eq : v₀ = vS := huniq_vS c₁ hac1_eq hsum₁ v₀ b₀ hv0_pos
          subst hv0_eq
          by_cases hb0 : b₀ = bS
          · subst hb0
            refine ⟨c₁, Relation.ReflTransGen.refl, fun v b hpos ↦
              ⟨huniq_vS c₁ hac1_eq hsum₁ v b hpos, ?_⟩⟩
            by_contra hne
            have h2 : 2 ≤ actCount c₁ := by
              have hle2 : c₁ (some vS, bS) + c₁ (some v, b) ≤ actCount c₁ := by
                have hv_eq : v = vS := huniq_vS c₁ hac1_eq hsum₁ v b hpos
                subst hv_eq
                have hsub : ({bS, b} : Finset Bool) ⊆ Finset.univ := Finset.subset_univ _
                have h1 := Finset.sum_le_sum_of_subset (f := fun b' ↦ c₁ (some vS, b')) hsub
                rw [Finset.sum_pair (Ne.symm hne)] at h1
                dsimp only [actCount]
                exact le_trans h1
                  (Finset.single_le_sum (f := fun v' : ThrTok L ↦ ∑ b' : Bool, c₁ (some v', b'))
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ vS))
              omega
            omega
          · -- Must have a passive agent (since if `∑ c₁ = 1`, `c₁ = initConfig x` and `b₀ = bS`).
            have hpass_pos : 0 < ∑ b : Bool, c₁ (none, b) := by
              by_contra h0
              have htot : ∑ q : Q, c₁ q = 1 := by
                have : ∑ q : Q, c₁ q = actCount c₁ + ∑ b : Bool, c₁ (none, b) := by
                  rw [Fintype.sum_prod_type, Fintype.sum_option, add_comm]
                omega
              have hno_step : ∀ d d', ∑ q : Q, d q = 1 → ¬ P.Step d d' := by
                rintro d d' hd ⟨p, q, _, _, _, hle, _⟩
                have h2 : 2 ≤ ∑ z : Q, d z := by
                  have hle_s : ∑ z : Q, (Pi.single (M := fun _ : Q ↦ ℕ) p 1 z +
                      Pi.single (M := fun _ : Q ↦ ℕ) q 1 z) ≤ ∑ z : Q, d z :=
                    Finset.sum_le_sum fun z _ ↦ hle z
                  simp only [Finset.sum_add_distrib, Finset.sum_pi_single',
                    Finset.mem_univ, ↓reduceIte] at hle_s
                  omega
                omega
              have hsum_init1 : ∑ q : Q, (P.initConfig x) q = 1 := by
                rw [← P.reach_sum_eq hrc_tot, htot]
              have heq_init : c₁ = P.initConfig x := by
                cases hrc_tot using Relation.ReflTransGen.head_induction_on with
                | refl => rfl
                | head hs _ => exact absurd hs (hno_step _ _ hsum_init1)
              rw [heq_init] at hv0_pos
              obtain ⟨a, hpa, _⟩ := P.exists_input_of_initConfig_pos hv0_pos
              have hvS_a : α a = S := congrArg Subtype.val (Option.some.inj (congrArg Prod.fst hpa))
              have hb_a : decide (c_thr ≤ α a) = b₀ := congrArg Prod.snd hpa
              exact hb0 (hb_a.symm.trans (by simp [bS, hvS_a]))
            have hex_w : ∃ w : Bool, 0 < c₁ (none, w) := by
              by_contra hn; push Not at hn
              have : ∑ b, c₁ (none, b) = 0 := Finset.sum_eq_zero fun b _ ↦ Nat.le_zero.mp (hn b)
              omega
            obtain ⟨w, hw_pos⟩ := hex_w
            let p : Q := (some vS, b₀)
            let q : Q := (none, w)
            let p' : Q := (some vS, bS)
            let q' : Q := (none, bS)
            have hpq_ne : p ≠ q := fun h ↦ by cases congrArg Prod.fst h
            have hleQ : Pi.single p 1 + Pi.single q 1 ≤ c₁ := by
              intro z
              by_cases hz1 : z = p
              · subst hz1; simp [Pi.single_eq_of_ne hpq_ne]; dsimp only [p]; omega
              · by_cases hz2 : z = q
                · subst hz2; simp [Pi.single_eq_of_ne hpq_ne.symm]; dsimp only [q]; omega
                · simp [Pi.single_eq_of_ne hz1, Pi.single_eq_of_ne hz2]
            let c₂ : Q → ℕ := fun z ↦
              c₁ z + (Pi.single (M := fun _ ↦ ℕ) p' 1 z + Pi.single (M := fun _ ↦ ℕ) q' 1 z) -
                (Pi.single (M := fun _ ↦ ℕ) p 1 z + Pi.single (M := fun _ ↦ ℕ) q 1 z)
            have hc₂_eq : c₂ + (Pi.single p 1 + Pi.single q 1) =
                c₁ + (Pi.single p' 1 + Pi.single q' 1) := by
              funext z; have hz := hleQ z; simp only [c₂, Pi.add_apply] at hz ⊢; omega
            have hst : P.Step c₁ c₂ :=
              ⟨p, q, p', q', Or.inr (Or.inr (Or.inr ⟨vS, rfl, rfl, rfl, rfl⟩)), hleQ, hc₂_eq⟩
            have h1_c1 : c₁ p = 1 := by
              have hle1 : c₁ p ≤ actCount c₁ := by
                dsimp only [actCount, p]
                exact le_trans
                  (Finset.single_le_sum (f := fun b' : Bool ↦ c₁ (some vS, b'))
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b₀))
                  (Finset.single_le_sum (f := fun v' : ThrTok L ↦ ∑ b' : Bool, c₁ (some v', b'))
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ vS))
              dsimp only [p] at hv0_pos hle1 ⊢; omega
            obtain ⟨hac_le, hac_p, hsum₂⟩ := hstep_inv c₁ c₂ hst
            have hac₂ : actCount c₂ = 1 := by have := hac_p (by omega); omega
            refine ⟨c₂, Relation.ReflTransGen.single hst, fun v b hpos ↦ ?_⟩
            have hv_eq : v = vS := huniq_vS c₂ hac₂ (hsum₂.trans hsum₁) v b hpos
            subst hv_eq
            refine ⟨rfl, ?_⟩
            by_contra hne
            have hx := congrFun hc₂_eq (some vS, b)
            have hp'0 : Pi.single (M := fun _ : Q ↦ ℕ) (some vS, bS) 1 (some vS, b) = 0 :=
              Pi.single_eq_of_ne (fun h ↦ hne (congrArg Prod.snd h)) 1
            have hq'0 : Pi.single (M := fun _ : Q ↦ ℕ) (none, bS) 1 (some vS, b) = 0 :=
              Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.fst h) 1
            have hq0 : Pi.single (M := fun _ : Q ↦ ℕ) (none, w) 1 (some vS, b) = 0 :=
              Pi.single_eq_of_ne (fun h ↦ by cases congrArg Prod.fst h) 1
            simp only [p, q, p', q', Pi.add_apply, hp'0, hq'0, hq0, add_zero] at hx
            have hbb0 : b = b₀ := by
              generalize hdef : bS = bS' at hb0 hne
              cases b <;> cases b₀ <;> cases bS' <;>
                first | rfl | exact absurd rfl hb0 | exact absurd rfl hne
            subst hbb0
            simp only [Pi.single_eq_same] at hx
            dsimp only [p] at h1_c1
            omega
        obtain ⟨c₂, hrc₂, hact₂⟩ := hfix_leader
        obtain ⟨hac₂_le, hac₂_p, hsum₂⟩ := hreach_inv c₁ c₂ hrc₂
        have hac₂ : actCount c₂ = 1 := by have := hac₂_p (by omega); omega
        obtain ⟨c₃, hrc₃, hsub₃, hall₃⟩ :=
          hbroadcast_passive c₂ bS (fun v b hpos ↦ by
            obtain ⟨rfl, rfl⟩ := hact₂ v b hpos; exact ⟨rfl, rfl⟩) (by omega)
        -- `c₃` has 1 active agent `(some vS, bS)` and all passive agents `(none, bS)`: fixed point!
        refine ⟨c₃, Relation.ReflTransGen.trans hrc₁ (Relation.ReflTransGen.trans hrc₂ hrc₃), ?_⟩
        intro d hrd
        suffices hinv : actCount d = 1 ∧ actSum d = S ∧ ∀ q : Q, 0 < d q → q.2 = bS by
          exact fun q hq ↦ hinv.2.2 q hq
        induction hrd with
        | refl =>
          obtain ⟨h1, h2, h3⟩ := hreach_inv c₂ c₃ hrc₃
          exact ⟨by have := h2 (by omega); omega, h3.trans (hsum₂.trans hsum₁), hall₃⟩
        | @tail d₁ d₂ _ hst ih =>
          obtain ⟨hacd₁, hsumd₁, hbd₁⟩ := ih
          obtain ⟨h1, h2, h3⟩ := hstep_inv d₁ d₂ hst
          refine ⟨by have := h2 (by omega); omega, h3.trans hsumd₁, ?_⟩
          rcases hst with ⟨p, q, p', q', hdelta, hle, heq⟩
          have hkeep : ∀ x : Q, 0 < d₂ x → 0 < d₁ x ∨ x = p' ∨ x = q' := by
            intro x hx
            by_cases hx1 : x = p'
            · exact Or.inr (Or.inl hx1)
            · by_cases hx2 : x = q'
              · exact Or.inr (Or.inr hx2)
              · left
                have he := congrFun heq x
                simp only [Pi.add_apply, Pi.single_eq_of_ne hx1, Pi.single_eq_of_ne hx2,
                  add_zero] at he
                omega
          have hadd_ac : ∀ a b : Q → ℕ, actCount (a + b) = actCount a + actCount b := fun a b ↦ by
            simp only [actCount, Pi.add_apply, Finset.sum_add_distrib]
          rcases hdelta with ⟨v₁, v₂, hp1, hq1, _, _, _⟩ | ⟨v₁, v₂, hp1, hq1, _, _, _, _, _⟩ |
            ⟨v₁, v₂, hp1, hq1, _, _, _, _, _⟩ | ⟨v, hp1, hq1, rfl, rfl⟩
          · exfalso
            have hle_s : actCount (Pi.single p 1 + Pi.single q 1) ≤ actCount d₁ :=
              Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun b _ ↦ hle (some v, b)
            rw [hadd_ac, hsingle_actCount p, hsingle_actCount q, hp1, hq1] at hle_s
            dsimp only at hle_s
            omega
          · exfalso
            have hle_s : actCount (Pi.single p 1 + Pi.single q 1) ≤ actCount d₁ :=
              Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun b _ ↦ hle (some v, b)
            rw [hadd_ac, hsingle_actCount p, hsingle_actCount q, hp1, hq1] at hle_s
            dsimp only at hle_s
            omega
          · exfalso
            have hle_s : actCount (Pi.single p 1 + Pi.single q 1) ≤ actCount d₁ :=
              Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun b _ ↦ hle (some v, b)
            rw [hadd_ac, hsingle_actCount p, hsingle_actCount q, hp1, hq1] at hle_s
            dsimp only at hle_s
            omega
          · have hp_eq : p = (some v, p.2) := Prod.ext hp1 rfl
            have hp_pos : 0 < d₁ (some v, p.2) := by
              have := hle p; simp at this; rw [← hp_eq]; omega
            have hv_eq : v = vS := huniq_vS d₁ hacd₁ hsumd₁ v p.2 hp_pos
            subst hv_eq
            intro x hx
            rcases hkeep x hx with hprev | rfl | rfl
            · exact hbd₁ x hprev
            · rfl
            · rfl
  intro x hx
  constructor
  · intro hxS
    have h := hmain x hx
    simp only [Set.mem_ofPred_eq] at hxS
    simpa [hxS] using h
  · intro hxS
    have h := hmain x hx
    simp only [Set.mem_ofPred_eq] at hxS
    simpa [hxS] using h

end PopulationProtocolThreshold

end Papers.arxiv_2106_11505
