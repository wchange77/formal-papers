module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Count-min
   sketch with variable number of hash functions: an experimental study", arXiv:2302.05245,
   https://arxiv.org/abs/2302.05245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05245.LocalStructure
public import Papers.arxiv_2302_05245.PeelabilityThreshold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inclusion–Exclusion and One-Step Clean-Hit Decomposition for Mixed Hash Hypergraphs

This module provides the two finite combinatorial engines behind the multi-vertex local peeling
induction in `LocalPeeling.lean`:
1. Finite Inclusion–Exclusion on Boolean event configurations (`abs_eventProb_bool_pred_sub_le`)
   and exact closed-form evaluation of the one-step survival Boolean formula (`sum_bool_cnf_eq`).
2. Exact clean-hit assignment classification (`MatchesAssign`), multinomial degree-vector counting
   (`sum_eventProb_matchesAssign_with_degVec_eq_multinomialWeight`), and fiber bijection
   (`mixedFiberEquiv`) isolating the `L` child vertices and residual `MixedHashMap` on `V \ W`.

## Main definitions

- `Papers.arxiv_2302_05245.isMiss`, `Papers.arxiv_2302_05245.isCleanHitAt`,
  `Papers.arxiv_2302_05245.MatchesAssign`, `Papers.arxiv_2302_05245.degVec`:
  clean-hit classification of hash edges relative to an embedded target tuple `w : Fin s ↪ V`.
- `Papers.arxiv_2302_05245.mixedFiberEquiv`: exact fiber equivalence for fixed clean-hit
  assignments `(a₁, a₂)`.

## Main results

- `Papers.arxiv_2302_05245.abs_eventProb_bool_pred_sub_le`: stability of arbitrary Boolean
  combinations of events under `q^#T` intersection approximation.
- `Papers.arxiv_2302_05245.sum_bool_cnf_eq`: exact evaluation of the two-type survival CNF
  sum under independent `Bernoulli(q)` weights.
- `Papers.arxiv_2302_05245.sum_eventProb_matchesAssign_with_degVec_eq_multinomialWeight`:
  exact identity between the total probability of clean-hit assignments with degree vector `d`
  and `multinomialWeight`.
-/

public section

namespace Papers.arxiv_2302_05245

open Finset
open scoped BigOperators Nat

section InclusionExclusion

private lemma prod_one_sub_eq_sum_powerset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, (1 - f i) = ∑ t ∈ s.powerset, (-1 : ℝ) ^ #t * ∏ i ∈ t, f i := by
  have h1 : ∏ i ∈ s, (1 - f i) = ∏ i ∈ s, (-f i + 1) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [h1, Finset.prod_add_one]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hneg : ∏ i ∈ t, (-f i) = ∏ i ∈ t, ((-1 : ℝ) * f i) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]

/-- Finite Inclusion–Exclusion for a single Boolean configuration `b : U → Bool`. -/
theorem abs_eventProb_bool_config_sub_le {Ω U : Type*} [Fintype Ω] [Fintype U]
    (E : U → Ω → Prop) (q ε₀ : ℝ) (hε₀ : 0 ≤ ε₀)
    (hinter : ∀ T : Finset U, |eventProb (fun ω => ∀ u ∈ T, E u ω) - q ^ #T| ≤ ε₀)
    (b : U → Bool) :
    |eventProb (fun ω => ∀ u : U, E u ω ↔ b u = true) -
      ∏ u : U, (if b u then q else 1 - q)| ≤
      (2 : ℝ) ^ (Fintype.card U) * ε₀ := by
  classical
  let T : Finset U := Finset.univ.filter fun u => b u = true
  let F : Finset U := Finset.univ.filter fun u => b u = false
  have hdisj : Disjoint T F := by
    rw [Finset.disjoint_left]
    intro u huT huF
    have h1 := (Finset.mem_filter.mp huT).2
    have h2 := (Finset.mem_filter.mp huF).2
    rw [h1] at h2
    cases h2
  have hunion : T ∪ F = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T, F]
    cases b u <;> simp
  have hind_eq : ∀ ω : Ω,
      (if ∀ u : U, E u ω ↔ b u = true then (1 : ℝ) else 0) =
      ∑ S ∈ F.powerset, (-1 : ℝ) ^ #S *
        (if ∀ u ∈ T ∪ S, E u ω then (1 : ℝ) else 0) := by
    intro ω
    let ind : U → ℝ := fun u => if E u ω then (1 : ℝ) else 0
    have hprod_ind : ∀ A : Finset U, ∏ u ∈ A, ind u = if ∀ u ∈ A, E u ω then (1 : ℝ) else 0 := by
      intro A
      split_ifs with hA
      · exact Finset.prod_eq_one fun u hu => by simp [ind, hA u hu]
      · push Not at hA
        rcases hA with ⟨u, huA, hnot⟩
        exact Finset.prod_eq_zero huA (by simp [ind, hnot])
    have hlhs : (if ∀ u : U, E u ω ↔ b u = true then (1 : ℝ) else 0) =
        (∏ u ∈ T, ind u) * ∏ u ∈ F, (1 - ind u) := by
      split_ifs with h
      · have hT : ∏ u ∈ T, ind u = 1 :=
          Finset.prod_eq_one fun u hu => by simp [ind, (h u).mpr (Finset.mem_filter.mp hu).2]
        have hF : ∏ u ∈ F, (1 - ind u) = 1 :=
          Finset.prod_eq_one fun u hu => by
            have hnot : ¬ E u ω := by
              intro hE
              have h1 := (h u).mp hE
              have h2 := (Finset.mem_filter.mp hu).2
              rw [h1] at h2; cases h2
            simp [ind, hnot]
        rw [hT, hF, mul_one]
      · push Not at h
        rcases h with ⟨u, ⟨hE, hnb⟩ | ⟨hnot, hb⟩⟩
        · have hbf : b u = false := by cases hbu : b u <;> simp_all
          have huF : u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbf⟩
          rw [Finset.prod_eq_zero huF (by simp [ind, hE]), mul_zero]
        · have huT : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
          rw [Finset.prod_eq_zero huT (by simp [ind, hnot]), zero_mul]
    rw [hlhs, prod_one_sub_eq_sum_powerset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hdisjS : Disjoint T S := Disjoint.mono_right (Finset.mem_powerset.mp hS) hdisj
    rw [← mul_assoc, mul_comm (∏ u ∈ T, ind u), mul_assoc, ← Finset.prod_union hdisjS, hprod_ind]
  have hevent_eq :
      eventProb (fun ω => ∀ u : U, E u ω ↔ b u = true) =
      ∑ S ∈ F.powerset, (-1 : ℝ) ^ #S * eventProb (fun ω => ∀ u ∈ T ∪ S, E u ω) := by
    rw [eventProb_eq_expect_boole]
    simp_rw [hind_eq]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_expect, ← eventProb_eq_expect_boole]
  have hprod_eq :
      (∏ u : U, if b u then q else 1 - q) =
      ∑ S ∈ F.powerset, (-1 : ℝ) ^ #S * q ^ #(T ∪ S) := by
    rw [← hunion, Finset.prod_union hdisj]
    have hT : (∏ u ∈ T, if b u then q else 1 - q) = q ^ #T := by
      calc (∏ u ∈ T, if b u then q else 1 - q)
          = ∏ _u ∈ T, q := Finset.prod_congr rfl fun u hu => by
            simp [(Finset.mem_filter.mp hu).2]
        _ = q ^ #T := Finset.prod_const q
    have hF : (∏ u ∈ F, if b u then q else 1 - q) = ∏ _u ∈ F, (1 - q) :=
      Finset.prod_congr rfl fun u hu => by simp [(Finset.mem_filter.mp hu).2]
    rw [hT, hF, prod_one_sub_eq_sum_powerset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hdisjS : Disjoint T S := Disjoint.mono_right (Finset.mem_powerset.mp hS) hdisj
    rw [Finset.prod_const, Finset.card_union_of_disjoint hdisjS, pow_add]
    ring
  rw [hevent_eq, hprod_eq, ← Finset.sum_sub_distrib]
  have hcardF : #F ≤ Fintype.card U := Finset.card_le_univ F
  calc |∑ S ∈ F.powerset,
          ((-1 : ℝ) ^ #S * eventProb (fun ω => ∀ u ∈ T ∪ S, E u ω) -
            (-1 : ℝ) ^ #S * q ^ #(T ∪ S))|
      ≤ ∑ S ∈ F.powerset,
          |(-1 : ℝ) ^ #S * eventProb (fun ω => ∀ u ∈ T ∪ S, E u ω) -
            (-1 : ℝ) ^ #S * q ^ #(T ∪ S)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ F.powerset, |eventProb (fun ω => ∀ u ∈ T ∪ S, E u ω) - q ^ #(T ∪ S)| := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ _S ∈ F.powerset, ε₀ := Finset.sum_le_sum fun S _ => hinter (T ∪ S)
    _ = (2 : ℝ) ^ #F * ε₀ := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ (Fintype.card U) * ε₀ := by
        refine mul_le_mul_of_nonneg_right ?_ hε₀
        exact pow_le_pow_right₀ (by norm_num) hcardF

/-- Finite Inclusion–Exclusion for any Boolean predicate `Φ : (U → Bool) → Prop`:
if all finite intersections of `E u` are within `ε₀` of `q ^ #T`, then `Φ (decide ∘ E)` is within
`4 ^ |U| * ε₀` of the corresponding `Bernoulli(q)` product sum. -/
theorem abs_eventProb_bool_pred_sub_le {Ω U : Type*} [Fintype Ω] [Fintype U] [DecidableEq U]
    (E : U → Ω → Prop) (q ε₀ : ℝ) (hε₀ : 0 ≤ ε₀)
    (hinter : ∀ T : Finset U, |eventProb (fun ω => ∀ u ∈ T, E u ω) - q ^ #T| ≤ ε₀)
    (Φ : (U → Bool) → Prop) [DecidablePred Φ] :
    |eventProb (fun ω => ∃ b : U → Bool, Φ b ∧ ∀ u : U, E u ω ↔ b u = true) -
      ∑ b : U → Bool, if Φ b then ∏ u : U, (if b u then q else 1 - q) else 0| ≤
      (4 : ℝ) ^ (Fintype.card U) * ε₀ := by
  let goodB : Finset (U → Bool) := Finset.univ.filter Φ
  have hdisj :
      eventProb (fun ω => ∃ b : U → Bool, Φ b ∧ ∀ u : U, E u ω ↔ b u = true) =
      ∑ b ∈ goodB, eventProb (fun ω => ∀ u : U, E u ω ↔ b u = true) := by
    have hrew :
        eventProb (fun ω => ∃ b : U → Bool, Φ b ∧ ∀ u : U, E u ω ↔ b u = true) =
        eventProb (fun ω => ∃ b ∈ goodB, ∀ u : U, E u ω ↔ b u = true) :=
      eventProb_congr fun ω => by simp [goodB]
    rw [hrew]
    refine eventProb_disjoint_exists goodB (fun b ω => ∀ u : U, E u ω ↔ b u = true) ?_
    intro b₁ _ b₂ _ hne ω ⟨h1, h2⟩
    apply hne
    funext u
    have hiff : b₁ u = true ↔ b₂ u = true := (h1 u).symm.trans (h2 u)
    cases hb1 : b₁ u <;> cases hb2 : b₂ u <;> simp [hb1, hb2] at hiff ⊢
  have hsum_eq :
      (∑ b : U → Bool, if Φ b then ∏ u : U, (if b u then q else 1 - q) else 0) =
      ∑ b ∈ goodB, ∏ u : U, (if b u then q else 1 - q) := by
    rw [← Finset.sum_filter]
  rw [hdisj, hsum_eq, ← Finset.sum_sub_distrib]
  have hcardB : (#goodB : ℝ) ≤ (2 : ℝ) ^ (Fintype.card U) := by
    have h1 : #goodB ≤ Fintype.card (U → Bool) := Finset.card_le_univ goodB
    rw [Fintype.card_fun, Fintype.card_bool] at h1
    exact_mod_cast h1
  calc |∑ b ∈ goodB,
          (eventProb (fun ω => ∀ u : U, E u ω ↔ b u = true) -
            ∏ u : U, (if b u then q else 1 - q))|
      ≤ ∑ b ∈ goodB,
          |eventProb (fun ω => ∀ u : U, E u ω ↔ b u = true) -
            ∏ u : U, (if b u then q else 1 - q)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ goodB, (2 : ℝ) ^ (Fintype.card U) * ε₀ :=
        Finset.sum_le_sum fun b _ => abs_eventProb_bool_config_sub_le E q ε₀ hε₀ hinter b
    _ = (#goodB : ℝ) * ((2 : ℝ) ^ (Fintype.card U) * ε₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (Fintype.card U) * ((2 : ℝ) ^ (Fintype.card U) * ε₀) :=
        mul_le_mul_of_nonneg_right hcardB (by positivity)
    _ = (4 : ℝ) ^ (Fintype.card U) * ε₀ := by
        rw [← mul_assoc, ← mul_pow]
        norm_num

private lemma sum_bool_bernoulli_total {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) :
    (∑ b : ι → Bool, ∏ i : ι, (if b i then q else 1 - q)) = 1 := by
  have h := (Fintype.prod_sum (fun (_ : ι) (c : Bool) => if c then q else 1 - q)).symm
  rw [h]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_bool]
  simp

private lemma sum_bool_not_all_true (m : ℕ) (q : ℝ) :
    (∑ b : Fin m → Bool,
      if ¬ ∀ ℓ : Fin m, b ℓ = true then ∏ ℓ : Fin m, (if b ℓ then q else 1 - q) else 0) =
    1 - q ^ m := by
  have htot := sum_bool_bernoulli_total (ι := Fin m) q
  have hsplit :
      (∑ b : Fin m → Bool, ∏ ℓ : Fin m, (if b ℓ then q else 1 - q)) =
      (∑ b : Fin m → Bool,
        if ∀ ℓ : Fin m, b ℓ = true then ∏ ℓ : Fin m, (if b ℓ then q else 1 - q) else 0) +
      (∑ b : Fin m → Bool,
        if ¬ ∀ ℓ : Fin m, b ℓ = true then ∏ ℓ : Fin m, (if b ℓ then q else 1 - q) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : ∀ ℓ : Fin m, b ℓ = true <;> simp [h]
  have hall :
      (∑ b : Fin m → Bool,
        if ∀ ℓ : Fin m, b ℓ = true then ∏ ℓ : Fin m, (if b ℓ then q else 1 - q) else 0) =
      q ^ m := by
    have huniq :
        (Finset.univ.filter fun b : Fin m → Bool => ∀ ℓ : Fin m, b ℓ = true) =
        {fun _ => true} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h ℓ => by rw [h]⟩
    rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
    simp
  linarith

private lemma sum_bool_none_all_true (d m : ℕ) (q : ℝ) :
    (∑ b : Fin d → Fin m → Bool,
      if ∀ j : Fin d, ¬ ∀ ℓ : Fin m, b j ℓ = true then
        ∏ j : Fin d, ∏ ℓ : Fin m, (if b j ℓ then q else 1 - q)
      else 0) =
    (1 - q ^ m) ^ d := by
  have hrew : ∀ b : Fin d → Fin m → Bool,
      (if ∀ j : Fin d, ¬ ∀ ℓ : Fin m, b j ℓ = true then
        ∏ j : Fin d, ∏ ℓ : Fin m, (if b j ℓ then q else 1 - q)
      else 0) =
      ∏ j : Fin d,
        (if ¬ ∀ ℓ : Fin m, b j ℓ = true then
          ∏ ℓ : Fin m, (if b j ℓ then q else 1 - q)
        else 0) := by
    intro b
    split_ifs with h
    · exact Finset.prod_congr rfl fun j _ => by simp [h j]
    · push Not at h
      rcases h with ⟨j, hj⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (c : Fin m → Bool) =>
    if ¬ ∀ ℓ : Fin m, c ℓ = true then ∏ ℓ : Fin m, (if c ℓ then q else 1 - q) else 0)]
  simp_rw [sum_bool_not_all_true]
  simp

/-- Closed-form evaluation of the one-step survival Boolean CNF sum over arbitrary indexed
two-type child configurations. -/
theorem sum_bool_cnf_eq {s : ℕ} {H₁ H₂ : Type*} [Fintype H₁] [DecidableEq H₁]
    [Fintype H₂] [DecidableEq H₂] (lbl₁ : H₁ → Fin s) (lbl₂ : H₂ → Fin s) (m₁ m₂ : ℕ) (q : ℝ) :
    let U := (H₁ × Fin m₁) ⊕ (H₂ × Fin m₂)
    let Φ : (U → Bool) → Prop := fun b =>
      ∀ i : Fin s,
        (∃ e : H₁, lbl₁ e = i ∧ ∀ ℓ : Fin m₁, b (Sum.inl (e, ℓ)) = true) ∨
        (∃ e : H₂, lbl₂ e = i ∧ ∀ ℓ : Fin m₂, b (Sum.inr (e, ℓ)) = true)
    (∑ b : U → Bool, if Φ b then ∏ u : U, (if b u then q else 1 - q) else 0) =
      ∏ i : Fin s,
        (1 - (1 - q ^ m₁) ^ #(Finset.univ.filter fun e : H₁ => lbl₁ e = i) *
          (1 - q ^ m₂) ^ #(Finset.univ.filter fun e : H₂ => lbl₂ e = i)) := by
  intro U Φ
  let eH₁ : H₁ ≃ Σ i : Fin s, {e : H₁ // lbl₁ e = i} :=
    { toFun := fun e => ⟨lbl₁ e, ⟨e, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, ⟨e, he⟩⟩ => by subst he; rfl }
  let eH₂ : H₂ ≃ Σ i : Fin s, {e : H₂ // lbl₂ e = i} :=
    { toFun := fun e => ⟨lbl₂ e, ⟨e, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, ⟨e, he⟩⟩ => by subst he; rfl }
  let Fibre (i : Fin s) :=
    ({e : H₁ // lbl₁ e = i} → Fin m₁ → Bool) × ({e : H₂ // lbl₂ e = i} → Fin m₂ → Bool)
  let eB : (U → Bool) ≃ ∀ i : Fin s, Fibre i :=
    { toFun := fun b i =>
        (fun e ℓ => b (Sum.inl (e.1, ℓ)), fun e ℓ => b (Sum.inr (e.1, ℓ)))
      invFun := fun f u => match u with
        | Sum.inl (e, ℓ) => (f (lbl₁ e)).1 ⟨e, rfl⟩ ℓ
        | Sum.inr (e, ℓ) => (f (lbl₂ e)).2 ⟨e, rfl⟩ ℓ
      left_inv := fun b => by
        funext u
        rcases u with ⟨e, ℓ⟩ | ⟨e, ℓ⟩ <;> rfl
      right_inv := fun f => by
        funext i
        ext ⟨e, he⟩ ℓ
        · subst he; rfl
        · subst he; rfl }
  let Φi (i : Fin s) (p : Fibre i) : Prop :=
    (∃ e : {e : H₁ // lbl₁ e = i}, ∀ ℓ : Fin m₁, p.1 e ℓ = true) ∨
    (∃ e : {e : H₂ // lbl₂ e = i}, ∀ ℓ : Fin m₂, p.2 e ℓ = true)
  let wF (i : Fin s) (p : Fibre i) : ℝ :=
    (∏ e : {e : H₁ // lbl₁ e = i}, ∏ ℓ : Fin m₁, (if p.1 e ℓ then q else 1 - q)) *
    (∏ e : {e : H₂ // lbl₂ e = i}, ∏ ℓ : Fin m₂, (if p.2 e ℓ then q else 1 - q))
  have hΦ_iff : ∀ b : U → Bool, Φ b ↔ ∀ i : Fin s, Φi i (eB b i) := by
    intro b
    constructor
    · intro h i
      rcases h i with ⟨e, he, hall⟩ | ⟨e, he, hall⟩
      · exact Or.inl ⟨⟨e, he⟩, hall⟩
      · exact Or.inr ⟨⟨e, he⟩, hall⟩
    · intro h i
      rcases h i with ⟨⟨e, he⟩, hall⟩ | ⟨⟨e, he⟩, hall⟩
      · exact Or.inl ⟨e, he, hall⟩
      · exact Or.inr ⟨e, he, hall⟩
  have hprod_eq : ∀ b : U → Bool,
      (∏ u : U, if b u then q else 1 - q) = ∏ i : Fin s, wF i (eB b i) := by
    intro b
    dsimp only [U, wF]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type,
      Finset.prod_mul_distrib]
    congr 1
    · calc (∏ e : H₁, ∏ ℓ : Fin m₁, if b (Sum.inl (e, ℓ)) then q else 1 - q)
          = ∏ p : Σ i : Fin s, {e : H₁ // lbl₁ e = i},
              ∏ ℓ : Fin m₁, if b (Sum.inl (p.2.1, ℓ)) then q else 1 - q :=
            Fintype.prod_equiv eH₁ _ _ (fun _ => rfl)
        _ = ∏ i : Fin s, ∏ e : {e : H₁ // lbl₁ e = i},
              ∏ ℓ : Fin m₁, if (eB b i).1 e ℓ then q else 1 - q := Fintype.prod_sigma _
    · calc (∏ e : H₂, ∏ ℓ : Fin m₂, if b (Sum.inr (e, ℓ)) then q else 1 - q)
          = ∏ p : Σ i : Fin s, {e : H₂ // lbl₂ e = i},
              ∏ ℓ : Fin m₂, if b (Sum.inr (p.2.1, ℓ)) then q else 1 - q :=
            Fintype.prod_equiv eH₂ _ _ (fun _ => rfl)
        _ = ∏ i : Fin s, ∏ e : {e : H₂ // lbl₂ e = i},
              ∏ ℓ : Fin m₂, if (eB b i).2 e ℓ then q else 1 - q := Fintype.prod_sigma _
  have hsum_trans :
      (∑ b : U → Bool, if Φ b then ∏ u : U, (if b u then q else 1 - q) else 0) =
      ∑ f : ∀ i : Fin s, Fibre i,
        ∏ i : Fin s, if Φi i (f i) then wF i (f i) else 0 := by
    refine Fintype.sum_equiv eB _ _ fun b => ?_
    split_ifs with h
    · rw [hprod_eq b]
      have h' := (hΦ_iff b).mp h
      exact Finset.prod_congr rfl fun i _ => by simp [h' i]
    · have h' : ¬ ∀ i : Fin s, Φi i (eB b i) := mt (hΦ_iff b).mpr h
      push Not at h'
      rcases h' with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  rw [hsum_trans, ← Fintype.prod_sum (fun i p => if Φi i p then wF i p else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  let d₁ := #(Finset.univ.filter fun e : H₁ => lbl₁ e = i)
  let d₂ := #(Finset.univ.filter fun e : H₂ => lbl₂ e = i)
  have hc₁ : Fintype.card {e : H₁ // lbl₁ e = i} = d₁ := Fintype.card_subtype _
  have hc₂ : Fintype.card {e : H₂ // lbl₂ e = i} = d₂ := Fintype.card_subtype _
  let eq₁ : {e : H₁ // lbl₁ e = i} ≃ Fin d₁ := Fintype.equivFinOfCardEq hc₁
  let eq₂ : {e : H₂ // lbl₂ e = i} ≃ Fin d₂ := Fintype.equivFinOfCardEq hc₂
  let eqF : Fibre i ≃ (Fin d₁ → Fin m₁ → Bool) × (Fin d₂ → Fin m₂ → Bool) :=
    { toFun := fun p => (fun j => p.1 (eq₁.symm j), fun j => p.2 (eq₂.symm j))
      invFun := fun q => (fun e => q.1 (eq₁ e), fun e => q.2 (eq₂ e))
      left_inv := fun ⟨p₁, p₂⟩ => Prod.ext (funext fun e => by simp) (funext fun e => by simp)
      right_inv := fun ⟨q₁, q₂⟩ => Prod.ext (funext fun j => by simp) (funext fun j => by simp) }
  have htot : (∑ p : Fibre i, wF i p) = 1 := by
    dsimp only [Fibre, wF]
    rw [Fintype.sum_prod_type]
    dsimp only
    have hfac :
        (∑ x : {e : H₁ // lbl₁ e = i} → Fin m₁ → Bool,
          ∑ y : {e : H₂ // lbl₂ e = i} → Fin m₂ → Bool,
            (∏ e, ∏ ℓ, if x e ℓ then q else 1 - q) *
            (∏ e, ∏ ℓ, if y e ℓ then q else 1 - q)) =
        (∑ x : {e : H₁ // lbl₁ e = i} → Fin m₁ → Bool, ∏ e, ∏ ℓ, if x e ℓ then q else 1 - q) *
        (∑ y : {e : H₂ // lbl₂ e = i} → Fin m₂ → Bool, ∏ e, ∏ ℓ, if y e ℓ then q else 1 - q) := by
      rw [Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm, ← Finset.sum_mul]
    rw [hfac]
    have h1 : (∑ x : {e : H₁ // lbl₁ e = i} → Fin m₁ → Bool,
        ∏ e, ∏ ℓ, if x e ℓ then q else 1 - q) = 1 := by
      have hcur : (∑ x : {e : H₁ // lbl₁ e = i} → Fin m₁ → Bool,
          ∏ e, ∏ ℓ, if x e ℓ then q else 1 - q) =
        ∑ y : ({e : H₁ // lbl₁ e = i} × Fin m₁) → Bool,
          ∏ p, if y p then q else 1 - q :=
        Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun x => by rw [Fintype.prod_prod_type]; rfl
      rw [hcur, sum_bool_bernoulli_total]
    have h2 : (∑ x : {e : H₂ // lbl₂ e = i} → Fin m₂ → Bool,
        ∏ e, ∏ ℓ, if x e ℓ then q else 1 - q) = 1 := by
      have hcur : (∑ x : {e : H₂ // lbl₂ e = i} → Fin m₂ → Bool,
          ∏ e, ∏ ℓ, if x e ℓ then q else 1 - q) =
        ∑ y : ({e : H₂ // lbl₂ e = i} × Fin m₂) → Bool,
          ∏ p, if y p then q else 1 - q :=
        Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun x => by rw [Fintype.prod_prod_type]; rfl
      rw [hcur, sum_bool_bernoulli_total]
    rw [h1, h2, mul_one]
  have hsplit : (∑ p : Fibre i, wF i p) =
      (∑ p : Fibre i, if Φi i p then wF i p else 0) +
      (∑ p : Fibre i, if ¬ Φi i p then wF i p else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by by_cases h : Φi i p <;> simp [h]
  have hcomp :
      (∑ p : Fibre i, if ¬ Φi i p then wF i p else 0) =
      (1 - q ^ m₁) ^ d₁ * (1 - q ^ m₂) ^ d₂ := by
    have htrans :
        (∑ p : Fibre i, if ¬ Φi i p then wF i p else 0) =
        ∑ ab : (Fin d₁ → Fin m₁ → Bool) × (Fin d₂ → Fin m₂ → Bool),
          (if ∀ j : Fin d₁, ¬ ∀ ℓ : Fin m₁, ab.1 j ℓ = true then
            ∏ j : Fin d₁, ∏ ℓ : Fin m₁, (if ab.1 j ℓ then q else 1 - q) else 0) *
          (if ∀ j : Fin d₂, ¬ ∀ ℓ : Fin m₂, ab.2 j ℓ = true then
            ∏ j : Fin d₂, ∏ ℓ : Fin m₂, (if ab.2 j ℓ then q else 1 - q) else 0) := by
      refine Fintype.sum_equiv eqF _ _ fun p => ?_
      have heq1 : ∀ e, (eqF p).1 (eq₁ e) = p.1 e := fun e => by
        change p.1 (eq₁.symm (eq₁ e)) = p.1 e; rw [eq₁.symm_apply_apply]
      have heq2 : ∀ e, (eqF p).2 (eq₂ e) = p.2 e := fun e => by
        change p.2 (eq₂.symm (eq₂ e)) = p.2 e; rw [eq₂.symm_apply_apply]
      have hnot_iff : ¬ Φi i p ↔
          (∀ j : Fin d₁, ¬ ∀ ℓ : Fin m₁, (eqF p).1 j ℓ = true) ∧
          (∀ j : Fin d₂, ¬ ∀ ℓ : Fin m₂, (eqF p).2 j ℓ = true) := by
        dsimp only [Φi]
        rw [not_or, not_exists, not_exists]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun j => h1 (eq₁.symm j), fun j => h2 (eq₂.symm j)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun e => by simpa [heq1 e] using h1 (eq₁ e),
            fun e => by simpa [heq2 e] using h2 (eq₂ e)⟩
      have hw_eq : wF i p =
          (∏ j : Fin d₁, ∏ ℓ : Fin m₁, if (eqF p).1 j ℓ then q else 1 - q) *
          (∏ j : Fin d₂, ∏ ℓ : Fin m₂, if (eqF p).2 j ℓ then q else 1 - q) := by
        dsimp only [wF]
        congr 1
        · exact Fintype.prod_equiv eq₁ _ _ fun e => by simp [heq1 e]
        · exact Fintype.prod_equiv eq₂ _ _ fun e => by simp [heq2 e]
      rw [hw_eq]
      have hite : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R],
          (P ↔ Q ∧ R) → ∀ (a b : ℝ),
          (if P then a * b else 0) = (if Q then a else 0) * (if R then b else 0) := by
        intro P Q R _ _ _ hP a b
        by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]
      exact hite _ _ _ hnot_iff _ _
    rw [htrans, Fintype.sum_prod_type]
    dsimp only
    calc (∑ x : Fin d₁ → Fin m₁ → Bool, ∑ y : Fin d₂ → Fin m₂ → Bool,
            (if ∀ j : Fin d₁, ¬ ∀ ℓ : Fin m₁, x j ℓ = true then
              ∏ j : Fin d₁, ∏ ℓ : Fin m₁, (if x j ℓ then q else 1 - q) else 0) *
            (if ∀ j : Fin d₂, ¬ ∀ ℓ : Fin m₂, y j ℓ = true then
              ∏ j : Fin d₂, ∏ ℓ : Fin m₂, (if y j ℓ then q else 1 - q) else 0))
        = ∑ x : Fin d₁ → Fin m₁ → Bool,
            (if ∀ j : Fin d₁, ¬ ∀ ℓ : Fin m₁, x j ℓ = true then
              ∏ j : Fin d₁, ∏ ℓ : Fin m₁, (if x j ℓ then q else 1 - q) else 0) *
            (∑ y : Fin d₂ → Fin m₂ → Bool,
              if ∀ j : Fin d₂, ¬ ∀ ℓ : Fin m₂, y j ℓ = true then
                ∏ j : Fin d₂, ∏ ℓ : Fin m₂, (if y j ℓ then q else 1 - q) else 0) :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ x : Fin d₁ → Fin m₁ → Bool,
            if ∀ j : Fin d₁, ¬ ∀ ℓ : Fin m₁, x j ℓ = true then
              ∏ j : Fin d₁, ∏ ℓ : Fin m₁, (if x j ℓ then q else 1 - q) else 0) *
          (∑ y : Fin d₂ → Fin m₂ → Bool,
            if ∀ j : Fin d₂, ¬ ∀ ℓ : Fin m₂, y j ℓ = true then
              ∏ j : Fin d₂, ∏ ℓ : Fin m₂, (if y j ℓ then q else 1 - q) else 0) :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - q ^ m₁) ^ d₁ * (1 - q ^ m₂) ^ d₂ := by
          rw [sum_bool_none_all_true, sum_bool_none_all_true]
  linarith

end InclusionExclusion

section CleanHitDecomposition

variable {V : Type*}

/-- Target vertex finset `Finset.univ.map w` for an injective vertex tuple `w : Fin s ↪ V`. -/
@[expose] def targetSet {s : ℕ} (w : Fin s ↪ V) : Finset V :=
  Finset.univ.map w

lemma card_targetSet {s : ℕ} (w : Fin s ↪ V) : #(targetSet w) = s := by
  simp [targetSet]

lemma mem_targetSet_iff {s : ℕ} (w : Fin s ↪ V) (v : V) :
    v ∈ targetSet w ↔ ∃ i : Fin s, w i = v := by
  simp [targetSet]

/-- Residual vertex subtype `V \ targetSet w`. -/
abbrev OutsideVerts {s : ℕ} (w : Fin s ↪ V) : Type _ :=
  {u : V // u ∉ targetSet w}

lemma card_outsideVerts [Fintype V] [DecidableEq V] {s : ℕ} (w : Fin s ↪ V) :
    Fintype.card (OutsideVerts w) = Fintype.card V - s := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, card_targetSet]

/-- An edge tuple `f : Fin k → V` misses `targetSet w`. -/
@[expose] def isMiss {s k : ℕ} (w : Fin s ↪ V) (f : Fin k → V) : Prop :=
  ∀ a : Fin k, f a ∉ targetSet w

/-- An edge tuple `f : Fin k → V` cleanly hits `w i` in a unique slot, with all other slots in
`OutsideVerts w`. -/
@[expose] def isCleanHitAt {s k : ℕ} (w : Fin s ↪ V) (i : Fin s) (f : Fin k → V) : Prop :=
  ∃ a : Fin k, f a = w i ∧ ∀ b : Fin k, b ≠ a → f b ∉ targetSet w

/-- An edge family `h : Fin m → Fin k → V` matches a clean-hit assignment
`assign : Fin m → Option (Fin s)`. -/
@[expose] def MatchesAssign {s m k : ℕ} (w : Fin s ↪ V) (assign : Fin m → Option (Fin s))
    (h : Fin m → Fin k → V) : Prop :=
  ∀ e : Fin m, match assign e with
    | none => isMiss w (h e)
    | some i => isCleanHitAt w i (h e)

/-- Degree vector of an assignment `assign : Fin m → Option (Fin s)` at target `i : Fin s`. -/
noncomputable def degVec {s m : ℕ} (assign : Fin m → Option (Fin s)) (i : Fin s) : ℕ := by
  classical exact #(Finset.univ.filter fun e : Fin m => assign e = some i)

lemma degVec_eq_card {s m : ℕ} (assign : Fin m → Option (Fin s)) (i : Fin s) :
    degVec assign i = #(Finset.univ.filter fun e : Fin m => assign e = some i) := by
  unfold degVec
  congr 1

lemma sum_degVec_eq_card_isSome {s m : ℕ} (assign : Fin m → Option (Fin s)) :
    ∑ i : Fin s, degVec assign i = #(Finset.univ.filter fun e : Fin m => (assign e).isSome) := by
  classical
  simp_rw [degVec_eq_card]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    cases h : assign e with
    | none => simp
    | some i => simp
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2
    exact hij (Option.some.inj e2)

lemma sum_degVec_le {s m : ℕ} (assign : Fin m → Option (Fin s)) :
    ∑ i : Fin s, degVec assign i ≤ m := by
  rw [sum_degVec_eq_card_isSome]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Distinct clean-hit assignments yield disjoint events `MatchesAssign`. -/
lemma matchesAssign_unique {s m k : ℕ} {w : Fin s ↪ V} {a₁ a₂ : Fin m → Option (Fin s)}
    {h : Fin m → Fin k → V} (h1 : MatchesAssign w a₁ h) (h2 : MatchesAssign w a₂ h) :
    a₁ = a₂ := by
  funext e
  have he1 := h1 e
  have he2 := h2 e
  cases ha1 : a₁ e with
  | none =>
    rw [ha1] at he1
    cases ha2 : a₂ e with
    | none => rfl
    | some j =>
      rw [ha2] at he2
      rcases he2 with ⟨a, ha, _⟩
      exact absurd ((mem_targetSet_iff w (h e a)).mpr ⟨j, ha.symm⟩) (he1 a)
  | some i =>
    rw [ha1] at he1
    cases ha2 : a₂ e with
    | none =>
      rw [ha2] at he2
      rcases he1 with ⟨a, ha, _⟩
      exact absurd ((mem_targetSet_iff w (h e a)).mpr ⟨i, ha.symm⟩) (he2 a)
    | some j =>
      rw [ha2] at he2
      rcases he1 with ⟨a, ha, hrest1⟩
      rcases he2 with ⟨b, hb, _⟩
      have hab : b = a := by
        by_contra hne
        exact hrest1 b hne ((mem_targetSet_iff w (h e b)).mpr ⟨j, hb.symm⟩)
      subst hab
      exact congrArg some (w.injective (ha.symm.trans hb))

/-- Equivalence between miss-tuples `{f : Fin k → V // isMiss w f}` and `Fin k → OutsideVerts w`. -/
def missEquiv {s k : ℕ} (w : Fin s ↪ V) :
    {f : Fin k → V // isMiss w f} ≃ (Fin k → OutsideVerts w) where
  toFun f a := ⟨f.1 a, f.2 a⟩
  invFun g := ⟨fun a => (g a).1, fun a => (g a).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Helper equivalence for clean hits at `w i` when arity is `n + 1`. -/
noncomputable def cleanHitEquivSucc {s n : ℕ} (w : Fin s ↪ V) (i : Fin s) :
    {f : Fin (n + 1) → V // isCleanHitAt w i f} ≃ Fin (n + 1) × (Fin n → OutsideVerts w) where
  toFun f :=
    let a : Fin (n + 1) := Classical.choose f.2
    let ha := Classical.choose_spec f.2
    (a, fun ℓ => ⟨f.1 (a.succAbove ℓ), ha.2 _ (Fin.succAbove_ne a ℓ)⟩)
  invFun p :=
    ⟨Fin.insertNth (α := fun _ => V) p.1 (w i) (fun ℓ => (p.2 ℓ).1),
      ⟨p.1, by simp [Fin.insertNth_apply_same], fun b hb => by
        rcases Fin.exists_succAbove_eq hb with ⟨ℓ, rfl⟩
        simpa [Fin.insertNth_apply_succAbove] using (p.2 ℓ).2⟩⟩
  left_inv := by
    rintro ⟨f, hf⟩
    apply Subtype.ext
    dsimp only
    let a : Fin (n + 1) := Classical.choose hf
    have ha := Classical.choose_spec hf
    funext b
    by_cases hba : b = a
    · subst hba
      simpa [a] using ha.1.symm
    · rcases Fin.exists_succAbove_eq hba with ⟨ℓ, rfl⟩
      simp [a, Fin.insertNth_apply_succAbove]
  right_inv := by
    rintro ⟨a, rest⟩
    dsimp only
    let f : Fin (n + 1) → V := Fin.insertNth (α := fun _ => V) a (w i) (fun ℓ => (rest ℓ).1)
    have hf : isCleanHitAt w i f :=
      ⟨a, by simp [f, Fin.insertNth_apply_same], fun b hb => by
        rcases Fin.exists_succAbove_eq hb with ⟨ℓ, rfl⟩
        simpa [f, Fin.insertNth_apply_succAbove] using (rest ℓ).2⟩
    have ha_eq : Classical.choose hf = a := by
      have hspec := Classical.choose_spec hf
      by_contra hne
      rcases Fin.exists_succAbove_eq hne with ⟨ℓ, hℓ⟩
      have hmem : f (Classical.choose hf) ∈ targetSet w :=
        (mem_targetSet_iff w _).mpr ⟨i, hspec.1.symm⟩
      rw [← hℓ] at hmem
      have hval : f (a.succAbove ℓ) = (rest ℓ).1 := by simp [f, Fin.insertNth_apply_succAbove]
      rw [hval] at hmem
      exact (rest ℓ).2 hmem
    refine Prod.ext ha_eq (funext fun ℓ => Subtype.ext ?_)
    dsimp only
    rw [ha_eq]
    simp [Fin.insertNth_apply_succAbove]

/-- Equivalence between `{f : Fin k → V // isCleanHitAt w i f}` and
`Fin k × (Fin (k - 1) → OutsideVerts w)` for any `k ≥ 1`. -/
noncomputable def cleanHitEquiv {s k : ℕ} (hk : 1 ≤ k) (w : Fin s ↪ V) (i : Fin s) :
    {f : Fin k → V // isCleanHitAt w i f} ≃ Fin k × (Fin (k - 1) → OutsideVerts w) :=
  let hcast : k - 1 + 1 = k := Nat.sub_add_cancel hk
  let e1 : {f : Fin k → V // isCleanHitAt w i f} ≃
      {g : Fin (k - 1 + 1) → V // isCleanHitAt w i g} :=
    { toFun := fun f => ⟨fun a => f.1 (a.cast hcast), by
        rcases f.2 with ⟨a, ha1, ha2⟩
        refine ⟨a.cast hcast.symm, by simpa using ha1, fun b hb => ?_⟩
        exact ha2 (b.cast hcast) (fun hEq => hb (Fin.ext (by simpa using congrArg Fin.val hEq)))⟩
      invFun := fun g => ⟨fun a => g.1 (a.cast hcast.symm), by
        rcases g.2 with ⟨a, ha1, ha2⟩
        refine ⟨a.cast hcast, by simpa using ha1, fun b hb => ?_⟩
        exact ha2 (b.cast hcast.symm)
          (fun hEq => hb (Fin.ext (by simpa using congrArg Fin.val hEq)))⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (by funext a; simp)
      right_inv := fun ⟨g, _⟩ => Subtype.ext (by funext a; simp) }
  e1.trans ((cleanHitEquivSucc w i).trans (Equiv.prodCongr (finCongr hcast) (Equiv.refl _)))

lemma cleanHitEquiv_symm_mem_range_iff {s k : ℕ} (hk : 1 ≤ k) (w : Fin s ↪ V) (i : Fin s)
    (a : Fin k) (rest : Fin (k - 1) → OutsideVerts w) (v : V) :
    (∃ b : Fin k, ((cleanHitEquiv hk w i).symm (a, rest)).1 b = v) ↔
      v = w i ∨ ∃ ℓ : Fin (k - 1), (rest ℓ).1 = v := by
  let hcast : k - 1 + 1 = k := Nat.sub_add_cancel hk
  let a' : Fin (k - 1 + 1) := a.cast hcast.symm
  have hval : ∀ b : Fin k,
      ((cleanHitEquiv hk w i).symm (a, rest)).1 b =
      Fin.insertNth (α := fun _ => V) a' (w i) (fun ℓ => (rest ℓ).1) (b.cast hcast.symm) := by
    intro b
    rfl
  simp_rw [hval]
  constructor
  · rintro ⟨b, hb⟩
    by_cases hba : b.cast hcast.symm = a'
    · rw [hba] at hb
      simp only [Fin.insertNth_apply_same] at hb
      exact Or.inl hb.symm
    · rcases Fin.exists_succAbove_eq hba with ⟨ℓ, hℓ⟩
      rw [← hℓ, Fin.insertNth_apply_succAbove] at hb
      exact Or.inr ⟨ℓ, hb⟩
  · rintro (rfl | ⟨ℓ, rfl⟩)
    · refine ⟨a, ?_⟩
      simp [a', Fin.insertNth_apply_same]
    · refine ⟨(a'.succAbove ℓ).cast hcast, ?_⟩
      simp [Fin.insertNth_apply_succAbove]

/-- Exact probability of a single fixed clean-hit assignment `assign : Fin m → Option (Fin s)`. -/
theorem eventProb_matchesAssign_eq [Fintype V] [Nonempty V] {s m k : ℕ} (hk : 1 ≤ k)
    (w : Fin s ↪ V) (hs : s ≤ Fintype.card V) (assign : Fin m → Option (Fin s)) :
    let D := ∑ i : Fin s, degVec assign i
    eventProb (MatchesAssign (k := k) w assign) =
      (k : ℝ) ^ D / (Fintype.card V : ℝ) ^ D *
        (1 - (s : ℝ) / (Fintype.card V : ℝ)) ^ (k * m - D) := by
  classical
  intro D
  have hD_eq : D = #(Finset.univ.filter fun e : Fin m => (assign e).isSome) :=
    sum_degVec_eq_card_isSome assign
  have hD_le : D ≤ m := sum_degVec_le assign
  have hkm : D ≤ k * m := hD_le.trans (Nat.le_mul_of_pos_left m (by omega))
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [eventProb_eq_card_div]
  let Fiber := {h : Fin m → Fin k → V // MatchesAssign w assign h}
  have hcard_filt : #(Finset.univ.filter (MatchesAssign (k := k) w assign)) =
      Fintype.card Fiber :=
    (Fintype.card_subtype _).symm
  rw [hcard_filt]
  let eFiber : Fiber ≃ ∀ e : Fin m,
      {f : Fin k → V // match assign e with | none => isMiss w f | some i => isCleanHitAt w i f} :=
    { toFun := fun h e => ⟨h.1 e, h.2 e⟩
      invFun := fun g => ⟨fun e => (g e).1, fun e => (g e).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_e : ∀ e : Fin m,
      Fintype.card {f : Fin k → V //
          match assign e with | none => isMiss w f | some i => isCleanHitAt w i f} =
      match assign e with
      | none => (Fintype.card V - s) ^ k
      | some _ => k * (Fintype.card V - s) ^ (k - 1) := by
    intro e
    cases ha : assign e with
    | none =>
      rw [Fintype.card_congr (missEquiv w), Fintype.card_fun, Fintype.card_fin, card_outsideVerts]
    | some i =>
      rw [Fintype.card_congr (cleanHitEquiv hk w i), Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin, card_outsideVerts]
  have hcard_Fiber : Fintype.card Fiber = k ^ D * (Fintype.card V - s) ^ (k * m - D) := by
    rw [Fintype.card_congr eFiber, Fintype.card_pi]
    simp_rw [hcard_e]
    let S_hit : Finset (Fin m) := Finset.univ.filter fun e => (assign e).isSome
    let S_miss : Finset (Fin m) := Finset.univ.filter fun e => assign e = none
    have hdisj : Disjoint S_hit S_miss := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e2] at e1; simp at e1
    have hunion : S_hit ∪ S_miss = Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_hit, S_miss]
      cases assign e <;> simp
    have hcard_hit : #S_hit = D := hD_eq.symm
    have hcard_miss : #S_miss = m - D := by
      have hsum : #S_hit + #S_miss = m := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hunion, Finset.prod_union hdisj]
    have hprod_hit :
        (∏ e ∈ S_hit, match assign e with
          | none => (Fintype.card V - s) ^ k
          | some _ => k * (Fintype.card V - s) ^ (k - 1)) =
        k ^ D * (Fintype.card V - s) ^ ((k - 1) * D) := by
      have h1 : ∀ e ∈ S_hit, (match assign e with
          | none => (Fintype.card V - s) ^ k
          | some _ => k * (Fintype.card V - s) ^ (k - 1)) =
          k * (Fintype.card V - s) ^ (k - 1) := by
        intro e he
        have hs1 := (Finset.mem_filter.mp he).2
        cases h : assign e with
        | none => rw [h] at hs1; simp at hs1
        | some _ => rfl
      rw [Finset.prod_congr rfl h1, Finset.prod_const, hcard_hit, mul_pow, ← pow_mul]
    have hprod_miss :
        (∏ e ∈ S_miss, match assign e with
          | none => (Fintype.card V - s) ^ k
          | some _ => k * (Fintype.card V - s) ^ (k - 1)) =
        (Fintype.card V - s) ^ (k * (m - D)) := by
      have h1 : ∀ e ∈ S_miss, (match assign e with
          | none => (Fintype.card V - s) ^ k
          | some _ => k * (Fintype.card V - s) ^ (k - 1)) =
          (Fintype.card V - s) ^ k := by
        intro e he
        rw [(Finset.mem_filter.mp he).2]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, hcard_miss, ← pow_mul]
    rw [hprod_hit, hprod_miss, mul_assoc, ← pow_add]
    congr 2
    have hexp : (k - 1) * D + k * (m - D) = k * m - D := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      have hm1 : m = (m - D) + D := (Nat.sub_add_cancel hD_le).symm
      calc (k - 1) * D + k * (m - D)
          = ((k - 1) * D + D + k * (m - D)) - D := by omega
        _ = (k * D + k * (m - D)) - D := by
            congr 1
            have : (k - 1) * D + D = ((k - 1) + 1) * D := by ring
            rw [this, ← hk1]
        _ = k * m - D := by rw [← Nat.mul_add, add_comm, ← hm1]
    exact hexp
  rw [hcard_Fiber, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul]
  have hsub_cast : ((Fintype.card V - s : ℕ) : ℝ) = (Fintype.card V : ℝ) - (s : ℝ) :=
    Nat.cast_sub hs
  have hratio : ((Fintype.card V : ℝ) - (s : ℝ)) / (Fintype.card V : ℝ) =
      1 - (s : ℝ) / (Fintype.card V : ℝ) := by
    field_simp [ne_of_gt hn_pos]
  push_cast
  rw [hsub_cast, ← hratio, div_pow]
  have hpow_tot : (Fintype.card V : ℝ) ^ (k * m) =
      (Fintype.card V : ℝ) ^ D * (Fintype.card V : ℝ) ^ (k * m - D) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [hpow_tot]
  ring

private lemma nat_descFactorial_mul (m a b : ℕ) :
    Nat.descFactorial m a * Nat.descFactorial (m - a) b = Nat.descFactorial m (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ← ih, Nat.sub_sub]
    ring

/-- Exact multinomial count of assignments `assign : Fin m → Option (Fin s)` realizing a prescribed
degree vector `d : Fin s → ℕ`: `count * ∏ i, (d i)! = Nat.descFactorial m (∑ i, d i)`. -/
theorem card_assign_with_degVec_mul_fact (s m : ℕ) (d : Fin s → ℕ) :
    #(Finset.univ.filter fun assign : Fin m → Option (Fin s) =>
        ∀ i : Fin s, degVec assign i = d i) * (∏ i : Fin s, (d i)!) =
      Nat.descFactorial m (∑ i : Fin s, d i) := by
  classical
  induction s generalizing m with
  | zero =>
    have hun : (Finset.univ.filter fun assign : Fin m → Option (Fin 0) =>
        ∀ i : Fin 0, degVec assign i = d i) = {fun _ => none} := by
      ext assign
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        funext e
        cases h : assign e with
        | none => rfl
        | some i => exact i.elim0
      · intro _ i; exact i.elim0
    rw [hun, Finset.card_singleton]
    simp
  | succ s ih =>
    let dLast : ℕ := d (Fin.last s)
    let dPrev : Fin s → ℕ := fun i => d i.castSucc
    let S_all : Finset (Fin m → Option (Fin (s + 1))) :=
      Finset.univ.filter fun assign => ∀ i : Fin (s + 1), degVec assign i = d i
    let fiber (A : Finset (Fin m)) : Finset (Fin m → Option (Fin (s + 1))) :=
      S_all.filter fun assign =>
        (Finset.univ.filter fun e : Fin m => assign e = some (Fin.last s)) = A
    have hdisj :
        (↑(Finset.powersetCard dLast (Finset.univ : Finset (Fin m))) :
          Set (Finset (Fin m))).PairwiseDisjoint fiber := by
      intro A _ B _ hAB
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro assign h1 h2
      exact hAB ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hbiUnion :
        S_all = (Finset.powersetCard dLast (Finset.univ : Finset (Fin m))).biUnion fiber := by
      ext assign
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        fiber, Finset.mem_filter]
      constructor
      · intro h
        refine ⟨Finset.univ.filter fun e : Fin m => assign e = some (Fin.last s), ?_, h, rfl⟩
        rw [← degVec_eq_card]
        exact (Finset.mem_filter.mp h).2 (Fin.last s)
      · rintro ⟨_, _, h, _⟩; exact h
    have hcard_fiber : ∀ A ∈ Finset.powersetCard dLast (Finset.univ : Finset (Fin m)),
        #(fiber A) =
        #(Finset.univ.filter fun assign' : Fin (m - dLast) → Option (Fin s) =>
          ∀ i : Fin s, degVec assign' i = dPrev i) := by
      intro A hA
      have hA_card : #A = dLast := (Finset.mem_powersetCard.mp hA).2
      have hcomp_card : Fintype.card {e : Fin m // e ∉ A} = m - dLast := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hA_card, Fintype.card_fin]
      let eComp : {e : Fin m // e ∉ A} ≃ Fin (m - dLast) := Fintype.equivFinOfCardEq hcomp_card
      let lift (assign' : Fin (m - dLast) → Option (Fin s)) : Fin m → Option (Fin (s + 1)) :=
        fun e => if he : e ∈ A then some (Fin.last s)
          else (assign' (eComp ⟨e, he⟩)).map Fin.castSucc
      have hcard_eq : ∀ assign' (i : Fin s),
          degVec (lift assign') i.castSucc = degVec assign' i := by
        intro assign' i
        rw [degVec_eq_card, degVec_eq_card]
        refine Finset.card_bij (fun e he => eComp ⟨e, by
            intro hmem
            have h1 := (Finset.mem_filter.mp he).2
            simp only [lift, hmem, ↓reduceDIte] at h1
            have h2 := Option.some.inj h1
            have hv := congrArg Fin.val h2
            simp at hv
            omega⟩) ?_ ?_ ?_
        · intro e he
          have h1 := (Finset.mem_filter.mp he).2
          have hnot : e ∉ A := by
            intro hmem
            simp only [lift, hmem, ↓reduceDIte] at h1
            have hv := congrArg Fin.val (Option.some.inj h1)
            simp at hv
            omega
          simp only [lift, hnot, ↓reduceDIte] at h1
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          cases hval : assign' (eComp ⟨e, hnot⟩) with
          | none => rw [hval] at h1; simp at h1
          | some j =>
            rw [hval] at h1
            simp only [Option.map_some, Option.some.injEq] at h1
            exact congrArg some (Fin.castSucc_injective s h1)
        · intro e₁ he₁ e₂ he₂ hEq
          exact congrArg Subtype.val (eComp.injective hEq)
        · intro j hj
          let e := (eComp.symm j).1
          have hnot : e ∉ A := (eComp.symm j).2
          refine ⟨e, ?_, by simp [e]⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [lift, hnot, ↓reduceDIte]
          have hjeq : eComp ⟨e, hnot⟩ = j := by simp [e]
          rw [hjeq, (Finset.mem_filter.mp hj).2]
          rfl
      have hlast_eq : ∀ assign',
          (Finset.univ.filter fun e : Fin m => lift assign' e = some (Fin.last s)) = A := by
        intro assign'
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift]
        split_ifs with he
        · simp [he]
        · simp only [he, iff_false]
          cases hval : assign' (eComp ⟨e, he⟩) with
          | none => simp
          | some j =>
            simp only [Option.map_some, Option.some.injEq]
            intro hEq
            have hv := congrArg Fin.val hEq
            simp at hv
            omega
      symm
      refine Finset.card_bij (fun assign' _ => lift assign') ?_ ?_ ?_
      · intro assign' hmem
        have hdeg := (Finset.mem_filter.mp hmem).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, hlast_eq assign'⟩
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [degVec_eq_card, hlast_eq assign', hA_card]
        · rw [hcard_eq assign' i']; exact hdeg i'
      · intro a₁ _ a₂ _ hEq
        funext j
        let e := (eComp.symm j).1
        have hnot : e ∉ A := (eComp.symm j).2
        have he := congrFun hEq e
        simp only [lift, hnot, ↓reduceDIte, show eComp ⟨e, hnot⟩ = j by simp [e]] at he
        exact Option.map_injective (Fin.castSucc_injective s) he
      · intro assign hmem
        have hS := (Finset.mem_filter.mp hmem).1
        have hfilt := (Finset.mem_filter.mp hmem).2
        have hdeg := (Finset.mem_filter.mp hS).2
        let extract (j : Fin (m - dLast)) : Option (Fin s) :=
          let e := eComp.symm j
          match assign e.1 with
          | none => none
          | some i =>
            if hi : i.val < s then some ⟨i.val, hi⟩ else none
        have hlift : lift extract = assign := by
          funext e
          dsimp only [lift]
          split_ifs with he
          · have hmem' : e ∈ Finset.univ.filter fun e => assign e = some (Fin.last s) :=
              hfilt.symm ▸ he
            exact (Finset.mem_filter.mp hmem').2.symm
          · dsimp only [extract]
            have hsym : eComp.symm (eComp ⟨e, he⟩) = ⟨e, he⟩ := eComp.symm_apply_apply _
            rw [hsym]
            cases hval : assign e with
            | none => rfl
            | some i =>
              have hlt : i.val < s := by
                by_contra hge
                have hi_last : i = Fin.last s := Fin.ext (by simp; omega)
                have hmem' : e ∈ A := hfilt ▸ Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by rw [hval, hi_last]⟩
                exact he hmem'
              simp [hlt]
        refine ⟨extract, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i' => ?_⟩, hlift⟩
        rw [← hcard_eq extract i', hlift]
        exact hdeg i'.castSucc
    have hcard_Sall : #S_all = Nat.choose m dLast *
        #(Finset.univ.filter fun assign' : Fin (m - dLast) → Option (Fin s) =>
          ∀ i : Fin s, degVec assign' i = dPrev i) := by
      rw [hbiUnion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_fiber, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcard_Sall, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hih := ih (m - dLast) dPrev
    calc Nat.choose m dLast *
            #(Finset.univ.filter fun assign' : Fin (m - dLast) → Option (Fin s) =>
              ∀ i : Fin s, degVec assign' i = dPrev i) *
            ((∏ i : Fin s, (dPrev i)!) * dLast !)
        = (Nat.choose m dLast * dLast !) *
            (#(Finset.univ.filter fun assign' : Fin (m - dLast) → Option (Fin s) =>
              ∀ i : Fin s, degVec assign' i = dPrev i) * (∏ i : Fin s, (dPrev i)!)) := by ring
      _ = (Nat.choose m dLast * dLast !) *
            Nat.descFactorial (m - dLast) (∑ i : Fin s, dPrev i) := by
          rw [hih]
      _ = Nat.descFactorial m dLast * Nat.descFactorial (m - dLast) (∑ i : Fin s, dPrev i) := by
          rw [mul_comm (m.choose dLast), ← Nat.descFactorial_eq_factorial_mul_choose]
      _ = Nat.descFactorial m (dLast + ∑ i : Fin s, dPrev i) := nat_descFactorial_mul m _ _
      _ = Nat.descFactorial m ((∑ i : Fin s, dPrev i) + dLast) := by rw [add_comm]

/-- Exact identity: the sum of `eventProb (MatchesAssign w assign)` over all clean-hit assignments
with degree vector `d : Fin s → Fin B` equals `multinomialWeight s k n m d`. -/
theorem sum_eventProb_matchesAssign_with_degVec_eq_multinomialWeight [Fintype V] [Nonempty V]
    {s m k B : ℕ} (hk : 1 ≤ k) (w : Fin s ↪ V) (hs : s ≤ Fintype.card V) (d : Fin s → Fin B) :
    (∑ assign ∈ Finset.univ.filter
        (fun assign : Fin m → Option (Fin s) => ∀ i : Fin s, degVec assign i = (d i).val),
      eventProb (MatchesAssign (k := k) w assign)) =
      multinomialWeight s k (Fintype.card V) m d := by
  classical
  let Aset : Finset (Fin m → Option (Fin s)) :=
    Finset.univ.filter fun assign => ∀ i : Fin s, degVec assign i = (d i).val
  let D : ℕ := ∑ i : Fin s, (d i).val
  have hterm : ∀ assign ∈ Aset,
      eventProb (MatchesAssign (k := k) w assign) =
      (k : ℝ) ^ D / (Fintype.card V : ℝ) ^ D *
        (1 - (s : ℝ) / (Fintype.card V : ℝ)) ^ (k * m - D) := by
    intro assign hmem
    have hdeg := (Finset.mem_filter.mp hmem).2
    have hsum : ∑ i : Fin s, degVec assign i = D :=
      Finset.sum_congr rfl fun i _ => hdeg i
    rw [eventProb_matchesAssign_eq hk w hs assign, hsum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcount : (#Aset : ℝ) * (∏ i : Fin s, ((d i).val ! : ℝ)) = (Nat.descFactorial m D : ℝ) := by
    exact_mod_cast card_assign_with_degVec_mul_fact s m (fun i => (d i).val)
  have hfact_pos : (0 : ℝ) < ∏ i : Fin s, ((d i).val ! : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcard_eq : (#Aset : ℝ) = (Nat.descFactorial m D : ℝ) / (∏ i : Fin s, ((d i).val ! : ℝ)) :=
    eq_div_of_mul_eq (ne_of_gt hfact_pos) hcount
  rw [hcard_eq, multinomialWeight_eq]
  dsimp only [D]
  have hprod_div :
      (∏ i : Fin s, (k : ℝ) ^ (d i).val / ((d i).val ! : ℝ)) =
      (k : ℝ) ^ D / (∏ i : Fin s, ((d i).val ! : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_div]
  ring

/-- Index type for the child vertices of clean-hit edges under `(a₁, a₂)`. -/
abbrev MixedChildIdx {s m₁ m₂ : ℕ} (k₁ k₂ : ℕ)
    (a₁ : Fin m₁ → Option (Fin s)) (a₂ : Fin m₂ → Option (Fin s)) : Type :=
  ({e : Fin m₁ // (a₁ e).isSome} × Fin (k₁ - 1)) ⊕
  ({e : Fin m₂ // (a₂ e).isSome} × Fin (k₂ - 1))

theorem card_mixedChildIdx {s m₁ m₂ : ℕ} (k₁ k₂ : ℕ)
    (a₁ : Fin m₁ → Option (Fin s)) (a₂ : Fin m₂ → Option (Fin s)) :
    Fintype.card (MixedChildIdx k₁ k₂ a₁ a₂) =
      (∑ i : Fin s, degVec a₁ i) * (k₁ - 1) + (∑ i : Fin s, degVec a₂ i) * (k₂ - 1) := by
  classical
  have h1 : Fintype.card {e : Fin m₁ // (a₁ e).isSome} = ∑ i : Fin s, degVec a₁ i := by
    rw [Fintype.card_subtype, ← sum_degVec_eq_card_isSome]
  have h2 : Fintype.card {e : Fin m₂ // (a₂ e).isSome} = ∑ i : Fin s, degVec a₂ i := by
    rw [Fintype.card_subtype, ← sum_degVec_eq_card_isSome]
  dsimp only [MixedChildIdx]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, h1, h2]

private lemma card_assign_none {s m : ℕ} (a : Fin m → Option (Fin s)) :
    Fintype.card {e : Fin m // a e = none} = m - ∑ i : Fin s, degVec a i := by
  classical
  have hD : Fintype.card {e : Fin m // (a e).isSome} = ∑ i : Fin s, degVec a i := by
    rw [Fintype.card_subtype, ← sum_degVec_eq_card_isSome]
  have hcompl : Fintype.card {e : Fin m // ¬ (a e).isSome} = m - ∑ i : Fin s, degVec a i := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hD]
  rw [← hcompl]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => by cases a e <;> simp)

private noncomputable def hitPair {s m k : ℕ} (hk : 1 ≤ k) (w : Fin s ↪ V)
    (a : Fin m → Option (Fin s)) (h : {h : Fin m → Fin k → V // MatchesAssign w a h})
    (e : {e : Fin m // (a e).isSome}) : Fin k × (Fin (k - 1) → OutsideVerts w) :=
  match hval : a e.1, e.2 with
  | some i, _ => cleanHitEquiv hk w i ⟨h.1 e.1, by have he := h.2 e.1; rwa [hval] at he⟩

private lemma hitPair_some {s m k : ℕ} (hk : 1 ≤ k) (w : Fin s ↪ V)
    (a : Fin m → Option (Fin s)) (h : {h : Fin m → Fin k → V // MatchesAssign w a h})
    {e : Fin m} {i : Fin s} (hval : a e = some i) (he : (a e).isSome) :
    hitPair hk w a h ⟨e, he⟩ =
      cleanHitEquiv hk w i ⟨h.1 e, by have hm := h.2 e; rwa [hval] at hm⟩ := by
  unfold hitPair
  generalize_proofs hp
  split
  rename_i j _ _ hj _
  have hij : j = i := Option.some.inj (hj.symm.trans hval)
  subst hij
  rfl

private noncomputable def buildEdge {s m k : ℕ} (hk : 1 ≤ k) (w : Fin s ↪ V)
    (a : Fin m → Option (Fin s))
    (eqM : {e : Fin m // a e = none} ≃ Fin (m - ∑ i : Fin s, degVec a i))
    (slot : {e : Fin m // (a e).isSome} → Fin k)
    (child : ({e : Fin m // (a e).isSome} × Fin (k - 1)) → OutsideVerts w)
    (miss : Fin (m - ∑ i : Fin s, degVec a i) → Fin k → OutsideVerts w)
    (e : Fin m) : Fin k → V :=
  match hval : a e with
  | none => ((missEquiv w).symm (miss (eqM ⟨e, hval⟩))).1
  | some i =>
    ((cleanHitEquiv hk w i).symm
      (slot ⟨e, by simp [hval]⟩, fun ℓ => child (⟨e, by simp [hval]⟩, ℓ))).1

private lemma buildEdge_none {s m k : ℕ} (hk : 1 ≤ k) (w : Fin s ↪ V)
    (a : Fin m → Option (Fin s))
    (eqM : {e : Fin m // a e = none} ≃ Fin (m - ∑ i : Fin s, degVec a i))
    (slot : {e : Fin m // (a e).isSome} → Fin k)
    (child : ({e : Fin m // (a e).isSome} × Fin (k - 1)) → OutsideVerts w)
    (miss : Fin (m - ∑ i : Fin s, degVec a i) → Fin k → OutsideVerts w)
    {e : Fin m} (hval : a e = none) :
    buildEdge hk w a eqM slot child miss e = ((missEquiv w).symm (miss (eqM ⟨e, hval⟩))).1 := by
  unfold buildEdge
  split
  · rfl
  · rename_i i hi; rw [hval] at hi; cases hi

private lemma buildEdge_some {s m k : ℕ} (hk : 1 ≤ k) (w : Fin s ↪ V)
    (a : Fin m → Option (Fin s))
    (eqM : {e : Fin m // a e = none} ≃ Fin (m - ∑ i : Fin s, degVec a i))
    (slot : {e : Fin m // (a e).isSome} → Fin k)
    (child : ({e : Fin m // (a e).isSome} × Fin (k - 1)) → OutsideVerts w)
    (miss : Fin (m - ∑ i : Fin s, degVec a i) → Fin k → OutsideVerts w)
    {e : Fin m} {i : Fin s} (hval : a e = some i) :
    buildEdge hk w a eqM slot child miss e =
      ((cleanHitEquiv hk w i).symm
        (slot ⟨e, by simp [hval]⟩, fun ℓ => child (⟨e, by simp [hval]⟩, ℓ))).1 := by
  unfold buildEdge
  split
  · rename_i hi; rw [hval] at hi; cases hi
  · rename_i j hj
    have hij : j = i := Option.some.inj (hj.symm.trans hval)
    subst hij
    rfl

private noncomputable def oneTypeFiberEquiv {s m k : ℕ} (hk : 1 ≤ k) (w : Fin s ↪ V)
    (a : Fin m → Option (Fin s)) :
    {h : Fin m → Fin k → V // MatchesAssign w a h} ≃
      (({e : Fin m // (a e).isSome} → Fin k) ×
       (({e : Fin m // (a e).isSome} × Fin (k - 1)) → OutsideVerts w) ×
       (Fin (m - ∑ i : Fin s, degVec a i) → Fin k → OutsideVerts w)) := by
  let eqM : {e : Fin m // a e = none} ≃ Fin (m - ∑ i : Fin s, degVec a i) :=
    Fintype.equivFinOfCardEq (card_assign_none a)
  exact
    { toFun := fun h =>
        (fun e => (hitPair hk w a h e).1,
         fun p => (hitPair hk w a h p.1).2 p.2,
         fun j =>
           let e := eqM.symm j
           missEquiv w ⟨h.1 e.1, by have he := h.2 e.1; rw [e.2] at he; exact he⟩)
      invFun := fun q =>
        ⟨buildEdge hk w a eqM q.1 q.2.1 q.2.2, fun e => by
          cases hval : a e with
          | none =>
            rw [buildEdge_none hk w a eqM q.1 q.2.1 q.2.2 hval]
            exact ((missEquiv w).symm (q.2.2 (eqM ⟨e, hval⟩))).2
          | some i =>
            rw [buildEdge_some hk w a eqM q.1 q.2.1 q.2.2 hval]
            exact ((cleanHitEquiv hk w i).symm
              (q.1 ⟨e, by simp [hval]⟩, fun ℓ => q.2.1 (⟨e, by simp [hval]⟩, ℓ))).2⟩
      left_inv := by
        rintro ⟨h, hh⟩
        apply Subtype.ext
        funext e
        dsimp only
        cases hval : a e with
        | none =>
          rw [buildEdge_none hk w a eqM _ _ _ hval]
          have hsym : eqM.symm (eqM ⟨e, hval⟩) = ⟨e, hval⟩ := eqM.symm_apply_apply _
          funext x
          dsimp only [missEquiv]
          rw [hsym]
          rfl
        | some i =>
          rw [buildEdge_some hk w a eqM _ _ _ hval]
          have hhp := hitPair_some hk w a ⟨h, hh⟩ hval (by simp [hval])
          have hpair :
              ((hitPair hk w a ⟨h, hh⟩ ⟨e, by simp [hval]⟩).1,
               fun ℓ => (hitPair hk w a ⟨h, hh⟩ ⟨e, by simp [hval]⟩).2 ℓ) =
              cleanHitEquiv hk w i ⟨h e, by have he := hh e; rwa [hval] at he⟩ := by
            rw [hhp]
          rw [hpair, Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨slot, child, miss⟩
        have hhit : ∀ (e : {e : Fin m // (a e).isSome}),
            hitPair hk w a
              ⟨buildEdge hk w a eqM slot child miss, fun e' => by
                cases hval : a e' with
                | none =>
                  rw [buildEdge_none hk w a eqM slot child miss hval]
                  exact ((missEquiv w).symm (miss (eqM ⟨e', hval⟩))).2
                | some i =>
                  rw [buildEdge_some hk w a eqM slot child miss hval]
                  exact ((cleanHitEquiv hk w i).symm
                    (slot ⟨e', by simp [hval]⟩, fun ℓ => child (⟨e', by simp [hval]⟩, ℓ))).2⟩ e =
              (slot e, fun ℓ => child (e, ℓ)) := by
          rintro ⟨e, he⟩
          cases hval : a e with
          | none => rw [hval] at he; simp at he
          | some i =>
            rw [hitPair_some hk w a _ hval he]
            generalize_proofs _ hp
            have hsub :
                (⟨buildEdge hk w a eqM slot child miss e, hp⟩ :
                  {f : Fin k → V // isCleanHitAt w i f}) =
                (cleanHitEquiv hk w i).symm (slot ⟨e, he⟩, fun ℓ => child (⟨e, he⟩, ℓ)) :=
              Subtype.ext (buildEdge_some hk w a eqM slot child miss hval)
            rw [hsub, Equiv.apply_symm_apply]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext e; exact congrArg Prod.fst (hhit e)
        · funext ⟨e, ℓ⟩; exact congrFun (congrArg Prod.snd (hhit e)) ℓ
        · funext j
          funext a'
          apply Subtype.ext
          change buildEdge hk w a eqM slot child miss (eqM.symm j).1 a' = (miss j a').1
          rw [buildEdge_none hk w a eqM slot child miss (eqM.symm j).2]
          have happ : eqM (eqM.symm j) = j := eqM.apply_symm_apply j
          rw [happ]; rfl }

/-- Exact fiber equivalence decomposing `{h : MixedHashMap V m₁ m₂ k₁ k₂ // MatchesAssign a₁ ∧ a₂}`
into hitting slot choices, `L` child vertices in `OutsideVerts w`, and a residual
`MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂`. -/
noncomputable def mixedFiberEquiv {s m₁ m₂ k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (w : Fin s ↪ V) (a₁ : Fin m₁ → Option (Fin s)) (a₂ : Fin m₂ → Option (Fin s)) :
    let D₁ := ∑ i : Fin s, degVec a₁ i
    let D₂ := ∑ i : Fin s, degVec a₂ i
    {h : MixedHashMap V m₁ m₂ k₁ k₂ // MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2} ≃
      (({e : Fin m₁ // (a₁ e).isSome} → Fin k₁) ×
       ({e : Fin m₂ // (a₂ e).isSome} → Fin k₂) ×
       (MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w) ×
       MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂) :=
  let eSplit :
      {h : MixedHashMap V m₁ m₂ k₁ k₂ // MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2} ≃
        {h₁ : Fin m₁ → Fin k₁ → V // MatchesAssign w a₁ h₁} ×
        {h₂ : Fin m₂ → Fin k₂ → V // MatchesAssign w a₂ h₂} :=
    { toFun := fun h => (⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let eRearr :
      (({e : Fin m₁ // (a₁ e).isSome} → Fin k₁) ×
        (({e : Fin m₁ // (a₁ e).isSome} × Fin (k₁ - 1)) → OutsideVerts w) ×
        (Fin (m₁ - ∑ i : Fin s, degVec a₁ i) → Fin k₁ → OutsideVerts w)) ×
      (({e : Fin m₂ // (a₂ e).isSome} → Fin k₂) ×
        (({e : Fin m₂ // (a₂ e).isSome} × Fin (k₂ - 1)) → OutsideVerts w) ×
        (Fin (m₂ - ∑ i : Fin s, degVec a₂ i) → Fin k₂ → OutsideVerts w)) ≃
      (({e : Fin m₁ // (a₁ e).isSome} → Fin k₁) ×
       ({e : Fin m₂ // (a₂ e).isSome} → Fin k₂) ×
       (MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w) ×
       MixedHashMap (OutsideVerts w)
         (m₁ - ∑ i : Fin s, degVec a₁ i) (m₂ - ∑ i : Fin s, degVec a₂ i) k₁ k₂) :=
    { toFun := fun p => (p.1.1, p.2.1, Sum.elim p.1.2.1 p.2.2.1, (p.1.2.2, p.2.2.2))
      invFun := fun q =>
        ((q.1, fun x => q.2.2.1 (Sum.inl x), q.2.2.2.1),
         (q.2.1, fun y => q.2.2.1 (Sum.inr y), q.2.2.2.2))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, c, ⟨_, _⟩⟩ => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        funext x; cases x <;> rfl }
  eSplit.trans
    ((Equiv.prodCongr (oneTypeFiberEquiv hk₁ w a₁) (oneTypeFiberEquiv hk₂ w a₂)).trans eRearr)

/-- Deterministic incidence characterization of the reconstructed `MixedHashMap` from
`mixedFiberEquiv.symm`:
1. Every hitting type-1 edge `e` (`a₁ e = some i`) has incidence `{w i} ∪ {child (inl (e, ℓ))}`.
2. Every hitting type-2 edge `e` (`a₂ e = some i`) has incidence `{w i} ∪ {child (inr (e, ℓ))}`.
3. There exists an edge embedding `ψ : Fin (m₁ - D₁) ⊕ Fin (m₂ - D₂) ↪ Fin m₁ ⊕ Fin m₂` whose image
   is the set of miss-edges and for which `mapVerts Subtype.val (mapEdges ψ h'.toMultiHypergraph)`
   is a subhypergraph of `h.toMultiHypergraph` with matching incidences. -/
theorem mixedFiberEquiv_symm_structure [Fintype V] [DecidableEq V] {s m₁ m₂ k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (w : Fin s ↪ V)
    (a₁ : Fin m₁ → Option (Fin s)) (a₂ : Fin m₂ → Option (Fin s))
    (slot₁ : {e : Fin m₁ // (a₁ e).isSome} → Fin k₁)
    (slot₂ : {e : Fin m₂ // (a₂ e).isSome} → Fin k₂)
    (child : MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w)
    (h' : MixedHashMap (OutsideVerts w) (m₁ - ∑ i : Fin s, degVec a₁ i)
      (m₂ - ∑ i : Fin s, degVec a₂ i) k₁ k₂) :
    let h := ((mixedFiberEquiv hk₁ hk₂ w a₁ a₂).symm (slot₁, slot₂, child, h')).1
    (∀ (e : Fin m₁) (i : Fin s) (he : a₁ e = some i) (v : V),
      v ∈ h.toMultiHypergraph.inc (Sum.inl e) ↔
        v = w i ∨ ∃ ℓ : Fin (k₁ - 1), (child (Sum.inl (⟨e, by simp [he]⟩, ℓ))).1 = v) ∧
    (∀ (e : Fin m₂) (i : Fin s) (he : a₂ e = some i) (v : V),
      v ∈ h.toMultiHypergraph.inc (Sum.inr e) ↔
        v = w i ∨ ∃ ℓ : Fin (k₂ - 1), (child (Sum.inr (⟨e, by simp [he]⟩, ℓ))).1 = v) ∧
    ∃ ψ : (Fin (m₁ - ∑ i : Fin s, degVec a₁ i) ⊕ Fin (m₂ - ∑ i : Fin s, degVec a₂ i)) ↪
        (Fin m₁ ⊕ Fin m₂),
      (mapVerts (Function.Embedding.subtype _) (mapEdges ψ h'.toMultiHypergraph)).IsSubhypergraph
        h.toMultiHypergraph ∧
      (∀ e : Fin m₁, Sum.inl e ∈ (mapEdges ψ h'.toMultiHypergraph).edges ↔ a₁ e = none) ∧
      (∀ e : Fin m₂, Sum.inr e ∈ (mapEdges ψ h'.toMultiHypergraph).edges ↔ a₂ e = none) := by
  intro h
  let D₁ := ∑ i : Fin s, degVec a₁ i
  let D₂ := ∑ i : Fin s, degVec a₂ i
  let eqM₁ : {e : Fin m₁ // a₁ e = none} ≃ Fin (m₁ - D₁) :=
    Fintype.equivFinOfCardEq (card_assign_none a₁)
  let eqM₂ : {e : Fin m₂ // a₂ e = none} ≃ Fin (m₂ - D₂) :=
    Fintype.equivFinOfCardEq (card_assign_none a₂)
  refine ⟨?_, ?_, ?_⟩
  · intro e i he v
    rw [h.mem_inc_inl_iff]
    have hfun : h.1 e = ((cleanHitEquiv hk₁ w i).symm
        (slot₁ ⟨e, by simp [he]⟩, fun ℓ => child (Sum.inl (⟨e, by simp [he]⟩, ℓ)))).1 :=
      buildEdge_some hk₁ w a₁ eqM₁ _ _ _ he
    rw [hfun]
    exact cleanHitEquiv_symm_mem_range_iff hk₁ w i _ _ v
  · intro e i he v
    rw [h.mem_inc_inr_iff]
    have hfun : h.2 e = ((cleanHitEquiv hk₂ w i).symm
        (slot₂ ⟨e, by simp [he]⟩, fun ℓ => child (Sum.inr (⟨e, by simp [he]⟩, ℓ)))).1 :=
      buildEdge_some hk₂ w a₂ eqM₂ _ _ _ he
    rw [hfun]
    exact cleanHitEquiv_symm_mem_range_iff hk₂ w i _ _ v
  · let ψ : (Fin (m₁ - D₁) ⊕ Fin (m₂ - D₂)) ↪ (Fin m₁ ⊕ Fin m₂) :=
      { toFun := Sum.map (fun j => (eqM₁.symm j).1) (fun j => (eqM₂.symm j).1)
        inj' := by
          intro x y hxy
          cases x <;> cases y
          · exact congrArg Sum.inl (eqM₁.symm.injective (Subtype.ext (Sum.inl.inj hxy)))
          · cases hxy
          · cases hxy
          · exact congrArg Sum.inr (eqM₂.symm.injective (Subtype.ext (Sum.inr.inj hxy))) }
    refine ⟨ψ, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro v _; rw [MixedHashMap.toMultiHypergraph_verts]; exact Finset.mem_univ v
      · intro e _; rw [MixedHashMap.toMultiHypergraph_edges]; exact Finset.mem_univ e
      · intro e he
        rw [mapVerts_edges, mapEdges_edges, Finset.mem_map] at he
        rcases he with ⟨e', _, rfl⟩
        rw [mapVerts_inc, mapEdges_inc_apply]
        cases e' with
        | inl j =>
          ext v
          change v ∈ (h'.toMultiHypergraph.inc (Sum.inl j)).map (Function.Embedding.subtype _) ↔
            v ∈ h.toMultiHypergraph.inc (Sum.inl (eqM₁.symm j).1)
          rw [Finset.mem_map, h.mem_inc_inl_iff]
          have hfun : h.1 (eqM₁.symm j).1 = fun a => (h'.1 j a).1 := by
            change buildEdge hk₁ w a₁ eqM₁ _ _ _ (eqM₁.symm j).1 = fun a => (h'.1 j a).1
            rw [buildEdge_none hk₁ w a₁ eqM₁ _ _ _ (eqM₁.symm j).2]
            have happ : eqM₁ (eqM₁.symm j) = j := eqM₁.apply_symm_apply j
            rw [happ]; rfl
          rw [hfun]
          constructor
          · rintro ⟨u, hu, rfl⟩
            rcases (h'.mem_inc_inl_iff j u).mp hu with ⟨a, ha⟩
            exact ⟨a, congrArg Subtype.val ha⟩
          · rintro ⟨a, rfl⟩
            exact ⟨h'.1 j a, (h'.mem_inc_inl_iff j _).mpr ⟨a, rfl⟩, rfl⟩
        | inr j =>
          ext v
          change v ∈ (h'.toMultiHypergraph.inc (Sum.inr j)).map (Function.Embedding.subtype _) ↔
            v ∈ h.toMultiHypergraph.inc (Sum.inr (eqM₂.symm j).1)
          rw [Finset.mem_map, h.mem_inc_inr_iff]
          have hfun : h.2 (eqM₂.symm j).1 = fun a => (h'.2 j a).1 := by
            change buildEdge hk₂ w a₂ eqM₂ _ _ _ (eqM₂.symm j).1 = fun a => (h'.2 j a).1
            rw [buildEdge_none hk₂ w a₂ eqM₂ _ _ _ (eqM₂.symm j).2]
            have happ : eqM₂ (eqM₂.symm j) = j := eqM₂.apply_symm_apply j
            rw [happ]; rfl
          rw [hfun]
          constructor
          · rintro ⟨u, hu, rfl⟩
            rcases (h'.mem_inc_inr_iff j u).mp hu with ⟨a, ha⟩
            exact ⟨a, congrArg Subtype.val ha⟩
          · rintro ⟨a, rfl⟩
            exact ⟨h'.2 j a, (h'.mem_inc_inr_iff j _).mpr ⟨a, rfl⟩, rfl⟩
    · intro e
      rw [mapEdges_edges, Finset.mem_map]
      constructor
      · rintro ⟨e', _, he'⟩
        cases e' with
        | inl j =>
          have hEq : (eqM₁.symm j).1 = e := Sum.inl.inj he'
          rw [← hEq]; exact (eqM₁.symm j).2
        | inr j => cases he'
      · intro he
        refine ⟨Sum.inl (eqM₁ ⟨e, he⟩), ?_, ?_⟩
        · rw [MixedHashMap.toMultiHypergraph_edges]; exact Finset.mem_univ _
        · change Sum.inl (eqM₁.symm (eqM₁ ⟨e, he⟩)).1 = Sum.inl e
          rw [eqM₁.symm_apply_apply]
    · intro e
      rw [mapEdges_edges, Finset.mem_map]
      constructor
      · rintro ⟨e', _, he'⟩
        cases e' with
        | inl j => cases he'
        | inr j =>
          have hEq : (eqM₂.symm j).1 = e := Sum.inr.inj he'
          rw [← hEq]; exact (eqM₂.symm j).2
      · intro he
        refine ⟨Sum.inr (eqM₂ ⟨e, he⟩), ?_, ?_⟩
        · rw [MixedHashMap.toMultiHypergraph_edges]; exact Finset.mem_univ _
        · change Sum.inr (eqM₂.symm (eqM₂ ⟨e, he⟩)).1 = Sum.inr e
          rw [eqM₂.symm_apply_apply]

end CleanHitDecomposition

end Papers.arxiv_2302_05245
