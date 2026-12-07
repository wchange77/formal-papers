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

/-!
# Population Protocols: Boolean Closure and Modulo Predicates (Theorem 1, Part 1)

This module proves reindexing, Boolean closure (`compl`, `inter`, `union`), and linear modulo
predicate computability (`∑ a, α a * x a ≡ r (mod m)`) for population protocols, forming the first
part of the reverse direction (`⇐`) of Theorem 1 (`main.tex:574–577`).
-/

public section

namespace Papers.arxiv_2106_11505


variable {Α : Type*} [Fintype Α] [DecidableEq Α]

/-- Reindex a population protocol along an equivalence `e : Q ≃ Q'`. -/
def PopulationProtocol.reindex {Q Q' : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (P : PopulationProtocol Α Q) (e : Q ≃ Q') :
    PopulationProtocol Α Q' where
  input a := e (P.input a)
  output q' := P.output (e.symm q')
  delta p₁ p₂ q₁ q₂ := P.delta (e.symm p₁) (e.symm p₂) (e.symm q₁) (e.symm q₂)

/-- Reindexing preserves `Computes`, allowing any finite state type `Q` to witness
`ComputableByPopulationProtocol S`. -/
theorem computableByPopulationProtocol_of_fintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : PopulationProtocol Α Q) {S : Set (Α → ℕ)} (h : P.Computes S) :
    ComputableByPopulationProtocol S := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin Q
  refine ⟨Fintype.card Q, P.reindex e, ?_⟩
  let push : (Q → ℕ) → (Fin (Fintype.card Q) → ℕ) := fun c i ↦ c (e.symm i)
  let pull : (Fin (Fintype.card Q) → ℕ) → (Q → ℕ) := fun c q ↦ c (e q)
  have hpush_pull : ∀ c, push (pull c) = c := fun c ↦ by funext i; simp [push, pull]
  have hpull_push : ∀ c, pull (push c) = c := fun c ↦ by funext q; simp [push, pull]
  have hinit : ∀ x, (P.reindex e).initConfig x = push (P.initConfig x) := fun x ↦
    funext fun i ↦ P.initConfig_comp_equiv (P.reindex e) e (fun _ ↦ rfl) x i
  have hstep_fwd : ∀ c c', P.Step c c' → (P.reindex e).Step (push c) (push c') := by
    rintro c c' ⟨p₁, p₂, q₁, q₂, hd, hle, heq⟩
    refine ⟨e p₁, e p₂, e q₁, e q₂, by simpa [PopulationProtocol.reindex] using hd, ?_, ?_⟩
    · intro i
      have hi := hle (e.symm i)
      simp only [Pi.add_apply, Pi.single_apply, push] at hi ⊢
      have h1 : (i = e p₁) ↔ (e.symm i = p₁) := by rw [Equiv.symm_apply_eq]
      have h2 : (i = e p₂) ↔ (e.symm i = p₂) := by rw [Equiv.symm_apply_eq]
      simpa [h1, h2] using hi
    · funext i
      have hi := congrFun heq (e.symm i)
      simp only [Pi.add_apply, Pi.single_apply, push] at hi ⊢
      have h1 : (i = e p₁) ↔ (e.symm i = p₁) := by rw [Equiv.symm_apply_eq]
      have h2 : (i = e p₂) ↔ (e.symm i = p₂) := by rw [Equiv.symm_apply_eq]
      have h3 : (i = e q₁) ↔ (e.symm i = q₁) := by rw [Equiv.symm_apply_eq]
      have h4 : (i = e q₂) ↔ (e.symm i = q₂) := by rw [Equiv.symm_apply_eq]
      simpa [h1, h2, h3, h4] using hi
  have hstep_bwd : ∀ c c', (P.reindex e).Step c c' → P.Step (pull c) (pull c') := by
    rintro c c' ⟨p₁, p₂, q₁, q₂, hd, hle, heq⟩
    refine ⟨e.symm p₁, e.symm p₂, e.symm q₁, e.symm q₂, hd, ?_, ?_⟩
    · intro q
      have hq := hle (e q)
      simp only [Pi.add_apply, Pi.single_apply, pull] at hq ⊢
      have h1 : (q = e.symm p₁) ↔ (e q = p₁) := by rw [Equiv.eq_symm_apply]
      have h2 : (q = e.symm p₂) ↔ (e q = p₂) := by rw [Equiv.eq_symm_apply]
      simpa [h1, h2] using hq
    · funext q
      have hq := congrFun heq (e q)
      simp only [Pi.add_apply, Pi.single_apply, pull] at hq ⊢
      have h1 : (q = e.symm p₁) ↔ (e q = p₁) := by rw [Equiv.eq_symm_apply]
      have h2 : (q = e.symm p₂) ↔ (e q = p₂) := by rw [Equiv.eq_symm_apply]
      have h3 : (q = e.symm q₁) ↔ (e q = q₁) := by rw [Equiv.eq_symm_apply]
      have h4 : (q = e.symm q₂) ↔ (e q = q₂) := by rw [Equiv.eq_symm_apply]
      simpa [h1, h2, h3, h4] using hq
  have hreach_fwd : ∀ c c', P.Reach c c' → (P.reindex e).Reach (push c) (push c') := by
    intro c c' hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hstep_fwd _ _ hs)
  have hreach_bwd : ∀ c c', (P.reindex e).Reach c c' → P.Reach (pull c) (pull c') := by
    intro c c' hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hstep_bwd _ _ hs)
  have htransfer : ∀ (x : Α → ℕ) (b : Bool),
      P.StablyComputesFrom (P.initConfig x) b →
      (P.reindex e).StablyComputesFrom ((P.reindex e).initConfig x) b := by
    intro x b hst c hrc
    rw [hinit] at hrc
    have hpull_rc : P.Reach (P.initConfig x) (pull c) := by
      simpa [hpull_push] using hreach_bwd _ _ hrc
    obtain ⟨c', hcc', hc'_stab⟩ := hst (pull c) hpull_rc
    refine ⟨push c', by simpa [hpush_pull] using hreach_fwd _ _ hcc', fun d hrd i hi ↦ ?_⟩
    have hrd' : P.Reach c' (pull d) := by simpa [hpull_push] using hreach_bwd _ _ hrd
    exact hc'_stab (pull d) hrd' (e.symm i) (by simpa [pull] using hi)
  intro x hx
  exact ⟨fun hxS ↦ htransfer x true ((h x hx).1 hxS),
         fun hxS ↦ htransfer x false ((h x hx).2 hxS)⟩

/-! ### Boolean closure of population-protocol-computable predicates -/

/-- Constant predicate protocol computing `univ` (if `b = true`) or `∅` (if `b = false`). -/
theorem computableByPopulationProtocol_const (b : Bool) :
    ComputableByPopulationProtocol (if b then (Set.univ : Set (Α → ℕ)) else ∅) := by
  let P : PopulationProtocol Α Unit :=
    { input := fun _ ↦ ()
      output := fun _ ↦ b
      delta := fun _ _ _ _ ↦ False }
  apply computableByPopulationProtocol_of_fintype P
  intro x _
  have hstab : P.StablyComputesFrom (P.initConfig x) b :=
    fun c _ ↦ ⟨c, Relation.ReflTransGen.refl, fun _ _ _ _ ↦ rfl⟩
  cases b
  · exact ⟨fun h ↦ absurd h id, fun _ ↦ hstab⟩
  · exact ⟨fun _ ↦ hstab, fun h ↦ absurd (Set.mem_univ x) h⟩

/-- The full set `Set.univ` is computable by a population protocol. -/
theorem computableByPopulationProtocol_univ :
    ComputableByPopulationProtocol (Set.univ : Set (Α → ℕ)) := by
  simpa using computableByPopulationProtocol_const (Α := Α) true

/-- The empty set `∅` is computable by a population protocol. -/
theorem computableByPopulationProtocol_empty :
    ComputableByPopulationProtocol (∅ : Set (Α → ℕ)) := by
  simpa using computableByPopulationProtocol_const (Α := Α) false

/-- Complement closure: flipping the output map computes `Sᶜ`. -/
theorem computableByPopulationProtocol_compl {S : Set (Α → ℕ)}
    (hS : ComputableByPopulationProtocol S) :
    ComputableByPopulationProtocol Sᶜ := by
  rcases hS with ⟨n, P, hP⟩
  let P' : PopulationProtocol Α (Fin n) :=
    { input := P.input
      output := fun q ↦ !P.output q
      delta := P.delta }
  refine ⟨n, P', fun x hx ↦ ?_⟩
  have hstep_eq : P'.Step = P.Step := rfl
  have hreach_eq : P'.Reach = P.Reach := rfl
  have hinit_eq : P'.initConfig x = P.initConfig x := rfl
  constructor
  · intro hxS c hrc
    obtain ⟨c', hcc', hstab⟩ := (hP x hx).2 hxS c hrc
    refine ⟨c', hcc', fun d hrd q hq ↦ ?_⟩
    simp [P', hstab d hrd q hq]
  · intro hxS c hrc
    rw [Set.mem_compl_iff, not_not] at hxS
    obtain ⟨c', hcc', hstab⟩ := (hP x hx).1 hxS c hrc
    refine ⟨c', hcc', fun d hrd q hq ↦ ?_⟩
    simp [P', hstab d hrd q hq]

/-- Helper: pick two indices (possibly equal) from a multiset whose sum is at least 2. -/
private theorem exists_pair_of_two_le_sum {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → ℕ} (h : 2 ≤ ∑ a : α, f a) :
    ∃ a b : α, Pi.single a 1 + Pi.single b 1 ≤ f := by
  by_cases h2 : ∃ a : α, 2 ≤ f a
  · obtain ⟨a, ha⟩ := h2
    refine ⟨a, a, fun x ↦ ?_⟩
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · simp [Pi.single_eq_of_ne hxa]
  · push Not at h2
    -- Every `f a ≤ 1`, so there must be at least two distinct `a ≠ b` with `f a = 1` and `f b = 1`.
    have hpos : ∃ a : α, 1 ≤ f a := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ a : α, f a = 0 := Finset.sum_eq_zero fun a _ ↦ Nat.lt_one_iff.mp (hnone a)
      omega
    obtain ⟨a, ha⟩ := hpos
    have ha1 : f a = 1 := by have := h2 a; omega
    have hrest : 1 ≤ ∑ x ∈ Finset.univ.erase a, f x := by
      have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
      omega
    have hpos2 : ∃ b ∈ Finset.univ.erase a, 1 ≤ f b := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ x ∈ Finset.univ.erase a, f x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ Nat.lt_one_iff.mp (hnone x hx)
      omega
    obtain ⟨b, hb_mem, hb⟩ := hpos2
    have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
    refine ⟨a, b, fun x ↦ ?_⟩
    by_cases hxa : x = a
    · subst hxa; simp [Pi.single_eq_of_ne hba.symm, ha]
    · by_cases hxb : x = b
      · subst hxb; simp [Pi.single_eq_of_ne hba, hb]
      · simp [Pi.single_eq_of_ne hxa, Pi.single_eq_of_ne hxb]

/-- Intersection closure via the asynchronous interleaving product protocol. -/
theorem computableByPopulationProtocol_inter {S₁ S₂ : Set (Α → ℕ)}
    (h₁ : ComputableByPopulationProtocol S₁) (h₂ : ComputableByPopulationProtocol S₂) :
    ComputableByPopulationProtocol (S₁ ∩ S₂) := by
  rcases h₁ with ⟨n₁, P₁, hP₁⟩
  rcases h₂ with ⟨n₂, P₂, hP₂⟩
  let Q := Fin n₁ × Fin n₂
  let P : PopulationProtocol Α Q :=
    { input := fun a ↦ (P₁.input a, P₂.input a)
      output := fun q ↦ P₁.output q.1 && P₂.output q.2
      delta := fun p q p' q' ↦
        (P₁.delta p.1 q.1 p'.1 q'.1 ∧ p'.2 = p.2 ∧ q'.2 = q.2) ∨
        (P₂.delta p.2 q.2 p'.2 q'.2 ∧ p'.1 = p.1 ∧ q'.1 = q.1) }
  apply computableByPopulationProtocol_of_fintype P
  let proj₁ : (Q → ℕ) → (Fin n₁ → ℕ) := fun c q₁ ↦ ∑ q₂ : Fin n₂, c (q₁, q₂)
  let proj₂ : (Q → ℕ) → (Fin n₂ → ℕ) := fun c q₂ ↦ ∑ q₁ : Fin n₁, c (q₁, q₂)
  have hproj₁_init : ∀ x, proj₁ (P.initConfig x) = P₁.initConfig x := by
    intro x; funext q₁
    rw [← P.sum_initConfig_fiber Prod.fst P₁ (fun _ ↦ rfl) x q₁]
    simp only [proj₁, Finset.sum_filter, Q]
    symm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q₁]
    · simp
    · intro r₁ _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
    · intro h; exact absurd (Finset.mem_univ q₁) h
  have hproj₂_init : ∀ x, proj₂ (P.initConfig x) = P₂.initConfig x := by
    intro x; funext q₂
    rw [← P.sum_initConfig_fiber Prod.snd P₂ (fun _ ↦ rfl) x q₂]
    simp only [proj₂, Finset.sum_filter, Q]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_eq_single q₂]
    · simp
    · intro r₂ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ q₂) h
  have hproj_single₁ : ∀ (p : Q) (q₁ : Fin n₁),
      proj₁ (Pi.single p 1) q₁ = Pi.single (M := fun _ ↦ ℕ) p.1 1 q₁ := by
    intro ⟨a, b⟩ q₁
    simp only [proj₁]
    by_cases h : q₁ = a
    · subst h
      rw [Pi.single_eq_same, Finset.sum_eq_single b]
      · simp
      · intro x _ hxb
        exact Pi.single_eq_of_ne (fun heq ↦ hxb (congrArg Prod.snd heq)) 1
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · rw [Pi.single_eq_of_ne h]
      exact Finset.sum_eq_zero fun x _ ↦
        Pi.single_eq_of_ne (fun heq ↦ h (congrArg Prod.fst heq)) 1
  have hproj_single₂ : ∀ (p : Q) (q₂ : Fin n₂),
      proj₂ (Pi.single p 1) q₂ = Pi.single (M := fun _ ↦ ℕ) p.2 1 q₂ := by
    intro ⟨a, b⟩ q₂
    simp only [proj₂]
    by_cases h : q₂ = b
    · subst h
      rw [Pi.single_eq_same, Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        exact Pi.single_eq_of_ne (fun heq ↦ hxa (congrArg Prod.fst heq)) 1
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · rw [Pi.single_eq_of_ne h]
      exact Finset.sum_eq_zero fun x _ ↦
        Pi.single_eq_of_ne (fun heq ↦ h (congrArg Prod.snd heq)) 1
  have hproj₁_add : ∀ c d, proj₁ (c + d) = proj₁ c + proj₁ d := fun c d ↦ by
    funext q₁; simp [proj₁, Finset.sum_add_distrib]
  have hproj₂_add : ∀ c d, proj₂ (c + d) = proj₂ c + proj₂ d := fun c d ↦ by
    funext q₂; simp [proj₂, Finset.sum_add_distrib]
  have hstep_proj : ∀ c c', P.Step c c' →
      (P₁.Step (proj₁ c) (proj₁ c') ∧ proj₂ c' = proj₂ c) ∨
      (P₂.Step (proj₂ c) (proj₂ c') ∧ proj₁ c' = proj₁ c) := by
    rintro c c' ⟨p, q, p', q', hdelta, hle, heq⟩
    have h1 := congrArg proj₁ heq
    have h2 := congrArg proj₂ heq
    simp only [hproj₁_add, hproj₂_add] at h1 h2
    have h1s : proj₁ (Pi.single p 1) = Pi.single p.1 1 := funext (hproj_single₁ p)
    have h1q : proj₁ (Pi.single q 1) = Pi.single q.1 1 := funext (hproj_single₁ q)
    have h1p' : proj₁ (Pi.single p' 1) = Pi.single p'.1 1 := funext (hproj_single₁ p')
    have h1q' : proj₁ (Pi.single q' 1) = Pi.single q'.1 1 := funext (hproj_single₁ q')
    have h2s : proj₂ (Pi.single p 1) = Pi.single p.2 1 := funext (hproj_single₂ p)
    have h2q : proj₂ (Pi.single q 1) = Pi.single q.2 1 := funext (hproj_single₂ q)
    have h2p' : proj₂ (Pi.single p' 1) = Pi.single p'.2 1 := funext (hproj_single₂ p')
    have h2q' : proj₂ (Pi.single q' 1) = Pi.single q'.2 1 := funext (hproj_single₂ q')
    rw [h1s, h1q, h1p', h1q'] at h1
    rw [h2s, h2q, h2p', h2q'] at h2
    rcases hdelta with ⟨hd1, hp2, hq2⟩ | ⟨hd2, hp1, hq1⟩
    · left
      refine ⟨⟨p.1, q.1, p'.1, q'.1, hd1, ?_, h1⟩, ?_⟩
      · intro r
        have hsum : proj₁ (Pi.single p 1 + Pi.single q 1) r ≤ proj₁ c r :=
          Finset.sum_le_sum fun x _ ↦ hle (r, x)
        rw [hproj₁_add, h1s, h1q] at hsum
        exact hsum
      · rw [hp2, hq2] at h2
        funext r
        have hr := congrFun h2 r
        simp only [Pi.add_apply] at hr
        omega
    · right
      refine ⟨⟨p.2, q.2, p'.2, q'.2, hd2, ?_, h2⟩, ?_⟩
      · intro r
        have hsum : proj₂ (Pi.single p 1 + Pi.single q 1) r ≤ proj₂ c r :=
          Finset.sum_le_sum fun x _ ↦ hle (x, r)
        rw [hproj₂_add, h2s, h2q] at hsum
        exact hsum
      · rw [hp1, hq1] at h1
        funext r
        have hr := congrFun h1 r
        simp only [Pi.add_apply] at hr
        omega
  have hreach_proj : ∀ c c', P.Reach c c' →
      P₁.Reach (proj₁ c) (proj₁ c') ∧ P₂.Reach (proj₂ c) (proj₂ c') := by
    intro c c' hr
    induction hr with
    | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | tail _ hs ih =>
      rcases hstep_proj _ _ hs with ⟨hs1, heq2⟩ | ⟨hs2, heq1⟩
      · exact ⟨Relation.ReflTransGen.tail ih.1 hs1, heq2 ▸ ih.2⟩
      · exact ⟨heq1 ▸ ih.1, Relation.ReflTransGen.tail ih.2 hs2⟩
  have hstep_lift₁ : ∀ c c₁', P₁.Step (proj₁ c) c₁' →
      ∃ c', P.Step c c' ∧ proj₁ c' = c₁' ∧ proj₂ c' = proj₂ c := by
    rintro c c₁' ⟨p₁, q₁, p₁', q₁', hd1, hle1, heq1⟩
    have hpair : ∃ p₂ q₂ : Fin n₂, Pi.single (p₁, p₂) 1 + Pi.single (q₁, q₂) 1 ≤ c := by
      by_cases hpq : p₁ = q₁
      · subst hpq
        have h2 : 2 ≤ ∑ x : Fin n₂, c (p₁, x) := by
          have := hle1 p₁; simp [proj₁] at this; omega
        obtain ⟨a, b, hab⟩ := exists_pair_of_two_le_sum h2
        refine ⟨a, b, fun ⟨r, s⟩ ↦ ?_⟩
        by_cases hr : r = p₁
        · subst hr
          have hs := hab s
          simp only [Pi.add_apply, Pi.single_apply, Prod.mk.injEq, true_and] at hs ⊢
          exact hs
        · simp [hr]
      · have h1p : 1 ≤ ∑ x : Fin n₂, c (p₁, x) := by
          have := hle1 p₁
          simp only [proj₁, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hpq, add_zero] at this
          exact this
        have h1q : 1 ≤ ∑ x : Fin n₂, c (q₁, x) := by
          have := hle1 q₁
          simp only [proj₁, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (Ne.symm hpq), zero_add] at this
          exact this
        have hexp : ∃ p₂, 1 ≤ c (p₁, p₂) := by
          by_contra hn; push Not at hn
          have : ∑ x : Fin n₂, c (p₁, x) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ Nat.lt_one_iff.mp (hn x)
          omega
        have hexq : ∃ q₂, 1 ≤ c (q₁, q₂) := by
          by_contra hn; push Not at hn
          have : ∑ x : Fin n₂, c (q₁, x) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ Nat.lt_one_iff.mp (hn x)
          omega
        obtain ⟨p₂, hp₂⟩ := hexp
        obtain ⟨q₂, hq₂⟩ := hexq
        refine ⟨p₂, q₂, fun ⟨r, s⟩ ↦ ?_⟩
        by_cases hrp : (r, s) = (p₁, p₂)
        · have hrq : (r, s) ≠ (q₁, q₂) := by rw [hrp]; intro h; exact hpq (congrArg Prod.fst h)
          rw [hrp]; simp [Pi.single_eq_of_ne (hrp ▸ hrq), hp₂]
        · by_cases hrq : (r, s) = (q₁, q₂)
          · rw [hrq]; simp [Pi.single_eq_of_ne (hrq ▸ hrp), hq₂]
          · simp [Pi.single_eq_of_ne hrp, Pi.single_eq_of_ne hrq]
    obtain ⟨p₂, q₂, hle⟩ := hpair
    let c' : Q → ℕ := fun x ↦
      c x + (Pi.single (M := fun _ ↦ ℕ) (p₁', p₂) 1 x + Pi.single (M := fun _ ↦ ℕ) (q₁', q₂) 1 x) -
        (Pi.single (M := fun _ ↦ ℕ) (p₁, p₂) 1 x + Pi.single (M := fun _ ↦ ℕ) (q₁, q₂) 1 x)
    have hc'_eq : c' + (Pi.single (p₁, p₂) 1 + Pi.single (q₁, q₂) 1) =
        c + (Pi.single (p₁', p₂) 1 + Pi.single (q₁', q₂) 1) := by
      funext x
      have hx := hle x
      simp only [c', Pi.add_apply] at hx ⊢
      omega
    have hstep : P.Step c c' :=
      ⟨(p₁, p₂), (q₁, q₂), (p₁', p₂), (q₁', q₂), Or.inl ⟨hd1, rfl, rfl⟩, hle, hc'_eq⟩
    refine ⟨c', hstep, ?_, ?_⟩
    · have h1 := congrArg proj₁ hc'_eq
      simp only [hproj₁_add] at h1
      have hs1 : proj₁ (Pi.single (p₁, p₂) 1) = Pi.single p₁ 1 := funext (hproj_single₁ _)
      have hs2 : proj₁ (Pi.single (q₁, q₂) 1) = Pi.single q₁ 1 := funext (hproj_single₁ _)
      have hs3 : proj₁ (Pi.single (p₁', p₂) 1) = Pi.single p₁' 1 := funext (hproj_single₁ _)
      have hs4 : proj₁ (Pi.single (q₁', q₂) 1) = Pi.single q₁' 1 := funext (hproj_single₁ _)
      rw [hs1, hs2, hs3, hs4] at h1
      funext r
      have hr1 := congrFun h1 r
      have hr2 := congrFun heq1 r
      simp only [Pi.add_apply] at hr1 hr2
      omega
    · have h2 := congrArg proj₂ hc'_eq
      simp only [hproj₂_add] at h2
      have hs1 : proj₂ (Pi.single (p₁, p₂) 1) = Pi.single p₂ 1 := funext (hproj_single₂ _)
      have hs2 : proj₂ (Pi.single (q₁, q₂) 1) = Pi.single q₂ 1 := funext (hproj_single₂ _)
      have hs3 : proj₂ (Pi.single (p₁', p₂) 1) = Pi.single p₂ 1 := funext (hproj_single₂ _)
      have hs4 : proj₂ (Pi.single (q₁', q₂) 1) = Pi.single q₂ 1 := funext (hproj_single₂ _)
      rw [hs1, hs2, hs3, hs4] at h2
      funext r
      have hr := congrFun h2 r
      simp only [Pi.add_apply] at hr
      omega
  have hstep_lift₂ : ∀ c c₂', P₂.Step (proj₂ c) c₂' →
      ∃ c', P.Step c c' ∧ proj₂ c' = c₂' ∧ proj₁ c' = proj₁ c := by
    rintro c c₂' ⟨p₂, q₂, p₂', q₂', hd2, hle2, heq2⟩
    have hpair : ∃ p₁ q₁ : Fin n₁, Pi.single (p₁, p₂) 1 + Pi.single (q₁, q₂) 1 ≤ c := by
      by_cases hpq : p₂ = q₂
      · subst hpq
        have h2 : 2 ≤ ∑ x : Fin n₁, c (x, p₂) := by
          have := hle2 p₂; simp [proj₂] at this; omega
        obtain ⟨a, b, hab⟩ := exists_pair_of_two_le_sum h2
        refine ⟨a, b, fun ⟨r, s⟩ ↦ ?_⟩
        by_cases hs : s = p₂
        · subst hs
          have hr := hab r
          simp only [Pi.add_apply, Pi.single_apply, Prod.mk.injEq, and_true] at hr ⊢
          exact hr
        · simp [hs]
      · have h1p : 1 ≤ ∑ x : Fin n₁, c (x, p₂) := by
          have := hle2 p₂
          simp only [proj₂, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hpq, add_zero] at this
          exact this
        have h1q : 1 ≤ ∑ x : Fin n₁, c (x, q₂) := by
          have := hle2 q₂
          simp only [proj₂, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (Ne.symm hpq), zero_add] at this
          exact this
        have hexp : ∃ p₁, 1 ≤ c (p₁, p₂) := by
          by_contra hn; push Not at hn
          have : ∑ x : Fin n₁, c (x, p₂) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ Nat.lt_one_iff.mp (hn x)
          omega
        have hexq : ∃ q₁, 1 ≤ c (q₁, q₂) := by
          by_contra hn; push Not at hn
          have : ∑ x : Fin n₁, c (x, q₂) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ Nat.lt_one_iff.mp (hn x)
          omega
        obtain ⟨p₁, hp₁⟩ := hexp
        obtain ⟨q₁, hq₁⟩ := hexq
        refine ⟨p₁, q₁, fun ⟨r, s⟩ ↦ ?_⟩
        by_cases hrp : (r, s) = (p₁, p₂)
        · have hrq : (r, s) ≠ (q₁, q₂) := by rw [hrp]; intro h; exact hpq (congrArg Prod.snd h)
          rw [hrp]; simp [Pi.single_eq_of_ne (hrp ▸ hrq), hp₁]
        · by_cases hrq : (r, s) = (q₁, q₂)
          · rw [hrq]; simp [Pi.single_eq_of_ne (hrq ▸ hrp), hq₁]
          · simp [Pi.single_eq_of_ne hrp, Pi.single_eq_of_ne hrq]
    obtain ⟨p₁, q₁, hle⟩ := hpair
    let c' : Q → ℕ := fun x ↦
      c x + (Pi.single (M := fun _ ↦ ℕ) (p₁, p₂') 1 x + Pi.single (M := fun _ ↦ ℕ) (q₁, q₂') 1 x) -
        (Pi.single (M := fun _ ↦ ℕ) (p₁, p₂) 1 x + Pi.single (M := fun _ ↦ ℕ) (q₁, q₂) 1 x)
    have hc'_eq : c' + (Pi.single (p₁, p₂) 1 + Pi.single (q₁, q₂) 1) =
        c + (Pi.single (p₁, p₂') 1 + Pi.single (q₁, q₂') 1) := by
      funext x
      have hx := hle x
      simp only [c', Pi.add_apply] at hx ⊢
      omega
    have hstep : P.Step c c' :=
      ⟨(p₁, p₂), (q₁, q₂), (p₁, p₂'), (q₁, q₂'), Or.inr ⟨hd2, rfl, rfl⟩, hle, hc'_eq⟩
    refine ⟨c', hstep, ?_, ?_⟩
    · have h2 := congrArg proj₂ hc'_eq
      simp only [hproj₂_add] at h2
      have hs1 : proj₂ (Pi.single (p₁, p₂) 1) = Pi.single p₂ 1 := funext (hproj_single₂ _)
      have hs2 : proj₂ (Pi.single (q₁, q₂) 1) = Pi.single q₂ 1 := funext (hproj_single₂ _)
      have hs3 : proj₂ (Pi.single (p₁, p₂') 1) = Pi.single p₂' 1 := funext (hproj_single₂ _)
      have hs4 : proj₂ (Pi.single (q₁, q₂') 1) = Pi.single q₂' 1 := funext (hproj_single₂ _)
      rw [hs1, hs2, hs3, hs4] at h2
      funext r
      have hr1 := congrFun h2 r
      have hr2 := congrFun heq2 r
      simp only [Pi.add_apply] at hr1 hr2
      omega
    · have h1 := congrArg proj₁ hc'_eq
      simp only [hproj₁_add] at h1
      have hs1 : proj₁ (Pi.single (p₁, p₂) 1) = Pi.single p₁ 1 := funext (hproj_single₁ _)
      have hs2 : proj₁ (Pi.single (q₁, q₂) 1) = Pi.single q₁ 1 := funext (hproj_single₁ _)
      have hs3 : proj₁ (Pi.single (p₁, p₂') 1) = Pi.single p₁ 1 := funext (hproj_single₁ _)
      have hs4 : proj₁ (Pi.single (q₁, q₂') 1) = Pi.single q₁ 1 := funext (hproj_single₁ _)
      rw [hs1, hs2, hs3, hs4] at h1
      funext r
      have hr := congrFun h1 r
      simp only [Pi.add_apply] at hr
      omega
  have hreach_lift₁ : ∀ c c₁', P₁.Reach (proj₁ c) c₁' →
      ∃ c', P.Reach c c' ∧ proj₁ c' = c₁' ∧ proj₂ c' = proj₂ c := by
    intro c c₁' hr
    generalize h0 : proj₁ c = u at hr
    induction hr generalizing c with
    | refl => exact ⟨c, Relation.ReflTransGen.refl, h0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨cm, hrcm, hp1m, hp2m⟩ := ih c h0
      obtain ⟨c', hsc', hp1', hp2'⟩ := hstep_lift₁ cm _ (hp1m.symm ▸ hs)
      exact ⟨c', Relation.ReflTransGen.tail hrcm hsc', hp1', hp2'.trans hp2m⟩
  have hreach_lift₂ : ∀ c c₂', P₂.Reach (proj₂ c) c₂' →
      ∃ c', P.Reach c c' ∧ proj₂ c' = c₂' ∧ proj₁ c' = proj₁ c := by
    intro c c₂' hr
    generalize h0 : proj₂ c = u at hr
    induction hr generalizing c with
    | refl => exact ⟨c, Relation.ReflTransGen.refl, h0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨cm, hrcm, hp2m, hp1m⟩ := ih c h0
      obtain ⟨c', hsc', hp2', hp1'⟩ := hstep_lift₂ cm _ (hp2m.symm ▸ hs)
      exact ⟨c', Relation.ReflTransGen.tail hrcm hsc', hp2', hp1'.trans hp1m⟩
  have hcombine : ∀ (x : Α → ℕ) (b₁ b₂ : Bool),
      P₁.StablyComputesFrom (P₁.initConfig x) b₁ →
      P₂.StablyComputesFrom (P₂.initConfig x) b₂ →
      P.StablyComputesFrom (P.initConfig x) (b₁ && b₂) := by
    intro x b₁ b₂ hst1 hst2 c hrc
    obtain ⟨hr1, hr2⟩ := hreach_proj _ _ hrc
    rw [hproj₁_init] at hr1
    rw [hproj₂_init] at hr2
    obtain ⟨c₁', hrc₁', hstab₁⟩ := hst1 (proj₁ c) hr1
    obtain ⟨cm, hrcm, hp1m, hp2m⟩ := hreach_lift₁ c c₁' hrc₁'
    obtain ⟨c₂', hrc₂', hstab₂⟩ := hst2 (proj₂ cm) (hp2m ▸ hr2)
    obtain ⟨c', hrc', hp2', hp1'⟩ := hreach_lift₂ cm c₂' hrc₂'
    refine ⟨c', Relation.ReflTransGen.trans hrcm hrc', fun d hrd ⟨q₁, q₂⟩ hpos ↦ ?_⟩
    obtain ⟨hd1, hd2⟩ := hreach_proj c' d hrd
    have hq1_pos : 0 < proj₁ d q₁ :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun y ↦ d (q₁, y))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q₂))
    have hq2_pos : 0 < proj₂ d q₂ :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun x ↦ d (x, q₂))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q₁))
    have ho1 : P₁.output q₁ = b₁ := hstab₁ (proj₁ d) (hp1m ▸ hp1' ▸ hd1) q₁ hq1_pos
    have ho2 : P₂.output q₂ = b₂ := hstab₂ (proj₂ d) (hp2' ▸ hd2) q₂ hq2_pos
    simp [P, ho1, ho2]
  intro x hx
  constructor
  · rintro ⟨hx1, hx2⟩
    simpa using hcombine x true true ((hP₁ x hx).1 hx1) ((hP₂ x hx).1 hx2)
  · intro hx12
    by_cases hx1 : x ∈ S₁
    · have hx2 : x ∉ S₂ := fun h ↦ hx12 ⟨hx1, h⟩
      simpa using hcombine x true false ((hP₁ x hx).1 hx1) ((hP₂ x hx).2 hx2)
    · by_cases hx2 : x ∈ S₂
      · simpa using hcombine x false true ((hP₁ x hx).2 hx1) ((hP₂ x hx).1 hx2)
      · simpa using hcombine x false false ((hP₁ x hx).2 hx1) ((hP₂ x hx).2 hx2)

/-- Union closure via De Morgan's law. -/
theorem computableByPopulationProtocol_union {S₁ S₂ : Set (Α → ℕ)}
    (h₁ : ComputableByPopulationProtocol S₁) (h₂ : ComputableByPopulationProtocol S₂) :
    ComputableByPopulationProtocol (S₁ ∪ S₂) := by
  have heq : S₁ ∪ S₂ = (S₁ᶜ ∩ S₂ᶜ)ᶜ := by ext x; simp [or_iff_not_and_not]
  rw [heq]
  exact computableByPopulationProtocol_compl
    (computableByPopulationProtocol_inter
      (computableByPopulationProtocol_compl h₁) (computableByPopulationProtocol_compl h₂))

/-- Finite intersection closure. -/
theorem computableByPopulationProtocol_biInter_finset {ι : Type*} (s : Finset ι)
    {f : ι → Set (Α → ℕ)} (hf : ∀ i ∈ s, ComputableByPopulationProtocol (f i)) :
    ComputableByPopulationProtocol (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using computableByPopulationProtocol_univ (Α := Α)
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact computableByPopulationProtocol_inter (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite union closure. -/
theorem computableByPopulationProtocol_biUnion_finset {ι : Type*} (s : Finset ι)
    {f : ι → Set (Α → ℕ)} (hf : ∀ i ∈ s, ComputableByPopulationProtocol (f i)) :
    ComputableByPopulationProtocol (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using computableByPopulationProtocol_empty (Α := Α)
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact computableByPopulationProtocol_union (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Linear modulo predicates (`∑ a, α a * x a ≡ r (mod m)`) -/

/-- Canonical residue in `Fin m` of an integer `z` modulo `m > 0`. -/
private def intToFinMod (m : ℕ) (hm : 0 < m) (z : ℤ) : Fin m :=
  ⟨(z % (m : ℤ)).toNat, by
    have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hm.ne')
    have h2 : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hm)
    omega⟩

/-- Addition modulo `m` on `Fin m`. -/
private def addFinMod {m : ℕ} (hm : 0 < m) (a b : Fin m) : Fin m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩

/-- **Modulo Predicate Protocol**: every linear congruence `∑ a, α a * x a ≡ r (mod m)` (`m > 0`)
is stably computable by a population protocol. -/
theorem computableByPopulationProtocol_mod {m : ℕ} (hm : 0 < m) (α : Α → ℤ) (r : ℤ) :
    ComputableByPopulationProtocol
      { x : Α → ℕ | (∑ a : Α, α a * (x a : ℤ)) % (m : ℤ) = r % (m : ℤ) } := by
  let Q := Option (Fin m) × Fin m
  let rMod : Fin m := intToFinMod m hm r
  let P : PopulationProtocol Α Q :=
    { input := fun a ↦ (some (intToFinMod m hm (α a)), intToFinMod m hm (α a))
      output := fun q ↦ decide (q.2 = rMod)
      delta := fun p q p' q' ↦
        (∃ v₁ v₂ : Fin m, p.1 = some v₁ ∧ q.1 = some v₂ ∧
          p' = (some (addFinMod hm v₁ v₂), addFinMod hm v₁ v₂) ∧
          q' = (none, addFinMod hm v₁ v₂)) ∨
        (∃ v : Fin m, p.1 = some v ∧ q.1 = none ∧
          p' = (some v, v) ∧ q' = (none, v)) }
  apply computableByPopulationProtocol_of_fintype P
  let actCount : (Q → ℕ) → ℕ := fun c ↦ ∑ v : Fin m, ∑ u : Fin m, c (some v, u)
  let actSum : (Q → ℕ) → ℕ := fun c ↦ (∑ v : Fin m, ∑ u : Fin m, c (some v, u) * v.val) % m
  have hsingle_actCount : ∀ (p : Q),
      actCount (Pi.single p 1) = match p.1 with | some _ => 1 | none => 0 := by
    intro ⟨opt, u⟩
    cases opt with
    | none =>
      simp only [actCount]
      exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w _ ↦
        Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (fun h ↦ by cases congrArg Prod.fst h) 1
    | some v =>
      simp only [actCount]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hwu
          exact Pi.single_eq_of_ne (M := fun _ ↦ ℕ)
            (fun h ↦ hwu (congrArg Prod.snd h)) 1
        · intro hu; exact absurd (Finset.mem_univ u) hu
      · intro w _ hwv
        exact Finset.sum_eq_zero fun y _ ↦
          Pi.single_eq_of_ne (M := fun _ ↦ ℕ)
            (fun h ↦ hwv (Option.some.inj (congrArg Prod.fst h))) 1
      · intro hv; exact absurd (Finset.mem_univ v) hv
  have hsingle_actSum : ∀ (p : Q),
      (∑ v : Fin m, ∑ u : Fin m, Pi.single (M := fun _ ↦ ℕ) p 1 (some v, u) * v.val) =
        match p.1 with | some v => v.val | none => 0 := by
    intro ⟨opt, u⟩
    cases opt with
    | none =>
      exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w _ ↦ by
        rw [Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (fun h ↦ by cases congrArg Prod.fst h) 1, zero_mul]
    | some v =>
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hwu
          rw [Pi.single_eq_of_ne (M := fun _ ↦ ℕ)
            (fun h ↦ hwu (congrArg Prod.snd h)) 1, zero_mul]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      · intro w _ hwv
        exact Finset.sum_eq_zero fun y _ ↦ by
          rw [Pi.single_eq_of_ne (M := fun _ ↦ ℕ)
            (fun h ↦ hwv (Option.some.inj (congrArg Prod.fst h))) 1, zero_mul]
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
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦ hle (some v, u)
      simp only [actCount, Pi.add_apply, Finset.sum_add_distrib] at hsum_le ⊢
      exact hsum_le
    have hs : (∑ v : Fin m, ∑ u : Fin m, c' (some v, u) * v.val) +
        (∑ v : Fin m, ∑ u : Fin m, Pi.single (M := fun _ ↦ ℕ) p 1 (some v, u) * v.val) +
        (∑ v : Fin m, ∑ u : Fin m, Pi.single (M := fun _ ↦ ℕ) q 1 (some v, u) * v.val) =
        (∑ v : Fin m, ∑ u : Fin m, c (some v, u) * v.val) +
        (∑ v : Fin m, ∑ u : Fin m, Pi.single (M := fun _ ↦ ℕ) p' 1 (some v, u) * v.val) +
        (∑ v : Fin m, ∑ u : Fin m, Pi.single (M := fun _ ↦ ℕ) q' 1 (some v, u) * v.val) := by
      have h := congrArg (fun f : Q → ℕ ↦ ∑ v : Fin m, ∑ u : Fin m, f (some v, u) * v.val) heq
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] at h
      omega
    rw [hsingle_actCount p, hsingle_actCount q, hsingle_actCount p', hsingle_actCount q'] at hc
    rw [hsingle_actCount p, hsingle_actCount q] at hle_ac
    rw [hsingle_actSum p, hsingle_actSum q, hsingle_actSum p', hsingle_actSum q'] at hs
    rcases hdelta with ⟨v₁, v₂, hp1, hq1, rfl, rfl⟩ | ⟨v, hp1, hq1, rfl, rfl⟩
    · simp only [hp1, hq1, addFinMod] at hc hle_ac hs
      refine ⟨by omega, fun _ ↦ by omega, ?_⟩
      simp only [actSum]
      have hmod_eq :
          ((∑ v : Fin m, ∑ u : Fin m, c' (some v, u) * v.val) + v₁.val + v₂.val) % m =
          ((∑ v : Fin m, ∑ u : Fin m, c (some v, u) * v.val) + (v₁.val + v₂.val) % m) % m := by
        rw [hs, add_zero]
      have hcancel : ∀ a b : ℕ, (a + (v₁.val + v₂.val)) % m = (b + (v₁.val + v₂.val) % m) % m →
          a % m = b % m := by
        intro a b heqm
        have h1 : (a + (v₁.val + v₂.val)) % m = (b + (v₁.val + v₂.val)) % m := by
          simpa [Nat.add_mod, Nat.mod_mod] using heqm
        have h2 : ((a + (v₁.val + v₂.val)) + (m - (v₁.val + v₂.val) % m)) % m =
            ((b + (v₁.val + v₂.val)) + (m - (v₁.val + v₂.val) % m)) % m := by
          rw [Nat.add_mod, h1, ← Nat.add_mod]
        have hle_m : (v₁.val + v₂.val) % m ≤ m := Nat.le_of_lt (Nat.mod_lt _ hm)
        have hsimp : ∀ t : ℕ,
            ((t + (v₁.val + v₂.val)) + (m - (v₁.val + v₂.val) % m)) % m = t % m := by
          intro t
          rw [add_assoc, Nat.add_mod, Nat.add_mod (v₁.val + v₂.val)]
          have hadd : (v₁.val + v₂.val) % m + (m - (v₁.val + v₂.val) % m) = m :=
            Nat.add_sub_of_le hle_m
          by_cases hz : (v₁.val + v₂.val) % m = 0
          · simp [hz]
          · rw [Nat.mod_eq_of_lt (by omega : m - (v₁.val + v₂.val) % m < m), hadd, Nat.mod_self,
              add_zero, Nat.mod_mod]
        rw [hsimp a, hsimp b] at h2
        exact h2
      exact hcancel _ _ (by simpa [add_assoc] using hmod_eq)
    · simp only [hp1, hq1] at hc hs
      refine ⟨by omega, fun h ↦ by omega, ?_⟩
      simp only [actSum]
      have heqs : (∑ v : Fin m, ∑ u : Fin m, c' (some v, u) * v.val) =
          (∑ v : Fin m, ∑ u : Fin m, c (some v, u) * v.val) := by omega
      rw [heqs]
  have hreach_inv : ∀ c c', P.Reach c c' →
      actCount c' ≤ actCount c ∧ (0 < actCount c → 0 < actCount c') ∧ actSum c' = actSum c := by
    intro c c' hr
    induction hr with
    | refl => exact ⟨le_rfl, id, rfl⟩
    | tail _ hs ih =>
      obtain ⟨h1, h2, h3⟩ := hstep_inv _ _ hs
      exact ⟨le_trans h1 ih.1, fun h0 ↦ h2 (ih.2.1 h0), h3.trans ih.2.2⟩
  -- Initial invariants for `actCount` and `actSum`.
  have hinit_actCount : ∀ x : Α → ℕ, actCount (P.initConfig x) = ∑ a : Α, x a := by
    intro x
    have hsplit : ∑ q : Q, P.initConfig x q =
        actCount (P.initConfig x) + ∑ u : Fin m, P.initConfig x (none, u) := by
      rw [Fintype.sum_prod_type, Fintype.sum_option, add_comm]
    have hnone0 : ∑ u : Fin m, P.initConfig x (none, u) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun a ha ↦ by
        have h := (Finset.mem_filter.mp ha).2
        cases congrArg Prod.fst h
    have htot := P.sum_initConfig x
    omega
  have hinit_actSum : ∀ x : Α → ℕ,
      ((actSum (P.initConfig x) : ℕ) : ℤ) = (∑ a : Α, α a * (x a : ℤ)) % (m : ℤ) := by
    intro x
    have hsum_eq : (∑ v : Fin m, ∑ u : Fin m, P.initConfig x (some v, u) * v.val) =
        ∑ a : Α, x a * (intToFinMod m hm (α a)).val := by
      have h := P.sum_initConfig_mul x (fun q ↦ match q.1 with | some v => v.val | none => 0)
      rw [Fintype.sum_prod_type, Fintype.sum_option] at h
      simpa [P] using h
    simp only [actSum, hsum_eq, Int.natCast_emod, Nat.cast_sum, Nat.cast_mul]
    have hmod_sum : (∑ a : Α, (x a : ℤ) * ((intToFinMod m hm (α a)).val : ℤ)) % (m : ℤ) =
        (∑ a : Α, α a * (x a : ℤ)) % (m : ℤ) := by
      have hterm : ∀ a : Α,
          ((x a : ℤ) * ((intToFinMod m hm (α a)).val : ℤ)) % (m : ℤ) =
          (α a * (x a : ℤ)) % (m : ℤ) := by
        intro a
        have hval : ((intToFinMod m hm (α a)).val : ℤ) = α a % (m : ℤ) := by
          simp only [intToFinMod]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm.ne'))
        rw [hval, mul_comm (α a), Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      conv_lhs => rw [Finset.sum_int_mod]
      conv_rhs => rw [Finset.sum_int_mod]
      exact congrArg (· % (m : ℤ)) (Finset.sum_congr rfl fun a _ ↦ hterm a)
    exact hmod_sum
  -- Any `c` with `0 < actCount c` can reach `c₁` with `actCount c₁ = 1`.
  have hreduce_leaders : ∀ c : Q → ℕ, 0 < actCount c →
      ∃ c₁ : Q → ℕ, P.Reach c c₁ ∧ actCount c₁ = 1 := by
    intro c
    induction hn : actCount c using Nat.strong_induction_on generalizing c with
    | _ n ih =>
      intro hpos
      by_cases h1 : n = 1
      · exact ⟨c, Relation.ReflTransGen.refl, hn.trans h1⟩
      · have h2 : 2 ≤ ∑ p : Fin m × Fin m, c (some p.1, p.2) := by
          rw [Fintype.sum_prod_type]
          dsimp only [actCount] at hn ⊢
          omega
        obtain ⟨⟨v₁, u₁⟩, ⟨v₂, u₂⟩, hle⟩ := exists_pair_of_two_le_sum h2
        let p : Q := (some v₁, u₁)
        let q : Q := (some v₂, u₂)
        let p' : Q := (some (addFinMod hm v₁ v₂), addFinMod hm v₁ v₂)
        let q' : Q := (none, addFinMod hm v₁ v₂)
        have hleQ : Pi.single p 1 + Pi.single q 1 ≤ c := by
          intro ⟨opt, w⟩
          cases opt with
          | none =>
            simp only [Pi.add_apply, p, q]
            rw [Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (fun h ↦ by cases congrArg Prod.fst h),
              Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (fun h ↦ by cases congrArg Prod.fst h)]
            exact Nat.zero_le _
          | some v =>
            have hvw := hle (v, w)
            simp only [Pi.add_apply, Pi.single_apply, Prod.mk.injEq] at hvw
            simp only [p, q, Pi.add_apply, Pi.single_apply]
            have h1 : ((some v, w) = (some v₁, u₁)) ↔ (v = v₁ ∧ w = u₁) := by simp
            have h2 : ((some v, w) = (some v₂, u₂)) ↔ (v = v₂ ∧ w = u₂) := by simp
            simpa [h1, h2] using hvw
        let c1 : Q → ℕ := fun x ↦
          c x + (Pi.single (M := fun _ ↦ ℕ) p' 1 x + Pi.single (M := fun _ ↦ ℕ) q' 1 x) -
            (Pi.single (M := fun _ ↦ ℕ) p 1 x + Pi.single (M := fun _ ↦ ℕ) q 1 x)
        have hc1_eq : c1 + (Pi.single p 1 + Pi.single q 1) =
            c + (Pi.single p' 1 + Pi.single q' 1) := by
          funext x; have hx := hleQ x; simp only [c1, Pi.add_apply] at hx ⊢; omega
        have hst : P.Step c c1 :=
          ⟨p, q, p', q', Or.inl ⟨v₁, v₂, rfl, rfl, rfl, rfl⟩, hleQ, hc1_eq⟩
        have hac1 : actCount c1 = n - 1 := by
          have h := congrArg actCount hc1_eq
          have hadd : ∀ a b : Q → ℕ, actCount (a + b) = actCount a + actCount b := fun a b ↦ by
            simp only [actCount, Pi.add_apply, Finset.sum_add_distrib]
          rw [hadd, hadd, hadd, hadd,
            hsingle_actCount p, hsingle_actCount q, hsingle_actCount p', hsingle_actCount q'] at h
          simp only [p, q, p', q'] at h
          omega
        obtain ⟨cf, hrcf, hacf⟩ := ih (n - 1) (by omega) c1 hac1 (by omega)
        exact ⟨cf, Relation.ReflTransGen.head hst hrcf, hacf⟩
  -- Once `actCount c = 1`, let `v* = ⟨actSum c, _⟩`: we can broadcast `v*` to every agent!
  have hbroadcast : ∀ c : Q → ℕ, actCount c = 1 →
      (∀ v u, 0 < c (some v, u) → u = v ∨ 1 < ∑ q, c q) →
      ∃ c' : Q → ℕ, P.Reach c c' ∧
        ∀ q : Q, 0 < c' q → q.2.val = actSum c := by
    intro c hac hview
    let vstar : Fin m := ⟨actSum c, Nat.mod_lt _ hm⟩
    -- Prove that the unique active agent holds `vstar`!
    have huniq : ∀ c₁ : Q → ℕ, actCount c₁ = 1 → actSum c₁ = vstar.val →
        ∀ v u : Fin m, 0 < c₁ (some v, u) → v = vstar := by
      intro c₁ hac₁ hsum₁ v u hpos
      have hge1 : 1 ≤ c₁ (some v, u) := hpos
      have hle_sum : c₁ (some v, u) ≤ actCount c₁ := by
        have h1 : c₁ (some v, u) ≤ ∑ w : Fin m, c₁ (some v, w) :=
          Finset.single_le_sum (f := fun w ↦ c₁ (some v, w))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
        exact le_trans h1 (Finset.single_le_sum (f := fun v' ↦ ∑ w : Fin m, c₁ (some v', w))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))
      have hEq1 : c₁ (some v, u) = 1 := by omega
      have hother : ∀ v' u' : Fin m, (v', u') ≠ (v, u) → c₁ (some v', u') = 0 := by
        intro v' u' hne
        by_contra hnz
        have hpos' : 1 ≤ c₁ (some v', u') := Nat.pos_of_ne_zero hnz
        have h2 : 2 ≤ ∑ p : Fin m × Fin m, c₁ (some p.1, p.2) := by
          have hsub : ({(v, u), (v', u')} : Finset (Fin m × Fin m)) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hle2 := Finset.sum_le_sum_of_subset
            (f := fun p : Fin m × Fin m ↦ c₁ (some p.1, p.2)) hsub
          rw [Finset.sum_pair (Ne.symm hne)] at hle2
          dsimp only at hle2
          omega
        rw [Fintype.sum_prod_type] at h2
        dsimp only [actCount] at hac₁ h2
        omega
      have hsum_val : (∑ v' : Fin m, ∑ u' : Fin m, c₁ (some v', u') * v'.val) = v.val := by
        rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single u]
          · simp [hEq1]
          · intro u' _ hu'; simp [hother v u' (by simp [hu'])]
          · intro hu; exact absurd (Finset.mem_univ u) hu
        · intro v' _ hv'
          exact Finset.sum_eq_zero fun u' _ ↦ by simp [hother v' u' (by simp [hv'])]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      ext
      rw [← hsum₁]
      simp only [actSum, hsum_val, Nat.mod_eq_of_lt v.isLt]
    -- Define bad-view count `bad c₁ = ∑ q ∈ univ.filter (q.2 ≠ vstar), c₁ q`.
    let bad : (Q → ℕ) → ℕ := fun c₁ ↦ ∑ q ∈ Finset.univ.filter (fun q : Q ↦ q.2 ≠ vstar), c₁ q
    suffices hdec : ∀ (k : ℕ) (c₁ : Q → ℕ), bad c₁ = k → actCount c₁ = 1 →
        actSum c₁ = vstar.val → (∀ v u, 0 < c₁ (some v, u) → u = v ∨ 1 < ∑ q, c₁ q) →
        ∃ c' : Q → ℕ, P.Reach c₁ c' ∧ bad c' = 0 by
      obtain ⟨c', hrc', hbad0⟩ := hdec (bad c) c rfl hac rfl hview
      refine ⟨c', hrc', fun q hq ↦ ?_⟩
      by_contra hne
      have hmem : q ∈ Finset.univ.filter (fun q : Q ↦ q.2 ≠ vstar) := by
        simp [Fin.ext_iff, vstar, hne]
      have hle := Finset.single_le_sum (f := c') (fun _ _ ↦ Nat.zero_le _) hmem
      dsimp only [bad] at hbad0
      omega
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro c₁ hbad hac₁ hsum₁ hview₁
      by_cases hk0 : k = 0
      · exact ⟨c₁, Relation.ReflTransGen.refl, hbad.trans hk0⟩
      · -- There is at least one agent `q_bad` with `q_bad.2 ≠ vstar` and `0 < c₁ q_bad`.
        -- Also there is a unique active agent `(some vstar, u₀)` with `c₁ (some vstar, u₀) = 1`.
        have hex_act : ∃ v u, 0 < c₁ (some v, u) := by
          by_contra hn; push Not at hn
          have h0 : actCount c₁ = 0 := Finset.sum_eq_zero fun v _ ↦
            Finset.sum_eq_zero fun u _ ↦ Nat.le_zero.mp (hn v u)
          omega
        obtain ⟨v₀, u₀, hv₀_pos⟩ := hex_act
        have hv₀_eq : v₀ = vstar := huniq c₁ hac₁ hsum₁ v₀ u₀ hv₀_pos
        subst hv₀_eq
        -- Check for a passive agent `(none, w)` with `w ≠ vstar`, or whether `u₀ ≠ vstar`.
        have hex_bad : ∃ q : Q, q.2 ≠ vstar ∧ 0 < c₁ q := by
          by_contra hn; push Not at hn
          have h0 : bad c₁ = 0 := Finset.sum_eq_zero fun q hq ↦
            Nat.le_zero.mp (hn q (Finset.mem_filter.mp hq).2)
          omega
        obtain ⟨⟨opt_b, w_b⟩, hwb_ne, hwb_pos⟩ := hex_bad
        -- Find a passive agent `(none, w)` to interact with `(some vstar, u₀)`!
        have hex_pass : ∃ w : Fin m, 0 < c₁ (none, w) ∧ (u₀ ≠ vstar ∨ w ≠ vstar) := by
          cases opt_b with
          | none => exact ⟨w_b, hwb_pos, Or.inr hwb_ne⟩
          | some v_b =>
            have hvb_eq : v_b = vstar := huniq c₁ hac₁ hsum₁ v_b w_b hwb_pos
            subst hvb_eq
            have hu₀_eq : u₀ = w_b := by
              by_contra hne
              have h2 : 2 ≤ actCount c₁ := by
                have hle2 : c₁ (some vstar, u₀) + c₁ (some vstar, w_b) ≤
                    ∑ u : Fin m, c₁ (some vstar, u) := by
                  have hsub : ({u₀, w_b} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
                  simpa [Finset.sum_pair hne] using
                    Finset.sum_le_sum_of_subset (f := fun u ↦ c₁ (some vstar, u)) hsub
                have hle3 : ∑ u : Fin m, c₁ (some vstar, u) ≤ actCount c₁ :=
                  Finset.single_le_sum (f := fun v' ↦ ∑ u : Fin m, c₁ (some v', u))
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ vstar)
                omega
              omega
            subst hu₀_eq
            -- Since `u₀ = w_b ≠ vstar`, `hview₁` gives `1 < ∑ q, c₁ q`, so a passive agent exists!
            have hgt1 : 1 < ∑ q : Q, c₁ q := (hview₁ vstar u₀ hv₀_pos).resolve_left hwb_ne
            have hpass_pos : 0 < ∑ w : Fin m, c₁ (none, w) := by
              have htot : ∑ q : Q, c₁ q = actCount c₁ + ∑ w : Fin m, c₁ (none, w) := by
                rw [Fintype.sum_prod_type, Fintype.sum_option, add_comm]
              omega
            have hexw : ∃ w : Fin m, 0 < c₁ (none, w) := by
              by_contra hn; push Not at hn
              have : ∑ w : Fin m, c₁ (none, w) = 0 :=
                Finset.sum_eq_zero fun w _ ↦ Nat.le_zero.mp (hn w)
              omega
            obtain ⟨w, hw⟩ := hexw
            exact ⟨w, hw, Or.inl hwb_ne⟩
        obtain ⟨w, hw_pos, hdrop⟩ := hex_pass
        let p : Q := (some vstar, u₀)
        let q : Q := (none, w)
        let p' : Q := (some vstar, vstar)
        let q' : Q := (none, vstar)
        have hpq_ne : p ≠ q := fun h ↦ by cases congrArg Prod.fst h
        have hleQ : Pi.single p 1 + Pi.single q 1 ≤ c₁ := by
          intro x
          by_cases hxp : x = p
          · subst hxp
            simp only [Pi.add_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hpq_ne]
            exact hv₀_pos
          · by_cases hxq : x = q
            · subst hxq
              simp only [Pi.add_apply, Pi.single_eq_same,
                Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hpq_ne.symm]
              exact hw_pos
            · simp [Pi.single_eq_of_ne hxp, Pi.single_eq_of_ne hxq]
        let c₂ : Q → ℕ := fun x ↦
          c₁ x + (Pi.single (M := fun _ ↦ ℕ) p' 1 x + Pi.single (M := fun _ ↦ ℕ) q' 1 x) -
            (Pi.single (M := fun _ ↦ ℕ) p 1 x + Pi.single (M := fun _ ↦ ℕ) q 1 x)
        have hc₂_eq : c₂ + (Pi.single p 1 + Pi.single q 1) =
            c₁ + (Pi.single p' 1 + Pi.single q' 1) := by
          funext x; have hx := hleQ x; simp only [c₂, Pi.add_apply] at hx ⊢; omega
        have hst : P.Step c₁ c₂ :=
          ⟨p, q, p', q', Or.inr ⟨vstar, rfl, rfl, rfl, rfl⟩, hleQ, hc₂_eq⟩
        have hbad_lt : bad c₂ < k := by
          have hb := congrArg bad hc₂_eq
          simp only [bad, Pi.add_apply, Finset.sum_add_distrib] at hb
          have hp'_0 : bad (Pi.single p' 1) = 0 := Finset.sum_eq_zero fun x hx ↦ by
            have hne : x ≠ p' := fun heq ↦ (Finset.mem_filter.mp hx).2 (heq ▸ rfl)
            simp [Pi.single_eq_of_ne hne]
          have hq'_0 : bad (Pi.single q' 1) = 0 := Finset.sum_eq_zero fun x hx ↦ by
            have hne : x ≠ q' := fun heq ↦ (Finset.mem_filter.mp hx).2 (heq ▸ rfl)
            simp [Pi.single_eq_of_ne hne]
          have hp_pos : bad (Pi.single p 1) + bad (Pi.single q 1) ≥ 1 := by
            rcases hdrop with hu_ne | hw_ne
            · have hmem : p ∈ Finset.univ.filter (fun x : Q ↦ x.2 ≠ vstar) := by simp [p, hu_ne]
              have h1 : 1 ≤ bad (Pi.single p 1) := by
                have := Finset.single_le_sum (f := Pi.single (M := fun _ ↦ ℕ) p 1)
                  (fun _ _ ↦ Nat.zero_le _) hmem
                simpa [bad] using this
              omega
            · have hmem : q ∈ Finset.univ.filter (fun x : Q ↦ x.2 ≠ vstar) := by simp [q, hw_ne]
              have h1 : 1 ≤ bad (Pi.single q 1) := by
                have := Finset.single_le_sum (f := Pi.single (M := fun _ ↦ ℕ) q 1)
                  (fun _ _ ↦ Nat.zero_le _) hmem
                simpa [bad] using this
              omega
          dsimp only [bad] at hb hp'_0 hq'_0 hp_pos hbad ⊢
          omega
        obtain ⟨hac_le, hac_pos, hsum_eq⟩ := hstep_inv c₁ c₂ hst
        have hac₂ : actCount c₂ = 1 := by have := hac_pos (by omega); omega
        have hview₂ : ∀ v u, 0 < c₂ (some v, u) → u = v ∨ 1 < ∑ q, c₂ q := by
          intro v u _
          right
          rw [P.step_sum_eq hst]
          have htot : ∑ x : Q, c₁ x = actCount c₁ + ∑ y : Fin m, c₁ (none, y) := by
            rw [Fintype.sum_prod_type, Fintype.sum_option, add_comm]
          have hge1 : 1 ≤ ∑ y : Fin m, c₁ (none, y) :=
            le_trans hw_pos (Finset.single_le_sum (f := fun y ↦ c₁ (none, y))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w))
          omega
        obtain ⟨cf, hrcf, hbadf⟩ := ih (bad c₂) hbad_lt c₂ rfl hac₂ (hsum_eq.trans hsum₁) hview₂
        exact ⟨cf, Relation.ReflTransGen.head hst hrcf, hbadf⟩
  -- Assemble stability for any `x ≠ 0`!
  have hmain : ∀ (x : Α → ℕ), x ≠ 0 →
      P.StablyComputesFrom (P.initConfig x)
        (decide ((∑ a : Α, α a * (x a : ℤ)) % (m : ℤ) = r % (m : ℤ))) := by
    intro x hx c hrc
    have hsum_pos : 0 < ∑ a : Α, x a := by
      by_contra h0
      apply hx; funext a
      exact (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp (not_lt.mp h0))) a (Finset.mem_univ a)
    obtain ⟨_, hac_pos, hsum_eq⟩ := hreach_inv _ _ hrc
    have hac_c : 0 < actCount c := hac_pos (by rw [hinit_actCount]; exact hsum_pos)
    obtain ⟨c₁, hrc₁, hac₁⟩ := hreduce_leaders c hac_c
    have hrc_tot : P.Reach (P.initConfig x) c₁ := Relation.ReflTransGen.trans hrc hrc₁
    have hview₁ : ∀ v u, 0 < c₁ (some v, u) → u = v ∨ 1 < ∑ q, c₁ q := by
      intro v u hpos
      by_cases hgt1 : 1 < ∑ q, c₁ q
      · exact Or.inr hgt1
      · left
        have htot1 : ∑ a : Α, x a = 1 := by
          have := P.reach_sum_eq hrc_tot
          rw [P.sum_initConfig] at this
          omega
        -- With total population 1, no step can occur (`c₁ = initConfig x`), so `u = v`!
        have hno_step : ∀ d d', ∑ q : Q, d q = 1 → ¬ P.Step d d' := by
          rintro d d' hd ⟨p, q, _, _, _, hle, _⟩
          have h2 : 2 ≤ ∑ x : Q, d x := by
            have hle_s :
                ∑ x : Q, (Pi.single (M := fun _ ↦ ℕ) p 1 x + Pi.single (M := fun _ ↦ ℕ) q 1 x) ≤
                  ∑ x : Q, d x :=
              Finset.sum_le_sum fun x _ ↦ hle x
            simp only [Finset.sum_add_distrib, Finset.sum_pi_single',
              Finset.mem_univ, ↓reduceIte] at hle_s
            omega
          omega
        have heq_init : c₁ = P.initConfig x := by
          cases hrc_tot using Relation.ReflTransGen.head_induction_on with
          | refl => rfl
          | head hs _ => exact absurd hs (hno_step _ _ (by rw [P.sum_initConfig]; exact htot1))
        rw [heq_init] at hpos
        obtain ⟨a, hpa, _⟩ := P.exists_input_of_initConfig_pos hpos
        have h1 := Option.some.inj (congrArg Prod.fst hpa)
        have h2 := congrArg Prod.snd hpa
        exact h2.symm.trans h1
    obtain ⟨c₂, hrc₂, hall₂⟩ := hbroadcast c₁ hac₁ hview₁
    -- `c₂` is a fixed point for `q.2`: every reachable `d` from `c₂` has `actCount d = 1` and
    -- every present agent has `q.2.val = actSum c₁`!
    have hfixed : ∀ d : Q → ℕ, P.Reach c₂ d → ∀ q : Q, 0 < d q → q.2.val = actSum c₁ := by
      intro d hrd
      induction hrd with
      | refl => exact hall₂
      | @tail d₁ d₂ hrd₁ hst ih =>
        obtain ⟨hac_le, hac_p, _⟩ := hreach_inv c₁ d₁ (Relation.ReflTransGen.trans hrc₂ hrd₁)
        have hacd₁ : actCount d₁ = 1 := by have := hac_p (by omega); omega
        rcases hst with ⟨p, q, p', q', hdelta, hle, heq⟩
        rcases hdelta with ⟨v₁, v₂, hp1, hq1, _, _⟩ | ⟨v, hp1, hq1, rfl, rfl⟩
        · -- Impossible: two leaders cannot both exist when `actCount d₁ = 1`!
          exfalso
          have h2 : 2 ≤ actCount d₁ := by
            have hsum_le : actCount (Pi.single p 1 + Pi.single q 1) ≤ actCount d₁ :=
              Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦ hle (some v, u)
            simp only [actCount, Pi.add_apply, Finset.sum_add_distrib] at hsum_le
            have hp := hsingle_actCount p
            have hq := hsingle_actCount q
            simp only [hp1, hq1] at hp hq
            dsimp only [actCount] at hp hq hsum_le ⊢
            omega
          omega
        · -- Broadcast step from the unique leader `(some v, u)`: its value `v.val = actSum c₁`!
          have hp_pos : 0 < d₁ p := by
            have := hle p; simp at this; omega
          have hv_eq : v.val = actSum c₁ := by
            -- `actSum d₁ = actSum c₁` and `d₁` has only 1 active agent holding `v`!
            obtain ⟨_, _, hsumd₁⟩ := hreach_inv c₁ d₁ (Relation.ReflTransGen.trans hrc₂ hrd₁)
            have hp_eq : p = (some v, p.2) := Prod.ext hp1 rfl
            rw [hp_eq] at hp_pos
            have hle1 : d₁ (some v, p.2) ≤ actCount d₁ :=
              le_trans (Finset.single_le_sum (f := fun u ↦ d₁ (some v, u))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2))
                (Finset.single_le_sum (f := fun v' ↦ ∑ u : Fin m, d₁ (some v', u))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))
            have hEq1 : d₁ (some v, p.2) = 1 := by omega
            have hother : ∀ v' u' : Fin m, (v', u') ≠ (v, p.2) → d₁ (some v', u') = 0 := by
              intro v' u' hne
              by_contra hnz
              have hpos' : 1 ≤ d₁ (some v', u') := Nat.pos_of_ne_zero hnz
              have h2 : 2 ≤ ∑ z : Fin m × Fin m, d₁ (some z.1, z.2) := by
                have hsub : ({(v, p.2), (v', u')} : Finset (Fin m × Fin m)) ⊆ Finset.univ :=
                  Finset.subset_univ _
                have := Finset.sum_le_sum_of_subset
                  (f := fun z : Fin m × Fin m ↦ d₁ (some z.1, z.2)) hsub
                rw [Finset.sum_pair (Ne.symm hne)] at this
                dsimp only at this
                omega
              rw [Fintype.sum_prod_type] at h2
              dsimp only [actCount] at hacd₁ h2
              omega
            have hsum_v : (∑ v' : Fin m, ∑ u' : Fin m, d₁ (some v', u') * v'.val) = v.val := by
              rw [Finset.sum_eq_single v]
              · rw [Finset.sum_eq_single p.2]
                · simp [hEq1]
                · intro u' _ hu'; simp [hother v u' (by simp [hu'])]
                · intro h; exact absurd (Finset.mem_univ p.2) h
              · intro v' _ hv'
                exact Finset.sum_eq_zero fun u' _ ↦ by simp [hother v' u' (by simp [hv'])]
              · intro h; exact absurd (Finset.mem_univ v) h
            rw [← hsumd₁]
            simp only [actSum, hsum_v, Nat.mod_eq_of_lt v.isLt]
          intro x hx_pos
          by_cases hx1 : x = (some v, v)
          · subst hx1; exact hv_eq
          · by_cases hx2 : x = (none, v)
            · subst hx2; exact hv_eq
            · have hxeq := congrFun heq x
              simp only [Pi.add_apply, Pi.single_eq_of_ne hx1, Pi.single_eq_of_ne hx2,
                add_zero] at hxeq
              exact ih x (by omega)
    refine ⟨c₂, Relation.ReflTransGen.trans hrc₁ hrc₂, fun d hrd q hq ↦ ?_⟩
    have hqval : q.2.val = actSum (P.initConfig x) := by
      have h1 := hfixed d hrd q hq
      have h2 := (hreach_inv _ _ hrc_tot).2.2
      exact h1.trans h2
    simp only [P, decide_eq_decide]
    have hrval : (rMod.val : ℤ) = r % (m : ℤ) := by
      simp only [rMod, intToFinMod]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm.ne'))
    rw [Fin.ext_iff, ← Int.ofNat_inj, hqval, hinit_actSum x, hrval]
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

end Papers.arxiv_2106_11505
