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


public import Papers.arxiv_2106_11505.EmergenceDecidability
public import Papers.arxiv_2106_11505.Logic

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Model Checking Decidability (Theorem 3)

This module formalizes Section 3.2 (`main.tex:781–802`) of R. Ramanujam, *Reasoning about
Emergence of Collective Memory* (`arXiv:2106.11505`, TARK 2021).

## Main results

- `hasAcceptingRun_iff_hasAcceptingLasso` and `decidableHasAcceptingRun`: constructive
  generalized Büchi nonemptiness decision procedure on arbitrary finite graphs.
- `not_modelSatisfies_iff_hasTableauRun` and `decidableModelSatisfies`: **Theorem 3**
  (`main.tex:793–796`) — the model checking problem `M ⊨ φ` for the full counting temporal logic
  is constructively decidable.
- `card_tableauState_of_qf_sentence`: for quantifier-free sentences `φ`, the product tableau
  automaton has at most `(|Q|^{|N|} + 1) · 2^{|φ|}` states (linear in the configuration graph
  `|G_M|` and singly exponential in `|φ|`).
-/

public section

namespace Papers.arxiv_2106_11505

/-! ### Generalized Büchi lasso decidability on finite graphs -/

section GenBuchi

variable {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-- Existence of an infinite accepting run of a generalized Büchi graph `(Init, Edge, Acc)`. -/
def HasAcceptingRun (Init : S → Prop) (Edge : S → S → Prop) (Acc : ι → S → Prop) : Prop :=
  ∃ f : ℕ → S, Init (f 0) ∧ (∀ t : ℕ, Edge (f t) (f (t + 1))) ∧
    ∀ i : ι, ∀ N : ℕ, ∃ t ≥ N, Acc i (f t)

/-- Existence of a finite accepting lasso: a state `s` reachable from `Init`, lying on a
nonempty cycle back to `s`, and mutually reachable with an `Acc i` state for every `i : ι`. -/
@[expose] def HasAcceptingLasso (Init : S → Prop) (Edge : S → S → Prop) (Acc : ι → S → Prop) :
    Prop :=
  ∃ s : S,
    (∃ s₀ : S, Init s₀ ∧ Relation.ReflTransGen Edge s₀ s) ∧
    Relation.TransGen Edge s s ∧
    ∀ i : ι, ∃ u : S, Acc i u ∧ Relation.ReflTransGen Edge s u ∧ Relation.ReflTransGen Edge u s

instance instDecidableHasAcceptingLasso (Init : S → Prop) (Edge : S → S → Prop)
    (Acc : ι → S → Prop) [DecidablePred Init] [DecidableRel Edge]
    [∀ i, DecidablePred (Acc i)] :
    Decidable (HasAcceptingLasso Init Edge Acc) := by
  dsimp only [HasAcceptingLasso]
  infer_instance

omit [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] in
/-- Concatenate two nonempty list walks sharing an endpoint. -/
theorem splice_list_walk {Edge : S → S → Prop} {A B : List S} {m : S}
    (hneA : A ≠ []) (hlastA : A.getLast? = some m) (hhdB : B.head? = some m)
    (hstA : ∀ i : ℕ, (hi : i + 1 < A.length) → Edge A[i] A[i + 1])
    (hstB : ∀ i : ℕ, (hi : i + 1 < B.length) → Edge B[i] B[i + 1]) :
    (A ++ B.tail) ≠ [] ∧ (A ++ B.tail).head? = A.head? ∧ (A ++ B.tail).getLast? = B.getLast? ∧
    (∀ x ∈ A, x ∈ A ++ B.tail) ∧ (∀ x ∈ B, x ∈ A ++ B.tail) ∧
    (∀ i : ℕ, (hi : i + 1 < (A ++ B.tail).length) →
      Edge (A ++ B.tail)[i] (A ++ B.tail)[i + 1]) := by
  cases B with
  | nil => simp at hhdB
  | cons b bs =>
    simp only [List.head?_cons, Option.some.injEq] at hhdB
    subst hhdB
    refine ⟨by simp [hneA], ?_, ?_, fun x hx ↦ List.mem_append_left _ hx, ?_, ?_⟩
    · cases A with
      | nil => exact absurd rfl hneA
      | cons a as => simp
    · cases bs with
      | nil => simpa using hlastA
      | cons b' bs' =>
        simp only [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b' bs'),
          List.getLast?_cons_cons]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_append_left _ (List.mem_of_getLast? hlastA)
      · exact List.mem_append_right _ hx'
    · intro i hi
      simp only [List.tail_cons, List.length_append] at hi
      by_cases hlt : i + 1 < A.length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
        exact hstA i hlt
      · by_cases heqA : i + 1 = A.length
        · have hi_lt : i < A.length := by omega
          rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
          have hAi : A[i] = b := by
            have hl := List.getLast?_eq_some_getLast hneA
            rw [hlastA] at hl
            injection hl with hl'
            have hget : A[i] = A.getLast hneA := by
              rw [List.getLast_eq_getElem]
              congr 1; omega
            exact hget.trans hl'.symm
          rw [hAi]
          have hst0 := hstB 0 (by simp; omega)
          simpa [show i + 1 - A.length = 0 by omega] using hst0
        · have hge : A.length ≤ i := by omega
          rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
          simp only [List.tail_cons]
          have hst' := hstB (i - A.length + 1) (by simp; omega)
          have h1 : (b :: bs)[i - A.length + 1]'(by simp; omega) =
              bs[i - A.length]'(by omega) := rfl
          have h2 : (b :: bs)[i - A.length + 2]'(by simp; omega) =
              bs[i + 1 - A.length]'(by omega) := by
            simp only [List.getElem_cons_succ]
            congr 1; omega
          rw [← h1, ← h2]
          exact hst'

omit [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] in
/-- **Generalized Büchi Lasso Theorem**: a finite graph has an accepting infinite run if and only
if it has an accepting lasso. -/
theorem hasAcceptingRun_iff_hasAcceptingLasso [Finite S] [Finite ι]
    (Init : S → Prop) (Edge : S → S → Prop) (Acc : ι → S → Prop) :
    HasAcceptingRun Init Edge Acc ↔ HasAcceptingLasso Init Edge Acc := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨f, hinit, hedge, hacc⟩
    have hreach : ∀ a b : ℕ, a ≤ b → Relation.ReflTransGen Edge (f a) (f b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | step _ ih => exact Relation.ReflTransGen.tail ih (hedge _)
    have htrans : ∀ a b : ℕ, a < b → Relation.TransGen Edge (f a) (f b) := by
      intro a b hab
      exact Relation.TransGen.head' (hedge a) (hreach (a + 1) b hab)
    -- Pick a state `s` occurring infinitely often in `f`.
    have hinf : ∃ s : S, ∀ N : ℕ, ∃ t ≥ N, f t = s := by
      by_contra hnone
      push Not at hnone
      choose g hg using hnone
      let N0 := Finset.univ.sup g
      exact hg (f N0) N0 (Finset.le_sup (f := g) (Finset.mem_univ (f N0))) rfl
    obtain ⟨s, hs_inf⟩ := hinf
    obtain ⟨t0, _, ht0⟩ := hs_inf 0
    obtain ⟨t1, ht1, ht1_eq⟩ := hs_inf (t0 + 1)
    have hcyc : Relation.TransGen Edge s s := by
      have h := htrans t0 t1 (by omega)
      rwa [ht0, ht1_eq] at h
    refine ⟨s, ⟨f 0, hinit, ht0 ▸ hreach 0 t0 (Nat.zero_le t0)⟩, hcyc, fun i ↦ ?_⟩
    obtain ⟨ta, hta, hacc_a⟩ := hacc i t0
    obtain ⟨tb, htb, htb_eq⟩ := hs_inf ta
    exact ⟨f ta, hacc_a, ht0 ▸ hreach t0 ta hta, htb_eq ▸ hreach ta tb htb⟩
  · rintro ⟨s, ⟨s₀, hinit0, hs0s⟩, hcyc, hacc⟩
    -- Build a nonempty cycle starting and ending at `s` visiting an `Acc i` witness for each `i`.
    obtain ⟨w, hsw, hws⟩ := Relation.TransGen.head'_iff.mp hcyc
    obtain ⟨Lw, hneLw, hhdLw, hlastLw, hstLw⟩ := exists_list_walk_of_reflTransGen hws
    -- Nonempty base cycle `C0 = s :: Lw` of length ≥ 2.
    let C0 : List S := s :: Lw
    have hC0_ne : C0 ≠ [] := List.cons_ne_nil _ _
    have hC0_len : 2 ≤ C0.length := by
      have : 0 < Lw.length := List.length_pos_iff.mpr hneLw
      simp [C0]; omega
    have hC0_hd : C0.head? = some s := rfl
    have hC0_last : C0.getLast? = some s := by
      cases Lw with
      | nil => exact absurd rfl hneLw
      | cons a as => simpa [C0] using hlastLw
    have hC0_st : ∀ i : ℕ, (hi : i + 1 < C0.length) → Edge C0[i] C0[i + 1] := by
      intro i hi
      cases i with
      | zero =>
        cases Lw with
        | nil => exact absurd rfl hneLw
        | cons a as =>
          simp only [List.head?_cons, Option.some.injEq] at hhdLw
          simpa [C0, hhdLw] using hsw
      | succ k =>
        exact hstLw k (by simpa [C0] using hi)
    -- Inductively splice in detours `s →* u_i →* s` for every `i ∈ Finset.univ.toList`.
    have hbuild : ∀ (xs : List ι),
        ∃ C : List S, 2 ≤ C.length ∧ C.head? = some s ∧ C.getLast? = some s ∧
          (∀ i ∈ xs, ∃ u ∈ C, Acc i u) ∧
          (∀ k : ℕ, (hk : k + 1 < C.length) → Edge C[k] C[k + 1]) := by
      intro xs
      induction xs with
      | nil => exact ⟨C0, hC0_len, hC0_hd, hC0_last, by simp, hC0_st⟩
      | cons i rest ih =>
        obtain ⟨C₁, hlen1, hhd1, hlast1, hvis1, hst1⟩ := ih
        obtain ⟨u, haccu, hsu, hus⟩ := hacc i
        obtain ⟨L₁, hne1, hhdL1, hlastL1, hstL1⟩ := exists_list_walk_of_reflTransGen hsu
        obtain ⟨L₂, hne2, hhdL2, hlastL2, hstL2⟩ := exists_list_walk_of_reflTransGen hus
        have hneC1 : C₁ ≠ [] := by intro h; subst h; simp at hlen1
        obtain ⟨hneA, hhdA, hlastA, hAC1, hAL1, hstA⟩ :=
          splice_list_walk hneC1 hlast1 hhdL1 hst1 hstL1
        obtain ⟨hneB, hhdB, hlastB, hBA, _, hstB⟩ :=
          splice_list_walk hneA (hlastA.trans hlastL1) hhdL2 hstA hstL2
        refine ⟨(C₁ ++ L₁.tail) ++ L₂.tail, ?_, hhdB.trans (hhdA.trans hhd1),
          hlastB.trans hlastL2, ?_, hstB⟩
        · simp only [List.length_append]; omega
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact ⟨u, hBA _ (hAL1 _ (List.mem_of_getLast? hlastL1)), haccu⟩
          · obtain ⟨v, hvC, haccv⟩ := hvis1 j hj'
            exact ⟨v, hBA _ (hAC1 _ hvC), haccv⟩
    obtain ⟨C, hlenC, hhdC, hlastC, hvisC, hstC⟩ := hbuild (Finset.univ : Finset ι).toList
    obtain ⟨L₀, hneL0, hhdL0, hlastL0, hstL0⟩ := exists_list_walk_of_reflTransGen hs0s
    let p := L₀.length - 1
    let m := C.length - 1
    have hm_pos : 0 < m := by omega
    have hneC : C ≠ [] := by intro h; subst h; simp at hlenC
    have hL0_last : L₀[p]'(by have := List.length_pos_iff.mpr hneL0; omega) = s := by
      have hl := List.getLast?_eq_some_getLast hneL0
      rw [hlastL0] at hl
      injection hl with hl'
      rw [← List.getLast_eq_getElem hneL0]
      exact hl'.symm
    have hC_hd : C[0]'(by omega) = s := by
      cases C with
      | nil => exact absurd rfl hneC
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hhdC
        simpa using hhdC
    have hC_last : C[m]'(by omega) = s := by
      have hl := List.getLast?_eq_some_getLast hneC
      rw [hlastC] at hl
      injection hl with hl'
      rw [← List.getLast_eq_getElem hneC]
      exact hl'.symm
    let f : ℕ → S := fun t ↦
      if ht : t < L₀.length then L₀[t]
      else C[(t - p) % m]'(by have := Nat.mod_lt (t - p) hm_pos; omega)
    refine ⟨f, ?_, ?_, ?_⟩
    · have h0lt : 0 < L₀.length := List.length_pos_iff.mpr hneL0
      simp only [f, h0lt, ↓reduceDIte]
      cases L₀ with
      | nil => exact absurd rfl hneL0
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hhdL0
        simpa [hhdL0] using hinit0
    · intro t
      by_cases ht1 : t + 1 < L₀.length
      · have ht0 : t < L₀.length := by omega
        simp only [f, ht0, ht1, ↓reduceDIte]
        exact hstL0 t ht1
      · by_cases ht0 : t < L₀.length
        · have htp : t = p := by omega
          simp only [f, ht0, ht1, ↓reduceDIte]
          have hL0t : L₀[t]'ht0 = s := by
            have : L₀[t]'ht0 = L₀[p]'(by omega) := by congr 1
            rw [this, hL0_last]
          rw [hL0t, ← hC_hd]
          have hsub : t + 1 - p = 1 := by omega
          by_cases hm1 : m = 1
          · have hmod : (t + 1 - p) % m = 0 := by simp [hsub, hm1]
            simp only [hmod]
            have h01 := hstC 0 (by omega)
            have hm_eq : C[1]'(by omega) = C[0]'(by omega) := by
              rw [hC_hd, ← hC_last]
              congr 1; exact hm1.symm
            rwa [hm_eq] at h01
          · have hmod : (t + 1 - p) % m = 1 := by rw [hsub, Nat.mod_eq_of_lt (by omega)]
            simp only [hmod]
            exact hstC 0 (by omega)
        · simp only [f, ht0, ht1, ↓reduceDIte]
          let r := (t - p) % m
          have hr_lt : r < m := Nat.mod_lt _ hm_pos
          have hnext : (t + 1 - p) % m = (r + 1) % m := by
            have hsub : t + 1 - p = (t - p) + 1 := by omega
            rw [hsub, Nat.add_mod]
            simp [r]
          by_cases hr1 : r + 1 < m
          · have hmod : (t + 1 - p) % m = r + 1 := by rw [hnext, Nat.mod_eq_of_lt hr1]
            simp only [hmod]
            exact hstC r (by omega)
          · have hreq : r + 1 = m := by omega
            have hmod : (t + 1 - p) % m = 0 := by rw [hnext, hreq, Nat.mod_self]
            simp only [hmod]
            rw [hC_hd, ← hC_last]
            simpa [hreq] using hstC r (by omega)
    · intro i N0
      obtain ⟨u, huC, haccu⟩ := hvisC i (Finset.mem_toList.mpr (Finset.mem_univ i))
      obtain ⟨idx, hidx, hu_eq⟩ := List.getElem_of_mem huC
      let r := idx % m
      have hCr : C[r]'(by have := Nat.mod_lt idx hm_pos; omega) = u := by
        by_cases hlt : idx < m
        · simp only [r, Nat.mod_eq_of_lt hlt]; exact hu_eq
        · have hieq : idx = m := by omega
          have hr0 : r = 0 := by simp [r, hieq]
          simp only [hr0, hC_hd, ← hC_last, ← hieq, hu_eq]
      let t := p + (N0 + L₀.length + 1) * m + r
      have hmul : N0 + L₀.length + 1 ≤ (N0 + L₀.length + 1) * m :=
        Nat.le_mul_of_pos_right _ hm_pos
      have ht_ge : t ≥ N0 := by dsimp only [t]; omega
      have ht_not : ¬ t < L₀.length := by dsimp only [t]; omega
      refine ⟨t, ht_ge, ?_⟩
      simp only [f, ht_not, ↓reduceDIte]
      have hmod : (t - p) % m = r := by
        have hsub : t - p = r + (N0 + L₀.length + 1) * m := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hm_pos)]
      simp only [hmod, hCr]
      exact haccu

/-- Constructive decidability of generalized Büchi nonemptiness on finite graphs. -/
instance decidableHasAcceptingRun (Init : S → Prop) (Edge : S → S → Prop)
    (Acc : ι → S → Prop) [DecidablePred Init] [DecidableRel Edge]
    [∀ i, DecidablePred (Acc i)] :
    Decidable (HasAcceptingRun Init Edge Acc) :=
  decidable_of_iff' _ (hasAcceptingRun_iff_hasAcceptingLasso Init Edge Acc)

end GenBuchi

/-! ### Padded infinite-run representation of maximal histories -/

section PadGraph

variable {N Γ Q : Type*}
  [Fintype N] [DecidableEq N] [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]

/-- Transition relation of the padded configuration graph on `Option (Config N Q)`:
non-terminal configurations step via `M.UnlabelledStep`, terminal configurations step to `none`,
and `none` self-loops forever. -/
@[expose] def PadStep (M : MemorySystem N Γ Q) : Option (Config N Q) → Option (Config N Q) → Prop
  | some χ, some χ' => M.UnlabelledStep χ χ'
  | some χ, none => M.configLTS.IsTerminal χ
  | none, none => True
  | none, some _ => False

instance instDecidablePadStep (M : MemorySystem N Γ Q) : DecidableRel (PadStep M) := by
  intro a b
  cases a <;> cases b <;> dsimp only [PadStep] <;> infer_instance

/-- Every maximal history's `stateAt` sequence is a valid `PadStep` infinite run. -/
theorem padStep_stateAt (M : MemorySystem N Γ Q) (ρ : M.MaximalHistory) (t : ℕ) :
    PadStep M (ρ.stateAt t) (ρ.stateAt (t + 1)) := by
  cases ρ with
  | finite len cfg lbl hinit hstep hdead =>
    by_cases h1 : t + 1 ≤ len
    · have h0 : t ≤ len := by omega
      rw [MemorySystem.MaximalHistory.stateAt_finite_of_le _ _ _ _ _ _ h0,
        MemorySystem.MaximalHistory.stateAt_finite_of_le _ _ _ _ _ _ h1]
      have hlt : t < len := by omega
      exact ⟨lbl ⟨t, hlt⟩, (hstep ⟨t, hlt⟩).1, hstep ⟨t, hlt⟩⟩
    · by_cases h0 : t ≤ len
      · have hteq : t = len := by omega
        rw [MemorySystem.MaximalHistory.stateAt_finite_of_le _ _ _ _ _ _ h0,
          MemorySystem.MaximalHistory.stateAt_finite_of_gt _ _ _ _ _ _ (by omega)]
        have : (⟨t, Nat.lt_succ_of_le h0⟩ : Fin (len + 1)) = ⟨len, Nat.lt_succ_self len⟩ := by
          ext; exact hteq
        rw [this]
        exact hdead
      · rw [MemorySystem.MaximalHistory.stateAt_finite_of_gt _ _ _ _ _ _ (by omega),
          MemorySystem.MaximalHistory.stateAt_finite_of_gt _ _ _ _ _ _ (by omega)]
        trivial
  | infinite cfg lbl hinit hstep =>
    rw [MemorySystem.MaximalHistory.stateAt_infinite, MemorySystem.MaximalHistory.stateAt_infinite]
    exact ⟨lbl t, (hstep t).1, hstep t⟩

/-- Every `PadStep` infinite run starting at `some M.init` arises as `ρ.stateAt` for a genuine
maximal history `ρ : M.MaximalHistory`. -/
theorem exists_maximalHistory_of_padRun (M : MemorySystem N Γ Q)
    (w : ℕ → Option (Config N Q)) (h0 : w 0 = some M.init)
    (hstep : ∀ t : ℕ, PadStep M (w t) (w (t + 1))) :
    ∃ ρ : M.MaximalHistory, ∀ t : ℕ, ρ.stateAt t = w t := by
  classical
  by_cases hall : ∀ t : ℕ, (w t).isSome
  · have hcfg_ex : ∀ t : ℕ, ∃ χ : Config N Q, w t = some χ :=
      fun t ↦ Option.isSome_iff_exists.mp (hall t)
    choose cfg hcfg using hcfg_ex
    have hlbl_ex : ∀ t : ℕ, ∃ I : Finset N, M.Step (cfg t) I (cfg (t + 1)) := by
      intro t
      have hs := hstep t
      rw [hcfg t, hcfg (t + 1)] at hs
      rcases hs with ⟨I, _, hst⟩
      exact ⟨I, hst⟩
    choose lbl hlbl using hlbl_ex
    have hinit : cfg 0 = M.init := by
      have := (hcfg 0).symm.trans h0
      exact Option.some.inj this
    refine ⟨.infinite cfg lbl hinit hlbl, fun t ↦ ?_⟩
    rw [MemorySystem.MaximalHistory.stateAt_infinite, hcfg t]
  · push Not at hall
    have hex_none : ∃ t : ℕ, w t = none := by
      obtain ⟨t, ht⟩ := hall
      exact ⟨t, Option.not_isSome_iff_eq_none.mp ht⟩
    let k := Nat.find hex_none
    have hk_none : w k = none := Nat.find_spec hex_none
    have hk_pos : 0 < k := by
      by_contra h0k
      have hk0 : k = 0 := by omega
      rw [hk0, h0] at hk_none
      simp at hk_none
    let len := k - 1
    have hk_eq : len + 1 = k := by omega
    have hsome_le : ∀ i : Fin (len + 1), ∃ χ : Config N Q, w i.val = some χ := by
      intro i
      have hne : w i.val ≠ none := Nat.find_min hex_none (by omega)
      exact Option.ne_none_iff_exists'.mp hne
    choose cfg hcfg using hsome_le
    have hlbl_ex : ∀ i : Fin len, ∃ I : Finset N, M.Step (cfg i.castSucc) I (cfg i.succ) := by
      intro i
      have hs := hstep i.val
      have h1 := hcfg i.castSucc
      have h2 := hcfg i.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      rw [h1, h2] at hs
      rcases hs with ⟨I, _, hst⟩
      exact ⟨I, hst⟩
    choose lbl hlbl using hlbl_ex
    have hinit : cfg 0 = M.init := by
      have h1 := hcfg 0
      simp only [Fin.val_zero] at h1
      exact Option.some.inj (h1.symm.trans h0)
    have hdead : M.configLTS.IsTerminal (cfg ⟨len, Nat.lt_succ_self len⟩) := by
      have hs := hstep len
      have h1 := hcfg ⟨len, Nat.lt_succ_self len⟩
      have h2 : w (len + 1) = none := by rw [hk_eq, hk_none]
      simp only at h1
      rw [h1, h2] at hs
      exact hs
    have hnone_ge : ∀ t : ℕ, k ≤ t → w t = none := by
      intro t ht
      induction ht with
      | refl => exact hk_none
      | @step m _ ih =>
        have hs := hstep m
        rw [ih] at hs
        cases hm1 : w (m + 1) with
        | none => rfl
        | some χ => rw [hm1] at hs; exact absurd hs id
    refine ⟨.finite len cfg lbl hinit hlbl hdead, fun t ↦ ?_⟩
    by_cases ht : t ≤ len
    · rw [MemorySystem.MaximalHistory.stateAt_finite_of_le _ _ _ _ _ _ ht]
      exact (hcfg ⟨t, Nat.lt_succ_of_le ht⟩).symm
    · rw [MemorySystem.MaximalHistory.stateAt_finite_of_gt _ _ _ _ _ _ (by omega)]
      exact (hnone_ge t (by omega)).symm

end PadGraph

/-! ### Direct Hintikka tableau automaton for the counting temporal logic (Theorem 3) -/

section Tableau

variable {N Γ Q P V : Type*}
  [Fintype N] [DecidableEq N] [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]
  [DecidableEq P] [DecidableEq V]

/-- A closure atom for `φ₀`: a subformula `ψ ∈ φ₀.subformulas` together with an assignment
`σ : φ₀.allVars → N` of all variables appearing in `φ₀`. -/
abbrev ClosureAtom (φ₀ : Formula N Γ P V) :=
  { ψ : Formula N Γ P V // ψ ∈ φ₀.subformulas } × ({ x : V // x ∈ φ₀.allVars } → N)

/-- State space of the product tableau automaton for checking `M ⊨ φ₀`. -/
abbrev TableauState (_ : MemorySystem N Γ Q) (φ₀ : Formula N Γ P V) :=
  Option (Config N Q) × (ClosureAtom φ₀ → Bool)

/-- Evaluate a term `τ` whose free variables lie in `S` under a restricted assignment
`σ : S → N`. -/
def evalTermOn {S : Finset V} (σ : { x : V // x ∈ S } → N) :
    (τ : Term N V) → (τ.freeVars ⊆ S) → N
  | .agent i, _ => i
  | .var x, h => σ ⟨x, h (Finset.mem_singleton_self x)⟩

omit [Fintype N] [DecidableEq N] [DecidableEq V] in
/-- Agreement between `evalTermOn` and `Term.eval` for any total extension `η` of `σ`. -/
theorem evalTermOn_eq_eval {S : Finset V} (σ : { x : V // x ∈ S } → N) (η : V → N)
    (hagree : ∀ x (hx : x ∈ S), η x = σ ⟨x, hx⟩)
    (τ : Term N V) (hτ : τ.freeVars ⊆ S) :
    evalTermOn σ τ hτ = τ.eval η := by
  cases τ with
  | agent _ => rfl
  | var x => exact (hagree x (hτ (Finset.mem_singleton_self x))).symm

/-- Update a restricted assignment `σ : S → N` at `x ∈ S`. -/
def updateOn {S : Finset V} (σ : { x : V // x ∈ S } → N) (x : V) (hx : x ∈ S) (j : N) :
    { y : V // y ∈ S } → N :=
  Function.update σ ⟨x, hx⟩ j

/-- Local Hintikka consistency of a truth assignment `H : ClosureAtom φ₀ → Bool` at padded
configuration `opt : Option (Config N Q)`. -/
@[expose] def IsLocallyConsistent (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    [∀ q p, Decidable (val q p)] (φ₀ : Formula N Γ P V)
    (opt : Option (Config N Q)) (H : ClosureAtom φ₀ → Bool) : Prop :=
  match opt with
  | none => ∀ a : ClosureAtom φ₀, H a = false
  | some χ =>
    ∀ (f : { ψ : Formula N Γ P V // ψ ∈ φ₀.subformulas })
      (σ : { x : V // x ∈ φ₀.allVars } → N),
      match hψ : f.1 with
      | .eq τ₁ τ₂ =>
        have hsub : τ₁.freeVars ∪ τ₂.freeVars ⊆ φ₀.allVars := by
          have h := Formula.allVars_subset_of_mem_subformulas f.2
          rw [hψ] at h; exact h
        H (f, σ) = decide (evalTermOn σ τ₁ (Finset.subset_union_left.trans hsub) =
                           evalTermOn σ τ₂ (Finset.subset_union_right.trans hsub))
      | .mem τ I =>
        have hsub : τ.freeVars ⊆ φ₀.allVars := by
          have h := Formula.allVars_subset_of_mem_subformulas f.2
          rw [hψ] at h; exact h
        H (f, σ) = decide (evalTermOn σ τ hsub ∈ I)
      | .prop p τ =>
        have hsub : τ.freeVars ⊆ φ₀.allVars := by
          have h := Formula.allVars_subset_of_mem_subformulas f.2
          rw [hψ] at h; exact h
        H (f, σ) = decide (val (χ (evalTermOn σ τ hsub)) p)
      | .sig γ τ =>
        have hsub : τ.freeVars ⊆ φ₀.allVars := by
          have h := Formula.allVars_subset_of_mem_subformulas f.2
          rw [hψ] at h; exact h
        H (f, σ) = decide (M.signal (χ (evalTermOn σ τ hsub)) = γ)
      | .neg φ =>
        have hmem : φ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem f.2
            (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
        H (f, σ) = !H (⟨φ, hmem⟩, σ)
      | .or φ₁ φ₂ =>
        have hmem₁ : φ₁ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem f.2 (by
            rw [hψ]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ φ₁.self_mem_subformulas))
        have hmem₂ : φ₂ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem f.2 (by
            rw [hψ]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ φ₂.self_mem_subformulas))
        H (f, σ) = (H (⟨φ₁, hmem₁⟩, σ) || H (⟨φ₂, hmem₂⟩, σ))
      | .count x φ op k =>
        have hmem : φ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem f.2
            (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
        have hx : x ∈ φ₀.allVars := by
          have hsub := Formula.allVars_subset_of_mem_subformulas f.2
          rw [hψ] at hsub
          exact hsub (Finset.mem_insert_self x _)
        H (f, σ) = decide (op.eval
          (Finset.univ.filter fun j : N ↦ H (⟨φ, hmem⟩, updateOn σ x hx j) = true).card k)
      | .prev _ | .next _ | .past _ | .future _ => True

instance instDecidableIsLocallyConsistent (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    [∀ q p, Decidable (val q p)] (φ₀ : Formula N Γ P V)
    (opt : Option (Config N Q)) (H : ClosureAtom φ₀ → Bool) :
    Decidable (IsLocallyConsistent M val φ₀ opt H) := by
  dsimp only [IsLocallyConsistent]
  cases opt with
  | none => infer_instance
  | some χ =>
    refine @Fintype.decidableForallFintype _ _ (fun ⟨ψ, hψ⟩ ↦
      @Fintype.decidableForallFintype _ _ (fun σ ↦ ?_) _) _
    cases ψ <;> dsimp only <;> infer_instance

/-- Initial condition of the counterexample tableau automaton: at `t = 0` (`some M.init`),
all `prev` atoms are `false`, `past φ` equals `φ`, and `φ₀` is `false` for some assignment `σ₀`. -/
@[expose] def TableauInit (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    [∀ q p, Decidable (val q p)] (φ₀ : Formula N Γ P V)
    (st : TableauState M φ₀) : Prop :=
  st.1 = some M.init ∧
    IsLocallyConsistent M val φ₀ st.1 st.2 ∧
    (∃ σ₀ : { x : V // x ∈ φ₀.allVars } → N,
      st.2 (⟨φ₀, φ₀.self_mem_subformulas⟩, σ₀) = false) ∧
    (∀ (f : { ψ : Formula N Γ P V // ψ ∈ φ₀.subformulas })
       (σ : { x : V // x ∈ φ₀.allVars } → N),
      match hψ : f.1 with
      | .prev _ => st.2 (f, σ) = false
      | .past φ =>
        have hmem : φ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem f.2
            (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
        st.2 (f, σ) = st.2 (⟨φ, hmem⟩, σ)
      | _ => True)

instance instDecidableTableauInit (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    [∀ q p, Decidable (val q p)] (φ₀ : Formula N Γ P V) :
    DecidablePred (TableauInit M val φ₀) := by
  intro st
  dsimp only [TableauInit]
  have : Decidable (∀ (f : { ψ : Formula N Γ P V // ψ ∈ φ₀.subformulas })
      (σ : { x : V // x ∈ φ₀.allVars } → N),
      match hψ : f.1 with
      | .prev _ => st.2 (f, σ) = false
      | .past φ =>
        have hmem : φ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem f.2
            (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
        st.2 (f, σ) = st.2 (⟨φ, hmem⟩, σ)
      | _ => True) := by
    refine @Fintype.decidableForallFintype _ _ (fun ⟨ψ, hψ⟩ ↦
      @Fintype.decidableForallFintype _ _ (fun σ ↦ ?_) _) _
    cases ψ <;> dsimp only <;> infer_instance
  infer_instance

/-- Transition relation of the tableau product automaton encoding the one-step temporal laws for
`⊖`, `○`, `⬦⁻`, and `◇` across both continuing (`some → some`) and terminating (`some → none`)
steps. -/
@[expose] def TableauStep (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    [∀ q p, Decidable (val q p)] (φ₀ : Formula N Γ P V)
    (st₁ st₂ : TableauState M φ₀) : Prop :=
  PadStep M st₁.1 st₂.1 ∧
    IsLocallyConsistent M val φ₀ st₁.1 st₁.2 ∧
    IsLocallyConsistent M val φ₀ st₂.1 st₂.2 ∧
    match st₁.1, st₂.1 with
    | some _, some _ =>
      ∀ (f : { ψ : Formula N Γ P V // ψ ∈ φ₀.subformulas })
        (σ : { x : V // x ∈ φ₀.allVars } → N),
        match hψ : f.1 with
        | .prev φ =>
          have hmem : φ ∈ φ₀.subformulas :=
            Formula.subformulas_subset_of_mem f.2
              (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
          st₂.2 (f, σ) = st₁.2 (⟨φ, hmem⟩, σ)
        | .next φ =>
          have hmem : φ ∈ φ₀.subformulas :=
            Formula.subformulas_subset_of_mem f.2
              (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
          st₁.2 (f, σ) = st₂.2 (⟨φ, hmem⟩, σ)
        | .past φ =>
          have hmem : φ ∈ φ₀.subformulas :=
            Formula.subformulas_subset_of_mem f.2
              (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
          st₂.2 (f, σ) = (st₂.2 (⟨φ, hmem⟩, σ) || st₁.2 (f, σ))
        | .future φ =>
          have hmem : φ ∈ φ₀.subformulas :=
            Formula.subformulas_subset_of_mem f.2
              (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
          st₁.2 (f, σ) = (st₁.2 (⟨φ, hmem⟩, σ) || st₂.2 (f, σ))
        | _ => True
    | some _, none =>
      ∀ (f : { ψ : Formula N Γ P V // ψ ∈ φ₀.subformulas })
        (σ : { x : V // x ∈ φ₀.allVars } → N),
        match hψ : f.1 with
        | .next _ => st₁.2 (f, σ) = false
        | .future φ =>
          have hmem : φ ∈ φ₀.subformulas :=
            Formula.subformulas_subset_of_mem f.2
              (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
          st₁.2 (f, σ) = st₁.2 (⟨φ, hmem⟩, σ)
        | _ => True
    | none, _ => True

instance instDecidableTableauStep (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    [∀ q p, Decidable (val q p)] (φ₀ : Formula N Γ P V) :
    DecidableRel (TableauStep M val φ₀) := by
  intro st₁ st₂
  dsimp only [TableauStep]
  cases st₁.1 <;> cases st₂.1
  · dsimp only; infer_instance
  · dsimp only; infer_instance
  · dsimp only
    have : Decidable (∀ (f : { ψ : Formula N Γ P V // ψ ∈ φ₀.subformulas })
        (σ : { x : V // x ∈ φ₀.allVars } → N),
        match hψ : f.1 with
        | .next _ => st₁.2 (f, σ) = false
        | .future φ =>
          have hmem : φ ∈ φ₀.subformulas :=
            Formula.subformulas_subset_of_mem f.2
              (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
          st₁.2 (f, σ) = st₁.2 (⟨φ, hmem⟩, σ)
        | _ => True) := by
      refine @Fintype.decidableForallFintype _ _ (fun ⟨ψ, hψ⟩ ↦
        @Fintype.decidableForallFintype _ _ (fun σ ↦ ?_) _) _
      cases ψ <;> dsimp only <;> infer_instance
    infer_instance
  · dsimp only
    have : Decidable (∀ (f : { ψ : Formula N Γ P V // ψ ∈ φ₀.subformulas })
        (σ : { x : V // x ∈ φ₀.allVars } → N),
        match hψ : f.1 with
        | .prev φ =>
          have hmem : φ ∈ φ₀.subformulas :=
            Formula.subformulas_subset_of_mem f.2
              (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
          st₂.2 (f, σ) = st₁.2 (⟨φ, hmem⟩, σ)
        | .next φ =>
          have hmem : φ ∈ φ₀.subformulas :=
            Formula.subformulas_subset_of_mem f.2
              (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
          st₁.2 (f, σ) = st₂.2 (⟨φ, hmem⟩, σ)
        | .past φ =>
          have hmem : φ ∈ φ₀.subformulas :=
            Formula.subformulas_subset_of_mem f.2
              (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
          st₂.2 (f, σ) = (st₂.2 (⟨φ, hmem⟩, σ) || st₁.2 (f, σ))
        | .future φ =>
          have hmem : φ ∈ φ₀.subformulas :=
            Formula.subformulas_subset_of_mem f.2
              (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
          st₁.2 (f, σ) = (st₁.2 (⟨φ, hmem⟩, σ) || st₂.2 (f, σ))
        | _ => True) := by
      refine @Fintype.decidableForallFintype _ _ (fun ⟨ψ, hψ⟩ ↦
        @Fintype.decidableForallFintype _ _ (fun σ ↦ ?_) _) _
      cases ψ <;> dsimp only <;> infer_instance
    infer_instance

/-- Generalized Büchi acceptance family ensuring every `◇ φ` eventuality is fulfilled. -/
@[expose] def TableauAcc (M : MemorySystem N Γ Q) (φ₀ : Formula N Γ P V)
    (a : ClosureAtom φ₀) (st : TableauState M φ₀) : Prop :=
  match hψ : a.1.1 with
  | .future φ =>
    have hmem : φ ∈ φ₀.subformulas :=
      Formula.subformulas_subset_of_mem a.1.2
        (by rw [hψ]; exact Finset.mem_insert_of_mem φ.self_mem_subformulas)
    st.2 a = false ∨ st.2 (⟨φ, hmem⟩, a.2) = true
  | _ => True

instance instDecidableTableauAcc (M : MemorySystem N Γ Q) (φ₀ : Formula N Γ P V)
    (a : ClosureAtom φ₀) : DecidablePred (TableauAcc M φ₀ a) := by
  intro st
  rcases a with ⟨⟨ψ, hψ⟩, σ⟩
  cases ψ <;> dsimp only [TableauAcc] <;> infer_instance

/-- Every memory system has a nonempty agent set `N`. -/
private theorem nonempty_agents (M : MemorySystem N Γ Q) : Nonempty N := by
  obtain ⟨I, hI⟩ := M.neighbourhoods_nonempty
  obtain ⟨i, _⟩ := M.mem_neighbourhoods_nonempty I hI
  exact ⟨i⟩

/-- **Tableau Soundness and Completeness**: `M ⊭ φ₀` if and only if the counterexample tableau
product automaton has an accepting infinite run. -/
theorem not_modelSatisfies_iff_hasTableauRun (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    [∀ q p, Decidable (val q p)] (φ₀ : Formula N Γ P V) :
    ¬ ModelSatisfies M val φ₀ ↔
      HasAcceptingRun (TableauInit M val φ₀) (TableauStep M val φ₀) (TableauAcc M φ₀) := by
  classical
  have hN : Nonempty N := nonempty_agents M
  obtain ⟨i₀⟩ := hN
  let extend : ({ x : V // x ∈ φ₀.allVars } → N) → (V → N) :=
    fun σ v ↦ if hv : v ∈ φ₀.allVars then σ ⟨v, hv⟩ else i₀
  have hextend_eq : ∀ (σ : { x : V // x ∈ φ₀.allVars } → N) (x : V) (hx : x ∈ φ₀.allVars),
      extend σ x = σ ⟨x, hx⟩ := by
    intro σ x hx
    simp [extend, hx]
  have hextend_update : ∀ (σ : { x : V // x ∈ φ₀.allVars } → N) (x : V) (hx : x ∈ φ₀.allVars)
      (j : N),
      ∀ y ∈ φ₀.allVars, extend (updateOn σ x hx j) y = Function.update (extend σ) x j y := by
    intro σ x hx j y hy
    by_cases hyx : y = x
    · subst hyx
      simp [extend, updateOn, hx]
    · simp only [extend, hy, ↓reduceDIte, Function.update_of_ne hyx, updateOn]
      have hne : (⟨y, hy⟩ : { z : V // z ∈ φ₀.allVars }) ≠ ⟨x, hx⟩ := by
        intro h; exact hyx (congrArg Subtype.val h)
      rw [Function.update_of_ne hne]
  constructor
  · intro hnot
    rw [modelSatisfies_iff] at hnot
    push Not at hnot
    obtain ⟨ρ, η, hnsat⟩ := hnot
    let H : ℕ → ClosureAtom φ₀ → Bool := fun t a ↦
      if (ρ.stateAt t).isSome then decide (Sat M val (extend a.2) ρ t a.1.1) else false
    let f : ℕ → TableauState M φ₀ := fun t ↦ (ρ.stateAt t, H t)
    have hloc : ∀ t : ℕ, IsLocallyConsistent M val φ₀ (ρ.stateAt t) (H t) := by
      intro t
      cases hst : ρ.stateAt t with
      | none =>
        intro a
        simp [H, hst]
      | some χ =>
        intro ⟨ψ, hψ⟩ σ
        have hsome : (ρ.stateAt t).isSome = true := by simp [hst]
        cases ψ with
        | eq τ₁ τ₂ =>
          dsimp only
          apply Bool.eq_iff_iff.mpr
          simp only [H, hsome, ↓reduceIte, decide_eq_true_eq]
          rw [sat_eq]
          rw [evalTermOn_eq_eval σ (extend σ) (hextend_eq σ),
              evalTermOn_eq_eval σ (extend σ) (hextend_eq σ)]
        | mem τ I =>
          dsimp only
          apply Bool.eq_iff_iff.mpr
          simp only [H, hsome, ↓reduceIte, decide_eq_true_eq]
          rw [sat_mem]
          rw [evalTermOn_eq_eval σ (extend σ) (hextend_eq σ)]
        | prop p τ =>
          dsimp only
          apply Bool.eq_iff_iff.mpr
          simp only [H, hsome, ↓reduceIte, decide_eq_true_eq]
          rw [sat_prop_of_stateAt hst]
          rw [evalTermOn_eq_eval σ (extend σ) (hextend_eq σ)]
        | sig γ τ =>
          dsimp only
          apply Bool.eq_iff_iff.mpr
          simp only [H, hsome, ↓reduceIte, decide_eq_true_eq]
          rw [sat_sig_of_stateAt hst]
          rw [evalTermOn_eq_eval σ (extend σ) (hextend_eq σ)]
        | neg φ =>
          dsimp only
          apply Bool.eq_iff_iff.mpr
          simp only [H, hsome, ↓reduceIte, Bool.not_eq_true', decide_eq_true_eq,
            decide_eq_false_iff_not]
          rw [sat_neg]
        | or φ₁ φ₂ =>
          dsimp only
          apply Bool.eq_iff_iff.mpr
          simp only [H, hsome, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
          rw [sat_or]
        | prev _ | next _ | past _ | future _ => trivial
        | count x φ op k =>
          dsimp only
          apply Bool.eq_iff_iff.mpr
          simp only [H, hsome, ↓reduceIte, decide_eq_true_eq]
          rw [sat_count]
          have hx : x ∈ φ₀.allVars :=
            Formula.allVars_subset_of_mem_subformulas hψ (Finset.mem_insert_self x _)
          have hfilt :
              (Finset.univ.filter fun j : N ↦ Sat M val (Function.update (extend σ) x j) ρ t φ) =
              (Finset.univ.filter fun j : N ↦
                Sat M val (extend (updateOn σ x hx j)) ρ t φ) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hsub : φ.freeVars ⊆ φ₀.allVars := by
              have hmem : φ ∈ φ₀.subformulas :=
                Formula.subformulas_subset_of_mem hψ
                  (Finset.mem_insert_of_mem φ.self_mem_subformulas)
              exact (Formula.freeVars_subset_allVars φ).trans
                (Formula.allVars_subset_of_mem_subformulas hmem)
            exact (sat_congr_freeVars M val ρ φ fun y hy ↦
              hextend_update σ x hx j y (hsub hy)).symm
          rw [hfilt]
    refine ⟨f, ?_, ?_, ?_⟩
    · -- Initial condition
      refine ⟨ρ.stateAt_zero, hloc 0, ?_, ?_⟩
      · let σ₀ : { x : V // x ∈ φ₀.allVars } → N := fun x ↦ η x.1
        refine ⟨σ₀, ?_⟩
        simp only [f, H, ρ.stateAt_zero, Option.isSome_some, ↓reduceIte, decide_eq_false_iff_not]
        intro hsat
        apply hnsat
        exact (sat_congr_freeVars M val ρ φ₀ fun x hx ↦
          hextend_eq σ₀ x (Formula.freeVars_subset_allVars φ₀ hx)).mp hsat
      · intro ⟨ψ, hψ⟩ σ
        cases ψ with
        | prev φ =>
          dsimp only [f, H]
          simp [ρ.stateAt_zero, sat_prev]
        | past φ =>
          dsimp only [f, H]
          simp [ρ.stateAt_zero, sat_past]
        | _ => trivial
    · -- Step condition
      intro t
      refine ⟨padStep_stateAt M ρ t, hloc t, hloc (t + 1), ?_⟩
      dsimp only [f]
      cases h1 : ρ.stateAt t with
      | none => trivial
      | some χ₁ =>
        cases h2 : ρ.stateAt (t + 1) with
        | none =>
          intro ⟨ψ, hψ⟩ σ
          cases ψ with
          | next φ =>
            dsimp only [f, H]
            simp [h1, sat_next, MemorySystem.MaximalHistory.not_validIdx_of_stateAt_eq_none h2]
          | future φ =>
            dsimp only [f, H]
            apply Bool.eq_iff_iff.mpr
            simp only [h1, Option.isSome_some, ↓reduceIte, decide_eq_true_eq]
            rw [sat_future]
            constructor
            · rintro ⟨l, htl, hvl, hsat⟩
              have hleq : l = t := by
                by_contra hne
                have hge : t + 1 ≤ l := by omega
                have hv1 := ρ.validIdx_of_le hge hvl
                exact MemorySystem.MaximalHistory.not_validIdx_of_stateAt_eq_none h2 hv1
              subst hleq
              exact hsat
            · intro hsat
              exact ⟨t, le_rfl, MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some h1, hsat⟩
          | _ => trivial
        | some χ₂ =>
          intro ⟨ψ, hψ⟩ σ
          cases ψ with
          | prev φ =>
            dsimp only [f, H]
            simp [h1, h2, sat_prev]
          | next φ =>
            dsimp only [f, H]
            simp [h1, h2, sat_next, MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some h2]
          | past φ =>
            dsimp only [f, H]
            apply Bool.eq_iff_iff.mpr
            simp only [h1, h2, Option.isSome_some, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            rw [sat_past, sat_past]
            constructor
            · rintro ⟨l, hlt, hsat⟩
              by_cases hleq : l = t + 1
              · left; subst hleq; exact hsat
              · right; exact ⟨l, by omega, hsat⟩
            · rintro (hsat | ⟨l, hlt, hsat⟩)
              · exact ⟨t + 1, le_rfl, hsat⟩
              · exact ⟨l, by omega, hsat⟩
          | future φ =>
            dsimp only [f, H]
            apply Bool.eq_iff_iff.mpr
            simp only [h1, h2, Option.isSome_some, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            rw [sat_future, sat_future]
            constructor
            · rintro ⟨l, htl, hvl, hsat⟩
              by_cases hleq : l = t
              · left; subst hleq; exact hsat
              · right; exact ⟨l, by omega, hvl, hsat⟩
            · rintro (hsat | ⟨l, htl, hvl, hsat⟩)
              · exact ⟨t, le_rfl, MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some h1, hsat⟩
              · exact ⟨l, by omega, hvl, hsat⟩
          | _ => trivial
    · -- Generalized Büchi acceptance condition
      intro ⟨⟨ψ, hψ⟩, σ⟩ N0
      cases ψ with
      | future φ =>
        dsimp only [TableauAcc]
        by_cases hex : ∃ t ≥ N0, H t (⟨.future φ, hψ⟩, σ) = false
        · obtain ⟨t, ht, hfalse⟩ := hex
          exact ⟨t, ht, Or.inl hfalse⟩
        · push Not at hex
          have htrue : H N0 (⟨.future φ, hψ⟩, σ) = true :=
            Bool.eq_true_of_not_eq_false (hex N0 le_rfl)
          simp only [H] at htrue
          split_ifs at htrue with hsome
          rw [decide_eq_true_eq] at htrue
          obtain ⟨l, hlge, hvl, hsat⟩ := htrue
          refine ⟨l, hlge, Or.inr ?_⟩
          have hlsome : (ρ.stateAt l).isSome = true := hvl
          simp only [f, H, hlsome, ↓reduceIte, decide_eq_true_eq]
          exact hsat
      | _ =>
        exact ⟨N0, le_rfl, trivial⟩
  · -- Soundness: accepting tableau run yields a counterexample maximal history.
    rintro ⟨f, hinit, hstep, hacc⟩
    obtain ⟨h0, hloc0, ⟨σ₀, hfalse0⟩, hinit_past⟩ := hinit
    obtain ⟨ρ, hρ⟩ := exists_maximalHistory_of_padRun M (fun t ↦ (f t).1) h0
      (fun t ↦ (hstep t).1)
    -- Main induction: for all `ψ ∈ φ₀.subformulas`, valid `t`, and `σ`, `H_t (ψ, σ) ↔ Sat ... ψ`.
    have htruth : ∀ (ψ : Formula N Γ P V) (hψ : ψ ∈ φ₀.subformulas)
        (t : ℕ) (χ : Config N Q), (f t).1 = some χ →
        ∀ (σ : { x : V // x ∈ φ₀.allVars } → N),
          (f t).2 (⟨ψ, hψ⟩, σ) = true ↔ Sat M val (extend σ) ρ t ψ := by
      intro ψ
      induction ψ with
      | eq τ₁ τ₂ =>
        intro hψ t χ hft σ
        have hl := (hstep t).2.1
        rw [hft] at hl
        have hloc_eq := hl ⟨.eq τ₁ τ₂, hψ⟩ σ
        dsimp only at hloc_eq
        rw [hloc_eq, decide_eq_true_eq, sat_eq]
        rw [evalTermOn_eq_eval σ (extend σ) (hextend_eq σ),
            evalTermOn_eq_eval σ (extend σ) (hextend_eq σ)]
      | mem τ I =>
        intro hψ t χ hft σ
        have hl := (hstep t).2.1
        rw [hft] at hl
        have hloc_eq := hl ⟨.mem τ I, hψ⟩ σ
        dsimp only at hloc_eq
        rw [hloc_eq, decide_eq_true_eq, sat_mem]
        rw [evalTermOn_eq_eval σ (extend σ) (hextend_eq σ)]
      | prop p τ =>
        intro hψ t χ hft σ
        have hl := (hstep t).2.1
        rw [hft] at hl
        have hloc_eq := hl ⟨.prop p τ, hψ⟩ σ
        dsimp only at hloc_eq
        rw [hloc_eq, decide_eq_true_eq, sat_prop_of_stateAt ((hρ t).trans hft)]
        rw [evalTermOn_eq_eval σ (extend σ) (hextend_eq σ)]
      | sig γ τ =>
        intro hψ t χ hft σ
        have hl := (hstep t).2.1
        rw [hft] at hl
        have hloc_eq := hl ⟨.sig γ τ, hψ⟩ σ
        dsimp only at hloc_eq
        rw [hloc_eq, decide_eq_true_eq, sat_sig_of_stateAt ((hρ t).trans hft)]
        rw [evalTermOn_eq_eval σ (extend σ) (hextend_eq σ)]
      | neg φ ih =>
        intro hψ t χ hft σ
        have hl := (hstep t).2.1
        rw [hft] at hl
        have hloc_eq := hl ⟨.neg φ, hψ⟩ σ
        dsimp only at hloc_eq
        have hmem : φ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem hψ
            (Finset.mem_insert_of_mem φ.self_mem_subformulas)
        rw [hloc_eq, Bool.not_eq_true', Bool.eq_false_iff]
        exact not_congr (ih hmem t χ hft σ)
      | or φ₁ φ₂ ih₁ ih₂ =>
        intro hψ t χ hft σ
        have hl := (hstep t).2.1
        rw [hft] at hl
        have hloc_eq := hl ⟨.or φ₁ φ₂, hψ⟩ σ
        dsimp only at hloc_eq
        have hmem₁ : φ₁ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem hψ
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ φ₁.self_mem_subformulas))
        have hmem₂ : φ₂ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem hψ
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ φ₂.self_mem_subformulas))
        rw [hloc_eq, Bool.or_eq_true]
        exact or_congr (ih₁ hmem₁ t χ hft σ) (ih₂ hmem₂ t χ hft σ)
      | prev φ ih =>
        intro hψ t χ hft σ
        have hmem : φ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem hψ
            (Finset.mem_insert_of_mem φ.self_mem_subformulas)
        cases t with
        | zero =>
          have hp0 := hinit_past ⟨.prev φ, hψ⟩ σ
          dsimp only at hp0
          simp [hp0, sat_prev]
        | succ t =>
          have hvt : ρ.validIdx t := ρ.validIdx_of_le (Nat.le_succ t)
            (MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some ((hρ (t + 1)).trans hft))
          rcases Option.isSome_iff_exists.mp hvt with ⟨χp, hχp⟩
          rw [hρ t] at hχp
          have hst := (hstep t).2.2.2
          rw [hχp, hft] at hst
          have hprev_eq := hst ⟨.prev φ, hψ⟩ σ
          dsimp only at hprev_eq
          rw [hprev_eq, ih hmem t χp hχp σ]
          simp [sat_prev]
      | next φ ih =>
        intro hψ t χ hft σ
        have hmem : φ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem hψ
            (Finset.mem_insert_of_mem φ.self_mem_subformulas)
        have hst := (hstep t).2.2.2
        cases hft1 : (f (t + 1)).1 with
        | none =>
          rw [hft, hft1] at hst
          have hn := hst ⟨.next φ, hψ⟩ σ
          dsimp only at hn
          simp [hn, sat_next,
            MemorySystem.MaximalHistory.not_validIdx_of_stateAt_eq_none ((hρ (t + 1)).trans hft1)]
        | some χ₂ =>
          rw [hft, hft1] at hst
          have hn := hst ⟨.next φ, hψ⟩ σ
          dsimp only at hn
          rw [hn, ih hmem (t + 1) χ₂ hft1 σ]
          simp [sat_next,
            MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some ((hρ (t + 1)).trans hft1)]
      | past φ ih =>
        intro hψ t χ hft σ
        have hmem : φ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem hψ
            (Finset.mem_insert_of_mem φ.self_mem_subformulas)
        induction t generalizing χ with
        | zero =>
          have hp0 := hinit_past ⟨.past φ, hψ⟩ σ
          dsimp only at hp0
          rw [hp0, ih hmem 0 χ hft σ]
          simp [sat_past]
        | succ t iht =>
          have hvt : ρ.validIdx t := ρ.validIdx_of_le (Nat.le_succ t)
            (MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some ((hρ (t + 1)).trans hft))
          rcases Option.isSome_iff_exists.mp hvt with ⟨χp, hχp⟩
          rw [hρ t] at hχp
          have hst := (hstep t).2.2.2
          rw [hχp, hft] at hst
          have hp_eq := hst ⟨.past φ, hψ⟩ σ
          dsimp only at hp_eq
          have hprev : (f t).2 (⟨.past φ, hψ⟩, σ) = true ↔ Sat M val (extend σ) ρ t (.past φ) :=
            iht χp hχp
          rw [hp_eq, Bool.or_eq_true, ih hmem (t + 1) χ hft σ, hprev, sat_past, sat_past]
          constructor
          · rintro (hsat | ⟨l, hlt, hsat⟩)
            · exact ⟨t + 1, le_rfl, hsat⟩
            · exact ⟨l, by omega, hsat⟩
          · rintro ⟨l, hlt, hsat⟩
            by_cases hleq : l = t + 1
            · left; subst hleq; exact hsat
            · right; exact ⟨l, by omega, hsat⟩
      | future φ ih =>
        intro hψ t χ hft σ
        have hmem : φ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem hψ
            (Finset.mem_insert_of_mem φ.self_mem_subformulas)
        constructor
        · intro htrue
          obtain ⟨m, hmt, hmacc⟩ := hacc (⟨.future φ, hψ⟩, σ) t
          dsimp only [TableauAcc] at hmacc
          -- Take the least `m' ≥ t` where the acceptance condition holds.
          have hex : ∃ d : ℕ, (f (t + d)).2 (⟨.future φ, hψ⟩, σ) = false ∨
              (f (t + d)).2 (⟨φ, hmem⟩, σ) = true :=
            ⟨m - t, by rwa [Nat.add_sub_of_le hmt]⟩
          let d := Nat.find hex
          have hd_spec := Nat.find_spec hex
          -- Induct on `j ≤ d`: `(f (t + j)).1.isSome` and `(f (t + j)).2 (.future φ) = true`.
          have hprop : ∀ j ≤ d,
              (f (t + j)).1.isSome ∧ (f (t + j)).2 (⟨.future φ, hψ⟩, σ) = true := by
            intro j hj
            induction j with
            | zero => exact ⟨by simp [hft], htrue⟩
            | succ j ihj =>
              obtain ⟨hjsome, hjtrue⟩ := ihj (by omega)
              have hjnot : ¬ ((f (t + j)).2 (⟨.future φ, hψ⟩, σ) = false ∨
                  (f (t + j)).2 (⟨φ, hmem⟩, σ) = true) :=
                Nat.find_min hex (by omega)
              push Not at hjnot
              have hjφ_false : (f (t + j)).2 (⟨φ, hmem⟩, σ) = false :=
                Bool.eq_false_iff.mpr hjnot.2
              rcases Option.isSome_iff_exists.mp hjsome with ⟨χj, hχj⟩
              have hst := (hstep (t + j)).2.2.2
              cases hnext : (f (t + j + 1)).1 with
              | none =>
                rw [hχj, hnext] at hst
                have heq := hst ⟨.future φ, hψ⟩ σ
                dsimp only at heq
                rw [hjtrue, hjφ_false] at heq
                simp at heq
              | some χnext =>
                rw [hχj, hnext] at hst
                have heq := hst ⟨.future φ, hψ⟩ σ
                dsimp only at heq
                rw [hjtrue, hjφ_false, Bool.false_or] at heq
                exact ⟨by simp, heq.symm⟩
          obtain ⟨hdsome, hdtrue⟩ := hprop d le_rfl
          rcases Option.isSome_iff_exists.mp hdsome with ⟨χd, hχd⟩
          have hdφ : (f (t + d)).2 (⟨φ, hmem⟩, σ) = true := by
            rcases hd_spec with hfalse | htr
            · rw [hdtrue] at hfalse; simp at hfalse
            · exact htr
          exact ⟨t + d, Nat.le_add_right t d,
            MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some ((hρ (t + d)).trans hχd),
            (ih hmem (t + d) χd hχd σ).mp hdφ⟩
        · rintro ⟨l, htl, hvl, hsat⟩
          -- Induct backwards on `l - t`.
          suffices hback : ∀ (d : ℕ) (k : ℕ) (χk : Config N Q), (f k).1 = some χk →
              ρ.validIdx (k + d) → Sat M val (extend σ) ρ (k + d) φ →
              (f k).2 (⟨.future φ, hψ⟩, σ) = true by
            have := hback (l - t) t χ hft (by rwa [Nat.add_sub_of_le htl])
              (by rwa [Nat.add_sub_of_le htl])
            exact this
          intro d
          induction d with
          | zero =>
            intro k χk hfk _ hsatk
            have hφtrue : (f k).2 (⟨φ, hmem⟩, σ) = true := (ih hmem k χk hfk σ).mpr hsatk
            have hst := (hstep k).2.2.2
            cases hfk1 : (f (k + 1)).1 with
            | none =>
              rw [hfk, hfk1] at hst
              have heq := hst ⟨.future φ, hψ⟩ σ
              dsimp only at heq
              rw [heq, hφtrue]
            | some χk1 =>
              rw [hfk, hfk1] at hst
              have heq := hst ⟨.future φ, hψ⟩ σ
              dsimp only at heq
              rw [heq, hφtrue, Bool.true_or]
          | succ d ihd =>
            intro k χk hfk hvkd hsatkd
            have hv1 : ρ.validIdx (k + 1) := ρ.validIdx_of_le (by omega) hvkd
            rcases Option.isSome_iff_exists.mp hv1 with ⟨χk1, hfk1⟩
            rw [hρ (k + 1)] at hfk1
            have hnext_true : (f (k + 1)).2 (⟨.future φ, hψ⟩, σ) = true :=
              ihd (k + 1) χk1 hfk1 (by rwa [Nat.add_right_comm]) (by rwa [Nat.add_right_comm])
            have hst := (hstep k).2.2.2
            rw [hfk, hfk1] at hst
            have heq := hst ⟨.future φ, hψ⟩ σ
            dsimp only at heq
            rw [heq, hnext_true, Bool.or_true]
      | count x φ op k ih =>
        intro hψ t χ hft σ
        have hl := (hstep t).2.1
        rw [hft] at hl
        have hloc_eq := hl ⟨.count x φ op k, hψ⟩ σ
        dsimp only at hloc_eq
        have hmem : φ ∈ φ₀.subformulas :=
          Formula.subformulas_subset_of_mem hψ
            (Finset.mem_insert_of_mem φ.self_mem_subformulas)
        have hx : x ∈ φ₀.allVars := by
          have hsub := Formula.allVars_subset_of_mem_subformulas hψ
          exact hsub (Finset.mem_insert_self x _)
        rw [hloc_eq, decide_eq_true_eq, sat_count]
        have hfilt :
            (Finset.univ.filter fun j : N ↦ (f t).2 (⟨φ, hmem⟩, updateOn σ x hx j) = true) =
            (Finset.univ.filter fun j : N ↦ Sat M val (Function.update (extend σ) x j) ρ t φ) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ih hmem t χ hft (updateOn σ x hx j)]
          have hsub : φ.freeVars ⊆ φ₀.allVars :=
            (Formula.freeVars_subset_allVars φ).trans
              (Formula.allVars_subset_of_mem_subformulas hmem)
          exact sat_congr_freeVars M val ρ φ fun y hy ↦ hextend_update σ x hx j y (hsub hy)
        rw [hfilt]
    intro hmod
    have hsat0 : Sat M val (extend σ₀) ρ 0 φ₀ := hmod ρ (extend σ₀)
    have htrue0 := (htruth φ₀ φ₀.self_mem_subformulas 0 M.init h0 σ₀).mpr hsat0
    rw [hfalse0] at htrue0
    simp at htrue0

/-- **Theorem 3 (`main.tex:793–796`, Decidability)**: The model checking problem `M ⊨ φ₀` for
the full counting temporal logic is constructively decidable. -/
instance decidableModelSatisfies (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    [∀ q p, Decidable (val q p)] (φ₀ : Formula N Γ P V) :
    Decidable (ModelSatisfies M val φ₀) :=
  decidable_of_iff (¬ HasAcceptingRun (TableauInit M val φ₀) (TableauStep M val φ₀)
      (TableauAcc M φ₀))
    (by
      rw [← not_modelSatisfies_iff_hasTableauRun]
      exact not_not)

/-- **Theorem 3 Quantitative State-Space Bound (Quantifier-Free Sentences)**:
When `φ₀` is a quantifier-free sentence, the product tableau automaton has at most
`(|Q|^{|N|} + 1) · 2^{|φ₀|}` states — linear in the configuration graph size `|G_M| = |Q|^{|N|}`
and singly exponential in `φ₀.size`. -/
theorem card_tableauState_of_qf_sentence (M : MemorySystem N Γ Q) {φ₀ : Formula N Γ P V}
    (hqf : φ₀.IsQuantifierFree) (hsent : φ₀.IsSentence) :
    Fintype.card (TableauState M φ₀) ≤ (Fintype.card (Config N Q) + 1) * 2 ^ φ₀.size := by
  have hall : φ₀.allVars = ∅ := Formula.allVars_eq_empty_of_qf_sentence hqf hsent
  have hcard_assign : Fintype.card ({ x : V // x ∈ φ₀.allVars } → N) = 1 := by
    rw [Fintype.card_fun, Fintype.card_coe, hall, Finset.card_empty, pow_zero]
  have hcard_cl : Fintype.card (ClosureAtom φ₀) = φ₀.subformulas.card := by
    rw [Fintype.card_prod, Fintype.card_coe, hcard_assign, mul_one]
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun (α := ClosureAtom φ₀),
    Fintype.card_bool, hcard_cl]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) φ₀.card_subformulas_le_size)

end Tableau

end Papers.arxiv_2106_11505
