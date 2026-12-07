module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Cadilhac, Guillermo A. Pérez,
   "Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability",
   arXiv:2204.06079, https://arxiv.org/abs/2204.06079. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06079.SafraStepInvariants
public import Papers.arxiv_2204_06079.RabinToParity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Safra Determinization Correctness (`SafraTree` → Deterministic Rabin & Parity Automata)

Proves the correctness of Safra's Büchi determinization construction on top of
`PaperLib.Computability.Automata.SafraTree` and converts the resulting deterministic Rabin
acceptance into deterministic parity automata (`safraDPA` and complement `nbaComplementDPA`) via
`iarDPA`: for any finite state space `Q`, transition map `succ : α → Q → Finset Q`, initial set
`Q_in : Finset Q`, and accepting set `accept : Finset Q`, an infinite word `w : ℕ → α` has an
accepting Büchi run iff `safraDPA succ Q_in accept` accepts `w`.

All proofs in this module use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06079

open Computability

/-! ## Soundness and Completeness of `safraRun` -/

private theorem finite_run_from_tree_sound {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α) :
    ∀ (t : ℕ) (q : Q), q ∈ (safraRun succ Q_in accept w t).labelOf 1 →
      ∃ ρ : Fin (t + 1) → Q, ρ 0 ∈ Q_in ∧ ρ ⟨t, Nat.lt_succ_self t⟩ = q ∧
        ∀ (i : ℕ) (hi : i < t),
          ρ ⟨i + 1, Nat.succ_lt_succ hi⟩ ∈ succ (w i) (ρ ⟨i, Nat.lt_succ_of_lt hi⟩) := by
  intro t
  induction t with
  | zero =>
    intro q hq
    rw [safraRun_zero, labelOf_tree_eq, SafraTree.init_def] at hq
    by_cases hne : Q_in.Nonempty
    · simp only [hne, ↓reduceIte] at hq
      have hnode : nodeOf? ({ name := 1, label := Q_in, marked := false, children := [] } :
          SafraNode Q) 1 =
          some { name := 1, label := Q_in, marked := false, children := [] } :=
        nodeOf?_self _
      rw [hnode] at hq
      dsimp only at hq
      exact ⟨fun _ ↦ q, hq, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    · simp [hne] at hq
  | succ t ih =>
    intro q hq
    have hprev_ne : (safraRun succ Q_in accept w t).containsName 1 = true := by
      rw [containsName_tree_eq]
      cases hrt : (safraRun succ Q_in accept w t).root? with
      | none =>
        rw [safraRun_succ, SafraTree.labelOf_def] at hq
        have heq : ((safraRun succ Q_in accept w t).step (succ (w t)) accept).root? = none := by
          simp [SafraTree.root?_step, hrt]
        simp [heq] at hq
      | some rt =>
        have hnode : nodeOf? rt 1 = some rt := by
          rw [← safraRun_root_name_one succ Q_in accept w t rt hrt, nodeOf?_self]
        dsimp only; rw [hnode]; rfl
    have hcur_ne : ((safraRun succ Q_in accept w t).step (succ (w t)) accept).containsName 1 =
        true := by
      rw [containsName_tree_eq]
      cases hrt' : ((safraRun succ Q_in accept w t).step (succ (w t)) accept).root? with
      | none =>
        rw [safraRun_succ, SafraTree.labelOf_def, hrt'] at hq; simp at hq
      | some rt' =>
        have hr1' : rt'.name = 1 :=
          safraRun_root_name_one succ Q_in accept w (t + 1) rt'
            ((safraRun_succ succ Q_in accept w t).symm ▸ hrt')
        have hnode : nodeOf? rt' 1 = some rt' := by rw [← hr1', nodeOf?_self]
        dsimp only; rw [hnode]; rfl
    have hsub := (safraTree_step_surviving_node (succ (w t)) accept
      (safraRun succ Q_in accept w t) hprev_ne hcur_ne).1
    have hq' := hsub (by simpa [safraRun_succ] using hq)
    rw [Finset.mem_biUnion] at hq'
    rcases hq' with ⟨p, hp, hqp⟩
    obtain ⟨ρ, hρ0, hρt, hρstep⟩ := ih p hp
    refine ⟨fun i ↦ if hi : i.1 ≤ t then ρ ⟨i.1, Nat.lt_succ_of_le hi⟩ else q, ?_, ?_, ?_⟩
    · simpa using hρ0
    · simp
    · intro i hi
      by_cases hit : i < t
      · have hle1 : i ≤ t := le_of_lt hit
        have hle2 : i + 1 ≤ t := hit
        simp only [hle1, ↓reduceDIte, hle2]
        exact hρstep i hit
      · have heq : i = t := by omega
        subst heq
        simp only [le_rfl, ↓reduceDIte, show ¬ (i + 1 ≤ i) from by omega]
        simpa [hρt] using hqp

private theorem safraRun_sound_segment {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α)
    {j t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    (hpres : ∀ t, t₁ ≤ t → t ≤ t₂ → (safraRun succ Q_in accept w t).containsName j = true)
    (hm1 : (safraRun succ Q_in accept w t₁).isMarked j = true)
    (hm2 : (safraRun succ Q_in accept w t₂).isMarked j = true)
    {q : Q} (hq : q ∈ (safraRun succ Q_in accept w t₂).labelOf j) :
    ∃ (p : Q) (ρ : Fin (t₂ - t₁ + 1) → Q),
      p ∈ (safraRun succ Q_in accept w t₁).labelOf j ∧
      ρ 0 = p ∧ ρ ⟨t₂ - t₁, Nat.lt_succ_self _⟩ = q ∧
      (∀ (i : ℕ) (hi : i < t₂ - t₁),
        ρ ⟨i + 1, Nat.succ_lt_succ hi⟩ ∈ succ (w (t₁ + i)) (ρ ⟨i, Nat.lt_succ_of_lt hi⟩)) ∧
      ∃ (s : ℕ) (hs : s < t₂ - t₁), ρ ⟨s, Nat.lt_succ_of_lt hs⟩ ∈ accept := by
  have hreach : ∀ d : ℕ, t₁ + d ≤ t₂ →
      (∀ q' ∈ (safraRun succ Q_in accept w (t₁ + d)).labelOf j,
        ∃ (p : Q) (ρ : Fin (d + 1) → Q),
          p ∈ (safraRun succ Q_in accept w t₁).labelOf j ∧
          ρ 0 = p ∧ ρ ⟨d, Nat.lt_succ_self d⟩ = q' ∧
          ∀ (i : ℕ) (hi : i < d),
            ρ ⟨i + 1, Nat.succ_lt_succ hi⟩ ∈ succ (w (t₁ + i)) (ρ ⟨i, Nat.lt_succ_of_lt hi⟩)) ∧
      (∀ q' ∈ childrenUnionOf (safraRun succ Q_in accept w (t₁ + d)) j,
        ∃ (p : Q) (ρ : Fin (d + 1) → Q),
          p ∈ (safraRun succ Q_in accept w t₁).labelOf j ∧
          ρ 0 = p ∧ ρ ⟨d, Nat.lt_succ_self d⟩ = q' ∧
          (∀ (i : ℕ) (hi : i < d),
            ρ ⟨i + 1, Nat.succ_lt_succ hi⟩ ∈ succ (w (t₁ + i)) (ρ ⟨i, Nat.lt_succ_of_lt hi⟩)) ∧
          ∃ (s : ℕ) (hs : s < d), ρ ⟨s, Nat.lt_succ_of_lt hs⟩ ∈ accept) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun q' hq' ↦ ⟨q', fun _ ↦ q', hq', rfl, rfl, fun _ hi ↦ by omega⟩,
        fun q' hq' ↦ ?_⟩
      exfalso
      have hcu1 : childrenUnionOf (safraRun succ Q_in accept w t₁) j = ∅ := by
        cases ht1 : t₁ with
        | zero =>
          rw [ht1, safraRun_zero] at hm1
          rw [SafraTree.isMarked_def, SafraTree.init_def] at hm1
          split_ifs at hm1 ; simp [SafraNode.isMarked_def] at hm1
        | succ m =>
          rw [ht1, safraRun_succ] at hm1
          rw [safraRun_succ]
          exact safraTree_step_isMarked_childrenUnion_eq_empty (succ (w m)) accept
            (safraRun succ Q_in accept w m) hm1
      rw [Nat.add_zero, hcu1] at hq'
      exact Finset.notMem_empty q' hq'
    | succ d ih =>
      intro hle
      obtain ⟨ih_lab, ih_cu⟩ := ih (by omega)
      have h1 := hpres (t₁ + d) (by omega) (by omega)
      have h2 : ((safraRun succ Q_in accept w (t₁ + d)).step
          (succ (w (t₁ + d))) accept).containsName j = true := by
        rw [← safraRun_succ]
        exact hpres (t₁ + d + 1) (by omega) (by omega)
      have hsurv := safraTree_step_surviving_node (succ (w (t₁ + d))) accept
        (safraRun succ Q_in accept w (t₁ + d)) h1 h2
      refine ⟨fun q' hq' ↦ ?_, fun q' hq' ↦ ?_⟩
      · rw [← Nat.add_assoc, safraRun_succ] at hq'
        have hq'' : q' ∈ ((safraRun succ Q_in accept w (t₁ + d)).labelOf j).biUnion
            (succ (w (t₁ + d))) := hsurv.1 hq'
        rw [Finset.mem_biUnion] at hq''
        rcases hq'' with ⟨r, hr, hqr⟩
        obtain ⟨p, ρ, hp, hρ0, hρd, hρstep⟩ := ih_lab r hr
        refine ⟨p, fun i ↦ if hi : i.1 ≤ d then ρ ⟨i.1, Nat.lt_succ_of_le hi⟩ else q',
          hp, by simpa using hρ0, by simp, fun i hi ↦ ?_⟩
        by_cases hid : i < d
        · have hle1 : i ≤ d := by omega
          have hle2 : i + 1 ≤ d := by omega
          simp only [hle1, hle2, ↓reduceDIte]
          exact hρstep i hid
        · have heq : i = d := by omega
          subst heq
          simp only [le_rfl, show ¬ (i + 1 ≤ i) from by omega, ↓reduceDIte]
          simpa [Nat.add_assoc, hρd] using hqr
      · rw [← Nat.add_assoc, safraRun_succ] at hq'
        have hq'' : q' ∈ (childrenUnionOf (safraRun succ Q_in accept w (t₁ + d)) j ∪
            ((safraRun succ Q_in accept w (t₁ + d)).labelOf j ∩ accept)).biUnion
            (succ (w (t₁ + d))) := hsurv.2.1 hq'
        rw [Finset.mem_biUnion] at hq''
        rcases hq'' with ⟨r, hr, hqr⟩
        rw [Finset.mem_union, Finset.mem_inter] at hr
        rcases hr with hr_cu | ⟨hr_lab, hr_acc⟩
        · obtain ⟨p, ρ, hp, hρ0, hρd, hρstep, s, hs, hsacc⟩ := ih_cu r hr_cu
          refine ⟨p, fun i ↦ if hi : i.1 ≤ d then ρ ⟨i.1, Nat.lt_succ_of_le hi⟩ else q',
            hp, by simpa using hρ0, by simp, fun i hi ↦ ?_, s, Nat.lt_succ_of_lt hs, ?_⟩
          · by_cases hid : i < d
            · have hle1 : i ≤ d := by omega
              have hle2 : i + 1 ≤ d := by omega
              simp only [hle1, hle2, ↓reduceDIte]
              exact hρstep i hid
            · have heq : i = d := by omega
              subst heq
              simp only [le_rfl, show ¬ (i + 1 ≤ i) from by omega, ↓reduceDIte]
              simpa [Nat.add_assoc, hρd] using hqr
          · simp only [le_of_lt hs, ↓reduceDIte]; exact hsacc
        · obtain ⟨p, ρ, hp, hρ0, hρd, hρstep⟩ := ih_lab r hr_lab
          refine ⟨p, fun i ↦ if hi : i.1 ≤ d then ρ ⟨i.1, Nat.lt_succ_of_le hi⟩ else q',
            hp, by simpa using hρ0, by simp, fun i hi ↦ ?_, d, Nat.lt_succ_self d, ?_⟩
          · by_cases hid : i < d
            · have hle1 : i ≤ d := by omega
              have hle2 : i + 1 ≤ d := by omega
              simp only [hle1, hle2, ↓reduceDIte]
              exact hρstep i hid
            · have heq : i = d := by omega
              subst heq
              simp only [le_rfl, show ¬ (i + 1 ≤ i) from by omega, ↓reduceDIte]
              simpa [Nat.add_assoc, hρd] using hqr
          · simpa [hρd] using hr_acc
  have hd_pos : 0 < t₂ - t₁ := by omega
  let d' := t₂ - t₁ - 1
  have ht₂_eq : t₁ + (d' + 1) = t₂ := by omega
  obtain ⟨ih_lab, ih_cu⟩ := hreach d' (by omega)
  have h1 := hpres (t₁ + d') (by omega) (by omega)
  have h2 : ((safraRun succ Q_in accept w (t₁ + d')).step
      (succ (w (t₁ + d'))) accept).containsName j = true := by
    rw [← safraRun_succ]
    exact hpres (t₁ + d' + 1) (by omega) (by omega)
  have hsurv := safraTree_step_surviving_node (succ (w (t₁ + d'))) accept
    (safraRun succ Q_in accept w (t₁ + d')) h1 h2
  have hm2' :
      ((safraRun succ Q_in accept w (t₁ + d')).step (succ (w (t₁ + d'))) accept).isMarked j =
      true := by
    rw [← safraRun_succ, show t₁ + d' + 1 = t₂ by omega]; exact hm2
  have hq' : q ∈ ((safraRun succ Q_in accept w (t₁ + d')).step (succ (w (t₁ + d'))) accept).labelOf
      j := by
    rw [← safraRun_succ, show t₁ + d' + 1 = t₂ by omega]; exact hq
  have hq'' := (hsurv.2.2 hm2').1 hq'
  rw [Finset.mem_biUnion] at hq''
  rcases hq'' with ⟨r, hr, hqr⟩
  rw [Finset.mem_union, Finset.mem_inter] at hr
  rcases hr with hr_cu | ⟨hr_lab, hr_acc⟩
  · obtain ⟨p, ρ, hp, hρ0, hρd, hρstep, s, hs, hsacc⟩ := ih_cu r hr_cu
    have hsucc_eq : d' + 1 = t₂ - t₁ := by omega
    refine ⟨p, fun i ↦ if hi : i.1 ≤ d' then ρ ⟨i.1, Nat.lt_succ_of_le hi⟩ else q,
      hp, by simpa using hρ0, ?_, fun i hi ↦ ?_, s, by omega, ?_⟩
    · simp only [show ¬ (t₂ - t₁ ≤ d') from by omega, ↓reduceDIte]
    · by_cases hid : i < d'
      · have hle1 : i ≤ d' := by omega
        have hle2 : i + 1 ≤ d' := by omega
        simp only [hle1, hle2, ↓reduceDIte]
        exact hρstep i hid
      · have heq : i = d' := by omega
        subst heq
        simp only [le_rfl, show ¬ (d' + 1 ≤ d') from by omega, ↓reduceDIte]
        simpa [hρd] using hqr
    · simp only [le_of_lt hs, ↓reduceDIte]; exact hsacc
  · obtain ⟨p, ρ, hp, hρ0, hρd, hρstep⟩ := ih_lab r hr_lab
    refine ⟨p, fun i ↦ if hi : i.1 ≤ d' then ρ ⟨i.1, Nat.lt_succ_of_le hi⟩ else q,
      hp, by simpa using hρ0, ?_, fun i hi ↦ ?_, d', by omega, ?_⟩
    · simp only [show ¬ (t₂ - t₁ ≤ d') from by omega, ↓reduceDIte]
    · by_cases hid : i < d'
      · have hle1 : i ≤ d' := by omega
        have hle2 : i + 1 ≤ d' := by omega
        simp only [hle1, hle2, ↓reduceDIte]
        exact hρstep i hid
      · have heq : i = d' := by omega
        subst heq
        simp only [le_rfl, show ¬ (d' + 1 ≤ d') from by omega, ↓reduceDIte]
        simpa [hρd] using hqr
    · simpa [hρd] using hr_acc

private theorem safraRun_containsName_labelOf_nonempty {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α) {t j : ℕ}
    (h : (safraRun succ Q_in accept w t).containsName j = true) :
    ((safraRun succ Q_in accept w t).labelOf j).Nonempty := by
  rw [containsName_tree_eq] at h
  cases hr : (safraRun succ Q_in accept w t).root? with
  | none => simp [hr] at h
  | some r =>
    rw [hr] at h; dsimp only at h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    have hw := SafraTree.isWellFormed_root hr
    have hu_wf := (nodeOf?_spec hu).2.1 (2 * Fintype.card Q) hw
    rw [labelOf_tree_eq, hr]
    dsimp only
    rw [hu]
    exact (SafraNode.isWellFormed_iff.mp hu_wf).2.2.2.1

private theorem exists_frequently_eq {Q : Type*} [Finite Q]
    (P : ℕ → Q → Prop) (h : ∀ M, ∃ K ≥ M, ∃ q, P K q) :
    ∃ q : Q, ∀ M, ∃ K ≥ M, P K q := by
  have _ := Fintype.ofFinite Q
  by_contra hno
  push Not at hno
  choose M_of hM using hno
  let M := (Finset.univ : Finset Q).sup M_of
  obtain ⟨K, hKM, q, hPKq⟩ := h M
  have hle : M_of q ≤ M := Finset.le_sup (f := M_of) (Finset.mem_univ q)
  exact hM q K (hle.trans hKM) hPKq

private theorem safraRun_sound {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α)
    {j : ℕ}
    (hevt : ∀ᶠ t in Filter.atTop, (safraRun succ Q_in accept w t).containsName j = true)
    (hinf : ∃ᶠ t in Filter.atTop, (safraRun succ Q_in accept w t).isMarked j = true) :
    ∃ ρ : ℕ → Q, ρ 0 ∈ Q_in ∧ (∀ t, ρ (t + 1) ∈ succ (w t) (ρ t)) ∧
      ∃ᶠ t in Filter.atTop, ρ t ∈ accept := by
  rw [Filter.eventually_atTop] at hevt
  rw [Filter.frequently_atTop] at hinf
  obtain ⟨T₀, hT₀⟩ := hevt
  let stepFn (prev : ℕ) : ℕ := Classical.choose (hinf (prev + 1))
  let m : ℕ → ℕ := Nat.rec (Classical.choose (hinf T₀)) (fun _ prev ↦ stepFn prev)
  have hm_prop : ∀ k, T₀ ≤ m k ∧ (safraRun succ Q_in accept w (m k)).isMarked j = true := by
    intro k
    induction k with
    | zero =>
      exact Classical.choose_spec (hinf T₀)
    | succ k ih =>
      have hK := Classical.choose_spec (hinf (m k + 1))
      change T₀ ≤ stepFn (m k) ∧ (safraRun succ Q_in accept w (stepFn (m k))).isMarked j = true
      dsimp only [stepFn]
      exact ⟨by omega, hK.2⟩
  have hm_ge : ∀ k, T₀ ≤ m k := fun k ↦ (hm_prop k).1
  have hm_mk : ∀ k, (safraRun succ Q_in accept w (m k)).isMarked j = true :=
    fun k ↦ (hm_prop k).2
  have hm_lt : ∀ k, m k < m (k + 1) := by
    intro k
    have hK := (Classical.choose_spec (hinf (m k + 1))).1
    change m k < Classical.choose (hinf (m k + 1))
    omega
  have hm_mono : ∀ a b, a ≤ b → m a ≤ m b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (hm_lt _))
  let ValidSeg (k : ℕ) (p q : Q) : Prop :=
    p ∈ (safraRun succ Q_in accept w (m k)).labelOf j ∧
    q ∈ (safraRun succ Q_in accept w (m (k + 1))).labelOf j ∧
    ∃ ρ : Fin (m (k + 1) - m k + 1) → Q,
      ρ 0 = p ∧ ρ ⟨m (k + 1) - m k, Nat.lt_succ_self _⟩ = q ∧
      (∀ (i : ℕ) (hi : i < m (k + 1) - m k),
        ρ ⟨i + 1, Nat.succ_lt_succ hi⟩ ∈ succ (w (m k + i)) (ρ ⟨i, Nat.lt_succ_of_lt hi⟩)) ∧
      ∃ (s : ℕ) (hs : s < m (k + 1) - m k), ρ ⟨s, Nat.lt_succ_of_lt hs⟩ ∈ accept
  have hseg_ex : ∀ k q, q ∈ (safraRun succ Q_in accept w (m (k + 1))).labelOf j →
      ∃ p, ValidSeg k p q := by
    intro k q hq
    have hpres : ∀ t, m k ≤ t → t ≤ m (k + 1) →
        (safraRun succ Q_in accept w t).containsName j = true :=
      fun t hlo _ ↦ hT₀ t ((hm_ge k).trans hlo)
    obtain ⟨p, ρ, hp, hρ0, hρend, hρstep, s, hs, hsacc⟩ :=
      safraRun_sound_segment succ Q_in accept w (hm_lt k) hpres (hm_mk k) (hm_mk (k + 1)) hq
    exact ⟨p, hp, hq, ρ, hρ0, hρend, hρstep, s, hs, hsacc⟩
  have hchain_ex : ∀ K : ℕ, ∃ f : ℕ → Q,
      f 0 ∈ (safraRun succ Q_in accept w (m 0)).labelOf j ∧
      ∀ k < K, ValidSeg k (f k) (f (k + 1)) := by
    intro K
    induction K with
    | zero =>
      obtain ⟨q₀, hq₀⟩ := safraRun_containsName_labelOf_nonempty succ Q_in accept w
        (hT₀ (m 0) (hm_ge 0))
      exact ⟨fun _ ↦ q₀, hq₀, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    | succ K _ =>
      have hback : ∀ r ≤ K + 1, ∀ q ∈ (safraRun succ Q_in accept w (m r)).labelOf j,
          ∃ f : ℕ → Q, f 0 ∈ (safraRun succ Q_in accept w (m 0)).labelOf j ∧
            f r = q ∧ ∀ k < r, ValidSeg k (f k) (f (k + 1)) := by
        intro r
        induction r with
        | zero =>
          intro _ q hq
          exact ⟨fun _ ↦ q, hq, rfl, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
        | succ r ihr =>
          intro hr q hq
          obtain ⟨p, hseg⟩ := hseg_ex r q hq
          obtain ⟨f, hf0, hfr, hfseg⟩ := ihr (by omega) p hseg.1
          refine ⟨fun i ↦ if i = r + 1 then q else f i, ?_, ?_, ?_⟩
          · simp [hf0]
          · simp
          · intro k hk
            by_cases hkr : k < r
            · have hk1 : k ≠ r + 1 := by omega
              have hk2 : k + 1 ≠ r + 1 := by omega
              simp only [hk1, hk2, ↓reduceIte]
              exact hfseg k hkr
            · have hkeq : k = r := by omega
              subst hkeq
              have hk1 : k ≠ k + 1 := by omega
              simp only [hk1, ↓reduceIte, hfr]
              exact hseg
      obtain ⟨qK, hqK⟩ := safraRun_containsName_labelOf_nonempty succ Q_in accept w
        (hT₀ (m (K + 1)) (hm_ge (K + 1)))
      obtain ⟨f, hf0, _, hfseg⟩ := hback (K + 1) le_rfl qK hqK
      exact ⟨f, hf0, hfseg⟩
  let GoodPrefix (n : ℕ) (g : Fin (n + 1) → Q) : Prop :=
    ∀ M : ℕ, ∃ K ≥ M, ∃ f : ℕ → Q,
      f 0 ∈ (safraRun succ Q_in accept w (m 0)).labelOf j ∧
      (∀ k < K, ValidSeg k (f k) (f (k + 1))) ∧
      ∀ (i : ℕ) (hi : i ≤ n), f i = g ⟨i, Nat.lt_succ_of_le hi⟩
  have hgp0 : ∃ q₀ : Q, GoodPrefix 0 (fun _ ↦ q₀) := by
    have hP : ∀ M, ∃ K ≥ M, ∃ q₀ : Q, ∃ f : ℕ → Q,
        f 0 ∈ (safraRun succ Q_in accept w (m 0)).labelOf j ∧
        (∀ k < K, ValidSeg k (f k) (f (k + 1))) ∧ f 0 = q₀ := by
      intro M
      obtain ⟨f, hf0, hfseg⟩ := hchain_ex M
      exact ⟨M, le_rfl, f 0, f, hf0, hfseg, rfl⟩
    obtain ⟨q₀, hq₀⟩ := exists_frequently_eq
      (fun K q₀ ↦ ∃ f : ℕ → Q, f 0 ∈ (safraRun succ Q_in accept w (m 0)).labelOf j ∧
        (∀ k < K, ValidSeg k (f k) (f (k + 1))) ∧ f 0 = q₀) hP
    refine ⟨q₀, fun M ↦ ?_⟩
    obtain ⟨K, hKM, f, hf0, hfseg, hfeq⟩ := hq₀ M
    refine ⟨K, hKM, f, hf0, hfseg, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact hfeq
  have hgp_step : ∀ (n : ℕ) (g : Fin (n + 1) → Q), GoodPrefix n g →
      ∃ q_next : Q, ValidSeg n (g ⟨n, Nat.lt_succ_self n⟩) q_next ∧
        GoodPrefix (n + 1) (Fin.snoc g q_next) := by
    intro n g hg
    let P (K : ℕ) (q_next : Q) : Prop :=
      ∃ f : ℕ → Q, f 0 ∈ (safraRun succ Q_in accept w (m 0)).labelOf j ∧
        (∀ k < K, ValidSeg k (f k) (f (k + 1))) ∧
        (∀ (i : ℕ) (hi : i ≤ n), f i = g ⟨i, Nat.lt_succ_of_le hi⟩) ∧
        f (n + 1) = q_next
    have hP : ∀ M, ∃ K ≥ M, ∃ q_next, P K q_next := by
      intro M
      obtain ⟨K, hKM, f, hf0, hfseg, hfeq⟩ := hg (max M (n + 1))
      exact ⟨K, le_trans (le_max_left _ _) hKM, f (n + 1), f, hf0, hfseg, hfeq, rfl⟩
    obtain ⟨q_next, hq_next⟩ := exists_frequently_eq P hP
    have hseg : ValidSeg n (g ⟨n, Nat.lt_succ_self n⟩) q_next := by
      obtain ⟨K, hKn, f, _, hfseg, hfeq, hfn1⟩ := hq_next (n + 1)
      have := hfseg n (by omega)
      rw [hfeq n le_rfl, hfn1] at this
      exact this
    refine ⟨q_next, hseg, fun M ↦ ?_⟩
    obtain ⟨K, hKM, f, hf0, hfseg, hfeq, hfn1⟩ := hq_next M
    refine ⟨K, hKM, f, hf0, hfseg, fun i hi ↦ ?_⟩
    by_cases hin : i ≤ n
    · have hil : i < n + 1 := by omega
      have h1 : (Fin.snoc g q_next : Fin (n + 2) → Q) ⟨i, Nat.lt_succ_of_le hi⟩ =
          g ⟨i, hil⟩ := by
        simp [Fin.snoc, hil]
      rw [h1]
      exact hfeq i hin
    · have hieq : i = n + 1 := by omega
      subst hieq
      simp [Fin.snoc, hfn1]
  let BuildTy (n : ℕ) := { g : Fin (n + 1) → Q //
    g 0 ∈ (safraRun succ Q_in accept w (m 0)).labelOf j ∧
    GoodPrefix n g ∧
    ∀ (k : ℕ) (hk : k < n), ValidSeg k (g ⟨k, by omega⟩) (g ⟨k + 1, by omega⟩) }
  let buildBase : BuildTy 0 := by
    let q₀ := Classical.choose hgp0
    have hq₀ := Classical.choose_spec hgp0
    have hf0' : (fun _ : Fin 1 ↦ q₀) 0 ∈ (safraRun succ Q_in accept w (m 0)).labelOf j := by
      obtain ⟨K, _, f, hf0, _, hfeq⟩ := hq₀ 0
      have hq0eq : f 0 = q₀ := hfeq 0 le_rfl
      rwa [← hq0eq]
    exact ⟨fun _ ↦ q₀, hf0', hq₀, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  let buildStep (n : ℕ) (ih : BuildTy n) : BuildTy (n + 1) := by
    let q_next := Classical.choose (hgp_step n ih.1 ih.2.2.1)
    have hspec := Classical.choose_spec (hgp_step n ih.1 ih.2.2.1)
    refine ⟨Fin.snoc ih.1 q_next, ?_, hspec.2, fun k hk ↦ ?_⟩
    · have h0eq : (Fin.snoc ih.1 q_next : Fin (n + 2) → Q) 0 = ih.1 0 := by
        change (Fin.snoc ih.1 q_next : Fin (n + 2) → Q) ⟨0, Nat.zero_lt_succ _⟩ = _
        simp [Fin.snoc]
      rw [h0eq]
      exact ih.2.1
    · by_cases hkn : k < n
      · have h1 : (Fin.snoc ih.1 q_next : Fin (n + 2) → Q) ⟨k, by omega⟩ =
            ih.1 ⟨k, by omega⟩ := by
          simp [Fin.snoc, show k < n + 1 by omega]
        have h2 : (Fin.snoc ih.1 q_next : Fin (n + 2) → Q) ⟨k + 1, by omega⟩ =
            ih.1 ⟨k + 1, by omega⟩ := by
          simp [Fin.snoc, show k + 1 < n + 1 by omega]
        rw [h1, h2]
        exact ih.2.2.2 k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        have h1 : (Fin.snoc ih.1 q_next : Fin (k + 2) → Q) ⟨k, by omega⟩ =
            ih.1 ⟨k, Nat.lt_succ_self k⟩ := by
          simp [Fin.snoc]
        have h2 : (Fin.snoc ih.1 q_next : Fin (k + 2) → Q) ⟨k + 1, by omega⟩ = q_next := by
          simp [Fin.snoc]
        rw [h1, h2]
        exact hspec.1
  let hp_seq_build : ∀ n : ℕ, BuildTy n := Nat.rec buildBase buildStep
  let p_seq : ℕ → Q := fun k ↦ (hp_seq_build k).1 ⟨k, Nat.lt_succ_self k⟩
  have hp_agree : ∀ n k (hk : k ≤ n),
      (hp_seq_build n).1 ⟨k, Nat.lt_succ_of_le hk⟩ = p_seq k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have : k = 0 := by omega
      subst this; rfl
    | succ n ih =>
      intro k hk
      by_cases hkn : k ≤ n
      · have hsnoc : (hp_seq_build (n + 1)).1 ⟨k, Nat.lt_succ_of_le hk⟩ =
            (hp_seq_build n).1 ⟨k, Nat.lt_succ_of_le hkn⟩ := by
          change (buildStep n (hp_seq_build n)).1 ⟨k, Nat.lt_succ_of_le hk⟩ = _
          dsimp only [buildStep]
          simp [Fin.snoc, show k < n + 1 by omega]
        rw [hsnoc]
        exact ih k hkn
      · have : k = n + 1 := by omega
        subst this; rfl
  have hp0_mem : p_seq 0 ∈ (safraRun succ Q_in accept w (m 0)).labelOf j :=
    (hp_seq_build 0).2.1
  have hp_valid : ∀ k, ValidSeg k (p_seq k) (p_seq (k + 1)) := by
    intro k
    have h := (hp_seq_build (k + 1)).2.2.2 k (Nat.lt_succ_self k)
    rw [hp_agree (k + 1) k (Nat.le_succ k), hp_agree (k + 1) (k + 1) le_rfl] at h
    exact h
  have hp0_root : p_seq 0 ∈ (safraRun succ Q_in accept w (m 0)).labelOf 1 := by
    have hc := hT₀ (m 0) (hm_ge 0)
    rw [containsName_tree_eq] at hc
    cases hr : (safraRun succ Q_in accept w (m 0)).root? with
    | none => simp [hr] at hc
    | some r =>
      rw [hr] at hc; dsimp only at hc
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hc
      have hw := SafraTree.isWellFormed_root hr
      have hcs := childSubset_of_isWellFormed hw
      have hr1 := safraRun_root_name_one succ Q_in accept w (m 0) r hr
      have hr1node : nodeOf? r 1 = some r := by rw [← hr1, nodeOf?_self]
      rw [labelOf_tree_eq, hr] at hp0_mem
      dsimp only at hp0_mem
      rw [hu] at hp0_mem
      dsimp only at hp0_mem
      rw [labelOf_tree_eq, hr]
      dsimp only
      rw [hr1node]
      dsimp only
      exact nodeOf?_label_subset hcs hu hp0_mem
  obtain ⟨ρ₀, hρ₀_in, hρ₀_end, hρ₀_step⟩ :=
    finite_run_from_tree_sound succ Q_in accept w (m 0) (p_seq 0) hp0_root
  let segOf (k : ℕ) : Fin (m (k + 1) - m k + 1) → Q :=
    Classical.choose (hp_valid k).2.2
  have hsegOf : ∀ k,
      segOf k 0 = p_seq k ∧
      segOf k ⟨m (k + 1) - m k, Nat.lt_succ_self _⟩ = p_seq (k + 1) ∧
      (∀ (i : ℕ) (hi : i < m (k + 1) - m k),
        segOf k ⟨i + 1, Nat.succ_lt_succ hi⟩ ∈
          succ (w (m k + i)) (segOf k ⟨i, Nat.lt_succ_of_lt hi⟩)) ∧
      ∃ (s : ℕ) (hs : s < m (k + 1) - m k), segOf k ⟨s, Nat.lt_succ_of_lt hs⟩ ∈ accept :=
    fun k ↦ Classical.choose_spec (hp_valid k).2.2
  have hseg_cast : ∀ {k₁ k₂ : ℕ} (_ : k₁ = k₂)
      {i₁ : Fin (m (k₁ + 1) - m k₁ + 1)} {i₂ : Fin (m (k₂ + 1) - m k₂ + 1)}
      (_ : i₁.1 = i₂.1), segOf k₁ i₁ = segOf k₂ i₂ := by
    rintro k₁ k₂ rfl ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    subst hab
    rfl
  have hm_le : ∀ k, m 0 + k ≤ m k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => have := hm_lt k; omega
  have hm_unbounded : ∀ t : ℕ, ∃ k, t < m (k + 1) := by
    intro t
    refine ⟨t + 1, by have := hm_le (t + 1); have := hm_lt (t + 1); omega⟩
  let kOf (t : ℕ) : ℕ := Nat.find (hm_unbounded t)
  have hkOf_lt : ∀ t, t < m (kOf t + 1) := fun t ↦ Nat.find_spec (hm_unbounded t)
  have hkOf_min : ∀ t k, k < kOf t → m (k + 1) ≤ t := fun t k hk ↦
    not_lt.mp (Nat.find_min (hm_unbounded t) hk)
  let ρ : ℕ → Q := fun t ↦
    @dite Q (t < m 0) (Nat.decLt t (m 0))
      (fun ht ↦ ρ₀ ⟨t, Nat.lt_succ_of_lt ht⟩)
      (fun _ ↦ segOf (kOf t) ⟨t - m (kOf t), by have := hkOf_lt t; omega⟩)
  have hρ_lt : ∀ {t : ℕ} (ht : t < m 0), ρ t = ρ₀ ⟨t, Nat.lt_succ_of_lt ht⟩ := by
    intro t ht; dsimp only [ρ]; split_ifs; rfl
  have hρ_ge : ∀ {t : ℕ} (ht : ¬ t < m 0),
      ρ t = segOf (kOf t) ⟨t - m (kOf t), by have := hkOf_lt t; omega⟩ := by
    intro t ht; dsimp only [ρ]; split_ifs; rfl
  have hρ_at_m : ∀ k, ρ (m k) = p_seq k := by
    intro k
    cases k with
    | zero =>
      have h0 : ¬ m 0 < m 0 := lt_irrefl _
      have hk0 : kOf (m 0) = 0 := by
        by_contra hne
        have hpos : 0 < kOf (m 0) := Nat.pos_of_ne_zero hne
        have := hkOf_min (m 0) 0 hpos
        have := hm_lt 0
        omega
      rw [hρ_ge h0]
      refine (hseg_cast hk0 ?_).trans (hsegOf 0).1
      dsimp only
      rw [hk0, Nat.sub_self]; simp
    | succ k =>
      have h0 : ¬ m (k + 1) < m 0 := by
        have := hm_mono 0 (k + 1) (Nat.zero_le _)
        omega
      have hk_eq : kOf (m (k + 1)) = k + 1 := by
        apply le_antisymm
        · exact Nat.find_min' (hm_unbounded (m (k + 1))) (hm_lt (k + 1))
        · by_contra hlt
          push Not at hlt
          have := hkOf_lt (m (k + 1))
          have := hm_mono (kOf (m (k + 1)) + 1) (k + 1) (by omega)
          omega
      rw [hρ_ge h0]
      refine (hseg_cast hk_eq ?_).trans (hsegOf (k + 1)).1
      dsimp only
      rw [hk_eq, Nat.sub_self]; simp
  have hkOf_ge : ∀ t, ¬ t < m 0 → m (kOf t) ≤ t := by
    intro t ht
    cases hk : kOf t with
    | zero => omega
    | succ k => exact hkOf_min t k (by rw [hk]; exact Nat.lt_succ_self k)
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (m 0) with hm0_eq | hm0
    · have hp0_root' : p_seq 0 ∈ Q_in := by
        rw [hm0_eq, safraRun_zero, labelOf_tree_eq, SafraTree.init_def] at hp0_root
        by_cases hne : Q_in.Nonempty
        · simp only [hne, ↓reduceIte] at hp0_root
          have hnode : nodeOf? ({ name := 1, label := Q_in, marked := false, children := [] } :
              SafraNode Q) 1 =
              some { name := 1, label := Q_in, marked := false, children := [] } :=
            nodeOf?_self _
          rw [hnode] at hp0_root
          exact hp0_root
        · simp [hne] at hp0_root
      have hρ0_eq : ρ 0 = p_seq 0 := by
        calc ρ 0 = ρ (m 0) := by rw [hm0_eq]
          _ = p_seq 0 := hρ_at_m 0
      rwa [hρ0_eq]
    · rw [hρ_lt hm0]
      exact hρ₀_in
  · intro t
    rcases lt_or_ge (t + 1) (m 0) with ht0 | hnot0_le
    · have ht0' : t < m 0 := by omega
      rw [hρ_lt ht0, hρ_lt ht0']
      exact hρ₀_step t ht0'
    · have hnot0 : ¬ t + 1 < m 0 := by omega
      rcases lt_or_ge t (m 0) with ht' | hge_le
      · have heq : t + 1 = m 0 := by omega
        have h1 : ρ (t + 1) = p_seq 0 := heq ▸ hρ_at_m 0
        have h2 : ρ t = ρ₀ ⟨t, Nat.lt_succ_of_lt ht'⟩ := hρ_lt ht'
        rw [h1, h2, ← hρ₀_end]
        have hfin : (⟨m 0, Nat.lt_succ_self (m 0)⟩ : Fin (m 0 + 1)) =
            ⟨t + 1, Nat.succ_lt_succ ht'⟩ :=
          Fin.ext heq.symm
        rw [hfin]
        exact hρ₀_step t ht'
      · have ht' : ¬ t < m 0 := by omega
        have hge := hkOf_ge t ht'
        have hlt_next := hkOf_lt t
        have hstep_seg := (hsegOf (kOf t)).2.2.1 (t - m (kOf t)) (by omega)
        rw [show m (kOf t) + (t - m (kOf t)) = t by omega] at hstep_seg
        have hρt : ρ t = segOf (kOf t) ⟨t - m (kOf t), by omega⟩ := hρ_ge ht'
        rw [← hρt] at hstep_seg
        by_cases hhit : t + 1 = m (kOf t + 1)
        · have h1 : ρ (t + 1) = p_seq (kOf t + 1) := hhit ▸ hρ_at_m (kOf t + 1)
          have h2 : segOf (kOf t) ⟨t - m (kOf t) + 1, by omega⟩ = p_seq (kOf t + 1) := by
            rw [← (hsegOf (kOf t)).2.1]
            exact hseg_cast rfl (by dsimp only; omega)
          rw [h1, ← h2]
          exact hstep_seg
        · have hk_same : kOf (t + 1) = kOf t := by
            apply le_antisymm
            · exact Nat.find_min' (hm_unbounded (t + 1)) (by omega)
            · by_contra hlt_k
              push Not at hlt_k
              have := hkOf_lt (t + 1)
              have := hkOf_min t (kOf (t + 1)) (by omega)
              omega
          have h1 : ρ (t + 1) = segOf (kOf t) ⟨t - m (kOf t) + 1, by omega⟩ := by
            rw [hρ_ge hnot0]
            refine hseg_cast hk_same ?_
            dsimp only
            rw [hk_same]
            omega
          rw [h1]
          exact hstep_seg
  · rw [Filter.frequently_atTop]
    intro N
    let k := N
    have hmk_ge : N ≤ m k := by have := hm_le k; omega
    obtain ⟨s, hs, hsacc⟩ := (hsegOf k).2.2.2
    refine ⟨m k + s, by omega, ?_⟩
    have hge0 : ¬ m k + s < m 0 := by
      have := hm_le k; omega
    have hk_eq : kOf (m k + s) = k := by
      apply le_antisymm
      · exact Nat.find_min' (hm_unbounded (m k + s)) (by omega)
      · by_contra hlt_k
        push Not at hlt_k
        have := hkOf_lt (m k + s)
        have := hm_mono (kOf (m k + s) + 1) k (by omega)
        omega
    have hρ_eq : ρ (m k + s) = segOf k ⟨s, by omega⟩ := by
      rw [hρ_ge hge0]
      refine hseg_cast hk_eq ?_
      dsimp only
      rw [hk_eq]
      omega
    rw [hρ_eq]
    exact hsacc

private def IsChainIn {Q : Type*} [Fintype Q] [DecidableEq Q]
    (T : SafraTree Q) (p : List ℕ) : Prop :=
  ∃ hp : p ≠ [], p.head hp = 1 ∧ T.containsName 1 = true ∧
    ∀ (i : ℕ) (_ : i + 1 < p.length),
      p[i + 1] ∈ (childrenOf T p[i]).map SafraNode.name

private theorem isChainIn_length_le_card {Q : Type*} [Fintype Q] [DecidableEq Q]
    (T : SafraTree Q) (p : List ℕ) (hp : IsChainIn T p) : p.length ≤ Fintype.card Q := by
  rcases hp with ⟨hne, hhead, h1, hstep⟩
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hne
  rw [containsName_tree_eq] at h1
  cases hr : T.root? with
  | none => simp [hr] at h1
  | some r =>
    have hw := SafraTree.isWellFormed_root hr
    have hnd : r.names.Nodup := (SafraNode.isWellFormed_iff.mp hw).2.2.1
    have hdesc : ∀ (d : ℕ) (k : ℕ) (u : SafraNode Q) (hkd : k + d < p.length),
        nodeOf? r (p[k]'(by omega)) = some u →
        (d = 0 → p[k]'(by omega) ∈ u.names) ∧
        (0 < d → p[k + d]'(by omega) ∈ u.children.flatMap SafraNode.names) := by
      intro d
      induction d with
      | zero =>
        intro k u hkd hu
        refine ⟨fun _ ↦ (nodeOf?_isSome_iff u (p[k]'(by omega))).mp ?_,
          fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
        rw [← (nodeOf?_spec hu).1, nodeOf?_self]; rfl
      | succ d ih =>
        intro k u hkd hu
        refine ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero d), fun _ ↦ ?_⟩
        have hmem := hstep k (by omega)
        rw [childrenOf_def, hr] at hmem; dsimp only at hmem
        rw [hu] at hmem; dsimp only at hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨c, hc, hce⟩
        have hcnode : nodeOf? r (p[k + 1]'(by omega)) = some c := by
          rw [← hce]; exact nodeOf?_mem_children hnd hu c hc
        by_cases hd0 : d = 0
        · subst hd0
          rw [← hce]
          exact List.mem_flatMap.mpr ⟨c, hc, SafraNode.name_mem_names c⟩
        · have ih' := (ih (k + 1) c (by omega) hcnode).2 (Nat.pos_of_ne_zero hd0)
          have hpeq : p[k + (d + 1)]'(by omega) = p[k + 1 + d]'(by omega) := by
            congr 1; omega
          rw [hpeq]
          rw [List.mem_flatMap] at ih' ⊢
          rcases ih' with ⟨c', hc', hc'mem⟩
          exact ⟨c, hc, by
            rw [SafraNode.names_def]
            exact List.mem_cons_of_mem c.name (List.mem_flatMap.mpr ⟨c', hc', hc'mem⟩)⟩
    have hu0_ex : ∃ u₀, nodeOf? r (p[0]'hp_pos) = some u₀ := by
      have hp0 : p[0]'hp_pos = p.head hne := (List.head_eq_getElem_zero hne).symm
      rw [hp0, hhead]
      rw [hr] at h1
      exact Option.isSome_iff_exists.mp h1
    have hnode_all : ∀ k (hk : k < p.length), ∃ u, nodeOf? r (p[k]'hk) = some u := by
      intro k
      induction k with
      | zero => intro _; exact hu0_ex
      | succ k ihk =>
        intro hk
        obtain ⟨u, hu⟩ := ihk (by omega)
        have hmem := hstep k hk
        rw [childrenOf_def, hr] at hmem; dsimp only at hmem
        rw [hu] at hmem; dsimp only at hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨c, hc, hce⟩
        exact ⟨c, hce ▸ nodeOf?_mem_children hnd hu c hc⟩
    have hmem_r : ∀ x ∈ p, x ∈ r.names := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨u, hu⟩ := hnode_all i hi
      exact (nodeOf?_isSome_iff r p[i]).mp (by simp [hu])
    have hnodup_p : p.Nodup := by
      rw [List.nodup_iff_getElem?_ne_getElem?]
      intro k i hki hi hEq
      have hk : k < p.length := hki.trans hi
      obtain ⟨uk, huk⟩ := hnode_all k hk
      have hsub_uk : p[i]'hi ∈ uk.children.flatMap SafraNode.names := by
        have h := (hdesc (i - k) k uk (by omega) huk).2 (by omega)
        convert h using 2
        omega
      have huk_nd : uk.names.Nodup := (nodeOf?_spec huk).2.2 hnd
      rw [SafraNode.names_def, List.nodup_cons] at huk_nd
      have hname_k : uk.name = p[k] := (nodeOf?_spec huk).1
      simp only [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi, Option.some.injEq] at hEq
      exact huk_nd.1 (by rw [hname_k, hEq]; exact hsub_uk)
    have hcard_le : p.length ≤ r.names.length := by
      calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnodup_p).symm
        _ ≤ r.names.toFinset.card := Finset.card_le_card (fun x hx ↦
            List.mem_toFinset.mpr (hmem_r x (List.mem_toFinset.mp hx)))
        _ ≤ r.names.length := List.toFinset_card_le r.names
    exact hcard_le.trans
      (by rw [← SafraNode.nodeCount_eq_names_length]; exact hw.nodeCount_le_card)

private theorem safraRun_complete {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α)
    (ρ : ℕ → Q) (h0 : ρ 0 ∈ Q_in) (hstep : ∀ t, ρ (t + 1) ∈ succ (w t) (ρ t))
    (hinf : ∃ᶠ t in Filter.atTop, ρ t ∈ accept) :
    ∃ j ∈ Finset.Icc 1 (2 * Fintype.card Q),
      (∀ᶠ t in Filter.atTop, (safraRun succ Q_in accept w t).containsName j = true) ∧
      (∃ᶠ t in Filter.atTop, (safraRun succ Q_in accept w t).isMarked j = true) := by
  have hroot_mem : ∀ t, ρ t ∈ (safraRun succ Q_in accept w t).labelOf 1 ∧
      (safraRun succ Q_in accept w t).containsName 1 = true := by
    intro t
    induction t with
    | zero =>
      have hne : Q_in.Nonempty := ⟨ρ 0, h0⟩
      rw [safraRun_zero, labelOf_tree_eq, containsName_tree_eq, SafraTree.init_def]
      simp only [hne, ↓reduceIte]
      have hnode : nodeOf? ({ name := 1, label := Q_in, marked := false, children := [] } :
          SafraNode Q) 1 =
          some { name := 1, label := Q_in, marked := false, children := [] } :=
        nodeOf?_self _
      refine ⟨?_, ?_⟩
      · rw [hnode]; exact h0
      · rw [hnode]; rfl
    | succ t ih =>
      rcases ih with ⟨ih_mem, ih_cont⟩
      rw [containsName_tree_eq] at ih_cont
      cases hr : (safraRun succ Q_in accept w t).root? with
      | none => simp [hr] at ih_cont
      | some rt =>
        have hr1 : rt.name = 1 := safraRun_root_name_one succ Q_in accept w t rt hr
        have hr1node : nodeOf? rt 1 = some rt := by rw [← hr1, nodeOf?_self]
        have hrt_mem : ρ t ∈ rt.label := by
          rw [labelOf_tree_eq, hr] at ih_mem
          dsimp only at ih_mem
          rw [hr1node] at ih_mem
          exact ih_mem
        have hne' : (rt.label.biUnion (succ (w t))).Nonempty :=
          ⟨ρ (t + 1), Finset.mem_biUnion.mpr ⟨ρ t, hrt_mem, hstep t⟩⟩
        obtain ⟨rt', hrt', hrt'1, hrt'lab⟩ :=
          safraTree_step_root_one (succ (w t)) accept (safraRun succ Q_in accept w t) rt hr hr1 hne'
        have hrt'node : nodeOf? rt' 1 = some rt' := by rw [← hrt'1, nodeOf?_self]
        rw [safraRun_succ]
        refine ⟨?_, ?_⟩
        · rw [labelOf_tree_eq, hrt']; dsimp only
          rw [hrt'node]; dsimp only
          rw [hrt'lab, Finset.mem_biUnion]
          exact ⟨ρ t, hrt_mem, hstep t⟩
        · rw [containsName_tree_eq, hrt']; dsimp only
          rw [hrt'node]; rfl
  let ValidChainAfter (t₀ : ℕ) (p : List ℕ) : Prop :=
    ∀ t ≥ t₀, IsChainIn (safraRun succ Q_in accept w t) p ∧
      ∀ (i : ℕ) (hi : i < p.length), ρ t ∈ (safraRun succ Q_in accept w t).labelOf p[i]
  have hbase : ValidChainAfter 0 [1] := by
    intro t _
    refine ⟨⟨by simp, rfl, (hroot_mem t).2, fun _ hi ↦ by simp at hi⟩, fun i hi ↦ ?_⟩
    have : i = 0 := by simp only [List.length_singleton] at hi; omega
    subst this; exact (hroot_mem t).1
  have hrec : ∀ (d t₀ : ℕ) (p : List ℕ),
      Fintype.card Q - p.length = d → ValidChainAfter t₀ p →
      ∃ j ∈ Finset.Icc 1 (2 * Fintype.card Q),
        (∀ᶠ t in Filter.atTop, (safraRun succ Q_in accept w t).containsName j = true) ∧
        (∃ᶠ t in Filter.atTop, (safraRun succ Q_in accept w t).isMarked j = true) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t₀ p hd hval
      rcases (hval t₀ le_rfl).1 with ⟨hpne, _, _, _⟩
      let j := p.getLast hpne
      have hj_eq : j =
          p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hpne) Nat.zero_lt_one) :=
        List.getLast_eq_getElem hpne
      have hj_cont : ∀ t ≥ t₀, (safraRun succ Q_in accept w t).containsName j = true := by
        intro t ht
        have hmem :=
          (hval t ht).2 (p.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hpne) Nat.zero_lt_one)
        rw [← hj_eq] at hmem
        by_contra hfalse
        have hnot : (safraRun succ Q_in accept w t).containsName j = false :=
          Bool.eq_false_iff.mpr hfalse
        rw [containsName_tree_eq] at hnot
        rw [labelOf_tree_eq] at hmem
        cases hr : (safraRun succ Q_in accept w t).root? with
        | none => simp [hr] at hmem
        | some r =>
          rw [hr] at hnot hmem
          have hnone : nodeOf? r j = none := Option.not_isSome_iff_eq_none.mp (by simp [hnot])
          simp [hnone] at hmem
      have hj_mem : j ∈ Finset.Icc 1 (2 * Fintype.card Q) := by
        have hc := hj_cont t₀ le_rfl
        rw [containsName_tree_eq] at hc
        cases hr : (safraRun succ Q_in accept w t₀).root? with
        | none => simp [hr] at hc
        | some r =>
          rw [hr] at hc
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hc
          have hu_wf := (nodeOf?_spec hu).2.1 (2 * Fintype.card Q) (SafraTree.isWellFormed_root hr)
          have hif := SafraNode.isWellFormed_iff.mp hu_wf
          rw [(nodeOf?_spec hu).1] at hif
          exact Finset.mem_Icc.mpr ⟨hif.1, hif.2.1⟩
      by_cases hj_inf : ∃ᶠ t in Filter.atTop, (safraRun succ Q_in accept w t).isMarked j = true
      · exact ⟨j, hj_mem, Filter.eventually_atTop.mpr ⟨t₀, hj_cont⟩, hj_inf⟩
      · have hj_ev_false : ∀ᶠ t in Filter.atTop,
            (safraRun succ Q_in accept w t).isMarked j = false := by
          rw [Filter.not_frequently] at hj_inf
          exact hj_inf.mono fun t ht ↦ Bool.eq_false_iff.mpr ht
        rw [Filter.eventually_atTop] at hj_ev_false
        obtain ⟨t₁, ht₁⟩ := hj_ev_false
        rw [Filter.frequently_atTop] at hinf
        obtain ⟨t_acc, ht_acc_ge, ht_acc⟩ := hinf (max t₀ t₁)
        have ht_acc_t0 : t₀ ≤ t_acc := le_trans (le_max_left _ _) ht_acc_ge
        have ht_acc1_t1 : t₁ ≤ t_acc + 1 := by omega
        have hp_acc : ρ t_acc ∈ (safraRun succ Q_in accept w t_acc).labelOf j := by
          rw [hj_eq]
          exact (hval t_acc ht_acc_t0).2 _ _
        have hq_acc : ρ (t_acc + 1) ∈ (safraRun succ Q_in accept w (t_acc + 1)).labelOf j := by
          rw [hj_eq]
          exact (hval (t_acc + 1) (by omega)).2 _ _
        have hcu_init : ρ (t_acc + 1) ∈
            childrenUnionOf (safraRun succ Q_in accept w (t_acc + 1)) j := by
          rw [safraRun_succ]
          exact ((safraTree_step_child_track (succ (w t_acc)) accept
            (safraRun succ Q_in accept w t_acc)
            (hj_cont t_acc ht_acc_t0)
            (by rw [← safraRun_succ]; exact hj_cont (t_acc + 1) (by omega))
            (by rw [← safraRun_succ]; exact ht₁ (t_acc + 1) ht_acc1_t1)
            hp_acc (hstep t_acc)
            (by rw [← safraRun_succ]; exact hq_acc)).1 ht_acc)
        have hchild_init :
            ∃ k₀, ∃ hk₀ : k₀ < (childrenOf (safraRun succ Q_in accept w (t_acc + 1)) j).length,
            ρ (t_acc + 1) ∈
              ((childrenOf (safraRun succ Q_in accept w (t_acc + 1)) j)[k₀]'hk₀).label := by
          rw [childrenUnionOf_def] at hcu_init
          rw [childrenOf_def]
          cases hr : (safraRun succ Q_in accept w (t_acc + 1)).root? with
          | none =>
            rw [hr] at hcu_init
            simp at hcu_init
          | some r =>
            rw [hr] at hcu_init
            dsimp only at hcu_init ⊢
            cases hu : nodeOf? r j with
            | none => simp [hu] at hcu_init
            | some u =>
              rw [hu] at hcu_init
              dsimp only at hcu_init ⊢
              rw [SafraNode.mem_childrenUnion_iff] at hcu_init
              rcases hcu_init with ⟨c, hc, hqc⟩
              obtain ⟨k₀, hk₀, rfl⟩ := List.mem_iff_getElem.mp hc
              exact ⟨k₀, hk₀, hqc⟩
        have hchildren_eq : ∀ {T₁ T₂ : SafraTree Q} (_ : T₁ = T₂) {k : ℕ}
            (h₁ : k < (childrenOf T₁ j).length),
            ∃ h₂ : k < (childrenOf T₂ j).length,
              ((childrenOf T₁ j)[k]'h₁).label = ((childrenOf T₂ j)[k]'h₂).label ∧
              ((childrenOf T₁ j)[k]'h₁).name = ((childrenOf T₂ j)[k]'h₂).name := by
          rintro T₁ T₂ rfl k h₁
          exact ⟨h₁, rfl, rfl⟩
        have hchild_all : ∀ s : ℕ,
            ∃ k, ∃ hk : k < (childrenOf (safraRun succ Q_in accept w (t_acc + 1 + s)) j).length,
            ρ (t_acc + 1 + s) ∈
              ((childrenOf (safraRun succ Q_in accept w (t_acc + 1 + s)) j)[k]'hk).label := by
          intro s
          induction s with
          | zero => simpa using hchild_init
          | succ s ihs =>
            rcases ihs with ⟨k, hk, hmemk⟩
            have h1 := hj_cont (t_acc + 1 + s) (by omega)
            have h2 : ((safraRun succ Q_in accept w (t_acc + 1 + s)).step
                (succ (w (t_acc + 1 + s))) accept).containsName j = true := by
              rw [← safraRun_succ]; exact hj_cont (t_acc + 1 + s + 1) (by omega)
            have hnotm : ((safraRun succ Q_in accept w (t_acc + 1 + s)).step
                (succ (w (t_acc + 1 + s))) accept).isMarked j = false := by
              rw [← safraRun_succ]; exact ht₁ (t_acc + 1 + s + 1) (by omega)
            have hp' :
                ρ (t_acc + 1 + s) ∈ (safraRun succ Q_in accept w (t_acc + 1 + s)).labelOf j := by
              rw [hj_eq]; exact (hval _ (by omega)).2 _ _
            have hq' : ρ (t_acc + 1 + s + 1) ∈
                ((safraRun succ Q_in accept w (t_acc + 1 + s)).step
                  (succ (w (t_acc + 1 + s))) accept).labelOf j := by
              rw [← safraRun_succ, hj_eq]; exact (hval _ (by omega)).2 _ _
            obtain ⟨k', _, hk', hmemk', _⟩ :=
              (safraTree_step_child_track (succ (w (t_acc + 1 + s))) accept
                (safraRun succ Q_in accept w (t_acc + 1 + s)) h1 h2 hnotm hp'
                (hstep (t_acc + 1 + s)) hq').2 k hk hmemk
            obtain ⟨hk'', hlab, _⟩ :=
              hchildren_eq (safraRun_succ succ Q_in accept w (t_acc + 1 + s)).symm hk'
            exact ⟨k', hk'', hlab ▸ hmemk'⟩
        let minIdx (s : ℕ) : ℕ := Nat.find (hchild_all s)
        have hminIdx_spec : ∀ s, ∃ hlen : minIdx s <
            (childrenOf (safraRun succ Q_in accept w (t_acc + 1 + s)) j).length,
            ρ (t_acc + 1 + s) ∈
              ((childrenOf (safraRun succ Q_in accept w (t_acc + 1 + s)) j)[minIdx s]'hlen).label :=
          fun s ↦ Nat.find_spec (hchild_all s)
        have hminIdx_anti : ∀ s, minIdx (s + 1) ≤ minIdx s := by
          intro s
          obtain ⟨hlen, hmem⟩ := hminIdx_spec s
          have h1 := hj_cont (t_acc + 1 + s) (by omega)
          have h2 : ((safraRun succ Q_in accept w (t_acc + 1 + s)).step
              (succ (w (t_acc + 1 + s))) accept).containsName j = true := by
            rw [← safraRun_succ]; exact hj_cont (t_acc + 1 + s + 1) (by omega)
          have hnotm : ((safraRun succ Q_in accept w (t_acc + 1 + s)).step
              (succ (w (t_acc + 1 + s))) accept).isMarked j = false := by
            rw [← safraRun_succ]; exact ht₁ (t_acc + 1 + s + 1) (by omega)
          have hp' :
              ρ (t_acc + 1 + s) ∈ (safraRun succ Q_in accept w (t_acc + 1 + s)).labelOf j := by
            rw [hj_eq]; exact (hval _ (by omega)).2 _ _
          have hq' : ρ (t_acc + 1 + s + 1) ∈
              ((safraRun succ Q_in accept w (t_acc + 1 + s)).step
                (succ (w (t_acc + 1 + s))) accept).labelOf j := by
            rw [← safraRun_succ, hj_eq]; exact (hval _ (by omega)).2 _ _
          obtain ⟨k', hk'le, hk'len, hmemk', _⟩ :=
            (safraTree_step_child_track (succ (w (t_acc + 1 + s))) accept
              (safraRun succ Q_in accept w (t_acc + 1 + s)) h1 h2 hnotm hp'
              (hstep (t_acc + 1 + s)) hq').2 (minIdx s) hlen hmem
          obtain ⟨hk'', hlab, _⟩ :=
            hchildren_eq (safraRun_succ succ Q_in accept w (t_acc + 1 + s)).symm hk'len
          exact le_trans (Nat.find_min' (hchild_all (s + 1)) ⟨hk'', hlab ▸ hmemk'⟩) hk'le
        have hmin_stab : ∃ s₀ : ℕ, ∀ s ≥ s₀, minIdx s = minIdx s₀ := by
          have haux : ∀ k s₀, minIdx s₀ = k → ∃ s₁ ≥ s₀, ∀ s ≥ s₁, minIdx s = minIdx s₁ := by
            intro k
            induction k using Nat.strong_induction_on with
            | ind k ihk =>
              intro s₀ hks0
              by_cases hconst : ∀ s ≥ s₀, minIdx s = minIdx s₀
              · exact ⟨s₀, le_rfl, hconst⟩
              · push Not at hconst
                obtain ⟨s', hs', hne⟩ := hconst
                have hle : ∀ a b, a ≤ b → minIdx b ≤ minIdx a := by
                  intro a b hab
                  induction hab with
                  | refl => exact le_rfl
                  | step _ ih => exact le_trans (hminIdx_anti _) ih
                have hlt' : minIdx s' < k := by
                  have := hle s₀ s' hs'; omega
                obtain ⟨s₁, hs₁, hstab⟩ := ihk (minIdx s') hlt' s' rfl
                exact ⟨s₁, le_trans hs' hs₁, hstab⟩
          obtain ⟨s₁, _, hs₁⟩ := haux (minIdx 0) 0 rfl
          exact ⟨s₁, hs₁⟩
        obtain ⟨s₀, hs₀⟩ := hmin_stab
        let t₂ := t_acc + 1 + s₀
        let k_stab := minIdx s₀
        obtain ⟨hk_len0, _⟩ := hminIdx_spec s₀
        let j_new : ℕ :=
          ((childrenOf (safraRun succ Q_in accept w t₂) j)[k_stab]'hk_len0).name
        have hj_new_all : ∀ s ≥ s₀, ∃ hlen : k_stab <
            (childrenOf (safraRun succ Q_in accept w (t_acc + 1 + s)) j).length,
            ((childrenOf (safraRun succ Q_in accept w (t_acc + 1 + s)) j)[k_stab]'hlen).name =
              j_new ∧
            ρ (t_acc + 1 + s) ∈
              ((childrenOf (safraRun succ Q_in accept w (t_acc + 1 + s)) j)[k_stab]'hlen).label :=
            by
          intro s hs
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
          induction d with
          | zero =>
            rw [Nat.add_zero]
            exact ⟨hk_len0, rfl, (hminIdx_spec s₀).2⟩
          | succ d ihd =>
            obtain ⟨hlen_prev, hname_prev, hmem_prev⟩ := ihd (by omega)
            have hm_eq_prev : minIdx (s₀ + d) = k_stab := hs₀ (s₀ + d) (by omega)
            have hm_eq_next : minIdx (s₀ + d + 1) = k_stab := hs₀ (s₀ + d + 1) (by omega)
            have h1 := hj_cont (t_acc + 1 + (s₀ + d)) (by omega)
            have h2 : ((safraRun succ Q_in accept w (t_acc + 1 + (s₀ + d))).step
                (succ (w (t_acc + 1 + (s₀ + d)))) accept).containsName j = true := by
              rw [← safraRun_succ]; exact hj_cont (t_acc + 1 + (s₀ + d) + 1) (by omega)
            have hnotm : ((safraRun succ Q_in accept w (t_acc + 1 + (s₀ + d))).step
                (succ (w (t_acc + 1 + (s₀ + d)))) accept).isMarked j = false := by
              rw [← safraRun_succ]; exact ht₁ (t_acc + 1 + (s₀ + d) + 1) (by omega)
            have hp' : ρ (t_acc + 1 + (s₀ + d)) ∈
                (safraRun succ Q_in accept w (t_acc + 1 + (s₀ + d))).labelOf j := by
              rw [hj_eq]; exact (hval _ (by omega)).2 _ _
            have hq' : ρ (t_acc + 1 + (s₀ + d) + 1) ∈
                ((safraRun succ Q_in accept w (t_acc + 1 + (s₀ + d))).step
                  (succ (w (t_acc + 1 + (s₀ + d)))) accept).labelOf j := by
              rw [← safraRun_succ, hj_eq]; exact (hval _ (by omega)).2 _ _
            obtain ⟨k', hk'le, hk'len, hmemk', hk'name⟩ :=
              (safraTree_step_child_track (succ (w (t_acc + 1 + (s₀ + d)))) accept
                (safraRun succ Q_in accept w (t_acc + 1 + (s₀ + d))) h1 h2 hnotm hp'
                (hstep (t_acc + 1 + (s₀ + d))) hq').2 k_stab hlen_prev hmem_prev
            obtain ⟨hk'', hlab, hnm⟩ := hchildren_eq
              (safraRun_succ succ Q_in accept w (t_acc + 1 + (s₀ + d))).symm hk'len
            have hk'_min : minIdx (s₀ + d + 1) ≤ k' :=
              Nat.find_min' (hchild_all (s₀ + d + 1)) ⟨hk'', hlab ▸ hmemk'⟩
            have hk'_eq : k' = k_stab := by omega
            subst hk'_eq
            have hassoc : t_acc + 1 + (s₀ + d) + 1 = t_acc + 1 + (s₀ + (d + 1)) := by omega
            obtain ⟨hk''', hlab2, hnm2⟩ :=
              hchildren_eq (congrArg (safraRun succ Q_in accept w) hassoc) hk''
            refine ⟨hk''', ?_, (congrArg (fun n ↦ ρ n ∈ ((childrenOf
              (safraRun succ Q_in accept w (t_acc + 1 + (s₀ + (d + 1)))) j)[k_stab]'hk''').label)
              hassoc).mp (hlab2 ▸ hlab ▸ hmemk')⟩
            rw [← hnm2, ← hnm, hk'name rfl, hname_prev]
        have hval' : ValidChainAfter t₂ (p ++ [j_new]) := by
          intro t ht
          have ht_acc1 : t_acc + 1 + s₀ ≤ t := ht
          obtain ⟨s, hs, ht_eq⟩ : ∃ s ≥ s₀, t = t_acc + 1 + s :=
            ⟨t - (t_acc + 1), by omega, by omega⟩
          subst ht_eq
          obtain ⟨hlen, hname, hmem⟩ := hj_new_all s hs
          have hval_t := hval (t_acc + 1 + s) (by omega)
          rcases hval_t.1 with ⟨hpne', hhead', h1', hstep'⟩
          refine ⟨⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, h1', ?_⟩, ?_⟩
          · rw [List.head_append_left hpne']; exact hhead'
          · intro i hi
            by_cases hip : i + 1 < p.length
            · have hi1 : i < p.length := by omega
              rw [List.getElem_append_left hi1, List.getElem_append_left hip]
              exact hstep' i hip
            · have hieq : i = p.length - 1 := by
                simp only [List.length_append, List.length_singleton] at hi; omega
              subst hieq
              have hip_lt : p.length - 1 < p.length :=
                Nat.sub_lt (List.length_pos_of_ne_nil hpne') Nat.zero_lt_one
              rw [List.getElem_append_left hip_lt]
              have hlen_p : p.length ≤ p.length - 1 + 1 := by omega
              rw [List.getElem_append_right hlen_p]
              simp only [show p.length - 1 + 1 - p.length = 0 by omega,
                List.getElem_cons_zero, ← hj_eq, ← hname]
              exact List.mem_map.mpr ⟨_, List.getElem_mem hlen, rfl⟩
          · intro i hi
            by_cases hip : i < p.length
            · rw [List.getElem_append_left hip]
              exact hval_t.2 i hip
            · have hieq : i = p.length := by
                simp only [List.length_append, List.length_singleton] at hi; omega
              subst hieq
              rw [List.getElem_append_right le_rfl]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              have hc_tree := hj_cont (t_acc + 1 + s) (by omega)
              rw [containsName_tree_eq] at hc_tree
              cases hr : (safraRun succ Q_in accept w (t_acc + 1 + s)).root? with
              | none => simp [hr] at hc_tree
              | some r =>
                rw [hr] at hc_tree
                dsimp only at hc_tree
                obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hc_tree
                have hw := SafraTree.isWellFormed_root hr
                have hnd := (SafraNode.isWellFormed_iff.mp hw).2.2.1
                have hc_eq : childrenOf (safraRun succ Q_in accept w (t_acc + 1 + s)) j =
                    u.children := by
                  rw [childrenOf_def, hr]; dsimp only; rw [hu]
                have hchild_mem :
                    ((childrenOf (safraRun succ Q_in accept w (t_acc + 1 + s)) j)[k_stab]'hlen) ∈
                      u.children :=
                  hc_eq ▸ List.getElem_mem hlen
                have hmem_c := nodeOf?_mem_children hnd hu _ hchild_mem
                rw [hname] at hmem_c
                rw [labelOf_tree_eq, hr]; dsimp only
                rw [hmem_c]; dsimp only
                exact hmem
        have hlen_le := isChainIn_length_le_card (safraRun succ Q_in accept w t₂)
          (p ++ [j_new]) (hval' t₂ le_rfl).1
        have hlt_rem : Fintype.card Q - (p ++ [j_new]).length < d := by
          simp only [List.length_append, List.length_singleton] at hlen_le ⊢
          omega
        exact ih _ hlt_rem t₂ (p ++ [j_new]) rfl hval'
  exact hrec (Fintype.card Q - [1].length) 0 [1] rfl hbase

/-- **Safra Determinization Theorem**: an infinite word `w : ℕ → α` has an accepting Büchi run
over `(Q, succ, Q_in, accept)` if and only if the deterministic `SafraTree` run satisfies the
Rabin acceptance condition for some identifier `j ∈ Finset.Icc 1 (2 * Fintype.card Q)`. -/
theorem safra_rabin_iff {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α) :
    (∃ ρ : ℕ → Q, ρ 0 ∈ Q_in ∧ (∀ t, ρ (t + 1) ∈ succ (w t) (ρ t)) ∧
      ∃ᶠ t in Filter.atTop, ρ t ∈ accept) ↔
    ∃ j ∈ Finset.Icc 1 (2 * Fintype.card Q),
      (∀ᶠ t in Filter.atTop, (safraRun succ Q_in accept w t).containsName j = true) ∧
      (∃ᶠ t in Filter.atTop, (safraRun succ Q_in accept w t).isMarked j = true) :=
  ⟨fun ⟨ρ, h0, hstep, hinf⟩ ↦ safraRun_complete succ Q_in accept w ρ h0 hstep hinf,
   fun ⟨_, _, hevt, hinf⟩ ↦ safraRun_sound succ Q_in accept w hevt hinf⟩

/-! ## Deterministic Parity Automaton via IAR -/

/-- Deterministic parity automaton recognizing the Büchi language `(Q, succ, Q_in, accept)` by
composing Safra's determinization (`safraRun`) with the Index Appearance Record (`iarDPA`). -/
def safraDPA {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) :
    DeterministicParityAutomaton α (IARState (SafraTree Q) (2 * Fintype.card Q)) :=
  iarDPA (SafraTree.init Q_in) (fun T a ↦ T.step (succ a) accept) (2 * Fintype.card Q)
    (fun i T ↦ T.isMarked (i.1 + 1)) (fun i T ↦ !T.containsName (i.1 + 1))

private theorem iarBaseRun_safra {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α) :
    iarBaseRun (SafraTree.init Q_in) (fun T a ↦ T.step (succ a) accept) w =
      safraRun succ Q_in accept w := by
  funext n
  induction n with
  | zero => rw [iarBaseRun_zero, safraRun_zero]
  | succ n ih => rw [iarBaseRun_succ, safraRun_succ, ih]

/-- **Safra + IAR Parity Determinization Equivalence**: `safraDPA` accepts `w` iff there exists an
accepting Büchi run of `(Q, succ, Q_in, accept)` on `w`. -/
theorem safraDPA_accepts_iff {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α) :
    (safraDPA succ Q_in accept).Accepts w ↔
      ∃ ρ : ℕ → Q, ρ 0 ∈ Q_in ∧ (∀ t, ρ (t + 1) ∈ succ (w t) (ρ t)) ∧
        ∃ᶠ t in Filter.atTop, ρ t ∈ accept := by
  rw [safraDPA, iarDPA_accepts_iff, iarBaseRun_safra, safra_rabin_iff]
  constructor
  · rintro ⟨i, hgood, hbad⟩
    refine ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, hgood⟩
    exact hbad.mono fun t ht ↦ by simpa [Bool.not_eq_false'] using ht
  · rintro ⟨j, hj, hcont, hmk⟩
    rw [Finset.mem_Icc] at hj
    refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
    · simpa [Nat.sub_add_cancel hj.1] using hmk
    · exact hcont.mono fun t ht ↦ by simp [Nat.sub_add_cancel hj.1, ht]

/-- Deterministic parity automaton recognizing the **complement** of the Büchi language
`(Q, succ, Q_in, accept)`, obtained by incrementing every state priority of `safraDPA` by `1`. -/
def nbaComplementDPA {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) :
    DeterministicParityAutomaton α (IARState (SafraTree Q) (2 * Fintype.card Q)) where
  init := (safraDPA succ Q_in accept).init
  step := (safraDPA succ Q_in accept).step
  priority s := (safraDPA succ Q_in accept).priority s + 1

private theorem nbaComplementDPA_run {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α) :
    (nbaComplementDPA succ Q_in accept).run w = (safraDPA succ Q_in accept).run w := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DeterministicParityAutomaton.run_succ, DeterministicParityAutomaton.run_succ]
    change (safraDPA succ Q_in accept).step ((nbaComplementDPA succ Q_in accept).run w n) (w n) = _
    rw [ih]

/-- Complement parity acceptance: `nbaComplementDPA` accepts `w` iff `(Q, succ, Q_in, accept)` has
no accepting Büchi run on `w`. -/
theorem nbaComplementDPA_accepts_iff {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (succ : α → Q → Finset Q) (Q_in accept : Finset Q) (w : ℕ → α) :
    (nbaComplementDPA succ Q_in accept).Accepts w ↔
      ¬ ∃ ρ : ℕ → Q, ρ 0 ∈ Q_in ∧ (∀ t, ρ (t + 1) ∈ succ (w t) (ρ t)) ∧
        ∃ᶠ t in Filter.atTop, ρ t ∈ accept := by
  rw [← safraDPA_accepts_iff succ Q_in accept w]
  have hfin : (Set.range (safraDPA succ Q_in accept).priority).Finite := Set.finite_range _
  have hrun : (nbaComplementDPA succ Q_in accept).run w = (safraDPA succ Q_in accept).run w :=
    nbaComplementDPA_run succ Q_in accept w
  have hprio : ∀ s, (nbaComplementDPA succ Q_in accept).priority s =
      (safraDPA succ Q_in accept).priority s + 1 := fun _ ↦ rfl
  have heve : (nbaComplementDPA succ Q_in accept).Accepts w ↔
      (safraDPA succ Q_in accept).toParityGame.complement.EveWinsPlay
        ((safraDPA succ Q_in accept).run w) := by
    rw [DeterministicParityAutomaton.accepts_iff_toParityGame_eveWinsPlay]
    simp only [ParityGame.EveWinsPlay, ParityGame.infOftenPriorities,
      ParityGame.minInfPriority, DeterministicParityAutomaton.toParityGame_priority,
      ParityGame.complement_priority, hrun, hprio]
  rw [heve, ParityGame.eveWinsPlay_complement_iff hfin,
    DeterministicParityAutomaton.accepts_iff_toParityGame_eveWinsPlay]

attribute [nolint defsWithUnderscore] nbaComplementDPA safraDPA

end Papers.arxiv_2204_06079
