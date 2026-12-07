module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Ryabinin, Alexey Gotsman, Pierre
   Sutra, "Revisiting Lower Bounds for Two-Step Consensus", arXiv:2505.03627,
   https://arxiv.org/abs/2505.03627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03627.TaskSplicing
import Mathlib.Data.Finset.Card

/-!
# Consensus Task Lower Bound (Lemma 3 and Theorem 1, "only if")

Formalizes Lemma 3 (`prop:zero`, `main.tex:570-635`) and the necessity direction of Theorem 1
(`lower:task`, `main.tex:280-283`, `554-655`) of Ryabinin, Gotsman, and Sutra,
*Revisiting Lower Bounds for Two-Step Consensus* (`arXiv:2505.03627`).

## Main results

* `task_lower_exists_zero_twoStep` (Lemma 3, `prop:zero`): for `n = 2e + f - 1`, `1 ≤ e ≤ f`, and
  any partition `E₀ ⊔ E₁ ⊔ F₀ ⊔ F₁ = Π` with `|E₀| = |E₁| = e`, `|F₀| = f - 1 - ke`, `|F₁| = ke`,
  there exists an `E₀`-faulty synchronous run from `I_k` that is two-step for a process deciding
  `v₀`.
* `task_lower_bound` (Theorem 1, "only if"): every `f`-resilient `e`-two-step consensus task
  protocol over a nontrivial value domain (with `2 ≤ |Π|` and `e ≤ f`) requires
  `max (2 * e + f) (2 * f + 1) ≤ |Π|`.
-/

public section

namespace Papers.arxiv_2505_03627

/-- Generalized Lemma 3 allowing `f' ≤ f` so that any `n` in `[2f + 1, 2e + f - 1]` is reduced
directly to `n = 2e + f' - 1` without requiring `e ≤ f'`. -/
private theorem task_lower_exists_zero_twoStep_aux {P V S M : Type*} [Fintype P] [DecidableEq P]
    {π : TaskProtocol P V S M} {Δ f f' e : ℕ} (hΔ : 0 < Δ)
    (he : 1 ≤ e) (hef : e ≤ f) (hf'2 : 2 ≤ f') (hf'f : f' ≤ f)
    (hn : Fintype.card P = 2 * e + f' - 1)
    (hres : π.IsFResilient Δ f) (hfast : π.IsETwoStep Δ e)
    {v₀ v₁ : V} (hne : v₀ ≠ v₁) :
    ∀ (k : ℕ), k ≤ (f' - 1) / e →
      ∀ (E₀ E₁ F₀ F₁ : Finset P),
        Disjoint E₀ E₁ → Disjoint E₀ F₀ → Disjoint E₀ F₁ →
        Disjoint E₁ F₀ → Disjoint E₁ F₁ → Disjoint F₀ F₁ →
        E₀ ∪ E₁ ∪ F₀ ∪ F₁ = Finset.univ →
        E₀.card = e → E₁.card = e → F₀.card = f' - 1 - k * e → F₁.card = k * e →
        ∀ (I : P → V), (∀ p ∈ E₀ ∪ F₀, I p = v₀) → (∀ p ∈ E₁ ∪ F₁, I p = v₁) →
        ∃ r : TaskRun P V, r.inp = I ∧ r.IsEFaultySync π Δ E₀ ∧
          ∃ p, r.IsTwoStepDeciding π Δ p v₀ := by
  intro k
  induction k with
  | zero =>
    intro _ E₀ E₁ F₀ F₁ hE01 hE0F0 hE0F1 hE1F0 hE1F1 _ hpart hE0c hE1c hF0c hF1c I hI0 hI1
    have hF1_empty : F₁ = ∅ := Finset.card_eq_zero.mp (by simpa using hF1c)
    subst hF1_empty
    simp only [Finset.union_empty] at hpart hI1
    simp only [Nat.zero_mul, Nat.sub_zero] at hF0c
    obtain ⟨r, hr_inp, hr_sync, p, w, hw⟩ := hfast.exists_twoStep E₀ hE0c I
    have hp_notE0 : p ∉ E₀ := eFaultySync_decision_not_mem hΔ hr_sync hw
    have hcomplE0 : (Finset.univ \ E₀).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hE0c]; omega
    obtain ⟨q_val, hq_notE0, hq_eq⟩ :=
      eFaultySync_validity_compl hΔ hres hr_sync (hE0c ▸ hef) hcomplE0 hw
    rw [hr_inp] at hq_eq
    have hval_cases : w = v₀ ∨ w = v₁ := by
      have hq_all : q_val ∈ E₀ ∪ E₁ ∪ F₀ := by rw [hpart]; exact Finset.mem_univ q_val
      rcases Finset.mem_union.mp hq_all with h01 | hF0
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · exact False.elim (hq_notE0 h0)
        · exact Or.inr (hq_eq.symm.trans (hI1 q_val h1))
      · exact Or.inl (hq_eq.symm.trans (hI0 q_val (Finset.mem_union_right _ hF0)))
    rcases hval_cases with hw0 | hw1
    · rw [hw0] at hw; exact ⟨r, hr_inp, hr_sync, p, hw⟩
    · -- Contradict `w = v₁` via `task_splice_contradiction`.
      rw [hw1] at hw
      exfalso
      have hI_complE1 : ∀ q, q ∉ E₁ → I q = v₀ := by
        intro q hq
        have hqa : q ∈ E₀ ∪ E₁ ∪ F₀ := by rw [hpart]; exact Finset.mem_univ q
        rcases Finset.mem_union.mp hqa with h01 | hF0
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact hI0 q (Finset.mem_union_left _ h0)
          · exact False.elim (hq h1)
        · exact hI0 q (Finset.mem_union_right _ hF0)
      obtain ⟨p', hp'F0⟩ := Finset.card_pos.mp (by omega : 0 < F₀.card)
      have hp'_notE1 : p' ∉ E₁ := Finset.disjoint_right.mp hE1F0 hp'F0
      obtain ⟨r', hr'_inp, hr'_sync, w', hw'⟩ :=
        hfast.unanimous_twoStep E₁ hE1c I v₀ hI_complE1 p' hp'_notE1
      have hcomplE1 : (Finset.univ \ E₁).Nonempty := ⟨p', Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ p', hp'_notE1⟩⟩
      obtain ⟨q', hq'_notE1, hq'_eq⟩ :=
        eFaultySync_validity_compl hΔ hres hr'_sync (hE1c ▸ hef) hcomplE1 hw'
      have hw'_eq : w' = v₀ := by rw [← hq'_eq, hr'_inp]; exact hI_complE1 q' hq'_notE1
      subst hw'_eq
      let C : Finset P := insert p F₀
      have hCf : C.card ≤ f := by
        have h1 : C.card ≤ F₀.card + 1 := Finset.card_insert_le p F₀
        omega
      have hAlive_ne : (Finset.univ \ C).Nonempty := by
        refine Finset.card_pos.mp ?_
        have h1 : C.card ≤ F₀.card + 1 := Finset.card_insert_le p F₀
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
      have hp_E1F0 : p ∈ E₁ ∪ F₀ := by
        have hpa : p ∈ E₀ ∪ E₁ ∪ F₀ := by rw [hpart]; exact Finset.mem_univ p
        rcases Finset.mem_union.mp hpa with h01 | hF0
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact False.elim (hp_notE0 h0)
          · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ hF0
      exact task_splice_contradiction hΔ hres hE01 hE0F0 hE1F0 hpart
        (Finset.subset_insert p F₀) hCf hAlive_ne hr'_inp hr_inp hr'_sync hr_sync
        (Finset.mem_insert_of_mem hp'F0) (Finset.mem_union_right _ hp'F0)
        (Finset.mem_insert_self p F₀) hp_E1F0 hw' hw hne
  | succ k ih =>
    intro hk E₀ E₁ F₀ F₁ hE01 hE0F0 hE0F1 hE1F0 hE1F1 hF01 hpart hE0c hE1c hF0c hF1c I hI0 hI1
    have hke_le : (k + 1) * e ≤ f' - 1 := by
      have h1 := Nat.mul_le_mul_right e hk
      exact h1.trans (Nat.div_mul_le_self (f' - 1) e)
    obtain ⟨r, hr_inp, hr_sync, p, w, hw⟩ := hfast.exists_twoStep E₀ hE0c I
    have hp_notE0 : p ∉ E₀ := eFaultySync_decision_not_mem hΔ hr_sync hw
    have hcomplE0 : (Finset.univ \ E₀).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hE0c]; omega
    obtain ⟨q_val, hq_notE0, hq_eq⟩ :=
      eFaultySync_validity_compl hΔ hres hr_sync (hE0c ▸ hef) hcomplE0 hw
    rw [hr_inp] at hq_eq
    have hval_cases : w = v₀ ∨ w = v₁ := by
      have hqa : q_val ∈ E₀ ∪ E₁ ∪ F₀ ∪ F₁ := by rw [hpart]; exact Finset.mem_univ q_val
      rcases Finset.mem_union.mp hqa with h01F0 | hF1
      · rcases Finset.mem_union.mp h01F0 with h01 | hF0
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact False.elim (hq_notE0 h0)
          · exact Or.inr (hq_eq.symm.trans (hI1 q_val (Finset.mem_union_left _ h1)))
        · exact Or.inl (hq_eq.symm.trans (hI0 q_val (Finset.mem_union_right _ hF0)))
      · exact Or.inr (hq_eq.symm.trans (hI1 q_val (Finset.mem_union_right _ hF1)))
    rcases hval_cases with hw0 | hw1
    · rw [hw0] at hw; exact ⟨r, hr_inp, hr_sync, p, hw⟩
    · rw [hw1] at hw
      exfalso
      -- Swap `p` out of `E₁` into `F₁` if `p ∈ E₁`, preserving cardinalities and partition.
      have hF1_pos : 0 < F₁.card := by
        rw [hF1c]; exact Nat.mul_pos (Nat.succ_pos k) (by omega)
      obtain ⟨q₀, hq₀F1⟩ := Finset.card_pos.mp hF1_pos
      let E1hat : Finset P := if p ∈ E₁ then insert q₀ (E₁.erase p) else E₁
      let F1hat : Finset P := if p ∈ E₁ then insert p (F₁.erase q₀) else F₁
      have hunion_hat : E1hat ∪ F1hat = E₁ ∪ F₁ := by
        by_cases hpE1 : p ∈ E₁
        · simp only [E1hat, F1hat, hpE1, ↓reduceIte]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ((rfl | ⟨_, hx⟩) | (rfl | ⟨_, hx⟩))
            · exact Or.inr hq₀F1
            · exact Or.inl hx
            · exact Or.inl hpE1
            · exact Or.inr hx
          · rintro (hx | hx)
            · by_cases hxp : x = p
              · exact Or.inr (Or.inl hxp)
              · exact Or.inl (Or.inr ⟨hxp, hx⟩)
            · by_cases hxq : x = q₀
              · exact Or.inl (Or.inl hxq)
              · exact Or.inr (Or.inr ⟨hxq, hx⟩)
        · simp [E1hat, F1hat, hpE1]
      have hdisj_hat : Disjoint E1hat F1hat := by
        by_cases hpE1 : p ∈ E₁
        · simp only [E1hat, F1hat, hpE1, ↓reduceIte]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_erase] at hx1 hx2
          rcases hx1 with rfl | ⟨hne_p, hxE1⟩
          · rcases hx2 with rfl | ⟨hne_q, _⟩
            · exact Finset.disjoint_left.mp hE1F1 hpE1 hq₀F1
            · exact hne_q rfl
          · rcases hx2 with rfl | ⟨_, hxF1⟩
            · exact hne_p rfl
            · exact Finset.disjoint_left.mp hE1F1 hxE1 hxF1
        · simp [E1hat, F1hat, hpE1, hE1F1]
      have hE1hat_card : E1hat.card = e := by
        by_cases hpE1 : p ∈ E₁
        · simp only [E1hat, hpE1, ↓reduceIte]
          have hq_not : q₀ ∉ E₁.erase p := fun hm =>
            Finset.disjoint_left.mp hE1F1 (Finset.mem_of_mem_erase hm) hq₀F1
          rw [Finset.card_insert_of_notMem hq_not, Finset.card_erase_of_mem hpE1, hE1c]; omega
        · simp [E1hat, hpE1, hE1c]
      have hF1hat_card : F1hat.card = (k + 1) * e := by
        by_cases hpE1 : p ∈ E₁
        · simp only [F1hat, hpE1, ↓reduceIte]
          have hp_not : p ∉ F₁.erase q₀ := fun hm =>
            Finset.disjoint_left.mp hE1F1 hpE1 (Finset.mem_of_mem_erase hm)
          rw [Finset.card_insert_of_notMem hp_not, Finset.card_erase_of_mem hq₀F1, hF1c]
          have : 1 ≤ (k + 1) * e := Nat.mul_pos (Nat.succ_pos k) (by omega)
          omega
        · simp [F1hat, hpE1, hF1c]
      have hE0_hat : Disjoint E₀ (E1hat ∪ F1hat) := by
        rw [hunion_hat]; exact Finset.disjoint_union_right.mpr ⟨hE01, hE0F1⟩
      have hF0_hat : Disjoint F₀ (E1hat ∪ F1hat) := by
        rw [hunion_hat]
        exact Finset.disjoint_union_right.mpr ⟨hE1F0.symm, hF01⟩
      have hE0_E1hat : Disjoint E₀ E1hat :=
        Finset.disjoint_of_subset_right Finset.subset_union_left hE0_hat
      have hE0_F1hat : Disjoint E₀ F1hat :=
        Finset.disjoint_of_subset_right Finset.subset_union_right hE0_hat
      have hF0_E1hat : Disjoint F₀ E1hat :=
        Finset.disjoint_of_subset_right Finset.subset_union_left hF0_hat
      have hF0_F1hat : Disjoint F₀ F1hat :=
        Finset.disjoint_of_subset_right Finset.subset_union_right hF0_hat
      have hp_in_M : p ∈ F1hat ∪ F₀ := by
        by_cases hpE1 : p ∈ E₁
        · exact Finset.mem_union_left _ (by simp [F1hat, hpE1])
        · have hpa : p ∈ E₀ ∪ E₁ ∪ F₀ ∪ F₁ := by rw [hpart]; exact Finset.mem_univ p
          rcases Finset.mem_union.mp hpa with h01F0 | hF1
          · rcases Finset.mem_union.mp h01F0 with h01 | hF0
            · rcases Finset.mem_union.mp h01 with h0 | h1
              · exact False.elim (hp_notE0 h0)
              · exact False.elim (hpE1 h1)
            · exact Finset.mem_union_right _ hF0
          · exact Finset.mem_union_left _ (by simp [F1hat, hpE1, hF1])
      -- Split `F1hat` into `E'₁` (size `e`) and `F'₁ = F1hat \ E'₁` (size `k * e`).
      have he_le_F1hat : e ≤ F1hat.card := by
        rw [hF1hat_card]; exact Nat.le_mul_of_pos_left e (Nat.succ_pos k)
      obtain ⟨E'₁, hE'1_sub, hE'1_card⟩ := Finset.exists_subset_card_eq he_le_F1hat
      let F'₁ : Finset P := F1hat \ E'₁
      let F'₀ : Finset P := F₀ ∪ E₀
      let E'₀ : Finset P := E1hat
      have hF'1_card : F'₁.card = k * e := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE'1_sub, hF1hat_card, hE'1_card]
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hF'0_card : F'₀.card = f' - 1 - k * e := by
        rw [Finset.card_union_of_disjoint hE0F0.symm, hF0c, hE0c]
        rw [Nat.add_mul, Nat.one_mul] at hke_le ⊢
        omega
      have hE'0_E'1 : Disjoint E'₀ E'₁ := Finset.disjoint_of_subset_right hE'1_sub hdisj_hat
      have hE'0_F'0 : Disjoint E'₀ F'₀ :=
        Finset.disjoint_union_right.mpr ⟨hF0_E1hat.symm, hE0_E1hat.symm⟩
      have hE'0_F'1 : Disjoint E'₀ F'₁ :=
        Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj_hat
      have hE'1_F'0 : Disjoint E'₁ F'₀ :=
        Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_of_subset_left hE'1_sub hF0_F1hat.symm,
           Finset.disjoint_of_subset_left hE'1_sub hE0_F1hat.symm⟩
      have hE'1_F'1 : Disjoint E'₁ F'₁ := Finset.disjoint_sdiff
      have hF'0_F'1 : Disjoint F'₀ F'₁ :=
        Finset.disjoint_of_subset_right Finset.sdiff_subset
          (Finset.disjoint_union_left.mpr ⟨hF0_F1hat, hE0_F1hat⟩)
      have hpart' : E'₀ ∪ E'₁ ∪ F'₀ ∪ F'₁ = Finset.univ := by
        ext x
        have hx : x ∈ E₀ ∪ E₁ ∪ F₀ ∪ F₁ := by rw [hpart]; exact Finset.mem_univ x
        simp only [Finset.mem_univ, iff_true]
        have hx_hat : x ∈ E₀ ∪ F₀ ∪ (E1hat ∪ F1hat) := by
          rw [hunion_hat]
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with ((h | h) | h) | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        rcases Finset.mem_union.mp hx_hat with h0 | h1
        · rcases Finset.mem_union.mp h0 with hE0' | hF0'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hE0'))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hF0'))
        · rcases Finset.mem_union.mp h1 with hE1' | hF1'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hE1'))
          · by_cases hxE : x ∈ E'₁
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hxE))
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hF1', hxE⟩)
      let I' : P → V := fun x => if x ∈ E'₀ then v₀ else I x
      have hI'0 : ∀ x ∈ E'₀ ∪ F'₀, I' x = v₀ := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · simp [I', h1]
        · have hx_not : x ∉ E'₀ := Finset.disjoint_right.mp hE'0_F'0 h2
          simp only [I', hx_not, ↓reduceIte]
          rcases Finset.mem_union.mp h2 with hF0' | hE0'
          · exact hI0 x (Finset.mem_union_right _ hF0')
          · exact hI0 x (Finset.mem_union_left _ hE0')
      have hI'1 : ∀ x ∈ E'₁ ∪ F'₁, I' x = v₁ := by
        intro x hx
        have hxF1hat : x ∈ F1hat := by
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact hE'1_sub h1
          · exact Finset.sdiff_subset h2
        have hx_not : x ∉ E'₀ := Finset.disjoint_right.mp hdisj_hat hxF1hat
        simp only [I', hx_not, ↓reduceIte]
        have hx1 : x ∈ E₁ ∪ F₁ := hunion_hat ▸ Finset.mem_union_right _ hxF1hat
        exact hI1 x hx1
      obtain ⟨r'₀, hr'₀_inp, hr'₀_sync, p', hw'₀⟩ :=
        ih (Nat.le_of_succ_le hk) E'₀ E'₁ F'₀ F'₁ hE'0_E'1 hE'0_F'0 hE'0_F'1 hE'1_F'0 hE'1_F'1
          hF'0_F'1 hpart' hE1hat_card hE'1_card hF'0_card hF'1_card I' hI'0 hI'1
      -- Lift `r'₀` to start from `I` via Lemma 2 (`eFaultySync_start_of_agree_compl`).
      have hlift := eFaultySync_start_of_agree_compl hΔ hr'₀_sync (I' := I) (fun x hx => by
        rw [hr'₀_inp]; simp [I', hx])
      let r' : TaskRun P V := { r'₀ with inp := I }
      have hw' : r'.IsTwoStepDeciding π Δ p' v₀ :=
        show (p', v₀) ∈ (r'.stateAfter π (2 * Δ)).decisions from hlift.2 (2 * Δ) ▸ hw'₀
      have hp'_notE1hat : p' ∉ E1hat := eFaultySync_decision_not_mem hΔ hlift.1 hw'
      -- Apply `task_splice_contradiction` with `A = E₀`, `B = E1hat`, `Mset = F1hat ∪ F₀`,
      -- `C = insert p' (F1hat ∪ F₀)`.
      let Mset : Finset P := F1hat ∪ F₀
      let C : Finset P := insert p' Mset
      have hpart_M : E₀ ∪ E1hat ∪ Mset = Finset.univ := by
        ext x
        have hx : x ∈ E₀ ∪ E₁ ∪ F₀ ∪ F₁ := by rw [hpart]; exact Finset.mem_univ x
        simp only [Finset.mem_univ, iff_true, Mset]
        have hx_hat : x ∈ E₀ ∪ F₀ ∪ (E1hat ∪ F1hat) := by
          rw [hunion_hat]
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with ((h | h) | h) | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        simp only [Finset.mem_union] at hx_hat ⊢
        rcases hx_hat with (h | h) | (h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
      have hM_card : Mset.card = f' - 1 := by
        rw [Finset.card_union_of_disjoint hF0_F1hat.symm, hF1hat_card, hF0c]; omega
      have hCf : C.card ≤ f := by
        have h1 : C.card ≤ Mset.card + 1 := Finset.card_insert_le p' Mset
        omega
      have hAlive_ne : (Finset.univ \ C).Nonempty := by
        refine Finset.card_pos.mp ?_
        have h1 : C.card ≤ Mset.card + 1 := Finset.card_insert_le p' Mset
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
      have hp'_AM : p' ∈ E₀ ∪ Mset := by
        have hpa : p' ∈ E₀ ∪ E1hat ∪ Mset := by rw [hpart_M]; exact Finset.mem_univ p'
        rcases Finset.mem_union.mp hpa with h01 | hM
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact Finset.mem_union_left _ h0
          · exact False.elim (hp'_notE1hat h1)
        · exact Finset.mem_union_right _ hM
      exact task_splice_contradiction hΔ hres hE0_E1hat
        (Finset.disjoint_union_right.mpr ⟨hE0_F1hat, hE0F0⟩)
        (Finset.disjoint_union_right.mpr ⟨hdisj_hat, hF0_E1hat.symm⟩)
        hpart_M (Finset.subset_insert p' Mset) hCf hAlive_ne rfl hr_inp hlift.1 hr_sync
        (Finset.mem_insert_self p' Mset) hp'_AM
        (Finset.mem_insert_of_mem hp_in_M) (Finset.mem_union_right _ hp_in_M)
        hw' hw hne

/-- **Lemma 3 (`prop:zero`, `main.tex:570-577`)**: Assume `n = 2e + f - 1`, `1 ≤ e ≤ f`, and
`0 ≤ k ≤ ⌊(f - 1) / e⌋`. For any partition `E₀ ⊔ E₁ ⊔ F₀ ⊔ F₁ = Π` with `|E₀| = |E₁| = e`,
`|F₀| = f - 1 - ke`, `|F₁| = ke`, and any initial configuration `I_k` where `E₀ ∪ F₀` propose `v₀`
and `E₁ ∪ F₁` propose `v₁ ≠ v₀`, there exists an `E₀`-faulty synchronous run starting from `I_k`
which is two-step for some process deciding `v₀`. -/
theorem task_lower_exists_zero_twoStep {P V S M : Type*} [Fintype P] [DecidableEq P]
    {π : TaskProtocol P V S M} {Δ f e : ℕ} (hΔ : 0 < Δ)
    (he : 1 ≤ e) (hef : e ≤ f) (hn : Fintype.card P = 2 * e + f - 1)
    (hres : π.IsFResilient Δ f) (hfast : π.IsETwoStep Δ e)
    {v₀ v₁ : V} (hne : v₀ ≠ v₁)
    {k : ℕ} (hk : k ≤ (f - 1) / e)
    {E₀ E₁ F₀ F₁ : Finset P}
    (hE01 : Disjoint E₀ E₁) (hE0F0 : Disjoint E₀ F₀) (hE0F1 : Disjoint E₀ F₁)
    (hE1F0 : Disjoint E₁ F₀) (hE1F1 : Disjoint E₁ F₁) (hF01 : Disjoint F₀ F₁)
    (hpart : E₀ ∪ E₁ ∪ F₀ ∪ F₁ = Finset.univ)
    (hE0c : E₀.card = e) (hE1c : E₁.card = e)
    (hF0c : F₀.card = f - 1 - k * e) (hF1c : F₁.card = k * e)
    {I : P → V} (hI0 : ∀ p ∈ E₀ ∪ F₀, I p = v₀) (hI1 : ∀ p ∈ E₁ ∪ F₁, I p = v₁) :
    ∃ r : TaskRun P V, r.inp = I ∧ r.IsEFaultySync π Δ E₀ ∧
      ∃ p, r.IsTwoStepDeciding π Δ p v₀ := by
  have : Nontrivial V := ⟨⟨v₀, v₁, hne⟩⟩
  have hdls : 2 * f + 1 ≤ Fintype.card P := task_resilient_card_ge hΔ (by omega) hres
  have hf2 : 2 ≤ f := by omega
  exact task_lower_exists_zero_twoStep_aux hΔ he hef hf2 (Nat.le_refl f) hn hres hfast hne
    k hk E₀ E₁ F₀ F₁ hE01 hE0F0 hE0F1 hE1F0 hE1F1 hF01 hpart hE0c hE1c hF0c hF1c I hI0 hI1

/-- **Theorem 1, "only if" (`lower:task`, `main.tex:280-283`, `554-655`)**: Every `f`-resilient
`e`-two-step consensus task protocol over a nontrivial value domain (with `2 ≤ |Π|` and `e ≤ f`)
requires `max (2 * e + f) (2 * f + 1) ≤ |Π|`. -/
theorem task_lower_bound {P V S M : Type*} [Fintype P] [DecidableEq P] [Nontrivial V]
    {π : TaskProtocol P V S M} {Δ f e : ℕ} (hΔ : 0 < Δ)
    (h2 : 2 ≤ Fintype.card P) (hef : e ≤ f)
    (hres : π.IsFResilient Δ f) (hfast : π.IsETwoStep Δ e) :
    max (2 * e + f) (2 * f + 1) ≤ Fintype.card P := by
  have hdls : 2 * f + 1 ≤ Fintype.card P := task_resilient_card_ge hΔ h2 hres
  rw [max_le_iff]
  refine ⟨?_, hdls⟩
  by_contra hlt
  push Not at hlt
  have he1 : 1 ≤ e := by omega
  let f' : ℕ := Fintype.card P + 1 - 2 * e
  have hf'2 : 2 ≤ f' := by omega
  have hf'f : f' ≤ f := by omega
  have hn : Fintype.card P = 2 * e + f' - 1 := by omega
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  let k : ℕ := (f' - 1) / e
  have hke_le : k * e ≤ f' - 1 := Nat.div_mul_le_self (f' - 1) e
  have hrem_lt : f' - 1 - k * e < e := by
    have hmod : (f' - 1) % e < e := Nat.mod_lt (f' - 1) (by omega)
    have hdm : e * k + (f' - 1) % e = f' - 1 := Nat.div_add_mod (f' - 1) e
    have hmul : k * e = e * k := Nat.mul_comm k e
    omega
  -- Construct partition `E₀ ⊔ E₁ ⊔ F₀ ⊔ F₁ = Π` of sizes `e, e, f' - 1 - k * e, k * e`.
  obtain ⟨E₀, _, hE0c⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) (n := e)
      (by rw [Finset.card_univ]; omega)
  obtain ⟨E₁, hE1_sub, hE1c⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ \ E₀) (n := e)
      (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hE0c]; omega)
  obtain ⟨F₀, hF0_sub, hF0c⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ \ E₀) \ E₁) (n := f' - 1 - k * e)
      (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE1_sub, Finset.card_sdiff,
          Finset.inter_univ, Finset.card_univ, hE0c, hE1c]; omega)
  let F₁ : Finset P := ((Finset.univ \ E₀) \ E₁) \ F₀
  have hF1c : F₁.card = k * e := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF0_sub, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hE1_sub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      hE0c, hE1c, hF0c]; omega
  have hE01 : Disjoint E₀ E₁ :=
    Finset.disjoint_of_subset_right hE1_sub Finset.disjoint_sdiff
  have hE0F0 : Disjoint E₀ F₀ :=
    Finset.disjoint_of_subset_right (hF0_sub.trans Finset.sdiff_subset) Finset.disjoint_sdiff
  have hE0F1 : Disjoint E₀ F₁ :=
    Finset.disjoint_of_subset_right
      (Finset.sdiff_subset.trans Finset.sdiff_subset) Finset.disjoint_sdiff
  have hE1F0 : Disjoint E₁ F₀ :=
    Finset.disjoint_of_subset_right hF0_sub Finset.disjoint_sdiff
  have hE1F1 : Disjoint E₁ F₁ :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff
  have hF01 : Disjoint F₀ F₁ := Finset.disjoint_sdiff
  have hpart : E₀ ∪ E₁ ∪ F₀ ∪ F₁ = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, F₁, Finset.mem_union, Finset.mem_sdiff, true_and]
    by_cases h0 : x ∈ E₀
    · exact Or.inl (Or.inl (Or.inl h0))
    · by_cases h1 : x ∈ E₁
      · exact Or.inl (Or.inl (Or.inr h1))
      · by_cases h2' : x ∈ F₀
        · exact Or.inl (Or.inr h2')
        · exact Or.inr ⟨⟨h0, h1⟩, h2'⟩
  let Ik : P → V := fun x => if x ∈ E₀ ∪ F₀ then v₀ else v₁
  have hIk0 : ∀ p ∈ E₀ ∪ F₀, Ik p = v₀ := fun p hp => by simp only [Ik, hp, ↓reduceIte]
  have hIk1 : ∀ p ∈ E₁ ∪ F₁, Ik p = v₁ := fun p hp => by
    have hnot : p ∉ E₀ ∪ F₀ := by
      intro hm
      rcases Finset.mem_union.mp hm with h0 | hF0
      · rcases Finset.mem_union.mp hp with h1 | hF1
        · exact Finset.disjoint_left.mp hE01 h0 h1
        · exact Finset.disjoint_left.mp hE0F1 h0 hF1
      · rcases Finset.mem_union.mp hp with h1 | hF1
        · exact Finset.disjoint_left.mp hE1F0 h1 hF0
        · exact Finset.disjoint_left.mp hF01 hF0 hF1
    simp only [Ik, hnot, ↓reduceIte]
  obtain ⟨r₀, hr₀_inp, hr₀_sync, p, hp_dec0⟩ :=
    task_lower_exists_zero_twoStep_aux hΔ he1 hef hf'2 hf'f hn hres hfast hne
      k (Nat.le_refl k) E₀ E₁ F₀ F₁ hE01 hE0F0 hE0F1 hE1F0 hE1F1 hF01 hpart
      hE0c hE1c hF0c hF1c Ik hIk0 hIk1
  -- Lift `r₀` to configuration `I` where `F₀` proposes `v₀` and `Π \ F₀` proposes `v₁`.
  let I : P → V := fun x => if x ∈ F₀ then v₀ else v₁
  have hlift := eFaultySync_start_of_agree_compl hΔ hr₀_sync (I' := I) (fun x hx => by
    rw [hr₀_inp]; simp [I, Ik, hx])
  let r : TaskRun P V := { r₀ with inp := I }
  have hr_dec0 : r.IsTwoStepDeciding π Δ p v₀ :=
    show (p, v₀) ∈ (r.stateAfter π (2 * Δ)).decisions from hlift.2 (2 * Δ) ▸ hp_dec0
  have hp_notE0 : p ∉ E₀ := eFaultySync_decision_not_mem hΔ hlift.1 hr_dec0
  -- Choose `E ⊇ F₀` disjoint from `E₀` of size `e`, and let `F = Π \ (E ∪ E₀)` (size `f' - 1 ≥ 1`).
  have hF0_sub_compl : F₀ ⊆ Finset.univ \ E₀ := hF0_sub.trans Finset.sdiff_subset
  obtain ⟨E_ext, hE_ext_sub, hE_ext_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ \ E₀) \ F₀) (n := e - F₀.card)
      (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF0_sub_compl,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hE0c, hF0c]; omega)
  let E : Finset P := F₀ ∪ E_ext
  have hF0_E_ext : Disjoint F₀ E_ext :=
    Finset.disjoint_of_subset_right hE_ext_sub Finset.disjoint_sdiff
  have hEc : E.card = e := by
    rw [Finset.card_union_of_disjoint hF0_E_ext, hE_ext_card]; omega
  have hE0E : Disjoint E₀ E :=
    Finset.disjoint_union_right.mpr
      ⟨hE0F0, Finset.disjoint_of_subset_right
        (hE_ext_sub.trans Finset.sdiff_subset) Finset.disjoint_sdiff⟩
  let F : Finset P := Finset.univ \ (E₀ ∪ E)
  have hFc : F.card = f' - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_union_of_disjoint hE0E, hE0c, hEc]; omega
  obtain ⟨p', hp'F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hp'_notE : p' ∉ E := fun hm =>
    (Finset.mem_sdiff.mp hp'F).2 (Finset.mem_union_right _ hm)
  have hI_complE : ∀ q, q ∉ E → I q = v₁ := fun q hq => by
    have hqF0 : q ∉ F₀ := fun hm => hq (Finset.mem_union_left _ hm)
    simp [I, hqF0]
  obtain ⟨r', hr'_inp, hr'_sync, w', hw'⟩ :=
    hfast.unanimous_twoStep E hEc I v₁ hI_complE p' hp'_notE
  have hcomplE : (Finset.univ \ E).Nonempty :=
    ⟨p', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp'_notE⟩⟩
  obtain ⟨q', hq'_notE, hq'_eq⟩ :=
    eFaultySync_validity_compl hΔ hres hr'_sync (hEc ▸ hef) hcomplE hw'
  have hw'_eq : w' = v₁ := by rw [← hq'_eq, hr'_inp]; exact hI_complE q' hq'_notE
  subst hw'_eq
  let C : Finset P := insert p F
  have hCf : C.card ≤ f := by
    have h1 : C.card ≤ F.card + 1 := Finset.card_insert_le p F
    omega
  have hAlive_ne : (Finset.univ \ C).Nonempty := by
    refine Finset.card_pos.mp ?_
    have h1 : C.card ≤ F.card + 1 := Finset.card_insert_le p F
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
  have hE0F : Disjoint E₀ F :=
    Finset.disjoint_of_subset_left Finset.subset_union_left Finset.disjoint_sdiff
  have hEF : Disjoint E F :=
    Finset.disjoint_of_subset_left Finset.subset_union_right Finset.disjoint_sdiff
  have hpart_EF : E₀ ∪ E ∪ F = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hp_EF : p ∈ E ∪ F := by
    have hpa : p ∈ E₀ ∪ E ∪ F := by rw [hpart_EF]; exact Finset.mem_univ p
    rcases Finset.mem_union.mp hpa with h01 | hF
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact False.elim (hp_notE0 h0)
      · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ hF
  exact task_splice_contradiction hΔ hres hE0E hE0F hEF hpart_EF
    (Finset.subset_insert p F) hCf hAlive_ne hr'_inp rfl hr'_sync hlift.1
    (Finset.mem_insert_of_mem hp'F) (Finset.mem_union_right _ hp'F)
    (Finset.mem_insert_self p F) hp_EF hw' hr_dec0 hne.symm

end Papers.arxiv_2505_03627
