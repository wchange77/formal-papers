module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Függer, Thomas Nowak, "Asymptotic
   Subspace Consensus in Dynamic Networks", arXiv:2602.19121, https://arxiv.org/abs/2602.19121.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19121.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# From `k`-Rooted to `k`-Broadcastable Communication Graphs

Unconditional formalization of the reductions from `k`-rooted communication graph products to
`k`-broadcastable communication graphs in `arXiv:2602.19121`, Section 2 (`main.tex:401-431`).

## Main results

* `Papers.arxiv_2602_19121.listProd_isKBroadcastable_of_pow_bound`: the elementary polynomial
  bound (`main.tex:413-424`), showing any product of at least `n ^ (k + 1)` `k`-rooted graphs
  is `k`-broadcastable.
* `Papers.arxiv_2602_19121.listProd_isKBroadcastable_of_pi_bound`: Theorem 1
  (`thm:rooted:to:broadcastable`, `main.tex:428-431`, citing El-Hayek, Henzinger, and Schmid
  2023, Theorem 32), proved unconditionally under standard Lean axioms: any product of at least
  `((π ^ 2 + 6) / 6) * n + 1` `k`-rooted graphs is `k`-broadcastable.
* `Papers.arxiv_2602_19121.rangeProd_isKBroadcastable_of_pi_bound`: `rangeProd` formulation
  for contiguous slices of a graph sequence, including the exact integer period
  `relayPeriod n := Nat.floor (((π ^ 2 + 6) / 6) * n) + 1 ≤ ((π ^ 2 + 6) / 6) * n + 1`.
-/

namespace Papers.arxiv_2602_19121

public section

/-! ### Part 1: Elementary `n ^ (k + 1)` Polynomial Bound (`main.tex:413-424`) -/

private theorem inClosed_intersects_rootSet {n k : ℕ} {G : CommGraph n} {M : Finset (Fin n)}
    (hM : G.IsRootSet k M) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hclosed : ∀ u v : Fin n, G.edge u v → v ∈ S → u ∈ S) :
    ∃ r ∈ M, r ∈ S := by
  obtain ⟨v₀, hv₀⟩ := hS
  obtain ⟨r, hrM, hreach⟩ := hM.2 v₀
  have hmem : ∀ {a b : Fin n}, G.Reachable a b → b ∈ S → a ∈ S := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hbc ih => intro hc; exact ih (hclosed _ _ hbc hc)
  exact ⟨r, hrM, hmem hreach hv₀⟩

private theorem outReach_strict_grow_of_rootSet {n k : ℕ} {G : CommGraph n}
    {M S : Finset (Fin n)} (hM : G.IsRootSet k M) (hMS : M ⊆ S) (hS : S ≠ Finset.univ) :
    ∃ x ∈ S, ∃ y, y ∉ S ∧ G.edge x y := by
  classical
  have hcomp_ne : (Finset.univ \ S).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hS (Finset.Subset.antisymm (Finset.subset_univ _) hempty)
  by_contra hno
  push Not at hno
  have hclosed : ∀ u v : Fin n, G.edge u v → v ∈ Finset.univ \ S → u ∈ Finset.univ \ S := by
    intro u v huv hv
    rw [Finset.mem_sdiff] at hv ⊢
    refine ⟨Finset.mem_univ u, fun hu ↦ ?_⟩
    exact hno u hu v hv.2 huv
  obtain ⟨r, hrM, hrC⟩ := inClosed_intersects_rootSet hM hcomp_ne hclosed
  exact (Finset.mem_sdiff.mp hrC).2 (hMS hrM)

private noncomputable def reachOut {n : ℕ} (H : CommGraph n) (M : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i ∈ M, H.edge i j

private theorem mem_reachOut {n : ℕ} {H : CommGraph n} {M : Finset (Fin n)} {j : Fin n} :
    j ∈ reachOut H M ↔ ∃ i ∈ M, H.edge i j := by
  classical
  simp [reachOut]

private theorem reachOut_mono_comp_right {n : ℕ} (H G : CommGraph n) (M : Finset (Fin n)) :
    reachOut H M ⊆ reachOut (H.comp G) M := by
  intro j hj
  rw [mem_reachOut] at hj ⊢
  obtain ⟨i, hiM, hij⟩ := hj
  exact ⟨i, hiM, CommGraph.edge_comp_of_left hij⟩

private theorem reachOut_strict_grow {n k : ℕ} {H G : CommGraph n} {M : Finset (Fin n)}
    (hG : G.IsRootSet k M) (hnot : reachOut H M ≠ Finset.univ) :
    (reachOut H M).card < (reachOut (H.comp G) M).card := by
  have hMsub : M ⊆ reachOut H M := fun i hi ↦ mem_reachOut.mpr ⟨i, hi, H.refl i⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := outReach_strict_grow_of_rootSet hG hMsub hnot
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (reachOut_mono_comp_right H G M)]
  refine ⟨y, ?_, hy⟩
  rw [mem_reachOut] at hx ⊢
  obtain ⟨i, hiM, hix⟩ := hx
  exact ⟨i, hiM, ⟨x, hix, hxy⟩⟩

private theorem listProd_broadcast_of_count_rootSet {n k : ℕ} (M : Finset (Fin n))
    (hMcard : M.card ≤ k) (Gs : List (CommGraph n)) :
    ∀ H : CommGraph n,
      n ≤ (reachOut H M).card +
        (Gs.filter fun G ↦ by classical exact decide (G.IsRootSet k M)).length →
      (H.comp (CommGraph.listProd Gs)).IsBroadcastSet k M := by
  classical
  induction Gs with
  | nil =>
    intro H hlen
    simp only [List.filter_nil, List.length_nil, Nat.add_zero, CommGraph.listProd_nil,
      CommGraph.comp_id] at hlen ⊢
    refine ⟨hMcard, fun j ↦ ?_⟩
    have huniv : reachOut H M = Finset.univ :=
      Finset.eq_univ_of_card _
        (le_antisymm (Finset.card_le_univ (reachOut H M)) (by simpa using hlen))
    exact mem_reachOut.mp (by rw [huniv]; exact Finset.mem_univ j)
  | cons G Gs ih =>
    intro H hlen
    rw [CommGraph.listProd_cons, ← CommGraph.comp_assoc]
    apply ih (H.comp G)
    by_cases hG : G.IsRootSet k M
    · have hflt : ((G :: Gs).filter fun G' ↦ decide (G'.IsRootSet k M)).length =
          (Gs.filter fun G' ↦ decide (G'.IsRootSet k M)).length + 1 := by
        simp [hG]
      rw [hflt] at hlen
      by_cases huniv : reachOut H M = Finset.univ
      · have hle : n ≤ (reachOut (H.comp G) M).card := by
          calc
            n = (Finset.univ : Finset (Fin n)).card := by simp
            _ = (reachOut H M).card := by rw [huniv]
            _ ≤ (reachOut (H.comp G) M).card := Finset.card_le_card (reachOut_mono_comp_right H G M)
        omega
      · have hlt := reachOut_strict_grow hG huniv
        omega
    · have hflt : ((G :: Gs).filter fun G' ↦ decide (G'.IsRootSet k M)).length =
          (Gs.filter fun G' ↦ decide (G'.IsRootSet k M)).length := by
        simp [hG]
      rw [hflt] at hlen
      have hmono := Finset.card_le_card (reachOut_mono_comp_right H G M)
      omega

/-- Elementary polynomial bound (`main.tex:413-424`): any product of at least `n ^ (k + 1)`
`k`-rooted communication graphs on `n ≥ 1` processes is `k`-broadcastable. -/
theorem listProd_isKBroadcastable_of_pow_bound {n k : ℕ}
    (Gs : List (CommGraph n)) (hroot : ∀ G ∈ Gs, G.IsKRooted k)
    (hlen : n ^ (k + 1) ≤ Gs.length) :
    (CommGraph.listProd Gs).IsKBroadcastable k := by
  classical
  by_cases hkn : n ≤ k
  · refine ⟨Finset.univ, by simpa using hkn, fun j ↦
      ⟨j, Finset.mem_univ j, (CommGraph.listProd Gs).refl j⟩⟩
  · push Not at hkn
    -- Every `G ∈ Gs` has a root set of exact size `k` (pad any root set of size `≤ k`).
    have hrootEq : ∀ G ∈ Gs, ∃ M : Finset (Fin n), M.card = k ∧ G.IsRootSet k M := by
      intro G hG
      obtain ⟨M₀, hM₀card, hM₀cov⟩ := hroot G hG
      obtain ⟨M, hsub, hcard⟩ :=
        Finset.exists_superset_card_eq hM₀card (by simpa using hkn.le)
      exact ⟨M, hcard, hcard.le, fun j ↦ let ⟨i, hi, hij⟩ := hM₀cov j; ⟨i, hsub hi, hij⟩⟩
    let family : Finset (Finset (Fin n)) := Finset.powersetCard k Finset.univ
    have hfam_card : family.card ≤ n ^ k := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_le_pow n k
    have hsum_ge : Gs.length ≤
        ∑ M ∈ family, (Gs.filter fun G ↦ decide (G.IsRootSet k M)).length := by
      have h1 : ∀ G ∈ Gs, 1 ≤ ∑ M ∈ family, if G.IsRootSet k M then 1 else 0 := by
        intro G hG
        obtain ⟨M, hcard, hM⟩ := hrootEq G hG
        have hMmem : M ∈ family := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ M, hcard⟩
        calc
          1 = (if G.IsRootSet k M then 1 else 0) := by simp [hM]
          _ ≤ ∑ M' ∈ family, (if G.IsRootSet k M' then 1 else 0) :=
            Finset.single_le_sum (f := fun M' ↦ if G.IsRootSet k M' then 1 else 0)
              (fun _ _ ↦ Nat.zero_le _) hMmem
      have h2 : Gs.length = (Gs.map fun _ ↦ (1 : ℕ)).sum := by simp
      calc
        Gs.length = (Gs.map fun _ ↦ (1 : ℕ)).sum := h2
        _ ≤ (Gs.map fun G ↦ ∑ M ∈ family, if G.IsRootSet k M then 1 else 0).sum := by
          clear h2 hfam_card hlen hrootEq
          induction Gs with
          | nil => simp
          | cons G Gs' ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (h1 G List.mem_cons_self)
              (ih (fun G' hG' ↦ hroot G' (List.mem_cons_of_mem _ hG'))
                (fun G' hG' ↦ h1 G' (List.mem_cons_of_mem _ hG')))
        _ = ∑ M ∈ family, (Gs.filter fun G ↦ decide (G.IsRootSet k M)).length := by
          clear hroot h1 h2 hfam_card hlen hrootEq
          induction Gs with
          | nil => simp
          | cons G Gs' ih =>
            simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun M _ ↦ ?_
            by_cases hM : G.IsRootSet k M <;> simp [hM, Nat.add_comm]
    have hfam_ne : family.Nonempty := by
      obtain ⟨M, _, hcard⟩ :=
        Finset.exists_superset_card_eq (s := (∅ : Finset (Fin n))) (by simp)
          (by simpa using hkn.le)
      exact ⟨M, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ M, hcard⟩⟩
    have hexM : ∃ M ∈ family, n ≤ (Gs.filter fun G ↦ decide (G.IsRootSet k M)).length := by
      by_contra hlt
      push Not at hlt
      have hsum_lt : (∑ M ∈ family, (Gs.filter fun G ↦ decide (G.IsRootSet k M)).length) <
          family.card * n := by
        calc
          ∑ M ∈ family, (Gs.filter fun G ↦ decide (G.IsRootSet k M)).length
              < ∑ _M ∈ family, n := Finset.sum_lt_sum_of_nonempty hfam_ne hlt
          _ = family.card * n := by simp
      have hpow : family.card * n ≤ n ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right n hfam_card
      omega
    obtain ⟨M, hMmem, hMcount⟩ := hexM
    have hMcard : M.card = k := (Finset.mem_powersetCard.mp hMmem).2
    have hbc := listProd_broadcast_of_count_rootSet M hMcard.le Gs (CommGraph.id n) (by omega)
    rw [CommGraph.id_comp] at hbc
    exact ⟨M, hbc⟩

/-! ### Part 2: Half-Integral 2-Packing via König's Theorem (`CslibFrontier`) -/

/-- From any bipartite matching `B` on a symmetric irreflexive graph `(α, adj)`, extract a
vertex-disjoint undirected matching `P ⊆ B` with `B.card ≤ 3 * P.card`. -/
private theorem exists_undirectedMatching_subset_of_bipartite {α : Type*}
    {adj : α → α → Prop} (hirr : ∀ u, ¬ adj u u)
    (B : Finset (α × α))
    (hB_adj : ∀ e ∈ B, adj e.1 e.2)
    (hB_left : ∀ u v₁ v₂, (u, v₁) ∈ B → (u, v₂) ∈ B → v₁ = v₂)
    (hB_right : ∀ u₁ u₂ v, (u₁, v) ∈ B → (u₂, v) ∈ B → u₁ = u₂) :
    ∃ P : Finset (α × α),
      P ⊆ B ∧
      (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      B.card ≤ 3 * P.card := by
  classical
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | _ m ih =>
    by_cases hempty : B = ∅
    · subst hempty
      simp only [Finset.card_empty] at hcard
      subst hcard
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · obtain ⟨⟨u, v⟩, huv⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have _hne : u ≠ v := fun h ↦ hirr u (h ▸ hB_adj (u, v) huv)
      let B' : Finset (α × α) := B.filter fun e ↦ e.1 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ u ∧ e.2 ≠ v
      have hB'sub : B' ⊆ B := Finset.filter_subset _ _
      have hnotmem : (u, v) ∉ B' := by simp [B']
      have hB'lt : B'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_of_subset hB'sub |>.mpr ⟨(u, v), huv, hnotmem⟩)
      have hdiff_le : (B \ B').card ≤ 3 := by
        let S₁ : Finset (α × α) := {(u, v)}
        let S₂ : Finset (α × α) := B.filter fun e ↦ e.1 = v
        let S₃ : Finset (α × α) := B.filter fun e ↦ e.2 = u
        have hsub : B \ B' ⊆ S₁ ∪ (S₂ ∪ S₃) := by
          intro e he
          rw [Finset.mem_sdiff] at he
          rcases he with ⟨heB, henot⟩
          simp only [B', Finset.mem_filter, heB, true_and, not_and_or, not_not] at henot
          rw [Finset.mem_union, Finset.mem_union]
          rcases henot with h1 | h2 | h3 | h4
          · left
            have : e.2 = v := hB_left u e.2 v (by rwa [← h1]) huv
            exact Finset.mem_singleton.mpr (Prod.ext h1 this)
          · right; left
            exact Finset.mem_filter.mpr ⟨heB, h2⟩
          · right; right
            exact Finset.mem_filter.mpr ⟨heB, h3⟩
          · left
            have : e.1 = u := hB_right e.1 u v (by rwa [← h4]) huv
            exact Finset.mem_singleton.mpr (Prod.ext this h4)
        have hS₁ : S₁.card ≤ 1 := by simp [S₁]
        have hS₂ : S₂.card ≤ 1 := by
          rw [Finset.card_le_one]
          rintro ⟨a₁, b₁⟩ he₁ ⟨a₂, b₂⟩ he₂
          simp only [S₂, Finset.mem_filter] at he₁ he₂
          rcases he₁ with ⟨he₁B, rfl⟩
          rcases he₂ with ⟨he₂B, rfl⟩
          exact Prod.ext rfl (hB_left _ _ _ he₁B he₂B)
        have hS₃ : S₃.card ≤ 1 := by
          rw [Finset.card_le_one]
          rintro ⟨a₁, b₁⟩ he₁ ⟨a₂, b₂⟩ he₂
          simp only [S₃, Finset.mem_filter] at he₁ he₂
          rcases he₁ with ⟨he₁B, rfl⟩
          rcases he₂ with ⟨he₂B, rfl⟩
          exact Prod.ext (hB_right _ _ _ he₁B he₂B) rfl
        calc
          (B \ B').card ≤ (S₁ ∪ (S₂ ∪ S₃)).card := Finset.card_le_card hsub
          _ ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
          _ ≤ S₁.card + (S₂.card + S₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ 3 := by omega
      have hB_le : B.card ≤ B'.card + 3 := by
        have := Finset.card_sdiff_add_card_eq_card hB'sub
        omega
      obtain ⟨P', hP'sub, hP'disj, hP'card⟩ :=
        ih B'.card hB'lt B'
          (fun e he ↦ hB_adj e (hB'sub he))
          (fun a b₁ b₂ h₁ h₂ ↦ hB_left a b₁ b₂ (hB'sub h₁) (hB'sub h₂))
          (fun a₁ a₂ b h₁ h₂ ↦ hB_right a₁ a₂ b (hB'sub h₁) (hB'sub h₂))
          rfl
      have huv_not_P' : (u, v) ∉ P' := fun h ↦ hnotmem (hP'sub h)
      refine ⟨insert (u, v) P', Finset.insert_subset huv (hP'sub.trans hB'sub), ?_, ?_⟩
      · intro e₁ he₁ e₂ he₂ hne12
        rw [Finset.mem_insert] at he₁ he₂
        rcases he₁ with rfl | he₁' <;> rcases he₂ with rfl | he₂'
        · exact absurd rfl hne12
        · have hmem := (Finset.mem_filter.mp (hP'sub he₂')).2
          exact ⟨hmem.1.symm, hmem.2.2.1.symm, hmem.2.1.symm, hmem.2.2.2.symm⟩
        · have hmem := (Finset.mem_filter.mp (hP'sub he₁')).2
          exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩
        · exact hP'disj e₁ he₁' e₂ he₂' hne12
      · rw [Finset.card_insert_of_notMem huv_not_P']
        omega

/-- From a finite family of non-empty sets `A : M → Finset (Fin n)` with minimum hitting set
size bounded below by `τ` (every hitting set has size `≥ τ`), there exists a half-integral
2-packing `w : Fin n → ℕ` supported on `M` with `∑_{u ∈ M, x ∈ A u} w u ≤ 2` for all `x` and
`3 * τ ≤ M.card + ∑_{u ∈ M} w u`. -/
private theorem exists_twoPacking_of_minHittingSet {n : ℕ} (M : Finset (Fin n))
    (A : Fin n → Finset (Fin n)) (hAne : ∀ u ∈ M, (A u).Nonempty)
    (τ : ℕ) (hτ : ∀ H : Finset (Fin n), (∀ u ∈ M, (H ∩ A u).Nonempty) → τ ≤ H.card) :
    ∃ w : Fin n → ℕ,
      (∀ x : Fin n, (∑ u ∈ M.filter (fun u ↦ x ∈ A u), w u) ≤ 2) ∧
      3 * τ ≤ M.card + ∑ u ∈ M, w u := by
  classical
  induction hcard : M.card using Nat.strong_induction_on generalizing M τ with
  | _ m ih =>
    by_cases hdeg3 : ∃ x : Fin n, 3 ≤ (M.filter fun u ↦ x ∈ A u).card
    · -- Case 1: some element `x` hits at least 3 sets of `M`.
      obtain ⟨x, hx3⟩ := hdeg3
      let M' := M.filter fun u ↦ x ∉ A u
      have hM'sub : M' ⊆ M := Finset.filter_subset _ _
      have hpart : M'.card + (M.filter fun u ↦ x ∈ A u).card = M.card := by
        simpa [M', Nat.add_comm] using
          Finset.sum_filter_add_sum_filter_not M (fun u ↦ x ∈ A u) (fun _ ↦ (1 : ℕ))
      have hM'lt : M'.card < m := by omega
      have hτ' : ∀ H : Finset (Fin n), (∀ u ∈ M', (H ∩ A u).Nonempty) → τ - 1 ≤ H.card := by
        intro H hH
        have hHx : ∀ u ∈ M, ((insert x H) ∩ A u).Nonempty := by
          intro u hu
          by_cases hxu : x ∈ A u
          · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hxu⟩⟩
          · obtain ⟨y, hy⟩ := hH u (Finset.mem_filter.mpr ⟨hu, hxu⟩)
            rw [Finset.mem_inter] at hy
            exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hy.1, hy.2⟩⟩
        have hle := hτ (insert x H) hHx
        have hcard_ins : (insert x H).card ≤ H.card + 1 := Finset.card_insert_le x H
        omega
      obtain ⟨w', hw'pack, hw'sum⟩ :=
        ih M'.card hM'lt M' (fun u hu ↦ hAne u (hM'sub hu)) (τ - 1) hτ' rfl
      let w : Fin n → ℕ := fun u ↦ if u ∈ M' then w' u else 0
      refine ⟨w, ?_, ?_⟩
      · intro y
        have hsum_eq : (∑ u ∈ M.filter (fun u ↦ y ∈ A u), w u) =
            ∑ u ∈ M'.filter (fun u ↦ y ∈ A u), w' u := by
          calc
            ∑ u ∈ M.filter (fun u ↦ y ∈ A u), w u
                = ∑ u ∈ (M.filter (fun u ↦ y ∈ A u)).filter (fun u ↦ u ∈ M'), w' u := by
                  exact (Finset.sum_filter (s := M.filter (fun u ↦ y ∈ A u))
                    (p := fun u ↦ u ∈ M') (f := w')).symm
            _ = ∑ u ∈ M'.filter (fun u ↦ y ∈ A u), w' u := by
                  congr 1
                  ext u
                  simp only [Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨_, hy⟩, hu'⟩; exact ⟨hu', hy⟩
                  · rintro ⟨hu', hy⟩; exact ⟨⟨hM'sub hu', hy⟩, hu'⟩
        rw [hsum_eq]
        exact hw'pack y
      · have hsum_eq : ∑ u ∈ M, w u = ∑ u ∈ M', w' u := by
          calc
            ∑ u ∈ M, w u = ∑ u ∈ M.filter (fun u ↦ u ∈ M'), w' u := by
              simp only [w]
              rw [Finset.sum_filter]
            _ = ∑ u ∈ M', w' u := by
              congr 1
              ext u
              simp only [Finset.mem_filter]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hM'sub h, h⟩⟩
        rw [hsum_eq]
        omega
    · -- Case 2: every element `x` hits at most 2 sets of `M`.
      push Not at hdeg3
      have hdeg2 : ∀ x : Fin n, (M.filter fun u ↦ x ∈ A u).card ≤ 2 := fun x ↦
        Nat.lt_succ_iff.mp (hdeg3 x)
      -- Index `M` by `Fin m` via `M.equivFin`.
      let e : M ≃ Fin m := M.equivFin.trans (finCongr hcard)
      let idx : Fin m → Fin n := fun i ↦ (e.symm i).1
      have hidx_mem : ∀ i : Fin m, idx i ∈ M := fun i ↦ (e.symm i).2
      have hidx_inj : Function.Injective idx := fun i j hij ↦
        e.symm.injective (Subtype.ext hij)
      -- Symmetric irreflexive intersection graph on `Fin m`.
      let G : Fin m × Fin m → Bool :=
        fun p ↦ decide (p.1 ≠ p.2 ∧ (A (idx p.1) ∩ A (idx p.2)).Nonempty)
      let res := Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching G
      obtain ⟨hmax, hmin, hdual⟩ := Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching_correct G
      -- Extract vertex-disjoint matching `P ⊆ res.matching` with `res.matching.card ≤ 3 * P.card`.
      have hmatch := hmax.1
      obtain ⟨P, hPsub, hPdisj, hPcard⟩ :=
        exists_undirectedMatching_subset_of_bipartite (adj := fun i j : Fin m ↦ G (i, j) = true)
          (fun i hi ↦ by simp [G] at hi)
          res.matching
          (fun p hp ↦ hmatch.1 p hp)
          hmatch.2.1
          hmatch.2.2
      -- Build a hitting set of `M` of size `≤ m - P.card` using `P`.
      have hτ_le : τ + P.card ≤ m := by
        -- For each `p ∈ P`, pick a witness in `A (idx p.1) ∩ A (idx p.2)`.
        have hP_inter : ∀ p ∈ P, (A (idx p.1) ∩ A (idx p.2)).Nonempty := by
          intro p hp
          have hg := hmatch.1 p (hPsub hp)
          simp only [G, decide_eq_true_eq] at hg
          exact hg.2
        have hP_ne : ∀ p ∈ P, p.1 ≠ p.2 := by
          intro p hp
          have hg := hmatch.1 p (hPsub hp)
          simp only [G, decide_eq_true_eq] at hg
          exact hg.1
        let matchedVerts : Finset (Fin m) := P.biUnion fun p ↦ {p.1, p.2}
        have hmv_card : matchedVerts.card = 2 * P.card := by
          rw [Finset.card_biUnion]
          · calc
              ∑ p ∈ P, ({p.1, p.2} : Finset (Fin m)).card = ∑ _p ∈ P, 2 := by
                refine Finset.sum_congr rfl fun p hp ↦ ?_
                exact Finset.card_pair (hP_ne p hp)
              _ = 2 * P.card := by simp [Nat.mul_comm]
          · intro p₁ hp₁ p₂ hp₂ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro z hz₁ hz₂
            have hd := hPdisj p₁ hp₁ p₂ hp₂ hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
            rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
            · exact hd.1 h
            · exact hd.2.1 h
            · exact hd.2.2.1 h
            · exact hd.2.2.2 h
        let unmatched : Finset (Fin m) := Finset.univ \ matchedVerts
        have hunm_card : unmatched.card = m - 2 * P.card := by
          simp [unmatched, Finset.card_sdiff, hmv_card]
        let pickPair : Fin m × Fin m → Fin n := fun p ↦
          if h : (A (idx p.1) ∩ A (idx p.2)).Nonempty then h.choose else idx p.1
        let pickSingle : Fin m → Fin n := fun i ↦ (hAne (idx i) (hidx_mem i)).choose
        let H : Finset (Fin n) := P.image pickPair ∪ unmatched.image pickSingle
        have hH_hits : ∀ u ∈ M, (H ∩ A u).Nonempty := by
          intro u hu
          let i : Fin m := e ⟨u, hu⟩
          have hi_eq : idx i = u := by simp [idx, i]
          by_cases him : i ∈ matchedVerts
          · rw [Finset.mem_biUnion] at him
            obtain ⟨p, hpP, hip⟩ := him
            have hpne := hP_inter p hpP
            refine ⟨pickPair p, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
            · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpP)
            · simp only [pickPair, hpne, ↓reduceDIte]
              have hmem := hpne.choose_spec
              rw [Finset.mem_inter] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hip
              rcases hip with hip | hip
              · rw [← hi_eq, hip]; exact hmem.1
              · rw [← hi_eq, hip]; exact hmem.2
          · refine ⟨pickSingle i, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
            · exact Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, him⟩))
            · exact hi_eq ▸ (hAne (idx i) (hidx_mem i)).choose_spec
        have hH_le : H.card ≤ P.card + unmatched.card := by
          calc
            H.card ≤ (P.image pickPair).card + (unmatched.image pickSingle).card :=
              Finset.card_union_le _ _
            _ ≤ P.card + unmatched.card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
        have h2P_le : 2 * P.card ≤ m := by
          rw [← hmv_card]
          simpa using Finset.card_le_univ matchedVerts
        have hτH := hτ H hH_hits
        omega
      -- Define half-integral weights `w(u) = 2 - 1_{i ∈ L} - 1_{i ∈ R}` on `M` (0 outside `M`).
      let cFun : Fin m → ℕ := fun i ↦
        (if i ∈ res.cover.left then 1 else 0) + (if i ∈ res.cover.right then 1 else 0)
      have hc_le_two : ∀ i : Fin m, cFun i ≤ 2 := fun i ↦ by
        simp only [cFun]
        split_ifs <;> omega
      have hc_edge : ∀ i j : Fin m, G (i, j) = true → 2 ≤ cFun i + cFun j := by
        intro i j hij
        have hji : G (j, i) = true := by
          simp only [G, decide_eq_true_eq] at hij ⊢
          exact ⟨hij.1.symm, by rw [Finset.inter_comm]; exact hij.2⟩
        have h1 := hmin.1 i j hij
        have h2 := hmin.1 j i hji
        simp only [cFun, res]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
        · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
        · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
        · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
      let w : Fin n → ℕ := fun u ↦ if hu : u ∈ M then 2 - cFun (e ⟨u, hu⟩) else 0
      refine ⟨w, ?_, ?_⟩
      · intro x
        let Sx := M.filter fun u ↦ x ∈ A u
        have hSx_card := hdeg2 x
        rcases Nat.lt_or_eq_of_le hSx_card with hlt | heq
        · -- `Sx.card ≤ 1`
          have hle1 : Sx.card ≤ 1 := Nat.lt_succ_iff.mp hlt
          by_cases h0 : Sx = ∅
          · simp [Sx, h0]
          · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr h0
            have hsing : Sx = {u} :=
              Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun v hv ↦
                Finset.card_le_one.mp hle1 v hv u hu⟩
            change ∑ u' ∈ Sx, w u' ≤ 2
            rw [hsing, Finset.sum_singleton]
            simp only [w]
            split_ifs <;> omega
        · -- `Sx.card = 2`
          obtain ⟨u, v, huv_ne, hpair⟩ := Finset.card_eq_two.mp heq
          have hpair' : Sx = {u, v} := hpair
          change ∑ u' ∈ Sx, w u' ≤ 2
          rw [hpair', Finset.sum_pair huv_ne]
          have huSx : u ∈ Sx := hpair' ▸ Finset.mem_insert_self u {v}
          have hvSx : v ∈ Sx := hpair' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
          have huM : u ∈ M := (Finset.mem_filter.mp huSx).1
          have hvM : v ∈ M := (Finset.mem_filter.mp hvSx).1
          have hxu : x ∈ A u := (Finset.mem_filter.mp huSx).2
          have hxv : x ∈ A v := (Finset.mem_filter.mp hvSx).2
          let iu := e ⟨u, huM⟩
          let iv := e ⟨v, hvM⟩
          have hne_i : iu ≠ iv := fun h ↦ by
            have := e.injective h
            exact huv_ne (congrArg Subtype.val this)
          have hGuv : G (iu, iv) = true := by
            simp only [G, decide_eq_true_eq]
            refine ⟨hne_i, ⟨x, Finset.mem_inter.mpr ?_⟩⟩
            have hiu : idx iu = u := by simp [idx, iu]
            have hiv : idx iv = v := by simp [idx, iv]
            rw [hiu, hiv]
            exact ⟨hxu, hxv⟩
          have hcedge := hc_edge iu iv hGuv
          have hcu := hc_le_two iu
          have hcv := hc_le_two iv
          simp only [w, huM, hvM, ↓reduceDIte]
          change (2 - cFun iu) + (2 - cFun iv) ≤ 2
          omega
      · -- Sum of weights: `∑ u ∈ M, w u = 2 * m - (L.card + R.card) = 2 * m - res.matching.card`.
        have hsum_c : ∑ i : Fin m, cFun i = res.cover.size := by
          simp only [cFun, Cslib.Algorithms.Lean.MaxFlow.VertexCover.size, Finset.sum_add_distrib,
            Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        have hsum_w : (∑ u ∈ M, w u) + ∑ i : Fin m, cFun i = 2 * m := by
          have hrew : ∑ u ∈ M, w u = ∑ i : Fin m, (2 - cFun i) := by
            rw [← Finset.sum_attach M]
            refine Finset.sum_equiv e (by simp) fun a _ ↦ ?_
            simp only [w, a.2, ↓reduceDIte]
          rw [hrew, ← Finset.sum_add_distrib]
          calc
            ∑ i : Fin m, ((2 - cFun i) + cFun i) = ∑ _i : Fin m, 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hc_le_two i)
            _ = 2 * m := by simp [Nat.mul_comm]
        have hdual' : res.matching.card = res.cover.size := hdual
        rw [hsum_c, ← hdual'] at hsum_w
        omega

/-! ### Part 3: Weighted Backward Double-Counting and Halving Reduction -/

/-- Backward reachability set `A_r(u) = {x ∈ [n] | (x, u) ∈ rangeProd G (s - r) r}` for a
suffix of length `L` of `G`. -/
private noncomputable def backSet {n : ℕ} (G : ℕ → CommGraph n) (start L r : ℕ) (u : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x ↦ (CommGraph.rangeProd G (start + (L - r)) r).edge x u

private theorem mem_backSet {n : ℕ} (G : ℕ → CommGraph n) (start L r : ℕ) (u x : Fin n) :
    x ∈ backSet G start L r u ↔ (CommGraph.rangeProd G (start + (L - r)) r).edge x u := by
  classical
  simp [backSet]

private theorem backSet_zero {n : ℕ} (G : ℕ → CommGraph n) (start L : ℕ) (u : Fin n) :
    backSet G start L 0 u = {u} := by
  ext x
  simp [mem_backSet, CommGraph.rangeProd_zero, CommGraph.edge_id]

private theorem self_mem_backSet {n : ℕ} (G : ℕ → CommGraph n) (start L r : ℕ) (u : Fin n) :
    u ∈ backSet G start L r u :=
  (mem_backSet G start L r u u).mpr ((CommGraph.rangeProd G (start + (L - r)) r).refl u)

private theorem backSet_step_subset {n : ℕ} (G : ℕ → CommGraph n) (start L r : ℕ) (hr : r < L)
    (u : Fin n) : backSet G start L r u ⊆ backSet G start L (r + 1) u := by
  intro x hx
  rw [mem_backSet] at hx ⊢
  have hidx : start + (L - (r + 1)) + 1 = start + (L - r) := by omega
  rw [CommGraph.rangeProd_succ, hidx]
  exact CommGraph.edge_comp_of_right hx

private theorem backSet_mono {n : ℕ} (G : ℕ → CommGraph n) (start L : ℕ)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2L : r₂ ≤ L) (u : Fin n) :
    backSet G start L r₁ u ⊆ backSet G start L r₂ u := by
  induction h12 with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    exact (ih (Nat.le_of_succ_le h2L)).trans (backSet_step_subset G start L m h2L u)

private theorem backSet_le_subset {n : ℕ} (G : ℕ → CommGraph n) (start L r : ℕ) (hr : r ≤ L)
    (u : Fin n) : backSet G start L r u ⊆ backSet G start L L u :=
  backSet_mono G start L hr le_rfl u

private theorem backSet_inClosed_of_eq {n : ℕ} (G : ℕ → CommGraph n) (start L r : ℕ) (hr : r < L)
    (u : Fin n) (heq : backSet G start L (r + 1) u = backSet G start L r u) :
    ∀ x y : Fin n, (G (start + (L - (r + 1)))).edge x y →
      y ∈ backSet G start L r u → x ∈ backSet G start L r u := by
  intro x y hxy hy
  rw [← heq, mem_backSet]
  have hidx : start + (L - (r + 1)) + 1 = start + (L - r) := by omega
  rw [CommGraph.rangeProd_succ, hidx]
  exact ⟨y, hxy, (mem_backSet G start L r u y).mp hy⟩

/-- Weighted double-counting bound (Lemma A): for any 2-packing `w` of the backward sets
`A_L(u)` over `u ∈ M` across `L` consecutive `k`-rooted graphs,
`(L + 1) * ∑_{u ∈ M} w u ≤ 2 * n + 2 * k * L`. -/
private theorem weighted_double_counting_bound {n k : ℕ} (G : ℕ → CommGraph n) (start L : ℕ)
    (hroot : ∀ j < L, (G (start + j)).IsKRooted k)
    (M : Finset (Fin n)) (w : Fin n → ℕ)
    (hpack : ∀ x : Fin n, (∑ u ∈ M.filter (fun u ↦ x ∈ backSet G start L L u), w u) ≤ 2) :
    (L + 1) * (∑ u ∈ M, w u) ≤ 2 * n + 2 * k * L := by
  classical
  let W : ℕ := ∑ u ∈ M, w u
  let Phi : ℕ → ℕ := fun r ↦ ∑ u ∈ M, w u * (backSet G start L r u).card
  have hPhi0 : Phi 0 = W := by
    simp [Phi, W, backSet_zero]
  have hPhiL : Phi L ≤ 2 * n := by
    calc
      Phi L = ∑ u ∈ M, w u * ∑ x : Fin n, (if x ∈ backSet G start L L u then 1 else 0) := by
        simp only [Phi, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Nat.cast_id]
      _ = ∑ u ∈ M, ∑ x : Fin n, (if x ∈ backSet G start L L u then w u else 0) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
      _ = ∑ x : Fin n, ∑ u ∈ M, (if x ∈ backSet G start L L u then w u else 0) := Finset.sum_comm
      _ = ∑ x : Fin n, ∑ u ∈ M.filter (fun u ↦ x ∈ backSet G start L L u), w u := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_filter]
      _ ≤ ∑ _x : Fin n, 2 := Finset.sum_le_sum fun x _ ↦ hpack x
      _ = 2 * n := by simp [Nat.mul_comm]
  have hstep : ∀ r < L, Phi r + W ≤ Phi (r + 1) + 2 * k := by
    intro r hr
    obtain ⟨R, hR⟩ := hroot (L - (r + 1)) (by omega)
    let Mstuck := M.filter fun u ↦ backSet G start L (r + 1) u = backSet G start L r u
    let Mgrow := M.filter fun u ↦ backSet G start L (r + 1) u ≠ backSet G start L r u
    have hWsplit : (∑ u ∈ Mstuck, w u) + ∑ u ∈ Mgrow, w u = W := by
      simpa [Mstuck, Mgrow, W] using Finset.sum_filter_add_sum_filter_not
        M (fun u ↦ backSet G start L (r + 1) u = backSet G start L r u) w
    -- Every `u ∈ Mstuck` has `backSet G start L L u` intersecting `R`.
    have hstuck_hit : ∀ u ∈ Mstuck, ∃ x ∈ R, x ∈ backSet G start L L u := by
      intro u hu
      have heq := (Finset.mem_filter.mp hu).2
      have hne : (backSet G start L r u).Nonempty := ⟨u, self_mem_backSet G start L r u⟩
      obtain ⟨x, hxR, hxA⟩ :=
        inClosed_intersects_rootSet hR hne (backSet_inClosed_of_eq G start L r hr u heq)
      exact ⟨x, hxR, backSet_le_subset G start L r hr.le u hxA⟩
    have hstuck_le : ∑ u ∈ Mstuck, w u ≤ 2 * k := by
      calc
        ∑ u ∈ Mstuck, w u
            ≤ ∑ u ∈ Mstuck, ∑ x ∈ R, (if x ∈ backSet G start L L u then w u else 0) := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              obtain ⟨x, hxR, hxA⟩ := hstuck_hit u hu
              calc
                w u = (if x ∈ backSet G start L L u then w u else 0) := by simp [hxA]
                _ ≤ ∑ y ∈ R, (if y ∈ backSet G start L L u then w u else 0) :=
                  Finset.single_le_sum (f := fun y ↦ if y ∈ backSet G start L L u then w u else 0)
                    (fun _ _ ↦ Nat.zero_le _) hxR
        _ = ∑ x ∈ R, ∑ u ∈ Mstuck, (if x ∈ backSet G start L L u then w u else 0) := Finset.sum_comm
        _ ≤ ∑ x ∈ R, ∑ u ∈ M, (if x ∈ backSet G start L L u then w u else 0) := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ x ∈ R, ∑ u ∈ M.filter (fun u ↦ x ∈ backSet G start L L u), w u := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_filter]
        _ ≤ ∑ _x ∈ R, 2 := Finset.sum_le_sum fun x _ ↦ hpack x
        _ = 2 * R.card := by simp [Nat.mul_comm]
        _ ≤ 2 * k := Nat.mul_le_mul_left 2 hR.1
    have hgrow_le : Phi r + ∑ u ∈ Mgrow, w u ≤ Phi (r + 1) := by
      have hgrow_eq : ∑ u ∈ Mgrow, w u = ∑ u ∈ M,
          (if backSet G start L (r + 1) u ≠ backSet G start L r u then w u else 0) := by
        rw [Finset.sum_filter]
      rw [hgrow_eq]
      simp only [Phi]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hsub := backSet_step_subset G start L r hr u
      split_ifs with hne
      · have hlt : (backSet G start L r u).card < (backSet G start L (r + 1) u).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
        calc
          w u * (backSet G start L r u).card + w u = w u * ((backSet G start L r u).card + 1) := by
            ring
          _ ≤ w u * (backSet G start L (r + 1) u).card := Nat.mul_le_mul_left _ hlt
      · rw [Nat.add_zero]
        exact Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    omega
  have htele : ∀ r ≤ L, Phi 0 + r * W ≤ Phi r + 2 * k * r := by
    intro r hr
    induction r with
    | zero => simp
    | succ m ihm =>
      have h1 := ihm (Nat.le_of_succ_le hr)
      have h2 := hstep m hr
      have : (m + 1) * W = m * W + W := by ring
      have : 2 * k * (m + 1) = 2 * k * m + 2 * k := by ring
      omega
  have hfinal := htele L le_rfl
  rw [hPhi0] at hfinal
  have hmul : (L + 1) * W = W + L * W := by ring
  change (L + 1) * W ≤ 2 * n + 2 * k * L
  omega

/-- Single-phase halving reduction: given a broadcasting set of size `≤ k + d` (`d ≥ 1`)
for a suffix, prepending `L = (2 * (n - k)) / (3 * (d / 2) + 3 - d)` `k`-rooted graphs
yields a broadcasting set of size `≤ k + d / 2`. -/
private theorem phase_halving_step {n k d : ℕ} (hd : 1 ≤ d)
    (G : ℕ → CommGraph n) (start L : ℕ)
    (hL : L = (2 * (n - k)) / (3 * (d / 2) + 3 - d))
    (hroot : ∀ j < L, (G (start + j)).IsKRooted k)
    (M : Finset (Fin n)) (hMcard : M.card ≤ k + d) :
    ∃ M' : Finset (Fin n),
      M'.card ≤ k + d / 2 ∧
      ∀ u ∈ M, ∃ x ∈ M', (CommGraph.rangeProd G start L).edge x u := by
  classical
  let A : Fin n → Finset (Fin n) := fun u ↦ backSet G start L L u
  have hAne : ∀ u ∈ M, (A u).Nonempty := fun u _ ↦ ⟨u, self_mem_backSet G start L L u⟩
  -- Suppose for contradiction that no hitting set of size `≤ k + d / 2` exists.
  by_contra hno
  push Not at hno
  have hτ : ∀ H : Finset (Fin n), (∀ u ∈ M, (H ∩ A u).Nonempty) → k + d / 2 + 1 ≤ H.card := by
    intro H hH
    by_contra hlt
    push Not at hlt
    have hle : H.card ≤ k + d / 2 := Nat.lt_succ_iff.mp hlt
    obtain ⟨u, huM, hmiss⟩ := hno H hle
    obtain ⟨x, hx⟩ := hH u huM
    rw [Finset.mem_inter] at hx
    have hedge : (CommGraph.rangeProd G start L).edge x u := by
      have hmem := (mem_backSet G start L L u x).mp hx.2
      simpa [Nat.sub_self, Nat.add_zero] using hmem
    exact hmiss x hx.1 hedge
  obtain ⟨w, hw_pack, hw_sum⟩ := exists_twoPacking_of_minHittingSet M A hAne (k + d / 2 + 1) hτ
  have hW_bound := weighted_double_counting_bound G start L hroot M w hw_pack
  have hdenom_pos : 0 < 3 * (d / 2) + 3 - d := by omega
  have hL_lt : 2 * (n - k) < (3 * (d / 2) + 3 - d) * (L + 1) := by
    rw [hL]
    exact Nat.lt_mul_div_succ (2 * (n - k)) hdenom_pos
  have hmul_sum : (L + 1) * (3 * (k + d / 2 + 1)) ≤
      (L + 1) * M.card + (L + 1) * (∑ u ∈ M, w u) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (L + 1) hw_sum
  have hM_mul : (L + 1) * M.card ≤ (L + 1) * (k + d) := Nat.mul_le_mul_left _ hMcard
  have hcomb : (L + 1) * (3 * (k + d / 2 + 1)) ≤ (L + 1) * (k + d) + (2 * n + 2 * k * L) :=
    hmul_sum.trans (Nat.add_le_add hM_mul hW_bound)
  -- Simplify `(L + 1) * (3 * (d / 2) + 3 - d) ≤ 2 * (n - k)` (contradicting `hL_lt`).
  have hdiff_id : (L + 1) * (3 * (k + d / 2 + 1)) =
      (L + 1) * (k + d) + (L + 1) * (3 * (d / 2) + 3 - d) + (L + 1) * (2 * k) := by
    have hd_le : d ≤ 3 * (d / 2) + 3 := by omega
    zify [hd_le]
    ring
  have h2k_id : (L + 1) * (2 * k) = 2 * k + 2 * k * L := by ring
  have h_le_2nk : (L + 1) * (3 * (d / 2) + 3 - d) ≤ 2 * (n - k) := by
    omega
  rw [Nat.mul_comm] at h_le_2nk
  omega

/-- Total number of rounds required by the halving schedule to reduce excess `d` down to `0`. -/
private def halvingRounds (nk : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    let d' := d + 1
    halvingRounds nk (d' / 2) + (2 * nk) / (3 * (d' / 2) + 3 - d')
termination_by d => d
decreasing_by omega

/-- Real-valued upper-bound coefficient `f(d)` for `halvingRounds nk d ≤ f(d) * nk`. -/
private noncomputable def halvingCoeff : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
    let d' := d + 1
    halvingCoeff (d' / 2) + (2 : ℝ) / ((3 * (d' / 2) + 3 - d' : ℕ) : ℝ)
termination_by d => d
decreasing_by omega

private theorem halvingRounds_le_halvingCoeff (nk d : ℕ) :
    (halvingRounds nk d : ℝ) ≤ halvingCoeff d * (nk : ℝ) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    cases d with
    | zero => simp [halvingRounds, halvingCoeff]
    | succ d0 =>
      set d' := d0 + 1
      rw [halvingRounds, halvingCoeff]
      have hdiv_lt : d' / 2 < d' := Nat.div_lt_self (Nat.succ_pos d0) (by omega)
      have hih := ih (d' / 2) hdiv_lt
      have hdenom_pos : (0 : ℝ) < ((3 * (d' / 2) + 3 - d' : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 3 * (d' / 2) + 3 - d' by omega)
      have hfloor : (((2 * nk) / (3 * (d' / 2) + 3 - d') : ℕ) : ℝ) ≤
          (2 : ℝ) / ((3 * (d' / 2) + 3 - d' : ℕ) : ℝ) * (nk : ℝ) := by
        have h1 : (((2 * nk) / (3 * (d' / 2) + 3 - d') : ℕ) : ℝ) ≤
            ((2 * nk : ℕ) : ℝ) / ((3 * (d' / 2) + 3 - d' : ℕ) : ℝ) :=
          Nat.cast_div_le
        push_cast at h1
        linarith [show (2 : ℝ) * (nk : ℝ) / ((3 * (d' / 2) + 3 - d' : ℕ) : ℝ) =
          (2 : ℝ) / ((3 * (d' / 2) + 3 - d' : ℕ) : ℝ) * (nk : ℝ) by ring]
      have hsub : 3 * (d' / 2) + 3 - d' = 3 * ((d0 + 1) / 2) + 2 - d0 := by omega
      rw [hsub] at hfloor
      push_cast
      nlinarith

private theorem halvingCoeff_eq (d : ℕ) (hd : 1 ≤ d) :
    halvingCoeff d =
      halvingCoeff (d / 2) + (2 : ℝ) / ((3 * (d / 2) + 3 - d : ℕ) : ℝ) := by
  cases d with
  | zero => omega
  | succ d0 => rw [halvingCoeff]

/-- Inductive upper bound `halvingCoeff d ≤ 66 / 25 - 4 / (d + 1)` for all `d ≥ 8`. -/
private theorem halvingCoeff_le_inv (d : ℕ) (hd : 8 ≤ d) :
    halvingCoeff d ≤ (66 : ℝ) / 25 - 4 / ((d : ℝ) + 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h16 : d < 16
    · -- Base cases `8 ≤ d < 16` computed directly from `halvingCoeff 0 = 0`.
      have h0 : halvingCoeff 0 = 0 := by simp [halvingCoeff]
      have h1 : halvingCoeff 1 = 1 := by
        rw [halvingCoeff_eq 1 (by omega)]; norm_num [h0]
      have h2 : halvingCoeff 2 = 3 / 2 := by
        rw [halvingCoeff_eq 2 (by omega)]; norm_num [h1]
      have h3 : halvingCoeff 3 = 5 / 3 := by
        rw [halvingCoeff_eq 3 (by omega)]; norm_num [h1]
      have h4 : halvingCoeff 4 = 19 / 10 := by
        rw [halvingCoeff_eq 4 (by omega)]; norm_num [h2]
      have h5 : halvingCoeff 5 = 2 := by
        rw [halvingCoeff_eq 5 (by omega)]; norm_num [h2]
      have h6 : halvingCoeff 6 = 2 := by
        rw [halvingCoeff_eq 6 (by omega)]; norm_num [h3]
      have h7 : halvingCoeff 7 = 31 / 15 := by
        rw [halvingCoeff_eq 7 (by omega)]; norm_num [h3]
      interval_cases d
      · rw [halvingCoeff_eq 8 (by omega)]; norm_num [h4]
      · rw [halvingCoeff_eq 9 (by omega)]; norm_num [h4]
      · rw [halvingCoeff_eq 10 (by omega)]; norm_num [h5]
      · rw [halvingCoeff_eq 11 (by omega)]; norm_num [h5]
      · rw [halvingCoeff_eq 12 (by omega)]; norm_num [h6]
      · rw [halvingCoeff_eq 13 (by omega)]; norm_num [h6]
      · rw [halvingCoeff_eq 14 (by omega)]; norm_num [h7]
      · rw [halvingCoeff_eq 15 (by omega)]; norm_num [h7]
    · push Not at h16
      rw [halvingCoeff_eq d (by omega)]
      set q := d / 2
      have hq8 : 8 ≤ q := by omega
      have hqlt : q < d := by omega
      have hih := ih q hqlt hq8
      have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hdenom_pos : (0 : ℝ) < ((3 * q + 3 - d : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 3 * q + 3 - d by omega)
      have hstep_ineq : (2 : ℝ) / ((3 * q + 3 - d : ℕ) : ℝ) ≤
          4 / ((q : ℝ) + 1) - 4 / ((d : ℝ) + 1) := by
        have hcast : ((3 * q + 3 - d : ℕ) : ℝ) = 3 * (q : ℝ) + 3 - (d : ℝ) := by
          have hle : d ≤ 3 * q + 3 := by omega
          rw [Nat.cast_sub hle]
          push_cast
          ring
        rw [hcast]
        have hrem : d = 2 * q ∨ d = 2 * q + 1 := by omega
        rcases hrem with hd_eq | hd_eq
        · have hd_r : (d : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hd_eq
          rw [hd_r]
          have h1 : (0 : ℝ) < (q : ℝ) + 3 := by positivity
          have h2 : (0 : ℝ) < 2 * (q : ℝ) + 1 := by positivity
          rw [div_sub_div _ _ hq_pos.ne' h2.ne', div_le_div_iff₀ (by linarith) (mul_pos hq_pos h2)]
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
          nlinarith
        · have hd_r : (d : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hd_eq
          rw [hd_r]
          have h1 : (0 : ℝ) < (q : ℝ) + 2 := by positivity
          have h2 : (0 : ℝ) < 2 * (q : ℝ) + 1 + 1 := by positivity
          rw [div_sub_div _ _ hq_pos.ne' h2.ne', div_le_div_iff₀ (by linarith) (mul_pos hq_pos h2)]
          nlinarith
      linarith

/-- Uniform rational bound `halvingCoeff d ≤ 66 / 25 = 2.64` for every `d : ℕ`. -/
private theorem halvingCoeff_le (d : ℕ) : halvingCoeff d ≤ (66 : ℝ) / 25 := by
  by_cases h8 : 8 ≤ d
  · have hinv := halvingCoeff_le_inv d h8
    have hpos : (0 : ℝ) < 4 / ((d : ℝ) + 1) := by positivity
    linarith
  · push Not at h8
    have h0 : halvingCoeff 0 = 0 := by simp [halvingCoeff]
    have h1 : halvingCoeff 1 = 1 := by
      rw [halvingCoeff_eq 1 (by omega)]; norm_num [h0]
    have h2 : halvingCoeff 2 = 3 / 2 := by
      rw [halvingCoeff_eq 2 (by omega)]; norm_num [h1]
    have h3 : halvingCoeff 3 = 5 / 3 := by
      rw [halvingCoeff_eq 3 (by omega)]; norm_num [h1]
    have h4 : halvingCoeff 4 = 19 / 10 := by
      rw [halvingCoeff_eq 4 (by omega)]; norm_num [h2]
    have h5 : halvingCoeff 5 = 2 := by
      rw [halvingCoeff_eq 5 (by omega)]; norm_num [h2]
    have h6 : halvingCoeff 6 = 2 := by
      rw [halvingCoeff_eq 6 (by omega)]; norm_num [h3]
    have h7 : halvingCoeff 7 = 31 / 15 := by
      rw [halvingCoeff_eq 7 (by omega)]; norm_num [h3]
    interval_cases d <;> linarith

/-- Chaining the halving schedule reduces any subset `M` of size `≤ k + d` to a hitting set of
size `≤ k` over `halvingRounds (n - k) d` consecutive `k`-rooted graphs. -/
private theorem halving_chain {n k : ℕ} (d : ℕ) (G : ℕ → CommGraph n) (start : ℕ)
    (hroot : ∀ j < halvingRounds (n - k) d, (G (start + j)).IsKRooted k)
    (M : Finset (Fin n)) (hMcard : M.card ≤ k + d) :
    ∃ M' : Finset (Fin n),
      M'.card ≤ k ∧
      ∀ u ∈ M, ∃ x ∈ M', (CommGraph.rangeProd G start (halvingRounds (n - k) d)).edge x u := by
  induction d using Nat.strong_induction_on generalizing start M with
  | _ d ih =>
    cases d with
    | zero =>
      refine ⟨M, by simpa using hMcard, fun u hu ↦ ⟨u, hu, ?_⟩⟩
      simp [halvingRounds, CommGraph.rangeProd_zero, CommGraph.edge_id]
    | succ d0 =>
      set d' := d0 + 1
      set L := (2 * (n - k)) / (3 * (d' / 2) + 3 - d')
      set R := halvingRounds (n - k) (d' / 2)
      have htot : halvingRounds (n - k) d' = R + L := by
        rw [halvingRounds]
      have hroot' : ∀ j < R + L, (G (start + j)).IsKRooted k := by
        simpa [htot] using hroot
      have hroot_R : ∀ j < R, (G (start + j)).IsKRooted k := fun j hj ↦
        hroot' j (Nat.lt_add_right L hj)
      have hroot_L : ∀ j < L, (G ((start + R) + j)).IsKRooted k := fun j hj ↦ by
        have := hroot' (R + j) (Nat.add_lt_add_left hj R)
        simpa [Nat.add_assoc] using this
      -- Step 1: reduce `M` across `[start + R, start + R + L)` to size `≤ k + d'/2`.
      obtain ⟨M₁, hM₁card, hM₁cov⟩ :=
        phase_halving_step (n := n) (k := k) (d := d') (by omega) G (start + R) L rfl hroot_L M
          hMcard
      -- Step 2: inductively reduce `M₁` across `[start, start + R)` to size `≤ k`.
      have hdiv_lt : d' / 2 < d' := Nat.div_lt_self (Nat.succ_pos d0) (by omega)
      obtain ⟨M₂, hM₂card, hM₂cov⟩ := ih (d' / 2) hdiv_lt start hroot_R M₁ hM₁card
      refine ⟨M₂, hM₂card, fun u hu ↦ ?_⟩
      obtain ⟨y, hyM₁, hyu⟩ := hM₁cov u hu
      obtain ⟨x, hxM₂, hxy⟩ := hM₂cov y hyM₁
      refine ⟨x, hxM₂, ?_⟩
      rw [htot, CommGraph.rangeProd_add]
      exact ⟨y, hxy, hyu⟩

/-- Core linear bound (strictly stronger than Theorem 1): any slice of at least
`halvingRounds (n - k) (n - k)` `k`-rooted graphs has a `k`-broadcastable product. -/
private theorem rangeProd_isKBroadcastable_of_halvingRounds {n k : ℕ} (G : ℕ → CommGraph n)
    (start len : ℕ) (hroot : ∀ j < len, (G (start + j)).IsKRooted k)
    (hlen : halvingRounds (n - k) (n - k) ≤ len) :
    (CommGraph.rangeProd G start len).IsKBroadcastable k := by
  set R := halvingRounds (n - k) (n - k)
  have hrootR : ∀ j < R, (G (start + j)).IsKRooted k := fun j hj ↦ hroot j (lt_of_lt_of_le hj hlen)
  have hMcard : (Finset.univ : Finset (Fin n)).card ≤ k + (n - k) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨M', hM'card, hM'cov⟩ := halving_chain (n - k) G start hrootR Finset.univ hMcard
  have hbcR : (CommGraph.rangeProd G start R).IsKBroadcastable k :=
    ⟨M', hM'card, fun j ↦ hM'cov j (Finset.mem_univ j)⟩
  have hsplit : len = R + (len - R) := (Nat.add_sub_of_le hlen).symm
  rw [hsplit, CommGraph.rangeProd_add]
  exact hbcR.comp_right

/-- Numerical inequality `66 / 25 < (π ^ 2 + 6) / 6`. -/
private theorem rational_bound_lt_pi_coeff : (66 : ℝ) / 25 < (Real.pi ^ 2 + 6) / 6 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  nlinarith

/-- Integer relaying period `R(n) = ⌊((π² + 6) / 6) * n⌋ + 1`, satisfying both
`halvingRounds (n - k) (n - k) ≤ R(n)` and `(R(n) : ℝ) ≤ ((π² + 6) / 6) * n + 1`. -/
noncomputable def relayPeriod (n : ℕ) : ℕ :=
  Nat.floor (((Real.pi ^ 2 + 6) / 6) * (n : ℝ)) + 1

/-- `relayPeriod n` is strictly positive for all `n`. -/
theorem relayPeriod_pos (n : ℕ) : 0 < relayPeriod n :=
  Nat.succ_pos _

/-- `relayPeriod n > 1` for all `n ≥ 1`. -/
theorem one_lt_relayPeriod {n : ℕ} (hn : 1 ≤ n) : 1 < relayPeriod n := by
  unfold relayPeriod
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hge : (1 : ℝ) ≤ ((Real.pi ^ 2 + 6) / 6) * (n : ℝ) := by nlinarith
  have hfl : 1 ≤ Nat.floor (((Real.pi ^ 2 + 6) / 6) * (n : ℝ)) :=
    Nat.le_floor (by simpa using hge)
  omega

/-- `relayPeriod n ≤ ((π² + 6) / 6) * n + 1`. -/
theorem relayPeriod_le_pi_bound (n : ℕ) :
    (relayPeriod n : ℝ) ≤ ((Real.pi ^ 2 + 6) / 6) * (n : ℝ) + 1 := by
  unfold relayPeriod
  push_cast
  have hnonneg : (0 : ℝ) ≤ ((Real.pi ^ 2 + 6) / 6) * (n : ℝ) := by
    have : (0 : ℝ) ≤ (Real.pi ^ 2 + 6) / 6 := by positivity
    exact mul_nonneg this (Nat.cast_nonneg n)
  linarith [Nat.floor_le hnonneg]

/-- `halvingRounds (n - k) (n - k) ≤ relayPeriod n` for all `n, k`. -/
private theorem halvingRounds_le_relayPeriod (n k : ℕ) :
    halvingRounds (n - k) (n - k) ≤ relayPeriod n := by
  have h1 : (halvingRounds (n - k) (n - k) : ℝ) ≤ halvingCoeff (n - k) * ((n - k : ℕ) : ℝ) :=
    halvingRounds_le_halvingCoeff (n - k) (n - k)
  have h2 : halvingCoeff (n - k) ≤ (66 : ℝ) / 25 := halvingCoeff_le (n - k)
  have h3 : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  have h4 : (66 : ℝ) / 25 < (Real.pi ^ 2 + 6) / 6 := rational_bound_lt_pi_coeff
  have h5 : (halvingRounds (n - k) (n - k) : ℝ) ≤ ((Real.pi ^ 2 + 6) / 6) * (n : ℝ) := by
    calc
      (halvingRounds (n - k) (n - k) : ℝ)
          ≤ halvingCoeff (n - k) * ((n - k : ℕ) : ℝ) := h1
      _ ≤ ((66 : ℝ) / 25) * ((n - k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ ((66 : ℝ) / 25) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ ≤ ((Real.pi ^ 2 + 6) / 6) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h4.le (Nat.cast_nonneg _)
  have h6 : halvingRounds (n - k) (n - k) ≤ Nat.floor (((Real.pi ^ 2 + 6) / 6) * (n : ℝ)) :=
    Nat.le_floor h5
  exact h6.trans (Nat.le_succ _)

/-- Every slice of length `relayPeriod n` of `k`-rooted graphs has a `k`-broadcastable product. -/
theorem rangeProd_isKBroadcastable_of_relayPeriod {n k : ℕ} (G : ℕ → CommGraph n) (start : ℕ)
    (hroot : ∀ j < relayPeriod n, (G (start + j)).IsKRooted k) :
    (CommGraph.rangeProd G start (relayPeriod n)).IsKBroadcastable k :=
  rangeProd_isKBroadcastable_of_halvingRounds G start (relayPeriod n) hroot
    (halvingRounds_le_relayPeriod n k)

/-- **Theorem 1 (`thm:rooted:to:broadcastable`, `main.tex:428-431`)**: any contiguous product of
at least `((π² + 6) / 6) * n + 1` communication graphs that are `k`-rooted is `k`-broadcastable. -/
theorem rangeProd_isKBroadcastable_of_pi_bound {n k : ℕ} (G : ℕ → CommGraph n) (start len : ℕ)
    (hroot : ∀ j < len, (G (start + j)).IsKRooted k)
    (hlen : ((Real.pi ^ 2 + 6) / 6) * (n : ℝ) + 1 ≤ (len : ℝ)) :
    (CommGraph.rangeProd G start len).IsKBroadcastable k := by
  have hle : halvingRounds (n - k) (n - k) ≤ len := by
    have h1 := halvingRounds_le_relayPeriod n k
    have h2 := relayPeriod_le_pi_bound n
    have h3 : (relayPeriod n : ℝ) ≤ (len : ℝ) := h2.trans hlen
    exact h1.trans (by exact_mod_cast h3)
  exact rangeProd_isKBroadcastable_of_halvingRounds G start len hroot hle

/-- **Theorem 1 (`thm:rooted:to:broadcastable`, `main.tex:428-431`, list form)**: any product
of a list of at least `((π² + 6) / 6) * n + 1` `k`-rooted communication graphs is
`k`-broadcastable. -/
theorem listProd_isKBroadcastable_of_pi_bound {n k : ℕ} (Gs : List (CommGraph n))
    (hroot : ∀ G ∈ Gs, G.IsKRooted k)
    (hlen : ((Real.pi ^ 2 + 6) / 6) * (n : ℝ) + 1 ≤ (Gs.length : ℝ)) :
    (CommGraph.listProd Gs).IsKBroadcastable k := by
  let Gseq : ℕ → CommGraph n := fun i ↦ Gs.getD i (CommGraph.id n)
  have hprod : CommGraph.rangeProd Gseq 0 Gs.length = CommGraph.listProd Gs := by
    rw [CommGraph.rangeProd_eq_listProd]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, Nat.zero_add, Gseq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [← hprod]
  refine rangeProd_isKBroadcastable_of_pi_bound Gseq 0 Gs.length ?_ hlen
  intro j hj
  simp only [Nat.zero_add, Gseq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  exact hroot _ (List.getElem_mem hj)

end

end Papers.arxiv_2602_19121
