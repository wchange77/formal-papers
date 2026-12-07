module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Papers.arxiv_2203_14310.GreedyTreeETTInsert
public import Papers.arxiv_2203_14310.GreedyOptimality
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Decremental and Incremental Dynamic Interval Scheduling on One Machine (§2.2 & Remark 9)

This module assembles the dynamic Euler-tour greedy tree `GreedyETT` with the active-set structures
`DecActiveState` and `IncActiveState` to formalize:
* `DecGreedyTree α`: delete-only greedy tree with `O(n log² n)` build, `O(log² n)` amortized
  deletion, and `O(log² n)` worst-case depth, pre/post, level-ancestor, exit, and `optIS` queries
  (§2.2, `main.tex:498-596`; reused as the per-part engine in §2.3–2.4 `OneMachineCubeRoot`).
* `remark_decremental_dis` (`main.tex:590-596`): `StateTransitionImpl` + `Amortized` certificate
  for decremental 1-machine DIS in `O(log² n)` amortized time.
* `IncGreedyTree α` & `remark_incremental_dis` (Remark 9, `main.tex:601-616`): insert-only greedy
  tree and `StateTransitionImpl` + `Amortized` certificate for incremental 1-machine DIS in
  `O(log² n)` amortized time.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section BatchHelpers

variable {α : Type} [LinearOrder α]

/-- Every subset of a monotonic active set is itself monotonic active. -/
theorem activeSet_eq_self_of_subset {B C : Finset (Interval α)}
    (hB : activeSet B = B) (hsub : C ⊆ B) : activeSet C = C := by
  ext I
  constructor
  · exact fun h => activeSet_subset C h
  · intro hIC
    have hIB : I ∈ activeSet B := by rw [hB]; exact hsub hIC
    have hIa := mem_activeSet_iff.mp hIB
    rw [mem_activeSet_iff]
    exact ⟨hIC, fun J hJC hne => hIa.2 J (hsub hJC) hne⟩

/-- `activeSet` is idempotent: `activeSet (activeSet S) = activeSet S`. -/
theorem activeSet_idempotent (S : Finset (Interval α)) :
    activeSet (activeSet S) = activeSet S := by
  ext I
  constructor
  · exact fun h => activeSet_subset (activeSet S) h
  · intro hIa
    have hI := mem_activeSet_iff.mp hIa
    rw [mem_activeSet_iff]
    exact ⟨hIa, fun J hJa hne => hI.2 J (activeSet_subset S hJa) hne⟩

/-- `(greedyIS (activeSet S)).length` equals `optIS S`. -/
theorem greedyIS_activeSet_eq_optIS (S : Finset (Interval α)) :
    (greedyIS (activeSet S)).length = optIS S := by
  rw [← greedyIS_eq_optIS S]
  cases h : earliestInterval S with
  | none =>
    rw [greedyIS_of_none h, greedyIS_of_none (by rwa [earliestInterval_activeSet])]
  | some I =>
    rw [greedyIS_of_some h, greedyIS_of_some (by rwa [earliestInterval_activeSet]),
      greedyChain_activeSet]

/-- Insert a list of active intervals sequentially into `GreedyETT`. -/
@[expose] def ettInsertListWithCost : List (Interval α) → GreedyETT α → GreedyETT α × ℕ
  | [], g => (g, 0)
  | I :: rest, g =>
    let r1 := g.ettInsertActiveWithCost I
    let r2 := ettInsertListWithCost rest r1.1
    (r2.1, r1.2 + r2.2)

/-- Specification and cost bound for `ettInsertListWithCost`. -/
theorem ettInsertListWithCost_spec :
    ∀ (l : List (Interval α)) {A : Finset (Interval α)} {g : GreedyETT α},
      g.Rep A → l.Nodup → (∀ I ∈ l, I ∉ A) →
      activeSet (A ∪ l.toFinset) = A ∪ l.toFinset →
      let res := ettInsertListWithCost l g
      res.1.Rep (A ∪ l.toFinset) ∧
      res.1.tour.nextId = g.tour.nextId + 2 * l.length ∧
      res.2 ≤ l.length * (3000 * (Nat.log 2 (g.tour.nextId + 2 * l.length + 4) + 1) ^ 2)
  | [], A, g, hr, _, _, _ => by
    refine ⟨by simpa [ettInsertListWithCost] using hr, rfl, Nat.zero_le _⟩
  | I :: rest, A, g, hr, hnd, hdisj, hmonoU => by
    obtain ⟨hInotR, hndR⟩ := List.nodup_cons.mp hnd
    have hInotA : I ∉ A := hdisj I (List.mem_cons_self ..)
    have hsub1 : insert I A ⊆ A ∪ (I :: rest).toFinset := by
      intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hKA
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_self ..))
      · exact Finset.mem_union_left _ hKA
    have hmono1 : activeSet (insert I A) = insert I A :=
      activeSet_eq_self_of_subset hmonoU hsub1
    have hr1_spec := g.ettInsertActiveWithCost_spec hr hInotA hmono1
    rcases hr1_def : g.ettInsertActiveWithCost I with ⟨g1, c1⟩
    dsimp only at hr1_spec
    rw [hr1_def] at hr1_spec
    dsimp only at hr1_spec
    obtain ⟨hg1_rep, hg1_nid, hc1⟩ := hr1_spec
    have hunion_eq : insert I A ∪ rest.toFinset = A ∪ (I :: rest).toFinset := by
      ext K; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    have hdisjR : ∀ J ∈ rest, J ∉ insert I A := by
      intro J hJR hJ1
      rcases Finset.mem_insert.mp hJ1 with rfl | hJA
      · exact hInotR hJR
      · exact hdisj J (List.mem_cons_of_mem _ hJR) hJA
    have hr2_spec := ettInsertListWithCost_spec rest hg1_rep hndR hdisjR (hunion_eq ▸ hmonoU)
    rcases hr2_def : ettInsertListWithCost rest g1 with ⟨g2, c2⟩
    dsimp only at hr2_spec
    rw [hr2_def] at hr2_spec
    dsimp only at hr2_spec
    obtain ⟨hg2_rep, hg2_nid, hc2⟩ := hr2_spec
    have hres_eq : ettInsertListWithCost (I :: rest) g = (g2, c1 + c2) := by
      simp only [ettInsertListWithCost, hr1_def, hr2_def]
    dsimp only
    rw [hres_eq]
    dsimp only
    refine ⟨hunion_eq ▸ hg2_rep, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · have hlog1 : Nat.log 2 (g.tour.nextId + 4) ≤
          Nat.log 2 (g.tour.nextId + 2 * (I :: rest).length + 4) :=
        Nat.log_mono_right (by simp)
      have hlog2 : Nat.log 2 (g1.tour.nextId + 2 * rest.length + 4) =
          Nat.log 2 (g.tour.nextId + 2 * (I :: rest).length + 4) := by
        congr 1; simp only [List.length_cons]; omega
      have hsq1 : (Nat.log 2 (g.tour.nextId + 4) + 1) ^ 2 ≤
          (Nat.log 2 (g.tour.nextId + 2 * (I :: rest).length + 4) + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      rw [hlog2] at hc2
      simp only [List.length_cons, Nat.add_mul, one_mul] at hc2 ⊢
      have hc1' : c1 ≤ 3000 * (Nat.log 2 (g.tour.nextId + 2 * (rest.length + 1) + 4) + 1) ^ 2 :=
        hc1.trans (Nat.mul_le_mul_left 3000 hsq1)
      omega

/-- Erase a list of active intervals sequentially from `GreedyETT`. -/
@[expose] def ettEraseListWithCost : List (Interval α) → GreedyETT α → GreedyETT α × ℕ
  | [], g => (g, 0)
  | I :: rest, g =>
    let r1 := g.ettEraseActiveWithCost I
    let r2 := ettEraseListWithCost rest r1.1
    (r2.1, r1.2 + r2.2)

/-- Specification and cost bound for `ettEraseListWithCost`. -/
theorem ettEraseListWithCost_spec :
    ∀ (l : List (Interval α)) {A : Finset (Interval α)} {g : GreedyETT α},
      g.Rep A → l.Nodup → (∀ I ∈ l, I ∈ A) →
      let res := ettEraseListWithCost l g
      res.1.Rep (A \ l.toFinset) ∧
      res.1.tour.nextId = g.tour.nextId ∧
      res.2 ≤ l.length * (2600 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2)
  | [], A, g, hr, _, _ => by
    refine ⟨by simpa [ettEraseListWithCost] using hr, rfl, Nat.zero_le _⟩
  | I :: rest, A, g, hr, hnd, hsub => by
    obtain ⟨hInotR, hndR⟩ := List.nodup_cons.mp hnd
    have hIA : I ∈ A := hsub I (List.mem_cons_self ..)
    have hr1_spec := g.ettEraseActiveWithCost_spec hr hIA
    rcases hr1_def : g.ettEraseActiveWithCost I with ⟨g1, c1⟩
    dsimp only at hr1_spec
    rw [hr1_def] at hr1_spec
    dsimp only at hr1_spec
    obtain ⟨hg1_rep, hg1_nid, hc1⟩ := hr1_spec
    have hsubR : ∀ J ∈ rest, J ∈ A.erase I := fun J hJR =>
      Finset.mem_erase.mpr ⟨fun h => hInotR (h ▸ hJR), hsub J (List.mem_cons_of_mem _ hJR)⟩
    have hr2_spec := ettEraseListWithCost_spec rest hg1_rep hndR hsubR
    rcases hr2_def : ettEraseListWithCost rest g1 with ⟨g2, c2⟩
    dsimp only at hr2_spec
    rw [hr2_def] at hr2_spec
    dsimp only at hr2_spec
    obtain ⟨hg2_rep, hg2_nid, hc2⟩ := hr2_spec
    have hsdiff_eq : A.erase I \ rest.toFinset = A \ (I :: rest).toFinset := by
      ext K; simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.mem_cons,
        not_or]
      tauto
    have hres_eq : ettEraseListWithCost (I :: rest) g = (g2, c1 + c2) := by
      simp only [ettEraseListWithCost, hr1_def, hr2_def]
    dsimp only
    rw [hres_eq]
    dsimp only
    refine ⟨hsdiff_eq ▸ hg2_rep, hg2_nid.trans hg1_nid, ?_⟩
    rw [hg1_nid] at hc2
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

end BatchHelpers

/-! ### Decremental Greedy Tree (`DecGreedyTree`, §2.2 & Remark 8) -/

section DecrementalDIS

/-- Decremental greedy-tree structure combining `DecActiveState` and `GreedyETT` (§2.2,
`main.tex:498-596`). -/
structure DecGreedyTree (α : Type) [LinearOrder α] where
  /-- Delete-only active-set oracle (`O(n log n)` build, `O(log n)` amortized deletion). -/
  active : DecActiveState α
  /-- Dynamic Euler-tour greedy tree on `activeSet S`. -/
  ett : GreedyETT α

variable {α : Type} [LinearOrder α]

/-- Representation invariant for `DecGreedyTree`: tracks `DecActiveState.Rep`, `GreedyETT.Rep`,
and the node-ID conservation law `ett.tour.nextId + 2 * |S \ activeSet S| ≤ 2 * initN`. -/
@[expose] def DecGreedyTree.Rep (S : Finset (Interval α)) (d : DecGreedyTree α) : Prop :=
  d.active.Rep S ∧
  d.ett.Rep (activeSet S) ∧
  d.ett.tour.nextId + 2 * (S.card - (activeSet S).card) ≤ 2 * d.active.initN

/-- Build `DecGreedyTree` on initial collection `S₀` in `O(|S₀| log² |S₀|)` visits. -/
@[expose] noncomputable def DecGreedyTree.buildWithCost (S₀ : Finset (Interval α)) :
    DecGreedyTree α × ℕ :=
  let bAct := DecActiveState.buildWithCost S₀
  let actList := (activeSet S₀).sort (· ≤ ·)
  let bEtt := ettInsertListWithCost actList GreedyETT.empty
  (⟨bAct.1, bEtt.1⟩, bAct.2 + bEtt.2)

/-- Exact specification and `O(|S₀| log² |S₀|)` build bound for `DecGreedyTree.buildWithCost`. -/
theorem DecGreedyTree.buildWithCost_spec {S₀ : Finset (Interval α)} (hd : DistinctEndpoints S₀) :
    let res := DecGreedyTree.buildWithCost S₀
    res.1.Rep S₀ ∧
    res.1.active.initN = S₀.card ∧
    res.2 ≤ 3100 * (S₀.card + 1) * (Nat.log 2 (2 * S₀.card + 4) + 1) ^ 2 := by
  have hbAct_spec := DecActiveState.buildWithCost_spec hd
  rcases hbAct_def : DecActiveState.buildWithCost S₀ with ⟨actSt, cAct⟩
  dsimp only at hbAct_spec
  rw [hbAct_def] at hbAct_spec
  dsimp only at hbAct_spec
  obtain ⟨hact_rep, hinitN, hcAct⟩ := hbAct_spec
  set actList := (activeSet S₀).sort (· ≤ ·)
  have hnd : actList.Nodup := Finset.sort_nodup (activeSet S₀) (· ≤ ·)
  have htoFin : actList.toFinset = activeSet S₀ := by
    ext K; simp only [List.mem_toFinset, actList, Finset.mem_sort]
  have hlen : actList.length = (activeSet S₀).card := Finset.length_sort (· ≤ ·)
  have hcard_le : (activeSet S₀).card ≤ S₀.card := Finset.card_le_card (activeSet_subset S₀)
  have hmono_act : activeSet (∅ ∪ actList.toFinset) = ∅ ∪ actList.toFinset := by
    rw [Finset.empty_union, htoFin]; exact activeSet_idempotent S₀
  have hbEtt_spec := ettInsertListWithCost_spec actList GreedyETT.rep_empty hnd
    (fun _ _ => Finset.notMem_empty _) hmono_act
  rcases hbEtt_def : ettInsertListWithCost actList GreedyETT.empty with ⟨ettSt, cEtt⟩
  dsimp only at hbEtt_spec
  rw [hbEtt_def] at hbEtt_spec
  dsimp only at hbEtt_spec
  obtain ⟨hett_rep, hett_nid, hcEtt⟩ := hbEtt_spec
  rw [Finset.empty_union, htoFin] at hett_rep
  have hres_eq : DecGreedyTree.buildWithCost S₀ = (⟨actSt, ettSt⟩, cAct + cEtt) := by
    simp only [DecGreedyTree.buildWithCost, hbAct_def, hbEtt_def, actList]
  dsimp only
  rw [hres_eq]
  dsimp only
  have hnid0 : (GreedyETT.empty (α := α)).tour.nextId = 0 := rfl
  rw [hnid0, zero_add] at hett_nid hcEtt
  refine ⟨⟨hact_rep, hett_rep, by rw [hett_nid, hlen, hinitN]; omega⟩, hinitN, ?_⟩
  have hlog1 : Nat.log 2 (S₀.card + 2) ≤ Nat.log 2 (2 * S₀.card + 4) :=
    Nat.log_mono_right (by omega)
  have hlog2 : Nat.log 2 (2 * actList.length + 4) ≤ Nat.log 2 (2 * S₀.card + 4) :=
    Nat.log_mono_right (by omega)
  have hsq2 : (Nat.log 2 (2 * actList.length + 4) + 1) ^ 2 ≤
      (Nat.log 2 (2 * S₀.card + 4) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hL : 1 ≤ Nat.log 2 (2 * S₀.card + 4) + 1 := by omega
  have hLsq : Nat.log 2 (2 * S₀.card + 4) + 1 ≤ (Nat.log 2 (2 * S₀.card + 4) + 1) ^ 2 := by
    nlinarith only [hL]
  have hcEtt' : cEtt ≤ S₀.card * (3000 * (Nat.log 2 (2 * S₀.card + 4) + 1) ^ 2) :=
    hcEtt.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 3000 hsq2))
  have hcAct' : cAct ≤ (18 * (Nat.log 2 (2 * S₀.card + 4) + 1) ^ 2) * (S₀.card + 1) := by
    have h1 : 6 * Nat.log 2 (S₀.card + 2) + 12 ≤ 18 * (Nat.log 2 (2 * S₀.card + 4) + 1) ^ 2 := by
      nlinarith only [hlog1, hLsq]
    exact hcAct.trans (Nat.mul_le_mul_right _ h1)
  nlinarith only [hcAct', hcEtt']

/-- Delete interval `I` from `DecGreedyTree` in `O(log² initN)` amortized visits. -/
@[expose] def DecGreedyTree.deleteWithCost (I : Interval α) (d : DecGreedyTree α) :
    DecGreedyTree α × ℕ :=
  let wasAct := AVLTree.contains ⟨I⟩ d.active.front
  let cCont := AVLTree.searchVisits ⟨I⟩ d.active.front + 1
  let rAct := d.active.deleteWithCost I
  if wasAct then
    let rEr := d.ett.ettEraseActiveWithCost I
    let rIns := ettInsertListWithCost rAct.1.2 rEr.1
    (⟨rAct.1.1, rIns.1⟩, cCont + rAct.2 + rEr.2 + rIns.2)
  else
    (⟨rAct.1.1, d.ett⟩, cCont + rAct.2)

/-- Exact specification and amortized potential bound (`O(log² initN)`) for
`DecGreedyTree.deleteWithCost`. -/
theorem DecGreedyTree.deleteWithCost_spec {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {d : DecGreedyTree α} (hr : d.Rep S) (I : Interval α) :
    let res := d.deleteWithCost I
    let C := 3200 * (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2
    res.1.Rep (S.erase I) ∧
    res.1.active.initN = d.active.initN ∧
    res.2 + C * ((S.erase I).card - (activeSet (S.erase I)).card) ≤
      2 * C + C * (S.card - (activeSet S).card) := by
  obtain ⟨hact_rep, hett_rep, hnid_inv⟩ := hr
  have hnid_le : d.ett.tour.nextId ≤ 2 * d.active.initN := by omega
  have hrAct_spec := d.active.deleteWithCost_spec hd hact_rep I
  rcases hrAct_def : d.active.deleteWithCost I with ⟨⟨act', newlyAct⟩, cAct⟩
  dsimp only at hrAct_spec
  rw [hrAct_def] at hrAct_spec
  dsimp only at hrAct_spec
  obtain ⟨hact'_rep, hinitN_eq, hpw_new, hmem_new, hcAct⟩ := hrAct_spec
  have hnd_new : newlyAct.Nodup := hpw_new.imp (fun h => ne_of_lt h)
  have hcont_iff : AVLTree.contains ⟨I⟩ d.active.front = true ↔ I ∈ activeSet S := by
    rw [AVLTree.contains_eq_true hact_rep.2.1.1, hact_rep.2.2.1, Finset.mem_image]
    exact ⟨fun ⟨J, hJa, hJeq⟩ => by cases hJeq; exact hJa, fun hIa => ⟨I, hIa, rfl⟩⟩
  have hcCont : AVLTree.searchVisits ⟨I⟩ d.active.front + 1 ≤
      2 * Nat.log 2 (2 * d.active.initN + 4) + 1 := by
    have h1 := AVLTree.searchVisits_le_cachedHeight hact_rep.2.1.heightConsistent ⟨I⟩
    have h2 := avl_cachedHeight_le_two_mul_log hact_rep.2.1
    have h3 : d.active.front.elements.card ≤ d.active.initN := by
      rw [hact_rep.2.2.1, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      exact (Finset.card_le_card (activeSet_subset S)).trans hact_rep.1
    have h4 : Nat.log 2 (d.active.front.elements.card + 1) ≤ Nat.log 2 (2 * d.active.initN + 4) :=
      Nat.log_mono_right (by omega)
    omega
  have hL : 1 ≤ Nat.log 2 (2 * d.active.initN + 4) + 1 := by omega
  have hLsq : Nat.log 2 (2 * d.active.initN + 4) + 1 ≤
      (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2 := by nlinarith only [hL]
  have hlog_act : Nat.log 2 (d.active.initN + 2) ≤ Nat.log 2 (2 * d.active.initN + 4) :=
    Nat.log_mono_right (by omega)
  by_cases hIact : I ∈ activeSet S
  · have hcont_t : AVLTree.contains ⟨I⟩ d.active.front = true := hcont_iff.mpr hIact
    have hrEr_spec := d.ett.ettEraseActiveWithCost_spec hett_rep hIact
    rcases hrEr_def : d.ett.ettEraseActiveWithCost I with ⟨ett1, cEr⟩
    dsimp only at hrEr_spec
    rw [hrEr_def] at hrEr_spec
    dsimp only at hrEr_spec
    obtain ⟨hett1_rep, hett1_nid, hcEr⟩ := hrEr_spec
    have hunion_eq : (activeSet S).erase I ∪ newlyAct.toFinset = activeSet (S.erase I) := by
      ext K
      simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset, hmem_new]
      constructor
      · rintro (⟨hKI, hKa⟩ | ⟨hKa', _⟩)
        · exact activeSet_subset_erase hKa hKI
        · exact hKa'
      · intro hKa'
        by_cases hKa : K ∈ activeSet S
        · exact Or.inl ⟨(Finset.mem_erase.mp (activeSet_subset _ hKa')).1, hKa⟩
        · exact Or.inr ⟨hKa', hKa⟩
    have hdisj_new : ∀ K ∈ newlyAct, K ∉ (activeSet S).erase I := fun K hKm hKer =>
      ((hmem_new K).mp hKm).2 (Finset.mem_of_mem_erase hKer)
    have hmono_er : activeSet ((activeSet S).erase I ∪ newlyAct.toFinset) =
        (activeSet S).erase I ∪ newlyAct.toFinset := by
      rw [hunion_eq]; exact activeSet_idempotent (S.erase I)
    have hrIns_spec := ettInsertListWithCost_spec newlyAct hett1_rep hnd_new hdisj_new hmono_er
    rcases hrIns_def : ettInsertListWithCost newlyAct ett1 with ⟨ett2, cIns⟩
    dsimp only at hrIns_spec
    rw [hrIns_def] at hrIns_spec
    dsimp only at hrIns_spec
    obtain ⟨hett2_rep, hett2_nid, hcIns⟩ := hrIns_spec
    rw [hunion_eq] at hett2_rep
    -- Exact inactive-count conservation.
    have hcard_disj : Disjoint ((activeSet S).erase I) newlyAct.toFinset := by
      rw [Finset.disjoint_left]
      intro K h1 h2
      exact hdisj_new K (List.mem_toFinset.mp h2) h1
    have hact'_card : (activeSet (S.erase I)).card =
        ((activeSet S).erase I).card + newlyAct.length := by
      rw [← hunion_eq, Finset.card_union_of_disjoint hcard_disj,
        List.toFinset_card_of_nodup hnd_new]
    have hS_er_card : (S.erase I).card + 1 = S.card :=
      Finset.card_erase_add_one (activeSet_subset S hIact)
    have hA_er_card : ((activeSet S).erase I).card + 1 = (activeSet S).card :=
      Finset.card_erase_add_one hIact
    have hact_le_S : (activeSet S).card ≤ S.card := Finset.card_le_card (activeSet_subset S)
    have hact'_le_er : (activeSet (S.erase I)).card ≤ (S.erase I).card :=
      Finset.card_le_card (activeSet_subset (S.erase I))
    have hpot_eq : ((S.erase I).card - (activeSet (S.erase I)).card) + newlyAct.length =
        S.card - (activeSet S).card := by omega
    have hres_eq : d.deleteWithCost I =
        (⟨act', ett2⟩, (AVLTree.searchVisits ⟨I⟩ d.active.front + 1) + cAct + cEr + cIns) := by
      simp only [DecGreedyTree.deleteWithCost, hcont_t, ↓reduceIte, hrAct_def, hrEr_def, hrIns_def]
    dsimp only
    rw [hres_eq]
    dsimp only
    refine ⟨⟨hact'_rep, hett2_rep, by rw [hett2_nid, hett1_nid, hinitN_eq]; omega⟩, hinitN_eq, ?_⟩
    have hlog_er : Nat.log 2 (d.ett.tour.nextId + 2) ≤ Nat.log 2 (2 * d.active.initN + 4) :=
      Nat.log_mono_right (by omega)
    have hsq_er : (Nat.log 2 (d.ett.tour.nextId + 2) + 1) ^ 2 ≤
        (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hlog_ins : Nat.log 2 (ett1.tour.nextId + 2 * newlyAct.length + 4) ≤
        Nat.log 2 (2 * d.active.initN + 4) := Nat.log_mono_right (by omega)
    have hsq_ins : (Nat.log 2 (ett1.tour.nextId + 2 * newlyAct.length + 4) + 1) ^ 2 ≤
        (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hcIns' : cIns ≤
        newlyAct.length * (3000 * (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2) :=
      hcIns.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3000 hsq_ins))
    have hcAct' : cAct ≤
        (40 * (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2) * (newlyAct.length + 1) := by
      have h1 : 16 * Nat.log 2 (d.active.initN + 2) + 22 ≤
          40 * (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2 := by nlinarith only [hlog_act, hLsq]
      exact hcAct.trans (Nat.mul_le_mul_right _ h1)
    set C := 3200 * (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2
    have hpotC : C * ((S.erase I).card - (activeSet (S.erase I)).card) + C * newlyAct.length =
        C * (S.card - (activeSet S).card) := by
      rw [← Nat.mul_add, hpot_eq]
    have hcEr' : cEr ≤ 2600 * (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2 :=
      hcEr.trans (Nat.mul_le_mul_left 2600 hsq_er)
    dsimp only [C] at hpotC ⊢
    nlinarith only [hcCont, hcAct', hcEr', hcIns', hLsq, hpotC]
  · have hcont_f : AVLTree.contains ⟨I⟩ d.active.front = false :=
      Bool.eq_false_iff.mpr (fun h => hIact (hcont_iff.mp h))
    have hact_eq := activeSet_erase_of_not_active hIact
    have hnil : newlyAct = [] := by
      cases h : newlyAct with
      | nil => rfl
      | cons K _ =>
        have := (hmem_new K).mp (h ▸ List.mem_cons_self ..)
        rw [hact_eq] at this; exact absurd this.1 this.2
    have hres_eq : d.deleteWithCost I =
        (⟨act', d.ett⟩, (AVLTree.searchVisits ⟨I⟩ d.active.front + 1) + cAct) := by
      simp only [DecGreedyTree.deleteWithCost, hcont_f, Bool.false_eq_true, ↓reduceIte, hrAct_def]
    dsimp only
    rw [hres_eq]
    dsimp only
    have hcard_er_le : (S.erase I).card ≤ S.card := Finset.card_erase_le
    refine ⟨⟨hact'_rep, by rw [hact_eq]; exact hett_rep,
      by change d.ett.tour.nextId + _ ≤ _
         rw [hact_eq, hinitN_eq]; omega⟩, hinitN_eq, ?_⟩
    rw [hnil, List.length_nil] at hcAct
    rw [hact_eq]
    have hpot_le : (S.erase I).card - (activeSet S).card ≤ S.card - (activeSet S).card := by omega
    have hcAct' : cAct ≤ 40 * (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2 := by
      nlinarith only [hcAct, hlog_act, hLsq]
    have hmul_pot := Nat.mul_le_mul_left
      (3200 * (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2)
      hpot_le
    nlinarith only [hcCont, hcAct', hLsq, hmul_pot]

/-- Query `optIS S` on `DecGreedyTree` in `O(log² initN)` worst-case visits. -/
@[expose] def DecGreedyTree.queryOptWithCost (d : DecGreedyTree α) : ℕ × ℕ :=
  d.ett.queryOptWithCost

/-- Exact specification and `O(log² initN)` worst-case bound for
`DecGreedyTree.queryOptWithCost`. -/
theorem DecGreedyTree.queryOptWithCost_spec {S : Finset (Interval α)} {d : DecGreedyTree α}
    (hr : d.Rep S) :
    let res := d.queryOptWithCost
    res.1 = optIS S ∧
    res.2 ≤ 15 * (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2 := by
  obtain ⟨_, hett_rep, hnid_inv⟩ := hr
  obtain ⟨hval, hcost⟩ := d.ett.queryOptWithCost_spec hett_rep
  have hlog : Nat.log 2 (d.ett.tour.nextId + 2) ≤ Nat.log 2 (2 * d.active.initN + 4) :=
    Nat.log_mono_right (by omega)
  have hsq : (Nat.log 2 (d.ett.tour.nextId + 2) + 1) ^ 2 ≤
      (Nat.log 2 (2 * d.active.initN + 4) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  dsimp only [DecGreedyTree.queryOptWithCost]
  exact ⟨hval.trans (greedyIS_activeSet_eq_optIS S), by nlinarith only [hcost, hsq]⟩

end DecrementalDIS

/-- Operations for decremental (delete-only) 1-machine Dynamic Interval Scheduling. -/
inductive DecDisOp (α : Type) [LinearOrder α] where
  /-- Delete an interval from the current collection. -/
  | delete (I : Interval α) : DecDisOp α
  /-- Query the maximum size of a pairwise compatible subset. -/
  | query : DecDisOp α

/-- Result type for each `DecDisOp α`. -/
abbrev DecDisOp.Result {α : Type} [LinearOrder α] : DecDisOp α → Type
  | .delete _ => Unit
  | .query => ℕ

/-- Pure transition function for decremental 1-machine DIS. -/
@[expose] noncomputable def decDisSpecStep (α : Type) [LinearOrder α] (S : Finset (Interval α)) :
    (o : DecDisOp α) → Finset (Interval α) × o.Result
  | .delete I => (S.erase I, ())
  | .query => (S, optIS S)

/-- Abstract state-transition specification of decremental 1-machine DIS (`main.tex:590-596`). -/
noncomputable abbrev decDisSpec (α : Type) [LinearOrder α] : StateTransitionSpec :=
  StateTransitionSpec.ofFn (decDisSpecStep α) (fun S _ => DistinctEndpoints S)

section DecrementalDIS

variable {α : Type} [LinearOrder α]

/-- Executable step function for `DecGreedyTree`. -/
@[expose] def decDisStep (d : DecGreedyTree α) :
    (o : DecDisOp α) → StepResult (DecGreedyTree α) ℕ o.Result
  | .delete I =>
    let r := d.deleteWithCost I
    ⟨r.1, (), r.2⟩
  | .query =>
    let r := d.queryOptWithCost
    ⟨d, r.1, r.2⟩

/-- `StateTransitionImpl` of `decDisSpec α` backed by `DecGreedyTree`. -/
@[expose] noncomputable def decDisImpl :
    StateTransitionImpl (decDisSpec α) (Execution.ofStep (decDisStep (α := α))) :=
  StateTransitionImpl.ofStep (D := decDisSpec α)
    (fun S d => DecGreedyTree.Rep S d) decDisStep fun {S d} o hr hv => by
      cases o with
      | delete I => exact ⟨rfl, (d.deleteWithCost_spec hv hr I).1⟩
      | query => exact ⟨(d.queryOptWithCost_spec hr).1, hr⟩

/-- Potential function for decremental DIS parameterized by fixed horizon `initN`. -/
@[expose] def decDisPotential (initN : ℕ) (S : Finset (Interval α)) (_ : DecGreedyTree α) : ℕ :=
  3200 * (Nat.log 2 (2 * initN + 4) + 1) ^ 2 * (S.card - (activeSet S).card)

/-- Per-operation amortized charge for decremental DIS (`O(log² initN)`). -/
@[expose] def decDisCharge (initN : ℕ) (_ : Finset (Interval α)) (_ : DecDisOp α) : ℕ :=
  6400 * (Nat.log 2 (2 * initN + 4) + 1) ^ 2

/-- **Decremental 1-machine DIS (`§2.2`, `main.tex:590-596`)**: Given any initial
`DistinctEndpoints` collection `S₀`, `DecGreedyTree.buildWithCost S₀` builds the structure in
`O(|S₀| log² |S₀|)` visits, and thereafter every sequence of deletions and `optIS` queries
achieves exact answers in `O(log² |S₀|)` amortized visits (`Amortized` certificate). -/
theorem remark_decremental_dis (S₀ : Finset (Interval α)) (hd₀ : DistinctEndpoints S₀) :
    let built := DecGreedyTree.buildWithCost S₀
    built.1.Rep S₀ ∧
    built.2 ≤ 3100 * (S₀.card + 1) * (Nat.log 2 (2 * S₀.card + 4) + 1) ^ 2 ∧
    Amortized (StateTransitionImpl.ofStep (D := decDisSpec α)
        (fun S d => d.Rep S ∧ d.active.initN = S₀.card) decDisStep
        (fun {S d} o ⟨hr, hi⟩ hv => by
          cases o with
          | delete I =>
            have hs := d.deleteWithCost_spec hv hr I
            exact ⟨rfl, hs.1, hs.2.1.trans hi⟩
          | query =>
            exact ⟨(d.queryOptWithCost_spec hr).1, hr, hi⟩))
      id (decDisPotential S₀.card) (decDisCharge S₀.card) := by
  have hb := DecGreedyTree.buildWithCost_spec hd₀
  refine ⟨hb.1, hb.2.2, Amortized.ofFn fun {S d o a d' trace} ⟨hr, hi⟩ hv he => ?_⟩
  have he' : decDisStep d o = ⟨d', a, trace⟩ := he
  cases o with
  | delete I =>
    have hs := d.deleteWithCost_spec hv hr I
    simp only [decDisStep, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((decDisSpec α).stepFn S (.delete I)).1 = S.erase I := rfl
    rw [hstep]
    unfold decDisPotential decDisCharge
    dsimp only [id]
    rw [← hi]
    have h2 := hs.2.2
    omega
  | query =>
    have hq := d.queryOptWithCost_spec hr
    simp only [decDisStep, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((decDisSpec α).stepFn S .query).1 = S := rfl
    rw [hstep]
    unfold decDisPotential decDisCharge
    dsimp only [id]
    rw [← hi]
    have h2 := hq.2
    omega

end DecrementalDIS

/-! ### Incremental Greedy Tree (`IncGreedyTree`, Remark 9) -/

section IncrementalDIS

/-- Incremental greedy-tree structure combining `IncActiveState` and `GreedyETT`
(Remark 9, `main.tex:601-616`). -/
structure IncGreedyTree (α : Type) [LinearOrder α] where
  /-- Insert-only active-set oracle (`O(log n)` amortized insertion). -/
  active : IncActiveState α
  /-- Dynamic Euler-tour greedy tree on `activeSet S`. -/
  ett : GreedyETT α

variable {α : Type} [LinearOrder α]

/-- Empty incremental greedy tree representing `S = ∅`. -/
@[expose] def IncGreedyTree.empty : IncGreedyTree α :=
  ⟨IncActiveState.empty, GreedyETT.empty⟩

/-- Representation invariant for `IncGreedyTree`: tracks `IncActiveState.Rep`, `GreedyETT.Rep`,
and `ett.tour.nextId ≤ 2 * S.card`. -/
@[expose] def IncGreedyTree.Rep (S : Finset (Interval α)) (st : IncGreedyTree α) : Prop :=
  st.active.Rep S ∧
  st.ett.Rep (activeSet S) ∧
  st.ett.tour.nextId ≤ 2 * S.card

theorem IncGreedyTree.rep_empty :
    IncGreedyTree.Rep (∅ : Finset (Interval α)) IncGreedyTree.empty :=
  ⟨IncActiveState.rep_empty, by
    change GreedyETT.empty.Rep (activeSet ∅)
    rw [activeSet_empty]
    exact GreedyETT.rep_empty, Nat.zero_le _⟩

/-- Insert interval `I` into `IncGreedyTree` in `O(log² n)` amortized visits. -/
@[expose] def IncGreedyTree.insertWithCost (I : Interval α) (st : IncGreedyTree α) :
    IncGreedyTree α × ℕ :=
  let wasAct := AVLTree.contains ⟨I⟩ st.active.front
  let cWas := AVLTree.searchVisits ⟨I⟩ st.active.front + 1
  let rAct := st.active.insertWithCost I
  let nowAct := AVLTree.contains ⟨I⟩ rAct.1.1.front
  let cNow := AVLTree.searchVisits ⟨I⟩ rAct.1.1.front + 1
  if !wasAct && nowAct then
    let rEr := ettEraseListWithCost rAct.1.2 st.ett
    let rIns := rEr.1.ettInsertActiveWithCost I
    (⟨rAct.1.1, rIns.1⟩, cWas + rAct.2 + cNow + rEr.2 + rIns.2)
  else
    (⟨rAct.1.1, st.ett⟩, cWas + rAct.2 + cNow)

/-- Exact specification and amortized potential bound (`O(log² maxN)`) for
`IncGreedyTree.insertWithCost`. -/
theorem IncGreedyTree.insertWithCost_spec {S : Finset (Interval α)} {st : IncGreedyTree α}
    (hr : st.Rep S) (I : Interval α) {maxN : ℕ} (hmax : S.card ≤ maxN) :
    let res := st.insertWithCost I
    let C := 3200 * (Nat.log 2 (2 * maxN + 4) + 1) ^ 2
    res.1.Rep (insert I S) ∧
    res.2 + C * (activeSet (insert I S)).card ≤ 2 * C + C * (activeSet S).card := by
  obtain ⟨hact_rep, hett_rep, hnid_le⟩ := hr
  have hrAct_spec := st.active.insertWithCost_spec hact_rep I
  rcases hrAct_def : st.active.insertWithCost I with ⟨⟨act', deact⟩, cAct⟩
  dsimp only at hrAct_spec
  rw [hrAct_def] at hrAct_spec
  dsimp only at hrAct_spec
  obtain ⟨hact'_rep, hnd_deact, hmem_deact, hcAct⟩ := hrAct_spec
  have hwas_iff : AVLTree.contains ⟨I⟩ st.active.front = true ↔ I ∈ activeSet S := by
    rw [AVLTree.contains_eq_true hact_rep.1.1, hact_rep.2, Finset.mem_image]
    exact ⟨fun ⟨J, hJa, hJeq⟩ => by cases hJeq; exact hJa, fun hIa => ⟨I, hIa, rfl⟩⟩
  have hnow_iff : AVLTree.contains ⟨I⟩ act'.front = true ↔ I ∈ activeSet (insert I S) := by
    rw [AVLTree.contains_eq_true hact'_rep.1.1, hact'_rep.2, Finset.mem_image]
    exact ⟨fun ⟨J, hJa, hJeq⟩ => by cases hJeq; exact hJa, fun hIa => ⟨I, hIa, rfl⟩⟩
  have hcWas : AVLTree.searchVisits ⟨I⟩ st.active.front + 1 ≤ 2 * Nat.log 2 (2 * maxN + 4) + 1 := by
    have h1 := AVLTree.searchVisits_le_cachedHeight hact_rep.1.heightConsistent ⟨I⟩
    have h2 := avl_cachedHeight_le_two_mul_log hact_rep.1
    have h3 : st.active.front.elements.card ≤ maxN := by
      rw [hact_rep.2, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      exact (Finset.card_le_card (activeSet_subset S)).trans hmax
    have h4 : Nat.log 2 (st.active.front.elements.card + 1) ≤ Nat.log 2 (2 * maxN + 4) :=
      Nat.log_mono_right (by omega)
    omega
  have hcNow : AVLTree.searchVisits ⟨I⟩ act'.front + 1 ≤ 2 * Nat.log 2 (2 * maxN + 4) + 1 := by
    have h1 := AVLTree.searchVisits_le_cachedHeight hact'_rep.1.heightConsistent ⟨I⟩
    have h2 := avl_cachedHeight_le_two_mul_log hact'_rep.1
    have h3 : act'.front.elements.card ≤ maxN + 1 := by
      rw [hact'_rep.2, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      exact (Finset.card_le_card (activeSet_subset _)).trans
        ((Finset.card_insert_le _ _).trans (by omega))
    have h4 : Nat.log 2 (act'.front.elements.card + 1) ≤ Nat.log 2 (2 * maxN + 4) :=
      Nat.log_mono_right (by omega)
    omega
  have hL : 1 ≤ Nat.log 2 (2 * maxN + 4) + 1 := by omega
  have hLsq : Nat.log 2 (2 * maxN + 4) + 1 ≤ (Nat.log 2 (2 * maxN + 4) + 1) ^ 2 := by
    nlinarith only [hL]
  have hlog_S : Nat.log 2 (S.card + 2) ≤ Nat.log 2 (2 * maxN + 4) := Nat.log_mono_right (by omega)
  by_cases hcond : I ∉ activeSet S ∧ I ∈ activeSet (insert I S)
  · obtain ⟨hInotA, hIact'⟩ := hcond
    have hwas_f : AVLTree.contains ⟨I⟩ st.active.front = false :=
      Bool.eq_false_iff.mpr (fun h => hInotA (hwas_iff.mp h))
    have hnow_t : AVLTree.contains ⟨I⟩ act'.front = true := hnow_iff.mpr hIact'
    -- `I ∉ S`, since if `I ∈ S` and `I ∉ activeSet S`, its dominator stays in `insert I S`!
    have hInotS : I ∉ S := by
      intro hIS
      have hnot_act : ¬ IsActive S I := fun h => hInotA (mem_activeSet_iff.mpr h)
      have hIa' := mem_activeSet_iff.mp hIact'
      apply hnot_act
      exact ⟨hIS, fun J hJS hne => hIa'.2 J (Finset.mem_insert_of_mem hJS) hne⟩
    have hcard_ins : (insert I S).card = S.card + 1 := Finset.card_insert_of_notMem hInotS
    have hsub_deact : ∀ K ∈ deact, K ∈ activeSet S := fun K hK => ((hmem_deact K).mp hK).1
    have hrEr_spec := ettEraseListWithCost_spec deact hett_rep hnd_deact hsub_deact
    rcases hrEr_def : ettEraseListWithCost deact st.ett with ⟨ett1, cEr⟩
    dsimp only at hrEr_spec
    rw [hrEr_def] at hrEr_spec
    dsimp only at hrEr_spec
    obtain ⟨hett1_rep, hett1_nid, hcEr⟩ := hrEr_spec
    have hins_eq : insert I (activeSet S \ deact.toFinset) = activeSet (insert I S) := by
      ext K
      simp only [Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset, hmem_deact]
      constructor
      · rintro (rfl | ⟨hKa, hnot⟩)
        · exact hIact'
        · by_contra hno; exact hnot ⟨hKa, hno⟩
      · intro hKa'
        by_cases hKI : K = I
        · exact Or.inl hKI
        · right
          have hKa : K ∈ activeSet S := by
            have h1 := mem_activeSet_iff.mp hKa'
            rw [mem_activeSet_iff]
            exact ⟨(Finset.mem_insert.mp h1.1).resolve_left hKI,
              fun J hJS hne => h1.2 J (Finset.mem_insert_of_mem hJS) hne⟩
          exact ⟨hKa, fun h => h.2 hKa'⟩
    have hInot1 : I ∉ activeSet S \ deact.toFinset := fun h => hInotA (Finset.mem_sdiff.mp h).1
    have hmono1 : activeSet (insert I (activeSet S \ deact.toFinset)) =
        insert I (activeSet S \ deact.toFinset) := by
      rw [hins_eq]; exact activeSet_idempotent (insert I S)
    have hrIns_spec := ett1.ettInsertActiveWithCost_spec hett1_rep hInot1 hmono1
    rcases hrIns_def : ett1.ettInsertActiveWithCost I with ⟨ett2, cIns⟩
    dsimp only at hrIns_spec
    rw [hrIns_def] at hrIns_spec
    dsimp only at hrIns_spec
    obtain ⟨hett2_rep, hett2_nid, hcIns⟩ := hrIns_spec
    rw [hins_eq] at hett2_rep
    -- Exact active-set card relation: `|active(insert I S)| + deact.length = |active S| + 1`
    have hsub_fin : deact.toFinset ⊆ activeSet S := fun K hK =>
      hsub_deact K (List.mem_toFinset.mp hK)
    have hcard_rel : (activeSet (insert I S)).card + deact.length = (activeSet S).card + 1 := by
      rw [← hins_eq, Finset.card_insert_of_notMem hInot1, Finset.card_sdiff_of_subset hsub_fin,
        List.toFinset_card_of_nodup hnd_deact]
      have := Finset.card_le_card hsub_fin
      rw [List.toFinset_card_of_nodup hnd_deact] at this
      omega
    have hres_eq : st.insertWithCost I =
        (⟨act', ett2⟩, (AVLTree.searchVisits ⟨I⟩ st.active.front + 1) + cAct +
          (AVLTree.searchVisits ⟨I⟩ act'.front + 1) + cEr + cIns) := by
      simp only [IncGreedyTree.insertWithCost, hwas_f, Bool.not_false, hnow_t, Bool.and_self,
        ↓reduceIte, hrAct_def, hrEr_def, hrIns_def]
    dsimp only
    rw [hres_eq]
    dsimp only
    refine ⟨⟨hact'_rep, hett2_rep, by rw [hett2_nid, hett1_nid, hcard_ins]; omega⟩, ?_⟩
    have hlog_er : Nat.log 2 (st.ett.tour.nextId + 2) ≤ Nat.log 2 (2 * maxN + 4) :=
      Nat.log_mono_right (by omega)
    have hsq_er : (Nat.log 2 (st.ett.tour.nextId + 2) + 1) ^ 2 ≤
        (Nat.log 2 (2 * maxN + 4) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hlog_ins : Nat.log 2 (ett1.tour.nextId + 4) ≤ Nat.log 2 (2 * maxN + 4) :=
      Nat.log_mono_right (by omega)
    have hsq_ins : (Nat.log 2 (ett1.tour.nextId + 4) + 1) ^ 2 ≤
        (Nat.log 2 (2 * maxN + 4) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hcEr' : cEr ≤ deact.length * (2600 * (Nat.log 2 (2 * maxN + 4) + 1) ^ 2) :=
      hcEr.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2600 hsq_er))
    have hcAct' : cAct ≤ (24 * (Nat.log 2 (2 * maxN + 4) + 1) ^ 2) * (deact.length + 1) := by
      have h1 : 12 * Nat.log 2 (S.card + 2) + 12 ≤ 24 * (Nat.log 2 (2 * maxN + 4) + 1) ^ 2 := by
        nlinarith only [hlog_S, hLsq]
      exact hcAct.trans (Nat.mul_le_mul_right _ h1)
    set C := 3200 * (Nat.log 2 (2 * maxN + 4) + 1) ^ 2
    have hcardC : C * (activeSet (insert I S)).card + C * deact.length =
        C * (activeSet S).card + C := by
      have := congrArg (C * ·) hcard_rel
      linarith only [this]
    have hcIns' : cIns ≤ 3000 * (Nat.log 2 (2 * maxN + 4) + 1) ^ 2 :=
      hcIns.trans (Nat.mul_le_mul_left 3000 hsq_ins)
    dsimp only [C] at hcardC ⊢
    nlinarith only [hcWas, hcNow, hcAct', hcEr', hcIns', hLsq, hcardC]
  · -- Either `I ∈ activeSet S` or `I ∉ activeSet (insert I S)` (activeSet unchanged).
    have hact_eq : activeSet (insert I S) = activeSet S := by
      by_cases hIa : I ∈ activeSet S
      · rw [Finset.insert_eq_of_mem (activeSet_subset S hIa)]
      · have hnot' : ¬ IsActive (insert I S) I := fun h => hcond ⟨hIa, mem_activeSet_iff.mpr h⟩
        exact activeSet_insert_of_not_active hnot'
    have hbool_f : (!AVLTree.contains ⟨I⟩ st.active.front && AVLTree.contains ⟨I⟩ act'.front) =
        false := by
      by_cases hIa : I ∈ activeSet S
      · simp [hwas_iff.mpr hIa]
      · have hnot' : I ∉ activeSet (insert I S) := fun h => hcond ⟨hIa, h⟩
        have hnf : AVLTree.contains ⟨I⟩ act'.front = false :=
          Bool.eq_false_iff.mpr (fun h => hnot' (hnow_iff.mp h))
        simp [hnf]
    have hnil : deact = [] := by
      cases h : deact with
      | nil => rfl
      | cons K _ =>
        have := (hmem_deact K).mp (h ▸ List.mem_cons_self ..)
        rw [hact_eq] at this; exact absurd this.1 this.2
    have hres_eq : st.insertWithCost I =
        (⟨act', st.ett⟩, (AVLTree.searchVisits ⟨I⟩ st.active.front + 1) + cAct +
          (AVLTree.searchVisits ⟨I⟩ act'.front + 1)) := by
      simp only [IncGreedyTree.insertWithCost, hrAct_def, hbool_f, Bool.false_eq_true, ↓reduceIte]
    dsimp only
    rw [hres_eq]
    dsimp only
    have hcard_mono : S.card ≤ (insert I S).card := Finset.card_le_card (Finset.subset_insert _ _)
    refine ⟨⟨hact'_rep, by rw [hact_eq]; exact hett_rep,
      by change st.ett.tour.nextId ≤ _; omega⟩, ?_⟩
    rw [hnil, List.length_nil] at hcAct
    rw [hact_eq]
    have hcAct' : cAct ≤ 24 * (Nat.log 2 (2 * maxN + 4) + 1) ^ 2 := by
      nlinarith only [hcAct, hlog_S, hLsq]
    nlinarith only [hcWas, hcNow, hcAct', hLsq]

/-- Query `optIS S` on `IncGreedyTree` in `O(log² |S|)` worst-case visits. -/
@[expose] def IncGreedyTree.queryOptWithCost (st : IncGreedyTree α) : ℕ × ℕ :=
  st.ett.queryOptWithCost

/-- Exact specification and `O(log² |S|)` worst-case bound for `IncGreedyTree.queryOptWithCost`. -/
theorem IncGreedyTree.queryOptWithCost_spec {S : Finset (Interval α)} {st : IncGreedyTree α}
    (hr : st.Rep S) :
    let res := st.queryOptWithCost
    res.1 = optIS S ∧
    res.2 ≤ 15 * (Nat.log 2 (2 * S.card + 4) + 1) ^ 2 := by
  obtain ⟨_, hett_rep, hnid_le⟩ := hr
  obtain ⟨hval, hcost⟩ := st.ett.queryOptWithCost_spec hett_rep
  have hlog : Nat.log 2 (st.ett.tour.nextId + 2) ≤ Nat.log 2 (2 * S.card + 4) :=
    Nat.log_mono_right (by omega)
  have hsq : (Nat.log 2 (st.ett.tour.nextId + 2) + 1) ^ 2 ≤
      (Nat.log 2 (2 * S.card + 4) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  dsimp only [IncGreedyTree.queryOptWithCost]
  exact ⟨hval.trans (greedyIS_activeSet_eq_optIS S), by nlinarith only [hcost, hsq]⟩

end IncrementalDIS

/-- Operations for incremental (insert-only) 1-machine Dynamic Interval Scheduling. -/
inductive IncDisOp (α : Type) [LinearOrder α] where
  /-- Insert an interval into the current collection. -/
  | insert (I : Interval α) : IncDisOp α
  /-- Query the maximum size of a pairwise compatible subset. -/
  | query : IncDisOp α

/-- Result type for each `IncDisOp α`. -/
abbrev IncDisOp.Result {α : Type} [LinearOrder α] : IncDisOp α → Type
  | .insert _ => Unit
  | .query => ℕ

/-- Pure transition function for incremental 1-machine DIS. -/
@[expose] noncomputable def incDisSpecStep (α : Type) [LinearOrder α] (S : Finset (Interval α)) :
    (o : IncDisOp α) → Finset (Interval α) × o.Result
  | .insert I => (insert I S, ())
  | .query => (S, optIS S)

/-- Abstract state-transition specification of incremental 1-machine DIS up to size `maxN`
(Remark 9, `main.tex:601-616`). -/
noncomputable abbrev incDisSpec (α : Type) [LinearOrder α] (maxN : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (incDisSpecStep α) (fun S _ => S.card ≤ maxN)

section IncrementalDIS

variable {α : Type} [LinearOrder α]

/-- Executable step function for `IncGreedyTree`. -/
@[expose] def incDisStep (st : IncGreedyTree α) :
    (o : IncDisOp α) → StepResult (IncGreedyTree α) ℕ o.Result
  | .insert I =>
    let r := st.insertWithCost I
    ⟨r.1, (), r.2⟩
  | .query =>
    let r := st.queryOptWithCost
    ⟨st, r.1, r.2⟩

/-- `StateTransitionImpl` of `incDisSpec α maxN` backed by `IncGreedyTree`. -/
@[expose] noncomputable def incDisImpl (maxN : ℕ) :
    StateTransitionImpl (incDisSpec α maxN) (Execution.ofStep (incDisStep (α := α))) :=
  StateTransitionImpl.ofStep (D := incDisSpec α maxN)
    (fun S st => IncGreedyTree.Rep S st) incDisStep fun {S st} o hr hv => by
      cases o with
      | insert I => exact ⟨rfl, (st.insertWithCost_spec hr I hv).1⟩
      | query => exact ⟨(st.queryOptWithCost_spec hr).1, hr⟩

/-- Potential function for incremental DIS (`O(log² maxN) * |activeSet S|`). -/
@[expose] def incDisPotential (maxN : ℕ) (S : Finset (Interval α)) (_ : IncGreedyTree α) : ℕ :=
  3200 * (Nat.log 2 (2 * maxN + 4) + 1) ^ 2 * (activeSet S).card

/-- Per-operation amortized charge for incremental DIS (`O(log² maxN)`). -/
@[expose] def incDisCharge (maxN : ℕ) (_ : Finset (Interval α)) (_ : IncDisOp α) : ℕ :=
  6400 * (Nat.log 2 (2 * maxN + 4) + 1) ^ 2

/-- **Remark 9 (`main.tex:601-616`)**: `IncGreedyTree` implements incremental 1-machine DIS
(`incDisSpec α maxN`) with an `Amortized` certificate of `O(log² maxN)` visits per insertion and
`O(log² |S|)` worst-case visits per `optIS` query. -/
theorem remark_incremental_dis (maxN : ℕ) :
    Amortized (incDisImpl (α := α) maxN) id (incDisPotential maxN) (incDisCharge maxN) := by
  refine Amortized.ofFn fun {S st o a st' trace} hr hv he => ?_
  have he' : incDisStep st o = ⟨st', a, trace⟩ := he
  cases o with
  | insert I =>
    have hs := st.insertWithCost_spec hr I hv
    simp only [incDisStep, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((incDisSpec α maxN).stepFn S (.insert I)).1 = insert I S := rfl
    rw [hstep]
    unfold incDisPotential incDisCharge
    dsimp only [id]
    have h2 := hs.2
    omega
  | query =>
    have hq := st.queryOptWithCost_spec hr
    simp only [incDisStep, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((incDisSpec α maxN).stepFn S .query).1 = S := rfl
    rw [hstep]
    unfold incDisPotential incDisCharge
    dsimp only [id]
    have hlog : Nat.log 2 (2 * S.card + 4) ≤ Nat.log 2 (2 * maxN + 4) :=
      Nat.log_mono_right (by omega)
    have hsq : (Nat.log 2 (2 * S.card + 4) + 1) ^ 2 ≤ (Nat.log 2 (2 * maxN + 4) + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 := hq.2
    nlinarith only [h2, hsq]

end IncrementalDIS

end Papers.arxiv_2203_14310
