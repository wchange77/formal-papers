module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.SignatureTrie
import Mathlib.Data.Finset.Card

/-!
# AHNR Signature-Trie Adjacency Builder, Iterative DFS, and Deterministic Order Verifier

Completes the deterministic trie-traversal and verification stage of Andersson–Hagerup–Nilsson–
Raman (1998) signature sorting:

* `buildAdj` & `buildAdj_spec`: linear `O(nextId + |edges|)` adjacency-list construction preserving
  sorted edge order at every internal node.
* `dfsTrie` & `dfsTrie_spec`: fuel-bounded iterative pre-order DFS in `O(nextId)` steps;
  unconditionally emits a permutation of all trie leaves, and under collision-free chunk hashing
  emits leaves in strictly increasing key order.
* `verifySortedBids` & `verifySortedBids_spec`: `O(g)` deterministic certificate check verifying
  that the DFS output is a permutation of `0..g-1` with strictly ascending bucket keys.
-/

public section

namespace Papers.arxiv_2508_05124

/-! ## Adjacency List Builder -/

private def buildAdjLoop (sortedEdges : Array (ℕ × (ℕ × ℕ))) (i : ℕ)
    (adj : Array (Array ℕ)) : CostM (Array (Array ℕ)) :=
  if h : i < sortedEdges.size then
    let e := sortedEdges[i]'h
    let u := e.2.1
    let v := e.2.2
    let cur := adj.getD u #[]
    (buildAdjLoop sortedEdges (i + 1) (adj.setIfInBounds u (cur.push v))).bind fun out =>
      CostM.charge 4 out
  else
    CostM.charge 1 adj
termination_by sortedEdges.size - i

/-- Builds per-node child adjacency arrays from `sortedEdges` in `O(nextId + sortedEdges.size)`
steps, preserving the sorted edge order at every parent node `u < nextId`. -/
def buildAdj (nextId : ℕ) (sortedEdges : Array (ℕ × (ℕ × ℕ))) : CostM (Array (Array ℕ)) :=
  (CostM.replicate nextId (#[] : Array ℕ)).bind fun init =>
    (buildAdjLoop sortedEdges 0 init).bind fun out => CostM.charge 1 out

private theorem buildAdjLoop_spec (sortedEdges : Array (ℕ × (ℕ × ℕ))) (nextId : ℕ)
    (hpar : ∀ e ∈ sortedEdges.toList, e.2.1 < nextId) :
    ∀ (i : ℕ) (adj : Array (Array ℕ)), i ≤ sortedEdges.size → (hsz : adj.size = nextId) →
      let res := buildAdjLoop sortedEdges i adj
      ∃ hres_sz : res.val.size = nextId,
        (∀ u (hu : u < nextId),
          (res.val[u]'(hres_sz.symm ▸ hu)).toList = (adj[u]'(hsz.symm ▸ hu)).toList ++
            (sortedEdges.toList.drop i).filterMap fun e =>
              if e.2.1 = u then some e.2.2 else none) ∧
        res.cost ≤ 4 * (sortedEdges.size - i) + 1 := by
  intro i
  induction hrem : sortedEdges.size - i generalizing i with
  | zero =>
    intro adj hi hsz
    have hieq : i = sortedEdges.size := by omega
    subst hieq
    unfold buildAdjLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    refine ⟨hsz, fun u hu => ?_, by omega⟩
    rw [List.drop_of_length_le (by simp)]
    simp
  | succ rem ih =>
    intro adj hi hsz
    have hi_lt : i < sortedEdges.size := by omega
    set e := sortedEdges[i]'hi_lt
    set adj1 := adj.setIfInBounds e.2.1 ((adj.getD e.2.1 #[]).push e.2.2)
    have hstep : buildAdjLoop sortedEdges i adj =
        (buildAdjLoop sortedEdges (i + 1) adj1).bind fun out => CostM.charge 4 out := by
      conv_lhs => unfold buildAdjLoop
      simp only [hi_lt, ↓reduceDIte]
      rfl
    have hsz1 : adj1.size = nextId := by simp [adj1, hsz]
    obtain ⟨rsz, rlist, rcost⟩ := ih (i + 1) (by omega) adj1 (by omega) hsz1
    dsimp only
    rw [hstep]
    simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
    refine ⟨rsz, fun u hu => ?_, by omega⟩
    rw [rlist u hu]
    have hdrop : sortedEdges.toList.drop i = e :: sortedEdges.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi_lt), Array.getElem_toList]
    rw [hdrop, List.filterMap_cons]
    have he_lt : e.2.1 < nextId :=
      hpar e (by dsimp only [e]; rw [← Array.getElem_toList]; exact List.getElem_mem _)
    by_cases heu : e.2.1 = u
    · simp only [heu, ↓reduceIte]
      have hget1 : adj1[u]'(hsz1.symm ▸ hu) = (adj[u]'(hsz.symm ▸ hu)).push e.2.2 := by
        dsimp only [adj1]
        simp only [heu]
        rw [Array.getElem_setIfInBounds_self, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hget1, Array.toList_push, List.append_assoc, List.singleton_append]
    · simp only [heu, ↓reduceIte]
      have hget1 : adj1[u]'(hsz1.symm ▸ hu) = adj[u]'(hsz.symm ▸ hu) := by
        dsimp only [adj1]
        simp only [Array.setIfInBounds, show e.2.1 < adj.size by omega, ↓reduceDIte]
        exact Array.getElem_set_ne (by omega) (by omega) heu
      rw [hget1]

/-- Exact specification of `buildAdj`. -/
theorem buildAdj_spec (nextId : ℕ) (sortedEdges : Array (ℕ × (ℕ × ℕ)))
    (hpar : ∀ e ∈ sortedEdges.toList, e.2.1 < nextId) :
    let res := buildAdj nextId sortedEdges
    ∃ hres_sz : res.val.size = nextId,
      (∀ u (hu : u < nextId),
        (res.val[u]'(hres_sz.symm ▸ hu)).toList =
          sortedEdges.toList.filterMap fun e => if e.2.1 = u then some e.2.2 else none) ∧
      res.cost ≤ nextId + 4 * sortedEdges.size + 3 := by
  unfold buildAdj
  simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
    CostM.val_replicate, CostM.cost_replicate]
  obtain ⟨hsz, hlist, hcost⟩ :=
    buildAdjLoop_spec sortedEdges nextId hpar 0 (Array.replicate nextId #[])
      (Nat.zero_le _) Array.size_replicate
  refine ⟨hsz, fun u hu => ?_, by omega⟩
  have hu_eq := hlist u hu
  simp only [Array.getElem_replicate, Array.toList_empty, List.nil_append,
    List.drop_zero] at hu_eq
  exact hu_eq

/-! ## Fuel-Bounded Iterative Pre-Order DFS -/

private def prependRevLoop (arr : Array ℕ) (j : ℕ) (work : List ℕ) : CostM (List ℕ) :=
  if h : j < arr.size then
    let v := arr[arr.size - 1 - j]'(by omega)
    (prependRevLoop arr (j + 1) (v :: work)).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 work
termination_by arr.size - j

private theorem prependRevLoop_spec (arr : Array ℕ) :
    ∀ j work, j ≤ arr.size →
      let res := prependRevLoop arr j work
      res.val = arr.toList.take (arr.size - j) ++ work ∧
      res.cost ≤ 2 * (arr.size - j) + 1 := by
  intro j
  induction hrem : arr.size - j generalizing j with
  | zero =>
    intro work hj
    have hjeq : j = arr.size := by omega
    subst hjeq
    unfold prependRevLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.take_zero, List.nil_append]
    exact ⟨trivial, by omega⟩
  | succ rem ih =>
    intro work hj
    have hj_lt : j < arr.size := by omega
    have hstep : prependRevLoop arr j work =
        (prependRevLoop arr (j + 1) (arr[arr.size - 1 - j]'(by omega) :: work)).bind fun out =>
          CostM.charge 2 out := by
      conv_lhs => unfold prependRevLoop
      simp only [hj_lt, ↓reduceDIte]
    obtain ⟨rval, rcost⟩ := ih (j + 1) (by omega) (arr[arr.size - 1 - j]'(by omega) :: work)
      (by omega)
    dsimp only
    rw [hstep]
    simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
    refine ⟨?_, by omega⟩
    rw [rval]
    have htake : arr.toList.take (rem + 1) =
        arr.toList.take rem ++ [arr[arr.size - 1 - j]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega), Array.getElem_toList]
      have hidx : rem = arr.size - 1 - j := by omega
      simp only [hidx]
    rw [htake, List.append_assoc]
    rfl

private def dfsLoop (leaves : Array (Option ℕ)) (adj : Array (Array ℕ)) :
    ℕ → List ℕ → Array ℕ → CostM (Array ℕ)
  | 0, _, out => CostM.charge 1 out
  | _, [], out => CostM.charge 1 out
  | fuel + 1, u :: rest, out =>
    let out' := match leaves.getD u none with
      | some b => out.push b
      | none => out
    let ch := adj.getD u #[]
    (prependRevLoop ch 0 rest).bind fun rest' =>
      (dfsLoop leaves adj fuel rest' out').bind fun ans => CostM.charge 3 ans

/-- Fuel-bounded iterative pre-order DFS of the compressed signature trie starting at root `0`. -/
def dfsTrie (nextId : ℕ) (leaves : Array (Option ℕ)) (adj : Array (Array ℕ)) :
    CostM (Array ℕ) :=
  dfsLoop leaves adj nextId [0] #[]

private def treeNodes (q : ℕ) (adj : Array (Array ℕ)) (dep : ℕ → ℕ)
    (hdep : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep u < dep v ∧ dep v ≤ q) (u : ℕ) : List ℕ :=
  u :: ((adj.getD u #[]).toList.attach.flatMap fun ⟨v, hv⟩ =>
    have : q + 1 - dep v < q + 1 - dep u := by have := hdep u v hv; omega
    treeNodes q adj dep hdep v)
termination_by q + 1 - dep u

private def treeEdges (q : ℕ) (adj : Array (Array ℕ)) (dep : ℕ → ℕ)
    (hdep : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep u < dep v ∧ dep v ≤ q) (u : ℕ) : ℕ :=
  (adj.getD u #[]).size +
    ((adj.getD u #[]).toList.attach.map fun ⟨v, hv⟩ =>
      have : q + 1 - dep v < q + 1 - dep u := by have := hdep u v hv; omega
      treeEdges q adj dep hdep v).sum
termination_by q + 1 - dep u

private theorem list_flatMap_attach {α β : Type} (L : List α) (f : α → List β) :
    L.attach.flatMap (fun x => f x.1) = L.flatMap f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (f x ++ ·) ih

private theorem treeNodes_eq (q : ℕ) (adj : Array (Array ℕ)) (dep : ℕ → ℕ)
    (hdep : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep u < dep v ∧ dep v ≤ q) (u : ℕ) :
    treeNodes q adj dep hdep u =
      u :: (adj.getD u #[]).toList.flatMap (treeNodes q adj dep hdep) := by
  conv_lhs => unfold treeNodes
  congr 1
  exact list_flatMap_attach _ _

private theorem treeEdges_eq (q : ℕ) (adj : Array (Array ℕ)) (dep : ℕ → ℕ)
    (hdep : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep u < dep v ∧ dep v ≤ q) (u : ℕ) :
    treeEdges q adj dep hdep u =
      (adj.getD u #[]).size + ((adj.getD u #[]).toList.map (treeEdges q adj dep hdep)).sum := by
  conv_lhs => unfold treeEdges
  congr 1
  rw [List.map_attach_eq_pmap]
  simp [List.pmap_eq_map]

private theorem treeEdges_add_one (q : ℕ) (adj : Array (Array ℕ)) (dep : ℕ → ℕ)
    (hdep : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep u < dep v ∧ dep v ≤ q) :
    ∀ u, treeEdges q adj dep hdep u + 1 = (treeNodes q adj dep hdep u).length := by
  intro u
  induction hk : q + 1 - dep u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rw [treeEdges_eq, treeNodes_eq, List.length_cons, List.length_flatMap]
    have hmap : ((adj.getD u #[]).toList.map fun v => (treeNodes q adj dep hdep v).length) =
        ((adj.getD u #[]).toList.map fun v => treeEdges q adj dep hdep v + 1) := by
      refine List.map_congr_left fun v hv => ?_
      have hv_d := hdep u v hv
      exact (ih (q + 1 - dep v) (by omega) v rfl).symm
    rw [hmap]
    have hsum : ∀ L : List ℕ, (L.map (fun v => treeEdges q adj dep hdep v + 1)).sum =
        (L.map (treeEdges q adj dep hdep)).sum + L.length := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ihL => simp [ihL]; omega
    rw [hsum, Array.length_toList]
    omega

private theorem dfsLoop_spec (q : ℕ) (leaves : Array (Option ℕ)) (adj : Array (Array ℕ))
    (dep : ℕ → ℕ) (hdep : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep u < dep v ∧ dep v ≤ q) :
    ∀ n work fuel out,
      (work.flatMap (treeNodes q adj dep hdep)).length = n →
      n ≤ fuel →
      let res := dfsLoop leaves adj fuel work out
      res.val.toList = out.toList ++
        (work.flatMap (treeNodes q adj dep hdep)).filterMap (fun u => leaves.getD u none) ∧
      res.cost ≤ 4 * n + 2 * (work.map (treeEdges q adj dep hdep)).sum + 1 := by
  intro n
  induction n with
  | zero =>
    intro work fuel out hn _
    cases work with
    | nil =>
      cases fuel <;> simp [dfsLoop]
    | cons u rest =>
      rw [List.flatMap_cons, treeNodes_eq] at hn
      simp at hn
  | succ n ih =>
    intro work fuel out hn hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      cases work with
      | nil => simp at hn
      | cons u rest =>
        unfold dfsLoop
        simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
        set ch := adj.getD u #[]
        obtain ⟨hpr_val, hpr_cost⟩ := prependRevLoop_spec ch 0 rest (Nat.zero_le _)
        simp only [Nat.sub_zero, List.take_of_length_le (show ch.toList.length ≤ ch.size by simp)]
          at hpr_val hpr_cost
        rw [hpr_val]
        have hflat_eq : (u :: rest).flatMap (treeNodes q adj dep hdep) =
            u :: (ch.toList ++ rest).flatMap (treeNodes q adj dep hdep) := by
          rw [List.flatMap_cons, treeNodes_eq, List.cons_append, List.flatMap_append]
        have hn' : ((ch.toList ++ rest).flatMap (treeNodes q adj dep hdep)).length = n := by
          rw [hflat_eq, List.length_cons] at hn; omega
        set out' := match leaves.getD u none with | some b => out.push b | none => out
        obtain ⟨rval, rcost⟩ := ih (ch.toList ++ rest) fuel' out' hn' (by omega)
        refine ⟨?_, ?_⟩
        · rw [rval, hflat_eq, List.filterMap_cons]
          cases hlu : leaves.getD u none with
          | none => simp [out', hlu]
          | some b => simp [out', hlu, Array.toList_push, List.append_assoc]
        · have hedge_eq : ((u :: rest).map (treeEdges q adj dep hdep)).sum =
              ch.size + ((ch.toList ++ rest).map (treeEdges q adj dep hdep)).sum := by
            rw [List.map_cons, List.sum_cons, treeEdges_eq, List.map_append, List.sum_append]
            change ch.size + (ch.toList.map (treeEdges q adj dep hdep)).sum + _ = _
            omega
          omega

private def isAnc (par dep : ℕ → ℕ) (hpar : ∀ v, v ≠ 0 → dep (par v) < dep v)
    (u x : ℕ) : Prop :=
  u = x ∨ ∃ hx : x ≠ 0,
    have : dep (par x) < dep x := hpar x hx
    isAnc par dep hpar u (par x)
termination_by dep x

private theorem isAnc_dep_le {par dep : ℕ → ℕ} (hpar : ∀ v, v ≠ 0 → dep (par v) < dep v) :
    ∀ u x, isAnc par dep hpar u x → dep u ≤ dep x := by
  intro u x
  induction hd : dep x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    intro h
    unfold isAnc at h
    rcases h with rfl | ⟨hx, hanc⟩
    · omega
    · have hlt := hpar x hx
      have hle := ih (dep (par x)) (by omega) (par x) rfl hanc
      omega

private theorem isAnc_zero {n : ℕ} {par dep : ℕ → ℕ} (hpar : ∀ v, v ≠ 0 → dep (par v) < dep v)
    (hpar_lt : ∀ v, v ≠ 0 → v < n → par v < n) :
    ∀ x < n, isAnc par dep hpar 0 x := by
  intro x
  induction hd : dep x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    intro hx
    unfold isAnc
    by_cases hx0 : x = 0
    · exact Or.inl hx0.symm
    · exact Or.inr ⟨hx0, ih (dep (par x)) (by have := hpar x hx0; omega)
        (par x) rfl (hpar_lt x hx0 hx)⟩

private theorem isAnc_lt {n : ℕ} {par dep : ℕ → ℕ} (hpar : ∀ v, v ≠ 0 → dep (par v) < dep v)
    (hpar_lt : ∀ v, v ≠ 0 → v < n → par v < n) :
    ∀ u x, x < n → isAnc par dep hpar u x → u < n := by
  intro u x
  induction hd : dep x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    intro hx h
    unfold isAnc at h
    rcases h with rfl | ⟨hx0, hanc⟩
    · exact hx
    · exact ih (dep (par x)) (by have := hpar x hx0; omega) (par x) rfl (hpar_lt x hx0 hx) hanc

private theorem isAnc_step_unique {par dep : ℕ → ℕ} (hpar : ∀ v, v ≠ 0 → dep (par v) < dep v) :
    ∀ u x, isAnc par dep hpar u x → u ≠ x →
      ∃ v, v ≠ 0 ∧ par v = u ∧ isAnc par dep hpar v x ∧
        ∀ v', v' ≠ 0 → par v' = u → isAnc par dep hpar v' x → v' = v := by
  intro u x
  induction hd : dep x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    intro h hne
    unfold isAnc at h
    rcases h with rfl | ⟨hx, hanc⟩
    · exact absurd rfl hne
    · by_cases hpx : u = par x
      · refine ⟨x, hx, hpx.symm, by unfold isAnc; exact Or.inl rfl, ?_⟩
        intro v' hv' hpv' hanc'
        unfold isAnc at hanc'
        rcases hanc' with rfl | ⟨_, hanc_p⟩
        · rfl
        · exfalso
          have h1 := isAnc_dep_le hpar v' (par x) hanc_p
          have h2 := hpar v' hv'
          rw [hpv', hpx] at h2
          omega
      · obtain ⟨v, hv0, hpv, hanc_v, huniq⟩ :=
          ih (dep (par x)) (by have := hpar x hx; omega) (par x) rfl hanc hpx
        refine ⟨v, hv0, hpv, by unfold isAnc; exact Or.inr ⟨hx, hanc_v⟩, ?_⟩
        intro v' hv' hpv' hanc'
        unfold isAnc at hanc'
        rcases hanc' with rfl | ⟨_, hanc_p⟩
        · exact absurd hpv'.symm hpx
        · exact huniq v' hv' hpv' hanc_p

private theorem isAnc_par {par dep : ℕ → ℕ} (hpar : ∀ v, v ≠ 0 → dep (par v) < dep v)
    {v : ℕ} (hv : v ≠ 0) : ∀ x, isAnc par dep hpar v x → isAnc par dep hpar (par v) x := by
  intro x
  induction hd : dep x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    intro h
    unfold isAnc at h
    rcases h with rfl | ⟨hx0, hanc_p⟩
    · unfold isAnc; exact Or.inr ⟨hv, by unfold isAnc; exact Or.inl rfl⟩
    · unfold isAnc
      exact Or.inr ⟨hx0, ih (dep (par x)) (by have := hpar x hx0; omega) (par x) rfl hanc_p⟩

private theorem treeNodes_count_eq_isAnc (q nextId : ℕ) (adj : Array (Array ℕ))
    (dep par : ℕ → ℕ)
    (hdep : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep u < dep v ∧ dep v ≤ q)
    (hpar : ∀ v, v ≠ 0 → dep (par v) < dep v)
    (hpar_lt : ∀ v, v ≠ 0 → v < nextId → par v < nextId)
    (hadj_nd : ∀ u < nextId, (adj.getD u #[]).toList.Nodup)
    (hadj_mem : ∀ u < nextId, ∀ v, v ∈ (adj.getD u #[]).toList ↔ v < nextId ∧ v ≠ 0 ∧ par v = u) :
    ∀ u < nextId, ∀ x < nextId,
      (isAnc par dep hpar u x → (treeNodes q adj dep hdep u).count x = 1) ∧
      (¬ isAnc par dep hpar u x → (treeNodes q adj dep hdep u).count x = 0) := by
  intro u
  induction hk : q + 1 - dep u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    intro hu x hx
    rw [treeNodes_eq, List.count_cons, List.count_flatMap, Function.comp_def]
    by_cases hux : u = x
    · subst hux
      have hzero : ((adj.getD u #[]).toList.map fun v => (treeNodes q adj dep hdep v).count u).sum
          = 0 := by
        apply List.sum_eq_zero
        intro c hc
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
        have hv_ok := (hadj_mem u hu v).mp hv
        have hv_d := hdep u v hv
        have hnot : ¬ isAnc par dep hpar v u := fun h => by
          have := isAnc_dep_le hpar v u h; omega
        exact (ih (q + 1 - dep v) (by omega) v rfl hv_ok.1 u hu).2 hnot
      have hanc_self : isAnc par dep hpar u u := by unfold isAnc; exact Or.inl rfl
      rw [hzero]
      exact ⟨fun _ => by simp, fun h => absurd hanc_self h⟩
    · have hbeq : (u == x) = false := beq_false_of_ne hux
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨fun hanc => ?_, fun hanc => ?_⟩
      · obtain ⟨v0, hv0_ne, hpv0, hanc_v0, huniq⟩ := isAnc_step_unique hpar u x hanc hux
        have hv0_lt : v0 < nextId := isAnc_lt hpar hpar_lt v0 x hx hanc_v0
        have hv0_mem : v0 ∈ (adj.getD u #[]).toList :=
          (hadj_mem u hu v0).mpr ⟨hv0_lt, hv0_ne, hpv0⟩
        have hmap_eq : ((adj.getD u #[]).toList.map fun v =>
              (treeNodes q adj dep hdep v).count x) =
            ((adj.getD u #[]).toList.map fun v => if v = v0 then 1 else 0) := by
          refine List.map_congr_left fun v hv => ?_
          have hv_ok := (hadj_mem u hu v).mp hv
          have hv_d := hdep u v hv
          have hih := ih (q + 1 - dep v) (by omega) v rfl hv_ok.1 x hx
          by_cases hvv0 : v = v0
          · subst hvv0; simp [hih.1 hanc_v0]
          · have hnot : ¬ isAnc par dep hpar v x := fun h =>
              hvv0 (huniq v hv_ok.2.1 hv_ok.2.2 h)
            simp [hvv0, hih.2 hnot]
        rw [hmap_eq]
        have hsum_one : ∀ (L : List ℕ), L.Nodup → v0 ∈ L →
            (L.map fun v => if v = v0 then 1 else 0).sum = 1 := by
          intro L
          induction L with
          | nil => intro _ h; cases h
          | cons a as ihL =>
            intro hnd hm
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hm with rfl | hmem
            · have hz : (as.map fun v => if v = v0 then 1 else 0).sum = 0 := by
                apply List.sum_eq_zero
                intro c hc
                obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
                have hne : v ≠ v0 := fun h => hnd.1 (h ▸ hv)
                simp [hne]
              simp [hz]
            · have hne : a ≠ v0 := fun h => hnd.1 (h ▸ hmem)
              simp [hne, ihL hnd.2 hmem]
        exact hsum_one _ (hadj_nd u hu) hv0_mem
      · apply List.sum_eq_zero
        intro c hc
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
        have hv_ok := (hadj_mem u hu v).mp hv
        have hv_d := hdep u v hv
        have hnot : ¬ isAnc par dep hpar v x := fun h => by
          apply hanc
          have hstep := isAnc_par hpar hv_ok.2.1 x h
          rwa [hv_ok.2.2] at hstep
        exact (ih (q + 1 - dep v) (by omega) v rfl hv_ok.1 x hx).2 hnot

private theorem treeNodes_mem_lt (q nextId : ℕ) (adj : Array (Array ℕ)) (dep : ℕ → ℕ)
    (hdep : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep u < dep v ∧ dep v ≤ q)
    (hlt : ∀ u < nextId, ∀ v ∈ (adj.getD u #[]).toList, v < nextId) :
    ∀ u < nextId, ∀ x ∈ treeNodes q adj dep hdep u, x < nextId := by
  intro u
  induction hk : q + 1 - dep u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    intro hu x hx
    rw [treeNodes_eq, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hu
    · obtain ⟨v, hv, hxv⟩ := List.mem_flatMap.mp hmem
      have hv_d := hdep u v hv
      exact ih (q + 1 - dep v) (by omega) v rfl (hlt u hu v hv) x hxv

private theorem treeNodes_pref_eq (q s : ℕ) (adj : Array (Array ℕ)) (dep rep : ℕ → ℕ)
    (hdep : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep u < dep v ∧ dep v ≤ q)
    (hpref : ∀ u, ∀ v ∈ (adj.getD u #[]).toList,
      ∀ j < dep u, chunkAt q s j (rep v) = chunkAt q s j (rep u)) :
    ∀ u, ∀ w ∈ treeNodes q adj dep hdep u,
      ∀ j < dep u, chunkAt q s j (rep w) = chunkAt q s j (rep u) := by
  intro u
  induction hk : q + 1 - dep u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    intro w hw j hj
    rw [treeNodes_eq, List.mem_cons] at hw
    rcases hw with rfl | hmem
    · rfl
    · obtain ⟨v, hv, hwv⟩ := List.mem_flatMap.mp hmem
      have hv_d := hdep u v hv
      rw [ih (q + 1 - dep v) (by omega) v rfl w hwv j (by omega), hpref u v hv j hj]

private theorem treeNodes_leaves_pairwise (p s : ℕ) (leaves : Array (Option ℕ))
    (adj : Array (Array ℕ)) (keyOf dep rep : ℕ → ℕ)
    (hkey_lt : ∀ b, keyOf b < 2 ^ (2 ^ p * s))
    (hdep : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep u < dep v ∧ dep v ≤ 2 ^ p)
    (hleaf : ∀ u b, leaves.getD u none = some b → dep u = 2 ^ p ∧ rep u = keyOf b)
    (hpref : ∀ u, ∀ v ∈ (adj.getD u #[]).toList,
      ∀ j < dep u, chunkAt (2 ^ p) s j (rep v) = chunkAt (2 ^ p) s j (rep u))
    (hord : ∀ u, (adj.getD u #[]).toList.Pairwise
      (fun v1 v2 => chunkAt (2 ^ p) s (dep u) (rep v1) < chunkAt (2 ^ p) s (dep u) (rep v2))) :
    ∀ u, ((treeNodes (2 ^ p) adj dep hdep u).filterMap (fun w => leaves.getD w none)).Pairwise
      (fun b1 b2 => keyOf b1 < keyOf b2) := by
  intro u
  induction hk : 2 ^ p + 1 - dep u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rw [treeNodes_eq, List.filterMap_cons]
    cases hlu : leaves.getD u none with
    | some b =>
      have hdu : dep u = 2 ^ p := (hleaf u b hlu).1
      have hnil : (adj.getD u #[]).toList = [] := by
        cases hc : (adj.getD u #[]).toList with
        | nil => rfl
        | cons v _ =>
          have := hdep u v (by rw [hc]; exact List.mem_cons_self ..)
          omega
      rw [hnil, List.flatMap_nil, List.filterMap_nil]
      exact List.pairwise_singleton _ _
    | none =>
      rw [List.filterMap_flatMap]
      have hflat_eq : ((adj.getD u #[]).toList.flatMap fun v =>
            (treeNodes (2 ^ p) adj dep hdep v).filterMap fun w => leaves.getD w none) =
          ((adj.getD u #[]).toList.map fun v =>
            (treeNodes (2 ^ p) adj dep hdep v).filterMap fun w => leaves.getD w none).flatten := by
        induction (adj.getD u #[]).toList with
        | nil => rfl
        | cons x xs ihL => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ihL]
      rw [hflat_eq, List.pairwise_flatten]
      refine ⟨?_, ?_⟩
      · intro L hL
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL
        have hv_d := hdep u v hv
        exact ih (2 ^ p + 1 - dep v) (by omega) v rfl
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {v1 v2} hv1 hv2 hlt b1 hb1 b2 hb2 => ?_) (hord u)
        obtain ⟨w1, hw1, hlw1⟩ := List.mem_filterMap.mp hb1
        obtain ⟨w2, hw2, hlw2⟩ := List.mem_filterMap.mp hb2
        have hv1_d := hdep u v1 hv1
        have hv2_d := hdep u v2 hv2
        have hw1_rep : rep w1 = keyOf b1 := (hleaf w1 b1 hlw1).2
        have hw2_rep : rep w2 = keyOf b2 := (hleaf w2 b2 hlw2).2
        have hdu_lt : dep u < 2 ^ p := lt_of_lt_of_le hv1_d.1 hv1_d.2
        refine lt_of_chunkAt_lt (hkey_lt b1) (hkey_lt b2) hdu_lt ?_ ?_
        · intro j hj
          rw [← hw1_rep, ← hw2_rep,
            treeNodes_pref_eq (2 ^ p) s adj dep rep hdep hpref v1 w1 hw1 j (by omega),
            treeNodes_pref_eq (2 ^ p) s adj dep rep hdep hpref v2 w2 hw2 j (by omega),
            hpref u v1 hv1 j hj, hpref u v2 hv2 j hj]
        · rw [← hw1_rep, ← hw2_rep,
            treeNodes_pref_eq (2 ^ p) s adj dep rep hdep hpref v1 w1 hw1 (dep u) hv1_d.1,
            treeNodes_pref_eq (2 ^ p) s adj dep rep hdep hpref v2 w2 hw2 (dep u) hv2_d.1]
          exact hlt

/-- Full specification of `dfsTrie` on the adjacency list built from sorted trie edges:
unconditionally `O(nextId)` steps and exact leaf permutation; under `useNoCol`, leaves are
emitted in strictly ascending order of `keyOf`. -/
theorem dfsTrie_spec {p s : ℕ} (nextId : ℕ) (leaves : Array (Option ℕ))
    (edges sortedEdges : Array (ℕ × (ℕ × ℕ))) (adj : Array (Array ℕ))
    (keyOf dep rep : ℕ → ℕ) (useNoCol : Prop)
    (hnid_pos : 1 ≤ nextId) (hlvs_sz : leaves.size = nextId) (hadj_sz : adj.size = nextId)
    (hdep0 : dep 0 = 0)
    (hkey_lt : ∀ b, keyOf b < 2 ^ (2 ^ p * s))
    (hperm_nodes : (0 :: edges.toList.map (fun e => e.2.2)).Perm (List.range nextId))
    (hedge_ok : ∀ e ∈ edges.toList,
      e.2.1 < nextId ∧ e.2.2 < nextId ∧ dep e.2.1 < dep e.2.2 ∧ dep e.2.2 ≤ 2 ^ p ∧
      e.1 = e.2.1 * 2 ^ s + chunkAt (2 ^ p) s (dep e.2.1) (rep e.2.2))
    (hleaf_dep : ∀ u (hu : u < nextId) b, leaves[u]'(hlvs_sz.symm ▸ hu) = some b →
      dep u = 2 ^ p ∧ rep u = keyOf b)
    (hse_perm : sortedEdges.toList.Perm edges.toList)
    (hse_pw : sortedEdges.toList.Pairwise (fun a b => a.1 ≤ b.1))
    (hadj_list : ∀ u (hu : u < nextId), (adj[u]'(hadj_sz.symm ▸ hu)).toList =
      sortedEdges.toList.filterMap fun e => if e.2.1 = u then some e.2.2 else none)
    (hedge_pref : useNoCol → ∀ e ∈ edges.toList, ∀ j < dep e.2.1,
      chunkAt (2 ^ p) s j (rep e.2.2) = chunkAt (2 ^ p) s j (rep e.2.1))
    (hedge_distinct : useNoCol → ∀ e1 ∈ edges.toList, ∀ e2 ∈ edges.toList,
      e1.2.1 = e2.2.1 → e1.2.2 ≠ e2.2.2 →
      chunkAt (2 ^ p) s (dep e1.2.1) (rep e1.2.2) ≠
        chunkAt (2 ^ p) s (dep e2.2.1) (rep e2.2.2)) :
    let res := dfsTrie nextId leaves adj
    res.val.toList.Perm (leaves.toList.filterMap id) ∧
    res.cost ≤ 6 * nextId + 1 ∧
    (useNoCol → res.val.toList.Pairwise (fun b1 b2 => keyOf b1 < keyOf b2)) := by
  classical
  have hnd_nodes : (0 :: edges.toList.map (fun e => e.2.2)).Nodup :=
    hperm_nodes.nodup_iff.mpr List.nodup_range
  rw [List.nodup_cons] at hnd_nodes
  have hmem_adj_edge : ∀ u, ∀ v ∈ (adj.getD u #[]).toList,
      ∃ e ∈ edges.toList, e.2.1 = u ∧ e.2.2 = v := by
    intro u v hv
    by_cases hu : u < nextId
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        hadj_list u hu] at hv
      obtain ⟨e, he, hif⟩ := List.mem_filterMap.mp hv
      split_ifs at hif with heu
      · simp only [Option.some.injEq] at hif
        exact ⟨e, hse_perm.subset he, heu, hif⟩
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none] at hv
      simp at hv
  have hex_par : ∀ v, v ≠ 0 → v < nextId → ∃ e ∈ edges.toList, e.2.2 = v := by
    intro v hv0 hvn
    have hmem : v ∈ 0 :: edges.toList.map (fun e => e.2.2) :=
      hperm_nodes.mem_iff.mpr (List.mem_range.mpr hvn)
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact absurd rfl hv0
    · obtain ⟨e, he, hev⟩ := List.mem_map.mp hm
      exact ⟨e, he, hev⟩
  have huniq_edge : ∀ e1 ∈ edges.toList, ∀ e2 ∈ edges.toList, e1.2.2 = e2.2.2 → e1 = e2 := by
    intro e1 he1 e2 he2 hch
    obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp he1
    obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp he2
    have hi_eq : i1 = i2 := by
      have hnd := List.pairwise_iff_getElem.mp hnd_nodes.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hnd i1 i2 (by simpa using hi1) (by simpa using hi2) hlt (by simpa using hch)
      · exact hnd i2 i1 (by simpa using hi2) (by simpa using hi1) hlt (by simpa using hch.symm)
    subst hi_eq; rfl
  let par : ℕ → ℕ := fun v =>
    if h : v ≠ 0 ∧ v < nextId then (Classical.choose (hex_par v h.1 h.2)).2.1 else 0
  have hpar_spec : ∀ v (hv0 : v ≠ 0) (hvn : v < nextId),
      ∃ e ∈ edges.toList, e.2.1 = par v ∧ e.2.2 = v := by
    intro v hv0 hvn
    refine ⟨Classical.choose (hex_par v hv0 hvn),
      (Classical.choose_spec (hex_par v hv0 hvn)).1, ?_,
      (Classical.choose_spec (hex_par v hv0 hvn)).2⟩
    simp [par, hv0, hvn]
  have hpar_eq_of_edge : ∀ e ∈ edges.toList, e.2.2 ≠ 0 ∧ par e.2.2 = e.2.1 := by
    intro e he
    have hne0 : e.2.2 ≠ 0 := fun h0 => hnd_nodes.1 (List.mem_map.mpr ⟨e, he, h0⟩)
    have hlt := (hedge_ok e he).2.1
    obtain ⟨e', he', hp', hv'⟩ := hpar_spec e.2.2 hne0 hlt
    have heq := huniq_edge e' he' e he hv'
    exact ⟨hne0, by rw [← hp', heq]⟩
  let dep' : ℕ → ℕ := fun u => if u < nextId then dep u else 2 ^ p + 1
  have hdep'_adj : ∀ u, ∀ v ∈ (adj.getD u #[]).toList, dep' u < dep' v ∧ dep' v ≤ 2 ^ p := by
    intro u v hv
    obtain ⟨e, he, h1, h2⟩ := hmem_adj_edge u v hv
    have hok := hedge_ok e he
    rw [h1] at hok; rw [h2] at hok
    simp only [dep', hok.1, hok.2.1, ↓reduceIte]
    exact ⟨hok.2.2.1, hok.2.2.2.1⟩
  have hpar_dep : ∀ v, v ≠ 0 → dep' (par v) < dep' v := by
    intro v hv0
    by_cases hvn : v < nextId
    · obtain ⟨e, he, hp, hv⟩ := hpar_spec v hv0 hvn
      have hok := hedge_ok e he
      rw [hp, hv] at hok
      simp only [dep', hok.1, hvn, ↓reduceIte]
      exact hok.2.2.1
    · have hp0 : par v = 0 := by simp [par, hvn]
      rw [hp0]
      simp only [dep', show 0 < nextId by omega, hvn, ↓reduceIte, hdep0]
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      omega
  have hpar_lt : ∀ v, v ≠ 0 → v < nextId → par v < nextId := by
    intro v hv0 hvn
    obtain ⟨e, he, hp, _⟩ := hpar_spec v hv0 hvn
    rw [← hp]; exact (hedge_ok e he).1
  have hadj_nd : ∀ u < nextId, (adj.getD u #[]).toList.Nodup := by
    intro u hu
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      hadj_list u hu]
    have hnd_se : (sortedEdges.toList.map fun e => e.2.2).Nodup :=
      (hse_perm.map _).nodup_iff.mpr hnd_nodes.2
    have hsub : List.Sublist
        (sortedEdges.toList.filterMap fun e => if e.2.1 = u then some e.2.2 else none)
        (sortedEdges.toList.map fun e => e.2.2) := by
      clear hnd_se
      induction sortedEdges.toList with
      | nil => exact List.Sublist.slnil
      | cons e es ih =>
        simp only [List.filterMap_cons, List.map_cons]
        split_ifs
        · exact List.Sublist.cons_cons _ ih
        · exact List.Sublist.cons _ ih
    exact hnd_se.sublist hsub
  have hadj_mem : ∀ u < nextId, ∀ v,
      v ∈ (adj.getD u #[]).toList ↔ v < nextId ∧ v ≠ 0 ∧ par v = u := by
    intro u hu v
    constructor
    · intro hv
      obtain ⟨e, he, h1, h2⟩ := hmem_adj_edge u v hv
      have hok := hedge_ok e he
      have hpe := hpar_eq_of_edge e he
      rw [h2] at hok hpe
      exact ⟨hok.2.1, hpe.1, by rw [hpe.2, h1]⟩
    · rintro ⟨hvlt, hv0, hpv⟩
      obtain ⟨e, he, hp, hv⟩ := hpar_spec v hv0 hvlt
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        hadj_list u hu, List.mem_filterMap]
      refine ⟨e, hse_perm.mem_iff.mpr he, ?_⟩
      simp [hp, hpv, hv]
  have htree_perm : (treeNodes (2 ^ p) adj dep' hdep'_adj 0).Perm (List.range nextId) := by
    rw [List.perm_iff_count]
    intro x
    by_cases hx : x < nextId
    · have hanc := isAnc_zero hpar_dep hpar_lt x hx
      rw [(treeNodes_count_eq_isAnc (2 ^ p) nextId adj dep' par hdep'_adj hpar_dep hpar_lt
        hadj_nd hadj_mem 0 (by omega) x hx).1 hanc,
        List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hx)]
    · have hnot1 : x ∉ treeNodes (2 ^ p) adj dep' hdep'_adj 0 := fun hm =>
        hx (treeNodes_mem_lt (2 ^ p) nextId adj dep' hdep'_adj
          (fun u hu v hv => ((hadj_mem u hu v).mp hv).1) 0 (by omega) x hm)
      have hnot2 : x ∉ List.range nextId := fun hm => hx (List.mem_range.mp hm)
      rw [List.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]
  have htree_len : (treeNodes (2 ^ p) adj dep' hdep'_adj 0).length = nextId := by
    simpa using htree_perm.length_eq
  obtain ⟨hdfs_val, hdfs_cost⟩ :=
    dfsLoop_spec (2 ^ p) leaves adj dep' hdep'_adj nextId [0] nextId #[]
      (by simpa using htree_len) le_rfl
  simp only [List.flatMap_singleton, List.nil_append,
    List.map_singleton, List.sum_singleton] at hdfs_val hdfs_cost
  have hfm_range : ((List.range nextId).filterMap fun u => leaves.getD u none) =
      leaves.toList.filterMap id := by
    have hstep : ∀ k (hk : k ≤ nextId),
        ((List.range k).filterMap fun u => leaves.getD u none) =
        (leaves.toList.take k).filterMap id := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k' ihk =>
        intro hk
        rw [List.range_succ, List.filterMap_append, ihk (by omega),
          List.take_succ_eq_append_getElem (by rw [Array.length_toList, hlvs_sz]; exact hk),
          List.filterMap_append, Array.getElem_toList]
        congr 1
        simp only [List.filterMap_cons, List.filterMap_nil, id]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa [List.take_of_length_le, hlvs_sz] using hstep nextId le_rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold dfsTrie
    rw [hdfs_val, ← hfm_range]
    exact htree_perm.filterMap _
  · unfold dfsTrie
    have hed := treeEdges_add_one (2 ^ p) adj dep' hdep'_adj 0
    omega
  · intro hnc
    unfold dfsTrie
    rw [hdfs_val]
    refine treeNodes_leaves_pairwise p s leaves adj keyOf dep' rep hkey_lt hdep'_adj ?_ ?_ ?_ 0
    · intro u b hub
      by_cases hu : u < nextId
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at hub
        simpa [dep', hu] using hleaf_dep u hu b hub
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega),
          Option.getD_none] at hub
        cases hub
    · intro u v hv j hj
      obtain ⟨e, he, h1, h2⟩ := hmem_adj_edge u v hv
      have hok := hedge_ok e he
      rw [h1] at hok
      simp only [dep', hok.1, ↓reduceIte] at hj
      rw [← h1] at hj ⊢
      rw [← h2]
      exact hedge_pref hnc e he j hj
    · intro u
      by_cases hu : u < nextId
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
          hadj_list u hu]
        have hpw_f : (sortedEdges.toList.filterMap fun e =>
              if e.2.1 = u then some e else none).Pairwise (fun e1 e2 => e1.1 ≤ e2.1) := by
          have hgen : ∀ (L : List (ℕ × ℕ × ℕ)), L.Pairwise (fun e1 e2 => e1.1 ≤ e2.1) →
              (L.filterMap fun e => if e.2.1 = u then some e else none).Pairwise
                (fun e1 e2 => e1.1 ≤ e2.1) := by
            intro L
            induction L with
            | nil => intro _; exact List.Pairwise.nil
            | cons e es ih =>
              intro hpwL
              rw [List.pairwise_cons] at hpwL
              simp only [List.filterMap_cons]
              split_ifs
              · rw [List.pairwise_cons]
                refine ⟨fun e' he' => ?_, ih hpwL.2⟩
                obtain ⟨e0, he0, hif⟩ := List.mem_filterMap.mp he'
                split_ifs at hif with h0
                · simp only [Option.some.injEq] at hif
                  subst hif; exact hpwL.1 e0 he0
              · exact ih hpwL.2
          exact hgen sortedEdges.toList hse_pw
        have hmap_eq : (sortedEdges.toList.filterMap fun e =>
              if e.2.1 = u then some e.2.2 else none) =
            (sortedEdges.toList.filterMap fun e =>
              if e.2.1 = u then some e else none).map (fun e => e.2.2) := by
          clear hpw_f
          induction sortedEdges.toList with
          | nil => rfl
          | cons e es ih =>
            simp only [List.filterMap_cons]
            split_ifs <;> simp [ih]
        rw [hmap_eq, List.pairwise_map]
        have hnd_u : ((sortedEdges.toList.filterMap fun e =>
              if e.2.1 = u then some e else none).map (fun e => e.2.2)).Nodup := by
          rw [← hmap_eq]
          have := hadj_nd u hu
          rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
            hadj_list u hu] at this
        have hpw_ne : (sortedEdges.toList.filterMap fun e =>
              if e.2.1 = u then some e else none).Pairwise (fun e1 e2 => e1.2.2 ≠ e2.2.2) := by
          rw [List.Nodup, List.pairwise_map] at hnd_u
          exact hnd_u
        have hpw_both := hpw_f.and hpw_ne
        refine List.Pairwise.imp_of_mem (fun {e1 e2} he1 he2 hboth => ?_) hpw_both
        obtain ⟨e1', he1', hif1⟩ := List.mem_filterMap.mp he1
        obtain ⟨e2', he2', hif2⟩ := List.mem_filterMap.mp he2
        split_ifs at hif1 with hu1
        split_ifs at hif2 with hu2
        simp only [Option.some.injEq] at hif1 hif2
        subst e1'; subst e2'
        have hm1 := hse_perm.subset he1'
        have hm2 := hse_perm.subset he2'
        have hok1 := hedge_ok e1 hm1
        have hok2 := hedge_ok e2 hm2
        have hne_c := hedge_distinct hnc e1 hm1 e2 hm2 (by omega) hboth.2
        have hc1 : chunkAt (2 ^ p) s (dep u) (rep e1.2.2) < 2 ^ s := chunkAt_lt ..
        have hc2 : chunkAt (2 ^ p) s (dep u) (rep e2.2.2) < 2 ^ s := chunkAt_lt ..
        rw [hu1] at hok1 hne_c; rw [hu2] at hok2 hne_c
        simp only [dep', hu, ↓reduceIte]
        have hle_k : u * 2 ^ s + chunkAt (2 ^ p) s (dep u) (rep e1.2.2) ≤
            u * 2 ^ s + chunkAt (2 ^ p) s (dep u) (rep e2.2.2) := by
          rw [← hok1.2.2.2.2, ← hok2.2.2.2.2]; exact hboth.1
        omega
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
        exact List.Pairwise.nil

/-! ## Deterministic `O(g)` Order Verifier -/

private def verifyBidsLoop (g : ℕ) (keyOf : ℕ → ℕ) (bids : Array ℕ) (i : ℕ) : CostM Bool :=
  if h : i < bids.size then
    let b := bids[i]'h
    if b < g then
      if hprev : i = 0 then
        (verifyBidsLoop g keyOf bids (i + 1)).bind fun ok => CostM.charge 3 ok
      else
        let prev := bids[i - 1]'(by omega)
        if keyOf prev < keyOf b then
          (verifyBidsLoop g keyOf bids (i + 1)).bind fun ok => CostM.charge 4 ok
        else
          CostM.charge 3 false
    else
      CostM.charge 2 false
  else
    CostM.charge 1 true
termination_by bids.size - i

/-- Deterministic `O(g)` certificate verifier: returns `true` iff `bids.size = g`, every entry is
`< g`, and `keyOf` is strictly increasing along `bids`. -/
def verifySortedBids (g : ℕ) (keyOf : ℕ → ℕ) (bids : Array ℕ) : CostM Bool :=
  if bids.size = g then
    (verifyBidsLoop g keyOf bids 0).bind fun ok => CostM.charge 2 ok
  else
    CostM.charge 2 false

private theorem verifyBidsLoop_spec (g : ℕ) (keyOf : ℕ → ℕ) (bids : Array ℕ) :
    ∀ i, i ≤ bids.size →
      let res := verifyBidsLoop g keyOf bids i
      (res.val = true ↔
        (∀ j (hj : j < bids.size), i ≤ j → bids[j]'hj < g) ∧
        (∀ j (hj : j < bids.size), i ≤ j → 0 < j →
          keyOf (bids[j - 1]'(by omega)) < keyOf (bids[j]'hj))) ∧
      res.cost ≤ 4 * (bids.size - i) + 1 := by
  intro i
  induction hrem : bids.size - i generalizing i with
  | zero =>
    intro hi
    have hieq : i = bids.size := by omega
    subst hieq
    unfold verifyBidsLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨⟨fun _ => ⟨fun _ hj hge => by omega, fun _ hj hge _ => by omega⟩, fun _ => trivial⟩,
      by omega⟩
  | succ rem ih =>
    intro hi
    have hi_lt : i < bids.size := by omega
    by_cases hbg : bids[i]'hi_lt < g
    · by_cases hi0 : i = 0
      · have hstep : verifyBidsLoop g keyOf bids i =
            (verifyBidsLoop g keyOf bids (i + 1)).bind fun ok => CostM.charge 3 ok := by
          conv_lhs => unfold verifyBidsLoop
          simp only [hi_lt, ↓reduceDIte, hbg, ↓reduceIte]
          simp only [hi0, ↓reduceDIte]
        dsimp only; rw [hstep]
        simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
        obtain ⟨hiff, hcost⟩ := ih (i + 1) (by omega) (by omega)
        refine ⟨?_, by omega⟩
        rw [hiff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun j hj _ => ?_, fun j hj _ hjp => h2 j hj (by omega) hjp⟩
          by_cases hj0 : j = 0
          · subst hj0; simpa [hi0] using hbg
          · exact h1 j hj (by omega)
        · rintro ⟨h1, h2⟩
          exact ⟨fun j hj hge => h1 j hj (by omega), fun j hj hge hjp => h2 j hj (by omega) hjp⟩
      · by_cases hlt : keyOf (bids[i - 1]'(by omega)) < keyOf (bids[i]'hi_lt)
        · have hstep : verifyBidsLoop g keyOf bids i =
              (verifyBidsLoop g keyOf bids (i + 1)).bind fun ok => CostM.charge 4 ok := by
            conv_lhs => unfold verifyBidsLoop
            simp only [hi_lt, hbg, hi0, hlt, ↓reduceDIte, ↓reduceIte]
          dsimp only; rw [hstep]
          simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
          obtain ⟨hiff, hcost⟩ := ih (i + 1) (by omega) (by omega)
          refine ⟨?_, by omega⟩
          rw [hiff]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun j hj hge => ?_, fun j hj hge hjp => ?_⟩
            · rcases eq_or_lt_of_le hge with rfl | hgt
              · exact hbg
              · exact h1 j hj (by omega)
            · rcases eq_or_lt_of_le hge with rfl | hgt
              · exact hlt
              · exact h2 j hj (by omega) hjp
          · rintro ⟨h1, h2⟩
            exact ⟨fun j hj hge => h1 j hj (by omega),
              fun j hj hge hjp => h2 j hj (by omega) hjp⟩
        · have hstep : verifyBidsLoop g keyOf bids i = CostM.charge 3 false := by
            conv_lhs => unfold verifyBidsLoop
            simp only [hi_lt, hbg, hi0, hlt, ↓reduceDIte, ↓reduceIte]
          dsimp only; rw [hstep]
          simp only [CostM.val_charge, CostM.cost_charge, Bool.false_eq_true, false_iff]
          refine ⟨?_, by omega⟩
          rintro ⟨_, h2⟩
          exact absurd (h2 i hi_lt le_rfl (by omega)) hlt
    · have hstep : verifyBidsLoop g keyOf bids i = CostM.charge 2 false := by
        conv_lhs => unfold verifyBidsLoop
        simp only [hi_lt, hbg, ↓reduceDIte, ↓reduceIte]
      dsimp only; rw [hstep]
      simp only [CostM.val_charge, CostM.cost_charge, Bool.false_eq_true, false_iff]
      refine ⟨?_, by omega⟩
      rintro ⟨h1, _⟩
      exact absurd (h1 i hi_lt le_rfl) hbg

private theorem pairwise_lt_of_adj_lt (keyOf : ℕ → ℕ) (bids : Array ℕ)
    (hadj : ∀ j (hj : j < bids.size), 0 < j → keyOf (bids[j - 1]'(by omega)) < keyOf (bids[j]'hj)) :
    bids.toList.Pairwise (fun a b => keyOf a < keyOf b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [Array.getElem_toList]
  have hstep : ∀ d, ∀ (hd : i + d < bids.size), d > 0 →
      keyOf (bids[i]'(by omega)) < keyOf (bids[i + d]'hd) := by
    intro d
    induction d with
    | zero => intro _ h; omega
    | succ d ih =>
      intro hd _
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have h := hadj (i + 1) hd (by omega)
        simpa using h
      · have h2 := hadj (i + (d + 1)) hd (by omega)
        have hidx1 : i + (d + 1) - 1 = i + d := by omega
        have h3 : keyOf (bids[i + d]'(by omega)) < keyOf (bids[i + (d + 1)]'hd) := by
          simpa only [hidx1] using h2
        exact lt_trans (ih (by omega) hdpos) h3
  have hji : i + (j - i) < bids.size := by simp only [Array.length_toList] at hj; omega
  have h := hstep (j - i) hji (by omega)
  have heq : i + (j - i) = j := by omega
  simpa [heq] using h

/-- If `L` has length `g`, all elements `< g`, and strictly increasing `keyOf`, then `L` is a
permutation of `List.range g`. -/
theorem perm_range_of_strictly_increasing (g : ℕ) (keyOf : ℕ → ℕ) (L : List ℕ)
    (hlen : L.length = g) (hlt : ∀ b ∈ L, b < g)
    (hpw : L.Pairwise (fun a b => keyOf a < keyOf b)) :
    L.Perm (List.range g) := by
  have hnd : L.Nodup := hpw.imp (fun {a b} h hab => by subst hab; exact lt_irrefl _ h)
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
  intro x
  have hsub : L.toFinset ⊆ (List.range g).toFinset := by
    intro y hy
    rw [List.mem_toFinset] at hy ⊢
    exact List.mem_range.mpr (hlt y hy)
  have hcard : (List.range g).toFinset.card ≤ L.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range,
      List.length_range, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← List.mem_toFinset, heq, List.mem_toFinset]

/-- Exact deterministic specification of `verifySortedBids`. -/
theorem verifySortedBids_spec (g : ℕ) (keyOf : ℕ → ℕ) (bids : Array ℕ) :
    let res := verifySortedBids g keyOf bids
    (res.val = true ↔
      bids.size = g ∧ (∀ b ∈ bids.toList, b < g) ∧
      bids.toList.Pairwise (fun a b => keyOf a < keyOf b)) ∧
    res.cost ≤ 4 * g + 3 := by
  unfold verifySortedBids
  by_cases hsz : bids.size = g
  · simp only [hsz, ↓reduceIte, CostM.val_bind, CostM.cost_bind,
      CostM.val_charge, CostM.cost_charge]
    obtain ⟨hiff, hcost⟩ := verifyBidsLoop_spec g keyOf bids 0 (Nat.zero_le _)
    refine ⟨?_, by omega⟩
    rw [hiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨trivial, fun b hb => ?_, pairwise_lt_of_adj_lt keyOf bids (fun j hj hp => h2 j hj
        (Nat.zero_le _) hp)⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      rw [Array.getElem_toList]
      exact h1 j (by simpa using hj) (Nat.zero_le _)
    · rintro ⟨_, hlt, hpw⟩
      refine ⟨fun j hj _ => hlt (bids[j]'hj)
          (by rw [← Array.getElem_toList]; exact List.getElem_mem _),
        fun j hj _ hp => ?_⟩
      have h := List.pairwise_iff_getElem.mp hpw (j - 1) j
        (by simpa using (by omega : j - 1 < bids.size)) (by simpa using hj) (by omega)
      simpa [Array.getElem_toList] using h
  · simp only [hsz, ↓reduceIte, CostM.val_charge, CostM.cost_charge, Bool.false_eq_true, false_iff]
    exact ⟨fun h => h.1, by omega⟩

end Papers.arxiv_2508_05124
