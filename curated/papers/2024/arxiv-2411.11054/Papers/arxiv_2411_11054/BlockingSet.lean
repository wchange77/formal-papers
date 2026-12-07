module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merav Parter, Elad Tzalik, "Connectivity
   Certificate against Bounded-Degree Faults: Simpler, Better and Supporting Vertex Faults",
   arXiv:2411.11054, https://arxiv.org/abs/2411.11054. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2411_11054.Defs
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Common

/-!
# Blocking Set Properties and Correctness of the Greedy MFD Algorithm

Formalizes the structural results of Section 2 of Parter and Tzalik (`arXiv:2411.11054`):

## Main results

* `ConnectivityBlockingSet.blocks_cycle`: Observation (`main.tex:334-336`) — every cycle `C` in `G`
  contains some block edge `e_i` whose fault set `F_i` intersects `C`.
* `ConnectivityBlockingSet.induce` and `ConnectivityBlockingSet.IsMFD.induce`: Lemma
  (`lem:hereditary`, `main.tex:357-360`) — `f`-MFD blocking sets are hereditary under induced
  subgraphs `G[S]`.
* `ftGreedyMFDCertificate_has_mfdBlockingSet`: Observation (`main.tex:371-373`) — the output `H` of
  Algorithm 1 admits an `f`-MFD blocking set with the edge ordering induced from `G`.
* `isMFDCertificate_ftGreedyMFDCertificate`: Proposition (`main.tex:410-412`) — the output `H` of
  Algorithm 1 is an `f`-MFD connectivity certificate of `G`.
-/

public section

namespace Papers.arxiv_2411_11054

universe u

variable {V : Type u}

/-! ### Helper lemmas for walks and cycles -/

private theorem walk_split_at_edge {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ (u v : V) (_ : G.Adj u v) (p₁ : G.Walk a u) (p₂ : G.Walk v b),
      e = s(u, v) ∧
      p.edges = p₁.edges ++ e :: p₂.edges ∧
      (∀ x ∈ p₁.support, x ∈ p.support) ∧
      (∀ x ∈ p₂.support, x ∈ p.support) := by
  induction p with
  | nil => simp at he
  | @cons x y z hxy rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he_rest
    · refine ⟨x, y, hxy, .nil, rest, rfl, by simp, ?_, ?_⟩
      · intro w hw
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        subst hw
        simp
      · intro w hw
        exact List.mem_cons_of_mem x hw
    · obtain ⟨u, v, huv, p₁, p₂, heq, hedges, hsupp₁, hsupp₂⟩ := ih he_rest
      refine ⟨u, v, huv, .cons hxy p₁, p₂, heq, ?_, ?_, ?_⟩
      · simp [hedges]
      · intro w hw
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · exact Or.inl rfl
        · exact Or.inr (hsupp₁ w hw)
      · intro w hw
        exact List.mem_cons_of_mem x (hsupp₂ w hw)

private theorem reachable_deleteFault_of_walk {G H : SimpleGraph V} {F : MixedFault V}
    {a b : V} (q : G.Walk a b)
    (hverts : ∀ x ∈ q.support, x ∉ F.verts)
    (hedges : ∀ e ∈ q.edges, e ∈ H.edgeSet ∧ e ∉ F.edges) :
    (deleteFault H F).Reachable ⟨a, hverts a q.start_mem_support⟩
      ⟨b, hverts b q.end_mem_support⟩ := by
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hx : x ∉ F.verts := hverts x (by simp)
    have hy : y ∉ F.verts := hverts y (by simp)
    have hstep := hedges s(x, y) (by simp)
    have hadj : (deleteFault H F).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [deleteFault_adj]
      exact ⟨by simpa only [SimpleGraph.mem_edgeSet] using hstep.1, hstep.2⟩
    have hrest := ih
      (fun w hw ↦ hverts w (List.mem_cons_of_mem x hw))
      (fun e he ↦ hedges e (List.mem_cons_of_mem _ he))
    exact hadj.reachable.trans hrest

/-! ### Observation 2.3: Connectivity blocking sets block all cycles -/

/-- Observation (`main.tex:334-336`): for every cycle `C` in `G`, there exists a block `(e_i, F_i)`
in `B` such that `e_i ∈ C` and `F_i` intersects `C` (either at a vertex of `C` or at an edge of
`C`). -/
theorem ConnectivityBlockingSet.blocks_cycle {G : SimpleGraph V}
    (B : ConnectivityBlockingSet G) {w : V} (p : G.Walk w w) (hp : p.IsCycle) :
    ∃ i : Fin B.edges.length,
      B.edges[i] ∈ p.edges ∧
      ((∃ x ∈ p.support, x ∈ (B.fault i).verts) ∨
        (∃ e ∈ p.edges, e ∈ (B.fault i).edges)) := by
  classical
  let S : Finset (Fin B.edges.length) := Finset.univ.filter (fun i ↦ B.edges[i] ∈ p.edges)
  have hS_ne : S.Nonempty := by
    have hne : p.edges ≠ [] := by
      intro hnil
      have hlen : p.length = 0 := by
        simpa [SimpleGraph.Walk.length_edges] using congrArg List.length hnil
      have h3 := hp.three_le_length
      omega
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges hne
    have heG : e ∈ G.edgeSet := p.edges_subset_edgeSet he
    have heB : e ∈ B.edges := (B.edges_eq e).mpr heG
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp heB
    exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget.symm ▸ he⟩⟩
  let i : Fin B.edges.length := S.max' hS_ne
  have hi_mem : B.edges[i] ∈ p.edges := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  refine ⟨i, hi_mem, ?_⟩
  by_contra hdisj
  push Not at hdisj
  obtain ⟨hV, hE⟩ := hdisj
  obtain ⟨u, v, _, p₁, p₂, heq, hedges, hsupp₁, hsupp₂⟩ := walk_split_at_edge p hi_mem
  have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
  rw [hedges] at hnodup
  let q : G.Walk v u := p₂.append p₁
  have hq_verts : ∀ x ∈ q.support, x ∉ (B.fault i).verts := by
    intro x hx
    have hmem : x ∈ p₂.support ∨ x ∈ p₁.support := by
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with hx₂ | hx₁
      · exact Or.inl hx₂
      · exact Or.inr (List.mem_of_mem_tail hx₁)
    rcases hmem with hx₂ | hx₁
    · exact hV x (hsupp₂ x hx₂)
    · exact hV x (hsupp₁ x hx₁)
  have hq_edges : ∀ e ∈ q.edges,
      e ∈ (prefixGraph B.edges i.1).edgeSet ∧ e ∉ (B.fault i).edges := by
    intro e he
    have he_parts : e ∈ p₂.edges ∨ e ∈ p₁.edges := by
      simpa [q, SimpleGraph.Walk.edges_append] using he
    have he_p : e ∈ p.edges := by
      rw [hedges, List.mem_append, List.mem_cons]
      rcases he_parts with he₂ | he₁
      · exact Or.inr (Or.inr he₂)
      · exact Or.inl he₁
    have he_ne : e ≠ B.edges[i] := by
      intro hEq
      subst hEq
      rw [List.nodup_append] at hnodup
      rcases he_parts with he₂ | he₁
      · exact (List.nodup_cons.mp hnodup.2.1).1 he₂
      · exact hnodup.2.2 B.edges[i] he₁ B.edges[i] List.mem_cons_self rfl
    have heB : e ∈ B.edges := (B.edges_eq e).mpr (p.edges_subset_edgeSet he_p)
    obtain ⟨jidx, hjlen, hj⟩ := List.mem_iff_getElem.mp heB
    let j : Fin B.edges.length := ⟨jidx, hjlen⟩
    have hj_le : j ≤ i :=
      S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm ▸ he_p⟩)
    have hj_ne : j ≠ i := by
      intro hji
      have hval : B.edges[i] = e :=
        (congrArg (fun k : Fin B.edges.length ↦ B.edges[k]) hji.symm).trans hj
      exact he_ne hval.symm
    have hj_lt : j.1 < i.1 := lt_of_le_of_ne hj_le (Fin.val_ne_of_ne hj_ne)
    have he_take : e ∈ B.edges.take i.1 := by
      rw [List.mem_iff_getElem]
      refine ⟨j.1, by simp [hj_lt], ?_⟩
      simpa using hj
    refine ⟨?_, hE e he_p⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := by
        simpa only [SimpleGraph.mem_edgeSet] using p.edges_subset_edgeSet he_p
      simpa only [SimpleGraph.mem_edgeSet, prefixGraph_adj] using ⟨he_take, hxy.ne⟩
  have hreach := reachable_deleteFault_of_walk q hq_verts hq_edges
  have hu : u ∉ (B.fault i).verts := hq_verts u q.end_mem_support
  have hv : v ∉ (B.fault i).verts := hq_verts v q.start_mem_support
  exact B.disconnected i u v heq hu hv hreach.symm

/-! ### Lemma 2.5: MFD blocking sets are hereditary (`lem:hereditary`) -/

private noncomputable def restrictEdge (S : Set V) (e : Sym2 V) : Option (Sym2 S) := by
  classical
  exact if h : ∃ e' : Sym2 S, e'.map Subtype.val = e then some h.choose else none

private theorem restrictEdge_eq_some_iff (S : Set V) {e : Sym2 V} {e' : Sym2 S} :
    restrictEdge S e = some e' ↔ e'.map Subtype.val = e := by
  classical
  simp only [restrictEdge]
  split_ifs with h
  · constructor
    · intro hEq
      have heq' : h.choose = e' := Option.some.inj hEq
      exact heq' ▸ h.choose_spec
    · intro hmap
      congr 1
      exact Sym2.map.injective Subtype.val_injective (h.choose_spec.trans hmap.symm)
  · constructor
    · intro hEq; cases hEq
    · intro hmap; exact False.elim (h ⟨e', hmap⟩)

private theorem filterMap_take_index {α β : Type*} (f : α → Option β) (l : List α)
    (hl : l.Nodup) {k : ℕ} (hk : k < (l.filterMap f).length) :
    ∃ (i : Fin l.length),
      f l[i] = some (l.filterMap f)[k] ∧
      ∀ b ∈ (l.filterMap f).take k, ∃ a ∈ l.take i.1, f a = some b := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons_none hfa] at hk ⊢
      obtain ⟨i, hi_eq, hi_take⟩ := ih (List.nodup_cons.mp hl).2 hk
      refine ⟨i.succ, hi_eq, fun b hb ↦ ?_⟩
      obtain ⟨x, hx, hfx⟩ := hi_take b hb
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
    | some b₀ =>
      simp only [List.filterMap_cons_some hfa] at hk ⊢
      cases k with
      | zero =>
        refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, ?_⟩
        · simpa using hfa
        · simp
      | succ k' =>
        have hk' : k' < (rest.filterMap f).length := by simpa using hk
        obtain ⟨i, hi_eq, hi_take⟩ := ih (List.nodup_cons.mp hl).2 hk'
        refine ⟨i.succ, hi_eq, fun b hb ↦ ?_⟩
        simp only [List.take_succ_cons, List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact ⟨a, List.mem_cons_self, hfa⟩
        · obtain ⟨x, hx, hfx⟩ := hi_take b hb'
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private theorem filterMap_nodup_of_inj {α β : Type*} (f : α → Option β) (l : List α)
    (hl : l.Nodup) (hf : ∀ {a₁ a₂ b}, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    cases hfa : f a with
    | none => simpa [List.filterMap_cons_none hfa] using ih hrest
    | some b =>
      rw [List.filterMap_cons_some hfa, List.nodup_cons]
      refine ⟨?_, ih hrest⟩
      intro hb
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
      exact ha ((hf hfa hfa') ▸ ha')

private theorem list_filter_eq_filterMap {α : Type*} (p : α → Bool) (l : List α) :
    l.filter p = l.filterMap (fun a ↦ if p a then some a else none) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases hpa : p a with
    | false => simp [hpa, ih]
    | true => simp [hpa, ih]

/-- Lemma (`lem:hereditary`, `main.tex:357-360`): given a connectivity blocking set `B` for `G`
and a vertex subset `S ⊆ V`, the induced subgraph `G[S]` inherits a connectivity blocking set
`B.induce S` with the edge order induced from `G` and restricted fault sets
`(F_i^V ∩ S) ∪ (F_i^E ∩ (S choose 2))`. -/
@[nolint defsWithUnderscore]
noncomputable def ConnectivityBlockingSet.induce {G : SimpleGraph V}
    (B : ConnectivityBlockingSet G) (S : Set V) :
    ConnectivityBlockingSet (G.induce S) := by
  classical
  have hinj : ∀ {a₁ a₂ : Sym2 V} {b : Sym2 S},
      restrictEdge S a₁ = some b → restrictEdge S a₂ = some b → a₁ = a₂ := by
    intro a₁ a₂ b h₁ h₂
    rw [restrictEdge_eq_some_iff] at h₁ h₂
    exact h₁.symm.trans h₂
  let edgesS : List (Sym2 S) := B.edges.filterMap (restrictEdge S)
  have hedgesS_nodup : edgesS.Nodup :=
    filterMap_nodup_of_inj (restrictEdge S) B.edges B.edges_nodup hinj
  have hedgesS_eq : ∀ e' : Sym2 S, e' ∈ edgesS ↔ e' ∈ (G.induce S).edgeSet := by
    intro e'
    induction e' using Sym2.ind with
    | _ x y =>
      constructor
      · intro he'
        obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp he'
        rw [restrictEdge_eq_some_iff] at hfa
        have haG : a ∈ G.edgeSet := (B.edges_eq a).mp ha
        have hmap : Sym2.map Subtype.val s(x, y) = s(x.1, y.1) := rfl
        rw [← hfa, hmap] at haG
        simpa only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using haG
      · intro he'
        have hxy : G.Adj x.1 y.1 := by
          simpa only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using he'
        have hmem : s(x.1, y.1) ∈ B.edges := (B.edges_eq _).mpr hxy
        exact List.mem_filterMap.mpr ⟨s(x.1, y.1), hmem,
          (restrictEdge_eq_some_iff S).mpr rfl⟩
  let origData : ∀ k : Fin edgesS.length,
      { i : Fin B.edges.length //
          restrictEdge S B.edges[i] = some edgesS[k] ∧
          ∀ b ∈ edgesS.take k.1, ∃ a ∈ B.edges.take i.1, restrictEdge S a = some b } :=
    fun k ↦
      let h := filterMap_take_index (restrictEdge S) B.edges B.edges_nodup k.2
      ⟨h.choose, h.choose_spec⟩
  refine
    { edges := edgesS
      edges_nodup := hedgesS_nodup
      edges_eq := hedgesS_eq
      fault := fun k ↦ (B.fault (origData k).1).restrict S
      not_damages := ?_
      disconnected := ?_ }
  · intro k
    let i := (origData k).1
    have hmap : edgesS[k].map Subtype.val = B.edges[i] :=
      (restrictEdge_eq_some_iff S).mp (origData k).2.1
    have hnot := not_damagesEdge_iff.mp (B.not_damages i)
    rw [not_damagesEdge_iff]
    refine ⟨(hedgesS_eq _).mp (List.getElem_mem k.2), ?_, ?_⟩
    · rw [MixedFault.mem_restrict_edges, hmap]
      exact hnot.2.1
    · intro x hx
      rw [MixedFault.mem_restrict_verts]
      have hx' : (x : V) ∈ B.edges[i] := by
        rw [← hmap]
        exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩
      exact hnot.2.2 x.1 hx'
  · intro k u v heq hu hv hreach
    let i := (origData k).1
    have hmap : edgesS[k].map Subtype.val = B.edges[i] :=
      (restrictEdge_eq_some_iff S).mp (origData k).2.1
    have heqG : B.edges[i] = s(u.1, v.1) := by
      rw [← hmap, heq]
      rfl
    have htake := (origData k).2.2
    let hhom : deleteFault (prefixGraph edgesS k.1) ((B.fault i).restrict S) →g
        deleteFault (prefixGraph B.edges i.1) (B.fault i) :=
      { toFun := fun x ↦ ⟨x.1.1, (MixedFault.mem_restrict_verts _ _ _).not.mp x.2⟩
        map_rel' := by
          intro x y hxy
          rw [deleteFault_adj] at hxy ⊢
          refine ⟨?_, (MixedFault.mem_restrict_edges _ _ _).not.mp hxy.2⟩
          rw [prefixGraph_adj] at hxy ⊢
          obtain ⟨a, ha_take, hfa⟩ := htake s(x.1, y.1) hxy.1.1
          rw [restrictEdge_eq_some_iff] at hfa
          have ha_eq : a = s(x.1.1, y.1.1) := hfa.symm
          exact ⟨ha_eq ▸ ha_take, fun hval ↦ hxy.1.2 (Subtype.ext hval)⟩ }
    have hu' : u.1 ∉ (B.fault i).verts := (MixedFault.mem_restrict_verts _ _ _).not.mp hu
    have hv' : v.1 ∉ (B.fault i).verts := (MixedFault.mem_restrict_verts _ _ _).not.mp hv
    exact B.disconnected i u.1 v.1 heqG hu' hv' (hreach.map hhom)

/-- Lemma (`lem:hereditary`, `main.tex:357-360`): the induced blocking set `B.induce S` of an
`f`-MFD blocking set `B` is again an `f`-MFD blocking set for `G[S]`. -/
theorem ConnectivityBlockingSet.IsMFD.induce {G : SimpleGraph V} {B : ConnectivityBlockingSet G}
    {f : ℕ} (hB : B.IsMFD f) (S : Set V) :
    (B.induce S).IsMFD f := by
  classical
  rw [ConnectivityBlockingSet.isMFD_iff] at hB ⊢
  intro k
  dsimp only [ConnectivityBlockingSet.induce]
  exact (hB _).induce S

/-! ### Fold invariants for Algorithm 1 (`alg:mfd-greedy-certificate`) -/

private noncomputable def greedyPrefix (G : SimpleGraph V) (f : ℕ)
    (edges : List (Sym2 V)) (i : ℕ) : SimpleGraph V :=
  ftGreedyMFDCertificate G f (edges.take i)

private theorem greedyPrefix_zero (G : SimpleGraph V) (f : ℕ) (edges : List (Sym2 V)) :
    greedyPrefix G f edges 0 = ⊥ := by
  simp [greedyPrefix]

private theorem greedyPrefix_length (G : SimpleGraph V) (f : ℕ) (edges : List (Sym2 V)) :
    greedyPrefix G f edges edges.length = ftGreedyMFDCertificate G f edges := by
  simp [greedyPrefix]

private theorem greedyPrefix_succ (G : SimpleGraph V) (f : ℕ) (edges : List (Sym2 V))
    {i : ℕ} (hi : i < edges.length) :
    greedyPrefix G f edges (i + 1) = greedyStep G (greedyPrefix G f edges i) f edges[i] := by
  simp only [greedyPrefix, List.take_succ_eq_append_getElem hi,
    ftGreedyMFDCertificate_append_singleton]

private theorem greedyPrefix_mono (G : SimpleGraph V) (f : ℕ) (edges : List (Sym2 V))
    {i j : ℕ} (hij : i ≤ j) :
    greedyPrefix G f edges i ≤ greedyPrefix G f edges j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp hij
    subst hi
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      by_cases hk : k < edges.length
      · rw [greedyPrefix_succ G f edges hk]
        exact (ih hik).trans (le_greedyStep _ _ _ _)
      · have htake : edges.take (k + 1) = edges.take k := by
          rw [List.take_of_length_le (Nat.le_of_not_lt hk),
            List.take_of_length_le (Nat.le_succ_of_le (Nat.le_of_not_lt hk))]
        simpa [greedyPrefix, htake] using ih hik

private theorem greedyPrefix_le_cert (G : SimpleGraph V) (f : ℕ) (edges : List (Sym2 V)) (i : ℕ) :
    greedyPrefix G f edges i ≤ ftGreedyMFDCertificate G f edges := by
  rw [← greedyPrefix_length G f edges]
  by_cases hi : i ≤ edges.length
  · exact greedyPrefix_mono G f edges hi
  · have htake : edges.take i = edges.take edges.length := by
      rw [List.take_of_length_le (Nat.le_of_not_le hi), List.take_length]
    simp [greedyPrefix, htake]

private theorem edgeSet_greedyStep_subset (G H : SimpleGraph V) (f : ℕ) (e : Sym2 V) :
    (greedyStep G H f e).edgeSet ⊆ H.edgeSet ∪ {e} := by
  intro e' he'
  by_cases hcond : GreedyAddCondition G H f e
  · rw [greedyStep_of_cond hcond] at he'
    simp only [SimpleGraph.edgeSet_sup, Set.mem_union] at he'
    rcases he' with hH | hfrom
    · exact Or.inl hH
    · rw [SimpleGraph.edgeSet_fromEdgeSet] at hfrom
      exact Or.inr hfrom.1
  · rw [greedyStep_of_not_cond hcond] at he'
    exact Or.inl he'

private theorem edgeSet_greedyPrefix_subset (G : SimpleGraph V) (f : ℕ)
    (edges : List (Sym2 V)) (i : ℕ) :
    (greedyPrefix G f edges i).edgeSet ⊆ {e : Sym2 V | e ∈ edges.take i} := by
  induction i with
  | zero =>
    simp [greedyPrefix_zero]
  | succ k ih =>
    by_cases hk : k < edges.length
    · rw [greedyPrefix_succ G f edges hk]
      intro e he
      rcases edgeSet_greedyStep_subset G (greedyPrefix G f edges k) f edges[k] he with hprev | heq
      · have hmem : e ∈ edges.take k := ih hprev
        exact List.take_subset_take_left edges (Nat.le_succ k) hmem
      · rw [Set.mem_singleton_iff.mp heq, List.take_succ_eq_append_getElem hk]
        exact List.mem_append_right _ List.mem_cons_self
    · have htake : edges.take (k + 1) = edges.take k := by
        rw [List.take_of_length_le (Nat.le_of_not_lt hk),
          List.take_of_length_le (Nat.le_succ_of_le (Nat.le_of_not_lt hk))]
      simpa [greedyPrefix, htake] using ih

private theorem mem_edgeSet_cert_iff_greedyAddCondition {G : SimpleGraph V} {f : ℕ}
    {edges : List (Sym2 V)} (hnodup : edges.Nodup) (hsub : ∀ e ∈ edges, e ∈ G.edgeSet)
    (i : Fin edges.length) :
    edges[i] ∈ (ftGreedyMFDCertificate G f edges).edgeSet ↔
      GreedyAddCondition G (greedyPrefix G f edges i.1) f edges[i] := by
  constructor
  · intro hmem
    by_contra hnot
    have hnot_in_step : ∀ j : ℕ, i.1 ≤ j → j ≤ edges.length →
        edges[i] ∉ (greedyPrefix G f edges j).edgeSet := by
      intro j hij hjlen
      induction j with
      | zero =>
        simp [greedyPrefix_zero]
      | succ k ih =>
        have hk : k < edges.length := Nat.lt_of_succ_le hjlen
        rcases Nat.eq_or_lt_of_le hij with hEq | hlt
        · intro hmem'
          have hmem_take : edges[i] ∈ edges.take i.1 := by
            have hsub' := edgeSet_greedyPrefix_subset G f edges (k + 1) hmem'
            simpa [hEq] using hsub'
          obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hmem_take
          rw [List.length_take] at hm
          have hm_lt : m < i.1 := (Nat.lt_min.mp hm).1
          have hget : edges[m]'(lt_trans hm_lt i.2) = edges[i.1] := by
            simpa using hm_eq
          exact (Nat.ne_of_lt hm_lt) ((List.Nodup.getElem_inj_iff hnodup).mp hget)
        · have hik : i.1 ≤ k := Nat.lt_succ_iff.mp hlt
          rw [greedyPrefix_succ G f edges hk]
          rcases Nat.eq_or_lt_of_le hik with rfl | hik_lt
          · have hnot' : ¬ GreedyAddCondition G (greedyPrefix G f edges i.1) f edges[i.1] := hnot
            rw [greedyStep_of_not_cond hnot']
            intro hmem'
            have hmem_take := edgeSet_greedyPrefix_subset G f edges i.1 hmem'
            obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hmem_take
            rw [List.length_take] at hm
            have hm_lt : m < i.1 := (Nat.lt_min.mp hm).1
            have hget : edges[m]'(lt_trans hm_lt i.2) = edges[i.1] := by
              simpa using hm_eq
            exact (Nat.ne_of_lt hm_lt) ((List.Nodup.getElem_inj_iff hnodup).mp hget)
          · intro hmem'
            rcases edgeSet_greedyStep_subset G (greedyPrefix G f edges k) f edges[k] hmem' with
              hprev | hEq
            · exact ih hik (Nat.le_of_lt hk) hprev
            · have hEq' : edges[i.1] = edges[k] := Set.mem_singleton_iff.mp hEq
              exact (Nat.ne_of_lt hik_lt) ((List.Nodup.getElem_inj_iff hnodup).mp hEq')
    have hcert := hnot_in_step edges.length (Nat.le_of_lt i.2) le_rfl
    rw [greedyPrefix_length] at hcert
    exact hcert hmem
  · intro hcond
    have hle : greedyPrefix G f edges (i.1 + 1) ≤ ftGreedyMFDCertificate G f edges :=
      greedyPrefix_le_cert G f edges (i.1 + 1)
    have hmem_next : edges[i] ∈ (greedyPrefix G f edges (i.1 + 1)).edgeSet := by
      have hcond' : GreedyAddCondition G (greedyPrefix G f edges i.1) f edges[i.1] := hcond
      rw [greedyPrefix_succ G f edges i.2, greedyStep_of_cond hcond']
      simp only [SimpleGraph.edgeSet_sup, Set.mem_union]
      right
      have heG : edges[i] ∈ G.edgeSet := hsub edges[i] (List.getElem_mem i.2)
      have hnotdiag : ¬ edges[i].IsDiag := G.not_isDiag_of_mem_edgeSet heG
      rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
      exact ⟨Set.mem_singleton _, hnotdiag⟩
    exact SimpleGraph.edgeSet_mono hle hmem_next

private theorem greedyPrefix_eq_inf_prefixGraph {G : SimpleGraph V} {f : ℕ}
    {edges : List (Sym2 V)} (hnodup : edges.Nodup) (hsub : ∀ e ∈ edges, e ∈ G.edgeSet)
    (i : ℕ) :
    greedyPrefix G f edges i = ftGreedyMFDCertificate G f edges ⊓ prefixGraph edges i := by
  ext u v
  simp only [SimpleGraph.inf_adj, prefixGraph_adj]
  constructor
  · intro huv
    have hcert : (ftGreedyMFDCertificate G f edges).Adj u v :=
      greedyPrefix_le_cert G f edges i huv
    have hmem : s(u, v) ∈ edges.take i :=
      edgeSet_greedyPrefix_subset G f edges i (by simpa only [SimpleGraph.mem_edgeSet] using huv)
    exact ⟨hcert, hmem, huv.ne⟩
  · rintro ⟨hcert, htake, hne⟩
    obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp htake
    rw [List.length_take] at hm
    have hm_lt_i : m < i := (Nat.lt_min.mp hm).1
    have hm_lt_len : m < edges.length := (Nat.lt_min.mp hm).2
    have hm_val : edges[m]'hm_lt_len = s(u, v) := by simpa using hm_eq
    have hcond : GreedyAddCondition G (greedyPrefix G f edges m) f edges[m] := by
      refine (mem_edgeSet_cert_iff_greedyAddCondition (f := f) hnodup hsub ⟨m, hm_lt_len⟩).mp ?_
      simpa only [Fin.getElem_fin, hm_val, SimpleGraph.mem_edgeSet] using hcert
    have hadj_succ : (greedyPrefix G f edges (m + 1)).Adj u v := by
      rw [greedyPrefix_succ G f edges hm_lt_len, greedyStep_of_cond hcond]
      simp only [SimpleGraph.sup_adj]
      right
      simp [hm_val, hne]
    exact greedyPrefix_mono G f edges (Nat.succ_le_of_lt hm_lt_i) hadj_succ

/-! ### Observation 2.6: Greedy output admits an `f`-MFD blocking set -/

/-- Observation (`main.tex:371-373`): the output subgraph `H = ftGreedyMFDCertificate G f edges` of
Algorithm 1 admits an `f`-MFD connectivity blocking set whose edge ordering is the edge ordering
induced from `G`. -/
theorem ftGreedyMFDCertificate_has_mfdBlockingSet {G : SimpleGraph V} {f : ℕ}
    {edges : List (Sym2 V)} (hnodup : edges.Nodup)
    (hedges : ∀ e, e ∈ edges ↔ e ∈ G.edgeSet) :
    ∃ B : ConnectivityBlockingSet (ftGreedyMFDCertificate G f edges),
      B.IsMFD f ∧
      B.edges = edges.filter (fun e ↦ @decide (e ∈ (ftGreedyMFDCertificate G f edges).edgeSet)
        (Classical.propDecidable _)) := by
  classical
  let H := ftGreedyMFDCertificate G f edges
  have hsub : ∀ e ∈ edges, e ∈ G.edgeSet := fun e he ↦ (hedges e).mp he
  have hHG : H ≤ G := ftGreedyMFDCertificate_le hsub
  let pred : Sym2 V → Bool := fun e ↦ @decide (e ∈ H.edgeSet) (Classical.propDecidable _)
  let kept : List (Sym2 V) := edges.filter pred
  have hkept_nodup : kept.Nodup := hnodup.filter pred
  have hkept_eq : ∀ e, e ∈ kept ↔ e ∈ H.edgeSet := by
    intro e
    simp only [kept, List.mem_filter, pred, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hedges e).mpr (SimpleGraph.edgeSet_mono hHG h), h⟩⟩
  let filterOpt : Sym2 V → Option (Sym2 V) := fun e ↦ if pred e then some e else none
  have hkept_fm : kept = edges.filterMap filterOpt := list_filter_eq_filterMap pred edges
  have hidx : ∀ k : Fin kept.length,
      ∃ i : Fin edges.length,
        edges[i] = kept[k] ∧
        prefixGraph kept k.1 = greedyPrefix G f edges i.1 := by
    intro k
    have hk_fm : k.1 < (edges.filterMap filterOpt).length := hkept_fm ▸ k.2
    obtain ⟨i, hi_eq, hi_take⟩ := filterMap_take_index filterOpt edges hnodup hk_fm
    have hget_fm : (edges.filterMap filterOpt)[k.1]'hk_fm = kept[k] := by
      congr 1
      exact hkept_fm.symm
    rw [hget_fm] at hi_eq
    have hed_eq : edges[i] = kept[k] := by
      simp only [filterOpt] at hi_eq
      split_ifs at hi_eq
      exact Option.some.inj hi_eq
    refine ⟨i, hed_eq, ?_⟩
    rw [greedyPrefix_eq_inf_prefixGraph hnodup hsub i.1]
    ext u v
    simp only [SimpleGraph.inf_adj, prefixGraph_adj]
    constructor
    · intro huv
      have hmem_kept : s(u, v) ∈ kept := List.mem_of_mem_take huv.1
      have hHuv : H.Adj u v := by
        simpa only [SimpleGraph.mem_edgeSet] using (hkept_eq _).mp hmem_kept
      have huv_fm : s(u, v) ∈ (edges.filterMap filterOpt).take k.1 := hkept_fm ▸ huv.1
      obtain ⟨a, ha_take, hfa⟩ := hi_take s(u, v) huv_fm
      simp only [filterOpt] at hfa
      split_ifs at hfa
      have ha_eq : a = s(u, v) := Option.some.inj hfa
      exact ⟨hHuv, ha_eq ▸ ha_take, huv.2⟩
    · rintro ⟨hHuv, htake, hne⟩
      refine ⟨?_, hne⟩
      have hmem_kept : s(u, v) ∈ kept := (hkept_eq _).mpr hHuv
      obtain ⟨jidx, hjlen, hj_val⟩ := List.mem_iff_getElem.mp hmem_kept
      let j : Fin kept.length := ⟨jidx, hjlen⟩
      have hj_fm : j.1 < (edges.filterMap filterOpt).length := hkept_fm ▸ j.2
      obtain ⟨i', hi'_eq, hi'_take⟩ := filterMap_take_index filterOpt edges hnodup hj_fm
      have hi'_val : edges[i'] = s(u, v) := by
        have hget' : (edges.filterMap filterOpt)[j.1]'hj_fm = kept[j] := by
          congr 1
          exact hkept_fm.symm
        rw [hget'] at hi'_eq
        simp only [Fin.getElem_fin, j, hj_val] at hi'_eq
        simp only [filterOpt] at hi'_eq
        split_ifs at hi'_eq
        exact Option.some.inj hi'_eq
      obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp htake
      rw [List.length_take] at hm
      have hm_lt_i : m < i.1 := (Nat.lt_min.mp hm).1
      have hm_lt_len : m < edges.length := (Nat.lt_min.mp hm).2
      have hm_val : edges[m]'hm_lt_len = s(u, v) := by simpa using hm_eq
      have hi'_eq_m : i'.1 = m :=
        (List.Nodup.getElem_inj_iff hnodup).mp (hi'_val.trans hm_val.symm)
      have hj_lt_k : j.1 < k.1 := by
        by_contra hnot_lt
        have hk_le_j : k.1 ≤ j.1 := Nat.le_of_not_lt hnot_lt
        rcases Nat.eq_or_lt_of_le hk_le_j with hkj | hkj_lt
        · have heq_k : kept[k] = s(u, v) := by
            have h1 : kept[k.1] = kept[j.1] := by congr 1
            exact h1.trans hj_val
          have hik : i.1 = m :=
            (List.Nodup.getElem_inj_iff hnodup).mp ((hed_eq.trans heq_k).trans hm_val.symm)
          omega
        · have hk_mem_take : kept[k] ∈ (edges.filterMap filterOpt).take j.1 := by
            rw [← hkept_fm, List.mem_iff_getElem]
            refine ⟨k.1, by simp [hkj_lt], by simp⟩
          obtain ⟨a, ha_take, hfa⟩ := hi'_take kept[k] hk_mem_take
          simp only [filterOpt] at hfa
          split_ifs at hfa
          have ha_eq : a = edges[i] := (Option.some.inj hfa).trans hed_eq.symm
          rw [ha_eq, hi'_eq_m] at ha_take
          obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp ha_take
          rw [List.length_take] at hr
          have hr_lt_m : r < m := (Nat.lt_min.mp hr).1
          have hr_lt_len : r < edges.length := (Nat.lt_min.mp hr).2
          have hr_val : edges[r]'hr_lt_len = edges[i.1] := by simpa using hr_eq
          have hr_eq_i : r = i.1 := (List.Nodup.getElem_inj_iff hnodup).mp hr_val
          omega
      rw [List.mem_iff_getElem]
      refine ⟨j.1, by simp [hj_lt_k], by simpa using hj_val⟩
  have hcond_each : ∀ k : Fin kept.length,
      ∃ F : MixedFault V,
        hasBoundedFaultDegree G F f ∧
        ¬ damagesEdge G F kept[k] ∧
        ∀ u v : V, kept[k] = s(u, v) →
          ∀ (hu : u ∉ F.verts) (hv : v ∉ F.verts),
            ¬ (deleteFault (prefixGraph kept k.1) F).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro k
    obtain ⟨i, hi_eq, hpref_eq⟩ := hidx k
    have hmem_H : edges[i] ∈ H.edgeSet := by
      rw [hi_eq]
      exact (hkept_eq _).mp (List.getElem_mem k.2)
    have hadd := greedyAddCondition_iff.mp
      ((mem_edgeSet_cert_iff_greedyAddCondition hnodup hsub i).mp hmem_H)
    obtain ⟨u₀, v₀, F, heq₀, _, hdegF, hnotdmg, hdisc⟩ := hadd
    refine ⟨F, hdegF, hi_eq ▸ hnotdmg, fun u v heq hu hv hreach ↦ ?_⟩
    rw [hpref_eq] at hreach
    have hpair : s(u, v) = s(u₀, v₀) := heq.symm.trans (hi_eq.symm.trans heq₀)
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisc hu hv hreach
    · exact hdisc hv hu hreach.symm
  let Fchoice : Fin kept.length → MixedFault V := fun k ↦ (hcond_each k).choose
  refine ⟨{
    edges := kept
    edges_nodup := hkept_nodup
    edges_eq := hkept_eq
    fault := Fchoice
    not_damages := fun k ↦ by
      have hspec := (hcond_each k).choose_spec
      exact not_damagesEdge_of_subset ((hkept_eq _).mp (List.getElem_mem k.2))
        hspec.2.1 subset_rfl subset_rfl
    disconnected := fun k u v heq hu hv ↦ (hcond_each k).choose_spec.2.2 u v heq hu hv
  }, ?_, rfl⟩
  rw [ConnectivityBlockingSet.isMFD_iff]
  intro k
  exact ((hcond_each k).choose_spec.1).anti_graph hHG

/-! ### Proposition 2.8: Correctness of Algorithm 1 -/

/-- Proposition (`main.tex:410-412`): the output subgraph `H = ftGreedyMFDCertificate G f edges` of
Algorithm 1 is an `f`-MFD connectivity certificate of `G`. -/
theorem isMFDCertificate_ftGreedyMFDCertificate {G : SimpleGraph V} {f : ℕ}
    {edges : List (Sym2 V)} (hnodup : edges.Nodup)
    (hedges : ∀ e, e ∈ edges ↔ e ∈ G.edgeSet) :
    IsMFDCertificate G (ftGreedyMFDCertificate G f edges) f := by
  let H := ftGreedyMFDCertificate G f edges
  have hsub : ∀ e ∈ edges, e ∈ G.edgeSet := fun e he ↦ (hedges e).mp he
  have hHG : H ≤ G := ftGreedyMFDCertificate_le hsub
  rw [isMFDCertificate_iff]
  refine ⟨hHG, fun F hF u v ↦ ⟨fun h ↦ h.mono (deleteFault_mono hHG F), fun h ↦ ?_⟩⟩
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    rw [deleteFault_adj] at hxy
    have hstep : (deleteFault H F).Reachable x y := by
      by_cases hHxy : H.Adj x.1 y.1
      · exact (deleteFault_adj.mpr ⟨hHxy, hxy.2⟩).reachable
      · have hmemG : s(x.1, y.1) ∈ G.edgeSet := hxy.1
        have hmemE : s(x.1, y.1) ∈ edges := (hedges _).mpr hmemG
        obtain ⟨iidx, hilen, hi_val⟩ := List.mem_iff_getElem.mp hmemE
        let i : Fin edges.length := ⟨iidx, hilen⟩
        have hi_fin : edges[i] = s(x.1, y.1) := hi_val
        have hnotH : edges[i] ∉ H.edgeSet := by
          rw [hi_fin]
          exact hHxy
        have hnotAdd : ¬ GreedyAddCondition G (greedyPrefix G f edges i.1) f edges[i] :=
          mt (mem_edgeSet_cert_iff_greedyAddCondition hnodup hsub i).mpr hnotH
        have hnotdmg : ¬ damagesEdge G F edges[i] := by
          rw [hi_fin, not_damagesEdge_pair_iff]
          exact ⟨hxy.1, hxy.2, x.2, y.2⟩
        by_contra hnotReach
        apply hnotAdd
        rw [greedyAddCondition_iff]
        refine ⟨x.1, y.1, F, hi_fin, hxy.1, hF, hnotdmg, fun hx hy hreach' ↦ ?_⟩
        exact hnotReach (hreach'.mono (deleteFault_mono (greedyPrefix_le_cert G f edges i.1) F))
    exact hstep.trans ih

end Papers.arxiv_2411_11054
