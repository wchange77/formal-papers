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

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2411_11054.Orientation

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph Faulty-Degree Certificates (Section 3 Remark & Theorem)

Formalizes the multigraph remark and theorem of Section 3 of Parter and Tzalik
(`arXiv:2411.11054`, `main.tex:451-459`):

## Main definitions

* `IsMultigraphEFDCertificate`, `IsMultigraphMFDCertificate`, `IsMultigraphVFDCertificate`:
  edge-, mixed-, and vertex-faulty-degree connectivity certificates on Mathlib multigraphs
  `Graph α β`.
* `ftGreedyMultigraphMFDCertificate`: greedy `f`-MFD certificate algorithm on multigraphs.
* `multigraphHypercube`: hypercube with each edge replaced by `f` parallel edges (`main.tex:455`),
  built directly on `SimpleGraph.hypercubeGraph` from `PaperLib`.

## Main results

* `exists_simple_vfdCertificate_of_multigraph`: VFD remark (`main.tex:451`) — every multigraph
  admits a simple spanning subgraph that is an `f`-VFD certificate.
* `ftGreedyMultigraphMFDCertificate_multiplicity_le`: edge multiplicity in the greedy multigraph
  certificate is at most `f + 1` (`main.tex:453`).
* `exists_multigraph_mfdCertificate_card_le`: upper bound of Theorem (`main.tex:457-459`) — every
  finite `n`-vertex multigraph admits an `f`-MFD certificate with at most `2 * f * n * log₂ n`
  edges (for `f ≥ 1`, and `(f + 1) * n * log₂ n` for all `f`).
* `exists_multigraph_efdCertificate_lower_bound`: matching lower bound (`main.tex:455-459`) —
  for all `n ≥ 1, f ≥ 1`, there exists an `n`-vertex loopless multigraph whose every `f`-EFD
  (and hence `f`-MFD) certificate has at least `(1 / 8) * f * n * log₂ n` edges.
* `multigraph_mfdCertificate_tight`: combined statement of the multigraph theorem
  (`main.tex:457-459`).
-/

public section

namespace Papers.arxiv_2411_11054

open scoped Graph

universe u v

variable {α : Type u} {β : Type v}

/-! ### Multigraph EFD, MFD, and VFD connectivity certificates -/

/-- An `f`-EFD connectivity certificate of a multigraph `G : Graph α β` (`main.tex:451-459`). -/
@[nolint defsWithUnderscore]
def IsMultigraphEFDCertificate (G H : Graph α β) (f : ℕ) : Prop :=
  H ≤s G ∧
    ∀ F : Set β, F ⊆ E(G) →
      (∀ v ∈ V(G), {e ∈ F | G.Inc e v}.encard ≤ f) →
      ∀ u v : α, (H.deleteEdges F).Reachable u v ↔ (G.deleteEdges F).Reachable u v

theorem isMultigraphEFDCertificate_iff {G H : Graph α β} {f : ℕ} :
    IsMultigraphEFDCertificate G H f ↔
      H ≤s G ∧
        ∀ F : Set β, F ⊆ E(G) →
          (∀ v ∈ V(G), {e ∈ F | G.Inc e v}.encard ≤ f) →
          ∀ u v : α, (H.deleteEdges F).Reachable u v ↔ (G.deleteEdges F).Reachable u v := by rfl

/-- An `f`-MFD connectivity certificate of a multigraph `G : Graph α β` (`main.tex:451-459`). -/
@[nolint defsWithUnderscore]
def IsMultigraphMFDCertificate (G H : Graph α β) (f : ℕ) : Prop :=
  H ≤s G ∧
    ∀ F : MultigraphFault α β, hasBoundedMultigraphFaultDegree G F f →
      ∀ u v : α, (deleteMultigraphFault H F).Reachable u v ↔
        (deleteMultigraphFault G F).Reachable u v

theorem isMultigraphMFDCertificate_iff {G H : Graph α β} {f : ℕ} :
    IsMultigraphMFDCertificate G H f ↔
      H ≤s G ∧
        ∀ F : MultigraphFault α β, hasBoundedMultigraphFaultDegree G F f →
          ∀ u v : α, (deleteMultigraphFault H F).Reachable u v ↔
            (deleteMultigraphFault G F).Reachable u v := by rfl

/-- An `f`-VFD connectivity certificate of a multigraph `G : Graph α β` (`main.tex:451`). -/
@[nolint defsWithUnderscore]
def IsMultigraphVFDCertificate (G H : Graph α β) (f : ℕ) : Prop :=
  H ≤s G ∧
    ∀ S : Set α,
      (∀ v ∈ V(G), v ∉ S → {u ∈ S | G.Adj v u}.encard ≤ f) →
      ∀ u v : α, (H.deleteVerts S).Reachable u v ↔ (G.deleteVerts S).Reachable u v

theorem isMultigraphVFDCertificate_iff {G H : Graph α β} {f : ℕ} :
    IsMultigraphVFDCertificate G H f ↔
      H ≤s G ∧
        ∀ S : Set α,
          (∀ v ∈ V(G), v ∉ S → {u ∈ S | G.Adj v u}.encard ≤ f) →
          ∀ u v : α, (H.deleteVerts S).Reachable u v ↔ (G.deleteVerts S).Reachable u v := by rfl

/-- Every `f`-MFD connectivity certificate of a multigraph is an `f`-EFD certificate. -/
theorem IsMultigraphMFDCertificate.isMultigraphEFDCertificate {G H : Graph α β} {f : ℕ}
    (h : IsMultigraphMFDCertificate G H f) : IsMultigraphEFDCertificate G H f := by
  rw [isMultigraphMFDCertificate_iff] at h
  rw [isMultigraphEFDCertificate_iff]
  refine ⟨h.1, fun F hFG hdeg u v ↦ ?_⟩
  let Fm : MultigraphFault α β := ⟨∅, F⟩
  have hFm : hasBoundedMultigraphFaultDegree G Fm f := by
    rw [hasBoundedMultigraphFaultDegree_iff]
    intro x hx _
    have hsub : multigraphDamagedEdges G x Fm ⊆ {e ∈ F | G.Inc e x} := by
      intro e he
      rw [mem_multigraphDamagedEdges_iff] at he
      obtain ⟨hinc, hdmg⟩ := he
      refine ⟨?_, hinc⟩
      by_contra heF
      obtain ⟨y, hxy⟩ := hinc
      exact (not_multigraphDamagesEdge_of_isLink hxy).mpr
        ⟨Set.notMem_empty _, Set.notMem_empty _, heF⟩ hdmg
    exact (Set.encard_le_encard hsub).trans (hdeg x hx)
  have hreach := h.2 Fm hFm u v
  have hGeq : deleteMultigraphFault G Fm = G.deleteEdges F :=
    deleteMultigraphFault_empty_verts G F
  have hHeq : deleteMultigraphFault H Fm = H.deleteEdges F :=
    deleteMultigraphFault_empty_verts H F
  rwa [hHeq, hGeq] at hreach

/-! ### VFD multigraph remark (`main.tex:451`) -/

/-- Remark (`main.tex:451`): for vertex-only faults (VFD), every multigraph `G` admits a simple
spanning subgraph `H ≤s G` that preserves connectivity under all vertex fault sets (and hence is
an `f`-VFD certificate for every `f`). -/
theorem exists_simple_vfdCertificate_of_multigraph (G : Graph α β) :
    ∃ H : Graph α β, H ≤s G ∧ H.Simple ∧ ∀ f : ℕ, IsMultigraphVFDCertificate G H f := by
  classical
  let E₀ : Set β :=
    {e : β | ∃ (p : Sym2 α) (_ : ¬ p.IsDiag)
      (hex : ∃ e' : β, ∃ x y, p = s(x, y) ∧ G.IsLink e' x y), e = hex.choose}
  let H : Graph α β := G.restrict E₀
  have hH_span : H ≤s G := ⟨Graph.restrict_le, by simp [H]⟩
  have hH_loop : H.Loopless := ⟨fun e x hloop ↦ by
    simp only [H, Graph.restrict_isLoopAt] at hloop
    obtain ⟨p, hp, hex, rfl⟩ := hloop.2
    obtain ⟨a, b, hpab, hab⟩ := hex.choose_spec
    rcases hloop.1.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp (hpab ▸ Sym2.mk_isDiag_iff.mpr rfl)
    · exact hp (hpab ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩
  have hH_simple : H.Simple := ⟨fun e₁ e₂ x y h₁ h₂ ↦ by
    simp only [H, Graph.restrict_isLink] at h₁ h₂
    obtain ⟨p₁, hp₁, hex₁, rfl⟩ := h₁.1
    obtain ⟨p₂, hp₂, hex₂, rfl⟩ := h₂.1
    obtain ⟨a₁, b₁, hp₁_eq, hab₁⟩ := hex₁.choose_spec
    obtain ⟨a₂, b₂, hp₂_eq, hab₂⟩ := hex₂.choose_spec
    have hp_eq : p₁ = p₂ := by
      rw [hp₁_eq, hp₂_eq]
      have h1 := (h₁.2.isLink_iff_sym2_eq).mp hab₁
      have h2 := (h₂.2.isLink_iff_sym2_eq).mp hab₂
      exact h1.symm.trans h2
    subst hp_eq
    rfl⟩
  refine ⟨H, hH_span, hH_simple, fun f ↦ ?_⟩
  rw [isMultigraphVFDCertificate_iff]
  refine ⟨hH_span, fun S _ u v ↦ ?_⟩
  have hdel_le : H.deleteVerts S ≤ G.deleteVerts S := by
    refine ⟨by simp [hH_span.vertexSet_eq], fun e x y hxy ↦ ?_⟩
    rw [Graph.deleteVerts_isLink] at hxy ⊢
    exact ⟨hH_span.le.isLink_mono hxy.1, hxy.2⟩
  refine ⟨graph_reachable_mono hdel_le, fun hreach ↦ ?_⟩
  obtain ⟨huV, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  clear hreach
  induction p with
  | @nil x =>
    exact Graph.Reachable.refl (by simpa [hH_span.vertexSet_eq] using huV)
  | @cons x y z e hxy rest ih =>
    rw [Graph.deleteVerts_isLink] at hxy
    have hrest : (H.deleteVerts S).Reachable y z :=
      ih (by
        rw [Graph.vertexSet_deleteVerts]
        exact ⟨hxy.1.right_mem, hxy.2.2⟩)
    by_cases hxeq : x = y
    · subst hxeq
      exact hrest
    · have hp : ¬ (s(x, y) : Sym2 α).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hxeq
      have hex : ∃ e' : β, ∃ a b, s(x, y) = s(a, b) ∧ G.IsLink e' a b := ⟨e, x, y, rfl, hxy.1⟩
      let e' : β := hex.choose
      obtain ⟨a, b, hab_eq, hab_link⟩ := hex.choose_spec
      have he'_linkG : G.IsLink e' x y := (hab_link.isLink_iff_sym2_eq.mpr hab_eq.symm)
      have he'_mem : e' ∈ E₀ := ⟨s(x, y), hp, hex, rfl⟩
      have he'_linkH : (H.deleteVerts S).IsLink e' x y := by
        rw [Graph.deleteVerts_isLink]
        exact ⟨⟨he'_mem, he'_linkG⟩, hxy.2⟩
      exact he'_linkH.reachable.trans hrest

/-! ### Greedy MFD algorithm on multigraphs -/

/-- Line 3 of Algorithm 1 on a multigraph `G : Graph α β`. -/
@[nolint defsWithUnderscore]
def MultigraphGreedyAddCondition (G H : Graph α β) (f : ℕ) (e : β) : Prop :=
  ∃ (x y : α) (F : MultigraphFault α β),
    G.IsLink e x y ∧ hasBoundedMultigraphFaultDegree G F f ∧
    ¬ multigraphDamagesEdge G F e ∧
    ¬ (deleteMultigraphFault H F).Reachable x y

theorem multigraphGreedyAddCondition_iff {G H : Graph α β} {f : ℕ} {e : β} :
    MultigraphGreedyAddCondition G H f e ↔
      ∃ (x y : α) (F : MultigraphFault α β),
        G.IsLink e x y ∧ hasBoundedMultigraphFaultDegree G F f ∧
        ¬ multigraphDamagesEdge G F e ∧
        ¬ (deleteMultigraphFault H F).Reachable x y := by rfl

/-- Single greedy step on a multigraph `G : Graph α β`. -/
@[nolint defsWithUnderscore]
noncomputable def multigraphGreedyStep (G H : Graph α β) (f : ℕ) (e : β) : Graph α β := by
  classical
  exact if MultigraphGreedyAddCondition G H f e then G.restrict (E(H) ∪ {e}) else H

private theorem multigraphGreedyStep_of_cond {G H : Graph α β} {f : ℕ} {e : β}
    (h : MultigraphGreedyAddCondition G H f e) :
    multigraphGreedyStep G H f e = G.restrict (E(H) ∪ {e}) := by
  classical
  simp only [multigraphGreedyStep, ite_eq_left_iff]
  exact fun hn ↦ False.elim (hn h)

private theorem multigraphGreedyStep_of_not_cond {G H : Graph α β} {f : ℕ} {e : β}
    (h : ¬ MultigraphGreedyAddCondition G H f e) :
    multigraphGreedyStep G H f e = H := by
  classical
  simp only [multigraphGreedyStep, ite_eq_right_iff]
  exact fun hp ↦ False.elim (h hp)

/-- Algorithm 1 (`alg:mfd-greedy-certificate`) generalized to multigraphs `Graph α β`. -/
@[nolint defsWithUnderscore]
noncomputable def ftGreedyMultigraphMFDCertificate (G : Graph α β) (f : ℕ)
    (edges : List β) : Graph α β :=
  edges.foldl (fun H e ↦ multigraphGreedyStep G H f e) (G.restrict ∅)

private theorem ftGreedyMultigraph_nil (G : Graph α β) (f : ℕ) :
    ftGreedyMultigraphMFDCertificate G f [] = G.restrict ∅ := rfl

private theorem ftGreedyMultigraph_append_singleton (G : Graph α β) (f : ℕ)
    (edges : List β) (e : β) :
    ftGreedyMultigraphMFDCertificate G f (edges ++ [e]) =
      multigraphGreedyStep G (ftGreedyMultigraphMFDCertificate G f edges) f e := by
  simp only [ftGreedyMultigraphMFDCertificate, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem multigraphGreedyStep_isSpanning {G H : Graph α β} (hHG : H ≤s G) (f : ℕ) (e : β) :
    multigraphGreedyStep G H f e ≤s G := by
  by_cases h : MultigraphGreedyAddCondition G H f e
  · rw [multigraphGreedyStep_of_cond h]
    exact ⟨Graph.restrict_le, by simp⟩
  · rw [multigraphGreedyStep_of_not_cond h]
    exact hHG

private theorem le_multigraphGreedyStep {G H : Graph α β} (hHG : H ≤s G) (f : ℕ) (e : β) :
    H ≤ multigraphGreedyStep G H f e := by
  by_cases h : MultigraphGreedyAddCondition G H f e
  · rw [multigraphGreedyStep_of_cond h]
    refine ⟨by simp [hHG.vertexSet_eq], fun e' x y hxy ↦ ?_⟩
    exact ⟨Set.mem_union_left _ hxy.edge_mem, hHG.le.isLink_mono hxy⟩
  · rw [multigraphGreedyStep_of_not_cond h]

theorem ftGreedyMultigraphMFDCertificate_isSpanning (G : Graph α β) (f : ℕ) (edges : List β) :
    ftGreedyMultigraphMFDCertificate G f edges ≤s G := by
  have hfold : ∀ (l : List β) (H : Graph α β), H ≤s G →
      l.foldl (fun K e ↦ multigraphGreedyStep G K f e) H ≤s G := by
    intro l
    induction l with
    | nil => intro H hH; exact hH
    | cons e rest ih => intro H hH; exact ih _ (multigraphGreedyStep_isSpanning hH f e)
  exact hfold edges (G.restrict ∅) ⟨Graph.restrict_le, by simp⟩

private noncomputable def mgPrefix (G : Graph α β) (f : ℕ) (edges : List β) (i : ℕ) : Graph α β :=
  ftGreedyMultigraphMFDCertificate G f (edges.take i)

private theorem mgPrefix_zero (G : Graph α β) (f : ℕ) (edges : List β) :
    mgPrefix G f edges 0 = G.restrict ∅ := rfl

private theorem mgPrefix_length (G : Graph α β) (f : ℕ) (edges : List β) :
    mgPrefix G f edges edges.length = ftGreedyMultigraphMFDCertificate G f edges := by
  simp [mgPrefix]

private theorem mgPrefix_succ (G : Graph α β) (f : ℕ) (edges : List β)
    {i : ℕ} (hi : i < edges.length) :
    mgPrefix G f edges (i + 1) = multigraphGreedyStep G (mgPrefix G f edges i) f edges[i] := by
  simp only [mgPrefix, List.take_succ_eq_append_getElem hi, ftGreedyMultigraph_append_singleton]

private theorem mgPrefix_mono (G : Graph α β) (f : ℕ) (edges : List β)
    {i j : ℕ} (hij : i ≤ j) :
    mgPrefix G f edges i ≤ mgPrefix G f edges j := by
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
      · rw [mgPrefix_succ G f edges hk]
        exact (ih hik).trans (le_multigraphGreedyStep
          (ftGreedyMultigraphMFDCertificate_isSpanning G f _) f _)
      · have htake : edges.take (k + 1) = edges.take k := by
          rw [List.take_of_length_le (Nat.le_of_not_lt hk),
            List.take_of_length_le (Nat.le_succ_of_le (Nat.le_of_not_lt hk))]
        simpa [mgPrefix, htake] using ih hik

private theorem mgPrefix_le_cert (G : Graph α β) (f : ℕ) (edges : List β) (i : ℕ) :
    mgPrefix G f edges i ≤ ftGreedyMultigraphMFDCertificate G f edges := by
  rw [← mgPrefix_length G f edges]
  by_cases hi : i ≤ edges.length
  · exact mgPrefix_mono G f edges hi
  · have htake : edges.take i = edges.take edges.length := by
      rw [List.take_of_length_le (Nat.le_of_not_le hi), List.take_length]
    simp [mgPrefix, htake]

private theorem edgeSet_mgStep_subset (G H : Graph α β) (f : ℕ) (e : β) :
    E(multigraphGreedyStep G H f e) ⊆ E(H) ∪ {e} := by
  by_cases h : MultigraphGreedyAddCondition G H f e
  · rw [multigraphGreedyStep_of_cond h]
    intro e' he'
    exact he'.2
  · rw [multigraphGreedyStep_of_not_cond h]
    exact Set.subset_union_left

private theorem edgeSet_mgPrefix_subset (G : Graph α β) (f : ℕ) (edges : List β) (i : ℕ) :
    E(mgPrefix G f edges i) ⊆ {e : β | e ∈ edges.take i} := by
  induction i with
  | zero => simp [mgPrefix_zero]
  | succ k ih =>
    by_cases hk : k < edges.length
    · rw [mgPrefix_succ G f edges hk]
      intro e he
      rcases edgeSet_mgStep_subset G (mgPrefix G f edges k) f edges[k] he with hprev | heq
      · exact List.take_subset_take_left edges (Nat.le_succ k) (ih hprev)
      · rw [Set.mem_singleton_iff.mp heq, List.take_succ_eq_append_getElem hk]
        exact List.mem_append_right _ List.mem_cons_self
    · have htake : edges.take (k + 1) = edges.take k := by
        rw [List.take_of_length_le (Nat.le_of_not_lt hk),
          List.take_of_length_le (Nat.le_succ_of_le (Nat.le_of_not_lt hk))]
      simpa [mgPrefix, htake] using ih

private theorem mem_edgeSet_mgCert_iff {G : Graph α β} {f : ℕ} {edges : List β}
    (hnodup : edges.Nodup) (hsub : ∀ e ∈ edges, e ∈ E(G)) (i : Fin edges.length) :
    edges[i] ∈ E(ftGreedyMultigraphMFDCertificate G f edges) ↔
      MultigraphGreedyAddCondition G (mgPrefix G f edges i.1) f edges[i] := by
  constructor
  · intro hmem
    by_contra hnot
    have hnot_step : ∀ j : ℕ, i.1 ≤ j → j ≤ edges.length →
        edges[i] ∉ E(mgPrefix G f edges j) := by
      intro j hij hjlen
      induction j with
      | zero => simp [mgPrefix_zero]
      | succ k ih =>
        have hk : k < edges.length := Nat.lt_of_succ_le hjlen
        rcases Nat.eq_or_lt_of_le hij with hEq | hlt
        · intro hmem'
          have hmem_take : edges[i] ∈ edges.take i.1 := by
            have hsub' := edgeSet_mgPrefix_subset G f edges (k + 1) hmem'
            simpa [hEq] using hsub'
          obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hmem_take
          rw [List.length_take] at hm
          have hm_lt : m < i.1 := (Nat.lt_min.mp hm).1
          have hget : edges[m]'(lt_trans hm_lt i.2) = edges[i.1] := by simpa using hm_eq
          exact (Nat.ne_of_lt hm_lt) ((List.Nodup.getElem_inj_iff hnodup).mp hget)
        · have hik : i.1 ≤ k := Nat.lt_succ_iff.mp hlt
          rw [mgPrefix_succ G f edges hk]
          rcases Nat.eq_or_lt_of_le hik with rfl | hik_lt
          · have hnot' : ¬ MultigraphGreedyAddCondition G (mgPrefix G f edges i.1) f edges[i.1] :=
              hnot
            rw [multigraphGreedyStep_of_not_cond hnot']
            intro hmem'
            have hmem_take := edgeSet_mgPrefix_subset G f edges i.1 hmem'
            obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hmem_take
            rw [List.length_take] at hm
            have hm_lt : m < i.1 := (Nat.lt_min.mp hm).1
            have hget : edges[m]'(lt_trans hm_lt i.2) = edges[i.1] := by simpa using hm_eq
            exact (Nat.ne_of_lt hm_lt) ((List.Nodup.getElem_inj_iff hnodup).mp hget)
          · intro hmem'
            rcases edgeSet_mgStep_subset G (mgPrefix G f edges k) f edges[k] hmem' with
              hprev | hEq
            · exact ih hik (Nat.le_of_lt hk) hprev
            · have hEq' : edges[i.1] = edges[k] := Set.mem_singleton_iff.mp hEq
              exact (Nat.ne_of_lt hik_lt) ((List.Nodup.getElem_inj_iff hnodup).mp hEq')
    have hcert := hnot_step edges.length (Nat.le_of_lt i.2) le_rfl
    rw [mgPrefix_length] at hcert
    exact hcert hmem
  · intro hcond
    have hle := mgPrefix_le_cert G f edges (i.1 + 1)
    have hmem_next : edges[i] ∈ E(mgPrefix G f edges (i.1 + 1)) := by
      have hcond' : MultigraphGreedyAddCondition G (mgPrefix G f edges i.1) f edges[i.1] := hcond
      rw [mgPrefix_succ G f edges i.2, multigraphGreedyStep_of_cond hcond']
      exact ⟨hsub edges[i] (List.getElem_mem i.2), Set.mem_union_right _ (Set.mem_singleton _)⟩
    exact hle.edgeSet_mono hmem_next

private theorem mgPrefix_eq_restrict {G : Graph α β} {f : ℕ} {edges : List β}
    (hnodup : edges.Nodup) (hsub : ∀ e ∈ edges, e ∈ E(G)) (i : ℕ) :
    mgPrefix G f edges i =
      multigraphPrefix (ftGreedyMultigraphMFDCertificate G f edges) edges i := by
  let H := ftGreedyMultigraphMFDCertificate G f edges
  have hH_span : H ≤s G := ftGreedyMultigraphMFDCertificate_isSpanning G f edges
  have hP_span : mgPrefix G f edges i ≤s G := ftGreedyMultigraphMFDCertificate_isSpanning G f _
  refine Graph.ext (by rw [vertexSet_multigraphPrefix, hH_span.vertexSet_eq,
    hP_span.vertexSet_eq]) ?_
  intro e x y
  rw [multigraphPrefix_isLink]
  constructor
  · intro hxy
    exact ⟨edgeSet_mgPrefix_subset G f edges i hxy.edge_mem,
      (mgPrefix_le_cert G f edges i).isLink_mono hxy⟩
  · rintro ⟨htake, hHxy⟩
    obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp htake
    rw [List.length_take] at hm
    have hm_lt_i : m < i := (Nat.lt_min.mp hm).1
    have hm_lt_len : m < edges.length := (Nat.lt_min.mp hm).2
    have hm_val : edges[m]'hm_lt_len = e := by simpa using hm_eq
    have hcond : MultigraphGreedyAddCondition G (mgPrefix G f edges m) f edges[m] := by
      refine (mem_edgeSet_mgCert_iff (f := f) hnodup hsub ⟨m, hm_lt_len⟩).mp ?_
      simpa only [Fin.getElem_fin, hm_val] using hHxy.edge_mem
    have hlink_succ : (mgPrefix G f edges (m + 1)).IsLink e x y := by
      rw [mgPrefix_succ G f edges hm_lt_len, multigraphGreedyStep_of_cond hcond]
      exact ⟨Set.mem_union_right _ (Set.mem_singleton_iff.mpr hm_val.symm),
        hH_span.le.isLink_mono hHxy⟩
    exact (mgPrefix_mono G f edges (Nat.succ_le_of_lt hm_lt_i)).isLink_mono hlink_succ

/-- The greedy multigraph certificate is always loopless. -/
theorem ftGreedyMultigraphMFDCertificate_loopless {G : Graph α β} {f : ℕ} {edges : List β}
    (hnodup : edges.Nodup) (hedges : ∀ e, e ∈ edges ↔ e ∈ E(G)) :
    (ftGreedyMultigraphMFDCertificate G f edges).Loopless := by
  let H := ftGreedyMultigraphMFDCertificate G f edges
  have hsub : ∀ e ∈ edges, e ∈ E(G) := fun e he ↦ (hedges e).mp he
  have hH_span : H ≤s G := ftGreedyMultigraphMFDCertificate_isSpanning G f edges
  refine ⟨fun e x hloop ↦ ?_⟩
  have heG : e ∈ E(G) := hH_span.le.edgeSet_mono hloop.edge_mem
  obtain ⟨idx, hlen, hval⟩ := List.mem_iff_getElem.mp ((hedges e).mpr heG)
  let i : Fin edges.length := ⟨idx, hlen⟩
  have hi_eq : edges[i] = e := hval
  have hcond := multigraphGreedyAddCondition_iff.mp
    ((mem_edgeSet_mgCert_iff hnodup hsub i).mp (hi_eq.symm ▸ hloop.edge_mem))
  obtain ⟨a, b, F, hab, _, hnotdmg, hdisc⟩ := hcond
  have hlinkG : G.IsLink e x x := hH_span.le.isLink_mono hloop
  rw [hi_eq] at hab hnotdmg
  rcases hlinkG.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · have hxF : x ∉ F.verts := ((not_multigraphDamagesEdge_of_isLink hlinkG).mp hnotdmg).1
    have hP_span : mgPrefix G f edges i.1 ≤s G :=
      ftGreedyMultigraphMFDCertificate_isSpanning G f _
    have hxP : x ∈ V(deleteMultigraphFault (mgPrefix G f edges i.1) F) := by
      rw [vertexSet_deleteMultigraphFault, hP_span.vertexSet_eq]
      exact ⟨hlinkG.left_mem, hxF⟩
    exact hdisc (Graph.Reachable.refl hxP)

/-- Parallel edge multiplicity remark (`main.tex:453`): between any pair of vertices `x, y`, the
greedy multigraph certificate retains at most `f + 1` parallel edges. -/
theorem ftGreedyMultigraphMFDCertificate_multiplicity_le {G : Graph α β} {f : ℕ} {edges : List β}
    (hnodup : edges.Nodup) (hedges : ∀ e, e ∈ edges ↔ e ∈ E(G)) (x y : α) :
    {e : β | (ftGreedyMultigraphMFDCertificate G f edges).IsLink e x y}.encard ≤ f + 1 := by
  classical
  let H := ftGreedyMultigraphMFDCertificate G f edges
  have hsub : ∀ e ∈ edges, e ∈ E(G) := fun e he ↦ (hedges e).mp he
  have hH_span : H ≤s G := ftGreedyMultigraphMFDCertificate_isSpanning G f edges
  let S : Set β := {e : β | H.IsLink e x y}
  have hS_fin : S.Finite := by
    have hS_sub : S ⊆ {e : β | e ∈ edges} :=
      fun e he ↦ (hedges e).mpr (hH_span.le.edgeSet_mono he.edge_mem)
    exact edges.finite_toSet.subset hS_sub
  by_contra hgt
  push Not at hgt
  -- Pick the latest index `i` in `edges` among edges in `S`.
  let I : Finset (Fin edges.length) := Finset.univ.filter (fun i ↦ edges[i] ∈ S)
  have hI_card : f + 1 < I.card := by
    have himg : (fun i : Fin edges.length ↦ edges[i]) '' (I : Set (Fin edges.length)) = S := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro heS
        obtain ⟨idx, hlen, hval⟩ := List.mem_iff_getElem.mp
          ((hedges e).mpr (hH_span.le.edgeSet_mono heS.edge_mem))
        exact ⟨⟨idx, hlen⟩, hval.symm ▸ heS, hval⟩
    have hinj : Set.InjOn (fun i : Fin edges.length ↦ edges[i]) (I : Set (Fin edges.length)) := by
      intro i _ j _ hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)
    have henc : (I.card : ℕ∞) = S.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← himg, hinj.encard_image]
    have hgt' : ((f + 1 : ℕ) : ℕ∞) < (I.card : ℕ∞) := by
      rw [henc]
      simpa [Nat.cast_add, Nat.cast_one] using hgt
    exact Nat.cast_lt.mp hgt'
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  let imax : Fin edges.length := I.max' hI_ne
  have himax_S : edges[imax] ∈ S := (Finset.mem_filter.mp (I.max'_mem hI_ne)).2
  have hcond := multigraphGreedyAddCondition_iff.mp
    ((mem_edgeSet_mgCert_iff hnodup hsub imax).mp himax_S.edge_mem)
  obtain ⟨a, b, F, hab, hdegF, hnotdmg, hdisc⟩ := hcond
  have hlink_imax : G.IsLink edges[imax] x y := hH_span.le.isLink_mono himax_S
  have hxy_surv : x ∉ F.verts ∧ y ∉ F.verts ∧ edges[imax] ∉ F.edges :=
    (not_multigraphDamagesEdge_of_isLink hlink_imax).mp hnotdmg
  have hdisc_xy : ¬ (deleteMultigraphFault (mgPrefix G f edges imax.1) F).Reachable x y := by
    rcases hlink_imax.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisc
    · exact fun h ↦ hdisc h.symm
  -- Every earlier edge in `S` (there are at least `f + 1` of them) must be damaged by `F`.
  have hsub_dmg : (fun j : Fin edges.length ↦ edges[j]) '' ((I.erase imax : Finset _) : Set _) ⊆
      multigraphDamagedEdges G x F := by
    rintro _ ⟨j, hj, rfl⟩
    have hj_mem : j ∈ I.erase imax := Finset.mem_coe.mp hj
    have hj_ne : j ≠ imax := (Finset.mem_erase.mp hj_mem).1
    have hj_I : j ∈ I := (Finset.mem_erase.mp hj_mem).2
    have hj_S : edges[j] ∈ S := (Finset.mem_filter.mp hj_I).2
    have hj_lt : j.1 < imax.1 :=
      lt_of_le_of_ne (I.le_max' j hj_I) (Fin.val_ne_of_ne hj_ne)
    have hj_take : edges[j] ∈ edges.take imax.1 := by
      rw [List.mem_iff_getElem]
      exact ⟨j.1, by simp [hj_lt], by simp⟩
    have hj_pref : (mgPrefix G f edges imax.1).IsLink edges[j] x y := by
      rw [mgPrefix_eq_restrict hnodup hsub imax.1, multigraphPrefix_isLink]
      exact ⟨hj_take, hj_S⟩
    rw [mem_multigraphDamagedEdges_iff]
    refine ⟨(hH_span.le.isLink_mono hj_S).inc_left, ?_⟩
    by_contra hsurv
    have h1 := (not_multigraphDamagesEdge_of_isLink (hH_span.le.isLink_mono hj_S)).mp hsurv
    have hdel : (deleteMultigraphFault (mgPrefix G f edges imax.1) F).IsLink edges[j] x y :=
      deleteMultigraphFault_isLink.mpr ⟨hj_pref, h1⟩
    exact hdisc_xy hdel.reachable
  have hinj_erase : Set.InjOn (fun j : Fin edges.length ↦ edges[j])
      ((I.erase imax : Finset (Fin edges.length)) : Set (Fin edges.length)) := fun i _ j _ hEq ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)
  rw [hasBoundedMultigraphFaultDegree_iff] at hdegF
  have hcard_dmg : ((I.erase imax).card : ℕ∞) ≤ (f : ℕ∞) := by
    calc
      ((I.erase imax).card : ℕ∞)
        = ((I.erase imax : Finset (Fin edges.length)) : Set (Fin edges.length)).encard :=
          (Set.encard_coe_eq_coe_finsetCard _).symm
      _ = ((fun j : Fin edges.length ↦ edges[j]) ''
            ((I.erase imax : Finset (Fin edges.length)) : Set (Fin edges.length))).encard :=
          (hinj_erase.encard_image).symm
      _ ≤ (multigraphDamagedEdges G x F).encard := Set.encard_le_encard hsub_dmg
      _ ≤ (f : ℕ∞) := hdegF x hlink_imax.left_mem hxy_surv.1
  have hnat_dmg : (I.erase imax).card ≤ f := Nat.cast_le.mp hcard_dmg
  have herase_card : (I.erase imax).card = I.card - 1 :=
    Finset.card_erase_of_mem (I.max'_mem hI_ne)
  omega

private theorem mg_filter_take_index {γ : Type*} (p : γ → Bool) (l : List γ)
    {k : ℕ} (hk : k < (l.filter p).length) :
    ∃ (i : Fin l.length),
      l[i] = (l.filter p)[k] ∧
      ∀ b ∈ (l.filter p).take k, b ∈ l.take i.1 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases hpa : p a with
    | false =>
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      obtain ⟨i, hi_eq, hi_take⟩ := ih hk
      exact ⟨i.succ, hi_eq, fun b hb ↦ List.mem_cons_of_mem a (hi_take b hb)⟩
    | true =>
      simp only [List.filter_cons, hpa, ↓reduceIte] at hk ⊢
      cases k with
      | zero => refine ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, by simp⟩
      | succ k' =>
        have hk' : k' < (rest.filter p).length := by simpa using hk
        obtain ⟨i, hi_eq, hi_take⟩ := ih hk'
        refine ⟨i.succ, hi_eq, fun b hb ↦ ?_⟩
        simp only [List.take_succ_cons, List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hi_take b hb')

/-- The greedy multigraph certificate admits an `f`-MFD multigraph blocking set. -/
theorem ftGreedyMultigraphMFDCertificate_has_mfdBlockingSet {G : Graph α β} {f : ℕ}
    {edges : List β} (hnodup : edges.Nodup) (hedges : ∀ e, e ∈ edges ↔ e ∈ E(G)) :
    ∃ B : MultigraphBlockingSet (ftGreedyMultigraphMFDCertificate G f edges), B.IsMFD f := by
  classical
  let H := ftGreedyMultigraphMFDCertificate G f edges
  have hsub : ∀ e ∈ edges, e ∈ E(G) := fun e he ↦ (hedges e).mp he
  have hH_span : H ≤s G := ftGreedyMultigraphMFDCertificate_isSpanning G f edges
  let pred : β → Bool := fun e ↦ decide (e ∈ E(H))
  let kept : List β := edges.filter pred
  have hkept_nodup : kept.Nodup := hnodup.filter pred
  have hkept_eq : ∀ e, e ∈ kept ↔ e ∈ E(H) := by
    intro e
    simp only [kept, List.mem_filter, pred, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hedges e).mpr (hH_span.le.edgeSet_mono h), h⟩⟩
  have hidx : ∀ k : Fin kept.length,
      ∃ i : Fin edges.length, edges[i] = kept[k] ∧
        multigraphPrefix H kept k.1 = mgPrefix G f edges i.1 := by
    intro k
    have hk_filt : k.1 < (edges.filter pred).length := k.2
    obtain ⟨i, hi_eq, hi_take⟩ := mg_filter_take_index pred edges hk_filt
    refine ⟨i, hi_eq, ?_⟩
    rw [mgPrefix_eq_restrict hnodup hsub i.1]
    refine Graph.ext (by rw [vertexSet_multigraphPrefix, vertexSet_multigraphPrefix]) ?_
    intro e x y
    simp only [multigraphPrefix_isLink]
    constructor
    · rintro ⟨htake_k, hHxy⟩
      exact ⟨hi_take e htake_k, hHxy⟩
    · rintro ⟨htake_i, hHxy⟩
      refine ⟨?_, hHxy⟩
      have he_kept : e ∈ kept := (hkept_eq e).mpr hHxy.edge_mem
      obtain ⟨jidx, hjlen, hj_val⟩ := List.mem_iff_getElem.mp he_kept
      let j : Fin kept.length := ⟨jidx, hjlen⟩
      obtain ⟨i', hi'_eq, hi'_take⟩ := mg_filter_take_index pred edges j.2
      obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp htake_i
      rw [List.length_take] at hm
      have hm_lt_i : m < i.1 := (Nat.lt_min.mp hm).1
      have hm_lt_len : m < edges.length := (Nat.lt_min.mp hm).2
      have hm_val : edges[m]'hm_lt_len = e := by simpa using hm_eq
      have hi'_val : edges[i'] = e := hi'_eq.trans hj_val
      have hi'_eq_m : i'.1 = m :=
        (List.Nodup.getElem_inj_iff hnodup).mp (hi'_val.trans hm_val.symm)
      have hj_lt_k : j.1 < k.1 := by
        by_contra hnot_lt
        have hk_le_j : k.1 ≤ j.1 := Nat.le_of_not_lt hnot_lt
        rcases Nat.eq_or_lt_of_le hk_le_j with hkj | hkj_lt
        · have heq_k : kept[k] = e := by
            have h1 : kept[k.1] = kept[j.1] := by congr 1
            exact h1.trans hj_val
          have hik : i.1 = m :=
            (List.Nodup.getElem_inj_iff hnodup).mp ((hi_eq.trans heq_k).trans hm_val.symm)
          omega
        · have hk_take_j : kept[k] ∈ (edges.filter pred).take j.1 := by
            rw [List.mem_iff_getElem]
            exact ⟨k.1, by simp [hkj_lt, hk_filt], by simp [kept]⟩
          have hk_take_i' : kept[k] ∈ edges.take i'.1 := hi'_take kept[k] hk_take_j
          have hi_kept : edges[i] = kept[k] := hi_eq
          rw [hi'_eq_m, ← hi_kept] at hk_take_i'
          obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hk_take_i'
          rw [List.length_take] at hr
          have hr_lt_m : r < m := (Nat.lt_min.mp hr).1
          have hr_lt_len : r < edges.length := (Nat.lt_min.mp hr).2
          have hr_val : edges[r]'hr_lt_len = edges[i.1] := by simpa using hr_eq
          have hr_eq_i : r = i.1 := (List.Nodup.getElem_inj_iff hnodup).mp hr_val
          omega
      rw [List.mem_iff_getElem]
      exact ⟨j.1, by simp [hj_lt_k], by simpa using hj_val⟩
  have hcond_each : ∀ k : Fin kept.length,
      ∃ F : MultigraphFault α β,
        hasBoundedMultigraphFaultDegree G F f ∧
        ¬ multigraphDamagesEdge H F kept[k] ∧
        ∀ x y : α, H.IsLink kept[k] x y →
          ¬ (deleteMultigraphFault (multigraphPrefix H kept k.1) F).Reachable x y := by
    intro k
    obtain ⟨i, hi_eq, hpref_eq⟩ := hidx k
    have hmem_H : edges[i] ∈ E(H) := by
      rw [hi_eq]
      exact (hkept_eq _).mp (List.getElem_mem k.2)
    have hadd := multigraphGreedyAddCondition_iff.mp
      ((mem_edgeSet_mgCert_iff hnodup hsub i).mp hmem_H)
    obtain ⟨x₀, y₀, F, hxy₀, hdegF, hnotdmg, hdisc⟩ := hadd
    obtain ⟨x₁, y₁, hxy₁⟩ :=
      Graph.exists_isLink_of_mem_edgeSet ((hkept_eq _).mp (List.getElem_mem k.2))
    have hxy₁' : H.IsLink kept[k] x₁ y₁ := hxy₁
    have hnotdmgH : ¬ multigraphDamagesEdge H F kept[k] := by
      rw [not_multigraphDamagesEdge_of_isLink hxy₁']
      have hlinkG : G.IsLink edges[i] x₁ y₁ := hi_eq.symm ▸ hH_span.le.isLink_mono hxy₁'
      simpa only [hi_eq] using (not_multigraphDamagesEdge_of_isLink hlinkG).mp hnotdmg
    refine ⟨F, hdegF, hnotdmgH, fun x y hxy hreach ↦ ?_⟩
    rw [hpref_eq] at hreach
    have hxyG : G.IsLink edges[i] x y := hi_eq.symm ▸ hH_span.le.isLink_mono hxy
    rcases hxyG.eq_and_eq_or_eq_and_eq hxy₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisc hreach
    · exact hdisc hreach.symm
  let Fchoice : Fin kept.length → MultigraphFault α β := fun k ↦ (hcond_each k).choose
  refine ⟨{
    edges := kept
    edges_nodup := hkept_nodup
    edges_eq := hkept_eq
    fault := Fchoice
    not_damages := fun k ↦ (hcond_each k).choose_spec.2.1
    disconnected := fun k x y hxy ↦ (hcond_each k).choose_spec.2.2 x y hxy
  }, ?_⟩
  rw [MultigraphBlockingSet.isMFD_iff]
  intro k
  exact ((hcond_each k).choose_spec.1).anti_graph hH_span.le

/-- Correctness of the greedy MFD algorithm on multigraphs. -/
theorem isMultigraphMFDCertificate_ftGreedy {G : Graph α β} {f : ℕ} {edges : List β}
    (hnodup : edges.Nodup) (hedges : ∀ e, e ∈ edges ↔ e ∈ E(G)) :
    IsMultigraphMFDCertificate G (ftGreedyMultigraphMFDCertificate G f edges) f := by
  let H := ftGreedyMultigraphMFDCertificate G f edges
  have hsub : ∀ e ∈ edges, e ∈ E(G) := fun e he ↦ (hedges e).mp he
  have hH_span : H ≤s G := ftGreedyMultigraphMFDCertificate_isSpanning G f edges
  rw [isMultigraphMFDCertificate_iff]
  refine ⟨hH_span, fun F hF u v ↦ ?_⟩
  refine ⟨graph_reachable_mono (deleteMultigraphFault_mono_graph hH_span.le F), fun hreach ↦ ?_⟩
  obtain ⟨huV, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  clear hreach
  induction p with
  | @nil w =>
    have hwH : w ∈ V(deleteMultigraphFault H F) := by
      rw [vertexSet_deleteMultigraphFault, hH_span.vertexSet_eq]
      rwa [vertexSet_deleteMultigraphFault] at huV
    exact Graph.Reachable.refl hwH
  | @cons x y z e hxy rest ih =>
    rw [deleteMultigraphFault_isLink] at hxy
    have hrest : (deleteMultigraphFault H F).Reachable y z :=
      ih (by
        rw [vertexSet_deleteMultigraphFault]
        exact ⟨hxy.1.right_mem, hxy.2.2.1⟩)
    have hstep : (deleteMultigraphFault H F).Reachable x y := by
      by_cases heH : e ∈ E(H)
      · have hHlink : H.IsLink e x y := by
          obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet heH
          exact hab.isLink_iff.mpr ((hH_span.le.isLink_mono hab).eq_and_eq_or_eq_and_eq hxy.1)
        exact (deleteMultigraphFault_isLink.mpr ⟨hHlink, hxy.2⟩).reachable
      · obtain ⟨iidx, hilen, hi_val⟩ := List.mem_iff_getElem.mp ((hedges e).mpr hxy.1.edge_mem)
        let i : Fin edges.length := ⟨iidx, hilen⟩
        have hi_eq : edges[i] = e := hi_val
        have hnotAdd : ¬ MultigraphGreedyAddCondition G (mgPrefix G f edges i.1) f edges[i] :=
          mt (mem_edgeSet_mgCert_iff hnodup hsub i).mpr (hi_eq.symm ▸ heH)
        have hnotdmg : ¬ multigraphDamagesEdge G F edges[i] := by
          rw [hi_eq, not_multigraphDamagesEdge_of_isLink hxy.1]
          exact hxy.2
        by_contra hnotReach
        apply hnotAdd
        rw [multigraphGreedyAddCondition_iff]
        refine ⟨x, y, F, hi_eq.symm ▸ hxy.1, hF, hnotdmg, fun hreach' ↦ ?_⟩
        exact hnotReach (graph_reachable_mono
          (deleteMultigraphFault_mono_graph (mgPrefix_le_cert G f edges i.1) F) hreach')
    exact hstep.trans hrest

/-! ### Multigraph upper bound (Theorem 3.1, upper bound, `main.tex:457-459`) -/

/-- Upper bound of the multigraph theorem (`main.tex:457-459`): any finite `n`-vertex multigraph
admits a loopless `f`-MFD connectivity certificate with at most `(f + 1) * n * log₂ n` edges. -/
theorem exists_multigraph_mfdCertificate_card_le_succ (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (f : ℕ) :
    ∃ H : Graph α β,
      IsMultigraphMFDCertificate G H f ∧ H.Loopless ∧
      (Nat.card E(H) : ℝ) ≤
        (f + 1 : ℝ) * (Nat.card V(G) : ℝ) * Real.logb 2 (Nat.card V(G) : ℝ) := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let edges : List β := (Finset.univ : Finset E(G)).toList.map Subtype.val
  have hnodup : edges.Nodup :=
    (Finset.nodup_toList _).map Subtype.val_injective
  have hedges : ∀ e, e ∈ edges ↔ e ∈ E(G) := by
    intro e
    simp only [edges, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun h ↦ ⟨⟨e, h⟩, rfl⟩⟩
  let H := ftGreedyMultigraphMFDCertificate G f edges
  have hcert : IsMultigraphMFDCertificate G H f := isMultigraphMFDCertificate_ftGreedy hnodup hedges
  have hloop : H.Loopless := ftGreedyMultigraphMFDCertificate_loopless hnodup hedges
  obtain ⟨B, hB⟩ := ftGreedyMultigraphMFDCertificate_has_mfdBlockingSet (f := f) hnodup hedges
  have hH_span : H ≤s G := ftGreedyMultigraphMFDCertificate_isSpanning G f edges
  have hFinVH : Finite V(H) := by
    rw [hH_span.vertexSet_eq]
    exact ‹Finite V(G)›
  have hFinEH : E(H).Finite := (Set.toFinite E(G)).subset hH_span.le.edgeSet_mono
  let _ : Fintype E(H) := hFinEH.fintype
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  obtain ⟨o, ho⟩ := exists_orientation_outdegree_le_loopless H B hB
  have hVcard : Nat.card V(H) = Nat.card V(G) := by rw [hH_span.vertexSet_eq]
  have hsum : (Nat.card E(H) : ℝ) = ∑ v : V(H), (o.outdegree v : ℝ) := by
    rw [Nat.card_eq_fintype_card, ← o.sum_outdegree, Nat.cast_sum]
  refine ⟨H, hcert, hloop, ?_⟩
  rw [hsum]
  calc
    ∑ v : V(H), (o.outdegree v : ℝ)
      ≤ ∑ _v : V(H), ((f + 1 : ℝ) * Real.logb 2 (Nat.card V(H) : ℝ)) :=
        Finset.sum_le_sum fun v _ ↦ ho v
    _ = (Fintype.card V(H) : ℝ) * ((f + 1 : ℝ) * Real.logb 2 (Nat.card V(H) : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (f + 1 : ℝ) * (Nat.card V(G) : ℝ) * Real.logb 2 (Nat.card V(G) : ℝ) := by
        rw [← Nat.card_eq_fintype_card, hVcard]
        ring

/-- Upper bound of the multigraph theorem (`main.tex:457-459`) for `f ≥ 1`: every finite `n`-vertex
multigraph admits an `f`-MFD certificate with at most `2 * f * n * log₂ n` edges. -/
theorem exists_multigraph_mfdCertificate_card_le (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {f : ℕ} (hf : 1 ≤ f) :
    ∃ H : Graph α β,
      IsMultigraphMFDCertificate G H f ∧ H.Loopless ∧
      (Nat.card E(H) : ℝ) ≤
        2 * (f : ℝ) * (Nat.card V(G) : ℝ) * Real.logb 2 (Nat.card V(G) : ℝ) := by
  obtain ⟨H, hcert, hloop, hcard⟩ := exists_multigraph_mfdCertificate_card_le_succ G f
  refine ⟨H, hcert, hloop, hcard.trans ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.card V(G)) with h0 | hpos
  · simp [h0]
  · have hlog_nonneg : 0 ≤ Real.logb 2 (Nat.card V(G) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
    have hf1 : (f + 1 : ℝ) ≤ 2 * (f : ℝ) := by
      have : (1 : ℝ) ≤ f := by exact_mod_cast hf
      linarith
    have hV_nonneg : (0 : ℝ) ≤ Nat.card V(G) := Nat.cast_nonneg _
    nlinarith

/-! ### Multigraph hypercube lower bound (`main.tex:455-459`) -/

private noncomputable def hypercubeEmbed (n : ℕ) (hn : 2 ≤ n) :
    (Fin (Nat.log 2 n) → Bool) ↪ Fin n :=
  (Fintype.equivFin (Fin (Nat.log 2 n) → Bool)).toEmbedding.trans
    (Fin.castLEEmb (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.pow_log_le_self 2 (by omega)))

/-- The embedded `d`-dimensional hypercube on `Fin n` (with `d = ⌊log₂ n⌋` for `n ≥ 2`, and the
empty graph for `n < 2`), built directly on `SimpleGraph.hypercubeGraph` from `PaperLib`. -/
@[nolint defsWithUnderscore]
noncomputable def paddedHypercube (n : ℕ) : SimpleGraph (Fin n) :=
  if hn : 2 ≤ n then
    { Adj := fun u v ↦
        ∃ x y : Fin (Nat.log 2 n) → Bool,
          hypercubeEmbed n hn x = u ∧ hypercubeEmbed n hn y = v ∧
          (SimpleGraph.hypercubeGraph (Nat.log 2 n)).Adj x y
      symm := ⟨fun _ _ ⟨x, y, hx, hy, hadj⟩ ↦ ⟨y, x, hy, hx, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hx, hy, hadj⟩ ↦
        hadj.ne ((hypercubeEmbed n hn).injective (hx.trans hy.symm))⟩ }
  else ⊥

/-- The multigraph obtained from the `⌊log₂ n⌋`-dimensional hypercube on `Fin n` by replacing each
edge with `f` parallel edges (`main.tex:455`). -/
@[nolint defsWithUnderscore]
noncomputable def multigraphHypercube (n f : ℕ) : Graph (Fin n) (Sym2 (Fin n) × Fin f) where
  vertexSet := Set.univ
  IsLink e u v := e.1 = s(u, v) ∧ (paddedHypercube n).Adj u v
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨by simpa [Sym2.eq_swap] using h.1, h.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have hEq := h₁.1.symm.trans h₂.1
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

theorem multigraphHypercube_vertexSet (n f : ℕ) :
    V(multigraphHypercube n f) = Set.univ := by rfl

theorem multigraphHypercube_loopless (n f : ℕ) :
    (multigraphHypercube n f).Loopless := by
  refine ⟨fun e x hloop ↦ ?_⟩
  exact (paddedHypercube n).loopless.irrefl x hloop.2

private theorem paddedHypercube_adj_iff {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (paddedHypercube n).Adj u v ↔
      ∃ x y : Fin (Nat.log 2 n) → Bool,
        hypercubeEmbed n hn x = u ∧ hypercubeEmbed n hn y = v ∧
        (SimpleGraph.hypercubeGraph (Nat.log 2 n)).Adj x y := by
  simp only [paddedHypercube, hn, ↓reduceDIte]

private theorem card_edgeFinset_paddedHypercube {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (paddedHypercube n).edgeSet = Nat.log 2 n * 2 ^ (Nat.log 2 n - 1) := by
  classical
  let d := Nat.log 2 n
  let emb := hypercubeEmbed n hn
  have hnc : Nat.card (paddedHypercube n).edgeSet = (paddedHypercube n).edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hnc]
  have hcard : (SimpleGraph.hypercubeGraph d).edgeFinset.card =
      (paddedHypercube n).edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map emb e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : (SimpleGraph.hypercubeGraph d).Adj x y := by
          simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
        have hadj : (paddedHypercube n).Adj (emb x) (emb y) :=
          (paddedHypercube_adj_iff hn).mpr ⟨x, y, rfl, rfl, hxy⟩
        have hmap : Sym2.map emb s(x, y) = s(emb x, emb y) := rfl
        rw [hmap, SimpleGraph.mem_edgeFinset]
        exact hadj
    · intro e₁ _ e₂ _ hEq
      exact Sym2.map.injective emb.injective hEq
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : (paddedHypercube n).Adj u v := by
          simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
        obtain ⟨x, y, hx, hy, hxy⟩ := (paddedHypercube_adj_iff hn).mp huv
        refine ⟨s(x, y), ?_, ?_⟩
        · simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hxy
        · change s(emb x, emb y) = s(u, v)
          rw [hx, hy]
  rw [← hcard, SimpleGraph.card_edgeFinset_hypercubeGraph]

/-- Exact edge count of `multigraphHypercube n f` for `n ≥ 2`: `f * ⌊log₂ n⌋ * 2^(⌊log₂ n⌋ - 1)`.
-/
theorem card_edgeSet_multigraphHypercube {n : ℕ} (hn : 2 ≤ n) (f : ℕ) :
    Nat.card E(multigraphHypercube n f) = f * (Nat.log 2 n * 2 ^ (Nat.log 2 n - 1)) := by
  classical
  have hEeq : E(multigraphHypercube n f) =
      (paddedHypercube n).edgeSet ×ˢ (Set.univ : Set (Fin f)) := by
    ext ⟨e, j⟩
    simp only [multigraphHypercube, Set.mem_prod, Set.mem_univ, and_true]
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · rintro ⟨a, b, hab, hadj⟩
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      · intro huv
        exact ⟨u, v, rfl, huv⟩
  rw [hEeq, Nat.card_coe_set_eq, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← Nat.card_coe_set_eq, card_edgeFinset_paddedHypercube hn, mul_comm]

/-- For `n ≥ 2`, `multigraphHypercube n f` admits no proper `f`-EFD connectivity certificate:
every `f`-EFD certificate `H` must keep all edges of `multigraphHypercube n f`. -/
theorem edgeSet_eq_of_isMultigraphEFDCertificate_multigraphHypercube {n f : ℕ} (hn : 2 ≤ n)
    {H : Graph (Fin n) (Sym2 (Fin n) × Fin f)}
    (hH : IsMultigraphEFDCertificate (multigraphHypercube n f) H f) :
    E(H) = E(multigraphHypercube n f) := by
  classical
  rw [isMultigraphEFDCertificate_iff] at hH
  let G := multigraphHypercube n f
  let d := Nat.log 2 n
  let emb := hypercubeEmbed n hn
  refine Set.Subset.antisymm hH.1.le.edgeSet_mono ?_
  intro e₀ he₀
  obtain ⟨u₀, v₀, hlink₀⟩ := Graph.exists_isLink_of_mem_edgeSet he₀
  have huv₀ : (paddedHypercube n).Adj u₀ v₀ := hlink₀.2
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := (paddedHypercube_adj_iff hn).mp huv₀
  obtain ⟨k, hxk, hother⟩ := (SimpleGraph.hypercubeGraph_adj).mp hxy₀
  -- Define the dimension-`k` cut `M_k` in `G` consisting of all `f` parallel copies of every edge
  -- crossing bit `k`.
  let Mk : Set (Sym2 (Fin n) × Fin f) :=
    {e ∈ E(G) | ∃ a b : Fin d → Bool, e.1 = s(emb a, emb b) ∧ a k ≠ b k}
  let F : Set (Sym2 (Fin n) × Fin f) := Mk \ {e₀}
  have he₀_Mk : e₀ ∈ Mk := ⟨he₀, x₀, y₀, by rw [hx₀, hy₀]; exact hlink₀.1, hxk⟩
  have hFG : F ⊆ E(G) := fun e he ↦ he.1.1
  -- Check that `F` has edge-faulty degree at most `f` at every vertex `w : Fin n`.
  have hFdeg : ∀ w ∈ V(G), {e ∈ F | G.Inc e w}.encard ≤ f := by
    intro w _
    by_cases hw : ∃ a : Fin d → Bool, emb a = w
    · obtain ⟨a, rfl⟩ := hw
      let a' : Fin d → Bool := Function.update a k (!a k)
      have hsub : {e ∈ F | G.Inc e (emb a)} ⊆
          Set.range (fun r : Fin f ↦ (s(emb a, emb a'), r)) := by
        rintro ⟨ep, r⟩ ⟨⟨⟨_, x, y, hep, hxy_k⟩, _⟩, ⟨z, hlink_z⟩⟩
        refine ⟨r, ?_⟩
        ext1
        · dsimp only
          have hpair : s(emb a, z) = s(emb x, emb y) := hlink_z.1.symm.trans hep
          have hadj_xy : (SimpleGraph.hypercubeGraph d).Adj x y := by
            have hadj_G : (paddedHypercube n).Adj (emb a) z := hlink_z.2
            obtain ⟨x₁, y₁, hx₁, hy₁, hxy₁⟩ := (paddedHypercube_adj_iff hn).mp hadj_G
            have hp2 : s(emb x₁, emb y₁) = s(emb x, emb y) := by
              rw [hx₁, hy₁]; exact hpair
            rw [Sym2.eq_iff] at hp2
            rcases hp2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← emb.injective h1, ← emb.injective h2]; exact hxy₁
            · rw [← emb.injective h1, ← emb.injective h2]; exact hxy₁.symm
          obtain ⟨j, hxj, hxj_other⟩ := (SimpleGraph.hypercubeGraph_adj).mp hadj_xy
          have hjk : j = k := by
            by_contra hne
            exact hxy_k (hxj_other k (Ne.symm hne))
          subst hjk
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨ha_x, hz_y⟩ | ⟨ha_y, hz_x⟩
          · have hax : a = x := emb.injective ha_x
            subst hax
            have hy_eq : y = a' := by
              funext t
              by_cases ht : t = j
              · subst ht
                simp only [a', Function.update_self]
                cases ha : a t <;> cases hy : y t <;> simp_all
              · simp only [a', Function.update_of_ne ht]
                exact (hxj_other t ht).symm
            rw [← hy_eq]
            exact hep.symm
          · have hay : a = y := emb.injective ha_y
            subst hay
            have hx_eq : x = a' := by
              funext t
              by_cases ht : t = j
              · subst ht
                simp only [a', Function.update_self]
                cases ha : a t <;> cases hx : x t <;> simp_all
              · simp only [a', Function.update_of_ne ht]
                exact hxj_other t ht
            rw [← hx_eq, Sym2.eq_swap]
            exact hep.symm
        · rfl
      calc
        {e ∈ F | G.Inc e (emb a)}.encard
          ≤ (Set.range (fun r : Fin f ↦ (s(emb a, emb a'), r))).encard :=
            Set.encard_le_encard hsub
        _ ≤ (Set.univ : Set (Fin f)).encard := by
            rw [← Set.image_univ]
            exact Set.encard_image_le _ _
        _ = (f : ℕ∞) := by
            rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    · have hempty : {e ∈ F | G.Inc e w} = ∅ := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro _ ⟨z, hlink⟩
        have hadj : (paddedHypercube n).Adj w z := hlink.2
        obtain ⟨a, _, ha, _, _⟩ := (paddedHypercube_adj_iff hn).mp hadj
        exact hw ⟨a, ha⟩
      simp [hempty]
  -- `u₀` and `v₀` are reachable in `G - F` via `e₀`.
  have hreachG : (G.deleteEdges F).Reachable u₀ v₀ := by
    have hlink_del : (G.deleteEdges F).IsLink e₀ u₀ v₀ := by
      rw [Graph.deleteEdges_isLink]
      exact ⟨hlink₀, fun h ↦ h.2 rfl⟩
    exact hlink_del.reachable
  -- Suppose for contradiction `e₀ ∉ E(H)`. Then `H - F ≤ G - Mk`, preserving bit `k` along walks.
  by_contra he₀_notH
  have hreachH : (H.deleteEdges F).Reachable u₀ v₀ := (hH.2 F hFG hFdeg u₀ v₀).mpr hreachG
  have hle_cut : H.deleteEdges F ≤ G.deleteEdges Mk := by
    refine ⟨by simp [G, hH.1.vertexSet_eq], fun e a b hab ↦ ?_⟩
    rw [Graph.deleteEdges_isLink] at hab ⊢
    refine ⟨hH.1.le.isLink_mono hab.1, fun heMk ↦ ?_⟩
    by_cases hEq : e = e₀
    · exact he₀_notH (hEq ▸ hab.1.edge_mem)
    · exact hab.2 ⟨heMk, hEq⟩
  have hreach_cut : (G.deleteEdges Mk).Reachable (emb x₀) (emb y₀) := by
    rw [hx₀, hy₀]
    exact graph_reachable_mono hle_cut hreachH
  -- Any walk in `G - Mk` starting from `emb x₀` stays in `{emb a | a k = x₀ k}`.
  have hwalk_inv : ∀ {w₁ w₂ : Fin n} (p : (G.deleteEdges Mk).Walk w₁ w₂),
      ∀ a : Fin d → Bool, w₁ = emb a → ∃ b : Fin d → Bool, w₂ = emb b ∧ b k = a k := by
    intro w₁ w₂ p
    induction p with
    | nil => intro a ha; exact ⟨a, ha, rfl⟩
    | @cons w₁ w₂ w₃ e hlink rest ih =>
      intro a ha
      rw [Graph.deleteEdges_isLink] at hlink
      have hadj : (paddedHypercube n).Adj w₁ w₂ := hlink.1.2
      obtain ⟨x, y, hx, hy, _⟩ := (paddedHypercube_adj_iff hn).mp hadj
      have hax : x = a := emb.injective (hx.trans ha)
      subst hax
      have hsame_bit : x k = y k := by
        by_contra hdiff
        apply hlink.2
        refine ⟨hlink.1.edge_mem, x, y, ?_, hdiff⟩
        rw [hx, hy]
        exact hlink.1.1
      obtain ⟨b, hb, hbk⟩ := ih y hy.symm
      exact ⟨b, hb, hbk.trans hsame_bit.symm⟩
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach_cut
  obtain ⟨b, hb, hbk⟩ := hwalk_inv p x₀ rfl
  have hby : y₀ = b := emb.injective hb
  exact hxk (hby ▸ hbk.symm)

/-- Lower bound of the multigraph theorem (`main.tex:455-459`): for every `n ≥ 1` and `f : ℕ`,
there exists an `n`-vertex loopless finite multigraph `G*` whose every `f`-EFD (and hence every
`f`-MFD) connectivity certificate has at least `(1 / 8) * f * n * log₂ n` edges. -/
theorem exists_multigraph_efdCertificate_lower_bound {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    ∃ G : Graph (Fin n) (Sym2 (Fin n) × Fin f),
      V(G) = Set.univ ∧ G.Loopless ∧
      ∀ H : Graph (Fin n) (Sym2 (Fin n) × Fin f),
        IsMultigraphEFDCertificate G H f →
        (1 / 8 : ℝ) * (f : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ Nat.card E(H) := by
  refine ⟨multigraphHypercube n f, multigraphHypercube_vertexSet n f,
    multigraphHypercube_loopless n f, fun H hH ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · simp
  · have hn2 : 2 ≤ n := hgt
    rw [edgeSet_eq_of_isMultigraphEFDCertificate_multigraphHypercube hn2 hH,
      card_edgeSet_multigraphHypercube hn2 f]
    let d := Nat.log 2 n
    have hd1 : 1 ≤ d := by
      have h21 : 2 ^ 1 ≤ n := by omega
      exact Nat.le_log_of_pow_le (by norm_num) h21
    have hn_lt : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hn_ltR : (n : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by exact_mod_cast Nat.le_of_lt hn_lt
    have hpow_eq : (2 : ℝ) ^ (d + 1) = 4 * (2 : ℝ) ^ (d - 1) := by
      have hd_eq : d + 1 = (d - 1) + 2 := by omega
      rw [hd_eq, pow_add]
      ring
    have hn_bound : (n : ℝ) ≤ 4 * (2 : ℝ) ^ (d - 1) := hpow_eq ▸ hn_ltR
    have hlog_bound : Real.logb 2 (n : ℝ) ≤ 2 * (d : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by positivity
      calc
        Real.logb 2 (n : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (d + 1)) :=
            Real.logb_le_logb_of_le (by norm_num) hn_pos hn_ltR
        _ = ((d + 1 : ℕ) : ℝ) * Real.logb 2 2 := Real.logb_pow 2 2 (d + 1)
        _ = (d : ℝ) + 1 := by rw [Real.logb_self_eq_one (by norm_num)]; push_cast; ring
        _ ≤ 2 * (d : ℝ) := by
            have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
            linarith
    have hf_nonneg : (0 : ℝ) ≤ f := Nat.cast_nonneg _
    have hprod : (n : ℝ) * Real.logb 2 (n : ℝ) ≤ 8 * ((d : ℝ) * (2 : ℝ) ^ (d - 1)) := by
      have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by positivity
      nlinarith
    have hcast : ((f * (d * 2 ^ (d - 1)) : ℕ) : ℝ) = (f : ℝ) * ((d : ℝ) * (2 : ℝ) ^ (d - 1)) := by
      push_cast; ring
    rw [hcast]
    nlinarith

/-- Theorem (`main.tex:457-459`): any finite `n`-vertex multigraph admits an `f`-MFD connectivity
certificate with `O(f n log n)` edges, and this bound is existentially tight (even for `f`-EFD
certificates). -/
theorem multigraph_mfdCertificate_tight :
    (∃ C : ℝ, 0 < C ∧
      ∀ (α : Type u) (β : Type v) (G : Graph α β) [Finite V(G)] [Finite E(G)] (f : ℕ), 1 ≤ f →
        ∃ H : Graph α β, IsMultigraphMFDCertificate G H f ∧
          (Nat.card E(H) : ℝ) ≤ C * (f : ℝ) * (Nat.card V(G) : ℝ) *
            Real.logb 2 (Nat.card V(G) : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ (n f : ℕ), 1 ≤ n → 1 ≤ f →
        ∃ G : Graph (Fin n) (Sym2 (Fin n) × Fin f),
          V(G) = Set.univ ∧ G.Loopless ∧
          ∀ H : Graph (Fin n) (Sym2 (Fin n) × Fin f),
            IsMultigraphMFDCertificate G H f →
            c * (f : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ Nat.card E(H)) := by
  refine ⟨⟨2, by norm_num, fun _ _ G _ _ f hf ↦ ?_⟩,
    ⟨1 / 8, by norm_num, fun n f hn hf ↦ ?_⟩⟩
  · obtain ⟨H, hcert, _, hcard⟩ := exists_multigraph_mfdCertificate_card_le G hf
    exact ⟨H, hcert, hcard⟩
  · obtain ⟨G, hV, hloop, hlb⟩ := exists_multigraph_efdCertificate_lower_bound hn f
    exact ⟨G, hV, hloop, fun H hH ↦ hlb H hH.isMultigraphEFDCertificate⟩

end Papers.arxiv_2411_11054
