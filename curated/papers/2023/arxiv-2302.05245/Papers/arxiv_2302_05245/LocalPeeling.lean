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

public import Papers.arxiv_2302_05245.LocalPeelingStep
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Vertex Local Peeling Convergence for Mixed Hash Hypergraphs

This module combines the local tree-survival locality theorem (`TreeSurvival`), short-path bounds
(`LocalStructure`), finite Inclusion–Exclusion and clean-hit fiber decomposition
(`LocalPeelingStep`), and multinomial-to-Poisson limits (`PeelabilityThreshold`) to prove
**multi-vertex recursive tree-survival convergence** (`tendsto_eventProb_forall_vertTreeSurv`):
for every fixed depth `r` and finite target size `s`, the probability that all `s` target vertices
survive `r` rounds of `VertTreeSurv` in `MixedHashMap V m₁ m₂ k₁ k₂` converges uniformly to
`(peelingSeq k₁ k₂ α lam r) ^ s`.

## Main results

- `Papers.arxiv_2302_05245.tendsto_eventProb_forall_vertTreeSurv`: uniform multi-vertex
  convergence of depth-`r` tree survival to `q_r ^ s`.
-/

public section

namespace Papers.arxiv_2302_05245

open Finset
open scoped BigOperators Nat

section FiberConditioning

private lemma prod_Icc_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Pull back a vertex path through injective vertex and edge embeddings. -/
private lemma hasVertexPath_of_mapVerts_mapEdges {V₁ V₂ E₁ E₂ : Type*}
    (φ : V₁ ↪ V₂) (ψ : E₁ ↪ E₂) (H : MultiHypergraph V₁ E₁) {r : ℕ} {u w : V₁}
    (hp : HasVertexPath (mapVerts φ (mapEdges ψ H)) r (φ u) (φ w)) :
    HasVertexPath H r u w := by
  induction r generalizing u with
  | zero => exact φ.injective hp
  | succ r ih =>
    rcases hp with h0 | ⟨e₂, he₂, x₂, hx₂, hrest⟩
    · exact Or.inl (ih h0)
    · have ⟨he₂_edges, hu₂⟩ := MultiHypergraph.mem_incEdges_iff.mp he₂
      rw [mapVerts_edges, mapEdges_edges, Finset.mem_map] at he₂_edges
      rcases he₂_edges with ⟨e₁, he₁, rfl⟩
      rw [mapVerts_inc, mapEdges_inc_apply, Finset.mem_map'] at hu₂
      rw [mapVerts_inc, mapEdges_inc_apply, Finset.mem_map] at hx₂
      rcases hx₂ with ⟨x₁, hx₁, rfl⟩
      exact Or.inr ⟨e₁, MultiHypergraph.mem_incEdges_iff.mpr ⟨he₁, hu₂⟩, x₁, hx₁, ih hrest⟩

/-- Conditioning identity for an event `A` whose fiber `{ω // A ω}` is equivalent to `Ω'`. -/
private lemma eventProb_and_eq_mul_fiber {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (A P : Ω → Prop) (e : {ω : Ω // A ω} ≃ Ω') :
    eventProb (fun ω => A ω ∧ P ω) =
      eventProb A * eventProb (fun x : Ω' => P (e.symm x).1) := by
  classical
  rw [eventProb_eq_card_div, eventProb_eq_card_div, eventProb_eq_card_div]
  have hcardA : #(Finset.univ.filter A) = Fintype.card Ω' := by
    rw [← Fintype.card_subtype, Fintype.card_congr e]
  have hcardAP : #(Finset.univ.filter fun ω => A ω ∧ P ω) =
      #(Finset.univ.filter fun x : Ω' => P (e.symm x).1) := by
    refine Finset.card_bij (fun ω hω => e ⟨ω, (Finset.mem_filter.mp hω).2.1⟩) ?_ ?_ ?_
    · intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using (Finset.mem_filter.mp hω).2.2
    · intro ω₁ hω₁ ω₂ hω₂ hEq
      exact congrArg Subtype.val (e.injective hEq)
    · intro x hx
      refine ⟨(e.symm x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm x).2,
        (Finset.mem_filter.mp hx).2⟩, ?_⟩
      simp
  rw [hcardA, hcardAP]
  by_cases h0 : Fintype.card Ω' = 0
  · have hfilt0 : #(Finset.univ.filter fun x : Ω' => P (e.symm x).1) = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.card_le_univ _).trans (by simp [h0]))
    simp [h0, hfilt0]
  · have hne : (Fintype.card Ω' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    field_simp [hne]

/-- Probability that a uniform function `child : ι → α` is not injective is at most
`|ι|^2 / |α|`. -/
private lemma eventProb_not_injective_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] :
    eventProb (fun f : ι → α => ¬ Function.Injective f) ≤
      ((Fintype.card ι : ℝ) ^ 2) / (Fintype.card α : ℝ) := by
  classical
  have hmono : eventProb (fun f : ι → α => ¬ Function.Injective f) ≤
      eventProb (fun f : ι → α => ∃ p : ι × ι, p.1 ≠ p.2 ∧ f p.1 = f p.2) := by
    refine eventProb_mono fun f hf => ?_
    unfold Function.Injective at hf
    push Not at hf
    rcases hf with ⟨a, b, hab, hne⟩
    exact ⟨(a, b), hne, hab⟩
  refine hmono.trans ((eventProb_exists_le _).trans ?_)
  have hterm : ∀ p : ι × ι,
      eventProb (fun f : ι → α => p.1 ≠ p.2 ∧ f p.1 = f p.2) ≤ 1 / (Fintype.card α : ℝ) := by
    intro ⟨a, b⟩
    by_cases hab : a = b
    · subst hab
      rw [eventProb_congr (Q := fun _ => False) (fun _ => by simp), eventProb_false]
      positivity
    · have hrew : eventProb (fun f : ι → α => a ≠ b ∧ f a = f b) =
          eventProb (fun f : ι → α => f a = f b) :=
        eventProb_congr fun f => by simp [hab]
      rw [hrew]
      have hcard : eventProb (fun f : ι → α => f a = f b) = 1 / (Fintype.card α : ℝ) := by
        rw [eventProb_eq_expect_boole,
          ← Fintype.expect_expect_update (F := fun f : ι → α => if f a = f b then (1 : ℝ) else 0) a]
        have hinner : ∀ f : ι → α,
            (𝔼 v : α, if Function.update f a v a = Function.update f a v b then (1 : ℝ) else 0) =
            1 / (Fintype.card α : ℝ) := by
          intro f
          have hcongr : ∀ v : α,
              (if Function.update f a v a = Function.update f a v b then (1 : ℝ) else 0) =
              if v = f b then (1 : ℝ) else 0 := by
            intro v
            rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]
          simp_rw [hcongr]
          rw [Fintype.expect_boole, Finset.nnratCast_dens]
          have hfilt : (Finset.univ.filter fun v : α => v = f b) = {f b} := by ext v; simp
          rw [hfilt, Finset.card_singleton, Nat.cast_one]
        simp_rw [hinner]
        exact Fintype.expect_const _
      exact hcard.le
  calc ∑ p : ι × ι, eventProb (fun f : ι → α => p.1 ≠ p.2 ∧ f p.1 = f p.2)
      ≤ ∑ _p : ι × ι, (1 / (Fintype.card α : ℝ)) := Finset.sum_le_sum fun p _ => hterm p
    _ = (Fintype.card (ι × ι) : ℝ) / (Fintype.card α : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    _ = (Fintype.card ι : ℝ) ^ 2 / (Fintype.card α : ℝ) := by
        rw [Fintype.card_prod, Nat.cast_mul, sq]

/-- **Deterministic one-step fiber reduction**: when `child` is injective and no two distinct child
vertices are joined by a path of length `≤ r` in the residual hypergraph `h'`, depth-`(r + 1)`
tree-survival of `w 0, ..., w (s - 1)` in the reconstructed hypergraph `h` is equivalent to the
one-step CNF of depth-`r` tree-survival of the children in `h'`. -/
private theorem vertTreeSurv_succ_iff_of_injective_noCrossPath {V : Type*} [Fintype V]
    [DecidableEq V] {s m₁ m₂ k₁ k₂ r : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (w : Fin s ↪ V)
    (a₁ : Fin m₁ → Option (Fin s)) (a₂ : Fin m₂ → Option (Fin s))
    (slot₁ : {e : Fin m₁ // (a₁ e).isSome} → Fin k₁)
    (slot₂ : {e : Fin m₂ // (a₂ e).isSome} → Fin k₂)
    (child : MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w)
    (h' : MixedHashMap (OutsideVerts w) (m₁ - ∑ i : Fin s, degVec a₁ i)
      (m₂ - ∑ i : Fin s, degVec a₂ i) k₁ k₂)
    (hno : ∀ c₁ c₂ : MixedChildIdx k₁ k₂ a₁ a₂, c₁ ≠ c₂ →
      ¬ HasVertexPath h'.toMultiHypergraph r (child c₁) (child c₂)) :
    (∀ i : Fin s,
      VertTreeSurv
        (((mixedFiberEquiv hk₁ hk₂ w a₁ a₂).symm (slot₁, slot₂, child, h')).1).toMultiHypergraph
        (r + 1) (w i)) ↔
      ∀ i : Fin s,
        (∃ e : {e : Fin m₁ // (a₁ e).isSome}, a₁ e.1 = some i ∧
          ∀ ℓ : Fin (k₁ - 1),
            VertTreeSurv h'.toMultiHypergraph r (child (Sum.inl (e, ℓ)))) ∨
        (∃ e : {e : Fin m₂ // (a₂ e).isSome}, a₂ e.1 = some i ∧
          ∀ ℓ : Fin (k₂ - 1),
            VertTreeSurv h'.toMultiHypergraph r (child (Sum.inr (e, ℓ)))) := by
  classical
  let h := ((mixedFiberEquiv hk₁ hk₂ w a₁ a₂).symm (slot₁, slot₂, child, h')).1
  have hmatches := ((mixedFiberEquiv hk₁ hk₂ w a₁ a₂).symm (slot₁, slot₂, child, h')).2
  rcases mixedFiberEquiv_symm_structure hk₁ hk₂ w a₁ a₂ slot₁ slot₂ child h' with
    ⟨hinc₁, hinc₂, ψ, hsub_H, hmiss₁_iff, hmiss₂_iff⟩
  let H := h.toMultiHypergraph
  let H' := h'.toMultiHypergraph
  let φ : OutsideVerts w ↪ V := Function.Embedding.subtype _
  let H'_emb := mapVerts φ (mapEdges ψ H')
  -- Helper: target index of any child index `c`.
  let childTarget : MixedChildIdx k₁ k₂ a₁ a₂ → Option (Fin s) := fun c =>
    match c with
    | Sum.inl (e, _) => a₁ e.1
    | Sum.inr (e, _) => a₂ e.1
  -- Key locality equivalence for any child `c` belonging to an edge that hits `w i`.
  have hchild_iff : ∀ (i : Fin s) (c : MixedChildIdx k₁ k₂ a₁ a₂),
      childTarget c = some i →
      (VertTreeSurv (H.induce (@Finset.erase V (Classical.decEq V) H.verts (w i))) r (child c).1 ↔
        VertTreeSurv H' r (child c)) := by
    intro i c hc_tgt
    let H₂ := H.induce (@Finset.erase V (Classical.decEq V) H.verts (w i))
    have hsub₂ : H'_emb.IsSubhypergraph H₂ := by
      refine MultiHypergraph.isSubhypergraph_induce_of_isSubhypergraph hsub_H ?_
      intro v hv
      rw [mapVerts_verts, Finset.mem_map] at hv
      rcases hv with ⟨u, _, rfl⟩
      rw [@Finset.mem_erase V (Classical.decEq V), MixedHashMap.toMultiHypergraph_verts]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hEq
      exact u.2 ((mem_targetSet_iff w u.1).mpr ⟨i, hEq.symm⟩)
    let badVerts : Finset V :=
      (Finset.univ.filter fun c' : MixedChildIdx k₁ k₂ a₁ a₂ => c' ≠ c).image
        (fun c' => (child c').1)
    have hu_verts : (child c).1 ∈ H'_emb.verts := by
      rw [mapVerts_verts, mapEdges_verts, MixedHashMap.toMultiHypergraph_verts]
      exact Finset.mem_map.mpr ⟨child c, Finset.mem_univ _, rfl⟩
    have hbdry : ∀ f ∈ H₂.edges, f ∉ H'_emb.edges →
        ∀ x ∈ H₂.inc f, x ∈ H'_emb.verts → x ∈ badVerts := by
      intro f hf₂ hfnot x hx_inc hx_verts
      have ⟨hf_edges, hf_sub⟩ := MultiHypergraph.mem_induce_edges_iff.mp hf₂
      have hx_H : x ∈ H.inc f := by rwa [MultiHypergraph.induce_inc_of_mem hf₂] at hx_inc
      have hx_not_W : x ∉ targetSet w := by
        rw [mapVerts_verts, Finset.mem_map] at hx_verts
        rcases hx_verts with ⟨u, _, rfl⟩
        exact u.2
      have hwi_not_f : w i ∉ H.inc f := by
        intro hmem
        have her := hf_sub hmem
        rw [@Finset.mem_erase V (Classical.decEq V)] at her
        exact her.1 rfl
      cases f with
      | inl e =>
        have ha_ne : a₁ e ≠ none := by
          intro hnone
          apply hfnot
          rw [mapVerts_edges]
          exact (hmiss₁_iff e).mpr hnone
        cases hval : a₁ e with
        | none => exact absurd hval ha_ne
        | some j =>
          have hji : j ≠ i := by
            intro hEq
            subst hEq
            exact hwi_not_f ((hinc₁ e j hval (w j)).mpr (Or.inl rfl))
          rcases (hinc₁ e j hval x).mp hx_H with rfl | ⟨ℓ, hℓ⟩
          · exact absurd ((mem_targetSet_iff w (w j)).mpr ⟨j, rfl⟩) hx_not_W
          · let c' : MixedChildIdx k₁ k₂ a₁ a₂ := Sum.inl (⟨e, by simp [hval]⟩, ℓ)
            have hc'_ne : c' ≠ c := by
              intro hEq
              have ht := congrArg childTarget hEq
              change a₁ e = childTarget c at ht
              rw [hval, hc_tgt] at ht
              exact hji (Option.some.inj ht)
            exact Finset.mem_image.mpr
              ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_ne⟩, hℓ⟩
      | inr e =>
        have ha_ne : a₂ e ≠ none := by
          intro hnone
          apply hfnot
          rw [mapVerts_edges]
          exact (hmiss₂_iff e).mpr hnone
        cases hval : a₂ e with
        | none => exact absurd hval ha_ne
        | some j =>
          have hji : j ≠ i := by
            intro hEq
            subst hEq
            exact hwi_not_f ((hinc₂ e j hval (w j)).mpr (Or.inl rfl))
          rcases (hinc₂ e j hval x).mp hx_H with rfl | ⟨ℓ, hℓ⟩
          · exact absurd ((mem_targetSet_iff w (w j)).mpr ⟨j, rfl⟩) hx_not_W
          · let c' : MixedChildIdx k₁ k₂ a₁ a₂ := Sum.inr (⟨e, by simp [hval]⟩, ℓ)
            have hc'_ne : c' ≠ c := by
              intro hEq
              have ht := congrArg childTarget hEq
              change a₂ e = childTarget c at ht
              rw [hval, hc_tgt] at ht
              exact hji (Option.some.inj ht)
            exact Finset.mem_image.mpr
              ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_ne⟩, hℓ⟩
    have hno_emb : ∀ v ∈ badVerts, ¬ HasVertexPath H'_emb r (child c).1 v := by
      intro v hv hp
      rcases Finset.mem_image.mp hv with ⟨c', hc', rfl⟩
      have hne : c' ≠ c := (Finset.mem_filter.mp hc').2
      exact hno c c' hne.symm (hasVertexPath_of_mapVerts_mapEdges φ ψ H' hp)
    have hloc := vertTreeSurv_iff_of_no_escape hsub₂ badVerts hu_verts hbdry hno_emb
    rw [hloc]
    exact (vertTreeSurv_mapVerts_iff φ (mapEdges ψ H') r (child c)).trans
      (vertTreeSurv_mapEdges_iff ψ H' r (child c))
  -- Now prove the outer equivalence vertex-by-vertex.
  refine forall_congr' fun i => ?_
  rw [vertTreeSurv_succ_iff]
  constructor
  · rintro ⟨f, hf, hall⟩
    have ⟨_, hwi_f⟩ := MultiHypergraph.mem_incEdges_iff.mp hf
    cases f with
    | inl e =>
      have ha_eq : a₁ e = some i := by
        have hm := hmatches.1 e
        cases hval : a₁ e with
        | none =>
          rw [hval] at hm
          rcases (h.mem_inc_inl_iff e (w i)).mp hwi_f with ⟨a, ha⟩
          exact absurd ((mem_targetSet_iff w (h.1 e a)).mpr ⟨i, ha.symm⟩) (hm a)
        | some j =>
          rcases (hinc₁ e j hval (w i)).mp hwi_f with hEq | ⟨ℓ, hℓ⟩
          · exact congrArg some (w.injective hEq).symm
          · exact absurd ((mem_targetSet_iff w _).mpr ⟨i, hℓ.symm⟩) (child _).2
      refine Or.inl ⟨⟨e, by simp [ha_eq]⟩, ha_eq, fun ℓ => ?_⟩
      let c : MixedChildIdx k₁ k₂ a₁ a₂ := Sum.inl (⟨e, by simp [ha_eq]⟩, ℓ)
      have hc_inc : (child c).1 ∈ H.inc (Sum.inl e) :=
        (hinc₁ e i ha_eq (child c).1).mpr (Or.inr ⟨ℓ, rfl⟩)
      have hc_ne : (child c).1 ≠ w i := fun hEq =>
        (child c).2 ((mem_targetSet_iff w _).mpr ⟨i, hEq.symm⟩)
      exact (hchild_iff i c ha_eq).mp (hall (child c).1 hc_inc hc_ne)
    | inr e =>
      have ha_eq : a₂ e = some i := by
        have hm := hmatches.2 e
        cases hval : a₂ e with
        | none =>
          rw [hval] at hm
          rcases (h.mem_inc_inr_iff e (w i)).mp hwi_f with ⟨a, ha⟩
          exact absurd ((mem_targetSet_iff w (h.2 e a)).mpr ⟨i, ha.symm⟩) (hm a)
        | some j =>
          rcases (hinc₂ e j hval (w i)).mp hwi_f with hEq | ⟨ℓ, hℓ⟩
          · exact congrArg some (w.injective hEq).symm
          · exact absurd ((mem_targetSet_iff w _).mpr ⟨i, hℓ.symm⟩) (child _).2
      refine Or.inr ⟨⟨e, by simp [ha_eq]⟩, ha_eq, fun ℓ => ?_⟩
      let c : MixedChildIdx k₁ k₂ a₁ a₂ := Sum.inr (⟨e, by simp [ha_eq]⟩, ℓ)
      have hc_inc : (child c).1 ∈ H.inc (Sum.inr e) :=
        (hinc₂ e i ha_eq (child c).1).mpr (Or.inr ⟨ℓ, rfl⟩)
      have hc_ne : (child c).1 ≠ w i := fun hEq =>
        (child c).2 ((mem_targetSet_iff w _).mpr ⟨i, hEq.symm⟩)
      exact (hchild_iff i c ha_eq).mp (hall (child c).1 hc_inc hc_ne)
  · rintro (⟨⟨e, he⟩, ha_eq, hall⟩ | ⟨⟨e, he⟩, ha_eq, hall⟩)
    · refine ⟨Sum.inl e, MultiHypergraph.mem_incEdges_iff.mpr
        ⟨by rw [MixedHashMap.toMultiHypergraph_edges]; exact Finset.mem_univ _,
         (hinc₁ e i ha_eq (w i)).mpr (Or.inl rfl)⟩, fun u hu hui => ?_⟩
      rcases (hinc₁ e i ha_eq u).mp hu with rfl | ⟨ℓ, rfl⟩
      · exact absurd rfl hui
      · exact (hchild_iff i (Sum.inl (⟨e, he⟩, ℓ)) ha_eq).mpr (hall ℓ)
    · refine ⟨Sum.inr e, MultiHypergraph.mem_incEdges_iff.mpr
        ⟨by rw [MixedHashMap.toMultiHypergraph_edges]; exact Finset.mem_univ _,
         (hinc₂ e i ha_eq (w i)).mpr (Or.inl rfl)⟩, fun u hu hui => ?_⟩
      rcases (hinc₂ e i ha_eq u).mp hu with rfl | ⟨ℓ, rfl⟩
      · exact absurd rfl hui
      · exact (hchild_iff i (Sum.inr (⟨e, he⟩, ℓ)) ha_eq).mpr (hall ℓ)

private lemma expect_const_of_nonempty {ι : Type*} [Fintype ι] (hne : Nonempty ι) (c : ℝ) :
    (𝔼 _ : ι, c) = c := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne')]

private lemma abs_expect_sub_le_of_nonempty {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    (f : ι → ℝ) (c : ℝ) :
    |(𝔼 x : ι, f x) - c| ≤ 𝔼 x : ι, |f x - c| := by
  have hsub : (𝔼 x : ι, f x) - c = 𝔼 x : ι, (f x - c) := by
    rw [Finset.expect_sub_distrib, expect_const_of_nonempty hne c]
  rw [hsub, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div]
  have hden : |(Fintype.card ι : ℝ)| = (Fintype.card ι : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [hden]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- Quantitative fiber-level survival approximation for a fixed clean-hit pair `(a₁, a₂)`. -/
private theorem abs_fiber_surv_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {s m₁ m₂ k₁ k₂ r : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (w : Fin s ↪ V)
    (hs : s < Fintype.card V)
    (a₁ : Fin m₁ → Option (Fin s)) (a₂ : Fin m₂ → Option (Fin s))
    (q ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hIH : ∀ (t : ℕ), t ≤ Fintype.card (MixedChildIdx k₁ k₂ a₁ a₂) →
      ∀ (w' : Fin t ↪ OutsideVerts w),
        |eventProb (fun h' : MixedHashMap (OutsideVerts w)
            (m₁ - ∑ i : Fin s, degVec a₁ i) (m₂ - ∑ i : Fin s, degVec a₂ i) k₁ k₂ =>
            ∀ j : Fin t, VertTreeSurv h'.toMultiHypergraph r (w' j)) -
          q ^ t| ≤ ε₀) :
    let L := Fintype.card (MixedChildIdx k₁ k₂ a₁ a₂)
    let G : ℝ := ∏ i : Fin s,
      (1 - (1 - q ^ (k₁ - 1)) ^ (degVec a₁ i) * (1 - q ^ (k₂ - 1)) ^ (degVec a₂ i))
    let pathB : ℝ := (1 / ((Fintype.card V - s : ℕ) : ℝ)) *
      ∑ t ∈ Finset.range r,
        ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * (t + 1)) *
          ((((m₁ - ∑ i : Fin s, degVec a₁ i) +
            (m₂ - ∑ i : Fin s, degVec a₂ i) : ℕ) : ℝ) / ((Fintype.card V - s : ℕ) : ℝ)) ^ (t + 1)
    |eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2 ∧
        ∀ i : Fin s, VertTreeSurv h.toMultiHypergraph (r + 1) (w i)) -
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2) * G| ≤
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2) *
        ((4 : ℝ) ^ L * ε₀ + (L : ℝ) ^ 2 * pathB +
          (L : ℝ) ^ 2 / ((Fintype.card V - s : ℕ) : ℝ)) := by
  classical
  intro L G pathB
  let D₁ := ∑ i : Fin s, degVec a₁ i
  let D₂ := ∑ i : Fin s, degVec a₂ i
  have hVout_pos : 0 < Fintype.card (OutsideVerts w) := by
    rw [card_outsideVerts]; omega
  have : Nonempty (OutsideVerts w) := Fintype.card_pos_iff.mp hVout_pos
  have hrew :
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2 ∧
        ∀ i : Fin s, VertTreeSurv h.toMultiHypergraph (r + 1) (w i)) =
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        (MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2) ∧
        ∀ i : Fin s, VertTreeSurv h.toMultiHypergraph (r + 1) (w i)) :=
    eventProb_congr fun _ => by simp [and_assoc]
  rw [hrew, eventProb_and_eq_mul_fiber _ _ (mixedFiberEquiv hk₁ hk₂ w a₁ a₂), ← mul_sub, abs_mul,
    abs_of_nonneg (eventProb_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (eventProb_nonneg _)
  -- Average over `slot₁`, `slot₂`, `child`.
  let P_fiber (q_f : ({e : Fin m₁ // (a₁ e).isSome} → Fin k₁) ×
      ({e : Fin m₂ // (a₂ e).isSome} → Fin k₂) ×
      (MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w) ×
      MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂) : Prop :=
    ∀ i : Fin s,
      VertTreeSurv (((mixedFiberEquiv hk₁ hk₂ w a₁ a₂).symm q_f).1).toMultiHypergraph (r + 1) (w i)
  let e_slot₁ := ({e : Fin m₁ // (a₁ e).isSome} → Fin k₁)
  let e_slot₂ := ({e : Fin m₂ // (a₂ e).isSome} → Fin k₂)
  have hG_bounds : 0 ≤ G ∧ G ≤ 1 := by
    have hfactor : ∀ i : Fin s,
        0 ≤ 1 - (1 - q ^ (k₁ - 1)) ^ (degVec a₁ i) * (1 - q ^ (k₂ - 1)) ^ (degVec a₂ i) ∧
        1 - (1 - q ^ (k₁ - 1)) ^ (degVec a₁ i) * (1 - q ^ (k₂ - 1)) ^ (degVec a₂ i) ≤ 1 := by
      intro i
      have h1 : 0 ≤ (1 - q ^ (k₁ - 1)) ^ (degVec a₁ i) :=
        pow_nonneg (by linarith [pow_le_one₀ hq0 hq1 (n := k₁ - 1)]) _
      have h2 : (1 - q ^ (k₁ - 1)) ^ (degVec a₁ i) ≤ 1 :=
        pow_le_one₀ (by linarith [pow_le_one₀ hq0 hq1 (n := k₁ - 1)])
          (by linarith [pow_nonneg hq0 (k₁ - 1)])
      have h3 : 0 ≤ (1 - q ^ (k₂ - 1)) ^ (degVec a₂ i) :=
        pow_nonneg (by linarith [pow_le_one₀ hq0 hq1 (n := k₂ - 1)]) _
      have h4 : (1 - q ^ (k₂ - 1)) ^ (degVec a₂ i) ≤ 1 :=
        pow_le_one₀ (by linarith [pow_le_one₀ hq0 hq1 (n := k₂ - 1)])
          (by linarith [pow_nonneg hq0 (k₂ - 1)])
      constructor <;> nlinarith
    exact ⟨Finset.prod_nonneg fun i _ => (hfactor i).1,
      prod_Icc_le_one Finset.univ _ (fun i _ => (hfactor i).1) (fun i _ => (hfactor i).2)⟩
  -- For fixed `slot₁, slot₂` and injective `child`, bound `|prob - G| ≤ 4^L * ε₀ + L^2 * pathB`.
  have hfixed_child : ∀ (slot₁ : e_slot₁) (slot₂ : e_slot₂)
      (child : MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w), Function.Injective child →
      |eventProb (fun h' => P_fiber (slot₁, slot₂, child, h')) - G| ≤
        (4 : ℝ) ^ L * ε₀ + (L : ℝ) ^ 2 * pathB := by
    intro slot₁ slot₂ child hinj
    let U := MixedChildIdx k₁ k₂ a₁ a₂
    let H₁ := {e : Fin m₁ // (a₁ e).isSome}
    let H₂ := {e : Fin m₂ // (a₂ e).isSome}
    let lbl₁ : H₁ → Fin s := fun e => (a₁ e.1).get e.2
    let lbl₂ : H₂ → Fin s := fun e => (a₂ e.1).get e.2
    have hlbl₁_iff : ∀ (e : H₁) (i : Fin s), lbl₁ e = i ↔ a₁ e.1 = some i := by
      intro ⟨e, he⟩ i
      cases hval : a₁ e with
      | none => rw [hval] at he; simp at he
      | some j => simp [lbl₁, hval]
    have hlbl₂_iff : ∀ (e : H₂) (i : Fin s), lbl₂ e = i ↔ a₂ e.1 = some i := by
      intro ⟨e, he⟩ i
      cases hval : a₂ e with
      | none => rw [hval] at he; simp at he
      | some j => simp [lbl₂, hval]
    let Φ : (U → Bool) → Prop := fun b =>
      ∀ i : Fin s,
        (∃ e : H₁, lbl₁ e = i ∧ ∀ ℓ : Fin (k₁ - 1), b (Sum.inl (e, ℓ)) = true) ∨
        (∃ e : H₂, lbl₂ e = i ∧ ∀ ℓ : Fin (k₂ - 1), b (Sum.inr (e, ℓ)) = true)
    let E_u (u : U) (h' : MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂) : Prop :=
      VertTreeSurv h'.toMultiHypergraph r (child u)
    let BadPath (h' : MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂) : Prop :=
      ∃ p : U × U, p.1 ≠ p.2 ∧ HasVertexPath h'.toMultiHypergraph r (child p.1) (child p.2)
    have hiff_off_bad : ∀ h', ¬ BadPath h' →
        (P_fiber (slot₁, slot₂, child, h') ↔
          ∃ b : U → Bool, Φ b ∧ ∀ u : U, E_u u h' ↔ b u = true) := by
      intro h' hnb
      have hno : ∀ c₁ c₂ : U, c₁ ≠ c₂ →
          ¬ HasVertexPath h'.toMultiHypergraph r (child c₁) (child c₂) := fun c₁ c₂ hne hp =>
        hnb ⟨(c₁, c₂), hne, hp⟩
      dsimp only [P_fiber]
      rw [vertTreeSurv_succ_iff_of_injective_noCrossPath hk₁ hk₂ w a₁ a₂ slot₁ slot₂ child h'
        hno]
      constructor
      · intro hsurv
        refine ⟨fun u => decide (E_u u h'), ?_, fun u => by simp⟩
        intro i
        rcases hsurv i with ⟨e, he, hall⟩ | ⟨e, he, hall⟩
        · exact Or.inl ⟨e, (hlbl₁_iff e i).mpr he, fun ℓ => by simpa [E_u] using hall ℓ⟩
        · exact Or.inr ⟨e, (hlbl₂_iff e i).mpr he, fun ℓ => by simpa [E_u] using hall ℓ⟩
      · rintro ⟨b, hΦ, hb⟩ i
        rcases hΦ i with ⟨e, he, hall⟩ | ⟨e, he, hall⟩
        · exact Or.inl ⟨e, (hlbl₁_iff e i).mp he, fun ℓ => (hb _).mpr (hall ℓ)⟩
        · exact Or.inr ⟨e, (hlbl₂_iff e i).mp he, fun ℓ => (hb _).mpr (hall ℓ)⟩
    have hbad_bound : eventProb BadPath ≤ (L : ℝ) ^ 2 * pathB := by
      refine (eventProb_exists_le _).trans ?_
      have hterm : ∀ p : U × U,
          eventProb (fun h' : MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂ =>
            p.1 ≠ p.2 ∧ HasVertexPath h'.toMultiHypergraph r (child p.1) (child p.2)) ≤ pathB := by
        intro ⟨c₁, c₂⟩
        by_cases hne : c₁ = c₂
        · subst hne
          rw [eventProb_congr (Q := fun _ => False) (fun _ => by simp), eventProb_false]
          positivity
        · have hrew : eventProb (fun h' : MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂ =>
              c₁ ≠ c₂ ∧ HasVertexPath h'.toMultiHypergraph r (child c₁) (child c₂)) =
            eventProb (fun h' : MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂ =>
              HasVertexPath h'.toMultiHypergraph r (child c₁) (child c₂)) :=
            eventProb_congr fun _ => by simp [hne]
          rw [hrew]
          have hbound := eventProb_hasVertexPath_le (V := OutsideVerts w)
            (m₁ - D₁) (m₂ - D₂) k₁ k₂ r (hinj.ne hne)
          rwa [card_outsideVerts] at hbound
      calc ∑ p : U × U, eventProb (fun h' : MixedHashMap (OutsideVerts w)
              (m₁ - D₁) (m₂ - D₂) k₁ k₂ =>
              p.1 ≠ p.2 ∧ HasVertexPath h'.toMultiHypergraph r (child p.1) (child p.2))
          ≤ ∑ _p : U × U, pathB := Finset.sum_le_sum fun p _ => hterm p
        _ = (Fintype.card (U × U) : ℝ) * pathB := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (L : ℝ) ^ 2 * pathB := by
            rw [Fintype.card_prod, Nat.cast_mul, sq]
    have hstep1 := (eventProb_abs_sub_le_of_iff_of_not hiff_off_bad).trans hbad_bound
    have hinter : ∀ T : Finset U,
        |eventProb (fun h' : MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂ =>
            ∀ u ∈ T, E_u u h') - q ^ #T| ≤ ε₀ := by
      intro T
      let eT : Fin #T ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
      let w' : Fin #T ↪ OutsideVerts w :=
        { toFun := fun j => child (eT j).1
          inj' := fun a b hEq => eT.injective (Subtype.ext (hinj hEq)) }
      have hcongr :
          eventProb (fun h' : MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂ =>
            ∀ u ∈ T, E_u u h') =
          eventProb (fun h' : MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂ =>
            ∀ j : Fin #T, VertTreeSurv h'.toMultiHypergraph r (w' j)) := by
        refine eventProb_congr fun h' => ⟨fun h j => h (eT j).1 (eT j).2, fun h u hu => ?_⟩
        dsimp only [E_u]
        have hval : w' (eT.symm ⟨u, hu⟩) = child u := by
          change child (eT (eT.symm ⟨u, hu⟩)).1 = child u
          rw [eT.apply_symm_apply]
        rw [← hval]
        exact h (eT.symm ⟨u, hu⟩)
      rw [hcongr]
      exact hIH #T (Finset.card_le_univ T) w'
    have hie := abs_eventProb_bool_pred_sub_le E_u q ε₀ hε₀ hinter Φ
    have hcnf : (∑ b : U → Bool, if Φ b then ∏ u : U, (if b u then q else 1 - q) else 0) = G := by
      rw [sum_bool_cnf_eq lbl₁ lbl₂ (k₁ - 1) (k₂ - 1) q]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hc₁ : #(Finset.univ.filter fun e : H₁ => lbl₁ e = i) = degVec a₁ i := by
        rw [degVec_eq_card]
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hlbl₁_iff e i).mp (Finset.mem_filter.mp he).2⟩
        · intro e₁ _ e₂ _ hEq; exact Subtype.ext hEq
        · intro e he
          have hval : a₁ e = some i := (Finset.mem_filter.mp he).2
          exact ⟨⟨e, by simp [hval]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlbl₁_iff _ i).mpr hval⟩, rfl⟩
      have hc₂ : #(Finset.univ.filter fun e : H₂ => lbl₂ e = i) = degVec a₂ i := by
        rw [degVec_eq_card]
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hlbl₂_iff e i).mp (Finset.mem_filter.mp he).2⟩
        · intro e₁ _ e₂ _ hEq; exact Subtype.ext hEq
        · intro e he
          have hval : a₂ e = some i := (Finset.mem_filter.mp he).2
          exact ⟨⟨e, by simp [hval]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlbl₂_iff _ i).mpr hval⟩, rfl⟩
      rw [hc₁, hc₂]
    rw [hcnf] at hie
    have htri : |eventProb (fun h' => P_fiber (slot₁, slot₂, child, h')) - G| ≤
        |eventProb (fun h' => P_fiber (slot₁, slot₂, child, h')) -
          eventProb (fun h' => ∃ b : U → Bool, Φ b ∧ ∀ u : U, E_u u h' ↔ b u = true)| +
        |eventProb (fun h' => ∃ b : U → Bool, Φ b ∧ ∀ u : U, E_u u h' ↔ b u = true) - G| :=
      abs_sub_le _ _ _
    linarith
  -- Now average over `slot₁`, `slot₂`, and `child`.
  have hslot_ne₁ : Nonempty e_slot₁ := ⟨fun _ => ⟨0, by omega⟩⟩
  have hslot_ne₂ : Nonempty e_slot₂ := ⟨fun _ => ⟨0, by omega⟩⟩
  have hchild_ne : Nonempty (MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w) :=
    ⟨fun _ => Classical.arbitrary _⟩
  have hpathB_nn : 0 ≤ pathB := by
    dsimp only [pathB]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  let errBound : ℝ := (4 : ℝ) ^ L * ε₀ + (L : ℝ) ^ 2 * pathB +
    (L : ℝ) ^ 2 / ((Fintype.card V - s : ℕ) : ℝ)
  have hstep_child : ∀ (slot₁ : e_slot₁) (slot₂ : e_slot₂),
      |(𝔼 child : MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w,
          eventProb (fun h' => P_fiber (slot₁, slot₂, child, h'))) - G| ≤ errBound := by
    intro slot₁ slot₂
    refine (abs_expect_sub_le_of_nonempty hchild_ne _ G).trans ?_
    have hpt : ∀ child : MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w,
        |eventProb (fun h' => P_fiber (slot₁, slot₂, child, h')) - G| ≤
        ((4 : ℝ) ^ L * ε₀ + (L : ℝ) ^ 2 * pathB) +
          if ¬ Function.Injective child then (1 : ℝ) else 0 := by
      intro child
      by_cases hinj : Function.Injective child
      · simp only [hinj, not_true_eq_false, ↓reduceIte, add_zero]
        exact hfixed_child slot₁ slot₂ child hinj
      · simp only [hinj, not_false_eq_true, ↓reduceIte]
        have hle1 : |eventProb (fun h' => P_fiber (slot₁, slot₂, child, h')) - G| ≤ 1 := by
          rw [abs_le]
          have hp0 := eventProb_nonneg (fun h' => P_fiber (slot₁, slot₂, child, h'))
          have hp1 := eventProb_le_one (fun h' => P_fiber (slot₁, slot₂, child, h'))
          constructor <;> linarith only [hp0, hp1, hG_bounds.1, hG_bounds.2]
        have hnn : 0 ≤ (4 : ℝ) ^ L * ε₀ + (L : ℝ) ^ 2 * pathB :=
          add_nonneg (mul_nonneg (pow_nonneg (by norm_num) L) hε₀)
            (mul_nonneg (sq_nonneg _) hpathB_nn)
        linarith only [hle1, hnn]
    have hmono : (𝔼 child : MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w,
          |eventProb (fun h' => P_fiber (slot₁, slot₂, child, h')) - G|) ≤
        𝔼 child : MixedChildIdx k₁ k₂ a₁ a₂ → OutsideVerts w,
          (((4 : ℝ) ^ L * ε₀ + (L : ℝ) ^ 2 * pathB) +
            if ¬ Function.Injective child then (1 : ℝ) else 0) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hpt c) (Nat.cast_nonneg _)
    rw [Finset.expect_add_distrib, expect_const_of_nonempty hchild_ne,
      ← eventProb_eq_expect_boole] at hmono
    have hcoll := eventProb_not_injective_le (ι := MixedChildIdx k₁ k₂ a₁ a₂) (α := OutsideVerts w)
    rw [card_outsideVerts] at hcoll
    dsimp only [errBound]
    linarith only [hmono, hcoll]
  rw [eventProb_prod_eq_expect]
  refine (abs_expect_sub_le_of_nonempty hslot_ne₁ _ G).trans ?_
  have houter : ∀ slot₁ : e_slot₁,
      |eventProb (fun p => P_fiber (slot₁, p)) - G| ≤ errBound := by
    intro slot₁
    rw [eventProb_prod_eq_expect]
    refine (abs_expect_sub_le_of_nonempty hslot_ne₂ _ G).trans ?_
    have h2 : ∀ slot₂ : e_slot₂,
        |eventProb (fun p => P_fiber (slot₁, slot₂, p)) - G| ≤ errBound := by
      intro slot₂
      rw [eventProb_prod_eq_expect]
      exact hstep_child slot₁ slot₂
    calc 𝔼 slot₂ : e_slot₂, |eventProb (fun p => P_fiber (slot₁, slot₂, p)) - G|
        ≤ 𝔼 _slot₂ : e_slot₂, errBound := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h2 x) (Nat.cast_nonneg _)
      _ = errBound := expect_const_of_nonempty hslot_ne₂ _
  calc 𝔼 slot₁ : e_slot₁, |eventProb (fun p => P_fiber (slot₁, p)) - G|
      ≤ 𝔼 _slot₁ : e_slot₁, errBound := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => houter x) (Nat.cast_nonneg _)
    _ = errBound := expect_const_of_nonempty hslot_ne₁ _

end FiberConditioning

section MultiVertexInduction

private lemma abs_sub_div_shift_le {n s m D B : ℕ} {c lam δ : ℝ}
    (hsn : s < n) (hDm : D ≤ m) (hDsB : D ≤ s * B) (hmub : (m : ℝ) / (n : ℝ) ≤ c + 1)
    (hclam : c ≤ lam) (hδ : 0 < δ) (hm_close : |(m : ℝ) / (n : ℝ) - c| ≤ δ / 2)
    (hn_shift : ((lam + 1) * (s : ℝ) + (s : ℝ) * (B : ℝ) + 1) / (δ / 2) + (s : ℝ) < (n : ℝ)) :
    |((m - D : ℕ) : ℝ) / ((n - s : ℕ) : ℝ) - c| ≤ δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast_m : ((m - D : ℕ) : ℝ) = (m : ℝ) - (D : ℝ) := Nat.cast_sub hDm
  have hcast_n : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn.le
  have hns_pos' : (0 : ℝ) < (n : ℝ) - (s : ℝ) := hcast_n ▸ hns_pos
  have hdiff_eq : ((m : ℝ) - (D : ℝ)) / ((n : ℝ) - (s : ℝ)) - (m : ℝ) / (n : ℝ) =
      ((m : ℝ) / (n : ℝ) * (s : ℝ) - (D : ℝ)) / ((n : ℝ) - (s : ℝ)) := by
    field_simp [ne_of_gt hn_pos, ne_of_gt hns_pos']
    ring
  have hnum : |(m : ℝ) / (n : ℝ) * (s : ℝ) - (D : ℝ)| ≤
      (lam + 1) * (s : ℝ) + (s : ℝ) * (B : ℝ) + 1 := by
    have h1 : |(m : ℝ) / (n : ℝ) * (s : ℝ) - (D : ℝ)| ≤ (m : ℝ) / (n : ℝ) * (s : ℝ) + (D : ℝ) := by
      calc |(m : ℝ) / (n : ℝ) * (s : ℝ) - (D : ℝ)|
          ≤ |(m : ℝ) / (n : ℝ) * (s : ℝ)| + |(D : ℝ)| := abs_sub _ _
        _ = (m : ℝ) / (n : ℝ) * (s : ℝ) + (D : ℝ) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg D)]
    have hD_R : (D : ℝ) ≤ (s : ℝ) * (B : ℝ) := by exact_mod_cast hDsB
    have hms : (m : ℝ) / (n : ℝ) * (s : ℝ) ≤ (lam + 1) * (s : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hmub, hclam]) (Nat.cast_nonneg s)
    linarith only [h1, hD_R, hms]
  have hdiv_le : ((lam + 1) * (s : ℝ) + (s : ℝ) * (B : ℝ) + 1) / ((n : ℝ) - (s : ℝ)) ≤ δ / 2 := by
    rw [div_le_iff₀ hns_pos']
    have hgt : ((lam + 1) * (s : ℝ) + (s : ℝ) * (B : ℝ) + 1) / (δ / 2) < (n : ℝ) - (s : ℝ) := by
      linarith only [hn_shift]
    have h1 := (div_lt_iff₀ (half_pos hδ)).mp hgt
    linarith only [h1]
  have habs_shift : |((m - D : ℕ) : ℝ) / ((n - s : ℕ) : ℝ) - (m : ℝ) / (n : ℝ)| ≤ δ / 2 := by
    rw [hcast_m, hcast_n, hdiff_eq, abs_div, abs_of_pos hns_pos']
    exact (div_le_div_of_nonneg_right hnum hns_pos'.le).trans hdiv_le
  have htri := abs_sub_le (((m - D : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) ((m : ℝ) / (n : ℝ)) c
  linarith only [htri, habs_shift, hm_close]

private lemma fiber_err_le_third {n s m₁ m₂ D₁ D₂ k₁ k₂ r L Lmax : ℕ} {α lam ε : ℝ}
    (hε : 0 < ε) (h2s : 2 * s + 1 ≤ n) (hL_le : L ≤ Lmax)
    (hm1_ub : (m₁ : ℝ) / (n : ℝ) ≤ lam * α + 1)
    (hm2_ub : (m₂ : ℝ) / (n : ℝ) ≤ lam * (1 - α) + 1)
    (hn_coll :
      let Cpath : ℝ := ∑ t ∈ Finset.range r,
        ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * (t + 1)) * (2 * (lam + 2)) ^ (t + 1)
      ((Lmax : ℝ) ^ 2 * (Cpath + 1) + 1) / (ε / 6) + (s : ℝ) < (n : ℝ)) :
    (4 : ℝ) ^ L * (ε / (6 * (4 : ℝ) ^ Lmax)) +
      (L : ℝ) ^ 2 * ((1 / ((n - s : ℕ) : ℝ)) *
        ∑ t ∈ Finset.range r, ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * (t + 1)) *
          ((((m₁ - D₁) + (m₂ - D₂) : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) ^ (t + 1)) +
      (L : ℝ) ^ 2 / ((n - s : ℕ) : ℝ) ≤ ε / 3 := by
  have hsn : s < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_eps : (4 : ℝ) ^ L * (ε / (6 * (4 : ℝ) ^ Lmax)) ≤ ε / 6 := by
    have h4le : (4 : ℝ) ^ L ≤ (4 : ℝ) ^ Lmax := pow_le_pow_right₀ (by norm_num) hL_le
    calc (4 : ℝ) ^ L * (ε / (6 * (4 : ℝ) ^ Lmax))
        ≤ (4 : ℝ) ^ Lmax * (ε / (6 * (4 : ℝ) ^ Lmax)) :=
          mul_le_mul_of_nonneg_right h4le (by positivity)
      _ = ε / 6 := by field_simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 4) Lmax)]
  have hratio_le : (((m₁ - D₁) + (m₂ - D₂) : ℕ) : ℝ) / ((n - s : ℕ) : ℝ) ≤ 2 * (lam + 2) := by
    have hnum_le : (((m₁ - D₁) + (m₂ - D₂) : ℕ) : ℝ) ≤ (m₁ : ℝ) + (m₂ : ℝ) := by
      have : (m₁ - D₁) + (m₂ - D₂) ≤ m₁ + m₂ := Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)
      exact_mod_cast this
    have h1 : (m₁ : ℝ) ≤ (lam * α + 1) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hm1_ub
    have h2 : (m₂ : ℝ) ≤ (lam * (1 - α) + 1) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hm2_ub
    have hm_sum : (m₁ : ℝ) + (m₂ : ℝ) ≤ (lam + 2) * (n : ℝ) := by
      have hid : (lam * α + 1) * (n : ℝ) + (lam * (1 - α) + 1) * (n : ℝ) = (lam + 2) * (n : ℝ) := by
        ring
      linarith only [h1, h2, hid]
    have hden_ge : (n : ℝ) / 2 ≤ ((n - s : ℕ) : ℝ) := by
      have hcast : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn.le
      have h2s_R : 2 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * s ≤ n by omega)
      linarith only [hcast, h2s_R]
    have hlam_nn : 0 ≤ lam + 2 := by
      have : (0 : ℝ) ≤ (m₁ : ℝ) + (m₂ : ℝ) := by positivity
      have : 0 ≤ (lam + 2) * (n : ℝ) := le_trans this hm_sum
      exact nonneg_of_mul_nonneg_left this hn_pos
    rw [div_le_iff₀ hns_pos]
    have hmul : (lam + 2) * (n : ℝ) ≤ 2 * (lam + 2) * ((n - s : ℕ) : ℝ) := by
      nlinarith only [hden_ge, hlam_nn]
    linarith only [hnum_le, hm_sum, hmul]
  let Cpath : ℝ := ∑ t ∈ Finset.range r,
    ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * (t + 1)) * (2 * (lam + 2)) ^ (t + 1)
  have hpath_le : (1 / ((n - s : ℕ) : ℝ)) *
      ∑ t ∈ Finset.range r, ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * (t + 1)) *
        ((((m₁ - D₁) + (m₂ - D₂) : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) ^ (t + 1) ≤
      Cpath / ((n - s : ℕ) : ℝ) := by
    rw [one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hns_pos.le
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (by positivity) hratio_le _
  have hCpath_nn : 0 ≤ Cpath := Finset.sum_nonneg fun _ _ => by
    have : 0 ≤ 2 * (lam + 2) := by
      have h0 : 0 ≤ (((m₁ - D₁) + (m₂ - D₂) : ℕ) : ℝ) / ((n - s : ℕ) : ℝ) := by positivity
      exact h0.trans hratio_le
    positivity
  have hLsq : (L : ℝ) ^ 2 ≤ (Lmax : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg L) (Nat.cast_le.mpr hL_le) 2
  have h1 : (L : ℝ) ^ 2 * ((1 / ((n - s : ℕ) : ℝ)) *
        ∑ t ∈ Finset.range r, ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * (t + 1)) *
          ((((m₁ - D₁) + (m₂ - D₂) : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) ^ (t + 1)) +
      (L : ℝ) ^ 2 / ((n - s : ℕ) : ℝ) ≤
      ((Lmax : ℝ) ^ 2 * (Cpath + 1) + 1) / ((n - s : ℕ) : ℝ) := by
    have h4 := mul_le_mul_of_nonneg_left hpath_le (sq_nonneg (L : ℝ))
    have h2 : (L : ℝ) ^ 2 * (Cpath / ((n - s : ℕ) : ℝ)) + (L : ℝ) ^ 2 / ((n - s : ℕ) : ℝ) =
        ((L : ℝ) ^ 2 * (Cpath + 1)) / ((n - s : ℕ) : ℝ) := by ring
    have h3 : (L : ℝ) ^ 2 * (Cpath + 1) ≤ (Lmax : ℝ) ^ 2 * (Cpath + 1) + 1 := by
      nlinarith only [hLsq, hCpath_nn]
    have h5 := div_le_div_of_nonneg_right h3 hns_pos.le
    linarith only [h4, h2, h5]
  have hcast_n : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn.le
  have h2 : ((Lmax : ℝ) ^ 2 * (Cpath + 1) + 1) / ((n - s : ℕ) : ℝ) ≤ ε / 6 := by
    rw [hcast_n, div_le_iff₀ (hcast_n ▸ hns_pos)]
    have hgt : ((Lmax : ℝ) ^ 2 * (Cpath + 1) + 1) / (ε / 6) < (n : ℝ) - (s : ℝ) := by
      linarith only [hn_coll]
    have hm := (div_lt_iff₀ (by positivity : 0 < ε / 6)).mp hgt
    linarith only [hm]
  linarith only [hterm_eps, h1, h2]

/-- **Master multi-vertex local peeling convergence theorem**: for any arities `k₁, k₂ ≥ 2`,
mixing fraction `α ∈ [0, 1]`, load `lam ≥ 0`, depth `r`, and target size `s`, the probability
that all `s` distinct target vertices survive `r` rounds of `VertTreeSurv` in
`MixedHashMap V m₁ m₂ k₁ k₂` converges uniformly to `(peelingSeq k₁ k₂ α lam r) ^ s`. -/
theorem tendsto_eventProb_forall_vertTreeSurv.{u} (k₁ k₂ : ℕ) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam0 : 0 ≤ lam) (r s : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, s < n₀ ∧
      ∀ (V : Type u) [Fintype V], n₀ ≤ Fintype.card V →
        ∀ m₁ m₂ : ℕ,
          |(m₁ : ℝ) / (Fintype.card V : ℝ) - lam * α| ≤ δ →
          |(m₂ : ℝ) / (Fintype.card V : ℝ) - lam * (1 - α)| ≤ δ →
          ∀ w : Fin s ↪ V,
            |eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
                ∀ i : Fin s, VertTreeSurv h.toMultiHypergraph r (w i)) -
              (peelingSeq k₁ k₂ α lam r) ^ s| ≤ ε := by
  induction r generalizing s ε with
  | zero =>
    refine ⟨1, one_pos, s + 1, Nat.lt_succ_self s, fun V _ hn m₁ m₂ _ _ w => ?_⟩
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have : Nonempty (MixedHashMap V m₁ m₂ k₁ k₂) :=
      ⟨(fun _ _ => Classical.arbitrary V, fun _ _ => Classical.arbitrary V)⟩
    rw [peelingSeq_zero, one_pow,
      eventProb_congr (Q := fun _ => True) (fun _ => by simp [vertTreeSurv_zero]),
      eventProb_true, sub_self, abs_zero]
    exact hε.le
  | succ r ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · refine ⟨1, one_pos, 1, one_pos, fun V _ hn m₁ m₂ _ _ w => ?_⟩
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have : Nonempty (MixedHashMap V m₁ m₂ k₁ k₂) :=
        ⟨(fun _ _ => Classical.arbitrary V, fun _ _ => Classical.arbitrary V)⟩
      rw [pow_zero, eventProb_congr (Q := fun _ => True) (fun _ => by simp),
        eventProb_true, sub_self, abs_zero]
      exact hε.le
    let c₁ : ℝ := lam * α
    let c₂ : ℝ := lam * (1 - α)
    have hc₁ : 0 ≤ c₁ := mul_nonneg hlam0 hα0
    have hc₂ : 0 ≤ c₂ := mul_nonneg hlam0 (by linarith)
    let μ₁ : ℝ := c₁ * (k₁ : ℝ)
    let μ₂ : ℝ := c₂ * (k₂ : ℝ)
    have hμ₁ : 0 ≤ μ₁ := by positivity
    have hμ₂ : 0 ≤ μ₂ := by positivity
    let q : ℝ := peelingSeq k₁ k₂ α lam r
    have hq_mem := peelingSeq_mem_Icc (k₁ := k₁) (k₂ := k₂) hα0 hα1 hlam0 r
    let q₁ : ℝ := q ^ (k₁ - 1)
    let q₂ : ℝ := q ^ (k₂ - 1)
    have hε6 : 0 < ε / 6 := div_pos hε (by norm_num)
    rcases exists_truncated_poisson_prod_close μ₁ μ₂ q₁ q₂ s hε6 with
      ⟨B, hBpos, hpois_close, hpois_mass⟩
    let Lmax : ℕ := s * B * (k₁ - 1) + s * B * (k₂ - 1)
    let Nbox : ℕ := B ^ s * B ^ s
    have hNbox_pos : (0 : ℝ) < (Nbox : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (pow_pos hBpos s) (pow_pos hBpos s))
    let ε₀ : ℝ := ε / (6 * (4 : ℝ) ^ Lmax)
    have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
    -- Uniform IH parameters across all `t ≤ Lmax`.
    choose δt hδt nt _hnt hIH_spec using fun t : Fin (Lmax + 1) => ih t.val hε₀
    have hne_fin : (Finset.univ : Finset (Fin (Lmax + 1))).Nonempty :=
      ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
    let δ_IH : ℝ := (Finset.univ : Finset (Fin (Lmax + 1))).inf' hne_fin δt
    have hδ_IH : 0 < δ_IH := (Finset.lt_inf'_iff hne_fin).mpr fun t _ => hδt t
    let n_IH : ℕ := (Finset.univ : Finset (Fin (Lmax + 1))).sup nt
    -- Multinomial-to-Poisson parameters for both edge types.
    let εm : ℝ := ε / (24 * (Nbox : ℝ))
    have hεm : 0 < εm := div_pos hε (by positivity)
    rcases exists_multinomial_close_poisson s k₁ B (by omega) hc₁ hεm with
      ⟨δm₁, hδm₁, nm₁, _hnm₁, hm₁_spec⟩
    rcases exists_multinomial_close_poisson s k₂ B (by omega) hc₂ hεm with
      ⟨δm₂, hδm₂, nm₂, _hnm₂, hm₂_spec⟩
    -- Combine `δ` and `n₀`.
    let δ : ℝ := min (min (δ_IH / 2) 1) (min δm₁ δm₂)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ_IH) one_pos) (lt_min hδm₁ hδm₂)
    -- Bound on `(m₁ + m₂) / (n - s)` when `n ≥ 2 * s + 1`: `≤ 2 * (lam + 2)`.
    let Cedge : ℝ := 2 * (lam + 2)
    let Cpath : ℝ := ∑ t ∈ Finset.range r, ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * (t + 1)) * Cedge ^ (t + 1)
    let Ccoll : ℝ := (Lmax : ℝ) ^ 2 * (Cpath + 1) + 1
    let Cshift : ℝ := (lam + 1) * (s : ℝ) + (s : ℝ) * (B : ℝ) + 1
    obtain ⟨n_coll, hn_coll⟩ := exists_nat_gt (Ccoll / (ε / 6) + (s : ℝ))
    obtain ⟨n_shift, hn_shift⟩ := exists_nat_gt (Cshift / (δ_IH / 2) + (s : ℝ))
    let n₀ : ℕ := max (max (max (n_IH + s) (max nm₁ nm₂)) (max n_coll n_shift)) (2 * s + 1)
    refine ⟨δ, hδ_pos, n₀, by omega, fun V _ hn m₁ m₂ hm₁ hm₂ w => ?_⟩
    classical
    let n := Fintype.card V
    have hsn : s < n := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hδ_le_IH : δ ≤ δ_IH / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_m1 : δ ≤ δm₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_m2 : δ ≤ δm₂ := (min_le_right _ _).trans (min_le_right _ _)
    have hm1_ub : (m₁ : ℝ) / (n : ℝ) ≤ c₁ + 1 := by linarith [(abs_le.mp (hm₁.trans hδ_le_1)).2]
    have hm2_ub : (m₂ : ℝ) / (n : ℝ) ≤ c₂ + 1 := by linarith [(abs_le.mp (hm₂.trans hδ_le_1)).2]
    -- Define the finite degree-box sets of assignments.
    let A₁ (d₁ : Fin s → Fin B) : Finset (Fin m₁ → Option (Fin s)) :=
      Finset.univ.filter fun a => ∀ i : Fin s, degVec a i = (d₁ i).val
    let A₂ (d₂ : Fin s → Fin B) : Finset (Fin m₂ → Option (Fin s)) :=
      Finset.univ.filter fun a => ∀ i : Fin s, degVec a i = (d₂ i).val
    let BoxIdx := Σ p : (Fin s → Fin B) × (Fin s → Fin B),
      {a₁ : Fin m₁ → Option (Fin s) // a₁ ∈ A₁ p.1} ×
      {a₂ : Fin m₂ → Option (Fin s) // a₂ ∈ A₂ p.2}
    let MatchPair (x : BoxIdx) (h : MixedHashMap V m₁ m₂ k₁ k₂) : Prop :=
      MatchesAssign w x.2.1.1 h.1 ∧ MatchesAssign w x.2.2.1 h.2
    let Surv (h : MixedHashMap V m₁ m₂ k₁ k₂) : Prop :=
      ∀ i : Fin s, VertTreeSurv h.toMultiHypergraph (r + 1) (w i)
    let GoodBox (h : MixedHashMap V m₁ m₂ k₁ k₂) : Prop := ∃ x : BoxIdx, MatchPair x h
    have hdisj_box : ∀ x ∈ (Finset.univ : Finset BoxIdx), ∀ y ∈ (Finset.univ : Finset BoxIdx),
        x ≠ y → ∀ h, ¬ (MatchPair x h ∧ MatchPair y h) := by
      intro x _ y _ hne h ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      have ha1 : x.2.1.1 = y.2.1.1 := matchesAssign_unique hx1 hy1
      have ha2 : x.2.2.1 = y.2.2.1 := matchesAssign_unique hx2 hy2
      apply hne
      rcases x with ⟨⟨dx1, dx2⟩, ⟨ax1, hax1⟩, ⟨ax2, hax2⟩⟩
      rcases y with ⟨⟨dy1, dy2⟩, ⟨ay1, hay1⟩, ⟨ay2, hay2⟩⟩
      dsimp only at ha1 ha2
      subst ha1; subst ha2
      have hdx1 : dx1 = dy1 := funext fun i => Fin.ext
        (((Finset.mem_filter.mp hax1).2 i).symm.trans ((Finset.mem_filter.mp hay1).2 i))
      have hdx2 : dx2 = dy2 := funext fun i => Fin.ext
        (((Finset.mem_filter.mp hax2).2 i).symm.trans ((Finset.mem_filter.mp hay2).2 i))
      subst hdx1; subst hdx2
      rfl
    -- Exact sum of `eventProb (MatchPair x)` over `BoxIdx` is `∑ d₁ d₂, M₁ d₁ * M₂ d₂`.
    let M₁ (d₁ : Fin s → Fin B) : ℝ := multinomialWeight s k₁ n m₁ d₁
    let M₂ (d₂ : Fin s → Fin B) : ℝ := multinomialWeight s k₂ n m₂ d₂
    let P₁ (d₁ : Fin s → Fin B) : ℝ := ∏ i : Fin s, poissonWeight μ₁ (d₁ i).val
    let P₂ (d₂ : Fin s → Fin B) : ℝ := ∏ i : Fin s, poissonWeight μ₂ (d₂ i).val
    let Gfn (d₁ d₂ : Fin s → Fin B) : ℝ :=
      ∏ i : Fin s, (1 - (1 - q₁) ^ (d₁ i).val * (1 - q₂) ^ (d₂ i).val)
    have hM_sum_pair : ∀ (d₁ d₂ : Fin s → Fin B),
        (∑ p : {a₁ // a₁ ∈ A₁ d₁} × {a₂ // a₂ ∈ A₂ d₂},
          eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
            MatchesAssign w p.1.1 h.1 ∧ MatchesAssign w p.2.1 h.2)) =
        M₁ d₁ * M₂ d₂ := by
      intro d₁ d₂
      have hprod : ∀ p : {a₁ // a₁ ∈ A₁ d₁} × {a₂ // a₂ ∈ A₂ d₂},
          eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
            MatchesAssign w p.1.1 h.1 ∧ MatchesAssign w p.2.1 h.2) =
          eventProb (MatchesAssign (k := k₁) w p.1.1) *
            eventProb (MatchesAssign (k := k₂) w p.2.1) :=
        fun p => eventProb_prod_and (MatchesAssign (k := k₁) w p.1.1)
          (MatchesAssign (k := k₂) w p.2.1)
      simp_rw [hprod]
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm, ← Finset.sum_mul,
        Finset.sum_coe_sort (A₁ d₁) (fun a => eventProb (MatchesAssign (k := k₁) w a)),
        Finset.sum_coe_sort (A₂ d₂) (fun a => eventProb (MatchesAssign (k := k₂) w a)),
        sum_eventProb_matchesAssign_with_degVec_eq_multinomialWeight (by omega) w hsn.le d₁,
        sum_eventProb_matchesAssign_with_degVec_eq_multinomialWeight (by omega) w hsn.le d₂]
    have hGoodBox_eq : eventProb GoodBox =
        ∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, M₁ d₁ * M₂ d₂ := by
      have h1 : eventProb GoodBox = ∑ x : BoxIdx, eventProb (MatchPair x) := by
        have hrew : eventProb GoodBox = eventProb (fun h => ∃ x ∈ (Finset.univ : Finset BoxIdx),
            MatchPair x h) := eventProb_congr fun _ => by simp [GoodBox]
        rw [hrew]
        exact eventProb_disjoint_exists Finset.univ MatchPair hdisj_box
      rw [h1]
      dsimp only [BoxIdx]
      rw [Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => hM_sum_pair d₁ d₂
    have hSurv_box_eq : eventProb (fun h => GoodBox h ∧ Surv h) =
        ∑ x : BoxIdx, eventProb (fun h => MatchPair x h ∧ Surv h) := by
      have hrew : eventProb (fun h => GoodBox h ∧ Surv h) =
          eventProb (fun h => ∃ x ∈ (Finset.univ : Finset BoxIdx), MatchPair x h ∧ Surv h) :=
        eventProb_congr fun h => by
          simp only [GoodBox, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨x, hx⟩, hs⟩ => ⟨x, hx, hs⟩, fun ⟨x, hx, hs⟩ => ⟨⟨x, hx⟩, hs⟩⟩
      rw [hrew]
      refine eventProb_disjoint_exists Finset.univ (fun x h => MatchPair x h ∧ Surv h) ?_
      intro x hx y hy hne h ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact hdisj_box x hx y hy hne h ⟨h1, h2⟩
    -- Bounds on `|M₁ d₁ * M₂ d₂ - P₁ d₁ * P₂ d₂|` for every `(d₁, d₂)`.
    have hMP_diff : ∀ d₁ d₂ : Fin s → Fin B, |M₁ d₁ * M₂ d₂ - P₁ d₁ * P₂ d₂| ≤ 3 * εm := by
      intro d₁ d₂
      have hm1_b : |M₁ d₁ - P₁ d₁| ≤ εm :=
        hm₁_spec n (by omega) m₁ (hm₁.trans hδ_le_m1) d₁
      have hm2_b : |M₂ d₂ - P₂ d₂| ≤ εm :=
        hm₂_spec n (by omega) m₂ (hm₂.trans hδ_le_m2) d₂
      have hP1_nn : 0 ≤ P₁ d₁ := Finset.prod_nonneg fun i _ => poissonWeight_nonneg hμ₁ _
      have hP2_nn : 0 ≤ P₂ d₂ := Finset.prod_nonneg fun i _ => poissonWeight_nonneg hμ₂ _
      have hP2_le1 : P₂ d₂ ≤ 1 := by
        refine prod_Icc_le_one Finset.univ _ (fun i _ => poissonWeight_nonneg hμ₂ _) (fun i _ => ?_)
        have h := sum_poissonWeight_le_one hμ₂ ((d₂ i).val + 1)
        have hmem : (d₂ i).val ∈ Finset.range ((d₂ i).val + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_self _)
        exact (Finset.single_le_sum (fun a _ => poissonWeight_nonneg hμ₂ a) hmem).trans h
      have hM1_le1 : |M₁ d₁| ≤ 1 := by
        have hM1_eq := (sum_eventProb_matchesAssign_with_degVec_eq_multinomialWeight
          (V := V) (k := k₁) (m := m₁) (by omega) w hsn.le d₁).symm
        have hM1_nn : 0 ≤ M₁ d₁ := by
          dsimp only [M₁]; rw [hM1_eq]
          exact Finset.sum_nonneg fun _ _ => eventProb_nonneg _
        have hM1_prob : M₁ d₁ ≤ 1 := by
          dsimp only [M₁]; rw [hM1_eq]
          rw [← eventProb_disjoint_exists (A₁ d₁) (fun a h => MatchesAssign (k := k₁) w a h)
            (fun a _ b _ hne h ⟨h1, h2⟩ => hne (matchesAssign_unique h1 h2))]
          exact eventProb_le_one _
        rw [abs_of_nonneg hM1_nn]; exact hM1_prob
      have hrew : M₁ d₁ * M₂ d₂ - P₁ d₁ * P₂ d₂ =
          M₁ d₁ * (M₂ d₂ - P₂ d₂) + (M₁ d₁ - P₁ d₁) * P₂ d₂ := by ring
      rw [hrew]
      have htri := abs_add_le (M₁ d₁ * (M₂ d₂ - P₂ d₂)) ((M₁ d₁ - P₁ d₁) * P₂ d₂)
      rw [abs_mul, abs_mul, abs_of_nonneg hP2_nn] at htri
      have ht1 : |M₁ d₁| * |M₂ d₂ - P₂ d₂| ≤ 1 * εm :=
        mul_le_mul hM1_le1 hm2_b (abs_nonneg _) zero_le_one
      have ht2 : |M₁ d₁ - P₁ d₁| * P₂ d₂ ≤ εm * 1 :=
        mul_le_mul hm1_b hP2_le1 hP2_nn hεm.le
      linarith only [htri, ht1, ht2, hεm]
    have hsum_MP_diff :
        (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, |M₁ d₁ * M₂ d₂ - P₁ d₁ * P₂ d₂|) ≤
        ε / 6 := by
      calc (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, |M₁ d₁ * M₂ d₂ - P₁ d₁ * P₂ d₂|)
          ≤ ∑ _d₁ : Fin s → Fin B, ∑ _d₂ : Fin s → Fin B, (3 * εm) :=
            Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => hMP_diff d₁ d₂
        _ = (Nbox : ℝ) * (3 * εm) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nbox, Nat.cast_mul, Nat.cast_pow]
            ring
        _ = ε / 8 := by
            dsimp only [εm]
            field_simp [ne_of_gt hNbox_pos]
            ring
        _ ≤ ε / 6 := by linarith only [hε]
    -- Piece 1: Outside-box error `|eventProb Surv - eventProb (GoodBox ∧ Surv)| ≤ ε / 3`.
    have hpiece1 : |eventProb Surv - eventProb (fun h => GoodBox h ∧ Surv h)| ≤ ε / 3 := by
      have h1 : |eventProb Surv - eventProb (fun h => GoodBox h ∧ Surv h)| ≤
          eventProb (fun h => ¬ GoodBox h) :=
        eventProb_abs_sub_le_of_iff_of_not fun h hnb => by
          have hg : GoodBox h := by by_contra hc; exact hnb hc
          simp [hg]
      have : Nonempty (MixedHashMap V m₁ m₂ k₁ k₂) :=
        ⟨(fun _ _ => Classical.arbitrary V, fun _ _ => Classical.arbitrary V)⟩
      rw [eventProb_not, hGoodBox_eq] at h1
      have hdiff : |(∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, M₁ d₁ * M₂ d₂) -
          (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, P₁ d₁ * P₂ d₂)| ≤ ε / 6 := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ d₁ : Fin s → Fin B, |(∑ d₂ : Fin s → Fin B, M₁ d₁ * M₂ d₂) -
                ∑ d₂ : Fin s → Fin B, P₁ d₁ * P₂ d₂|
            ≤ ∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, |M₁ d₁ * M₂ d₂ - P₁ d₁ * P₂ d₂| := by
              refine Finset.sum_le_sum fun d₁ _ => ?_
              rw [← Finset.sum_sub_distrib]
              exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ε / 6 := hsum_MP_diff
      have hP_sum_eq : (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, P₁ d₁ * P₂ d₂) =
          ∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B,
            ∏ i : Fin s, poissonWeight μ₁ (d₁ i).val * poissonWeight μ₂ (d₂ i).val :=
        Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ =>
          (Finset.prod_mul_distrib).symm
      rw [hP_sum_eq] at hdiff
      linarith only [h1, (abs_le.mp hdiff).1, hpois_mass]
    -- Piece 2: Fiber-conditioning error over `BoxIdx` is `≤ ε / 3`.
    have hfiber_box : ∀ x : BoxIdx,
        |eventProb (fun h => MatchPair x h ∧ Surv h) -
          eventProb (MatchPair x) * Gfn x.1.1 x.1.2| ≤
        eventProb (MatchPair x) * (ε / 3) := by
      intro ⟨⟨d₁, d₂⟩, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
      have hd₁ : ∀ i : Fin s, degVec a₁ i = (d₁ i).val := (Finset.mem_filter.mp ha₁).2
      have hd₂ : ∀ i : Fin s, degVec a₂ i = (d₂ i).val := (Finset.mem_filter.mp ha₂).2
      let D₁ := ∑ i : Fin s, degVec a₁ i
      let D₂ := ∑ i : Fin s, degVec a₂ i
      have hD₁_le_m1 : D₁ ≤ m₁ := sum_degVec_le a₁
      have hD₂_le_m2 : D₂ ≤ m₂ := sum_degVec_le a₂
      have hD₁_le_sB : D₁ ≤ s * B := by
        calc D₁ = ∑ i : Fin s, (d₁ i).val := Finset.sum_congr rfl fun i _ => hd₁ i
          _ ≤ ∑ _i : Fin s, B := Finset.sum_le_sum fun i _ => (d₁ i).isLt.le
          _ = s * B := by simp
      have hD₂_le_sB : D₂ ≤ s * B := by
        calc D₂ = ∑ i : Fin s, (d₂ i).val := Finset.sum_congr rfl fun i _ => hd₂ i
          _ ≤ ∑ _i : Fin s, B := Finset.sum_le_sum fun i _ => (d₂ i).isLt.le
          _ = s * B := by simp
      let L := Fintype.card (MixedChildIdx k₁ k₂ a₁ a₂)
      have hL_le : L ≤ Lmax := by
        have hL_eq : L = D₁ * (k₁ - 1) + D₂ * (k₂ - 1) := card_mixedChildIdx k₁ k₂ a₁ a₂
        rw [hL_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hD₁_le_sB) (Nat.mul_le_mul_right _ hD₂_le_sB)
      -- Verify IH hypotheses for `(m₁ - D₁, m₂ - D₂)` on `OutsideVerts w`.
      have hn_shift_n : Cshift / (δ_IH / 2) + (s : ℝ) < (n : ℝ) :=
        lt_of_lt_of_le hn_shift (Nat.cast_le.mpr (by omega))
      have hc1_le_lam : c₁ ≤ lam := by
        dsimp only [c₁]; nlinarith only [hα1, hlam0]
      have hc2_le_lam : c₂ ≤ lam := by
        dsimp only [c₂]; nlinarith only [hα0, hlam0]
      have hm1'_close :
          |((m₁ - D₁ : ℕ) : ℝ) / (Fintype.card (OutsideVerts w) : ℝ) - c₁| ≤ δ_IH := by
        rw [card_outsideVerts]
        exact abs_sub_div_shift_le hsn hD₁_le_m1 hD₁_le_sB hm1_ub hc1_le_lam hδ_IH
          (hm₁.trans hδ_le_IH) hn_shift_n
      have hm2'_close :
          |((m₂ - D₂ : ℕ) : ℝ) / (Fintype.card (OutsideVerts w) : ℝ) - c₂| ≤ δ_IH := by
        rw [card_outsideVerts]
        exact abs_sub_div_shift_le hsn hD₂_le_m2 hD₂_le_sB hm2_ub hc2_le_lam hδ_IH
          (hm₂.trans hδ_le_IH) hn_shift_n
      have hIH_box : ∀ (t : ℕ), t ≤ L → ∀ (w' : Fin t ↪ OutsideVerts w),
          |eventProb (fun h' : MixedHashMap (OutsideVerts w) (m₁ - D₁) (m₂ - D₂) k₁ k₂ =>
              ∀ j : Fin t, VertTreeSurv h'.toMultiHypergraph r (w' j)) - q ^ t| ≤ ε₀ := by
        intro t ht w'
        let ti : Fin (Lmax + 1) := ⟨t, by omega⟩
        have hnt_le : nt ti ≤ Fintype.card (OutsideVerts w) := by
          rw [card_outsideVerts]
          have h1 : nt ti ≤ n_IH := Finset.le_sup (Finset.mem_univ ti)
          have h2 : n_IH + s ≤ n := by omega
          omega
        have hδt_ge : δ_IH ≤ δt ti := Finset.inf'_le δt (Finset.mem_univ ti)
        exact hIH_spec ti (OutsideVerts w) hnt_le (m₁ - D₁) (m₂ - D₂)
          (hm1'_close.trans hδt_ge) (hm2'_close.trans hδt_ge) w'
      have hfib := abs_fiber_surv_sub_le (V := V) (r := r) (by omega) (by omega) w hsn a₁ a₂ q ε₀
        hε₀.le hq_mem.1 hq_mem.2 hIH_box
      have hG_eq : (∏ i : Fin s, (1 - (1 - q ^ (k₁ - 1)) ^ degVec a₁ i *
          (1 - q ^ (k₂ - 1)) ^ degVec a₂ i)) = Gfn d₁ d₂ :=
        Finset.prod_congr rfl fun i _ => by rw [hd₁ i, hd₂ i]
      rw [hG_eq] at hfib
      have hrew_mp :
          eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
            MatchPair ⟨(d₁, d₂), ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ h ∧ Surv h) =
          eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
            MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2 ∧
            ∀ i : Fin s, VertTreeSurv h.toMultiHypergraph (r + 1) (w i)) :=
        eventProb_congr fun _ => by simp [MatchPair, Surv, and_assoc]
      rw [hrew_mp]
      change |eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
          MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2 ∧
          ∀ i : Fin s, VertTreeSurv h.toMultiHypergraph (r + 1) (w i)) -
        eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
          MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2) * Gfn d₁ d₂| ≤
        eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
          MatchesAssign w a₁ h.1 ∧ MatchesAssign w a₂ h.2) * (ε / 3)
      refine hfib.trans (mul_le_mul_of_nonneg_left ?_ (eventProb_nonneg _))
      have hn_coll_n : Ccoll / (ε / 6) + (s : ℝ) < (n : ℝ) :=
        lt_of_lt_of_le hn_coll (Nat.cast_le.mpr (by omega))
      exact fiber_err_le_third hε (le_trans (le_max_right _ _) hn) hL_le hm1_ub hm2_ub hn_coll_n
    have hpiece2 : |eventProb (fun h => GoodBox h ∧ Surv h) -
        ∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, M₁ d₁ * M₂ d₂ * Gfn d₁ d₂| ≤ ε / 3 := by
      have hM_G : (∑ x : BoxIdx, eventProb (MatchPair x) * Gfn x.1.1 x.1.2) =
          ∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, M₁ d₁ * M₂ d₂ * Gfn d₁ d₂ := by
        dsimp only [BoxIdx]
        rw [Fintype.sum_sigma, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
        dsimp only
        rw [← Finset.sum_mul, hM_sum_pair d₁ d₂]
      rw [hSurv_box_eq, ← hM_G, ← Finset.sum_sub_distrib]
      calc |∑ x : BoxIdx,
              (eventProb (fun h => MatchPair x h ∧ Surv h) -
                eventProb (MatchPair x) * Gfn x.1.1 x.1.2)|
          ≤ ∑ x : BoxIdx,
              |eventProb (fun h => MatchPair x h ∧ Surv h) -
                eventProb (MatchPair x) * Gfn x.1.1 x.1.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : BoxIdx, eventProb (MatchPair x) * (ε / 3) :=
            Finset.sum_le_sum fun x _ => hfiber_box x
        _ = (∑ x : BoxIdx, eventProb (MatchPair x)) * (ε / 3) := (Finset.sum_mul _ _ _).symm
        _ = eventProb GoodBox * (ε / 3) := by
            congr 1
            have hrew : eventProb GoodBox =
                eventProb (fun h => ∃ x ∈ (Finset.univ : Finset BoxIdx), MatchPair x h) :=
              eventProb_congr fun _ => by simp [GoodBox]
            rw [hrew, eventProb_disjoint_exists Finset.univ MatchPair hdisj_box]
        _ ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right (eventProb_le_one _) (by positivity)
        _ = ε / 3 := one_mul _
    -- Piece 3: Replace `M₁ * M₂` by `P₁ * P₂` inside the `Gfn` sum (`≤ ε / 6`).
    have hGfn_abs : ∀ d₁ d₂ : Fin s → Fin B, |Gfn d₁ d₂| ≤ 1 := by
      intro d₁ d₂
      have hfactor : ∀ i : Fin s,
          0 ≤ 1 - (1 - q₁) ^ (d₁ i).val * (1 - q₂) ^ (d₂ i).val ∧
          1 - (1 - q₁) ^ (d₁ i).val * (1 - q₂) ^ (d₂ i).val ≤ 1 := by
        intro i
        have h1 : 0 ≤ (1 - q₁) ^ (d₁ i).val :=
          pow_nonneg (by linarith only [pow_le_one₀ hq_mem.1 hq_mem.2 (n := k₁ - 1)]) _
        have h2 : (1 - q₁) ^ (d₁ i).val ≤ 1 :=
          pow_le_one₀ (by linarith only [pow_le_one₀ hq_mem.1 hq_mem.2 (n := k₁ - 1)])
            (by linarith only [pow_nonneg hq_mem.1 (k₁ - 1)])
        have h3 : 0 ≤ (1 - q₂) ^ (d₂ i).val :=
          pow_nonneg (by linarith only [pow_le_one₀ hq_mem.1 hq_mem.2 (n := k₂ - 1)]) _
        have h4 : (1 - q₂) ^ (d₂ i).val ≤ 1 :=
          pow_le_one₀ (by linarith only [pow_le_one₀ hq_mem.1 hq_mem.2 (n := k₂ - 1)])
            (by linarith only [pow_nonneg hq_mem.1 (k₂ - 1)])
        constructor <;> nlinarith
      have hnn : 0 ≤ Gfn d₁ d₂ := Finset.prod_nonneg fun i _ => (hfactor i).1
      have hle1 : Gfn d₁ d₂ ≤ 1 :=
        prod_Icc_le_one Finset.univ _ (fun i _ => (hfactor i).1) (fun i _ => (hfactor i).2)
      rw [abs_of_nonneg hnn]; exact hle1
    have hpiece3 :
        |(∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, M₁ d₁ * M₂ d₂ * Gfn d₁ d₂) -
          (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, P₁ d₁ * P₂ d₂ * Gfn d₁ d₂)| ≤ ε / 6 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ d₁ : Fin s → Fin B, |(∑ d₂ : Fin s → Fin B, M₁ d₁ * M₂ d₂ * Gfn d₁ d₂) -
              ∑ d₂ : Fin s → Fin B, P₁ d₁ * P₂ d₂ * Gfn d₁ d₂|
          ≤ ∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B,
              |M₁ d₁ * M₂ d₂ * Gfn d₁ d₂ - P₁ d₁ * P₂ d₂ * Gfn d₁ d₂| := by
            refine Finset.sum_le_sum fun d₁ _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, |M₁ d₁ * M₂ d₂ - P₁ d₁ * P₂ d₂| := by
            refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
            rw [← sub_mul, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hGfn_abs d₁ d₂)
        _ ≤ ε / 6 := hsum_MP_diff
    -- Piece 4: Truncated Poisson sum vs `(peelingSeq (r + 1)) ^ s` (`≤ ε / 6`).
    have hpiece4 :
        |(∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, P₁ d₁ * P₂ d₂ * Gfn d₁ d₂) -
          (peelingSeq k₁ k₂ α lam (r + 1)) ^ s| ≤ ε / 6 := by
      have hterm_eq : ∀ d₁ d₂ : Fin s → Fin B,
          P₁ d₁ * P₂ d₂ * Gfn d₁ d₂ =
          ∏ i : Fin s, poissonWeight μ₁ (d₁ i).val * poissonWeight μ₂ (d₂ i).val *
            (1 - (1 - q₁) ^ (d₁ i).val * (1 - q₂) ^ (d₂ i).val) := fun d₁ d₂ => by
        dsimp only [P₁, P₂, Gfn]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      simp_rw [hterm_eq]
      have hpeel_eq : peelingSeq k₁ k₂ α lam (r + 1) =
          1 - Real.exp (-(μ₁ * q₁ + μ₂ * q₂)) := by
        rw [peelingSeq_succ, peelingMap_eq]
        congr 2
        dsimp only [μ₁, μ₂, c₁, c₂, q₁, q₂, q]
        ring
      rw [hpeel_eq]
      exact hpois_close
    -- Assemble all four pieces by the triangle inequality.
    have htri1 := abs_sub_le (eventProb Surv) (eventProb (fun h => GoodBox h ∧ Surv h))
      ((peelingSeq k₁ k₂ α lam (r + 1)) ^ s)
    have htri2 := abs_sub_le (eventProb (fun h => GoodBox h ∧ Surv h))
      (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, M₁ d₁ * M₂ d₂ * Gfn d₁ d₂)
      ((peelingSeq k₁ k₂ α lam (r + 1)) ^ s)
    have htri3 := abs_sub_le
      (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, M₁ d₁ * M₂ d₂ * Gfn d₁ d₂)
      (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B, P₁ d₁ * P₂ d₂ * Gfn d₁ d₂)
      ((peelingSeq k₁ k₂ α lam (r + 1)) ^ s)
    linarith only [hpiece1, hpiece2, hpiece3, hpiece4, htri1, htri2, htri3]

end MultiVertexInduction

end Papers.arxiv_2302_05245
