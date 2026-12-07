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

public import Papers.arxiv_2508_05124.SuffixTreeBuild

/-!
# Linear-Space Suffix Tree Construction with Suffix Links and FKS Outgoing Edges

Completes the `O((c + 1) * n)` expected-time, `O(n)`-space construction of the compact suffix tree
`ST(T')` (Section 3.1 of `arXiv:2508.05124`) on top of `SuffixTreeBuild.buildSTNodes`:

1. **Post-flush suffix tree theorems**: exact `SA(T')` interval characterization, node nesting and
   uniqueness, full child coverage, and distinct first-character edge separation.
2. **Constant-time-per-node suffix links (`fillSlinksLoop`)**: for every branching node `u` of
   depth `≥ 2`, finds `slink(u) = lcpNode[queryRMQ rmq (min q1 q2 + 1) (max q1 q2) + 1]` in `O(1)`
   worst-case steps (`O(n)` total deterministic steps).
3. **FKS edge table (`collectSTEdgesLoop`, `buildSTDet`)**: enumerates all `≤ 2 * n + 2` distinct
   `(parent, firstChar) ↦ child` edges in `O(n)` steps and hashes them via `FKSDict` for `O(1)`
   worst-case edge navigation (`SuffixTree.goEdge`).

## Main definitions

* `buildSTDet`: deterministic `O((c + 1) * n)` preprocessing stage returning `(sa, isa, lcp, rmq,
  nodes, edgeEntries)` ready for FKS hashing.

## Main results

* `buildSuffixTree_lasVegas_spec`: `O((c + 1) * n)` expected-time Las Vegas construction of a valid
  `O(n)`-space `SuffixTree` (`wordSpace ≤ 66 * n + 120`).
* `exists_valid_suffixTree`: probabilistic-method existence of a valid `SuffixTree`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib
open Cslib.Algorithms.Lean.SuffixArray
open Cslib.DataStructure.Dictionary
open scoped ENNReal

/-! ## Suffix Links, Edge Enumeration, and Deterministic Preprocessing Stage -/

private def fillSlinksLoop (n : ℕ) (sa' isa : Array ℕ) (rmq : RMQIndex) (lcpNode : Array ℕ)
    (u : ℕ) (nodes : Array STNode) : CostM (Array STNode) :=
  if h : u < nodes.size then
    let nd := nodes[u]'h
    if nd.saLo < nd.saHi ∧ 2 ≤ nd.strDepth then
      let i1 := sa'.getD nd.saLo 0
      let i2 := sa'.getD nd.saHi 0
      let q1 := isa.getD (i1 + 1) 0
      let q2 := isa.getD (i2 + 1) 0
      (queryRMQ rmq (min q1 q2 + 1) (max q1 q2)).bind fun p =>
        let sl := lcpNode.getD (p + 1) 0
        let nodes' := nodes.setIfInBounds u { nd with slink := sl }
        (fillSlinksLoop n sa' isa rmq lcpNode (u + 1) nodes').bind fun out =>
          CostM.charge 8 out
    else
      (fillSlinksLoop n sa' isa rmq lcpNode (u + 1) nodes).bind fun out =>
        CostM.charge 3 out
  else
    CostM.charge 1 nodes
termination_by nodes.size - u

private def collectSTEdgesLoop (w' : Array ℕ) (cap σ : ℕ) (nodes : Array STNode)
    (u : ℕ) (acc : List (Fin ((cap + 1) * (σ + 2)) × ℕ)) :
    CostM (List (Fin ((cap + 1) * (σ + 2)) × ℕ)) :=
  if h : u < nodes.size then
    let nd := nodes[u]'h
    let p := nd.parent
    let pNd := nodes.getD p ⟨0, 0, 0, 0, 0, 0⟩
    let c := w'.getD (nd.repPos + pNd.strDepth) 0
    if hp : p ≤ cap then
      if hc : c < σ + 2 then
        (collectSTEdgesLoop w' cap σ nodes (u + 1) ((stEdgeKey cap σ p c hp hc, u) :: acc)).bind
          fun out => CostM.charge 6 out
      else
        (collectSTEdgesLoop w' cap σ nodes (u + 1) acc).bind fun out => CostM.charge 4 out
    else
      (collectSTEdgesLoop w' cap σ nodes (u + 1) acc).bind fun out => CostM.charge 4 out
  else
    CostM.charge 1 acc
termination_by nodes.size - u

/-- Deterministic `O((c + 1) * n)` preprocessing stage for `ST(T')`, returning `(sa, isa, lcp, rmq,
nodes, edgeEntries)` ready for FKS hashing of `edgeEntries`. -/
def buildSTDet (T : Array ℕ) (σ c : ℕ) :
    CostM (Array ℕ × Array ℕ × Array ℕ × RMQIndex × Array STNode ×
      List (Fin ((2 * T.size + 3 + 1) * (σ + 2)) × ℕ)) :=
  (buildSuffixArray T c).bind fun sa =>
    (buildInverseSA sa).bind fun isa =>
      (buildKasaiLCP T sa isa).bind fun lcp =>
        (buildRMQ lcp).bind fun rmq =>
          let w' := shift1Sent T
          let sa' := shift1SA T sa
          let lcp' := shift1LCP lcp
          (CostM.charge (3 * T.size + 4) (w', sa', lcp')).bind fun (w', sa', lcp') =>
            (buildSTNodes T.size sa' lcp').bind fun (nodes0, lcpNode) =>
              (fillSlinksLoop T.size sa' isa rmq lcpNode 0 nodes0).bind fun nodes =>
                (collectSTEdgesLoop w' (2 * T.size + 3) σ nodes 1 []).bind fun edges =>
                  CostM.charge 4 (sa, isa, lcp, rmq, nodes, edges)

/-! ## Post-Flush Suffix Tree Structural Corollaries -/

private theorem stFinal_interval_iff {T sa lcp : Array ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList)
    {nodesA : Array STNode} {lcpNodeA : Array ℕ}
    (hfin : STFinalInv T sa lcp nodesA lcpNodeA)
    {u : ℕ} (hu : u < nodesA.size) {t : ℕ} (ht : t ≤ T.size) :
    nodeStr T (nodesA[u]'hu) <+: (shift1Sent T).toList.drop ((shift1SA T sa).getD t 0) ↔
      (nodesA[u]'hu).saLo ≤ t ∧ t ≤ (nodesA[u]'hu).saHi := by
  have hsa_sz : sa.size = T.size := by simpa using hsa.length_eq
  have hc := hfin.node_core u hu
  have hrep_le : (nodesA[u]'hu).repPos ≤ T.size := by
    rw [hc.2.2.1]; exact sa'_getD_le_size hsa (le_trans hc.1 hc.2.1)
  rw [nodeStr_prefix_iff_lcp hrep_le hc.2.2.2.1, hc.2.2.1]
  constructor
  · intro hle
    constructor
    · by_contra hlt
      have hta : t < (nodesA[u]'hu).saLo := by omega
      have hl := hc.2.2.2.2.2.2.2.1 (by omega)
      rw [List.lcpLen_comm] at hle
      have hge := (lcpLen_interval_ge_of_sa_lt hsa hlcp hta (le_trans hc.1 hc.2.1)).mpr hle
        (nodesA[u]'hu).saLo hta le_rfl
      omega
    · by_contra hgt
      have hbt : (nodesA[u]'hu).saHi < t := by omega
      have hl := hc.2.2.2.2.2.2.2.2.1 (by omega)
      have hge := (lcpLen_interval_ge_of_sa_lt hsa hlcp (by omega) ht).mpr hle
        ((nodesA[u]'hu).saHi + 1) (by omega) (by omega)
      omega
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rw [List.lcpLen_self, List.length_drop, shift1Sent_toList]
      simp only [List.length_append, List.length_map, Array.length_toList, List.length_singleton]
      have := hc.2.2.2.1; rw [hc.2.2.1] at this; omega
    · exact (lcpLen_interval_ge_of_sa_lt hsa hlcp hlt ht).mp (fun k hk1 hk2 =>
        hc.2.2.2.2.2.2.2.2.2.1 k hk1 (by omega))

private theorem stFinal_nest_or_eq {T sa lcp : Array ℕ} {nodes : Array STNode} {lcpNode : Array ℕ}
    (hfin : STFinalInv T sa lcp nodes lcpNode)
    {u₁ u₂ : ℕ} (h₁ : u₁ < nodes.size) (h₂ : u₂ < nodes.size)
    {t : ℕ} (ht1 : (nodes[u₁]'h₁).saLo ≤ t ∧ t ≤ (nodes[u₁]'h₁).saHi)
    (ht2 : (nodes[u₂]'h₂).saLo ≤ t ∧ t ≤ (nodes[u₂]'h₂).saHi) :
    ((nodes[u₁]'h₁).strDepth ≤ (nodes[u₂]'h₂).strDepth →
      (nodes[u₁]'h₁).saLo ≤ (nodes[u₂]'h₂).saLo ∧ (nodes[u₂]'h₂).saHi ≤ (nodes[u₁]'h₁).saHi) ∧
    ((nodes[u₁]'h₁).strDepth = (nodes[u₂]'h₂).strDepth → u₁ = u₂) := by
  have hnest : ∀ a b (ha : a < nodes.size) (hb : b < nodes.size),
      (nodes[a]'ha).saLo ≤ t → t ≤ (nodes[a]'ha).saHi →
      (nodes[b]'hb).saLo ≤ t → t ≤ (nodes[b]'hb).saHi →
      (nodes[a]'ha).strDepth ≤ (nodes[b]'hb).strDepth →
      (nodes[a]'ha).saLo ≤ (nodes[b]'hb).saLo ∧ (nodes[b]'hb).saHi ≤ (nodes[a]'ha).saHi := by
    intro a b ha hb ha1 ha2 hb1 hb2 hle
    have hca := hfin.node_core a ha
    have hcb := hfin.node_core b hb
    constructor
    · by_contra hlt
      have hba : (nodes[b]'hb).saLo < (nodes[a]'ha).saLo := by omega
      have h1 := hca.2.2.2.2.2.2.2.1 (by omega)
      have h2 := hcb.2.2.2.2.2.2.2.2.2.1 (nodes[a]'ha).saLo hba (by omega)
      omega
    · by_contra hgt
      have hab : (nodes[a]'ha).saHi < (nodes[b]'hb).saHi := by omega
      have h1 := hca.2.2.2.2.2.2.2.2.1 (by omega)
      have h2 := hcb.2.2.2.2.2.2.2.2.2.1 ((nodes[a]'ha).saHi + 1) (by omega) (by omega)
      omega
  refine ⟨hnest u₁ u₂ h₁ h₂ ht1.1 ht1.2 ht2.1 ht2.2, fun heq => ?_⟩
  have h12 := hnest u₁ u₂ h₁ h₂ ht1.1 ht1.2 ht2.1 ht2.2 (le_of_eq heq)
  have h21 := hnest u₂ u₁ h₂ h₁ ht2.1 ht2.2 ht1.1 ht1.2 (le_of_eq heq.symm)
  exact hfin.inj_lo_dep u₁ u₂ h₁ h₂ (by omega) heq

private theorem stFinal_same_interval_eq {T sa lcp : Array ℕ} {nodes : Array STNode}
    {lcpNode : Array ℕ} (hfin : STFinalInv T sa lcp nodes lcpNode)
    {u₁ u₂ : ℕ} (h₁ : u₁ < nodes.size) (h₂ : u₂ < nodes.size)
    (hlo : (nodes[u₁]'h₁).saLo = (nodes[u₂]'h₂).saLo)
    (hhi : (nodes[u₁]'h₁).saHi = (nodes[u₂]'h₂).saHi)
    (h1ne : u₁ ≠ 0) (h2ne : u₂ ≠ 0) : u₁ = u₂ := by
  have hc1 := hfin.node_core u₁ h₁
  have hc2 := hfin.node_core u₂ h₂
  have hdep : (nodes[u₁]'h₁).strDepth = (nodes[u₂]'h₂).strDepth := by
    rcases eq_or_lt_of_le hc1.1 with heq | hlt
    · have ha := (hc1.2.2.2.2.2.2.2.2.2.2.1 heq).resolve_right h1ne
      have hb := (hc2.2.2.2.2.2.2.2.2.2.2.1 (by omega)).resolve_right h2ne
      rw [hc1.2.2.1] at ha; rw [hc2.2.2.1, ← hlo] at hb; omega
    · obtain ⟨k1, hk1a, hk1b, hk1eq⟩ := hc1.2.2.2.2.2.2.2.2.2.2.2.1 hlt
      obtain ⟨k2, hk2a, hk2b, hk2eq⟩ := hc2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
      have hge1 := hc2.2.2.2.2.2.2.2.2.2.1 k1 (by omega) (by omega)
      have hge2 := hc1.2.2.2.2.2.2.2.2.2.1 k2 (by omega) (by omega)
      omega
  exact hfin.inj_lo_dep u₁ u₂ h₁ h₂ hlo hdep

private theorem stFinal_children_cover {T sa lcp : Array ℕ} {nodes : Array STNode}
    {lcpNode : Array ℕ} (hfin : STFinalInv T sa lcp nodes lcpNode)
    {u : ℕ} (hu : u < nodes.size) {t : ℕ}
    (htlo : (nodes[u]'hu).saLo ≤ t) (hthi : t ≤ (nodes[u]'hu).saHi)
    (hdep : (nodes[u]'hu).strDepth < T.size + 1 - (shift1SA T sa).getD t 0) :
    ∃ v, ∃ (hv : v < nodes.size), v ≠ 0 ∧ (nodes[v]'hv).parent = u ∧
      (nodes[v]'hv).saLo ≤ t ∧ t ≤ (nodes[v]'hv).saHi := by
  have ht_le : t ≤ T.size := le_trans hthi (hfin.node_core u hu).2.1
  obtain ⟨v0, hv0, hv0_lo, hv0_hi, hv0_dep⟩ := hfin.leaves_exist t ht_le
  suffices ∀ d v (hv : v < nodes.size), (nodes[v]'hv).strDepth = d →
      (nodes[v]'hv).saLo ≤ t → t ≤ (nodes[v]'hv).saHi →
      (nodes[u]'hu).strDepth < (nodes[v]'hv).strDepth →
      ∃ c, ∃ (hc : c < nodes.size), c ≠ 0 ∧ (nodes[c]'hc).parent = u ∧
        (nodes[c]'hc).saLo ≤ t ∧ t ≤ (nodes[c]'hc).saHi by
    exact this _ v0 hv0 rfl (by omega) (by omega) (by omega)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hv hvd hvlo hvhi hvgt
    have hvne0 : v ≠ 0 := fun h0 => by
      subst h0
      have := hfin.root_spec.1; rw [stArray_getD_eq_getElem nodes hv] at this; omega
    have hcv := hfin.node_core v hv
    set p := (nodes[v]'hv).parent
    have hp_lt : p < nodes.size := hcv.2.2.2.2.1
    have hp_dep_lt : (nodes[p]'hp_lt).strDepth < (nodes[v]'hv).strDepth := by
      have := hcv.2.2.2.2.2.2.1 hvne0; rwa [stArray_getD_eq_getElem nodes hp_lt] at this
    have hp_par := hcv.2.2.2.2.2.2.2.2.2.2.2.2 hvne0
    rw [stArray_getD_eq_getElem nodes hp_lt] at hp_par
    have hplo : (nodes[p]'hp_lt).saLo ≤ t := le_trans hp_par.1 hvlo
    have hphi : t ≤ (nodes[p]'hp_lt).saHi := le_trans hvhi hp_par.2.1
    rcases lt_trichotomy (nodes[p]'hp_lt).strDepth (nodes[u]'hu).strDepth with hlt | heq | hgt
    · exfalso
      have hvu := (stFinal_nest_or_eq hfin hu hv ⟨htlo, hthi⟩ ⟨hvlo, hvhi⟩).1 (le_of_lt hvgt)
      have hup := (stFinal_nest_or_eq hfin hp_lt hu ⟨hplo, hphi⟩ ⟨htlo, hthi⟩).1 (le_of_lt hlt)
      have hcu := hfin.node_core u hu
      have hlo_eq : (nodes[v]'hv).saLo = (nodes[u]'hu).saLo := by
        by_contra hne
        have h1 : (nodes[p]'hp_lt).saLo < (nodes[v]'hv).saLo := by omega
        have h2 := hp_par.2.2.1 h1
        have h3 := hcu.2.2.2.2.2.2.2.2.2.1 (nodes[v]'hv).saLo (by omega) (by omega)
        omega
      have hhi_eq : (nodes[v]'hv).saHi = (nodes[u]'hu).saHi := by
        by_contra hne
        have h1 : (nodes[v]'hv).saHi < (nodes[p]'hp_lt).saHi := by omega
        have h2 := hp_par.2.2.2 h1
        have h3 := hcu.2.2.2.2.2.2.2.2.2.1 ((nodes[v]'hv).saHi + 1) (by omega) (by omega)
        omega
      have hu_ne0 : u ≠ 0 := fun h0 => by
        subst h0; have := hfin.root_spec.1; rw [stArray_getD_eq_getElem nodes hu] at this; omega
      have hveq := stFinal_same_interval_eq hfin hv hu hlo_eq hhi_eq hvne0 hu_ne0
      subst hveq; omega
    · have hpeq := (stFinal_nest_or_eq hfin hp_lt hu ⟨hplo, hphi⟩ ⟨htlo, hthi⟩).2 heq
      exact ⟨v, hv, hvne0, hpeq, hvlo, hvhi⟩
    · exact ih (nodes[p]'hp_lt).strDepth (by omega) p hp_lt rfl hplo hphi hgt

private theorem stFinal_children_disj_char {T sa lcp : Array ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList)
    {nodes : Array STNode} {lcpNode : Array ℕ}
    (hfin : STFinalInv T sa lcp nodes lcpNode)
    {u₁ u₂ : ℕ} (h₁ : u₁ < nodes.size) (h₂ : u₂ < nodes.size)
    (h1ne0 : u₁ ≠ 0) (h2ne0 : u₂ ≠ 0) (hne : u₁ ≠ u₂)
    (hpar : (nodes[u₁]'h₁).parent = (nodes[u₂]'h₂).parent) :
    let p := (nodes[u₁]'h₁).parent
    let pnd := nodes.getD p ⟨0, 0, 0, 0, 0, 0⟩
    (shift1Sent T).getD ((nodes[u₁]'h₁).repPos + pnd.strDepth) 0 ≠
      (shift1Sent T).getD ((nodes[u₂]'h₂).repPos + pnd.strDepth) 0 := by
  have hc1 := hfin.node_core u₁ h₁
  have hc2 := hfin.node_core u₂ h₂
  set p := (nodes[u₁]'h₁).parent
  have hp_lt : p < nodes.size := hc1.2.2.2.2.1
  have hp1 := hc1.2.2.2.2.2.2.2.2.2.2.2.2 h1ne0
  have hp2 := hc2.2.2.2.2.2.2.2.2.2.2.2.2 h2ne0
  rw [← hpar] at hp2
  have hpd1 : (nodes[p]'hp_lt).strDepth < (nodes[u₁]'h₁).strDepth := by
    have := hc1.2.2.2.2.2.2.1 h1ne0; rwa [stArray_getD_eq_getElem nodes hp_lt] at this
  have hpd2 : (nodes[p]'hp_lt).strDepth < (nodes[u₂]'h₂).strDepth := by
    have := hc2.2.2.2.2.2.2.1 h2ne0; rw [← hpar, stArray_getD_eq_getElem nodes hp_lt] at this
    exact this
  dsimp only
  rw [stArray_getD_eq_getElem nodes hp_lt] at hp1 hp2 ⊢
  have hdisj : (nodes[u₁]'h₁).saHi < (nodes[u₂]'h₂).saLo ∨
      (nodes[u₂]'h₂).saHi < (nodes[u₁]'h₁).saLo := by
    rcases lt_trichotomy (nodes[u₁]'h₁).saLo (nodes[u₂]'h₂).saLo with hlt | heq | hgt
    · left
      have hl := hp2.2.2.1 (by omega)
      by_contra hge
      have := hc1.2.2.2.2.2.2.2.2.2.1 (nodes[u₂]'h₂).saLo hlt (by omega); omega
    · exfalso
      rcases lt_trichotomy (nodes[u₁]'h₁).saHi (nodes[u₂]'h₂).saHi with hlt | heq2 | hgt
      · have hl := hp1.2.2.2 (by omega)
        have := hc2.2.2.2.2.2.2.2.2.2.1 ((nodes[u₁]'h₁).saHi + 1) (by omega) (by omega); omega
      · exact hne (stFinal_same_interval_eq hfin h₁ h₂ heq heq2 h1ne0 h2ne0)
      · have hl := hp2.2.2.2 (by omega)
        have := hc1.2.2.2.2.2.2.2.2.2.1 ((nodes[u₂]'h₂).saHi + 1) (by omega) (by omega); omega
    · right
      have hl := hp1.2.2.1 (by omega)
      by_contra hge
      have := hc2.2.2.2.2.2.2.2.2.2.1 (nodes[u₁]'h₁).saLo hgt (by omega); omega
  have haux : ∀ a b (ha : a < nodes.size) (hb : b < nodes.size),
      (nodes[a]'ha).parent = p → (nodes[b]'hb).parent = p →
      a ≠ 0 → b ≠ 0 → (nodes[a]'ha).saHi < (nodes[b]'hb).saLo →
      (shift1Sent T).getD ((nodes[a]'ha).repPos + (nodes[p]'hp_lt).strDepth) 0 ≠
        (shift1Sent T).getD ((nodes[b]'hb).repPos + (nodes[p]'hp_lt).strDepth) 0 := by
    intro a b ha hb hpa hpb ha0 hb0 hab
    have hca := hfin.node_core a ha
    have hcb := hfin.node_core b hb
    have hpa' := hca.2.2.2.2.2.2.2.2.2.2.2.2 ha0
    have hpb' := hcb.2.2.2.2.2.2.2.2.2.2.2.2 hb0
    rw [hpa, stArray_getD_eq_getElem nodes hp_lt] at hpa'
    rw [hpb, stArray_getD_eq_getElem nodes hp_lt] at hpb'
    have hda : (nodes[p]'hp_lt).strDepth < (nodes[a]'ha).strDepth := by
      have := hca.2.2.2.2.2.2.1 ha0; rwa [hpa, stArray_getD_eq_getElem nodes hp_lt] at this
    have hdb : (nodes[p]'hp_lt).strDepth < (nodes[b]'hb).strDepth := by
      have := hcb.2.2.2.2.2.2.1 hb0; rwa [hpb, stArray_getD_eq_getElem nodes hp_lt] at this
    have hcp := hfin.node_core p hp_lt
    have hlcp_eq : (shift1LCP lcp).getD ((nodes[a]'ha).saHi + 1) 0 = (nodes[p]'hp_lt).strDepth :=
      hpa'.2.2.2 (by omega)
    have hlcp_le : List.lcpLen ((shift1Sent T).toList.drop (nodes[a]'ha).repPos)
        ((shift1Sent T).toList.drop (nodes[b]'hb).repPos) ≤ (nodes[p]'hp_lt).strDepth := by
      rw [hca.2.2.1, hcb.2.2.1]
      by_contra hgt
      have hge := (lcpLen_interval_ge_of_sa_lt hsa hlcp (by omega) (le_trans hcb.1 hcb.2.1)).mpr
        (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)) ((nodes[a]'ha).saHi + 1)
        (by omega) (by omega)
      omega
    have hge_p : (nodes[p]'hp_lt).strDepth ≤
        List.lcpLen ((shift1Sent T).toList.drop (nodes[a]'ha).repPos)
          ((shift1Sent T).toList.drop (nodes[b]'hb).repPos) := by
      rw [hca.2.2.1, hcb.2.2.1]
      exact (lcpLen_interval_ge_of_sa_lt hsa hlcp (by omega) (le_trans hcb.1 hcb.2.1)).mp
        (fun k hk1 hk2 => hcp.2.2.2.2.2.2.2.2.2.1 k (by omega) (by omega))
    have hlt_a : (nodes[a]'ha).repPos + (nodes[p]'hp_lt).strDepth < (shift1Sent T).size := by
      rw [shift1Sent_size]; have := hca.2.2.2.1; omega
    have hlt_b : (nodes[b]'hb).repPos + (nodes[p]'hp_lt).strDepth < (shift1Sent T).size := by
      rw [shift1Sent_size]; have := hcb.2.2.2.1; omega
    intro hch_eq
    have htake : ((shift1Sent T).toList.drop (nodes[a]'ha).repPos).take
          ((nodes[p]'hp_lt).strDepth + 1) =
        ((shift1Sent T).toList.drop (nodes[b]'hb).repPos).take
          ((nodes[p]'hp_lt).strDepth + 1) := by
      have hp_take := (List.le_lcpLen_iff.mp hge_p).2.2
      rw [List.take_succ_eq_append_getElem (by rw [List.length_drop, Array.length_toList]; omega),
        List.take_succ_eq_append_getElem (by rw [List.length_drop, Array.length_toList]; omega),
        hp_take]
      congr 1; congr 1
      simp only [List.getElem_drop, Array.getElem_toList]
      rw [stArray_getD_eq_getElem (shift1Sent T) hlt_a,
        stArray_getD_eq_getElem (shift1Sent T) hlt_b] at hch_eq
      exact hch_eq
    have hge1 : (nodes[p]'hp_lt).strDepth + 1 ≤
        List.lcpLen ((shift1Sent T).toList.drop (nodes[a]'ha).repPos)
          ((shift1Sent T).toList.drop (nodes[b]'hb).repPos) := by
      rw [List.le_lcpLen_iff]
      refine ⟨by rw [List.length_drop, Array.length_toList]; omega,
        by rw [List.length_drop, Array.length_toList]; omega, htake⟩
    omega
  rcases hdisj with h12 | h21
  · exact haux u₁ u₂ h₁ h₂ rfl hpar.symm h1ne0 h2ne0 h12
  · exact (haux u₂ u₁ h₂ h₁ hpar.symm rfl h2ne0 h1ne0 h21).symm

/-! ## Suffix Links and Edge Enumeration Specifications -/

private theorem fillSlinksLoop_spec {T sa isa lcp : Array ℕ} {rmq : RMQIndex}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hsa_isa : ∀ i < T.size, isa.getD i 0 < T.size ∧ sa.getD (isa.getD i 0) 0 = i)
    (hlcp_sz : lcp.size = T.size)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList)
    (hrmq : rmq.Valid lcp)
    {nodes0 : Array STNode} {lcpNode : Array ℕ}
    (hfin : STFinalInv T sa lcp nodes0 lcpNode) :
    ∀ u (nodes : Array STNode) (hu : u ≤ nodes0.size) (hsz : nodes.size = nodes0.size),
      (∀ v (hv : v < nodes0.size),
        (nodes[v]'(by omega)).strDepth = (nodes0[v]'hv).strDepth ∧
        (nodes[v]'(by omega)).saLo = (nodes0[v]'hv).saLo ∧
        (nodes[v]'(by omega)).saHi = (nodes0[v]'hv).saHi ∧
        (nodes[v]'(by omega)).repPos = (nodes0[v]'hv).repPos ∧
        (nodes[v]'(by omega)).parent = (nodes0[v]'hv).parent) →
      (∀ v (hv : v < u),
        let nd := nodes[v]'(by omega)
        (v = 0 ∨ nd.saLo < nd.saHi) →
          ∃ htv : nd.slink < nodes0.size,
            let sl := nodes0[nd.slink]'htv
            (nd.slink = 0 ∨ sl.saLo < sl.saHi) ∧
            sl.strDepth = nd.strDepth - 1 ∧
            nodeStr T sl = (nodeStr T nd).tail) →
      (∀ v (hv : u ≤ v ∧ v < nodes0.size), (nodes[v]'(by omega)).slink = 0) →
      let res := fillSlinksLoop T.size (shift1SA T sa) isa rmq lcpNode u nodes
      ∃ hsz' : res.val.size = nodes0.size,
        res.cost ≤ 32 * (nodes0.size - u) + 1 ∧
        (∀ v (hv : v < nodes0.size),
          (res.val[v]'(hsz'.symm ▸ hv)).strDepth = (nodes0[v]'hv).strDepth ∧
          (res.val[v]'(hsz'.symm ▸ hv)).saLo = (nodes0[v]'hv).saLo ∧
          (res.val[v]'(hsz'.symm ▸ hv)).saHi = (nodes0[v]'hv).saHi ∧
          (res.val[v]'(hsz'.symm ▸ hv)).repPos = (nodes0[v]'hv).repPos ∧
          (res.val[v]'(hsz'.symm ▸ hv)).parent = (nodes0[v]'hv).parent) ∧
        (∀ v (hv : v < nodes0.size),
          let nd := res.val[v]'(hsz'.symm ▸ hv)
          (v = 0 ∨ nd.saLo < nd.saHi) →
            ∃ htv : nd.slink < nodes0.size,
              let sl := nodes0[nd.slink]'htv
              (nd.slink = 0 ∨ sl.saLo < sl.saHi) ∧
              sl.strDepth = nd.strDepth - 1 ∧
              nodeStr T sl = (nodeStr T nd).tail) := by
  have hsa_sz : sa.size = T.size := by simpa using hsa.length_eq
  intro u
  induction hrem : nodes0.size - u generalizing u with
  | zero =>
    intro nodes hu hsz heq hprev _
    have hueq : u = nodes0.size := by omega
    subst hueq
    unfold fillSlinksLoop
    have hnot : ¬ nodes0.size < nodes.size := by omega
    simp only [hnot, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, heq, hprev⟩
  | succ rem ih =>
    intro nodes hu hsz heq hprev hzero
    have hu_lt : u < nodes0.size := by omega
    have hu_lt' : u < nodes.size := by omega
    have hcu := hfin.node_core u hu_lt
    have hequ := heq u hu_lt
    set nd := nodes[u]'hu_lt'
    by_cases hcond : nd.saLo < nd.saHi ∧ 2 ≤ nd.strDepth
    · have hstep : fillSlinksLoop T.size (shift1SA T sa) isa rmq lcpNode u nodes =
          let i1 := (shift1SA T sa).getD nd.saLo 0
          let i2 := (shift1SA T sa).getD nd.saHi 0
          let q1 := isa.getD (i1 + 1) 0
          let q2 := isa.getD (i2 + 1) 0
          (queryRMQ rmq (min q1 q2 + 1) (max q1 q2)).bind fun p =>
            let sl := lcpNode.getD (p + 1) 0
            let nodes' := nodes.setIfInBounds u { nd with slink := sl }
            (fillSlinksLoop T.size (shift1SA T sa) isa rmq lcpNode (u + 1) nodes').bind fun out =>
              CostM.charge 8 out := by
        conv_lhs => unfold fillSlinksLoop
        split_ifs
        dsimp only
        split_ifs with h2
        · rfl
        · exact absurd hcond h2
      dsimp only
      rw [hstep]
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      set i1 := (shift1SA T sa).getD nd.saLo 0
      set i2 := (shift1SA T sa).getD nd.saHi 0
      have hlo_lt_hi : (nodes0[u]'hu_lt).saLo < (nodes0[u]'hu_lt).saHi := by
        rw [← hequ.2.1, ← hequ.2.2.1]; exact hcond.1
      have hdep2 : 2 ≤ (nodes0[u]'hu_lt).strDepth := by rw [← hequ.1]; exact hcond.2
      have hlo_pos : 1 ≤ (nodes0[u]'hu_lt).saLo := by
        by_contra h0
        have hlo0 : (nodes0[u]'hu_lt).saLo = 0 := by omega
        have hl1 : (shift1LCP lcp).getD 1 0 = 0 := by
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem
              (by simp [shift1LCP_eq_append, hlcp_sz]; have := hcu.2.1; omega),
            Option.getD_some]
          have h1 : (shift1LCP lcp)[1]'(by
              simp [shift1LCP_eq_append, hlcp_sz]; have := hcu.2.1; omega) =
              lcp.toList[0]'(by rw [Array.length_toList, hlcp_sz]; have := hcu.2.1; omega) := by
            simp [shift1LCP_eq_append]
          rw [h1, List.getElem_of_eq hlcp _, getElem_lcpArray_zero]
        have := hcu.2.2.2.2.2.2.2.2.2.1 1 (by omega) (by omega)
        omega
      have hlcp_i12 : List.lcpLen ((shift1Sent T).toList.drop i1)
          ((shift1Sent T).toList.drop i2) = (nodes0[u]'hu_lt).strDepth := by
        dsimp only [i1, i2]; rw [hequ.2.1, hequ.2.2.1]
        apply Nat.le_antisymm
        · obtain ⟨k, hk1, hk2, hkeq⟩ := hcu.2.2.2.2.2.2.2.2.2.2.2.1 hlo_lt_hi
          by_contra hgt
          have := (lcpLen_interval_ge_of_sa_lt hsa hlcp hlo_lt_hi hcu.2.1).mpr
            (show (nodes0[u]'hu_lt).strDepth + 1 ≤ _ by omega) k hk1 hk2
          omega
        · exact (lcpLen_interval_ge_of_sa_lt hsa hlcp hlo_lt_hi hcu.2.1).mp
            (fun k hk1 hk2 => hcu.2.2.2.2.2.2.2.2.2.1 k hk1 hk2)
      have hsa1_get : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ T.size),
          (shift1SA T sa).toList[m]'(by simp [shift1SA_eq_append, hsa_sz]; omega) =
          sa.toList[m - 1]'(by simp [hsa_sz]; omega) := fun m hm1 hm2 => by
        cases m with | zero => omega | succ m' => simp [shift1SA_eq_append]
      have hi1_lt : i1 < T.size := by
        dsimp only [i1]; rw [hequ.2.1, sa'_getD_eq hsa_sz (le_trans hcu.1 hcu.2.1)]
        rw [hsa1_get _ hlo_pos (le_trans hcu.1 hcu.2.1)]
        exact hsa.getElem_lt (r := (nodes0[u]'hu_lt).saLo - 1) (by simp [hsa_sz]; omega)
      have hi2_lt : i2 < T.size := by
        dsimp only [i2]; rw [hequ.2.2.1, sa'_getD_eq hsa_sz hcu.2.1]
        rw [hsa1_get _ (by omega) hcu.2.1]
        exact hsa.getElem_lt (r := (nodes0[u]'hu_lt).saHi - 1) (by simp [hsa_sz]; omega)
      have hi1_ne_i2 : i1 ≠ i2 := by
        intro heqi
        have h1 : (shift1SA T sa).toList[(nodes0[u]'hu_lt).saLo]'(by
            simp [shift1SA_eq_append, hsa_sz]; omega) =
            (shift1SA T sa).toList[(nodes0[u]'hu_lt).saHi]'(by
              simp [shift1SA_eq_append, hsa_sz]; omega) := by
          rw [← sa'_getD_eq hsa_sz (le_trans hcu.1 hcu.2.1), ← sa'_getD_eq hsa_sz hcu.2.1,
            ← hequ.2.1, ← hequ.2.2.1]; exact heqi
        have := ((shift1SA_isSuffixArray hsa).getElem_eq_getElem_iff
          (r := (nodes0[u]'hu_lt).saLo) (r' := (nodes0[u]'hu_lt).saHi)
          (by simp [shift1SA_eq_append, hsa_sz]; omega)
          (by simp [shift1SA_eq_append, hsa_sz]; omega)).mp h1
        omega
      have hlcp_T12 : List.lcpLen (T.toList.drop i1) (T.toList.drop i2) =
          (nodes0[u]'hu_lt).strDepth := by
        rw [drop_shift1Sent T (le_of_lt hi1_lt), drop_shift1Sent T (le_of_lt hi2_lt),
          lcpLen_shift1Sent_of_ne] at hlcp_i12
        · exact hlcp_i12
        · intro heqd; have := congrArg List.length heqd; simp at this; omega
      have hlen_lcp1 := List.lcpLen_le_length_left (T.toList.drop i1) (T.toList.drop i2)
      have hlen_lcp2 := List.lcpLen_le_length_right (T.toList.drop i1) (T.toList.drop i2)
      simp only [List.length_drop, Array.length_toList] at hlen_lcp1 hlen_lcp2
      have hi1_s : i1 + 1 < T.size := by omega
      have hi2_s : i2 + 1 < T.size := by omega
      have hlcp_tail : List.lcpLen (T.toList.drop (i1 + 1)) (T.toList.drop (i2 + 1)) =
          (nodes0[u]'hu_lt).strDepth - 1 := by
        have hd1 : T.toList.drop i1 = T[i1]'hi1_lt :: T.toList.drop (i1 + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simpa using hi1_lt)]; rfl
        have hd2 : T.toList.drop i2 = T[i2]'hi2_lt :: T.toList.drop (i2 + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simpa using hi2_lt)]; rfl
        rw [hd1, hd2, List.lcpLen_cons_cons] at hlcp_T12
        by_cases hc_eq : T[i1]'hi1_lt = T[i2]'hi2_lt
        · simp only [hc_eq, ↓reduceIte] at hlcp_T12; omega
        · simp only [hc_eq, ↓reduceIte] at hlcp_T12; omega
      set q1 := isa.getD (i1 + 1) 0
      set q2 := isa.getD (i2 + 1) 0
      obtain ⟨hq1_lt, hsq1⟩ := hsa_isa (i1 + 1) hi1_s
      obtain ⟨hq2_lt, hsq2⟩ := hsa_isa (i2 + 1) hi2_s
      have hq_ne : q1 ≠ q2 := fun e => by
        have : i1 + 1 = i2 + 1 := by rw [← hsq1, ← hsq2]; dsimp only [q1, q2] at e; rw [e]
        omega
      obtain ⟨hp1, hp2, hp3, hqc⟩ := queryRMQ_spec hrmq (l := min q1 q2 + 1) (r := max q1 q2)
        (by omega) (by rw [hlcp_sz]; omega)
      set p := (queryRMQ rmq (min q1 q2 + 1) (max q1 q2)).val
      have hp_lt_n : p < T.size := by omega
      have hlcp_p_eq : lcp.getD p 0 = (nodes0[u]'hu_lt).strDepth - 1 := by
        obtain ⟨hall, rMin, hrMin_lt, hrMin_a, hrMin_b, hrMin_eq⟩ :=
          lcpLen_suffix_interval_min hsa (a := min q1 q2) (b := max q1 q2)
            (by omega) (by simp [hsa_sz]; omega)
        have hswap : List.lcpLen (T.toList.drop (sa.toList[min q1 q2]'(by simp [hsa_sz]; omega)))
            (T.toList.drop (sa.toList[max q1 q2]'(by simp [hsa_sz]; omega))) =
            List.lcpLen (T.toList.drop (i1 + 1)) (T.toList.drop (i2 + 1)) := by
          have hg : ∀ r (hr : r < T.size),
              sa.toList[r]'(by simp [hsa_sz]; omega) = sa.getD r 0 := by
            intro r hr; rw [Array.getElem_toList, stArray_getD_eq_getElem sa (by omega)]
          rw [hg _ (by omega), hg _ (by omega)]
          by_cases hle : q1 ≤ q2
          · rw [Nat.min_eq_left hle, Nat.max_eq_right hle, hsq1, hsq2]
          · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), hsq1, hsq2,
              List.lcpLen_comm]
        have hlcp_get : ∀ r (hr : r < lcp.size),
            lcp.getD r 0 = (lcpArray T.toList sa.toList)[r]'(by rw [← hlcp]; simpa using hr) := by
          intro r hr
          rw [stArray_getD_eq_getElem lcp hr, ← Array.getElem_toList]; congr 1
        have hle1 : lcp.getD p 0 ≤ (nodes0[u]'hu_lt).strDepth - 1 := by
          rw [← hlcp_tail, ← hswap, ← hrMin_eq]
          have h1 := hp3 rMin (by simp [hsa_sz] at hrMin_lt; omega) hrMin_a hrMin_b
          rw [← stArray_getD_eq_getElem lcp (by simp [hsa_sz] at hrMin_lt; omega),
            hlcp_get rMin (by simp [hsa_sz] at hrMin_lt; omega)] at h1
          exact h1
        have hle2 : (nodes0[u]'hu_lt).strDepth - 1 ≤ lcp.getD p 0 := by
          rw [← hlcp_tail, ← hswap, hlcp_get p (by omega)]
          exact hall p (by simp [hsa_sz]; omega) (by omega) hp2
        omega
      set sl := lcpNode.getD (p + 1) 0
      obtain ⟨hsl_lt, hsl_dep, hsl_lo, hsl_hi⟩ := hfin.lcpNode_spec (p + 1) (by omega) (by omega)
      have hlcp'_p1 : (shift1LCP lcp).getD (p + 1) 0 = lcp.getD p 0 := by
        rw [stArray_getD_eq_getElem (shift1LCP lcp) (by simp [shift1LCP_eq_append, hlcp_sz]; omega),
          stArray_getD_eq_getElem lcp (by omega)]
        simp [shift1LCP_eq_append]
      have hsl_dep_eq : (nodes0[sl]'hsl_lt).strDepth = (nodes0[u]'hu_lt).strDepth - 1 := by
        dsimp only [sl] at hsl_dep ⊢; rw [hsl_dep, hlcp'_p1, hlcp_p_eq]
      have hmin_le_q1 : min q1 q2 ≤ q1 := Nat.min_le_left _ _
      have hq1_le_max : q1 ≤ max q1 q2 := Nat.le_max_left _ _
      have hq1_in_sl : (nodes0[sl]'hsl_lt).saLo ≤ q1 + 1 ∧ q1 + 1 ≤ (nodes0[sl]'hsl_lt).saHi := by
        have hge_all : ∀ k, min q1 q2 + 1 < k → k ≤ max q1 q2 + 1 →
            (nodes0[u]'hu_lt).strDepth - 1 ≤ (shift1LCP lcp).getD k 0 := by
          intro k hk1 hk2
          have h1 : (shift1LCP lcp).getD k 0 = lcp.getD (k - 1) 0 := by
            cases k with
            | zero => omega
            | succ m =>
              rw [stArray_getD_eq_getElem (shift1LCP lcp)
                (by simp [shift1LCP_eq_append, hlcp_sz]; omega),
                stArray_getD_eq_getElem lcp (by omega)]
              simp [shift1LCP_eq_append]
          rw [h1, ← hlcp_p_eq]
          have hrm := hp3 (k - 1) (by omega) (by omega) (by omega)
          rwa [← stArray_getD_eq_getElem lcp (by omega)] at hrm
        have hcsl := hfin.node_core sl hsl_lt
        have hsl_l := hcsl.2.2.2.2.2.2.2.1
        have hsl_r := hcsl.2.2.2.2.2.2.2.2.1
        have hsl_hi_le := hcsl.2.1
        have hsl_lo' : (nodes0[sl]'hsl_lt).saLo ≤ p := hsl_lo
        have hsl_hi' : p + 1 ≤ (nodes0[sl]'hsl_lt).saHi := hsl_hi
        clear hcu hcsl
        constructor
        · by_contra hlt
          have h1 := hsl_l (by omega)
          have h2 := hge_all (nodes0[sl]'hsl_lt).saLo (by omega) (by omega)
          omega
        · by_contra hgt
          have h1 := hsl_r (by omega)
          have h2 := hge_all ((nodes0[sl]'hsl_lt).saHi + 1) (by omega) (by omega)
          omega
      have hsl_str_eq : nodeStr T (nodes0[sl]'hsl_lt) = (nodeStr T nd).tail := by
        have hpref_sl : nodeStr T (nodes0[sl]'hsl_lt) <+:
            (shift1Sent T).toList.drop ((shift1SA T sa).getD (q1 + 1) 0) :=
          (stFinal_interval_iff hsa hlcp hfin hsl_lt (by omega)).mpr hq1_in_sl
        have hsa'_q1 : (shift1SA T sa).getD (q1 + 1) 0 = i1 + 1 := by
          rw [stArray_getD_eq_getElem (shift1SA T sa) (by simp [shift1SA_eq_append, hsa_sz]; omega)]
          have hget_app : (shift1SA T sa)[q1 + 1]'(by simp [shift1SA_eq_append, hsa_sz]; omega) =
              sa[q1]'(by omega) := by
            simp only [shift1SA_eq_append]
            rw [Array.getElem_append_right (by simp)]
            simp
          rw [hget_app, ← stArray_getD_eq_getElem sa (by omega)]
          exact hsq1
        rw [hsa'_q1] at hpref_sl
        have hlen_sl : (nodeStr T (nodes0[sl]'hsl_lt)).length = (nodes0[u]'hu_lt).strDepth - 1 := by
          simp only [nodeStr_eq_take_drop]
          rw [List.length_take, List.length_drop, shift1Sent_toList]
          have := (hfin.node_core sl hsl_lt).2.2.2.1
          simp only [List.length_append, List.length_map, Array.length_toList,
            List.length_singleton]
          omega
        have hpref_eq : nodeStr T (nodes0[sl]'hsl_lt) =
            ((shift1Sent T).toList.drop (i1 + 1)).take ((nodes0[u]'hu_lt).strDepth - 1) := by
          obtain ⟨rest, hrest⟩ := hpref_sl
          rw [← hrest, List.take_append_of_le_length (by omega), ← hlen_sl, List.take_length]
        rw [hpref_eq]
        simp only [nodeStr_eq_take_drop]
        have hrep_eq : nd.repPos = i1 := by
          dsimp only [i1]; rw [hequ.2.2.2.1, hequ.2.1]; exact hcu.2.2.1
        rw [hrep_eq, hequ.1, ← List.drop_one, List.drop_take, List.drop_drop, Nat.add_comm i1 1]
      set nodes' := nodes.setIfInBounds u { nd with slink := sl }
      have hsz' : nodes'.size = nodes0.size := by rw [Array.size_setIfInBounds, hsz]
      have hrem1 : nodes0.size - (u + 1) = rem := by clear hcu hequ hcond; omega
      have hu1_le : u + 1 ≤ nodes0.size := by clear hcu hequ hcond; omega
      obtain ⟨r1, r2, r3, r4⟩ := ih (u + 1) hrem1 nodes' hu1_le hsz'
        (fun v hv => by
          by_cases hvu : v = u
          · subst hvu; dsimp only [nodes']
            rw [Array.getElem_setIfInBounds_self]; exact hequ
          · dsimp only [nodes']
            rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hvu)]; exact heq v hv)
        (fun v hv hint => by
          by_cases hvu : v = u
          · subst hvu; dsimp only [nodes'] at hint ⊢
            rw [Array.getElem_setIfInBounds_self]
            refine ⟨hsl_lt, Or.inr (by dsimp only [sl]; omega),
              by rw [hsl_dep_eq, hequ.1], hsl_str_eq⟩
          · dsimp only [nodes'] at hint ⊢
            rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hvu)] at hint ⊢
            exact hprev v (by omega) hint)
        (fun v hv => by
          dsimp only [nodes']
          rw [Array.getElem_setIfInBounds_ne (by omega) (by omega)]
          exact hzero v ⟨by omega, hv.2⟩)
      dsimp only [nodes', sl, p, q1, q2, i1, i2] at hqc r2 ⊢
      exact ⟨r1, by clear hcu hequ hcond hsl_str_eq hq1_in_sl hsl_dep_eq hlcp_p_eq; omega, r3, r4⟩
    · have hstep : fillSlinksLoop T.size (shift1SA T sa) isa rmq lcpNode u nodes =
          (fillSlinksLoop T.size (shift1SA T sa) isa rmq lcpNode (u + 1) nodes).bind fun out =>
            CostM.charge 3 out := by
        conv_lhs => unfold fillSlinksLoop
        split_ifs
        dsimp only
        split_ifs with h2
        · exact absurd h2 hcond
        · rfl
      dsimp only
      rw [hstep]
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      have hrem' : nodes0.size - (u + 1) = rem := by clear hcu hequ hcond; omega
      have hu1_le : u + 1 ≤ nodes0.size := by clear hcu hequ hcond; omega
      obtain ⟨r1, r2, r3, r4⟩ := ih (u + 1) hrem' nodes hu1_le hsz heq
        (fun v hv hint => by
          by_cases hvu : v = u
          · subst hvu
            have hcond' : ¬ ((nodes[v]'hu_lt').saLo < (nodes[v]'hu_lt').saHi ∧
                2 ≤ (nodes[v]'hu_lt').strDepth) := hcond
            have hs0 : (nodes[v]'hu_lt').slink = 0 := hzero v ⟨le_rfl, hu_lt⟩
            have hdep_le1 : (nodes[v]'hu_lt').strDepth ≤ 1 := by
              rcases hint with rfl | hlt
              · have := hfin.root_spec.1; rw [stArray_getD_eq_getElem nodes0 hu_lt] at this
                rw [hequ.1]; omega
              · by_contra hge; exact hcond' ⟨hlt, by omega⟩
            have hget_sl : nodes0[(nodes[v]'hu_lt').slink]'(by rw [hs0]; exact hfin.nodes_pos) =
                nodes0[0]'hfin.nodes_pos := by congr 1
            refine ⟨by rw [hs0]; exact hfin.nodes_pos, Or.inl hs0, ?_, ?_⟩
            · rw [hget_sl, ← stArray_getD_eq_getElem nodes0 hfin.nodes_pos, hfin.root_spec.1]
              exact Nat.sub_eq_zero_of_le hdep_le1 |>.symm
            · rw [hget_sl, ← stArray_getD_eq_getElem nodes0 hfin.nodes_pos
                (d := ⟨0, 0, 0, 0, 0, 0⟩)]
              simp only [nodeStr_eq_take_drop]
              rw [hfin.root_spec.1, List.take_zero]
              have hlen_le1 :
                  (((shift1Sent T).toList.drop (nodes[v]'hu_lt').repPos).take
                    (nodes[v]'hu_lt').strDepth).length ≤ 1 := by
                rw [List.length_take]; exact le_trans (Nat.min_le_left _ _) hdep_le1
              cases hlist : ((shift1Sent T).toList.drop (nodes[v]'hu_lt').repPos).take
                  (nodes[v]'hu_lt').strDepth with
              | nil => rfl
              | cons a l =>
                rw [hlist] at hlen_le1
                cases l with | nil => rfl | cons _ _ => simp at hlen_le1
          · exact hprev v (by omega) hint)
        (fun v hv => hzero v ⟨by omega, hv.2⟩)
      exact ⟨r1, by clear hcu hequ hcond; omega, r3, r4⟩

private theorem shift1Sent_getD_lt_sigma {T : Array ℕ} {σ : ℕ}
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ) {k : ℕ} (hk : k < (shift1Sent T).size) :
    (shift1Sent T).getD k 0 < σ + 2 := by
  rw [stArray_getD_eq_getElem (shift1Sent T) hk]
  rw [shift1Sent_size] at hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
  · rw [shift1Sent_getElem_lt T hlt]; have := hTσ k hlt; omega
  · rw [shift1Sent_getElem_end T]; omega

private theorem collectSTEdgesLoop_spec {T sa lcp : Array ℕ} {σ : ℕ}
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ)
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList)
    {nodes0 nodes : Array STNode} {lcpNode : Array ℕ}
    (hfin : STFinalInv T sa lcp nodes0 lcpNode)
    (hsz : nodes.size = nodes0.size)
    (heq : ∀ v (hv : v < nodes0.size),
      (nodes[v]'(by omega)).strDepth = (nodes0[v]'hv).strDepth ∧
      (nodes[v]'(by omega)).saLo = (nodes0[v]'hv).saLo ∧
      (nodes[v]'(by omega)).saHi = (nodes0[v]'hv).saHi ∧
      (nodes[v]'(by omega)).repPos = (nodes0[v]'hv).repPos ∧
      (nodes[v]'(by omega)).parent = (nodes0[v]'hv).parent) :
    let cap := 2 * T.size + 3
    ∀ u (acc : List (Fin ((cap + 1) * (σ + 2)) × ℕ)) (hu1 : 1 ≤ u) (hule : u ≤ nodes.size),
      (acc.map Prod.fst).Nodup →
      (∀ e ∈ acc, ∃ v, ∃ (hv : v < u), 1 ≤ v ∧ e.2 = v ∧
        let nd := nodes0[v]'(by omega)
        let pnd := nodes0.getD nd.parent ⟨0, 0, 0, 0, 0, 0⟩
        e.1.val = nd.parent * (σ + 2) + (shift1Sent T).getD (nd.repPos + pnd.strDepth) 0) →
      (∀ v (hv : 1 ≤ v ∧ v < u),
        ∃ e ∈ acc, e.2 = v ∧
          let nd := nodes0[v]'(by omega)
          let pnd := nodes0.getD nd.parent ⟨0, 0, 0, 0, 0, 0⟩
          e.1.val = nd.parent * (σ + 2) + (shift1Sent T).getD (nd.repPos + pnd.strDepth) 0) →
      let res := collectSTEdgesLoop (shift1Sent T) cap σ nodes u acc
      res.val.length = acc.length + (nodes.size - u) ∧
      res.cost ≤ 6 * (nodes.size - u) + 1 ∧
      (res.val.map Prod.fst).Nodup ∧
      (∀ e ∈ res.val, ∃ v, ∃ (hv : v < nodes0.size), 1 ≤ v ∧ e.2 = v ∧
        let nd := nodes0[v]'hv
        let pnd := nodes0.getD nd.parent ⟨0, 0, 0, 0, 0, 0⟩
        e.1.val = nd.parent * (σ + 2) + (shift1Sent T).getD (nd.repPos + pnd.strDepth) 0) ∧
      (∀ v (hv : 1 ≤ v ∧ v < nodes0.size),
        ∃ e ∈ res.val, e.2 = v ∧
          let nd := nodes0[v]'hv.2
          let pnd := nodes0.getD nd.parent ⟨0, 0, 0, 0, 0, 0⟩
          e.1.val = nd.parent * (σ + 2) + (shift1Sent T).getD (nd.repPos + pnd.strDepth) 0) := by
  dsimp only
  set cap := 2 * T.size + 3
  intro u
  induction hrem : nodes.size - u generalizing u with
  | zero =>
    intro acc hu1 hule hnd hmem hcov
    have hueq : u = nodes.size := by omega
    subst hueq
    unfold collectSTEdgesLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge, Nat.add_zero]
    exact ⟨trivial, by omega, hnd, fun e he => by
        obtain ⟨v, hv, hv1, h2, hkey⟩ := hmem e he
        exact ⟨v, by omega, hv1, h2, hkey⟩,
      fun v hv => hcov v ⟨hv.1, by omega⟩⟩
  | succ rem ih =>
    intro acc hu1 hule hnd hmem hcov
    have hu_lt : u < nodes.size := by omega
    have hu_lt0 : u < nodes0.size := by omega
    unfold collectSTEdgesLoop
    simp only [hu_lt, ↓reduceDIte]
    have hcu := hfin.node_core u hu_lt0
    have hequ := heq u hu_lt0
    set p := (nodes[u]'hu_lt).parent
    have hp_eq : p = (nodes0[u]'hu_lt0).parent := hequ.2.2.2.2
    have hp_lt0 : p < nodes0.size := by rw [hp_eq]; exact hcu.2.2.2.2.1
    have hp_le : p ≤ cap := by have := hfin.nodes_le; omega
    have hpNd_dep : (nodes.getD p ⟨0, 0, 0, 0, 0, 0⟩).strDepth =
        (nodes0.getD (nodes0[u]'hu_lt0).parent ⟨0, 0, 0, 0, 0, 0⟩).strDepth := by
      rw [stArray_getD_eq_getElem nodes (by omega), (heq p hp_lt0).1,
        ← stArray_getD_eq_getElem nodes0 hp_lt0 (d := ⟨0, 0, 0, 0, 0, 0⟩), hp_eq]
    set c := (shift1Sent T).getD ((nodes[u]'hu_lt).repPos +
      (nodes.getD p ⟨0, 0, 0, 0, 0, 0⟩).strDepth) 0
    have hc_eq : c = (shift1Sent T).getD ((nodes0[u]'hu_lt0).repPos +
        (nodes0.getD (nodes0[u]'hu_lt0).parent ⟨0, 0, 0, 0, 0, 0⟩).strDepth) 0 := by
      dsimp only [c]; rw [hequ.2.2.2.1, hpNd_dep]
    have hidx_lt : (nodes[u]'hu_lt).repPos + (nodes.getD p ⟨0, 0, 0, 0, 0, 0⟩).strDepth <
        (shift1Sent T).size := by
      rw [shift1Sent_size, hequ.2.2.2.1, hpNd_dep]
      have hpd := hcu.2.2.2.2.2.2.1 (by omega)
      have hbd := hcu.2.2.2.1; omega
    have hc_lt : c < σ + 2 := shift1Sent_getD_lt_sigma hTσ hidx_lt
    simp only [hp_le, hc_lt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set key := stEdgeKey cap σ p c hp_le hc_lt
    have hnotin : key ∉ acc.map Prod.fst := by
      intro hm
      obtain ⟨e, he, hkf⟩ := List.mem_map.mp hm
      obtain ⟨v, hv, hv1, _, heval⟩ := hmem e he
      have hv_lt0 : v < nodes0.size := by omega
      have hkey_val : e.1.val = p * (σ + 2) + c := by rw [hkf]; rfl
      rw [heval] at hkey_val
      have hv_idx_lt : (nodes0[v]'hv_lt0).repPos +
          (nodes0.getD (nodes0[v]'hv_lt0).parent ⟨0, 0, 0, 0, 0, 0⟩).strDepth <
          (shift1Sent T).size := by
        rw [shift1Sent_size]
        have hcv := hfin.node_core v hv_lt0
        have := hcv.2.2.2.2.2.2.1 (by omega); have := hcv.2.2.2.1; omega
      have hcv_lt : (shift1Sent T).getD ((nodes0[v]'hv_lt0).repPos +
          (nodes0.getD (nodes0[v]'hv_lt0).parent ⟨0, 0, 0, 0, 0, 0⟩).strDepth) 0 < σ + 2 :=
        shift1Sent_getD_lt_sigma hTσ hv_idx_lt
      have hpar_eq : (nodes0[v]'hv_lt0).parent = (nodes0[u]'hu_lt0).parent := by
        rw [← hp_eq]
        by_contra hne_p
        rcases lt_or_gt_of_ne hne_p with hlt | hgt
        · have h1 := Nat.mul_le_mul_right (σ + 2) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at h1; omega
        · have h1 := Nat.mul_le_mul_right (σ + 2) (Nat.succ_le_of_lt hgt)
          rw [Nat.succ_mul] at h1; omega
      have hch_eq : (shift1Sent T).getD ((nodes0[v]'hv_lt0).repPos +
          (nodes0.getD (nodes0[v]'hv_lt0).parent ⟨0, 0, 0, 0, 0, 0⟩).strDepth) 0 =
          (shift1Sent T).getD ((nodes0[u]'hu_lt0).repPos +
            (nodes0.getD (nodes0[u]'hu_lt0).parent ⟨0, 0, 0, 0, 0, 0⟩).strDepth) 0 := by
        have hmul_eq : (nodes0[v]'hv_lt0).parent * (σ + 2) = p * (σ + 2) := by
          rw [hpar_eq, hp_eq]
        rw [hmul_eq] at hkey_val
        rw [← hc_eq]; omega
      have hdisj := stFinal_children_disj_char hsa hlcp hfin hv_lt0 hu_lt0
        (by omega) (by omega) (by omega) hpar_eq
      dsimp only at hdisj
      rw [← hpar_eq] at hch_eq
      exact hdisj hch_eq
    obtain ⟨r1, r2, r3, r4, r5⟩ :=
      ih (u + 1) (by rw [Nat.sub_add_eq, hrem]; rfl) ((key, u) :: acc) (by omega) (by omega)
      (List.nodup_cons.mpr ⟨hnotin, hnd⟩)
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | heacc
        · exact ⟨u, Nat.lt_succ_self u, hu1, rfl, by
            change p * (σ + 2) + c = _; rw [hp_eq, hc_eq]⟩
        · obtain ⟨v, hv, hv1, h2, hk⟩ := hmem e heacc
          exact ⟨v, by omega, hv1, h2, hk⟩)
      (fun v hv => by
        by_cases hvu : v = u
        · subst hvu
          exact ⟨(key, v), List.mem_cons_self, rfl, by
            change p * (σ + 2) + c = _; rw [hp_eq, hc_eq]⟩
        · obtain ⟨e, he, h2, hk⟩ := hcov v ⟨hv.1, by omega⟩
          exact ⟨e, List.mem_cons_of_mem _ he, h2, hk⟩)
    simp only [List.length_cons] at r1
    exact ⟨by omega, by omega, r3, r4, r5⟩

private theorem st_goEdge_valid {T sa isa lcp : Array ℕ} {σ : ℕ} {rmq : RMQIndex}
    {nodes0 nodes : Array STNode} {lcpNode : Array ℕ}
    {edgeEntries : List (Fin ((2 * T.size + 3 + 1) * (σ + 2)) × ℕ)}
    {dict : FKSDict ((2 * T.size + 3 + 1) * (σ + 2)) ℕ}
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ)
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp_list : lcp.toList = lcpArray T.toList sa.toList)
    (hfin : STFinalInv T sa lcp nodes0 lcpNode)
    (hnodes_sz : nodes.size = nodes0.size)
    (hnodes_eq : ∀ v (hv : v < nodes0.size),
      (nodes[v]'(by omega)).strDepth = (nodes0[v]'hv).strDepth ∧
      (nodes[v]'(by omega)).saLo = (nodes0[v]'hv).saLo ∧
      (nodes[v]'(by omega)).saHi = (nodes0[v]'hv).saHi ∧
      (nodes[v]'(by omega)).repPos = (nodes0[v]'hv).repPos ∧
      (nodes[v]'(by omega)).parent = (nodes0[v]'hv).parent)
    (hed_mem : ∀ e ∈ edgeEntries, ∃ v, ∃ (hv : v < nodes0.size), 1 ≤ v ∧ e.2 = v ∧
      let nd := nodes0[v]'hv
      let pnd := nodes0.getD nd.parent ⟨0, 0, 0, 0, 0, 0⟩
      e.1.val = nd.parent * (σ + 2) + (shift1Sent T).getD (nd.repPos + pnd.strDepth) 0)
    (hed_cov : ∀ v (hv : 1 ≤ v ∧ v < nodes0.size), ∃ e ∈ edgeEntries, e.2 = v ∧
      let nd := nodes0[v]'hv.2
      let pnd := nodes0.getD nd.parent ⟨0, 0, 0, 0, 0, 0⟩
      e.1.val = nd.parent * (σ + 2) + (shift1Sent T).getD (nd.repPos + pnd.strDepth) 0)
    (hdict_val : dict.Valid edgeEntries) :
    let st : SuffixTree := ⟨T, σ, sa, isa, lcp, rmq, 2 * T.size + 3, nodes, dict⟩
    ∀ u (hu : u < nodes.size) c,
      match (st.goEdge u c).val with
      | some v =>
        ∃ hv : v < nodes.size,
          (nodes[u]'hu).strDepth < (nodes[v]'hv).strDepth ∧
          nodeStr T (nodes[u]'hu) ++ [c] <+: nodeStr T (nodes[v]'hv) ∧
          ∀ r ≤ T.size,
            (nodeStr T (nodes[u]'hu) ++ [c] <+:
              (shift1Sent T).toList.drop ((shift1SA T sa).getD r 0)) ↔
            (nodes[v]'hv).saLo ≤ r ∧ r ≤ (nodes[v]'hv).saHi
      | none =>
        ∀ r ≤ T.size,
          ¬ (nodeStr T (nodes[u]'hu) ++ [c] <+:
            (shift1Sent T).toList.drop ((shift1SA T sa).getD r 0)) := by
  have hns := hfin.nodes_le
  have hnodeStr_eq : ∀ u (hu : u < nodes0.size),
      nodeStr T (nodes[u]'(by omega)) = nodeStr T (nodes0[u]'hu) := fun u hu => by
    simp only [nodeStr_eq_take_drop]; rw [(hnodes_eq u hu).1, (hnodes_eq u hu).2.2.2.1]
  intro st u hu c
  have hu0 : u < nodes0.size := by omega
  have hu_le : u ≤ 2 * T.size + 3 := by omega
  rw [SuffixTree.goEdge_val]
  dsimp only [st]
  simp only [hu_le, ↓reduceDIte]
  by_cases hcσ : c < σ + 2
  · simp only [hcσ, ↓reduceDIte]
    rw [hdict_val.2.1 (stEdgeKey (2 * T.size + 3) σ u c hu_le hcσ)]
    cases hfind : edgeEntries.find?
        (fun kv => decide (kv.1 = stEdgeKey (2 * T.size + 3) σ u c hu_le hcσ)) with
    | some kv =>
      simp only [Option.map_some]
      have hkv_mem : kv ∈ edgeEntries := List.mem_of_find?_eq_some hfind
      have hkv_key : kv.1 = stEdgeKey (2 * T.size + 3) σ u c hu_le hcσ := by
        simpa using List.find?_some hfind
      obtain ⟨v, hv0, hv1, hv_eq, heval⟩ := hed_mem kv hkv_mem
      rw [hv_eq]
      have hkey_eq : kv.1.val = u * (σ + 2) + c := by rw [hkv_key]; rfl
      rw [heval] at hkey_eq
      have hcv := hfin.node_core v hv0
      have hv_idx_lt : (nodes0[v]'hv0).repPos +
          (nodes0.getD (nodes0[v]'hv0).parent ⟨0, 0, 0, 0, 0, 0⟩).strDepth <
          (shift1Sent T).size := by
        rw [shift1Sent_size]; have := hcv.2.2.2.2.2.2.1 (by omega); have := hcv.2.2.2.1; omega
      have hcv_lt : (shift1Sent T).getD ((nodes0[v]'hv0).repPos +
          (nodes0.getD (nodes0[v]'hv0).parent ⟨0, 0, 0, 0, 0, 0⟩).strDepth) 0 < σ + 2 :=
        shift1Sent_getD_lt_sigma hTσ hv_idx_lt
      have hv_par : (nodes0[v]'hv0).parent = u := by
        by_contra hne_p
        rcases lt_or_gt_of_ne hne_p with hlt | hgt
        · have h1 := Nat.mul_le_mul_right (σ + 2) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at h1; omega
        · have h1 := Nat.mul_le_mul_right (σ + 2) (Nat.succ_le_of_lt hgt)
          rw [Nat.succ_mul] at h1; omega
      have hv_ch : (shift1Sent T).getD ((nodes0[v]'hv0).repPos +
          (nodes0[u]'hu0).strDepth) 0 = c := by
        rw [hv_par, stArray_getD_eq_getElem nodes0 hu0] at hkey_eq; omega
      have hdu_lt_dv : (nodes0[u]'hu0).strDepth < (nodes0[v]'hv0).strDepth := by
        have := hcv.2.2.2.2.2.2.1 (by omega)
        rwa [hv_par, stArray_getD_eq_getElem nodes0 hu0] at this
      have hpar_v := hcv.2.2.2.2.2.2.2.2.2.2.2.2 (by omega)
      rw [hv_par, stArray_getD_eq_getElem nodes0 hu0] at hpar_v
      have hpref_uv : nodeStr T (nodes0[u]'hu0) ++ [c] <+: nodeStr T (nodes0[v]'hv0) := by
        have h1 : nodeStr T (nodes0[u]'hu0) <+:
            (shift1Sent T).toList.drop ((shift1SA T sa).getD (nodes0[v]'hv0).saLo 0) :=
          (stFinal_interval_iff hsa hlcp_list hfin hu0
            (le_trans hcv.1 hcv.2.1)).mpr ⟨hpar_v.1, le_trans hcv.1 hpar_v.2.1⟩
        rw [← hcv.2.2.1] at h1
        have hlen_u : (nodeStr T (nodes0[u]'hu0)).length = (nodes0[u]'hu0).strDepth := by
          simp only [nodeStr_eq_take_drop]
          rw [List.length_take, List.length_drop, shift1Sent_toList]
          have := (hfin.node_core u hu0).2.2.2.1
          simp only [List.length_append, List.length_map, Array.length_toList,
            List.length_singleton]; omega
        have htake_u : ((shift1Sent T).toList.drop (nodes0[v]'hv0).repPos).take
            (nodes0[u]'hu0).strDepth = nodeStr T (nodes0[u]'hu0) := by
          obtain ⟨rest, hrest⟩ := h1
          rw [← hrest, List.take_append_of_le_length (by omega), ← hlen_u, List.take_length]
        have hv_idx_lt' : (nodes0[v]'hv0).repPos + (nodes0[u]'hu0).strDepth <
            (shift1Sent T).size := by
          rw [shift1Sent_size]; have := hcv.2.2.2.1; omega
        have htake_u1 : ((shift1Sent T).toList.drop (nodes0[v]'hv0).repPos).take
            ((nodes0[u]'hu0).strDepth + 1) = nodeStr T (nodes0[u]'hu0) ++ [c] := by
          rw [List.take_succ_eq_append_getElem
            (by rw [List.length_drop, Array.length_toList]; omega), htake_u]
          congr 1; congr 1
          simp only [List.getElem_drop, Array.getElem_toList]
          rw [← stArray_getD_eq_getElem (shift1Sent T) hv_idx_lt']; exact hv_ch
        rw [← htake_u1]; simp only [nodeStr_eq_take_drop]
        have hmin : min ((nodes0[u]'hu0).strDepth + 1) (nodes0[v]'hv0).strDepth =
            (nodes0[u]'hu0).strDepth + 1 := Nat.min_eq_left (by omega)
        rw [← hmin, ← List.take_take]
        exact List.take_prefix _ _
      refine ⟨by omega, by rw [(hnodes_eq u hu0).1, (hnodes_eq v hv0).1]; exact hdu_lt_dv,
        by rw [hnodeStr_eq u hu0, hnodeStr_eq v hv0]; exact hpref_uv, fun r hr => ?_⟩
      rw [hnodeStr_eq u hu0, (hnodes_eq v hv0).2.1, (hnodes_eq v hv0).2.2.1]
      constructor
      · intro hpr
        have hpr_u : nodeStr T (nodes0[u]'hu0) <+:
            (shift1Sent T).toList.drop ((shift1SA T sa).getD r 0) :=
          (List.prefix_append _ _).trans hpr
        have hr_in_u := (stFinal_interval_iff hsa hlcp_list hfin hu0 hr).mp hpr_u
        have hlen_r : (nodes0[u]'hu0).strDepth < T.size + 1 - (shift1SA T sa).getD r 0 := by
          have hlen_p := hpr.length_le
          rw [List.length_append, List.length_singleton, List.length_drop, shift1Sent_toList]
            at hlen_p
          have hlen_u : (nodeStr T (nodes0[u]'hu0)).length = (nodes0[u]'hu0).strDepth := by
            simp only [nodeStr_eq_take_drop]
            rw [List.length_take, List.length_drop, shift1Sent_toList]
            have := (hfin.node_core u hu0).2.2.2.1
            simp only [List.length_append, List.length_map, Array.length_toList,
              List.length_singleton]; omega
          simp only [List.length_append, List.length_map, Array.length_toList,
            List.length_singleton] at hlen_p
          omega
        obtain ⟨v', hv'0, hv'ne0, hv'par, hv'lo, hv'hi⟩ :=
          stFinal_children_cover hfin hu0 hr_in_u.1 hr_in_u.2 hlen_r
        have hveq : v' = v := by
          by_contra hne_vv
          have hdisj := stFinal_children_disj_char hsa hlcp_list hfin hv'0 hv0 hv'ne0
            (by omega) hne_vv (by rw [hv'par, hv_par])
          dsimp only at hdisj
          rw [hv'par, stArray_getD_eq_getElem nodes0 hu0] at hdisj
          have hv'pref := (stFinal_interval_iff hsa hlcp_list hfin hv'0 hr).mpr ⟨hv'lo, hv'hi⟩
          have hcv' := hfin.node_core v' hv'0
          have hdu_lt_dv' : (nodes0[u]'hu0).strDepth < (nodes0[v']'hv'0).strDepth := by
            have := hcv'.2.2.2.2.2.2.1 hv'ne0
            rwa [hv'par, stArray_getD_eq_getElem nodes0 hu0] at this
          have hlen_u : (nodeStr T (nodes0[u]'hu0)).length = (nodes0[u]'hu0).strDepth := by
            simp only [nodeStr_eq_take_drop]
            rw [List.length_take, List.length_drop, shift1Sent_toList]
            have := (hfin.node_core u hu0).2.2.2.1
            simp only [List.length_append, List.length_map, Array.length_toList,
              List.length_singleton]; omega
          obtain ⟨rest_r, hrest_r⟩ := hpr
          have hidx_r : (nodes0[u]'hu0).strDepth <
              ((shift1Sent T).toList.drop ((shift1SA T sa).getD r 0)).length := by
            rw [← hrest_r]; simp [hlen_u]
          have hch_r : ((shift1Sent T).toList.drop ((shift1SA T sa).getD r 0))[
              (nodes0[u]'hu0).strDepth]'hidx_r = c := by
            have hget : ((nodeStr T (nodes0[u]'hu0) ++ [c]) ++ rest_r)[
                (nodes0[u]'hu0).strDepth]'(by simp [hlen_u]) = c := by
              rw [List.getElem_append_left (by simp [hlen_u]),
                List.getElem_append_right (by omega)]
              simp [hlen_u]
            simpa [hrest_r] using hget
          have hch_v' : ((shift1Sent T).toList.drop ((shift1SA T sa).getD r 0))[
              (nodes0[u]'hu0).strDepth]'hidx_r =
              (shift1Sent T).getD ((nodes0[v']'hv'0).repPos + (nodes0[u]'hu0).strDepth) 0 := by
            obtain ⟨rest, hrest⟩ := hv'pref
            have hget : (nodeStr T (nodes0[v']'hv'0) ++ rest)[(nodes0[u]'hu0).strDepth]'(by
                simp only [nodeStr_eq_take_drop]
                rw [List.length_append, List.length_take, List.length_drop,
                  shift1Sent_toList]; have := hcv'.2.2.2.1; simp; omega) =
                (shift1Sent T).getD ((nodes0[v']'hv'0).repPos + (nodes0[u]'hu0).strDepth) 0 := by
              rw [List.getElem_append_left (by
                simp only [nodeStr_eq_take_drop]
                rw [List.length_take, List.length_drop, shift1Sent_toList]
                have := hcv'.2.2.2.1; simp; omega)]
              simp only [nodeStr_eq_take_drop]
              rw [List.getElem_take, List.getElem_drop, Array.getElem_toList,
                stArray_getD_eq_getElem (shift1Sent T) (by
                  rw [shift1Sent_size]; have := hcv'.2.2.2.1; omega)]
            simpa [hrest] using hget
          exact hdisj (by rw [← hch_v', hch_r, hv_ch])
        subst hveq; exact ⟨hv'lo, hv'hi⟩
      · intro hr_in
        exact hpref_uv.trans ((stFinal_interval_iff hsa hlcp_list hfin hv0 hr).mpr hr_in)
    | none =>
      simp only [Option.map_none]
      intro r hr hpr
      rw [hnodeStr_eq u hu0] at hpr
      have hpr_u : nodeStr T (nodes0[u]'hu0) <+:
          (shift1Sent T).toList.drop ((shift1SA T sa).getD r 0) :=
        (List.prefix_append _ _).trans hpr
      have hr_in_u := (stFinal_interval_iff hsa hlcp_list hfin hu0 hr).mp hpr_u
      have hlen_u : (nodeStr T (nodes0[u]'hu0)).length = (nodes0[u]'hu0).strDepth := by
        simp only [nodeStr_eq_take_drop]; rw [List.length_take, List.length_drop, shift1Sent_toList]
        have := (hfin.node_core u hu0).2.2.2.1
        simp only [List.length_append, List.length_map, Array.length_toList,
          List.length_singleton]; omega
      have hlen_r : (nodes0[u]'hu0).strDepth < T.size + 1 - (shift1SA T sa).getD r 0 := by
        have hlen_p := hpr.length_le
        rw [List.length_append, List.length_singleton, List.length_drop, shift1Sent_toList]
          at hlen_p
        simp only [List.length_append, List.length_map, Array.length_toList,
          List.length_singleton] at hlen_p
        omega
      obtain ⟨v, hv0, hvne0, hvpar, hvlo, hvhi⟩ :=
        stFinal_children_cover hfin hu0 hr_in_u.1 hr_in_u.2 hlen_r
      obtain ⟨e, he_mem, _, he_val⟩ := hed_cov v ⟨by omega, hv0⟩
      have hvpref := (stFinal_interval_iff hsa hlcp_list hfin hv0 hr).mpr ⟨hvlo, hvhi⟩
      have hcv := hfin.node_core v hv0
      have hdu_lt_dv : (nodes0[u]'hu0).strDepth < (nodes0[v]'hv0).strDepth := by
        have := hcv.2.2.2.2.2.2.1 hvne0
        rwa [hvpar, stArray_getD_eq_getElem nodes0 hu0] at this
      obtain ⟨rest_r, hrest_r⟩ := hpr
      have hidx_r : (nodes0[u]'hu0).strDepth <
          ((shift1Sent T).toList.drop ((shift1SA T sa).getD r 0)).length := by
        rw [← hrest_r]; simp [hlen_u]
      have hch_r : ((shift1Sent T).toList.drop ((shift1SA T sa).getD r 0))[
          (nodes0[u]'hu0).strDepth]'hidx_r = c := by
        have hget : ((nodeStr T (nodes0[u]'hu0) ++ [c]) ++ rest_r)[(nodes0[u]'hu0).strDepth]'(by
            simp [hlen_u]) = c := by
          rw [List.getElem_append_left (by simp [hlen_u]),
            List.getElem_append_right (by omega)]
          simp [hlen_u]
        simpa [hrest_r] using hget
      have hch_v : ((shift1Sent T).toList.drop ((shift1SA T sa).getD r 0))[
          (nodes0[u]'hu0).strDepth]'hidx_r =
          (shift1Sent T).getD ((nodes0[v]'hv0).repPos + (nodes0[u]'hu0).strDepth) 0 := by
        obtain ⟨rest, hrest⟩ := hvpref
        have hget : (nodeStr T (nodes0[v]'hv0) ++ rest)[(nodes0[u]'hu0).strDepth]'(by
            simp only [nodeStr_eq_take_drop]
            rw [List.length_append, List.length_take, List.length_drop,
              shift1Sent_toList]; have := hcv.2.2.2.1; simp; omega) =
            (shift1Sent T).getD ((nodes0[v]'hv0).repPos + (nodes0[u]'hu0).strDepth) 0 := by
          rw [List.getElem_append_left (by
            simp only [nodeStr_eq_take_drop]
            rw [List.length_take, List.length_drop, shift1Sent_toList]
            have := hcv.2.2.2.1; simp; omega)]
          simp only [nodeStr_eq_take_drop]
          rw [List.getElem_take, List.getElem_drop, Array.getElem_toList,
            stArray_getD_eq_getElem (shift1Sent T) (by
              rw [shift1Sent_size]; have := hcv.2.2.2.1; omega)]
        simpa [hrest] using hget
      have he_key : e.1 = stEdgeKey (2 * T.size + 3) σ u c hu_le hcσ := by
        apply Fin.ext
        rw [he_val, hvpar, stArray_getD_eq_getElem nodes0 hu0, ← hch_v, hch_r]; rfl
      have hnone := List.find?_eq_none.mp hfind e he_mem
      simp [he_key] at hnone
  · simp only [hcσ, ↓reduceDIte]
    intro r hr hpr
    rw [hnodeStr_eq u hu0] at hpr
    have hlen_u : (nodeStr T (nodes0[u]'hu0)).length = (nodes0[u]'hu0).strDepth := by
      simp only [nodeStr_eq_take_drop]; rw [List.length_take, List.length_drop, shift1Sent_toList]
      have := (hfin.node_core u hu0).2.2.2.1
      simp only [List.length_append, List.length_map, Array.length_toList,
        List.length_singleton]; omega
    have hlen_p := hpr.length_le
    rw [List.length_append, List.length_singleton, List.length_drop, shift1Sent_toList] at hlen_p
    simp only [List.length_append, List.length_map, Array.length_toList,
      List.length_singleton] at hlen_p
    obtain ⟨rest, hrest⟩ := hpr
    have hidx_r : (nodes0[u]'hu0).strDepth <
        ((shift1Sent T).toList.drop ((shift1SA T sa).getD r 0)).length := by
      rw [← hrest]; simp [hlen_u]
    have hget : ((shift1Sent T).toList.drop ((shift1SA T sa).getD r 0))[
        (nodes0[u]'hu0).strDepth]'hidx_r = c := by
      have h1 : ((nodeStr T (nodes0[u]'hu0) ++ [c]) ++ rest)[(nodes0[u]'hu0).strDepth]'(by
          simp [hlen_u]) = c := by
        rw [List.getElem_append_left (by simp [hlen_u]), List.getElem_append_right (by omega)]
        simp [hlen_u]
      simpa [hrest] using h1
    have hidx_sz : (shift1SA T sa).getD r 0 + (nodes0[u]'hu0).strDepth <
        (shift1Sent T).size := by
      rw [List.length_drop, Array.length_toList] at hidx_r; omega
    rw [List.getElem_drop, Array.getElem_toList,
      ← stArray_getD_eq_getElem (shift1Sent T) hidx_sz (d := 0)] at hget
    have hlt := shift1Sent_getD_lt_sigma hTσ hidx_sz
    omega


/-! ## Las Vegas `SuffixTree` Construction & Existence Theorem -/

/-- **Las Vegas Suffix Tree Construction (`arXiv:2508.05124`, Section 3.1)**:
For any text `T` of length `n` over `[0, σ)` with `σ ≤ (max n 2)^c`, `buildSTDet T σ c` runs in
deterministic `O((c + 1) * n)` steps producing `≤ 2 * n + 2` duplicate-free edge entries, FKS
perfect hashing via `PerfectHashing.build` takes `O(n)` expected seed draws and hash evaluations
with failure probability `≤ (2 * n + 3) * 2⁻¹ ^ fuel`, and every returned description materializes
in `≤ 36 * n + 50` deterministic steps to a valid `O(n)`-space (`≤ 66 * n + 132` words)
`SuffixTree`. -/
theorem buildSuffixTree_lasVegas_spec (T : Array ℕ) (σ c fuel : ℕ)
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ)
    (hσc : σ ≤ (max T.size 2) ^ c) :
    let det := buildSTDet T σ c
    let sa := det.val.1
    let isa := det.val.2.1
    let lcp := det.val.2.2.1
    let rmq := det.val.2.2.2.1
    let nodes := det.val.2.2.2.2.1
    let edgeEntries := det.val.2.2.2.2.2
    let F := carterWegmanFamily ((2 * T.size + 3 + 1) * (σ + 2))
    let keys := edgeEntries.map Prod.fst
    det.cost ≤ (14 * c + 668) * T.size + 12 * c + 10766 ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.drawCost
      (PerfectHashing.build F fuel keys) ≤ 2 * ((2 * T.size + 3 : ℕ) : ℝ≥0∞) ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.evalCost
      (PerfectHashing.build F fuel keys) ≤ 4 * ((2 * T.size + 2 : ℕ) : ℝ≥0∞) ∧
    OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel keys) none ≤
      ((2 * T.size + 3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel ∧
    ∀ D, some D ∈ (OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel keys)).support →
      let mat := materializeFKSDict D edgeEntries
      let st : SuffixTree :=
        ⟨T, σ, sa, isa, lcp, rmq, 2 * T.size + 3, nodes, mat.val⟩
      st.Valid T σ ∧ mat.cost ≤ 36 * T.size + 50 := by
  have hbound : ∀ i (hi : i < T.size), T[i]'hi < (max T.size 2) ^ c := fun i hi =>
    lt_of_lt_of_le (hTσ i hi) hσc
  obtain ⟨hsa, _, hsa_sz, hsa_cost⟩ := buildSuffixArray_spec T c hbound
  set sa := (buildSuffixArray T c).val
  obtain ⟨hisa_sz, hisa_cost, hisa_sa, hsa_isa⟩ := buildInverseSA_spec hsa
  set isa := (buildInverseSA sa).val
  rw [hsa_sz] at hisa_sz hisa_cost hisa_sa hsa_isa
  obtain ⟨hlcp_sz, hlcp_list, hlcp_cost⟩ := buildKasaiLCP_spec T sa isa hsa hisa_sz hisa_sa hsa_isa
  set lcp := (buildKasaiLCP T sa isa).val
  obtain ⟨hrmq_val, _, hrmq_sp, hrmq_cost⟩ := buildRMQ_spec lcp
  set rmq := (buildRMQ lcp).val
  rw [hlcp_sz] at hrmq_sp hrmq_cost
  obtain ⟨hfin, hnodes0_cost⟩ := buildSTNodes_spec hsa hlcp_list
  set bRes := buildSTNodes T.size (shift1SA T sa) (shift1LCP lcp)
  set nodes0 := bRes.val.1
  set lcpNode := bRes.val.2
  obtain ⟨hnodes_sz, hsl_cost, hnodes_eq, hsl_spec⟩ :=
    fillSlinksLoop_spec hsa hsa_isa hlcp_sz hlcp_list hrmq_val hfin 0 nodes0 (Nat.zero_le _) rfl
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ h => by omega)
      (fun v hv => (hfin.node_core v hv.2).2.2.2.2.2.1)
  set nodes := (fillSlinksLoop T.size (shift1SA T sa) isa rmq lcpNode 0 nodes0).val
  obtain ⟨hed_len, hed_cost, hed_nd, hed_mem, hed_cov⟩ :=
    collectSTEdgesLoop_spec hTσ hsa hlcp_list hfin hnodes_sz hnodes_eq 1 []
      le_rfl (by have := hfin.nodes_pos; omega) List.nodup_nil
      (fun _ h => by cases h) (fun _ h => by omega)
  set edgeEntries := (collectSTEdgesLoop (shift1Sent T) (2 * T.size + 3) σ nodes 1 []).val
  simp only [List.length_nil, Nat.zero_add] at hed_len
  have hed_le : edgeEntries.length ≤ 2 * T.size + 2 := by
    have := hfin.nodes_le; omega
  obtain ⟨hdraw, heval, hfail, hmat⟩ := buildFKSDict_lasVegas_spec fuel edgeEntries hed_nd
  have hdet_eq : buildSTDet T σ c =
      ⟨(sa, isa, lcp, rmq, nodes, edgeEntries),
        (buildSuffixArray T c).cost + ((buildInverseSA sa).cost +
          ((buildKasaiLCP T sa isa).cost + ((buildRMQ lcp).cost +
            ((3 * T.size + 4) + (bRes.cost +
              ((fillSlinksLoop T.size (shift1SA T sa) isa rmq lcpNode 0 nodes0).cost +
                ((collectSTEdgesLoop (shift1Sent T) (2 * T.size + 3) σ nodes 1 []).cost +
                  4)))))))⟩ := by
    unfold buildSTDet; apply CostM.ext <;> rfl
  dsimp only
  rw [hdet_eq]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, fun D hD => ?_⟩
  · have hns := hfin.nodes_le
    simp only [Nat.sub_zero] at hsl_cost
    have hmul : (14 * c + 668) * T.size = (14 * c + 347) * T.size + 321 * T.size := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    omega
  · refine le_trans hdraw ?_
    have hle : ((edgeEntries.length - 1 + 2 : ℕ) : ℝ≥0∞) ≤ ((2 * T.size + 3 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show edgeEntries.length - 1 + 2 ≤ 2 * T.size + 3 by omega)
    exact mul_le_mul_right hle 2
  · refine le_trans heval ?_
    have hle : (edgeEntries.length : ℝ≥0∞) ≤ ((2 * T.size + 2 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hed_le
    exact mul_le_mul_right hle 4
  · refine le_trans hfail ?_
    have hle : ((edgeEntries.length - 1 + 2 : ℕ) : ℝ≥0∞) ≤ ((2 * T.size + 3 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show edgeEntries.length - 1 + 2 ≤ 2 * T.size + 3 by omega)
    exact mul_le_mul_left hle (2⁻¹ ^ fuel)
  · obtain ⟨hdict_val, hmat_cost⟩ := hmat D hD
    set dict := (materializeFKSDict D edgeEntries).val
    refine ⟨?_, by omega⟩
    have hns := hfin.nodes_le
    have hpos := hfin.nodes_pos
    have hrt0 := hfin.root_spec
    have hrt_eq : nodes.getD 0 ⟨0, 0, 0, 0, 0, 0⟩ =
        { nodes0.getD 0 ⟨0, 0, 0, 0, 0, 0⟩ with slink := (nodes[0]'(by omega)).slink } := by
      rw [stArray_getD_eq_getElem nodes (by omega), stArray_getD_eq_getElem nodes0 hpos]
      have h0 := hnodes_eq 0 hpos
      exact STNode.ext h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2 rfl
    have hnodeStr_eq : ∀ u (hu : u < nodes0.size),
        nodeStr T (nodes[u]'(by omega)) = nodeStr T (nodes0[u]'hu) := fun u hu => by
      simp only [nodeStr_eq_take_drop]; rw [(hnodes_eq u hu).1, (hnodes_eq u hu).2.2.2.1]
    refine ⟨rfl, rfl, hTσ, hsa, hsa_sz, hisa_sz, hisa_sa, hsa_isa, hlcp_sz, hlcp_list, hrmq_val,
      rfl, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SuffixTree.wordSpace_eq_sum]; dsimp only
      have hsp_d := hdict_val.2.2; omega
    · dsimp only
      have h0sl : (nodes[0]'(by omega)).slink = 0 := by
        obtain ⟨htv, _, hdep, _⟩ := hsl_spec 0 hpos (Or.inl rfl)
        rw [stArray_getD_eq_getElem nodes0 hpos] at hrt0
        rw [(hnodes_eq 0 hpos).1, hrt0.1] at hdep
        have hdep0 : (nodes0[(nodes[0]'(by omega)).slink]'htv).strDepth = 0 := hdep
        have hc := hfin.node_core (nodes[0]'(by omega)).slink htv
        have hlo0 : (nodes0[(nodes[0]'(by omega)).slink]'htv).saLo = 0 := by
          by_contra hne
          have := hc.2.2.2.2.2.2.2.1 (by omega); omega
        exact hfin.inj_lo_dep _ 0 htv hpos (by rw [hlo0, hrt0.2.1]) (by rw [hdep0, hrt0.1])
      rw [hrt_eq]
      exact ⟨hrt0.1, hrt0.2.1, hrt0.2.2.1, h0sl⟩
    · intro u hu
      dsimp only at hu ⊢
      have hu0 : u < nodes0.size := by omega
      have hc := hfin.node_core u hu0
      have hequ := hnodes_eq u hu0
      refine ⟨by rw [hequ.2.1, hequ.2.2.1]; exact hc.1,
        by rw [hequ.2.2.1]; exact hc.2.1,
        by rw [hequ.2.2.2.1, hc.2.2.1]; exact sa'_getD_le_size hsa (le_trans hc.1 hc.2.1),
        by rw [hequ.2.2.2.1, hequ.1]; exact hc.2.2.2.1,
        fun hu_ne0 heq_lh => by
          rw [hequ.2.1, hequ.2.2.1] at heq_lh
          rw [hequ.2.2.2.1, hequ.1]
          exact (hc.2.2.2.2.2.2.2.2.2.2.1 heq_lh).resolve_right hu_ne0,
        fun r hr => ?_⟩
      · rw [hnodeStr_eq u hu0, hequ.2.1, hequ.2.2.1]
        exact stFinal_interval_iff hsa hlcp_list hfin hu0 hr
    · intro u hu
      dsimp only at hu ⊢
      intro hint
      have hu0 : u < nodes0.size := by omega
      obtain ⟨htv, h1, h2, h3⟩ := hsl_spec u hu0 hint
      have htv' : (nodes[u]'hu).slink < nodes0.size := htv
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rcases h1 with h0 | hlt
        · exact Or.inl h0
        · right; rw [(hnodes_eq _ htv).2.1, (hnodes_eq _ htv).2.2.1]; exact hlt
      · rw [(hnodes_eq _ htv).1]; exact h2
      · rw [hnodeStr_eq _ htv]; exact h3
    · exact st_goEdge_valid hTσ hsa hlcp_list hfin hnodes_sz hnodes_eq hed_mem hed_cov hdict_val

/-- Probabilistic-method existence of a valid `O(n)`-space `SuffixTree` for any `T` over `[0, σ)`
with `σ ≤ (max T.size 2)^c`. -/
theorem exists_valid_suffixTree (T : Array ℕ) (σ c : ℕ)
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ)
    (hσc : σ ≤ (max T.size 2) ^ c) :
    ∃ st : SuffixTree, st.Valid T σ := by
  set fuel := 2 * T.size + 5
  obtain ⟨_, _, _, hfail, hmat⟩ := buildSuffixTree_lasVegas_spec T σ c fuel hTσ hσc
  set det := buildSTDet T σ c
  set F := carterWegmanFamily ((2 * T.size + 3 + 1) * (σ + 2))
  set pmf := OracleComp.evalWith (PerfectHashing.answer F)
    (PerfectHashing.build F fuel (det.val.2.2.2.2.2.map Prod.fst))
  have hlt1 : pmf none < 1 := by
    refine lt_of_le_of_lt hfail ?_
    have hnat : 2 * T.size + 3 < 2 ^ fuel := by
      have hpow := Nat.lt_two_pow_self (n := 2 * T.size + 4)
      have hfuel : 2 ^ fuel = 2 * 2 ^ (2 * T.size + 4) := by
        simp [fuel, Nat.pow_succ, Nat.mul_comm]
      omega
    have hpow_ne : ((2 : ℝ≥0∞) ^ fuel) ≠ 0 := by positivity
    have hpow_top : ((2 : ℝ≥0∞) ^ fuel) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv,
      ENNReal.div_lt_iff (Or.inl hpow_ne) (Or.inl hpow_top), one_mul]
    exact_mod_cast hnat
  have hex : ∃ D, some D ∈ pmf.support := by
    by_contra hall
    push Not at hall
    have hsum : ∑' o, pmf o = pmf none := by
      rw [tsum_eq_single none]
      intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some D =>
        by_contra hne
        exact hall D (Function.mem_support.mpr hne)
    rw [pmf.tsum_coe] at hsum
    rw [← hsum] at hlt1
    exact lt_irrefl 1 hlt1
  obtain ⟨D, hD⟩ := hex
  exact ⟨_, (hmat D hD).1⟩

end Papers.arxiv_2508_05124
