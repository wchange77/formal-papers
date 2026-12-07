module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathalie Bertrand, Pranav Ghorpade, Sasha
   Rubin, Bernhard Scholz, Pavle Subotic, "Reusable Formal Verification of DAG-based Consensus
   Protocols", arXiv:2407.02167, https://arxiv.org/abs/2407.02167. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02167.GPCProtocols
public import Papers.arxiv_2407_02167.VVProtocols
import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity, Sharpness, and Byzantine-Equivocation Witnesses (Structured Protocols)

Unconditional, non-degenerate intended-domain witnesses (`n = 4` processes `Fin 4`, `f = 1`,
`F = {3}`, `3 * f < n`, `F.card ≤ f`) establishing that our safety definitions, quorum thresholds,
and all four structured-DAG protocols (DAG-Rider, ES BullShark, Cordial Miners, and the Aleph
variant) are genuinely inhabited and non-vacuous (see `HashgraphWitness.lean` for Protocol 5):

1. **Sharpness of Property 1 and Quorum Threshold**:
   - `exists_localDAG_not_consistentCausalHistory`: a concrete `LocalDAG` family failing Property 1
     (`ConsistentCausalHistory`).
   - `not_quorum_inter_honest_three_one`: `n = 3, f = 1` violates honest quorum intersection
     (`3 * f < n` is sharp).
2. **Protocols 1–4 Non-Vacuous with Non-Empty Deliveries**:
   - `dagRider_nonvacuous`: multi-step reachable run of `dagRiderLTS` committing wave 1 and
     delivering non-empty blocks under `dagRider_bab_safety`.
   - `esBullShark_nonvacuous`: multi-step reachable run of `esBullSharkLTS` committing a wave and
     delivering non-empty blocks under `esBullShark_bab_safety`.
   - `cordialMiners_nonvacuous_with_equivocation`: multi-step reachable run of `cordialMinersLTS`
     featuring **genuine Byzantine equivocation** (`v₁ ≠ v₂` both present in honest process `0`'s
     DAG at `(1, 3)`, showing `DagConsistency` fails in `UnrelStruct`) while committing wave 1 and
     satisfying `RatificationConsistency` and `cordialMiners_bab_safety`.
   - `aleph_nonvacuous`: multi-step reachable run of `alephLTS` deciding frame 0 via Virtual Voting
     with non-empty famous witnesses and non-empty delivered blocks under `aleph_bab_safety`.

## Main results

* `Papers.arxiv_2407_02167.exists_localDAG_not_consistentCausalHistory`
* `Papers.arxiv_2407_02167.not_quorum_inter_honest_three_one`
* `Papers.arxiv_2407_02167.dagRider_nonvacuous`
* `Papers.arxiv_2407_02167.esBullShark_nonvacuous`
* `Papers.arxiv_2407_02167.cordialMiners_nonvacuous_with_equivocation`
* `Papers.arxiv_2407_02167.aleph_nonvacuous`
-/

public section

namespace Papers.arxiv_2407_02167

open Cslib

private theorem canReach_single {S L : Type*} {lts : LTS S L} {s s' : S} {μ : L}
    (h : lts.Tr s μ s') : lts.CanReach s s' :=
  ⟨[μ], LTS.MTr.single lts h⟩

private theorem canReach_trans {S L : Type*} {lts : LTS S L} {s₁ s₂ s₃ : S}
    (h₁ : lts.CanReach s₁ s₂) (h₂ : lts.CanReach s₂ s₃) : lts.CanReach s₁ s₃ := by
  rcases h₁ with ⟨μ₁, hm₁⟩
  rcases h₂ with ⟨μ₂, hm₂⟩
  exact ⟨μ₁ ++ μ₂, hm₁.comp lts hm₂⟩

/-! ### Sharpness Witnesses -/

/-- Property 1 (`ConsistentCausalHistory`) is non-trivial on arbitrary `LocalDAG` families: two
correct processes can hold the same vertex `1` with different induced causal histories. -/
theorem exists_localDAG_not_consistentCausalHistory :
    ∃ (G : Fin 4 → LocalDAG ℕ), ¬ ConsistentCausalHistory ({(3 : Fin 4)} : Finset (Fin 4)) G := by
  let G₀ : LocalDAG ℕ := ⟨{0, 1}, fun u v ↦ u = 1 ∧ v = 0⟩
  let G₁ : LocalDAG ℕ := ⟨{1}, fun _ _ ↦ False⟩
  refine ⟨fun p ↦ if p = 0 then G₀ else G₁, fun hCCH ↦ ?_⟩
  have h0 : (0 : Fin 4) ∉ ({(3 : Fin 4)} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∉ ({(3 : Fin 4)} : Finset (Fin 4)) := by decide
  have hmem0 : (1 : ℕ) ∈ (if (0 : Fin 4) = 0 then G₀ else G₁).vertices := by simp [G₀]
  have hmem1 : (1 : ℕ) ∈ (if (1 : Fin 4) = 0 then G₀ else G₁).vertices := by simp [G₁]
  have heq := hCCH.causalHistory_eq h0 h1 hmem0 hmem1
  have h0_in : (0 : ℕ) ∈ (if (0 : Fin 4) = 0 then G₀ else G₁).causalHistory 1 := by
    rw [LocalDAG.mem_causalHistory_iff]
    exact ⟨hmem0, Relation.ReflTransGen.single (by simp [G₀])⟩
  rw [heq, LocalDAG.mem_causalHistory_iff] at h0_in
  cases h0_in.2 using Relation.ReflTransGen.head_induction_on with
  | head hstep _ _ => simp [G₁] at hstep

/-- Sharpness of the Byzantine threshold `3 * f < n`: for `n = 3, f = 1` (`F = {2}`), two quorums
of size `n - f = 2` (`{0, 2}` and `{1, 2}`) need not intersect in any honest process. -/
theorem not_quorum_inter_honest_three_one :
    ∃ (F Q₁ Q₂ : Finset (Fin 3)),
      F.card ≤ 1 ∧ Fintype.card (Fin 3) - 1 ≤ Q₁.card ∧ Fintype.card (Fin 3) - 1 ≤ Q₂.card ∧
      ¬ ∃ p ∈ Q₁ ∩ Q₂, p ∉ F := by
  refine ⟨{2}, {0, 2}, {1, 2}, by decide, by decide, by decide, ?_⟩
  rintro ⟨p, hp, hpF⟩
  fin_cases p <;> simp_all

/-! ### Shared Four-Process Canonical Structured Vertices (`n = 4`, `f = 1`, `F = {3}`) -/

private theorem card_three_le : ({(3 : Fin 4)} : Finset (Fin 4)).card ≤ 1 := by decide
private theorem thresh_four_one : 3 * 1 < Fintype.card (Fin 4) := by decide

private def relVtx : ℕ → Fin 4 → Vertex (Fin 4) ℕ
  | 0, p => Vertex.mk 1 p p.val []
  | 1, p => Vertex.mk 1 p p.val []
  | r + 2, p =>
      Vertex.mk (r + 2) p ((r + 2) * 10 + p.val)
        [relVtx (r + 1) 0, relVtx (r + 1) 1, relVtx (r + 1) 2]

private theorem relVtx_round {r : ℕ} (hr : 1 ≤ r) (p : Fin 4) :
    (relVtx r p).round = r := by
  match r with
  | 0 => omega
  | 1 => rfl
  | r + 2 => rfl

private theorem relVtx_creator {r : ℕ} (hr : 1 ≤ r) (p : Fin 4) :
    (relVtx r p).creator = p := by
  match r with
  | 0 => omega
  | 1 => rfl
  | r + 2 => rfl

private theorem relVtx_validRefs {r : ℕ} (hr : 1 ≤ r) (p : Fin 4) :
    ValidRoundRefs 1 r (relVtx r p).references := by
  match r with
  | 0 => omega
  | 1 =>
    refine ValidRoundRefs.mk (by omega) (fun u hu ↦ by cases hu) (fun h2 ↦ by omega)
  | r + 2 =>
    refine ValidRoundRefs.mk (by omega) ?_ ?_
    · intro u hu
      simp only [relVtx, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> exact relVtx_round (by omega) _
    · intro _
      have hmap : ((relVtx (r + 2) p).references.map Vertex.creator).toFinset = {0, 1, 2} := by
        simp [relVtx, relVtx_creator (show 1 ≤ r + 1 by omega)]
      rw [hmap]
      decide

private theorem relVtx_mem_causalHistory_succ {r : ℕ} (hr : 1 ≤ r)
    {p q : Fin 4} (hq : q = 0 ∨ q = 1 ∨ q = 2) :
    relVtx r q ∈ (relVtx (r + 1) p).causalHistory := by
  match r with
  | 0 => omega
  | k + 1 =>
    apply Vertex.mem_causalHistory_of_mem_references
    simp only [relVtx, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem relVtx_mem_causalHistory_of_le {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hle : r₁ < r₂)
    {p q : Fin 4} (hq : q = 0 ∨ q = 1 ∨ q = 2) :
    relVtx r₁ q ∈ (relVtx r₂ p).causalHistory := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hle)
  induction d generalizing p with
  | zero => exact relVtx_mem_causalHistory_succ hr₁ hq
  | succ d ih =>
    have hstep : relVtx (r₁ + 1 + d) 0 ∈ (relVtx (r₁ + 1 + d + 1) p).causalHistory :=
      relVtx_mem_causalHistory_succ (by omega) (Or.inl rfl)
    exact Vertex.mem_causalHistory_trans hstep (ih (by omega) (p := 0))

private theorem relVtx_causalHistory_creator_ne_three :
    ∀ r (p : Fin 4), 1 ≤ r → p ≠ 3 → ∀ x ∈ (relVtx r p).causalHistory, x.creator ≠ 3
  | 0, _, hr, _, _, _ => by omega
  | 1, p, _, hp, x, hx => by
    rcases Vertex.mem_causalHistory_cases hx with rfl | ⟨w, hw, _⟩
    · simpa [relVtx] using hp
    · cases hw
  | r + 2, p, _, hp, x, hx => by
    rcases Vertex.mem_causalHistory_cases hx with rfl | ⟨w, hw, hxw⟩
    · simpa [relVtx] using hp
    · simp only [relVtx, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact relVtx_causalHistory_creator_ne_three (r + 1) 0 (by omega) (by decide) x hxw
      · exact relVtx_causalHistory_creator_ne_three (r + 1) 1 (by omega) (by decide) x hxw
      · exact relVtx_causalHistory_creator_ne_three (r + 1) 2 (by omega) (by decide) x hxw

private theorem relStruct_step_broadcast_and_deliver_round
    {s : RelStructState (Fin 4) ℕ} {r : ℕ} (hr : 1 ≤ r)
    (hbc : ∀ o : Fin 4, o ≠ 3 → s.broadcastRecord o r = false)
    (hnone : ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → s.dag p r o = none)
    (hprev : ∀ p : Fin 4, p ≠ 3 → ∀ u ∈ (relVtx r p).references,
      s.dag p u.round u.creator = some u)
    (hprev_o : ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → ∀ u ∈ (relVtx r o).references,
      s.dag p u.round u.creator = some u) :
    ∃ s' : RelStructState (Fin 4) ℕ,
      (relStructLTS ({3} : Finset (Fin 4)) 1).CanReach s s' ∧
      (∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → s'.dag p r o = some (relVtx r o)) ∧
      (∀ p r' o, (r' ≠ r ∨ o = 3) → s'.dag p r' o = s.dag p r' o) ∧
      (∀ o r', r' ≠ r → s'.broadcastRecord o r' = s.broadcastRecord o r') := by
  have hbcast : ∀ (st : RelStructState (Fin 4) ℕ) (o : Fin 4),
      o ≠ 3 → st.broadcastRecord o r = false →
      (∀ u ∈ (relVtx r o).references, st.dag o u.round u.creator = some u) →
      ∃ st', (relStructLTS ({3} : Finset (Fin 4)) 1).Tr st
          (.honestBroadcast o r (relVtx r o).block (relVtx r o).references) st' ∧
        st'.dag = st.dag ∧
        (∀ q, st'.broadcastNetwork q = insert (relVtx r o) (st.broadcastNetwork q)) ∧
        (∀ q r', st'.broadcastRecord q r' =
          if q = o ∧ r' = r then true else st.broadcastRecord q r') := by
    intro st o ho hrec hrefs
    have hv_eq : Vertex.mk r o (relVtx r o).block (relVtx r o).references = relVtx r o := by
      cases hv : relVtx r o with
      | mk r' c' b' refs' =>
        have hr' : r' = r := by simpa [hv] using relVtx_round hr o
        have hc' : c' = o := by simpa [hv] using relVtx_creator hr o
        subst hr' hc'; rfl
    refine ⟨{
      dag := st.dag
      broadcastNetwork := fun q ↦ insert (relVtx r o) (st.broadcastNetwork q)
      history := insert (relVtx r o) st.history
      broadcastRecord := fun q r' ↦ if q = o ∧ r' = r then true else st.broadcastRecord q r'
    }, ?_, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    rw [relStructLTS_tr_iff, relStructStep_honestBroadcast_iff]
    refine ⟨by simpa using ho, hr, hrec, relVtx_validRefs hr o, hrefs, ?_⟩
    rw [hv_eq]
  obtain ⟨s1, ht1, hd1, hn1, hbr1⟩ :=
    hbcast s 0 (by decide) (hbc 0 (by decide)) (hprev 0 (by decide))
  obtain ⟨s2, ht2, hd2, hn2, hbr2⟩ := hbcast s1 1 (by decide)
    (by rw [hbr1]; simp [hbc 1 (by decide)])
    (by rw [hd1]; exact hprev 1 (by decide))
  obtain ⟨s3, ht3, hd3, hn3, hbr3⟩ := hbcast s2 2 (by decide)
    (by rw [hbr2, hbr1]; simp [hbc 2 (by decide)])
    (by rw [hd2, hd1]; exact hprev 2 (by decide))
  have hm3 : (relStructLTS ({3} : Finset (Fin 4)) 1).CanReach s s3 :=
    canReach_trans (canReach_single ht1)
      (canReach_trans (canReach_single ht2) (canReach_single ht3))
  have hd3_eq : s3.dag = s.dag := hd3.trans (hd2.trans hd1)
  have hnet3 : ∀ p o : Fin 4, o ≠ 3 → relVtx r o ∈ s3.broadcastNetwork p := by
    intro p o ho
    rw [hn3, hn2, hn1]
    fin_cases o <;> simp_all
  have hdel : ∀ (st : RelStructState (Fin 4) ℕ) (p o : Fin 4),
      p ≠ 3 → o ≠ 3 → relVtx r o ∈ st.broadcastNetwork p →
      st.dag p r o = none →
      (∀ u ∈ (relVtx r o).references, st.dag p u.round u.creator = some u) →
      ∃ st', (relStructLTS ({3} : Finset (Fin 4)) 1).Tr st (.deliver p (relVtx r o)) st' ∧
        (∀ q r' o', st'.dag q r' o' =
          if q = p ∧ r' = r ∧ o' = o then some (relVtx r o) else st.dag q r' o') ∧
        st'.broadcastNetwork = st.broadcastNetwork ∧
        st'.broadcastRecord = st.broadcastRecord := by
    intro st p o hp _ hmem hst_none hrefs
    refine ⟨{
      dag := fun q r' o' ↦
        if q = p ∧ r' = r ∧ o' = o then some (relVtx r o) else st.dag q r' o'
      broadcastNetwork := st.broadcastNetwork
      history := st.history
      broadcastRecord := st.broadcastRecord
    }, ?_, fun _ _ _ ↦ rfl, rfl, rfl⟩
    rw [relStructLTS_tr_iff, relStructStep_deliver_iff, relVtx_round hr o, relVtx_creator hr o]
    exact ⟨hmem, hr, hst_none, fun _ ↦ ⟨relVtx_validRefs hr o, hrefs⟩, rfl⟩
  have hdel_for_p : ∀ (st : RelStructState (Fin 4) ℕ) (p : Fin 4),
      p ≠ 3 →
      (∀ o : Fin 4, o ≠ 3 → relVtx r o ∈ st.broadcastNetwork p) →
      (∀ o : Fin 4, o ≠ 3 → st.dag p r o = none) →
      (∀ o : Fin 4, o ≠ 3 → ∀ u ∈ (relVtx r o).references, st.dag p u.round u.creator = some u) →
      ∃ st', (relStructLTS ({3} : Finset (Fin 4)) 1).CanReach st st' ∧
        (∀ o : Fin 4, o ≠ 3 → st'.dag p r o = some (relVtx r o)) ∧
        (∀ q r' o', (q ≠ p ∨ r' ≠ r ∨ o' = 3) → st'.dag q r' o' = st.dag q r' o') ∧
        st'.broadcastNetwork = st.broadcastNetwork ∧
        st'.broadcastRecord = st.broadcastRecord := by
    intro st p hp hnet hdn hrefs
    have hlt_ref : ∀ o : Fin 4, ∀ u ∈ (relVtx r o).references, u.round ≠ r := by
      intro o u hu
      have hvr := (relVtx_validRefs hr o).round_of_mem hu
      omega
    obtain ⟨t1, ht1, hd1, hn1, hbr1⟩ :=
      hdel st p 0 hp (by decide) (hnet 0 (by decide)) (hdn 0 (by decide)) (hrefs 0 (by decide))
    obtain ⟨t2, ht2, hd2, hn2, hbr2⟩ :=
      hdel t1 p 1 hp (by decide) (hn1 ▸ hnet 1 (by decide))
        (by rw [hd1]; simp [hdn 1 (by decide)])
        (fun u hu ↦ by rw [hd1]; simp [hlt_ref 1 u hu, hrefs 1 (by decide) u hu])
    obtain ⟨t3, ht3, hd3, hn3, hbr3⟩ :=
      hdel t2 p 2 hp (by decide) (hn2 ▸ hn1 ▸ hnet 2 (by decide))
        (by rw [hd2, hd1]; simp [hdn 2 (by decide)])
        (fun u hu ↦ by rw [hd2, hd1]; simp [hlt_ref 2 u hu, hrefs 2 (by decide) u hu])
    refine ⟨t3,
      canReach_trans (canReach_single ht1)
        (canReach_trans (canReach_single ht2) (canReach_single ht3)),
      ?_, ?_, hn3.trans (hn2.trans hn1), hbr3.trans (hbr2.trans hbr1)⟩
    · intro o ho
      rw [hd3, hd2, hd1]
      fin_cases o <;> simp_all
    · intro q r' o' hq
      rw [hd3, hd2, hd1]
      rcases hq with hqp | hrr | ho3
      · simp [hqp]
      · simp [hrr]
      · subst ho3; simp
  obtain ⟨u1, hu1, hdu1, hou1, hnu1, hbru1⟩ := hdel_for_p s3 0 (by decide)
    (fun o ho ↦ hnet3 0 o ho) (fun o ho ↦ hd3_eq ▸ hnone 0 o (by decide) ho)
    (fun o ho u hu ↦ hd3_eq ▸ hprev_o 0 o (by decide) ho u hu)
  obtain ⟨u2, hu2, hdu2, hou2, hnu2, hbru2⟩ := hdel_for_p u1 1 (by decide)
    (fun o ho ↦ hnu1 ▸ hnet3 1 o ho)
    (fun o ho ↦ by rw [hou1 1 r o (Or.inl (by decide)), hd3_eq]; exact hnone 1 o (by decide) ho)
    (fun o ho u hu ↦ by
      rw [hou1 1 u.round u.creator (Or.inl (by decide)), hd3_eq]
      exact hprev_o 1 o (by decide) ho u hu)
  obtain ⟨u3, hu3, hdu3, hou3, _, hbru3⟩ := hdel_for_p u2 2 (by decide)
    (fun o ho ↦ hnu2 ▸ hnu1 ▸ hnet3 2 o ho)
    (fun o ho ↦ by
      rw [hou2 2 r o (Or.inl (by decide)), hou1 2 r o (Or.inl (by decide)), hd3_eq]
      exact hnone 2 o (by decide) ho)
    (fun o ho u hu ↦ by
      rw [hou2 2 u.round u.creator (Or.inl (by decide)),
        hou1 2 u.round u.creator (Or.inl (by decide)), hd3_eq]
      exact hprev_o 2 o (by decide) ho u hu)
  refine ⟨u3, canReach_trans hm3 (canReach_trans hu1 (canReach_trans hu2 hu3)), ?_, ?_, ?_⟩
  · intro p o hp ho
    fin_cases p
    · change u3.dag 0 r o = some (relVtx r o)
      rw [hou3 0 r o (Or.inl (by decide)), hou2 0 r o (Or.inl (by decide))]
      exact hdu1 o ho
    · change u3.dag 1 r o = some (relVtx r o)
      rw [hou3 1 r o (Or.inl (by decide))]
      exact hdu2 o ho
    · exact hdu3 o ho
    · exact absurd rfl hp
  · intro p r' o hcond
    have hc : p ≠ 0 ∨ r' ≠ r ∨ o = 3 :=
      hcond.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
    have hc1 : p ≠ 1 ∨ r' ≠ r ∨ o = 3 :=
      hcond.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
    have hc2 : p ≠ 2 ∨ r' ≠ r ∨ o = 3 :=
      hcond.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
    rw [hou3 p r' o hc2, hou2 p r' o hc1, hou1 p r' o hc, hd3_eq]
  · intro o r' hrr
    rw [hbru3, hbru2, hbru1, hbr3, hbr2, hbr1]
    simp [hrr]

private theorem relStruct_build_rounds (k : ℕ) :
    ∃ s : RelStructState (Fin 4) ℕ,
      (relStructLTS (B := ℕ) ({3} : Finset (Fin 4)) 1).CanReach relStructInit s ∧
      (∀ r, 1 ≤ r → r ≤ k → ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → s.dag p r o = some (relVtx r o)) ∧
      (∀ r, k < r → ∀ p o : Fin 4, s.dag p r o = none) ∧
      (∀ p r, s.dag p r 3 = none) ∧
      (∀ r, k < r → ∀ o : Fin 4, s.broadcastRecord o r = false) := by
  induction k with
  | zero =>
    refine ⟨relStructInit, LTS.CanReach.refl _ _, fun r hr hle ↦ by omega,
      fun _ _ p o ↦ relStructInit_dag p _ o, fun p r ↦ relStructInit_dag p r 3,
      fun r _ o ↦ relStructInit_broadcastRecord o r⟩
  | succ k ih =>
    obtain ⟨s, hm, hfilled, hempty, hno3, hbr⟩ := ih
    have hrefs : ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → ∀ u ∈ (relVtx (k + 1) o).references,
        s.dag p u.round u.creator = some u := by
      intro p o hp _ u hu
      cases k with
      | zero => cases hu
      | succ k' =>
        simp only [relVtx, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;>
        · rw [relVtx_round (by omega), relVtx_creator (by omega)]
          exact hfilled (k' + 1) (by omega) le_rfl p _ hp (by decide)
    obtain ⟨s', hm', hnew, hold, hbrold⟩ := relStruct_step_broadcast_and_deliver_round
      (s := s) (r := k + 1) (by omega)
      (fun o _ ↦ hbr (k + 1) (by omega) o)
      (fun p o _ _ ↦ hempty (k + 1) (by omega) p o)
      (fun p hp u hu ↦ hrefs p p hp hp u hu)
      hrefs
    refine ⟨s', canReach_trans hm hm', ?_, ?_, ?_, ?_⟩
    · intro r hr hle p o hp ho
      by_cases heq : r = k + 1
      · subst heq; exact hnew p o hp ho
      · rw [hold p r o (Or.inl heq)]; exact hfilled r hr (by omega) p o hp ho
    · intro r hgt p o
      rw [hold p r o (Or.inl (by omega))]; exact hempty r (by omega) p o
    · intro p r
      rw [hold p r 3 (Or.inr rfl)]; exact hno3 p r
    · intro r hgt o
      rw [hbrold o r (by omega)]; exact hbr r (by omega) o

/-! ### Protocols 1 & 2: DAG-Rider and ES BullShark Non-Vacuity -/

private theorem lift_relStruct_to_relStructGPC
    {waveSize commitThreshold : ℕ} {chooseLeader : ℕ → Fin 4}
    {s₁ s₂ : RelStructState (Fin 4) ℕ}
    (hm : (relStructLTS ({3} : Finset (Fin 4)) 1).CanReach s₁ s₂) :
    (relStructGPCLTS ({3} : Finset (Fin 4)) 1 waveSize commitThreshold chooseLeader).CanReach
      ⟨s₁, gpcInit {3}⟩ ⟨s₂, gpcInit {3}⟩ := by
  rcases hm with ⟨μs, hmtr⟩
  induction hmtr with
  | refl => exact LTS.CanReach.refl _ _
  | stepL htr _ ih =>
    exact canReach_trans
      (canReach_single (relStructGPCLTS_tr_dagAction (s := ⟨_, gpcInit {3}⟩)
        (s' := ⟨_, gpcInit {3}⟩) htr rfl))
      ih

private theorem relStructGPC_commit_single_wave
    {waveSize commitThreshold w : ℕ} {chooseLeader : ℕ → Fin 4}
    (hwsize : 2 ≤ waveSize) (hw1 : 1 ≤ w) (hcth : commitThreshold ≤ 3)
    (hLw : chooseLeader w ≠ 3)
    (hprev3 : ∀ u, 1 ≤ u → u < w → chooseLeader u = 3) :
    ∃ s : RelStructGPCState (Fin 4) ℕ,
      ReachableFrom
        (relStructGPCLTS ({3} : Finset (Fin 4)) 1 waveSize commitThreshold chooseLeader)
        (· = relStructGPCInit {3}) s ∧
      s.ordState.leaderSeq 0 = [w] ∧
      s.ordState.leaderSeq 1 = [w] ∧
      deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
        (gpcAnchor s.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize) s.dagState.dag 0)
        (s.ordState.leaderSeq 0).length ≠ [] := by
  obtain ⟨sd, hmd, hfilled, _, _, _⟩ := relStruct_build_rounds (waveSize * w)
  have hm0 :
      (relStructGPCLTS ({3} : Finset (Fin 4)) 1 waveSize commitThreshold chooseLeader).CanReach
        (relStructGPCInit {3}) ⟨sd, gpcInit {3}⟩ := by
    rw [relStructGPCInit_eq]
    exact lift_relStruct_to_relStructGPC hmd
  let s0 : RelStructGPCState (Fin 4) ℕ := ⟨sd, gpcInit {3}⟩
  have hlr_pos : 1 ≤ waveLeaderRound waveSize w := one_le_waveLeaderRound waveSize w
  have hlr_lt_cr : waveLeaderRound waveSize w < waveCommitRound waveSize w :=
    waveLeaderRound_lt_waveCommitRound hwsize hw1
  have hLw_dag : ∀ p : Fin 4, p ≠ 3 →
      sd.dag p (waveLeaderRound waveSize w) (chooseLeader w) =
        some (relVtx (waveLeaderRound waveSize w) (chooseLeader w)) := by
    intro p hp
    exact hfilled _ hlr_pos (waveLeaderRound_le_mul hwsize hw1) p (chooseLeader w) hp hLw
  have hrel_empty :
      relWaveEdges waveSize chooseLeader w
        (relVtx (waveLeaderRound waveSize w) (chooseLeader w)) = ∅ := by
    ext u
    rw [mem_relWaveEdges_iff]
    simp only [Finset.notMem_empty, iff_false, not_and, not_exists]
    intro hu1 hu2 x hx _ hxc
    exact relVtx_causalHistory_creator_ne_three _ _ hlr_pos hLw x hx (hxc.trans (hprev3 u hu1 hu2))
  let o1 : GPCState (Fin 4) := {
    commitWithRef := s0.ordState.commitWithRef
    decidedWave := s0.ordState.decidedWave
    leaderRelation := fun q w' ↦
      if q = 0 ∧ w' = w then ⟨true, ∅⟩
      else s0.ordState.leaderRelation q w'
    leaderSeq := s0.ordState.leaderSeq
    faulty := s0.ordState.faulty
  }
  let s1 : RelStructGPCState (Fin 4) ℕ := ⟨sd, o1⟩
  have htr1 :
      (relStructGPCLTS ({3} : Finset (Fin 4)) 1 waveSize commitThreshold chooseLeader).Tr s0
        (.recordWaveLeader 0 w) s1 :=
    relStructGPCLTS_tr_recordWaveLeader hw1 (by simp [s0]) (hLw_dag 0 (by decide))
      (fun u hu ↦ by rw [hrel_empty] at hu; cases hu) rfl (by simp only [s1, o1, hrel_empty])
  let o2 : GPCState (Fin 4) := {
    commitWithRef := o1.commitWithRef
    decidedWave := o1.decidedWave
    leaderRelation := fun q w' ↦
      if q = 1 ∧ w' = w then ⟨true, ∅⟩
      else o1.leaderRelation q w'
    leaderSeq := o1.leaderSeq
    faulty := o1.faulty
  }
  let s2 : RelStructGPCState (Fin 4) ℕ := ⟨sd, o2⟩
  have htr2 :
      (relStructGPCLTS ({3} : Finset (Fin 4)) 1 waveSize commitThreshold chooseLeader).Tr s1
        (.recordWaveLeader 1 w) s2 :=
    relStructGPCLTS_tr_recordWaveLeader hw1 (by simp [s1, o1, s0]) (hLw_dag 1 (by decide))
      (fun u hu ↦ by rw [hrel_empty] at hu; cases hu) rfl (by simp only [s2, o2, s1, hrel_empty])
  have hLw_cases : chooseLeader w = 0 ∨ chooseLeader w = 1 ∨ chooseLeader w = 2 := by
    generalize h : chooseLeader w = x at hLw ⊢
    fin_cases x <;> simp_all
  have hcom : ∀ p : Fin 4, p ≠ 3 →
      RelDirectCommit sd.dag waveSize commitThreshold chooseLeader p w := by
    intro p hp
    refine RelDirectCommit.mk hw1 (hLw_dag p hp) ?_
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun c : Fin 4 ↦
        ∃ x, sd.dag p (waveCommitRound waveSize w) c = some x ∧
          relVtx (waveLeaderRound waveSize w) (chooseLeader w) ∈ x.causalHistory) := by
      intro c hc
      have hc3 : c ≠ 3 := by fin_cases c <;> simp_all
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcr_pos : 1 ≤ waveCommitRound waveSize w :=
        one_le_waveCommitRound (by omega) hw1
      exact ⟨relVtx (waveCommitRound waveSize w) c,
        hfilled _ hcr_pos (waveCommitRound_le_mul waveSize w) p c hp hc3,
        relVtx_mem_causalHistory_of_le hlr_pos hlr_lt_cr hLw_cases⟩
    exact le_trans hcth (le_trans (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 4)).card)
      (Finset.card_le_card hsub))
  let o3 : GPCState (Fin 4) := {
    commitWithRef := fun q w' ↦ if q = 0 ∧ w' = w then true else o2.commitWithRef q w'
    decidedWave := fun q ↦ if q = 0 then w else o2.decidedWave q
    leaderRelation := o2.leaderRelation
    leaderSeq := fun q ↦
      if q = 0 then o2.leaderSeq 0 ++ leaderChain (o2.leaderRelation 0) (o2.decidedWave 0) w
      else o2.leaderSeq q
    faulty := o2.faulty
  }
  let s3 : RelStructGPCState (Fin 4) ℕ := ⟨sd, o3⟩
  have htr3 :
      (relStructGPCLTS ({3} : Finset (Fin 4)) 1 waveSize commitThreshold chooseLeader).Tr s2
        (.commitWave 0 w) s3 :=
    relStructGPCLTS_tr_commitWave (by simp [s2, o2, o1, s0]; omega) (by simp [s2, o2, o1])
      (hcom 0 (by decide)) rfl rfl
  let o4 : GPCState (Fin 4) := {
    commitWithRef := fun q w' ↦ if q = 1 ∧ w' = w then true else o3.commitWithRef q w'
    decidedWave := fun q ↦ if q = 1 then w else o3.decidedWave q
    leaderRelation := o3.leaderRelation
    leaderSeq := fun q ↦
      if q = 1 then o3.leaderSeq 1 ++ leaderChain (o3.leaderRelation 1) (o3.decidedWave 1) w
      else o3.leaderSeq q
    faulty := o3.faulty
  }
  let s4 : RelStructGPCState (Fin 4) ℕ := ⟨sd, o4⟩
  have htr4 :
      (relStructGPCLTS ({3} : Finset (Fin 4)) 1 waveSize commitThreshold chooseLeader).Tr s3
        (.commitWave 1 w) s4 :=
    relStructGPCLTS_tr_commitWave (by simp [s3, o3, o2, o1, s0]; omega) (by simp [s3, o3, o2])
      (hcom 1 (by decide)) rfl rfl
  have hchain0 : leaderChain (o2.leaderRelation 0) 0 w = [w] :=
    leaderChain_of_lt_empty (o2.leaderRelation 0) (by omega : 0 < w) (by simp [o2, o1])
  have hchain1 : leaderChain (o3.leaderRelation 1) 0 w = [w] :=
    leaderChain_of_lt_empty (o3.leaderRelation 1) (by omega : 0 < w) (by simp [o3, o2])
  have hseq0 : s4.ordState.leaderSeq 0 = [w] := by
    dsimp only [s4, o4]
    simp only [show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte, o3]
    have hdw0 : o2.decidedWave 0 = 0 := by simp [o2, o1, s0]
    have hls0 : o2.leaderSeq 0 = [] := by simp [o2, o1, s0]
    rw [hdw0, hls0, hchain0]; rfl
  have hseq1 : s4.ordState.leaderSeq 1 = [w] := by
    dsimp only [s4, o4]
    simp only [↓reduceIte]
    have hdw1 : o3.decidedWave 1 = 0 := by simp [o3, o2, o1, s0]
    have hls1 : o3.leaderSeq 1 = [] := by simp [o3, o2, o1, s0]
    rw [hdw1, hls1, hchain1]; rfl
  have hreach : ReachableFrom
      (relStructGPCLTS ({3} : Finset (Fin 4)) 1 waveSize commitThreshold chooseLeader)
      (· = relStructGPCInit {3}) s4 :=
    ReachableFrom.of_canReach rfl
      (canReach_trans hm0
        (canReach_trans (canReach_single htr1)
          (canReach_trans (canReach_single htr2)
            (canReach_trans (canReach_single htr3) (canReach_single htr4)))))
  have hdeliv_ne :
      deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
        (gpcAnchor s4.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize) s4.dagState.dag 0)
        (s4.ordState.leaderSeq 0).length ≠ [] := by
    have hanc0 :
        gpcAnchor s4.ordState.leaderSeq chooseLeader (waveLeaderRound waveSize)
          s4.dagState.dag 0 0 =
          some {relVtx (waveLeaderRound waveSize w) (chooseLeader w)} := by
      rw [gpcAnchor_eq_some_iff]
      refine ⟨w, relVtx (waveLeaderRound waveSize w) (chooseLeader w), ?_,
        hLw_dag 0 (by decide), rfl⟩
      simp [hseq0]
    intro hemp
    have hmem := mem_deliverUpTo_of_anchor (depEdge := fun u v ↦ u ∈ v.references)
      (by simp [hseq0] : 0 < (s4.ordState.leaderSeq 0).length) hanc0
      (Finset.mem_singleton_self _) (Vertex.self_mem_causalHistory _)
    rw [hemp] at hmem
    cases hmem
  exact ⟨s4, hreach, hseq0, hseq1, hdeliv_ne⟩

/-- **Protocol 1 (DAG-Rider) Non-Vacuity Witness**:
there exists a reachable state of `dagRiderLTS` on `Fin 4` (`f = 1`, `F = {3}`, `3 * f < n`)
where correct processes `0` and `1` commit wave 1 (`leaderSeq = [1]`), deliver non-empty blocks,
and satisfy `dagRider_bab_safety`. -/
theorem dagRider_nonvacuous :
    ∃ s : RelStructGPCState (Fin 4) ℕ,
      ReachableFrom (dagRiderLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ (0 : Fin 4)))
        (· = relStructGPCInit {3}) s ∧
      s.ordState.leaderSeq 0 = [1] ∧
      s.ordState.leaderSeq 1 = [1] ∧
      deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
        (gpcAnchor s.ordState.leaderSeq (fun _ ↦ (0 : Fin 4)) (waveLeaderRound 4) s.dagState.dag 0)
        (s.ordState.leaderSeq 0).length ≠ [] := by
  rw [dagRiderLTS_eq]
  exact relStructGPC_commit_single_wave (waveSize := 4) (commitThreshold := 3) (w := 1)
    (by omega) le_rfl le_rfl (by decide) (fun _ h1 h2 ↦ by omega)

/-- **Protocol 2 (ES BullShark) Non-Vacuity Witness**:
there exists a reachable state of `esBullSharkLTS` on `Fin 4` (`f = 1`, `F = {3}`, `3 * f < n`)
where correct processes `0` and `1` commit a positive wave `w ∈ {1, 2}` (`leaderSeq = [w]`),
deliver non-empty blocks, and satisfy `esBullShark_bab_safety`. -/
theorem esBullShark_nonvacuous :
    ∃ (s : RelStructGPCState (Fin 4) ℕ) (w : ℕ),
      1 ≤ w ∧
      ReachableFrom (esBullSharkLTS ({3} : Finset (Fin 4)) 1) (· = relStructGPCInit {3}) s ∧
      s.ordState.leaderSeq 0 = [w] ∧
      s.ordState.leaderSeq 1 = [w] ∧
      deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
        (gpcAnchor s.ordState.leaderSeq (roundRobinLeader (P := Fin 4)) (waveLeaderRound 2)
          s.dagState.dag 0)
        (s.ordState.leaderSeq 0).length ≠ [] := by
  rw [esBullSharkLTS_eq]
  by_cases h1 : roundRobinLeader (P := Fin 4) 1 = 3
  · have h2 : roundRobinLeader (P := Fin 4) 2 ≠ 3 := by
      intro h2eq
      exact roundRobinLeader_ne_of_mod_ne (P := Fin 4) (w₁ := 1) (w₂ := 2) (by decide)
        (h1.trans h2eq.symm)
    obtain ⟨s, hr, hs0, hs1, hdel⟩ := relStructGPC_commit_single_wave
      (waveSize := 2) (commitThreshold := 2) (w := 2)
      (chooseLeader := roundRobinLeader (P := Fin 4))
      le_rfl (by omega) (by omega) h2
      (fun u hu1 hu2 ↦ by rw [show u = 1 by omega]; exact h1)
    exact ⟨s, 2, by omega, hr, hs0, hs1, hdel⟩
  · obtain ⟨s, hr, hs0, hs1, hdel⟩ := relStructGPC_commit_single_wave
      (waveSize := 2) (commitThreshold := 2) (w := 1)
      (chooseLeader := roundRobinLeader (P := Fin 4))
      le_rfl le_rfl (by omega) h1 (fun _ hu1 hu2 ↦ by omega)
    exact ⟨s, 1, le_rfl, hr, hs0, hs1, hdel⟩

/-! ### Protocol 3: Cordial Miners Non-Vacuity & Genuine Byzantine Equivocation -/

private theorem unrelStruct_step_round
    {s : UnrelStructState (Fin 4) ℕ} {r : ℕ} (hr : 1 ≤ r)
    (hcr : ∀ o : Fin 4, o ≠ 3 → s.honestCreated o r = none)
    (habs : ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → relVtx r o ∉ s.dag p r o)
    (hprev : ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → ∀ u ∈ (relVtx r o).references,
      u ∈ s.dag p u.round u.creator) :
    ∃ s' : UnrelStructState (Fin 4) ℕ,
      (unrelStructLTS ({3} : Finset (Fin 4)) 1).CanReach s s' ∧
      (∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → relVtx r o ∈ s'.dag p r o) ∧
      (∀ p r' o v, v ∈ s.dag p r' o → v ∈ s'.dag p r' o) ∧
      (∀ p r' o v, (r' ≠ r ∨ o = 3) → v ∈ s'.dag p r' o → v ∈ s.dag p r' o) ∧
      (∀ o r', r' ≠ r → s'.honestCreated o r' = s.honestCreated o r') := by
  have hcreate : ∀ (st : UnrelStructState (Fin 4) ℕ) (o : Fin 4),
      o ≠ 3 → st.honestCreated o r = none →
      (∀ u ∈ (relVtx r o).references, u ∈ st.dag o u.round u.creator) →
      ∃ st', (unrelStructLTS ({3} : Finset (Fin 4)) 1).Tr st
          (.honestCreate o r (relVtx r o).block (relVtx r o).references) st' ∧
        (∀ q r' o', st'.dag q r' o' =
          if q = o ∧ r' = r ∧ o' = o then insert (relVtx r o) (st.dag q r' o')
          else st.dag q r' o') ∧
        (∀ q r', st'.honestCreated q r' =
          if q = o ∧ r' = r then some (relVtx r o) else st.honestCreated q r') := by
    intro st o ho hnone hrefs
    have hv_eq : Vertex.mk r o (relVtx r o).block (relVtx r o).references = relVtx r o := by
      cases hv : relVtx r o with
      | mk r' c' b' refs' =>
        have hr' : r' = r := by simpa [hv] using relVtx_round hr o
        have hc' : c' = o := by simpa [hv] using relVtx_creator hr o
        subst hr' hc'; rfl
    refine ⟨{
      dag := fun q r' o' ↦
        if q = o ∧ r' = r ∧ o' = o then insert (relVtx r o) (st.dag q r' o') else st.dag q r' o'
      honestCreated := fun q r' ↦
        if q = o ∧ r' = r then some (relVtx r o) else st.honestCreated q r'
    }, ?_, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    rw [unrelStructLTS_tr_iff, unrelStructStep_honestCreate_iff]
    refine ⟨by simpa using ho, hr, hnone, relVtx_validRefs hr o, hrefs, ?_⟩
    rw [hv_eq]
  have hlt_ref : ∀ o : Fin 4, ∀ u ∈ (relVtx r o).references, u.round ≠ r := by
    intro o u hu
    have hvr := (relVtx_validRefs hr o).round_of_mem hu
    omega
  obtain ⟨s1, ht1, hd1, hc1⟩ :=
    hcreate s 0 (by decide) (hcr 0 (by decide)) (hprev 0 0 (by decide) (by decide))
  obtain ⟨s2, ht2, hd2, hc2⟩ := hcreate s1 1 (by decide)
    (by rw [hc1]; simp [hcr 1 (by decide)])
    (fun u hu ↦ by rw [hd1]; simp [hlt_ref 1 u hu, hprev 1 1 (by decide) (by decide) u hu])
  obtain ⟨s3, ht3, hd3, hc3⟩ := hcreate s2 2 (by decide)
    (by rw [hc2, hc1]; simp [hcr 2 (by decide)])
    (fun u hu ↦ by rw [hd2, hd1]; simp [hlt_ref 2 u hu, hprev 2 2 (by decide) (by decide) u hu])
  have hm3 : (unrelStructLTS ({3} : Finset (Fin 4)) 1).CanReach s s3 :=
    canReach_trans (canReach_single ht1)
      (canReach_trans (canReach_single ht2) (canReach_single ht3))
  have hrecv : ∀ (st : UnrelStructState (Fin 4) ℕ) (p o : Fin 4),
      p ≠ 3 → o ≠ 3 → relVtx r o ∉ st.dag p r o → relVtx r o ∈ st.dag o r o →
      (∀ u ∈ (relVtx r o).references, u ∈ st.dag p u.round u.creator) →
      ∃ st', (unrelStructLTS ({3} : Finset (Fin 4)) 1).Tr st (.receive p r (relVtx r o) o) st' ∧
        (∀ q r' o', st'.dag q r' o' =
          if q = p ∧ r' = r ∧ o' = o then insert (relVtx r o) (st.dag q r' o')
          else st.dag q r' o') ∧
        st'.honestCreated = st.honestCreated := by
    intro st p o _ _ hnot hino hrefs
    refine ⟨{
      dag := fun q r' o' ↦
        if q = p ∧ r' = r ∧ o' = o then insert (relVtx r o) (st.dag q r' o') else st.dag q r' o'
      honestCreated := st.honestCreated
    }, ?_, fun _ _ _ ↦ rfl, rfl⟩
    rw [unrelStructLTS_tr_iff, unrelStructStep_receive_iff, relVtx_creator hr o]
    exact ⟨hnot, hino, relVtx_round hr o, hr, fun _ ↦ ⟨relVtx_validRefs hr o, hrefs⟩, rfl⟩
  have hs3_own : ∀ o : Fin 4, o ≠ 3 → relVtx r o ∈ s3.dag o r o := by
    intro o ho; rw [hd3, hd2, hd1]; fin_cases o <;> simp_all
  have hs3_other : ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → p ≠ o → relVtx r o ∉ s3.dag p r o := by
    intro p o hp ho hne
    rw [hd3, hd2, hd1]
    have h2 : ¬ (p = 2 ∧ True ∧ o = 2) := fun ⟨hp2, _, ho2⟩ ↦ hne (hp2.trans ho2.symm)
    have h1 : ¬ (p = 1 ∧ True ∧ o = 1) := fun ⟨hp1, _, ho1⟩ ↦ hne (hp1.trans ho1.symm)
    have h0 : ¬ (p = 0 ∧ True ∧ o = 0) := fun ⟨hp0, _, ho0⟩ ↦ hne (hp0.trans ho0.symm)
    simp only [h2, h1, h0, ↓reduceIte]
    exact habs p o hp ho
  have hs3_prev : ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 →
      ∀ u ∈ (relVtx r o).references, u ∈ s3.dag p u.round u.creator := by
    intro p o hp ho u hu
    rw [hd3, hd2, hd1]
    simp [hlt_ref o u hu, hprev p o hp ho u hu]
  obtain ⟨r1, hr1, hdr1, hcr1⟩ := hrecv s3 0 1 (by decide) (by decide)
    (hs3_other 0 1 (by decide) (by decide) (by decide)) (hs3_own 1 (by decide))
    (hs3_prev 0 1 (by decide) (by decide))
  obtain ⟨r2, hr2, hdr2, hcr2⟩ := hrecv r1 0 2 (by decide) (by decide)
    (by rw [hdr1]; simp [hs3_other 0 2 (by decide) (by decide) (by decide)])
    (by rw [hdr1]; simp [hs3_own 2 (by decide)])
    (fun u hu ↦ by rw [hdr1]; simp [hlt_ref 2 u hu, hs3_prev 0 2 (by decide) (by decide) u hu])
  obtain ⟨r3, hr3, hdr3, hcr3⟩ := hrecv r2 1 0 (by decide) (by decide)
    (by rw [hdr2, hdr1]; simp [hs3_other 1 0 (by decide) (by decide) (by decide)])
    (by rw [hdr2, hdr1]; simp [hs3_own 0 (by decide)])
    (fun u hu ↦ by
      rw [hdr2, hdr1]; simp [hlt_ref 0 u hu, hs3_prev 1 0 (by decide) (by decide) u hu])
  obtain ⟨r4, hr4, hdr4, hcr4⟩ := hrecv r3 1 2 (by decide) (by decide)
    (by rw [hdr3, hdr2, hdr1]; simp [hs3_other 1 2 (by decide) (by decide) (by decide)])
    (by rw [hdr3, hdr2, hdr1]; simp [hs3_own 2 (by decide)])
    (fun u hu ↦ by
      rw [hdr3, hdr2, hdr1]; simp [hlt_ref 2 u hu, hs3_prev 1 2 (by decide) (by decide) u hu])
  obtain ⟨r5, hr5, hdr5, hcr5⟩ := hrecv r4 2 0 (by decide) (by decide)
    (by rw [hdr4, hdr3, hdr2, hdr1]; simp [hs3_other 2 0 (by decide) (by decide) (by decide)])
    (by rw [hdr4, hdr3, hdr2, hdr1]; simp [hs3_own 0 (by decide)])
    (fun u hu ↦ by
      rw [hdr4, hdr3, hdr2, hdr1]; simp [hlt_ref 0 u hu, hs3_prev 2 0 (by decide) (by decide) u hu])
  obtain ⟨r6, hr6, hdr6, hcr6⟩ := hrecv r5 2 1 (by decide) (by decide)
    (by rw [hdr5, hdr4, hdr3, hdr2, hdr1]; simp [hs3_other 2 1 (by decide) (by decide) (by decide)])
    (by rw [hdr5, hdr4, hdr3, hdr2, hdr1]; simp [hs3_own 1 (by decide)])
    (fun u hu ↦ by
      rw [hdr5, hdr4, hdr3, hdr2, hdr1]
      simp [hlt_ref 1 u hu, hs3_prev 2 1 (by decide) (by decide) u hu])
  have hm_all : (unrelStructLTS ({3} : Finset (Fin 4)) 1).CanReach s r6 :=
    canReach_trans hm3
      (canReach_trans (canReach_single hr1)
        (canReach_trans (canReach_single hr2)
          (canReach_trans (canReach_single hr3)
            (canReach_trans (canReach_single hr4)
              (canReach_trans (canReach_single hr5) (canReach_single hr6))))))
  refine ⟨r6, hm_all, ?_, ?_, ?_, ?_⟩
  · intro p o hp ho
    rw [hdr6, hdr5, hdr4, hdr3, hdr2, hdr1, hd3, hd2, hd1]
    fin_cases p <;> fin_cases o <;> simp at hp ho ⊢
  · intro p r' o v hv
    have hmono : ∀ {a b : UnrelStructState (Fin 4) ℕ},
        (unrelStructLTS ({3} : Finset (Fin 4)) 1).CanReach a b →
        v ∈ a.dag p r' o → v ∈ b.dag p r' o := by
      rintro a b ⟨μs, hmtr⟩ h
      induction hmtr with
      | refl => exact h
      | stepL htr _ ih => exact ih (unrelStructStep_dag_mono (unrelStructLTS_tr_iff.1 htr) h)
    exact hmono hm_all hv
  · intro p r' o v hcond hv
    rw [hdr6, hdr5, hdr4, hdr3, hdr2, hdr1, hd3, hd2, hd1] at hv
    rcases hcond with hrr | ho3
    · simpa [hrr] using hv
    · subst ho3; simpa using hv
  · intro o r' hrr
    rw [hcr6, hcr5, hcr4, hcr3, hcr2, hcr1, hc3, hc2, hc1]
    simp [hrr]

private theorem unrelStruct_build_rounds (k : ℕ) :
    ∃ s : UnrelStructState (Fin 4) ℕ,
      (unrelStructLTS (B := ℕ) ({3} : Finset (Fin 4)) 1).CanReach unrelStructInit s ∧
      (∀ r, 1 ≤ r → r ≤ k → ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → relVtx r o ∈ s.dag p r o) ∧
      (∀ r, k < r → ∀ p o : Fin 4, s.dag p r o = ∅) ∧
      (∀ p r, s.dag p r 3 = ∅) ∧
      (∀ r, k < r → ∀ o : Fin 4, s.honestCreated o r = none) := by
  induction k with
  | zero =>
    refine ⟨unrelStructInit, LTS.CanReach.refl _ _, fun r hr hle ↦ by omega,
      fun r _ p o ↦ unrelStructInit_dag p r o, fun p r ↦ unrelStructInit_dag p r 3,
      fun r _ o ↦ unrelStructInit_honestCreated o r⟩
  | succ k ih =>
    obtain ⟨s, hm, hfilled, hempty, hno3, hcr⟩ := ih
    have hrefs : ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 → ∀ u ∈ (relVtx (k + 1) o).references,
        u ∈ s.dag p u.round u.creator := by
      intro p o hp _ u hu
      cases k with
      | zero => cases hu
      | succ k' =>
        simp only [relVtx, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;>
        · rw [relVtx_round (by omega), relVtx_creator (by omega)]
          exact hfilled (k' + 1) (by omega) le_rfl p _ hp (by decide)
    obtain ⟨s', hm', hnew, hmono, hne, hcr_old⟩ := unrelStruct_step_round
      (s := s) (r := k + 1) (by omega)
      (fun o _ ↦ hcr (k + 1) (by omega) o)
      (fun p o _ _ ↦ by rw [hempty (k + 1) (by omega) p o]; exact Set.notMem_empty _)
      hrefs
    refine ⟨s', canReach_trans hm hm', ?_, ?_, ?_, ?_⟩
    · intro r hr hle p o hp ho
      by_cases heq : r = k + 1
      · subst heq; exact hnew p o hp ho
      · exact hmono p r o (relVtx r o) (hfilled r hr (by omega) p o hp ho)
    · intro r hgt p o
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have := hne p r o v (Or.inl (by omega)) hv
      rw [hempty r (by omega) p o] at this
      exact this
    · intro p r
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have := hne p r 3 v (Or.inr rfl) hv
      rw [hno3 p r] at this
      exact this
    · intro r hgt o
      rw [hcr_old o r (by omega)]; exact hcr r (by omega) o

private theorem lift_unrelStruct_to_cordialMiners
    {chooseLeader : ℕ → Fin 4}
    {s₁ s₂ : UnrelStructState (Fin 4) ℕ}
    (hm : (unrelStructLTS ({3} : Finset (Fin 4)) 1).CanReach s₁ s₂) :
    (cordialMinersLTS ({3} : Finset (Fin 4)) 1 chooseLeader).CanReach
      ⟨s₁, gpcInit {3}⟩ ⟨s₂, gpcInit {3}⟩ := by
  rcases hm with ⟨μs, hmtr⟩
  induction hmtr with
  | refl => exact LTS.CanReach.refl _ _
  | stepL htr _ ih =>
    exact canReach_trans
      (canReach_single (cordialMinersLTS_tr_dagAction (s := ⟨_, gpcInit {3}⟩)
        (s' := ⟨_, gpcInit {3}⟩) htr rfl))
      ih

private theorem relVtx_supports_one {p q : Fin 4} (hq : q = 0 ∨ q = 1 ∨ q = 2) :
    Supports (relVtx 2 p) (relVtx 1 q) := by
  refine Supports.mk (relVtx_mem_causalHistory_succ le_rfl hq) fun v' hv' hr hc ↦ ?_
  rcases Vertex.mem_causalHistory_cases hv' with rfl | ⟨w, hw, hv'w⟩
  · simp [relVtx] at hr
  · simp only [relVtx, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;>
    · rcases Vertex.mem_causalHistory_cases hv'w with rfl | ⟨z, hz, _⟩
      · rcases hq with rfl | rfl | rfl <;> simp_all [relVtx]
      · cases hz

private theorem relVtx_ratifiesIn_three {p q : Fin 4} (hq : q = 0 ∨ q = 1 ∨ q = 2) :
    RatifiesIn 1 (relVtx 3 p) (relVtx 1 q) := by
  refine RatifiesIn.mk (Q := {0, 1, 2}) (by decide) fun w hw ↦ ?_
  have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 := by fin_cases w <;> simp_all
  exact ⟨relVtx 2 w, relVtx_mem_causalHistory_succ (by omega) hw_cases,
    rfl, rfl, relVtx_supports_one hq⟩

/-- **Protocol 3 (Cordial Miners) Non-Vacuity & Byzantine Equivocation Separation Witness**:
there exists a reachable state `s` of `cordialMinersLTS` on `Fin 4` (`f = 1`, `F = {3}`) where:
1. Faulty process `3` genuinely equivocates (`v₁ ≠ v₂` both present in honest process `0`'s DAG at
   the same slot `(1, 3)` — proving `DagConsistency` fails in `UnrelStruct`).
2. Correct processes `0` and `1` still ratify and commit wave 1 (`leaderSeq = [1]`), delivering
   non-empty blocks while satisfying `RatificationConsistency` and `cordialMiners_bab_safety`. -/
theorem cordialMiners_nonvacuous_with_equivocation :
    ∃ (s : CordialMinersState (Fin 4) ℕ) (v₁ v₂ : Vertex (Fin 4) ℕ),
      ReachableFrom (cordialMinersLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ (0 : Fin 4)))
        (· = cordialMinersInit {3}) s ∧
      v₁ ≠ v₂ ∧
      v₁ ∈ s.dagState.dag 0 1 3 ∧
      v₂ ∈ s.dagState.dag 0 1 3 ∧
      s.ordState.leaderSeq 0 = [1] ∧
      s.ordState.leaderSeq 1 = [1] ∧
      deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
        (gpcAnchor s.ordState.leaderSeq (fun _ ↦ (0 : Fin 4)) (waveLeaderRound 5)
          (ratifiedVertex s.dagState.dag 1) 0)
        (s.ordState.leaderSeq 0).length ≠ [] := by
  obtain ⟨sd, hmd, hfilled, _, hno3, _⟩ := unrelStruct_build_rounds 5
  let v₁ : Vertex (Fin 4) ℕ := Vertex.mk 1 3 100 []
  let v₂ : Vertex (Fin 4) ℕ := Vertex.mk 1 3 200 []
  have hv_ne : v₁ ≠ v₂ := fun h ↦ by
    have := congrArg Vertex.block h
    simp [v₁, v₂] at this
  let sd1 : UnrelStructState (Fin 4) ℕ := {
    dag := fun q r o ↦ if q = 3 ∧ r = 1 ∧ o = 3 then insert v₁ (sd.dag q r o) else sd.dag q r o
    honestCreated := sd.honestCreated
  }
  have hf1 : (unrelStructLTS ({3} : Finset (Fin 4)) 1).Tr sd (.faultyAdd 3 v₁) sd1 := by
    rw [unrelStructLTS_tr_iff, unrelStructStep_faultyAdd_iff]
    exact ⟨by decide, by simp [v₁], by simp [v₁], fun _ hu ↦ by simp [v₁] at hu, rfl⟩
  let sd2 : UnrelStructState (Fin 4) ℕ := {
    dag := fun q r o ↦ if q = 3 ∧ r = 1 ∧ o = 3 then insert v₂ (sd1.dag q r o) else sd1.dag q r o
    honestCreated := sd1.honestCreated
  }
  have hf2 : (unrelStructLTS ({3} : Finset (Fin 4)) 1).Tr sd1 (.faultyAdd 3 v₂) sd2 := by
    rw [unrelStructLTS_tr_iff, unrelStructStep_faultyAdd_iff]
    exact ⟨by decide, by simp [v₂], by simp [v₂], fun _ hu ↦ by simp [v₂] at hu, rfl⟩
  let sd3 : UnrelStructState (Fin 4) ℕ := {
    dag := fun q r o ↦ if q = 0 ∧ r = 1 ∧ o = 3 then insert v₁ (sd2.dag q r o) else sd2.dag q r o
    honestCreated := sd2.honestCreated
  }
  have hrv1 : (unrelStructLTS ({3} : Finset (Fin 4)) 1).Tr sd2 (.receive 0 1 v₁ 3) sd3 := by
    rw [unrelStructLTS_tr_iff, unrelStructStep_receive_iff]
    refine ⟨by simp [sd2, sd1, v₁, hno3], by simp [sd2, sd1, v₁], rfl, le_rfl,
      fun _ ↦ ⟨ValidRoundRefs.mk le_rfl (fun _ hu ↦ by cases hu) (fun h2 ↦ by omega),
        fun _ hu ↦ by cases hu⟩, rfl⟩
  let sd4 : UnrelStructState (Fin 4) ℕ := {
    dag := fun q r o ↦ if q = 0 ∧ r = 1 ∧ o = 3 then insert v₂ (sd3.dag q r o) else sd3.dag q r o
    honestCreated := sd3.honestCreated
  }
  have hrv2 : (unrelStructLTS ({3} : Finset (Fin 4)) 1).Tr sd3 (.receive 0 1 v₂ 3) sd4 := by
    rw [unrelStructLTS_tr_iff, unrelStructStep_receive_iff]
    refine ⟨by simp [sd3, sd2, sd1, v₂, hno3, hv_ne.symm], by simp [sd3, sd2, sd1, v₂], rfl, le_rfl,
      fun _ ↦ ⟨ValidRoundRefs.mk le_rfl (fun _ hu ↦ by cases hu) (fun h2 ↦ by omega),
        fun _ hu ↦ by cases hu⟩, rfl⟩
  have hmd_eq : (unrelStructLTS ({3} : Finset (Fin 4)) 1).CanReach unrelStructInit sd4 :=
    canReach_trans hmd
      (canReach_trans (canReach_single hf1)
        (canReach_trans (canReach_single hf2)
          (canReach_trans (canReach_single hrv1) (canReach_single hrv2))))
  have hm0 : (cordialMinersLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ (0 : Fin 4))).CanReach
      (cordialMinersInit {3}) ⟨sd4, gpcInit {3}⟩ := by
    rw [cordialMinersInit_eq]
    exact lift_unrelStruct_to_cordialMiners hmd_eq
  have hsd4_hon : ∀ r, 1 ≤ r → r ≤ 5 → ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 →
      relVtx r o ∈ sd4.dag p r o := by
    intro r hr hle p o hp ho
    simp only [sd4, sd3, sd2, sd1, ho, and_false, ↓reduceIte]
    exact hfilled r hr hle p o hp ho
  have hinv_sd4 : UnrelStructInv ({3} : Finset (Fin 4)) 1 sd4 :=
    unrelStruct_reachable_inv {3} 1 (ReachableFrom.of_canReach rfl hmd_eq)
  have hrat_v10 : ∀ p : Fin 4, p ≠ 3 →
      ratifiedVertex sd4.dag 1 p (waveLeaderRound 5 1) 0 = some (relVtx 1 0) := by
    intro p hp
    have his : IsRatified sd4.dag 1 p 1 0 (relVtx 1 0) :=
      IsRatified.mk rfl rfl (hsd4_hon 1 le_rfl (by omega) p 0 hp (by decide))
        (Q := {0, 1, 2}) (by decide) fun w hw ↦ by
          have hw3 : w ≠ 3 := by fin_cases w <;> simp_all
          exact ⟨relVtx 2 w, hsd4_hon 2 (by omega) (by omega) p w hp hw3,
            relVtx_supports_one (Or.inl rfl)⟩
    have huniq : ∀ v', IsRatified sd4.dag 1 p 1 0 v' → v' = relVtx 1 0 := fun v' hv' ↦
      unrelStruct_isRatified_unique thresh_four_one card_three_le hinv_sd4 hv' his
    rw [waveLeaderRound_one]
    exact ratifiedVertex_eq_some_of_unique his huniq
  have hcm_empty : cmWaveEdges 1 (fun _ ↦ (0 : Fin 4)) 1 (relVtx 1 0) = ∅ :=
    cmWaveEdges_one 1 (fun _ ↦ (0 : Fin 4)) (relVtx 1 0)
  let s0 : CordialMinersState (Fin 4) ℕ := ⟨sd4, gpcInit {3}⟩
  let o1 : GPCState (Fin 4) := {
    commitWithRef := s0.ordState.commitWithRef
    decidedWave := s0.ordState.decidedWave
    leaderRelation := fun q w' ↦
      if q = 0 ∧ w' = 1 then ⟨true, ∅⟩
      else s0.ordState.leaderRelation q w'
    leaderSeq := s0.ordState.leaderSeq
    faulty := s0.ordState.faulty
  }
  let s1 : CordialMinersState (Fin 4) ℕ := ⟨sd4, o1⟩
  have htr1 :
      (cordialMinersLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ (0 : Fin 4))).Tr s0
        (.recordWaveLeader 0 1) s1 :=
    cordialMinersLTS_tr_recordWaveLeader le_rfl (by simp [s0]) (hrat_v10 0 (by decide))
      (fun u hu ↦ by rw [hcm_empty] at hu; cases hu) rfl (by simp only [s1, o1, hcm_empty])
  let o2 : GPCState (Fin 4) := {
    commitWithRef := o1.commitWithRef
    decidedWave := o1.decidedWave
    leaderRelation := fun q w' ↦
      if q = 1 ∧ w' = 1 then ⟨true, ∅⟩
      else o1.leaderRelation q w'
    leaderSeq := o1.leaderSeq
    faulty := o1.faulty
  }
  let s2 : CordialMinersState (Fin 4) ℕ := ⟨sd4, o2⟩
  have htr2 :
      (cordialMinersLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ (0 : Fin 4))).Tr s1
        (.recordWaveLeader 1 1) s2 :=
    cordialMinersLTS_tr_recordWaveLeader le_rfl (by simp [s1, o1, s0]) (hrat_v10 1 (by decide))
      (fun u hu ↦ by rw [hcm_empty] at hu; cases hu) rfl (by simp only [s2, o2, s1, hcm_empty])
  have hcom : ∀ p : Fin 4, p ≠ 3 → CMDirectCommit sd4.dag 1 (fun _ ↦ (0 : Fin 4)) p 1 := by
    intro p hp
    refine CMDirectCommit.mk le_rfl (hrat_v10 p hp) (Q := {0, 1, 2}) (by decide) fun c hc ↦ ?_
    have hc3 : c ≠ 3 := by fin_cases c <;> simp_all
    refine ⟨relVtx 5 c, hsd4_hon 5 (by omega) le_rfl p c hp hc3, ?_⟩
    exact (relVtx_ratifiesIn_three (p := 0) (Or.inl rfl)).mono
      (relVtx_mem_causalHistory_of_le (by omega) (by omega) (Or.inl rfl))
  let o3 : GPCState (Fin 4) := {
    commitWithRef := fun q w' ↦ if q = 0 ∧ w' = 1 then true else o2.commitWithRef q w'
    decidedWave := fun q ↦ if q = 0 then 1 else o2.decidedWave q
    leaderRelation := o2.leaderRelation
    leaderSeq := fun q ↦
      if q = 0 then o2.leaderSeq 0 ++ leaderChain (o2.leaderRelation 0) (o2.decidedWave 0) 1
      else o2.leaderSeq q
    faulty := o2.faulty
  }
  let s3 : CordialMinersState (Fin 4) ℕ := ⟨sd4, o3⟩
  have htr3 :
      (cordialMinersLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ (0 : Fin 4))).Tr s2
        (.commitWave 0 1) s3 :=
    cordialMinersLTS_tr_commitWave (by simp [s2, o2, o1, s0]) (by simp [s2, o2, o1])
      (hcom 0 (by decide)) rfl rfl
  let o4 : GPCState (Fin 4) := {
    commitWithRef := fun q w' ↦ if q = 1 ∧ w' = 1 then true else o3.commitWithRef q w'
    decidedWave := fun q ↦ if q = 1 then 1 else o3.decidedWave q
    leaderRelation := o3.leaderRelation
    leaderSeq := fun q ↦
      if q = 1 then o3.leaderSeq 1 ++ leaderChain (o3.leaderRelation 1) (o3.decidedWave 1) 1
      else o3.leaderSeq q
    faulty := o3.faulty
  }
  let s4 : CordialMinersState (Fin 4) ℕ := ⟨sd4, o4⟩
  have htr4 :
      (cordialMinersLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ (0 : Fin 4))).Tr s3
        (.commitWave 1 1) s4 :=
    cordialMinersLTS_tr_commitWave (by simp [s3, o3, o2, o1, s0]) (by simp [s3, o3, o2])
      (hcom 1 (by decide)) rfl rfl
  have hchain0 : leaderChain (o2.leaderRelation 0) 0 1 = [1] :=
    leaderChain_of_lt_empty (o2.leaderRelation 0) (by omega : 0 < 1) (by simp [o2, o1])
  have hchain1 : leaderChain (o3.leaderRelation 1) 0 1 = [1] :=
    leaderChain_of_lt_empty (o3.leaderRelation 1) (by omega : 0 < 1) (by simp [o3, o2])
  have hseq0 : s4.ordState.leaderSeq 0 = [1] := by
    dsimp only [s4, o4]
    simp only [show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte, o3]
    have hdw0 : o2.decidedWave 0 = 0 := by simp [o2, o1, s0]
    have hls0 : o2.leaderSeq 0 = [] := by simp [o2, o1, s0]
    rw [hdw0, hls0, hchain0]; rfl
  have hseq1 : s4.ordState.leaderSeq 1 = [1] := by
    dsimp only [s4, o4]
    simp only [↓reduceIte]
    have hdw1 : o3.decidedWave 1 = 0 := by simp [o3, o2, o1, s0]
    have hls1 : o3.leaderSeq 1 = [] := by simp [o3, o2, o1, s0]
    rw [hdw1, hls1, hchain1]; rfl
  have hreach : ReachableFrom (cordialMinersLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ (0 : Fin 4)))
      (· = cordialMinersInit {3}) s4 :=
    ReachableFrom.of_canReach rfl
      (canReach_trans hm0
        (canReach_trans (canReach_single htr1)
          (canReach_trans (canReach_single htr2)
            (canReach_trans (canReach_single htr3) (canReach_single htr4)))))
  have hdeliv_ne :
      deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
        (gpcAnchor s4.ordState.leaderSeq (fun _ ↦ (0 : Fin 4)) (waveLeaderRound 5)
          (ratifiedVertex s4.dagState.dag 1) 0)
        (s4.ordState.leaderSeq 0).length ≠ [] := by
    have hanc0 :
        gpcAnchor s4.ordState.leaderSeq (fun _ ↦ (0 : Fin 4)) (waveLeaderRound 5)
          (ratifiedVertex s4.dagState.dag 1) 0 0 = some {relVtx 1 0} := by
      rw [gpcAnchor_eq_some_iff]
      refine ⟨1, relVtx 1 0, ?_, hrat_v10 0 (by decide), rfl⟩
      simp [hseq0]
    intro hemp
    have hmem := mem_deliverUpTo_of_anchor (depEdge := fun u v ↦ u ∈ v.references)
      (by simp [hseq0] : 0 < (s4.ordState.leaderSeq 0).length) hanc0
      (Finset.mem_singleton_self _) (Vertex.self_mem_causalHistory _)
    rw [hemp] at hmem
    cases hmem
  exact ⟨s4, v₁, v₂, hreach, hv_ne, by simp [s4, sd4, sd3], by simp [s4, sd4],
    hseq0, hseq1, hdeliv_ne⟩

/-! ### Protocol 4: Aleph Variant Non-Vacuity Witness -/

private theorem lift_relStruct_to_aleph
    {s₁ s₂ : RelStructState (Fin 4) ℕ} {o₁ : VVState (Fin 4) (Vertex (Fin 4) ℕ)}
    (hm : (relStructLTS ({3} : Finset (Fin 4)) 1).CanReach s₁ s₂) :
    ∃ o₂, (alephLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true)).CanReach
        ⟨s₁, o₁⟩ ⟨s₂, o₂⟩ ∧
      o₂.decidedFrames = o₁.decidedFrames ∧
      o₂.famousWitnesses = o₁.famousWitnesses ∧
      o₂.faulty = o₁.faulty := by
  rcases hm with ⟨μs, hmtr⟩
  induction hmtr generalizing o₁ with
  | refl => exact ⟨o₁, LTS.CanReach.refl _ _, rfl, rfl, rfl⟩
  | @stepL _ a _ _ _ htr _ ih =>
    cases a with
    | honestBroadcast p r b refs =>
      obtain ⟨o₂, hm₂, hd, hf, hfa⟩ := ih (o₁ := o₁)
      exact ⟨o₂,
        canReach_trans
          (canReach_single (alephLTS_tr_honestBroadcast (s := ⟨_, o₁⟩) (s' := ⟨_, o₁⟩) htr rfl))
          hm₂,
        hd, hf, hfa⟩
    | faultyBroadcast p r v =>
      obtain ⟨o₂, hm₂, hd, hf, hfa⟩ := ih (o₁ := o₁)
      exact ⟨o₂,
        canReach_trans
          (canReach_single (alephLTS_tr_faultyBroadcast (s := ⟨_, o₁⟩) (s' := ⟨_, o₁⟩) htr rfl))
          hm₂,
        hd, hf, hfa⟩
    | deliver p v =>
      let o_mid : VVState (Fin 4) (Vertex (Fin 4) ℕ) := {
        nodeDAG := fun q ↦ if q = p then insert v (o₁.nodeDAG q) else o₁.nodeDAG q
        decidedFrames := o₁.decidedFrames
        famousWitnesses := o₁.famousWitnesses
        faulty := o₁.faulty
      }
      obtain ⟨o₂, hm₂, hd, hf, hfa⟩ := ih (o₁ := o_mid)
      exact ⟨o₂,
        canReach_trans
          (canReach_single (alephLTS_tr_deliver (s := ⟨_, o₁⟩) (s' := ⟨_, o_mid⟩) htr rfl))
          hm₂,
        hd, hf, hfa⟩
    | faultyLocalSet p r o v =>
      obtain ⟨o₂, hm₂, hd, hf, hfa⟩ := ih (o₁ := o₁)
      exact ⟨o₂,
        canReach_trans
          (canReach_single (alephLTS_tr_faultyLocalSet (s := ⟨_, o₁⟩) (s' := ⟨_, o₁⟩) htr rfl))
          hm₂,
        hd, hf, hfa⟩

/-- **Protocol 4 (Aleph Variant) Non-Vacuity Witness**:
there exists a reachable state of `alephLTS` on `Fin 4` (`f = 1`, `F = {3}`, `3 * f < n`) where
correct processes `0` and `1` decide frame `0` via Virtual Voting, agree on a non-empty set of
3 famous witnesses, deliver non-empty blocks, and satisfy `aleph_bab_safety`. -/
theorem aleph_nonvacuous :
    ∃ s : AlephState (Fin 4) ℕ,
      ReachableFrom (alephLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true))
        (· = alephInit {3}) s ∧
      s.ordState.decidedFrames 0 0 = true ∧
      s.ordState.decidedFrames 1 0 = true ∧
      (s.ordState.famousWitnesses 0 0).Nonempty ∧
      s.ordState.famousWitnesses 0 0 = s.ordState.famousWitnesses 1 0 ∧
      deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
        (vvAnchor s.ordState 0) 1 ≠ [] := by
  obtain ⟨sd, hmd, hfilled, _, _, _⟩ := relStruct_build_rounds 3
  obtain ⟨od, hm0', hdec0, _, hfau0⟩ := lift_relStruct_to_aleph (o₁ := vvInit {3}) hmd
  have hm0 : (alephLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true)).CanReach
      (alephInit {3}) ⟨sd, od⟩ := by
    rw [alephInit_eq]; exact hm0'
  let s0 : AlephState (Fin 4) ℕ := ⟨sd, od⟩
  have hr0 : ReachableFrom (alephLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true))
      (· = alephInit {3}) s0 := ReachableFrom.of_canReach rfl hm0
  have hinv0 : AlephInv ({3} : Finset (Fin 4)) 1 s0 :=
    hr0.invariant (fun _ h ↦ h ▸ alephInv_init {3} 1) (alephInv_trInv {3} 1 _ _)
  have hr_vv0 :=
    (aleph_refines_vv (B := ℕ) ({3} : Finset (Fin 4)) 1
      (fun _ ↦ false) (fun _ ↦ true)).maps_reachable hr0
  have hvv_inv0 := vv_reachable_inv thresh_four_one {3} hr_vv0
  have hmem_v : ∀ r, 1 ≤ r → r ≤ 3 → ∀ p o : Fin 4, p ≠ 3 → o ≠ 3 →
      relVtx r o ∈ od.nodeDAG p := by
    intro r hr hle p o hp ho
    have hpF : p ∉ ({3} : Finset (Fin 4)) := by simpa using hp
    change relVtx r o ∈ s0.ordState.nodeDAG p
    rw [hinv0.nodeDAG_eq p hpF, mem_relStructVertexSet_iff, relVtx_round hr, relVtx_creator hr]
    exact hfilled r hr hle p o hp ho
  have hdec_true : ∀ o : Fin 4, o ≠ 3 →
      vvDecides (alephView (Fin 4) ℕ) 1 (fun _ ↦ false) (fun _ ↦ true) 0 o (relVtx 3 0) =
        some true := by
    intro o ho
    apply vvDecides_eq_some_true_base (by simp [relVtx]) (by rfl)
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun w : Fin 4 ↦
        ∃ u ∈ (alephView (Fin 4) ℕ).refs (relVtx 3 0),
          (alephView (Fin 4) ℕ).frame u = 0 + 1 ∧ (alephView (Fin 4) ℕ).source u = w ∧
          ∃ x ∈ (alephView (Fin 4) ℕ).refs u,
            (alephView (Fin 4) ℕ).frame x = 0 ∧ (alephView (Fin 4) ℕ).source x = o) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, alephView_refs, alephView_frame,
        alephView_source, List.mem_toFinset]
      have hw_c : w = 0 ∨ w = 1 ∨ w = 2 := by fin_cases w <;> simp_all
      have ho_c : o = 0 ∨ o = 1 ∨ o = 2 := by fin_cases o <;> simp_all
      refine ⟨relVtx 2 w, ?_, by simp [relVtx], by simp [relVtx], relVtx 1 o, ?_,
        by simp [relVtx], by simp [relVtx]⟩
      · rcases hw_c with rfl | rfl | rfl <;> simp [relVtx]
      · rcases ho_c with rfl | rfl | rfl <;> simp [relVtx]
    exact le_trans (by decide) (Finset.card_le_card hsub)
  have hdec_false :
      vvDecides (alephView (Fin 4) ℕ) 1 (fun _ ↦ false) (fun _ ↦ true) 0 3 (relVtx 3 0) =
        some false := by
    apply vvDecides_eq_some_false_base (by decide) (by simp [relVtx]) (by rfl)
    · intro u hu _
      simp only [alephView_refs, List.mem_toFinset] at hu
      rintro ⟨x, hx, _, hxs⟩
      simp only [alephView_refs, List.mem_toFinset, alephView_source] at hx hxs
      have hx_ch : x ∈ (relVtx 3 0).causalHistory :=
        Vertex.mem_causalHistory_trans (Vertex.mem_causalHistory_of_mem_references hu)
          (Vertex.mem_causalHistory_of_mem_references hx)
      exact relVtx_causalHistory_creator_ne_three 3 0 (by omega) (by decide) x hx_ch hxs
    · have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun w : Fin 4 ↦
          ∃ u ∈ (alephView (Fin 4) ℕ).refs (relVtx 3 0),
            (alephView (Fin 4) ℕ).frame u = 0 + 1 ∧ (alephView (Fin 4) ℕ).source u = w) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, alephView_refs, alephView_frame,
          alephView_source, List.mem_toFinset]
        have hw_c : w = 0 ∨ w = 1 ∨ w = 2 := by fin_cases w <;> simp_all
        refine ⟨relVtx 2 w, ?_, by simp [relVtx], by simp [relVtx]⟩
        rcases hw_c with rfl | rfl | rfl <;> simp [relVtx]
      exact le_trans (by decide) (Finset.card_le_card hsub)
  let fam : Finset (Vertex (Fin 4) ℕ) := {relVtx 1 0, relVtx 1 1, relVtx 1 2}
  have hdec_guard : ∀ p : Fin 4, p ≠ 3 →
      (∀ o : Fin 4, ∃ v ∈ od.nodeDAG p,
        (vvDecides (alephView (Fin 4) ℕ) 1 (fun _ ↦ false) (fun _ ↦ true) 0 o v).isSome) ∧
      (∀ x : Vertex (Fin 4) ℕ, x ∈ fam ↔
        ∃ u ∈ od.nodeDAG p, (alephView (Fin 4) ℕ).frame u = 0 + 1 ∧
          x ∈ (alephView (Fin 4) ℕ).refs u ∧ (alephView (Fin 4) ℕ).frame x = 0 ∧
          ∃ v ∈ od.nodeDAG p,
            vvDecides (alephView (Fin 4) ℕ) 1 (fun _ ↦ false) (fun _ ↦ true) 0
              ((alephView (Fin 4) ℕ).source x) v = some true) := by
    intro p hp
    have hpF : p ∉ od.faulty := by rw [hfau0, vvInit_faulty]; simpa using hp
    refine ⟨fun o ↦ ?_, fun x ↦ ?_⟩
    · refine ⟨relVtx 3 0, hmem_v 3 (by omega) le_rfl p 0 hp (by decide), ?_⟩
      by_cases ho : o = 3
      · subst ho; simp [hdec_false]
      · simp [hdec_true o ho]
    · constructor
      · intro hx
        simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨relVtx 2 0, hmem_v 2 (by omega) (by omega) p 0 hp (by decide), by simp [relVtx],
            by simp [alephView_refs, relVtx], by simp [relVtx],
            relVtx 3 0, hmem_v 3 (by omega) le_rfl p 0 hp (by decide),
            by simpa [alephView_source, relVtx] using hdec_true 0 (by decide)⟩
        · exact ⟨relVtx 2 0, hmem_v 2 (by omega) (by omega) p 0 hp (by decide), by simp [relVtx],
            by simp [alephView_refs, relVtx], by simp [relVtx],
            relVtx 3 0, hmem_v 3 (by omega) le_rfl p 0 hp (by decide),
            by simpa [alephView_source, relVtx] using hdec_true 1 (by decide)⟩
        · exact ⟨relVtx 2 0, hmem_v 2 (by omega) (by omega) p 0 hp (by decide), by simp [relVtx],
            by simp [alephView_refs, relVtx], by simp [relVtx],
            relVtx 3 0, hmem_v 3 (by omega) le_rfl p 0 hp (by decide),
            by simpa [alephView_source, relVtx] using hdec_true 2 (by decide)⟩
      · rintro ⟨u, hu, _, hxu, hxf, vd, hvd, hvdec⟩
        simp only [alephView_source] at hvdec
        by_cases hxs : x.creator = 3
        · have hfalse : vvDecides (alephView (Fin 4) ℕ) 1 (fun _ ↦ false) (fun _ ↦ true) 0
              x.creator (relVtx 3 0) = some false := hxs ▸ hdec_false
          have heq := vv_decision_agreement thresh_four_one hvv_inv0.ref_consistent
            hvv_inv0.prev_closed hvv_inv0.quorum_degree hpF hpF hvd
            (hmem_v 3 (by omega) le_rfl p 0 hp (by decide)) hvdec hfalse
          cases heq
        · have hx_c : x.creator = 0 ∨ x.creator = 1 ∨ x.creator = 2 := by
            generalize h : x.creator = c at hxs ⊢; fin_cases c <;> simp_all
          have href_base : relVtx 1 x.creator ∈ (alephView (Fin 4) ℕ).refs (relVtx 2 0) := by
            rcases hx_c with h | h | h <;> simp [h, alephView_refs, relVtx]
          have hxeq : x = relVtx 1 x.creator :=
            hvv_inv0.ref_consistent.eq_of_refs hpF hpF hu
              (hmem_v 2 (by omega) (by omega) p 0 hp (by decide)) hxu href_base
              (by simpa [relVtx] using hxf) (by simp [relVtx])
          rw [hxeq]
          rcases hx_c with h | h | h <;> simp [h, fam]
  let o1 : VVState (Fin 4) (Vertex (Fin 4) ℕ) := {
    nodeDAG := od.nodeDAG
    decidedFrames := fun q r' ↦ if q = 0 ∧ r' = 0 then true else od.decidedFrames q r'
    famousWitnesses := fun q r' ↦ if q = 0 ∧ r' = 0 then fam else od.famousWitnesses q r'
    faulty := od.faulty
  }
  let s1 : AlephState (Fin 4) ℕ := ⟨sd, o1⟩
  have htr1 :
      (alephLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true)).Tr s0
        (.decideFrame 0 0 fam) s1 :=
    alephLTS_tr_decideFrame rfl
      (vvLTS_tr_decideFrame (by rw [hdec0]; simp) (fun _ ↦ hdec_guard 0 (by decide)) rfl)
  let o2 : VVState (Fin 4) (Vertex (Fin 4) ℕ) := {
    nodeDAG := o1.nodeDAG
    decidedFrames := fun q r' ↦ if q = 1 ∧ r' = 0 then true else o1.decidedFrames q r'
    famousWitnesses := fun q r' ↦ if q = 1 ∧ r' = 0 then fam else o1.famousWitnesses q r'
    faulty := o1.faulty
  }
  let s2 : AlephState (Fin 4) ℕ := ⟨sd, o2⟩
  have htr2 :
      (alephLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true)).Tr s1
        (.decideFrame 1 0 fam) s2 :=
    alephLTS_tr_decideFrame rfl
      (vvLTS_tr_decideFrame (by simp [s1, o1, hdec0]) (fun _ ↦ hdec_guard 1 (by decide)) rfl)
  have hreach : ReachableFrom (alephLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true))
      (· = alephInit {3}) s2 :=
    ReachableFrom.of_canReach rfl
      (canReach_trans hm0 (canReach_trans (canReach_single htr1) (canReach_single htr2)))
  have hanc0 : vvAnchor s2.ordState 0 0 = some fam :=
    vvAnchor_eq_some_iff.2 ⟨by simp [s2, o2, o1], by simp [s2, o2, o1]⟩
  have hdeliv_ne :
      deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
        (vvAnchor s2.ordState 0) 1 ≠ [] := by
    intro hemp
    have hmem := mem_deliverUpTo_of_anchor (depEdge := fun u v ↦ u ∈ v.references)
      (by omega : 0 < 1) hanc0 (by simp [fam] : relVtx 1 0 ∈ fam)
      (Vertex.self_mem_causalHistory _)
    rw [hemp] at hmem
    cases hmem
  exact ⟨s2, hreach, by simp [s2, o2, o1], by simp [s2, o2],
    ⟨relVtx 1 0, by simp [s2, o2, o1, fam]⟩, by simp [s2, o2, o1], hdeliv_ne⟩

end Papers.arxiv_2407_02167
