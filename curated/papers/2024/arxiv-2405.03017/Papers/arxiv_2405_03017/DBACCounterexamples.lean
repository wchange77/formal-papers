module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Lewis Tseng, "Fault-tolerant
   Consensus in Anonymous Dynamic Network", arXiv:2405.03017, https://arxiv.org/abs/2405.03017.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03017.DBAC
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Discrepancy Counterexamples for Algorithm DBAC

This module provides compiling counterexamples witnessing three repairable discrepancies in
Section 5 of Qinzi Zhang and Lewis Tseng, *Fault-tolerant Consensus in Anonymous Dynamic Network*
(`arXiv:2405.03017`), under standard Lean axioms:

1. `Papers.arxiv_2405_03017.dbac_termination_counterexample_literal_dynaDegree`: under literal
   Definition 1 (`main.tex:245`, incoming neighbors need not be fault-free), DBAC stalls at phase
   `1` for `n = 6, f = 1, T = 1` even when the Byzantine node broadcasts every round.
2. `Papers.arxiv_2405_03017.dbac_lemma6_counterexample_literal_pivot`: Lemma 6
   (`lem:BACR-agreement`, `main.tex:742-772`) with literal initial pivot `w_{2f+1}^p` fails at
   `n = 8, f = 1` (`n ≥ 5f + 1`) even under fault-free `(2, 5)`-dynaDegree.
3. `Papers.arxiv_2405_03017.dbac_lemma5_counterexample_non_atomic_loop`: executing the per-round
   port loop of Algorithm 2 (`main.tex:515-527`) literally without exiting upon reaching quorum
   allows a node to advance two phases in a single round, falsifying Lemma 5's step inclusion
   `interval(V_{t+1}^{(p+1)}) ⊆ interval(V_t^{(p)})` (`eq:claim-bac-validity`, `main.tex:707`)
   at `n = 6, f = 1` even under fault-free `(2, 4)`-dynaDegree.
-/

public section

namespace Papers.arxiv_2405_03017

open Cslib.Distributed.ApproxAgreement

/-! ### Counterexample 1: DBAC Termination under Literal Definition 1 (`main.tex:245, 626`) -/

/-- 6-node static graph in which each fault-free node `u ∈ {0..4}` has 4 distinct incoming
neighbors: Byzantine node `5` plus the 3 fault-free nodes `w ∈ {0..4}` other than `u` and
`(u + 1) % 5`. -/
def dbacTermCounterexampleGraph : DynamicGraph 6 :=
  DynamicGraph.ofAdj
    (fun _ w u => w ≠ u ∧ (w = 5 ∨ (u.1 < 5 ∧ w.1 < 5 ∧ w.1 ≠ (u.1 + 1) % 5)))
    (fun _ _ h => h.1 rfl)

/-- **Discrepancy counterexample (`main.tex:245, 626-633`)**: under literal Definition 1 (where
incoming neighbors need not be fault-free), for `n = 6, f = 1, T = 1, D = ⌊(6 + 3)/2⌋ = 4`,
Byzantine node `5` broadcasts `⟨0, 0⟩` every round (never silent), literal `(1, 4)`-dynaDegree
holds, yet every fault-free node stalls at phase `1` forever and never outputs when `pEnd ≥ 2`. -/
theorem dbac_termination_counterexample_literal_dynaDegree {pEnd : ℕ} (hp : 2 ≤ pEnd) :
    let B : Finset (Fin 6) := {5}
    let byz : ByzantineStrategy 6 DBACMsg := fun _ _ _ => some ⟨0, 0⟩
    let P := PortNumbering.id 6
    let x : Fin 6 → ℝ := fun _ => 0
    B.card ≤ 1 ∧ 5 * 1 + 1 ≤ 6 ∧
    SatisfiesDynaDegreeStrict dbacTermCounterexampleGraph B 1 ((6 + 3 * 1) / 2) ∧
    (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ t : ℕ, ∀ u : Fin 6, u ∉ B →
      (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x t u).phase ≤ 1 ∧
      (dbacSync 6 1 pEnd P).output
        ((dbacSync 6 1 pEnd P).byzState B byz dbacTermCounterexampleGraph P x t u) = none := by
  intro B byz P x
  refine ⟨by simp [B], by omega, ?_, fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
  · refine ⟨by omega, ⟨le_rfl, by omega, fun t v hv => ?_⟩⟩
    have hv5 : v.1 < 5 := by
      have : v ≠ 5 := by simpa [B] using hv
      omega
    have hsub : (Finset.univ.erase v).erase ⟨(v.1 + 1) % 5, by omega⟩ ⊆
        dbacTermCounterexampleGraph.aggInNeighbors 1 t v := by
      intro w hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      simp only [DynamicGraph.mem_aggInNeighbors, dbacTermCounterexampleGraph,
        DynamicGraph.adj_ofAdj]
      refine ⟨t, le_rfl, by omega, hw.2, ?_⟩
      by_cases hw5 : w = 5
      · exact Or.inl hw5
      · right
        have hwlt : w.1 < 5 := by omega
        refine ⟨hv5, hwlt, fun heq => hw.1 (Fin.ext heq)⟩
    have hne : (⟨(v.1 + 1) % 5, by omega⟩ : Fin 6) ∈ Finset.univ.erase v := by
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hne, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  · have hq1 : 1 < dbacQuorum 6 1 := by rw [dbacQuorum_eq]; omega
    have hclean : ∀ k : ℕ, ∀ v : Fin 6, v ∉ B →
        (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).phase ≤ 1 ∧
        ((dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).phase = 1 →
          (5 : Fin 6) ∉ (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).received ∧
          (⟨(v.1 + 1) % 5, by omega⟩ : Fin 6) ∉
            (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).received) := by
      intro k
      induction k with
      | zero =>
        intro v _
        have h0 : (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x 0 v).phase = 0 := by
          rw [dbacSt_zero, dbacReset_phase]
        exact ⟨by omega, fun h => by omega⟩
      | succ k ihk =>
        intro v hv
        have hv5 : v.1 < 5 := by
          have : v ≠ 5 := by simpa [B] using hv
          omega
        obtain ⟨hv_le, hv_rec⟩ := ihk v hv
        have hcard_k :=
          (dbacSt_inv 1 pEnd B byz dbacTermCounterexampleGraph P x (by omega) k v).2.2.1
        have hsp_k :=
          (dbacSt_inv 1 pEnd B byz dbacTermCounterexampleGraph P x (by omega) k v).1
        rw [dbacSt_succ]
        obtain ⟨_, _, hstay | hadv⟩ := dbacUpdate_spec 1 pEnd hq1
          ((dbacSync 6 1 pEnd P).byzInbox B byz dbacTermCounterexampleGraph P k
            (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k) v) _ hcard_k
        · obtain ⟨hp_eq, _, _, _, hmem, _, _⟩ := hstay
          refine ⟨by omega, fun hp1 => ?_⟩
          have hk1 : (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).phase = 1 := by
            omega
          obtain ⟨h5_not, hnext_not⟩ := hv_rec hk1
          constructor
          · intro h5_in
            rcases hmem 5 h5_in with h0 | ⟨m, hm, hpm, _⟩
            · exact h5_not h0
            · have h5adj : dbacTermCounterexampleGraph.adj k 5 v := by
                simp only [dbacTermCounterexampleGraph, DynamicGraph.adj_ofAdj]
                exact ⟨fun h => hv (by simpa [B] using h.symm), by simp⟩
              have hbyz := (dbacSync 6 1 pEnd P).byzInbox_of_byz_adj B byz
                dbacTermCounterexampleGraph P k
                (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k) (by simp [B]) h5adj
              simp only [P, PortNumbering.id_apply, Equiv.refl_apply, byz] at hbyz
              rw [hbyz] at hm
              obtain rfl := Option.some.inj hm
              dsimp only at hpm
              omega
          · intro hnx_in
            set nx : Fin 6 := ⟨(v.1 + 1) % 5, by omega⟩
            rcases hmem nx hnx_in with h0 | ⟨m, hm, _, _⟩
            · exact hnext_not h0
            · have hne : (P v).symm nx ≠ v := by
                simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply]
                intro h; have := congrArg Fin.val h; dsimp only [nx] at this; omega
              have hnadj : ¬ dbacTermCounterexampleGraph.adj k ((P v).symm nx) v := by
                simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply,
                  dbacTermCounterexampleGraph, DynamicGraph.adj_ofAdj]
                rintro ⟨_, h5 | ⟨_, _, hneq⟩⟩
                · have := congrArg Fin.val h5; dsimp only [nx] at this; omega
                · exact hneq rfl
              have hnone := (dbacSync 6 1 pEnd P).byzInbox_of_not_adj B byz
                dbacTermCounterexampleGraph P k
                (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k) hne hnadj
              rw [hnone] at hm
              simp at hm
        · obtain ⟨hp_eq, hrec_eq, _, _, _, R, _, hRcard, _, _, hRmem, _⟩ := hadv
          by_cases hk1 :
              (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).phase = 1
          · exfalso
            obtain ⟨h5_not, hnext_not⟩ := hv_rec hk1
            set nx : Fin 6 := ⟨(v.1 + 1) % 5, by omega⟩
            have h5_notR : (5 : Fin 6) ∉ R := by
              intro h5_in
              rcases hRmem 5 h5_in with h0 | ⟨m, hm, hpm, _⟩
              · exact h5_not h0
              · have h5adj : dbacTermCounterexampleGraph.adj k 5 v := by
                  simp only [dbacTermCounterexampleGraph, DynamicGraph.adj_ofAdj]
                  exact ⟨fun h => hv (by simpa [B] using h.symm), by simp⟩
                have hbyz := (dbacSync 6 1 pEnd P).byzInbox_of_byz_adj B byz
                  dbacTermCounterexampleGraph P k
                  (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k) (by simp [B]) h5adj
                simp only [P, PortNumbering.id_apply, Equiv.refl_apply, byz] at hbyz
                rw [hbyz] at hm
                obtain rfl := Option.some.inj hm
                dsimp only at hpm
                omega
            have hnx_notR : nx ∉ R := by
              intro hnx_in
              rcases hRmem nx hnx_in with h0 | ⟨m, hm, _, _⟩
              · exact hnext_not h0
              · have hne : (P v).symm nx ≠ v := by
                  simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply]
                  intro h; have := congrArg Fin.val h; dsimp only [nx] at this; omega
                have hnadj : ¬ dbacTermCounterexampleGraph.adj k ((P v).symm nx) v := by
                  simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply,
                    dbacTermCounterexampleGraph, DynamicGraph.adj_ofAdj]
                  rintro ⟨_, h5 | ⟨_, _, hneq⟩⟩
                  · have := congrArg Fin.val h5; dsimp only [nx] at this; omega
                  · exact hneq rfl
                have hnone := (dbacSync 6 1 pEnd P).byzInbox_of_not_adj B byz
                  dbacTermCounterexampleGraph P k
                  (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k) hne hnadj
                rw [hnone] at hm
                simp at hm
            have hRsub : R ⊆ (Finset.univ.erase (5 : Fin 6)).erase nx := by
              intro w hw
              exact Finset.mem_erase.mpr ⟨fun h => hnx_notR (h ▸ hw),
                Finset.mem_erase.mpr ⟨fun h => h5_notR (h ▸ hw), Finset.mem_univ w⟩⟩
            have hnx5 : nx ∈ Finset.univ.erase (5 : Fin 6) := by
              refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
              have := congrArg Fin.val h; dsimp only [nx] at this; omega
            have hle := Finset.card_le_card hRsub
            rw [Finset.card_erase_of_mem hnx5,
              Finset.card_erase_of_mem (Finset.mem_univ (5 : Fin 6)),
              Finset.card_univ, Fintype.card_fin] at hle
            rw [dbacQuorum_eq] at hRcard
            omega
          · refine ⟨by omega, fun _ => ?_⟩
            rw [hrec_eq, hsp_k]
            simp only [P, PortNumbering.id_apply, Equiv.refl_apply, Finset.mem_singleton]
            constructor
            · intro h; omega
            · intro h; have := congrArg Fin.val h; dsimp at this; omega
    intro t u hu
    have hle := (hclean t u hu).1
    refine ⟨hle, ?_⟩
    rw [dbacSync_output, ← dbacSt_eq]
    cases hdec : (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x t u).decided with
    | none => rfl
    | some d =>
      have hge :=
        (dbacSt_inv 1 pEnd B byz dbacTermCounterexampleGraph P x (by omega) t u).2.2.2.2.2.2 d hdec
      omega

/-! ### Counterexample 2: Literal Pivot `w_{2f+1}^p` in Lemma 6 (`main.tex:742-772`) -/

/-- 8-node dynamic graph for the Lemma 6 literal-pivot counterexample: in round `0`, nodes `{2..6}`
receive from `{2..7}` (6 senders = `dbacQuorum 8 1`) while `{0, 1}` receive no external messages;
from round `1` onward the graph is complete (satisfying fault-free `(2, 5)`-dynaDegree). -/
def dbacLemma6CounterexampleGraph : DynamicGraph 8 :=
  DynamicGraph.ofAdj (fun t w u => w ≠ u ∧ (t = 0 → 2 ≤ u.1 ∧ 2 ≤ w.1))
    (fun _ _ h => h.1 rfl)

/-- **Discrepancy counterexample (`main.tex:742-772`)**: for `n = 8, f = 1` (`n ≥ 5f + 1`),
`B = {7}`, fault-free inputs `(0, 0, 0, 1, 1, 1, 1)`, and `dbacLemma6CounterexampleGraph`
(which satisfies fault-free `(2, 5)`-dynaDegree with `D = ⌊(8+3)/2⌋ = 5`), the literal Lemma 6
initial pivot `w_{2f+1}^0 = w_3^0` (0-based index `2`) equals `0`, giving `A_1^0 = 1/2`, whereas
every first fault-free node to reach phase `1` (nodes `2..6`, reaching phase `1` at round `1`)
has phase-`1` state value `1 > 1/2 = A_1^0`. -/
theorem dbac_lemma6_counterexample_literal_pivot :
    let B : Finset (Fin 8) := {7}
    let byz : ByzantineStrategy 8 DBACMsg := fun _ _ _ => some ⟨1, 0⟩
    let P := PortNumbering.id 8
    let x : Fin 8 → ℝ := fun i => if i.1 < 3 then 0 else 1
    B.card ≤ 1 ∧ 5 * 1 + 1 ≤ 8 ∧
    SatisfiesFaultFreeDynaDegree dbacLemma6CounterexampleGraph B 2 ((8 + 3 * 1) / 2) ∧
    (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) ∧
    let V0 := dbacPhaseMultiset 1 1 B byz dbacLemma6CounterexampleGraph P x 0
    have hV0 : 3 ≤ (mSort V0).length := by
      rw [length_mSort]
      dsimp only [V0]
      rw [dbacPhaseMultiset_eq, Multiset.card_map, ← Finset.card_def]
      decide
    let wLiteralPivot := (mSort V0)[2]'(by omega)
    let wMax0 := (mSort V0)[(mSort V0).length - 1]'(by omega)
    dbacStrictRank 1 1 B byz dbacLemma6CounterexampleGraph P x 0 2 = 0 ∧
    dbacSeqB wMax0 wLiteralPivot 1 <
      dbacPhaseVal 1 1 B byz dbacLemma6CounterexampleGraph P x 2 1 := by
  intro B byz P x
  have hG : SatisfiesFaultFreeDynaDegree dbacLemma6CounterexampleGraph B 2 ((8 + 3 * 1) / 2) := by
    refine ⟨by omega, by omega, fun t v hv => ?_⟩
    have hsub : (Finset.univ.erase v) \ B ⊆
        dbacLemma6CounterexampleGraph.aggHonestInNeighbors B 2 t v := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_erase] at hw
      simp only [DynamicGraph.mem_aggHonestInNeighbors, dbacLemma6CounterexampleGraph,
        DynamicGraph.adj_ofAdj]
      refine ⟨hw.2, t + 1, by omega, by omega, hw.1.1, fun h => by omega⟩
    have hcard := Finset.card_le_card hsub
    have hBsub : B ⊆ Finset.univ.erase v := by
      intro w hw
      have hw7 : w = 7 := by simpa [B] using hw
      subst hw7
      exact Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hw), Finset.mem_univ _⟩
    have hdiff : ((Finset.univ.erase v) \ B).card = 6 := by
      rw [Finset.card_sdiff_of_subset hBsub, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
      simp [B]
    omega
  have hx01 : ∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1 := fun k _ => by
    simp only [x]; split_ifs <;> norm_num
  refine ⟨by simp [B], by omega, hG, hx01, ?_⟩
  intro V0 hV0 wLiteralPivot wMax0
  have hV0_eq : V0 = Multiset.ofList ([0, 0, 0, 1, 1, 1, 1] : List ℝ) := by
    have hBc : (Bᶜ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    have hzero : ∀ u : Fin 8,
        dbacPhaseVal 1 1 B byz dbacLemma6CounterexampleGraph P x u 0 = x u :=
      dbacPhaseVal_zero 1 1 B byz dbacLemma6CounterexampleGraph P x (by omega)
    rw [show V0 = dbacPhaseMultiset 1 1 B byz dbacLemma6CounterexampleGraph P x 0 from rfl,
      dbacPhaseMultiset_eq, hBc]
    have hmap : ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)).val.map
        (fun u => dbacPhaseVal 1 1 B byz dbacLemma6CounterexampleGraph P x u 0) =
        ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)).val.map x :=
      Multiset.map_congr rfl fun u _ => hzero u
    rw [hmap]
    simp only [x]
    norm_num
    rfl
  have hsort_V0 : mSort V0 = [0, 0, 0, 1, 1, 1, 1] := by
    rw [hV0_eq, mSort_coe]
    norm_num [sortLE, insertSorted]
  have hpivot0 : wLiteralPivot = 0 := by
    simp only [wLiteralPivot, hsort_V0]
    norm_num
  have hmax1 : wMax0 = 1 := by
    simp only [wMax0, hsort_V0]
    norm_num
  have hst0 : ∀ u : Fin 8, dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0 u =
      dbacReset 1 u (x u) 0 none := fun u => by
    rw [dbacSt_zero]; simp [P]
  have hinbox2 : ∀ q : Fin 8,
      (dbacSync 8 1 1 P).byzInbox B byz dbacLemma6CounterexampleGraph P 0
        (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) 2 q =
      if q.1 < 2 then none else some ⟨x q, 0⟩ := by
    intro q
    by_cases hq2 : q = 2
    · subst hq2
      have hself := (dbacSync 8 1 1 P).byzInbox_self B byz dbacLemma6CounterexampleGraph P 0
        (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) 2
      simp only [P, PortNumbering.id_apply, Equiv.refl_apply, dbacSync_send, hst0,
        dbacReset_val, dbacReset_phase] at hself
      rw [hself]
      simp [x]
    · by_cases hlt : q.1 < 2
      · have hne : (P 2).symm q ≠ 2 := by simpa [P] using hq2
        have hnadj : ¬ dbacLemma6CounterexampleGraph.adj 0 ((P 2).symm q) 2 := by
          simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply,
            dbacLemma6CounterexampleGraph, DynamicGraph.adj_ofAdj]
          rintro ⟨_, h⟩
          have := h trivial
          omega
        rw [(dbacSync 8 1 1 P).byzInbox_of_not_adj B byz dbacLemma6CounterexampleGraph P 0
          (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) hne hnadj]
        simp [hlt]
      · have hadj : dbacLemma6CounterexampleGraph.adj 0 q 2 := by
          simp only [dbacLemma6CounterexampleGraph, DynamicGraph.adj_ofAdj]
          exact ⟨hq2, fun _ => by omega⟩
        by_cases hq7 : q = 7
        · subst hq7
          have hbyz := (dbacSync 8 1 1 P).byzInbox_of_byz_adj B byz
            dbacLemma6CounterexampleGraph P 0
            (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) (by simp [B]) hadj
          simp only [P, PortNumbering.id_apply, Equiv.refl_apply, byz] at hbyz
          rw [hbyz]
          simp [x]
        · have hqB : q ∉ B := by simpa [B] using hq7
          have hhon := (dbacSync 8 1 1 P).byzInbox_of_honest_adj B byz
            dbacLemma6CounterexampleGraph P 0
            (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) hqB hadj
          simp only [P, PortNumbering.id_apply, Equiv.refl_apply, dbacSync_send, hst0,
            dbacReset_val, dbacReset_phase] at hhon
          rw [hhon]
          simp [hlt]
  have hst1_2 : (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 1 2).phase = 1 ∧
      (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 1 2).val = 1 := by
    have hstep : dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 1 2 =
        dbacUpdate 1 1 (dbacReset 1 2 (x 2) 0 none)
          ((dbacSync 8 1 1 P).byzInbox B byz dbacLemma6CounterexampleGraph P 0
            (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) 2) := by
      rw [dbacSt_succ, hst0]
    have hcard0 : (dbacReset 1 (2 : Fin 8) (x 2) 0 none).received.card < dbacQuorum 8 1 := by
      rw [dbacReset_received, dbacQuorum_eq]; simp
    rw [hstep]
    obtain ⟨_, hclt, hstay | hadv⟩ :=
      dbacUpdate_spec 1 1 (by rw [dbacQuorum_eq]; omega)
        ((dbacSync 8 1 1 P).byzInbox B byz dbacLemma6CounterexampleGraph P 0
          (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) 2) _ hcard0
    · exfalso
      obtain ⟨_, _, _, _, _, _, hall⟩ := hstay
      have hsub : ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) ⊆
          (dbacUpdate 1 1 (dbacReset 1 2 (x 2) 0 none)
            ((dbacSync 8 1 1 P).byzInbox B byz dbacLemma6CounterexampleGraph P 0
              (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) 2)).received := by
        intro q hq
        have hqge : ¬ q.1 < 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hm := hinbox2 q
        simp only [hqge, ↓reduceIte] at hm
        exact hall q ⟨x q, 0⟩ hm (by simp [dbacReset_phase])
      have h6 := Finset.card_le_card hsub
      have hcard6 : ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)).card = 6 := by decide
      rw [dbacQuorum_eq] at hclt
      omega
    · obtain ⟨hp1, _, _, _, _, R, vals, hRcard, _, hRkeep, hRmem, hRval⟩ := hadv
      refine ⟨by simpa [dbacReset_phase] using hp1, ?_⟩
      have hR_sub : R ⊆ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by
        intro q hqR
        rcases hRmem q hqR with h0 | ⟨m, hm, _, _⟩
        · rw [dbacReset_received, Finset.mem_singleton] at h0
          subst h0; decide
        · rw [hinbox2 q] at hm
          by_cases hlt : q.1 < 2
          · simp [hlt] at hm
          · fin_cases q <;> simp at hlt ⊢
      have hR_eq : R = ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by
        refine Finset.eq_of_subset_of_card_le hR_sub ?_
        have : ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)).card = 6 := by decide
        rw [dbacQuorum_eq] at hRcard
        omega
      have hvals_eq : ∀ q ∈ R, vals q = x q := by
        intro q hqR
        rcases hRmem q hqR with h0 | ⟨m, hm, _, hmv⟩
        · have hq2 : q = 2 := by simpa [dbacReset_received] using h0
          subst hq2
          rw [hRkeep 2 h0, dbacReset_storedVal]
        · rw [hinbox2 q] at hm
          by_cases hlt : q.1 < 2
          · simp [hlt] at hm
          · simp only [hlt, ↓reduceIte] at hm
            rw [hmv, ← Option.some.inj hm]
      rw [hRval, Multiset.map_congr rfl fun q hq => hvals_eq q (Finset.mem_def.mpr hq), hR_eq]
      have hlist : (({2, 3, 4, 5, 6, 7} : Finset (Fin 8)).val.map x) =
          Multiset.ofList ([0, 1, 1, 1, 1, 1] : List ℝ) := by
        simp only [x]
        norm_num
        rfl
      rw [hlist, multisetMidTrim_coe]
      norm_num [midTrim, trimmed, sortLE, insertSorted]
  have hentry2 : dbacEntryRound 1 1 B byz dbacLemma6CounterexampleGraph P x 2 1 = 1 := by
    apply le_antisymm
    · exact dbacEntryRound_le 1 1 B byz dbacLemma6CounterexampleGraph P x 2 hst1_2.1.ge
    · by_contra hlt
      push Not at hlt
      have h0 : dbacEntryRound 1 1 B byz dbacLemma6CounterexampleGraph P x 2 1 = 0 := by omega
      have hph := dbacEntryRound_phase_eq 1 1 B byz dbacLemma6CounterexampleGraph P x (by omega)
        ⟨1, hst1_2.1.ge⟩
      rw [h0, hst0, dbacReset_phase] at hph
      omega
  have hrank0 : dbacStrictRank 1 1 B byz dbacLemma6CounterexampleGraph P x 0 2 = 0 := by
    rw [dbacStrictRank_eq_zero_iff]
    intro w hw
    simp only [zero_add, hentry2]
    have hw_reach : ∃ t, 1 ≤ (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x t w).phase :=
      ⟨1 * 2, dbac_phase_progress 1 1 B byz dbacLemma6CounterexampleGraph P x (by omega) hG 1 w
        hw⟩
    have hph := dbacEntryRound_phase_eq 1 1 B byz dbacLemma6CounterexampleGraph P x (by omega)
      hw_reach
    by_contra hlt
    push Not at hlt
    have h0 : dbacEntryRound 1 1 B byz dbacLemma6CounterexampleGraph P x w 1 = 0 := by omega
    rw [h0, hst0, dbacReset_phase] at hph
    omega
  have hval2 : dbacPhaseVal 1 1 B byz dbacLemma6CounterexampleGraph P x 2 1 = 1 := by
    rw [← dbacSt_val_eq_dbacPhaseVal 1 1 B byz dbacLemma6CounterexampleGraph P x
      (by omega) hst1_2.1, hst1_2.2]
  refine ⟨hrank0, ?_⟩
  rw [hval2, hpivot0, hmax1, dbacSeqB_succ, dbacSeqB_zero]
  norm_num

/-! ### Counterexample 3: Non-Atomic Port Loop in Algorithm 2 (`main.tex:515-527, 707`) -/

/-- Literal port-loop body of Algorithm 2 (`main.tex:515-527`) **without** exiting the per-round
`For` loop upon reaching quorum and advancing to `s.phase + 1`. -/
noncomputable def dbacNonAtomicStepPort {n : ℕ} (f pEnd : ℕ) (s : DBACState n)
    (port : Fin n) (msg : Option DBACMsg) : DBACState n :=
  match msg with
  | none => s
  | some m =>
    let s₁ : DBACState n :=
      if s.phase ≤ m.phase ∧ port ∉ s.received then
        { s with
          received := insert port s.received
          storedVal := Function.update s.storedVal port m.val }
      else
        s
    if dbacQuorum n f ≤ s₁.received.card then
      let v' := multisetMidTrim f (s₁.received.val.map s₁.storedVal)
      dbacReset pEnd s₁.selfPort v' (s₁.phase + 1) s₁.decided
    else
      s₁

/-- Full round update under the literal non-atomic port loop of Algorithm 2. -/
noncomputable def dbacNonAtomicUpdate {n : ℕ} (f pEnd : ℕ) (s : DBACState n)
    (inbox : Fin n → Option DBACMsg) : DBACState n :=
  (List.finRange n).foldl (fun acc port => dbacNonAtomicStepPort f pEnd acc port (inbox port)) s

/-- Non-atomic Algorithm 2 as a `SyncProtocol` (using a `pEnd ≤ phase` output guard or literal
`phase = pEnd` check; for `pEnd = 2` the transition dynamics before `2` are identical). -/
noncomputable def dbacNonAtomicSync (n f pEnd : ℕ) (P : PortNumbering n) :
    SyncProtocol n ℝ (DBACState n) DBACMsg where
  init i x := dbacReset pEnd (P i i) x 0 none
  send _ _ s := ⟨s.val, s.phase⟩
  update _ _ s inbox := dbacNonAtomicUpdate f pEnd s inbox
  output s := s.decided
  output_irrevocable _ _ s inbox v hv := by
    change ((List.finRange n).foldl
      (fun acc port => dbacNonAtomicStepPort f pEnd acc port (inbox port)) s).decided = some v
    suffices ∀ (ps : List (Fin n)) (s₀ : DBACState n), s₀.decided = some v →
        (ps.foldl (fun acc port => dbacNonAtomicStepPort f pEnd acc port (inbox port))
          s₀).decided = some v from this (List.finRange n) s hv
    intro ps
    induction ps with
    | nil => intro s₀ h; exact h
    | cons p ps ih =>
      intro s₀ h
      apply ih
      dsimp only
      unfold dbacNonAtomicStepPort
      cases inbox p with
      | none => exact h
      | some m =>
        dsimp only
        split_ifs <;> first | rw [h, dbacReset_decided_some] | exact h

/-- Non-atomic DBAC global state at round `t` and node `u`. -/
noncomputable def dbacNonAtomicSt {n : ℕ} (f pEnd : ℕ) (B : Finset (Fin n))
    (byz : ByzantineStrategy n DBACMsg) (G : DynamicGraph n) (P : PortNumbering n)
    (x : Fin n → ℝ) (t : ℕ) (u : Fin n) : DBACState n :=
  (dbacNonAtomicSync n f pEnd P).byzState B byz G P x t u

/-- Earliest round at which `dbacNonAtomicSt` reaches phase `≥ p`. -/
noncomputable def dbacNonAtomicEntryRound {n : ℕ} (f pEnd : ℕ) (B : Finset (Fin n))
    (byz : ByzantineStrategy n DBACMsg) (G : DynamicGraph n) (P : PortNumbering n)
    (x : Fin n → ℝ) (u : Fin n) (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, p ≤ (dbacNonAtomicSt f pEnd B byz G P x t u).phase then Nat.find h else 0

/-- State value of node `u` upon reaching phase `p` under `dbacNonAtomicSt`. -/
noncomputable def dbacNonAtomicPhaseVal {n : ℕ} (f pEnd : ℕ) (B : Finset (Fin n))
    (byz : ByzantineStrategy n DBACMsg) (G : DynamicGraph n) (P : PortNumbering n)
    (x : Fin n → ℝ) (u : Fin n) (p : ℕ) : ℝ :=
  (dbacNonAtomicSt f pEnd B byz G P x
    (dbacNonAtomicEntryRound f pEnd B byz G P x u p) u).val

/-- Set of fault-free nodes in phase `≥ p` at the start of round `t` under `dbacNonAtomicSt`. -/
noncomputable def dbacNonAtomicNodesAt {n : ℕ} (f pEnd : ℕ) (B : Finset (Fin n))
    (byz : ByzantineStrategy n DBACMsg) (G : DynamicGraph n) (P : PortNumbering n)
    (x : Fin n → ℝ) (t p : ℕ) : Finset (Fin n) := by
  classical
  exact Bᶜ.filter fun u => p ≤ (dbacNonAtomicSt f pEnd B byz G P x t u).phase

/-- Multiset `V_t^(p)` of phase-`p` state values under `dbacNonAtomicSt` (`main.tex:661`). -/
noncomputable def dbacNonAtomicMultisetAt {n : ℕ} (f pEnd : ℕ) (B : Finset (Fin n))
    (byz : ByzantineStrategy n DBACMsg) (G : DynamicGraph n) (P : PortNumbering n)
    (x : Fin n → ℝ) (t p : ℕ) : Multiset ℝ :=
  (dbacNonAtomicNodesAt f pEnd B byz G P x t p).val.map
    (fun u => dbacNonAtomicPhaseVal f pEnd B byz G P x u p)

/-- 6-node dynamic graph for the non-atomic port-loop counterexample: in round `0`, node `0`
receives from `{2, 3, 4}`, node `1` has no incoming links, and nodes `{2, 3, 4}` receive from
`{0, 2, 3, 4, 5}`; from round `1` onward the graph is complete (satisfying fault-free
`(2, 4)`-dynaDegree). -/
def dbacNonAtomicGraph : DynamicGraph 6 :=
  DynamicGraph.ofAdj
    (fun t w u =>
      w ≠ u ∧ (t = 0 →
        (u = 0 ∧ (w = 2 ∨ w = 3 ∨ w = 4)) ∨
        ((u = 2 ∨ u = 3 ∨ u = 4) ∧ (w = 0 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5))))
    (fun _ _ h => h.1 rfl)

/-- **Discrepancy counterexample (`main.tex:515-527, 707`)**: for `n = 6, f = 1` (`n ≥ 5f + 1`),
`B = {5}`, `dbacNonAtomicGraph` (which satisfies fault-free `(2, 4)`-dynaDegree with
`D = ⌊(6 + 3)/2⌋ = 4`), and inputs `(0, 0, 1, 1, 1, 1)`, running Algorithm 2's port loop without
breaking on quorum (`line:BACR-atomic1`–`line:BACR-atomic2`) lets node `0` advance
twice in round `1` (reaching phase `1` with value `1/2` after port `1`, then reaching phase `2`
with value `3/4` after port `5`), so `3/4 ∈ V_2^(2)` while `V_1^(1) = {1, 1, 1}`, falsifying
`interval(V_{t+1}^{(p+1)}) ⊆ interval(V_t^{(p)})` (`eq:claim-bac-validity`, `main.tex:707`) in the
proof of Lemma 5. -/
theorem dbac_lemma5_counterexample_non_atomic_loop :
    let B : Finset (Fin 6) := {5}
    let byz : ByzantineStrategy 6 DBACMsg :=
      fun t _ _ => if t = 0 then some ⟨1, 0⟩ else some ⟨0, 1⟩
    let P := PortNumbering.id 6
    let x : Fin 6 → ℝ := fun i => if i.1 < 2 then 0 else 1
    B.card ≤ 1 ∧ 5 * 1 + 1 ≤ 6 ∧
    SatisfiesFaultFreeDynaDegree dbacNonAtomicGraph B 2 ((6 + 3 * 1) / 2) ∧
    (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) ∧
    ¬ (mInterval (dbacNonAtomicMultisetAt 1 2 B byz dbacNonAtomicGraph P x 2 2) ⊆
        mInterval (dbacNonAtomicMultisetAt 1 2 B byz dbacNonAtomicGraph P x 1 1)) := by
  intro B byz P x
  have hG : SatisfiesFaultFreeDynaDegree dbacNonAtomicGraph B 2 ((6 + 3 * 1) / 2) := by
    refine ⟨by omega, by omega, fun t v hv => ?_⟩
    have hsub : (Finset.univ.erase v) \ B ⊆
        dbacNonAtomicGraph.aggHonestInNeighbors B 2 t v := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_erase] at hw
      simp only [DynamicGraph.mem_aggHonestInNeighbors, dbacNonAtomicGraph, DynamicGraph.adj_ofAdj]
      refine ⟨hw.2, t + 1, by omega, by omega, hw.1.1, fun h => by omega⟩
    have hcard := Finset.card_le_card hsub
    have hBsub : B ⊆ Finset.univ.erase v := by
      intro w hw
      have hw5 : w = 5 := by simpa [B] using hw
      subst hw5
      exact Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hw), Finset.mem_univ _⟩
    have hdiff : ((Finset.univ.erase v) \ B).card = 4 := by
      rw [Finset.card_sdiff_of_subset hBsub, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
      simp [B]
    omega
  have hx01 : ∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1 := fun k _ => by
    simp only [x]; split_ifs <;> norm_num
  refine ⟨by simp [B], by omega, hG, hx01, ?_⟩
  have hfr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  have hst0 : ∀ u : Fin 6, dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0 u =
      dbacReset 2 u (x u) 0 none := fun u => by
    simp [dbacNonAtomicSt, SyncProtocol.byzState_zero, dbacNonAtomicSync, P]
  have hquorum6 : dbacQuorum 6 1 = 5 := by rw [dbacQuorum_eq]
  -- Helper for evaluating `dbacNonAtomicStepPort` without reducing `ℝ` inside `if` unless needed.
  have hmid_01111 : multisetMidTrim 1 (Multiset.ofList ([0, 1, 1, 1, 1] : List ℝ)) = 1 := by
    rw [multisetMidTrim_coe]; norm_num [midTrim, trimmed, sortLE, insertSorted]
  have hmid_00111 :
      multisetMidTrim 1 (Multiset.ofList ([0, 0, 1, 1, 1] : List ℝ)) = 1 / 2 := by
    rw [multisetMidTrim_coe]; norm_num [midTrim, trimmed, sortLE, insertSorted]
  have hmid_h1110 :
      multisetMidTrim 1 (Multiset.ofList ([1 / 2, 1, 1, 1, 0] : List ℝ)) = 3 / 4 := by
    rw [multisetMidTrim_coe]; norm_num [midTrim, trimmed, sortLE, insertSorted]
  have hstep_none : ∀ (s : DBACState 6) (p : Fin 6), dbacNonAtomicStepPort 1 2 s p none = s :=
    fun _ _ => rfl
  have hstep_skip : ∀ (s : DBACState 6) (p : Fin 6) (m : DBACMsg),
      ¬ (s.phase ≤ m.phase ∧ p ∉ s.received) →
      s.received.card < 5 → dbacNonAtomicStepPort 1 2 s p (some m) = s := by
    intro s p m hnc hlt
    unfold dbacNonAtomicStepPort
    dsimp only
    simp only [hnc, ↓reduceIte, hquorum6]
    split_ifs with hq
    · omega
    · rfl
  -- Round-0 inbox helper.
  have h52 : ¬ (5 ≤ 2) := by decide
  have h53 : ¬ (5 ≤ 3) := by decide
  have h54 : ¬ (5 ≤ 4) := by decide
  have hPq : ∀ i j : Fin 6, P i j = j := fun i j => by simp [P]
  have hPsym : ∀ i j : Fin 6, (P i).symm j = j := fun i j => by simp [P]
  classical
  have hin0 : ∀ u q : Fin 6,
      (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) u q =
      if q = u then some ⟨x u, 0⟩
      else if dbacNonAtomicGraph.adj 0 q u then
        if q = 5 then some ⟨1, 0⟩ else some ⟨x q, 0⟩
      else none := by
    intro u q
    by_cases hqu : q = u
    · subst hqu
      have hself := (dbacNonAtomicSync 6 1 2 P).byzInbox_self B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) q
      rw [hPq q q] at hself
      rw [hself]
      simp [dbacNonAtomicSync, hst0, dbacReset_val, dbacReset_phase]
    · by_cases hadj : dbacNonAtomicGraph.adj 0 q u
      · by_cases hq5 : q = 5
        · subst hq5
          have hbyz := (dbacNonAtomicSync 6 1 2 P).byzInbox_of_byz_adj B byz
            dbacNonAtomicGraph P 0 (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0)
            (by simp [B]) hadj
          rw [hPq u 5] at hbyz
          rw [hbyz]
          simp [hqu, hadj, byz]
        · have hqB : q ∉ B := by simpa [B] using hq5
          have hhon := (dbacNonAtomicSync 6 1 2 P).byzInbox_of_honest_adj B byz
            dbacNonAtomicGraph P 0 (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) hqB hadj
          rw [hPq u q] at hhon
          rw [hhon]
          simp [hqu, hadj, hq5, dbacNonAtomicSync, hst0, dbacReset_val, dbacReset_phase]
      · have hne : (P u).symm q ≠ u := by rw [hPsym]; exact hqu
        have hnadj : ¬ dbacNonAtomicGraph.adj 0 ((P u).symm q) u := by rw [hPsym]; exact hadj
        have hnone := (dbacNonAtomicSync 6 1 2 P).byzInbox_of_not_adj B byz
          dbacNonAtomicGraph P 0 (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) hne hnadj
        simp [hqu, hadj, hnone]
  -- Exact round-1 states for all fault-free nodes `0..4`.
  have hst1_0 : dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1 0 =
      { selfPort := 0
        phase := 0
        val := 0
        received := {0, 2, 3, 4}
        storedVal := fun q => if q = 2 ∨ q = 3 ∨ q = 4 then 1 else 0
        decided := none } := by
    rw [dbacNonAtomicSt, SyncProtocol.byzState_succ]
    change dbacNonAtomicUpdate 1 2 (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0 0)
      ((dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) 0) = _
    have hi0 : (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) 0 0 = some ⟨0, 0⟩ := by
      rw [hin0]; simp [x]
    have hi1 : (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) 0 1 = none := by
      rw [hin0]; simp [dbacNonAtomicGraph, DynamicGraph.adj_ofAdj]
    have hi2 : (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) 0 2 = some ⟨1, 0⟩ := by
      rw [hin0]; simp [dbacNonAtomicGraph, DynamicGraph.adj_ofAdj, x]
    have hi3 : (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) 0 3 = some ⟨1, 0⟩ := by
      rw [hin0]; simp [dbacNonAtomicGraph, DynamicGraph.adj_ofAdj, x]
    have hi4 : (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) 0 4 = some ⟨1, 0⟩ := by
      rw [hin0]; simp [dbacNonAtomicGraph, DynamicGraph.adj_ofAdj, x]
    have hi5 : (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) 0 5 = none := by
      rw [hin0]; simp [dbacNonAtomicGraph, DynamicGraph.adj_ofAdj]
    have hx0 : x 0 = 0 := by simp [x]
    have h20 : ¬ (2 ≤ 0) := by decide
    unfold dbacNonAtomicUpdate
    rw [hfr6, hst0, hx0]
    simp only [List.foldl_cons, List.foldl_nil, hi0, hi1, hi2, hi3, hi4, hi5]
    rw [hstep_skip _ 0 ⟨0, 0⟩ (by simp [dbacReset_received]) (by simp [dbacReset_received])]
    rw [hstep_none]
    simp only [dbacNonAtomicStepPort, dbacReset_phase, dbacReset_received, hquorum6]
    have hc2 : (insert (2 : Fin 6) ({0} : Finset (Fin 6))).card = 2 := by decide
    have hc3 : (insert (3 : Fin 6) (insert (2 : Fin 6) ({0} : Finset (Fin 6)))).card = 3 := by
      decide
    have hc4 :
        (insert (4 : Fin 6) (insert (3 : Fin 6) (insert 2 ({0} : Finset (Fin 6))))).card = 4 := by
      decide
    have hm2 : (2 : Fin 6) ∉ ({0} : Finset (Fin 6)) := by decide
    have hm3 : (3 : Fin 6) ∉ insert (2 : Fin 6) ({0} : Finset (Fin 6)) := by decide
    have hm4 : (4 : Fin 6) ∉ insert (3 : Fin 6) (insert 2 ({0} : Finset (Fin 6))) := by decide
    simp only [le_rfl, true_and, hm2, hm3, hm4, not_false_eq_true, ↓reduceIte, hc2, hc3, hc4,
      h52, h53, h54]
    ext q <;> simp only [dbacReset_selfPort, dbacReset_val, dbacReset_decided_none,
      h20, ↓reduceIte]
    · decide +revert
    · fin_cases q <;> simp [dbacReset_storedVal]
  have hst1_1 : dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1 1 =
      dbacReset 2 1 0 0 none := by
    rw [dbacNonAtomicSt, SyncProtocol.byzState_succ]
    change dbacNonAtomicUpdate 1 2 (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0 1)
      ((dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) 1) = _
    have hi : ∀ q : Fin 6,
        (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
          (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) 1 q =
        if q = 1 then some ⟨0, 0⟩ else none := fun q => by
      rw [hin0]; by_cases hq1 : q = 1 <;> simp [hq1, dbacNonAtomicGraph, DynamicGraph.adj_ofAdj, x]
    unfold dbacNonAtomicUpdate
    rw [hfr6, hst0]
    simp only [List.foldl_cons, List.foldl_nil, hi, x]
    simp only [Fin.reduceEq, ↓reduceIte, hstep_none]
    rw [hstep_skip _ 1 ⟨0, 0⟩ (by simp [dbacReset_received]) (by simp [dbacReset_received])]
    simp
  have hst1_234 : ∀ u ∈ ({2, 3, 4} : Finset (Fin 6)),
      dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1 u = dbacReset 2 u 1 1 none := by
    intro u hu
    rw [dbacNonAtomicSt, SyncProtocol.byzState_succ]
    change dbacNonAtomicUpdate 1 2 (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0 u)
      ((dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) u) = _
    have hu_disj : u = 2 ∨ u = 3 ∨ u = 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu; exact hu
    have hi : ∀ q : Fin 6,
        (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 0
          (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 0) u q =
        if q = 1 then none else if q = 0 then some ⟨0, 0⟩ else some ⟨1, 0⟩ := fun q => by
      rw [hin0]
      rcases hu_disj with rfl | rfl | rfl <;> fin_cases q <;>
        simp [dbacNonAtomicGraph, DynamicGraph.adj_ofAdj, x]
    unfold dbacNonAtomicUpdate
    rw [hfr6, hst0]
    simp only [List.foldl_cons, List.foldl_nil, hi]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hstep_none]
    rcases hu_disj with rfl | rfl | rfl
    · have hx2 : x 2 = 1 := by simp [x]
      rw [hx2]
      simp only [dbacNonAtomicStepPort, dbacReset_phase, dbacReset_received, hquorum6]
      have hc0 : (insert (0 : Fin 6) ({2} : Finset (Fin 6))).card = 2 := by decide
      have hm0 : (0 : Fin 6) ∉ ({2} : Finset (Fin 6)) := by decide
      have hm2 : ¬ ((2 : Fin 6) ∉ insert 0 ({2} : Finset (Fin 6))) := by decide
      have hc3 : (insert (3 : Fin 6) (insert (0 : Fin 6) ({2} : Finset (Fin 6)))).card = 3 := by
        decide
      have hm3 : (3 : Fin 6) ∉ insert (0 : Fin 6) ({2} : Finset (Fin 6)) := by decide
      have hc4 :
          (insert (4 : Fin 6) (insert (3 : Fin 6) (insert 0 ({2} : Finset (Fin 6))))).card = 4 :=
        by decide
      have hm4 :
          (4 : Fin 6) ∉ insert (3 : Fin 6) (insert 0 ({2} : Finset (Fin 6))) := by decide
      have hc5 :
          (insert (5 : Fin 6)
            (insert (4 : Fin 6) (insert 3 (insert 0 ({2} : Finset (Fin 6)))))).card = 5 := by
        decide
      have hm5 :
          (5 : Fin 6) ∉ insert (4 : Fin 6) (insert 3 (insert 0 ({2} : Finset (Fin 6)))) := by
        decide
      simp only [le_rfl, true_and, hm0, hm2, hm3, hm4, hm5, not_false_eq_true, ↓reduceIte,
        hc0, hc3, hc4, hc5, h52, h53, h54]
      have hv_eq :
          (insert (5 : Fin 6) (insert 4 (insert 3 (insert 0 ({2} : Finset (Fin 6)))))).val =
          Multiset.ofList ([5, 4, 3, 0, 2] : List (Fin 6)) := by
        rw [Finset.insert_val_of_notMem hm5, Finset.insert_val_of_notMem hm4,
          Finset.insert_val_of_notMem hm3, Finset.insert_val_of_notMem hm0, Finset.singleton_val]
        rfl
      rw [hv_eq, Multiset.map_coe, List.map]
      norm_num [Function.update]
      norm_num [midTrim, trimmed, sortLE, insertSorted]
    · have hx3 : x 3 = 1 := by simp [x]
      rw [hx3]
      simp only [dbacNonAtomicStepPort, dbacReset_phase, dbacReset_received, hquorum6]
      have hc0 : (insert (0 : Fin 6) ({3} : Finset (Fin 6))).card = 2 := by decide
      have hm0 : (0 : Fin 6) ∉ ({3} : Finset (Fin 6)) := by decide
      have hc2 : (insert (2 : Fin 6) (insert (0 : Fin 6) ({3} : Finset (Fin 6)))).card = 3 := by
        decide
      have hm2 : (2 : Fin 6) ∉ insert (0 : Fin 6) ({3} : Finset (Fin 6)) := by decide
      have hm3 : ¬ ((3 : Fin 6) ∉ insert 2 (insert 0 ({3} : Finset (Fin 6)))) := by decide
      have hc4 :
          (insert (4 : Fin 6) (insert (2 : Fin 6) (insert 0 ({3} : Finset (Fin 6))))).card = 4 :=
        by decide
      have hm4 :
          (4 : Fin 6) ∉ insert (2 : Fin 6) (insert 0 ({3} : Finset (Fin 6))) := by decide
      have hc5 :
          (insert (5 : Fin 6)
            (insert (4 : Fin 6) (insert 2 (insert 0 ({3} : Finset (Fin 6)))))).card = 5 := by
        decide
      have hm5 :
          (5 : Fin 6) ∉ insert (4 : Fin 6) (insert 2 (insert 0 ({3} : Finset (Fin 6)))) := by
        decide
      simp only [le_rfl, true_and, hm0, hm2, hm3, hm4, hm5, not_false_eq_true, ↓reduceIte,
        hc0, hc2, hc4, hc5, h52, h53, h54]
      have hv_eq :
          (insert (5 : Fin 6) (insert 4 (insert 2 (insert 0 ({3} : Finset (Fin 6)))))).val =
          Multiset.ofList ([5, 4, 2, 0, 3] : List (Fin 6)) := by
        rw [Finset.insert_val_of_notMem hm5, Finset.insert_val_of_notMem hm4,
          Finset.insert_val_of_notMem hm2, Finset.insert_val_of_notMem hm0, Finset.singleton_val]
        rfl
      rw [hv_eq, Multiset.map_coe, List.map]
      norm_num [Function.update]
      norm_num [midTrim, trimmed, sortLE, insertSorted]
    · have hx4 : x 4 = 1 := by simp [x]
      rw [hx4]
      simp only [dbacNonAtomicStepPort, dbacReset_phase, dbacReset_received, hquorum6]
      have hc0 : (insert (0 : Fin 6) ({4} : Finset (Fin 6))).card = 2 := by decide
      have hm0 : (0 : Fin 6) ∉ ({4} : Finset (Fin 6)) := by decide
      have hc2 : (insert (2 : Fin 6) (insert (0 : Fin 6) ({4} : Finset (Fin 6)))).card = 3 := by
        decide
      have hm2 : (2 : Fin 6) ∉ insert (0 : Fin 6) ({4} : Finset (Fin 6)) := by decide
      have hc3 :
          (insert (3 : Fin 6) (insert (2 : Fin 6) (insert 0 ({4} : Finset (Fin 6))))).card = 4 :=
        by decide
      have hm3 :
          (3 : Fin 6) ∉ insert (2 : Fin 6) (insert 0 ({4} : Finset (Fin 6))) := by decide
      have hm4 :
          ¬ ((4 : Fin 6) ∉ insert 3 (insert 2 (insert 0 ({4} : Finset (Fin 6))))) := by decide
      have hc5 :
          (insert (5 : Fin 6)
            (insert (3 : Fin 6) (insert 2 (insert 0 ({4} : Finset (Fin 6)))))).card = 5 := by
        decide
      have hm5 :
          (5 : Fin 6) ∉ insert (3 : Fin 6) (insert 2 (insert 0 ({4} : Finset (Fin 6)))) := by
        decide
      simp only [le_rfl, true_and, hm0, hm2, hm3, hm4, hm5, not_false_eq_true, ↓reduceIte,
        hc0, hc2, hc3, hc5, h52, h53, h54]
      have hv_eq :
          (insert (5 : Fin 6) (insert 3 (insert 2 (insert 0 ({4} : Finset (Fin 6)))))).val =
          Multiset.ofList ([5, 3, 2, 0, 4] : List (Fin 6)) := by
        rw [Finset.insert_val_of_notMem hm5, Finset.insert_val_of_notMem hm3,
          Finset.insert_val_of_notMem hm2, Finset.insert_val_of_notMem hm0, Finset.singleton_val]
        rfl
      rw [hv_eq, Multiset.map_coe, List.map]
      norm_num [Function.update]
      norm_num [midTrim, trimmed, sortLE, insertSorted]
  -- Round-2 state of node `0` (advances from phase `0` to `1` at port `1`, then `1` to `2` at `5`).
  have hst2_0 : dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 2 0 =
      dbacReset 2 0 (3 / 4) 2 none := by
    rw [dbacNonAtomicSt, SyncProtocol.byzState_succ]
    change dbacNonAtomicUpdate 1 2 (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1 0)
      ((dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 1
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1) 0) = _
    have hadj1 : ∀ q : Fin 6, q ≠ 0 → dbacNonAtomicGraph.adj 1 q 0 := by
      intro q hq
      simp only [dbacNonAtomicGraph, DynamicGraph.adj_ofAdj]
      exact ⟨hq, fun h => by omega⟩
    have hi0 : (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 1
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1) 0 0 = some ⟨0, 0⟩ := by
      have hself := (dbacNonAtomicSync 6 1 2 P).byzInbox_self B byz dbacNonAtomicGraph P 1
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1) 0
      rw [hPq 0 0] at hself
      rw [hself]
      simp [dbacNonAtomicSync, hst1_0]
    have hi1 : (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 1
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1) 0 1 = some ⟨0, 0⟩ := by
      have hhon := (dbacNonAtomicSync 6 1 2 P).byzInbox_of_honest_adj B byz dbacNonAtomicGraph P 1
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1) (by simp [B]) (hadj1 1 (by decide))
      rw [hPq 0 1] at hhon
      rw [hhon]
      simp [dbacNonAtomicSync, hst1_1, dbacReset_val, dbacReset_phase]
    have hi234 : ∀ q ∈ ({2, 3, 4} : Finset (Fin 6)),
        (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 1
          (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1) 0 q = some ⟨1, 1⟩ := by
      intro q hq
      have hq0 : q ≠ 0 := by
        rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl <;> decide
      have hqB : q ∉ B := by
        rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl <;> decide
      have hhon := (dbacNonAtomicSync 6 1 2 P).byzInbox_of_honest_adj B byz dbacNonAtomicGraph P 1
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1) hqB (hadj1 q hq0)
      rw [hPq 0 q] at hhon
      rw [hhon]
      simp [dbacNonAtomicSync, hst1_234 q hq, dbacReset_val, dbacReset_phase]
    have hi2 := hi234 2 (by decide)
    have hi3 := hi234 3 (by decide)
    have hi4 := hi234 4 (by decide)
    have hi5 : (dbacNonAtomicSync 6 1 2 P).byzInbox B byz dbacNonAtomicGraph P 1
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1) 0 5 = some ⟨0, 1⟩ := by
      have hbyz := (dbacNonAtomicSync 6 1 2 P).byzInbox_of_byz_adj B byz dbacNonAtomicGraph P 1
        (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x 1) (by simp [B]) (hadj1 5 (by decide))
      rw [hPq 0 5] at hbyz
      exact hbyz
    unfold dbacNonAtomicUpdate
    rw [hfr6, hst1_0]
    simp only [List.foldl_cons, List.foldl_nil, hi0, hi1, hi2, hi3, hi4, hi5]
    rw [hstep_skip _ 0 ⟨0, 0⟩ (by decide) (by decide)]
    -- Port 1 triggers first phase advance (`0 → 1`, `val = 1/2`).
    have hm1 : (1 : Fin 6) ∉ ({0, 2, 3, 4} : Finset (Fin 6)) := by decide
    have hc1 : (insert (1 : Fin 6) ({0, 2, 3, 4} : Finset (Fin 6))).card = 5 := by decide
    have hv1 : (insert (1 : Fin 6) ({0, 2, 3, 4} : Finset (Fin 6))).val =
        Multiset.ofList ([1, 0, 2, 3, 4] : List (Fin 6)) := by
      rw [Finset.insert_val_of_notMem hm1]; decide
    let s1 : DBACState 6 :=
      { selfPort := 0
        phase := 0
        val := 0
        received := {0, 2, 3, 4}
        storedVal := fun q => if q = 2 ∨ q = 3 ∨ q = 4 then 1 else 0
        decided := none }
    have hp1 : dbacNonAtomicStepPort 1 2 s1 1 (some ⟨0, 0⟩) = dbacReset 2 0 (1 / 2) 1 none := by
      simp only [dbacNonAtomicStepPort, s1, le_rfl, true_and, hm1, not_false_eq_true, ↓reduceIte,
        hquorum6, hc1]
      rw [hv1, Multiset.map_coe, List.map]
      norm_num [Function.update]
      norm_num [midTrim, trimmed, sortLE, insertSorted]
    rw [hp1]
    -- Ports `2..5` trigger second phase advance (`1 → 2`, `val = 3/4`).
    simp only [dbacNonAtomicStepPort, dbacReset_phase, dbacReset_received, hquorum6]
    have hm2 : (2 : Fin 6) ∉ ({0} : Finset (Fin 6)) := by decide
    have hc2 : (insert (2 : Fin 6) ({0} : Finset (Fin 6))).card = 2 := by decide
    have hm3 : (3 : Fin 6) ∉ insert (2 : Fin 6) ({0} : Finset (Fin 6)) := by decide
    have hc3 : (insert (3 : Fin 6) (insert (2 : Fin 6) ({0} : Finset (Fin 6)))).card = 3 := by
      decide
    have hm4 : (4 : Fin 6) ∉ insert (3 : Fin 6) (insert 2 ({0} : Finset (Fin 6))) := by decide
    have hc4 :
        (insert (4 : Fin 6) (insert (3 : Fin 6) (insert 2 ({0} : Finset (Fin 6))))).card = 4 := by
      decide
    have hm5 :
        (5 : Fin 6) ∉ insert (4 : Fin 6) (insert 3 (insert 2 ({0} : Finset (Fin 6)))) := by decide
    have hc5 :
        (insert (5 : Fin 6)
          (insert (4 : Fin 6) (insert 3 (insert 2 ({0} : Finset (Fin 6)))))).card = 5 := by
      decide
    simp only [le_rfl, true_and, hm2, hm3, hm4, hm5, not_false_eq_true, ↓reduceIte,
      hc2, hc3, hc4, hc5, h52, h53, h54]
    have hv2 :
        (insert (5 : Fin 6) (insert 4 (insert 3 (insert 2 ({0} : Finset (Fin 6)))))).val =
        Multiset.ofList ([5, 4, 3, 2, 0] : List (Fin 6)) := by
      rw [Finset.insert_val_of_notMem hm5, Finset.insert_val_of_notMem hm4,
        Finset.insert_val_of_notMem hm3, Finset.insert_val_of_notMem hm2, Finset.singleton_val]
      rfl
    rw [hv2, Multiset.map_coe, List.map]
    norm_num [Function.update]
    norm_num [midTrim, trimmed, sortLE, insertSorted]
  -- Compute `V_1^(1) = {1, 1, 1}` and show `3/4 ∈ V_2^(2)`, violating `mInterval` inclusion.
  have hnodes1 : dbacNonAtomicNodesAt 1 2 B byz dbacNonAtomicGraph P x 1 1 = {2, 3, 4} := by
    ext u
    simp only [dbacNonAtomicNodesAt, Finset.mem_filter, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases u
    · simp [B, hst1_0]
    · simp [B, hst1_1]
    · simp [B, hst1_234 2 (by decide), dbacReset_phase]
    · simp [B, hst1_234 3 (by decide), dbacReset_phase]
    · simp [B, hst1_234 4 (by decide), dbacReset_phase]
    · simp [B]
  have hval_234 : ∀ u ∈ ({2, 3, 4} : Finset (Fin 6)),
      dbacNonAtomicPhaseVal 1 2 B byz dbacNonAtomicGraph P x u 1 = 1 := by
    intro u hu
    have h1 := hst1_234 u hu
    have hex : ∃ t, 1 ≤ (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x t u).phase :=
      ⟨1, by rw [h1, dbacReset_phase]⟩
    have hentry : dbacNonAtomicEntryRound 1 2 B byz dbacNonAtomicGraph P x u 1 = 1 := by
      classical
      simp only [dbacNonAtomicEntryRound, hex, ↓reduceDIte]
      apply le_antisymm (Nat.find_min' hex (by rw [h1, dbacReset_phase]))
      by_contra hlt
      have h0 : Nat.find hex = 0 := by omega
      have hspec := Nat.find_spec hex
      rw [h0, hst0, dbacReset_phase] at hspec
      omega
    simp only [dbacNonAtomicPhaseVal, hentry, h1, dbacReset_val]
  have hV11 : dbacNonAtomicMultisetAt 1 2 B byz dbacNonAtomicGraph P x 1 1 =
      Multiset.ofList ([1, 1, 1] : List ℝ) := by
    rw [dbacNonAtomicMultisetAt, hnodes1]
    have hmap : ({2, 3, 4} : Finset (Fin 6)).val.map
        (fun u => dbacNonAtomicPhaseVal 1 2 B byz dbacNonAtomicGraph P x u 1) =
        ({2, 3, 4} : Finset (Fin 6)).val.map (fun _ => (1 : ℝ)) :=
      Multiset.map_congr rfl fun u hu => hval_234 u (Finset.mem_def.mpr hu)
    rw [hmap]
    rfl
  have h0_mem : (0 : Fin 6) ∈ dbacNonAtomicNodesAt 1 2 B byz dbacNonAtomicGraph P x 2 2 := by
    simp [dbacNonAtomicNodesAt, B, hst2_0, dbacReset_phase]
  have hentry0 : dbacNonAtomicEntryRound 1 2 B byz dbacNonAtomicGraph P x 0 2 = 2 := by
    classical
    have hex : ∃ t, 2 ≤ (dbacNonAtomicSt 1 2 B byz dbacNonAtomicGraph P x t 0).phase :=
      ⟨2, by rw [hst2_0, dbacReset_phase]⟩
    simp only [dbacNonAtomicEntryRound, hex, ↓reduceDIte]
    apply le_antisymm (Nat.find_min' hex (by rw [hst2_0, dbacReset_phase]))
    by_contra hlt
    have hspec := Nat.find_spec hex
    have hcases : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0, hst0, dbacReset_phase] at hspec; omega
    · rw [h1, hst1_0] at hspec; simp at hspec
  have hmem_34 : (3 / 4 : ℝ) ∈ dbacNonAtomicMultisetAt 1 2 B byz dbacNonAtomicGraph P x 2 2 := by
    refine Multiset.mem_map.mpr ⟨0, Finset.mem_def.mp h0_mem, ?_⟩
    simp only [dbacNonAtomicPhaseVal, hentry0, hst2_0, dbacReset_val]
  intro hsub
  have h34_in : (3 / 4 : ℝ) ∈ mInterval (Multiset.ofList ([1, 1, 1] : List ℝ)) := by
    rw [← hV11]
    exact hsub (mem_mInterval_of_mem hmem_34)
  have hne : Multiset.ofList ([1, 1, 1] : List ℝ) ≠ 0 := by simp
  rw [mInterval_eq_Icc hne] at h34_in
  have hmin : mMin (Multiset.ofList ([1, 1, 1] : List ℝ)) = 1 := by
    have hmem := mMin_mem hne
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> exact h
  rw [hmin] at h34_in
  linarith [h34_in.1]

end Papers.arxiv_2405_03017

