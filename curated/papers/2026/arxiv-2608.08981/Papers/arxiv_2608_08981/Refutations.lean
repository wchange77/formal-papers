module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhuti Das, "Universal Rendezvous of
   Anonymous Agents with Footprints", arXiv:2608.08981, https://arxiv.org/abs/2608.08981.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08981.PrismGraphs

import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Refutations of Lemma 2.2, Theorem 2.1, and Corollary 2.1

Formalizes unconditional refutations of the three key symmetric / universality claims of
`arXiv:2608.08981` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lemma 2.2 (`\label{th:sym}`, `main.tex:290-292`) — `lemma_sym_refuted`**:
   On the connected, feasible, symmetric 6-vertex triangular prism `prism1Instance 0 1`, for EVERY
   path encoding `enc : PortPath → List Bool`, `algorithmFootprint enc` marks all 6 vertices
   symmetrically by the first active step of copy `p = 1` at level `k = 1` while maintaining
   identical histories and distinct positions, and therefore never achieves rendezvous.
2. **Theorem 2.1 (`\label{univ}`, `main.tex:299-302`) — `theorem_univ_refuted`**:
   For every universe `u` and every path encoding `enc : PortPath → List Bool`,
   `¬ IsUniversal.{u} (algorithmFootprint enc)`.
3. **Corollary 2.1 (`main.tex:310-312`) — `corollary_no_universal_algorithm`**:
   For every universe `u`, NO deterministic anonymous rendezvous algorithm is universal for
   connected instances in the model with footprints (`¬ ∃ alg : Algorithm, IsUniversal.{u} alg`),
   proved via the pair of feasible symmetric 6-vertex prism families `prism1Instance a b` and
   `prism2Instance a b`.

## Main results

- `lemma_sym_refuted`: disproof of Lemma 2.2 for every `enc : PortPath → List Bool`.
- `theorem_univ_refuted`: disproof of Theorem 2.1 in every universe `u`.
- `corollary_no_universal_algorithm`: disproof of Corollary 2.1 in every universe `u`.
- `nonvacuity_feasible_symmetric`: joint standing-hypothesis witness on `prism1Instance 0 1`.
-/

public section

namespace Papers.arxiv_2608_08981

/-! ### Refutation of Lemma 2.2 and Theorem 2.1 -/

/-- `startRound` is monotone on positive indices (`1 ≤ i ≤ j → startRound i ≤ startRound j`). -/
private theorem startRound_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    startRound i ≤ startRound j := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
      rw [startRound_succ (le_trans hi hm)]
      exact le_trans ih (Nat.le_add_right _ _)

/-- Every round `t ≤ startRound (1 + L)` (`L ≥ 1`) falls inside some bit `m < L` at an offset
`d ≤ periodLen (1 + m)`. -/
private theorem exists_bit_offset_le' {L : ℕ} (hL : 1 ≤ L) {t : ℕ} (ht : t ≤ startRound (1 + L)) :
    ∃ m < L, ∃ d ≤ periodLen (1 + m), t = startRound (1 + m) + d := by
  induction L with
  | zero => omega
  | succ L ih =>
      rcases L with _ | L'
      · refine ⟨0, Nat.zero_lt_one, t, ?_, by simp [startRound_one]⟩
        have hsr : startRound (1 + 1) = startRound 1 + periodLen 1 := startRound_succ le_rfl
        rw [hsr, startRound_one, Nat.zero_add] at ht
        simpa using ht
      · by_cases hle : t ≤ startRound (1 + (L' + 1))
        · rcases ih (by omega) hle with ⟨m, hm, d, hd, rfl⟩
          exact ⟨m, Nat.lt_succ_of_lt hm, d, hd, rfl⟩
        · refine ⟨L' + 1, Nat.lt_succ_self _, t - startRound (1 + (L' + 1)), ?_, by omega⟩
          have hsr : startRound (1 + (L' + 1 + 1)) =
              startRound (1 + (L' + 1)) + periodLen (1 + (L' + 1)) := by
            rw [show 1 + (L' + 1 + 1) = (1 + (L' + 1)) + 1 by omega, startRound_succ (by omega)]
          omega

/-- **Refutation of Lemma 2.2** (`\label{th:sym}`, `main.tex:290-292`):
On the connected, feasible, symmetric 6-vertex triangular prism `prism1Instance 0 1`, for EVERY
path encoding `enc : PortPath → List Bool`, `algorithmFootprint enc` fails to achieve rendezvous.
-/
theorem lemma_sym_refuted (enc : PortPath → List Bool) :
    let inst := prism1Instance 0 1 (by decide)
    inst.Feasible ∧
    inst.graph.Symmetric inst.baseA inst.baseB ∧
    ¬ inst.AchievesRendezvous (algorithmFootprint enc) := by
  let inst := prism1Instance 0 1 (by decide)
  let G := prism1G 0 1 (by decide)
  have hf := prism1Instance_fields 0 1 (by decide)
  have hG : inst.graph = G.toPortGraph := hf.1
  have hbA : inst.baseA = 0 := hf.2.1
  have hbB : inst.baseB = 1 := hf.2.2
  have hsym : inst.graph.Symmetric inst.baseA inst.baseB := by
    rw [hG, hbA, hbB]
    exact G.symmetric_all 0 1
  refine ⟨prism1_feasible 0 1 (by decide), hsym, ?_⟩
  let alg := algorithmFootprint enc
  let markedAt : ℕ → Set (Fin 6) := fun r ↦ (inst.runState alg r).marked
  have h0lt : ∀ v, 0 < G.toPortGraph.deg v := fun v ↦ by rw [G.deg_eq]; decide
  have h1lt : ∀ v, 1 < G.toPortGraph.deg v := fun v ↦ by rw [G.deg_eq]; decide
  have h2lt : ∀ v, 2 < G.toPortGraph.deg v := fun v ↦ by rw [G.deg_eq]; decide
  have hnb0 : ∀ v (h : 0 < G.toPortGraph.deg v), G.toPortGraph.neighbor v ⟨0, h⟩ = invA v :=
    fun v h ↦ by rw [G.neighbor_eq]; exact (prism1G_nbr 0 1 (by decide) v).1
  have hnb1 : ∀ v (h : 1 < G.toPortGraph.deg v), G.toPortGraph.neighbor v ⟨1, h⟩ = invB1 v :=
    fun v h ↦ by rw [G.neighbor_eq]; exact (prism1G_nbr 0 1 (by decide) v).2.1
  have hnb2 : ∀ v (h : 2 < G.toPortGraph.deg v), G.toPortGraph.neighbor v ⟨2, h⟩ = invC1 v :=
    fun v h ↦ by
      rw [G.neighbor_eq]
      have hthird : thirdPort 0 1 = 2 := by decide
      simpa [hthird] using (prism1G_nbr 0 1 (by decide) v).2.2
  -- Exact length-1 paths from vertex `0`
  have hpaths1 : G.toPortGraph.pathsOfLength 0 1 = [[(0, 0)], [(1, 1)], [(2, 2)]] := by
    rw [PortGraph.pathsOfLength_succ]
    simp only [PortGraph.pathsOfLength_zero, List.map_cons, List.map_nil]
    have hfr : List.finRange (G.toPortGraph.deg 0) =
        [⟨0, h0lt 0⟩, ⟨1, h1lt 0⟩, ⟨2, h2lt 0⟩] := by
      have hd : G.toPortGraph.deg 0 = 3 := G.deg_eq 0
      apply List.ext_getElem (by simp [hd])
      intro i hi _
      have hi3 : i < 3 := by simpa [hd] using hi
      rcases i with _ | _ | _ | i
      · apply Fin.ext; simp
      · apply Fin.ext; simp
      · apply Fin.ext; simp
      · omega
    rw [hfr, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
    have he0 := G.enterPort_val 0 ⟨0, h0lt 0⟩
    have he1 := G.enterPort_val 0 ⟨1, h1lt 0⟩
    have he2 := G.enterPort_val 0 ⟨2, h2lt 0⟩
    simp [he0, he1, he2]
  have hlen3 : (G.toPortGraph.pathsOfLength 0 1).length = 3 := by rw [hpaths1]; rfl
  have hp0 : 0 < (G.toPortGraph.pathsOfLength 0 1).length := by omega
  have hp1 : 1 < (G.toPortGraph.pathsOfLength 0 1).length := by omega
  have hπ0 : (G.toPortGraph.pathsOfLength 0 1)[0]'hp0 = [(0, 0)] := by simp [hpaths1]
  have hπ1 : (G.toPortGraph.pathsOfLength 0 1)[1]'hp1 = [(1, 1)] := by simp [hpaths1]
  let c1 := T3 (enc [(0, 0)])
  have hc1Len : 7 ≤ c1.length := by simp [c1, T3_length]
  -- Run copy `p = 0` (`π₀ = [(0, 0)]`) from round `0` to `startRound (1 + c1.length)`
  have hstart0 :
      let outPaths := (G.toPortGraph.pathsOfLength 0 1).map (List.map Prod.fst)
      let st0 : FootprintState :=
        { level := 1, bitIdx := 1, prevW := [], outPaths := outPaths,
          stage := .explore 0 0 [] [] [] [], currOutP := [], recording := false,
          recorded := none, phase := .waitBase 0 }
      singleRun G.toPortGraph enc markedAt 0 (startRound 1) =
        (0, (startCurrentBit st0 ⟨G.toPortGraph.deg 0, none, true⟩).1,
          (startCurrentBit st0 ⟨G.toPortGraph.deg 0, none, true⟩).2) := by
    rw [startRound_one]
    exact singleRun_zero_eq_startCurrentBit G.toPortGraph enc markedAt 0 (by rw [G.deg_eq]; decide)
  rcases run_explore_copy G.toPortGraph enc markedAt 0 1 le_rfl [] 0 hp0 1 le_rfl []
      (fun h ↦ by omega) [] [] [] hstart0 with ⟨wm0, _, hSpec0, hEnd0⟩
  -- Run copy `p = 1` (`π₁ = [(1, 1)]`) from `startRound (1 + c1.length)`
  have hstart1 :
      let outPaths := (G.toPortGraph.pathsOfLength 0 1).map (List.map Prod.fst)
      let wEnd0 := G.toPortGraph.pathNodeAt 0 [(0, 0)] 1
      let extOut0 := (List.range (G.toPortGraph.deg wEnd0)).map fun r ↦ [0] ++ [r]
      let st1 : FootprintState :=
        { level := 1, bitIdx := 1 + c1.length, prevW := [], outPaths := outPaths,
          stage := .explore 1 0 c1 [[(0, 0)]] [wm0] extOut0, currOutP := [],
          recording := false, recorded := none, phase := .waitBase 0 }
      singleRun G.toPortGraph enc markedAt 0 (startRound (1 + c1.length)) =
        (0, (startCurrentBit st1 ⟨G.toPortGraph.deg 0, none, true⟩).1,
          (startCurrentBit st1 ⟨G.toPortGraph.deg 0, none, true⟩).2) := by
    have hlt01 : 0 + 1 < (G.toPortGraph.pathsOfLength 0 1).length := by omega
    have hE0' := hEnd0
    simp only [hlt01, ↓reduceIte, hπ0, List.nil_append] at hE0'
    rw [hE0']
    have htr := startCurrentBit_congr_transient
      { level := 1, bitIdx := 1 + c1.length, prevW := [],
        outPaths := (G.toPortGraph.pathsOfLength 0 1).map (List.map Prod.fst),
        stage := .explore 1 0 c1 [[(0, 0)]] [wm0]
          ((List.range (G.toPortGraph.deg (G.toPortGraph.pathNodeAt 0 [(0, 0)] 1))).map
            fun r ↦ [0] ++ [r]),
        currOutP := [], recording := false, recorded := none, phase := .waitBase 0 }
      [0] false none (.waitBase 0) ⟨G.toPortGraph.deg 0, none, true⟩
    exact Prod.ext rfl (Prod.ext (congrArg Prod.fst htr) (congrArg Prod.snd htr))
  rcases run_explore_copy G.toPortGraph enc markedAt 0 1 le_rfl [] 1 hp1 (1 + c1.length)
      (by omega) c1 (fun _ ↦ by simp [c1, hπ0]) [[(0, 0)]] [wm0] _ hstart1 with
    ⟨_, _, hSpec1, _⟩
  -- Key node evaluations along `[(0, 0)]` and `[(1, 1)]`
  have hvals := prism_inv_vals
  have hnode0 : G.toPortGraph.pathNodeAt 0 [(0, 0)] 1 = 2 := by
    apply G.toPortGraph.pathNodeAt_of_followPath
    simp only [List.take_succ_cons, List.take_zero]
    rw [PortGraph.followPath_cons]
    have he0 : (G.toPortGraph.enterPort 0 ⟨0, h0lt 0⟩).val = 0 := G.enterPort_val 0 ⟨0, h0lt 0⟩
    simp [h0lt 0, he0, hnb0 0 (h0lt 0), hvals.1]
  have hnode1 : G.toPortGraph.pathNodeAt 0 [(1, 1)] 1 = 4 := by
    apply G.toPortGraph.pathNodeAt_of_followPath
    simp only [List.take_succ_cons, List.take_zero]
    rw [PortGraph.followPath_cons]
    have he1 : (G.toPortGraph.enterPort 0 ⟨1, h1lt 0⟩).val = 1 := G.enterPort_val 0 ⟨1, h1lt 0⟩
    simp [h1lt 0, he1, hnb1 0 (h1lt 0), hvals.2.1]
  have hrunA : ∀ t, (inst.runState alg t).posA = (singleRun G.toPortGraph enc markedAt 0 t).1 := by
    intro t
    have h := (runState_eq_singleRun_A inst enc t).1
    rw [hG, hbA] at h
    exact h
  -- Agent A positions during copy `p = 0` (`t ≤ startRound (1 + c1.length)`): always in `{0, 2}`
  have hposA_02_copy0 : ∀ t ≤ startRound (1 + c1.length),
      (inst.runState alg t).posA = 0 ∨ (inst.runState alg t).posA = 2 := by
    intro t ht
    rcases exists_bit_offset_le' (by omega : 1 ≤ c1.length) ht with ⟨m, hm, d, hd, rfl⟩
    have hE := hSpec0 m (by rw [hπ0]; exact hm)
    simp only [hπ0] at hE
    rw [hrunA]
    cases hb : c1[m]'hm with
    | false => exact Or.inl (hE.passive_pos hb d hd)
    | true =>
        rcases hE.active_mid hb d hd with ⟨r, hr, hpos⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl
        · left; simpa using hpos
        · right; rwa [hnode0] at hpos
  -- During bit `0` of copy `p = 1`: `posA = 0` throughout `startRound (1 + c1.length) .. tMid`
  let tMid := startRound (1 + c1.length + 1)
  have htMidEq : tMid = startRound (1 + c1.length) + periodLen (1 + c1.length) :=
    startRound_succ (by omega)
  have hposA_bit0_p1 : ∀ d ≤ periodLen (1 + c1.length),
      (inst.runState alg (startRound (1 + c1.length) + d)).posA = 0 := by
    intro d hd
    have hE := hSpec1 0 (by simp [hπ0])
    simp only [hπ0, hπ1] at hE
    have hb0 : c1[0]'(by omega) = false := (T3_getElem_zero_one (enc [(0, 0)])).1
    rw [hrunA]
    exact hE.passive_pos hb0 d hd
  -- Combined: for every `t ≤ tMid`, `posA t ∈ {0, 2}`
  have hposA_02 : ∀ t ≤ tMid, (inst.runState alg t).posA = 0 ∨ (inst.runState alg t).posA = 2 := by
    intro t ht
    by_cases h1 : t ≤ startRound (1 + c1.length)
    · exact hposA_02_copy0 t h1
    · left
      have hd : t - startRound (1 + c1.length) ≤ periodLen (1 + c1.length) := by omega
      have hsum : startRound (1 + c1.length) + (t - startRound (1 + c1.length)) = t := by omega
      simpa [hsum] using hposA_bit0_p1 (t - startRound (1 + c1.length)) hd
  -- At round `tStar := tMid + 1`, `posA tStar = 4`
  let tStar := tMid + 1
  have hposA_tStar : (inst.runState alg tStar).posA = 4 := by
    have hE := hSpec1 1 (by simp [hπ0])
    simp only [hπ0, hπ1] at hE
    have hb1 : c1[1]'(by omega) = true := (T3_getElem_zero_one (enc [(0, 0)])).2
    have h3 : 1 ≤ 3 * (1 + c1.length + 1) ^ 2 - 1 := by
      have : 1 ≤ (1 + c1.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega
    have hw := hE.active_wait hb1 1 le_rfl le_rfl 1 le_rfl h3
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hw
    rw [hrunA]
    simpa [tStar, tMid, hnode1] using hw
  -- At round `tVisit2 := startRound 2 + 1`, `posA tVisit2 = 2`
  let tVisit2 := startRound 2 + 1
  have hposA_v2 : (inst.runState alg tVisit2).posA = 2 := by
    have hE := hSpec0 1 (by simp [hπ0])
    simp only [hπ0] at hE
    have hb1 : c1[1]'(by omega) = true := (T3_getElem_zero_one (enc [(0, 0)])).2
    have hw := hE.active_wait hb1 1 le_rfl le_rfl 1 le_rfl (by decide)
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hw
    rw [hrunA]
    simpa [tVisit2, hnode0] using hw
  -- Verify `alg` never outputs `.move 2` (`thirdPort 0 1 = 2`) before round `tStar`
  have hthird : thirdPort 0 1 = 2 := by decide
  have hnoC : ∀ r < tStar, alg.step (inst.runState alg r).histA ≠ .move (thirdPort 0 1).val := by
    intro r hr hmove
    rw [hthird] at hmove
    change alg.step (inst.runState alg r).histA = .move 2 at hmove
    have hstep := execMoveOne_move G.toPortGraph (inst.runState alg r).marked
      (inst.runState alg r).posA (h2lt _)
    have hnext : (inst.runState alg (r + 1)).posA = invC1 (inst.runState alg r).posA := by
      rw [Instance.runState_succ, execStep_posA, hG, hmove, hstep.1, hnb2]
    rcases hposA_02 r (by omega) with hr0 | hr2
    · rw [hr0, hvals.2.2.2.1] at hnext
      by_cases hlt : r + 1 ≤ tMid
      · rcases hposA_02 (r + 1) hlt with h0 | h2
        · rw [h0] at hnext; exact absurd hnext (by decide)
        · rw [h2] at hnext; exact absurd hnext (by decide)
      · have heq : r + 1 = tStar := by omega
        rw [heq, hposA_tStar] at hnext
        exact absurd hnext (by decide)
    · rw [hr2, hvals.2.2.2.2.1] at hnext
      by_cases hlt : r + 1 ≤ tMid
      · rcases hposA_02 (r + 1) hlt with h0 | h2
        · rw [h0] at hnext; exact absurd hnext (by decide)
        · rw [h2] at hnext; exact absurd hnext (by decide)
      · have heq : r + 1 = tStar := by omega
        rw [heq, hposA_tStar] at hnext
        exact absurd hnext (by decide)
  -- Apply `swap01_invariant_of_no_c` for all `t ≤ tStar`
  have hinvStar := swap01_invariant_of_no_c 0 1 (by decide) alg tStar hnoC
  -- All 6 vertices are marked at round `tStar`
  have hv2le : tVisit2 ≤ tStar := by
    have hmono : startRound 2 ≤ tMid := startRound_mono (by omega) (by omega)
    omega
  have hmarkStar : (inst.runState alg tStar).marked = Set.univ := by
    have hinv2 := swap01_invariant_of_no_c 0 1 (by decide) alg tVisit2
      (fun r hr ↦ hnoC r (lt_of_lt_of_le hr hv2le))
    have h0m : (0 : Fin 6) ∈ (inst.runState alg tStar).marked :=
      inst.marked_mono alg (Nat.zero_le tStar)
        (by rw [Instance.runState_zero, execInit_marked, hbA]; simp)
    have h1m : (1 : Fin 6) ∈ (inst.runState alg tStar).marked :=
      inst.marked_mono alg (Nat.zero_le tStar)
        (by rw [Instance.runState_zero, execInit_marked, hbB]; simp)
    have h2m : (2 : Fin 6) ∈ (inst.runState alg tStar).marked := by
      have h2 := (inst.runState_invariants alg tVisit2).1
      rw [hposA_v2] at h2
      exact inst.marked_mono alg hv2le h2
    have h3m : (3 : Fin 6) ∈ (inst.runState alg tStar).marked := by
      have h3 := (inst.runState_invariants alg tVisit2).2.1
      rw [hinv2.2.1, hposA_v2] at h3
      exact inst.marked_mono alg hv2le h3
    have h4m : (4 : Fin 6) ∈ (inst.runState alg tStar).marked := by
      have h4 := (inst.runState_invariants alg tStar).1
      rwa [hposA_tStar] at h4
    have h5m : (5 : Fin 6) ∈ (inst.runState alg tStar).marked := by
      have h5 := (inst.runState_invariants alg tStar).2.1
      rw [hinvStar.2.1, hposA_tStar] at h5
      exact h5
    ext x
    simp only [Set.mem_univ, iff_true]
    fin_cases x <;> assumption
  -- Conclude `¬ inst.AchievesRendezvous alg`
  rw [Instance.achievesRendezvous_iff]
  rintro ⟨t, ht⟩
  by_cases hle : t ≤ tStar
  · have hinvT := swap01_invariant_of_no_c 0 1 (by decide) alg t
      (fun r hr ↦ hnoC r (lt_of_lt_of_le hr hle))
    rw [hinvT.2.1] at ht
    exact swap01_props.2.1 _ ht.symm
  · have htrap := G.all_marked_never_meet inst hf.1 alg tStar hinvStar.1
      (by rw [hinvStar.2.1]; exact (swap01_props.2.1 _).symm) hmarkStar (t - tStar)
    have hsum : tStar + (t - tStar) = t := by omega
    rw [hsum] at htrap
    exact htrap.2.1 ht

/-- **Refutation of Theorem 2.1** (`\label{univ}`, `main.tex:299-302`):
For every universe `u` and every path encoding `enc : PortPath → List Bool`,
`algorithmFootprint enc` is NOT a universal rendezvous algorithm. -/
theorem theorem_univ_refuted.{u} (enc : PortPath → List Bool) :
    ¬ IsUniversal.{u} (algorithmFootprint enc) := by
  intro hU
  have href := lemma_sym_refuted enc
  let inst := prism1Instance 0 1 (by decide)
  have hfeasU : inst.ulift.{u}.Feasible := (feasible_ulift.{u} inst).2 href.1
  have hmeetU : inst.ulift.{u}.AchievesRendezvous (algorithmFootprint enc) :=
    (isUniversal_iff (algorithmFootprint enc)).1 hU (ULift.{u} (Fin 6)) inst.ulift.{u} hfeasU
  exact href.2.2 ((achievesRendezvous_ulift.{u} inst (algorithmFootprint enc)).1 hmeetU)

/-! ### Refutation of Corollary 2.1 (`main.tex:310-312`): No Universal Algorithm Exists -/

/-- Canonical degree-3 stay history: `[⟨3, none, false⟩, ⟨3, none, true⟩, …, ⟨3, none, true⟩]`. -/
private def stayHist3 : ℕ → List Obs
  | 0 => [⟨3, none, false⟩]
  | t + 1 => stayHist3 t ++ [⟨3, none, true⟩]

/-- Last element of `stayHist3 t` always has degree `3`. -/
private theorem stayHist3_last_deg (t : ℕ) :
    ∃ o, (stayHist3 t).getLast? = some o ∧ o.degree = 3 := by
  cases t with
  | zero => exact ⟨⟨3, none, false⟩, rfl, rfl⟩
  | succ t => exact ⟨⟨3, none, true⟩, List.getLast?_concat, rfl⟩

/-- Any two `InvPortGraph6` instances with `baseA = 0`, `baseB = 1` that agree on port `a`
produce identical state projections through any round `t` before which `alg` only outputs `.stay`
or `.move a.val`. -/
private theorem runState_eq_of_shared_port_a (G₁ G₂ : InvPortGraph6)
    (inst₁ inst₂ : Instance (Fin 6))
    (hG₁ : inst₁.graph = G₁.toPortGraph) (hG₂ : inst₂.graph = G₂.toPortGraph)
    (hA₁ : inst₁.baseA = 0) (hB₁ : inst₁.baseB = 1)
    (hA₂ : inst₂.baseA = 0) (hB₂ : inst₂.baseB = 1)
    (a : Fin 3) (hshare : ∀ v, G₁.nbr a v = G₂.nbr a v)
    (alg : Algorithm) (t : ℕ)
    (honlyA : ∀ r < t,
      (alg.step (inst₁.runState alg r).histA = .stay ∨
        alg.step (inst₁.runState alg r).histA = .move a.val) ∧
      (alg.step (inst₁.runState alg r).histB = .stay ∨
        alg.step (inst₁.runState alg r).histB = .move a.val)) :
    (inst₂.runState alg t).posA = (inst₁.runState alg t).posA ∧
    (inst₂.runState alg t).posB = (inst₁.runState alg t).posB ∧
    (inst₂.runState alg t).histA = (inst₁.runState alg t).histA ∧
    (inst₂.runState alg t).histB = (inst₁.runState alg t).histB ∧
    (inst₂.runState alg t).marked = (inst₁.runState alg t).marked := by
  induction t with
  | zero =>
      simp [Instance.runState_zero, execInit_posA, execInit_posB, execInit_histA,
        execInit_histB, execInit_marked, hA₁, hB₁, hA₂, hB₂, hG₁, hG₂, G₁.deg_eq, G₂.deg_eq]
  | succ t ih =>
      rcases ih (fun r hr ↦ honlyA r (Nat.lt_succ_of_lt hr)) with ⟨hpA, hpB, hhA, hhB, hM⟩
      rcases honlyA t (Nat.lt_succ_self t) with ⟨hA, hB⟩
      have hmoveEq : ∀ (M : Set (Fin 6)) (pos : Fin 6) (act : Action),
          (act = .stay ∨ act = .move a.val) →
          execMoveOne G₂.toPortGraph M pos act = execMoveOne G₁.toPortGraph M pos act := by
        intro M pos act hact
        rcases hact with rfl | rfl
        · have m1 := execMoveOne_stay_obs G₁.toPortGraph M pos
          have m2 := execMoveOne_stay_obs G₂.toPortGraph M pos
          refine Prod.ext (by simp)
            (Obs.ext (by rw [m2.1, m1.1, G₁.deg_eq, G₂.deg_eq]) (m2.2.1.trans m1.2.1.symm)
              (Bool.eq_iff_iff.2 (m2.2.2.trans m1.2.2.symm)))
        · have ha1 : a.val < G₁.toPortGraph.deg pos := by rw [G₁.deg_eq]; exact a.isLt
          have ha2 : a.val < G₂.toPortGraph.deg pos := by rw [G₂.deg_eq]; exact a.isLt
          have m1 := execMoveOne_move G₁.toPortGraph M pos ha1
          have m2 := execMoveOne_move G₂.toPortGraph M pos ha2
          have hnb : G₂.toPortGraph.neighbor pos ⟨a.val, ha2⟩ =
              G₁.toPortGraph.neighbor pos ⟨a.val, ha1⟩ := by
            rw [G₂.neighbor_eq, G₁.neighbor_eq]; exact (hshare pos).symm
          refine Prod.ext (by rw [m2.1, m1.1, hnb])
            (Obs.ext (by rw [m2.2.1, m1.2.1, G₁.deg_eq, G₂.deg_eq])
              (by rw [m2.2.2.1, m1.2.2.1, G₂.enterPort_val, G₁.enterPort_val])
              (Bool.eq_iff_iff.2 (by rw [m2.2.2.2, m1.2.2.2, hnb])))
      simp only [Instance.runState_succ, execStep_posA, execStep_posB, execStep_histA,
        execStep_histB, execStep_marked, hG₁, hG₂, hpA, hpB, hhA, hhB, hM]
      rw [hmoveEq _ _ _ hA, hmoveEq _ _ _ hB]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- While `alg` only outputs `.stay` or `.move a.val` on `prism1Instance a b hab`, positions remain
inside `{0, 2} × {1, 3}` and `marked ⊆ {0, 1, 2, 3}`. -/
private theorem stay_or_a_invariants (a b : Fin 3) (hab : a ≠ b) (alg : Algorithm) (t : ℕ)
    (honlyA : ∀ r < t,
      alg.step ((prism1Instance a b hab).runState alg r).histA = .stay ∨
      alg.step ((prism1Instance a b hab).runState alg r).histA = .move a.val) :
    let inst := prism1Instance a b hab
    ((inst.runState alg t).posA = 0 ∨ (inst.runState alg t).posA = 2) ∧
    (inst.runState alg t).histA = (inst.runState alg t).histB ∧
    (inst.runState alg t).posB = swap01 (inst.runState alg t).posA ∧
    (inst.runState alg t).marked ⊆ ({0, 1, 2, 3} : Set (Fin 6)) := by
  let inst := prism1Instance a b hab
  let G := prism1G a b hab
  have hf := prism1Instance_fields a b hab
  have hG : inst.graph = G.toPortGraph := hf.1
  have hbA : inst.baseA = 0 := hf.2.1
  have hbB : inst.baseB = 1 := hf.2.2
  have hts := thirdPort_spec hab
  have hnoC : ∀ r < t, alg.step (inst.runState alg r).histA ≠ .move (thirdPort a b).val := by
    intro r hr hmc
    rcases honlyA r hr with hs | ha
    · rw [hs] at hmc; cases hmc
    · rw [ha] at hmc; injection hmc with hval
      exact hts.1 (Fin.ext hval.symm)
  have hposA_02 : ∀ s ≤ t, (inst.runState alg s).posA = 0 ∨ (inst.runState alg s).posA = 2 := by
    intro s hs
    induction s with
    | zero =>
        left
        rw [Instance.runState_zero, execInit_posA, hbA]
    | succ s ih =>
        have hprev := ih (Nat.le_of_succ_le hs)
        rw [Instance.runState_succ, execStep_posA, hG]
        rcases honlyA s (by omega) with hst | ha
        · rw [hst, execMoveOne_stay]; exact hprev
        · rw [ha]
          have haDeg : a.val < G.toPortGraph.deg (inst.runState alg s).posA := by
            rw [G.deg_eq]; exact a.isLt
          have hm := execMoveOne_move G.toPortGraph (inst.runState alg s).marked
            (inst.runState alg s).posA haDeg
          rw [hm.1, G.neighbor_eq, (prism1G_nbr a b hab _).1]
          rcases hprev with h0 | h2
          · right; rw [h0]; rfl
          · left; rw [h2]; rfl
  have hsw := swap01_invariant_of_no_c a b hab alg t hnoC
  refine ⟨hposA_02 t le_rfl, hsw.1, hsw.2.1, ?_⟩
  have hsub : ∀ s ≤ t, (inst.runState alg s).marked ⊆ ({0, 1, 2, 3} : Set (Fin 6)) := by
    intro s hs
    induction s with
    | zero =>
        rw [Instance.runState_zero, execInit_marked, hbA, hbB]
        intro x hx; rcases hx with rfl | rfl <;> simp
    | succ s ih =>
        have hsubPrev := ih (Nat.le_of_succ_le hs)
        have hswS := swap01_invariant_of_no_c a b hab alg (s + 1)
          (fun r hr ↦ hnoC r (lt_of_lt_of_le hr hs))
        have hposS := hposA_02 (s + 1) hs
        intro x hx
        rw [Instance.runState_succ, execStep_marked] at hx
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | rfl | rfl
        · exact hsubPrev hx
        · rw [← execStep_posA, ← Instance.runState_succ]
          rcases hposS with h0 | h2
          · rw [h0]; simp
          · rw [h2]; simp
        · have hswSp : (inst.runState alg (s + 1)).posB =
              swap01 (inst.runState alg (s + 1)).posA := hswS.2.1
          rw [← execStep_posB, ← Instance.runState_succ, hswSp]
          rcases hposS with h0 | h2
          · rw [h0, prism_inv_vals.2.2.2.2.2.2.2.1]; simp
          · rw [h2, prism_inv_vals.2.2.2.2.2.2.2.2]; simp
  exact hsub t le_rfl

/-- **Refutation of Corollary 2.1** (`main.tex:310-312`):
For every universe `u`, NO deterministic anonymous rendezvous algorithm is universal for the class
of all connected instances (finite or countably infinite) in the model with footprints. -/
theorem corollary_no_universal_algorithm.{u} :
    ¬ ∃ alg : Algorithm, IsUniversal.{u} alg := by
  classical
  rintro ⟨alg, hU⟩
  have hmeet1 : ∀ (a b : Fin 3) (hab : a ≠ b), (prism1Instance a b hab).AchievesRendezvous alg := by
    intro a b hab
    have hfeasU := (feasible_ulift.{u} (prism1Instance a b hab)).2 (prism1_feasible a b hab)
    exact (achievesRendezvous_ulift.{u} (prism1Instance a b hab) alg).1
      ((isUniversal_iff alg).1 hU (ULift.{u} (Fin 6)) (prism1Instance a b hab).ulift.{u} hfeasU)
  have hmeet2 : ∀ (a b : Fin 3) (hab : a ≠ b), (prism2Instance a b hab).AchievesRendezvous alg := by
    intro a b hab
    have hfeasU := (feasible_ulift.{u} (prism2Instance a b hab)).2 (prism2_feasible a b hab)
    exact (achievesRendezvous_ulift.{u} (prism2Instance a b hab) alg).1
      ((isUniversal_iff alg).1 hU (ULift.{u} (Fin 6)) (prism2Instance a b hab).ulift.{u} hfeasU)
  -- Helper: while `alg` only outputs `.stay` on `stayHist3`, any `prism1Instance` stays at `(0, 1)`
  have hstayRun : ∀ (a b : Fin 3) (hab : a ≠ b) (t : ℕ),
      (∀ r < t, alg.step (stayHist3 r) = .stay) →
      let inst := prism1Instance a b hab
      (inst.runState alg t).posA = 0 ∧ (inst.runState alg t).posB = 1 ∧
      (inst.runState alg t).histA = stayHist3 t ∧ (inst.runState alg t).histB = stayHist3 t ∧
      (inst.runState alg t).marked = ({0, 1} : Set (Fin 6)) := by
    intro a b hab t hst
    have hf := prism1Instance_fields a b hab
    induction t with
    | zero =>
        simp [Instance.runState_zero, execInit_posA, execInit_posB, execInit_histA,
          execInit_histB, execInit_marked, hf.1, hf.2.1, hf.2.2, (prism1G a b hab).deg_eq,
          stayHist3]
    | succ t ih =>
        rcases ih (fun r hr ↦ hst r (Nat.lt_succ_of_lt hr)) with ⟨hpA, hpB, hhA, hhB, hm⟩
        have hs := hst t (Nat.lt_succ_self t)
        have mA := execMoveOne_stay_obs (prism1G a b hab).toPortGraph ({0, 1} : Set (Fin 6)) 0
        have mB := execMoveOne_stay_obs (prism1G a b hab).toPortGraph ({0, 1} : Set (Fin 6)) 1
        have hoA : (execMoveOne (prism1G a b hab).toPortGraph ({0, 1} : Set (Fin 6)) 0 .stay).2 =
            ⟨3, none, true⟩ :=
          Obs.ext (by rw [mA.1, (prism1G a b hab).deg_eq]) mA.2.1 (mA.2.2.2 (by simp))
        have hoB : (execMoveOne (prism1G a b hab).toPortGraph ({0, 1} : Set (Fin 6)) 1 .stay).2 =
            ⟨3, none, true⟩ :=
          Obs.ext (by rw [mB.1, (prism1G a b hab).deg_eq]) mB.2.1 (mB.2.2.2 (by simp))
        simp only [Instance.runState_succ, execStep_posA, execStep_posB, execStep_histA,
          execStep_histB, execStep_marked, hf.1, hhA, hhB, hs, hpA, hpB, hm, execMoveOne_stay]
        refine ⟨trivial, trivial, ?_, ?_, ?_⟩
        · rw [hoA]; rfl
        · rw [hoB]; rfl
        · ext x; fin_cases x <;> simp
  -- Step 1: `alg` must eventually output `.move aVal` on `stayHist3`
  have h1 : ∃ t, alg.step (stayHist3 t) ≠ .stay := by
    by_contra hall
    push Not at hall
    rcases (Instance.achievesRendezvous_iff _ _).1 (hmeet1 0 1 (by decide)) with ⟨t, ht⟩
    have hs := hstayRun 0 1 (by decide) t (fun r _ ↦ hall r)
    rw [hs.1, hs.2.1] at ht
    exact absurd ht (by decide)
  let t₁ := Nat.find h1
  have ht₁_ne : alg.step (stayHist3 t₁) ≠ .stay := Nat.find_spec h1
  have ht₁_min : ∀ r < t₁, alg.step (stayHist3 r) = .stay := fun r hr ↦ by
    by_contra hne; exact Nat.find_min h1 hr hne
  obtain ⟨aVal, haAct⟩ : ∃ aVal, alg.step (stayHist3 t₁) = .move aVal := by
    cases h : alg.step (stayHist3 t₁) with
    | stay => exact absurd h ht₁_ne
    | move p => exact ⟨p, rfl⟩
  have haLt : aVal < 3 := by
    rcases stayHist3_last_deg t₁ with ⟨o, hlast, hdeg⟩
    rw [← hdeg]
    exact alg.step_valid (stayHist3 t₁) o hlast aVal haAct
  let a : Fin 3 := ⟨aVal, haLt⟩
  let b₀ : Fin 3 := if a = 0 then 1 else 0
  have hb₀ : a ≠ b₀ := by
    dsimp only [b₀]
    split_ifs with h
    · rw [h]; decide
    · exact h
  let instA := prism1Instance a b₀ hb₀
  have hfA := prism1Instance_fields a b₀ hb₀
  have hGA : instA.graph = (prism1G a b₀ hb₀).toPortGraph := hfA.1
  have hbAA : instA.baseA = 0 := hfA.2.1
  have hbBA : instA.baseB = 1 := hfA.2.2
  -- Step 2: on `instA`, `alg` must eventually output a move along a port `≠ a.val`
  have h2 : ∃ t, alg.step (instA.runState alg t).histA ≠ .stay ∧
      alg.step (instA.runState alg t).histA ≠ .move a.val := by
    by_contra hall
    push Not at hall
    have honly : ∀ r, alg.step (instA.runState alg r).histA = .stay ∨
        alg.step (instA.runState alg r).histA = .move a.val := fun r ↦ by
      by_cases hs : alg.step (instA.runState alg r).histA = .stay
      · exact Or.inl hs
      · exact Or.inr (hall r hs)
    rcases (Instance.achievesRendezvous_iff _ _).1 (hmeet1 a b₀ hb₀) with ⟨t, ht⟩
    have hinv := stay_or_a_invariants a b₀ hb₀ alg t (fun r _ ↦ honly r)
    rw [hinv.2.2.1] at ht
    exact swap01_props.2.1 _ ht.symm
  let t₂ := Nat.find h2
  have ht₂_spec := Nat.find_spec h2
  have ht₂_onlyA : ∀ r < t₂,
      alg.step (instA.runState alg r).histA = .stay ∨
      alg.step (instA.runState alg r).histA = .move a.val := by
    intro r hr
    by_cases hs : alg.step (instA.runState alg r).histA = .stay
    · exact Or.inl hs
    · exact Or.inr (by_contra fun hne ↦ Nat.find_min h2 hr ⟨hs, hne⟩)
  obtain ⟨bVal, hbAct⟩ : ∃ bVal, alg.step (instA.runState alg t₂).histA = .move bVal := by
    cases h : alg.step (instA.runState alg t₂).histA with
    | stay => exact absurd h ht₂_spec.1
    | move p => exact ⟨p, rfl⟩
  have hbLt : bVal < 3 := by
    have h := instA.step_valid_A alg t₂ hbAct
    rwa [hGA, (prism1G a b₀ hb₀).deg_eq] at h
  let b : Fin 3 := ⟨bVal, hbLt⟩
  have hab : a ≠ b := fun heq ↦ ht₂_spec.2 (by rw [hbAct, heq])
  -- Show `t₁ < t₂` so that `{0, 1, 2, 3} = (instA.runState alg t₂).marked`
  have ht₁_lt_t₂ : t₁ < t₂ := by
    by_contra hge
    have hle : t₂ ≤ t₁ := by omega
    have hst := hstayRun a b₀ hb₀ t₂ (fun r hr ↦ ht₁_min r (lt_of_lt_of_le hr hle))
    rw [hst.2.2.1] at ht₂_spec
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact ht₂_spec.1 (ht₁_min t₂ hlt)
    · rw [heq] at ht₂_spec
      exact ht₂_spec.2 haAct
  have hinvA2 := stay_or_a_invariants a b₀ hb₀ alg t₂ ht₂_onlyA
  have hmarkA2 : (instA.runState alg t₂).marked = ({0, 1, 2, 3} : Set (Fin 6)) := by
    apply Set.Subset.antisymm hinvA2.2.2.2
    have hst1 := hstayRun a b₀ hb₀ t₁ ht₁_min
    have haDeg : ∀ v, a.val < (prism1G a b₀ hb₀).toPortGraph.deg v := fun v ↦ by
      rw [(prism1G a b₀ hb₀).deg_eq]; exact a.isLt
    have hpos1A : (instA.runState alg (t₁ + 1)).posA = 2 := by
      rw [Instance.runState_succ, execStep_posA, hGA, hst1.2.2.1, haAct, hst1.1, hst1.2.2.2.2]
      have hm := execMoveOne_move (prism1G a b₀ hb₀).toPortGraph ({0, 1} : Set (Fin 6)) 0 (haDeg 0)
      rw [hm.1, (prism1G a b₀ hb₀).neighbor_eq, (prism1G_nbr a b₀ hb₀ 0).1]
      rfl
    have hpos1B : (instA.runState alg (t₁ + 1)).posB = 3 := by
      rw [Instance.runState_succ, execStep_posB, hGA, hst1.2.2.2.1, haAct, hst1.2.1, hst1.2.2.2.2]
      have hm := execMoveOne_move (prism1G a b₀ hb₀).toPortGraph ({0, 1} : Set (Fin 6)) 1 (haDeg 1)
      rw [hm.1, (prism1G a b₀ hb₀).neighbor_eq, (prism1G_nbr a b₀ hb₀ 1).1]
      rfl
    have h0m : (0 : Fin 6) ∈ (instA.runState alg t₂).marked :=
      instA.marked_mono alg (Nat.zero_le t₂)
        (by rw [Instance.runState_zero, execInit_marked, hbAA]; simp)
    have h1m : (1 : Fin 6) ∈ (instA.runState alg t₂).marked :=
      instA.marked_mono alg (Nat.zero_le t₂)
        (by rw [Instance.runState_zero, execInit_marked, hbBA]; simp)
    have h2m : (2 : Fin 6) ∈ (instA.runState alg t₂).marked := by
      have h := (instA.runState_invariants alg (t₁ + 1)).1
      rw [hpos1A] at h
      exact instA.marked_mono alg (by omega) h
    have h3m : (3 : Fin 6) ∈ (instA.runState alg t₂).marked := by
      have h := (instA.runState_invariants alg (t₁ + 1)).2.1
      rw [hpos1B] at h
      exact instA.marked_mono alg (by omega) h
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have honlyAB : ∀ r < t₂,
      (alg.step (instA.runState alg r).histA = .stay ∨
        alg.step (instA.runState alg r).histA = .move a.val) ∧
      (alg.step (instA.runState alg r).histB = .stay ∨
        alg.step (instA.runState alg r).histB = .move a.val) := by
    intro r hr
    have hhh := (stay_or_a_invariants a b₀ hb₀ alg r
      (fun s hs ↦ ht₂_onlyA s (lt_trans hs hr))).2.1
    rw [← hhh]
    exact ⟨ht₂_onlyA r hr, ht₂_onlyA r hr⟩
  -- Step 3: branch on `posA t₂ ∈ {0, 2}` and trap `alg` on `prism1Instance` or `prism2Instance`
  rcases hinvA2.1 with hpos0 | hpos2
  · -- `posA t₂ = 0`, `posB t₂ = 1`: pick `prism1Instance a b hab` (`(0, 1) → (4, 5)` via port `b`)
    let inst1 := prism1Instance a b hab
    let G1 := prism1G a b hab
    have hf1 := prism1Instance_fields a b hab
    have hG1 : inst1.graph = G1.toPortGraph := hf1.1
    have hsync : ∀ r ≤ t₂,
        (inst1.runState alg r).posA = (instA.runState alg r).posA ∧
        (inst1.runState alg r).posB = (instA.runState alg r).posB ∧
        (inst1.runState alg r).histA = (instA.runState alg r).histA ∧
        (inst1.runState alg r).histB = (instA.runState alg r).histB ∧
        (inst1.runState alg r).marked = (instA.runState alg r).marked := fun r hr ↦
      runState_eq_of_shared_port_a (prism1G a b₀ hb₀) G1 instA inst1 hGA hG1 hbAA hbBA
        hf1.2.1 hf1.2.2 a
        (fun v ↦ by rw [(prism1G_nbr a b₀ hb₀ v).1, (prism1G_nbr a b hab v).1])
        alg r (fun s hs ↦ honlyAB s (lt_of_lt_of_le hs hr))
    rcases hsync t₂ le_rfl with ⟨hpA2, hpB2, hhA2, hhB2, hM2⟩
    have hposB2 : (instA.runState alg t₂).posB = 1 := by rw [hinvA2.2.2.1, hpos0]; rfl
    have hactA2 : alg.step (inst1.runState alg t₂).histA = .move b.val := by rw [hhA2, hbAct]
    have hactB2 : alg.step (inst1.runState alg t₂).histB = .move b.val := by
      rw [hhB2, ← hinvA2.2.1, hbAct]
    have hbDeg : ∀ v, b.val < G1.toPortGraph.deg v := fun v ↦ by rw [G1.deg_eq]; exact b.isLt
    have hmA := execMoveOne_move G1.toPortGraph ({0, 1, 2, 3} : Set (Fin 6)) 0 (hbDeg 0)
    have hmB := execMoveOne_move G1.toPortGraph ({0, 1, 2, 3} : Set (Fin 6)) 1 (hbDeg 1)
    have hnbB : ∀ v (h : b.val < G1.toPortGraph.deg v),
        G1.toPortGraph.neighbor v ⟨b.val, h⟩ = invB1 v := fun v h ↦ by
      rw [G1.neighbor_eq]; exact (prism1G_nbr a b hab v).2.1
    have hposA' : (inst1.runState alg (t₂ + 1)).posA = 4 := by
      rw [Instance.runState_succ, execStep_posA, hG1, hactA2, hpA2, hpos0, hM2, hmarkA2, hmA.1,
        hnbB]
      rfl
    have hposB' : (inst1.runState alg (t₂ + 1)).posB = 5 := by
      rw [Instance.runState_succ, execStep_posB, hG1, hactB2, hpB2, hposB2, hM2, hmarkA2, hmB.1,
        hnbB]
      rfl
    have hhist' : (inst1.runState alg (t₂ + 1)).histA = (inst1.runState alg (t₂ + 1)).histB := by
      rw [Instance.runState_succ, execStep_histA, execStep_histB, hG1, hactA2, hactB2, hhA2, hhB2,
        hinvA2.2.1, hpA2, hpB2, hpos0, hposB2, hM2, hmarkA2]
      congr 1
      apply congrArg (fun x ↦ [x])
      apply Obs.ext
      · rw [hmA.2.1, hmB.2.1, G1.deg_eq, G1.deg_eq]
      · rw [hmA.2.2.1, hmB.2.2.1, G1.enterPort_val, G1.enterPort_val]
      · apply Bool.eq_iff_iff.2
        rw [hmA.2.2.2, hmB.2.2.2, hnbB, hnbB, prism_inv_vals.2.1, prism_inv_vals.2.2.1]
        simp
    have hmark' : (inst1.runState alg (t₂ + 1)).marked = Set.univ := by
      rw [Instance.runState_succ, execStep_marked, hG1, hactA2, hactB2, hpA2, hpB2, hpos0, hposB2,
        hM2, hmarkA2, hmA.1, hmB.1, hnbB, hnbB, prism_inv_vals.2.1, prism_inv_vals.2.2.1]
      ext x; fin_cases x <;> simp
    rcases (Instance.achievesRendezvous_iff _ _).1 (hmeet1 a b hab) with ⟨t, ht⟩
    by_cases hle : t ≤ t₂
    · have hs := hsync t hle
      rw [hs.1, hs.2.1] at ht
      have hinv := stay_or_a_invariants a b₀ hb₀ alg t
        (fun s hs ↦ ht₂_onlyA s (lt_of_lt_of_le hs hle))
      rw [hinv.2.2.1] at ht
      exact swap01_props.2.1 _ ht.symm
    · have htrap := G1.all_marked_never_meet inst1 hG1 alg (t₂ + 1) hhist'
        (by rw [hposA', hposB']; decide) hmark' (t - (t₂ + 1))
      have hsum : t₂ + 1 + (t - (t₂ + 1)) = t := by omega
      rw [hsum] at htrap
      exact htrap.2.1 ht
  · -- `posA t₂ = 2`, `posB t₂ = 3`: pick `prism2Instance a b hab` (`(2, 3) → (4, 5)` via port `b`)
    let inst2 := prism2Instance a b hab
    let G2 := prism2G a b hab
    have hf2 := prism2Instance_fields a b hab
    have hG2 : inst2.graph = G2.toPortGraph := hf2.1
    have hsync : ∀ r ≤ t₂,
        (inst2.runState alg r).posA = (instA.runState alg r).posA ∧
        (inst2.runState alg r).posB = (instA.runState alg r).posB ∧
        (inst2.runState alg r).histA = (instA.runState alg r).histA ∧
        (inst2.runState alg r).histB = (instA.runState alg r).histB ∧
        (inst2.runState alg r).marked = (instA.runState alg r).marked := fun r hr ↦
      runState_eq_of_shared_port_a (prism1G a b₀ hb₀) G2 instA inst2 hGA hG2 hbAA hbBA
        hf2.2.1 hf2.2.2 a
        (fun v ↦ by rw [(prism1G_nbr a b₀ hb₀ v).1, (prism2G_nbr a b hab v).1])
        alg r (fun s hs ↦ honlyAB s (lt_of_lt_of_le hs hr))
    rcases hsync t₂ le_rfl with ⟨hpA2, hpB2, hhA2, hhB2, hM2⟩
    have hposB2 : (instA.runState alg t₂).posB = 3 := by rw [hinvA2.2.2.1, hpos2]; rfl
    have hactA2 : alg.step (inst2.runState alg t₂).histA = .move b.val := by rw [hhA2, hbAct]
    have hactB2 : alg.step (inst2.runState alg t₂).histB = .move b.val := by
      rw [hhB2, ← hinvA2.2.1, hbAct]
    have hbDeg : ∀ v, b.val < G2.toPortGraph.deg v := fun v ↦ by rw [G2.deg_eq]; exact b.isLt
    have hmA := execMoveOne_move G2.toPortGraph ({0, 1, 2, 3} : Set (Fin 6)) 2 (hbDeg 2)
    have hmB := execMoveOne_move G2.toPortGraph ({0, 1, 2, 3} : Set (Fin 6)) 3 (hbDeg 3)
    have hnbB : ∀ v (h : b.val < G2.toPortGraph.deg v),
        G2.toPortGraph.neighbor v ⟨b.val, h⟩ = invB2 v := fun v h ↦ by
      rw [G2.neighbor_eq]; exact (prism2G_nbr a b hab v).2.1
    have hposA' : (inst2.runState alg (t₂ + 1)).posA = 4 := by
      rw [Instance.runState_succ, execStep_posA, hG2, hactA2, hpA2, hpos2, hM2, hmarkA2, hmA.1,
        hnbB]
      rfl
    have hposB' : (inst2.runState alg (t₂ + 1)).posB = 5 := by
      rw [Instance.runState_succ, execStep_posB, hG2, hactB2, hpB2, hposB2, hM2, hmarkA2, hmB.1,
        hnbB]
      rfl
    have hhist' : (inst2.runState alg (t₂ + 1)).histA = (inst2.runState alg (t₂ + 1)).histB := by
      rw [Instance.runState_succ, execStep_histA, execStep_histB, hG2, hactA2, hactB2, hhA2, hhB2,
        hinvA2.2.1, hpA2, hpB2, hpos2, hposB2, hM2, hmarkA2]
      congr 1
      apply congrArg (fun x ↦ [x])
      apply Obs.ext
      · rw [hmA.2.1, hmB.2.1, G2.deg_eq, G2.deg_eq]
      · rw [hmA.2.2.1, hmB.2.2.1, G2.enterPort_val, G2.enterPort_val]
      · apply Bool.eq_iff_iff.2
        rw [hmA.2.2.2, hmB.2.2.2, hnbB, hnbB, prism_inv_vals.2.2.2.2.2.1,
          prism_inv_vals.2.2.2.2.2.2.1]
        simp
    have hmark' : (inst2.runState alg (t₂ + 1)).marked = Set.univ := by
      rw [Instance.runState_succ, execStep_marked, hG2, hactA2, hactB2, hpA2, hpB2, hpos2, hposB2,
        hM2, hmarkA2, hmA.1, hmB.1, hnbB, hnbB, prism_inv_vals.2.2.2.2.2.1,
        prism_inv_vals.2.2.2.2.2.2.1]
      ext x; fin_cases x <;> simp
    rcases (Instance.achievesRendezvous_iff _ _).1 (hmeet2 a b hab) with ⟨t, ht⟩
    by_cases hle : t ≤ t₂
    · have hs := hsync t hle
      rw [hs.1, hs.2.1] at ht
      have hinv := stay_or_a_invariants a b₀ hb₀ alg t
        (fun s hs ↦ ht₂_onlyA s (lt_of_lt_of_le hs hle))
      rw [hinv.2.2.1] at ht
      exact swap01_props.2.1 _ ht.symm
    · have htrap := G2.all_marked_never_meet inst2 hG2 alg (t₂ + 1) hhist'
        (by rw [hposA', hposB']; decide) hmark' (t - (t₂ + 1))
      have hsum : t₂ + 1 + (t - (t₂ + 1)) = t := by omega
      rw [hsum] at htrap
      exact htrap.2.1 ht

/-- Joint non-vacuity witness showing the class of feasible connected symmetric instances is
nonempty and genuinely non-degenerate (witnessed by the 6-vertex prism `prism1Instance 0 1`). -/
theorem nonvacuity_feasible_symmetric :
    ∃ (inst : Instance (Fin 6)),
      inst.Feasible ∧ inst.graph.Symmetric inst.baseA inst.baseB := by
  have hf := prism1Instance_fields 0 1 (by decide)
  refine ⟨prism1Instance 0 1 (by decide), prism1_feasible 0 1 (by decide), ?_⟩
  rw [hf.1, hf.2.1, hf.2.2]
  exact (prism1G 0 1 (by decide)).symmetric_all 0 1

end Papers.arxiv_2608_08981
