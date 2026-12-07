module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12361.ExpHierarchyEnc
import CslibFrontier.Computability.Circuit.Encoding.Evaluation

/-!
# First-Order Body Correctness on `succinctDAG` (Section 6)

This module proves `satisfies_ehBody_succinctDAG_iff`: on the acyclic Kripke structure
`succinctDAG q r c.code false blocks` (encoding a De Morgan succinct 3-CNF decoder circuit `c` and
`k` pairwise disjoint witness-block specifications), the strictly prenex first-order body `ehBody k`
holds under nonempty `Δ 1, …, Δ (k + 1) ⊆ K.traces` if and only if:

1. `Δ (k + 1)` contains the exact wire evaluation of `c` on every clause index `idx < 2 ^ q`, and
2. the joint truth assignment across `Δ 1, …, Δ (k + 1)` satisfies the decoded 3-CNF.

## Main results

* `satisfies_ehBody_succinctDAG_iff`: exact circuit-evaluation and 3-CNF satisfaction equivalence.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL

/-- **Main FO body correctness theorem**: on `K = succinctDAG q r c.code false blocks` (for a
De Morgan circuit `c` decoding 3-CNF `cnf` with pairwise disjoint block specs `blocks.length = k`),
`ehBody k` holds under nonempty `Δ 1, …, Δ (k + 1) ⊆ K.traces` if and only if `Δ (k + 1)`
contains the exact circuit evaluation of `c` and the joint variable assignment satisfies `cnf`. -/
theorem satisfies_ehBody_succinctDAG_iff {q r k : ℕ} (hq : 1 ≤ q)
    (c : Circuit signature q (3 * (r + 1)))
    (cnf : CNF ℕ) (hlen : cnf.length = 2 ^ q)
    (h3 : ∀ C ∈ cnf, C.length = 3)
    (hvars : ∀ C ∈ cnf, ∀ l ∈ C, l.1 < 2 ^ r)
    (heval : ∀ idx (hidx : idx < 2 ^ q),
      ∀ j (hj : j < 3),
        let lit := (cnf[idx]'(hlen.symm ▸ hidx))[j]'(by rw [h3 _ (List.getElem_mem _)]; exact hj)
        (∀ m (hm : m < r),
          c.eval interpretation (fun i : Fin q ↦ idx.testBit i)
            ⟨j * (r + 1) + m, by nlinarith⟩ = lit.1.testBit m) ∧
        c.eval interpretation (fun i : Fin q ↦ idx.testBit i)
          ⟨j * (r + 1) + r, by nlinarith⟩ = lit.2)
    {blocks : List (List (Bool × Bool))} (hbl : blocks.length = k)
    (hdisj : ∀ b₁ (hb₁ : b₁ < k) b₂ (hb₂ : b₂ < k), b₁ ≠ b₂ → ∀ v < 2 ^ r,
      ¬(matchesSpec r (blocks[b₁]'(hbl.symm ▸ hb₁)) v = true ∧
        matchesSpec r (blocks[b₂]'(hbl.symm ▸ hb₂)) v = true))
    {Δ : ℕ → Set Trace}
    (hG : Δ globalSetVar = (succinctDAG q r c.code false blocks).traces)
    (hne : ∀ b < k + 1, (Δ (b + 1)).Nonempty ∧
      Δ (b + 1) ⊆ (succinctDAG q r c.code false blocks).traces)
    (ρ : ℕ → Trace) :
    Formula.satisfies (succinctDAG q r c.code false blocks).traces ρ Δ (ehBody k) ↔
      (∀ idx < 2 ^ q, ∀ w < q + c.code.1.length, ∀ val : Bool,
        sdEvalTrace q (wireWidth q c.code.1.length) idx w val
          (evalIsInit q c.code.1 idx w val) ∈ Δ (k + 1) ↔ val = sdValOf c idx w) ∧
      CNF.eval (fun v ↦ by
        classical exact decide (sdVarTrace r v true ∈ Δ (blockIndexOf r blocks v + 1))) cnf =
        true := by
  classical
  let K := succinctDAG q r c.code false blocks
  let W := wireWidth q c.code.1.length
  let evalT (idx w : ℕ) (val : Bool) : Trace :=
    sdEvalTrace q W idx w val (evalIsInit q c.code.1 idx w val)
  have hblkMem : ∀ b (hb : b < k), sdBlockTrace r b (blocks[b]'(hbl.symm ▸ hb)) ∈ K.traces :=
    fun b hb ↦ (mem_traces_succinctDAG_iff ..).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hbl.symm ▸ hb, rfl⟩)))))
  have hevalMem : ∀ idx < 2 ^ q, ∀ w < q + c.code.1.length, ∀ val : Bool,
      evalT idx w val ∈ K.traces := fun idx hidx w hw val ↦
    (mem_traces_succinctDAG_iff ..).mpr (Or.inr (Or.inl ⟨idx, hidx, w, hw, val, rfl⟩))
  have hvarMem : ∀ v < 2 ^ r, ∀ s : Bool, sdVarTrace r v s ∈ K.traces := fun v hv s ↦
    (mem_traces_succinctDAG_iff ..).mpr (Or.inl ⟨v, hv, s, rfl⟩)
  have houtMem : ∀ j < 3, ∀ m ≤ r,
      sdOutMapTrace r W j m (c.code.2.getD (j * (r + 1) + m) 0) ∈ K.traces := fun j hj m hm ↦
    (mem_traces_succinctDAG_iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, m, hm, rfl⟩))))
  have hK_ne : K.traces.Nonempty := ⟨sdVarTrace r 0 false, hvarMem 0 (Nat.two_pow_pos r) false⟩
  rw [satisfies_ehBody_iff K.traces ρ hG k]
  have hBlkUnique : ∀ (b : Fin k) (t : Trace), t ∈ K.traces →
      ((sdApBlock ∈ t 1 ∧ sdApBlockIdx ∈ t (b.1 + 1)) ↔
        t = sdBlockTrace r b.1 (blocks[b.1]'(hbl.symm ▸ b.2))) := by
    intro b t ht
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨b', hb', rfl⟩ := (sd_traces_block_iff ht).mp h1
      have heq := (sdBlockTrace_mem_aps r b' _ (b.1 + 1)).1.mp h2
      have hbb : b' = b.1 := by omega
      subst hbb; rfl
    · rintro rfl
      exact ⟨(sdBlockTrace_at1 ..).1, (sdBlockTrace_mem_aps ..).1.mpr rfl⟩
  have hEvalEq_of_same : ∀ {idx₁ idx₂ w₁ w₂ : ℕ} {v₁ v₂ : Bool},
      idx₁ < 2 ^ q → idx₂ < 2 ^ q → w₁ < q + c.code.1.length → w₂ < q + c.code.1.length →
      (∀ n, sdApIdx ∈ evalT idx₁ w₁ v₁ n ↔ sdApIdx ∈ evalT idx₂ w₂ v₂ n) →
      (∀ n, sdApWire ∈ evalT idx₁ w₁ v₁ n ↔ sdApWire ∈ evalT idx₂ w₂ v₂ n) →
      idx₁ = idx₂ ∧ w₁ = w₂ := by
    intro idx₁ idx₂ w₁ w₂ v₁ v₂ hi₁ hi₂ hw₁ hw₂ hidx hwire
    refine ⟨nat_eq_of_testBit_lt hi₁ hi₂ fun m hm ↦ Bool.eq_iff_iff.mpr <| by
        have := hidx (m + 2)
        rw [sdEvalTrace_mem_idx, sdEvalTrace_mem_idx] at this
        simpa [hm] using this,
      ?_⟩
    have h1 := nat_eq_of_testBit_lt (lt_two_pow_wireWidth hw₁) (lt_two_pow_wireWidth hw₂)
      fun m hm ↦ Bool.eq_iff_iff.mpr <| by
        have := hwire (m + 2)
        rw [sdEvalTrace_mem_wire, sdEvalTrace_mem_wire] at this
        simpa [W, hm] using this
    omega
  have hcode : Program.IsCodeFrom signature q 0 c.code.1 :=
    Program.isSome_ofCode_iff.mp (by simp [Circuit.code])
  constructor
  · intro hall
    let tBlkCan : Fin k → Trace := fun b ↦ sdBlockTrace r b.1 (blocks[b.1]'(hbl.symm ▸ b.2))
    have htBlkCan : ∀ b : Fin k, tBlkCan b ∈ K.traces := fun b ↦ hblkMem b.1 b.2
    let dummyX : Trace := (hne k (by omega)).1.choose
    have hdummyX : dummyX ∈ Δ (k + 1) := (hne k (by omega)).1.choose_spec
    let dummyNeg : Fin (k + 1) → Trace := fun b ↦ (hne b.1 b.2).1.choose
    have hdummyNeg : ∀ b : Fin (k + 1), dummyNeg b ∈ Δ (b.1 + 1) :=
      fun b ↦ (hne b.1 b.2).1.choose_spec
    have hPreCan : ∀ (env : ℕ → Trace),
        (∀ b : Fin k, env (ehTvBlk b.1) = tBlkCan b) →
        QFFormula.satisfies env
          (ehBigAnd ((List.range k).map fun b ↦ ehIsBlockTrace b (ehTvBlk b))) := by
      intro env henv
      rw [satisfies_ehBigAnd]
      intro ψ hψ
      simp only [List.mem_map, List.mem_range] at hψ
      rcases hψ with ⟨b, hb, rfl⟩
      simp only [ehIsBlockTrace_eq, QFFormula.satisfies_and, satisfies_sdAt1_iff,
        satisfies_ehNextN, QFFormula.satisfies_atom, shiftEnv_apply, shiftTrace_apply,
        Nat.zero_add, henv ⟨b, hb⟩]
      exact (hBlkUnique ⟨b, hb⟩ (tBlkCan ⟨b, hb⟩) (htBlkCan ⟨b, hb⟩)).mpr rfl
    -- (E1)
    have hE1 : ∀ idx < 2 ^ q, ∀ w < q + c.code.1.length, ∀ val : Bool,
        evalIsInit q c.code.1 idx w val = true → evalT idx w val ∈ Δ (k + 1) := by
      intro idx hidx w hw val hinit
      obtain ⟨tInit', tE0, tVar, tTag, tPos, htInit', _, _, _, _, hrest⟩ :=
        hall (evalT idx w val) hK_ne.choose dummyX dummyX hK_ne.choose tBlkCan
          (hevalMem idx hidx w hw val) hK_ne.choose_spec hdummyX hdummyX hK_ne.choose_spec htBlkCan
      obtain ⟨tEv, _, hmat⟩ := hrest hK_ne.choose dummyNeg hK_ne.choose_spec hdummyNeg
      have hev := ehEnv_eval k (evalT idx w val) hK_ne.choose dummyX dummyX hK_ne.choose tBlkCan
        tInit' tE0 tVar tTag tPos hK_ne.choose dummyNeg tEv ρ
      rw [ehMatrix_eq, QFFormula.satisfies_imp] at hmat
      have hbody := hmat (hPreCan _ hev.2.2.2.2.2.2.2.2.2.2.2.1)
      have hI := ((QFFormula.satisfies_and ..).mp hbody).1
      simp only [ehInitCheck_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
        QFFormula.satisfies_iff, satisfies_sdAt1_iff, satisfies_sdSameIdx_iff,
        satisfies_sdApEq_iff, hev.1, hev.2.2.2.2.2.1] at hI
      have hI' := hI ⟨(sdEvalTrace_mem_at1 ..).1, (sdEvalTrace_mem_at1 ..).2.2.mpr hinit⟩
      obtain ⟨idx', hidx', w', hw', val', htEq⟩ :=
        (sd_traces_eval_iff ((hne k (by omega)).2 htInit')).mp hI'.1
      rw [htEq] at hI' htInit'
      obtain ⟨rfl, rfl⟩ := hEvalEq_of_same hidx' hidx hw' hw hI'.2.1 hI'.2.2.1
      have hvalEq : val' = val := Bool.eq_iff_iff.mpr <| by
        simpa [evalT, sdEvalTrace_mem_at1] using hI'.2.2.2
      subst hvalEq; exact htInit'
    -- (E3)
    have hE3 : ∀ {idx w : ℕ} {v₁ v₂ : Bool}, idx < 2 ^ q → w < q + c.code.1.length →
        evalT idx w v₁ ∈ Δ (k + 1) → evalT idx w v₂ ∈ Δ (k + 1) → v₁ = v₂ := by
      intro idx w v₁ v₂ hidx hw h1 h2
      obtain ⟨tInit', tE0, tVar, tTag, tPos, _, _, _, _, _, hrest⟩ :=
        hall hK_ne.choose hK_ne.choose (evalT idx w v₁) (evalT idx w v₂) hK_ne.choose tBlkCan
          hK_ne.choose_spec hK_ne.choose_spec h1 h2 hK_ne.choose_spec htBlkCan
      obtain ⟨tEv, _, hmat⟩ := hrest hK_ne.choose dummyNeg hK_ne.choose_spec hdummyNeg
      have hev := ehEnv_eval k hK_ne.choose hK_ne.choose (evalT idx w v₁) (evalT idx w v₂)
        hK_ne.choose tBlkCan tInit' tE0 tVar tTag tPos hK_ne.choose dummyNeg tEv ρ
      rw [ehMatrix_eq, QFFormula.satisfies_imp] at hmat
      have hbody := hmat (hPreCan _ hev.2.2.2.2.2.2.2.2.2.2.2.1)
      have hU := ((QFFormula.satisfies_and ..).mp ((QFFormula.satisfies_and ..).mp
        ((QFFormula.satisfies_and ..).mp hbody).2).2).1
      simp only [ehUniqCheck_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
        QFFormula.satisfies_iff, satisfies_sdAt1_iff, satisfies_sdSameIdx_iff,
        satisfies_sdApEq_iff, hev.2.2.1, hev.2.2.2.1] at hU
      have hU' := hU ⟨(sdEvalTrace_mem_at1 ..).1, (sdEvalTrace_mem_at1 ..).1,
        fun n ↦ by simp [evalT, sdEvalTrace_mem_idx],
        fun n ↦ by simp [evalT, sdEvalTrace_mem_wire]⟩
      exact Bool.eq_iff_iff.mpr (by simpa [evalT, sdEvalTrace_mem_at1] using hU')
    -- (E2)
    have hE2 : ∀ idx < 2 ^ q, ∀ (g : ℕ) (hg : g < c.code.1.length),
        let gate := c.code.1[g]'hg
        (gate.1 = .not ∨ gate.1 = .and ∨ gate.1 = .or) →
        ∀ v₁ v₂ : Bool,
        evalT idx (gate.2.getD 0 0) v₁ ∈ Δ (k + 1) →
        evalT idx (gate.2.getD 1 0) v₂ ∈ Δ (k + 1) →
        evalT idx (q + g)
          (match gate.1 with
           | .not => !v₁ | .and => v₁ && v₂ | .or => v₁ || v₂ | .const b => b) ∈ Δ (k + 1) := by
      intro idx hidx g hg gate hop v₁ v₂ h1 h2
      have hgateMem : sdGateTrace q W g gate ∈ K.traces :=
        (mem_traces_succinctDAG_iff ..).mpr (Or.inr (Or.inr (Or.inl ⟨g, hg, rfl⟩)))
      obtain ⟨tInit', tE0, tVar, tTag, tPos, _, htE0, _, _, _, hrest⟩ :=
        hall hK_ne.choose (sdGateTrace q W g gate) (evalT idx (gate.2.getD 0 0) v₁)
          (evalT idx (gate.2.getD 1 0) v₂) hK_ne.choose tBlkCan
          hK_ne.choose_spec hgateMem h1 h2 hK_ne.choose_spec htBlkCan
      obtain ⟨tEv, _, hmat⟩ := hrest hK_ne.choose dummyNeg hK_ne.choose_spec hdummyNeg
      have hev := ehEnv_eval k hK_ne.choose (sdGateTrace q W g gate)
        (evalT idx (gate.2.getD 0 0) v₁) (evalT idx (gate.2.getD 1 0) v₂)
        hK_ne.choose tBlkCan tInit' tE0 tVar tTag tPos hK_ne.choose dummyNeg tEv ρ
      rw [ehMatrix_eq, QFFormula.satisfies_imp] at hmat
      have hbody := hmat (hPreCan _ hev.2.2.2.2.2.2.2.2.2.2.2.1)
      have hGchk := ((QFFormula.satisfies_and ..).mp ((QFFormula.satisfies_and ..).mp hbody).2).1
      simp only [ehGateCheck_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
        QFFormula.satisfies_or, QFFormula.satisfies_neg, QFFormula.satisfies_iff,
        satisfies_sdAt1_iff, satisfies_sdSameIdx_iff, satisfies_sdApEq_iff,
        hev.2.1, hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2.2.2.1] at hGchk
      have hprem := hGchk ⟨(sdGateTrace_op_at1 ..).1,
        by rcases hop with h | h | h
           · exact Or.inl ((sdGateTrace_op_at1 ..).2.1.mpr h)
           · exact Or.inr (Or.inl ((sdGateTrace_op_at1 ..).2.2.1.mpr h))
           · exact Or.inr (Or.inr ((sdGateTrace_op_at1 ..).2.2.2.mpr h)),
        (sdEvalTrace_mem_at1 ..).1, (sdEvalTrace_mem_at1 ..).1,
        fun n ↦ by simp [evalT, sdEvalTrace_mem_idx],
        fun n ↦ by simp [evalT, sdEvalTrace_mem_wire, sdGateTrace_mem_wires],
        fun n ↦ by simp [evalT, sdEvalTrace_mem_wire, sdGateTrace_mem_wires]⟩
      obtain ⟨idx', hidx', w', hw', val', htEq⟩ :=
        (sd_traces_eval_iff ((hne k (by omega)).2 htE0)).mp hprem.1
      rw [htEq] at hprem htE0
      have hidxEq : idx' = idx := nat_eq_of_testBit_lt hidx' hidx fun m hm ↦
        Bool.eq_iff_iff.mpr <| by
          have := hprem.2.1 (m + 2)
          rw [sdEvalTrace_mem_idx, sdEvalTrace_mem_idx] at this
          simpa [hm] using this
      have hwEq : w' = q + g := by
        have h1' := nat_eq_of_testBit_lt (lt_two_pow_wireWidth hw')
          (lt_two_pow_wireWidth (show q + g < q + c.code.1.length by omega)) fun m hm ↦
          Bool.eq_iff_iff.mpr <| by
            have := hprem.2.2.1 (m + 2)
            rw [sdEvalTrace_mem_wire, (sdGateTrace_mem_wires ..).1] at this
            simpa [W, hm] using this
        omega
      subst hidxEq; subst hwEq
      have hvalEq : val' = match gate.1 with
          | .not => !v₁ | .and => v₁ && v₂ | .or => v₁ || v₂ | .const b => b := by
        rcases hop with h | h | h
        · have hnot := hprem.2.2.2.1 ((sdGateTrace_op_at1 ..).2.1.mpr h)
          rw [h]; apply Bool.eq_iff_iff.mpr
          simpa [evalT, sdEvalTrace_mem_at1] using hnot
        · have hand := hprem.2.2.2.2.1 ((sdGateTrace_op_at1 ..).2.2.1.mpr h)
          rw [h]; apply Bool.eq_iff_iff.mpr
          simpa [evalT, sdEvalTrace_mem_at1] using hand
        · have hor := hprem.2.2.2.2.2 ((sdGateTrace_op_at1 ..).2.2.2.mpr h)
          rw [h]; apply Bool.eq_iff_iff.mpr
          simpa [evalT, sdEvalTrace_mem_at1] using hor
      rw [← hvalEq]; exact htE0
    -- Strong induction on wire index `w`.
    have hEvalIn : ∀ idx < 2 ^ q, ∀ w < q + c.code.1.length,
        evalT idx w (sdValOf c idx w) ∈ Δ (k + 1) := by
      intro idx hidx w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro hw
        by_cases hwq : w < q
        · apply hE1 idx hidx w hw (sdValOf c idx w)
          simp [evalIsInit_eq, hwq, sdValOf_lt_q c idx hwq]
        · let g := w - q
          have hg : g < c.code.1.length := by omega
          have hw_eq : w = q + g := by omega
          have hgate := sdValOf_gate c idx hg
          have hget : c.code.1[g]? = some (c.code.1[g]'hg) := List.getElem?_eq_getElem hg
          have harity := (hcode.getElem g hg).1
          have hbounds := (hcode.getElem g hg).2
          rw [hw_eq, hgate]
          cases hop : (c.code.1[g]'hg).1 with
          | const b =>
            apply hE1 idx hidx (q + g) (by omega) b
            rcases hpair : c.code.1[g]'hg with ⟨op, args⟩
            rw [hpair] at hop; dsimp only at hop; cases hop
            simp [evalIsInit_eq, show ¬(q + g < q) by omega, hget, hpair]
          | not =>
            rw [hop] at harity
            have harity' : (c.code.1[g]'hg).2.length = 1 := harity
            have hin0 : (c.code.1[g]'hg).2.getD 0 0 < q + g := by
              rw [List.getD_eq_getElem?_getD]
              rcases h0 : (c.code.1[g]'hg).2[0]? with _ | w0
              · rw [List.getElem?_eq_none_iff] at h0; omega
              · simpa [h0] using hbounds w0 (List.mem_of_getElem? h0)
            have hin1 : (c.code.1[g]'hg).2.getD 1 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
              rfl
            have := hE2 idx hidx g hg (Or.inl hop)
              (sdValOf c idx ((c.code.1[g]'hg).2.getD 0 0)) (sdValOf c idx 0)
              (ih _ (by omega) (by omega)) (by rw [hin1]; exact ih 0 (by omega) (by omega))
            simpa [hop] using this
          | and =>
            rw [hop] at harity
            have harity' : (c.code.1[g]'hg).2.length = 2 := harity
            have hin0 : (c.code.1[g]'hg).2.getD 0 0 < q + g := by
              rw [List.getD_eq_getElem?_getD]
              rcases h0 : (c.code.1[g]'hg).2[0]? with _ | w0
              · rw [List.getElem?_eq_none_iff] at h0; omega
              · simpa [h0] using hbounds w0 (List.mem_of_getElem? h0)
            have hin1 : (c.code.1[g]'hg).2.getD 1 0 < q + g := by
              rw [List.getD_eq_getElem?_getD]
              rcases h1 : (c.code.1[g]'hg).2[1]? with _ | w1
              · rw [List.getElem?_eq_none_iff] at h1; omega
              · simpa [h1] using hbounds w1 (List.mem_of_getElem? h1)
            have := hE2 idx hidx g hg (Or.inr (Or.inl hop))
              (sdValOf c idx ((c.code.1[g]'hg).2.getD 0 0))
              (sdValOf c idx ((c.code.1[g]'hg).2.getD 1 0))
              (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
            simpa [hop] using this
          | or =>
            rw [hop] at harity
            have harity' : (c.code.1[g]'hg).2.length = 2 := harity
            have hin0 : (c.code.1[g]'hg).2.getD 0 0 < q + g := by
              rw [List.getD_eq_getElem?_getD]
              rcases h0 : (c.code.1[g]'hg).2[0]? with _ | w0
              · rw [List.getElem?_eq_none_iff] at h0; omega
              · simpa [h0] using hbounds w0 (List.mem_of_getElem? h0)
            have hin1 : (c.code.1[g]'hg).2.getD 1 0 < q + g := by
              rw [List.getD_eq_getElem?_getD]
              rcases h1 : (c.code.1[g]'hg).2[1]? with _ | w1
              · rw [List.getElem?_eq_none_iff] at h1; omega
              · simpa [h1] using hbounds w1 (List.mem_of_getElem? h1)
            have := hE2 idx hidx g hg (Or.inr (Or.inr hop))
              (sdValOf c idx ((c.code.1[g]'hg).2.getD 0 0))
              (sdValOf c idx ((c.code.1[g]'hg).2.getD 1 0))
              (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
            simpa [hop] using this
    have hEvalExact : ∀ idx < 2 ^ q, ∀ w < q + c.code.1.length, ∀ val : Bool,
        evalT idx w val ∈ Δ (k + 1) ↔ val = sdValOf c idx w := fun idx hidx w hw val ↦
      ⟨fun h ↦ hE3 hidx hw h (hEvalIn idx hidx w hw), fun h ↦ h ▸ hEvalIn idx hidx w hw⟩
    refine ⟨hEvalExact, ?_⟩
    -- Prove CNF satisfaction using (Sat).
    rw [CNF.eval_eq_true_iff]
    intro C hC
    obtain ⟨idx, hidx_c, rfl⟩ := List.getElem_of_mem hC
    have hidx : idx < 2 ^ q := hlen ▸ hidx_c
    have htIdxMem : evalT idx 0 false ∈ K.traces := hevalMem idx hidx 0 (by omega) false
    obtain ⟨tInit', tE0, tVar, tTag, tPos, _, _, htVar, htTag, htPos, hrest⟩ :=
      hall hK_ne.choose hK_ne.choose dummyX dummyX (evalT idx 0 false) tBlkCan
        hK_ne.choose_spec hK_ne.choose_spec hdummyX hdummyX htIdxMem htBlkCan
    have hSat_of : ∀ (tOM : Trace) (tNeg : Fin (k + 1) → Trace),
        tOM ∈ K.traces → (∀ b : Fin (k + 1), tNeg b ∈ Δ (b.1 + 1)) →
        ∃ tEv ∈ Δ (k + 1),
          QFFormula.satisfies
            (ehEnv k hK_ne.choose hK_ne.choose dummyX dummyX (evalT idx 0 false) tBlkCan
              tInit' tE0 tVar tTag tPos tOM tNeg tEv ρ)
            (QFFormula.and (sdAt1 ehTvVar sdApVar)
              (QFFormula.and (sdAt1 ehTvTag sdApOutMap)
                (QFFormula.and (ehLitMatch k) (ehLitSat k)))) := by
      intro tOM tNeg hOM hNeg
      obtain ⟨tEv, htEv, hmat⟩ := hrest tOM tNeg hOM hNeg
      have hev := ehEnv_eval k hK_ne.choose hK_ne.choose dummyX dummyX (evalT idx 0 false) tBlkCan
        tInit' tE0 tVar tTag tPos tOM tNeg tEv ρ
      rw [ehMatrix_eq, QFFormula.satisfies_imp] at hmat
      have hbody := hmat (hPreCan _ hev.2.2.2.2.2.2.2.2.2.2.2.1)
      have hS := ((QFFormula.satisfies_and ..).mp ((QFFormula.satisfies_and ..).mp
        ((QFFormula.satisfies_and ..).mp hbody).2).2).2
      rw [ehSatCheck_eq, QFFormula.satisfies_imp] at hS
      refine ⟨tEv, htEv, hS ?_⟩
      simp only [satisfies_sdAt1_iff, hev.2.2.2.2.1]
      exact (sdEvalTrace_mem_at1 ..).1
    obtain ⟨tEv0, _, h0⟩ := hSat_of hK_ne.choose dummyNeg hK_ne.choose_spec hdummyNeg
    have hev0 := ehEnv_eval k hK_ne.choose hK_ne.choose dummyX dummyX (evalT idx 0 false) tBlkCan
      tInit' tE0 tVar tTag tPos hK_ne.choose dummyNeg tEv0 ρ
    have hVarAt1 : sdApVar ∈ tVar 1 := by
      simpa [satisfies_sdAt1_iff, hev0.2.2.2.2.2.2.2.1] using
        ((QFFormula.satisfies_and ..).mp h0).1
    have hTagAt1 : sdApOutMap ∈ tTag 1 := by
      simpa [satisfies_sdAt1_iff, hev0.2.2.2.2.2.2.2.2.1] using
        ((QFFormula.satisfies_and ..).mp ((QFFormula.satisfies_and ..).mp h0).2).1
    obtain ⟨v, hv, s, rfl⟩ := (sd_traces_var_iff htVar).mp hVarAt1
    obtain ⟨j, hj, mTag, _, rfl⟩ := (sd_traces_outMap_iff htTag).mp hTagAt1
    let lit := (cnf[idx]'hidx_c)[j]'(by rw [h3 _ (List.getElem_mem hidx_c)]; exact hj)
    have hlit_v : lit.1 < 2 ^ r := hvars _ (List.getElem_mem hidx_c) lit (List.getElem_mem _)
    have ⟨hbit_eval, hsign_eval⟩ := heval idx hidx j hj
    have hMatchOM : ∀ m (hm : m ≤ r),
        let oWire := c.code.2.getD (j * (r + 1) + m) 0
        (m = r → s = sdValOf c idx oWire) ∧
        (m < r → v.testBit m = sdValOf c idx oWire) := by
      intro m hm
      let oWire := c.code.2.getD (j * (r + 1) + m) 0
      have hoLt : oWire < q + c.code.1.length :=
        sd_output_lt c (by nlinarith : j * (r + 1) + m < 3 * (r + 1))
      obtain ⟨tEv, htEv, hsatOM⟩ :=
        hSat_of (sdOutMapTrace r W j m oWire) dummyNeg (houtMem j hj m hm) hdummyNeg
      have hev := ehEnv_eval k hK_ne.choose hK_ne.choose dummyX dummyX (evalT idx 0 false) tBlkCan
        tInit' tE0 (sdVarTrace r v s)
        (sdOutMapTrace r (wireWidth q c.code.1.length) j mTag
          (c.code.2.getD (j * (r + 1) + mTag) 0)) tPos
        (sdOutMapTrace r W j m oWire) dummyNeg tEv ρ
      have hLM := ((QFFormula.satisfies_and ..).mp ((QFFormula.satisfies_and ..).mp
        ((QFFormula.satisfies_and ..).mp hsatOM).2).2).1
      simp only [ehLitMatch_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
        QFFormula.satisfies_iff, QFFormula.satisfies_neg, QFFormula.satisfies_eventually,
        QFFormula.satisfies_atom, satisfies_sdAt1_iff, satisfies_sdSameLitTag_iff,
        satisfies_sdSameIdx_iff, satisfies_sdApEq_iff, shiftEnv_apply, shiftTrace_apply,
        Nat.zero_add, hev.2.2.2.2.1, hev.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.1,
        hev.2.2.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.2.2.1] at hLM
      have hLM' := hLM ⟨(sdOutMapTrace_at1 _ _ _ _ _ hj).1,
        by simp [sdOutMapTrace_at1 _ _ _ _ _ hj]⟩
      obtain ⟨idx', hidx', w', hw', val', htEvEq⟩ :=
        (sd_traces_eval_iff ((hne k (by omega)).2 htEv)).mp hLM'.1
      rw [htEvEq] at hLM' htEv
      have hidxEq : idx' = idx := nat_eq_of_testBit_lt hidx' hidx fun n hn ↦
        Bool.eq_iff_iff.mpr <| by
          have := hLM'.2.1 (n + 2)
          rw [sdEvalTrace_mem_idx, sdEvalTrace_mem_idx] at this
          simpa [hn] using this
      have hwEq : w' = oWire := by
        have h1' := nat_eq_of_testBit_lt (lt_two_pow_wireWidth hw') (lt_two_pow_wireWidth hoLt)
          fun n hn ↦ Bool.eq_iff_iff.mpr <| by
            have := hLM'.2.2.1 (n + 2)
            rw [sdEvalTrace_mem_wire, (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).1] at this
            simpa [W, hn] using this
        omega
      subst idx'; subst w'
      have hvalEq : val' = sdValOf c idx oWire := (hEvalExact idx hidx oWire hoLt val').mp htEv
      subst hvalEq
      refine ⟨fun hmr ↦ ?_, fun hmlt ↦ ?_⟩
      · have hs' := hLM'.2.2.2.1 ((sdOutMapTrace_at1 _ _ _ _ _ hj).2.1.mpr hmr)
        exact Bool.eq_iff_iff.mpr
          (by simpa [oWire, List.getD_eq_getElem?_getD, sdVarTrace_sign_at1,
            sdEvalTrace_mem_at1] using hs')
      · have hb' := hLM'.2.2.2.2 (by rw [(sdOutMapTrace_at1 _ _ _ _ _ hj).2.1]; omega)
        rw [(sdEvalTrace_mem_at1 ..).2.1] at hb'
        apply Bool.eq_iff_iff.mpr
        rw [← hb']
        constructor
        · intro htb
          exact ⟨m + 2, (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).2.mpr ⟨hmlt, rfl⟩,
            (sdVarTrace_mem_bit ..).mpr ⟨by omega, by omega, by simpa using htb⟩⟩
        · rintro ⟨n, hpos, hbit⟩
          have hn := ((sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).2.mp hpos).2
          subst hn
          simpa using ((sdVarTrace_mem_bit ..).mp hbit).2.2
    have hvEq : v = lit.1 := nat_eq_of_testBit_lt hv hlit_v fun m hm ↦ by
      rw [(hMatchOM m (by omega)).2 hm, sdValOf_output c idx (by nlinarith), hbit_eval m hm]
    have hsEq : s = lit.2 := by
      rw [(hMatchOM r le_rfl).1 rfl, sdValOf_output c idx (by nlinarith), hsign_eval]
    subst hvEq; subst hsEq
    rw [Clause.eval_eq_true_iff]
    refine ⟨lit, List.getElem_mem _, ?_⟩
    let bStar := blockIndexOf r blocks lit.1
    have hbStarLe : bStar ≤ k := hbl ▸ blockIndexOf_le r blocks lit.1
    have hSatForNeg : ∀ (tNeg : Fin (k + 1) → Trace),
        (∀ b : Fin (k + 1), tNeg b ∈ Δ (b.1 + 1)) →
        (lit.2 = true ∧ tPos ⟨bStar, by omega⟩ = sdVarTrace r lit.1 true) ∨
        (lit.2 = false ∧ tNeg ⟨bStar, by omega⟩ ≠ sdVarTrace r lit.1 true) := by
      intro tNeg hNeg
      obtain ⟨tEv, _, hsatN⟩ := hSat_of hK_ne.choose tNeg hK_ne.choose_spec hNeg
      have hev := ehEnv_eval k hK_ne.choose hK_ne.choose dummyX dummyX (evalT idx 0 false) tBlkCan
        tInit' tE0 (sdVarTrace r lit.1 lit.2)
        (sdOutMapTrace r (wireWidth q c.code.1.length) j mTag
          (c.code.2.getD (j * (r + 1) + mTag) 0)) tPos
        hK_ne.choose tNeg tEv ρ
      have hLS := ((QFFormula.satisfies_and ..).mp ((QFFormula.satisfies_and ..).mp
        ((QFFormula.satisfies_and ..).mp hsatN).2).2).2
      rw [ehLitSat_eq, QFFormula.satisfies_or] at hLS
      have hLitIn : ∀ (b : Fin (k + 1)),
          QFFormula.satisfies
            (ehEnv k hK_ne.choose hK_ne.choose dummyX dummyX (evalT idx 0 false) tBlkCan
              tInit' tE0 (sdVarTrace r lit.1 lit.2)
              (sdOutMapTrace r (wireWidth q c.code.1.length) j mTag
                (c.code.2.getD (j * (r + 1) + mTag) 0)) tPos
              hK_ne.choose tNeg tEv ρ)
            (ehLitSatIn ehTvVar (ehTvPos k b.1) (ehTvNeg k b.1)) →
          (lit.2 = true ∧ tPos b = sdVarTrace r lit.1 true) ∨
          (lit.2 = false ∧ tNeg b ≠ sdVarTrace r lit.1 true) := by
        intro b hIn
        simp only [ehLitSatIn_eq, ehVarTrueMatch_eq, QFFormula.satisfies_or,
          QFFormula.satisfies_and, QFFormula.satisfies_neg, satisfies_sdAt1_iff,
          satisfies_sdSameBit_iff, hev.2.2.2.2.2.2.2.1,
          hev.2.2.2.2.2.2.2.2.2.2.2.2.1 b, hev.2.2.2.2.2.2.2.2.2.2.2.2.2 b,
          sdVarTrace_sign_at1] at hIn
        rcases hIn with ⟨hsT, hpVar, hpSign, hpSame⟩ | ⟨hsF, hnotNeg⟩
        · left
          refine ⟨hsT, ?_⟩
          obtain ⟨v', hv', s', hpEq⟩ := (sd_traces_var_iff ((hne b.1 b.2).2 (htPos b))).mp hpVar
          rw [hpEq] at hpSign hpSame ⊢
          have hs' : s' = true := (sdVarTrace_sign_at1 ..).2.mp hpSign
          subst hs'
          have hv'Eq : lit.1 = v' := sdVarTrace_inj_on_bit hlit_v hv' hpSame
          subst hv'Eq; rfl
        · right
          refine ⟨Bool.eq_false_iff.mpr hsF, ?_⟩
          intro hEq
          apply hnotNeg
          rw [hEq]
          exact ⟨(sdVarTrace_sign_at1 ..).1, (sdVarTrace_sign_at1 ..).2.mpr rfl, fun n ↦ by
            simp [sdVarTrace_mem_bit]⟩
      rcases hLS with hB | hK
      · rw [satisfies_ehBigOr] at hB
        rcases hB with ⟨_, hmemB, hsatB⟩
        simp only [List.mem_map, List.mem_range] at hmemB
        rcases hmemB with ⟨b, hb, rfl⟩
        rw [QFFormula.satisfies_and] at hsatB
        have hmb : matchesSpec r (blocks[b]'(hbl.symm ▸ hb)) lit.1 = true :=
          (sdMatchesBlock_iff hev.2.2.2.2.2.2.2.1
            (hev.2.2.2.2.2.2.2.2.2.2.2.1 ⟨b, hb⟩)).mp hsatB.1
        have hbEq : bStar = b := blockIndexOf_eq_of_unique (hbl.symm ▸ hb) hmb fun b' hb' hm' ↦ by
          by_contra hne'
          exact hdisj b' (hbl ▸ hb') b hb hne' lit.1 hlit_v ⟨hm', hmb⟩
        have hbFin : (⟨bStar, by omega⟩ : Fin (k + 1)) = ⟨b, by omega⟩ := Fin.ext hbEq
        rw [hbFin]
        exact hLitIn ⟨b, by omega⟩ hsatB.2
      · rw [QFFormula.satisfies_and, satisfies_ehBigAnd] at hK
        have hnone : ∀ b (hb : b < blocks.length), matchesSpec r (blocks[b]'hb) lit.1 ≠ true := by
          intro b hb hm
          have h1 := hK.1 (.neg (ehMatchesBlock ehTvVar (ehTvBlk b)))
            (List.mem_map.mpr ⟨b, List.mem_range.mpr (hbl ▸ hb), rfl⟩)
          rw [QFFormula.satisfies_neg, sdMatchesBlock_iff hev.2.2.2.2.2.2.2.1
            (hev.2.2.2.2.2.2.2.2.2.2.2.1 ⟨b, hbl ▸ hb⟩)] at h1
          exact h1 hm
        have hbEq : bStar = k := (blockIndexOf_eq_length_of_none hnone).trans hbl
        have hbFin : (⟨bStar, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hbEq
        rw [hbFin]
        exact hLitIn ⟨k, by omega⟩ hK.2
    cases hls : lit.2
    · simp only [decide_eq_false_iff_not]
      intro hmem
      let tNeg1 : Fin (k + 1) → Trace :=
        Function.update dummyNeg ⟨bStar, by omega⟩ (sdVarTrace r lit.1 true)
      have htNeg1 : ∀ b : Fin (k + 1), tNeg1 b ∈ Δ (b.1 + 1) := fun b ↦ by
        by_cases hb : b = ⟨bStar, by omega⟩
        · subst hb; simpa [tNeg1, bStar] using hmem
        · simp [tNeg1, hb, hdummyNeg b]
      rcases hSatForNeg tNeg1 htNeg1 with ⟨hT, _⟩ | ⟨_, hneT⟩
      · simp [hls] at hT
      · exact hneT (by simp [tNeg1])
    · simp only [decide_eq_true_eq]
      rcases hSatForNeg dummyNeg hdummyNeg with ⟨_, hpEq⟩ | ⟨hF, _⟩
      · rw [← hpEq]; exact htPos ⟨bStar, by omega⟩
      · simp [hls] at hF
  · -- Backward direction.
    rintro ⟨hEvalExact, hCnf⟩ tInit tGate tE1 tE2 tIdx tBlk hInit hGate hE1 hE2 hIdx hBlk
    let dummyX : Trace := (hne k (by omega)).1.choose
    have hdummyX : dummyX ∈ Δ (k + 1) := (hne k (by omega)).1.choose_spec
    let dummyPos : Fin (k + 1) → Trace := fun b ↦ (hne b.1 b.2).1.choose
    have hdummyPos : ∀ b : Fin (k + 1), dummyPos b ∈ Δ (b.1 + 1) :=
      fun b ↦ (hne b.1 b.2).1.choose_spec
    by_cases hBlkAll : ∀ b : Fin k, tBlk b = sdBlockTrace r b.1 (blocks[b.1]'(hbl.symm ▸ b.2))
    · -- Witness `tInit'` for (E1).
      have hInitWit : ∃ tInit' ∈ Δ (k + 1),
          (sdApEval ∈ tInit 1 ∧ sdApInit ∈ tInit 1) → tInit' = tInit := by
        by_cases h : sdApEval ∈ tInit 1 ∧ sdApInit ∈ tInit 1
        · obtain ⟨idx, hidx, w, hw, val, rfl⟩ := (sd_traces_eval_iff hInit).mp h.1
          have hinit : evalIsInit q c.code.1 idx w val = true :=
            (sdEvalTrace_mem_at1 ..).2.2.mp h.2
          have hval : val = sdValOf c idx w := by
            by_cases hwq : w < q
            · simp only [evalIsInit_eq, hwq, ↓reduceIte, decide_eq_true_eq] at hinit
              rw [hinit, sdValOf_lt_q c idx hwq]
            · let g := w - q
              have hg : g < c.code.1.length := by omega
              have hget : c.code.1[w - q]? = some (c.code.1[g]'hg) := List.getElem?_eq_getElem hg
              simp only [evalIsInit_eq, hwq, ↓reduceIte, hget] at hinit
              rcases hpair : c.code.1[g]'hg with ⟨op, args⟩
              rw [hpair] at hinit
              cases op with
              | const b =>
                simp only [decide_eq_true_eq] at hinit
                have hgate := sdValOf_gate c idx hg
                dsimp only at hgate
                rw [show w = q + g by omega, hgate, hpair]; exact hinit
              | not => simp at hinit
              | and => simp at hinit
              | or => simp at hinit
          exact ⟨evalT idx w val, (hEvalExact idx hidx w hw val).mpr hval, fun _ ↦ rfl⟩
        · exact ⟨dummyX, hdummyX, fun h' ↦ absurd h' h⟩
      obtain ⟨tInit', htInit', hInitSpec⟩ := hInitWit
      -- Witness `tE0` for (E2).
      have hGateWit : ∃ tE0 ∈ Δ (k + 1),
          (sdApGate ∈ tGate 1 ∧ (sdApNot ∈ tGate 1 ∨ sdApAnd ∈ tGate 1 ∨ sdApOr ∈ tGate 1) ∧
            sdApEval ∈ tE1 1 ∧ sdApEval ∈ tE2 1 ∧
            (∀ n, sdApIdx ∈ tE1 n ↔ sdApIdx ∈ tE2 n) ∧
            (∀ n, sdApWire ∈ tE1 n ↔ sdApIn1 ∈ tGate n) ∧
            (∀ n, sdApWire ∈ tE2 n ↔ sdApIn2 ∈ tGate n)) →
          sdApEval ∈ tE0 1 ∧ (∀ n, sdApIdx ∈ tE0 n ↔ sdApIdx ∈ tE1 n) ∧
          (∀ n, sdApWire ∈ tE0 n ↔ sdApOut ∈ tGate n) ∧
          (sdApNot ∈ tGate 1 → (sdApVal ∈ tE0 1 ↔ sdApVal ∉ tE1 1)) ∧
          (sdApAnd ∈ tGate 1 → (sdApVal ∈ tE0 1 ↔ sdApVal ∈ tE1 1 ∧ sdApVal ∈ tE2 1)) ∧
          (sdApOr ∈ tGate 1 → (sdApVal ∈ tE0 1 ↔ sdApVal ∈ tE1 1 ∨ sdApVal ∈ tE2 1)) := by
        by_cases h : sdApGate ∈ tGate 1 ∧
            (sdApNot ∈ tGate 1 ∨ sdApAnd ∈ tGate 1 ∨ sdApOr ∈ tGate 1) ∧
            sdApEval ∈ tE1 1 ∧ sdApEval ∈ tE2 1 ∧
            (∀ n, sdApIdx ∈ tE1 n ↔ sdApIdx ∈ tE2 n) ∧
            (∀ n, sdApWire ∈ tE1 n ↔ sdApIn1 ∈ tGate n) ∧
            (∀ n, sdApWire ∈ tE2 n ↔ sdApIn2 ∈ tGate n)
        · obtain ⟨g, hg, rfl⟩ := (sd_traces_gate_iff hGate).mp h.1
          obtain ⟨idx₁, hidx₁, w₁, hw₁, v₁, ht1⟩ :=
            (sd_traces_eval_iff ((hne k (by omega)).2 hE1)).mp h.2.2.1
          obtain ⟨idx₂, hidx₂, w₂, hw₂, v₂, ht2⟩ :=
            (sd_traces_eval_iff ((hne k (by omega)).2 hE2)).mp h.2.2.2.1
          rw [ht1] at h hE1
          rw [ht2] at h hE2
          have hidxEq : idx₁ = idx₂ := nat_eq_of_testBit_lt hidx₁ hidx₂ fun m hm ↦
            Bool.eq_iff_iff.mpr <| by
              have := h.2.2.2.2.1 (m + 2)
              rw [sdEvalTrace_mem_idx, sdEvalTrace_mem_idx] at this
              simpa [hm] using this
          subst hidxEq
          have harity := (hcode.getElem g hg).1
          have hbounds := (hcode.getElem g hg).2
          have hv1 : v₁ = sdValOf c idx₁ w₁ := (hEvalExact idx₁ hidx₁ w₁ hw₁ v₁).mp hE1
          have hv2 : v₂ = sdValOf c idx₁ w₂ := (hEvalExact idx₁ hidx₁ w₂ hw₂ v₂).mp hE2
          subst hv1; subst hv2
          have hop : (c.code.1[g]'hg).1 = .not ∨ (c.code.1[g]'hg).1 = .and ∨
              (c.code.1[g]'hg).1 = .or := by
            rcases h.2.1 with h1 | h1 | h1
            · exact Or.inl ((sdGateTrace_op_at1 ..).2.1.mp h1)
            · exact Or.inr (Or.inl ((sdGateTrace_op_at1 ..).2.2.1.mp h1))
            · exact Or.inr (Or.inr ((sdGateTrace_op_at1 ..).2.2.2.mp h1))
          have hin0_lt : (c.code.1[g]'hg).2.getD 0 0 < q + c.code.1.length := by
            rcases hop with h1 | h1 | h1
            · rw [h1] at harity; have harity' : (c.code.1[g]'hg).2.length = 1 := harity
              rw [List.getD_eq_getElem?_getD]
              rcases h0 : (c.code.1[g]'hg).2[0]? with _ | w0
              · rw [List.getElem?_eq_none_iff] at h0; omega
              · have := hbounds w0 (List.mem_of_getElem? h0); simp; omega
            · rw [h1] at harity; have harity' : (c.code.1[g]'hg).2.length = 2 := harity
              rw [List.getD_eq_getElem?_getD]
              rcases h0 : (c.code.1[g]'hg).2[0]? with _ | w0
              · rw [List.getElem?_eq_none_iff] at h0; omega
              · have := hbounds w0 (List.mem_of_getElem? h0); simp; omega
            · rw [h1] at harity; have harity' : (c.code.1[g]'hg).2.length = 2 := harity
              rw [List.getD_eq_getElem?_getD]
              rcases h0 : (c.code.1[g]'hg).2[0]? with _ | w0
              · rw [List.getElem?_eq_none_iff] at h0; omega
              · have := hbounds w0 (List.mem_of_getElem? h0); simp; omega
          have hin1_lt : (c.code.1[g]'hg).2.getD 1 0 < q + c.code.1.length := by
            rcases hop with h1 | h1 | h1
            · rw [h1] at harity; have harity' : (c.code.1[g]'hg).2.length = 1 := harity
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
              simp; omega
            · rw [h1] at harity; have harity' : (c.code.1[g]'hg).2.length = 2 := harity
              rw [List.getD_eq_getElem?_getD]
              rcases h0 : (c.code.1[g]'hg).2[1]? with _ | w0
              · rw [List.getElem?_eq_none_iff] at h0; omega
              · have := hbounds w0 (List.mem_of_getElem? h0); simp; omega
            · rw [h1] at harity; have harity' : (c.code.1[g]'hg).2.length = 2 := harity
              rw [List.getD_eq_getElem?_getD]
              rcases h0 : (c.code.1[g]'hg).2[1]? with _ | w0
              · rw [List.getElem?_eq_none_iff] at h0; omega
              · have := hbounds w0 (List.mem_of_getElem? h0); simp; omega
          have hw1Eq : w₁ = (c.code.1[g]'hg).2.getD 0 0 := by
            have := nat_eq_of_testBit_lt (lt_two_pow_wireWidth hw₁) (lt_two_pow_wireWidth hin0_lt)
              fun m hm ↦ Bool.eq_iff_iff.mpr <| by
                have := h.2.2.2.2.2.1 (m + 2)
                rw [sdEvalTrace_mem_wire, (sdGateTrace_mem_wires ..).2.1] at this
                simpa [W, hm] using this
            omega
          have hw2Eq : w₂ = (c.code.1[g]'hg).2.getD 1 0 := by
            have := nat_eq_of_testBit_lt (lt_two_pow_wireWidth hw₂) (lt_two_pow_wireWidth hin1_lt)
              fun m hm ↦ Bool.eq_iff_iff.mpr <| by
                have := h.2.2.2.2.2.2 (m + 2)
                rw [sdEvalTrace_mem_wire, (sdGateTrace_mem_wires ..).2.2] at this
                simpa [W, hm] using this
            omega
          subst hw1Eq; subst hw2Eq
          refine ⟨evalT idx₁ (q + g) (sdValOf c idx₁ (q + g)),
            (hEvalExact idx₁ hidx₁ (q + g) (by omega) _).mpr rfl, fun _ ↦ ?_⟩
          rw [ht1, ht2]
          refine ⟨(sdEvalTrace_mem_at1 ..).1, fun n ↦ by simp [evalT, sdEvalTrace_mem_idx],
            fun n ↦ by simp [evalT, W, sdEvalTrace_mem_wire, sdGateTrace_mem_wires], ?_, ?_, ?_⟩
          · intro hnot
            have h1 := (sdGateTrace_op_at1 ..).2.1.mp hnot
            have hgate := sdValOf_gate c idx₁ hg
            dsimp only at hgate
            rw [hgate, h1]; simp [evalT, sdEvalTrace_mem_at1]
          · intro hand
            have h1 := (sdGateTrace_op_at1 ..).2.2.1.mp hand
            have hgate := sdValOf_gate c idx₁ hg
            dsimp only at hgate
            rw [hgate, h1]; simp [evalT, sdEvalTrace_mem_at1]
          · intro hor
            have h1 := (sdGateTrace_op_at1 ..).2.2.2.mp hor
            have hgate := sdValOf_gate c idx₁ hg
            dsimp only at hgate
            rw [hgate, h1]; simp [evalT, sdEvalTrace_mem_at1]
        · exact ⟨dummyX, hdummyX, fun h' ↦ absurd h' h⟩
      obtain ⟨tE0, htE0, hGateSpec⟩ := hGateWit
      -- Shared proof of (E1), (E2), (E3) for any `tVar, tTag, tPos, tOM, tNeg, tEv`.
      have hE123 : ∀ (tVar tTag : Trace) (tPos : Fin (k + 1) → Trace) (tOM : Trace)
          (tNeg : Fin (k + 1) → Trace) (tEv : Trace),
          let env := ehEnv k tInit tGate tE1 tE2 tIdx tBlk tInit' tE0 tVar tTag tPos tOM tNeg tEv ρ
          QFFormula.satisfies env ehInitCheck ∧ QFFormula.satisfies env ehGateCheck ∧
          QFFormula.satisfies env ehUniqCheck := fun tVar tTag tPos tOM tNeg tEv ↦ by
        have hev := ehEnv_eval k tInit tGate tE1 tE2 tIdx tBlk tInit' tE0 tVar tTag tPos tOM tNeg
          tEv ρ
        refine ⟨?_, ?_, ?_⟩
        · simp only [ehInitCheck_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
            QFFormula.satisfies_iff, satisfies_sdAt1_iff, satisfies_sdSameIdx_iff,
            satisfies_sdApEq_iff, hev.1, hev.2.2.2.2.2.1]
          intro h; rw [hInitSpec h]; exact ⟨h.1, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, Iff.rfl⟩
        · simp only [ehGateCheck_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
            QFFormula.satisfies_or, QFFormula.satisfies_neg, QFFormula.satisfies_iff,
            satisfies_sdAt1_iff, satisfies_sdSameIdx_iff, satisfies_sdApEq_iff,
            hev.2.1, hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2.2.2.1]
          exact hGateSpec
        · simp only [ehUniqCheck_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
            QFFormula.satisfies_iff, satisfies_sdAt1_iff, satisfies_sdSameIdx_iff,
            satisfies_sdApEq_iff, hev.2.2.1, hev.2.2.2.1]
          rintro ⟨he1, he2, hsi, hsw⟩
          obtain ⟨i1, hi1, w1, hw1, v1, rfl⟩ :=
            (sd_traces_eval_iff ((hne k (by omega)).2 hE1)).mp he1
          obtain ⟨i2, hi2, w2, hw2, v2, rfl⟩ :=
            (sd_traces_eval_iff ((hne k (by omega)).2 hE2)).mp he2
          obtain ⟨rfl, rfl⟩ := hEvalEq_of_same hi1 hi2 hw1 hw2 hsi hsw
          rw [(hEvalExact i1 hi1 w1 hw1 v1).mp hE1, (hEvalExact i1 hi1 w1 hw1 v2).mp hE2]
      -- Check if `tIdx` is an `sdApEval` trace.
      by_cases hIdxEv : sdApEval ∈ tIdx 1
      · obtain ⟨idx, hidx, wIdx, hwIdx, valIdx, htIdxEq⟩ := (sd_traces_eval_iff hIdx).mp hIdxEv
        have hidx_c : idx < cnf.length := hlen.symm ▸ hidx
        have hC := (CNF.eval_eq_true_iff ..).mp hCnf (cnf[idx]'hidx_c) (List.getElem_mem hidx_c)
        rw [Clause.eval_eq_true_iff] at hC
        rcases hC with ⟨lit, hlitMem, hlitSat⟩
        obtain ⟨j, hj_len, hlitEq⟩ := List.getElem_of_mem hlitMem
        have hj : j < 3 := by rw [h3 _ (List.getElem_mem hidx_c)] at hj_len; exact hj_len
        have hlitV : lit.1 < 2 ^ r := hvars _ (List.getElem_mem hidx_c) lit hlitMem
        let bStar := blockIndexOf r blocks lit.1
        have hbStarLe : bStar ≤ k := hbl ▸ blockIndexOf_le r blocks lit.1
        let tPos : Fin (k + 1) → Trace := fun b ↦
          if b.1 = bStar ∧ lit.2 = true then sdVarTrace r lit.1 true else dummyPos b
        have htPos : ∀ b : Fin (k + 1), tPos b ∈ Δ (b.1 + 1) := fun b ↦ by
          simp only [tPos]
          split_ifs with hc
          · rcases hc with ⟨hb, hs⟩
            simp only [hs, decide_eq_true_eq] at hlitSat
            rwa [hb]
          · exact hdummyPos b
        let oTag := c.code.2.getD (j * (r + 1) + 0) 0
        refine ⟨tInit', tE0, sdVarTrace r lit.1 lit.2, sdOutMapTrace r W j 0 oTag, tPos,
          htInit', htE0, hvarMem lit.1 hlitV lit.2, houtMem j hj 0 (Nat.zero_le r), htPos,
          fun tOM tNeg hOM hNeg ↦ ?_⟩
        have hEvWit : ∃ tEv ∈ Δ (k + 1),
            (sdApOutMap ∈ tOM 1 ∧
              ((sdApLit0 ∈ tOM 1 ↔ sdApLit0 ∈ sdOutMapTrace r W j 0 oTag 1) ∧
               (sdApLit1 ∈ tOM 1 ↔ sdApLit1 ∈ sdOutMapTrace r W j 0 oTag 1) ∧
               (sdApLit2 ∈ tOM 1 ↔ sdApLit2 ∈ sdOutMapTrace r W j 0 oTag 1))) →
            sdApEval ∈ tEv 1 ∧
            (∀ n, sdApIdx ∈ tEv n ↔ sdApIdx ∈ evalT idx wIdx valIdx n) ∧
            (∀ n, sdApWire ∈ tEv n ↔ sdApWire ∈ tOM n) ∧
            (sdApSignMap ∈ tOM 1 → (sdApSign ∈ sdVarTrace r lit.1 lit.2 1 ↔ sdApVal ∈ tEv 1)) ∧
            (sdApSignMap ∉ tOM 1 →
              ((∃ n, sdApPos ∈ tOM n ∧ sdApBit ∈ sdVarTrace r lit.1 lit.2 n) ↔
                sdApVal ∈ tEv 1)) := by
          by_cases h : sdApOutMap ∈ tOM 1 ∧
              ((sdApLit0 ∈ tOM 1 ↔ sdApLit0 ∈ sdOutMapTrace r W j 0 oTag 1) ∧
               (sdApLit1 ∈ tOM 1 ↔ sdApLit1 ∈ sdOutMapTrace r W j 0 oTag 1) ∧
               (sdApLit2 ∈ tOM 1 ↔ sdApLit2 ∈ sdOutMapTrace r W j 0 oTag 1))
          · obtain ⟨j', hj', m, hm, rfl⟩ := (sd_traces_outMap_iff hOM).mp h.1
            have hjEq : j' = j := by
              have h0 := h.2.1; have h1 := h.2.2.1; have h2 := h.2.2.2
              simp only [sdOutMapTrace_at1 _ _ _ _ _ hj',
                sdOutMapTrace_at1 _ _ _ _ _ hj] at h0 h1 h2
              omega
            subst j'
            let oW := c.code.2.getD (j * (r + 1) + m) 0
            have hoLt : oW < q + c.code.1.length :=
              sd_output_lt c (by nlinarith : j * (r + 1) + m < 3 * (r + 1))
            refine ⟨evalT idx oW (sdValOf c idx oW), (hEvalExact idx hidx oW hoLt _).mpr rfl,
              fun _ ↦ ?_⟩
            have ⟨hbit_eval, hsign_eval⟩ := heval idx hidx j hj
            refine ⟨(sdEvalTrace_mem_at1 ..).1, fun n ↦ by simp [evalT, sdEvalTrace_mem_idx],
              fun n ↦ by simp [evalT, W, oW, List.getD_eq_getElem?_getD, sdEvalTrace_mem_wire,
                sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj],
              ?_, ?_⟩
            · intro hsm
              have hmr : m = r := (sdOutMapTrace_at1 _ _ _ _ _ hj).2.1.mp hsm
              subst hmr
              rw [(sdVarTrace_sign_at1 ..).2, (sdEvalTrace_mem_at1 ..).2.1,
                sdValOf_output c idx (by nlinarith), hsign_eval, hlitEq]
            · intro hnsm
              have hmlt : m < r := by
                have hmr : m ≠ r := fun h ↦ hnsm ((sdOutMapTrace_at1 _ _ _ _ _ hj).2.1.mpr h)
                omega
              rw [(sdEvalTrace_mem_at1 ..).2.1, sdValOf_output c idx (by nlinarith),
                hbit_eval m hmlt]
              simp only [hlitEq]
              constructor
              · rintro ⟨n, hpos, hbit⟩
                have hn := ((sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).2.mp hpos).2
                subst hn; simpa using ((sdVarTrace_mem_bit ..).mp hbit).2.2
              · intro htb
                exact ⟨m + 2, (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).2.mpr ⟨hmlt, rfl⟩,
                  (sdVarTrace_mem_bit ..).mpr ⟨by omega, by omega, by simpa using htb⟩⟩
          · exact ⟨dummyX, hdummyX, fun h' ↦ absurd h' h⟩
        obtain ⟨tEv, htEv, hEvSpec⟩ := hEvWit
        refine ⟨tEv, htEv, ?_⟩
        have ⟨hI, hG', hU⟩ :=
          hE123 (sdVarTrace r lit.1 lit.2) (sdOutMapTrace r W j 0 oTag) tPos tOM tNeg tEv
        have hev := ehEnv_eval k tInit tGate tE1 tE2 tIdx tBlk
          tInit' tE0 (sdVarTrace r lit.1 lit.2) (sdOutMapTrace r W j 0 oTag) tPos tOM tNeg tEv ρ
        rw [ehMatrix_eq, QFFormula.satisfies_imp]
        intro _
        refine (QFFormula.satisfies_and ..).mpr ⟨hI, (QFFormula.satisfies_and ..).mpr ⟨hG',
          (QFFormula.satisfies_and ..).mpr ⟨hU, ?_⟩⟩⟩
        rw [ehSatCheck_eq, QFFormula.satisfies_imp]
        intro _
        refine (QFFormula.satisfies_and ..).mpr ⟨?_, (QFFormula.satisfies_and ..).mpr ⟨?_,
          (QFFormula.satisfies_and ..).mpr ⟨?_, ?_⟩⟩⟩
        · simp [satisfies_sdAt1_iff, hev.2.2.2.2.2.2.2.1, (sdVarTrace_sign_at1 ..).1]
        · simp [satisfies_sdAt1_iff, hev.2.2.2.2.2.2.2.2.1,
            (sdOutMapTrace_at1 _ _ _ _ _ hj).1]
        · simp only [ehLitMatch_eq, QFFormula.satisfies_imp, QFFormula.satisfies_and,
            QFFormula.satisfies_iff, QFFormula.satisfies_neg, QFFormula.satisfies_eventually,
            QFFormula.satisfies_atom, satisfies_sdAt1_iff, satisfies_sdSameLitTag_iff,
            satisfies_sdSameIdx_iff, satisfies_sdApEq_iff, shiftEnv_apply, shiftTrace_apply,
            Nat.zero_add, hev.2.2.2.2.1, hev.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.1,
            hev.2.2.2.2.2.2.2.2.2.1, hev.2.2.2.2.2.2.2.2.2.2.1]
          rw [htIdxEq]
          exact hEvSpec
        · have hLitInB : QFFormula.satisfies
              (ehEnv k tInit tGate tE1 tE2 tIdx tBlk tInit' tE0
                (sdVarTrace r lit.1 lit.2) (sdOutMapTrace r W j 0 oTag) tPos tOM tNeg tEv ρ)
              (ehLitSatIn ehTvVar (ehTvPos k bStar) (ehTvNeg k bStar)) := by
            simp only [ehLitSatIn_eq, ehVarTrueMatch_eq, QFFormula.satisfies_or,
              QFFormula.satisfies_and, QFFormula.satisfies_neg, satisfies_sdAt1_iff,
              satisfies_sdSameBit_iff, hev.2.2.2.2.2.2.2.1,
              hev.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨bStar, by omega⟩,
              hev.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨bStar, by omega⟩,
              sdVarTrace_sign_at1]
            cases hls : lit.2
            · right
              refine ⟨by simp, ?_⟩
              rintro ⟨hnVar, hnSign, hnSame⟩
              obtain ⟨v', hv', s', hEq⟩ :=
                (sd_traces_var_iff ((hne bStar (by omega)).2 (hNeg ⟨bStar, by omega⟩))).mp hnVar
              rw [hEq] at hnSign hnSame
              have hs' : s' = true := (sdVarTrace_sign_at1 ..).2.mp hnSign
              subst hs'
              have hv'Eq : lit.1 = v' := sdVarTrace_inj_on_bit hlitV hv' hnSame
              subst hv'Eq
              simp only [hls, decide_eq_false_iff_not] at hlitSat
              exact hlitSat (hEq ▸ hNeg ⟨bStar, by omega⟩)
            · left
              have hpEq : tPos ⟨bStar, by omega⟩ = sdVarTrace r lit.1 true := by
                simp [tPos, hls]
              rw [hpEq]
              exact ⟨rfl, (sdVarTrace_sign_at1 ..).1, (sdVarTrace_sign_at1 ..).2.mpr rfl,
                fun n ↦ by simp [sdVarTrace_mem_bit]⟩
          rw [ehLitSat_eq, QFFormula.satisfies_or]
          by_cases hbLt : bStar < k
          · left
            rw [satisfies_ehBigOr]
            refine ⟨_, List.mem_map.mpr ⟨bStar, List.mem_range.mpr hbLt, rfl⟩,
              (QFFormula.satisfies_and ..).mpr ⟨?_, hLitInB⟩⟩
            refine (sdMatchesBlock_iff hev.2.2.2.2.2.2.2.1
              (by rw [hev.2.2.2.2.2.2.2.2.2.2.2.1 ⟨bStar, hbLt⟩, hBlkAll ⟨bStar, hbLt⟩])).mpr ?_
            cases hfind : (List.range blocks.length).find?
                (fun b ↦ matchesSpec r (blocks.getD b []) lit.1) with
            | none => simp only [bStar, blockIndexOf_eq, hfind] at hbLt; omega
            | some b0 =>
              have hb0_eq : bStar = b0 := by simp only [bStar, blockIndexOf_eq, hfind]
              have hp := List.find?_some hfind
              rw [← hb0_eq, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (hbl.symm ▸ hbLt), Option.getD_some] at hp
              exact hp
          · right
            have hbEqK : bStar = k := by omega
            rw [QFFormula.satisfies_and, satisfies_ehBigAnd]
            refine ⟨fun ψ hψ ↦ ?_, hbEqK ▸ hLitInB⟩
            simp only [List.mem_map, List.mem_range] at hψ
            rcases hψ with ⟨b, hb, rfl⟩
            rw [QFFormula.satisfies_neg,
              sdMatchesBlock_iff hev.2.2.2.2.2.2.2.1
                (by rw [hev.2.2.2.2.2.2.2.2.2.2.2.1 ⟨b, hb⟩, hBlkAll ⟨b, hb⟩])]
            intro hmatch
            have hbEq : bStar = b := blockIndexOf_eq_of_unique (hbl.symm ▸ hb) hmatch
              fun b' hb' hm' ↦ by
                by_contra hne'
                exact hdisj b' (hbl ▸ hb') b hb hne' lit.1 hlitV ⟨hm', hmatch⟩
            omega
      · refine ⟨tInit', tE0, hK_ne.choose, hK_ne.choose, dummyPos, htInit', htE0,
          hK_ne.choose_spec, hK_ne.choose_spec, hdummyPos,
          fun tOM tNeg _ _ ↦ ⟨dummyX, hdummyX, ?_⟩⟩
        have ⟨hI, hG', hU⟩ :=
          hE123 hK_ne.choose hK_ne.choose dummyPos tOM tNeg dummyX
        have hev := ehEnv_eval k tInit tGate tE1 tE2 tIdx tBlk tInit' tE0 hK_ne.choose hK_ne.choose
          dummyPos tOM tNeg dummyX ρ
        rw [ehMatrix_eq, QFFormula.satisfies_imp]
        intro _
        refine (QFFormula.satisfies_and ..).mpr ⟨hI, (QFFormula.satisfies_and ..).mpr ⟨hG',
          (QFFormula.satisfies_and ..).mpr ⟨hU, ?_⟩⟩⟩
        rw [ehSatCheck_eq, QFFormula.satisfies_imp]
        intro hcontra
        simp only [satisfies_sdAt1_iff, hev.2.2.2.2.1] at hcontra
        exact absurd hcontra hIdxEv
    · refine ⟨dummyX, dummyX, hK_ne.choose, hK_ne.choose, dummyPos, hdummyX, hdummyX,
        hK_ne.choose_spec, hK_ne.choose_spec, hdummyPos,
        fun tOM tNeg _ _ ↦ ⟨dummyX, hdummyX, ?_⟩⟩
      have hev := ehEnv_eval k tInit tGate tE1 tE2 tIdx tBlk dummyX dummyX hK_ne.choose hK_ne.choose
        dummyPos tOM tNeg dummyX ρ
      rw [ehMatrix_eq, QFFormula.satisfies_imp]
      intro hpre
      exfalso
      apply hBlkAll
      intro b
      rw [satisfies_ehBigAnd] at hpre
      have hb := hpre (ehIsBlockTrace b.1 (ehTvBlk b.1))
        (List.mem_map.mpr ⟨b.1, List.mem_range.mpr b.2, rfl⟩)
      simp only [ehIsBlockTrace_eq, QFFormula.satisfies_and, satisfies_sdAt1_iff,
        satisfies_ehNextN, QFFormula.satisfies_atom, shiftEnv_apply, shiftTrace_apply,
        Nat.zero_add, hev.2.2.2.2.2.2.2.2.2.2.2.1 b] at hb
      exact (hBlkUnique b (tBlk b) (hBlk b)).mp hb

end Papers.arxiv_2601_12361
