module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Rosenkrantz, Madhav V. Marathe,
   Zirou Qiu, S. S. Ravi, Richard E. Stearns, "On Some Fundamental Problems for Multi-Agent
   Systems Over Multilayer Networks", arXiv:2503.12684, https://arxiv.org/abs/2503.12684.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12684.EncodedMSyDS
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Logics.Propositional.CNF.Compact
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Complexity of the MSyDS Inequivalence Problem

Formalizes Section 4 (`complexity.tex`) of Rosenkrantz–Marathe–Qiu–Ravi–Stearns
(`arXiv:2503.12684`):

* `Papers.arxiv_2503_12684.IsStarPlusIsolated`: graph property characterizing a star graph plus a
  (possibly empty) set of isolated nodes.
* `Papers.arxiv_2503_12684.IsRestrictedThresholdOrPair`: conditions (i)–(v) of Theorem 4.1
  (threshold local functions, identical multilayer graphs, each layer a star plus isolated nodes,
  `OR` master functions, and the two systems differing only in the threshold of one node in one
  layer).
* `Papers.arxiv_2503_12684.restrictedThresholdOrInequiv_npComplete`: **Theorem 4.1**
  (`thm:inequiv_NPcomplete`) — the MSyDS inequivalence problem is `NP`-complete even when
  restricted to instances satisfying conditions (i)–(v).
* `Papers.arxiv_2503_12684.thresholdOrInequiv_npComplete`: `NP`-completeness of the general
  threshold/`OR` MSyDS inequivalence problem.
-/

public section

namespace Papers.arxiv_2503_12684

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Problem definitions and Theorem 4.1 structural restrictions -/

/-- A graph on `Fin n` is a star graph plus a (possibly empty) set of isolated nodes iff there is a
center node incident to every edge of the graph (`complexity.tex:13-14`). -/
def IsStarPlusIsolated {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ center : Fin n, ∀ u v : Fin n, G.Adj u v → u = center ∨ v = center

/-- Characterization of `IsStarPlusIsolated` for cross-module use. -/
theorem isStarPlusIsolated_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsStarPlusIsolated G ↔
      ∃ center : Fin n, ∀ u v : Fin n, G.Adj u v → u = center ∨ v = center := by
  rfl

/-- Conditions (i)–(v) of Theorem 4.1 on a `ThresholdPairInstance` (`complexity.tex:11-16`):
(i) all local functions are threshold functions and (iv) all master functions are `OR` (fixed by
`toOrMSyDS₀` / `toOrMSyDS₁`), (ii) the two multilayer networks are identical, (iii) every layer is
a star plus isolated nodes, and (v) the two systems differ in the threshold of exactly one node in
one layer. -/
def IsRestrictedThresholdOrPair (x : ThresholdPairInstance) : Prop :=
  ∃ (hLen : x.layers₀.length = x.layers₁.length)
    (l₀ : Fin x.layers₀.length) (v₀ : Fin x.numNodes),
    (∀ l : Fin x.layers₀.length,
      (x.layers₀[l.val]).toGraph x.numNodes =
        (x.layers₁[l.val]'(hLen ▸ l.isLt)).toGraph x.numNodes) ∧
    (∀ l : Fin x.layers₀.length,
      IsStarPlusIsolated ((x.layers₀[l.val]).toGraph x.numNodes)) ∧
    (∀ (l : Fin x.layers₀.length) (v : Fin x.numNodes),
      (l ≠ l₀ ∨ v ≠ v₀) →
        (x.layers₀[l.val]).thresholdOf v.val =
          (x.layers₁[l.val]'(hLen ▸ l.isLt)).thresholdOf v.val) ∧
    (x.layers₀[l₀.val]).thresholdOf v₀.val ≠
      (x.layers₁[l₀.val]'(hLen ▸ l₀.isLt)).thresholdOf v₀.val

/-- The threshold/`OR` MSyDS inequivalence problem (`complexity.tex:9-17`). -/
def ThresholdOrInequiv : Set ThresholdPairInstance :=
  {x | ¬x.toOrMSyDS₀.Equivalent x.toOrMSyDS₁}

/-- The threshold/`OR` MSyDS inequivalence problem restricted to instances satisfying conditions
(i)–(v) of Theorem 4.1 (`complexity.tex:9-17`). -/
def RestrictedThresholdOrInequiv : Set (Subtype IsRestrictedThresholdOrPair) :=
  {x | ¬x.1.toOrMSyDS₀.Equivalent x.1.toOrMSyDS₁}

/-! ### Membership in NP -/

/-- Polynomial-time verifier for threshold/`OR` MSyDS inequivalence: checks whether the certificate
bitmask `w` produces different successor states at some node `v < x.numNodes`. -/
def thresholdOrInequivVerifier (p : ThresholdPairInstance × List Bool) : Bool :=
  (List.range p.1.numNodes).any fun v ↦
    !decide (evalThresholdOrNode p.1.numNodes p.1.layers₀ p.2 v =
      evalThresholdOrNode p.1.numNodes p.1.layers₁ p.2 v)

/-- `thresholdOrInequivVerifier` is computable in polynomial time. -/
theorem computableInPolyTime_thresholdOrInequivVerifier :
    ComputableInPolyTime thresholdOrInequivVerifier
      (encPair encThresholdPair encBits) encBool := by
  unfold thresholdOrInequivVerifier
  have hn : ComputableInPolyTime (fun p : ThresholdPairInstance × List Bool ↦ p.1.numNodes)
      (encPair encThresholdPair encBits) encUnary :=
    encThresholdPair_numNodes_polyTime (fst encThresholdPair encBits)
  have hrange : ComputableInPolyTime
      (fun p : ThresholdPairInstance × List Bool ↦ List.range p.1.numNodes)
      (encPair encThresholdPair encBits) (encList encUnary) :=
    range.comp hn
  have hbase := fst (encPair encThresholdPair encBits) encUnary
  have hinst : ComputableInPolyTime
      (fun q : (ThresholdPairInstance × List Bool) × ℕ ↦ q.1.1)
      (encPair (encPair encThresholdPair encBits) encUnary) encThresholdPair :=
    (fst encThresholdPair encBits).comp hbase
  have hmask : ComputableInPolyTime
      (fun q : (ThresholdPairInstance × List Bool) × ℕ ↦ q.1.2)
      (encPair (encPair encThresholdPair encBits) encUnary) encBits :=
    (snd encThresholdPair encBits).comp hbase
  have hv : ComputableInPolyTime
      (fun q : (ThresholdPairInstance × List Bool) × ℕ ↦ q.2)
      (encPair (encPair encThresholdPair encBits) encUnary) encUnary :=
    snd (encPair encThresholdPair encBits) encUnary
  have heval0 := computableInPolyTime_evalThresholdOrNode
    (encThresholdPair_numNodes_polyTime hinst)
    (encThresholdPair_layers₀_polyTime hinst) hmask hv
  have heval1 := computableInPolyTime_evalThresholdOrNode
    (encThresholdPair_numNodes_polyTime hinst)
    (encThresholdPair_layers₁_polyTime hinst) hmask hv
  exact anyWithInput hrange (bool_not.comp (decide_eq' heval0 heval1))

/-- `thresholdOrInequivVerifier` verifies `ThresholdOrInequiv` with certificate length
`Polynomial.X`. -/
theorem isVerifier_thresholdOrInequiv :
    IsVerifier encThresholdPair Polynomial.X thresholdOrInequivVerifier ThresholdOrInequiv := by
  refine IsVerifier.of_padding ?_ ?_
  · intro x w _ hacc
    unfold thresholdOrInequivVerifier at hacc
    rw [List.any_eq_true] at hacc
    rcases hacc with ⟨v, hv_mem, hne⟩
    have hv_lt : v < x.numNodes := List.mem_range.mp hv_mem
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne
    intro heq
    have hstep := congrFun ((MSyDS.equivalent_iff_step_eq _ _).mp heq (maskToConfig x.numNodes w))
      ⟨v, hv_lt⟩
    rw [ThresholdPairInstance.toOrMSyDS₀_eq, ThresholdPairInstance.toOrMSyDS₁_eq,
      ← evalThresholdOrNode_eq_step, ← evalThresholdOrNode_eq_step] at hstep
    exact hne hstep
  · intro x hne
    have hex : ∃ C : Config (Fin x.numNodes), x.toOrMSyDS₀.step C ≠ x.toOrMSyDS₁.step C := by
      by_contra hall
      push Not at hall
      exact hne ((MSyDS.equivalent_iff_step_eq _ _).mpr hall)
    rcases hex with ⟨C, hC⟩
    have hexv : ∃ v : Fin x.numNodes, x.toOrMSyDS₀.step C v ≠ x.toOrMSyDS₁.step C v := by
      by_contra hall
      push Not at hall
      exact hC (funext hall)
    rcases hexv with ⟨v, hv⟩
    refine ⟨configToMask x.numNodes C, ?_, fun k ↦ ?_⟩
    · simp only [configToMask_length, Polynomial.eval_X]
      exact numNodes_le_length_encThresholdPair x
    · unfold thresholdOrInequivVerifier
      rw [List.any_eq_true]
      refine ⟨v.val, List.mem_range.mpr v.isLt, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      rw [evalThresholdOrNode_eq_step, evalThresholdOrNode_eq_step,
        maskToConfig_configToMask_append, ← ThresholdPairInstance.toOrMSyDS₀_eq,
        ← ThresholdPairInstance.toOrMSyDS₁_eq]
      exact hv

/-- The threshold/`OR` MSyDS inequivalence problem belongs to `NP`. -/
theorem thresholdOrInequiv_mem_NP :
    ThresholdOrInequiv ∈ NP encThresholdPair :=
  ⟨Polynomial.X, thresholdOrInequivVerifier,
    computableInPolyTime_thresholdOrInequivVerifier, isVerifier_thresholdOrInequiv⟩

/-- The restricted threshold/`OR` MSyDS inequivalence problem belongs to `NP`. -/
theorem restrictedThresholdOrInequiv_mem_NP :
    RestrictedThresholdOrInequiv ∈
      NP (encSubtype encThresholdPair IsRestrictedThresholdOrPair) := by
  let encSub := encSubtype encThresholdPair IsRestrictedThresholdOrPair
  refine ⟨Polynomial.X, fun p ↦ thresholdOrInequivVerifier (p.1.1, p.2), ?_, ?_⟩
  · have hval : ComputableInPolyTime
        (Subtype.val : Subtype IsRestrictedThresholdOrPair → ThresholdPairInstance)
        encSub encThresholdPair :=
      ComputableInPolyTime.of_eq fun x ↦ (encSubtype_apply _ _ x).symm
    have hpair : ComputableInPolyTime
        (fun p : Subtype IsRestrictedThresholdOrPair × List Bool ↦ (p.1.1, p.2))
        (encPair encSub encBits) (encPair encThresholdPair encBits) :=
      (hval.comp (fst encSub encBits)).prod (snd encSub encBits)
    exact computableInPolyTime_thresholdOrInequivVerifier.comp hpair
  · intro x
    have hlen : (encSub x).length = (encThresholdPair x.1).length := by
      rw [encSubtype_apply]
    have hv := isVerifier_thresholdOrInequiv x.1
    rw [hlen]
    exact hv

/-! ### Polynomial-time reduction from 3SAT (proof of Theorem 4.1) -/

/-- Deduplicated list of complement-literal node indices (`2*v + 2` for positive literal `x_v`,
`2*v + 1` for negative literal `¬x_v`) for a clause `c` (`complexity.tex:49-53`). -/
def clauseComplementNodes (c : Clause ℕ) : List ℕ :=
  (c.map fun lit ↦ if lit.2 then 2 * lit.1 + 2 else 2 * lit.1 + 1).eraseDupsBy
    fun a b ↦ decide (a = b)

/-- Build the pair of threshold/`OR` MSyDSs `(S, S')` on `2*n + 1` nodes from a compactified CNF
formula `ψ` (`complexity.tex:31-61`). Node `0` is the center `w`; node `2*i + 1` is `y_i`
(literal `x_i`); node `2*i + 2` is `z_i` (literal `¬x_i`). -/
def buildMSyDSFromCompact (n : ℕ) (ψ : CNF ℕ) : ThresholdPairInstance :=
  let g1Edges : List (ℕ × ℕ) := (List.range (2 * n)).map fun k ↦ (0, k + 1)
  let g2Layers : List ThresholdLayerSpec :=
    (List.range n).map fun i ↦ ⟨[(0, 2 * i + 1), (0, 2 * i + 2)], [2]⟩
  let g3Layers : List ThresholdLayerSpec :=
    ψ.map fun c ↦
      let nodes := clauseComplementNodes c
      ⟨nodes.map fun u ↦ (0, u), [nodes.length]⟩
  ⟨2 * n + 1,
    ⟨g1Edges, [n]⟩ :: (g2Layers ++ g3Layers),
    ⟨g1Edges, [n + 1]⟩ :: (g2Layers ++ g3Layers)⟩

/-- Polynomial-time reduction from `ThreeSAT` to `ThresholdOrInequiv` (`complexity.tex:28-61`).
For formulas whose clauses all have length at most 3, applies `buildMSyDSFromCompact` to
`φ.compact` with `n = max 2 φ.vars.length`; otherwise outputs the unsatisfiable formula `[[]]`'s
equivalent restricted instance. -/
def threeSATToMSyDS (φ : CNF ℕ) : ThresholdPairInstance :=
  if φ.all fun c ↦ decide (c.length ≤ 3) then
    buildMSyDSFromCompact (max 2 φ.vars.length) φ.compact
  else
    buildMSyDSFromCompact 2 [[]]

/-! ### Structural properties (i)–(v) of `buildMSyDSFromCompact` -/

private theorem isStarPlusIsolated_centerZero {n : ℕ} (hn : 0 < n) (edges : List (ℕ × ℕ))
    (h0 : ∀ e ∈ edges, e.1 = 0) :
    IsStarPlusIsolated (edgeListToGraph n edges) := by
  refine ⟨⟨0, hn⟩, fun u v hadj ↦ ?_⟩
  rw [edgeListToGraph_adj] at hadj
  rcases hadj with ⟨_, huv | hvu⟩
  · exact Or.inl (Fin.ext (h0 (u.val, v.val) huv))
  · exact Or.inr (Fin.ext (h0 (v.val, u.val) hvu))

/-- Every instance produced by `buildMSyDSFromCompact` satisfies conditions (i)–(v) of Theorem 4.1.
-/
theorem buildMSyDSFromCompact_isRestricted (n : ℕ) (ψ : CNF ℕ) :
    IsRestrictedThresholdOrPair (buildMSyDSFromCompact n ψ) := by
  unfold IsRestrictedThresholdOrPair buildMSyDSFromCompact
  dsimp only
  have hlen :
      (ThresholdLayerSpec.mk ((List.range (2 * n)).map fun k ↦ (0, k + 1)) [n] ::
        (((List.range n).map fun i ↦ ThresholdLayerSpec.mk [(0, 2 * i + 1), (0, 2 * i + 2)] [2]) ++
          ψ.map fun c ↦ ThresholdLayerSpec.mk ((clauseComplementNodes c).map fun u ↦ (0, u))
            [(clauseComplementNodes c).length])).length =
      (ThresholdLayerSpec.mk ((List.range (2 * n)).map fun k ↦ (0, k + 1)) [n + 1] ::
        (((List.range n).map fun i ↦ ThresholdLayerSpec.mk [(0, 2 * i + 1), (0, 2 * i + 2)] [2]) ++
          ψ.map fun c ↦ ThresholdLayerSpec.mk ((clauseComplementNodes c).map fun u ↦ (0, u))
            [(clauseComplementNodes c).length])).length := by
    simp
  refine ⟨hlen, ⟨0, by simp⟩, ⟨0, by omega⟩, ?_, ?_, ?_, ?_⟩
  · intro ⟨lv, hlv⟩
    cases lv with
    | zero =>
      simp only [List.getElem_cons_zero, ThresholdLayerSpec.toGraph_eq]
    | succ k => rfl
  · intro ⟨lv, hlv⟩
    cases lv with
    | zero =>
      simp only [List.getElem_cons_zero, ThresholdLayerSpec.toGraph_eq]
      apply isStarPlusIsolated_centerZero (by omega)
      intro e he
      rcases List.mem_map.mp he with ⟨k, _, rfl⟩
      rfl
    | succ k =>
      simp only [List.getElem_cons_succ, ThresholdLayerSpec.toGraph_eq]
      apply isStarPlusIsolated_centerZero (by omega)
      intro e he
      have hmem : (((List.range n).map fun i ↦
            (⟨[(0, 2 * i + 1), (0, 2 * i + 2)], [2]⟩ : ThresholdLayerSpec)) ++
          ψ.map fun c ↦ ⟨(clauseComplementNodes c).map fun u ↦ (0, u),
            [(clauseComplementNodes c).length]⟩)[k]'(by
          simp only [List.length_cons] at hlv; omega) ∈
          (((List.range n).map fun i ↦
            (⟨[(0, 2 * i + 1), (0, 2 * i + 2)], [2]⟩ : ThresholdLayerSpec)) ++
          ψ.map fun c ↦ ⟨(clauseComplementNodes c).map fun u ↦ (0, u),
            [(clauseComplementNodes c).length]⟩) :=
        List.getElem_mem _
      rw [List.mem_append] at hmem
      rcases hmem with h2 | h3
      · rcases List.mem_map.mp h2 with ⟨i, _, hi⟩
        rw [← hi] at he
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl <;> rfl
      · rcases List.mem_map.mp h3 with ⟨c, _, hc⟩
        rw [← hc] at he
        rcases List.mem_map.mp he with ⟨u, _, rfl⟩
        rfl
  · intro ⟨lv, hlv⟩ ⟨vv, hvv⟩ hor
    cases lv with
    | zero =>
      have hv0 : vv ≠ 0 := by
        rcases hor with hne | hne
        · exact absurd rfl hne
        · exact fun h ↦ hne (Fin.ext h)
      cases vv with
      | zero => exact absurd rfl hv0
      | succ m =>
        simp [ThresholdLayerSpec.thresholdOf_eq]
    | succ k => rfl
  · simp [ThresholdLayerSpec.thresholdOf_eq]

/-- Every output of `threeSATToMSyDS` satisfies conditions (i)–(v) of Theorem 4.1. -/
theorem threeSATToMSyDS_isRestricted (φ : CNF ℕ) :
    IsRestrictedThresholdOrPair (threeSATToMSyDS φ) := by
  unfold threeSATToMSyDS
  split <;> exact buildMSyDSFromCompact_isRestricted _ _

/-! ### Correctness of `buildMSyDSFromCompact` -/

private theorem closedNbr_centerZero_of_edges (m : ℕ) (hm : 0 < m) (edges : List (ℕ × ℕ))
    (h0 : ∀ e ∈ edges, e.1 = 0) :
    closedNbr (edgeListToGraph m edges) ⟨0, hm⟩ =
      Finset.univ.filter fun u : Fin m ↦ u.val = 0 ∨ (0, u.val) ∈ edges := by
  ext u
  rw [mem_closedNbr, edgeListToGraph_adj, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Fin.ext_iff]
  constructor
  · rintro (hu | ⟨hne, hmem | hmem⟩)
    · exact Or.inl hu
    · exact Or.inr hmem
    · have hu0 : u.val = 0 := h0 (u.val, 0) hmem
      exact Or.inl hu0
  · rintro (hu | hmem)
    · exact Or.inl hu
    · by_cases hu0 : u.val = 0
      · exact Or.inl hu0
      · exact Or.inr ⟨fun h ↦ hu0 (congrArg Fin.val h).symm, Or.inl hmem⟩

private theorem card_closedNbr_star_true (m : ℕ) (hm : 0 < m) (nodes : List ℕ)
    (hnd : nodes.Nodup) (hpos : ∀ u ∈ nodes, 0 < u ∧ u < m)
    (C : Config (Fin m)) (hCw : C ⟨0, hm⟩ = false) :
    closedNbrCount (edgeListToGraph m (nodes.map fun u ↦ (0, u))) C ⟨0, hm⟩ =
      nodes.countP fun u ↦ if h : u < m then C ⟨u, h⟩ else false := by
  rw [closedNbrCount_eq_card_filter, closedNbr_centerZero_of_edges m hm _
    (fun e he ↦ by rcases List.mem_map.mp he with ⟨u, _, rfl⟩; rfl), Finset.filter_filter]
  have hgen : ∀ (l : List ℕ), l.Nodup → (∀ u ∈ l, 0 < u ∧ u < m) →
      (Finset.univ.filter fun u : Fin m ↦
        (u.val = 0 ∨ (0, u.val) ∈ l.map fun k ↦ (0, k)) ∧ C u = true).card =
        l.countP fun u ↦ if h : u < m then C ⟨u, h⟩ else false := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp only [List.map_nil, List.mem_nil_iff, or_false, List.countP_nil]
      apply Finset.card_eq_zero.mpr
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hu0, hCu⟩
      have : u = ⟨0, hm⟩ := Fin.ext hu0
      rw [this, hCw] at hCu
      exact Bool.noConfusion hCu
    | cons a as ih =>
      intro hnd' hpos'
      rw [List.nodup_cons] at hnd'
      have ha_lt : a < m := (hpos' a (List.mem_cons_self ..)).2
      have ha_pos : 0 < a := (hpos' a (List.mem_cons_self ..)).1
      let af : Fin m := ⟨a, ha_lt⟩
      let S_as := Finset.univ.filter fun u : Fin m ↦
        (u.val = 0 ∨ (0, u.val) ∈ as.map fun k ↦ (0, k)) ∧ C u = true
      have haf_not : af ∉ S_as := by
        simp only [S_as, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
          Prod.mk.injEq, true_and, exists_eq_right, af]
        rintro ⟨h0 | hmem, _⟩
        · omega
        · exact hnd'.1 hmem
      have hset : (Finset.univ.filter fun u : Fin m ↦
          (u.val = 0 ∨ (0, u.val) ∈ (a :: as).map fun k ↦ (0, k)) ∧ C u = true) =
          if C af = true then insert af S_as else S_as := by
        ext u
        cases hCa : C af
        · simp only [Bool.false_eq_true, ↓reduceIte, S_as, Finset.mem_filter, Finset.mem_univ,
            true_and, List.map_cons, List.mem_cons, Prod.mk.injEq, true_and]
          constructor
          · rintro ⟨h0 | rfl | hmem, hCu⟩
            · exact ⟨Or.inl h0, hCu⟩
            · have : u = af := Fin.ext rfl
              rw [this, hCa] at hCu; exact Bool.noConfusion hCu
            · exact ⟨Or.inr hmem, hCu⟩
          · rintro ⟨h0 | hmem, hCu⟩
            · exact ⟨Or.inl h0, hCu⟩
            · exact ⟨Or.inr (Or.inr hmem), hCu⟩
        · simp only [↓reduceIte, S_as, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and, List.map_cons, List.mem_cons, Prod.mk.injEq, true_and, Fin.ext_iff, af]
          constructor
          · rintro ⟨h0 | heq | hmem, hCu⟩
            · exact Or.inr ⟨Or.inl h0, hCu⟩
            · exact Or.inl heq
            · exact Or.inr ⟨Or.inr hmem, hCu⟩
          · rintro (heq | ⟨h0 | hmem, hCu⟩)
            · have heq' : u = af := Fin.ext heq
              exact ⟨Or.inr (Or.inl heq), heq'.symm ▸ hCa⟩
            · exact ⟨Or.inl h0, hCu⟩
            · exact ⟨Or.inr (Or.inr hmem), hCu⟩
      rw [hset, List.countP_cons, ← ih hnd'.2 (fun u hu ↦ hpos' u (List.mem_cons_of_mem a hu))]
      cases hCa : C af
      · have hCa' : C ⟨a, ha_lt⟩ = false := hCa
        simp only [Bool.false_eq_true, ↓reduceIte, ha_lt, ↓reduceDIte, S_as, hCa', Nat.add_zero]
      · have hCa' : C ⟨a, ha_lt⟩ = true := hCa
        simp only [↓reduceIte, Finset.card_insert_of_notMem haf_not, ha_lt, ↓reduceDIte, S_as, hCa']
  exact hgen nodes hnd hpos

private theorem nodup_clauseComplementNodes (c : Clause ℕ) :
    (clauseComplementNodes c).Nodup :=
  List.nodup_eraseDupsBy_eq _

private theorem mem_clauseComplementNodes_iff (c : Clause ℕ) (u : ℕ) :
    u ∈ clauseComplementNodes c ↔
      ∃ lit ∈ c, u = if lit.2 then 2 * lit.1 + 2 else 2 * lit.1 + 1 := by
  unfold clauseComplementNodes
  rw [List.mem_eraseDupsBy_eq, List.mem_map]
  exact ⟨fun ⟨lit, hlit, heq⟩ ↦ ⟨lit, hlit, heq.symm⟩, fun ⟨lit, hlit, heq⟩ ↦ ⟨lit, hlit, heq.symm⟩⟩

private theorem buildMSyDSFromCompact_inequiv_iff (n : ℕ) (hn : 2 ≤ n) (ψ : CNF ℕ)
    (hvars : ∀ c ∈ ψ, ∀ lit ∈ c, lit.1 < n) :
    ¬(buildMSyDSFromCompact n ψ).toOrMSyDS₀.Equivalent (buildMSyDSFromCompact n ψ).toOrMSyDS₁ ↔
      ψ.Satisfiable := by
  let x := buildMSyDSFromCompact n ψ
  let w : Fin (2 * n + 1) := ⟨0, by omega⟩
  have hG1_nbr : closedNbr
      (edgeListToGraph (2 * n + 1) ((List.range (2 * n)).map fun k ↦ (0, k + 1))) w =
      Finset.univ := by
    rw [closedNbr_centerZero_of_edges (2 * n + 1) (by omega) _
      (fun e he ↦ by rcases List.mem_map.mp he with ⟨k, _, rfl⟩; rfl)]
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, List.mem_map,
      List.mem_range, Prod.mk.injEq, true_and]
    by_cases hu0 : u.val = 0
    · exact Or.inl hu0
    · exact Or.inr ⟨u.val - 1, by omega, by omega⟩
  have hG1_cnt : ∀ C : Config (Fin (2 * n + 1)),
      closedNbrCount
        (edgeListToGraph (2 * n + 1) ((List.range (2 * n)).map fun k ↦ (0, k + 1))) C w =
        hammingWeight C := by
    intro C
    rw [closedNbrCount_eq_card_filter, hG1_nbr, hammingWeight_eq_card_filter]
  have hG2_cnt : ∀ (i : ℕ) (hi : i < n) (C : Config (Fin (2 * n + 1))),
      closedNbrCount (edgeListToGraph (2 * n + 1) [(0, 2 * i + 1), (0, 2 * i + 2)]) C w =
        (if C w = true then 1 else 0) +
        (if C ⟨2 * i + 1, by omega⟩ = true then 1 else 0) +
        (if C ⟨2 * i + 2, by omega⟩ = true then 1 else 0) := by
    intro i hi C
    have h0_2 : ∀ e ∈ ([(0, 2 * i + 1), (0, 2 * i + 2)] : List (ℕ × ℕ)), e.1 = 0 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · rcases List.mem_singleton.mp he with rfl; rfl
    rw [closedNbrCount_eq_card_filter, closedNbr_centerZero_of_edges (2 * n + 1) (by omega) _ h0_2]
    let y : Fin (2 * n + 1) := ⟨2 * i + 1, by omega⟩
    let z : Fin (2 * n + 1) := ⟨2 * i + 2, by omega⟩
    have hset : (Finset.univ.filter fun u : Fin (2 * n + 1) ↦
        u.val = 0 ∨ (0, u.val) ∈ ([(0, 2 * i + 1), (0, 2 * i + 2)] : List (ℕ × ℕ))) =
        {w, y, z} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, List.mem_nil_iff,
        or_false, Prod.mk.injEq, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        w, y, z]
    have hwy : w ≠ y := fun h ↦ by have := congrArg Fin.val h; dsimp [w, y] at this; omega
    have hwz : w ≠ z := fun h ↦ by have := congrArg Fin.val h; dsimp [w, z] at this; omega
    have hyz : y ≠ z := fun h ↦ by have := congrArg Fin.val h; dsimp [y, z] at this; omega
    rw [hset]
    cases hCw : C w <;> cases hCy : C y <;> cases hCz : C z <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hCw, hCy, hCz, hwy, hwz, hyz]
  have hhw_decomp : ∀ C : Config (Fin (2 * n + 1)),
      hammingWeight C = (if C w = true then 1 else 0) +
        ∑ i : Fin n, ((if C ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0) +
          (if C ⟨2 * i.val + 2, by omega⟩ = true then 1 else 0)) := by
    intro C
    have hbij : hammingWeight C =
        (if C w = true then 1 else 0) +
        ((Finset.univ : Finset (Fin n × Fin 2)).filter
          fun p ↦ C ⟨2 * p.1.val + 1 + p.2.val, by omega⟩ = true).card := by
      rw [hammingWeight_eq_card_filter]
      let S := (Finset.univ : Finset (Fin (2 * n + 1))).filter fun u ↦ C u = true
      have hsplit : S = (if C w = true then {w} else ∅) ∪
          (Finset.univ.filter fun u : Fin (2 * n + 1) ↦ u ≠ w ∧ C u = true) := by
        ext u
        by_cases hu : u = w
        · subst hu; cases hCw : C w <;> simp [S, hCw]
        · cases hCw : C w <;> simp [S, hu]
      have hdisj : Disjoint (if C w = true then ({w} : Finset (Fin (2 * n + 1))) else ∅)
          (Finset.univ.filter fun u : Fin (2 * n + 1) ↦ u ≠ w ∧ C u = true) := by
        split <;> simp [Finset.disjoint_singleton_left]
      have hpos_card : (Finset.univ.filter fun u : Fin (2 * n + 1) ↦ u ≠ w ∧ C u = true).card =
          ((Finset.univ : Finset (Fin n × Fin 2)).filter
            fun p ↦ C ⟨2 * p.1.val + 1 + p.2.val, by omega⟩ = true).card := by
        refine Finset.card_bij
          (fun u hu ↦
            have hne : u.val ≠ 0 := fun h ↦ (Finset.mem_filter.mp hu).2.1 (Fin.ext h)
            (⟨(u.val - 1) / 2, by omega⟩, ⟨(u.val - 1) % 2, Nat.mod_lt _ (by omega)⟩))
          ?_ ?_ ?_
        · intro u hu
          have hu' := (Finset.mem_filter.mp hu).2
          have hne : u.val ≠ 0 := fun h ↦ hu'.1 (Fin.ext h)
          have hlt_u : 2 * ((u.val - 1) / 2) + 1 + (u.val - 1) % 2 < 2 * n + 1 := by
            have := u.isLt; omega
          have heq : (⟨2 * ((u.val - 1) / 2) + 1 + (u.val - 1) % 2, hlt_u⟩ : Fin (2 * n + 1)) = u :=
            Fin.ext (by dsimp; omega)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]
          exact hu'.2
        · intro u₁ hu₁ u₂ hu₂ heq
          have hne₁ : u₁.val ≠ 0 := fun h ↦ (Finset.mem_filter.mp hu₁).2.1 (Fin.ext h)
          have hne₂ : u₂.val ≠ 0 := fun h ↦ (Finset.mem_filter.mp hu₂).2.1 (Fin.ext h)
          have h1 := congrArg (fun p : Fin n × Fin 2 ↦ p.1.val) heq
          have h2 := congrArg (fun p : Fin n × Fin 2 ↦ p.2.val) heq
          dsimp only at h1 h2
          exact Fin.ext (by omega)
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          let u : Fin (2 * n + 1) := ⟨2 * p.1.val + 1 + p.2.val, by omega⟩
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ?_, hp'⟩, ?_⟩
          · have := congrArg Fin.val h; dsimp [u, w] at this; omega
          · ext <;> dsimp [u] <;> omega
      have hcard_w : (if C w = true then ({w} : Finset (Fin (2 * n + 1))) else ∅).card =
          if C w = true then 1 else 0 := by split <;> simp
      change S.card = _
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_w, hpos_card]
    rw [hbij]
    congr 1
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
    rfl
  constructor
  · -- Backward: inequivalence → satisfiability
    intro hineq
    have hex : ∃ C : Config (Fin (2 * n + 1)), x.toOrMSyDS₀.step C ≠ x.toOrMSyDS₁.step C := by
      by_contra h; push Not at h; exact hineq ((MSyDS.equivalent_iff_step_eq _ _).mpr h)
    rcases hex with ⟨C, hC⟩
    have hexv : ∃ v : Fin (2 * n + 1), x.toOrMSyDS₀.step C v ≠ x.toOrMSyDS₁.step C v := by
      by_contra h; push Not at h; exact hC (funext h)
    rcases hexv with ⟨v, hv⟩
    have hrest := buildMSyDSFromCompact_isRestricted n ψ
    -- First show `v = w`, layer 0 fires in S₀ and fails in S₁, and all layers > 0 fail.
    have hstep0 : ∀ u : Fin (2 * n + 1), x.toOrMSyDS₀.step C u = true ↔
        thresholdFn ((x.layers₀[0]'(by simp [x, buildMSyDSFromCompact])).toGraph (2 * n + 1)) u
          ((x.layers₀[0]'(by simp [x, buildMSyDSFromCompact])).thresholdOf u.val) C = true ∨
        ∃ l : Fin x.layers₀.length, 0 < l.val ∧
          thresholdFn ((x.layers₀[l.val]).toGraph (2 * n + 1)) u
            ((x.layers₀[l.val]).thresholdOf u.val) C = true := by
      intro u
      rw [ThresholdPairInstance.toOrMSyDS₀_eq]
      change (toThresholdMSyDS (2 * n + 1) x.layers₀ (fun _ ↦ orMaster _)).step C u = true ↔ _
      rw [toThresholdMSyDS_step, orMaster_eq_true_iff]
      constructor
      · rintro ⟨l, hl⟩
        by_cases hl0 : l.val = 0
        · left; simpa [hl0] using hl
        · right; exact ⟨l, by omega, hl⟩
      · rintro (h0 | ⟨l, _, hl⟩)
        · exact ⟨⟨0, by simp [x, buildMSyDSFromCompact]⟩, h0⟩
        · exact ⟨l, hl⟩
    have hstep1 : ∀ u : Fin (2 * n + 1), x.toOrMSyDS₁.step C u = true ↔
        thresholdFn ((x.layers₁[0]'(by simp [x, buildMSyDSFromCompact])).toGraph (2 * n + 1)) u
          ((x.layers₁[0]'(by simp [x, buildMSyDSFromCompact])).thresholdOf u.val) C = true ∨
        ∃ l : Fin x.layers₀.length, 0 < l.val ∧
          thresholdFn ((x.layers₀[l.val]).toGraph (2 * n + 1)) u
            ((x.layers₀[l.val]).thresholdOf u.val) C = true := by
      intro u
      rw [ThresholdPairInstance.toOrMSyDS₁_eq]
      change (toThresholdMSyDS (2 * n + 1) x.layers₁ (fun _ ↦ orMaster _)).step C u = true ↔ _
      rw [toThresholdMSyDS_step, orMaster_eq_true_iff]
      have hlen : x.layers₀.length = x.layers₁.length := by simp [x, buildMSyDSFromCompact]
      constructor
      · rintro ⟨⟨lv, hlv⟩, hl⟩
        cases lv with
        | zero => exact Or.inl hl
        | succ k =>
          right
          refine ⟨⟨k + 1, by omega⟩, Nat.succ_pos k, ?_⟩
          have h0eq : x.layers₀[k + 1]'(by omega) = x.layers₁[k + 1]'(by omega) := by
            simp only [x, buildMSyDSFromCompact, List.getElem_cons_succ]
          simpa only [h0eq] using hl
      · rintro (h0 | ⟨⟨lv, hlv⟩, hlpos, hl⟩)
        · exact ⟨⟨0, by simp [x, buildMSyDSFromCompact]⟩, h0⟩
        · cases lv with
          | zero => simp at hlpos
          | succ k =>
            refine ⟨⟨k + 1, by omega⟩, ?_⟩
            have h0eq : x.layers₀[k + 1]'(by omega) = x.layers₁[k + 1]'(by omega) := by
              simp only [x, buildMSyDSFromCompact, List.getElem_cons_succ]
            simpa only [h0eq] using hl
    have hvw : v = w := by
      by_contra hne
      have hv0 : v.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      apply hv
      apply Bool.eq_iff_iff.mpr
      rw [hstep0, hstep1]
      cases hvv : v.val with
      | zero => exact absurd hvv hv0
      | succ m =>
        have hgr : (x.layers₀[0]'(by simp [x, buildMSyDSFromCompact])).toGraph (2 * n + 1) =
            (x.layers₁[0]'(by simp [x, buildMSyDSFromCompact])).toGraph (2 * n + 1) := by
          simp [x, buildMSyDSFromCompact, ThresholdLayerSpec.toGraph_eq]
        have hth : (x.layers₀[0]'(by simp [x, buildMSyDSFromCompact])).thresholdOf (m + 1) =
            (x.layers₁[0]'(by simp [x, buildMSyDSFromCompact])).thresholdOf (m + 1) := by
          simp only [x, buildMSyDSFromCompact, List.getElem_cons_zero,
            ThresholdLayerSpec.thresholdOf_eq, List.getD_cons_succ, List.getD_nil]
        rw [hgr, hth]
    rw [hvw] at hv
    have hother_false : ∀ l : Fin x.layers₀.length, 0 < l.val →
        thresholdFn ((x.layers₀[l.val]).toGraph (2 * n + 1)) w
          ((x.layers₀[l.val]).thresholdOf 0) C = false := by
      intro l hlpos
      by_contra hne
      have ht : thresholdFn ((x.layers₀[l.val]).toGraph (2 * n + 1)) w
          ((x.layers₀[l.val]).thresholdOf 0) C = true :=
        Bool.eq_true_of_not_eq_false hne
      have hs0 : x.toOrMSyDS₀.step C w = true := (hstep0 w).mpr (Or.inr ⟨l, hlpos, ht⟩)
      have hs1 : x.toOrMSyDS₁.step C w = true := (hstep1 w).mpr (Or.inr ⟨l, hlpos, ht⟩)
      exact hv (hs0.trans hs1.symm)
    have hhw_eq : hammingWeight C = n := by
      have h0_ne : thresholdFn
          ((x.layers₀[0]'(by simp [x, buildMSyDSFromCompact])).toGraph (2 * n + 1)) w n C ≠
          thresholdFn
            ((x.layers₁[0]'(by simp [x, buildMSyDSFromCompact])).toGraph (2 * n + 1))
            w (n + 1) C := by
        intro heq
        apply hv
        apply Bool.eq_iff_iff.mpr
        rw [hstep0, hstep1]
        have hth0 :
            (x.layers₀[0]'(by simp [x, buildMSyDSFromCompact])).thresholdOf w.val = n := by
          simp [x, buildMSyDSFromCompact, ThresholdLayerSpec.thresholdOf_eq, w]
        have hth1 :
            (x.layers₁[0]'(by simp [x, buildMSyDSFromCompact])).thresholdOf w.val = n + 1 := by
          simp [x, buildMSyDSFromCompact, ThresholdLayerSpec.thresholdOf_eq, w]
        rw [hth0, hth1, heq]
      have hge_or : n ≤ hammingWeight C ∧ hammingWeight C < n + 1 := by
        have hlt_or : ((n ≤ hammingWeight C) ↔ (n + 1 ≤ hammingWeight C)) → False := by
          intro hiff
          apply h0_ne
          apply Bool.eq_iff_iff.mpr
          simp only [x, buildMSyDSFromCompact, List.getElem_cons_zero,
            ThresholdLayerSpec.toGraph_eq, thresholdFn_eq_true_iff, hG1_cnt]
          exact hiff
        by_cases h1 : n ≤ hammingWeight C
        · by_cases h2 : n + 1 ≤ hammingWeight C
          · exact False.elim (hlt_or (iff_of_true h1 h2))
          · exact ⟨h1, by omega⟩
        · exact False.elim (hlt_or (iff_of_false h1 (by omega)))
      omega
    have hG2_false : ∀ i : Fin n,
        (if C w = true then 1 else 0) +
        (if C ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0) +
        (if C ⟨2 * i.val + 2, by omega⟩ = true then 1 else 0) < 2 := by
      intro i
      have hl_lt : i.val + 1 < x.layers₀.length := by
        simp [x, buildMSyDSFromCompact]; omega
      have hf := hother_false ⟨i.val + 1, hl_lt⟩ (Nat.succ_pos i.val)
      have hget : x.layers₀[i.val + 1] = ⟨[(0, 2 * i.val + 1), (0, 2 * i.val + 2)], [2]⟩ := by
        simp [x, buildMSyDSFromCompact, List.getElem_append_left, i.isLt]
      rw [hget, ThresholdLayerSpec.toGraph_eq, ThresholdLayerSpec.thresholdOf_eq] at hf
      simp only [List.getD_cons_zero] at hf
      rw [thresholdFn_eq_false_iff, hG2_cnt i.val i.isLt C] at hf
      exact hf
    have hCw : C w = false := by
      by_contra hne
      have hCwt : C w = true := by cases h : C w <;> simp_all
      have hsum_zero : ∑ i : Fin n, ((if C ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0) +
          (if C ⟨2 * i.val + 2, by omega⟩ = true then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have := hG2_false i
        simp only [hCwt, ↓reduceIte] at this
        omega
      have hhw := hhw_decomp C
      simp only [hCwt, ↓reduceIte, hsum_zero, Nat.add_zero] at hhw
      omega
    have hpair_eq_one : ∀ i : Fin n,
        (if C ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0) +
        (if C ⟨2 * i.val + 2, by omega⟩ = true then 1 else 0) = 1 := by
      have hle : ∀ i : Fin n,
          (if C ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0) +
          (if C ⟨2 * i.val + 2, by omega⟩ = true then 1 else 0) ≤ 1 := by
        intro i
        have := hG2_false i
        simp only [hCw, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at this
        omega
      have hsum : ∑ i : Fin n, ((if C ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0) +
          (if C ⟨2 * i.val + 2, by omega⟩ = true then 1 else 0)) = n := by
        have hhw := hhw_decomp C
        simp only [hCw, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hhw
        omega
      intro i
      by_contra hne1
      have hlt : (if C ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0) +
          (if C ⟨2 * i.val + 2, by omega⟩ = true then 1 else 0) < 1 := by
        have := hle i; omega
      have hsum_lt : ∑ j : Fin n, ((if C ⟨2 * j.val + 1, by omega⟩ = true then 1 else 0) +
          (if C ⟨2 * j.val + 2, by omega⟩ = true then 1 else 0)) < ∑ _j : Fin n, 1 :=
        Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.mul_one] at hsum_lt
      omega
    have hcomp_val : ∀ (i : ℕ) (hi : i < n),
        C ⟨2 * i + 2, by omega⟩ = !C ⟨2 * i + 1, by omega⟩ := by
      intro i hi
      have h1 := hpair_eq_one ⟨i, hi⟩
      cases ha : C ⟨2 * i + 1, by omega⟩ <;> cases hb : C ⟨2 * i + 2, by omega⟩ <;>
        simp [ha, hb] at h1 ⊢
    -- Define the satisfying assignment `α`
    let α : ℕ → Bool := fun i ↦ if h : i < n then C ⟨2 * i + 1, by omega⟩ else false
    refine ⟨α, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    by_contra hunsat
    have hcfalse : Clause.eval α ψ[j] = false := by
      cases h : Clause.eval α ψ[j] <;> simp_all
    have hl_lt : 1 + n + j < x.layers₀.length := by
      simp [x, buildMSyDSFromCompact]; omega
    have hf := hother_false ⟨1 + n + j, hl_lt⟩ (by dsimp; omega)
    have hget : x.layers₀[1 + n + j] =
        ⟨(clauseComplementNodes ψ[j]).map fun u ↦ (0, u),
          [(clauseComplementNodes ψ[j]).length]⟩ := by
      have hidx : 1 + n + j = (n + j) + 1 := by omega
      simp only [x, buildMSyDSFromCompact, hidx, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hget, ThresholdLayerSpec.toGraph_eq, ThresholdLayerSpec.thresholdOf_eq] at hf
    simp only [List.getD_cons_zero] at hf
    rw [thresholdFn_eq_false_iff] at hf
    have hpos_nodes : ∀ u ∈ clauseComplementNodes ψ[j], 0 < u ∧ u < 2 * n + 1 := by
      intro u hu
      rcases (mem_clauseComplementNodes_iff ψ[j] u).mp hu with ⟨lit, hlit, rfl⟩
      have hlt : lit.1 < n := hvars ψ[j] (List.getElem_mem hj) lit hlit
      cases lit.2 <;> simp <;> omega
    rw [card_closedNbr_star_true (2 * n + 1) (by omega) (clauseComplementNodes ψ[j])
      (nodup_clauseComplementNodes ψ[j]) hpos_nodes C hCw] at hf
    have hall_true : ∀ u ∈ clauseComplementNodes ψ[j],
        (if h : u < 2 * n + 1 then C ⟨u, h⟩ else false) = true := by
      intro u hu
      rcases (mem_clauseComplementNodes_iff ψ[j] u).mp hu with ⟨lit, hlit, rfl⟩
      have hlt : lit.1 < n := hvars ψ[j] (List.getElem_mem hj) lit hlit
      have hlit_false : Literal.eval α lit = false := by
        simp only [Clause.eval, List.any_eq_false] at hcfalse
        exact Bool.eq_false_iff.mpr (hcfalse lit hlit)
      cases hp : lit.2
      · simp only [Bool.false_eq_true, ↓reduceIte, show 2 * lit.1 + 1 < 2 * n + 1 by omega,
          ↓reduceDIte]
        have hα : α lit.1 = true := by
          simpa [Literal.eval, hp] using hlit_false
        simpa [α, hlt] using hα
      · simp only [↓reduceIte, show 2 * lit.1 + 2 < 2 * n + 1 by omega, ↓reduceDIte]
        have hα : α lit.1 = false := by
          simpa [Literal.eval, hp] using hlit_false
        have hCy : C ⟨2 * lit.1 + 1, by omega⟩ = false := by simpa [α, hlt] using hα
        rw [hcomp_val lit.1 hlt, hCy]
        rfl
    have hcnt_full : (clauseComplementNodes ψ[j]).countP
        (fun u ↦ if h : u < 2 * n + 1 then C ⟨u, h⟩ else false) =
        (clauseComplementNodes ψ[j]).length := by
      rw [List.countP_eq_length]
      exact hall_true
    omega
  · -- Forward: satisfiability → inequivalence
    rintro ⟨α, hα⟩
    let C : Config (Fin (2 * n + 1)) := fun u ↦
      if u.val = 0 then false
      else if (u.val - 1) % 2 = 0 then α ((u.val - 1) / 2)
      else !α ((u.val - 1) / 2)
    have hCw : C w = false := by simp [C, w]
    have hCy : ∀ (i : ℕ) (hi : i < n), C ⟨2 * i + 1, by omega⟩ = α i := by
      intro i hi
      have h1 : 2 * i + 1 ≠ 0 := by omega
      have h2 : (2 * i + 1 - 1) % 2 = 0 := by omega
      have h3 : (2 * i + 1 - 1) / 2 = i := by omega
      simp only [C, h1, ↓reduceIte, h2, h3]
    have hCz : ∀ (i : ℕ) (hi : i < n), C ⟨2 * i + 2, by omega⟩ = !α i := by
      intro i hi
      have h1 : 2 * i + 2 ≠ 0 := by omega
      have h2 : (2 * i + 2 - 1) % 2 ≠ 0 := by omega
      have h3 : (2 * i + 2 - 1) / 2 = i := by omega
      simp only [C, h1, ↓reduceIte, h2, h3]
    have hhw : hammingWeight C = n := by
      rw [hhw_decomp C, hCw]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hterm : ∀ i : Fin n,
          (if C ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0) +
          (if C ⟨2 * i.val + 2, by omega⟩ = true then 1 else 0) = 1 := by
        intro i
        rw [hCy i.val i.isLt, hCz i.val i.isLt]
        cases α i.val <;> decide
      simp [hterm]
    intro heq
    have hstep := congrFun ((MSyDS.equivalent_iff_step_eq _ _).mp heq C) w
    have hs0 : x.toOrMSyDS₀.step C w = true := by
      rw [ThresholdPairInstance.toOrMSyDS₀_eq]
      change (toThresholdMSyDS (2 * n + 1) x.layers₀ (fun _ ↦ orMaster _)).step C w = true
      rw [toThresholdMSyDS_step, orMaster_eq_true_iff]
      refine ⟨⟨0, by simp [x, buildMSyDSFromCompact]⟩, ?_⟩
      simp only [x, buildMSyDSFromCompact, List.getElem_cons_zero, ThresholdLayerSpec.toGraph_eq,
        ThresholdLayerSpec.thresholdOf_eq, List.getD_cons_zero, thresholdFn_eq_true_iff, hG1_cnt,
        hhw, w, le_refl]
    have hs1 : x.toOrMSyDS₁.step C w = false := by
      rw [ThresholdPairInstance.toOrMSyDS₁_eq]
      change (toThresholdMSyDS (2 * n + 1) x.layers₁ (fun _ ↦ orMaster _)).step C w = false
      rw [toThresholdMSyDS_step, Bool.eq_false_iff, ne_eq, orMaster_eq_true_iff]
      rintro ⟨l, hl⟩
      cases hlv : l.val with
      | zero =>
        simp only [hlv, x, buildMSyDSFromCompact, List.getElem_cons_zero,
          ThresholdLayerSpec.toGraph_eq, ThresholdLayerSpec.thresholdOf_eq, List.getD_cons_zero,
          thresholdFn_eq_true_iff, hG1_cnt, hhw, w] at hl
        omega
      | succ k =>
        by_cases hk : k < n
        · have hget : x.layers₁[k + 1]'(hlv ▸ l.isLt) =
              ⟨[(0, 2 * k + 1), (0, 2 * k + 2)], [2]⟩ := by
            simp [x, buildMSyDSFromCompact, List.getElem_append_left, hk]
          simp only [hlv, hget, ThresholdLayerSpec.toGraph_eq, ThresholdLayerSpec.thresholdOf_eq,
            List.getD_cons_zero, thresholdFn_eq_true_iff, hG2_cnt k hk C, hCw, hCy k hk,
            hCz k hk, w] at hl
          cases ha : α k <;> simp [ha] at hl
        · have hj : k - n < ψ.length := by
            have := l.isLt
            simp only [hlv, x, buildMSyDSFromCompact, List.length_cons, List.length_append,
              List.length_map, List.length_range] at this
            omega
          have hget : x.layers₁[k + 1]'(hlv ▸ l.isLt) =
              ⟨(clauseComplementNodes ψ[k - n]).map fun u ↦ (0, u),
                [(clauseComplementNodes ψ[k - n]).length]⟩ := by
            simp only [x, buildMSyDSFromCompact, List.getElem_cons_succ]
            rw [List.getElem_append_right (by simp; omega)]
            simp
          simp only [hlv, hget, ThresholdLayerSpec.toGraph_eq, ThresholdLayerSpec.thresholdOf_eq,
            List.getD_cons_zero, thresholdFn_eq_true_iff, w] at hl
          have hpos_nodes : ∀ u ∈ clauseComplementNodes ψ[k - n], 0 < u ∧ u < 2 * n + 1 := by
            intro u hu
            rcases (mem_clauseComplementNodes_iff ψ[k - n] u).mp hu with ⟨lit, hlit, rfl⟩
            have hlt : lit.1 < n := hvars ψ[k - n] (List.getElem_mem hj) lit hlit
            cases lit.2 <;> simp <;> omega
          rw [card_closedNbr_star_true (2 * n + 1) (by omega) (clauseComplementNodes ψ[k - n])
            (nodup_clauseComplementNodes ψ[k - n]) hpos_nodes C hCw] at hl
          have hsat_c : Clause.eval α ψ[k - n] = true :=
            ((CNF.eval_eq_true_iff ..).mp hα) ψ[k - n] (List.getElem_mem hj)
          rw [Clause.eval_eq_true_iff] at hsat_c
          rcases hsat_c with ⟨lit, hlit, hlit_true⟩
          have hlt : lit.1 < n := hvars ψ[k - n] (List.getElem_mem hj) lit hlit
          let u₀ : ℕ := if lit.2 then 2 * lit.1 + 2 else 2 * lit.1 + 1
          have hu₀_mem : u₀ ∈ clauseComplementNodes ψ[k - n] :=
            (mem_clauseComplementNodes_iff ψ[k - n] u₀).mpr ⟨lit, hlit, rfl⟩
          have hu₀_false : (if h : u₀ < 2 * n + 1 then C ⟨u₀, h⟩ else false) = false := by
            cases hp : lit.2
            · simp only [u₀, hp, Bool.false_eq_true, ↓reduceIte,
                show 2 * lit.1 + 1 < 2 * n + 1 by omega, ↓reduceDIte, hCy lit.1 hlt]
              simpa [Literal.eval, hp] using hlit_true
            · simp only [u₀, hp, ↓reduceIte, show 2 * lit.1 + 2 < 2 * n + 1 by omega, ↓reduceDIte,
                hCz lit.1 hlt]
              have hαt : α lit.1 = true := by simpa [Literal.eval, hp] using hlit_true
              simp [hαt]
          have hlt_cnt : (clauseComplementNodes ψ[k - n]).countP
              (fun u ↦ if h : u < 2 * n + 1 then C ⟨u, h⟩ else false) <
              (clauseComplementNodes ψ[k - n]).length := by
            have hle := List.countP_le_length
              (p := fun u ↦ if h : u < 2 * n + 1 then C ⟨u, h⟩ else false)
              (l := clauseComplementNodes ψ[k - n])
            by_contra hge
            have heq_len : (clauseComplementNodes ψ[k - n]).countP
                (fun u ↦ if h : u < 2 * n + 1 then C ⟨u, h⟩ else false) =
                (clauseComplementNodes ψ[k - n]).length := by omega
            rw [List.countP_eq_length] at heq_len
            have := heq_len u₀ hu₀_mem
            rw [hu₀_false] at this
            exact Bool.noConfusion this
          omega
    rw [hs0, hs1] at hstep
    exact Bool.noConfusion hstep

/-- Correctness of the reduction `threeSATToMSyDS`: `threeSATToMSyDS φ ∈ ThresholdOrInequiv` iff
`φ ∈ ThreeSAT`. -/
theorem mem_thresholdOrInequiv_threeSATToMSyDS_iff (φ : CNF ℕ) :
    threeSATToMSyDS φ ∈ ThresholdOrInequiv ↔ φ ∈ ThreeSAT := by
  unfold threeSATToMSyDS ThresholdOrInequiv ThreeSAT
  simp only [Set.mem_ofPred_eq]
  by_cases h3 : (φ.all fun c ↦ decide (c.length ≤ 3)) = true
  · have hite : (if (φ.all fun c ↦ decide (c.length ≤ 3)) = true then
        buildMSyDSFromCompact (max 2 φ.vars.length) φ.compact
      else buildMSyDSFromCompact 2 [[]]) =
        buildMSyDSFromCompact (max 2 φ.vars.length) φ.compact :=
      ite_eq_left_iff.mpr fun h ↦ absurd h3 h
    rw [hite]
    have hlen3 : ∀ c ∈ φ, c.length ≤ 3 := by
      simpa [List.all_eq_true, decide_eq_true_eq] using h3
    have hvars : ∀ c ∈ φ.compact, ∀ lit ∈ c, lit.1 < max 2 φ.vars.length := by
      intro c hc lit hlit
      have hmem : lit.1 ∈ φ.compact.vars := by
        simp only [CNF.vars, List.mem_map, List.mem_flatten]
        exact ⟨lit, ⟨c, hc, hlit⟩, rfl⟩
      have hlt := CNF.mem_vars_compact_lt φ hmem
      omega
    rw [buildMSyDSFromCompact_inequiv_iff (max 2 φ.vars.length) (le_max_left _ _) φ.compact hvars,
      CNF.satisfiable_compact]
    exact ⟨fun hs ↦ ⟨hlen3, hs⟩, fun h ↦ h.2⟩
  · have hite : (if (φ.all fun c ↦ decide (c.length ≤ 3)) = true then
        buildMSyDSFromCompact (max 2 φ.vars.length) φ.compact
      else buildMSyDSFromCompact 2 [[]]) = buildMSyDSFromCompact 2 [[]] :=
      ite_eq_right_iff.mpr fun h ↦ absurd h h3
    rw [hite]
    have hnot3 : ¬(∀ c ∈ φ, c.length ≤ 3) := by
      intro hall
      apply h3
      simpa [List.all_eq_true, decide_eq_true_eq] using hall
    have hvars : ∀ c ∈ ([[]] : CNF ℕ), ∀ lit ∈ c, lit.1 < 2 := by
      intro c hc lit hlit
      rcases List.mem_singleton.mp hc with rfl
      exact False.elim ((List.mem_nil_iff _).mp hlit)
    rw [buildMSyDSFromCompact_inequiv_iff 2 (le_refl 2) [[]] hvars]
    have hunsat : ¬CNF.Satisfiable ([[]] : CNF ℕ) := by
      rintro ⟨α, hα⟩
      have := ((CNF.eval_eq_true_iff ..).mp hα) [] (List.mem_singleton_self _)
      simp [Clause.eval] at this
    exact iff_of_false hunsat fun h ↦ hnot3 h.1

/-! ### Polynomial-time computability of `threeSATToMSyDS` -/

private theorem computableInPolyTime_clauseComplementNodes :
    ComputableInPolyTime clauseComplementNodes
      (encList (encPair encUnary encBool)) (encList encUnary) := by
  unfold clauseComplementNodes
  have hlit : ComputableInPolyTime
      (fun lit : ℕ × Bool ↦ if lit.2 then 2 * lit.1 + 2 else 2 * lit.1 + 1)
      (encPair encUnary encBool) encUnary :=
    ite' (snd encUnary encBool)
      (unary_add' (unary_mul' (const 2) (fst encUnary encBool)) (const 2))
      (unary_add' (unary_mul' (const 2) (fst encUnary encBool)) (const 1))
  have hmap : ComputableInPolyTime
      (fun c : List (ℕ × Bool) ↦ c.map fun lit ↦ if lit.2 then 2 * lit.1 + 2 else 2 * lit.1 + 1)
      (encList (encPair encUnary encBool)) (encList encUnary) :=
    map hlit
  exact eraseDupsByWithInput hmap
    (unary_eq' (snd (encList (encPair encUnary encBool)) encUnary |>.comp
        (fst (encPair (encList (encPair encUnary encBool)) encUnary) encUnary))
      (snd (encPair (encList (encPair encUnary encBool)) encUnary) encUnary))

private theorem computableInPolyTime_buildMSyDSFromCompact :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ buildMSyDSFromCompact p.1 p.2)
      (encPair encUnary (encCNFOver encUnary)) encThresholdPair := by
  unfold buildMSyDSFromCompact
  let encP := encPair encUnary (encCNFOver encUnary)
  have hn : ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ p.1) encP encUnary := fst _ _
  have hψ : ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ p.2) encP (encCNFOver encUnary) := snd _ _
  have hnumNodes : ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ 2 * p.1 + 1) encP encUnary :=
    unary_add' (unary_mul' (const 2) hn) (const 1)
  have hg1Edges : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦ (List.range (2 * p.1)).map fun k ↦ (0, k + 1))
      encP (encList (encPair encUnary encUnary)) :=
    (map ((const (0 : ℕ)).prod (unary_add' (id' (encIn := encUnary)) (const 1)))).comp
      (range.comp (unary_mul' (const 2) hn))
  have hg2Elem : ComputableInPolyTime
      (fun i : ℕ ↦ (⟨[(0, 2 * i + 1), (0, 2 * i + 2)], [2]⟩ : ThresholdLayerSpec))
      encUnary encThresholdLayer := by
    have he1 : ComputableInPolyTime (fun i : ℕ ↦ (0, 2 * i + 1))
        encUnary (encPair encUnary encUnary) :=
      (const 0).prod (unary_add' (unary_mul' (const 2) (id' (encIn := encUnary))) (const 1))
    have he2 : ComputableInPolyTime (fun i : ℕ ↦ (0, 2 * i + 2))
        encUnary (encPair encUnary encUnary) :=
      (const 0).prod (unary_add' (unary_mul' (const 2) (id' (encIn := encUnary))) (const 2))
    exact encThresholdLayer_mk_polyTime
      (cons' he1 (cons' he2 (const []))) (const [2])
  have hg2Layers : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦
        (List.range p.1).map fun i ↦ (⟨[(0, 2 * i + 1), (0, 2 * i + 2)], [2]⟩ : ThresholdLayerSpec))
      encP (encList encThresholdLayer) :=
    (map hg2Elem).comp (range.comp hn)
  have hg3Elem : ComputableInPolyTime
      (fun c : List (ℕ × Bool) ↦
        (⟨(clauseComplementNodes c).map fun u ↦ (0, u),
          [(clauseComplementNodes c).length]⟩ : ThresholdLayerSpec))
      (encList (encPair encUnary encBool)) encThresholdLayer := by
    have hnodes := computableInPolyTime_clauseComplementNodes
    have hedges : ComputableInPolyTime
        (fun c : List (ℕ × Bool) ↦ (clauseComplementNodes c).map fun u ↦ (0, u))
        (encList (encPair encUnary encBool)) (encList (encPair encUnary encUnary)) :=
      (map ((const 0).prod (id' (encIn := encUnary)))).comp hnodes
    have hthr : ComputableInPolyTime
        (fun c : List (ℕ × Bool) ↦ [(clauseComplementNodes c).length])
        (encList (encPair encUnary encBool)) (encList encNat) :=
      cons' (unary_to_binary.comp ((length_list encUnary).comp hnodes)) (const [])
    exact encThresholdLayer_mk_polyTime hedges hthr
  have hg3Layers : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦
        p.2.map fun c ↦
          (⟨(clauseComplementNodes c).map fun u ↦ (0, u),
            [(clauseComplementNodes c).length]⟩ : ThresholdLayerSpec))
      encP (encList encThresholdLayer) :=
    (map hg3Elem).comp hψ
  have htail := listAppend' hg2Layers hg3Layers
  have hhead0 : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦
        (⟨(List.range (2 * p.1)).map fun k ↦ (0, k + 1), [p.1]⟩ : ThresholdLayerSpec))
      encP encThresholdLayer :=
    encThresholdLayer_mk_polyTime hg1Edges (cons' (unary_to_binary.comp hn) (const []))
  have hhead1 : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦
        (⟨(List.range (2 * p.1)).map fun k ↦ (0, k + 1), [p.1 + 1]⟩ : ThresholdLayerSpec))
      encP encThresholdLayer :=
    encThresholdLayer_mk_polyTime hg1Edges
      (cons' (unary_to_binary.comp (unary_add' hn (const 1))) (const []))
  exact encThresholdPair_mk_polyTime hnumNodes (cons' hhead0 htail) (cons' hhead1 htail)

/-- The reduction `threeSATToMSyDS` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATToMSyDS :
    ComputableInPolyTime threeSATToMSyDS encCNF encThresholdPair := by
  unfold threeSATToMSyDS
  have hcheck : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.all fun c ↦ decide (c.length ≤ 3)) encCNF encBool :=
    allWithInput (id' (encIn := encCNF))
      (unary_le' ((length_list (encPair encNat encBool)).comp (snd encCNF _)) (const 3))
  have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ max 2 φ.vars.length) encCNF encUnary :=
    unary_max.comp ((const 2).prod (CNF.computableInPolyTime_vars_length (id' (encIn := encCNF))))
  have hcompact : ComputableInPolyTime (CNF.compact (V := ℕ)) encCNF (encCNFOver encUnary) :=
    CNF.isPolyTime_compact encNat
  have hmain := computableInPolyTime_buildMSyDSFromCompact.comp (hn.prod hcompact)
  exact ite' hcheck hmain (const (buildMSyDSFromCompact 2 [[]]))

/-! ### Theorem 4.1: NP-completeness of MSyDS inequivalence -/

/-- `ThreeSAT` reduces in polynomial time to `RestrictedThresholdOrInequiv`. -/
theorem polyTimeReducible_threeSAT_restrictedThresholdOrInequiv :
    PolyTimeReducible encCNF (encSubtype encThresholdPair IsRestrictedThresholdOrPair)
      ThreeSAT RestrictedThresholdOrInequiv :=
  ⟨fun φ ↦ ⟨threeSATToMSyDS φ, threeSATToMSyDS_isRestricted φ⟩,
    computableInPolyTime_subtype_mk computableInPolyTime_threeSATToMSyDS
      threeSATToMSyDS_isRestricted,
    fun φ ↦ (mem_thresholdOrInequiv_threeSATToMSyDS_iff φ).symm⟩

/-- **Theorem 4.1** (`thm:inequiv_NPcomplete`, `complexity.tex:9-17`): The MSyDS inequivalence
problem is `NP`-complete, even when restricted to pairs of MSyDSs satisfying:
(i) all local functions are threshold functions,
(ii) the two multilayer networks are identical,
(iii) every layer graph is a star graph plus isolated nodes,
(iv) all master functions are `OR`, and
(v) the two systems differ only in the threshold of one node in one layer. -/
theorem restrictedThresholdOrInequiv_npComplete :
    NPComplete (encSubtype encThresholdPair IsRestrictedThresholdOrPair)
      RestrictedThresholdOrInequiv :=
  ⟨restrictedThresholdOrInequiv_mem_NP,
    ThreeSAT_npHard.trans polyTimeReducible_threeSAT_restrictedThresholdOrInequiv⟩

/-- `NP`-completeness of the unrestricted threshold/`OR` MSyDS inequivalence problem. -/
theorem thresholdOrInequiv_npComplete :
    NPComplete encThresholdPair ThresholdOrInequiv :=
  ⟨thresholdOrInequiv_mem_NP,
    ThreeSAT_npHard.trans
      ⟨threeSATToMSyDS, computableInPolyTime_threeSATToMSyDS,
        fun φ ↦ (mem_thresholdOrInequiv_threeSATToMSyDS_iff φ).symm⟩⟩

end Papers.arxiv_2503_12684
