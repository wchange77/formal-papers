module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22426.FragmentAssignment

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Fragment Assignment Algorithm and Partitioned Erasure Codes

This module formalizes Sections 7.2 and 7.3 (Algorithm 2, Example 5, and Theorem 11) of Vivien
Bammert, Annalisa Cimatti, Orestis Alpos, Giuliano Losa, and Christian Cachin, *"Monotone Erasure
Codes"*, `arXiv:2605.22426v1`, under standard Lean axioms, building on Lemmas 9 and 10 from
`Papers.arxiv_2605_22426.FragmentAssignment`.

## Main declarations

* `Papers.arxiv_2605_22426.FaOutput`, `Papers.arxiv_2605_22426.faGateStep`,
  `Papers.arxiv_2605_22426.faAlgorithm`: recursive fragment-assignment algorithm `FA` computing
  integer base-code parameters `(nu, k, h)` on any access tree.
* `Papers.arxiv_2605_22426.faAlgorithm_gate_disjoint_node_formula`,
  `Papers.arxiv_2605_22426.faAlgorithm_k_pos`, `Papers.arxiv_2605_22426.faAlgorithm_nu_pos`,
  `Papers.arxiv_2605_22426.faAlgorithm_k_le_nu`, `Papers.arxiv_2605_22426.faAlgorithm_sum_h`,
  `Papers.arxiv_2605_22426.faAlgorithm_depth_one_eq_of_eq`,
  `Papers.arxiv_2605_22426.faAlgorithm_depth_one_eq_of_lt`,
  `Papers.arxiv_2605_22426.faAlgorithm_padToDepth`: unique-active-child formula on partitioned
  gates, positivity and sum invariants, depth-1 closed forms, and unary-padding invariance.
* `Papers.arxiv_2605_22426.example5Tree`, `Papers.arxiv_2605_22426.faAlgorithm_example5Tree`:
  worked nine-node two-level partitioned access tree yielding `(nu, k) = (5, 2)` and an optimal
  `[5, 2]` code of overhead `3 / 2`.
* `Papers.arxiv_2605_22426.faRatSol`, `Papers.arxiv_2605_22426.isLppOptimal_faRatSol`,
  `Papers.arxiv_2605_22426.faMdsCode`, `Papers.arxiv_2605_22426.faFieldCode`,
  `Papers.arxiv_2605_22426.faCode`, `Papers.arxiv_2605_22426.faCode_optimal_parameters`,
  `Papers.arxiv_2605_22426.optimal_parameters_fullPartitioned_balanced`: inductive `(LPP)`
  optimality of `FA` and global storage-overhead optimality of the resulting MDS-backed linear
  monotone erasure codes across all fields and parameters.

## Source correspondence

* Section 7.2 (`\label{ssec:algorithm_partitioned}`, Algorithm 2
  `\label{alg:fragments_distribution_multi-level}`, lines 1282–1417): `FaOutput`, `faGateStep`,
  `faAlgorithm`, `faAlgorithm_gate_disjoint_node_formula`, `faAlgorithm_k_pos`,
  `faAlgorithm_nu_pos`, `faAlgorithm_k_le_nu`, `faAlgorithm_sum_h`,
  `faAlgorithm_h_eq_zero_of_not_mem_leaves`, `faAlgorithm_padToDepth`.
* Section 7.2, Example 5 (`\label{example: general partitioned access structure}`, Figure 4
  `\label{fig:access_tree_example_algorithm_partitioned}`, lines 1419–1486): `example5Subtree1`,
  `example5Subtree2`, `example5Subtree3`, `example5Tree`, `faAlgorithm_example5Tree`,
  `exists_example5_optimal_code`.
* Section 7.3, Theorem 11 (`\label{theo:optimal_parameters}`, lines 1631–1681):
  `faAlgorithm_depth_one_eq_of_eq`, `faAlgorithm_depth_one_eq_of_lt`, `faRatSol`,
  `isLppOptimal_faRatSol`, `faMdsCode`, `faFieldCode`, `faCode`, `faCode_optimal_parameters`,
  `faFieldCode_optimal_parameters`, `optimal_parameters_fullPartitioned_balanced`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_22426

/-! ### Section 7.2: Recursive fragment-assignment algorithm `FA` (Algorithm 2) -/

/-- Output tuple `(nu, k, h)` of the recursive fragment-assignment algorithm on node set `P`:
total base fragments `nu`, reconstruction threshold `k`, and per-node fragment counts `h`. -/
@[ext] structure FaOutput (P : Type*) where
  /-- Total number of base fragments held across all nodes in the subtree. -/
  nu : ℕ
  /-- Reconstruction threshold of the base code for the subtree. -/
  k : ℕ
  /-- Per-node base-fragment count map `P → ℕ`. -/
  h : P → ℕ

/-- Gate-level combination step of the fragment-assignment algorithm for threshold `t` over `r`
child outputs `out : Fin r → FaOutput P`: sorts child ratios `nu / k` via `Tuple.sort`, computes
the cutoff `binsCutoff`, rescales active children by `lam / k`, and aggregates `(nu, k, h)`. -/
@[expose] noncomputable def faGateStep {P : Type*} (t r : ℕ) (out : Fin r → FaOutput P) :
    FaOutput P :=
  let ρ : Fin r → ℚ := fun a ↦ ((out a).nu : ℚ) / ((out a).k : ℚ)
  let σ : Equiv.Perm (Fin r) := Tuple.sort ρ
  let sStar : ℕ := binsCutoff t r (ρ ∘ σ)
  let lam : ℕ := (Finset.univ.filter fun i : Fin r ↦ i.1 < sStar).lcm fun i ↦ (out (σ i)).k
  let α : Fin r → ℕ := fun i ↦ if i.1 < sStar then lam / (out (σ i)).k else 0
  { nu := ∑ i : Fin r, α i * (out (σ i)).nu
    k := (sStar + t - r) * lam
    h := fun z ↦ ∑ i : Fin r, α i * (out (σ i)).h z }

private lemma faGateStep_congr {P : Type*} (t : ℕ) {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    {out₁ : Fin r₁ → FaOutput P} {out₂ : Fin r₂ → FaOutput P}
    (hout : ∀ a : Fin r₁, out₁ a = out₂ (Fin.cast hr a)) :
    faGateStep t r₁ out₁ = faGateStep t r₂ out₂ := by
  subst hr; congr 1; funext a; exact hout a

private lemma faGateStep_eq {P : Type*} (t r : ℕ) (out : Fin r → FaOutput P)
    {ρ : Fin r → ℚ} (hρ : (fun a ↦ ((out a).nu : ℚ) / ((out a).k : ℚ)) = ρ)
    {σ : Equiv.Perm (Fin r)} (hσ : Tuple.sort ρ = σ)
    {sStar : ℕ} (hs : binsCutoff t r (ρ ∘ σ) = sStar)
    {lam : ℕ}
    (hlam : ((Finset.univ.filter fun i : Fin r ↦ i.1 < sStar).lcm fun i ↦ (out (σ i)).k) = lam) :
    faGateStep t r out =
      { nu := ∑ i : Fin r, (if i.1 < sStar then lam / (out (σ i)).k else 0) * (out (σ i)).nu
        k := (sStar + t - r) * lam
        h := fun z ↦
          ∑ i : Fin r, (if i.1 < sStar then lam / (out (σ i)).k else 0) * (out (σ i)).h z } := by
  unfold faGateStep
  dsimp only
  rw [hρ, hσ, hs, hlam]

/-- Recursive fragment-assignment algorithm mapping any access tree `T` on `P` to its integer
base-code parameters `(nu_T, k_T, h_T)`. -/
@[expose] noncomputable def faAlgorithm {P : Type*} : AccessTree P → FaOutput P
  | .leaf p =>
    { nu := 1
      k := 1
      h := fun z ↦ @ite _ (z = p) (Classical.propDecidable _) 1 0 }
  | .gate t ts => faGateStep t ts.length (faList ts)
where
  /-- Evaluates `faAlgorithm` across each indexed child of `ts`. -/
  faList : (ts : List (AccessTree P)) → Fin ts.length → FaOutput P
    | [], i => Fin.elim0 i
    | T :: _, ⟨0, _⟩ => faAlgorithm T
    | _ :: ts, ⟨i + 1, hi⟩ => faList ts ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private lemma faList_eq_getElem {P : Type*} (ts : List (AccessTree P)) (a : Fin ts.length) :
    faAlgorithm.faList ts a = faAlgorithm ts[a] := by
  induction ts with
  | nil => exact Fin.elim0 a
  | cons T ts ih =>
    rcases a with ⟨_ | i, hi⟩
    · rfl
    · exact ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- At a leaf `p`, `faAlgorithm` returns total fragment count `nu = 1`. -/
@[simp] theorem faAlgorithm_leaf_nu {P : Type*} (p : P) :
    (faAlgorithm (.leaf p)).nu = 1 := rfl

/-- At a leaf `p`, `faAlgorithm` returns reconstruction threshold `k = 1`. -/
@[simp] theorem faAlgorithm_leaf_k {P : Type*} (p : P) :
    (faAlgorithm (.leaf p)).k = 1 := rfl

/-- At a leaf `p`, `faAlgorithm` assigns `1` fragment to `p` itself. -/
@[simp] theorem faAlgorithm_leaf_h_self {P : Type*} (p : P) :
    (faAlgorithm (.leaf p)).h p = 1 := by
  dsimp [faAlgorithm]; split_ifs with h
  · rfl
  · exact absurd rfl h

/-- At a leaf `p`, `faAlgorithm` assigns `0` fragments to every node `z ≠ p`. -/
theorem faAlgorithm_leaf_h_of_ne {P : Type*} {p z : P} (hne : z ≠ p) :
    (faAlgorithm (.leaf p)).h z = 0 := by
  dsimp [faAlgorithm]; split_ifs with h
  · exact absurd h hne
  · rfl

/-- Under `[DecidableEq P]`, `(faAlgorithm (.leaf p)).h z` equals `if z = p then 1 else 0`. -/
@[simp] theorem faAlgorithm_leaf_h_ite {P : Type*} [DecidableEq P] (p z : P) :
    (faAlgorithm (.leaf p)).h z = if z = p then 1 else 0 := by
  by_cases h : z = p
  · subst h; simp
  · simp [h, faAlgorithm_leaf_h_of_ne h]

/-- At an internal gate `AccessTree.gate t ts`, `faAlgorithm` applies `faGateStep` to the child
outputs `fun a ↦ faAlgorithm ts[a]`. -/
@[simp] theorem faAlgorithm_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    faAlgorithm (.gate t ts) = faGateStep t ts.length (fun a ↦ faAlgorithm ts[a]) := by
  change faGateStep t ts.length (faAlgorithm.faList ts) = _
  congr 1; funext a; exact faList_eq_getElem ts a

/-- Every node `z` not appearing among `T.leaves` receives `0` fragments from `faAlgorithm T`. -/
theorem faAlgorithm_h_eq_zero_of_not_mem_leaves {P : Type*} {T : AccessTree P} {z : P}
    (hz : z ∉ T.leaves) : (faAlgorithm T).h z = 0 := by
  induction T using AccessTree.induct with
  | leaf p =>
    rw [AccessTree.leaves_leaf, List.mem_singleton] at hz
    exact faAlgorithm_leaf_h_of_ne hz
  | gate t ts ih =>
    rw [AccessTree.leaves_gate, List.mem_flatMap] at hz; push Not at hz
    rw [faAlgorithm_gate]; dsimp only [faGateStep]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let a := Tuple.sort (fun b : Fin ts.length ↦
      ((faAlgorithm ts[b]).nu : ℚ) / ((faAlgorithm ts[b]).k : ℚ)) i
    have h0 := ih ts[a] (ts.getElem_mem a.2) (hz ts[a] (ts.getElem_mem a.2))
    exact mul_eq_zero_of_right _ h0

/-- Over any finite node set `P`, the sum of node fragment counts `(faAlgorithm T).h` equals
`(faAlgorithm T).nu`. -/
theorem faAlgorithm_sum_h {P : Type*} [Fintype P] (T : AccessTree P) :
    ∑ p : P, (faAlgorithm T).h p = (faAlgorithm T).nu := by
  induction T using AccessTree.induct with
  | leaf q =>
    classical
    have hcongr : (∑ p : P, (faAlgorithm (.leaf q)).h p) = ∑ p : P, if p = q then 1 else 0 :=
      Finset.sum_congr rfl fun p _ ↦ faAlgorithm_leaf_h_ite q p
    rw [hcongr]; simp
  | gate t ts ih =>
    rw [faAlgorithm_gate]; dsimp only [faGateStep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    exact ih _ (ts.getElem_mem _)

/-- On any valid access tree `T`, `faAlgorithm T` returns `0 < k` and `k ≤ nu`. -/
theorem faAlgorithm_k_pos_and_le_nu {P : Type*} {T : AccessTree P} (hV : T.IsValid) :
    0 < (faAlgorithm T).k ∧ (faAlgorithm T).k ≤ (faAlgorithm T).nu := by
  induction T using AccessTree.induct with
  | leaf _ => simp
  | gate t ts ih =>
    rw [AccessTree.isValid_gate] at hV; rcases hV with ⟨ht1, htr, hVch⟩
    rw [faAlgorithm_gate]
    let r := ts.length
    let out : Fin r → FaOutput P := fun a ↦ faAlgorithm ts[a]
    have hout : ∀ a : Fin r, 0 < (out a).k ∧ (out a).k ≤ (out a).nu := fun a ↦
      ih ts[a] (ts.getElem_mem a.2) (hVch ts[a] (ts.getElem_mem a.2))
    let ρ : Fin r → ℚ := fun a ↦ ((out a).nu : ℚ) / ((out a).k : ℚ)
    let σ : Equiv.Perm (Fin r) := Tuple.sort ρ
    let sStar : ℕ := binsCutoff t r (ρ ∘ σ)
    let S : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.1 < sStar
    let lam : ℕ := S.lcm fun i ↦ (out (σ i)).k
    have hs1 : r - t + 1 ≤ sStar := le_binsCutoff ht1 htr (ρ ∘ σ)
    have hs2 : sStar ≤ r := binsCutoff_le t r (ρ ∘ σ)
    have hlam_pos : 0 < lam := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      rw [Finset.lcm_eq_zero_iff] at h0
      rcases h0 with ⟨i, _, hi0⟩
      exact (hout (σ i)).1.ne' hi0
    have hk_pos : 0 < (sStar + t - r) * lam := Nat.mul_pos (by omega) hlam_pos
    have hcard_S : S.card = sStar := by
      let e : S ≃ Fin sStar :=
        { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
          invFun := fun j ↦ ⟨⟨j.1, j.2.trans_le hs2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
          left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
          right_inv := fun _ ↦ Fin.ext rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
    have hterm_ge : ∀ i ∈ S,
        lam ≤ (if i.1 < sStar then lam / (out (σ i)).k else 0) * (out (σ i)).nu := fun i hi ↦ by
      have hi_lt : i.1 < sStar := (Finset.mem_filter.mp hi).2
      have hdvd : (out (σ i)).k ∣ lam := Finset.dvd_lcm hi
      simp only [hi_lt, ↓reduceIte]
      calc lam = (lam / (out (σ i)).k) * (out (σ i)).k := (Nat.div_mul_cancel hdvd).symm
        _ ≤ (lam / (out (σ i)).k) * (out (σ i)).nu :=
            Nat.mul_le_mul_left _ (hout (σ i)).2
    have hsum_ge : sStar * lam ≤
        ∑ i : Fin r, (if i.1 < sStar then lam / (out (σ i)).k else 0) * (out (σ i)).nu := by
      calc sStar * lam = ∑ _ ∈ S, lam := by rw [Finset.sum_const, hcard_S, smul_eq_mul]
        _ ≤ ∑ i ∈ S, (if i.1 < sStar then lam / (out (σ i)).k else 0) * (out (σ i)).nu :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ∑ i : Fin r, (if i.1 < sStar then lam / (out (σ i)).k else 0) * (out (σ i)).nu :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hk_le_s : (sStar + t - r) * lam ≤ sStar * lam :=
      Nat.mul_le_mul_right lam (by omega)
    exact ⟨hk_pos, hk_le_s.trans hsum_ge⟩

/-- Every valid access tree `T` has strictly positive reconstruction threshold
`(faAlgorithm T).k`. -/
theorem faAlgorithm_k_pos {P : Type*} {T : AccessTree P} (hV : T.IsValid) :
    0 < (faAlgorithm T).k :=
  (faAlgorithm_k_pos_and_le_nu hV).1

/-- On every valid access tree `T`, `(faAlgorithm T).k ≤ (faAlgorithm T).nu`. -/
theorem faAlgorithm_k_le_nu {P : Type*} {T : AccessTree P} (hV : T.IsValid) :
    (faAlgorithm T).k ≤ (faAlgorithm T).nu :=
  (faAlgorithm_k_pos_and_le_nu hV).2

/-- Every valid access tree `T` has strictly positive total fragment count `(faAlgorithm T).nu`. -/
theorem faAlgorithm_nu_pos {P : Type*} {T : AccessTree P} (hV : T.IsValid) :
    0 < (faAlgorithm T).nu :=
  (faAlgorithm_k_pos hV).trans_le (faAlgorithm_k_le_nu hV)

/-- Disjoint-branch formula at a partitioned gate: at most one child subtree `ts[a]` assigns a
positive fragment count to any node `z`, so `(faAlgorithm (.gate t ts)).h z` equals the rescaled
count `(lam / (out (σ i)).k) * (out (σ i)).h z` on the unique active child `i.1 < sStar` when one
exists, and `0` otherwise. -/
theorem faAlgorithm_gate_disjoint_node_formula {P : Type*} {t : ℕ} {ts : List (AccessTree P)}
    (hP : (AccessTree.gate t ts).IsPartitioned) (z : P) :
    let out : Fin ts.length → FaOutput P := fun a ↦ faAlgorithm ts[a]
    let ρ : Fin ts.length → ℚ := fun a ↦ ((out a).nu : ℚ) / ((out a).k : ℚ)
    let σ : Equiv.Perm (Fin ts.length) := Tuple.sort ρ
    let sStar : ℕ := binsCutoff t ts.length (ρ ∘ σ)
    let lam : ℕ :=
      (Finset.univ.filter fun i : Fin ts.length ↦ i.1 < sStar).lcm fun i ↦ (out (σ i)).k
    (∀ a b : Fin ts.length, 0 < (out a).h z → 0 < (out b).h z → a = b) ∧
      ((∀ i : Fin ts.length, i.1 < sStar → 0 < (out (σ i)).h z →
          (faAlgorithm (.gate t ts)).h z = (lam / (out (σ i)).k) * (out (σ i)).h z) ∧
        ((∀ i : Fin ts.length, i.1 < sStar → (out (σ i)).h z = 0) →
          (faAlgorithm (.gate t ts)).h z = 0)) := by
  intro out ρ σ sStar lam
  have huniq : ∀ a b : Fin ts.length, 0 < (out a).h z → 0 < (out b).h z → a = b := by
    intro a b ha hb
    by_contra hne
    have hza : z ∈ ts[a].leaves := by
      by_contra hnot
      exact ha.ne' (faAlgorithm_h_eq_zero_of_not_mem_leaves hnot)
    have hzb : z ∈ ts[b].leaves := by
      by_contra hnot
      exact hb.ne' (faAlgorithm_h_eq_zero_of_not_mem_leaves hnot)
    exact Set.disjoint_left.mp (hP.disjoint_leaves_of_ne hne) hza hzb
  have hgz : (faAlgorithm (.gate t ts)).h z =
      ∑ i : Fin ts.length, (if i.1 < sStar then lam / (out (σ i)).k else 0) * (out (σ i)).h z := by
    rw [faAlgorithm_gate]; rfl
  refine ⟨huniq, ⟨fun i hi hpos ↦ ?_, fun hzero ↦ ?_⟩⟩
  · rw [hgz, Finset.sum_eq_single i]
    · simp only [hi, ↓reduceIte]
    · intro j _ hji
      have hj0 : (out (σ j)).h z = 0 := by
        refine Nat.eq_zero_of_not_pos fun hjpos ↦ hji (σ.injective ?_)
        exact huniq (σ j) (σ i) hjpos hpos
      exact mul_eq_zero_of_right _ hj0
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [hgz]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i.1 < sStar
    · rw [hzero i hi, mul_zero]
    · simp only [hi, ↓reduceIte, zero_mul]

/-! ### Depth-1 closed forms and unary gate / `padToDepth` invariance -/

private lemma prefixSumFin_const_one {r s : ℕ} (hs : s ≤ r) :
    prefixSumFin (fun _ : Fin r ↦ (1 : ℚ)) s = (s : ℚ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [prefixSumFin_succ _ hs, ih (Nat.le_of_succ_le hs), Nat.cast_add, Nat.cast_one]

/-- Closed form of `faAlgorithm` on a depth-1 full-threshold (`AND`, `t = ps.length`) gate over
leaf nodes `ps`: returns `nu = 1`, `k = 1`, and selects the first leaf `ps[0]`. -/
theorem faAlgorithm_depth_one_eq_of_eq {P : Type*} {ps : List P} (hne : ps ≠ []) :
    (faAlgorithm (.gate ps.length (ps.map .leaf))).nu = 1 ∧
      (faAlgorithm (.gate ps.length (ps.map .leaf))).k = 1 ∧
      ∀ z : P, (faAlgorithm (.gate ps.length (ps.map .leaf))).h z =
        (faAlgorithm (.leaf (ps[0]'(List.length_pos_iff.mpr hne)))).h z := by
  let r := ps.length
  have hr_pos : 0 < r := List.length_pos_iff.mpr hne
  have hlen : (ps.map AccessTree.leaf).length = r := List.length_map _
  let out : Fin r → FaOutput P := fun a ↦ faAlgorithm (.leaf ps[a])
  have hstep : faAlgorithm (.gate r (ps.map .leaf)) = faGateStep r r out := by
    rw [faAlgorithm_gate]
    refine faGateStep_congr r hlen fun a ↦ ?_
    simp [out, List.getElem_map]
  rw [hstep]
  have hρ : (fun a : Fin r ↦ ((out a).nu : ℚ) / ((out a).k : ℚ)) = fun _ ↦ 1 := by
    funext a; simp [out]
  have hσ : Tuple.sort (fun _ : Fin r ↦ (1 : ℚ)) = Equiv.refl (Fin r) :=
    Tuple.sort_eq_refl_iff_monotone.mpr monotone_const
  have hsStar : binsCutoff r r ((fun _ : Fin r ↦ (1 : ℚ)) ∘ Equiv.refl (Fin r)) = 1 := by
    change binsCutoff r r (fun _ : Fin r ↦ (1 : ℚ)) = 1
    have hle1 : 1 ≤ binsCutoff r r (fun _ : Fin r ↦ (1 : ℚ)) := by
      simpa using le_binsCutoff hr_pos le_rfl (fun _ : Fin r ↦ (1 : ℚ))
    by_contra hne1
    obtain ⟨hsr, hlt⟩ :=
      binsCutoff_lt_imp (fun _ : Fin r ↦ (1 : ℚ)) (by omega) (lt_of_le_of_ne hle1 (Ne.symm hne1))
    have h1 : 1 + r - r = 1 := by omega
    rw [prefixSumFin_const_one hsr.le, h1] at hlt
    norm_num at hlt
  have hlam : ((Finset.univ.filter fun i : Fin r ↦ i.1 < 1).lcm
      fun i ↦ (out (Equiv.refl (Fin r) i)).k) = 1 :=
    Nat.dvd_antisymm (Finset.lcm_dvd fun i _ ↦ by simp [out]) (one_dvd _)
  rw [faGateStep_eq r r out hρ hσ hsStar hlam]
  dsimp only [Equiv.coe_refl, id_eq]
  have hsum_nu : (∑ i : Fin r, (if i.1 < 1 then 1 / (out i).k else 0) * (out i).nu) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hr_pos⟩]
    · simp [out]
    · intro i _ hne0
      have hi1 : ¬ i.1 < 1 := fun hlt ↦ hne0 (Fin.ext (Nat.lt_one_iff.mp hlt))
      simp [hi1]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hsum_nu, by omega, fun z ↦ ?_⟩
  rw [Finset.sum_eq_single ⟨0, hr_pos⟩]
  · dsimp [out]; simp
  · intro i _ hne0
    have hi1 : ¬ i.1 < 1 := fun hlt ↦ hne0 (Fin.ext (Nat.lt_one_iff.mp hlt))
    simp [hi1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Closed form of `faAlgorithm` on a depth-1 strict-threshold (`1 ≤ t < ps.length`) gate over
leaf nodes `ps`: returns `nu = ps.length`, `k = t`, and sums single fragments across `ps`. -/
theorem faAlgorithm_depth_one_eq_of_lt {P : Type*} {t : ℕ} {ps : List P}
    (ht1 : 1 ≤ t) (hlt : t < ps.length) :
    (faAlgorithm (.gate t (ps.map .leaf))).nu = ps.length ∧
      (faAlgorithm (.gate t (ps.map .leaf))).k = t ∧
      ∀ z : P, (faAlgorithm (.gate t (ps.map .leaf))).h z =
        ∑ a : Fin ps.length, (faAlgorithm (.leaf ps[a])).h z := by
  let r := ps.length
  have hlen : (ps.map AccessTree.leaf).length = r := List.length_map _
  let out : Fin r → FaOutput P := fun a ↦ faAlgorithm (.leaf ps[a])
  have hstep : faAlgorithm (.gate t (ps.map .leaf)) = faGateStep t r out := by
    rw [faAlgorithm_gate]
    refine faGateStep_congr t hlen fun a ↦ ?_
    simp [out, List.getElem_map]
  rw [hstep]
  have hρ : (fun a : Fin r ↦ ((out a).nu : ℚ) / ((out a).k : ℚ)) = fun _ ↦ 1 := by
    funext a; simp [out]
  have hσ : Tuple.sort (fun _ : Fin r ↦ (1 : ℚ)) = Equiv.refl (Fin r) :=
    Tuple.sort_eq_refl_iff_monotone.mpr monotone_const
  have hsStar : binsCutoff t r ((fun _ : Fin r ↦ (1 : ℚ)) ∘ Equiv.refl (Fin r)) = r := by
    change binsCutoff t r (fun _ : Fin r ↦ (1 : ℚ)) = r
    have hle : binsCutoff t r (fun _ : Fin r ↦ (1 : ℚ)) ≤ r := binsCutoff_le t r _
    rcases eq_or_lt_of_le hle with hEq | hs_lt
    · exact hEq
    · exfalso
      have hs1 : r - t + 1 ≤ binsCutoff t r (fun _ : Fin r ↦ (1 : ℚ)) :=
        le_binsCutoff ht1 hlt.le _
      have hprop := binsCutoff_lt_r_prop (fun _ : Fin r ↦ (1 : ℚ)) hs_lt
      rw [prefixSumFin_const_one hs_lt.le, mul_one] at hprop
      have hnat : binsCutoff t r (fun _ : Fin r ↦ (1 : ℚ)) ≤
          binsCutoff t r (fun _ : Fin r ↦ (1 : ℚ)) + t - r := by exact_mod_cast hprop
      omega
  have hlam : ((Finset.univ.filter fun i : Fin r ↦ i.1 < r).lcm
      fun i ↦ (out (Equiv.refl (Fin r) i)).k) = 1 :=
    Nat.dvd_antisymm (Finset.lcm_dvd fun i _ ↦ by simp [out]) (one_dvd _)
  rw [faGateStep_eq t r out hρ hσ hsStar hlam]
  dsimp only [Equiv.coe_refl, id_eq]
  have hnu : (∑ i : Fin r, (if i.1 < r then 1 / (out i).k else 0) * (out i).nu) = r := by
    have h1 : ∀ i : Fin r, (if i.1 < r then 1 / (out i).k else 0) * (out i).nu = 1 := fun i ↦ by
      simp [i.2, out]
    simp_rw [h1]; simp [r]
  refine ⟨hnu, by omega, fun z ↦ Finset.sum_congr rfl fun i _ ↦ ?_⟩
  simp [i.2, out]

/-- On a depth-1 strict-threshold partitioned gate (`ps.Nodup`, `1 ≤ t < ps.length`), every node in
`ps` receives `1` fragment and every node outside `ps` receives `0`. -/
theorem faAlgorithm_depth_one_h_of_lt_nodup {P : Type*} {t : ℕ} {ps : List P}
    (ht1 : 1 ≤ t) (hlt : t < ps.length) (hnd : ps.Nodup) (z : P) :
    (faAlgorithm (.gate t (ps.map .leaf))).h z = if z ∈ ps then 1 else 0 := by
  classical
  rw [(faAlgorithm_depth_one_eq_of_lt ht1 hlt).2.2 z]
  by_cases hz : z ∈ ps
  · rcases List.mem_iff_getElem.mp hz with ⟨n, hn, hEq⟩
    simp only [hz, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp [hEq]
    · intro a _ hne
      have hne_val : z ≠ ps[a] := fun hza ↦ by
        have ha : ps[a] = ps[a.1] := by simp
        have hEq_elem : ps[a.1] = ps[n] := ha.symm.trans (hza.symm.trans hEq.symm)
        exact hne (Fin.ext ((hnd.getElem_inj_iff).mp hEq_elem))
      exact faAlgorithm_leaf_h_of_ne hne_val
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hz, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ faAlgorithm_leaf_h_of_ne fun hEq ↦ ?_
    exact hz (hEq ▸ ps.getElem_mem a.2)

/-- Wrapping any valid access tree `T` in a unary `1`-out-of-`1` gate leaves `faAlgorithm`
unchanged. -/
theorem faAlgorithm_unary_gate {P : Type*} {T : AccessTree P} (hV : T.IsValid) :
    faAlgorithm (.gate 1 [T]) = faAlgorithm T := by
  rw [faAlgorithm_gate]
  let out : Fin 1 → FaOutput P := fun a ↦ faAlgorithm [T][a]
  change faGateStep 1 1 out = faAlgorithm T
  have hout0 : out 0 = faAlgorithm T := rfl
  have hk_pos : 0 < (faAlgorithm T).k := faAlgorithm_k_pos hV
  let ρ : Fin 1 → ℚ := fun a ↦ ((out a).nu : ℚ) / ((out a).k : ℚ)
  have hσ : Tuple.sort ρ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
  have hsStar : binsCutoff 1 1 (ρ ∘ Equiv.refl (Fin 1)) = 1 := by
    have h1 := le_binsCutoff (le_refl 1) (le_refl 1) (ρ ∘ Equiv.refl (Fin 1))
    have h2 := binsCutoff_le 1 1 (ρ ∘ Equiv.refl (Fin 1))
    omega
  have hS : (Finset.univ.filter fun i : Fin 1 ↦ i.1 < 1) = {0} := by
    ext i; fin_cases i; simp
  have hlam : ((Finset.univ.filter fun i : Fin 1 ↦ i.1 < 1).lcm
      fun i ↦ (out (Equiv.refl (Fin 1) i)).k) = (faAlgorithm T).k := by
    rw [hS, Finset.lcm_singleton, Equiv.refl_apply, hout0, normalize_eq]
  rw [faGateStep_eq 1 1 out rfl hσ hsStar hlam]
  ext : 1
  · rw [Fintype.sum_unique]
    dsimp only [Equiv.coe_refl, id_eq]
    simp [hout0, Nat.div_self hk_pos]
  · simp
  · funext z
    change (∑ i : Fin 1, (if i.1 < 1 then (faAlgorithm T).k / (out i).k else 0) * (out i).h z) =
      (faAlgorithm T).h z
    rw [Fintype.sum_unique]
    simp [hout0, Nat.div_self hk_pos]

/-- Invariance of `faAlgorithm` under canonical unary-gate depth padding `padToDepth L` on any
valid access tree `T`. -/
@[simp] theorem faAlgorithm_padToDepth {P : Type*} {T : AccessTree P} (hV : T.IsValid) (L : ℕ) :
    faAlgorithm (T.padToDepth L) = faAlgorithm T := by
  induction T using AccessTree.induct generalizing L with
  | leaf p =>
    induction L with
    | zero => rfl
    | succ L ihL =>
      have hstep : (AccessTree.leaf p).padToDepth (L + 1) =
          .gate 1 [(AccessTree.leaf p).padToDepth L] := rfl
      have hVp : (AccessTree.leaf p).IsValid := trivial
      rw [hstep, faAlgorithm_unary_gate (hVp.padToDepth L), ihL]
  | gate t ts ih =>
    cases L with
    | zero => rfl
    | succ L =>
      rw [AccessTree.isValid_gate] at hV; rcases hV with ⟨_, _, hVch⟩
      rw [AccessTree.padToDepth_succ_gate, faAlgorithm_gate, faAlgorithm_gate]
      have hlen : (ts.map (AccessTree.padToDepth L)).length = ts.length := List.length_map _
      refine faGateStep_congr t hlen fun a ↦ ?_
      have hget : (ts.map (AccessTree.padToDepth L))[a] = (ts[Fin.cast hlen a]).padToDepth L := by
        simp [List.getElem_map]
      rw [hget]
      exact ih ts[Fin.cast hlen a] (ts.getElem_mem _) (hVch _ (ts.getElem_mem _)) L

/-! ### Section 7.3: Inductive `(LPP)` optimality and globally optimal codes (Theorem 11) -/

/-- Normalized rational incidence-LP solution vector `p ↦ (faAlgorithm T).h p / (faAlgorithm T).k`
produced by `faAlgorithm` on `T`. -/
@[expose] noncomputable def faRatSol {P : Type*} (T : AccessTree P) (p : P) : ℚ :=
  ((faAlgorithm T).h p : ℚ) / ((faAlgorithm T).k : ℚ)

/-- Every coordinate of `faRatSol T` is nonnegative. -/
theorem faRatSol_nonneg {P : Type*} (T : AccessTree P) (p : P) : 0 ≤ faRatSol T p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every node outside `T.leaves` receives `0` weight under `faRatSol T`. -/
theorem faRatSol_eq_zero_of_not_mem_leaves {P : Type*} {T : AccessTree P} {p : P}
    (hp : p ∉ T.leaves) : faRatSol T p = 0 := by
  simp [faRatSol, faAlgorithm_h_eq_zero_of_not_mem_leaves hp]

/-- Over a finite node set `P`, the coordinate sum of `faRatSol T` equals the expansion ratio
`((faAlgorithm T).nu : ℚ) / (faAlgorithm T).k`. -/
theorem sum_faRatSol {P : Type*} [Fintype P] (T : AccessTree P) :
    ∑ p : P, faRatSol T p = ((faAlgorithm T).nu : ℚ) / ((faAlgorithm T).k : ℚ) := by
  simp only [faRatSol, ← Finset.sum_div, ← Nat.cast_sum, faAlgorithm_sum_h]

private lemma isThresholdBinFeasible_comp_perm {K : Type*} [AddCommMonoid K] [One K] [LE K]
    {t r : ℕ} {γ : Fin r → K} (hγ : IsThresholdBinFeasible t r γ) (σ : Equiv.Perm (Fin r)) :
    IsThresholdBinFeasible t r (γ ∘ σ) := by
  refine ⟨fun J hJc ↦ ?_, fun i ↦ hγ.nonneg (σ i)⟩
  have hcard : (J.map σ.toEmbedding).card = t := (Finset.card_map _).trans hJc
  simpa [Finset.sum_map] using hγ.one_le_sum hcard

private lemma isThresholdBinOptimal_comp_symm {t r : ℕ} {ρ γ₀ : Fin r → ℚ}
    (σ : Equiv.Perm (Fin r)) (hOpt : IsThresholdBinOptimal t r (ρ ∘ σ) γ₀) :
    IsThresholdBinOptimal t r ρ (γ₀ ∘ σ.symm) := by
  refine ⟨isThresholdBinFeasible_comp_perm hOpt.1 σ.symm, fun γ' hγ' ↦ ?_⟩
  have hle := hOpt.2 (γ' ∘ σ) (isThresholdBinFeasible_comp_perm hγ' σ)
  have hL : (∑ a : Fin r, γ₀ (σ.symm a) * ρ a) = ∑ i : Fin r, γ₀ i * ρ (σ i) :=
    (Equiv.sum_comp σ fun a ↦ γ₀ (σ.symm a) * ρ a).symm.trans <|
      Finset.sum_congr rfl fun i _ ↦ by simp
  have hR : (∑ i : Fin r, γ' (σ i) * (ρ ∘ σ) i) = ∑ a : Fin r, γ' a * ρ a :=
    Equiv.sum_comp σ fun a ↦ γ' a * ρ a
  exact hL.trans_le (hle.trans_eq hR)

/-- On every valid partitioned access tree `T` over a finite node set `P`, `faRatSol T` satisfies
`IsLppOptimal T.toAccessStructure` with objective value `(faAlgorithm T).nu / (faAlgorithm T).k`. -/
theorem isLppOptimal_faRatSol {P : Type*} [Fintype P] {T : AccessTree P}
    (hV : T.IsValid) (hP : T.IsPartitioned) :
    IsLppOptimal T.toAccessStructure (faRatSol T) ∧
      (∑ p : P, faRatSol T p) = ((faAlgorithm T).nu : ℚ) / ((faAlgorithm T).k : ℚ) := by
  refine ⟨?_, sum_faRatSol T⟩
  induction T using AccessTree.induct with
  | leaf q =>
    classical
    rw [AccessTree.toAccessStructure_leaf, isLppOptimal_iff]
    have hsol : ∀ p : P, faRatSol (.leaf q) p = if p = q then 1 else 0 := fun p ↦ by
      simp only [faRatSol, faAlgorithm_leaf_h_ite, faAlgorithm_leaf_k, Nat.cast_one, div_one]
      split_ifs <;> simp
    refine ⟨isLppFeasible_iff.mpr ⟨?_, fun p ↦ faRatSol_nonneg _ p⟩, fun y' hy' ↦ ?_⟩
    · rintro A rfl
      have h1 : (∑ p : P, if p ∈ ({q} : Set P) then faRatSol (.leaf q) p else 0) = 1 := by
        have hcongr : (∑ p : P, if p ∈ ({q} : Set P) then faRatSol (.leaf q) p else 0) =
            ∑ p : P, if p = q then (1 : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hsol p]
          by_cases hp : p = q <;> simp [hp]
        rw [hcongr]; simp
      exact h1.symm.le
    · rw [sum_faRatSol]; simp only [faAlgorithm_leaf_nu, faAlgorithm_leaf_k, Nat.cast_one, div_one]
      refine (hy'.one_le_sum (Set.mem_singleton {q})).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      split_ifs
      · exact le_rfl
      · exact hy'.nonneg p
  | gate t ts ih =>
    have hVg := hV; rw [AccessTree.isValid_gate] at hVg; rcases hVg with ⟨ht1, htr, hVch⟩
    let r := ts.length
    let out : Fin r → FaOutput P := fun a ↦ faAlgorithm ts[a]
    let ρ : Fin r → ℚ := fun a ↦ ((out a).nu : ℚ) / ((out a).k : ℚ)
    let σ : Equiv.Perm (Fin r) := Tuple.sort ρ
    let sStar : ℕ := binsCutoff t r (ρ ∘ σ)
    let S : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.1 < sStar
    let lam : ℕ := S.lcm fun i ↦ (out (σ i)).k
    let α : Fin r → ℕ := fun i ↦ if i.1 < sStar then lam / (out (σ i)).k else 0
    have hy_opt : ∀ a : Fin r, IsLppOptimal ts[a].toAccessStructure (faRatSol ts[a]) ∧
        ∀ p : P, p ∉ ts[a].leaves → faRatSol ts[a] p = 0 := fun a ↦
      ⟨ih ts[a] (ts.getElem_mem a.2) (hVch ts[a] (ts.getElem_mem a.2))
        (hP.of_mem_children (ts.getElem_mem a.2)),
       fun _ hp ↦ faRatSol_eq_zero_of_not_mem_leaves hp⟩
    have hsum_child : (fun a : Fin r ↦ ∑ p : P, faRatSol ts[a] p) = ρ := by
      funext a; exact sum_faRatSol ts[a]
    have hbin_sorted : IsThresholdBinOptimal t r (ρ ∘ σ) (binsOptVec t r (ρ ∘ σ)) :=
      isThresholdBinOptimal_binsOptVec ht1 htr
        (fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Tuple.monotone_sort ρ)
    let γ : Fin r → ℚ := binsOptVec t r (ρ ∘ σ) ∘ σ.symm
    have hbin_γ : IsThresholdBinOptimal t r (fun a : Fin r ↦ ∑ p : P, faRatSol ts[a] p) γ := by
      rw [hsum_child]
      exact isThresholdBinOptimal_comp_symm σ hbin_sorted
    obtain ⟨hCombOpt, -⟩ := lemma9_optimal_iff_reduced hV hP hy_opt hbin_γ
    have hs1 : r - t + 1 ≤ sStar := le_binsCutoff ht1 htr (ρ ∘ σ)
    have hk_sub_pos : ∀ a : Fin r, 0 < (out a).k := fun a ↦
      faAlgorithm_k_pos (hVch ts[a] (ts.getElem_mem a.2))
    have hlam_pos : 0 < lam := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      rw [Finset.lcm_eq_zero_iff] at h0
      rcases h0 with ⟨i, _, hi0⟩
      exact (hk_sub_pos (σ i)).ne' hi0
    have hlam0 : (lam : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hlam_pos.ne'
    have hks0 : ((sStar + t - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsol_eq : (fun p : P ↦ ∑ a : Fin r, γ a * faRatSol ts[a] p) =
        faRatSol (.gate t ts) := by
      funext p
      have hreindex : (∑ a : Fin r, γ a * faRatSol ts[a] p) =
          ∑ i : Fin r, binsOptVec t r (ρ ∘ σ) i * faRatSol ts[σ i] p :=
        (Equiv.sum_comp σ fun a ↦ γ a * faRatSol ts[a] p).symm.trans <|
          Finset.sum_congr rfl fun i _ ↦ by simp [γ]
      rw [hreindex, faRatSol, faAlgorithm_gate]; dsimp only [faGateStep]
      change (∑ i : Fin r, binsOptVec t r (ρ ∘ σ) i * faRatSol ts[σ i] p) =
        ((∑ i : Fin r, α i * (out (σ i)).h p : ℕ) : ℚ) / (((sStar + t - r) * lam : ℕ) : ℚ)
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hopt : binsOptVec t r (ρ ∘ σ) i =
          if i.1 < sStar then 1 / ((sStar + t - r : ℕ) : ℚ) else 0 := rfl
      rw [hopt]
      by_cases hi : i.1 < sStar
      · simp only [hi, ↓reduceIte]
        have hdvd : (out (σ i)).k ∣ lam :=
          Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        have hki0 : ((out (σ i)).k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hk_sub_pos (σ i)).ne'
        have hα_cast : (α i : ℚ) = (lam : ℚ) / ((out (σ i)).k : ℚ) := by
          simp only [α, hi, ↓reduceIte, Nat.cast_div hdvd hki0]
        rw [faRatSol]
        change (1 / ((sStar + t - r : ℕ) : ℚ)) *
            (((out (σ i)).h p : ℚ) / ((out (σ i)).k : ℚ)) =
          ((α i * (out (σ i)).h p : ℕ) : ℚ) / (((sStar + t - r) * lam : ℕ) : ℚ)
        rw [Nat.cast_mul, hα_cast, Nat.cast_mul]
        field_simp [hlam0, hks0, hki0]
      · simp [α, hi]
    rwa [hsol_eq] at hCombOpt

/-- Simultaneous real `IsLppOptimal` optimality of `faRatSol T` on any valid partitioned access
tree `T`. -/
theorem isLppOptimal_faRatSol_real {P : Type*} [Fintype P] {T : AccessTree P}
    (hV : T.IsValid) (hP : T.IsPartitioned) :
    IsLppOptimal T.toAccessStructure (fun p ↦ (faRatSol T p : ℝ)) :=
  isLppOptimal_real_iff_rat.mpr (isLppOptimal_faRatSol hV hP).1

/-- Reed–Solomon MDS-backed `[(faAlgorithm T).nu, (faAlgorithm T).k]`-linear monotone erasure code
constructed from `faAlgorithm T` over any field `F` with evaluation points
`α : Fin (faAlgorithm T).nu ↪ F`. -/
@[expose] noncomputable def faMdsCode {F P : Type*} [Field F] [Fintype P] {T : AccessTree P}
    (hV : T.IsValid) (α : Fin (faAlgorithm T).nu ↪ F) :
    LinearMonotoneErasureCode F P (faAlgorithm T).k (faAlgorithm T).nu :=
  reedSolomonLinearCode (faAlgorithm_k_le_nu hV) α
    (blockColAssign (faAlgorithm T).h ∘ finCongr (faAlgorithm_sum_h T).symm)

/-- Node `p` receives `(faAlgorithm T).h p` generator columns in `faMdsCode hV α`. -/
@[simp] theorem fragSize_faMdsCode {F P : Type*} [Field F] [Fintype P] {T : AccessTree P}
    (hV : T.IsValid) (α : Fin (faAlgorithm T).nu ↪ F) (p : P) :
    (faMdsCode hV α).fragSize p = (faAlgorithm T).h p := by
  rw [LinearMonotoneErasureCode.fragSize_def]
  let ec := finCongr (faAlgorithm_sum_h T).symm
  let ef : {j : Fin (faAlgorithm T).nu // (faMdsCode hV α).colAssign j = p} ≃
      {j : Fin (∑ q : P, (faAlgorithm T).h q) // blockColAssign (faAlgorithm T).h j = p} :=
    { toFun := fun j ↦ ⟨ec j.1, j.2⟩
      invFun := fun j ↦ ⟨ec.symm j.1, by
        have hcol : (faMdsCode hV α).colAssign (ec.symm j.1) =
            blockColAssign (faAlgorithm T).h (ec (ec.symm j.1)) := rfl
        rw [hcol, ec.apply_symm_apply, j.2]⟩
      left_inv := fun j ↦ Subtype.ext (ec.symm_apply_apply j.1)
      right_inv := fun j ↦ Subtype.ext (ec.apply_symm_apply j.1) }
  exact (Nat.card_congr ef).trans (card_blockColAssign_eq (faAlgorithm T).h p)

/-- Completeness and global overhead optimality of `faMdsCode hV α` on any valid partitioned
access tree `T`. -/
theorem faMdsCode_optimal_parameters {F P : Type*} [Field F] [Fintype P] {T : AccessTree P}
    (hV : T.IsValid) (hP : T.IsPartitioned) (α : Fin (faAlgorithm T).nu ↪ F) :
    (faMdsCode hV α).IsComplete T.toAccessStructure ∧
      (∀ p : P, (faMdsCode hV α).fragSize p = (faAlgorithm T).h p) ∧
      (faMdsCode hV α).overhead =
        (((faAlgorithm T).nu : ℝ) - ((faAlgorithm T).k : ℝ)) / ((faAlgorithm T).k : ℝ) ∧
      ∀ {F' : Type*} [Field F'] {k' m' : ℕ} (C' : LinearMonotoneErasureCode F' P k' m'),
        0 < k' → C'.IsComplete T.toAccessStructure → (faMdsCode hV α).overhead ≤ C'.overhead := by
  have hk_pos : 0 < (faAlgorithm T).k := faAlgorithm_k_pos hV
  have hk0Q : (0 : ℚ) < ((faAlgorithm T).k : ℚ) := Nat.cast_pos.mpr hk_pos
  obtain ⟨hOpt, hSum⟩ := isLppOptimal_faRatSol hV hP
  refine ⟨?_, fragSize_faMdsCode hV α, rfl, fun C' hk' hcomp' ↦ ?_⟩
  · rw [(faMdsCode hV α).isComplete_iff_forall_isSufficient]
    intro A hA
    rw [faMdsCode, isSufficient_reedSolomonLinearCode_iff hk_pos (faAlgorithm_k_le_nu hV) α _ A,
      ← Nat.card_coe_set_eq]
    change (faAlgorithm T).k ≤
      Nat.card {j : Fin (faAlgorithm T).nu // (faMdsCode hV α).colAssign j ∈ A}
    rw [(faMdsCode hV α).card_cols_eq_sum_fragSize A]
    simp_rw [fragSize_faMdsCode hV α]
    have h1 := hOpt.isLppFeasible.one_le_sum hA
    have hEq : (∑ p : P, if p ∈ A then faRatSol T p else 0) =
        ((∑ p : P, if p ∈ A then (faAlgorithm T).h p else 0 : ℕ) : ℚ) /
          ((faAlgorithm T).k : ℚ) := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p ∈ A <;> simp [hp, faRatSol]
    rw [hEq, one_le_div hk0Q] at h1
    exact_mod_cast h1
  · have hle := sum_sub_one_le_overhead_of_isLppOptimal hOpt C' hk' hcomp'
    have hov : (faMdsCode hV α).overhead = (∑ p : P, (faRatSol T p : ℝ)) - 1 := by
      have hcast : (∑ p : P, (faRatSol T p : ℝ)) = ((∑ p : P, faRatSol T p : ℚ) : ℝ) := by
        push_cast; rfl
      apply add_right_cancel (b := 1)
      rw [(faMdsCode hV α).overhead_add_one hk_pos, sub_add_cancel, hcast, hSum]
      push_cast; rfl
    exact hov ▸ hle

/-- Canonical `[(faAlgorithm T).nu, (faAlgorithm T).k]`-linear monotone erasure code over any
finite field `F` satisfying `(faAlgorithm T).nu ≤ Nat.card F`. -/
@[expose] noncomputable def faFieldCode {F P : Type*} [Field F] [Finite F] [Fintype P]
    {T : AccessTree P} (hV : T.IsValid) (hF : (faAlgorithm T).nu ≤ Nat.card F) :
    LinearMonotoneErasureCode F P (faAlgorithm T).k (faAlgorithm T).nu :=
  faMdsCode hV ((Fin.castLEEmb hF).trans (Finite.equivFin F).symm.toEmbedding)

/-- Completeness and global overhead optimality of `faFieldCode hV hF` over any sufficiently large
finite field `F`. -/
theorem faFieldCode_optimal_parameters {F P : Type*} [Field F] [Finite F] [Fintype P]
    {T : AccessTree P} (hV : T.IsValid) (hP : T.IsPartitioned)
    (hF : (faAlgorithm T).nu ≤ Nat.card F) :
    (faFieldCode hV hF).IsComplete T.toAccessStructure ∧
      (∀ p : P, (faFieldCode hV hF).fragSize p = (faAlgorithm T).h p) ∧
      (faFieldCode hV hF).overhead =
        (((faAlgorithm T).nu : ℝ) - ((faAlgorithm T).k : ℝ)) / ((faAlgorithm T).k : ℝ) ∧
      ∀ {F' : Type*} [Field F'] {k' m' : ℕ} (C' : LinearMonotoneErasureCode F' P k' m'),
        0 < k' → C'.IsComplete T.toAccessStructure → (faFieldCode hV hF).overhead ≤ C'.overhead :=
  faMdsCode_optimal_parameters hV hP _

/-- Unconditional `[(faAlgorithm T).nu, (faAlgorithm T).k]`-linear monotone erasure code over the
prime-power finite field `GaloisField 2 (max 1 (faAlgorithm T).nu)` constructed by `faAlgorithm`. -/
@[expose] noncomputable def faCode {P : Type*} [Fintype P] {T : AccessTree P} (hV : T.IsValid) :
    LinearMonotoneErasureCode (GaloisField 2 (max 1 (faAlgorithm T).nu)) P
      (faAlgorithm T).k (faAlgorithm T).nu :=
  faMdsCode hV (galoisFieldEmb (faAlgorithm T).nu)

/-- Node `p` receives `(faAlgorithm T).h p` generator columns in `faCode hV`. -/
@[simp] theorem fragSize_faCode {P : Type*} [Fintype P] {T : AccessTree P}
    (hV : T.IsValid) (p : P) : (faCode hV).fragSize p = (faAlgorithm T).h p :=
  fragSize_faMdsCode hV _ p

/-- Global parameter optimality of `faAlgorithm` and `faCode` on any valid partitioned access tree:
`faCode hV` is a complete `[(faAlgorithm T).nu, (faAlgorithm T).k]`-linear monotone erasure code
for `T.toAccessStructure` with overhead
`((faAlgorithm T).nu - (faAlgorithm T).k) / (faAlgorithm T).k`, minimizing storage overhead across
all fields `F'` and all positive-dimension linear monotone erasure codes `C'`. -/
theorem faCode_optimal_parameters {P : Type*} [Fintype P] {T : AccessTree P}
    (hV : T.IsValid) (hP : T.IsPartitioned) :
    (faCode hV).IsComplete T.toAccessStructure ∧
      (∀ p : P, (faCode hV).fragSize p = (faAlgorithm T).h p) ∧
      (faCode hV).overhead =
        (((faAlgorithm T).nu : ℝ) - ((faAlgorithm T).k : ℝ)) / ((faAlgorithm T).k : ℝ) ∧
      ∀ {F' : Type*} [Field F'] {k' m' : ℕ} (C' : LinearMonotoneErasureCode F' P k' m'),
        0 < k' → C'.IsComplete T.toAccessStructure → (faCode hV).overhead ≤ C'.overhead :=
  faMdsCode_optimal_parameters hV hP _

/-- Specialization of global parameter optimality to balanced `L`-level full partitioned access
trees (`IsFullPartitionedTree T`, `T.IsBalanced L`). -/
theorem optimal_parameters_fullPartitioned_balanced {P : Type*} [Fintype P] {L : ℕ}
    {T : AccessTree P} (hFP : IsFullPartitionedTree T) (hB : T.IsBalanced L) :
    T.levelVertexCount L = Fintype.card P ∧
      0 < (faAlgorithm T).k ∧
      (faAlgorithm T).k ≤ (faAlgorithm T).nu ∧
      (faCode hFP.isValid).IsComplete T.toAccessStructure ∧
      (∀ p : P, (faCode hFP.isValid).fragSize p = (faAlgorithm T).h p) ∧
      (faCode hFP.isValid).overhead =
        (((faAlgorithm T).nu : ℝ) - ((faAlgorithm T).k : ℝ)) / ((faAlgorithm T).k : ℝ) ∧
      ∀ {F' : Type*} [Field F'] {k' m' : ℕ} (C' : LinearMonotoneErasureCode F' P k' m'),
        0 < k' → C'.IsComplete T.toAccessStructure →
          (faCode hFP.isValid).overhead ≤ C'.overhead := by
  refine ⟨hB.levelVertexCount_eq_length_leaves.trans hFP.length_leaves_eq_card,
    faAlgorithm_k_pos hFP.isValid, faAlgorithm_k_le_nu hFP.isValid, ?_⟩
  exact faCode_optimal_parameters hFP.isValid hFP.isPartitioned

/-! ### Section 7.2, Example 5: Nine-node two-level partitioned access tree (Figure 4) -/

/-- First depth-1 child subtree `Θ_3^3(p_1, p_2, p_3)` on `{0, 1, 2} ⊆ Fin 9`. -/
@[expose] def example5Subtree1 : AccessTree (Fin 9) :=
  .gate 3 ([0, 1, 2].map .leaf)

/-- Second depth-1 child subtree `Θ_2^3(p_4, p_5, p_6)` on `{3, 4, 5} ⊆ Fin 9`. -/
@[expose] def example5Subtree2 : AccessTree (Fin 9) :=
  .gate 2 ([3, 4, 5].map .leaf)

/-- Third depth-1 child subtree `Θ_1^3(p_7, p_8, p_9)` on `{6, 7, 8} ⊆ Fin 9`. -/
@[expose] def example5Subtree3 : AccessTree (Fin 9) :=
  .gate 1 ([6, 7, 8].map .leaf)

/-- Nine-node two-level partitioned access tree
`Θ_2^3(Θ_3^3(p_1, p_2, p_3), Θ_2^3(p_4, p_5, p_6), Θ_1^3(p_7, p_8, p_9))` on `Fin 9`. -/
@[expose] def example5Tree : AccessTree (Fin 9) :=
  .gate 2 [example5Subtree1, example5Subtree2, example5Subtree3]

/-- `example5Tree` is a balanced depth-`2` full partitioned access tree on `Fin 9`. -/
theorem isFullPartitionedTree_example5Tree :
    IsFullPartitionedTree example5Tree ∧ example5Tree.IsBalanced 2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [example5Tree, example5Subtree1, example5Subtree2, example5Subtree3]
  · rw [AccessTree.isPartitioned_iff]
    decide
  · intro p; fin_cases p <;> decide
  · simp [example5Tree, example5Subtree1, example5Subtree2, example5Subtree3]

/-- Evaluation of `faAlgorithm` on the three depth-1 subtrees of `example5Tree`, returning
`(1, 1)`, `(3, 2)`, and `(3, 1)` respectively. -/
theorem faAlgorithm_example5Subtrees :
    ((faAlgorithm example5Subtree1).nu = 1 ∧ (faAlgorithm example5Subtree1).k = 1 ∧
      ∀ z : Fin 9, (faAlgorithm example5Subtree1).h z = if z = 0 then 1 else 0) ∧
    ((faAlgorithm example5Subtree2).nu = 3 ∧ (faAlgorithm example5Subtree2).k = 2 ∧
      ∀ z : Fin 9, (faAlgorithm example5Subtree2).h z =
        if z ∈ ([3, 4, 5] : List (Fin 9)) then 1 else 0) ∧
    ((faAlgorithm example5Subtree3).nu = 3 ∧ (faAlgorithm example5Subtree3).k = 1 ∧
      ∀ z : Fin 9, (faAlgorithm example5Subtree3).h z =
        if z ∈ ([6, 7, 8] : List (Fin 9)) then 1 else 0) := by
  have h1 := faAlgorithm_depth_one_eq_of_eq (ps := ([0, 1, 2] : List (Fin 9))) (by decide)
  have h2 := faAlgorithm_depth_one_eq_of_lt (t := 2) (ps := ([3, 4, 5] : List (Fin 9)))
    (by omega) (by decide)
  have h2h := faAlgorithm_depth_one_h_of_lt_nodup (t := 2) (ps := ([3, 4, 5] : List (Fin 9)))
    (by omega) (by decide) (by decide)
  have h3 := faAlgorithm_depth_one_eq_of_lt (t := 1) (ps := ([6, 7, 8] : List (Fin 9)))
    (by omega) (by decide)
  have h3h := faAlgorithm_depth_one_h_of_lt_nodup (t := 1) (ps := ([6, 7, 8] : List (Fin 9)))
    (by omega) (by decide) (by decide)
  refine ⟨⟨h1.1, h1.2.1, fun z ↦ ?_⟩,
    ⟨h2.1, h2.2.1, fun z ↦ (h2h z).trans (ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))⟩,
    ⟨h3.1, h3.2.1, fun z ↦ (h3h z).trans (ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))⟩⟩
  simpa [example5Subtree1] using h1.2.2 z

/-- Exact worked evaluation of `faAlgorithm` on `example5Tree` and `example5Tree.padToDepth 3`:
yields `(nu, k) = (5, 2)` and fragment counts `![2, 0, 0, 1, 1, 1, 0, 0, 0]`. -/
theorem faAlgorithm_example5Tree :
    (faAlgorithm example5Tree).nu = 5 ∧
      (faAlgorithm example5Tree).k = 2 ∧
      (faAlgorithm (example5Tree.padToDepth 3)).nu = 5 ∧
      (faAlgorithm (example5Tree.padToDepth 3)).k = 2 ∧
      ∀ z : Fin 9, (faAlgorithm example5Tree).h z = ![2, 0, 0, 1, 1, 1, 0, 0, 0] z := by
  obtain ⟨⟨h1nu, h1k, h1h⟩, ⟨h2nu, h2k, h2h⟩, ⟨h3nu, h3k, h3h⟩⟩ := faAlgorithm_example5Subtrees
  have hpad : faAlgorithm (example5Tree.padToDepth 3) = faAlgorithm example5Tree :=
    faAlgorithm_padToDepth isFullPartitionedTree_example5Tree.1.isValid 3
  have heval : faAlgorithm example5Tree =
      { nu := 5, k := 2, h := ![2, 0, 0, 1, 1, 1, 0, 0, 0] } := by
    rw [example5Tree, faAlgorithm_gate]
    let ts : List (AccessTree (Fin 9)) := [example5Subtree1, example5Subtree2, example5Subtree3]
    let out : Fin 3 → FaOutput (Fin 9) := fun a ↦ faAlgorithm ts[a]
    change faGateStep 2 3 out = _
    have hout0 : out 0 = faAlgorithm example5Subtree1 := rfl
    have hout1 : out 1 = faAlgorithm example5Subtree2 := rfl
    have hout2 : out 2 = faAlgorithm example5Subtree3 := rfl
    have hρ : (fun a : Fin 3 ↦ ((out a).nu : ℚ) / ((out a).k : ℚ)) = ![(1 : ℚ), 3 / 2, 3] := by
      ext a; fin_cases a
      · simp [hout0, h1nu, h1k]
      · simp [hout1, h2nu, h2k]
      · simp [hout2, h3nu, h3k]
    have hmono : Monotone ![(1 : ℚ), 3 / 2, 3] :=
      Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num
    have hσ : Tuple.sort ![(1 : ℚ), 3 / 2, 3] = Equiv.refl (Fin 3) :=
      Tuple.sort_eq_refl_iff_monotone.mpr hmono
    have hsStar : binsCutoff 2 3 (![(1 : ℚ), 3 / 2, 3] ∘ Equiv.refl (Fin 3)) = 2 := by
      change binsCutoff 2 3 ![(1 : ℚ), 3 / 2, 3] = 2
      have hle2 : 2 ≤ binsCutoff 2 3 ![(1 : ℚ), 3 / 2, 3] :=
        le_binsCutoff (t := 2) (r := 3) (by omega) (by omega) _
      by_contra hne2
      obtain ⟨_, hlt⟩ :=
        binsCutoff_lt_imp ![(1 : ℚ), 3 / 2, 3] (by omega) (lt_of_le_of_ne hle2 (Ne.symm hne2))
      rw [prefixSumFin_succ _ (by omega), prefixSumFin_succ _ (by omega),
        prefixSumFin_zero] at hlt
      norm_num at hlt
    have hlam : ((Finset.univ.filter fun i : Fin 3 ↦ i.1 < 2).lcm
        fun i ↦ (out (Equiv.refl (Fin 3) i)).k) = 2 := by
      have hfk : (fun i : Fin 3 ↦ (out (Equiv.refl (Fin 3) i)).k) = ![1, 2, 1] := by
        ext i; fin_cases i
        · simp [hout0, h1k]
        · simp [hout1, h2k]
        · simp [hout2, h3k]
      rw [hfk]; decide
    rw [faGateStep_eq 2 3 out hρ hσ hsStar hlam]
    ext : 1
    · dsimp only [Equiv.coe_refl, id_eq]
      rw [Fin.sum_univ_three, hout0, hout1, hout2, h1nu, h1k, h2nu, h2k, h3nu, h3k]
      decide
    · norm_num
    · funext z
      change (∑ i : Fin 3, (if i.1 < 2 then 2 / (out i).k else 0) * (out i).h z) = _
      rw [Fin.sum_univ_three, hout0, hout1, hout2, h1k, h2k, h3k, h1h z, h2h z, h3h z]
      fin_cases z <;> decide
  rw [hpad, heval]
  exact ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩

/-- Local primality witness for `5`, enabling `Field (ZMod 5)` for the optimal `[5, 2]` code on
`example5Tree`. -/
local instance instFactPrimeFiveOptimal : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Optimal `[5, 2]`-linear monotone erasure code over `ZMod 5` produced by `faAlgorithm` on
`example5Tree`, achieving optimal storage overhead `3 / 2`. -/
theorem exists_example5_optimal_code :
    ∃ C : LinearMonotoneErasureCode (ZMod 5) (Fin 9) 2 5,
      C.IsComplete example5Tree.toAccessStructure ∧
        (∀ z : Fin 9, C.fragSize z = ![2, 0, 0, 1, 1, 1, 0, 0, 0] z) ∧
        C.overhead = (3 : ℝ) / 2 ∧
        ∀ {F' : Type*} [Field F'] {k' m' : ℕ} (C' : LinearMonotoneErasureCode F' (Fin 9) k' m'),
          0 < k' → C'.IsComplete example5Tree.toAccessStructure → C.overhead ≤ C'.overhead := by
  obtain ⟨hFP, _⟩ := isFullPartitionedTree_example5Tree
  obtain ⟨hnu, hk, -, -, hh⟩ := faAlgorithm_example5Tree
  have hcard : (faAlgorithm example5Tree).nu ≤ Nat.card (ZMod 5) := by
    rw [hnu, Nat.card_zmod]
  obtain ⟨hComp, hFrag, hOv, hMin⟩ :=
    faFieldCode_optimal_parameters (F := ZMod 5) hFP.isValid hFP.isPartitioned hcard
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = faFieldCode (F := ZMod 5) hFP.isValid hcard := ⟨_, rfl⟩
  rw [← hC₀] at hComp hFrag hOv hMin
  have hov0 : C₀.overhead = (3 : ℝ) / 2 := by rw [hOv, hnu, hk]; norm_num
  have hFrag0 : ∀ z : Fin 9, C₀.fragSize z = ![2, 0, 0, 1, 1, 1, 0, 0, 0] z :=
    fun z ↦ (hFrag z).trans (hh z)
  clear hC₀ hcard hOv hFrag
  revert C₀
  rw [hk, hnu]
  intro C₀ hMin hComp hov0 hFrag0
  exact ⟨C₀, hComp, hFrag0, hov0, hMin⟩

end Papers.arxiv_2605_22426

end
