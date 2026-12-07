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

public import Papers.arxiv_2605_22426.MatrixConstruction
public import Papers.arxiv_2605_22426.PartitionedAccess

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Dimensions, Storage Overhead, and Figure 2 Analysis

This module formalizes the Figure 2 worked example in Section 5 (lines 697–827) and the matrix
dimension and storage-overhead analysis in Section 5.2 (Theorem 5 and Proposition 6,
lines 939–988) of Vivien Bammert, Annalisa Cimatti, Orestis Alpos, Giuliano Losa, and Christian
Cachin, *"Monotone Erasure Codes"*, `arXiv:2605.22426v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_22426.AccessTree.leafPathProds`,
  `Papers.arxiv_2605_22426.matrixRows_eq_foldr_lcm_leafPathProds`,
  `Papers.arxiv_2605_22426.matrixCols_rat_eq_sum_leafPathProds_mul`,
  `Papers.arxiv_2605_22426.matrixConstructionCode_overhead_eq_sum_leafPathProds_sub_one`:
  general root-to-leaf threshold products, exact dimensions, overhead, and `padToDepth` invariance.
* `Papers.arxiv_2605_22426.AccessTree.IsLeafGate`,
  `Papers.arxiv_2605_22426.AccessTree.IsLayeredGateTree`,
  `Papers.arxiv_2605_22426.AccessTree.leafGatePairs`,
  `Papers.arxiv_2605_22426.AccessTree.leafGateRatio`: leaf-parent gates `V = {v_1, ..., v_δ}`,
  layered gate trees, and per-gate ratios `ψ_i = y_{v_i} / ∏_{v ∈ R_{v_i}} x_v`.
* `Papers.arxiv_2605_22426.matrixRows_eq_foldr_lcm_leafGatePairs`,
  `Papers.arxiv_2605_22426.matrixCols_rat_eq_sum_leafGateRatio_mul`,
  `Papers.arxiv_2605_22426.matrixRows_eq_foldr_lcm_leafGateRatio_den_of_coprime`,
  `Papers.arxiv_2605_22426.matrixConstructionCode_overhead_eq_sum_leafGateRatio_sub_one`,
  `Papers.arxiv_2605_22426.minPrimePowMatrixCode_overhead_eq_sum_leafGateRatio_sub_one`:
  Theorem 5 exact matrix dimensions and Proposition 6 unconditional storage overhead.
* `Papers.arxiv_2605_22426.fig2Tree`, `Papers.arxiv_2605_22426.fig2Code`,
  `Papers.arxiv_2605_22426.fig2_matrices_and_block_structure`,
  `Papers.arxiv_2605_22426.fig2_theorem5_reduced_den_counterexample`: Figure 2 worked example
  over `ZMod 3` and counterexample on `fig2Tree` to the reduced-denominator formula `lcm(den(ψ_j))`.

## Source correspondence

* Section 5, Figure 2 (`\label{fig:access_tree_efficient_construction}`, lines 697–827):
  `fig2Tree`, `fig2_subtree_dimensions`, `fig2_kronecker_lifts`, `fig2Code`, `fig2Code_isComplete`,
  `fig2Code_overhead`, `fig2Code_fragSize`, `fig2_matrices_and_block_structure`.
* Section 5.2, Theorem 5 (`\label{theo:size_of_matrix}`, lines 939–975) and depth-balancing remark
  (lines 934 & 946): `AccessTree.leafPathProds`, `matrixRows_eq_foldr_lcm_leafPathProds`,
  `matrixCols_rat_eq_sum_leafPathProds_mul`, `matrixRows_padToDepth`, `matrixCols_padToDepth`,
  `AccessTree.IsLeafGate`, `AccessTree.IsLayeredGateTree`,
  `AccessTree.IsBalanced.isLayeredGateTree`, `AccessTree.leafGatePairs`, `AccessTree.leafGateRatio`,
  `matrixRows_eq_foldr_lcm_leafGatePairs`, `matrixCols_rat_eq_sum_leafGateRatio_mul`,
  `matrixRows_eq_foldr_lcm_leafGateRatio_den_of_coprime`,
  `fig2_theorem5_reduced_den_counterexample`.
* Section 5.2, Proposition 6 (lines 978–988):
  `matrixConstructionCode_overhead_eq_sum_leafPathProds_sub_one`,
  `minPrimePowMatrixCode_overhead_eq_sum_leafPathProds_sub_one`,
  `matrixConstructionCode_overhead_eq_sum_leafGateRatio_sub_one`,
  `minPrimePowMatrixCode_overhead_eq_sum_leafGateRatio_sub_one`.

## Formalization Notes

* **Section 5.2, Theorem 5 (`\label{theo:size_of_matrix}`, `arXiv:2605.22426v1`, lines 941–943 vs.
  proof line 971 and Figure 2 lines 697–827)**: Theorem 5 states `k = lcm(den(ψ_j)_{j ∈ [δ]})`
  where `ψ_i = y_{v_i} / ∏_{v ∈ R_{v_i}} x_v`, whereas proof line 971 derives
  `k = lcm((∏_{v ∈ R_{v_ℓ}} x_v)_{ℓ ∈ [δ]})` from the unreduced path-threshold products. On Figure 2
  (`fig2Tree`), `leafGatePairs = [(3, 6), (3, 4), (3, 2)]` gives reduced ratios
  `ψ = ![1/2, 3/4, 3/2]` with `lcm(2, 4, 2) = 4 ≠ 12 = matrixRows fig2Tree` and
  `(∑_i ψ_i) · 4 = 11 ≠ 33 = matrixCols fig2Tree` (`fig2_theorem5_reduced_den_counterexample`),
  whereas the unreduced formula gives `lcm(6, 4, 2) = 12` and `(∑_i ψ_i) · 12 = 33`
  (`matrixRows_eq_foldr_lcm_leafGatePairs`, `matrixCols_rat_eq_sum_leafGateRatio_mul`). Under
  pairwise coprimality `gcd(y_{v_i}, ∏_{v ∈ R_{v_i}} x_v) = 1`, both formulas agree
  (`matrixRows_eq_foldr_lcm_leafGateRatio_den_of_coprime`). Proposition 6 (`β = ∑_{i=1}^δ ψ_i - 1`,
  lines 980–988) holds unconditionally because `k_T > 0` cancels in `(m - k_T) / k_T`
  (`matrixConstructionCode_overhead_eq_sum_leafGateRatio_sub_one`).
-/

public section

namespace Papers.arxiv_2605_22426

open scoped Matrix Kronecker

/-! ### Section 5.2: General leaf-occurrence path products, dimensions, and overhead -/

/-- Ordered list of root-to-leaf threshold products across all leaf occurrences of `T`: `[1]` on a
single leaf and multiplying each child path product by `t` at `.gate t ts`. -/
@[expose] def AccessTree.leafPathProds {P : Type*} : AccessTree P → List ℕ
  | .leaf _ => [1]
  | .gate t ts => leafPathProdsList t ts
where
  /-- Maps `(t * ·)` across `leafPathProds` of each child subtree and concatenates in order. -/
  leafPathProdsList (t : ℕ) : List (AccessTree P) → List ℕ
    | [] => []
    | U :: us => U.leafPathProds.map (t * ·) ++ leafPathProdsList t us

@[simp] theorem AccessTree.leafPathProds_leaf {P : Type*} (p : P) :
    (AccessTree.leaf p).leafPathProds = [1] := rfl
@[simp] theorem AccessTree.leafPathProds_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).leafPathProds = ts.flatMap fun U ↦ U.leafPathProds.map (t * ·) := by
  change AccessTree.leafPathProds.leafPathProdsList t ts = _
  induction ts with
  | nil => rfl
  | cons U us ih => simp [AccessTree.leafPathProds.leafPathProdsList, ih]
@[simp] theorem AccessTree.length_leafPathProds {P : Type*} (T : AccessTree P) :
    T.leafPathProds.length = T.leaves.length := by
  induction T using AccessTree.induct with
  | leaf _ => rfl
  | gate t ts ih =>
    rw [leafPathProds_gate, leaves_gate, List.length_flatMap, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun U hU ↦ by rw [List.length_map, ih U hU])

/-- Every valid access tree has a nonempty list of leaf path products. -/
theorem AccessTree.leafPathProds_ne_nil_of_isValid {P : Type*} {T : AccessTree P}
    (hT : T.IsValid) : T.leafPathProds ≠ [] := fun hnil ↦ by
  have hlen := congrArg List.length hnil
  rw [T.length_leafPathProds, List.length_nil] at hlen
  exact T.leaves_ne_nil_of_isValid hT (List.eq_nil_of_length_eq_zero hlen)

/-- Every root-to-leaf threshold product of a valid access tree is strictly positive. -/
theorem AccessTree.pos_of_mem_leafPathProds {P : Type*} {T : AccessTree P} (hT : T.IsValid)
    {d : ℕ} (hd : d ∈ T.leafPathProds) : 0 < d := by
  induction T using AccessTree.induct generalizing d with
  | leaf _ => rw [leafPathProds_leaf, List.mem_singleton] at hd; omega
  | gate t ts ih =>
    rw [isValid_gate] at hT; rcases hT with ⟨ht1, _, hValid⟩
    rw [leafPathProds_gate, List.mem_flatMap] at hd; rcases hd with ⟨U, hU, hdU⟩
    rcases List.mem_map.mp hdU with ⟨d', hd', rfl⟩
    exact Nat.mul_pos ht1 (ih U hU (hValid U hU) hd')

private lemma foldr_lcm_append (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr Nat.lcm 1 = Nat.lcm (l₁.foldr Nat.lcm 1) (l₂.foldr Nat.lcm 1) := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => rw [List.cons_append, List.foldr_cons, ih, List.foldr_cons, Nat.lcm_assoc]
private lemma foldr_lcm_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).foldr Nat.lcm 1 =
      l.foldr (fun x acc ↦ Nat.lcm ((f x).foldr Nat.lcm 1) acc) 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, foldr_lcm_append, ih, List.foldr_cons]
private lemma foldr_lcm_map_mul (t : ℕ) {l : List ℕ} (hl : l ≠ []) :
    (l.map (t * ·)).foldr Nat.lcm 1 = t * l.foldr Nat.lcm 1 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons d ds ih =>
    cases ds with
    | nil => simp
    | cons d' ds' =>
      have hcons : ((d :: d' :: ds').map (t * ·)).foldr Nat.lcm 1 =
          Nat.lcm (t * d) (((d' :: ds').map (t * ·)).foldr Nat.lcm 1) := rfl
      rw [hcons, ih (List.cons_ne_nil d' ds'), Nat.lcm_mul_left]; rfl
private lemma foldr_lcm_replicate {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (List.replicate n d).foldr Nat.lcm 1 = d := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.foldr_cons, ih (Nat.succ_pos k), Nat.lcm_self]

/-- For every valid access tree `T`, `matrixRows T` equals the least common multiple of the
root-to-leaf threshold products across all leaf occurrences of `T`. -/
theorem matrixRows_eq_foldr_lcm_leafPathProds {P : Type*} {T : AccessTree P} (hT : T.IsValid) :
    matrixRows T = T.leafPathProds.foldr Nat.lcm 1 := by
  induction T using AccessTree.induct with
  | leaf _ => simp
  | gate t ts ih =>
    have hne : ts ≠ [] := AccessTree.ne_nil_of_isValid_gate hT
    rw [AccessTree.isValid_gate] at hT; rcases hT with ⟨ht1, htle, hValid⟩
    have hflatNe : ts.flatMap AccessTree.leafPathProds ≠ [] := by
      cases ts with
      | nil => exact absurd rfl hne
      | cons U₀ _ =>
        rw [List.flatMap_cons]; intro h0
        exact U₀.leafPathProds_ne_nil_of_isValid (hValid U₀ List.mem_cons_self)
          (List.append_eq_nil_iff.mp h0).1
    have hmap : (ts.flatMap fun U ↦ U.leafPathProds.map (t * ·)) =
        (ts.flatMap AccessTree.leafPathProds).map (t * ·) := List.map_flatMap.symm
    rw [AccessTree.leafPathProds_gate, hmap, foldr_lcm_map_mul t hflatNe,
      foldr_lcm_flatMap, matrixRows_gate]
    congr 1; clear ht1 htle hne hflatNe hmap
    change ts.foldr (fun U acc ↦ Nat.lcm (matrixRows U) acc) 1 = _
    induction ts with
    | nil => rfl
    | cons U us ihu =>
      simp only [List.foldr_cons]
      rw [ih U List.mem_cons_self (hValid U List.mem_cons_self),
        ihu (fun V hV ↦ ih V (List.mem_cons_of_mem _ hV))
          (fun V hV ↦ hValid V (List.mem_cons_of_mem _ hV))]

private lemma list_sum_flatMap_rat {α : Type*} (l : List α) (f : α → List ℚ) :
    (l.flatMap f).sum = ∑ i : Fin l.length, (f l[i.1]).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.sum_append, ih]
    exact (Fin.sum_univ_succ fun i : Fin (xs.length + 1) ↦ (f (x :: xs)[i.1]).sum).symm
private lemma list_sum_map_mul_rat (c : ℚ) (l : List ℚ) :
    (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, mul_add]

/-- For every valid access tree `T`, `(matrixCols T : ℚ)` equals `matrixRows T` multiplied by the
sum of reciprocal root-to-leaf threshold products `1 / d` across all leaf occurrences of `T`. -/
theorem matrixCols_rat_eq_sum_leafPathProds_mul {P : Type*} {T : AccessTree P} (hT : T.IsValid) :
    (matrixCols T : ℚ) =
      (T.leafPathProds.map fun d : ℕ ↦ (1 : ℚ) / (d : ℚ)).sum * (matrixRows T : ℚ) := by
  induction T using AccessTree.induct with
  | leaf _ => simp
  | gate t ts ih =>
    rw [AccessTree.isValid_gate] at hT; rcases hT with ⟨ht1, _, hValid⟩
    let lam := childRowLcm ts
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ a : Fin ts.length,
        ((matrixCols ts[a.1] * (lam / matrixRows ts[a.1]) : ℕ) : ℚ) =
          (ts[a.1].leafPathProds.map fun d : ℕ ↦ (1 : ℚ) / (d : ℚ)).sum * (lam : ℚ) := fun a ↦ by
      have hVa : ts[a.1].IsValid := hValid ts[a.1] (List.getElem_mem a.isLt)
      have hka0 : (matrixRows ts[a.1] : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (matrixRows_pos hVa).ne'
      have hdvd : ((lam / matrixRows ts[a.1] : ℕ) : ℚ) = (lam : ℚ) / (matrixRows ts[a.1] : ℚ) :=
        Nat.cast_div (matrixRows_dvd_childRowLcm (List.getElem_mem a.isLt)) hka0
      rw [Nat.cast_mul, ih ts[a.1] (List.getElem_mem a.isLt) hVa, hdvd,
        mul_assoc, mul_div_cancel₀ _ hka0]
    have hchildSum : ∀ U : AccessTree P,
        ((U.leafPathProds.map (t * ·)).map fun d : ℕ ↦ (1 : ℚ) / (d : ℚ)).sum =
          ((1 : ℚ) / (t : ℚ)) * (U.leafPathProds.map fun d : ℕ ↦ (1 : ℚ) / (d : ℚ)).sum :=
      fun U ↦ by
        rw [List.map_map, ← list_sum_map_mul_rat, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun d _ ↦ ?_)
        simp only [Function.comp_apply, Nat.cast_mul, one_div, mul_inv_rev, mul_comm]
    rw [matrixCols_gate, Nat.cast_sum]
    change (∑ a : Fin ts.length, ((matrixCols ts[a.1] * (lam / matrixRows ts[a.1]) : ℕ) : ℚ)) = _
    simp_rw [hterm, ← Finset.sum_mul]
    rw [AccessTree.leafPathProds_gate, List.map_flatMap, list_sum_flatMap_rat]
    simp_rw [hchildSum, ← Finset.mul_sum]; rw [matrixRows_gate, Nat.cast_mul]
    change _ = (((1 : ℚ) / (t : ℚ)) * ∑ i : Fin ts.length,
      (ts[i.1].leafPathProds.map fun d : ℕ ↦ (1 : ℚ) / (d : ℚ)).sum) * ((t : ℚ) * (lam : ℚ))
    have hcancel : ((1 : ℚ) / (t : ℚ)) * (t : ℚ) = 1 := one_div_mul_cancel ht0
    linear_combination (∑ i : Fin ts.length,
      (ts[i.1].leafPathProds.map fun d : ℕ ↦ (1 : ℚ) / (d : ℚ)).sum) * (lam : ℚ) * hcancel.symm

private lemma cast_rat_list_sum_inv (l : List ℕ) :
    (((l.map fun d : ℕ ↦ (1 : ℚ) / (d : ℚ)).sum : ℚ) : ℝ) =
      (l.map fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.sum_cons, Rat.cast_add, ih, List.map_cons, List.sum_cons]
    push_cast; rfl

/-- General storage-overhead identity for `matrixConstructionCode`: for every valid access tree `T`
and embedding family `emb`, the storage overhead equals the sum of reciprocal root-to-leaf
threshold products minus `1`. -/
theorem matrixConstructionCode_overhead_eq_sum_leafPathProds_sub_one {F P : Type*} [Field F]
    {T : AccessTree P} (hT : T.IsValid) (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F) :
    (matrixConstructionCode T hT emb).overhead =
      (T.leafPathProds.map fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)).sum - 1 := by
  have hkPos : 0 < matrixRows T := matrixRows_pos hT
  have hk0 : (matrixRows T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkPos.ne'
  have hColsReal : (matrixCols T : ℝ) =
      (T.leafPathProds.map fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)).sum * (matrixRows T : ℝ) := by
    have hq := congrArg (Rat.cast (K := ℝ)) (matrixCols_rat_eq_sum_leafPathProds_mul hT)
    rw [Rat.cast_mul, Rat.cast_natCast, cast_rat_list_sum_inv] at hq; exact hq
  have hadd := (matrixConstructionCode T hT emb).overhead_add_one hkPos
  rw [hColsReal, mul_div_cancel_right₀ _ hk0] at hadd; linarith

/-- General storage-overhead identity for `matrixConstructionCodeOfCardGe`. -/
theorem matrixConstructionCodeOfCardGe_overhead_eq_sum_leafPathProds_sub_one {F P : Type*}
    [Field F] [Finite F] {T : AccessTree P} (hT : T.IsValid) (hF : T.minFieldSize ≤ Nat.card F) :
    (matrixConstructionCodeOfCardGe T hT hF).overhead =
      (T.leafPathProds.map fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)).sum - 1 :=
  matrixConstructionCode_overhead_eq_sum_leafPathProds_sub_one hT _

/-- General storage-overhead identity for `minPrimePowMatrixCode` over `MinPrimePowField T`. -/
theorem minPrimePowMatrixCode_overhead_eq_sum_leafPathProds_sub_one {P : Type*}
    {T : AccessTree P} (hT : T.IsValid) :
    (minPrimePowMatrixCode T hT).overhead =
      (T.leafPathProds.map fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)).sum - 1 :=
  matrixConstructionCodeOfCardGe_overhead_eq_sum_leafPathProds_sub_one hT _

private lemma leafPathProds_unaryChain {P : Type*} (k : ℕ) (T : AccessTree P) :
    (T.unaryChain k).leafPathProds = T.leafPathProds := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (AccessTree.gate 1 [T.unaryChain k]).leafPathProds = T.leafPathProds; simp [ih]

@[simp] theorem AccessTree.leafPathProds_padToDepth {P : Type*} (L : ℕ) (T : AccessTree P) :
    (T.padToDepth L).leafPathProds = T.leafPathProds := by
  induction T using AccessTree.induct generalizing L with
  | leaf p => exact leafPathProds_unaryChain L (.leaf p)
  | gate t ts ih =>
    cases L with
    | zero => rfl
    | succ L =>
      rw [padToDepth_succ_gate, leafPathProds_gate, leafPathProds_gate, List.flatMap_map]
      exact List.flatMap_congr fun U hU ↦ by rw [ih U hU L]

/-- Padding a valid access tree `T` with unary `1`-out-of-`1` gates preserves `matrixRows`. -/
theorem matrixRows_padToDepth {P : Type*} {T : AccessTree P} (hT : T.IsValid) (L : ℕ) :
    matrixRows (T.padToDepth L) = matrixRows T := by
  rw [matrixRows_eq_foldr_lcm_leafPathProds (hT.padToDepth L),
    matrixRows_eq_foldr_lcm_leafPathProds hT, T.leafPathProds_padToDepth L]

/-- Padding a valid access tree `T` with unary `1`-out-of-`1` gates preserves `matrixCols`. -/
theorem matrixCols_padToDepth {P : Type*} {T : AccessTree P} (hT : T.IsValid) (L : ℕ) :
    matrixCols (T.padToDepth L) = matrixCols T := by
  apply Nat.cast_injective (R := ℚ)
  rw [matrixCols_rat_eq_sum_leafPathProds_mul (hT.padToDepth L),
    matrixCols_rat_eq_sum_leafPathProds_mul hT, T.leafPathProds_padToDepth L,
    matrixRows_padToDepth hT L]

/-! ### Section 5.2: Leaf-parent gates (`V = {v_1, ..., v_δ}`), Theorem 5, and Proposition 6 -/

/-- Predicate identifying a single-leaf access tree `.leaf p`. -/
@[expose] def AccessTree.IsLeaf {P : Type*} : AccessTree P → Prop
  | .leaf _ => True | .gate _ _ => False
/-- Computable Boolean test identifying a single-leaf access tree `.leaf p`. -/
@[expose] def AccessTree.isLeafBool {P : Type*} : AccessTree P → Bool
  | .leaf _ => true | .gate _ _ => false
@[simp] theorem AccessTree.isLeaf_leaf {P : Type*} (p : P) : (AccessTree.leaf p).IsLeaf := trivial
@[simp] theorem AccessTree.isLeaf_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    ¬ (AccessTree.gate t ts).IsLeaf := id
@[simp] theorem AccessTree.isLeafBool_eq_true_iff {P : Type*} {T : AccessTree P} :
    T.isLeafBool = true ↔ T.IsLeaf := by cases T <;> simp [isLeafBool, IsLeaf]

/-- Predicate identifying a leaf-parent gate `v ∈ V`: `.gate x ts` with `ts ≠ []` and leaf
children. -/
@[expose] def AccessTree.IsLeafGate {P : Type*} : AccessTree P → Prop
  | .leaf _ => False | .gate _ ts => ts ≠ [] ∧ ∀ U ∈ ts, U.IsLeaf
@[simp] theorem AccessTree.isLeafGate_leaf {P : Type*} (p : P) :
    ¬ (AccessTree.leaf p).IsLeafGate := id
@[simp] theorem AccessTree.isLeafGate_gate {P : Type*} (x : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate x ts).IsLeafGate ↔ ts ≠ [] ∧ ∀ U ∈ ts, U.IsLeaf := Iff.rfl

/-- Predicate identifying an access tree of depth at least one in which every internal gate is
either a leaf-parent gate (`IsLeafGate`) or a nonempty gate of `IsLayeredGateTree` children. -/
@[expose] def AccessTree.IsLayeredGateTree {P : Type*} : AccessTree P → Prop
  | .leaf _ => False
  | .gate _ ts => ts ≠ [] ∧ ((∀ U ∈ ts, U.IsLeaf) ∨ isLayeredList ts)
where
  /-- Pointwise `IsLayeredGateTree` predicate across child subtrees. -/
  isLayeredList : List (AccessTree P) → Prop
    | [] => True | U :: us => U.IsLayeredGateTree ∧ isLayeredList us

@[simp] theorem AccessTree.isLayeredGateTree_leaf {P : Type*} (p : P) :
    ¬ (AccessTree.leaf p).IsLayeredGateTree := id
@[simp] theorem AccessTree.isLayeredGateTree_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).IsLayeredGateTree ↔
      (AccessTree.gate t ts).IsLeafGate ∨ (ts ≠ [] ∧ ∀ U ∈ ts, U.IsLayeredGateTree) := by
  have hlist : AccessTree.IsLayeredGateTree.isLayeredList ts ↔ ∀ U ∈ ts, U.IsLayeredGateTree := by
    induction ts with
    | nil => simp [IsLayeredGateTree.isLayeredList]
    | cons U us ih => simp [IsLayeredGateTree.isLayeredList, ih]
  rw [IsLayeredGateTree, hlist, isLeafGate_gate, and_or_left]

/-- No single-leaf tree satisfies `IsLayeredGateTree`. -/
theorem AccessTree.IsLayeredGateTree.not_isLeaf {P : Type*} {T : AccessTree P}
    (hL : T.IsLayeredGateTree) : ¬ T.IsLeaf := by
  cases T with | leaf _ => exact False.elim hL | gate _ _ => simp

/-- Every leaf-parent gate satisfies `IsLayeredGateTree`. -/
theorem AccessTree.IsLeafGate.isLayeredGateTree {P : Type*} {T : AccessTree P}
    (hG : T.IsLeafGate) : T.IsLayeredGateTree := by
  cases T with
  | leaf _ => exact False.elim hG
  | gate t ts => exact (isLayeredGateTree_gate t ts).mpr (Or.inl hG)

/-- Gate-child homogeneity: at every internal gate of `T`, either all children are leaves or all
children are internal gates (`¬ U.IsLeaf`). -/
@[expose] def AccessTree.HasUniformGateChildren {P : Type*} : AccessTree P → Prop
  | .leaf _ => True
  | .gate _ ts => ((∀ U ∈ ts, U.IsLeaf) ∨ (∀ U ∈ ts, ¬ U.IsLeaf)) ∧ uniformList ts
where
  /-- Pointwise `HasUniformGateChildren` across child subtrees. -/
  uniformList : List (AccessTree P) → Prop
    | [] => True | U :: us => U.HasUniformGateChildren ∧ uniformList us

@[simp] theorem AccessTree.hasUniformGateChildren_leaf {P : Type*} (p : P) :
    (AccessTree.leaf p).HasUniformGateChildren := trivial
@[simp] theorem AccessTree.hasUniformGateChildren_gate {P : Type*} (t : ℕ)
    (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).HasUniformGateChildren ↔
      ((∀ U ∈ ts, U.IsLeaf) ∨ (∀ U ∈ ts, ¬ U.IsLeaf)) ∧ ∀ U ∈ ts, U.HasUniformGateChildren := by
  suffices AccessTree.HasUniformGateChildren.uniformList ts ↔
      ∀ U ∈ ts, U.HasUniformGateChildren by simp [HasUniformGateChildren, this]
  induction ts with
  | nil => simp [HasUniformGateChildren.uniformList]
  | cons U us ih => simp [HasUniformGateChildren.uniformList, ih]

/-- Every valid non-leaf access tree in which each gate has either all-leaf children or all-gate
children satisfies `IsLayeredGateTree`. -/
theorem AccessTree.IsValid.isLayeredGateTree_of_hasUniformGateChildren {P : Type*}
    {T : AccessTree P} (hT : T.IsValid) (hNL : ¬ T.IsLeaf) (hU : T.HasUniformGateChildren) :
    T.IsLayeredGateTree := by
  induction T using AccessTree.induct with
  | leaf _ => exact False.elim (hNL trivial)
  | gate t ts ih =>
    have hne : ts ≠ [] := AccessTree.ne_nil_of_isValid_gate hT
    rw [isValid_gate] at hT; rcases hT with ⟨_, _, hValid⟩
    rw [hasUniformGateChildren_gate] at hU; rcases hU with ⟨hDisj, hUch⟩
    rw [isLayeredGateTree_gate]
    rcases hDisj with hLeaves | hGates
    · exact Or.inl ⟨hne, hLeaves⟩
    · exact Or.inr ⟨hne, fun U hUm ↦ ih U hUm (hValid U hUm) (hGates U hUm) (hUch U hUm)⟩

/-- Every valid balanced `L`-level access tree of depth `L ≥ 1` satisfies `IsLayeredGateTree`. -/
theorem AccessTree.IsBalanced.isLayeredGateTree {P : Type*} {L : ℕ} {T : AccessTree P}
    (hB : T.IsBalanced L) (hT : T.IsValid) (hL : 1 ≤ L) : T.IsLayeredGateTree := by
  induction L generalizing T with
  | zero => omega
  | succ m ih =>
    cases T with
    | leaf _ => exact False.elim hB
    | gate t ts =>
      have hne : ts ≠ [] := AccessTree.ne_nil_of_isValid_gate hT
      rw [isValid_gate] at hT; rcases hT with ⟨_, _, hValid⟩
      rw [isBalanced_succ_gate] at hB; rw [isLayeredGateTree_gate]
      cases m with
      | zero =>
        refine Or.inl ⟨hne, fun U hUm ↦ ?_⟩
        have hB0 := hB U hUm; cases U with | leaf _ => trivial | gate _ _ => exact False.elim hB0
      | succ m' =>
        exact Or.inr ⟨hne, fun U hUm ↦ ih (hB U hUm) (hValid U hUm) (Nat.succ_pos m')⟩

/-- Padding any valid access tree `T` via `padToDepth L` to depth `L ≥ max 1 T.depth` yields a
valid balanced `IsLayeredGateTree`. -/
theorem AccessTree.isLayeredGateTree_padToDepth {P : Type*} {T : AccessTree P} (hT : T.IsValid)
    {L : ℕ} (hL1 : 1 ≤ L) (hLd : T.depth ≤ L) : (T.padToDepth L).IsLayeredGateTree :=
  (AccessTree.isBalanced_padToDepth hLd).isLayeredGateTree (hT.padToDepth L) hL1

/-- Ordered list of pairs `(y_{v_i}, ∏_{v ∈ R_{v_i}} x_v)` across all leaf-parent gates
`v_i ∈ V = {v_1, ..., v_δ}` of `T`. -/
@[expose] def AccessTree.leafGatePairs {P : Type*} : AccessTree P → List (ℕ × ℕ)
  | .leaf _ => []
  | .gate t ts =>
    if !ts.isEmpty && ts.all AccessTree.isLeafBool then [(ts.length, t)] else leafGatePairsList t ts
where
  /-- Multiplies the second component of each child leaf-gate pair by `t` and concatenates. -/
  leafGatePairsList (t : ℕ) : List (AccessTree P) → List (ℕ × ℕ)
    | [] => []
    | U :: us => U.leafGatePairs.map (fun p ↦ (p.1, t * p.2)) ++ leafGatePairsList t us

@[simp] theorem AccessTree.leafGatePairs_leaf {P : Type*} (p : P) :
    (AccessTree.leaf p).leafGatePairs = [] := rfl

private lemma leafGatePairsList_eq_flatMap {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    AccessTree.leafGatePairs.leafGatePairsList t ts =
      ts.flatMap fun U ↦ U.leafGatePairs.map (fun p ↦ (p.1, t * p.2)) := by
  induction ts with
  | nil => rfl
  | cons U us ih => simp [AccessTree.leafGatePairs.leafGatePairsList, ih]
private lemma not_isEmpty_and_all_isLeafBool_iff {P : Type*} {x : ℕ} {ts : List (AccessTree P)} :
    (!ts.isEmpty && ts.all AccessTree.isLeafBool) = true ↔ (AccessTree.gate x ts).IsLeafGate := by
  simp [Bool.and_eq_true, AccessTree.isLeafGate_gate]

/-- On a leaf-parent gate `.gate x ts`, `leafGatePairs` equals `[(ts.length, x)]`. -/
theorem AccessTree.leafGatePairs_of_isLeafGate {P : Type*} {x : ℕ} {ts : List (AccessTree P)}
    (hG : (AccessTree.gate x ts).IsLeafGate) :
    (AccessTree.gate x ts).leafGatePairs = [(ts.length, x)] := by
  have hcond : (!ts.isEmpty && ts.all AccessTree.isLeafBool) = true :=
    not_isEmpty_and_all_isLeafBool_iff.mpr hG
  rw [leafGatePairs, hcond]; simp

/-- On an internal gate `.gate t ts` that is not a leaf-parent gate, `leafGatePairs` flat-maps
`(y, d) ↦ (y, t * d)` across the child subtrees. -/
theorem AccessTree.leafGatePairs_gate_of_not_isLeafGate {P : Type*} {t : ℕ}
    {ts : List (AccessTree P)} (hNG : ¬ (AccessTree.gate t ts).IsLeafGate) :
    (AccessTree.gate t ts).leafGatePairs =
      ts.flatMap fun U ↦ U.leafGatePairs.map (fun p ↦ (p.1, t * p.2)) := by
  have hcond : (!ts.isEmpty && ts.all AccessTree.isLeafBool) = false :=
    Bool.eq_false_iff.mpr fun hc ↦ hNG (not_isEmpty_and_all_isLeafBool_iff.mp hc)
  rw [leafGatePairs, hcond]; simp [leafGatePairsList_eq_flatMap]

/-- On an inner gate `.gate t ts` whose children are `IsLayeredGateTree` (`ts ≠ []`),
`leafGatePairs` flat-maps `(y, d) ↦ (y, t * d)` across `ts`. -/
theorem AccessTree.leafGatePairs_of_forall_isLayeredGateTree {P : Type*} {t : ℕ}
    {ts : List (AccessTree P)} (hne : ts ≠ []) (hCh : ∀ U ∈ ts, U.IsLayeredGateTree) :
    (AccessTree.gate t ts).leafGatePairs =
      ts.flatMap fun U ↦ U.leafGatePairs.map (fun p ↦ (p.1, t * p.2)) := by
  apply leafGatePairs_gate_of_not_isLeafGate; rw [isLeafGate_gate]; rintro ⟨_, hLeaves⟩
  cases ts with
  | nil => exact hne rfl
  | cons U₀ _ => exact (hCh U₀ List.mem_cons_self).not_isLeaf (hLeaves U₀ List.mem_cons_self)

/-- Rational leaf-parent gate ratio `ψ_i = y_{v_i} / ∏_{v ∈ R_{v_i}} x_v` at index `i`. -/
@[expose] def AccessTree.leafGateRatio {P : Type*} (T : AccessTree P)
    (i : Fin T.leafGatePairs.length) : ℚ :=
  ((T.leafGatePairs[i.1]).1 : ℚ) / ((T.leafGatePairs[i.1]).2 : ℚ)

/-- Every layered-gate tree has at least one leaf-parent gate (`leafGatePairs ≠ []`). -/
theorem AccessTree.leafGatePairs_ne_nil_of_isLayeredGateTree {P : Type*} {T : AccessTree P}
    (hL : T.IsLayeredGateTree) : T.leafGatePairs ≠ [] := by
  induction T using AccessTree.induct with
  | leaf _ => exact False.elim hL
  | gate t ts ih =>
    rcases (isLayeredGateTree_gate t ts).mp hL with hLG | ⟨hne, hCh⟩
    · rw [leafGatePairs_of_isLeafGate hLG]; simp
    · rw [leafGatePairs_of_forall_isLayeredGateTree hne hCh]
      cases ts with
      | nil => exact absurd rfl hne
      | cons U₀ _ =>
        rw [List.flatMap_cons]; intro h0
        exact ih U₀ List.mem_cons_self (hCh U₀ List.mem_cons_self)
          (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp h0).1)

/-- Every leaf-parent gate in `T.leafGatePairs` on a layered-gate tree has `0 < pair.1`. -/
theorem AccessTree.fst_pos_of_mem_leafGatePairs {P : Type*} {T : AccessTree P}
    (hL : T.IsLayeredGateTree) {pair : ℕ × ℕ} (hp : pair ∈ T.leafGatePairs) : 0 < pair.1 := by
  induction T using AccessTree.induct generalizing pair with
  | leaf _ => exact False.elim hL
  | gate t ts ih =>
    rcases (isLayeredGateTree_gate t ts).mp hL with hLG | ⟨hne, hCh⟩
    · rw [leafGatePairs_of_isLeafGate hLG, List.mem_singleton] at hp; subst hp
      exact List.length_pos_iff.mpr hLG.1
    · rw [leafGatePairs_of_forall_isLayeredGateTree hne hCh, List.mem_flatMap] at hp
      rcases hp with ⟨U, hU, hpU⟩; rcases List.mem_map.mp hpU with ⟨q, hq, rfl⟩
      exact ih U hU (hCh U hU) (pair := q) hq

/-- Every leaf-parent gate in `T.leafGatePairs` on a valid layered-gate tree has `0 < pair.2`. -/
theorem AccessTree.snd_pos_of_mem_leafGatePairs {P : Type*} {T : AccessTree P}
    (hT : T.IsValid) (hL : T.IsLayeredGateTree) {pair : ℕ × ℕ} (hp : pair ∈ T.leafGatePairs) :
    0 < pair.2 := by
  induction T using AccessTree.induct generalizing pair with
  | leaf _ => exact False.elim hL
  | gate t ts ih =>
    rw [isValid_gate] at hT; rcases hT with ⟨ht1, _, hValid⟩
    rcases (isLayeredGateTree_gate t ts).mp hL with hLG | ⟨hne, hCh⟩
    · rw [leafGatePairs_of_isLeafGate hLG, List.mem_singleton] at hp; subst hp; exact ht1
    · rw [leafGatePairs_of_forall_isLayeredGateTree hne hCh, List.mem_flatMap] at hp
      rcases hp with ⟨U, hU, hpU⟩; rcases List.mem_map.mp hpU with ⟨q, hq, rfl⟩
      exact Nat.mul_pos ht1 (ih U hU (hValid U hU) (hCh U hU) hq)

private lemma flatMap_assoc_list {α β γ : Type*} (l : List α) (f : α → List β)
    (g : β → List γ) : (l.flatMap f).flatMap g = l.flatMap fun x ↦ (f x).flatMap g := by
  induction l with | nil => rfl | cons x xs ih => simp [List.flatMap_append, ih]

/-- On any layered-gate tree `T`, `T.leafPathProds` expands `T.leafGatePairs` by replicating each
path-threshold product `d` according to its leaf-child multiplicity `y`. -/
theorem AccessTree.leafPathProds_eq_flatMap_leafGatePairs {P : Type*} {T : AccessTree P}
    (hL : T.IsLayeredGateTree) :
    T.leafPathProds = T.leafGatePairs.flatMap fun p ↦ List.replicate p.1 p.2 := by
  induction T using AccessTree.induct with
  | leaf _ => exact False.elim hL
  | gate t ts ih =>
    rcases (isLayeredGateTree_gate t ts).mp hL with hLG | ⟨hne, hCh⟩
    · rw [leafGatePairs_of_isLeafGate hLG, List.flatMap_singleton, leafPathProds_gate]
      have hLeaf : ∀ U ∈ ts, U.leafPathProds.map (t * ·) = [t] := fun U hU ↦ by
        cases U with | leaf _ => simp | gate _ _ => exact False.elim (hLG.2 _ hU)
      clear ih hLG hL
      induction ts with
      | nil => rfl
      | cons U us ihu =>
        rw [List.flatMap_cons, hLeaf U List.mem_cons_self, List.singleton_append,
          ihu (fun V hV ↦ hLeaf V (List.mem_cons_of_mem _ hV)), List.length_cons,
          List.replicate_succ]
    · rw [leafGatePairs_of_forall_isLayeredGateTree hne hCh, leafPathProds_gate, flatMap_assoc_list]
      refine List.flatMap_congr fun U hU ↦ ?_
      rw [ih U hU (hCh U hU), List.map_flatMap, List.flatMap_map]
      exact List.flatMap_congr fun p _ ↦ List.map_replicate

/-- Exact unreduced path-product row formula on any valid layered-gate tree `T`: `matrixRows T`
equals `lcm_{i ∈ [δ]} (∏_{v ∈ R_{v_i}} x_v)`. -/
theorem matrixRows_eq_foldr_lcm_leafGatePairs {P : Type*} {T : AccessTree P}
    (hT : T.IsValid) (hL : T.IsLayeredGateTree) :
    matrixRows T = (T.leafGatePairs.map Prod.snd).foldr Nat.lcm 1 := by
  rw [matrixRows_eq_foldr_lcm_leafPathProds hT, T.leafPathProds_eq_flatMap_leafGatePairs hL,
    foldr_lcm_flatMap]
  have hpos := fun p (hp : p ∈ T.leafGatePairs) ↦ T.fst_pos_of_mem_leafGatePairs hL hp
  generalize T.leafGatePairs = pairs at hpos
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [foldr_lcm_replicate (hpos p List.mem_cons_self),
      ih (fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq))]

private lemma sum_leafPathProds_eq_sum_leafGateRatio {P : Type*} {T : AccessTree P}
    (hL : T.IsLayeredGateTree) :
    (T.leafPathProds.map fun d : ℕ ↦ (1 : ℚ) / (d : ℚ)).sum =
      ∑ i : Fin T.leafGatePairs.length, T.leafGateRatio i := by
  rw [T.leafPathProds_eq_flatMap_leafGatePairs hL, List.map_flatMap, list_sum_flatMap_rat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, mul_one_div, AccessTree.leafGateRatio]

/-- Exact column formula on any valid layered-gate tree `T`: `(matrixCols T : ℚ)` equals
`(∑_{i=1}^δ ψ_i) * (matrixRows T : ℚ)` where `ψ_i = T.leafGateRatio i`. -/
theorem matrixCols_rat_eq_sum_leafGateRatio_mul {P : Type*} {T : AccessTree P}
    (hT : T.IsValid) (hL : T.IsLayeredGateTree) :
    (matrixCols T : ℚ) =
      (∑ i : Fin T.leafGatePairs.length, T.leafGateRatio i) * (matrixRows T : ℚ) := by
  rw [matrixCols_rat_eq_sum_leafPathProds_mul hT, sum_leafPathProds_eq_sum_leafGateRatio hL]

/-- Real-valued column formula `(matrixCols T : ℝ) = (∑_{i=1}^δ ψ_i) * (matrixRows T : ℝ)` on any
valid layered-gate tree `T`. -/
theorem matrixCols_real_eq_sum_leafGateRatio_mul {P : Type*} {T : AccessTree P}
    (hT : T.IsValid) (hL : T.IsLayeredGateTree) :
    (matrixCols T : ℝ) =
      (∑ i : Fin T.leafGatePairs.length, (T.leafGateRatio i : ℝ)) * (matrixRows T : ℝ) := by
  have hq := congrArg (Rat.cast (K := ℝ)) (matrixCols_rat_eq_sum_leafGateRatio_mul hT hL)
  simpa [Rat.cast_mul, Rat.cast_sum, Rat.cast_natCast] using hq

private lemma rat_den_div_natCast_of_coprime {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).den = b := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hqnn : 0 ≤ q := div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  have hnum : (q.num : ℚ) = (q.num.natAbs : ℚ) := by
    conv_lhs => rw [Int.eq_natAbs_of_nonneg (Rat.num_nonneg.mpr hqnn)]
    exact Int.cast_natCast _
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hcrossQ : (q.num.natAbs : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hden0 hb0).mp (by rw [← hnum, q.num_div_den])
  have hcross : q.num.natAbs * b = a * q.den := by exact_mod_cast hcrossQ
  exact Nat.dvd_antisymm
    (q.reduced.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q.den a))
    (hcop.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left b q.num.natAbs))

/-- When `y_{v_i}` and `∏_{v ∈ R_{v_i}} x_v` are coprime at leaf-parent gate `i` of a valid
layered-gate tree `T`, `(T.leafGateRatio i).den` equals `(T.leafGatePairs[i.1]).2`. -/
theorem AccessTree.den_leafGateRatio_eq_snd_of_coprime {P : Type*} {T : AccessTree P}
    (hT : T.IsValid) (hL : T.IsLayeredGateTree) (i : Fin T.leafGatePairs.length)
    (hcop : Nat.Coprime (T.leafGatePairs[i.1]).1 (T.leafGatePairs[i.1]).2) :
    (T.leafGateRatio i).den = (T.leafGatePairs[i.1]).2 :=
  rat_den_div_natCast_of_coprime
    (T.snd_pos_of_mem_leafGatePairs hT hL (List.getElem_mem i.isLt)) hcop

/-- Reduced-denominator row formula under pairwise coprimality: when `Nat.Coprime pair.1 pair.2`
holds for every `pair ∈ T.leafGatePairs` on a valid layered-gate tree `T`, `matrixRows T` equals
`lcm_{i ∈ [δ]} den(ψ_i)`. -/
theorem matrixRows_eq_foldr_lcm_leafGateRatio_den_of_coprime {P : Type*} {T : AccessTree P}
    (hT : T.IsValid) (hL : T.IsLayeredGateTree)
    (hcop : ∀ pair ∈ T.leafGatePairs, Nat.Coprime pair.1 pair.2) :
    matrixRows T =
      (List.ofFn fun i : Fin T.leafGatePairs.length ↦ (T.leafGateRatio i).den).foldr Nat.lcm 1 := by
  have hList : (List.ofFn fun i : Fin T.leafGatePairs.length ↦ (T.leafGateRatio i).den) =
      T.leafGatePairs.map Prod.snd :=
    List.ext_getElem (by simp) fun i h₁ _ ↦ by
      have hi : i < T.leafGatePairs.length := by simpa using h₁
      simpa using T.den_leafGateRatio_eq_snd_of_coprime hT hL ⟨i, hi⟩
        (hcop _ (List.getElem_mem hi))
  rw [hList, matrixRows_eq_foldr_lcm_leafGatePairs hT hL]

/-- Unconditional leaf-parent gate storage-overhead formula for `matrixConstructionCode`: for every
valid layered-gate tree `T` and embedding family `emb`, the storage overhead equals
`(∑_{i=1}^δ ψ_i) - 1`. -/
theorem matrixConstructionCode_overhead_eq_sum_leafGateRatio_sub_one {F P : Type*} [Field F]
    {T : AccessTree P} (hT : T.IsValid) (hL : T.IsLayeredGateTree)
    (emb : ∀ r ≤ T.maxNonUnitChildren, Fin r ↪ F) :
    (matrixConstructionCode T hT emb).overhead =
      (∑ i : Fin T.leafGatePairs.length, (T.leafGateRatio i : ℝ)) - 1 := by
  rw [matrixConstructionCode_overhead_eq_sum_leafPathProds_sub_one hT emb]
  have hq := congrArg (Rat.cast (K := ℝ)) (sum_leafPathProds_eq_sum_leafGateRatio hL)
  rw [cast_rat_list_sum_inv, Rat.cast_sum] at hq; rw [hq]

/-- Unconditional leaf-parent gate storage-overhead formula for `minPrimePowMatrixCode`: for every
valid layered-gate tree `T`, `(minPrimePowMatrixCode T hT).overhead = (∑_{i=1}^δ ψ_i) - 1`. -/
theorem minPrimePowMatrixCode_overhead_eq_sum_leafGateRatio_sub_one {P : Type*}
    {T : AccessTree P} (hT : T.IsValid) (hL : T.IsLayeredGateTree) :
    (minPrimePowMatrixCode T hT).overhead =
      (∑ i : Fin T.leafGatePairs.length, (T.leafGateRatio i : ℝ)) - 1 :=
  matrixConstructionCode_overhead_eq_sum_leafGateRatio_sub_one hT hL _

/-! ### Section 5, Figure 2: Worked example -/

/-- Scoped primality witness for `3`, providing `Field (ZMod 3)` for `fig2Code`. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
/-- First depth-one subtree `Θ_3^3(p_1, p_2, p_4)` (`[0, 1, 3]`) of `fig2Tree`. -/
@[expose] def fig2Subtree1 : AccessTree (Fin 8) := .gate 3 [.leaf 0, .leaf 1, .leaf 3]
/-- Second depth-one subtree `Θ_2^3(p_3, p_4, p_5)` (`[2, 3, 4]`) of `fig2Tree`. -/
@[expose] def fig2Subtree2 : AccessTree (Fin 8) := .gate 2 [.leaf 2, .leaf 3, .leaf 4]
/-- Third depth-one subtree `Θ_1^3(p_6, p_7, p_8)` (`[5, 6, 7]`) of `fig2Tree`. -/
@[expose] def fig2Subtree3 : AccessTree (Fin 8) := .gate 1 [.leaf 5, .leaf 6, .leaf 7]
/-- Ordered list `[T_1, T_2, T_3]` of depth-one subtrees of `fig2Tree`. -/
@[expose] def fig2Children : List (AccessTree (Fin 8)) :=
  [fig2Subtree1, fig2Subtree2, fig2Subtree3]
/-- Depth-two non-partitioned threshold access tree
`Θ_2^3(Θ_3^3(p_1, p_2, p_4), Θ_2^3(p_3, p_4, p_5), Θ_1^3(p_6, p_7, p_8))` on `Fin 8`. -/
@[expose] def fig2Tree : AccessTree (Fin 8) := .gate 2 fig2Children

/-- `fig2Tree` is a valid threshold access tree. -/
theorem fig2Tree_isValid : fig2Tree.IsValid := by
  simp [fig2Tree, fig2Children, fig2Subtree1, fig2Subtree2, fig2Subtree3]
/-- `fig2Tree` is balanced of depth `2`. -/
theorem fig2Tree_isBalanced : fig2Tree.IsBalanced 2 := by
  simp [fig2Tree, fig2Children, fig2Subtree1, fig2Subtree2, fig2Subtree3]
/-- `fig2Tree` is a layered-gate access tree. -/
theorem fig2Tree_isLayeredGateTree : fig2Tree.IsLayeredGateTree :=
  fig2Tree_isBalanced.isLayeredGateTree fig2Tree_isValid (by omega)
/-- `fig2Tree` is non-partitioned (`p_4`, index `3`, occurs in two subtrees). -/
theorem not_fig2Tree_isPartitioned : ¬ fig2Tree.IsPartitioned := by
  rw [AccessTree.isPartitioned_iff]; decide

@[simp] theorem fig2Tree_maxNonUnitChildren : fig2Tree.maxNonUnitChildren = 3 := rfl
@[simp] theorem fig2Tree_minFieldSize : fig2Tree.minFieldSize = 3 := rfl
@[simp] theorem fig2Tree_minPrimePowFieldSize : fig2Tree.minPrimePowFieldSize = 3 := by
  change smallestPrimePowGe fig2Tree.minFieldSize = 3
  rw [fig2Tree_minFieldSize]; exact smallestPrimePowGe_eq_of_isPrimePow Nat.prime_three.isPrimePow
@[simp] theorem matrixRows_fig2Tree : matrixRows fig2Tree = 12 := rfl
@[simp] theorem matrixCols_fig2Tree : matrixCols fig2Tree = 33 := rfl
@[simp] theorem fig2Tree_leafGatePairs : fig2Tree.leafGatePairs = [(3, 6), (3, 4), (3, 2)] := rfl

/-- Dimensions `(3, 3)`, `(2, 3)`, and `(1, 3)` of `fig2Subtree1`, `fig2Subtree2`, and
`fig2Subtree3`. -/
theorem fig2_subtree_dimensions :
    (matrixRows fig2Subtree1, matrixCols fig2Subtree1) = (3, 3) ∧
      (matrixRows fig2Subtree2, matrixCols fig2Subtree2) = (2, 3) ∧
      (matrixRows fig2Subtree3, matrixCols fig2Subtree3) = (1, 3) := ⟨rfl, rfl, rfl⟩

/-- Common subtree row LCM `λ = 6`, Kronecker lift factors `α = ![2, 3, 6]`, and lifted block
column counts `![6, 9, 18]` across `fig2Children`. -/
theorem fig2_kronecker_lifts :
    childRowLcm fig2Children = 6 ∧
      (fun a : Fin 3 ↦ childRowLcm fig2Children / matrixRows fig2Children[a.1]) = ![2, 3, 6] ∧
      (fun a : Fin 3 ↦
        matrixCols fig2Children[a.1] * (childRowLcm fig2Children / matrixRows fig2Children[a.1])) =
        ![6, 9, 18] := by refine ⟨rfl, ?_, ?_⟩ <;> (ext a; fin_cases a <;> rfl)

/-- Canonical evaluation-point embeddings `0, 1, 2` into `ZMod 3` for `fig2Tree`. -/
@[expose] def fig2EmbSupply : ∀ r ≤ fig2Tree.maxNonUnitChildren, Fin r ↪ ZMod 3 :=
  zmodEmbSupply (le_of_eq fig2Tree_maxNonUnitChildren)
/-- Explicit `[33, 12]`-linear monotone erasure code over `ZMod 3` constructed on `fig2Tree`. -/
@[expose] def fig2Code : LinearMonotoneErasureCode (ZMod 3) (Fin 8) 12 33 :=
  matrixConstructionCode fig2Tree fig2Tree_isValid fig2EmbSupply
/-- Completeness of `fig2Code` over `ZMod 3` for `fig2Tree.toAccessStructure`. -/
theorem fig2Code_isComplete : fig2Code.IsComplete fig2Tree.toAccessStructure :=
  matrixConstructionCode_isComplete fig2Tree_isValid fig2EmbSupply
/-- Exact storage overhead `7 / 4` (`(33 - 12) / 12`) of `fig2Code`. -/
theorem fig2Code_overhead : fig2Code.overhead = 7 / 4 := by rw [fig2Code.overhead_def]; norm_num

private lemma childRowLcm_leaf3 (p₀ p₁ p₂ : Fin 8) :
    childRowLcm [.leaf p₀, .leaf p₁, .leaf p₂] = 1 := by
  change Nat.lcm 1 (Nat.lcm 1 (Nat.lcm 1 1)) = 1; decide
private lemma fig2Children_length : fig2Children.length = 3 := rfl

private lemma matrixColAssign_leafGate3 (x : ℕ) (p₀ p₁ p₂ : Fin 8) (j : Fin 3)
    (hj : j.1 < matrixCols (.gate x [.leaf p₀, .leaf p₁, .leaf p₂])) :
    matrixColAssign (.gate x [.leaf p₀, .leaf p₁, .leaf p₂]) ⟨j.1, hj⟩ = ![p₀, p₁, p₂] j := by
  let ts : List (AccessTree (Fin 8)) := [.leaf p₀, .leaf p₁, .leaf p₂]
  have hlam : childRowLcm ts = 1 := childRowLcm_leaf3 p₀ p₁ p₂
  have hc : 0 < matrixCols ts[j.1] := by fin_cases j <;> simp [ts]
  have hz : 0 < childRowLcm ts / matrixRows ts[j.1] := by fin_cases j <;> simp [ts, hlam]
  have hProd0 : (finProdFinEquiv (⟨0, hc⟩, ⟨0, hz⟩) : ℕ) = 0 := by simp
  have hEq : (⟨j.1, hj⟩ : Fin (matrixCols (.gate x ts))) =
      Fin.cast (matrixCols_gate x ts).symm
        (finSigmaFinEquiv (n := fun b : Fin ts.length ↦
          matrixCols ts[b.1] * (childRowLcm ts / matrixRows ts[b.1]))
          ⟨⟨j.1, by simp [ts]⟩, finProdFinEquiv (⟨0, hc⟩, ⟨0, hz⟩)⟩) := by
    apply Fin.ext; rw [Fin.val_cast, finSigmaFinEquiv_apply, hProd0, add_zero]
    rcases j with ⟨_ | _ | _ | j, _⟩
    · simp
    · simp [ts, childRowLcm_leaf3]
    · simp [Fin.sum_univ_two, ts, childRowLcm_leaf3]
    · omega
  rw [hEq, matrixColAssign_gate_block]
  rcases j with ⟨_ | _ | _ | j, _⟩; exacts [matrixColAssign_leaf p₀ _,
    matrixColAssign_leaf p₁ _, matrixColAssign_leaf p₂ _, by omega]

/-- Per-node fragment sizes `![2, 2, 3, 5, 3, 6, 6, 6]` assigned across `p_1, ..., p_8` by
`fig2Code` (summing to `33`, with `p_4` receiving `2 + 3 = 5` symbols across `T_1` and `T_2`). -/
theorem fig2Code_fragSize : fig2Code.fragSize = ![2, 2, 3, 5, 3, 6, 6, 6] := by
  let α : Fin fig2Children.length → ℕ :=
    fun a ↦ childRowLcm fig2Children / matrixRows fig2Children[a.1]
  let cLen : Fin fig2Children.length → ℕ := fun a ↦ matrixCols fig2Children[a.1]
  have hcLen : ∀ b : Fin 3, cLen (Fin.cast fig2Children_length.symm b) = 3 :=
    fun b ↦ by fin_cases b <;> rfl
  have hα : ∀ b : Fin 3, α (Fin.cast fig2Children_length.symm b) = ![2, 3, 6] b :=
    congrFun fig2_kronecker_lifts.2.1
  let eIdx : (Σ a : Fin fig2Children.length, Fin (cLen a) × Fin (α a)) ≃
      Fin (matrixCols (.gate 2 fig2Children)) :=
    (Equiv.sigmaCongrRight fun a ↦ finProdFinEquiv).trans
      (finSigmaFinEquiv.trans (finCongr (matrixCols_gate 2 fig2Children).symm))
  let eExp : (Σ a : Fin fig2Children.length, Fin (cLen a) × Fin (α a)) ≃
      Σ a : Fin 3, Fin 3 × Fin (![2, 3, 6] a) :=
    { toFun := fun ⟨a, c, z⟩ ↦
        ⟨Fin.cast fig2Children_length a, Fin.cast (hcLen (Fin.cast fig2Children_length a)) c,
          Fin.cast (hα (Fin.cast fig2Children_length a)) z⟩
      invFun := fun ⟨a, c, z⟩ ↦
        ⟨Fin.cast fig2Children_length.symm a, Fin.cast (hcLen a).symm c, Fin.cast (hα a).symm z⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hCol : ∀ u : Σ a : Fin fig2Children.length, Fin (cLen a) × Fin (α a),
      matrixColAssign (.gate 2 fig2Children) (eIdx u) =
        ![![0, 1, 3], ![2, 3, 4], ![5, 6, 7]] (eExp u).1 (eExp u).2.1 :=
    fun ⟨a, c, z⟩ ↦ by
      refine (matrixColAssign_gate_block 2 fig2Children a c z).trans ?_
      rcases a with ⟨_ | _ | _ | a, ha⟩
      · exact matrixColAssign_leafGate3 3 0 1 3 ⟨c.1, (hcLen 0) ▸ c.2⟩ c.2
      · exact matrixColAssign_leafGate3 2 2 3 4 ⟨c.1, (hcLen 1) ▸ c.2⟩ c.2
      · exact matrixColAssign_leafGate3 1 5 6 7 ⟨c.1, (hcLen 2) ▸ c.2⟩ c.2
      · rw [fig2Children_length] at ha; omega
  ext p; rw [LinearMonotoneErasureCode.fragSize_def, Nat.card_eq_fintype_card]
  have hCard : Fintype.card (fig2Code.NodeCols p) =
      Fintype.card {w : Σ a : Fin 3, Fin 3 × Fin (![2, 3, 6] a) //
        (![![0, 1, 3], ![2, 3, 4], ![5, 6, 7]] w.1 w.2.1 : Fin 8) = p} := by
    change Fintype.card {j : Fin (matrixCols (.gate 2 fig2Children)) //
        matrixColAssign (.gate 2 fig2Children) j = p} = _
    refine Fintype.card_congr ((Equiv.subtypeEquiv eIdx.symm fun j ↦ ?_).trans
      (Equiv.subtypeEquiv eExp fun _ ↦ Iff.rfl))
    conv_lhs => rw [← eIdx.apply_symm_apply j]
    rw [hCol (eIdx.symm j)]
  rw [hCard]; fin_cases p <;> decide

/-- Explicit `3 × 3` Vandermonde matrix `M_1` over `ZMod 3` for `fig2Subtree1`. -/
@[expose] def fig2M1 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of ![![1, 1, 1], ![0, 1, 2], ![0, 1, 1]]
/-- Explicit `2 × 3` Vandermonde matrix `M_2` over `ZMod 3` for `fig2Subtree2`. -/
@[expose] def fig2M2 : Matrix (Fin 2) (Fin 3) (ZMod 3) :=
  Matrix.of ![![1, 1, 1], ![0, 1, 2]]
/-- Explicit `1 × 3` Vandermonde matrix `M_3` over `ZMod 3` for `fig2Subtree3`. -/
@[expose] def fig2M3 : Matrix (Fin 1) (Fin 3) (ZMod 3) := Matrix.of ![![1, 1, 1]]
/-- Explicit `2 × 3` auxiliary root Vandermonde matrix `M̃` over `ZMod 3` for `fig2Tree`. -/
@[expose] def fig2RootVandermonde : Matrix (Fin 2) (Fin 3) (ZMod 3) :=
  Matrix.of ![![1, 1, 1], ![0, 1, 2]]

private lemma matrixGenerator_leafGate3_apply {x : ℕ} (p₀ p₁ p₂ : Fin 8)
    (emb : ∀ r ≤ (AccessTree.gate x [.leaf p₀, .leaf p₁, .leaf p₂]).maxNonUnitChildren,
      Fin r ↪ ZMod 3)
    (i : Fin x) (hi : i.1 < matrixRows (.gate x [.leaf p₀, .leaf p₁, .leaf p₂]))
    (a : Fin 3) (ha : a.1 < matrixCols (.gate x [.leaf p₀, .leaf p₁, .leaf p₂])) :
    matrixGenerator (.gate x [.leaf p₀, .leaf p₁, .leaf p₂]) emb ⟨i.1, hi⟩ ⟨a.1, ha⟩ =
      stepVandermonde x 3 emb
        (AccessTree.length_le_maxNonUnitChildren_of_ne_one [.leaf p₀, .leaf p₁, .leaf p₂])
        i ⟨a.1, by simp⟩ := by
  let ts : List (AccessTree (Fin 8)) := [.leaf p₀, .leaf p₁, .leaf p₂]
  have hlam : childRowLcm ts = 1 := childRowLcm_leaf3 p₀ p₁ p₂
  have hu : 0 < childRowLcm ts := by rw [hlam]; omega
  have hj : 0 < matrixCols ts[a.1] * (childRowLcm ts / matrixRows ts[a.1]) := by
    fin_cases a <;> simp [ts, hlam]
  have hRow : (⟨i.1, hi⟩ : Fin (matrixRows (.gate x ts))) =
      Fin.cast (matrixRows_gate x ts).symm (finProdFinEquiv (i, ⟨0, hu⟩)) :=
    Fin.ext (by simp [hlam])
  have hCol : (⟨a.1, ha⟩ : Fin (matrixCols (.gate x ts))) =
      Fin.cast (matrixCols_gate x ts).symm
        (finSigmaFinEquiv (n := fun b : Fin ts.length ↦
          matrixCols ts[b.1] * (childRowLcm ts / matrixRows ts[b.1]))
          ⟨⟨a.1, by simp [ts]⟩, ⟨0, hj⟩⟩) := by
    apply Fin.ext; rw [Fin.val_cast, finSigmaFinEquiv_apply]
    rcases a with ⟨_ | _ | _ | a, _⟩
    · simp
    · simp [ts, childRowLcm_leaf3]
    · simp [Fin.sum_univ_two, ts, childRowLcm_leaf3]
    · omega
  have hlt : a.1 < ts.length := a.2
  have hStep := (congrArg₂ (matrixGenerator (.gate x ts) emb) hRow hCol).trans
    (matrixGenerator_gate_apply x ts emb i ⟨0, hu⟩ ⟨a.1, hlt⟩ ⟨0, hj⟩)
  have hK : kroneckerIdFin
      (matrixGenerator ts[a.1] (fun r hr ↦ emb r
        (hr.trans (AccessTree.maxNonUnitChildren_le_gate_of_mem (List.getElem_mem hlt)))))
      (childRowLcm ts / matrixRows ts[a.1])
      (Fin.cast (matrixRows_mul_div_childRowLcm (List.getElem_mem hlt)).symm ⟨0, hu⟩) ⟨0, hj⟩ = 1 :=
    by
      rw [kroneckerIdFin_apply, Matrix.kroneckerMap_apply]
      have hs : childRowLcm ts / matrixRows ts[a.1] = 1 := by
        rcases a with ⟨_ | _ | _ | a, _⟩ <;> simp [ts, childRowLcm_leaf3]; omega
      have hOne : (1 : Matrix (Fin (childRowLcm ts / matrixRows ts[a.1]))
          (Fin (childRowLcm ts / matrixRows ts[a.1])) (ZMod 3))
          (finProdFinEquiv.symm
            (Fin.cast (matrixRows_mul_div_childRowLcm (List.getElem_mem hlt)).symm ⟨0, hu⟩)).2
          (finProdFinEquiv.symm ⟨0, hj⟩).2 = 1 := by
        rw [show (finProdFinEquiv.symm
              (Fin.cast (matrixRows_mul_div_childRowLcm (List.getElem_mem hlt)).symm ⟨0, hu⟩)).2 =
            (finProdFinEquiv.symm ⟨0, hj⟩).2 from Fin.ext (by omega), Matrix.one_apply_eq]
      rw [hOne, mul_one]
      rcases a with ⟨_ | _ | _ | a, _⟩; exacts [matrixGenerator_leaf_apply p₀ _ _ _,
        matrixGenerator_leaf_apply p₁ _ _ _, matrixGenerator_leaf_apply p₂ _ _ _, by omega]
  exact hStep.trans ((congrArg _ hK).trans (mul_one _))

private lemma kroneckerIdFin_congr {R : Type*} [Zero R] [One R] [Mul R] {k ν : ℕ}
    {M₁ M₂ : Matrix (Fin k) (Fin ν) R} (hM : M₁ = M₂) {s₁ s₂ : ℕ} (hs : s₁ = s₂)
    {u₁ : Fin (k * s₁)} {u₂ : Fin (k * s₂)} (hu : u₁.1 = u₂.1)
    {j₁ : Fin (ν * s₁)} {j₂ : Fin (ν * s₂)} (hj : j₁.1 = j₂.1) :
    kroneckerIdFin M₁ s₁ u₁ j₁ = kroneckerIdFin M₂ s₂ u₂ j₂ := by
  subst hM; subst hs; obtain rfl : u₁ = u₂ := Fin.ext hu; obtain rfl : j₁ = j₂ := Fin.ext hj; rfl

/-- Verification of the subtree generator matrices `M_1, M_2, M_3`, Kronecker lifts
`R_1 = M_1 ⊗ I_2`, `R_2 = M_2 ⊗ I_3`, `R_3 = M_3 ⊗ I_6`, root Vandermonde `M̃`, and block
decomposition `M = ((R_1, R_2, R_3), (0, R_2, 2 R_3))` of `fig2Code.generator` over `ZMod 3`. -/
theorem fig2_matrices_and_block_structure :
    let emb1 : ∀ r ≤ fig2Subtree1.maxNonUnitChildren, Fin r ↪ ZMod 3 := zmodEmbSupply le_rfl
    let emb2 : ∀ r ≤ fig2Subtree2.maxNonUnitChildren, Fin r ↪ ZMod 3 := zmodEmbSupply le_rfl
    let emb3 : ∀ r ≤ fig2Subtree3.maxNonUnitChildren, Fin r ↪ ZMod 3 := zmodEmbSupply (by decide)
    let R1 : Matrix (Fin 6) (Fin 6) (ZMod 3) := kroneckerIdFin fig2M1 2
    let R2 : Matrix (Fin 6) (Fin 9) (ZMod 3) := kroneckerIdFin fig2M2 3
    let R3 : Matrix (Fin 6) (Fin 18) (ZMod 3) := kroneckerIdFin fig2M3 6
    let R : ∀ a : Fin 3, Matrix (Fin 6) (Fin (![6, 9, 18] a)) (ZMod 3) :=
      fun a ↦ match a with | 0 => R1 | 1 => R2 | 2 => R3
    matrixGenerator fig2Subtree1 emb1 = fig2M1 ∧
      matrixGenerator fig2Subtree2 emb2 = fig2M2 ∧
      matrixGenerator fig2Subtree3 emb3 = fig2M3 ∧
      stepVandermonde 2 3 fig2EmbSupply
        (AccessTree.length_le_maxNonUnitChildren_of_ne_one fig2Children) = fig2RootVandermonde ∧
      ∀ (i : Fin 2) (u : Fin 6) (a : Fin 3) (j : Fin (![6, 9, 18] a)),
        fig2Code.generator (finProdFinEquiv (i, u)) (finSigmaFinEquiv (n := ![6, 9, 18]) ⟨a, j⟩) =
          fig2RootVandermonde i a * R a u j := by
  intro emb1 emb2 emb3 R1 R2 R3 R
  have hM1 : matrixGenerator fig2Subtree1 emb1 = fig2M1 := by
    ext i a
    refine (matrixGenerator_leafGate3_apply 0 1 3 emb1 ⟨i.1, i.2⟩ i.2 ⟨a.1, a.2⟩ a.2).trans ?_
    change TauCeti.grsVandermonde (emb1 3 le_rfl) 1 3 ⟨i.1, i.2⟩ ⟨a.1, a.2⟩ = fig2M1 i a
    rw [TauCeti.grsVandermonde_apply]; fin_cases i <;> fin_cases a <;> decide
  have hM2 : matrixGenerator fig2Subtree2 emb2 = fig2M2 := by
    ext i a
    refine (matrixGenerator_leafGate3_apply 2 3 4 emb2 ⟨i.1, i.2⟩ i.2 ⟨a.1, a.2⟩ a.2).trans ?_
    change TauCeti.grsVandermonde (emb2 3 le_rfl) 1 2 ⟨i.1, i.2⟩ ⟨a.1, a.2⟩ = fig2M2 i a
    rw [TauCeti.grsVandermonde_apply]; fin_cases i <;> fin_cases a <;> decide
  have hM3 : matrixGenerator fig2Subtree3 emb3 = fig2M3 := by
    ext i a
    refine (matrixGenerator_leafGate3_apply 5 6 7 emb3 ⟨i.1, i.2⟩ i.2 ⟨a.1, a.2⟩ a.2).trans ?_
    fin_cases i; fin_cases a <;> decide
  have hRoot : stepVandermonde 2 3 fig2EmbSupply
      (AccessTree.length_le_maxNonUnitChildren_of_ne_one fig2Children) = fig2RootVandermonde := by
    ext i a
    change TauCeti.grsVandermonde (fig2EmbSupply 3 le_rfl) 1 2 i a = fig2RootVandermonde i a
    rw [TauCeti.grsVandermonde_apply]; fin_cases i <;> fin_cases a <;> decide
  refine ⟨hM1, hM2, hM3, hRoot, fun i u a j ↦ ?_⟩
  let bCols : Fin fig2Children.length → ℕ :=
    fun b ↦ matrixCols fig2Children[b.1] * (childRowLcm fig2Children / matrixRows fig2Children[b.1])
  have hbCols : ∀ b : Fin 3, bCols ⟨b.1, b.2⟩ = ![6, 9, 18] b := congrFun fig2_kronecker_lifts.2.2
  have hα : ∀ b : Fin 3, childRowLcm fig2Children / matrixRows fig2Children[b.1] = ![2, 3, 6] b :=
    congrFun fig2_kronecker_lifts.2.1
  let a' : Fin fig2Children.length := ⟨a.1, a.2⟩
  let j' : Fin (bCols a') := Fin.cast (hbCols a).symm j
  have huCast : u.1 < childRowLcm fig2Children := by rw [fig2_kronecker_lifts.1]; exact u.2
  let u' : Fin (childRowLcm fig2Children) := ⟨u.1, huCast⟩
  have hLHS : fig2Code.generator (finProdFinEquiv (i, u))
      (finSigmaFinEquiv (n := ![6, 9, 18]) ⟨a, j⟩) =
      matrixGenerator (.gate 2 fig2Children) fig2EmbSupply
        (Fin.cast (matrixRows_gate 2 fig2Children).symm (finProdFinEquiv (i, u')))
        (Fin.cast (matrixCols_gate 2 fig2Children).symm
          (finSigmaFinEquiv (n := bCols) ⟨a', j'⟩)) := by
    change matrixGenerator (.gate 2 fig2Children) fig2EmbSupply
        (finProdFinEquiv (i, u)) (finSigmaFinEquiv (n := ![6, 9, 18]) ⟨a, j⟩) = _
    refine congrArg₂ (matrixGenerator (.gate 2 fig2Children) fig2EmbSupply)
      (Fin.ext ?_) (Fin.ext ?_)
    · simp only [finProdFinEquiv_apply_val, Fin.val_cast]; dsimp only [u']
      rw [fig2_kronecker_lifts.1]; exact congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) (by decide) rfl)
    · rw [Fin.val_cast, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
      exact congrArg (· + j.1) (Finset.sum_congr rfl fun k _ ↦ (hbCols ⟨k.1, k.2.trans a.2⟩).symm)
  have hV : stepVandermonde 2 fig2Children.length fig2EmbSupply
      (AccessTree.length_le_maxNonUnitChildren_of_ne_one fig2Children) i a' =
      fig2RootVandermonde i a := congrFun (congrFun hRoot i) a
  refine hLHS.trans ((matrixGenerator_gate_apply 2 fig2Children fig2EmbSupply i u' a' j').trans
    (congrArg₂ (· * ·) hV ?_))
  rcases a with ⟨_ | _ | _ | a, ha⟩
  · exact kroneckerIdFin_congr ((congrArg (matrixGenerator fig2Subtree1)
      (funext fun _ ↦ funext fun _ ↦ Function.Embedding.ext fun _ ↦ rfl)).trans hM1)
      (hα 0) rfl rfl
  · exact kroneckerIdFin_congr ((congrArg (matrixGenerator fig2Subtree2)
      (funext fun _ ↦ funext fun _ ↦ Function.Embedding.ext fun _ ↦ rfl)).trans hM2)
      (hα 1) rfl rfl
  · exact kroneckerIdFin_congr ((congrArg (matrixGenerator fig2Subtree3)
      (funext fun _ ↦ funext fun _ ↦ Function.Embedding.ext fun _ ↦ rfl)).trans hM3)
      (hα 2) rfl rfl
  · omega

/-- Counterexample on `fig2Tree` (a valid, depth-`2` balanced, layered-gate access tree satisfying
all standing assumptions of the recursive matrix construction) showing that the reduced-denominator
formula `lcm(den(ψ_1), ..., den(ψ_δ))` yields `4 ≠ 12 = matrixRows fig2Tree` and column count
`11 ≠ 33 = matrixCols fig2Tree`, whereas the unreduced path-threshold-product formula yields
`lcm(6, 4, 2) = 12 = matrixRows fig2Tree` and `(∑_i ψ_i) * 12 = 33 = matrixCols fig2Tree`. -/
theorem fig2_theorem5_reduced_den_counterexample :
    let hLen : fig2Tree.leafGatePairs.length = 3 := rfl
    let ψ : Fin 3 → ℚ := fun i ↦ fig2Tree.leafGateRatio (Fin.cast hLen.symm i)
    let kRed : ℕ := (List.ofFn fun i : Fin fig2Tree.leafGatePairs.length ↦
      (fig2Tree.leafGateRatio i).den).foldr Nat.lcm 1
    let kUnred : ℕ := (fig2Tree.leafGatePairs.map Prod.snd).foldr Nat.lcm 1
    fig2Tree.IsValid ∧ fig2Tree.IsLayeredGateTree ∧ fig2Tree.IsBalanced 2 ∧
      ψ = ![1 / 2, 3 / 4, 3 / 2] ∧
      (List.ofFn fun i : Fin fig2Tree.leafGatePairs.length ↦ (fig2Tree.leafGateRatio i).den) =
        [2, 4, 2] ∧
      kRed = 4 ∧ kRed ≠ matrixRows fig2Tree ∧
      (∑ i : Fin fig2Tree.leafGatePairs.length, fig2Tree.leafGateRatio i) * (kRed : ℚ) = 11 ∧
      ((∑ i : Fin fig2Tree.leafGatePairs.length, fig2Tree.leafGateRatio i) * (kRed : ℚ)) ≠
        (matrixCols fig2Tree : ℚ) ∧
      fig2Tree.leafGatePairs.map Prod.snd = [6, 4, 2] ∧
      kUnred = 12 ∧ kUnred = matrixRows fig2Tree ∧
      (∑ i : Fin fig2Tree.leafGatePairs.length, fig2Tree.leafGateRatio i) * (kUnred : ℚ) = 33 ∧
      (∑ i : Fin fig2Tree.leafGatePairs.length, fig2Tree.leafGateRatio i) * (kUnred : ℚ) =
        (matrixCols fig2Tree : ℚ) := by
  intro hLen ψ kRed kUnred
  have hψ : ψ = ![1 / 2, 3 / 4, 3 / 2] := by
    ext i; fin_cases i <;> norm_num [ψ, AccessTree.leafGateRatio, fig2Tree_leafGatePairs]
  have hDen : (List.ofFn fun i : Fin fig2Tree.leafGatePairs.length ↦
      (fig2Tree.leafGateRatio i).den) = [2, 4, 2] := by
    refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
    have hlt : idx < 3 := by simpa using h₂
    have hRat : fig2Tree.leafGateRatio ⟨idx, by simpa using h₁⟩ =
        ![1 / 2, 3 / 4, 3 / 2] ⟨idx, hlt⟩ := congrFun hψ ⟨idx, hlt⟩
    simp only [List.getElem_ofFn]; rw [hRat]; interval_cases idx <;> norm_num
  have hkRed : kRed = 4 := by
    change ((List.ofFn fun i : Fin fig2Tree.leafGatePairs.length ↦
      (fig2Tree.leafGateRatio i).den).foldr Nat.lcm 1) = 4
    rw [hDen]; decide
  have hSum : (∑ i : Fin fig2Tree.leafGatePairs.length, fig2Tree.leafGateRatio i) = 11 / 4 := by
    have hBij : (∑ i : Fin fig2Tree.leafGatePairs.length, fig2Tree.leafGateRatio i) =
        ∑ i : Fin 3, ψ i :=
      Finset.sum_bij (fun i _ ↦ ⟨i.1, i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hBij, hψ, Fin.sum_univ_three]; norm_num
  refine ⟨fig2Tree_isValid, fig2Tree_isLayeredGateTree, fig2Tree_isBalanced, hψ, hDen, hkRed,
    by rw [hkRed, matrixRows_fig2Tree]; decide,
    by rw [hSum, hkRed]; norm_num, by rw [hSum, hkRed, matrixCols_fig2Tree]; norm_num,
    rfl, rfl, rfl, by rw [hSum]; norm_num [kUnred],
    by rw [hSum, matrixCols_fig2Tree]; norm_num [kUnred]⟩

end Papers.arxiv_2605_22426

end
