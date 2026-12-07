module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Torres Ramos, Vihan Lakshman, Chen
   Luo, Todd Treangen, Benjamin Coleman, "AutoCSF: Provably Space-Efficient Indexing of Skewed
   Key-Value Workloads via Filter-Augmented Compressed Static Functions", arXiv:2603.24882,
   https://arxiv.org/abs/2603.24882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.Optimality
public import Papers.arxiv_2603_24882.Defs

import CslibFrontier.Algorithms.Lean.Huffman.Kraft
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Huffman Optimality and Shannon Entropy Bounds (Theorems 4.1 and 4.3)

Formalizes the two foundational coding theorems used in Section 4 of `arXiv:2603.24882`:

* **Theorem 4.1 (`thm:HuffmanOptimality`, `main.tex:250-255`, Huffman 1952)**:
  `huffman_optimality` and `huffman_optimality_real`, built directly on
  `Cslib.Algorithms.Lean.Huffman.huffman_optimal_isUniquelyDecodable` and
  `Cslib.Algorithms.Lean.Huffman.IsHuffmanBuild.weightedPathLength_le_of_isUniquelyDecodable`.
* **Theorem 4.3 (`thm:HuffmanEntropy`, `main.tex:350-355`)**:
  `huffman_entropy_bounds` (and its `ℕ`-frequency specialization `huffman_entropy_bounds_nat`),
  establishing `H(f) ≤ (1 / N) * ∑ f_i l_i ≤ 1 + H(f)` for arbitrary nonnegative frequency
  distributions with positive total `N = ∑ f_i > 0` (including distributions with zero-frequency
  symbols, as occur in filtered CSFs when `f'₀ = 0`).

## Main definitions

* `Papers.arxiv_2603_24882.empiricalEntropy`: empirical Shannon entropy in bits
  `-∑ (f v / N) * log₂ (f v / N)`.

## Main results

* `Papers.arxiv_2603_24882.huffman_optimality`,
  `Papers.arxiv_2603_24882.huffman_optimality_real`: Theorem 4.1 (`thm:HuffmanOptimality`).
* `Papers.arxiv_2603_24882.huffman_entropy_bounds`,
  `Papers.arxiv_2603_24882.huffman_entropy_bounds_nat`: Theorem 4.3 (`thm:HuffmanEntropy`).
-/

public section

namespace Papers.arxiv_2603_24882

open Cslib.Algorithms.Lean.Huffman

/-! ### List-sum algebraic helpers -/

private lemma list_sum_map_neg {γ : Type*} (L : List γ) (g : γ → ℝ) :
    (L.map fun x ↦ -g x).sum = -(L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_sub {γ : Type*} (L : List γ) (g₁ g₂ : γ → ℝ) :
    (L.map fun x ↦ g₁ x - g₂ x).sum = (L.map g₁).sum - (L.map g₂).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_div {γ : Type*} (L : List γ) (g : γ → ℝ) (c : ℝ) :
    (L.map fun x ↦ g x / c).sum = (L.map g).sum / c := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

private lemma list_sum_map_mul_left {γ : Type*} (L : List γ) (c : ℝ) (g : γ → ℝ) :
    (L.map fun x ↦ c * g x).sum = c * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private lemma list_sum_map_le {γ : Type*} {L : List γ} {g₁ g₂ : γ → ℝ}
    (h : ∀ x ∈ L, g₁ x ≤ g₂ x) :
    (L.map g₁).sum ≤ (L.map g₂).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private lemma list_sum_map_natCast {γ : Type*} (L : List γ) (g : γ → ℕ) :
    (L.map fun x ↦ (g x : ℝ)).sum = ((L.map g).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

private lemma list_eq_zero_of_sum_eq_zero {L : List ℝ} (hnn : ∀ x ∈ L, 0 ≤ x)
    (hsum : L.sum = 0) : ∀ x ∈ L, x = 0 := by
  induction L with
  | nil => intro _ h; cases h
  | cons a as ih =>
    simp only [List.sum_cons] at hsum
    have ha : 0 ≤ a := hnn a List.mem_cons_self
    have has : 0 ≤ as.sum :=
      List.sum_nonneg fun y hy ↦ hnn y (List.mem_cons_of_mem a hy)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · linarith
    · exact ih (fun y hy ↦ hnn y (List.mem_cons_of_mem a hy)) (by linarith) x hx'

private lemma list_perm_filter_append_not {γ : Type*} (p : γ → Bool) (L : List γ) :
    L.Perm (L.filter p ++ L.filter fun x ↦ !p x) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x <;> simp only [List.filter_cons, hpx, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true]
    · exact (ih.cons x).trans List.perm_middle.symm
    · exact ih.cons x

private lemma codeTree_weightedPathLength_map {α γ : Type*} (w : γ → ℝ) (f : α → γ)
    (T : CodeTree α) :
    (T.map f).weightedPathLength w = T.weightedPathLength (fun a ↦ w (f a)) := by
  induction T with
  | leaf a => simp [CodeTree.map, CodeTree.weightedPathLength_leaf]
  | branch l r ihl ihr =>
    simp only [CodeTree.map, CodeTree.weightedPathLength_branch, ihl, ihr,
      CodeTree.weight_map l (fun _ ↦ rfl), CodeTree.weight_map r (fun _ ↦ rfl)]

/-! ### Empirical Shannon Entropy and Theorem 4.1 (`thm:HuffmanOptimality`) -/

/-- Empirical Shannon entropy in bits `H(f) = -∑_{v ∈ syms} (f v / N) * log₂(f v / N)` where
`N = (syms.map f).sum` (`main.tex:352`). Uses Lean's convention `0 * log₂ 0 = 0`. -/
noncomputable def empiricalEntropy {α : Type*} (f : α → ℝ) (syms : List α) : ℝ :=
  -(syms.map fun v ↦ (f v / (syms.map f).sum) * Real.logb 2 (f v / (syms.map f).sum)).sum

/-- Empirical entropy vanishes when all probability mass is concentrated on a single symbol `v₀`. -/
theorem empiricalEntropy_eq_zero_of_concentrated {α : Type*} [DecidableEq α] {syms : List α}
    {f : α → ℝ} {v₀ : α} (hv₀ : v₀ ∈ syms) (hN : (syms.map f).sum ≠ 0)
    (hf₀ : f v₀ = (syms.map f).sum) (hrest : ∀ v ∈ syms.erase v₀, f v = 0) :
    empiricalEntropy f syms = 0 := by
  unfold empiricalEntropy
  set N := (syms.map f).sum
  have hperm : syms.Perm (v₀ :: syms.erase v₀) := List.perm_cons_erase hv₀
  have h1 := (hperm.map fun v ↦ (f v / N) * Real.logb 2 (f v / N)).sum_eq
  rw [h1, List.map_cons, List.sum_cons]
  have h0_v0 : (f v₀ / N) * Real.logb 2 (f v₀ / N) = 0 := by
    rw [hf₀, div_self hN, Real.logb_one, mul_zero]
  have h0_rest : ((syms.erase v₀).map fun v ↦ (f v / N) * Real.logb 2 (f v / N)).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    simp [hrest v hv]
  rw [h0_v0, h0_rest, add_zero, neg_zero]

/-- Splitting `N * empiricalEntropy f syms` at a distinguished symbol `v₀ ∈ syms`. -/
theorem mul_empiricalEntropy_split {α : Type*} [DecidableEq α] {syms : List α}
    {f : α → ℝ} {v₀ : α} (hv₀ : v₀ ∈ syms) (hN : (syms.map f).sum ≠ 0) :
    let N := (syms.map f).sum
    N * empiricalEntropy f syms =
      -f v₀ * Real.logb 2 (f v₀ / N) -
        ((syms.erase v₀).map fun v ↦ f v * Real.logb 2 (f v / N)).sum := by
  intro N
  have hN' : N ≠ 0 := hN
  unfold empiricalEntropy
  have hperm : syms.Perm (v₀ :: syms.erase v₀) := List.perm_cons_erase hv₀
  have h1 := (hperm.map fun v ↦ (f v / N) * Real.logb 2 (f v / N)).sum_eq
  rw [h1, List.map_cons, List.sum_cons, mul_neg, mul_add]
  have hterm0 : N * ((f v₀ / N) * Real.logb 2 (f v₀ / N)) = f v₀ * Real.logb 2 (f v₀ / N) := by
    field_simp [hN']
  have hrest : N * ((syms.erase v₀).map fun v ↦ (f v / N) * Real.logb 2 (f v / N)).sum =
      ((syms.erase v₀).map fun v ↦ f v * Real.logb 2 (f v / N)).sum := by
    rw [← list_sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun v _ ↦ ?_
    field_simp [hN']
  rw [hterm0, hrest]
  ring

/-- **Theorem 4.1 (`thm:HuffmanOptimality`, `main.tex:250-255`, Huffman 1952, `ℕ` frequencies)**:
for distinct symbols `syms` and a two-queue Huffman tree `T` (`huffman f syms = some T`),
`∑ v ∈ syms, f v * l(v) ≤ ∑ v ∈ syms, f v * l'(v)` for any injective uniquely decodable binary
code `code : α → List Bool`. -/
theorem huffman_optimality {α : Type} [DecidableEq α] {syms : List α}
    (hne : syms ≠ []) (hnodup : syms.Nodup) (f : α → ℕ) {T : CodeTree α}
    (hT : huffman f syms = some T) {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ syms})) :
    (syms.map fun a ↦ f a * codeTreeLen T a).sum ≤
      (syms.map fun a ↦ f a * (code a).length).sum := by
  obtain ⟨T₀, hT₀, _, hperm⟩ := huffman_spec (w := f) hne (fun _ _ ↦ Nat.zero_le _)
  obtain rfl : T₀ = T := Option.some.inj (hT₀.symm.trans hT)
  rw [← weightedPathLength_eq_sum_codeTreeLen hnodup hperm f]
  have hopt := huffman_optimal_isUniquelyDecodable hne hnodup (fun _ _ ↦ Nat.zero_le _) hT hinj hud
  simpa [smul_eq_mul, mul_comm] using hopt

/-- **Theorem 4.1 (`thm:HuffmanOptimality`, `main.tex:250-255`, general real frequencies)**:
for any `IsHuffmanBuild f (syms.map .leaf) T` on distinct symbols `syms` with nonnegative real
frequencies `f`, `T.weightedPathLength f` is at most the weighted code length of any injective
uniquely decodable binary code on `syms`. -/
theorem huffman_optimality_real {α : Type*} {syms : List α}
    (hne : syms ≠ []) (hnodup : syms.Nodup) {f : α → ℝ} (hf : ∀ a ∈ syms, 0 ≤ f a)
    {T : CodeTree α} (hbuild : IsHuffmanBuild f (syms.map .leaf) T)
    {code : α → List Bool} (hinj : Set.InjOn code {a | a ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ syms})) :
    T.weightedPathLength f ≤ (syms.map fun a ↦ f a * ((code a).length : ℝ)).sum := by
  have hopt := hbuild.weightedPathLength_le_of_isUniquelyDecodable hne hnodup hf hinj hud
  simpa [nsmul_eq_mul, mul_comm] using hopt

/-! ### Kraft Equality and Shannon Entropy Lower Bound -/

/-- Exact binary Kraft equality for every full binary `CodeTree`:
`∑_{(a, d) ∈ leafDepths} 2⁻ᵈ = 1`. -/
theorem codeTree_kraft_sum_eq_one {α : Type*} (T : CodeTree α) :
    (T.leafDepths.map fun p ↦ ((2 : ℝ)⁻¹) ^ p.2).sum = 1 := by
  induction T with
  | leaf a => simp [CodeTree.leafDepths]
  | branch l r ihl ihr =>
    simp only [CodeTree.leafDepths, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, pow_succ']
    rw [list_sum_map_mul_left l.leafDepths, list_sum_map_mul_left r.leafDepths, ihl, ihr]
    ring

private lemma gibbs_term_le {q : ℝ} (hq : 0 ≤ q) (d : ℕ) :
    -(q * Real.logb 2 q) - q * (d : ℝ) ≤ (((2 : ℝ)⁻¹) ^ d - q) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp only [zero_mul, neg_zero, sub_zero]
    positivity
  · rw [le_div_iff₀ hlog2]
    have h2pos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ d := by positivity
    have hdiv_pos : 0 < ((2 : ℝ)⁻¹) ^ d / q := div_pos h2pos hq_pos
    have hlog_le := Real.log_le_sub_one_of_pos hdiv_pos
    have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hq_pos)
    have hrhs : q * (((2 : ℝ)⁻¹) ^ d / q - 1) = ((2 : ℝ)⁻¹) ^ d - q := by
      field_simp [ne_of_gt hq_pos]
    have hlhs : q * Real.log (((2 : ℝ)⁻¹) ^ d / q) =
        (-(q * Real.logb 2 q) - q * (d : ℝ)) * Real.log 2 := by
      rw [Real.log_div (ne_of_gt h2pos) (ne_of_gt hq_pos), Real.log_pow, Real.log_inv,
        Real.logb]
      field_simp [ne_of_gt hlog2]
      ring
    linarith

/-- **Shannon Entropy Lower Bound for any `CodeTree`**: for every full binary code tree `T` whose
leaves permute `syms`, `H(f) ≤ T.weightedPathLength f / N`. -/
theorem empiricalEntropy_le_avgLen {α : Type*} {syms : List α} {f : α → ℝ}
    (hf : ∀ a ∈ syms, 0 ≤ f a) (hN : 0 < (syms.map f).sum)
    {T : CodeTree α} (hperm : T.leaves.Perm syms) :
    empiricalEntropy f syms ≤ T.weightedPathLength f / (syms.map f).sum := by
  set N := (syms.map f).sum
  have hN_ne : N ≠ 0 := ne_of_gt hN
  have hperm_ld : (T.leafDepths.map Prod.fst).Perm syms := by
    rwa [CodeTree.map_fst_leafDepths]
  have hent : empiricalEntropy f syms =
      (T.leafDepths.map fun p ↦ -((f p.1 / N) * Real.logb 2 (f p.1 / N))).sum := by
    change -(syms.map fun v ↦ (f v / N) * Real.logb 2 (f v / N)).sum = _
    rw [← list_sum_map_neg]
    have h1 := (hperm_ld.symm.map fun v ↦ -((f v / N) * Real.logb 2 (f v / N))).sum_eq
    rw [List.map_map] at h1
    exact h1
  have hwpl : T.weightedPathLength f / N =
      (T.leafDepths.map fun p ↦ (f p.1 / N) * (p.2 : ℝ)).sum := by
    rw [CodeTree.weightedPathLength_eq_sum_leafDepths, ← list_sum_map_div]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    simp only [nsmul_eq_mul]
    ring
  have hprob_sum : (T.leafDepths.map fun p ↦ f p.1 / N).sum = 1 := by
    have h1 : (T.leafDepths.map fun p ↦ f p.1).sum = N := by
      have h2 := (hperm_ld.map f).sum_eq
      rw [List.map_map] at h2
      exact h2
    rw [list_sum_map_div, h1, div_self hN_ne]
  have hsum_le :
      (T.leafDepths.map fun p ↦ -((f p.1 / N) * Real.logb 2 (f p.1 / N)) -
        (f p.1 / N) * (p.2 : ℝ)).sum ≤
      (T.leafDepths.map fun p ↦ (((2 : ℝ)⁻¹) ^ p.2 - f p.1 / N) / Real.log 2).sum := by
    refine list_sum_map_le fun p hp ↦ ?_
    have ha : p.1 ∈ syms := hperm_ld.subset (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact gibbs_term_le (div_nonneg (hf p.1 ha) (le_of_lt hN)) p.2
  rw [list_sum_map_sub, ← hent, ← hwpl] at hsum_le
  have hrhs_eq :
      (T.leafDepths.map fun p ↦ (((2 : ℝ)⁻¹) ^ p.2 - f p.1 / N) / Real.log 2).sum = 0 := by
    rw [list_sum_map_div, list_sum_map_sub, codeTree_kraft_sum_eq_one T, hprob_sum, sub_self,
      zero_div]
  linarith

/-! ### Shannon Code Construction and Upper Bound -/

private def combTree {α : Type*} : (xs : List α) → xs ≠ [] → CodeTree α
  | [a], _ => .leaf a
  | a :: b :: rest, _ => .branch (.leaf a) (combTree (b :: rest) (List.cons_ne_nil _ _))

private lemma combTree_leaves {α : Type*} (xs : List α) (hne : xs ≠ []) :
    (combTree xs hne).leaves = xs := by
  match xs with
  | [] => exact absurd rfl hne
  | [a] => rfl
  | a :: b :: rest =>
    simp [combTree, CodeTree.leaves_branch, combTree_leaves (b :: rest) (List.cons_ne_nil _ _)]

private lemma combTree_weight_zero {α : Type*} {f : α → ℝ} {xs : List α} (hne : xs ≠ [])
    (hz : ∀ a ∈ xs, f a = 0) :
    (combTree xs hne).weight f = 0 := by
  rw [CodeTree.weight_eq_sum_leaves, combTree_leaves]
  exact List.sum_eq_zero fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact hz a ha

private lemma combTree_wpl_zero {α : Type*} {f : α → ℝ} {xs : List α} (hne : xs ≠ [])
    (hz : ∀ a ∈ xs, f a = 0) :
    (combTree xs hne).weightedPathLength f = 0 := by
  rw [CodeTree.weightedPathLength_eq_sum_leafDepths]
  refine List.sum_eq_zero fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hmem : p.1 ∈ xs := by
    have h1 : p.1 ∈ (combTree xs hne).leafDepths.map Prod.fst :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    rwa [CodeTree.map_fst_leafDepths, combTree_leaves] at h1
  simp [hz p.1 hmem]

private def leftmostLeaf {α : Type*} : CodeTree α → α
  | .leaf a => a
  | .branch l _ => leftmostLeaf l

private lemma leftmostLeaf_mem {α : Type*} (T : CodeTree α) : leftmostLeaf T ∈ T.leaves := by
  induction T with
  | leaf a => simp [leftmostLeaf]
  | branch l r ihl _ =>
    simp [leftmostLeaf, CodeTree.leaves_branch, ihl]

private def graftLeft {α : Type*} : CodeTree α → CodeTree α → CodeTree α
  | .leaf a, Tz => .branch (.leaf a) Tz
  | .branch l r, Tz => .branch (graftLeft l Tz) r

private lemma graftLeft_leaves_perm {α : Type*} (T Tz : CodeTree α) :
    (graftLeft T Tz).leaves.Perm (T.leaves ++ Tz.leaves) := by
  induction T with
  | leaf a => simp [graftLeft, CodeTree.leaves_branch]
  | branch l r ihl _ =>
    simp only [graftLeft, CodeTree.leaves_branch]
    exact (ihl.append_right r.leaves).trans
      (by simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := Tz.leaves) (l₂ := r.leaves)).append_left l.leaves)

private lemma graftLeft_weight {α : Type*} (f : α → ℝ) (T Tz : CodeTree α)
    (hTz : Tz.weight f = 0) :
    (graftLeft T Tz).weight f = T.weight f := by
  induction T with
  | leaf a => simp [graftLeft, CodeTree.weight_branch, hTz]
  | branch l r ihl _ => simp [graftLeft, CodeTree.weight_branch, ihl]

private lemma graftLeft_wpl {α : Type*} (f : α → ℝ) (T Tz : CodeTree α)
    (hTz_w : Tz.weight f = 0) (hTz_wpl : Tz.weightedPathLength f = 0) :
    (graftLeft T Tz).weightedPathLength f = T.weightedPathLength f + f (leftmostLeaf T) := by
  induction T with
  | leaf a =>
    simp [graftLeft, leftmostLeaf, CodeTree.weightedPathLength_branch,
      CodeTree.weightedPathLength_leaf, CodeTree.weight_leaf, hTz_w, hTz_wpl]
  | branch l r ihl _ =>
    simp only [graftLeft, leftmostLeaf, CodeTree.weightedPathLength_branch, ihl,
      graftLeft_weight f l Tz hTz_w]
    ring

private lemma foldl_max_ge_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons y ys ih => exact le_trans (le_max_left init y) (ih (max init y))

private lemma foldl_max_ge_elem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max 0 := by
  have hmem : ∀ (L : List ℕ) (init : ℕ), x ∈ L → x ≤ L.foldl max init := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons y ys ih =>
      intro init h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact le_trans (le_max_right init x) (foldl_max_ge_init ys (max init x))
      · exact ih (max init y) h'
  exact hmem l 0 hx

private lemma exists_codeTree_of_kraft_list {α : Type*} {xs : List α}
    (hne : xs ≠ []) (hnodup : xs.Nodup) {ℓ : α → ℕ} {L : ℕ}
    (hL : ∀ a ∈ xs, ℓ a ≤ L)
    (hkraft : (xs.map fun a ↦ 2 ^ (L - ℓ a)).sum ≤ 2 ^ L)
    {w : α → ℝ} (hw : ∀ a ∈ xs, 0 ≤ w a) :
    ∃ T : CodeTree α, T.leaves.Perm xs ∧
      T.weightedPathLength w ≤ (xs.map fun a ↦ (ℓ a : ℝ) * w a).sum := by
  classical
  let s : Finset α := xs.toFinset
  have hs_sum : (∑ a ∈ s, 2 ^ (L - ℓ a)) = (xs.map fun a ↦ 2 ^ (L - ℓ a)).sum := by
    rw [List.sum_toFinset _ hnodup]
  have hL' : ∀ a ∈ s, ℓ a ≤ L := fun a ha ↦ hL a (List.mem_toFinset.mp ha)
  have hkraft' : (∑ a ∈ s, 2 ^ (L - ℓ a)) ≤ 2 ^ L := hs_sum ▸ hkraft
  rcases exists_isPrefixFree_of_kraft_nat s ℓ L hL' hkraft' with ⟨code, hinj, hpf, hlen⟩
  have hinj' : Set.InjOn code {a | a ∈ xs} := by
    intro a ha b hb hab
    exact hinj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) hab
  have hpf' : InformationTheory.IsPrefixFree (code '' {a | a ∈ xs}) := by
    have hset : (s : Set α) = {a | a ∈ xs} := by ext a; simp [s]
    rwa [hset] at hpf
  rcases exists_codeTree_of_isPrefixFree hne hnodup hinj' hpf' hw with ⟨T, hperm, hwpl⟩
  refine ⟨T, hperm, ?_⟩
  have hmap_eq : (xs.map fun a ↦ (code a).length • w a) = xs.map fun a ↦ (ℓ a : ℝ) * w a := by
    refine List.map_congr_left fun a ha ↦ ?_
    rw [nsmul_eq_mul, hlen a (List.mem_toFinset.mpr ha)]
  rwa [hmap_eq] at hwpl

private lemma list_flatten_map_singleton {γ : Type*} (L : List γ) :
    (L.map fun x ↦ [x]).flatten = L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- **Shannon Entropy Upper Bound for Optimal Huffman Trees**: for distinct symbols `syms` with
nonnegative frequencies `f` summing to `N > 0`, every Huffman tree `T` (`IsHuffmanBuild`)
satisfies `T.weightedPathLength f / N ≤ 1 + H(f)`. -/
theorem avgLen_le_one_add_empiricalEntropy {α : Type*} {syms : List α}
    (hnodup : syms.Nodup) {f : α → ℝ} (hf : ∀ a ∈ syms, 0 ≤ f a)
    (hN : 0 < (syms.map f).sum) {T : CodeTree α}
    (hbuild : IsHuffmanBuild f (syms.map .leaf) T) :
    T.weightedPathLength f / (syms.map f).sum ≤ 1 + empiricalEntropy f syms := by
  classical
  set N := (syms.map f).sum
  let pos := syms.filter fun a ↦ decide (0 < f a)
  let zeros := syms.filter fun a ↦ !decide (0 < f a)
  have hperm_split : syms.Perm (pos ++ zeros) :=
    list_perm_filter_append_not (fun a ↦ decide (0 < f a)) syms
  have hpos_nodup : pos.Nodup := hnodup.filter _
  have hzeros_zero : ∀ a ∈ zeros, f a = 0 := fun a ha ↦ by
    have hmem := List.mem_filter.mp ha
    have hge := hf a hmem.1
    have hnot : ¬ 0 < f a := by simpa using hmem.2
    linarith
  have hpos_sum : (pos.map f).sum = N := by
    have h1 := (hperm_split.map f).sum_eq
    rw [List.map_append, List.sum_append] at h1
    have h0 : (zeros.map f).sum = 0 := List.sum_eq_zero fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact hzeros_zero a ha
    linarith
  have hpos_ne : pos ≠ [] := by
    intro hnil
    rw [hnil, List.map_nil, List.sum_nil] at hpos_sum
    linarith
  have hpos_gt : ∀ a ∈ pos, 0 < f a := fun a ha ↦ by
    have := (List.mem_filter.mp ha).2
    simpa using this
  have hpos_le_N : ∀ a ∈ pos, f a ≤ N := fun a ha ↦ by
    rw [← hpos_sum]
    exact List.single_le_sum (fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; exact le_of_lt (hpos_gt b hb))
      (f a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  let ℓ : α → ℕ := fun a ↦ ⌈-Real.logb 2 (f a / N)⌉₊
  have hℓ_spec : ∀ a ∈ pos,
      -Real.logb 2 (f a / N) ≤ (ℓ a : ℝ) ∧
      (ℓ a : ℝ) ≤ -Real.logb 2 (f a / N) + 1 ∧
      ((2 : ℝ)⁻¹) ^ (ℓ a) ≤ f a / N := by
    intro a ha
    have hpa_pos : 0 < f a / N := div_pos (hpos_gt a ha) hN
    have hpa_le1 : f a / N ≤ 1 := (div_le_one hN).mpr (hpos_le_N a ha)
    have hlog_nonpos : Real.logb 2 (f a / N) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (le_of_lt hpa_pos) hpa_le1
    have hneg_nonneg : 0 ≤ -Real.logb 2 (f a / N) := neg_nonneg.mpr hlog_nonpos
    have hge : -Real.logb 2 (f a / N) ≤ (ℓ a : ℝ) := Nat.le_ceil _
    have hlt : (ℓ a : ℝ) < -Real.logb 2 (f a / N) + 1 := Nat.ceil_lt_add_one hneg_nonneg
    have hpow : ((2 : ℝ)⁻¹) ^ (ℓ a) ≤ f a / N := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 (f a / N)) = f a / N :=
        Real.rpow_logb (by norm_num) (by norm_num) hpa_pos
      rw [← h1]
      have h2 : ((2 : ℝ)⁻¹) ^ (ℓ a) = (2 : ℝ) ^ (-(ℓ a : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
      rw [h2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact ⟨hge, le_of_lt hlt, hpow⟩
  let L : ℕ := (pos.map ℓ).foldl max 0
  have hL : ∀ a ∈ pos, ℓ a ≤ L := fun a ha ↦
    foldl_max_ge_elem (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hkraft_real : (pos.map fun a ↦ ((2 : ℝ)⁻¹) ^ (ℓ a)).sum ≤ 1 := by
    have h1 : (pos.map fun a ↦ ((2 : ℝ)⁻¹) ^ (ℓ a)).sum ≤ (pos.map fun a ↦ f a / N).sum :=
      list_sum_map_le fun a ha ↦ (hℓ_spec a ha).2.2
    have h2 : (pos.map fun a ↦ f a / N).sum = 1 := by
      rw [list_sum_map_div, hpos_sum, div_self (ne_of_gt hN)]
    linarith
  have hkraft_nat_eq : (((pos.map fun a ↦ (2 : ℕ) ^ (L - ℓ a)).sum : ℕ) : ℝ) =
      (2 : ℝ) ^ L * (pos.map fun a ↦ ((2 : ℝ)⁻¹) ^ (ℓ a)).sum := by
    have hmul : ∀ (xs : List α), (∀ a ∈ xs, ℓ a ≤ L) →
        (((xs.map fun a ↦ (2 : ℕ) ^ (L - ℓ a)).sum : ℕ) : ℝ) =
          (2 : ℝ) ^ L * (xs.map fun a ↦ ((2 : ℝ)⁻¹) ^ (ℓ a)).sum := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a as ih =>
        have ha : ℓ a ≤ L := hxs a List.mem_cons_self
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        rw [ih (fun b hb ↦ hxs b (List.mem_cons_of_mem a hb)), mul_add]
        congr 1
        have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - ℓ a) * (2 : ℝ) ^ (ℓ a) := by
          rw [← pow_add, Nat.sub_add_cancel ha]
        rw [Nat.cast_pow, Nat.cast_ofNat, hpow, mul_assoc, inv_pow,
          mul_inv_cancel₀ (by positivity), mul_one]
    exact hmul pos hL
  have hkraft_nat : (pos.map fun a ↦ (2 : ℕ) ^ (L - ℓ a)).sum ≤ 2 ^ L := by
    have hR : (((pos.map fun a ↦ (2 : ℕ) ^ (L - ℓ a)).sum : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
      rw [hkraft_nat_eq, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
    exact Nat.cast_le.mp hR
  have hent_pos : empiricalEntropy f syms =
      -(pos.map fun a ↦ (f a / N) * Real.logb 2 (f a / N)).sum := by
    unfold empiricalEntropy
    have h1 := (hperm_split.map fun a ↦ (f a / N) * Real.logb 2 (f a / N)).sum_eq
    rw [List.map_append, List.sum_append] at h1
    have h0 : (zeros.map fun a ↦ (f a / N) * Real.logb 2 (f a / N)).sum = 0 :=
      List.sum_eq_zero fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        simp [hzeros_zero a ha]
    change -(syms.map fun a ↦ (f a / N) * Real.logb 2 (f a / N)).sum = _
    linarith
  have hshannon_bound :
      (pos.map fun a ↦ (ℓ a : ℝ) * f a).sum ≤ N * (1 + empiricalEntropy f syms) := by
    rw [hent_pos]
    have h1 : (pos.map fun a ↦ (ℓ a : ℝ) * f a).sum ≤
        (pos.map fun a ↦ (-Real.logb 2 (f a / N) + 1) * f a).sum :=
      list_sum_map_le fun a ha ↦
        mul_le_mul_of_nonneg_right (hℓ_spec a ha).2.1 (le_of_lt (hpos_gt a ha))
    have h2 : (pos.map fun a ↦ (-Real.logb 2 (f a / N) + 1) * f a).sum =
        N * (1 - (pos.map fun a ↦ (f a / N) * Real.logb 2 (f a / N)).sum) := by
      have hsplit : ∀ (xs : List α),
          (xs.map fun a ↦ (-Real.logb 2 (f a / N) + 1) * f a).sum =
            (xs.map f).sum - N * (xs.map fun a ↦ (f a / N) * Real.logb 2 (f a / N)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          field_simp [ne_of_gt hN]
          ring
      rw [hsplit pos, hpos_sum]
      ring
    linarith
  suffices hEx : ∃ T' : CodeTree α, T'.leaves.Perm syms ∧
      T'.weightedPathLength f ≤ N * (1 + empiricalEntropy f syms) by
    rcases hEx with ⟨T', hperm', hwpl'⟩
    rw [div_le_iff₀ hN]
    have hopt := hbuild.weightedPathLength_le T' hperm'
    linarith
  by_cases hzeros_nil : zeros = []
  · have hpos_perm : pos.Perm syms := by
      simpa [hzeros_nil] using hperm_split.symm
    rcases exists_codeTree_of_kraft_list hpos_ne hpos_nodup hL hkraft_nat
        (fun a ha ↦ le_of_lt (hpos_gt a ha)) with ⟨T', hperm', hwpl'⟩
    exact ⟨T', hperm'.trans hpos_perm, le_trans hwpl' hshannon_bound⟩
  · let Tz := combTree zeros hzeros_nil
    have hTz_leaves : Tz.leaves = zeros := combTree_leaves zeros hzeros_nil
    have hTz_w : Tz.weight f = 0 := combTree_weight_zero hzeros_nil hzeros_zero
    have hTz_wpl : Tz.weightedPathLength f = 0 := combTree_wpl_zero hzeros_nil hzeros_zero
    rcases eq_or_lt_of_le hkraft_nat with hkraft_eq | hkraft_lt
    · -- Case 1: exact Kraft equality => every positive symbol is dyadic
      have hsum_eq1 : (pos.map fun a ↦ ((2 : ℝ)⁻¹) ^ (ℓ a)).sum = 1 := by
        have h1 : (2 : ℝ) ^ L * (pos.map fun a ↦ ((2 : ℝ)⁻¹) ^ (ℓ a)).sum = (2 : ℝ) ^ L * 1 := by
          rw [mul_one, ← hkraft_nat_eq, hkraft_eq, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ L ≠ 0) h1
      have hdyadic : ∀ a ∈ pos, ((2 : ℝ)⁻¹) ^ (ℓ a) = f a / N := by
        have hdiff_zero : (pos.map fun a ↦ f a / N - ((2 : ℝ)⁻¹) ^ (ℓ a)).sum = 0 := by
          rw [list_sum_map_sub, list_sum_map_div, hpos_sum, div_self (ne_of_gt hN), hsum_eq1,
            sub_self]
        have hall := list_eq_zero_of_sum_eq_zero (fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
          linarith [(hℓ_spec b hb).2.2]) hdiff_zero
        intro a ha
        have h0 := hall (f a / N - ((2 : ℝ)⁻¹) ^ (ℓ a)) (List.mem_map.mpr ⟨a, ha, rfl⟩)
        linarith
      have hshannon_exact :
          (pos.map fun a ↦ (ℓ a : ℝ) * f a).sum = N * empiricalEntropy f syms := by
        rw [hent_pos]
        have hterm : ∀ a ∈ pos, (ℓ a : ℝ) * f a = (-N) * ((f a / N) * Real.logb 2 (f a / N)) := by
          intro a ha
          have hlog : Real.logb 2 (f a / N) = -(ℓ a : ℝ) := by
            rw [← hdyadic a ha, inv_pow, Real.logb_inv, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num), mul_one]
          rw [hlog]
          field_simp [ne_of_gt hN]
        have hmap : (pos.map fun a ↦ (ℓ a : ℝ) * f a).sum =
            (pos.map fun a ↦ (-N) * ((f a / N) * Real.logb 2 (f a / N))).sum := by
          congr 1; exact List.map_congr_left hterm
        rw [hmap, list_sum_map_mul_left]
        ring
      rcases exists_codeTree_of_kraft_list hpos_ne hpos_nodup hL hkraft_nat
          (fun a ha ↦ le_of_lt (hpos_gt a ha)) with ⟨Tpos, hperm_pos, hwpl_pos⟩
      refine ⟨graftLeft Tpos Tz, ?_, ?_⟩
      · exact (graftLeft_leaves_perm Tpos Tz).trans
          ((hperm_pos.append_right Tz.leaves).trans (by rw [hTz_leaves]; exact hperm_split.symm))
      · rw [graftLeft_wpl f Tpos Tz hTz_w hTz_wpl]
        have hlm_mem : leftmostLeaf Tpos ∈ pos := hperm_pos.subset (leftmostLeaf_mem Tpos)
        have hlm_le : f (leftmostLeaf Tpos) ≤ N := hpos_le_N _ hlm_mem
        linarith
    · -- Case 2: strict Kraft slack => allocate dummy leaf `none` at depth `L` and graft `Tz`
      let posOpt : List (Option α) := pos.map some ++ [none]
      have hposOpt_ne : posOpt ≠ [] := by simp [posOpt]
      have hposOpt_nodup : posOpt.Nodup := by
        rw [List.nodup_append]
        refine ⟨hpos_nodup.map (Option.some_injective α), List.nodup_singleton none, ?_⟩
        intro x hx y hy
        simp only [List.mem_map, List.mem_singleton] at hx hy
        rcases hx with ⟨a, _, rfl⟩
        subst hy
        simp
      let ℓOpt : Option α → ℕ := Option.elim' L ℓ
      let fOpt : Option α → ℝ := Option.elim' 0 f
      have hLOpt : ∀ x ∈ posOpt, ℓOpt x ≤ L := by
        intro x hx
        simp only [posOpt, List.mem_append, List.mem_map, List.mem_singleton] at hx
        rcases hx with ⟨a, ha, rfl⟩ | rfl
        · exact hL a ha
        · exact le_refl L
      have hkraftOpt : (posOpt.map fun x ↦ 2 ^ (L - ℓOpt x)).sum ≤ 2 ^ L := by
        simp only [posOpt, List.map_append, List.sum_append, List.map_map, Function.comp_def,
          List.map_singleton, List.sum_singleton, ℓOpt, Option.elim'_some, Option.elim'_none,
          Nat.sub_self, pow_zero]
        omega
      have hfOpt_nonneg : ∀ x ∈ posOpt, 0 ≤ fOpt x := by
        intro x hx
        simp only [posOpt, List.mem_append, List.mem_map, List.mem_singleton] at hx
        rcases hx with ⟨a, ha, rfl⟩ | rfl
        · exact le_of_lt (hpos_gt a ha)
        · exact le_refl 0
      rcases exists_codeTree_of_kraft_list hposOpt_ne hposOpt_nodup hLOpt hkraftOpt hfOpt_nonneg
          with ⟨Topt, hperm_opt, hwpl_opt⟩
      let subTree : Option α → CodeTree α := Option.elim' Tz CodeTree.leaf
      let T' : CodeTree α := (Topt.map subTree).join
      refine ⟨T', ?_, ?_⟩
      · have hleaves : T'.leaves.Perm (pos ++ zeros) := by
          rw [CodeTree.leaves_join, CodeTree.leaves_map, List.map_map]
          have h1 := (hperm_opt.map (CodeTree.leaves ∘ subTree)).flatten
          simpa [posOpt, Function.comp_def, subTree, hTz_leaves, List.map_append,
            List.flatten_append, List.map_map, list_flatten_map_singleton] using h1
        exact hleaves.trans hperm_split.symm
      · have hwpl_T' : T'.weightedPathLength f = Topt.weightedPathLength fOpt := by
          rw [CodeTree.weightedPathLength_join, codeTree_weightedPathLength_map,
            CodeTree.leaves_map, List.map_map]
          have hwt_eq : (fun x ↦ (subTree x).weight f) = fOpt := by
            funext x; cases x <;> simp [subTree, fOpt, hTz_w, CodeTree.weight_leaf]
          have hsub_zero :
              (Topt.leaves.map (fun x ↦ (subTree x).weightedPathLength f)).sum = 0 := by
            refine List.sum_eq_zero fun y hy ↦ ?_
            rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
            cases x <;> simp [subTree, hTz_wpl, CodeTree.weightedPathLength_leaf]
          rw [hwt_eq, Function.comp_def, hsub_zero, add_zero]
        have hsum_opt : (posOpt.map fun x ↦ (ℓOpt x : ℝ) * fOpt x).sum =
            (pos.map fun a ↦ (ℓ a : ℝ) * f a).sum := by
          simp [posOpt, ℓOpt, fOpt, List.map_append, List.map_map, Function.comp_def]
        rw [hwpl_T']
        linarith

/-- **Theorem 4.3 (`thm:HuffmanEntropy`, `main.tex:350-355`, real frequencies)**:
for distinct symbols `syms` with nonnegative frequencies `f` summing to `N > 0`, every Huffman
code tree `T` (`IsHuffmanBuild f (syms.map .leaf) T`) satisfies
`H(f) ≤ T.weightedPathLength f / N ≤ 1 + H(f)`. -/
theorem huffman_entropy_bounds {α : Type*} {syms : List α}
    (hnodup : syms.Nodup) {f : α → ℝ} (hf : ∀ a ∈ syms, 0 ≤ f a)
    (hN : 0 < (syms.map f).sum) {T : CodeTree α}
    (hbuild : IsHuffmanBuild f (syms.map .leaf) T) :
    empiricalEntropy f syms ≤ T.weightedPathLength f / (syms.map f).sum ∧
    T.weightedPathLength f / (syms.map f).sum ≤ 1 + empiricalEntropy f syms :=
  ⟨empiricalEntropy_le_avgLen hf hN hbuild.leaves_perm,
    avgLen_le_one_add_empiricalEntropy hnodup hf hN hbuild⟩

/-- **Theorem 4.3 (`thm:HuffmanEntropy`, `main.tex:350-355`, `ℕ` frequencies on two-queue
`huffman`)**: for distinct symbols `syms` with natural-number frequencies `f` summing to `N > 0`,
the two-queue Huffman weighted length satisfies
`H(f) ≤ huffmanWeightedLen f syms / N ≤ 1 + H(f)`. -/
theorem huffman_entropy_bounds_nat {α : Type} {syms : List α}
    (hnodup : syms.Nodup) (f : α → ℕ)
    (hN : 0 < (syms.map f).sum) :
    let fR : α → ℝ := fun a ↦ (f a : ℝ)
    let N : ℝ := ((syms.map f).sum : ℝ)
    empiricalEntropy fR syms ≤ (huffmanWeightedLen f syms : ℝ) / N ∧
    (huffmanWeightedLen f syms : ℝ) / N ≤ 1 + empiricalEntropy fR syms := by
  intro fR N
  have hne : syms ≠ [] := by
    rintro rfl
    simp at hN
  obtain ⟨T, hT, hbuild, _⟩ := huffman_spec (w := f) hne (fun _ _ ↦ Nat.zero_le _)
  have hf_sum : (syms.map fR).sum = N := list_sum_map_natCast syms f
  have hN_pos : 0 < (syms.map fR).sum := by
    rw [hf_sum]
    exact Nat.cast_pos.mpr hN
  have hbuildR : IsHuffmanBuild fR (syms.map .leaf) T := by
    have hmap : ∀ {F : List (CodeTree α)} {T₀ : CodeTree α},
        IsHuffmanBuild f F T₀ → IsHuffmanBuild fR F T₀ := by
      intro F T₀ hb
      induction hb with
      | single t => exact .single t
      | step hmin _ ih =>
        refine .step ⟨hmin.perm, fun t ht ↦ ?_⟩ ih
        have hw_cast : ∀ (u : CodeTree α), u.weight fR = ((u.weight f : ℕ) : ℝ) := fun u ↦ by
          rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves]
          exact list_sum_map_natCast u.leaves f
        rw [hw_cast, hw_cast, hw_cast]
        exact ⟨Nat.cast_le.mpr (hmin.weight_le t ht).1, Nat.cast_le.mpr (hmin.weight_le t ht).2⟩
    exact hmap hbuild
  have hwpl_cast : T.weightedPathLength fR = ((T.weightedPathLength f : ℕ) : ℝ) := by
    rw [CodeTree.weightedPathLength_eq_sum_leafDepths,
      CodeTree.weightedPathLength_eq_sum_leafDepths]
    have h1 := list_sum_map_natCast T.leafDepths (fun p ↦ p.2 • f p.1)
    simpa [fR, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul] using h1
  have hbounds := huffman_entropy_bounds hnodup (fun _ _ ↦ Nat.cast_nonneg _) hN_pos hbuildR
  rw [huffmanWeightedLen_eq_of_huffman hT, ← hwpl_cast, ← hf_sum]
  exact hbounds

end Papers.arxiv_2603_24882
