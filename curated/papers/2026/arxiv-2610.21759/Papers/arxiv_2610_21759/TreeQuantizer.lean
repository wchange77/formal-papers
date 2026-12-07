module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Meng He, Chuan Huang, Hengtao He,
   Shenghui Song, Jun Zhang, Khaled B. Letaief, "Model-Driven Deep Learning for Distributed
   Detection with Low-Bit Quantization", arXiv:2610.21759 (v1),
   https://arxiv.org/abs/2610.21759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_21759.SystemModel

/-!
# Tree-Based Multi-Bit Quantizer and Sequential Dithering Equivalence

Formalizes Section IV.A (`sec:multi_bit`) and Appendix D (`append:proof_tree_distribution`) of
*Model-Driven Deep Learning for Distributed Detection with Low-Bit Quantization*
(`arXiv:2610.21759v1`).

## Main declarations

* `Papers.«arxiv-2610.21759».codewordToIndex`, `Papers.«arxiv-2610.21759».indexToCodeword`,
  `Papers.«arxiv-2610.21759».codewordEquivIndex`: bijective mapping between $M$-bit binary
  codewords $\mathbf{b} \in \{0, 1\}^M$ and quantization level indices $l \in \{0, \dots, 2^M - 1\}$
  (`\eqref{eq:index_bit_mapping}`).
* `Papers.«arxiv-2610.21759».treeNodeAt`, `Papers.«arxiv-2610.21759».treeInternalNode`,
  `Papers.«arxiv-2610.21759».treeNodeAt_eq_iff`: level-order complete binary decision tree
  traversal rule (`\eqref{eq:traversal_rule}`), closed-form node index, and prefix injectivity.
* `Papers.«arxiv-2610.21759».treeCodewordProb`, `Papers.«arxiv-2610.21759».treeLevelProb`,
  `Papers.«arxiv-2610.21759».isProbVec_treeCodewordProb`,
  `Papers.«arxiv-2610.21759».isProbVec_treeLevelProb`: model-induced codeword and level probability
  mass functions (`\eqref{eq:codeword_prob}`) and proof that they form valid probability vectors
  for all internal branching probabilities $\gamma_v \in [0, 1]$.
* `Papers.«arxiv-2610.21759».seqDitherCodeword`,
  `Papers.«arxiv-2610.21759».sequential_dithering_eq_treeLevelProb`: sequential dithering
  quantizer (`\eqref{eq:tree_dither}`) and Proposition 2 (`\label{prop:tree_distribution}`,
  `\eqref{eq:prop_level}`), establishing that sequential dithering with independent
  $\mathrm{Uniform}(0, 1)$ dither variables realizes the exact model-induced level distribution.
* `Papers.«arxiv-2610.21759».treeControllerKernel`,
  `Papers.«arxiv-2610.21759».condMsgProb_treeControllerKernel`: Markov kernel induced by a
  measurable tree probability controller $G$ and its class-conditional message probability.

## Source correspondence

* `\label{eq:index_bit_mapping}`: `Papers.«arxiv-2610.21759».codewordEquivIndex`.
* `\label{eq:branching_prob}` & `\label{eq:traversal_rule}`:
  `Papers.«arxiv-2610.21759».treeNodeAt`, `Papers.«arxiv-2610.21759».treeInternalNode`.
* `\label{eq:codeword_prob}`: `Papers.«arxiv-2610.21759».treeCodewordProb`,
  `Papers.«arxiv-2610.21759».treeLevelProb`.
* `\label{eq:tree_dither}` & `\label{prop:tree_distribution}` (`\label{eq:prop_level}`):
  `Papers.«arxiv-2610.21759».seqDitherCodeword`,
  `Papers.«arxiv-2610.21759».sequential_dithering_eq_treeLevelProb`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_21759

/-! ### Bijective index-to-bit mapping -/

section IndexBitMapping

/-- Natural-number quantization level index $l = \sum_{m=1}^M b_m 2^{M-m}$ associated with an
$M$-bit binary codeword `b : Fin M → Fin 2` (`\eqref{eq:index_bit_mapping}`). -/
def codewordToIndexNat {M : ℕ} (b : Fin M → Fin 2) : ℕ :=
  ∑ m : Fin M, (b m).val * 2 ^ (M - 1 - m.1)

@[simp]
lemma codewordToIndexNat_zero (b : Fin 0 → Fin 2) : codewordToIndexNat b = 0 := by
  simp [codewordToIndexNat]

lemma codewordToIndexNat_succ {n : ℕ} (b : Fin (n + 1) → Fin 2) :
    codewordToIndexNat b =
      (b 0).val * 2 ^ n + codewordToIndexNat (fun i : Fin n ↦ b i.succ) := by
  rw [codewordToIndexNat, Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : n + 1 - 1 - (i.succ).1 = n - 1 - i.1 := by
    simp only [Fin.val_succ]
    omega
  rw [hsub]

/-- Every $M$-bit codeword maps to a natural number strictly less than $2^M$. -/
theorem codewordToIndexNat_lt_two_pow {M : ℕ} (b : Fin M → Fin 2) :
    codewordToIndexNat b < 2 ^ M := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [codewordToIndexNat_succ]
    have hb0 : (b 0).val ≤ 1 := Nat.le_of_lt_succ (b 0).2
    have htail : codewordToIndexNat (fun i : Fin n ↦ b i.succ) < 2 ^ n := ih _
    calc (b 0).val * 2 ^ n + codewordToIndexNat (fun i : Fin n ↦ b i.succ)
        < 1 * 2 ^ n + 2 ^ n :=
          Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hb0) htail
      _ = 2 ^ (n + 1) := by ring

/-- Quantization level index in `Fin (2 ^ M)` corresponding to an $M$-bit binary codeword
`b : Fin M → Fin 2` (`\eqref{eq:index_bit_mapping}`). -/
def codewordToIndex {M : ℕ} (b : Fin M → Fin 2) : Fin (2 ^ M) :=
  ⟨codewordToIndexNat b, codewordToIndexNat_lt_two_pow b⟩

lemma codewordToIndex_val {M : ℕ} (b : Fin M → Fin 2) :
    (codewordToIndex b).1 = codewordToIndexNat b :=
  rfl

/-- Inverse binary expansion mapping a level index `l : Fin (2 ^ M)` to its $M$-bit codeword
$\mathbf{b}^{(l)} \in \{0, 1\}^M$ (`\eqref{eq:index_bit_mapping}`). -/
def indexToCodeword {M : ℕ} (l : Fin (2 ^ M)) (m : Fin M) : Fin 2 :=
  ⟨(l.1 / 2 ^ (M - 1 - m.1)) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- `indexToCodeword` is a left inverse to `codewordToIndex` (`\eqref{eq:index_bit_mapping}`). -/
@[simp]
theorem indexToCodeword_codewordToIndex {M : ℕ} (b : Fin M → Fin 2) :
    indexToCodeword (codewordToIndex b) = b := by
  induction M with
  | zero =>
    ext m
    exact Fin.elim0 m
  | succ n ih =>
    ext m
    refine Fin.cases ?_ ?_ m
    · simp only [indexToCodeword, codewordToIndex, codewordToIndexNat_succ, Fin.val_zero,
        Nat.add_sub_cancel, Nat.sub_zero]
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      rw [add_comm, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt (codewordToIndexNat_lt_two_pow _), zero_add,
        Nat.mod_eq_of_lt (b 0).2]
    · intro i
      have hi_eq : (indexToCodeword (codewordToIndex b) i.succ).val =
          (indexToCodeword (codewordToIndex (fun j : Fin n ↦ b j.succ)) i).val := by
        simp only [indexToCodeword, codewordToIndex, codewordToIndexNat_succ, Fin.val_succ]
        have hsub : n + 1 - 1 - (i.1 + 1) = n - 1 - i.1 := by omega
        rw [hsub]
        have hexp : n = (n - 1 - i.1) + (i.1 + 1) := by omega
        have hpow : 2 ^ n = 2 ^ (i.1 + 1) * 2 ^ (n - 1 - i.1) := by
          conv_lhs => rw [hexp, pow_add, mul_comm]
        have hpos : 0 < 2 ^ (n - 1 - i.1) := Nat.two_pow_pos _
        rw [hpow, ← mul_assoc, add_comm, Nat.add_mul_div_right _ _ hpos, add_comm,
          pow_succ', Nat.mul_left_comm, Nat.mul_add_mod]
      rw [hi_eq, ih]

/-- `indexToCodeword` is a right inverse to `codewordToIndex` (`\eqref{eq:index_bit_mapping}`). -/
@[simp]
theorem codewordToIndex_indexToCodeword {M : ℕ} (l : Fin (2 ^ M)) :
    codewordToIndex (indexToCodeword l) = l := by
  have hinj : Function.Injective (@codewordToIndex M) :=
    fun a b h ↦ by rw [← indexToCodeword_codewordToIndex a, ← indexToCodeword_codewordToIndex b, h]
  have hbij : Function.Bijective (@codewordToIndex M) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  obtain ⟨b, rfl⟩ := hbij.2 l
  rw [indexToCodeword_codewordToIndex]

/-- Bijective correspondence between $M$-bit binary codewords `Fin M → Fin 2` and quantization
level indices `Fin (2 ^ M)` (`\eqref{eq:index_bit_mapping}`). -/
def codewordEquivIndex (M : ℕ) : (Fin M → Fin 2) ≃ Fin (2 ^ M) where
  toFun := codewordToIndex
  invFun := indexToCodeword
  left_inv := indexToCodeword_codewordToIndex
  right_inv := codewordToIndex_indexToCodeword

@[simp]
lemma codewordEquivIndex_apply {M : ℕ} (b : Fin M → Fin 2) :
    codewordEquivIndex M b = codewordToIndex b :=
  rfl

@[simp]
lemma codewordEquivIndex_symm_apply {M : ℕ} (l : Fin (2 ^ M)) :
    (codewordEquivIndex M).symm l = indexToCodeword l :=
  rfl

end IndexBitMapping

/-! ### Complete binary decision tree traversal -/

section TreeTraversal

/-- Level-order node index $v_m$ reached after $m \le M$ steps along the binary decision tree path
determined by codeword `b : Fin M → Fin 2`, starting from root $v_0 = 0$ and updating via
$v_m = 2 v_{m-1} + b_m + 1$ (`\eqref{eq:traversal_rule}`). -/
def treeNodeAt {M : ℕ} (b : Fin M → Fin 2) : (m : ℕ) → m ≤ M → ℕ
  | 0, _ => 0
  | m + 1, hm => 2 * treeNodeAt b m (Nat.le_of_succ_le hm) + (b ⟨m, hm⟩).val + 1

@[simp]
lemma treeNodeAt_zero {M : ℕ} (b : Fin M → Fin 2) (hm : 0 ≤ M) :
    treeNodeAt b 0 hm = 0 :=
  rfl

lemma treeNodeAt_succ {M : ℕ} (b : Fin M → Fin 2) (m : ℕ) (hm : m + 1 ≤ M) :
    treeNodeAt b (m + 1) hm =
      2 * treeNodeAt b m (Nat.le_of_succ_le hm) + (b ⟨m, hm⟩).val + 1 :=
  rfl

/-- Exact closed form for the level-order tree node index after $m$ steps:
$v_m = (2^m - 1) + \sum_{j=0}^{m-1} b_j 2^{m - 1 - j}$. -/
theorem treeNodeAt_eq {M : ℕ} (b : Fin M → Fin 2) (m : ℕ) (hm : m ≤ M) :
    treeNodeAt b m hm =
      (2 ^ m - 1) +
        ∑ j : Fin m, (b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩).val * 2 ^ (m - 1 - j.1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [treeNodeAt_succ, ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum :
        2 * ∑ j : Fin k, (b ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩).val *
          2 ^ (k - 1 - j.1) =
        ∑ j : Fin k, (b ⟨j.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hm⟩).val *
          2 ^ (k - j.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : k - j.1 = (k - 1 - j.1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- After $m$ steps, the node index satisfies $v_m < 2^{m+1} - 1$. -/
theorem treeNodeAt_lt_two_pow_sub_one {M : ℕ} (b : Fin M → Fin 2) (m : ℕ) (hm : m ≤ M) :
    treeNodeAt b m hm < 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [treeNodeAt_succ]
    have hk : treeNodeAt b k (Nat.le_of_succ_le hm) < 2 ^ (k + 1) - 1 := ih (Nat.le_of_succ_le hm)
    have hb : (b ⟨k, hm⟩).val ≤ 1 := Nat.le_of_lt_succ (b ⟨k, hm⟩).2
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    omega

/-- For any step $m < M$, the visited node index lies strictly below $2^M - 1$ and is therefore a
valid internal node index. -/
theorem treeNodeAt_lt_internal_bound {M : ℕ} (b : Fin M → Fin 2) {m : ℕ} (hm : m < M) :
    treeNodeAt b m (Nat.le_of_lt hm) < 2 ^ M - 1 := by
  calc treeNodeAt b m (Nat.le_of_lt hm)
      < 2 ^ (m + 1) - 1 := treeNodeAt_lt_two_pow_sub_one b m (Nat.le_of_lt hm)
    _ ≤ 2 ^ M - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hm) 1

/-- Internal node $v_{m-1} \in \{0, \dots, 2^M - 2\}$ visited at step $m \in \{0, \dots, M - 1\}$
along the tree path of codeword `b` (`\eqref{eq:traversal_rule}`). -/
def treeInternalNode {M : ℕ} (b : Fin M → Fin 2) (m : Fin M) : Fin (2 ^ M - 1) :=
  ⟨treeNodeAt b m.1 (Nat.le_of_lt m.2), treeNodeAt_lt_internal_bound b m.2⟩

/-- At the leaf ($m = M$), the reached node index equals $(2^M - 1) + l$ where $l$ is the
codeword index (`\eqref{eq:traversal_rule}`). -/
theorem treeNodeAt_leaf {M : ℕ} (b : Fin M → Fin 2) :
    treeNodeAt b M le_rfl = (2 ^ M - 1) + codewordToIndexNat b := by
  rw [treeNodeAt_eq, codewordToIndexNat]

/-- Prefix injectivity of tree traversal (`Appendix D`): two codewords reach the same node at
depth $m$ if and only if their first $m$ bits agree identically. -/
theorem treeNodeAt_eq_iff {M : ℕ} (b b' : Fin M → Fin 2) (m : ℕ) (hm : m ≤ M) :
    treeNodeAt b m hm = treeNodeAt b' m hm ↔
      ∀ j : Fin m,
        b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ = b' ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := by
  induction m with
  | zero =>
    simp only [treeNodeAt_zero, true_iff]
    intro j
    exact Fin.elim0 j
  | succ k ih =>
    simp only [treeNodeAt_succ]
    have hb : (b ⟨k, hm⟩).val < 2 := (b ⟨k, hm⟩).2
    have hb' : (b' ⟨k, hm⟩).val < 2 := (b' ⟨k, hm⟩).2
    have hsplit :
        2 * treeNodeAt b k (Nat.le_of_succ_le hm) + (b ⟨k, hm⟩).val + 1 =
          2 * treeNodeAt b' k (Nat.le_of_succ_le hm) + (b' ⟨k, hm⟩).val + 1 ↔
        treeNodeAt b k (Nat.le_of_succ_le hm) = treeNodeAt b' k (Nat.le_of_succ_le hm) ∧
          b ⟨k, hm⟩ = b' ⟨k, hm⟩ := by
      constructor
      · intro h
        refine ⟨by omega, Fin.ext (by omega)⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
    rw [hsplit, ih (Nat.le_of_succ_le hm)]
    constructor
    · rintro ⟨hpref, hlast⟩ j
      refine Fin.lastCases ?_ ?_ j
      · exact hlast
      · intro i
        exact hpref i
    · intro hall
      refine ⟨fun i ↦ hall i.castSucc, hall (Fin.last k)⟩

/-- Internal node equality at step `m : Fin M` is equivalent to prefix equality of the first `m`
bits (`Appendix D`). -/
theorem treeInternalNode_eq_iff {M : ℕ} (b b' : Fin M → Fin 2) (m : Fin M) :
    treeInternalNode b m = treeInternalNode b' m ↔
      ∀ j : Fin m.1, b ⟨j.1, Nat.lt_trans j.2 m.2⟩ = b' ⟨j.1, Nat.lt_trans j.2 m.2⟩ :=
  Fin.ext_iff.trans (treeNodeAt_eq_iff b b' m.1 (Nat.le_of_lt m.2))

end TreeTraversal

/-! ### Model-induced codeword and quantization-level distributions -/

section ModelInducedDistribution

/-- Model-induced probability $P(\mathbf{b} \mid X)$ of generating codeword `b` under internal
branching probabilities `γ : Fin (2 ^ M - 1) → ℝ` (`\eqref{eq:codeword_prob}`). -/
def treeCodewordProb {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ) (b : Fin M → Fin 2) : ℝ :=
  ∏ m : Fin M,
    (γ (treeInternalNode b m)) ^ (b m).val * (1 - γ (treeInternalNode b m)) ^ (1 - (b m).val)

lemma treeCodewordProb_def {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ) (b : Fin M → Fin 2) :
    treeCodewordProb γ b =
      ∏ m : Fin M,
        (γ (treeInternalNode b m)) ^ (b m).val *
          (1 - γ (treeInternalNode b m)) ^ (1 - (b m).val) :=
  rfl

/-- Model-induced probability $[\mathbf{q}(X)]_l = P(u = u_l \mid X)$ of selecting quantization
level `l : Fin (2 ^ M)` under branching probabilities `γ` (`\eqref{eq:codeword_prob}`). -/
def treeLevelProb {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ) (l : Fin (2 ^ M)) : ℝ :=
  treeCodewordProb γ ((codewordEquivIndex M).symm l)

lemma treeLevelProb_def {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ) (l : Fin (2 ^ M)) :
    treeLevelProb γ l = treeCodewordProb γ ((codewordEquivIndex M).symm l) :=
  rfl

private lemma left_subtree_node_bound {n : ℕ} (v : Fin (2 ^ n - 1)) :
    v.1 + 2 ^ Nat.log 2 (v.1 + 1) < 2 ^ (n + 1) - 1 := by
  have hv : v.1 + 1 < 2 ^ n := by omega
  have hlog_lt : Nat.log 2 (v.1 + 1) < n :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (Nat.succ_ne_zero v.1)).mpr hv
  have hpow_le : 2 ^ Nat.log 2 (v.1 + 1) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hlog_lt)
  have hpow_succ : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  omega

private lemma right_subtree_node_bound {n : ℕ} (v : Fin (2 ^ n - 1)) :
    v.1 + 2 ^ (Nat.log 2 (v.1 + 1) + 1) < 2 ^ (n + 1) - 1 := by
  have hv : v.1 + 1 < 2 ^ n := by omega
  have hlog_lt : Nat.log 2 (v.1 + 1) < n :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (Nat.succ_ne_zero v.1)).mpr hv
  have hpow_le : 2 ^ (Nat.log 2 (v.1 + 1) + 1) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num) hlog_lt
  have hpow_succ : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  omega

private def leftSubtreeProb {n : ℕ} (γ : Fin (2 ^ (n + 1) - 1) → ℝ)
    (v : Fin (2 ^ n - 1)) : ℝ :=
  γ ⟨v.1 + 2 ^ Nat.log 2 (v.1 + 1), left_subtree_node_bound v⟩

private def rightSubtreeProb {n : ℕ} (γ : Fin (2 ^ (n + 1) - 1) → ℝ)
    (v : Fin (2 ^ n - 1)) : ℝ :=
  γ ⟨v.1 + 2 ^ (Nat.log 2 (v.1 + 1) + 1), right_subtree_node_bound v⟩

private lemma log_treeNodeAt_succ {n : ℕ} (b : Fin n → Fin 2) (i : Fin n) :
    Nat.log 2 (treeNodeAt b i.1 (Nat.le_of_lt i.2) + 1) = i.1 := by
  refine (Nat.log_eq_iff (by norm_num)).mpr ⟨?_, ?_⟩
  · rw [treeNodeAt_eq]
    have h1 : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
    omega
  · have hlt := treeNodeAt_lt_two_pow_sub_one b i.1 (Nat.le_of_lt i.2)
    have h1 : 1 ≤ 2 ^ (i.1 + 1) := Nat.one_le_two_pow
    omega

private lemma treeNodeAt_cons_zero {n : ℕ} (b : Fin n → Fin 2) (k : ℕ) (hk : k ≤ n) :
    treeNodeAt (Fin.cons 0 b) (k + 1) (Nat.succ_le_succ hk) =
      treeNodeAt b k hk + 2 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [treeNodeAt_succ, ih (Nat.le_of_succ_le hk), treeNodeAt_succ]
    change 2 * (treeNodeAt b m (Nat.le_of_succ_le hk) + 2 ^ m) + (b ⟨m, hk⟩).val + 1 =
      2 * treeNodeAt b m (Nat.le_of_succ_le hk) + (b ⟨m, hk⟩).val + 1 + 2 ^ (m + 1)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private lemma treeNodeAt_cons_one {n : ℕ} (b : Fin n → Fin 2) (k : ℕ) (hk : k ≤ n) :
    treeNodeAt (Fin.cons 1 b) (k + 1) (Nat.succ_le_succ hk) =
      treeNodeAt b k hk + 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [treeNodeAt_succ, ih (Nat.le_of_succ_le hk), treeNodeAt_succ]
    change 2 * (treeNodeAt b m (Nat.le_of_succ_le hk) + 2 ^ (m + 1)) + (b ⟨m, hk⟩).val + 1 =
      2 * treeNodeAt b m (Nat.le_of_succ_le hk) + (b ⟨m, hk⟩).val + 1 + 2 ^ (m + 1 + 1)
    have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hpow2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
    omega

private lemma treeCodewordProb_cons_zero {n : ℕ} (γ : Fin (2 ^ (n + 1) - 1) → ℝ)
    (b : Fin n → Fin 2) :
    treeCodewordProb γ (Fin.cons 0 b) =
      (1 - γ ⟨0, by simp⟩) * treeCodewordProb (leftSubtreeProb γ) b := by
  rw [treeCodewordProb, Fin.prod_univ_succ, treeCodewordProb]
  have hroot : treeInternalNode (Fin.cons 0 b) 0 = ⟨0, by simp⟩ := rfl
  simp only [hroot, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, tsub_zero, pow_one,
    Fin.cons_succ]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hnode : treeInternalNode (Fin.cons 0 b) i.succ =
      ⟨(treeInternalNode b i).1 + 2 ^ Nat.log 2 ((treeInternalNode b i).1 + 1),
        left_subtree_node_bound (treeInternalNode b i)⟩ := by
    apply Fin.ext
    simp only [treeInternalNode, Fin.val_succ, log_treeNodeAt_succ]
    exact treeNodeAt_cons_zero b i.1 (Nat.le_of_lt i.2)
  simp only [leftSubtreeProb, hnode]

private lemma treeCodewordProb_cons_one {n : ℕ} (γ : Fin (2 ^ (n + 1) - 1) → ℝ)
    (b : Fin n → Fin 2) :
    treeCodewordProb γ (Fin.cons 1 b) =
      γ ⟨0, by simp⟩ * treeCodewordProb (rightSubtreeProb γ) b := by
  rw [treeCodewordProb, Fin.prod_univ_succ, treeCodewordProb]
  have hroot : treeInternalNode (Fin.cons 1 b) 0 = ⟨0, by simp⟩ := rfl
  simp only [hroot, Fin.cons_zero, Fin.val_one, pow_one, tsub_self, pow_zero, mul_one,
    Fin.cons_succ]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hnode : treeInternalNode (Fin.cons 1 b) i.succ =
      ⟨(treeInternalNode b i).1 + 2 ^ (Nat.log 2 ((treeInternalNode b i).1 + 1) + 1),
        right_subtree_node_bound (treeInternalNode b i)⟩ := by
    apply Fin.ext
    simp only [treeInternalNode, Fin.val_succ, log_treeNodeAt_succ]
    exact treeNodeAt_cons_one b i.1 (Nat.le_of_lt i.2)
  simp only [rightSubtreeProb, hnode]

/-- For any branching probabilities $\gamma_v \in [0, 1]$, the model-induced codeword distribution
`treeCodewordProb γ` is a valid probability vector (`IsProbVec`). -/
theorem isProbVec_treeCodewordProb {M : ℕ} {γ : Fin (2 ^ M - 1) → ℝ}
    (hγ : ∀ v, 0 ≤ γ v ∧ γ v ≤ 1) :
    IsProbVec (treeCodewordProb γ) := by
  refine ⟨fun b ↦ Finset.prod_nonneg fun m _ ↦ ?_, ?_⟩
  · exact mul_nonneg (pow_nonneg (hγ _).1 _) (pow_nonneg (sub_nonneg.mpr (hγ _).2) _)
  · induction M with
    | zero =>
      simp [treeCodewordProb]
    | succ n ih =>
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 2).sum_comp, Fintype.sum_prod_type,
        Fin.sum_univ_two]
      simp only [Fin.consEquiv_apply, treeCodewordProb_cons_zero, treeCodewordProb_cons_one,
        ← Finset.mul_sum]
      rw [ih (γ := leftSubtreeProb γ) (fun v ↦ hγ _),
        ih (γ := rightSubtreeProb γ) (fun v ↦ hγ _)]
      ring

/-- For any branching probabilities $\gamma_v \in [0, 1]$, the model-induced quantization-level
distribution `treeLevelProb γ` is a valid probability vector (`IsProbVec`). -/
theorem isProbVec_treeLevelProb {M : ℕ} {γ : Fin (2 ^ M - 1) → ℝ}
    (hγ : ∀ v, 0 ≤ γ v ∧ γ v ≤ 1) :
    IsProbVec (treeLevelProb γ) := by
  have hc := isProbVec_treeCodewordProb hγ
  refine ⟨fun l ↦ hc.1 _, ?_⟩
  simp only [treeLevelProb]
  rw [(codewordEquivIndex M).symm.sum_comp]
  exact hc.2

end ModelInducedDistribution

/-! ### Sequential dithering and Proposition 2 -/

section SequentialDithering

/-- Auxiliary state along the sequential dithering tree traversal at step $m \le M$: returns the
level-order node index $v_m$ together with its bound $v_m < 2^{m+1} - 1$. -/
noncomputable def seqDitherState {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ) (z : Fin M → ℝ) :
    (m : ℕ) → m ≤ M → {v : ℕ // v < 2 ^ (m + 1) - 1}
  | 0, _ => ⟨0, by simp⟩
  | m + 1, hm =>
    let s := seqDitherState γ z m (Nat.le_of_succ_le hm)
    have hv : s.1 < 2 ^ M - 1 :=
      lt_of_lt_of_le s.2 (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hm) 1)
    let bit := binaryDitherQuantize (γ ⟨s.1, hv⟩) (z ⟨m, hm⟩)
    ⟨2 * s.1 + bit.val + 1, by
      have hs : s.1 < 2 ^ (m + 1) - 1 := s.2
      have hb : bit.val < 2 := bit.2
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hpow : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
      omega⟩

/-- Internal node $v_m \in \{0, \dots, 2^M - 2\}$ visited at step $m : \mathrm{Fin}\,M$ by the
sequential dithering traversal (`\eqref{eq:tree_dither}`). -/
noncomputable def seqDitherInternalNode {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ) (z : Fin M → ℝ)
    (m : Fin M) : Fin (2 ^ M - 1) :=
  let s := seqDitherState γ z m.1 (Nat.le_of_lt m.2)
  ⟨s.1, lt_of_lt_of_le s.2 (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) m.2) 1)⟩

/-- Sequential dithering quantizer mapping dithering realizations `z : Fin M → ℝ` to an $M$-bit
binary codeword (`\eqref{eq:tree_dither}`): starting at root $v_0 = 0$, at step $m$ it generates
$b_m = \mathbf{1}_{\{z_m < \gamma_{v_m}\}}$ and moves to $v_{m+1} = 2 v_m + b_m + 1$. -/
noncomputable def seqDitherCodeword {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ) (z : Fin M → ℝ)
    (m : Fin M) : Fin 2 :=
  binaryDitherQuantize (γ (seqDitherInternalNode γ z m)) (z m)

private lemma seqDitherState_val_eq_treeNodeAt {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ)
    (z : Fin M → ℝ) (m : ℕ) (hm : m ≤ M) :
    (seqDitherState γ z m hm).1 = treeNodeAt (seqDitherCodeword γ z) m hm := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [seqDitherState, treeNodeAt_succ, seqDitherCodeword, seqDitherInternalNode]
    have hprev := ih (Nat.le_of_succ_le hm)
    congr 2
    rw [hprev]

private lemma seqDitherInternalNode_eq_treeInternalNode {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ)
    (z : Fin M → ℝ) (m : Fin M) :
    seqDitherInternalNode γ z m = treeInternalNode (seqDitherCodeword γ z) m :=
  Fin.ext (seqDitherState_val_eq_treeNodeAt γ z m.1 (Nat.le_of_lt m.2))

/-- Prefix characterization of sequential dithering (`Appendix D`): the first $m$ generated bits
agree with a target codeword `b` if and only if at each step $j < m$ the dither variable `z j`
crosses the threshold `γ (treeInternalNode b j)` in the direction specified by `b j`. -/
theorem seqDitherCodeword_prefix_eq_iff {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ) (z : Fin M → ℝ)
    (b : Fin M → Fin 2) (m : ℕ) (hm : m ≤ M) :
    (∀ j : Fin m,
        seqDitherCodeword γ z ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ =
          b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) ↔
      (∀ j : Fin m,
        binaryDitherQuantize (γ (treeInternalNode b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩))
          (z ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) = b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) := by
  constructor
  · intro h j
    have hpref : ∀ i : Fin j.1,
        seqDitherCodeword γ z ⟨i.1, Nat.lt_trans i.2 (Nat.lt_of_lt_of_le j.2 hm)⟩ =
          b ⟨i.1, Nat.lt_trans i.2 (Nat.lt_of_lt_of_le j.2 hm)⟩ :=
      fun i ↦ h ⟨i.1, Nat.lt_trans i.2 j.2⟩
    have hnode :
        treeInternalNode (seqDitherCodeword γ z) ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ =
          treeInternalNode b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ :=
      (treeInternalNode_eq_iff _ _ _).mpr hpref
    have hj := h j
    rw [seqDitherCodeword, seqDitherInternalNode_eq_treeInternalNode, hnode] at hj
    exact hj
  · intro h
    suffices hstrong : ∀ k : ℕ, (hk : k < m) →
        seqDitherCodeword γ z ⟨k, Nat.lt_of_lt_of_le hk hm⟩ =
          b ⟨k, Nat.lt_of_lt_of_le hk hm⟩ from
      fun j ↦ hstrong j.1 j.2
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hpref : ∀ i : Fin k,
          seqDitherCodeword γ z ⟨i.1, Nat.lt_trans i.2 (Nat.lt_of_lt_of_le hk hm)⟩ =
            b ⟨i.1, Nat.lt_trans i.2 (Nat.lt_of_lt_of_le hk hm)⟩ :=
        fun i ↦ ih i.1 i.2 (Nat.lt_trans i.2 hk)
      have hnode :
          treeInternalNode (seqDitherCodeword γ z) ⟨k, Nat.lt_of_lt_of_le hk hm⟩ =
            treeInternalNode b ⟨k, Nat.lt_of_lt_of_le hk hm⟩ :=
        (treeInternalNode_eq_iff _ _ _).mpr hpref
      rw [seqDitherCodeword, seqDitherInternalNode_eq_treeInternalNode, hnode]
      exact h ⟨k, hk⟩

/-- Global codeword characterization of sequential dithering (`Appendix D`):
`seqDitherCodeword γ z = b` iff `binaryDitherQuantize (γ (treeInternalNode b m)) (z m) = b m` at
every step `m : Fin M`. -/
theorem seqDitherCodeword_eq_iff {M : ℕ} (γ : Fin (2 ^ M - 1) → ℝ) (z : Fin M → ℝ)
    (b : Fin M → Fin 2) :
    seqDitherCodeword γ z = b ↔
      ∀ m : Fin M, binaryDitherQuantize (γ (treeInternalNode b m)) (z m) = b m := by
  simpa [funext_iff] using seqDitherCodeword_prefix_eq_iff γ z b M le_rfl

private lemma measurableSet_binaryDitherQuantize_eq (g : ℝ) (bit : Fin 2) :
    MeasurableSet {r : ℝ | binaryDitherQuantize g r = bit} := by
  fin_cases bit
  · dsimp only [Fin.zero_eta]
    have hset : {r : ℝ | binaryDitherQuantize g r = 0} = Set.Ici g := by
      ext r
      simp [binaryDitherQuantize_eq_zero_iff]
    rw [hset]
    exact measurableSet_Ici
  · dsimp only [Fin.mk_one]
    have hset : {r : ℝ | binaryDitherQuantize g r = 1} = Set.Iio g := by
      ext r
      simp [binaryDitherQuantize_eq_one_iff]
    rw [hset]
    exact measurableSet_Iio

private lemma real_measure_binaryDitherQuantize_eq_bit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : MeasureTheory.pdf.IsUniform Z (Set.Ioo (0 : ℝ) 1) P volume)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (bit : Fin 2) :
    P.real {ω | binaryDitherQuantize g (Z ω) = bit} =
      g ^ bit.val * (1 - g) ^ (1 - bit.val) := by
  have h01 := real_measure_binaryDitherQuantize_eq_one hZ hg0 hg1
  fin_cases bit
  · simp [h01.2]
  · simp [h01.1]

/-- Prefix probability factorization along the sequential dithering tree (`Appendix D`):
under mutually independent $\mathrm{Uniform}(0, 1)$ dither variables $Z_1, \dots, Z_M$ and
branching probabilities $\gamma_v \in [0, 1]$, the probability that the first $m \le M$ generated
bits match codeword `b` equals $\prod_{j < m} \gamma_{v_j}^{b_j} (1 - \gamma_{v_j})^{1 - b_j}$. -/
theorem real_measure_seqDitherCodeword_prefix_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {Z : Fin M → Ω → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ m, MeasureTheory.pdf.IsUniform (Z m) (Set.Ioo (0 : ℝ) 1) P volume)
    {γ : Fin (2 ^ M - 1) → ℝ} (hγ : ∀ v, 0 ≤ γ v ∧ γ v ≤ 1)
    (b : Fin M → Fin 2) (m : ℕ) (hm : m ≤ M) :
    P.real {ω | ∀ j : Fin m,
        seqDitherCodeword γ (fun i ↦ Z i ω) ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ =
          b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩} =
      ∏ j : Fin m,
        (γ (treeInternalNode b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)) ^
            (b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩).val *
          (1 - γ (treeInternalNode b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)) ^
            (1 - (b ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩).val) := by
  let idx : Fin m → Fin M := fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
  have hidx_inj : Function.Injective idx := by
    intro j₁ j₂ h
    exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)
  let S : Finset (Fin M) := Finset.univ.image idx
  let E : Fin M → Set ℝ := fun k ↦
    {r : ℝ | binaryDitherQuantize (γ (treeInternalNode b k)) r = b k}
  have hset :
      {ω | ∀ j : Fin m, seqDitherCodeword γ (fun i ↦ Z i ω) (idx j) = b (idx j)} =
        ⋂ k ∈ S, Z k ⁻¹' E k := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [seqDitherCodeword_prefix_eq_iff _ _ _ m hm]
    simp only [Set.mem_iInter, Set.mem_preimage, S, Finset.mem_image, Finset.mem_univ,
      true_and, E, Set.mem_ofPred_eq]
    constructor
    · rintro h k ⟨j, rfl⟩
      exact h j
    · intro h j
      exact h (idx j) ⟨j, rfl⟩
  have hmeas : ∀ k ∈ S, MeasurableSet (E k) :=
    fun k _ ↦ measurableSet_binaryDitherQuantize_eq _ _
  rw [hset, Measure.real, hIndep.measure_inter_preimage_eq_mul S hmeas,
    Finset.prod_image (fun j₁ _ j₂ _ h ↦ hidx_inj h), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact real_measure_binaryDitherQuantize_eq_bit (hUnif (idx j))
    (hγ _).1 (hγ _).2 (b (idx j))

/-- Full codeword probability identity (`\eqref{eq:prop_joint}` in `Appendix D`): sequential
dithering with independent $\mathrm{Uniform}(0, 1)$ dither variables generates any codeword `b` with
exact probability `treeCodewordProb γ b`. -/
theorem sequential_dithering_eq_treeCodewordProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {Z : Fin M → Ω → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ m, MeasureTheory.pdf.IsUniform (Z m) (Set.Ioo (0 : ℝ) 1) P volume)
    {γ : Fin (2 ^ M - 1) → ℝ} (hγ : ∀ v, 0 ≤ γ v ∧ γ v ≤ 1)
    (b : Fin M → Fin 2) :
    P.real {ω | seqDitherCodeword γ (fun i ↦ Z i ω) = b} = treeCodewordProb γ b := by
  have hpref := real_measure_seqDitherCodeword_prefix_eq hIndep hUnif hγ b M le_rfl
  simpa [funext_iff, treeCodewordProb] using hpref

/-- **Proposition 2 (`prop:tree_distribution`, `\eqref{eq:prop_level}`)**: Given internal branching
probabilities $\gamma_v \in [0, 1]$ and mutually independent dithering random variables
$Z_1, \dots, Z_M \sim \mathrm{Uniform}(0, 1)$, the quantized level index produced by sequential
dithering realizes the exact model-induced level distribution $[\mathbf{q}(X)]_l =
\text{treeLevelProb}\,\gamma\,l$ for every $l \in \{0, \dots, 2^M - 1\}$. -/
theorem sequential_dithering_eq_treeLevelProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {Z : Fin M → Ω → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ m, MeasureTheory.pdf.IsUniform (Z m) (Set.Ioo (0 : ℝ) 1) P volume)
    {γ : Fin (2 ^ M - 1) → ℝ} (hγ : ∀ v, 0 ≤ γ v ∧ γ v ≤ 1)
    (l : Fin (2 ^ M)) :
    P.real {ω | codewordToIndex (seqDitherCodeword γ (fun i ↦ Z i ω)) = l} =
      treeLevelProb γ l := by
  have hset :
      {ω | codewordToIndex (seqDitherCodeword γ (fun i ↦ Z i ω)) = l} =
        {ω | seqDitherCodeword γ (fun i ↦ Z i ω) = (codewordEquivIndex M).symm l} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← codewordEquivIndex_apply]
    exact (codewordEquivIndex M).eq_symm_apply.symm
  rw [hset, sequential_dithering_eq_treeCodewordProb hIndep hUnif hγ, treeLevelProb]

end SequentialDithering

/-! ### Markov kernel induced by a tree probability controller -/

section TreeControllerKernel

/-- Discrete probability measure on `Fin (2 ^ M)` assigned by tree probability controller `G` at
observation `x : ℝ`. -/
noncomputable def treeControllerMeasure {M : ℕ} (G : ℝ → Fin (2 ^ M - 1) → ℝ) (x : ℝ) :
    Measure (Fin (2 ^ M)) :=
  Measure.sum fun l : Fin (2 ^ M) ↦ ENNReal.ofReal (treeLevelProb (G x) l) • Measure.dirac l

lemma measurable_treeLevelProb {M : ℕ} {G : ℝ → Fin (2 ^ M - 1) → ℝ}
    (hG_meas : Measurable G) (l : Fin (2 ^ M)) :
    Measurable fun x ↦ treeLevelProb (G x) l := by
  simp only [treeLevelProb, treeCodewordProb]
  refine Finset.measurable_prod Finset.univ fun m _ ↦ ?_
  have hv : Measurable fun x ↦ G x (treeInternalNode ((codewordEquivIndex M).symm l) m) :=
    (measurable_pi_apply _).comp hG_meas
  exact (hv.pow_const _).mul ((measurable_const.sub hv).pow_const _)

lemma measurable_treeControllerMeasure {M : ℕ} {G : ℝ → Fin (2 ^ M - 1) → ℝ}
    (hG_meas : Measurable G) :
    Measurable (treeControllerMeasure G) := by
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  have heval :
      (fun x ↦ treeControllerMeasure G x s) =
        fun x ↦ ∑ l : Fin (2 ^ M),
          ENNReal.ofReal (treeLevelProb (G x) l) * s.indicator 1 l := by
    ext x
    simp only [treeControllerMeasure, Measure.sum_apply _ hs, tsum_fintype, smul_apply,
      Measure.dirac_apply' _ hs, smul_eq_mul]
  rw [heval]
  refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
  exact (ENNReal.measurable_ofReal.comp (measurable_treeLevelProb hG_meas l)).mul_const _

/-- Probabilistic quantizer Markov kernel $\kappa_G : \mathbb{R} \leadsto \mathrm{Fin}(2^M)$
induced by a measurable tree probability controller $G : \mathbb{R} \to [0, 1]^{2^M - 1}$
(`\eqref{eq:branching_prob}`, `\eqref{eq:codeword_prob}`). -/
noncomputable def treeControllerKernel {M : ℕ} (G : ℝ → Fin (2 ^ M - 1) → ℝ)
    (hG_meas : Measurable G) : Kernel ℝ (Fin (2 ^ M)) where
  toFun := treeControllerMeasure G
  measurable' := measurable_treeControllerMeasure hG_meas

/-- At any observation `x : ℝ` and quantization level `l : Fin (2 ^ M)`, the singleton mass of
`treeControllerKernel` equals `treeLevelProb (G x) l`. -/
theorem treeControllerKernel_apply_singleton {M : ℕ} (G : ℝ → Fin (2 ^ M - 1) → ℝ)
    (hG_meas : Measurable G) (x : ℝ) (l : Fin (2 ^ M)) :
    treeControllerKernel G hG_meas x {l} = ENNReal.ofReal (treeLevelProb (G x) l) := by
  simp only [treeControllerKernel, Kernel.coe_mk, treeControllerMeasure,
    Measure.sum_apply _ (measurableSet_singleton l), tsum_fintype, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton l), smul_eq_mul]
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hne
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
  · intro hmem
    exact absurd (Finset.mem_univ l) hmem

/-- Whenever `G x v ∈ [0, 1]` for all observations `x` and internal nodes `v`,
`treeControllerKernel` is a Markov kernel (`IsMarkovKernel`). -/
theorem isMarkovKernel_treeControllerKernel {M : ℕ} (G : ℝ → Fin (2 ^ M - 1) → ℝ)
    (hG_meas : Measurable G) (hG_range : ∀ x v, 0 ≤ G x v ∧ G x v ≤ 1) :
    IsMarkovKernel (treeControllerKernel G hG_meas) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp only [treeControllerKernel, Kernel.coe_mk, treeControllerMeasure,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  have hp := isProbVec_treeLevelProb (hG_range x)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hp.1 l), hp.2, ENNReal.ofReal_one]

/-- Class-conditional message probability
$\gamma_l(H_i) = \mathbb{E}_{X \mid H_i}[[\mathbf{q}(X)]_l]$ induced by `treeControllerKernel` under
observation distribution `μ`. -/
theorem condMsgProb_treeControllerKernel {M : ℕ} (G : ℝ → Fin (2 ^ M - 1) → ℝ)
    (hG_meas : Measurable G) (hG_range : ∀ x v, 0 ≤ G x v ∧ G x v ≤ 1)
    (μ : Measure ℝ) (l : Fin (2 ^ M)) :
    condMsgProb (treeControllerKernel G hG_meas) μ l = ∫ x, treeLevelProb (G x) l ∂μ := by
  have hmarkov : IsMarkovKernel (treeControllerKernel G hG_meas) :=
    isMarkovKernel_treeControllerKernel G hG_meas hG_range
  rw [condMsgProb_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [treeControllerKernel_apply_singleton,
    ENNReal.toReal_ofReal ((isProbVec_treeLevelProb (hG_range x)).1 l)]

end TreeControllerKernel

end Papers.arxiv_2610_21759
