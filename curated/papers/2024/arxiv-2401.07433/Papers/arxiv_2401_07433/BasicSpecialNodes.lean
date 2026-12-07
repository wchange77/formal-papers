module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Farsiabi, Hamid Ebrahimzad, Masoud
   Ardakani, Chuandong Li, "Fast Successive-Cancellation Decoding of 2 x 2 Kernel Non-Binary
   Polar Codes: Identification, Decoding and Simplification", arXiv:2401.07433 (v1),
   https://arxiv.org/abs/2401.07433. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07433.KroneckerLemmas

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Basic Special Nodes: LLR Properties, Rate-0, Rate-1, M-REP, M-SPC, and Type-I

This module formalizes Sections III and IV.A–E of Farsiabi et al.:

* Properties of channel symbol-LLRs (`channelSymbolLLR`, `bitToSymbolLLR`) and LLR permutations
  (`permMul`, `permAdd`), together with Rate-0 pruning inside `lnbscDecode`.
* **Section IV.A (Rate-0)**: `IsRate0Node` and all-zero node codewords.
* **Section IV.B (Rate-1)**: `IsRate1Node`, surjectivity of Rate-1 encoding, and exact columnwise
  hard-decision optimality (`hardDecisionCols`).
* **Section IV.C (M-REP)**: `IsMRepNode`, Eq. (20), **Lemma 5** linking
  normalized M-REP codewords to `TauCeti.repetitionCode`, `mRepDecode`, and exact ML optimality.
* **Section IV.D (M-SPC)**: `IsMSPCNode`, **Theorem 1** over both general
  fields and via Lemma 1 + Lemma 3 in characteristic $2$, parity invariants of
  `improvedNBSPCDecode` (Algorithm 1) and `simpleNBSPCDecode`, `mSpcDecode`, and concrete
  verification of **Example 4** over $\mathbb{GF}(4)$.
* **Section IV.E (Type-I)**: `IsTypeINode`, `evenSlice`/`oddSlice`, **Theorem 2** decomposing
  Type-I codewords into two M-REP subcodes, and `typeIDecode` with exact ML optimality.

## Main declarations

* `Papers.arxiv_2401_07433.IsRate0Node`, `Papers.arxiv_2401_07433.IsRate1Node`,
  `Papers.arxiv_2401_07433.IsMRepNode`, `Papers.arxiv_2401_07433.IsMSPCNode`,
  `Papers.arxiv_2401_07433.IsTypeINode`.
* `Papers.arxiv_2401_07433.normNodeCodeword_mem_repetitionCode` (Lemma 5),
  `Papers.arxiv_2401_07433.mRepDecode_optimal`.
* `Papers.arxiv_2401_07433.normNodeCodeword_mem_singleParityCheckCode` (Theorem 1),
  `Papers.arxiv_2401_07433.sum_improvedNBSPCDecode_eq_zero`,
  `Papers.arxiv_2401_07433.example4_improvedNBSPC`.
* `Papers.arxiv_2401_07433.typeI_evenSlice_eq`, `Papers.arxiv_2401_07433.typeI_oddSlice_eq`
  (Theorem 2), `Papers.arxiv_2401_07433.typeIDecode_optimal`.
-/

public section

namespace Papers.arxiv_2401_07433

open scoped Matrix

section ChannelLLRAndPermutations

variable {F : Type*}

/-- Channel symbol-LLRs `channelSymbolLLR p hatTheta theta` are nonnegative whenever `p` is
positive and `p theta ≤ p hatTheta`, and vanish at `theta = hatTheta`. -/
theorem channelSymbolLLR_nonneg {p : F → ℝ} {hatTheta theta : F} (hp : 0 < p theta)
    (hmax : p theta ≤ p hatTheta) :
    0 ≤ channelSymbolLLR p hatTheta theta := by
  rw [channelSymbolLLR_def]
  exact Real.log_nonneg ((one_le_div hp).mpr hmax)

@[simp]
theorem channelSymbolLLR_self {p : F → ℝ} {hatTheta : F} (hp : p hatTheta ≠ 0) :
    channelSymbolLLR p hatTheta hatTheta = 0 := by
  rw [channelSymbolLLR_def, div_self hp, Real.log_one]

/-- When a symbol posterior factorizes over binary bit likelihoods `pBit j : ZMod 2 → ℝ` with
positive values and bit LLRs `η j = Real.log (pBit j 0 / pBit j 1)`, `bitToSymbolLLR p η thetaVec`
equals `Real.log (∏ j, pBit j (hardBitDecision (η j)) / ∏ j, pBit j (thetaVec j))` (Eq. 4). -/
theorem bitToSymbolLLR_eq_log_prod_ratio {p : ℕ} (pBit : Fin p → ZMod 2 → ℝ)
    (hpPos : ∀ j b, 0 < pBit j b) (η : Fin p → ℝ)
    (hη : ∀ j, η j = Real.log (pBit j 0 / pBit j 1)) (thetaVec : Fin p → ZMod 2) :
    bitToSymbolLLR p η thetaVec =
      Real.log ((∏ j : Fin p, pBit j (hardBitDecision (η j))) /
        (∏ j : Fin p, pBit j (thetaVec j))) := by
  have hprod_pos : 0 < ∏ j : Fin p, pBit j (thetaVec j) :=
    Finset.prod_pos fun j _ ↦ hpPos j (thetaVec j)
  have hhd_pos : 0 < ∏ j : Fin p, pBit j (hardBitDecision (η j)) :=
    Finset.prod_pos fun j _ ↦ hpPos j (hardBitDecision (η j))
  rw [bitToSymbolLLR_def, Real.log_div hhd_pos.ne' hprod_pos.ne', Real.log_prod, Real.log_prod]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0ne : pBit j 0 ≠ 0 := (hpPos j 0).ne'
    have h1ne : pBit j 1 ≠ 0 := (hpPos j 1).ne'
    have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rw [hardBitDecision_def]
    by_cases hpos : 0 < η j
    · have hgt : pBit j 1 < pBit j 0 := by
        rw [hη j, Real.log_pos_iff (div_pos (hpPos j 0) (hpPos j 1)).le] at hpos
        exact (one_lt_div (hpPos j 1)).mp hpos
      have habs : |η j| = Real.log (pBit j 0) - Real.log (pBit j 1) := by
        rw [abs_of_pos hpos, hη j, Real.log_div h0ne h1ne]
      rcases h01 (thetaVec j) with h | h <;> simp [h, hpos, habs]
    · have hle : pBit j 0 ≤ pBit j 1 := by
        have hnot := hpos
        rw [hη j, Real.log_pos_iff (div_pos (hpPos j 0) (hpPos j 1)).le, not_lt,
          div_le_one (hpPos j 1)] at hnot
        exact hnot
      have hneg : η j ≤ 0 := not_lt.mp hpos
      have habs : |η j| = Real.log (pBit j 1) - Real.log (pBit j 0) := by
        rw [abs_of_nonpos hneg, hη j, Real.log_div h0ne h1ne, neg_sub]
      rcases h01 (thetaVec j) with h | h <;> simp [h, hpos, habs]
  · intro j _
    exact (hpPos j (thetaVec j)).ne'
  · intro j _
    exact (hpPos j (hardBitDecision (η j))).ne'

/-- Multiplicative permutation `permMul γ l` preserves nonnegativity and attains its minimum at
`γ * θ₀` whenever `l` attains its minimum at `θ₀` and `γ ≠ 0`. -/
theorem permMul_nonneg [GroupWithZero F] (γ : F) {l : F → ℝ} (hl : ∀ θ, 0 ≤ l θ) (θ : F) :
    0 ≤ permMul γ l θ := by
  rw [permMul_apply]
  exact hl (γ⁻¹ * θ)

theorem permMul_min_at [GroupWithZero F] {γ : F} (hγ : γ ≠ 0) {l : F → ℝ} {θ₀ : F}
    (hmin : ∀ θ, l θ₀ ≤ l θ) (θ : F) :
    permMul γ l (γ * θ₀) ≤ permMul γ l θ := by
  rw [permMul_apply, permMul_apply, inv_mul_cancel_left₀ hγ]
  exact hmin (γ⁻¹ * θ)

theorem permAdd_min_at [AddCommGroup F] (β : F) {l : F → ℝ} {θ₀ : F}
    (hmin : ∀ θ, l θ₀ ≤ l θ) (θ : F) :
    permAdd β l (θ₀ + β) ≤ permAdd β l θ := by
  rw [permAdd_apply, permAdd_apply, add_sub_cancel_right]
  exact hmin (θ - β)

/-- Sum of `permMul γ l` evaluated at `γ * x` cancels the scaling factor for `γ ≠ 0`. -/
theorem permMul_eval_mul [GroupWithZero F] {γ : F} (hγ : γ ≠ 0) (l : F → ℝ) (x : F) :
    permMul γ l (γ * x) = l x := by
  rw [permMul_apply, inv_mul_cancel_left₀ hγ]

/-- Every leaf `(ν, 0)` of a node with `i ∉ infoSet` evaluates to `0` under `lnbscDecode`. -/
theorem lnbscDecode_eq_zero_of_all_frozen [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ)) {μ γ δ : F} {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} :
    ∀ (s : ℕ) (hs : s ≤ n) (ν : ℕ) (hν : ν < 2 ^ (n - s)),
      activeNodeSet infoSet ν s = ∅ → ∀ (L : Fin (2 ^ s) → (F → ℝ)),
      lnbscDecode cnRule μ γ δ infoSet s hs ν hν L = 0 := by
  intro s
  induction s with
  | zero =>
    intro hs ν hν hfroz L
    ext i
    have hi : i = 0 := Fin.ext (by have h := i.isLt; simp only [pow_zero] at h; omega)
    subst hi
    rw [lnbscDecode_zero]
    have hnot : ⟨2 ^ 0 * ν + 0, node_leaf_lt hs hν 0⟩ ∉ infoSet := by
      intro hmem
      have hact : (0 : Fin (2 ^ 0)) ∈ activeNodeSet infoSet ν 0 :=
        mem_activeNodeSet_iff.mpr ⟨node_leaf_lt hs hν 0, hmem⟩
      rw [hfroz] at hact
      exact Finset.notMem_empty _ hact
    simp only [hnot, ↓reduceIte, Pi.zero_apply]
  | succ s ih =>
    intro hs ν hν hfroz L
    have hsn : s ≤ n := Nat.le_of_succ_le hs
    have hpow : 2 ^ (n - s) = 2 * 2 ^ (n - (s + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have hνL : 2 * ν < 2 ^ (n - s) := by rw [hpow]; omega
    have hνR : 2 * ν + 1 < 2 ^ (n - s) := by rw [hpow]; omega
    have hactL : activeNodeSet infoSet (2 * ν) s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [mem_activeNodeSet_iff] at hj
      rcases hj with ⟨hlt, hmem⟩
      have hj' : ((halfSumEquiv s).symm (.inl j)) ∈ activeNodeSet infoSet ν (s + 1) := by
        rw [mem_activeNodeSet_iff]
        have heq : 2 ^ (s + 1) * ν + ((halfSumEquiv s).symm (.inl j)).1 =
            2 ^ s * (2 * ν) + j.1 := by
          rw [halfSumEquiv_symm_inl, pow_succ']
          ring
        refine ⟨by omega, ?_⟩
        convert hmem using 2
      rw [hfroz] at hj'
      exact Finset.notMem_empty _ hj'
    have hactR : activeNodeSet infoSet (2 * ν + 1) s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [mem_activeNodeSet_iff] at hj
      rcases hj with ⟨hlt, hmem⟩
      have hj' : ((halfSumEquiv s).symm (.inr j)) ∈ activeNodeSet infoSet ν (s + 1) := by
        rw [mem_activeNodeSet_iff]
        have heq : 2 ^ (s + 1) * ν + ((halfSumEquiv s).symm (.inr j)).1 =
            2 ^ s * (2 * ν + 1) + j.1 := by
          rw [halfSumEquiv_symm_inr, pow_succ']
          ring
        refine ⟨by omega, ?_⟩
        convert hmem using 2
      rw [hfroz] at hj'
      exact Finset.notMem_empty _ hj'
    rw [lnbscDecode_succ]
    have ihL := ih hsn (2 * ν) hνL hactL
      (fun k ↦ cnRule μ γ δ (L ((halfSumEquiv s).symm (.inl k)))
        (L ((halfSumEquiv s).symm (.inr k))))
    have ihR := ih hsn (2 * ν + 1) hνR hactR
      (fun k ↦ vnUpdate μ γ δ (0 : F) (L ((halfSumEquiv s).symm (.inl k)))
        (L ((halfSumEquiv s).symm (.inr k))))
    dsimp only
    rw [ihL]
    simp only [Pi.zero_apply]
    rw [ihR]
    ext i
    rw [Pi.zero_apply]
    obtain ⟨x, rfl⟩ := (halfSumEquiv s).symm.surjective i
    cases x <;> simp

end ChannelLLRAndPermutations

section Rate0AndRate1

variable {F : Type*}

/-- **Section IV.A**: A node `(ν, s)` is a Rate-0 node if `activeNodeSet infoSet ν s = ∅`. -/
def IsRate0Node {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) : Prop :=
  activeNodeSet infoSet ν s = ∅

/-- Characterization of `IsRate0Node`. -/
@[simp]
theorem isRate0Node_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ} :
    IsRate0Node infoSet ν s ↔ activeNodeSet infoSet ν s = ∅ := by
  unfold IsRate0Node
  exact Iff.rfl

/-- **Section IV.A**: For any valid polar input `u` at a Rate-0 node `(ν, s)`, the node input
slice `nodeInputSlice u ν s hsn hν` is zero. -/
theorem nodeInputSlice_eq_zero_of_isRate0Node [Zero F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (h0 : IsRate0Node infoSet ν s) :
    nodeInputSlice u ν s hsn hν = 0 := by
  ext i
  rw [nodeInputSlice_apply, Pi.zero_apply]
  apply (isPolarInput_iff.mp hu)
  intro hmem
  have hact : i ∈ activeNodeSet infoSet ν s :=
    mem_activeNodeSet_iff.mpr ⟨node_leaf_lt hsn hν i, hmem⟩
  rw [isRate0Node_iff.mp h0] at hact
  exact Finset.notMem_empty _ hact

/-- **Section IV.A**: For any valid polar input `u` at a Rate-0 node `(ν, s)`, the output
codeword `nodeCodeword μ γ δ u ν s hsn hν` is identically zero. -/
theorem nodeCodeword_eq_zero_of_isRate0Node [CommSemiring F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    (μ γ δ : F) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (h0 : IsRate0Node infoSet ν s) :
    nodeCodeword μ γ δ u ν s hsn hν = 0 := by
  rw [nodeCodeword_def, nodeInputSlice_eq_zero_of_isRate0Node hu hsn hν h0, Matrix.zero_vecMul]

/-- **Section IV.A (skip CN optimization)**: If the left child `(2*ν, s)` of `(ν, s + 1)` is a
Rate-0 node, then `lnbscDecode` skips the CN computation on `(2*ν, s)` and feeds `χL = 0` directly
into `vnUpdate`. -/
theorem lnbscDecode_left_rate0_eq_vnUpdate [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ)) (μ γ δ : F) {n : ℕ}
    (infoSet : Finset (Fin (2 ^ n))) (s : ℕ) (hs : s + 1 ≤ n) (ν : ℕ)
    (hν : ν < 2 ^ (n - (s + 1))) (hL0 : IsRate0Node infoSet (2 * ν) s)
    (L : Fin (2 ^ (s + 1)) → (F → ℝ)) :
    let hsn : s ≤ n := Nat.le_of_succ_le hs
    let hpow : 2 ^ (n - s) = 2 * 2 ^ (n - (s + 1)) := by rw [← pow_succ']; congr 1; omega
    let hνR : 2 * ν + 1 < 2 ^ (n - s) := by rw [hpow]; omega
    let lR (k : Fin (2 ^ s)) : F → ℝ :=
      vnUpdate μ γ δ (0 : F)
        (L ((halfSumEquiv s).symm (.inl k)))
        (L ((halfSumEquiv s).symm (.inr k)))
    lnbscDecode cnRule μ γ δ infoSet (s + 1) hs ν hν L =
      upwardCombine μ γ δ (0 : Fin (2 ^ s) → F)
        (lnbscDecode cnRule μ γ δ infoSet s hsn (2 * ν + 1) hνR lR) := by
  rw [lnbscDecode_succ]
  dsimp only
  have hpow : 2 ^ (n - s) = 2 * 2 ^ (n - (s + 1)) := by rw [← pow_succ']; congr 1; omega
  have hνL : 2 * ν < 2 ^ (n - s) := by rw [hpow]; omega
  have hχL := lnbscDecode_eq_zero_of_all_frozen cnRule (μ := μ) (γ := γ) (δ := δ)
    (infoSet := infoSet) s (Nat.le_of_succ_le hs) (2 * ν) hνL hL0
    (fun k ↦ cnRule μ γ δ (L ((halfSumEquiv s).symm (.inl k)))
      (L ((halfSumEquiv s).symm (.inr k))))
  rw [hχL]
  simp

/-- **Section IV.B**: A node `(ν, s)` is a Rate-1 node if `frozenNodeSet infoSet ν s = ∅`. -/
def IsRate1Node {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) : Prop :=
  frozenNodeSet infoSet ν s = ∅

/-- Characterization of `IsRate1Node`. -/
@[simp]
theorem isRate1Node_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ} :
    IsRate1Node infoSet ν s ↔ frozenNodeSet infoSet ν s = ∅ := by
  unfold IsRate1Node
  exact Iff.rfl

/-- At a Rate-1 node `(ν, s)`, every leaf index `2^s * ν + i` belongs to `infoSet`. -/
theorem leaf_mem_infoSet_of_isRate1Node {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (h1 : IsRate1Node infoSet ν s)
    (i : Fin (2 ^ s)) :
    ⟨2 ^ s * ν + i.1, node_leaf_lt hsn hν i⟩ ∈ infoSet := by
  by_contra hnot
  have hfroz : i ∈ frozenNodeSet infoSet ν s :=
    mem_frozenNodeSet_iff.mpr ⟨node_leaf_lt hsn hν i, hnot⟩
  rw [isRate1Node_iff.mp h1] at hfroz
  exact Finset.notMem_empty _ hfroz

/-- **Section IV.B**: Over any field with `μ ≠ 0` and `δ ≠ 0`, every vector `c : Fin (2 ^ s) → F`
occurs as `nodeCodeword μ γ δ u ν s hsn hν` for a valid polar input `u` supported in the Rate-1
node `(ν, s)`. -/
theorem rate1_nodeCodeword_surjective [Field F] {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (h1 : IsRate1Node infoSet ν s) (c : Fin (2 ^ s) → F) :
    ∃ u : Fin (2 ^ n) → F, IsPolarInput infoSet u ∧ nodeCodeword μ γ δ u ν s hsn hν = c := by
  classical
  let uSlice : Fin (2 ^ s) → F := Matrix.vecMul c (polarGenInv μ γ δ s)
  let u : Fin (2 ^ n) → F := fun m ↦
    if h : ∃ i : Fin (2 ^ s), 2 ^ s * ν + i.1 = m.1 then
      uSlice h.choose
    else 0
  have hu : IsPolarInput infoSet u := by
    rw [isPolarInput_iff]
    intro m hm
    by_cases h : ∃ i : Fin (2 ^ s), 2 ^ s * ν + i.1 = m.1
    · exfalso
      apply hm
      have hmem := leaf_mem_infoSet_of_isRate1Node hsn hν h1 h.choose
      have hEq : (⟨2 ^ s * ν + h.choose.1, node_leaf_lt hsn hν h.choose⟩ : Fin (2 ^ n)) = m :=
        Fin.ext h.choose_spec
      rwa [← hEq]
    · simp [u, h]
  have hslice : nodeInputSlice u ν s hsn hν = uSlice := by
    ext i
    rw [nodeInputSlice_apply]
    dsimp only [u]
    split_ifs with h'
    · congr 1
      exact Fin.ext (by have := h'.choose_spec; omega)
    · exact (h' ⟨i, rfl⟩).elim
  refine ⟨u, hu, ?_⟩
  rw [nodeCodeword_def, hslice]
  change Matrix.vecMul (Matrix.vecMul c (polarGenInv μ γ δ s)) (polarGen μ γ δ s) = c
  rw [Matrix.vecMul_vecMul, polarGenInv_mul_polarGen hμ hδ, Matrix.vecMul_one]

/-- **Section IV.B**: Columnwise hard-decision `hardDecisionCols L` minimizes total LLR cost
over all possible vectors `c : Fin (2 ^ s) → F`. -/
theorem rate1_hardDecisionCols_optimal [Fintype F] [Nonempty F] {s : ℕ}
    (L : Fin (2 ^ s) → (F → ℝ)) (c : Fin (2 ^ s) → F) :
    ∑ i : Fin (2 ^ s), L i (hardDecisionCols L i) ≤ ∑ i : Fin (2 ^ s), L i (c i) := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hardDecisionCols_apply]
  exact hardDecision_le (L i) (c i)

end Rate0AndRate1

section MRepNode

variable {F : Type*}

/-- **Section IV.C**: A node `(ν, s)` is an M-REP node if its active set is the singleton
`{2^s - 1}`. -/
def IsMRepNode {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) : Prop :=
  activeNodeSet infoSet ν s = {⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩}

theorem isMRepNode_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ} :
    IsMRepNode infoSet ν s ↔
      activeNodeSet infoSet ν s = {⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩} := by
  unfold IsMRepNode
  exact Iff.rfl

private lemma nodeInputSlice_eq_single_last [Zero F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (hm : IsMRepNode infoSet ν s)
    {i : Fin (2 ^ s)} (hi : i.1 ≠ 2 ^ s - 1) :
    nodeInputSlice u ν s hsn hν i = 0 := by
  rw [nodeInputSlice_apply]
  apply (isPolarInput_iff.mp hu)
  intro hmem
  have hact : i ∈ activeNodeSet infoSet ν s :=
    mem_activeNodeSet_iff.mpr ⟨node_leaf_lt hsn hν i, hmem⟩
  rw [isMRepNode_iff.mp hm, Finset.mem_singleton] at hact
  exact hi (congrArg Fin.val hact)

/-- **Equation (20)**: At an M-REP node `(ν, s)`, the output codeword is
`u_{N_s(ν + 1) - 1} • polarLastRow μ γ δ s`. -/
theorem nodeCodeword_eq_smul_polarLastRow [CommSemiring F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    (μ γ δ : F) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (hm : IsMRepNode infoSet ν s) :
    nodeCodeword μ γ δ u ν s hsn hν =
      nodeInputSlice u ν s hsn hν ⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩ •
        polarLastRow μ γ δ s := by
  ext j
  rw [nodeCodeword_def, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, polarLastRow_def]
  let iLast : Fin (2 ^ s) := ⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩
  rw [Finset.sum_eq_single iLast]
  · intro i _ hi
    have hval : i.1 ≠ 2 ^ s - 1 := fun h ↦ hi (Fin.ext h)
    rw [nodeInputSlice_eq_single_last hu hsn hν hm hval, zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_univ iLast)).elim

/-- **Lemma 5**: Over a characteristic-`2` field (`q = 2^p`) with
`μ, δ ≠ 0`, the normalized codeword `normNodeCodeword` of an M-REP node equals the constant
vector `(γ / μ)^s * u_{last}`, and hence lies in `TauCeti.repetitionCode F (Fin (2 ^ s))`. -/
theorem normNodeCodeword_eq_const_of_isMRepNode [Field F] [CharP F 2] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (hm : IsMRepNode infoSet ν s) :
    normNodeCodeword μ γ δ u ν s hsn hν =
      Function.const (Fin (2 ^ s))
        ((γ / μ) ^ s *
          nodeInputSlice u ν s hsn hν ⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩) := by
  rw [normNodeCodeword_eq_diagonal_mulVec, nodeCodeword_eq_smul_polarLastRow hu μ γ δ hsn hν hm,
    Matrix.mulVec_smul]
  rw [diagonal_polarInvFirstCol_mulVec_polarLastRow hμ hδ s]
  ext j
  simp [Function.const, mul_comm]

theorem normNodeCodeword_mem_repetitionCode [Field F] [CharP F 2] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (hm : IsMRepNode infoSet ν s) :
    normNodeCodeword μ γ δ u ν s hsn hν ∈ TauCeti.repetitionCode F (Fin (2 ^ s)) := by
  rw [normNodeCodeword_eq_const_of_isMRepNode hu hμ hδ hsn hν hm, TauCeti.mem_repetitionCode]
  exact ⟨_, rfl⟩

/-- Fast M-REP decoder (Eqs. 21–23): permute LLR columns by `polarInvFirstCol`, sum over the node
length, take hard decision `χ'`, and scale by `γ⁻¹ ^ s * μ ^ s • polarLastRow μ γ δ s`. -/
noncomputable def mRepDecode [Field F] [Fintype F] [Nonempty F] (μ γ δ : F) (s : ℕ)
    (L : Fin (2 ^ s) → (F → ℝ)) : Fin (2 ^ s) → F :=
  let sumLLR : F → ℝ := fun θ ↦ ∑ i : Fin (2 ^ s), permMul (polarInvFirstCol μ γ δ s i) (L i) θ
  let chi' : F := hardDecision sumLLR
  (chi' * γ⁻¹ ^ s * μ ^ s) • polarLastRow μ γ δ s

theorem mRepDecode_def [Field F] [Fintype F] [Nonempty F] (μ γ δ : F) (s : ℕ)
    (L : Fin (2 ^ s) → (F → ℝ)) :
    mRepDecode μ γ δ s L =
      ((hardDecision fun θ ↦ ∑ i : Fin (2 ^ s), permMul (polarInvFirstCol μ γ δ s i) (L i) θ) *
        γ⁻¹ ^ s * μ ^ s) • polarLastRow μ γ δ s := by
  unfold mRepDecode
  rfl

/-- `polarInvFirstCol μ γ δ s i ≠ 0` whenever `μ, γ, δ ≠ 0`. -/
theorem polarInvFirstCol_ne_zero [Field F] {μ γ δ : F} (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    ∀ s (i : Fin (2 ^ s)), polarInvFirstCol μ γ δ s i ≠ 0 := by
  intro s
  induction s with
  | zero =>
    intro i
    have hi : i = 0 := Fin.ext (by have h := i.isLt; simp only [pow_zero] at h; omega)
    subst hi
    simp [polarInvFirstCol_def, polarGenInv_def]
  | succ s ih =>
    intro i
    rw [polarInvFirstCol_succ]
    refine mul_ne_zero ?_ (ih _)
    split_ifs
    · exact inv_ne_zero hμ
    · exact neg_ne_zero.mpr (div_ne_zero hγ (mul_ne_zero hμ hδ))

/-- **ML optimality of `mRepDecode` (Section IV.C)**: Over characteristic-`2` fields with
`μ, γ, δ ≠ 0`, `mRepDecode μ γ δ s L` achieves the minimum total LLR among all vectors of the
form `a • polarLastRow μ γ δ s` (i.e., all M-REP codewords). -/
theorem mRepDecode_optimal [Field F] [Fintype F] [CharP F 2] {μ γ δ : F}
    (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (s : ℕ) (L : Fin (2 ^ s) → (F → ℝ)) (a : F) :
    ∑ i : Fin (2 ^ s), L i (mRepDecode μ γ δ s L i) ≤
      ∑ i : Fin (2 ^ s), L i ((a • polarLastRow μ γ δ s) i) := by
  let gInv := polarInvFirstCol μ γ δ s
  have hdiag := congrFun (diagonal_polarInvFirstCol_mulVec_polarLastRow (γ := γ) hμ hδ s)
  have hinv_eq : ∀ i : Fin (2 ^ s), (gInv i)⁻¹ = (γ⁻¹ ^ s * μ ^ s) * polarLastRow μ γ δ s i := by
    intro i
    have hi := hdiag i
    rw [Matrix.mulVec_diagonal] at hi
    have hg : gInv i ≠ 0 := polarInvFirstCol_ne_zero hμ hγ hδ s i
    have hprod : gInv i * ((γ⁻¹ ^ s * μ ^ s) * polarLastRow μ γ δ s i) = 1 := by
      calc gInv i * ((γ⁻¹ ^ s * μ ^ s) * polarLastRow μ γ δ s i)
          = (γ⁻¹ ^ s * μ ^ s) * (gInv i * polarLastRow μ γ δ s i) := by ring
        _ = (γ⁻¹ ^ s * μ ^ s) * (γ / μ) ^ s := by rw [hi]
        _ = 1 := by
            rw [div_pow, inv_pow]
            field_simp [hμ, hγ]
    exact mul_left_cancel₀ hg (by rw [mul_inv_cancel₀ hg, hprod])
  let sumLLR : F → ℝ := fun θ ↦ ∑ i : Fin (2 ^ s), permMul (gInv i) (L i) θ
  let chi' : F := hardDecision sumLLR
  let a' : F := a * (γ / μ) ^ s
  have hlhs : ∀ i : Fin (2 ^ s),
      L i (mRepDecode μ γ δ s L i) = permMul (gInv i) (L i) chi' := by
    intro i
    rw [mRepDecode_def, Pi.smul_apply, smul_eq_mul, permMul_apply]
    congr 1
    change chi' * γ⁻¹ ^ s * μ ^ s * polarLastRow μ γ δ s i = (gInv i)⁻¹ * chi'
    rw [hinv_eq i]
    ring
  have hrhs : ∀ i : Fin (2 ^ s),
      L i ((a • polarLastRow μ γ δ s) i) = permMul (gInv i) (L i) a' := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, permMul_apply]
    congr 1
    have hscale : (gInv i)⁻¹ * a' = a * polarLastRow μ γ δ s i := by
      rw [hinv_eq i]
      dsimp [a']
      rw [div_pow, inv_pow]
      field_simp [hμ, hγ]
    exact hscale.symm
  simp_rw [hlhs, hrhs]
  exact hardDecision_le sumLLR a'

end MRepNode

section MSPCNode

variable {F : Type*}

/-- **Section IV.D**: A node `(ν, s)` (`s ≥ 1`) is an M-SPC node if
`frozenNodeSet infoSet ν s = {0}`. -/
def IsMSPCNode {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) : Prop :=
  1 ≤ s ∧ frozenNodeSet infoSet ν s = {0}

theorem isMSPCNode_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ} :
    IsMSPCNode infoSet ν s ↔ 1 ≤ s ∧ frozenNodeSet infoSet ν s = {0} := by
  unfold IsMSPCNode
  exact Iff.rfl

private lemma nodeInputSlice_zero_of_isMSPCNode [Zero F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (hspc : IsMSPCNode infoSet ν s) :
    nodeInputSlice u ν s hsn hν 0 = 0 := by
  rw [nodeInputSlice_apply]
  apply (isPolarInput_iff.mp hu)
  intro hmem
  have hnot : (0 : Fin (2 ^ s)) ∉ frozenNodeSet infoSet ν s := by
    rw [mem_frozenNodeSet_iff]
    push Not
    intro _
    exact hmem
  rw [hspc.2] at hnot
  exact hnot (Finset.mem_singleton_self 0)

/-- Sum of entries in any nonzero row `1 ≤ i < 2^k` of `normPolarGen μ γ δ k` vanishes over any
field `F` (`μ, δ ≠ 0`) when `q = 2^p` (`CharP F 2`). -/
theorem sum_row_normPolarGen_eq_zero [Field F] [CharP F 2] {μ γ δ : F}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) {i : Fin (2 ^ k)} (hi : 1 ≤ i.1) :
    ∑ j : Fin (2 ^ k), normPolarGen μ γ δ k i j = 0 := by
  classical
  have hev : Even (Finset.univ.filter fun j : Fin (2 ^ k) ↦ j.1 &&& i.1 = j.1).card := by
    have hcongr :
        (Finset.univ.filter fun j : Fin (2 ^ k) ↦ polarGen μ (1 : F) δ k i j ≠ 0) =
          Finset.univ.filter fun j : Fin (2 ^ k) ↦ j.1 &&& i.1 = j.1 := by
      ext j
      simp [polarGen_entry_eq hμ one_ne_zero hδ k i j]
    rw [← hcongr]
    exact even_card_filter_polarGen_ne_zero hμ one_ne_zero hδ k hi
  have hfilter :
      ∑ j : Fin (2 ^ k), normPolarGen μ γ δ k i j =
        ∑ j ∈ (Finset.univ.filter fun j : Fin (2 ^ k) ↦ j.1 &&& i.1 = j.1),
          facilitatorGen μ γ k i 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [normPolarGen_entry hμ hδ]
    simp [CharTwo.neg_eq]
  rcases hev with ⟨m, hm⟩
  rw [hfilter, Finset.sum_const, hm, ← two_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
    CharTwo.two_eq_zero, zero_mul, zero_mul]

/-- **General-field Theorem 1**: For ANY field `F` (`μ, δ ≠ 0`, without requiring `CharP F 2`),
the row sum `∑ j, normPolarGen μ γ δ k i j` equals `0` for `1 ≤ i.1` because
`polarInvFirstCol` cancels the signs alternating over subsets of `i`. -/
theorem sum_row_normPolarGen_eq_zero_general [Field F] {μ γ δ : F}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (k : ℕ) :
    ∀ {i : Fin (2 ^ k)}, 1 ≤ i.1 → ∑ j : Fin (2 ^ k), normPolarGen μ γ δ k i j = 0 := by
  induction k with
  | zero =>
    intro i hi
    omega
  | succ k ih =>
    intro i hi
    rw [← Equiv.sum_comp (halfSumEquiv k).symm, Fintype.sum_sum_type]
    have hsplit : ∀ b : Fin (2 ^ k),
        normPolarGen μ γ δ (k + 1) i ((halfSumEquiv k).symm (.inl b)) +
          normPolarGen μ γ δ (k + 1) i ((halfSumEquiv k).symm (.inr b)) =
        (if (bitSplitEquiv k i).1 = 0 then
          arikanKernel μ γ δ 0 0 * μ⁻¹ * normPolarGen μ γ δ k (bitSplitEquiv k i).2 b
        else
          (arikanKernel μ γ δ 1 0 * μ⁻¹ +
            arikanKernel μ γ δ 1 1 * (-(γ / (μ * δ)))) *
            normPolarGen μ γ δ k (bitSplitEquiv k i).2 b) := by
      intro b
      rw [normPolarGen_apply, normPolarGen_apply, polarGen_def, kronPowFin_succ_apply,
        kronPowFin_succ_apply, ← polarGen_def, polarInvFirstCol_succ, polarInvFirstCol_succ]
      have hbl1 : (bitSplitEquiv k ((halfSumEquiv k).symm (.inl b))).1 = 0 := by
        ext
        simp only [bitSplitEquiv_fst_val, halfSumEquiv_symm_inl]
        exact Nat.div_eq_of_lt b.isLt
      have hbl2 : (bitSplitEquiv k ((halfSumEquiv k).symm (.inl b))).2 = b := by
        ext
        simp only [bitSplitEquiv_snd_val, halfSumEquiv_symm_inl]
        exact Nat.mod_eq_of_lt b.isLt
      have hbr1 : (bitSplitEquiv k ((halfSumEquiv k).symm (.inr b))).1 = 1 := by
        ext
        simp only [bitSplitEquiv_fst_val, halfSumEquiv_symm_inr, Fin.val_one]
        have hm : 2 ^ k + b.1 = 2 ^ k * 1 + b.1 := by ring
        rw [hm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt b.isLt, add_zero]
      have hbr2 : (bitSplitEquiv k ((halfSumEquiv k).symm (.inr b))).2 = b := by
        ext
        simp only [bitSplitEquiv_snd_val, halfSumEquiv_symm_inr]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt b.isLt]
      rw [hbl1, hbl2, hbr1, hbr2]
      rcases h01 : (bitSplitEquiv k i).1 with ⟨v, hv⟩
      interval_cases v <;> simp [normPolarGen_apply] <;> ring
    rw [← Finset.sum_add_distrib]
    simp_rw [hsplit]
    rcases h01 : (bitSplitEquiv k i).1 with ⟨v, hv⟩
    interval_cases v
    · simp only [Fin.isValue, arikanKernel_apply, Matrix.cons_val_zero]
      have hi2 : 1 ≤ (bitSplitEquiv k i).2.1 := by
        have hfst : i.1 / 2 ^ k = 0 := by
          have hcon := congrArg Fin.val h01
          simpa [bitSplitEquiv_fst_val] using hcon
        have hlt : i.1 < 2 ^ k := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp hfst
        have hmod : (bitSplitEquiv k i).2.1 = i.1 := by
          rw [bitSplitEquiv_snd_val, Nat.mod_eq_of_lt hlt]
        omega
      simp only [Fin.mk_zero, ↓reduceIte]
      have hfactor :
          ∑ b : Fin (2 ^ k), μ * μ⁻¹ * normPolarGen μ γ δ k (bitSplitEquiv k i).2 b =
            (μ * μ⁻¹) * ∑ b : Fin (2 ^ k), normPolarGen μ γ δ k (bitSplitEquiv k i).2 b := by
        rw [Finset.mul_sum]
      rw [hfactor, ih hi2, mul_zero]
    · have hzero : arikanKernel μ γ δ 1 0 * μ⁻¹ +
          arikanKernel μ γ δ 1 1 * (-(γ / (μ * δ))) = 0 := by
        simp only [arikanKernel_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val_fin_one]
        field_simp [hμ, hδ]
        ring
      have hif : ((⟨1, hv⟩ : Fin 2) = 0) = False := by simp
      simp only [hif, ite_false, hzero, zero_mul, Finset.sum_const_zero]

/-- **Theorem 1**: Over ANY field `F` (`μ, δ ≠ 0`), the normalized codeword
`normNodeCodeword` of an M-SPC node `(ν, s)` has coordinate sum zero, and therefore belongs to
`TauCeti.singleParityCheckCode F (Fin (2 ^ s))`. -/
theorem normNodeCodeword_mem_singleParityCheckCode [Field F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {μ γ δ : F} (hμ : μ ≠ 0) (hδ : δ ≠ 0) {ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s))
    (hspc : IsMSPCNode infoSet ν s) :
    normNodeCodeword μ γ δ u ν s hsn hν ∈ TauCeti.singleParityCheckCode F (Fin (2 ^ s)) := by
  rw [TauCeti.mem_singleParityCheckCode, normNodeCodeword_def]
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  by_cases hi0 : i = 0
  · subst hi0
    rw [nodeInputSlice_zero_of_isMSPCNode hu hsn hν hspc, zero_mul]
  · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
    rw [sum_row_normPolarGen_eq_zero_general hμ hδ s hi1, mul_zero]

/-- **Algorithm 1 parity invariant**: over any characteristic-`2` field
(`q = 2^p`, `[Nontrivial F]`), the output of `improvedNBSPCDecode hm L` always satisfies the
single-parity-check equation (`∈ TauCeti.singleParityCheckCode F (Fin m)`). -/
theorem improvedNBSPCDecode_mem_singleParityCheckCode [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (hm : 2 ≤ m) (L : Fin m → (F → ℝ)) :
    improvedNBSPCDecode hm L ∈ TauCeti.singleParityCheckCode F (Fin m) := by
  rw [TauCeti.mem_singleParityCheckCode, improvedNBSPCDecode_def]
  dsimp only
  split_ifs with h0 hlt
  · exact h0
  · let χ : Fin m → F := hardDecisionCols L
    let κ : Fin m := @hardDecision (Fin m) _ ⟨⟨0, by omega⟩⟩
      (fun i ↦ L i (∑ j ∈ Finset.univ.erase i, χ j))
    change ∑ x : Fin m, Function.update χ κ (∑ j ∈ Finset.univ.erase κ, χ j) x = 0
    rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
    exact CharTwo.add_self_eq_zero (∑ j ∈ Finset.univ.erase κ, χ j)
  · let χ : Fin m → F := hardDecisionCols L
    let ψ' : Fin m → F := fun i ↦
      let S := Finset.univ.erase (χ i)
      have hS : S.Nonempty := by
        obtain ⟨b, hb⟩ := exists_ne (χ i)
        exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩
      hardDecisionOn S hS (L i)
    let w' : Fin m → ℝ := fun i ↦ L i (ψ' i)
    have hmPos : 0 < m := by omega
    have hneEmpty : Nonempty (Fin m) := ⟨⟨0, hmPos⟩⟩
    let κ' : Fin m := @hardDecision (Fin m) _ hneEmpty w'
    let S_idx : Finset (Fin m) := Finset.univ.erase κ'
    have hS_idx : S_idx.Nonempty := by
      have hcard : 1 < (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨j, hj⟩ := Finset.exists_mem_ne hcard κ'
      exact ⟨j, Finset.mem_erase.mpr ⟨hj.2, hj.1⟩⟩
    let ψBar : Fin m → F := fun i ↦ ∑ j ∈ (Finset.univ.erase i).erase κ', χ j + ψ' κ'
    let wBar : Fin m → ℝ := fun i ↦ L i (ψBar i)
    let κBar : Fin m := Classical.choose (S_idx.exists_min_image wBar hS_idx)
    have hmemBar : κBar ∈ S_idx :=
      (Classical.choose_spec (S_idx.exists_min_image wBar hS_idx)).1
    have hne : κBar ≠ κ' := (Finset.mem_erase.mp hmemBar).1
    change ∑ x : Fin m, Function.update (Function.update χ κ' (ψ' κ')) κBar (ψBar κBar) x = 0
    rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
    have hsum1 :
        ∑ x ∈ Finset.univ.erase κBar, Function.update χ κ' (ψ' κ') x =
          ∑ x ∈ (Finset.univ.erase κBar).erase κ', χ x + ψ' κ' := by
      have hmem' : κ' ∈ Finset.univ.erase κBar :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.sum_erase_add _ _ hmem', Function.update_self, add_comm]
      rw [add_comm (ψ' κ')]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
    rw [hsum1]
    exact CharTwo.add_self_eq_zero (ψBar κBar)

/-- Simplified (single-error) Algorithm 1 parity invariant for any `1 ≤ m`. -/
theorem simpleNBSPCDecode_mem_singleParityCheckCode [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (hm : 1 ≤ m) (L : Fin m → (F → ℝ)) :
    simpleNBSPCDecode hm L ∈ TauCeti.singleParityCheckCode F (Fin m) := by
  rw [TauCeti.mem_singleParityCheckCode, simpleNBSPCDecode_def]
  dsimp only
  split_ifs with h0
  · exact h0
  · let χ : Fin m → F := hardDecisionCols L
    let κ : Fin m := @hardDecision (Fin m) _ ⟨⟨0, hm⟩⟩
      (fun i ↦ L i (∑ j ∈ Finset.univ.erase i, χ j))
    change ∑ x : Fin m, Function.update χ κ (∑ j ∈ Finset.univ.erase κ, χ j) x = 0
    rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
    exact CharTwo.add_self_eq_zero (∑ j ∈ Finset.univ.erase κ, χ j)

/-- Fast M-SPC node decoder (Section IV.D, Eq. 24): permute LLR columns by `polarInvFirstCol`,
run `improvedNBSPCDecode`, and scale back by `γ⁻¹^s * μ^s • polarLastRow μ γ δ s`. -/
noncomputable def mSpcDecode [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (s : ℕ) (hs : 1 ≤ s) (L : Fin (2 ^ s) → (F → ℝ)) : Fin (2 ^ s) → F :=
  have hm : 2 ≤ 2 ^ s := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
    omega
  let Ltilde : Fin (2 ^ s) → (F → ℝ) := fun i ↦ permMul (polarInvFirstCol μ γ δ s i) (L i)
  let chiTilde : Fin (2 ^ s) → F := improvedNBSPCDecode hm Ltilde
  fun i ↦ γ⁻¹ ^ s * μ ^ s * polarLastRow μ γ δ s i * chiTilde i

theorem mSpcDecode_def [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (s : ℕ) (hs : 1 ≤ s) (L : Fin (2 ^ s) → (F → ℝ)) (i : Fin (2 ^ s)) :
    mSpcDecode μ γ δ s hs L i =
      γ⁻¹ ^ s * μ ^ s * polarLastRow μ γ δ s i *
        improvedNBSPCDecode (show 2 ≤ 2 ^ s by
          have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs; omega)
          (fun k ↦ permMul (polarInvFirstCol μ γ δ s k) (L k)) i := by
  unfold mSpcDecode
  rfl

/-- Normalized output of `mSpcDecode` always lies in `TauCeti.singleParityCheckCode` when
`μ, γ, δ ≠ 0` and `CharP F 2`. -/
theorem norm_mSpcDecode_mem_singleParityCheckCode [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {μ γ δ : F} (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (s : ℕ) (hs : 1 ≤ s)
    (L : Fin (2 ^ s) → (F → ℝ)) :
    (Matrix.diagonal (polarInvFirstCol μ γ δ s) *ᵥ mSpcDecode μ γ δ s hs L) ∈
      TauCeti.singleParityCheckCode F (Fin (2 ^ s)) := by
  have hm : 2 ≤ 2 ^ s := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
    omega
  have hdiag :
      Matrix.diagonal (polarInvFirstCol μ γ δ s) *ᵥ mSpcDecode μ γ δ s hs L =
        improvedNBSPCDecode hm (fun k ↦ permMul (polarInvFirstCol μ γ δ s k) (L k)) := by
    ext i
    rw [Matrix.mulVec_diagonal, mSpcDecode_def]
    have h2 := congrFun (diagonal_polarInvFirstCol_mulVec_polarLastRow (γ := γ) hμ hδ s) i
    rw [Matrix.mulVec_diagonal] at h2
    have hmul :
        polarInvFirstCol μ γ δ s i * (γ⁻¹ ^ s * μ ^ s * polarLastRow μ γ δ s i) = 1 := by
      calc polarInvFirstCol μ γ δ s i * (γ⁻¹ ^ s * μ ^ s * polarLastRow μ γ δ s i)
          = (γ⁻¹ ^ s * μ ^ s) * (polarInvFirstCol μ γ δ s i * polarLastRow μ γ δ s i) := by ring
        _ = (γ⁻¹ ^ s * μ ^ s) * (γ / μ) ^ s := by rw [h2]
        _ = 1 := by
            rw [div_pow, inv_pow]
            field_simp [hμ, hγ]
    calc polarInvFirstCol μ γ δ s i *
          (γ⁻¹ ^ s * μ ^ s * polarLastRow μ γ δ s i *
            improvedNBSPCDecode hm (fun k ↦ permMul (polarInvFirstCol μ γ δ s k) (L k)) i)
        = (polarInvFirstCol μ γ δ s i * (γ⁻¹ ^ s * μ ^ s * polarLastRow μ γ δ s i)) *
            improvedNBSPCDecode hm (fun k ↦ permMul (polarInvFirstCol μ γ δ s k) (L k)) i := by
          ring
      _ = improvedNBSPCDecode hm (fun k ↦ permMul (polarInvFirstCol μ γ δ s k) (L k)) i := by
          rw [hmul, one_mul]
  rw [hdiag]
  exact improvedNBSPCDecode_mem_singleParityCheckCode hm _

/-- **Example 4** (`NBPC_fastSCDec.tex` L499–511): on the $4 \times 4$ LLR matrix over
$\mathbb{GF}(4)$ with primitive polynomial $x^2 + x + 1$, `improvedNBSPCDecode` outputs
`[1 + α, α, 1, 0]` (`[3, 2, 1, 0]`). -/
theorem example4_improvedNBSPC {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Nat.card F = 4) {α : F} (hα : α ^ 2 + α + 1 = 0) :
    let e := TauCeti.finFourEquiv hF hα
    let mat : Fin 4 → Fin 4 → ℝ :=
      ![![0, 5, 17, 0],
        ![12, 10, 0, 8],
        ![34, 0, 14, 25],
        ![6, 63, 16, 33]]
    let L : Fin 4 → (F → ℝ) := fun i θ ↦ mat (e.symm θ) i
    improvedNBSPCDecode (by decide : 2 ≤ 4) L =
      ![e 3, e 2, e 1, e 0] := by
  intro e mat L
  have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF
  have h11 : (1 : F) + 1 = 0 := by
    calc (1 : F) + 1 = 2 := by ring
      _ = 0 := h2
  have hαα : α + α = 0 := by
    calc α + α = (2 : F) * α := by ring
      _ = 0 := by rw [h2, zero_mul]
  have he0 : e 0 = 0 := by simp [e, TauCeti.finFourEquiv_apply]
  have he1 : e 1 = 1 := by simp [e, TauCeti.finFourEquiv_apply]
  have he2 : e 2 = α := by simp [e, TauCeti.finFourEquiv_apply]
  have he3 : e 3 = α ^ 2 := by simp [e, TauCeti.finFourEquiv_apply]
  have h1_α : (1 : F) + α = α ^ 2 := by
    calc (1 : F) + α = (1 + α) + (α ^ 2 + α + 1) := by rw [hα, add_zero]
      _ = α ^ 2 + ((1 : F) + 1) + (α + α) := by ring
      _ = α ^ 2 := by rw [h11, hαα, add_zero, add_zero]
  have hL : ∀ i k : Fin 4, L i (e k) = mat k i := fun i k ↦ by
    simp [L, e.symm_apply_apply]
  have hd_eq : ∀ (i k : Fin 4), (∀ m : Fin 4, m ≠ k → mat k i < mat m i) →
      hardDecision (L i) = e k := by
    intro i k hlt
    have hl := hardDecision_le (L i) (e k)
    rw [← e.apply_symm_apply (hardDecision (L i)), hL, hL] at hl
    by_contra hne
    have hne' : e.symm (hardDecision (L i)) ≠ k := fun h ↦
      hne (by rw [← e.apply_symm_apply (hardDecision (L i)), h])
    exact absurd hl (not_le.mpr (hlt _ hne'))
  have hdOn_eq : ∀ (i k : Fin 4) (hS : (Finset.univ.erase (hardDecision (L i))).Nonempty),
      k ≠ e.symm (hardDecision (L i)) →
      (∀ m : Fin 4, m ≠ e.symm (hardDecision (L i)) → m ≠ k → mat k i < mat m i) →
      hardDecisionOn (Finset.univ.erase (hardDecision (L i))) hS (L i) = e k := by
    intro i k hS hnek hlt
    have hmemk : e k ∈ Finset.univ.erase (hardDecision (L i)) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hnek (by rw [← h, e.symm_apply_apply]), Finset.mem_univ _⟩
    have hl := hardDecisionOn_le _ hS (L i) hmemk
    have hm := hardDecisionOn_mem _ hS (L i)
    rw [← e.apply_symm_apply (hardDecisionOn _ hS (L i)), hL, hL] at hl
    by_contra hne
    have hne1 : e.symm (hardDecisionOn _ hS (L i)) ≠ e.symm (hardDecision (L i)) := by
      intro h
      exact (Finset.mem_erase.mp hm).1 (e.symm.injective h)
    have hne2 : e.symm (hardDecisionOn _ hS (L i)) ≠ k := fun h ↦
      hne (by rw [← e.apply_symm_apply (hardDecisionOn _ hS (L i)), h])
    exact absurd hl (not_le.mpr (hlt _ hne1 hne2))
  have hmat :
      mat 0 0 = 0 ∧ mat 1 0 = 12 ∧ mat 2 0 = 34 ∧ mat 3 0 = 6 ∧
      mat 0 1 = 5 ∧ mat 1 1 = 10 ∧ mat 2 1 = 0 ∧ mat 3 1 = 63 ∧
      mat 0 2 = 17 ∧ mat 1 2 = 0 ∧ mat 2 2 = 14 ∧ mat 3 2 = 16 ∧
      mat 0 3 = 0 ∧ mat 1 3 = 8 ∧ mat 2 3 = 25 ∧ mat 3 3 = 33 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hχ0 : hardDecision (L 0) = e 0 := hd_eq 0 0 (fun m hm ↦ by
    fin_cases m
    · exact (hm rfl).elim
    · norm_num [hmat.1, hmat.2.1]
    · norm_num [hmat.1, hmat.2.2.1]
    · norm_num [hmat.1, hmat.2.2.2.1])
  have hχ1 : hardDecision (L 1) = e 2 := hd_eq 1 2 (fun m hm ↦ by
    fin_cases m
    · norm_num [hmat]
    · norm_num [hmat]
    · exact (hm rfl).elim
    · norm_num [hmat])
  have hχ2 : hardDecision (L 2) = e 1 := hd_eq 2 1 (fun m hm ↦ by
    fin_cases m
    · norm_num [hmat]
    · exact (hm rfl).elim
    · norm_num [hmat]
    · norm_num [hmat])
  have hχ3 : hardDecision (L 3) = e 0 := hd_eq 3 0 (fun m hm ↦ by
    fin_cases m
    · exact (hm rfl).elim
    · norm_num [hmat]
    · norm_num [hmat]
    · norm_num [hmat])
  have hχ : hardDecisionCols L = ![e 0, e 2, e 1, e 0] := by
    ext i
    fin_cases i <;> simp [hardDecisionCols_apply, hχ0, hχ1, hχ2, hχ3]
  have hv : ∀ (a b c d : F),
      (![a, b, c, d] : Fin 4 → F) 0 = a ∧ (![a, b, c, d] : Fin 4 → F) 1 = b ∧
        (![a, b, c, d] : Fin 4 → F) 2 = c ∧ (![a, b, c, d] : Fin 4 → F) 3 = d :=
    fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  have hsum_ne : ∑ i : Fin 4, hardDecisionCols L i ≠ 0 := by
    rw [hχ, Fin.sum_univ_four, (hv _ _ _ _).1, (hv _ _ _ _).2.1, (hv _ _ _ _).2.2.1,
      (hv _ _ _ _).2.2.2, he0, he1, he2]
    have hsum : 0 + α + 1 + 0 = α ^ 2 := by
      rw [zero_add, add_zero, add_comm α 1, h1_α]
    rw [hsum, ← he3, ← he0]
    exact e.injective.ne (by decide)
  rw [improvedNBSPCDecode_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ (hsum_ne h).elim)]
  have hψ0 : (∑ j ∈ Finset.univ.erase (0 : Fin 4), hardDecisionCols L j) = e 3 := by
    have hset : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have hm1 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
    have hm2 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    rw [hset, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton, hχ,
      (hv _ _ _ _).2.1, (hv _ _ _ _).2.2.1, (hv _ _ _ _).2.2.2, he0, he1, he2, he3,
      add_zero, add_comm α 1, h1_α]
  have hψ1 : (∑ j ∈ Finset.univ.erase (1 : Fin 4), hardDecisionCols L j) = e 1 := by
    have hset : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have hm1 : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
    have hm2 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    rw [hset, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton, hχ,
      (hv _ _ _ _).1, (hv _ _ _ _).2.2.1, (hv _ _ _ _).2.2.2, he0, he1, zero_add, add_zero]
  have hψ2 : (∑ j ∈ Finset.univ.erase (2 : Fin 4), hardDecisionCols L j) = e 2 := by
    have hset : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have hm1 : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) := by decide
    have hm2 : (1 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    rw [hset, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton, hχ,
      (hv _ _ _ _).1, (hv _ _ _ _).2.1, (hv _ _ _ _).2.2.2, he0, he2, zero_add, add_zero]
  have hψ3 : (∑ j ∈ Finset.univ.erase (3 : Fin 4), hardDecisionCols L j) = e 3 := by
    have hset : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    have hm1 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
    have hm2 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    rw [hset, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton, hχ,
      (hv _ _ _ _).1, (hv _ _ _ _).2.1, (hv _ _ _ _).2.2.1, he0, he1, he2, he3,
      zero_add, add_comm α 1, h1_α]
  let w : Fin 4 → ℝ := fun i ↦ L i (∑ j ∈ Finset.univ.erase i, hardDecisionCols L j)
  have hw0 : w 0 = 6 := by
    change L 0 (∑ j ∈ Finset.univ.erase (0 : Fin 4), hardDecisionCols L j) = 6
    rw [hψ0, hL]; exact hmat.2.2.2.1
  have hw1 : w 1 = 10 := by
    change L 1 (∑ j ∈ Finset.univ.erase (1 : Fin 4), hardDecisionCols L j) = 10
    rw [hψ1, hL]; exact hmat.2.2.2.2.2.1
  have hw2 : w 2 = 14 := by
    change L 2 (∑ j ∈ Finset.univ.erase (2 : Fin 4), hardDecisionCols L j) = 14
    rw [hψ2, hL]; exact hmat.2.2.2.2.2.2.2.2.2.2.1
  have hw3 : w 3 = 33 := by
    change L 3 (∑ j ∈ Finset.univ.erase (3 : Fin 4), hardDecisionCols L j) = 33
    rw [hψ3, hL]; exact hmat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hκ : @hardDecision (Fin 4) _ ⟨0⟩ w = 0 := by
    have hl := @hardDecision_le (Fin 4) _ ⟨0⟩ w 0
    by_contra hne
    have hval : (@hardDecision (Fin 4) _ ⟨0⟩ w) = 1 ∨
        (@hardDecision (Fin 4) _ ⟨0⟩ w) = 2 ∨
        (@hardDecision (Fin 4) _ ⟨0⟩ w) = 3 := by
      have hlt := (@hardDecision (Fin 4) _ ⟨0⟩ w).isLt
      omega
    rcases hval with h | h | h <;> rw [h] at hl <;> linarith [hw0, hw1, hw2, hw3]
  have hs0 : e.symm (hardDecision (L 0)) = 0 := by rw [hχ0, e.symm_apply_apply]
  have hs1 : e.symm (hardDecision (L 1)) = 2 := by rw [hχ1, e.symm_apply_apply]
  have hs2 : e.symm (hardDecision (L 2)) = 1 := by rw [hχ2, e.symm_apply_apply]
  have hs3 : e.symm (hardDecision (L 3)) = 0 := by rw [hχ3, e.symm_apply_apply]
  have hcast_on : ∀ (i : Fin 4) {a b : F} (hab : a = b)
      (hSa : (Finset.univ.erase a).Nonempty) (hSb : (Finset.univ.erase b).Nonempty),
      hardDecisionOn (Finset.univ.erase a) hSa (L i) =
        hardDecisionOn (Finset.univ.erase b) hSb (L i) := by
    intro i a b hab hSa hSb; subst hab; rfl
  have hfin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun ⟨v, _⟩ ↦ by
    have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  have hψ'_0 : ∀ hS, hardDecisionOn (Finset.univ.erase (hardDecisionCols L 0)) hS (L 0) = e 3 :=
    fun hS ↦ by
      have hS' : (Finset.univ.erase (hardDecision (L 0))).Nonempty := by
        simpa [hardDecisionCols_apply] using hS
      rw [hcast_on 0 (hardDecisionCols_apply L 0) hS hS']
      refine hdOn_eq 0 3 hS' (by rw [hs0]; decide) (fun m hm1 hm2 ↦ ?_)
      rw [hs0] at hm1
      rcases hfin4 m with rfl | rfl | rfl | rfl
      · exact (hm1 rfl).elim
      · norm_num [hmat]
      · norm_num [hmat]
      · exact (hm2 rfl).elim
  have hψ'_1 : ∀ hS, hardDecisionOn (Finset.univ.erase (hardDecisionCols L 1)) hS (L 1) = e 0 :=
    fun hS ↦ by
      have hS' : (Finset.univ.erase (hardDecision (L 1))).Nonempty := by
        simpa [hardDecisionCols_apply] using hS
      rw [hcast_on 1 (hardDecisionCols_apply L 1) hS hS']
      refine hdOn_eq 1 0 hS' (by rw [hs1]; decide) (fun m hm1 hm2 ↦ ?_)
      rw [hs1] at hm1
      rcases hfin4 m with rfl | rfl | rfl | rfl
      · exact (hm2 rfl).elim
      · norm_num [hmat]
      · exact (hm1 rfl).elim
      · norm_num [hmat]
  have hψ'_2 : ∀ hS, hardDecisionOn (Finset.univ.erase (hardDecisionCols L 2)) hS (L 2) = e 2 :=
    fun hS ↦ by
      have hS' : (Finset.univ.erase (hardDecision (L 2))).Nonempty := by
        simpa [hardDecisionCols_apply] using hS
      rw [hcast_on 2 (hardDecisionCols_apply L 2) hS hS']
      refine hdOn_eq 2 2 hS' (by rw [hs2]; decide) (fun m hm1 hm2 ↦ ?_)
      rw [hs2] at hm1
      rcases hfin4 m with rfl | rfl | rfl | rfl
      · norm_num [hmat]
      · exact (hm1 rfl).elim
      · exact (hm2 rfl).elim
      · norm_num [hmat]
  have hψ'_3 : ∀ hS, hardDecisionOn (Finset.univ.erase (hardDecisionCols L 3)) hS (L 3) = e 1 :=
    fun hS ↦ by
      have hS' : (Finset.univ.erase (hardDecision (L 3))).Nonempty := by
        simpa [hardDecisionCols_apply] using hS
      rw [hcast_on 3 (hardDecisionCols_apply L 3) hS hS']
      refine hdOn_eq 3 1 hS' (by rw [hs3]; decide) (fun m hm1 hm2 ↦ ?_)
      rw [hs3] at hm1
      rcases hfin4 m with rfl | rfl | rfl | rfl
      · exact (hm1 rfl).elim
      · exact (hm2 rfl).elim
      · norm_num [hmat]
      · norm_num [hmat]
  have hw'_eq : ∀ (i : Fin 4) (hS : (Finset.univ.erase (hardDecisionCols L i)).Nonempty),
      L i (hardDecisionOn _ hS (L i)) = (![6, 5, 14, 8] : Fin 4 → ℝ) i := fun i hS ↦ by
    rcases hfin4 i with rfl | rfl | rfl | rfl
    · rw [hψ'_0 hS, hL]; exact hmat.2.2.2.1
    · rw [hψ'_1 hS, hL]; exact hmat.2.2.2.2.1
    · rw [hψ'_2 hS, hL]; exact hmat.2.2.2.2.2.2.2.2.2.2.1
    · rw [hψ'_3 hS, hL]; exact hmat.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let w' : Fin 4 → ℝ := ![6, 5, 14, 8]
  have hκ'_base : @hardDecision (Fin 4) _ ⟨0⟩ w' = 1 := by
    have hl := @hardDecision_le (Fin 4) _ ⟨0⟩ w' 1
    by_contra hne
    rcases hfin4 (@hardDecision (Fin 4) _ ⟨0⟩ w') with h | h | h | h
    · rw [h] at hl; norm_num [w'] at hl
    · exact hne h
    · rw [h] at hl; norm_num [w'] at hl
    · rw [h] at hl; norm_num [w'] at hl
  have hψBar0 : (∑ j ∈ (Finset.univ.erase (0 : Fin 4)).erase 1, hardDecisionCols L j +
      e 0) = e 1 := by
    have hfin : (Finset.univ.erase (0 : Fin 4)).erase 1 = {2, 3} := by decide
    have hmem : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    rw [hfin, Finset.sum_insert hmem, Finset.sum_singleton, hχ,
      (hv _ _ _ _).2.2.1, (hv _ _ _ _).2.2.2, he0, he1, add_zero, add_zero]
  have hψBar2 : (∑ j ∈ (Finset.univ.erase (2 : Fin 4)).erase 1, hardDecisionCols L j +
      e 0) = e 0 := by
    have hfin : (Finset.univ.erase (2 : Fin 4)).erase 1 = {0, 3} := by decide
    have hmem : (0 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
    rw [hfin, Finset.sum_insert hmem, Finset.sum_singleton, hχ,
      (hv _ _ _ _).1, (hv _ _ _ _).2.2.2, he0, zero_add, add_zero]
  have hψBar3 : (∑ j ∈ (Finset.univ.erase (3 : Fin 4)).erase 1, hardDecisionCols L j +
      e 0) = e 1 := by
    have hfin : (Finset.univ.erase (3 : Fin 4)).erase 1 = {0, 2} := by decide
    have hmem : (0 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    rw [hfin, Finset.sum_insert hmem, Finset.sum_singleton, hχ,
      (hv _ _ _ _).1, (hv _ _ _ _).2.2.1, he0, he1, zero_add, add_zero]
  have hκ'_eq : ∀ (hS : ∀ i : Fin 4, (Finset.univ.erase (hardDecisionCols L i)).Nonempty),
      @hardDecision (Fin 4) _ ⟨0⟩ (fun i ↦
        L i (hardDecisionOn (Finset.univ.erase (hardDecisionCols L i)) (hS i) (L i))) = 1 :=
    fun hS ↦ by convert hκ'_base using 2; ext i; exact hw'_eq i (hS i)
  have hκ_eq : @hardDecision (Fin 4) _ ⟨0⟩ (fun i ↦
      L i (∑ j ∈ Finset.univ.erase i, hardDecisionCols L j)) = 0 := hκ
  have hwBar_val : ∀ (i : Fin 4) (hS : (Finset.univ.erase (hardDecisionCols L 1)).Nonempty),
      i ∈ Finset.univ.erase (1 : Fin 4) →
      L i (∑ j ∈ (Finset.univ.erase i).erase 1, hardDecisionCols L j +
        hardDecisionOn (Finset.univ.erase (hardDecisionCols L 1)) hS (L 1)) ≥ 8 := by
    intro i hS hi
    rw [hψ'_1 hS]
    rcases hfin4 i with rfl | rfl | rfl | rfl
    · rw [hψBar0, hL]; norm_num [hmat]
    · exact absurd hi (by decide)
    · rw [hψBar2, hL]; norm_num [hmat]
    · rw [hψBar3, hL]; norm_num [hmat]
  split_ifs with hbranch
  · rw [hκ_eq, hψ0, hχ]; ext i; fin_cases i <;> simp
  · exfalso
    apply hbranch
    rw [hκ_eq, hψ0, hL, hmat.2.2.2.1]
    have hrhs_ge : ∀ (k : Fin 4) (hk : k = 1)
        (hSk : (Finset.univ.erase (hardDecisionCols L k)).Nonempty)
        (hSe : (Finset.univ.erase k).Nonempty),
        (let f : Fin 4 → ℝ := fun i ↦
          L i (∑ j ∈ (Finset.univ.erase i).erase k, hardDecisionCols L j +
            hardDecisionOn (Finset.univ.erase (hardDecisionCols L k)) hSk (L k))
         6 < f (Classical.choose ((Finset.univ.erase k).exists_min_image f hSe)) +
           L k (hardDecisionOn (Finset.univ.erase (hardDecisionCols L k)) hSk (L k))) := by
      intro k hk hSk hSe; subst hk; dsimp only
      have hmemBar :=
        (Classical.choose_spec
          ((Finset.univ.erase (1 : Fin 4)).exists_min_image
            (fun i ↦ L i (∑ j ∈ (Finset.univ.erase i).erase 1, hardDecisionCols L j +
              hardDecisionOn (Finset.univ.erase (hardDecisionCols L 1)) hSk (L 1))) hSe)).1
      have hmin_ge := hwBar_val _ hSk hmemBar
      have hr1 : L 1 (hardDecisionOn (Finset.univ.erase (hardDecisionCols L 1)) hSk (L 1)) = 5 := by
        rw [hψ'_1 hSk, hL]; exact hmat.2.2.2.2.1
      linarith
    have hfin_ne : ∀ x : Fin 4, (Finset.univ.erase x).Nonempty := fun x ↦ by
      obtain ⟨y, hy⟩ := Finset.exists_mem_ne (by decide : 1 < (Finset.univ : Finset (Fin 4)).card) x
      exact ⟨y, Finset.mem_erase.mpr ⟨hy.2, hy.1⟩⟩
    exact hrhs_ge _ (hκ'_eq _) _ (hfin_ne _)

end MSPCNode

section TypeINode

variable {F : Type*}

/-- Even-indexed subvector `[x 0, x 2, ..., x (2^s - 2)]` of a vector of length `2^(s+1)`. -/
def evenSlice {s : ℕ} (x : Fin (2 ^ (s + 1)) → F) (i : Fin (2 ^ s)) : F :=
  x ⟨2 * i.1, by have hi := i.isLt; rw [pow_succ]; omega⟩

/-- Odd-indexed subvector `[x 1, x 3, ..., x (2^s - 1)]` of a vector of length `2^(s+1)`. -/
def oddSlice {s : ℕ} (x : Fin (2 ^ (s + 1)) → F) (i : Fin (2 ^ s)) : F :=
  x ⟨2 * i.1 + 1, by have hi := i.isLt; rw [pow_succ]; omega⟩

@[simp]
theorem evenSlice_apply {s : ℕ} (x : Fin (2 ^ (s + 1)) → F) (i : Fin (2 ^ s)) :
    evenSlice x i = x ⟨2 * i.1, by have hi := i.isLt; rw [pow_succ]; omega⟩ := by
  unfold evenSlice
  rfl

@[simp]
theorem oddSlice_apply {s : ℕ} (x : Fin (2 ^ (s + 1)) → F) (i : Fin (2 ^ s)) :
    oddSlice x i = x ⟨2 * i.1 + 1, by have hi := i.isLt; rw [pow_succ]; omega⟩ := by
  unfold oddSlice
  rfl

/-- Reconstruction equivalence `Fin (2 ^ s) ⊕ Fin (2 ^ s) ≃ Fin (2 ^ (s + 1))` splitting into
even indices (`2 * i`) and odd indices (`2 * i + 1`). -/
def evenOddEquiv (s : ℕ) : Fin (2 ^ s) ⊕ Fin (2 ^ s) ≃ Fin (2 ^ (s + 1)) where
  toFun := Sum.elim
    (fun i ↦ ⟨2 * i.1, by have hi := i.isLt; rw [pow_succ]; omega⟩)
    (fun i ↦ ⟨2 * i.1 + 1, by have hi := i.isLt; rw [pow_succ]; omega⟩)
  invFun j :=
    if h : j.1 % 2 = 0 then
      Sum.inl ⟨j.1 / 2, by
        have hj := j.isLt
        have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
        omega⟩
    else
      Sum.inr ⟨j.1 / 2, by
        have hj := j.isLt
        have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
        omega⟩
  left_inv p := by
    cases p with
    | inl i =>
      simp only [Sum.elim_inl]
      have hm : (2 * i.1) % 2 = 0 := by omega
      simp [hm]
    | inr i =>
      simp only [Sum.elim_inr]
      have hm : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceDIte, Sum.inr.injEq]
      ext
      simp only
      omega
  right_inv j := by
    by_cases h : j.1 % 2 = 0
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      ext
      simp only
      omega
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      ext
      simp only
      omega

@[simp]
theorem evenOddEquiv_inl (s : ℕ) (i : Fin (2 ^ s)) :
    evenOddEquiv s (.inl i) = ⟨2 * i.1, by have hi := i.isLt; rw [pow_succ]; omega⟩ := by
  unfold evenOddEquiv
  rfl

@[simp]
theorem evenOddEquiv_inr (s : ℕ) (i : Fin (2 ^ s)) :
    evenOddEquiv s (.inr i) = ⟨2 * i.1 + 1, by have hi := i.isLt; rw [pow_succ]; omega⟩ := by
  unfold evenOddEquiv
  rfl

/-- Key Kronecker identity relating `(polarGen μ γ δ (s + 1))` entries at even/odd columns `2*j`
and `2*j + 1` to `polarGen μ γ δ s` at column `j`: by associativity of Kronecker powers,
`G_2^{\otimes (s + 1)} = G_2^{\otimes s} \otimes G_2`. -/
theorem polarGen_even_odd_recurrence [CommSemiring F] (μ γ δ : F) :
    ∀ (s : ℕ) (i : Fin (2 ^ (s + 1))) (j : Fin (2 ^ s)),
      polarGen μ γ δ (s + 1) i ⟨2 * j.1, by have hj := j.isLt; rw [pow_succ]; omega⟩ =
        polarGen μ γ δ s ⟨i.1 / 2, by
          have hi := i.isLt; have _hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
          omega⟩ j *
          arikanKernel μ γ δ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ 0 ∧
      polarGen μ γ δ (s + 1) i ⟨2 * j.1 + 1, by have hj := j.isLt; rw [pow_succ]; omega⟩ =
        polarGen μ γ δ s ⟨i.1 / 2, by
          have hi := i.isLt; have _hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
          omega⟩ j *
          arikanKernel μ γ δ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ 1 := by
  intro s
  induction s with
  | zero =>
    intro i j
    have hj0 : j = 0 := Fin.ext (by have h := j.isLt; simp only [pow_zero] at h; omega)
    subst hj0
    rw [polarGen_def, kronPowFin_succ_apply, polarGen_def, kronPowFin_succ_apply]
    have hsplit0 : bitSplitEquiv 0 ⟨0, by decide⟩ = (0, 0) :=
      Prod.ext (Fin.ext (by rw [bitSplitEquiv_fst_val]; decide))
        (Fin.ext (by rw [bitSplitEquiv_snd_val]; decide))
    have hsplit1 : bitSplitEquiv 0 ⟨1, by decide⟩ = (1, 0) :=
      Prod.ext (Fin.ext (by rw [bitSplitEquiv_fst_val]; decide))
        (Fin.ext (by rw [bitSplitEquiv_snd_val]; decide))
    have h2j0 : (⟨2 * (0 : Fin (2 ^ 0)).1, by decide⟩ : Fin (2 ^ 1)) = ⟨0, by decide⟩ := rfl
    have h2j1 : (⟨2 * (0 : Fin (2 ^ 0)).1 + 1, by decide⟩ : Fin (2 ^ 1)) = ⟨1, by decide⟩ := rfl
    fin_cases i
    · have hi0 : (0 : Fin (2 ^ 1)) = ⟨0, by decide⟩ := rfl
      rw [hi0, h2j0, h2j1, hsplit0, hsplit1]
      simp [arikanKernel_apply]
    · have hi1 : (1 : Fin (2 ^ 1)) = ⟨1, by decide⟩ := rfl
      rw [hi1, h2j0, h2j1, hsplit0, hsplit1]
      simp [arikanKernel_apply]
  | succ s ih =>
    intro i j
    have hsi := ih (bitSplitEquiv (s + 1) i).2 (bitSplitEquiv s j).2
    have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
    have hdiv_top : ((⟨i.1 / 2, by have hi := i.isLt; omega⟩ :
        Fin (2 ^ (s + 1))).1 / 2 ^ s) = i.1 / 2 ^ (s + 1) := by
      simp only
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hdiv_snd : ((⟨i.1 / 2, by have hi := i.isLt; omega⟩ :
        Fin (2 ^ (s + 1))).1 % 2 ^ s) = (i.1 % 2 ^ (s + 1)) / 2 := by
      simp only
      have hdecomp : i.1 = (i.1 / 2 ^ (s + 1)) * 2 ^ (s + 1) + i.1 % 2 ^ (s + 1) :=
        (Nat.div_add_mod' i.1 (2 ^ (s + 1))).symm
      have hmul_div :
          ((i.1 / 2 ^ (s + 1)) * 2 ^ (s + 1) + i.1 % 2 ^ (s + 1)) / 2 =
            (i.1 / 2 ^ (s + 1)) * 2 ^ s + (i.1 % 2 ^ (s + 1)) / 2 := by
        have hstep : (i.1 / 2 ^ (s + 1)) * 2 ^ (s + 1) =
            2 * ((i.1 / 2 ^ (s + 1)) * 2 ^ s) := by
          rw [hpow2]; ring
        rw [hstep, Nat.mul_add_div (by decide)]
      have hlt_half : (i.1 % 2 ^ (s + 1)) / 2 < 2 ^ s := by
        have hm := Nat.mod_lt i.1 (Nat.two_pow_pos (s + 1))
        omega
      calc (i.1 / 2) % 2 ^ s
          = (((i.1 / 2 ^ (s + 1)) * 2 ^ (s + 1) + i.1 % 2 ^ (s + 1)) / 2) % 2 ^ s := by
            conv_lhs => rw [hdecomp]
        _ = ((i.1 / 2 ^ (s + 1)) * 2 ^ s + (i.1 % 2 ^ (s + 1)) / 2) % 2 ^ s := by rw [hmul_div]
        _ = (2 ^ s * (i.1 / 2 ^ (s + 1)) + (i.1 % 2 ^ (s + 1)) / 2) % 2 ^ s := by
            rw [mul_comm (i.1 / 2 ^ (s + 1)) (2 ^ s)]
        _ = (i.1 % 2 ^ (s + 1)) / 2 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_half]
    have hmod2 : (bitSplitEquiv (s + 1) i).2.1 % 2 = i.1 % 2 := by
      rw [bitSplitEquiv_snd_val]
      have hd : 2 ∣ 2 ^ (s + 1) := ⟨2 ^ s, hpow2⟩
      exact Nat.mod_mod_of_dvd i.1 hd
    have hnat_div_even : ∀ x : ℕ, 2 * x / 2 ^ (s + 1) = x / 2 ^ s := fun x ↦ by
      rw [hpow2, Nat.mul_div_mul_left x (2 ^ s) (by decide)]
    have hnat_mod_even : ∀ x : ℕ, 2 * x % 2 ^ (s + 1) = 2 * (x % 2 ^ s) := fun x ↦ by
      rw [hpow2, Nat.mul_mod_mul_left 2 x (2 ^ s)]
    have hnat_div_odd : ∀ x : ℕ, (2 * x + 1) / 2 ^ (s + 1) = x / 2 ^ s := fun x ↦ by
      have hlt : 2 * (x % 2 ^ s) + 1 < 2 ^ (s + 1) := by
        have hm := Nat.mod_lt x (Nat.two_pow_pos s); omega
      have hre : 2 * x + 1 = 2 ^ (s + 1) * (x / 2 ^ s) + (2 * (x % 2 ^ s) + 1) := by
        have hdx := (Nat.div_add_mod' x (2 ^ s)).symm
        calc 2 * x + 1 = 2 * ((x / 2 ^ s) * 2 ^ s + x % 2 ^ s) + 1 := by
              conv_lhs => arg 1; arg 2; rw [hdx]
          _ = (2 * 2 ^ s) * (x / 2 ^ s) + (2 * (x % 2 ^ s) + 1) := by ring
          _ = 2 ^ (s + 1) * (x / 2 ^ s) + (2 * (x % 2 ^ s) + 1) := by rw [← hpow2]
      rw [hre, Nat.mul_add_div (Nat.two_pow_pos (s + 1)), Nat.div_eq_of_lt hlt, add_zero]
    have hnat_mod_odd : ∀ x : ℕ, (2 * x + 1) % 2 ^ (s + 1) = 2 * (x % 2 ^ s) + 1 := fun x ↦ by
      have hlt : 2 * (x % 2 ^ s) + 1 < 2 ^ (s + 1) := by
        have hm := Nat.mod_lt x (Nat.two_pow_pos s); omega
      have hre : 2 * x + 1 = 2 ^ (s + 1) * (x / 2 ^ s) + (2 * (x % 2 ^ s) + 1) := by
        have hdx := (Nat.div_add_mod' x (2 ^ s)).symm
        calc 2 * x + 1 = 2 * ((x / 2 ^ s) * 2 ^ s + x % 2 ^ s) + 1 := by
              conv_lhs => arg 1; arg 2; rw [hdx]
          _ = (2 * 2 ^ s) * (x / 2 ^ s) + (2 * (x % 2 ^ s) + 1) := by ring
          _ = 2 ^ (s + 1) * (x / 2 ^ s) + (2 * (x % 2 ^ s) + 1) := by rw [← hpow2]
      rw [hre, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hj_top_even :
        (bitSplitEquiv (s + 1) ⟨2 * j.1, by have hj := j.isLt; omega⟩).1 =
          (bitSplitEquiv s j).1 :=
      Fin.ext (by simp [bitSplitEquiv_fst_val, hnat_div_even j.1])
    have hj_top_odd :
        (bitSplitEquiv (s + 1) ⟨2 * j.1 + 1, by have hj := j.isLt; omega⟩).1 =
          (bitSplitEquiv s j).1 :=
      Fin.ext (by simp [bitSplitEquiv_fst_val, hnat_div_odd j.1])
    have hj_snd_even :
        (bitSplitEquiv (s + 1) ⟨2 * j.1, by have hj := j.isLt; omega⟩).2 =
          ⟨2 * (bitSplitEquiv s j).2.1, by have hb := (bitSplitEquiv s j).2.isLt; omega⟩ :=
      Fin.ext (by simp [bitSplitEquiv_snd_val, hnat_mod_even j.1])
    have hj_snd_odd :
        (bitSplitEquiv (s + 1) ⟨2 * j.1 + 1, by have hj := j.isLt; omega⟩).2 =
          ⟨2 * (bitSplitEquiv s j).2.1 + 1, by have hb := (bitSplitEquiv s j).2.isLt; omega⟩ :=
      Fin.ext (by simp [bitSplitEquiv_snd_val, hnat_mod_odd j.1])
    have hi_top : (bitSplitEquiv (s + 1) i).1 =
        (bitSplitEquiv s ⟨i.1 / 2, by have hi := i.isLt; omega⟩).1 := by
      ext; simp [bitSplitEquiv_fst_val, hdiv_top]
    have hi_mid : ⟨(bitSplitEquiv (s + 1) i).2.1 / 2, by
        have h2 := (bitSplitEquiv (s + 1) i).2.isLt; omega⟩ =
        (bitSplitEquiv s ⟨i.1 / 2, by have hi := i.isLt; omega⟩).2 := by
      ext; simp [bitSplitEquiv_snd_val, hdiv_snd]
    have hi_par : (⟨(bitSplitEquiv (s + 1) i).2.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod2
    constructor
    · rw [polarGen_def, kronPowFin_succ_apply, ← polarGen_def]
      conv_rhs => rw [polarGen_def, kronPowFin_succ_apply, ← polarGen_def]
      rw [hj_top_even, hj_snd_even, hsi.1, ← hi_top, hi_mid, hi_par]
      ring
    · rw [polarGen_def, kronPowFin_succ_apply, ← polarGen_def]
      conv_rhs => rw [polarGen_def, kronPowFin_succ_apply, ← polarGen_def]
      rw [hj_top_odd, hj_snd_odd, hsi.2, ← hi_top, hi_mid, hi_par]
      ring

/-- **Section IV.E**: A node `(ν, s)` (`1 ≤ s`) is a Type-I node if
`activeNodeSet infoSet ν s = {2^s - 2, 2^s - 1}`. -/
def IsTypeINode {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) : Prop :=
  1 ≤ s ∧
    activeNodeSet infoSet ν s =
      {⟨2 ^ s - 2, by have h := Nat.two_pow_pos s; omega⟩,
       ⟨2 ^ s - 1, by have h := Nat.two_pow_pos s; omega⟩}

theorem isTypeINode_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ} :
    IsTypeINode infoSet ν s ↔
      1 ≤ s ∧
        activeNodeSet infoSet ν s =
          {⟨2 ^ s - 2, by have h := Nat.two_pow_pos s; omega⟩,
           ⟨2 ^ s - 1, by have h := Nat.two_pow_pos s; omega⟩} := by
  unfold IsTypeINode
  exact Iff.rfl

private lemma nodeInputSlice_eq_zero_of_isTypeI [Zero F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    {ν s : ℕ} (hsn : s + 1 ≤ n) (hν : ν < 2 ^ (n - (s + 1)))
    (ht : IsTypeINode infoSet ν (s + 1)) {i : Fin (2 ^ (s + 1))}
    (hi1 : i.1 ≠ 2 ^ (s + 1) - 2) (hi2 : i.1 ≠ 2 ^ (s + 1) - 1) :
    nodeInputSlice u ν (s + 1) hsn hν i = 0 := by
  rw [nodeInputSlice_apply]
  apply (isPolarInput_iff.mp hu)
  intro hmem
  have hact : i ∈ activeNodeSet infoSet ν (s + 1) :=
    mem_activeNodeSet_iff.mpr ⟨node_leaf_lt hsn hν i, hmem⟩
  rw [(isTypeINode_iff.mp ht).2] at hact
  simp only [Finset.mem_insert, Finset.mem_singleton] at hact
  rcases hact with h | h
  · exact hi1 (congrArg Fin.val h)
  · exact hi2 (congrArg Fin.val h)

private lemma typeI_col_sum [CommSemiring F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    (μ γ δ : F) {ν s : ℕ} (hsn : s + 1 ≤ n) (hν : ν < 2 ^ (n - (s + 1)))
    (ht : IsTypeINode infoSet ν (s + 1)) (col : Fin (2 ^ (s + 1))) :
    let iA : Fin (2 ^ (s + 1)) := ⟨2 ^ (s + 1) - 2, by have h := Nat.two_pow_pos (s + 1); omega⟩
    let iB : Fin (2 ^ (s + 1)) := ⟨2 ^ (s + 1) - 1, by have h := Nat.two_pow_pos (s + 1); omega⟩
    ∑ i : Fin (2 ^ (s + 1)), nodeInputSlice u ν (s + 1) hsn hν i * polarGen μ γ δ (s + 1) i col =
      nodeInputSlice u ν (s + 1) hsn hν iA * polarGen μ γ δ (s + 1) iA col +
        nodeInputSlice u ν (s + 1) hsn hν iB * polarGen μ γ δ (s + 1) iB col := by
  intro iA iB
  have hne : iA ≠ iB := by
    intro h
    have hv := congrArg Fin.val h
    have hpow := Nat.two_pow_pos s
    have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
    dsimp [iA, iB] at hv
    omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iA)]
  rw [← Finset.add_sum_erase (Finset.univ.erase iA) _
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  have hzero :
      ∑ x ∈ (Finset.univ.erase iA).erase iB,
        nodeInputSlice u ν (s + 1) hsn hν x * polarGen μ γ δ (s + 1) x col = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 : x.1 ≠ 2 ^ (s + 1) - 2 := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
    have hx2 : x.1 ≠ 2 ^ (s + 1) - 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
    rw [nodeInputSlice_eq_zero_of_isTypeI hu hsn hν ht hx1 hx2, zero_mul]
  rw [hzero, add_zero]

/-- **Theorem 2 (even slice)**: At a Type-I node `(ν, s + 1)`, the even-indexed slice
`evenSlice c` equals `(μ * u_{last-1} + γ * u_{last}) • polarLastRow μ γ δ s`. -/
theorem typeI_evenSlice_eq [CommSemiring F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    (μ γ δ : F) {ν s : ℕ} (hsn : s + 1 ≤ n) (hν : ν < 2 ^ (n - (s + 1)))
    (ht : IsTypeINode infoSet ν (s + 1)) :
    evenSlice (nodeCodeword μ γ δ u ν (s + 1) hsn hν) =
      (μ * nodeInputSlice u ν (s + 1) hsn hν
          ⟨2 ^ (s + 1) - 2, by have h := Nat.two_pow_pos (s + 1); omega⟩ +
        γ * nodeInputSlice u ν (s + 1) hsn hν
          ⟨2 ^ (s + 1) - 1, by have h := Nat.two_pow_pos (s + 1); omega⟩) •
        polarLastRow μ γ δ s := by
  ext j
  rw [evenSlice_apply, nodeCodeword_def, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
  let iA : Fin (2 ^ (s + 1)) := ⟨2 ^ (s + 1) - 2, by have h := Nat.two_pow_pos (s + 1); omega⟩
  let iB : Fin (2 ^ (s + 1)) := ⟨2 ^ (s + 1) - 1, by have h := Nat.two_pow_pos (s + 1); omega⟩
  rw [typeI_col_sum hu μ γ δ hsn hν ht, (polarGen_even_odd_recurrence μ γ δ s iA j).1,
    (polarGen_even_odd_recurrence μ γ δ s iB j).1]
  have hp := Nat.two_pow_pos s
  have hAdiv : iA.1 / 2 = 2 ^ s - 1 := by dsimp [iA]; rw [pow_succ]; omega
  have hBdiv : iB.1 / 2 = 2 ^ s - 1 := by dsimp [iB]; rw [pow_succ]; omega
  have hAmod : iA.1 % 2 = 0 := by dsimp [iA]; rw [pow_succ]; omega
  have hBmod : iB.1 % 2 = 1 := by dsimp [iB]; rw [pow_succ]; omega
  have hfA : (⟨iA.1 / 2, by
      have hi := iA.isLt; have hp2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
      omega⟩ : Fin (2 ^ s)) =
      ⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩ := Fin.ext hAdiv
  have hfB : (⟨iB.1 / 2, by
      have hi := iB.isLt; have hp2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
      omega⟩ : Fin (2 ^ s)) =
      ⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩ := Fin.ext hBdiv
  have hmA : (⟨iA.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hAmod
  have hmB : (⟨iB.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hBmod
  rw [hfA, hfB, hmA, hmB, ← polarLastRow_def]
  simp only [arikanKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- **Theorem 2 (odd slice)**: At a Type-I node `(ν, s + 1)`, the odd-indexed slice
`oddSlice c` equals `(δ * u_{last}) • polarLastRow μ γ δ s`. -/
theorem typeI_oddSlice_eq [CommSemiring F] {n : ℕ}
    {infoSet : Finset (Fin (2 ^ n))} {u : Fin (2 ^ n) → F} (hu : IsPolarInput infoSet u)
    (μ γ δ : F) {ν s : ℕ} (hsn : s + 1 ≤ n) (hν : ν < 2 ^ (n - (s + 1)))
    (ht : IsTypeINode infoSet ν (s + 1)) :
    oddSlice (nodeCodeword μ γ δ u ν (s + 1) hsn hν) =
      (δ * nodeInputSlice u ν (s + 1) hsn hν
          ⟨2 ^ (s + 1) - 1, by have h := Nat.two_pow_pos (s + 1); omega⟩) •
        polarLastRow μ γ δ s := by
  ext j
  rw [oddSlice_apply, nodeCodeword_def, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
  let iA : Fin (2 ^ (s + 1)) := ⟨2 ^ (s + 1) - 2, by have h := Nat.two_pow_pos (s + 1); omega⟩
  let iB : Fin (2 ^ (s + 1)) := ⟨2 ^ (s + 1) - 1, by have h := Nat.two_pow_pos (s + 1); omega⟩
  rw [typeI_col_sum hu μ γ δ hsn hν ht, (polarGen_even_odd_recurrence μ γ δ s iA j).2,
    (polarGen_even_odd_recurrence μ γ δ s iB j).2]
  have hp := Nat.two_pow_pos s
  have hAdiv : iA.1 / 2 = 2 ^ s - 1 := by dsimp [iA]; rw [pow_succ]; omega
  have hBdiv : iB.1 / 2 = 2 ^ s - 1 := by dsimp [iB]; rw [pow_succ]; omega
  have hAmod : iA.1 % 2 = 0 := by dsimp [iA]; rw [pow_succ]; omega
  have hBmod : iB.1 % 2 = 1 := by dsimp [iB]; rw [pow_succ]; omega
  have hfA : (⟨iA.1 / 2, by
      have hi := iA.isLt; have hp2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
      omega⟩ : Fin (2 ^ s)) =
      ⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩ := Fin.ext hAdiv
  have hfB : (⟨iB.1 / 2, by
      have hi := iB.isLt; have hp2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
      omega⟩ : Fin (2 ^ s)) =
      ⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩ := Fin.ext hBdiv
  have hmA : (⟨iA.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hAmod
  have hmB : (⟨iB.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hBmod
  rw [hfA, hfB, hmA, hmB, ← polarLastRow_def]
  simp only [arikanKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Fast Type-I node decoder (Section IV.E): runs two parallel length-`2^s` M-REP decoders on the
even and odd columns of `L` and interleaves their outputs via `evenOddEquiv`. -/
noncomputable def typeIDecode [Field F] [Fintype F] [Nonempty F] (μ γ δ : F) (s : ℕ)
    (L : Fin (2 ^ (s + 1)) → (F → ℝ)) (i : Fin (2 ^ (s + 1))) : F :=
  let chiE := mRepDecode μ γ δ s (evenSlice L)
  let chiO := mRepDecode μ γ δ s (oddSlice L)
  Sum.elim chiE chiO ((evenOddEquiv s).symm i)

theorem typeIDecode_even [Field F] [Fintype F] [Nonempty F] (μ γ δ : F) (s : ℕ)
    (L : Fin (2 ^ (s + 1)) → (F → ℝ)) :
    evenSlice (typeIDecode μ γ δ s L) = mRepDecode μ γ δ s (evenSlice L) := by
  ext j
  rw [evenSlice_apply]
  unfold typeIDecode
  have hsymm : (evenOddEquiv s).symm ⟨2 * j.1, by have hj := j.isLt; rw [pow_succ]; omega⟩ =
      Sum.inl j := by
    exact (evenOddEquiv s).left_inv (.inl j)
  rw [hsymm]
  rfl

theorem typeIDecode_odd [Field F] [Fintype F] [Nonempty F] (μ γ δ : F) (s : ℕ)
    (L : Fin (2 ^ (s + 1)) → (F → ℝ)) :
    oddSlice (typeIDecode μ γ δ s L) = mRepDecode μ γ δ s (oddSlice L) := by
  ext j
  rw [oddSlice_apply]
  unfold typeIDecode
  have hsymm : (evenOddEquiv s).symm ⟨2 * j.1 + 1, by have hj := j.isLt; rw [pow_succ]; omega⟩ =
      Sum.inr j := by
    exact (evenOddEquiv s).left_inv (.inr j)
  rw [hsymm]
  rfl

/-- **ML optimality of `typeIDecode`**: Over characteristic-`2` fields with `μ, γ, δ ≠ 0`,
`typeIDecode μ γ δ s L` minimizes the total LLR over all Type-I codewords
(all interleaved pairs `(a • rLast, b • rLast)`). -/
theorem typeIDecode_optimal [Field F] [Fintype F] [CharP F 2] {μ γ δ : F}
    (hμ : μ ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (s : ℕ) (L : Fin (2 ^ (s + 1)) → (F → ℝ))
    (a b : F) :
    ∑ i : Fin (2 ^ (s + 1)), L i (typeIDecode μ γ δ s L i) ≤
      ∑ i : Fin (2 ^ (s + 1)),
        L i (Sum.elim (a • polarLastRow μ γ δ s) (b • polarLastRow μ γ δ s)
          ((evenOddEquiv s).symm i)) := by
  rw [← Equiv.sum_comp (evenOddEquiv s), Fintype.sum_sum_type,
    ← Equiv.sum_comp (evenOddEquiv s), Fintype.sum_sum_type]
  have hL : ∀ j : Fin (2 ^ s),
      L (evenOddEquiv s (.inl j)) (typeIDecode μ γ δ s L (evenOddEquiv s (.inl j))) =
        evenSlice L j (mRepDecode μ γ δ s (evenSlice L) j) := by
    intro j
    have hev : evenOddEquiv s (.inl j) =
        ⟨2 * j.1, by have hj := j.isLt; rw [pow_succ]; omega⟩ := rfl
    rw [hev, evenSlice_apply, ← evenSlice_apply (typeIDecode μ γ δ s L) j, typeIDecode_even]
  have hR : ∀ j : Fin (2 ^ s),
      L (evenOddEquiv s (.inr j)) (typeIDecode μ γ δ s L (evenOddEquiv s (.inr j))) =
        oddSlice L j (mRepDecode μ γ δ s (oddSlice L) j) := by
    intro j
    have hodd : evenOddEquiv s (.inr j) =
        ⟨2 * j.1 + 1, by have hj := j.isLt; rw [pow_succ]; omega⟩ := rfl
    rw [hodd, oddSlice_apply, ← oddSlice_apply (typeIDecode μ γ δ s L) j, typeIDecode_odd]
  simp_rw [hL, hR, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  exact add_le_add
    (mRepDecode_optimal hμ hγ hδ s (evenSlice L) a)
    (mRepDecode_optimal hμ hγ hδ s (oddSlice L) b)

end TypeINode

end Papers.arxiv_2401_07433
