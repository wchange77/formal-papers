module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12295.Defs

/-!
# Impossibility of Squaring and Multiplication by Single-Layer Causal Softmax Attention

This module formalizes the impossibility results from `arXiv:2503.12295v1` showing that a single
layer of single-headed causal softmax attention cannot exactly represent entrywise squaring
(`squarePrim`) or entrywise multiplication (`multiplyPrim`) for all input matrices, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».singleEntryMat`: matrix with a single nonzero entry `t` at `(a, b)`.
* `Papers.«arxiv-2503.12295».causalSoftmaxAttention_eval_singleEntryMat_lt`,
  `Papers.«arxiv-2503.12295».causalSoftmaxAttention_eval_singleEntryMat_self`: exact row-wise
  evaluations of single-layer causal softmax attention on a single-entry probe matrix.
* `Papers.«arxiv-2503.12295».causalSoftmaxAttention_singleEntryMat_eq`: exact exponential-rational
  functional identity `exp(A t^2) * (V t + B - t^2) = a * t^2` satisfied at entry `(a, b)`
  whenever a causal softmax attention layer represents `squarePrim`.
* `Papers.«arxiv-2503.12295».causalSoftmaxAttention_ne_squarePrim`: single-layer single-headed
  causal softmax attention cannot exactly represent `squarePrim` on `N × D` matrices whenever
  `1 ≤ N` and `1 ≤ D`.
* `Papers.«arxiv-2503.12295».causalSoftmaxAttention_not_forall_multiplyPrim`,
  `Papers.«arxiv-2503.12295».CausalSoftmaxAttentionProj`,
  `Papers.«arxiv-2503.12295».causalSoftmaxAttentionProj_ne_multiplyPrim`: single-layer
  single-headed causal softmax attention (with or without output projection) cannot exactly
  represent `multiplyPrim a b dOut` for all inputs whenever `1 ≤ N` and `1 ≤ dOut`.

## Source correspondence

* `sections/attn_expressivity.tex`: Section 3.3 informal theorem on softmax attention.
* `appendix/theorems/attn/softmax_attn_square.tex`: Theorem (`thm:softmax_attn_square_app`) and
  Corollary (`cor:softmax-attn-cant-multiply`).

## Formalization notes

None (the 1-based index factor `(a - 1)` in the informal proof of `thm:softmax_attn_square_app`
corresponds to `(a.1 : ℝ)` under 0-based `Fin N` indexing).
-/

public section

namespace Papers.arxiv_2503_12295

open Matrix
open scoped Matrix

/-! ### 1. Single-Entry Probe Matrix and Exact Softmax Evaluation -/

/-- Matrix in `ℝ^{N × D}` with entry `t` at `(a, b)` and `0` elsewhere. -/
def singleEntryMat {N D : ℕ} (a : Fin N) (b : Fin D) (t : ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ if i = a ∧ j = b then t else 0

theorem singleEntryMat_def {N D : ℕ} (a : Fin N) (b : Fin D) (t : ℝ) :
    singleEntryMat a b t = Matrix.of fun i j ↦ if i = a ∧ j = b then t else 0 := by rfl

@[simp, grind =] theorem singleEntryMat_apply {N D : ℕ} (a : Fin N) (b : Fin D) (t : ℝ)
    (i : Fin N) (j : Fin D) :
    singleEntryMat a b t i j = if i = a ∧ j = b then t else 0 := by rfl

private theorem singleEntryMat_mul {N D K : ℕ} (a : Fin N) (b : Fin D) (t : ℝ)
    (W : Matrix (Fin D) (Fin K) ℝ) (i : Fin N) (j : Fin K) :
    (singleEntryMat a b t * W) i j = if i = a then t * W b j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i = a
  · subst hi
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hi]

private theorem singleEntryMat_qk_score {N D : ℕ} (a : Fin N) (b : Fin D) (t : ℝ)
    (wQ wK : Matrix (Fin D) (Fin D) ℝ) (i r : Fin N) :
    ((singleEntryMat a b t * wQ) * (singleEntryMat a b t * wK)ᵀ) i r =
      if i = a ∧ r = a then t ^ 2 * (wQ * wKᵀ) b b else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i = a
  · subst hi
    by_cases hr : r = i
    · subst hr
      simp only [Matrix.transpose_apply, singleEntryMat_mul, and_self, ↓reduceIte]
      calc ∑ k : Fin D, t * wQ b k * (t * wK b k)
          = t ^ 2 * ∑ k : Fin D, wQ b k * wK b k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = t ^ 2 * (wQ * wKᵀ) b b := by simp [Matrix.mul_apply]
    · simp only [Matrix.transpose_apply, singleEntryMat_mul, hr, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, and_false]
  · simp only [Matrix.transpose_apply, singleEntryMat_mul, hi, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, false_and]

private theorem card_causalMask_lt {N : ℕ} (a : Fin N) :
    (Finset.filter (fun k : Fin N ↦ k ≠ a) (NeuralNetwork.causalMask N a)).card = a.1 := by
  have hpart : Finset.filter (fun k : Fin N ↦ k ≠ a) (NeuralNetwork.causalMask N a) =
      Finset.univ.filter (fun k : Fin N ↦ k.1 < a.1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, NeuralNetwork.mem_causalMask_iff,
      ne_eq, Fin.ext_iff]
    omega
  rw [hpart, ← Fintype.card_coe]
  let e : {k : Fin N // k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < a.1)} ≃ Fin a.1 :=
    { toFun := fun k ↦ ⟨k.1.1, (Finset.mem_filter.mp k.2).2⟩
      invFun := fun m ↦ ⟨⟨m.1, Nat.lt_trans m.2 a.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

private theorem card_causalMask {N : ℕ} (i : Fin N) :
    (NeuralNetwork.causalMask N i).card = i.1 + 1 := by
  rw [← Fintype.card_coe]
  let e : {k : Fin N // k ∈ NeuralNetwork.causalMask N i} ≃ Fin (i.1 + 1) :=
    { toFun := fun k ↦ ⟨k.1.1, Nat.lt_succ_of_le (NeuralNetwork.mem_causalMask_iff.mp k.2)⟩
      invFun := fun m ↦ ⟨⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt i.isLt)⟩,
        NeuralNetwork.mem_causalMask_iff.mpr (Nat.lt_succ_iff.mp m.2)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- For rows `i < a`, causal softmax attention on `singleEntryMat a b t` assigns uniform weight
`1 / (i + 1)` across `k ≤ i`, giving the unweighted average of `(attn.B k j)` for `k ≤ i`. -/
theorem causalSoftmaxAttention_eval_singleEntryMat_lt {N D : ℕ}
    (attn : CausalSoftmaxAttention N D) (a : Fin N) (b : Fin D) (t : ℝ)
    {i : Fin N} (hi : i < a) (j : Fin D) :
    attn.eval (singleEntryMat a b t) i j =
      ((i.1 : ℝ) + 1)⁻¹ * ∑ k ∈ NeuralNetwork.causalMask N i, attn.B k j := by
  rw [CausalSoftmaxAttention.eval_apply]
  have hscore : (fun r : Fin N ↦
      ((singleEntryMat a b t * attn.wQ) * (singleEntryMat a b t * attn.wK)ᵀ) i r) =
      fun _ ↦ (0 : ℝ) := by
    ext r
    rw [singleEntryMat_qk_score]
    simp [hi.ne]
  rw [hscore]
  have hsoft : ∀ k ∈ NeuralNetwork.causalMask N i,
      (NeuralNetwork.causalMask N i).softmax (fun _ ↦ (0 : ℝ)) k =
        ((i.1 : ℝ) + 1)⁻¹ := by
    intro k _
    rw [Finset.softmax_const (NeuralNetwork.causalMask_nonempty i) 0 k, card_causalMask]
    push_cast; rfl
  have hsum : ∑ k ∈ NeuralNetwork.causalMask N i,
      (NeuralNetwork.causalMask N i).softmax (fun _ ↦ (0 : ℝ)) k *
        (singleEntryMat a b t * attn.wV + attn.B) k j =
      ∑ k ∈ NeuralNetwork.causalMask N i, ((i.1 : ℝ) + 1)⁻¹ * attn.B k j := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkne : k ≠ a := by
      have hk_le := NeuralNetwork.mem_causalMask_iff.mp hk
      exact Fin.ne_of_lt (lt_of_le_of_lt hk_le hi)
    rw [hsoft k hk, Matrix.add_apply, singleEntryMat_mul]
    simp [hkne]
  rw [hsum, ← Finset.mul_sum]

/-- At row `a`, causal softmax attention on `singleEntryMat a b t` has denominator
`exp(t^2 * (wQ * wKᵀ)_{b,b}) + a`, with weight `exp(...) / (exp(...) + a)` on column `a` and
`1 / (exp(...) + a)` on columns `k < a`. -/
theorem causalSoftmaxAttention_eval_singleEntryMat_self {N D : ℕ}
    (attn : CausalSoftmaxAttention N D) (a : Fin N) (b : Fin D) (t : ℝ) (j : Fin D) :
    attn.eval (singleEntryMat a b t) a j =
      (Real.exp (t ^ 2 * (attn.wQ * attn.wKᵀ) b b) * (t * attn.wV b j + attn.B a j) +
        ∑ k ∈ (NeuralNetwork.causalMask N a).filter (· ≠ a), attn.B k j) /
      (Real.exp (t ^ 2 * (attn.wQ * attn.wKᵀ) b b) + (a.1 : ℝ)) := by
  rw [CausalSoftmaxAttention.eval_apply]
  set C : ℝ := t ^ 2 * (attn.wQ * attn.wKᵀ) b b
  set S : Finset (Fin N) := NeuralNetwork.causalMask N a
  have ha_mem : a ∈ S := NeuralNetwork.self_mem_causalMask a
  have hden : ∑ r ∈ S, Real.exp (((singleEntryMat a b t * attn.wQ) *
      (singleEntryMat a b t * attn.wK)ᵀ) a r) = Real.exp C + (a.1 : ℝ) := by
    rw [← Finset.add_sum_erase S _ ha_mem]
    have hself :
        ((singleEntryMat a b t * attn.wQ) * (singleEntryMat a b t * attn.wK)ᵀ) a a = C := by
      rw [singleEntryMat_qk_score]
      simp [C]
    have hrest : ∑ r ∈ S.erase a, Real.exp (((singleEntryMat a b t * attn.wQ) *
        (singleEntryMat a b t * attn.wK)ᵀ) a r) = (a.1 : ℝ) := by
      have her : S.erase a = S.filter (· ≠ a) := by
        ext r; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [her]
      calc ∑ r ∈ S.filter (· ≠ a), Real.exp (((singleEntryMat a b t * attn.wQ) *
            (singleEntryMat a b t * attn.wK)ᵀ) a r)
          = ∑ _ ∈ S.filter (· ≠ a), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrne : r ≠ a := (Finset.mem_filter.mp hr).2
            rw [singleEntryMat_qk_score]
            simp [hrne]
        _ = (a.1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_causalMask_lt a]
    rw [hself, hrest]
  have hnum : ∑ k ∈ S, Real.exp (((singleEntryMat a b t * attn.wQ) *
      (singleEntryMat a b t * attn.wK)ᵀ) a k) * (singleEntryMat a b t * attn.wV + attn.B) k j =
      Real.exp C * (t * attn.wV b j + attn.B a j) +
        ∑ k ∈ S.filter (· ≠ a), attn.B k j := by
    rw [← Finset.add_sum_erase S _ ha_mem]
    have hself : Real.exp (((singleEntryMat a b t * attn.wQ) *
        (singleEntryMat a b t * attn.wK)ᵀ) a a) * (singleEntryMat a b t * attn.wV + attn.B) a j =
        Real.exp C * (t * attn.wV b j + attn.B a j) := by
      rw [singleEntryMat_qk_score, Matrix.add_apply, singleEntryMat_mul]
      simp [C]
    have her : S.erase a = S.filter (· ≠ a) := by
      ext r; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
    have hrest : ∑ k ∈ S.erase a, Real.exp (((singleEntryMat a b t * attn.wQ) *
        (singleEntryMat a b t * attn.wK)ᵀ) a k) * (singleEntryMat a b t * attn.wV + attn.B) k j =
        ∑ k ∈ S.filter (· ≠ a), attn.B k j := by
      rw [her]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ a := (Finset.mem_filter.mp hk).2
      rw [singleEntryMat_qk_score, Matrix.add_apply, singleEntryMat_mul]
      simp [hkne]
    rw [hself, hrest]
  have hsoft_sum : ∑ k ∈ S, S.softmax (fun r ↦ ((singleEntryMat a b t * attn.wQ) *
      (singleEntryMat a b t * attn.wK)ᵀ) a r) k * (singleEntryMat a b t * attn.wV + attn.B) k j =
      (∑ k ∈ S, Real.exp (((singleEntryMat a b t * attn.wQ) *
        (singleEntryMat a b t * attn.wK)ᵀ) a k) * (singleEntryMat a b t * attn.wV + attn.B) k j) /
      (∑ r ∈ S, Real.exp (((singleEntryMat a b t * attn.wQ) *
        (singleEntryMat a b t * attn.wK)ᵀ) a r)) := by
    simp_rw [Finset.softmax_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hsoft_sum, hnum, hden]

/-- If `attn : CausalSoftmaxAttention N D` agrees with `squarePrim` on all `singleEntryMat a b t`,
then `attn.B k j = 0` for all `k < a` and
`exp((wQ * wKᵀ)_{b,b} * t^2) * (t * wV_{b,b} + B_{a,b} - t^2) = a * t^2` for all `t : ℝ`. -/
theorem causalSoftmaxAttention_singleEntryMat_eq {N D : ℕ}
    (attn : CausalSoftmaxAttention N D) (a : Fin N) (b : Fin D)
    (heq : ∀ t : ℝ, attn.eval (singleEntryMat a b t) = squarePrim (singleEntryMat a b t)) :
    (∀ k : Fin N, k < a → ∀ j : Fin D, attn.B k j = 0) ∧
      ∀ t : ℝ, Real.exp ((attn.wQ * attn.wKᵀ) b b * t ^ 2) *
        (t * attn.wV b b + attn.B a b - t ^ 2) = (a.1 : ℝ) * t ^ 2 := by
  have hB_zero : ∀ m : ℕ, ∀ hm : m < a.1, ∀ j : Fin D,
      attn.B ⟨m, lt_trans hm a.isLt⟩ j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm j
      let i : Fin N := ⟨m, lt_trans hm a.isLt⟩
      have hia : i < a := hm
      have h0 : attn.eval (singleEntryMat a b 0) i j = 0 := by
        rw [heq 0, squarePrim_apply, singleEntryMat_apply]
        simp [hia.ne]
      rw [causalSoftmaxAttention_eval_singleEntryMat_lt attn a b 0 hia j] at h0
      have hinv : ((i.1 : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      have hsum0 : ∑ k ∈ NeuralNetwork.causalMask N i, attn.B k j = 0 :=
        (mul_eq_zero.mp h0).resolve_left hinv
      have hi_mem : i ∈ NeuralNetwork.causalMask N i := NeuralNetwork.self_mem_causalMask i
      rw [← Finset.add_sum_erase _ _ hi_mem] at hsum0
      have hrest : ∑ k ∈ (NeuralNetwork.causalMask N i).erase i, attn.B k j = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkne : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkle : k.1 ≤ i.1 := NeuralNetwork.mem_causalMask_iff.mp (Finset.mem_erase.mp hk).2
        have hklt : k.1 < m := Nat.lt_of_le_of_ne hkle (fun h ↦ hkne (Fin.ext h))
        exact ih k.1 hklt (lt_trans hklt hm) j
      rw [hrest, add_zero] at hsum0
      exact hsum0
  have hB_lt : ∀ k : Fin N, k < a → ∀ j : Fin D, attn.B k j = 0 :=
    fun k hk j ↦ hB_zero k.1 hk j
  refine ⟨hB_lt, fun t ↦ ?_⟩
  have hself : attn.eval (singleEntryMat a b t) a b = t ^ 2 := by
    rw [heq t, squarePrim_apply, singleEntryMat_apply]
    simp [sq]
  rw [causalSoftmaxAttention_eval_singleEntryMat_self attn a b t b] at hself
  have hsum_prev : ∑ k ∈ (NeuralNetwork.causalMask N a).filter (· ≠ a), attn.B k b = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_mem := Finset.mem_filter.mp hk
    have hkle : k.1 ≤ a.1 := NeuralNetwork.mem_causalMask_iff.mp hk_mem.1
    have hkne : k ≠ a := hk_mem.2
    exact hB_lt k (Nat.lt_of_le_of_ne hkle (fun h ↦ hkne (Fin.ext h))) b
  rw [hsum_prev, add_zero] at hself
  have hden_pos : 0 < Real.exp (t ^ 2 * (attn.wQ * attn.wKᵀ) b b) + (a.1 : ℝ) := by
    have hexp := Real.exp_pos (t ^ 2 * (attn.wQ * attn.wKᵀ) b b)
    have ha0 : (0 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_nonneg _
    linarith
  rw [div_eq_iff hden_pos.ne'] at hself
  rw [mul_comm ((attn.wQ * attn.wKᵀ) b b) (t ^ 2)]
  linarith

/-! ### 2. Impossibility Theorems for Squaring and Multiplication -/

/-- No single-layer single-headed causal softmax attention layer on `N × D` (`1 ≤ N`, `1 ≤ D`)
can exactly represent `squarePrim` for all inputs (`thm:softmax_attn_square_app`). -/
theorem causalSoftmaxAttention_ne_squarePrim {N D : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (attn : CausalSoftmaxAttention N D) :
    ∃ u : Matrix (Fin N) (Fin D) ℝ, attn.eval u ≠ squarePrim u := by
  by_contra h
  push Not at h
  let a : Fin N := ⟨0, hN⟩
  let b : Fin D := ⟨0, hD⟩
  have hfn := (causalSoftmaxAttention_singleEntryMat_eq attn a b fun t ↦ h _).2
  have h0 := hfn 0
  have h1 := hfn 1
  have hm1 := hfn (-1)
  simp only [a, CharP.cast_eq_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Real.exp_zero, one_mul, sub_zero] at h0
  simp only [a, CharP.cast_eq_zero, zero_mul, one_pow, mul_one, mul_eq_zero, Real.exp_ne_zero,
    false_or] at h1 hm1
  linarith

/-- Equivalent negation form of `causalSoftmaxAttention_ne_squarePrim`: no causal softmax
attention layer satisfies `∀ u, attn.eval u = squarePrim u`. -/
theorem causalSoftmaxAttention_not_forall_squarePrim {N D : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (attn : CausalSoftmaxAttention N D) :
    ¬ ∀ u : Matrix (Fin N) (Fin D) ℝ, attn.eval u = squarePrim u := by
  intro hall
  obtain ⟨u, hu⟩ := causalSoftmaxAttention_ne_squarePrim hN hD attn
  exact hu (hall u)

/-- General-row refutation of the exponential-rational identity for arbitrary `a : Fin N`,
matching the `t = 0, ±1` argument in `thm:softmax_attn_square_app`. -/
theorem not_forall_exp_sq_identity (a : ℕ) (A V B : ℝ) :
    ¬ ∀ t : ℝ, Real.exp (A * t ^ 2) * (t * V + B - t ^ 2) = (a : ℝ) * t ^ 2 := by
  intro h
  have h0 := h 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
    one_mul, sub_zero] at h0
  have h1 := h 1
  have hm1 := h (-1)
  simp only [one_pow, mul_one, neg_sq, neg_mul] at h1 hm1
  have hV : Real.exp A * V = 0 := by linarith
  have hV0 : V = 0 := (mul_eq_zero.mp hV).resolve_left (Real.exp_ne_zero A)
  rw [hV0, mul_zero, zero_add] at h1
  have hB0 : B = 0 := by linarith
  rw [hB0, zero_sub, mul_neg_one] at h1
  have hexp_pos : 0 < Real.exp A := Real.exp_pos A
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  linarith

/-- Single-layer single-headed causal softmax attention cannot exactly represent
`multiplyPrim 0 0 D` for all inputs (`cor:softmax-attn-cant-multiply`). -/
theorem causalSoftmaxAttention_not_forall_multiplyPrim {N D : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (attn : CausalSoftmaxAttention N D) :
    ∃ u : Matrix (Fin N) (Fin D) ℝ,
      attn.eval u ≠ multiplyPrim 0 0 D (Nat.zero_add D).le (Nat.zero_add D).le u := by
  obtain ⟨u, hu⟩ := causalSoftmaxAttention_ne_squarePrim hN hD attn
  exact ⟨u, by rwa [← squarePrim_eq_multiplyPrim u]⟩

/-- Output-projected single-layer single-headed causal softmax attention mapping `N × D` to
`N × dOut` via `attn.eval u * wOut + bOut`. -/
@[ext]
structure CausalSoftmaxAttentionProj (N D dOut : ℕ) where
  /-- Underlying single-head causal softmax attention layer. -/
  attn : CausalSoftmaxAttention N D
  /-- Output projection matrix `W_{out} ∈ ℝ^{D × dOut}`. -/
  wOut : Matrix (Fin D) (Fin dOut) ℝ
  /-- Output additive bias `b_{out} ∈ ℝ^{N × dOut}`. -/
  bOut : Matrix (Fin N) (Fin dOut) ℝ

/-- Evaluates an output-projected causal softmax attention layer. -/
noncomputable def CausalSoftmaxAttentionProj.eval {N D dOut : ℕ}
    (M : CausalSoftmaxAttentionProj N D dOut) (u : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin N) (Fin dOut) ℝ :=
  M.attn.eval u * M.wOut + M.bOut

theorem CausalSoftmaxAttentionProj.eval_def {N D dOut : ℕ}
    (M : CausalSoftmaxAttentionProj N D dOut) (u : Matrix (Fin N) (Fin D) ℝ) :
    M.eval u = M.attn.eval u * M.wOut + M.bOut := by rfl

@[simp, grind =] theorem CausalSoftmaxAttentionProj.eval_apply {N D dOut : ℕ}
    (M : CausalSoftmaxAttentionProj N D dOut) (u : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin N) (j : Fin dOut) :
    M.eval u i j = (M.attn.eval u * M.wOut) i j + M.bOut i j := by rfl

private theorem causalSoftmaxAttention_eval_row0 {N D : ℕ} (attn : CausalSoftmaxAttention N D)
    (hN : 1 ≤ N) (u : Matrix (Fin N) (Fin D) ℝ) (j : Fin D) :
    attn.eval u ⟨0, hN⟩ j = (u * attn.wV) ⟨0, hN⟩ j + attn.B ⟨0, hN⟩ j := by
  rw [CausalSoftmaxAttention.eval_apply]
  have hmask : NeuralNetwork.causalMask N ⟨0, hN⟩ = {⟨0, hN⟩} := by
    ext k
    simp only [NeuralNetwork.mem_causalMask_iff, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hmask, Finset.sum_singleton, Finset.softmax_singleton_self, one_mul, Matrix.add_apply]

/-- Even with an arbitrary linear output projection `W_{out} ∈ ℝ^{D × dOut}` and output bias,
single-layer single-headed causal softmax attention cannot exactly represent `multiplyPrim a b dOut`
for any valid `a, b` and `1 ≤ dOut` (`cor:softmax-attn-cant-multiply`). -/
theorem causalSoftmaxAttentionProj_ne_multiplyPrim {N D a b dOut : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ dOut) (ha : a + dOut ≤ D) (hb : b + dOut ≤ D)
    (M : CausalSoftmaxAttentionProj N D dOut) :
    ∃ u : Matrix (Fin N) (Fin D) ℝ, M.eval u ≠ multiplyPrim a b dOut ha hb u := by
  by_contra h
  push Not at h
  let r0 : Fin N := ⟨0, hN⟩
  let c0 : Fin dOut := ⟨0, hd⟩
  let ca : Fin D := ⟨a, by omega⟩
  let cb : Fin D := ⟨b, by omega⟩
  have heval_row0 : ∀ u : Matrix (Fin N) (Fin D) ℝ,
      M.eval u r0 c0 =
        (∑ k : Fin D, u r0 k * (M.attn.wV * M.wOut) k c0) +
          (∑ k : Fin D, M.attn.B r0 k * M.wOut k c0) + M.bOut r0 c0 := by
    intro u
    rw [CausalSoftmaxAttentionProj.eval_apply, Matrix.mul_apply]
    have hsum1 : ∑ k : Fin D, M.attn.eval u r0 k * M.wOut k c0 =
        ∑ k : Fin D, ((u * M.attn.wV) r0 k + M.attn.B r0 k) * M.wOut k c0 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [causalSoftmaxAttention_eval_row0 M.attn hN u k]
    rw [hsum1]
    simp_rw [add_mul, Finset.sum_add_distrib, Matrix.mul_apply]
    have hmul : (∑ x : Fin D, (∑ y : Fin D, u r0 y * M.attn.wV y x) * M.wOut x c0) =
        ∑ y : Fin D, u r0 y * ∑ j : Fin D, M.attn.wV y j * M.wOut j c0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum]
    rw [hmul]
  have h1 := congrArg (fun m ↦ m r0 c0) (h (singleEntryMat r0 ca 1 + singleEntryMat r0 cb 1))
  have h2 := congrArg (fun m ↦ m r0 c0) (h (singleEntryMat r0 ca 1))
  have h3 := congrArg (fun m ↦ m r0 c0) (h (singleEntryMat r0 cb 1))
  have h4 := congrArg (fun m ↦ m r0 c0) (h 0)
  have haff : M.eval (singleEntryMat r0 ca 1 + singleEntryMat r0 cb 1) r0 c0 -
      M.eval (singleEntryMat r0 ca 1) r0 c0 - M.eval (singleEntryMat r0 cb 1) r0 c0 +
      M.eval 0 r0 c0 = 0 := by
    rw [heval_row0, heval_row0, heval_row0, heval_row0]
    simp only [Matrix.add_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
    have hlin : ∑ k : Fin D, (singleEntryMat r0 ca 1 r0 k + singleEntryMat r0 cb 1 r0 k) *
          (M.attn.wV * M.wOut) k c0 =
        (∑ k : Fin D, singleEntryMat r0 ca 1 r0 k * (M.attn.wV * M.wOut) k c0) +
          ∑ k : Fin D, singleEntryMat r0 cb 1 r0 k * (M.attn.wV * M.wOut) k c0 := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hlin]
    ring
  rw [h1, h2, h3, h4] at haff
  simp only [multiplyPrim_apply, Matrix.add_apply, Matrix.zero_apply, singleEntryMat_apply,
    r0, c0, ca, cb, Nat.add_zero, true_and, ↓reduceIte, mul_zero] at haff
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte] at haff
    norm_num at haff
  · have hne1 : (⟨a, by omega⟩ : Fin D) ≠ ⟨b, by omega⟩ := by simp [Fin.ext_iff, hab]
    have hne2 : (⟨b, by omega⟩ : Fin D) ≠ ⟨a, by omega⟩ := hne1.symm
    simp only [hne1, hne2, ↓reduceIte, add_zero, zero_add, mul_one, mul_zero, sub_zero] at haff
    norm_num at haff

end Papers.arxiv_2503_12295
