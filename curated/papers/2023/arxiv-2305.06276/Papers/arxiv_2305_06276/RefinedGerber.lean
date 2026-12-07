/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot, Yi Liu, Olivier Rioul, Wei
   Cheng, Sylvain Guilley, "Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma
   for Min-Entropy", arXiv:2305.06276 (v1), https://arxiv.org/abs/2305.06276. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2305_06276.Majorization

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Refined Extension of Mrs. Gerber's Lemma: Counterexamples and Sharp Repairs

This module analyzes Appendix Lemma 6 (`convolution-lemma`) and Theorem 9 (`thm:refined-extension`)
of Béguinot, Liu, Rioul, Cheng, and Guilley (`arXiv:2305.06276v1`) under standard Lean axioms.

1. **Counterexamples**: As stated for general $2 \le k \le M - 2$, both Lemma 6 and Theorem 9 fail
   when $\mathcal{G}$ has a subgroup of order $k$ (e.g. $\{0, 2\} \le \mathbb{Z}_4$, $k = 2$), and
   Theorem 9 also fails at the uniform boundary $k = M$ for even $r \ge 2$.
2. **Sharp repairs**: Exact convolution equality for Lemma 6 holds on cosets of any subgroup
   $H \le \mathcal{G}$ of order $k + 1$ (in particular $H = \top$, i.e. $k = M - 1$), and
   unconditional majorization holds for $k = 1$ in every finite abelian group. Theorem 9 holds
   unconditionally for shares supported on cosets of a subgroup of order $k + 1$, hence
   unconditionally in the high-entropy regime $k = M - 1$ (both unconditioned and conditioned).
-/

public section

open scoped BigOperators ENNReal NNReal Pointwise
open Finset MeasureTheory

namespace Papers.arxiv_2305_06276

/-! ### Part 1: Explicit Counterexamples to Unrestricted Lemma 6 and Theorem 9 -/

section Counterexamples

private lemma zmod4_sum {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ x : ZMod 4, f x = f 0 + f 1 + f 2 + f 3 := by
  have hbij : ∑ x : ZMod 4, f x = ∑ i : Fin 4, f ((ZMod.finEquiv 4).symm i) :=
    (Equiv.sum_comp (ZMod.finEquiv 4).symm.toEquiv f).symm
  rw [hbij, Fin.sum_univ_four]; rfl

private noncomputable def ceWeights : ZMod 4 → ℝ≥0∞
  | (0 : ZMod 4) => ENNReal.ofReal (9 / 20)
  | (1 : ZMod 4) => ENNReal.ofReal (1 / 10)
  | (2 : ZMod 4) => ENNReal.ofReal (9 / 20)
  | (3 : ZMod 4) => 0

private lemma ceWeights_sum : ∑ x : ZMod 4, ceWeights x = 1 := by
  rw [zmod4_sum]; simp only [ceWeights, add_zero]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private noncomputable def cePmf : PMF (ZMod 4) := PMF.ofFintype ceWeights ceWeights_sum

private lemma cePmf_vals :
    (cePmf 0).toReal = 9 / 20 ∧ (cePmf 1).toReal = 1 / 10 ∧
    (cePmf 2).toReal = 9 / 20 ∧ (cePmf 3).toReal = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cePmf, ceWeights] <;> norm_num

private lemma cePmf_maxProb : maxProb cePmf = 9 / 20 := by
  obtain ⟨h0, h1, h2, h3⟩ := cePmf_vals
  refine le_antisymm ?_ (h0 ▸ le_maxProb cePmf 0)
  rw [maxProb_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
  rcases hx with rfl | rfl | rfl | rfl <;> linarith

private lemma zmod4_conv_cePmf (q : PMF (ZMod 4)) :
    (pmfConv q cePmf 0).toReal =
      (q 0).toReal * (9 / 20) + (q 2).toReal * (9 / 20) + (q 3).toReal * (1 / 10) ∧
    (pmfConv q cePmf 1).toReal =
      (q 1).toReal * (9 / 20) + (q 3).toReal * (9 / 20) + (q 0).toReal * (1 / 10) ∧
    (pmfConv q cePmf 2).toReal =
      (q 2).toReal * (9 / 20) + (q 0).toReal * (9 / 20) + (q 1).toReal * (1 / 10) ∧
    (pmfConv q cePmf 3).toReal =
      (q 3).toReal * (9 / 20) + (q 1).toReal * (9 / 20) + (q 2).toReal * (1 / 10) := by
  obtain ⟨h0, h1, h2, h3⟩ := cePmf_vals
  have hneg : -(1 : ZMod 4) = 3 ∧ -(2 : ZMod 4) = 2 ∧ -(3 : ZMod 4) = 1 := by decide
  have ha : ((1 : ZMod 4) + 1 = 2 ∧ (1 : ZMod 4) + 2 = 3 ∧ (1 : ZMod 4) + 3 = 0) ∧
      ((2 : ZMod 4) + 1 = 3 ∧ (2 : ZMod 4) + 2 = 0 ∧ (2 : ZMod 4) + 3 = 1) ∧
      ((3 : ZMod 4) + 1 = 0 ∧ (3 : ZMod 4) + 2 = 1 ∧ (3 : ZMod 4) + 3 = 2) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [pmfConv_toReal, zmod4_sum] <;>
    simp only [zero_add, add_zero, neg_zero, hneg.1, hneg.2.1, hneg.2.2,
      ha.1.1, ha.1.2.1, ha.1.2.2, ha.2.1.1, ha.2.1.2.1, ha.2.1.2.2,
      ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, h0, h1, h2, h3] <;> ring

private lemma cePmf_conv_vals :
    let w2 := pmfConv cePmf cePmf
    let w3 := pmfConv w2 cePmf
    ((w2 0).toReal = 81 / 200 ∧ (w2 2).toReal = 83 / 200) ∧
    (w3 0).toReal = 189 / 500 ∧ (pmfConv w3 cePmf 0).toReal = 7049 / 20000 := by
  obtain ⟨_, _, _, _⟩ := cePmf_vals
  obtain ⟨_, _, _, _⟩ := zmod4_conv_cePmf cePmf
  obtain ⟨_, _, _, _⟩ := zmod4_conv_cePmf (pmfConv cePmf cePmf)
  have := (zmod4_conv_cePmf (pmfConv (pmfConv cePmf cePmf) cePmf)).1
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma floor_inv_9_20 : ⌊((9 / 20 : ℝ)⁻¹)⌋₊ = 2 := by
  rw [Nat.floor_eq_iff (by norm_num)]; norm_num

private def zmod4ExtremalEquiv : Fin (Fintype.card (ZMod 4)) ≃ ZMod 4 :=
  (Equiv.swap (1 : Fin 4) (2 : Fin 4)).trans (ZMod.finEquiv 4).symm.toEquiv

/-- **Counterexample to unrestricted Lemma 6**: On $\mathbb{Z}_4$, the extremal PMF
$(9/20, 1/10, 9/20, 0)$ (a permutation of $(p, p, 1 - 2p, 0)$ with $p = 9/20$ and $k = 2$)
has self-convolution $(81/200, 9/100, 83/200, 9/100)$, whose top-2 mass $82/100$ strictly exceeds
the top-2 mass $283/400$ of $(r, r, 1 - 2r, 0)$ with $r = 2p - 3p^2 = 117/400$. -/
theorem lemma6_convolution_counterexample :
    ∃ (p₀ : PMF (ZMod 4)) (p : ℝ) (k : ℕ) (e : Fin (Fintype.card (ZMod 4)) ≃ ZMod 4),
      p = maxProb p₀ ∧ k = ⌊p⁻¹⌋₊ ∧ k = 2 ∧
      (∀ i, pmfToVec e p₀ i = extremalPmfVec (Fintype.card (ZMod 4)) p k i) ∧
      ¬ TauCeti.MajorizedBy (pmfToVec e (pmfConv p₀ p₀))
          (extremalPmfVec (Fintype.card (ZMod 4)) (p + p - ((k : ℝ) + 1) * p * p) k) := by
  have he : zmod4ExtremalEquiv 0 = 0 ∧ zmod4ExtremalEquiv 1 = 2 ∧
      zmod4ExtremalEquiv 2 = 1 ∧ zmod4ExtremalEquiv 3 = 3 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨p0, p1, p2, p3⟩ := cePmf_vals; obtain ⟨⟨c0, c2⟩, _, _⟩ := cePmf_conv_vals
  refine ⟨cePmf, 9 / 20, 2, zmod4ExtremalEquiv, cePmf_maxProb.symm, floor_inv_9_20.symm, rfl,
    fun i ↦ ?_, fun hmaj ↦ ?_⟩
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp only [pmfToVec_apply, he.1, he.2.1, he.2.2.1, he.2.2.2, p0, p1, p2, p3,
        extremalPmfVec_apply] <;> norm_num
  · set r : ℝ := (9 / 20 : ℝ) + 9 / 20 - ((2 : ℕ) + 1 : ℝ) * (9 / 20) * (9 / 20)
    have hr : r = 117 / 400 := by norm_num [r]
    set α : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 1 else 0
    have hα : Antitone α := fun i j hij ↦ by
      have : i.val ≤ j.val := hij; simp only [α]; split_ifs <;> first | omega | norm_num
    have hle : ∑ i : Fin 4, α i * TauCeti.decSort
          (pmfToVec zmod4ExtremalEquiv (pmfConv cePmf cePmf)) i ≤
        ∑ i : Fin 4, α i * TauCeti.decSort (extremalPmfVec 4 r 2) i :=
      sum_mul_decSort_le_of_majorizedBy hα hmaj
    have h1 := sum_mul_le_sum_decSort_mul_decSort α
      (pmfToVec zmod4ExtremalEquiv (pmfConv cePmf cePmf))
    rw [TauCeti.decSort_eq_self_of_antitone hα] at h1
    have hsum : ∑ i : Fin 4, α i * pmfToVec zmod4ExtremalEquiv (pmfConv cePmf cePmf) i =
        82 / 100 := by
      simp_rw [show ∀ i : Fin 4, pmfToVec zmod4ExtremalEquiv (pmfConv cePmf cePmf) i =
        (pmfConv cePmf cePmf (zmod4ExtremalEquiv i)).toReal from fun i ↦
          pmfToVec_apply zmod4ExtremalEquiv (pmfConv cePmf cePmf) (i : Fin (Fintype.card (ZMod 4)))]
      rw [Fin.sum_univ_four]
      have h3 : ¬ (3 : Fin 4).val < 2 := by decide
      simp only [α, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, h3, ↓reduceIte,
        one_mul, zero_mul, add_zero]
      change (pmfConv cePmf cePmf 0).toReal + (pmfConv cePmf cePmf 2).toReal = 82 / 100
      rw [c0, c2]; norm_num
    let w : Fin 4 → ℝ := fun i ↦
      if i.val = 0 then 83 / 200 else if i.val ≤ 2 then 117 / 400 else 0
    have hw_anti : Antitone w := fun i j hij ↦ by
      have : i.val ≤ j.val := hij; simp only [w]; split_ifs <;> first | omega | norm_num
    have hw_eq : extremalPmfVec 4 r 2 ∘ Equiv.swap (0 : Fin 4) 2 = w := by
      funext i; have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp [Function.comp_apply, Equiv.swap_apply_def, extremalPmfVec_apply, w, hr]; norm_num
    have hrhs : ∑ i : Fin 4, α i * TauCeti.decSort (extremalPmfVec 4 r 2) i = 283 / 400 := by
      rw [← TauCeti.decSort_comp_perm (extremalPmfVec 4 r 2) (Equiv.swap (0 : Fin 4) 2),
        hw_eq, TauCeti.decSort_eq_self_of_antitone hw_anti, Fin.sum_univ_four]
      simp only [α, w]; norm_num
    rw [hsum] at h1; rw [hrhs] at hle; exact absurd (h1.trans hle) (by norm_num)

/-- **Counterexample to unrestricted Theorem 9 (even $r = 2$)**: Three i.i.d. copies of `cePmf`
on $\mathbb{Z}_4$ satisfy all hypotheses of Theorem 9 with $k = 2$, $r = 2$, $p_i = 9/20$, yet
$\mathbb{P}(X_0 + X_1 + X_2 = 0) = 189/500 > 8343/24000$, strictly violating Theorem 9. -/
theorem thm9_refined_extension_counterexample_even :
    ∃ (ps : Fin 3 → PMF (ZMod 4)) (p : Fin 3 → ℝ) (k : ℕ),
      (∀ i, p i = Real.exp (-minEntropy (ps i))) ∧
      Monotone p ∧ k = ⌊(p 0)⁻¹⌋₊ ∧ k = 2 ∧ (∀ i, p i ≤ (k : ℝ)⁻¹) ∧
      (pmfConvFin ps 0).toReal = 189 / 500 ∧ refinedBoundVal k 2 p = 8343 / 24000 ∧
      minEntropy (pmfConvFin ps) < -Real.log (refinedBoundVal k 2 p) := by
  have hval : refinedBoundVal 2 2 (fun _ : Fin 3 ↦ (9 / 20 : ℝ)) = 8343 / 24000 := by
    rw [refinedBoundVal_def]; simp only [even_two, ↓reduceIte]; norm_num
  have h3 : (pmfConvFin (fun _ : Fin 3 ↦ cePmf) 0).toReal = 189 / 500 := by
    simpa only [pmfConvFin_succ, pmfConvFin_zero] using cePmf_conv_vals.2.1
  refine ⟨fun _ ↦ cePmf, fun _ ↦ 9 / 20, 2, fun _ ↦ by rw [exp_neg_minEntropy, cePmf_maxProb],
    monotone_const, floor_inv_9_20.symm, rfl, fun _ ↦ by norm_num, h3, hval, ?_⟩
  rw [minEntropy_def, hval, neg_lt_neg_iff]
  exact Real.log_lt_log (by norm_num) <|
    lt_of_lt_of_le (by norm_num) (h3 ▸ le_maxProb (pmfConvFin (fun _ : Fin 3 ↦ cePmf)) 0)

/-- **Counterexample to unrestricted Theorem 9 (odd $r = 3$)**: Four i.i.d. copies of `cePmf`
on $\mathbb{Z}_4$ satisfy all hypotheses of Theorem 9 with $k = 2$, $r = 3$, $p_i = 9/20$, yet
$\mathbb{P}(X_0 + X_1 + X_2 + X_3 = 0) = 7049/20000 > 27467/80000$, strictly violating Theorem 9. -/
theorem thm9_refined_extension_counterexample_odd :
    ∃ (ps : Fin 4 → PMF (ZMod 4)) (p : Fin 4 → ℝ) (k : ℕ),
      (∀ i, p i = Real.exp (-minEntropy (ps i))) ∧
      Monotone p ∧ k = ⌊(p 0)⁻¹⌋₊ ∧ k = 2 ∧ (∀ i, p i ≤ (k : ℝ)⁻¹) ∧
      (pmfConvFin ps 0).toReal = 7049 / 20000 ∧ refinedBoundVal k 3 p = 27467 / 80000 ∧
      minEntropy (pmfConvFin ps) < -Real.log (refinedBoundVal k 3 p) := by
  have hnot : ¬ Even (3 : ℕ) := by decide
  have hval : refinedBoundVal 2 3 (fun _ : Fin 4 ↦ (9 / 20 : ℝ)) = 27467 / 80000 := by
    rw [refinedBoundVal_def]; simp only [hnot, ↓reduceIte]; norm_num
  have h4 : (pmfConvFin (fun _ : Fin 4 ↦ cePmf) 0).toReal = 7049 / 20000 := by
    simpa only [pmfConvFin_succ, pmfConvFin_zero] using cePmf_conv_vals.2.2
  refine ⟨fun _ ↦ cePmf, fun _ ↦ 9 / 20, 2, fun _ ↦ by rw [exp_neg_minEntropy, cePmf_maxProb],
    monotone_const, floor_inv_9_20.symm, rfl, fun _ ↦ by norm_num, h4, hval, ?_⟩
  rw [minEntropy_def, hval, neg_lt_neg_iff]
  exact Real.log_lt_log (by norm_num) <|
    lt_of_lt_of_le (by norm_num) (h4 ▸ le_maxProb (pmfConvFin (fun _ : Fin 4 ↦ cePmf)) 0)

/-- **Counterexample to unrestricted Theorem 9 at the uniform boundary ($k = M = 2$, $r = 2$)**:
Three i.i.d. uniform shares on $\mathbb{Z}_2$ have $p_i = 1/2$, $k = \lfloor 2 \rfloor = 2$, and
$\max_x \mathbb{P}(X = x) = 1/2 > 3/8 = \frac{1}{3} + \frac{1}{3}(3/2 - 1)^3$. -/
theorem thm9_refined_extension_counterexample_uniform :
    ∃ (ps : Fin 3 → PMF (ZMod 2)) (p : Fin 3 → ℝ) (k : ℕ),
      (∀ i, p i = Real.exp (-minEntropy (ps i))) ∧
      Monotone p ∧ k = ⌊(p 0)⁻¹⌋₊ ∧ k = 2 ∧ (∀ i, p i ≤ (k : ℝ)⁻¹) ∧
      maxProb (pmfConvFin ps) = 1 / 2 ∧ refinedBoundVal k 2 p = 3 / 8 ∧
      minEntropy (pmfConvFin ps) < -Real.log (refinedBoundVal k 2 p) := by
  let u : PMF (ZMod 2) := PMF.ofFintype (fun _ ↦ (2 : ℝ≥0∞)⁻¹) <| by
    rw [Finset.sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hu_apply : ∀ x : ZMod 2, (u x).toReal = 1 / 2 := fun _ ↦ by simp [u]
  have hu_max : maxProb u = 1 / 2 := le_antisymm
    (by rw [maxProb_def]; exact Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ (hu_apply x).le)
    (hu_apply 0 ▸ le_maxProb u 0)
  have hconv_u : ∀ q : PMF (ZMod 2), pmfConv q u = u := fun q ↦ by
    ext z; rw [pmfConv_apply]; simp only [u, PMF.ofFintype_apply, ← Finset.sum_mul]
    rw [Fintype.sum_equiv (Equiv.addLeft z) (fun i ↦ q (z + i)) (fun y ↦ q y) (fun _ ↦ rfl),
      show ∑ y : ZMod 2, q y = 1 from by have h := q.tsum_coe; rwa [tsum_fintype] at h, one_mul]
  have hps_conv : pmfConvFin (fun _ : Fin 3 ↦ u) = u := by
    simp only [pmfConvFin_succ, pmfConvFin_zero, hconv_u]
  have hrb : refinedBoundVal 2 2 (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) = 3 / 8 := by
    rw [refinedBoundVal_def]; simp only [even_two, ↓reduceIte]; norm_num
  refine ⟨fun _ ↦ u, fun _ ↦ 1 / 2, 2, fun _ ↦ by rw [exp_neg_minEntropy, hu_max],
    monotone_const, by symm; rw [Nat.floor_eq_iff (by norm_num)]; norm_num, rfl,
    fun _ ↦ by norm_num, by rw [hps_conv, hu_max], hrb, ?_⟩
  rw [minEntropy_def, hps_conv, hu_max, hrb, neg_lt_neg_iff]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end Counterexamples

/-! ### Part 2: Sharp Repairs for Lemma 6 (Subgroup Coset, High-Entropy, and $k = 1$) -/

section Lemma6Repairs

private lemma pmfConv_toReal_sub {G : Type*} [AddCommGroup G] [Fintype G] (P Q : PMF G) (z : G) :
    (pmfConv P Q z).toReal = ∑ x : G, (P x).toReal * (Q (z - x)).toReal := by
  rw [pmfConv_toReal]; refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun i ↦ ?_
  change (P (z + i)).toReal * (Q (-i)).toReal = (P (z + i)).toReal * (Q (z - (z + i))).toReal
  congr 3; abel

private lemma mem_vadd_subgroup_iff {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    {a u x : G} (hu : u ∈ a +ᵥ (H : Set G)) : x ∈ a +ᵥ (H : Set G) ↔ x - u ∈ H := by
  obtain ⟨h₀, hh₀, rfl⟩ := Set.mem_vadd_set.mp hu
  refine ⟨fun ⟨h, hh, he⟩ ↦ ?_, fun hm ↦ Set.mem_vadd_set.mpr
    ⟨(x - (a +ᵥ h₀)) + h₀, H.add_mem hm hh₀, by simp only [vadd_eq_add]; abel⟩⟩
  rw [← he]
  have heq : (a +ᵥ h) - (a +ᵥ h₀) = h - h₀ := by simp only [vadd_eq_add]; abel
  rw [heq]; exact H.sub_mem hh hh₀

private lemma sum_coset_bij {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype H] {a u : G} (hu : u ∈ a +ᵥ (H : Set G))
    (f : G → ℝ) (hf : ∀ x : G, x ∉ a +ᵥ (H : Set G) → f x = 0) :
    ∑ x : G, f x = ∑ h : H, f (u + h.val) := by
  classical
  have hsub : ∑ x ∈ Finset.univ.filter (fun x : G ↦ x ∈ a +ᵥ (H : Set G)), f x = ∑ x : G, f x :=
    Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ hf x (by simpa using hx)
  rw [← hsub]
  exact (Finset.sum_bij (fun (h : H) _ ↦ u + h.val)
    (fun h _ ↦ mem_filter.mpr ⟨mem_univ _, (mem_vadd_subgroup_iff H hu).mpr (by simp [h.property])⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (add_left_cancel heq))
    (fun x hx ↦ ⟨⟨x - u, (mem_vadd_subgroup_iff H hu).mp (mem_filter.mp hx).2⟩, mem_univ _,
      by dsimp only; abel⟩) (fun _ _ ↦ rfl)).symm

private lemma nat_card_top_eq {G : Type*} [AddCommGroup G] [Fintype G] :
    Nat.card (⊤ : AddSubgroup G) = (Fintype.card G - 1) + 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype Finset.univ (fun _ ↦ by simp), card_univ]
  exact (Nat.sub_add_cancel Fintype.card_pos).symm

/-- **Exact Lemma 6 on a Subgroup Coset**: If $H \le G$ has cardinality $k + 1$ and $P, Q$ have
extremal peaked shapes $(p, \ldots, p, 1 - kp)$ on cosets $a + H$ and $b + H$ with distinguished
elements $u \in a + H$ and $v \in b + H$, then $P * Q$ has the exact extremal shape
$(r, \ldots, r, 1 - kr)$ on $(a + b) + H$ with distinguished element $u + v$ and
$r = p + q - (k + 1) p q$. -/
theorem lemma6_convolution_subgroup_coset_eq {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) {k : ℕ} (hH : Nat.card H = k + 1)
    {a b u v : G} (hu : u ∈ a +ᵥ (H : Set G)) (hv : v ∈ b +ᵥ (H : Set G))
    {P Q : PMF G} {p q : ℝ}
    (hPu : (P u).toReal = 1 - (k : ℝ) * p)
    (hPin : ∀ x ∈ a +ᵥ (H : Set G), x ≠ u → (P x).toReal = p)
    (hPout : ∀ x, x ∉ a +ᵥ (H : Set G) → (P x).toReal = 0)
    (hQv : (Q v).toReal = 1 - (k : ℝ) * q)
    (hQin : ∀ y ∈ b +ᵥ (H : Set G), y ≠ v → (Q y).toReal = q)
    (hQout : ∀ y, y ∉ b +ᵥ (H : Set G) → (Q y).toReal = 0) :
    let r : ℝ := p + q - ((k : ℝ) + 1) * p * q
    (pmfConv P Q (u + v)).toReal = 1 - (k : ℝ) * r ∧
    (∀ z ∈ (a + b) +ᵥ (H : Set G), z ≠ u + v → (pmfConv P Q z).toReal = r) ∧
    (∀ z, z ∉ (a + b) +ᵥ (H : Set G) → (pmfConv P Q z).toReal = 0) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hHcard : Fintype.card H = k + 1 := by rwa [Nat.card_eq_fintype_card] at hH
  have huv : u + v ∈ (a + b) +ᵥ (H : Set G) := by
    obtain ⟨h₁, hh₁, rfl⟩ := Set.mem_vadd_set.mp hu; obtain ⟨h₂, hh₂, rfl⟩ := Set.mem_vadd_set.mp hv
    exact Set.mem_vadd_set.mpr ⟨h₁ + h₂, H.add_mem hh₁ hh₂, by simp only [vadd_eq_add]; abel⟩
  have hrest_conv : ∀ z : G, (pmfConv P Q z).toReal =
      ∑ h : H, (P (u + h.val)).toReal * (Q (z - (u + h.val))).toReal := fun z ↦ by
    rw [pmfConv_toReal_sub]; exact sum_coset_bij H hu _ fun x hx ↦ by rw [hPout x hx, zero_mul]
  have hPv : ∀ h : H, (P (u + h.val)).toReal = if h = 0 then 1 - (k : ℝ) * p else p := fun h ↦ by
    by_cases hh : h = 0
    · subst hh; simp [hPu]
    · rw [ite_eq_right_iff.mpr fun h0 ↦ (hh h0).elim]
      exact hPin _ ((mem_vadd_subgroup_iff H hu).mpr (by simp [h.property])) fun heq ↦
        hh (Subtype.ext (add_left_cancel (heq.trans (add_zero u).symm)))
  have hQv' : ∀ {z : G} (h₀ : H), h₀.val = z - (u + v) →
      ∀ h : H, (Q (z - (u + h.val))).toReal = if h = h₀ then 1 - (k : ℝ) * q else q := by
    intro z h₀ hh₀ h; by_cases hh : h = h₀
    · subst hh; simp only [↓reduceIte]
      rw [show z - (u + h.val) = v from by rw [hh₀]; abel, hQv]
    · rw [ite_eq_right_iff.mpr fun h1 ↦ (hh h1).elim]
      exact hQin _ ((mem_vadd_subgroup_iff H hv).mpr (by
        rw [show z - (u + h.val) - v = h₀.val - h.val from by rw [hh₀]; abel]
        exact H.sub_mem h₀.property h.property)) fun hv' ↦ hh (Subtype.ext (by
          rw [hh₀]; calc h.val = (u + h.val) - u := by abel
            _ = (z - v) - u := by rw [← hv']; abel
            _ = z - (u + v) := by abel))
  refine ⟨?_, ?_, ?_⟩
  · rw [hrest_conv (u + v)]; simp_rw [hPv, hQv' (z := u + v) (0 : H) (by simp)]
    rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (0 : H)),
      Finset.sum_congr (g := fun _ ↦ p * q) rfl (fun h hh ↦ by simp [(mem_erase.mp hh).1]),
      Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), card_univ, hHcard,
      Nat.add_sub_cancel, nsmul_eq_mul]; simp only [↓reduceIte]; ring
  · intro z hz_mem hz_ne; rw [hrest_conv z]
    set h₀ : H := ⟨z - (u + v), (mem_vadd_subgroup_iff H huv).mp hz_mem⟩
    have hh₀ : h₀ ≠ 0 := fun h ↦ hz_ne (sub_eq_zero.mp (congrArg Subtype.val h))
    have hk1 : 1 ≤ k := by have := Fintype.one_lt_card_iff.mpr ⟨0, h₀, hh₀.symm⟩; omega
    have hh₀_mem : h₀ ∈ Finset.univ.erase (0 : H) := mem_erase.mpr ⟨hh₀, mem_univ _⟩
    simp_rw [hPv, hQv' h₀ rfl]
    rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (0 : H)),
      ← Finset.add_sum_erase (Finset.univ.erase (0 : H)) _ hh₀_mem,
      Finset.sum_congr (g := fun _ ↦ p * q) rfl (fun h hh ↦ by
        simp [(mem_erase.mp (mem_erase.mp hh).2).1, (mem_erase.mp hh).1]),
      Finset.sum_const, Finset.card_erase_of_mem hh₀_mem, Finset.card_erase_of_mem (mem_univ _),
      card_univ, hHcard, Nat.add_sub_cancel, nsmul_eq_mul,
      show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 from by rw [Nat.cast_sub hk1, Nat.cast_one]]
    simp only [↓reduceIte, hh₀.symm, hh₀]; ring
  · intro z hz_out; rw [pmfConv_toReal_sub]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ a +ᵥ (H : Set G)
    · rw [hQout (z - x) fun hmem ↦ hz_out <| (mem_vadd_subgroup_iff H huv).mpr (by
        rw [show z - (u + v) = (x - u) + ((z - x) - v) from by abel]
        exact H.add_mem ((mem_vadd_subgroup_iff H hu).mp hx)
          ((mem_vadd_subgroup_iff H hv).mp hmem)), mul_zero]
    · rw [hPout x hx, zero_mul]

/-- **Exact Lemma 6 in the High-Entropy Regime ($k = M - 1$)**: Taking $H = \top$ in
`lemma6_convolution_subgroup_coset_eq` gives the exact convolution formula for high-entropy
extremal PMFs on any finite abelian group. -/
theorem lemma6_convolution_highEntropy_eq {G : Type*} [AddCommGroup G] [Fintype G]
    {u v : G} {P Q : PMF G} {p q : ℝ}
    (hPu : (P u).toReal = 1 - ((Fintype.card G - 1 : ℕ) : ℝ) * p)
    (hPne : ∀ x : G, x ≠ u → (P x).toReal = p)
    (hQv : (Q v).toReal = 1 - ((Fintype.card G - 1 : ℕ) : ℝ) * q)
    (hQne : ∀ y : G, y ≠ v → (Q y).toReal = q) :
    let k : ℕ := Fintype.card G - 1
    let r : ℝ := p + q - ((k : ℝ) + 1) * p * q
    (pmfConv P Q (u + v)).toReal = 1 - (k : ℝ) * r ∧
    (∀ z : G, z ≠ u + v → (pmfConv P Q z).toReal = r) := by
  have htop : ∀ x : G, x ∈ (0 : G) +ᵥ ((⊤ : AddSubgroup G) : Set G) := fun x ↦
    Set.mem_vadd_set.mpr ⟨x, trivial, by simp⟩
  have h := lemma6_convolution_subgroup_coset_eq (⊤ : AddSubgroup G) nat_card_top_eq
    (a := 0) (b := 0) (htop u) (htop v) hPu (fun x _ hx ↦ hPne x hx)
    (fun x hx ↦ (hx (htop x)).elim) hQv (fun y _ hy ↦ hQne y hy) (fun y hy ↦ (hy (htop y)).elim)
  exact ⟨h.1, fun z hz ↦ h.2.1 z (by simp) hz⟩

private lemma decSort_extremalPmfVec_one {M : ℕ} (hM : 2 ≤ M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ i : Fin M, TauCeti.decSort (extremalPmfVec M p 1) i =
      if i.val = 0 then max p (1 - p) else if i.val = 1 then min p (1 - p) else 0 := by
  let w : Fin M → ℝ := fun i ↦
    if i.val = 0 then max p (1 - p) else if i.val = 1 then min p (1 - p) else 0
  have hw_anti : Antitone w := fun i j hij ↦ by
    have : i.val ≤ j.val := hij; simp only [w]
    split_ifs <;> first | omega | exact le_rfl | exact min_le_max |
      exact le_min hp0 (by linarith) | exact le_max_of_le_left hp0
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin M), extremalPmfVec M p 1 ∘ σ = w := by
    by_cases hle : 1 - p ≤ p
    · refine ⟨Equiv.refl _, funext fun i ↦ ?_⟩
      simp only [Equiv.refl_apply, Function.comp_apply, extremalPmfVec_apply, w, Nat.cast_one,
        one_mul, max_eq_left hle, min_eq_right hle]; split_ifs <;> first | rfl | omega
    · push Not at hle
      refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, funext fun i ↦ ?_⟩
      simp only [Function.comp_apply, extremalPmfVec_apply, w, Nat.cast_one, one_mul,
        max_eq_right hle.le, min_eq_left hle.le, Equiv.swap_apply_def]
      split_ifs with h0 h1 <;> simp_all [Fin.ext_iff]
  intro i
  rw [← TauCeti.decSort_comp_perm (extremalPmfVec M p 1) σ, hσ,
    TauCeti.decSort_eq_self_of_antitone hw_anti]

private lemma sum_eq_two_terms {M : ℕ} (hM : 2 ≤ M) (s : Finset (Fin M)) (f : Fin M → ℝ)
    (h0 : ⟨0, by omega⟩ ∈ s) (h1 : ⟨1, by omega⟩ ∈ s)
    (hf : ∀ i ∈ s, i.val ≠ 0 → i.val ≠ 1 → f i = 0) :
    ∑ i ∈ s, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let z0 : Fin M := ⟨0, by omega⟩; let z1 : Fin M := ⟨1, by omega⟩
  have hz1 : z1 ∈ s.erase z0 := mem_erase.mpr ⟨by simp [z0, z1, Fin.ext_iff], h1⟩
  rw [← Finset.add_sum_erase s f h0, ← Finset.add_sum_erase (s.erase z0) f hz1,
    Finset.sum_eq_zero fun i hi ↦ hf i (mem_of_mem_erase (mem_of_mem_erase hi))
      (fun h ↦ (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext h))
      (fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)), add_zero]

/-- **Unconditional Lemma 6 for $k = 1$**: In any finite abelian group $G$ with $|G| \ge 2$,
the convolution of two two-point PMFs $(p, 1 - p, 0, \ldots, 0)$ and $(q, 1 - q, 0, \ldots, 0)$
(up to permutation) is always majorized by $(r, 1 - r, 0, \ldots, 0)$ with $r = p + q - 2pq$. -/
theorem lemma6_convolution_k_eq_one {G : Type*} [AddCommGroup G] [Fintype G]
    (hM : 2 ≤ Fintype.card G) (e : Fin (Fintype.card G) ≃ G)
    {P Q : PMF G} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {σP σQ : Equiv.Perm (Fin (Fintype.card G))}
    (hP : pmfToVec e P = extremalPmfVec (Fintype.card G) p 1 ∘ σP)
    (hQ : pmfToVec e Q = extremalPmfVec (Fintype.card G) q 1 ∘ σQ) :
    TauCeti.MajorizedBy (pmfToVec e (pmfConv P Q))
      (extremalPmfVec (Fintype.card G) (p + q - 2 * p * q) 1) := by
  set r : ℝ := p + q - 2 * p * q
  have hr0 : 0 ≤ r := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  have hprod : max p (1 - p) * max q (1 - q) + min p (1 - p) * min q (1 - q) = max r (1 - r) := by
    rcases le_total (1 - p) p with hp | hp <;> rcases le_total (1 - q) q with hq | hq <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hp, hq]
    · rw [max_eq_right (by nlinarith)]; ring
    · rw [max_eq_left (by nlinarith)]; ring
    · rw [max_eq_left (by nlinarith)]; ring
    · rw [max_eq_right (by nlinarith)]; ring
  have hmax_le : maxProb (pmfConv P Q) ≤ max r (1 - r) := by
    rw [maxProb_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun z _ ↦ ?_
    have hle := pmfConv_toReal_le_sum_decSort e P Q z
    rw [hP, hQ, TauCeti.decSort_comp_perm, TauCeti.decSort_comp_perm,
      sum_eq_two_terms hM Finset.univ _ (mem_univ _) (mem_univ _) (fun i _ h0 h1 ↦ by
        rw [decSort_extremalPmfVec_one hM hp0 hp1 i]; simp [h0, h1]),
      decSort_extremalPmfVec_one hM hp0 hp1 ⟨0, by omega⟩,
      decSort_extremalPmfVec_one hM hq0 hq1 ⟨0, by omega⟩,
      decSort_extremalPmfVec_one hM hp0 hp1 ⟨1, by omega⟩,
      decSort_extremalPmfVec_one hM hq0 hq1 ⟨1, by omega⟩] at hle
    simp only [↓reduceIte, one_ne_zero] at hle; linarith
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun m ↦ ?_, by
    rw [(mem_probSimplex_iff.mp (pmfToVec_mem_probSimplex e (pmfConv P Q))).2,
      extremalPmfVec_sum_eq_one (Or.inl (by omega))]⟩
  rcases m with _ | _ | m
  · simp
  · rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def,
      show (Finset.univ.filter fun i : Fin (Fintype.card G) ↦ i.val < 1) = {⟨0, by omega⟩} from by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega,
      Finset.sum_singleton, Finset.sum_singleton, decSort_zero_eq_maxProb,
      decSort_extremalPmfVec_one hM hr0 hr1 ⟨0, by omega⟩]; simpa using hmax_le
  · have hrhs : TauCeti.prefixSum (m + 1 + 1)
        (TauCeti.decSort (extremalPmfVec (Fintype.card G) r 1)) = 1 := by
      rw [TauCeti.prefixSum_def, sum_eq_two_terms hM _ _
        (mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
        (mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
        (fun i _ h0 h1 ↦ by rw [decSort_extremalPmfVec_one hM hr0 hr1 i]; simp [h0, h1]),
        decSort_extremalPmfVec_one hM hr0 hr1 ⟨0, by omega⟩,
        decSort_extremalPmfVec_one hM hr0 hr1 ⟨1, by omega⟩]
      simp only [↓reduceIte, one_ne_zero]; linarith [max_add_min r (1 - r)]
    rw [hrhs, TauCeti.prefixSum_def]
    have hmem := pmfToVec_mem_probSimplex e (pmfConv P Q)
    exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
      rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
      exact (mem_probSimplex_iff.mp hmem).1 _).trans_eq <|
      (TauCeti.sum_decSort _).trans (mem_probSimplex_iff.mp hmem).2

end Lemma6Repairs

/-! ### Part 3: Sharp Repairs for Theorem 9 (Subgroup-Coset, High-Entropy, and Conditional) -/

section Theorem9Repairs

/-- Adding further independent summands cannot increase `maxProb` of an iterated convolution. -/
theorem maxProb_pmfConvFin_le_prefix {G : Type*} [AddCommGroup G] [Fintype G]
    {d r : ℕ} (hr : r ≤ d) (ps : Fin (d + 1) → PMF G) :
    maxProb (pmfConvFin ps) ≤
      maxProb (pmfConvFin (fun i : Fin (r + 1) ↦ ps ⟨i.val, by omega⟩)) := by
  induction d with
  | zero => obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; exact le_rfl
  | succ d ih =>
    rcases hr.lt_or_eq with hlt | rfl
    · rw [pmfConvFin_succ]
      exact (maxProb_pmfConv_le_left _ _).trans (ih (Nat.lt_succ_iff.mp hlt) fun i ↦ ps i.castSucc)
    · exact le_rfl

private lemma sum_coset_eq_one {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) [Fintype H] {a : G} {P : PMF G}
    (hP : ∀ x : G, x ∉ a +ᵥ (H : Set G) → P x = 0) : ∑ h : H, (P (a + h.val)).toReal = 1 := by
  have : Fintype G := Fintype.ofFinite G
  have ha : a ∈ a +ᵥ (H : Set G) := Set.mem_vadd_set.mpr ⟨0, H.zero_mem, by simp⟩
  rw [← sum_coset_bij H ha (fun x ↦ (P x).toReal) (fun x hx ↦ by simp [hP x hx]), sum_pmf_toReal]

private lemma sum_linear_coset {ι : Type*} [Fintype ι] {k : ℕ} (hcard : Fintype.card ι = k + 1)
    {P Q : ι → ℝ} (hP : ∑ i, P i = 1) (hQ : ∑ i, Q i = 1) (p a b : ℝ) :
    ∑ i, (p - P i) * (a * Q i + b) =
      a * (p - ∑ i, P i * Q i) + b * (((k : ℝ) + 1) * p - 1) := by
  have h1 : ∀ i, (p - P i) * (a * Q i + b) =
      (a * p) * Q i - a * (P i * Q i) + (b * p) * (1 : ℝ) - b * P i := fun _ ↦ by ring
  have hc : (∑ _i : ι, (1 : ℝ)) = (k : ℝ) + 1 := by
    rw [Finset.sum_const, card_univ, hcard, nsmul_eq_mul, mul_one]; push_cast; rfl
  simp_rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ, hc]
  ring

private lemma coset_conv_bounds {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) [Fintype H] {k : ℕ} (hH : Fintype.card H = k + 1)
    {a b : G} {P Q : PMF G} {p qmin qmax : ℝ}
    (hP_supp : ∀ x : G, x ∉ a +ᵥ (H : Set G) → P x = 0)
    (hQ_supp : ∀ y : G, y ∉ b +ᵥ (H : Set G) → Q y = 0)
    (hP_le : ∀ x : G, (P x).toReal ≤ p)
    (hQ_bounds : ∀ y ∈ b +ᵥ (H : Set G), qmin ≤ (Q y).toReal ∧ (Q y).toReal ≤ qmax)
    {z : G} (hz : z ∈ (a + b) +ᵥ (H : Set G)) :
    ((k : ℝ) + 1)⁻¹ - (((k : ℝ) + 1) * p - 1) * (qmax - ((k : ℝ) + 1)⁻¹) ≤
      (pmfConv P Q z).toReal ∧
    (pmfConv P Q z).toReal ≤
      ((k : ℝ) + 1)⁻¹ + (((k : ℝ) + 1) * p - 1) * (((k : ℝ) + 1)⁻¹ - qmin) := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨hzH, hhzH, rfl⟩ := Set.mem_vadd_set.mp hz
  have ha : a ∈ a +ᵥ (H : Set G) := Set.mem_vadd_set.mpr ⟨0, H.zero_mem, by simp⟩
  have hconv_eq : (pmfConv P Q ((a + b) + hzH)).toReal =
      ∑ h : H, (P (a + h.val)).toReal * (Q (b + (hzH - h.val))).toReal := by
    rw [pmfConv_toReal_sub, sum_coset_bij H ha _ (fun x hx ↦ by simp [hP_supp x hx])]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [show (a + b) + hzH - (a + h.val) = b + (hzH - h.val) from by abel]
  have hsumP := sum_coset_eq_one H hP_supp
  have hsumQ : ∑ h : H, (Q (b + (hzH - h.val))).toReal = 1 :=
    (Fintype.sum_equiv (Equiv.subLeft (⟨hzH, hhzH⟩ : H)) _ _ fun _ ↦ rfl).trans
      (sum_coset_eq_one H hQ_supp)
  have hK : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hQ_mem : ∀ h : H, b + (hzH - h.val) ∈ b +ᵥ (H : Set G) := fun h ↦
    Set.mem_vadd_set.mpr ⟨hzH - h.val, H.sub_mem hhzH h.property, rfl⟩
  have hup := sum_linear_coset hH hsumP hsumQ p 1 (-qmin)
  have hlo := sum_linear_coset hH hsumP hsumQ p (-1) qmax
  have hup_nn : 0 ≤ ∑ h : H, (p - (P (a + h.val)).toReal) *
      (1 * (Q (b + (hzH - h.val))).toReal + -qmin) := Finset.sum_nonneg fun h _ ↦
    mul_nonneg (sub_nonneg.mpr (hP_le _)) (by linarith [(hQ_bounds _ (hQ_mem h)).1])
  have hlo_nn : 0 ≤ ∑ h : H, (p - (P (a + h.val)).toReal) *
      (-1 * (Q (b + (hzH - h.val))).toReal + qmax) := Finset.sum_nonneg fun h _ ↦
    mul_nonneg (sub_nonneg.mpr (hP_le _)) (by linarith [(hQ_bounds _ (hQ_mem h)).2])
  have hid1 : ((k : ℝ) + 1)⁻¹ - (((k : ℝ) + 1) * p - 1) * (qmax - ((k : ℝ) + 1)⁻¹) =
      p - (((k : ℝ) + 1) * p - 1) * qmax := by field_simp [hK]; ring
  have hid2 : ((k : ℝ) + 1)⁻¹ + (((k : ℝ) + 1) * p - 1) * (((k : ℝ) + 1)⁻¹ - qmin) =
      p - (((k : ℝ) + 1) * p - 1) * qmin := by field_simp [hK]; ring
  simp only [vadd_eq_add]; constructor <;> linarith

private lemma one_le_card_mul_maxProb_coset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype H] {k : ℕ} (hH : Fintype.card H = k + 1)
    {a : G} {P : PMF G} (hP : ∀ x : G, x ∉ a +ᵥ (H : Set G) → P x = 0) :
    0 ≤ ((k : ℝ) + 1) * maxProb P - 1 := by
  have hle : (1 : ℝ) ≤ ((k : ℝ) + 1) * maxProb P :=
    (sum_coset_eq_one H hP).symm.trans_le <|
      (Finset.sum_le_sum fun _ _ ↦ le_maxProb P _).trans_eq <| by
        rw [Finset.sum_const, card_univ, hH, nsmul_eq_mul]; push_cast; rfl
  linarith

private lemma coset_convFin_two_sided {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype H] {k : ℕ} (hH : Fintype.card H = k + 1) :
    ∀ {d : ℕ} (ps : Fin (d + 1) → PMF G) (as : Fin (d + 1) → G),
      (∀ i x, x ∉ as i +ᵥ (H : Set G) → ps i x = 0) →
      let A : ℝ := ∏ i : Fin (d + 1), (((k : ℝ) + 1) * maxProb (ps i) - 1)
      (∀ z : G, z ∉ (∑ i, as i) +ᵥ (H : Set G) → pmfConvFin ps z = 0) ∧
      (∀ z ∈ (∑ i, as i) +ᵥ (H : Set G),
        (if Even d then ((k : ℝ) + 1)⁻¹ - ((k : ℝ) / ((k : ℝ) + 1)) * A
          else ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 1)⁻¹ * A) ≤ (pmfConvFin ps z).toReal ∧
        (pmfConvFin ps z).toReal ≤
          (if Even d then ((k : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ * A
            else ((k : ℝ) + 1)⁻¹ + ((k : ℝ) / ((k : ℝ) + 1)) * A)) := by
  classical
  intro d; induction d with
  | zero =>
    intro ps as hsupp; have hK : ((k : ℝ) + 1) ≠ 0 := by positivity
    refine ⟨fun z hz ↦ by simpa [pmfConvFin_zero] using hsupp 0 z (by simpa using hz),
      fun z hz ↦ ?_⟩
    simp only [Even.zero, ↓reduceIte, pmfConvFin_zero]; rw [Fin.prod_univ_one]
    obtain ⟨hzH, hhzH, rfl⟩ := Set.mem_vadd_set.mp (by simpa using hz : z ∈ as 0 +ᵥ (H : Set G))
    have hup := le_maxProb (ps 0) (as 0 + hzH)
    have hsum := sum_coset_eq_one H (hsupp 0)
    rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (⟨hzH, hhzH⟩ : H))] at hsum
    have hrest : ∑ h ∈ Finset.univ.erase (⟨hzH, hhzH⟩ : H), (ps 0 (as 0 + h.val)).toReal ≤
        (k : ℝ) * maxProb (ps 0) := (Finset.sum_le_sum fun _ _ ↦ le_maxProb _ _).trans_eq <| by
      rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), card_univ, hH,
        Nat.add_sub_cancel, nsmul_eq_mul]
    have hid1 : ((k : ℝ) + 1)⁻¹ - (k : ℝ) / ((k : ℝ) + 1) * (((k : ℝ) + 1) * maxProb (ps 0) - 1)
        = 1 - (k : ℝ) * maxProb (ps 0) := by field_simp [hK]; ring
    have hid2 : ((k : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1) * maxProb (ps 0) - 1)
        = maxProb (ps 0) := by field_simp [hK]; ring
    simp only [vadd_eq_add]; constructor <;> linarith
  | succ d ih =>
    intro ps as hsupp
    set ps' : Fin (d + 1) → PMF G := fun i ↦ ps i.castSucc
    set P : PMF G := ps (Fin.last (d + 1)); set aP : G := as (Fin.last (d + 1))
    set Q : PMF G := pmfConvFin ps'; set aQ : G := ∑ i : Fin (d + 1), as i.castSucc
    obtain ⟨hQ_supp, hQ_bds⟩ := ih ps' (fun i ↦ as i.castSucc) (fun i x hx ↦ hsupp i.castSucc x hx)
    have hP_supp : ∀ x : G, x ∉ aP +ᵥ (H : Set G) → P x = 0 := hsupp (Fin.last (d + 1))
    have hsum_as : ∑ i : Fin (d + 2), as i = aP + aQ := by rw [Fin.sum_univ_castSucc, add_comm]
    have hconv_eq : pmfConvFin ps = pmfConv P Q := by rw [pmfConvFin_succ, pmfConv_comm]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hconv_eq, pmfConv_apply]; rw [hsum_as] at hz
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hx : z + i ∈ aP +ᵥ (H : Set G)
      · rw [hQ_supp (-i) fun hmem ↦ hz <| by
          obtain ⟨h₁, hh₁, h1⟩ := Set.mem_vadd_set.mp hx
          obtain ⟨h₂, hh₂, h2⟩ := Set.mem_vadd_set.mp hmem
          refine Set.mem_vadd_set.mpr ⟨h₁ + h₂, H.add_mem hh₁ hh₂, ?_⟩
          simp only [vadd_eq_add] at h1 h2 ⊢
          rw [show (aP + aQ) + (h₁ + h₂) = (aP + h₁) + (aQ + h₂) from by abel, h1, h2]; abel,
          mul_zero]
      · rw [hP_supp (z + i) hx, zero_mul]
    · rw [hsum_as] at hz; rw [hconv_eq, Fin.prod_univ_castSucc]
      have hb := coset_conv_bounds H hH hP_supp hQ_supp (le_maxProb P) hQ_bds hz
      by_cases hev : Even d <;> simp only [hev, Nat.even_add_one, not_true_eq_false,
        not_false_eq_true, ↓reduceIte] at hb ⊢ <;> constructor <;> linarith

/-- **Repaired Theorem 9 (Subgroup-Coset Regime, MAP probability form)**: If $H \le G$ has
cardinality $k + 1$ and each share $X_i$ is supported on a coset of $H$, then
$\max_x \mathbb{P}(X_0 + \cdots + X_d = x) \le \text{refinedBoundVal}(k, d, p)$. -/
theorem maxProb_pmfConvFin_le_refinedBoundVal_subgroup_coset
    {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {k d : ℕ} (hH : Nat.card H = k + 1)
    (ps : Fin (d + 1) → PMF G) (as : Fin (d + 1) → G)
    (hsupp : ∀ i x, x ∉ as i +ᵥ (H : Set G) → ps i x = 0) :
    maxProb (pmfConvFin ps) ≤ refinedBoundVal k d (fun i ↦ maxProb (ps i)) := by
  classical
  have hHcard : Fintype.card H = k + 1 := by rwa [Nat.card_eq_fintype_card] at hH
  obtain ⟨h0, hbds⟩ := coset_convFin_two_sided H hHcard ps as hsupp
  have hA_nn : 0 ≤ ∏ i : Fin (d + 1), (((k : ℝ) + 1) * maxProb (ps i) - 1) :=
    Finset.prod_nonneg fun i _ ↦ one_le_card_mul_maxProb_coset H hHcard (hsupp i)
  rw [maxProb_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun z _ ↦ ?_
  by_cases hz : z ∈ (∑ i, as i) +ᵥ (H : Set G)
  · rw [refinedBoundVal_def]; exact (hbds z hz).2
  · rw [h0 z hz, ENNReal.toReal_zero, refinedBoundVal_def]; split_ifs <;> positivity

/-- **Repaired Theorem 9 (Subgroup-Coset Regime, Min-Entropy Form with Prefix $r \le d$)**:
If $H \le G$ has order $k + 1$ and the first $r + 1$ shares are supported on cosets of $H$
(with remaining shares arbitrary), then Theorem 9's min-entropy bound holds unconditionally. -/
theorem thm9_refined_extension_subgroup_coset
    {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) {k d r : ℕ} (hH : Nat.card H = k + 1) (hr : r ≤ d)
    (ps : Fin (d + 1) → PMF G) (as : Fin (r + 1) → G)
    (hsupp : ∀ (i : Fin (r + 1)) (x : G), x ∉ as i +ᵥ (H : Set G) →
      ps ⟨i.val, by omega⟩ x = 0) :
    -Real.log (refinedBoundVal k r (fun i : Fin (r + 1) ↦ maxProb (ps ⟨i.val, by omega⟩))) ≤
      minEntropy (pmfConvFin ps) := by
  rw [minEntropy_def, neg_le_neg_iff]
  exact Real.log_le_log (maxProb_pos _) <|
    (maxProb_pmfConvFin_le_prefix hr ps).trans
      (maxProb_pmfConvFin_le_refinedBoundVal_subgroup_coset H hH _ as hsupp)

/-- **Repaired Theorem 9 (High-Entropy Regime $k = M - 1$, MAP Probability Form)**:
Taking $H = \top$, every family of $d + 1$ independent shares on any finite abelian group $G$
satisfies the refined bound with $k = |G| - 1$. -/
theorem maxProb_pmfConvFin_le_refinedBoundVal_highEntropy
    {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ} (ps : Fin (d + 1) → PMF G) :
    maxProb (pmfConvFin ps) ≤
      refinedBoundVal (Fintype.card G - 1) d (fun i ↦ maxProb (ps i)) :=
  maxProb_pmfConvFin_le_refinedBoundVal_subgroup_coset (⊤ : AddSubgroup G) nat_card_top_eq ps
    (fun _ ↦ 0) fun _ x hx ↦ (hx (Set.mem_vadd_set.mpr ⟨x, trivial, by simp⟩)).elim

/-- **Repaired Theorem 9 (High-Entropy Regime $k = M - 1$, Min-Entropy Form)**:
Unconditional min-entropy lower bound for all $d + 1$ summands in the high-entropy regime
$k = |G| - 1$. -/
theorem thm9_refined_extension_highEntropy
    {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ} (ps : Fin (d + 1) → PMF G) :
    -Real.log (refinedBoundVal (Fintype.card G - 1) d (fun i ↦ maxProb (ps i))) ≤
      minEntropy (pmfConvFin ps) := by
  rw [minEntropy_def, neg_le_neg_iff]
  exact Real.log_le_log (maxProb_pos _) (maxProb_pmfConvFin_le_refinedBoundVal_highEntropy ps)

/-- **Repaired Theorem 9 (High-Entropy Regime $k = M - 1$, Prefix $r \le d$)**:
Unconditional min-entropy lower bound retaining the first $r + 1$ summands (with remaining
summands arbitrary). -/
theorem thm9_refined_extension_highEntropy_prefix
    {G : Type*} [AddCommGroup G] [Fintype G] {d r : ℕ} (hr : r ≤ d) (ps : Fin (d + 1) → PMF G) :
    -Real.log (refinedBoundVal (Fintype.card G - 1) r
        (fun i : Fin (r + 1) ↦ maxProb (ps ⟨i.val, by omega⟩))) ≤
      minEntropy (pmfConvFin ps) :=
  thm9_refined_extension_subgroup_coset (⊤ : AddSubgroup G) nat_card_top_eq hr ps (fun _ ↦ 0)
    fun _ x hx ↦ (hx (Set.mem_vadd_set.mpr ⟨x, trivial, by simp⟩)).elim

private lemma measurable_maxProb {G Y : Type*} [Fintype G] [Nonempty G] [MeasurableSpace Y]
    {post : Y → PMF G} (hmeas : ∀ x : G, Measurable fun y : Y ↦ (post y x).toReal) :
    Measurable fun y : Y ↦ maxProb (post y) := by
  classical
  have hsup : ∀ (s : Finset G) (hs : s.Nonempty),
      Measurable fun y ↦ s.sup' hs (fun x ↦ (post y x).toReal) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
    | insert a s _ ih =>
      intro _; by_cases hs : s.Nonempty
      · simp_rw [Finset.sup'_insert hs]; exact (hmeas a).max (ih hs)
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs; simpa using hmeas a
  simpa only [maxProb_def] using hsup Finset.univ Finset.univ_nonempty

private lemma measurable_pmfConvFin_toReal {G : Type*} [AddCommGroup G] [Finite G] :
    ∀ {d : ℕ} {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)]
      (post : ∀ i, Y i → PMF G),
      (∀ i x, Measurable fun y : Y i ↦ (post i y x).toReal) →
      ∀ z : G, Measurable fun y : ∀ i, Y i ↦ (pmfConvFin (fun i ↦ post i (y i)) z).toReal := by
  have : Fintype G := Fintype.ofFinite G
  intro d; induction d with
  | zero =>
    intro Y _ post hmeas z
    simp_rw [pmfConvFin_zero]; exact (hmeas 0 z).comp (measurable_pi_apply 0)
  | succ d ih =>
    intro Y _ post hmeas z
    simp_rw [pmfConvFin_succ, pmfConv_toReal]
    exact Finset.measurable_sum Finset.univ fun g _ ↦ Measurable.mul
      ((ih (fun i ↦ post i.castSucc) (fun i x ↦ hmeas i.castSucc x) (z + g)).comp
        (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc))
      ((hmeas (Fin.last (d + 1)) (-g)).comp (measurable_pi_apply (Fin.last (d + 1))))

private lemma integrable_maxProb {G Y : Type*} [Fintype G] [Nonempty G] [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {post : Y → PMF G}
    (hmeas : Measurable fun y : Y ↦ maxProb (post y)) :
    Integrable (fun y : Y ↦ maxProb (post y)) μ :=
  Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (maxProb_pos _).le]; exact maxProb_le_one _)

/-- **Conditional Theorem 9 (High-Entropy Regime, MAP Success Probability Form)**:
For independent observations $Y_0, \ldots, Y_d$ under the product measure `Measure.pi μ`,
integrating the pointwise high-entropy bound via Fubini yields the conditional refined bound on
MAP success probability. -/
theorem mapSuccessProb_pmfConvFin_le_refinedBoundVal_highEntropy
    {G : Type*} [AddCommGroup G] [Fintype G]
    {d : ℕ} {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
    (post : ∀ i, Y i → PMF G) (hmeas : ∀ i x, Measurable fun y : Y i ↦ (post i y x).toReal) :
    mapSuccessProb (Measure.pi μ) (fun y ↦ pmfConvFin (fun i ↦ post i (y i))) ≤
      refinedBoundVal (Fintype.card G - 1) d (fun i ↦ mapSuccessProb (μ i) (post i)) := by
  set k : ℕ := Fintype.card G - 1
  set c : ℝ := if Even d then ((k : ℝ) + 1)⁻¹ else (k : ℝ) / ((k : ℝ) + 1)
  have hrb_eq : ∀ p : Fin (d + 1) → ℝ,
      refinedBoundVal k d p = ((k : ℝ) + 1)⁻¹ + c * ∏ i : Fin (d + 1), (((k : ℝ) + 1) * p i - 1) :=
    fun p ↦ by rw [refinedBoundVal_def]; simp only [c]; split_ifs <;> rfl
  have hint_lhs : Integrable
      (fun y : ∀ i, Y i ↦ maxProb (pmfConvFin (fun i ↦ post i (y i)))) (Measure.pi μ) :=
    integrable_maxProb (measurable_maxProb (measurable_pmfConvFin_toReal post hmeas))
  have hint_prod : Integrable
      (fun y : ∀ i, Y i ↦ ∏ i : Fin (d + 1), (((k : ℝ) + 1) * maxProb (post i (y i)) - 1))
      (Measure.pi μ) := by
    refine Integrable.of_bound (Finset.measurable_prod Finset.univ fun i _ ↦
        (((measurable_maxProb (hmeas i)).comp (measurable_pi_apply i)).const_mul _).sub
          measurable_const).aestronglyMeasurable
      (((k : ℝ) + 1) ^ (d + 1)) (Filter.Eventually.of_forall fun y ↦ ?_)
    have hfac_nn : ∀ i : Fin (d + 1), 0 ≤ ((k : ℝ) + 1) * maxProb (post i (y i)) - 1 := fun i ↦ by
      rw [show ((k : ℝ) + 1) = (Fintype.card G : ℝ) from by
        exact_mod_cast Nat.sub_add_cancel Fintype.card_pos]
      linarith [(inv_le_iff_one_le_mul₀' (Nat.cast_pos.mpr Fintype.card_pos)).mp
        (inv_card_le_maxProb (post i (y i)))]
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hfac_nn i)]
    exact (Finset.prod_le_prod₀ (g := fun _ ↦ (k : ℝ) + 1) (fun i _ ↦ hfac_nn i) fun i _ ↦ by
      have := maxProb_le_one (post i (y i)); have : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      nlinarith).trans_eq (by simp)
  have hprod_int :
      ∫ y : ∀ i, Y i, (∏ i : Fin (d + 1), (((k : ℝ) + 1) * maxProb (post i (y i)) - 1))
        ∂(Measure.pi μ) =
      ∏ i : Fin (d + 1), (((k : ℝ) + 1) * mapSuccessProb (μ i) (post i) - 1) := by
    rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := μ)
      (f := fun i (yi : Y i) ↦ ((k : ℝ) + 1) * maxProb (post i yi) - 1)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_sub ((integrable_maxProb (measurable_maxProb (hmeas i))).const_mul _)
      (integrable_const _), MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
    simp [mapSuccessProb_def]
  rw [mapSuccessProb_def, hrb_eq]
  have hint_rhs : Integrable (fun y : ∀ i, Y i ↦ ((k : ℝ) + 1)⁻¹ +
      c * ∏ i : Fin (d + 1), (((k : ℝ) + 1) * maxProb (post i (y i)) - 1)) (Measure.pi μ) :=
    (integrable_const _).add (hint_prod.const_mul c)
  refine (MeasureTheory.integral_mono hint_lhs hint_rhs fun y ↦ by
    rw [← hrb_eq]; exact maxProb_pmfConvFin_le_refinedBoundVal_highEntropy _).trans_eq ?_
  rw [MeasureTheory.integral_add (integrable_const _) (hint_prod.const_mul c),
    MeasureTheory.integral_const, MeasureTheory.integral_const_mul, hprod_int]; simp

/-- **Conditional Theorem 9 (High-Entropy Regime, Conditional Min-Entropy Form)**:
Under independent observations `Measure.pi μ`, the conditional min-entropy of the masked sum
satisfies the high-entropy refined Mrs. Gerber lower bound. -/
theorem thm9_refined_extension_cond_highEntropy
    {G : Type*} [AddCommGroup G] [Fintype G]
    {d : ℕ} {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
    (post : ∀ i, Y i → PMF G)
    (hmeas : ∀ i x, Measurable fun y : Y i ↦ (post i y x).toReal) :
    -Real.log (refinedBoundVal (Fintype.card G - 1) d (fun i ↦ mapSuccessProb (μ i) (post i))) ≤
      condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin (fun i ↦ post i (y i))) := by
  have hint := integrable_maxProb (μ := Measure.pi μ)
    (measurable_maxProb (measurable_pmfConvFin_toReal post hmeas))
  have hconst : ((Fintype.card G : ℝ))⁻¹ =
      ∫ _y : ∀ i, Y i, ((Fintype.card G : ℝ))⁻¹ ∂(Measure.pi μ) := by simp
  have hpos : 0 < mapSuccessProb (Measure.pi μ) (fun y ↦ pmfConvFin (fun i ↦ post i (y i))) := by
    rw [mapSuccessProb_def]
    exact lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) <|
      hconst.trans_le (MeasureTheory.integral_mono (integrable_const _) hint
        fun _ ↦ inv_card_le_maxProb _)
  rw [condMinEntropy_def, neg_le_neg_iff]
  exact Real.log_le_log hpos (mapSuccessProb_pmfConvFin_le_refinedBoundVal_highEntropy μ post hmeas)

end Theorem9Repairs

end Papers.arxiv_2305_06276
