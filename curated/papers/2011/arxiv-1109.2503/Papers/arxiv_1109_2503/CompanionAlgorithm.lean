module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianggui Feng and Kaiming Zhao,
   "A new method of finding all Roots of simple quaternionic polynomials", arXiv:1109.2503v2,
   https://arxiv.org/abs/1109.2503. Original paper copyright (c) 2011 Lianggui Feng and Kaiming
   Zhao, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1109_2503.RootClassification

import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Companion Polynomial, Power Iteration, and Root-Finding Algorithms

This module formalizes Section 3 (Algorithms 1 and 2, the Niven / Janovská–Opfer companion
polynomial, the Pogorui–Shapiro / Janovská–Opfer power iteration, and the $v_3^3$ radicand misprint
analysis) and the companion-discriminant identity in Section 5 of Lianggui Feng and Kaiming Zhao,
*A new method of finding all Roots of simple quaternionic polynomials* (`arXiv:1109.2503v2`):

1. **Niven / Janovská–Opfer companion polynomial $q_{2n}(x)$**:
   - Convolution sum `companionCoeffQuat`, double-sum equivalence over
     $\{(j, m) \in \{0, \ldots, n\}^2 \mid j + m = k\}$, self-conjugacy, vanishing imaginary part,
     and reality $b_k \in \mathbb{R}$.
   - Real coefficients `companionCoeff` and companion polynomial
     `companionPoly`, real-axis evaluation $q_{2n}(t) = \mathrm{normSq}(p(t))$
     (`eval_companionPoly_eq_normSq_eval`), and polynomial equality with
     `realDiscriminantPoly` and `discriminantPoly`
     (`companionPoly_eq_realDiscriminantPoly`,
     `map_companionPoly_eq_discriminantPoly`).
2. **Pogorui–Shapiro / Janovská–Opfer power iteration and linear-form reduction**:
   - Coupled real sequences `psAlphaBeta`, `psAlpha`, `psBeta`
     satisfying $x^j = \alpha_j(x) x + \beta_j(x)$ (`pow_eq_psAlpha_smul_add_psBeta`),
     derived from $x^2 = 2\,\mathrm{Re}(x)\,x - \mathrm{normSq}(x)$
     (`sq_eq_two_re_smul_sub_normSq`), and conjugacy-class invariance.
   - Auxiliary sums `joA` and `joB` satisfying $p(x) = A(x)x + B(x)$
     (`eval_eq_joA_mul_add_joB`) and conjugacy-class invariance.
3. **Soundness and completeness of Algorithm 1 and Algorithm 2, and radicand misprint analysis**:
   - Soundness and completeness of Algorithm 1 (`algorithm1_zeroSet_eq`) on
     `normalizeConst p`, plus the real-coefficient shortcut setting $T_2 = \varnothing$
     (`algorithm1_isDerivedCommonZero_of_coeff_real`,
     `algorithm1_zeroSet_eq_of_coeff_real`).
   - Monic normalization `normalizeMonic`, Janovská–Opfer quantities `joV`,
     `joNormW`, `joIsolatedZero`, the identity
     $v = -\mathrm{normSq}(A(z))\,x_0$ (`joV_eq_neg_normSq_joA_smul_root`), the common
     derived zero criterion $v = 0 \iff \mathrm{IsDerivedCommonZero}\;p\;z$
     (`joV_eq_zero_iff_isDerivedCommonZero`), coincidence
     `joIsolatedZero p z = isolatedRootFormula p z`
     (`joIsolatedZero_eq_isolatedRootFormula`), conjugate-paired root existence
     (`exists_conjugate_paired_roots_companionPoly`), Algorithm 2 completeness
     (`algorithm2_zeroSet_eq`), and verification of the $v_2^2 + v_3^3 + v_4^2 < 0$
     radicand misprint (`joMisprintNormW_counterexample`).

## Main declarations

* `companionCoeffQuat`, `companionCoeff`, `companionPoly`,
  `companionCoeffQuat_eq_sum_filter_product`, `star_companionCoeffQuat`,
  `im_companionCoeffQuat`, `companionCoeffQuat_mem_range_algebraMap`,
  `eval_companionPoly_eq_normSq_eval`,
  `companionPoly_eq_realDiscriminantPoly`,
  `map_companionPoly_eq_discriminantPoly`, `companionPoly_C_mul`,
  `natDegree_companionPoly`.
* `psAlphaBeta`, `psAlpha`, `psBeta`,
  `sq_eq_two_re_smul_sub_normSq`, `pow_eq_psAlpha_smul_add_psBeta`,
  `psAlpha_eq_of_mem_conjClass`, `psBeta_eq_of_mem_conjClass`,
  `joA`, `joB`, `eval_eq_joA_mul_add_joB`,
  `joA_eq_of_mem_conjClass`, `joB_eq_of_mem_conjClass`.
* `algorithm1_step1_normalized`,
  `algorithm1_isDerivedCommonZero_of_coeff_real`,
  `algorithm1_exists_distinct_roots`, `algorithm1_zeroSet_eq`,
  `algorithm1_zeroSet_eq_of_coeff_real`.
* `normalizeMonic`, `joV`, `joNormW`,
  `joIsolatedZero`, `algorithm2StepSet`,
  `joV_eq_neg_normSq_joA_smul_root`, `joV_eq_zero_iff_isDerivedCommonZero`,
  `joIsolatedZero_eq_isolatedRootFormula`, `eval_joIsolatedZero_eq_zero`,
  `exists_conjugate_paired_roots_companionPoly`, `algorithm2_zeroSet_eq`,
  `joMisprintNormW_counterexample`.

## Source correspondence

* Section 3, Algorithm 1 (Steps 1–3 and real-coefficient specialization):
  `algorithm1_step1_normalized`,
  `algorithm1_isDerivedCommonZero_of_coeff_real`,
  `algorithm1_exists_distinct_roots`, `algorithm1_zeroSet_eq`,
  `algorithm1_zeroSet_eq_of_coeff_real`.
* Section 3 (Equation `(3.5)`) and Section 5 (companion vs. discriminant identity):
  `companionCoeffQuat`, `companionCoeff`, `companionPoly`,
  `companionCoeffQuat_eq_sum_filter_product`,
  `companionCoeffQuat_mem_range_algebraMap`,
  `eval_companionPoly_eq_normSq_eval`,
  `companionPoly_eq_realDiscriminantPoly`,
  `map_companionPoly_eq_discriminantPoly`.
* Section 3 (Equations `(3.6)` and `(3.7)`):
  `psAlphaBeta`, `psAlpha`, `psBeta`,
  `sq_eq_two_re_smul_sub_normSq`, `pow_eq_psAlpha_smul_add_psBeta`,
  `joA`, `joB`, `eval_eq_joA_mul_add_joB`.
* Section 3, Algorithm 2 (Equation `(3.8)`) and radicand misprint remark:
  `normalizeMonic`, `joV`, `joNormW`,
  `joIsolatedZero`, `joV_eq_neg_normSq_joA_smul_root`,
  `joV_eq_zero_iff_isDerivedCommonZero`,
  `joIsolatedZero_eq_isolatedRootFormula`,
  `exists_conjugate_paired_roots_companionPoly`, `algorithm2_zeroSet_eq`,
  `joMisprintNormW_counterexample`.
-/

public section

open scoped Quaternion Matrix Polynomial

namespace Papers.arxiv_1109_2503

open Quaternion

/-! ### 1. Niven / Janovská–Opfer companion polynomial -/

/-- The $k$-th quaternionic companion-polynomial convolution sum
$b_k = \sum_{j = \max(0, k - n)}^{\min(k, n)} \overline{q_j}\,q_{k - j} \in \mathbb{H}$
(Equation `(3.5)`) of $p \in \mathbb{H}[X]$ of degree $n = \deg p$. -/
noncomputable def companionCoeffQuat (p : ℍ[ℝ][X]) (k : ℕ) : ℍ[ℝ] :=
  ∑ j ∈ Finset.Icc (k - p.natDegree) (min k p.natDegree),
    star (p.coeff j) * p.coeff (k - j)

theorem companionCoeffQuat_def (p : ℍ[ℝ][X]) (k : ℕ) :
    companionCoeffQuat p k =
      ∑ j ∈ Finset.Icc (k - p.natDegree) (min k p.natDegree),
        star (p.coeff j) * p.coeff (k - j) := (rfl)

/-- Double-sum representation of `companionCoeffQuat` over pairs
$(j, m) \in \{0, \ldots, \deg p\}^2$ with $j + m = k$, matching
$\sum_{j, m = 0}^{n} \overline{q_j}\,q_m x^{j + m}$ in Equation `(3.5)`. -/
theorem companionCoeffQuat_eq_sum_filter_product (p : ℍ[ℝ][X]) (k : ℕ) :
    companionCoeffQuat p k =
      ∑ jm ∈ (Finset.Iic p.natDegree ×ˢ Finset.Iic p.natDegree).filter
        (fun jm ↦ jm.1 + jm.2 = k),
        star (p.coeff jm.1) * p.coeff jm.2 := by
  rw [companionCoeffQuat_def]
  refine Finset.sum_bij (fun j _ ↦ (j, k - j)) ?_ (fun _ _ _ _ h ↦ congrArg Prod.fst h) ?_
    (fun _ _ ↦ rfl)
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]; omega
  · rintro ⟨j, m⟩ hjm
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic] at hjm
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext rfl (by omega)⟩

/-- Each companion-polynomial coefficient sum $b_k \in \mathbb{H}$ satisfies $\overline{b_k} =
b_k$. -/
@[simp, grind =] theorem star_companionCoeffQuat (p : ℍ[ℝ][X]) (k : ℕ) :
    star (companionCoeffQuat p k) = companionCoeffQuat p k := by
  rw [companionCoeffQuat_def, star_sum]; symm
  refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_Icc] at hj
    rw [star_mul, star_star, show k - (k - j) = j by omega]

/-- Every `companionCoeffQuat p k` has vanishing imaginary part. -/
@[simp, grind =] theorem im_companionCoeffQuat (p : ℍ[ℝ][X]) (k : ℕ) :
    (companionCoeffQuat p k).im = 0 := by
  have h := star_companionCoeffQuat p k
  have hI : (companionCoeffQuat p k).imI = 0 := by
    have h1 := congrArg QuaternionAlgebra.imI h; simp only [QuaternionAlgebra.imI_star] at h1
    linarith
  have hJ : (companionCoeffQuat p k).imJ = 0 := by
    have h1 := congrArg QuaternionAlgebra.imJ h; simp only [QuaternionAlgebra.imJ_star] at h1
    linarith
  have hK : (companionCoeffQuat p k).imK = 0 := by
    have h1 := congrArg QuaternionAlgebra.imK h; simp only [QuaternionAlgebra.imK_star] at h1
    linarith
  ext <;> simp [hI, hJ, hK]

/-- Every `companionCoeffQuat p k` lies in $\mathbb{R} \subseteq \mathbb{H}$
(Equation `(3.5)`). -/
theorem companionCoeffQuat_mem_range_algebraMap (p : ℍ[ℝ][X]) (k : ℕ) :
    companionCoeffQuat p k ∈ Set.range (algebraMap ℝ ℍ[ℝ]) :=
  mem_range_algebraMap_iff_im_eq_zero.mpr (im_companionCoeffQuat p k)

/-- For $k > 2 \deg p$, the $k$-th companion coefficient sum vanishes. -/
theorem companionCoeffQuat_of_two_mul_natDegree_lt {p : ℍ[ℝ][X]} {k : ℕ}
    (hk : 2 * p.natDegree < k) : companionCoeffQuat p k = 0 := by
  rw [companionCoeffQuat_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- The $k$-th real coefficient $b_k \in \mathbb{R}$ of the companion polynomial $q_{2n}(X)$
(Equation `(3.5)`). -/
noncomputable def companionCoeff (p : ℍ[ℝ][X]) (k : ℕ) : ℝ :=
  (companionCoeffQuat p k).re

theorem companionCoeff_def (p : ℍ[ℝ][X]) (k : ℕ) :
    companionCoeff p k = (companionCoeffQuat p k).re := (rfl)

@[simp, grind =] theorem coe_companionCoeff (p : ℍ[ℝ][X]) (k : ℕ) :
    (companionCoeff p k : ℍ[ℝ]) = companionCoeffQuat p k :=
  (mem_range_algebraMap_iff_eq_coe_re.mp (companionCoeffQuat_mem_range_algebraMap p k)).symm

/-- For $k > 2 \deg p$, `companionCoeff p k` vanishes. -/
theorem companionCoeff_of_two_mul_natDegree_lt {p : ℍ[ℝ][X]} {k : ℕ}
    (hk : 2 * p.natDegree < k) : companionCoeff p k = 0 := by
  rw [companionCoeff_def, companionCoeffQuat_of_two_mul_natDegree_lt hk, QuaternionAlgebra.re_zero]

/-- The top-index coefficient $b_{2n}$ of the companion polynomial equals
$\mathrm{normSq}(p_n)$. -/
theorem companionCoeff_two_mul_natDegree (p : ℍ[ℝ][X]) :
    companionCoeff p (2 * p.natDegree) = Quaternion.normSq p.leadingCoeff := by
  have hsub : 2 * p.natDegree - p.natDegree = p.natDegree := by omega
  have hmin : min (2 * p.natDegree) p.natDegree = p.natDegree := by omega
  rw [companionCoeff_def, companionCoeffQuat_def, hsub, hmin, Finset.Icc_self,
    Finset.sum_singleton, hsub, Polynomial.leadingCoeff, star_mul_self, re_coe]

/-- The Niven / Janovská–Opfer **companion polynomial**
$q_{2n}(X) = \sum_{k=0}^{2n} b_k X^k \in \mathbb{R}[X]$ (Equation `(3.5)`) of a simple
quaternionic polynomial $p \in \mathbb{H}[X]$. -/
noncomputable def companionPoly (p : ℍ[ℝ][X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (2 * p.natDegree + 1), Polynomial.monomial k (companionCoeff p k)

theorem companionPoly_def (p : ℍ[ℝ][X]) :
    companionPoly p =
      ∑ k ∈ Finset.range (2 * p.natDegree + 1), Polynomial.monomial k (companionCoeff p k) :=
  (rfl)

/-- Every $k$-th coefficient of `companionPoly p` equals `companionCoeff p k`. -/
theorem coeff_companionPoly (p : ℍ[ℝ][X]) (k : ℕ) :
    (companionPoly p).coeff k = companionCoeff p k := by
  rw [companionPoly_def, Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ 2 * p.natDegree
  · have hmem : k ∈ Finset.range (2 * p.natDegree + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [Polynomial.coeff_monomial, hbk])
      (fun hnot ↦ absurd hmem hnot)]
    simp
  · rw [Finset.sum_eq_zero fun b hb ↦ ?_, companionCoeff_of_two_mul_natDegree_lt (by omega)]
    have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
    simp [Polynomial.coeff_monomial, hbk]

/-- **Real-axis norm-squared identity for the companion polynomial**: for every simple quaternionic
polynomial $p \in \mathbb{H}[X]$ and every real scalar $t \in \mathbb{R}$,
$q_{2n}(t) = \mathrm{normSq}(p(t))$. -/
theorem eval_companionPoly_eq_normSq_eval (p : ℍ[ℝ][X]) (t : ℝ) :
    (companionPoly p).eval t = Quaternion.normSq (p.eval (t : ℍ[ℝ])) := by
  have heval_q : p.eval (t : ℍ[ℝ]) =
      ∑ m ∈ Finset.Iic p.natDegree, p.coeff m * (t : ℍ[ℝ]) ^ m := by
    rw [Polynomial.eval_eq_sum_range, Nat.range_succ_eq_Iic]
  have hstar_q : star (p.eval (t : ℍ[ℝ])) =
      ∑ j ∈ Finset.Iic p.natDegree, star (p.coeff j) * (t : ℍ[ℝ]) ^ j := by
    rw [heval_q, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, ← coe_pow, star_coe, coe_mul_eq_smul,
      mul_coe_eq_smul]
  have hprod : star (p.eval (t : ℍ[ℝ])) * p.eval (t : ℍ[ℝ]) =
      ∑ jm ∈ Finset.Iic p.natDegree ×ˢ Finset.Iic p.natDegree,
        (star (p.coeff jm.1) * p.coeff jm.2) * (t : ℍ[ℝ]) ^ (jm.1 + jm.2) := by
    rw [hstar_q, heval_q, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨j, m⟩ _ ↦ ?_
    rw [← coe_pow, ← coe_pow, ← coe_pow, pow_add, mul_coe_eq_smul,
      mul_coe_eq_smul, mul_coe_eq_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul]
  have hmaps : ∀ jm ∈ Finset.Iic p.natDegree ×ˢ Finset.Iic p.natDegree,
      jm.1 + jm.2 ∈ Finset.range (2 * p.natDegree + 1) := by
    rintro ⟨j, m⟩ hjm
    rw [Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic] at hjm
    exact Finset.mem_range.mpr (by omega)
  have hfiber : star (p.eval (t : ℍ[ℝ])) * p.eval (t : ℍ[ℝ]) =
      ∑ k ∈ Finset.range (2 * p.natDegree + 1), companionCoeffQuat p k * (t : ℍ[ℝ]) ^ k := by
    rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [companionCoeffQuat_eq_sum_filter_product, Finset.sum_mul]
    exact Finset.sum_congr rfl fun jm hjm ↦ by rw [(Finset.mem_filter.mp hjm).2]
  have hcoe_eval : (((companionPoly p).eval t : ℝ) : ℍ[ℝ]) =
      star (p.eval (t : ℍ[ℝ])) * p.eval (t : ℍ[ℝ]) := by
    rw [hfiber, companionPoly_def, Polynomial.eval_finsetSum]
    have hsum_alg :
        (∑ k ∈ Finset.range (2 * p.natDegree + 1), companionCoeffQuat p k * (t : ℍ[ℝ]) ^ k) =
          ∑ k ∈ Finset.range (2 * p.natDegree + 1),
            algebraMap ℝ ℍ[ℝ] ((Polynomial.monomial k (companionCoeff p k)).eval t) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.eval_monomial, ← coe_companionCoeff, ← coe_pow, ← coe_mul]; rfl
    rw [hsum_alg, ← map_sum (algebraMap ℝ ℍ[ℝ])]; rfl
  have hnsq := congrArg QuaternionAlgebra.re hcoe_eval
  rwa [star_mul_self, re_coe, re_coe] at hnsq

/-- **Equality of the companion polynomial and the real discriminant polynomial**: for every simple
quaternionic polynomial $p \in \mathbb{H}[X]$, `companionPoly p = realDiscriminantPoly p`. -/
@[simp, grind =] theorem companionPoly_eq_realDiscriminantPoly (p : ℍ[ℝ][X]) :
    companionPoly p = realDiscriminantPoly p :=
  Polynomial.funext fun t ↦ by
    rw [eval_companionPoly_eq_normSq_eval, eval_realDiscriminantPoly_eq_normSq_eval]

/-- Extending scalars from $\mathbb{R}$ to $\mathbb{C}$ identifies `companionPoly p` with the
complex discriminant polynomial `discriminantPoly p`. -/
theorem map_companionPoly_eq_discriminantPoly (p : ℍ[ℝ][X]) :
    (companionPoly p).map (algebraMap ℝ ℂ) = discriminantPoly p := by
  rw [companionPoly_eq_realDiscriminantPoly, map_realDiscriminantPoly]

/-- Left-multiplying $p \in \mathbb{H}[X]$ by $c \in \mathbb{H}$ scales `companionPoly p` by
$\mathrm{normSq}(c)$. -/
theorem companionPoly_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X]) :
    companionPoly (Polynomial.C c * p) = Quaternion.normSq c • companionPoly p := by
  rw [companionPoly_eq_realDiscriminantPoly, companionPoly_eq_realDiscriminantPoly,
    realDiscriminantPoly_C_mul, Polynomial.smul_eq_C_mul]

/-- For every nonzero polynomial $p \in \mathbb{H}[X]$, `companionPoly p` has degree $2 \deg p$. -/
theorem natDegree_companionPoly {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (companionPoly p).natDegree = 2 * p.natDegree := by
  rw [companionPoly_eq_realDiscriminantPoly, natDegree_realDiscriminantPoly hp]

/-- The leading coefficient of `companionPoly p` equals $\mathrm{normSq}(p_n)$. -/
theorem leadingCoeff_companionPoly (p : ℍ[ℝ][X]) :
    (companionPoly p).leadingCoeff = Quaternion.normSq p.leadingCoeff := by
  rw [companionPoly_eq_realDiscriminantPoly, leadingCoeff_realDiscriminantPoly]

/-- For every nonzero polynomial $p \in \mathbb{H}[X]$, `companionPoly p` is nonzero. -/
theorem companionPoly_ne_zero {p : ℍ[ℝ][X]} (hp : p ≠ 0) : companionPoly p ≠ 0 := by
  rw [companionPoly_eq_realDiscriminantPoly]; exact realDiscriminantPoly_ne_zero hp

/-! ### 2. Pogorui–Shapiro / Janovská–Opfer power iteration and linear-form reduction -/

/-- Coupled real recurrence $(\alpha_j(x), \beta_j(x))_{j \in \mathbb{N}}$ of the Pogorui–Shapiro /
Janovská–Opfer power iteration (Equation `(3.6)`). -/
noncomputable def psAlphaBeta (x : ℍ[ℝ]) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | j + 1 =>
    (2 * x.re * (psAlphaBeta x j).1 + (psAlphaBeta x j).2,
      -Quaternion.normSq x * (psAlphaBeta x j).1)

@[simp, grind =] theorem psAlphaBeta_zero (x : ℍ[ℝ]) : psAlphaBeta x 0 = (0, 1) := (rfl)

@[simp, grind =] theorem psAlphaBeta_succ (x : ℍ[ℝ]) (j : ℕ) :
    psAlphaBeta x (j + 1) =
      (2 * x.re * (psAlphaBeta x j).1 + (psAlphaBeta x j).2,
        -Quaternion.normSq x * (psAlphaBeta x j).1) := (rfl)

/-- First real sequence $\alpha_j(x) \in \mathbb{R}$ in $x^j = \alpha_j(x)\,x + \beta_j(x)$
(Equation `(3.6)`). -/
noncomputable def psAlpha (x : ℍ[ℝ]) (j : ℕ) : ℝ := (psAlphaBeta x j).1

theorem psAlpha_def (x : ℍ[ℝ]) (j : ℕ) : psAlpha x j = (psAlphaBeta x j).1 := (rfl)

/-- Second real sequence $\beta_j(x) \in \mathbb{R}$ in $x^j = \alpha_j(x)\,x + \beta_j(x)$
(Equation `(3.6)`). -/
noncomputable def psBeta (x : ℍ[ℝ]) (j : ℕ) : ℝ := (psAlphaBeta x j).2

theorem psBeta_def (x : ℍ[ℝ]) (j : ℕ) : psBeta x j = (psAlphaBeta x j).2 := (rfl)

@[simp, grind =] theorem psAlpha_zero (x : ℍ[ℝ]) : psAlpha x 0 = 0 := (rfl)
@[simp, grind =] theorem psBeta_zero (x : ℍ[ℝ]) : psBeta x 0 = 1 := (rfl)

@[simp, grind =] theorem psAlpha_succ (x : ℍ[ℝ]) (j : ℕ) :
    psAlpha x (j + 1) = 2 * x.re * psAlpha x j + psBeta x j := (rfl)

@[simp, grind =] theorem psBeta_succ (x : ℍ[ℝ]) (j : ℕ) :
    psBeta x (j + 1) = -Quaternion.normSq x * psAlpha x j := (rfl)

/-- Value of $\alpha_1(x) = 1$. -/
@[grind =] theorem psAlpha_one (x : ℍ[ℝ]) : psAlpha x 1 = 1 := by
  change 2 * x.re * 0 + 1 = 1; ring

/-- Value of $\beta_1(x) = 0$. -/
@[grind =] theorem psBeta_one (x : ℍ[ℝ]) : psBeta x 1 = 0 := by
  change -Quaternion.normSq x * 0 = 0; ring

/-- Value of $\alpha_2(x) = 2\,\mathrm{Re}\,x$. -/
@[grind =] theorem psAlpha_two (x : ℍ[ℝ]) : psAlpha x 2 = 2 * x.re := by
  change 2 * x.re * psAlpha x 1 + psBeta x 1 = 2 * x.re; rw [psAlpha_one, psBeta_one]; ring

/-- Value of $\beta_2(x) = -|x|^2$. -/
@[grind =] theorem psBeta_two (x : ℍ[ℝ]) : psBeta x 2 = -Quaternion.normSq x := by
  change -Quaternion.normSq x * psAlpha x 1 = -Quaternion.normSq x; rw [psAlpha_one]; ring

/-- Quadratic minimal-polynomial identity for quaternions:
$x^2 = (2\,\mathrm{Re}\,x)\,x - \mathrm{normSq}(x)$ for every $x \in \mathbb{H}$. -/
theorem sq_eq_two_re_smul_sub_normSq (x : ℍ[ℝ]) :
    x ^ 2 = (2 * x.re) • x - ((Quaternion.normSq x : ℝ) : ℍ[ℝ]) := by
  ext <;> simp [sq, normSq_def'] <;> ring

/-- **Pogorui–Shapiro / Janovská–Opfer power decomposition** (Equation `(3.6)`):
for every quaternion $x \in \mathbb{H}$ and every $j \in \mathbb{N}$,
$x^j = \alpha_j(x)\,x + \beta_j(x)$. -/
theorem pow_eq_psAlpha_smul_add_psBeta (x : ℍ[ℝ]) (j : ℕ) :
    x ^ j = psAlpha x j • x + (psBeta x j : ℍ[ℝ]) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, ← sq, sq_eq_two_re_smul_sub_normSq, smul_sub,
      smul_smul, coe_mul_eq_smul, psAlpha_succ, psBeta_succ]
    ext <;> simp <;> ring

private lemma psAlphaBeta_eq_of_re_eq_and_normSq_eq {x y : ℍ[ℝ]} (hre : y.re = x.re)
    (hnsq : Quaternion.normSq y = Quaternion.normSq x) (j : ℕ) :
    psAlphaBeta y j = psAlphaBeta x j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [hre, hnsq, ih]

/-- Conjugacy invariance of `psAlphaBeta` on $[x]$. -/
theorem psAlphaBeta_eq_of_mem_conjClass {x y : ℍ[ℝ]} (hy : y ∈ conjClass x) (j : ℕ) :
    psAlphaBeta y j = psAlphaBeta x j := by
  obtain ⟨hre, hnsq⟩ := mem_conjClass_iff_re_eq_and_normSq_eq.mp hy
  exact psAlphaBeta_eq_of_re_eq_and_normSq_eq hre hnsq j

/-- Conjugacy invariance of `psAlpha`: if $y \in [x]$, then
$\alpha_j(y) = \alpha_j(x)$ for all $j \in \mathbb{N}$. -/
theorem psAlpha_eq_of_mem_conjClass {x y : ℍ[ℝ]} (hy : y ∈ conjClass x) (j : ℕ) :
    psAlpha y j = psAlpha x j :=
  congrArg Prod.fst (psAlphaBeta_eq_of_mem_conjClass hy j)

/-- Conjugacy invariance of `psBeta`: if $y \in [x]$, then
$\beta_j(y) = \beta_j(x)$ for all $j \in \mathbb{N}$. -/
theorem psBeta_eq_of_mem_conjClass {x y : ℍ[ℝ]} (hy : y ∈ conjClass x) (j : ℕ) :
    psBeta y j = psBeta x j :=
  congrArg Prod.snd (psAlphaBeta_eq_of_mem_conjClass hy j)

@[simp, grind =] theorem psAlpha_star (x : ℍ[ℝ]) (j : ℕ) : psAlpha (star x) j = psAlpha x j :=
  psAlpha_eq_of_mem_conjClass (star_mem_conjClass x) j

@[simp, grind =] theorem psBeta_star (x : ℍ[ℝ]) (j : ℕ) : psBeta (star x) j = psBeta x j :=
  psBeta_eq_of_mem_conjClass (star_mem_conjClass x) j

/-- First Janovská–Opfer auxiliary quaternion sum
$A(x) = \sum_{j=0}^{n} q_j \alpha_j(x) \in \mathbb{H}$ (Equation `(3.7)`). -/
noncomputable def joA (p : ℍ[ℝ][X]) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * (psAlpha x j : ℍ[ℝ])

theorem joA_def (p : ℍ[ℝ][X]) (x : ℍ[ℝ]) :
    joA p x = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * (psAlpha x j : ℍ[ℝ]) := (rfl)

/-- Second Janovská–Opfer auxiliary quaternion sum
$B(x) = \sum_{j=0}^{n} q_j \beta_j(x) \in \mathbb{H}$ (Equation `(3.7)`). -/
noncomputable def joB (p : ℍ[ℝ][X]) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * (psBeta x j : ℍ[ℝ])

theorem joB_def (p : ℍ[ℝ][X]) (x : ℍ[ℝ]) :
    joB p x = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * (psBeta x j : ℍ[ℝ]) := (rfl)

/-- Real scalar-multiplication form $A(x) = \sum_{j=0}^{n} \alpha_j(x) \cdot q_j$. -/
theorem joA_eq_sum_smul (p : ℍ[ℝ][X]) (x : ℍ[ℝ]) :
    joA p x = ∑ j ∈ Finset.range (p.natDegree + 1), psAlpha x j • p.coeff j := by
  rw [joA_def]
  exact Finset.sum_congr rfl fun j _ ↦ mul_coe_eq_smul (psAlpha x j) (p.coeff j)

/-- Real scalar-multiplication form $B(x) = \sum_{j=0}^{n} \beta_j(x) \cdot q_j$. -/
theorem joB_eq_sum_smul (p : ℍ[ℝ][X]) (x : ℍ[ℝ]) :
    joB p x = ∑ j ∈ Finset.range (p.natDegree + 1), psBeta x j • p.coeff j := by
  rw [joB_def]
  exact Finset.sum_congr rfl fun j _ ↦ mul_coe_eq_smul (psBeta x j) (p.coeff j)

@[simp, grind =] theorem joA_zero (x : ℍ[ℝ]) : joA 0 x = 0 := by simp [joA_def]
@[simp, grind =] theorem joB_zero (x : ℍ[ℝ]) : joB 0 x = 0 := by simp [joB_def]

@[simp, grind =] theorem joA_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X]) (x : ℍ[ℝ]) :
    joA (Polynomial.C c * p) x = c * joA p x := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [joA_def, joA_def, Polynomial.natDegree_C_mul hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_C_mul, mul_assoc]

@[simp, grind =] theorem joB_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X]) (x : ℍ[ℝ]) :
    joB (Polynomial.C c * p) x = c * joB p x := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [joB_def, joB_def, Polynomial.natDegree_C_mul hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_C_mul, mul_assoc]

/-- **Janovská–Opfer linear-form evaluation identity** (Equation `(3.7)`): for every
simple quaternionic polynomial $p \in \mathbb{H}[X]$ and every $x \in \mathbb{H}$,
$p(x) = A(x)\,x + B(x)$. -/
theorem eval_eq_joA_mul_add_joB (p : ℍ[ℝ][X]) (x : ℍ[ℝ]) :
    p.eval x = joA p x * x + joB p x := by
  rw [Polynomial.eval_eq_sum_range, joA_def, joB_def, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_eq_psAlpha_smul_add_psBeta, mul_add, ← coe_mul_eq_smul, mul_assoc]

/-- Conjugacy invariance of `joA`: if $y \in [x]$, then $A(y) = A(x)$. -/
theorem joA_eq_of_mem_conjClass (p : ℍ[ℝ][X]) {x y : ℍ[ℝ]} (hy : y ∈ conjClass x) :
    joA p y = joA p x := by
  rw [joA_def, joA_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [psAlpha_eq_of_mem_conjClass hy j]

/-- Conjugacy invariance of `joB`: if $y \in [x]$, then $B(y) = B(x)$. -/
theorem joB_eq_of_mem_conjClass (p : ℍ[ℝ][X]) {x y : ℍ[ℝ]} (hy : y ∈ conjClass x) :
    joB p y = joB p x := by
  rw [joB_def, joB_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [psBeta_eq_of_mem_conjClass hy j]

/-- Complex conjugation preserves `joA p (ofComplex z)`. -/
theorem joA_ofComplex_star (p : ℍ[ℝ][X]) (z : ℂ) :
    joA p (ofComplex (star z)) = joA p (ofComplex z) :=
  joA_eq_of_mem_conjClass p (conjClass_ofComplex_star z ▸ self_mem_conjClass _)

/-- Complex conjugation preserves `joB p (ofComplex z)`. -/
theorem joB_ofComplex_star (p : ℍ[ℝ][X]) (z : ℂ) :
    joB p (ofComplex (star z)) = joB p (ofComplex z) :=
  joB_eq_of_mem_conjClass p (conjClass_ofComplex_star z ▸ self_mem_conjClass _)

/-! ### 3. Algorithm 1 soundness, completeness, and real-coefficient shortcut -/

/-- **Step 1 normalization properties in Algorithm 1**: for every simple quaternionic polynomial
$p \in \mathbb{H}[X]$, `p' := normalizeConst p` has constant term $0$ or $1$, its derived
polynomials satisfy $(f_1(0) = 0 \vee f_1(0) = 1)$ and $f_2(0) = 0$, every coefficient of
`discriminantPoly p'` is real, and `zeroSet p' = zeroSet p`. -/
theorem algorithm1_step1_normalized (p : ℍ[ℝ][X]) :
    let p' := normalizeConst p
    (p'.coeff 0 = 0 ∨ p'.coeff 0 = 1) ∧
      ((derivedFst p').coeff 0 = 0 ∨ (derivedFst p').coeff 0 = 1) ∧
      (derivedSnd p').coeff 0 = 0 ∧
      (∀ k, ((discriminantPoly p').coeff k).im = 0) ∧
      zeroSet p' = zeroSet p := by
  intro p'; have hc := coeff_zero_normalizeConst p
  exact ⟨hc, hc.elim (fun h0 ↦ Or.inl (by simp [p', h0])) (fun h1 ↦ Or.inr (by simp [p', h1])),
    hc.elim (fun h0 ↦ by simp [p', h0]) (fun h1 ↦ by simp [p', h1]),
    im_coeff_discriminantPoly p', zeroSet_normalizeConst p⟩

/-- **Step 2 real-coefficient shortcut in Algorithm 1**: when every coefficient of $p \in
\mathbb{H}[X]$ is real ($\forall k,\; p_k \in \mathbb{R} \subseteq \mathbb{H}$), every root
$\eta \in \mathbb{C}$ of `discriminantPoly (normalizeConst p)` automatically satisfies
`IsDerivedCommonZero (normalizeConst p) η` (so $T_2 = \varnothing$). -/
theorem algorithm1_isDerivedCommonZero_of_coeff_real {p : ℍ[ℝ][X]}
    (hreal : ∀ k, p.coeff k ∈ Set.range (algebraMap ℝ ℍ[ℝ])) {η : ℂ}
    (hroot : (discriminantPoly (normalizeConst p)).eval η = 0) :
    IsDerivedCommonZero (normalizeConst p) η := by
  have hf₂ : derivedSnd p = 0 := by
    ext k; rw [coeff_derivedSnd, mem_range_algebraMap_iff_eq_coe_re.mp (hreal k), cSnd_coe,
      Polynomial.coeff_zero]
  have hf₁c : derivedFstConj p = derivedFst p := by
    ext k; rw [coeff_derivedFstConj, coeff_derivedFst,
      mem_range_algebraMap_iff_eq_coe_re.mp (hreal k), cFst_coe, Complex.star_def,
      Complex.conj_ofReal]
  have hdisc_p : (discriminantPoly p).eval η = 0 := by
    obtain ⟨c, hc, hcp⟩ := exists_ne_zero_C_mul_eq_normalizeConst p
    rw [← hcp, discriminantPoly_C_mul, Polynomial.eval_mul, Polynomial.eval_C] at hroot
    refine (mul_eq_zero.mp hroot).resolve_left ?_
    rwa [Complex.ofReal_eq_zero, normSq_eq_zero]
  have hf₁_eval : (derivedFst p).eval η = 0 := by
    rwa [eval_discriminantPoly, hf₁c, hf₂, Polynomial.eval_zero, zero_mul, add_zero,
      mul_self_eq_zero] at hdisc_p
  rw [isDerivedCommonZero_normalizeConst, isDerivedCommonZero_iff, hf₁c, hf₂, derivedSndConj_def,
    hf₂, map_zero]
  simp [hf₁_eval]

/-- **Step 2 distinct-root existence for Algorithm 1**: for every nonzero simple quaternionic
polynomial $p \in \mathbb{H}[X]$, the distinct roots of `discriminantPoly (normalizeConst p)` split
into distinct real roots $\xi_1, \ldots, \xi_s$ and pairwise non-conjugate distinct nonreal complex
roots $\eta_1, \ldots, \eta_k$ together with their conjugates $\bar{\eta}_1, \ldots,
\bar{\eta}_k$. -/
theorem algorithm1_exists_distinct_roots {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    ∃ (s k : ℕ) (ξ : Fin s → ℝ) (η : Fin k → ℂ),
      Function.Injective ξ ∧
        (∀ j, (η j).im ≠ 0) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → η j₁ ≠ η j₂ ∧ η j₁ ≠ star (η j₂)) ∧
        (∀ z : ℂ, z ∈ (discriminantPoly (normalizeConst p)).roots ↔
          (∃ i, z = (ξ i : ℂ)) ∨ (∃ j, z = η j ∨ z = star (η j))) := by
  have hp' : normalizeConst p ≠ 0 := mt normalizeConst_eq_zero_iff.mp hp
  obtain ⟨s, k, ξ, r, η, m, hfac⟩ := exists_isDiscriminantFactorization hp'
  obtain ⟨hξ_inj, _, hη_im, hη_sep, _, _⟩ := isDiscriminantFactorization_iff.mp hfac
  refine ⟨s, k, ξ, η, hξ_inj, hη_im, hη_sep, fun z ↦ ?_⟩
  rw [Polynomial.mem_roots (discriminantPoly_ne_zero hp'), Polynomial.IsRoot.def]
  exact hfac.eval_discriminantPoly_eq_zero_iff hp' z

/-- **Soundness and completeness of Algorithm 1 (Steps 1–3)**: for any nonzero simple quaternionic
polynomial $p \in \mathbb{H}[X]$ and any Step 2 enumeration $\xi : \mathrm{Fin}\;s \to \mathbb{R}$,
$\eta : \mathrm{Fin}\;k \to \mathbb{C}$ of the real and nonreal roots of
`discriminantPoly (normalizeConst p)`, partitioning $\{0, \ldots, k - 1\}$ into
$T_1 = \{j \mid \mathrm{IsDerivedCommonZero}\;(\mathrm{normalizeConst}\;p)\;(\eta_j)\}$ and
$T_2 = \{j \mid \neg\,\mathrm{IsDerivedCommonZero}\;(\mathrm{normalizeConst}\;p)\;(\eta_j)\}$
recovers `zeroSet p`, `isolatedZeroSet p`, and `sphericalZeroSet p`. -/
theorem algorithm1_zeroSet_eq {p : ℍ[ℝ][X]} (hp : p ≠ 0) {s k : ℕ} {ξ : Fin s → ℝ}
    {η : Fin k → ℂ} (hη_im : ∀ j, (η j).im ≠ 0)
    (hroots : ∀ z : ℂ, z ∈ (discriminantPoly (normalizeConst p)).roots ↔
      (∃ i, z = (ξ i : ℂ)) ∨ (∃ j, z = η j ∨ z = star (η j))) :
    let p' := normalizeConst p
    let T₁ : Set (Fin k) := {j | IsDerivedCommonZero p' (η j)}
    let T₂ : Set (Fin k) := {j | ¬ IsDerivedCommonZero p' (η j)}
    zeroSet p =
        Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪
          (⋃ j ∈ T₂, {isolatedRootFormula p' (η j)}) ∪
          (⋃ j ∈ T₁, conjClass (ofComplex (η j))) ∧
      isolatedZeroSet p =
        Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪ (⋃ j ∈ T₂, {isolatedRootFormula p' (η j)}) ∧
      sphericalZeroSet p = ⋃ j ∈ T₁, conjClass (ofComplex (η j)) := by
  intro p' T₁ T₂
  have hdisc_ne : discriminantPoly p' ≠ 0 :=
    discriminantPoly_ne_zero (mt normalizeConst_eq_zero_iff.mp hp)
  have hev_iff : ∀ z : ℂ, (discriminantPoly p').eval z = 0 ↔
      (∃ i, z = (ξ i : ℂ)) ∨ (∃ j, z = η j ∨ z = star (η j)) := fun z ↦
    (Polynomial.mem_roots hdisc_ne).symm.trans (hroots z)
  have hη_root : ∀ j : Fin k, (discriminantPoly p').eval (η j) = 0 := fun j ↦
    (hev_iff (η j)).mpr (Or.inr ⟨j, Or.inl rfl⟩)
  have hξ_root : ∀ i : Fin s, p'.eval (ξ i : ℍ[ℝ]) = 0 := fun i ↦
    eval_discriminantPoly_coe_real_eq_zero_iff.mp ((hev_iff (ξ i : ℂ)).mpr (Or.inl ⟨i, rfl⟩))
  let Rset : Set ℍ[ℝ] := Set.range (fun i ↦ (ξ i : ℍ[ℝ]))
  let Iset : Set ℍ[ℝ] := ⋃ j ∈ T₂, {isolatedRootFormula p' (η j)}
  let Sset : Set ℍ[ℝ] := ⋃ j ∈ T₁, conjClass (ofComplex (η j))
  have hzero : zeroSet p' = (Rset ∪ Iset) ∪ Sset := by
    ext x
    simp only [Rset, Iset, Sset, mem_zeroSet_iff, Set.mem_union, Set.mem_range, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases mem_zeroSet_imp_real_or_conjClass_root hx with
        ⟨_, hreal_root, hxe⟩ | ⟨_, hηpos, hconj, hroot_w, _⟩
      · have hc_root : (discriminantPoly p').eval (x.re : ℂ) = 0 := by
          rw [← coe_eval_realDiscriminantPoly, hreal_root, Complex.ofReal_zero]
        rcases (hev_iff (x.re : ℂ)).mp hc_root with ⟨i, hi⟩ | ⟨j, hj | hj⟩
        · exact Or.inl (Or.inl ⟨i, by rw [← Complex.ofReal_injective hi, ← hxe]⟩)
        · exact absurd (by simpa using (congrArg Complex.im hj).symm) (hη_im j)
        · have him := congrArg Complex.im hj
          simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im, zero_eq_neg] at him
          exact absurd him (hη_im j)
      · rcases (hev_iff ⟨x.re, ‖x.im‖⟩).mp hroot_w with ⟨i, hi⟩ | ⟨j, hj⟩
        · have him := congrArg Complex.im hi; simp only [Complex.ofReal_im] at him; linarith
        · have hmemj : x ∈ conjClass (ofComplex (η j)) :=
            hj.elim (fun h ↦ h ▸ hconj) (fun h ↦ by rwa [← conjClass_ofComplex_star, ← h])
          by_cases hjT₁ : IsDerivedCommonZero p' (η j)
          · exact Or.inr ⟨j, hjT₁, hmemj⟩
          · exact Or.inl (Or.inr ⟨j, hjT₁, eq_of_mem_conjClass_of_eval_eq_zero hjT₁ hmemj hx
              (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j) hjT₁).1
              (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j) hjT₁).2⟩)
    · rintro ((⟨i, rfl⟩ | ⟨j, hjT₂, rfl⟩) | ⟨j, hjT₁, hxj⟩)
      · exact hξ_root i
      · exact (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j) hjT₂).2
      · exact eval_eq_zero_of_isDerivedCommonZero_of_mem_conjClass hjT₁ hxj
  have hdisj : Disjoint (Rset ∪ Iset) Sset := by
    refine Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun x hxR hxS ↦ ?_,
      Set.disjoint_left.mpr fun x hxI hxS ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := hxR; simp only [Sset, Set.mem_iUnion, exists_prop] at hxS
      obtain ⟨j, _, hxj⟩ := hxS
      exact Set.disjoint_left.mp (disjoint_conjClass_ofComplex_range_algebraMap (hη_im j))
        hxj (coe_mem_range_algebraMap (ξ i))
    · simp only [Iset, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hxI
      simp only [Sset, Set.mem_iUnion, exists_prop] at hxS
      obtain ⟨j₁, hj₁, rfl⟩ := hxI; obtain ⟨j₂, hj₂, hmem₂⟩ := hxS
      have hmem₁ := (isolatedRootFormula_mem_conjClass_and_eval_eq_zero (hη_root j₁) hj₁).1
      have heq_cls : conjClass (ofComplex (η j₁)) = conjClass (ofComplex (η j₂)) := by
        rw [← conjClass_eq_of_mem hmem₁, conjClass_eq_of_mem hmem₂]
      rcases conjClass_ofComplex_eq_iff.mp heq_cls with heq | hconj
      · exact hj₁ (heq ▸ hj₂)
      · exact hj₁ (hconj ▸ isDerivedCommonZero_star_iff.mpr hj₂)
  have hfin : (Rset ∪ Iset).Finite := (Set.finite_range _).union
    ((Set.finite_range fun j ↦ isolatedRootFormula p' (η j)).subset fun x hx ↦ by
      simp only [Iset, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hx
      obtain ⟨j, _, rfl⟩ := hx; exact ⟨j, rfl⟩)
  have hS : ∀ z ∈ Sset, z ∉ Set.range (algebraMap ℝ ℍ[ℝ]) ∧ conjClass z ⊆ Sset := fun z hz ↦ by
    simp only [Sset, Set.mem_iUnion, exists_prop] at hz; obtain ⟨j, hj, hmem⟩ := hz
    refine ⟨not_mem_range_algebraMap_of_mem_conjClass
      (mt ofComplex_mem_range_algebraMap_iff.mp (hη_im j)) hmem, fun w hw ↦ ?_⟩
    rw [conjClass_eq_of_mem hmem] at hw; simp only [Sset, Set.mem_iUnion, exists_prop]
    exact ⟨j, hj, hw⟩
  obtain ⟨hsph, hiso⟩ := sphericalZeroSet_and_isolatedZeroSet_of_zeroSet_eq_union hzero hdisj
    hfin hS
  rw [← zeroSet_normalizeConst p, ← isolatedZeroSet_normalizeConst p,
    ← sphericalZeroSet_normalizeConst p]
  exact ⟨hzero, hiso, hsph⟩

/-- **Algorithm 1 with real-coefficient shortcut**: when $p \neq 0$ has real coefficients, $T_2 =
\varnothing$, $T_1 = \mathrm{univ}$, and `zeroSet p` is directly
$\{\xi_1, \ldots, \xi_s\} \cup \bigcup_{j} [\eta_j]$ without evaluating $f_1, f_2$ on $\eta_j$. -/
theorem algorithm1_zeroSet_eq_of_coeff_real {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    (hreal : ∀ k, p.coeff k ∈ Set.range (algebraMap ℝ ℍ[ℝ])) {s k : ℕ} {ξ : Fin s → ℝ}
    {η : Fin k → ℂ} (hη_im : ∀ j, (η j).im ≠ 0)
    (hroots : ∀ z : ℂ, z ∈ (discriminantPoly (normalizeConst p)).roots ↔
      (∃ i, z = (ξ i : ℂ)) ∨ (∃ j, z = η j ∨ z = star (η j))) :
    {j : Fin k | ¬ IsDerivedCommonZero (normalizeConst p) (η j)} = ∅ ∧
      zeroSet p = Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∪ ⋃ j, conjClass (ofComplex (η j)) ∧
      isolatedZeroSet p = Set.range (fun i ↦ (ξ i : ℍ[ℝ])) ∧
      sphericalZeroSet p = ⋃ j, conjClass (ofComplex (η j)) := by
  have hdisc_ne : discriminantPoly (normalizeConst p) ≠ 0 :=
    discriminantPoly_ne_zero (mt normalizeConst_eq_zero_iff.mp hp)
  have hT₁_all : ∀ j : Fin k, IsDerivedCommonZero (normalizeConst p) (η j) := fun j ↦
    algorithm1_isDerivedCommonZero_of_coeff_real hreal
      ((Polynomial.mem_roots hdisc_ne).mp ((hroots (η j)).mpr (Or.inr ⟨j, Or.inl rfl⟩)))
  have hT₂_empty : {j : Fin k | ¬ IsDerivedCommonZero (normalizeConst p) (η j)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun j hj ↦ hj (hT₁_all j)
  have hT₁_univ : {j : Fin k | IsDerivedCommonZero (normalizeConst p) (η j)} = Set.univ :=
    Set.eq_univ_of_forall hT₁_all
  obtain ⟨hz, hi, hs⟩ := algorithm1_zeroSet_eq hp hη_im hroots
  rw [hT₂_empty, hT₁_univ] at hz; rw [hT₂_empty] at hi; rw [hT₁_univ] at hs
  simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty,
    Set.mem_univ, Set.iUnion_true] at hz hi hs
  exact ⟨hT₂_empty, hz, hi, hs⟩

/-! ### 4. Algorithm 2 definitions, key algebraic theorem, completeness, and radicand misprint -/

/-- Monic left-normalization $p_m(X) = q_n^{-1} p(X) \in \mathbb{H}[X]$ of a simple quaternionic
polynomial $p \in \mathbb{H}[X]$ (Step 1 of Algorithm 2). -/
noncomputable def normalizeMonic (p : ℍ[ℝ][X]) : ℍ[ℝ][X] := Polynomial.C p.leadingCoeff⁻¹ * p

theorem normalizeMonic_def (p : ℍ[ℝ][X]) :
    normalizeMonic p = Polynomial.C p.leadingCoeff⁻¹ * p := (rfl)

@[simp, grind =] theorem normalizeMonic_zero : normalizeMonic 0 = 0 := by simp [normalizeMonic_def]

/-- For every nonzero polynomial $p \in \mathbb{H}[X]$, `normalizeMonic p` is monic. -/
theorem normalizeMonic_monic {p : ℍ[ℝ][X]} (hp : p ≠ 0) : (normalizeMonic p).Monic := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, normalizeMonic_def,
    Polynomial.natDegree_C_mul (inv_ne_zero hlc), Polynomial.coeff_C_mul,
    ← Polynomial.leadingCoeff, inv_mul_cancel₀ hlc]

@[simp, grind =] theorem natDegree_normalizeMonic (p : ℍ[ℝ][X]) :
    (normalizeMonic p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [normalizeMonic_def,
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))]

@[simp, grind =] theorem normalizeMonic_eq_zero_iff {p : ℍ[ℝ][X]} :
    normalizeMonic p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by_contra fun hp ↦ (normalizeMonic_monic hp).ne_zero h, fun h ↦ by simp [h]⟩

/-- Monic left-normalization preserves the quaternionic zero set `zeroSet p`. -/
@[simp, grind =] theorem zeroSet_normalizeMonic (p : ℍ[ℝ][X]) :
    zeroSet (normalizeMonic p) = zeroSet p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [normalizeMonic_def, zeroSet_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))]

@[simp, grind =] theorem sphericalZeroSet_normalizeMonic (p : ℍ[ℝ][X]) :
    sphericalZeroSet (normalizeMonic p) = sphericalZeroSet p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [normalizeMonic_def,
      sphericalZeroSet_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))]

@[simp, grind =] theorem isolatedZeroSet_normalizeMonic (p : ℍ[ℝ][X]) :
    isolatedZeroSet (normalizeMonic p) = isolatedZeroSet p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [normalizeMonic_def,
      isolatedZeroSet_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))]

@[grind =] theorem isDerivedCommonZero_normalizeMonic (p : ℍ[ℝ][X]) (η : ℂ) :
    IsDerivedCommonZero (normalizeMonic p) η ↔ IsDerivedCommonZero p η := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [normalizeMonic_def,
      isDerivedCommonZero_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))]

/-- For every nonzero $p \in \mathbb{H}[X]$, `companionPoly (normalizeMonic p)` is monic. -/
theorem companionPoly_normalizeMonic_monic {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (companionPoly (normalizeMonic p)).Monic := by
  rw [Polynomial.Monic.def, leadingCoeff_companionPoly, (normalizeMonic_monic hp).leadingCoeff,
    map_one]

/-- The Janovská–Opfer auxiliary quaternion $v = \overline{A(z)}\,B(z) \in \mathbb{H}$ evaluated at
$z \in \mathbb{C} \subseteq \mathbb{H}$ (Step 3(c) of Algorithm 2). -/
noncomputable def joV (p : ℍ[ℝ][X]) (z : ℂ) : ℍ[ℝ] :=
  star (joA p (ofComplex z)) * joB p (ofComplex z)

theorem joV_def (p : ℍ[ℝ][X]) (z : ℂ) :
    joV p z = star (joA p (ofComplex z)) * joB p (ofComplex z) := (rfl)

@[simp, grind =] theorem joV_zero (z : ℂ) : joV 0 z = 0 := by simp [joV_def]

/-- Left-multiplying $p \in \mathbb{H}[X]$ by $c \in \mathbb{H}$ scales `joV p z` by
$\mathrm{normSq}(c)$. -/
theorem joV_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X]) (z : ℂ) :
    joV (Polynomial.C c * p) z = Quaternion.normSq c • joV p z := by
  rw [joV_def, joV_def, joA_C_mul, joB_C_mul, star_mul, mul_assoc,
    ← mul_assoc (star c) c (joB p (ofComplex z)), star_mul_self, coe_mul_eq_smul,
    mul_smul_comm]

/-- Complex conjugation leaves `joV p z` unchanged. -/
theorem joV_star (p : ℍ[ℝ][X]) (z : ℂ) : joV p (star z) = joV p z := by
  rw [joV_def, joV_def, joA_ofComplex_star, joB_ofComplex_star]

/-- Euclidean norm $|w| = \sqrt{v_2^2 + v_3^2 + v_4^2}$ of the imaginary components of
`joV p z` (Step 3(e) of Algorithm 2). -/
noncomputable def joNormW (p : ℍ[ℝ][X]) (z : ℂ) : ℝ :=
  Real.sqrt ((joV p z).imI ^ 2 + (joV p z).imJ ^ 2 + (joV p z).imK ^ 2)

theorem joNormW_def (p : ℍ[ℝ][X]) (z : ℂ) :
    joNormW p z = Real.sqrt ((joV p z).imI ^ 2 + (joV p z).imJ ^ 2 + (joV p z).imK ^ 2) := (rfl)

/-- `joNormW p z` coincides with `‖(joV p z).im‖`. -/
theorem joNormW_eq_norm_im (p : ℍ[ℝ][X]) (z : ℂ) : joNormW p z = ‖(joV p z).im‖ := by
  rw [joNormW_def, norm_eq_sqrt_real_inner, inner_self, normSq_def']; congr 1; simp [pow_two]

/-- Nonnegativity of `joNormW`. -/
theorem joNormW_nonneg (p : ℍ[ℝ][X]) (z : ℂ) : 0 ≤ joNormW p z := Real.sqrt_nonneg _

/-- Closed-form isolated root formula
$\langle \mathrm{Re}(z),\; -(|\mathrm{Im}(z)| / |w|)\,v_2,\; -(|\mathrm{Im}(z)| / |w|)\,v_3,\;
-(|\mathrm{Im}(z)| / |w|)\,v_4 \rangle \in \mathbb{H}$ of Janovská and Opfer
(Equation `(3.8)`, Step 3(e) of Algorithm 2). -/
noncomputable def joIsolatedZero (p : ℍ[ℝ][X]) (z : ℂ) : ℍ[ℝ] :=
  ⟨z.re, -(|z.im| / joNormW p z) * (joV p z).imI,
    -(|z.im| / joNormW p z) * (joV p z).imJ,
    -(|z.im| / joNormW p z) * (joV p z).imK⟩

theorem joIsolatedZero_def (p : ℍ[ℝ][X]) (z : ℂ) :
    joIsolatedZero p z =
      ⟨z.re, -(|z.im| / joNormW p z) * (joV p z).imI,
        -(|z.im| / joNormW p z) * (joV p z).imJ,
        -(|z.im| / joNormW p z) * (joV p z).imK⟩ := (rfl)

@[simp, grind =] theorem re_joIsolatedZero (p : ℍ[ℝ][X]) (z : ℂ) :
    (joIsolatedZero p z).re = z.re := (rfl)
@[simp, grind =] theorem imI_joIsolatedZero (p : ℍ[ℝ][X]) (z : ℂ) :
    (joIsolatedZero p z).imI = -(|z.im| / joNormW p z) * (joV p z).imI := (rfl)
@[simp, grind =] theorem imJ_joIsolatedZero (p : ℍ[ℝ][X]) (z : ℂ) :
    (joIsolatedZero p z).imJ = -(|z.im| / joNormW p z) * (joV p z).imJ := (rfl)
@[simp, grind =] theorem imK_joIsolatedZero (p : ℍ[ℝ][X]) (z : ℂ) :
    (joIsolatedZero p z).imK = -(|z.im| / joNormW p z) * (joV p z).imK := (rfl)

/-- **Core algebraic identity behind Algorithm 2**: if $x_0 \in [z]$ is any root of $p \in
\mathbb{H}[X]$ in the conjugacy class of $\iota_{\mathbb{C}}(z)$, then
$B(z) = -A(z)\,x_0$ and $v = \overline{A(z)}\,B(z) = -\mathrm{normSq}(A(z)) \cdot x_0$. -/
theorem joV_eq_neg_normSq_joA_smul_root {p : ℍ[ℝ][X]} {z : ℂ} {x₀ : ℍ[ℝ]}
    (hx₀_mem : x₀ ∈ conjClass (ofComplex z)) (hx₀_eval : p.eval x₀ = 0) :
    joV p z = -(Quaternion.normSq (joA p (ofComplex z))) • x₀ := by
  have hlin : joA p (ofComplex z) * x₀ + joB p (ofComplex z) = 0 := by
    rw [← joA_eq_of_mem_conjClass p hx₀_mem, ← joB_eq_of_mem_conjClass p hx₀_mem,
      ← eval_eq_joA_mul_add_joB, hx₀_eval]
  rw [joV_def, eq_neg_of_add_eq_zero_right hlin, mul_neg, ← mul_assoc, star_mul_self,
    coe_mul_eq_smul, neg_smul]

private lemma exists_mem_conjClass_and_eval_eq_zero_of_companion_root {p : ℍ[ℝ][X]} {z : ℂ}
    (hroot : ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0) :
    ∃ x₀ ∈ conjClass (ofComplex z), p.eval x₀ = 0 := by
  rw [map_companionPoly_eq_discriminantPoly] at hroot
  by_cases hcz : IsDerivedCommonZero p z
  · exact ⟨ofComplex z, self_mem_conjClass _,
      eval_eq_zero_of_isDerivedCommonZero_of_mem_conjClass hcz (self_mem_conjClass _)⟩
  · obtain ⟨hmem, heval⟩ := isolatedRootFormula_mem_conjClass_and_eval_eq_zero hroot hcz
    exact ⟨isolatedRootFormula p z, hmem, heval⟩

/-- For any nonreal $z \in \mathbb{C}$ ($\mathrm{Im}(z) \neq 0$), simultaneous vanishing
$A(z) = 0 \wedge B(z) = 0$ is equivalent to `IsDerivedCommonZero p z`. -/
theorem joA_eq_zero_and_joB_eq_zero_iff_isDerivedCommonZero {p : ℍ[ℝ][X]} {z : ℂ}
    (hz : z.im ≠ 0) :
    joA p (ofComplex z) = 0 ∧ joB p (ofComplex z) = 0 ↔ IsDerivedCommonZero p z := by
  have hstar_mem : ofComplex (star z) ∈ conjClass (ofComplex z) :=
    conjClass_ofComplex_star z ▸ self_mem_conjClass _
  have hdiff_ne : ofComplex z - ofComplex (star z) ≠ 0 := fun h0 ↦ by
    have him : z.im = -z.im := by simpa using congrArg QuaternionAlgebra.imI (sub_eq_zero.mp h0)
    exact hz (by linarith)
  constructor
  · rintro ⟨hA, hB⟩; by_contra hnot
    have hev : ∀ x ∈ conjClass (ofComplex z), p.eval x = 0 := fun x hx ↦ by
      rw [eval_eq_joA_mul_add_joB, joA_eq_of_mem_conjClass p hx, joB_eq_of_mem_conjClass p hx,
        hA, hB, zero_mul, add_zero]
    exact hdiff_ne (sub_eq_zero.mpr (eq_of_mem_conjClass_of_eval_eq_zero hnot
      (self_mem_conjClass _) (hev _ (self_mem_conjClass _)) hstar_mem (hev _ hstar_mem)))
  · intro hcz
    have he₁ : p.eval (ofComplex z) = 0 :=
      eval_eq_zero_of_isDerivedCommonZero_of_mem_conjClass hcz (self_mem_conjClass _)
    have he₂ : p.eval (ofComplex (star z)) = 0 :=
      eval_eq_zero_of_isDerivedCommonZero_of_mem_conjClass hcz hstar_mem
    rw [eval_eq_joA_mul_add_joB] at he₁
    rw [eval_eq_joA_mul_add_joB, joA_ofComplex_star, joB_ofComplex_star] at he₂
    have hmul : joA p (ofComplex z) * (ofComplex z - ofComplex (star z)) = 0 := by
      rw [mul_sub]
      exact sub_eq_zero.mpr ((eq_neg_of_add_eq_zero_left he₁).trans
        (eq_neg_of_add_eq_zero_left he₂).symm)
    have hA : joA p (ofComplex z) = 0 := (mul_eq_zero.mp hmul).resolve_right hdiff_ne
    rw [hA, zero_mul, zero_add] at he₁; exact ⟨hA, he₁⟩

/-- For any nonreal root $z \in \mathbb{C}$ of the companion polynomial of $p$,
$v = \overline{A(z)}\,B(z) = 0$ if and only if $A(z) = 0$ and $B(z) = 0$. -/
theorem joV_eq_zero_iff_joA_eq_zero_and_joB_eq_zero {p : ℍ[ℝ][X]} {z : ℂ} (hz : z.im ≠ 0)
    (hroot : ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0) :
    joV p z = 0 ↔ joA p (ofComplex z) = 0 ∧ joB p (ofComplex z) = 0 := by
  refine ⟨fun hv ↦ ?_, fun ⟨hA, hB⟩ ↦ by rw [joV_def, hA, hB, star_zero, zero_mul]⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eval⟩ := exists_mem_conjClass_and_eval_eq_zero_of_companion_root hroot
  have hx₀_ne : x₀ ≠ 0 := fun hx0 ↦ by
    have hnsq := (mem_conjClass_iff_re_eq_and_normSq_eq.mp hx₀_mem).2
    rw [hx0, map_zero, normSq_def'] at hnsq
    have hnsq' : 0 = z.re ^ 2 + z.im ^ 2 := by simpa using hnsq
    exact hz (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg z.re]) (sq_nonneg z.im)))
  rw [joV_eq_neg_normSq_joA_smul_root hx₀_mem hx₀_eval, smul_eq_zero, neg_eq_zero,
    normSq_eq_zero] at hv
  have hA : joA p (ofComplex z) = 0 := hv.resolve_right hx₀_ne
  have hlin := eval_eq_joA_mul_add_joB p x₀
  rw [hx₀_eval, joA_eq_of_mem_conjClass p hx₀_mem, joB_eq_of_mem_conjClass p hx₀_mem, hA,
    zero_mul, zero_add] at hlin
  exact ⟨hA, hlin.symm⟩

/-- **Spherical-zero test in Algorithm 2**: for any nonreal root $z \in \mathbb{C}$ of the
companion polynomial of $p \in \mathbb{H}[X]$, $v = 0$ if and only if
`IsDerivedCommonZero p z` holds (Step 3(d) of Algorithm 2). -/
theorem joV_eq_zero_iff_isDerivedCommonZero {p : ℍ[ℝ][X]} {z : ℂ} (hz : z.im ≠ 0)
    (hroot : ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0) :
    joV p z = 0 ↔ IsDerivedCommonZero p z :=
  (joV_eq_zero_iff_joA_eq_zero_and_joB_eq_zero hz hroot).trans
    (joA_eq_zero_and_joB_eq_zero_iff_isDerivedCommonZero hz)

/-- For any root $z \in \mathbb{C}$ of the companion polynomial of $p$,
$|w| = \mathrm{normSq}(A(z))\,|\mathrm{Im}(z)|$. -/
theorem joNormW_eq_normSq_joA_mul_abs_im {p : ℍ[ℝ][X]} {z : ℂ}
    (hroot : ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0) :
    joNormW p z = Quaternion.normSq (joA p (ofComplex z)) * |z.im| := by
  obtain ⟨x₀, hx₀_mem, hx₀_eval⟩ := exists_mem_conjClass_and_eval_eq_zero_of_companion_root hroot
  have him_norm : ‖x₀.im‖ = |z.im| := by
    rw [(mem_conjClass_iff_re_eq_and_norm_im_eq.mp hx₀_mem).2, norm_eq_sqrt_real_inner,
      inner_self, normSq_def']
    have hsq : (ofComplex z).im.re ^ 2 + (ofComplex z).im.imI ^ 2 + (ofComplex z).im.imJ ^ 2 +
        (ofComplex z).im.imK ^ 2 = z.im ^ 2 := by simp
    rw [hsq, Real.sqrt_sq_eq_abs]
  rw [joNormW_eq_norm_im, joV_eq_neg_normSq_joA_smul_root hx₀_mem hx₀_eval, im_smul, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg normSq_nonneg, him_norm]

/-- Whenever $z \in \mathbb{C}$ is a nonreal root of the companion polynomial with $v \neq 0$,
`joNormW p z` is strictly positive. -/
theorem joNormW_pos {p : ℍ[ℝ][X]} {z : ℂ} (hz : z.im ≠ 0)
    (hroot : ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0) (hv : joV p z ≠ 0) :
    0 < joNormW p z := by
  rw [joNormW_eq_normSq_joA_mul_abs_im hroot]
  have hA_ne : joA p (ofComplex z) ≠ 0 := fun hA ↦ hv (by rw [joV_def, hA, star_zero, zero_mul])
  exact mul_pos (lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hA_ne).symm) (abs_pos.mpr hz)

private lemma neg_div_mul_neg_mul {a c x : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) :
    -(a / (c * a)) * (-c * x) = x := by
  have hca : c * a ≠ 0 := mul_ne_zero hc ha
  calc -(a / (c * a)) * (-c * x) = ((c * a) / (c * a)) * x := by ring
    _ = x := by rw [div_self hca, one_mul]

/-- **Coincidence of Janovská–Opfer's Equation `(3.8)` and Feng–Zhao's isolated root
formula**: for any nonreal root $z \in \mathbb{C}$ of the companion polynomial of $p$ with
`joV p z ≠ 0`, `joIsolatedZero p z = isolatedRootFormula p z`. -/
theorem joIsolatedZero_eq_isolatedRootFormula {p : ℍ[ℝ][X]} {z : ℂ} (hz : z.im ≠ 0)
    (hroot : ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0) (hv : joV p z ≠ 0) :
    joIsolatedZero p z = isolatedRootFormula p z := by
  have hnot : ¬ IsDerivedCommonZero p z :=
    mt (joV_eq_zero_iff_isDerivedCommonZero hz hroot).mpr hv
  have hdisc : (discriminantPoly p).eval z = 0 := by rwa [← map_companionPoly_eq_discriminantPoly]
  set x₀ := isolatedRootFormula p z
  obtain ⟨hx₀_mem, hx₀_eval⟩ := isolatedRootFormula_mem_conjClass_and_eval_eq_zero hdisc hnot
  have hv_eq := joV_eq_neg_normSq_joA_smul_root hx₀_mem hx₀_eval
  have hw_eq := joNormW_eq_normSq_joA_mul_abs_im hroot
  set c := Quaternion.normSq (joA p (ofComplex z))
  have hc_ne : c ≠ 0 := by
    rw [ne_eq, normSq_eq_zero]; exact fun hA ↦ hv (by rw [joV_def, hA, star_zero, zero_mul])
  have him_ne : |z.im| ≠ 0 := abs_ne_zero.mpr hz
  have hv_imI : (joV p z).imI = -c * x₀.imI := by rw [hv_eq]; simp [x₀]
  have hv_imJ : (joV p z).imJ = -c * x₀.imJ := by rw [hv_eq]; simp [x₀]
  have hv_imK : (joV p z).imK = -c * x₀.imK := by rw [hv_eq]; simp [x₀]
  ext
  · rw [re_joIsolatedZero, (mem_conjClass_iff_re_eq_and_normSq_eq.mp hx₀_mem).1]; rfl
  · rw [imI_joIsolatedZero, hw_eq, hv_imI]; exact neg_div_mul_neg_mul hc_ne him_ne
  · rw [imJ_joIsolatedZero, hw_eq, hv_imJ]; exact neg_div_mul_neg_mul hc_ne him_ne
  · rw [imK_joIsolatedZero, hw_eq, hv_imK]; exact neg_div_mul_neg_mul hc_ne him_ne

/-- Whenever $z \in \mathbb{C}$ is a nonreal root of the companion polynomial with `joV p z ≠ 0`,
`joIsolatedZero p z` belongs to $[\iota_{\mathbb{C}}(z)]$. -/
theorem joIsolatedZero_mem_conjClass {p : ℍ[ℝ][X]} {z : ℂ} (hz : z.im ≠ 0)
    (hroot : ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0) (hv : joV p z ≠ 0) :
    joIsolatedZero p z ∈ conjClass (ofComplex z) := by
  rw [joIsolatedZero_eq_isolatedRootFormula hz hroot hv]
  exact (isolatedRootFormula_mem_conjClass_and_eval_eq_zero
    (map_companionPoly_eq_discriminantPoly p ▸ hroot)
    (mt (joV_eq_zero_iff_isDerivedCommonZero hz hroot).mpr hv)).1

/-- Whenever $z \in \mathbb{C}$ is a nonreal root of the companion polynomial with `joV p z ≠ 0`,
`joIsolatedZero p z` is a root of $p$. -/
theorem eval_joIsolatedZero_eq_zero {p : ℍ[ℝ][X]} {z : ℂ} (hz : z.im ≠ 0)
    (hroot : ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0) (hv : joV p z ≠ 0) :
    p.eval (joIsolatedZero p z) = 0 := by
  rw [joIsolatedZero_eq_isolatedRootFormula hz hroot hv]
  exact (isolatedRootFormula_mem_conjClass_and_eval_eq_zero
    (map_companionPoly_eq_discriminantPoly p ▸ hroot)
    (mt (joV_eq_zero_iff_isDerivedCommonZero hz hroot).mpr hv)).2

/-- Whenever $z \in \mathbb{C}$ is a nonreal root of the companion polynomial with `joV p z ≠ 0`,
`joIsolatedZero p z` is the unique root of $p$ in $[\iota_{\mathbb{C}}(z)]$ and is an isolated zero
of $p$. -/
theorem isIsolatedZero_joIsolatedZero {p : ℍ[ℝ][X]} {z : ℂ} (hz : z.im ≠ 0)
    (hroot : ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0) (hv : joV p z ≠ 0) :
    IsIsolatedZero p (joIsolatedZero p z) ∧
      zeroSet p ∩ conjClass (ofComplex z) = {joIsolatedZero p z} := by
  rw [joIsolatedZero_eq_isolatedRootFormula hz hroot hv]
  exact isIsolatedZero_isolatedRootFormula hz
    (map_companionPoly_eq_discriminantPoly p ▸ hroot)
    (mt (joV_eq_zero_iff_isDerivedCommonZero hz hroot).mpr hv)

/-- Per-step root set produced by Step 3(b)–(e) of Janovská and Opfer's Algorithm 2 for a monic
normalized polynomial $p_m \in \mathbb{H}[X]$ at a root $z \in \mathbb{C}$ of its companion
polynomial: $\{(\mathrm{Re}\,z)\}$ if $\mathrm{Im}(z) = 0$, $[\iota_{\mathbb{C}}(z)]$ if
$\mathrm{Im}(z) \neq 0 \wedge v = 0$, and $\{\mathrm{joIsolatedZero}\;p_m\;z\}$ if
$\mathrm{Im}(z) \neq 0 \wedge v \neq 0$. -/
noncomputable def algorithm2StepSet (pm : ℍ[ℝ][X]) (z : ℂ) : Set ℍ[ℝ] :=
  @ite _ (z.im = 0) (Classical.propDecidable _) {(z.re : ℍ[ℝ])}
    (@ite _ (joV pm z = 0) (Classical.propDecidable _)
      (conjClass (ofComplex z))
      {joIsolatedZero pm z})

theorem algorithm2StepSet_def (pm : ℍ[ℝ][X]) (z : ℂ) :
    algorithm2StepSet pm z =
      @ite _ (z.im = 0) (Classical.propDecidable _) {(z.re : ℍ[ℝ])}
        (@ite _ (joV pm z = 0) (Classical.propDecidable _)
          (conjClass (ofComplex z))
          {joIsolatedZero pm z}) := (rfl)

theorem algorithm2StepSet_of_im_eq_zero (pm : ℍ[ℝ][X]) {z : ℂ} (hz : z.im = 0) :
    algorithm2StepSet pm z = {(z.re : ℍ[ℝ])} := by simp [algorithm2StepSet_def, hz]

theorem algorithm2StepSet_of_joV_eq_zero (pm : ℍ[ℝ][X]) {z : ℂ} (hz : z.im ≠ 0)
    (hv : joV pm z = 0) :
    algorithm2StepSet pm z = conjClass (ofComplex z) := by simp [algorithm2StepSet_def, hz, hv]

theorem algorithm2StepSet_of_joV_ne_zero (pm : ℍ[ℝ][X]) {z : ℂ} (hz : z.im ≠ 0)
    (hv : joV pm z ≠ 0) :
    algorithm2StepSet pm z = {joIsolatedZero pm z} := by simp [algorithm2StepSet_def, hz, hv]

/-- For every root $z \in \mathbb{C}$ of the companion polynomial of $p_m \in \mathbb{H}[X]$,
`algorithm2StepSet pm z` equals `zeroSet pm ∩ conjClass (ofComplex z)`. -/
theorem algorithm2StepSet_eq_zeroSet_inter_conjClass {pm : ℍ[ℝ][X]} {z : ℂ}
    (hroot : ((companionPoly pm).map (algebraMap ℝ ℂ)).eval z = 0) :
    algorithm2StepSet pm z = zeroSet pm ∩ conjClass (ofComplex z) := by
  by_cases hz : z.im = 0
  · rw [algorithm2StepSet_of_im_eq_zero pm hz]
    have hof : ofComplex z = (z.re : ℍ[ℝ]) := by ext <;> simp [hz]
    have heval : pm.eval (z.re : ℍ[ℝ]) = 0 := by
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hz
      rw [map_companionPoly_eq_discriminantPoly, hz_eq] at hroot
      exact eval_discriminantPoly_coe_real_eq_zero_iff.mp hroot
    rw [hof, conjClass_coe_real]; ext x
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, mem_zeroSet_iff]
    exact ⟨fun hx ↦ hx.symm ▸ ⟨heval, rfl⟩, fun ⟨_, hx⟩ ↦ hx⟩
  · by_cases hv : joV pm z = 0
    · rw [algorithm2StepSet_of_joV_eq_zero pm hz hv]
      exact (isSphericalZero_of_isDerivedCommonZero
        ((joV_eq_zero_iff_isDerivedCommonZero hz hroot).mp hv) hz).2.symm
    · rw [algorithm2StepSet_of_joV_ne_zero pm hz hv]
      exact (isIsolatedZero_joIsolatedZero hz hroot hv).2.symm

private lemma prod_fin_two_mul {M : Type*} [CommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    (∏ i : Fin (2 * n), f i) =
      ∏ j : Fin n, f ⟨2 * j.1, by omega⟩ * f ⟨2 * j.1 + 1, by omega⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    let e : Fin (2 * n + 1 + 1) ≃ Fin (2 * (n + 1)) := finCongr hcast.symm
    rw [← e.prod_comp, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hpre : (∏ x : Fin (2 * n), f (e x.castSucc.castSucc)) =
        ∏ j : Fin n, f ⟨2 * j.1, by omega⟩ * f ⟨2 * j.1 + 1, by omega⟩ := by
      have heq : (fun x : Fin (2 * n) ↦ f (e x.castSucc.castSucc)) =
          fun x : Fin (2 * n) ↦ f ⟨x.1, by omega⟩ := by ext x; congr 1
      rw [heq, ih]
    rw [hpre, Fin.prod_univ_castSucc, mul_assoc]; congr 2

private lemma list_prod_flatMap {α M : Type*} [CommMonoid M] (l : List α) (g : α → List M) :
    (l.flatMap g).prod = (l.map fun a ↦ (g a).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma list_prod_flatMap_replicate_pair {s : ℕ} (ξ : Fin s → ℝ) (r : Fin s → ℕ) :
    (((List.finRange s).flatMap fun i ↦ List.replicate (r i) (ξ i : ℂ)).map fun w ↦
        (Polynomial.X - Polynomial.C w) * (Polynomial.X - Polynomial.C (star w))).prod =
      ∏ i : Fin s, (Polynomial.X - Polynomial.C (ξ i : ℂ)) ^ (2 * r i) := by
  rw [List.map_flatMap, list_prod_flatMap, Fin.prod_univ_def]; congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [List.map_replicate, List.prod_replicate, Complex.star_def, Complex.conj_ofReal, ← sq,
    ← pow_mul]

private lemma list_prod_flatMap_replicate_conj {k : ℕ} (η : Fin k → ℂ) (m : Fin k → ℕ) :
    (((List.finRange k).flatMap fun j ↦ List.replicate (m j) (η j)).map fun w ↦
        (Polynomial.X - Polynomial.C w) * (Polynomial.X - Polynomial.C (star w))).prod =
      ∏ j : Fin k, (Polynomial.X - Polynomial.C (η j)) ^ (m j) *
        (Polynomial.X - Polynomial.C (star (η j))) ^ (m j) := by
  rw [List.map_flatMap, list_prod_flatMap, Fin.prod_univ_def]; congr 1
  exact List.map_congr_left fun j _ ↦ by rw [List.map_replicate, List.prod_replicate, mul_pow]

/-- **Existence of conjugate-paired roots of the monic companion polynomial (Step 2 of
Algorithm 2)**: for every nonzero simple quaternionic polynomial $p \in \mathbb{H}[X]$ of degree
$n = \deg p$, there exists a tuple $z : \mathrm{Fin}\;(2n) \to \mathbb{C}$ listing all $2n$ roots
(with multiplicity) of `(companionPoly (normalizeMonic p)).map (algebraMap ℝ ℂ)` ordered so that
$z_{2j} = \overline{z_{2j+1}}$ for every $j \in \mathrm{Fin}\;n$. -/
theorem exists_conjugate_paired_roots_companionPoly {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    ∃ z : Fin (2 * p.natDegree) → ℂ,
      (∀ j : Fin p.natDegree,
        z ⟨2 * j.1, by omega⟩ = star (z ⟨2 * j.1 + 1, by omega⟩)) ∧
        (companionPoly (normalizeMonic p)).map (algebraMap ℝ ℂ) =
          ∏ i : Fin (2 * p.natDegree), (Polynomial.X - Polynomial.C (z i)) ∧
        ((companionPoly (normalizeMonic p)).map (algebraMap ℝ ℂ)).roots =
          Finset.univ.val.map z ∧
        (∀ w : ℂ, w ∈ ((companionPoly (normalizeMonic p)).map (algebraMap ℝ ℂ)).roots ↔
          ∃ i : Fin (2 * p.natDegree), w = z i) := by
  set pm := normalizeMonic p
  have hpm : pm ≠ 0 := mt normalizeMonic_eq_zero_iff.mp hp
  obtain ⟨s, k, ξ, r, η, m, _, hfac⟩ := exists_isDiscriminantFactorization_pos_im hpm
  obtain ⟨_, _, _, _, _, hdisc_eq⟩ := isDiscriminantFactorization_iff.mp hfac
  have hsum : (∑ i, r i) + (∑ j, m j) = p.natDegree := by
    rw [← natDegree_normalizeMonic p]; exact hfac.sum_add_sum_eq_natDegree hpm
  let L₁ : List ℂ := (List.finRange s).flatMap fun i ↦ List.replicate (r i) (ξ i : ℂ)
  let L₂ : List ℂ := (List.finRange k).flatMap fun j ↦ List.replicate (m j) (η j)
  let L : List ℂ := L₁ ++ L₂
  have hL : L.length = p.natDegree := by
    rw [List.length_append]
    have h₁ : L₁.length = ∑ i : Fin s, r i := by simp [L₁, List.length_flatMap, Fin.sum_univ_def]
    have h₂ : L₂.length = ∑ j : Fin k, m j := by simp [L₂, List.length_flatMap, Fin.sum_univ_def]
    rw [h₁, h₂, hsum]
  let w : Fin p.natDegree → ℂ := fun j ↦ L[j.1]'(by omega)
  let z : Fin (2 * p.natDegree) → ℂ := fun idx ↦
    if idx.1 % 2 = 0 then w ⟨idx.1 / 2, by omega⟩ else star (w ⟨idx.1 / 2, by omega⟩)
  have hpair : ∀ j : Fin p.natDegree,
      z ⟨2 * j.1, by omega⟩ = star (z ⟨2 * j.1 + 1, by omega⟩) := fun j ↦ by
    have h0 : (2 * j.1) % 2 = 0 := by omega
    have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
    dsimp only [z]; simp only [h0, h1, ↓reduceIte, star_star]; congr 2; omega
  have hprod : (companionPoly pm).map (algebraMap ℝ ℂ) =
      ∏ i : Fin (2 * p.natDegree), (Polynomial.X - Polynomial.C (z i)) := by
    rw [map_companionPoly_eq_discriminantPoly, hdisc_eq,
      (normalizeMonic_monic hp).leadingCoeff, map_one, Complex.ofReal_one, map_one, one_mul,
      prod_fin_two_mul]
    have hpair_prod :
        (∏ j : Fin p.natDegree,
          (Polynomial.X - Polynomial.C (z ⟨2 * j.1, by omega⟩)) *
            (Polynomial.X - Polynomial.C (z ⟨2 * j.1 + 1, by omega⟩))) =
          (L.map fun c ↦ (Polynomial.X - Polynomial.C c) *
            (Polynomial.X - Polynomial.C (star c))).prod := by
      have hw_list : List.ofFn w = L := List.ext_getElem (by simp [hL]) fun i _ _ ↦ by simp [w]
      have hterm : ∀ j : Fin p.natDegree,
          (Polynomial.X - Polynomial.C (z ⟨2 * j.1, by omega⟩)) *
            (Polynomial.X - Polynomial.C (z ⟨2 * j.1 + 1, by omega⟩)) =
            (Polynomial.X - Polynomial.C (w j)) *
              (Polynomial.X - Polynomial.C (star (w j))) := fun j ↦ by
        have h0 : (2 * j.1) % 2 = 0 := by omega
        have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
        have hd0 : (⟨2 * j.1 / 2, by omega⟩ : Fin p.natDegree) = j := Fin.ext (by dsimp; omega)
        have hd1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin p.natDegree) = j :=
          Fin.ext (by dsimp; omega)
        dsimp only [z]; simp only [h0, h1, ↓reduceIte, hd0, hd1]
      rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Fin.prod_univ_def, ← hw_list, List.ofFn_eq_map,
        List.map_map]; rfl
    rw [hpair_prod]; dsimp only [L, L₁, L₂]
    rw [List.map_append, List.prod_append, list_prod_flatMap_replicate_pair,
      list_prod_flatMap_replicate_conj]
  have hroots_mset : ((companionPoly pm).map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map z := by
    rw [hprod]
    change ((Finset.univ.val.map ((fun a ↦ Polynomial.X - Polynomial.C a) ∘ z)).prod).roots = _
    rw [← Multiset.map_map (fun a ↦ Polynomial.X - Polynomial.C a) z Finset.univ.val]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  refine ⟨z, hpair, hprod, hroots_mset, fun u ↦ ?_⟩
  rw [hroots_mset]; simp [eq_comm]

/-- **Soundness and completeness of Janovská and Opfer's Algorithm 2 (Equation `(3.8)`)**:
for every nonzero simple quaternionic polynomial $p \in \mathbb{H}[X]$ of degree $n = \deg p$ and
**any** root-covering tuple $z : \mathrm{Fin}\;(2n) \to \mathbb{C}$ of
`(companionPoly (normalizeMonic p)).map (algebraMap ℝ ℂ)` ordered so that
$z_{2j} = \overline{z_{2j+1}}$ for all $j \in \mathrm{Fin}\;n$, the union over $j \in
\mathrm{Fin}\;n$ of Step 3's per-step output sets equals `zeroSet p`. -/
theorem algorithm2_zeroSet_eq {p : ℍ[ℝ][X]} (hp : p ≠ 0) {z : Fin (2 * p.natDegree) → ℂ}
    (hpair : ∀ j : Fin p.natDegree,
      z ⟨2 * j.1, by omega⟩ = star (z ⟨2 * j.1 + 1, by omega⟩))
    (hroots : ∀ w : ℂ, w ∈ ((companionPoly (normalizeMonic p)).map (algebraMap ℝ ℂ)).roots ↔
      ∃ i : Fin (2 * p.natDegree), w = z i) :
    (⋃ j : Fin p.natDegree,
      algorithm2StepSet (normalizeMonic p) (z ⟨2 * j.1, by omega⟩)) = zeroSet p := by
  set pm := normalizeMonic p
  have hcomp_ne : (companionPoly pm).map (algebraMap ℝ ℂ) ≠ 0 := by
    rw [map_companionPoly_eq_discriminantPoly]
    exact discriminantPoly_ne_zero (mt normalizeMonic_eq_zero_iff.mp hp)
  have hev_iff : ∀ w : ℂ, ((companionPoly pm).map (algebraMap ℝ ℂ)).eval w = 0 ↔
      ∃ i : Fin (2 * p.natDegree), w = z i := fun w ↦
    (Polynomial.mem_roots hcomp_ne).symm.trans (hroots w)
  have hz_root : ∀ j : Fin p.natDegree,
      ((companionPoly pm).map (algebraMap ℝ ℂ)).eval (z ⟨2 * j.1, by omega⟩) = 0 := fun j ↦
    (hev_iff _).mpr ⟨⟨2 * j.1, by omega⟩, rfl⟩
  rw [← zeroSet_normalizeMonic p]; ext x
  simp only [Set.mem_iUnion, mem_zeroSet_iff]
  refine ⟨fun ⟨j, hxj⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [algorithm2StepSet_eq_zeroSet_inter_conjClass (hz_root j)] at hxj
    exact mem_zeroSet_iff.mp hxj.1
  · have hex_w : ∃ w : ℂ, ((companionPoly pm).map (algebraMap ℝ ℂ)).eval w = 0 ∧
        x ∈ conjClass (ofComplex w) := by
      rcases mem_zeroSet_imp_real_or_conjClass_root hx with
        ⟨_, hreal_root, hxe⟩ | ⟨_, _, hconj, hroot_η, _⟩
      · refine ⟨(x.re : ℂ), ?_, ?_⟩
        · rw [map_companionPoly_eq_discriminantPoly, ← coe_eval_realDiscriminantPoly, hreal_root,
            Complex.ofReal_zero]
        · have hof : ofComplex (x.re : ℂ) = (x.re : ℍ[ℝ]) := by ext <;> simp
          rw [hof, conjClass_coe_real, Set.mem_singleton_iff]; exact hxe
      · exact ⟨⟨x.re, ‖x.im‖⟩, by rwa [map_companionPoly_eq_discriminantPoly], hconj⟩
    obtain ⟨w, hw_root, hxw⟩ := hex_w
    obtain ⟨idx, rfl⟩ := (hev_iff w).mp hw_root
    let j : Fin p.natDegree := ⟨idx.1 / 2, by omega⟩
    refine ⟨j, ?_⟩
    rw [algorithm2StepSet_eq_zeroSet_inter_conjClass (hz_root j)]
    refine ⟨mem_zeroSet_iff.mpr hx, ?_⟩
    by_cases hmod : idx.1 % 2 = 0
    · have hidx : (⟨2 * j.1, by omega⟩ : Fin (2 * p.natDegree)) = idx :=
        Fin.ext (by dsimp [j]; omega)
      rwa [hidx]
    · have hidx : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * p.natDegree)) = idx :=
        Fin.ext (by dsimp [j]; omega)
      rw [hpair j, hidx, conjClass_ofComplex_star]; exact hxw

/-- **Indicator partition of isolated and spherical zeros in Algorithm 2**: under the hypotheses of
`algorithm2_zeroSet_eq`, indices with $\mathrm{Im}(z_{2j}) \neq 0 \wedge v = 0$ (`ind(j) = 1`)
recover `sphericalZeroSet p`, and the complementary indices (`ind(j) = 0`) recover
`isolatedZeroSet p`. -/
theorem algorithm2_isolatedZeroSet_and_sphericalZeroSet_eq {p : ℍ[ℝ][X]} (hp : p ≠ 0)
    {z : Fin (2 * p.natDegree) → ℂ}
    (hpair : ∀ j : Fin p.natDegree,
      z ⟨2 * j.1, by omega⟩ = star (z ⟨2 * j.1 + 1, by omega⟩))
    (hroots : ∀ w : ℂ, w ∈ ((companionPoly (normalizeMonic p)).map (algebraMap ℝ ℂ)).roots ↔
      ∃ i : Fin (2 * p.natDegree), w = z i) :
    let pm := normalizeMonic p
    let zOdd : Fin p.natDegree → ℂ := fun j ↦ z ⟨2 * j.1, by omega⟩
    isolatedZeroSet p =
        (⋃ j ∈ {j : Fin p.natDegree | (zOdd j).im = 0 ∨ joV pm (zOdd j) ≠ 0},
          algorithm2StepSet pm (zOdd j)) ∧
      sphericalZeroSet p =
        ⋃ j ∈ {j : Fin p.natDegree | (zOdd j).im ≠ 0 ∧ joV pm (zOdd j) = 0},
          conjClass (ofComplex (zOdd j)) := by
  intro pm zOdd
  have hcomp_ne : (companionPoly pm).map (algebraMap ℝ ℂ) ≠ 0 := by
    rw [map_companionPoly_eq_discriminantPoly]
    exact discriminantPoly_ne_zero (mt normalizeMonic_eq_zero_iff.mp hp)
  have hz_root : ∀ j : Fin p.natDegree,
      ((companionPoly pm).map (algebraMap ℝ ℂ)).eval (zOdd j) = 0 := fun j ↦
    (Polynomial.mem_roots hcomp_ne).mp ((hroots _).mpr ⟨⟨2 * j.1, by omega⟩, rfl⟩)
  let Iset : Set ℍ[ℝ] :=
    ⋃ j ∈ {j : Fin p.natDegree | (zOdd j).im = 0 ∨ joV pm (zOdd j) ≠ 0},
      algorithm2StepSet pm (zOdd j)
  let Sset : Set ℍ[ℝ] :=
    ⋃ j ∈ {j : Fin p.natDegree | (zOdd j).im ≠ 0 ∧ joV pm (zOdd j) = 0},
      conjClass (ofComplex (zOdd j))
  have hunion : zeroSet p = Iset ∪ Sset := by
    rw [← algorithm2_zeroSet_eq hp hpair hroots]; ext x
    simp only [Iset, Sset, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨j, hxj⟩ ↦ ?_, ?_⟩
    · by_cases hj : (zOdd j).im ≠ 0 ∧ joV pm (zOdd j) = 0
      · rw [algorithm2StepSet_of_joV_eq_zero pm hj.1 hj.2] at hxj; exact Or.inr ⟨j, hj, hxj⟩
      · exact Or.inl ⟨j, by tauto, hxj⟩
    · rintro (⟨j, _, hxj⟩ | ⟨j, hj, hxj⟩)
      · exact ⟨j, hxj⟩
      · exact ⟨j, by rwa [algorithm2StepSet_of_joV_eq_zero pm hj.1 hj.2]⟩
  have hdisj : Disjoint Iset Sset := Set.disjoint_left.mpr fun x hxI hxS ↦ by
    simp only [Iset, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hxI
    simp only [Sset, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hxS
    obtain ⟨j₁, hj₁, hxj₁⟩ := hxI; obtain ⟨j₂, hj₂, hxj₂⟩ := hxS
    rw [algorithm2StepSet_eq_zeroSet_inter_conjClass (hz_root j₁)] at hxj₁
    have heq_cls : conjClass (ofComplex (zOdd j₁)) = conjClass (ofComplex (zOdd j₂)) := by
      rw [← conjClass_eq_of_mem hxj₁.2, conjClass_eq_of_mem hxj₂]
    have hcz₂ : IsDerivedCommonZero pm (zOdd j₂) :=
      (joV_eq_zero_iff_isDerivedCommonZero hj₂.1 (hz_root j₂)).mp hj₂.2
    rcases conjClass_ofComplex_eq_iff.mp heq_cls with heq | hconj
    · rcases hj₁ with him0 | hvne
      · exact hj₂.1 (heq ▸ him0)
      · exact hvne ((joV_eq_zero_iff_isDerivedCommonZero (heq.symm ▸ hj₂.1) (hz_root j₁)).mpr
          (heq.symm ▸ hcz₂))
    · have him₁ : (zOdd j₁).im ≠ 0 := by
        rw [hconj, Complex.star_def, Complex.conj_im, neg_ne_zero]; exact hj₂.1
      rcases hj₁ with him0 | hvne
      · exact him₁ him0
      · exact hvne ((joV_eq_zero_iff_isDerivedCommonZero him₁ (hz_root j₁)).mpr
          (hconj.symm ▸ isDerivedCommonZero_star_iff.mpr hcz₂))
  have hfin : Iset.Finite := by
    let cover : Set ℍ[ℝ] :=
      ⋃ j : Fin p.natDegree, ({((zOdd j).re : ℍ[ℝ])} ∪ {joIsolatedZero pm (zOdd j)})
    refine (Set.finite_iUnion fun j ↦
      (Set.finite_singleton _).union (Set.finite_singleton _)).subset (s := cover) fun x hx ↦ ?_
    simp only [Iset, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    simp only [cover, Set.mem_iUnion, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨j, ?_⟩
    by_cases him : (zOdd j).im = 0
    · rw [algorithm2StepSet_of_im_eq_zero pm him, Set.mem_singleton_iff] at hxj; exact Or.inl hxj
    · rw [algorithm2StepSet_of_joV_ne_zero pm him (hj.resolve_left him),
        Set.mem_singleton_iff] at hxj
      exact Or.inr hxj
  have hS : ∀ u ∈ Sset, u ∉ Set.range (algebraMap ℝ ℍ[ℝ]) ∧ conjClass u ⊆ Sset := fun u hu ↦ by
    simp only [Sset, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hu
    obtain ⟨j, hj, hmem⟩ := hu
    refine ⟨not_mem_range_algebraMap_of_mem_conjClass
      (mt ofComplex_mem_range_algebraMap_iff.mp hj.1) hmem, fun w hw ↦ ?_⟩
    rw [conjClass_eq_of_mem hmem] at hw
    simp only [Sset, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]; exact ⟨j, hj, hw⟩
  obtain ⟨hsph, hiso⟩ := sphericalZeroSet_and_isolatedZeroSet_of_zeroSet_eq_union hunion hdisj
    hfin hS
  exact ⟨hiso, hsph⟩

/-- **Verification of the $v_2^2 + v_3^3 + v_4^2$ radicand misprint remark**: for the monic linear
simple quaternionic polynomial $p(X) = X - 2\mathbf{j}$ (with nonzero constant term $-2\mathbf{j}$)
and the nonreal root $z = 2i$ of its companion polynomial $X^2 + 4$, one has
$v = \overline{A(2i)}\,B(2i) = -2\mathbf{j} \neq 0$, so the misprinted radicand satisfies
$v_2^2 + v_3^3 + v_4^2 = -8 < 0$ (admitting no real square root, and failing to yield a root of $p$
under both `Real.sqrt (v_2^2 + v_3^3 + v_4^2)` and `Real.sqrt |v_2^2 + v_3^3 + v_4^2|`), whereas
`joIsolatedZero p (2 * Complex.I)` with $v_3^2$ recovers the unique root $2\mathbf{j}$ of $p$. -/
theorem joMisprintNormW_counterexample :
    let p : ℍ[ℝ][X] := Polynomial.X - Polynomial.C ((2 : ℝ) • quatJ)
    let z : ℂ := 2 * Complex.I
    let v : ℍ[ℝ] := joV p z
    let misprintRadicand : ℝ := v.imI ^ 2 + v.imJ ^ 3 + v.imK ^ 2
    p.Monic ∧ p.coeff 0 ≠ 0 ∧ p.natDegree = 1 ∧
      z.im ≠ 0 ∧ ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0 ∧
      v ≠ 0 ∧ misprintRadicand = -8 ∧ misprintRadicand < 0 ∧
      (¬ ∃ w : ℝ, w ^ 2 = misprintRadicand) ∧
      (∀ w : ℝ, w ^ 2 = |misprintRadicand| ∨ w = Real.sqrt misprintRadicand →
        p.eval ⟨z.re, -(|z.im| / w) * v.imI, -(|z.im| / w) * v.imJ, -(|z.im| / w) * v.imK⟩ ≠ 0) ∧
      joIsolatedZero p z = (2 : ℝ) • quatJ ∧
      zeroSet p = {(2 : ℝ) • quatJ} := by
  intro p z v misprintRadicand
  have hp_deg : p.natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hp_c0_ne : p.coeff 0 ≠ 0 := by
    rw [show p.coeff 0 = -((2 : ℝ) • quatJ) by simp [p], neg_ne_zero, smul_ne_zero_iff]
    exact ⟨by norm_num, quatJ_ne_zero⟩
  have hz_im : z.im = 2 := by simp [z]
  have hz_im_ne : z.im ≠ 0 := by rw [hz_im]; norm_num
  have hcFst_2j : cFst ((2 : ℝ) • quatJ) = 0 := by simp [cFst_smul]
  have hcSnd_2j : cSnd ((2 : ℝ) • quatJ) = 2 := by simp [cSnd_smul]
  have hroot : ((companionPoly p).map (algebraMap ℝ ℂ)).eval z = 0 := by
    rw [map_companionPoly_eq_discriminantPoly, eval_discriminantPoly]
    simp only [p, derivedFst_sub, derivedFst_X, derivedFst_C, hcFst_2j, map_zero, sub_zero,
      derivedSnd_sub, derivedSnd_X, zero_sub, derivedSnd_C, hcSnd_2j, derivedFstConj_def,
      conjCoeffPoly_X, derivedSndConj_def, map_neg, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      conjCoeffPoly_C, Complex.star_def, Complex.conj_ofReal, Polynomial.eval_X,
      Polynomial.eval_neg, Polynomial.eval_C, z]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hA : joA p (ofComplex z) = 1 := by
    rw [joA_def, hp_deg, Finset.sum_range_succ, Finset.sum_range_one, psAlpha_zero, psAlpha_one]
    simp [p]
  have hB : joB p (ofComplex z) = -((2 : ℝ) • quatJ) := by
    rw [joB_def, hp_deg, Finset.sum_range_succ, Finset.sum_range_one, psBeta_zero, psBeta_one]
    simp [p]
  have hv_eq : v = -((2 : ℝ) • quatJ) := by dsimp only [v]; rw [joV_def, hA, hB, star_one, one_mul]
  have hv_ne : v ≠ 0 := by
    rw [hv_eq, neg_ne_zero, smul_ne_zero_iff]; exact ⟨by norm_num, quatJ_ne_zero⟩
  have hrad : misprintRadicand = -8 := by
    dsimp only [misprintRadicand]; rw [hv_eq]; simp; norm_num
  have hzero_set : zeroSet p = {(2 : ℝ) • quatJ} := by ext x; simp [p, sub_eq_zero]
  have hjo_eq : joIsolatedZero p z = (2 : ℝ) • quatJ := by
    have hin : joIsolatedZero p z ∈ zeroSet p ∩ conjClass (ofComplex z) := by
      rw [(isIsolatedZero_joIsolatedZero hz_im_ne hroot hv_ne).2]; exact Set.mem_singleton _
    rw [hzero_set] at hin; exact Set.mem_singleton_iff.mp hin.1
  refine ⟨Polynomial.monic_X_sub_C _, hp_c0_ne, hp_deg, hz_im_ne, hroot, hv_ne, hrad, by linarith,
    fun ⟨w, hw⟩ ↦ by linarith [sq_nonneg w], fun w hw heval ↦ ?_, hjo_eq, hzero_set⟩
  have hx_eq :
      (⟨z.re, -(|z.im| / w) * v.imI, -(|z.im| / w) * v.imJ, -(|z.im| / w) * v.imK⟩ : ℍ[ℝ]) =
        (2 : ℝ) • quatJ := by
    have hm : (⟨z.re, -(|z.im| / w) * v.imI, -(|z.im| / w) * v.imJ, -(|z.im| / w) * v.imK⟩ :
        ℍ[ℝ]) ∈ zeroSet p := mem_zeroSet_iff.mpr heval
    rwa [hzero_set, Set.mem_singleton_iff] at hm
  have himJ_eq := congrArg QuaternionAlgebra.imJ hx_eq
  simp only [hv_eq, Quaternion.imJ_neg, Quaternion.imJ_smul, imJ_quatJ, hz_im,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at himJ_eq
  rcases hw with hw_abs | hw_sqrt
  · rw [hrad, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hw_abs
    have hw_ne : w ≠ 0 := fun hw0 ↦ by rw [hw0] at hw_abs; norm_num at hw_abs
    have hw2 : w = 2 := by field_simp at himJ_eq; linarith
    rw [hw2] at hw_abs; norm_num at hw_abs
  · rw [hw_sqrt, Real.sqrt_eq_zero_of_nonpos (by linarith), div_zero] at himJ_eq
    norm_num at himJ_eq

end Papers.arxiv_1109_2503

end
