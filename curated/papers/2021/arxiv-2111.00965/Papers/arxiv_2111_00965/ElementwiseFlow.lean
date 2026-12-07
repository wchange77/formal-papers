module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifeng Zhang, Ning Kang, Tom Ryder,
   Zhenguo Li, "iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a
   Uniform Coder", arXiv:2111.00965 (v1), https://arxiv.org/abs/2111.00965. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2111_00965.ModularScaleTransform
public import Papers.arxiv_2111_00965.UniformBaseConversion
import Mathlib.Analysis.Calculus.Taylor

/-!
# Numerically Invertible Non-Linear Element-Wise Flows

This module formalizes UBCS-coupled Modular Scale Transforms, numerically invertible non-linear
element-wise flows via piecewise-linear interpolation, and second-order Lagrange Taylor
discretization and log-Jacobian codelength bounds on $C^2$ flows from *iFlow: Numerically
Invertible Flows for Efficient Lossless Compression via a Uniform Coder* (`arXiv:2111.00965v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00965.mstUbcsForward`, `mstUbcsInverse`, `mstUbcsForward_state_mem_Ico`,
  `mstUbcsInverse_mstUbcsForward`, `mstUbcsForward_mstUbcsInverse`: UBCS-coupled MST and exact
  round-trip identities.
* `Papers.arxiv_2111_00965.linearInterp`, `elemFlowRInt`, `elemFlowR`, `elemFlowR_pos_of_jump`,
  `elemFlowForwardOnInterval`, `elemFlowInverseOnInterval`, `elemFlowUbcsForwardOnInterval`,
  `elemFlowUbcsInverseOnInterval`: piecewise-linear interpolation, slope numerator $R$, codomain
  preservation $\bar{z} \in [\bar{z}_l, \bar{z}_h)$, and exact round-trip identities.
* `Papers.arxiv_2111_00965.exists_taylor_lagrange_second_order`, `elemFlow_slope_approx_bound`,
  `elemFlow_linearInterp_approx_bound`, `elemFlow_total_forward_error_bound`,
  `elemFlow_codelength_approx_bound`: Lagrange second-order Taylor bounds on `ContDiff ℝ 2 f`.

## Source correspondence

* Section 2.2.1 & Section 3 (`\label{alg:mst}`, lines 213–262, 441–526):
  `mstUbcsForward` through `mstUbcsForward_mstUbcsInverse`.
* Section 2.2.2 (`\label{alg:ni_eleflow}`, Eqs. (3)–(4) `\label{eq:f_inp}`,
  lines 268–324) & Appendix A.3 (lines 792–803): `linearInterp` through
  `elemFlowUbcsInverseOnInterval_elemFlowUbcsForwardOnInterval`.
* Appendix A.4 (`Propositions 1–2 in Invertible Non-linear Flows`, lines 804–821):
  `exists_taylor_lagrange_second_order` through `elemFlow_codelength_approx_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_00965

private theorem two_pow_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
private theorem two_pow_ne_zero (k : ℕ) : (2 : ℝ) ^ k ≠ 0 := ne_of_gt (two_pow_pos k)

/-! ### 1. Coupled Modular Scale Transform and Uniform Base Conversion System -/

/-- Forward Modular Scale Transform coupled with a UBCS coder state. -/
noncomputable def mstUbcsForward (M K k R S : ℕ) (xBar : ℝ) (st : UBCSState) : ℝ × UBCSState :=
  let (rd, st1) := ubcsDecodeStep M K R st; let (zBar, re) := mstForward k R S xBar (rd : ℤ)
  (zBar, ubcsEncodeStep M K S re.toNat st1)
/-- Inverse Modular Scale Transform coupled with a UBCS coder state. -/
noncomputable def mstUbcsInverse (M K k R S : ℕ) (zBar : ℝ) (st : UBCSState) : ℝ × UBCSState :=
  let (re, st1) := ubcsDecodeStep M K S st; let (xBar, rd) := mstInverse k R S zBar (re : ℤ)
  (xBar, ubcsEncodeStep M K R rd.toNat st1)
theorem mstUbcsForward_def (M K k R S : ℕ) (xBar : ℝ) (st : UBCSState) :
    mstUbcsForward M K k R S xBar st =
      let (rd, st1) := ubcsDecodeStep M K R st; let (zBar, re) := mstForward k R S xBar (rd : ℤ)
      (zBar, ubcsEncodeStep M K S re.toNat st1) := by rfl
theorem mstUbcsInverse_def (M K k R S : ℕ) (zBar : ℝ) (st : UBCSState) :
    mstUbcsInverse M K k R S zBar st =
      let (re, st1) := ubcsDecodeStep M K S st; let (xBar, rd) := mstInverse k R S zBar (re : ℤ)
      (xBar, ubcsEncodeStep M K R rd.toNat st1) := by rfl
/-- The real output $\bar{z}$ of `mstUbcsForward` lies on the $k$-precision dyadic grid. -/
theorem isQuantized_mstUbcsForward_fst (M K k R S : ℕ) (xBar : ℝ) (st : UBCSState) :
    IsQuantized k (mstUbcsForward M K k R S xBar st).1 := isQuantized_mstForward_fst k R S xBar _
/-- The real output $\bar{x}$ of `mstUbcsInverse` lies on the $k$-precision dyadic grid. -/
theorem isQuantized_mstUbcsInverse_fst (M K k R S : ℕ) (zBar : ℝ) (st : UBCSState) :
    IsQuantized k (mstUbcsInverse M K k R S zBar st).1 := isQuantized_mstInverse_fst k R S zBar _

/-- Preservation of $[2^M, 2^{M+K})$ across `mstUbcsForward` for $r_d < R$ and $1 \le S < 2^K$. -/
theorem mstUbcsForward_state_mem_Ico {M K k R S rd : ℕ} {xBar : ℝ} {st0 : UBCSState}
    (hc_lo : 2 ^ M ≤ st0.c) (hc_hi : st0.c < 2 ^ (M + K))
    (hrd : rd < R) (hS_lo : 1 ≤ S) (hS_hi : S < 2 ^ K) :
    2 ^ M ≤ (mstUbcsForward M K k R S xBar (ubcsEncodeStep M K R rd st0)).2.c ∧
      (mstUbcsForward M K k R S xBar (ubcsEncodeStep M K R rd st0)).2.c < 2 ^ (M + K) := by
  have hS : 0 < S := lt_of_lt_of_le Nat.zero_lt_one hS_lo
  rw [mstUbcsForward_def, ubcsDecodeStep_ubcsEncodeStep hc_lo hc_hi hrd]
  exact ubcsEncodeStep_state_mem_Ico hc_lo hc_hi hS_lo hS_hi
    ((Int.toNat_lt (mstForward_snd_nonneg k R hS xBar (rd : ℤ))).mpr
      (mstForward_snd_lt k R hS xBar (rd : ℤ)))

/-- Exact coupled round-trip identity: `mstUbcsInverse` left-inverts `mstUbcsForward`. -/
@[simp, grind =] theorem mstUbcsInverse_mstUbcsForward {M K k R S rd : ℕ} {xBar : ℝ}
    {st0 : UBCSState} (hc_lo : 2 ^ M ≤ st0.c) (hc_hi : st0.c < 2 ^ (M + K))
    (hx : IsQuantized k xBar) (hrd : rd < R) (hS : 0 < S) :
    mstUbcsInverse M K k R S (mstUbcsForward M K k R S xBar (ubcsEncodeStep M K R rd st0)).1
      (mstUbcsForward M K k R S xBar (ubcsEncodeStep M K R rd st0)).2 =
      (xBar, ubcsEncodeStep M K R rd st0) := by
  have hre0 := mstForward_snd_nonneg k R hS xBar (rd : ℤ)
  dsimp only [mstUbcsForward, mstUbcsInverse]
  rw [ubcsDecodeStep_ubcsEncodeStep hc_lo hc_hi hrd, ubcsDecodeStep_ubcsEncodeStep hc_lo hc_hi
    ((Int.toNat_lt hre0).mpr (mstForward_snd_lt k R hS xBar (rd : ℤ))), Int.toNat_of_nonneg hre0,
    mstInverse_mstForward (lt_of_le_of_lt (Nat.zero_le rd) hrd) S hx (Nat.cast_nonneg rd)
      (by exact_mod_cast hrd), Int.toNat_natCast]

/-- Dual coupled round-trip identity: `mstUbcsForward` right-inverts `mstUbcsInverse`. -/
@[simp, grind =] theorem mstUbcsForward_mstUbcsInverse {M K k R S re : ℕ} {zBar : ℝ}
    {st0 : UBCSState} (hc_lo : 2 ^ M ≤ st0.c) (hc_hi : st0.c < 2 ^ (M + K))
    (hz : IsQuantized k zBar) (hR : 0 < R) (hre : re < S) :
    mstUbcsForward M K k R S (mstUbcsInverse M K k R S zBar (ubcsEncodeStep M K S re st0)).1
      (mstUbcsInverse M K k R S zBar (ubcsEncodeStep M K S re st0)).2 =
      (zBar, ubcsEncodeStep M K S re st0) := by
  have hrd0 := mstInverse_snd_nonneg k hR S zBar (re : ℤ)
  dsimp only [mstUbcsForward, mstUbcsInverse]
  rw [ubcsDecodeStep_ubcsEncodeStep hc_lo hc_hi hre, ubcsDecodeStep_ubcsEncodeStep hc_lo hc_hi
    ((Int.toNat_lt hrd0).mpr (mstInverse_snd_lt k hR S zBar (re : ℤ))), Int.toNat_of_nonneg hrd0,
    mstForward_mstInverse k R (lt_of_le_of_lt (Nat.zero_le re) hre) hz (Nat.cast_nonneg re)
      (by exact_mod_cast hre), Int.toNat_natCast]

/-! ### 2. Piecewise-Linear Non-Linear Element-Wise Flows and Exact Invertibility -/

/-- Affine linear interpolation $f_{\mathrm{inp}}(x) = \frac{z_h - z_l}{x_h - x_l}(x - x_l) +
z_l$. -/
noncomputable def linearInterp (xl xh zl zh x : ℝ) : ℝ := (zh - zl) / (xh - xl) * (x - xl) + zl
theorem linearInterp_def (xl xh zl zh x : ℝ) :
    linearInterp xl xh zl zh x = (zh - zl) / (xh - xl) * (x - xl) + zl := by rfl
@[simp, grind =] theorem linearInterp_left (xl xh zl zh : ℝ) :
    linearInterp xl xh zl zh xl = zl := by simp [linearInterp]
@[simp, grind =] theorem linearInterp_right {xl xh : ℝ} (h : xl ≠ xh) (zl zh : ℝ) :
    linearInterp xl xh zl zh xh = zh := by
  rw [linearInterp_def, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h)), sub_add_cancel]

/-- Integer formula $((z_h - z_l - 1) S + 1) / (x_h - x_l)$ for the slope numerator $R$. -/
def elemFlowRInt (xHatL xHatH zHatL zHatH : ℤ) (S : ℕ) : ℤ :=
  ((zHatH - zHatL - 1) * (S : ℤ) + 1) / (xHatH - xHatL)
/-- Real-coordinate formula for the largest range-preserving MST slope numerator $R$. -/
noncomputable def elemFlowR (k : ℕ) (xl xh zl zh : ℝ) (S : ℕ) : ℤ :=
  ⌊(((2 : ℝ) ^ k * (zh - zl) - 1) * (S : ℝ) + 1) / ((2 : ℝ) ^ k * (xh - xl))⌋
theorem elemFlowRInt_def (xHatL xHatH zHatL zHatH : ℤ) (S : ℕ) :
    elemFlowRInt xHatL xHatH zHatL zHatH S =
      ((zHatH - zHatL - 1) * (S : ℤ) + 1) / (xHatH - xHatL) := by rfl
theorem elemFlowR_def (k : ℕ) (xl xh zl zh : ℝ) (S : ℕ) :
    elemFlowR k xl xh zl zh S =
      ⌊(((2 : ℝ) ^ k * (zh - zl) - 1) * (S : ℝ) + 1) / ((2 : ℝ) ^ k * (xh - xl))⌋ := by rfl

/-- Agreement of `elemFlowR` and `elemFlowRInt` on dequantized integer lattice points. -/
theorem elemFlowR_eq_elemFlowRInt (k : ℕ) {xHatL xHatH : ℤ} (hx : xHatL < xHatH)
    (zHatL zHatH : ℤ) (S : ℕ) :
    elemFlowR k (dequantizeInt k xHatL) (dequantizeInt k xHatH) (dequantizeInt k zHatL)
      (dequantizeInt k zHatH) S = elemFlowRInt xHatL xHatH zHatL zHatH S := by
  simp only [elemFlowR_def, elemFlowRInt_def, dequantizeInt_def]; have h2k := two_pow_ne_zero k
  rw [← sub_div, mul_div_cancel₀ _ h2k, ← sub_div, mul_div_cancel₀ _ h2k,
    int_ediv_eq_floor_div _ (sub_pos.mpr hx)]; congr 1; push_cast; rfl

/-- Agreement of `elemFlowR` and `elemFlowRInt` for $k$-quantized interval endpoints. -/
theorem elemFlowR_eq_elemFlowRInt_of_isQuantized {k : ℕ} {xl xh zl zh : ℝ}
    (hxl : IsQuantized k xl) (hxh : IsQuantized k xh) (hzl : IsQuantized k zl)
    (hzh : IsQuantized k zh) (hx : xl < xh) (S : ℕ) :
    elemFlowR k xl xh zl zh S = elemFlowRInt (quantizeInt k xl) (quantizeInt k xh)
      (quantizeInt k zl) (quantizeInt k zh) S := by
  have h := elemFlowR_eq_elemFlowRInt k ((quantizeInt_lt_iff_of_isQuantized hxl hxh).mpr hx)
    (quantizeInt k zl) (quantizeInt k zh) S
  rwa [dequantizeInt_quantizeInt_of_isQuantized hxl, dequantizeInt_quantizeInt_of_isQuantized hxh,
    dequantizeInt_quantizeInt_of_isQuantized hzl,
    dequantizeInt_quantizeInt_of_isQuantized hzh] at h

/-- Integer bound $R (\Delta \hat{x} - 1) + (R - 1) \le (\Delta \hat{z} - 1) S$. -/
theorem elemFlowRInt_max_intermediate_le {xHatL xHatH : ℤ} (hx : xHatL < xHatH)
    (zHatL zHatH : ℤ) (S : ℕ) :
    elemFlowRInt xHatL xHatH zHatL zHatH S * (xHatH - xHatL - 1) +
        (elemFlowRInt xHatL xHatH zHatL zHatH S - 1) ≤ (zHatH - zHatL - 1) * (S : ℤ) := by
  rw [elemFlowRInt_def]; set N := (zHatH - zHatL - 1) * (S : ℤ) + 1; set D := xHatH - xHatL
  linarith [Int.emod_nonneg N (ne_of_gt (sub_pos.mpr hx)), Int.ediv_mul_add_emod N D,
    show (N / D) * (D - 1) + (N / D - 1) = (N / D) * D - 1 by ring]

/-- Sufficient condition for $0 < \mathrm{elemFlowR}$ under a two-grid-step codomain jump. -/
theorem elemFlowR_pos_of_jump (k : ℕ) {xl xh zl zh : ℝ} {S : ℕ}
    (hx : xl < xh) (hz : 2 / (2 : ℝ) ^ k ≤ zh - zl) (hS : (2 : ℝ) ^ k * (xh - xl) ≤ (S : ℝ)) :
    0 < elemFlowR k xl xh zl zh S := by
  rw [elemFlowR_def]; have h2k := two_pow_pos k; have hD := mul_pos h2k (sub_pos.mpr hx)
  have hz2 := (mul_div_cancel₀ (2 : ℝ) (ne_of_gt h2k)).symm.trans_le
    (mul_le_mul_of_nonneg_left hz h2k.le)
  exact lt_of_lt_of_le Int.zero_lt_one (Int.le_floor.mpr (by
    rw [Int.cast_one, le_div_iff₀ hD, one_mul]; nlinarith [lt_of_lt_of_le hD hS]))

/-- Forward step of the invertible non-linear element-wise flow on $[\bar{x}_l, \bar{x}_h)$. -/
noncomputable def elemFlowForwardOnInterval (k S : ℕ) (xl xh zl zh xBar : ℝ) (rd : ℤ) : ℝ × ℤ :=
  let zr := mstForward k (elemFlowR k xl xh zl zh S).toNat S (xBar - xl) rd; (zr.1 + zl, zr.2)
/-- Inverse step of the invertible non-linear element-wise flow on $[\bar{z}_l, \bar{z}_h)$. -/
noncomputable def elemFlowInverseOnInterval (k S : ℕ) (xl xh zl zh zBar : ℝ) (re : ℤ) : ℝ × ℤ :=
  let xr := mstInverse k (elemFlowR k xl xh zl zh S).toNat S (zBar - zl) re; (xr.1 + xl, xr.2)
/-- Forward non-linear element-wise flow step on $[\bar{x}_l, \bar{x}_h)$ coupled with UBCS. -/
noncomputable def elemFlowUbcsForwardOnInterval (M K k S : ℕ) (xl xh zl zh xBar : ℝ)
    (st : UBCSState) : ℝ × UBCSState :=
  let zs := mstUbcsForward M K k (elemFlowR k xl xh zl zh S).toNat S (xBar - xl) st
  (zs.1 + zl, zs.2)
/-- Inverse non-linear element-wise flow step on $[\bar{z}_l, \bar{z}_h)$ coupled with UBCS. -/
noncomputable def elemFlowUbcsInverseOnInterval (M K k S : ℕ) (xl xh zl zh zBar : ℝ)
    (st : UBCSState) : ℝ × UBCSState :=
  let xs := mstUbcsInverse M K k (elemFlowR k xl xh zl zh S).toNat S (zBar - zl) st
  (xs.1 + xl, xs.2)
theorem elemFlowForwardOnInterval_def (k S : ℕ) (xl xh zl zh xBar : ℝ) (rd : ℤ) :
    elemFlowForwardOnInterval k S xl xh zl zh xBar rd =
      let zr := mstForward k (elemFlowR k xl xh zl zh S).toNat S (xBar - xl) rd
      (zr.1 + zl, zr.2) := by rfl
theorem elemFlowInverseOnInterval_def (k S : ℕ) (xl xh zl zh zBar : ℝ) (re : ℤ) :
    elemFlowInverseOnInterval k S xl xh zl zh zBar re =
      let xr := mstInverse k (elemFlowR k xl xh zl zh S).toNat S (zBar - zl) re
      (xr.1 + xl, xr.2) := by rfl
theorem elemFlowUbcsForwardOnInterval_def (M K k S : ℕ) (xl xh zl zh xBar : ℝ) (st : UBCSState) :
    elemFlowUbcsForwardOnInterval M K k S xl xh zl zh xBar st =
      let zs := mstUbcsForward M K k (elemFlowR k xl xh zl zh S).toNat S (xBar - xl) st
      (zs.1 + zl, zs.2) := by rfl
theorem elemFlowUbcsInverseOnInterval_def (M K k S : ℕ) (xl xh zl zh zBar : ℝ) (st : UBCSState) :
    elemFlowUbcsInverseOnInterval M K k S xl xh zl zh zBar st =
      let xs := mstUbcsInverse M K k (elemFlowR k xl xh zl zh S).toNat S (zBar - zl) st
      (xs.1 + xl, xs.2) := by rfl
/-- The output $\bar{z}$ of `elemFlowForwardOnInterval` is $k$-quantized when $\bar{z}_l$ is. -/
theorem isQuantized_elemFlowForwardOnInterval_fst (k S : ℕ) (xl xh : ℝ) {zl : ℝ}
    (hzl : IsQuantized k zl) (zh xBar : ℝ) (rd : ℤ) :
    IsQuantized k (elemFlowForwardOnInterval k S xl xh zl zh xBar rd).1 :=
  isQuantized_add (isQuantized_mstForward_fst k _ S (xBar - xl) rd) hzl
/-- The output $\bar{x}$ of `elemFlowInverseOnInterval` is $k$-quantized when $\bar{x}_l$ is. -/
theorem isQuantized_elemFlowInverseOnInterval_fst (k S : ℕ) {xl : ℝ}
    (hxl : IsQuantized k xl) (xh zl zh zBar : ℝ) (re : ℤ) :
    IsQuantized k (elemFlowInverseOnInterval k S xl xh zl zh zBar re).1 :=
  isQuantized_add (isQuantized_mstInverse_fst k _ S (zBar - zl) re) hxl
/-- The encoded remainder $r_e$ of `elemFlowForwardOnInterval` satisfies $0 \le r_e < S$. -/
theorem elemFlowForwardOnInterval_snd_bounds (k : ℕ) {S : ℕ} (hS : 0 < S)
    (xl xh zl zh xBar : ℝ) (rd : ℤ) :
    0 ≤ (elemFlowForwardOnInterval k S xl xh zl zh xBar rd).2 ∧
      (elemFlowForwardOnInterval k S xl xh zl zh xBar rd).2 < (S : ℤ) :=
  ⟨mstForward_snd_nonneg k _ hS (xBar - xl) rd, mstForward_snd_lt k _ hS (xBar - xl) rd⟩

/-- Lower codomain range preservation: $\bar{z}_l \le \bar{z}$ for $\bar{x} \ge \bar{x}_l$. -/
theorem elemFlowForwardOnInterval_fst_ge_zl {k S : ℕ} (hS : 0 < S) {xl xh zl zh xBar : ℝ}
    (hxl : IsQuantized k xl) (hx : IsQuantized k xBar) (hxl_le : xl ≤ xBar)
    {rd : ℤ} (hrd0 : 0 ≤ rd) :
    zl ≤ (elemFlowForwardOnInterval k S xl xh zl zh xBar rd).1 := by
  simp only [elemFlowForwardOnInterval_def, mstForward_def, mstIntForward_def, dequantizeInt_def]
  have hSp : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS
  have hxHat : 0 ≤ quantizeInt k (xBar - xl) := by
    rw [quantizeInt_sub_of_isQuantized hx hxl, sub_nonneg]
    exact (quantizeInt_le_iff_of_isQuantized hxl hx).mpr hxl_le
  have hy : 0 ≤ ((elemFlowR k xl xh zl zh S).toNat : ℤ) * quantizeInt k (xBar - xl) + rd :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hxHat) hrd0
  have hdiv : (0 : ℝ) ≤ (((((elemFlowR k xl xh zl zh S).toNat : ℤ) *
      quantizeInt k (xBar - xl) + rd) / (S : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k :=
    div_nonneg (by exact_mod_cast Int.ediv_nonneg hy hSp.le) (two_pow_pos k).le
  linarith

/-- Upper codomain range preservation: $\bar{z} \le \bar{z}_h - 2^{-k}$ on $[\bar{x}_l,
\bar{x}_h)$. -/
theorem elemFlowForwardOnInterval_fst_le_zh_sub {k S : ℕ} (hS : 0 < S) {xl xh zl zh xBar : ℝ}
    (hxl : IsQuantized k xl) (hxh : IsQuantized k xh) (hzl : IsQuantized k zl)
    (hzh : IsQuantized k zh) (hx : IsQuantized k xBar) (hxl_le : xl ≤ xBar) (hx_lt : xBar < xh)
    (hR : 0 < elemFlowR k xl xh zl zh S) {rd : ℤ} (hrdR : rd < elemFlowR k xl xh zl zh S) :
    (elemFlowForwardOnInterval k S xl xh zl zh xBar rd).1 ≤ zh - 1 / (2 : ℝ) ^ k := by
  have hSp : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS
  have hxl_lt_xh : xl < xh := lt_of_le_of_lt hxl_le hx_lt
  have hxDiff : quantizeInt k (xBar - xl) ≤ quantizeInt k xh - quantizeInt k xl - 1 := by
    rw [quantizeInt_sub_of_isQuantized hx hxl]
    linarith [Int.le_sub_one_of_lt ((quantizeInt_lt_iff_of_isQuantized hx hxh).mpr hx_lt)]
  have hmax := elemFlowRInt_max_intermediate_le
    ((quantizeInt_lt_iff_of_isQuantized hxl hxh).mpr hxl_lt_xh)
    (quantizeInt k zl) (quantizeInt k zh) S
  rw [← elemFlowR_eq_elemFlowRInt_of_isQuantized hxl hxh hzl hzh hxl_lt_xh S] at hmax
  have hy : ((elemFlowR k xl xh zl zh S).toNat : ℤ) * quantizeInt k (xBar - xl) + rd ≤
      (quantizeInt k zh - quantizeInt k zl - 1) * (S : ℤ) := by
    rw [Int.toNat_of_nonneg hR.le]
    linarith [mul_le_mul_of_nonneg_left hxDiff hR.le, Int.le_sub_one_of_lt hrdR]
  have hzHatR : (((((elemFlowR k xl xh zl zh S).toNat : ℤ) * quantizeInt k (xBar - xl) + rd) /
      (S : ℤ) : ℤ) : ℝ) ≤ ((quantizeInt k zh : ℤ) : ℝ) - ((quantizeInt k zl : ℤ) : ℝ) - 1 := by
    exact_mod_cast (Int.ediv_le_ediv hSp hy).trans_eq (Int.mul_ediv_cancel _ (ne_of_gt hSp))
  have hzlEq := dequantizeInt_quantizeInt_of_isQuantized hzl
  have hzhEq := dequantizeInt_quantizeInt_of_isQuantized hzh
  rw [dequantizeInt_def] at hzlEq hzhEq
  simp only [elemFlowForwardOnInterval_def, mstForward_def, mstIntForward_def, dequantizeInt_def]
  have hdiv := div_le_div_of_nonneg_right hzHatR (two_pow_pos k).le
  rw [sub_div, sub_div, hzhEq, hzlEq] at hdiv; linarith

/-- Strict upper codomain bound $\bar{z} < \bar{z}_h$ for `elemFlowForwardOnInterval`. -/
theorem elemFlowForwardOnInterval_fst_lt_zh {k S : ℕ} (hS : 0 < S) {xl xh zl zh xBar : ℝ}
    (hxl : IsQuantized k xl) (hxh : IsQuantized k xh) (hzl : IsQuantized k zl)
    (hzh : IsQuantized k zh) (hx : IsQuantized k xBar) (hxl_le : xl ≤ xBar) (hx_lt : xBar < xh)
    (hR : 0 < elemFlowR k xl xh zl zh S) {rd : ℤ} (hrdR : rd < elemFlowR k xl xh zl zh S) :
    (elemFlowForwardOnInterval k S xl xh zl zh xBar rd).1 < zh :=
  lt_of_le_of_lt (elemFlowForwardOnInterval_fst_le_zh_sub hS hxl hxh hzl hzh hx hxl_le hx_lt hR
    hrdR) (sub_lt_self zh (div_pos one_pos (two_pow_pos k)))

/-- Disjoint partition interval uniqueness for any strictly increasing grid $z_{\mathrm{grid}}$. -/
theorem elemFlow_interval_unique {zGrid : ℤ → ℝ} (hzGrid : StrictMono zGrid) {zBar : ℝ} {i j : ℤ}
    (hi : zGrid i ≤ zBar ∧ zBar < zGrid (i + 1)) (hj : zGrid j ≤ zBar ∧ zBar < zGrid (j + 1)) :
    j = i := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hzGrid.monotone (Int.add_one_le_of_lt hlt), hi.1, hj.2]
  · linarith [hzGrid.monotone (Int.add_one_le_of_lt hgt), hi.2, hj.1]

/-- Exact round-trip invertibility: `elemFlowInverseOnInterval` left-inverts
`elemFlowForwardOnInterval`. -/
@[simp, grind =] theorem elemFlowInverseOnInterval_elemFlowForwardOnInterval {k S : ℕ}
    {xl xh zl zh xBar : ℝ} (hxl : IsQuantized k xl) (hx : IsQuantized k xBar)
    {rd : ℤ} (hrd0 : 0 ≤ rd) (hrdR : rd < elemFlowR k xl xh zl zh S) :
    elemFlowInverseOnInterval k S xl xh zl zh
      (elemFlowForwardOnInterval k S xl xh zl zh xBar rd).1
      (elemFlowForwardOnInterval k S xl xh zl zh xBar rd).2 = (xBar, rd) := by
  have hR := lt_of_le_of_lt hrd0 hrdR
  dsimp only [elemFlowForwardOnInterval, elemFlowInverseOnInterval]
  rw [add_sub_cancel_right, mstInverse_mstForward (Int.lt_toNat.mpr hR) S
    (isQuantized_sub hx hxl) hrd0 (by rwa [Int.toNat_of_nonneg hR.le]), sub_add_cancel]

/-- Exact round-trip invertibility: `elemFlowForwardOnInterval` right-inverts
`elemFlowInverseOnInterval`. -/
@[simp, grind =] theorem elemFlowForwardOnInterval_elemFlowInverseOnInterval {k S : ℕ} (hS : 0 < S)
    {xl xh zl zh zBar : ℝ} (hzl : IsQuantized k zl) (hz : IsQuantized k zBar)
    {re : ℤ} (hre0 : 0 ≤ re) (hreS : re < (S : ℤ)) :
    elemFlowForwardOnInterval k S xl xh zl zh
      (elemFlowInverseOnInterval k S xl xh zl zh zBar re).1
      (elemFlowInverseOnInterval k S xl xh zl zh zBar re).2 = (zBar, re) := by
  dsimp only [elemFlowForwardOnInterval, elemFlowInverseOnInterval]
  rw [add_sub_cancel_right, mstForward_mstInverse k (elemFlowR k xl xh zl zh S).toNat hS
    (isQuantized_sub hz hzl) hre0 hreS, sub_add_cancel]

/-- Partition-based round-trip theorem on an ordered grid. -/
theorem elemFlowInverse_elemFlowForward_on_grid {k S : ℕ} (hS : 0 < S)
    {xGrid zGrid : ℤ → ℝ} (hzGrid : StrictMono zGrid) {i j : ℤ} {xBar : ℝ} {rd : ℤ}
    (hxi : IsQuantized k (xGrid i)) (hxi1 : IsQuantized k (xGrid (i + 1)))
    (hzi : IsQuantized k (zGrid i)) (hzi1 : IsQuantized k (zGrid (i + 1)))
    (hx : IsQuantized k xBar) (hx_ge : xGrid i ≤ xBar) (hx_lt : xBar < xGrid (i + 1))
    (hrd0 : 0 ≤ rd) (hrdR : rd < elemFlowR k (xGrid i) (xGrid (i + 1)) (zGrid i) (zGrid (i + 1)) S)
    (hj : zGrid j ≤ (elemFlowForwardOnInterval k S (xGrid i) (xGrid (i + 1)) (zGrid i)
        (zGrid (i + 1)) xBar rd).1 ∧
      (elemFlowForwardOnInterval k S (xGrid i) (xGrid (i + 1)) (zGrid i) (zGrid (i + 1))
        xBar rd).1 < zGrid (j + 1)) :
    elemFlowInverseOnInterval k S (xGrid j) (xGrid (j + 1)) (zGrid j) (zGrid (j + 1))
      (elemFlowForwardOnInterval k S (xGrid i) (xGrid (i + 1)) (zGrid i) (zGrid (i + 1)) xBar rd).1
      (elemFlowForwardOnInterval k S (xGrid i) (xGrid (i + 1)) (zGrid i) (zGrid (i + 1)) xBar rd).2
      = (xBar, rd) := by
  cases elemFlow_interval_unique hzGrid ⟨elemFlowForwardOnInterval_fst_ge_zl hS hxi hx hx_ge hrd0,
    elemFlowForwardOnInterval_fst_lt_zh hS hxi hxi1 hzi hzi1 hx hx_ge hx_lt
      (lt_of_le_of_lt hrd0 hrdR) hrdR⟩ hj
  exact elemFlowInverseOnInterval_elemFlowForwardOnInterval hxi hx hrd0 hrdR

/-- Exact UBCS-coupled round-trip identity on $[\bar{x}_l, \bar{x}_h)$. -/
@[simp, grind =] theorem elemFlowUbcsInverseOnInterval_elemFlowUbcsForwardOnInterval
    {M K k S rd : ℕ} {xl xh zl zh xBar : ℝ} {st0 : UBCSState}
    (hc_lo : 2 ^ M ≤ st0.c) (hc_hi : st0.c < 2 ^ (M + K)) (hxl : IsQuantized k xl)
    (hx : IsQuantized k xBar) (hrd : rd < (elemFlowR k xl xh zl zh S).toNat) (hS : 0 < S) :
    elemFlowUbcsInverseOnInterval M K k S xl xh zl zh
      (elemFlowUbcsForwardOnInterval M K k S xl xh zl zh xBar
        (ubcsEncodeStep M K (elemFlowR k xl xh zl zh S).toNat rd st0)).1
      (elemFlowUbcsForwardOnInterval M K k S xl xh zl zh xBar
        (ubcsEncodeStep M K (elemFlowR k xl xh zl zh S).toNat rd st0)).2 =
      (xBar, ubcsEncodeStep M K (elemFlowR k xl xh zl zh S).toNat rd st0) := by
  dsimp only [elemFlowUbcsForwardOnInterval, elemFlowUbcsInverseOnInterval]
  rw [add_sub_cancel_right, mstUbcsInverse_mstUbcsForward hc_lo hc_hi (isQuantized_sub hx hxl) hrd
    hS, sub_add_cancel]

/-! ### 3. Second-Order Lagrange Taylor Error and Codelength Bounds on $C^2$ Flows -/

/-- Second-order Lagrange Taylor expansion on $[x_l, x_h]$ from `ContDiff ℝ 2 f`. -/
theorem exists_taylor_lagrange_second_order {f : ℝ → ℝ} {xl xh xBar y : ℝ}
    (hf : ContDiff ℝ 2 f) (hx : xl < xh) (hxBar : xBar ∈ Set.Icc xl xh) (hy : y ∈ Set.Icc xl xh) :
    ∃ ξ ∈ Set.Ioo xl xh,
      f y = f xBar + (y - xBar) * deriv f xBar + (y - xBar) ^ 2 / 2 * iteratedDeriv 2 f ξ := by
  by_cases h_eq : xBar = y
  · subst h_eq; exact ⟨(xl + xh) / 2, ⟨by linarith, by linarith⟩, by ring⟩
  · obtain ⟨ξ, hξ, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h_eq
      (hf.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) f (Set.uIcc xBar y))
    have ht : taylorWithinEval f 1 (Set.uIcc xBar y) xBar y =
        f xBar + (y - xBar) * deriv f xBar := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
        (hf.differentiable (by decide)).differentiableAt.derivWithin
          (uniqueDiffOn_uIcc h_eq xBar Set.left_mem_uIcc)]; simp [smul_eq_mul]
    rw [ht, show (((1 : ℕ) + 1).factorial : ℝ) = 2 by norm_num [Nat.factorial]] at heq
    exact ⟨ξ, ⟨lt_of_le_of_lt (le_min hxBar.1 hy.1) hξ.1,
      lt_of_lt_of_le hξ.2 (max_le hxBar.2 hy.2)⟩, by linarith⟩

/-- Second-order Taylor slope approximation bound for a $C^2$ flow on $[\bar{x}_l, \bar{x}_h]$. -/
theorem elemFlow_slope_approx_bound (k : ℕ) {f : ℝ → ℝ} {xl xh xBar M2 : ℝ}
    (hf : ContDiff ℝ 2 f) (hxl_le : xl ≤ xBar) (hx_le : xBar ≤ xh) (hx : xl < xh)
    (hf'' : ∀ ξ ∈ Set.Icc xl xh, |iteratedDeriv 2 f ξ| ≤ M2) :
    |deriv f xBar - (quantize k (f xh) - quantize k (f xl)) / (xh - xl)| ≤
      M2 / 2 * (xh - xl) + (2 / (2 : ℝ) ^ k) / (xh - xl) := by
  obtain ⟨ξl, hξl, htL⟩ :=
    exists_taylor_lagrange_second_order hf hx ⟨hxl_le, hx_le⟩ ⟨le_rfl, hx.le⟩
  obtain ⟨ξh, hξh, htH⟩ :=
    exists_taylor_lagrange_second_order hf hx ⟨hxl_le, hx_le⟩ ⟨hx.le, le_rfl⟩
  have hrl := hf'' ξl (Set.Ioo_subset_Icc_self hξl)
  have hrh := hf'' ξh (Set.Ioo_subset_Icc_self hξh)
  have hdx := sub_pos.mpr hx; have hdx0 := ne_of_gt hdx
  have h1 : (0 : ℝ) ≤ (xh - xBar) ^ 2 / 2 := by positivity
  have h2 : (0 : ℝ) ≤ (xl - xBar) ^ 2 / 2 := by positivity
  have ha := abs_sub ((xh - xBar) ^ 2 / 2 * iteratedDeriv 2 f ξh)
    ((xl - xBar) ^ 2 / 2 * iteratedDeriv 2 f ξl)
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2] at ha
  have hrem : |(xh - xBar) ^ 2 / 2 * iteratedDeriv 2 f ξh -
      (xl - xBar) ^ 2 / 2 * iteratedDeriv 2 f ξl| ≤ M2 / 2 * (xh - xl) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hrh h1, mul_le_mul_of_nonneg_left hrl h2,
      mul_nonneg (sub_nonneg.mpr hx_le) (sub_nonneg.mpr hxl_le), le_trans (abs_nonneg _) hrl]
  have hq : |(quantize k (f xh) - quantize k (f xl)) - (f xh - f xl)| ≤ 2 / (2 : ℝ) ^ k := by
    rw [show (quantize k (f xh) - quantize k (f xl)) - (f xh - f xl) =
      (quantize k (f xh) - f xh) - (quantize k (f xl) - f xl) by ring]
    linarith [abs_sub (quantize k (f xh) - f xh) (quantize k (f xl) - f xl),
      abs_quantize_sub_lt k (f xh), abs_quantize_sub_lt k (f xl),
      show 1 / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k = 2 / (2 : ℝ) ^ k by ring]
  have hnum : |(xh - xl) * deriv f xBar - (quantize k (f xh) - quantize k (f xl))| ≤
      M2 / 2 * (xh - xl) ^ 2 + 2 / (2 : ℝ) ^ k := by
    rw [show (xh - xl) * deriv f xBar - (quantize k (f xh) - quantize k (f xl)) =
      -((xh - xBar) ^ 2 / 2 * iteratedDeriv 2 f ξh - (xl - xBar) ^ 2 / 2 * iteratedDeriv 2 f ξl) -
        ((quantize k (f xh) - quantize k (f xl)) - (f xh - f xl)) by rw [htH, htL]; ring]
    have hb := abs_sub
      (-((xh - xBar) ^ 2 / 2 * iteratedDeriv 2 f ξh - (xl - xBar) ^ 2 / 2 * iteratedDeriv 2 f ξl))
      ((quantize k (f xh) - quantize k (f xl)) - (f xh - f xl))
    rw [abs_neg] at hb; linarith
  rw [show deriv f xBar - (quantize k (f xh) - quantize k (f xl)) / (xh - xl) =
      ((xh - xl) * deriv f xBar - (quantize k (f xh) - quantize k (f xl))) / (xh - xl) by
    field_simp, abs_div, abs_of_pos hdx]
  exact (div_le_div_of_nonneg_right hnum hdx.le).trans_eq (by field_simp)

/-- Quantized piecewise-linear interpolation error bound on $C^2$ flows. -/
theorem elemFlow_linearInterp_approx_bound (k : ℕ) {f : ℝ → ℝ} {xl xh xBar M2 : ℝ}
    (hf : ContDiff ℝ 2 f) (hxl_le : xl ≤ xBar) (hx_le : xBar ≤ xh) (hx : xl < xh)
    (hf'' : ∀ ξ ∈ Set.Icc xl xh, |iteratedDeriv 2 f ξ| ≤ M2) :
    |linearInterp xl xh (quantize k (f xl)) (quantize k (f xh)) xBar - f xBar| <
      M2 / 8 * (xh - xl) ^ 2 + 1 / (2 : ℝ) ^ k := by
  obtain ⟨ξl, hξl, htL⟩ :=
    exists_taylor_lagrange_second_order hf hx ⟨hxl_le, hx_le⟩ ⟨le_rfl, hx.le⟩
  obtain ⟨ξh, hξh, htH⟩ :=
    exists_taylor_lagrange_second_order hf hx ⟨hxl_le, hx_le⟩ ⟨hx.le, le_rfl⟩
  have hrl := hf'' ξl (Set.Ioo_subset_Icc_self hξl)
  have hrh := hf'' ξh (Set.Ioo_subset_Icc_self hξh)
  have hdx := sub_pos.mpr hx; have hdx0 := ne_of_gt hdx
  have h1 := sub_nonneg.mpr hx_le; have h2 := sub_nonneg.mpr hxl_le
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) hrl
  have hpos1 : 0 ≤ (xh - xBar) * (xBar - xl) / (2 * (xh - xl)) := by positivity
  have hsec : |linearInterp xl xh (f xl) (f xh) xBar - f xBar| ≤ M2 / 8 * (xh - xl) ^ 2 := by
    rw [show linearInterp xl xh (f xl) (f xh) xBar - f xBar = (xh - xBar) * (xBar - xl) /
        (2 * (xh - xl)) * ((xh - xBar) * iteratedDeriv 2 f ξh + (xBar - xl) * iteratedDeriv 2 f ξl)
      by rw [linearInterp_def, htL, htH]; field_simp; ring, abs_mul, abs_of_nonneg hpos1]
    have ha := abs_add_le ((xh - xBar) * iteratedDeriv 2 f ξh) ((xBar - xl) * iteratedDeriv 2 f ξl)
    rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2] at ha
    have hc : |(xh - xBar) * iteratedDeriv 2 f ξh + (xBar - xl) * iteratedDeriv 2 f ξl| ≤
        M2 * (xh - xl) := by linarith [mul_le_mul_of_nonneg_left hrh h1,
      mul_le_mul_of_nonneg_left hrl h2]
    refine (mul_le_mul_of_nonneg_left hc hpos1).trans ?_
    rw [show (xh - xBar) * (xBar - xl) / (2 * (xh - xl)) * (M2 * (xh - xl)) =
      M2 / 2 * ((xh - xBar) * (xBar - xl)) by field_simp]
    nlinarith [sq_nonneg ((xh - xBar) - (xBar - xl))]
  have hw1 := div_nonneg h1 hdx.le; have hw2 := div_nonneg h2 hdx.le
  have hw_sum : (xh - xBar) / (xh - xl) + (xBar - xl) / (xh - xl) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hdx0]
  have hq : |linearInterp xl xh (quantize k (f xl)) (quantize k (f xh)) xBar -
      linearInterp xl xh (f xl) (f xh) xBar| < 1 / (2 : ℝ) ^ k := by
    rw [show linearInterp xl xh (quantize k (f xl)) (quantize k (f xh)) xBar -
        linearInterp xl xh (f xl) (f xh) xBar =
        ((xh - xBar) / (xh - xl)) * (quantize k (f xl) - f xl) +
          ((xBar - xl) / (xh - xl)) * (quantize k (f xh) - f xh) by
      rw [linearInterp_def, linearInterp_def]; field_simp; ring]
    have hb := abs_add_le (((xh - xBar) / (xh - xl)) * (quantize k (f xl) - f xl))
      (((xBar - xl) / (xh - xl)) * (quantize k (f xh) - f xh))
    rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2] at hb
    have hqL := abs_quantize_sub_lt k (f xl); have hqH := abs_quantize_sub_lt k (f xh)
    have hs : ((xh - xBar) / (xh - xl)) * (1 / (2 : ℝ) ^ k) +
        ((xBar - xl) / (xh - xl)) * (1 / (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by
      rw [← add_mul, hw_sum, one_mul]
    rcases eq_or_lt_of_le hw1 with h0 | hp1
    · linarith [mul_le_mul_of_nonneg_left hqL.le hw1,
        mul_lt_mul_of_pos_left hqH (by linarith : 0 < (xBar - xl) / (xh - xl))]
    · linarith [mul_lt_mul_of_pos_left hqL hp1, mul_le_mul_of_nonneg_left hqH.le hw2]
  linarith [abs_sub_le (linearInterp xl xh (quantize k (f xl)) (quantize k (f xh)) xBar)
    (linearInterp xl xh (f xl) (f xh) xBar) (f xBar)]

/-- Upper bound on the discretized slope ratio $R / S$. -/
theorem elemFlowR_div_S_le (k : ℕ) {xl xh : ℝ} (hx : xl < xh) (zl zh : ℝ) {S : ℕ} (hS : 0 < S) :
    (elemFlowR k xl xh zl zh S : ℝ) / (S : ℝ) ≤
      (zh - zl - (1 / (2 : ℝ) ^ k) * (1 - 1 / (S : ℝ))) / (xh - xl) := by
  rw [elemFlowR_def]; have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS0 := ne_of_gt hSR; have h2k0 := two_pow_ne_zero k; have hdx0 := ne_of_gt (sub_pos.mpr hx)
  exact (div_le_div_of_nonneg_right (Int.floor_le _) hSR.le).trans_eq (by field_simp; ring)

/-- Strict lower bound on the discretized slope ratio $R / S$. -/
theorem lt_elemFlowR_div_S (k : ℕ) {xl xh : ℝ} (hx : xl < xh) (zl zh : ℝ) {S : ℕ} (hS : 0 < S) :
    (zh - zl - (1 / (2 : ℝ) ^ k) * (1 - 1 / (S : ℝ))) / (xh - xl) - 1 / (S : ℝ) <
      (elemFlowR k xl xh zl zh S : ℝ) / (S : ℝ) := by
  rw [elemFlowR_def]; have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS0 := ne_of_gt hSR; have h2k0 := two_pow_ne_zero k; have hdx0 := ne_of_gt (sub_pos.mpr hx)
  have hsub : (((2 : ℝ) ^ k * (zh - zl) - 1) * (S : ℝ) + 1) / ((2 : ℝ) ^ k * (xh - xl)) - 1 <
      (⌊(((2 : ℝ) ^ k * (zh - zl) - 1) * (S : ℝ) + 1) / ((2 : ℝ) ^ k * (xh - xl))⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one
      ((((2 : ℝ) ^ k * (zh - zl) - 1) * (S : ℝ) + 1) / ((2 : ℝ) ^ k * (xh - xl)))]
  exact lt_of_eq_of_lt (by field_simp; ring) (div_lt_div_of_pos_right hsub hSR)

/-- Rational slope approximation error $|\frac{R}{S} - \frac{\bar{z}_h - \bar{z}_l}{\bar{x}_h -
\bar{x}_l}| \le \frac{1}{S} + \frac{2^{-k}}{\bar{x}_h - \bar{x}_l}$. -/
theorem abs_elemFlowR_div_S_sub_slope_le (k : ℕ) {xl xh : ℝ} (hx : xl < xh) (zl zh : ℝ)
    {S : ℕ} (hS : 0 < S) :
    |(elemFlowR k xl xh zl zh S : ℝ) / (S : ℝ) - (zh - zl) / (xh - xl)| ≤
      1 / (S : ℝ) + (1 / (2 : ℝ) ^ k) / (xh - xl) := by
  have hSR : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hdx := sub_pos.mpr hx
  have h1S_nn : 0 ≤ 1 - 1 / (S : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hSR hSpos.le)
  have hup := elemFlowR_div_S_le k hx zl zh hS; have hlow := lt_elemFlowR_div_S k hx zl zh hS
  rw [sub_div] at hup hlow
  have htnn := div_nonneg (mul_nonneg (by positivity : 0 ≤ 1 / (2 : ℝ) ^ k) h1S_nn) hdx.le
  have htle : ((1 / (2 : ℝ) ^ k) * (1 - 1 / (S : ℝ))) / (xh - xl) ≤
      (1 / (2 : ℝ) ^ k) / (xh - xl) :=
    div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (by linarith [show (0 : ℝ) ≤ 1 / (S : ℝ) by positivity]) (by positivity)).trans_eq
      (mul_one _)) hdx.le
  rw [abs_le]; exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (S : ℝ) by positivity],
    by linarith [show (0 : ℝ) ≤ 1 / (S : ℝ) by positivity]⟩

/-- Discretization error between $\bar{z}$ and $f_{\mathrm{inp}}(\bar{x})$. -/
theorem abs_elemFlowForwardOnInterval_sub_linearInterp_le {k S : ℕ} (hS : 0 < S)
    {xl xh zl zh xBar : ℝ} (hxl : IsQuantized k xl) (hx : IsQuantized k xBar)
    (hxl_le : xl ≤ xBar) (hx_le : xBar ≤ xh) (hxl_lt : xl < xh)
    {rd : ℤ} (hrd0 : 0 ≤ rd) (hrdR : rd < elemFlowR k xl xh zl zh S) :
    |(elemFlowForwardOnInterval k S xl xh zl zh xBar rd).1 - linearInterp xl xh zl zh xBar| ≤
      max (1 / (2 : ℝ) ^ k) (((elemFlowR k xl xh zl zh S : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k)) +
        (xh - xl) / (S : ℝ) + 1 / (2 : ℝ) ^ k := by
  have hR := lt_of_le_of_lt hrd0 hrdR; set R := (elemFlowR k xl xh zl zh S).toNat
  have hRcast : (R : ℝ) = (elemFlowR k xl xh zl zh S : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hR.le
  have hmst := abs_mstForward_fst_sub_rat_mul_le k hS (isQuantized_sub hx hxl) hrd0
    (by rwa [Int.toNat_of_nonneg hR.le])
  have hterm2 : |((R : ℝ) / (S : ℝ) - (zh - zl) / (xh - xl)) * (xBar - xl)| ≤
      (xh - xl) / (S : ℝ) + 1 / (2 : ℝ) ^ k := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hxl_le), hRcast]
    exact (mul_le_mul (abs_elemFlowR_div_S_sub_slope_le k hxl_lt zl zh hS)
      (sub_le_sub_right hx_le xl) (sub_nonneg.mpr hxl_le) (by positivity)).trans_eq
      (by rw [add_mul, one_div_mul_eq_div, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hxl_lt))])
  rw [show (elemFlowForwardOnInterval k S xl xh zl zh xBar rd).1 - linearInterp xl xh zl zh xBar =
      ((mstForward k R S (xBar - xl) rd).1 - (R : ℝ) / (S : ℝ) * (xBar - xl)) +
        (((R : ℝ) / (S : ℝ) - (zh - zl) / (xh - xl)) * (xBar - xl)) by
    rw [elemFlowForwardOnInterval_def, linearInterp_def]; dsimp only [R]; ring]
  exact (abs_add_le _ _).trans ((add_le_add hmst hterm2).trans_eq (by rw [hRcast]; ring))

/-- Total forward discretization error bound ($O(S^{-1}, 2^{-k}, 2^{-2h})$) on $C^2$ flows. -/
theorem elemFlow_total_forward_error_bound {k S : ℕ} (hS : 0 < S) {f : ℝ → ℝ}
    {xl xh xBar M2 : ℝ} (hf : ContDiff ℝ 2 f) (hxl : IsQuantized k xl) (hx : IsQuantized k xBar)
    (hxl_le : xl ≤ xBar) (hx_le : xBar ≤ xh) (hxl_lt : xl < xh)
    (hf'' : ∀ ξ ∈ Set.Icc xl xh, |iteratedDeriv 2 f ξ| ≤ M2) {rd : ℤ} (hrd0 : 0 ≤ rd)
    (hrdR : rd < elemFlowR k xl xh (quantize k (f xl)) (quantize k (f xh)) S) :
    |(elemFlowForwardOnInterval k S xl xh (quantize k (f xl)) (quantize k (f xh)) xBar rd).1 -
        f xBar| <
      max 1 (deriv f xBar + M2 / 2 * (xh - xl) + (2 / (2 : ℝ) ^ k) / (xh - xl)) / (2 : ℝ) ^ k +
        (xh - xl) / (S : ℝ) + 2 / (2 : ℝ) ^ k + M2 / 8 * (xh - xl) ^ 2 := by
  set zl := quantize k (f xl); set zh := quantize k (f xh)
  have h1 := abs_elemFlowForwardOnInterval_sub_linearInterp_le hS hxl hx hxl_le hx_le hxl_lt
    hrd0 hrdR
  have h2 := elemFlow_linearInterp_approx_bound k hf hxl_le hx_le hxl_lt hf''
  have hSR1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have h2k := two_pow_pos k
  have hRS_le : (elemFlowR k xl xh zl zh S : ℝ) / (S : ℝ) ≤ (zh - zl) / (xh - xl) := by
    have hup := elemFlowR_div_S_le k hxl_lt zl zh hS; rw [sub_div] at hup
    linarith [div_nonneg (mul_nonneg (by positivity : 0 ≤ 1 / (2 : ℝ) ^ k)
      (sub_nonneg.mpr (div_le_one_of_le₀ hSR1 hSpos.le))) (sub_pos.mpr hxl_lt).le]
  have hslope := (abs_sub_le_iff.mp (elemFlow_slope_approx_bound k hf hxl_le hx_le hxl_lt hf'')).2
  have hR_bound : ((elemFlowR k xl xh zl zh S : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k) ≤
      (deriv f xBar + M2 / 2 * (xh - xl) + (2 / (2 : ℝ) ^ k) / (xh - xl)) / (2 : ℝ) ^ k :=
    ((by rw [div_div]; exact div_le_div_of_nonneg_right (by linarith) (mul_pos hSpos h2k).le :
      ((elemFlowR k xl xh zl zh S : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k) ≤
        ((elemFlowR k xl xh zl zh S : ℝ) / (S : ℝ)) / (2 : ℝ) ^ k)).trans
      (div_le_div_of_nonneg_right (by dsimp only [zl, zh]; linarith) h2k.le)
  have hmax : max (1 / (2 : ℝ) ^ k)
      (((elemFlowR k xl xh zl zh S : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k)) ≤
      max 1 (deriv f xBar + M2 / 2 * (xh - xl) + (2 / (2 : ℝ) ^ k) / (xh - xl)) / (2 : ℝ) ^ k :=
    max_le (div_le_div_of_nonneg_right (le_max_left _ _) h2k.le)
      (hR_bound.trans (div_le_div_of_nonneg_right (le_max_right _ _) h2k.le))
  linarith [abs_sub_le (elemFlowForwardOnInterval k S xl xh zl zh xBar rd).1
    (linearInterp xl xh zl zh xBar) (f xBar),
    show 1 / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k = 2 / (2 : ℝ) ^ k by ring]

/-- Quantitative log-Jacobian codelength approximation bound on $C^2$ flows. -/
theorem elemFlow_codelength_approx_bound (k : ℕ) {S : ℕ} (hS : 0 < S) {f : ℝ → ℝ}
    {xl xh xBar M2 : ℝ} (hf : ContDiff ℝ 2 f)
    (hxl_le : xl ≤ xBar) (hx_le : xBar ≤ xh) (hx : xl < xh)
    (hf'' : ∀ ξ ∈ Set.Icc xl xh, |iteratedDeriv 2 f ξ| ≤ M2)
    (hderiv : 1 / (S : ℝ) + (3 / (2 : ℝ) ^ k) / (xh - xl) + M2 / 2 * (xh - xl) < deriv f xBar) :
    0 < elemFlowR k xl xh (quantize k (f xl)) (quantize k (f xh)) S ∧
      |mstCodelength (elemFlowR k xl xh (quantize k (f xl)) (quantize k (f xh)) S).toNat S -
          (-Real.logb 2 |deriv f xBar|)| ≤
        Real.logb 2 (deriv f xBar / (deriv f xBar -
          (1 / (S : ℝ) + (3 / (2 : ℝ) ^ k) / (xh - xl) + M2 / 2 * (xh - xl)))) := by
  set zl := quantize k (f xl); set zh := quantize k (f xh)
  set δ := 1 / (S : ℝ) + (3 / (2 : ℝ) ^ k) / (xh - xl) + M2 / 2 * (xh - xl)
  have hdx := sub_pos.mpr hx; have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) (hf'' xBar ⟨hxl_le, hx_le⟩)
  have hRS_err : |deriv f xBar - (elemFlowR k xl xh zl zh S : ℝ) / (S : ℝ)| ≤ δ := by
    have htri := abs_sub_le (deriv f xBar) ((zh - zl) / (xh - xl))
      ((elemFlowR k xl xh zl zh S : ℝ) / (S : ℝ))
    rw [abs_sub_comm ((zh - zl) / (xh - xl))] at htri
    linarith [elemFlow_slope_approx_bound k hf hxl_le hx_le hx hf'',
      abs_elemFlowR_div_S_sub_slope_le k hx zl zh hS,
      show (M2 / 2 * (xh - xl) + (2 / (2 : ℝ) ^ k) / (xh - xl)) +
        (1 / (S : ℝ) + (1 / (2 : ℝ) ^ k) / (xh - xl)) = δ by dsimp only [δ]; ring]
  have hRS_pos : 0 < (elemFlowR k xl xh zl zh S : ℝ) / (S : ℝ) := by
    linarith [(abs_sub_le_iff.mp hRS_err).1]
  have hR_pos : 0 < elemFlowR k xl xh zl zh S := by
    have hm := mul_lt_mul_of_pos_right hRS_pos hSR
    rw [zero_mul, div_mul_cancel₀ _ (ne_of_gt hSR)] at hm; exact_mod_cast hm
  have hR_cast : (((elemFlowR k xl xh zl zh S).toNat : ℕ) : ℝ) =
      (elemFlowR k xl xh zl zh S : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hR_pos.le
  refine ⟨hR_pos, ?_⟩
  have hcod := mst_prop2_codelength_approx (Int.lt_toNat.mpr hR_pos) hS xBar (by positivity)
    hderiv (by rwa [hR_cast])
  rwa [deriv_scaleFlow] at hcod

end Papers.arxiv_2111_00965
