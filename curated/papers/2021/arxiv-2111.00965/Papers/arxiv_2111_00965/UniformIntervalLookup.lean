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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2111_00965.ElementwiseFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fast Uniform Interval Lookup and Non-Linear $C^2$ Flow Benchmark

This module formalizes the fast $O(1)$ uniform domain and codomain interpolation interval lookup
algorithms, end-to-end non-linear element-wise flows with UBCS round-trip recovery from $\bar{z}$
and the encoded coder state alone, and an intended-domain strictly non-linear $C^2$ flow benchmark
from *iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a Uniform Coder*
(`arXiv:2111.00965v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00965.uniformXIntervalForward`, `uniformXMidpoint`,
  `uniformXIntervalInverse`, `uniformXIntervalInverse_eq_forward`: $O(1)$ uniform $x$-domain
  interpolation interval lookup and exact interval recovery under $2^{-k}\mu + \epsilon <
  2^{-h-1}$.
* `Papers.arxiv_2111_00965.uniformZIntervalInverse`, `uniformZIntervalForward`,
  `uniformZIntervalForward_eq_inverse`: dual $O(1)$ uniform $z$-codomain interval lookup.
* `Papers.arxiv_2111_00965.elemFlowAlg5Forward`, `elemFlowAlg5Inverse`,
  `elemFlowAlg5UbcsForward`, `elemFlowAlg5UbcsInverse`, `elemFlowAlg5Inverse_elemFlowAlg5Forward`,
  `elemFlowAlg5UbcsInverse_elemFlowAlg5UbcsForward`: end-to-end non-linear element-wise flow and
  UBCS-coupled round-trip invertibility recovering $(\bar{x}, \mathrm{st})$ from $\bar{z}$ alone.
* `Papers.arxiv_2111_00965.nonlinearSinFlow`, `nonlinearSinFlowInv`,
  `nonlinear_elemFlow_practical_benchmark`: strictly curved $C^2$ bijection
  $f(x) = 2x + \frac{1}{2}\sin x$ ($f''(\pi/2) = -1/2 \ne 0$) verifying joint round-trip,
  discretization error, and log-Jacobian codelength bounds at $(28, 12, 2^{16}, 4, 32)$.

## Source correspondence

* Appendix B (`\label{alg:ni_ele_x}`, lines 882–960):
  `uniformXIntervalForward` through `elemFlowAlg5UbcsInverse_elemFlowAlg5UbcsForward`.
* Section 4.1 (line 557): `nonlinearSinFlow` through `nonlinear_elemFlow_practical_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_00965

private theorem two_pow_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
private theorem two_pow_ne_zero (k : ℕ) : (2 : ℝ) ^ k ≠ 0 := ne_of_gt (two_pow_pos k)

/-! ### 1. Fast Uniform Interval Determination and End-to-End Round-Trip Inversion -/

/-- Forward uniform $x$-domain interpolation interval $[\bar{x}_l, \bar{x}_h)$. -/
noncomputable def uniformXIntervalForward (h : ℕ) (xBar : ℝ) : ℝ × ℝ :=
  (quantize h xBar, quantize h xBar + 1 / (2 : ℝ) ^ h)

/-- Rounded candidate midpoint $\bar{x}'_m = \mathrm{round}(2^h \cdot f^{-1}(\bar{z})) / 2^h$. -/
noncomputable def uniformXMidpoint (h : ℕ) (fInv : ℝ → ℝ) (zBar : ℝ) : ℝ :=
  (roundInt ((2 : ℝ) ^ h * fInv zBar) : ℝ) / (2 : ℝ) ^ h

/-- Inverse $O(1)$ uniform $x$-domain interpolation interval lookup from $\bar{z}$ alone. -/
noncomputable def uniformXIntervalInverse (k h : ℕ) (f fInv : ℝ → ℝ) (zBar : ℝ) : ℝ × ℝ :=
  let xm := uniformXMidpoint h fInv zBar; let zm := quantize k (f xm)
  if zBar < zm then (xm - 1 / (2 : ℝ) ^ h, xm) else (xm, xm + 1 / (2 : ℝ) ^ h)

theorem uniformXIntervalForward_def (h : ℕ) (xBar : ℝ) :
    uniformXIntervalForward h xBar = (quantize h xBar, quantize h xBar + 1 / (2 : ℝ) ^ h) := by
  rfl

theorem uniformXMidpoint_def (h : ℕ) (fInv : ℝ → ℝ) (zBar : ℝ) :
    uniformXMidpoint h fInv zBar = (roundInt ((2 : ℝ) ^ h * fInv zBar) : ℝ) / (2 : ℝ) ^ h := by
  rfl

theorem uniformXIntervalInverse_def (k h : ℕ) (f fInv : ℝ → ℝ) (zBar : ℝ) :
    uniformXIntervalInverse k h f fInv zBar =
      let xm := uniformXMidpoint h fInv zBar; let zm := quantize k (f xm)
      if zBar < zm then (xm - 1 / (2 : ℝ) ^ h, xm) else (xm, xm + 1 / (2 : ℝ) ^ h) := by rfl

/-- Every real $\bar{x}$ belongs to `uniformXIntervalForward h xBar`. -/
theorem mem_uniformXIntervalForward (h : ℕ) (xBar : ℝ) :
    (uniformXIntervalForward h xBar).1 ≤ xBar ∧ xBar < (uniformXIntervalForward h xBar).2 :=
  ⟨quantize_le h xBar, lt_quantize_add_one_div_two_pow h xBar⟩

/-- Both endpoints of `uniformXIntervalForward h xBar` are $k$-quantized whenever $h \le k$. -/
theorem isQuantized_uniformXIntervalForward {h k : ℕ} (hhk : h ≤ k) (xBar : ℝ) :
    IsQuantized k (uniformXIntervalForward h xBar).1 ∧
      IsQuantized k (uniformXIntervalForward h xBar).2 := by
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ h * (2 : ℝ) ^ (k - h) := by
    rw [← pow_add, Nat.add_sub_of_le hhk]
  refine ⟨(isQuantized_iff k _).mpr ⟨quantizeInt h xBar * (2 : ℤ) ^ (k - h), ?_⟩,
    (isQuantized_iff k _).mpr ⟨(quantizeInt h xBar + 1) * (2 : ℤ) ^ (k - h), ?_⟩⟩
  · rw [uniformXIntervalForward_def, quantize_def, quantizeInt_def]; dsimp only; push_cast
    rw [hpow, mul_div_mul_right _ _ (two_pow_ne_zero (k - h))]
  · rw [uniformXIntervalForward_def, quantize_def, quantizeInt_def]; dsimp only; push_cast
    rw [hpow, ← add_div, mul_div_mul_right _ _ (two_pow_ne_zero (k - h))]

/-- Exact recovery of the forward uniform $x$-interval from $\bar{z}$ alone under
$2^{-k}\mu + \epsilon < 2^{-h-1}$. -/
theorem uniformXIntervalInverse_eq_forward (k h : ℕ) {f fInv : ℝ → ℝ}
    {xBar zBar μ ϵ : ℝ} (hμ : 0 ≤ μ) (hfInv_mono : Monotone fInv)
    (hInv_err : ∀ x, |fInv (f x) - x| ≤ ϵ)
    (hInv_lip : ∀ z1 z2, |fInv z1 - fInv z2| ≤ μ * |z1 - z2|)
    (hε : (1 / (2 : ℝ) ^ k) * μ + ϵ < 1 / (2 * (2 : ℝ) ^ h))
    (hz_ge : quantize k (f (uniformXIntervalForward h xBar).1) ≤ zBar)
    (hz_lt : zBar < quantize k (f (uniformXIntervalForward h xBar).2)) :
    uniformXIntervalInverse k h f fInv zBar = uniformXIntervalForward h xBar := by
  set xl := (uniformXIntervalForward h xBar).1; set xh := (uniformXIntervalForward h xBar).2
  set ε := (1 / (2 : ℝ) ^ k) * μ + ϵ; have h2h := two_pow_pos h
  have hxh_eq : xh = xl + 1 / (2 : ℝ) ^ h := rfl
  have hpt : ∀ x, |fInv (quantize k (f x)) - x| ≤ ε := fun x => by
    linarith [abs_sub_le (fInv (quantize k (f x))) (fInv (f x)) x,
      hInv_lip (quantize k (f x)) (f x), hInv_err x,
      mul_le_mul_of_nonneg_left (abs_quantize_sub_lt k (f x)).le hμ]
  set nl := quantizeInt h xBar; set nm := roundInt ((2 : ℝ) ^ h * fInv zBar)
  have hxl_div : xl = (nl : ℝ) / (2 : ℝ) ^ h := by
    dsimp only [xl, nl]; rw [uniformXIntervalForward_def, quantize_def, quantizeInt_def]
  have hxl_mul : (2 : ℝ) ^ h * xl = (nl : ℝ) := by
    rw [hxl_div, mul_div_cancel₀ _ (two_pow_ne_zero h)]
  have hxh_mul : (2 : ℝ) ^ h * xh = (nl : ℝ) + 1 := by
    rw [hxh_eq, mul_add, hxl_mul, mul_one_div_cancel (two_pow_ne_zero h)]
  have hrb := abs_le.mp (abs_roundInt_sub_le ((2 : ℝ) ^ h * fInv zBar))
  have hε_mul : (2 : ℝ) ^ h * ε < 1 / 2 :=
    (mul_lt_mul_of_pos_left hε h2h).trans_eq (by have := ne_of_gt h2h; field_simp)
  have hx'_low : xl - ε ≤ fInv zBar := by linarith [hfInv_mono hz_ge, (abs_le.mp (hpt xl)).1]
  have hx'_high : fInv zBar ≤ xh + ε := by linarith [hfInv_mono hz_lt.le, (abs_le.mp (hpt xh)).2]
  have hnm_gt : nl - 1 < nm := by
    exact_mod_cast (by push_cast; linarith [mul_le_mul_of_nonneg_left hx'_low h2h.le,
      hrb.1, hxl_mul] : ((nl - 1 : ℤ) : ℝ) < (nm : ℝ))
  have hnm_lt : nm < nl + 2 := by
    exact_mod_cast (by push_cast; linarith [mul_le_mul_of_nonneg_left hx'_high h2h.le,
      hrb.2, hxh_mul] : (nm : ℝ) < ((nl + 2 : ℤ) : ℝ))
  rw [uniformXIntervalInverse_def, uniformXMidpoint_def]; dsimp only
  rcases (by omega : nm = nl ∨ nm = nl + 1) with hnm_eq | hnm_eq
  · rw [show (nm : ℝ) / (2 : ℝ) ^ h = xl by rw [hnm_eq, hxl_div]]
    simp only [not_lt.mpr hz_ge, ↓reduceIte]; rfl
  · rw [show (nm : ℝ) / (2 : ℝ) ^ h = xh by rw [hnm_eq, hxh_eq, hxl_div]; push_cast; ring]
    simp only [hz_lt, ↓reduceIte]
    change (xl + 1 / (2 : ℝ) ^ h - 1 / (2 : ℝ) ^ h, xh) = (xl, xh); ext <;> [ring; rfl]

/-- Inverse uniform $z$-codomain interpolation interval $[\bar{z}_l, \bar{z}_h)$. -/
noncomputable def uniformZIntervalInverse (h : ℕ) (zBar : ℝ) : ℝ × ℝ :=
  (quantize h zBar, quantize h zBar + 1 / (2 : ℝ) ^ h)

/-- Forward $O(1)$ uniform $z$-codomain interpolation interval lookup from $\bar{x}$. -/
noncomputable def uniformZIntervalForward (k h : ℕ) (f fInv : ℝ → ℝ) (xBar : ℝ) : ℝ × ℝ :=
  uniformXIntervalInverse k h fInv f xBar

theorem uniformZIntervalInverse_def (h : ℕ) (zBar : ℝ) :
    uniformZIntervalInverse h zBar = (quantize h zBar, quantize h zBar + 1 / (2 : ℝ) ^ h) := by
  rfl

theorem uniformZIntervalForward_def (k h : ℕ) (f fInv : ℝ → ℝ) (xBar : ℝ) :
    uniformZIntervalForward k h f fInv xBar = uniformXIntervalInverse k h fInv f xBar := by rfl

/-- Dual exact recovery of the uniform $z$-codomain interval from $\bar{x}$. -/
theorem uniformZIntervalForward_eq_inverse (k h : ℕ) {f fInv : ℝ → ℝ} {zBar xBar μ ϵ : ℝ}
    (hμ : 0 ≤ μ) (hf_mono : Monotone f) (hFwd_err : ∀ z, |f (fInv z) - z| ≤ ϵ)
    (hFwd_lip : ∀ x1 x2, |f x1 - f x2| ≤ μ * |x1 - x2|)
    (hε : (1 / (2 : ℝ) ^ k) * μ + ϵ < 1 / (2 * (2 : ℝ) ^ h))
    (hx_ge : quantize k (fInv (uniformZIntervalInverse h zBar).1) ≤ xBar)
    (hx_lt : xBar < quantize k (fInv (uniformZIntervalInverse h zBar).2)) :
    uniformZIntervalForward k h f fInv xBar = uniformZIntervalInverse h zBar :=
  uniformXIntervalInverse_eq_forward k h hμ hf_mono hFwd_err hFwd_lip hε hx_ge hx_lt

/-- End-to-end forward element-wise flow with uniform $x$-domain intervals. -/
noncomputable def elemFlowAlg5Forward (k h S : ℕ) (f : ℝ → ℝ) (xBar : ℝ) (rd : ℤ) : ℝ × ℤ :=
  let p := uniformXIntervalForward h xBar
  elemFlowForwardOnInterval k S p.1 p.2 (quantize k (f p.1)) (quantize k (f p.2)) xBar rd

/-- End-to-end inverse element-wise flow recovering the interval from $\bar{z}$ alone. -/
noncomputable def elemFlowAlg5Inverse (k h S : ℕ) (f fInv : ℝ → ℝ) (zBar : ℝ) (re : ℤ) : ℝ × ℤ :=
  let p := uniformXIntervalInverse k h f fInv zBar
  elemFlowInverseOnInterval k S p.1 p.2 (quantize k (f p.1)) (quantize k (f p.2)) zBar re

/-- End-to-end UBCS-coupled forward element-wise flow with uniform $x$-intervals. -/
noncomputable def elemFlowAlg5UbcsForward (M K k h S : ℕ) (f : ℝ → ℝ) (xBar : ℝ)
    (st : UBCSState) : ℝ × UBCSState :=
  let p := uniformXIntervalForward h xBar
  elemFlowUbcsForwardOnInterval M K k S p.1 p.2 (quantize k (f p.1)) (quantize k (f p.2)) xBar st

/-- End-to-end UBCS-coupled inverse element-wise flow recovering the interval from $\bar{z}$. -/
noncomputable def elemFlowAlg5UbcsInverse (M K k h S : ℕ) (f fInv : ℝ → ℝ) (zBar : ℝ)
    (st : UBCSState) : ℝ × UBCSState :=
  let p := uniformXIntervalInverse k h f fInv zBar
  elemFlowUbcsInverseOnInterval M K k S p.1 p.2 (quantize k (f p.1)) (quantize k (f p.2)) zBar st

theorem elemFlowAlg5Forward_def (k h S : ℕ) (f : ℝ → ℝ) (xBar : ℝ) (rd : ℤ) :
    elemFlowAlg5Forward k h S f xBar rd = let p := uniformXIntervalForward h xBar
      elemFlowForwardOnInterval k S p.1 p.2 (quantize k (f p.1)) (quantize k (f p.2)) xBar rd := by
  rfl

theorem elemFlowAlg5Inverse_def (k h S : ℕ) (f fInv : ℝ → ℝ) (zBar : ℝ) (re : ℤ) :
    elemFlowAlg5Inverse k h S f fInv zBar re = let p := uniformXIntervalInverse k h f fInv zBar
      elemFlowInverseOnInterval k S p.1 p.2 (quantize k (f p.1)) (quantize k (f p.2)) zBar re := by
  rfl

theorem elemFlowAlg5UbcsForward_def (M K k h S : ℕ) (f : ℝ → ℝ) (xBar : ℝ) (st : UBCSState) :
    elemFlowAlg5UbcsForward M K k h S f xBar st = let p := uniformXIntervalForward h xBar
      elemFlowUbcsForwardOnInterval M K k S p.1 p.2 (quantize k (f p.1)) (quantize k (f p.2)) xBar
        st := by rfl

theorem elemFlowAlg5UbcsInverse_def (M K k h S : ℕ) (f fInv : ℝ → ℝ) (zBar : ℝ) (st : UBCSState) :
    elemFlowAlg5UbcsInverse M K k h S f fInv zBar st =
      let p := uniformXIntervalInverse k h f fInv zBar
      elemFlowUbcsInverseOnInterval M K k S p.1 p.2 (quantize k (f p.1)) (quantize k (f p.2)) zBar
        st := by rfl

/-- End-to-end round-trip invertibility of `elemFlowAlg5Inverse` after `elemFlowAlg5Forward`. -/
theorem elemFlowAlg5Inverse_elemFlowAlg5Forward {k h S : ℕ} (hhk : h ≤ k) (hS : 0 < S)
    {f fInv : ℝ → ℝ} {xBar μ ϵ : ℝ} (hx : IsQuantized k xBar) (hμ : 0 ≤ μ)
    (hfInv_mono : Monotone fInv) (hInv_err : ∀ x, |fInv (f x) - x| ≤ ϵ)
    (hInv_lip : ∀ z1 z2, |fInv z1 - fInv z2| ≤ μ * |z1 - z2|)
    (hε : (1 / (2 : ℝ) ^ k) * μ + ϵ < 1 / (2 * (2 : ℝ) ^ h)) {rd : ℤ} (hrd0 : 0 ≤ rd)
    (hrdR : rd < elemFlowR k (uniformXIntervalForward h xBar).1 (uniformXIntervalForward h xBar).2
      (quantize k (f (uniformXIntervalForward h xBar).1))
      (quantize k (f (uniformXIntervalForward h xBar).2)) S) :
    elemFlowAlg5Inverse k h S f fInv (elemFlowAlg5Forward k h S f xBar rd).1
      (elemFlowAlg5Forward k h S f xBar rd).2 = (xBar, rd) := by
  obtain ⟨hxl_q, hxh_q⟩ := isQuantized_uniformXIntervalForward hhk xBar
  obtain ⟨hxl_le, hx_lt⟩ := mem_uniformXIntervalForward h xBar
  have hint := uniformXIntervalInverse_eq_forward k h hμ hfInv_mono hInv_err hInv_lip hε
    (elemFlowForwardOnInterval_fst_ge_zl hS hxl_q hx hxl_le hrd0)
    (elemFlowForwardOnInterval_fst_lt_zh hS hxl_q hxh_q (isQuantized_quantize k _)
      (isQuantized_quantize k _) hx hxl_le hx_lt (lt_of_le_of_lt hrd0 hrdR) hrdR)
  dsimp only [elemFlowAlg5Inverse, elemFlowAlg5Forward]; rw [hint]
  exact elemFlowInverseOnInterval_elemFlowForwardOnInterval hxl_q hx hrd0 hrdR

/-- End-to-end UBCS-coupled round-trip invertibility from $\bar{z}$ and the encoded state alone. -/
theorem elemFlowAlg5UbcsInverse_elemFlowAlg5UbcsForward {M K k h S rd : ℕ}
    (hhk : h ≤ k) (hS : 0 < S) {f fInv : ℝ → ℝ} {xBar μ ϵ : ℝ} {st0 : UBCSState}
    (hc_lo : 2 ^ M ≤ st0.c) (hc_hi : st0.c < 2 ^ (M + K)) (hx : IsQuantized k xBar)
    (hμ : 0 ≤ μ) (hfInv_mono : Monotone fInv) (hInv_err : ∀ x, |fInv (f x) - x| ≤ ϵ)
    (hInv_lip : ∀ z1 z2, |fInv z1 - fInv z2| ≤ μ * |z1 - z2|)
    (hε : (1 / (2 : ℝ) ^ k) * μ + ϵ < 1 / (2 * (2 : ℝ) ^ h))
    (hrd : rd < (elemFlowR k (uniformXIntervalForward h xBar).1 (uniformXIntervalForward h xBar).2
      (quantize k (f (uniformXIntervalForward h xBar).1))
      (quantize k (f (uniformXIntervalForward h xBar).2)) S).toNat) :
    let R := (elemFlowR k (uniformXIntervalForward h xBar).1 (uniformXIntervalForward h xBar).2
      (quantize k (f (uniformXIntervalForward h xBar).1))
      (quantize k (f (uniformXIntervalForward h xBar).2)) S).toNat
    let st := ubcsEncodeStep M K R rd st0
    elemFlowAlg5UbcsInverse M K k h S f fInv (elemFlowAlg5UbcsForward M K k h S f xBar st).1
      (elemFlowAlg5UbcsForward M K k h S f xBar st).2 = (xBar, st) := by
  dsimp only; set xl := (uniformXIntervalForward h xBar).1
  set xh := (uniformXIntervalForward h xBar).2; set zl := quantize k (f xl)
  set zh := quantize k (f xh); set R := (elemFlowR k xl xh zl zh S).toNat
  obtain ⟨hxl_q, hxh_q⟩ := isQuantized_uniformXIntervalForward hhk xBar
  obtain ⟨hxl_le, hx_lt⟩ := mem_uniformXIntervalForward h xBar
  have hR := Int.lt_toNat.mp (lt_of_le_of_lt (Nat.zero_le rd) hrd)
  have hrdR : (rd : ℤ) < elemFlowR k xl xh zl zh S := by
    have hlt : (rd : ℤ) < (R : ℤ) := by exact_mod_cast hrd
    rwa [Int.toNat_of_nonneg hR.le] at hlt
  have hzfst : (elemFlowAlg5UbcsForward M K k h S f xBar (ubcsEncodeStep M K R rd st0)).1 =
      (elemFlowForwardOnInterval k S xl xh zl zh xBar (rd : ℤ)).1 := by
    rw [elemFlowAlg5UbcsForward_def, elemFlowUbcsForwardOnInterval_def, mstUbcsForward_def,
      elemFlowForwardOnInterval_def]
    dsimp only [R, xl, xh, zl, zh]
    rw [ubcsDecodeStep_ubcsEncodeStep hc_lo hc_hi hrd]
  have hint := uniformXIntervalInverse_eq_forward k h hμ hfInv_mono hInv_err hInv_lip hε
    (hzfst.symm ▸ elemFlowForwardOnInterval_fst_ge_zl hS hxl_q hx hxl_le (Nat.cast_nonneg rd))
    (hzfst.symm ▸ elemFlowForwardOnInterval_fst_lt_zh hS hxl_q hxh_q (isQuantized_quantize k _)
      (isQuantized_quantize k _) hx hxl_le hx_lt hR hrdR)
  dsimp only [elemFlowAlg5UbcsInverse]; rw [hint]; dsimp only [elemFlowAlg5UbcsForward]
  exact elemFlowUbcsInverseOnInterval_elemFlowUbcsForwardOnInterval hc_lo hc_hi hxl_q hx hrd hS

/-! ### 2. Non-Linear $C^2$ Flow Benchmark at $(k, h, S, M, K) = (28, 12, 2^{16}, 4, 32)$ -/

/-- Smooth strictly increasing non-linear flow $f(x) = 2x + \frac{1}{2}\sin x$ ($f'' \ne 0$). -/
noncomputable def nonlinearSinFlow (x : ℝ) : ℝ := 2 * x + Real.sin x / 2

theorem nonlinearSinFlow_def (x : ℝ) : nonlinearSinFlow x = 2 * x + Real.sin x / 2 := by rfl

/-- Smoothness $f \in C^2(\mathbb{R})$ of `nonlinearSinFlow`. -/
theorem contDiff_nonlinearSinFlow : ContDiff ℝ 2 nonlinearSinFlow :=
  (contDiff_const.mul contDiff_id).add (Real.contDiff_sin.div_const 2)

@[simp, grind =] theorem deriv_nonlinearSinFlow (x : ℝ) :
    deriv nonlinearSinFlow x = 2 + Real.cos x / 2 :=
  ((((hasDerivAt_id x).const_mul (2 : ℝ)).fun_add
    ((Real.hasDerivAt_sin x).div_const 2)).congr_deriv (by ring)).deriv

/-- Second derivative $f''(x) = -\frac{1}{2}\sin x$ of `nonlinearSinFlow`. -/
@[simp, grind =] theorem iteratedDeriv_two_nonlinearSinFlow (x : ℝ) :
    iteratedDeriv 2 nonlinearSinFlow x = -Real.sin x / 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv nonlinearSinFlow = fun y : ℝ => 2 + Real.cos y / 2 by ext y; simp]
  exact (((hasDerivAt_const x (2 : ℝ)).fun_add ((Real.hasDerivAt_cos x).div_const 2)).congr_deriv
    (by ring)).deriv

/-- Non-zero second derivative $f''(\pi/2) = -1/2 \ne 0$ witnessing strict non-linearity. -/
theorem iteratedDeriv_two_nonlinearSinFlow_pi_div_two :
    iteratedDeriv 2 nonlinearSinFlow (Real.pi / 2) = -1 / 2 := by
  rw [iteratedDeriv_two_nonlinearSinFlow, Real.sin_pi_div_two]

/-- Global second-derivative bound $|f''(\xi)| \le 1/2$ for `nonlinearSinFlow`. -/
theorem abs_iteratedDeriv_two_nonlinearSinFlow_le (ξ : ℝ) :
    |iteratedDeriv 2 nonlinearSinFlow ξ| ≤ 1 / 2 := by
  rw [iteratedDeriv_two_nonlinearSinFlow, neg_div, abs_neg, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one ξ) zero_le_two

private theorem nonlinearSinFlow_sub_ge {x y : ℝ} (hxy : x ≤ y) :
    (3 / 2 : ℝ) * (y - x) ≤ nonlinearSinFlow y - nonlinearSinFlow x := by
  have hsin := Real.abs_sin_sub_sin_le y x; rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hsin
  rw [nonlinearSinFlow_def, nonlinearSinFlow_def]; linarith [(abs_le.mp hsin).1]

/-- Strict monotonicity of `nonlinearSinFlow` on $\mathbb{R}$. -/
theorem nonlinearSinFlow_strictMono : StrictMono nonlinearSinFlow := fun _ _ hxy =>
  sub_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num) (sub_pos.mpr hxy))
    (nonlinearSinFlow_sub_ge hxy.le))

/-- Surjectivity of `nonlinearSinFlow` on $\mathbb{R}$. -/
theorem nonlinearSinFlow_surjective : Function.Surjective nonlinearSinFlow := fun z => by
  have ha : nonlinearSinFlow ((z - 1) / 2) ≤ z := by
    rw [nonlinearSinFlow_def]; linarith [Real.sin_le_one ((z - 1) / 2)]
  have hb : z ≤ nonlinearSinFlow ((z + 1) / 2) := by
    rw [nonlinearSinFlow_def]; linarith [Real.neg_one_le_sin ((z + 1) / 2)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : (z - 1) / 2 ≤ (z + 1) / 2)
    contDiff_nonlinearSinFlow.continuous.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx⟩

/-- Exact global inverse $f^{-1} : \mathbb{R} \to \mathbb{R}$ of `nonlinearSinFlow`. -/
noncomputable def nonlinearSinFlowInv (z : ℝ) : ℝ :=
  (StrictMono.orderIsoOfSurjective nonlinearSinFlow nonlinearSinFlow_strictMono
    nonlinearSinFlow_surjective).symm z

theorem nonlinearSinFlowInv_def (z : ℝ) :
    nonlinearSinFlowInv z = (StrictMono.orderIsoOfSurjective nonlinearSinFlow
      nonlinearSinFlow_strictMono nonlinearSinFlow_surjective).symm z := by rfl

@[simp, grind =] theorem nonlinearSinFlowInv_apply_self (x : ℝ) :
    nonlinearSinFlowInv (nonlinearSinFlow x) = x :=
  StrictMono.orderIsoOfSurjective_symm_apply_self nonlinearSinFlow nonlinearSinFlow_strictMono
    nonlinearSinFlow_surjective x

@[simp, grind =] theorem nonlinearSinFlow_apply_inv (z : ℝ) :
    nonlinearSinFlow (nonlinearSinFlowInv z) = z :=
  StrictMono.orderIsoOfSurjective_self_symm_apply nonlinearSinFlow nonlinearSinFlow_strictMono
    nonlinearSinFlow_surjective z

/-- Monotonicity of `nonlinearSinFlowInv`. -/
theorem nonlinearSinFlowInv_mono : Monotone nonlinearSinFlowInv := fun _ _ hab =>
  (StrictMono.orderIsoOfSurjective nonlinearSinFlow nonlinearSinFlow_strictMono
    nonlinearSinFlow_surjective).symm.monotone hab

/-- Global $(2/3)$-Lipschitz continuity of `nonlinearSinFlowInv`. -/
theorem abs_nonlinearSinFlowInv_sub_le (z1 z2 : ℝ) :
    |nonlinearSinFlowInv z1 - nonlinearSinFlowInv z2| ≤ (2 / 3 : ℝ) * |z1 - z2| := by
  have hexp : ∀ a b : ℝ, (3 / 2 : ℝ) * |a - b| ≤ |nonlinearSinFlow a - nonlinearSinFlow b| := by
    intro a b; rcases le_total a b with hab | hba
    · have h := nonlinearSinFlow_sub_ge hab
      rwa [abs_sub_comm a b, abs_sub_comm (nonlinearSinFlow a),
        abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (by linarith)]
    · have h := nonlinearSinFlow_sub_ge hba
      rwa [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (by linarith)]
  have h := hexp (nonlinearSinFlowInv z1) (nonlinearSinFlowInv z2)
  rw [nonlinearSinFlow_apply_inv, nonlinearSinFlow_apply_inv] at h; linarith

/-- Joint intended-domain non-vacuity benchmark on $f(x) = 2x + \frac{1}{2}\sin x$ ($f''(\pi/2) =
-1/2 \ne 0$) at $(k, h, S, M, K) = (28, 12, 2^{16}, 4, 32)$ and $(\bar{x}, r_d) = (1/2, 42)$. -/
theorem nonlinear_elemFlow_practical_benchmark :
    let xBar : ℝ := 1 / 2; let rd : ℕ := 42
    let xl := (uniformXIntervalForward defaultH xBar).1
    let xh := (uniformXIntervalForward defaultH xBar).2
    let zl := quantize defaultK (nonlinearSinFlow xl)
    let zh := quantize defaultK (nonlinearSinFlow xh)
    let R := (elemFlowR defaultK xl xh zl zh defaultS).toNat
    let st := ubcsEncodeStep 4 32 R rd (ubcsInitState 4)
    iteratedDeriv 2 nonlinearSinFlow (Real.pi / 2) = -1 / 2 ∧
      0 < elemFlowR defaultK xl xh zl zh defaultS ∧
      elemFlowAlg5UbcsInverse 4 32 defaultK defaultH defaultS nonlinearSinFlow nonlinearSinFlowInv
        (elemFlowAlg5UbcsForward 4 32 defaultK defaultH defaultS nonlinearSinFlow xBar st).1
        (elemFlowAlg5UbcsForward 4 32 defaultK defaultH defaultS nonlinearSinFlow xBar st).2 =
        (xBar, st) ∧
      |(elemFlowForwardOnInterval defaultK defaultS xl xh zl zh xBar (rd : ℤ)).1 -
          nonlinearSinFlow xBar| <
        max 1 (deriv nonlinearSinFlow xBar + (1 / 2 : ℝ) / 2 * (xh - xl) +
            (2 / (2 : ℝ) ^ defaultK) / (xh - xl)) / (2 : ℝ) ^ defaultK +
          (xh - xl) / (defaultS : ℝ) + 2 / (2 : ℝ) ^ defaultK +
          (1 / 2 : ℝ) / 8 * (xh - xl) ^ 2 ∧
      |mstCodelength R defaultS - (-Real.logb 2 |deriv nonlinearSinFlow xBar|)| ≤
        Real.logb 2 (deriv nonlinearSinFlow xBar / (deriv nonlinearSinFlow xBar -
          (1 / (defaultS : ℝ) + (3 / (2 : ℝ) ^ defaultK) / (xh - xl) +
            (1 / 2 : ℝ) / 2 * (xh - xl)))) := by
  dsimp only; set xBar : ℝ := 1 / 2; set xl := (uniformXIntervalForward defaultH xBar).1
  set xh := (uniformXIntervalForward defaultH xBar).2
  set zl := quantize defaultK (nonlinearSinFlow xl)
  set zh := quantize defaultK (nonlinearSinFlow xh)
  have hx_q : IsQuantized defaultK xBar := by
    rw [isQuantized_iff, defaultK_def]; exact ⟨2 ^ 27, by norm_num⟩
  obtain ⟨hxl_q, _⟩ := isQuantized_uniformXIntervalForward defaultH_le_defaultK xBar
  obtain ⟨hxl_le, hx_lt⟩ := mem_uniformXIntervalForward defaultH xBar
  have hdx_eq : xh - xl = 1 / (2 : ℝ) ^ 12 := by
    dsimp only [xl, xh]; rw [uniformXIntervalForward_def, defaultH_def]; ring
  have hxl_lt : xl < xh := by linarith
  have hf'' : ∀ ξ ∈ Set.Icc xl xh, |iteratedDeriv 2 nonlinearSinFlow ξ| ≤ (1 / 2 : ℝ) :=
    fun ξ _ => abs_iteratedDeriv_two_nonlinearSinFlow_le ξ
  have hderiv_gt : 1 / (defaultS : ℝ) + (3 / (2 : ℝ) ^ defaultK) / (xh - xl) +
      (1 / 2 : ℝ) / 2 * (xh - xl) < deriv nonlinearSinFlow xBar := by
    rw [hdx_eq, defaultS_def, defaultK_def, deriv_nonlinearSinFlow]
    linarith [Real.neg_one_le_cos xBar]
  have hcod := elemFlow_codelength_approx_bound defaultK defaultS_pos contDiff_nonlinearSinFlow
    hxl_le hx_lt.le hxl_lt hf'' hderiv_gt
  have hzh_sub_zl : (98303 : ℝ) / (2 : ℝ) ^ 28 ≤ zh - zl := by
    have hf_jump := nonlinearSinFlow_sub_ge hxl_lt.le; rw [hdx_eq] at hf_jump
    have hq_zh := lt_quantize_add_one_div_two_pow defaultK (nonlinearSinFlow xh)
    have hq_zl := quantize_le defaultK (nonlinearSinFlow xl)
    dsimp only [zl, zh]; rw [defaultK_def] at hq_zh hq_zl ⊢; linarith
  have hR_ge : (98302 : ℤ) ≤ elemFlowR defaultK xl xh zl zh defaultS := by
    rw [elemFlowR_def, hdx_eq, defaultK_def, defaultS_def]
    exact Int.le_floor.mpr (by push_cast; linarith)
  have hrd_lt_int : ((42 : ℕ) : ℤ) < elemFlowR defaultK xl xh zl zh defaultS := by omega
  have hrd_lt_nat : 42 < (elemFlowR defaultK xl xh zl zh defaultS).toNat :=
    (Int.lt_toNat.mpr (by decide : (42 : ℤ) < 98302)).trans_le (Int.toNat_le_toNat hR_ge)
  obtain ⟨hc_lo, hc_hi⟩ := ubcsInitState_c_mem_Ico 4 (by decide : 1 ≤ 32)
  have hInv_err : ∀ x, |nonlinearSinFlowInv (nonlinearSinFlow x) - x| ≤ (0 : ℝ) := fun x => by
    rw [nonlinearSinFlowInv_apply_self, sub_self, abs_zero]
  have hε : (1 / (2 : ℝ) ^ defaultK) * (2 / 3 : ℝ) + 0 < 1 / (2 * (2 : ℝ) ^ defaultH) := by
    rw [defaultK_def, defaultH_def]; norm_num
  exact ⟨iteratedDeriv_two_nonlinearSinFlow_pi_div_two, hcod.1,
    elemFlowAlg5UbcsInverse_elemFlowAlg5UbcsForward defaultH_le_defaultK defaultS_pos hc_lo hc_hi
      hx_q (by norm_num) nonlinearSinFlowInv_mono hInv_err abs_nonlinearSinFlowInv_sub_le hε
      hrd_lt_nat,
    elemFlow_total_forward_error_bound defaultS_pos contDiff_nonlinearSinFlow hxl_q hx_q
      hxl_le hx_lt.le hxl_lt hf'' (Nat.cast_nonneg 42) hrd_lt_int, hcod.2⟩

end Papers.arxiv_2111_00965
