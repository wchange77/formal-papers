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

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Papers.arxiv_2111_00965.Defs

/-!
# Modular Scale Transform for Numerically Invertible Scale Flows

This module formalizes the Modular Scale Transform (MST), its exact integer-level and
$k$-quantized real-level bijectivity, its forward discretization error bounds, and its codelength
log-Jacobian approximation bounds from *iFlow: Numerically Invertible Flows for Efficient Lossless
Compression via a Uniform Coder* (`arXiv:2111.00965v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00965.mstIntIntermediate`, `mstIntForward`, `mstIntInverse`,
  `mstIntermediateEquiv`, `mstEquiv`: integer-level Modular Scale Transform and composite
  equivalence $\mathbb{Z} \times \mathrm{Fin}\, R \simeq \mathbb{Z} \times \mathrm{Fin}\, S$.
* `Papers.arxiv_2111_00965.mstForward`, `mstInverse`, `mstForward_fst_eq_floor_div`,
  `mstQuantizedEquiv`: $k$-quantized real-level Modular Scale Transform, floor representation,
  round-trip invertibility, and equivalence $\mathrm{QuantizedReal}\, k \times \mathrm{Fin}\, R
  \simeq \mathrm{QuantizedReal}\, k \times \mathrm{Fin}\, S$.
* `Papers.arxiv_2111_00965.scaleFlow`, `mstScaleR`, `mstScaleR_pos`, `mst_prop1_error_bound`,
  `mst_prop1_error_bound_lt_of_le`, `mst_prop1_scale_error_bound`: continuous scale flow
  $f(x) = a \cdot x$, rounded numerator $R = \mathrm{round}(S \cdot a)$, and quantitative forward
  error bounds including the $R$-free strict bound under $a > 1 / (2 S)$.
* `Papers.arxiv_2111_00965.mstCodelength`, `hasDerivAt_scaleFlow`, `deriv_scaleFlow`,
  `mst_prop2_codelength_approx`, `mst_prop2_scale_codelength_approx`: net MST codelength
  $L_f(\bar{x}, \bar{z}) = \log_2 S - \log_2 R$ and quantitative log-Jacobian approximation
  bounds including the $R$-free specialization to $R = \mathrm{round}(S \cdot a)$.
* `Papers.arxiv_2111_00965.mst_practical_hyperparameters_nonvacuous`: intended-domain joint
  non-vacuity benchmark at $(k, S) = (28, 2^{16})$ and non-unit-volume scale $a = 3/2$.

## Source correspondence

* Section 2.2.1 (`\label{sec:scale_eleflow}`, Algorithm 1 `\label{alg:mst}`, Propositions 1–2
  `\label{the:mst1}`, lines 213–262) and Appendix A.1–A.2 (lines 779–791):
  `mstIntIntermediate`, `mstIntForward`, `mstIntInverse`, `mstIntForward_intermediate_eq`,
  `mstIntInverse_mstIntForward`, `mstIntForward_mstIntInverse`, `mstIntermediateEquiv`,
  `mstEquiv`, `mstForward`, `mstInverse`, `mstInverse_mstForward`, `mstForward_mstInverse`,
  `mstForward_fst_eq_floor_div`, `mstQuantizedEquiv`, `scaleFlow`, `mstScaleR`,
  `abs_scale_sub_div_le`, `mst_prop1_error_bound`, `mst_prop1_error_bound_lt_of_le`,
  `mst_prop1_scale_error_bound`, `mstCodelength`, `mst_prop2_codelength_approx`,
  `mst_prop2_scale_codelength_approx`.
* Section 4.1 (line 557): practical hyperparameter instantiation `defaultK = 28`,
  `defaultS = 2 ^ 16` in `mst_practical_hyperparameters_nonvacuous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_00965

private theorem two_pow_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
private theorem two_pow_ne_zero (k : ℕ) : (2 : ℝ) ^ k ≠ 0 := ne_of_gt (two_pow_pos k)

/-! ### 1. Integer-Level Modular Scale Transform and Exact Bijectivity -/

/-- Intermediate integer state $\hat{y} = R \cdot \hat{x} + r_d$ in the Modular Scale Transform. -/
def mstIntIntermediate (R : ℕ) (xHat rd : ℤ) : ℤ := (R : ℤ) * xHat + rd

/-- Integer-level forward Modular Scale Transform returning $(\hat{z}, r_e)$. -/
def mstIntForward (R S : ℕ) (xHat rd : ℤ) : ℤ × ℤ :=
  (((R : ℤ) * xHat + rd) / (S : ℤ), ((R : ℤ) * xHat + rd) % (S : ℤ))

/-- Integer-level inverse Modular Scale Transform returning $(\hat{x}^d, r_d^d)$. -/
def mstIntInverse (R S : ℕ) (zHat re : ℤ) : ℤ × ℤ :=
  (((S : ℤ) * zHat + re) / (R : ℤ), ((S : ℤ) * zHat + re) % (R : ℤ))

theorem mstIntIntermediate_def (R : ℕ) (xHat rd : ℤ) :
    mstIntIntermediate R xHat rd = (R : ℤ) * xHat + rd := by rfl
theorem mstIntForward_def (R S : ℕ) (xHat rd : ℤ) :
    mstIntForward R S xHat rd =
      (((R : ℤ) * xHat + rd) / (S : ℤ), ((R : ℤ) * xHat + rd) % (S : ℤ)) := by rfl
theorem mstIntInverse_def (R S : ℕ) (zHat re : ℤ) :
    mstIntInverse R S zHat re =
      (((S : ℤ) * zHat + re) / (R : ℤ), ((S : ℤ) * zHat + re) % (R : ℤ)) := by rfl

/-- The encoded remainder $r_e$ produced by `mstIntForward` is non-negative when $S > 0$. -/
theorem mstIntForward_snd_nonneg (R : ℕ) {S : ℕ} (hS : 0 < S) (xHat rd : ℤ) :
    0 ≤ (mstIntForward R S xHat rd).2 := Int.emod_nonneg _ (by positivity)

/-- The encoded remainder $r_e$ produced by `mstIntForward` is strictly less than $S$. -/
theorem mstIntForward_snd_lt (R : ℕ) {S : ℕ} (hS : 0 < S) (xHat rd : ℤ) :
    (mstIntForward R S xHat rd).2 < (S : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hS)

/-- The decoded remainder $r_d^d$ produced by `mstIntInverse` is non-negative when $R > 0$. -/
theorem mstIntInverse_snd_nonneg {R : ℕ} (hR : 0 < R) (S : ℕ) (zHat re : ℤ) :
    0 ≤ (mstIntInverse R S zHat re).2 := mstIntForward_snd_nonneg S hR zHat re

/-- The decoded remainder $r_d^d$ produced by `mstIntInverse` is strictly less than $R$. -/
theorem mstIntInverse_snd_lt {R : ℕ} (hR : 0 < R) (S : ℕ) (zHat re : ℤ) :
    (mstIntInverse R S zHat re).2 < (R : ℤ) := mstIntForward_snd_lt S hR zHat re

/-- Euclidean division identity $S \cdot \hat{z} + r_e = R \cdot \hat{x} + r_d$. -/
@[simp, grind =]
theorem mstIntForward_intermediate_eq (R S : ℕ) (xHat rd : ℤ) :
    (S : ℤ) * (mstIntForward R S xHat rd).1 + (mstIntForward R S xHat rd).2 =
      mstIntIntermediate R xHat rd := by
  simp only [mstIntForward, mstIntIntermediate]; rw [mul_comm]
  exact Int.ediv_mul_add_emod ((R : ℤ) * xHat + rd) (S : ℤ)

private theorem int_mul_add_ediv_self {R : ℕ} (hR : 0 < R) (xHat rd : ℤ)
    (hrd0 : 0 ≤ rd) (hrdR : rd < (R : ℤ)) : ((R : ℤ) * xHat + rd) / (R : ℤ) = xHat := by
  have hRp : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR
  rw [add_comm, Int.add_mul_ediv_left rd xHat (ne_of_gt hRp),
    Int.ediv_eq_zero_of_lt hrd0 hrdR, zero_add]

private theorem int_mul_add_emod_self (R : ℕ) (xHat rd : ℤ)
    (hrd0 : 0 ≤ rd) (hrdR : rd < (R : ℤ)) : ((R : ℤ) * xHat + rd) % (R : ℤ) = rd := by
  rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hrd0 hrdR]

/-- Integer-level round-trip identity: `mstIntInverse` left-inverts `mstIntForward`. -/
@[simp, grind =]
theorem mstIntInverse_mstIntForward {R : ℕ} (hR : 0 < R) (S : ℕ) (xHat rd : ℤ)
    (hrd0 : 0 ≤ rd) (hrdR : rd < (R : ℤ)) :
    mstIntInverse R S (mstIntForward R S xHat rd).1 (mstIntForward R S xHat rd).2 =
      (xHat, rd) := by
  have hy := mstIntForward_intermediate_eq R S xHat rd; dsimp [mstIntIntermediate] at hy
  rw [mstIntInverse_def, hy, int_mul_add_ediv_self hR xHat rd hrd0 hrdR,
    int_mul_add_emod_self R xHat rd hrd0 hrdR]

/-- Integer-level round-trip identity: `mstIntForward` right-inverts `mstIntInverse`. -/
@[simp, grind =]
theorem mstIntForward_mstIntInverse (R : ℕ) {S : ℕ} (hS : 0 < S) (zHat re : ℤ)
    (hre0 : 0 ≤ re) (hreS : re < (S : ℤ)) :
    mstIntForward R S (mstIntInverse R S zHat re).1 (mstIntInverse R S zHat re).2 =
      (zHat, re) := mstIntInverse_mstIntForward hS R zHat re hre0 hreS

/-- Equivalence $(\hat{x}, r_d) \leftrightarrow \hat{y} = R \cdot \hat{x} + r_d$ between
$\mathbb{Z} \times \mathrm{Fin}\, R$ and $\mathbb{Z}$ for positive $R$. -/
def mstIntermediateEquiv (R : ℕ) [NeZero R] : ℤ × Fin R ≃ ℤ where
  toFun p := mstIntIntermediate R p.1 (p.2.1 : ℤ)
  invFun y :=
    (y / (R : ℤ),
      ⟨(y % (R : ℤ)).toNat, by
        have hRp : (0 : ℤ) < (R : ℤ) := by exact_mod_cast Nat.pos_of_neZero R
        exact (Int.toNat_lt (Int.emod_nonneg y (ne_of_gt hRp))).mpr (Int.emod_lt_of_pos y hRp)⟩)
  left_inv := by
    rintro ⟨xHat, ⟨rd, hrd⟩⟩
    have hR := Nat.pos_of_neZero R
    have hrd0 : (0 : ℤ) ≤ (rd : ℤ) := Nat.cast_nonneg rd
    have hrdR : (rd : ℤ) < (R : ℤ) := by exact_mod_cast hrd
    ext
    · exact int_mul_add_ediv_self hR xHat (rd : ℤ) hrd0 hrdR
    · simp only [mstIntIntermediate_def, int_mul_add_emod_self R xHat (rd : ℤ) hrd0 hrdR,
        Int.toNat_natCast]
  right_inv y := by
    have hRp : (0 : ℤ) < (R : ℤ) := by exact_mod_cast Nat.pos_of_neZero R
    dsimp [mstIntIntermediate]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg y (ne_of_gt hRp)), mul_comm]
    exact Int.ediv_mul_add_emod y (R : ℤ)

@[simp, grind =] theorem mstIntermediateEquiv_apply (R : ℕ) [NeZero R] (p : ℤ × Fin R) :
    mstIntermediateEquiv R p = mstIntIntermediate R p.1 (p.2.1 : ℤ) := by rfl
@[simp, grind =] theorem mstIntermediateEquiv_symm_fst (R : ℕ) [NeZero R] (y : ℤ) :
    ((mstIntermediateEquiv R).symm y).1 = y / (R : ℤ) := by rfl
@[simp, grind =] theorem mstIntermediateEquiv_symm_snd_coe (R : ℕ) [NeZero R] (y : ℤ) :
    ((((mstIntermediateEquiv R).symm y).2 : ℕ) : ℤ) = y % (R : ℤ) := by
  have hRp : (0 : ℤ) < (R : ℤ) := by exact_mod_cast Nat.pos_of_neZero R
  exact Int.toNat_of_nonneg (Int.emod_nonneg y (ne_of_gt hRp))

/-- Composite equivalence $(\hat{x}, r_d) \leftrightarrow \hat{y} \leftrightarrow (\hat{z}, r_e)$
realizing the integer-level Modular Scale Transform. -/
def mstEquiv (R S : ℕ) [NeZero R] [NeZero S] : ℤ × Fin R ≃ ℤ × Fin S :=
  (mstIntermediateEquiv R).trans (mstIntermediateEquiv S).symm

theorem mstEquiv_def (R S : ℕ) [NeZero R] [NeZero S] :
    mstEquiv R S = (mstIntermediateEquiv R).trans (mstIntermediateEquiv S).symm := by rfl

@[simp, grind =] theorem mstEquiv_fst (R S : ℕ) [NeZero R] [NeZero S] (p : ℤ × Fin R) :
    (mstEquiv R S p).1 = (mstIntForward R S p.1 (p.2.1 : ℤ)).1 := by rfl

@[simp, grind =] theorem mstEquiv_snd_coe (R S : ℕ) [NeZero R] [NeZero S] (p : ℤ × Fin R) :
    (((mstEquiv R S p).2 : ℕ) : ℤ) = (mstIntForward R S p.1 (p.2.1 : ℤ)).2 := by
  have hS := Nat.pos_of_neZero S
  dsimp [mstEquiv, mstIntermediateEquiv, mstIntIntermediate, mstIntForward]
  exact Int.toNat_of_nonneg (mstIntForward_snd_nonneg R hS p.1 (p.2.1 : ℤ))

@[simp, grind =] theorem mstEquiv_symm_fst (R S : ℕ) [NeZero R] [NeZero S] (q : ℤ × Fin S) :
    ((mstEquiv R S).symm q).1 = (mstIntInverse R S q.1 (q.2.1 : ℤ)).1 := by rfl

@[simp, grind =] theorem mstEquiv_symm_snd_coe (R S : ℕ) [NeZero R] [NeZero S] (q : ℤ × Fin S) :
    ((((mstEquiv R S).symm q).2 : ℕ) : ℤ) = (mstIntInverse R S q.1 (q.2.1 : ℤ)).2 :=
  mstEquiv_snd_coe S R q

/-! ### 2. $k$-Quantized Real-Level Modular Scale Transform and Equivalence -/

/-- Forward Modular Scale Transform on $k$-quantized real numbers returning $(\bar{z}, r_e)$. -/
noncomputable def mstForward (k R S : ℕ) (xBar : ℝ) (rd : ℤ) : ℝ × ℤ :=
  let zr := mstIntForward R S (quantizeInt k xBar) rd; (dequantizeInt k zr.1, zr.2)

/-- Inverse Modular Scale Transform on $k$-quantized real numbers returning $(\bar{x}, r_d)$. -/
noncomputable def mstInverse (k R S : ℕ) (zBar : ℝ) (re : ℤ) : ℝ × ℤ :=
  let xr := mstIntInverse R S (quantizeInt k zBar) re; (dequantizeInt k xr.1, xr.2)

theorem mstForward_def (k R S : ℕ) (xBar : ℝ) (rd : ℤ) :
    mstForward k R S xBar rd =
      let zr := mstIntForward R S (quantizeInt k xBar) rd; (dequantizeInt k zr.1, zr.2) := by rfl
theorem mstInverse_def (k R S : ℕ) (zBar : ℝ) (re : ℤ) :
    mstInverse k R S zBar re =
      let xr := mstIntInverse R S (quantizeInt k zBar) re; (dequantizeInt k xr.1, xr.2) := by rfl

/-- The real output $\bar{z}$ of `mstForward` lies on the $k$-precision dyadic grid. -/
theorem isQuantized_mstForward_fst (k R S : ℕ) (xBar : ℝ) (rd : ℤ) :
    IsQuantized k (mstForward k R S xBar rd).1 := isQuantized_dequantizeInt k _

/-- The real output $\bar{x}$ of `mstInverse` lies on the $k$-precision dyadic grid. -/
theorem isQuantized_mstInverse_fst (k R S : ℕ) (zBar : ℝ) (re : ℤ) :
    IsQuantized k (mstInverse k R S zBar re).1 := isQuantized_dequantizeInt k _

/-- The remainder $r_e$ emitted by `mstForward` satisfies $0 \le r_e$ when $S > 0$. -/
theorem mstForward_snd_nonneg (k R : ℕ) {S : ℕ} (hS : 0 < S) (xBar : ℝ) (rd : ℤ) :
    0 ≤ (mstForward k R S xBar rd).2 := mstIntForward_snd_nonneg R hS (quantizeInt k xBar) rd

/-- The remainder $r_e$ emitted by `mstForward` satisfies $r_e < S$ when $S > 0$. -/
theorem mstForward_snd_lt (k R : ℕ) {S : ℕ} (hS : 0 < S) (xBar : ℝ) (rd : ℤ) :
    (mstForward k R S xBar rd).2 < (S : ℤ) := mstIntForward_snd_lt R hS (quantizeInt k xBar) rd

/-- The remainder $r_d$ emitted by `mstInverse` satisfies $0 \le r_d$ when $R > 0$. -/
theorem mstInverse_snd_nonneg (k : ℕ) {R : ℕ} (hR : 0 < R) (S : ℕ) (zBar : ℝ) (re : ℤ) :
    0 ≤ (mstInverse k R S zBar re).2 := mstIntInverse_snd_nonneg hR S (quantizeInt k zBar) re

/-- The remainder $r_d$ emitted by `mstInverse` satisfies $r_d < R$ when $R > 0$. -/
theorem mstInverse_snd_lt (k : ℕ) {R : ℕ} (hR : 0 < R) (S : ℕ) (zBar : ℝ) (re : ℤ) :
    (mstInverse k R S zBar re).2 < (R : ℤ) := mstIntInverse_snd_lt hR S (quantizeInt k zBar) re

/-- Exact round-trip invertibility: `mstInverse` left-inverts `mstForward`. -/
@[simp, grind =] theorem mstInverse_mstForward {k R : ℕ} (hR : 0 < R) (S : ℕ) {xBar : ℝ}
    (hx : IsQuantized k xBar) {rd : ℤ} (hrd0 : 0 ≤ rd) (hrdR : rd < (R : ℤ)) :
    mstInverse k R S (mstForward k R S xBar rd).1 (mstForward k R S xBar rd).2 = (xBar, rd) := by
  simp only [mstForward, mstInverse, quantizeInt_dequantizeInt,
    mstIntInverse_mstIntForward hR S (quantizeInt k xBar) rd hrd0 hrdR,
    dequantizeInt_quantizeInt_of_isQuantized hx]

/-- Exact round-trip invertibility: `mstForward` right-inverts `mstInverse`. -/
@[simp, grind =] theorem mstForward_mstInverse (k R : ℕ) {S : ℕ} (hS : 0 < S) {zBar : ℝ}
    (hz : IsQuantized k zBar) {re : ℤ} (hre0 : 0 ≤ re) (hreS : re < (S : ℤ)) :
    mstForward k R S (mstInverse k R S zBar re).1 (mstInverse k R S zBar re).2 = (zBar, re) := by
  simp only [mstForward, mstInverse, quantizeInt_dequantizeInt,
    mstIntForward_mstIntInverse R hS (quantizeInt k zBar) re hre0 hreS,
    dequantizeInt_quantizeInt_of_isQuantized hz]

/-- Euclidean integer division by $b > 0$ agrees with the real floor $\lfloor a / b \rfloor$. -/
theorem int_ediv_eq_floor_div (a : ℤ) {b : ℤ} (hb : 0 < b) : a / b = ⌊(a : ℝ) / (b : ℝ)⌋ := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiv : a = (a / b) * b + a % b := (Int.ediv_mul_add_emod a b).symm
  symm; rw [Int.floor_eq_iff]
  refine ⟨by rw [le_div_iff₀ hbR]; exact_mod_cast (by linarith [Int.emod_nonneg a (ne_of_gt hb)]),
    ?_⟩
  rw [div_lt_iff₀ hbR]; have hrem := Int.emod_lt_of_pos a hb
  exact_mod_cast (by linarith : a < (a / b + 1) * b)

/-- Floor formula $\bar{z} = \lfloor (R \cdot 2^k \bar{x} + r_d) / S \rfloor / 2^k$. -/
theorem mstForward_fst_eq_floor_div (k R : ℕ) {S : ℕ} (hS : 0 < S) {xBar : ℝ}
    (hx : IsQuantized k xBar) (rd : ℤ) :
    (mstForward k R S xBar rd).1 =
      (⌊((R : ℝ) * (2 : ℝ) ^ k * xBar + (rd : ℝ)) / (S : ℝ)⌋ : ℝ) / (2 : ℝ) ^ k := by
  have hSp : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS
  simp only [mstForward, mstIntForward, dequantizeInt_def]; rw [int_ediv_eq_floor_div _ hSp]
  push_cast; rw [cast_quantizeInt_of_isQuantized hx, mul_assoc]

/-- Canonical equivalence $\mathrm{QuantizedReal}\, k \times \mathrm{Fin}\, R \simeq
\mathrm{QuantizedReal}\, k \times \mathrm{Fin}\, S$ realizing the Modular Scale Transform. -/
noncomputable def mstQuantizedEquiv (k R S : ℕ) [NeZero R] [NeZero S] :
    QuantizedReal k × Fin R ≃ QuantizedReal k × Fin S :=
  ((quantizedEquivInt k).prodCongr (Equiv.refl (Fin R))).trans
    ((mstEquiv R S).trans ((quantizedEquivInt k).symm.prodCongr (Equiv.refl (Fin S))))

theorem mstQuantizedEquiv_def (k R S : ℕ) [NeZero R] [NeZero S] :
    mstQuantizedEquiv k R S =
      ((quantizedEquivInt k).prodCongr (Equiv.refl (Fin R))).trans
        ((mstEquiv R S).trans ((quantizedEquivInt k).symm.prodCongr (Equiv.refl (Fin S)))) := by
  rfl

@[simp, grind =] theorem mstQuantizedEquiv_fst_coe (k R S : ℕ) [NeZero R] [NeZero S]
    (p : QuantizedReal k × Fin R) :
    ((mstQuantizedEquiv k R S p).1 : ℝ) = (mstForward k R S p.1.1 (p.2.1 : ℤ)).1 := by
  simp [mstQuantizedEquiv, mstForward]
@[simp, grind =] theorem mstQuantizedEquiv_snd_coe (k R S : ℕ) [NeZero R] [NeZero S]
    (p : QuantizedReal k × Fin R) :
    (((mstQuantizedEquiv k R S p).2 : ℕ) : ℤ) = (mstForward k R S p.1.1 (p.2.1 : ℤ)).2 := by
  simp [mstQuantizedEquiv, mstForward]
@[simp, grind =] theorem mstQuantizedEquiv_symm_fst_coe (k R S : ℕ) [NeZero R] [NeZero S]
    (q : QuantizedReal k × Fin S) :
    (((mstQuantizedEquiv k R S).symm q).1 : ℝ) = (mstInverse k R S q.1.1 (q.2.1 : ℤ)).1 := by
  simp [mstQuantizedEquiv, mstInverse]
@[simp, grind =] theorem mstQuantizedEquiv_symm_snd_coe (k R S : ℕ) [NeZero R] [NeZero S]
    (q : QuantizedReal k × Fin S) :
    ((((mstQuantizedEquiv k R S).symm q).2 : ℕ) : ℤ) =
      (mstInverse k R S q.1.1 (q.2.1 : ℤ)).2 := by
  simp [mstQuantizedEquiv, mstInverse]

/-! ### 3. Discretization Error Bounds for the Modular Scale Transform -/

/-- Continuous scale flow $f(x) = a \cdot x$. -/
def scaleFlow (a x : ℝ) : ℝ := a * x

/-- Rounded numerator $R = \mathrm{round}(S \cdot a)$ for approximating $a$ with denominator $S$. -/
noncomputable def mstScaleR (S : ℕ) (a : ℝ) : ℤ := roundInt ((S : ℝ) * a)

theorem scaleFlow_def (a x : ℝ) : scaleFlow a x = a * x := by rfl
theorem mstScaleR_def (S : ℕ) (a : ℝ) : mstScaleR S a = roundInt ((S : ℝ) * a) := by rfl

/-- When $S > 0$ and $a > 1 / (2 S)$, the rounded numerator $R = \mathrm{round}(S \cdot a)$ is
strictly positive. -/
theorem mstScaleR_pos {S : ℕ} (hS : 0 < S) {a : ℝ} (ha : 1 / (2 * (S : ℝ)) < a) :
    0 < mstScaleR S a := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSa : 1 / 2 < (S : ℝ) * a := by
    have hmul := mul_lt_mul_of_pos_left ha hSR
    rwa [show (S : ℝ) * (1 / (2 * (S : ℝ))) = 1 / 2 by field_simp] at hmul
  have hlt : (0 : ℝ) < (mstScaleR S a : ℝ) := by
    rw [mstScaleR_def]; linarith [lt_roundInt ((S : ℝ) * a)]
  exact_mod_cast hlt

/-- When $S > 0$ and $a > 1 / (2 S)$, `(mstScaleR S a).toNat` is strictly positive. -/
theorem mstScaleR_toNat_pos {S : ℕ} (hS : 0 < S) {a : ℝ} (ha : 1 / (2 * (S : ℝ)) < a) :
    0 < (mstScaleR S a).toNat := Int.lt_toNat.mpr (mstScaleR_pos hS ha)

/-- If $|S \cdot a - R| \le 1/2$ with $S > 0$, then $|a - R / S| \le 1 / (2 S)$. -/
theorem abs_scale_sub_div_le_of_bounds {S : ℕ} (hS : 0 < S) (a : ℝ) (R : ℤ)
    (hR : |(S : ℝ) * a - (R : ℝ)| ≤ 1 / 2) :
    |a - (R : ℝ) / (S : ℝ)| ≤ 1 / (2 * (S : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hEq : a - (R : ℝ) / (S : ℝ) = ((S : ℝ) * a - (R : ℝ)) / (S : ℝ) := by
    rw [sub_div, mul_div_cancel_left₀ a (ne_of_gt hSR)]
  rw [hEq, abs_div, abs_of_pos hSR]
  exact (div_le_div_of_nonneg_right hR (le_of_lt hSR)).trans_eq (by ring)

/-- Setting $R = \mathrm{round}(S \cdot a)$ approximates $a$ within $1 / (2 S)$. -/
theorem abs_scale_sub_div_le {S : ℕ} (hS : 0 < S) (a : ℝ) :
    |a - (mstScaleR S a : ℝ) / (S : ℝ)| ≤ 1 / (2 * (S : ℝ)) := by
  apply abs_scale_sub_div_le_of_bounds hS a (mstScaleR S a)
  rw [mstScaleR_def]; exact abs_sub_roundInt_le ((S : ℝ) * a)

/-- Exact residual decomposition $\bar{z} - \frac{R}{S} \bar{x} = \frac{r_d - r_e}{S \cdot 2^k}$. -/
theorem mstForward_fst_sub_rat_mul_eq (k R : ℕ) {S : ℕ} (hS : 0 < S) {xBar : ℝ}
    (hx : IsQuantized k xBar) (rd : ℤ) :
    (mstForward k R S xBar rd).1 - (R : ℝ) / (S : ℝ) * xBar =
      ((rd : ℝ) - ((mstForward k R S xBar rd).2 : ℝ)) / ((S : ℝ) * (2 : ℝ) ^ k) := by
  have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hS)
  have h2k := two_pow_ne_zero k
  have hxHat := cast_quantizeInt_of_isQuantized hx
  have hReal : (S : ℝ) * (((mstIntForward R S (quantizeInt k xBar) rd).1 : ℤ) : ℝ) +
      (((mstIntForward R S (quantizeInt k xBar) rd).2 : ℤ) : ℝ) =
      (R : ℝ) * ((quantizeInt k xBar : ℤ) : ℝ) + (rd : ℝ) := by
    exact_mod_cast mstIntForward_intermediate_eq R S (quantizeInt k xBar) rd
  simp only [mstForward, dequantizeInt_def]; apply mul_right_cancel₀ (mul_ne_zero hSR h2k)
  calc
    ((((mstIntForward R S (quantizeInt k xBar) rd).1 : ℤ) : ℝ) / (2 : ℝ) ^ k -
        (R : ℝ) / (S : ℝ) * xBar) * ((S : ℝ) * (2 : ℝ) ^ k)
      = (S : ℝ) * (((mstIntForward R S (quantizeInt k xBar) rd).1 : ℤ) : ℝ) -
          (R : ℝ) * ((2 : ℝ) ^ k * xBar) := by field_simp
    _ = (rd : ℝ) - (((mstIntForward R S (quantizeInt k xBar) rd).2 : ℤ) : ℝ) := by
        rw [← hxHat]; linarith
    _ = ((rd : ℝ) - (((mstIntForward R S (quantizeInt k xBar) rd).2 : ℤ) : ℝ)) /
          ((S : ℝ) * (2 : ℝ) ^ k) * ((S : ℝ) * (2 : ℝ) ^ k) :=
        (div_mul_cancel₀ _ (mul_ne_zero hSR h2k)).symm

/-- Upper discretization bound $\bar{z} \le \frac{R}{S} \bar{x} + \frac{R - 1}{S \cdot 2^k}$. -/
theorem mstForward_fst_le (k : ℕ) {R S : ℕ} (hS : 0 < S) {xBar : ℝ}
    (hx : IsQuantized k xBar) {rd : ℤ} (hrdR : rd < (R : ℤ)) :
    (mstForward k R S xBar rd).1 ≤
      (R : ℝ) / (S : ℝ) * xBar + ((R : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hre0 : (0 : ℝ) ≤ ((mstForward k R S xBar rd).2 : ℝ) := by
    exact_mod_cast mstForward_snd_nonneg k R hS xBar rd
  have hrd1 : (rd : ℝ) ≤ (R : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hrdR
  have hdiff := mstForward_fst_sub_rat_mul_eq k R hS hx rd
  have hbound : ((rd : ℝ) - ((mstForward k R S xBar rd).2 : ℝ)) / ((S : ℝ) * (2 : ℝ) ^ k) ≤
      ((R : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt (mul_pos hSR (two_pow_pos k)))
  linarith

/-- Lower discretization bound $\frac{R}{S} \bar{x} - \frac{S - 1}{S \cdot 2^k} \le \bar{z}$. -/
theorem mstForward_fst_ge (k R : ℕ) {S : ℕ} (hS : 0 < S) {xBar : ℝ}
    (hx : IsQuantized k xBar) {rd : ℤ} (hrd0 : 0 ≤ rd) :
    (R : ℝ) / (S : ℝ) * xBar - ((S : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k) ≤
      (mstForward k R S xBar rd).1 := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hre1 : ((mstForward k R S xBar rd).2 : ℝ) ≤ (S : ℝ) - 1 := by
    exact_mod_cast Int.le_sub_one_of_lt (mstForward_snd_lt k R hS xBar rd)
  have hrdR0 : (0 : ℝ) ≤ (rd : ℝ) := by exact_mod_cast hrd0
  have hdiff := mstForward_fst_sub_rat_mul_eq k R hS hx rd
  have hbound : -((S : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k) ≤
      ((rd : ℝ) - ((mstForward k R S xBar rd).2 : ℝ)) / ((S : ℝ) * (2 : ℝ) ^ k) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt (mul_pos hSR (two_pow_pos k)))
  rw [neg_div] at hbound; linarith

/-- Strict lower discretization bound $\frac{R}{S} \bar{x} - 2^{-k} < \bar{z}$. -/
theorem mstForward_fst_gt_sub_one_div_two_pow (k R : ℕ) {S : ℕ} (hS : 0 < S) {xBar : ℝ}
    (hx : IsQuantized k xBar) {rd : ℤ} (hrd0 : 0 ≤ rd) :
    (R : ℝ) / (S : ℝ) * xBar - 1 / (2 : ℝ) ^ k < (mstForward k R S xBar rd).1 := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hge := mstForward_fst_ge k R hS hx hrd0
  have hlt : ((S : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k) < 1 / (2 : ℝ) ^ k :=
    (div_lt_div_of_pos_right (by linarith : (S : ℝ) - 1 < (S : ℝ))
      (mul_pos hSR (two_pow_pos k))).trans_eq (by rw [← div_div, div_self (ne_of_gt hSR)])
  linarith

/-- Distance from $\bar{z}$ to the exact rational scaling $\frac{R}{S} \bar{x}$. -/
theorem abs_mstForward_fst_sub_rat_mul_le (k : ℕ) {R S : ℕ} (hS : 0 < S) {xBar : ℝ}
    (hx : IsQuantized k xBar) {rd : ℤ} (hrd0 : 0 ≤ rd) (hrdR : rd < (R : ℤ)) :
    |(mstForward k R S xBar rd).1 - (R : ℝ) / (S : ℝ) * xBar| ≤
      max (1 / (2 : ℝ) ^ k) (((R : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k)) := by
  rw [abs_le]
  have hgt := mstForward_fst_gt_sub_one_div_two_pow k R hS hx hrd0
  have hle := mstForward_fst_le k hS hx hrdR
  have h1 := neg_le_neg (le_max_left (1 / (2 : ℝ) ^ k) (((R : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k)))
  have h2 := le_max_right (1 / (2 : ℝ) ^ k) (((R : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k))
  exact ⟨by linarith, by linarith⟩

private theorem abs_rat_sub_scale_mul_le {R S : ℕ} {a : ℝ} (xBar : ℝ)
    (ha : |a - (R : ℝ) / (S : ℝ)| ≤ 1 / (2 * (S : ℝ))) :
    |((R : ℝ) / (S : ℝ) - a) * xBar| ≤ |xBar| / (2 * (S : ℝ)) := by
  rw [abs_mul, abs_sub_comm]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg xBar)).trans_eq (by ring)

/-- Forward approximation error bound for the Modular Scale Transform:
$|\bar{z} - f(\bar{x})| \le \max(2^{-k}, (R - 1)/(S \cdot 2^k)) + |\bar{x}|/(2S)$. -/
theorem mst_prop1_error_bound (k : ℕ) {R S : ℕ} (hS : 0 < S) {a xBar : ℝ}
    (hx : IsQuantized k xBar) {rd : ℤ} (hrd0 : 0 ≤ rd) (hrdR : rd < (R : ℤ))
    (ha : |a - (R : ℝ) / (S : ℝ)| ≤ 1 / (2 * (S : ℝ))) :
    |(mstForward k R S xBar rd).1 - scaleFlow a xBar| ≤
      max (1 / (2 : ℝ) ^ k) (((R : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k)) +
        |xBar| / (2 * (S : ℝ)) := by
  rw [scaleFlow_def, show (mstForward k R S xBar rd).1 - a * xBar =
    ((mstForward k R S xBar rd).1 - (R : ℝ) / (S : ℝ) * xBar) +
      (((R : ℝ) / (S : ℝ) - a) * xBar) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_mstForward_fst_sub_rat_mul_le k hS hx hrd0 hrdR) (abs_rat_sub_scale_mul_le xBar ha))

/-- Strict MST error bound $|\bar{z} - f(\bar{x})| < 2^{-k} + |\bar{x}| / (2 S)$ when $R \le S$. -/
theorem mst_prop1_error_bound_lt_of_le (k : ℕ) {R S : ℕ} (hS : 0 < S) (hRS : R ≤ S)
    {a xBar : ℝ} (hx : IsQuantized k xBar) {rd : ℤ} (hrd0 : 0 ≤ rd) (hrdR : rd < (R : ℤ))
    (ha : |a - (R : ℝ) / (S : ℝ)| ≤ 1 / (2 * (S : ℝ))) :
    |(mstForward k R S xBar rd).1 - scaleFlow a xBar| <
      1 / (2 : ℝ) ^ k + |xBar| / (2 * (S : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hRleS : (R : ℝ) ≤ (S : ℝ) := by exact_mod_cast hRS
  have hlt1 : |(mstForward k R S xBar rd).1 - (R : ℝ) / (S : ℝ) * xBar| < 1 / (2 : ℝ) ^ k := by
    rw [abs_lt]
    have hgt := mstForward_fst_gt_sub_one_div_two_pow k R hS hx hrd0
    have hle := mstForward_fst_le k hS hx hrdR
    have hfrac : ((R : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k) < 1 / (2 : ℝ) ^ k :=
      (div_lt_div_of_pos_right (by linarith : (R : ℝ) - 1 < (S : ℝ))
        (mul_pos hSR (two_pow_pos k))).trans_eq (by rw [← div_div, div_self (ne_of_gt hSR)])
    exact ⟨by linarith, by linarith⟩
  rw [scaleFlow_def, show (mstForward k R S xBar rd).1 - a * xBar =
    ((mstForward k R S xBar rd).1 - (R : ℝ) / (S : ℝ) * xBar) +
      (((R : ℝ) / (S : ℝ) - a) * xBar) by ring]
  exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hlt1 (abs_rat_sub_scale_mul_le xBar ha))

/-- Direct $R$-free forward error bound for $R = \mathrm{round}(S \cdot a)$: when $S > 0$ and
$a > 1 / (2 S)$, $R > 0$ and
$|\bar{z} - f(\bar{x})| < \max(1, a + 1/(2S)) \cdot 2^{-k} + |\bar{x}| / (2 S)$. -/
theorem mst_prop1_scale_error_bound (k : ℕ) {S : ℕ} (hS : 0 < S) {a xBar : ℝ}
    (ha : 1 / (2 * (S : ℝ)) < a) (hx : IsQuantized k xBar) {rd : ℤ}
    (hrd0 : 0 ≤ rd) (hrdR : rd < mstScaleR S a) :
    0 < mstScaleR S a ∧
      |(mstForward k (mstScaleR S a).toNat S xBar rd).1 - scaleFlow a xBar| <
        max 1 (a + 1 / (2 * (S : ℝ))) / (2 : ℝ) ^ k + |xBar| / (2 * (S : ℝ)) := by
  have hRpos := mstScaleR_pos hS ha; refine ⟨hRpos, ?_⟩
  set R := (mstScaleR S a).toNat
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h2k := two_pow_pos k
  have hR_int : (R : ℤ) = mstScaleR S a := Int.toNat_of_nonneg (le_of_lt hRpos)
  have hR_real : (R : ℝ) = (mstScaleR S a : ℝ) := by exact_mod_cast hR_int
  have hR_le : (R : ℝ) ≤ (S : ℝ) * a + 1 / 2 := by
    rw [hR_real, mstScaleR_def]; exact roundInt_le ((S : ℝ) * a)
  have hlt1 : |(mstForward k R S xBar rd).1 - (R : ℝ) / (S : ℝ) * xBar| <
      max 1 (a + 1 / (2 * (S : ℝ))) / (2 : ℝ) ^ k := by
    rw [abs_lt]
    have hgt := mstForward_fst_gt_sub_one_div_two_pow k R hS hx hrd0
    have hle := mstForward_fst_le k hS hx (by rwa [hR_int] : rd < (R : ℤ))
    have hlow : -(max 1 (a + 1 / (2 * (S : ℝ))) / (2 : ℝ) ^ k) ≤ -(1 / (2 : ℝ) ^ k) :=
      neg_le_neg (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt h2k))
    have hnum : (R : ℝ) - 1 < (S : ℝ) * (a + 1 / (2 * (S : ℝ))) := by
      have hexpand : (S : ℝ) * (a + 1 / (2 * (S : ℝ))) = (S : ℝ) * a + 1 / 2 := by field_simp
      linarith
    have hhigh : ((R : ℝ) - 1) / ((S : ℝ) * (2 : ℝ) ^ k) <
        max 1 (a + 1 / (2 * (S : ℝ))) / (2 : ℝ) ^ k :=
      ((div_lt_div_of_pos_right hnum (mul_pos hSR h2k)).trans_eq
        (mul_div_mul_left _ _ (ne_of_gt hSR))).trans_le
        (div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt h2k))
    exact ⟨by linarith, by linarith⟩
  have ha_approx : |a - (R : ℝ) / (S : ℝ)| ≤ 1 / (2 * (S : ℝ)) := by
    rw [hR_real]; exact abs_scale_sub_div_le hS a
  rw [scaleFlow_def, show (mstForward k R S xBar rd).1 - a * xBar =
    ((mstForward k R S xBar rd).1 - (R : ℝ) / (S : ℝ) * xBar) +
      (((R : ℝ) / (S : ℝ) - a) * xBar) by ring]
  exact (abs_add_le _ _).trans_lt
    (add_lt_add_of_lt_of_le hlt1 (abs_rat_sub_scale_mul_le xBar ha_approx))

/-! ### 4. Codelength Log-Jacobian Approximation Bounds -/

/-- Net codelength $L_f(\bar{x}, \bar{z}) = \log_2 S - \log_2 R$ of the Modular Scale Transform. -/
noncomputable def mstCodelength (R S : ℕ) : ℝ := Real.logb 2 (S : ℝ) - Real.logb 2 (R : ℝ)

theorem mstCodelength_def (R S : ℕ) :
    mstCodelength R S = Real.logb 2 (S : ℝ) - Real.logb 2 (R : ℝ) := by rfl

/-- The MST codelength equals $-\log_2(R / S)$ whenever $R, S > 0$. -/
theorem mstCodelength_eq_neg_logb_div {R S : ℕ} (hR : 0 < R) (hS : 0 < S) :
    mstCodelength R S = -Real.logb 2 ((R : ℝ) / (S : ℝ)) := by
  rw [mstCodelength_def,
    Real.logb_div (by exact_mod_cast ne_of_gt hR) (by exact_mod_cast ne_of_gt hS)]; ring

/-- The continuous scale flow $f(x) = a x$ has derivative $a$ at every point $x$. -/
theorem hasDerivAt_scaleFlow (a x : ℝ) : HasDerivAt (scaleFlow a) a x := by
  rw [show scaleFlow a = fun y => a * y by ext y; exact scaleFlow_def a y]
  simpa using (hasDerivAt_id x).const_mul a

/-- The derivative of `scaleFlow a` at $x$ is $a$. -/
@[simp, grind =] theorem deriv_scaleFlow (a x : ℝ) : deriv (scaleFlow a) x = a :=
  (hasDerivAt_scaleFlow a x).deriv

/-- Quantitative codelength approximation bound: when $|a - R / S| \le \delta$ with $0 \le \delta <
a$, $|L_f(\bar{x}, \bar{z}) - (-\log_2 |f'(\bar{x})|)| \le \log_2(a / (a - \delta))$. -/
theorem mst_prop2_codelength_approx {R S : ℕ} (hR : 0 < R) (hS : 0 < S)
    {a δ : ℝ} (xBar : ℝ) (hδ0 : 0 ≤ δ) (hδa : δ < a)
    (ha : |a - (R : ℝ) / (S : ℝ)| ≤ δ) :
    |mstCodelength R S - (-Real.logb 2 |deriv (scaleFlow a) xBar|)| ≤
      Real.logb 2 (a / (a - δ)) := by
  have ha0 : 0 < a := lt_of_le_of_lt hδ0 hδa
  have hsub : 0 < a - δ := sub_pos.mpr hδa; have hadd : 0 < a + δ := by linarith
  have hRS_pos : 0 < (R : ℝ) / (S : ℝ) := by positivity
  have hRS_bounds := abs_sub_le_iff.mp ha
  rw [mstCodelength_eq_neg_logb_div hR hS, deriv_scaleFlow, abs_of_pos ha0]
  rw [show -Real.logb 2 ((R : ℝ) / (S : ℝ)) - (-Real.logb 2 a) =
    Real.logb 2 a - Real.logb 2 ((R : ℝ) / (S : ℝ)) by ring, abs_le]
  have hlog_low := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsub
    (by linarith [hRS_bounds.1] : a - δ ≤ (R : ℝ) / (S : ℝ))
  have hlog_high := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hRS_pos
    (by linarith [hRS_bounds.2] : (R : ℝ) / (S : ℝ) ≤ a + δ)
  have hlog_div : Real.logb 2 (a / (a - δ)) = Real.logb 2 a - Real.logb 2 (a - δ) :=
    Real.logb_div (ne_of_gt ha0) (ne_of_gt hsub)
  have hdiv_le : (a + δ) / a ≤ a / (a - δ) := by
    rw [div_le_div_iff₀ ha0 hsub]; nlinarith [sq_nonneg δ]
  have hlog_add_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos hadd ha0) hdiv_le
  rw [Real.logb_div (ne_of_gt hadd) (ne_of_gt ha0), hlog_div] at hlog_add_le
  rw [hlog_div]; exact ⟨by linarith, by linarith⟩

/-- Direct $R$-free codelength log-Jacobian bound for $R = \mathrm{round}(S \cdot a)$ under
$S > 0$ and $a > 1 / (2 S)$:
$|L_f(\bar{x}, \bar{z}) - (-\log_2 |f'(\bar{x})|)| \le \log_2(a / (a - 1 / (2 S)))$. -/
theorem mst_prop2_scale_codelength_approx {S : ℕ} (hS : 0 < S) {a : ℝ}
    (ha : 1 / (2 * (S : ℝ)) < a) (xBar : ℝ) :
    |mstCodelength (mstScaleR S a).toNat S - (-Real.logb 2 |deriv (scaleFlow a) xBar|)| ≤
      Real.logb 2 (a / (a - 1 / (2 * (S : ℝ)))) := by
  have hR_real : (((mstScaleR S a).toNat : ℕ) : ℝ) = (mstScaleR S a : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt (mstScaleR_pos hS ha))
  apply mst_prop2_codelength_approx (mstScaleR_toNat_pos hS ha) hS xBar (by positivity) ha
  rw [hR_real]; exact abs_scale_sub_div_le hS a

/-! ### 5. Practical Hyperparameter Non-Vacuity Benchmark -/

/-- Joint intended-domain non-vacuity witness at $(k, S) = (28, 2^{16})$ and non-unit-volume scale
$a = 3 / 2 \ne 1$ on $(\bar{x}, r_d) = (1 / 2, 12345)$: $R = 98304 > 0$, the forward and inverse
Modular Scale Transforms round-trip exactly, and both $R$-free error and codelength bounds hold. -/
theorem mst_practical_hyperparameters_nonvacuous :
    let a : ℝ := 3 / 2; let xBar : ℝ := 1 / 2; let rd : ℤ := 12345
    let R := (mstScaleR defaultS a).toNat
    R = 98304 ∧ 0 < mstScaleR defaultS a ∧
      mstInverse defaultK R defaultS (mstForward defaultK R defaultS xBar rd).1
        (mstForward defaultK R defaultS xBar rd).2 = (xBar, rd) ∧
      |(mstForward defaultK R defaultS xBar rd).1 - scaleFlow a xBar| <
        max 1 (a + 1 / (2 * (defaultS : ℝ))) / (2 : ℝ) ^ defaultK +
          |xBar| / (2 * (defaultS : ℝ)) ∧
      |mstCodelength R defaultS - (-Real.logb 2 |deriv (scaleFlow a) xBar|)| ≤
        Real.logb 2 (a / (a - 1 / (2 * (defaultS : ℝ)))) := by
  dsimp only
  have hR_int : mstScaleR defaultS (3 / 2 : ℝ) = 98304 := by
    rw [mstScaleR_def, roundInt_def, defaultS_def, Int.floor_eq_iff]; norm_num
  have hR_nat : (mstScaleR defaultS (3 / 2 : ℝ)).toNat = 98304 := by rw [hR_int]; rfl
  have ha : 1 / (2 * (defaultS : ℝ)) < (3 / 2 : ℝ) := by rw [defaultS_def]; norm_num
  have hx : IsQuantized defaultK (1 / 2 : ℝ) := by
    rw [isQuantized_iff, defaultK_def]; exact ⟨2 ^ 27, by norm_num⟩
  have hprop1 := mst_prop1_scale_error_bound defaultK defaultS_pos ha hx (rd := 12345)
    (by decide) (by rw [hR_int]; decide)
  exact ⟨hR_nat, hprop1.1, mstInverse_mstForward (by rw [hR_nat]; decide) defaultS hx
    (by decide) (by rw [hR_nat]; decide), hprop1.2,
    mst_prop2_scale_codelength_approx defaultS_pos ha (1 / 2)⟩

end Papers.arxiv_2111_00965
