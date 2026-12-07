module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooya Ashtari, Pourya Behmandpoor, Fateme
   Nateghi Haredasht, Jonathan H. Chen, Panagiotis Patrinos, Sabine Van Huffel,
   "Quantization-aware Matrix Factorization for Low Bit Rate Image Compression",
   arXiv:2408.12691 (v2), https://arxiv.org/abs/2408.12691, DOI:
   https://doi.org/10.1016/j.ins.2025.122646. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2408_12691.Defs

/-!
# Monotonicity of Block Coordinate Descent and Proximal Quantization

Scalar integer-constrained quadratic optimality, commutativity of rounding and clamping for integer
bounds, proximal operator representation of elementwise quantization, and closed-form subproblem
optimality and objective monotonicity for block coordinate descent (BCD) in
*Quantization-aware Matrix Factorization for Low Bit Rate Image Compression* (`arXiv:2408.12691v2`).

## Main declarations

- `sq_sub_quantize_div_mul_le`, `sum_sq_sub_quantize_le`: global optimality of `quantize α β` for
  1D and row-decoupled quadratic objectives over `\mathbb{Z}_{[\alpha,\beta]}`.
- `round_clampReal_eq_clampInt_round`, `quantizeMat_eq_map_round_map_clampReal`: commutativity of
  `round` and clamping for integer interval endpoints.
- `indicatorEReal`, `quantizedFactorIndicator`, `proxSet`: extended-real indicator functions and
  Frobenius-norm matrix proximal operator.
- `frobeniusNormSq_sub_map_clampReal`, `round_map_minimizes_frobeniusNormSq`,
  `quantizeMat_mem_proxSet`: piecewise Frobenius norm identity and proximal implementation.
- `updateUCol_isGlobalMin`, `updateVCol_isGlobalMin`: global optimality of BCD column updates.
- `qmfObj_updateCol_updateUCol_le`, `qmfObj_updateCol_updateVCol_le`, `qmfObj_bcdUSweep_le`,
  `qmfObj_bcdVSweep_le`, `qmfObj_bcdStep_le`, `qmfObj_bcdIter_antitone`,
  `bcdIter_isFeasibleFactor`: feasibility preservation and monotonic nonincrease of `qmfObj`.

## Source correspondence

- `sections/method.tex` (`sec:bcd`, `alg:bcd_for_qmf`, `eq:bcd_subproblem_u`,
  `eq:bcd_subproblem_v`, `the:bcd_subproblem`, `eq:bcd_closed_form_subproblem_u`,
  `eq:bcd_closed_form_subproblem_v`).
- `sections/appendix.tex` (`app:monotonicity_proof`, `eq:bcd_subproblem_u_reformed`,
  `eq:bcd_subproblem_u_decoupled`, `eq:bcd_subproblem_u_minimum`, `eq:equivalence_prox_tz`, and
  the proximal implementation lemma in `app:convergence_proof`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_12691

open scoped BigOperators Matrix

section ScalarQuadraticAndClamping

private theorem round_mono : Monotone (round : ℝ → ℤ) := fun _ _ hxy ↦ by
  rw [round_eq, round_eq]; exact Int.floor_mono (by linarith)

private theorem clampReal_of_lt {a b x : ℝ} (hx : x < a) : clampReal a b x = a := by
  rw [clampReal_def, max_eq_left ((min_le_left x b).trans hx.le)]

private theorem clampReal_of_gt {a b x : ℝ} (hab : a ≤ b) (hx : b < x) : clampReal a b x = b := by
  rw [clampReal_def, min_eq_right hx.le, max_eq_right hab]

/-- Nearest-point property of `quantize α β x` in `\mathbb{Z}_{[\alpha,\beta]}` for `α ≤ β`. -/
theorem abs_sub_quantize_le {α β : ℤ} (hαβ : α ≤ β) (x : ℝ) {z : ℤ}
    (hz : z ∈ quantizedInterval α β) :
    |x - (quantize α β x : ℝ)| ≤ |x - (z : ℝ)| := by
  rw [mem_quantizedInterval] at hz
  rw [quantize_def]
  rcases lt_or_ge (round x) α with hlt | hge
  · have hclamp : clampInt α β (round x) = α := by
      rw [clampInt_def, min_eq_left (hlt.le.trans hαβ), max_eq_left hlt.le]
    have hxα : x < (α : ℝ) := by
      by_contra! hαx; exact (hlt.trans_le (by simpa using round_mono hαx)).false
    have hαz : (α : ℝ) ≤ (z : ℝ) := Int.cast_le.2 hz.1
    rw [hclamp, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rcases le_or_gt (round x) β with hle | hgt
    · rw [clampInt_of_mem ⟨hge, hle⟩]; exact round_le x z
    · have hclamp : clampInt α β (round x) = β := by
        rw [clampInt_def, min_eq_right hgt.le, max_eq_right hαβ]
      have hxβ : (β : ℝ) < x := by
        by_contra! hxβ; exact (hgt.trans_le' (by simpa using round_mono hxβ)).false
      have hzβ : (z : ℝ) ≤ (β : ℝ) := Int.cast_le.2 hz.2
      rw [hclamp, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- Squared distance optimality of `quantize α β x` over `\mathbb{Z}_{[\alpha,\beta]}`. -/
theorem sq_sub_quantize_le {α β : ℤ} (hαβ : α ≤ β) (x : ℝ) {z : ℤ}
    (hz : z ∈ quantizedInterval α β) :
    (x - (quantize α β x : ℝ)) ^ 2 ≤ (x - (z : ℝ)) ^ 2 := by
  rw [← sq_abs, ← sq_abs (x - (z : ℝ))]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_quantize_le hαβ x hz) 2

private theorem sq_sub_mul_eq (a : ℝ) {b : ℝ} (hb : b ≠ 0) (u : ℝ) :
    (a - u * b) ^ 2 = b ^ 2 * (u - a / b) ^ 2 + a ^ 2 - (a / b) ^ 2 * b ^ 2 := by
  field_simp [hb]; ring

/-- Scalar 1D integer quadratic optimality: `quantize α β (a / b)` minimizes `z ↦ (a - z * b) ^ 2`
over `z ∈ quantizedInterval α β` when `α ≤ β`, including `b = 0`. -/
theorem sq_sub_quantize_div_mul_le {α β : ℤ} (hαβ : α ≤ β) (a b : ℝ) {z : ℤ}
    (hz : z ∈ quantizedInterval α β) :
    (a - (quantize α β (a / b) : ℝ) * b) ^ 2 ≤ (a - (z : ℝ) * b) ^ 2 := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [sq_sub_mul_eq a hb, sq_sub_mul_eq a hb]
    have hsq : ((quantize α β (a / b) : ℝ) - a / b) ^ 2 ≤ ((z : ℝ) - a / b) ^ 2 := by
      simpa [sub_sq_comm] using sq_sub_quantize_le hαβ (a / b) hz
    linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg b)]

private theorem sum_sq_sub_mul_eq {n : Type*} [Fintype n] (e v : n → ℝ) (hv : vecNormSq v ≠ 0)
    (u : ℝ) :
    (∑ j, (e j - u * v j) ^ 2) =
      vecNormSq v * (u - (∑ j, e j * v j) / vecNormSq v) ^ 2 +
        ((∑ j, (e j) ^ 2) - (∑ j, e j * v j) ^ 2 / vecNormSq v) := by
  have hexpand : (∑ j, (e j - u * v j) ^ 2) =
      (∑ j, (e j) ^ 2) - 2 * u * (∑ j, e j * v j) + u ^ 2 * vecNormSq v := by
    rw [vecNormSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand]; field_simp [hv]; ring

/-- Global optimality of `quantize α β ((\sum_j e_j v_j) / vecNormSq v)` for the decoupled row
quadratic objective `q(z) = \sum_j (e_j - z v_j)^2` over `z ∈ quantizedInterval α β`. -/
theorem sum_sq_sub_quantize_le {n : Type*} [Fintype n] {α β : ℤ} (hαβ : α ≤ β)
    (e v : n → ℝ) {z : ℤ} (hz : z ∈ quantizedInterval α β) :
    (∑ j, (e j - (quantize α β ((∑ j', e j' * v j') / vecNormSq v) : ℝ) * v j) ^ 2) ≤
      ∑ j, (e j - (z : ℝ) * v j) ^ 2 := by
  by_cases hv : vecNormSq v = 0
  · have hv0 : v = 0 := (vecNormSq_eq_zero_iff v).1 hv
    subst hv0; simp
  · rw [sum_sq_sub_mul_eq e v hv, sum_sq_sub_mul_eq e v hv]
    set x : ℝ := (∑ j', e j' * v j') / vecNormSq v
    have hsq : ((quantize α β x : ℝ) - x) ^ 2 ≤ ((z : ℝ) - x) ^ 2 := by
      simpa [sub_sq_comm] using sq_sub_quantize_le hαβ x hz
    linarith [mul_le_mul_of_nonneg_left hsq (vecNormSq_nonneg v)]

/-- For integer bounds `α ≤ β`, clamping to `[\alpha, \beta]` in `ℝ` and rounding commutes with
rounding first and clamping in `ℤ`. -/
theorem round_clampReal_eq_clampInt_round {α β : ℤ} (hαβ : α ≤ β) (x : ℝ) :
    round (clampReal (α : ℝ) (β : ℝ) x) = clampInt α β (round x) := by
  have hcast : (α : ℝ) ≤ (β : ℝ) := Int.cast_le.2 hαβ
  rcases lt_or_ge x (α : ℝ) with hlt | hge
  · rw [clampReal_of_lt hlt, round_intCast]
    have hr : round x ≤ α := by simpa using round_mono hlt.le
    rw [clampInt_def, min_eq_left (hr.trans hαβ), max_eq_left hr]
  · rcases le_or_gt x (β : ℝ) with hle | hgt
    · rw [clampReal_of_mem ⟨hge, hle⟩,
        clampInt_of_mem ⟨by simpa using round_mono hge, by simpa using round_mono hle⟩]
    · rw [clampReal_of_gt hcast hgt, round_intCast, clampInt_def,
        min_eq_right (by simpa using round_mono hgt.le), max_eq_right hαβ]

/-- Matrix quantization `quantizeMat α β W` equals entrywise `clampReal` followed by `round`. -/
theorem quantizeMat_eq_map_round_map_clampReal {m n : Type*} (α β : ℤ) (W : Matrix m n ℝ) :
    quantizeMat α β W = (W.map (clampReal (α : ℝ) (β : ℝ))).map round := by
  ext i j
  simp only [quantizeMat_apply, quantize_def, clampInt_def, Matrix.map_apply, clampReal_def,
    round_mono.map_max, round_mono.map_min, round_intCast]

end ScalarQuadraticAndClamping

section ProximalImplementation

/-- Extended-real indicator function `\delta_S(x)`, equal to `0` on `S` and `⊤` outside `S`. -/
def indicatorEReal {X : Type*} (S : Set X) (x : X) : EReal := by
  classical exact if x ∈ S then 0 else ⊤

/-- Defining formula of `indicatorEReal`. -/
theorem indicatorEReal_def {X : Type*} (S : Set X) (x : X) :
    indicatorEReal S x = by classical exact if x ∈ S then 0 else ⊤ := by rfl

/-- Evaluation of `indicatorEReal S` inside `S`. -/
@[simp, grind =] theorem indicatorEReal_of_mem {X : Type*} {S : Set X} {x : X} (hx : x ∈ S) :
    indicatorEReal S x = 0 := by classical simp [indicatorEReal_def, hx]

/-- Evaluation of `indicatorEReal S` outside `S`. -/
@[simp, grind =] theorem indicatorEReal_of_notMem {X : Type*} {S : Set X} {x : X} (hx : x ∉ S) :
    indicatorEReal S x = ⊤ := by classical simp [indicatorEReal_def, hx]

/-- Nonnegativity of `indicatorEReal`. -/
theorem indicatorEReal_nonneg {X : Type*} (S : Set X) (x : X) : 0 ≤ indicatorEReal S x := by
  by_cases hx : x ∈ S <;> simp [hx]

private theorem indicatorEReal_add {X : Type*} (S T : Set X) (x : X) :
    indicatorEReal S x + indicatorEReal T x = indicatorEReal (S ∩ T) x := by
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T
  · simp [hS, hT]
  · simp [hS, hT]
  · simp [hS, hT]
  · rw [indicatorEReal_of_notMem hS, indicatorEReal_of_notMem hT,
      indicatorEReal_of_notMem (fun h : x ∈ S ∩ T ↦ hS h.1)]; rfl

/-- Sum `\delta_{[\alpha,\beta]^{m \times r}}(U) + \delta_{\mathbb{Z}^{m \times r}}(U)` on
`Matrix m r ℝ`. -/
def quantizedFactorIndicator {m r : Type*} (α β : ℤ) (U : Matrix m r ℝ) : EReal :=
  indicatorEReal {M : Matrix m r ℝ | ∀ i k, M i k ∈ Set.Icc (α : ℝ) (β : ℝ)} U +
    indicatorEReal (Set.range intMatToReal) U

/-- Defining formula of `quantizedFactorIndicator`. -/
theorem quantizedFactorIndicator_def {m r : Type*} (α β : ℤ) (U : Matrix m r ℝ) :
    quantizedFactorIndicator α β U =
      indicatorEReal {M : Matrix m r ℝ | ∀ i k, M i k ∈ Set.Icc (α : ℝ) (β : ℝ)} U +
        indicatorEReal (Set.range intMatToReal) U := by rfl

/-- Equivalence between `quantizedFactorIndicator α β` and the indicator of
`intMatToReal '' {M | IsFeasibleFactor α β M}`. -/
theorem quantizedFactorIndicator_eq_indicatorEReal {m r : Type*} (α β : ℤ) (U : Matrix m r ℝ) :
    quantizedFactorIndicator α β U =
      indicatorEReal (intMatToReal '' {M : Matrix m r ℤ | IsFeasibleFactor α β M}) U := by
  rw [quantizedFactorIndicator_def, indicatorEReal_add]
  congr 1; ext M'
  constructor
  · rintro ⟨hbox, M, rfl⟩
    exact ⟨M, fun i k ↦ ⟨Int.cast_le.1 (hbox i k).1, Int.cast_le.1 (hbox i k).2⟩, rfl⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨fun i k ↦ ⟨Int.cast_le.2 (hM i k).1, Int.cast_le.2 (hM i k).2⟩, M, rfl⟩

section FiniteMatrixProx

variable {m r : Type*} [Fintype m] [Fintype r]

/-- Frobenius-norm proximal operator `\mathrm{prox}^\varphi_\gamma(W)`, defined as the set of
global minimizers of `U \mapsto \varphi(U) + \frac{\gamma}{2} \|U - W\|_{\mathrm{F}}^2`. -/
def proxSet (φ : Matrix m r ℝ → EReal) (γ : ℝ) (W : Matrix m r ℝ) : Set (Matrix m r ℝ) :=
  {U | ∀ U' : Matrix m r ℝ,
    φ U + (((γ / 2) * frobeniusNormSq (U - W) : ℝ) : EReal) ≤
      φ U' + (((γ / 2) * frobeniusNormSq (U' - W) : ℝ) : EReal)}

/-- Defining formula of `proxSet`. -/
theorem proxSet_def (φ : Matrix m r ℝ → EReal) (γ : ℝ) (W : Matrix m r ℝ) :
    proxSet φ γ W =
      {U | ∀ U' : Matrix m r ℝ,
        φ U + (((γ / 2) * frobeniusNormSq (U - W) : ℝ) : EReal) ≤
          φ U' + (((γ / 2) * frobeniusNormSq (U' - W) : ℝ) : EReal)} := by rfl

/-- Membership characterization for `proxSet`. -/
@[simp, grind =] theorem mem_proxSet_iff {φ : Matrix m r ℝ → EReal} {γ : ℝ} {W U : Matrix m r ℝ} :
    U ∈ proxSet φ γ W ↔
      ∀ U' : Matrix m r ℝ,
        φ U + (((γ / 2) * frobeniusNormSq (U - W) : ℝ) : EReal) ≤
          φ U' + (((γ / 2) * frobeniusNormSq (U' - W) : ℝ) : EReal) := by rfl

/-- For `0 < γ` and nonempty `S`, `proxSet (indicatorEReal S) γ W` is the set of Frobenius-norm
nearest points to `W` inside `S`. -/
theorem mem_proxSet_indicatorEReal_iff {S : Set (Matrix m r ℝ)} (hS : S.Nonempty) {γ : ℝ}
    (hγ : 0 < γ) {W U : Matrix m r ℝ} :
    U ∈ proxSet (indicatorEReal S) γ W ↔
      U ∈ S ∧ ∀ U' ∈ S, frobeniusNormSq (U - W) ≤ frobeniusNormSq (U' - W) := by
  rw [mem_proxSet_iff]
  have hγ2 : 0 < γ / 2 := half_pos hγ
  constructor
  · intro hmin
    have hUS : U ∈ S := by
      by_contra hnot
      rcases hS with ⟨U₀, hU₀⟩
      have hle := hmin U₀
      rw [indicatorEReal_of_notMem hnot, indicatorEReal_of_mem hU₀, zero_add,
        EReal.top_add_coe] at hle
      exact (EReal.coe_lt_top _).not_ge hle
    refine ⟨hUS, fun U' hU' ↦ le_of_mul_le_mul_left ?_ hγ2⟩
    have hle := hmin U'
    rwa [indicatorEReal_of_mem hUS, indicatorEReal_of_mem hU', zero_add, zero_add,
      EReal.coe_le_coe_iff] at hle
  · rintro ⟨hUS, hmin⟩ U'
    by_cases hU' : U' ∈ S
    · rw [indicatorEReal_of_mem hUS, indicatorEReal_of_mem hU', zero_add, zero_add,
        EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (hmin U' hU') hγ2.le
    · rw [indicatorEReal_of_mem hUS, indicatorEReal_of_notMem hU', zero_add, EReal.top_add_coe]
      exact le_top

/-- Piecewise Frobenius norm identity splitting `\|U - \mathrm{clamp}_{[a,b]}(W)\|_{\mathrm{F}}^2`
into the middle (`a \le W_{ik} \le b`), lower (`W_{ik} < a`), and upper (`b < W_{ik}`) regions. -/
theorem frobeniusNormSq_sub_map_clampReal {a b : ℝ} (hab : a ≤ b) (U W : Matrix m r ℝ) :
    frobeniusNormSq (U - W.map (clampReal a b)) =
      (∑ i, ∑ k, if a ≤ W i k ∧ W i k ≤ b then (U i k - W i k) ^ 2 else 0) +
        (∑ i, ∑ k, if W i k < a then (U i k - a) ^ 2 else 0) +
        (∑ i, ∑ k, if b < W i k then (U i k - b) ^ 2 else 0) := by
  rw [frobeniusNormSq_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases lt_or_ge (W i k) a with hlt | hge
  · have hnotmid : ¬ (a ≤ W i k ∧ W i k ≤ b) := fun h ↦ hlt.not_ge h.1
    simp [hlt, hnotmid, (hlt.trans_le hab).not_gt, clampReal_of_lt hlt]
  · rcases le_or_gt (W i k) b with hle | hgt
    · have hmid : a ≤ W i k ∧ W i k ≤ b := ⟨hge, hle⟩
      simp [hmid, hge.not_gt, hle.not_gt]
    · have hnotmid : ¬ (a ≤ W i k ∧ W i k ≤ b) := fun h ↦ hgt.not_ge h.2
      simp [hnotmid, hge.not_gt, hgt, clampReal_of_gt hab hgt]

/-- Entrywise `round` minimizes `U ↦ \|U - W\|_{\mathrm{F}}^2` over all integer matrices. -/
theorem round_map_minimizes_frobeniusNormSq (W : Matrix m r ℝ) (U : Matrix m r ℤ) :
    frobeniusNormSq (intMatToReal (W.map round) - W) ≤ frobeniusNormSq (intMatToReal U - W) := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  simp only [Matrix.sub_apply, intMatToReal_apply, Matrix.map_apply]
  have hr : |(round (W i k) : ℝ) - W i k| ≤ |(U i k : ℝ) - W i k| := by
    simpa [abs_sub_comm] using round_le (W i k) (U i k)
  rw [← sq_abs, ← sq_abs ((U i k : ℝ) - W i k)]
  exact pow_le_pow_left₀ (abs_nonneg _) hr 2

/-- `quantizeMat α β W` minimizes `U ↦ \|U - \mathrm{clamp}_{[\alpha,\beta]}(W)\|_{\mathrm{F}}^2`
over all unconstrained integer matrices `U : Matrix m r ℤ`. -/
theorem quantizeMat_minimizes_frobeniusNormSq_clampReal (α β : ℤ) (W : Matrix m r ℝ)
    (U : Matrix m r ℤ) :
    frobeniusNormSq (intMatToReal (quantizeMat α β W) - W.map (clampReal (α : ℝ) (β : ℝ))) ≤
      frobeniusNormSq (intMatToReal U - W.map (clampReal (α : ℝ) (β : ℝ))) := by
  rw [quantizeMat_eq_map_round_map_clampReal]
  exact round_map_minimizes_frobeniusNormSq (W.map (clampReal (α : ℝ) (β : ℝ))) U

/-- `quantizeMat α β W` minimizes `U ↦ \|U - W\|_{\mathrm{F}}^2` over feasible integer factors. -/
theorem quantizeMat_minimizes_frobeniusNormSq {α β : ℤ} (hαβ : α ≤ β) (W : Matrix m r ℝ)
    {U : Matrix m r ℤ} (hU : IsFeasibleFactor α β U) :
    frobeniusNormSq (intMatToReal (quantizeMat α β W) - W) ≤
      frobeniusNormSq (intMatToReal U - W) := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  simp only [Matrix.sub_apply, intMatToReal_apply, quantizeMat_apply]
  simpa [sub_sq_comm] using sq_sub_quantize_le hαβ (W i k) (hU i k)

/-- Proximal implementation lemma: for `0 < γ` and `α ≤ β`, `intMatToReal (quantizeMat α β W)`
belongs to `proxSet (quantizedFactorIndicator α β) γ W`. -/
theorem quantizeMat_mem_proxSet {α β : ℤ} {γ : ℝ} (hγ : 0 < γ) (hαβ : α ≤ β)
    (W : Matrix m r ℝ) :
    intMatToReal (quantizeMat α β W) ∈ proxSet (quantizedFactorIndicator α β) γ W := by
  have hfun : quantizedFactorIndicator α β =
      indicatorEReal (intMatToReal '' {U : Matrix m r ℤ | IsFeasibleFactor α β U}) := by
    ext U; exact quantizedFactorIndicator_eq_indicatorEReal α β U
  have hmem : intMatToReal (quantizeMat α β W) ∈
      intMatToReal '' {U : Matrix m r ℤ | IsFeasibleFactor α β U} :=
    ⟨quantizeMat α β W, quantizeMat_isFeasibleFactor hαβ W, rfl⟩
  rw [hfun, mem_proxSet_indicatorEReal_iff ⟨_, hmem⟩ hγ]
  exact ⟨hmem, fun _ ⟨_, hU, hEq⟩ ↦ hEq ▸ quantizeMat_minimizes_frobeniusNormSq hαβ W hU⟩

end FiniteMatrixProx

end ProximalImplementation

section BCDMonotonicity

/-- Feasibility of `updateUCol α β X U V k` when `α ≤ β`. -/
theorem updateUCol_mem_quantizedInterval {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {α β : ℤ} (hαβ : α ≤ β) (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ)
    (k : r) (i : m) : updateUCol α β X U V k i ∈ quantizedInterval α β := by
  rw [updateUCol_def, quantizeVec_apply]; exact quantize_mem_quantizedInterval hαβ _

/-- Feasibility of `updateVCol α β X U V k` when `α ≤ β`. -/
theorem updateVCol_mem_quantizedInterval {m n r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {α β : ℤ} (hαβ : α ≤ β) (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ)
    (k : r) (j : n) : updateVCol α β X U V k j ∈ quantizedInterval α β := by
  rw [updateVCol_def, quantizeVec_apply]; exact quantize_mem_quantizedInterval hαβ _

/-- Updating a column of a feasible factor matrix with a feasible vector preserves feasibility. -/
theorem updateCol_isFeasibleFactor {m r : Type*} [DecidableEq r] {α β : ℤ} {U : Matrix m r ℤ}
    (hU : IsFeasibleFactor α β U) (k : r) {u : m → ℤ}
    (hu : ∀ i, u i ∈ quantizedInterval α β) : IsFeasibleFactor α β (updateCol U k u) :=
  fun i s ↦ by
    by_cases hsk : s = k
    · subst hsk; simpa using hu i
    · rw [updateCol_of_ne U hsk]; exact hU i s

section SubproblemOptimality

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r] {α β : ℤ}

/-- Global optimality of `updateUCol` for the `U`-column subproblem. -/
theorem updateUCol_isGlobalMin (hαβ : α ≤ β) (X : Matrix m n ℝ) (U : Matrix m r ℤ)
    (V : Matrix n r ℤ) (k : r) {u : m → ℤ} (hu : ∀ i, u i ∈ quantizedInterval α β) :
    frobeniusNormSq (residualMat X U V k -
        rankOneOuter (intVecToReal (updateUCol α β X U V k)) (fun j ↦ (V j k : ℝ))) ≤
      frobeniusNormSq
        (residualMat X U V k - rankOneOuter (intVecToReal u) (fun j ↦ (V j k : ℝ))) := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.sub_apply, rankOneOuter_apply, intVecToReal_apply, updateUCol_def,
    quantizeVec_apply]
  exact sum_sq_sub_quantize_le hαβ (fun j ↦ residualMat X U V k i j) (fun j ↦ (V j k : ℝ)) (hu i)

/-- Global optimality of `updateVCol` for the `V`-column subproblem. -/
theorem updateVCol_isGlobalMin (hαβ : α ≤ β) (X : Matrix m n ℝ) (U : Matrix m r ℤ)
    (V : Matrix n r ℤ) (k : r) {v : n → ℤ} (hv : ∀ j, v j ∈ quantizedInterval α β) :
    frobeniusNormSq (residualMat X U V k -
        rankOneOuter (fun i ↦ (U i k : ℝ)) (intVecToReal (updateVCol α β X U V k))) ≤
      frobeniusNormSq
        (residualMat X U V k - rankOneOuter (fun i ↦ (U i k : ℝ)) (intVecToReal v)) := by
  rw [← frobeniusNormSq_transpose,
    ← frobeniusNormSq_transpose
      (residualMat X U V k - rankOneOuter (fun i ↦ (U i k : ℝ)) (intVecToReal v)),
    frobeniusNormSq_def, frobeniusNormSq_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.sub_apply, rankOneOuter_apply, intVecToReal_apply,
    updateVCol_def, quantizeVec_apply]
  simpa [mul_comm] using
    sum_sq_sub_quantize_le hαβ (fun i ↦ residualMat X U V k i j) (fun i ↦ (U i k : ℝ)) (hv j)

/-- Updating column `k` of a feasible factor `U` via `updateUCol` does not increase `qmfObj`. -/
theorem qmfObj_updateCol_updateUCol_le (hαβ : α ≤ β) (X : Matrix m n ℝ)
    {U : Matrix m r ℤ} (hU : IsFeasibleFactor α β U) (V : Matrix n r ℤ) (k : r) :
    qmfObj X (updateCol U k (updateUCol α β X U V k)) V ≤ qmfObj X U V := by
  rw [qmfObj_def, qmfObj_def, sub_mul_transpose_eq_residualMat_sub X _ V k,
    sub_mul_transpose_eq_residualMat_sub X U V k, residualMat_updateCol_left]
  have hcol : (fun i ↦ (updateCol U k (updateUCol α β X U V k) i k : ℝ)) =
      intVecToReal (updateUCol α β X U V k) := by ext i; simp
  rw [hcol]; exact updateUCol_isGlobalMin hαβ X U V k (fun i ↦ hU i k)

/-- Updating column `k` of a feasible factor `V` via `updateVCol` does not increase `qmfObj`. -/
theorem qmfObj_updateCol_updateVCol_le (hαβ : α ≤ β) (X : Matrix m n ℝ)
    (U : Matrix m r ℤ) {V : Matrix n r ℤ} (hV : IsFeasibleFactor α β V) (k : r) :
    qmfObj X U (updateCol V k (updateVCol α β X U V k)) ≤ qmfObj X U V := by
  rw [qmfObj_def, qmfObj_def, sub_mul_transpose_eq_residualMat_sub X U _ k,
    sub_mul_transpose_eq_residualMat_sub X U V k, residualMat_updateCol_right]
  have hcol : (fun j ↦ (updateCol V k (updateVCol α β X U V k) j k : ℝ)) =
      intVecToReal (updateVCol α β X U V k) := by ext j; simp
  rw [hcol]; exact updateVCol_isGlobalMin hαβ X U V k (fun j ↦ hV j k)

end SubproblemOptimality

section CyclicSweepsAndIterations

private theorem foldl_updateCol_mem_of_mem_or {d : Type*} {R : ℕ} {α β : ℤ}
    (f : Matrix d (Fin R) ℤ → Fin R → d → ℤ) (hf : ∀ M r i, f M r i ∈ quantizedInterval α β) :
    ∀ (l : List (Fin R)) (M : Matrix d (Fin R) ℤ) (s : Fin R),
      (s ∈ l ∨ ∀ i, M i s ∈ quantizedInterval α β) →
      ∀ i, (l.foldl (fun Mcur r ↦ updateCol Mcur r (f Mcur r)) M) i s ∈ quantizedInterval α β
  | [], _, _, hs, i => (hs.resolve_left List.not_mem_nil) i
  | r :: rs, M, s, hs, i => by
      refine foldl_updateCol_mem_of_mem_or f hf rs (updateCol M r (f M r)) s ?_ i
      by_cases hsr : s = r
      · subst hsr; exact Or.inr fun i' ↦ by simpa using hf M s i'
      · exact hs.imp (fun h ↦ (List.mem_cons.1 h).resolve_left hsr)
          fun h i' ↦ by simpa [updateCol_of_ne M hsr] using h i'

private theorem foldl_noninc_of_step {S τ : Type*} (P : S → Prop) (g : S → ℝ) (step : S → τ → S)
    (hstep : ∀ x a, P x → P (step x a) ∧ g (step x a) ≤ g x) :
    ∀ (l : List τ) {x : S}, P x → g (l.foldl step x) ≤ g x
  | [], _, _ => le_rfl
  | a :: as, x, hx =>
      let ⟨hx', hle⟩ := hstep x a hx
      (foldl_noninc_of_step P g step hstep as hx').trans hle

variable {M N R : ℕ} {α β : ℤ}

/-- A full `U`-sweep produces a feasible factor matrix for any starting `U` when `α ≤ β`. -/
theorem bcdUSweep_isFeasibleFactor (hαβ : α ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix (Fin M) (Fin R) ℤ) (V : Matrix (Fin N) (Fin R) ℤ) :
    IsFeasibleFactor α β (bcdUSweep α β X U V) := fun i s ↦
  foldl_updateCol_mem_of_mem_or (fun Ucur r ↦ updateUCol α β X Ucur V r)
    (fun Ucur r ↦ updateUCol_mem_quantizedInterval hαβ X Ucur V r)
    (List.finRange R) U s (Or.inl (List.mem_finRange s)) i

/-- A full `V`-sweep produces a feasible factor matrix for any starting `V` when `α ≤ β`. -/
theorem bcdVSweep_isFeasibleFactor (hαβ : α ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix (Fin M) (Fin R) ℤ) (V : Matrix (Fin N) (Fin R) ℤ) :
    IsFeasibleFactor α β (bcdVSweep α β X U V) := fun j s ↦
  foldl_updateCol_mem_of_mem_or (fun Vcur r ↦ updateVCol α β X U Vcur r)
    (fun Vcur r ↦ updateVCol_mem_quantizedInterval hαβ X U Vcur r)
    (List.finRange R) V s (Or.inl (List.mem_finRange s)) j

/-- One complete BCD iteration `bcdStep` always outputs feasible factors when `α ≤ β`. -/
theorem bcdStep_isFeasibleFactor (hαβ : α ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    (UV : Matrix (Fin M) (Fin R) ℤ × Matrix (Fin N) (Fin R) ℤ) :
    IsFeasibleFactor α β (bcdStep α β X UV).1 ∧ IsFeasibleFactor α β (bcdStep α β X UV).2 :=
  ⟨bcdUSweep_isFeasibleFactor hαβ X UV.1 UV.2, bcdVSweep_isFeasibleFactor hαβ X _ UV.2⟩

/-- Sequential sweep `bcdUSweep` over all columns of a feasible `U` does not increase `qmfObj`. -/
theorem qmfObj_bcdUSweep_le (hαβ : α ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    {U : Matrix (Fin M) (Fin R) ℤ} (hU : IsFeasibleFactor α β U)
    (V : Matrix (Fin N) (Fin R) ℤ) : qmfObj X (bcdUSweep α β X U V) V ≤ qmfObj X U V :=
  foldl_noninc_of_step (IsFeasibleFactor α β) (fun Ucur ↦ qmfObj X Ucur V)
    (fun Ucur r ↦ updateCol Ucur r (updateUCol α β X Ucur V r))
    (fun Ucur r hUcur ↦ ⟨updateCol_isFeasibleFactor hUcur r
      (updateUCol_mem_quantizedInterval hαβ X Ucur V r),
      qmfObj_updateCol_updateUCol_le hαβ X hUcur V r⟩) (List.finRange R) hU

/-- Sequential sweep `bcdVSweep` over all columns of a feasible `V` does not increase `qmfObj`. -/
theorem qmfObj_bcdVSweep_le (hαβ : α ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix (Fin M) (Fin R) ℤ) {V : Matrix (Fin N) (Fin R) ℤ}
    (hV : IsFeasibleFactor α β V) : qmfObj X U (bcdVSweep α β X U V) ≤ qmfObj X U V :=
  foldl_noninc_of_step (IsFeasibleFactor α β) (fun Vcur ↦ qmfObj X U Vcur)
    (fun Vcur r ↦ updateCol Vcur r (updateVCol α β X U Vcur r))
    (fun Vcur r hVcur ↦ ⟨updateCol_isFeasibleFactor hVcur r
      (updateVCol_mem_quantizedInterval hαβ X U Vcur r),
      qmfObj_updateCol_updateVCol_le hαβ X U hVcur r⟩) (List.finRange R) hV

/-- One complete BCD iteration `bcdStep` from feasible factors does not increase `qmfObj`. -/
theorem qmfObj_bcdStep_le (hαβ : α ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    {UV : Matrix (Fin M) (Fin R) ℤ × Matrix (Fin N) (Fin R) ℤ}
    (hU : IsFeasibleFactor α β UV.1) (hV : IsFeasibleFactor α β UV.2) :
    qmfObj X (bcdStep α β X UV).1 (bcdStep α β X UV).2 ≤ qmfObj X UV.1 UV.2 :=
  (qmfObj_bcdVSweep_le hαβ X (bcdUSweep α β X UV.1 UV.2) hV).trans
    (qmfObj_bcdUSweep_le hαβ X hU UV.2)

/-- Every BCD iterate `bcdIter α β X U0 V0 k` for `1 ≤ k` consists of feasible factor matrices. -/
theorem bcdIter_isFeasibleFactor_of_one_le (hαβ : α ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    (U0 : Matrix (Fin M) (Fin R) ℤ) (V0 : Matrix (Fin N) (Fin R) ℤ) {k : ℕ} (hk : 1 ≤ k) :
    IsFeasibleFactor α β (bcdIter α β X U0 V0 k).1 ∧
      IsFeasibleFactor α β (bcdIter α β X U0 V0 k).2 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [bcdIter_succ]; exact bcdStep_isFeasibleFactor hαβ X _

/-- Feasibility of all BCD iterates `bcdIter α β X U0 V0 k` from feasible `(U0, V0)`. -/
theorem bcdIter_isFeasibleFactor (hαβ : α ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    {U0 : Matrix (Fin M) (Fin R) ℤ} {V0 : Matrix (Fin N) (Fin R) ℤ}
    (hU0 : IsFeasibleFactor α β U0) (hV0 : IsFeasibleFactor α β V0) (k : ℕ) :
    IsFeasibleFactor α β (bcdIter α β X U0 V0 k).1 ∧
      IsFeasibleFactor α β (bcdIter α β X U0 V0 k).2 := by
  rcases k with _ | k
  · exact ⟨hU0, hV0⟩
  · exact bcdIter_isFeasibleFactor_of_one_le hαβ X U0 V0 (Nat.succ_pos k)

/-- Monotonic nonincrease of `qmfObj` across BCD iterations from feasible `(U0, V0)`. -/
theorem qmfObj_bcdIter_antitone (hαβ : α ≤ β) (X : Matrix (Fin M) (Fin N) ℝ)
    {U0 : Matrix (Fin M) (Fin R) ℤ} {V0 : Matrix (Fin N) (Fin R) ℤ}
    (hU0 : IsFeasibleFactor α β U0) (hV0 : IsFeasibleFactor α β V0) :
    Antitone (fun k ↦ qmfObj X (bcdIter α β X U0 V0 k).1 (bcdIter α β X U0 V0 k).2) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [bcdIter_succ]
  obtain ⟨hUk, hVk⟩ := bcdIter_isFeasibleFactor hαβ X hU0 hV0 k
  exact qmfObj_bcdStep_le hαβ X hUk hVk

end CyclicSweepsAndIterations

end BCDMonotonicity

end Papers.arxiv_2408_12691
