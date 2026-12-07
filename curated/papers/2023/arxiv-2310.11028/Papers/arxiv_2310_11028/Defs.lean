module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Varun Srivastava, Mert
   Pilanci, "Matrix Compression via Randomized Low Rank and Low Precision Factorization",
   arXiv:2310.11028 (v1), https://arxiv.org/abs/2310.11028. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Quantizer, Spectral, and Factorization Definitions (`arXiv:2310.11028v1`)

Core matrix parameters on canonical `Matrix.entryMaxNorm`, `Matrix.rankCondNumber`, and
`ProbabilityTheory.unitUniformMeasure`, uniformly dithered and clipped scalar/vector/matrix
quantizers, scalar quantization-error moments, scaled Gaussian sketch laws, truncated SVD factor
matrices, and randomized/deterministic LPLR factorizations under standard Lean axioms.

## Source correspondence

- `\label{app:notations}`, `\label{asm:bounded-row-norm}` (`arXiv:2310.11028v1`):
  `HasBoundedRowNorms`, `truncCondNumber`, `sketchAspectRatio`, `oversamplingRatio` (together with
  canonical `Matrix.entryMaxNorm` and `Matrix.rankCondNumber`).
- `\label{eq:uniform-dithered-quantizer}`,
  `\label{lem:uniformly-dithered-scalar-quantizer-mean-variance}` (`arXiv:2310.11028v1`):
  `ditheredScalarQuant`, `integral_ditheredScalarQuant`, `integral_ditheredScalarQuant_sub_self`,
  `integral_ditheredScalarQuant_sub_sq_le`, `variance_ditheredScalarQuant_sub_le`,
  `integral_ditheredScalarQuant_zero_sq`.
- `\label{algo:lplr-gaussian-pseudocode}`,
  `\label{algo:lplr-svd-pseudocode}` (`arXiv:2310.11028v1`): `lplrFactorization`,
  `directSvdQuantFactorization`, `lplrSvdFactorization`.
-/

public section

namespace Papers.arxiv_2310_11028

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius

/-! ### 1. Bounded row norms, spectral parameters, and quantizer resolution -/

private lemma frobenius_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-- Bounded Euclidean row-norm hypothesis: `0 < R` and every row has `ℓ²` norm at most `R`. -/
def HasBoundedRowNorms {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (R : ℝ) : Prop :=
  0 < R ∧ ∀ i : Fin n, ‖(WithLp.toLp 2 (A.row i) : EuclideanSpace ℝ (Fin d))‖ ≤ R
theorem hasBoundedRowNorms_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (R : ℝ) :
    HasBoundedRowNorms A R ↔
      0 < R ∧ ∀ i : Fin n, ‖(WithLp.toLp 2 (A.row i) : EuclideanSpace ℝ (Fin d))‖ ≤ R := by rfl
@[simp] theorem hasBoundedRowNorms_iff {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R : ℝ} :
    HasBoundedRowNorms A R ↔
      0 < R ∧ ∀ i : Fin n, ‖(WithLp.toLp 2 (A.row i) : EuclideanSpace ℝ (Fin d))‖ ≤ R := by rfl
/-- Positivity of the row-norm bound `R`. -/
theorem HasBoundedRowNorms.pos {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R : ℝ}
    (h : HasBoundedRowNorms A R) : 0 < R := h.1
/-- Entrywise magnitude bound `|A i j| ≤ R` deduced from `HasBoundedRowNorms A R`. -/
theorem HasBoundedRowNorms.abs_apply_le {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R : ℝ}
    (h : HasBoundedRowNorms A R) (i : Fin n) (j : Fin d) : |A i j| ≤ R := by
  simpa only [WithLp.ofLp_toLp, Matrix.row_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (WithLp.toLp 2 (A.row i) : EuclideanSpace ℝ (Fin d)) j).trans (h.2 i)
/-- Canonical entrywise max-norm bound `A.entryMaxNorm ≤ R` deduced from `HasBoundedRowNorms A R`.
-/
theorem HasBoundedRowNorms.entryMaxNorm_le {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R : ℝ}
    (h : HasBoundedRowNorms A R) : A.entryMaxNorm ≤ R :=
  (Matrix.entryMaxNorm_le_iff A).mpr ⟨h.1.le, h.abs_apply_le⟩
/-- Squared Frobenius norm bound `‖A‖_F² ≤ n * R²` deduced from `HasBoundedRowNorms A R`. -/
theorem HasBoundedRowNorms.frobenius_sq_le {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R : ℝ}
    (h : HasBoundedRowNorms A R) : ‖A‖ ^ 2 ≤ (n : ℝ) * R ^ 2 := by
  rw [frobenius_sq_eq_sum_sq]
  exact (Finset.sum_le_sum fun i _ ↦ by
    simpa [EuclideanSpace.norm_sq_eq, Matrix.row_apply, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (h.2 i) 2).trans_eq (by simp)

/-- Condition number `κ(A_k) = σ_1(A) / σ_k(A)` for 1-indexed target rank `k ≥ 1`. -/
noncomputable def truncCondNumber {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖ / A.toEuclideanLin.singularValues (k - 1)
theorem truncCondNumber_def {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : truncCondNumber A k =
    ‖A.toEuclideanLin.toContinuousLinearMap‖ / A.toEuclideanLin.singularValues (k - 1) := by rfl
/-- Sketch aspect ratio `γ = d / m`. -/
noncomputable def sketchAspectRatio (d m : ℕ) : ℝ := (d : ℝ) / (m : ℝ)
theorem sketchAspectRatio_def (d m : ℕ) : sketchAspectRatio d m = (d : ℝ) / (m : ℝ) := by rfl
/-- Target-rank oversampling ratio `δ = k / (m - k - 1)`. -/
noncomputable def oversamplingRatio (k m : ℕ) : ℝ := (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1)
theorem oversamplingRatio_def (k m : ℕ) :
    oversamplingRatio k m = (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1) := by rfl

/-! ### 2. Uniformly dithered scalar, vector, and matrix quantizers -/

/-- Uniform scalar quantizer resolution `Δ = 2 R / (2 ^ B - 1)`. -/
noncomputable def quantStep (R : ℝ) (B : ℕ) : ℝ := 2 * R / ((2 : ℝ) ^ B - 1)
theorem quantStep_def (R : ℝ) (B : ℕ) : quantStep R B = 2 * R / ((2 : ℝ) ^ B - 1) := by rfl
/-- Positivity of `2 ^ B - 1` whenever the bit budget satisfies `1 ≤ B`. -/
theorem two_pow_sub_one_pos {B : ℕ} (hB : 1 ≤ B) : 0 < (2 : ℝ) ^ B - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ B := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hB
  linarith
/-- Positivity of `quantStep R B` when `0 < R` and `1 ≤ B`. -/
theorem quantStep_pos {R : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B) : 0 < quantStep R B :=
  div_pos (by linarith) (two_pow_sub_one_pos hB)
/-- Algebraic identity `quantStep R B ^ 2 / 4 = R ^ 2 / (2 ^ B - 1) ^ 2`. -/
theorem quantStep_sq_div_four (R : ℝ) (B : ℕ) :
    quantStep R B ^ 2 / 4 = R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 := by
  rw [quantStep_def, div_pow, mul_pow]; ring

/-- The `0`-indexed quantization grid point `q_j = -R + j * Δ` (`0 ≤ j < 2 ^ B`). -/
noncomputable def quantGridPoint (R : ℝ) (B : ℕ) (j : ℕ) : ℝ := -R + (j : ℝ) * quantStep R B
theorem quantGridPoint_def (R : ℝ) (B : ℕ) (j : ℕ) :
    quantGridPoint R B j = -R + (j : ℝ) * quantStep R B := by rfl
/-- Zero grid point `quantGridPoint R B 0 = -R`. -/
@[simp] theorem quantGridPoint_zero (R : ℝ) (B : ℕ) : quantGridPoint R B 0 = -R := by
  simp [quantGridPoint_def]
/-- One-step shift `quantGridPoint R B (j + 1) = quantGridPoint R B j + quantStep R B`. -/
theorem quantGridPoint_succ (R : ℝ) (B : ℕ) (j : ℕ) :
    quantGridPoint R B (j + 1) = quantGridPoint R B j + quantStep R B := by
  rw [quantGridPoint_def, quantGridPoint_def, Nat.cast_add, Nat.cast_one]; ring

/-- Product uniform dither measure on `Fin m → ℝ`. -/
noncomputable def vectorDitherMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ unitUniformMeasure
theorem vectorDitherMeasure_def (m : ℕ) :
    vectorDitherMeasure m = Measure.pi fun _ : Fin m ↦ unitUniformMeasure := by rfl
/-- `vectorDitherMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureVectorDitherMeasure (m : ℕ) :
    IsProbabilityMeasure (vectorDitherMeasure m) := by rw [vectorDitherMeasure_def]; infer_instance
/-- Product uniform dither measure on `Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def matrixDitherMeasure (n m : ℕ) : Measure (Matrix (Fin n) (Fin m) ℝ) :=
  (Measure.pi fun _ : Fin n × Fin m ↦ unitUniformMeasure).map
    (fun f : Fin n × Fin m → ℝ ↦ Matrix.of fun i j ↦ f (i, j))
theorem matrixDitherMeasure_def (n m : ℕ) :
    matrixDitherMeasure n m = (Measure.pi fun _ : Fin n × Fin m ↦ unitUniformMeasure).map
      (fun f : Fin n × Fin m → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) := by rfl
/-- `matrixDitherMeasure n m` is a probability measure. -/
instance instIsProbabilityMeasureMatrixDitherMeasure (n m : ℕ) :
    IsProbabilityMeasure (matrixDitherMeasure n m) := by
  rw [matrixDitherMeasure_def]; infer_instance

private def matrixEntryMeasurableEquiv (n m : ℕ) :
    (Fin n × Fin m → ℝ) ≃ᵐ Matrix (Fin n) (Fin m) ℝ :=
  ⟨⟨fun f ↦ Matrix.of fun i j ↦ f (i, j), fun M p ↦ M p.1 p.2,
    fun f ↦ by ext ⟨i, j⟩; rfl, fun M ↦ by ext i j; rfl⟩,
    by change Measurable fun f : Fin n × Fin m → ℝ ↦ Matrix.of fun i j ↦ f (i, j); fun_prop,
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply⟩
private lemma measurePreserving_entry_matrixDitherMeasure (n m : ℕ) :
    MeasurePreserving (fun U : Matrix (Fin n) (Fin m) ℝ ↦ fun p : Fin n × Fin m ↦ U p.1 p.2)
      (matrixDitherMeasure n m) (Measure.pi fun _ : Fin n × Fin m ↦ unitUniformMeasure) :=
  MeasurePreserving.symm (matrixEntryMeasurableEquiv n m)
    ⟨(matrixEntryMeasurableEquiv n m).measurable, rfl⟩

/-- Entrywise marginal distribution of `matrixDitherMeasure n m` equals `unitUniformMeasure`. -/
theorem map_apply_matrixDitherMeasure {n m : ℕ} (i : Fin n) (j : Fin m) :
    (matrixDitherMeasure n m).map (fun U ↦ U i j) = unitUniformMeasure := by
  simpa [Function.comp_def] using ((MeasureTheory.measurePreserving_eval
    (fun _ : Fin n × Fin m ↦ unitUniformMeasure) (i, j)).comp
    (measurePreserving_entry_matrixDitherMeasure n m)).map_eq

/-- Mutual independence of the matrix entries under `matrixDitherMeasure n m`. -/
theorem iIndepFun_apply_matrixDitherMeasure (n m : ℕ) :
    iIndepFun (fun p : Fin n × Fin m ↦ fun U : Matrix (Fin n) (Fin m) ℝ ↦ U p.1 p.2)
      (matrixDitherMeasure n m) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ Matrix.measurable_apply.aemeasurable,
    (measurePreserving_entry_matrixDitherMeasure n m).map_eq]
  simp_rw [map_apply_matrixDitherMeasure]
/-- Transpose invariance of `matrixDitherMeasure`. -/
@[simp] theorem map_transpose_matrixDitherMeasure (n m : ℕ) :
    (matrixDitherMeasure n m).map Matrix.transpose = matrixDitherMeasure m n := by
  have htr : Measurable (Matrix.transpose : Matrix (Fin n) (Fin m) ℝ → _) := by
    rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply
  have hsw := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin m × Fin n ↦ unitUniformMeasure) (Equiv.prodComm (Fin n) (Fin m))
  change Measure.map Matrix.transpose (Measure.map (matrixEntryMeasurableEquiv n m) _) =
    Measure.map (matrixEntryMeasurableEquiv m n) _
  rw [Measure.map_map htr (matrixEntryMeasurableEquiv n m).measurable, ← hsw.map_eq,
    Measure.map_map (matrixEntryMeasurableEquiv m n).measurable (MeasurableEquiv.measurable _)]
  congr 1

/-- Uniformly dithered scalar quantizer `Q_{R, B}(x; u)`. -/
noncomputable def ditheredScalarQuant (R : ℝ) (B : ℕ) (x u : ℝ) : ℝ :=
  let Δ := quantStep R B
  let q := quantGridPoint R B (min ⌊(x + R) / Δ⌋₊ (2 ^ B - 2))
  if u < (x - q) / Δ then q + Δ else q
theorem ditheredScalarQuant_def (R : ℝ) (B : ℕ) (x u : ℝ) : ditheredScalarQuant R B x u =
    let Δ := quantStep R B; let q := quantGridPoint R B (min ⌊(x + R) / Δ⌋₊ (2 ^ B - 2))
    if u < (x - q) / Δ then q + Δ else q := by rfl
/-- Joint measurability of `ditheredScalarQuant R B` in `(x, u)`. -/
@[fun_prop] theorem measurable_ditheredScalarQuant (R : ℝ) (B : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ ditheredScalarQuant R B p.1 p.2 := by
  let Δ := quantStep R B
  have hj : Measurable fun p : ℝ × ℝ ↦ min ⌊(p.1 + R) / Δ⌋₊ (2 ^ B - 2) :=
    (measurable_from_nat (f := fun k : ℕ ↦ min k (2 ^ B - 2))).comp
      (Nat.measurable_floor.comp ((measurable_fst.add_const R).div_const Δ))
  have hq := (measurable_from_nat : Measurable (quantGridPoint R B)).comp hj
  exact Measurable.ite (measurableSet_lt measurable_snd ((measurable_fst.sub hq).div_const Δ))
    (hq.add_const Δ) hq
/-- Measurability of `ditheredScalarQuant R B x` in the dither scalar `u`. -/
@[fun_prop] theorem measurable_ditheredScalarQuant_right (R : ℝ) (B : ℕ) (x : ℝ) :
    Measurable (ditheredScalarQuant R B x) :=
  (measurable_ditheredScalarQuant R B).comp ((measurable_const (a := x)).prodMk measurable_id)

private lemma ditheredScalarQuant_bracket {R x : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) :
    -R ≤ quantGridPoint R B (min ⌊(x + R) / quantStep R B⌋₊ (2 ^ B - 2)) ∧
      quantGridPoint R B (min ⌊(x + R) / quantStep R B⌋₊ (2 ^ B - 2)) ≤ x ∧
      x ≤ quantGridPoint R B (min ⌊(x + R) / quantStep R B⌋₊ (2 ^ B - 2)) + quantStep R B ∧
      quantGridPoint R B (min ⌊(x + R) / quantStep R B⌋₊ (2 ^ B - 2)) + quantStep R B ≤ R := by
  have hΔ := quantStep_pos hR hB; obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have hpow : 2 ≤ 2 ^ B := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hB
  set j := min ⌊(x + R) / quantStep R B⌋₊ (2 ^ B - 2)
  have hlt : j + 1 < 2 ^ B := by have := min_le_right ⌊(x + R) / quantStep R B⌋₊ (2 ^ B - 2); omega
  have hj1 : ((j : ℝ) + 1) * quantStep R B ≤ 2 * R := by
    have hc : (j : ℝ) + 1 ≤ (2 : ℝ) ^ B - 1 := by
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ B - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_sub_one_of_lt hlt
      simpa [Nat.cast_sub (by omega : 1 ≤ 2 ^ B)] using h1
    exact (mul_le_mul_of_nonneg_right hc hΔ.le).trans_eq
      (mul_div_cancel₀ _ (two_pow_sub_one_pos hB).ne')
  refine ⟨by rw [quantGridPoint_def]; nlinarith [Nat.cast_nonneg (α := ℝ) j], ?_, ?_,
    by rw [quantGridPoint_def]; linarith⟩
  · have hjle : (j : ℝ) ≤ (x + R) / quantStep R B :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (div_nonneg (by linarith) hΔ.le))
    have hmul := (le_div_iff₀ hΔ).mp hjle; rw [quantGridPoint_def]; linarith
  · by_cases hcase : ⌊(x + R) / quantStep R B⌋₊ ≤ 2 ^ B - 2
    · have hmul := (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one ((x + R) / quantStep R B))
      rw [quantGridPoint_def, show j = _ from min_eq_left hcase]; linarith
    · have hc : ((2 ^ B - 2 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ B - 1 := by
        have h1 : ((2 ^ B - 2 : ℕ) : ℝ) + 1 = ((2 ^ B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        simpa [Nat.cast_sub (by omega : 1 ≤ 2 ^ B)] using h1
      have hmul : (((2 ^ B - 2 : ℕ) : ℝ) + 1) * quantStep R B = 2 * R := by
        rw [hc, quantStep_def, mul_div_cancel₀ _ (two_pow_sub_one_pos hB).ne']
      rw [quantGridPoint_def, show j = _ from min_eq_right (le_of_not_ge hcase)]; linarith

/-- Range enclosure `Q_{R, B}(x; u) ∈ [-R, R]` and pointwise error bound `|Q_{R, B}(x; u) - x| ≤ Δ`
when `|x| ≤ R`, `0 < R`, and `1 ≤ B`. -/
theorem ditheredScalarQuant_mem_Icc_and_abs_sub_le {R x u : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) : ditheredScalarQuant R B x u ∈ Set.Icc (-R) R ∧
      |ditheredScalarQuant R B x u - x| ≤ quantStep R B := by
  obtain ⟨hq_lo, hqx, hxqΔ, hqΔ_hi⟩ := ditheredScalarQuant_bracket hR hB hx
  set Δ := quantStep R B; set q := quantGridPoint R B (min ⌊(x + R) / Δ⌋₊ (2 ^ B - 2))
  change (if u < (x - q) / Δ then q + Δ else q) ∈ Set.Icc (-R) R ∧
    |(if u < (x - q) / Δ then q + Δ else q) - x| ≤ Δ
  split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma integral_ite_lt_unitUniformMeasure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (a b : ℝ) :
    ∫ u, (if u < r then a else b) ∂unitUniformMeasure = r * a + (1 - r) * b := by
  have hfun : (fun u : ℝ ↦ if u < r then a else b) =
      fun u : ℝ ↦ b + (Set.Iio r).indicator (fun _ ↦ a - b) u := by
    ext u; by_cases h : u < r <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  rw [hfun, integral_add (integrable_const b)
    ((integrable_const (a - b)).indicator measurableSet_Iio),
    integral_const, integral_indicator_const _ measurableSet_Iio]
  have hset : Set.Iio r ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) r := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hr1⟩⟩
  rw [probReal_univ, Measure.real, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Iio,
    hset, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hr0, smul_eq_mul, smul_eq_mul]; ring

/-- Unbiasedness `𝔼[Q_{R, B}(x)] = x` of the uniformly dithered scalar quantizer when `|x| ≤ R`,
`0 < R`, and `1 ≤ B`. -/
theorem integral_ditheredScalarQuant {R x : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B) (hx : |x| ≤ R) :
    ∫ u, ditheredScalarQuant R B x u ∂unitUniformMeasure = x := by
  obtain ⟨_, hqx, hxqΔ, _⟩ := ditheredScalarQuant_bracket hR hB hx
  set Δ := quantStep R B; have hΔ := quantStep_pos hR hB
  set q := quantGridPoint R B (min ⌊(x + R) / Δ⌋₊ (2 ^ B - 2)); set r := (x - q) / Δ
  change ∫ u, (if u < r then q + Δ else q) ∂unitUniformMeasure = x
  rw [integral_ite_lt_unitUniformMeasure (div_nonneg (by linarith) hΔ.le)
    ((div_le_one hΔ).mpr (by linarith))]
  have hrΔ : r * Δ = x - q := div_mul_cancel₀ (x - q) hΔ.ne'; linarith

/-- Zero-mean scalar quantization error `𝔼[Q_{R, B}(x) - x] = 0` for `|x| ≤ R`, `0 < R`, `1 ≤ B`.
-/
theorem integral_ditheredScalarQuant_sub_self {R x : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) : ∫ u, (ditheredScalarQuant R B x u - x) ∂unitUniformMeasure = 0 := by
  have hint : Integrable (ditheredScalarQuant R B x) unitUniformMeasure :=
    Integrable.of_bound (measurable_ditheredScalarQuant_right R B x).aestronglyMeasurable R
      (Filter.Eventually.of_forall fun u ↦
        Real.norm_eq_abs _ ▸ abs_le.mpr (ditheredScalarQuant_mem_Icc_and_abs_sub_le hR hB hx).1)
  rw [integral_sub hint (integrable_const x), integral_ditheredScalarQuant hR hB hx,
    integral_const, probReal_univ, one_smul, sub_self]

/-- Expected squared scalar quantization error `𝔼[(Q_{R, B}(x) - x)²] ≤ R² / (2 ^ B - 1)²` for
`|x| ≤ R`, `0 < R`, and `1 ≤ B`. -/
theorem integral_ditheredScalarQuant_sub_sq_le {R x : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) : ∫ u, (ditheredScalarQuant R B x u - x) ^ 2 ∂unitUniformMeasure ≤
      R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 := by
  obtain ⟨_, hqx, hxqΔ, _⟩ := ditheredScalarQuant_bracket hR hB hx
  set Δ := quantStep R B; have hΔ := quantStep_pos hR hB
  set q := quantGridPoint R B (min ⌊(x + R) / Δ⌋₊ (2 ^ B - 2)); set r := (x - q) / Δ
  have hfun : (fun u : ℝ ↦ (ditheredScalarQuant R B x u - x) ^ 2) =
      fun u : ℝ ↦ if u < r then (q + Δ - x) ^ 2 else (q - x) ^ 2 := by
    ext u; change ((if u < r then q + Δ else q) - x) ^ 2 = _; split_ifs <;> rfl
  rw [hfun, integral_ite_lt_unitUniformMeasure (div_nonneg (by linarith) hΔ.le)
    ((div_le_one hΔ).mpr (by linarith)), ← quantStep_sq_div_four]
  have hprod : r * (q + Δ - x) ^ 2 + (1 - r) * (q - x) ^ 2 = (q + Δ - x) * (x - q) := by
    have hrΔ : r * Δ = x - q := div_mul_cancel₀ (x - q) hΔ.ne'
    apply mul_right_cancel₀ hΔ.ne'; linear_combination ((q + Δ - x) ^ 2 - (q - x) ^ 2) * hrΔ
  rw [hprod]; nlinarith [sq_nonneg (x - (q + Δ / 2))]

/-- Variance upper bound `Var[Q_{R, B}(x) - x] ≤ R² / (2 ^ B - 1)²` for `|x| ≤ R`, `0 < R`,
and `1 ≤ B`. -/
theorem variance_ditheredScalarQuant_sub_le {R x : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hx : |x| ≤ R) : Var[fun u ↦ ditheredScalarQuant R B x u - x; unitUniformMeasure] ≤
      R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 := by
  have hm : Measurable fun u ↦ ditheredScalarQuant R B x u - x := by fun_prop
  have hmem : MemLp (fun u ↦ ditheredScalarQuant R B x u - x) 2 unitUniformMeasure :=
    MemLp.of_bound hm.aestronglyMeasurable (quantStep R B) (Filter.Eventually.of_forall fun u ↦
      Real.norm_eq_abs _ ▸ (ditheredScalarQuant_mem_Icc_and_abs_sub_le hR hB hx).2)
  rw [ProbabilityTheory.variance_of_integral_eq_zero hmem.aemeasurable
    (integral_ditheredScalarQuant_sub_self hR hB hx)]
  exact integral_ditheredScalarQuant_sub_sq_le hR hB hx

/-- Exact midpoint MSE identity `Q_{R, B}(0; u)² = Δ² / 4` at `x = 0` for `0 < R` and `1 ≤ B`. -/
theorem ditheredScalarQuant_zero_sq {R : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B) (u : ℝ) :
    ditheredScalarQuant R B 0 u ^ 2 = quantStep R B ^ 2 / 4 := by
  set Δ := quantStep R B; set m₀ : ℕ := 2 ^ (B - 1) - 1
  have hpow1 : 1 ≤ 2 ^ (B - 1) := Nat.one_le_pow _ _ (by decide)
  have hpowB : 2 ^ B = 2 * 2 ^ (B - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hB, pow_succ']
  have hm₀_eq : (2 : ℝ) ^ B - 1 = 2 * (m₀ : ℝ) + 1 := by
    have hc : ((2 ^ B - 1 : ℕ) : ℝ) = ((2 * m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    simpa [Nat.cast_sub (by omega : 1 ≤ 2 ^ B)] using hc
  have hdiv : (0 + R) / Δ = (m₀ : ℝ) + 1 / 2 := by
    rw [zero_add, show Δ = 2 * R / ((2 : ℝ) ^ B - 1) from rfl, hm₀_eq]; field_simp [hR.ne']
  have hfl : ⌊(0 + R) / Δ⌋₊ = m₀ := by
    rw [hdiv, Nat.floor_eq_iff (by positivity)]; exact ⟨by linarith, by linarith⟩
  have hmin : min ⌊(0 + R) / Δ⌋₊ (2 ^ B - 2) = m₀ := by rw [hfl]; exact min_eq_left (by omega)
  have hq : quantGridPoint R B m₀ = -Δ / 2 := by
    have hRΔ : 2 * R = (2 * (m₀ : ℝ) + 1) * Δ := by
      rw [← hm₀_eq, show Δ = 2 * R / ((2 : ℝ) ^ B - 1) from rfl,
        mul_div_cancel₀ _ (two_pow_sub_one_pos hB).ne']
    rw [quantGridPoint_def, show quantStep R B = Δ from rfl]; linarith
  change (if u < (0 - quantGridPoint R B (min ⌊(0 + R) / Δ⌋₊ (2 ^ B - 2))) / Δ then
    quantGridPoint R B (min ⌊(0 + R) / Δ⌋₊ (2 ^ B - 2)) + Δ else
    quantGridPoint R B (min ⌊(0 + R) / Δ⌋₊ (2 ^ B - 2))) ^ 2 = Δ ^ 2 / 4
  rw [hmin, hq]; split_ifs <;> ring

/-- Exact expected squared quantization error `𝔼[Q_{R, B}(0)²] = Δ² / 4` at `x = 0`. -/
theorem integral_ditheredScalarQuant_zero_sq {R : ℝ} {B : ℕ} (hR : 0 < R) (hB : 1 ≤ B) :
    ∫ u, ditheredScalarQuant R B 0 u ^ 2 ∂unitUniformMeasure = quantStep R B ^ 2 / 4 := by
  simp_rw [ditheredScalarQuant_zero_sq hR hB]; rw [integral_const, probReal_univ, one_smul]

/-- Coordinatewise uniformly dithered vector quantizer on `Fin d → ℝ`. -/
noncomputable def ditheredVectorQuant (R : ℝ) (B : ℕ) {d : ℕ} (x u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ ditheredScalarQuant R B (x i) (u i)
theorem ditheredVectorQuant_def (R : ℝ) (B : ℕ) {d : ℕ} (x u : Fin d → ℝ) :
    ditheredVectorQuant R B x u = fun i ↦ ditheredScalarQuant R B (x i) (u i) := by rfl
@[simp] theorem ditheredVectorQuant_apply (R : ℝ) (B : ℕ) {d : ℕ} (x u : Fin d → ℝ) (i : Fin d) :
    ditheredVectorQuant R B x u i = ditheredScalarQuant R B (x i) (u i) := by rfl

/-- Clipped uniformly dithered scalar quantizer with clipping threshold `t`. -/
noncomputable def clippedDitheredScalarQuant (t : ℝ) (B : ℕ) (x u : ℝ) : ℝ :=
  if |x| ≤ t then ditheredScalarQuant t B x u else if t < x then t else -t
theorem clippedDitheredScalarQuant_def (t : ℝ) (B : ℕ) (x u : ℝ) :
    clippedDitheredScalarQuant t B x u =
      if |x| ≤ t then ditheredScalarQuant t B x u else if t < x then t else -t := by rfl
/-- Joint measurability of `clippedDitheredScalarQuant t B` in `(x, u)`. -/
@[fun_prop] theorem measurable_clippedDitheredScalarQuant (t : ℝ) (B : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ clippedDitheredScalarQuant t B p.1 p.2 :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const)
    (measurable_ditheredScalarQuant t B)
    (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      measurable_const measurable_const)

/-- Coordinatewise clipped uniformly dithered vector quantizer on `Fin m → ℝ`. -/
noncomputable def clippedDitheredVectorQuant (t : ℝ) (B : ℕ) {m : ℕ} (x u : Fin m → ℝ) :
    Fin m → ℝ := fun i ↦ clippedDitheredScalarQuant t B (x i) (u i)
theorem clippedDitheredVectorQuant_def (t : ℝ) (B : ℕ) {m : ℕ} (x u : Fin m → ℝ) :
    clippedDitheredVectorQuant t B x u = fun i ↦ clippedDitheredScalarQuant t B (x i) (u i) := by
  rfl
@[simp] theorem clippedDitheredVectorQuant_apply (t : ℝ) (B : ℕ) {m : ℕ} (x u : Fin m → ℝ)
    (i : Fin m) : clippedDitheredVectorQuant t B x u i = clippedDitheredScalarQuant t B (x i) (u i)
    := by rfl

/-- Entrywise uniformly dithered matrix quantizer `Q_{R, B}(X; U)`. -/
noncomputable def ditheredMatrixQuant (R : ℝ) (B : ℕ) {n m : ℕ}
    (X U : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ditheredScalarQuant R B (X i j) (U i j)
theorem ditheredMatrixQuant_def (R : ℝ) (B : ℕ) {n m : ℕ} (X U : Matrix (Fin n) (Fin m) ℝ) :
    ditheredMatrixQuant R B X U = Matrix.of fun i j ↦ ditheredScalarQuant R B (X i j) (U i j) := by
  rfl
@[simp] theorem ditheredMatrixQuant_apply (R : ℝ) (B : ℕ) {n m : ℕ} (X U : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    ditheredMatrixQuant R B X U i j = ditheredScalarQuant R B (X i j) (U i j) := by rfl
/-- Joint measurability of `ditheredMatrixQuant R B` in `(X, U)`. -/
@[fun_prop] theorem measurable_ditheredMatrixQuant (R : ℝ) (B : ℕ) {n m : ℕ} :
    Measurable fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
      ditheredMatrixQuant R B p.1 p.2 := by
  rw [Matrix.measurable_iff]; intro i j
  exact (measurable_ditheredScalarQuant R B).comp ((Matrix.measurable_apply.comp
    measurable_fst).prodMk (Matrix.measurable_apply.comp measurable_snd))

/-- Unsaturation predicate `X.entryMaxNorm ≤ R`. -/
def IsUnsaturated (R : ℝ) {n m : Type*} [Fintype n] [Fintype m] (X : Matrix n m ℝ) : Prop :=
  X.entryMaxNorm ≤ R
theorem isUnsaturated_def (R : ℝ) {n m : Type*} [Fintype n] [Fintype m] (X : Matrix n m ℝ) :
    IsUnsaturated R X ↔ X.entryMaxNorm ≤ R := by rfl
@[simp] theorem isUnsaturated_iff {R : ℝ} {n m : Type*} [Fintype n] [Fintype m]
    {X : Matrix n m ℝ} :
    IsUnsaturated R X ↔ X.entryMaxNorm ≤ R := by rfl

/-! ### 3. Scaled Gaussian sketch measures, truncated SVD factors, and Algorithms 1–3 -/

/-- Right-sketching Gaussian measure on `Matrix (Fin d) (Fin m) ℝ` with i.i.d. `N(0, 1 / m)`
entries, defined as `(√m)⁻¹`-scaled `stdGaussianMatrix d m`. -/
noncomputable def scaledSketchMeasure (d m : ℕ) : Measure (Matrix (Fin d) (Fin m) ℝ) :=
  TauCeti.Probability.scaledGaussianMatrix d m (Real.sqrt (m : ℝ))⁻¹
theorem scaledSketchMeasure_def (d m : ℕ) : scaledSketchMeasure d m =
    (TauCeti.Probability.stdGaussianMatrix d m).map (fun G ↦ (Real.sqrt (m : ℝ))⁻¹ • G) :=
  TauCeti.Probability.scaledGaussianMatrix_def d m _
/-- `scaledSketchMeasure d m` is a probability measure. -/
instance instIsProbabilityMeasureScaledSketchMeasure (d m : ℕ) :
    IsProbabilityMeasure (scaledSketchMeasure d m) := by unfold scaledSketchMeasure; infer_instance
/-- Left-sketching Gaussian measure on `Matrix (Fin m) (Fin d) ℝ` with i.i.d. `N(0, 1 / m)`
entries, modeling `S x` for `x ∈ ℝ^d` with `𝔼[Sᵀ S] = I_d`. -/
noncomputable def leftSketchMeasure (m d : ℕ) : Measure (Matrix (Fin m) (Fin d) ℝ) :=
  TauCeti.Probability.scaledGaussianMatrix m d (Real.sqrt (m : ℝ))⁻¹
theorem leftSketchMeasure_def (m d : ℕ) : leftSketchMeasure m d =
    (TauCeti.Probability.stdGaussianMatrix m d).map (fun G ↦ (Real.sqrt (m : ℝ))⁻¹ • G) :=
  TauCeti.Probability.scaledGaussianMatrix_def m d _
/-- `leftSketchMeasure m d` is a probability measure. -/
instance instIsProbabilityMeasureLeftSketchMeasure (m d : ℕ) :
    IsProbabilityMeasure (leftSketchMeasure m d) := by unfold leftSketchMeasure; infer_instance

/-- Transpose of `scaledSketchMeasure d m` equals `leftSketchMeasure m d`. -/
@[simp] theorem map_transpose_scaledSketchMeasure (d m : ℕ) :
    (scaledSketchMeasure d m).map Matrix.transpose = leftSketchMeasure m d := by
  have hm1 : Measurable (Matrix.transpose : Matrix (Fin d) (Fin m) ℝ → _) := by
    rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply
  rw [scaledSketchMeasure_def, leftSketchMeasure_def, Measure.map_map hm1 (by fun_prop),
    ← TauCeti.Probability.map_transpose_stdGaussianMatrix d m, Measure.map_map (by fun_prop) hm1]
  congr 1

/-- Identification of `scaledSketchMeasure d m` with centered matrix-normal distribution
`N(0, m⁻¹ I_d ⊗ I_m)`. -/
theorem scaledSketchMeasure_eq_matrixNormalMeasure (d m : ℕ) :
    scaledSketchMeasure d m = TauCeti.Probability.matrixNormalMeasure 0 ((m : ℝ)⁻¹ • 1) 1 := by
  have hσ2 : ((Real.sqrt (m : ℝ))⁻¹) ^ 2 = (m : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  simpa [scaledSketchMeasure, hσ2] using
    TauCeti.Probability.scaledGaussianMatrix_eq_matrixNormalMeasure d m (Real.sqrt (m : ℝ))⁻¹

/-- Identification of `leftSketchMeasure m d` with centered matrix-normal distribution
`N(0, m⁻¹ I_m ⊗ I_d)`. -/
theorem leftSketchMeasure_eq_matrixNormalMeasure (m d : ℕ) :
    leftSketchMeasure m d = TauCeti.Probability.matrixNormalMeasure 0 ((m : ℝ)⁻¹ • 1) 1 := by
  have hσ2 : ((Real.sqrt (m : ℝ))⁻¹) ^ 2 = (m : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  simpa [leftSketchMeasure, hσ2] using
    TauCeti.Probability.scaledGaussianMatrix_eq_matrixNormalMeasure m d (Real.sqrt (m : ℝ))⁻¹

/-- Entrywise marginal distribution `N(0, m⁻¹)` of `scaledSketchMeasure d m`. -/
theorem map_apply_scaledSketchMeasure {d m : ℕ} (i : Fin d) (j : Fin m) :
    (scaledSketchMeasure d m).map (fun S ↦ S i j) =
      ProbabilityTheory.gaussianReal 0 ⟨(m : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg m)⟩ := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [scaledSketchMeasure_eq_matrixNormalMeasure, TauCeti.Probability.map_apply_matrixNormalMeasure
    0 (Matrix.PosSemidef.one.smul (inv_nonneg.mpr hm0)) Matrix.PosSemidef.one i j]
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
    mul_one]
  congr 1; ext; exact Real.coe_toNNReal _ (inv_nonneg.mpr hm0)

/-- Entrywise second-moment covariance `𝔼[S_{i, k} S_{j, k}] = δ_{i j} m⁻¹` under
`scaledSketchMeasure d m`. -/
theorem integral_mul_apply_scaledSketchMeasure {d m : ℕ} (i j : Fin d) (k : Fin m) :
    ∫ S, S i k * S j k ∂scaledSketchMeasure d m = if i = j then (m : ℝ)⁻¹ else 0 := by
  let Ucov : Matrix (Fin d) (Fin d) ℝ := (m : ℝ)⁻¹ • 1
  have hcov := TauCeti.Probability.covariance_matrixNormalMeasure 0
    (Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg m)) : Ucov.PosSemidef)
    (Matrix.PosSemidef.one : (1 : Matrix (Fin m) (Fin m) ℝ).PosSemidef) i j k k
  rw [ProbabilityTheory.covariance_eq_sub
    (TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 Ucov 1 i k 2)
    (TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 Ucov 1 j k 2)] at hcov
  simp only [Matrix.zero_apply, TauCeti.Probability.integral_apply_matrixNormalMeasure, mul_zero,
    sub_zero, Ucov, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
    Pi.mul_apply] at hcov
  simpa only [scaledSketchMeasure_eq_matrixNormalMeasure, Ucov, mul_ite, mul_one, mul_zero]
    using hcov

/-- Expected squared Frobenius norm `𝔼[‖A * S‖_F²] = ‖A‖_F²` under `scaledSketchMeasure d m`
for `1 ≤ m`. -/
theorem integral_frobenius_mul_scaledSketchMeasure {n d m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin n) (Fin d) ℝ) :
    ∫ S, ‖A * S‖ ^ 2 ∂scaledSketchMeasure d m = ‖A‖ ^ 2 := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hrow : ∀ (i : Fin n) (S : Matrix (Fin d) (Fin m) ℝ),
      ∑ k : Fin m, (A * S) i k ^ 2 = (A.row i) ⬝ᵥ ((S * Sᵀ) *ᵥ A.row i) := fun i S ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Matrix.row_apply, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  have hint : ∀ i : Fin n,
      Integrable (fun S ↦ (A.row i) ⬝ᵥ ((S * Sᵀ) *ᵥ A.row i)) (scaledSketchMeasure d m) := by
    intro i; rw [scaledSketchMeasure_eq_matrixNormalMeasure]; simp_rw [← hrow i]
    refine integrable_finsetSum _ fun k _ ↦ ?_; simp_rw [Matrix.mul_apply]
    exact (memLp_finsetSum _ fun j _ ↦
      (TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 _ 1 j k 2).const_mul
        (A i j)).integrable_sq
  simp_rw [frobenius_sq_eq_sum_sq, hrow]; rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; unfold scaledSketchMeasure
  simpa [dotProduct, Matrix.row_apply, sq] using
    TauCeti.Probability.integral_dotProduct_mul_transpose_mulVec_sketch hm0 d (A.row i)

/-- First `k` scaled left singular columns `Ũ_k = (U Σ)_k ∈ ℝ^{n × k}` of a full SVD `D`. -/
noncomputable def scaledLeftSingularCols {n d : ℕ} (D : Matrix.FullSVD n d) (k : ℕ)
    (hk : k ≤ min n d) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ D.s (Fin.castLE hk j) * D.U i (Fin.castLE (hk.trans (min_le_left n d)) j)
theorem scaledLeftSingularCols_def {n d : ℕ} (D : Matrix.FullSVD n d) (k : ℕ) (hk : k ≤ min n d) :
    scaledLeftSingularCols D k hk = Matrix.of fun i j ↦
      D.s (Fin.castLE hk j) * D.U i (Fin.castLE (hk.trans (min_le_left n d)) j) := by rfl
@[simp] theorem scaledLeftSingularCols_apply {n d : ℕ} (D : Matrix.FullSVD n d) (k : ℕ)
    (hk : k ≤ min n d) (i : Fin n) (j : Fin k) : scaledLeftSingularCols D k hk i j =
      D.s (Fin.castLE hk j) * D.U i (Fin.castLE (hk.trans (min_le_left n d)) j) := by rfl
/-- First `k` right singular rows `V_kᵀ ∈ ℝ^{k × d}` of a full SVD `D`. -/
noncomputable def topRightSingularRows {n d : ℕ} (D : Matrix.FullSVD n d) (k : ℕ)
    (hk : k ≤ min n d) : Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun j l ↦ D.V l (Fin.castLE (hk.trans (min_le_right n d)) j)
theorem topRightSingularRows_def {n d : ℕ} (D : Matrix.FullSVD n d) (k : ℕ) (hk : k ≤ min n d) :
    topRightSingularRows D k hk =
      Matrix.of fun j l ↦ D.V l (Fin.castLE (hk.trans (min_le_right n d)) j) := by rfl
@[simp] theorem topRightSingularRows_apply {n d : ℕ} (D : Matrix.FullSVD n d) (k : ℕ)
    (hk : k ≤ min n d) (j : Fin k) (l : Fin d) :
    topRightSingularRows D k hk j l = D.V l (Fin.castLE (hk.trans (min_le_right n d)) j) := by rfl

/-- Orthogonality `V_kᵀ * (V_kᵀ)ᵀ = 1` of the top `k` right singular rows. -/
theorem topRightSingularRows_mul_transpose {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) :
    topRightSingularRows D k hk * (topRightSingularRows D k hk)ᵀ = 1 := by
  ext i j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, topRightSingularRows_apply,
    Matrix.one_apply, dotProduct, Matrix.FullSVD.toThin_V, Matrix.submatrix_apply, id_eq,
    Fin.castLE_castLE, Fin.castLE_inj] using
    hD.toOrderedThinSVD.1.dotProduct_col_V (Fin.castLE hk i) (Fin.castLE hk j)

/-- Diagonal Gram identity `(Ũ_k)ᵀ * Ũ_k = diag(σ₁², …, σ_k²)` for `scaledLeftSingularCols`. -/
theorem transpose_mul_scaledLeftSingularCols {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) :
    (scaledLeftSingularCols D k hk)ᵀ * scaledLeftSingularCols D k hk =
      Matrix.diagonal (fun j : Fin k ↦ D.s (Fin.castLE hk j) ^ 2) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, scaledLeftSingularCols_apply,
    Matrix.diagonal_apply]
  have hsum : (∑ r : Fin n, D.s (Fin.castLE hk i) *
      D.U r (Fin.castLE (hk.trans (min_le_left n d)) i) *
      (D.s (Fin.castLE hk j) * D.U r (Fin.castLE (hk.trans (min_le_left n d)) j))) =
      D.s (Fin.castLE hk i) * D.s (Fin.castLE hk j) *
        ∑ r : Fin n, D.U r (Fin.castLE (hk.trans (min_le_left n d)) i) *
          D.U r (Fin.castLE (hk.trans (min_le_left n d)) j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcol := hD.toOrderedThinSVD.1.dotProduct_col_U (Fin.castLE hk i) (Fin.castLE hk j)
  simp only [dotProduct, Matrix.FullSVD.toThin_U, Matrix.submatrix_apply, id_eq,
    Fin.castLE_castLE, Fin.castLE_inj] at hcol
  rw [hsum, hcol]; by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

/-- Squared Frobenius distance from `Ũ_k * V_kᵀ` to `A` equals `‖A.truncatedSVD k - A‖_F²`. -/
theorem frobenius_scaledLeftSingularCols_mul_sub_sq {n d k : ℕ} {D : Matrix.FullSVD n d}
    {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A) (hk : k ≤ min n d) :
    ‖scaledLeftSingularCols D k hk * topRightSingularRows D k hk - A‖ ^ 2 =
      ‖A.truncatedSVD k - A‖ ^ 2 := by
  let tail : Fin (min n d) → ℝ := fun r ↦ if k ≤ (r : ℕ) then D.s r else 0
  let D_tail : Matrix.CompactSVD n d (min n d) := ⟨D.toThin.U, tail, D.toThin.V⟩
  have hthin := hD.toOrderedThinSVD
  have htail : D_tail.IsCompactSVD
      (A - scaledLeftSingularCols D k hk * topRightSingularRows D k hk) := by
    refine ⟨hthin.1.1, hthin.1.2.1, fun r ↦ ?_, ?_⟩
    · by_cases hr : k ≤ (r : ℕ)
      · simpa [D_tail, tail, hr, Matrix.FullSVD.toThin_s] using hthin.1.2.2.1 r
      · simp [D_tail, tail, hr]
    · ext i l
      have hA : A i l = ∑ r : Fin (min n d), D.toThin.U i r * D.s r * D.toThin.V l r := by
        rw [hthin.1.2.2.2, Matrix.CompactSVD.eval_apply]; simp [Matrix.FullSVD.toThin_s]
      rw [Matrix.sub_apply, hA, Matrix.mul_apply, Matrix.CompactSVD.eval_apply]
      have hpart : (∑ j : Fin k, scaledLeftSingularCols D k hk i j *
          topRightSingularRows D k hk j l) = ∑ r : Fin (min n d),
            if (r : ℕ) < k then D.toThin.U i r * D.s r * D.toThin.V l r else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (j : Fin k) _ ↦ Fin.castLE hk j) (fun j _ ↦ by simp [j.isLt])
          (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
          (fun r hr ↦ ⟨⟨r, by simpa using hr⟩, Finset.mem_univ _, by ext; rfl⟩) fun j _ ↦ ?_
        simp only [scaledLeftSingularCols_apply, topRightSingularRows_apply,
          Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V, Matrix.submatrix_apply, id_eq,
          Fin.castLE_castLE]; ring
      rw [hpart, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : (r : ℕ) < k <;> simp [D_tail, tail, hr, show (k ≤ (r : ℕ)) ↔ ¬(r : ℕ) < k
        by omega]
  have hs1 : ‖scaledLeftSingularCols D k hk * topRightSingularRows D k hk - A‖ ^ 2 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (min n d) ↦ k ≤ (r : ℕ)), D.s r ^ 2 := by
    rw [norm_sub_rev, frobenius_sq_eq_sum_sq, ← htail.sum_sq_eq_sum_sq_entries,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ ↦ by by_cases hr : k ≤ (r : ℕ) <;> simp [D_tail, tail, hr]
  rw [hs1, norm_sub_rev (A.truncatedSVD k) A, Matrix.frobenius_norm_sub_truncatedSVD_sq]
  simp_rw [Finset.sum_filter]
  exact (Fintype.sum_equiv (finCongr (by rw [Fintype.card_fin, Fintype.card_fin, min_comm])) _ _
    fun j ↦ by simp [finCongr_apply, hD.singularValues_eq]).symm

/-- Equality `Ũ_k * V_kᵀ = A.truncatedSVD k` whenever there is a strict singular-value gap
between index `k - 1` and index `k` (or `k = 0`). -/
theorem scaledLeftSingularCols_mul_topRightSingularRows_eq_truncatedSVD {n d k : ℕ}
    {D : Matrix.FullSVD n d} {A : Matrix (Fin n) (Fin d) ℝ} (hD : D.IsFullSVD A)
    (hk : k ≤ min n d) (hgap : k = 0 ∨
      (1 ≤ k ∧ A.toEuclideanLin.singularValues k < A.toEuclideanLin.singularValues (k - 1))) :
    scaledLeftSingularCols D k hk * topRightSingularRows D k hk = A.truncatedSVD k := by
  apply PaperLib.Matrix.eq_truncatedSVD_of_rank_le_of_frobenius_norm_le' A hgap
  · exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_height _).trans (by simp))
  · have hsq := frobenius_scaledLeftSingularCols_mul_sub_sq hD hk
    rw [norm_sub_rev, norm_sub_rev (A.truncatedSVD k) A] at hsq
    exact le_of_sq_le_sq hsq.le (norm_nonneg _)

/-- Randomized LPLR factorization returning `(Q(A S), Q'(Q(A S)† A))` when unsaturated, and `(0, 0)`
upon saturation of either quantizer. -/
noncomputable def lplrFactorization {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (R₁ : ℝ) (B₁ : ℕ) (R₂ : ℝ) (B₂ : ℕ) (S : Matrix (Fin d) (Fin m) ℝ)
    (U₁ : Matrix (Fin n) (Fin m) ℝ) (U₂ : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin n) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ :=
  let L := ditheredMatrixQuant R₁ B₁ (A * S) U₁; let W := L.pinv * A
  if (A * S).entryMaxNorm ≤ R₁ ∧ W.entryMaxNorm ≤ R₂ then
    (L, ditheredMatrixQuant R₂ B₂ W U₂)
  else (0, 0)
/-- Evaluation of `lplrFactorization` on the unsaturated event. -/
theorem lplrFactorization_of_unsaturated {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (R₁ : ℝ) (B₁ : ℕ) (R₂ : ℝ) (B₂ : ℕ) (S : Matrix (Fin d) (Fin m) ℝ)
    (U₁ : Matrix (Fin n) (Fin m) ℝ) (U₂ : Matrix (Fin m) (Fin d) ℝ)
    (h₁ : (A * S).entryMaxNorm ≤ R₁)
    (h₂ : ((ditheredMatrixQuant R₁ B₁ (A * S) U₁).pinv * A).entryMaxNorm ≤ R₂) :
    lplrFactorization A R₁ B₁ R₂ B₂ S U₁ U₂ = (ditheredMatrixQuant R₁ B₁ (A * S) U₁,
      ditheredMatrixQuant R₂ B₂ ((ditheredMatrixQuant R₁ B₁ (A * S) U₁).pinv * A) U₂) := by
  simp [lplrFactorization, h₁, h₂]
/-- Saturation fallback `(0, 0)` for `lplrFactorization`. -/
theorem lplrFactorization_of_saturated {n d m : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (R₁ : ℝ) (B₁ : ℕ) (R₂ : ℝ) (B₂ : ℕ) (S : Matrix (Fin d) (Fin m) ℝ)
    (U₁ : Matrix (Fin n) (Fin m) ℝ) (U₂ : Matrix (Fin m) (Fin d) ℝ)
    (hsat : ¬((A * S).entryMaxNorm ≤ R₁ ∧
      ((ditheredMatrixQuant R₁ B₁ (A * S) U₁).pinv * A).entryMaxNorm ≤ R₂)) :
    lplrFactorization A R₁ B₁ R₂ B₂ S U₁ U₂ = (0, 0) := by simp [lplrFactorization, hsat]

/-- Direct-SVD quantized factorization `(Q_{R₁, B₁}(Ũ_k; U₁), Q_{R₂, B₂}(V_kᵀ; U₂))`. -/
noncomputable def directSvdQuantFactorization {n d k : ℕ} (D : Matrix.FullSVD n d)
    (hk : k ≤ min n d) (R₁ : ℝ) (B₁ : ℕ) (R₂ : ℝ) (B₂ : ℕ)
    (U₁ : Matrix (Fin n) (Fin k) ℝ) (U₂ : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ :=
  (ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁,
    ditheredMatrixQuant R₂ B₂ (topRightSingularRows D k hk) U₂)
theorem directSvdQuantFactorization_def {n d k : ℕ} (D : Matrix.FullSVD n d) (hk : k ≤ min n d)
    (R₁ : ℝ) (B₁ : ℕ) (R₂ : ℝ) (B₂ : ℕ) (U₁ : Matrix (Fin n) (Fin k) ℝ)
    (U₂ : Matrix (Fin k) (Fin d) ℝ) : directSvdQuantFactorization D hk R₁ B₁ R₂ B₂ U₁ U₂ =
      (ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁,
        ditheredMatrixQuant R₂ B₂ (topRightSingularRows D k hk) U₂) := by rfl

/-- Deterministic-SVD variant `LPLR-SVD` returning `(Q(Ũ_k), Q'(Q(Ũ_k)† A))` when unsaturated, and
`(0, 0)` upon saturation. -/
noncomputable def lplrSvdFactorization {n d k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix.FullSVD n d) (hk : k ≤ min n d) (R₁ : ℝ) (B₁ : ℕ) (R₂ : ℝ) (B₂ : ℕ)
    (U₁ : Matrix (Fin n) (Fin k) ℝ) (U₂ : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin d) ℝ :=
  let Utilde := scaledLeftSingularCols D k hk; let L := ditheredMatrixQuant R₁ B₁ Utilde U₁
  let W := L.pinv * A
  if Utilde.entryMaxNorm ≤ R₁ ∧ W.entryMaxNorm ≤ R₂ then
    (L, ditheredMatrixQuant R₂ B₂ W U₂)
  else (0, 0)
/-- Evaluation of `lplrSvdFactorization` on the unsaturated event. -/
theorem lplrSvdFactorization_of_unsaturated {n d k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix.FullSVD n d) (hk : k ≤ min n d) (R₁ : ℝ) (B₁ : ℕ) (R₂ : ℝ) (B₂ : ℕ)
    (U₁ : Matrix (Fin n) (Fin k) ℝ) (U₂ : Matrix (Fin k) (Fin d) ℝ)
    (h₁ : (scaledLeftSingularCols D k hk).entryMaxNorm ≤ R₁)
    (h₂ : ((ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁).pinv * A).entryMaxNorm ≤
      R₂) :
    lplrSvdFactorization A D hk R₁ B₁ R₂ B₂ U₁ U₂ =
      (ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁,
        ditheredMatrixQuant R₂ B₂
          ((ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁).pinv * A) U₂) := by
  simp [lplrSvdFactorization, h₁, h₂]
/-- Saturation fallback `(0, 0)` for `lplrSvdFactorization`. -/
theorem lplrSvdFactorization_of_saturated {n d k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix.FullSVD n d) (hk : k ≤ min n d) (R₁ : ℝ) (B₁ : ℕ) (R₂ : ℝ) (B₂ : ℕ)
    (U₁ : Matrix (Fin n) (Fin k) ℝ) (U₂ : Matrix (Fin k) (Fin d) ℝ)
    (hsat : ¬((scaledLeftSingularCols D k hk).entryMaxNorm ≤ R₁ ∧
      ((ditheredMatrixQuant R₁ B₁ (scaledLeftSingularCols D k hk) U₁).pinv * A).entryMaxNorm ≤
        R₂)) :
    lplrSvdFactorization A D hk R₁ B₁ R₂ B₂ U₁ U₂ = (0, 0) := by simp [lplrSvdFactorization, hsat]

end Papers.arxiv_2310_11028
