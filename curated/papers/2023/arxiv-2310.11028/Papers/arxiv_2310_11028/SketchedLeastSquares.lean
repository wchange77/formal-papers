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

public import Papers.arxiv_2310_11028.GaussianEqualization
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments
/-!
# Sketched Least Squares with Quantized Response (`arXiv:2310.11028v1`)
Gaussian-sketched matrix least-squares with uniformly dithered quantized responses, exact sketched
pseudoinverse and unquantized residual Frobenius expectations, sharp repaired unsaturated-event and
right-sketching bounds, and counterexample/non-vacuity witnesses under standard Lean axioms.
## Source correspondence
- `\label{app:sketched-least-squares-problem-with-quantized-response}`,
  `\label{eq:sketched-least-squares-quantized-response-closed-form-solution}`
  (`arXiv:2310.11028v1`): `sketchedQuantizedLSSol`, `sketchedQuantizedLSSol_def`,
  `measurable_sketchedQuantizedLSSol`, `isMatrixLeastSquaresSol_sketchedQuantizedLSSol`,
  `frobenius_pinv_mul_sub_sq_le_sketchedQuantizedLSSol`.
- `\label{eq:SLSQR_approximation_error}`, `\label{eq:expectation-trace-gamma}`
  (`arXiv:2310.11028v1`): `mul_sketched_pinv_eq_of_posDef`,
  `integrable_frobenius_mul_pinv_leftSketchMeasure`,
  `integral_frobenius_mul_pinv_leftSketchMeasure`,
  `integrable_frobenius_sketchedLeastSquares_sub_sq`,
  `integral_frobenius_sketchedLeastSquares_sub_sq`.
- `\label{lem:least-squares-error-sketched-quantized}`,
  `\label{eq:low-precision-low-rank-approximation-error-step2}` (`arXiv:2310.11028v1`):
  `frobenius_pinv_mul_sub_sq_le_integral_sketchedQuantizedLSSol`,
  `sketchedLeastSquares_quantized_indicator_bounds`,
  `sketchedLeastSquares_quantized_error_repaired`,
  `integrable_indicator_ditheredMatrixQuant_pinv_mul_sub_sq`,
  `integral_indicator_ditheredMatrixQuant_pinv_mul_sub_sq_le`,
  `counterexample_sketchedLeastSquares_unrepaired`, `exists_sketchedLeastSquares_repaired_witness`.
## Formalization Notes
- `\label{lem:least-squares-error-sketched-quantized}`, `\label{eq:expectation-trace-gamma}`
  (`arXiv:2310.11028v1`, lines 1867, 1977–1981): bounding `𝔼_G[‖Φ * (G * Φ)†‖_F ^ 2]` (`r = Φ.rank`,
  `r + 2 ≤ m`) via `(G * Φ * Φᵀ * Gᵀ)⁻¹` and `(G * Gᵀ)⁻¹` uses singular inverses (`r < m` or
  `ℓ < m`) and underestimates the expectation (`r = 1 < m < ℓ - 1`); a.s.
  `Φ * (G * Φ)† = U_r * (G * U_r)†` gives `m * r / (m - r - 1)`
  (`sketchedLeastSquares_quantized_error_repaired`,
  `counterexample_sketchedLeastSquares_unrepaired`). -/
public section
namespace Papers.arxiv_2310_11028
open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius
/-! ### 1. Closed-form least-squares and sketched quantized least-squares solutions -/
/-- Closed-form solution `(G * Φ)† * Q_{R, B}(G * Y; U)` under standard Lean axioms. -/
noncomputable def sketchedQuantizedLSSol {m ℓ p q : ℕ} (R : ℝ) (B : ℕ)
    (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (Y : Matrix (Fin ℓ) (Fin q) ℝ) (G : Matrix (Fin m) (Fin ℓ) ℝ)
    (U : Matrix (Fin m) (Fin q) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  (G * Φ).pinv * ditheredMatrixQuant R B (G * Y) U
theorem sketchedQuantizedLSSol_def {m ℓ p q : ℕ} (R : ℝ) (B : ℕ) (Φ : Matrix (Fin ℓ) (Fin p) ℝ)
    (Y : Matrix (Fin ℓ) (Fin q) ℝ) (G : Matrix (Fin m) (Fin ℓ) ℝ) (U : Matrix (Fin m) (Fin q) ℝ) :
    sketchedQuantizedLSSol R B Φ Y G U = (G * Φ).pinv * ditheredMatrixQuant R B (G * Y) U := by rfl
private lemma frobenius_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
private lemma frobenius_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
@[fun_prop] private lemma measurable_matTranspose {a b : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin a) ℝ) := by
  rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply
@[fun_prop] private lemma measurable_pinv_comp {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) : Measurable fun x ↦ (f x).pinv :=
  Matrix.measurable_pinv.comp hf
@[fun_prop] private lemma measurable_frobenius_sq_comp {a b : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) : Measurable fun x ↦ ‖f x‖ ^ 2 := by
  simp_rw [frobenius_sq_eq_sum_sq]; fun_prop
private lemma measurable_indicator_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Zero γ] {s : Set α} (hs : MeasurableSet s) (f : α × β → γ)
    (h : Measurable f) : Measurable fun z : α × β ↦ s.indicator (fun a ↦ f (a, z.2)) z.1 := by
  convert h.indicator (hs.preimage measurable_fst) using 1; ext x; by_cases c : x.1 ∈ s <;> simp [c]
private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) (g : β → ℝ) (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]
private lemma ae_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {P : β → Prop}
    (hP : MeasurableSet {y | P y}) (hae : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (f x) :=
  (ae_map_iff hf.measurable.aemeasurable hP).mp (hf.map_eq.symm ▸ hae)
private lemma leftSketch_pullback {m ℓ : ℕ} {f : Matrix (Fin m) (Fin ℓ) ℝ → ℝ} (hf : Measurable f)
    {g : Matrix (Fin m) (Fin ℓ) ℝ → ℝ} (hg : Integrable g (stdGaussianMatrix m ℓ))
    (hae : ∀ᵐ Z ∂stdGaussianMatrix m ℓ, f ((Real.sqrt (m : ℝ))⁻¹ • Z) = g Z) :
    Integrable f (leftSketchMeasure m ℓ) ∧
      ∫ G, f G ∂leftSketchMeasure m ℓ = ∫ Z, g Z ∂stdGaussianMatrix m ℓ := by
  have hsm : AEMeasurable (fun Z : Matrix (Fin m) (Fin ℓ) ℝ ↦ (Real.sqrt (m : ℝ))⁻¹ • Z)
      (stdGaussianMatrix m ℓ) := (continuous_const_smul _).measurable.aemeasurable
  refine ⟨?_, by
    rw [leftSketchMeasure_def, integral_map hsm hf.aestronglyMeasurable, integral_congr_ae hae]⟩
  rw [leftSketchMeasure_def, integrable_map_measure hf.aestronglyMeasurable hsm]
  exact hg.congr (hae.mono fun _ h ↦ h.symm)
/-- Measurability of the sketched quantized least-squares minimizer `sketchedQuantizedLSSol`. -/
@[fun_prop] theorem measurable_sketchedQuantizedLSSol {m ℓ p q : ℕ} (R : ℝ) (B : ℕ)
    (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (Y : Matrix (Fin ℓ) (Fin q) ℝ) :
    Measurable fun z : Matrix (Fin m) (Fin ℓ) ℝ × Matrix (Fin m) (Fin q) ℝ ↦
      sketchedQuantizedLSSol R B Φ Y z.1 z.2 := by unfold sketchedQuantizedLSSol; fun_prop
/-- Least-squares optimality of `Φ† * Y` and `sketchedQuantizedLSSol` under standard Lean axioms. -/
theorem isMatrixLeastSquaresSol_sketchedQuantizedLSSol {m ℓ p q : ℕ} (R : ℝ) (B : ℕ)
    (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (Y : Matrix (Fin ℓ) (Fin q) ℝ) (G : Matrix (Fin m) (Fin ℓ) ℝ)
    (U : Matrix (Fin m) (Fin q) ℝ) : Φ.IsMatrixLeastSquaresSol Y (Φ.pinv * Y) ∧
      (G * Φ).IsMatrixLeastSquaresSol (ditheredMatrixQuant R B (G * Y) U)
        (sketchedQuantizedLSSol R B Φ Y G U) :=
  ⟨Matrix.isMatrixLeastSquaresSol_pinv_mul Φ Y,
    Matrix.isMatrixLeastSquaresSol_pinv_mul (G * Φ) (ditheredMatrixQuant R B (G * Y) U)⟩
/-- Pointwise least-squares lower bound for `sketchedQuantizedLSSol` under standard Lean axioms. -/
theorem frobenius_pinv_mul_sub_sq_le_sketchedQuantizedLSSol {m ℓ p q : ℕ} (R : ℝ) (B : ℕ)
    (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (Y : Matrix (Fin ℓ) (Fin q) ℝ) (G : Matrix (Fin m) (Fin ℓ) ℝ)
    (U : Matrix (Fin m) (Fin q) ℝ) :
    ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 ≤ ‖Φ * sketchedQuantizedLSSol R B Φ Y G U - Y‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.isMatrixLeastSquaresSol_pinv_mul Φ Y (sketchedQuantizedLSSol R B Φ Y G U)) 2
/-! ### 2. Exact Gaussian sketched pseudoinverse and unquantized sketched LS expectations -/
private lemma pinv_smul_of_ne_zero {m n : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin m) (Fin n) ℝ) :
    (c • M).pinv = c⁻¹ • M.pinv := by
  have h := Matrix.isMoorePenroseInverse_pinv M
  refine (Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩).symm <;>
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc,
      one_smul, h.1, h.2.1, h.2.2.1, h.2.2.2]
private lemma pinv_tr {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Mᵀ.pinv = (M.pinv)ᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose M
private lemma pinv_mul_of_inv {m r p : ℕ} {L : Matrix (Fin m) (Fin r) ℝ}
    {R₀ : Matrix (Fin r) (Fin p) ℝ} (hL : L.pinv * L = 1) (hR : R₀ * R₀.pinv = 1) :
    (L * R₀).pinv = R₀.pinv * L.pinv := by
  have h1 : (L * R₀) * (R₀.pinv * L.pinv) = L * L.pinv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R₀, hR, Matrix.one_mul]
  have h2 : (R₀.pinv * L.pinv) * (L * R₀) = R₀.pinv * R₀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L.pinv, hL, Matrix.one_mul]
  refine (Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_,
    h1 ▸ (Matrix.isMoorePenroseInverse_pinv L).2.2.1,
    h2 ▸ (Matrix.isMoorePenroseInverse_pinv R₀).2.2.2⟩).symm
  · rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc L.pinv, hL, Matrix.one_mul]
  · rw [h2, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
private lemma pinv_ut {a b : ℕ} {U : Matrix (Fin a) (Fin b) ℝ} (h : Uᵀ * U = 1) : U.pinv = Uᵀ := by
  refine (Matrix.IsMoorePenroseInverse.eq_pinv ⟨by rw [Matrix.mul_assoc, h, Matrix.mul_one],
    by rw [h, Matrix.one_mul], ?_, by rw [h]; exact Matrix.isHermitian_one⟩).symm
  simp [Matrix.IsHermitian, Matrix.transpose_mul]
private lemma frobenius_orth_sub_sq {ℓ r s q : ℕ} {U₁ : Matrix (Fin ℓ) (Fin r) ℝ}
    {U₂ : Matrix (Fin ℓ) (Fin s) ℝ} (h1 : U₁ᵀ * U₁ = 1) (h2 : U₂ᵀ * U₂ = 1) (h12 : U₁ᵀ * U₂ = 0)
    (A₁ : Matrix (Fin r) (Fin q) ℝ) (A₂ : Matrix (Fin s) (Fin q) ℝ) :
    ‖U₁ * A₁ - U₂ * A₂‖ ^ 2 = ‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 := by
  have h21 : U₂ᵀ * U₁ = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h12
  simp only [frobenius_sq_eq_trace, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U₁ᵀ U₁, h1, ← Matrix.mul_assoc U₁ᵀ U₂, h12, ← Matrix.mul_assoc U₂ᵀ U₁, h21,
    ← Matrix.mul_assoc U₂ᵀ U₂, h2]; simp [Matrix.trace_add]
private lemma leftInv_of_posDef {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℝ}
    (hpos : (Mᵀ * M).PosDef) : M.pinv * M = 1 ∧ M.pinv * M.pinvᵀ = (Mᵀ * M)⁻¹ := by
  have hΩ := pinv_eq_of_posDef_mul_transpose (by simpa using hpos : (Mᵀ * (Mᵀ)ᵀ).PosDef)
  have hM : M.pinv = (Mᵀ).pinvᵀ := by simpa using pinv_tr Mᵀ
  refine ⟨?_, by rw [hM, Matrix.transpose_transpose, hΩ.2.2.2, Matrix.transpose_transpose]⟩
  rw [hM, show (Mᵀ).pinvᵀ * M = (Mᵀ * (Mᵀ).pinv)ᵀ by simp [Matrix.transpose_mul], hΩ.2.2.1,
    Matrix.transpose_one]
/-- Sketched range reduction `Φ * (G * Φ)† = U_r * (G * U_r)†` under standard Lean axioms. -/
theorem mul_sketched_pinv_eq_of_posDef {m ℓ p r : ℕ} {Φ : Matrix (Fin ℓ) (Fin p) ℝ}
    {U_r : Matrix (Fin ℓ) (Fin r) ℝ} {B_r : Matrix (Fin r) (Fin p) ℝ} {G : Matrix (Fin m) (Fin ℓ) ℝ}
    (hΦ : Φ = U_r * B_r) (hBr : B_r * B_r.pinv = 1) (hpos : ((G * U_r)ᵀ * (G * U_r)).PosDef) :
    Φ * (G * Φ).pinv = U_r * (G * U_r).pinv := by
  rw [hΦ, ← Matrix.mul_assoc G U_r B_r, pinv_mul_of_inv (leftInv_of_posDef hpos).1 hBr,
    ← Matrix.mul_assoc, Matrix.mul_assoc U_r, hBr, Matrix.mul_one]
private lemma exists_rankSVD_split {ℓ p r : ℕ} (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (hr : Φ.rank = r)
    (m : ℕ) : ∃ (U_r : Matrix (Fin ℓ) (Fin r) ℝ) (U_perp : Matrix (Fin ℓ) (Fin (ℓ - r)) ℝ)
      (B_r : Matrix (Fin r) (Fin p) ℝ), U_rᵀ * U_r = 1 ∧ U_perpᵀ * U_perp = 1 ∧
      U_rᵀ * U_perp = 0 ∧ U_r * U_rᵀ + U_perp * U_perpᵀ = 1 ∧ B_r * B_r.pinv = 1 ∧
      Φ = U_r * B_r ∧ Φ * Φ.pinv = U_r * U_rᵀ ∧
      MeasurePreserving (fun Z : Matrix (Fin m) (Fin ℓ) ℝ ↦ ((Z * U_r)ᵀ, (Z * U_perp)ᵀ))
        (stdGaussianMatrix m ℓ) ((stdGaussianMatrix r m).prod (stdGaussianMatrix (ℓ - r) m)) := by
  subst hr; set r := Φ.rank
  have sub_orth {a b : ℕ} {M : Matrix (Fin ℓ) (Fin a) ℝ} (hM : Mᵀ * M = 1) (e : Fin b → Fin a)
      (he : Function.Injective e) : (M.submatrix id e)ᵀ * M.submatrix id e = 1 := by
    ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, he.eq_iff] using
      congrFun (congrFun hM (e i)) (e j)
  have hr_ℓ : r ≤ ℓ := by simpa only [Fintype.card_fin] using Φ.rank_le_card_height
  have hm : r ≤ min ℓ p := le_min hr_ℓ (by simpa [Fintype.card_fin] using Φ.rank_le_card_width)
  let e := finCongr (Nat.add_sub_of_le hr_ℓ); let D := Matrix.canonicalFullSVD Φ
  have hD : D.IsFullSVD Φ := Matrix.isFullSVD_canonicalFullSVD Φ
  let Q_ℓ := D.U.submatrix id e; let U_r := Q_ℓ.submatrix id (Fin.castAdd (ℓ - r))
  let U_perp := Q_ℓ.submatrix id (Fin.natAdd r); let d_r (i : Fin r) := D.s (Fin.castLE hm i)
  let B_r : Matrix (Fin r) (Fin p) ℝ := Matrix.diagonal d_r * topRightSingularRows D r hm
  have hd_pos (i : Fin r) : 0 < d_r i :=
    (hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank (Fin.castLE hm i)).mpr i.2
  have hQ : Q_ℓᵀ * Q_ℓ = 1 := sub_orth ((Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hD.1) e e.injective
  have hUr : U_rᵀ * U_r = 1 := sub_orth hQ (Fin.castAdd _) fun _ _ h ↦ by simpa using h
  have hUp : U_perpᵀ * U_perp = 1 := sub_orth hQ (Fin.natAdd r) fun _ _ h ↦ by simpa using h
  have hQ_orth : Q_ℓ * Q_ℓᵀ = 1 := by
    rw [← (Matrix.mem_orthogonalGroup_iff (Fin ℓ) ℝ).mp hD.1]; ext a b
    simp only [Q_ℓ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e fun k ↦ D.U a k * D.U b k
  have hUr_Up : U_rᵀ * U_perp = 0 := by
    ext i j; have hne : Fin.castAdd (ℓ - r) i ≠ Fin.natAdd r j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simpa [U_r, U_perp, Matrix.mul_apply, Matrix.one_apply, hne] using
      congrFun (congrFun hQ (Fin.castAdd (ℓ - r) i)) (Fin.natAdd r j)
  have hproj_sum : U_r * U_rᵀ + U_perp * U_perpᵀ = 1 := by
    rw [← hQ_orth]; ext a b; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      U_r, U_perp, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp finSumFinEquiv (fun x ↦ Q_ℓ a x * Q_ℓ b x), Fintype.sum_sum_type]; rfl
  have hΦ_eq : Φ = U_r * B_r := by
    have hsq := frobenius_scaledLeftSingularCols_mul_sub_sq hD hm
    rw [PaperLib.Matrix.truncatedSVD_eq_self_of_rank_le le_rfl, sub_self, norm_zero,
      zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
    rw [← hsq, ← Matrix.mul_assoc]; congr 1; ext a i
    have h0 : e (Fin.castAdd (ℓ - r) i) = Fin.castLE (hm.trans (min_le_left ℓ p)) i := Fin.ext rfl
    simp [U_r, Q_ℓ, d_r, Matrix.mul_diagonal, h0, mul_comm]
  have hBrBt : B_r * B_rᵀ = Matrix.diagonal (fun i ↦ d_r i * d_r i) := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (topRightSingularRows D r hm),
      topRightSingularRows_mul_transpose hD hm, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  have hBr_pinv : B_r * B_r.pinv = 1 := (pinv_eq_of_posDef_mul_transpose
    (hBrBt ▸ Matrix.PosDef.diagonal fun i ↦ mul_pos (hd_pos i) (hd_pos i))).2.2.1
  have hΦ_proj : Φ * Φ.pinv = U_r * U_rᵀ := by
    rw [hΦ_eq, pinv_mul_of_inv (by rw [pinv_ut hUr, hUr]) hBr_pinv, ← Matrix.mul_assoc,
      Matrix.mul_assoc U_r, hBr_pinv, Matrix.mul_one, pinv_ut hUr]
  refine ⟨U_r, U_perp, B_r, hUr, hUp, hUr_Up, hproj_sum, hBr_pinv, hΦ_eq, hΦ_proj, ?_⟩
  convert (measurePreserving_splitRows_stdGaussianMatrix r (ℓ - r) m).comp
    ((measurePreserving_transpose_mul_stdGaussianMatrix (n := m) hQ).comp
      ⟨measurable_matTranspose, map_transpose_stdGaussianMatrix m ℓ⟩) using 1
  funext Z; refine Prod.ext ?_ ?_ <;> ext _ _ <;>
    simp [U_r, U_perp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, mul_comm]
private lemma mul_pinv_sketched_props {ℓ p r m : ℕ} {Φ : Matrix (Fin ℓ) (Fin p) ℝ}
    {U_r : Matrix (Fin ℓ) (Fin r) ℝ} {B_r : Matrix (Fin r) (Fin p) ℝ} (hUr : U_rᵀ * U_r = 1)
    (hBr : B_r * B_r.pinv = 1) (hΦ : Φ = U_r * B_r) {Z : Matrix (Fin m) (Fin ℓ) ℝ}
    (hpos : ((Z * U_r)ᵀ * (Z * U_r)).PosDef) : Φ * (Z * Φ).pinv = U_r * (Z * U_r).pinv ∧
      (Z * U_r).pinv * (Z * U_r) = 1 ∧
      ‖Φ * (Z * Φ).pinv‖ ^ 2 = (((Z * U_r)ᵀ * (Z * U_r))⁻¹).trace := by
  obtain ⟨hleft, hgram⟩ := leftInv_of_posDef hpos
  have hΦpinv := mul_sketched_pinv_eq_of_posDef hΦ hBr hpos; refine ⟨hΦpinv, hleft, ?_⟩
  rw [hΦpinv, frobenius_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc (Z * U_r).pinvᵀ,
    ← Matrix.mul_assoc U_rᵀ, hUr, Matrix.one_mul, Matrix.trace_mul_comm, hgram]
private abbrev SymMat (r : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)
private lemma meas_tr_inv (r : ℕ) :
    Measurable fun W : SymMat r ↦ (W : Matrix (Fin r) (Fin r) ℝ)⁻¹.trace := by
  simpa [Function.comp_def, coe_symmetricInv, Matrix.trace] using (Finset.measurable_sum _ fun i _ ↦
    selfAdjoint.measurable_coe_apply i i).comp measurable_symmetricInv
private lemma trace_inv_gram_stdGaussian {r m : ℕ} (hrm : r + 2 ≤ m) :
    Integrable (fun Ω₁ : Matrix (Fin r) (Fin m) ℝ ↦ ((Ω₁ * Ω₁ᵀ)⁻¹).trace) (stdGaussianMatrix r m) ∧
      ∫ Ω₁ : Matrix (Fin r) (Fin m) ℝ, ((Ω₁ * Ω₁ᵀ)⁻¹).trace ∂stdGaussianMatrix r m =
        (r : ℝ) / ((m : ℝ) - (r : ℝ) - 1) := by
  let d : ℕ := m - r; have hp : 2 ≤ d := by omega
  have hm_eq : (m : ℝ) = (r : ℝ) + d := by exact_mod_cast (Nat.add_sub_of_le (by omega)).symm
  let trL := (Matrix.traceLinearMap (Fin r) ℝ ℝ ∘ₗ (SymMat r).subtype).toContinuousLinearMap
  have hi := trL.integrable_comp (integrable_id_inverseWishartMeasure (p := r)
    (n := (r : ℝ) + d) Matrix.PosDef.one (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hp]))
  rw [inverseWishartMeasure_def, inv_one, integrable_map_measure
    trL.continuous.aestronglyMeasurable measurable_symmetricInv.aemeasurable] at hi
  have htr_w : Integrable (fun W : SymMat r ↦ (W : Matrix (Fin r) (Fin r) ℝ)⁻¹.trace)
      (nonsingularWishartMeasure ((r : ℝ) + d) 1) :=
    hi.congr (Eventually.of_forall fun W ↦ by simp [trL, coe_symmetricInv])
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := r) (n := m)
    (by omega); rw [hm_eq] at hmap
  have hint : Integrable (fun Ω₁ : Matrix (Fin r) (Fin m) ℝ ↦ ((Ω₁ * Ω₁ᵀ)⁻¹).trace)
      (stdGaussianMatrix r m) := by
    rw [← hmap] at htr_w; exact ((integrable_map_measure (meas_tr_inv r).aestronglyMeasurable
      (measurable_gramSym r m).aemeasurable).mp htr_w).congr
      (Eventually.of_forall fun _ ↦ by simp [coe_gramSym])
  have hint_eq := integral_map (μ := stdGaussianMatrix r m)
    (f := fun W : SymMat r ↦ (W : Matrix (Fin r) (Fin r) ℝ)⁻¹.trace)
    (measurable_gramSym r m).aemeasurable (meas_tr_inv r).aestronglyMeasurable
  rw [hmap] at hint_eq; refine ⟨hint, ?_⟩
  simpa [coe_gramSym, hm_eq, show (r : ℝ) + (d : ℝ) - (r : ℝ) - 1 = (d : ℝ) - 1 by ring]
    using hint_eq.symm.trans (integral_trace_inv_nonsingularWishartMeasure_one r hp)
private lemma frob_mul_mul_stdGaussian {q s m r : ℕ} (T : Matrix (Fin q) (Fin s) ℝ)
    (M : Matrix (Fin m) (Fin r) ℝ) :
    Integrable (fun G : Matrix (Fin s) (Fin m) ℝ ↦ ‖T * G * M‖ ^ 2) (stdGaussianMatrix s m) ∧
      ∫ G, ‖T * G * M‖ ^ 2 ∂stdGaussianMatrix s m = ‖T‖ ^ 2 * ‖M‖ ^ 2 := by
  let ν := matrixNormalMeasure 0 (T * Tᵀ) (Mᵀ * M)
  have hTT : (T * Tᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose T
  have hMM : (Mᵀ * M).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self M
  have hm : Measurable fun G : Matrix (Fin s) (Fin m) ℝ ↦ T * G * M := by fun_prop
  have hfrob : Measurable fun X : Matrix (Fin q) (Fin r) ℝ ↦ ‖X‖ ^ 2 := by fun_prop
  have hmap : (stdGaussianMatrix s m).map (fun G ↦ T * G * M) = ν := by
    simpa [ν, stdGaussianMatrix_def] using map_mul_mul_add_matrixNormalMeasure
      (M := 0) Matrix.PosSemidef.one Matrix.PosSemidef.one T M 0
  have hint_ij (i : Fin q) (j : Fin r) : Integrable (fun X : Matrix (Fin q) (Fin r) ℝ ↦ X i j ^ 2)
      ν := (memLp_apply_matrixNormalMeasure 0 (T * Tᵀ) (Mᵀ * M) i j 2).integrable_sq
  have hint_ν : Integrable (fun X : Matrix (Fin q) (Fin r) ℝ ↦ ‖X‖ ^ 2) ν := by
    simp_rw [frobenius_sq_eq_sum_sq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j
  have hcell (i : Fin q) (j : Fin r) : ∫ X, X i j ^ 2 ∂ν = (T * Tᵀ) i i * (Mᵀ * M) j j := by
    have hc := covariance_matrixNormalMeasure 0 hTT hMM i i j j
    rw [ProbabilityTheory.covariance_eq_sub (memLp_apply_matrixNormalMeasure 0 _ _ i j 2)
      (memLp_apply_matrixNormalMeasure 0 _ _ i j 2)] at hc
    simpa only [ν, Matrix.zero_apply, integral_apply_matrixNormalMeasure, mul_zero, sub_zero,
      Pi.mul_apply, sq] using hc
  refine ⟨(integrable_map_measure hfrob.aestronglyMeasurable hm.aemeasurable).mp
    (hmap.symm ▸ hint_ν), ?_⟩
  rw [← integral_map hm.aemeasurable hfrob.aestronglyMeasurable, hmap,
    funext frobenius_sq_eq_sum_sq,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j,
    ← Matrix.frobenius_norm_transpose T, frobenius_sq_eq_trace Tᵀ, Matrix.transpose_transpose,
    frobenius_sq_eq_trace M, Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_ij i j).trans
    (Finset.sum_congr rfl fun j _ ↦ hcell i j)
private lemma sketched_ls_aux {m ℓ p : ℕ} (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (hrm : Φ.rank + 2 ≤ m) :
    (Integrable (fun G ↦ ‖Φ * (G * Φ).pinv‖ ^ 2) (leftSketchMeasure m ℓ) ∧
      ∫ G, ‖Φ * (G * Φ).pinv‖ ^ 2 ∂leftSketchMeasure m ℓ =
        (m : ℝ) * (Φ.rank : ℝ) / ((m : ℝ) - (Φ.rank : ℝ) - 1)) ∧
    ∀ {q : ℕ} (Y : Matrix (Fin ℓ) (Fin q) ℝ),
      Integrable (fun G ↦ ‖Φ * ((G * Φ).pinv * (G * Y)) - Y‖ ^ 2) (leftSketchMeasure m ℓ) ∧
        ∫ G, ‖Φ * ((G * Φ).pinv * (G * Y)) - Y‖ ^ 2 ∂leftSketchMeasure m ℓ =
          (((m : ℝ) - 1) / ((m : ℝ) - (Φ.rank : ℝ) - 1)) * ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 := by
  set r := Φ.rank; obtain ⟨U_r, U_perp, B_r, hUr, hUp, hUrUp, hproj, hBr, hΦ, hΦproj, hmp_split⟩ :=
    exists_rankSVD_split Φ rfl m
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrm))
  have hden : (0 : ℝ) < m - r - 1 := by linarith [show (r : ℝ) + 2 ≤ m by exact_mod_cast hrm]
  let μ₁ := stdGaussianMatrix r m; let μ₂ := stdGaussianMatrix (ℓ - r) m
  obtain ⟨htr_int, htr_val⟩ := trace_inv_gram_stdGaussian (r := r) hrm
  have hms : MeasurableSet {Ω₁ : Matrix (Fin r) (Fin m) ℝ | (Ω₁ * Ω₁ᵀ).PosDef} :=
    (show {Ω₁ : Matrix (Fin r) (Fin m) ℝ | (Ω₁ * Ω₁ᵀ).PosDef} =
      gramSym ⁻¹' {W | (W : Matrix (Fin r) (Fin r) ℝ).PosDef} by ext Ω₁; simp [coe_gramSym]) ▸
      (isOpen_posDefMatrix r).measurableSet.preimage (measurable_gramSym r m)
  have hae_Z : ∀ᵐ Z ∂stdGaussianMatrix m ℓ, ((Z * U_r)ᵀ * (Z * U_r)).PosDef :=
    (ae_comp_mp hmp_split (hms.preimage measurable_fst)
      (ae_comp_mp (measurePreserving_fst (μ := μ₁) (ν := μ₂)) hms
        (ae_posDef_mul_transpose_stdGaussianMatrix (by omega)))).mono fun _ hZ ↦ by simpa using hZ
  refine ⟨?_, fun {q} Y ↦ ?_⟩
  · have hdom_Z : Integrable (fun Z : Matrix (Fin m) (Fin ℓ) ℝ ↦
        (((Z * U_r)ᵀ * (Z * U_r))⁻¹).trace) (stdGaussianMatrix m ℓ) := by
      simpa [Function.comp_def] using hmp_split.integrable_comp_of_integrable (htr_int.comp_fst μ₂)
    obtain ⟨hint_G, hval_G⟩ := leftSketch_pullback
      (f := fun G : Matrix (Fin m) (Fin ℓ) ℝ ↦ ‖Φ * (G * Φ).pinv‖ ^ 2) (by fun_prop)
      (hdom_Z.const_mul (m : ℝ)) (hae_Z.mono fun Z hZ ↦ by
        rw [Matrix.smul_mul, pinv_smul_of_ne_zero (inv_ne_zero hs.ne'), inv_inv,
          Matrix.mul_smul, norm_smul, Real.norm_of_nonneg hs.le, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg m), (mul_pinv_sketched_props hUr hBr hΦ hZ).2.2])
    have hmg : Measurable fun Ω₁ : Matrix (Fin r) (Fin m) ℝ ↦ ((Ω₁ * Ω₁ᵀ)⁻¹).trace := by
      simpa [Function.comp_def, coe_gramSym] using (meas_tr_inv r).comp (measurable_gramSym r m)
    have hpull := integral_comp_mp hmp_split
      (fun x : Matrix (Fin r) (Fin m) ℝ × Matrix (Fin (ℓ - r)) (Fin m) ℝ ↦ ((x.1 * x.1ᵀ)⁻¹).trace)
      (hmg.comp measurable_fst)
    simp only [Matrix.transpose_transpose] at hpull; refine ⟨hint_G, ?_⟩
    rw [hval_G, integral_const_mul, hpull, MeasureTheory.integral_prod _ (htr_int.comp_fst _)]
    simp only [integral_const, probReal_univ, one_smul, htr_val, mul_div_assoc']
  · set Y₁ := U_rᵀ * Y; set Y₂ := U_perpᵀ * Y; let T : Matrix (Fin q) (Fin (ℓ - r)) ℝ := Y₂ᵀ
    have hY : Y = U_r * Y₁ + U_perp * Y₂ := by
      simpa only [Y₁, Y₂, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc] using
        congrArg (· * Y) hproj.symm
    have hY₂ : ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 = ‖Y₂‖ ^ 2 := by
      have hres : Φ * (Φ.pinv * Y) - Y = -(U_perp * Y₂) := by
        nth_rw 2 [hY]; rw [← Matrix.mul_assoc, hΦproj, Matrix.mul_assoc U_r]; abel
      rw [hres, norm_neg, frobenius_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc Y₂ᵀ,
        ← Matrix.mul_assoc U_perpᵀ, hUp, Matrix.one_mul, ← frobenius_sq_eq_trace]
    have hae_pinv : ∀ᵐ Ω₁ ∂μ₁, ‖Ω₁.pinv‖ ^ 2 = ((Ω₁ * Ω₁ᵀ)⁻¹).trace :=
      (ae_posDef_mul_transpose_stdGaussianMatrix (k := r) (n := m) (by omega)).mono fun _ hΩ₁ ↦ by
        rw [frobenius_sq_eq_trace, (pinv_eq_of_posDef_mul_transpose hΩ₁).2.2.2]
    have hint_pinv : Integrable (fun Ω₁ : Matrix (Fin r) (Fin m) ℝ ↦ ‖Ω₁.pinv‖ ^ 2) μ₁ :=
      htr_int.congr (hae_pinv.mono fun _ h ↦ h.symm)
    have hmeas_prod : Measurable fun x : Matrix (Fin r) (Fin m) ℝ × Matrix (Fin (ℓ - r)) (Fin m) ℝ
        ↦ ‖T * x.2 * x.1.pinv‖ ^ 2 := by fun_prop
    have hint_prod : Integrable (fun x : Matrix (Fin r) (Fin m) ℝ × Matrix (Fin (ℓ - r)) (Fin m) ℝ
        ↦ ‖T * x.2 * x.1.pinv‖ ^ 2) (μ₁.prod μ₂) := by
      refine (integrable_prod_iff hmeas_prod.aestronglyMeasurable).mpr
        ⟨Eventually.of_forall fun Ω₁ : Matrix (Fin r) (Fin m) ℝ ↦
          (frob_mul_mul_stdGaussian T Ω₁.pinv).1, ?_⟩
      have hf : (fun Ω₁ : Matrix (Fin r) (Fin m) ℝ ↦ ∫ Ω₂, ‖‖T * Ω₂ * Ω₁.pinv‖ ^ 2‖ ∂μ₂) =
          fun Ω₁ ↦ ‖T‖ ^ 2 * ‖Ω₁.pinv‖ ^ 2 := funext fun Ω₁ ↦ by
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (frob_mul_mul_stdGaussian T Ω₁.pinv).2
      rw [hf]; exact hint_pinv.const_mul (‖T‖ ^ 2)
    have hval_prod : ∫ x, ‖T * x.2 * x.1.pinv‖ ^ 2 ∂(μ₁.prod μ₂) =
        ‖T‖ ^ 2 * ((r : ℝ) / ((m : ℝ) - (r : ℝ) - 1)) := by
      rw [MeasureTheory.integral_prod _ hint_prod, integral_congr_ae (Eventually.of_forall
        fun Ω₁ : Matrix (Fin r) (Fin m) ℝ ↦ (frob_mul_mul_stdGaussian T Ω₁.pinv).2),
        integral_const_mul, integral_congr_ae hae_pinv, htr_val]
    have hint_prod_Z := hmp_split.integrable_comp_of_integrable hint_prod
    obtain ⟨hint_G, hval_G⟩ := leftSketch_pullback
      (f := fun G : Matrix (Fin m) (Fin ℓ) ℝ ↦ ‖Φ * ((G * Φ).pinv * (G * Y)) - Y‖ ^ 2)
      (by fun_prop) (hint_prod_Z.add (integrable_const (‖Φ * (Φ.pinv * Y) - Y‖ ^ 2)))
      (hae_Z.mono fun Z hZ ↦ by
        obtain ⟨hΦpinv, hleft, _⟩ := mul_pinv_sketched_props hUr hBr hΦ hZ
        have hZY : Z * Y = (Z * U_r) * Y₁ + (Z * U_perp) * Y₂ := by
          simpa only [Matrix.mul_add, Matrix.mul_assoc] using congrArg (Z * ·) hY
        have hsc : (((Real.sqrt (m : ℝ))⁻¹ • Z) * Φ).pinv * (((Real.sqrt (m : ℝ))⁻¹ • Z) * Y) =
            (Z * Φ).pinv * (Z * Y) := by
          rw [Matrix.smul_mul, Matrix.smul_mul, pinv_smul_of_ne_zero (inv_ne_zero hs.ne'),
            inv_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
        have hdiff : Φ * ((Z * Φ).pinv * (Z * Y)) - Y =
            U_r * ((Z * U_r).pinv * ((Z * U_perp) * Y₂)) - U_perp * Y₂ := by
          rw [← Matrix.mul_assoc Φ, hΦpinv]; conv_lhs => rhs; rw [hY]
          rw [hZY, Matrix.mul_assoc U_r, Matrix.mul_add, ← Matrix.mul_assoc (Z * U_r).pinv, hleft,
            Matrix.one_mul, Matrix.mul_add]; abel
        have htr : ‖(Z * U_r).pinv * ((Z * U_perp) * Y₂)‖ ^ 2 =
            ‖T * (Z * U_perp)ᵀ * ((Z * U_r)ᵀ).pinv‖ ^ 2 := by
          simp only [← Matrix.frobenius_norm_transpose ((Z * U_r).pinv * _), T,
            Matrix.transpose_mul, ← pinv_tr, Matrix.mul_assoc]
        simp only [Pi.add_apply, Function.comp_apply]
        rw [hsc, hdiff, frobenius_orth_sub_sq hUr hUp hUrUp, htr, hY₂])
    refine ⟨hint_G, ?_⟩; simp only [Pi.add_apply] at hval_G
    have hT : ‖T‖ ^ 2 = ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose, hY₂]
    rw [hval_G, integral_add hint_prod_Z (integrable_const _),
      show (∫ Z, ((fun x ↦ ‖T * x.2 * x.1.pinv‖ ^ 2) ∘ fun Z ↦ ((Z * U_r)ᵀ, (Z * U_perp)ᵀ)) Z
        ∂stdGaussianMatrix m ℓ) = ∫ x, ‖T * x.2 * x.1.pinv‖ ^ 2 ∂(μ₁.prod μ₂) from
          integral_comp_mp hmp_split _ hmeas_prod,
      hval_prod, hT, integral_const, probReal_univ, one_smul]
    field_simp [hden.ne']; ring
/-- Integrability of `‖Φ * (G * Φ)†‖_F²` under `leftSketchMeasure m ℓ` when `Φ.rank + 2 ≤ m`.
-/
theorem integrable_frobenius_mul_pinv_leftSketchMeasure {m ℓ p : ℕ} (Φ : Matrix (Fin ℓ) (Fin p) ℝ)
    (hrm : Φ.rank + 2 ≤ m) : Integrable (fun G ↦ ‖Φ * (G * Φ).pinv‖ ^ 2) (leftSketchMeasure m ℓ) :=
  (sketched_ls_aux Φ hrm).1.1
/-- Exact Gaussian sketched pseudoinverse Frobenius expectation under standard Lean axioms. -/
theorem integral_frobenius_mul_pinv_leftSketchMeasure {m ℓ p : ℕ} (Φ : Matrix (Fin ℓ) (Fin p) ℝ)
    (hrm : Φ.rank + 2 ≤ m) : ∫ G, ‖Φ * (G * Φ).pinv‖ ^ 2 ∂leftSketchMeasure m ℓ =
      (m : ℝ) * (Φ.rank : ℝ) / ((m : ℝ) - (Φ.rank : ℝ) - 1) := (sketched_ls_aux Φ hrm).1.2
/-- Integrability of `‖Φ * ((G * Φ)† * (G * Y)) - Y‖_F²` under `leftSketchMeasure m ℓ` when
`Φ.rank + 2 ≤ m`. -/
theorem integrable_frobenius_sketchedLeastSquares_sub_sq {m ℓ p q : ℕ}
    (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (Y : Matrix (Fin ℓ) (Fin q) ℝ) (hrm : Φ.rank + 2 ≤ m) :
    Integrable (fun G ↦ ‖Φ * ((G * Φ).pinv * (G * Y)) - Y‖ ^ 2) (leftSketchMeasure m ℓ) :=
  ((sketched_ls_aux Φ hrm).2 Y).1
/-- Exact Gaussian unquantized sketched LS residual expectation under standard Lean axioms. -/
theorem integral_frobenius_sketchedLeastSquares_sub_sq {m ℓ p q : ℕ}
    (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (Y : Matrix (Fin ℓ) (Fin q) ℝ) (hrm : Φ.rank + 2 ≤ m) :
    ∫ G, ‖Φ * ((G * Φ).pinv * (G * Y)) - Y‖ ^ 2 ∂leftSketchMeasure m ℓ =
      (((m : ℝ) - 1) / ((m : ℝ) - (Φ.rank : ℝ) - 1)) * ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 :=
  ((sketched_ls_aux Φ hrm).2 Y).2
/-! ### 3. Sharp repaired quantized sketched least-squares bounds and right-sketching form -/
/-- Expected least-squares lower bound whenever integrable under standard Lean axioms. -/
theorem frobenius_pinv_mul_sub_sq_le_integral_sketchedQuantizedLSSol {m ℓ p q B : ℕ} {R : ℝ}
    (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (Y : Matrix (Fin ℓ) (Fin q) ℝ)
    (hint : Integrable (fun z ↦ ‖Φ * sketchedQuantizedLSSol R B Φ Y z.1 z.2 - Y‖ ^ 2)
      ((leftSketchMeasure m ℓ).prod (matrixDitherMeasure m q))) :
    ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 ≤ ∫ z, ‖Φ * sketchedQuantizedLSSol R B Φ Y z.1 z.2 - Y‖ ^ 2
      ∂((leftSketchMeasure m ℓ).prod (matrixDitherMeasure m q)) := by
  simpa [integral_const, probReal_univ] using integral_mono (integrable_const _) hint fun z ↦
    frobenius_pinv_mul_sub_sq_le_sketchedQuantizedLSSol R B Φ Y z.1 z.2
/-- Expected error bounds on a measurable unsaturation event under standard Lean axioms. -/
theorem sketchedLeastSquares_quantized_indicator_bounds {m ℓ p q B : ℕ} {R : ℝ} (hR : 0 < R)
    (hB : 1 ≤ B) (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (Y : Matrix (Fin ℓ) (Fin q) ℝ)
    (hrm : Φ.rank + 2 ≤ m) {Q : Set (Matrix (Fin m) (Fin ℓ) ℝ)} (hQ_meas : MeasurableSet Q)
    (hQ : ∀ G ∈ Q, (G * Y).entryMaxNorm ≤ R) :
    let μ := (leftSketchMeasure m ℓ).prod (matrixDitherMeasure m q)
    let err := fun z : Matrix (Fin m) (Fin ℓ) ℝ × Matrix (Fin m) (Fin q) ℝ ↦
      Q.indicator (fun G ↦ ‖Φ * sketchedQuantizedLSSol R B Φ Y G z.2 - Y‖ ^ 2) z.1
    Integrable err μ ∧ (leftSketchMeasure m ℓ).real Q * ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 ≤ ∫ z, err z ∂μ ∧
      ∫ z, err z ∂μ ≤ (((m : ℝ) - 1) / ((m : ℝ) - (Φ.rank : ℝ) - 1)) * ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 +
        (q : ℝ) * (quantStep R B ^ 2 / 4) *
          ((m : ℝ) * (Φ.rank : ℝ) / ((m : ℝ) - (Φ.rank : ℝ) - 1)) := by
  intro μ err; have hint_res := integrable_frobenius_sketchedLeastSquares_sub_sq Φ Y hrm
  have hint_pinv := integrable_frobenius_mul_pinv_leftSketchMeasure Φ hrm
  have hmeas_ind : Measurable err := measurable_indicator_fst hQ_meas
    (fun z : _ × _ ↦ ‖Φ * sketchedQuantizedLSSol R B Φ Y z.1 z.2 - Y‖ ^ 2) (by fun_prop)
  have hint_ind : Integrable err μ := by
    let cE : ℝ := (m : ℝ) * (q : ℝ) * quantStep R B ^ 2
    have hdom_G : Integrable (fun G : Matrix (Fin m) (Fin ℓ) ℝ ↦
        2 * ‖Φ * ((G * Φ).pinv * (G * Y)) - Y‖ ^ 2 + (2 * cE) * ‖Φ * (G * Φ).pinv‖ ^ 2)
        (leftSketchMeasure m ℓ) := (hint_res.const_mul 2).add (hint_pinv.const_mul (2 * cE))
    refine (hdom_G.comp_fst (matrixDitherMeasure m q)).mono' hmeas_ind.aestronglyMeasurable
      (Eventually.of_forall fun ⟨G, U⟩ ↦ ?_)
    by_cases hG : G ∈ Q
    · dsimp only [err]; rw [Set.indicator_of_mem hG, Real.norm_of_nonneg (sq_nonneg _)]
      let M₀ := Φ * ((G * Φ).pinv * (G * Y)) - Y; let N₀ := Φ * (G * Φ).pinv
      let E₀ := ditheredMatrixQuant R B (G * Y) U - G * Y
      have hsplit : Φ * sketchedQuantizedLSSol R B Φ Y G U - Y = M₀ + N₀ * E₀ := by
        simp only [sketchedQuantizedLSSol_def, M₀, N₀, E₀, Matrix.mul_sub, Matrix.mul_assoc]; abel
      have hE_sq : ‖E₀‖ ^ 2 ≤ cE := by
        rw [frobenius_sq_eq_sum_sq]; refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
          fun j _ ↦ (?_ : E₀ i j ^ 2 ≤ quantStep R B ^ 2)).trans_eq (by simp [cE, mul_assoc])
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_ditheredMatrixQuant_sub_apply_le hR hB (hQ G hG) U i j) 2
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul N₀ E₀) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le M₀ (N₀ * E₀)) 2
      rw [mul_pow] at h1; rw [hsplit]; dsimp only [M₀, N₀] at h1 h2 ⊢
      nlinarith [sq_nonneg ‖Φ * (G * Φ).pinv‖,
        sq_nonneg (‖Φ * ((G * Φ).pinv * (G * Y)) - Y‖ - ‖(Φ * (G * Φ).pinv) * E₀‖)]
    · dsimp only [err]; rw [Set.indicator_of_notMem hG, norm_zero]; dsimp only [cE]; positivity
  refine ⟨hint_ind, ?_, ?_⟩
  · have mp1 := measurePreserving_fst (μ := leftSketchMeasure m ℓ) (ν := matrixDitherMeasure m q)
    rw [← smul_eq_mul, ← integral_indicator_const _ hQ_meas,
      ← integral_comp_mp mp1 _ (measurable_const.indicator hQ_meas)]
    exact integral_mono (mp1.integrable_comp_of_integrable
      ((integrable_const _).indicator hQ_meas)) hint_ind fun ⟨G, U⟩ ↦ by
      by_cases hG : G ∈ Q <;> simp [err, hG, frobenius_pinv_mul_sub_sq_le_sketchedQuantizedLSSol]
  · rw [MeasureTheory.integral_prod _ hint_ind]; let cQ : ℝ := (q : ℝ) * (quantStep R B ^ 2 / 4)
    have hdom_rhs : Integrable (fun G : Matrix (Fin m) (Fin ℓ) ℝ ↦
        ‖Φ * ((G * Φ).pinv * (G * Y)) - Y‖ ^ 2 + cQ * ‖Φ * (G * Φ).pinv‖ ^ 2)
        (leftSketchMeasure m ℓ) := hint_res.add (hint_pinv.const_mul cQ)
    refine (integral_mono hint_ind.integral_prod_left hdom_rhs fun G ↦ ?_).trans_eq ?_
    · dsimp only [err]; by_cases hG : G ∈ Q
      · simp_rw [Set.indicator_of_mem hG, show ∀ U, Φ * sketchedQuantizedLSSol R B Φ Y G U - Y =
            (Φ * ((G * Φ).pinv * (G * Y)) - Y) +
              (Φ * (G * Φ).pinv) * (ditheredMatrixQuant R B (G * Y) U - G * Y) from fun U ↦ by
            simp only [sketchedQuantizedLSSol_def, Matrix.mul_sub, Matrix.mul_assoc]; abel]
        rw [integral_frobenius_add_mul_ditheredMatrixQuant_sub_sq hR hB (hQ G hG)]
        have := integral_frobenius_mul_ditheredMatrixQuant_sub_sq_le hR hB (hQ G hG)
          (Φ * (G * Φ).pinv); dsimp only [cQ]; linarith
      · simp_rw [Set.indicator_of_notMem hG]; rw [integral_zero]; dsimp only [cQ]; positivity
    · rw [integral_add hint_res (hint_pinv.const_mul cQ), integral_const_mul,
        integral_frobenius_sketchedLeastSquares_sub_sq Φ Y hrm,
        integral_frobenius_mul_pinv_leftSketchMeasure Φ hrm]
/-- Repaired quantized sketched LS error bounds under standard Lean axioms. -/
theorem sketchedLeastSquares_quantized_error_repaired {m ℓ p q B : ℕ} {R : ℝ} (hR : 0 < R)
    (hB : 1 ≤ B) (Φ : Matrix (Fin ℓ) (Fin p) ℝ) (Y : Matrix (Fin ℓ) (Fin q) ℝ)
    (hrm : Φ.rank + 2 ≤ m) :
    let Q_unsat : Set (Matrix (Fin m) (Fin ℓ) ℝ) := {G | (G * Y).entryMaxNorm ≤ R}
    let μ := (leftSketchMeasure m ℓ).prod (matrixDitherMeasure m q)
    MeasurableSet Q_unsat ∧ Integrable (fun z ↦ Q_unsat.indicator
      (fun G ↦ ‖Φ * sketchedQuantizedLSSol R B Φ Y G z.2 - Y‖ ^ 2) z.1) μ ∧
      (leftSketchMeasure m ℓ).real Q_unsat * ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 ≤
        ∫ z, Q_unsat.indicator (fun G ↦ ‖Φ * sketchedQuantizedLSSol R B Φ Y G z.2 - Y‖ ^ 2) z.1 ∂μ ∧
      ∫ z, Q_unsat.indicator (fun G ↦ ‖Φ * sketchedQuantizedLSSol R B Φ Y G z.2 - Y‖ ^ 2) z.1 ∂μ ≤
        (((m : ℝ) - 1) / ((m : ℝ) - (Φ.rank : ℝ) - 1)) * ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 +
          (q : ℝ) * (quantStep R B ^ 2 / 4) *
            ((m : ℝ) * (Φ.rank : ℝ) / ((m : ℝ) - (Φ.rank : ℝ) - 1)) := by
  intro Q_unsat μ
  have hQ_meas : MeasurableSet Q_unsat :=
    measurableSet_le (Matrix.continuous_entryMaxNorm.measurable.comp (by fun_prop)) measurable_const
  exact ⟨hQ_meas, sketchedLeastSquares_quantized_indicator_bounds hR hB Φ Y hrm hQ_meas fun _ h ↦ h⟩
private lemma rightSketch_aux {n d m k B : ℕ} {R : ℝ} (A : Matrix (Fin n) (Fin d) ℝ)
    (hkm : k + 2 ≤ m) (hR : 0 < R) (hB : 1 ≤ B) {Q : Set (Matrix (Fin d) (Fin m) ℝ)}
    (hQ_meas : MeasurableSet Q) (hQ : ∀ S ∈ Q, (A * S).entryMaxNorm ≤ R) :
    let μ := (scaledSketchMeasure d m).prod (matrixDitherMeasure n m)
    let errS := fun z : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ↦ Q.indicator
      (fun S ↦ ‖ditheredMatrixQuant R B (A * S) z.2 *
        (ditheredMatrixQuant R B (A * S) z.2).pinv * A - A‖ ^ 2) z.1
    Integrable errS μ ∧ ∫ z, errS z ∂μ ≤ (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 +
      (n : ℝ) * (quantStep R B ^ 2 / 4) * ((m : ℝ) * (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1)) := by
  intro μ errS; let Φ : Matrix (Fin d) (Fin n) ℝ := (A.truncatedSVD k)ᵀ; let Y := Aᵀ
  have hrk : Φ.rank ≤ k := (Matrix.rank_transpose _).trans_le (Matrix.rank_truncatedSVD_le A k)
  let Q' : Set (Matrix (Fin m) (Fin d) ℝ) := Matrix.transpose ⁻¹' Q
  obtain ⟨hint_left, _, hub_left⟩ := sketchedLeastSquares_quantized_indicator_bounds hR hB Φ Y
    (by omega) (hQ_meas.preimage measurable_matTranspose) fun G h ↦ by
      rw [← Matrix.entryMaxNorm_transpose]; simpa [Y, Matrix.transpose_mul] using hQ Gᵀ h
  have hmp_prod := MeasurePreserving.prod
    ⟨measurable_matTranspose (a := d) (b := m), map_transpose_scaledSketchMeasure d m⟩
    ⟨measurable_matTranspose (a := n) (b := m), map_transpose_matrixDitherMeasure n m⟩
  have hdom := hmp_prod.integrable_comp_of_integrable hint_left
  have hmeas_lhs : Measurable errS := measurable_indicator_fst hQ_meas (fun z : _ × _ ↦
    ‖ditheredMatrixQuant R B (A * z.1) z.2 *
      (ditheredMatrixQuant R B (A * z.1) z.2).pinv * A - A‖ ^ 2) (by fun_prop)
  have hpt : ∀ z : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ, errS z ≤
      Q'.indicator (fun G ↦ ‖Φ * sketchedQuantizedLSSol R B Φ Y G z.2ᵀ - Y‖ ^ 2) z.1ᵀ := by
    rintro ⟨S, U⟩; dsimp only [errS]; by_cases hS : S ∈ Q
    · rw [Set.indicator_of_mem hS, Set.indicator_of_mem (show Sᵀ ∈ Q' from hS)]
      let L := ditheredMatrixQuant R B (A * S) U
      have hls := (Matrix.mul_assoc L L.pinv A).symm ▸ Matrix.isMatrixLeastSquaresSol_pinv_mul L A
        ((A.truncatedSVD k * S).pinv * A.truncatedSVD k)
      have hLQ : Lᵀ = ditheredMatrixQuant R B (Sᵀ * Y) Uᵀ := by
        ext _ _; simp only [L, Y, ← Matrix.transpose_mul A S, Matrix.transpose_apply,
          ditheredMatrixQuant_apply]
      rw [← Matrix.frobenius_norm_transpose (L * _ - A),
        show (L * ((A.truncatedSVD k * S).pinv * A.truncatedSVD k) - A)ᵀ =
          Φ * sketchedQuantizedLSSol R B Φ Y Sᵀ Uᵀ - Y by
          simp only [Φ, Y, Matrix.transpose_sub, Matrix.transpose_mul, ← pinv_tr, hLQ,
            sketchedQuantizedLSSol_def, Matrix.mul_assoc]] at hls
      exact pow_le_pow_left₀ (norm_nonneg _) hls 2
    · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem (show Sᵀ ∉ Q' from hS)]
  have hint_lhs : Integrable errS μ := hdom.mono' hmeas_lhs.aestronglyMeasurable
    (Eventually.of_forall fun z ↦
      (Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)).trans_le (hpt z))
  have hmeas_q' := measurable_indicator_fst (hQ_meas.preimage measurable_matTranspose)
    (fun w : _ × _ ↦ ‖Φ * sketchedQuantizedLSSol R B Φ Y w.1 w.2 - Y‖ ^ 2) (by fun_prop)
  refine ⟨hint_lhs, ((integral_mono hint_lhs hdom hpt).trans
    ((integral_comp_mp hmp_prod _ hmeas_q').trans_le hub_left)).trans ?_⟩
  have hrkR : (Φ.rank : ℝ) ≤ k := Nat.cast_le.mpr hrk
  have hden_k : 0 < (m : ℝ) - k - 1 := by linarith [show (k : ℝ) + 2 ≤ m by exact_mod_cast hkm]
  have hden_le : (m : ℝ) - k - 1 ≤ (m : ℝ) - Φ.rank - 1 := by linarith
  have hr : ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 ≤ ‖A.truncatedSVD k - A‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (Matrix.isMatrixLeastSquaresSol_pinv_mul Φ Y 1) 2).trans_eq
      (by simp [Φ, Y, ← Matrix.transpose_sub, Matrix.frobenius_norm_transpose])
  have c1 : ((m : ℝ) - 1) / ((m : ℝ) - Φ.rank - 1) ≤ 1 + oversamplingRatio k m :=
    (div_le_div_of_nonneg_left (by linarith) hden_k hden_le).trans_eq
      (by rw [oversamplingRatio_def]; field_simp [hden_k.ne']; ring)
  have c2 : (m : ℝ) * Φ.rank / ((m : ℝ) - Φ.rank - 1) ≤ (m : ℝ) * k / ((m : ℝ) - k - 1) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrkR (Nat.cast_nonneg m)) hden_k hden_le
  exact add_le_add (mul_le_mul c1 hr (sq_nonneg _) (by rw [oversamplingRatio_def]; positivity))
    (mul_le_mul_of_nonneg_left c2 (by positivity))
/-- Integrability of the indicator-restricted squared Frobenius residual
`‖Q(A * S) * (Q(A * S)† * A) - A‖_F²` over
`(scaledSketchMeasure d m).prod (matrixDitherMeasure n m)`. -/
theorem integrable_indicator_ditheredMatrixQuant_pinv_mul_sub_sq {n d m k B : ℕ} {R : ℝ}
    (A : Matrix (Fin n) (Fin d) ℝ) (hkm : k + 2 ≤ m) (hR : 0 < R) (hB : 1 ≤ B)
    {Q : Set (Matrix (Fin d) (Fin m) ℝ)} (hQ_meas : MeasurableSet Q)
    (hQ : ∀ S ∈ Q, (A * S).entryMaxNorm ≤ R) :
    Integrable (fun z ↦ Q.indicator (fun S ↦ ‖ditheredMatrixQuant R B (A * S) z.2 *
      (ditheredMatrixQuant R B (A * S) z.2).pinv * A - A‖ ^ 2) z.1)
      ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)) :=
  (rightSketch_aux A hkm hR hB hQ_meas hQ).1
/-- Right-sketching form of repaired quantized sketched LS bound under standard Lean axioms. -/
theorem integral_indicator_ditheredMatrixQuant_pinv_mul_sub_sq_le {n d m k B : ℕ} {R : ℝ}
    (A : Matrix (Fin n) (Fin d) ℝ) (hkm : k + 2 ≤ m) (hR : 0 < R) (hB : 1 ≤ B)
    {Q : Set (Matrix (Fin d) (Fin m) ℝ)} (hQ_meas : MeasurableSet Q)
    (hQ : ∀ S ∈ Q, (A * S).entryMaxNorm ≤ R) :
    ∫ z, Q.indicator (fun S ↦ ‖ditheredMatrixQuant R B (A * S) z.2 *
        (ditheredMatrixQuant R B (A * S) z.2).pinv * A - A‖ ^ 2) z.1
      ∂((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)) ≤
      (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 +
        (n : ℝ) * (quantStep R B ^ 2 / 4) * ((m : ℝ) * (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1)) :=
  (rightSketch_aux A hkm hR hB hQ_meas hQ).2
/-! ### 4. Compiling counterexample to unrepaired bound and non-vacuity witness -/
private lemma firstBasisCol_props {k : ℕ} (Φ : Matrix (Fin (k + 1)) (Fin 1) ℝ)
    (hΦ : Φ = Matrix.of fun i _ ↦ if i = 0 then 1 else 0) : Φ.rank = 1 ∧ Φ.pinv = Φᵀ ∧
      ‖Φ.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧ Φ.minSingularValue = 1 ∧
      Φ.minPosSingularValue = 1 := by
  have hΦtΦ : Φᵀ * Φ = 1 := by
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp [hΦ, Matrix.mul_apply]
  let D₁ : Matrix.CompactSVD (k + 1) 1 1 := ⟨Φ, fun _ ↦ 1, 1⟩
  have h0 : 0 < min (k + 1) 1 := Nat.lt_min.mpr ⟨Nat.succ_pos k, one_pos⟩
  have hcomp : D₁.IsCompactSVD Φ := ⟨Matrix.isOrthonormalCols_iff.mpr hΦtΦ,
    Matrix.isOrthonormalCols_iff.mpr (by simp [D₁]), fun _ ↦ zero_le_one, by
      ext i j; rw [Subsingleton.elim j 0]; simp [D₁, hΦ, Matrix.CompactSVD.eval_apply]⟩
  have hmin_eq : (1 : ℕ) = min (k + 1) 1 := (Nat.min_eq_right (Nat.succ_pos k)).symm
  have ht : (D₁.castRank hmin_eq).IsOrderedThinSVD Φ := ⟨hcomp.castRank hmin_eq, antitone_const⟩
  have hrank : Φ.rank = 1 := by rw [← ht.card_pos_eq_rank]; simp [D₁]
  have hsv0 : Φ.toEuclideanLin.singularValues 0 = 1 := by
    simpa [D₁] using (ht.singularValues_eq ⟨0, h0⟩).symm
  exact ⟨hrank, pinv_ut hΦtΦ, by simpa [D₁] using (ht.singularValues_zero_eq_l2_opNorm h0).symm,
    by simpa [Matrix.minSingularValue_def] using hsv0,
    by simpa [Matrix.minPosSingularValue_def, hrank] using hsv0⟩
/-- Counterexample (`ℓ = 8, m = 3, R = B = 1`) with error `3 > 9 / 4` under standard Lean axioms. -/
theorem counterexample_sketchedLeastSquares_unrepaired :
    let Φ : Matrix (Fin 8) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Y : Matrix (Fin 8) (Fin 1) ℝ := 0; let R : ℝ := 1; let B : ℕ := 1
    let μ := (leftSketchMeasure 3 8).prod (matrixDitherMeasure 3 1)
    let unrepRHS : ℝ := (((3 : ℝ) - 1) / ((3 : ℝ) - (Φ.rank : ℝ) - 1)) * ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2
      + (1 : ℝ) * (quantStep R B ^ 2 / 4) * (‖Φ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 /
        Φ.minSingularValue ^ 2) * ((3 : ℝ) ^ 2 / ((8 : ℝ) - 3 - 1))
    (0 < R ∧ 1 ≤ B ∧ ∀ G : Matrix (Fin 3) (Fin 8) ℝ, (G * Y).entryMaxNorm ≤ R) ∧
      (Φ.rank = 1 ∧ 0 < (3 : ℝ) - (Φ.rank : ℝ) - 1 ∧ 0 < (8 : ℝ) - 3 - 1) ∧
      (‖Φ.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
        Φ.minSingularValue = 1 ∧ Φ.minPosSingularValue = 1) ∧
      (∫ z, ‖Φ * sketchedQuantizedLSSol R B Φ Y z.1 z.2 - Y‖ ^ 2 ∂μ = 3) ∧ unrepRHS = 9 / 4 ∧
      ¬ ((3 : ℝ) ≤ 9 / 4) ∧ ¬ (∫ z, ‖Φ * sketchedQuantizedLSSol R B Φ Y z.1 z.2 - Y‖ ^ 2 ∂μ ≤
        unrepRHS) := by
  intro Φ Y R B μ rhs; obtain ⟨hrank, _, hop, hmin, hminp⟩ := firstBasisCol_props Φ rfl
  have hrm : Φ.rank + 2 ≤ 3 := by omega
  have hQu : {G : Matrix (Fin 3) (Fin 8) ℝ | (G * Y).entryMaxNorm ≤ R} = univ := by
    ext G; simp [Y, R]
  have hint_univ : Integrable (fun z : _ × _ ↦
      ‖Φ * sketchedQuantizedLSSol R B Φ Y z.1 z.2 - Y‖ ^ 2) μ := by
    simpa [hQu, R, B] using
      (sketchedLeastSquares_quantized_error_repaired one_pos le_rfl Φ Y hrm).2.1
  have hqstep : quantStep R B = 2 := by simp [quantStep_def, R, B]; norm_num
  have hlhs : ∫ z, ‖Φ * sketchedQuantizedLSSol R B Φ Y z.1 z.2 - Y‖ ^ 2 ∂μ = 3 := by
    rw [MeasureTheory.integral_prod _ hint_univ]
    have hfib (G : Matrix (Fin 3) (Fin 8) ℝ) :
        (∫ U, ‖Φ * sketchedQuantizedLSSol R B Φ Y G U - Y‖ ^ 2 ∂matrixDitherMeasure 3 1) =
          ‖Φ * (G * Φ).pinv‖ ^ 2 := by
      simp_rw [sketchedQuantizedLSSol_def, Y, Matrix.mul_zero, sub_zero, ← Matrix.mul_assoc]
      rw [integral_frobenius_mul_ditheredMatrixQuant_zero_sq one_pos le_rfl, hqstep]; ring
    rw [integral_congr_ae (Eventually.of_forall hfib),
      integral_frobenius_mul_pinv_leftSketchMeasure Φ hrm, hrank]; norm_num
  have hrhs : rhs = 9 / 4 := by
    simp only [rhs, Y, Matrix.mul_zero, sub_zero, norm_zero, hrank, hop, hmin, hqstep]; norm_num
  exact ⟨⟨one_pos, le_rfl, fun _ ↦ by simp [Y, R]⟩,
    ⟨hrank, by rw [hrank]; norm_num, by norm_num⟩, ⟨hop, hmin, hminp⟩, hlhs, hrhs, by norm_num,
    by rw [hlhs, hrhs]; norm_num⟩
/-- Non-degenerate witness (`ℓ = 4, m = 3, R = 2, B = 1`) under standard Lean axioms. -/
theorem exists_sketchedLeastSquares_repaired_witness :
    ∃ (Φ : Matrix (Fin 4) (Fin 1) ℝ) (Y : Matrix (Fin 4) (Fin 1) ℝ),
      let Q_unsat : Set (Matrix (Fin 3) (Fin 4) ℝ) := {G | (G * Y).entryMaxNorm ≤ 2}
      let μ := (leftSketchMeasure 3 4).prod (matrixDitherMeasure 3 1)
      Φ ≠ 0 ∧ Y ≠ 0 ∧ Φ.rank = 1 ∧ Φ.rank + 2 ≤ 3 ∧ ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 = 1 ∧
      3 / 4 ≤ (leftSketchMeasure 3 4).real Q_unsat ∧
      (leftSketchMeasure 3 4).real Q_unsat * ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 ≤
        ∫ z, Q_unsat.indicator (fun G ↦ ‖Φ * sketchedQuantizedLSSol 2 1 Φ Y G z.2 - Y‖ ^ 2) z.1 ∂μ ∧
      ∫ z, Q_unsat.indicator (fun G ↦ ‖Φ * sketchedQuantizedLSSol 2 1 Φ Y G z.2 - Y‖ ^ 2) z.1 ∂μ ≤
        14 := by
  let Φ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Y : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  refine ⟨Φ, Y, ?_⟩; intro Q_unsat μ
  obtain ⟨hrank, hΦ_pinv, _, _, _⟩ := firstBasisCol_props Φ rfl
  have hΦ_ne : Φ ≠ 0 := fun h ↦ by simpa [Φ] using congrFun (congrFun h 0) 0
  have hY_ne : Y ≠ 0 := fun h ↦ by simpa [Y] using congrFun (congrFun h 1) 0
  have hΦtY : Φᵀ * Y = 0 := by
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp [Φ, Y, Matrix.mul_apply]
  have hres_sq : ‖Φ * (Φ.pinv * Y) - Y‖ ^ 2 = 1 := by
    rw [hΦ_pinv, hΦtY, Matrix.mul_zero, zero_sub, norm_neg, frobenius_sq_eq_sum_sq]; simp [Y]
  have hY_sq : ‖Y‖ ^ 2 = 1 := by rw [frobenius_sq_eq_sum_sq]; simp [Y]
  obtain ⟨hQ_meas, _, hlow, hhigh⟩ := sketchedLeastSquares_quantized_error_repaired
    (m := 3) (R := 2) (B := 1) two_pos le_rfl Φ Y (by omega)
  have hGY (G : Matrix (Fin 3) (Fin 4) ℝ) : ‖G * Y‖ ^ 2 = ∑ i : Fin 3, G i 1 ^ 2 := by
    rw [frobenius_sq_eq_sum_sq]; simp [Y, Matrix.mul_apply]
  have hprob : 3 / 4 ≤ (leftSketchMeasure 3 4).real Q_unsat := by
    have hint_GY : Integrable (fun G : Matrix (Fin 3) (Fin 4) ℝ ↦ ‖G * Y‖ ^ 2)
        (leftSketchMeasure 3 4) := by
      simp_rw [hGY, leftSketchMeasure_eq_matrixNormalMeasure]; exact integrable_finsetSum _
        fun i _ ↦ (memLp_apply_matrixNormalMeasure 0 _ 1 i 1 2).integrable_sq
    have hexp_GY : ∫ G, ‖G * Y‖ ^ 2 ∂leftSketchMeasure 3 4 = 1 := by
      rw [← integral_comp_mp ⟨measurable_matTranspose (a := 4) (b := 3),
        map_transpose_scaledSketchMeasure 4 3⟩ (fun G ↦ ‖G * Y‖ ^ 2) (by fun_prop)]
      simp_rw [← Matrix.frobenius_norm_transpose (_ * Y), Matrix.transpose_mul,
        Matrix.transpose_transpose]
      rw [integral_frobenius_mul_scaledSketchMeasure (by decide) Yᵀ,
        Matrix.frobenius_norm_transpose, hY_sq]
    have hsub : Q_unsatᶜ ⊆ {G : Matrix (Fin 3) (Fin 4) ℝ | (4 : ℝ) ≤ ‖G * Y‖ ^ 2} := fun G hG ↦ by
      have ⟨i, j, hij⟩ : ∃ i j, 2 < |(G * Y) i j| := by
        by_contra! h; exact hG ((Matrix.entryMaxNorm_le_iff _).mpr ⟨by norm_num, h⟩)
      rw [Subsingleton.elim j 0, show |(G * Y) i 0| = |G i 1| by simp [Y, Matrix.mul_apply]] at hij
      exact (by nlinarith [sq_abs (G i 1), abs_nonneg (G i 1)] : 4 ≤ G i 1 ^ 2).trans
        ((Finset.single_le_sum (fun a _ ↦ sq_nonneg (G a 1)) (Finset.mem_univ i)).trans_eq
          (hGY G).symm)
    linarith [mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun G ↦ sq_nonneg ‖G * Y‖)
      hint_GY 4, hexp_GY, measureReal_mono (μ := leftSketchMeasure 3 4) hsub,
      probReal_compl_eq_one_sub (μ := leftSketchMeasure 3 4) hQ_meas]
  exact ⟨hΦ_ne, hY_ne, hrank, by omega, hres_sq, hprob, hlow,
    hhigh.trans_eq (by rw [hrank, hres_sq]; simp [quantStep_def]; norm_num)⟩
end Papers.arxiv_2310_11028
