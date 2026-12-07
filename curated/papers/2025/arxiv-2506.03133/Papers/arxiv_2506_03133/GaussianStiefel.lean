module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Lion, Liang Zhang, Bingcong Li, Niao
   He, "PoLAR: Polar-Decomposed Low-Rank Adapter Representation", arXiv:2506.03133 (v1),
   https://arxiv.org/abs/2506.03133v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import PaperLib.Optimization.MatrixCompletion.Basic
public import PaperLib.Probability.RandomMatrix.GaussianComparison

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.HaarMinor
import PaperLib.Probability.RandomMatrix.WishartHouseholderChart
import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Papers.arxiv_2506_03133.MatrixFacts
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Basic
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Gaussian Stiefel Uniformity and Initialization Alignment Bounds for PoLAR

Probability and random-matrix lemmas from Appendix A.2, B.2, and C.2.2 of Kai Lion, Liang
Zhang, Bingcong Li, and Niao He, *PoLAR: Polar-Decomposed Low-Rank Adapter Representation*
(`arXiv:2506.03133v1`), inside `namespace Papers.arxiv_2506_03133`.

## Source correspondence
* `appendix/useful_facts_v1.tex:87-89` (`lemma.unitform-st`): `polarProj`,
  `map_polarProj_stdGaussianMatrix_eq_stiefelHaarProb`,
  `map_polarFactor_stdGaussianMatrix_eq_stiefelHaarProb`.
* `appendix/useful_facts_v1.tex:92-145` (`lemma.largest-sigma`, `lemma.smallest-sigma`,
  `lemma.phi0`, `lemma.psi0`): `stdGaussianMatrix_real_singularValue_zero_le`,
  `stdGaussianMatrix_real_singularValue_min_le_{three_pow,exists}`,
  `singularValue_transpose_mul_polarProj_ge`,
  `stdGaussianMatrix_real_singularValue_transpose_mul_polarProj_ge`,
  `stiefelHaarProb_real_singularValue_{transpose_mul_ge,transpose_mul_ge_exists,psi_ge}`.
* `appendix/proofs-asymmetric-mf.tex:86-95` (`lemma.initialization`) and
  `appendix/proofs-symmetric-mf.tex:96-105` (`lemma.initialization-sym`):
  `asymmetric_initialization_{stiefelHaarProb,stdGaussianMatrix,prob_pos,exists}`,
  `symmetric_initialization_{stiefelHaarProb,stdGaussianMatrix,prob_pos,exists}`.
-/

public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped MatrixOrder NNReal TauCeti.Probability

namespace Papers.arxiv_2506_03133

private lemma compl_prob_le_of_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) {a : ℝ}
    (h : 1 - a ≤ μ.real s) : μ.real sᶜ ≤ a := by
  linarith [measureReal_compl hs (μ := μ), show μ.real Set.univ = 1 by simp [Measure.real]]

private lemma prob_ge_of_compl_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) {a : ℝ}
    (h : μ.real sᶜ ≤ a) : 1 - a ≤ μ.real s := by
  linarith [measureReal_compl hs (μ := μ), show μ.real Set.univ = 1 by simp [Measure.real]]

private def gramSym {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) :=
  ⟨A * Aᵀ, Matrix.isHermitian_iff_isSelfAdjoint.mp (by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose])⟩

private lemma coe_gramSym {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    (gramSym A : Matrix (Fin k) (Fin k) ℝ) = A * Aᵀ := rfl

private lemma measurable_gramSym (k n : ℕ) : Measurable (gramSym (k := k) (n := n)) :=
  (continuous_induced_rng.mpr (continuous_id.matrix_mul
    (continuous_matrix fun i j ↦ continuous_apply_apply j i))).measurable

private lemma map_gramSym_stdGaussianMatrix (k n : ℕ) :
    (TauCeti.Probability.stdGaussianMatrix k n).map (gramSym (k := k) (n := n)) =
      TauCeti.Probability.wishartGramMeasure (p := k) n (1 : Matrix (Fin k) (Fin k) ℝ) := by
  let μ₀ : Measure (Fin n × Fin k → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let fromMat : (Fin n × Fin k → ℝ) → Matrix (Fin k) (Fin n) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ x (j, i)
  have hstd_mp : MeasurePreserving fromMat μ₀ (TauCeti.Probability.stdGaussianMatrix k n) := by
    have hcomp := (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix k n).comp
      (measurePreserving_piCongrLeft (fun _ : Fin k × Fin n ↦ gaussianReal 0 1)
        (Equiv.prodComm (Fin n) (Fin k)))
    convert hcomp using 1
    funext x; ext i j; simp [fromMat, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hunc : Measurable (fun f : Fin n → Fin k → ℝ ↦ fun p : Fin n × Fin k ↦ f p.1 p.2) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hcur : Measurable (fun x : Fin n × Fin k → ℝ ↦ fun j i ↦ x (j, i)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j, i)
  have hpi_cur : μ₀.map (fun x j i ↦ x (j, i)) =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ gaussianReal 0 1 := by
    have hpi_unc : (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).map
        (fun f p ↦ f p.1 p.2) = μ₀ := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hunc (MeasurableSet.univ_pi hs),
        show (fun f : Fin n → Fin k → ℝ ↦ fun p : Fin n × Fin k ↦ f p.1 p.2) ⁻¹' Set.univ.pi s =
          Set.univ.pi fun r : Fin n ↦ Set.univ.pi fun i : Fin k ↦ s (r, i) from by
            ext f; simp [Set.mem_pi], Measure.pi_pi]
      simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type']
    have hinv := congrArg (Measure.map (fun x : Fin n × Fin k → ℝ ↦ fun j i ↦ x (j, i))) hpi_unc
    rw [Measure.map_map hcur hunc] at hinv; simpa [Function.comp_def] using hinv.symm
  have htoLp : Measurable (fun (f : Fin n → Fin k → ℝ) j ↦ WithLp.toLp 2 (f j)) :=
    measurable_pi_iff.mpr fun j ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply j)
  have hwish : TauCeti.Probability.wishartGramMeasure (p := k) n
      (1 : Matrix (Fin k) (Fin k) ℝ) = μ₀.map (fun x ↦
        TauCeti.Probability.wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ x (j, i)) := by
    rw [TauCeti.Probability.wishartGramMeasure_eq_map_pi]
    simp_rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
    rw [← Measure.pi_map_pi (fun _ ↦ (WithLp.measurable_toLp 2 _).aemeasurable), ← hpi_cur,
      Measure.map_map TauCeti.Probability.measurable_wishartGram htoLp,
      Measure.map_map (TauCeti.Probability.measurable_wishartGram.comp htoLp) hcur]; rfl
  rw [← hstd_mp.map_eq, Measure.map_map (measurable_gramSym k n) hstd_mp.measurable, hwish]
  congr 1; funext x; refine Subtype.ext (by
    simp only [Function.comp_apply, coe_gramSym, TauCeti.Probability.coe_wishartGram]
    ext i j; simp [fromMat, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply])

/-! ### 1. Polar Projection and Stiefel Haar Uniformity (`lemma.unitform-st`) -/

/-- Polar projection `Z * ((Zᵀ * Z)^{1/2})⁻¹` onto the Stiefel manifold (`lemma.unitform-st`). -/
def polarProj {m r : ℕ} (Z : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  Z * (CFC.sqrt (Zᵀ * Z))⁻¹

theorem polarProj_def {m r : ℕ} (Z : Matrix (Fin m) (Fin r) ℝ) :
    polarProj Z = Z * (CFC.sqrt (Zᵀ * Z))⁻¹ := by rfl

@[simp] theorem polarProj_apply {m r : ℕ} (Z : Matrix (Fin m) (Fin r) ℝ) (i : Fin m) (j : Fin r) :
    polarProj Z i j = ∑ k : Fin r, Z i k * (CFC.sqrt (Zᵀ * Z))⁻¹ k j := by
  rw [polarProj_def, Matrix.mul_apply]

/-- `polarProj` is Borel measurable on `Matrix (Fin m) (Fin r) ℝ`. -/
@[fun_prop] theorem measurable_polarProj (m r : ℕ) :
    Measurable (polarProj (m := m) (r := r)) := by
  have hcfc : ContinuousOn (CFC.sqrt : Matrix (Fin r) (Fin r) ℝ → _) {S | 0 ≤ S} := by
    open scoped Matrix.Norms.L2Operator in
    let := Matrix.l2OpNormedAlgebraReal (n := Fin r) (𝕜 := ℝ); exact CFC.continuousOn_sqrt
  have hsqrt : Continuous (fun Z : Matrix (Fin m) (Fin r) ℝ ↦ CFC.sqrt (Zᵀ * Z)) :=
    hcfc.comp_continuous (continuous_id.matrix_transpose.matrix_mul continuous_id)
      fun Z ↦ (Matrix.posSemidef_transpose_mul_self Z).nonneg
  exact TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk hsqrt.measurable.inv)

/-- Left `O(m)`-equivariance of `polarProj` for every `m × r` real matrix. -/
theorem polarProj_orthogonal_mul {m r : ℕ} (Q : Matrix.orthogonalGroup (Fin m) ℝ)
    (Z : Matrix (Fin m) (Fin r) ℝ) :
    polarProj ((Q : Matrix (Fin m) (Fin m) ℝ) * Z) =
      (Q : Matrix (Fin m) (Fin m) ℝ) * polarProj Z := by
  have hgram : ((Q : Matrix (Fin m) (Fin m) ℝ) * Z)ᵀ *
      ((Q : Matrix (Fin m) (Fin m) ℝ) * Z) = Zᵀ * Z := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Z,
      (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp Q.2, Matrix.one_mul]
  simp only [polarProj_def, hgram, Matrix.mul_assoc]

/-- Whenever `Zᵀ * Z` is positive definite, `CFC.sqrt (Zᵀ * Z)` is a unit. -/
theorem isUnit_cfcSqrt_transpose_mul_self {m r : ℕ} {Z : Matrix (Fin m) (Fin r) ℝ}
    (hZ : (Zᵀ * Z).PosDef) : IsUnit (CFC.sqrt (Zᵀ * Z)) :=
  hZ.isStrictlyPositive.isUnit_cfcSqrt (Zᵀ * Z)

/-- Right polar reconstruction `polarProj Z * CFC.sqrt (Zᵀ * Z) = Z` when `(Zᵀ * Z).PosDef`. -/
theorem polarProj_mul_sqrt_transpose_mul_self {m r : ℕ} {Z : Matrix (Fin m) (Fin r) ℝ}
    (hZ : (Zᵀ * Z).PosDef) : polarProj Z * CFC.sqrt (Zᵀ * Z) = Z := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_transpose_mul_self hZ)
  rw [polarProj_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Whenever `(Zᵀ * Z).PosDef`, `polarProj Z` lies on `stiefelMatrixSet`. -/
theorem polarProj_mem_stiefelMatrixSet {m r : ℕ} {Z : Matrix (Fin m) (Fin r) ℝ}
    (hZ : (Zᵀ * Z).PosDef) : polarProj Z ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) := by
  let S : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt (Zᵀ * Z)
  have hS_sym : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Zᵀ * Z))).isHermitian.eq
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_transpose_mul_self hZ)
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, polarProj_def,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hS_sym]
  calc S⁻¹ * Zᵀ * (Z * S⁻¹) = S⁻¹ * (Zᵀ * Z) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S⁻¹ * (S * S) * S⁻¹ := by rw [CFC.sqrt_mul_sqrt_self (Zᵀ * Z) hZ.posSemidef.nonneg]
    _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Whenever `(Zᵀ * Z).PosDef`, `polarProj Z` equals `Z.polarFactor`. -/
theorem polarProj_eq_polarFactor_of_posDef {m r : ℕ} {Z : Matrix (Fin m) (Fin r) ℝ}
    (hZ : (Zᵀ * Z).PosDef) : polarProj Z = PaperLib.Matrix.polarFactor Z := by
  refine PaperLib.Matrix.eq_polarFactor ?_ fun x hx ↦ ?_
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      polarProj_mul_sqrt_transpose_mul_self hZ
  have hx0 : x = 0 := by_contra fun hne ↦ by
    have hpos := hZ.dotProduct_mulVec_pos hne
    rw [star_trivial, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [hx0, Matrix.mulVec_zero]

/-- For `r ≤ m`, a standard Gaussian `m × r` matrix `Z` a.s. satisfies `(Zᵀ * Z).PosDef`. -/
theorem ae_posDef_transpose_mul_self_stdGaussianMatrix {m r : ℕ} (hr : r ≤ m) :
    ∀ᵐ Z ∂TauCeti.Probability.stdGaussianMatrix m r, (Zᵀ * Z).PosDef := by
  have hae : ∀ᵐ (W : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ))
      ∂((TauCeti.Probability.stdGaussianMatrix r m).map (gramSym (k := r) (n := m))),
      (W : Matrix (Fin r) (Fin r) ℝ).PosDef := by
    rw [map_gramSym_stdGaussianMatrix]
    exact TauCeti.Probability.ae_posDef_wishartGramMeasure Matrix.PosDef.one hr
  have hae_tr := (ae_map_iff (p := fun W : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) ↦
      (W : Matrix (Fin r) (Fin r) ℝ).PosDef)
    (measurable_gramSym r m).aemeasurable (TauCeti.isOpen_posDefMatrix r).measurableSet).mp hae
  rw [← TauCeti.Probability.map_transpose_stdGaussianMatrix m r] at hae_tr
  exact (ae_map_iff continuous_id.matrix_transpose.measurable.aemeasurable ((by
    ext A; simp [coe_gramSym] : {A : Matrix (Fin r) (Fin m) ℝ | (A * Aᵀ).PosDef} =
      gramSym ⁻¹' {W | (W : Matrix (Fin r) (Fin r) ℝ).PosDef}) ▸
    (TauCeti.measurableSet_posDefMatrix r).preimage (measurable_gramSym r m))).mp hae_tr

/-- **Chikuse Theorem 2.2.1 (`lemma.unitform-st`)**: pushing `stdGaussianMatrix m r` (`r ≤ m`)
forward under `polarProj` produces `Matrix.stiefelHaarProb m r hr`. -/
theorem map_polarProj_stdGaussianMatrix_eq_stiefelHaarProb {m r : ℕ} (hr : r ≤ m) :
    (TauCeti.Probability.stdGaussianMatrix m r).map (polarProj (m := m) (r := r)) =
      Matrix.stiefelHaarProb m r hr := by
  classical
  let G := Matrix.orthogonalGroup (Fin m) ℝ
  let S := {X : Matrix (Fin m) (Fin r) ℝ // X ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r)}
  have _ : CompactSpace S :=
    isCompact_iff_compactSpace.mp (Matrix.isCompact_stiefelMatrixSet (Fin m) (Fin r))
  let e : S := ⟨Matrix.stiefelProj hr (1 : G), by rw [Matrix.mem_stiefelMatrixSet_iff,
    Matrix.isOrthonormalCols_iff, Matrix.transpose_stiefelProj_mul_self]⟩
  let act : G → S → S := fun g x ↦ ⟨(g : Matrix (Fin m) (Fin m) ℝ) * x.1, by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ _ x.1,
      (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp g.2, Matrix.one_mul,
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp x.2)]⟩
  have hact_cont : Continuous (fun p : G × S ↦ act p.1 p.2) := continuous_induced_rng.mpr
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd))
  have hact_trans : ∀ x y : S, ∃ g : G, act g x = y := fun x y ↦ by
    obtain ⟨xp, _, hxp0, hxsum⟩ :=
      Matrix.exists_isOrthonormalCols_compl (Matrix.mem_stiefelMatrixSet_iff.mp x.2)
    obtain ⟨yp, hyp_orth, hyp0, _⟩ :=
      Matrix.exists_isOrthonormalCols_compl (Matrix.mem_stiefelMatrixSet_iff.mp y.2)
    have hxp_t : xpᵀ * x.1 = 0 := by simpa [Matrix.transpose_mul] using congrArg (·ᵀ) hxp0
    have hyp_t : ypᵀ * y.1 = 0 := by simpa [Matrix.transpose_mul] using congrArg (·ᵀ) hyp0
    refine ⟨⟨y.1 * x.1ᵀ + yp * xpᵀ, (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr ?_⟩,
      Subtype.ext ?_⟩
    · calc (y.1 * x.1ᵀ + yp * xpᵀ)ᵀ * (y.1 * x.1ᵀ + yp * xpᵀ)
          = x.1 * (y.1ᵀ * y.1) * x.1ᵀ + x.1 * (y.1ᵀ * yp) * xpᵀ +
              xp * (ypᵀ * y.1) * x.1ᵀ + xp * (ypᵀ * yp) * xpᵀ := by
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
        _ = 1 := by
            rw [Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp y.2),
              hyp0, hyp_t, Matrix.isOrthonormalCols_iff.mp hyp_orth]
            simp [Matrix.mul_one, Matrix.mul_zero, hxsum]
    · calc (y.1 * x.1ᵀ + yp * xpᵀ) * x.1 = y.1 * (x.1ᵀ * x.1) + yp * (xpᵀ * x.1) := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = y.1 := by
            rw [Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp x.2),
              hxp_t, Matrix.mul_one, Matrix.mul_zero, add_zero]
  let toStiefel : Matrix (Fin m) (Fin r) ℝ → S := fun X ↦
    ⟨if X ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) then X else e.1, by
      by_cases hX : X ∈ Matrix.stiefelMatrixSet (Fin m) (Fin r) <;> simp [hX, e.2]⟩
  have hto_meas : Measurable toStiefel := (Measurable.ite
    (Matrix.isClosed_stiefelMatrixSet (Fin m) (Fin r)).measurableSet
    measurable_id measurable_const).subtype_mk
  let ν : Measure S := (TauCeti.Probability.stdGaussianMatrix m r).map (toStiefel ∘ polarProj)
  have _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (hto_meas.comp (measurable_polarProj m r)).aemeasurable).mpr inferInstance
  have hν_inv : ∀ g : G, ν.map (act g) = ν := fun g ↦ by
    have hg_cont : Continuous (act g) := hact_cont.comp (continuous_const.prodMk continuous_id)
    have hg_eq := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp g.2
    have hmul := TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (n := r) hg_eq
    have hae : (act g ∘ toStiefel ∘ polarProj) =ᵐ[TauCeti.Probability.stdGaussianMatrix m r]
        ((toStiefel ∘ polarProj) ∘ fun Z ↦ (g : Matrix (Fin m) (Fin m) ℝ) * Z) := by
      filter_upwards [ae_posDef_transpose_mul_self_stdGaussianMatrix hr] with Z hZ
      have hgZ : (((g : Matrix (Fin m) (Fin m) ℝ) * Z)ᵀ *
          ((g : Matrix (Fin m) (Fin m) ℝ) * Z)).PosDef := by
        rwa [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Z, hg_eq,
          Matrix.one_mul]
      have h1 := polarProj_mem_stiefelMatrixSet hZ; have h2 := polarProj_mem_stiefelMatrixSet hgZ
      refine Subtype.ext ?_; dsimp only [Function.comp_apply, act, toStiefel]
      split_ifs; exact (polarProj_orthogonal_mul g Z).symm
    rw [Measure.map_map hg_cont.measurable (hto_meas.comp (measurable_polarProj m r)),
      Measure.map_congr hae,
      ← Measure.map_map (hto_meas.comp (measurable_polarProj m r)) hmul.measurable, hmul.map_eq]
  have hhaar := ProbabilityTheory.map_haarProb_eq_of_transitive act hact_cont
    (fun _ _ _ ↦ Subtype.ext (Matrix.mul_assoc _ _ _)) hact_trans ν hν_inv e
  have hO_eq : Matrix.orthogonalHaarProb m = TauCeti.haarProb G := by
    have _ : (Matrix.orthogonalHaarProb m).IsHaarMeasure := by
      rw [Matrix.orthogonalHaarProb_def]; exact Measure.IsHaarMeasure.smul _
        (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr (NeZero.ne _))
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hval := congrArg (Measure.map Subtype.val) hhaar
  rw [Measure.map_map continuous_subtype_val.measurable
      (show Continuous (fun g : G ↦ act g e) from
        hact_cont.comp (continuous_id.prodMk continuous_const)).measurable,
    Measure.map_map continuous_subtype_val.measurable (hto_meas.comp (measurable_polarProj m r)),
    ← hO_eq] at hval
  have hlhs_fn : (Subtype.val ∘ fun g : G ↦ act g e) = Matrix.stiefelProj hr := by
    funext g
    simpa only [Function.comp_apply, act, e, mul_one] using (Matrix.stiefelProj_mul hr g 1).symm
  have hrhs_ae : (Subtype.val ∘ toStiefel ∘ polarProj)
      =ᵐ[TauCeti.Probability.stdGaussianMatrix m r] (polarProj (m := m) (r := r)) := by
    filter_upwards [ae_posDef_transpose_mul_self_stdGaussianMatrix hr] with Z hZ
    have h1 := polarProj_mem_stiefelMatrixSet hZ
    dsimp only [Function.comp_apply, toStiefel]; split_ifs; rfl
  rw [hlhs_fn, ← Matrix.stiefelHaarProb_def, Measure.map_congr hrhs_ae] at hval; exact hval.symm

/-- **Chikuse Theorem 2.2.1 (`lemma.unitform-st`, canonical `Matrix.polarFactor` form)**:
pushing `stdGaussianMatrix m r` (`r ≤ m`) forward under `Matrix.polarFactor` yields
`Matrix.stiefelHaarProb m r hr`. -/
theorem map_polarFactor_stdGaussianMatrix_eq_stiefelHaarProb {m r : ℕ} (hr : r ≤ m) :
    (TauCeti.Probability.stdGaussianMatrix m r).map
        (PaperLib.Matrix.polarFactor (m := Fin m) (n := Fin r) (𝕜 := ℝ)) =
      Matrix.stiefelHaarProb m r hr := by
  have hae : (PaperLib.Matrix.polarFactor (m := Fin m) (n := Fin r) (𝕜 := ℝ))
      =ᵐ[TauCeti.Probability.stdGaussianMatrix m r] (polarProj (m := m) (r := r)) := by
    filter_upwards [ae_posDef_transpose_mul_self_stdGaussianMatrix hr] with Z hZ
    exact (polarProj_eq_polarFactor_of_posDef hZ).symm
  rw [Measure.map_congr hae, map_polarProj_stdGaussianMatrix_eq_stiefelHaarProb hr]

/-! ### 2. Gaussian Singular Value Tail Bounds (`lemma.largest-sigma`, `lemma.smallest-sigma`) -/

/-- Continuity of the `k`-th singular value `A ↦ A.singularValue k` on real matrices. -/
theorem continuous_singularValue (m n k : ℕ) :
    Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A.singularValue k) := by
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun A ↦ A.toEuclideanLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext _ _; simp, map_smul' := fun _ _ ↦ by ext _ _; simp }
  rw [continuous_iff_continuousAt]; intro A₀
  have hbound : ∀ A, ‖A.singularValue k - A₀.singularValue k‖ ≤ ‖L A - L A₀‖ := fun A ↦ by
    rw [Real.norm_eq_abs, show L A - L A₀ = (A - A₀).toEuclideanLin.toContinuousLinearMap by
      rw [← map_sub]; rfl, ← Matrix.spectralNorm_def]
    exact Matrix.abs_singularValue_sub_le A A₀ k
  have hlim : Filter.Tendsto (fun A ↦ ‖L A - L A₀‖) (nhds A₀) (nhds 0) := by
    simpa only [Pi.sub_apply, sub_self, norm_zero] using ((L.continuous_of_finiteDimensional.sub
      (continuous_const (y := L A₀))).continuousAt (x := A₀)).norm.tendsto
  simpa only [ContinuousAt, sub_add_cancel, zero_add] using
    (squeeze_zero_norm hbound hlim).add (tendsto_const_nhds (x := A₀.singularValue k))

/-- Borel measurability of the `k`-th singular value `A ↦ A.singularValue k`. -/
@[fun_prop] theorem measurable_singularValue (m n k : ℕ) :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A.singularValue k) :=
  (continuous_singularValue m n k).measurable

private lemma l2_opNorm_one_le (k : ℕ) :
    ‖(1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  rw [← Matrix.spectralNorm_def, Matrix.spectralNorm_eq_l2OpNorm]
  exact open scoped Matrix.Norms.L2Operator in Matrix.l2_opNorm_one_le

/-- **Largest Gaussian Singular Value Tail (`lemma.largest-sigma`)**:
for `m, r : ℕ` and `τ ≥ 0`, `1 - exp(-τ² / 2) ≤ P(σ₁(Z) ≤ √m + √r + τ)`. -/
theorem stdGaussianMatrix_real_singularValue_zero_le (m r : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    1 - Real.exp (-τ ^ 2 / 2) ≤ (TauCeti.Probability.stdGaussianMatrix m r).real
      {Z | Z.singularValue 0 ≤ Real.sqrt m + Real.sqrt r + τ} := by
  let g : EuclideanSpace ℝ (Fin m × Fin r) → ℝ :=
    fun x ↦ (Matrix.of fun i j ↦ x.ofLp (i, j)).singularValue 0
  have hlip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    let X : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ x.ofLp (i, j)
    let Y : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ y.ofLp (i, j)
    have hfrob : open scoped Matrix.Norms.Frobenius in ‖X - Y‖ = dist x y := by
      open scoped Matrix.Norms.Frobenius in
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, dist_eq_norm, EuclideanSpace.norm_eq,
        Fintype.sum_prod_type]; simp [X, Y, PiLp.sub_apply]
    simpa [g, Real.dist_eq, one_mul, hfrob] using
      Matrix.abs_singularValue_sub_le_frobenius_norm X Y 0
  let toEucl : Matrix (Fin m) (Fin r) ℝ → EuclideanSpace ℝ (Fin m × Fin r) :=
    fun G ↦ WithLp.toLp 2 fun p : Fin m × Fin r ↦ G p.1 p.2
  have hmp : MeasurePreserving toEucl (TauCeti.Probability.stdGaussianMatrix m r)
      (stdGaussian (EuclideanSpace ℝ (Fin m × Fin r))) :=
    TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix m r
  have hmean_le : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin m × Fin r)) ≤
      Real.sqrt m + Real.sqrt r := by
    have hmean_eq : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin m × Fin r)) =
        ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
          ∂TauCeti.Probability.stdGaussianMatrix m r := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        hlip.continuous.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun G ↦ by
        simp only [g, toEucl, Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_def]
        rfl)
    have hc := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
      (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one, Matrix.trace_one,
      Fintype.card_fin] at hc
    linarith [hmean_eq, hc, mul_le_of_le_one_left (Real.sqrt_nonneg (r : ℝ)) (l2_opNorm_one_le m),
      mul_le_of_le_one_right (Real.sqrt_nonneg (m : ℝ)) (l2_opNorm_one_le r)]
  let S : Set (EuclideanSpace ℝ (Fin m × Fin r)) :=
    {x | τ ≤ g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin m × Fin r))}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (hlip.continuous.measurable.sub measurable_const)
  have htail : (TauCeti.Probability.stdGaussianMatrix m r).real
      {Z | Z.singularValue 0 ≤ Real.sqrt m + Real.sqrt r + τ}ᶜ ≤ Real.exp (-τ ^ 2 / 2) := calc
    (TauCeti.Probability.stdGaussianMatrix m r).real _
      ≤ (TauCeti.Probability.stdGaussianMatrix m r).real (toEucl ⁻¹' S) :=
        measureReal_mono fun Z hZ ↦ by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_preimage, S] at hZ ⊢
          have hgZ : g (toEucl Z) = Z.singularValue 0 := rfl; linarith
    _ = (stdGaussian (EuclideanSpace ℝ (Fin m × Fin r))).real S := by
        rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hS, hmp.map_eq]
    _ ≤ Real.exp (-τ ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) :=
        measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip hτ
    _ = Real.exp (-τ ^ 2 / 2) := by norm_num
  exact prob_ge_of_compl_le _
    (measurableSet_le (measurable_singularValue m r 0) measurable_const) htail

private lemma eigenvalues₀_eq_of_eq {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl

private lemma wishartMinEigenvalue_gramSym_transpose {m r' : ℕ}
    (Z : Matrix (Fin m) (Fin (r' + 1)) ℝ) :
    TauCeti.Probability.wishartMinEigenvalue (gramSym Zᵀ) = Z.singularValue r' ^ 2 := by
  rw [TauCeti.Probability.wishartMinEigenvalue_succ,
    singularValue_sq_eq_eigenvalues₀_transpose_mul Z ⟨r', Nat.lt_succ_self r'⟩,
    show Fin.cast (Fintype.card_fin (r' + 1)).symm (Fin.last r') =
      Fin.cast (Fintype.card_fin (r' + 1)).symm ⟨r', Nat.lt_succ_self r'⟩ from Fin.ext rfl]
  exact congrFun (eigenvalues₀_eq_of_eq (coe_gramSym Zᵀ) _ _) _

/-- **Explicit Chen–Dongarra Smallest Singular Value Tail (`lemma.smallest-sigma`, sharp form)**:
for `1 ≤ r ≤ m` and `τ ≥ 0`, `P(σ_r(Z) ≤ τ (√m - √(r - 1))) ≤ (3 * τ) ^ (m - r + 1)`. -/
theorem stdGaussianMatrix_real_singularValue_min_le_three_pow {m r : ℕ} (hr : 1 ≤ r)
    (hrm : r ≤ m) {τ : ℝ} (hτ : 0 ≤ τ) :
    (TauCeti.Probability.stdGaussianMatrix m r).real
        {Z | Z.singularValue (r - 1) ≤ τ * (Real.sqrt m - Real.sqrt (r - 1))} ≤
      (3 * τ) ^ (m - r + 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hmr : r' < m := by omega
  have hgap_pos : 0 < Real.sqrt m - Real.sqrt r' :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hmr))
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp only [zero_mul, mul_zero, zero_pow (by omega : m - (r' + 1) + 1 ≠ 0)]
    have hnull :
        (TauCeti.Probability.stdGaussianMatrix m (r' + 1)) {Z | Z.singularValue r' ≤ 0} = 0 :=
      measure_mono_null (t := {Z | ¬(Zᵀ * Z).PosDef}) (fun Z hZ hPD ↦ by
        have hpos := TauCeti.Probability.wishartMinEigenvalue_pos
          (by rw [coe_gramSym]; exact hPD :
            (gramSym Zᵀ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ).PosDef)
        rw [wishartMinEigenvalue_gramSym_transpose,
          le_antisymm hZ (Matrix.singularValue_nonneg Z r'), zero_pow two_ne_zero] at hpos
        exact lt_irrefl 0 hpos) (ae_iff.mp (ae_posDef_transpose_mul_self_stdGaussianMatrix hrm))
    simp [Measure.real, hnull]
  · let p : ℕ := m - (r' + 1)
    let c : ℝ := (11 / 10 : ℝ) * τ * (Real.sqrt m - Real.sqrt r')
    let f : Matrix (Fin m) (Fin (r' + 1)) ℝ →
        selfAdjoint.submodule ℝ (Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ) :=
      gramSym ∘ Matrix.transpose
    have htr_meas : Measurable (Matrix.transpose : Matrix (Fin m) (Fin (r' + 1)) ℝ → _) :=
      continuous_id.matrix_transpose.measurable
    have hdim : (((r' + 1 : ℕ) : ℝ) + (p : ℝ)) = m := by exact_mod_cast (Nat.add_sub_of_le hrm)
    have hf_law : (TauCeti.Probability.stdGaussianMatrix m (r' + 1)).map f =
        TauCeti.Probability.nonsingularWishartMeasure (((r' + 1 : ℕ) : ℝ) + p) 1 := by
      rw [hdim, show f = gramSym ∘ Matrix.transpose from rfl,
        ← Measure.map_map (measurable_gramSym (r' + 1) m) htr_meas,
        TauCeti.Probability.map_transpose_stdGaussianMatrix, map_gramSym_stdGaussianMatrix,
        TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hrm]
    let F : Set (selfAdjoint.submodule ℝ (Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ)) :=
      {W | (W : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ).PosDef ∧
        TauCeti.Probability.wishartMinEigenvalue W < c ^ 2}
    have hF_meas : MeasurableSet F := (TauCeti.measurableSet_posDefMatrix _).inter
      (measurableSet_lt (TauCeti.Probability.measurable_wishartMinEigenvalue _) measurable_const)
    have hP_le : (TauCeti.Probability.stdGaussianMatrix m (r' + 1)).real
          {Z | Z.singularValue r' ≤ τ * (Real.sqrt m - Real.sqrt r')} ≤
        (TauCeti.Probability.nonsingularWishartMeasure (((r' + 1 : ℕ) : ℝ) + p) 1).real F := by
      rw [← hf_law]; simp only [Measure.real]
      rw [Measure.map_apply ((measurable_gramSym _ _).comp htr_meas) hF_meas]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [ae_posDef_transpose_mul_self_stdGaussianMatrix hrm] with Z hPD hZE
      refine ⟨by simpa [f, coe_gramSym] using hPD, ?_⟩
      change TauCeti.Probability.wishartMinEigenvalue (gramSym Zᵀ) < c ^ 2
      rw [wishartMinEigenvalue_gramSym_transpose]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt hZE (by dsimp only [c]; nlinarith))
        (Matrix.singularValue_nonneg Z r') two_ne_zero
    have htail := hP_le.trans
      (TauCeti.Probability.measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow
        (k := r' + 1) (p := p) (Nat.succ_pos r') (sq_pos_of_pos (by positivity : 0 < c)))
    have hbase_le : Real.exp 1 * Real.sqrt (((r' + 1 : ℕ) : ℝ) + p) / ((p : ℝ) + 1) *
        Real.sqrt (c ^ 2) ≤ 3 * τ := by
      have hp1 : ((p : ℝ) + 1) = (Real.sqrt m - Real.sqrt r') * (Real.sqrt m + Real.sqrt r') := by
        have hcast : ((p + 1 + r' : ℕ) : ℝ) = m := by exact_mod_cast (by omega : p + 1 + r' = m)
        push_cast at hcast
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg r')]
      have hsqrt_pos : 0 < Real.sqrt m + Real.sqrt r' := add_pos_of_pos_of_nonneg
        (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))) (Real.sqrt_nonneg _)
      rw [Real.sqrt_sq (by positivity : 0 ≤ c), hdim, hp1, show Real.exp 1 * Real.sqrt m /
          ((Real.sqrt m - Real.sqrt r') * (Real.sqrt m + Real.sqrt r')) * c =
          (Real.exp 1 * (11 / 10 : ℝ)) * (Real.sqrt m / (Real.sqrt m + Real.sqrt r')) * τ by
        dsimp only [c]; field_simp [hgap_pos.ne', hsqrt_pos.ne']]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity)
        ((div_le_one hsqrt_pos).mpr (le_add_of_nonneg_right (Real.sqrt_nonneg _)))).trans
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 * (11 / 10 : ℝ) ≤ 3)) hτ_pos.le
    exact htail.trans (pow_le_pow_left₀ (by positivity) hbase_le (p + 1))

/-- **Gaussian Smallest Singular Value Tail (`lemma.smallest-sigma`)**:
there exist `C₁ > 0` and `C₂ > 0` (`C₁ = 3`, `C₂ = 1`) such that for `1 ≤ r ≤ m` and `τ ≥ 0`,
`P(σ_r(Z) ≤ τ (√m - √(r - 1))) ≤ (C₁ * τ) ^ (m - r + 1) + exp (-C₂ * r)`. -/
theorem stdGaussianMatrix_real_singularValue_min_le_exists :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (m r : ℕ), 1 ≤ r → r ≤ m → ∀ (τ : ℝ), 0 ≤ τ →
        (TauCeti.Probability.stdGaussianMatrix m r).real
            {Z | Z.singularValue (r - 1) ≤ τ * (Real.sqrt m - Real.sqrt (r - 1))} ≤
          (C₁ * τ) ^ (m - r + 1) + Real.exp (-C₂ * r) :=
  ⟨3, by norm_num, 1, by norm_num, fun _ _ hr hrm _ hτ ↦
    (stdGaussianMatrix_real_singularValue_min_le_three_pow hr hrm hτ).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)⟩

/-! ### 3. Initial Alignment Bounds (`lemma.phi0`, `lemma.psi0`) -/

private lemma measurableSet_sv_ge {m rA r : ℕ} (U : Matrix (Fin m) (Fin rA) ℝ) (c : ℝ) :
    MeasurableSet {X : Matrix (Fin m) (Fin r) ℝ | c ≤ (Uᵀ * X).singularValue (rA - 1)} :=
  measurableSet_le measurable_const ((measurable_singularValue rA r (rA - 1)).comp
    (continuous_const.matrix_mul continuous_id).measurable)

/-- Deterministic factor inequality: if `X.IsOrthonormalCols` and `Z = X * S`, then
`(A * Z).singularValue k ≤ Z.singularValue 0 * (A * X).singularValue k`. -/
theorem singularValue_mul_le_of_isOrthonormalCols_mul {rA m r : ℕ}
    (A : Matrix (Fin rA) (Fin m) ℝ) {X Z : Matrix (Fin m) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} (hX : X.IsOrthonormalCols) (hZ : Z = X * S) (k : ℕ) :
    (A * Z).singularValue k ≤ Z.singularValue 0 * (A * X).singularValue k := by
  have hS_norm : Matrix.spectralNorm S ≤ Z.singularValue 0 := by
    rw [show S = Xᵀ * Z by rw [hZ, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hX,
        Matrix.one_mul], Matrix.singularValue_zero_eq_spectralNorm]
    exact (Matrix.spectralNorm_mul_le _ _).trans (mul_le_of_le_one_left
      (Matrix.spectralNorm_nonneg _)
      (by rw [Matrix.spectralNorm_transpose]; exact hX.spectralNorm_le_one))
  have hcomp : ((A * Z)ᵀ).toEuclideanLin = Sᵀ.toEuclideanLin ∘ₗ ((A * X)ᵀ).toEuclideanLin := by
    ext x i
    rw [show (A * Z)ᵀ = Sᵀ * (A * X)ᵀ by rw [hZ, ← Matrix.mul_assoc A X S, Matrix.transpose_mul]]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have h1 : ((A * Z)ᵀ).singularValue k ≤ Matrix.spectralNorm S * ((A * X)ᵀ).singularValue k := by
    rw [Matrix.singularValue_def, hcomp, Matrix.singularValue_def]
    exact LinearMap.singularValues_comp_le Sᵀ.toEuclideanLin ((A * X)ᵀ).toEuclideanLin (fun y ↦ by
      rw [← Matrix.spectralNorm_transpose]
      exact Matrix.norm_toEuclideanLin_le_spectralNorm Sᵀ y) k
  rw [Matrix.singularValue_transpose, Matrix.singularValue_transpose] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hS_norm (Matrix.singularValue_nonneg _ _))

/-- Deterministic polar alignment bound (`lemma.phi0`): when `(Zᵀ * Z).PosDef`,
`(Uᵀ * Z).singularValue k ≤ Z.singularValue 0 * (Uᵀ * polarProj Z).singularValue k`. -/
theorem singularValue_transpose_mul_polarProj_ge {m rA r : ℕ} (U : Matrix (Fin m) (Fin rA) ℝ)
    {Z : Matrix (Fin m) (Fin r) ℝ} (hZ : (Zᵀ * Z).PosDef) (k : ℕ) :
    (Uᵀ * Z).singularValue k ≤ Z.singularValue 0 * (Uᵀ * polarProj Z).singularValue k :=
  singularValue_mul_le_of_isOrthonormalCols_mul Uᵀ
    (Matrix.mem_stiefelMatrixSet_iff.mp (polarProj_mem_stiefelMatrixSet hZ))
    (polarProj_mul_sqrt_transpose_mul_self hZ).symm k

/-- **Initial Alignment for `X₀` (`lemma.phi0`, Gaussian polar-projection form)**:
`1 - exp(-m / 2) - (3 * τ) ^ (r - rA + 1) ≤ P(τ * (r - rA + 1) / (6 * √(m * r)) ≤ σ_{rA})`. -/
theorem stdGaussianMatrix_real_singularValue_transpose_mul_polarProj_ge {m rA r : ℕ}
    (hrA : 1 ≤ rA) (hrAr : rA < r) (hrm : r ≤ m)
    {U : Matrix (Fin m) (Fin rA) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin rA))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    1 - Real.exp (-(m : ℝ) / 2) - (3 * τ) ^ (r - rA + 1) ≤
      (TauCeti.Probability.stdGaussianMatrix m r).real
        {Z | τ * ((r : ℝ) - rA + 1) / (6 * Real.sqrt ((m : ℝ) * r)) ≤
          (Uᵀ * polarProj Z).singularValue (rA - 1)} := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let A : Set (Matrix (Fin m) (Fin r) ℝ) := {Z | (Zᵀ * Z).PosDef}
  let B₁ : Set (Matrix (Fin m) (Fin r) ℝ) :=
    {Z | Z.singularValue 0 ≤ 2 * Real.sqrt m + Real.sqrt r}
  let B₂ : Set (Matrix (Fin m) (Fin r) ℝ) :=
    {Z | τ * (Real.sqrt r - Real.sqrt (rA - 1)) < (Uᵀ * Z).singularValue (rA - 1)}
  let Good : Set (Matrix (Fin m) (Fin r) ℝ) :=
    {Z | τ * ((r : ℝ) - rA + 1) / (6 * Real.sqrt ((m : ℝ) * r)) ≤
      (Uᵀ * polarProj Z).singularValue (rA - 1)}
  have hB₁_compl :
      (TauCeti.Probability.stdGaussianMatrix m r).real B₁ᶜ ≤ Real.exp (-(m : ℝ) / 2) := by
    have h1 := stdGaussianMatrix_real_singularValue_zero_le m r (Real.sqrt_nonneg m)
    rw [show -Real.sqrt m ^ 2 / 2 = -(m : ℝ) / 2 by rw [Real.sq_sqrt (Nat.cast_nonneg m)],
      show Real.sqrt m + Real.sqrt r + Real.sqrt m = 2 * Real.sqrt m + Real.sqrt r by ring] at h1
    exact compl_prob_le_of_le _
      (measurableSet_le (measurable_singularValue m r 0) measurable_const) h1
  have hB₂_compl :
      (TauCeti.Probability.stdGaussianMatrix m r).real B₂ᶜ ≤ (3 * τ) ^ (r - rA + 1) := by
    have hmp := TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := r)
      (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hU))
    have htr : Measurable (Matrix.transpose : Matrix (Fin rA) (Fin r) ℝ → _) :=
      continuous_id.matrix_transpose.measurable
    have hmeas_tr : Measurable (fun Z : Matrix (Fin m) (Fin r) ℝ ↦ (Uᵀ * Z)ᵀ) :=
      htr.comp (continuous_const.matrix_mul continuous_id).measurable
    have hmap : (TauCeti.Probability.stdGaussianMatrix m r).map (fun Z ↦ (Uᵀ * Z)ᵀ) =
        TauCeti.Probability.stdGaussianMatrix r rA := by
      rw [show (fun Z : Matrix (Fin m) (Fin r) ℝ ↦ (Uᵀ * Z)ᵀ) =
          Matrix.transpose ∘ fun Z ↦ Uᵀ * Z from rfl,
        ← Measure.map_map htr hmp.measurable, hmp.map_eq,
        TauCeti.Probability.map_transpose_stdGaussianMatrix]
    have hmin := stdGaussianMatrix_real_singularValue_min_le_three_pow
      hrA (le_of_lt hrAr) hτ (m := r)
    rw [← hmap, Measure.real, Measure.map_apply hmeas_tr
        (measurableSet_le (measurable_singularValue r rA (rA - 1)) measurable_const)] at hmin
    rwa [show B₂ᶜ = (fun Z : Matrix (Fin m) (Fin r) ℝ ↦ (Uᵀ * Z)ᵀ) ⁻¹'
        {W | W.singularValue (rA - 1) ≤ τ * (Real.sqrt r - Real.sqrt (rA - 1))} from by
      ext Z; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, B₂, Set.mem_preimage,
        Matrix.singularValue_transpose]]
  have hA_compl : (TauCeti.Probability.stdGaussianMatrix m r).real Aᶜ = 0 := by
    rw [Measure.real, show Aᶜ = {Z | ¬(Zᵀ * Z).PosDef} from rfl,
      ae_iff.mp (ae_posDef_transpose_mul_self_stdGaussianMatrix hrm), ENNReal.toReal_zero]
  have hsub : Goodᶜ ⊆ Aᶜ ∪ (B₁ᶜ ∪ B₂ᶜ) := fun Z hZ ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    rcases hnot with ⟨hZA, hZB₁, hZB₂⟩; apply hZ
    have hZ0_le : Z.singularValue 0 ≤ 3 * Real.sqrt m :=
      hZB₁.trans (by linarith [Real.sqrt_le_sqrt (by exact_mod_cast hrm : (r : ℝ) ≤ m)])
    have hrA1_le : (rA : ℝ) - 1 ≤ r := by linarith [show (rA : ℝ) ≤ r by exact_mod_cast hrAr.le]
    have hsq : ((r : ℝ) - rA + 1) =
        (Real.sqrt r - Real.sqrt (rA - 1)) * (Real.sqrt r + Real.sqrt (rA - 1)) := by
      have hrA0 : (0 : ℝ) ≤ rA - 1 := by linarith [show (1 : ℝ) ≤ rA by exact_mod_cast hrA]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg r), Real.sq_sqrt hrA0]
    have hnum_ge : ((r : ℝ) - rA + 1) / (2 * Real.sqrt r) ≤ Real.sqrt r - Real.sqrt (rA - 1) := by
      rw [hsq, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.sqrt_le_sqrt hrA1_le]) (sub_nonneg.mpr (Real.sqrt_le_sqrt hrA1_le))
    have hmul_le : τ * (((r : ℝ) - rA + 1) / (2 * Real.sqrt r)) ≤
        (3 * Real.sqrt m) * (Uᵀ * polarProj Z).singularValue (rA - 1) :=
      (mul_le_mul_of_nonneg_left hnum_ge hτ).trans (hZB₂.le.trans
        ((singularValue_transpose_mul_polarProj_ge U hZA (rA - 1)).trans
          (mul_le_mul_of_nonneg_right hZ0_le (Matrix.singularValue_nonneg _ _))))
    refine le_trans (le_of_eq ?_)
      ((div_le_iff₀' (by positivity : 0 < 3 * Real.sqrt m)).mpr hmul_le)
    rw [Real.sqrt_mul (Nat.cast_nonneg m)]
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hr_pos).ne']; ring
  have hcompl : (TauCeti.Probability.stdGaussianMatrix m r).real Goodᶜ ≤
      Real.exp (-(m : ℝ) / 2) + (3 * τ) ^ (r - rA + 1) := by
    linarith [measureReal_mono hsub (μ := TauCeti.Probability.stdGaussianMatrix m r),
      measureReal_union_le Aᶜ (B₁ᶜ ∪ B₂ᶜ) (μ := TauCeti.Probability.stdGaussianMatrix m r),
      measureReal_union_le B₁ᶜ B₂ᶜ (μ := TauCeti.Probability.stdGaussianMatrix m r)]
  linarith [prob_ge_of_compl_le (s := Good) (TauCeti.Probability.stdGaussianMatrix m r)
    ((measurableSet_sv_ge U _).preimage (measurable_polarProj m r)) hcompl]

/-- **Initial Alignment for `X₀` (`lemma.phi0`, Stiefel Haar form)**:
under `stiefelHaarProb m r hrm`, with probability `≥ 1 - exp(-m / 2) - (3 * τ) ^ (r - rA + 1)`,
`τ * (r - rA + 1) / (6 * √(m * r)) ≤ (Uᵀ * X).singularValue (rA - 1)`. -/
theorem stiefelHaarProb_real_singularValue_transpose_mul_ge {m rA r : ℕ}
    (hrA : 1 ≤ rA) (hrAr : rA < r) (hrm : r ≤ m)
    {U : Matrix (Fin m) (Fin rA) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin rA))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    1 - Real.exp (-(m : ℝ) / 2) - (3 * τ) ^ (r - rA + 1) ≤ (Matrix.stiefelHaarProb m r hrm).real
      {X | τ * ((r : ℝ) - rA + 1) / (6 * Real.sqrt ((m : ℝ) * r)) ≤
        (Uᵀ * X).singularValue (rA - 1)} := by
  rw [← map_polarProj_stdGaussianMatrix_eq_stiefelHaarProb hrm, Measure.real,
    Measure.map_apply (measurable_polarProj m r) (measurableSet_sv_ge U _)]
  exact stdGaussianMatrix_real_singularValue_transpose_mul_polarProj_ge hrA hrAr hrm hU hτ

/-- **Initial Alignment for `X₀` (`lemma.phi0`, existential constants form)**. -/
theorem stiefelHaarProb_real_singularValue_transpose_mul_ge_exists :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {m rA r : ℕ}, 1 ≤ rA → rA < r → ∀ (hrm : r ≤ m),
        ∀ {U : Matrix (Fin m) (Fin rA) ℝ}, U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin rA) →
        ∀ {τ : ℝ}, 0 ≤ τ →
          1 - Real.exp (-(m : ℝ) / 2) - (C₁ * τ) ^ (r - rA + 1) - Real.exp (-C₂ * r) ≤
            (Matrix.stiefelHaarProb m r hrm).real
              {X | τ * ((r : ℝ) - rA + 1) / (6 * Real.sqrt ((m : ℝ) * r)) ≤
                (Uᵀ * X).singularValue (rA - 1)} :=
  ⟨3, by norm_num, 1, by norm_num, fun {m rA r} hrA hrAr hrm {U} hU {τ} hτ ↦ by
    linarith [stiefelHaarProb_real_singularValue_transpose_mul_ge hrA hrAr hrm hU hτ,
      Real.exp_pos (-1 * (r : ℝ))]⟩

/-- **Initial Alignment for `Y₀` (`lemma.psi0`)**. -/
theorem stiefelHaarProb_real_singularValue_psi_ge {n rA r : ℕ}
    (hrA : 1 ≤ rA) (hrAr : rA < r) (hrn : r ≤ n)
    {V : Matrix (Fin n) (Fin rA) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin rA))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    1 - Real.exp (-(n : ℝ) / 2) - (3 * τ) ^ (r - rA + 1) ≤ (Matrix.stiefelHaarProb n r hrn).real
      {Y | τ * ((r : ℝ) - rA + 1) / (6 * Real.sqrt ((n : ℝ) * r)) ≤
        (Vᵀ * Y).singularValue (rA - 1)} :=
  stiefelHaarProb_real_singularValue_transpose_mul_ge hrA hrAr hrn hV hτ

/-! ### 4. Asymmetric and Symmetric Initialization (`lemma.initialization`,
`lemma.initialization-sym`) -/

private lemma exp_neg_half_lt_three_eighths {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (-(k : ℝ) / 2) < 3 / 8 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine (Real.exp_le_exp.mpr (by linarith : -(k : ℝ) / 2 ≤ -1)).trans_lt ?_
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]

/-- Strict positivity of the asymmetric initialization probability lower bound. -/
theorem asymmetric_initialization_prob_pos {m n rA r : ℕ}
    (hrA : 1 ≤ rA) (hrAr : rA < r) (hrm : r ≤ m) (hrn : r ≤ n) :
    0 < 1 - Real.exp (-(m : ℝ) / 2) - Real.exp (-(n : ℝ) / 2) -
      2 * (1 / 4 : ℝ) ^ (r - rA + 1) := by
  linarith [exp_neg_half_lt_three_eighths (by omega : 2 ≤ m),
    exp_neg_half_lt_three_eighths (by omega : 2 ≤ n),
    pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      (by omega : 2 ≤ r - rA + 1)]

/-- Strict positivity of the symmetric initialization probability lower bound. -/
theorem symmetric_initialization_prob_pos {m rB r : ℕ}
    (hrB : 1 ≤ rB) (hrBr : rB < r) (hrm : r ≤ m) :
    0 < 1 - Real.exp (-(m : ℝ) / 2) - (1 / 4 : ℝ) ^ (r - rB + 1) := by
  linarith [exp_neg_half_lt_three_eighths (by omega : 2 ≤ m),
    pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      (by omega : 2 ≤ r - rB + 1)]

private lemma div_sqrt_5184_eq {m rA r : ℕ} :
    (1 / 12 : ℝ) * ((r : ℝ) - rA + 1) / (6 * Real.sqrt ((m : ℝ) * r)) =
      ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (m : ℝ) * r) := by
  rw [show 5184 * (m : ℝ) * r = (72 : ℝ) ^ 2 * ((m : ℝ) * r) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 72 ^ 2), Real.sqrt_sq (by norm_num)]; ring

private lemma asymm_init_aux {m n rA r : ℕ} (μ₁ : Measure (Matrix (Fin m) (Fin r) ℝ))
    (μ₂ : Measure (Matrix (Fin n) (Fin r) ℝ)) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {f₁ : Matrix (Fin m) (Fin r) ℝ → ℝ}
    {f₂ : Matrix (Fin n) (Fin r) ℝ → ℝ}
    (hf₁ : MeasurableSet {X | ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (m : ℝ) * r) ≤ f₁ X})
    (hf₂ : MeasurableSet {Y | ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (n : ℝ) * r) ≤ f₂ Y})
    (h₁ : 1 - Real.exp (-(m : ℝ) / 2) - (1 / 4 : ℝ) ^ (r - rA + 1) ≤
      μ₁.real {X | ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (m : ℝ) * r) ≤ f₁ X})
    (h₂ : 1 - Real.exp (-(n : ℝ) / 2) - (1 / 4 : ℝ) ^ (r - rA + 1) ≤
      μ₂.real {Y | ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (n : ℝ) * r) ≤ f₂ Y}) :
    1 - Real.exp (-(m : ℝ) / 2) - Real.exp (-(n : ℝ) / 2) - 2 * (1 / 4 : ℝ) ^ (r - rA + 1) ≤
      (μ₁.prod μ₂).real
        {p | ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (m : ℝ) * r) ≤ f₁ p.1 ∧
          ((r : ℝ) - rA) / Real.sqrt (5184 * (m : ℝ) * r) ≤ f₁ p.1 ∧
          ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (n : ℝ) * r) ≤ f₂ p.2 ∧
          ((r : ℝ) - rA) / Real.sqrt (5184 * (n : ℝ) * r) ≤ f₂ p.2} := by
  let EX := {X | ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (m : ℝ) * r) ≤ f₁ X}
  let EY := {Y | ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (n : ℝ) * r) ≤ f₂ Y}
  have h1c := compl_prob_le_of_le μ₁ hf₁ (by simpa only [sub_sub] using h₁)
  have h2c := compl_prob_le_of_le μ₂ hf₂ (by simpa only [sub_sub] using h₂)
  have hpc : (μ₁.prod μ₂).real (EX ×ˢ EY)ᶜ ≤ Real.exp (-(m : ℝ) / 2) +
      Real.exp (-(n : ℝ) / 2) + 2 * (1 / 4 : ℝ) ^ (r - rA + 1) :=
    (measureReal_mono (fun ⟨_, _⟩ h ↦ by
      rw [Set.mem_compl_iff, Set.mem_prod, not_and_or] at h
      exact h.elim (fun hx ↦ Or.inl ⟨hx, trivial⟩) (fun hy ↦ Or.inr ⟨trivial, hy⟩) :
      (EX ×ˢ EY)ᶜ ⊆ (EXᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ EYᶜ))).trans
      ((measureReal_union_le _ _).trans (by
        simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one, one_mul] at h1c h2c ⊢
        linarith))
  have hprod := prob_ge_of_compl_le (μ₁.prod μ₂) (hf₁.prod hf₂) hpc
  exact (by linarith : 1 - Real.exp (-(m : ℝ) / 2) - Real.exp (-(n : ℝ) / 2) -
    2 * (1 / 4 : ℝ) ^ (r - rA + 1) ≤ (μ₁.prod μ₂).real (EX ×ˢ EY)).trans
    (measureReal_mono fun ⟨_, _⟩ ⟨ha, hb⟩ ↦ ⟨ha, (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)).trans ha, hb,
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.sqrt_nonneg _)).trans hb⟩)

/-- **Asymmetric Initialization (`lemma.initialization`, Stiefel Haar product form)**:
with `c₁ = c₂ = 5184` (`τ = 1 / 12`), the joint alignment event holds with probability at least
`1 - exp(-m / 2) - exp(-n / 2) - 2 * (1 / 4) ^ (r - rA + 1) > 0`. -/
theorem asymmetric_initialization_stiefelHaarProb {m n rA r : ℕ}
    (hrA : 1 ≤ rA) (hrAr : rA < r) (hrm : r ≤ m) (hrn : r ≤ n)
    {U : Matrix (Fin m) (Fin rA) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin rA))
    {V : Matrix (Fin n) (Fin rA) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin rA)) :
    1 - Real.exp (-(m : ℝ) / 2) - Real.exp (-(n : ℝ) / 2) - 2 * (1 / 4 : ℝ) ^ (r - rA + 1) ≤
      ((Matrix.stiefelHaarProb m r hrm).prod (Matrix.stiefelHaarProb n r hrn)).real {p |
        ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (m : ℝ) * r) ≤ (Uᵀ * p.1).singularValue (rA - 1) ∧
        ((r : ℝ) - rA) / Real.sqrt (5184 * (m : ℝ) * r) ≤ (Uᵀ * p.1).singularValue (rA - 1) ∧
        ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (n : ℝ) * r) ≤ (Vᵀ * p.2).singularValue (rA - 1) ∧
        ((r : ℝ) - rA) / Real.sqrt (5184 * (n : ℝ) * r) ≤ (Vᵀ * p.2).singularValue (rA - 1)} := by
  have hX := stiefelHaarProb_real_singularValue_transpose_mul_ge
    hrA hrAr hrm hU (τ := 1 / 12) (by norm_num)
  have hY := stiefelHaarProb_real_singularValue_psi_ge hrA hrAr hrn hV (τ := 1 / 12) (by norm_num)
  rw [div_sqrt_5184_eq, show (3 * (1 / 12 : ℝ)) = 1 / 4 by norm_num] at hX hY
  exact asymm_init_aux _ _ (measurableSet_sv_ge U _) (measurableSet_sv_ge V _) hX hY

/-- **Asymmetric Initialization (`lemma.initialization`, Gaussian polar-projection form)**. -/
theorem asymmetric_initialization_stdGaussianMatrix {m n rA r : ℕ}
    (hrA : 1 ≤ rA) (hrAr : rA < r) (hrm : r ≤ m) (hrn : r ≤ n)
    {U : Matrix (Fin m) (Fin rA) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin rA))
    {V : Matrix (Fin n) (Fin rA) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin rA)) :
    1 - Real.exp (-(m : ℝ) / 2) - Real.exp (-(n : ℝ) / 2) - 2 * (1 / 4 : ℝ) ^ (r - rA + 1) ≤
      ((TauCeti.Probability.stdGaussianMatrix m r).prod
          (TauCeti.Probability.stdGaussianMatrix n r)).real
        {q | ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (m : ℝ) * r) ≤
            (Uᵀ * polarProj q.1).singularValue (rA - 1) ∧
          ((r : ℝ) - rA) / Real.sqrt (5184 * (m : ℝ) * r) ≤
            (Uᵀ * polarProj q.1).singularValue (rA - 1) ∧
          ((r : ℝ) - rA + 1) / Real.sqrt (5184 * (n : ℝ) * r) ≤
            (Vᵀ * polarProj q.2).singularValue (rA - 1) ∧
          ((r : ℝ) - rA) / Real.sqrt (5184 * (n : ℝ) * r) ≤
            (Vᵀ * polarProj q.2).singularValue (rA - 1)} := by
  have hX := stdGaussianMatrix_real_singularValue_transpose_mul_polarProj_ge
    hrA hrAr hrm hU (τ := 1 / 12) (by norm_num)
  have hY := stdGaussianMatrix_real_singularValue_transpose_mul_polarProj_ge
    hrA hrAr hrn hV (τ := 1 / 12) (by norm_num)
  rw [div_sqrt_5184_eq, show (3 * (1 / 12 : ℝ)) = 1 / 4 by norm_num] at hX hY
  exact asymm_init_aux _ _ ((measurableSet_sv_ge U _).preimage (measurable_polarProj m r))
    ((measurableSet_sv_ge V _).preimage (measurable_polarProj n r)) hX hY

/-- **Symmetric Initialization (`lemma.initialization-sym`, Stiefel Haar form)**. -/
theorem symmetric_initialization_stiefelHaarProb {m rB r : ℕ}
    (hrB : 1 ≤ rB) (hrBr : rB < r) (hrm : r ≤ m)
    {U : Matrix (Fin m) (Fin rB) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin rB)) :
    1 - Real.exp (-(m : ℝ) / 2) - (1 / 4 : ℝ) ^ (r - rB + 1) ≤
      (Matrix.stiefelHaarProb m r hrm).real {X |
        ((r : ℝ) - rB + 1) / Real.sqrt (5184 * (m : ℝ) * r) ≤ (Uᵀ * X).singularValue (rB - 1) ∧
        ((r : ℝ) - rB) / Real.sqrt (5184 * (m : ℝ) * r) ≤ (Uᵀ * X).singularValue (rB - 1)} := by
  have h := stiefelHaarProb_real_singularValue_transpose_mul_ge
    hrB hrBr hrm hU (τ := 1 / 12) (by norm_num)
  rw [div_sqrt_5184_eq, show (3 * (1 / 12 : ℝ)) = 1 / 4 by norm_num] at h
  exact h.trans (measureReal_mono fun _ hX ↦ ⟨hX, (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)).trans hX⟩)

/-- **Symmetric Initialization (`lemma.initialization-sym`, Gaussian polar-projection form)**. -/
theorem symmetric_initialization_stdGaussianMatrix {m rB r : ℕ}
    (hrB : 1 ≤ rB) (hrBr : rB < r) (hrm : r ≤ m)
    {U : Matrix (Fin m) (Fin rB) ℝ} (hU : U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin rB)) :
    1 - Real.exp (-(m : ℝ) / 2) - (1 / 4 : ℝ) ^ (r - rB + 1) ≤
      (TauCeti.Probability.stdGaussianMatrix m r).real
        {Z | ((r : ℝ) - rB + 1) / Real.sqrt (5184 * (m : ℝ) * r) ≤
            (Uᵀ * polarProj Z).singularValue (rB - 1) ∧
          ((r : ℝ) - rB) / Real.sqrt (5184 * (m : ℝ) * r) ≤
            (Uᵀ * polarProj Z).singularValue (rB - 1)} := by
  have h := stdGaussianMatrix_real_singularValue_transpose_mul_polarProj_ge
    hrB hrBr hrm hU (τ := 1 / 12) (by norm_num)
  rw [div_sqrt_5184_eq, show (3 * (1 / 12 : ℝ)) = 1 / 4 by norm_num] at h
  exact h.trans (measureReal_mono fun _ hZ ↦ ⟨hZ, (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)).trans hZ⟩)

/-- Existential-constant form of `lemma.initialization` (`proofs-asymmetric-mf.tex:86-92`). -/
theorem asymmetric_initialization_exists :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ {m n rA r : ℕ}, 1 ≤ rA → rA < r → ∀ (hrm : r ≤ m) (hrn : r ≤ n),
        ∀ {U : Matrix (Fin m) (Fin rA) ℝ}, U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin rA) →
        ∀ {V : Matrix (Fin n) (Fin rA) ℝ}, V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin rA) →
          1 - Real.exp (-(m : ℝ) / 2) - Real.exp (-(n : ℝ) / 2) - 2 * (1 / 4 : ℝ) ^ (r - rA + 1) ≤
            ((Matrix.stiefelHaarProb m r hrm).prod (Matrix.stiefelHaarProb n r hrn)).real {p |
              ((r : ℝ) - rA + 1) / Real.sqrt (c₁ * m * r) ≤ (Uᵀ * p.1).singularValue (rA - 1) ∧
              ((r : ℝ) - rA) / Real.sqrt (c₁ * m * r) ≤ (Uᵀ * p.1).singularValue (rA - 1) ∧
              ((r : ℝ) - rA + 1) / Real.sqrt (c₂ * n * r) ≤ (Vᵀ * p.2).singularValue (rA - 1) ∧
              ((r : ℝ) - rA) / Real.sqrt (c₂ * n * r) ≤ (Vᵀ * p.2).singularValue (rA - 1)} :=
  ⟨5184, by norm_num, 5184, by norm_num, fun {m n rA r} hrA hrAr hrm hrn {U} hU {V} hV ↦
    asymmetric_initialization_stiefelHaarProb hrA hrAr hrm hrn hU hV⟩

/-- Existential-constant form of `lemma.initialization-sym` (`proofs-symmetric-mf.tex:96-102`). -/
theorem symmetric_initialization_exists :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {m rB r : ℕ}, 1 ≤ rB → rB < r → ∀ (hrm : r ≤ m),
        ∀ {U : Matrix (Fin m) (Fin rB) ℝ}, U ∈ Matrix.stiefelMatrixSet (Fin m) (Fin rB) →
          1 - Real.exp (-(m : ℝ) / 2) - (1 / 4 : ℝ) ^ (r - rB + 1) ≤
            (Matrix.stiefelHaarProb m r hrm).real {X |
              ((r : ℝ) - rB + 1) / Real.sqrt (c₁ * m * r) ≤ (Uᵀ * X).singularValue (rB - 1) ∧
              ((r : ℝ) - rB) / Real.sqrt (c₁ * m * r) ≤ (Uᵀ * X).singularValue (rB - 1)} :=
  ⟨5184, by norm_num, fun {m rB r} hrB hrBr hrm {U} hU ↦
    symmetric_initialization_stiefelHaarProb hrB hrBr hrm hU⟩

end Papers.arxiv_2506_03133
