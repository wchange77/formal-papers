module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Van Veen, Ajil Jalal, Mahdi
   Soltanolkotabi, Eric Price, Sriram Vishwanath, Alexandros G. Dimakis, "Compressed Sensing
   with Deep Image Prior and Learned Regularization", arXiv:1806.06438 (v4),
   https://arxiv.org/abs/1806.06438. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PacBayes.PsdLowerTail
public import Papers.arxiv_1806_06438.Defs
public import Papers.arxiv_1806_06438.InitAndSpec
public import Papers.arxiv_1806_06438.JacobianPerturbation
public import Papers.arxiv_1806_06438.MethodsAndOpt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Minimum Jacobian Singular Value at Initialization and Theorem 4.1

Formalizes Theorem D.1 (`proofs.tex:156-164`, 1:1 recall of Oliveira's PSD quadratic-form
lower-tail inequality `ProbabilityTheory.oliveira_psd_quadratic_lower_tail`), Lemma C.1
(`proofs.tex:53-58, 143-194`), the explicit overparameterization constant `C = 4.3 × 10^{15}`
(`overparamConst`), Theorem 4.1 (`theory.tex:16-32`, `proofs.tex:3, 81-140`) for an arbitrary
row-orthonormal compressed-sensing matrix `A ∈ ℝ^{m × n}` (`A * Aᵀ = 1`), its existential
constant formulation (`mainthm_exists_const`), and a rectangular (`m = 4 < n = 5`) non-vacuity
witness (`mainthm_nonvacuous`) from Van Veen, Jalal, Soltanolkotabi, Price, Vishwanath, and
Dimakis (*Compressed Sensing with Deep Image Prior and Learned Regularization*,
`arXiv:1806.06438v4`, 2018, updated 2020).

## Main declarations

* `Papers.arxiv_1806_06438.theorem_mineigthm`: Theorem D.1, 1:1 recall of Oliveira's PSD
  quadratic-form lower-tail inequality (`ProbabilityTheory.oliveira_psd_quadratic_lower_tail`).
* `Papers.arxiv_1806_06438.lemma_mineig`: Lemma C.1, minimum row singular value lower bound
  `σ_min(J(W₀)) ≥ (1 / 2) ν √d ‖z‖₂` with probability at least `1 - 2 exp (-n)` when `d ≥ 3828 n`.
* `Papers.arxiv_1806_06438.overparamConst`: explicit overparameterization constant
  `43 * 10 ^ 14 = 4.3 × 10^{15}` from `proofs.tex:139`.
* `Papers.arxiv_1806_06438.DipGdConvergenceBound`, `mainthm_identity`, `mainthm`: Theorem 4.1,
  global geometric convergence of gradient descent on `(1/2) ‖A V ReLU(W z) - y‖₂²` for all
  `τ : ℕ` simultaneously whenever `A * Aᵀ = 1` and `overparamConst * m ≤ d`.
* `Papers.arxiv_1806_06438.mainthm_exists_const`: existential constant `C` form matching
  `theory.tex:23-27`.
* `Papers.arxiv_1806_06438.mainthm_nonvacuous`: rectangular `m = 4, n = 5, d = 4 * overparamConst,
  k = 1` witness verifying `A * Aᵀ = 1`, strict positivity of the probability lower bound, and
  strict contraction.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_1806_06438

/-! ### 1. Theorem D.1 and Lemma C.1 -/

section LemmaMineig

/-- **Theorem D.1** (`proofs.tex:156-164`, Oliveira's PSD quadratic-form lower-tail
inequality): if `A : Fin d → Ω → Matrix (Fin n) (Fin n) ℝ` (`0 < d`) are i.i.d. random positive
semidefinite matrices with entrywise finite second moments and uniform directional `L²`–`L¹`
hypercontractivity `√(𝔼[(uᵀ A₀ u)²]) ≤ h * uᵀ Σ u` (where `Σ = 𝔼[A₀]`), then for every
`δ ∈ (0, 1]`, with probability at least `1 - δ` simultaneously for all `u ∈ ℝ^n`,
`d⁻¹ ∑ ℓ, uᵀ A_ℓ u ≥ (1 - 7 h √((n + 2 log(2 / δ)) / d)) uᵀ Σ u`. -/
theorem theorem_mineigthm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n d : ℕ} (hd : 0 < d)
    {A : Fin d → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA_ind : iIndepFun A μ) (hA_id : ∀ ℓ : Fin d, IdentDistrib (A ℓ) (A ⟨0, hd⟩) μ μ)
    (hA_psd : ∀ᵐ ω ∂μ, (A ⟨0, hd⟩ ω).PosSemidef)
    (hA_lp : ∀ i j : Fin n, MemLp (fun ω ↦ A ⟨0, hd⟩ ω i j) 2 μ)
    {h : ℝ}
    (h_l2 : ∀ u : EuclideanSpace ℝ (Fin n),
      Real.sqrt (∫ ω, ⟪u, (A ⟨0, hd⟩ ω).toEuclideanLin u⟫ ^ 2 ∂μ) ≤
        h * ⟪u, (Matrix.of fun i j ↦ ∫ ω, A ⟨0, hd⟩ ω i j ∂μ).toEuclideanLin u⟫)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ u : EuclideanSpace ℝ (Fin n),
        (1 - 7 * h * Real.sqrt (((n : ℝ) + 2 * Real.log (2 / δ)) / (d : ℝ))) *
          ⟪u, (Matrix.of fun i j ↦ ∫ ω, A ⟨0, hd⟩ ω i j ∂μ).toEuclideanLin u⟫ ≤
          (d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪u, (A ℓ ω).toEuclideanLin u⟫ :=
  oliveira_psd_quadratic_lower_tail hd hA_ind hA_id hA_psd hA_lp h_l2 hδ0 hδ1

private lemma measurePreserving_pairCols_stdGaussianMatrix (n d k : ℕ) :
    MeasurePreserving
      (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
        fun ℓ : Fin d ↦ (fun i : Fin n ↦ p.1 i ℓ, fun j : Fin k ↦ p.2 ℓ j))
      ((stdGaussianMatrix n d).prod (stdGaussianMatrix d k))
      (Measure.pi fun _ : Fin d ↦
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)) := by
  let μV := stdGaussianMatrix n d
  let μW := stdGaussianMatrix d k
  let eV : Fin n × Fin d ≃ (i : Fin d) × Fin n :=
    (Equiv.prodComm (Fin n) (Fin d)).trans (Equiv.sigmaEquivProd (Fin d) (Fin n)).symm
  let eW : Fin d × Fin k ≃ (i : Fin d) × Fin k :=
    (Equiv.sigmaEquivProd (Fin d) (Fin k)).symm
  have hmpV : MeasurePreserving
      (fun V : Matrix (Fin n) (Fin d) ℝ ↦ fun ℓ : Fin d ↦ fun i : Fin n ↦ V i ℓ)
      μV (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    have h1 := measurePreserving_entry_stdGaussianMatrix n d
    have h2 := measurePreserving_piCongrLeft
      (fun _ : (i : Fin d) × Fin n ↦ gaussianReal 0 1) eV
    have h3 := TauCeti.measurePreserving_piCurry (ι := Fin d) (κ := fun _ ↦ Fin n)
      (fun (_ : Fin d) (_ : Fin n) ↦ gaussianReal 0 1)
    have hcomp := (h3.comp h2).comp h1
    convert hcomp using 1
    ext V ℓ i
    simp [Sigma.curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, eV]
  have hmpW : MeasurePreserving
      (fun W : Matrix (Fin d) (Fin k) ℝ ↦ fun ℓ : Fin d ↦ fun j : Fin k ↦ W ℓ j)
      μW (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by
    have h1 := measurePreserving_entry_stdGaussianMatrix d k
    have h2 := measurePreserving_piCongrLeft
      (fun _ : (i : Fin d) × Fin k ↦ gaussianReal 0 1) eW
    have h3 := TauCeti.measurePreserving_piCurry (ι := Fin d) (κ := fun _ ↦ Fin k)
      (fun (_ : Fin d) (_ : Fin k) ↦ gaussianReal 0 1)
    have hcomp := (h3.comp h2).comp h1
    convert hcomp using 1
    ext W ℓ j
    simp [Sigma.curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, eW]
  have hprod := hmpV.prod hmpW
  have harrow := (measurePreserving_arrowProdEquivProdArrow
    (Fin n → ℝ) (Fin k → ℝ) (Fin d)
    (fun _ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    (fun _ ↦ Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)).symm
  have hcomp := harrow.comp hprod
  convert hcomp using 1
  funext p ℓ
  rfl

private lemma iIndepFun_of_measurePreserving {Ω Ω₀ ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] {μ : Measure Ω} {μ₀ : Measure Ω₀}
    {T : Ω → Ω₀} (hT : MeasurePreserving T μ μ₀)
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω₀ → β i}
    (hf_meas : ∀ i, Measurable (f i)) (hf : iIndepFun f μ₀) :
    iIndepFun (fun i ω ↦ f i (T ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω ↦ f i (T ω)) ⁻¹' sets i) =
      T ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω; simp
  have hmeas_sets : ∀ i ∈ S, MeasurableSet (f i ⁻¹' sets i) :=
    fun i hi ↦ (hsets i hi).preimage (hf_meas i)
  have hm : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet hmeas_sets
  rw [hpre, hT.measure_preimage hm.nullMeasurableSet, hf S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact (hT.measure_preimage (hmeas_sets i hi).nullMeasurableSet).symm

private lemma identDistrib_of_measurePreserving {Ω Ω₀ α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace α]
    {μ : Measure Ω} {μ₀ : Measure Ω₀} {T : Ω → Ω₀} (hT : MeasurePreserving T μ μ₀)
    {f g : Ω₀ → α} (hf : AEMeasurable f μ₀) (hfg : IdentDistrib f g μ₀ μ₀) :
    IdentDistrib (f ∘ T) (g ∘ T) μ μ :=
  ⟨hf.comp_quasiMeasurePreserving hT.quasiMeasurePreserving,
    hfg.aemeasurable_snd.comp_quasiMeasurePreserving hT.quasiMeasurePreserving,
    by rw [← AEMeasurable.map_map_of_aemeasurable (hT.map_eq ▸ hf) hT.aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable (hT.map_eq ▸ hfg.aemeasurable_snd) hT.aemeasurable,
      hT.map_eq, hfg.map_eq]⟩

private lemma measurable_dotProduct_const {k : ℕ} (z : Fin k → ℝ) :
    Measurable (fun w : Fin k → ℝ ↦ w ⬝ᵥ z) := by
  dsimp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul_const _

private lemma hasLaw_dotProduct_pi_gaussianReal {k : ℕ} (z : Fin k → ℝ) :
    HasLaw (fun w : Fin k → ℝ ↦ w ⬝ᵥ z)
      (gaussianReal 0 (NNReal.mk (‖WithLp.toLp 2 z‖ ^ 2) (sq_nonneg _)))
      (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by
  induction k with
  | zero =>
    have hz0 : z = 0 := Subsingleton.elim z 0
    subst hz0
    refine ⟨(measurable_dotProduct_const 0).aemeasurable, ?_⟩
    have hzero : (fun w : Fin 0 → ℝ ↦ w ⬝ᵥ (0 : Fin 0 → ℝ)) = fun _ ↦ (0 : ℝ) := by
      ext w; simp [dotProduct]
    rw [hzero, Measure.map_const, measure_univ, one_smul]
    have hvar : NNReal.mk (‖WithLp.toLp 2 (0 : Fin 0 → ℝ)‖ ^ 2) (sq_nonneg _) = 0 := by
      ext; simp [EuclideanSpace.norm_sq_eq]
    rw [hvar, gaussianReal_zero_var]
  | succ k ih =>
    let P_pi : Measure (Fin (k + 1) → ℝ) := Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 1
    let P_split := (gaussianReal (0 : ℝ) 1).prod
      (Measure.pi fun _ : Fin k ↦ gaussianReal (0 : ℝ) 1)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) 0
    let z_tail : Fin k → ℝ := fun j ↦ z j.succ
    have hnorm_sq : ‖WithLp.toLp 2 z‖ ^ 2 = z 0 ^ 2 + ‖WithLp.toLp 2 z_tail‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [z_tail, Real.norm_eq_abs, sq_abs]
    have hdot_eq : (fun w : Fin (k + 1) → ℝ ↦ w ⬝ᵥ z) =
        (fun p : ℝ × (Fin k → ℝ) ↦ z 0 * p.1 + p.2 ⬝ᵥ z_tail) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0) := by
      funext w
      simp only [Function.comp_apply, dotProduct, Fin.sum_univ_succ, z_tail,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Fin.removeNth_zero, Fin.tail]
      rw [mul_comm (w 0) (z 0)]
    have hmap_split : P_pi.map (fun w : Fin (k + 1) → ℝ ↦ w ⬝ᵥ z) =
        P_split.map (fun p : ℝ × (Fin k → ℝ) ↦ z 0 * p.1 + p.2 ⬝ᵥ z_tail) := by
      rw [hdot_eq, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]
    have hind : (fun p : ℝ × (Fin k → ℝ) ↦ z 0 * p.1) ⟂ᵢ[P_split]
        (fun p : ℝ × (Fin k → ℝ) ↦ p.2 ⬝ᵥ z_tail) :=
      indepFun_prod (measurable_const_mul (z 0)) (measurable_dotProduct_const z_tail)
    have hlaw1 : HasLaw (fun p : ℝ × (Fin k → ℝ) ↦ z 0 * p.1)
        (gaussianReal 0 (NNReal.mk (z 0 ^ 2) (sq_nonneg _))) P_split := by
      have h1 : HasLaw (fun p : ℝ × (Fin k → ℝ) ↦ p.1) (gaussianReal 0 1) P_split :=
        measurePreserving_fst.hasLaw
      refine ⟨((measurable_const_mul (z 0)).comp measurable_fst).aemeasurable, ?_⟩
      rw [show (fun p : ℝ × (Fin k → ℝ) ↦ z 0 * p.1) = (fun x : ℝ ↦ z 0 * x) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_const_mul _) measurable_fst, h1.map_eq,
        gaussianReal_map_const_mul]
      simp only [mul_zero, mul_one]
    have hlaw2 : HasLaw (fun p : ℝ × (Fin k → ℝ) ↦ p.2 ⬝ᵥ z_tail)
        (gaussianReal 0 (NNReal.mk (‖WithLp.toLp 2 z_tail‖ ^ 2) (sq_nonneg _))) P_split := by
      have h2 : HasLaw (fun p : ℝ × (Fin k → ℝ) ↦ p.2)
          (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) P_split := measurePreserving_snd.hasLaw
      refine ⟨((measurable_dotProduct_const z_tail).comp measurable_snd).aemeasurable, ?_⟩
      rw [show (fun p : ℝ × (Fin k → ℝ) ↦ p.2 ⬝ᵥ z_tail) =
          (fun w : Fin k → ℝ ↦ w ⬝ᵥ z_tail) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_dotProduct_const z_tail) measurable_snd,
        h2.map_eq, (ih z_tail).map_eq]
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind hlaw1 hlaw2
    refine ⟨(measurable_dotProduct_const z).aemeasurable, ?_⟩
    rw [hmap_split]
    have hsum_fn : (fun p : ℝ × (Fin k → ℝ) ↦ z 0 * p.1 + p.2 ⬝ᵥ z_tail) =
        (fun p : ℝ × (Fin k → ℝ) ↦ z 0 * p.1) + (fun p : ℝ × (Fin k → ℝ) ↦ p.2 ⬝ᵥ z_tail) := rfl
    rw [hsum_fn, hadd, zero_add]
    congr 1
    ext
    simp [hnorm_sq]

private lemma probReal_dotProduct_nonneg_pi_gaussianReal {k : ℕ} {z : Fin k → ℝ} (hz : z ≠ 0) :
    (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).real {w : Fin k → ℝ | 0 ≤ w ⬝ᵥ z} =
      1 / 2 := by
  let P_pi := Measure.pi fun _ : Fin k ↦ gaussianReal (0 : ℝ) 1
  have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hz (funext fun j ↦ congrFun (congrArg WithLp.ofLp h0) j)
  let σ : ℝ := ‖WithLp.toLp 2 z‖
  let vσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hlaw := hasLaw_dotProduct_pi_gaussianReal z
  have hdot_meas := measurable_dotProduct_const z
  have hneg : P_pi.real {w : Fin k → ℝ | 0 ≤ w ⬝ᵥ z} =
      P_pi.real {w : Fin k → ℝ | w ⬝ᵥ z ≤ 0} := by
    have hscale : (gaussianReal (0 : ℝ) vσ).map ((-1 : ℝ) * ·) = gaussianReal 0 vσ := by
      rw [gaussianReal_map_const_mul]; simp
    have h1 : P_pi.real {w : Fin k → ℝ | 0 ≤ w ⬝ᵥ z} =
        (gaussianReal (0 : ℝ) vσ).real (Set.Ici 0) := by
      rw [Measure.real, Measure.real, ← hlaw.map_eq,
        Measure.map_apply hdot_meas measurableSet_Ici]
      rfl
    have h2 : P_pi.real {w : Fin k → ℝ | w ⬝ᵥ z ≤ 0} =
        (gaussianReal (0 : ℝ) vσ).real (Set.Iic 0) := by
      rw [Measure.real, Measure.real, ← hlaw.map_eq,
        Measure.map_apply hdot_meas measurableSet_Iic]
      rfl
    have h3 : (gaussianReal (0 : ℝ) vσ).real (Set.Ici 0) =
        (gaussianReal (0 : ℝ) vσ).real (Set.Iic 0) := by
      conv_lhs => rw [← hscale]
      rw [Measure.real, Measure.map_apply (measurable_const_mul _) measurableSet_Ici]
      have hpre : ((-1 : ℝ) * ·) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
        ext x; simp
      rw [hpre]; rfl
    rw [h1, h2, h3]
  have hzero : P_pi.real {w : Fin k → ℝ | w ⬝ᵥ z = 0} = 0 := by
    have hvσ : vσ ≠ 0 := by
      intro h; exact pow_ne_zero 2 hz_pos.ne' (congrArg NNReal.toReal h)
    have hpre : {w : Fin k → ℝ | w ⬝ᵥ z = 0} = (fun w : Fin k → ℝ ↦ w ⬝ᵥ z) ⁻¹' {(0 : ℝ)} := by
      ext w; simp
    rw [hpre, Measure.real, ← Measure.map_apply hdot_meas (measurableSet_singleton 0), hlaw.map_eq,
      gaussianReal_apply_eq_integral 0 hvσ, setIntegral_measure_zero _ (measure_singleton 0),
      ENNReal.ofReal_zero, ENNReal.toReal_zero]
  have hunion : {w : Fin k → ℝ | 0 ≤ w ⬝ᵥ z} ∪ {w : Fin k → ℝ | w ⬝ᵥ z ≤ 0} = Set.univ := by
    ext w; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total 0 (w ⬝ᵥ z)
  have hinter : {w : Fin k → ℝ | 0 ≤ w ⬝ᵥ z} ∩ {w : Fin k → ℝ | w ⬝ᵥ z ≤ 0} =
      {w : Fin k → ℝ | w ⬝ᵥ z = 0} := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
  have hm2 : MeasurableSet {w : Fin k → ℝ | w ⬝ᵥ z ≤ 0} :=
    measurableSet_le hdot_meas measurable_const
  have hadd := measureReal_union_add_inter (μ := P_pi) (s := {w : Fin k → ℝ | 0 ≤ w ⬝ᵥ z}) hm2
  change P_pi.real ({w | 0 ≤ w ⬝ᵥ z} ∪ {w | w ⬝ᵥ z ≤ 0}) +
      P_pi.real ({w | 0 ≤ w ⬝ᵥ z} ∩ {w | w ⬝ᵥ z ≤ 0}) =
    P_pi.real {w | 0 ≤ w ⬝ᵥ z} + P_pi.real {w | w ⬝ᵥ z ≤ 0} at hadd
  rw [hunion, hinter, probReal_univ, hneg, hzero, add_zero] at hadd
  linarith

private lemma numeric_mineig_factor {n d : ℕ} (hd : 3828 * n ≤ d) (hd_pos : 0 < d) :
    7 * Real.sqrt 6 * Real.sqrt (((n : ℝ) + 2 * Real.log (2 / (2 * Real.exp (-(n : ℝ))))) /
      (d : ℝ)) ≤ 1 / 2 := by
  have hlog : Real.log (2 / (2 * Real.exp (-(n : ℝ)))) = (n : ℝ) := by
    rw [show (2 : ℝ) / (2 * Real.exp (-(n : ℝ))) = Real.exp (n : ℝ) by
      rw [Real.exp_neg]; field_simp]
    exact Real.log_exp (n : ℝ)
  rw [hlog, show ((n : ℝ) + 2 * (n : ℝ)) / (d : ℝ) = 3 * (n : ℝ) / (d : ℝ) by ring]
  have hd_real : (3828 : ℝ) * (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hrad : 3 * (n : ℝ) / (d : ℝ) ≤ 1 / 1276 := by
    rw [div_le_div_iff₀ hd_pos_real (by norm_num)]
    linarith
  have hsq : (7 * Real.sqrt 6 * Real.sqrt (3 * (n : ℝ) / (d : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    calc (7 * Real.sqrt 6 * Real.sqrt (3 * (n : ℝ) / (d : ℝ))) ^ 2
        = 49 * (Real.sqrt 6) ^ 2 * (Real.sqrt (3 * (n : ℝ) / (d : ℝ))) ^ 2 := by ring
      _ = 49 * 6 * (3 * (n : ℝ) / (d : ℝ)) := by
          rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      _ ≤ 49 * 6 * (1 / 1276) := mul_le_mul_of_nonneg_left hrad (by norm_num)
      _ ≤ (1 / 2 : ℝ) ^ 2 := by norm_num
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp hsq

private lemma continuous_minRowSingVal (n p : ℕ) :
    Continuous (fun J : Matrix (Fin n) (Fin p) ℝ ↦ minRowSingVal J) := by
  let toL2Op : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hcont_op : Continuous toL2Op := LinearMap.continuous_of_finiteDimensional toL2Op
  rw [continuous_iff_continuousAt]
  intro J₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hcont_op.tendsto J₀) ε hε] with J hJ
  rw [Real.dist_eq]
  have hlip := abs_minRowSingVal_sub_le J J₀
  have hnorm : Matrix.spectralNorm (J - J₀) = dist (toL2Op J) (toL2Op J₀) := by
    rw [Matrix.spectralNorm_def, dist_eq_norm, ← map_sub]
    rfl
  exact (hlip.trans_eq hnorm).trans_lt hJ

private lemma measurable_dipJacobian (n d k : ℕ) (z : Fin k → ℝ) :
    Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
      dipJacobian p.1 z p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun r ↦ ?_
  obtain ⟨⟨ℓ, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp_rw [dipJacobian_apply]
  have h1 : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
      p.1 i ℓ) := (measurable_pi_apply ℓ).comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
      reluDeriv ((p.2 *ᵥ z) ℓ)) := by
    simp_rw [reluDeriv_def]
    refine (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp ?_
    simp_rw [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun c _ ↦
      ((measurable_pi_apply c).comp ((measurable_pi_apply ℓ).comp measurable_snd)).mul_const _
  exact (h1.mul h2).mul measurable_const

/-- **Lemma C.1** (`proofs.tex:53-58, 143-194`): for independent
`V ~ scaledGaussianMatrix n d ν` (`0 ≤ ν`) and `W ~ stdGaussianMatrix d k`, whenever `3828 * n ≤ d`,
the minimum row singular value of `dipJacobian V z W` satisfies
`σ_min(J(W)) ≥ (1 / 2) ν √d ‖z‖₂` with probability at least `1 - 2 exp (-n)`. -/
theorem lemma_mineig {n d k : ℕ} (hd : 3828 * n ≤ d) {ν : ℝ} (hν : 0 ≤ ν)
    (z : Fin k → ℝ) :
    ((scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)).real
        {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
          (1 / 2 : ℝ) * ν * Real.sqrt d * ‖WithLp.toLp 2 z‖ ≤
            minRowSingVal (dipJacobian p.1 z p.2)} ≥
      1 - 2 * Real.exp (-(n : ℝ)) := by
  let μ := (scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)
  let G : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ) :=
    {p | (1 / 2 : ℝ) * ν * Real.sqrt d * ‖WithLp.toLp 2 z‖ ≤
      minRowSingVal (dipJacobian p.1 z p.2)}
  change μ.real G ≥ 1 - 2 * Real.exp (-(n : ℝ))
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h1 : 1 - 2 * Real.exp (-((0 : ℕ) : ℝ)) = -1 := by norm_num
    rw [h1]
    exact le_trans (by norm_num) measureReal_nonneg
  by_cases hzero : ν = 0 ∨ z = 0
  · have hall : G = Set.univ := by
      ext ⟨V, W⟩
      simp only [G, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases hzero with rfl | rfl
      · simp [minRowSingVal_nonneg]
      · simp [minRowSingVal_nonneg]
    rw [hall, probReal_univ]
    linarith [Real.exp_pos (-(n : ℝ))]
  push Not at hzero
  obtain ⟨hν_ne, hz_ne⟩ := hzero
  have hν_pos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν_ne)
  have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hz_ne (funext fun j ↦ congrFun (congrArg WithLp.ofLp h0) j)
  have hd_pos : 0 < d := by omega
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let μ₀ := (stdGaussianMatrix n d).prod (stdGaussianMatrix d k)
  let scaleMap : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ →
      Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ := fun p ↦ (ν • p.1, p.2)
  have hmp_scale : MeasurePreserving scaleMap μ₀ μ := by
    have h1 : MeasurePreserving (fun V : Matrix (Fin n) (Fin d) ℝ ↦ ν • V)
        (stdGaussianMatrix n d) (scaledGaussianMatrix n d ν) := by
      rw [scaledGaussianMatrix_def]
      exact ⟨(continuous_const_smul ν).measurable, rfl⟩
    exact h1.prod (MeasurePreserving.id (stdGaussianMatrix d k))
  let Ω₀ := Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ
  let pairMap : Ω₀ → Fin d → (Fin n → ℝ) × (Fin k → ℝ) :=
    fun p ℓ ↦ (fun i ↦ p.1 i ℓ, fun j ↦ p.2 ℓ j)
  let P_n : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let P_k : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  let P_pair : Measure ((Fin n → ℝ) × (Fin k → ℝ)) := P_n.prod P_k
  have hmp_pair : MeasurePreserving pairMap μ₀ (Measure.pi fun _ : Fin d ↦ P_pair) :=
    measurePreserving_pairCols_stdGaussianMatrix n d k
  have hrelu_dot_meas : Measurable (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ reluDeriv (q.2 ⬝ᵥ z)) := by
    simp_rw [reluDeriv_def]
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp
      ((measurable_dotProduct_const z).comp measurable_snd)
  let matOfPair : (Fin n → ℝ) × (Fin k → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun q ↦ Matrix.vecMulVec (fun i ↦ q.1 i * reluDeriv (q.2 ⬝ᵥ z))
      (fun i ↦ q.1 i * reluDeriv (q.2 ⬝ᵥ z))
  have hmat_meas : Measurable matOfPair := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [matOfPair, Matrix.vecMulVec_apply]
    exact (((measurable_pi_apply i).comp measurable_fst).mul hrelu_dot_meas).mul
      (((measurable_pi_apply j).comp measurable_fst).mul hrelu_dot_meas)
  let A : Fin d → Ω₀ → Matrix (Fin n) (Fin n) ℝ := fun ℓ p ↦ matOfPair (pairMap p ℓ)
  have hA_ind : iIndepFun A μ₀ := by
    have hpi : iIndepFun (fun (ℓ : Fin d) (f : Fin d → (Fin n → ℝ) × (Fin k → ℝ)) ↦
        matOfPair (f ℓ)) (Measure.pi fun _ : Fin d ↦ P_pair) :=
      (iIndepFun_pi (μ := fun _ : Fin d ↦ P_pair) fun _ ↦ aemeasurable_id).comp
        (fun _ ↦ matOfPair) (fun _ ↦ hmat_meas)
    exact iIndepFun_of_measurePreserving hmp_pair
      (fun ℓ ↦ hmat_meas.comp (measurable_pi_apply ℓ)) hpi
  let ℓ0 : Fin d := ⟨0, hd_pos⟩
  have hA_id : ∀ ℓ : Fin d, IdentDistrib (A ℓ) (A ℓ0) μ₀ μ₀ := fun ℓ ↦ by
    have hev : IdentDistrib (fun f : Fin d → (Fin n → ℝ) × (Fin k → ℝ) ↦ f ℓ)
        (fun f : Fin d → (Fin n → ℝ) × (Fin k → ℝ) ↦ f ℓ0)
        (Measure.pi fun _ : Fin d ↦ P_pair) (Measure.pi fun _ : Fin d ↦ P_pair) :=
      ⟨(measurable_pi_apply ℓ).aemeasurable, (measurable_pi_apply ℓ0).aemeasurable,
        (measurePreserving_eval (fun _ : Fin d ↦ P_pair) ℓ).map_eq.trans
          (measurePreserving_eval (fun _ : Fin d ↦ P_pair) ℓ0).map_eq.symm⟩
    exact identDistrib_of_measurePreserving hmp_pair
      (hmat_meas.comp (measurable_pi_apply ℓ)).aemeasurable (hev.comp hmat_meas)
  have hA_psd : ∀ᵐ p ∂μ₀, (A ℓ0 p).PosSemidef := by
    filter_upwards with p
    simpa only [A, matOfPair, star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (fun i ↦ (pairMap p ℓ0).1 i *
        reluDeriv ((pairMap p ℓ0).2 ⬝ᵥ z))
  have hmp0 : MeasurePreserving (fun p : Ω₀ ↦ pairMap p ℓ0) μ₀ P_pair :=
    (measurePreserving_eval (fun _ : Fin d ↦ P_pair) ℓ0).comp hmp_pair
  have hA_lp : ∀ i j : Fin n, MemLp (fun p : Ω₀ ↦ A ℓ0 p i j) 2 μ₀ := fun i j ↦ by
    have hmentry : Measurable (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ matOfPair q i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hmat_meas)
    rw [show (fun p : Ω₀ ↦ A ℓ0 p i j) = (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ matOfPair q i j) ∘
        (fun p ↦ pairMap p ℓ0) from rfl,
      ← memLp_map_measure_iff hmentry.aestronglyMeasurable hmp0.measurable.aemeasurable,
      hmp0.map_eq]
    have hvi : MemLp (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ q.1 i) 4 P_pair := by
      have hmp_i : MeasurePreserving (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ q.1 i)
          P_pair (gaussianReal 0 1) :=
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).comp measurePreserving_fst
      rw [show (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ q.1 i) =
          id ∘ (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ q.1 i) from rfl,
        ← memLp_map_measure_iff continuous_id.aestronglyMeasurable hmp_i.measurable.aemeasurable,
        hmp_i.map_eq]
      exact memLp_id_gaussianReal 4
    have hvj : MemLp (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ q.1 j) 4 P_pair := by
      have hmp_j : MeasurePreserving (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ q.1 j)
          P_pair (gaussianReal 0 1) :=
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).comp measurePreserving_fst
      rw [show (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ q.1 j) =
          id ∘ (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ q.1 j) from rfl,
        ← memLp_map_measure_iff continuous_id.aestronglyMeasurable hmp_j.measurable.aemeasurable,
        hmp_j.map_eq]
      exact memLp_id_gaussianReal 4
    have htrip : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
    have hprod4 : MemLp (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ q.1 i * q.1 j) 2 P_pair :=
      hvi.fun_mul hvj
    refine hprod4.mono hmentry.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    simp only [matOfPair, Matrix.vecMulVec_apply, Real.norm_eq_abs, abs_mul]
    have hrelu_le : ∀ t : ℝ, |reluDeriv t| ≤ 1 := fun t ↦ by
      by_cases ht : 0 ≤ t
      · rw [reluDeriv_of_nonneg ht]; norm_num
      · rw [reluDeriv_of_neg (not_le.mp ht)]; norm_num
    calc |q.1 i| * |reluDeriv (q.2 ⬝ᵥ z)| * (|q.1 j| * |reluDeriv (q.2 ⬝ᵥ z)|)
        ≤ |q.1 i| * 1 * (|q.1 j| * 1) := by
          gcongr <;> exact hrelu_le _
      _ = |q.1 i| * |q.1 j| := by ring
  have hrelu_int : ∫ w : Fin k → ℝ, reluDeriv (w ⬝ᵥ z) ^ 2 ∂P_k = 1 / 2 := by
    have hsq : (fun w : Fin k → ℝ ↦ reluDeriv (w ⬝ᵥ z) ^ 2) =
        {w : Fin k → ℝ | 0 ≤ w ⬝ᵥ z}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext w
      by_cases hw : 0 ≤ w ⬝ᵥ z
      · rw [Set.indicator_of_mem hw, reluDeriv_of_nonneg hw, one_pow]
      · rw [Set.indicator_of_notMem hw, reluDeriv_of_neg (not_le.mp hw), zero_pow two_ne_zero]
    have hm : MeasurableSet {w : Fin k → ℝ | 0 ≤ w ⬝ᵥ z} :=
      measurableSet_le measurable_const (measurable_dotProduct_const z)
    rw [hsq, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
    exact probReal_dotProduct_nonneg_pi_gaussianReal hz_ne
  have hSigma_eq : (Matrix.of fun i j : Fin n ↦ ∫ p, A ℓ0 p i j ∂μ₀) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    have hmentry : Measurable (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ matOfPair q i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hmat_meas)
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← integral_map hmp0.measurable.aemeasurable hmentry.aestronglyMeasurable, hmp0.map_eq]
    have hsep : (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ matOfPair q i j) =
        fun q ↦ (q.1 i * q.1 j) * reluDeriv (q.2 ⬝ᵥ z) ^ 2 := by
      ext q
      simp only [matOfPair, Matrix.vecMulVec_apply]
      rw [← reluDeriv_sq (q.2 ⬝ᵥ z)]
      ring
    rw [hsep, integral_prod_mul (f := fun v : Fin n → ℝ ↦ v i * v j)
      (g := fun w : Fin k → ℝ ↦ reluDeriv (w ⬝ᵥ z) ^ 2), hrelu_int]
    have hcov : ∫ v : Fin n → ℝ, v i * v j ∂P_n = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      by_cases hij : i = j
      · subst hij
        have hlaw_i : HasLaw (fun v : Fin n → ℝ ↦ v i) (gaussianReal 0 1) P_n :=
          (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
        have hint_sq : ∫ v : Fin n → ℝ, v i * v i ∂P_n =
            ∫ x : ℝ, x ^ 2 ∂(P_n.map (fun v : Fin n → ℝ ↦ v i)) := by
          rw [integral_map (measurable_pi_apply i).aemeasurable
            (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable]
          simp [sq]
        rw [hint_sq, hlaw_i.map_eq, integral_sq_gaussianReal]
        simp
      · have hind_ij : (fun v : Fin n → ℝ ↦ v i) ⟂ᵢ[P_n] (fun v : Fin n → ℝ ↦ v j) :=
          (iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id).indepFun
            hij
        have hmp_i := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
        have hmp_j := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j
        have hid_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal 1).integrable le_rfl
        have hi_int : Integrable (fun v : Fin n → ℝ ↦ v i) P_n :=
          hmp_i.integrable_comp_of_integrable hid_int
        have hj_int : Integrable (fun v : Fin n → ℝ ↦ v j) P_n :=
          hmp_j.integrable_comp_of_integrable hid_int
        have hmul_int := hind_ij.integral_mul_eq_mul_integral hi_int.aestronglyMeasurable
          hj_int.aestronglyMeasurable
        have hi0 : ∫ v : Fin n → ℝ, v i ∂P_n = 0 := by
          have h1 : ∫ x : ℝ, x ∂(P_n.map (fun v : Fin n → ℝ ↦ v i)) =
              ∫ v : Fin n → ℝ, v i ∂P_n :=
            integral_map (measurable_pi_apply i).aemeasurable continuous_id.aestronglyMeasurable
          rw [← h1, hmp_i.map_eq, integral_id_gaussianReal]
        change ∫ v : Fin n → ℝ, ((fun w : Fin n → ℝ ↦ w i) * (fun w : Fin n → ℝ ↦ w j)) v ∂P_n = _
        rw [hmul_int, hi0, zero_mul]
        simp [hij]
    rw [hcov]; ring
  have hSigma_inner : ∀ u : EuclideanSpace ℝ (Fin n),
      ⟪u, (Matrix.of fun i j : Fin n ↦ ∫ p, A ℓ0 p i j ∂μ₀).toEuclideanLin u⟫ =
        (1 / 2 : ℝ) * ‖u‖ ^ 2 := fun u ↦ by
    have hlin : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin u =
        (1 / 2 : ℝ) • u := by
      ext i
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.one_apply, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hSigma_eq, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hl2 : ∀ u : EuclideanSpace ℝ (Fin n),
      Real.sqrt (∫ p, ⟪u, (A ℓ0 p).toEuclideanLin u⟫ ^ 2 ∂μ₀) ≤
        Real.sqrt 6 * ⟪u, (Matrix.of fun i j : Fin n ↦ ∫ p, A ℓ0 p i j ∂μ₀).toEuclideanLin u⟫ := by
    intro u
    rw [hSigma_inner u]
    have hint_eq : ∫ p, ⟪u, (A ℓ0 p).toEuclideanLin u⟫ ^ 2 ∂μ₀ =
        (3 * ‖u‖ ^ 4) * (1 / 2 : ℝ) := by
      have hquad : ∀ p : Ω₀, ⟪u, (A ℓ0 p).toEuclideanLin u⟫ ^ 2 =
          ((pairMap p ℓ0).1 ⬝ᵥ u.ofLp) ^ 4 * reluDeriv ((pairMap p ℓ0).2 ⬝ᵥ z) ^ 2 := fun p ↦ by
        set q := pairMap p ℓ0
        have h1 : ⟪u, (A ℓ0 p).toEuclideanLin u⟫ =
            (q.1 ⬝ᵥ u.ofLp) ^ 2 * reluDeriv (q.2 ⬝ᵥ z) ^ 2 := by
          dsimp only [A, matOfPair]
          change ⟪u, (Matrix.vecMulVec (fun i ↦ q.1 i * reluDeriv (q.2 ⬝ᵥ z))
            (fun i ↦ q.1 i * reluDeriv (q.2 ⬝ᵥ z))).toEuclideanLin u⟫ = _
          rw [sq (q.1 ⬝ᵥ u.ofLp), dotProduct]
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
            Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, sq (reluDeriv _ ^ 2),
          reluDeriv_sq, reluDeriv_mul_self]
      have hmeas_q : Measurable (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦
          (q.1 ⬝ᵥ u.ofLp) ^ 4 * reluDeriv (q.2 ⬝ᵥ z) ^ 2) :=
        (((measurable_dotProduct_const u.ofLp).comp measurable_fst).pow_const 4).mul
          (hrelu_dot_meas.pow_const 2)
      simp_rw [hquad]
      rw [← integral_map hmp0.measurable.aemeasurable hmeas_q.aestronglyMeasurable, hmp0.map_eq,
        integral_prod_mul (f := fun v : Fin n → ℝ ↦ (v ⬝ᵥ u.ofLp) ^ 4)
          (g := fun w : Fin k → ℝ ↦ reluDeriv (w ⬝ᵥ z) ^ 2), hrelu_int]
      congr 1
      have hlaw_u := hasLaw_dotProduct_pi_gaussianReal u.ofLp
      have hnorm_u : NNReal.mk (‖WithLp.toLp 2 u.ofLp‖ ^ 2) (sq_nonneg _) =
          NNReal.mk (‖u‖ ^ 2) (sq_nonneg _) := by
        ext; simp
      have h4 : ∫ v : Fin n → ℝ, (v ⬝ᵥ u.ofLp) ^ 4 ∂P_n =
          ∫ x : ℝ, (x - 0) ^ 4 ∂(P_n.map (fun v : Fin n → ℝ ↦ v ⬝ᵥ u.ofLp)) := by
        rw [integral_map (measurable_dotProduct_const u.ofLp).aemeasurable
          (by fun_prop : Continuous fun x : ℝ ↦ (x - 0) ^ 4).aestronglyMeasurable]
        simp
      rw [h4, hlaw_u.map_eq, hnorm_u, TauCeti.Probability.integral_sub_pow_four_gaussianReal 0]
      simp [sq]
      ring
    rw [hint_eq]
    have hsq : Real.sqrt ((3 * ‖u‖ ^ 4) * (1 / 2 : ℝ)) =
        Real.sqrt 6 * ((1 / 2 : ℝ) * ‖u‖ ^ 2) := by
      have h1 : (3 * ‖u‖ ^ 4) * (1 / 2 : ℝ) = (Real.sqrt 6 * ((1 / 2 : ℝ) * ‖u‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      rw [h1, Real.sqrt_sq (by positivity)]
    exact hsq.le
  have hδ_pos : 0 < 2 * Real.exp (-(n : ℝ)) := by positivity
  have hδ_le1 : 2 * Real.exp (-(n : ℝ)) ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
    have hexp_le : Real.exp (-(n : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp1.le
    linarith
  obtain ⟨E₀, hE₀_meas, hE₀_prob, hE₀_bd⟩ :=
    theorem_mineigthm hd_pos hA_ind hA_id hA_psd hA_lp hl2
      (δ := 2 * Real.exp (-(n : ℝ))) hδ_pos hδ_le1
  have hG_meas : MeasurableSet G :=
    measurableSet_le measurable_const
      ((continuous_minRowSingVal n (d * k)).measurable.comp (measurable_dipJacobian n d k z))
  have hsub : E₀ ⊆ scaleMap ⁻¹' G := by
    intro p hp
    simp only [Set.mem_preimage, G, Set.mem_ofPred_eq, scaleMap]
    refine le_minRowSingVal_of_sq_le hn_pos (dipJacobian (ν • p.1) z p.2) (by positivity) fun u ↦ ?_
    have hgram : dipJacobian (ν • p.1) z p.2 * (dipJacobian (ν • p.1) z p.2)ᵀ =
        (ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2) • ∑ ℓ : Fin d, A ℓ p := by
      rw [dipJacobian_mul_transpose]
      ext i j
      have hz_dot : z ⬝ᵥ z = ‖WithLp.toLp 2 z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      rw [hz_dot, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_comm (ν ^ 2), mul_assoc]
      congr 1
      rw [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, reluDerivVec_apply]
      simp only [Matrix.smul_apply, smul_eq_mul, A, matOfPair, pairMap, Matrix.vecMulVec_apply]
      have hdot_eq : (p.2 *ᵥ z) ℓ = (fun j ↦ p.2 ℓ j) ⬝ᵥ z := rfl
      rw [hdot_eq]
      have hsq_r := reluDeriv_mul_self ((fun j ↦ p.2 ℓ j) ⬝ᵥ z)
      calc ν * p.1 i ℓ * reluDeriv ((fun j ↦ p.2 ℓ j) ⬝ᵥ z) * (ν * p.1 j ℓ)
          = ν ^ 2 * (p.1 i ℓ * (reluDeriv ((fun j ↦ p.2 ℓ j) ⬝ᵥ z) *
              reluDeriv ((fun j ↦ p.2 ℓ j) ⬝ᵥ z)) * p.1 j ℓ) := by rw [hsq_r]; ring
        _ = ν ^ 2 * (p.1 i ℓ * reluDeriv ((fun j ↦ p.2 ℓ j) ⬝ᵥ z) *
              (p.1 j ℓ * reluDeriv ((fun j ↦ p.2 ℓ j) ⬝ᵥ z))) := by ring
    have hinner_gram : ⟪u, (dipJacobian (ν • p.1) z p.2 *
        (dipJacobian (ν • p.1) z p.2)ᵀ).toEuclideanLin u⟫ =
        (ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2) * ∑ ℓ : Fin d, ⟪u, (A ℓ p).toEuclideanLin u⟫ := by
      rw [hgram]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      calc (∑ i : Fin n, ∑ j : Fin n, ∑ ℓ : Fin d,
              ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2 * A ℓ p i j * u.ofLp j * u.ofLp i)
          = ∑ i : Fin n, ∑ ℓ : Fin d, ∑ j : Fin n,
              ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2 * A ℓ p i j * u.ofLp j * u.ofLp i :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ ℓ : Fin d, ∑ i : Fin n, ∑ j : Fin n,
              ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2 * A ℓ p i j * u.ofLp j * u.ofLp i :=
            Finset.sum_comm
        _ = ∑ ℓ : Fin d, ∑ i : Fin n, ∑ j : Fin n,
              ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2 * (A ℓ p i j * u.ofLp j * u.ofLp i) :=
            Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ by ring
    have h_oliveira := hE₀_bd p hp u
    rw [hSigma_inner u] at h_oliveira
    have hfac := numeric_mineig_factor hd hd_pos
    have hquarter : (1 / 4 : ℝ) * ‖u‖ ^ 2 ≤
        (d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪u, (A ℓ p).toEuclideanLin u⟫ := by
      have h1 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖u‖ ^ 2) ≤
          (1 - 7 * Real.sqrt 6 * Real.sqrt (((n : ℝ) +
            2 * Real.log (2 / (2 * Real.exp (-(n : ℝ))))) / (d : ℝ))) *
          ((1 / 2 : ℝ) * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hquarter
      (by positivity : 0 ≤ (d : ℝ) * ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2)
    have hlhs : ((d : ℝ) * ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2) * ((1 / 4 : ℝ) * ‖u‖ ^ 2) =
        ((1 / 2 : ℝ) * ν * Real.sqrt d * ‖WithLp.toLp 2 z‖) ^ 2 * ‖u‖ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd_real_pos.le]
      ring
    have hrhs : ((d : ℝ) * ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2) *
        ((d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪u, (A ℓ p).toEuclideanLin u⟫) =
        ⟪u, (dipJacobian (ν • p.1) z p.2 *
          (dipJacobian (ν • p.1) z p.2)ᵀ).toEuclideanLin u⟫ := by
      rw [hinner_gram, show ((d : ℝ) * ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2) *
          ((d : ℝ)⁻¹ * ∑ ℓ : Fin d, ⟪u, (A ℓ p).toEuclideanLin u⟫) =
          ((d : ℝ) * (d : ℝ)⁻¹) * ((ν ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2) *
          ∑ ℓ : Fin d, ⟪u, (A ℓ p).toEuclideanLin u⟫) by ring,
        mul_inv_cancel₀ hd_real_pos.ne', one_mul]
    linarith
  have hmeas_eq : μ₀.real (scaleMap ⁻¹' G) = μ.real G := by
    rw [Measure.real_def, Measure.real_def, hmp_scale.measure_preimage hG_meas.nullMeasurableSet]
  exact hE₀_prob.trans ((measureReal_mono hsub).trans_eq hmeas_eq)

end LemmaMineig

/-! ### 2. Overparameterization Constant and Quantitative Regime Bounds (`proofs.tex:116-139`) -/

section OverparamBounds

/-- Explicit overparameterization constant `C = 4.3 × 10^{15}` (`proofs.tex:139`). -/
def overparamConst : ℕ := 43 * 10 ^ 14

/-- Definitional expansion of `overparamConst`. -/
theorem overparamConst_def : overparamConst = 43 * 10 ^ 14 := by rfl

/-- Spectral-norm parameter comparison `ν (√d + 2√n) ‖z‖₂ ≤ (‖y‖₂ / √(8n)) √(4n + d)` when
`0 < n`, `16 ≤ d`, and `z ≠ 0` (`proofs.tex:116-119`). -/
theorem beta_ge_spec_bound {n d k : ℕ} (hn : 0 < n) (hd : 16 ≤ d)
    (y : Fin n → ℝ) {z : Fin k → ℝ} (hz : z ≠ 0) :
    let ν : ℝ := (Real.sqrt ((d : ℝ) * (n : ℝ)))⁻¹ *
      (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 z‖)
    ν * (Real.sqrt d + 2 * Real.sqrt n) * ‖WithLp.toLp 2 z‖ ≤
      (‖WithLp.toLp 2 y‖ / Real.sqrt (8 * (n : ℝ))) * Real.sqrt (4 * (n : ℝ) + (d : ℝ)) := by
  intro ν
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_ge : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hz (funext fun j ↦ congrFun (congrArg WithLp.ofLp h0) j)
  let a : ℝ := Real.sqrt n
  let b : ℝ := Real.sqrt d
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hn_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hd_pos
  have ha_sq : a ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hb_sq : b ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hb_ge16 : 16 ≤ b ^ 2 := hb_sq ▸ hd_ge
  have hb8_pos : 0 < b ^ 2 - 8 := by linarith
  have hpoly_mul : (b ^ 2 - 8) *
      (b ^ 4 + 4 * a ^ 2 * b ^ 2 - 8 * b ^ 2 - 32 * a * b - 32 * a ^ 2) =
      (2 * (b ^ 2 - 8) * a - 8 * b) ^ 2 + b ^ 4 * (b ^ 2 - 16) := by
    ring
  have hpoly_nn : 0 ≤ b ^ 4 + 4 * a ^ 2 * b ^ 2 - 8 * b ^ 2 - 32 * a * b - 32 * a ^ 2 := by
    have hprod_nn : 0 ≤ (b ^ 2 - 8) *
        (b ^ 4 + 4 * a ^ 2 * b ^ 2 - 8 * b ^ 2 - 32 * a * b - 32 * a ^ 2) := by
      rw [hpoly_mul]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hb_pos.le 4) (sub_nonneg.mpr hb_ge16))
    exact nonneg_of_mul_nonneg_right hprod_nn hb8_pos
  have hfrac_sq : ((b + 2 * a) / (a * b)) ^ 2 ≤ (4 * a ^ 2 + b ^ 2) / (8 * a ^ 2) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (4 * a ^ 2 + b ^ 2) * (a * b) ^ 2 - (b + 2 * a) ^ 2 * (8 * a ^ 2) =
        a ^ 2 * (b ^ 4 + 4 * a ^ 2 * b ^ 2 - 8 * b ^ 2 - 32 * a * b - 32 * a ^ 2) := by
      ring
    nlinarith [sq_nonneg a]
  have hfrac_le : (b + 2 * a) / (a * b) ≤ Real.sqrt ((4 * a ^ 2 + b ^ 2) / (8 * a ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (b + 2 * a) / (a * b))]
    exact Real.sqrt_le_sqrt hfrac_sq
  have hsqrt_dn : Real.sqrt ((d : ℝ) * (n : ℝ)) = a * b := by
    rw [Real.sqrt_mul hd_pos.le, mul_comm]
  have hlhs_eq : ν * (Real.sqrt d + 2 * Real.sqrt n) * ‖WithLp.toLp 2 z‖ =
      ‖WithLp.toLp 2 y‖ * ((b + 2 * a) / (a * b)) := by
    dsimp only [ν]
    rw [hsqrt_dn]
    field_simp [ha_pos.ne', hb_pos.ne', hz_pos.ne']
    ring
  have hrhs_eq : (‖WithLp.toLp 2 y‖ / Real.sqrt (8 * (n : ℝ))) *
      Real.sqrt (4 * (n : ℝ) + (d : ℝ)) =
      ‖WithLp.toLp 2 y‖ * Real.sqrt ((4 * a ^ 2 + b ^ 2) / (8 * a ^ 2)) := by
    rw [← ha_sq, ← hb_sq, Real.sqrt_div (by positivity)]
    ring
  rw [hlhs_eq, hrhs_eq]
  exact mul_le_mul_of_nonneg_left hfrac_le (norm_nonneg _)

private lemma rpow_two_thirds_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

/-- Perturbation regime inequalities `(2 d R)^{2/3} ≥ 100`, `1500 (2 d R)^{2/3} ≤ d`, and
`4 d^{2/3} n^{1/3} ≤ (2 d R)^{2/3} / 6` for `R = 60 √n` when `0 < n` and
`overparamConst * n ≤ d` (`proofs.tex:131`). -/
theorem pert_regime_of_overparam {n d : ℕ} (hn : 0 < n) (hd : overparamConst * n ≤ d) :
    let R : ℝ := 60 * Real.sqrt n
    (100 : ℝ) ≤ (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) ∧
      1500 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) ≤ (d : ℝ) ∧
      4 * (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤
        (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) / 6 := by
  intro R
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hd_ge : (43 * 10 ^ 14 : ℝ) * (n : ℝ) ≤ (d : ℝ) := by
    have hd' : 43 * 10 ^ 14 * n ≤ d := by simpa [overparamConst] using hd
    exact_mod_cast hd'
  have hd_pos : (0 : ℝ) < d := by nlinarith
  have hbase_nn : 0 ≤ 2 * (d : ℝ) * R := by positivity
  have hbase_sq : (2 * (d : ℝ) * R) ^ 2 = 14400 * (d : ℝ) ^ 2 * (n : ℝ) := by
    dsimp only [R]
    rw [show 2 * (d : ℝ) * (60 * Real.sqrt n) = 120 * (d : ℝ) * Real.sqrt n by ring,
      mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    ring
  have hpow3_eq : ((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) ^ 3 =
      14400 * (d : ℝ) ^ 2 * (n : ℝ) := by
    rw [rpow_two_thirds_pow_three hbase_nn, hbase_sq]
  refine ⟨?_, ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hbase_nn _)
      (by norm_num : 3 ≠ 0)).mp ?_
    rw [hpow3_eq]
    have hd1 : (43 * 10 ^ 14 : ℝ) ≤ d := by nlinarith
    nlinarith [sq_nonneg ((d : ℝ) - 43 * 10 ^ 14)]
  · rw [show 1500 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) ≤ (d : ℝ) ↔
        (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) ≤ (d : ℝ) / 1500 by
      constructor <;> intro h <;> linarith]
    refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg hbase_nn _) (by positivity)
      (by norm_num : 3 ≠ 0)).mp ?_
    rw [hpow3_eq, div_pow, le_div_iff₀ (by norm_num)]
    have hlin : 14400 * (1500 : ℝ) ^ 3 * (n : ℝ) ≤ (d : ℝ) := by linarith
    calc (14400 * (d : ℝ) ^ 2 * (n : ℝ)) * (1500 : ℝ) ^ 3
        = (d : ℝ) ^ 2 * (14400 * (1500 : ℝ) ^ 3 * (n : ℝ)) := by ring
      _ ≤ (d : ℝ) ^ 2 * (d : ℝ) := mul_le_mul_of_nonneg_left hlin (sq_nonneg _)
      _ = (d : ℝ) ^ 3 := by ring
  · refine (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by norm_num : 3 ≠ 0)).mp ?_
    rw [mul_pow, mul_pow, rpow_two_thirds_pow_three hd_pos.le,
      rpow_one_third_pow_three hn_pos.le, div_pow, hpow3_eq]
    have hdn_nn : 0 ≤ (d : ℝ) ^ 2 * (n : ℝ) := by positivity
    linarith

/-- Perturbation contraction bound
`2 √n + √(6 (2 d R)^{2/3} log(d / (3 (2 d R)^{2/3}))) ≤ √d / 12` for `R = 60 √n` when
`0 < n` and `overparamConst * n ≤ d` (`proofs.tex:132-139`). -/
theorem pert_paper_bound_of_overparam {n d : ℕ} (hn : 0 < n) (hd : overparamConst * n ≤ d) :
    let R : ℝ := 60 * Real.sqrt n
    2 * Real.sqrt n +
      Real.sqrt (6 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) *
        Real.log ((d : ℝ) / (3 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)))) ≤
      Real.sqrt d / 12 := by
  intro R
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_ge : (43 * 10 ^ 14 : ℝ) * (n : ℝ) ≤ (d : ℝ) := by
    have hd' : 43 * 10 ^ 14 * n ≤ d := by simpa [overparamConst] using hd
    exact_mod_cast hd'
  have hd_pos : (0 : ℝ) < d := by nlinarith
  let u : ℝ := ((n : ℝ) / (d : ℝ)) ^ (1 / 3 : ℝ)
  let c120 : ℝ := (120 : ℝ) ^ (2 / 3 : ℝ)
  let x : ℝ := 3 * c120 * u
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos hn_pos hd_pos) _
  have hc120_pos : 0 < c120 := Real.rpow_pos_of_pos (by norm_num) _
  have hx_pos : 0 < x := by positivity
  have h2dR_eq : (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) = (d : ℝ) * (c120 * u) := by
    have h1 : 2 * (d : ℝ) * R = 120 * ((d : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
      dsimp only [R]; rw [Real.sqrt_eq_rpow]; ring
    rw [h1, Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow hd_pos.le (by positivity),
      ← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * (2 / 3 : ℝ) = 1 / 3 by norm_num]
    have hu_eq : u = (n : ℝ) ^ (1 / 3 : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ) :=
      Real.div_rpow hn_pos.le hd_pos.le (1 / 3 : ℝ)
    have hd_rpow : (d : ℝ) ^ (2 / 3 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ) = (d : ℝ) := by
      rw [← Real.rpow_add hd_pos]
      norm_num
    dsimp only [c120]
    rw [hu_eq]
    calc (120 : ℝ) ^ (2 / 3 : ℝ) * ((d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))
        = (d : ℝ) ^ (2 / 3 : ℝ) * ((120 : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = ((d : ℝ) ^ (2 / 3 : ℝ) * (d : ℝ) ^ (1 / 3 : ℝ)) *
            ((120 : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ))) := by
          field_simp
      _ = (d : ℝ) * ((120 : ℝ) ^ (2 / 3 : ℝ) *
            ((n : ℝ) ^ (1 / 3 : ℝ) / (d : ℝ) ^ (1 / 3 : ℝ))) := by rw [hd_rpow]
  have hratio : (d : ℝ) / (3 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) = 1 / x := by
    rw [h2dR_eq]
    dsimp only [x]
    field_simp [hd_pos.ne', hc120_pos.ne', hu_pos.ne']
  have hinside : 6 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) *
      Real.log ((d : ℝ) / (3 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))) =
      (d : ℝ) * (2 * (x * Real.log (1 / x))) := by
    rw [hratio, h2dR_eq]
    dsimp only [x]
    ring
  have hnd_le : (n : ℝ) / (d : ℝ) ≤ 1 / (43 * 10 ^ 14 : ℝ) := by
    rw [div_le_div_iff₀ hd_pos (by norm_num)]
    linarith
  have hu_le : u ≤ 1 / 162613 := by
    refine (pow_le_pow_iff_left₀ hu_pos.le (by norm_num) (by norm_num : 3 ≠ 0)).mp ?_
    rw [rpow_one_third_pow_three (div_pos hn_pos hd_pos).le]
    exact hnd_le.trans (by norm_num)
  have hc120_le : c120 ≤ 24.33 := by
    refine (pow_le_pow_iff_left₀ hc120_pos.le (by norm_num) (by norm_num : 3 ≠ 0)).mp ?_
    dsimp only [c120]
    rw [rpow_two_thirds_pow_three (by norm_num)]
    norm_num
  let c : ℝ := 0.0004489
  have hx_le : x ≤ c := by
    calc x = 3 * c120 * u := rfl
      _ ≤ 3 * 24.33 * (1 / 162613) := by gcongr
      _ ≤ c := by dsimp only [c]; norm_num
  have hlog_c_ge1 : 1 ≤ Real.log (1 / c) := by
    have hexp_le : Real.exp 1 ≤ 1 / c :=
      Real.exp_one_lt_d9.le.trans (by dsimp only [c]; norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / c) := Real.log_le_log (Real.exp_pos 1) hexp_le
  have hxlog_le : x * Real.log (1 / x) ≤ c * Real.log (1 / c) := by
    have hcx : 0 < c / x := div_pos (by dsimp only [c]; norm_num) hx_pos
    have hlog_sub : Real.log (c / x) ≤ c / x - 1 := Real.log_le_sub_one_of_pos hcx
    have hxlog_sub : x * Real.log (c / x) ≤ c - x := by
      have h1 := mul_le_mul_of_nonneg_left hlog_sub hx_pos.le
      have h2 : x * (c / x - 1) = c - x := by field_simp [hx_pos.ne']
      linarith
    have hlog_add : Real.log (1 / x) = Real.log (1 / c) + Real.log (c / x) := by
      have hc_ne : c ≠ 0 := by dsimp only [c]; norm_num
      rw [show (1 / x : ℝ) = (1 / c) * (c / x) by field_simp [hx_pos.ne', hc_ne],
        Real.log_mul (by dsimp only [c]; norm_num) hcx.ne']
    have hmul_nn : 0 ≤ (c - x) * (Real.log (1 / c) - 1) :=
      mul_nonneg (sub_nonneg.mpr hx_le) (sub_nonneg.mpr hlog_c_ge1)
    rw [hlog_add, mul_add]
    linarith
  have hlog_c_le : Real.log (1 / c) ≤ 7.715 := by
    refine (Real.log_le_iff_le_exp (by dsimp only [c]; norm_num)).mpr ?_
    have hsplit : Real.exp 7.715 = (Real.exp 1) ^ 7 * Real.exp 0.715 := by
      rw [show (7.715 : ℝ) = (7 : ℕ) * 1 + 0.715 by norm_num, Real.exp_add,
        Real.exp_nat_mul]
    have h1 : (2.7182818283 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 7
    have h2 : ∑ i ∈ Finset.range 6, (0.715 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 0.715 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 6
    have hnum : 1 / c ≤
        (2.7182818283 : ℝ) ^ 7 * ∑ i ∈ Finset.range 6, (0.715 : ℝ) ^ i / (i.factorial : ℝ) := by
      dsimp only [c]
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hprod : (2.7182818283 : ℝ) ^ 7 *
        (∑ i ∈ Finset.range 6, (0.715 : ℝ) ^ i / (i.factorial : ℝ)) ≤
        (Real.exp 1) ^ 7 * Real.exp 0.715 :=
      mul_le_mul h1 h2 (Finset.sum_nonneg fun i _ ↦ by positivity) (by positivity)
    linarith
  have hsqrt_log_le : Real.sqrt (2 * (x * Real.log (1 / x))) ≤ 1 / 12 - 1 / 1000000 := by
    have hrad : 2 * (x * Real.log (1 / x)) ≤ (1 / 12 - 1 / 1000000 : ℝ) ^ 2 := by
      have h1 : x * Real.log (1 / x) ≤ c * 7.715 :=
        hxlog_le.trans (mul_le_mul_of_nonneg_left hlog_c_le (by dsimp only [c]; norm_num))
      have h2 : 2 * (c * 7.715) ≤ (1 / 12 - 1 / 1000000 : ℝ) ^ 2 := by
        dsimp only [c]; norm_num
      linarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 12 - 1 / 1000000)]
    exact Real.sqrt_le_sqrt hrad
  have hsqrt_nd_le : 2 * Real.sqrt ((n : ℝ) / (d : ℝ)) ≤ 1 / 1000000 := by
    have h4 : 2 * Real.sqrt ((n : ℝ) / (d : ℝ)) = Real.sqrt (4 * ((n : ℝ) / (d : ℝ))) := by
      rw [show (4 : ℝ) * ((n : ℝ) / (d : ℝ)) = 2 ^ 2 * ((n : ℝ) / (d : ℝ)) by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h4, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 1000000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hunit : 2 * Real.sqrt ((n : ℝ) / (d : ℝ)) +
      Real.sqrt (2 * (x * Real.log (1 / x))) ≤ 1 / 12 := by
    linarith
  have hlhs_fac : 2 * Real.sqrt n +
      Real.sqrt (6 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) *
        Real.log ((d : ℝ) / (3 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)))) =
      Real.sqrt d * (2 * Real.sqrt ((n : ℝ) / (d : ℝ)) +
        Real.sqrt (2 * (x * Real.log (1 / x)))) := by
    rw [hinside, Real.sqrt_mul hd_pos.le, Real.sqrt_div hn_pos.le]
    have hd_sq : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hd_sq]
  rw [hlhs_fac, show Real.sqrt d / 12 = Real.sqrt d * (1 / 12) by ring]
  exact mul_le_mul_of_nonneg_left hunit (Real.sqrt_nonneg d)

end OverparamBounds

/-! ### 3. Main Global Convergence Theorem and Non-Vacuity Witness (`theory.tex:16-32`) -/

section MainTheorem

private lemma measureReal_inter_ge_add_sub_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have h1 : μ (B ∩ A) + μ (B \ A) = μ B := measure_inter_add_sdiff B hA
  have h2 : μ (B \ A) ≤ μ Aᶜ := measure_mono fun x hx ↦ hx.2
  have h3 : μ B ≤ μ (A ∩ B) + μ Aᶜ := by
    rw [Set.inter_comm]
    exact h1.symm.trans_le (add_le_add_right h2 _)
  have h4 : μ.real B ≤ μ.real (A ∩ B) + μ.real Aᶜ := by
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top μ (A ∩ B), measure_ne_top μ Aᶜ⟩) h3
    rwa [ENNReal.toReal_add (measure_ne_top μ (A ∩ B)) (measure_ne_top μ Aᶜ)] at htoReal
  have hcompl := measureReal_compl (μ := μ) hA
  rw [probReal_univ] at hcompl
  linarith

private lemma continuous_spectralNorm (m p : ℕ) :
    Continuous (fun M : Matrix (Fin m) (Fin p) ℝ ↦ Matrix.spectralNorm M) := by
  simp_rw [Matrix.spectralNorm_def]
  let φ : Matrix (Fin m) (Fin p) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

private lemma continuous_dipJacobian_left (n d k : ℕ) (z : Fin k → ℝ)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    Continuous (fun V : Matrix (Fin n) (Fin d) ℝ ↦ dipJacobian V z W) := by
  let φ : Matrix (Fin n) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin (d * k)) ℝ :=
    { toFun := fun V ↦ dipJacobian V z W
      map_add' := fun V₁ V₂ ↦ by
        ext i r
        obtain ⟨⟨ℓ, j⟩, rfl⟩ := finProdFinEquiv.surjective r
        simp [add_mul]
      map_smul' := fun c V ↦ by
        ext i r
        obtain ⟨⟨ℓ, j⟩, rfl⟩ := finProdFinEquiv.surjective r
        simp [mul_assoc] }
  exact LinearMap.continuous_of_finiteDimensional φ

private lemma continuous_dipResidual (n d k : ℕ) (z : Fin k → ℝ) (y : Fin n → ℝ) :
    Continuous (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
      dipResidual p.1 z y p.2) := by
  have hWz : Continuous (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
      p.2 *ᵥ z) := continuous_snd.matrix_mulVec continuous_const
  have hrelu : Continuous (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
      TauCeti.Probability.reluVec (p.2 *ᵥ z)) := by
    refine continuous_pi fun ℓ ↦ ?_
    simp_rw [TauCeti.Probability.reluVec_apply, TauCeti.Probability.relu_def]
    exact ((continuous_apply ℓ).comp hWz).max continuous_const
  simp_rw [dipResidual_def, dipOutput_def]
  exact (continuous_fst.matrix_mulVec hrelu).sub continuous_const

private lemma continuous_norm_dipResidual (n d k : ℕ) (z : Fin k → ℝ) (y : Fin n → ℝ) :
    Continuous (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
      ‖WithLp.toLp 2 (dipResidual p.1 z y p.2)‖) :=
  continuous_norm.comp
    ((by fun_prop : Continuous (fun v : Fin n → ℝ ↦ WithLp.toLp 2 v)).comp
      (continuous_dipResidual n d k z y))

private lemma measurable_dipGdIterate (m d k : ℕ) (z : Fin k → ℝ) (y : Fin m → ℝ) (η : ℝ)
    (τ : ℕ) :
    Measurable (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
      dipGdIterate p.1 z y η p.2 τ) := by
  induction τ with
  | zero => simpa [dipGdIterate_zero] using measurable_snd
  | succ τ ih =>
    have hpair : Measurable (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
        (p.1, dipGdIterate p.1 z y η p.2 τ)) := measurable_fst.prodMk ih
    have hJ : Measurable (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
        dipJacobian p.1 z (dipGdIterate p.1 z y η p.2 τ)) :=
      (measurable_dipJacobian m d k z).comp hpair
    have hR : Measurable (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
        dipResidual p.1 z y (dipGdIterate p.1 z y η p.2 τ)) :=
      (continuous_dipResidual m d k z y).measurable.comp hpair
    have hstep : Continuous (fun q : Matrix (Fin m) (Fin (d * k)) ℝ × (Fin m → ℝ) ↦
        unvecMat (q.1ᵀ *ᵥ q.2)) := by
      refine continuous_pi fun ℓ ↦ continuous_pi fun j ↦ ?_
      simp only [unvecMat_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      fun_prop
    have hupd : Measurable (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
        dipGdIterate p.1 z y η p.2 τ -
          η • unvecMat ((dipJacobian p.1 z (dipGdIterate p.1 z y η p.2 τ))ᵀ *ᵥ
            dipResidual p.1 z y (dipGdIterate p.1 z y η p.2 τ))) :=
      ih.sub ((continuous_const_smul η).measurable.comp (hstep.measurable.comp (hJ.prodMk hR)))
    simpa only [dipGdIterate_succ, dipGdStep_def] using hupd

private lemma measurePreserving_mul_left_scaledGaussianMatrix {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A * Aᵀ = 1) (ν : ℝ) :
    MeasurePreserving (fun V : Matrix (Fin n) (Fin d) ℝ ↦ A * V)
      (scaledGaussianMatrix n d ν) (scaledGaussianMatrix m d ν) := by
  have hmul : Measurable (fun V : Matrix (Fin n) (Fin d) ℝ ↦ A * V) :=
    (continuous_const.matrix_mul continuous_id : Continuous (fun V ↦ A * V)).measurable
  have hstd : MeasurePreserving (fun G : Matrix (Fin n) (Fin d) ℝ ↦ A * G)
      (stdGaussianMatrix n d) (stdGaussianMatrix m d) := by
    simpa using measurePreserving_transpose_mul_stdGaussianMatrix (n := d) (Q := Aᵀ)
      (by simpa using hA)
  refine ⟨hmul, ?_⟩
  rw [scaledGaussianMatrix_def, scaledGaussianMatrix_def,
    Measure.map_map hmul (continuous_const_smul ν).measurable]
  have hcomp : ((fun V : Matrix (Fin n) (Fin d) ℝ ↦ A * V) ∘ fun G ↦ ν • G) =
      (fun H : Matrix (Fin m) (Fin d) ℝ ↦ ν • H) ∘ fun G ↦ A * G := by
    funext G; simp [Matrix.mul_smul]
  rw [hcomp, ← Measure.map_map (continuous_const_smul ν).measurable hstd.measurable, hstd.map_eq]

/-- High-probability global geometric convergence guarantee of Theorem 4.1 (`theory.tex:16-32`)
for an arbitrary sensing matrix `A ∈ ℝ^{m × n}`. -/
def DipGdConvergenceBound (d : ℕ) {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin k → ℝ) (y : Fin m → ℝ) (ηbar : ℝ) : Prop :=
  let ν : ℝ := (Real.sqrt ((d : ℝ) * (m : ℝ)))⁻¹ *
    (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 z‖)
  let η : ℝ := (ηbar / ‖WithLp.toLp 2 y‖ ^ 2) *
    ((8 * (m : ℝ)) / (4 * (m : ℝ) + (d : ℝ)))
  ((scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)).real
      {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
        ∀ τ : ℕ,
          ‖WithLp.toLp 2 (csDipResidual A p.1 z y (csDipGdIterate A p.1 z y η p.2 τ))‖ ≤
            3 * (1 - ηbar / (8 * (4 * (m : ℝ) + (d : ℝ)))) ^ τ * ‖WithLp.toLp 2 y‖} ≥
    1 - 5 * Real.exp (-(m : ℝ) / 2) - Real.exp (-(d : ℝ) / 2) -
      Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ))

/-- Definitional expansion of `DipGdConvergenceBound`. -/
theorem dipGdConvergenceBound_def (d : ℕ) {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin k → ℝ) (y : Fin m → ℝ) (ηbar : ℝ) :
    DipGdConvergenceBound d A z y ηbar =
      (let ν : ℝ := (Real.sqrt ((d : ℝ) * (m : ℝ)))⁻¹ *
        (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 z‖)
      let η : ℝ := (ηbar / ‖WithLp.toLp 2 y‖ ^ 2) *
        ((8 * (m : ℝ)) / (4 * (m : ℝ) + (d : ℝ)))
      ((scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)).real
          {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
            ∀ τ : ℕ,
              ‖WithLp.toLp 2 (csDipResidual A p.1 z y (csDipGdIterate A p.1 z y η p.2 τ))‖ ≤
                3 * (1 - ηbar / (8 * (4 * (m : ℝ) + (d : ℝ)))) ^ τ * ‖WithLp.toLp 2 y‖} ≥
        1 - 5 * Real.exp (-(m : ℝ) / 2) - Real.exp (-(d : ℝ) / 2) -
          Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ))) := by
  rfl

/-- Characterization of `DipGdConvergenceBound`. -/
@[simp]
theorem dipGdConvergenceBound_iff (d : ℕ) {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin k → ℝ) (y : Fin m → ℝ) (ηbar : ℝ) :
    DipGdConvergenceBound d A z y ηbar ↔
      let ν : ℝ := (Real.sqrt ((d : ℝ) * (m : ℝ)))⁻¹ *
        (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 z‖)
      let η : ℝ := (ηbar / ‖WithLp.toLp 2 y‖ ^ 2) *
        ((8 * (m : ℝ)) / (4 * (m : ℝ) + (d : ℝ)))
      ((scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)).real
          {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
            ∀ τ : ℕ,
              ‖WithLp.toLp 2 (csDipResidual A p.1 z y (csDipGdIterate A p.1 z y η p.2 τ))‖ ≤
                3 * (1 - ηbar / (8 * (4 * (m : ℝ) + (d : ℝ)))) ^ τ * ‖WithLp.toLp 2 y‖} ≥
        1 - 5 * Real.exp (-(m : ℝ) / 2) - Real.exp (-(d : ℝ) / 2) -
          Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ)) := by
  rfl

/-- Identity-sensing core (`A = I_n`) of Theorem 4.1 (`proofs.tex:81-140`): for `z ≠ 0`,
`0 ≤ ηbar ≤ 1`, `ν = (√(d n))⁻¹ (‖y‖₂ / ‖z‖₂)`, and `η = (ηbar / ‖y‖₂²) (8 n / (4 n + d))`,
whenever `overparamConst * n ≤ d`, gradient descent from `W₀ ~ N(0, 1)` with fixed
`V ~ N(0, ν²)` satisfies `‖V ReLU(W_τ z) - y‖₂ ≤ 3 (1 - ηbar / (8 (4 n + d)))^τ ‖y‖₂`
simultaneously for all `τ : ℕ` with probability at least
`1 - 5 exp (-n / 2) - exp (-d / 2) - exp (-4 d^{2/3} n^{1/3})`. -/
theorem mainthm_identity {n d k : ℕ} (hd : overparamConst * n ≤ d)
    {z : Fin k → ℝ} (hz : z ≠ 0) (y : Fin n → ℝ)
    {ηbar : ℝ} (hηbar0 : 0 ≤ ηbar) (hηbar1 : ηbar ≤ 1) :
    let ν : ℝ := (Real.sqrt ((d : ℝ) * (n : ℝ)))⁻¹ *
      (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 z‖)
    let η : ℝ := (ηbar / ‖WithLp.toLp 2 y‖ ^ 2) *
      ((8 * (n : ℝ)) / (4 * (n : ℝ) + (d : ℝ)))
    ((scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)).real
        {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
          ∀ τ : ℕ,
            ‖WithLp.toLp 2 (dipResidual p.1 z y (dipGdIterate p.1 z y η p.2 τ))‖ ≤
              3 * (1 - ηbar / (8 * (4 * (n : ℝ) + (d : ℝ)))) ^ τ * ‖WithLp.toLp 2 y‖} ≥
      1 - 5 * Real.exp (-(n : ℝ) / 2) - Real.exp (-(d : ℝ) / 2) -
        Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  intro ν η
  let μ := (scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)
  let G : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ) :=
    {p | ∀ τ : ℕ,
      ‖WithLp.toLp 2 (dipResidual p.1 z y (dipGdIterate p.1 z y η p.2 τ))‖ ≤
        3 * (1 - ηbar / (8 * (4 * (n : ℝ) + (d : ℝ)))) ^ τ * ‖WithLp.toLp 2 y‖}
  change μ.real G ≥ _
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0 : Real.exp (-((0 : ℕ) : ℝ) / 2) = 1 := by simp
    have h1 : 0 < Real.exp (-(d : ℝ) / 2) := Real.exp_pos _
    have h2 : 0 < Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * ((0 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) :=
      Real.exp_pos _
    linarith [measureReal_nonneg (μ := μ) (s := G)]
  by_cases hy : y = 0
  · subst hy
    have hy0 : ‖WithLp.toLp 2 (0 : Fin n → ℝ)‖ = 0 := by simp
    have hν0 : ν = 0 := by dsimp only [ν]; rw [hy0, zero_div, mul_zero]
    have hsub0 : ({(0 : Matrix (Fin n) (Fin d) ℝ)} ×ˢ
        (Set.univ : Set (Matrix (Fin d) (Fin k) ℝ))) ⊆ G := by
      rintro ⟨V, W⟩ ⟨hV, _⟩ τ
      simp only [Set.mem_singleton_iff] at hV
      subst hV
      have hres0 : dipResidual (0 : Matrix (Fin n) (Fin d) ℝ) z 0
          (dipGdIterate (0 : Matrix (Fin n) (Fin d) ℝ) z 0 η W τ) = 0 := by
        ext i; simp [dipResidual_apply, dipOutput_apply]
      rw [hres0, hy0, mul_zero]
    have hV0 : (scaledGaussianMatrix n d ν).real {(0 : Matrix (Fin n) (Fin d) ℝ)} = 1 := by
      rw [hν0, scaledGaussianMatrix_def, Measure.real,
        Measure.map_apply (continuous_const_smul (0 : ℝ)).measurable (measurableSet_singleton 0)]
      have hpre : (fun G : Matrix (Fin n) (Fin d) ℝ ↦ (0 : ℝ) • G) ⁻¹' {0} = Set.univ := by
        ext M; simp
      rw [hpre, ← Measure.real, probReal_univ]
    have hprod1 : μ.real ({(0 : Matrix (Fin n) (Fin d) ℝ)} ×ˢ
        (Set.univ : Set (Matrix (Fin d) (Fin k) ℝ))) = 1 := by
      simpa [μ, Measure.real, Measure.prod_prod] using hV0
    have hG1 : μ.real G ≥ 1 := hprod1 ▸ measureReal_mono hsub0
    have he1 : 0 < Real.exp (-(n : ℝ) / 2) := Real.exp_pos _
    have he2 : 0 < Real.exp (-(d : ℝ) / 2) := Real.exp_pos _
    have he3 : 0 < Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) :=
      Real.exp_pos _
    linarith
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hd_3828 : 3828 * n ≤ d := by
    have hd' : 43 * 10 ^ 14 * n ≤ d := by simpa [overparamConst] using hd
    omega
  have hd_16 : 16 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hy_pos : 0 < ‖WithLp.toLp 2 y‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hy (funext fun i ↦ congrFun (congrArg WithLp.ofLp h0) i)
  have hz_pos : 0 < ‖WithLp.toLp 2 z‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hz (funext fun j ↦ congrFun (congrArg WithLp.ofLp h0) j)
  have hν_pos : 0 < ν := by
    dsimp only [ν]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hd_real hn_real)))
      (div_pos hy_pos hz_pos)
  have hν_nn : 0 ≤ ν := hν_pos.le
  let α : ℝ := ‖WithLp.toLp 2 y‖ / (4 * Real.sqrt n)
  let β : ℝ := (‖WithLp.toLp 2 y‖ / Real.sqrt (8 * (n : ℝ))) *
    Real.sqrt (4 * (n : ℝ) + (d : ℝ))
  let R : ℝ := 60 * Real.sqrt n
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hR_nn : 0 ≤ R := by positivity
  have hη0 : 0 ≤ η := by dsimp only [η]; positivity
  have hη : η ≤ (β ^ 2)⁻¹ := by
    have hβ_sq : β ^ 2 = (‖WithLp.toLp 2 y‖ ^ 2 / (8 * (n : ℝ))) *
        (4 * (n : ℝ) + (d : ℝ)) := by
      dsimp only [β]
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hinv_eq : (β ^ 2)⁻¹ = (1 / ‖WithLp.toLp 2 y‖ ^ 2) *
        ((8 * (n : ℝ)) / (4 * (n : ℝ) + (d : ℝ))) := by
      rw [hβ_sq]
      have hsum_ne : (4 * (n : ℝ) + (d : ℝ)) ≠ 0 := by positivity
      field_simp [hy_pos.ne', hn_real.ne', hsum_ne]
    rw [hinv_eq]
    dsimp only [η]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hηbar1 (sq_nonneg _)) (by positivity)
  have h_rate : 1 - η * α ^ 2 / 4 = 1 - ηbar / (8 * (4 * (n : ℝ) + (d : ℝ))) := by
    have hsum_ne : (4 * (n : ℝ) + (d : ℝ)) ≠ 0 := by positivity
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_real).ne'
    have hmul_eq : η * α ^ 2 / 4 = ηbar / (8 * (4 * (n : ℝ) + (d : ℝ))) := by
      dsimp only [η, α]
      field_simp [hy_pos.ne', hn_real.ne', hsum_ne, hsqrt_ne]
      rw [Real.sq_sqrt hn_real.le]
      ring
    rw [hmul_eq]
  have h_two_alpha : 2 * α = (1 / 2 : ℝ) * ν * Real.sqrt d * ‖WithLp.toLp 2 z‖ := by
    have hd_sq_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_real).ne'
    have hn_sq_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_real).ne'
    dsimp only [α, ν]
    rw [Real.sqrt_mul hd_real.le]
    field_simp [hy_pos.ne', hz_pos.ne', hd_sq_ne, hn_sq_ne]
    ring
  have h_R_eq : 5 * (3 * ‖WithLp.toLp 2 y‖) / α = R := by
    have hn_sq_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_real).ne'
    dsimp only [α, R]
    field_simp [hy_pos.ne', hn_sq_ne]
    ring
  have h_alpha_div3 : ν * ‖WithLp.toLp 2 z‖ * (Real.sqrt d / 12) = α / 3 := by
    have hd_sq_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_real).ne'
    have hn_sq_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_real).ne'
    dsimp only [ν, α]
    rw [Real.sqrt_mul hd_real.le]
    field_simp [hy_pos.ne', hz_pos.ne', hd_sq_ne, hn_sq_ne]
    ring
  let E₁ : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ) :=
    {p | (1 / 2 : ℝ) * ν * Real.sqrt d * ‖WithLp.toLp 2 z‖ ≤
      minRowSingVal (dipJacobian p.1 z p.2)}
  let E₂_V : Set (Matrix (Fin n) (Fin d) ℝ) :=
    {V | ∀ W : Matrix (Fin d) (Fin k) ℝ,
      Matrix.spectralNorm (dipJacobian V z W) ≤
        ν * (Real.sqrt d + 2 * Real.sqrt n) * ‖WithLp.toLp 2 z‖}
  let E₂ : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ) := E₂_V ×ˢ Set.univ
  let E₃ : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ) :=
    {p | ‖WithLp.toLp 2 (dipResidual p.1 z y p.2)‖ ≤ 3 * ‖WithLp.toLp 2 y‖}
  let E₄ : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ) :=
    {p | ∀ W : Matrix (Fin d) (Fin k) ℝ, Matrix.spectralNorm (W - p.2) ≤ R →
      Matrix.spectralNorm (dipJacobian p.1 z W - dipJacobian p.1 z p.2) ≤
        ν * ‖WithLp.toLp 2 z‖ * pertPaperThreshold n d R}
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_le measurable_const
      ((continuous_minRowSingVal n (d * k)).measurable.comp (measurable_dipJacobian n d k z))
  have hE₂_meas : MeasurableSet E₂ := by
    have hE₂V_eq : E₂_V = ⋂ W : Matrix (Fin d) (Fin k) ℝ,
        {V : Matrix (Fin n) (Fin d) ℝ |
          Matrix.spectralNorm (dipJacobian V z W) ≤
            ν * (Real.sqrt d + 2 * Real.sqrt n) * ‖WithLp.toLp 2 z‖} := by
      ext V; simp [E₂_V]
    have hE₂V_closed : IsClosed E₂_V := by
      rw [hE₂V_eq]
      exact isClosed_iInter fun W ↦
        isClosed_le ((continuous_spectralNorm n (d * k)).comp
          (continuous_dipJacobian_left n d k z W)) continuous_const
    exact hE₂V_closed.measurableSet.prod MeasurableSet.univ
  have hE₃_meas : MeasurableSet E₃ :=
    measurableSet_le (continuous_norm_dipResidual n d k z y).measurable measurable_const
  have hE₁_prob : 1 - 2 * Real.exp (-(n : ℝ) / 2) ≤ μ.real E₁ := by
    have hm := lemma_mineig (k := k) hd_3828 hν_nn z
    have hexp : Real.exp (-(n : ℝ)) ≤ Real.exp (-(n : ℝ) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hE₂_prob : 1 - Real.exp (-(n : ℝ) / 2) ≤ μ.real E₂ := by
    have hs := lemma_spec (n := n) (d := d) hν_nn z
    have hprod : μ.real E₂ = (scaledGaussianMatrix n d ν).real E₂_V := by
      simp [μ, E₂, Measure.real, Measure.prod_prod]
    linarith
  have hE₃_prob : 1 - Real.exp (-(n : ℝ) / 2) - Real.exp (-(d : ℝ) / 2) ≤ μ.real E₃ :=
    lemma_init hn_pos hd_pos z y
  obtain ⟨hM_lo, hM_hi, hexp_le⟩ := pert_regime_of_overparam hn_pos hd
  have hE₄_prob :
      1 - Real.exp (-(n : ℝ) / 2) -
          Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
        μ.real E₄ := by
    have hp := lemma_pert_of_regime (n := n) (d := d) (k := k) hν_nn hR_nn z hM_lo hM_hi
    have hexp : Real.exp (-((2 * (d : ℝ) * R) ^ (2 / 3 : ℝ)) / 6) ≤
        Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have h12 : μ.real E₁ + μ.real E₂ - 1 ≤ μ.real (E₁ ∩ E₂) :=
    measureReal_inter_ge_add_sub_one μ hE₁_meas
  have h123 : μ.real (E₁ ∩ E₂) + μ.real E₃ - 1 ≤ μ.real ((E₁ ∩ E₂) ∩ E₃) :=
    measureReal_inter_ge_add_sub_one μ (hE₁_meas.inter hE₂_meas)
  have h1234 : μ.real ((E₁ ∩ E₂) ∩ E₃) + μ.real E₄ - 1 ≤
      μ.real (((E₁ ∩ E₂) ∩ E₃) ∩ E₄) :=
    measureReal_inter_ge_add_sub_one μ ((hE₁_meas.inter hE₂_meas).inter hE₃_meas)
  have hsub_G : (((E₁ ∩ E₂) ∩ E₃) ∩ E₄) ⊆ G := by
    rintro p ⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩ τ
    simp only [Set.mem_ofPred_eq, E₁] at hp1
    simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, E₂, E₂_V] at hp2
    simp only [Set.mem_ofPred_eq, E₃] at hp3
    simp only [Set.mem_ofPred_eq, E₄] at hp4
    have hres_norm : ∀ W : Matrix (Fin d) (Fin k) ℝ,
        ‖WithLp.toLp 2 (dipResidual p.1 z y W)‖ =
          ‖WithLp.toLp 2 (y - dipOutput p.1 z W)‖ := fun W ↦ by
      rw [show WithLp.toLp 2 (dipResidual p.1 z y W) =
          -WithLp.toLp 2 (y - dipOutput p.1 z W) by ext i; simp [dipResidual_apply],
        norm_neg]
    have h1 : 2 * α ≤ minRowSingVal (dipJacobian p.1 z p.2) := by
      rw [h_two_alpha]; exact hp1
    have h2 : ∀ W : Matrix (Fin d) (Fin k) ℝ,
        Matrix.spectralNorm (W - p.2) ≤ 5 * ‖WithLp.toLp 2 (y - dipOutput p.1 z p.2)‖ / α →
          Matrix.spectralNorm (dipJacobian p.1 z p.2 - dipJacobian p.1 z W) ≤ α / 3 := by
      intro W hW
      have hW_le_R : Matrix.spectralNorm (W - p.2) ≤ R := by
        calc Matrix.spectralNorm (W - p.2)
            ≤ 5 * ‖WithLp.toLp 2 (y - dipOutput p.1 z p.2)‖ / α := hW
          _ = 5 * ‖WithLp.toLp 2 (dipResidual p.1 z y p.2)‖ / α := by rw [hres_norm]
          _ ≤ 5 * (3 * ‖WithLp.toLp 2 y‖) / α := by gcongr
          _ = R := h_R_eq
      have hpert := hp4 W hW_le_R
      rw [pertPaperThreshold_def] at hpert
      have hrev : Matrix.spectralNorm (dipJacobian p.1 z p.2 - dipJacobian p.1 z W) =
          Matrix.spectralNorm (dipJacobian p.1 z W - dipJacobian p.1 z p.2) := by
        rw [← Matrix.spectralNorm_neg, neg_sub]
      have hpb := pert_paper_bound_of_overparam hn_pos hd
      calc Matrix.spectralNorm (dipJacobian p.1 z p.2 - dipJacobian p.1 z W)
          = Matrix.spectralNorm (dipJacobian p.1 z W - dipJacobian p.1 z p.2) := hrev
        _ ≤ ν * ‖WithLp.toLp 2 z‖ *
              (2 * Real.sqrt n +
                Real.sqrt (6 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ) *
                  Real.log ((d : ℝ) / (3 * (2 * (d : ℝ) * R) ^ (2 / 3 : ℝ))))) := hpert
        _ ≤ ν * ‖WithLp.toLp 2 z‖ * (Real.sqrt d / 12) :=
            mul_le_mul_of_nonneg_left hpb (mul_nonneg hν_nn (norm_nonneg _))
        _ = α / 3 := h_alpha_div3
    have h3 : ∀ W : Matrix (Fin d) (Fin k) ℝ, Matrix.spectralNorm (dipJacobian p.1 z W) ≤ β :=
      fun W ↦ (hp2 W).trans (beta_ge_spec_bound hn_pos hd_16 y hz)
    have hmeta := (metathm_dip p.1 z y p.2 hα_pos hβ_pos hη0 hη h1 h2 h3 τ).1
    rw [← hres_norm, ← hres_norm, h_rate] at hmeta
    have hbase_nn : 0 ≤ 1 - ηbar / (8 * (4 * (n : ℝ) + (d : ℝ))) := by
      have hdiv_le : ηbar / (8 * (4 * (n : ℝ) + (d : ℝ))) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    calc ‖WithLp.toLp 2 (dipResidual p.1 z y (dipGdIterate p.1 z y η p.2 τ))‖
        ≤ (1 - ηbar / (8 * (4 * (n : ℝ) + (d : ℝ)))) ^ τ *
            ‖WithLp.toLp 2 (dipResidual p.1 z y p.2)‖ := hmeta
      _ ≤ (1 - ηbar / (8 * (4 * (n : ℝ) + (d : ℝ)))) ^ τ * (3 * ‖WithLp.toLp 2 y‖) :=
          mul_le_mul_of_nonneg_left hp3 (pow_nonneg hbase_nn τ)
      _ = 3 * (1 - ηbar / (8 * (4 * (n : ℝ) + (d : ℝ)))) ^ τ * ‖WithLp.toLp 2 y‖ := by ring
  have hmono : μ.real (((E₁ ∩ E₂) ∩ E₃) ∩ E₄) ≤ μ.real G := measureReal_mono hsub_G
  linarith

/-- **Theorem 4.1** (`theory.tex:16-32`, `proofs.tex:3, 81-140`): for any row-orthonormal
compressed-sensing matrix `A ∈ ℝ^{m × n}` (`A * Aᵀ = 1`), `z ≠ 0`, `0 ≤ ηbar ≤ 1`,
`ν = (√(d m))⁻¹ (‖y‖₂ / ‖z‖₂)`, and `η = (ηbar / ‖y‖₂²) (8 m / (4 m + d))`, whenever
`overparamConst * m ≤ d`, gradient descent from `W₀ ~ N(0, 1)` with fixed `V ~ N(0, ν²)` satisfies
`‖A V ReLU(W_τ z) - y‖₂ ≤ 3 (1 - ηbar / (8 (4 m + d)))^τ ‖y‖₂` simultaneously for all `τ : ℕ`
with probability at least `1 - 5 exp (-m / 2) - exp (-d / 2) - exp (-4 d^{2/3} m^{1/3})`. -/
theorem mainthm {m n d k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A * Aᵀ = 1)
    (hd : overparamConst * m ≤ d) {z : Fin k → ℝ} (hz : z ≠ 0) (y : Fin m → ℝ)
    {ηbar : ℝ} (hηbar0 : 0 ≤ ηbar) (hηbar1 : ηbar ≤ 1) :
    let ν : ℝ := (Real.sqrt ((d : ℝ) * (m : ℝ)))⁻¹ *
      (‖WithLp.toLp 2 y‖ / ‖WithLp.toLp 2 z‖)
    let η : ℝ := (ηbar / ‖WithLp.toLp 2 y‖ ^ 2) *
      ((8 * (m : ℝ)) / (4 * (m : ℝ) + (d : ℝ)))
    ((scaledGaussianMatrix n d ν).prod (stdGaussianMatrix d k)).real
        {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
          ∀ τ : ℕ,
            ‖WithLp.toLp 2 (csDipResidual A p.1 z y (csDipGdIterate A p.1 z y η p.2 τ))‖ ≤
              3 * (1 - ηbar / (8 * (4 * (m : ℝ) + (d : ℝ)))) ^ τ * ‖WithLp.toLp 2 y‖} ≥
      1 - 5 * Real.exp (-(m : ℝ) / 2) - Real.exp (-(d : ℝ) / 2) -
        Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ)) := by
  intro ν η
  let G_id : Set (Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ) :=
    {q | ∀ τ : ℕ, ‖WithLp.toLp 2 (dipResidual q.1 z y (dipGdIterate q.1 z y η q.2 τ))‖ ≤
      3 * (1 - ηbar / (8 * (4 * (m : ℝ) + (d : ℝ)))) ^ τ * ‖WithLp.toLp 2 y‖}
  have hG_id_meas : MeasurableSet G_id := by
    have hEq : G_id = ⋂ τ : ℕ, {q : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
        ‖WithLp.toLp 2 (dipResidual q.1 z y (dipGdIterate q.1 z y η q.2 τ))‖ ≤
          3 * (1 - ηbar / (8 * (4 * (m : ℝ) + (d : ℝ)))) ^ τ * ‖WithLp.toLp 2 y‖} := by
      ext q; simp [G_id]
    rw [hEq]
    refine MeasurableSet.iInter fun τ ↦ ?_
    have hpair : Measurable (fun q : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
        (q.1, dipGdIterate q.1 z y η q.2 τ)) :=
      measurable_fst.prodMk (measurable_dipGdIterate m d k z y η τ)
    have hres : Measurable (fun q : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ ↦
        dipResidual q.1 z y (dipGdIterate q.1 z y η q.2 τ)) :=
      (continuous_dipResidual m d k z y).measurable.comp hpair
    have hnorm : Measurable (fun v : Fin m → ℝ ↦ ‖WithLp.toLp 2 v‖) :=
      (continuous_norm.comp
        (by fun_prop : Continuous (fun v : Fin m → ℝ ↦ WithLp.toLp 2 v))).measurable
    exact measurableSet_le (hnorm.comp hres) measurable_const
  have hmp := (measurePreserving_mul_left_scaledGaussianMatrix (d := d) hA ν).prod
    (MeasurePreserving.id (stdGaussianMatrix d k))
  have hpre : Prod.map (fun V : Matrix (Fin n) (Fin d) ℝ ↦ A * V) id ⁻¹' G_id =
      {p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ |
        ∀ τ : ℕ, ‖WithLp.toLp 2 (csDipResidual A p.1 z y (csDipGdIterate A p.1 z y η p.2 τ))‖ ≤
          3 * (1 - ηbar / (8 * (4 * (m : ℝ) + (d : ℝ)))) ^ τ * ‖WithLp.toLp 2 y‖} := by
    ext ⟨V, W⟩
    simp [G_id, csDipResidual_eq_dipResidual, csDipGdIterate_eq_dipGdIterate]
  have heq := hmp.measureReal_preimage hG_id_meas.nullMeasurableSet
  rw [hpre] at heq
  rw [heq]
  exact mainthm_identity hd hz y hηbar0 hηbar1

/-- Existential constant formulation of Theorem 4.1 matching `theory.tex:23-27`. -/
theorem mainthm_exists_const :
    ∃ C : ℕ, 0 < C ∧ ∀ {m n d k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}, A * Aᵀ = 1 →
      C * m ≤ d → ∀ {z : Fin k → ℝ}, z ≠ 0 → ∀ (y : Fin m → ℝ) {ηbar : ℝ},
        0 ≤ ηbar → ηbar ≤ 1 → DipGdConvergenceBound d A z y ηbar :=
  ⟨overparamConst, by norm_num [overparamConst_def],
    fun {m n d k} {A} hA hd {z} hz y {ηbar} hη0 hη1 ↦
      (dipGdConvergenceBound_iff d A z y ηbar).mpr (mainthm hA hd hz y hη0 hη1)⟩

/-- Rectangular (`m = 4 < n = 5`) non-degenerate witness for Theorem 4.1 at
`d = 4 * overparamConst, k = 1, z = ![1], y = ![1, 0, 0, 0], ηbar = 1`, verifying `A * Aᵀ = 1`,
strict positivity of the probability lower bound, strict geometric contraction factor in `(0, 1)`,
and the full `mainthm` trajectory guarantee. -/
theorem mainthm_nonvacuous :
    let m : ℕ := 4
    let n : ℕ := 5
    let d : ℕ := 4 * overparamConst
    let k : ℕ := 1
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of
      ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 3 / 5, 4 / 5]]
    let z : Fin k → ℝ := ![1]
    let y : Fin m → ℝ := ![1, 0, 0, 0]
    let ηbar : ℝ := 1
    A * Aᵀ = 1 ∧ overparamConst * m ≤ d ∧ z ≠ 0 ∧ y ≠ 0 ∧
      0 < 1 - 5 * Real.exp (-(m : ℝ) / 2) - Real.exp (-(d : ℝ) / 2) -
        Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ)) ∧
      0 < 1 - ηbar / (8 * (4 * (m : ℝ) + (d : ℝ))) ∧
      1 - ηbar / (8 * (4 * (m : ℝ) + (d : ℝ))) < 1 ∧
      DipGdConvergenceBound d A z y ηbar := by
  intro m n d k A z y ηbar
  have hA : A * Aᵀ = 1 := by
    dsimp only [m, n, A]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]; norm_num
  have hd_le : overparamConst * m ≤ d := by omega
  have hz_ne : z ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [z] at h0
  have hy_ne : y ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [y] at h0
  have hd_val : d = 172 * 10 ^ 14 := by dsimp only [d]; rw [overparamConst_def]; norm_num
  have hd_real : (172 * 10 ^ 14 : ℝ) = d := by exact_mod_cast hd_val.symm
  have hprob_pos : 0 < 1 - 5 * Real.exp (-(m : ℝ) / 2) - Real.exp (-(d : ℝ) / 2) -
      Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ)) := by
    have hexp2 : Real.exp (-(m : ℝ) / 2) < 1 / 7 := by
      have hpow : (27 / 10 : ℝ) ^ 2 < Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
      rw [show -(m : ℝ) / 2 = -(2 : ℝ) by norm_num [m], Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith)
    have hexp4 : Real.exp (-4) < 1 / 50 := by
      have hpow : (27 / 10 : ℝ) ^ 4 < Real.exp 4 := by
        rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
      rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)).mpr (by linarith)
    have hexp_d : Real.exp (-(d : ℝ) / 2) < 1 / 50 :=
      (Real.exp_le_exp.mpr (by linarith)).trans_lt hexp4
    have hexp_dm : Real.exp (-4 * (d : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ)) < 1 / 50 := by
      have h1 : 1 ≤ (d : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have h2 : 1 ≤ (m : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by norm_num [m]) (by norm_num)
      have h12 : 1 ≤ (d : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) := by
        simpa using mul_le_mul h1 h2 (by norm_num) (by linarith)
      exact (Real.exp_le_exp.mpr (by linarith)).trans_lt hexp4
    linarith
  have hden_gt : 1 < 8 * (4 * (m : ℝ) + (d : ℝ)) := by norm_num [m]; linarith
  have hfrac_pos : 0 < ηbar / (8 * (4 * (m : ℝ) + (d : ℝ))) := by dsimp only [ηbar]; positivity
  have hfrac_lt : ηbar / (8 * (4 * (m : ℝ) + (d : ℝ))) < 1 := by
    dsimp only [ηbar]; exact (div_lt_one (by linarith)).mpr hden_gt
  refine ⟨hA, hd_le, hz_ne, hy_ne, hprob_pos, by linarith, by linarith,
    (dipGdConvergenceBound_iff d A z y ηbar).mpr
      (mainthm hA hd_le hz_ne y (by norm_num [ηbar]) (by norm_num [ηbar]))⟩

end MainTheorem

end Papers.arxiv_1806_06438

