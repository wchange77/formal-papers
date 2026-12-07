module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-Driven Model Selections of Second-Order Particle Dynamics via Integrating Gaussian
   Processes with Low-Dimensional Interacting Structures", arXiv:2311.00902 (v1),
   https://arxiv.org/abs/2311.00902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2311_00902.EmpiricalSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exploration Measures, Forward Operator Boundedness, and RKHS Injectivity

This module develops the measure-theoretic properties of the energy and alignment exploration
measures $\tilde{\rho}_r^E$ and $\tilde{\rho}_r^A$, the continuous embedding of the product RKHS
$\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$ into $L^2(\tilde{\rho}_r^E) \times
L^2(\tilde{\rho}_r^A)$, the boundedness of the forward interaction operator
$A : L^2(\tilde{\rho}_r) \to L^2(\rho_{\mathbf{Y}})$, coercivity stability under measure
domination, and RKHS injectivity of $A$ under non-degeneracy for `arXiv:2311.00902v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_00902.lintegral_tildeRhoE`,
  `Papers.arxiv_2311_00902.lintegral_tildeRhoA`,
  `Papers.arxiv_2311_00902.isFiniteMeasure_tildeRhoE`,
  `Papers.arxiv_2311_00902.isFiniteMeasure_tildeRhoA`,
  `Papers.arxiv_2311_00902.integral_tildeRhoE`,
  `Papers.arxiv_2311_00902.integral_tildeRhoA`: Lebesgue and Bochner integral identities and
  finiteness of the exploration measures $\tilde{\rho}_r^E, \tilde{\rho}_r^A$.
* `Papers.arxiv_2311_00902.mercerDiagSup`,
  `Papers.arxiv_2311_00902.continuous_of_mercerKernelAssump`,
  `Papers.arxiv_2311_00902.rkhs_apply_sq_le_mercerDiagSup`,
  `Papers.arxiv_2311_00902.rkhsToExplorationL2CLM`: Mercer diagonal supremum bounds and
  canonical continuous linear embedding into $L^2(\tilde{\rho}_r^E) \times L^2(\tilde{\rho}_r^A)$.
* `Papers.arxiv_2311_00902.integrable_sum_norm_sq_interactionForceIcc`,
  `Papers.arxiv_2311_00902.stateL2NormSq_interactionForceIcc_le`,
  `Papers.arxiv_2311_00902.forwardOpL2`,
  `Papers.arxiv_2311_00902.forwardOpRKHS`: $L^2$ boundedness of the forward interaction operator
  and its composition with the RKHS embedding.
* `Papers.arxiv_2311_00902.explorationL2_le_of_satisfiesCoercivity`,
  `Papers.arxiv_2311_00902.coercivity_bound_of_measure_domination`,
  `Papers.arxiv_2311_00902.isOpenPosMeasure_factors_of_isNonDegeneratePairMeasure`,
  `Papers.arxiv_2311_00902.eq_zero_of_stateL2NormSq_eq_zero`,
  `Papers.arxiv_2311_00902.injective_forwardOpRKHS`: coercivity inverse bound, dominated-measure
  transfer, factor open-positivity, and injectivity of $A$ on $\mathcal{H}_{K^E} \times
  \mathcal{H}_{K^A}$.

## Source correspondence

* `\label{assump1}` (`ms.tex:937–940`), `\label{equationinverse}` (`ms.tex:968–970`),
  `\label{def1}`–`\label{def2}` (`ms.tex:985–993`), `\label{coercivityrkhs}` (`ms.tex:995–1002`),
  `\label{assump2}` (`ms.tex:1021–1023`), and injectivity of $A$ on
  $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$ (`ms.tex:1027`; compactness and non-invertibility
  are in `IllPosedness.lean`).
* Bounded Radon–Nikodym domination (`ms.tex:1017`, see `Papers/arxiv_2311_00902/README.md`
  `## Formalization Notes` §2): coercivity does not generally transfer to arbitrary equivalent
  (mutually absolutely continuous) measures (`exists_equiv_measures_not_coercive` in
  `IllPosedness.lean`), and holds under bounded Radon–Nikodym domination
  $\rho_1 \le C_1 \tilde{\rho}_r^E$, $\rho_2 \le C_2 \tilde{\rho}_r^A$
  (`coercivity_bound_of_measure_domination`, `exists_coercivity_of_measure_domination`).
-/

public section

namespace Papers.arxiv_2311_00902

open MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal

/-! ### Section 1: Integral identities and finiteness of $\tilde{\rho}_r^E, \tilde{\rho}_r^A$ -/

private theorem continuous_pairDistIcc {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (i j : Fin N) :
    Continuous (fun X : PosConfig d N ↦ pairDistIcc R hR X i j) := by
  simp only [pairDistIcc_def]
  exact continuous_projIcc.comp (((continuous_apply j).sub (continuous_apply i)).norm)

private theorem measurable_pairDistIcc {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (i j : Fin N) :
    Measurable (fun X : PosConfig d N ↦ pairDistIcc R hR X i j) :=
  (continuous_pairDistIcc R hR i j).measurable

private theorem continuous_norm_pairDiff_sq {d N : ℕ} (i j : Fin N) :
    Continuous (fun X : PosConfig d N ↦ ‖X j - X i‖ ^ 2) :=
  (((continuous_apply j).sub (continuous_apply i)).norm).pow 2

private noncomputable def weightedPairMeasure {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (R : ℝ) (μ : Measure Ω) (distFun : Fin N → Fin N → Ω → Set.Icc (0 : ℝ) R)
    (wFun : Fin N → Fin N → Ω → ℝ) : Measure (Set.Icc (0 : ℝ) R) :=
  ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹ •
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
      (μ.withDensity fun ω ↦ ENNReal.ofReal (wFun p.1 p.2 ω)).map (distFun p.1 p.2)

private theorem offDiagFinset_eq_empty_of_lt_two {N : ℕ} (hN : N < 2) :
    (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro ⟨i, j⟩ _ hij
  exact hij (Fin.ext (by omega))

private theorem weightedPairMeasure_eq_zero_of_lt_two {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : N < 2) (R : ℝ) (μ : Measure Ω) (distFun : Fin N → Fin N → Ω → Set.Icc (0 : ℝ) R)
    (wFun : Fin N → Fin N → Ω → ℝ) :
    weightedPairMeasure R μ distFun wFun = 0 := by
  simp [weightedPairMeasure, offDiagFinset_eq_empty_of_lt_two hN]

private theorem lintegral_weightedPairMeasure {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (R : ℝ) (μ : Measure Ω) (distFun : Fin N → Fin N → Ω → Set.Icc (0 : ℝ) R)
    (wFun : Fin N → Fin N → Ω → ℝ) (hDist : ∀ i j, Measurable (distFun i j))
    (hW : ∀ i j, Measurable (wFun i j)) {f : Set.Icc (0 : ℝ) R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂weightedPairMeasure R μ distFun wFun =
      ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ∫⁻ ω, f (distFun p.1 p.2 ω) * ENNReal.ofReal (wFun p.1 p.2 ω) ∂μ := by
  unfold weightedPairMeasure
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [lintegral_map hf (hDist p.1 p.2),
    lintegral_withDensity_eq_lintegral_mul μ (hW p.1 p.2).ennreal_ofReal
      (show Measurable fun ω ↦ f (distFun p.1 p.2 ω) from hf.comp (hDist p.1 p.2))]
  exact lintegral_congr fun ω ↦ mul_comm _ _

/-- Lebesgue integral representation of the energy exploration measure $\tilde{\rho}_r^E$ for any
measurable $f : [0, R] \to [0, \infty]$. -/
theorem lintegral_tildeRhoE {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (ρX : Measure (PosConfig d N))
    {f : Set.Icc (0 : ℝ) R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂tildeRhoE R hR ρX =
      ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ∫⁻ X, f (pairDistIcc R hR X p.1 p.2) * ENNReal.ofReal (‖X p.2 - X p.1‖ ^ 2) ∂ρX := by
  rw [tildeRhoE_def]
  exact lintegral_weightedPairMeasure R ρX (fun i j X ↦ pairDistIcc R hR X i j)
    (fun i j X ↦ ‖X j - X i‖ ^ 2) (measurable_pairDistIcc R hR)
    (fun i j ↦ (continuous_norm_pairDiff_sq i j).measurable) hf

/-- Lebesgue integral representation of the alignment exploration measure $\tilde{\rho}_r^A$ for
any measurable $f : [0, R] \to [0, \infty]$. -/
theorem lintegral_tildeRhoA {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (ρY : Measure (StateConfig d N))
    {f : Set.Icc (0 : ℝ) R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂tildeRhoA R hR ρY =
      ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ∫⁻ Y, f (pairDistIcc R hR Y.1 p.1 p.2) *
            ENNReal.ofReal (‖Y.2 p.2 - Y.2 p.1‖ ^ 2) ∂ρY := by
  rw [tildeRhoA_def]
  exact lintegral_weightedPairMeasure R ρY (fun i j Y ↦ pairDistIcc R hR Y.1 i j)
    (fun i j Y ↦ ‖Y.2 j - Y.2 i‖ ^ 2)
    (fun i j ↦ (measurable_pairDistIcc R hR i j).comp measurable_fst)
    (fun i j ↦ (continuous_norm_pairDiff_sq i j).measurable.comp measurable_snd) hf

private theorem isFiniteMeasure_weightedPairMeasure {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (R : ℝ) (μ : Measure Ω) (distFun : Fin N → Fin N → Ω → Set.Icc (0 : ℝ) R)
    (wFun : Fin N → Fin N → Ω → ℝ) (hDist : ∀ i j, Measurable (distFun i j))
    (hW : ∀ i j, Measurable (wFun i j)) (hW_nonneg : ∀ i j ω, 0 ≤ wFun i j ω)
    (hInt : ∀ i j, Integrable (wFun i j) μ) :
    IsFiniteMeasure (weightedPairMeasure R μ distFun wFun) := by
  rw [isFiniteMeasure_iff, ← lintegral_one,
    lintegral_weightedPairMeasure R μ distFun wFun hDist hW measurable_const]
  by_cases hN : N < 2
  · simp [offDiagFinset_eq_empty_of_lt_two hN]
  · have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : ((N - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hInv : ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹ < ∞ := by
      rw [ENNReal.inv_lt_top]
      exact pos_iff_ne_zero.mpr (mul_ne_zero hN0 hN1)
    refine ENNReal.mul_lt_top hInv (ENNReal.sum_lt_top.mpr fun p _ ↦ ?_)
    simp only [one_mul]
    exact (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (hW_nonneg p.1 p.2))).mp (hInt p.1 p.2).2

/-- Finiteness of the energy exploration measure $\tilde{\rho}_r^E$ when all squared pairwise
position differences are integrable under $\rho_{\mathbf{X}}$. -/
theorem isFiniteMeasure_tildeRhoE {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {ρX : Measure (PosConfig d N)}
    (hInt : ∀ i j : Fin N, Integrable (fun X ↦ ‖X j - X i‖ ^ 2) ρX) :
    IsFiniteMeasure (tildeRhoE R hR ρX) := by
  rw [tildeRhoE_def]
  exact isFiniteMeasure_weightedPairMeasure R ρX (fun i j X ↦ pairDistIcc R hR X i j)
    (fun i j X ↦ ‖X j - X i‖ ^ 2) (measurable_pairDistIcc R hR)
    (fun i j ↦ (continuous_norm_pairDiff_sq i j).measurable) (fun _ _ _ ↦ sq_nonneg _) hInt

/-- Finiteness of $\tilde{\rho}_r^E$ for the marginal position measure $\rho_{\mathbf{X}} =
(\rho_{\mathbf{Y}})_{\#}\mathrm{fst}$ under pairwise $L^2$ position integrability. -/
theorem isFiniteMeasure_tildeRhoE_map_fst {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {ρY : Measure (StateConfig d N)}
    (hIntX : ∀ i j : Fin N, Integrable (fun Y : StateConfig d N ↦ ‖Y.1 j - Y.1 i‖ ^ 2) ρY) :
    IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst)) := by
  refine isFiniteMeasure_tildeRhoE R hR fun i j ↦ ?_
  exact (integrable_map_measure (continuous_norm_pairDiff_sq i j).aestronglyMeasurable
    measurable_fst.aemeasurable).mpr (hIntX i j)

/-- Finiteness of the alignment exploration measure $\tilde{\rho}_r^A$ when all squared pairwise
velocity differences are integrable under $\rho_{\mathbf{Y}}$. -/
theorem isFiniteMeasure_tildeRhoA {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {ρY : Measure (StateConfig d N)}
    (hInt : ∀ i j : Fin N, Integrable (fun Y : StateConfig d N ↦ ‖Y.2 j - Y.2 i‖ ^ 2) ρY) :
    IsFiniteMeasure (tildeRhoA R hR ρY) := by
  rw [tildeRhoA_def]
  exact isFiniteMeasure_weightedPairMeasure R ρY (fun i j Y ↦ pairDistIcc R hR Y.1 i j)
    (fun i j Y ↦ ‖Y.2 j - Y.2 i‖ ^ 2)
    (fun i j ↦ (measurable_pairDistIcc R hR i j).comp measurable_fst)
    (fun i j ↦ (continuous_norm_pairDiff_sq i j).measurable.comp measurable_snd)
    (fun _ _ _ ↦ sq_nonneg _) hInt

private theorem integral_weightedPairMeasure_of_integrable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (R : ℝ) (μ : Measure Ω) (distFun : Fin N → Fin N → Ω → Set.Icc (0 : ℝ) R)
    (wFun : Fin N → Fin N → Ω → ℝ) (hDist : ∀ i j, Measurable (distFun i j))
    (hW : ∀ i j, Measurable (wFun i j)) (hW_nonneg : ∀ i j ω, 0 ≤ wFun i j ω)
    {h : Set.Icc (0 : ℝ) R → ℝ} (hh : Measurable h)
    (hInt : Integrable h (weightedPairMeasure R μ distFun wFun)) :
    ∫ r, h r ∂weightedPairMeasure R μ distFun wFun =
      ((N : ℝ) * ((N - 1 : ℕ) : ℝ))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ∫ ω, h (distFun p.1 p.2 ω) * wFun p.1 p.2 ω ∂μ := by
  by_cases hN : N < 2
  · rw [weightedPairMeasure_eq_zero_of_lt_two hN, offDiagFinset_eq_empty_of_lt_two hN]
    simp
  · set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2)
    set c : ℝ≥0∞ := ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : ((N - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc0 : c ≠ 0 := by
      simp only [c, ne_eq, ENNReal.inv_eq_zero]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.natCast_ne_top (N - 1))
    have hcTop : c ≠ ∞ := by
      simp only [c, ne_eq, ENNReal.inv_eq_top]
      exact mul_ne_zero hN0 hN1
    have hcToReal : c.toReal = ((N : ℝ) * ((N - 1 : ℕ) : ℝ))⁻¹ := by
      simp only [c, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    set ν : Fin N × Fin N → Measure (Set.Icc (0 : ℝ) R) := fun p ↦
      (μ.withDensity fun ω ↦ ENNReal.ofReal (wFun p.1 p.2 ω)).map (distFun p.1 p.2)
    have hSumInt : Integrable h (∑ p ∈ S, ν p) :=
      (integrable_smul_measure hc0 hcTop).mp hInt
    unfold weightedPairMeasure
    change ∫ r, h r ∂(c • ∑ p ∈ S, ν p) = _
    rw [integral_smul_measure, smul_eq_mul, hcToReal]
    congr 1
    rw [integral_finsetSum_measure (fun p hp ↦
      hSumInt.mono_measure (Finset.single_le_sum (f := ν) (fun q _ ↦ Measure.zero_le (ν q)) hp))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [ν]
    rw [integral_map (hDist p.1 p.2).aemeasurable hh.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul (hW p.1 p.2).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hW_nonneg p.1 p.2 ω), smul_eq_mul, mul_comm]

/-- Bochner integral identity for $\tilde{\rho}_r^E$ and any measurable integrable test function
$h : [0, R] \to \mathbb{R}$. -/
theorem integral_tildeRhoE_of_integrable {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρX : Measure (PosConfig d N)) {h : Set.Icc (0 : ℝ) R → ℝ}
    (hh : Measurable h) (hInt : Integrable h (tildeRhoE R hR ρX)) :
    ∫ r, h r ∂tildeRhoE R hR ρX =
      ((N : ℝ) * ((N - 1 : ℕ) : ℝ))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ∫ X, h (pairDistIcc R hR X p.1 p.2) * ‖X p.2 - X p.1‖ ^ 2 ∂ρX := by
  rw [tildeRhoE_def] at hInt ⊢
  exact integral_weightedPairMeasure_of_integrable R ρX
    (fun i j X ↦ pairDistIcc R hR X i j) (fun i j X ↦ ‖X j - X i‖ ^ 2)
    (measurable_pairDistIcc R hR) (fun i j ↦ (continuous_norm_pairDiff_sq i j).measurable)
    (fun _ _ _ ↦ sq_nonneg _) hh hInt

/-- Bochner integral identity for $\tilde{\rho}_r^A$ and any measurable integrable test function
$h : [0, R] \to \mathbb{R}$. -/
theorem integral_tildeRhoA_of_integrable {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) {h : Set.Icc (0 : ℝ) R → ℝ}
    (hh : Measurable h) (hInt : Integrable h (tildeRhoA R hR ρY)) :
    ∫ r, h r ∂tildeRhoA R hR ρY =
      ((N : ℝ) * ((N - 1 : ℕ) : ℝ))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ∫ Y, h (pairDistIcc R hR Y.1 p.1 p.2) * ‖Y.2 p.2 - Y.2 p.1‖ ^ 2 ∂ρY := by
  rw [tildeRhoA_def] at hInt ⊢
  exact integral_weightedPairMeasure_of_integrable R ρY
    (fun i j Y ↦ pairDistIcc R hR Y.1 i j) (fun i j Y ↦ ‖Y.2 j - Y.2 i‖ ^ 2)
    (fun i j ↦ (measurable_pairDistIcc R hR i j).comp measurable_fst)
    (fun i j ↦ (continuous_norm_pairDiff_sq i j).measurable.comp measurable_snd)
    (fun _ _ _ ↦ sq_nonneg _) hh hInt

/-- Bochner integral identity for $\tilde{\rho}_r^E$ and any bounded measurable function
$h : [0, R] \to \mathbb{R}$ under pairwise $L^2$ position integrability. -/
theorem integral_tildeRhoE {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) {ρX : Measure (PosConfig d N)}
    (hIntX : ∀ i j : Fin N, Integrable (fun X ↦ ‖X j - X i‖ ^ 2) ρX)
    {h : Set.Icc (0 : ℝ) R → ℝ} (hh : Measurable h) {C : ℝ} (hBdd : ∀ r, ‖h r‖ ≤ C) :
    ∫ r, h r ∂tildeRhoE R hR ρX =
      ((N : ℝ) * ((N - 1 : ℕ) : ℝ))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ∫ X, h (pairDistIcc R hR X p.1 p.2) * ‖X p.2 - X p.1‖ ^ 2 ∂ρX := by
  have : IsFiniteMeasure (tildeRhoE R hR ρX) := isFiniteMeasure_tildeRhoE R hR hIntX
  exact integral_tildeRhoE_of_integrable R hR ρX hh
    (Integrable.of_bound hh.aestronglyMeasurable C (Filter.Eventually.of_forall hBdd))

/-- Bochner integral identity for $\tilde{\rho}_r^A$ and any bounded measurable function
$h : [0, R] \to \mathbb{R}$ under pairwise $L^2$ velocity integrability. -/
theorem integral_tildeRhoA {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) {ρY : Measure (StateConfig d N)}
    (hIntV : ∀ i j : Fin N, Integrable (fun Y : StateConfig d N ↦ ‖Y.2 j - Y.2 i‖ ^ 2) ρY)
    {h : Set.Icc (0 : ℝ) R → ℝ} (hh : Measurable h) {C : ℝ} (hBdd : ∀ r, ‖h r‖ ≤ C) :
    ∫ r, h r ∂tildeRhoA R hR ρY =
      ((N : ℝ) * ((N - 1 : ℕ) : ℝ))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ∫ Y, h (pairDistIcc R hR Y.1 p.1 p.2) * ‖Y.2 p.2 - Y.2 p.1‖ ^ 2 ∂ρY := by
  have : IsFiniteMeasure (tildeRhoA R hR ρY) := isFiniteMeasure_tildeRhoA R hR hIntV
  exact integral_tildeRhoA_of_integrable R hR ρY hh
    (Integrable.of_bound hh.aestronglyMeasurable C (Filter.Eventually.of_forall hBdd))

/-- Bochner integral identity for $\tilde{\rho}_r^E$ and any continuous
$h : [0, R] \to \mathbb{R}$ under pairwise $L^2$ position integrability. -/
theorem integral_tildeRhoE_of_continuous {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {ρX : Measure (PosConfig d N)}
    (hIntX : ∀ i j : Fin N, Integrable (fun X ↦ ‖X j - X i‖ ^ 2) ρX)
    {h : Set.Icc (0 : ℝ) R → ℝ} (hh : Continuous h) :
    ∫ r, h r ∂tildeRhoE R hR ρX =
      ((N : ℝ) * ((N - 1 : ℕ) : ℝ))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ∫ X, h (pairDistIcc R hR X p.1 p.2) * ‖X p.2 - X p.1‖ ^ 2 ∂ρX := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  exact integral_tildeRhoE R hR hIntX hh.measurable fun r ↦ hC r trivial

/-- Bochner integral identity for $\tilde{\rho}_r^A$ and any continuous
$h : [0, R] \to \mathbb{R}$ under pairwise $L^2$ velocity integrability. -/
theorem integral_tildeRhoA_of_continuous {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {ρY : Measure (StateConfig d N)}
    (hIntV : ∀ i j : Fin N, Integrable (fun Y : StateConfig d N ↦ ‖Y.2 j - Y.2 i‖ ^ 2) ρY)
    {h : Set.Icc (0 : ℝ) R → ℝ} (hh : Continuous h) :
    ∫ r, h r ∂tildeRhoA R hR ρY =
      ((N : ℝ) * ((N - 1 : ℕ) : ℝ))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ∫ Y, h (pairDistIcc R hR Y.1 p.1 p.2) * ‖Y.2 p.2 - Y.2 p.1‖ ^ 2 ∂ρY := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  exact integral_tildeRhoA R hR hIntV hh.measurable fun r ↦ hC r trivial

/-! ### Section 2: Mercer diagonal supremum and RKHS-to-$L^2(\tilde{\rho}_r)$ embedding -/

/-- Supremum $\kappa^2 = \sup_{r \in [0, R]} K(r, r)$ of the diagonal of a kernel $K$ on $[0, R]$.
-/
noncomputable def mercerDiagSup (R : ℝ)
    (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ) : ℝ :=
  ⨆ r : Set.Icc (0 : ℝ) R, K r r

theorem mercerDiagSup_def (R : ℝ) (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ) :
    mercerDiagSup R K = ⨆ r : Set.Icc (0 : ℝ) R, K r r := by rfl

/-- Every diagonal value $K(r, r)$ of a Mercer kernel on $[0, R]$ is bounded above by
`mercerDiagSup R K`. -/
theorem le_mercerDiagSup {R : ℝ} {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hK : IsMercerKernel R K) (r : Set.Icc (0 : ℝ) R) :
    K r r ≤ mercerDiagSup R K := by
  rw [mercerDiagSup_def]
  exact le_ciSup hK.bddAbove_diag r

/-- The diagonal supremum `mercerDiagSup R K` of a Mercer kernel is nonnegative. -/
theorem mercerDiagSup_nonneg {R : ℝ} {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hK : IsMercerKernel R K) :
    0 ≤ mercerDiagSup R K := by
  by_cases hR : 0 ≤ R
  · let r₀ : Set.Icc (0 : ℝ) R := ⟨0, Set.left_mem_Icc.mpr hR⟩
    exact (hK.diag_nonneg r₀).trans (le_mercerDiagSup hK r₀)
  · have : IsEmpty (Set.Icc (0 : ℝ) R) := ⟨fun r ↦ hR (r.2.1.trans r.2.2)⟩
    simp [mercerDiagSup_def]

section SingleRKHS

variable {R : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc (0 : ℝ) R) ℝ] {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}

private theorem continuous_of_isMercerKernel (hK : IsMercerKernel R K)
    (hScalar : RKHS.IsScalarIdKernel H K) (φ : H) :
    Continuous φ := by
  refine RKHS.continuous_of_continuous_kernel ?_ φ
  have hEq : (fun p : Set.Icc (0 : ℝ) R × Set.Icc (0 : ℝ) R ↦ RKHS.kernel H p.1 p.2) =
      fun p ↦ Function.uncurry K p • ContinuousLinearMap.id ℝ ℝ := by
    ext ⟨r, r'⟩
    rw [(RKHS.isScalarIdKernel_iff H K).mp hScalar r r']
    rfl
  rw [hEq]
  exact (isMercerKernel_iff.mp hK).1.smul continuous_const

/-- Pointwise squared evaluation bound $(\varphi(r))^2 \le \kappa^2 \|\varphi\|_{\mathcal{H}_K}^2$
for any scalar RKHS with Mercer kernel $K$. -/
theorem rkhs_apply_sq_le_mercerDiagSup (hK : IsMercerKernel R K)
    (hScalar : RKHS.IsScalarIdKernel H K) (φ : H) (r : Set.Icc (0 : ℝ) R) :
    (φ r) ^ 2 ≤ mercerDiagSup R K * ‖φ‖ ^ 2 := by
  have h1 : ‖φ r‖ ≤ Real.sqrt (K r r) * ‖φ‖ := hScalar.norm_apply_le φ r
  calc
    (φ r) ^ 2 = ‖φ r‖ ^ 2 := (Real.norm_eq_abs (φ r) ▸ sq_abs (φ r)).symm
    _ ≤ (Real.sqrt (K r r) * ‖φ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = K r r * ‖φ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (hK.diag_nonneg r)]
    _ ≤ mercerDiagSup R K * ‖φ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_mercerDiagSup hK r) (sq_nonneg _)

private noncomputable def rkhsToContinuousMapCLM (hK : IsMercerKernel R K)
    (hScalar : RKHS.IsScalarIdKernel H K) :
    H →L[ℝ] C(Set.Icc (0 : ℝ) R, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨φ, continuous_of_isMercerKernel hK hScalar φ⟩
      map_add' := fun φ ψ ↦ by ext r; simp
      map_smul' := fun c φ ↦ by ext r; simp }
    (Real.sqrt (mercerDiagSup R K))
    fun φ ↦ by
      refine ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) |>.mpr ?_
      intro r
      exact (hScalar.norm_apply_le φ r).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_mercerDiagSup hK r)) (norm_nonneg _))

private noncomputable def rkhsToSingleL2CLM (hK : IsMercerKernel R K)
    (hScalar : RKHS.IsScalarIdKernel H K) (μ : Measure (Set.Icc (0 : ℝ) R)) [IsFiniteMeasure μ] :
    H →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
  (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).comp (rkhsToContinuousMapCLM hK hScalar)

private theorem rkhsToSingleL2CLM_ae_eq (hK : IsMercerKernel R K)
    (hScalar : RKHS.IsScalarIdKernel H K) (μ : Measure (Set.Icc (0 : ℝ) R)) [IsFiniteMeasure μ]
    (φ : H) :
    (rkhsToSingleL2CLM hK hScalar μ φ : Set.Icc (0 : ℝ) R → ℝ) =ᵐ[μ] φ :=
  ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μ (rkhsToContinuousMapCLM hK hScalar φ)

private theorem norm_rkhsToSingleL2CLM_sq (hK : IsMercerKernel R K)
    (hScalar : RKHS.IsScalarIdKernel H K) (μ : Measure (Set.Icc (0 : ℝ) R)) [IsFiniteMeasure μ]
    (φ : H) :
    ‖rkhsToSingleL2CLM hK hScalar μ φ‖ ^ 2 = ∫ r, (φ r) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪ContinuousMap.toLp (E := ℝ) 2 μ ℝ (rkhsToContinuousMapCLM hK hScalar φ),
    ContinuousMap.toLp (E := ℝ) 2 μ ℝ (rkhsToContinuousMapCLM hK hScalar φ)⟫ = _
  rw [ContinuousMap.inner_toLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  change φ r * starRingEnd ℝ (φ r) = (φ r) ^ 2
  simp [sq]

end SingleRKHS

section PairRKHSAssump

variable {R : ℝ}
  {HE HA : Type*} [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
  [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
  [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
  [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
  {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}

private theorem mercerE_of_assump (h : MercerKernelAssump R HE HA KE KA) : IsMercerKernel R KE :=
  (mercerKernelAssump_iff.mp h).2.1

private theorem mercerA_of_assump (h : MercerKernelAssump R HE HA KE KA) : IsMercerKernel R KA :=
  (mercerKernelAssump_iff.mp h).2.2.1

private theorem scalarE_of_assump (h : MercerKernelAssump R HE HA KE KA) :
    RKHS.IsScalarIdKernel HE KE :=
  (mercerKernelAssump_iff.mp h).2.2.2.1

private theorem scalarA_of_assump (h : MercerKernelAssump R HE HA KE KA) :
    RKHS.IsScalarIdKernel HA KA :=
  (mercerKernelAssump_iff.mp h).2.2.2.2

/-- Under `MercerKernelAssump`, every function in `HE` and every function in `HA` is continuous on
$[0, R]$. -/
theorem continuous_of_mercerKernelAssump (hMercer : MercerKernelAssump R HE HA KE KA) :
    (∀ φE : HE, Continuous φE) ∧ (∀ φA : HA, Continuous φA) :=
  ⟨continuous_of_isMercerKernel (mercerE_of_assump hMercer) (scalarE_of_assump hMercer),
    continuous_of_isMercerKernel (mercerA_of_assump hMercer) (scalarA_of_assump hMercer)⟩

end PairRKHSAssump

section ExplorationEmbedding

variable {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
  {HE HA : Type*} [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
  [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
  [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
  [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
  {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}

/-- Canonical continuous linear embedding of $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$
(equipped with the $\ell^2$ product norm) into
$L^2(\tilde{\rho}_r^E) \times L^2(\tilde{\rho}_r^A)$. -/
noncomputable def rkhsToExplorationL2CLM (hMercer : MercerKernelAssump R HE HA KE KA)
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] :
    WithLp 2 (HE × HA) →L[ℝ]
      WithLp 2
        (MeasureTheory.Lp ℝ 2 (tildeRhoE R hR (ρY.map Prod.fst)) ×
          MeasureTheory.Lp ℝ 2 (tildeRhoA R hR ρY)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
      (MeasureTheory.Lp ℝ 2 (tildeRhoE R hR (ρY.map Prod.fst)))
      (MeasureTheory.Lp ℝ 2 (tildeRhoA R hR ρY))).symm.toContinuousLinearMap.comp
    (((rkhsToSingleL2CLM (mercerE_of_assump hMercer) (scalarE_of_assump hMercer)
          (tildeRhoE R hR (ρY.map Prod.fst))).prodMap
        (rkhsToSingleL2CLM (mercerA_of_assump hMercer) (scalarA_of_assump hMercer)
          (tildeRhoA R hR ρY))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ HE HA).toContinuousLinearMap)

/-- Almost-everywhere evaluation of the energy component of `rkhsToExplorationL2CLM`. -/
theorem rkhsToExplorationL2CLM_fst_ae_eq (hMercer : MercerKernelAssump R HE HA KE KA)
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] (φ : WithLp 2 (HE × HA)) :
    ((rkhsToExplorationL2CLM R hR hMercer ρY φ).fst : Set.Icc (0 : ℝ) R → ℝ) =ᵐ[
        tildeRhoE R hR (ρY.map Prod.fst)] φ.fst :=
  rkhsToSingleL2CLM_ae_eq (mercerE_of_assump hMercer) (scalarE_of_assump hMercer)
    (tildeRhoE R hR (ρY.map Prod.fst)) φ.fst

/-- Almost-everywhere evaluation of the alignment component of `rkhsToExplorationL2CLM`. -/
theorem rkhsToExplorationL2CLM_snd_ae_eq (hMercer : MercerKernelAssump R HE HA KE KA)
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] (φ : WithLp 2 (HE × HA)) :
    ((rkhsToExplorationL2CLM R hR hMercer ρY φ).snd : Set.Icc (0 : ℝ) R → ℝ) =ᵐ[
        tildeRhoA R hR ρY] φ.snd :=
  rkhsToSingleL2CLM_ae_eq (mercerA_of_assump hMercer) (scalarA_of_assump hMercer)
    (tildeRhoA R hR ρY) φ.snd

/-- The squared product-$L^2$ norm of `rkhsToExplorationL2CLM` equals
$\|\varphi^E\|_{L^2(\tilde{\rho}_r^E)}^2 + \|\varphi^A\|_{L^2(\tilde{\rho}_r^A)}^2$. -/
theorem norm_rkhsToExplorationL2CLM_sq (hMercer : MercerKernelAssump R HE HA KE KA)
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] (φ : WithLp 2 (HE × HA)) :
    ‖rkhsToExplorationL2CLM R hR hMercer ρY φ‖ ^ 2 =
      (∫ r, (φ.fst r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
        (∫ r, (φ.snd r) ^ 2 ∂tildeRhoA R hR ρY) := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact congrArg₂ (· + ·)
    (norm_rkhsToSingleL2CLM_sq (mercerE_of_assump hMercer) (scalarE_of_assump hMercer) _ φ.fst)
    (norm_rkhsToSingleL2CLM_sq (mercerA_of_assump hMercer) (scalarA_of_assump hMercer) _ φ.snd)

end ExplorationEmbedding

/-! ### Section 3: Boundedness of $A : L^2(\tilde{\rho}_r) \to L^2(\rho_{\mathbf{Y}})$ -/

private theorem norm_add_sq_le_two_mul_norm_sq {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private theorem norm_sum_smul_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    ‖∑ j ∈ s, c j • v j‖ ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (c j) ^ 2 * ‖v j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ s, c j • v j‖ ≤ ∑ j ∈ s, ‖c j • v j‖ := norm_sum_le s fun j ↦ c j • v j
  have h2 : ‖∑ j ∈ s, c j • v j‖ ^ 2 ≤ (∑ j ∈ s, ‖c j • v j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖c j • v j‖)
  simp only [one_mul, mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  have hEq : (∑ j ∈ s, ‖c j • v j‖ ^ 2) = ∑ j ∈ s, (c j) ^ 2 * ‖v j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hEq] at hcs
  exact h2.trans hcs

private theorem sum_erase_eq_sum_offDiag {N : ℕ} (g : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2), g p.1 p.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [ne_comm]

private theorem sum_norm_sq_interactionForceIcc_le {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) :
    ∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2 ≤
      (2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          ((φE (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.1 p.2 - Y.1 p.1‖ ^ 2 +
            (φA (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.2 p.2 - Y.2 p.1‖ ^ 2) := by
  by_cases hN : N < 2
  · rw [offDiagFinset_eq_empty_of_lt_two hN]
    simp only [Finset.sum_empty, mul_zero]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hErase : (Finset.univ : Finset (Fin N)).erase i = ∅ := by
      rw [Finset.erase_eq_empty_iff]
      right
      ext j
      simp [Fin.ext (show j.1 = i.1 by omega)]
    rw [interactionForceIcc_apply_erase_self, hErase]
    simp
  · have hCard : ∀ i : Fin N, ((Finset.univ.erase i).card : ℝ) = ((N - 1 : ℕ) : ℝ) := fun i ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hEach : ∀ i : Fin N,
        ‖interactionForceIcc R hR φE φA Y i‖ ^ 2 ≤
          (2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
            ∑ j ∈ Finset.univ.erase i,
              ((φE (pairDistIcc R hR Y.1 i j)) ^ 2 * ‖Y.1 j - Y.1 i‖ ^ 2 +
                (φA (pairDistIcc R hR Y.1 i j)) ^ 2 * ‖Y.2 j - Y.2 i‖ ^ 2) := by
      intro i
      rw [interactionForceIcc_apply_erase_self, Finset.sum_add_distrib, smul_add]
      have hSplit := norm_add_sq_le_two_mul_norm_sq
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, φE (pairDistIcc R hR Y.1 i j) • (Y.1 j - Y.1 i))
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, φA (pairDistIcc R hR Y.1 i j) • (Y.2 j - Y.2 i))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs] at hSplit
      have hE := norm_sum_smul_sq_le (Finset.univ.erase i)
        (fun j ↦ φE (pairDistIcc R hR Y.1 i j)) (fun j ↦ Y.1 j - Y.1 i)
      have hA := norm_sum_smul_sq_le (Finset.univ.erase i)
        (fun j ↦ φA (pairDistIcc R hR Y.1 i j)) (fun j ↦ Y.2 j - Y.2 i)
      rw [hCard i] at hE hA
      have hComb : 2 * (((N : ℝ)⁻¹) ^ 2 *
            ‖∑ j ∈ Finset.univ.erase i, φE (pairDistIcc R hR Y.1 i j) • (Y.1 j - Y.1 i)‖ ^ 2) +
          2 * (((N : ℝ)⁻¹) ^ 2 *
            ‖∑ j ∈ Finset.univ.erase i, φA (pairDistIcc R hR Y.1 i j) • (Y.2 j - Y.2 i)‖ ^ 2) ≤
          2 * (((N : ℝ)⁻¹) ^ 2 * (((N - 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.univ.erase i,
              (φE (pairDistIcc R hR Y.1 i j)) ^ 2 * ‖Y.1 j - Y.1 i‖ ^ 2)) +
          2 * (((N : ℝ)⁻¹) ^ 2 * (((N - 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.univ.erase i,
              (φA (pairDistIcc R hR Y.1 i j)) ^ 2 * ‖Y.2 j - Y.2 i‖ ^ 2)) := by
        gcongr
      refine hSplit.trans (hComb.trans (le_of_eq ?_))
      rw [Finset.sum_add_distrib]
      ring
    calc
      ∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2 ≤
          ∑ i : Fin N, (2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
            ∑ j ∈ Finset.univ.erase i,
              ((φE (pairDistIcc R hR Y.1 i j)) ^ 2 * ‖Y.1 j - Y.1 i‖ ^ 2 +
                (φA (pairDistIcc R hR Y.1 i j)) ^ 2 * ‖Y.2 j - Y.2 i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hEach i
      _ = (2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              ((φE (pairDistIcc R hR Y.1 i j)) ^ 2 * ‖Y.1 j - Y.1 i‖ ^ 2 +
                (φA (pairDistIcc R hR Y.1 i j)) ^ 2 * ‖Y.2 j - Y.2 i‖ ^ 2) := by
        rw [← Finset.mul_sum]
      _ = _ := by rw [sum_erase_eq_sum_offDiag]

private theorem measurable_interactionForceIcc_apply {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {φE φA : Set.Icc (0 : ℝ) R → ℝ} (hφE : Measurable φE) (hφA : Measurable φA) (i : Fin N) :
    Measurable (fun Y : StateConfig d N ↦ interactionForceIcc R hR φE φA Y i) := by
  simp only [interactionForceIcc_def]
  refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).const_smul (N : ℝ)⁻¹
  have hDist : Measurable (fun Y : StateConfig d N ↦ pairDistIcc R hR Y.1 i j) :=
    (measurable_pairDistIcc R hR i j).comp measurable_fst
  have hDiffX : Measurable (fun Y : StateConfig d N ↦ Y.1 j - Y.1 i) :=
    (((continuous_apply j).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_fst)).measurable
  have hDiffV : Measurable (fun Y : StateConfig d N ↦ Y.2 j - Y.2 i) :=
    (((continuous_apply j).comp continuous_snd).sub
      ((continuous_apply i).comp continuous_snd)).measurable
  exact ((hφE.comp hDist).smul hDiffX).add ((hφA.comp hDist).smul hDiffV)

private theorem integrable_pair_terms_of_memLp {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) {φE φA : Set.Icc (0 : ℝ) R → ℝ}
    (hφE_meas : Measurable φE) (hφA_meas : Measurable φA)
    (hφE_lp : MemLp φE 2 (tildeRhoE R hR (ρY.map Prod.fst)))
    (hφA_lp : MemLp φA 2 (tildeRhoA R hR ρY)) {p : Fin N × Fin N}
    (hp : p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2)) :
    Integrable (fun Y : StateConfig d N ↦
        (φE (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.1 p.2 - Y.1 p.1‖ ^ 2) ρY ∧
      Integrable (fun Y : StateConfig d N ↦
        (φA (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.2 p.2 - Y.2 p.1‖ ^ 2) ρY := by
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2)
  set c : ℝ≥0∞ := ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞))⁻¹
  have hc0 : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.natCast_ne_top (N - 1))
  constructor
  · have hFin : ∫⁻ r, ENNReal.ofReal ((φE r) ^ 2) ∂tildeRhoE R hR (ρY.map Prod.fst) < ∞ :=
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
        hφE_lp.integrable_sq.2
    rw [lintegral_tildeRhoE R hR (ρY.map Prod.fst)
      ((hφE_meas.pow_const 2).ennreal_ofReal)] at hFin
    have hSumLt : (∑ q ∈ S, ∫⁻ X, ENNReal.ofReal ((φE (pairDistIcc R hR X q.1 q.2)) ^ 2) *
        ENNReal.ofReal (‖X q.2 - X q.1‖ ^ 2) ∂(ρY.map Prod.fst)) < ∞ := by
      by_contra hTop
      rw [not_lt_top_iff] at hTop
      change c * _ < ∞ at hFin
      rw [hTop, ENNReal.mul_top hc0] at hFin
      exact lt_irrefl ∞ hFin
    have hpLt : ∫⁻ X, ENNReal.ofReal ((φE (pairDistIcc R hR X p.1 p.2)) ^ 2) *
        ENNReal.ofReal (‖X p.2 - X p.1‖ ^ 2) ∂(ρY.map Prod.fst) < ∞ :=
      (Finset.single_le_sum (fun _ _ ↦ zero_le) hp).trans_lt hSumLt
    have hMeasX : Measurable (fun X : PosConfig d N ↦
        ENNReal.ofReal ((φE (pairDistIcc R hR X p.1 p.2)) ^ 2) *
          ENNReal.ofReal (‖X p.2 - X p.1‖ ^ 2)) :=
      (((hφE_meas.comp (measurable_pairDistIcc R hR p.1 p.2)).pow_const 2).ennreal_ofReal).mul
        (continuous_norm_pairDiff_sq p.1 p.2).measurable.ennreal_ofReal
    rw [lintegral_map hMeasX measurable_fst] at hpLt
    have hMeasY : Measurable (fun Y : StateConfig d N ↦
        (φE (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.1 p.2 - Y.1 p.1‖ ^ 2) :=
      ((hφE_meas.comp ((measurable_pairDistIcc R hR p.1 p.2).comp measurable_fst)).pow_const
        2).mul ((continuous_norm_pairDiff_sq p.1 p.2).measurable.comp measurable_fst)
    refine ⟨hMeasY.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    simpa only [ENNReal.ofReal_mul (sq_nonneg _)] using hpLt
  · have hFin : ∫⁻ r, ENNReal.ofReal ((φA r) ^ 2) ∂tildeRhoA R hR ρY < ∞ :=
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
        hφA_lp.integrable_sq.2
    rw [lintegral_tildeRhoA R hR ρY ((hφA_meas.pow_const 2).ennreal_ofReal)] at hFin
    have hSumLt : (∑ q ∈ S, ∫⁻ Y, ENNReal.ofReal ((φA (pairDistIcc R hR Y.1 q.1 q.2)) ^ 2) *
        ENNReal.ofReal (‖Y.2 q.2 - Y.2 q.1‖ ^ 2) ∂ρY) < ∞ := by
      by_contra hTop
      rw [not_lt_top_iff] at hTop
      change c * _ < ∞ at hFin
      rw [hTop, ENNReal.mul_top hc0] at hFin
      exact lt_irrefl ∞ hFin
    have hpLt : ∫⁻ Y, ENNReal.ofReal ((φA (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2) *
        ENNReal.ofReal (‖Y.2 p.2 - Y.2 p.1‖ ^ 2) ∂ρY < ∞ :=
      (Finset.single_le_sum (fun _ _ ↦ zero_le) hp).trans_lt hSumLt
    have hMeasY : Measurable (fun Y : StateConfig d N ↦
        (φA (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.2 p.2 - Y.2 p.1‖ ^ 2) :=
      ((hφA_meas.comp ((measurable_pairDistIcc R hR p.1 p.2).comp measurable_fst)).pow_const
        2).mul ((continuous_norm_pairDiff_sq p.1 p.2).measurable.comp measurable_snd)
    refine ⟨hMeasY.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    simpa only [ENNReal.ofReal_mul (sq_nonneg _)] using hpLt

/-- Integrability of $\sum_{i=1}^N \|(\mathbf{f}_{\boldsymbol{\varphi}}(\mathbf{Y}))_i\|^2$ under
$\rho_{\mathbf{Y}}$ whenever $\varphi^E \in L^2(\tilde{\rho}_r^E)$ and
$\varphi^A \in L^2(\tilde{\rho}_r^A)$. -/
theorem integrable_sum_norm_sq_interactionForceIcc {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) {φE φA : Set.Icc (0 : ℝ) R → ℝ}
    (hφE_meas : Measurable φE) (hφA_meas : Measurable φA)
    (hφE_lp : MemLp φE 2 (tildeRhoE R hR (ρY.map Prod.fst)))
    (hφA_lp : MemLp φA 2 (tildeRhoA R hR ρY)) :
    Integrable (fun Y ↦ ∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2) ρY := by
  by_cases hN : N < 2
  · have hZero : (fun Y : StateConfig d N ↦
        ∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2) = 0 := by
      ext Y
      have hLe := sum_norm_sq_interactionForceIcc_le R hR φE φA Y
      rw [offDiagFinset_eq_empty_of_lt_two hN, Finset.sum_empty, mul_zero] at hLe
      exact le_antisymm hLe (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hZero]
    exact integrable_zero _ _ _
  · set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)
    have hDom : Integrable (fun Y : StateConfig d N ↦
        (2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
          ∑ p ∈ S, ((φE (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.1 p.2 - Y.1 p.1‖ ^ 2 +
            (φA (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.2 p.2 - Y.2 p.1‖ ^ 2)) ρY := by
      refine Integrable.const_mul (integrable_finsetSum S fun p hp ↦ ?_) _
      obtain ⟨hE, hA⟩ := integrable_pair_terms_of_memLp R hR ρY hφE_meas hφA_meas hφE_lp hφA_lp hp
      exact hE.add hA
    have hMeas : Measurable (fun Y : StateConfig d N ↦
        ∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_interactionForceIcc_apply R hR hφE_meas hφA_meas i).norm).pow_const 2
    refine hDom.mono' hMeas.aestronglyMeasurable (Filter.Eventually.of_forall fun Y ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact sum_norm_sq_interactionForceIcc_le R hR φE φA Y

/-- Sharp Cauchy–Schwarz $L^2$ bound on the forward interaction force field:
$\|\mathbf{f}_{\boldsymbol{\varphi}}\|_{L^2(\rho_{\mathbf{Y}})}^2 \le 2\bigl(\frac{N-1}{N}\bigr)^2
\bigl(\|\varphi^E\|_{L^2(\tilde{\rho}_r^E)}^2 + \|\varphi^A\|_{L^2(\tilde{\rho}_r^A)}^2\bigr)$. -/
theorem stateL2NormSq_interactionForceIcc_le_sharp {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) {φE φA : Set.Icc (0 : ℝ) R → ℝ}
    (hφE_meas : Measurable φE) (hφA_meas : Measurable φA)
    (hφE_lp : MemLp φE 2 (tildeRhoE R hR (ρY.map Prod.fst)))
    (hφA_lp : MemLp φA 2 (tildeRhoA R hR ρY)) :
    stateL2NormSq ρY (interactionForceIcc R hR φE φA) ≤
      2 * (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 *
        ((∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
          (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY)) := by
  have hNonnegRHS : 0 ≤ (∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
      (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY) :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  by_cases hN : N < 2
  · have hZero : ∫ Y, (∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2) ∂ρY = 0 := by
      refine (integral_congr_ae (Filter.Eventually.of_forall fun Y ↦ ?_)).trans
        (integral_zero _ _)
      have hLe := sum_norm_sq_interactionForceIcc_le R hR φE φA Y
      rw [offDiagFinset_eq_empty_of_lt_two hN, Finset.sum_empty, mul_zero] at hLe
      exact le_antisymm hLe (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [stateL2NormSq_apply, hZero, mul_zero]
    exact mul_nonneg (by positivity) hNonnegRHS
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)
    have hIntLHS := integrable_sum_norm_sq_interactionForceIcc R hR ρY
      hφE_meas hφA_meas hφE_lp hφA_lp
    have hPairs := fun p (hp : p ∈ S) ↦
      integrable_pair_terms_of_memLp R hR ρY hφE_meas hφA_meas hφE_lp hφA_lp hp
    have hSumTerm : ∀ p ∈ S, Integrable (fun Y : StateConfig d N ↦
        (φE (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.1 p.2 - Y.1 p.1‖ ^ 2 +
          (φA (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.2 p.2 - Y.2 p.1‖ ^ 2) ρY :=
      fun p hp ↦ (hPairs p hp).1.add (hPairs p hp).2
    have hIntRHS : Integrable (fun Y : StateConfig d N ↦
        (2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
          ∑ p ∈ S, ((φE (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.1 p.2 - Y.1 p.1‖ ^ 2 +
            (φA (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.2 p.2 - Y.2 p.1‖ ^ 2)) ρY :=
      Integrable.const_mul (integrable_finsetSum S hSumTerm) _
    have hMono := integral_mono hIntLHS hIntRHS
      (fun Y ↦ sum_norm_sq_interactionForceIcc_le R hR φE φA Y)
    rw [integral_const_mul, integral_finsetSum S hSumTerm] at hMono
    have hSplitSum : (∑ p ∈ S, ∫ Y, ((φE (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 *
          ‖Y.1 p.2 - Y.1 p.1‖ ^ 2 +
        (φA (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 * ‖Y.2 p.2 - Y.2 p.1‖ ^ 2) ∂ρY) =
        (∑ p ∈ S, ∫ X, (φE (pairDistIcc R hR X p.1 p.2)) ^ 2 *
          ‖X p.2 - X p.1‖ ^ 2 ∂(ρY.map Prod.fst)) +
        (∑ p ∈ S, ∫ Y, (φA (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 *
          ‖Y.2 p.2 - Y.2 p.1‖ ^ 2 ∂ρY) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [integral_add (hPairs p hp).1 (hPairs p hp).2]
      congr 1
      have hMeasX : Measurable (fun X : PosConfig d N ↦
          (φE (pairDistIcc R hR X p.1 p.2)) ^ 2 * ‖X p.2 - X p.1‖ ^ 2) :=
        ((hφE_meas.comp (measurable_pairDistIcc R hR p.1 p.2)).pow_const 2).mul
          (continuous_norm_pairDiff_sq p.1 p.2).measurable
      exact (integral_map measurable_fst.aemeasurable hMeasX.aestronglyMeasurable).symm
    have hE_eq := integral_tildeRhoE_of_integrable R hR (ρY.map Prod.fst)
      (hφE_meas.pow_const 2) hφE_lp.integrable_sq
    have hA_eq := integral_tildeRhoA_of_integrable R hR ρY
      (hφA_meas.pow_const 2) hφA_lp.integrable_sq
    have hSumE : (∑ p ∈ S, ∫ X, (φE (pairDistIcc R hR X p.1 p.2)) ^ 2 *
          ‖X p.2 - X p.1‖ ^ 2 ∂(ρY.map Prod.fst)) =
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * ∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst) := by
      rw [hE_eq, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN0 hN1), one_mul]
    have hSumA : (∑ p ∈ S, ∫ Y, (φA (pairDistIcc R hR Y.1 p.1 p.2)) ^ 2 *
          ‖Y.2 p.2 - Y.2 p.1‖ ^ 2 ∂ρY) =
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * ∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY := by
      rw [hA_eq, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN0 hN1), one_mul]
    rw [stateL2NormSq_apply]
    calc
      (N : ℝ)⁻¹ * ∫ Y, (∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2) ∂ρY ≤
          (N : ℝ)⁻¹ * ((2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) *
            (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
              ∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst) +
            ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
              ∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY)) := by
        rw [hSplitSum, hSumE, hSumA] at hMono
        exact mul_le_mul_of_nonneg_left hMono (by positivity)
      _ = 2 * (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 *
          ((∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
            (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY)) := by
        field_simp [hN0]

/-- Boundedness estimate $\|\mathbf{f}_{\boldsymbol{\varphi}}\|_{L^2(\rho_{\mathbf{Y}})}^2 \le
2\bigl(\|\varphi^E\|_{L^2(\tilde{\rho}_r^E)}^2 + \|\varphi^A\|_{L^2(\tilde{\rho}_r^A)}^2\bigr)$
for any measurable $\varphi^E \in L^2(\tilde{\rho}_r^E)$ and
$\varphi^A \in L^2(\tilde{\rho}_r^A)$. -/
theorem stateL2NormSq_interactionForceIcc_le {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) {φE φA : Set.Icc (0 : ℝ) R → ℝ}
    (hφE_meas : Measurable φE) (hφA_meas : Measurable φA)
    (hφE_lp : MemLp φE 2 (tildeRhoE R hR (ρY.map Prod.fst)))
    (hφA_lp : MemLp φA 2 (tildeRhoA R hR ρY)) :
    stateL2NormSq ρY (interactionForceIcc R hR φE φA) ≤
      2 * ((∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
        (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY)) := by
  refine (stateL2NormSq_interactionForceIcc_le_sharp R hR ρY
    hφE_meas hφA_meas hφE_lp hφA_lp).trans ?_
  have hRatio : (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
    have h1 : ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      by_cases hN0 : N = 0
      · simp [hN0]
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))]
        exact Nat.cast_le.mpr (Nat.sub_le N 1)
    nlinarith
  have hNonneg : 0 ≤ (∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
      (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY) :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  nlinarith

private noncomputable def scaledForceVec {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) :
    EuclideanSpace ℝ (SnapIdx N d) :=
  (Real.sqrt (N : ℝ))⁻¹ • vecSnap (interactionForceIcc R hR φE φA Y)

private theorem norm_vecSnap_sq {d N : ℕ} (Z : PosConfig d N) :
    ‖vecSnap Z‖ ^ 2 = ∑ i : Fin N, ‖Z i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h : (vecSnap Z) (i, a) = Z i a := vecSnap_apply Z i a
  exact congrArg₂ _ h h

private theorem norm_scaledForceVec_sq {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) :
    ‖scaledForceVec R hR φE φA Y‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖interactionForceIcc R hR φE φA Y i‖ ^ 2 := by
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  unfold scaledForceVec
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hN, norm_vecSnap_sq]

private theorem measurable_scaledForceVec {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {φE φA : Set.Icc (0 : ℝ) R → ℝ} (hφE : Measurable φE) (hφA : Measurable φA) :
    Measurable (scaledForceVec (d := d) (N := N) R hR φE φA) := by
  have hVec : Measurable (fun Y : StateConfig d N ↦
      vecSnap (interactionForceIcc R hR φE φA Y)) := by
    have hEq : (fun Y : StateConfig d N ↦ vecSnap (interactionForceIcc R hR φE φA Y)) =
        (WithLp.equiv 2 (SnapIdx N d → ℝ)).symm ∘
          fun Y (idx : SnapIdx N d) ↦ interactionForceIcc R hR φE φA Y idx.1 idx.2 := by
      ext Y ⟨i, a⟩
      simp [vecSnap_apply]
    rw [hEq]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun idx ↦ ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) idx.2).measurable).comp
      (measurable_interactionForceIcc_apply R hR hφE hφA idx.1)
  exact hVec.const_smul (Real.sqrt (N : ℝ))⁻¹

private theorem memLp_scaledForceVec {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) {φE φA : Set.Icc (0 : ℝ) R → ℝ}
    (hφE_meas : Measurable φE) (hφA_meas : Measurable φA)
    (hφE_lp : MemLp φE 2 (tildeRhoE R hR (ρY.map Prod.fst)))
    (hφA_lp : MemLp φA 2 (tildeRhoA R hR ρY)) :
    MemLp (scaledForceVec R hR φE φA) 2 ρY := by
  rw [memLp_two_iff_integrable_sq_norm
    (measurable_scaledForceVec R hR hφE_meas hφA_meas).aestronglyMeasurable]
  simp_rw [norm_scaledForceVec_sq]
  exact (integrable_sum_norm_sq_interactionForceIcc R hR ρY
    hφE_meas hφA_meas hφE_lp hφA_lp).const_mul _

private theorem piLp_finset_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    (∑ j ∈ s, f j) a = ∑ j ∈ s, f j a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [Finset.sum_cons, ih]

private theorem scaledForceVec_add {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE₁ φA₁ φE₂ φA₂ : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) :
    scaledForceVec R hR (φE₁ + φE₂) (φA₁ + φA₂) Y =
      scaledForceVec R hR φE₁ φA₁ Y + scaledForceVec R hR φE₂ φA₂ Y := by
  ext ⟨i, a⟩
  simp only [scaledForceVec, PiLp.add_apply, PiLp.smul_apply, vecSnap_apply,
    interactionForceIcc_apply, piLp_finset_sum_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem scaledForceVec_sub {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (φE₁ φA₁ φE₂ φA₂ : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) :
    scaledForceVec R hR (φE₁ - φE₂) (φA₁ - φA₂) Y =
      scaledForceVec R hR φE₁ φA₁ Y - scaledForceVec R hR φE₂ φA₂ Y := by
  ext ⟨i, a⟩
  simp only [scaledForceVec, PiLp.sub_apply, PiLp.smul_apply, vecSnap_apply,
    interactionForceIcc_apply, piLp_finset_sum_apply, PiLp.add_apply, Pi.sub_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem scaledForceVec_smul {d N : ℕ} (R : ℝ) (hR : 0 ≤ R) (c : ℝ)
    (φE φA : Set.Icc (0 : ℝ) R → ℝ) (Y : StateConfig d N) :
    scaledForceVec R hR (c • φE) (c • φA) Y = c • scaledForceVec R hR φE φA Y := by
  ext ⟨i, a⟩
  simp only [scaledForceVec, PiLp.smul_apply, vecSnap_apply, interactionForceIcc_apply,
    piLp_finset_sum_apply, PiLp.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem scaledForceVec_ae_eq_of_ae_eq {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) {φE₁ φE₂ φA₁ φA₂ : Set.Icc (0 : ℝ) R → ℝ}
    (hE₁ : Measurable φE₁) (hE₂ : Measurable φE₂)
    (hA₁ : Measurable φA₁) (hA₂ : Measurable φA₂)
    (hEqE : φE₁ =ᵐ[tildeRhoE R hR (ρY.map Prod.fst)] φE₂)
    (hEqA : φA₁ =ᵐ[tildeRhoA R hR ρY] φA₂) :
    scaledForceVec R hR φE₁ φA₁ =ᵐ[ρY] scaledForceVec R hR φE₂ φA₂ := by
  have hZeroE : φE₁ - φE₂ =ᵐ[tildeRhoE R hR (ρY.map Prod.fst)] 0 := by
    filter_upwards [hEqE] with r hr using sub_eq_zero.mpr hr
  have hZeroA : φA₁ - φA₂ =ᵐ[tildeRhoA R hR ρY] 0 := by
    filter_upwards [hEqA] with r hr using sub_eq_zero.mpr hr
  have hLpE : MemLp (φE₁ - φE₂) 2 (tildeRhoE R hR (ρY.map Prod.fst)) :=
    MemLp.zero.ae_eq hZeroE.symm
  have hLpA : MemLp (φA₁ - φA₂) 2 (tildeRhoA R hR ρY) :=
    MemLp.zero.ae_eq hZeroA.symm
  have hIntSqE : ∫ r, ((φE₁ - φE₂) r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hZeroE] with r hr
    simp [hr]
  have hIntSqA : ∫ r, ((φA₁ - φA₂) r) ^ 2 ∂tildeRhoA R hR ρY = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hZeroA] with r hr
    simp [hr]
  have hLe := stateL2NormSq_interactionForceIcc_le R hR ρY
    (hE₁.sub hE₂) (hA₁.sub hA₂) hLpE hLpA
  rw [hIntSqE, hIntSqA, add_zero, mul_zero] at hLe
  have hIntDiff := (memLp_two_iff_integrable_sq_norm
    (measurable_scaledForceVec R hR (hE₁.sub hE₂) (hA₁.sub hA₂)).aestronglyMeasurable).mp
    (memLp_scaledForceVec R hR ρY (hE₁.sub hE₂) (hA₁.sub hA₂) hLpE hLpA)
  have hIntEq : ∫ Y, ‖scaledForceVec R hR (φE₁ - φE₂) (φA₁ - φA₂) Y‖ ^ 2 ∂ρY =
      stateL2NormSq ρY (interactionForceIcc R hR (φE₁ - φE₂) (φA₁ - φA₂)) := by
    simp_rw [norm_scaledForceVec_sq, integral_const_mul, stateL2NormSq_apply]
  have hIntZero : ∫ Y, ‖scaledForceVec R hR (φE₁ - φE₂) (φA₁ - φA₂) Y‖ ^ 2 ∂ρY = 0 :=
    le_antisymm (hIntEq.trans_le hLe) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hAeSqZero : (fun Y ↦ ‖scaledForceVec R hR (φE₁ - φE₂) (φA₁ - φA₂) Y‖ ^ 2) =ᵐ[ρY] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hIntDiff).mp hIntZero
  filter_upwards [hAeSqZero] with Y hY
  have hNormZero : ‖scaledForceVec R hR (φE₁ - φE₂) (φA₁ - φA₂) Y‖ = 0 :=
    sq_eq_zero_iff.mp hY
  exact sub_eq_zero.mp (scaledForceVec_sub R hR φE₁ φA₁ φE₂ φA₂ Y ▸ norm_eq_zero.mp hNormZero)

private theorem norm_lp_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} (u : MeasureTheory.Lp E 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private noncomputable def forwardOpL2Raw {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N))
    (f : WithLp 2
      (MeasureTheory.Lp ℝ 2 (tildeRhoE R hR (ρY.map Prod.fst)) ×
        MeasureTheory.Lp ℝ 2 (tildeRhoA R hR ρY))) :
    MeasureTheory.Lp (EuclideanSpace ℝ (SnapIdx N d)) 2 ρY :=
  (memLp_scaledForceVec R hR ρY
    (MeasureTheory.Lp.stronglyMeasurable f.fst).measurable
    (MeasureTheory.Lp.stronglyMeasurable f.snd).measurable
    (MeasureTheory.Lp.memLp f.fst) (MeasureTheory.Lp.memLp f.snd)).toLp
    (scaledForceVec R hR f.fst f.snd)

private theorem forwardOpL2Raw_ae_eq {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N))
    (f : WithLp 2
      (MeasureTheory.Lp ℝ 2 (tildeRhoE R hR (ρY.map Prod.fst)) ×
        MeasureTheory.Lp ℝ 2 (tildeRhoA R hR ρY))) :
    (forwardOpL2Raw R hR ρY f : StateConfig d N → EuclideanSpace ℝ (SnapIdx N d)) =ᵐ[ρY]
      scaledForceVec R hR f.fst f.snd :=
  MeasureTheory.MemLp.coeFn_toLp _

/-- Bounded linear forward interaction operator
$A : L^2(\tilde{\rho}_r^E) \times L^2(\tilde{\rho}_r^A) \to
L^2(\rho_{\mathbf{Y}}; \mathbb{R}^{dN})$ sending $(f^E, f^A)$ to the $N^{-1/2}$-normalized
interaction force field `N⁻¹/² • vecSnap (interactionForceIcc R hR fE fA Y)`. -/
noncomputable def forwardOpL2 {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) :
    WithLp 2
        (MeasureTheory.Lp ℝ 2 (tildeRhoE R hR (ρY.map Prod.fst)) ×
          MeasureTheory.Lp ℝ 2 (tildeRhoA R hR ρY)) →L[ℝ]
      MeasureTheory.Lp (EuclideanSpace ℝ (SnapIdx N d)) 2 ρY :=
  LinearMap.mkContinuous
    { toFun := forwardOpL2Raw R hR ρY
      map_add' := fun f g ↦ by
        refine MeasureTheory.Lp.ext ?_
        have hL := forwardOpL2Raw_ae_eq R hR ρY (f + g)
        have hF := forwardOpL2Raw_ae_eq R hR ρY f
        have hG := forwardOpL2Raw_ae_eq R hR ρY g
        have hCongr := scaledForceVec_ae_eq_of_ae_eq R hR ρY
          (MeasureTheory.Lp.stronglyMeasurable (f + g).fst).measurable
          ((MeasureTheory.Lp.stronglyMeasurable f.fst).measurable.add
            (MeasureTheory.Lp.stronglyMeasurable g.fst).measurable)
          (MeasureTheory.Lp.stronglyMeasurable (f + g).snd).measurable
          ((MeasureTheory.Lp.stronglyMeasurable f.snd).measurable.add
            (MeasureTheory.Lp.stronglyMeasurable g.snd).measurable)
          (MeasureTheory.Lp.coeFn_add f.fst g.fst)
          (MeasureTheory.Lp.coeFn_add f.snd g.snd)
        have hAdd := MeasureTheory.Lp.coeFn_add (forwardOpL2Raw R hR ρY f)
          (forwardOpL2Raw R hR ρY g)
        filter_upwards [hL, hCongr, hAdd, hF, hG] with Y hLY hCY hAY hFY hGY
        rw [hLY, hCY, scaledForceVec_add, hAY, Pi.add_apply, hFY, hGY]
      map_smul' := fun c f ↦ by
        refine MeasureTheory.Lp.ext ?_
        have hL := forwardOpL2Raw_ae_eq R hR ρY (c • f)
        have hF := forwardOpL2Raw_ae_eq R hR ρY f
        have hCongr := scaledForceVec_ae_eq_of_ae_eq R hR ρY
          (MeasureTheory.Lp.stronglyMeasurable (c • f).fst).measurable
          ((MeasureTheory.Lp.stronglyMeasurable f.fst).measurable.const_smul c)
          (MeasureTheory.Lp.stronglyMeasurable (c • f).snd).measurable
          ((MeasureTheory.Lp.stronglyMeasurable f.snd).measurable.const_smul c)
          (MeasureTheory.Lp.coeFn_smul c f.fst)
          (MeasureTheory.Lp.coeFn_smul c f.snd)
        have hSmul := MeasureTheory.Lp.coeFn_smul c (forwardOpL2Raw R hR ρY f)
        filter_upwards [hL, hCongr, hSmul, hF] with Y hLY hCY hSY hFY
        simp only [RingHom.id_apply] at hSY ⊢
        rw [hLY, hCY, scaledForceVec_smul, hSY, Pi.smul_apply, hFY] }
    (Real.sqrt 2)
    fun f ↦ by
      set u := forwardOpL2Raw R hR ρY f
      change ‖u‖ ≤ Real.sqrt 2 * ‖f‖
      have hSq : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * ‖f‖) ^ 2 := by
        have huAe := forwardOpL2Raw_ae_eq R hR ρY f
        have hNormU : ‖u‖ ^ 2 = stateL2NormSq ρY (interactionForceIcc R hR f.fst f.snd) := by
          rw [norm_lp_two_sq]
          have hCongr : ∫ Y, ‖u Y‖ ^ 2 ∂ρY = ∫ Y, ‖scaledForceVec R hR f.fst f.snd Y‖ ^ 2 ∂ρY :=
            integral_congr_ae (by filter_upwards [huAe] with Y hY; rw [hY])
          rw [hCongr]
          simp_rw [norm_scaledForceVec_sq, integral_const_mul, stateL2NormSq_apply]
        have hNormF : ‖f‖ ^ 2 =
            (∫ r, (f.fst r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
              (∫ r, (f.snd r) ^ 2 ∂tildeRhoA R hR ρY) := by
          rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            norm_lp_two_sq, norm_lp_two_sq]
          simp_rw [Real.norm_eq_abs, sq_abs]
          rfl
        rw [hNormU, mul_pow, Real.sq_sqrt (by positivity), hNormF]
        exact stateL2NormSq_interactionForceIcc_le R hR ρY
          (MeasureTheory.Lp.stronglyMeasurable f.fst).measurable
          (MeasureTheory.Lp.stronglyMeasurable f.snd).measurable
          (MeasureTheory.Lp.memLp f.fst) (MeasureTheory.Lp.memLp f.snd)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hSq

/-- Almost-everywhere evaluation formula for `forwardOpL2`. -/
theorem forwardOpL2_ae_eq {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N))
    (f : WithLp 2
      (MeasureTheory.Lp ℝ 2 (tildeRhoE R hR (ρY.map Prod.fst)) ×
        MeasureTheory.Lp ℝ 2 (tildeRhoA R hR ρY))) :
    (forwardOpL2 R hR ρY f : StateConfig d N → EuclideanSpace ℝ (SnapIdx N d)) =ᵐ[ρY]
      fun Y ↦ (Real.sqrt (N : ℝ))⁻¹ • vecSnap (interactionForceIcc R hR f.fst f.snd Y) :=
  forwardOpL2Raw_ae_eq R hR ρY f

/-- Squared $L^2(\rho_{\mathbf{Y}})$ norm of `forwardOpL2 R hR ρY f` equals
`stateL2NormSq ρY (interactionForceIcc R hR f.fst f.snd)`. -/
theorem norm_forwardOpL2_sq {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N))
    (f : WithLp 2
      (MeasureTheory.Lp ℝ 2 (tildeRhoE R hR (ρY.map Prod.fst)) ×
        MeasureTheory.Lp ℝ 2 (tildeRhoA R hR ρY))) :
    ‖forwardOpL2 R hR ρY f‖ ^ 2 =
      stateL2NormSq ρY (interactionForceIcc R hR f.fst f.snd) := by
  rw [norm_lp_two_sq]
  have hAe := forwardOpL2_ae_eq R hR ρY f
  have hCongr : ∫ Y, ‖forwardOpL2 R hR ρY f Y‖ ^ 2 ∂ρY =
      ∫ Y, ‖scaledForceVec R hR f.fst f.snd Y‖ ^ 2 ∂ρY :=
    integral_congr_ae (by filter_upwards [hAe] with Y hY; rw [hY]; rfl)
  rw [hCongr]
  simp_rw [norm_scaledForceVec_sq, integral_const_mul, stateL2NormSq_apply]

/-- Operator-norm bound `‖forwardOpL2 R hR ρY‖ ≤ √2`. -/
theorem opNorm_forwardOpL2_le {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ρY : Measure (StateConfig d N)) :
    ‖forwardOpL2 R hR ρY‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

section ForwardRKHS

variable {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
  {HE HA : Type*} [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
  [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
  [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
  [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
  {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}

/-- Forward interaction operator $A : \mathcal{H}_{K^E} \times \mathcal{H}_{K^A} \to
L^2(\rho_{\mathbf{Y}}; \mathbb{R}^{dN})$ obtained by composing `forwardOpL2` with
`rkhsToExplorationL2CLM`. -/
noncomputable def forwardOpRKHS (hMercer : MercerKernelAssump R HE HA KE KA)
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] :
    WithLp 2 (HE × HA) →L[ℝ] MeasureTheory.Lp (EuclideanSpace ℝ (SnapIdx N d)) 2 ρY :=
  (forwardOpL2 R hR ρY).comp (rkhsToExplorationL2CLM R hR hMercer ρY)

theorem forwardOpRKHS_def (hMercer : MercerKernelAssump R HE HA KE KA)
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] :
    forwardOpRKHS R hR hMercer ρY =
      (forwardOpL2 R hR ρY).comp (rkhsToExplorationL2CLM R hR hMercer ρY) := by rfl

@[simp]
theorem forwardOpRKHS_apply (hMercer : MercerKernelAssump R HE HA KE KA)
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] (φ : WithLp 2 (HE × HA)) :
    forwardOpRKHS R hR hMercer ρY φ =
      forwardOpL2 R hR ρY (rkhsToExplorationL2CLM R hR hMercer ρY φ) := by rfl

/-- Almost-everywhere evaluation formula for `forwardOpRKHS`. -/
theorem forwardOpRKHS_ae_eq (hMercer : MercerKernelAssump R HE HA KE KA)
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] (φ : WithLp 2 (HE × HA)) :
    (forwardOpRKHS R hR hMercer ρY φ : StateConfig d N → EuclideanSpace ℝ (SnapIdx N d)) =ᵐ[ρY]
      fun Y ↦ (Real.sqrt (N : ℝ))⁻¹ • vecSnap (interactionForceIcc R hR φ.fst φ.snd Y) := by
  set f := rkhsToExplorationL2CLM R hR hMercer ρY φ
  obtain ⟨hContE, hContA⟩ := continuous_of_mercerKernelAssump hMercer
  have h1 := forwardOpL2_ae_eq R hR ρY f
  have h2 := scaledForceVec_ae_eq_of_ae_eq R hR ρY
    (MeasureTheory.Lp.stronglyMeasurable f.fst).measurable (hContE φ.fst).measurable
    (MeasureTheory.Lp.stronglyMeasurable f.snd).measurable (hContA φ.snd).measurable
    (rkhsToExplorationL2CLM_fst_ae_eq R hR hMercer ρY φ)
    (rkhsToExplorationL2CLM_snd_ae_eq R hR hMercer ρY φ)
  exact h1.trans h2

/-- Squared $L^2(\rho_{\mathbf{Y}})$ norm of `forwardOpRKHS R hR hMercer ρY φ` equals
`stateL2NormSq ρY (interactionForceIcc R hR φ.fst φ.snd)`. -/
theorem norm_forwardOpRKHS_sq (hMercer : MercerKernelAssump R HE HA KE KA)
    (ρY : Measure (StateConfig d N))
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)] (φ : WithLp 2 (HE × HA)) :
    ‖forwardOpRKHS R hR hMercer ρY φ‖ ^ 2 =
      stateL2NormSq ρY (interactionForceIcc R hR φ.fst φ.snd) := by
  rw [norm_lp_two_sq]
  have hAe := forwardOpRKHS_ae_eq R hR hMercer ρY φ
  have hCongr : ∫ Y, ‖forwardOpRKHS R hR hMercer ρY φ Y‖ ^ 2 ∂ρY =
      ∫ Y, ‖scaledForceVec R hR φ.fst φ.snd Y‖ ^ 2 ∂ρY :=
    integral_congr_ae (by filter_upwards [hAe] with Y hY; rw [hY]; rfl)
  rw [hCongr]
  simp_rw [norm_scaledForceVec_sq, integral_const_mul, stateL2NormSq_apply]

end ForwardRKHS

/-! ### Section 4: Coercivity stability, dominated-measure transfer, and RKHS injectivity -/

/-- Non-degeneracy of the product exploration measure $\tilde{\rho}_r = \tilde{\rho}_r^E \times
\tilde{\rho}_r^A$ on $[0, R]^2$ implies open-positivity of both marginal exploration measures
$\tilde{\rho}_r^E$ and $\tilde{\rho}_r^A$ on $[0, R]$. -/
theorem isOpenPosMeasure_factors_of_isNonDegeneratePairMeasure {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {ρY : Measure (StateConfig d N)}
    [IsFiniteMeasure (tildeRhoA R hR ρY)]
    (hND : IsNonDegeneratePairMeasure R hR ρY) :
    (tildeRhoE R hR (ρY.map Prod.fst)).IsOpenPosMeasure ∧
      (tildeRhoA R hR ρY).IsOpenPosMeasure := by
  have : ((tildeRhoE R hR (ρY.map Prod.fst)).prod (tildeRhoA R hR ρY)).IsOpenPosMeasure :=
    isNonDegeneratePairMeasure_iff.mp hND
  let r₀ : Set.Icc (0 : ℝ) R := ⟨0, Set.left_mem_Icc.mpr hR⟩
  have hUnivNe : (Set.univ : Set (Set.Icc (0 : ℝ) R)).Nonempty := ⟨r₀, trivial⟩
  refine ⟨⟨fun U hU hUne ↦ ?_⟩, ⟨fun V hV hVne ↦ ?_⟩⟩
  · have hPos : ((tildeRhoE R hR (ρY.map Prod.fst)).prod (tildeRhoA R hR ρY))
        (U ×ˢ Set.univ) ≠ 0 :=
      (hU.prod isOpen_univ).measure_ne_zero _ (hUne.prod hUnivNe)
    rw [Measure.prod_prod] at hPos
    exact left_ne_zero_of_mul hPos
  · have hPos : ((tildeRhoE R hR (ρY.map Prod.fst)).prod (tildeRhoA R hR ρY))
        (Set.univ ×ˢ V) ≠ 0 :=
      (isOpen_univ.prod hV).measure_ne_zero _ (hUnivNe.prod hVne)
    rw [Measure.prod_prod] at hPos
    exact right_ne_zero_of_mul hPos

section CoercivityAndInjectivity

variable {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
  {HE HA : Type*} [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
  [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
  [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
  [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]
  {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}

/-- Under `SatisfiesCoercivity`, the exploration $L^2$ embedding norm is controlled by the forward
operator $L^2(\rho_{\mathbf{Y}})$ norm with a uniform positive constant $C > 0$. -/
theorem explorationL2_le_of_satisfiesCoercivity (hMercer : MercerKernelAssump R HE HA KE KA)
    {ρY : Measure (StateConfig d N)}
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)]
    (hCoerc : SatisfiesCoercivity R hR HE HA ρY) :
    ∃ C > 0, ∀ φ : WithLp 2 (HE × HA),
      ‖rkhsToExplorationL2CLM R hR hMercer ρY φ‖ ^ 2 ≤
        C * stateL2NormSq ρY (interactionForceIcc R hR φ.fst φ.snd) := by
  obtain ⟨cE, hcE, cA, hcA, hBound⟩ := (satisfiesCoercivity_iff.mp hCoerc).2.2.2
  set c := min cE cA
  have hc : 0 < c := lt_min hcE hcA
  refine ⟨c⁻¹, inv_pos.mpr hc, fun φ ↦ ?_⟩
  rw [norm_rkhsToExplorationL2CLM_sq]
  have hIntE : 0 ≤ ∫ r, (φ.fst r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hIntA : 0 ≤ ∫ r, (φ.snd r) ^ 2 ∂tildeRhoA R hR ρY :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hMin : c * ((∫ r, (φ.fst r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
        (∫ r, (φ.snd r) ^ 2 ∂tildeRhoA R hR ρY)) ≤
      stateL2NormSq ρY (interactionForceIcc R hR φ.fst φ.snd) := by
    have h1 : c ≤ cE := min_le_left cE cA
    have h2 : c ≤ cA := min_le_right cE cA
    linarith [(hBound φ.fst φ.snd).2.2.2, mul_le_mul_of_nonneg_right h1 hIntE,
      mul_le_mul_of_nonneg_right h2 hIntA]
  calc
    (∫ r, (φ.fst r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
        (∫ r, (φ.snd r) ^ 2 ∂tildeRhoA R hR ρY) =
        c⁻¹ * (c * ((∫ r, (φ.fst r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
          (∫ r, (φ.snd r) ^ 2 ∂tildeRhoA R hR ρY))) := by
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * stateL2NormSq ρY (interactionForceIcc R hR φ.fst φ.snd) :=
      mul_le_mul_of_nonneg_left hMin (inv_nonneg.mpr hc.le)

/-- Transfer of a coercivity lower bound with constants $(c_E, c_A)$ from
$(\tilde{\rho}_r^E, \tilde{\rho}_r^A)$ to any dominated measure pair $(\rho_1, \rho_2)$ satisfying
$\rho_1 \le C_1 \tilde{\rho}_r^E$ and $\rho_2 \le C_2 \tilde{\rho}_r^A$ with $C_1, C_2 > 0$. -/
theorem coercivity_bound_of_measure_domination (hMercer : MercerKernelAssump R HE HA KE KA)
    {ρY : Measure (StateConfig d N)}
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)]
    {cE cA : ℝ} (hcE : 0 ≤ cE) (hcA : 0 ≤ cA)
    (hCoerc : ∀ (φE : HE) (φA : HA),
      cE * (∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) +
          cA * (∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY) ≤
        stateL2NormSq ρY (interactionForceIcc R hR φE φA))
    {ρ1 ρ2 : Measure (Set.Icc (0 : ℝ) R)} {C1 C2 : ℝ≥0} (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hρ1 : ρ1 ≤ C1 • tildeRhoE R hR (ρY.map Prod.fst))
    (hρ2 : ρ2 ≤ C2 • tildeRhoA R hR ρY) (φE : HE) (φA : HA) :
    (cE / (C1 : ℝ)) * (∫ r, (φE r) ^ 2 ∂ρ1) +
        (cA / (C2 : ℝ)) * (∫ r, (φA r) ^ 2 ∂ρ2) ≤
      stateL2NormSq ρY (interactionForceIcc R hR φE φA) := by
  obtain ⟨hContE, hContA⟩ := continuous_of_mercerKernelAssump hMercer
  obtain ⟨BE, hBE⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hContE φE).pow 2).continuousOn
  obtain ⟨BA, hBA⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hContA φA).pow 2).continuousOn
  have hIntE : Integrable (fun r ↦ (φE r) ^ 2) (C1 • tildeRhoE R hR (ρY.map Prod.fst)) :=
    Integrable.of_bound ((hContE φE).pow 2).aestronglyMeasurable BE
      (Filter.Eventually.of_forall fun r ↦ hBE r trivial)
  have hIntA : Integrable (fun r ↦ (φA r) ^ 2) (C2 • tildeRhoA R hR ρY) :=
    Integrable.of_bound ((hContA φA).pow 2).aestronglyMeasurable BA
      (Filter.Eventually.of_forall fun r ↦ hBA r trivial)
  have hDom1 : ∫ r, (φE r) ^ 2 ∂ρ1 ≤
      (C1 : ℝ) * ∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst) := by
    refine (integral_mono_measure hρ1
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hIntE).trans ?_
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hDom2 : ∫ r, (φA r) ^ 2 ∂ρ2 ≤
      (C2 : ℝ) * ∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY := by
    refine (integral_mono_measure hρ2
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hIntA).trans ?_
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hC1Pos : (0 : ℝ) < C1 := NNReal.coe_pos.mpr hC1
  have hC2Pos : (0 : ℝ) < C2 := NNReal.coe_pos.mpr hC2
  have hTerm1 : (cE / (C1 : ℝ)) * (∫ r, (φE r) ^ 2 ∂ρ1) ≤
      cE * ∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst) := by
    calc
      (cE / (C1 : ℝ)) * (∫ r, (φE r) ^ 2 ∂ρ1) ≤
          (cE / (C1 : ℝ)) * ((C1 : ℝ) * ∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst)) :=
        mul_le_mul_of_nonneg_left hDom1 (div_nonneg hcE hC1Pos.le)
      _ = cE * ∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hC1Pos.ne']
  have hTerm2 : (cA / (C2 : ℝ)) * (∫ r, (φA r) ^ 2 ∂ρ2) ≤
      cA * ∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY := by
    calc
      (cA / (C2 : ℝ)) * (∫ r, (φA r) ^ 2 ∂ρ2) ≤
          (cA / (C2 : ℝ)) * ((C2 : ℝ) * ∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY) :=
        mul_le_mul_of_nonneg_left hDom2 (div_nonneg hcA hC2Pos.le)
      _ = cA * ∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY := by
        rw [← mul_assoc, div_mul_cancel₀ _ hC2Pos.ne']
  linarith [hCoerc φE φA]

/-- Existential coercivity transfer from `SatisfiesCoercivity` to any dominated pair of
exploration measures $(\rho_1, \rho_2)$. -/
theorem exists_coercivity_of_measure_domination (hMercer : MercerKernelAssump R HE HA KE KA)
    {ρY : Measure (StateConfig d N)}
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)]
    (hCoerc : SatisfiesCoercivity R hR HE HA ρY)
    {ρ1 ρ2 : Measure (Set.Icc (0 : ℝ) R)} {C1 C2 : ℝ≥0} (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hρ1 : ρ1 ≤ C1 • tildeRhoE R hR (ρY.map Prod.fst))
    (hρ2 : ρ2 ≤ C2 • tildeRhoA R hR ρY) :
    ∃ c1 > 0, ∃ c2 > 0, ∀ (φE : HE) (φA : HA),
      c1 * (∫ r, (φE r) ^ 2 ∂ρ1) + c2 * (∫ r, (φA r) ^ 2 ∂ρ2) ≤
        stateL2NormSq ρY (interactionForceIcc R hR φE φA) := by
  obtain ⟨cE, hcE, cA, hcA, hBound⟩ := (satisfiesCoercivity_iff.mp hCoerc).2.2.2
  refine ⟨cE / (C1 : ℝ), div_pos hcE (NNReal.coe_pos.mpr hC1),
    cA / (C2 : ℝ), div_pos hcA (NNReal.coe_pos.mpr hC2), fun φE φA ↦ ?_⟩
  exact coercivity_bound_of_measure_domination R hR hMercer hcE.le hcA.le
    (fun ψE ψA ↦ (hBound ψE ψA).2.2.2) hC1 hC2 hρ1 hρ2 φE φA

private theorem eq_zero_of_stateL2NormSq_eq_zero_of_isFiniteMeasure
    (hMercer : MercerKernelAssump R HE HA KE KA) {ρY : Measure (StateConfig d N)}
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)]
    (hCoerc : SatisfiesCoercivity R hR HE HA ρY)
    (hND : IsNonDegeneratePairMeasure R hR ρY) {φE : HE} {φA : HA}
    (hZero : stateL2NormSq ρY (interactionForceIcc R hR φE φA) = 0) :
    φE = 0 ∧ φA = 0 := by
  obtain ⟨hOpenE, hOpenA⟩ := isOpenPosMeasure_factors_of_isNonDegeneratePairMeasure R hR hND
  obtain ⟨hContE, hContA⟩ := continuous_of_mercerKernelAssump hMercer
  obtain ⟨cE, hcE, cA, hcA, hBound⟩ := (satisfiesCoercivity_iff.mp hCoerc).2.2.2
  have hLe := (hBound φE φA).2.2.2
  rw [hZero] at hLe
  have hNonnegE : 0 ≤ ∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hNonnegA : 0 ≤ ∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hIntZeroE : ∫ r, (φE r) ^ 2 ∂tildeRhoE R hR (ρY.map Prod.fst) = 0 := by nlinarith
  have hIntZeroA : ∫ r, (φA r) ^ 2 ∂tildeRhoA R hR ρY = 0 := by nlinarith
  obtain ⟨BE, hBE⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hContE φE).pow 2).continuousOn
  obtain ⟨BA, hBA⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hContA φA).pow 2).continuousOn
  have hIntegrableE : Integrable (fun r ↦ (φE r) ^ 2) (tildeRhoE R hR (ρY.map Prod.fst)) :=
    Integrable.of_bound ((hContE φE).pow 2).aestronglyMeasurable BE
      (Filter.Eventually.of_forall fun r ↦ hBE r trivial)
  have hIntegrableA : Integrable (fun r ↦ (φA r) ^ 2) (tildeRhoA R hR ρY) :=
    Integrable.of_bound ((hContA φA).pow 2).aestronglyMeasurable BA
      (Filter.Eventually.of_forall fun r ↦ hBA r trivial)
  have hAeE : (fun r ↦ (φE r) ^ 2) =ᵐ[tildeRhoE R hR (ρY.map Prod.fst)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hIntegrableE).mp hIntZeroE
  have hAeA : (fun r ↦ (φA r) ^ 2) =ᵐ[tildeRhoA R hR ρY] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hIntegrableA).mp hIntZeroA
  have hFunZeroE : (fun r ↦ (φE r) ^ 2) = 0 :=
    Measure.eq_of_ae_eq hAeE ((hContE φE).pow 2) continuous_zero
  have hFunZeroA : (fun r ↦ (φA r) ^ 2) = 0 :=
    Measure.eq_of_ae_eq hAeA ((hContA φA).pow 2) continuous_zero
  refine ⟨RKHS.ext fun r ↦ ?_, RKHS.ext fun r ↦ ?_⟩
  · simpa using sq_eq_zero_iff.mp (congr_fun hFunZeroE r)
  · simpa using sq_eq_zero_iff.mp (congr_fun hFunZeroA r)

/-- Under Mercer-kernel continuity, pairwise $L^2$ integrability, coercivity, and non-degeneracy
of $\tilde{\rho}_r$, vanishing of
$\|\mathbf{f}_{\boldsymbol{\varphi}}\|_{L^2(\rho_{\mathbf{Y}})}^2$ forces $\varphi^E = 0$ and
$\varphi^A = 0$ identically in $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$. -/
theorem eq_zero_of_stateL2NormSq_eq_zero (hMercer : MercerKernelAssump R HE HA KE KA)
    {ρY : Measure (StateConfig d N)}
    (hIntX : ∀ i j : Fin N, Integrable (fun Y : StateConfig d N ↦ ‖Y.1 j - Y.1 i‖ ^ 2) ρY)
    (hIntV : ∀ i j : Fin N, Integrable (fun Y : StateConfig d N ↦ ‖Y.2 j - Y.2 i‖ ^ 2) ρY)
    (hCoerc : SatisfiesCoercivity R hR HE HA ρY)
    (hND : IsNonDegeneratePairMeasure R hR ρY) {φE : HE} {φA : HA}
    (hZero : stateL2NormSq ρY (interactionForceIcc R hR φE φA) = 0) :
    φE = 0 ∧ φA = 0 := by
  have : IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst)) :=
    isFiniteMeasure_tildeRhoE_map_fst R hR hIntX
  have : IsFiniteMeasure (tildeRhoA R hR ρY) :=
    isFiniteMeasure_tildeRhoA R hR hIntV
  exact eq_zero_of_stateL2NormSq_eq_zero_of_isFiniteMeasure R hR hMercer hCoerc hND hZero

/-- Injectivity of the forward interaction operator
$A : \mathcal{H}_{K^E} \times \mathcal{H}_{K^A} \to L^2(\rho_{\mathbf{Y}}; \mathbb{R}^{dN})$ under
Mercer-kernel continuity, coercivity, and non-degeneracy of $\tilde{\rho}_r$. -/
theorem injective_forwardOpRKHS (hMercer : MercerKernelAssump R HE HA KE KA)
    {ρY : Measure (StateConfig d N)}
    [IsFiniteMeasure (tildeRhoE R hR (ρY.map Prod.fst))]
    [IsFiniteMeasure (tildeRhoA R hR ρY)]
    (hCoerc : SatisfiesCoercivity R hR HE HA ρY)
    (hND : IsNonDegeneratePairMeasure R hR ρY) :
    Function.Injective (forwardOpRKHS R hR hMercer ρY) := by
  intro φ ψ hEq
  have hSub : forwardOpRKHS R hR hMercer ρY (φ - ψ) = 0 := by
    rw [map_sub, hEq, sub_self]
  have hNormSq : ‖forwardOpRKHS R hR hMercer ρY (φ - ψ)‖ ^ 2 = 0 := by
    rw [hSub, norm_zero, zero_pow two_ne_zero]
  rw [norm_forwardOpRKHS_sq] at hNormSq
  obtain ⟨hE, hA⟩ := eq_zero_of_stateL2NormSq_eq_zero_of_isFiniteMeasure
    R hR hMercer hCoerc hND hNormSq
  exact sub_eq_zero.mp ((WithLp.prodContinuousLinearEquiv 2 ℝ HE HA).injective (Prod.ext hE hA))

end CoercivityAndInjectivity

end Papers.arxiv_2311_00902
