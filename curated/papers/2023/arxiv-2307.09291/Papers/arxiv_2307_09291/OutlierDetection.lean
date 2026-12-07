module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2307_09291.FiniteSampleFDR

/-!
# Hypothesis-Conditional FDR Control, Outlier Detection, and Comparison with Algorithm 1 (Section 6)

This module formalizes Section 6 (`outlier.tex`) and Appendix C.5 (`appendix.tex:1794-1964`) of
Jin and Candès (`arXiv:2307.09291v1`) under standard Lean axioms:

1. **Algorithm 2 (`\label{alg:bh_cond}`, hypothesis-conditional WCS)**:
   `condWcsCalibBHSet`, `condWcsLOOCount`, `condWcsAlg{FirstStep,Hete,Homo,Dtm}Set`, and
   tie-inclusive variants `condWcsAlgTie{FirstStep,Hete,Homo,Dtm}Set` obtained via the canonical
   unit-threshold embedding `z ↦ (z, ())` with `V_unit z _ := V z`, plus weight scale invariance
   and deterministic-to-random inclusions.
2. **Hypothesis-conditional covariate shift & Theorem 6.5**:
   `IsFeatureCovariateShift`, `condWcsAlgTie{Dtm,Homo,Hete}Set_fdr_le`,
   `condWcsAlg{Dtm,Homo,Hete}Set_fdr_le_of_ae_ne`, and the conditional-measure form
   `condWcsAlgTieDtmSet_cond_fdr_le` yielding `EE[|R ∩ H₀| / max |R| 1 | H₀ = I₀] ≤ q * |I₀| / m`
   for arbitrary outlier laws `j ∉ I₀`.
3. **Conditional covariate shift examples (`outlier.tex:41-116`)**:
   - Example 6.2: `isCovariateShift_cond_snd` and
     `condWcsAlgTieDtmSet_binary_cond_fdr_le` showing negative conditioning preserves covariate
     shift up to constant rescaling eliminated by scale invariance.
   - Examples 6.3–6.4 (`outlier`, `concept shift`): realized directly via `feat = id` and
     `feat = Prod.fst`.
4. **Section 6.1.3 Comparison with Algorithm 1 (`\label{subsubsec:compare}`,
   `\eqref{eq:monotone_V}`)**:
   Score-separation inequality `binaryLinearScore_one_gt_zero` (`M > 2 * sup |μ_hat|`), exact
   p-value simplification on `I₀ = {i | Y_i = 0}`, strict inequality `p_j < p_j'`, and exact
   ratio identity `p_j / p_j' = (∑_{i ∈ I₀} w(X_i) + w(X_{n+j})) / (∑_i w(X_i) + w(X_{n+j}))`.
5. **Non-vacuity witness**: `condWcs_outlier_witness_fin2` constructs a `[Nontrivial]` `Fin 2`
   witness on `Bool × ℝ` with `P ≠ Q`, `I₀ = {0}`, an out-of-distribution outlier at `j = 1`,
   and Theorem 6.5 conditional FDR control `≤ (1 / 2) * (#I₀ : ℝ) / 2 = 1 / 4`.

## Source correspondence

- Section 6.1.1, Assumption 6.1 (`\label{assump:label_conditional}`, `outlier.tex:27-34`),
  Example 6.2 (`\label{ex:binary}`, `outlier.tex:41-55`), and Examples 6.3–6.4
  (`outlier.tex:70-115`): `IsFeatureCovariateShift`, `isCovariateShift_cond_snd`,
  `condWcsAlgTieDtmSet_binary_cond_fdr_le`.
- Section 6.1.2, Algorithm 2 (`\label{alg:bh_cond}`, `outlier.tex:126-157`) and Theorem 6.5
  (`\label{thm:fdr_cond}`, `outlier.tex:177-183`, Appendix C.5 `appendix.tex:1794-1868`):
  `condWcsAlgTie{Dtm,Homo,Hete}Set_fdr_le`, `condWcsAlg{Dtm,Homo,Hete}Set_fdr_le_of_ae_ne`,
  `condWcsAlgTieDtmSet_cond_fdr_le`.
- Section 6.1.3 (`\label{subsubsec:compare}`, `\eqref{eq:monotone_V}`, `outlier.tex:187-250`):
  `binaryLinearScore_one_gt_zero`, `weightedConformalPVal_binaryLinear_lt_cond`,
  `weightedConformalPVal_binaryLinear_div_cond`, `tieInclusiveConformalPVal_binaryLinear_lt_cond`,
  `tieInclusiveConformalPVal_binaryLinear_div_cond`.

## Formalization Notes

- None. (Theorem 6.5 holds unconditionally for tie-inclusive conformal p-values and under a.s. no
  score ties / atomless `V(Z)` for strict-`<` conformal p-values.)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

section OutlierProcedure

variable {𝒵 𝒳 : Type*} {n m : ℕ}

/-- Leave-one-out BH calibration rejection set `\hat{\mathcal{R}}_{j \to 0}` for Algorithm 2
(`\label{alg:bh_cond}`, line 6). -/
noncomputable def condWcsCalibBHSet (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) (j : Fin m) : Finset (Fin m) :=
  wcsCalibBHSet q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) j

/-- Definitional equality for `condWcsCalibBHSet`. -/
theorem condWcsCalibBHSet_def (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) (j : Fin m) :
    condWcsCalibBHSet q w feat V Z_cal Z_test j =
      wcsCalibBHSet q (w ∘ feat) (fun z _ ↦ V z)
        (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) j := rfl

/-- Leave-one-out BH calibration count `|\hat{\mathcal{R}}_{j \to 0}|` for Algorithm 2. -/
noncomputable def condWcsLOOCount (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) (j : Fin m) : ℕ :=
  wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) j

/-- Definitional equality for `condWcsLOOCount`. -/
theorem condWcsLOOCount_def (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) (j : Fin m) :
    condWcsLOOCount q w feat V Z_cal Z_test j =
      wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
        (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) j := rfl

/-- First-step selection set `\mathcal{R}^{(1)}` in Algorithm 2 (`\label{alg:bh_cond}`, line 8).
-/
noncomputable def condWcsAlgFirstStepSet (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) : Finset (Fin m) :=
  wcsAlgFirstStepSet q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ())

/-- Heterogeneous Algorithm 2 selection set `\mathcal{R}_{\mathrm{hete}}` (strict `<`). -/
noncomputable def condWcsAlgHeteSet (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) (ξ : Fin m → ℝ) : Finset (Fin m) :=
  wcsAlgHeteSet q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) ξ

/-- Homogeneous Algorithm 2 selection set `\mathcal{R}_{\mathrm{homo}}` (strict `<`). -/
noncomputable def condWcsAlgHomoSet (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) (ξ₀ : ℝ) : Finset (Fin m) :=
  wcsAlgHomoSet q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) ξ₀

/-- Deterministic Algorithm 2 selection set `\mathcal{R}_{\mathrm{dtm}}` (strict `<`). -/
noncomputable def condWcsAlgDtmSet (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) : Finset (Fin m) :=
  wcsAlgDtmSet q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ())

/-- Tie-inclusive heterogeneous Algorithm 2 selection set `\mathcal{R}_{\mathrm{hete}}`. -/
noncomputable def condWcsAlgTieHeteSet (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) (ξ : Fin m → ℝ) : Finset (Fin m) :=
  wcsAlgTieHeteSet q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) ξ

/-- Tie-inclusive homogeneous Algorithm 2 selection set `\mathcal{R}_{\mathrm{homo}}`. -/
noncomputable def condWcsAlgTieHomoSet (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) (ξ₀ : ℝ) : Finset (Fin m) :=
  wcsAlgTieHomoSet q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) ξ₀

/-- Tie-inclusive deterministic Algorithm 2 selection set `\mathcal{R}_{\mathrm{dtm}}`. -/
noncomputable def condWcsAlgTieDtmSet (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) : Finset (Fin m) :=
  wcsAlgTieDtmSet q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ())

theorem condWcsAlgDtmSet_def (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) :
    condWcsAlgDtmSet q w feat V Z_cal Z_test =
      wcsAlgDtmSet q (w ∘ feat) (fun z _ ↦ V z)
        (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) := rfl

theorem condWcsAlgTieDtmSet_def (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) :
    condWcsAlgTieDtmSet q w feat V Z_cal Z_test =
      wcsAlgTieDtmSet q (w ∘ feat) (fun z _ ↦ V z)
        (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) := rfl

theorem condWcsAlgTieHomoSet_def (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) (ξ₀ : ℝ) :
    condWcsAlgTieHomoSet q w feat V Z_cal Z_test ξ₀ =
      wcsAlgTieHomoSet q (w ∘ feat) (fun z _ ↦ V z)
        (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) ξ₀ := rfl

theorem condWcsAlgTieHeteSet_def (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) (ξ : Fin m → ℝ) :
    condWcsAlgTieHeteSet q w feat V Z_cal Z_test ξ =
      wcsAlgTieHeteSet q (w ∘ feat) (fun z _ ↦ V z)
        (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) ξ := rfl

/-- Scale invariance of `condWcsAlgTieDtmSet` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem condWcsAlgTieDtmSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ)
    (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ) (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) :
    condWcsAlgTieDtmSet q (fun x ↦ c * w x) feat V Z_cal Z_test =
      condWcsAlgTieDtmSet q w feat V Z_cal Z_test :=
  wcsAlgTieDtmSet_const_mul hc q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ())

/-- Scale invariance of `condWcsAlgDtmSet` under `w ↦ fun x ↦ c * w x` (`c ≠ 0`). -/
theorem condWcsAlgDtmSet_const_mul {c : ℝ} (hc : c ≠ 0) (q : ℝ) (w : 𝒳 → ℝ)
    (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ) (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) :
    condWcsAlgDtmSet q (fun x ↦ c * w x) feat V Z_cal Z_test =
      condWcsAlgDtmSet q w feat V Z_cal Z_test :=
  wcsAlgDtmSet_const_mul hc q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ())

/-- Deterministic-to-random inclusions for Algorithm 2. -/
theorem condWcsAlgTieDtmSet_subset_condWcsAlgTieHomoSet (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳)
    (V : 𝒵 → ℝ) (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵) {ξ₀ : ℝ} (hξ₀ : ξ₀ ≤ 1) :
    condWcsAlgTieDtmSet q w feat V Z_cal Z_test ⊆
      condWcsAlgTieHomoSet q w feat V Z_cal Z_test ξ₀ :=
  wcsAlgTieDtmSet_subset_wcsAlgTieHomoSet q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) hξ₀

theorem condWcsAlgTieDtmSet_subset_condWcsAlgTieHeteSet (q : ℝ) (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳)
    (V : 𝒵 → ℝ) (Z_cal : Fin n → 𝒵) (Z_test : Fin m → 𝒵)
    {ξ : Fin m → ℝ} (hξ : ∀ j, ξ j ≤ 1) :
    condWcsAlgTieDtmSet q w feat V Z_cal Z_test ⊆
      condWcsAlgTieHeteSet q w feat V Z_cal Z_test ξ :=
  wcsAlgTieDtmSet_subset_wcsAlgTieHeteSet q (w ∘ feat) (fun z _ ↦ V z)
    (fun i ↦ (Z_cal i, ())) Z_test (fun _ ↦ ()) hξ

/-- Tie-inclusive Algorithm 2 p-value explicit formula (`outlier.tex:137`). -/
theorem tieInclusiveConformalPVal_unit_eq (w : 𝒳 → ℝ) (feat : 𝒵 → 𝒳) (V : 𝒵 → ℝ)
    (Z_cal : Fin n → 𝒵) (z : 𝒵) :
    tieInclusiveConformalPVal (w ∘ feat) (fun x _ ↦ V x) (fun i ↦ (Z_cal i, ())) z () =
      ((∑ i : Fin n, if V (Z_cal i) ≤ V z then w (feat (Z_cal i)) else 0) + w (feat z)) /
        ((∑ i : Fin n, w (feat (Z_cal i))) + w (feat z)) := rfl

end OutlierProcedure

section FeatureCovariateShift

variable {𝒵 𝒳 : Type*}

/-- Feature-indexed covariate shift on `𝒵` (`\label{assump:label_conditional}`,
`outlier.tex:32-33`): `dQ/dP(z) = w(feat z)` for a measurable feature map `feat : 𝒵 → 𝒳`
and strictly positive measurable weight `w : 𝒳 → ℝ`. -/
def IsFeatureCovariateShift [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    (feat : 𝒵 → 𝒳) (P Q : Measure 𝒵) (w : 𝒳 → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Measurable feat ∧ Measurable w ∧
    (∀ x, 0 < w x) ∧ Q = P.withDensity (fun z ↦ ENNReal.ofReal (w (feat z)))

theorem isFeatureCovariateShift_def [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    (feat : 𝒵 → 𝒳) (P Q : Measure 𝒵) (w : 𝒳 → ℝ) :
    IsFeatureCovariateShift feat P Q w =
      (IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Measurable feat ∧ Measurable w ∧
        (∀ x, 0 < w x) ∧ Q = P.withDensity (fun z ↦ ENNReal.ofReal (w (feat z)))) := rfl

lemma IsFeatureCovariateShift.toUnitCovariateShift [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (h : IsFeatureCovariateShift feat P Q w) :
    IsCovariateShift (P.map fun z ↦ (z, ())) (Q.map fun z ↦ (z, ())) (w ∘ feat) := by
  rcases h with ⟨hP, hQ, hfeat, hw, hw_pos, hwd⟩
  let φ : 𝒵 → 𝒵 × Unit := fun z ↦ (z, ())
  have hφ : Measurable φ := measurable_id.prodMk measurable_const
  refine ⟨(Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr hP,
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr hQ, hw.comp hfeat,
    fun z ↦ hw_pos (feat z), ?_⟩
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hφ hS, hwd, withDensity_apply _ (hφ hS),
    withDensity_apply _ hS, ← lintegral_indicator hS, ← lintegral_indicator (hφ hS)]
  have h_dens : Measurable fun p : 𝒵 × Unit ↦ ENNReal.ofReal ((w ∘ feat) p.1) :=
    (hw.comp hfeat).comp measurable_fst |>.ennreal_ofReal
  rw [lintegral_map (h_dens.indicator hS) hφ]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : (z, ()) ∈ S
  · simp [φ, hz]
  · simp [φ, hz]

end FeatureCovariateShift

section HypothesisConditionalFDR

variable {𝒵 𝒳 Ω : Type*}

private lemma outlier_map_and_indepFun [MeasurableSpace 𝒵] [MeasurableSpace Ω]
    {n m : ℕ} {P Q : Measure 𝒵} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (j : Fin m) (hZ_test_j : μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) :
    μ.map (fun ω ↦ (fun i ↦ (Z_cal ω i, ()), (Z_test ω j, ()))) =
        (Measure.pi fun _ : Fin n ↦ P.map (fun z ↦ (z, ()))).prod (Q.map (fun z ↦ (z, ()))) ∧
      IndepFun (fun ω ↦ (fun i ↦ (Z_cal ω i, ()), (Z_test ω j, ())))
        (fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1, ()).1, ())) μ := by
  let aug : Fin n ⊕ Fin m → Ω → 𝒵 × Unit := fun k ω ↦
    (Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k, ())
  have h_aug_ind : iIndepFun aug μ :=
    h_indep.comp (fun _ z ↦ (z, ())) fun _ ↦ measurable_id.prodMk measurable_const
  have haug_meas (k : Fin n ⊕ Fin m) : Measurable (aug k) := by
    cases k with
    | inl i => exact ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const
    | inr l => exact ((measurable_pi_apply l).comp hZ_test).prodMk measurable_const
  let Z_cal_u : Ω → Fin n → 𝒵 × Unit := fun ω i ↦ (Z_cal ω i, ())
  have hZ_cal_u : Measurable Z_cal_u :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const
  have h_cal_pi : μ.map Z_cal_u = Measure.pi fun _ : Fin n ↦ P.map (fun z ↦ (z, ())) := by
    have h_inl : iIndepFun (fun i ω ↦ Z_cal_u ω i) μ := by
      simpa [aug, Z_cal_u] using h_aug_ind.precomp Sum.inl_injective
    have h_map := h_inl.map_fun_eq_pi_map fun i ↦
      ((measurable_pi_apply i).comp hZ_cal_u : Measurable fun ω ↦ Z_cal_u ω i).aemeasurable
    refine h_map.trans ?_
    congr 1; funext i
    have hcomp : ((fun f ↦ f i) ∘ Z_cal_u) = (fun z ↦ (z, ())) ∘ fun ω ↦ Z_cal ω i := rfl
    have hm : Measurable (fun z : 𝒵 ↦ (z, ())) := measurable_id.prodMk measurable_const
    have hZi : Measurable fun ω ↦ Z_cal ω i := (measurable_pi_apply i).comp hZ_cal
    rw [hcomp, ← Measure.map_map hm hZi, hZ_cal_law i]
  have h_cal_indep_j : IndepFun Z_cal_u (fun ω ↦ (Z_test ω j, ())) μ := by
    let S₁ : Finset (Fin n ⊕ Fin m) := Finset.univ.image Sum.inl
    let S₂ : Finset (Fin n ⊕ Fin m) := {Sum.inr j}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_right]; intro x hx₁ hx₂
      simp only [S₂, Finset.mem_singleton] at hx₁; subst hx₁; simp [S₁] at hx₂
    have h12 := h_aug_ind.indepFun_finset S₁ S₂ hdisj haug_meas
    let φ₁ : (S₁ → 𝒵 × Unit) → (Fin n → 𝒵 × Unit) :=
      fun f i ↦ f ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let φ₂ : (S₂ → 𝒵 × Unit) → 𝒵 × Unit := fun f ↦ f ⟨Sum.inr j, Finset.mem_singleton_self _⟩
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hφ₂ : Measurable φ₂ :=
      measurable_pi_apply (⟨Sum.inr j, Finset.mem_singleton_self _⟩ : S₂)
    have hcomp := h12.comp hφ₁ hφ₂
    have heq₁ : (φ₁ ∘ fun a (i : S₁) ↦ aug i.1 a) = Z_cal_u := by
      ext ω i; simp [φ₁, aug, Z_cal_u]
    have heq₂ : (φ₂ ∘ fun a (i : S₂) ↦ aug i.1 a) = fun ω ↦ (Z_test ω j, ()) := by
      ext ω; simp [φ₂, aug]
    rwa [heq₁, heq₂] at hcomp
  have hj_law : μ.map (fun ω ↦ (Z_test ω j, ())) = Q.map (fun z ↦ (z, ())) := by
    have hZj : Measurable fun ω ↦ Z_test ω j := (measurable_pi_apply j).comp hZ_test
    have hcomp : (fun ω ↦ (Z_test ω j, ())) = (fun z ↦ (z, ())) ∘ fun ω ↦ Z_test ω j := rfl
    have hm : Measurable (fun z : 𝒵 ↦ (z, ())) := measurable_id.prodMk measurable_const
    rw [hcomp, ← Measure.map_map hm hZj, hZ_test_j]
  refine ⟨?_, ?_⟩
  · have hZju : Measurable fun ω ↦ (Z_test ω j, ()) :=
      ((measurable_pi_apply j).comp hZ_test).prodMk measurable_const
    rw [show (fun ω ↦ (fun i ↦ (Z_cal ω i, ()), (Z_test ω j, ()))) =
        fun ω ↦ (Z_cal_u ω, (Z_test ω j, ())) from rfl,
      h_cal_indep_j.map_prod_eq_prod_map_map hZ_cal_u.aemeasurable hZju.aemeasurable,
      h_cal_pi, hj_law]
  · let T₁ : Finset (Fin n ⊕ Fin m) := insert (Sum.inr j) (Finset.univ.image Sum.inl)
    let T₂ : Finset (Fin n ⊕ Fin m) :=
      Finset.univ.image fun ℓ : {ℓ : Fin m // ℓ ≠ j} ↦ Sum.inr ℓ.1
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [T₂, Finset.mem_image, Finset.mem_univ, true_and] at hx₂
      rcases hx₂ with ⟨ℓ, rfl⟩
      simp only [T₁, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Sum.inr.injEq] at hx₁
      rcases hx₁ with h | ⟨_, h⟩
      · exact ℓ.2 h
      · cases h
    have h12 := h_aug_ind.indepFun_finset T₁ T₂ hdisj haug_meas
    let ψ₁ : (T₁ → 𝒵 × Unit) → (Fin n → 𝒵 × Unit) × (𝒵 × Unit) := fun f ↦
      (fun i ↦ f ⟨Sum.inl i, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
       f ⟨Sum.inr j, Finset.mem_insert_self _ _⟩)
    let ψ₂ : (T₂ → 𝒵 × Unit) → ({ℓ : Fin m // ℓ ≠ j} → 𝒵 × Unit) := fun f ℓ ↦
      f ⟨Sum.inr ℓ.1, Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)⟩
    have hψ₁ : Measurable ψ₁ :=
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hψ₂ : Measurable ψ₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hcomp := h12.comp hψ₁ hψ₂
    have heq₁ : (ψ₁ ∘ fun a (i : T₁) ↦ aug i.1 a) = fun ω ↦ (Z_cal_u ω, (Z_test ω j, ())) := by
      ext ω <;> simp [ψ₁, aug, Z_cal_u]
    have heq₂ : (ψ₂ ∘ fun a (i : T₂) ↦ aug i.1 a) =
        fun ω (ℓ : {ℓ : Fin m // ℓ ≠ j}) ↦ ((Z_test ω ℓ.1, ()).1, ()) := by
      ext ω ℓ; simp [ψ₂, aug]
    rwa [heq₁, heq₂] at hcomp

private lemma outlier_sum_ite_tieInclusive_le [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) :
    let Z_cal_u : Ω → Fin n → 𝒵 × Unit := fun ω i ↦ (Z_cal ω i, ())
    let Z_test_u : Ω → Fin m → 𝒵 × Unit := fun ω l ↦ (Z_test ω l, ())
    ∑ j ∈ I₀, ∫ ω, (if tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
          (Z_cal_u ω) (Z_test_u ω j).1 () ≤
          wcsThreshold q (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ())) j
        then (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
          (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j : ℝ)⁻¹
        else 0) ∂μ ≤ q * (#I₀ : ℝ) / (m : ℝ) := by
  classical
  intro Z_cal_u Z_test_u
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hI0 : I₀ = ∅ := Finset.eq_empty_of_forall_notMem fun j ↦ j.elim0
    simp [hI0]
  have hu := hcov.toUnitCovariateShift
  have hw_pos : ∀ z : 𝒵, 0 ≤ (w ∘ feat) z := fun z ↦ (hu.weight_pos z).le
  have hVu : Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) := hV.comp measurable_fst
  have hZcu : Measurable Z_cal_u :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const
  have hZtu : Measurable Z_test_u :=
    measurable_pi_iff.mpr fun l ↦ ((measurable_pi_apply l).comp hZ_test).prodMk measurable_const
  have h_each (j : Fin m) (hj : j ∈ I₀) :
      ∫ ω, (if tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (Z_test_u ω j).1 () ≤
            wcsThreshold q (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ())) j
          then (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j : ℝ)⁻¹
          else 0) ∂μ ≤ q / (m : ℝ) := by
    have hp_obs := measurable_tieInclusiveConformalPVal hu.measurable_weight hVu hZcu
      (measurable_fst.comp ((measurable_pi_apply j).comp hZtu))
      (measurable_const : Measurable fun _ : Ω ↦ ())
    have hkj := measurable_wcsLOOCount q hu.measurable_weight hVu hZcu hZ_test
      (measurable_const : Measurable fun _ : Ω ↦ fun _ : Fin m ↦ ()) j
    have hthr : Measurable fun ω ↦
        wcsThreshold q (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
          (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ())) j :=
      (measurable_const.mul
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp hkj)).div_const _
    have h_obs_int : Integrable (fun ω ↦
        if tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (Z_test_u ω j).1 () ≤
            wcsThreshold q (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ())) j
          then (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j : ℝ)⁻¹
          else 0) μ := by
      refine Integrable.of_bound (Measurable.ite (measurableSet_le hp_obs hthr)
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hkj)
        measurable_const).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_wcsLOOCount hq (w ∘ feat) _ _ _ _ j)
      · simp
    have hp_orc := (measurable_oracleTieInclusiveConformalPVal hu.measurable_weight hVu hZcu
      ((measurable_pi_apply j).comp hZtu))
    have hko := measurable_oracleLOOCount q hu.measurable_weight hVu hZcu
      ((measurable_pi_apply j).comp hZtu) hZ_test
      (measurable_const : Measurable fun _ : Ω ↦ fun _ : Fin m ↦ ()) j
    have h_orc_int : Integrable (fun ω ↦
        if oracleTieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (Z_test_u ω j) ≤
            bhThreshold (Fin m) q (oracleLOOCount q (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (Z_test_u ω j) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j)
          then (oracleLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (Z_test_u ω j) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j : ℝ)⁻¹
          else 0) μ := by
      refine Integrable.of_bound (Measurable.ite
        (measurableSet_le hp_orc ((Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp hko))
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hko)
        measurable_const).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_oracleLOOCount hq _ _ _ _ _ _ j)
      · simp
    have h_mono := integral_mono h_obs_int h_orc_int fun ω ↦ by
      have h_le := ite_inv_wcsLOOCount_le_oracle_tieInclusive hq hw_pos
        (fun _ _ _ _ ↦ le_rfl : IsMonotoneScore (fun z (_ : Unit) ↦ V z))
        (Z_cal_u ω) (Z_test_u ω j) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j rfl
      simpa using h_le
    obtain ⟨hmap, hind⟩ := outlier_map_and_indepFun hZ_cal hZ_test hZ_cal_law j
      (hZ_test_law j hj) h_indep
    exact h_mono.trans (integral_oracleTieInclusive_div_oracleLOOCount_le_of_map_indep
      hu hVu hq hZcu hZtu measurable_const j hmap hind)
  calc ∑ j ∈ I₀, _
    ≤ ∑ _j ∈ I₀, q / (m : ℝ) := Finset.sum_le_sum h_each
  _ = q * (#I₀ : ℝ) / (m : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma outlier_sum_ite_weighted_le_of_ae_ne [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ)
    (h_no_ties : ∀ j ∈ I₀, ∀ᵐ ω ∂μ, ∀ i : Fin n, V (Z_cal ω i) ≠ V (Z_test ω j)) :
    let Z_cal_u : Ω → Fin n → 𝒵 × Unit := fun ω i ↦ (Z_cal ω i, ())
    let Z_test_u : Ω → Fin m → 𝒵 × Unit := fun ω l ↦ (Z_test ω l, ())
    ∑ j ∈ I₀, ∫ ω, (if weightedConformalPVal (w ∘ feat) (fun z _ ↦ V z)
          (Z_cal_u ω) (Z_test_u ω j).1 () ≤
          wcsThreshold q (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ())) j
        then (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
          (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j : ℝ)⁻¹
        else 0) ∂μ ≤ q * (#I₀ : ℝ) / (m : ℝ) := by
  classical
  intro Z_cal_u Z_test_u
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hI0 : I₀ = ∅ := Finset.eq_empty_of_forall_notMem fun j ↦ j.elim0
    simp [hI0]
  have hu := hcov.toUnitCovariateShift
  have hw_pos : ∀ z : 𝒵, 0 ≤ (w ∘ feat) z := fun z ↦ (hu.weight_pos z).le
  have hVu : Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) := hV.comp measurable_fst
  have hZcu : Measurable Z_cal_u :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const
  have hZtu : Measurable Z_test_u :=
    measurable_pi_iff.mpr fun l ↦ ((measurable_pi_apply l).comp hZ_test).prodMk measurable_const
  have h_each (j : Fin m) (hj : j ∈ I₀) :
      ∫ ω, (if weightedConformalPVal (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (Z_test_u ω j).1 () ≤
            wcsThreshold q (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ())) j
          then (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j : ℝ)⁻¹
          else 0) ∂μ ≤ q / (m : ℝ) := by
    have hp_obs := measurable_weightedConformalPVal hu.measurable_weight hVu hZcu
      (measurable_fst.comp ((measurable_pi_apply j).comp hZtu))
      (measurable_const : Measurable fun _ : Ω ↦ ())
    have hkj := measurable_wcsLOOCount q hu.measurable_weight hVu hZcu hZ_test
      (measurable_const : Measurable fun _ : Ω ↦ fun _ : Fin m ↦ ()) j
    have hthr : Measurable fun ω ↦
        wcsThreshold q (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
          (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ())) j :=
      (measurable_const.mul
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp hkj)).div_const _
    have h_obs_int : Integrable (fun ω ↦
        if weightedConformalPVal (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (Z_test_u ω j).1 () ≤
            wcsThreshold q (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ())) j
          then (wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j : ℝ)⁻¹
          else 0) μ := by
      refine Integrable.of_bound (Measurable.ite (measurableSet_le hp_obs hthr)
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hkj)
        measurable_const).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_wcsLOOCount hq (w ∘ feat) _ _ _ _ j)
      · simp
    have hp_orc := (measurable_oracleWeightedConformalPVal hu.measurable_weight hVu hZcu
      ((measurable_pi_apply j).comp hZtu))
    have hko := measurable_oracleLOOCount q hu.measurable_weight hVu hZcu
      ((measurable_pi_apply j).comp hZtu) hZ_test
      (measurable_const : Measurable fun _ : Ω ↦ fun _ : Fin m ↦ ()) j
    have h_orc_int : Integrable (fun ω ↦
        if oracleWeightedConformalPVal (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (Z_test_u ω j) ≤
            bhThreshold (Fin m) q (oracleLOOCount q (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (Z_test_u ω j) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j)
          then (oracleLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (Z_test_u ω j) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j : ℝ)⁻¹
          else 0) μ := by
      refine Integrable.of_bound (Measurable.ite
        (measurableSet_le hp_orc ((Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp hko))
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hko)
        measurable_const).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_oracleLOOCount hq _ _ _ _ _ _ j)
      · simp
    have h1 := integral_mono h_obs_int h_orc_int fun ω ↦ by
      have h_le := ite_inv_wcsLOOCount_le_oracle_weighted hq hw_pos
        (fun _ _ _ _ ↦ le_rfl : IsMonotoneScore (fun z (_ : Unit) ↦ V z))
        (Z_cal_u ω) (Z_test_u ω j) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j rfl
      simpa using h_le
    have h2 :
        (fun ω ↦ if oracleWeightedConformalPVal (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (Z_test_u ω j) ≤
            bhThreshold (Fin m) q (oracleLOOCount q (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (Z_test_u ω j) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j)
          then (oracleLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (Z_test_u ω j) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j : ℝ)⁻¹
          else 0) =ᵐ[μ]
        (fun ω ↦ if oracleTieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (Z_test_u ω j) ≤
            bhThreshold (Fin m) q (oracleLOOCount q (w ∘ feat) (fun z _ ↦ V z)
              (Z_cal_u ω) (Z_test_u ω j) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j)
          then (oracleLOOCount q (w ∘ feat) (fun z _ ↦ V z)
            (Z_cal_u ω) (Z_test_u ω j) (fun l ↦ (Z_test_u ω l).1) (fun _ ↦ ()) j : ℝ)⁻¹
          else 0) := by
      filter_upwards [h_no_ties j hj] with ω hω
      rw [oracleWeightedConformalPVal_eq_oracleTieInclusiveConformalPVal_of_ne
        (w ∘ feat) (fun z _ ↦ V z) (Z_cal_u ω) (Z_test_u ω j) hω]
    obtain ⟨hmap, hind⟩ := outlier_map_and_indepFun hZ_cal hZ_test hZ_cal_law j
      (hZ_test_law j hj) h_indep
    exact (h1.trans_eq (integral_congr_ae h2)).trans
      (integral_oracleTieInclusive_div_oracleLOOCount_le_of_map_indep
        hu hVu hq hZcu hZtu measurable_const j hmap hind)
  calc ∑ j ∈ I₀, _
    ≤ ∑ _j ∈ I₀, q / (m : ℝ) := Finset.sum_le_sum h_each
  _ = q * (#I₀ : ℝ) / (m : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma measurable_tieInclusive_unit [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (j : Fin m) :
    Measurable fun ω ↦ tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
      (fun i ↦ (Z_cal ω i, ())) (Z_test ω j) () := by
  have hZcu : Measurable fun ω (i : Fin n) ↦ (Z_cal ω i, ()) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const
  have hVu : Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) := hV.comp measurable_fst
  exact measurable_tieInclusiveConformalPVal hcov.toUnitCovariateShift.measurable_weight
    hVu hZcu ((measurable_pi_apply j).comp hZ_test) measurable_const

private lemma measurable_wcsLOOCount_unit [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} (q : ℝ) {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (j : Fin m) :
    Measurable fun ω ↦ wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z)
      (fun i ↦ (Z_cal ω i, ())) (Z_test ω) (fun _ ↦ ()) j := by
  have hZcu : Measurable fun ω (i : Fin n) ↦ (Z_cal ω i, ()) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const
  have hVu : Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) := hV.comp measurable_fst
  exact measurable_wcsLOOCount q hcov.toUnitCovariateShift.measurable_weight
    hVu hZcu hZ_test measurable_const j

/-- **Theorem 6.5 (`\label{thm:fdr_cond}`, deterministic pruning, tie-inclusive,
`outlier.tex:177-183`)**: under hypothesis-conditional covariate shift `IsFeatureCovariateShift
feat P Q w` for null indices `j ∈ I₀` (with arbitrary laws for outliers `j ∉ I₀`), Algorithm 2
with deterministic pruning satisfies `FDR ≤ q * (#I₀ : ℝ) / (m : ℝ)`. -/
theorem condWcsAlgTieDtmSet_fdr_le [MeasurableSpace 𝒵] [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) :
    ∫ ω, (#(condWcsAlgTieDtmSet q w feat V (Z_cal ω) (Z_test ω) ∩ I₀) : ℝ) /
        max (#(condWcsAlgTieDtmSet q w feat V (Z_cal ω) (Z_test ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / (m : ℝ) := by
  simp_rw [condWcsAlgTieDtmSet_def, wcsAlgTieDtmSet_def]
  have h_red := integral_wcsDtmSet_fdp_le (μ := μ) I₀ q
    (measurable_tieInclusive_unit hcov hV hZ_cal hZ_test)
    (measurable_wcsLOOCount_unit q hcov hV hZ_cal hZ_test)
    (fun j ω ↦ one_le_wcsLOOCount hq _ _ _ _ _ j)
  exact h_red.trans (outlier_sum_ite_tieInclusive_le hcov hV hq hZ_cal hZ_test I₀
    hZ_cal_law hZ_test_law h_indep)

/-- **Theorem 6.5 (`\label{thm:fdr_cond}`, homogeneous pruning, tie-inclusive)**. -/
theorem condWcsAlgTieHomoSet_fdr_le [MeasurableSpace 𝒵] [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ)
    {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀)
    (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (Z_cal ω, Z_test ω)) μ) :
    ∫ ω, (#(condWcsAlgTieHomoSet q w feat V (Z_cal ω) (Z_test ω) (ξ₀ ω) ∩ I₀) : ℝ) /
        max (#(condWcsAlgTieHomoSet q w feat V (Z_cal ω) (Z_test ω) (ξ₀ ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / (m : ℝ) := by
  let ψ : (Fin n → 𝒵) × (Fin m → 𝒵) → (Fin m → ℝ) × (Fin m → ℕ) := fun d ↦
    (fun j ↦ tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
        (fun i ↦ (d.1 i, ())) (d.2 j) (),
     wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z) (fun i ↦ (d.1 i, ())) d.2 (fun _ ↦ ()))
  have hψ₁ : Measurable fun d : (Fin n → 𝒵) × (Fin m → 𝒵) ↦
      fun j : Fin m ↦ tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
        (fun i ↦ (d.1 i, ())) (d.2 j) () :=
    measurable_pi_iff.mpr fun j ↦
      measurable_tieInclusive_unit hcov hV measurable_fst measurable_snd j
  have hψ₂ : Measurable fun d : (Fin n → 𝒵) × (Fin m → 𝒵) ↦
      wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z) (fun i ↦ (d.1 i, ())) d.2 (fun _ ↦ ()) :=
    measurable_pi_iff.mpr fun j ↦
      measurable_wcsLOOCount_unit q hcov hV measurable_fst measurable_snd j
  have hψ : Measurable ψ := hψ₁.prodMk hψ₂
  simp_rw [condWcsAlgTieHomoSet_def, wcsAlgTieHomoSet_def]
  have h_red := integral_wcsHomoSet_fdp_le (μ := μ) I₀ q
    (measurable_tieInclusive_unit hcov hV hZ_cal hZ_test)
    (measurable_wcsLOOCount_unit q hcov hV hZ_cal hZ_test)
    (fun j ω ↦ one_le_wcsLOOCount hq _ _ _ _ _ j)
    (fun j ω ↦ (wcsLOOCount_le_card _ _ _ _ _ _ j).trans_eq (Fintype.card_fin m).symm)
    hξ₀_meas hξ₀_unif (hξ₀_indep.comp measurable_id hψ)
  exact h_red.trans (outlier_sum_ite_tieInclusive_le hcov hV hq hZ_cal hZ_test I₀
    hZ_cal_law hZ_test_law h_indep)

/-- **Theorem 6.5 (`\label{thm:fdr_cond}`, heterogeneous pruning, tie-inclusive)**. -/
theorem condWcsAlgTieHeteSet_fdr_le [MeasurableSpace 𝒵] [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ)
    {ξ : Ω → Fin m → ℝ} (hξ_meas : Measurable ξ)
    (hξ_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ ω j ≤ u} ≤ u)
    (hξ_indep_data : IndepFun ξ (fun ω ↦ (Z_cal ω, Z_test ω)) μ)
    (hξ_iid : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    ∫ ω, (#(condWcsAlgTieHeteSet q w feat V (Z_cal ω) (Z_test ω) (ξ ω) ∩ I₀) : ℝ) /
        max (#(condWcsAlgTieHeteSet q w feat V (Z_cal ω) (Z_test ω) (ξ ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / (m : ℝ) := by
  have hu := hcov.toUnitCovariateShift
  have hVu : Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) := hV.comp measurable_fst
  have hZcu : Measurable fun ω (i : Fin n) ↦ (Z_cal ω i, ()) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const
  have hZtu : Measurable fun ω (l : Fin m) ↦ (Z_test ω l, ()) :=
    measurable_pi_iff.mpr fun l ↦
      ((measurable_pi_apply l).comp hZ_test).prodMk (measurable_const : Measurable fun _ : Ω ↦ ())
  have h_emb : Measurable fun d : (Fin n → 𝒵) × (Fin m → 𝒵) ↦
      (fun i : Fin n ↦ (d.1 i, ()), fun l : Fin m ↦ (d.2 l, ()), fun _ : Fin m ↦ ()) :=
    (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_const).prodMk
      ((measurable_pi_iff.mpr fun l ↦
        ((measurable_pi_apply l).comp measurable_snd).prodMk measurable_const).prodMk
        measurable_const)
  have hUnit_le : MeasurableSet {p : Unit × Unit | p.1 ≤ p.2} := by
    rw [show {p : Unit × Unit | p.1 ≤ p.2} = Set.univ from
      Set.eq_univ_of_forall fun p ↦ show p.1 ≤ p.2 from le_of_eq (Subsingleton.elim p.1 p.2)]
    exact MeasurableSet.univ
  have h_ind_all (j : Fin m) :
      IndepFun (fun ω ↦ ξ ω j)
        (fun ω ↦ (fun l ↦ tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z)
            (fun i ↦ (Z_cal ω i, ())) (Z_test ω l) (),
          wcsLOOCount q (w ∘ feat) (fun z _ ↦ V z) (fun i ↦ (Z_cal ω i, ())) (Z_test ω)
            (fun _ ↦ ()),
          fun l : {l : Fin m // l ≠ j} ↦ ξ ω l.1)) μ := by
    have h_ind_raw := indepFun_pruning_hete hu.measurable_weight hVu q hZcu hZtu
      (measurable_const : Measurable fun _ : Ω ↦ fun _ : Fin m ↦ ())
      hUnit_le
      (tieInclusiveConformalPVal (w ∘ feat) (fun z _ ↦ V z))
      (measurable_tieInclusivePVal_uncurry hu.measurable_weight hVu) hξ_meas
      (hξ_indep_data.comp measurable_id h_emb) hξ_iid j
    exact h_ind_raw.comp measurable_id
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hξ_coord (j : Fin m) : Measurable fun ω ↦ ξ ω j := (measurable_pi_apply j).comp hξ_meas
  simp_rw [condWcsAlgTieHeteSet_def, wcsAlgTieHeteSet_def]
  have h_red := integral_wcsHeteSet_fdp_le (μ := μ) I₀ q
    (measurable_tieInclusive_unit hcov hV hZ_cal hZ_test)
    (measurable_wcsLOOCount_unit q hcov hV hZ_cal hZ_test)
    (fun j ω ↦ one_le_wcsLOOCount hq _ _ _ _ _ j)
    (fun j ω ↦ (wcsLOOCount_le_card _ _ _ _ _ _ j).trans_eq (Fintype.card_fin m).symm)
    hξ_coord hξ_unif h_ind_all
  exact h_red.trans (outlier_sum_ite_tieInclusive_le hcov hV hq hZ_cal hZ_test I₀
    hZ_cal_law hZ_test_law h_indep)

/-- Strict-`<` Theorem 6.5 (`\label{thm:fdr_cond}`, deterministic pruning) under a.s. no score
ties between calibration scores and null test scores `j ∈ I₀`. -/
theorem condWcsAlgDtmSet_fdr_le_of_ae_ne [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ)
    (h_no_ties : ∀ j ∈ I₀, ∀ᵐ ω ∂μ, ∀ i : Fin n, V (Z_cal ω i) ≠ V (Z_test ω j)) :
    ∫ ω, (#(condWcsAlgDtmSet q w feat V (Z_cal ω) (Z_test ω) ∩ I₀) : ℝ) /
        max (#(condWcsAlgDtmSet q w feat V (Z_cal ω) (Z_test ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / (m : ℝ) := by
  have hu := hcov.toUnitCovariateShift
  have hVu : Measurable (Function.uncurry fun z (_ : Unit) ↦ V z) := hV.comp measurable_fst
  have hZcu : Measurable fun ω (i : Fin n) ↦ (Z_cal ω i, ()) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp hZ_cal).prodMk measurable_const
  simp_rw [condWcsAlgDtmSet_def, wcsAlgDtmSet_def]
  have h_red := integral_wcsDtmSet_fdp_le (μ := μ) I₀ q
    (fun j ↦ measurable_weightedConformalPVal hu.measurable_weight hVu hZcu
      ((measurable_pi_apply j).comp hZ_test) (measurable_const : Measurable fun _ : Ω ↦ ()))
    (fun j ↦ measurable_wcsLOOCount q hu.measurable_weight hVu hZcu hZ_test
      (measurable_const : Measurable fun _ : Ω ↦ fun _ : Fin m ↦ ()) j)
    (fun j ω ↦ one_le_wcsLOOCount hq _ _ _ _ _ j)
  exact h_red.trans (outlier_sum_ite_weighted_le_of_ae_ne hcov hV hq hZ_cal hZ_test I₀
    hZ_cal_law hZ_test_law h_indep h_no_ties)

/-- **Conditional-measure Theorem 6.5 (`\label{thm:fdr_cond}`, deterministic pruning)**:
given a random null subset `H₀ : Ω → Finset (Fin m)` and a realized value `I₀` of nonzero
probability, if Assumption 6.1 holds under `μ[|{ω | H₀ ω = I₀}]`, then
`𝔼[|R ∩ H₀| / max |R| 1 | H₀ = I₀] ≤ q * |I₀| / m`. -/
theorem condWcsAlgTieDtmSet_cond_fdr_le [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n m : ℕ} {feat : 𝒵 → 𝒳} {P Q : Measure 𝒵} {w : 𝒳 → ℝ}
    (hcov : IsFeatureCovariateShift feat P Q w) {V : 𝒵 → ℝ} (hV : Measurable V)
    {q : ℝ} (hq : 0 ≤ q) {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z_cal : Ω → Fin n → 𝒵} {Z_test : Ω → Fin m → 𝒵}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test)
    {H₀ : Ω → Finset (Fin m)} (I₀ : Finset (Fin m))
    (hH₀_meas : MeasurableSet {ω | H₀ ω = I₀}) (hH₀_pos : μ {ω | H₀ ω = I₀} ≠ 0)
    (hZ_cal_law : ∀ i : Fin n, (μ[|{ω | H₀ ω = I₀}]).map (fun ω ↦ Z_cal ω i) = P)
    (hZ_test_law : ∀ j ∈ I₀, (μ[|{ω | H₀ ω = I₀}]).map (fun ω ↦ Z_test ω j) = Q)
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) (μ[|{ω | H₀ ω = I₀}])) :
    ∫ ω, (#(condWcsAlgTieDtmSet q w feat V (Z_cal ω) (Z_test ω) ∩ H₀ ω) : ℝ) /
        max (#(condWcsAlgTieDtmSet q w feat V (Z_cal ω) (Z_test ω)) : ℝ) 1
        ∂(μ[|{ω | H₀ ω = I₀}]) ≤ q * (#I₀ : ℝ) / (m : ℝ) := by
  have _ : IsProbabilityMeasure (μ[|{ω | H₀ ω = I₀}]) :=
    cond_isProbabilityMeasure_of_finite hH₀_pos (measure_ne_top _ _)
  have h_ae :
      (fun ω ↦ (#(condWcsAlgTieDtmSet q w feat V (Z_cal ω) (Z_test ω) ∩ H₀ ω) : ℝ) /
          max (#(condWcsAlgTieDtmSet q w feat V (Z_cal ω) (Z_test ω)) : ℝ) 1) =ᵐ[
        μ[|{ω | H₀ ω = I₀}]]
        (fun ω ↦ (#(condWcsAlgTieDtmSet q w feat V (Z_cal ω) (Z_test ω) ∩ I₀) : ℝ) /
          max (#(condWcsAlgTieDtmSet q w feat V (Z_cal ω) (Z_test ω)) : ℝ) 1) := by
    have hae : ∀ᵐ ω ∂(μ[|{ω | H₀ ω = I₀}]), H₀ ω = I₀ :=
      ae_cond_of_forall_mem hH₀_meas fun _ h ↦ h
    filter_upwards [hae] with ω hω
    rw [hω]
  rw [integral_congr_ae h_ae]
  exact condWcsAlgTieDtmSet_fdr_le hcov hV hq hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep

end HypothesisConditionalFDR

section BinaryAndConceptShiftExamples

variable {𝒳 𝒴 Ω : Type*}

/-- **Example 6.2 (`\label{ex:binary}`, conditional covariate shift under negative conditioning,
`outlier.tex:41-64`)**: if `(X, Y)` satisfies `IsCovariateShift P Q w` and `S₀ : Set 𝒴` is a
measurable null-response event (`Y = 0` or `Y ≤ c₀`) with positive probabilities under both `P`
and `Q`, then the conditioned laws `P[|Prod.snd ⁻¹' S₀]` and `Q[|Prod.snd ⁻¹' S₀]` satisfy
`IsFeatureCovariateShift Prod.fst _ _ (fun x ↦ (π_P / π_Q) * w x)` with the exact same
covariate shift weight `w` up to the constant factor `π_P / π_Q`. -/
theorem isCovariateShift_cond_snd [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (hcov : IsCovariateShift P Q w)
    {S₀ : Set 𝒴} (hS₀ : MeasurableSet S₀)
    (hP_pos : P (Prod.snd ⁻¹' S₀) ≠ 0) (hQ_pos : Q (Prod.snd ⁻¹' S₀) ≠ 0) :
    let π_P := P.real (Prod.snd ⁻¹' S₀)
    let π_Q := Q.real (Prod.snd ⁻¹' S₀)
    IsFeatureCovariateShift Prod.fst (P[|Prod.snd ⁻¹' S₀]) (Q[|Prod.snd ⁻¹' S₀])
      (fun x ↦ (π_P / π_Q) * w x) := by
  intro π_P π_Q
  have := hcov.isProbabilityMeasure_left
  have := hcov.isProbabilityMeasure_right
  have hpre : MeasurableSet (Prod.snd ⁻¹' S₀ : Set (𝒳 × 𝒴)) := hS₀.preimage measurable_snd
  have hP_prob : IsProbabilityMeasure (P[|Prod.snd ⁻¹' S₀]) :=
    cond_isProbabilityMeasure_of_finite hP_pos (measure_ne_top _ _)
  have hQ_prob : IsProbabilityMeasure (Q[|Prod.snd ⁻¹' S₀]) :=
    cond_isProbabilityMeasure_of_finite hQ_pos (measure_ne_top _ _)
  have hπP_pos : 0 < π_P := ENNReal.toReal_pos hP_pos (measure_ne_top P _)
  have hπQ_pos : 0 < π_Q := ENNReal.toReal_pos hQ_pos (measure_ne_top Q _)
  have hκ_pos : 0 < π_P / π_Q := div_pos hπP_pos hπQ_pos
  refine ⟨hP_prob, hQ_prob, measurable_fst, measurable_const.mul hcov.measurable_weight,
    fun x ↦ mul_pos hκ_pos (hcov.weight_pos x), ?_⟩
  refine Measure.ext fun E hE ↦ ?_
  rw [cond_apply hpre]
  nth_rw 2 [hcov.eq_withDensity]
  rw [withDensity_apply _ (hpre.inter hE),
    withDensity_apply _ hE, ProbabilityTheory.cond, Measure.restrict_smul, lintegral_smul_measure]
  have h_eq :
      (∫⁻ z in Prod.snd ⁻¹' S₀ ∩ E, ENNReal.ofReal (w z.1) ∂P) =
        ∫⁻ z in E, ENNReal.ofReal (w z.1) ∂(P.restrict (Prod.snd ⁻¹' S₀)) := by
    rw [Measure.restrict_restrict hE, Set.inter_comm]
  rw [h_eq]
  have h_split :
      (∫⁻ z in E, ENNReal.ofReal ((π_P / π_Q) * w z.1) ∂(P.restrict (Prod.snd ⁻¹' S₀))) =
        ENNReal.ofReal (π_P / π_Q) *
          ∫⁻ z in E, ENNReal.ofReal (w z.1) ∂(P.restrict (Prod.snd ⁻¹' S₀)) := by
    have h_f : (fun z : 𝒳 × 𝒴 ↦ ENNReal.ofReal ((π_P / π_Q) * w z.1)) =
        fun z ↦ ENNReal.ofReal (π_P / π_Q) * ENNReal.ofReal (w z.1) := by
      ext z; exact ENNReal.ofReal_mul hκ_pos.le
    have hm_w : Measurable fun z : 𝒳 × 𝒴 ↦ ENNReal.ofReal (w z.1) :=
      (hcov.measurable_weight.comp measurable_fst).ennreal_ofReal
    rw [h_f, lintegral_const_mul _ hm_w]
  have h_scale :
      (Q (Prod.snd ⁻¹' S₀))⁻¹ =
        ENNReal.ofReal (π_P / π_Q) * (P (Prod.snd ⁻¹' S₀))⁻¹ := by
    have hP_eq : P (Prod.snd ⁻¹' S₀) = ENNReal.ofReal π_P :=
      (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    have hQ_eq : Q (Prod.snd ⁻¹' S₀) = ENNReal.ofReal π_Q :=
      (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm
    rw [hP_eq, hQ_eq, ← ENNReal.ofReal_inv_of_pos hπP_pos, ← ENNReal.ofReal_inv_of_pos hπQ_pos,
      ← ENNReal.ofReal_mul hκ_pos.le]
    congr 1; field_simp [hπP_pos.ne', hπQ_pos.ne']
  rw [h_split, smul_eq_mul, ← mul_assoc,
    mul_comm (P (Prod.snd ⁻¹' S₀))⁻¹ (ENNReal.ofReal (π_P / π_Q)), ← h_scale]

/-- **Example 6.2 (`\label{ex:binary}`, Algorithm 2 FDR control with unscaled weight `w`)**:
under conditional covariate shift with respect to `P[|Prod.snd ⁻¹' S₀]` and `Q[|Prod.snd ⁻¹' S₀]`,
running Algorithm 2 directly with the unscaled known shift `w` controls FDR `≤ q * (#I₀ : ℝ) / m`.
-/
theorem condWcsAlgTieDtmSet_binary_cond_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (hcov : IsCovariateShift P Q w) {S₀ : Set 𝒴} (hS₀ : MeasurableSet S₀)
    (hP_pos : P (Prod.snd ⁻¹' S₀) ≠ 0) (hQ_pos : Q (Prod.snd ⁻¹' S₀) ≠ 0)
    {V : 𝒳 × 𝒴 → ℝ} (hV : Measurable V) {q : ℝ} (hq : 0 ≤ q)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_cal : Ω → Fin n → 𝒳 × 𝒴} {Z_test : Ω → Fin m → 𝒳 × 𝒴}
    (hZ_cal : Measurable Z_cal) (hZ_test : Measurable Z_test) (I₀ : Finset (Fin m))
    (hZ_cal_law : ∀ i : Fin n, μ.map (fun ω ↦ Z_cal ω i) = P[|Prod.snd ⁻¹' S₀])
    (hZ_test_law : ∀ j ∈ I₀, μ.map (fun ω ↦ Z_test ω j) = Q[|Prod.snd ⁻¹' S₀])
    (h_indep : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i) (fun l ↦ Z_test ω l) k) μ) :
    ∫ ω, (#(condWcsAlgTieDtmSet q w Prod.fst V (Z_cal ω) (Z_test ω) ∩ I₀) : ℝ) /
        max (#(condWcsAlgTieDtmSet q w Prod.fst V (Z_cal ω) (Z_test ω)) : ℝ) 1 ∂μ ≤
      q * (#I₀ : ℝ) / (m : ℝ) := by
  have := hcov.isProbabilityMeasure_left
  have := hcov.isProbabilityMeasure_right
  have hπP_pos : 0 < P.real (Prod.snd ⁻¹' S₀) := ENNReal.toReal_pos hP_pos (measure_ne_top P _)
  have hπQ_pos : 0 < Q.real (Prod.snd ⁻¹' S₀) := ENNReal.toReal_pos hQ_pos (measure_ne_top Q _)
  have hκ_ne : P.real (Prod.snd ⁻¹' S₀) / Q.real (Prod.snd ⁻¹' S₀) ≠ 0 :=
    (div_pos hπP_pos hπQ_pos).ne'
  have h_set_eq (ω : Ω) :
      condWcsAlgTieDtmSet q w Prod.fst V (Z_cal ω) (Z_test ω) =
        condWcsAlgTieDtmSet q
          (fun x ↦ (P.real (Prod.snd ⁻¹' S₀) / Q.real (Prod.snd ⁻¹' S₀)) * w x)
          Prod.fst V (Z_cal ω) (Z_test ω) :=
    (condWcsAlgTieDtmSet_const_mul hκ_ne q w Prod.fst V (Z_cal ω) (Z_test ω)).symm
  simp_rw [h_set_eq]
  exact condWcsAlgTieDtmSet_fdr_le (isCovariateShift_cond_snd hcov hS₀ hP_pos hQ_pos) hV hq
    hZ_cal hZ_test I₀ hZ_cal_law hZ_test_law h_indep

end BinaryAndConceptShiftExamples

section ComparisonWithAlgorithm1

variable {𝒳 : Type*} {n : ℕ}

/-- Linear binary-classification score `V(x, y) = M * y - μ_hat(x)` from Section 6.1.3
(`outlier.tex:213`). -/
def binaryLinearScore (M : ℝ) (μ_hat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) : ℝ :=
  M * y - μ_hat x

theorem binaryLinearScore_def (M : ℝ) (μ_hat : 𝒳 → ℝ) (x : 𝒳) (y : ℝ) :
    binaryLinearScore M μ_hat x y = M * y - μ_hat x := rfl

theorem isMonotoneScore_binaryLinearScore {M : ℝ} (hM : 0 ≤ M) (μ_hat : 𝒳 → ℝ) :
    IsMonotoneScore (binaryLinearScore M μ_hat) :=
  fun _ _ _ hy ↦ sub_le_sub_right (mul_le_mul_of_nonneg_left hy hM) _

/-- **Score separation `\eqref{eq:monotone_V}` (`outlier.tex:219-222`)**: when
`2 * B < M` and `∀ x, |μ_hat x| ≤ B`, every `Y = 1` score strictly exceeds every `Y = 0` score.
-/
theorem binaryLinearScore_one_gt_zero {M B : ℝ} (hM : 2 * B < M) {μ_hat : 𝒳 → ℝ}
    (hB : ∀ x, |μ_hat x| ≤ B) (x₁ x₂ : 𝒳) :
    binaryLinearScore M μ_hat x₂ 0 < binaryLinearScore M μ_hat x₁ 1 := by
  have h1 := (abs_le.mp (hB x₁)).2
  have h2 := (abs_le.mp (hB x₂)).1
  rw [binaryLinearScore_def, binaryLinearScore_def]
  linarith

private lemma neg_sum_weighted_split (w : 𝒳 → ℝ) (M : ℝ) (μ_hat : 𝒳 → ℝ)
    (Z_cal : Fin n → 𝒳 × ℝ) (hY_bin : ∀ i : Fin n, (Z_cal i).2 = 0 ∨ (Z_cal i).2 = 1)
    {B : ℝ} (hM : 2 * B < M) (hB : ∀ x, |μ_hat x| ≤ B) (x_test : 𝒳)
    (I₀ : Finset (Fin n)) (hI₀ : I₀ = Finset.univ.filter fun i ↦ (Z_cal i).2 = 0) :
    ((∑ i : Fin n, if binaryLinearScore M μ_hat (Z_cal i).1 (Z_cal i).2 <
          binaryLinearScore M μ_hat x_test 0 then w (Z_cal i).1 else 0) =
        ∑ i ∈ I₀, if M - μ_hat (Z_cal i).1 < M - μ_hat x_test then w (Z_cal i).1 else 0) ∧
      ((∑ i : Fin n, if binaryLinearScore M μ_hat (Z_cal i).1 (Z_cal i).2 ≤
            binaryLinearScore M μ_hat x_test 0 then w (Z_cal i).1 else 0) =
        ∑ i ∈ I₀, if M - μ_hat (Z_cal i).1 ≤ M - μ_hat x_test then w (Z_cal i).1 else 0) := by
  classical
  have h_split (f : Fin n → ℝ) (hf : ∀ i ∉ I₀, f i = 0) :
      ∑ i : Fin n, f i = ∑ i ∈ I₀, f i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I₀) f]
    have h0 : ∑ i ∈ Finset.univ.filter (· ∉ I₀), f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hf i (Finset.mem_filter.mp hi).2
    rw [h0, add_zero]
    congr 1; ext i; simp
  refine ⟨?_, ?_⟩
  · have h_zero (i : Fin n) (hi : i ∉ I₀) :
        (if binaryLinearScore M μ_hat (Z_cal i).1 (Z_cal i).2 <
            binaryLinearScore M μ_hat x_test 0 then w (Z_cal i).1 else 0) = 0 := by
      have hy1 : (Z_cal i).2 = 1 := (hY_bin i).resolve_left (by simpa [hI₀] using hi)
      have hgt := binaryLinearScore_one_gt_zero hM hB (Z_cal i).1 x_test
      rw [hy1]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hgt.not_gt
    rw [h_split _ h_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ∈ Finset.univ.filter fun k : Fin n ↦ (Z_cal k).2 = 0 := hI₀ ▸ hi
    have hy0 : (Z_cal i).2 = 0 := (Finset.mem_filter.mp hi').2
    have hiff : binaryLinearScore M μ_hat (Z_cal i).1 0 < binaryLinearScore M μ_hat x_test 0 ↔
        M - μ_hat (Z_cal i).1 < M - μ_hat x_test := by
      rw [binaryLinearScore_def, binaryLinearScore_def]; constructor <;> intro h <;> linarith
    rw [hy0]; simp [hiff]
  · have h_zero (i : Fin n) (hi : i ∉ I₀) :
        (if binaryLinearScore M μ_hat (Z_cal i).1 (Z_cal i).2 ≤
            binaryLinearScore M μ_hat x_test 0 then w (Z_cal i).1 else 0) = 0 := by
      have hy1 : (Z_cal i).2 = 1 := (hY_bin i).resolve_left (by simpa [hI₀] using hi)
      have hgt := binaryLinearScore_one_gt_zero hM hB (Z_cal i).1 x_test
      rw [hy1]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hgt.not_ge
    rw [h_split _ h_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ∈ Finset.univ.filter fun k : Fin n ↦ (Z_cal k).2 = 0 := hI₀ ▸ hi
    have hy0 : (Z_cal i).2 = 0 := (Finset.mem_filter.mp hi').2
    have hiff : binaryLinearScore M μ_hat (Z_cal i).1 0 ≤ binaryLinearScore M μ_hat x_test 0 ↔
        M - μ_hat (Z_cal i).1 ≤ M - μ_hat x_test := by
      rw [binaryLinearScore_def, binaryLinearScore_def]; constructor <;> intro h <;> linarith
    rw [hy0]; simp [hiff]

private lemma sum_weighted_strict_lt_sum_univ {w : 𝒳 → ℝ} (hw : ∀ x, 0 < w x)
    (Z_cal : Fin n → 𝒳 × ℝ) {I₀ : Finset (Fin n)} (hI₁ : (Finset.univ \ I₀).Nonempty) :
    ∑ i ∈ I₀, w (Z_cal i).1 < ∑ i : Fin n, w (Z_cal i).1 := by
  classical
  have h1 : (∑ i : Fin n, w (Z_cal i).1) =
      (∑ i ∈ I₀, w (Z_cal i).1) + ∑ i ∈ Finset.univ \ I₀, w (Z_cal i).1 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I₀), add_comm]
  have hpos : 0 < ∑ i ∈ Finset.univ \ I₀, w (Z_cal i).1 :=
    Finset.sum_pos (fun i _ ↦ hw _) hI₁
  linarith

/-- **Section 6.1.3 strict dominance `p_j < p_j'` (`outlier.tex:230-235`, strict `<`)**:
on binary calibration data `(X_i, Y_i)` with at least one positive calibration point (`I₁ ≠ ∅`)
and `M > 2 * sup |μ_hat|`, the Algorithm 1 weighted conformal p-value `p_j` using all `n`
calibration samples is strictly smaller than the Algorithm 2 conditional p-value `p_j'` using
only `I₀ = {i | Y_i = 0}`. -/
theorem weightedConformalPVal_binaryLinear_lt_cond {w μ_hat : 𝒳 → ℝ} (hw : ∀ x, 0 < w x)
    {M B : ℝ} (hM : 2 * B < M) (hB : ∀ x, |μ_hat x| ≤ B) (Z_cal : Fin n → 𝒳 × ℝ)
    (hY_bin : ∀ i : Fin n, (Z_cal i).2 = 0 ∨ (Z_cal i).2 = 1) (x_test : 𝒳)
    (hI₁ : ∃ i : Fin n, (Z_cal i).2 = 1) :
    let I₀ := Finset.univ.filter fun i : Fin n ↦ (Z_cal i).2 = 0
    let p_j := weightedConformalPVal w (binaryLinearScore M μ_hat) Z_cal x_test 0
    let p_j' := ((∑ i ∈ I₀, if M - μ_hat (Z_cal i).1 < M - μ_hat x_test
        then w (Z_cal i).1 else 0) + w x_test) / ((∑ i ∈ I₀, w (Z_cal i).1) + w x_test)
    p_j < p_j' := by
  intro I₀ p_j p_j'
  have hnum := (neg_sum_weighted_split w M μ_hat Z_cal hY_bin hM hB x_test I₀ rfl).1
  have hnum_pos : 0 < (∑ i ∈ I₀, if M - μ_hat (Z_cal i).1 < M - μ_hat x_test
      then w (Z_cal i).1 else 0) + w x_test :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(hw _).le, le_rfl]) (hw x_test)
  have hD0_pos : 0 < (∑ i ∈ I₀, w (Z_cal i).1) + w x_test :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hw _).le) (hw x_test)
  have hI₁_ne : (Finset.univ \ I₀).Nonempty := by
    rcases hI₁ with ⟨i, hi⟩
    exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [I₀, hi]⟩⟩
  have hden_lt := sum_weighted_strict_lt_sum_univ hw Z_cal hI₁_ne
  dsimp only [p_j, weightedConformalPVal_def, weightedPValFromScores_def]
  rw [hnum]
  exact div_lt_div_of_pos_left hnum_pos hD0_pos (by linarith)

/-- **Section 6.1.3 exact ratio `p_j / p_j'` (`outlier.tex:245`, strict `<`)**. -/
theorem weightedConformalPVal_binaryLinear_div_cond {w μ_hat : 𝒳 → ℝ} (hw : ∀ x, 0 < w x)
    {M B : ℝ} (hM : 2 * B < M) (hB : ∀ x, |μ_hat x| ≤ B) (Z_cal : Fin n → 𝒳 × ℝ)
    (hY_bin : ∀ i : Fin n, (Z_cal i).2 = 0 ∨ (Z_cal i).2 = 1) (x_test : 𝒳) :
    let I₀ := Finset.univ.filter fun i : Fin n ↦ (Z_cal i).2 = 0
    let p_j := weightedConformalPVal w (binaryLinearScore M μ_hat) Z_cal x_test 0
    let p_j' := ((∑ i ∈ I₀, if M - μ_hat (Z_cal i).1 < M - μ_hat x_test
        then w (Z_cal i).1 else 0) + w x_test) / ((∑ i ∈ I₀, w (Z_cal i).1) + w x_test)
    p_j / p_j' =
      ((∑ i ∈ I₀, w (Z_cal i).1) + w x_test) / ((∑ i : Fin n, w (Z_cal i).1) + w x_test) := by
  intro I₀ p_j p_j'
  have hnum := (neg_sum_weighted_split w M μ_hat Z_cal hY_bin hM hB x_test I₀ rfl).1
  have hnum_ne : ((∑ i ∈ I₀, if M - μ_hat (Z_cal i).1 < M - μ_hat x_test
      then w (Z_cal i).1 else 0) + w x_test) ≠ 0 :=
    (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(hw _).le, le_rfl]) (hw x_test)).ne'
  have hD0_ne : ((∑ i ∈ I₀, w (Z_cal i).1) + w x_test) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hw _).le) (hw x_test)).ne'
  have hD1_ne : ((∑ i : Fin n, w (Z_cal i).1) + w x_test) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hw _).le) (hw x_test)).ne'
  dsimp only [p_j, p_j', weightedConformalPVal_def, weightedPValFromScores_def]
  rw [hnum]
  field_simp [hnum_ne, hD0_ne, hD1_ne]

/-- **Section 6.1.3 strict dominance `p_j < p_j'` (`outlier.tex:230-235`, tie-inclusive `≤`)**. -/
theorem tieInclusiveConformalPVal_binaryLinear_lt_cond {w μ_hat : 𝒳 → ℝ} (hw : ∀ x, 0 < w x)
    {M B : ℝ} (hM : 2 * B < M) (hB : ∀ x, |μ_hat x| ≤ B) (Z_cal : Fin n → 𝒳 × ℝ)
    (hY_bin : ∀ i : Fin n, (Z_cal i).2 = 0 ∨ (Z_cal i).2 = 1) (x_test : 𝒳)
    (hI₁ : ∃ i : Fin n, (Z_cal i).2 = 1) :
    let I₀ := Finset.univ.filter fun i : Fin n ↦ (Z_cal i).2 = 0
    let p_j := tieInclusiveConformalPVal w (binaryLinearScore M μ_hat) Z_cal x_test 0
    let p_j' := ((∑ i ∈ I₀, if M - μ_hat (Z_cal i).1 ≤ M - μ_hat x_test
        then w (Z_cal i).1 else 0) + w x_test) / ((∑ i ∈ I₀, w (Z_cal i).1) + w x_test)
    p_j < p_j' := by
  intro I₀ p_j p_j'
  have hnum := (neg_sum_weighted_split w M μ_hat Z_cal hY_bin hM hB x_test I₀ rfl).2
  have hnum_pos : 0 < (∑ i ∈ I₀, if M - μ_hat (Z_cal i).1 ≤ M - μ_hat x_test
      then w (Z_cal i).1 else 0) + w x_test :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(hw _).le, le_rfl]) (hw x_test)
  have hD0_pos : 0 < (∑ i ∈ I₀, w (Z_cal i).1) + w x_test :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hw _).le) (hw x_test)
  have hI₁_ne : (Finset.univ \ I₀).Nonempty := by
    rcases hI₁ with ⟨i, hi⟩
    exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [I₀, hi]⟩⟩
  have hden_lt := sum_weighted_strict_lt_sum_univ hw Z_cal hI₁_ne
  dsimp only [p_j, tieInclusiveConformalPVal_def, tieInclusivePValFromScores_def]
  rw [hnum]
  exact div_lt_div_of_pos_left hnum_pos hD0_pos (by linarith)

/-- **Section 6.1.3 exact ratio `p_j / p_j'` (`outlier.tex:245`, tie-inclusive `≤`)**. -/
theorem tieInclusiveConformalPVal_binaryLinear_div_cond {w μ_hat : 𝒳 → ℝ} (hw : ∀ x, 0 < w x)
    {M B : ℝ} (hM : 2 * B < M) (hB : ∀ x, |μ_hat x| ≤ B) (Z_cal : Fin n → 𝒳 × ℝ)
    (hY_bin : ∀ i : Fin n, (Z_cal i).2 = 0 ∨ (Z_cal i).2 = 1) (x_test : 𝒳) :
    let I₀ := Finset.univ.filter fun i : Fin n ↦ (Z_cal i).2 = 0
    let p_j := tieInclusiveConformalPVal w (binaryLinearScore M μ_hat) Z_cal x_test 0
    let p_j' := ((∑ i ∈ I₀, if M - μ_hat (Z_cal i).1 ≤ M - μ_hat x_test
        then w (Z_cal i).1 else 0) + w x_test) / ((∑ i ∈ I₀, w (Z_cal i).1) + w x_test)
    p_j / p_j' =
      ((∑ i ∈ I₀, w (Z_cal i).1) + w x_test) / ((∑ i : Fin n, w (Z_cal i).1) + w x_test) := by
  intro I₀ p_j p_j'
  have hnum := (neg_sum_weighted_split w M μ_hat Z_cal hY_bin hM hB x_test I₀ rfl).2
  have hnum_ne : ((∑ i ∈ I₀, if M - μ_hat (Z_cal i).1 ≤ M - μ_hat x_test
      then w (Z_cal i).1 else 0) + w x_test) ≠ 0 :=
    (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(hw _).le, le_rfl]) (hw x_test)).ne'
  have hD0_ne : ((∑ i ∈ I₀, w (Z_cal i).1) + w x_test) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hw _).le) (hw x_test)).ne'
  have hD1_ne : ((∑ i : Fin n, w (Z_cal i).1) + w x_test) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hw _).le) (hw x_test)).ne'
  dsimp only [p_j, p_j', tieInclusiveConformalPVal_def, tieInclusivePValFromScores_def]
  rw [hnum]
  field_simp [hnum_ne, hD0_ne, hD1_ne]

end ComparisonWithAlgorithm1

section Witness

/-- Concrete `[Nontrivial]` `Fin 2` witness for Theorem 6.5 on
`Bool × ℝ`: `P ≠ Q` (`w true = 3 / 2`, `w false = 1 / 2`), null set `I₀ = {0}` has test sample `0`
drawn from `Q`, while non-null outlier `1 ∉ I₀` follows `Measure.dirac (false, 100) ≠ Q`,
verifying hypothesis-conditional FDR `≤ (1 / 2) * (#I₀ : ℝ) / 2 = 1 / 4`. -/
theorem condWcs_outlier_witness_fin2 :
    let P_base : Measure (Bool × ℝ) :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let Q_base : Measure (Bool × ℝ) := P_base.withDensity fun z ↦ ENNReal.ofReal (w z.1)
    let R_out : Measure (Bool × ℝ) := Measure.dirac (false, 100)
    let I₀ : Finset (Fin 2) := {0}
    let testLaw : Fin 2 → Measure (Bool × ℝ) := fun j ↦ if j = 0 then Q_base else R_out
    let μ : Measure ((Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ)) :=
      (Measure.pi fun _ : Fin 1 ↦ P_base).prod (Measure.pi testLaw)
    let V : Bool × ℝ → ℝ := fun z ↦ z.2
    IsFeatureCovariateShift Prod.fst P_base Q_base w ∧ P_base ≠ Q_base ∧ R_out ≠ Q_base ∧
      Nontrivial (Fin 2) ∧
      (∫ ω, (#(condWcsAlgTieDtmSet (1 / 2) w Prod.fst V ω.1 ω.2 ∩ I₀) : ℝ) /
          max (#(condWcsAlgTieDtmSet (1 / 2) w Prod.fst V ω.1 ω.2) : ℝ) 1 ∂μ ≤
        (1 / 2 : ℝ) * (#I₀ : ℝ) / 2) := by
  intro P_base w Q_base R_out I₀ testLaw μ V
  let μb : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμb : IsProbabilityMeasure μb := by
    constructor
    simp only [μb, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have h_unif : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hP_prob : IsProbabilityMeasure P_base := Measure.prod.instIsProbabilityMeasure μb _
  have hw_meas : Measurable w := Measurable.of_discrete
  have hw_pos : ∀ x, 0 < w x := fun x ↦ by cases x <;> norm_num [w]
  have hQ_prob : IsProbabilityMeasure Q_base := by
    constructor
    dsimp only [Q_base, P_base]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod (fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1))
        ((hw_meas.comp measurable_fst).ennreal_ofReal).aemeasurable]
    simp_rw [lintegral_const, measure_univ, mul_one]
    simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, w, ite_true, Bool.false_eq_true, ite_false]
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h12, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h_test_prob (j : Fin 2) : IsProbabilityMeasure (testLaw j) := by
    fin_cases j
    · simpa [testLaw] using hQ_prob
    · simpa [testLaw, R_out] using Measure.dirac.isProbabilityMeasure
  have h_cov : IsFeatureCovariateShift Prod.fst P_base Q_base w :=
    ⟨hP_prob, hQ_prob, measurable_fst, hw_meas, hw_pos, rfl⟩
  have hP_ne_Q : P_base ≠ Q_base := by
    intro h_eq
    have h1 := congrArg (fun ν : Measure (Bool × ℝ) ↦ ν ({true} ×ˢ Set.univ)) h_eq
    have hp : P_base ({true} ×ˢ Set.univ) = 1 / 2 := by
      dsimp only [P_base]; rw [Measure.prod_prod, measure_univ, mul_one]; simp
    have hq_val : Q_base ({true} ×ˢ Set.univ) = 3 / 4 := by
      dsimp only [Q_base]
      rw [withDensity_apply _ ((measurableSet_singleton true).prod MeasurableSet.univ)]
      have h_congr :
          (∫⁻ z in {true} ×ˢ Set.univ, ENNReal.ofReal (w z.1) ∂P_base) =
            ∫⁻ _ in {true} ×ˢ Set.univ, ENNReal.ofReal (3 / 2 : ℝ) ∂P_base :=
        setLIntegral_congr_fun ((measurableSet_singleton true).prod MeasurableSet.univ)
          fun z hz ↦ by
            have hz1 : z.1 = true := Set.mem_singleton_iff.mp (Set.mem_prod.mp hz).1
            simp [w, hz1]
      rw [h_congr, setLIntegral_const, hp]
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      rw [h12, ← ENNReal.ofReal_mul (by norm_num), h34]; norm_num
    rw [hp, hq_val] at h1
    have h_diff := congrArg ENNReal.toReal h1
    norm_num [ENNReal.toReal_div] at h_diff
  have hR_ne_Q : R_out ≠ Q_base := by
    intro h_eq
    have h1 := congrArg (fun ν : Measure (Bool × ℝ) ↦ ν {(false, 100)}) h_eq
    have hr : R_out {(false, 100)} = 1 := by simp [R_out]
    have hq_zero : Q_base {(false, 100)} = 0 := by
      have hp0 : P_base {(false, 100)} = 0 := by
        have h_sub : {(false, 100)} ⊆ (Set.univ : Set Bool) ×ˢ ({100} : Set ℝ) := by
          intro x hx; simp_all
        have hprod : P_base ((Set.univ : Set Bool) ×ˢ ({100} : Set ℝ)) = 0 := by
          dsimp only [P_base]
          rw [Measure.prod_prod, measure_univ, one_mul,
            Measure.restrict_apply (measurableSet_singleton 100)]
          exact measure_mono_null Set.inter_subset_left Real.volume_singleton
        exact measure_mono_null h_sub hprod
      rw [show Q_base = P_base.withDensity fun z ↦ ENNReal.ofReal (w z.1) from rfl,
        withDensity_apply _ (measurableSet_singleton _)]
      exact setLIntegral_measure_zero _ _ hp0
    rw [hr, hq_zero] at h1
    exact one_ne_zero h1
  have hZcal_law (i : Fin 1) : μ.map (fun ω ↦ ω.1 i) = P_base := by
    have hcomp : (fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦ ω.1 i) =
        (fun f : Fin 1 → Bool × ℝ ↦ f i) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin 1 ↦ P_base) i).map_eq]
  have hZtest_law (j : Fin 2) (hj : j ∈ I₀) : μ.map (fun ω ↦ ω.2 j) = Q_base := by
    have hj0 : j = 0 := by simpa [I₀] using hj
    subst hj0
    have hcomp : (fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦ ω.2 0) =
        (fun f : Fin 2 → Bool × ℝ ↦ f 0) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, (measurePreserving_eval testLaw 0).map_eq]
    simp [testLaw]
  have h_indep : iIndepFun (fun (k : Fin 1 ⊕ Fin 2)
      (ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ)) ↦
      Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) k) μ := by
    have hi1 : iIndepFun (fun i (f : Fin 1 → Bool × ℝ) ↦ f i) (Measure.pi fun _ ↦ P_base) :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hi2 : iIndepFun (fun l (f : Fin 2 → Bool × ℝ) ↦ f l) (Measure.pi testLaw) :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let S₁ : Finset (Fin 1) := S.preimage Sum.inl Sum.inl_injective.injOn
    let S₂ : Finset (Fin 2) := S.preimage Sum.inr Sum.inr_injective.injOn
    let A₁ : Set (Fin 1 → Bool × ℝ) := ⋂ i ∈ S₁, (fun f ↦ f i) ⁻¹' sets (Sum.inl i)
    let A₂ : Set (Fin 2 → Bool × ℝ) := ⋂ l ∈ S₂, (fun f ↦ f l) ⁻¹' sets (Sum.inr l)
    have hA₁ : MeasurableSet A₁ := MeasurableSet.biInter (Finset.countable_toSet _) fun i hi ↦
      (measurable_pi_apply i) (hsets _ (Finset.mem_preimage.mp hi))
    have hA₂ : MeasurableSet A₂ := MeasurableSet.biInter (Finset.countable_toSet _) fun l hl ↦
      (measurable_pi_apply l) (hsets _ (Finset.mem_preimage.mp hl))
    have hinter :
        (⋂ k ∈ S, (fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦
            Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) k) ⁻¹' sets k) = A₁ ×ˢ A₂ := by
      ext ω
      dsimp only [A₁, A₂, S₁, S₂]
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Finset.mem_preimage]
      constructor
      · intro hω; exact ⟨fun i hi ↦ hω (Sum.inl i) hi, fun l hl ↦ hω (Sum.inr l) hl⟩
      · rintro ⟨h1, h2⟩ k hk
        cases k with
        | inl i => exact h1 i hk
        | inr l => exact h2 l hk
    rw [hinter, show μ = (Measure.pi fun _ : Fin 1 ↦ P_base).prod (Measure.pi testLaw) from rfl,
      Measure.prod_prod]
    have hp1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi1) S₁
      fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi)
    have hp2 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi2) S₂
      fun l hl ↦ hsets _ (Finset.mem_preimage.mp hl)
    rw [hp1, hp2]
    have hm₁ (i : Fin 1) :
        (Measure.pi fun _ : Fin 1 ↦ P_base) ((fun f ↦ f i) ⁻¹' sets (Sum.inl i)) =
          μ ((fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦
            Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) (Sum.inl i)) ⁻¹' sets (Sum.inl i)) := by
      have : ((fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦
          Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) (Sum.inl i)) ⁻¹' sets (Sum.inl i)) =
          ((fun f ↦ f i) ⁻¹' sets (Sum.inl i)) ×ˢ Set.univ := by ext ω; simp
      rw [this, show μ = (Measure.pi fun _ : Fin 1 ↦ P_base).prod (Measure.pi testLaw) from rfl,
        Measure.prod_prod, measure_univ, mul_one]
    have hm₂ (l : Fin 2) :
        (Measure.pi testLaw) ((fun f ↦ f l) ⁻¹' sets (Sum.inr l)) =
          μ ((fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦
            Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) (Sum.inr l)) ⁻¹' sets (Sum.inr l)) := by
      have : ((fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦
          Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) (Sum.inr l)) ⁻¹' sets (Sum.inr l)) =
          Set.univ ×ˢ ((fun f ↦ f l) ⁻¹' sets (Sum.inr l)) := by ext ω; simp
      rw [this, show μ = (Measure.pi fun _ : Fin 1 ↦ P_base).prod (Measure.pi testLaw) from rfl,
        Measure.prod_prod, measure_univ, one_mul]
    simp_rw [hm₁, hm₂]
    let g : Fin 1 ⊕ Fin 2 → ℝ≥0∞ := fun k ↦
      μ ((fun ω : (Fin 1 → Bool × ℝ) × (Fin 2 → Bool × ℝ) ↦
        Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) k) ⁻¹' sets k)
    change (∏ i ∈ S₁, g (Sum.inl i)) * (∏ l ∈ S₂, g (Sum.inr l)) = ∏ k ∈ S, g k
    rw [← Fintype.prod_ite_mem S₁ (fun i ↦ g (Sum.inl i)),
      ← Fintype.prod_ite_mem S₂ (fun l ↦ g (Sum.inr l))]
    dsimp only [S₁, S₂]
    simp_rw [Finset.mem_preimage]
    rw [← Fintype.prod_sum_type (fun k ↦ if k ∈ S then g k else 1), Fintype.prod_ite_mem S g]
  have h_fdr := condWcsAlgTieDtmSet_fdr_le h_cov measurable_snd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    measurable_fst measurable_snd I₀ hZcal_law hZtest_law h_indep
  exact ⟨h_cov, hP_ne_Q, hR_ne_Q, inferInstance, h_fdr⟩

end Witness

end Papers.arxiv_2307_09291
