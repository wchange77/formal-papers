module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, Sangeeth Geetha
   Jayaprakash, Rodrigo Ordoñez, "Rate-Distortion under Neural Tracking of Speech: A Directed
   Redundancy Approach", arXiv:2501.16762 (v1), https://arxiv.org/abs/2501.16762. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16762.Defs

/-!
# Transfer Entropy Calculus on Standard Borel Spaces and Finite-Alphabet Bridges

This module develops the general `ℝ≥0∞`-valued calculus for Schreiber's transfer entropy
`transferEntropy` (`Papers/arxiv_2501_16762/Defs.lean`, Equation `\label{eq:TE}` of
`arXiv:2501.16762v1`) over arbitrary standard Borel alphabets `[StandardBorelSpace] [Nonempty]`
(including `ℝ`), together with exact finite-alphabet bridges to `condMutualInfoRVReal`:

1. **Zero-measure, congruence, vanishing, and conditional independence**: invariance under zero
   measure and `P`-a.e. equality, deterministic conditioning vanishing for `condMutualInfoRV` and
   `transferEntropy`, and the conditional independence equivalence (`⟂ᵢ[...; P]`).
2. **Chain rules, data processing, and horizon reductions**: general `ℝ≥0∞` first-argument chain
   rule `condMutualInfoRV_prod_left`, past-transformation decomposition and DPI, and `Fin 2`/`Fin 1`
   and length-`1` prefix reductions.
3. **Finite-alphabet bridges**: finiteness under `[Finite γ]`, exact agreement with
   `condMutualInfoRVReal`, conditional-entropy drop identity, upper bounds by conditional/marginal
   Shannon entropy, and discrete probability characterizations of vanishing transfer entropy.

## Main declarations

In `Papers.arxiv_2501_16762`:
- `transferEntropy_zero_measure`, `transferEntropy_congr`,
  `condMutualInfoRV_comp_cond_left_eq_zero`, `condMutualInfoRV_comp_cond_right_eq_zero`,
  `transferEntropy_self`, `transferEntropy_eq_zero_of_curr_comp_past`, `transferEntropy_eq_zero_iff`
- `condMutualInfoRV_prod_left`, `condMutualInfo_past_pair_eq_add`,
  `transferEntropy_eq_add_condMutualInfo_of_past_comp`, `transferEntropy_comp_past_le`,
  `transferEntropy_fin_two`, `transferEntropy_fin_one`, `transferEntropy_prefixSlice_zero`
- `transferEntropy_ne_top_of_finite_right`, `transferEntropy_eq_ofReal_condMutualInfoRVReal`,
  `toReal_transferEntropy_eq_condMutualInfoRVReal`, `toReal_transferEntropy_eq_cond_sub`,
  `toReal_transferEntropy_le_condEntropy`, `toReal_transferEntropy_le_shannonEntropy`,
  `toReal_transferEntropy_eq_zero_iff_discrete`, `transferEntropy_eq_zero_iff_discrete`

## Source correspondence

`arXiv:2501.16762v1`, Section 3 (*Directed Redundancy*), Eq. (1) (`\label{eq:TE}`, lines 134–140).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2501_16762

/-! ### 1. Zero measure, congruence, deterministic vanishing, and conditional independence -/

section DeterministicVanishingAndCondIndep

variable {n : ℕ} {Ω α β γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]

/-- Transfer entropy under the zero measure vanishes. -/
@[simp, grind =]
theorem transferEntropy_zero_measure [StandardBorelSpace γ] [Nonempty γ]
    (X : Fin (n + 1) → Ω → α) (Z : Fin (n + 1) → Ω → γ) :
    transferEntropy X Z (0 : Measure Ω) = 0 := by
  rw [transferEntropy_def, condMutualInfoRV_zero_measure]

/-- Transfer entropy is invariant under `P`-almost-everywhere equality of the source and target
processes. -/
theorem transferEntropy_congr [StandardBorelSpace γ] [Nonempty γ]
    {X X' : Fin (n + 1) → Ω → α} {Z Z' : Fin (n + 1) → Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P]
    (hX : ∀ k, X k =ᵐ[P] X' k) (hZ : ∀ k, Z k =ᵐ[P] Z' k) :
    transferEntropy X Z P = transferEntropy X' Z' P := by
  have hXp : processPast X =ᵐ[P] processPast X' :=
    (ae_all_iff.mpr fun (i : Fin n) ↦ hX i.castSucc).mono fun _ h ↦
      funext fun i ↦ by simpa [processPast_apply] using h i
  have hZp : processPast Z =ᵐ[P] processPast Z' :=
    (ae_all_iff.mpr fun (i : Fin n) ↦ hZ i.castSucc).mono fun _ h ↦
      funext fun i ↦ by simpa [processPast_apply] using h i
  have hZc : processCurr Z =ᵐ[P] processCurr Z' := by
    rw [processCurr_def, processCurr_def]; exact hZ (Fin.last n)
  rw [transferEntropy_def, transferEntropy_def]
  exact condMutualInfoRV_congr hXp hZc hZp

/-- If the first variable is a measurable deterministic function `f ∘ U` of the conditioning
variable `U`, then conditional mutual information `I_P(f(U); Y | U)` vanishes on arbitrary
standard Borel target spaces without requiring `[StandardBorelSpace Ω]`. -/
theorem condMutualInfoRV_comp_cond_left_eq_zero
    {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (hU : AEMeasurable U P) {f : γ → α} (hf : Measurable f) :
    condMutualInfoRV (f ∘ U) Y U P = 0 := by
  rw [condMutualInfoRV_eq_zero_iff_map_eq (hf.comp_aemeasurable hU) hY hU]
  have hprod : condDistrib (f ∘ U) U P ×ₖ condDistrib Y U P =ᵐ[P.map U]
      Kernel.deterministic f hf ×ₖ condDistrib Y U P := by
    filter_upwards [condDistrib_comp_self hU hf] with u hu
    rw [Kernel.prod_apply, Kernel.prod_apply, hu]
  let ψ : γ × β → γ × α × β := fun p ↦ (p.1, (f p.1, p.2))
  have hψ : Measurable ψ := measurable_fst.prodMk ((hf.comp measurable_fst).prodMk measurable_snd)
  have hmap : P.map (fun ω ↦ (U ω, ((f ∘ U) ω, Y ω))) =
      ((P.map U) ⊗ₘ condDistrib Y U P).map ψ := by
    rw [compProd_map_condDistrib hU hY,
      AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hU.prodMk hY)]
    rfl
  rw [Measure.compProd_congr hprod, hmap]
  ext s hs
  rw [Measure.map_apply hψ hs, Measure.compProd_apply (hs.preimage hψ), Measure.compProd_apply hs]
  refine lintegral_congr fun u ↦ ?_
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.prod_apply (measurable_prodMk_left hs),
    lintegral_dirac' _ (measurable_measure_prodMk_left (measurable_prodMk_left hs))]
  rfl

/-- Symmetric vanishing when the second variable is a measurable deterministic function `g ∘ U` of
the conditioning variable `U`. -/
theorem condMutualInfoRV_comp_cond_right_eq_zero
    {X : Ω → α} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hU : AEMeasurable U P) {g : γ → β} (hg : Measurable g) :
    condMutualInfoRV X (g ∘ U) U P = 0 := by
  rw [condMutualInfoRV_comm hX (hg.comp_aemeasurable hU) hU]
  exact condMutualInfoRV_comp_cond_left_eq_zero hX hU hg

/-- Transfer entropy from any process `Z` to itself vanishes over arbitrary standard Borel
alphabets: $\mathbb{TE}(Z^n \to Z^n) = I(Z^{n-1}; Z_n \mid Z^{n-1}) = 0$. -/
@[simp]
theorem transferEntropy_self [StandardBorelSpace γ] [Nonempty γ]
    {Z : Fin (n + 1) → Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hZ : ∀ k, AEMeasurable (Z k) P) :
    transferEntropy Z Z P = 0 := by
  rw [transferEntropy_def]
  change condMutualInfoRV (id ∘ processPast Z) (processCurr Z) (processPast Z) P = 0
  exact condMutualInfoRV_comp_cond_left_eq_zero (aemeasurable_processCurr hZ)
    (aemeasurable_processPast hZ) measurable_id

/-- If the current target sample $Z_n$ agrees `P`-almost everywhere with $g(Z^{n-1})$ for a
measurable function $g$ of the target's own history, then $\mathbb{TE}(X^n \to Z^n) = 0$ for every
source process $X$. -/
theorem transferEntropy_eq_zero_of_curr_comp_past [StandardBorelSpace γ] [Nonempty γ]
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P)
    {g : (Fin n → γ) → γ} (hg : Measurable g)
    (hcurr : processCurr Z =ᵐ[P] g ∘ processPast Z) :
    transferEntropy X Z P = 0 := by
  rw [transferEntropy_def, condMutualInfoRV_congr .rfl hcurr .rfl]
  exact condMutualInfoRV_comp_cond_right_eq_zero (aemeasurable_processPast hX)
    (aemeasurable_processPast hZ) hg

/-- **Conditional independence characterization of vanishing transfer entropy**: on a standard Borel
measurable space `Ω`, $\mathbb{TE}(X^n \to Z^n) = 0$ if and only if $X^{n-1}$ and $Z_n$ are
conditionally independent given $Z^{n-1}$ under `P`. -/
theorem transferEntropy_eq_zero_iff [StandardBorelSpace Ω] [StandardBorelSpace γ] [Nonempty γ]
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ k, Measurable (X k)) (hZ : ∀ k, Measurable (Z k)) :
    transferEntropy X Z P = 0 ↔
      processPast X ⟂ᵢ[processPast Z, measurable_processPast hZ; P] processCurr Z := by
  rw [transferEntropy_def]
  exact condMutualInfoRV_eq_zero_iff_condIndepFun (measurable_processPast hX)
    (measurable_processCurr hZ) (measurable_processPast hZ)

end DeterministicVanishingAndCondIndep

/-! ### 2. Chain rules, data processing inequality, and horizon reductions -/

section ChainRuleDPIAndHorizon

variable {n : ℕ} {Ω α β γ τ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]
  [MeasurableSpace τ] [StandardBorelSpace τ] [Nonempty τ]

/-- Congruence in the measure argument for `condMutualInfoRV`. -/
private lemma condMutualInfoRV_congr_measure
    {α' β' γ' : Type*} [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β'] [MeasurableSpace γ']
    {X : Ω → α'} {Y : Ω → β'} {U : Ω → γ'} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : P = Q) :
    condMutualInfoRV X Y U P = condMutualInfoRV X Y U Q := by
  subst h; rfl

/-- Congruence in the joint measure for the conditional mutual information kernel integral. -/
private lemma condKernel_lintegral_congr
    {α' β' γ' : Type*} [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β'] [MeasurableSpace γ']
    (μ₁ μ₂ : Measure (γ' × α' × β')) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ = μ₂) :
    (∫⁻ z, mutualInfo (μ₁.condKernel z) ∂μ₁.fst) =
      ∫⁻ z, mutualInfo (μ₂.condKernel z) ∂μ₂.fst := by
  subst h; rfl

/-- Swapping components in a pair first argument preserves `condMutualInfoRV`. -/
private lemma condMutualInfoRV_prod_comm
    {α' β' γ' τ' : Type*} [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β'] [MeasurableSpace γ']
    [MeasurableSpace τ'] [StandardBorelSpace τ'] [Nonempty τ']
    {U₁ : Ω → α'} {U₂ : Ω → τ'} {V : Ω → β'} {W : Ω → γ'} {P : Measure Ω} [IsFiniteMeasure P]
    (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV (fun ω ↦ (U₁ ω, U₂ ω)) V W P =
      condMutualInfoRV (fun ω ↦ (U₂ ω, U₁ ω)) V W P := by
  rw [condMutualInfoRV_comm (hU₁.prodMk hU₂) hV hW, condMutualInfoRV_comm (hU₂.prodMk hU₁) hV hW]
  exact (condMutualInfoRV_comp_equiv (MeasurableEquiv.refl β') MeasurableEquiv.prodComm
    hV (hU₁.prodMk hU₂) hW).symm

/-- Scaling a finite measure `P` by `c : ℝ≥0` scales `condMutualInfoRV X Y U P` by `(c : ℝ≥0∞)`. -/
private lemma condMutualInfoRV_smul
    {α' β' γ' : Type*} [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β'] [MeasurableSpace γ']
    (c : ℝ≥0) {X : Ω → α'} {Y : Ω → β'} {U : Ω → γ'} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y U (c • P) = (c : ℝ≥0∞) * condMutualInfoRV X Y U P := by
  let ρ : Measure (γ' × α' × β') := P.map fun ω ↦ (U ω, (X ω, Y ω))
  have hmap : (c • P).map (fun ω ↦ (U ω, (X ω, Y ω))) = c • ρ :=
    Measure.map_smul c (hU.prodMk (hX.prodMk hY))
  have hfst : (c • ρ).fst = c • ρ.fst := by ext s hs; simp [Measure.fst_apply hs, smul_apply]
  have hcomp : c • ρ = (c • ρ).fst ⊗ₘ ρ.condKernel := by
    rw [hfst]; ext s hs
    rw [← Measure.coe_nnreal_smul c ρ, ← Measure.coe_nnreal_smul c ρ.fst,
      Measure.compProd_apply hs, lintegral_smul_measure]
    simp only [smul_apply, smul_eq_mul]
    congr 1; rw [← Measure.compProd_apply hs, ρ.disintegrate ρ.condKernel]
  have hae := eq_condKernel_of_measure_eq_compProd ρ.condKernel hcomp
  rw [condMutualInfoRV_def, condMutualInfoRV_def, condKernel_lintegral_congr _ (c • ρ) hmap]
  dsimp only
  refine (lintegral_congr_ae (hae.mono fun z hz ↦ (congrArg mutualInfo hz).symm)).trans ?_
  rw [hfst, ← Measure.coe_nnreal_smul c ρ.fst, lintegral_smul_measure, smul_eq_mul]

/-- **Conditional mutual information chain rule in the first argument**:
$I_P((U_1, U_2); V \mid W) = I_P(U_2; V \mid W) + I_P(U_1; V \mid U_2, W)$
over general standard Borel spaces and finite measures. -/
theorem condMutualInfoRV_prod_left
    {U₁ : Ω → α} {U₂ : Ω → τ} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRV (fun ω ↦ (U₁ ω, U₂ ω)) V W P =
      condMutualInfoRV U₂ V W P + condMutualInfoRV U₁ V (fun ω ↦ (U₂ ω, W ω)) P := by
  have hprob : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q],
      AEMeasurable U₁ Q → AEMeasurable U₂ Q → AEMeasurable V Q → AEMeasurable W Q →
      condMutualInfoRV (fun ω ↦ (U₁ ω, U₂ ω)) V W Q =
        condMutualInfoRV U₂ V W Q + condMutualInfoRV U₁ V (fun ω ↦ (U₂ ω, W ω)) Q := by
    intro Q _ hU₁Q hU₂Q hVQ hWQ
    rw [condMutualInfoRV_prod_comm hU₁Q hU₂Q hVQ hWQ,
      condMutualInfoRV_comm (hU₂Q.prodMk hU₁Q) hVQ hWQ,
      condMutualInfoRV_prod_right_eq_add hVQ hU₂Q hU₁Q hWQ,
      condMutualInfoRV_comm hVQ hU₂Q hWQ, condMutualInfoRV_comm hVQ hU₁Q (hU₂Q.prodMk hWQ)]
  rcases eq_or_ne P 0 with rfl | hP
  · simp [condMutualInfoRV_zero_measure]
  let c : ℝ≥0 := (P Set.univ).toNNReal
  have hc_pos : 0 < c := ENNReal.toNNReal_pos (by simp [hP]) (measure_ne_top P Set.univ)
  let P₁ : Measure Ω := c⁻¹ • P
  have hP₁_prob : IsProbabilityMeasure P₁ := ⟨by
    change (c⁻¹ • P) Set.univ = 1
    rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, ENNReal.coe_inv hc_pos.ne',
      ENNReal.coe_toNNReal (measure_ne_top P Set.univ)]
    exact ENNReal.inv_mul_cancel (by simp [hP]) (measure_ne_top P Set.univ)⟩
  have hP_eq : P = c • P₁ := by
    dsimp [P₁]; rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hac : P₁ ≪ P := Measure.AbsolutelyContinuous.rfl.smul_left _
  rw [condMutualInfoRV_congr_measure hP_eq, condMutualInfoRV_congr_measure hP_eq,
    condMutualInfoRV_congr_measure hP_eq,
    condMutualInfoRV_smul c ((hU₁.mono_ac hac).prodMk (hU₂.mono_ac hac)) (hV.mono_ac hac)
      (hW.mono_ac hac),
    condMutualInfoRV_smul c (hU₂.mono_ac hac) (hV.mono_ac hac) (hW.mono_ac hac),
    condMutualInfoRV_smul c (hU₁.mono_ac hac) (hV.mono_ac hac)
      ((hU₂.mono_ac hac).prodMk (hW.mono_ac hac)),
    hprob P₁ (hU₁.mono_ac hac) (hU₂.mono_ac hac) (hV.mono_ac hac) (hW.mono_ac hac), mul_add]

/-- **Joint-past transfer-entropy chain rule**: for processes $X$, $T$, and $Z$,
$I_P((X^{n-1}, T^{n-1}); Z_n \mid Z^{n-1}) =
\mathbb{TE}(T \to Z) + I_P(X^{n-1}; Z_n \mid T^{n-1}, Z^{n-1})$. -/
theorem condMutualInfo_past_pair_eq_add [StandardBorelSpace γ] [Nonempty γ]
    {X : Fin (n + 1) → Ω → α} {T : Fin (n + 1) → Ω → τ} {Z : Fin (n + 1) → Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hT : ∀ k, AEMeasurable (T k) P)
    (hZ : ∀ k, AEMeasurable (Z k) P) :
    condMutualInfoRV (fun ω ↦ (processPast X ω, processPast T ω)) (processCurr Z) (processPast Z)
        P = transferEntropy T Z P +
          condMutualInfoRV (processPast X) (processCurr Z)
            (fun ω ↦ (processPast T ω, processPast Z ω)) P := by
  rw [transferEntropy_def]
  exact condMutualInfoRV_prod_left (aemeasurable_processPast hX) (aemeasurable_processPast hT)
    (aemeasurable_processCurr hZ) (aemeasurable_processPast hZ)

/-- If the past $T^{n-1} = f(X^{n-1})$ is a measurable deterministic function of the source past
$X^{n-1}$, then
$\mathbb{TE}(X \to Z) = \mathbb{TE}(T \to Z) + I_P(X^{n-1}; Z_n \mid T^{n-1}, Z^{n-1})$. -/
theorem transferEntropy_eq_add_condMutualInfo_of_past_comp [StandardBorelSpace γ] [Nonempty γ]
    {X : Fin (n + 1) → Ω → α} {T : Fin (n + 1) → Ω → τ} {Z : Fin (n + 1) → Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P)
    {f : (Fin n → α) → (Fin n → τ)} (hf : Measurable f)
    (hpast : processPast T = f ∘ processPast X) :
    transferEntropy X Z P = transferEntropy T Z P +
      condMutualInfoRV (processPast X) (processCurr Z)
        (fun ω ↦ (processPast T ω, processPast Z ω)) P := by
  have hXp : AEMeasurable (processPast X) P := aemeasurable_processPast hX
  have hTp : AEMeasurable (processPast T) P := by rw [hpast]; exact hf.comp_aemeasurable hXp
  have hZc : AEMeasurable (processCurr Z) P := aemeasurable_processCurr hZ
  have hZp : AEMeasurable (processPast Z) P := aemeasurable_processPast hZ
  have hzero : condMutualInfoRV (processPast T) (processCurr Z)
      (fun ω ↦ (processPast X ω, processPast Z ω)) P = 0 := by
    have hcomp : processPast T = (f ∘ Prod.fst) ∘ fun ω ↦ (processPast X ω, processPast Z ω) := by
      rw [hpast]; rfl
    rw [hcomp]
    exact condMutualInfoRV_comp_cond_left_eq_zero hZc (hXp.prodMk hZp) (hf.comp measurable_fst)
  rw [transferEntropy_def, transferEntropy_def, ← condMutualInfoRV_prod_left hXp hTp hZc hZp,
    condMutualInfoRV_prod_comm hXp hTp hZc hZp, condMutualInfoRV_prod_left hTp hXp hZc hZp,
    hzero, add_zero]

/-- **Data processing inequality for transfer entropy along a past transformation**: if
$T^{n-1} = f(X^{n-1})$ is a measurable deterministic function of the source past $X^{n-1}$, then
$\mathbb{TE}(T \to Z) \le \mathbb{TE}(X \to Z)$. -/
theorem transferEntropy_comp_past_le [StandardBorelSpace γ] [Nonempty γ]
    {X : Fin (n + 1) → Ω → α} {T : Fin (n + 1) → Ω → τ} {Z : Fin (n + 1) → Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P)
    {f : (Fin n → α) → (Fin n → τ)} (hf : Measurable f)
    (hpast : processPast T = f ∘ processPast X) :
    transferEntropy T Z P ≤ transferEntropy X Z P := by
  rw [transferEntropy_def, transferEntropy_def, hpast]
  simpa only [Function.id_comp] using
    condMutualInfoRV_comp_le (aemeasurable_processPast hX) (aemeasurable_processCurr hZ)
      (aemeasurable_processPast hZ) hf measurable_id

/-- For two-step processes (`n = 1`), transfer entropy simplifies to the single-step conditional
mutual information $\mathbb{TE}(X \to Z) = I_P(X_0; Z_1 \mid Z_0)$. -/
theorem transferEntropy_fin_two [StandardBorelSpace γ] [Nonempty γ]
    {X : Fin 2 → Ω → α} {Z : Fin 2 → Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P) :
    transferEntropy X Z P = condMutualInfoRV (X 0) (Z 1) (Z 0) P := by
  let eX : (Fin 1 → α) ≃ᵐ α := MeasurableEquiv.funUnique (Fin 1) α
  let eZ : (Fin 1 → γ) ≃ᵐ γ := MeasurableEquiv.funUnique (Fin 1) γ
  have hXeq : eX ∘ processPast X = X 0 := by ext ω; simp [eX, processPast_apply]
  have hZeq : eZ ∘ processPast Z = Z 0 := by ext ω; simp [eZ, processPast_apply]
  have hZ1 : MeasurableEquiv.refl γ ∘ Z 1 = Z 1 := rfl
  have hZcurr : processCurr Z = Z 1 := processCurr_def Z
  rw [transferEntropy_def, hZcurr,
    ← condMutualInfoRV_comp_equiv eX (MeasurableEquiv.refl γ)
      (aemeasurable_processPast hX) (hZ 1) (aemeasurable_processPast hZ),
    hZ1,
    ← condMutualInfoRV_comp_cond_equiv eZ
      (eX.measurable.comp_aemeasurable (aemeasurable_processPast hX))
      (hZ 1) (aemeasurable_processPast hZ),
    hXeq, hZeq]

/-- For one-step processes (`n = 0`), the past `Fin 0 → α` is subsingleton, so transfer entropy
vanishes unconditionally. -/
@[simp, grind =]
theorem transferEntropy_fin_one [StandardBorelSpace γ] [Nonempty γ]
    (X : Fin 1 → Ω → α) (Z : Fin 1 → Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    transferEntropy X Z P = 0 := by
  have hpastX : processPast X = fun _ : Ω ↦ (default : Fin 0 → α) := by ext ω i; exact Fin.elim0 i
  have hpastZ : processPast Z = fun _ : Ω ↦ (default : Fin 0 → γ) := by ext ω i; exact Fin.elim0 i
  rcases eq_or_ne P 0 with rfl | hP
  · exact transferEntropy_zero_measure X Z
  by_cases hZc : AEMeasurable (processCurr Z) P
  · rw [transferEntropy_def, hpastX, hpastZ]
    exact condMutualInfoRV_const_left (default : Fin 0 → α) hZc aemeasurable_const
  · have hnot :
        ¬ AEMeasurable (fun ω ↦ (processPast Z ω, (processPast X ω, processCurr Z ω))) P :=
      fun h ↦ hZc ((measurable_snd.comp measurable_snd).comp_aemeasurable h)
    let p₀ : (Fin 0 → γ) × (Fin 0 → α) × γ := Classical.ofNonempty
    let μ₀ : Measure ((Fin 0 → γ) × (Fin 0 → α) × γ) := Measure.dirac p₀
    have hmap := Measure.map_of_not_aemeasurable_of_ne_zero hnot hP
    have hcomp : μ₀ = μ₀.fst ⊗ₘ Kernel.const (Fin 0 → γ) (Measure.dirac p₀.2) := by
      rw [Measure.fst, Measure.map_dirac' measurable_fst p₀, Measure.compProd_const,
        Measure.dirac_prod_dirac]
    have hae := eq_condKernel_of_measure_eq_compProd
      (Kernel.const (Fin 0 → γ) (Measure.dirac p₀.2)) hcomp
    rw [transferEntropy_def, condMutualInfoRV_def, condKernel_lintegral_congr _ μ₀ hmap]
    refine (lintegral_congr_ae (hae.mono fun z hz ↦ ?_)).trans lintegral_zero
    rw [← hz, Kernel.const_apply, ← Measure.dirac_prod_dirac, mutualInfo_prod]

/-- Transfer entropy between length-`1` prefix slices (`k = 0`) vanishes unconditionally. -/
theorem transferEntropy_prefixSlice_zero [StandardBorelSpace γ] [Nonempty γ]
    (X : ℕ → Ω → α) (Z : ℕ → Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    transferEntropy (prefixSlice X 0) (prefixSlice Z 0) P = 0 :=
  transferEntropy_fin_one (prefixSlice X 0) (prefixSlice Z 0) P

end ChainRuleDPIAndHorizon

/-! ### 3. Finite-alphabet bridges to real-valued Shannon entropy and conditional mutual info -/

section FiniteAlphabetBridges

variable {n : ℕ} {Ω α γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]

/-- Transfer entropy is finite whenever the target alphabet `γ` is finite (for arbitrary standard
Borel source alphabets `α`, including `ℝ`). -/
theorem transferEntropy_ne_top_of_finite_right [Finite γ]
    (X : Fin (n + 1) → Ω → α) (Z : Fin (n + 1) → Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    transferEntropy X Z P ≠ ∞ := by
  rw [transferEntropy_def]
  exact condMutualInfoRV_ne_top_of_finite_right (processPast X) (processCurr Z) (processPast Z) P

/-- On finite standard Borel alphabets `α` and `γ`, `transferEntropy X Z P` agrees with
`ENNReal.ofReal` of the discrete conditional mutual information `condMutualInfoRVReal`. -/
theorem transferEntropy_eq_ofReal_condMutualInfoRVReal [Fintype α] [Fintype γ]
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P) :
    transferEntropy X Z P =
      ENNReal.ofReal (condMutualInfoRVReal (processPast X) (processCurr Z) (processPast Z) P) := by
  rw [transferEntropy_def]; exact condMutualInfoRV_eq_ofReal_condMutualInfoRVReal
    (aemeasurable_processPast hX) (aemeasurable_processCurr hZ) (aemeasurable_processPast hZ)

/-- On finite standard Borel alphabets `α` and `γ`, `(transferEntropy X Z P).toReal` equals
`condMutualInfoRVReal (processPast X) (processCurr Z) (processPast Z) P`. -/
theorem toReal_transferEntropy_eq_condMutualInfoRVReal [Fintype α] [Fintype γ]
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P) :
    (transferEntropy X Z P).toReal =
      condMutualInfoRVReal (processPast X) (processCurr Z) (processPast Z) P := by
  rw [transferEntropy_def]; exact toReal_condMutualInfoRV_eq_condMutualInfoRVReal
    (aemeasurable_processPast hX) (aemeasurable_processCurr hZ) (aemeasurable_processPast hZ)

/-- **Conditional-entropy drop identity** for finite-alphabet transfer entropy:
$(\mathbb{TE}(X^n \to Z^n))_{\mathbb{R}} =
H(Z_n \mid Z^{n-1}) - H(Z_n \mid X^{n-1}, Z^{n-1})$. -/
theorem toReal_transferEntropy_eq_cond_sub [Fintype α] [Fintype γ]
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P) :
    (transferEntropy X Z P).toReal =
      condEntropyRVReal (processCurr Z) (processPast Z) P -
        condEntropyRVReal (processCurr Z) (fun ω ↦ (processPast X ω, processPast Z ω)) P := by
  rw [toReal_transferEntropy_eq_condMutualInfoRVReal hX hZ,
    condMutualInfoRVReal_comm (aemeasurable_processPast hX) (aemeasurable_processCurr hZ)
      (aemeasurable_processPast hZ),
    condMutualInfoRVReal_eq_cond_sub (aemeasurable_processCurr hZ) (aemeasurable_processPast hX)
      (aemeasurable_processPast hZ)]

/-- Finite-alphabet transfer entropy never exceeds the conditional Shannon entropy
$H(Z_n \mid Z^{n-1})$ of the current target sample given its own past. -/
theorem toReal_transferEntropy_le_condEntropy [Finite α] [Fintype γ]
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P) :
    (transferEntropy X Z P).toReal ≤ condEntropyRVReal (processCurr Z) (processPast Z) P := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [toReal_transferEntropy_eq_cond_sub hX hZ]
  linarith [condEntropyRVReal_nonneg (processCurr Z) (fun ω ↦ (processPast X ω, processPast Z ω)) P]

/-- Transfer entropy into a finite target alphabet `γ` never exceeds the marginal Shannon entropy
$H(Z_n)$ of the current target sample (valid for arbitrary standard Borel source alphabets `α`). -/
theorem toReal_transferEntropy_le_shannonEntropy [Fintype γ]
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P) :
    (transferEntropy X Z P).toReal ≤ shannonEntropyRVReal (processCurr Z) P := by
  rw [transferEntropy_def, condMutualInfoRV_comm (aemeasurable_processPast hX)
    (aemeasurable_processCurr hZ) (aemeasurable_processPast hZ)]
  exact toReal_condMutualInfoRV_le_shannonEntropyRVReal (aemeasurable_processCurr hZ)
    (aemeasurable_processPast hX) (aemeasurable_processPast hZ)

/-- Event-probability characterization of vanishing real transfer entropy on finite alphabets. -/
theorem toReal_transferEntropy_eq_zero_iff_discrete [Finite α] [Finite γ]
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P) :
    (transferEntropy X Z P).toReal = 0 ↔
      ∀ (xPast : Fin n → α) (zCurr : γ) (zPast : Fin n → γ),
        P.real (processPast X ⁻¹' {xPast} ∩
          (processCurr Z ⁻¹' {zCurr} ∩ processPast Z ⁻¹' {zPast})) *
          P.real (processPast Z ⁻¹' {zPast}) =
        P.real (processPast X ⁻¹' {xPast} ∩ processPast Z ⁻¹' {zPast}) *
          P.real (processCurr Z ⁻¹' {zCurr} ∩ processPast Z ⁻¹' {zPast}) := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite γ
  rw [toReal_transferEntropy_eq_condMutualInfoRVReal hX hZ]
  exact condMutualInfoRVReal_eq_zero_iff (aemeasurable_processPast hX)
    (aemeasurable_processCurr hZ) (aemeasurable_processPast hZ)

/-- Event-probability characterization of vanishing `ℝ≥0∞` transfer entropy on finite alphabets. -/
theorem transferEntropy_eq_zero_iff_discrete [Finite α] [Finite γ]
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P) :
    transferEntropy X Z P = 0 ↔
      ∀ (xPast : Fin n → α) (zCurr : γ) (zPast : Fin n → γ),
        P.real (processPast X ⁻¹' {xPast} ∩
          (processCurr Z ⁻¹' {zCurr} ∩ processPast Z ⁻¹' {zPast})) *
          P.real (processPast Z ⁻¹' {zPast}) =
        P.real (processPast X ⁻¹' {xPast} ∩ processPast Z ⁻¹' {zPast}) *
          P.real (processCurr Z ⁻¹' {zCurr} ∩ processPast Z ⁻¹' {zPast}) := by
  rw [← toReal_transferEntropy_eq_zero_iff_discrete hX hZ, ENNReal.toReal_eq_zero_iff,
    or_iff_left (transferEntropy_ne_top_of_finite_right X Z P)]

end FiniteAlphabetBridges

end Papers.arxiv_2501_16762

end
