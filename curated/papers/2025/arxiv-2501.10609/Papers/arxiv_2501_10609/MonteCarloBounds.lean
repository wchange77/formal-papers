module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10609.ExcessLossBounds
public import Papers.arxiv_2501_10609.EmpiricalL1Expectation
public import Papers.arxiv_2501_10609.MarkovSystemAndHMM

/-!
# Monte Carlo Delayed Filtering Excess-Loss Bound

Formalizes the Monte Carlo delayed empirical filter $\hat{X}_B(\Pi^{-\top} \hat{Q}^M_{Z_t \mid
Z^{t-d}})$, the canonical conditional Monte Carlo product kernel, both the general-space and
product-extension forms of Theorem V.1 from
`main.tex`, and a joint non-vacuity witness on the stationary
binary Markov-DMC system.

## Main declarations

- **Monte Carlo delayed filter and product kernel (Section V.B)**:
  - `Papers.arxiv_2501_10609.mcDelayFilter`,
  - `Papers.arxiv_2501_10609.mcDelayKernel`,
  - `Papers.arxiv_2501_10609.instIsMarkovKernelMcDelayKernel`.
- **Monte Carlo excess-loss bounds (Theorem V.1)**:
  - `Papers.arxiv_2501_10609.monteCarlo_delay_excess_loss_le`,
  - `Papers.arxiv_2501_10609.monteCarlo_delay_excess_loss_le_prod`.
- **Joint non-vacuity witness across Sections III–VI**:
  - `Papers.arxiv_2501_10609.markovDMC_monteCarlo_joint_witness`.

## Source correspondence

Corresponds to `main.tex` Section V.B (`\label{thm:montecarlo}`,
lines 820–854) and Appendix A (Proof of Theorem V.1, lines 1461–1494), together with the
stationary Markov-DMC model of Section VI.F (Fig. 2, Eq. (22)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_10609

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory

/-! ### 1. Monte Carlo delayed empirical filter and conditional product kernel -/

section MonteCarloDefs

/-- Monte Carlo delayed empirical filter
$\hat{X}_B(\Pi^{-\top} \hat{Q}^M_{Z_t \mid Z^{t-d}})$ formed from `M_sim` Monte Carlo draws
`s : Fin M_sim → AZ` via `ProbabilityTheory.empiricalFreq`. -/
def mcDelayFilter {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (M_sim : ℕ) (s : Fin M_sim → AZ) : AHat := by
  classical
  exact bayesEstimator Λ ((invTranspose M).mulVec
    (fun a ↦ ProbabilityTheory.empiricalFreq (fun j (u : Fin M_sim → AZ) ↦ u j) s a))

/-- Definitional unfolding of `mcDelayFilter`. -/
lemma mcDelayFilter_def {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [DecidableEq AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (M_sim : ℕ) (s : Fin M_sim → AZ) :
    mcDelayFilter Λ M M_sim s = bayesEstimator Λ ((invTranspose M).mulVec
      (fun a ↦ ProbabilityTheory.empiricalFreq (fun j (u : Fin M_sim → AZ) ↦ u j) s a)) := by
  unfold mcDelayFilter
  convert rfl

/-- Pointwise evaluation formula for `mcDelayFilter`. -/
@[simp] lemma mcDelayFilter_apply {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [DecidableEq AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (M_sim : ℕ) (s : Fin M_sim → AZ) :
    mcDelayFilter Λ M M_sim s = bayesEstimator Λ ((invTranspose M).mulVec
      (fun a ↦ ProbabilityTheory.empiricalFreq (fun j (u : Fin M_sim → AZ) ↦ u j) s a)) := by
  unfold mcDelayFilter
  convert rfl

private def mcDelayMeasure {AZ : Type*} {n : ℕ} [MeasurableSpace AZ]
    (Q : SequentialProbAssignment AZ) (d M_sim : ℕ) (z : Fin n → AZ) :
    Measure (Fin n → Fin M_sim → AZ) :=
  Measure.pi fun t : Fin n ↦ Measure.pi fun _ : Fin M_sim ↦
    (delayCondPMF Q d t.1
      (fun i : Fin ((t.1 + 1) - d) ↦ z ⟨i.1, by have := t.2; omega⟩)).toMeasure

/-- Canonical conditional Monte Carlo product kernel: given `ω : Ω`, independently draws `M_sim`
i.i.d. samples from `(delayCondPMF Q d t.1 (Z^{t-d} ω)).toMeasure` at each step `t : Fin n`. -/
def mcDelayKernel {Ω AZ : Type*} {n : ℕ} [MeasurableSpace Ω] [Fintype AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    (Z : Fin n → Ω → AZ) (hZ : ∀ t, Measurable (Z t))
    (Q : SequentialProbAssignment AZ) (d M_sim : ℕ) :
    Kernel Ω (Fin n → Fin M_sim → AZ) where
  toFun ω := mcDelayMeasure Q d M_sim (fun i ↦ Z i ω)
  measurable' := (measurable_of_finite (mcDelayMeasure Q d M_sim)).comp (measurable_pi_iff.mpr hZ)

/-- Definitional characterization of `mcDelayKernel`. -/
lemma mcDelayKernel_def {Ω AZ : Type*} {n : ℕ} [MeasurableSpace Ω] [Fintype AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    (Z : Fin n → Ω → AZ) (hZ : ∀ t, Measurable (Z t))
    (Q : SequentialProbAssignment AZ) (d M_sim : ℕ) :
    (mcDelayKernel Z hZ Q d M_sim : Ω → Measure (Fin n → Fin M_sim → AZ)) =
      fun ω ↦ Measure.pi fun t : Fin n ↦ Measure.pi fun _ : Fin M_sim ↦
        (delayCondPMF Q d t.1
          (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by have := t.2; omega⟩ ω)).toMeasure := by
  ext1 ω
  unfold mcDelayKernel mcDelayMeasure
  rfl

/-- Pointwise evaluation of `mcDelayKernel`. -/
@[simp] lemma mcDelayKernel_apply {Ω AZ : Type*} {n : ℕ} [MeasurableSpace Ω] [Fintype AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    (Z : Fin n → Ω → AZ) (hZ : ∀ t, Measurable (Z t))
    (Q : SequentialProbAssignment AZ) (d M_sim : ℕ) (ω : Ω) :
    mcDelayKernel Z hZ Q d M_sim ω =
      Measure.pi fun t : Fin n ↦ Measure.pi fun _ : Fin M_sim ↦
        (delayCondPMF Q d t.1
          (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by have := t.2; omega⟩ ω)).toMeasure := by
  unfold mcDelayKernel mcDelayMeasure
  rfl

/-- `mcDelayKernel` is a Markov kernel at every sample point `ω`. -/
instance instIsMarkovKernelMcDelayKernel {Ω AZ : Type*} {n : ℕ} [MeasurableSpace Ω] [Fintype AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    (Z : Fin n → Ω → AZ) (hZ : ∀ t, Measurable (Z t))
    (Q : SequentialProbAssignment AZ) (d M_sim : ℕ) :
    IsMarkovKernel (mcDelayKernel Z hZ Q d M_sim) where
  isProbabilityMeasure ω := by
    rw [mcDelayKernel_apply]
    infer_instance

end MonteCarloDefs

/-! ### 2. Theorem V.1: General-Space & Product-Extension Bounds -/

section MonteCarloTheorems

private lemma isProb_map' {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → α} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ, measure_univ]⟩

private lemma ae_cond_eq' {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure Ω} {G : Ω → β} (hG : AEMeasurable G μ) (y : β) :
    ∀ᵐ ω ∂(μ[|{ω | G ω = y}]), G ω = y := by
  have hE : NullMeasurableSet {ω | G ω = y} μ := hG.nullMeasurable (measurableSet_singleton y)
  rw [ae_iff, ProbabilityTheory.cond, smul_apply, Measure.restrict_apply₀' hE,
    show ({a | ¬G a = y} ∩ {ω | G ω = y}) = ∅ by ext; simp, measure_empty, smul_zero]

private lemma fiber_mcDelayFilter_sub_le {Ω AX AZ AHat : Type*} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    [Fintype AHat] [Nonempty AHat]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {Xt : Ω → AX} {Zt : Ω → AZ} [hpair : IsDMCPair ν M Xt Zt]
    (q : PMF AZ) {M_sim : ℕ} (hM : 1 ≤ M_sim)
    {W : Ω → Fin M_sim → AZ} (hW : AEMeasurable W ν)
    (h_indep : IndepFun Xt W ν)
    (hW_map : ν.map W = Measure.pi fun _ : Fin M_sim ↦ q.toMeasure) :
    ∫ ω, Λ (Xt ω) (mcDelayFilter Λ M M_sim (W ω)) ∂ν -
      ∫ ω, Λ (Xt ω) (bayesEstimator Λ ((invTranspose M).mulVec fun a ↦ (q a).toReal)) ∂ν ≤
      channelConstC1 M * lossMax Λ *
        ((2 : ℝ) ^ Fintype.card AZ * Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (M_sim : ℝ)) +
          2 * ∑ a : AZ, |probVec ν Zt a - (q a).toReal|) := by
  classical
  let ρ : Measure (Fin M_sim → AZ) := Measure.pi fun _ : Fin M_sim ↦ q.toMeasure
  have hXt : AEMeasurable Xt ν := hpair.aemeasurable_X
  have _ : IsProbabilityMeasure (ν.map Xt) := isProb_map' hXt
  let g : AX × (Fin M_sim → AZ) → ℝ := fun p ↦ Λ p.1 (mcDelayFilter Λ M M_sim p.2)
  have hg_meas : Measurable g := measurable_of_finite g
  have hprod : ν.map (fun ω ↦ (Xt ω, W ω)) = (ν.map Xt).prod ρ := by
    dsimp only [ρ]
    rw [← hW_map]
    exact h_indep.map_prod_eq_prod_map_map hXt hW
  have hI₁ : ∫ ω, Λ (Xt ω) (mcDelayFilter Λ M M_sim (W ω)) ∂ν =
      ∫ s, (∫ ω, Λ (Xt ω) (mcDelayFilter Λ M M_sim s) ∂ν) ∂ρ := by
    change ∫ ω, g (Xt ω, W ω) ∂ν = ∫ s, (∫ ω, g (Xt ω, s) ∂ν) ∂ρ
    rw [← integral_map (hXt.prodMk hW) hg_meas.aestronglyMeasurable, hprod,
      integral_prod_symm g Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    exact integral_map hXt (measurable_of_finite (fun x ↦ g (x, s))).aestronglyMeasurable
  let I₀ : ℝ :=
    ∫ ω, Λ (Xt ω) (bayesEstimator Λ ((invTranspose M).mulVec fun a ↦ (q a).toReal)) ∂ν
  have hI₀ : I₀ = ∫ _s : Fin M_sim → AZ, I₀ ∂ρ := by
    simp [integral_const]
  let fEmp : (Fin M_sim → AZ) → ℝ :=
    empiricalL1Dist (fun j (u : Fin M_sim → AZ) ↦ u j) (fun a ↦ (q a).toReal)
  let c₀ : ℝ := 2 * ∑ a : AZ, |probVec ν Zt a - (q a).toReal|
  let K : ℝ := channelConstC1 M * lossMax Λ
  have hK : 0 ≤ K := mul_nonneg (channelConstC1_nonneg M) (lossMax_nonneg hΛ)
  have hpt : ∀ s : Fin M_sim → AZ,
      (∫ ω, Λ (Xt ω) (mcDelayFilter Λ M M_sim s) ∂ν) - I₀ ≤ K * (fEmp s + c₀) := fun s ↦ by
    let qHat : AZ → ℝ :=
      fun a ↦ ProbabilityTheory.empiricalFreq (fun j (u : Fin M_sim → AZ) ↦ u j) s a
    have hpert := abs_integral_bayesEstimator_invTranspose_sub_le (μ := ν) (M := M) (X := Xt)
      (Z := Zt) hΛ qHat (fun a ↦ (q a).toReal)
    have htri : ∑ a : AZ, |probVec ν Zt a - qHat a| ≤ fEmp s +
        ∑ a : AZ, |probVec ν Zt a - (q a).toReal| := by
      have hterm : ∀ a : AZ,
          |probVec ν Zt a - qHat a| ≤ |qHat a - (q a).toReal| + |probVec ν Zt a - (q a).toReal| :=
        fun a ↦ by
          calc |probVec ν Zt a - qHat a|
              ≤ |probVec ν Zt a - (q a).toReal| + |(q a).toReal - qHat a| :=
                abs_sub_le _ _ _
            _ = |qHat a - (q a).toReal| + |probVec ν Zt a - (q a).toReal| := by
                rw [abs_sub_comm ((q a).toReal) (qHat a), add_comm]
      exact (Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq (Finset.sum_add_distrib)
    rw [mcDelayFilter_apply]
    refine (le_abs_self _).trans (hpert.trans (mul_le_mul_of_nonneg_left ?_ hK))
    change (∑ a : AZ, |probVec ν Zt a - qHat a|) + ∑ a : AZ, |probVec ν Zt a - (q a).toReal| ≤
      fEmp s + c₀
    dsimp only [c₀]
    linarith
  have hsub : (∫ ω, Λ (Xt ω) (mcDelayFilter Λ M M_sim (W ω)) ∂ν) - I₀ ≤
      K * ((∫ s, fEmp s ∂ρ) + c₀) := by
    rw [hI₁, hI₀, ← integral_sub Integrable.of_finite Integrable.of_finite]
    refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
    rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have hEmp : ∫ s, fEmp s ∂ρ ≤
      (2 : ℝ) ^ Fintype.card AZ * Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (M_sim : ℝ)) := by
    refine integral_empiricalL1Dist_le_of_map_eq (μ := ρ) hM
      (fun j ↦ (measurable_pi_apply j).aemeasurable)
      (iIndepFun_pi (fun _ ↦ aemeasurable_id)) fun j ↦ ?_
    exact (measurePreserving_eval (fun _ : Fin M_sim ↦ q.toMeasure) j).map_eq
  exact hsub.trans (mul_le_mul_of_nonneg_left (add_le_add hEmp le_rfl) hK)

/-- General probability-space Monte Carlo delayed filtering excess-loss bound: for delay `1 ≤ d`,
sample count `1 ≤ M_sim`, and a sample array `S` whose conditional law given `Z^{t-d} = h` is
`M_sim` i.i.d. draws from `delayCondPMF Q d t.1 h` independent of `X_t`, the expected excess risk
of `mcDelayFilter` over `optDelayFilter` is bounded by
`Λ_max * (C_2(Π) * √((d / n) * D(P_{Z^n} ‖ Q_{Z^n})) + C_3(Π) / √M_sim)`. -/
theorem monteCarlo_delay_excess_loss_le {Ω AX AZ AHat : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    [Fintype AHat] [Nonempty AHat]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ} [hDMC : IsDMCSeq μ M X Z]
    (Q : SequentialProbAssignment AZ) (hn : 0 < n) {d M_sim : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M_sim)
    (hkl : klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure ≠ ⊤)
    (S : Fin n → Fin M_sim → Ω → AZ) (hS : ∀ t j, AEMeasurable (S t j) μ)
    (h_indep : ∀ (t : Fin n) (h : Fin ((t.1 + 1) - d) → AZ),
      μ {ω | (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω) = h} ≠ 0 →
      IndepFun (X t) (fun ω j ↦ S t j ω)
        (μ[|{ω | (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω) = h}]))
    (hS_map : ∀ (t : Fin n) (h : Fin ((t.1 + 1) - d) → AZ),
      μ {ω | (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω) = h} ≠ 0 →
      (μ[|{ω | (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω) = h}]).map
        (fun ω j ↦ S t j ω) =
        Measure.pi fun _ : Fin M_sim ↦ (delayCondPMF Q d t.1 h).toMeasure) :
    (n : ℝ)⁻¹ * ∑ t : Fin n,
        (∫ ω, Λ (X t ω) (mcDelayFilter Λ M M_sim (fun j ↦ S t j ω)) ∂μ -
          ∫ ω, Λ (X t ω) (optDelayFilter μ Λ X Z d t
            (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ) ≤
      lossMax Λ *
        (channelConstC2 M *
            Real.sqrt ((d : ℝ) / (n : ℝ) *
              (klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure).toReal) +
          channelConstC3 M * (1 / Real.sqrt (M_sim : ℝ))) := by
  classical
  have hZ := hDMC.aemeasurable_Z
  have hX := hDMC.aemeasurable_X
  let K : ℝ := channelConstC1 M * lossMax Λ
  have hK : 0 ≤ K := mul_nonneg (channelConstC1_nonneg M) (lossMax_nonneg hΛ)
  let cMC : ℝ := (2 : ℝ) ^ Fintype.card AZ * Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (M_sim : ℝ))
  have hcMC : 0 ≤ cMC := by positivity
  have hstep : ∀ t : Fin n,
      (∫ ω, Λ (X t ω) (mcDelayFilter Λ M M_sim (fun j ↦ S t j ω)) ∂μ -
        ∫ ω, Λ (X t ω) (spaDelayFilter Λ M Q d t.1
          (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ) ≤
      K * (cMC + 2 * ∑ h : Fin ((t.1 + 1) - d) → AZ,
        μ.real {ω | (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω) = h} *
          ∑ a : AZ, |(delayCondPMF Q d t.1 h a).toReal -
            condProbVec μ (Z t)
              (fun ω (i : Fin ((t.1 + 1) - d)) ↦ Z ⟨i.1, by omega⟩ ω) h a|) := fun t ↦ by
    let G : Ω → Fin ((t.1 + 1) - d) → AZ := fun ω i ↦ Z ⟨i.1, by omega⟩ ω
    let g : ({s : Fin n // s ≠ t} → AZ) → Fin ((t.1 + 1) - d) → AZ := fun u i ↦
      u ⟨⟨i.1, by have hi : i.1 < (t.1 + 1) - d := i.2; have := t.2; omega⟩, fun heq ↦ by
        have hval : i.1 = t.1 := congrArg Fin.val heq
        have hi : i.1 < (t.1 + 1) - d := i.2
        omega⟩
    have hG_eq : G = fun ω ↦ g (fun s ↦ Z s.1 ω) := rfl
    have hG : AEMeasurable G μ := AEMeasurable.of_eval fun i ↦ hZ _
    have hSW : AEMeasurable (fun ω j ↦ S t j ω) μ := AEMeasurable.of_eval (hS t)
    have hF₁ : Integrable (fun ω ↦ Λ (X t ω) (mcDelayFilter Λ M M_sim (fun j ↦ S t j ω))) μ :=
      integrable_comp_of_aemeasurable ((hX t).prodMk hSW)
        fun p ↦ Λ p.1 (mcDelayFilter Λ M M_sim p.2)
    have hF₂ : Integrable (fun ω ↦ Λ (X t ω) (spaDelayFilter Λ M Q d t.1 (G ω))) μ :=
      integrable_comp_of_aemeasurable ((hX t).prodMk hG)
        fun p ↦ Λ p.1 (spaDelayFilter Λ M Q d t.1 p.2)
    rw [integral_eq_sum_cond_fiber hG hF₁, integral_eq_sum_cond_fiber hG hF₂,
      ← Finset.sum_sub_distrib]
    have hsum_prob : ∑ h : Fin ((t.1 + 1) - d) → AZ, μ.real {ω | G ω = h} = 1 := by
      simpa [probVec_apply] using sum_probVec_eq_one hG
    have hfib : ∀ h : Fin ((t.1 + 1) - d) → AZ,
        probVec μ G h * ∫ ω, Λ (X t ω) (mcDelayFilter Λ M M_sim (fun j ↦ S t j ω))
          ∂(μ[|{ω | G ω = h}]) -
        probVec μ G h * ∫ ω, Λ (X t ω) (spaDelayFilter Λ M Q d t.1 (G ω))
          ∂(μ[|{ω | G ω = h}]) ≤
        K * (μ.real {ω | G ω = h} * cMC +
          2 * (μ.real {ω | G ω = h} * ∑ a : AZ, |(delayCondPMF Q d t.1 h a).toReal -
            condProbVec μ (Z t) G h a|)) := fun h ↦ by
      rw [← mul_sub, probVec_apply]
      rcases eq_or_ne (μ {ω | G ω = h}) 0 with hh0 | hh
      · have hr0 : μ.real {ω | G ω = h} = 0 := by simp [Measure.real, hh0]
        simp [hr0]
      · have _ := ProbabilityTheory.cond_isProbabilityMeasure hh
        have _ : IsDMCPair (μ[|{ω | G ω = h}]) M (X t) (Z t) := by
          simpa [hG_eq] using hDMC.cond_other_isDMCPair t g h
        have hae := ae_cond_eq' hG h
        have hspa : ∫ ω, Λ (X t ω) (spaDelayFilter Λ M Q d t.1 (G ω)) ∂(μ[|{ω | G ω = h}]) =
            ∫ ω, Λ (X t ω) (bayesEstimator Λ ((invTranspose M).mulVec
              fun a ↦ (delayCondPMF Q d t.1 h a).toReal)) ∂(μ[|{ω | G ω = h}]) := by
          refine integral_congr_ae (hae.mono fun ω hω ↦ ?_)
          dsimp only
          rw [hω, spaDelayFilter_def]
        rw [hspa]
        have hstep_h := fiber_mcDelayFilter_sub_le (ν := μ[|{ω | G ω = h}]) (M := M) hΛ
          (Xt := X t) (Zt := Z t) (delayCondPMF Q d t.1 h) hM
          (hSW.mono_ac cond_absolutelyContinuous) (h_indep t h hh) (hS_map t h hh)
        rw [probVec_cond_eq_condProbVec (hZ t) G h] at hstep_h
        simp_rw [abs_sub_comm (condProbVec μ (Z t) G h _)] at hstep_h
        refine (mul_le_mul_of_nonneg_left hstep_h measureReal_nonneg).trans_eq ?_
        ring
    refine (Finset.sum_le_sum fun h _ ↦ hfib h).trans_eq ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_prob, one_mul]
    rw [← Finset.mul_sum]
  have hmc_spa : (n : ℝ)⁻¹ * ∑ t : Fin n,
      (∫ ω, Λ (X t ω) (mcDelayFilter Λ M M_sim (fun j ↦ S t j ω)) ∂μ -
        ∫ ω, Λ (X t ω) (spaDelayFilter Λ M Q d t.1
          (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ) ≤
      K * (cMC + 2 * (Real.sqrt 2 * Real.sqrt ((d : ℝ) / (n : ℝ) *
        (klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure).toReal))) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have havg := avg_delay_l1_le_sqrt_klDiv hZ Q hn hd hkl
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hstep t)
      (by positivity)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hlin : (n : ℝ)⁻¹ * (K * ((n : ℝ) * cMC + 2 * ∑ t : Fin n, ∑ h,
          μ.real {ω | (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω) = h} *
            ∑ a : AZ, |(delayCondPMF Q d t.1 h a).toReal -
              condProbVec μ (Z t)
                (fun ω (i : Fin ((t.1 + 1) - d)) ↦ Z ⟨i.1, by omega⟩ ω) h a|)) =
        K * (cMC + 2 * ((n : ℝ)⁻¹ * ∑ t : Fin n, ∑ h,
          μ.real {ω | (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω) = h} *
            ∑ a : AZ, |(delayCondPMF Q d t.1 h a).toReal -
              condProbVec μ (Z t)
                (fun ω (i : Fin ((t.1 + 1) - d)) ↦ Z ⟨i.1, by omega⟩ ω) h a|)) := by
      field_simp [hn_ne]
    rw [hlin]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left havg
      (by norm_num))) hK
  have hdelay := delay_excess_loss_le (μ := μ) (M := M) (X := X) (Z := Z) hΛ Q hn hd hkl
  have hsplit : (n : ℝ)⁻¹ * ∑ t : Fin n,
        (∫ ω, Λ (X t ω) (mcDelayFilter Λ M M_sim (fun j ↦ S t j ω)) ∂μ -
          ∫ ω, Λ (X t ω) (optDelayFilter μ Λ X Z d t
            (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ) =
      ((n : ℝ)⁻¹ * ∑ t : Fin n,
        (∫ ω, Λ (X t ω) (mcDelayFilter Λ M M_sim (fun j ↦ S t j ω)) ∂μ -
          ∫ ω, Λ (X t ω) (spaDelayFilter Λ M Q d t.1
            (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ)) +
      ((n : ℝ)⁻¹ * ∑ t : Fin n,
        (∫ ω, Λ (X t ω) (spaDelayFilter Λ M Q d t.1
          (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ -
          ∫ ω, Λ (X t ω) (optDelayFilter μ Λ X Z d t
            (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsplit]
  refine (add_le_add hmc_spa hdelay).trans_eq ?_
  dsimp only [K, cMC]
  rw [channelConstC1_def, channelConstC2_def, channelConstC3_def]
  ring

/-- Canonical product-extension Monte Carlo delayed filtering excess-loss bound: under the exact
DMC sequence hypotheses of `delay_excess_loss_le` together with `Measurable (Z t)` and
`1 ≤ M_sim`, evaluating `mcDelayFilter` on samples drawn from the canonical product kernel
`mcDelayKernel Z hZ_meas Q d M_sim` satisfies the delayed Monte Carlo excess-loss bound with zero
extra independence assumptions. -/
theorem monteCarlo_delay_excess_loss_le_prod {Ω AX AZ AHat : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [MeasurableSingletonClass AX]
    [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
    [Fintype AHat] [Nonempty AHat]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ} [hDMC : IsDMCSeq μ M X Z]
    (hZ_meas : ∀ t, Measurable (Z t))
    (Q : SequentialProbAssignment AZ) (hn : 0 < n) {d M_sim : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M_sim)
    (hkl : klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure ≠ ⊤) :
    (n : ℝ)⁻¹ * ∑ t : Fin n,
        (∫ p, Λ (X t p.1) (mcDelayFilter Λ M M_sim (p.2 t))
            ∂(μ ⊗ₘ mcDelayKernel Z hZ_meas Q d M_sim) -
          ∫ ω, Λ (X t ω) (optDelayFilter μ Λ X Z d t
            (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ) ≤
      lossMax Λ *
        (channelConstC2 M *
            Real.sqrt ((d : ℝ) / (n : ℝ) *
              (klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure).toReal) +
          channelConstC3 M * (1 / Real.sqrt (M_sim : ℝ))) := by
  classical
  let κ := mcDelayKernel Z hZ_meas Q d M_sim
  let ν : Measure (Ω × (Fin n → Fin M_sim → AZ)) := μ ⊗ₘ κ
  let X' : Fin n → (Ω × (Fin n → Fin M_sim → AZ)) → AX := fun t p ↦ X t p.1
  let Z' : Fin n → (Ω × (Fin n → Fin M_sim → AZ)) → AZ := fun t p ↦ Z t p.1
  let S' : Fin n → Fin M_sim → (Ω × (Fin n → Fin M_sim → AZ)) → AZ := fun t j p ↦ p.2 t j
  have hfst : MeasurePreserving Prod.fst ν μ := ⟨measurable_fst, Measure.fst_compProd μ κ⟩
  have hDMC' : IsDMCSeq ν M X' Z' :=
    { aemeasurable_X := fun t ↦
        (hDMC.aemeasurable_X t).comp_quasiMeasurePreserving hfst.quasiMeasurePreserving
      aemeasurable_Z := fun t ↦ ((hZ_meas t).comp measurable_fst).aemeasurable
      joint_prob := fun x z ↦ by
        let E : Set Ω := {ω | (∀ t, X t ω = x t) ∧ (∀ t, Z t ω = z t)}
        have hEX_null : NullMeasurableSet {ω | ∀ t, X t ω = x t} μ := by
          simpa [funext_iff] using nullMeasurable_pi_eq hDMC.aemeasurable_X x
        have hEZ_null : NullMeasurableSet {ω | ∀ t, Z t ω = z t} μ := by
          simpa [funext_iff] using nullMeasurable_pi_eq hDMC.aemeasurable_Z z
        have hE_null : NullMeasurableSet E μ := hEX_null.inter hEZ_null
        have hpre : {p : Ω × (Fin n → Fin M_sim → AZ) |
            (∀ t, X' t p = x t) ∧ (∀ t, Z' t p = z t)} = Prod.fst ⁻¹' E := rfl
        have hpreX : {p : Ω × (Fin n → Fin M_sim → AZ) | ∀ t, X' t p = x t} =
            Prod.fst ⁻¹' {ω | ∀ t, X t ω = x t} := rfl
        rw [hpre, hpreX, Measure.real, Measure.real, hfst.measure_preimage hE_null,
          hfst.measure_preimage hEX_null]
        exact hDMC.joint_prob x z }
  have hmap_Z : ν.map (fun p i ↦ Z' i p) = μ.map (fun ω i ↦ Z i ω) := by
    change ν.map ((fun ω i ↦ Z i ω) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_iff.mpr hZ_meas) measurable_fst, hfst.map_eq]
  have hS' : ∀ t j, AEMeasurable (S' t j) ν := fun t j ↦
    Measurable.aemeasurable
      ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp measurable_snd))
  have hopt_eq : ∀ t : Fin n,
      ∫ ω, Λ (X t ω) (optDelayFilter μ Λ X Z d t
        (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ =
      ∫ p, Λ (X' t p) (optDelayFilter ν Λ X' Z' d t
        (fun i : Fin ((t.1 + 1) - d) ↦ Z' ⟨i.1, by omega⟩ p)) ∂ν := fun t ↦ by
    let G : Ω → Fin ((t.1 + 1) - d) → AZ := fun ω i ↦ Z ⟨i.1, by omega⟩ ω
    let G' : (Ω × (Fin n → Fin M_sim → AZ)) → Fin ((t.1 + 1) - d) → AZ :=
      fun p i ↦ Z' ⟨i.1, by omega⟩ p
    have hcond : condProbVec ν (X' t) G' = condProbVec μ (X t) G := by
      ext h x
      have hnum : NullMeasurableSet {ω | X t ω = x ∧ G ω = h} μ :=
        ((hDMC.aemeasurable_X t).nullMeasurable (measurableSet_singleton x)).inter
          (nullMeasurable_pi_eq (fun i ↦ hDMC.aemeasurable_Z ⟨i.1, by omega⟩) h)
      have hden : NullMeasurableSet {ω | G ω = h} μ :=
        nullMeasurable_pi_eq (fun i ↦ hDMC.aemeasurable_Z ⟨i.1, by omega⟩) h
      have hpre1 : {p | X' t p = x ∧ G' p = h} = Prod.fst ⁻¹' {ω | X t ω = x ∧ G ω = h} := rfl
      have hpre2 : {p | G' p = h} = Prod.fst ⁻¹' {ω | G ω = h} := rfl
      rw [condProbVec_apply, condProbVec_apply, hpre1, hpre2, Measure.real, Measure.real,
        Measure.real, Measure.real, hfst.measure_preimage hnum, hfst.measure_preimage hden]
    have hopt_fn : optDelayFilter ν Λ X' Z' d t = optDelayFilter μ Λ X Z d t := by
      ext h
      simp only [optDelayFilter_def]
      exact congrArg (bayesEstimator Λ) (congrFun hcond h)
    rw [hopt_fn]
    let φ : Ω → AX × (Fin ((t.1 + 1) - d) → AZ) := fun ω ↦ (X t ω, G ω)
    have hφ : AEMeasurable φ μ :=
      (hDMC.aemeasurable_X t).prodMk (AEMeasurable.of_eval fun i ↦ hDMC.aemeasurable_Z _)
    have hcomp : AEStronglyMeasurable
        (fun ω ↦ Λ (X t ω) (optDelayFilter μ Λ X Z d t (G ω))) μ :=
      (integrable_comp_of_aemeasurable hφ
        fun q ↦ Λ q.1 (optDelayFilter μ Λ X Z d t q.2)).aestronglyMeasurable
    have hint := integral_map (μ := ν) (φ := Prod.fst) measurable_fst.aemeasurable
      (f := fun ω ↦ Λ (X t ω) (optDelayFilter μ Λ X Z d t (G ω)))
      (hfst.map_eq.symm ▸ hcomp)
    rw [hfst.map_eq] at hint
    exact hint
  have hfib : ∀ (t : Fin n) (h : Fin ((t.1 + 1) - d) → AZ),
      ν {p | (fun i : Fin ((t.1 + 1) - d) ↦ Z' ⟨i.1, by omega⟩ p) = h} ≠ 0 →
      IndepFun (X' t) (fun p j ↦ S' t j p)
          (ν[|{p | (fun i : Fin ((t.1 + 1) - d) ↦ Z' ⟨i.1, by omega⟩ p) = h}]) ∧
        (ν[|{p | (fun i : Fin ((t.1 + 1) - d) ↦ Z' ⟨i.1, by omega⟩ p) = h}]).map
            (fun p j ↦ S' t j p) =
          Measure.pi fun _ : Fin M_sim ↦ (delayCondPMF Q d t.1 h).toMeasure := fun t h hh ↦ by
    let E : Set Ω := {ω | (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω) = h}
    let A : Set (Ω × (Fin n → Fin M_sim → AZ)) := Prod.fst ⁻¹' E
    let W : (Ω × (Fin n → Fin M_sim → AZ)) → Fin M_sim → AZ := fun p j ↦ S' t j p
    let ρ : Measure (Fin M_sim → AZ) :=
      Measure.pi fun _ : Fin M_sim ↦ (delayCondPMF Q d t.1 h).toMeasure
    have hE_meas : MeasurableSet E :=
      (measurable_pi_iff.mpr fun i : Fin ((t.1 + 1) - d) ↦ hZ_meas ⟨i.1, by omega⟩)
        (measurableSet_singleton h)
    have hA_meas : MeasurableSet A := measurable_fst hE_meas
    have hA_eq : {p | (fun i : Fin ((t.1 + 1) - d) ↦ Z' ⟨i.1, by omega⟩ p) = h} = A := rfl
    rw [hA_eq] at hh ⊢
    have hνA_eq : ν A = μ E := hfst.measure_preimage hE_meas.nullMeasurableSet
    have hμE_ne : μ E ≠ 0 := by rwa [← hνA_eq]
    let X₀ : Ω → AX := (hDMC.aemeasurable_X t).mk (X t)
    have hX₀_meas : Measurable X₀ := (hDMC.aemeasurable_X t).measurable_mk
    have hX₀_ae : X₀ =ᵐ[μ] X t := (hDMC.aemeasurable_X t).ae_eq_mk.symm
    have hX₀_ae' : (fun p ↦ X₀ p.1) =ᵐ[ν[|A]] X' t := by
      have h1 : (fun p ↦ X₀ p.1) =ᵐ[ν] X' t :=
        hfst.quasiMeasurePreserving.ae_eq_comp hX₀_ae
      exact cond_absolutelyContinuous h1
    have hW_meas : Measurable W := (measurable_pi_apply t).comp measurable_snd
    have hprod_cell : ∀ (s : Set AX) (T : Set (Fin M_sim → AZ)),
        MeasurableSet s → MeasurableSet T →
        ν (A ∩ ((fun p ↦ X₀ p.1) ⁻¹' s ∩ W ⁻¹' T)) = μ (E ∩ X₀ ⁻¹' s) * ρ T :=
      fun s T hs hT ↦ by
        have hset : A ∩ ((fun p ↦ X₀ p.1) ⁻¹' s ∩ W ⁻¹' T) =
            (E ∩ X₀ ⁻¹' s) ×ˢ (Function.eval t ⁻¹' T) := by
          ext ⟨ω, u⟩
          simp only [A, W, S', Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, and_assoc]
        rw [hset, Measure.compProd_apply_prod (hE_meas.inter (hX₀_meas hs))
          ((measurable_pi_apply t) hT)]
        have hκ_eq : ∀ ω ∈ E ∩ X₀ ⁻¹' s, κ ω (Function.eval t ⁻¹' T) = ρ T := fun ω hω ↦ by
          have hωE : (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω) = h := hω.1
          rw [mcDelayKernel_apply]
          have hmp := measurePreserving_eval (fun t' : Fin n ↦ Measure.pi fun _ : Fin M_sim ↦
            (delayCondPMF Q d t'.1
              (fun i : Fin ((t'.1 + 1) - d) ↦ Z ⟨i.1, by have := t'.2; omega⟩ ω)).toMeasure) t
          rw [hmp.measure_preimage hT.nullMeasurableSet]
          congr 2
          ext a
          rw [hωE]
        rw [setLIntegral_congr_fun (hE_meas.inter (hX₀_meas hs)) hκ_eq,
          setLIntegral_const, mul_comm]
    have hmap_W : (ν[|A]).map W = ρ := by
      refine Measure.ext fun T hT ↦ ?_
      have hcell := hprod_cell Set.univ T MeasurableSet.univ hT
      simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter] at hcell
      rw [Measure.map_apply hW_meas hT, cond_apply hA_meas, hcell, hνA_eq, ← mul_assoc,
        ENNReal.inv_mul_cancel hμE_ne (measure_ne_top μ E), one_mul]
    have hind_X₀ : IndepFun (fun p ↦ X₀ p.1) W (ν[|A]) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s T hs hT
      have hST := hprod_cell s T hs hT
      have hS := hprod_cell s Set.univ hs MeasurableSet.univ
      have hT' := hprod_cell Set.univ T MeasurableSet.univ hT
      simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter, measure_univ, mul_one] at hS hT'
      rw [cond_apply hA_meas, cond_apply hA_meas, cond_apply hA_meas, hST, hS, hT', hνA_eq,
        ← mul_assoc (μ E)⁻¹ (μ E) (ρ T), ENNReal.inv_mul_cancel hμE_ne (measure_ne_top μ E),
        one_mul, mul_assoc]
    exact ⟨hind_X₀.congr hX₀_ae' (ae_eq_refl W), hmap_W⟩
  have hmc := monteCarlo_delay_excess_loss_le (μ := ν) (M := M) (X := X') (Z := Z') hΛ Q hn hd hM
    (hmap_Z ▸ hkl) S' hS' (fun t h hh ↦ (hfib t h hh).1) (fun t h hh ↦ (hfib t h hh).2)
  rw [hmap_Z] at hmc
  refine le_trans ?_ hmc
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
  rw [hopt_eq t]

end MonteCarloTheorems

/-! ### 3. Joint Non-Vacuity Witness on the Section VI.F Markov-DMC System -/

section NonVacuityWitness

/-- Coordinate noisy observation `markovNoisyProc t` is measurable. -/
lemma measurable_markovNoisyProc (t : ℕ) : Measurable (markovNoisyProc t) := by
  have h : markovNoisyProc t = fun ω ↦ (ω t).2 := funext (markovNoisyProc_apply t)
  rw [h]
  exact measurable_snd.comp (measurable_pi_apply t)

/-- Joint non-vacuity witness instantiating the stationary binary Markov-DMC process
`(markovCleanProc, markovNoisyProc)` with `p = 1 / 4`, the invertible `3 × 3` additive-noise
channel `markovExperimentChannel`, squared-error state loss
`Λ x xHat = (markovStateVal x - markovStateVal xHat) ^ 2`, and uniform SPA `Q`, jointly
satisfying `IsProbabilityMeasure`, `IsInvertibleChannel`, `IsDMCSeq`, `IsHMMSeq`, strict
non-independence (`¬ IndepFun`), strictly positive constants (`lossMax`, `C₂`, `C₃`), finite
KL divergence, and the Monte Carlo delayed excess-loss bound for all `n ≥ 2`, `1 ≤ d`,
`1 ≤ M_sim`. -/
theorem markovDMC_monteCarlo_joint_witness {n d M_sim : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hM : 1 ≤ M_sim) :
    let μ := binaryMarkovDMCLaw (1 / 4) (by norm_num) (by norm_num)
    let M := markovExperimentChannel
    let Λ : Fin 3 → Fin 3 → ℝ := fun x xHat ↦ (markovStateVal x - markovStateVal xHat) ^ 2
    let X : Fin n → (ℕ → Fin 3 × Fin 3) → Fin 3 := fun t ω ↦ markovCleanProc t.1 ω
    let Z : Fin n → (ℕ → Fin 3 × Fin 3) → Fin 3 := fun t ω ↦ markovNoisyProc t.1 ω
    let Q : SequentialProbAssignment (Fin 3) := fun _ _ ↦ PMF.uniformFintype (Fin 3)
    have hZ : ∀ t, Measurable (Z t) := fun t ↦ measurable_markovNoisyProc t.1
    IsProbabilityMeasure μ ∧
      IsInvertibleChannel M ∧
      IsDMCSeq μ M X Z ∧
      IsHMMSeq μ binaryMarkovInit (binaryMarkovTransition (1 / 4)) M X Z ∧
      ¬ IndepFun (markovCleanProc 0) (markovCleanProc 1) μ ∧
      0 < lossMax Λ ∧
      0 < channelConstC2 M ∧
      0 < channelConstC3 M ∧
      klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure ≠ ⊤ ∧
      (n : ℝ)⁻¹ * ∑ t : Fin n,
        (∫ p, Λ (X t p.1) (mcDelayFilter Λ M M_sim (p.2 t))
            ∂(μ ⊗ₘ mcDelayKernel Z hZ Q d M_sim) -
          ∫ ω, Λ (X t ω) (optDelayFilter μ Λ X Z d t
            (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ) ≤
        lossMax Λ *
          (channelConstC2 M *
              Real.sqrt ((d : ℝ) / (n : ℝ) *
                (klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure).toReal) +
            channelConstC3 M * (1 / Real.sqrt (M_sim : ℝ))) := by
  intro μ M Λ X Z Q hZ
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_binaryMarkovDMCLaw _ _ _
  have hinv : IsInvertibleChannel M := instIsInvertibleChannelMarkovExperiment
  have hdmc : IsDMCSeq μ M X Z :=
    (isDMCProcess_binaryMarkovDMC (1 / 4) (by norm_num) (by norm_num)).toIsDMCSeq n
  have hhmm : IsHMMSeq μ binaryMarkovInit (binaryMarkovTransition (1 / 4)) M X Z :=
    isHMMSeq_binaryMarkovDMC (1 / 4) (by norm_num) (by norm_num) n
  have hΛ : ∀ x xHat, 0 ≤ Λ x xHat := fun _ _ ↦ sq_nonneg _
  have hloss_pos : 0 < lossMax Λ := by
    have h02 : Λ 0 2 = 4 := by
      dsimp only [Λ]
      rw [markovStateVal_def]
      norm_num
    have hle := le_lossMax Λ (0 : Fin 3) (2 : Fin 3)
    linarith
  have hit_pos : 0 < invTransposeMax M := by
    have h1 := one_le_invTransposeMax_mul_col_sum (M := M) (0 : Fin 3)
    have hsum_nn : 0 ≤ ∑ x : Fin 3, |M x 0| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    by_contra! hle
    nlinarith
  have hC2_pos : 0 < channelConstC2 M := by
    rw [channelConstC2_def]
    positivity
  have hC3_pos : 0 < channelConstC3 M := by
    rw [channelConstC3_def]
    positivity
  have hQ_pos : ∀ z : Fin n → Fin 3, 0 < jointPMF Q n z := fun z ↦ by
    rw [jointPMF_eq_prod, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    change PMF.uniformFintype (Fin 3) (z i) ≠ 0
    rw [PMF.uniformFintype_apply]
    simp
  have hkl : klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure ≠ ⊤ :=
    klDiv_jointPMF_ne_top_of_pos hQ_pos _
  exact ⟨hprob, hinv, hdmc, hhmm, not_indepFun_binaryMarkovDMC, hloss_pos, hC2_pos, hC3_pos, hkl,
    monteCarlo_delay_excess_loss_le_prod (μ := μ) (M := M) hΛ hZ Q (by omega) hd hM hkl⟩

end NonVacuityWitness

end

end Papers.arxiv_2501_10609
