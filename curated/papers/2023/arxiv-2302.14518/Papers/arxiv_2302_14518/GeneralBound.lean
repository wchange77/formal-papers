module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Issa, Amedeo Roberto Esposito,
   Michael Gastpar, "Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal
   Leakage", arXiv:2302.14518 (v1), https://arxiv.org/abs/2302.14518. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.MaximalLeakage
public import Papers.arxiv_2302_14518.Defs
public import Papers.arxiv_2302_14518.Markov

import TauCeti.Probability.Concentration.SubgaussianTail

/-!
# General Maximal Leakage Bound and Sub-Gaussian Generalization Tail

This module formalizes Section 2.4 (Proposition 3, `main.tex:253-260`), Section 3's
monotonicity remark in $p$ (`main.tex:341`), and Section 2.1's high-probability generalization
error bound (Eq. (12), `main.tex:194-196`, citing Esposito, Gastpar, and Issa) from Issa,
Esposito, and Gastpar, *Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal
Leakage*:

* `NoisyIterativeAlgorithm.maximalLeakage_output_le` and
  `NoisyIterativeAlgorithm.toReal_maximalLeakage_output_le`: Proposition 3,
  bounding $\mathcal{L}(S \to W_{\mathrm{out}})$ by
  $\sum_{t=1}^T \log\bigl(f_t(0) V_p(d, \eta_t L) + h(d, p, f_t, \eta_t L)\bigr)$ via the
  Markov chain $S - Z^T - W^{T+1}$, the chain rule for maximal leakage, and the reference-density
  supremum bound.
* `sum_log_propGeneralBound_mono_p` and `NoisyIterativeAlgorithm.maximalLeakage_output_le_of_le_p`:
  monotonicity of Proposition 3's upper bound with respect to the norm exponent $p$.
* `prob_abs_generalizationError_ge_le` and
  `NoisyIterativeAlgorithm.prob_abs_generalizationError_ge_le`: high-probability sub-Gaussian
  generalization bound
  $\mathbb{P}(|\mathrm{gen\text{-}err}_{P_Z}(W_{\mathrm{out}}, S)| \ge t) \le
  2 \exp\bigl(-(n t^2 / (2 \sigma^2) - \mathcal{L}(S \to W_{\mathrm{out}}))\bigr)$
  and its instantiation for noisy iterative algorithms.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_14518

/-! ### 1. Kernel and Maximal Leakage Plumbing -/

private lemma isProbabilityMeasure_map_of_measurable {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ] {f : A → B}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by simp [Measure.map_apply hf .univ]⟩

private lemma maximalLeakage_congr_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {κ₁ κ₂ : ProbabilityTheory.Kernel X Y} [ProbabilityTheory.IsMarkovKernel κ₁]
    [ProbabilityTheory.IsMarkovKernel κ₂] (h : κ₁ =ᵐ[μ] κ₂) :
    InformationTheory.maximalLeakage μ κ₁ = InformationTheory.maximalLeakage μ κ₂ := by
  have hcomp : μ ⊗ₘ κ₁ = μ ⊗ₘ κ₂ := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht,
      ← lintegral_indicator hs, ← lintegral_indicator hs]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with x hx
    by_cases hxs : x ∈ s <;> simp [hxs, hx]
  rw [InformationTheory.maximalLeakage_def, InformationTheory.sibsonMutualInfo_def ⊤,
    InformationTheory.maximalLeakage_def, InformationTheory.sibsonMutualInfo_def ⊤, hcomp]

private lemma condDistrib_map_ae_eq {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} (hX : Measurable X) {Y : Ω → β} (hY : Measurable Y)
    {ψ : β → γ} (hψ : Measurable ψ) :
    condDistrib (fun ω => ψ (Y ω)) X P =ᵐ[P.map X] (condDistrib Y X P).map ψ := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX (hψ.comp hY) ?_
  refine Measure.ext_prod fun {s t} hs ht => ?_
  have hpre : (fun ω => (X ω, (ψ ∘ Y) ω)) ⁻¹' (s ×ˢ t) =
      (fun ω => (X ω, Y ω)) ⁻¹' (s ×ˢ (ψ ⁻¹' t)) := by
    ext ω
    simp
  rw [Measure.map_apply (hX.prodMk (hψ.comp hY)) (hs.prod ht), hpre,
    ← Measure.map_apply (hX.prodMk hY) (hs.prod (hψ ht)),
    ← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
    Measure.compProd_apply_prod hs (hψ ht), Measure.compProd_apply_prod hs ht]
  refine setLIntegral_congr_fun hs fun x _ => ?_
  rw [ProbabilityTheory.Kernel.map_apply' _ hψ _ ht]

private def finSnocVec {d k : ℕ}
    (q : (Fin (k + 1) → (Fin d → ℝ)) × (Fin d → ℝ)) :
    Fin (k + 2) → (Fin d → ℝ) :=
  Fin.snoc (α := fun _ : Fin (k + 2) => (Fin d → ℝ)) q.1 q.2

private lemma measurable_finSnocVec {d k : ℕ} :
    Measurable (finSnocVec (d := d) (k := k)) := by
  refine Measurable.of_eval fun j => ?_
  refine Fin.lastCases ?_ ?_ j
  · simpa [finSnocVec] using measurable_snd
  · intro i
    have hcomp :
        (fun q : (Fin (k + 1) → (Fin d → ℝ)) × (Fin d → ℝ) =>
          finSnocVec q i.castSucc) = fun q => q.1 i := by
      ext q
      simp [finSnocVec, Fin.snoc_castSucc]
    rw [hcomp]
    exact (measurable_pi_apply i).comp measurable_fst

private lemma compProd_compProd_assoc {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ₁ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ₁]
    (κ₂ : ProbabilityTheory.Kernel (α × β) γ) [ProbabilityTheory.IsMarkovKernel κ₂] :
    ((μ₀ ⊗ₘ κ₁) ⊗ₘ κ₂).map (fun p : (α × β) × γ => (p.1.1, (p.1.2, p.2))) =
      μ₀ ⊗ₘ (κ₁ ⊗ₖ κ₂) := by
  let f_assoc : (α × β) × γ → α × (β × γ) := fun p => (p.1.1, (p.1.2, p.2))
  have hf_meas : Measurable f_assoc :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let : IsProbabilityMeasure (((μ₀ ⊗ₘ κ₁) ⊗ₘ κ₂).map f_assoc) :=
    isProbabilityMeasure_map_of_measurable _ hf_meas
  refine Measure.ext_prod fun {A BC} hA hBC => ?_
  have hE' : MeasurableSet (f_assoc ⁻¹' (A ×ˢ BC)) := hf_meas (hA.prod hBC)
  have hm_inner : Measurable fun p : α × β => κ₂ p (Prod.mk p ⁻¹' (f_assoc ⁻¹' (A ×ˢ BC))) := by
    convert Measurable.lintegral_kernel_prod_right' (κ := κ₂) (measurable_one.indicator hE') using 1
    ext p
    exact (lintegral_indicator_one (measurable_prodMk_left hE')).symm
  rw [Measure.map_apply hf_meas (hA.prod hBC), Measure.compProd_apply hE',
    Measure.compProd_apply_prod hA hBC, Measure.lintegral_compProd hm_inner]
  have h_outer : ∀ a : α,
      (∫⁻ b, κ₂ (a, b) (Prod.mk (a, b) ⁻¹' (f_assoc ⁻¹' (A ×ˢ BC))) ∂(κ₁ a)) =
        A.indicator (fun a => ((κ₁ ⊗ₖ κ₂) a) BC) a := by
    intro a
    by_cases ha : a ∈ A
    · simp only [ha, indicator_of_mem]
      rw [ProbabilityTheory.Kernel.compProd_apply hBC κ₁ κ₂ a]
      refine lintegral_congr fun b => ?_
      congr 1
      ext c
      simp [f_assoc, ha]
    · simp only [ha, not_false_eq_true, indicator_of_notMem]
      have hempty : ∀ b, Prod.mk (a, b) ⁻¹' (f_assoc ⁻¹' (A ×ˢ BC)) = ∅ := by
        intro b
        ext c
        simp [f_assoc, ha]
      simp [hempty]
  simp_rw [h_outer]
  exact lintegral_indicator hA _

/-! ### 2. Proposition 3: General Maximal Leakage Bound -/

/-- Extended-real logarithm on $\mathbb{R}_{\ge 0}^\infty$ sending `⊤ ↦ ⊤` and finite `x` to
`ENNReal.ofReal (Real.log x.toReal)`. -/
@[expose] noncomputable def ennLog (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (Real.log x.toReal)

theorem ennLog_top : ennLog ⊤ = ⊤ := by
  simp [ennLog]

theorem ennLog_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ennLog (ENNReal.ofReal r) = ENNReal.ofReal (Real.log r) := by
  simp [ennLog, ENNReal.toReal_ofReal hr]

/-- Extended-real one-step upper-bound functional
$f_t(0) V_p(d, \eta_t L) + h_\infty(d, p, f_t, \eta_t L) \in \mathbb{R}_{\ge 0}^\infty$ in
Proposition 3. -/
@[expose] noncomputable def ennPropGeneralStepTerm {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) : ℝ≥0∞ :=
  ENNReal.ofReal (alg.f t 0 * lpBallVolume d alg.p (alg.η t * alg.L)) +
    ennBallLeakageIntegral d alg.p (alg.f t) (alg.η t * alg.L)

/-- Real-valued one-step upper-bound term
$f_t(0) V_p(d, \eta_t L) + h(d, p, f_t, \eta_t L)$ in Proposition 3. -/
@[expose] noncomputable def propGeneralStepTerm {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) : ℝ :=
  alg.f t 0 * lpBallVolume d alg.p (alg.η t * alg.L) +
    ballLeakageIntegral d alg.p (alg.f t) (alg.η t * alg.L)

theorem propGeneralStepTerm_def {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) :
    propGeneralStepTerm alg t =
      alg.f t 0 * lpBallVolume d alg.p (alg.η t * alg.L) +
        ballLeakageIntegral d alg.p (alg.f t) (alg.η t * alg.L) :=
  rfl

theorem ennPropGeneralStepTerm_eq_ofReal {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T)
    (hf_int : Integrable
      (fun w => ⨆ x : lpBall d alg.p 0 (alg.η t * alg.L), alg.f t (w - x.1)) volume) :
    ennPropGeneralStepTerm alg t = ENNReal.ofReal (propGeneralStepTerm alg t) := by
  let r : ℝ := alg.η t * alg.L
  have hr : 0 ≤ r := mul_nonneg (alg.stepSize_nonneg t) alg.assumption2.1
  have h1_nn : 0 ≤ alg.f t 0 * lpBallVolume d alg.p r :=
    mul_nonneg ((alg.noise_density t).2.1 0) (lpBallVolume_nonneg d alg.p r)
  have hnonneg : ∀ w ∈ (lpBall d alg.p 0 r)ᶜ,
      0 ≤ ⨆ x : lpBall d alg.p 0 r, alg.f t (w - x.1) := by
    intro w _
    have : Nonempty (lpBall d alg.p 0 r) := ⟨⟨0, self_mem_lpBall hr⟩⟩
    exact Real.iSup_nonneg fun x => (alg.noise_density t).2.1 _
  have h2_nn : 0 ≤ ballLeakageIntegral d alg.p (alg.f t) r :=
    setIntegral_nonneg (measurableSet_lpBall d alg.p 0 r).compl hnonneg
  rw [ennPropGeneralStepTerm, propGeneralStepTerm_def,
    ennBallLeakageIntegral_eq_ofReal_ballLeakageIntegral hnonneg hf_int.integrableOn,
    ← ENNReal.ofReal_add h1_nn h2_nn]

namespace NoisyIterativeAlgorithm

variable {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
  [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
  [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]

private noncomputable def stepTrajectoryKernel (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (k : ℕ) (hk : k < T) :
    ProbabilityTheory.Kernel ((Fin T → ℬ) × (Fin (k + 1) → (Fin d → ℝ))) (Fin d → ℝ) :=
  (alg.stepKernel ⟨k, hk⟩).comap
    (fun p => (p.2 ⟨k, Nat.lt_succ_self k⟩, p.1 ⟨k, hk⟩))
    (((measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).comp measurable_snd).prodMk
      ((measurable_pi_apply (⟨k, hk⟩ : Fin T)).comp measurable_fst))

private instance instIsMarkovKernel_stepTrajectoryKernel
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (k : ℕ) (hk : k < T) :
    ProbabilityTheory.IsMarkovKernel (stepTrajectoryKernel alg k hk) :=
  ProbabilityTheory.Kernel.IsMarkovKernel.comap _ _

private noncomputable def iteratePrefixKernel (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) :
    (k : ℕ) → k ≤ T → ProbabilityTheory.Kernel (Fin T → ℬ) (Fin (k + 1) → (Fin d → ℝ))
  | 0, _ =>
    ProbabilityTheory.Kernel.const (Fin T → ℬ)
      ((P.map (alg.W 0)).map (fun w₀ (_ : Fin 1) => w₀))
  | k + 1, hk =>
    ((iteratePrefixKernel alg k (Nat.le_of_succ_le hk)) ⊗ₖ
      stepTrajectoryKernel alg k (Nat.lt_of_succ_le hk)).map finSnocVec

private instance instIsMarkovKernel_iteratePrefixKernel
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (k : ℕ) (hk : k ≤ T) :
    ProbabilityTheory.IsMarkovKernel (iteratePrefixKernel alg k hk) := by
  induction k with
  | zero =>
    have : IsProbabilityMeasure (P.map (alg.W 0)) :=
      isProbabilityMeasure_map_of_measurable P (alg.measurable_W 0)
    have : IsProbabilityMeasure ((P.map (alg.W 0)).map (fun w₀ (_ : Fin 1) => w₀)) :=
      isProbabilityMeasure_map_of_measurable (P.map (alg.W 0))
        (Measurable.of_eval fun _ => measurable_id)
    rw [iteratePrefixKernel]
    infer_instance
  | succ k ih =>
    have := ih (Nat.le_of_succ_le hk)
    rw [iteratePrefixKernel]
    exact ProbabilityTheory.Kernel.IsMarkovKernel.map _ measurable_finSnocVec

private lemma joint_batch_iteratePrefix_eq_compProd
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    (k : ℕ) (hk : k ≤ T) :
    P.map (fun ω => ((alg.S ω, fun s : Fin T => alg.Z s ω),
        prefixIterates alg.W ⟨k, Nat.lt_succ_of_le hk⟩ ω)) =
      (P.map (fun ω => (alg.S ω, fun s : Fin T => alg.Z s ω))) ⊗ₘ
        ((iteratePrefixKernel alg k hk).comap Prod.snd measurable_snd) := by
  let SZ : Ω → (Fin n → 𝒵) × (Fin T → ℬ) := fun ω => (alg.S ω, fun s : Fin T => alg.Z s ω)
  have hSZ : Measurable SZ := alg.measurable_S.prodMk (Measurable.of_eval alg.measurable_Z)
  have : IsProbabilityMeasure (P.map SZ) := isProbabilityMeasure_map_of_measurable P hSZ
  induction k with
  | zero =>
    have hW0_SZ : IndepFun (alg.W 0) SZ P := hW0.comp measurable_id measurable_swap
    have h_prod : P.map (fun ω => (SZ ω, alg.W 0 ω)) = (P.map SZ).prod (P.map (alg.W 0)) :=
      hW0_SZ.symm.map_prod_eq_prod_map_map hSZ.aemeasurable (alg.measurable_W 0).aemeasurable
    let lift0 : (Fin d → ℝ) → (Fin 1 → (Fin d → ℝ)) := fun w₀ _ => w₀
    have hlift0 : Measurable lift0 := Measurable.of_eval fun _ => measurable_id
    have h_pref0 :
        prefixIterates alg.W ⟨0, Nat.lt_succ_of_le hk⟩ = fun ω => lift0 (alg.W 0 ω) := by
      ext ω i
      fin_cases i
      rfl
    have h_map_prod : P.map (fun ω => (SZ ω, lift0 (alg.W 0 ω))) =
        (P.map SZ).prod ((P.map (alg.W 0)).map lift0) := by
      have heq : (fun ω => (SZ ω, lift0 (alg.W 0 ω))) =
          Prod.map id lift0 ∘ (fun ω => (SZ ω, alg.W 0 ω)) := rfl
      rw [heq, ← Measure.map_map (measurable_id.prodMap hlift0) (hSZ.prodMk (alg.measurable_W 0)),
        h_prod]
      let : IsProbabilityMeasure (P.map (alg.W 0)) :=
        isProbabilityMeasure_map_of_measurable P (alg.measurable_W 0)
      let : IsProbabilityMeasure ((P.map (alg.W 0)).map lift0) :=
        isProbabilityMeasure_map_of_measurable _ hlift0
      refine Measure.ext_prod fun {A B} hA hB => ?_
      have hpre : Prod.map (id : (Fin n → 𝒵) × (Fin T → ℬ) → _) lift0 ⁻¹' (A ×ˢ B) =
          A ×ˢ (lift0 ⁻¹' B) := by ext ⟨x, y⟩; simp
      rw [Measure.map_apply (measurable_id.prodMap hlift0) (hA.prod hB), hpre,
        Measure.prod_prod, Measure.prod_prod, Measure.map_apply hlift0 hB]
    have h_const_eq :
        ((iteratePrefixKernel alg 0 hk).comap Prod.snd measurable_snd) =
          ProbabilityTheory.Kernel.const ((Fin n → 𝒵) × (Fin T → ℬ))
            ((P.map (alg.W 0)).map lift0) := by
      ext x
      rfl
    rw [h_pref0, h_map_prod, h_const_eq, Measure.compProd_const]
  | succ k ih =>
    have hk_le : k ≤ T := Nat.le_of_succ_le hk
    let t : Fin T := ⟨k, Nat.lt_of_succ_le hk⟩
    let Wk : Ω → (Fin (k + 1) → (Fin d → ℝ)) := prefixIterates alg.W t.castSucc
    have hWk : Measurable Wk := measurable_prefixIterates alg.measurable_W t.castSucc
    let H : Ω → (Fin (k + 1) → (Fin d → ℝ)) × (Fin T → ℬ) × (Fin n → 𝒵) :=
      fun ω => (Wk ω, (fun s : Fin T => alg.Z s ω), alg.S ω)
    have hH : Measurable H :=
      hWk.prodMk ((Measurable.of_eval alg.measurable_Z).prodMk alg.measurable_S)
    have h_joint_H : P.map (fun ω => (H ω, alg.W t.succ ω)) =
        (P.map H) ⊗ₘ
          ((alg.stepKernel t).comap (historyStepProj t) (measurable_historyStepProj t)) := by
      rw [← compProd_map_condDistrib hH.aemeasurable (alg.measurable_W t.succ).aemeasurable]
      refine Measure.ext_prod fun {A B} hA hB => ?_
      rw [Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hA hB,
        ← lintegral_indicator hA, ← lintegral_indicator hA]
      refine lintegral_congr_ae ?_
      filter_upwards [alg.condDistrib_full_ae_eq t] with h hh
      have hh' : condDistrib (alg.W t.succ) H P h =
          ((alg.stepKernel t).comap (historyStepProj t) (measurable_historyStepProj t)) h := hh
      by_cases hhA : h ∈ A
      · simp [hhA, hh']
      · simp [hhA]
    let rot : ((Fin (k + 1) → (Fin d → ℝ)) × (Fin T → ℬ) × (Fin n → 𝒵)) →
        ((Fin n → 𝒵) × (Fin T → ℬ)) × (Fin (k + 1) → (Fin d → ℝ)) :=
      fun h => ((h.2.2, h.2.1), h.1)
    have hrot : Measurable rot :=
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)).prodMk
        measurable_fst
    let step_ext :
        ProbabilityTheory.Kernel (((Fin n → 𝒵) × (Fin T → ℬ)) × (Fin (k + 1) → (Fin d → ℝ)))
          (Fin d → ℝ) :=
      (stepTrajectoryKernel alg k t.2).comap
        (fun q => (q.1.2, q.2)) ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have : ProbabilityTheory.IsMarkovKernel step_ext :=
      ProbabilityTheory.Kernel.IsMarkovKernel.comap _ _
    have h_joint_rot : P.map (fun ω => ((SZ ω, Wk ω), alg.W t.succ ω)) =
        (P.map (fun ω => (SZ ω, Wk ω))) ⊗ₘ step_ext := by
      have h_eq1 : (fun ω => ((SZ ω, Wk ω), alg.W t.succ ω)) =
          Prod.map rot id ∘ (fun ω => (H ω, alg.W t.succ ω)) := rfl
      rw [h_eq1,
        ← Measure.map_map (hrot.prodMap measurable_id) (hH.prodMk (alg.measurable_W t.succ)),
        h_joint_H]
      let : IsProbabilityMeasure (P.map H) := isProbabilityMeasure_map_of_measurable P hH
      let : IsProbabilityMeasure ((P.map H).map rot) :=
        isProbabilityMeasure_map_of_measurable _ hrot
      refine Measure.ext_prod fun {U V} hU hV => ?_
      have hpre : Prod.map rot (id : (Fin d → ℝ) → (Fin d → ℝ)) ⁻¹' (U ×ˢ V) =
          (rot ⁻¹' U) ×ˢ V := by ext ⟨x, y⟩; simp
      have h_map_rot : P.map (fun ω => (SZ ω, Wk ω)) = (P.map H).map rot := by
        rw [Measure.map_map hrot hH]
        rfl
      rw [Measure.map_apply (hrot.prodMap measurable_id) (hU.prod hV), hpre,
        Measure.compProd_apply_prod (hrot hU) hV, Measure.compProd_apply_prod hU hV,
        h_map_rot, setLIntegral_map hU (ProbabilityTheory.Kernel.measurable_coe step_ext hV) hrot]
      refine setLIntegral_congr_fun (hrot hU) fun h _ => ?_
      simp only [step_ext, stepTrajectoryKernel, rot,
        ProbabilityTheory.Kernel.comap_apply, alg.stepKernel_apply]
      rfl
    have h_step_snoc :
        prefixIterates alg.W ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
          fun ω => finSnocVec (Wk ω, alg.W t.succ ω) := by
      refine funext fun ω => funext fun j => ?_
      refine Fin.lastCases ?_ ?_ j
      · dsimp [finSnocVec]
        rw [Fin.snoc_last]
        rfl
      · intro i
        dsimp [finSnocVec, Wk]
        rw [Fin.snoc_castSucc]
        rfl
    let f_assoc :
        (((Fin n → 𝒵) × (Fin T → ℬ)) × (Fin (k + 1) → (Fin d → ℝ))) × (Fin d → ℝ) →
        ((Fin n → 𝒵) × (Fin T → ℬ)) × ((Fin (k + 1) → (Fin d → ℝ)) × (Fin d → ℝ)) :=
      fun p => (p.1.1, (p.1.2, p.2))
    have hf_assoc : Measurable f_assoc :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    let f_snoc2 :
        ((Fin n → 𝒵) × (Fin T → ℬ)) × ((Fin (k + 1) → (Fin d → ℝ)) × (Fin d → ℝ)) →
        ((Fin n → 𝒵) × (Fin T → ℬ)) × (Fin (k + 2) → (Fin d → ℝ)) :=
      fun p => (p.1, finSnocVec p.2)
    have hf_snoc2 : Measurable f_snoc2 :=
      measurable_fst.prodMk (measurable_finSnocVec.comp measurable_snd)
    have h_eq2 : (fun ω => (SZ ω, prefixIterates alg.W ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω)) =
        (f_snoc2 ∘ f_assoc) ∘ (fun ω => ((SZ ω, Wk ω), alg.W t.succ ω)) := by
      refine funext fun ω => Prod.ext rfl ?_
      exact congrFun h_step_snoc ω
    have h_SZ_Wk_eq : (fun ω => (SZ ω, Wk ω)) =
        fun ω => ((alg.S ω, fun s : Fin T => alg.Z s ω),
          prefixIterates alg.W ⟨k, Nat.lt_succ_of_le hk_le⟩ ω) := rfl
    rw [h_eq2, ← Measure.map_map (hf_snoc2.comp hf_assoc)
        ((hSZ.prodMk hWk).prodMk (alg.measurable_W t.succ)),
      ← Measure.map_map hf_snoc2 hf_assoc,
      h_joint_rot, h_SZ_Wk_eq, ih hk_le, compProd_compProd_assoc]
    have h_ker_eq :
        (((iteratePrefixKernel alg k hk_le).comap Prod.snd measurable_snd) ⊗ₖ step_ext).map
          finSnocVec =
        (iteratePrefixKernel alg (k + 1) hk).comap Prod.snd measurable_snd := by
      ext sz s hs
      rw [ProbabilityTheory.Kernel.map_apply' _ measurable_finSnocVec _ hs,
        ProbabilityTheory.Kernel.compProd_apply (measurable_finSnocVec hs) _ _ sz,
        ProbabilityTheory.Kernel.comap_apply,
        ProbabilityTheory.Kernel.comap_apply,
        iteratePrefixKernel,
        ProbabilityTheory.Kernel.map_apply' _ measurable_finSnocVec _ hs,
        ProbabilityTheory.Kernel.compProd_apply (measurable_finSnocVec hs) _ _ sz.2]
      rfl
    let : IsMarkovKernel (((iteratePrefixKernel alg k hk_le).comap Prod.snd measurable_snd) ⊗ₖ
        step_ext) := ProbabilityTheory.Kernel.IsMarkovKernel.compProd _ _
    let : IsProbabilityMeasure (((P.map SZ) ⊗ₘ
        (((iteratePrefixKernel alg k hk_le).comap Prod.snd measurable_snd) ⊗ₖ step_ext)).map
          f_snoc2) := isProbabilityMeasure_map_of_measurable _ hf_snoc2
    rw [← h_ker_eq]
    refine Measure.ext_prod fun {A B} hA hB => ?_
    have hpre : f_snoc2 ⁻¹' (A ×ˢ B) = A ×ˢ (finSnocVec ⁻¹' B) := by
      ext ⟨x, y⟩; simp [f_snoc2]
    rw [Measure.map_apply hf_snoc2 (hA.prod hB), hpre,
      Measure.compProd_apply_prod hA (measurable_finSnocVec hB),
      Measure.compProd_apply_prod hA hB]
    refine setLIntegral_congr_fun hA fun sz _ => ?_
    rw [ProbabilityTheory.Kernel.map_apply' _ measurable_finSnocVec _ hB]

private lemma maximalLeakage_iteratePrefixKernel_le
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hf0 : ∀ t : Fin T, IsMaximizedAtZero (alg.f t))
    (hf_meas : ∀ t : Fin T, Measurable
      (fun w => ⨆ x : lpBall d alg.p 0 (alg.η t * alg.L), alg.f t (w - x.1)))
    (k : ℕ) (hk : k ≤ T) :
    InformationTheory.maximalLeakage (P.map (fun ω (s : Fin T) => alg.Z s ω))
        (iteratePrefixKernel alg k hk) ≤
      ∑ i : Fin k,
        ennLog (ennPropGeneralStepTerm alg ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
  let ZT : Ω → (Fin T → ℬ) := fun ω s => alg.Z s ω
  have hZT : Measurable ZT := Measurable.of_eval alg.measurable_Z
  have : IsProbabilityMeasure (P.map ZT) := isProbabilityMeasure_map_of_measurable P hZT
  induction k with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, iteratePrefixKernel]
    exact (InformationTheory.maximalLeakage_const _ _).le
  | succ k ih =>
    have hk_le : k ≤ T := Nat.le_of_succ_le hk
    let t : Fin T := ⟨k, Nat.lt_of_succ_le hk⟩
    let r : ℝ := alg.η t * alg.L
    have hr : 0 ≤ r := mul_nonneg (alg.stepSize_nonneg t) alg.assumption2.1
    rw [Fin.sum_univ_castSucc, iteratePrefixKernel]
    by_cases hC_top : ennPropGeneralStepTerm alg t = ⊤
    · change InformationTheory.maximalLeakage (P.map ZT)
          (((iteratePrefixKernel alg k hk_le) ⊗ₖ stepTrajectoryKernel alg k t.2).map finSnocVec) ≤
        (∑ i : Fin k, ennLog
            (ennPropGeneralStepTerm alg ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩)) +
          ennLog (ennPropGeneralStepTerm alg t)
      rw [hC_top, ennLog_top, add_top]
      exact le_top
    let g_sup : (Fin d → ℝ) → ℝ := fun u => ⨆ x : lpBall d alg.p 0 r, alg.f t (u - x.1)
    have hbdd_sup : ∀ u : Fin d → ℝ,
        BddAbove (Set.range fun x : lpBall d alg.p 0 r => alg.f t (u - x.1)) :=
      fun u => ⟨alg.f t 0, by rintro _ ⟨x, rfl⟩; exact hf0 t _⟩
    have hf_le_gsup : ∀ u : Fin d → ℝ, alg.f t u ≤ g_sup u := fun u => by
      have h_eq : alg.f t (u - (⟨0, self_mem_lpBall hr⟩ : lpBall d alg.p 0 r).1) = alg.f t u := by
        simp
      rw [← h_eq]
      exact le_ciSup (hbdd_sup u) ⟨0, self_mem_lpBall hr⟩
    have hC_lint : (∫⁻ u, ENNReal.ofReal (g_sup u)) = ennPropGeneralStepTerm alg t :=
      ennFullBallLeakageIntegral_eq alg.p_pos hr (hf0 t) ((alg.noise_density t).2.1 0)
    let C : ℝ := (ennPropGeneralStepTerm alg t).toReal
    have hC_ofReal : ENNReal.ofReal C = ennPropGeneralStepTerm alg t :=
      ENNReal.ofReal_toReal hC_top
    have hC_ge1 : 1 ≤ C := by
      rw [← ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg), ENNReal.ofReal_one, hC_ofReal,
        ← hC_lint, ← (alg.noise_density t).lintegral_ofReal_eq_one]
      exact lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hf_le_gsup u)
    have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
    have hlogC_nonneg : 0 ≤ Real.log C := Real.log_nonneg hC_ge1
    have hlog_eq : ennLog (ennPropGeneralStepTerm alg t) = ENNReal.ofReal (Real.log C) := by
      rw [ennLog, ite_eq_right_iff.mpr (fun h => absurd h hC_top)]
    let Q₂ : ProbabilityTheory.Kernel (Fin (k + 1) → (Fin d → ℝ)) (Fin d → ℝ) :=
      { toFun := fun w_prev =>
          (ENNReal.ofReal C)⁻¹ •
            volume.withDensity
              (fun y => ENNReal.ofReal (g_sup (y - alg.g (w_prev ⟨k, Nat.lt_succ_self k⟩))))
        measurable' := by
          refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
          have h_eq :
              (fun w_prev : Fin (k + 1) → (Fin d → ℝ) =>
                ((ENNReal.ofReal C)⁻¹ •
                  volume.withDensity (fun y =>
                    ENNReal.ofReal (g_sup (y - alg.g (w_prev ⟨k, Nat.lt_succ_self k⟩))))) s) =
              fun w_prev => (ENNReal.ofReal C)⁻¹ *
                ∫⁻ y, s.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) y *
                  ENNReal.ofReal (g_sup (y - alg.g (w_prev ⟨k, Nat.lt_succ_self k⟩))) := by
            ext w_prev
            rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ hs, ← lintegral_indicator hs]
            congr 1
            refine lintegral_congr fun y => ?_
            by_cases hy : y ∈ s <;> simp [hy]
          rw [h_eq]
          have hm_sub : Measurable
              (fun q : (Fin (k + 1) → (Fin d → ℝ)) × (Fin d → ℝ) =>
                q.2 - alg.g (q.1 ⟨k, Nat.lt_succ_self k⟩)) :=
            measurable_snd.sub
              (alg.measurable_g.comp ((measurable_pi_apply _).comp measurable_fst))
          have hm_prod : Measurable
              (fun q : (Fin (k + 1) → (Fin d → ℝ)) × (Fin d → ℝ) =>
                s.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) q.2 *
                  ENNReal.ofReal (g_sup (q.2 - alg.g (q.1 ⟨k, Nat.lt_succ_self k⟩)))) :=
            ((measurable_one.indicator hs).comp measurable_snd).mul
              (ENNReal.measurable_ofReal.comp ((hf_meas t).comp hm_sub))
          exact (hm_prod.lintegral_prod_right').const_mul _ }
    have hQ₂_markov : ProbabilityTheory.IsMarkovKernel Q₂ := ⟨fun w_prev => ⟨by
      dsimp [Q₂]
      rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      let c_shift : Fin d → ℝ := alg.g (w_prev ⟨k, Nat.lt_succ_self k⟩)
      have hemb : MeasurableEmbedding (fun y : Fin d → ℝ => y - c_shift) :=
        (MeasurableEquiv.subRight c_shift).measurableEmbedding
      have h_shift_int :
          (∫⁻ y, ENNReal.ofReal (g_sup (y - c_shift))) = ∫⁻ u, ENNReal.ofReal (g_sup u) :=
        (measurePreserving_sub_right volume c_shift).lintegral_comp_emb hemb
          (fun u => ENNReal.ofReal (g_sup u))
      change (ENNReal.ofReal C)⁻¹ * (∫⁻ y, ENNReal.ofReal (g_sup (y - c_shift))) = 1
      rw [h_shift_int, hC_lint, ← hC_ofReal,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC_pos).ne' ENNReal.ofReal_ne_top]⟩⟩
    let post : ProbabilityTheory.Kernel (Fin (k + 1) → (Fin d → ℝ)) (Fin T → ℬ) :=
      (iteratePrefixKernel alg k hk_le) † (P.map ZT)
    let sliceK : (Fin (k + 1) → (Fin d → ℝ)) →
        ProbabilityTheory.Kernel (Fin T → ℬ) (Fin d → ℝ) :=
      fun w_prev =>
        ((stepTrajectoryKernel alg k t.2).comap Prod.swap measurable_swap).comap
          (fun z => (w_prev, z)) (measurable_const.prodMk measurable_id)
    have hslice_markov : ∀ w_prev, ProbabilityTheory.IsMarkovKernel (sliceK w_prev) :=
      fun _ => ProbabilityTheory.Kernel.IsMarkovKernel.comap _ _
    have hQ₂_dom : ∀ᵐ w_prev ∂((iteratePrefixKernel alg k hk_le) ∘ₘ (P.map ZT)),
        InformationTheory.maxDiv ((post w_prev) ⊗ₘ sliceK w_prev)
          ((post w_prev).prod (Q₂ w_prev)) ≤ ENNReal.ofReal (Real.log C) := by
      refine Filter.Eventually.of_forall fun w_prev => ?_
      have := hslice_markov w_prev
      rw [InformationTheory.maxDiv_le_ofReal_iff hlogC_nonneg, Real.exp_log hC_pos]
      refine Measure.le_iff.mpr fun E hE => ?_
      rw [Measure.compProd_apply hE, _root_.smul_apply, smul_eq_mul, Measure.prod_apply hE]
      have hmQ : Measurable fun zT : Fin T → ℬ => (Q₂ w_prev) (Prod.mk zT ⁻¹' E) := by
        convert Measurable.lintegral_prod_right' (ν := Q₂ w_prev)
          (measurable_one.indicator hE) using 1
        ext zT
        exact (lintegral_indicator_one (measurable_prodMk_left hE)).symm
      have h_rhs :
          ENNReal.ofReal C * ∫⁻ zT, (Q₂ w_prev) (Prod.mk zT ⁻¹' E) ∂(post w_prev) =
            ∫⁻ zT, ENNReal.ofReal C * (Q₂ w_prev) (Prod.mk zT ⁻¹' E) ∂(post w_prev) :=
        (lintegral_const_mul _ hmQ).symm
      rw [h_rhs]
      refine lintegral_mono fun zT => ?_
      dsimp only [sliceK]
      rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.comap_apply]
      dsimp only [Prod.swap, stepTrajectoryKernel]
      rw [ProbabilityTheory.Kernel.comap_apply, alg.stepKernel_apply,
        withDensity_apply _ (measurable_prodMk_left hE)]
      change ∫⁻ a in Prod.mk zT ⁻¹' E,
          ENNReal.ofReal (alg.stepDensity ⟨k, Nat.lt_of_succ_le hk⟩
            ((zT, w_prev).2 ⟨k, Nat.lt_succ_self k⟩, (zT, w_prev).1 ⟨k, Nat.lt_of_succ_le hk⟩) a) ≤
        ENNReal.ofReal C *
          (((ENNReal.ofReal C)⁻¹ •
            volume.withDensity
              (fun y => ENNReal.ofReal (g_sup (y - alg.g (w_prev ⟨k, Nat.lt_succ_self k⟩)))))
            (Prod.mk zT ⁻¹' E))
      rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ (measurable_prodMk_left hE),
        ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC_pos).ne' ENNReal.ofReal_ne_top, one_mul]
      refine setLIntegral_mono' (measurable_prodMk_left hE) fun y _ => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      let x₀ : Fin d → ℝ := -(alg.η t • alg.F (w_prev ⟨k, Nat.lt_succ_self k⟩) (zT t))
      have hx₀_mem : x₀ ∈ lpBall d alg.p 0 r := by
        rw [mem_lpBall_iff, sub_zero]
        dsimp [x₀, r]
        rw [lpNorm_neg, lpNorm_smul, abs_of_nonneg (alg.stepSize_nonneg t)]
        exact mul_le_mul_of_nonneg_left (alg.assumption2.2 _ _) (alg.stepSize_nonneg t)
      have h_arg : y - alg.g (w_prev ⟨k, Nat.lt_succ_self k⟩) +
          alg.η t • alg.F (w_prev ⟨k, Nat.lt_succ_self k⟩) (zT t) =
          (y - alg.g (w_prev ⟨k, Nat.lt_succ_self k⟩)) - x₀ := by
        dsimp [x₀]
        abel
      rw [alg.stepDensity_apply, h_arg]
      exact le_ciSup (hbdd_sup _) ⟨x₀, hx₀_mem⟩
    change InformationTheory.maximalLeakage (P.map ZT)
        (((iteratePrefixKernel alg k hk_le) ⊗ₖ stepTrajectoryKernel alg k t.2).map finSnocVec) ≤
      (∑ i : Fin k, ennLog
          (ennPropGeneralStepTerm alg ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩)) +
        ennLog (ennPropGeneralStepTerm alg t)
    rw [hlog_eq]
    calc InformationTheory.maximalLeakage (P.map ZT)
          (((iteratePrefixKernel alg k hk_le) ⊗ₖ stepTrajectoryKernel alg k t.2).map finSnocVec)
        ≤ InformationTheory.maximalLeakage (P.map ZT)
            ((iteratePrefixKernel alg k hk_le) ⊗ₖ stepTrajectoryKernel alg k t.2) :=
          InformationTheory.maximalLeakage_map_le _ _ measurable_finSnocVec
      _ ≤ InformationTheory.maximalLeakage (P.map ZT) (iteratePrefixKernel alg k hk_le) +
            ENNReal.ofReal (Real.log C) :=
          InformationTheory.maximalLeakage_compProd_le_of_kernel (P.map ZT)
            (iteratePrefixKernel alg k hk_le) (stepTrajectoryKernel alg k t.2)
            post ProbabilityTheory.compProd_posterior_eq_map_swap Q₂
            ENNReal.ofReal_ne_top hQ₂_dom
      _ ≤ (∑ i : Fin k, ennLog
              (ennPropGeneralStepTerm alg ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩)) +
            ENNReal.ofReal (Real.log C) :=
          add_le_add (ih hk_le) le_rfl

/-- **Proposition 3 (`main.tex:253-260`)**: for a noisy iterative algorithm whose noise
densities $f_t$ are maximized at $0$ and satisfy Assumptions 1 and 2 for some $p > 0$ (with
initialization $W_0$ independent of $(Z^T, S)$), the maximal leakage from $S$ to $W_{\mathrm{out}}$
is bounded above in $\mathbb{R}_{\ge 0}^\infty$ without requiring outer-supremum integrability. -/
theorem maximalLeakage_output_le
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    (hf0 : ∀ t : Fin T, IsMaximizedAtZero (alg.f t))
    (hf_meas : ∀ t : Fin T, Measurable
      (fun w => ⨆ x : lpBall d alg.p 0 (alg.η t * alg.L), alg.f t (w - x.1))) :
    InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) ≤
      ∑ t : Fin T, ennLog (ennPropGeneralStepTerm alg t) := by
  let ZT : Ω → (Fin T → ℬ) := fun ω s => alg.Z s ω
  let WT : Ω → (Fin (T + 1) → (Fin d → ℝ)) := fun ω t => alg.W t ω
  have hZT : Measurable ZT := Measurable.of_eval alg.measurable_Z
  have hWT : Measurable WT := Measurable.of_eval alg.measurable_W
  have : IsProbabilityMeasure (P.map alg.S) :=
    isProbabilityMeasure_map_of_measurable P alg.measurable_S
  have : IsProbabilityMeasure (P.map ZT) := isProbabilityMeasure_map_of_measurable P hZT
  let κ_ZT : ProbabilityTheory.Kernel (Fin n → 𝒵) (Fin T → ℬ) := condDistrib ZT alg.S P
  let κ_traj : ProbabilityTheory.Kernel (Fin T → ℬ) (Fin (T + 1) → (Fin d → ℝ)) :=
    iteratePrefixKernel alg T le_rfl
  have h_joint_S_WT : P.map (fun ω => (alg.S ω, WT ω)) =
      (P.map alg.S) ⊗ₘ (κ_traj ∘ₖ κ_ZT) := by
    have h_full := alg.joint_batch_iteratePrefix_eq_compProd hW0 T le_rfl
    have h_WT_eq : prefixIterates alg.W ⟨T, Nat.lt_succ_self T⟩ = WT := rfl
    rw [h_WT_eq] at h_full
    have h_SZ_eq : P.map (fun ω => (alg.S ω, ZT ω)) = (P.map alg.S) ⊗ₘ κ_ZT :=
      (compProd_map_condDistrib alg.measurable_S.aemeasurable hZT.aemeasurable).symm
    rw [h_SZ_eq] at h_full
    let proj_SW : ((Fin n → 𝒵) × (Fin T → ℬ)) × (Fin (T + 1) → (Fin d → ℝ)) →
        (Fin n → 𝒵) × (Fin (T + 1) → (Fin d → ℝ)) := fun p => (p.1.1, p.2)
    have hproj_SW : Measurable proj_SW :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h_map1 : P.map (fun ω => (alg.S ω, WT ω)) =
        (P.map (fun ω => ((alg.S ω, ZT ω), WT ω))).map proj_SW := by
      rw [Measure.map_map hproj_SW ((alg.measurable_S.prodMk hZT).prodMk hWT)]
      rfl
    rw [h_map1, h_full]
    let : IsProbabilityMeasure ((((P.map alg.S) ⊗ₘ κ_ZT) ⊗ₘ
        (κ_traj.comap Prod.snd measurable_snd)).map proj_SW) :=
      isProbabilityMeasure_map_of_measurable _ hproj_SW
    refine Measure.ext_prod fun {A B} hA hB => ?_
    have hpre : proj_SW ⁻¹' (A ×ˢ B) = (A ×ˢ Set.univ) ×ˢ B := by
      ext ⟨⟨s, z⟩, w⟩; simp [proj_SW]
    have h_ker_meas : Measurable
        ((A ×ˢ (Set.univ : Set (Fin T → ℬ))).indicator
          (fun p : (Fin n → 𝒵) × (Fin T → ℬ) =>
            (κ_traj.comap Prod.snd measurable_snd) p B)) :=
      (ProbabilityTheory.Kernel.measurable_coe (κ_traj.comap Prod.snd measurable_snd) hB).indicator
        (hA.prod MeasurableSet.univ)
    rw [Measure.map_apply hproj_SW (hA.prod hB), hpre,
      Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hB,
      Measure.compProd_apply_prod hA hB,
      ← lintegral_indicator (hA.prod MeasurableSet.univ),
      Measure.lintegral_compProd h_ker_meas,
      ← lintegral_indicator hA]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ A
    · rw [indicator_of_mem hs, ProbabilityTheory.Kernel.comp_apply' κ_traj κ_ZT s hB]
      refine lintegral_congr fun z => ?_
      simp [hs, ProbabilityTheory.Kernel.comap_apply]
    · simp [hs]
  have h_cd_WT : condDistrib WT alg.S P =ᵐ[P.map alg.S] κ_traj ∘ₖ κ_ZT :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable alg.measurable_S hWT h_joint_S_WT
  let post_φ : (Fin (T + 1) → (Fin d → ℝ)) → (Fin d → ℝ) :=
    fun w => alg.φ (fun t : Fin T => w t.succ)
  have hpost_φ : Measurable post_φ :=
    alg.measurable_φ.comp (Measurable.of_eval fun t : Fin T => measurable_pi_apply t.succ)
  have : ProbabilityTheory.IsMarkovKernel ((κ_traj ∘ₖ κ_ZT).map post_φ) :=
    ProbabilityTheory.Kernel.IsMarkovKernel.map _ hpost_φ
  have h_out_eq : alg.output = fun ω => post_φ (WT ω) := rfl
  have h_cd_out : condDistrib alg.output alg.S P =ᵐ[P.map alg.S]
      (κ_traj ∘ₖ κ_ZT).map post_φ := by
    rw [h_out_eq]
    refine (condDistrib_map_ae_eq alg.measurable_S hWT hpost_φ).trans ?_
    filter_upwards [h_cd_WT] with s hs
    rw [ProbabilityTheory.Kernel.map_apply _ hpost_φ, ProbabilityTheory.Kernel.map_apply _ hpost_φ,
      hs]
  have h_marg_ZT : κ_ZT ∘ₘ (P.map alg.S) = P.map ZT := by
    have h_comp : P.map (fun ω => (alg.S ω, ZT ω)) = (P.map alg.S) ⊗ₘ κ_ZT :=
      (compProd_map_condDistrib alg.measurable_S.aemeasurable hZT.aemeasurable).symm
    have h_snd : ((P.map alg.S) ⊗ₘ κ_ZT).map Prod.snd = κ_ZT ∘ₘ (P.map alg.S) := by
      refine Measure.ext fun E hE => ?_
      rw [Measure.map_apply measurable_snd hE, Measure.compProd_apply (measurable_snd hE),
        Measure.bind_apply hE (ProbabilityTheory.Kernel.aemeasurable κ_ZT)]
      rfl
    rw [← h_snd, ← h_comp, Measure.map_map measurable_snd (alg.measurable_S.prodMk hZT)]
    rfl
  calc InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P)
      = InformationTheory.maximalLeakage (P.map alg.S) ((κ_traj ∘ₖ κ_ZT).map post_φ) :=
        maximalLeakage_congr_ae (P.map alg.S) h_cd_out
    _ ≤ InformationTheory.maximalLeakage (P.map alg.S) (κ_traj ∘ₖ κ_ZT) :=
        InformationTheory.maximalLeakage_map_le (P.map alg.S) (κ_traj ∘ₖ κ_ZT) hpost_φ
    _ ≤ InformationTheory.maximalLeakage (κ_ZT ∘ₘ (P.map alg.S)) κ_traj :=
        InformationTheory.maximalLeakage_precomp_le (P.map alg.S) κ_ZT κ_traj
    _ = InformationTheory.maximalLeakage (P.map ZT) κ_traj := by
        rw [h_marg_ZT]
    _ ≤ ∑ t : Fin T, ennLog (ennPropGeneralStepTerm alg t) :=
        alg.maximalLeakage_iteratePrefixKernel_le hf0 hf_meas T le_rfl

/-- Finite `ENNReal.ofReal` form of **Proposition 3 (`main.tex:253-260`)**: when the outer-ball
supremum functions are Lebesgue integrable, the upper bound equals
`ENNReal.ofReal (∑ t : Fin T, Real.log (propGeneralStepTerm alg t))`. -/
theorem maximalLeakage_output_le_ofReal
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    (hf0 : ∀ t : Fin T, IsMaximizedAtZero (alg.f t))
    (hf_meas : ∀ t : Fin T, Measurable
      (fun w => ⨆ x : lpBall d alg.p 0 (alg.η t * alg.L), alg.f t (w - x.1)))
    (hf_int : ∀ t : Fin T, Integrable
      (fun w => ⨆ x : lpBall d alg.p 0 (alg.η t * alg.L), alg.f t (w - x.1)) volume) :
    InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) ≤
      ENNReal.ofReal (∑ t : Fin T, Real.log (propGeneralStepTerm alg t)) := by
  have h_nonneg_terms : ∀ t : Fin T, 0 ≤ Real.log (propGeneralStepTerm alg t) := by
    intro t
    let r := alg.η t * alg.L
    have hr : 0 ≤ r := mul_nonneg (alg.stepSize_nonneg t) alg.assumption2.1
    let g_sup : (Fin d → ℝ) → ℝ := fun u => ⨆ x : lpBall d alg.p 0 r, alg.f t (u - x.1)
    have hbdd_sup : ∀ u, BddAbove (Set.range fun x : lpBall d alg.p 0 r => alg.f t (u - x.1)) :=
      fun u => ⟨alg.f t 0, by rintro _ ⟨x, rfl⟩; exact hf0 t _⟩
    have hf_le_gsup : ∀ u, alg.f t u ≤ g_sup u := fun u => by
      have h_eq : alg.f t (u - (⟨0, self_mem_lpBall hr⟩ : lpBall d alg.p 0 r).1) = alg.f t u := by
        simp
      rw [← h_eq]
      exact le_ciSup (hbdd_sup u) ⟨0, self_mem_lpBall hr⟩
    have hC_ge1 : 1 ≤ propGeneralStepTerm alg t := by
      rw [propGeneralStepTerm_def, ← (alg.noise_density t).2.2,
        ← fullBallLeakageIntegral_eq alg.p_pos hr (hf0 t) (alg.noise_density t).2.1 (hf_int t)]
      exact integral_mono (alg.noise_density t).integrable (hf_int t) hf_le_gsup
    exact Real.log_nonneg hC_ge1
  refine (alg.maximalLeakage_output_le hW0 hf0 hf_meas).trans_eq ?_
  have h_terms : ∀ t : Fin T,
      ennLog (ennPropGeneralStepTerm alg t) =
        ENNReal.ofReal (Real.log (propGeneralStepTerm alg t)) := by
    intro t
    have h_pos : 0 < propGeneralStepTerm alg t := by
      have h_one_le : 1 ≤ propGeneralStepTerm alg t := by
        let B := lpBall d alg.p 0 (alg.η t * alg.L)
        have hB_meas : MeasurableSet B := measurableSet_lpBall d alg.p 0 (alg.η t * alg.L)
        have hR : 0 ≤ alg.η t * alg.L := mul_nonneg (alg.stepSize_nonneg t) alg.assumption2.1
        have h0B : (0 : Fin d → ℝ) ∈ B := self_mem_lpBall hR
        have hf_int_t : Integrable (alg.f t) volume := (alg.noise_density t).integrable
        have h_in : (∫ w in B, alg.f t w) ≤
            alg.f t 0 * lpBallVolume d alg.p (alg.η t * alg.L) := by
          calc (∫ w in B, alg.f t w)
              ≤ ∫ _ in B, alg.f t 0 := by
                  refine setIntegral_mono_on hf_int_t.integrableOn
                    (integrableOn_const
                      (by simp [B, (lpBall_volume_lt_top alg.p_pos 0 (alg.η t * alg.L)).ne]))
                    hB_meas fun w _ => ?_
                  exact hf0 t w
            _ = alg.f t 0 * lpBallVolume d alg.p (alg.η t * alg.L) := by
                  rw [setIntegral_const, Measure.real, lpBallVolume_def, smul_eq_mul, mul_comm]
        have h_out : (∫ w in Bᶜ, alg.f t w) ≤
            ballLeakageIntegral d alg.p (alg.f t) (alg.η t * alg.L) := by
          refine setIntegral_mono_on hf_int_t.integrableOn
            (hf_int t).integrableOn hB_meas.compl fun w _ => ?_
          have h_bdd : BddAbove (Set.range fun x : B => alg.f t (w - x.1)) := by
            refine ⟨alg.f t 0, ?_⟩
            rintro _ ⟨x, rfl⟩
            exact hf0 t (w - x.1)
          have h_le := le_ciSup h_bdd ⟨0, h0B⟩
          simpa using h_le
        have h_sum := integral_add_compl hB_meas hf_int_t
        rw [(alg.noise_density t).2.2] at h_sum
        rw [propGeneralStepTerm_def]
        linarith
      linarith
    have h_nn : 0 ≤ propGeneralStepTerm alg t := h_pos.le
    rw [ennPropGeneralStepTerm_eq_ofReal alg t (hf_int t), ennLog_ofReal h_nn]
  simp_rw [h_terms]
  exact (ENNReal.ofReal_sum_of_nonneg fun t _ => h_nonneg_terms t).symm

/-- Real-valued form of **Proposition 3 (Eq. (20), `main.tex:253-260`)**:
$\mathcal{L}(S \to W_{\mathrm{out}}) \le
\sum_{t=1}^T \log\bigl(f_t(0) V_p(d, \eta_t L) + h(d, p, f_t, \eta_t L)\bigr)$ in $\mathbb{R}$. -/
theorem toReal_maximalLeakage_output_le
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    (hf0 : ∀ t : Fin T, IsMaximizedAtZero (alg.f t))
    (hf_meas : ∀ t : Fin T, Measurable
      (fun w => ⨆ x : lpBall d alg.p 0 (alg.η t * alg.L), alg.f t (w - x.1)))
    (hf_int : ∀ t : Fin T, Integrable
      (fun w => ⨆ x : lpBall d alg.p 0 (alg.η t * alg.L), alg.f t (w - x.1)) volume) :
    (InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P)).toReal ≤
      ∑ t : Fin T, Real.log (propGeneralStepTerm alg t) := by
  have h_enn := alg.maximalLeakage_output_le_ofReal hW0 hf0 hf_meas hf_int
  have h_sum_nonneg : 0 ≤ ∑ t : Fin T, Real.log (propGeneralStepTerm alg t) := by
    refine Finset.sum_nonneg fun t _ => ?_
    let r := alg.η t * alg.L
    have hr : 0 ≤ r := mul_nonneg (alg.stepSize_nonneg t) alg.assumption2.1
    let g_sup : (Fin d → ℝ) → ℝ := fun u => ⨆ x : lpBall d alg.p 0 r, alg.f t (u - x.1)
    have hbdd_sup : ∀ u, BddAbove (Set.range fun x : lpBall d alg.p 0 r => alg.f t (u - x.1)) :=
      fun u => ⟨alg.f t 0, by rintro _ ⟨x, rfl⟩; exact hf0 t _⟩
    have hf_le_gsup : ∀ u, alg.f t u ≤ g_sup u := fun u => by
      have h_eq : alg.f t (u - (⟨0, self_mem_lpBall hr⟩ : lpBall d alg.p 0 r).1) = alg.f t u := by
        simp
      rw [← h_eq]
      exact le_ciSup (hbdd_sup u) ⟨0, self_mem_lpBall hr⟩
    have hC_ge1 : 1 ≤ propGeneralStepTerm alg t := by
      rw [propGeneralStepTerm_def, ← (alg.noise_density t).2.2,
        ← fullBallLeakageIntegral_eq alg.p_pos hr (hf0 t) (alg.noise_density t).2.1 (hf_int t)]
      exact integral_mono (alg.noise_density t).integrable (hf_int t) hf_le_gsup
    exact Real.log_nonneg hC_ge1
  calc (InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P)).toReal
      ≤ (ENNReal.ofReal (∑ t : Fin T, Real.log (propGeneralStepTerm alg t))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
    _ = ∑ t : Fin T, Real.log (propGeneralStepTerm alg t) :=
        ENNReal.toReal_ofReal h_sum_nonneg

end NoisyIterativeAlgorithm

/-! ### 3. Monotonicity of Proposition 3's Bound in $p$ (`main.tex:341`) -/

/-- Monotonicity in $p$ of the summed logarithmic Proposition 3 upper bound: for $0 < q \le p \le
\infty$, the bound evaluated at $q$ is at most the bound evaluated at $p$. -/
theorem sum_log_propGeneralBound_mono_p {d T : ℕ} {f : Fin T → (Fin d → ℝ) → ℝ}
    {η : Fin T → ℝ} {L q : ℝ} {p : ℝ≥0∞}
    (hq : 0 < q) (hqp : ENNReal.ofReal q ≤ p) (hL : 0 ≤ L) (hη : ∀ t, 0 ≤ η t)
    (hf_norm : ∀ t, IsNormalizedDensity (f t))
    (hf0 : ∀ t, IsMaximizedAtZero (f t))
    (hf_int_q : ∀ t, Integrable
      (fun w => ⨆ x : lpBall d (ENNReal.ofReal q) 0 (η t * L), f t (w - x.1)) volume)
    (hf_int_p : ∀ t, Integrable
      (fun w => ⨆ x : lpBall d p 0 (η t * L), f t (w - x.1)) volume) :
    ∑ t : Fin T, Real.log
        (f t 0 * lpBallVolume d (ENNReal.ofReal q) (η t * L) +
          ballLeakageIntegral d (ENNReal.ofReal q) (f t) (η t * L)) ≤
      ∑ t : Fin T, Real.log
        (f t 0 * lpBallVolume d p (η t * L) +
          ballLeakageIntegral d p (f t) (η t * L)) := by
  have hq_pos : 0 < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq
  refine Finset.sum_le_sum fun t _ => ?_
  have hr : 0 ≤ η t * L := mul_nonneg (hη t) hL
  let g_sup_q : (Fin d → ℝ) → ℝ :=
    fun u => ⨆ x : lpBall d (ENNReal.ofReal q) 0 (η t * L), f t (u - x.1)
  have hbdd_q : ∀ u, BddAbove
      (Set.range fun x : lpBall d (ENNReal.ofReal q) 0 (η t * L) => f t (u - x.1)) :=
    fun u => ⟨f t 0, by rintro _ ⟨x, rfl⟩; exact hf0 t _⟩
  have hf_le_q : ∀ u, f t u ≤ g_sup_q u := fun u => by
    have h_eq : f t (u - (⟨0, self_mem_lpBall hr⟩ :
        lpBall d (ENNReal.ofReal q) 0 (η t * L)).1) = f t u := by
      simp
    rw [← h_eq]
    exact le_ciSup (hbdd_q u) ⟨0, self_mem_lpBall hr⟩
  have hCq_pos : 0 < f t 0 * lpBallVolume d (ENNReal.ofReal q) (η t * L) +
      ballLeakageIntegral d (ENNReal.ofReal q) (f t) (η t * L) := by
    refine zero_lt_one.trans_le ?_
    rw [← (hf_norm t).2.2,
      ← fullBallLeakageIntegral_eq hq_pos hr (hf0 t) (hf_norm t).2.1 (hf_int_q t)]
    exact integral_mono (hf_norm t).integrable (hf_int_q t) hf_le_q
  exact Real.log_le_log hCq_pos
    (propGeneralBound_mono_p hq hqp hr (hf0 t) (hf_norm t).2.1 (hf_int_q t) (hf_int_p t))

namespace NoisyIterativeAlgorithm

variable {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
  [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
  [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]

/-- If Assumption 2 holds at $L_q$ with $0 < q \le p \le \infty$, then Proposition 3's maximal
leakage upper bound also holds at $L_p$. -/
theorem maximalLeakage_output_le_of_le_p
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    {q : ℝ} {p : ℝ≥0∞} (hq : 0 < q) (hqp : ENNReal.ofReal q ≤ p)
    (hFq : Assumption2LpBounded d (ENNReal.ofReal q) alg.F alg.L)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    (hf0 : ∀ t : Fin T, IsMaximizedAtZero (alg.f t))
    (hf_meas : ∀ t : Fin T, Measurable
      (fun w => ⨆ x : lpBall d p 0 (alg.η t * alg.L), alg.f t (w - x.1)))
    (hf_int : ∀ t : Fin T, Integrable
      (fun w => ⨆ x : lpBall d p 0 (alg.η t * alg.L), alg.f t (w - x.1)) volume) :
    InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) ≤
      ENNReal.ofReal (∑ t : Fin T, Real.log
        (alg.f t 0 * lpBallVolume d p (alg.η t * alg.L) +
          ballLeakageIntegral d p (alg.f t) (alg.η t * alg.L))) := by
  let alg_p : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P :=
    { alg with
      p := p
      p_pos := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hq) hqp
      assumption2 := hFq.mono_p hq hqp }
  exact alg_p.maximalLeakage_output_le_ofReal hW0 hf0 hf_meas hf_int

end NoisyIterativeAlgorithm

/-! ### 4. Sub-Gaussian Generalization Tail Bound -/

private lemma single_hypothesis_subGaussian_tail {𝒵 : Type*} {d n : ℕ}
    [MeasurableSpace 𝒵] (P_Z : Measure 𝒵) [IsProbabilityMeasure P_Z]
    (hn : 1 ≤ n) {σSq : ℝ≥0} (hσ : 0 < σSq) {t : ℝ} (ht : 0 ≤ t)
    {ℓ : (Fin d → ℝ) → 𝒵 → ℝ}
    (h_subg : ∀ w : Fin d → ℝ,
      ProbabilityTheory.HasSubgaussianMGF (fun z => ℓ w z - trueRisk P_Z ℓ w) σSq P_Z)
    (w : Fin d → ℝ) :
    (Measure.pi fun _ : Fin n => P_Z).real
        {s : Fin n → 𝒵 | t ≤ |generalizationError P_Z ℓ s w|} ≤
      2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)))) := by
  let μ_S : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n => P_Z
  let Y : 𝒵 → ℝ := fun z => ℓ w z - trueRisk P_Z ℓ w
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h_coord_subg : ∀ i : Fin n,
      ProbabilityTheory.HasSubgaussianMGF (fun s : Fin n → 𝒵 => Y (s i)) σSq μ_S := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n => P_Z) i
    have h_map :
        ProbabilityTheory.HasSubgaussianMGF Y σSq (μ_S.map (fun s : Fin n → 𝒵 => s i)) := by
      rw [hmp.map_eq]
      exact h_subg w
    exact h_map.of_map hmp.aemeasurable
  have h_iindep : ProbabilityTheory.iIndepFun (fun (i : Fin n) (s : Fin n → 𝒵) => Y (s i)) μ_S :=
    ProbabilityTheory.iIndepFun_pi (fun i => (h_subg w).aemeasurable)
  have h_sum_subg : ProbabilityTheory.HasSubgaussianMGF
      (fun s : Fin n → 𝒵 => ∑ i : Fin n, Y (s i)) (n • σSq) μ_S := by
    simpa using ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun h_iindep
      (c := fun _ : Fin n => σSq) (s := Finset.univ) (fun i _ => h_coord_subg i)
  let c_inv : ℝ≥0 := ⟨((n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩
  let c_gen : ℝ≥0 := c_inv * (n • σSq)
  have h_gen_subg : ProbabilityTheory.HasSubgaussianMGF
      (fun s : Fin n → 𝒵 => generalizationError P_Z ℓ s w) c_gen μ_S := by
    have h_gen_eq : (fun s : Fin n → 𝒵 => generalizationError P_Z ℓ s w) =
        -(fun s : Fin n → 𝒵 => ((n : ℝ))⁻¹ * ∑ i : Fin n, Y (s i)) := by
      ext s
      rw [generalizationError_def, empiricalRisk_def]
      dsimp [Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
      ring
    rw [h_gen_eq]
    exact (h_sum_subg.const_mul ((n : ℝ)⁻¹)).neg
  have h_c_eq : (c_gen : ℝ) = (σSq : ℝ) / (n : ℝ) := by
    dsimp [c_gen]
    rw [nsmul_eq_mul]
    exact (by field_simp [hn_pos.ne'] :
      ((n : ℝ)⁻¹ ^ 2) * ((n : ℝ) * (σSq : ℝ)) = (σSq : ℝ) / (n : ℝ))
  have h_exp_eq : -t ^ 2 / (2 * (c_gen : ℝ)) = -((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ))) := by
    rw [h_c_eq]
    field_simp [hn_pos.ne', (NNReal.coe_pos.mpr hσ).ne']
  have h_sub : {s : Fin n → 𝒵 | t ≤ |generalizationError P_Z ℓ s w|} ⊆
      {s : Fin n → 𝒵 | t ≤ generalizationError P_Z ℓ s w} ∪
      {s : Fin n → 𝒵 | t ≤ -(generalizationError P_Z ℓ s w)} := by
    intro s hs
    have hs' : t ≤ |generalizationError P_Z ℓ s w| := hs
    rcases le_abs.mp hs' with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  calc μ_S.real {s : Fin n → 𝒵 | t ≤ |generalizationError P_Z ℓ s w|}
      ≤ μ_S.real ({s : Fin n → 𝒵 | t ≤ generalizationError P_Z ℓ s w} ∪
          {s : Fin n → 𝒵 | t ≤ -(generalizationError P_Z ℓ s w)}) :=
        measureReal_mono h_sub
    _ ≤ μ_S.real {s : Fin n → 𝒵 | t ≤ generalizationError P_Z ℓ s w} +
          μ_S.real {s : Fin n → 𝒵 | t ≤ -(generalizationError P_Z ℓ s w)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (c_gen : ℝ))) + Real.exp (-t ^ 2 / (2 * (c_gen : ℝ))) :=
        add_le_add (h_gen_subg.measure_ge_le ht) (h_gen_subg.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)))) := by
        rw [h_exp_eq]
        ring

/-- **Sub-Gaussian high-probability generalization bound**:
for an i.i.d. sample $S = (Z_1, \ldots, Z_n) \sim P_Z^{\otimes n}$ ($n \ge 1$) and a loss $\ell$
whose centered version $\ell(w, Z) - L_{P_Z}(w)$ is $\sigma^2$-sub-Gaussian (`HasSubgaussianMGF`)
for every $w$,
$$
  \mathbb{P}\bigl(|\mathrm{gen\text{-}err}_{P_Z}(W_{\mathrm{out}}, S)| \ge t\bigr) \le
    2 \exp\left(-\left(\frac{n t^2}{2 \sigma^2} - \mathcal{L}(S \to W_{\mathrm{out}})\right)\right).
$$ -/
theorem prob_abs_generalizationError_ge_le {Ω 𝒵 : Type*} {d n : ℕ}
    [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace 𝒵]
    (P_Z : Measure 𝒵) [IsProbabilityMeasure P_Z]
    (hn : 1 ≤ n) {σSq : ℝ≥0} (hσ : 0 < σSq) {t : ℝ} (ht : 0 ≤ t)
    {ℓ : (Fin d → ℝ) → 𝒵 → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    {S : Ω → (Fin n → 𝒵)} (hS_meas : Measurable S)
    (hS_iid : P.map S = Measure.pi fun _ : Fin n => P_Z)
    {Wout : Ω → (Fin d → ℝ)} (hW_meas : Measurable Wout)
    (h_subg : ∀ w : Fin d → ℝ,
      ProbabilityTheory.HasSubgaussianMGF (fun z => ℓ w z - trueRisk P_Z ℓ w) σSq P_Z)
    (h_leak_lt_top :
      InformationTheory.maximalLeakage (P.map S) (condDistrib Wout S P) < ∞) :
    P.real {ω | t ≤ |generalizationError P_Z ℓ (S ω) (Wout ω)|} ≤
      2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)) -
        (InformationTheory.maximalLeakage (P.map S) (condDistrib Wout S P)).toReal)) := by
  let μ_S : Measure (Fin n → 𝒵) := P.map S
  let κ : ProbabilityTheory.Kernel (Fin n → 𝒵) (Fin d → ℝ) := condDistrib Wout S P
  have : IsProbabilityMeasure μ_S := isProbabilityMeasure_map_of_measurable P hS_meas
  let E : Set ((Fin n → 𝒵) × (Fin d → ℝ)) :=
    {p | t ≤ |generalizationError P_Z ℓ p.1 p.2|}
  have h_trueRisk_meas : Measurable (trueRisk P_Z ℓ) :=
    (hℓ_meas.stronglyMeasurable.integral_prod_right').measurable
  have h_empRisk_meas :
      Measurable (fun p : (Fin n → 𝒵) × (Fin d → ℝ) => empiricalRisk ℓ p.1 p.2) := by
    simp only [empiricalRisk_def]
    refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ => ?_)
    exact hℓ_meas.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((h_trueRisk_meas.comp measurable_snd).sub h_empRisk_meas))
  have h_prob_eq : P {ω | t ≤ |generalizationError P_Z ℓ (S ω) (Wout ω)|} = (μ_S ⊗ₘ κ) E := by
    have hpre : {ω | t ≤ |generalizationError P_Z ℓ (S ω) (Wout ω)|} =
        (fun ω => (S ω, Wout ω)) ⁻¹' E := rfl
    rw [hpre, ← Measure.map_apply (hS_meas.prodMk hW_meas) hE_meas,
      ← compProd_map_condDistrib hS_meas.aemeasurable hW_meas.aemeasurable]
  let L_max : ℝ := (InformationTheory.maximalLeakage μ_S κ).toReal
  have hL_nonneg : 0 ≤ L_max := ENNReal.toReal_nonneg
  have hL_ofReal : InformationTheory.maximalLeakage μ_S κ = ENNReal.ofReal L_max :=
    (ENNReal.ofReal_toReal h_leak_lt_top.ne).symm
  let B_base : ℝ := 2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)) - L_max))
  have h_delta : ∀ δ : ℝ, 0 < δ →
      P.real {ω | t ≤ |generalizationError P_Z ℓ (S ω) (Wout ω)|} ≤ B_base * Real.exp δ := by
    intro δ hδ
    have hlt : InformationTheory.sibsonMutualInfo ⊤ μ_S κ < ENNReal.ofReal (L_max + δ) := by
      rw [← InformationTheory.maximalLeakage_def, hL_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL_nonneg).mpr (lt_add_of_pos_right L_max hδ)
    rw [InformationTheory.sibsonMutualInfo_def ⊤, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hQ_lt⟩ := hlt
    have : IsProbabilityMeasure Q := hQ
    have hQ_le : InformationTheory.maxDiv (μ_S ⊗ₘ κ) (μ_S.prod Q) ≤
        ENNReal.ofReal (L_max + δ) := by
      simpa [InformationTheory.renyiDiv_top] using hQ_lt.le
    have hdom := (InformationTheory.maxDiv_le_ofReal_iff (add_nonneg hL_nonneg hδ.le)).mp hQ_le
    have hprod_le : (μ_S.prod Q) E ≤
        ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ))))) := by
      rw [Measure.prod_apply_symm hE_meas]
      calc ∫⁻ w, μ_S ((fun s => (s, w)) ⁻¹' E) ∂Q
          ≤ ∫⁻ _, ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ))))) ∂Q := by
            refine lintegral_mono fun w => ?_
            have hslice : (fun s => (s, w)) ⁻¹' E =
                {s : Fin n → 𝒵 | t ≤ |generalizationError P_Z ℓ s w|} := rfl
            rw [hslice]
            have h_tail := single_hypothesis_subGaussian_tail P_Z hn hσ ht h_subg w
            have h_fin : μ_S {s : Fin n → 𝒵 | t ≤ |generalizationError P_Z ℓ s w|} ≠ ∞ :=
              measure_ne_top μ_S _
            rw [← ENNReal.ofReal_toReal h_fin]
            refine ENNReal.ofReal_le_ofReal ?_
            change μ_S.real {s : Fin n → 𝒵 | t ≤ |generalizationError P_Z ℓ s w|} ≤ _
            rw [show μ_S = Measure.pi fun _ : Fin n => P_Z from hS_iid]
            exact h_tail
        _ = ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ))))) := by
            simp
    have h_enn_bound :
        P {ω | t ≤ |generalizationError P_Z ℓ (S ω) (Wout ω)|} ≤
          ENNReal.ofReal (B_base * Real.exp δ) := by
      rw [h_prob_eq]
      calc (μ_S ⊗ₘ κ) E
          ≤ (ENNReal.ofReal (Real.exp (L_max + δ)) • (μ_S.prod Q)) E := hdom E
        _ = ENNReal.ofReal (Real.exp (L_max + δ)) * (μ_S.prod Q) E := by
            simp [_root_.smul_apply, smul_eq_mul]
        _ ≤ ENNReal.ofReal (Real.exp (L_max + δ)) *
              ENNReal.ofReal (2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ))))) :=
            mul_le_mul_right hprod_le _
        _ = ENNReal.ofReal (B_base * Real.exp δ) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
            congr 1
            dsimp [B_base]
            calc Real.exp (L_max + δ) * (2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)))))
                = 2 * (Real.exp (L_max + δ) *
                    Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ))))) := by
                    ring
              _ = 2 * Real.exp ((L_max + δ) + -((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)))) := by
                    rw [← Real.exp_add]
              _ = 2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)) - L_max) + δ) := by
                    congr 2
                    ring
              _ = 2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)) - L_max)) * Real.exp δ := by
                    rw [Real.exp_add]
                    ring
    calc P.real {ω | t ≤ |generalizationError P_Z ℓ (S ω) (Wout ω)|}
        ≤ (ENNReal.ofReal (B_base * Real.exp δ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn_bound
      _ = B_base * Real.exp δ :=
          ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.exp_nonneg _))
  let : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have h_tendsto : Filter.Tendsto (fun δ : ℝ => B_base * Real.exp δ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (B_base * Real.exp 0)) :=
    ((Real.continuous_exp.tendsto 0).const_mul B_base).mono_left nhdsWithin_le_nhds
  have h_le_lim : P.real {ω | t ≤ |generalizationError P_Z ℓ (S ω) (Wout ω)|} ≤
      B_base * Real.exp 0 :=
    ge_of_tendsto h_tendsto (eventually_nhdsWithin_of_forall fun δ hδ => h_delta δ hδ)
  simpa [B_base] using h_le_lim

namespace NoisyIterativeAlgorithm

variable {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
  [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
  [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]

/-- End-to-end sub-Gaussian high-probability generalization error bound for a noisy iterative
algorithm combining Proposition 3 (`main.tex:253-260`) with Eq. (12) (`main.tex:194-196`).
-/
theorem prob_abs_generalizationError_ge_le
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (P_Z : Measure 𝒵) [IsProbabilityMeasure P_Z]
    (hn : 1 ≤ n) {σSq : ℝ≥0} (hσ : 0 < σSq) {t : ℝ} (ht : 0 ≤ t)
    {ℓ : (Fin d → ℝ) → 𝒵 → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hS_iid : P.map alg.S = Measure.pi fun _ : Fin n => P_Z)
    (h_subg : ∀ w : Fin d → ℝ,
      ProbabilityTheory.HasSubgaussianMGF (fun z => ℓ w z - trueRisk P_Z ℓ w) σSq P_Z)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    (hf0 : ∀ s : Fin T, IsMaximizedAtZero (alg.f s))
    (hf_meas : ∀ s : Fin T, Measurable
      (fun w => ⨆ x : lpBall d alg.p 0 (alg.η s * alg.L), alg.f s (w - x.1)))
    (hf_int : ∀ s : Fin T, Integrable
      (fun w => ⨆ x : lpBall d alg.p 0 (alg.η s * alg.L), alg.f s (w - x.1)) volume) :
    P.real {ω | t ≤ |generalizationError P_Z ℓ (alg.S ω) (alg.output ω)|} ≤
      2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)) -
        ∑ s : Fin T, Real.log (propGeneralStepTerm alg s))) := by
  have h_enn := alg.maximalLeakage_output_le_ofReal hW0 hf0 hf_meas hf_int
  have h_lt_top :
      InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) < ∞ :=
    h_enn.trans_lt ENNReal.ofReal_lt_top
  have h_tail := Papers.arxiv_2302_14518.prob_abs_generalizationError_ge_le
    P P_Z hn hσ ht hℓ_meas alg.measurable_S hS_iid alg.measurable_output h_subg h_lt_top
  have h_leak_real := alg.toReal_maximalLeakage_output_le hW0 hf0 hf_meas hf_int
  refine h_tail.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  linarith

end NoisyIterativeAlgorithm

attribute [nolint defsWithUnderscore] ennLog ennPropGeneralStepTerm propGeneralStepTerm

end Papers.arxiv_2302_14518
