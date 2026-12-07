module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2610_33516.DyadicBenchmark
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.StochasticOrder
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Random Metric Proxy Tree-Angle Lower Bounds

Formalization of the probabilistic tree weak-learner cosine angle lower bounds for random metric
models (`rem:distributional-proxy-viewpoint`, `lem:tree-dyadic-lower-bound`,
`thm:tree-dyadic-lower-bound`, and `thm:tree-average-main`) from Section 4.1 and Appendix F of
Nikita Zozoulenko, Daniel Falkowski, Thomas Cass, and Lukas Gonon, *Affine-invariant Cubic Newton
with Weak Learners* (`arXiv:2610.33516v1`), under standard Lean axioms.

## Main declarations

- `ae_injective_coord_of_iIndepFun` and `ae_injective_first_coord_uniformBox`: almost-sure
  injectivity of first coordinates for i.i.d. atomless / `Uniform([0, 1]^p)` samples.
- `MetricModel`, `MetricModel.identityUniform`, `MetricModel.kernel`, `MetricModel.prob`, and
  `MetricModel.proxyTreeCosine`: random metric model `(Ω₀, P₀, X, A)` and joint proxy cosine.
- `MetricModel.ae_proxyTreeCosine_eq_weakCosineAngle`: identification of `M.proxyTreeCosine` with
  `weakCosineAngle` on the realized tree class and Hessian metric.
- `MetricModel.measureReal_proxyTreeCosine_le`: distributional proxy viewpoint via disintegration.
- `MetricModel.exists_hasLaw_beta_le_proxyTreeCosine_sq`,
  `MetricModel.beta_tail_le_measureReal_proxyTreeCosine_sq`,
  `MetricModel.one_sub_cdf_beta_le_measureReal_proxyTreeCosine_sq`,
  `MetricModel.cdf_proxyTreeCosine_sq_le_cdf_beta`, and
  `MetricModel.ae_proxyTreeCosine_eq_one_of_le_two_pow`: Beta minorant, tail/CDF stochastic
  domination for `2^J < n`, and exact unit cosine for `n ≤ 2^J`.
- `MetricModel.le_integral_proxyTreeCosine_sq`,
  `MetricModel.gamma_ratio_le_integral_proxyTreeCosine`,
  `MetricModel.integral_proxyTreeCosine_eq_one_of_le_two_pow`,
  `MetricModel.integral_proxyTreeCosine_sq_eq_one_of_le_two_pow`,
  `gammaRatio_div_asymptotic_bound`, and `isBigO_gammaRatio_div_sub_one`: expectation bounds
  and Wendel Gamma-ratio asymptotics.

## Source correspondence

Reference: `references.tex` (`arXiv:2610.33516v1`).

- `rem:distributional-proxy-viewpoint` — `MetricModel.measureReal_proxyTreeCosine_le`.
- `lem:tree-dyadic-lower-bound` — `MetricModel.exists_hasLaw_beta_le_proxyTreeCosine_sq`,
  `MetricModel.beta_tail_le_measureReal_proxyTreeCosine_sq`,
  `MetricModel.one_sub_cdf_beta_le_measureReal_proxyTreeCosine_sq`,
  `MetricModel.cdf_proxyTreeCosine_sq_le_cdf_beta`, and
  `MetricModel.ae_proxyTreeCosine_eq_one_of_le_two_pow`.
- `thm:tree-dyadic-lower-bound` and `thm:tree-average-main` —
  `MetricModel.le_integral_proxyTreeCosine_sq`,
  `MetricModel.gamma_ratio_le_integral_proxyTreeCosine`,
  `MetricModel.integral_proxyTreeCosine_eq_one_of_le_two_pow`,
  `MetricModel.integral_proxyTreeCosine_sq_eq_one_of_le_two_pow`,
  `gammaRatio_div_asymptotic_bound`, and `isBigO_gammaRatio_div_sub_one`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

noncomputable section

namespace Papers.arxiv_2610_33516

section RandomMetricProxy

private lemma measurableSet_ne_of_measurable {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : α | f x ≠ g x} := by
  have hsub : {x : α | f x ≠ g x} = ((fun x ↦ f x - g x) ⁻¹' {0})ᶜ := by
    ext x; simp [sub_eq_zero]
  rw [hsub]; exact ((hf.sub hg) (measurableSet_singleton 0)).compl

/-- Independent random vectors in `Fin p → ℝ` whose common law gives zero mass to every
first-coordinate hyperplane have pairwise distinct first coordinates almost surely. -/
theorem ae_injective_coord_of_iIndepFun {n p : ℕ} (hp : 0 < p) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → (Fin p → ℝ)}
    {μ : Measure (Fin p → ℝ)} [SigmaFinite μ] (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P)
    (hatom : ∀ c : ℝ, μ {v : Fin p → ℝ | v ⟨0, hp⟩ = c} = 0) :
    ∀ᵐ ω ∂P, Function.Injective (fun i : Fin n ↦ X i ω ⟨0, hp⟩) := by
  have hpair_zero : ∀ i j : Fin n, i ≠ j → P {ω | X i ω ⟨0, hp⟩ = X j ω ⟨0, hp⟩} = 0 := by
    intro i j hij
    have hjoint : HasLaw (fun ω ↦ (X i ω, X j ω)) (μ.prod μ) P :=
      (hindep.indepFun hij).hasLaw_prod (hlaw i) (hlaw j)
    let diagSet : Set ((Fin p → ℝ) × (Fin p → ℝ)) := {q | q.1 ⟨0, hp⟩ = q.2 ⟨0, hp⟩}
    have hdiag_meas : MeasurableSet diagSet :=
      (isClosed_eq ((continuous_apply (⟨0, hp⟩ : Fin p)).comp continuous_fst)
        ((continuous_apply (⟨0, hp⟩ : Fin p)).comp continuous_snd)).measurableSet
    have hpre : {ω | X i ω ⟨0, hp⟩ = X j ω ⟨0, hp⟩} =
        (fun ω ↦ (X i ω, X j ω)) ⁻¹' diagSet := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hjoint.aemeasurable hdiag_meas,
      hjoint.map_eq, Measure.prod_apply hdiag_meas]
    have hsec : ∀ u : Fin p → ℝ, μ (Prod.mk u ⁻¹' diagSet) = 0 := fun u ↦ by
      have heq : Prod.mk u ⁻¹' diagSet = {v : Fin p → ℝ | v ⟨0, hp⟩ = u ⟨0, hp⟩} := by
        ext v; simp [diagSet, eq_comm]
      rw [heq, hatom]
    simp_rw [hsec, lintegral_zero]
  have hall : ∀ i j : Fin n, ∀ᵐ ω ∂P, X i ω ⟨0, hp⟩ = X j ω ⟨0, hp⟩ → i = j := by
    intro i j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ _ ↦ hij
    · rw [ae_iff]
      have hsub : {ω | ¬ (X i ω ⟨0, hp⟩ = X j ω ⟨0, hp⟩ → i = j)} ⊆
          {ω | X i ω ⟨0, hp⟩ = X j ω ⟨0, hp⟩} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, not_imp] at hω ⊢; exact hω.1
      exact measure_mono_null hsub (hpair_zero i j hij)
  simp_rw [Function.Injective, ae_all_iff]; exact hall

/-- Independent `Uniform([0, 1]^p)` sample vectors `X_1, …, X_n` have pairwise distinct first
coordinates almost surely. -/
theorem ae_injective_first_coord_uniformBox {n p : ℕ} (hp : 0 < p) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → (Fin p → ℝ)}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i,
      HasLaw (X i) (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, Function.Injective (fun i : Fin n ↦ X i ω ⟨0, hp⟩) := by
  refine ae_injective_coord_of_iIndepFun hp hindep hlaw fun c ↦ ?_
  have hmp := measurePreserving_eval (fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure 0 1)
    ⟨0, hp⟩
  have hpre : {v : Fin p → ℝ | v ⟨0, hp⟩ = c} =
      Function.eval (⟨0, hp⟩ : Fin p) ⁻¹' ({c} : Set ℝ) := rfl
  rw [hpre, hmp.measure_preimage (measurableSet_singleton c).nullMeasurableSet,
    TauCeti.Probability.uniformMeasure_apply]
  have hvol0 : volume (({c} : Set ℝ) ∩ Set.Ioc 0 1) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [hvol0, mul_zero]

/-- Random metric model $\mathsf Q$ on `EmpiricalVec n` with feature dimension `p`: a base
probability space `(Ω₀, P₀)` carrying a measurable sample configuration `X : Ω₀ → Fin n → Fin p → ℝ`
whose first coordinates are pairwise distinct `P₀`-almost surely, and a measurable family of
operators `A : Ω₀ → (EmpiricalVec n →L[ℝ] EmpiricalVec n)` that are strictly positive
`P₀`-almost surely. -/
structure MetricModel (n p : ℕ) (hp : 0 < p) where
  /-- Base probability space parametrizing `(X, A)`. -/
  Ω₀ : Type*
  /-- Measurable space structure on `Ω₀`. -/
  [measurableSpace₀ : MeasurableSpace Ω₀]
  /-- Probability measure on `Ω₀`. -/
  P₀ : Measure Ω₀
  /-- `P₀` is a probability measure. -/
  [isProbabilityMeasure₀ : IsProbabilityMeasure P₀]
  /-- Random sample configuration `X : Ω₀ → Fin n → Fin p → ℝ`. -/
  X : Ω₀ → Fin n → Fin p → ℝ
  /-- Measurability of `X`. -/
  measurable_X : Measurable X
  /-- First coordinates of `X` are pairwise distinct `P₀`-almost surely. -/
  ae_injective_X : ∀ᵐ ω₀ ∂P₀, Function.Injective (fun i : Fin n ↦ X ω₀ i ⟨0, hp⟩)
  /-- Random metric operator `A : Ω₀ → (EmpiricalVec n →L[ℝ] EmpiricalVec n)`. -/
  A : Ω₀ → (EmpiricalVec n →L[ℝ] EmpiricalVec n)
  /-- Measurability of `A`. -/
  measurable_A : Measurable A
  /-- `A` is strictly positive `P₀`-almost surely. -/
  ae_isStrictlyPositive_A : ∀ᵐ ω₀ ∂P₀, IsStrictlyPositive (A ω₀)

attribute [local instance] MetricModel.measurableSpace₀ MetricModel.isProbabilityMeasure₀

/-- Canonical identity-metric model $\mathsf Q_I$ with i.i.d. `Uniform([0, 1]^p)` samples and
deterministic operator `A = 1`. -/
def MetricModel.identityUniform (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    MetricModel n p hp where
  Ω₀ := Fin n → Fin p → ℝ
  P₀ := Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure 0 1
  X := id
  measurable_X := measurable_id
  ae_injective_X := by
    let μ := Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure 0 1
    have hind : iIndepFun (fun (i : Fin n) (x : Fin n → Fin p → ℝ) ↦ x i) (Measure.pi fun _ ↦ μ) :=
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    have hlaw : ∀ i : Fin n, HasLaw (fun x : Fin n → Fin p → ℝ ↦ x i) μ (Measure.pi fun _ ↦ μ) :=
      fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    exact ae_injective_first_coord_uniformBox hp hind hlaw
  A := fun _ ↦ 1
  measurable_A := measurable_const
  ae_isStrictlyPositive_A := Filter.Eventually.of_forall fun _ ↦ isStrictlyPositive_one_emp hn

/-- Conditional Markov kernel drawing $U_A \mid (X, A) \sim \mathrm{Unif}(S_A(\mathcal H_X))$. -/
def MetricModel.kernel {n p : ℕ} {hp : 0 < p} (M : MetricModel n p hp) :
    Kernel M.Ω₀ (EmpiricalVec n) :=
  (metricSphereKernel n).comap M.A M.measurable_A

/-- `M.kernel` is a Markov kernel whenever `NeZero n`. -/
instance MetricModel.isMarkovKernel_kernel {n p : ℕ} {hp : 0 < p} (M : MetricModel n p hp)
    [NeZero n] : IsMarkovKernel M.kernel := by
  dsimp only [MetricModel.kernel]; infer_instance

/-- Almost surely under `M.P₀`, `M.kernel ω₀` coincides with `uniformMetricSphereMeasure (M.A ω₀)`.
-/
theorem MetricModel.ae_kernel_eq_uniformMetricSphereMeasure {n p : ℕ} {hp : 0 < p}
    (M : MetricModel n p hp) :
    ∀ᵐ ω₀ ∂M.P₀, M.kernel ω₀ = uniformMetricSphereMeasure (M.A ω₀) := by
  filter_upwards [M.ae_isStrictlyPositive_A] with ω₀ hω₀
  exact metricSphereKernel_apply_of_isStrictlyPositive hω₀

/-- Joint probability measure $P_0 \otimes \kappa$ on $\Omega_0 \times \mathcal{H}_X$ of a metric
model `M`. -/
def MetricModel.prob {n p : ℕ} {hp : 0 < p} (M : MetricModel n p hp) (hn : 0 < n) :
    Measure (M.Ω₀ × EmpiricalVec n) :=
  have : NeZero n := ⟨hn.ne'⟩
  M.P₀ ⊗ₘ M.kernel

/-- `M.prob hn` is a probability measure whenever `0 < n`. -/
instance MetricModel.isProbabilityMeasure_prob {n p : ℕ} {hp : 0 < p} (M : MetricModel n p hp)
    (hn : 0 < n) : IsProbabilityMeasure (M.prob hn) := by
  have : NeZero n := ⟨hn.ne'⟩
  dsimp only [MetricModel.prob]; infer_instance

/-- Random depth-`J` metric proxy tree cosine
$\widehat{\Theta}_{n,p,J}^{\mathrm{prox}, \mathsf Q} = \Theta_J(X; U_A \mid A)$. -/
def MetricModel.proxyTreeCosine {n p : ℕ} {hp : 0 < p} (M : MetricModel n p hp) (J : ℕ)
    (ω : M.Ω₀ × EmpiricalVec n) : ℝ :=
  empiricalTreeCosine J (M.X ω.1) ω.2 (M.A ω.1)

/-- Unfolding lemma for `MetricModel.proxyTreeCosine`. -/
theorem MetricModel.proxyTreeCosine_def {n p : ℕ} {hp : 0 < p} (M : MetricModel n p hp) (J : ℕ)
    (ω : M.Ω₀ × EmpiricalVec n) :
    M.proxyTreeCosine J ω = empiricalTreeCosine J (M.X ω.1) ω.2 (M.A ω.1) := (rfl)

private def leafSubspaceOfPat {n : ℕ} (q : Fin n → List Bool) :
    Submodule ℝ (EmpiricalVec n) where
  carrier := {g | ∀ i j : Fin n, q i = q j → g.ofFun i = g.ofFun j}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb i j h := by simp [ha i j h, hb i j h]
  smul_mem' c _ ha i j h := by simp [ha i j h]

private lemma measurable_pi_top_list {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : α → Fin n → List Bool}
    (hf : ∀ i : Fin n, @Measurable α (List Bool) _ ⊤ (fun x ↦ f x i)) :
    @Measurable α (Fin n → List Bool) _ ⊤ f := by
  intro s _
  have hunion : f ⁻¹' s = ⋃ q ∈ s, ⋂ i : Fin n, (fun x ↦ f x i) ⁻¹' {q i} := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨f x, hx, fun _ ↦ rfl⟩,
      fun ⟨q, hq, hxq⟩ ↦ by have : f x = q := funext hxq; rwa [this]⟩
  rw [hunion]
  exact MeasurableSet.biUnion s.to_countable fun q _ ↦ MeasurableSet.iInter fun i ↦ hf i trivial

private lemma measurable_ite_top {α : Type*} [MeasurableSpace α] {p : α → Prop}
    [DecidablePred p] (hp : MeasurableSet {x : α | p x}) {f g : α → List Bool}
    (hf : @Measurable α (List Bool) _ ⊤ f) (hg : @Measurable α (List Bool) _ ⊤ g) :
    @Measurable α (List Bool) _ ⊤ (fun x ↦ if p x then f x else g x) := by
  intro s _
  have hpre : (fun x ↦ if p x then f x else g x) ⁻¹' s =
      ({x : α | p x} ∩ f ⁻¹' s) ∪ ({x : α | p x}ᶜ ∩ g ⁻¹' s) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_compl_iff]; split_ifs with h <;> simp [h]
  rw [hpre]; exact (hp.inter (hf trivial)).union (hp.compl.inter (hg trivial))

private lemma measurable_countable_piece {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [Countable β] {f : α → β} (hf : @Measurable α β _ ⊤ f) {g : β → α → γ}
    (hg : ∀ b : β, Measurable (g b)) : Measurable (fun x : α ↦ g (f x) x) := by
  intro s hs
  have hpre : (fun x : α ↦ g (f x) x) ⁻¹' s = ⋃ b : β, (f ⁻¹' {b}) ∩ (g b ⁻¹' s) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨f x, rfl, hx⟩, fun ⟨b, hb, hx⟩ ↦ hb ▸ hx⟩
  rw [hpre]; exact MeasurableSet.iUnion fun b ↦ (hf trivial).inter (hg b hs)

private lemma measurable_proj_fixed_subspace {n : ℕ} (V : Submodule ℝ (EmpiricalVec n)) :
    Measurable (fun q : (EmpiricalVec n →L[ℝ] EmpiricalVec n) × EmpiricalVec n ↦
      invSqrtPos q.1 (projSubspace (V.map (CFC.sqrt q.1).toLinearMap) (CFC.sqrt q.1 q.2))) := by
  have heval : Measurable
      (fun p : (EmpiricalVec n →L[ℝ] EmpiricalVec n) × EmpiricalVec n ↦ p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous.measurable
  have hcomp_op : Measurable
      (fun A : EmpiricalVec n →L[ℝ] EmpiricalVec n ↦ (CFC.sqrt A).comp V.subtypeL) :=
    ((ContinuousLinearMap.compL ℝ V (EmpiricalVec n) (EmpiricalVec n)).flip V.subtypeL).continuous
      |>.measurable.comp measurable_cfc_sqrt_emp
  have hstar : Measurable
      (fun A : EmpiricalVec n →L[ℝ] EmpiricalVec n ↦
        (V.map (CFC.sqrt A).toLinearMap).starProjection) := by
    have heq : (fun A : EmpiricalVec n →L[ℝ] EmpiricalVec n ↦
          (V.map (CFC.sqrt A).toLinearMap).starProjection) =
        (fun A : EmpiricalVec n →L[ℝ] EmpiricalVec n ↦
          ((CFC.sqrt A).comp V.subtypeL).range.starProjection) := by
      funext A; congr 1; ext y; simp [Submodule.mem_map, LinearMap.mem_range]
    rw [heq]; exact hcomp_op.starProjection_range
  have hinner : Measurable
      (fun q : (EmpiricalVec n →L[ℝ] EmpiricalVec n) × EmpiricalVec n ↦
        projSubspace (V.map (CFC.sqrt q.1).toLinearMap) (CFC.sqrt q.1 q.2)) :=
    heval.comp ((hstar.comp measurable_fst).prodMk
      (heval.comp ((measurable_cfc_sqrt_emp.comp measurable_fst).prodMk measurable_snd)))
  exact heval.comp ((measurable_invSqrtPos.comp measurable_fst).prodMk hinner)

private lemma measurable_norm_proj_of_pat {n : ℕ} {α : Type*} [MeasurableSpace α]
    {A : α → (EmpiricalVec n →L[ℝ] EmpiricalVec n)} (hA : Measurable A)
    {u : α → EmpiricalVec n} (hu : Measurable u)
    {pat : α → (Fin n → List Bool)} (hpat : @Measurable α (Fin n → List Bool) _ ⊤ pat) :
    Measurable (fun x : α ↦
      ‖CFC.sqrt (A x) (invSqrtPos (A x)
        (projSubspace ((leafSubspaceOfPat (pat x)).map (CFC.sqrt (A x)).toLinearMap)
          (CFC.sqrt (A x) (u x))))‖) := by
  have heval : Measurable
      (fun r : (EmpiricalVec n →L[ℝ] EmpiricalVec n) × EmpiricalVec n ↦ r.1 r.2) :=
    isBoundedBilinearMap_apply.continuous.measurable
  have hproj := measurable_countable_piece hpat fun patVal ↦
    (measurable_proj_fixed_subspace (leafSubspaceOfPat patVal)).comp (hA.prodMk hu)
  exact continuous_norm.measurable.comp
    (heval.comp ((measurable_cfc_sqrt_emp.comp hA).prodMk hproj))

private def evalTemplate {n p : ℕ} :
    {J : ℕ} → TreeTemplate n p J → (Fin n → Fin p → ℝ) → AxisAlignedTree p
  | _, .leaf => fun _ ↦ .leaf 0
  | _, .split splitIdx coord left right => fun X ↦
      let thresh := match splitIdx with
        | some i => X i coord
        | none =>
            if h : (Finset.univ : Finset (Fin n)).Nonempty then
              (Finset.univ.inf' h (fun i ↦ X i coord)) - 1
            else 0
      .split coord thresh (evalTemplate left X) (evalTemplate right X)

private lemma evalTemplate_depth_le {n p : ℕ} {J : ℕ} (B : TreeTemplate n p J)
    (X : Fin n → Fin p → ℝ) : (evalTemplate B X).depth ≤ J := by
  induction B with
  | leaf => simp [evalTemplate]
  | split splitIdx coord left right ihl ihr =>
      simp only [evalTemplate, AxisAlignedTree.depth_split]; omega

private lemma exists_evalTemplate_leafPath_eq {n p : ℕ} (X : Fin n → Fin p → ℝ) :
    ∀ (T : AxisAlignedTree p) (J : ℕ), T.depth ≤ J →
      ∃ B : TreeTemplate n p J, ∀ i : Fin n, (evalTemplate B X).leafPath (X i) = T.leafPath (X i)
  | .leaf _, J, _ => ⟨.leaf, fun i ↦ by rw [evalTemplate, AxisAlignedTree.leafPath_leaf,
      AxisAlignedTree.leafPath_leaf]⟩
  | .split coord thresh left right, 0, hT => by simp at hT
  | .split coord thresh left right, J + 1, hT => by
      simp only [AxisAlignedTree.depth_split] at hT
      obtain ⟨BL, hBL⟩ := exists_evalTemplate_leafPath_eq X left J (by omega)
      obtain ⟨BR, hBR⟩ := exists_evalTemplate_leafPath_eq X right J (by omega)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨.split none coord BL BR, fun i ↦ Fin.elim0 i⟩
      · classical
        let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ X i coord ≤ thresh)
        by_cases hA : A.Nonempty
        · obtain ⟨i₀, hi₀A, hi₀max⟩ := Finset.exists_max_image A (fun i ↦ X i coord) hA
          have hi₀le : X i₀ coord ≤ thresh := (Finset.mem_filter.mp hi₀A).2
          refine ⟨.split (some i₀) coord BL BR, fun i ↦ ?_⟩
          simp only [evalTemplate, AxisAlignedTree.leafPath_split]
          have hiff : X i coord ≤ X i₀ coord ↔ X i coord ≤ thresh :=
            ⟨fun h ↦ h.trans hi₀le, fun h ↦ hi₀max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)⟩
          by_cases h1 : X i coord ≤ thresh
          · have h2 : X i coord ≤ X i₀ coord := hiff.mpr h1; simp [h1, h2, hBL i]
          · have h2 : ¬ X i coord ≤ X i₀ coord := fun h ↦ h1 (hiff.mp h); simp [h1, h2, hBR i]
        · have hnone : ∀ i : Fin n, ¬ X i coord ≤ thresh := fun i hi ↦
            hA ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          refine ⟨.split none coord BL BR, fun i ↦ ?_⟩
          simp only [evalTemplate, AxisAlignedTree.leafPath_split, huniv, ↓reduceDIte]
          have hlt : Finset.univ.inf' huniv (fun j ↦ X j coord) - 1 < X i coord := by
            have := Finset.inf'_le (fun j : Fin n ↦ X j coord) (Finset.mem_univ i); linarith
          simp [hlt.not_ge, hnone i, hBR i]

private lemma empiricalTreeCosine_eq_sup_evalTemplate {n p J : ℕ} {X : Fin n → Fin p → ℝ}
    {f : EmpiricalVec n} {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (hf : f ≠ 0) :
    empiricalTreeCosine J X f A =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun B : TreeTemplate n p J ↦
          empMetricNorm A (empMetricProj A (leafSubspace (evalTemplate B X) X) f) /
            empMetricNorm A f) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hEq⟩ := exists_tree_empiricalTreeCosine_eq_proj hA hf
    obtain ⟨B, hB⟩ := exists_evalTemplate_leafPath_eq X T J hT
    have hsub : leafSubspace T X = leafSubspace (evalTemplate B X) X := by
      ext g; simp [mem_leafSubspace, hB]
    rw [hEq, hsub]
    exact Finset.le_sup' (fun B' : TreeTemplate n p J ↦
      empMetricNorm A (empMetricProj A (leafSubspace (evalTemplate B' X) X) f) / empMetricNorm A f)
      (Finset.mem_univ B)
  · refine Finset.sup'_le _ _ fun B _ ↦ ?_
    obtain ⟨B', hB'⟩ := TreeTemplate.exists_template_leafSubspace_eq X (evalTemplate B X)
      (evalTemplate_depth_le B X)
    rw [empiricalTreeCosine_eq_sup_proj hA hf, ← hB']
    exact Finset.le_sup' (fun B'' : TreeTemplate n p J ↦
      empMetricNorm A (empMetricProj A (leafSubspace (B''.toTree X) X) f) / empMetricNorm A f)
      (Finset.mem_univ B')

private lemma measurable_leafPath_evalTemplate {n p J : ℕ} (B : TreeTemplate n p J) :
    @Measurable (Fin n → Fin p → ℝ) (Fin n → List Bool) _ ⊤
      (fun X : Fin n → Fin p → ℝ ↦ fun i : Fin n ↦ (evalTemplate B X).leafPath (X i)) := by
  classical
  refine measurable_pi_top_list fun i ↦ ?_
  induction B with
  | leaf =>
      simpa only [evalTemplate, AxisAlignedTree.leafPath_leaf] using
        @measurable_const (List Bool) (Fin n → Fin p → ℝ) ⊤ _ []
  | split splitIdx coord left right ihl ihr =>
      dsimp only [evalTemplate]; simp_rw [AxisAlignedTree.leafPath_split]
      have hconsF : @Measurable (List Bool) (List Bool) ⊤ ⊤ (fun l ↦ false :: l) :=
        fun _ _ ↦ trivial
      have hconsT : @Measurable (List Bool) (List Bool) ⊤ ⊤ (fun l ↦ true :: l) :=
        fun _ _ ↦ trivial
      have h1 : @Measurable (Fin n → Fin p → ℝ) (List Bool) _ ⊤
          (fun X ↦ false :: (evalTemplate left X).leafPath (X i)) := hconsF.comp ihl
      have h2 : @Measurable (Fin n → Fin p → ℝ) (List Bool) _ ⊤
          (fun X ↦ true :: (evalTemplate right X).leafPath (X i)) := hconsT.comp ihr
      cases splitIdx with
      | some i₀ =>
          have hset : MeasurableSet {X : Fin n → Fin p → ℝ | X i coord ≤ X i₀ coord} :=
            (isClosed_le ((continuous_apply coord).comp (continuous_apply i))
              ((continuous_apply coord).comp (continuous_apply i₀))).measurableSet
          exact measurable_ite_top hset h1 h2
      | none =>
          by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
          · have hcont : Continuous (fun X : Fin n → Fin p → ℝ ↦
                (Finset.univ.inf' hne fun j ↦ X j coord) - 1) := by
              have hinf : Continuous (fun X : Fin n → Fin p → ℝ ↦
                  Finset.univ.inf' hne fun j ↦ X j coord) :=
                continuous_iff_continuousAt.2 fun _ ↦
                  ContinuousAt.finset_inf'_apply _ fun j _ ↦
                    ((continuous_apply coord).comp (continuous_apply j)).continuousAt
              exact hinf.sub continuous_const
            have hset : MeasurableSet {X : Fin n → Fin p → ℝ |
                X i coord ≤ (Finset.univ.inf' hne fun j ↦ X j coord) - 1} :=
              (isClosed_le ((continuous_apply coord).comp (continuous_apply i)) hcont).measurableSet
            simpa only [hne, ↓reduceDIte] using measurable_ite_top hset h1 h2
          · have hset : MeasurableSet {X : Fin n → Fin p → ℝ | X i coord ≤ (0 : ℝ)} :=
              (isClosed_le ((continuous_apply coord).comp (continuous_apply i))
                continuous_const).measurableSet
            simpa only [hne, ↓reduceDIte] using measurable_ite_top hset h1 h2

/-- Finite-template Borel measurable representative of `empiricalTreeCosine J X u A` on the
strictly positive, nonzero locus. -/
def measurableTreeCosineAux (n p J : ℕ)
    (q : (Fin n → Fin p → ℝ) × (EmpiricalVec n →L[ℝ] EmpiricalVec n) × EmpiricalVec n) : ℝ := by
  classical
  exact if IsStrictlyPositive q.2.1 ∧ q.2.2 ≠ 0 then
    Finset.sup' Finset.univ Finset.univ_nonempty (fun B : TreeTemplate n p J ↦
      ‖CFC.sqrt q.2.1 (invSqrtPos q.2.1
        (projSubspace ((leafSubspace (evalTemplate B q.1) q.1).map (CFC.sqrt q.2.1).toLinearMap)
          (CFC.sqrt q.2.1 q.2.2)))‖ /
        ‖CFC.sqrt q.2.1 q.2.2‖)
  else 0

/-- Borel measurability of the finite-template representative `measurableTreeCosineAux`. -/
lemma measurable_measurableTreeCosineAux (n p J : ℕ) :
    Measurable (measurableTreeCosineAux n p J) := by
  classical
  let Q := (Fin n → Fin p → ℝ) × (EmpiricalVec n →L[ℝ] EmpiricalVec n) × EmpiricalVec n
  have hcond1 : MeasurableSet {q : Q | IsStrictlyPositive q.2.1} :=
    measurableSet_isStrictlyPositive.preimage (measurable_fst.comp measurable_snd)
  have hcond2 : MeasurableSet {q : Q | q.2.2 ≠ 0} :=
    (isClosed_eq (continuous_snd.comp continuous_snd)
      (continuous_const : Continuous (fun _ : Q ↦ (0 : EmpiricalVec n)))
    ).isOpen_compl.measurableSet
  have hcond : MeasurableSet {q : Q | IsStrictlyPositive q.2.1 ∧ q.2.2 ≠ 0} := hcond1.inter hcond2
  have heval : Measurable
      (fun r : (EmpiricalVec n →L[ℝ] EmpiricalVec n) × EmpiricalVec n ↦ r.1 r.2) :=
    isBoundedBilinearMap_apply.continuous.measurable
  have hden : Measurable (fun q : Q ↦ ‖CFC.sqrt q.2.1 q.2.2‖) :=
    continuous_norm.measurable.comp
      (heval.comp ((measurable_cfc_sqrt_emp.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  let g : TreeTemplate n p J → Q → ℝ :=
    fun B q ↦ ‖CFC.sqrt q.2.1 (invSqrtPos q.2.1
      (projSubspace ((leafSubspace (evalTemplate B q.1) q.1).map (CFC.sqrt q.2.1).toLinearMap)
        (CFC.sqrt q.2.1 q.2.2)))‖ /
      ‖CFC.sqrt q.2.1 q.2.2‖
  have hterm : ∀ B : TreeTemplate n p J, Measurable (g B) := by
    intro B
    let pat : (Fin n → Fin p → ℝ) → (Fin n → List Bool) :=
      fun X i ↦ (evalTemplate B X).leafPath (X i)
    have hnum : Measurable
        (fun q : Q ↦ ‖CFC.sqrt q.2.1 (invSqrtPos q.2.1
          (projSubspace ((leafSubspaceOfPat (pat q.1)).map (CFC.sqrt q.2.1).toLinearMap)
            (CFC.sqrt q.2.1 q.2.2)))‖) :=
      measurable_norm_proj_of_pat (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)
        ((measurable_leafPath_evalTemplate B).comp measurable_fst)
    have hgeq : g B = fun q : Q ↦
        ‖CFC.sqrt q.2.1 (invSqrtPos q.2.1
          (projSubspace ((leafSubspaceOfPat (pat q.1)).map (CFC.sqrt q.2.1).toLinearMap)
            (CFC.sqrt q.2.1 q.2.2)))‖ /
          ‖CFC.sqrt q.2.1 q.2.2‖ := by
      funext q; dsimp only [g]
      have hsub : (leafSubspace (evalTemplate B q.1) q.1).map (CFC.sqrt q.2.1).toLinearMap =
          (leafSubspaceOfPat (pat q.1)).map (CFC.sqrt q.2.1).toLinearMap := by
        congr 1; ext v; rw [mem_leafSubspace]; rfl
      rw [projSubspace_congr hsub]
    rw [hgeq]; exact hnum.div hden
  have hsup : Measurable
      (fun q : Q ↦ Finset.sup' Finset.univ Finset.univ_nonempty (fun B ↦ g B q)) := by
    suffices ∀ (s : Finset (TreeTemplate n p J)) (hs : s.Nonempty),
        Measurable (fun q : Q ↦ s.sup' hs (fun B ↦ g B q))
      from this Finset.univ Finset.univ_nonempty
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
        intro _; by_cases hs : s.Nonempty
        · have heq : (fun q : Q ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun B ↦ g B q)) =
              fun q ↦ max (g a q) (s.sup' hs (fun B ↦ g B q)) := by
            funext q; exact Finset.sup'_insert hs (f := fun B ↦ g B q)
          rw [heq]; exact (hterm a).max (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simpa using hterm a
  exact Measurable.ite hcond hsup measurable_const

/-- Agreement of `measurableTreeCosineAux n p J (X, A, u)` with `empiricalTreeCosine J X u A`
whenever `A` is strictly positive. -/
lemma measurableTreeCosineAux_eq_empiricalTreeCosine {n p J : ℕ}
    (X : Fin n → Fin p → ℝ) {A : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hA : IsStrictlyPositive A) (u : EmpiricalVec n) :
    measurableTreeCosineAux n p J (X, A, u) = empiricalTreeCosine J X u A := by
  classical
  dsimp only [measurableTreeCosineAux]
  by_cases hu : u = 0
  · subst hu; simp [empiricalTreeCosine_zero_arg]
  · split_ifs with hcond
    · rw [empiricalTreeCosine_eq_sup_evalTemplate hA hu]
      congr 1; ext B
      rw [invSqrtPos_of_isStrictlyPositive hA, projSubspace_def, ← empMetricProj_def,
        ← empMetricNorm_eq_norm_sqrt hA, ← empMetricNorm_eq_norm_sqrt hA]
    · exact absurd ⟨hA, hu⟩ hcond

/-- **Distributional proxy viewpoint (`rem:distributional-proxy-viewpoint`)**: for every metric
model `M`, depth `J`, and threshold `t`, the CDF of `M.proxyTreeCosine J` is the `M.P₀`-expectation
of the conditional `H`-unit sphere CDFs. -/
theorem MetricModel.measureReal_proxyTreeCosine_le {n p : ℕ} (hn : 0 < n) {hp : 0 < p}
    (M : MetricModel n p hp) (J : ℕ) (t : ℝ) :
    (M.prob hn).real {ω | M.proxyTreeCosine J ω ≤ t} =
      ∫ ω₀, (uniformMetricSphereMeasure (M.A ω₀)).real
        {u | empiricalTreeCosine J (M.X ω₀) u (M.A ω₀) ≤ t} ∂M.P₀ := by
  have : NeZero n := ⟨hn.ne'⟩
  let g_meas : M.Ω₀ × EmpiricalVec n → ℝ :=
    fun ω ↦ measurableTreeCosineAux n p J (M.X ω.1, M.A ω.1, ω.2)
  have hg_meas : Measurable g_meas :=
    (measurable_measurableTreeCosineAux n p J).comp
      ((M.measurable_X.comp measurable_fst).prodMk
        ((M.measurable_A.comp measurable_fst).prodMk measurable_snd))
  have hae_eq : M.proxyTreeCosine J =ᵐ[M.prob hn] g_meas := by
    have hfst : ∀ᵐ ω ∂M.prob hn, IsStrictlyPositive (M.A ω.1) :=
      Measure.ae_compProd_of_ae_fst M.kernel
        (measurableSet_isStrictlyPositive.preimage M.measurable_A) M.ae_isStrictlyPositive_A
    filter_upwards [hfst] with ω hω
    exact (measurableTreeCosineAux_eq_empiricalTreeCosine (M.X ω.1) hω ω.2).symm
  let S : Set (M.Ω₀ × EmpiricalVec n) := {ω | M.proxyTreeCosine J ω ≤ t}
  let S' : Set (M.Ω₀ × EmpiricalVec n) := {ω | g_meas ω ≤ t}
  have hS'_meas : MeasurableSet S' := hg_meas measurableSet_Iic
  have hS_ae : S =ᵐ[M.prob hn] S' := by
    filter_upwards [hae_eq] with ω hω
    change (M.proxyTreeCosine J ω ≤ t) ↔ (g_meas ω ≤ t); rw [hω]
  have hprob_eq : (M.prob hn) S = (M.prob hn) S' := measure_congr hS_ae
  have hcomp_prod : (M.prob hn) S' = ∫⁻ ω₀, M.kernel ω₀ (Prod.mk ω₀ ⁻¹' S') ∂M.P₀ :=
    Measure.compProd_apply hS'_meas
  have hsec_ae :
      (fun ω₀ ↦ (M.kernel ω₀ (Prod.mk ω₀ ⁻¹' S')).toReal) =ᵐ[M.P₀]
        (fun ω₀ ↦ (uniformMetricSphereMeasure (M.A ω₀)).real
          {u | empiricalTreeCosine J (M.X ω₀) u (M.A ω₀) ≤ t}) := by
    filter_upwards [M.ae_isStrictlyPositive_A, M.ae_kernel_eq_uniformMetricSphereMeasure]
      with ω₀ hpos hker
    have hpre_eq : Prod.mk ω₀ ⁻¹' S' =
        {u | empiricalTreeCosine J (M.X ω₀) u (M.A ω₀) ≤ t} := by
      ext u; simp only [Set.mem_preimage, S', Set.mem_ofPred_eq, g_meas]
      exact ⟨fun h ↦ (measurableTreeCosineAux_eq_empiricalTreeCosine (M.X ω₀) hpos u) ▸ h,
        fun h ↦ (measurableTreeCosineAux_eq_empiricalTreeCosine (M.X ω₀) hpos u).symm ▸ h⟩
    rw [hker, hpre_eq, Measure.real]
  have hmeas_sec : Measurable (fun ω₀ ↦ (M.kernel ω₀ (Prod.mk ω₀ ⁻¹' S')).toReal) :=
    (Kernel.measurable_kernel_prodMk_left hS'_meas).ennreal_toReal
  have hnonneg : ∀ᵐ ω₀ ∂M.P₀,
      0 ≤ (uniformMetricSphereMeasure (M.A ω₀)).real
        {u | empiricalTreeCosine J (M.X ω₀) u (M.A ω₀) ≤ t} :=
    Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
  rw [Measure.real, hprob_eq, hcomp_prod,
    integral_eq_lintegral_of_nonneg_ae hnonneg (hmeas_sec.aestronglyMeasurable.congr hsec_ae)]
  congr 1; refine lintegral_congr_ae ?_
  filter_upwards [hsec_ae] with ω₀ hω₀
  rw [← hω₀, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Almost surely under `M.prob hn`, the metric proxy cosine `M.proxyTreeCosine J ω` coincides
with `weakCosineAngle (M.A ω.1) (treeClass J (M.X ω.1)) (-(M.A ω.1 ω.2))`. -/
theorem MetricModel.ae_proxyTreeCosine_eq_weakCosineAngle {n p : ℕ} (hn : 0 < n) {hp : 0 < p}
    (M : MetricModel n p hp) (J : ℕ) :
    ∀ᵐ ω ∂M.prob hn,
      M.proxyTreeCosine J ω =
        weakCosineAngle (M.A ω.1) (treeClass J (M.X ω.1)) (-(M.A ω.1 ω.2)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hfst : ∀ᵐ ω ∂M.prob hn, IsStrictlyPositive (M.A ω.1) :=
    Measure.ae_compProd_of_ae_fst M.kernel
      (measurableSet_isStrictlyPositive.preimage M.measurable_A) M.ae_isStrictlyPositive_A
  filter_upwards [hfst] with ω hpos
  exact (weakCosineAngle_treeClass_neg_hessian hpos ω.2).symm

private lemma MetricModel.aemeasurable_proxyTreeCosine {n p : ℕ} (hn : 0 < n) {hp : 0 < p}
    (M : MetricModel n p hp) (J : ℕ) : AEMeasurable (M.proxyTreeCosine J) (M.prob hn) := by
  have : NeZero n := ⟨hn.ne'⟩
  let g_meas : M.Ω₀ × EmpiricalVec n → ℝ :=
    fun ω ↦ measurableTreeCosineAux n p J (M.X ω.1, M.A ω.1, ω.2)
  have hg_meas : Measurable g_meas :=
    (measurable_measurableTreeCosineAux n p J).comp
      ((M.measurable_X.comp measurable_fst).prodMk
        ((M.measurable_A.comp measurable_fst).prodMk measurable_snd))
  have hae_eq : M.proxyTreeCosine J =ᵐ[M.prob hn] g_meas := by
    have hfst : ∀ᵐ ω ∂M.prob hn, IsStrictlyPositive (M.A ω.1) :=
      Measure.ae_compProd_of_ae_fst M.kernel
        (measurableSet_isStrictlyPositive.preimage M.measurable_A) M.ae_isStrictlyPositive_A
    filter_upwards [hfst] with ω hω
    exact (measurableTreeCosineAux_eq_empiricalTreeCosine (M.X ω.1) hω ω.2).symm
  exact hg_meas.aemeasurable.congr hae_eq.symm

private lemma MetricModel.ae_proxyTreeCosine_bounds {n p : ℕ} (hn : 0 < n) {hp : 0 < p}
    (M : MetricModel n p hp) (J : ℕ) :
    ∀ᵐ ω ∂M.prob hn, 0 ≤ M.proxyTreeCosine J ω ∧ M.proxyTreeCosine J ω ≤ 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hfst : ∀ᵐ ω ∂M.prob hn, IsStrictlyPositive (M.A ω.1) :=
    Measure.ae_compProd_of_ae_fst M.kernel
      (measurableSet_isStrictlyPositive.preimage M.measurable_A) M.ae_isStrictlyPositive_A
  filter_upwards [hfst] with ω hA
  by_cases hu : ω.2 = 0
  · rw [MetricModel.proxyTreeCosine_def, hu, empiricalTreeCosine_zero_arg]
    exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨empiricalTreeCosine_nonneg hA hu, empiricalTreeCosine_le_one hA hu⟩

private lemma MetricModel.integrable_proxyTreeCosine {n p : ℕ} (hn : 0 < n) {hp : 0 < p}
    (M : MetricModel n p hp) (J : ℕ) : Integrable (M.proxyTreeCosine J) (M.prob hn) := by
  refine Integrable.of_bound (M.aemeasurable_proxyTreeCosine hn J).aestronglyMeasurable 1 ?_
  filter_upwards [M.ae_proxyTreeCosine_bounds hn J] with ω ⟨h0, h1⟩
  rw [Real.norm_of_nonneg h0]; exact h1

private lemma MetricModel.integrable_proxyTreeCosine_sq {n p : ℕ} (hn : 0 < n) {hp : 0 < p}
    (M : MetricModel n p hp) (J : ℕ) :
    Integrable (fun ω ↦ M.proxyTreeCosine J ω ^ 2) (M.prob hn) := by
  refine Integrable.of_bound
    ((M.aemeasurable_proxyTreeCosine hn J).pow_const 2).aestronglyMeasurable 1 ?_
  filter_upwards [M.ae_proxyTreeCosine_bounds hn J] with ω ⟨h0, h1⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith

private lemma measurable_orderStat {n : ℕ} (k : Fin n) :
    Measurable (fun f : Fin n → ℝ ↦ (f ∘ Tuple.sort f) k) := by
  refine measurable_of_Iic fun c ↦ ?_
  have heq : (fun f : Fin n → ℝ ↦ (f ∘ Tuple.sort f) k) ⁻¹' Set.Iic c =
      ⋃ (s : Finset (Fin n)) (_ : s.card = k.1 + 1), ⋂ i ∈ s, {f : Fin n → ℝ | f i ≤ c} := by
    ext f; simp only [Set.mem_preimage, Set.mem_Iic, Function.comp_apply, Set.mem_iUnion,
      Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hle
      refine ⟨(Finset.Iic k).image (Tuple.sort f), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (Tuple.sort f).injective, Fin.card_Iic]
      · intro i hi; rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
        exact ((Tuple.monotone_sort f) (Finset.mem_Iic.mp hj)).trans hle
    · rintro ⟨s, hcard, hs⟩
      let t := s.image (Tuple.sort f).symm
      have ht_card : t.card = k.1 + 1 := by
        rw [Finset.card_image_of_injective _ (Tuple.sort f).symm.injective, hcard]
      have hex : ∃ j ∈ t, k ≤ j := by
        by_contra hno; push Not at hno
        have hsub : t ⊆ Finset.Iio k := fun j hj ↦ Finset.mem_Iio.mpr (hno j hj)
        have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio k); omega
      rcases hex with ⟨j, hj, hkj⟩
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      exact ((Tuple.monotone_sort f) hkj).trans (by simpa using hs i hi)
  rw [heq]
  exact MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.biInter (Finset.countable_toSet s) fun i _ ↦
      (isClosed_le (continuous_apply i) continuous_const).measurableSet

private lemma measurable_leafPath_dyadicTree {n p : ℕ} (hp : 0 < p) (J : ℕ) :
    @Measurable (Fin n → Fin p → ℝ) (Fin n → List Bool) _ ⊤
      (fun X i ↦ (dyadicTree hp X J).leafPath (X i)) := by
  classical
  have haux : ∀ (J' m' : ℕ) (y : (Fin n → Fin p → ℝ) → Fin m' → ℝ)
      (hy : ∀ k, Measurable (fun X ↦ y X k)) (i : Fin n),
      @Measurable (Fin n → Fin p → ℝ) (List Bool) _ ⊤
        (fun X ↦ (dyadicTreeAux hp J' m' (y X)).leafPath (X i)) := by
    intro J'
    induction J' with
    | zero =>
        intro m' y _ i
        simpa only [dyadicTreeAux_zero, AxisAlignedTree.leafPath_leaf] using
          @measurable_const (List Bool) (Fin n → Fin p → ℝ) ⊤ _ []
    | succ J' ih =>
        intro m' y hy i; simp_rw [dyadicTreeAux_succ]
        split_ifs with hm'
        · simp_rw [AxisAlignedTree.leafPath_split]
          let m₁ := m' / 2
          have hthresh : Measurable (fun X : Fin n → Fin p → ℝ ↦
              (y X (⟨m₁ - 1, by omega⟩ : Fin m') + y X (⟨m₁, by omega⟩ : Fin m')) / 2) :=
            ((hy _).add (hy _)).div_const 2
          have hset : MeasurableSet {X : Fin n → Fin p → ℝ |
              X i ⟨0, hp⟩ ≤
                (y X (⟨m₁ - 1, by omega⟩ : Fin m') + y X (⟨m₁, by omega⟩ : Fin m')) / 2} :=
            measurableSet_le
              ((measurable_pi_apply (⟨0, hp⟩ : Fin p)).comp (measurable_pi_apply i)) hthresh
          have hconsF : @Measurable (List Bool) (List Bool) ⊤ ⊤ (fun l ↦ false :: l) :=
            fun _ _ ↦ trivial
          have hconsT : @Measurable (List Bool) (List Bool) ⊤ ⊤ (fun l ↦ true :: l) :=
            fun _ _ ↦ trivial
          have h1 : @Measurable (Fin n → Fin p → ℝ) (List Bool) _ ⊤
              (fun X ↦ false :: (dyadicTreeAux hp J' m₁
                (fun k ↦ y X (⟨k, by omega⟩ : Fin m'))).leafPath (X i)) :=
            hconsF.comp (ih m₁ (fun X k ↦ y X (⟨k, by omega⟩ : Fin m')) (fun k ↦ hy _) i)
          have h2 : @Measurable (Fin n → Fin p → ℝ) (List Bool) _ ⊤
              (fun X ↦ true :: (dyadicTreeAux hp J' (m' - m₁)
                (fun k ↦ y X (⟨m₁ + k, by omega⟩ : Fin m'))).leafPath (X i)) :=
            hconsT.comp (ih (m' - m₁) (fun X k ↦ y X (⟨m₁ + k, by omega⟩ : Fin m'))
              (fun k ↦ hy _) i)
          exact measurable_ite_top hset h1 h2
        · simpa only [AxisAlignedTree.leafPath_leaf] using
            @measurable_const (List Bool) (Fin n → Fin p → ℝ) ⊤ _ []
  refine measurable_pi_top_list fun i ↦ ?_
  have hcoord : Measurable (fun X : Fin n → Fin p → ℝ ↦ fun j : Fin n ↦ X j ⟨0, hp⟩) :=
    measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (⟨0, hp⟩ : Fin p)).comp (measurable_pi_apply j)
  exact haux J n (fun X k ↦ X (Tuple.sort (fun j ↦ X j ⟨0, hp⟩) k) ⟨0, hp⟩)
    (fun k ↦ (measurable_orderStat k).comp hcoord) i

/-- **Dyadic Beta minorant (`lem:tree-dyadic-lower-bound`, regime $2^J < n$)**: for any metric
model `M` and `2 ^ J < n`, there exists a random variable $Z_J \sim \mathrm{Beta}(2^{J-1},
(n - 2^J)/2)$ on the joint probability space of `M` such that
$Z_J \le (\widehat{\Theta}_{n,p,J}^{\mathrm{prox}, \mathsf Q})^2$ almost surely. -/
theorem MetricModel.exists_hasLaw_beta_le_proxyTreeCosine_sq {n p J : ℕ} (hn : 0 < n)
    {hp : 0 < p} (M : MetricModel n p hp) (hJ : 2 ^ J < n) :
    ∃ Z : M.Ω₀ × EmpiricalVec n → ℝ,
      HasLaw Z (betaMeasure ((2 : ℝ) ^ J / 2) (((n : ℝ) - (2 : ℝ) ^ J) / 2)) (M.prob hn) ∧
      ∀ᵐ ω ∂M.prob hn, Z ω ≤ M.proxyTreeCosine J ω ^ 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  let Z : M.Ω₀ × EmpiricalVec n → ℝ :=
    fun ω ↦ dyadicSquaredCosine hp (M.A ω.1) (M.X ω.1) ω.2 J
  let μB : Measure ℝ := betaMeasure ((2 : ℝ) ^ J / 2) (((n : ℝ) - (2 : ℝ) ^ J) / 2)
  have hα : 0 < (2 : ℝ) ^ J / 2 := by positivity
  have hβ : 0 < ((n : ℝ) - (2 : ℝ) ^ J) / 2 := by
    have : (2 : ℝ) ^ J < (n : ℝ) := by exact_mod_cast hJ
    linarith
  let _ : IsProbabilityMeasure μB := isProbabilityMeasureBeta hα hβ
  have hfst_pos : ∀ᵐ ω ∂M.prob hn, IsStrictlyPositive (M.A ω.1) :=
    Measure.ae_compProd_of_ae_fst M.kernel
      (measurableSet_isStrictlyPositive.preimage M.measurable_A) M.ae_isStrictlyPositive_A
  let gZ : M.Ω₀ × EmpiricalVec n → ℝ := fun ω ↦
    ‖CFC.sqrt (M.A ω.1) (invSqrtPos (M.A ω.1)
      (projSubspace ((leafSubspace (dyadicTree hp (M.X ω.1) J) (M.X ω.1)).map
        (CFC.sqrt (M.A ω.1)).toLinearMap) (CFC.sqrt (M.A ω.1) ω.2)))‖ ^ 2 /
      ‖CFC.sqrt (M.A ω.1) ω.2‖ ^ 2
  have hgZ_meas : Measurable gZ := by
    let pat : (Fin n → Fin p → ℝ) → (Fin n → List Bool) :=
      fun X i ↦ (dyadicTree hp X J).leafPath (X i)
    have hnum_base : Measurable (fun ω : M.Ω₀ × EmpiricalVec n ↦
        ‖CFC.sqrt (M.A ω.1) (invSqrtPos (M.A ω.1)
          (projSubspace ((leafSubspaceOfPat (pat (M.X ω.1))).map
            (CFC.sqrt (M.A ω.1)).toLinearMap) (CFC.sqrt (M.A ω.1) ω.2)))‖) :=
      measurable_norm_proj_of_pat (M.measurable_A.comp measurable_fst) measurable_snd
        ((measurable_leafPath_dyadicTree hp J).comp (M.measurable_X.comp measurable_fst))
    have heval : Measurable
        (fun r : (EmpiricalVec n →L[ℝ] EmpiricalVec n) × EmpiricalVec n ↦ r.1 r.2) :=
      isBoundedBilinearMap_apply.continuous.measurable
    have hden : Measurable (fun ω : M.Ω₀ × EmpiricalVec n ↦ ‖CFC.sqrt (M.A ω.1) ω.2‖ ^ 2) :=
      (continuous_norm.measurable.comp
        (heval.comp ((measurable_cfc_sqrt_emp.comp (M.measurable_A.comp measurable_fst)).prodMk
          measurable_snd))).pow_const 2
    have hgZ_eq : gZ = fun ω ↦
        ‖CFC.sqrt (M.A ω.1) (invSqrtPos (M.A ω.1)
          (projSubspace ((leafSubspaceOfPat (pat (M.X ω.1))).map
            (CFC.sqrt (M.A ω.1)).toLinearMap) (CFC.sqrt (M.A ω.1) ω.2)))‖ ^ 2 /
          ‖CFC.sqrt (M.A ω.1) ω.2‖ ^ 2 := by
      funext ω; dsimp only [gZ]
      have hsub : (leafSubspace (dyadicTree hp (M.X ω.1) J) (M.X ω.1)).map
            (CFC.sqrt (M.A ω.1)).toLinearMap =
          (leafSubspaceOfPat (pat (M.X ω.1))).map (CFC.sqrt (M.A ω.1)).toLinearMap := by
        congr 1; ext v; rw [mem_leafSubspace]; rfl
      rw [projSubspace_congr hsub]
    rw [hgZ_eq]; exact (hnum_base.pow_const 2).div hden
  have hZ_ae_gZ : Z =ᵐ[M.prob hn] gZ := by
    filter_upwards [hfst_pos] with ω hpos
    dsimp only [Z, gZ]
    rw [dyadicSquaredCosine_eq_norm_sq_div hp hpos, dyadicFit_def, empMetricProj_def,
      empMetricNorm_eq_norm_sqrt hpos, empMetricNorm_eq_norm_sqrt hpos,
      invSqrtPos_of_isStrictlyPositive hpos, projSubspace_def]
  have hZ_aemeas : AEMeasurable Z (M.prob hn) := hgZ_meas.aemeasurable.congr hZ_ae_gZ.symm
  have hZ_map : (M.prob hn).map Z = μB := by
    rw [Measure.map_congr hZ_ae_gZ]
    ext s hs
    rw [Measure.map_apply hgZ_meas hs, MetricModel.prob, Measure.compProd_apply (hgZ_meas hs)]
    have hsec :
        (fun ω₀ ↦ M.kernel ω₀ (Prod.mk ω₀ ⁻¹' (gZ ⁻¹' s))) =ᵐ[M.P₀]
          fun _ ↦ μB s := by
      filter_upwards [M.ae_injective_X, M.ae_isStrictlyPositive_A,
        M.ae_kernel_eq_uniformMetricSphereMeasure] with ω₀ hinj hpos hker
      have hdim : Module.finrank ℝ (leafSubspace (dyadicTree hp (M.X ω₀) J) (M.X ω₀)) = 2 ^ J :=
        finrank_leafSubspace_dyadicTree_of_two_pow_lt hp hinj hJ
      have hlaw_u := hasLaw_empMetricNorm_sq_empMetricProj_uniformMetricSphereMeasure hpos
        (leafSubspace (dyadicTree hp (M.X ω₀) J) (M.X ω₀)) hdim Nat.one_le_two_pow hJ
      have hae_set : (Prod.mk ω₀ ⁻¹' (gZ ⁻¹' s)) =ᵐ[uniformMetricSphereMeasure (M.A ω₀)]
          ((fun u : EmpiricalVec n ↦
            empMetricNorm (M.A ω₀)
              (empMetricProj (M.A ω₀) (leafSubspace (dyadicTree hp (M.X ω₀) J) (M.X ω₀)) u) ^ 2)
            ⁻¹' s) := by
        filter_upwards [ae_mem_metricUnitSphere (M.A ω₀)] with u hu
        have hu1 : ‖CFC.sqrt (M.A ω₀) u‖ = 1 := by
          rw [← empMetricNorm_eq_norm_sqrt hpos, ← mem_metricUnitSphere_iff]; exact hu
        simp only [Set.mem_preimage, gZ, empMetricProj_def, empMetricNorm_eq_norm_sqrt hpos,
          invSqrtPos_of_isStrictlyPositive hpos, projSubspace_def, hu1, one_pow, div_one]
      have hcast : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by norm_cast
      rw [hker, measure_congr hae_set, ← Measure.map_apply_of_aemeasurable hlaw_u.aemeasurable hs,
        hlaw_u.map_eq, hcast]
    rw [lintegral_congr_ae hsec, lintegral_const, measure_univ, mul_one]
  refine ⟨Z, ⟨hZ_aemeas, hZ_map⟩, ?_⟩
  filter_upwards [hfst_pos] with ω hpos
  exact dyadicSquaredCosine_le_empiricalTreeCosine_sq hp hpos (M.X ω.1) ω.2 J

/-- **Tail stochastic domination (`lem:tree-dyadic-lower-bound`, regime `2 ^ J < n`)**:
for any metric model `M`, `2 ^ J < n`, and threshold `t : ℝ`, the `Beta(2^{J-1}, (n - 2^J)/2)`
upper tail at `t` lower-bounds `(M.prob hn).real {ω | t ≤ M.proxyTreeCosine J ω ^ 2}`. -/
theorem MetricModel.beta_tail_le_measureReal_proxyTreeCosine_sq {n p J : ℕ} (hn : 0 < n)
    {hp : 0 < p} (M : MetricModel n p hp) (hJ : 2 ^ J < n) (t : ℝ) :
    (betaMeasure ((2 : ℝ) ^ J / 2) (((n : ℝ) - (2 : ℝ) ^ J) / 2)).real (Set.Ici t) ≤
      (M.prob hn).real {ω | t ≤ M.proxyTreeCosine J ω ^ 2} := by
  obtain ⟨Z, hZ_law, hZ_le⟩ := M.exists_hasLaw_beta_le_proxyTreeCosine_sq hn hJ
  have hsub : Z ⁻¹' Set.Ici t ≤ᵐ[M.prob hn] {ω | t ≤ M.proxyTreeCosine J ω ^ 2} := by
    filter_upwards [hZ_le] with ω hω hZ
    exact hZ.trans hω
  rw [← hZ_law.map_eq, Measure.real, Measure.map_apply_of_aemeasurable hZ_law.aemeasurable
    measurableSet_Ici, Measure.real]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)

/-- **CDF-tail stochastic domination (`lem:tree-dyadic-lower-bound`, regime `2 ^ J < n`)**:
for any metric model `M`, `2 ^ J < n`, and threshold `t : ℝ`,
`1 - cdf (betaMeasure ((2 : ℝ) ^ J / 2) (((n : ℝ) - (2 : ℝ) ^ J) / 2)) t` lower-bounds
`(M.prob hn).real {ω | t ≤ M.proxyTreeCosine J ω ^ 2}`. -/
theorem MetricModel.one_sub_cdf_beta_le_measureReal_proxyTreeCosine_sq {n p J : ℕ} (hn : 0 < n)
    {hp : 0 < p} (M : MetricModel n p hp) (hJ : 2 ^ J < n) (t : ℝ) :
    1 - cdf (betaMeasure ((2 : ℝ) ^ J / 2) (((n : ℝ) - (2 : ℝ) ^ J) / 2)) t ≤
      (M.prob hn).real {ω | t ≤ M.proxyTreeCosine J ω ^ 2} := by
  have hα : 0 < (2 : ℝ) ^ J / 2 := by positivity
  have hβ : 0 < ((n : ℝ) - (2 : ℝ) ^ J) / 2 := by
    have : (2 : ℝ) ^ J < (n : ℝ) := by exact_mod_cast hJ
    linarith
  let _ : IsProbabilityMeasure (betaMeasure ((2 : ℝ) ^ J / 2) (((n : ℝ) - (2 : ℝ) ^ J) / 2)) :=
    isProbabilityMeasureBeta hα hβ
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
  exact (measureReal_mono Set.Ioi_subset_Ici_self).trans
    (M.beta_tail_le_measureReal_proxyTreeCosine_sq hn hJ t)

/-- **CDF stochastic domination (`lem:tree-dyadic-lower-bound`, regime `2 ^ J < n`)**:
for any metric model `M`, `2 ^ J < n`, and threshold `t : ℝ`, the CDF of
`M.proxyTreeCosine J ^ 2` is bounded above pointwise by the `Beta(2^{J-1}, (n - 2^J)/2)` CDF. -/
theorem MetricModel.cdf_proxyTreeCosine_sq_le_cdf_beta {n p J : ℕ} (hn : 0 < n) {hp : 0 < p}
    (M : MetricModel n p hp) (hJ : 2 ^ J < n) (t : ℝ) :
    cdf ((M.prob hn).map (fun ω ↦ M.proxyTreeCosine J ω ^ 2)) t ≤
      cdf (betaMeasure ((2 : ℝ) ^ J / 2) (((n : ℝ) - (2 : ℝ) ^ J) / 2)) t := by
  obtain ⟨Z, hZ_law, hZ_le⟩ := M.exists_hasLaw_beta_le_proxyTreeCosine_sq hn hJ
  have hsq_law : HasLaw (fun ω ↦ M.proxyTreeCosine J ω ^ 2)
      ((M.prob hn).map (fun ω ↦ M.proxyTreeCosine J ω ^ 2)) (M.prob hn) :=
    ⟨(M.aemeasurable_proxyTreeCosine hn J).pow_const 2, rfl⟩
  exact hZ_law.cdf_le_of_ae_le hsq_law hZ_le t

/-- **Exact proxy cosine in the over-parameterized regime (`lem:tree-dyadic-lower-bound`,
$n \le 2^J$)**: when $n \le 2^J$, $\widehat{\Theta}_{n,p,J}^{\mathrm{prox}, \mathsf Q} = 1$
almost surely. -/
theorem MetricModel.ae_proxyTreeCosine_eq_one_of_le_two_pow {n p J : ℕ} (hn : 0 < n)
    {hp : 0 < p} (M : MetricModel n p hp) (hJ : n ≤ 2 ^ J) :
    ∀ᵐ ω ∂M.prob hn, M.proxyTreeCosine J ω = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hfst : ∀ᵐ ω ∂M.prob hn,
      Function.Injective (fun i : Fin n ↦ M.X ω.1 i ⟨0, hp⟩) ∧ IsStrictlyPositive (M.A ω.1) := by
    have hinj : ∀ᵐ ω ∂M.prob hn, Function.Injective (fun i : Fin n ↦ M.X ω.1 i ⟨0, hp⟩) := by
      have hmeas_inj : MeasurableSet
          {ω₀ : M.Ω₀ | Function.Injective (fun i : Fin n ↦ M.X ω₀ i ⟨0, hp⟩)} := by
        have heq : {ω₀ : M.Ω₀ | Function.Injective (fun i : Fin n ↦ M.X ω₀ i ⟨0, hp⟩)} =
            ⋂ i : Fin n, ⋂ j : Fin n,
              if i = j then Set.univ else
                {ω₀ : M.Ω₀ | M.X ω₀ i ⟨0, hp⟩ ≠ M.X ω₀ j ⟨0, hp⟩} := by
          ext ω₀; simp only [Function.Injective, Set.mem_ofPred_eq, Set.mem_iInter]
          refine forall₂_congr fun i j ↦ ?_; split_ifs with hij <;> simp [hij]
        rw [heq]; refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
        split_ifs
        · exact MeasurableSet.univ
        · exact measurableSet_ne_of_measurable
            (f := fun ω₀ : M.Ω₀ ↦ M.X ω₀ i ⟨0, hp⟩) (g := fun ω₀ : M.Ω₀ ↦ M.X ω₀ j ⟨0, hp⟩)
            ((measurable_pi_apply (⟨0, hp⟩ : Fin p)).comp
              ((measurable_pi_apply i).comp M.measurable_X))
            ((measurable_pi_apply (⟨0, hp⟩ : Fin p)).comp
              ((measurable_pi_apply j).comp M.measurable_X))
      exact Measure.ae_compProd_of_ae_fst M.kernel hmeas_inj M.ae_injective_X
    have hpos : ∀ᵐ ω ∂M.prob hn, IsStrictlyPositive (M.A ω.1) :=
      Measure.ae_compProd_of_ae_fst M.kernel
        (measurableSet_isStrictlyPositive.preimage M.measurable_A) M.ae_isStrictlyPositive_A
    exact hinj.and hpos
  have hne0 : ∀ᵐ ω ∂M.prob hn, ω.2 ≠ 0 := by
    have hset : {ω : M.Ω₀ × EmpiricalVec n | ω.2 ≠ 0} =
        Set.univ ×ˢ ({0} : Set (EmpiricalVec n))ᶜ := by ext ω; simp
    refine Measure.ae_compProd_of_ae_ae ?_ ?_
    · rw [hset]; exact MeasurableSet.univ.prod (measurableSet_singleton 0).compl
    · filter_upwards [M.ae_kernel_eq_uniformMetricSphereMeasure] with ω₀ hker
      rw [hker]; exact ae_ne_zero_uniformMetricSphereMeasure (M.A ω₀)
  filter_upwards [hfst, hne0] with ω ⟨hinj, hpos⟩ hu
  exact empiricalTreeCosine_eq_one_of_le_two_pow hp hinj hJ hpos hu

/-- **Exact unit expectation for `M.proxyTreeCosine` when $n \le 2^J$**. -/
theorem MetricModel.integral_proxyTreeCosine_eq_one_of_le_two_pow {n p J : ℕ} (hn : 0 < n)
    {hp : 0 < p} (M : MetricModel n p hp) (hJ : n ≤ 2 ^ J) :
    ∫ ω, M.proxyTreeCosine J ω ∂M.prob hn = 1 := by
  rw [integral_congr_ae (M.ae_proxyTreeCosine_eq_one_of_le_two_pow hn hJ), integral_const,
    probReal_univ, one_smul]

/-- **Exact unit second moment for `M.proxyTreeCosine` when $n \le 2^J$**. -/
theorem MetricModel.integral_proxyTreeCosine_sq_eq_one_of_le_two_pow {n p J : ℕ} (hn : 0 < n)
    {hp : 0 < p} (M : MetricModel n p hp) (hJ : n ≤ 2 ^ J) :
    ∫ ω, M.proxyTreeCosine J ω ^ 2 ∂M.prob hn = 1 := by
  have hae : (fun ω ↦ M.proxyTreeCosine J ω ^ 2) =ᵐ[M.prob hn] fun _ ↦ (1 : ℝ) := by
    filter_upwards [M.ae_proxyTreeCosine_eq_one_of_le_two_pow hn hJ] with ω hω
    rw [hω, one_pow]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Squared proxy cosine expectation lower bound (`thm:tree-dyadic-lower-bound` &
`thm:tree-average-main`)**: for all $n \ge 2$, $p \ge 1$, $J \ge 0$, and every metric model `M`,
$\mathbb{E}[(\widehat{\Theta}_{n,p,J}^{\mathrm{prox}, \mathsf Q})^2] \ge \min(2^J, n) / n$. -/
theorem MetricModel.le_integral_proxyTreeCosine_sq {n p : ℕ} (hn : 2 ≤ n) {hp : 0 < p}
    (M : MetricModel n p hp) (J : ℕ) :
    min ((2 : ℝ) ^ J) (n : ℝ) / (n : ℝ) ≤ ∫ ω, M.proxyTreeCosine J ω ^ 2 ∂M.prob (by omega) := by
  have hn_pos : 0 < n := by omega
  by_cases hJ : 2 ^ J < n
  · obtain ⟨Z, hZ_law, hZ_le⟩ := M.exists_hasLaw_beta_le_proxyTreeCosine_sq hn_pos hJ
    have hα : 0 < (2 : ℝ) ^ J / 2 := by positivity
    have hβ : 0 < ((n : ℝ) - (2 : ℝ) ^ J) / 2 := by
      have : (2 : ℝ) ^ J < (n : ℝ) := by exact_mod_cast hJ
      linarith
    have hZ_int : Integrable Z (M.prob hn_pos) :=
      hZ_law.integrable (TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1 |>.congr
        (Filter.Eventually.of_forall fun x ↦ by simp))
    have hZ_mean : ∫ ω, Z ω ∂M.prob hn_pos = (2 : ℝ) ^ J / (n : ℝ) := by
      rw [hZ_law.integral_eq, TauCeti.Probability.integral_id_betaMeasure hα hβ]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]; ring
    have hmin : min ((2 : ℝ) ^ J) (n : ℝ) = (2 : ℝ) ^ J :=
      min_eq_left (by exact_mod_cast hJ.le)
    rw [hmin, ← hZ_mean]
    exact integral_mono_ae hZ_int (M.integrable_proxyTreeCosine_sq hn_pos J) hZ_le
  · have hn_le : n ≤ 2 ^ J := Nat.not_lt.mp hJ
    rw [M.integral_proxyTreeCosine_sq_eq_one_of_le_two_pow hn_pos hn_le]
    have hmin : min ((2 : ℝ) ^ J) (n : ℝ) = (n : ℝ) :=
      min_eq_right (by exact_mod_cast hn_le)
    rw [hmin, div_self (by positivity)]

/-- **Gamma-ratio proxy cosine expectation lower bound (`thm:tree-dyadic-lower-bound` &
`thm:tree-average-main`, regime $2^J < n$)**: for all $n \ge 2$, $p \ge 1$, $2^J < n$, and every
metric model `M`,
$\mathbb{E}[\widehat{\Theta}_{n,p,J}^{\mathrm{prox}, \mathsf Q}] \ge
\frac{\Gamma((2^J+1)/2)\Gamma(n/2)}{\Gamma(2^J/2)\Gamma((n+1)/2)}$. -/
theorem MetricModel.gamma_ratio_le_integral_proxyTreeCosine {n p J : ℕ} (hn : 2 ≤ n)
    {hp : 0 < p} (M : MetricModel n p hp) (hJ : 2 ^ J < n) :
    (Real.Gamma (((2 : ℝ) ^ J + 1) / 2) * Real.Gamma ((n : ℝ) / 2)) /
        (Real.Gamma ((2 : ℝ) ^ J / 2) * Real.Gamma (((n : ℝ) + 1) / 2)) ≤
      ∫ ω, M.proxyTreeCosine J ω ∂M.prob (by omega) := by
  have hn_pos : 0 < n := by omega
  obtain ⟨Z, hZ_law, hZ_le⟩ := M.exists_hasLaw_beta_le_proxyTreeCosine_sq hn_pos hJ
  let α : ℝ := (2 : ℝ) ^ J / 2
  let β : ℝ := ((n : ℝ) - (2 : ℝ) ^ J) / 2
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by
    dsimp [β]; have : (2 : ℝ) ^ J < (n : ℝ) := by exact_mod_cast hJ
    linarith
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hsqrt_int_beta : Integrable Real.sqrt (betaMeasure α β) := by
    refine Integrable.of_bound Real.continuous_sqrt.aestronglyMeasurable 1 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with z ⟨_, hz1⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg z)]; exact Real.sqrt_le_one.mpr hz1
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (Z ω)) (M.prob hn_pos) :=
    hZ_law.integrable_fun_comp hsqrt_int_beta
  have hsqrt_le : ∀ᵐ ω ∂M.prob hn_pos, Real.sqrt (Z ω) ≤ M.proxyTreeCosine J ω := by
    filter_upwards [hZ_le, M.ae_proxyTreeCosine_bounds hn_pos J] with ω hle ⟨h0, _⟩
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq h0)
  have hsqrt_mean :
      ∫ ω, Real.sqrt (Z ω) ∂M.prob hn_pos =
        (Real.Gamma (((2 : ℝ) ^ J + 1) / 2) * Real.Gamma ((n : ℝ) / 2)) /
          (Real.Gamma ((2 : ℝ) ^ J / 2) * Real.Gamma (((n : ℝ) + 1) / 2)) := by
    rw [← Function.comp_def Real.sqrt Z,
      hZ_law.integral_comp Real.continuous_sqrt.aestronglyMeasurable]
    have hae_rpow :
        (fun z : ℝ ↦ Real.sqrt z) =ᵐ[betaMeasure α β]
          fun z : ℝ ↦ z ^ (1 / 2 : ℝ) * (1 - z) ^ (0 : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with z _
      rw [Real.sqrt_eq_rpow, Real.rpow_zero, mul_one]
    rw [integral_congr_ae hae_rpow,
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα hβ
        (by linarith) (by simpa using hβ)]
    simp only [ProbabilityTheory.beta]
    have hα_half : α + 1 / 2 = ((2 : ℝ) ^ J + 1) / 2 := by dsimp [α]; ring
    have hβ_zero : β + 0 = β := add_zero β
    have hαβ : α + β = (n : ℝ) / 2 := by dsimp [α, β]; ring
    have hαβ_half : ((2 : ℝ) ^ J + 1) / 2 + β = ((n : ℝ) + 1) / 2 := by dsimp [β]; ring
    have hΓα_eq : Real.Gamma α = Real.Gamma ((2 : ℝ) ^ J / 2) := by dsimp [α]
    rw [hα_half, hβ_zero, hαβ, hαβ_half, hΓα_eq]
    have hΓα : Real.Gamma ((2 : ℝ) ^ J / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hΓn : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2)).ne'
    have hΓn1 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / 2)).ne'
    field_simp [hΓα, hΓβ, hΓn, hΓn1]
  rw [← hsqrt_mean]
  exact integral_mono_ae hsqrt_int (M.integrable_proxyTreeCosine hn_pos J) hsqrt_le

/-- **Quantitative Wendel Gamma-ratio asymptotic bound**: for all $n \ge 2$ and $J \ge 0$ with
$2^J < n$,
$$\left| \frac{\Gamma((2^J+1)/2)\Gamma(n/2)}{\Gamma(2^J/2)\Gamma((n+1)/2)} \bigg/
\frac{2^{J/2}}{\sqrt{n}} - 1 \right| \le 2\left(2^{-J} + \frac{1}{n}\right).$$ -/
theorem gammaRatio_div_asymptotic_bound {n J : ℕ} (hn : 2 ≤ n) (hJ : 2 ^ J < n) :
    |(Real.Gamma (((2 : ℝ) ^ J + 1) / 2) * Real.Gamma ((n : ℝ) / 2)) /
        (Real.Gamma ((2 : ℝ) ^ J / 2) * Real.Gamma (((n : ℝ) + 1) / 2)) /
        ((2 : ℝ) ^ ((J : ℝ) / 2) / Real.sqrt n) - 1| ≤
      2 * ((2 : ℝ) ^ (-(J : ℝ)) + (n : ℝ)⁻¹) := by
  let m : ℝ := (2 : ℝ) ^ J
  let rn : ℝ := (n : ℝ)
  have hm_pos : 0 < m := by positivity
  have hrn_pos : 0 < rn := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hJ)
  have hx : 0 < m / 2 := by positivity
  have hy : 0 < rn / 2 := by positivity
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hw_m_lo := Real.mul_rpow_le_Gamma_add_div_Gamma hx hs
  have hw_m_hi := Real.Gamma_add_div_Gamma_le_rpow hx hs
  have hw_n_lo := Real.mul_rpow_le_Gamma_add_div_Gamma hy hs
  have hw_n_hi := Real.Gamma_add_div_Gamma_le_rpow hy hs
  have hx_add : m / 2 + 1 / 2 = (m + 1) / 2 := by ring
  have hy_add : rn / 2 + 1 / 2 = (rn + 1) / 2 := by ring
  have hs_sub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hx_add, hs_sub] at hw_m_lo; rw [hx_add] at hw_m_hi
  rw [hy_add, hs_sub] at hw_n_lo; rw [hy_add] at hw_n_hi
  have hΓm : 0 < Real.Gamma (m / 2) := Real.Gamma_pos_of_pos hx
  have hΓn : 0 < Real.Gamma (rn / 2) := Real.Gamma_pos_of_pos hy
  have hΓn1 : 0 < Real.Gamma ((rn + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  let R : ℝ := (Real.Gamma ((m + 1) / 2) * Real.Gamma (rn / 2)) /
    (Real.Gamma (m / 2) * Real.Gamma ((rn + 1) / 2))
  let C : ℝ := (2 : ℝ) ^ ((J : ℝ) / 2) / Real.sqrt rn
  have hC_eq : C = m ^ (1 / 2 : ℝ) / rn ^ (1 / 2 : ℝ) := by
    dsimp [C, m]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
    ring_nf
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  have hR_div_eq : R = (Real.Gamma ((m + 1) / 2) / Real.Gamma (m / 2)) /
      (Real.Gamma ((rn + 1) / 2) / Real.Gamma (rn / 2)) := by
    dsimp [R]; field_simp [hΓm.ne', hΓn.ne', hΓn1.ne']
  have hn_lo_pos : 0 < rn / 2 * ((rn + 1) / 2) ^ (-(1 / 2 : ℝ)) := by positivity
  have hR_le : R ≤ (m / 2) ^ (1 / 2 : ℝ) / (rn / 2 * ((rn + 1) / 2) ^ (-(1 / 2 : ℝ))) := by
    rw [hR_div_eq]; exact div_le_div₀ (by positivity) hw_m_hi hn_lo_pos hw_n_lo
  have hR_ge : (m / 2 * ((m + 1) / 2) ^ (-(1 / 2 : ℝ))) / (rn / 2) ^ (1 / 2 : ℝ) ≤ R := by
    rw [hR_div_eq]; exact div_le_div₀ (by positivity) hw_m_lo (div_pos hΓn1 hΓn) hw_n_hi
  have h2sq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hrnsq : (rn ^ (1 / 2 : ℝ)) ^ 2 = rn := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrn_pos.le]; norm_num
  have hmsq : (m ^ (1 / 2 : ℝ)) ^ 2 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hm12 : m ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have hrn12 : rn ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hrn_pos _).ne'
  have h_upper_id :
      ((m / 2) ^ (1 / 2 : ℝ) / (rn / 2 * ((rn + 1) / 2) ^ (-(1 / 2 : ℝ)))) / C =
        ((rn + 1) / rn) ^ (1 / 2 : ℝ) := by
    rw [hC_eq, Real.rpow_neg (by positivity : 0 ≤ (rn + 1) / 2),
      Real.div_rpow hm_pos.le (by norm_num),
      Real.div_rpow (by positivity : 0 ≤ rn + 1) (by norm_num),
      Real.div_rpow (by positivity : 0 ≤ rn + 1) hrn_pos.le]
    have hrn1_12 : (rn + 1) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [h2, hm12, hrn12, hrn1_12, hrn_pos.ne']
    rw [h2sq, hrnsq]
  have h_lower_id :
      ((m / 2 * ((m + 1) / 2) ^ (-(1 / 2 : ℝ))) / (rn / 2) ^ (1 / 2 : ℝ)) / C =
        (m / (m + 1)) ^ (1 / 2 : ℝ) := by
    rw [hC_eq, Real.rpow_neg (by positivity : 0 ≤ (m + 1) / 2),
      Real.div_rpow hrn_pos.le (by norm_num),
      Real.div_rpow (by positivity : 0 ≤ m + 1) (by norm_num),
      Real.div_rpow hm_pos.le (by positivity : 0 ≤ m + 1)]
    have hm1_12 : (m + 1) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [h2, hm12, hrn12, hm1_12, hm_pos.ne']
    rw [h2sq, hmsq]; ring
  have hRC_upper : R / C - 1 ≤ (2 : ℝ) ^ (-(J : ℝ)) + rn⁻¹ := by
    have h1 : R / C ≤ ((rn + 1) / rn) ^ (1 / 2 : ℝ) := by
      rw [← h_upper_id]; exact div_le_div_of_nonneg_right hR_le hC_pos.le
    have h2' : ((rn + 1) / rn) ^ (1 / 2 : ℝ) ≤ (rn + 1) / rn :=
      Real.rpow_le_self_of_one_le ((one_le_div hrn_pos).mpr (by linarith)) (by norm_num)
    have h3 : (rn + 1) / rn = 1 + rn⁻¹ := by field_simp [hrn_pos.ne']
    have h2J_nonneg : 0 ≤ (2 : ℝ) ^ (-(J : ℝ)) := Real.rpow_nonneg (by norm_num) _
    linarith
  have hRC_lower : -((2 : ℝ) ^ (-(J : ℝ)) + rn⁻¹) ≤ R / C - 1 := by
    have h1 : (m / (m + 1)) ^ (1 / 2 : ℝ) ≤ R / C := by
      rw [← h_lower_id]; exact div_le_div_of_nonneg_right hR_ge hC_pos.le
    have h2' : m / (m + 1) ≤ (m / (m + 1)) ^ (1 / 2 : ℝ) :=
      Real.self_le_rpow_of_le_one (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith)) (by norm_num)
    have h3 : 1 - m⁻¹ ≤ m / (m + 1) := by
      rw [sub_le_iff_le_add]
      have hsum : m / (m + 1) + m⁻¹ = 1 + (m * (m + 1))⁻¹ := by
        field_simp [hm_pos.ne', (by positivity : m + 1 ≠ 0)]; ring
      rw [hsum]; linarith [inv_nonneg.mpr (by positivity : 0 ≤ m * (m + 1))]
    have hm_inv : m⁻¹ = (2 : ℝ) ^ (-(J : ℝ)) := by
      dsimp [m]; rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    have hrn_inv_nonneg : 0 ≤ rn⁻¹ := inv_nonneg.mpr hrn_pos.le
    linarith
  have habs_le_one : |R / C - 1| ≤ (2 : ℝ) ^ (-(J : ℝ)) + rn⁻¹ :=
    abs_le.mpr ⟨hRC_lower, hRC_upper⟩
  have hnonneg : 0 ≤ (2 : ℝ) ^ (-(J : ℝ)) + rn⁻¹ :=
    add_nonneg (Real.rpow_nonneg (by norm_num) _) (inv_nonneg.mpr hrn_pos.le)
  exact habs_le_one.trans (by linarith)

/-- **`Asymptotics.IsBigO` Wendel Gamma-ratio asymptotic**: along `(J, n) → (∞, ∞)` restricted
to $2^J < n$, the normalized Gamma-ratio deviation from `1` is $O(2^{-J} + n^{-1})$. -/
theorem isBigO_gammaRatio_div_sub_one :
    Asymptotics.IsBigO
      (Filter.atTop ⊓ Filter.principal {p : ℕ × ℕ | 2 ^ p.1 < p.2})
      (fun p : ℕ × ℕ ↦
        (Real.Gamma (((2 : ℝ) ^ p.1 + 1) / 2) * Real.Gamma ((p.2 : ℝ) / 2)) /
          (Real.Gamma ((2 : ℝ) ^ p.1 / 2) * Real.Gamma (((p.2 : ℝ) + 1) / 2)) /
          ((2 : ℝ) ^ ((p.1 : ℝ) / 2) / Real.sqrt p.2) - 1)
      (fun p : ℕ × ℕ ↦ (2 : ℝ) ^ (-(p.1 : ℝ)) + (p.2 : ℝ)⁻¹) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨2, ?_⟩; rw [Filter.eventually_inf_principal]
  have hev : ∀ᶠ p : ℕ × ℕ in Filter.atTop, 2 ≤ p.2 := by
    rw [Filter.eventually_atTop]; exact ⟨(0, 2), fun p hp ↦ hp.2⟩
  filter_upwards [hev] with p hp2 hpJ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (add_nonneg (Real.rpow_nonneg (by norm_num) _) (inv_nonneg.mpr (Nat.cast_nonneg _)))]
  exact gammaRatio_div_asymptotic_bound hp2 hpJ

end RandomMetricProxy

end Papers.arxiv_2610_33516
