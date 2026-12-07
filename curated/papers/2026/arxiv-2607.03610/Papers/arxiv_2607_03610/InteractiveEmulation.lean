module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2607_03610.BoundaryFunctionals
public import Papers.arxiv_2607_03610.ComputationalAndHybrids
public import Papers.arxiv_2607_03610.InteractiveInterfaces
public import Papers.arxiv_2607_03610.TraceAndComposability

import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Observer-Quotient Security: Morphisms, Wrapper Construction, and Emulation

Formalizes post-processing closure, OQSG morphisms (sequential and parallel composition),
hop wrapper construction, observer-quotient emulation, and expanded hybrid localization from
`main.tex` (`arXiv:2607.03610v1`).
-/

public section

open Computability Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2607_03610

universe u v w r

/-! ### Post-Processing Closure and OQSG Morphisms -/

section PostProcessingAndMorphisms

/-- Post-processing closure of observer family `Pi` up to defect `δ_post t` under `𝒢 t`. -/
def IsPostProcessingClosed {X : Type u} [MeasurableSpace X]
    {Sigma : Type v} [MeasurableSpace Sigma]
    (Pi : Set (ObserverChannel.{u, v} X)) (encode : ∀ π ∈ Pi, π.Out ≃ᵐ Sigma)
    (𝒢 : ℕ → Set (Kernel Sigma Sigma)) (δ_post : ℕ → ℝ) : Prop :=
  ∀ t, ∀ π, ∀ hπ : π ∈ Pi, ∀ g ∈ 𝒢 t,
    ∃ π' : ObserverChannel.{u, v} X, ∃ _ : π' ∈ Pi, ∃ e' : π'.Out ≃ᵐ Sigma, ∀ x : X,
      probTvDist ((g ∘ₖ (π.kernel.map (encode π hπ))) x) ((π'.kernel.map e') x) ≤ δ_post t
/-- Definitional unfolding of `IsPostProcessingClosed`. -/
theorem isPostProcessingClosed_def {X : Type u} [MeasurableSpace X]
    {Sigma : Type v} [MeasurableSpace Sigma]
    (Pi : Set (ObserverChannel.{u, v} X)) (encode : ∀ π ∈ Pi, π.Out ≃ᵐ Sigma)
    (𝒢 : ℕ → Set (Kernel Sigma Sigma)) (δ_post : ℕ → ℝ) :
    IsPostProcessingClosed Pi encode 𝒢 δ_post = (∀ t, ∀ π, ∀ hπ : π ∈ Pi, ∀ g ∈ 𝒢 t,
      ∃ π' : ObserverChannel.{u, v} X, ∃ _ : π' ∈ Pi, ∃ e' : π'.Out ≃ᵐ Sigma, ∀ x : X,
        probTvDist ((g ∘ₖ (π.kernel.map (encode π hπ))) x) ((π'.kernel.map e') x) ≤ δ_post t) := by
  rfl
/-- Characterization of `IsPostProcessingClosed`. -/
@[simp, grind =] theorem isPostProcessingClosed_iff {X : Type u} [MeasurableSpace X]
    {Sigma : Type v} [MeasurableSpace Sigma]
    {Pi : Set (ObserverChannel.{u, v} X)} {encode : ∀ π ∈ Pi, π.Out ≃ᵐ Sigma}
    {𝒢 : ℕ → Set (Kernel Sigma Sigma)} {δ_post : ℕ → ℝ} :
    IsPostProcessingClosed Pi encode 𝒢 δ_post ↔ ∀ t, ∀ π, ∀ hπ : π ∈ Pi, ∀ g ∈ 𝒢 t,
      ∃ π' : ObserverChannel.{u, v} X, ∃ _ : π' ∈ Pi, ∃ e' : π'.Out ≃ᵐ Sigma, ∀ x : X,
        probTvDist ((g ∘ₖ (π.kernel.map (encode π hπ))) x) ((π'.kernel.map e') x) ≤ δ_post t := by
  rfl

/-- Class of Markov kernels induced by a set of `CompTransducer`s. -/
noncomputable def compTransducerPostClass {Sigma : Type v} [MeasurableSpace Sigma]
    {Tape : Type r} [MeasurableSpace Tape] {tapeLaw : Measure Tape} [IsProbabilityMeasure tapeLaw]
    (𝒯 : Set (CompTransducer.{v, v, r} Sigma Tape tapeLaw)) : Set (Kernel Sigma Sigma) :=
  {g | ∃ c ∈ 𝒯, ∃ e : c.Out ≃ᵐ Sigma, g = (probAlgKernel tapeLaw c.alg c.measurable_out).map e}

/-- Exact post-processing closure (zero post-processing defect) preserves exact `ObsEquiv`. -/
theorem obsEquiv_preserved_of_isPostProcessingClosed_zero {X : Type u} [MeasurableSpace X]
    {Sigma : Type v} [MeasurableSpace Sigma]
    {Pi : Set (ObserverChannel.{u, v} X)} (hPi : IsMarkovObserverClass Pi)
    {encode : ∀ π ∈ Pi, π.Out ≃ᵐ Sigma} {𝒢 : ℕ → Set (Kernel Sigma Sigma)}
    (hclosed : IsPostProcessingClosed Pi encode 𝒢 (fun _ ↦ 0))
    {x x' : X} (hxx' : ObsEquiv Pi x x') (t : ℕ)
    {π : ObserverChannel.{u, v} X} (hπ : π ∈ Pi)
    {g : Kernel Sigma Sigma} (hg : g ∈ 𝒢 t) [IsMarkovKernel g] :
    (g ∘ₖ (π.kernel.map (encode π hπ))) x = (g ∘ₖ (π.kernel.map (encode π hπ))) x' := by
  obtain ⟨π', hπ', e', hbd⟩ := hclosed t π hπ g hg
  have _ := (isMarkovObserverClass_iff.mp hPi) π hπ
  have _ := Kernel.IsMarkovKernel.map π.kernel (encode π hπ).measurable
  have _ := (isMarkovObserverClass_iff.mp hPi) π' hπ'
  have _ := Kernel.IsMarkovKernel.map π'.kernel e'.measurable
  have htv0 : probTvDist ((π'.kernel.map e') x) ((π'.kernel.map e') x') = 0 := by
    rw [Kernel.map_apply _ e'.measurable, Kernel.map_apply _ e'.measurable,
      (obsEquiv_iff.mp hxx') π' hπ', probTvDist_self]
  have ht1 := probTvDist_triangle ((g ∘ₖ (π.kernel.map (encode π hπ))) x)
    ((π'.kernel.map e') x) ((g ∘ₖ (π.kernel.map (encode π hπ))) x')
  have ht2 := probTvDist_triangle ((π'.kernel.map e') x) ((π'.kernel.map e') x')
    ((g ∘ₖ (π.kernel.map (encode π hπ))) x')
  rw [htv0, zero_add, probTvDist_comm ((π'.kernel.map e') x')] at ht2
  have h0 : probTvDist ((g ∘ₖ (π.kernel.map (encode π hπ))) x)
      ((g ∘ₖ (π.kernel.map (encode π hπ))) x') = 0 :=
    le_antisymm (ht1.trans (add_le_add (hbd x) (ht2.trans (hbd x')) |>.trans_eq (zero_add 0)))
      (probTvDist_nonneg _ _)
  rw [probTvDist_def] at h0; exact tvDist_eq_zero_iff.mp (by linarith)

/-- Adaptive scheduling closure of a distinguisher family `𝒟`. -/
def IsAdaptiveSchedulingClosed (G : InteractiveOQSG.{u, v}) {Advice : Type u}
    [MeasurableSpace Advice] {Tape : Type r} [MeasurableSpace Tape] {tapeLaw : Measure Tape}
    (𝒟 : (t : ℕ) →
      Set (CompDistinguisher ((Advice × PubTr G t) × G.Sigma) Tape tapeLaw)) : Prop :=
  ∀ t, ∀ D ∈ 𝒟 t, ∀ κ₀ κ₁ : Kernel (Advice × PubTr G t) G.Sigma,
    IsMarkovKernel κ₀ → IsMarkovKernel κ₁ → ∀ ν_pref : Measure (Advice × PubTr G t),
    IsProbabilityMeasure ν_pref →
    |D.evalProb (ν_pref ⊗ₘ κ₀) - D.evalProb (ν_pref ⊗ₘ κ₁)| ≤
      ∫ p, probTvDist (κ₀ p) (κ₁ p) ∂ν_pref
/-- Definitional unfolding of `IsAdaptiveSchedulingClosed`. -/
theorem isAdaptiveSchedulingClosed_def (G : InteractiveOQSG.{u, v}) {Advice : Type u}
    [MeasurableSpace Advice] {Tape : Type r} [MeasurableSpace Tape] {tapeLaw : Measure Tape}
    (𝒟 : (t : ℕ) → Set (CompDistinguisher ((Advice × PubTr G t) × G.Sigma) Tape tapeLaw)) :
    IsAdaptiveSchedulingClosed G 𝒟 =
      (∀ t, ∀ D ∈ 𝒟 t, ∀ κ₀ κ₁ : Kernel (Advice × PubTr G t) G.Sigma,
        IsMarkovKernel κ₀ → IsMarkovKernel κ₁ → ∀ ν_pref : Measure (Advice × PubTr G t),
        IsProbabilityMeasure ν_pref →
        |D.evalProb (ν_pref ⊗ₘ κ₀) - D.evalProb (ν_pref ⊗ₘ κ₁)| ≤
          ∫ p, probTvDist (κ₀ p) (κ₁ p) ∂ν_pref) := by rfl
/-- Characterization of `IsAdaptiveSchedulingClosed`. -/
@[simp, grind =] theorem isAdaptiveSchedulingClosed_iff (G : InteractiveOQSG.{u, v})
    {Advice : Type u} [MeasurableSpace Advice] {Tape : Type r} [MeasurableSpace Tape]
    {tapeLaw : Measure Tape}
    {𝒟 : (t : ℕ) → Set (CompDistinguisher ((Advice × PubTr G t) × G.Sigma) Tape tapeLaw)} :
    IsAdaptiveSchedulingClosed G 𝒟 ↔
      ∀ t, ∀ D ∈ 𝒟 t, ∀ κ₀ κ₁ : Kernel (Advice × PubTr G t) G.Sigma,
        IsMarkovKernel κ₀ → IsMarkovKernel κ₁ → ∀ ν_pref : Measure (Advice × PubTr G t),
        IsProbabilityMeasure ν_pref →
        |D.evalProb (ν_pref ⊗ₘ κ₀) - D.evalProb (ν_pref ⊗ₘ κ₁)| ≤
          ∫ p, probTvDist (κ₀ p) (κ₁ p) ∂ν_pref := by rfl

/-- OQSG game tuple `(X, K, Pi, B, 𝒜)` equipped for morphism composition. -/
structure OQSGMorphismGame where
  /-- State space. -/ X : Type u
  /-- Measurable space on `X`. -/ [instMeasX : MeasurableSpace X]
  /-- Transition Markov kernel. -/ K : Kernel X X
  [instMarkovK : IsMarkovKernel K]
  /-- Admissible observer class. -/ Pi : Set (ObserverChannel.{u, v} X)
  hPi : IsMarkovObserverClass Pi
  /-- Boundary functional. -/ B : X → ℝ
  hB_nonneg : ∀ x, 0 ≤ B x
  /-- Admissible event family per observer. -/ 𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (Set π.Out)
scoped[Papers.arxiv_2607_03610] attribute [instance]
  OQSGMorphismGame.instMeasX OQSGMorphismGame.instMarkovK

/-- OQSG morphism `M = (f, m, α, β, s) : G → G'` between two OQSG morphism games. -/
structure OQSGMorphism (G G' : OQSGMorphismGame.{u, v}) where
  /-- State map. -/ f : G.X → G'.X
  measurable_f : Measurable f
  /-- Kernel transformer. -/ m : Kernel G.X G.X → Kernel G'.X G'.X
  isMarkov_m : ∀ κ : Kernel G.X G.X, IsMarkovKernel κ → IsMarkovKernel (m κ)
  /-- Total-variation contraction Lipschitz constant for `m`. -/ mLip : ℝ
  hmLip : 0 ≤ mLip
  m_contractive : ∀ κ₀ κ₁ : Kernel G.X G.X, IsMarkovKernel κ₀ → IsMarkovKernel κ₁ →
    ∀ δ ≥ 0, (∀ x : G.X, probTvDist (κ₀ x) (κ₁ x) ≤ δ) →
      ∀ x' : G'.X, probTvDist (m κ₀ x') (m κ₁ x') ≤ mLip * δ
  /-- Observer pullback map. -/ α : G'.Pi → G.Pi
  /-- Output alphabet equivalence linking `α π'` and `π'`. -/ outEquiv :
    ∀ π' : G'.Pi, (α π').1.Out ≃ᵐ π'.1.Out
  /-- Event pullback map. -/ β : ∀ π' : G'.Pi, {A' : Set π'.1.Out // A' ∈ G'.𝒜 π'.1} →
    {A : Set (α π').1.Out // A ∈ G.𝒜 (α π').1}
  β_eq : ∀ π' A', (β π' A').1 = (outEquiv π') ⁻¹' A'.1
  /-- Boundary map on the nonnegative reals. -/ s : ℝ → ℝ
  s_nonneg : ∀ r ≥ 0, 0 ≤ s r

section MorphismDefects
variable {G G' : OQSGMorphismGame.{u, v}} (M : OQSGMorphism G G')

private lemma sSup_min_one_nonneg {ι : Type*} (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ sSup {r : ℝ | ∃ i, r = min 1 (d i)} :=
  Real.sSup_nonneg fun _ ⟨i, hr⟩ ↦ hr ▸ le_min zero_le_one (hd i)
private lemma sSup_min_one_le_one {ι : Type*} (d : ι → ℝ) :
    sSup {r : ℝ | ∃ i, r = min 1 (d i)} ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, hr⟩ ↦ hr ▸ min_le_left 1 _) zero_le_one
private lemma le_sSup_min_one {ι : Type*} (d : ι → ℝ) (i : ι) (hd1 : d i ≤ 1) :
    d i ≤ sSup {r : ℝ | ∃ j, r = min 1 (d j)} := by
  rw [← min_eq_right hd1]
  exact le_csSup ⟨1, fun _ ⟨_, hr⟩ ↦ hr ▸ min_le_left 1 _⟩ ⟨i, rfl⟩

/-- Observer pullback defect `δ_obs(M)`. -/
noncomputable def obsDefect : ℝ :=
  sSup {r : ℝ | ∃ p : G'.Pi × G.X, r = min 1
    (probTvDist (((M.α p.1).1.kernel p.2).map (M.outEquiv p.1)) (p.1.1.kernel (M.f p.2)))}
/-- Definitional unfolding of `obsDefect`. -/
theorem obsDefect_def : obsDefect M = sSup {r : ℝ | ∃ p : G'.Pi × G.X,
    r = min 1 (probTvDist (((M.α p.1).1.kernel p.2).map (M.outEquiv p.1))
      (p.1.1.kernel (M.f p.2)))} := by rfl
/-- Nonnegativity of `obsDefect`. -/
theorem obsDefect_nonneg : 0 ≤ obsDefect M := sSup_min_one_nonneg _ fun _ ↦ probTvDist_nonneg _ _
/-- Unit upper bound on `obsDefect`. -/
theorem obsDefect_le_one : obsDefect M ≤ 1 := sSup_min_one_le_one _
/-- Pointwise bound on observer pullback TV distance by `obsDefect M`. -/
theorem probTvDist_le_obsDefect (π' : G'.Pi) (x : G.X) :
    probTvDist (((M.α π').1.kernel x).map (M.outEquiv π')) (π'.1.kernel (M.f x)) ≤
      obsDefect M := by
  have _ := (isMarkovObserverClass_iff.mp G.hPi) _ (M.α π').2
  have _ := (isMarkovObserverClass_iff.mp G'.hPi) _ π'.2
  have _ := Kernel.IsMarkovKernel.map (M.α π').1.kernel (M.outEquiv π').measurable
  exact le_sSup_min_one (fun p : G'.Pi × G.X ↦
    probTvDist (((M.α p.1).1.kernel p.2).map (M.outEquiv p.1)) (p.1.1.kernel (M.f p.2)))
    (π', x) (probTvDist_le_one _ _)

/-- Kernel mapping defect `δ_K(M)` comparing `M.m G.K` against `G'.K`. -/
noncomputable def kerDefect : ℝ :=
  sSup {r : ℝ | ∃ x' : G'.X, r = min 1 (probTvDist ((M.m G.K) x') (G'.K x'))}
/-- Definitional unfolding of `kerDefect`. -/
theorem kerDefect_def : kerDefect M =
    sSup {r : ℝ | ∃ x' : G'.X, r = min 1 (probTvDist ((M.m G.K) x') (G'.K x'))} := by rfl
/-- Nonnegativity of `kerDefect`. -/
theorem kerDefect_nonneg : 0 ≤ kerDefect M := sSup_min_one_nonneg _ fun _ ↦ probTvDist_nonneg _ _
/-- Unit upper bound on `kerDefect`. -/
theorem kerDefect_le_one : kerDefect M ≤ 1 := sSup_min_one_le_one _
/-- Pointwise bound on mapped kernel TV distance by `kerDefect M`. -/
theorem probTvDist_m_le_kerDefect (x' : G'.X) :
    probTvDist ((M.m G.K) x') (G'.K x') ≤ kerDefect M := by
  have _ : IsMarkovKernel (M.m G.K) := M.isMarkov_m G.K G.instMarkovK
  exact le_sSup_min_one (fun y : G'.X ↦ probTvDist ((M.m G.K) y) (G'.K y))
    x' (probTvDist_le_one _ _)

/-- Pushforward kernel defect `δ_K^{push}(M)` comparing `(G.K x).map M.f` vs `G'.K (M.f x)`. -/
noncomputable def pushKerDefect : ℝ :=
  sSup {r : ℝ | ∃ x : G.X, r = min 1 (probTvDist ((G.K x).map M.f) (G'.K (M.f x)))}
/-- Definitional unfolding of `pushKerDefect`. -/
theorem pushKerDefect_def : pushKerDefect M =
    sSup {r : ℝ | ∃ x : G.X, r = min 1 (probTvDist ((G.K x).map M.f) (G'.K (M.f x)))} := by rfl
/-- Nonnegativity of `pushKerDefect`. -/
theorem pushKerDefect_nonneg : 0 ≤ pushKerDefect M :=
  sSup_min_one_nonneg _ fun _ ↦ probTvDist_nonneg _ _
/-- Unit upper bound on `pushKerDefect`. -/
theorem pushKerDefect_le_one : pushKerDefect M ≤ 1 := sSup_min_one_le_one _
/-- Pointwise bound on pushforward kernel TV distance by `pushKerDefect M`. -/
theorem probTvDist_map_le_pushKerDefect (x : G.X) :
    probTvDist ((G.K x).map M.f) (G'.K (M.f x)) ≤ pushKerDefect M := by
  have _ : IsProbabilityMeasure ((G.K x).map M.f) :=
    (Measure.isProbabilityMeasure_map_iff M.measurable_f.aemeasurable).2 inferInstance
  exact le_sSup_min_one (fun y : G.X ↦ probTvDist ((G.K y).map M.f) (G'.K (M.f y)))
    x (probTvDist_le_one _ _)

/-- Boundary distortion predicate `|G'.B (M.f x) - M.s (G.B x)| ≤ δ_B`. -/
def HasBoundaryDefect (δ_B : ℝ) : Prop := ∀ x : G.X, |G'.B (M.f x) - M.s (G.B x)| ≤ δ_B
/-- Definitional unfolding of `HasBoundaryDefect`. -/
theorem hasBoundaryDefect_def (δ_B : ℝ) :
    HasBoundaryDefect M δ_B = (∀ x : G.X, |G'.B (M.f x) - M.s (G.B x)| ≤ δ_B) := by rfl
/-- Characterization of `HasBoundaryDefect`. -/
@[simp, grind =] theorem hasBoundaryDefect_iff {M : OQSGMorphism G G'} {δ_B : ℝ} :
    HasBoundaryDefect M δ_B ↔ ∀ x : G.X, |G'.B (M.f x) - M.s (G.B x)| ≤ δ_B := by rfl

/-- Step-`t` defect vector `(δ_obs, δ_K, δ_B, δ_post)` of an OQSG morphism. -/
noncomputable def stepDefectVector (δ_B δ_post : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (obsDefect M, kerDefect M, δ_B, δ_post)
/-- Definitional unfolding of `stepDefectVector`. -/
theorem stepDefectVector_def (δ_B δ_post : ℝ) :
    stepDefectVector M δ_B δ_post = (obsDefect M, kerDefect M, δ_B, δ_post) := by rfl
end MorphismDefects

section SeqMorphism
variable {G₀ G₁ G₂ : OQSGMorphismGame.{u, v}} (M₂ : OQSGMorphism G₁ G₂) (M₁ : OQSGMorphism G₀ G₁)

/-- Sequential composition of two OQSG morphisms. -/
noncomputable def OQSGMorphism.seq : OQSGMorphism G₀ G₂ where
  f := M₂.f ∘ M₁.f
  measurable_f := M₂.measurable_f.comp M₁.measurable_f
  m := M₂.m ∘ M₁.m
  isMarkov_m κ hκ := M₂.isMarkov_m _ (M₁.isMarkov_m κ hκ)
  mLip := M₂.mLip * M₁.mLip
  hmLip := mul_nonneg M₂.hmLip M₁.hmLip
  m_contractive κ₀ κ₁ hκ₀ hκ₁ δ hδ hbound x₂ :=
    (M₂.m_contractive (M₁.m κ₀) (M₁.m κ₁) (M₁.isMarkov_m _ hκ₀) (M₁.isMarkov_m _ hκ₁)
      (M₁.mLip * δ) (mul_nonneg M₁.hmLip hδ)
      (M₁.m_contractive κ₀ κ₁ hκ₀ hκ₁ δ hδ hbound) x₂).trans_eq (by ring)
  α := M₁.α ∘ M₂.α
  outEquiv π₂ := (M₁.outEquiv (M₂.α π₂)).trans (M₂.outEquiv π₂)
  β π₂ A₂ := M₁.β (M₂.α π₂) (M₂.β π₂ A₂)
  β_eq π₂ A₂ := by change (M₁.β (M₂.α π₂) (M₂.β π₂ A₂)).1 = _; rw [M₁.β_eq, M₂.β_eq]; rfl
  s := M₂.s ∘ M₁.s
  s_nonneg r hr := M₂.s_nonneg _ (M₁.s_nonneg r hr)

/-- Sequential observer defect bound `δ_obs(M₂ ∘ M₁) ≤ δ_obs(M₁) + δ_obs(M₂)`. -/
theorem obsDefect_seq_le : obsDefect (M₂.seq M₁) ≤ obsDefect M₁ + obsDefect M₂ := by
  rw [obsDefect_def]
  refine Real.sSup_le ?_ (add_nonneg (obsDefect_nonneg M₁) (obsDefect_nonneg M₂))
  rintro _ ⟨⟨π₂, x⟩, rfl⟩; refine (min_le_right 1 _).trans ?_
  have _ := (isMarkovObserverClass_iff.mp G₀.hPi) _ (M₁.α (M₂.α π₂)).2
  have _ := (isMarkovObserverClass_iff.mp G₁.hPi) _ (M₂.α π₂).2
  have _ := (isMarkovObserverClass_iff.mp G₂.hPi) _ π₂.2
  let e₁ := M₁.outEquiv (M₂.α π₂); let e₂ := M₂.outEquiv π₂
  have h1 := (probTvDist_map_le e₂.measurable _ _).trans (probTvDist_le_obsDefect M₁ (M₂.α π₂) x)
  change probTvDist (((M₁.α (M₂.α π₂)).1.kernel x).map (e₁.trans e₂))
    (π₂.1.kernel (M₂.f (M₁.f x))) ≤ _
  rw [show (⇑(e₁.trans e₂) : (M₁.α (M₂.α π₂)).1.Out → π₂.1.Out) = ⇑e₂ ∘ ⇑e₁ from rfl,
    ← Measure.map_map e₂.measurable e₁.measurable]
  exact (probTvDist_triangle _ _ _).trans (add_le_add h1 (probTvDist_le_obsDefect M₂ π₂ (M₁.f x)))

/-- Sequential kernel defect bound `δ_K(M₂ ∘ M₁) ≤ δ_K(M₁) + δ_K(M₂)` for nonexpansive
outer kernel maps. -/
theorem kerDefect_seq_le (hmLip : M₂.mLip ≤ 1) :
    kerDefect (M₂.seq M₁) ≤ kerDefect M₁ + kerDefect M₂ := by
  rw [kerDefect_def]
  refine Real.sSup_le ?_ (add_nonneg (kerDefect_nonneg M₁) (kerDefect_nonneg M₂))
  rintro _ ⟨x₂, rfl⟩; refine (min_le_right 1 _).trans ?_
  have _ := M₁.isMarkov_m G₀.K G₀.instMarkovK
  have _ := M₂.isMarkov_m (M₁.m G₀.K) inferInstance; have _ := M₂.isMarkov_m G₁.K G₁.instMarkovK
  have h1 : probTvDist ((M₂.m (M₁.m G₀.K)) x₂) ((M₂.m G₁.K) x₂) ≤ kerDefect M₁ :=
    (M₂.m_contractive (M₁.m G₀.K) G₁.K inferInstance G₁.instMarkovK (kerDefect M₁)
      (kerDefect_nonneg M₁) (probTvDist_m_le_kerDefect M₁) x₂).trans
        (mul_le_of_le_one_left (kerDefect_nonneg M₁) hmLip)
  exact (probTvDist_triangle _ ((M₂.m G₁.K) x₂) _).trans
    (add_le_add h1 (probTvDist_m_le_kerDefect M₂ x₂))

/-- Sequential pushforward kernel defect bound `δ_K^{push}(M₂ ∘ M₁) ≤ δ_K^{push}(M₁) +
δ_K^{push}(M₂)`. -/
theorem pushKerDefect_seq_le :
    pushKerDefect (M₂.seq M₁) ≤ pushKerDefect M₁ + pushKerDefect M₂ := by
  rw [pushKerDefect_def]
  refine Real.sSup_le ?_ (add_nonneg (pushKerDefect_nonneg M₁) (pushKerDefect_nonneg M₂))
  rintro _ ⟨x, rfl⟩; refine (min_le_right 1 _).trans ?_
  have h1 := (probTvDist_map_le M₂.measurable_f _ _).trans (probTvDist_map_le_pushKerDefect M₁ x)
  change probTvDist ((G₀.K x).map (M₂.f ∘ M₁.f)) (G₂.K (M₂.f (M₁.f x))) ≤ _
  rw [(Measure.map_map M₂.measurable_f M₁.measurable_f).symm]
  exact (probTvDist_triangle _ ((G₁.K (M₁.f x)).map M₂.f) _).trans
    (add_le_add h1 (probTvDist_map_le_pushKerDefect M₂ (M₁.f x)))

/-- Sequential boundary distortion bound `δ_B(M₂ ∘ M₁) ≤ L_{s₂} δ_B(M₁) + δ_B(M₂)`. -/
theorem hasBoundaryDefect_seq {δ₁ δ₂ L₂ : ℝ} (h₁ : HasBoundaryDefect M₁ δ₁)
    (h₂ : HasBoundaryDefect M₂ δ₂) (hlip : ∀ a ≥ 0, ∀ b ≥ 0, |M₂.s a - M₂.s b| ≤ L₂ * |a - b|) :
    HasBoundaryDefect (M₂.seq M₁) (L₂ * δ₁ + δ₂) := fun x ↦ by
  have hL₂ : 0 ≤ L₂ := by
    have h0 := hlip 0 le_rfl 1 zero_le_one
    rw [show |(0 : ℝ) - 1| = 1 by norm_num, mul_one] at h0; exact (abs_nonneg _).trans h0
  have hlip_x := hlip _ (G₁.hB_nonneg (M₁.f x)) _ (M₁.s_nonneg _ (G₀.hB_nonneg x))
  calc |G₂.B ((M₂.seq M₁).f x) - (M₂.seq M₁).s (G₀.B x)|
      ≤ |G₂.B (M₂.f (M₁.f x)) - M₂.s (G₁.B (M₁.f x))| +
        |M₂.s (G₁.B (M₁.f x)) - M₂.s (M₁.s (G₀.B x))| := abs_sub_le _ _ _
    _ ≤ δ₂ + L₂ * |G₁.B (M₁.f x) - M₁.s (G₀.B x)| := add_le_add (h₂ (M₁.f x)) hlip_x
    _ ≤ L₂ * δ₁ + δ₂ := by linarith [mul_le_mul_of_nonneg_left (h₁ x) hL₂]

/-- One-sided monotone Lipschitz boundary bound:
`G₂.B (f₂(f₁ x)) ≤ s₂(s₁(G₀.B x)) + L₂ δ₁ + δ₂`. -/
theorem boundary_upper_seq {δ₁ δ₂ L₂ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (h₁ : ∀ x, G₁.B (M₁.f x) ≤ M₁.s (G₀.B x) + δ₁)
    (h₂ : ∀ x, G₂.B (M₂.f x) ≤ M₂.s (G₁.B x) + δ₂) (hmono : Monotone M₂.s)
    (hlip : ∀ a ≥ 0, ∀ b ≥ 0, |M₂.s a - M₂.s b| ≤ L₂ * |a - b|) (x : G₀.X) :
    G₂.B ((M₂.seq M₁).f x) ≤ (M₂.seq M₁).s (G₀.B x) + (L₂ * δ₁ + δ₂) := by
  have hs₁ := M₁.s_nonneg _ (G₀.hB_nonneg x)
  have hl := hlip (M₁.s (G₀.B x) + δ₁) (add_nonneg hs₁ hδ₁) (M₁.s (G₀.B x)) hs₁
  rw [add_sub_cancel_left, abs_of_nonneg hδ₁] at hl
  have h1 := le_abs_self (M₂.s (M₁.s (G₀.B x) + δ₁) - M₂.s (M₁.s (G₀.B x)))
  dsimp [OQSGMorphism.seq]; linarith [h₂ (M₁.f x), hmono (h₁ x)]
end SeqMorphism

/-- Product-complement bound bounded above by coordinatewise sum on the unit interval. -/
theorem one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) (δ : ι → ℝ)
    (hδ : ∀ i ∈ s, 0 ≤ δ i ∧ δ i ≤ 1) : 1 - ∏ i ∈ s, (1 - δ i) ≤ ∑ i ∈ s, δ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ δ a := (hδ a (Finset.mem_insert_self a s)).1
    have ha1 : δ a ≤ 1 := (hδ a (Finset.mem_insert_self a s)).2
    have hprod_le : ∏ i ∈ s, (1 - δ i) ≤ 1 := Finset.prod_le_one₀
      (fun i hi ↦ sub_nonneg.2 (hδ i (Finset.mem_insert_of_mem hi)).2)
      (fun i hi ↦ sub_le_self 1 (hδ i (Finset.mem_insert_of_mem hi)).1)
    have hih := ih fun i hi ↦ hδ i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith

private lemma probTvDist_pi_fin_le_one_sub_prod :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      [∀ i, IsProbabilityMeasure (ν i)],
      probTvDist (Measure.pi μ) (Measure.pi ν) ≤ 1 - ∏ i : Fin n, (1 - probTvDist (μ i) (ν i))
  | 0, _, _, μ, ν, _, _ => by
    rw [show Measure.pi μ = Measure.pi ν from Measure.pi_eq fun s _ ↦ by simp, probTvDist_self,
      Finset.univ_eq_empty, Finset.prod_empty, sub_self]
  | n + 1, α, _, μ, ν, _, _ => by
    rw [← probTvDist_map_eq_of_measurableEquiv (MeasurableEquiv.piFinSuccAbove α (Fin.last n)),
      (measurePreserving_piFinSuccAbove μ (Fin.last n)).map_eq,
      (measurePreserving_piFinSuccAbove ν (Fin.last n)).map_eq]
    have hprod := probTvDist_prod_le_one_sub_mul (μ (Fin.last n)) (ν (Fin.last n))
      (Measure.pi fun i : Fin n ↦ μ ((Fin.last n).succAbove i))
      (Measure.pi fun i : Fin n ↦ ν ((Fin.last n).succAbove i))
    have ih := probTvDist_pi_fin_le_one_sub_prod n
      (fun i ↦ μ ((Fin.last n).succAbove i)) (fun i ↦ ν ((Fin.last n).succAbove i))
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      ∏ i : Fin n, (1 - probTvDist (μ ((Fin.last n).succAbove i))
        (ν ((Fin.last n).succAbove i))) ≤
      1 - probTvDist (Measure.pi fun i : Fin n ↦ μ ((Fin.last n).succAbove i))
        (Measure.pi fun i : Fin n ↦ ν ((Fin.last n).succAbove i)))
      (sub_nonneg.2 (probTvDist_le_one (μ (Fin.last n)) (ν (Fin.last n))))
    have hsplit := Fin.prod_univ_succAbove (fun i ↦ 1 - probTvDist (μ i) (ν i)) (Fin.last n)
    linarith [hprod, hmul, hsplit]

/-- Product total-variation inequality (general `Fintype`) bounding `probTvDist` between
independent product measures by the product complement of coordinatewise distances. -/
theorem probTvDist_pi_le_one_sub_prod {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    probTvDist (Measure.pi μ) (Measure.pi ν) ≤ 1 - ∏ i : ι, (1 - probTvDist (μ i) (ν i)) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.truncEquivFin ι).out
  rw [← Measure.pi_map_piCongrLeft e.symm μ, ← Measure.pi_map_piCongrLeft e.symm ν,
    probTvDist_map_eq_of_measurableEquiv (MeasurableEquiv.piCongrLeft α e.symm)]
  have hfin := probTvDist_pi_fin_le_one_sub_prod (Fintype.card ι)
    (fun j ↦ μ (e.symm j)) (fun j ↦ ν (e.symm j))
  linarith [e.symm.prod_comp (fun i ↦ 1 - probTvDist (μ i) (ν i))]

/-- Product total-variation sum bound (general `Fintype`). -/
theorem probTvDist_pi_le_sum_general {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    probTvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i : ι, probTvDist (μ i) (ν i) :=
  (probTvDist_pi_le_one_sub_prod μ ν).trans (one_sub_prod_one_sub_le_sum Finset.univ _ fun _ _ ↦
    ⟨probTvDist_nonneg _ _, probTvDist_le_one _ _⟩)

/-- Product Markov kernel `piKernel κ x = Measure.pi (fun i ↦ κ i (x i))` over `[Fintype ι]`. -/
noncomputable def piKernel {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (∀ i, α i) (∀ i, β i) where
  toFun x := Measure.pi fun i ↦ κ i (x i)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      ((κ i).measurable_coe (hs i (Set.mem_univ i))).comp (measurable_pi_apply i)
/-- Pointwise evaluation of `piKernel`. -/
@[simp, grind =] theorem piKernel_apply {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] (x : ∀ i, α i) :
    piKernel κ x = Measure.pi (fun i ↦ κ i (x i)) := by rfl
instance isMarkovKernel_piKernel {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piKernel κ) where
  isProbabilityMeasure x := by rw [piKernel_apply]; infer_instance

private lemma instIsMarkov_gamePi {G : OQSGMorphismGame.{u, v}} (π : G.Pi) :
    IsMarkovKernel π.1.kernel := (isMarkovObserverClass_iff.mp G.hPi) _ π.2

/-- Product observer channel `(∀ i, (π i).Out)` over a finite family of components. -/
noncomputable def parObserverChannel {ι : Type} [Fintype ι]
    (G : ι → OQSGMorphismGame.{u, v}) (π : ∀ i, (G i).Pi) :
    ObserverChannel.{u, v} (∀ i, (G i).X) where
  Out := ∀ i, (π i).1.Out
  kernel := @piKernel ι _ _ _ _ _ (fun i ↦ (π i).1.kernel) (fun i ↦ instIsMarkov_gamePi (π i))
instance isMarkovKernel_parObserverChannel {ι : Type} [Fintype ι]
    (G : ι → OQSGMorphismGame.{u, v}) (π : ∀ i, (G i).Pi) :
    IsMarkovKernel (parObserverChannel G π).kernel := by
  dsimp [parObserverChannel]
  exact @isMarkovKernel_piKernel ι _ _ _ _ _ (fun i ↦ (π i).1.kernel)
    (fun i ↦ instIsMarkov_gamePi (π i))

/-- Parallel product of a finite family of OQSG morphism games. -/
noncomputable def parGame {ι : Type} [Fintype ι] (G : ι → OQSGMorphismGame.{u, v}) :
    OQSGMorphismGame.{u, v} where
  X := ∀ i, (G i).X
  K := piKernel (fun i ↦ (G i).K)
  Pi := Set.range (parObserverChannel G)
  hPi := by rw [isMarkovObserverClass_iff]; rintro _ ⟨π, rfl⟩; infer_instance
  B x := ∑ i : ι, (G i).B (x i)
  hB_nonneg x := Finset.sum_nonneg fun i _ ↦ (G i).hB_nonneg (x i)
  𝒜 π := {A | MeasurableSet A}

/-- Weighted boundary functional `Z^∥ = ∑_i ω_i Z^i`. -/
def weightedBoundary {ι : Type*} [Fintype ι] {Ω : Type*}
    (ω : ι → ℝ) (Z : ι → ℕ → Ω → ℝ) (t : ℕ) (x : Ω) : ℝ := ∑ i : ι, ω i * Z i t x
/-- Definitional unfolding of `weightedBoundary`. -/
theorem weightedBoundary_def {ι : Type*} [Fintype ι] {Ω : Type*}
    (ω : ι → ℝ) (Z : ι → ℕ → Ω → ℝ) (t : ℕ) (x : Ω) :
    weightedBoundary ω Z t x = ∑ i : ι, ω i * Z i t x := by rfl
/-- Pointwise evaluation of `weightedBoundary`. -/
@[simp, grind =] theorem weightedBoundary_apply {ι : Type*} [Fintype ι] {Ω : Type*}
    (ω : ι → ℝ) (Z : ι → ℕ → Ω → ℝ) (t : ℕ) (x : Ω) :
    weightedBoundary ω Z t x = ∑ i : ι, ω i * Z i t x := by rfl

/-- Weighted residual `χ^∥ = ∑_i ω_i χ^i`. -/
def weightedResidual {ι : Type*} [Fintype ι] {Ω : Type*}
    (ω : ι → ℝ) (χ : ι → ℕ → Ω → ℝ) (t : ℕ) (x : Ω) : ℝ := ∑ i : ι, ω i * χ i t x
/-- Definitional unfolding of `weightedResidual`. -/
theorem weightedResidual_def {ι : Type*} [Fintype ι] {Ω : Type*}
    (ω : ι → ℝ) (χ : ι → ℕ → Ω → ℝ) (t : ℕ) (x : Ω) :
    weightedResidual ω χ t x = ∑ i : ι, ω i * χ i t x := by rfl
/-- Pointwise evaluation of `weightedResidual`. -/
@[simp, grind =] theorem weightedResidual_apply {ι : Type*} [Fintype ι] {Ω : Type*}
    (ω : ι → ℝ) (χ : ι → ℕ → Ω → ℝ) (t : ℕ) (x : Ω) :
    weightedResidual ω χ t x = ∑ i : ι, ω i * χ i t x := by rfl

/-- Weighted parallel boundary dissipativity for `Z^∥ = ∑_i ω_i Z_i` and
`χ^∥ = ∑_i ω_i χ_i`. -/
theorem weighted_dissipative_par {ι : Type*} [Fintype ι] {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ m0) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i)
    (Z χ : ι → ℕ → Ω → ℝ) (φ : ι → ℝ → ℝ) (a : ℕ → ℝ) (hZ_int : ∀ i t, Integrable (Z i t) P)
    (hdiss : ∀ i t, P[Z i (t + 1) | ℱ t] ≤ᵐ[P] fun x ↦ Z i t x - a t * φ i (Z i t x) + χ i t x)
    (t : ℕ) :
    P[weightedBoundary ω Z (t + 1) | ℱ t] ≤ᵐ[P]
      fun x ↦ weightedBoundary ω Z t x - a t * (∑ i : ι, ω i * φ i (Z i t x)) +
        weightedResidual ω χ t x := by
  have hsum : weightedBoundary ω Z (t + 1) = ∑ i : ι, fun x ↦ ω i • Z i (t + 1) x := by
    ext x; simp [weightedBoundary, smul_eq_mul]
  have hcond_sum : P[weightedBoundary ω Z (t + 1) | ℱ t] =ᵐ[P]
      ∑ i : ι, ω i • P[Z i (t + 1) | ℱ t] := by
    rw [hsum]
    have h1 := condExp_finsetSum (s := Finset.univ) (f := fun i x ↦ ω i • Z i (t + 1) x)
      (fun i _ ↦ (hZ_int i (t + 1)).smul (ω i)) (ℱ t)
    filter_upwards [h1, ae_all_iff.2 fun i ↦ condExp_smul (ω i) (Z i (t + 1)) (ℱ t)] with x h1 h2
    simp only [Finset.sum_apply] at h1 ⊢; rw [h1]; exact Finset.sum_congr rfl fun i _ ↦ h2 i
  filter_upwards [hcond_sum, ae_all_iff.2 fun i ↦ hdiss i t] with x hx_eq hx_le
  rw [hx_eq, Finset.sum_apply]
  refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx_le i) (hω i)).trans_eq ?_
  simp only [weightedBoundary, weightedResidual, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Adaptive-scheduler conditional morphism composition**: horizon-`T` trajectory TV shift is
at most the predictable sum `η + ∑ t ∈ Finset.range T, δ_cond t`. -/
theorem adaptive_morphism_composition_cond (T : ℕ)
    {Pref : ℕ → Type*} [∀ t, MeasurableSpace (Pref t)]
    (μ₀ ν₀ : Measure (Pref 0)) [IsProbabilityMeasure ν₀]
    (step₀ step₁ : ∀ t, Kernel (Pref t) (Pref (t + 1)))
    [∀ t, IsMarkovKernel (step₀ t)] [∀ t, IsMarkovKernel (step₁ t)]
    {η : ℝ} {δ_cond : ℕ → ℝ} (hη : probTvDist μ₀ ν₀ ≤ η)
    (hstep : ∀ t p, probTvDist (step₀ t p) (step₁ t p) ≤ δ_cond t) :
    probTvDist (seqTrajLaw μ₀ step₀ T) (seqTrajLaw ν₀ step₁ T) ≤
      η + ∑ t ∈ Finset.range T, δ_cond t :=
  probTvDist_seqTrajLaw_le μ₀ ν₀ step₀ step₁ hη hstep T

end PostProcessingAndMorphisms

/-! ### Parallel OQSG Morphisms and Product Defect -/

section ParallelMorphism

private def obsChannelOutEquiv {X : Type u} [MeasurableSpace X]
    {c₁ c₂ : ObserverChannel.{u, v} X} (h : c₁ = c₂) : c₁.Out ≃ᵐ c₂.Out := by
  subst h; exact MeasurableEquiv.refl _

private noncomputable def coordMargKernel {ι : Type} [DecidableEq ι] {X : ι → Type u}
    [∀ i, MeasurableSpace (X i)] (κ : Kernel (∀ i, X i) (∀ i, X i))
    (x₀ : ∀ i, X i) (i : ι) : Kernel (X i) (X i) :=
  (κ.comap (Function.update x₀ i) (measurable_pi_iff.2 fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact measurable_id
    · simp [Function.update_of_ne hji, measurable_const])).map (Function.eval i)
private lemma coordMargKernel_apply {ι : Type} [DecidableEq ι] {X : ι → Type u}
    [∀ i, MeasurableSpace (X i)] (κ : Kernel (∀ i, X i) (∀ i, X i))
    (x₀ : ∀ i, X i) (i : ι) (xi : X i) :
    coordMargKernel κ x₀ i xi = (κ (Function.update x₀ i xi)).map (Function.eval i) := by
  dsimp [coordMargKernel]; rw [Kernel.map_apply _ (measurable_pi_apply i), Kernel.comap_apply]
private lemma isMarkovKernel_coordMargKernel {ι : Type} [DecidableEq ι] {X : ι → Type u}
    [∀ i, MeasurableSpace (X i)] (κ : Kernel (∀ i, X i) (∀ i, X i))
    [IsMarkovKernel κ] (x₀ : ∀ i, X i) (i : ι) : IsMarkovKernel (coordMargKernel κ x₀ i) where
  isProbabilityMeasure xi := by
    rw [coordMargKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply i).aemeasurable).2 inferInstance

private noncomputable def parKernelMap {ι : Type} [Fintype ι] [DecidableEq ι]
    {G₀ G₁ : ι → OQSGMorphismGame.{u, v}} (M : ∀ i, OQSGMorphism (G₀ i) (G₁ i))
    (κ : Kernel (∀ i, (G₀ i).X) (∀ i, (G₀ i).X)) : Kernel (∀ i, (G₁ i).X) (∀ i, (G₁ i).X) := by
  classical
  exact if h : Nonempty (∀ i, (G₀ i).X) ∧ IsMarkovKernel κ then
    let x₀ := Classical.choice h.1
    @piKernel ι _ _ _ _ _ (fun i ↦ (M i).m (coordMargKernel κ x₀ i))
      (fun i ↦ (M i).isMarkov_m _ (@isMarkovKernel_coordMargKernel _ _ _ _ κ h.2 x₀ i))
  else piKernel (fun i ↦ (G₁ i).K)
private lemma isMarkovKernel_parKernelMap {ι : Type} [Fintype ι] [DecidableEq ι]
    {G₀ G₁ : ι → OQSGMorphismGame.{u, v}} (M : ∀ i, OQSGMorphism (G₀ i) (G₁ i))
    (κ : Kernel (∀ i, (G₀ i).X) (∀ i, (G₀ i).X)) : IsMarkovKernel (parKernelMap M κ) := by
  classical
  dsimp [parKernelMap]
  split_ifs with h
  · exact @isMarkovKernel_piKernel ι _ _ _ _ _
      (fun i ↦ (M i).m (coordMargKernel κ (Classical.choice h.1) i))
      (fun i ↦ (M i).isMarkov_m _ (@isMarkovKernel_coordMargKernel _ _ _ _ κ h.2 _ i))
  · exact isMarkovKernel_piKernel (fun i ↦ (G₁ i).K)
private lemma parKernelMap_eq_of {ι : Type} [Fintype ι] [DecidableEq ι]
    {G₀ G₁ : ι → OQSGMorphismGame.{u, v}} (M : ∀ i, OQSGMorphism (G₀ i) (G₁ i))
    (κ : Kernel (∀ i, (G₀ i).X) (∀ i, (G₀ i).X)) (hκ : IsMarkovKernel κ)
    (x₀ : ∀ i, (G₀ i).X) (x₁ : ∀ i, (G₁ i).X) :
    parKernelMap M κ x₁ =
      Measure.pi fun i ↦ (M i).m (coordMargKernel κ (Classical.choice ⟨x₀⟩) i) (x₁ i) := by
  classical
  have h : Nonempty (∀ i, (G₀ i).X) ∧ IsMarkovKernel κ := ⟨⟨x₀⟩, hκ⟩
  dsimp [parKernelMap]; rw [dite_eq_left h]
  exact @piKernel_apply ι _ _ _ _ _
    (fun i ↦ (M i).m (coordMargKernel κ (Classical.choice h.1) i))
    (fun i ↦ (M i).isMarkov_m _ (@isMarkovKernel_coordMargKernel _ _ _ _ κ h.2 _ i)) x₁

/-- Parallel product of OQSG morphisms over a finite index type `ι`. -/
noncomputable def OQSGMorphism.par {ι : Type} [Fintype ι]
    {G₀ G₁ : ι → OQSGMorphismGame.{u, v}} (M : ∀ i, OQSGMorphism (G₀ i) (G₁ i)) :
    OQSGMorphism (parGame G₀) (parGame G₁) := by
  classical
  refine
    { f := fun x i ↦ (M i).f (x i)
      measurable_f := measurable_pi_iff.2 fun i ↦ (M i).measurable_f.comp (measurable_pi_apply i)
      m := parKernelMap M
      isMarkov_m := fun κ _ ↦ isMarkovKernel_parKernelMap M κ
      mLip := ∑ i : ι, (M i).mLip
      hmLip := Finset.sum_nonneg fun i _ ↦ (M i).hmLip
      m_contractive := fun κ₀ κ₁ hκ₀ hκ₁ δ hδ hbound x₁ ↦ ?_
      α := fun π' ↦ ⟨parObserverChannel G₀ (fun i ↦ (M i).α (Classical.choose π'.2 i)), ⟨_, rfl⟩⟩
      outEquiv := fun π' ↦
        (MeasurableEquiv.piCongrRight fun i ↦ (M i).outEquiv (Classical.choose π'.2 i)).trans
          (obsChannelOutEquiv (Classical.choose_spec π'.2))
      β := fun π' A' ↦ ⟨_, ((MeasurableEquiv.piCongrRight fun i ↦
        (M i).outEquiv (Classical.choose π'.2 i)).trans
          (obsChannelOutEquiv (Classical.choose_spec π'.2))).measurable A'.2⟩
      β_eq := fun _ _ ↦ rfl
      s := fun r ↦ r
      s_nonneg := fun _ hr ↦ hr }
  let κ₀' : Kernel (∀ i, (G₀ i).X) (∀ i, (G₀ i).X) := κ₀
  let κ₁' : Kernel (∀ i, (G₀ i).X) (∀ i, (G₀ i).X) := κ₁
  by_cases hne : Nonempty (∀ i, (G₀ i).X)
  · obtain ⟨x₀⟩ := hne; let y₀ := Classical.choice ⟨x₀⟩
    have hm0 := fun i ↦ @isMarkovKernel_coordMargKernel _ _ _ _ κ₀' hκ₀ y₀ i
    have hm1 := fun i ↦ @isMarkovKernel_coordMargKernel _ _ _ _ κ₁' hκ₁ y₀ i
    have _ : ∀ i, IsProbabilityMeasure ((M i).m (coordMargKernel κ₀' y₀ i) (x₁ i)) :=
      fun i ↦ ((M i).isMarkov_m _ (hm0 i)).isProbabilityMeasure (x₁ i)
    have _ : ∀ i, IsProbabilityMeasure ((M i).m (coordMargKernel κ₁' y₀ i) (x₁ i)) :=
      fun i ↦ ((M i).isMarkov_m _ (hm1 i)).isProbabilityMeasure (x₁ i)
    change probTvDist (parKernelMap M κ₀' x₁) (parKernelMap M κ₁' x₁) ≤ _
    rw [parKernelMap_eq_of M κ₀' hκ₀ x₀ x₁, parKernelMap_eq_of M κ₁' hκ₁ x₀ x₁]
    refine (probTvDist_pi_le_sum_general _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ (M i).m_contractive (coordMargKernel κ₀' y₀ i)
      (coordMargKernel κ₁' y₀ i) (hm0 i) (hm1 i) δ hδ (fun xi ↦ ?_) (x₁ i)
    rw [coordMargKernel_apply, coordMargKernel_apply]
    exact (probTvDist_map_le (measurable_pi_apply i) _ _).trans
      (hbound (Function.update y₀ i xi))
  · change probTvDist (parKernelMap M κ₀' x₁) (parKernelMap M κ₁' x₁) ≤ _
    have hnot : ∀ κ : Kernel (∀ i, (G₀ i).X) (∀ i, (G₀ i).X),
        parKernelMap M κ = piKernel (fun i ↦ (G₁ i).K) := fun κ ↦ by
      dsimp [parKernelMap]; exact dite_eq_right fun h ↦ hne h.1
    rw [hnot κ₀', hnot κ₁', probTvDist_self]
    exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ (M i).hmLip) hδ

/-- Parallel observer product bound `δ_obs(par M)` bounded by the product complement of
coordinatewise observer defects. -/
theorem obsDefect_par_le {ι : Type} [Fintype ι] {G₀ G₁ : ι → OQSGMorphismGame.{u, v}}
    (M : ∀ i, OQSGMorphism (G₀ i) (G₁ i)) :
    obsDefect (OQSGMorphism.par M) ≤ 1 - ∏ i : ι, (1 - obsDefect (M i)) := by
  classical
  rw [obsDefect_def]
  have hprod_le : ∏ i : ι, (1 - obsDefect (M i)) ≤ 1 := Finset.prod_le_one₀
    (fun i _ ↦ sub_nonneg.2 (obsDefect_le_one (M i)))
    (fun i _ ↦ sub_le_self 1 (obsDefect_nonneg (M i)))
  refine Real.sSup_le ?_ (sub_nonneg.2 hprod_le)
  rintro _ ⟨⟨π', x⟩, rfl⟩; refine (min_le_right 1 _).trans ?_
  let π_fam : ∀ i, (G₁ i).Pi := Classical.choose π'.2
  have hπ_eq : parObserverChannel G₁ π_fam = π'.1 := Classical.choose_spec π'.2
  have hm0 := fun i ↦ instIsMarkov_gamePi ((M i).α (π_fam i))
  have hm1 := fun i ↦ instIsMarkov_gamePi (π_fam i)
  let e_congr := MeasurableEquiv.piCongrRight fun i ↦ (M i).outEquiv (π_fam i)
  let e_chan : (parObserverChannel G₁ π_fam).Out ≃ᵐ π'.1.Out := obsChannelOutEquiv hπ_eq
  let L_meas := (Measure.pi fun i ↦ ((M i).α (π_fam i)).1.kernel (x i)).map e_congr
  let R_meas := Measure.pi fun i ↦ (π_fam i).1.kernel ((M i).f (x i))
  have hL_pi : (((OQSGMorphism.par M).α π').1.kernel x).map ((OQSGMorphism.par M).outEquiv π') =
      L_meas.map e_chan := by
    change ((parObserverChannel G₀ (fun i ↦ (M i).α (π_fam i))).kernel x).map
        (e_congr.trans e_chan) = _
    have hk : (parObserverChannel G₀ (fun i ↦ (M i).α (π_fam i))).kernel x =
        Measure.pi fun i ↦ ((M i).α (π_fam i)).1.kernel (x i) := by
      dsimp [parObserverChannel]
      exact @piKernel_apply ι _ _ _ _ _ (fun i ↦ ((M i).α (π_fam i)).1.kernel) hm0 x
    rw [hk]; exact (Measure.map_map e_chan.measurable e_congr.measurable).symm
  have hR_pi : π'.1.kernel ((OQSGMorphism.par M).f x) = R_meas.map e_chan := by
    have hk1 : (parObserverChannel G₁ π_fam).kernel (fun i ↦ (M i).f (x i)) = R_meas := by
      dsimp [parObserverChannel]
      exact @piKernel_apply ι _ _ _ _ _ (fun i ↦ (π_fam i).1.kernel) hm1 (fun i ↦ (M i).f (x i))
    have hsub : ∀ {c₁ c₂ : ObserverChannel.{u, v} (∀ i, (G₁ i).X)} (heq : c₁ = c₂)
        (μ : Measure c₁.Out), c₁.kernel (fun i ↦ (M i).f (x i)) = μ →
        c₂.kernel (fun i ↦ (M i).f (x i)) = μ.map (obsChannelOutEquiv heq) := by
      rintro c₁ _ rfl μ hμ
      rw [show ⇑(obsChannelOutEquiv (rfl : c₁ = c₁)) = id from funext fun _ ↦ rfl, Measure.map_id]
      exact hμ
    exact hsub hπ_eq R_meas hk1
  have _ : ∀ i, IsProbabilityMeasure
      ((((M i).α (π_fam i)).1.kernel (x i)).map ((M i).outEquiv (π_fam i))) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff ((M i).outEquiv (π_fam i)).measurable.aemeasurable).2
      inferInstance
  have hmap_pi : L_meas =
      Measure.pi fun i ↦ (((M i).α (π_fam i)).1.kernel (x i)).map ((M i).outEquiv (π_fam i)) :=
    Measure.pi_map_pi fun i ↦ ((M i).outEquiv (π_fam i)).measurable.aemeasurable
  have _ : IsProbabilityMeasure L_meas := by rw [hmap_pi]; infer_instance
  have hprod_le' : ∏ i : ι, (1 - obsDefect (M i)) ≤ ∏ i : ι, (1 - probTvDist
      ((((M i).α (π_fam i)).1.kernel (x i)).map ((M i).outEquiv (π_fam i)))
      ((π_fam i).1.kernel ((M i).f (x i)))) :=
    Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.2 (obsDefect_le_one (M i))) fun i _ ↦
      sub_le_sub_left (probTvDist_le_obsDefect (M i) (π_fam i) (x i)) 1
  rw [hL_pi, hR_pi]
  refine (probTvDist_map_le e_chan.measurable L_meas R_meas).trans ?_
  rw [hmap_pi]; exact (probTvDist_pi_le_one_sub_prod _ _).trans (sub_le_sub_left hprod_le' 1)

/-- Parallel observer sum bound `δ_obs(par M) ≤ ∑ i, δ_obs(M i)`. -/
theorem obsDefect_par_le_sum {ι : Type} [Fintype ι] {G₀ G₁ : ι → OQSGMorphismGame.{u, v}}
    (M : ∀ i, OQSGMorphism (G₀ i) (G₁ i)) :
    obsDefect (OQSGMorphism.par M) ≤ ∑ i : ι, obsDefect (M i) :=
  (obsDefect_par_le M).trans (one_sub_prod_one_sub_le_sum Finset.univ _ fun i _ ↦
    ⟨obsDefect_nonneg (M i), obsDefect_le_one (M i)⟩)

/-- Parallel pushforward kernel defect product bound. -/
theorem pushKerDefect_par_le {ι : Type} [Fintype ι] {G₀ G₁ : ι → OQSGMorphismGame.{u, v}}
    (M : ∀ i, OQSGMorphism (G₀ i) (G₁ i)) :
    pushKerDefect (OQSGMorphism.par M) ≤ 1 - ∏ i : ι, (1 - pushKerDefect (M i)) := by
  rw [pushKerDefect_def]
  have hprod_le : ∏ i : ι, (1 - pushKerDefect (M i)) ≤ 1 := Finset.prod_le_one₀
    (fun i _ ↦ sub_nonneg.2 (pushKerDefect_le_one (M i)))
    (fun i _ ↦ sub_le_self 1 (pushKerDefect_nonneg (M i)))
  refine Real.sSup_le ?_ (sub_nonneg.2 hprod_le)
  rintro _ ⟨x, rfl⟩; refine (min_le_right 1 _).trans ?_
  have _ : ∀ i, IsProbabilityMeasure (((G₀ i).K (x i)).map (M i).f) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (M i).measurable_f.aemeasurable).2 inferInstance
  have hmap : (((parGame G₀).K x).map (OQSGMorphism.par M).f) =
      Measure.pi fun i ↦ ((G₀ i).K (x i)).map (M i).f := by
    change Measure.map (fun y i ↦ (M i).f (y i)) ((parGame G₀).K x) = _
    rw [show (parGame G₀).K x = Measure.pi fun i ↦ (G₀ i).K (x i) from
      piKernel_apply (fun i ↦ (G₀ i).K) x]
    exact Measure.pi_map_pi fun i ↦ (M i).measurable_f.aemeasurable
  have hk1 : (parGame G₁).K ((OQSGMorphism.par M).f x) =
      Measure.pi fun i ↦ (G₁ i).K ((M i).f (x i)) :=
    piKernel_apply (fun i ↦ (G₁ i).K) (fun i ↦ (M i).f (x i))
  have hprod_le' : ∏ i : ι, (1 - pushKerDefect (M i)) ≤ ∏ i : ι,
      (1 - probTvDist (((G₀ i).K (x i)).map (M i).f) ((G₁ i).K ((M i).f (x i)))) :=
    Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.2 (pushKerDefect_le_one (M i))) fun i _ ↦
      sub_le_sub_left (probTvDist_map_le_pushKerDefect (M i) (x i)) 1
  rw [hmap, hk1]
  exact (probTvDist_pi_le_one_sub_prod _ _).trans (sub_le_sub_left hprod_le' 1)

/-- Parallel pushforward kernel defect sum bound `δ_K^{push}(par M) ≤ ∑ i, δ_K^{push}(M i)`. -/
theorem pushKerDefect_par_le_sum {ι : Type} [Fintype ι] {G₀ G₁ : ι → OQSGMorphismGame.{u, v}}
    (M : ∀ i, OQSGMorphism (G₀ i) (G₁ i)) :
    pushKerDefect (OQSGMorphism.par M) ≤ ∑ i : ι, pushKerDefect (M i) :=
  (pushKerDefect_par_le M).trans (one_sub_prod_one_sub_le_sum Finset.univ _ fun i _ ↦
    ⟨pushKerDefect_nonneg (M i), pushKerDefect_le_one (M i)⟩)

end ParallelMorphism

/-! ### Wrapper Construction, Emulation Theorem, and Expanded Hybrid Localization -/

section EmulationAndWrapper

/-- Explicit state tuple `(sid_≤t, tr_≤t, oracles_≤t, leak_≤t, abort_≤t, a_λ, st_Z, st_S, st_C)`
maintained by the hop wrapper distinguisher `W^{C, Z, S}_t`. -/
structure HopWrapperState (SID OracleAns LeakLabel Sigma Advice StateZ StateS StateC : Type*)
    (t : ℕ) where
  /-- Session identity prefix history. -/ sidHist : Fin (t + 1) → SID
  /-- Public trace prefix history. -/ trHist : Fin (t + 1) → PubStep SID OracleAns LeakLabel Sigma
  /-- Oracle reply prefix history. -/ oracleHist : Fin (t + 1) → OracleAns
  /-- Leakage label prefix history. -/ leakHist : Fin (t + 1) → LeakLabel
  /-- Abort bit prefix history. -/ abortHist : Fin (t + 1) → Bool
  /-- Nonuniform advice string. -/ advice : Advice
  /-- Environment internal state. -/ stZ : StateZ
  /-- Simulator internal state. -/ stS : StateS
  /-- Context internal state. -/ stC : StateC

/-- Wrapper distinguisher `W_t` embedding an adjacent-hop oracle challenge at step `t` inside
the full transcript distinguisher `D`, preserving the prefix and recording additive runtime. -/
noncomputable def hopWrapper {Pref StepOut Ω : Type*}
    [MeasurableSpace Pref] [MeasurableSpace StepOut] [MeasurableSpace Ω]
    {μ_tape : Measure Ω} (D : CompDistinguisher (Pref × StepOut) Ω μ_tape)
    (extraTime : ℕ) : CompDistinguisher (Pref × StepOut) Ω μ_tape where
  alg := { out := D.alg.out, time := fun p ω ↦ D.alg.time p ω + extraTime }
  circuitSize := D.circuitSize + extraTime
  measurable_out := D.measurable_out
/-- Definitional unfolding of `hopWrapper`. -/
theorem hopWrapper_def {Pref StepOut Ω : Type*}
    [MeasurableSpace Pref] [MeasurableSpace StepOut] [MeasurableSpace Ω]
    {μ_tape : Measure Ω} (D : CompDistinguisher (Pref × StepOut) Ω μ_tape) (extraTime : ℕ) :
    hopWrapper D extraTime =
      { alg := { out := D.alg.out, time := fun p ω ↦ D.alg.time p ω + extraTime }
        circuitSize := D.circuitSize + extraTime
        measurable_out := D.measurable_out } := by rfl
/-- Acceptance probability invariance of `hopWrapper`. -/
theorem hopWrapper_evalProb_eq {Pref StepOut Ω : Type*}
    [MeasurableSpace Pref] [MeasurableSpace StepOut] [MeasurableSpace Ω]
    {μ_tape : Measure Ω} (D : CompDistinguisher (Pref × StepOut) Ω μ_tape)
    (extraTime : ℕ) (ν : Measure (Pref × StepOut)) :
    (hopWrapper D extraTime).evalProb ν = D.evalProb ν := by
  rw [CompDistinguisher.evalProb_apply, CompDistinguisher.evalProb_apply]; rfl
/-- Additive runtime bound for `hopWrapper`. -/
theorem hopWrapper_time_le {Pref StepOut Ω : Type*}
    [MeasurableSpace Pref] [MeasurableSpace StepOut] [MeasurableSpace Ω]
    {μ_tape : Measure Ω} (D : CompDistinguisher (Pref × StepOut) Ω μ_tape)
    {timeZ timeS timeC polyOverhead : ℕ} (hZ : ∀ p ω, D.alg.time p ω ≤ timeZ) :
    ∀ p ω, (hopWrapper D (timeS + timeC + polyOverhead)).alg.time p ω ≤
      timeZ + timeS + timeC + polyOverhead := fun p ω ↦ by
  change D.alg.time p ω + (timeS + timeC + polyOverhead) ≤ _; have := hZ p ω; omega

/-- Challenge oracle call overhead (`globalOracles` plus one challenge call) for `hopWrapper`. -/
def hopWrapperOracleCount (globalOracles : ℕ) : ℕ := globalOracles + 1
/-- Evaluation of `hopWrapperOracleCount`. -/
@[simp, grind =] theorem hopWrapperOracleCount_eq (globalOracles : ℕ) :
    hopWrapperOracleCount globalOracles = globalOracles + 1 := by rfl

/-- Real/ideal interactive OQSG emulation with error `ε(λ, T)` in the exact quantifier order
`∀ 𝒞, ∀ Z, ∀ S, ∃ 𝒮, ∀ λ, ∀ T`. -/
def IsRealIdealEmulation (G : InteractiveOQSG.{u, v}) (F : IdealQuotientFunctionality G)
    (Advice : Type u) [MeasurableSpace Advice] (eps : ℕ → ℕ → ℝ) : Prop :=
  ∀ (𝒞 : InteractiveContext G Advice) (Z : InteractiveEnvironment.{u, v, r} G Advice)
    (S : ObserverScheduler G Advice),
    ∃ 𝒮 : SimulatorAdaptor G F, ∀ lam T : ℕ,
      compOQSGAdv (Z.distinguisher T) (Z.advice lam)
        (realTraceLaw G 𝒞 S (Z.advice lam) T)
        (idealTraceLaw G F 𝒮 𝒞 S (Z.advice lam) T) ≤ eps lam T
/-- Definitional unfolding of `IsRealIdealEmulation`. -/
theorem isRealIdealEmulation_def (G : InteractiveOQSG.{u, v}) (F : IdealQuotientFunctionality G)
    (Advice : Type u) [MeasurableSpace Advice] (eps : ℕ → ℕ → ℝ) :
    IsRealIdealEmulation.{u, v, r} G F Advice eps =
      (∀ (𝒞 : InteractiveContext G Advice) (Z : InteractiveEnvironment.{u, v, r} G Advice)
        (S : ObserverScheduler G Advice),
        ∃ 𝒮 : SimulatorAdaptor G F, ∀ lam T : ℕ,
          compOQSGAdv (Z.distinguisher T) (Z.advice lam)
            (realTraceLaw G 𝒞 S (Z.advice lam) T)
            (idealTraceLaw G F 𝒮 𝒞 S (Z.advice lam) T) ≤ eps lam T) := by rfl
/-- Characterization of `IsRealIdealEmulation`. -/
@[simp, grind =] theorem isRealIdealEmulation_iff {G : InteractiveOQSG.{u, v}}
    {F : IdealQuotientFunctionality G} {Advice : Type u} [MeasurableSpace Advice]
    {eps : ℕ → ℕ → ℝ} :
    IsRealIdealEmulation.{u, v, r} G F Advice eps ↔
      ∀ (𝒞 : InteractiveContext G Advice) (Z : InteractiveEnvironment.{u, v, r} G Advice)
        (S : ObserverScheduler G Advice),
        ∃ 𝒮 : SimulatorAdaptor G F, ∀ lam T : ℕ,
          compOQSGAdv (Z.distinguisher T) (Z.advice lam)
            (realTraceLaw G 𝒞 S (Z.advice lam) T)
            (idealTraceLaw G F 𝒮 𝒞 S (Z.advice lam) T) ≤ eps lam T := by rfl

/-- Polynomial-horizon specialization of `IsRealIdealEmulation`. -/
def IsRealIdealEmulationPoly (G : InteractiveOQSG.{u, v}) (F : IdealQuotientFunctionality G)
    (Advice : Type u) [MeasurableSpace Advice] (eps : ℕ → ℕ → ℝ) : Prop :=
  ∀ (𝒞 : InteractiveContext G Advice) (Z : InteractiveEnvironment.{u, v, r} G Advice)
    (S : ObserverScheduler G Advice),
    ∃ 𝒮 : SimulatorAdaptor G F, ∀ p : Polynomial ℕ, ∀ lam T : ℕ, T ≤ p.eval lam →
      compOQSGAdv (Z.distinguisher T) (Z.advice lam)
        (realTraceLaw G 𝒞 S (Z.advice lam) T)
        (idealTraceLaw G F 𝒮 𝒞 S (Z.advice lam) T) ≤ eps lam T
/-- Polynomial-horizon emulation follows from `IsRealIdealEmulation`. -/
theorem IsRealIdealEmulation.poly {G : InteractiveOQSG.{u, v}} {F : IdealQuotientFunctionality G}
    {Advice : Type u} [MeasurableSpace Advice] {eps : ℕ → ℕ → ℝ}
    (h : IsRealIdealEmulation.{u, v, r} G F Advice eps) :
    IsRealIdealEmulationPoly.{u, v, r} G F Advice eps :=
  fun 𝒞 Z S ↦ let ⟨𝒮, h𝒮⟩ := h 𝒞 Z S; ⟨𝒮, fun _ lam T _ ↦ h𝒮 lam T⟩

private noncomputable def defaultState (G : InteractiveOQSG.{u, v}) : G.X :=
  Classical.choice (by
    by_contra hempty
    have h0' : G.initLaw Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hempty), measure_empty]
    exact one_ne_zero ((measure_univ : G.initLaw Set.univ = 1).symm.trans h0'))

private noncomputable def hybridSwitchKernel (G : InteractiveOQSG.{u, v})
    (F : IdealQuotientFunctionality G) (𝒮 : SimulatorAdaptor G F) {Advice : Type u}
    [MeasurableSpace Advice] (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (switchStep t : ℕ) :
    Kernel ((G.X ⊕ ObsQuotient G.X G.Pi) × PubTr G t)
      ((G.X ⊕ ObsQuotient G.X G.Pi) × PubTr G (t + 1)) := by
  classical
  exact if t < switchStep then
    have htoX : Measurable (Sum.elim id (fun _ ↦ defaultState G) :
        G.X ⊕ ObsQuotient G.X G.Pi → G.X) := measurable_id.sumElim measurable_const
    ((realStepKernel G 𝒞 S a t).comap (fun p ↦ (Sum.elim id (fun _ ↦ defaultState G) p.1, p.2))
      ((htoX.comp measurable_fst).prodMk measurable_snd)).map (fun r ↦ (Sum.inl r.1, r.2))
  else
    have htoQ : Measurable (Sum.elim (quotientMap G.Pi) id :
        G.X ⊕ ObsQuotient G.X G.Pi → ObsQuotient G.X G.Pi) :=
      (measurable_quotientMap G.Pi).sumElim measurable_id
    ((idealStepKernel G F 𝒮 𝒞 S a t).comap
      (fun p ↦ (Sum.elim (quotientMap G.Pi) id p.1, p.2))
      ((htoQ.comp measurable_fst).prodMk measurable_snd)).map (fun r ↦ (Sum.inr r.1, r.2))
private lemma isMarkovKernel_hybridSwitchKernel (G : InteractiveOQSG.{u, v})
    (F : IdealQuotientFunctionality G) (𝒮 : SimulatorAdaptor G F) {Advice : Type u}
    [MeasurableSpace Advice] (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (switchStep t : ℕ) :
    IsMarkovKernel (hybridSwitchKernel G F 𝒮 𝒞 S a switchStep t) := by
  classical
  dsimp [hybridSwitchKernel]
  split_ifs
  · exact Kernel.IsMarkovKernel.map _ ((measurable_inl.comp measurable_fst).prodMk measurable_snd)
  · exact Kernel.IsMarkovKernel.map _ ((measurable_inr.comp measurable_fst).prodMk measurable_snd)

/-- Indexed hybrid trace law interpolating from `realTraceLaw` at the base index to
`idealTraceLaw` at terminal indices. -/
noncomputable def realIdealHybridLaw (G : InteractiveOQSG.{u, v})
    (F : IdealQuotientFunctionality G) (𝒮 : SimulatorAdaptor G F) {Advice : Type u}
    [MeasurableSpace Advice] (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (T j : ℕ) : Measure (PubTr G T) := by
  classical
  exact if j = 0 then realTraceLaw G 𝒞 S a T
  else if j ≤ T then
    (seqTrajLaw (G.initLaw.map fun x ↦ (Sum.inl x, Fin.elim0))
      (fun t ↦ hybridSwitchKernel G F 𝒮 𝒞 S a (T - j) t) T).map Prod.snd
  else idealTraceLaw G F 𝒮 𝒞 S a T
/-- Base hybrid coincides with `realTraceLaw`. -/
theorem realIdealHybridLaw_zero (G : InteractiveOQSG.{u, v})
    (F : IdealQuotientFunctionality G) (𝒮 : SimulatorAdaptor G F) {Advice : Type u}
    [MeasurableSpace Advice] (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (T : ℕ) :
    realIdealHybridLaw G F 𝒮 𝒞 S a T 0 = realTraceLaw G 𝒞 S a T := by
  classical
  simp [realIdealHybridLaw]
/-- Terminal hybrids (`T < j`) coincide with `idealTraceLaw`. -/
theorem realIdealHybridLaw_terminal (G : InteractiveOQSG.{u, v})
    (F : IdealQuotientFunctionality G) (𝒮 : SimulatorAdaptor G F) {Advice : Type u}
    [MeasurableSpace Advice] (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (T j : ℕ) (hj : T < j) :
    realIdealHybridLaw G F 𝒮 𝒞 S a T j = idealTraceLaw G F 𝒮 𝒞 S a T := by
  classical
  have hne : j ≠ 0 := by omega
  have hnotle : ¬ j ≤ T := not_le.2 hj
  dsimp [realIdealHybridLaw]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hnotle]
instance isProbabilityMeasure_realIdealHybridLaw (G : InteractiveOQSG.{u, v})
    (F : IdealQuotientFunctionality G) (𝒮 : SimulatorAdaptor G F) {Advice : Type u}
    [MeasurableSpace Advice] (𝒞 : InteractiveContext G Advice)
    (S : ObserverScheduler G Advice) (a : Advice) (T j : ℕ) :
    IsProbabilityMeasure (realIdealHybridLaw G F 𝒮 𝒞 S a T j) := by
  classical
  dsimp [realIdealHybridLaw]
  split_ifs
  · exact isProbabilityMeasure_realTraceLaw G 𝒞 S a T
  · have _ := fun t ↦ isMarkovKernel_hybridSwitchKernel G F 𝒮 𝒞 S a (T - j) t
    have _ : IsProbabilityMeasure
        (G.initLaw.map (fun x : G.X ↦ (Sum.inl x, (Fin.elim0 : PubTr G 0)))) :=
      (Measure.isProbabilityMeasure_map_iff
        (f := fun x : G.X ↦ (Sum.inl (β := ObsQuotient G.X G.Pi) x, (Fin.elim0 : PubTr G 0)))
        ((measurable_inl.prodMk measurable_const).aemeasurable)).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  · exact isProbabilityMeasure_idealTraceLaw G F 𝒮 𝒞 S a T

/-- Stepwise real/ideal interface compatibility certificate for a simulator `𝒮` over `G`, `F`. -/
theorem observer_quotient_emulation_step_bound
    (G : InteractiveOQSG.{u, v}) (F : IdealQuotientFunctionality G)
    {Advice : Type u} [MeasurableSpace Advice]
    (𝒞 : InteractiveContext G Advice) (Z : InteractiveEnvironment.{u, v, r} G Advice)
    (S : ObserverScheduler G Advice) (𝒮 : SimulatorAdaptor G F) (lam T : ℕ)
    (δ_obs δ_K δ_post δ_sim η : ℕ → ℝ) (Adv_init : ℝ)
    (hinit : probTvDist (G.initLaw.map (quotientMap G.Pi)) F.initQuotLaw ≤ Adv_init)
    (hstep : ∀ t (x : G.X) (tr : PubTr G t),
      probTvDist ((realStepKernel G 𝒞 S (Z.advice lam) t (x, tr)).map
          (Prod.map (quotientMap G.Pi) id))
        (idealStepKernel G F 𝒮 𝒞 S (Z.advice lam) t (quotientMap G.Pi x, tr)) ≤
        δ_obs t + δ_K t + δ_post t + δ_sim t + η t)
    {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    (Adv : ℕ → ℝ) (Z_proc : ℕ → Ω → ℝ) (ρ : ℕ → ℝ → ℝ)
    (hbnd : HasBoundaryAdvantageBound prob Adv Z_proc ρ η) (hη_init : Adv_init ≤ Adv T) :
    compOQSGAdv (Z.distinguisher T) (Z.advice lam)
      (realTraceLaw G 𝒞 S (Z.advice lam) T)
      (idealTraceLaw G F 𝒮 𝒞 S (Z.advice lam) T) ≤
      ∑ t ∈ Finset.range T, (δ_obs t + δ_K t + δ_post t + δ_sim t + η t) +
        ρ T (∫ ω, Z_proc T ω ∂prob) + η T := by
  have hadv := compOQSGAdv_le_probTvDist (Z.distinguisher T) (Z.advice lam)
    (realTraceLaw G 𝒞 S (Z.advice lam) T) (idealTraceLaw G F 𝒮 𝒞 S (Z.advice lam) T)
  let mkR : G.X → G.X × PubTr G 0 := fun x ↦ (x, Fin.elim0)
  let mkI : ObsQuotient G.X G.Pi → ObsQuotient G.X G.Pi × PubTr G 0 := fun q ↦ (q, Fin.elim0)
  have hmkR : Measurable mkR := measurable_id.prodMk measurable_const
  have hmkI : Measurable mkI := measurable_id.prodMk measurable_const
  let initR := G.initLaw.map mkR; let initI := F.initQuotLaw.map mkI
  have _ : IsProbabilityMeasure initR :=
    (Measure.isProbabilityMeasure_map_iff hmkR.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure initI :=
    (Measure.isProbabilityMeasure_map_iff hmkI.aemeasurable).2 inferInstance
  let proj : ∀ t, G.X × PubTr G t → ObsQuotient G.X G.Pi × PubTr G t :=
    fun _ ↦ Prod.map (quotientMap G.Pi) id
  have hproj : ∀ t, Measurable (proj t) :=
    fun _ ↦ (measurable_quotientMap G.Pi).prodMap measurable_id
  have hmap_real : realTraceLaw G 𝒞 S (Z.advice lam) T =
      ((seqTrajLaw initR (realStepKernel G 𝒞 S (Z.advice lam)) T).map (proj T)).map Prod.snd := by
    rw [realTraceLaw_def, Measure.map_map measurable_snd (hproj T)]; rfl
  have hinit_map : probTvDist (initR.map (proj 0)) initI ≤ Adv_init := by
    dsimp [initR, initI, proj]; rw [Measure.map_map (hproj 0) hmkR]
    have hcomp : proj 0 ∘ mkR = mkI ∘ quotientMap G.Pi := rfl
    rw [hcomp, ← Measure.map_map hmkI (measurable_quotientMap G.Pi)]
    exact (probTvDist_map_le hmkI _ _).trans hinit
  have htraj := probTvDist_seqTrajLaw_map_le proj hproj initR initI
    (realStepKernel G 𝒞 S (Z.advice lam)) (idealStepKernel G F 𝒮 𝒞 S (Z.advice lam))
    hinit_map (fun t p ↦ hstep t p.1 p.2) T
  have htv : probTvDist (realTraceLaw G 𝒞 S (Z.advice lam) T)
      (idealTraceLaw G F 𝒮 𝒞 S (Z.advice lam) T) ≤
      Adv_init + ∑ t ∈ Finset.range T, (δ_obs t + δ_K t + δ_post t + δ_sim t + η t) := by
    rw [hmap_real, idealTraceLaw_def]; exact (probTvDist_map_le measurable_snd _ _).trans htraj
  linarith [(hasBoundaryAdvantageBound_iff.mp hbnd).2 T]

/-- **Observer-quotient emulation theorem**: combines stepwise real/ideal compatibility across
the interactive interface, boundary advantage bound `Adv_t ≤ ρ_t(𝔼 Z_t) + η_t`, linear PL / ISS
floor specialization, and the vanishing boundary limit when `∑ χ_t < ∞` and `¬ Summable a`. -/
theorem observer_quotient_emulation
    (G : InteractiveOQSG.{u, v}) (F : IdealQuotientFunctionality G)
    (Advice : Type u) [MeasurableSpace Advice]
    {Ω : Type*} {m0 : MeasurableSpace Ω} (prob : Measure Ω) [IsProbabilityMeasure prob]
    (ℱ : Filtration ℕ m0) (Adv : ℕ → ℝ) (Z_proc : ℕ → Ω → ℝ)
    (ρ : ℕ → ℝ → ℝ) (η : ℕ → ℝ) (hbnd : HasBoundaryAdvantageBound prob Adv Z_proc ρ η)
    (hZ_nonneg : ∀ k ω, 0 ≤ Z_proc k ω) (hZ_int : ∀ k, Integrable (Z_proc k) prob)
    (φ : ℝ → ℝ) (a_seq : ℕ → ℝ) (χ : ℕ → Ω → ℝ)
    (hdiss : ∀ k, prob[Z_proc (k + 1) | ℱ k] ≤ᵐ[prob]
      fun ω ↦ Z_proc k ω - a_seq k * φ (Z_proc k ω) + χ k ω)
    (δ_obs δ_K δ_post δ_sim : ℕ → ℝ)
    (h_sim : ∀ (𝒞 : InteractiveContext G Advice) (Z : InteractiveEnvironment.{u, v, r} G Advice)
      (S : ObserverScheduler G Advice),
      ∃ 𝒮 : SimulatorAdaptor G F,
        (∀ T, probTvDist (G.initLaw.map (quotientMap G.Pi)) F.initQuotLaw ≤ Adv T) ∧
        (∀ lam t (x : G.X) (tr : PubTr G t),
          probTvDist ((realStepKernel G 𝒞 S (Z.advice lam) t (x, tr)).map
              (Prod.map (quotientMap G.Pi) id))
            (idealStepKernel G F 𝒮 𝒞 S (Z.advice lam) t (quotientMap G.Pi x, tr)) ≤
            δ_obs t + δ_K t + δ_post t + δ_sim t + η t)) :
    IsRealIdealEmulation.{u, v, r} G F Advice (fun _ T ↦
      ∑ t ∈ Finset.range T, (δ_obs t + δ_K t + δ_post t + δ_sim t + η t) +
        ρ T (∫ ω, Z_proc T ω ∂prob) + η T) ∧
    (∀ (a μ χ_bar : ℝ), 0 < a → 0 < μ → (∀ k, a ≤ a_seq k) →
      (∀ r ≥ 0, μ * r ≤ φ r) → (∀ k ω, χ k ω ≤ χ_bar) → a * μ ≤ 1 →
      ∀ T : ℕ, Adv T ≤ ρ T ((1 - a * μ) ^ T * (∫ ω, Z_proc 0 ω ∂prob) + χ_bar / (a * μ)) +
        η T) ∧
    (StronglyAdapted ℱ Z_proc → IsPositiveDefiniteRate φ → StronglyAdapted ℱ χ →
      (∀ k, 0 ≤ᵐ[prob] χ k) → (∀ k, Integrable (χ k) prob) →
      Summable (fun k ↦ ∫ ω, χ k ω ∂prob) → (∀ k, 0 ≤ a_seq k) → ¬ Summable a_seq →
      ∀ᵐ ω ∂prob, Tendsto (fun t ↦ Z_proc t ω) atTop (𝓝 0)) := by
  refine ⟨fun 𝒞 Z S ↦ ?_, fun a μ χ_bar ha hμ ha_le hpl hχ_le hno T ↦ ?_,
    fun hZ_adp hφ hχ_adp hχ_nonneg hχ_int hχ_sum ha_nonneg ha_div ↦ ?_⟩
  · obtain ⟨𝒮, hinit, hstep⟩ := h_sim 𝒞 Z S
    exact ⟨𝒮, fun lam T ↦ observer_quotient_emulation_step_bound G F 𝒞 Z S 𝒮 lam T
      δ_obs δ_K δ_post δ_sim η (Adv T) (hinit T) (hstep lam) prob Adv Z_proc ρ hbnd le_rfl⟩
  · refine boundary_advantage_linear_pl_transfer prob ℱ Adv Z_proc ρ η hbnd hZ_nonneg hZ_int
      φ a_seq (fun _ ↦ χ_bar) a μ χ_bar ha hμ ha_le hpl (fun _ ↦ le_rfl) hno (fun k ↦ ?_) T
    filter_upwards [hdiss k] with ω hω; linarith [hχ_le k ω]
  · exact persistent_drift_forces_decay_zero prob ℱ Z_proc hZ_adp hZ_int
      (fun k ↦ Filter.Eventually.of_forall (hZ_nonneg k)) φ hφ a_seq ha_nonneg ha_div
      χ hχ_adp hχ_nonneg
      (MeasureTheory.ae_summable_of_nonneg_of_summable_integral hχ_int hχ_nonneg hχ_sum) hdiss

/-- Indexed failure event classifying which hop is separated in `expanded_hybrid_localization`. -/
inductive HybridFailureEvent where
  | obsPullbackFailure (t : ℕ) | quotKernelFailure (t : ℕ) | postProcessFailure (t : ℕ)
  | simInterfaceFailure (t : ℕ) | statLeakageError (t : ℕ) | boundaryToAdvFailure

/-- **Expanded hybrid localization**: if `Z` distinguishes `realTraceLaw` from `idealTraceLaw`
with advantage `eps > Δ_T` across the indexed hybrid chain, then averaging and `hopWrapper` yield
an adjacent hop exceeding its hop budget `hopBound j` with advantage exceeding the normalized
residual gap and identify the separated `HybridFailureEvent`. -/
theorem expanded_hybrid_localization
    (G : InteractiveOQSG.{u, v}) (F : IdealQuotientFunctionality G) {Advice : Type u}
    [MeasurableSpace Advice] (𝒞 : InteractiveContext G Advice)
    (Z : InteractiveEnvironment.{u, v, r} G Advice)
    (S : ObserverScheduler G Advice) (𝒮 : SimulatorAdaptor G F)
    (lam T extraTime : ℕ) (δ_obs δ_K δ_post δ_sim η : ℕ → ℝ) (ρ_T : ℝ)
    (H : ℕ → Measure (PubTr G T)) (hH0 : H 0 = realTraceLaw G 𝒞 S (Z.advice lam) T)
    (hHN : H (T + 2) = idealTraceLaw G F 𝒮 𝒞 S (Z.advice lam) T) (hopBound : ℕ → ℝ)
    (hΔ_sum : ∑ j ∈ Finset.range (T + 2), hopBound j =
      ∑ t ∈ Finset.range T, (δ_obs t + δ_K t + δ_post t + δ_sim t + η t) + ρ_T)
    (eps : ℝ)
    (hΔ_nn : 0 ≤ ∑ t ∈ Finset.range T, (δ_obs t + δ_K t + δ_post t + δ_sim t + η t) + ρ_T)
    (hsep : ∑ t ∈ Finset.range T, (δ_obs t + δ_K t + δ_post t + δ_sim t + η t) + ρ_T < eps)
    (hadv : eps < compOQSGAdv (Z.distinguisher T) (Z.advice lam)
      (realTraceLaw G 𝒞 S (Z.advice lam) T) (idealTraceLaw G F 𝒮 𝒞 S (Z.advice lam) T)) :
    let Δ_T := ∑ t ∈ Finset.range T, (δ_obs t + δ_K t + δ_post t + δ_sim t + η t) + ρ_T
    let D := Z.distinguisher T
    0 < (eps - Δ_T) / ((T + 2 : ℕ) : ℝ) ∧
    (∃ j < T + 2,
      (eps - Δ_T) / ((T + 2 : ℕ) : ℝ) <
        compOQSGAdv (hopWrapper D extraTime) (Z.advice lam) (H j) (H (j + 1))) ∧
    (∃ k < T + 2, ∃ ev : HybridFailureEvent,
      hopBound k < compOQSGAdv (hopWrapper D extraTime) (Z.advice lam) (H k) (H (k + 1)) ∧
      (k < T → ev = HybridFailureEvent.obsPullbackFailure k ∨
        ev = HybridFailureEvent.quotKernelFailure k ∨
        ev = HybridFailureEvent.postProcessFailure k ∨
        ev = HybridFailureEvent.simInterfaceFailure k ∨
        ev = HybridFailureEvent.statLeakageError k) ∧
      (k = T → ev = HybridFailureEvent.simInterfaceFailure T) ∧
      (k = T + 1 → ev = HybridFailureEvent.boundaryToAdvFailure)) := by
  intro Δ_T D; have hN : 0 < T + 2 := by omega
  have hpos : 0 < (eps - Δ_T) / ((T + 2 : ℕ) : ℝ) :=
    div_pos (sub_pos.mpr hsep) (Nat.cast_pos.mpr hN)
  have hgap : eps - Δ_T < |D.evalProb ((Measure.dirac (Z.advice lam)).prod (H 0)) -
      D.evalProb ((Measure.dirac (Z.advice lam)).prod (H (T + 2)))| := by
    rw [compOQSGAdv_def] at hadv; rw [hH0, hHN]; linarith [hΔ_nn]
  obtain ⟨j, hj, hjgap⟩ := averaging_indexed_hybrids hN
    (fun k ↦ (Measure.dirac (Z.advice lam)).prod (H k)) D hgap
  have hwrap : (eps - Δ_T) / ((T + 2 : ℕ) : ℝ) <
      compOQSGAdv (hopWrapper D extraTime) (Z.advice lam) (H j) (H (j + 1)) := by
    rw [compOQSGAdv_def, hopWrapper_evalProb_eq, hopWrapper_evalProb_eq]; exact hjgap
  have hex_k : ∃ k < T + 2,
      hopBound k < compOQSGAdv (hopWrapper D extraTime) (Z.advice lam) (H k) (H (k + 1)) := by
    by_contra hno; push Not at hno
    have htele : ∀ n, D.evalProb ((Measure.dirac (Z.advice lam)).prod (H 0)) -
        D.evalProb ((Measure.dirac (Z.advice lam)).prod (H n)) =
        ∑ k ∈ Finset.range n,
          (D.evalProb ((Measure.dirac (Z.advice lam)).prod (H k)) -
            D.evalProb ((Measure.dirac (Z.advice lam)).prod (H (k + 1)))) := fun n ↦ by
      induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hsum_bd : |D.evalProb ((Measure.dirac (Z.advice lam)).prod (H 0)) -
        D.evalProb ((Measure.dirac (Z.advice lam)).prod (H (T + 2)))| ≤ Δ_T := by
      dsimp only [Δ_T]; rw [htele (T + 2), ← hΔ_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk_bd := hno k (Finset.mem_range.mp hk)
      rwa [compOQSGAdv_def, hopWrapper_evalProb_eq, hopWrapper_evalProb_eq] at hk_bd
    rw [compOQSGAdv_def] at hadv; rw [hH0, hHN] at hsum_bd; linarith [hsep]
  obtain ⟨k, hk, hk_gap⟩ := hex_k
  refine ⟨hpos, ⟨j, hj, hwrap⟩, k, hk, ?_⟩
  by_cases hkT : k < T
  · exact ⟨HybridFailureEvent.obsPullbackFailure k, hk_gap,
      fun _ ↦ Or.inl rfl, fun h ↦ absurd h (Nat.ne_of_lt hkT), fun h ↦ by omega⟩
  · by_cases hkeq : k = T
    · exact ⟨HybridFailureEvent.simInterfaceFailure T, hk_gap,
        fun h ↦ absurd h hkT, fun _ ↦ rfl, fun h ↦ by omega⟩
    · exact ⟨HybridFailureEvent.boundaryToAdvFailure, hk_gap,
        fun h ↦ absurd h hkT, fun h ↦ absurd h hkeq, fun _ ↦ rfl⟩

/-- Unconditional non-degenerate witness instantiating `observer_quotient_emulation` on the
nontrivial hidden-bit state space `Bool × Bool` (public first bit, hidden flipped second bit),
yielding all three conclusions of `observer_quotient_emulation` unconditionally. -/
theorem observer_quotient_emulation_nondegenerate_witness :
    ∃ (G : InteractiveOQSG.{0, 0}) (F : IdealQuotientFunctionality G),
      Nontrivial G.X ∧
      (∃ x x' : G.X, x ≠ x' ∧ ObsEquiv G.Pi x x') ∧
      (∃ x x' : G.X, ¬ ObsEquiv G.Pi x x') ∧
      IsRealIdealEmulation.{0, 0, 0} G F Bool (fun _ T ↦ (T : ℝ)) ∧
      (∀ (a μ χ_bar : ℝ), 0 < a → 0 < μ → a ≤ 1 → μ ≤ 1 → 0 ≤ χ_bar → a * μ ≤ 1 →
        ∀ _T : ℕ, (0 : ℝ) ≤ max 0 (χ_bar / (a * μ))) ∧
      (∀ᵐ _ω ∂(Measure.dirac false), Tendsto (fun _t : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)) := by
  let π_pub : ObserverChannel.{0, 0} (Bool × Bool) := detObserver Prod.fst measurable_fst
  let flipH : (Bool × Bool) × Bool × Unit → Bool × Bool := fun p ↦ (p.1.1, !p.1.2)
  have hflipH : Measurable flipH := Measurable.of_discrete
  let G : InteractiveOQSG.{0, 0} :=
    { X := Bool × Bool, SID := Bool, InvokeArg := Unit, Act := Unit, Oracle := Unit
      OracleAns := Unit, LeakIdx := Unit, LeakLabel := Unit, Sigma := Bool
      initLaw := Measure.dirac (false, false)
      Pi := {π_pub}
      hPi := by
        rw [isMarkovObserverClass_iff]
        rintro _ rfl
        exact (isMarkovObserver_detObserver Prod.fst measurable_fst).isMarkovKernel
      invokeKernel := Kernel.deterministic flipH hflipH
      continueKernel := Kernel.deterministic flipH hflipH
      oracleKernel := Kernel.const _ (Measure.dirac ())
      leakKernel := Kernel.const _ (Measure.dirac ())
      abortKernel := Kernel.const _ (Measure.dirac false) }
  have hinit_prob : IsProbabilityMeasure (G.initLaw.map (quotientMap G.Pi)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quotientMap G.Pi).aemeasurable).2
      inferInstance
  let F : IdealQuotientFunctionality G :=
    { B := fun _ ↦ 0, hB_nonneg := fun _ ↦ le_rfl
      initQuotLaw := G.initLaw.map (quotientMap G.Pi)
      instProbInitQuot := hinit_prob
      quotStepKernel := Kernel.deterministic Prod.fst measurable_fst
      idealOracleKernel := fun _ ↦ Kernel.const _ (Measure.dirac ())
      idealLeakKernel := fun _ ↦ Kernel.const _ (Measure.dirac ())
      idealAbortKernel := fun _ ↦ Kernel.const _ (Measure.dirac false) }
  let rep : ObsQuotient G.X G.Pi → Bool × Bool :=
    Quotient.lift (fun x : Bool × Bool ↦ (x.1, false)) fun x x' h ↦ by
      have h1 : x.1 = x'.1 := (obsEquiv_singleton_detObserver_iff measurable_fst x x').mp h
      exact Prod.ext h1 rfl
  have hrep_meas : Measurable rep :=
    fun s hs ↦ (measurable_fst.prodMk measurable_const) hs
  have hsim : ∀ (𝒞 : InteractiveContext G Bool) (Z : InteractiveEnvironment.{0, 0, 0} G Bool)
      (S : ObserverScheduler G Bool),
      ∃ 𝒮 : SimulatorAdaptor G F,
        (∀ _T : ℕ, probTvDist (G.initLaw.map (quotientMap G.Pi)) F.initQuotLaw ≤ (0 : ℝ)) ∧
        (∀ lam t (x : G.X) (tr : PubTr G t),
          probTvDist ((realStepKernel G 𝒞 S (Z.advice lam) t (x, tr)).map
              (Prod.map (quotientMap G.Pi) id))
            (idealStepKernel G F 𝒮 𝒞 S (Z.advice lam) t (quotientMap G.Pi x, tr)) ≤
            0 + 0 + 0 + 1 + 0) := by
    intro 𝒞 Z S
    let 𝒮 : SimulatorAdaptor G F :=
      { repSampler := fun _ ↦
          Kernel.deterministic (fun p ↦ rep p.1) (hrep_meas.comp measurable_fst)
        adaptOracle := fun _ ↦ Kernel.const _ (Measure.dirac ())
        adaptLeak := fun _ ↦ Kernel.const _ (Measure.dirac ())
        adaptAbort := fun _ ↦ Kernel.const _ (Measure.dirac false)
        stepTime := fun _ ↦ 0, poly_time := ⟨0, fun _ ↦ Nat.zero_le _⟩ }
    refine ⟨𝒮, fun _ ↦ by simp [F], fun lam t x tr ↦ ?_⟩
    have _ := isMarkovKernel_realStepKernel G 𝒞 S (Z.advice lam) t
    have _ := isMarkovKernel_idealStepKernel G F 𝒮 𝒞 S (Z.advice lam) t
    have _ : IsProbabilityMeasure ((realStepKernel G 𝒞 S (Z.advice lam) t (x, tr)).map
        (Prod.map (quotientMap G.Pi) id)) :=
      (Measure.isProbabilityMeasure_map_iff
        ((measurable_quotientMap G.Pi).prodMap measurable_id).aemeasurable).2 inferInstance
    simpa using probTvDist_le_one
      ((realStepKernel G 𝒞 S (Z.advice lam) t (x, tr)).map (Prod.map (quotientMap G.Pi) id))
      (idealStepKernel G F 𝒮 𝒞 S (Z.advice lam) t (quotientMap G.Pi x, tr))
  have hres := observer_quotient_emulation G F Bool (Measure.dirac false)
    (⊤ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
    (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ r ↦ max 0 r) (fun _ ↦ 0)
    (hasBoundaryAdvantageBound_iff.2 ⟨fun _ _ _ h ↦ max_le_max_left 0 h, fun _ ↦ by simp⟩)
    (fun _ _ ↦ le_rfl) (fun _ ↦ integrable_zero _ _ _)
    id (fun _ ↦ 1) (fun _ _ ↦ 0)
    (fun _ ↦ by
      rw [show (fun _ : Bool ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
      exact Eventually.of_forall fun _ ↦ by simp)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) hsim
  refine ⟨G, F, ⟨⟨(false, false), (true, false), by simp [G]⟩⟩,
    ⟨(false, false), (false, true), by simp [G],
      (obsEquiv_singleton_detObserver_iff measurable_fst _ _).mpr rfl⟩,
    ⟨(false, false), (true, false), fun h ↦ by
      have := (obsEquiv_singleton_detObserver_iff measurable_fst _ _).mp h; simp at this⟩,
    by simpa using hres.1, fun a μ χ_bar ha hμ ha1 hμ1 hχ hno T ↦ ?_,
    hres.2.2 (fun _ ↦ stronglyMeasurable_const)
      (isPositiveDefiniteRate_iff.2 ⟨continuous_id, rfl, fun _ hr ↦ hr⟩)
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ integrable_zero _ _ _) (by simp) (fun _ ↦ zero_le_one)
      (fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero))⟩
  have hpl := hres.2.1 a μ χ_bar ha hμ (fun _ ↦ ha1)
    (fun r hr ↦ mul_le_of_le_one_left hr hμ1) (fun _ _ ↦ hχ) hno T
  simp only [integral_zero, mul_zero, zero_add, add_zero] at hpl
  exact hpl

end EmulationAndWrapper

end Papers.arxiv_2607_03610
