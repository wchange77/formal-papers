module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Francis Dixon, "Adaptive AI
   Delegation under Uncertainty: A Bayesian Governance Policy for Sequential Decision
   Authority", arXiv:2606.29406 (v1), https://arxiv.org/abs/2606.29406. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29406.Defs
public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MapComap

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Bayesian Sufficiency for Governance and Induced Markov Transition Kernel

Formalization of Theorem 2 and Appendix A.1 (`Filtering and
Sufficiency`) for Matthew Francis Dixon, *"Adaptive AI Delegation under Uncertainty: A Bayesian
Governance Policy for Sequential Decision Authority"* (`arXiv:2606.29406v1`).

## Main declarations

- `Papers.arxiv_2606_29406.sum_mul_sum_eq_sum_predictiveBelief`,
  `Papers.arxiv_2606_29406.ae_isProbDist_of_condExp_indicator`,
  `Papers.arxiv_2606_29406.bayesian_sufficiency_latent_finite`,
  `Papers.arxiv_2606_29406.condExp_latent_next_eq_of_belief_ae_eq`: finite-state latent
  predictive sufficiency `E[h(X_{t+1}) | ℱ_t] = ∑_i b_t(i) ∑_j P_{ij} h(j)` showing that history
  `ℱ_t` affects latent-state predictions solely through the posterior belief `b_t`.
- `Papers.arxiv_2606_29406.kernelExpectationOp`,
  `Papers.arxiv_2606_29406.bayesian_sufficiency_latent_kernel`: general measurable-space kernel
  formulation `E[h(X_{t+1}) | ℱ_t] = ∫ h(x') {∫ P(dx' | x) b_t(dx)}` (`appendix/a_proofs.tex:8-11`).
- `Papers.arxiv_2606_29406.predictiveLatentKernel`,
  `Papers.arxiv_2606_29406.isMarkovKernel_predictiveLatentKernel`,
  `Papers.arxiv_2606_29406.inducedGovernanceKernel`,
  `Papers.arxiv_2606_29406.isMarkovKernel_inducedGovernanceKernel`,
  `Papers.arxiv_2606_29406.integral_inducedGovernanceKernel`,
  `Papers.arxiv_2606_29406.recursiveGovernanceUpdate`,
  `Papers.arxiv_2606_29406.measurable_uncurry_recursiveGovernanceUpdate`: Markov transition
  kernel `Q(· | s^G, g)` on `GovernanceState X U Η` induced by prior predictive propagation,
  conditional observation/outcome kernel `κ_obs`, and recursive filtering + diagnostic updates.
- `Papers.arxiv_2606_29406.bayesian_sufficiency_for_governance`,
  `Papers.arxiv_2606_29406.bayesian_sufficiency_for_recursiveGovernanceUpdate`,
  `Papers.arxiv_2606_29406.exists_nondegenerate_bayesian_sufficiency_model`: full controlled
  Markov property of the recursively updated governance state `s_t^G` together with a concrete
  non-degenerate two-regime probability-space witness.

## Source correspondence

- `sections/08_structural_properties.tex:32-42` and
  `appendix/a_proofs.tex:7-13`: `bayesian_sufficiency_latent_finite`,
  `condExp_latent_next_eq_of_belief_ae_eq`, `bayesian_sufficiency_latent_kernel`,
  `predictiveLatentKernel`, `inducedGovernanceKernel`, `recursiveGovernanceUpdate`,
  `bayesian_sufficiency_for_governance`, `bayesian_sufficiency_for_recursiveGovernanceUpdate`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29406

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Finite-State Latent Predictive Sufficiency -/

section FiniteStateSufficiency

/-- Algebraic factorization relating the double transition sum `∑_i b(i) ∑_j P_{ij} h(j)` to the
prior predictive belief `Π = Pᵀ b` (`sections/08_structural_properties.tex:38-40`). -/
theorem sum_mul_sum_eq_sum_predictiveBelief {X : Type*} [Fintype X] (P : Matrix X X ℝ)
    (b h : X → ℝ) :
    (∑ i : X, b i * ∑ j : X, P i j * h j) = ∑ j : X, predictiveBelief P b j * h j := by
  calc
    (∑ i : X, b i * ∑ j : X, P i j * h j)
        = ∑ i : X, ∑ j : X, b i * (P i j * h j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ j : X, ∑ i : X, P i j * b i * h j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ j : X, predictiveBelief P b j * h j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [predictiveBelief_apply, Finset.sum_mul]

private lemma sum_indicator_singleton_eq {X : Type*} [Fintype X] (f : X → ℝ) (x : X) :
    (∑ i : X, f i * ({i} : Set X).indicator (fun _ ↦ (1 : ℝ)) x) = f x := by
  classical
  have hterm : ∀ i : X,
      f i * ({i} : Set X).indicator (fun _ ↦ (1 : ℝ)) x = if x = i then f i else 0 := by
    intro i
    by_cases h : x = i
    · simp [Set.indicator_of_mem, h]
    · simp [Set.indicator_of_notMem, h]
  simp_rw [hterm]
  simp

/-- Any posterior belief process `b` matching the `mℱ`-conditional probabilities of `X_curr` is
almost everywhere a valid discrete probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem ae_isProbDist_of_condExp_indicator {Ω X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {mℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hmℱ : mℱ ≤ mΩ) {X_curr : Ω → X}
    (hX_curr : Measurable X_curr) {b : Ω → X → ℝ}
    (hb : ∀ i : X,
      (fun ω ↦ b ω i) =ᵐ[μ] μ[(X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mℱ]) :
    ∀ᵐ ω ∂μ, IsProbDist (b ω) := by
  have hnonneg : ∀ᵐ ω ∂μ, ∀ i : X, 0 ≤ b ω i := by
    refine eventually_all.mpr fun i ↦ ?_
    have hind : (0 : Ω → ℝ) ≤ᵐ[μ] (X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) :=
      Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    filter_upwards [hb i, condExp_nonneg hind] with ω hω hce
    exact hω.symm ▸ hce
  have hsum_ind :
      (∑ i ∈ (Finset.univ : Finset X),
        (X_curr ⁻¹' {i}).indicator (fun _ : Ω ↦ (1 : ℝ))) = fun _ ↦ (1 : ℝ) := by
    ext ω
    rw [Finset.sum_apply]
    have hpre : ∀ i : X,
        (X_curr ⁻¹' {i}).indicator (fun _ : Ω ↦ (1 : ℝ)) ω =
          1 * ({i} : Set X).indicator (fun _ : X ↦ (1 : ℝ)) (X_curr ω) := fun i ↦ by
      rw [one_mul]; rfl
    simp_rw [hpre]
    exact sum_indicator_singleton_eq (fun _ : X ↦ (1 : ℝ)) (X_curr ω)
  have hint : ∀ i ∈ (Finset.univ : Finset X),
      Integrable ((X_curr ⁻¹' {i}).indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
    fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hX_curr (measurableSet_singleton i))
  have hsum_ce :
      (∑ i ∈ (Finset.univ : Finset X),
        μ[(X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mℱ]) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    refine (condExp_finsetSum hint mℱ).symm.trans ?_
    rw [hsum_ind, condExp_const hmℱ (1 : ℝ)]
  have hsum_b : (fun ω ↦ ∑ i : X, b ω i) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : X,
        b ω i = μ[(X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mℱ] ω :=
      eventually_all.mpr hb
    filter_upwards [hall, hsum_ce] with ω hω h1
    calc
      (∑ i : X, b ω i) =
          ∑ i : X, μ[(X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mℱ] ω :=
        Finset.sum_congr rfl fun i _ ↦ hω i
      _ = 1 := by simpa [Finset.sum_apply] using h1
  filter_upwards [hnonneg, hsum_b] with ω h1 h2
  exact isProbDist_iff.mpr ⟨h1, h2⟩

/-- **Theorem 2, Part 1 (Finite-state latent predictive sufficiency)**
(`sections/08_structural_properties.tex:37-41` and `appendix/a_proofs.tex:12`):
under a conditional Markov transition matrix `P` and posterior belief `b_t(i) = P(X_t = i | ℱ_t)`,
for every `h : X → ℝ` we have `E[h(X_{t+1}) | ℱ_t] = ∑_i b_t(i) ∑_j P_{ij} h(j)` almost everywhere,
which equals `∑_j (Pᵀ b_t)(j) h(j)`. -/
theorem bayesian_sufficiency_latent_finite {Ω X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {mℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hmℱ : mℱ ≤ mΩ) {X_curr X_next : Ω → X}
    (hX_curr : Measurable X_curr) (hX_next : Measurable X_next) {P : Matrix X X ℝ}
    (hMarkov : ∀ j : X,
      μ[(X_next ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) |
          mℱ ⊔ MeasurableSpace.comap X_curr inferInstance] =ᵐ[μ]
        fun ω ↦ P (X_curr ω) j)
    {b : Ω → X → ℝ}
    (hb : ∀ i : X,
      (fun ω ↦ b ω i) =ᵐ[μ] μ[(X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mℱ])
    (h : X → ℝ) :
    (μ[fun ω ↦ h (X_next ω) | mℱ] =ᵐ[μ] fun ω ↦ ∑ i : X, b ω i * ∑ j : X, P i j * h j) ∧
      ∀ ω, (∑ i : X, b ω i * ∑ j : X, P i j * h j) =
        ∑ j : X, predictiveBelief P (b ω) j * h j := by
  refine ⟨?_, fun ω ↦ sum_mul_sum_eq_sum_predictiveBelief P (b ω) h⟩
  have hm_aug : mℱ ⊔ MeasurableSpace.comap X_curr inferInstance ≤ mΩ :=
    sup_le hmℱ hX_curr.comap_le
  have hexp_next : (fun ω ↦ h (X_next ω)) =
      ∑ j ∈ (Finset.univ : Finset X),
        h j • (X_next ⁻¹' {j}).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
    ext ω
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (sum_indicator_singleton_eq h (X_next ω)).symm
  have hint_next : ∀ j ∈ (Finset.univ : Finset X),
      Integrable (h j • (X_next ⁻¹' {j}).indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
    fun j _ ↦ ((integrable_const (1 : ℝ)).indicator
      (hX_next (measurableSet_singleton j))).smul (h j)
  have hce_aug :
      μ[fun ω ↦ h (X_next ω) | mℱ ⊔ MeasurableSpace.comap X_curr inferInstance] =ᵐ[μ]
        fun ω ↦ ∑ j : X, P (X_curr ω) j * h j := by
    rw [hexp_next]
    refine (condExp_finsetSum hint_next (mℱ ⊔ MeasurableSpace.comap X_curr inferInstance)).trans ?_
    have hall : ∀ᵐ ω ∂μ, ∀ j : X,
        μ[h j • (X_next ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) |
            mℱ ⊔ MeasurableSpace.comap X_curr inferInstance] ω =
          P (X_curr ω) j * h j := by
      refine eventually_all.mpr fun j ↦ ?_
      filter_upwards [condExp_smul (h j)
          ((X_next ⁻¹' {j}).indicator (fun _ : Ω ↦ (1 : ℝ)))
          (mℱ ⊔ MeasurableSpace.comap X_curr inferInstance), hMarkov j] with ω hsm hm
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [hsm, hm, mul_comm]
    filter_upwards [hall] with ω hω
    simpa [Finset.sum_apply] using Finset.sum_congr rfl fun j _ ↦ hω j
  have hexp_curr : (fun ω ↦ ∑ j : X, P (X_curr ω) j * h j) =
      ∑ i ∈ (Finset.univ : Finset X),
        (∑ j : X, P i j * h j) • (X_curr ⁻¹' {i}).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
    ext ω
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (sum_indicator_singleton_eq (fun i ↦ ∑ j : X, P i j * h j) (X_curr ω)).symm
  have hint_curr : ∀ i ∈ (Finset.univ : Finset X),
      Integrable ((∑ j : X, P i j * h j) •
        (X_curr ⁻¹' {i}).indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
    fun i _ ↦ ((integrable_const (1 : ℝ)).indicator
      (hX_curr (measurableSet_singleton i))).smul _
  refine (condExp_condExp_of_le le_sup_left hm_aug).symm.trans ?_
  refine (condExp_congr_ae hce_aug).trans ?_
  rw [hexp_curr]
  refine (condExp_finsetSum hint_curr mℱ).trans ?_
  have hall_curr : ∀ᵐ ω ∂μ, ∀ i : X,
      μ[(∑ j : X, P i j * h j) • (X_curr ⁻¹' {i}).indicator (fun _ : Ω ↦ (1 : ℝ)) | mℱ] ω =
        b ω i * ∑ j : X, P i j * h j := by
    refine eventually_all.mpr fun i ↦ ?_
    filter_upwards [condExp_smul (∑ j : X, P i j * h j)
        ((X_curr ⁻¹' {i}).indicator (fun _ : Ω ↦ (1 : ℝ))) mℱ, hb i] with ω hsm hbi
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    rw [hsm, ← hbi, mul_comm]
  filter_upwards [hall_curr] with ω hω
  simpa [Finset.sum_apply] using Finset.sum_congr rfl fun i _ ↦ hω i

/-- Sufficiency corollary: any two sub-σ-algebras `mℱ₁, mℱ₂ ≤ mΩ` inducing the same posterior
belief `b₁ =ᵐ[μ] b₂` yield identical conditional expectations `E[h(X_{t+1}) | ℱ_k]` for every
test function `h : X → ℝ`. -/
theorem condExp_latent_next_eq_of_belief_ae_eq {Ω X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {mℱ₁ mℱ₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hmℱ₁ : mℱ₁ ≤ mΩ) (hmℱ₂ : mℱ₂ ≤ mΩ)
    {X_curr X_next : Ω → X} (hX_curr : Measurable X_curr) (hX_next : Measurable X_next)
    {P : Matrix X X ℝ}
    (hMarkov₁ : ∀ j : X,
      μ[(X_next ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) |
          mℱ₁ ⊔ MeasurableSpace.comap X_curr inferInstance] =ᵐ[μ]
        fun ω ↦ P (X_curr ω) j)
    (hMarkov₂ : ∀ j : X,
      μ[(X_next ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) |
          mℱ₂ ⊔ MeasurableSpace.comap X_curr inferInstance] =ᵐ[μ]
        fun ω ↦ P (X_curr ω) j)
    {b₁ b₂ : Ω → X → ℝ}
    (hb₁ : ∀ i : X,
      (fun ω ↦ b₁ ω i) =ᵐ[μ] μ[(X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mℱ₁])
    (hb₂ : ∀ i : X,
      (fun ω ↦ b₂ ω i) =ᵐ[μ] μ[(X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mℱ₂])
    (hb_eq : b₁ =ᵐ[μ] b₂) (h : X → ℝ) :
    μ[fun ω ↦ h (X_next ω) | mℱ₁] =ᵐ[μ] μ[fun ω ↦ h (X_next ω) | mℱ₂] := by
  let _ : Fintype X := Fintype.ofFinite X
  have h1 := (bayesian_sufficiency_latent_finite μ hmℱ₁ hX_curr hX_next hMarkov₁ hb₁ h).1
  have h2 := (bayesian_sufficiency_latent_finite μ hmℱ₂ hX_curr hX_next hMarkov₂ hb₂ h).1
  refine h1.trans (EventuallyEq.trans ?_ h2.symm)
  filter_upwards [hb_eq] with ω hω
  rw [hω]

end FiniteStateSufficiency

/-! ### 2. General Measurable-Space Kernel Predictive Sufficiency (`appendix/a_proofs.tex:8-11`) -/

section KernelSufficiency

/-- Markov-kernel expectation operator sending `h : BoundedBorelMap Y ℝ` to the bounded Borel map
`x ↦ ∫ y, h y ∂(P x)`. -/
def kernelExpectationOp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel X Y) [IsMarkovKernel P] (h : BoundedBorelMap Y ℝ) : BoundedBorelMap X ℝ :=
  BoundedBorelMap.ofFunction (fun x ↦ ∫ y, h y ∂(P x))
    (h.measurable.stronglyMeasurable.integral_kernel (κ := P)).measurable
    ⟨‖h‖, norm_nonneg h, fun x ↦
      calc
        ‖∫ y, h y ∂(P x)‖ ≤ ∫ y, ‖h y‖ ∂(P x) := norm_integral_le_integral_norm _
        _ ≤ ∫ _y, ‖h‖ ∂(P x) :=
          integral_mono (h.integrable (P x)).norm (integrable_const ‖h‖) h.norm_coe_le_norm
        _ = ‖h‖ := by simp⟩

@[simp]
lemma kernelExpectationOp_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel X Y) [IsMarkovKernel P] (h : BoundedBorelMap Y ℝ) (x : X) :
    kernelExpectationOp P h x = ∫ y, h y ∂(P x) := by
  simp [kernelExpectationOp]

/-- **Appendix A.1 (General measurable-space kernel predictive sufficiency)**
(`appendix/a_proofs.tex:8-11`):
for a general measurable latent space `X`, Markov transition kernel `P`, and regular conditional
posterior kernel `b`, every bounded measurable `h : BoundedBorelMap X ℝ` satisfies
`E[h(X_{t+1}) | ℱ_t] = ∫ (∫ h(x') P(dx' | x)) b_t(dx) = ∫ h(x') ((P ∘ₖ b_t) ω)(dx')`. -/
theorem bayesian_sufficiency_latent_kernel {Ω X : Type*} [MeasurableSpace X]
    {mℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hmℱ : mℱ ≤ mΩ) {X_curr X_next : Ω → X}
    (hX_curr : Measurable X_curr) (P : Kernel X X) [IsMarkovKernel P]
    (b : Kernel Ω X) [IsMarkovKernel b]
    (hMarkov : ∀ f : BoundedBorelMap X ℝ,
      μ[fun ω ↦ f (X_next ω) | mℱ ⊔ MeasurableSpace.comap X_curr inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ x', f x' ∂(P (X_curr ω)))
    (hb : ∀ ψ : BoundedBorelMap X ℝ,
      μ[fun ω ↦ ψ (X_curr ω) | mℱ] =ᵐ[μ] fun ω ↦ ∫ x, ψ x ∂(b ω))
    (h : BoundedBorelMap X ℝ) :
    (μ[fun ω ↦ h (X_next ω) | mℱ] =ᵐ[μ] fun ω ↦ ∫ x, (∫ x', h x' ∂(P x)) ∂(b ω)) ∧
      ∀ ω, (∫ x, (∫ x', h x' ∂(P x)) ∂(b ω)) = ∫ x', h x' ∂((P ∘ₖ b) ω) := by
  have hm_aug : mℱ ⊔ MeasurableSpace.comap X_curr inferInstance ≤ mΩ :=
    sup_le hmℱ hX_curr.comap_le
  refine ⟨?_, fun ω ↦ (Kernel.integral_comp (h.integrable ((P ∘ₖ b) ω))).symm⟩
  refine (condExp_condExp_of_le le_sup_left hm_aug).symm.trans ?_
  refine (condExp_congr_ae (hMarkov h)).trans ?_
  simpa [kernelExpectationOp_apply] using hb (kernelExpectationOp P h)

end KernelSufficiency

/-! ### 3. Induced Governance Transition Kernel and Recursive State Update -/

section InducedGovernanceKernel

private lemma measurableSet_isProbDist {X : Type*} [Fintype X] :
    MeasurableSet {b : X → ℝ | IsProbDist b} := by
  have h1 : MeasurableSet {b : X → ℝ | ∀ x : X, 0 ≤ b x} := by
    have heq : {b : X → ℝ | ∀ x : X, 0 ≤ b x} = ⋂ x : X, (fun b : X → ℝ ↦ b x) ⁻¹' Set.Ici 0 := by
      ext b; simp
    rw [heq]
    exact MeasurableSet.iInter fun x ↦ (measurable_pi_apply x) measurableSet_Ici
  have h2 : MeasurableSet {b : X → ℝ | (∑ x : X, b x) = 1} := by
    have hsum : Measurable (fun b : X → ℝ ↦ ∑ x : X, b x) :=
      Finset.measurable_sum Finset.univ fun x _ ↦ measurable_pi_apply x
    exact hsum (measurableSet_singleton (1 : ℝ))
  have heq : {b : X → ℝ | IsProbDist b} =
      {b : X → ℝ | ∀ x : X, 0 ≤ b x} ∩ {b : X → ℝ | (∑ x : X, b x) = 1} := by
    ext b; simp [isProbDist_iff]
  rw [heq]
  exact h1.inter h2

private def validBelief {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (b : X → ℝ) : X → ℝ := by
  classical
  exact if IsProbDist b then b else Pi.single (Classical.arbitrary X) 1

private lemma measurable_validBelief {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] :
    Measurable (validBelief (X := X)) := by
  classical
  change Measurable (fun b : X → ℝ ↦
    if IsProbDist b then b else Pi.single (Classical.arbitrary X) 1)
  exact Measurable.ite measurableSet_isProbDist measurable_id measurable_const

private lemma validBelief_of_isProbDist {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {b : X → ℝ} (hb : IsProbDist b) : validBelief b = b := by
  classical
  unfold validBelief
  split_ifs
  rfl

private lemma isProbDist_validBelief {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (b : X → ℝ) : IsProbDist (validBelief b) := by
  classical
  unfold validBelief
  split_ifs with hb
  · exact hb
  · exact isProbDist_pi_single (Classical.arbitrary X)

private lemma measurable_predictiveBelief_apply {X : Type*} [Fintype X] (P : Matrix X X ℝ)
    (j : X) : Measurable (fun b : X → ℝ ↦ predictiveBelief P b j) := by
  simp only [predictiveBelief_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (measurable_pi_apply i)

private def predictiveAtomKernel {X U Η : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] (P : Matrix X X ℝ) (j : X) :
    Kernel (GovernanceState X U Η) X where
  toFun s := ENNReal.ofReal (predictiveBelief P (validBelief s.belief) j) • Measure.dirac j
  measurable' :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_predictiveBelief_apply P j).comp
        (measurable_validBelief.comp GovernanceState.measurable_belief))).smul_measure
      (Measure.dirac j)

private instance isFiniteKernel_predictiveAtomKernel {X U Η : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] (P : Matrix X X ℝ) (j : X) :
    IsFiniteKernel (predictiveAtomKernel (U := U) (Η := Η) P j) := by
  refine ⟨⟨ENNReal.ofReal (∑ i : X, |P i j|), ENNReal.ofReal_lt_top, fun s ↦ ?_⟩⟩
  have hb := isProbDist_validBelief s.belief
  have hle : predictiveBelief P (validBelief s.belief) j ≤ ∑ i : X, |P i j| := by
    rw [predictiveBelief_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      P i j * validBelief s.belief i
          ≤ |P i j| * validBelief s.belief i :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hb.nonneg i)
      _ ≤ |P i j| * 1 := mul_le_mul_of_nonneg_left (hb.le_one i) (abs_nonneg _)
      _ = |P i j| := mul_one _
  simp only [predictiveAtomKernel, Kernel.coe_mk, smul_apply,
    Measure.dirac_apply' j MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact ENNReal.ofReal_le_ofReal hle

/-- Belief-to-latent predictive transition kernel mapping a governance state `s^G` to the discrete
predictive distribution `Π = Pᵀ b` on `X` (using a simplex-preserving fallback outside
`{s | IsProbDist s.belief}`). -/
def predictiveLatentKernel {X U Η : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] (P : Matrix X X ℝ) :
    Kernel (GovernanceState X U Η) X :=
  ∑ j : X, predictiveAtomKernel P j

instance isFiniteKernel_predictiveLatentKernel {X U Η : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] (P : Matrix X X ℝ) :
    IsFiniteKernel (predictiveLatentKernel (U := U) (Η := Η) P) := by
  classical
  unfold predictiveLatentKernel
  induction (Finset.univ : Finset X) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    infer_instance
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact IsFiniteKernel.add _ _

/-- When `P` is row-stochastic, `predictiveLatentKernel P` is a Markov kernel. -/
theorem isMarkovKernel_predictiveLatentKernel {X U Η : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) :
    IsMarkovKernel (predictiveLatentKernel (U := U) (Η := Η) P) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  rw [predictiveLatentKernel, Kernel.finsetSum_apply']
  have hprob : IsProbDist (predictiveBelief P (validBelief s.belief)) :=
    isProbDist_predictiveBelief hP (isProbDist_validBelief s.belief)
  have hsum :
      (∑ j : X, predictiveAtomKernel P j s Set.univ) =
        ∑ j : X, ENNReal.ofReal (predictiveBelief P (validBelief s.belief) j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [predictiveAtomKernel]
  rw [hsum, hprob.sum_ofReal]

/-- Integrating any `φ : X → ℝ` against `predictiveLatentKernel P s` at a state `s` with valid
posterior belief `IsProbDist s.belief` yields `∑_j (Pᵀ b)(j) φ(j)`. -/
theorem integral_predictiveLatentKernel {X U Η : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) {s : GovernanceState X U Η}
    (hb : IsProbDist s.belief) (φ : X → ℝ) :
    ∫ j, φ j ∂(predictiveLatentKernel P s) = ∑ j : X, predictiveBelief P s.belief j * φ j := by
  have _ : IsMarkovKernel (predictiveLatentKernel (U := U) (Η := Η) P) :=
    isMarkovKernel_predictiveLatentKernel hP
  rw [integral_fintype Integrable.of_finite]
  have hpred : IsProbDist (predictiveBelief P s.belief) := isProbDist_predictiveBelief hP hb
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmass : predictiveLatentKernel P s {k} =
      ENNReal.ofReal (predictiveBelief P s.belief k) := by
    rw [predictiveLatentKernel, Kernel.finsetSum_apply']
    have hterm : ∀ j : X, predictiveAtomKernel P j s {k} =
        if j = k then ENNReal.ofReal (predictiveBelief P s.belief j) else 0 := by
      intro j
      simp only [predictiveAtomKernel, Kernel.coe_mk, smul_apply,
        Measure.dirac_apply' j (measurableSet_singleton k), validBelief_of_isProbDist hb,
        smul_eq_mul]
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    simp_rw [hterm]
    simp
  rw [Measure.real, hmass, ENNReal.toReal_ofReal (hpred.nonneg k), smul_eq_mul]

/-- **Induced governance Markov transition kernel** `Q(· | s^G, g)`
(`sections/08_structural_properties.tex:10` and `32-41`): starting from `s^G`, propagates `b_t`
through `predictiveLatentKernel P` to draw `X_{t+1}`, draws the observation/outcome record `W_{t+1}`
from `κ_obs g (X_{t+1}, s^G)`, and pushes forward along the recursive governance-state update
`Φ g s^G`. -/
def inducedGovernanceKernel {G X U Η W : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] [MeasurableSpace W]
    (P : Matrix X X ℝ) (κ_obs : G → Kernel (X × GovernanceState X U Η) W)
    (Φ : G → GovernanceState X U Η → W → GovernanceState X U Η) (g : G) :
    Kernel (GovernanceState X U Η) (GovernanceState X U Η) :=
  let κW := (predictiveLatentKernel P ⊗ₖ (κ_obs g).swapLeft).snd
  (Kernel.id ⊗ₖ κW.prodMkLeft (GovernanceState X U Η)).map (Function.uncurry (Φ g))

lemma inducedGovernanceKernel_def {G X U Η W : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] [MeasurableSpace W]
    (P : Matrix X X ℝ) (κ_obs : G → Kernel (X × GovernanceState X U Η) W)
    (Φ : G → GovernanceState X U Η → W → GovernanceState X U Η) (g : G) :
    inducedGovernanceKernel P κ_obs Φ g =
      (Kernel.id ⊗ₖ
        ((predictiveLatentKernel P ⊗ₖ (κ_obs g).swapLeft).snd).prodMkLeft
          (GovernanceState X U Η)).map (Function.uncurry (Φ g)) := by
  rfl

/-- Whenever `P` is row-stochastic, `κ_obs g` is a Markov kernel, and `Φ g` is jointly measurable,
`inducedGovernanceKernel P κ_obs Φ g` is a Markov kernel (`ProbabilityTheory.IsMarkovKernel`). -/
theorem isMarkovKernel_inducedGovernanceKernel {G X U Η W : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] [MeasurableSpace W]
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (κ_obs : G → Kernel (X × GovernanceState X U Η) W) [∀ g, IsMarkovKernel (κ_obs g)]
    {Φ : G → GovernanceState X U Η → W → GovernanceState X U Η}
    (hΦ : ∀ g, Measurable (Function.uncurry (Φ g))) (g : G) :
    IsMarkovKernel (inducedGovernanceKernel P κ_obs Φ g) := by
  have _ : IsMarkovKernel (predictiveLatentKernel (U := U) (Η := Η) P) :=
    isMarkovKernel_predictiveLatentKernel hP
  exact Kernel.IsMarkovKernel.map _ (hΦ g)

/-- Explicit expectation formula for any bounded Borel function `f` under
`inducedGovernanceKernel P κ_obs Φ g s` when `IsProbDist s.belief`. -/
theorem integral_inducedGovernanceKernel {G X U Η W : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] [MeasurableSpace W]
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (κ_obs : G → Kernel (X × GovernanceState X U Η) W) [∀ g, IsMarkovKernel (κ_obs g)]
    {Φ : G → GovernanceState X U Η → W → GovernanceState X U Η} {g : G}
    (hΦg : Measurable (Function.uncurry (Φ g))) {s : GovernanceState X U Η}
    (hb : IsProbDist s.belief) (f : BoundedBorelMap (GovernanceState X U Η) ℝ) :
    ∫ s', f s' ∂(inducedGovernanceKernel P κ_obs Φ g s) =
      ∑ j : X, predictiveBelief P s.belief j * ∫ w, f (Φ g s w) ∂(κ_obs g (j, s)) := by
  have _ : IsMarkovKernel (predictiveLatentKernel (U := U) (Η := Η) P) :=
    isMarkovKernel_predictiveLatentKernel hP
  set κX : Kernel (GovernanceState X U Η) X := predictiveLatentKernel P
  set κXW : Kernel (GovernanceState X U Η) (X × W) := κX ⊗ₖ (κ_obs g).swapLeft
  set κW : Kernel (GovernanceState X U Η) W := κXW.snd
  set κSW : Kernel (GovernanceState X U Η) (GovernanceState X U Η × W) :=
    Kernel.id ⊗ₖ κW.prodMkLeft (GovernanceState X U Η)
  have hFG_meas : Measurable (fun p : GovernanceState X U Η × W ↦ f (Φ g p.1 p.2)) :=
    f.measurable.comp hΦg
  have hFG_bdd : ∀ p : GovernanceState X U Η × W, ‖f (Φ g p.1 p.2)‖ ≤ ‖f‖ :=
    fun p ↦ f.norm_coe_le_norm _
  have hFG_int : Integrable (fun p : GovernanceState X U Η × W ↦ f (Φ g p.1 p.2)) (κSW s) :=
    .of_bound hFG_meas.aestronglyMeasurable ‖f‖ (.of_forall hFG_bdd)
  rw [inducedGovernanceKernel_def, Kernel.map_apply _ hΦg s,
    integral_map hΦg.aemeasurable f.measurable.aestronglyMeasurable]
  change ∫ p, f (Φ g p.1 p.2) ∂(κSW s) = _
  rw [integral_compProd hFG_int]
  simp only [Kernel.prodMkLeft_apply, Kernel.id_apply]
  have hinner_meas : StronglyMeasurable (fun x : GovernanceState X U Η ↦
      ∫ y, f (Φ g x y) ∂(κW x)) :=
    hFG_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := κW)
  rw [integral_dirac' _ s hinner_meas]
  have hs_meas : Measurable (fun w : W ↦ f (Φ g s w)) :=
    hFG_meas.comp (measurable_const.prodMk measurable_id)
  rw [show κW s = (κXW s).map Prod.snd from Kernel.snd_apply κXW s,
    integral_map measurable_snd.aemeasurable hs_meas.aestronglyMeasurable]
  have hXW_int : Integrable (fun xw : X × W ↦ f (Φ g s xw.2)) (κXW s) :=
    .of_bound (hs_meas.comp measurable_snd).aestronglyMeasurable ‖f‖
      (.of_forall fun _ ↦ f.norm_coe_le_norm _)
  rw [integral_compProd hXW_int]
  simp only [Kernel.swapLeft_apply, Prod.swap_prod_mk]
  exact integral_predictiveLatentKernel hP hb (fun j ↦ ∫ w, f (Φ g s w) ∂(κ_obs g (j, s)))

/-- Concrete recursive governance-state update map (`sections/08_structural_properties.tex:33-35`)
updating `b_{t+1}` via `bayesFilterStep P q_{t+1} b_t` (with predictive fallback when marginal
likelihood `bayesNorm ≤ 0`), `(u_{t+1}^{AI}, c_{t+1})` from `aiInfer L O_{t+1}`, and diagnostics
`(BaR_{t+1}, τ_{t+1}, η_{t+1})` recursively from `(b_t, u_t^{AI}, u_t^{Ref}, c_t)` and realized
outcomes `(O_{t+1}, u_{t+1}^{Ref}, Y_{t+1})`. -/
def recursiveGovernanceUpdate {G X U Η O Y : Type*} [Fintype X]
    (P : Matrix X X ℝ) (L : O → AIOutput X U)
    (barUpdate : (X → ℝ) → GovernanceState X U Η → Y → ℝ)
    (tauUpdate : G → GovernanceState X U Η → AIOutput X U → U → Y → ℝ)
    (etaUpdate : G → GovernanceState X U Η → AIOutput X U → U → Y → Η)
    (g : G) (s : GovernanceState X U Η) (w : O × U × Y) : GovernanceState X U Η := by
  classical
  let out := aiInfer L w.1
  let pi := predictiveBelief P s.belief
  let bNext := if 0 < bayesNorm out.evidence pi then bayesUpdate out.evidence pi else pi
  exact
    { belief := bNext
      uAI := out.recommendation
      uRef := w.2.1
      bar := barUpdate bNext s w.2.2
      confidence := out.confidence
      reliability := tauUpdate g s out w.2.1 w.2.2
      eta := etaUpdate g s out w.2.1 w.2.2 }

/-- Joint measurability of `recursiveGovernanceUpdate` whenever the AI output components and
recursive diagnostic maps `(barUpdate, tauUpdate, etaUpdate)` are measurable. -/
theorem measurable_uncurry_recursiveGovernanceUpdate {G X U Η O Y : Type*} [Fintype X]
    [MeasurableSpace U] [MeasurableSpace Η] [MeasurableSpace O] [MeasurableSpace Y]
    (P : Matrix X X ℝ) {L : O → AIOutput X U}
    (hL_ev : Measurable (fun o : O ↦ (aiInfer L o).evidence))
    (hL_rec : Measurable (fun o : O ↦ (aiInfer L o).recommendation))
    (hL_conf : Measurable (fun o : O ↦ (aiInfer L o).confidence))
    {barUpdate : (X → ℝ) → GovernanceState X U Η → Y → ℝ}
    (hbar : Measurable (fun p : (X → ℝ) × GovernanceState X U Η × Y ↦
      barUpdate p.1 p.2.1 p.2.2))
    {tauUpdate : G → GovernanceState X U Η → AIOutput X U → U → Y → ℝ}
    (htau : ∀ g, Measurable (fun p : GovernanceState X U Η × (O × U × Y) ↦
      tauUpdate g p.1 (aiInfer L p.2.1) p.2.2.1 p.2.2.2))
    {etaUpdate : G → GovernanceState X U Η → AIOutput X U → U → Y → Η}
    (heta : ∀ g, Measurable (fun p : GovernanceState X U Η × (O × U × Y) ↦
      etaUpdate g p.1 (aiInfer L p.2.1) p.2.2.1 p.2.2.2))
    (g : G) :
    Measurable (Function.uncurry
      (recursiveGovernanceUpdate P L barUpdate tauUpdate etaUpdate g)) := by
  classical
  let W := O × U × Y
  have hq : Measurable (fun p : GovernanceState X U Η × W ↦ (aiInfer L p.2.1).evidence) :=
    hL_ev.comp (measurable_fst.comp measurable_snd)
  have hpi : Measurable (fun p : GovernanceState X U Η × W ↦ predictiveBelief P p.1.belief) :=
    measurable_pi_iff.mpr fun j ↦
      (measurable_predictiveBelief_apply P j).comp
        (GovernanceState.measurable_belief.comp measurable_fst)
  have hnorm : Measurable (fun p : GovernanceState X U Η × W ↦
      bayesNorm (aiInfer L p.2.1).evidence (predictiveBelief P p.1.belief)) := by
    simp only [bayesNorm_def]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp hq).mul ((measurable_pi_apply j).comp hpi)
  have hupd : Measurable (fun p : GovernanceState X U Η × W ↦
      bayesUpdate (aiInfer L p.2.1).evidence (predictiveBelief P p.1.belief)) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [bayesUpdate_apply]
    exact (((measurable_pi_apply i).comp hq).mul ((measurable_pi_apply i).comp hpi)).div hnorm
  have hbNext : Measurable (fun p : GovernanceState X U Η × W ↦
      if 0 < bayesNorm (aiInfer L p.2.1).evidence (predictiveBelief P p.1.belief) then
        bayesUpdate (aiInfer L p.2.1).evidence (predictiveBelief P p.1.belief)
      else predictiveBelief P p.1.belief) :=
    Measurable.ite (hnorm measurableSet_Ioi) hupd hpi
  change Measurable (fun p : GovernanceState X U Η × W ↦
    GovernanceState.mk
      (if 0 < bayesNorm (aiInfer L p.2.1).evidence (predictiveBelief P p.1.belief) then
        bayesUpdate (aiInfer L p.2.1).evidence (predictiveBelief P p.1.belief)
      else predictiveBelief P p.1.belief)
      (aiInfer L p.2.1).recommendation p.2.2.1
      (barUpdate
        (if 0 < bayesNorm (aiInfer L p.2.1).evidence (predictiveBelief P p.1.belief) then
          bayesUpdate (aiInfer L p.2.1).evidence (predictiveBelief P p.1.belief)
        else predictiveBelief P p.1.belief) p.1 p.2.2.2)
      (aiInfer L p.2.1).confidence
      (tauUpdate g p.1 (aiInfer L p.2.1) p.2.2.1 p.2.2.2)
      (etaUpdate g p.1 (aiInfer L p.2.1) p.2.2.1 p.2.2.2))
  exact GovernanceState.measurable_mk hbNext
    (hL_rec.comp (measurable_fst.comp measurable_snd))
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (hbar.comp (hbNext.prodMk (measurable_fst.prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    (hL_conf.comp (measurable_fst.comp measurable_snd))
    (htau g) (heta g)

end InducedGovernanceKernel

/-! ### 4. Controlled Markov Sufficiency for Governance -/

section ControlledMarkovGovernance

private lemma stronglyMeasurable_integral_kernel_comp {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] {Y : Ω → β} (hY : Measurable Y)
    (κ : Kernel Ω γ) [IsMarkovKernel κ] (F : BoundedBorelMap (β × γ) ℝ) :
    StronglyMeasurable (fun ω ↦ ∫ w, F (Y ω, w) ∂(κ ω)) := by
  have hunc : StronglyMeasurable (Function.uncurry fun ω w ↦ F (Y ω, w)) :=
    (F.measurable.comp ((hY.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  exact hunc.integral_kernel_prod_right

private def stepObsKernel {Ω X U Η G W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Η]
    [Countable G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [MeasurableSpace W]
    (κ_obs : G → Kernel (X × GovernanceState X U Η) W)
    {g_curr : Ω → G} (hg : Measurable g_curr)
    {X_next : Ω → X} (hX : Measurable X_next)
    {s_curr : Ω → GovernanceState X U Η} (hs : Measurable s_curr) :
    Kernel Ω W where
  toFun ω := κ_obs (g_curr ω) (X_next ω, s_curr ω)
  measurable' := by
    let F_obs : G × (X × GovernanceState X U Η) → Measure W := fun p ↦ κ_obs p.1 p.2
    have hF_obs : Measurable F_obs :=
      measurable_from_prod_countable_right fun g ↦ (κ_obs g).measurable
    exact hF_obs.comp (hg.prodMk (hX.prodMk hs))

@[simp]
private lemma stepObsKernel_apply {Ω X U Η G W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Η]
    [Countable G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [MeasurableSpace W]
    (κ_obs : G → Kernel (X × GovernanceState X U Η) W)
    {g_curr : Ω → G} (hg : Measurable g_curr)
    {X_next : Ω → X} (hX : Measurable X_next)
    {s_curr : Ω → GovernanceState X U Η} (hs : Measurable s_curr) (ω : Ω) :
    stepObsKernel κ_obs hg hX hs ω = κ_obs (g_curr ω) (X_next ω, s_curr ω) := rfl

private lemma condExp_prod_of_condExp_kernel {Ω β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) {Y : Ω → β} (hY : Measurable[m] Y)
    {W : Ω → γ} (hW : Measurable W) (κ : @Kernel Ω γ m _) [IsMarkovKernel κ]
    (hW_law : ∀ φ : BoundedBorelMap γ ℝ,
      μ[fun ω ↦ φ (W ω) | m] =ᵐ[μ] fun ω ↦ ∫ w, φ w ∂(κ ω))
    (F : BoundedBorelMap (β × γ) ℝ) :
    μ[fun ω ↦ F (Y ω, W ω) | m] =ᵐ[μ] fun ω ↦ ∫ w, F (Y ω, w) ∂(κ ω) := by
  have hY_mΩ : Measurable Y := hY.mono hm le_rfl
  have hp_meas : Measurable (fun p : Ω × γ ↦ (Y p.1, p.2)) :=
    (hY_mΩ.comp measurable_fst).prodMk measurable_snd
  let κ_mΩ : Kernel Ω γ := Kernel.comap (mα := m) (mγ := mΩ) κ id hm
  have _ : IsMarkovKernel κ_mΩ := Kernel.IsMarkovKernel.comap (mα := m) (mγ := mΩ) κ hm
  have hRHS_sm : StronglyMeasurable[m] (fun ω ↦ ∫ w, F (Y ω, w) ∂(κ ω)) :=
    @stronglyMeasurable_integral_kernel_comp Ω β γ m _ _ Y hY κ _ F
  have hRHS_int : Integrable (fun ω ↦ ∫ w, F (Y ω, w) ∂(κ ω)) μ := by
    refine .of_bound (hRHS_sm.mono hm).aestronglyMeasurable ‖F‖ (.of_forall fun ω ↦ ?_)
    have hint_w : Integrable (fun w ↦ F (Y ω, w)) (κ ω) :=
      .of_bound (F.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ‖F‖ (.of_forall fun _ ↦ F.norm_coe_le_norm _)
    calc
      ‖∫ w, F (Y ω, w) ∂(κ ω)‖ ≤ ∫ w, ‖F (Y ω, w)‖ ∂(κ ω) := norm_integral_le_integral_norm _
      _ ≤ ∫ _w, ‖F‖ ∂(κ ω) :=
        integral_mono hint_w.norm (integrable_const ‖F‖) (fun _ ↦ F.norm_coe_le_norm _)
      _ = ‖F‖ := by simp
  have hLHS_int : Integrable (fun ω ↦ F (Y ω, W ω)) μ :=
    .of_bound (F.measurable.comp (hY_mΩ.prodMk hW)).aestronglyMeasurable ‖F‖
      (.of_forall fun _ ↦ F.norm_coe_le_norm _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hLHS_int
    (fun _ _ _ ↦ hRHS_int.integrableOn) ?_ hRHS_sm.aestronglyMeasurable).symm
  intro S hS _
  let ν₁ : Measure (β × γ) := (μ.restrict S).map (fun ω ↦ (Y ω, W ω))
  let ν₂ : Measure (β × γ) :=
    ((μ.restrict S) ⊗ₘ κ_mΩ).map (fun p : Ω × γ ↦ (Y p.1, p.2))
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
    have hSA_m : MeasurableSet[m] (S ∩ Y ⁻¹' A) := hS.inter (hY hA)
    have hSA_mΩ : MeasurableSet (S ∩ Y ⁻¹' A) := hm _ hSA_m
    have hpre₁ : (fun ω ↦ (Y ω, W ω)) ⁻¹' (A ×ˢ B) = Y ⁻¹' A ∩ W ⁻¹' B := rfl
    have hpre₂ : (fun p : Ω × γ ↦ (Y p.1, p.2)) ⁻¹' (A ×ˢ B) = (Y ⁻¹' A) ×ˢ B := rfl
    have hν₁_val : ν₁ (A ×ˢ B) = μ (W ⁻¹' B ∩ (S ∩ Y ⁻¹' A)) := by
      rw [Measure.map_apply (hY_mΩ.prodMk hW) (hA.prod hB), hpre₁,
        Measure.restrict_apply ((hY_mΩ hA).inter (hW hB))]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff]
      tauto
    have hν₂_val : ν₂ (A ×ˢ B) = ∫⁻ ω in S ∩ Y ⁻¹' A, κ ω B ∂μ := by
      rw [Measure.map_apply hp_meas (hA.prod hB), hpre₂,
        Measure.compProd_apply_prod (hY_mΩ hA) hB, Measure.restrict_restrict (hY_mΩ hA),
        Set.inter_comm]
      rfl
    let φB : BoundedBorelMap γ ℝ :=
      BoundedBorelMap.ofFunction (B.indicator fun _ ↦ (1 : ℝ))
        (measurable_const.indicator hB)
        ⟨1, zero_le_one, fun w ↦ by
          by_cases hw : w ∈ B <;> simp [hw]⟩
    have hφB_coe : (⇑φB : γ → ℝ) = B.indicator (fun _ ↦ (1 : ℝ)) := by
      ext w; simp [φB]
    have hreal₁ : (ν₁ (A ×ˢ B)).toReal = ∫ ω in S ∩ Y ⁻¹' A, φB (W ω) ∂μ := by
      have hind_eq : (fun ω ↦ φB (W ω)) = (W ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hw : W ω ∈ B <;> simp [hφB_coe, hw]
      rw [hind_eq, integral_indicator_const (1 : ℝ) (hW hB), smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply (hW hB), ← hν₁_val]
    have hreal₂ : (ν₂ (A ×ˢ B)).toReal =
        ∫ ω in S ∩ Y ⁻¹' A, (∫ w, φB w ∂(κ ω)) ∂μ := by
      have hκ_int : ∀ ω, ∫ w, φB w ∂(κ ω) = (κ ω B).toReal := by
        intro ω
        rw [hφB_coe, integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one, Measure.real]
      simp_rw [hκ_int]
      have hmeas_B : Measurable (fun ω ↦ κ ω B) := κ_mΩ.measurable_coe hB
      rw [hν₂_val, ← integral_toReal hmeas_B.aemeasurable
        (Eventually.of_forall fun ω ↦ measure_lt_top (κ ω) B)]
    have hφB_int : Integrable (fun ω ↦ φB (W ω)) μ :=
      .of_bound (φB.measurable.comp hW).aestronglyMeasurable ‖φB‖
        (.of_forall fun _ ↦ φB.norm_coe_le_norm _)
    have hset_eq : ∫ ω in S ∩ Y ⁻¹' A, (∫ w, φB w ∂(κ ω)) ∂μ =
        ∫ ω in S ∩ Y ⁻¹' A, φB (W ω) ∂μ := by
      have hcongr := setIntegral_congr_ae hSA_mΩ
        ((hW_law φB).symm.mono fun _ hω _ ↦ hω)
      rw [hcongr, setIntegral_condExp hm hφB_int hSA_m]
    have htoReal : (ν₁ (A ×ˢ B)).toReal = (ν₂ (A ×ˢ B)).toReal := by
      rw [hreal₁, hreal₂, hset_eq]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁ _) (measure_ne_top ν₂ _)).mp htoReal
  have hint_ν₁ : ∫ z, F z ∂ν₁ = ∫ ω in S, F (Y ω, W ω) ∂μ :=
    integral_map (hY_mΩ.prodMk hW).aemeasurable F.measurable.aestronglyMeasurable
  have hint_ν₂ : ∫ z, F z ∂ν₂ = ∫ ω in S, (∫ w, F (Y ω, w) ∂(κ ω)) ∂μ := by
    rw [integral_map hp_meas.aemeasurable F.measurable.aestronglyMeasurable]
    have hcomp_int : Integrable (fun p : Ω × γ ↦ F (Y p.1, p.2)) ((μ.restrict S) ⊗ₘ κ_mΩ) :=
      .of_bound (F.measurable.comp hp_meas).aestronglyMeasurable ‖F‖
        (.of_forall fun _ ↦ F.norm_coe_le_norm _)
    rw [Measure.integral_compProd hcomp_int]
    rfl
  rw [← hint_ν₂, ← hν_eq, hint_ν₁]

/-- **Theorem 2 (Bayesian sufficiency for governance)**
(`sections/08_structural_properties.tex:32-41` and `appendix/a_proofs.tex:7-13`):
suppose `X_t` evolves according to the conditional Markov matrix `P`, `s_t^G` and `g_t` are
`ℱ_t`-measurable with `b_t = (s_t^G).belief` equal to the posterior distribution
`P(X_t = · | ℱ_t)`, step-`(t+1)` observations/outcomes `W_{t+1}` follow the conditional Markov
kernel `κ_obs` given `(X_{t+1}, s_t^G, g_t)`, and `s_{t+1}^G = Φ(g_t, s_t^G, W_{t+1})` is updated
recursively. Then:
1. `b_t` is sufficient for predicting any latent-state function `h(X_{t+1})`, and
2. `s_t^G` satisfies the controlled Markov property with transition kernel
   `inducedGovernanceKernel P κ_obs Φ`: for every bounded Borel function `f`,
   `E[f(s_{t+1}^G) | ℱ_t] = ∫ f(s') Q(ds' | s_t^G, g_t)` almost everywhere. -/
theorem bayesian_sufficiency_for_governance {Ω X U Η G W : Type*}
    [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η]
    [Countable G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [MeasurableSpace W]
    {mℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hmℱ : mℱ ≤ mΩ)
    {X_curr X_next : Ω → X} (hX_curr : Measurable X_curr) (hX_next : Measurable X_next)
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hMarkov : ∀ j : X,
      μ[(X_next ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) |
          mℱ ⊔ MeasurableSpace.comap X_curr inferInstance] =ᵐ[μ]
        fun ω ↦ P (X_curr ω) j)
    {s_curr : Ω → GovernanceState X U Η} (hs_curr : Measurable[mℱ] s_curr)
    (hb_post : ∀ i : X,
      (fun ω ↦ (s_curr ω).belief i) =ᵐ[μ]
        μ[(X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mℱ])
    {g_curr : Ω → G} (hg_curr : Measurable[mℱ] g_curr)
    {W_next : Ω → W} (hW_next : Measurable W_next)
    (κ_obs : G → Kernel (X × GovernanceState X U Η) W) [∀ g, IsMarkovKernel (κ_obs g)]
    (hObs : ∀ φ : BoundedBorelMap W ℝ,
      μ[fun ω ↦ φ (W_next ω) | mℱ ⊔ MeasurableSpace.comap X_next inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ w, φ w ∂(κ_obs (g_curr ω) (X_next ω, s_curr ω)))
    {Φ : G → GovernanceState X U Η → W → GovernanceState X U Η}
    (hΦ : ∀ g, Measurable (Function.uncurry (Φ g)))
    {s_next : Ω → GovernanceState X U Η}
    (hs_next : ∀ ω, s_next ω = Φ (g_curr ω) (s_curr ω) (W_next ω)) :
    (∀ h : X → ℝ,
      μ[fun ω ↦ h (X_next ω) | mℱ] =ᵐ[μ]
        fun ω ↦ ∑ i : X, (s_curr ω).belief i * ∑ j : X, P i j * h j) ∧
      ∀ f : BoundedBorelMap (GovernanceState X U Η) ℝ,
        μ[fun ω ↦ f (s_next ω) | mℱ] =ᵐ[μ]
          fun ω ↦ ∫ s', f s' ∂(inducedGovernanceKernel P κ_obs Φ (g_curr ω) (s_curr ω)) := by
  refine ⟨fun h ↦
    (bayesian_sufficiency_latent_finite μ hmℱ hX_curr hX_next hMarkov hb_post h).1, ?_⟩
  intro f
  have hm_obs : mℱ ⊔ MeasurableSpace.comap X_next inferInstance ≤ mΩ :=
    sup_le hmℱ hX_next.comap_le
  have hY_mℱ : Measurable[mℱ] (fun ω ↦ (g_curr ω, s_curr ω)) := hg_curr.prodMk hs_curr
  have hY_obs : Measurable[mℱ ⊔ MeasurableSpace.comap X_next inferInstance]
      (fun ω ↦ (g_curr ω, s_curr ω)) :=
    hY_mℱ.mono le_sup_left le_rfl
  let κ_step : @Kernel Ω W (mℱ ⊔ MeasurableSpace.comap X_next inferInstance) _ :=
    @stepObsKernel Ω X U Η G W (mℱ ⊔ MeasurableSpace.comap X_next inferInstance)
      _ _ _ _ _ _ _ κ_obs g_curr (hg_curr.mono le_sup_left le_rfl)
      X_next ((comap_measurable X_next).mono le_sup_right le_rfl)
      s_curr (hs_curr.mono le_sup_left le_rfl)
  have _ : IsMarkovKernel κ_step :=
    ⟨fun ω ↦ inferInstanceAs (IsProbabilityMeasure (κ_obs (g_curr ω) (X_next ω, s_curr ω)))⟩
  have hF_meas : Measurable
      (fun p : (G × GovernanceState X U Η) × W ↦ f (Φ p.1.1 p.1.2 p.2)) := by
    have h1 : Measurable (fun q : G × (GovernanceState X U Η × W) ↦ f (Φ q.1 q.2.1 q.2.2)) :=
      measurable_from_prod_countable_right fun g ↦ f.measurable.comp (hΦ g)
    exact h1.comp
      (MeasurableEquiv.prodAssoc (α := G) (β := GovernanceState X U Η) (γ := W)).measurable
  let F : BoundedBorelMap ((G × GovernanceState X U Η) × W) ℝ :=
    BoundedBorelMap.ofFunction (fun p ↦ f (Φ p.1.1 p.1.2 p.2)) hF_meas
      ⟨‖f‖, norm_nonneg f, fun _ ↦ f.norm_coe_le_norm _⟩
  have hstep1 :
      μ[fun ω ↦ f (s_next ω) | mℱ ⊔ MeasurableSpace.comap X_next inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ w, f (Φ (g_curr ω) (s_curr ω) w) ∂(κ_obs (g_curr ω) (X_next ω, s_curr ω)) := by
    have heq : (fun ω ↦ f (s_next ω)) = fun ω ↦ F ((g_curr ω, s_curr ω), W_next ω) := by
      ext ω; simp [F, hs_next ω]
    rw [heq]
    refine (@condExp_prod_of_condExp_kernel Ω (G × GovernanceState X U Η) W _ _
      (mℱ ⊔ MeasurableSpace.comap X_next inferInstance) mΩ μ _ hm_obs _ hY_obs W_next hW_next
      κ_step _ hObs F).trans (Eventually.of_forall fun ω ↦ ?_)
    simp [F, κ_step]
  let Ψ : G → GovernanceState X U Η → X → ℝ :=
    fun g s j ↦ ∫ w, f (Φ g s w) ∂(κ_obs g (j, s))
  have hΨ_meas : ∀ j : X, Measurable (fun gs : G × GovernanceState X U Η ↦ Ψ gs.1 gs.2 j) := by
    intro j
    refine measurable_from_prod_countable_right fun g ↦ ?_
    have hfg : StronglyMeasurable (Function.uncurry fun s w ↦ f (Φ g s w)) :=
      (f.measurable.comp (hΦ g)).stronglyMeasurable
    exact (hfg.integral_kernel_prod_right'' (η := κ_obs g) (a := j)).measurable
  have hΨ_bdd : ∀ g s j, ‖Ψ g s j‖ ≤ ‖f‖ := by
    intro g s j
    calc
      ‖∫ w, f (Φ g s w) ∂(κ_obs g (j, s))‖
          ≤ ∫ w, ‖f (Φ g s w)‖ ∂(κ_obs g (j, s)) := norm_integral_le_integral_norm _
      _ ≤ ∫ _w, ‖f‖ ∂(κ_obs g (j, s)) :=
        integral_mono
          (.of_bound (f.measurable.comp (hΦ g) |>.comp (measurable_const.prodMk measurable_id)
            |>.aestronglyMeasurable).norm ‖f‖
            (.of_forall fun _ ↦ by simpa using f.norm_coe_le_norm _))
          (integrable_const ‖f‖) (fun _ ↦ f.norm_coe_le_norm _)
      _ = ‖f‖ := by simp
  have hexp_Ψ : (fun ω ↦ Ψ (g_curr ω) (s_curr ω) (X_next ω)) =
      ∑ j ∈ (Finset.univ : Finset X),
        (fun ω ↦ Ψ (g_curr ω) (s_curr ω) j) *
          (X_next ⁻¹' {j}).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
    ext ω
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply]
    exact (sum_indicator_singleton_eq (Ψ (g_curr ω) (s_curr ω)) (X_next ω)).symm
  refine (condExp_condExp_of_le le_sup_left hm_obs).symm.trans ?_
  refine (condExp_congr_ae hstep1).trans ?_
  change μ[fun ω ↦ Ψ (g_curr ω) (s_curr ω) (X_next ω) | mℱ] =ᵐ[μ] _
  rw [hexp_Ψ]
  have hint_prod : ∀ j ∈ (Finset.univ : Finset X),
      Integrable ((fun ω ↦ Ψ (g_curr ω) (s_curr ω) j) *
        (X_next ⁻¹' {j}).indicator (fun _ : Ω ↦ (1 : ℝ))) μ := by
    intro j _
    have hsm : StronglyMeasurable (fun ω ↦ Ψ (g_curr ω) (s_curr ω) j) :=
      ((hΨ_meas j).comp (hY_mℱ.mono hmℱ le_rfl)).stronglyMeasurable
    have hpsi_int : Integrable (fun ω ↦ Ψ (g_curr ω) (s_curr ω) j) μ :=
      .of_bound hsm.aestronglyMeasurable ‖f‖ (.of_forall fun _ ↦ hΨ_bdd _ _ _)
    exact hpsi_int.indicator (hX_next (measurableSet_singleton j)) |>.congr
      (Eventually.of_forall fun ω ↦ by
        by_cases hω : X_next ω = j <;> simp [hω])
  refine (condExp_finsetSum hint_prod mℱ).trans ?_
  have hall_j : ∀ᵐ ω ∂μ, ∀ j : X,
      μ[(fun ω' ↦ Ψ (g_curr ω') (s_curr ω') j) *
          (X_next ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) | mℱ] ω =
        predictiveBelief P (s_curr ω).belief j * Ψ (g_curr ω) (s_curr ω) j := by
    refine eventually_all.mpr fun j ↦ ?_
    have hsm_mℱ : StronglyMeasurable[mℱ] (fun ω ↦ Ψ (g_curr ω) (s_curr ω) j) :=
      ((hΨ_meas j).comp hY_mℱ).stronglyMeasurable
    have hind_int : Integrable ((X_next ⁻¹' {j}).indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (hX_next (measurableSet_singleton j))
    have hpull := condExp_mul_of_stronglyMeasurable_left hsm_mℱ
      (hint_prod j (Finset.mem_univ j)) hind_int
    let hj : X → ℝ := ({j} : Set X).indicator fun _ ↦ (1 : ℝ)
    have hlat := bayesian_sufficiency_latent_finite μ hmℱ hX_curr hX_next hMarkov hb_post hj
    have hlat_ind : (fun ω ↦ hj (X_next ω)) =
        (X_next ⁻¹' {j}).indicator (fun _ : Ω ↦ (1 : ℝ)) := rfl
    rw [hlat_ind] at hlat
    filter_upwards [hpull, hlat.1] with ω hp hl
    simp only [Pi.mul_apply] at hp
    rw [hp, hl, hlat.2 ω]
    have hsum_hj : (∑ k : X, predictiveBelief P (s_curr ω).belief k * hj k) =
        predictiveBelief P (s_curr ω).belief j := by
      have hsymm : ∀ k : X, hj k = ({k} : Set X).indicator (fun _ ↦ (1 : ℝ)) j := fun k ↦ by
        by_cases hkj : k = j <;> simp [hj, hkj]
      simp_rw [hsymm]
      exact sum_indicator_singleton_eq (predictiveBelief P (s_curr ω).belief) j
    rw [hsum_hj, mul_comm]
  have hb_ae := ae_isProbDist_of_condExp_indicator μ hmℱ hX_curr hb_post
  filter_upwards [hall_j, hb_ae] with ω hω hbω
  rw [integral_inducedGovernanceKernel hP κ_obs (hΦ (g_curr ω)) hbω f]
  simpa [Finset.sum_apply, Ψ] using Finset.sum_congr rfl fun j _ ↦ hω j

/-- Specialization of `bayesian_sufficiency_for_governance` directly to the explicit Bayes
filtering and diagnostic recursion `recursiveGovernanceUpdate`
(`sections/08_structural_properties.tex:32-35`). -/
theorem bayesian_sufficiency_for_recursiveGovernanceUpdate {Ω X U Η G O Y : Type*}
    [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Nonempty X]
    [MeasurableSpace U] [MeasurableSpace Η] [MeasurableSpace O] [MeasurableSpace Y]
    [Countable G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {mℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hmℱ : mℱ ≤ mΩ)
    {X_curr X_next : Ω → X} (hX_curr : Measurable X_curr) (hX_next : Measurable X_next)
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hMarkov : ∀ j : X,
      μ[(X_next ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) |
          mℱ ⊔ MeasurableSpace.comap X_curr inferInstance] =ᵐ[μ]
        fun ω ↦ P (X_curr ω) j)
    {s_curr : Ω → GovernanceState X U Η} (hs_curr : Measurable[mℱ] s_curr)
    (hb_post : ∀ i : X,
      (fun ω ↦ (s_curr ω).belief i) =ᵐ[μ]
        μ[(X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mℱ])
    {g_curr : Ω → G} (hg_curr : Measurable[mℱ] g_curr)
    {W_next : Ω → O × U × Y} (hW_next : Measurable W_next)
    (κ_obs : G → Kernel (X × GovernanceState X U Η) (O × U × Y))
    [∀ g, IsMarkovKernel (κ_obs g)]
    (hObs : ∀ φ : BoundedBorelMap (O × U × Y) ℝ,
      μ[fun ω ↦ φ (W_next ω) | mℱ ⊔ MeasurableSpace.comap X_next inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ w, φ w ∂(κ_obs (g_curr ω) (X_next ω, s_curr ω)))
    {L : O → AIOutput X U}
    (hL_ev : Measurable (fun o : O ↦ (aiInfer L o).evidence))
    (hL_rec : Measurable (fun o : O ↦ (aiInfer L o).recommendation))
    (hL_conf : Measurable (fun o : O ↦ (aiInfer L o).confidence))
    {barUpdate : (X → ℝ) → GovernanceState X U Η → Y → ℝ}
    (hbar : Measurable (fun p : (X → ℝ) × GovernanceState X U Η × Y ↦
      barUpdate p.1 p.2.1 p.2.2))
    {tauUpdate : G → GovernanceState X U Η → AIOutput X U → U → Y → ℝ}
    (htau : ∀ g, Measurable (fun p : GovernanceState X U Η × (O × U × Y) ↦
      tauUpdate g p.1 (aiInfer L p.2.1) p.2.2.1 p.2.2.2))
    {etaUpdate : G → GovernanceState X U Η → AIOutput X U → U → Y → Η}
    (heta : ∀ g, Measurable (fun p : GovernanceState X U Η × (O × U × Y) ↦
      etaUpdate g p.1 (aiInfer L p.2.1) p.2.2.1 p.2.2.2))
    {s_next : Ω → GovernanceState X U Η}
    (hs_next : ∀ ω, s_next ω =
      recursiveGovernanceUpdate P L barUpdate tauUpdate etaUpdate
        (g_curr ω) (s_curr ω) (W_next ω)) :
    (∀ h : X → ℝ,
      μ[fun ω ↦ h (X_next ω) | mℱ] =ᵐ[μ]
        fun ω ↦ ∑ i : X, (s_curr ω).belief i * ∑ j : X, P i j * h j) ∧
      ∀ f : BoundedBorelMap (GovernanceState X U Η) ℝ,
        μ[fun ω ↦ f (s_next ω) | mℱ] =ᵐ[μ]
          fun ω ↦ ∫ s', f s' ∂(inducedGovernanceKernel P κ_obs
            (recursiveGovernanceUpdate P L barUpdate tauUpdate etaUpdate) (g_curr ω) (s_curr ω)) :=
  bayesian_sufficiency_for_governance μ hmℱ hX_curr hX_next hP hMarkov hs_curr hb_post hg_curr
    hW_next κ_obs hObs
    (measurable_uncurry_recursiveGovernanceUpdate P hL_ev hL_rec hL_conf hbar htau heta)
    hs_next

/-- Non-vacuity witness: explicit two-regime latent Markov environment (`X = Fin 2` with nontrivial
row-stochastic matrix `P`, `G = Fin 2`, `W = Bool`) on a genuine probability space where `X_curr`
and `X_next` are non-constant and every hypothesis of `bayesian_sufficiency_for_governance` holds
simultaneously. -/
theorem exists_nondegenerate_bayesian_sufficiency_model :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ P ≠ 1 ∧
      ∃ (Ω : Type) (mℱ : MeasurableSpace Ω) (mΩ : MeasurableSpace Ω)
        (μ : @Measure Ω mΩ) (_ : IsProbabilityMeasure μ) (_ : mℱ ≤ mΩ)
        (X_curr X_next : Ω → Fin 2) (s_curr s_next : Ω → GovernanceState (Fin 2) ℝ Unit)
        (g_curr : Ω → Fin 2) (W_next : Ω → Bool)
        (κ_obs : Fin 2 → Kernel (Fin 2 × GovernanceState (Fin 2) ℝ Unit) Bool)
        (_ : ∀ g, IsMarkovKernel (κ_obs g))
        (Φ : Fin 2 → GovernanceState (Fin 2) ℝ Unit → Bool → GovernanceState (Fin 2) ℝ Unit),
        (∃ ω₁ ω₂, X_curr ω₁ ≠ X_curr ω₂) ∧
        (∃ ω₁ ω₂, X_next ω₁ ≠ X_next ω₂) ∧
        Measurable[mΩ] X_curr ∧ Measurable[mΩ] X_next ∧
        (∀ j : Fin 2,
          μ[(X_next ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) |
              mℱ ⊔ MeasurableSpace.comap X_curr inferInstance] =ᵐ[μ]
            fun ω ↦ P (X_curr ω) j) ∧
        Measurable[mℱ] s_curr ∧
        (∀ i : Fin 2,
          (fun ω ↦ (s_curr ω).belief i) =ᵐ[μ]
            μ[(X_curr ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) | mℱ]) ∧
        Measurable[mℱ] g_curr ∧ Measurable[mΩ] W_next ∧
        (∀ φ : BoundedBorelMap Bool ℝ,
          μ[fun ω ↦ φ (W_next ω) | mℱ ⊔ MeasurableSpace.comap X_next inferInstance] =ᵐ[μ]
            fun ω ↦ ∫ w, φ w ∂(κ_obs (g_curr ω) (X_next ω, s_curr ω))) ∧
        (∀ g, Measurable (Function.uncurry (Φ g))) ∧
        (∀ ω, s_next ω = Φ (g_curr ω) (s_curr ω) (W_next ω)) := by
  classical
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ by simp only [P, Matrix.of_apply]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    fin_cases i <;> simp [P, Fin.sum_univ_two] <;> norm_num
  have hP_ne : P ≠ 1 := by
    intro h1
    have h01 : P 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := congrFun (congrFun h1 0) 1
    simp [P] at h01
  let μ0 : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob0 : IsProbabilityMeasure μ0 := by
    refine ⟨?_⟩
    simp only [μ0, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by simp)]
  let κP : Kernel (Fin 2) (Fin 2) :=
    Kernel.ofFunOfCountable fun i ↦
      ENNReal.ofReal (P i 0) • Measure.dirac 0 + ENNReal.ofReal (P i 1) • Measure.dirac 1
  have h34 : ENNReal.ofReal (3 / 4 : ℝ) = 3 / 4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h14 : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hsum1 : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]
  have hsum2 : (1 / 4 : ℝ≥0∞) + 3 / 4 = 1 := by rw [add_comm, hsum1]
  have _ : IsMarkovKernel κP := by
    refine ⟨fun i ↦ ⟨?_⟩⟩
    fin_cases i
    · simp only [κP, Kernel.ofFunOfCountable, Kernel.coe_mk, add_apply, smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
        Pi.one_apply, smul_eq_mul, mul_one, P, Matrix.of_apply, ↓reduceIte, Fin.zero_eta,
        Fin.isValue, zero_ne_one, h34, h14, hsum1]
    · simp only [κP, Kernel.ofFunOfCountable, Kernel.coe_mk, add_apply, smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
        Pi.one_apply, smul_eq_mul, mul_one, P, Matrix.of_apply, ↓reduceIte, Fin.mk_one,
        Fin.isValue, one_ne_zero, h34, h14, hsum2]
  let μ : Measure (Fin 2 × Fin 2) := μ0 ⊗ₘ κP
  have _ : IsProbabilityMeasure μ := inferInstance
  have hμ_atom : ∀ p : Fin 2 × Fin 2, μ.real {p} = (1 / 2 : ℝ) * P p.1 p.2 := by
    intro p
    have hsingleton : {p} = ({p.1} : Set (Fin 2)) ×ˢ ({p.2} : Set (Fin 2)) := by
      ext q; cases p; cases q; simp [Prod.mk.injEq]
    rw [Measure.real, hsingleton, Measure.compProd_apply_prod (measurableSet_singleton _)
      (measurableSet_singleton _)]
    fin_cases p <;> simp [μ0, κP, Kernel.ofFunOfCountable, P] <;> norm_num
  let b0 : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let s0 : GovernanceState (Fin 2) ℝ Unit := ⟨b0, 1, 0, 1 / 4, 1 / 2, 1, ()⟩
  let s_curr : Fin 2 × Fin 2 → GovernanceState (Fin 2) ℝ Unit := fun _ ↦ s0
  let g_curr : Fin 2 × Fin 2 → Fin 2 := fun _ ↦ 0
  let W_next : Fin 2 × Fin 2 → Bool := fun _ ↦ true
  let κ_obs : Fin 2 → Kernel (Fin 2 × GovernanceState (Fin 2) ℝ Unit) Bool :=
    fun _ ↦ Kernel.const _ (Measure.dirac true)
  let Φ : Fin 2 → GovernanceState (Fin 2) ℝ Unit → Bool → GovernanceState (Fin 2) ℝ Unit :=
    fun _ s w ↦ if w then s.withBaR (s.bar / 2) else s
  have hΦ : ∀ g, Measurable (Function.uncurry (Φ g)) := by
    intro g
    have hwith : ∀ p : GovernanceState (Fin 2) ℝ Unit × Bool,
        p.1.withBaR (p.1.bar / 2) =
          GovernanceState.mk p.1.belief p.1.uAI p.1.uRef (p.1.bar / 2)
            p.1.confidence p.1.reliability p.1.eta := fun p ↦ by
      ext <;> simp
    have hbranch : Measurable (fun p : GovernanceState (Fin 2) ℝ Unit × Bool ↦
        p.1.withBaR (p.1.bar / 2)) := by
      simp_rw [hwith]
      exact GovernanceState.measurable_mk
        (GovernanceState.measurable_belief.comp measurable_fst)
        (GovernanceState.measurable_uAI.comp measurable_fst)
        (GovernanceState.measurable_uRef.comp measurable_fst)
        ((GovernanceState.measurable_bar.comp measurable_fst).div_const 2)
        (GovernanceState.measurable_confidence.comp measurable_fst)
        (GovernanceState.measurable_reliability.comp measurable_fst)
        (GovernanceState.measurable_eta.comp measurable_fst)
    exact Measurable.ite (measurable_snd (measurableSet_singleton true)) hbranch measurable_fst
  refine ⟨P, hP, hP_ne, Fin 2 × Fin 2, ⊥, Prod.instMeasurableSpace, μ, inferInstance, bot_le,
    Prod.fst, Prod.snd, s_curr, fun ω ↦ Φ (g_curr ω) (s_curr ω) (W_next ω), g_curr, W_next, κ_obs,
    fun _ ↦ inferInstance, Φ, ⟨(0, 0), (1, 0), by decide⟩, ⟨(0, 0), (0, 1), by decide⟩,
    measurable_fst, measurable_snd, ?_, measurable_const, ?_, measurable_const, measurable_const,
    ?_, hΦ, fun _ ↦ rfl⟩
  · intro j
    rw [bot_sup_eq]
    have hsm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2)
        inferInstance] (fun ω : Fin 2 × Fin 2 ↦ P ω.1 j) :=
      ((measurable_of_countable fun i : Fin 2 ↦ P i j).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le
      ((integrable_const (1 : ℝ)).indicator (measurable_snd (measurableSet_singleton j)))
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_ hsm.aestronglyMeasurable).symm
    rintro S ⟨A, _, rfl⟩ _
    have hrestrict_atom : ∀ p : Fin 2 × Fin 2,
        (μ.restrict (Prod.fst ⁻¹' A)).real {p} =
          if p.1 ∈ A then (1 / 2 : ℝ) * P p.1 p.2 else 0 := by
      intro p
      by_cases hp : p.1 ∈ A
      · have hinter : {p} ∩ Prod.fst ⁻¹' A = {p} :=
          Set.inter_eq_left.mpr fun q hq ↦ by rw [Set.mem_singleton_iff.mp hq]; exact hp
        rw [Measure.real, Measure.restrict_apply (measurableSet_singleton p), hinter,
          ← Measure.real, hμ_atom p]
        simp [hp]
      · have hinter : {p} ∩ Prod.fst ⁻¹' A = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun q ⟨hq1, hq2⟩ ↦
            hp (by rw [← Set.mem_singleton_iff.mp hq1]; exact hq2)
        rw [Measure.real, Measure.restrict_apply (measurableSet_singleton p), hinter,
          measure_empty, ENNReal.toReal_zero]
        simp [hp]
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp_rw [hrestrict_atom, smul_eq_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ A
    · have hind : ∀ k : Fin 2,
          ((Prod.snd : Fin 2 × Fin 2 → Fin 2) ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) (i, k) =
            if k = j then 1 else 0 := fun k ↦ by
        by_cases hkj : k = j <;> simp [hkj]
      simp only [hi, ↓reduceIte, hind]
      calc
        (∑ k : Fin 2, (1 / 2 : ℝ) * P i k * P i j)
            = (1 / 2 : ℝ) * P i j * ∑ k : Fin 2, P i k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (1 / 2 : ℝ) * P i j := by
              rw [Matrix.sum_row_of_mem_rowStochastic hP i, mul_one]
        _ = ∑ k : Fin 2, (1 / 2 : ℝ) * P i k * (if k = j then 1 else 0) := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj; simp [hkj]
              · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · simp [hi]
  · intro i
    rw [condExp_bot, integral_fintype Integrable.of_finite]
    have hsum_i :
        (∑ p : Fin 2 × Fin 2,
          μ.real {p} • ((Prod.fst : Fin 2 × Fin 2 → Fin 2) ⁻¹' {i}).indicator
            (fun _ ↦ (1 : ℝ)) p) = 1 / 2 := by
      simp_rw [hμ_atom, smul_eq_mul, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · have hind : ∀ k : Fin 2,
            ((Prod.fst : Fin 2 × Fin 2 → Fin 2) ⁻¹' {i}).indicator
              (fun _ ↦ (1 : ℝ)) (i, k) = 1 := fun _ ↦ by
          simp
        simp only [hind, mul_one, ← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hP i]
      · intro l _ hli
        have hind : ∀ k : Fin 2,
            ((Prod.fst : Fin 2 × Fin 2 → Fin 2) ⁻¹' {i}).indicator
              (fun _ ↦ (1 : ℝ)) (l, k) = 0 := fun _ ↦ by
          simp [hli]
        simp [hind]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsum_i]
  · intro φ
    have hconst : (fun ω : Fin 2 × Fin 2 ↦ φ (W_next ω)) = fun _ ↦ φ true := rfl
    rw [hconst, condExp_const (sup_le bot_le measurable_snd.comap_le) (φ true)]
    exact Eventually.of_forall fun _ ↦ by simp [κ_obs, integral_dirac]

end ControlledMarkovGovernance

end Papers.arxiv_2606_29406

end
