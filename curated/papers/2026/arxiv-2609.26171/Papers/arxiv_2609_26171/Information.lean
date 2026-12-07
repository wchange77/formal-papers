module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Bingham, "When Concealed Links
   Cannot Be Recovered: A Structural Identifiability Bound and Evaluation Pitfalls in Offshore
   Leak Networks", arXiv:2609.26171 (v1), https://arxiv.org/abs/2609.26171v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2609_26171.Basic

/-!
# Zero Conditional Mutual Information, Prior Optimality, and Random Features

Information-theoretic impossibility results for concealed-owner recovery on a structural
indistinguishability class $C$, formalizing Corollary 2 and the random/positional feature
analysis of Section 10 in Bingham (`arXiv:2609.26171v1`).

## Main declarations
- `IsOrbitGraphInvariant`: orbit-level invariance of the conditional observed-graph law across
  candidate owners $o_1, o_2 \in C$, together with symmetry bridges from
  $\mathrm{Stab}(e)$-equivariant conditional graph laws under arbitrary priors
  (`isOrbitGraphInvariant_of_stab_equivariance`,
  `isOrbitGraphInvariant_of_indistClass_equivariance`) and fixed observed graphs
  (`isOrbitGraphInvariant_of_fixed_graph`).
- `indepFun_owner_graph_cond`, `mutualInfo_owner_graph_cond_eq_zero`, and
  `condMutualInfo_owner_graph_eq_zero`: conditional independence $T \perp G \mid T \in C$ and
  vanishing conditional mutual information $I(T; G \mid T \in C) = 0$ under any prior on $C$.
- `decision_rule_indep_owner`, `decision_rule_posterior_eq_prior`,
  `decision_rule_exact_hit_le_prior_max`,
  `decision_rule_exact_hit_le_inv_card_of_uniform`, and
  `nonuniform_prior_zero_mutualInfo_witness`: no measurable decision rule $\delta(G)$ beats the
  best prior guess $\max_{o' \in C} P(T = o' \mid T \in C)$ (or $1/|C|$ under a uniform prior),
  witnessed concretely on a non-uniform prior.
- `indepFun_owner_graph_with_randomFeatures`, `mutualInfo_owner_graph_with_randomFeatures_eq_zero`,
  and `augmented_decision_rule_exact_hit_le_prior_max`: augmenting the observed graph with
  independent random features or transductive node-ID embeddings $Z \perp (T, G) \mid T \in C$
  preserves $I(T; (G, Z) \mid T \in C) = 0$ and leaves the prior ceiling unchanged.

## Source correspondence
- `main.tex`, Section 4.2 (`Corollary 2`, lines 332–338): zero conditional mutual
  information $I(T; G \mid T \in C) = 0$ under any prior on $C$ and optimality of the prior for
  any decision rule.
- `main.tex`, Section 10 (`Attributes and positional encodings`, lines 778–786): invariance of the
  information bound under independent random features and transductive node-ID embeddings.

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_26171

section OrbitInvariance

/-- An observed graph distribution is orbit-invariant on a candidate owner class $C \subseteq V$
when, conditional on $T \in C$, all candidate owners $o_1, o_2 \in C$ induce the same conditional
distribution of the observed graph $G$:
$$P(G \in A, T = o_1)\,P(T = o_2) = P(G \in A, T = o_2)\,P(T = o_1).$$ -/
def IsOrbitGraphInvariant {Ω V 𝒢 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒢]
    (P : Measure Ω) (T_rv : Ω → V) (G_rv : Ω → 𝒢) (C : Set V) : Prop :=
  ∀ o₁ o₂ : V, o₁ ∈ C → o₂ ∈ C → ∀ A : Set 𝒢, MeasurableSet A →
    P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₁}) * P (T_rv ⁻¹' {o₂}) =
      P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₂}) * P (T_rv ⁻¹' {o₁})

/-- Definitional unfolding of `IsOrbitGraphInvariant`. -/
theorem isOrbitGraphInvariant_def {Ω V 𝒢 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒢]
    (P : Measure Ω) (T_rv : Ω → V) (G_rv : Ω → 𝒢) (C : Set V) :
    IsOrbitGraphInvariant P T_rv G_rv C ↔
      ∀ o₁ o₂ : V, o₁ ∈ C → o₂ ∈ C → ∀ A : Set 𝒢, MeasurableSet A →
        P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₁}) * P (T_rv ⁻¹' {o₂}) =
          P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₂}) * P (T_rv ⁻¹' {o₁}) :=
  Iff.rfl

/-- Orbit-invariance of the observed graph restricts to any subset of $C$. -/
theorem IsOrbitGraphInvariant.mono {Ω V 𝒢 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒢]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} {C C' : Set V}
    (hinv : IsOrbitGraphInvariant P T_rv G_rv C) (hsub : C' ⊆ C) :
    IsOrbitGraphInvariant P T_rv G_rv C' :=
  fun o₁ o₂ ho₁ ho₂ A hA ↦ hinv o₁ o₂ (hsub ho₁) (hsub ho₂) A hA

/-- For a fixed realised observed graph $G_0$, orbit-invariance holds trivially on every candidate
set $C \subseteq V$ under any prior distribution on $T$. -/
theorem isOrbitGraphInvariant_of_fixed_graph {Ω V 𝒢 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒢] (P : Measure Ω) (T_rv : Ω → V) (G₀ : 𝒢) (C : Set V) :
    IsOrbitGraphInvariant P T_rv (fun _ ↦ G₀) C := by
  intro o₁ o₂ _ _ A _
  by_cases hG₀ : G₀ ∈ A
  · have hpre : ((fun _ : Ω ↦ G₀) ⁻¹' A) = Set.univ := by
      ext ω
      simp [hG₀]
    simp [hpre, mul_comm]
  · have hpre : ((fun _ : Ω ↦ G₀) ⁻¹' A) = ∅ := by
      ext ω
      simp [hG₀]
    simp [hpre]

/-- **Symmetry bridge**: if $\mathrm{Stab}(e)$ acts transitively on $C$, fixes the observed
graph $G$ on $\{T \in C\}$ under a graph-relabelling action `act`, and the conditional law of
$G$ given $T = o$ is $\mathrm{Stab}(e)$-equivariant across $C$, then the observed graph is
orbit-invariant on $C$ under **any prior** on $T$. -/
theorem isOrbitGraphInvariant_of_stab_equivariance {Ω V T 𝒢 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace 𝒢]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢}
    (hT : Measurable T_rv) (hG : Measurable G_rv)
    (G₀ : TypedGraph V T) (e : V) (C : Set V)
    (act : TypedAut G₀ → 𝒢 → 𝒢)
    (hCtop : P (T_rv ⁻¹' C) ≠ ⊤)
    (htrans : ∀ o₁ ∈ C, ∀ o₂ ∈ C, ∃ φ ∈ entityStab G₀ e, φ o₁ = o₂)
    (hfix : ∀ φ ∈ entityStab G₀ e,
      ∀ᵐ ω ∂(P.restrict (T_rv ⁻¹' C)), act φ (G_rv ω) = G_rv ω)
    (heq : ∀ φ ∈ entityStab G₀ e, ∀ o₁ ∈ C, ∀ o₂ ∈ C, φ o₁ = o₂ →
      P (T_rv ⁻¹' {o₁}) ≠ 0 → P (T_rv ⁻¹' {o₂}) ≠ 0 →
      (P[|T_rv ⁻¹' {o₁}]).map (fun ω ↦ act φ (G_rv ω)) = (P[|T_rv ⁻¹' {o₂}]).map G_rv) :
    IsOrbitGraphInvariant P T_rv G_rv C := by
  intro o₁ o₂ ho₁ ho₂ A hA
  by_cases h1 : P (T_rv ⁻¹' {o₁}) = 0
  · have h1' : P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₁}) = 0 :=
      measure_mono_null inter_subset_right h1
    simp [h1, h1']
  · by_cases h2 : P (T_rv ⁻¹' {o₂}) = 0
    · have h2' : P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₂}) = 0 :=
        measure_mono_null inter_subset_right h2
      simp [h2, h2']
    · obtain ⟨φ, hφ, hφ_eq⟩ := htrans o₁ ho₁ o₂ ho₂
      have hsub₁ : T_rv ⁻¹' {o₁} ⊆ T_rv ⁻¹' C :=
        Set.preimage_mono (Set.singleton_subset_iff.mpr ho₁)
      have hsub₂ : T_rv ⁻¹' {o₂} ⊆ T_rv ⁻¹' C :=
        Set.preimage_mono (Set.singleton_subset_iff.mpr ho₂)
      have h1top : P (T_rv ⁻¹' {o₁}) ≠ ⊤ :=
        ((measure_mono hsub₁).trans_lt hCtop.lt_top).ne
      have h2top : P (T_rv ⁻¹' {o₂}) ≠ ⊤ :=
        ((measure_mono hsub₂).trans_lt hCtop.lt_top).ne
      have hfix_cond : (fun ω ↦ act φ (G_rv ω)) =ᵐ[P[|T_rv ⁻¹' {o₁}]] G_rv := by
        have h1_ae : ∀ᵐ ω ∂(P.restrict (T_rv ⁻¹' {o₁})), act φ (G_rv ω) = G_rv ω :=
          ae_mono (Measure.restrict_mono hsub₁ le_rfl) (hfix φ hφ)
        rw [ae_iff] at h1_ae
        change (P[|T_rv ⁻¹' {o₁}]) {ω | ¬ act φ (G_rv ω) = G_rv ω} = 0
        rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, h1_ae, mul_zero]
      have hmap_eq : (P[|T_rv ⁻¹' {o₁}]).map G_rv = (P[|T_rv ⁻¹' {o₂}]).map G_rv := by
        rw [← Measure.map_congr hfix_cond]
        exact heq φ hφ o₁ ho₁ o₂ ho₂ hφ_eq h1 h2
      have hcond_apply := congrArg (fun μ : Measure 𝒢 ↦ μ A) hmap_eq
      rw [Measure.map_apply hG hA, Measure.map_apply hG hA] at hcond_apply
      have ho₁_meas : MeasurableSet (T_rv ⁻¹' {o₁}) := hT (measurableSet_singleton o₁)
      have ho₂_meas : MeasurableSet (T_rv ⁻¹' {o₂}) := hT (measurableSet_singleton o₂)
      rw [ProbabilityTheory.cond_apply ho₁_meas P (G_rv ⁻¹' A),
        ProbabilityTheory.cond_apply ho₂_meas P (G_rv ⁻¹' A)] at hcond_apply
      have hinter₁ : T_rv ⁻¹' {o₁} ∩ G_rv ⁻¹' A = G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₁} :=
        Set.inter_comm _ _
      have hinter₂ : T_rv ⁻¹' {o₂} ∩ G_rv ⁻¹' A = G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₂} :=
        Set.inter_comm _ _
      rw [hinter₁, hinter₂] at hcond_apply
      calc P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₁}) * P (T_rv ⁻¹' {o₂})
          = P (T_rv ⁻¹' {o₁}) * ((P (T_rv ⁻¹' {o₁}))⁻¹ * P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₁})) *
              P (T_rv ⁻¹' {o₂}) := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel h1 h1top, one_mul]
        _ = P (T_rv ⁻¹' {o₁}) * ((P (T_rv ⁻¹' {o₂}))⁻¹ * P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₂})) *
              P (T_rv ⁻¹' {o₂}) := by
                rw [hcond_apply]
        _ = (P (T_rv ⁻¹' {o₂}) * (P (T_rv ⁻¹' {o₂}))⁻¹) * P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₂}) *
              P (T_rv ⁻¹' {o₁}) := by
                ring
        _ = P (G_rv ⁻¹' A ∩ T_rv ⁻¹' {o₂}) * P (T_rv ⁻¹' {o₁}) := by
                rw [ENNReal.mul_inv_cancel h2 h2top, one_mul]

/-- Specialization of `isOrbitGraphInvariant_of_stab_equivariance` to a structural
indistinguishability class $C = \mathrm{Stab}(e) \cdot o_0$ under an arbitrary prior on $T$. -/
theorem isOrbitGraphInvariant_of_indistClass_equivariance {Ω V T 𝒢 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace 𝒢]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢}
    (hT : Measurable T_rv) (hG : Measurable G_rv)
    (G₀ : TypedGraph V T) (e o₀ : V)
    (act : TypedAut G₀ → 𝒢 → 𝒢)
    (hCtop : P (T_rv ⁻¹' indistClass G₀ e o₀) ≠ ⊤)
    (hfix : ∀ φ ∈ entityStab G₀ e,
      ∀ᵐ ω ∂(P.restrict (T_rv ⁻¹' indistClass G₀ e o₀)), act φ (G_rv ω) = G_rv ω)
    (heq : ∀ φ ∈ entityStab G₀ e,
      ∀ o₁ ∈ indistClass G₀ e o₀, ∀ o₂ ∈ indistClass G₀ e o₀, φ o₁ = o₂ →
      P (T_rv ⁻¹' {o₁}) ≠ 0 → P (T_rv ⁻¹' {o₂}) ≠ 0 →
      (P[|T_rv ⁻¹' {o₁}]).map (fun ω ↦ act φ (G_rv ω)) = (P[|T_rv ⁻¹' {o₂}]).map G_rv) :
    IsOrbitGraphInvariant P T_rv G_rv (indistClass G₀ e o₀) := by
  refine isOrbitGraphInvariant_of_stab_equivariance hT hG G₀ e (indistClass G₀ e o₀)
    act hCtop ?_ hfix heq
  intro o₁ ho₁ o₂ ho₂
  obtain ⟨φ₁, hφ₁, rfl⟩ := mem_indistClass_iff.mp ho₁
  obtain ⟨φ₂, hφ₂, rfl⟩ := mem_indistClass_iff.mp ho₂
  refine ⟨φ₂ * φ₁⁻¹, (entityStab G₀ e).mul_mem hφ₂ ((entityStab G₀ e).inv_mem hφ₁), ?_⟩
  simp

end OrbitInvariance

section ZeroInformation

private lemma measure_inter_preimage_countable_eq_tsum {Ω V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] (P : Measure Ω) {T_rv : Ω → V}
    (hT : Measurable T_rv) {E : Set Ω} (hE : MeasurableSet E) {D : Set V}
    (hD : D.Countable) :
    P (E ∩ T_rv ⁻¹' D) = ∑' x : D, P (E ∩ T_rv ⁻¹' {(x : V)}) := by
  have : Countable D := hD.to_subtype
  have hunion : E ∩ T_rv ⁻¹' D = ⋃ x : D, (E ∩ T_rv ⁻¹' {(x : V)}) := by
    ext ω
    simp
  rw [hunion, measure_iUnion]
  · intro x y hxy
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    refine Set.disjoint_left.mpr fun ω hωx hωy ↦ hxy (Subtype.ext ?_)
    exact (Set.mem_singleton_iff.mp hωx).symm.trans (Set.mem_singleton_iff.mp hωy)
  · intro x
    exact hE.inter (hT (measurableSet_singleton (x : V)))

/-- **Corollary 2 (Conditional independence)**: if the observed graph is orbit-invariant on a
countable indistinguishability class $C$ with $0 < P(T \in C) < \infty$, then the true owner $T$
and the observed graph $G$ are independent under $P(\cdot \mid T \in C)$. -/
theorem indepFun_owner_graph_cond {Ω V 𝒢 : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace 𝒢]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} {C : Set V}
    (hC_count : C.Countable) (hT : Measurable T_rv) (hG : Measurable G_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv C)
    (hC0 : P (T_rv ⁻¹' C) ≠ 0) (hCtop : P (T_rv ⁻¹' C) ≠ ⊤) :
    ProbabilityTheory.IndepFun T_rv G_rv (P[|T_rv ⁻¹' C]) := by
  have hC_meas : MeasurableSet (T_rv ⁻¹' C) := hT hC_count.measurableSet
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hS hA
  rw [ProbabilityTheory.cond_apply hC_meas P (T_rv ⁻¹' S ∩ G_rv ⁻¹' A),
    ProbabilityTheory.cond_apply hC_meas P (T_rv ⁻¹' S),
    ProbabilityTheory.cond_apply hC_meas P (G_rv ⁻¹' A)]
  have h_cross : P (G_rv ⁻¹' A ∩ T_rv ⁻¹' (C ∩ S)) * P (T_rv ⁻¹' C) =
      P (T_rv ⁻¹' (C ∩ S)) * P (G_rv ⁻¹' A ∩ T_rv ⁻¹' C) := by
    have hCS_count : (C ∩ S).Countable := hC_count.mono inter_subset_left
    have h1 := measure_inter_preimage_countable_eq_tsum P hT (hG hA) hCS_count
    have h2 := measure_inter_preimage_countable_eq_tsum P hT MeasurableSet.univ hC_count
    have h3 := measure_inter_preimage_countable_eq_tsum P hT MeasurableSet.univ hCS_count
    have h4 := measure_inter_preimage_countable_eq_tsum P hT (hG hA) hC_count
    simp only [Set.univ_inter] at h2 h3
    rw [h1, h2, h3, h4, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ tsum_congr fun y ↦ ?_
    exact (hinv x.1 y.1 x.2.1 y.2 A hA).trans (mul_comm _ _)
  have h_set₁ : T_rv ⁻¹' C ∩ (T_rv ⁻¹' S ∩ G_rv ⁻¹' A) = G_rv ⁻¹' A ∩ T_rv ⁻¹' (C ∩ S) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    tauto
  have h_set₂ : T_rv ⁻¹' C ∩ T_rv ⁻¹' S = T_rv ⁻¹' (C ∩ S) := by
    ext ω
    simp
  have h_set₃ : T_rv ⁻¹' C ∩ G_rv ⁻¹' A = G_rv ⁻¹' A ∩ T_rv ⁻¹' C := Set.inter_comm _ _
  rw [h_set₁, h_set₂, h_set₃]
  set c := P (T_rv ⁻¹' C)
  calc c⁻¹ * P (G_rv ⁻¹' A ∩ T_rv ⁻¹' (C ∩ S))
      = c⁻¹ * (P (G_rv ⁻¹' A ∩ T_rv ⁻¹' (C ∩ S)) * (c * c⁻¹)) := by
          rw [ENNReal.mul_inv_cancel hC0 hCtop, mul_one]
    _ = c⁻¹ * ((P (G_rv ⁻¹' A ∩ T_rv ⁻¹' (C ∩ S)) * c) * c⁻¹) := by
          rw [mul_assoc]
    _ = c⁻¹ * ((P (T_rv ⁻¹' (C ∩ S)) * P (G_rv ⁻¹' A ∩ T_rv ⁻¹' C)) * c⁻¹) := by
          rw [h_cross]
    _ = (c⁻¹ * P (T_rv ⁻¹' (C ∩ S))) * (c⁻¹ * P (G_rv ⁻¹' A ∩ T_rv ⁻¹' C)) := by
          ring

/-- **Corollary 2 (Zero conditional mutual information)**: under orbit-invariance on a countable
indistinguishability class $C$, the mutual information between the true owner $T$ and the observed
graph $G$ conditioned on $T \in C$ vanishes: $I(T; G \mid T \in C) = 0$. -/
theorem mutualInfo_owner_graph_cond_eq_zero {Ω V 𝒢 : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace 𝒢]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} {C : Set V}
    (hC_count : C.Countable) (hT : Measurable T_rv) (hG : Measurable G_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv C)
    (hC0 : P (T_rv ⁻¹' C) ≠ 0) (hCtop : P (T_rv ⁻¹' C) ≠ ⊤) :
    InformationTheory.mutualInfoRV T_rv G_rv (P[|T_rv ⁻¹' C]) = 0 := by
  have : IsProbabilityMeasure (P[|T_rv ⁻¹' C]) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hC0 hCtop
  rw [InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hT.aemeasurable hG.aemeasurable]
  exact indepFun_owner_graph_cond hC_count hT hG hinv hC0 hCtop

/-- **Corollary 2 (Discrete conditional mutual information)**: on finite spaces, when $T$ is a
random element of $C$ ($P(T \notin C) = 0$) and $G$ is orbit-invariant on $C$, the discrete
conditional mutual information $I_{P,\mathbb{R}}(T; G \mid \mathbf{1}_{T \in C})$ vanishes. -/
theorem condMutualInfo_owner_graph_eq_zero {Ω V 𝒢 : Type*} [MeasurableSpace Ω] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype 𝒢]
    [MeasurableSpace 𝒢] [MeasurableSingletonClass 𝒢]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T_rv : Ω → V} {G_rv : Ω → 𝒢} {C : Set V}
    (hT : Measurable T_rv) (hG : Measurable G_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv C)
    (hsupp : P (T_rv ⁻¹' Cᶜ) = 0) :
    InformationTheory.condMutualInfoRVReal T_rv G_rv (fun ω ↦ T_rv ω ∈ C) P = 0 := by
  classical
  have hW : Measurable (fun ω ↦ T_rv ω ∈ C) := Measurable.of_discrete.comp hT
  have hC_count : C.Countable := (Set.toFinite C).countable
  rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff
    hT.aemeasurable hG.aemeasurable hW.aemeasurable]
  intro o g b
  by_cases hb : b
  · have hpre_b : (fun ω ↦ T_rv ω ∈ C) ⁻¹' {b} = T_rv ⁻¹' C := by
      ext ω
      simp [hb]
    rw [hpre_b]
    by_cases ho : o ∈ C
    · have hC_ne : P (T_rv ⁻¹' C) ≠ 0 := by
        intro h0
        have hcompl : (T_rv ⁻¹' C)ᶜ = T_rv ⁻¹' Cᶜ := rfl
        have huniv : P Set.univ = 0 := by
          rw [← Set.union_compl_self (T_rv ⁻¹' C)]
          refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le
          rw [h0, hcompl, hsupp, add_zero]
        exact one_ne_zero (measure_univ.symm.trans huniv)
      have hind := indepFun_owner_graph_cond hC_count hT hG hinv hC_ne (measure_ne_top P _)
      have hmul := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
        {o} {g} (measurableSet_singleton o) (measurableSet_singleton g)
      have hC_meas : MeasurableSet (T_rv ⁻¹' C) := hT hC_count.measurableSet
      rw [ProbabilityTheory.cond_apply hC_meas, ProbabilityTheory.cond_apply hC_meas,
        ProbabilityTheory.cond_apply hC_meas] at hmul
      have h_eq₁ : T_rv ⁻¹' C ∩ (T_rv ⁻¹' {o} ∩ G_rv ⁻¹' {g}) =
          T_rv ⁻¹' {o} ∩ (G_rv ⁻¹' {g} ∩ T_rv ⁻¹' C) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        tauto
      have h_eq₂ : T_rv ⁻¹' C ∩ T_rv ⁻¹' {o} = T_rv ⁻¹' {o} ∩ T_rv ⁻¹' C := Set.inter_comm _ _
      have h_eq₃ : T_rv ⁻¹' C ∩ G_rv ⁻¹' {g} = G_rv ⁻¹' {g} ∩ T_rv ⁻¹' C := Set.inter_comm _ _
      rw [h_eq₁, h_eq₂, h_eq₃] at hmul
      set c := P (T_rv ⁻¹' C)
      have h_enn : P (T_rv ⁻¹' {o} ∩ (G_rv ⁻¹' {g} ∩ T_rv ⁻¹' C)) * c =
          P (T_rv ⁻¹' {o} ∩ T_rv ⁻¹' C) * P (G_rv ⁻¹' {g} ∩ T_rv ⁻¹' C) := by
        calc P (T_rv ⁻¹' {o} ∩ (G_rv ⁻¹' {g} ∩ T_rv ⁻¹' C)) * c
            = c * (c⁻¹ * P (T_rv ⁻¹' {o} ∩ (G_rv ⁻¹' {g} ∩ T_rv ⁻¹' C))) * c := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel hC_ne (measure_ne_top P _), one_mul]
          _ = c * ((c⁻¹ * P (T_rv ⁻¹' {o} ∩ T_rv ⁻¹' C)) *
                (c⁻¹ * P (G_rv ⁻¹' {g} ∩ T_rv ⁻¹' C))) * c := by
                rw [hmul]
          _ = (c * c⁻¹) * P (T_rv ⁻¹' {o} ∩ T_rv ⁻¹' C) *
                ((c * c⁻¹) * P (G_rv ⁻¹' {g} ∩ T_rv ⁻¹' C)) := by
                ring
          _ = P (T_rv ⁻¹' {o} ∩ T_rv ⁻¹' C) * P (G_rv ⁻¹' {g} ∩ T_rv ⁻¹' C) := by
                rw [ENNReal.mul_inv_cancel hC_ne (measure_ne_top P _), one_mul, one_mul]
      have h_real := congrArg ENNReal.toReal h_enn
      simpa only [Measure.real, ENNReal.toReal_mul] using h_real
    · have hemp : T_rv ⁻¹' {o} ∩ T_rv ⁻¹' C = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        exact ho
      have hemp' : T_rv ⁻¹' {o} ∩ (G_rv ⁻¹' {g} ∩ T_rv ⁻¹' C) = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl _
        exact ho
      simp [Measure.real, hemp, hemp']
  · have hpre_b : (fun ω ↦ T_rv ω ∈ C) ⁻¹' {b} = T_rv ⁻¹' Cᶜ := by
      ext ω
      simp [hb]
    have h0 : P ((fun ω ↦ T_rv ω ∈ C) ⁻¹' {b}) = 0 := by
      rw [hpre_b]
      exact hsupp
    have h0' : P (T_rv ⁻¹' {o} ∩ (G_rv ⁻¹' {g} ∩ (fun ω ↦ T_rv ω ∈ C) ⁻¹' {b})) = 0 :=
      measure_mono_null (inter_subset_right.trans inter_subset_right) h0
    have h0'' : P (G_rv ⁻¹' {g} ∩ (fun ω ↦ T_rv ω ∈ C) ⁻¹' {b}) = 0 :=
      measure_mono_null inter_subset_right h0
    simp [Measure.real, h0, h0', h0'']

end ZeroInformation

section PriorOptimality

/-- **Corollary 2 (Decision-rule independence)**: any measurable decision rule $\delta : \mathcal{G}
\to V$ applied to the observed graph $G$ is independent of the true owner $T$ conditional on
$T \in C$. -/
theorem decision_rule_indep_owner {Ω V 𝒢 : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace 𝒢]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} {C : Set V}
    (hC_count : C.Countable) (hT : Measurable T_rv) (hG : Measurable G_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv C)
    (hC0 : P (T_rv ⁻¹' C) ≠ 0) (hCtop : P (T_rv ⁻¹' C) ≠ ⊤)
    {δ : 𝒢 → V} (hδ : Measurable δ) :
    ProbabilityTheory.IndepFun T_rv (δ ∘ G_rv) (P[|T_rv ⁻¹' C]) :=
  (indepFun_owner_graph_cond hC_count hT hG hinv hC0 hCtop).comp measurable_id hδ

/-- **Corollary 2 (Posterior equals prior)**: for every candidate owner $o' \in V$ and measurable
event $B \subseteq V$ of predicted owners, the joint event $\{T = o', \delta(G) \in B\}$ factors
into the prior probability of $o'$ and the prediction marginal under $P(\cdot \mid T \in C)$. -/
theorem decision_rule_posterior_eq_prior {Ω V 𝒢 : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace 𝒢]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} {C : Set V}
    (hC_count : C.Countable) (hT : Measurable T_rv) (hG : Measurable G_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv C)
    (hC0 : P (T_rv ⁻¹' C) ≠ 0) (hCtop : P (T_rv ⁻¹' C) ≠ ⊤)
    {δ : 𝒢 → V} (hδ : Measurable δ)
    (o' : V) {B : Set V} (hB : MeasurableSet B) :
    (P[|T_rv ⁻¹' C]).real (T_rv ⁻¹' {o'} ∩ (δ ∘ G_rv) ⁻¹' B) =
      (P[|T_rv ⁻¹' C]).real (T_rv ⁻¹' {o'}) * (P[|T_rv ⁻¹' C]).real ((δ ∘ G_rv) ⁻¹' B) := by
  have hind := decision_rule_indep_owner hC_count hT hG hinv hC0 hCtop hδ
  have hmul := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    {o'} B (measurableSet_singleton o') hB
  simpa only [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmul

private lemma exact_hit_real_eq_sum_prior_mul {Ω V β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace β]
    {P : Measure Ω} {T_rv : Ω → V} {Y : Ω → β} (C : Finset V)
    (hT : Measurable T_rv) (hY : Measurable Y)
    (hind : ProbabilityTheory.IndepFun T_rv Y (P[|T_rv ⁻¹' (C : Set V)]))
    (hC0 : P (T_rv ⁻¹' (C : Set V)) ≠ 0) (hCtop : P (T_rv ⁻¹' (C : Set V)) ≠ ⊤)
    {δ : β → V} (hδ : Measurable δ) :
    (P[|T_rv ⁻¹' (C : Set V)]).real {ω | δ (Y ω) = T_rv ω} =
      ∑ o' ∈ C, (P[|T_rv ⁻¹' (C : Set V)]).real (T_rv ⁻¹' {o'}) *
        (P[|T_rv ⁻¹' (C : Set V)]).real ((δ ∘ Y) ⁻¹' {o'}) := by
  let μ := P[|T_rv ⁻¹' (C : Set V)]
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hC0 hCtop
  have hC_meas : MeasurableSet (T_rv ⁻¹' (C : Set V)) := hT C.measurableSet
  have hind_δ : ProbabilityTheory.IndepFun T_rv (δ ∘ Y) μ := hind.comp measurable_id hδ
  have hhit_inter : μ {ω | δ (Y ω) = T_rv ω} =
      μ (T_rv ⁻¹' (C : Set V) ∩ {ω | δ (Y ω) = T_rv ω}) := by
    rw [ProbabilityTheory.cond_apply hC_meas, ProbabilityTheory.cond_apply hC_meas,
      ← Set.inter_assoc, Set.inter_self]
  have hunion : T_rv ⁻¹' (C : Set V) ∩ {ω | δ (Y ω) = T_rv ω} =
      ⋃ o' ∈ C, (T_rv ⁻¹' {o'} ∩ (δ ∘ Y) ⁻¹' {o'}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_singleton_iff, Function.comp_apply, exists_prop]
    exact ⟨fun ⟨hC, hEq⟩ ↦ ⟨T_rv ω, hC, rfl, hEq⟩,
      fun ⟨o', ho', hT', hδ'⟩ ↦ ⟨hT' ▸ ho', hδ'.trans hT'.symm⟩⟩
  have hdisj : (C : Set V).PairwiseDisjoint
      fun o' ↦ T_rv ⁻¹' {o'} ∩ (δ ∘ Y) ⁻¹' {o'} := by
    intro o₁ _ o₂ _ hne
    refine Disjoint.mono inter_subset_left inter_subset_left ?_
    refine Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ hne ?_
    exact (Set.mem_singleton_iff.mp hω₁).symm.trans (Set.mem_singleton_iff.mp hω₂)
  have hmeas_piece : ∀ o' ∈ C, MeasurableSet (T_rv ⁻¹' {o'} ∩ (δ ∘ Y) ⁻¹' {o'}) :=
    fun o' _ ↦ (hT (measurableSet_singleton o')).inter ((hδ.comp hY) (measurableSet_singleton o'))
  rw [Measure.real, hhit_inter, hunion, measure_biUnion_finset hdisj hmeas_piece,
    ENNReal.toReal_sum (fun o' _ ↦ measure_ne_top μ _)]
  refine Finset.sum_congr rfl fun o' _ ↦ ?_
  have hmul := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind_δ)
    {o'} {o'} (measurableSet_singleton o') (measurableSet_singleton o')
  simpa only [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmul

private lemma exact_hit_le_prior_max_of_indepFun {Ω V β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace β]
    {P : Measure Ω} {T_rv : Ω → V} {Y : Ω → β}
    (C : Finset V) (hC_ne : C.Nonempty)
    (hT : Measurable T_rv) (hY : Measurable Y)
    (hind : ProbabilityTheory.IndepFun T_rv Y (P[|T_rv ⁻¹' (C : Set V)]))
    (hC0 : P (T_rv ⁻¹' (C : Set V)) ≠ 0) (hCtop : P (T_rv ⁻¹' (C : Set V)) ≠ ⊤)
    {δ : β → V} (hδ : Measurable δ) :
    (P[|T_rv ⁻¹' (C : Set V)]).real {ω | δ (Y ω) = T_rv ω} ≤
      C.sup' hC_ne (fun o' ↦ (P[|T_rv ⁻¹' (C : Set V)]).real (T_rv ⁻¹' {o'})) := by
  let μ := P[|T_rv ⁻¹' (C : Set V)]
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hC0 hCtop
  let pmax := C.sup' hC_ne (fun o' ↦ μ.real (T_rv ⁻¹' {o'}))
  have hpmax_nonneg : 0 ≤ pmax := by
    obtain ⟨o₀, ho₀⟩ := hC_ne
    exact le_trans measureReal_nonneg (Finset.le_sup' (fun o' ↦ μ.real (T_rv ⁻¹' {o'})) ho₀)
  have hsum_le : ∑ o' ∈ C, μ.real ((δ ∘ Y) ⁻¹' {o'}) ≤ 1 := by
    have hunion : (⋃ o' ∈ C, (δ ∘ Y) ⁻¹' {o'}) = (δ ∘ Y) ⁻¹' (C : Set V) := by
      ext ω
      simp
    have hdisj : (C : Set V).PairwiseDisjoint fun o' ↦ (δ ∘ Y) ⁻¹' {o'} := by
      intro o₁ _ o₂ _ hne
      refine Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ hne ?_
      exact (Set.mem_singleton_iff.mp hω₁).symm.trans (Set.mem_singleton_iff.mp hω₂)
    have hmeas_piece : ∀ o' ∈ C, MeasurableSet ((δ ∘ Y) ⁻¹' {o'}) :=
      fun o' _ ↦ (hδ.comp hY) (measurableSet_singleton o')
    have hsum_eq : ∑ o' ∈ C, μ.real ((δ ∘ Y) ⁻¹' {o'}) =
        μ.real ((δ ∘ Y) ⁻¹' (C : Set V)) := by
      rw [Measure.real, ← hunion, measure_biUnion_finset hdisj hmeas_piece,
        ENNReal.toReal_sum (fun o' _ ↦ measure_ne_top μ _)]
      rfl
    rw [hsum_eq]
    have hle := measureReal_mono (subset_univ ((δ ∘ Y) ⁻¹' (C : Set V))) (measure_ne_top μ _)
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one] using hle
  rw [exact_hit_real_eq_sum_prior_mul C hT hY hind hC0 hCtop hδ]
  calc ∑ o' ∈ C, μ.real (T_rv ⁻¹' {o'}) * μ.real ((δ ∘ Y) ⁻¹' {o'})
      ≤ ∑ o' ∈ C, pmax * μ.real ((δ ∘ Y) ⁻¹' {o'}) := by
          refine Finset.sum_le_sum fun o' ho' ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun o ↦ μ.real (T_rv ⁻¹' {o})) ho') measureReal_nonneg
    _ = pmax * ∑ o' ∈ C, μ.real ((δ ∘ Y) ⁻¹' {o'}) := by
          rw [← Finset.mul_sum]
    _ ≤ pmax * 1 := mul_le_mul_of_nonneg_left hsum_le hpmax_nonneg
    _ = pmax := mul_one pmax

/-- **Corollary 2 (No decision rule beats the prior)**: for any measurable decision rule
$\delta : \mathcal{G} \to V$, the probability of exact identification
$P(\delta(G) = T \mid T \in C)$ cannot exceed the maximum prior probability
$\max_{o' \in C} P(T = o' \mid T \in C)$. -/
theorem decision_rule_exact_hit_le_prior_max {Ω V 𝒢 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace 𝒢]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢}
    (C : Finset V) (hC_ne : C.Nonempty)
    (hT : Measurable T_rv) (hG : Measurable G_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv (C : Set V))
    (hC0 : P (T_rv ⁻¹' (C : Set V)) ≠ 0) (hCtop : P (T_rv ⁻¹' (C : Set V)) ≠ ⊤)
    {δ : 𝒢 → V} (hδ : Measurable δ) :
    (P[|T_rv ⁻¹' (C : Set V)]).real {ω | δ (G_rv ω) = T_rv ω} ≤
      C.sup' hC_ne (fun o' ↦ (P[|T_rv ⁻¹' (C : Set V)]).real (T_rv ⁻¹' {o'})) :=
  exact_hit_le_prior_max_of_indepFun C hC_ne hT hG
    (indepFun_owner_graph_cond C.countable_toSet hT hG hinv hC0 hCtop) hC0 hCtop hδ

/-- **Corollary 2 (Uniform-prior identification ceiling)**: when the prior on a finite candidate
class $C$ is uniform, every measurable decision rule $\delta(G)$ has exact identification
probability $(1 / |C|)\,P(\delta(G) \in C \mid T \in C) \le 1 / |C|$. -/
theorem decision_rule_exact_hit_eq_inv_card_mul_of_uniform {Ω V 𝒢 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace 𝒢]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} (C : Finset V)
    (hT : Measurable T_rv) (hG : Measurable G_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv (C : Set V))
    (hC0 : P (T_rv ⁻¹' (C : Set V)) ≠ 0) (hCtop : P (T_rv ⁻¹' (C : Set V)) ≠ ⊤)
    (hunif : ∀ o₁ ∈ C, ∀ o₂ ∈ C, P (T_rv ⁻¹' {o₁}) = P (T_rv ⁻¹' {o₂}))
    {δ : 𝒢 → V} (hδ : Measurable δ) :
    (P[|T_rv ⁻¹' (C : Set V)]).real {ω | δ (G_rv ω) = T_rv ω} =
      (C.card : ℝ)⁻¹ * (P[|T_rv ⁻¹' (C : Set V)]).real ((δ ∘ G_rv) ⁻¹' (C : Set V)) := by
  let μ := P[|T_rv ⁻¹' (C : Set V)]
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hC0 hCtop
  have hC_meas : MeasurableSet (T_rv ⁻¹' (C : Set V)) := hT C.measurableSet
  have hprior_unif : ∀ o' ∈ C, μ.real (T_rv ⁻¹' {o'}) = (C.card : ℝ)⁻¹ := by
    intro o' ho'
    have hconst : ∀ o ∈ C, μ.real (T_rv ⁻¹' {o}) = μ.real (T_rv ⁻¹' {o'}) := by
      intro o ho
      have h_sub : ∀ x ∈ C, T_rv ⁻¹' (C : Set V) ∩ T_rv ⁻¹' {x} = T_rv ⁻¹' {x} := by
        intro x hx
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, Set.mem_singleton_iff,
          and_iff_right_iff_imp]
        rintro rfl
        exact hx
      simp only [μ, Measure.real, ProbabilityTheory.cond_apply hC_meas, h_sub o ho, h_sub o' ho',
        hunif o ho o' ho']
    have hunion : T_rv ⁻¹' (C : Set V) = ⋃ o ∈ C, T_rv ⁻¹' {o} := by
      ext ω
      simp
    have hdisj : (C : Set V).PairwiseDisjoint fun o ↦ T_rv ⁻¹' {o} := by
      intro o₁ _ o₂ _ hne
      refine Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ hne ?_
      exact (Set.mem_singleton_iff.mp hω₁).symm.trans (Set.mem_singleton_iff.mp hω₂)
    have hsum1 : (C.card : ℝ) * μ.real (T_rv ⁻¹' {o'}) = 1 := by
      calc (C.card : ℝ) * μ.real (T_rv ⁻¹' {o'})
          = ∑ o ∈ C, μ.real (T_rv ⁻¹' {o'}) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ o ∈ C, μ.real (T_rv ⁻¹' {o}) :=
              Finset.sum_congr rfl fun o ho ↦ (hconst o ho).symm
        _ = μ.real (T_rv ⁻¹' (C : Set V)) := by
              rw [Measure.real, hunion,
                measure_biUnion_finset hdisj (fun o _ ↦ hT (measurableSet_singleton o)),
                ENNReal.toReal_sum (fun o _ ↦ measure_ne_top μ _)]
              rfl
        _ = 1 := by
              rw [Measure.real, ProbabilityTheory.cond_apply_self hC0 hCtop, ENNReal.toReal_one]
    have hcard_ne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨o', ho'⟩)
    exact eq_inv_of_mul_eq_one_right (mul_comm (C.card : ℝ) _ ▸ hsum1)
  have hunion_δ : (⋃ o' ∈ C, (δ ∘ G_rv) ⁻¹' {o'}) = (δ ∘ G_rv) ⁻¹' (C : Set V) := by
    ext ω
    simp
  have hdisj_δ : (C : Set V).PairwiseDisjoint fun o' ↦ (δ ∘ G_rv) ⁻¹' {o'} := by
    intro o₁ _ o₂ _ hne
    refine Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ hne ?_
    exact (Set.mem_singleton_iff.mp hω₁).symm.trans (Set.mem_singleton_iff.mp hω₂)
  have hmeas_δ : ∀ o' ∈ C, MeasurableSet ((δ ∘ G_rv) ⁻¹' {o'}) :=
    fun o' _ ↦ (hδ.comp hG) (measurableSet_singleton o')
  rw [exact_hit_real_eq_sum_prior_mul C hT hG
    (indepFun_owner_graph_cond C.countable_toSet hT hG hinv hC0 hCtop) hC0 hCtop hδ]
  calc ∑ o' ∈ C, μ.real (T_rv ⁻¹' {o'}) * μ.real ((δ ∘ G_rv) ⁻¹' {o'})
      = ∑ o' ∈ C, (C.card : ℝ)⁻¹ * μ.real ((δ ∘ G_rv) ⁻¹' {o'}) := by
          refine Finset.sum_congr rfl fun o' ho' ↦ ?_
          rw [hprior_unif o' ho']
    _ = (C.card : ℝ)⁻¹ * ∑ o' ∈ C, μ.real ((δ ∘ G_rv) ⁻¹' {o'}) := by
          rw [← Finset.mul_sum]
    _ = (C.card : ℝ)⁻¹ * μ.real ((δ ∘ G_rv) ⁻¹' (C : Set V)) := by
          rw [Measure.real, ← hunion_δ, measure_biUnion_finset hdisj_δ hmeas_δ,
            ENNReal.toReal_sum (fun o' _ ↦ measure_ne_top μ _)]
          rfl

/-- Under a uniform prior on a finite candidate class $C$, no decision rule $\delta(G)$ exceeds
identification probability $1 / |C|$. -/
theorem decision_rule_exact_hit_le_inv_card_of_uniform {Ω V 𝒢 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace 𝒢]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} (C : Finset V)
    (hT : Measurable T_rv) (hG : Measurable G_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv (C : Set V))
    (hC0 : P (T_rv ⁻¹' (C : Set V)) ≠ 0) (hCtop : P (T_rv ⁻¹' (C : Set V)) ≠ ⊤)
    (hunif : ∀ o₁ ∈ C, ∀ o₂ ∈ C, P (T_rv ⁻¹' {o₁}) = P (T_rv ⁻¹' {o₂}))
    {δ : 𝒢 → V} (hδ : Measurable δ) :
    (P[|T_rv ⁻¹' (C : Set V)]).real {ω | δ (G_rv ω) = T_rv ω} ≤ (C.card : ℝ)⁻¹ := by
  rw [decision_rule_exact_hit_eq_inv_card_mul_of_uniform C hT hG hinv hC0 hCtop hunif hδ]
  let μ := P[|T_rv ⁻¹' (C : Set V)]
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hC0 hCtop
  have hle : μ.real ((δ ∘ G_rv) ⁻¹' (C : Set V)) ≤ 1 := by
    have h0 := measureReal_mono (subset_univ ((δ ∘ G_rv) ⁻¹' (C : Set V))) (measure_ne_top μ _)
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one] using h0
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) hle

private def nonuniformWitnessGraph : TypedGraph (Fin 4) Bool where
  graph :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      symm := ⟨fun u v h ↦ by omega⟩
      loopless := ⟨fun u h ↦ by omega⟩ }
  nodeType
    | 0 => false
    | 1 => false
    | 2 => true
    | 3 => true

private noncomputable def nonuniformSwap23 : TypedAut nonuniformWitnessGraph where
  toIso :=
    { toEquiv := Equiv.swap (2 : Fin 4) (3 : Fin 4)
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [nonuniformWitnessGraph, Equiv.swap_apply_def] }
  type_eq w := by
    fin_cases w <;>
      dsimp [Equiv.swap_apply_def, nonuniformWitnessGraph] <;>
      split_ifs <;> rfl

/-- Non-vacuity and non-uniformity witness for `isOrbitGraphInvariant_of_indistClass_equivariance`
and Corollary 2: on a 4-vertex typed graph with non-uniform owner prior (`1 / 3` vs `2 / 3`),
`isOrbitGraphInvariant_of_indistClass_equivariance` holds and yields zero conditional mutual
information. -/
theorem nonuniform_prior_zero_mutualInfo_witness :
    let _ : MeasurableSpace (Fin 3) := ⊤
    let _ : MeasurableSpace (Fin 4) := ⊤
    let _ : MeasurableSpace (TypedGraph (Fin 4) Bool) := ⊤
    ∃ (G₀ : TypedGraph (Fin 4) Bool) (e o₀ : Fin 4)
      (P : Measure (Fin 3)) (_ : IsProbabilityMeasure P)
      (T_rv : Fin 3 → Fin 4) (G_rv : Fin 3 → TypedGraph (Fin 4) Bool),
      P (T_rv ⁻¹' {2}) ≠ P (T_rv ⁻¹' {3}) ∧
      (2 : Fin 4) ∈ indistClass G₀ e o₀ ∧
      (3 : Fin 4) ∈ indistClass G₀ e o₀ ∧
      IsOrbitGraphInvariant P T_rv G_rv (indistClass G₀ e o₀) ∧
      InformationTheory.mutualInfoRV T_rv G_rv
        (P[|T_rv ⁻¹' indistClass G₀ e o₀]) = 0 := by
  let _ : MeasurableSpace (Fin 3) := ⊤
  let _ : MeasurableSpace (Fin 4) := ⊤
  let _ : MeasurableSpace (TypedGraph (Fin 4) Bool) := ⊤
  have : MeasurableSingletonClass (Fin 4) := ⟨fun _ ↦ trivial⟩
  let P : Measure (Fin 3) := (1 / 3 : ENNReal) • Measure.count
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let T_rv : Fin 3 → Fin 4 := fun i ↦ if i = 0 then 2 else 3
  let G_rv : Fin 3 → TypedGraph (Fin 4) Bool := fun _ ↦ nonuniformWitnessGraph
  let act : TypedAut nonuniformWitnessGraph →
      TypedGraph (Fin 4) Bool → TypedGraph (Fin 4) Bool :=
    fun φ G ↦ ⟨G.graph.comap φ.symm, fun w ↦ G.nodeType (φ.symm w)⟩
  have hact_fix : ∀ φ : TypedAut nonuniformWitnessGraph,
      act φ nonuniformWitnessGraph = nonuniformWitnessGraph := fun φ ↦ by
    ext a b
    · exact φ.symm.map_adj_iff (a := a) (b := b)
    · exact φ.symm.type_eq a
  have hmem2 : (2 : Fin 4) ∈ indistClass nonuniformWitnessGraph 0 2 :=
    self_mem_indistClass nonuniformWitnessGraph 0 2
  have hmem3 : (3 : Fin 4) ∈ indistClass nonuniformWitnessGraph 0 2 := by
    refine mem_indistClass_iff.mpr ⟨nonuniformSwap23, ?_, ?_⟩
    · simp only [mem_entityStab_iff]
      decide
    · simp only [nonuniformSwap23]
      decide
  have hinv : IsOrbitGraphInvariant P T_rv G_rv (indistClass nonuniformWitnessGraph 0 2) := by
    refine isOrbitGraphInvariant_of_indistClass_equivariance
      Measurable.of_discrete Measurable.of_discrete nonuniformWitnessGraph 0 2 act
      (measure_ne_top P _) ?_ ?_
    · intro φ _
      filter_upwards with ω
      exact hact_fix φ
    · intro φ _ o₁ _ o₂ _ _ ho₁_ne ho₂_ne
      have hmap₁ : (P[|T_rv ⁻¹' {o₁}]).map (fun ω ↦ act φ (G_rv ω)) =
          Measure.dirac nonuniformWitnessGraph := by
        have hfun : (fun ω ↦ act φ (G_rv ω)) = fun _ ↦ nonuniformWitnessGraph := by
          funext ω
          exact hact_fix φ
        rw [hfun, Measure.map_const]
        have huniv : P[|T_rv ⁻¹' {o₁}] Set.univ = 1 := by
          rw [ProbabilityTheory.cond_apply (Measurable.of_discrete (measurableSet_singleton o₁)),
            Set.inter_univ, ENNReal.inv_mul_cancel ho₁_ne (measure_ne_top P _)]
        rw [huniv, one_smul]
      have hmap₂ : (P[|T_rv ⁻¹' {o₂}]).map G_rv = Measure.dirac nonuniformWitnessGraph := by
        rw [Measure.map_const]
        have huniv : P[|T_rv ⁻¹' {o₂}] Set.univ = 1 := by
          rw [ProbabilityTheory.cond_apply (Measurable.of_discrete (measurableSet_singleton o₂)),
            Set.inter_univ, ENNReal.inv_mul_cancel ho₂_ne (measure_ne_top P _)]
        rw [huniv, one_smul]
      exact hmap₁.trans hmap₂.symm
  have hpre2 : T_rv ⁻¹' {2} = (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext i
    fin_cases i <;> simp [T_rv]
  have hpre3 : T_rv ⁻¹' {3} = (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext i
    fin_cases i <;> simp [T_rv]
  have hne : P (T_rv ⁻¹' {2}) ≠ P (T_rv ⁻¹' {3}) := by
    rw [hpre2, hpre3]
    simp only [P, smul_apply, smul_eq_mul, Measure.count_apply_finset,
      Finset.card_singleton, Finset.card_pair (by decide : (1 : Fin 3) ≠ 2),
      Nat.cast_one, Nat.cast_ofNat, mul_one]
    intro heq
    have hreal := congrArg ENNReal.toReal heq
    norm_num at hreal
  have hC0 : P (T_rv ⁻¹' indistClass nonuniformWitnessGraph 0 2) ≠ 0 := by
    intro h0
    have hsub : T_rv ⁻¹' {2} ⊆ T_rv ⁻¹' indistClass nonuniformWitnessGraph 0 2 :=
      Set.preimage_mono (Set.singleton_subset_iff.mpr hmem2)
    have h20 : P (T_rv ⁻¹' {2}) = 0 := measure_mono_null hsub h0
    rw [hpre2] at h20
    simp [P] at h20
  refine ⟨nonuniformWitnessGraph, 0, 2, P, hP_prob, T_rv, G_rv, hne, hmem2, hmem3, hinv, ?_⟩
  exact mutualInfo_owner_graph_cond_eq_zero ((Set.toFinite _).countable)
    Measurable.of_discrete Measurable.of_discrete hinv hC0 (measure_ne_top P _)

end PriorOptimality

section RandomFeatures

private lemma indepFun_prod_right_of_prod {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : ProbabilityTheory.IndepFun X Y μ)
    (hXYZ : ProbabilityTheory.IndepFun (fun ω ↦ (X ω, Y ω)) Z μ) :
    ProbabilityTheory.IndepFun X (fun ω ↦ (Y ω, Z ω)) μ := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hXY hXYZ ⊢
  intro S W hS hW
  let C_prod : Set (Set (β × γ)) :=
    Set.image2 (fun s t ↦ s ×ˢ t) {s : Set β | MeasurableSet s} {t : Set γ | MeasurableSet t}
  have hgen : (inferInstance : MeasurableSpace (β × γ)) = MeasurableSpace.generateFrom C_prod :=
    generateFrom_prod.symm
  have hpi : IsPiSystem C_prod := by
    rintro _ ⟨s₁, hs₁, t₁, ht₁, rfl⟩ _ ⟨s₂, hs₂, t₂, ht₂, rfl⟩ _
    exact ⟨s₁ ∩ s₂, hs₁.inter hs₂, t₁ ∩ t₂, ht₁.inter ht₂, Set.prod_inter_prod.symm⟩
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ W hW
  · simp
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    have hpre₁ : X ⁻¹' S ∩ (fun ω ↦ (Y ω, Z ω)) ⁻¹' (s ×ˢ t) =
        (fun ω ↦ (X ω, Y ω)) ⁻¹' (S ×ˢ s) ∩ Z ⁻¹' t := by
      ext ω
      simp [and_assoc]
    have hpre₂ : (fun ω ↦ (X ω, Y ω)) ⁻¹' (S ×ˢ s) = X ⁻¹' S ∩ Y ⁻¹' s := by
      ext ω
      simp
    have hpre₃ : (fun ω ↦ (Y ω, Z ω)) ⁻¹' (s ×ˢ t) =
        (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.univ ×ˢ s) ∩ Z ⁻¹' t := by
      ext ω
      simp
    have hpre₄ : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.univ ×ˢ s) = Y ⁻¹' s := by
      ext ω
      simp
    rw [hpre₁, hXYZ (S ×ˢ s) t (hS.prod hs) ht, hpre₂, hXY S s hS hs,
      hpre₃, hXYZ (Set.univ ×ˢ s) t (MeasurableSet.univ.prod hs) ht, hpre₄, mul_assoc]
  · intro U hU hU_eq
    have hYZ : Measurable (fun ω ↦ (Y ω, Z ω)) := hY.prodMk hZ
    have hcompl₁ : X ⁻¹' S ∩ (fun ω ↦ (Y ω, Z ω)) ⁻¹' Uᶜ =
        X ⁻¹' S \ (X ⁻¹' S ∩ (fun ω ↦ (Y ω, Z ω)) ⁻¹' U) := by
      ext ω
      simp
    have hcompl₂ : (fun ω ↦ (Y ω, Z ω)) ⁻¹' Uᶜ = Set.univ \ (fun ω ↦ (Y ω, Z ω)) ⁻¹' U := by
      ext ω
      simp
    rw [hcompl₁, hcompl₂,
      measure_sdiff inter_subset_left ((hX hS).inter (hYZ hU)).nullMeasurableSet
        (measure_ne_top μ _),
      measure_sdiff (subset_univ _) (hYZ hU).nullMeasurableSet (measure_ne_top μ _),
      ENNReal.mul_sub (fun _ _ ↦ measure_ne_top μ _), measure_univ, mul_one, hU_eq]
  · intro f hdisj hf_meas hf_eq
    have hYZ : Measurable (fun ω ↦ (Y ω, Z ω)) := hY.prodMk hZ
    rw [Set.preimage_iUnion, Set.inter_iUnion, measure_iUnion, measure_iUnion,
      ← ENNReal.tsum_mul_left]
    · exact tsum_congr hf_eq
    · intro i j hij
      exact (hdisj hij).preimage _
    · intro i
      exact hYZ (hf_meas i)
    · intro i j hij
      exact Disjoint.mono inter_subset_right inter_subset_right ((hdisj hij).preimage _)
    · intro i
      exact (hX hS).inter (hYZ (hf_meas i))

/-- **Section 10 (Random features and positional encodings)**: if random node features or
transductive node-ID embeddings $Z$ are independent of $(T, G)$ conditional on $T \in C$, then
$T$ remains independent of the augmented observation $(G, Z)$ under $P(\cdot \mid T \in C)$. -/
theorem indepFun_owner_graph_with_randomFeatures {Ω V 𝒢 α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace 𝒢] [MeasurableSpace α]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} {Z_rv : Ω → α} {C : Set V}
    (hC_count : C.Countable) (hT : Measurable T_rv) (hG : Measurable G_rv) (hZ : Measurable Z_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv C)
    (hC0 : P (T_rv ⁻¹' C) ≠ 0) (hCtop : P (T_rv ⁻¹' C) ≠ ⊤)
    (hZ_indep : ProbabilityTheory.IndepFun (fun ω ↦ (T_rv ω, G_rv ω)) Z_rv (P[|T_rv ⁻¹' C])) :
    ProbabilityTheory.IndepFun T_rv (fun ω ↦ (G_rv ω, Z_rv ω)) (P[|T_rv ⁻¹' C]) := by
  have : IsProbabilityMeasure (P[|T_rv ⁻¹' C]) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hC0 hCtop
  exact indepFun_prod_right_of_prod hT hG hZ
    (indepFun_owner_graph_cond hC_count hT hG hinv hC0 hCtop) hZ_indep

/-- **Section 10 (Zero mutual information with independent features)**: augmenting the observed
graph $G$ with independent random features or node-ID embeddings $Z$ adds no mutual information
about the concealed owner $T$: $I(T; (G, Z) \mid T \in C) = 0$. -/
theorem mutualInfo_owner_graph_with_randomFeatures_eq_zero {Ω V 𝒢 α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace 𝒢] [MeasurableSpace α]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} {Z_rv : Ω → α} {C : Set V}
    (hC_count : C.Countable) (hT : Measurable T_rv) (hG : Measurable G_rv) (hZ : Measurable Z_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv C)
    (hC0 : P (T_rv ⁻¹' C) ≠ 0) (hCtop : P (T_rv ⁻¹' C) ≠ ⊤)
    (hZ_indep : ProbabilityTheory.IndepFun (fun ω ↦ (T_rv ω, G_rv ω)) Z_rv (P[|T_rv ⁻¹' C])) :
    InformationTheory.mutualInfoRV T_rv (fun ω ↦ (G_rv ω, Z_rv ω)) (P[|T_rv ⁻¹' C]) = 0 := by
  have : IsProbabilityMeasure (P[|T_rv ⁻¹' C]) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hC0 hCtop
  rw [InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
    hT.aemeasurable (hG.prodMk hZ).aemeasurable]
  exact indepFun_owner_graph_with_randomFeatures hC_count hT hG hZ hinv hC0 hCtop hZ_indep

/-- **Section 10 (Prior optimality with independent features)**: any measurable decision rule
$\delta(G, Z)$ using both the observed graph and independent random features / node-ID embeddings
remains independent of $T$ under $P(\cdot \mid T \in C)$. -/
theorem augmented_decision_rule_indep_owner {Ω V 𝒢 α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace 𝒢] [MeasurableSpace α]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} {Z_rv : Ω → α} {C : Set V}
    (hC_count : C.Countable) (hT : Measurable T_rv) (hG : Measurable G_rv) (hZ : Measurable Z_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv C)
    (hC0 : P (T_rv ⁻¹' C) ≠ 0) (hCtop : P (T_rv ⁻¹' C) ≠ ⊤)
    (hZ_indep : ProbabilityTheory.IndepFun (fun ω ↦ (T_rv ω, G_rv ω)) Z_rv (P[|T_rv ⁻¹' C]))
    {δ : 𝒢 × α → V} (hδ : Measurable δ) :
    ProbabilityTheory.IndepFun T_rv (fun ω ↦ δ (G_rv ω, Z_rv ω)) (P[|T_rv ⁻¹' C]) :=
  (indepFun_owner_graph_with_randomFeatures hC_count hT hG hZ hinv hC0 hCtop hZ_indep).comp
    measurable_id hδ

/-- **Section 10 (No augmented decision rule beats the prior)**: augmenting $G$ with independent
random features or node-ID embeddings $Z$ leaves the exact-identification ceiling unchanged at
$\max_{o' \in C} P(T = o' \mid T \in C)$. -/
theorem augmented_decision_rule_exact_hit_le_prior_max {Ω V 𝒢 α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace 𝒢] [MeasurableSpace α]
    {P : Measure Ω} {T_rv : Ω → V} {G_rv : Ω → 𝒢} {Z_rv : Ω → α}
    (C : Finset V) (hC_ne : C.Nonempty)
    (hT : Measurable T_rv) (hG : Measurable G_rv) (hZ : Measurable Z_rv)
    (hinv : IsOrbitGraphInvariant P T_rv G_rv (C : Set V))
    (hC0 : P (T_rv ⁻¹' (C : Set V)) ≠ 0) (hCtop : P (T_rv ⁻¹' (C : Set V)) ≠ ⊤)
    (hZ_indep : ProbabilityTheory.IndepFun (fun ω ↦ (T_rv ω, G_rv ω)) Z_rv
      (P[|T_rv ⁻¹' (C : Set V)]))
    {δ : 𝒢 × α → V} (hδ : Measurable δ) :
    (P[|T_rv ⁻¹' (C : Set V)]).real {ω | δ (G_rv ω, Z_rv ω) = T_rv ω} ≤
      C.sup' hC_ne (fun o' ↦ (P[|T_rv ⁻¹' (C : Set V)]).real (T_rv ⁻¹' {o'})) :=
  exact_hit_le_prior_max_of_indepFun C hC_ne hT (hG.prodMk hZ)
    (indepFun_owner_graph_with_randomFeatures C.countable_toSet hT hG hZ hinv hC0 hCtop hZ_indep)
    hC0 hCtop hδ

end RandomFeatures

end Papers.arxiv_2609_26171
