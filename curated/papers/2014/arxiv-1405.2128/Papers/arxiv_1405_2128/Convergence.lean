module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohao Cai, "Variational Image
   Segmentation Model Coupled with Image Restoration Achievements", arXiv:1405.2128 (v1),
   https://arxiv.org/abs/1405.2128. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_1405_2128.Algorithm
public import Papers.arxiv_1405_2128.AlternatingMin
public import Papers.arxiv_1405_2128.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Section 4: Convergence of the Coupled Alternating Minimization Algorithm

This module formalizes the convergence analysis for the discrete coupled variational
segmentation and restoration algorithm (Theorem 4 of Xiaohao Cai, *Variational Image
Segmentation Model Coupled with Image Restoration Achievements*, `arXiv:1405.2128v1`),
using standard Lean axioms:

1. **Continuity, nonnegativity, and compactness of the discrete model** (`isClosed_discreteSimplex`,
   `isCompact_discreteSimplex`, `continuous_discreteEnergy`, `discreteEnergy_nonneg`, and the
   structural bridge `IsAMAlgSeq.toThreeBlockAMSeq` connecting Algorithm 1 to the abstract
   three-block alternating minimization iteration).
2. **Unconditional full-sequence convergence** (`am_alg_tendsto_isPartialMinimizer`): if the
   entire iterate sequence converges, its limit is a partial minimizer of the discrete model.
3. **Counterexamples to the literal subsequence claim** (`counterexample_am_cong_our_unbounded`
   and `counterexample_am_cong_our_nonconvex`):
   - With smooth strictly convex nonnegative fidelity `Φ(g) = exp(-g_0)` and unconstrained `c`,
     Algorithm 1 can produce an unbounded strictly increasing sequence with no convergent
     subsequence.
   - With continuous nonnegative nonconvex fidelity `Φ`, Algorithm 1 can cycle periodically with
     a convergent subsequence whose limit fails partial minimality in `c`.
4. **Sharp convergence theorems** (`discreteEnergy_strictConvex_g`, `am_alg_convergence_box`,
   and `am_alg_convergence_coercive`): assuming `Φ` is continuous, convex, and nonnegative with
   full observation (`ω ≡ 1`), boundedness of iterates, existence of convergent subsequences,
   and partial minimality of every convergent subsequence limit hold either when `Cset` is
   compact or when `Φ` is coercive and the `c`-update uses the closed-form mean on active phases.
5. **Joint non-vacuity witnesses** (`am_alg_convergence_box_witness` and
   `am_alg_convergence_coercive_witness`): explicit verification of all hypotheses on a
   two-phase, two-pixel Gaussian model.
-/

public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_1405_2128

/-! ### Continuity, Nonnegativity, and Compactness of the Discrete Model -/

section DiscreteModelProperties

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a
      exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The discrete simplex constraint set is closed in `(Fin K → Fin N → ℝ)`. -/
theorem isClosed_discreteSimplex (K N : ℕ) : IsClosed (discreteSimplex K N) := by
  have heq : discreteSimplex K N =
      (⋂ (i : Fin K) (j : Fin N), {u : Fin K → Fin N → ℝ | (0 : ℝ) ≤ u i j}) ∩
        (⋂ j : Fin N, {u : Fin K → Fin N → ℝ | ∑ i : Fin K, u i j = 1}) := by
    ext u
    simp only [mem_discreteSimplex_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  · refine isClosed_iInter fun j ↦ ?_
    refine isClosed_eq ?_ continuous_const
    exact continuous_sum_finset Finset.univ fun i _ ↦
      (continuous_apply j).comp (continuous_apply i)

/-- The discrete simplex constraint set is compact in `(Fin K → Fin N → ℝ)`. -/
theorem isCompact_discreteSimplex (K N : ℕ) : IsCompact (discreteSimplex K N) := by
  let B : Set (Fin K → Fin N → ℝ) :=
    Set.pi Set.univ fun _ : Fin K ↦ Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : discreteSimplex K N ⊆ B := by
    intro u hu i _ j _
    rcases mem_discreteSimplex_iff.mp hu with ⟨hnonneg, hsum⟩
    refine ⟨hnonneg i j, ?_⟩
    rw [← hsum j]
    exact Finset.single_le_sum (fun l _ ↦ hnonneg l j) (Finset.mem_univ i)
  exact hB.of_isClosed_subset (isClosed_discreteSimplex K N) hsub

/-- The discrete anisotropic total variation is always nonnegative. -/
theorem discreteTV_nonneg {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (u : Fin K → Fin N → ℝ) : 0 ≤ discreteTV D u := by
  rw [discreteTV_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The discrete segmentation fidelity is nonnegative on the simplex for nonnegative masks. -/
theorem discreteSegFidelity_nonneg {K N : ℕ} {ω : Fin N → ℝ} {u : Fin K → Fin N → ℝ}
    (c : Fin K → ℝ) (g : Fin N → ℝ) (hω : ∀ j, 0 ≤ ω j) (hu : u ∈ discreteSimplex K N) :
    0 ≤ discreteSegFidelity ω u c g := by
  rw [discreteSegFidelity_def]
  have hu0 := (mem_discreteSimplex_iff.mp hu).1
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (hω j)) (hu0 i j)

/-- Joint continuity of the discrete coupled energy in `(u, c, g)` whenever `Φ` is continuous. -/
theorem continuous_discreteEnergy {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (μ lam : ℝ) {Φ : (Fin N → ℝ) → ℝ} (hΦ : Continuous Φ) (ω : Fin N → ℝ) :
    Continuous (fun p : (Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ) ↦
      discreteEnergy D μ lam Φ ω p.1 p.2.1 p.2.2) := by
  have heq :
      (fun p : (Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ) ↦
          discreteEnergy D μ lam Φ ω p.1 p.2.1 p.2.2) =
        fun p ↦ μ * Φ p.2.2 +
          lam * (∑ i : Fin K, ∑ j : Fin N, (p.2.2 j - p.2.1 i) ^ 2 * ω j * p.1 i j) +
          ∑ i : Fin K, ∑ e : Fin M, |D (p.1 i) e| := by
    funext p
    rw [discreteEnergy_def, discreteSegFidelity_def, discreteTV_def]
  rw [heq]
  have h1 : Continuous (fun p : (Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ) ↦
      μ * Φ p.2.2) :=
    continuous_const.mul (hΦ.comp (continuous_snd.comp continuous_snd))
  have h2 : Continuous (fun p : (Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ) ↦
      lam * (∑ i : Fin K, ∑ j : Fin N, (p.2.2 j - p.2.1 i) ^ 2 * ω j * p.1 i j)) := by
    refine continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦
      continuous_sum_finset Finset.univ fun j _ ↦ ?_)
    have hg : Continuous (fun p : (Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ) ↦ p.2.2 j) :=
      (continuous_apply j).comp (continuous_snd.comp continuous_snd)
    have hc : Continuous (fun p : (Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ) ↦ p.2.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    have hu : Continuous (fun p : (Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ) ↦ p.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    exact (((hg.sub hc).pow 2).mul continuous_const).mul hu
  have h3 : Continuous (fun p : (Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ) ↦
      ∑ i : Fin K, ∑ e : Fin M, |D (p.1 i) e|) := by
    have hD : Continuous D := D.continuous_of_finiteDimensional
    refine continuous_sum_finset Finset.univ fun i _ ↦
      continuous_sum_finset Finset.univ fun e _ ↦ ?_
    exact continuous_abs.comp
      ((continuous_apply e).comp (hD.comp ((continuous_apply i).comp continuous_fst)))
  exact (h1.add h2).add h3

/-- Nonnegativity of the discrete coupled energy on the simplex for nonnegative parameters,
fidelity, and mask. -/
theorem discreteEnergy_nonneg {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    {μ lam : ℝ} {Φ : (Fin N → ℝ) → ℝ} {ω : Fin N → ℝ}
    {u : Fin K → Fin N → ℝ} {c : Fin K → ℝ} {g : Fin N → ℝ}
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (hΦ : ∀ g', 0 ≤ Φ g') (hω : ∀ j, 0 ≤ ω j)
    (hu : u ∈ discreteSimplex K N) :
    0 ≤ discreteEnergy D μ lam Φ ω u c g := by
  rw [discreteEnergy_def]
  have h1 : 0 ≤ μ * Φ g := mul_nonneg hμ (hΦ g)
  have h2 : 0 ≤ lam * discreteSegFidelity ω u c g :=
    mul_nonneg hlam (discreteSegFidelity_nonneg c g hω hu)
  have h3 : 0 ≤ discreteTV D u := discreteTV_nonneg D u
  linarith

/-- Shifting an Algorithm 1 iterate sequence by one step produces a three-block alternating
minimization sequence with blocks `(u, c, g)`. -/
theorem IsAMAlgSeq.toThreeBlockAMSeq {K N M : ℕ}
    {D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {μ lam : ℝ}
    {Φ : (Fin N → ℝ) → ℝ} {ω : Fin N → ℝ} {Cset : Set (Fin K → ℝ)}
    {u : ℕ → Fin K → Fin N → ℝ} {c : ℕ → Fin K → ℝ} {g : ℕ → Fin N → ℝ}
    (h : IsAMAlgSeq D μ lam Φ ω Cset u c g) :
    IsThreeBlockAMSeq (discreteEnergy D μ lam Φ ω) (discreteSimplex K N) Cset Set.univ
      (fun k ↦ u (k + 1)) (fun k ↦ c (k + 1)) (fun k ↦ g (k + 1)) where
  mem_x k := h.mem_u (k + 1)
  mem_y k := h.mem_c (k + 1)
  mem_z _ := Set.mem_univ _
  min_x k := h.min_u k
  min_z k := h.min_g (k + 1)
  min_y k := h.min_c (k + 1)

end DiscreteModelProperties

/-! ### Unconditional Full-Sequence Convergence -/

section FullSequenceConvergence

/-- If the entire sequence generated by the discrete alternating minimization algorithm converges
to `(uStar, cStar, gStar)` with `Cset` closed and `Φ` continuous, then `(uStar, cStar, gStar)` is
a partial minimizer of the discrete energy. -/
theorem am_alg_tendsto_isPartialMinimizer {K N M : ℕ}
    {D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {μ lam : ℝ}
    {Φ : (Fin N → ℝ) → ℝ} {ω : Fin N → ℝ} {Cset : Set (Fin K → ℝ)}
    {u : ℕ → Fin K → Fin N → ℝ} {c : ℕ → Fin K → ℝ} {g : ℕ → Fin N → ℝ}
    (hC : IsClosed Cset) (hΦ : Continuous Φ)
    (h : IsAMAlgSeq D μ lam Φ ω Cset u c g)
    {uStar : Fin K → Fin N → ℝ} {cStar : Fin K → ℝ} {gStar : Fin N → ℝ}
    (hlim : Tendsto (fun k ↦ (u k, c k, g k)) atTop (𝓝 (uStar, cStar, gStar))) :
    (uStar, cStar, gStar) ∈ discretePartialMinimizers D μ lam Φ ω Cset := by
  have hlimShift :
      Tendsto (fun k ↦ (u (k + 1), c (k + 1), g (k + 1))) atTop (𝓝 (uStar, cStar, gStar)) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  exact mem_discretePartialMinimizers_iff.mpr <|
    am_tendsto_isPartialMinimizer (isClosed_discreteSimplex K N) hC isClosed_univ
      (continuous_discreteEnergy D μ lam hΦ ω) h.toThreeBlockAMSeq hlimShift

end FullSequenceConvergence

/-! ### Counterexamples Disproving the Literal Subsequence Statement -/

section CounterexampleUnbounded

private noncomputable def ce1Phi (g : Fin 1 → ℝ) : ℝ :=
  Real.exp (-(g 0))

private lemma exists_expStep (c₀ : ℝ) : ∃ t : ℝ, 2 * (t - c₀) = Real.exp (-t) := by
  let h : ℝ → ℝ := fun t ↦ 2 * (t - c₀) - Real.exp (-t)
  have hcont : ContinuousOn h (Set.Icc c₀ (c₀ + Real.exp (-c₀))) := by
    have hc : Continuous h :=
      (continuous_const.mul (continuous_id.sub continuous_const)).sub
        (Real.continuous_exp.comp continuous_neg)
    exact hc.continuousOn
  have hle : c₀ ≤ c₀ + Real.exp (-c₀) := by
    linarith [Real.exp_pos (-c₀)]
  have hleft : h c₀ ≤ 0 := by
    dsimp [h]
    linarith [Real.exp_pos (-c₀)]
  have hright : 0 ≤ h (c₀ + Real.exp (-c₀)) := by
    dsimp [h]
    have hexp_le : Real.exp (-(c₀ + Real.exp (-c₀))) ≤ Real.exp (-c₀) := by
      apply Real.exp_le_exp.mpr
      linarith [Real.exp_pos (-c₀)]
    linarith [Real.exp_pos (-c₀)]
  have hmem : (0 : ℝ) ∈ Set.Icc (h c₀) (h (c₀ + Real.exp (-c₀))) := ⟨hleft, hright⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hcont hmem
  exact ⟨t, sub_eq_zero.mp ht⟩

private noncomputable def expStep (c₀ : ℝ) : ℝ :=
  Classical.choose (exists_expStep c₀)

private lemma expStep_spec (c₀ : ℝ) :
    2 * (expStep c₀ - c₀) = Real.exp (-(expStep c₀)) :=
  Classical.choose_spec (exists_expStep c₀)

private lemma expStep_gt (c₀ : ℝ) : c₀ < expStep c₀ := by
  have hspec := expStep_spec c₀
  linarith [Real.exp_pos (-(expStep c₀))]

private lemma expStep_min (c₀ t : ℝ) :
    Real.exp (-(expStep c₀)) + (expStep c₀ - c₀) ^ 2 ≤ Real.exp (-t) + (t - c₀) ^ 2 := by
  set tStar := expStep c₀
  have hspec : 2 * (tStar - c₀) = Real.exp (-tStar) := expStep_spec c₀
  have hexp : Real.exp (-tStar) * (tStar - t + 1) ≤ Real.exp (-t) := by
    have h1 := Real.add_one_le_exp (tStar - t)
    have h2 : Real.exp (-tStar) * (tStar - t + 1) ≤ Real.exp (-tStar) * Real.exp (tStar - t) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-tStar)).le
    rw [← Real.exp_add] at h2
    have hring : -tStar + (tStar - t) = -t := by ring
    rwa [hring] at h2
  have hexp' : 2 * (tStar - c₀) * (tStar - t) + Real.exp (-tStar) ≤ Real.exp (-t) := by
    rw [hspec]
    linarith
  nlinarith [sq_nonneg (t - tStar)]

private noncomputable def ce1Scalar : ℕ → ℝ
  | 0 => 0
  | k + 1 => expStep (ce1Scalar k)

private def ce1U (_ : ℕ) : Fin 1 → Fin 1 → ℝ :=
  fun _ _ ↦ 1

private noncomputable def ce1C (k : ℕ) : Fin 1 → ℝ :=
  fun _ ↦ ce1Scalar k

private noncomputable def ce1G (k : ℕ) : Fin 1 → ℝ :=
  fun _ ↦ ce1Scalar k

private lemma ce1Scalar_lt_succ (k : ℕ) : ce1Scalar k < ce1Scalar (k + 1) :=
  expStep_gt (ce1Scalar k)

private lemma ce1Scalar_strictMono : StrictMono ce1Scalar :=
  strictMono_nat_of_lt_succ ce1Scalar_lt_succ

private lemma ce1Scalar_unbounded (B : ℝ) : ∃ k : ℕ, B < ce1Scalar k := by
  by_contra h
  push Not at h
  have hbdd : BddAbove (Set.range ce1Scalar) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact h k
  have hlim : Tendsto ce1Scalar atTop (𝓝 (⨆ k, ce1Scalar k)) :=
    tendsto_atTop_ciSup ce1Scalar_strictMono.monotone hbdd
  set L : ℝ := ⨆ k, ce1Scalar k
  have hlimShift : Tendsto (fun k ↦ ce1Scalar (k + 1)) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hLHS : Tendsto (fun k ↦ 2 * (ce1Scalar (k + 1) - ce1Scalar k)) atTop
      (𝓝 (2 * (L - L))) :=
    (hlimShift.sub hlim).const_mul 2
  have hRHS : Tendsto (fun k ↦ Real.exp (-(ce1Scalar (k + 1)))) atTop (𝓝 (Real.exp (-L))) :=
    (Real.continuous_exp.comp continuous_neg).tendsto L |>.comp hlimShift
  have heq : (fun k ↦ 2 * (ce1Scalar (k + 1) - ce1Scalar k)) =
      fun k ↦ Real.exp (-(ce1Scalar (k + 1))) := by
    funext k
    exact expStep_spec (ce1Scalar k)
  rw [heq] at hLHS
  have h0 : Real.exp (-L) = 0 := by
    have huniq := tendsto_nhds_unique hRHS hLHS
    linarith
  linarith [Real.exp_pos (-L)]

private lemma ce1_discreteTV_zero (u : Fin 1 → Fin 1 → ℝ) :
    discreteTV (forwardDiff1D 1) u = 0 := by
  rw [discreteTV_def, Fin.sum_univ_one, Fin.sum_univ_one, forwardDiff1D_apply]
  simp

private lemma ce1_discreteEnergy_eval (u : Fin 1 → Fin 1 → ℝ) (c g : Fin 1 → ℝ) :
    discreteEnergy (forwardDiff1D 1) 1 1 ce1Phi (fun _ ↦ 1) u c g =
      Real.exp (-(g 0)) + (g 0 - c 0) ^ 2 * u 0 0 := by
  rw [discreteEnergy_def, discreteSegFidelity_def, ce1_discreteTV_zero, ce1Phi]
  simp only [Fin.sum_univ_one, one_mul, mul_one, add_zero]

private lemma ce1_isAMAlgSeq :
    IsAMAlgSeq (forwardDiff1D 1) 1 1 ce1Phi (fun _ ↦ 1) Set.univ ce1U ce1C ce1G where
  mem_u _ := by
    rw [mem_discreteSimplex_iff]
    exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [ce1U]⟩
  mem_c _ := Set.mem_univ _
  min_g k g' _ := by
    change discreteEnergy (forwardDiff1D 1) 1 1 ce1Phi (fun _ ↦ 1)
        (ce1U k) (ce1C k) (ce1G (k + 1)) ≤
      discreteEnergy (forwardDiff1D 1) 1 1 ce1Phi (fun _ ↦ 1) (ce1U k) (ce1C k) g'
    rw [ce1_discreteEnergy_eval, ce1_discreteEnergy_eval]
    simp only [ce1U, ce1C, ce1G, ce1Scalar, mul_one]
    exact expStep_min (ce1Scalar k) (g' 0)
  min_c k c' _ := by
    change discreteEnergy (forwardDiff1D 1) 1 1 ce1Phi (fun _ ↦ 1) (ce1U k) (ce1C (k + 1))
        (ce1G (k + 1)) ≤
      discreteEnergy (forwardDiff1D 1) 1 1 ce1Phi (fun _ ↦ 1) (ce1U k) c' (ce1G (k + 1))
    rw [ce1_discreteEnergy_eval, ce1_discreteEnergy_eval]
    simp only [ce1U, ce1C, ce1G, mul_one, sub_self]
    nlinarith [sq_nonneg (ce1Scalar (k + 1) - c' 0)]
  min_u k u' _ := by
    change discreteEnergy (forwardDiff1D 1) 1 1 ce1Phi (fun _ ↦ 1) (ce1U (k + 1)) (ce1C (k + 1))
        (ce1G (k + 1)) ≤
      discreteEnergy (forwardDiff1D 1) 1 1 ce1Phi (fun _ ↦ 1) u' (ce1C (k + 1)) (ce1G (k + 1))
    rw [ce1_discreteEnergy_eval, ce1_discreteEnergy_eval]
    simp only [ce1C, ce1G, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero, le_refl]

/-- Counterexample showing that without compactness of `Cset` or coercivity of `Φ`, the discrete
alternating minimization algorithm can generate an unbounded sequence with no convergent
subsequence, even when `Φ` is smooth, convex, and strictly positive on a single-pixel domain. -/
theorem counterexample_am_cong_our_unbounded :
    ∃ (Φ : (Fin 1 → ℝ) → ℝ)
      (u : ℕ → Fin 1 → Fin 1 → ℝ) (c : ℕ → Fin 1 → ℝ) (g : ℕ → Fin 1 → ℝ),
      Continuous Φ ∧
      ConvexOn ℝ Set.univ Φ ∧
      (∀ g', 0 ≤ Φ g') ∧
      IsAMAlgSeq (forwardDiff1D 1) 1 1 Φ (fun _ ↦ 1) Set.univ u c g ∧
      (∀ k, c k 0 < c (k + 1) 0) ∧
      (∀ B : ℝ, ∃ k, B < c k 0) ∧
      ¬ ∃ (φ : ℕ → ℕ), StrictMono φ ∧
        ∃ p, Tendsto (fun i ↦ (u (φ i), c (φ i), g (φ i))) atTop (𝓝 p) := by
  refine ⟨ce1Phi, ce1U, ce1C, ce1G, ?_, ?_, ?_, ce1_isAMAlgSeq,
    ce1Scalar_lt_succ, ce1Scalar_unbounded, ?_⟩
  · exact Real.continuous_exp.comp (continuous_neg.comp (continuous_apply 0))
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change Real.exp (-((a • x + b • y) 0)) ≤ a * Real.exp (-(x 0)) + b * Real.exp (-(y 0))
    have hlin : -((a • x + b • y) 0) = a * (-(x 0)) + b * (-(y 0)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  · intro g'
    exact (Real.exp_pos _).le
  · rintro ⟨φ, hφ, p, hlim⟩
    have hcLim : Tendsto (fun i ↦ ce1Scalar (φ i)) atTop (𝓝 (p.2.1 0)) :=
      ((continuous_apply (0 : Fin 1)).comp (continuous_fst.comp continuous_snd) |>.tendsto _).comp
        hlim
    have hev : ∀ᶠ i in atTop, ce1Scalar (φ i) < p.2.1 0 + 1 :=
      hcLim.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    obtain ⟨k, hk⟩ := ce1Scalar_unbounded (p.2.1 0 + 1)
    have hle : ce1Scalar k ≤ ce1Scalar (φ (max k N)) :=
      ce1Scalar_strictMono.monotone ((le_max_left k N).trans (hφ.id_le (max k N)))
    have hlt : ce1Scalar (φ (max k N)) < p.2.1 0 + 1 := hN (max k N) (le_max_right k N)
    linarith

end CounterexampleUnbounded

section CounterexampleNonconvex

private def ce2Phi (g : Fin 2 → ℝ) : ℝ :=
  max 0 (max (4 - 2 * (g 0) ^ 2 - 2 * (g 1) ^ 2) (2 - 2 * (g 0) ^ 2 - 2 * (g 1 - 1) ^ 2))

private def ce2U0 : Fin 2 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1]]

private def ce2U1 : Fin 2 → Fin 2 → ℝ :=
  ![![1, 1], ![0, 0]]

private def ce2C0 : Fin 2 → ℝ :=
  ![0, 1]

private def ce2G0 : Fin 2 → ℝ :=
  ![-1, 1]

private def ce2G1 : Fin 2 → ℝ :=
  ![0, 1]

private def ce2U (k : ℕ) : Fin 2 → Fin 2 → ℝ :=
  if Even k then ce2U0 else ce2U1

private def ce2C (_ : ℕ) : Fin 2 → ℝ :=
  ce2C0

private def ce2G (k : ℕ) : Fin 2 → ℝ :=
  if Even k then ce2G0 else ce2G1

private lemma ce2_discreteTV_eval (u : Fin 2 → Fin 2 → ℝ) :
    discreteTV (forwardDiff1D 2) u = |u 0 1 - u 0 0| + |u 1 1 - u 1 0| := by
  rw [discreteTV_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [forwardDiff1D_apply]

private lemma ce2_discreteSegFidelity_eval (u : Fin 2 → Fin 2 → ℝ) (c g : Fin 2 → ℝ) :
    discreteSegFidelity (fun _ ↦ 1) u c g =
      (g 0 - c 0) ^ 2 * u 0 0 + (g 1 - c 0) ^ 2 * u 0 1 +
        ((g 0 - c 1) ^ 2 * u 1 0 + (g 1 - c 1) ^ 2 * u 1 1) := by
  rw [discreteSegFidelity_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [mul_one]

private lemma ce2Phi_g0 : ce2Phi ce2G0 = 0 := by
  unfold ce2Phi ce2G0
  norm_num

private lemma ce2Phi_g1 : ce2Phi ce2G1 = 2 := by
  unfold ce2Phi ce2G1
  norm_num

private lemma ce2_isAMAlgSeq :
    IsAMAlgSeq (forwardDiff1D 2) 1 2 ce2Phi (fun _ ↦ 1) Set.univ ce2U ce2C ce2G where
  mem_u k := by
    rw [mem_discreteSimplex_iff]
    unfold ce2U
    split_ifs
    · refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [ce2U0]
      · fin_cases j <;> simp [ce2U0, Fin.sum_univ_two]
    · refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [ce2U1]
      · fin_cases j <;> simp [ce2U1, Fin.sum_univ_two]
  mem_c _ := Set.mem_univ _
  min_g k g' _ := by
    change discreteEnergy (forwardDiff1D 2) 1 2 ce2Phi (fun _ ↦ 1)
        (ce2U k) (ce2C k) (ce2G (k + 1)) ≤
      discreteEnergy (forwardDiff1D 2) 1 2 ce2Phi (fun _ ↦ 1) (ce2U k) (ce2C k) g'
    rw [discreteEnergy_def, discreteEnergy_def, ce2_discreteSegFidelity_eval,
      ce2_discreteSegFidelity_eval]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hk
      have hphi_ge : 2 - 2 * (g' 0) ^ 2 - 2 * (g' 1 - 1) ^ 2 ≤ ce2Phi g' :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      simp only [ce2U, ce2C, ce2G, hk, hk1, ↓reduceIte, ce2Phi_g1]
      simp only [ce2U0, ce2C0, ce2G1, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · have hk1 : Even (k + 1) := by
        rw [Nat.even_add_one]
        exact hk
      have hphi_ge : 4 - 2 * (g' 0) ^ 2 - 2 * (g' 1) ^ 2 ≤ ce2Phi g' :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      simp only [ce2U, ce2C, ce2G, hk, hk1, ↓reduceIte, ce2Phi_g0]
      simp only [ce2U1, ce2C0, ce2G0, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  min_c k c' _ := by
    change discreteEnergy (forwardDiff1D 2) 1 2 ce2Phi (fun _ ↦ 1)
        (ce2U k) (ce2C (k + 1)) (ce2G (k + 1)) ≤
      discreteEnergy (forwardDiff1D 2) 1 2 ce2Phi (fun _ ↦ 1) (ce2U k) c' (ce2G (k + 1))
    rw [discreteEnergy_def, discreteEnergy_def, ce2_discreteSegFidelity_eval,
      ce2_discreteSegFidelity_eval]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hk
      simp only [ce2U, ce2C, ce2G, hk, hk1, ↓reduceIte]
      simp only [ce2U0, ce2C0, ce2G1, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (c' 0), sq_nonneg (1 - c' 1)]
    · have hk1 : Even (k + 1) := by
        rw [Nat.even_add_one]
        exact hk
      simp only [ce2U, ce2C, ce2G, hk, hk1, ↓reduceIte]
      simp only [ce2U1, ce2C0, ce2G0, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (c' 0)]
  min_u k u' hu' := by
    change discreteEnergy (forwardDiff1D 2) 1 2 ce2Phi (fun _ ↦ 1)
        (ce2U (k + 1)) (ce2C (k + 1)) (ce2G (k + 1)) ≤
      discreteEnergy (forwardDiff1D 2) 1 2 ce2Phi (fun _ ↦ 1) u' (ce2C (k + 1)) (ce2G (k + 1))
    rcases mem_discreteSimplex_iff.mp hu' with ⟨hu0, husum⟩
    have hs0 : u' 0 0 + u' 1 0 = 1 := by simpa [Fin.sum_univ_two] using husum 0
    have hs1 : u' 0 1 + u' 1 1 = 1 := by simpa [Fin.sum_univ_two] using husum 1
    have ha1 : u' 0 0 ≤ 1 := by linarith [hu0 1 0]
    have habs_pos : u' 0 0 - u' 0 1 ≤ |u' 0 1 - u' 0 0| := by
      have h := neg_le_abs (u' 0 1 - u' 0 0)
      linarith
    have htv_eq : |u' 1 1 - u' 1 0| = |u' 0 1 - u' 0 0| := by
      have heq : u' 1 1 - u' 1 0 = -(u' 0 1 - u' 0 0) := by linarith
      rw [heq, abs_neg]
    rw [discreteEnergy_def, discreteEnergy_def, ce2_discreteSegFidelity_eval,
      ce2_discreteSegFidelity_eval, ce2_discreteTV_eval, ce2_discreteTV_eval, htv_eq]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hk
      simp only [ce2U, ce2C, ce2G, hk1, ↓reduceIte]
      simp only [ce2U1, ce2C0, ce2G1, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      linarith
    · have hk1 : Even (k + 1) := by
        rw [Nat.even_add_one]
        exact hk
      simp only [ce2U, ce2C, ce2G, hk1, ↓reduceIte]
      simp only [ce2U0, ce2C0, ce2G0, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      linarith

/-- Counterexample showing that without convexity (or unique `g`-minimizers) of `Φ`, a bounded
period-2 iterate sequence of the discrete alternating minimization algorithm can have a
convergent subsequence whose limit is not a partial minimizer. -/
theorem counterexample_am_cong_our_nonconvex :
    ∃ (Φ : (Fin 2 → ℝ) → ℝ)
      (u : ℕ → Fin 2 → Fin 2 → ℝ) (c : ℕ → Fin 2 → ℝ) (g : ℕ → Fin 2 → ℝ)
      (uStar : Fin 2 → Fin 2 → ℝ) (cStar : Fin 2 → ℝ) (gStar : Fin 2 → ℝ),
      Continuous Φ ∧
      (∀ g', 0 ≤ Φ g') ∧
      IsAMAlgSeq (forwardDiff1D 2) 1 2 Φ (fun _ ↦ 1) Set.univ u c g ∧
      Tendsto (fun i ↦ (u (2 * i), c (2 * i), g (2 * i))) atTop (𝓝 (uStar, cStar, gStar)) ∧
      (uStar, cStar, gStar) ∉
        discretePartialMinimizers (forwardDiff1D 2) 1 2 Φ (fun _ ↦ 1) Set.univ := by
  refine ⟨ce2Phi, ce2U, ce2C, ce2G, ce2U0, ce2C0, ce2G0, ?_, ?_, ce2_isAMAlgSeq, ?_, ?_⟩
  · have hg0 : Continuous (fun g : Fin 2 → ℝ ↦ g 0) := continuous_apply 0
    have hg1 : Continuous (fun g : Fin 2 → ℝ ↦ g 1) := continuous_apply 1
    have hq1 : Continuous (fun g : Fin 2 → ℝ ↦ 4 - 2 * (g 0) ^ 2 - 2 * (g 1) ^ 2) :=
      (continuous_const.sub (continuous_const.mul (hg0.pow 2))).sub
        (continuous_const.mul (hg1.pow 2))
    have hq2 : Continuous (fun g : Fin 2 → ℝ ↦ 2 - 2 * (g 0) ^ 2 - 2 * (g 1 - 1) ^ 2) :=
      (continuous_const.sub (continuous_const.mul (hg0.pow 2))).sub
        (continuous_const.mul ((hg1.sub continuous_const).pow 2))
    exact continuous_const.max (hq1.max hq2)
  · intro g'
    exact le_max_left _ _
  · have heq : (fun i ↦ (ce2U (2 * i), ce2C (2 * i), ce2G (2 * i))) =
        fun _ ↦ (ce2U0, ce2C0, ce2G0) := by
      funext i
      simp [ce2U, ce2C, ce2G]
    rw [heq]
    exact tendsto_const_nhds
  · intro hpm
    rw [mem_discretePartialMinimizers_iff, isPartialMinimizer_iff] at hpm
    let cTilde : Fin 2 → ℝ := ![-1, 1]
    have hle := hpm.2.2.2.2.1 cTilde (Set.mem_univ cTilde)
    rw [discreteEnergy_def, discreteEnergy_def, ce2_discreteSegFidelity_eval,
      ce2_discreteSegFidelity_eval, ce2_discreteTV_eval, ce2Phi_g0] at hle
    simp only [ce2U0, ce2C0, ce2G0, cTilde, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle

end CounterexampleNonconvex

/-! ### Strict Convexity in `g` and Sharp Convergence Theorems -/

section SharpConvergence

/-- Under full observation (`ω ≡ 1`), `0 ≤ μ`, `0 < lam`, a simplex partition `u`, and convex `Φ`,
the discrete energy is strictly convex in `g`. -/
theorem discreteEnergy_strictConvex_g {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    {μ lam : ℝ} {Φ : (Fin N → ℝ) → ℝ} {u : Fin K → Fin N → ℝ} {c : Fin K → ℝ}
    (hμ : 0 ≤ μ) (hlam : 0 < lam) (hu : u ∈ discreteSimplex K N)
    (hΦ : ConvexOn ℝ Set.univ Φ) :
    StrictConvexOn ℝ Set.univ (fun g ↦ discreteEnergy D μ lam Φ (fun _ ↦ 1) u c g) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ hne a b ha hb hab ↦ ?_⟩
  have hΦ_le : Φ (a • g₁ + b • g₂) ≤ a * Φ g₁ + b * Φ g₂ :=
    hΦ.2 (Set.mem_univ g₁) (Set.mem_univ g₂) ha.le hb.le hab
  have hseg_diff :
      a * discreteSegFidelity (fun _ ↦ 1) u c g₁ +
          b * discreteSegFidelity (fun _ ↦ 1) u c g₂ -
          discreteSegFidelity (fun _ ↦ 1) u c (a • g₁ + b • g₂) =
        a * b * ∑ j : Fin N, (g₁ j - g₂ j) ^ 2 := by
    rw [discreteSegFidelity_def, discreteSegFidelity_def, discreteSegFidelity_def]
    have hpt : ∀ (i : Fin K) (j : Fin N),
        a * ((g₁ j - c i) ^ 2 * 1 * u i j) + b * ((g₂ j - c i) ^ 2 * 1 * u i j) -
            ((a • g₁ + b • g₂) j - c i) ^ 2 * 1 * u i j =
          a * b * (g₁ j - g₂ j) ^ 2 * u i j := by
      intro i j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    calc
      a * (∑ i : Fin K, ∑ j : Fin N, (g₁ j - c i) ^ 2 * 1 * u i j) +
          b * (∑ i : Fin K, ∑ j : Fin N, (g₂ j - c i) ^ 2 * 1 * u i j) -
          ∑ i : Fin K, ∑ j : Fin N, ((a • g₁ + b • g₂) j - c i) ^ 2 * 1 * u i j
        = ∑ i : Fin K, ∑ j : Fin N,
            (a * ((g₁ j - c i) ^ 2 * 1 * u i j) + b * ((g₂ j - c i) ^ 2 * 1 * u i j) -
              ((a • g₁ + b • g₂) j - c i) ^ 2 * 1 * u i j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ i : Fin K, ∑ j : Fin N, a * b * (g₁ j - g₂ j) ^ 2 * u i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
      _ = ∑ j : Fin N, ∑ i : Fin K, a * b * (g₁ j - g₂ j) ^ 2 * u i j := Finset.sum_comm
      _ = ∑ j : Fin N, a * b * (g₁ j - g₂ j) ^ 2 * (∑ i : Fin K, u i j) := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin N, a * b * (g₁ j - g₂ j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(mem_discreteSimplex_iff.mp hu).2 j, mul_one]
      _ = a * b * ∑ j : Fin N, (g₁ j - g₂ j) ^ 2 := (Finset.mul_sum _ _ _).symm
  have hsum_pos : 0 < ∑ j : Fin N, (g₁ j - g₂ j) ^ 2 := by
    have hex : ∃ j : Fin N, g₁ j ≠ g₂ j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨j0, hj0⟩
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero (sub_ne_zero.mpr hj0)⟩
  have hseg_lt :
      discreteSegFidelity (fun _ ↦ 1) u c (a • g₁ + b • g₂) <
        a * discreteSegFidelity (fun _ ↦ 1) u c g₁ +
          b * discreteSegFidelity (fun _ ↦ 1) u c g₂ := by
    have hab_pos : 0 < a * b * ∑ j : Fin N, (g₁ j - g₂ j) ^ 2 :=
      mul_pos (mul_pos ha hb) hsum_pos
    linarith
  dsimp only
  rw [discreteEnergy_def, discreteEnergy_def, discreteEnergy_def]
  simp only [smul_eq_mul]
  have h1 : μ * Φ (a • g₁ + b • g₂) ≤ μ * (a * Φ g₁ + b * Φ g₂) :=
    mul_le_mul_of_nonneg_left hΦ_le hμ
  have h2 : lam * discreteSegFidelity (fun _ ↦ 1) u c (a • g₁ + b • g₂) <
      lam * (a * discreteSegFidelity (fun _ ↦ 1) u c g₁ +
        b * discreteSegFidelity (fun _ ↦ 1) u c g₂) :=
    mul_lt_mul_of_pos_left hseg_lt hlam
  have htv : discreteTV D u = a * discreteTV D u + b * discreteTV D u := by
    calc
      discreteTV D u = (a + b) * discreteTV D u := by rw [hab, one_mul]
      _ = a * discreteTV D u + b * discreteTV D u := add_mul a b _
  linarith

/-- Uniqueness of global minimizers in `g` under strict convexity of the discrete energy. -/
theorem discreteEnergy_unique_min_g {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    {μ lam : ℝ} {Φ : (Fin N → ℝ) → ℝ} {u : Fin K → Fin N → ℝ} {c : Fin K → ℝ}
    (hμ : 0 ≤ μ) (hlam : 0 < lam) (hu : u ∈ discreteSimplex K N)
    (hΦ : ConvexOn ℝ Set.univ Φ) {g₁ g₂ : Fin N → ℝ}
    (h₁ : IsMinOn (fun g ↦ discreteEnergy D μ lam Φ (fun _ ↦ 1) u c g) Set.univ g₁)
    (h₂ : IsMinOn (fun g ↦ discreteEnergy D μ lam Φ (fun _ ↦ 1) u c g) Set.univ g₂) :
    g₁ = g₂ := by
  by_contra hne
  have hsc := discreteEnergy_strictConvex_g D (c := c) hμ hlam hu hΦ
  have hmid := hsc.2 (Set.mem_univ g₁) (Set.mem_univ g₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : discreteEnergy D μ lam Φ (fun _ ↦ 1) u c g₁ ≤
      discreteEnergy D μ lam Φ (fun _ ↦ 1) u c ((1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂) :=
    h₁ (Set.mem_univ _)
  have hle2 : discreteEnergy D μ lam Φ (fun _ ↦ 1) u c g₂ ≤
      discreteEnergy D μ lam Φ (fun _ ↦ 1) u c ((1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂) :=
    h₂ (Set.mem_univ _)
  simp only [smul_eq_mul] at hmid
  linarith

/-- Helper: if `g` is bounded and `Φ` is continuous and convex with `0 ≤ μ`, `0 < lam`, `ω ≡ 1`,
and `Cset` closed, then every convergent subsequence limit of Algorithm 1 is a partial minimizer. -/
private lemma am_alg_subseq_isPartialMinimizer_of_bounded_g {K N M : ℕ}
    {D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {μ lam : ℝ}
    {Φ : (Fin N → ℝ) → ℝ} {Cset : Set (Fin K → ℝ)}
    {u : ℕ → Fin K → Fin N → ℝ} {c : ℕ → Fin K → ℝ} {g : ℕ → Fin N → ℝ}
    (hμ : 0 ≤ μ) (hlam : 0 < lam) (hC : IsClosed Cset)
    (hΦ_cont : Continuous Φ) (hΦ_conv : ConvexOn ℝ Set.univ Φ)
    (h : IsAMAlgSeq D μ lam Φ (fun _ ↦ 1) Cset u c g)
    (hg_bdd : Bornology.IsBounded (Set.range g))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {uStar : Fin K → Fin N → ℝ} {cStar : Fin K → ℝ} {gStar : Fin N → ℝ}
    (hlim : Tendsto (fun i ↦ (u (φ i), c (φ i), g (φ i))) atTop (𝓝 (uStar, cStar, gStar))) :
    (uStar, cStar, gStar) ∈ discretePartialMinimizers D μ lam Φ (fun _ ↦ 1) Cset := by
  let φ' : ℕ → ℕ := fun i ↦ φ (i + 1) - 1
  have hφ'_add : ∀ i, φ' i + 1 = φ (i + 1) := by
    intro i
    have hpos : 0 < φ (i + 1) := lt_of_le_of_lt (Nat.zero_le (φ 0)) (hφ (Nat.succ_pos i))
    dsimp [φ']
    omega
  have hφ'_strict : StrictMono φ' := by
    intro i j hij
    have h1 : φ (i + 1) < φ (j + 1) := hφ (Nat.add_lt_add_right hij 1)
    have h2 : 0 < φ (i + 1) := lt_of_le_of_lt (Nat.zero_le (φ 0)) (hφ (Nat.succ_pos i))
    dsimp [φ']
    omega
  have hlim' :
      Tendsto (fun i ↦ (u (φ' i + 1), c (φ' i + 1), g (φ' i + 1))) atTop
        (𝓝 (uStar, cStar, gStar)) := by
    have heq : (fun i ↦ (u (φ' i + 1), c (φ' i + 1), g (φ' i + 1))) =
        fun i ↦ (u (φ (i + 1)), c (φ (i + 1)), g (φ (i + 1))) := by
      funext i
      rw [hφ'_add i]
    rw [heq]
    exact hlim.comp (tendsto_add_atTop_nat 1)
  have huStar : uStar ∈ discreteSimplex K N :=
    (isClosed_discreteSimplex K N).mem_of_tendsto
      ((continuous_fst.tendsto _).comp hlim) (Eventually.of_forall fun i ↦ h.mem_u (φ i))
  have hE : Continuous (fun p : (Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ) ↦
      discreteEnergy D μ lam Φ (fun _ ↦ 1) p.1 p.2.1 p.2.2) :=
    continuous_discreteEnergy D μ lam hΦ_cont (fun _ ↦ 1)
  have hgStar_min :
      IsMinOn (fun w ↦ discreteEnergy D μ lam Φ (fun _ ↦ 1) uStar cStar w) Set.univ gStar :=
    am_subseq_partial_min_z hE h.toThreeBlockAMSeq hφ'_strict hlim'
  have hz_unique : ∀ g' ∈ Set.univ,
      IsMinOn (fun w ↦ discreteEnergy D μ lam Φ (fun _ ↦ 1) uStar cStar w) Set.univ g' →
        g' = gStar :=
    fun _ _ hg' ↦ discreteEnergy_unique_min_g D hμ hlam huStar hΦ_conv hg' hgStar_min
  have hg_bdd' : Bornology.IsBounded (Set.range (fun k ↦ g (k + 1))) := by
    refine hg_bdd.subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k + 1, rfl⟩
  exact mem_discretePartialMinimizers_iff.mpr <|
    am_subseq_isPartialMinimizer_of_bounded_unique_z (isClosed_discreteSimplex K N) hC
      isClosed_univ hE h.toThreeBlockAMSeq hφ'_strict hlim' hg_bdd' hz_unique

/-- Sharp convergence theorem for Algorithm 1 under a compact constraint set `Cset` (e.g. a closed
box) and continuous convex nonnegative fidelity `Φ` with full observation (`ω ≡ 1`):
the `g`-iterates are bounded, a convergent subsequence exists, and every convergent subsequence
converges to a partial minimizer of the discrete model. -/
theorem am_alg_convergence_box {K N M : ℕ}
    {D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {μ lam : ℝ}
    {Φ : (Fin N → ℝ) → ℝ} {Cset : Set (Fin K → ℝ)}
    {u : ℕ → Fin K → Fin N → ℝ} {c : ℕ → Fin K → ℝ} {g : ℕ → Fin N → ℝ}
    (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (hΦ_cont : Continuous Φ) (hΦ_conv : ConvexOn ℝ Set.univ Φ) (hΦ_nonneg : ∀ g', 0 ≤ Φ g')
    (hC : IsCompact Cset)
    (h : IsAMAlgSeq D μ lam Φ (fun _ ↦ 1) Cset u c g) :
    Bornology.IsBounded (Set.range g) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ p, Tendsto (fun i ↦ (u (φ i), c (φ i), g (φ i))) atTop (𝓝 p)) ∧
      (∀ (φ : ℕ → ℕ) (uStar : Fin K → Fin N → ℝ) (cStar : Fin K → ℝ) (gStar : Fin N → ℝ),
        StrictMono φ →
        Tendsto (fun i ↦ (u (φ i), c (φ i), g (φ i))) atTop (𝓝 (uStar, cStar, gStar)) →
        (uStar, cStar, gStar) ∈ discretePartialMinimizers D μ lam Φ (fun _ ↦ 1) Cset) := by
  obtain ⟨Rc0, hRc0⟩ := hC.isBounded.subset_closedBall (0 : Fin K → ℝ)
  set Rc : ℝ := max Rc0 0
  have hRc_nonneg : 0 ≤ Rc := le_max_right Rc0 0
  have hc_bound : ∀ k i, |c k i| ≤ Rc := by
    intro k i
    have hnorm : ‖c k‖ ≤ Rc := by
      have hmem : c k ∈ Metric.closedBall (0 : Fin K → ℝ) Rc0 := hRc0 (h.mem_c k)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left Rc0 0)
    exact (norm_le_pi_norm (c k) i).trans hnorm
  set E₁ : ℝ := discreteEnergy D μ lam Φ (fun _ ↦ 1) (u 1) (c 1) (g 1)
  set Rg : ℝ := max (‖g 0‖) (2 * (E₁ / lam) + 2 * Rc ^ 2 + 1)
  have hRg_nonneg : 0 ≤ Rg := le_trans (norm_nonneg (g 0)) (le_max_left _ _)
  have hg_norm_le : ∀ k, ‖g k‖ ≤ Rg := by
    intro k
    cases k with
    | zero => exact le_max_left _ _
    | succ m =>
      have hE_le : discreteEnergy D μ lam Φ (fun _ ↦ 1) (u (m + 1)) (c (m + 1)) (g (m + 1)) ≤ E₁ :=
        am_energy_antitone h.toThreeBlockAMSeq (Nat.zero_le m)
      have hseg_le : discreteSegFidelity (fun _ ↦ 1) (u (m + 1)) (c (m + 1)) (g (m + 1)) ≤
          E₁ / lam := by
        rw [discreteEnergy_def] at hE_le
        have h1 : 0 ≤ μ * Φ (g (m + 1)) := mul_nonneg hμ (hΦ_nonneg _)
        have h2 : 0 ≤ discreteTV D (u (m + 1)) := discreteTV_nonneg D _
        rw [le_div_iff₀ hlam]
        linarith
      refine (pi_norm_le_iff_of_nonneg hRg_nonneg).mpr fun j ↦ ?_
      have hsq_le : (g (m + 1) j) ^ 2 ≤ 2 * (E₁ / lam) + 2 * Rc ^ 2 := by
        have hu_mem := mem_discreteSimplex_iff.mp (h.mem_u (m + 1))
        have hrow :
            ∑ i : Fin K, (g (m + 1) j - c (m + 1) i) ^ 2 * 1 * u (m + 1) i j ≤
              discreteSegFidelity (fun _ ↦ 1) (u (m + 1)) (c (m + 1)) (g (m + 1)) := by
          rw [discreteSegFidelity_def]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.single_le_sum
            (f := fun j' ↦ (g (m + 1) j' - c (m + 1) i) ^ 2 * 1 * u (m + 1) i j')
            (fun j' _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) zero_le_one) (hu_mem.1 i j'))
            (Finset.mem_univ j)
        have hpt :
            ∑ i : Fin K, (g (m + 1) j) ^ 2 * u (m + 1) i j ≤
              ∑ i : Fin K,
                (2 * ((g (m + 1) j - c (m + 1) i) ^ 2 * 1 * u (m + 1) i j) +
                  2 * Rc ^ 2 * u (m + 1) i j) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hc_sq : (c (m + 1) i) ^ 2 ≤ Rc ^ 2 := by
            have hci := hc_bound (m + 1) i
            nlinarith [sq_abs (c (m + 1) i), abs_nonneg (c (m + 1) i)]
          have hscalar : (g (m + 1) j) ^ 2 ≤
              2 * (g (m + 1) j - c (m + 1) i) ^ 2 + 2 * Rc ^ 2 := by
            nlinarith [sq_nonneg (g (m + 1) j - 2 * c (m + 1) i)]
          have hmul := mul_le_mul_of_nonneg_right hscalar (hu_mem.1 i j)
          linarith
        have hLHS : ∑ i : Fin K, (g (m + 1) j) ^ 2 * u (m + 1) i j = (g (m + 1) j) ^ 2 := by
          rw [← Finset.mul_sum, hu_mem.2 j, mul_one]
        have hRHS :
            ∑ i : Fin K,
                (2 * ((g (m + 1) j - c (m + 1) i) ^ 2 * 1 * u (m + 1) i j) +
                  2 * Rc ^ 2 * u (m + 1) i j) =
              2 * (∑ i : Fin K, (g (m + 1) j - c (m + 1) i) ^ 2 * 1 * u (m + 1) i j) +
                2 * Rc ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu_mem.2 j, mul_one]
        linarith
      have habs_le : |g (m + 1) j| ≤ (g (m + 1) j) ^ 2 + 1 := by
        nlinarith [sq_abs (g (m + 1) j), sq_nonneg (|g (m + 1) j| - 1 / 2)]
      change |g (m + 1) j| ≤ Rg
      exact le_trans (by linarith) (le_max_right _ _)
  have hg_bdd : Bornology.IsBounded (Set.range g) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin N → ℝ)) (r := Rg)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hg_norm_le k
  have hcomp : IsCompact
      (discreteSimplex K N ×ˢ (Cset ×ˢ Metric.closedBall (0 : Fin N → ℝ) Rg)) :=
    (isCompact_discreteSimplex K N).prod (hC.prod (isCompact_closedBall 0 Rg))
  have hmem : ∀ k, (u k, c k, g k) ∈
      discreteSimplex K N ×ˢ (Cset ×ˢ Metric.closedBall (0 : Fin N → ℝ) Rg) := by
    intro k
    refine ⟨h.mem_u k, h.mem_c k, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hg_norm_le k
  obtain ⟨p, _, φ, hφ, hp⟩ := hcomp.tendsto_subseq hmem
  refine ⟨hg_bdd, ⟨φ, hφ, p, hp⟩, fun ψ uStar cStar gStar hψ hlim ↦ ?_⟩
  exact am_alg_subseq_isPartialMinimizer_of_bounded_g hμ hlam hC.isClosed hΦ_cont hΦ_conv
    h hg_bdd hψ hlim

/-- Sharp convergence theorem for Algorithm 1 on unconstrained `Cset = Set.univ` under coercive,
continuous, convex fidelity `Φ`, full observation (`ω ≡ 1`), `0 < μ`, `0 < lam`,
and the closed-form mean `c`-update on active phases (holding empty phases fixed):
both `g` and `c` remain bounded, a convergent subsequence exists, and every convergent
subsequence converges to a partial minimizer of the discrete model. -/
theorem am_alg_convergence_coercive {K N M : ℕ}
    {D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {μ lam : ℝ}
    {Φ : (Fin N → ℝ) → ℝ}
    {u : ℕ → Fin K → Fin N → ℝ} {c : ℕ → Fin K → ℝ} {g : ℕ → Fin N → ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam)
    (hΦ_cont : Continuous Φ) (hΦ_conv : ConvexOn ℝ Set.univ Φ)
    (hΦ_coercive : ∀ B : ℝ, ∃ R : ℝ, ∀ g' : Fin N → ℝ, R < ‖g'‖ → B < Φ g')
    (h : IsAMAlgSeq D μ lam Φ (fun _ ↦ 1) Set.univ u c g)
    (hc_update : ∀ k i,
      (0 < ∑ j : Fin N, u k i j → c (k + 1) i = discreteCUpdate (fun _ ↦ 1) (u k) (g (k + 1)) i) ∧
      (∑ j : Fin N, u k i j = 0 → c (k + 1) i = c k i)) :
    Bornology.IsBounded (Set.range g) ∧
      Bornology.IsBounded (Set.range c) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ p, Tendsto (fun i ↦ (u (φ i), c (φ i), g (φ i))) atTop (𝓝 p)) ∧
      (∀ (φ : ℕ → ℕ) (uStar : Fin K → Fin N → ℝ) (cStar : Fin K → ℝ) (gStar : Fin N → ℝ),
        StrictMono φ →
        Tendsto (fun i ↦ (u (φ i), c (φ i), g (φ i))) atTop (𝓝 (uStar, cStar, gStar)) →
        (uStar, cStar, gStar) ∈ discretePartialMinimizers D μ lam Φ (fun _ ↦ 1) Set.univ) := by
  set E₁ : ℝ := discreteEnergy D μ lam Φ (fun _ ↦ 1) (u 1) (c 1) (g 1)
  obtain ⟨R0, hR0⟩ := hΦ_coercive (E₁ / μ)
  set Rg : ℝ := max (‖g 0‖) (max R0 0)
  have hRg_nonneg : 0 ≤ Rg := le_trans (le_max_right R0 0) (le_max_right _ _)
  have hg_norm_le : ∀ k, ‖g k‖ ≤ Rg := by
    intro k
    cases k with
    | zero => exact le_max_left _ _
    | succ m =>
      have hE_le : discreteEnergy D μ lam Φ (fun _ ↦ 1) (u (m + 1)) (c (m + 1)) (g (m + 1)) ≤ E₁ :=
        am_energy_antitone h.toThreeBlockAMSeq (Nat.zero_le m)
      have hΦ_le : Φ (g (m + 1)) ≤ E₁ / μ := by
        rw [discreteEnergy_def] at hE_le
        have h1 : 0 ≤ lam * discreteSegFidelity (fun _ ↦ 1) (u (m + 1)) (c (m + 1)) (g (m + 1)) :=
          mul_nonneg hlam.le
            (discreteSegFidelity_nonneg _ _ (fun _ ↦ zero_le_one) (h.mem_u (m + 1)))
        have h2 : 0 ≤ discreteTV D (u (m + 1)) := discreteTV_nonneg D _
        rw [le_div_iff₀ hμ]
        linarith
      have hle_R0 : ‖g (m + 1)‖ ≤ R0 := by
        by_contra hgt
        push Not at hgt
        linarith [hR0 (g (m + 1)) hgt]
      exact le_trans hle_R0 (le_trans (le_max_left R0 0) (le_max_right _ _))
  set Rc : ℝ := max (‖c 0‖) Rg
  have hRc_nonneg : 0 ≤ Rc := le_trans hRg_nonneg (le_max_right _ _)
  have hg_Icc : ∀ k j, g k j ∈ Set.Icc (-Rc) Rc := by
    intro k j
    have habs : |g k j| ≤ Rc :=
      le_trans ((norm_le_pi_norm (g k) j).trans (hg_norm_le k)) (le_max_right _ _)
    exact abs_le.mp habs
  have hc_Icc : ∀ k i, c k i ∈ Set.Icc (-Rc) Rc := by
    intro k
    induction k with
    | zero =>
      intro i
      have habs : |c 0 i| ≤ Rc :=
        le_trans (norm_le_pi_norm (c 0) i) (le_max_left _ _)
      exact abs_le.mp habs
    | succ m ih =>
      intro i
      have hu0 : ∀ j, 0 ≤ u m i j := (mem_discreteSimplex_iff.mp (h.mem_u m)).1 i
      have hsum_nonneg : 0 ≤ ∑ j : Fin N, u m i j := Finset.sum_nonneg fun j _ ↦ hu0 j
      rcases lt_or_eq_of_le hsum_nonneg with hpos | hzero
      · rw [(hc_update m i).1 hpos]
        have hW : 0 < ∑ j : Fin N, (fun _ : Fin N ↦ (1 : ℝ)) j * u m i j := by
          simpa using hpos
        exact discreteCUpdate_mem_Icc (fun _ ↦ 1) (u m) (g (m + 1)) i
          (hg_Icc (m + 1)) (fun _ ↦ zero_le_one) hu0 hW
      · rw [(hc_update m i).2 hzero.symm]
        exact ih i
  have hc_norm_le : ∀ k, ‖c k‖ ≤ Rc := by
    intro k
    refine (pi_norm_le_iff_of_nonneg hRc_nonneg).mpr fun i ↦ ?_
    change |c k i| ≤ Rc
    exact abs_le.mpr (hc_Icc k i)
  have hg_bdd : Bornology.IsBounded (Set.range g) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin N → ℝ)) (r := Rg)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hg_norm_le k
  have hc_bdd : Bornology.IsBounded (Set.range c) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin K → ℝ)) (r := Rc)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hc_norm_le k
  have hcomp : IsCompact
      (discreteSimplex K N ×ˢ
        (Metric.closedBall (0 : Fin K → ℝ) Rc ×ˢ Metric.closedBall (0 : Fin N → ℝ) Rg)) :=
    (isCompact_discreteSimplex K N).prod
      ((isCompact_closedBall 0 Rc).prod (isCompact_closedBall 0 Rg))
  have hmem : ∀ k, (u k, c k, g k) ∈
      discreteSimplex K N ×ˢ
        (Metric.closedBall (0 : Fin K → ℝ) Rc ×ˢ Metric.closedBall (0 : Fin N → ℝ) Rg) := by
    intro k
    refine ⟨h.mem_u k, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hc_norm_le k
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hg_norm_le k
  obtain ⟨p, _, φ, hφ, hp⟩ := hcomp.tendsto_subseq hmem
  refine ⟨hg_bdd, hc_bdd, ⟨φ, hφ, p, hp⟩, fun ψ uStar cStar gStar hψ hlim ↦ ?_⟩
  exact am_alg_subseq_isPartialMinimizer_of_bounded_g hμ.le hlam isClosed_univ hΦ_cont hΦ_conv
    h hg_bdd hψ hlim

end SharpConvergence

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def witPhi (g : Fin 2 → ℝ) : ℝ :=
  (0 - g 0) ^ 2 + (1 - g 1) ^ 2

private def witCset : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1

private def witU : Fin 2 → Fin 2 → ℝ :=
  ![![1, 1], ![0, 0]]

private noncomputable def witC : Fin 2 → ℝ :=
  ![1 / 2, 0]

private noncomputable def witG : Fin 2 → ℝ :=
  ![1 / 4, 3 / 4]

private lemma witPhi_continuous : Continuous witPhi := by
  have hg0 : Continuous (fun g : Fin 2 → ℝ ↦ g 0) := continuous_apply 0
  have hg1 : Continuous (fun g : Fin 2 → ℝ ↦ g 1) := continuous_apply 1
  exact ((continuous_const.sub hg0).pow 2).add ((continuous_const.sub hg1).pow 2)

private lemma witPhi_convex : ConvexOn ℝ Set.univ witPhi := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  unfold witPhi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  have h0 : (0 - (a * x 0 + b * y 0)) ^ 2 ≤ a * (0 - x 0) ^ 2 + b * (0 - y 0) ^ 2 := by
    have hdiff : a * (0 - x 0) ^ 2 + b * (0 - y 0) ^ 2 - (0 - (a * x 0 + b * y 0)) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by
      rw [hb']
      ring
    have hnn : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have h1 : (1 - (a * x 1 + b * y 1)) ^ 2 ≤ a * (1 - x 1) ^ 2 + b * (1 - y 1) ^ 2 := by
    have hdiff : a * (1 - x 1) ^ 2 + b * (1 - y 1) ^ 2 - (1 - (a * x 1 + b * y 1)) ^ 2 =
        a * b * (x 1 - y 1) ^ 2 := by
      rw [hb']
      ring
    have hnn : 0 ≤ a * b * (x 1 - y 1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  linarith

private lemma witPhi_nonneg (g : Fin 2 → ℝ) : 0 ≤ witPhi g := by
  unfold witPhi
  positivity

private lemma witPhi_coercive (B : ℝ) :
    ∃ R : ℝ, ∀ g' : Fin 2 → ℝ, R < ‖g'‖ → B < witPhi g' := by
  refine ⟨max 0 B + 2, fun g' hg' ↦ ?_⟩
  have hex : ∃ j : Fin 2, max 0 B + 2 < |g' j| := by
    by_contra hall
    push Not at hall
    have hnorm : ‖g'‖ ≤ max 0 B + 2 :=
      (pi_norm_le_iff_of_nonneg (by linarith [le_max_left (0 : ℝ) B])).mpr hall
    linarith
  have hB0 : 0 ≤ max 0 B := le_max_left 0 B
  have hBle : B ≤ max 0 B := le_max_right 0 B
  rcases hex with ⟨j, hj⟩
  fin_cases j
  · dsimp only at hj
    change max 0 B + 2 < |g' 0| at hj
    unfold witPhi
    have hsq : (max 0 B + 2) ^ 2 < (0 - g' 0) ^ 2 := by
      nlinarith [sq_abs (g' 0), abs_nonneg (g' 0)]
    nlinarith [sq_nonneg (1 - g' 1)]
  · dsimp only at hj
    change max 0 B + 2 < |g' 1| at hj
    unfold witPhi
    have h1 : max 0 B + 1 < |1 - g' 1| := by
      have htri := abs_sub_abs_le_abs_sub (g' 1) 1
      rw [abs_one, abs_sub_comm] at htri
      linarith
    have hsq : (max 0 B + 1) ^ 2 < (1 - g' 1) ^ 2 := by
      nlinarith [sq_abs (1 - g' 1), abs_nonneg (1 - g' 1)]
    nlinarith [sq_nonneg (0 - g' 0)]

private lemma witU_mem : witU ∈ discreteSimplex 2 2 := by
  rw [mem_discreteSimplex_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [witU]
  · fin_cases j <;> simp [witU, Fin.sum_univ_two]

private lemma witC_mem : witC ∈ witCset := by
  intro i _
  fin_cases i
  · simp [witC]
    norm_num
  · simp [witC]

private lemma wit_isAMAlgSeq {Cset : Set (Fin 2 → ℝ)} (hC : witC ∈ Cset) :
    IsAMAlgSeq (forwardDiff1D 2) 1 1 witPhi (fun _ ↦ 1) Cset
      (fun _ ↦ witU) (fun _ ↦ witC) (fun _ ↦ witG) where
  mem_u _ := witU_mem
  mem_c _ := hC
  min_g _ g' _ := by
    change discreteEnergy (forwardDiff1D 2) 1 1 witPhi (fun _ ↦ 1) witU witC witG ≤
      discreteEnergy (forwardDiff1D 2) 1 1 witPhi (fun _ ↦ 1) witU witC g'
    rw [discreteEnergy_def, discreteEnergy_def, ce2_discreteSegFidelity_eval,
      ce2_discreteSegFidelity_eval, witPhi, witPhi]
    simp only [witU, witC, witG, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (g' 0 - 1 / 4), sq_nonneg (g' 1 - 3 / 4)]
  min_c _ c' _ := by
    change discreteEnergy (forwardDiff1D 2) 1 1 witPhi (fun _ ↦ 1) witU witC witG ≤
      discreteEnergy (forwardDiff1D 2) 1 1 witPhi (fun _ ↦ 1) witU c' witG
    rw [discreteEnergy_def, discreteEnergy_def, ce2_discreteSegFidelity_eval,
      ce2_discreteSegFidelity_eval]
    simp only [witU, witC, witG, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (c' 0 - 1 / 2)]
  min_u _ u' hu' := by
    change discreteEnergy (forwardDiff1D 2) 1 1 witPhi (fun _ ↦ 1) witU witC witG ≤
      discreteEnergy (forwardDiff1D 2) 1 1 witPhi (fun _ ↦ 1) u' witC witG
    rcases mem_discreteSimplex_iff.mp hu' with ⟨hu0, husum⟩
    have hs0 : u' 0 0 + u' 1 0 = 1 := by simpa [Fin.sum_univ_two] using husum 0
    have hs1 : u' 0 1 + u' 1 1 = 1 := by simpa [Fin.sum_univ_two] using husum 1
    have htv_nonneg : 0 ≤ discreteTV (forwardDiff1D 2) u' := discreteTV_nonneg _ _
    have htv_wit : discreteTV (forwardDiff1D 2) witU = 0 := by
      rw [ce2_discreteTV_eval]
      simp [witU]
    rw [discreteEnergy_def, discreteEnergy_def, ce2_discreteSegFidelity_eval,
      ce2_discreteSegFidelity_eval, htv_wit]
    simp only [witU, witC, witG, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hu11 : 0 ≤ u' 1 1 := hu0 1 1
    nlinarith

/-- Joint non-vacuity witness for `am_alg_convergence_box` on a two-phase, two-pixel discrete
Gaussian model over the compact box `[0, 1]^2`. -/
theorem am_alg_convergence_box_witness :
    let Φ : (Fin 2 → ℝ) → ℝ := fun g ↦ (0 - g 0) ^ 2 + (1 - g 1) ^ 2
    let Cset : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
    let u : ℕ → Fin 2 → Fin 2 → ℝ := fun _ ↦ ![![1, 1], ![0, 0]]
    let c : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 0]
    let g : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 4, 3 / 4]
    Continuous Φ ∧
      ConvexOn ℝ Set.univ Φ ∧
      (∀ g', 0 ≤ Φ g') ∧
      IsCompact Cset ∧
      IsAMAlgSeq (forwardDiff1D 2) 1 1 Φ (fun _ ↦ 1) Cset u c g ∧
      (u 0, c 0, g 0) ∈ discretePartialMinimizers (forwardDiff1D 2) 1 1 Φ (fun _ ↦ 1) Cset := by
  intro Φ Cset u c g
  have hC : IsCompact Cset := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hAM : IsAMAlgSeq (forwardDiff1D 2) 1 1 Φ (fun _ ↦ 1) Cset u c g :=
    wit_isAMAlgSeq witC_mem
  have hconv := am_alg_convergence_box (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1)
    witPhi_continuous witPhi_convex witPhi_nonneg hC hAM
  refine ⟨witPhi_continuous, witPhi_convex, witPhi_nonneg, hC, hAM, ?_⟩
  exact hconv.2.2 id (u 0) (c 0) (g 0) strictMono_id tendsto_const_nhds

/-- Joint non-vacuity witness for `am_alg_convergence_coercive` on a two-phase, two-pixel
discrete Gaussian model over `Set.univ`. -/
theorem am_alg_convergence_coercive_witness :
    let Φ : (Fin 2 → ℝ) → ℝ := fun g ↦ (0 - g 0) ^ 2 + (1 - g 1) ^ 2
    let u : ℕ → Fin 2 → Fin 2 → ℝ := fun _ ↦ ![![1, 1], ![0, 0]]
    let c : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 0]
    let g : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 4, 3 / 4]
    Continuous Φ ∧
      ConvexOn ℝ Set.univ Φ ∧
      (∀ B : ℝ, ∃ R : ℝ, ∀ g' : Fin 2 → ℝ, R < ‖g'‖ → B < Φ g') ∧
      IsAMAlgSeq (forwardDiff1D 2) 1 1 Φ (fun _ ↦ 1) Set.univ u c g ∧
      (∀ k i,
        (0 < ∑ j : Fin 2, u k i j →
          c (k + 1) i = discreteCUpdate (fun _ ↦ 1) (u k) (g (k + 1)) i) ∧
        (∑ j : Fin 2, u k i j = 0 → c (k + 1) i = c k i)) ∧
      (u 0, c 0, g 0) ∈ discretePartialMinimizers (forwardDiff1D 2) 1 1 Φ (fun _ ↦ 1) Set.univ := by
  intro Φ u c g
  have hAM : IsAMAlgSeq (forwardDiff1D 2) 1 1 Φ (fun _ ↦ 1) Set.univ u c g :=
    wit_isAMAlgSeq (Set.mem_univ _)
  have hc_upd : ∀ k i,
      (0 < ∑ j : Fin 2, u k i j → c (k + 1) i = discreteCUpdate (fun _ ↦ 1) (u k) (g (k + 1)) i) ∧
      (∑ j : Fin 2, u k i j = 0 → c (k + 1) i = c k i) := by
    intro k i
    refine ⟨fun hpos ↦ ?_, fun _ ↦ rfl⟩
    fin_cases i
    · rw [discreteCUpdate_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [u, c, g]
      norm_num
    · exfalso
      simp [u, Fin.sum_univ_two] at hpos
  have hconv := am_alg_convergence_coercive (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    witPhi_continuous witPhi_convex witPhi_coercive hAM hc_upd
  refine ⟨witPhi_continuous, witPhi_convex, witPhi_coercive, hAM, hc_upd, ?_⟩
  exact hconv.2.2.2 id (u 0) (c 0) (g 0) strictMono_id tendsto_const_nhds

end NonVacuityWitnesses

end Papers.arxiv_1405_2128

end
