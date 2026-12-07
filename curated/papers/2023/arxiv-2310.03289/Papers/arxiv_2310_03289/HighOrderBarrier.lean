module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks A. Butler, Philip E. Paré,
   "Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems",
   arXiv:2310.03289 (v1), https://arxiv.org/abs/2310.03289. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.FeedbackLinearization.Basic

import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# High-Order Barrier Functions and Node-Level Viability (`arXiv:2310.03289v1`, Section 3)

Formalization of scalar class-$\mathcal{K}$ differential comparison principles, high-order barrier
functions (HOBFs), $k$-th order node-level barrier functions (NBFs), and forward invariance of the
intersection of superlevel viability sets from Section 3 of Butler and Paré (`arXiv:2310.03289v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Scalar class-$\mathcal{K}$ comparison principles:
  `nonneg_of_hasDerivWithinAt_add_differentiableAt_Icc`,
  `nonneg_of_hasDerivWithinAt_add_differentiableAt_Ico`,
  `nonneg_of_hasDerivWithinAt_add_differentiableAt_Ici`,
  `nonneg_of_hasDerivWithinAt_add_nonpos_neg_Icc`,
  `nonneg_of_hasDerivWithinAt_add_nonpos_neg_Ico`,
  `nonneg_of_hasDerivWithinAt_add_nonpos_neg_Ici`,
  `nonneg_of_hasDerivWithinAt_pos_at_zero_Icc`,
  `nonneg_of_hasDerivWithinAt_pos_at_zero_Ico`,
  `nonneg_of_hasDerivWithinAt_pos_at_zero_Ici`,
  `psi_nonneg_of_deriv_add_classK_nonneg`, `psi_nonneg_of_deriv_add_classK_nonneg_Ico`,
  `psi_nonneg_of_deriv_add_classK_nonneg_of_nonpos`,
  `psi_nonneg_of_deriv_add_classK_nonneg_of_nonpos_Ico`.
* High-order barrier definitions and calculus:
  `hobfPsi`, `hobfSet`, `hobfViabilitySet`, `hobfViabilitySet_subset_safeSet`,
  `IsNthOrderNBFWith`, `IsNthOrderNBF`, `contDiffOn_hobfPsi`, `continuousOn_hobfPsi`,
  `differentiableAt_hobfPsi_castSucc`, `differentiableAt_hobfPsi_one`,
  `hasDerivWithinAt_hobfPsi_castSucc`, `isClosed_hobfViabilitySet`.
* Counterexample and sharp repaired invariance theorems:
  `counterexample_unqualified_lemma1`, `mem_hobfViabilitySet_of_isLocalForwardODESol_of_nhds`,
  `hobfViabilitySet_isForwardInvariantOn_of_nhds`, `hobfViabilitySet_isForwardInvariant_of_nhds`,
  `hobfViabilitySet_isForwardInvariant_of_univ`,
  `mem_hobfViabilitySet_of_isLocalForwardODESol_of_strict_boundary`,
  `hobfViabilitySet_isForwardInvariantOn_of_strict_boundary`,
  `hobfViabilitySet_isForwardInvariant_of_strict_boundary`,
  `hobfViabilitySet_isForwardInvariant_of_pos`, `safeSet_mem_of_isNthOrderNBFWith_of_nhds`.
* Concrete $k = 2$ double-integrator active witness on `EuclideanSpace ℝ (Fin 2)`:
  `doubleIntDrift`, `doubleIntBarrier`, `doubleIntAlpha`, `doubleIntSol`,
  `doubleInt_nbf_witness`.

## Source correspondence

- Source file: `main.tex` (lines 279–312).
- `\label{eq:HO_funcs}`: `hobfPsi`, `hobfPsi_zero`, `hobfPsi_succ`.
- `\label{eq:HO_sets}`: `hobfSet`, `hobfViabilitySet`.
- Definition 3 ($k$-th order NBF): `IsNthOrderNBFWith`, `IsNthOrderNBF`.
- `\label{lem:NBF}`: `counterexample_unqualified_lemma1` (counterexample to the boundary-only
  statement), `hobfViabilitySet_isForwardInvariantOn_of_nhds`,
  `hobfViabilitySet_isForwardInvariant_of_nhds`,
  `hobfViabilitySet_isForwardInvariantOn_of_strict_boundary`,
  `hobfViabilitySet_isForwardInvariant_of_strict_boundary`.
- `\label{eq:node_lvl_viab}`: `hobfViabilitySet_subset_safeSet`,
  `safeSet_mem_of_isNthOrderNBFWith_of_nhds`.

## Formalization Notes

In `arXiv:2310.03289v1` (Section 3, Definition 3 and Lemma 1 `\label{lem:NBF}`), requiring only
$\psi_i^k(x) \ge 0$ on $\bigcap_{r=1}^k \mathcal{C}_i^r$ without a boundary nondegeneracy or
open-neighborhood condition does not guarantee forward invariance of $\bigcap_{r=1}^k
\mathcal{C}_i^r$: `counterexample_unqualified_lemma1` gives for every order $k \ge 1$ a constant
smooth vector field, a $C^k$ barrier $h$, and linear class-$\mathcal{K}$ functions satisfying
Definition 3 whose trajectory from the boundary immediately leaves $\bigcap_{r=1}^k
\mathcal{C}_i^r$. Forward invariance holds under either an open-neighborhood inequality
(`hobfViabilitySet_isForwardInvariantOn_of_nhds`) or a strict boundary condition
$\psi_i^{k-1}(x) = 0 \implies \psi_i^k(x) > 0$
(`hobfViabilitySet_isForwardInvariantOn_of_strict_boundary`), together with $C^{k-1}$ /
$C^{k-r}$ regularity of $f$ and $\alpha_i^r$ so higher-order Lie derivatives are well defined.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2310_03289

/-! ## 1. Scalar Class-$\mathcal{K}$ Differential Comparison Principles -/

section ScalarComparison

private lemma exists_last_nonneg_of_continuousOn {g : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (hg : ContinuousOn g (Icc a t)) (hga : 0 ≤ g a) (hgt : g t < 0) :
    ∃ tstar ∈ Ico a t, g tstar = 0 ∧ ∀ s ∈ Ioc tstar t, g s < 0 := by
  let S : Set ℝ := {s ∈ Icc a t | 0 ≤ g s}
  have hS : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sSup S
  have hmem : tstar ∈ S := hS.csSup_mem ⟨a, ⟨le_rfl, hat⟩, hga⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by
    have h0 := hmem.2
    rw [heq] at h0
    linarith
  have hneg : ∀ s ∈ Ioc tstar t, g s < 0 := fun s hs ↦ by
    by_contra hnn; push Not at hnn
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hnn⟩)
  have hle : g tstar ≤ 0 := by
    have _ : (𝓝[Ioc tstar t] tstar).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    have hcr : ContinuousWithinAt g (Ioc tstar t) tstar :=
      (hg tstar hmem.1).mono fun _ hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    exact le_of_tendsto hcr (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)
  exact ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hle hmem.2, hneg⟩

private lemma nonneg_of_hasDerivWithinAt_add_nonneg_of_sublinear_Icc
    {g g' α : ℝ → ℝ} {a b δ L : ℝ} (hδ : 0 < δ)
    (hsub : ∀ z ∈ Ioc (-δ) 0, α z ≤ L * (-z))
    (hg : ContinuousOn g (Icc a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico a b, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Icc a b, 0 ≤ g t := fun t ht ↦ by
  by_contra hneg; push Not at hneg
  have hg_cc : ContinuousOn g (Icc a t) := hg.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨tstar, htstar, htstar_eq, hneg_after⟩ :=
    exists_last_nonneg_of_continuousOn ht.1 hg_cc hga hneg
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.continuousWithinAt_iff.mp (hg_cc tstar ⟨htstar.1, htstar.2.le⟩)
    δ hδ
  let t₁ : ℝ := min t (tstar + δ₁ / 2)
  have htstar_lt_t₁ : tstar < t₁ := lt_min htstar.2 (by linarith)
  have ht₁_le_t : t₁ ≤ t := min_le_left _ _
  have hsub_t₁ : Icc tstar t₁ ⊆ Icc a b :=
    fun _ hs ↦ ⟨htstar.1.trans hs.1, (hs.2.trans ht₁_le_t).trans ht.2⟩
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -g s)
    (V' := fun s ↦ -g' s) (lam := -L) (hg.mono hsub_t₁).neg
    (fun s hs ↦ (hgd s ⟨htstar.1.trans hs.1, (hs.2.trans_le ht₁_le_t).trans_le ht.2⟩).neg)
    (fun s hs ↦ ?_) ⟨htstar_lt_t₁.le, le_rfl⟩
  · rw [htstar_eq, neg_zero, zero_mul] at hgron
    linarith [hneg_after t₁ ⟨htstar_lt_t₁, ht₁_le_t⟩]
  · have hs_at : s ∈ Icc a t := ⟨htstar.1.trans hs.1, hs.2.le.trans ht₁_le_t⟩
    have hs_dist : dist s tstar < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, min_le_right t (tstar + δ₁ / 2)]
    have hgs_abs : |g s| < δ := by
      simpa [Real.dist_eq, htstar_eq, sub_zero] using hnear hs_at hs_dist
    have hgs_nonpos : g s ≤ 0 := by
      rcases hs.1.eq_or_lt with rfl | hlt
      · exact htstar_eq.le
      · exact (hneg_after s ⟨hlt, hs.2.le.trans ht₁_le_t⟩).le
    have hgs_mem : g s ∈ Ioc (-δ) 0 := ⟨by linarith [(abs_lt.mp hgs_abs).1], hgs_nonpos⟩
    have hs_ab : s ∈ Ico a b := ⟨htstar.1.trans hs.1, (hs.2.trans_le ht₁_le_t).trans_le ht.2⟩
    have hin := hineq s hs_ab
    have hbd := hsub (g s) hgs_mem
    linarith

/-- **Scalar class-$\mathcal{K}$ comparison on `[a, b]` (differentiable-at-zero case)**: if `g` is
continuous on `[a, b]`, `0 ≤ g a`, `α 0 = 0`, `DifferentiableAt ℝ α 0`, and `0 ≤ g' s + α (g s)`
on `[a, b)`, then `0 ≤ g t` for all `t ∈ [a, b]`. -/
theorem nonneg_of_hasDerivWithinAt_add_differentiableAt_Icc
    {g g' α : ℝ → ℝ} {a b : ℝ} (hα0 : α 0 = 0) (hαd : DifferentiableAt ℝ α 0)
    (hg : ContinuousOn g (Icc a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico a b, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Icc a b, 0 ≤ g t := by
  have hd : HasDerivAt α (deriv α 0) 0 := hαd.hasDerivAt
  have ho := (hasDerivAt_iff_isLittleO.mp hd).bound (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ho
  refine nonneg_of_hasDerivWithinAt_add_nonneg_of_sublinear_Icc hδ (L := |deriv α 0| + 1)
    (fun z hz ↦ ?_) hg hga hgd hineq
  have hz_abs : |z| < δ := abs_lt.mpr ⟨hz.1, hz.2.trans_lt hδ⟩
  have hmz : ‖α z - α 0 - (z - 0) • deriv α 0‖ ≤ 1 * ‖z - 0‖ :=
    hball (by simpa [Metric.mem_ball, Real.dist_eq] using hz_abs)
  rw [sub_zero, hα0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hmz
  have h1 : |α z| ≤ (|deriv α 0| + 1) * |z| := by
    calc |α z| ≤ |α z - z * deriv α 0| + |z * deriv α 0| := by
            simpa [sub_add_cancel] using abs_add_le (α z - z * deriv α 0) (z * deriv α 0)
      _ ≤ |z| + |z| * |deriv α 0| := by rw [abs_mul]; linarith
      _ = (|deriv α 0| + 1) * |z| := by ring
  rw [abs_of_nonpos hz.2] at h1
  exact (le_abs_self (α z)).trans h1

/-- **Scalar class-$\mathcal{K}$ comparison on `[a, b)` (differentiable-at-zero case)**. -/
theorem nonneg_of_hasDerivWithinAt_add_differentiableAt_Ico
    {g g' α : ℝ → ℝ} {a b : ℝ} (hα0 : α 0 = 0) (hαd : DifferentiableAt ℝ α 0)
    (hg : ContinuousOn g (Ico a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico a b, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Ico a b, 0 ≤ g t := fun t ht ↦
  nonneg_of_hasDerivWithinAt_add_differentiableAt_Icc hα0 hαd
    (hg.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩) hga
    (fun s hs ↦ hgd s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hineq s ⟨hs.1, hs.2.trans ht.2⟩) t ⟨ht.1, le_rfl⟩

/-- **Scalar class-$\mathcal{K}$ comparison on `[a, ∞)` (differentiable-at-zero case)**. -/
theorem nonneg_of_hasDerivWithinAt_add_differentiableAt_Ici
    {g g' α : ℝ → ℝ} {a : ℝ} (hα0 : α 0 = 0) (hαd : DifferentiableAt ℝ α 0)
    (hg : ContinuousOn g (Ici a)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ici a, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ici a, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Ici a, 0 ≤ g t := fun t ht ↦
  nonneg_of_hasDerivWithinAt_add_differentiableAt_Icc hα0 hαd (hg.mono Icc_subset_Ici_self) hga
    (fun s hs ↦ hgd s hs.1) (fun s hs ↦ hineq s hs.1) t ⟨ht, le_rfl⟩

/-- **Scalar comparison on `[a, b]` (extended class-$\mathcal{K}$ / subzero-nonpositive case)**:
if `∀ z < 0, α z ≤ 0`, `0 ≤ g a`, and `0 ≤ g' s + α (g s)` on `[a, b)`, then `0 ≤ g t` on
`[a, b]`. -/
theorem nonneg_of_hasDerivWithinAt_add_nonpos_neg_Icc
    {g g' α : ℝ → ℝ} {a b : ℝ} (hα_neg : ∀ z < 0, α z ≤ 0)
    (hg : ContinuousOn g (Icc a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico a b, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Icc a b, 0 ≤ g t :=
  ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc hg hga hgd fun s hs hgs ↦ by
    linarith [hineq s hs, hα_neg (g s) hgs]

/-- **Scalar comparison on `[a, b)` (extended class-$\mathcal{K}$ / subzero-nonpositive case)**. -/
theorem nonneg_of_hasDerivWithinAt_add_nonpos_neg_Ico
    {g g' α : ℝ → ℝ} {a b : ℝ} (hα_neg : ∀ z < 0, α z ≤ 0)
    (hg : ContinuousOn g (Ico a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico a b, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Ico a b, 0 ≤ g t :=
  ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg hg hga hgd fun s hs hgs ↦ by
    linarith [hineq s hs, hα_neg (g s) hgs]

/-- **Scalar comparison on `[a, ∞)` (extended class-$\mathcal{K}$ / subzero-nonpositive case)**. -/
theorem nonneg_of_hasDerivWithinAt_add_nonpos_neg_Ici
    {g g' α : ℝ → ℝ} {a : ℝ} (hα_neg : ∀ z < 0, α z ≤ 0)
    (hg : ContinuousOn g (Ici a)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ici a, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ici a, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Ici a, 0 ≤ g t := fun t ht ↦
  nonneg_of_hasDerivWithinAt_add_nonpos_neg_Icc hα_neg (hg.mono Icc_subset_Ici_self) hga
    (fun s hs ↦ hgd s hs.1) (fun s hs ↦ hineq s hs.1) t ⟨ht, le_rfl⟩

/-- **Strict Nagumo boundary scalar comparison on `[a, b]`**: if `0 ≤ g a` and `g s = 0 → 0 < g' s`
at every `s ∈ [a, b)`, then `0 ≤ g t` on `[a, b]`. -/
theorem nonneg_of_hasDerivWithinAt_pos_at_zero_Icc
    {g g' : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hpos : ∀ s ∈ Ico a b, g s = 0 → 0 < g' s) :
    ∀ t ∈ Icc a b, 0 ≤ g t := fun t ht ↦ by
  by_contra hneg; push Not at hneg
  have hg_cc : ContinuousOn g (Icc a t) := hg.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨tstar, htstar, htstar_eq, hneg_after⟩ :=
    exists_last_nonneg_of_continuousOn ht.1 hg_cc hga hneg
  have htstar_ab : tstar ∈ Ico a b := ⟨htstar.1, htstar.2.trans_le ht.2⟩
  have hg'_pos : 0 < g' tstar := hpos tstar htstar_ab htstar_eq
  have hslope : Tendsto (slope g tstar) (𝓝[>] tstar) (𝓝 (g' tstar)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hgd tstar htstar_ab)).mono_left
      (nhdsWithin_mono tstar fun _ (hs : tstar < _) ↦ ⟨hs.le, hs.ne'⟩)
  obtain ⟨s, hs_pos, hs_mem⟩ :=
    ((hslope.eventually (Ioi_mem_nhds hg'_pos)).and (Ioo_mem_nhdsGT htstar.2)).exists
  have hdiv : 0 < (g s - g tstar) / (s - tstar) := by simpa [slope_def_field] using hs_pos
  have hgs : 0 < g s := by
    have : 0 < g s - g tstar := (div_pos_iff_of_pos_right (sub_pos.mpr hs_mem.1)).mp hdiv
    linarith
  linarith [hneg_after s ⟨hs_mem.1, hs_mem.2.le⟩]

/-- **Strict Nagumo boundary scalar comparison on `[a, b)`**. -/
theorem nonneg_of_hasDerivWithinAt_pos_at_zero_Ico
    {g g' : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Ico a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hpos : ∀ s ∈ Ico a b, g s = 0 → 0 < g' s) :
    ∀ t ∈ Ico a b, 0 ≤ g t := fun t ht ↦
  nonneg_of_hasDerivWithinAt_pos_at_zero_Icc (hg.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩) hga
    (fun s hs ↦ hgd s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hpos s ⟨hs.1, hs.2.trans ht.2⟩) t ⟨ht.1, le_rfl⟩

/-- **Strict Nagumo boundary scalar comparison on `[a, ∞)`**. -/
theorem nonneg_of_hasDerivWithinAt_pos_at_zero_Ici
    {g g' : ℝ → ℝ} {a : ℝ} (hg : ContinuousOn g (Ici a)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ici a, HasDerivWithinAt g (g' s) (Ici s) s)
    (hpos : ∀ s ∈ Ici a, g s = 0 → 0 < g' s) :
    ∀ t ∈ Ici a, 0 ≤ g t := fun t ht ↦
  nonneg_of_hasDerivWithinAt_pos_at_zero_Icc (hg.mono Icc_subset_Ici_self) hga
    (fun s hs ↦ hgd s hs.1) (fun s hs ↦ hpos s hs.1) t ⟨ht, le_rfl⟩

/-- **Global trajectory class-$\mathcal{K}$ comparison (`DifferentiableAt ℝ α 0`)**: if `g` is
continuous on `[0, ∞)`, `0 ≤ g 0`, `α` is class-$\mathcal{K}$ and differentiable at `0`, and
`0 ≤ g' s + α (g s)` for all `s ≥ 0`, then `0 ≤ g t` for all `t ≥ 0`. -/
theorem psi_nonneg_of_deriv_add_classK_nonneg
    {g g' α : ℝ → ℝ} (hα : ODE.IsClassK α) (hαd : DifferentiableAt ℝ α 0)
    (hg : ContinuousOn g (Ici 0)) (hga : 0 ≤ g 0)
    (hgd : ∀ s ∈ Ici 0, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ici 0, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Ici 0, 0 ≤ g t :=
  nonneg_of_hasDerivWithinAt_add_differentiableAt_Ici hα.map_zero hαd hg hga hgd hineq

/-- **Finite-horizon trajectory class-$\mathcal{K}$ comparison (`DifferentiableAt ℝ α 0`)**. -/
theorem psi_nonneg_of_deriv_add_classK_nonneg_Ico
    {g g' α : ℝ → ℝ} {T : ℝ} (hα : ODE.IsClassK α) (hαd : DifferentiableAt ℝ α 0)
    (hg : ContinuousOn g (Ico 0 T)) (hga : 0 ≤ g 0)
    (hgd : ∀ s ∈ Ico 0 T, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico 0 T, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Ico 0 T, 0 ≤ g t :=
  nonneg_of_hasDerivWithinAt_add_differentiableAt_Ico hα.map_zero hαd hg hga hgd hineq

/-- **Global trajectory comparison for extended class-$\mathcal{K}$ (`∀ z < 0, α z ≤ 0`)**. -/
theorem psi_nonneg_of_deriv_add_classK_nonneg_of_nonpos
    {g g' α : ℝ → ℝ} (hα_neg : ∀ z < 0, α z ≤ 0)
    (hg : ContinuousOn g (Ici 0)) (hga : 0 ≤ g 0)
    (hgd : ∀ s ∈ Ici 0, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ici 0, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Ici 0, 0 ≤ g t :=
  nonneg_of_hasDerivWithinAt_add_nonpos_neg_Ici hα_neg hg hga hgd hineq

/-- **Finite-horizon trajectory comparison for extended class-$\mathcal{K}$
(`∀ z < 0, α z ≤ 0`)**. -/
theorem psi_nonneg_of_deriv_add_classK_nonneg_of_nonpos_Ico
    {g g' α : ℝ → ℝ} {T : ℝ} (hα_neg : ∀ z < 0, α z ≤ 0)
    (hg : ContinuousOn g (Ico 0 T)) (hga : 0 ≤ g 0)
    (hgd : ∀ s ∈ Ico 0 T, HasDerivWithinAt g (g' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico 0 T, 0 ≤ g' s + α (g s)) :
    ∀ t ∈ Ico 0 T, 0 ≤ g t :=
  nonneg_of_hasDerivWithinAt_add_nonpos_neg_Ico hα_neg hg hga hgd hineq

end ScalarComparison

/-! ## 2. High-Order Barrier Functions and $k$-th Order Node-Level Barrier Functions -/

section HOBFDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive sequence of high-order barrier functions $\psi^r$ ($0 \le r \le k$) associated to a
vector field `f : E → E`, base barrier `h : E → ℝ`, and gain functions `α : Fin k → ℝ → ℝ`:
$\psi^0 = h$ and $\psi^{r+1}(x) = \mathcal{L}_f \psi^r(x) + \alpha_r(\psi^r(x))$. -/
noncomputable def hobfPsi {k : ℕ} (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) :
    Fin (k + 1) → E → ℝ :=
  Fin.induction h (fun r prev x ↦ Dynamics.lieDeriv f prev x + α r (prev x))

/-- Defining equation for `hobfPsi`. -/
theorem hobfPsi_def {k : ℕ} (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) :
    hobfPsi f h α = Fin.induction h (fun r prev x ↦ Dynamics.lieDeriv f prev x + α r (prev x)) :=
  rfl

/-- Base high-order barrier function: $\psi^0 = h$. -/
@[simp, grind =]
theorem hobfPsi_zero {k : ℕ} (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) :
    hobfPsi f h α 0 = h := by
  simp [hobfPsi_def]

/-- Inductive step for `hobfPsi`:
$\psi^{r+1}(x) = \mathcal{L}_f \psi^r(x) + \alpha_r(\psi^r(x))$. -/
@[simp, grind =]
theorem hobfPsi_succ {k : ℕ} (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) (r : Fin k) (x : E) :
    hobfPsi f h α r.succ x =
      Dynamics.lieDeriv f (hobfPsi f h α r.castSucc) x + α r (hobfPsi f h α r.castSucc x) := by
  simp [hobfPsi_def]

/-- First-order HOBF formula when `1 ≤ k`: $\psi^1(x) = \mathcal{L}_f h(x) + \alpha_0(h(x))$. -/
theorem hobfPsi_one {k : ℕ} (hk : 1 ≤ k) (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) (x : E) :
    hobfPsi f h α ⟨1, Nat.lt_succ_of_le hk⟩ x =
      Dynamics.lieDeriv f h x + α ⟨0, hk⟩ (h x) := by
  have h1 : (⟨1, Nat.lt_succ_of_le hk⟩ : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).succ := rfl
  have h0 : (⟨0, hk⟩ : Fin k).castSucc = (0 : Fin (k + 1)) := rfl
  rw [h1, hobfPsi_succ, h0, hobfPsi_zero]

/-- Second-order HOBF formula when `2 ≤ k`:
$\psi^2(x) = \mathcal{L}_f \psi^1(x) + \alpha_1(\psi^1(x))$. -/
theorem hobfPsi_two {k : ℕ} (hk : 2 ≤ k) (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) (x : E) :
    hobfPsi f h α ⟨2, Nat.lt_succ_of_le hk⟩ x =
      Dynamics.lieDeriv f (hobfPsi f h α ⟨1, Nat.lt_succ_of_le (by omega)⟩) x +
        α ⟨1, hk⟩ (hobfPsi f h α ⟨1, Nat.lt_succ_of_le (by omega)⟩ x) := by
  have h2 : (⟨2, Nat.lt_succ_of_le hk⟩ : Fin (k + 1)) = (⟨1, hk⟩ : Fin k).succ := rfl
  have h1 : (⟨1, hk⟩ : Fin k).castSucc = ⟨1, Nat.lt_succ_of_le (by omega)⟩ := rfl
  rw [h2, hobfPsi_succ, h1]

/-- Individual $r$-th superlevel set $\mathcal{C}^{r+1} := \{x : \psi^r(x) \ge 0\}$ for
`r : Fin k`. -/
def hobfSet {k : ℕ} (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) (r : Fin k) : Set E :=
  {x : E | 0 ≤ hobfPsi f h α r.castSucc x}

/-- Defining equation for `hobfSet`. -/
theorem hobfSet_def {k : ℕ} (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) (r : Fin k) :
    hobfSet f h α r = {x : E | 0 ≤ hobfPsi f h α r.castSucc x} := rfl

/-- Membership characterization for `hobfSet`. -/
@[simp, grind =]
theorem mem_hobfSet_iff {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} {r : Fin k}
    {x : E} : x ∈ hobfSet f h α r ↔ 0 ≤ hobfPsi f h α r.castSucc x := Iff.rfl

/-- Intersection of superlevel sets $\bigcap_{r=0}^{k-1} \mathcal{C}^{r+1}$. -/
def hobfViabilitySet {k : ℕ} (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) : Set E :=
  ⋂ r : Fin k, hobfSet f h α r

/-- Defining equation for `hobfViabilitySet`. -/
theorem hobfViabilitySet_def {k : ℕ} (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) :
    hobfViabilitySet f h α = ⋂ r : Fin k, hobfSet f h α r := rfl

/-- Membership characterization for `hobfViabilitySet`. -/
@[simp, grind =]
theorem mem_hobfViabilitySet_iff {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} {x : E} :
    x ∈ hobfViabilitySet f h α ↔ ∀ r : Fin k, 0 ≤ hobfPsi f h α r.castSucc x := by
  simp [hobfViabilitySet_def]

/-- Whenever `0 < k`, the HOBF viability intersection $\bigcap_{r=1}^k \mathcal{C}^r$ is a
subset of the base safe set $\{x \mid 0 \le h(x)\}$. -/
theorem hobfViabilitySet_subset_safeSet {k : ℕ} (hk : 0 < k) (f : E → E) (h : E → ℝ)
    (α : Fin k → ℝ → ℝ) : hobfViabilitySet f h α ⊆ {x : E | 0 ≤ h x} := fun x hx ↦ by
  have h0 : 0 ≤ hobfPsi f h α (⟨0, hk⟩ : Fin k).castSucc x :=
    (mem_hobfViabilitySet_iff.mp hx) ⟨0, hk⟩
  simpa using h0

/-- Fixed-gain $k$-th order node-level barrier function (NBF) predicate: `h` is $C^k$, each `α r`
is a differentiable class-$\mathcal{K}$ function, and `0 ≤ hobfPsi f h α (Fin.last k) x` on
`hobfViabilitySet f h α`. -/
def IsNthOrderNBFWith {k : ℕ} (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) : Prop :=
  ContDiff ℝ (k : ℕ∞ω) h ∧
    (∀ r : Fin k, ODE.IsClassK (α r) ∧ Differentiable ℝ (α r)) ∧
    ∀ x ∈ hobfViabilitySet f h α, 0 ≤ hobfPsi f h α (Fin.last k) x

/-- Defining equation for `IsNthOrderNBFWith`. -/
theorem isNthOrderNBFWith_def {k : ℕ} (f : E → E) (h : E → ℝ) (α : Fin k → ℝ → ℝ) :
    IsNthOrderNBFWith f h α =
      (ContDiff ℝ (k : ℕ∞ω) h ∧
        (∀ r : Fin k, ODE.IsClassK (α r) ∧ Differentiable ℝ (α r)) ∧
        ∀ x ∈ hobfViabilitySet f h α, 0 ≤ hobfPsi f h α (Fin.last k) x) := rfl

/-- Characterization of `IsNthOrderNBFWith`. -/
@[grind =]
theorem isNthOrderNBFWith_iff {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} :
    IsNthOrderNBFWith f h α ↔
      ContDiff ℝ (k : ℕ∞ω) h ∧
        (∀ r : Fin k, ODE.IsClassK (α r) ∧ Differentiable ℝ (α r)) ∧
        ∀ x ∈ hobfViabilitySet f h α, 0 ≤ hobfPsi f h α (Fin.last k) x := Iff.rfl

/-- $k$-th order node-level barrier function (NBF) predicate: `h` is $C^k$ and there exist
differentiable class-$\mathcal{K}$ functions `α : Fin k → ℝ → ℝ` witnessing
`IsNthOrderNBFWith f h α`. -/
def IsNthOrderNBF (f : E → E) (h : E → ℝ) (k : ℕ) : Prop :=
  ∃ α : Fin k → ℝ → ℝ, IsNthOrderNBFWith f h α

/-- Defining equation for `IsNthOrderNBF`. -/
theorem isNthOrderNBF_def (f : E → E) (h : E → ℝ) (k : ℕ) :
    IsNthOrderNBF f h k = ∃ α : Fin k → ℝ → ℝ, IsNthOrderNBFWith f h α := rfl

/-- Characterization of `IsNthOrderNBF`. -/
@[grind =]
theorem isNthOrderNBF_iff {f : E → E} {h : E → ℝ} {k : ℕ} :
    IsNthOrderNBF f h k ↔ ∃ α : Fin k → ℝ → ℝ, IsNthOrderNBFWith f h α := Iff.rfl

/-- Regularity propagation for `hobfPsi`: on an open set `Ω`, if `f` is $C^{k-1}$, `h` is $C^k$,
and each `α r` is $C^{k-1-r}$, then `hobfPsi f h α r` is $C^{k-r}$ on `Ω` for all `r ≤ k`. -/
theorem contDiffOn_hobfPsi {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) f Ω)
    (hh : ContDiffOn ℝ (k : ℕ∞ω) h Ω)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r)) :
    ∀ r : Fin (k + 1), ContDiffOn ℝ ((k - r.1 : ℕ) : ℕ∞ω) (hobfPsi f h α r) Ω := by
  refine Fin.induction ?_ ?_
  · simpa using hh
  · intro r ih
    have hm_le_f : ((k - r.succ.1 : ℕ) : ℕ∞ω) ≤ ((k - 1 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : k - (r.1 + 1) ≤ k - 1)
    have hm_le_α : ((k - r.succ.1 : ℕ) : ℕ∞ω) ≤ ((k - 1 - r.1 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : k - (r.1 + 1) ≤ k - 1 - r.1)
    have hmn : ((k - r.succ.1 : ℕ) : ℕ∞ω) + 1 ≤ ((k - r.castSucc.1 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : k - (r.1 + 1) + 1 ≤ k - r.1)
    have hlie : ContDiffOn ℝ ((k - r.succ.1 : ℕ) : ℕ∞ω)
        (Dynamics.lieDeriv f (hobfPsi f h α r.castSucc)) Ω :=
      Dynamics.contDiffOn_lieDeriv hΩ (hf.of_le hm_le_f) ih hmn
    have hcomp : ContDiffOn ℝ ((k - r.succ.1 : ℕ) : ℕ∞ω)
        (fun x ↦ α r (hobfPsi f h α r.castSucc x)) Ω :=
      ((hα r).of_le hm_le_α).contDiffOn.comp (ih.of_le (by exact_mod_cast (by omega :
        k - (r.1 + 1) ≤ k - r.1))) (mapsTo_univ _ _)
    rw [show hobfPsi f h α r.succ =
        fun x ↦ Dynamics.lieDeriv f (hobfPsi f h α r.castSucc) x +
          α r (hobfPsi f h α r.castSucc x) from funext (hobfPsi_succ f h α r)]
    exact hlie.add hcomp

/-- Continuity of `hobfPsi f h α r` on an open domain `Ω` under `contDiffOn_hobfPsi` hypotheses. -/
theorem continuousOn_hobfPsi {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) f Ω)
    (hh : ContDiffOn ℝ (k : ℕ∞ω) h Ω)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (r : Fin (k + 1)) : ContinuousOn (hobfPsi f h α r) Ω :=
  (contDiffOn_hobfPsi hΩ hf hh hα r).continuousOn

/-- Pointwise differentiability of `hobfPsi f h α r.castSucc` at every `x ∈ Ω` for `r : Fin k`. -/
theorem differentiableAt_hobfPsi_castSucc {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) f Ω)
    (hh : ContDiffOn ℝ (k : ℕ∞ω) h Ω)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (r : Fin k) {x : E} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (hobfPsi f h α r.castSucc) x := by
  have hcd := (contDiffOn_hobfPsi hΩ hf hh hα r.castSucc).of_le
    (by exact_mod_cast (by omega : 1 ≤ k - r.1) : (1 : ℕ∞ω) ≤ ((k - r.castSucc.1 : ℕ) : ℕ∞ω))
  exact (hcd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero

/-- Pointwise differentiability of `hobfPsi f h α 1` for `2 ≤ k` needing only `DifferentiableAt`
on `f` and `α 0` (without $C^1$ regularity on `α 0`). -/
theorem differentiableAt_hobfPsi_one {k : ℕ} (hk : 2 ≤ k) {f : E → E} {h : E → ℝ}
    {α : Fin k → ℝ → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hh : ContDiffAt ℝ 2 h x)
    (hα0 : DifferentiableAt ℝ (α ⟨0, by omega⟩) (h x)) :
    DifferentiableAt ℝ (hobfPsi f h α ⟨1, Nat.lt_succ_of_le (by omega)⟩) x := by
  have heq : hobfPsi f h α ⟨1, Nat.lt_succ_of_le (by omega)⟩ =
      fun y ↦ Dynamics.lieDeriv f h y + α ⟨0, by omega⟩ (h y) :=
    funext (hobfPsi_one (by omega) f h α)
  rw [heq]
  exact (Dynamics.differentiableAt_lieDeriv hf hh le_rfl).add
    (hα0.comp x (hh.differentiableAt (by norm_num)))

/-- Trajectory right-derivative chain rule for `hobfPsi f h α r.castSucc`: along any curve
satisfying `HasDerivWithinAt x (f (x s)) (Ici s) s`, the derivative of
`hobfPsi f h α r.castSucc ∘ x` equals
`hobfPsi f h α r.succ (x s) - α r (hobfPsi f h α r.castSucc (x s))`. -/
theorem hasDerivWithinAt_hobfPsi_castSucc {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) f Ω)
    (hh : ContDiffOn ℝ (k : ℕ∞ω) h Ω)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (r : Fin k) {x : ℝ → E} {s : ℝ} (hxs : x s ∈ Ω)
    (hxd : HasDerivWithinAt x (f (x s)) (Ici s) s) :
    HasDerivWithinAt (fun t ↦ hobfPsi f h α r.castSucc (x t))
      (hobfPsi f h α r.succ (x s) - α r (hobfPsi f h α r.castSucc (x s))) (Ici s) s := by
  have hd : DifferentiableAt ℝ (hobfPsi f h α r.castSucc) (x s) :=
    differentiableAt_hobfPsi_castSucc hΩ hf hh hα r hxs
  have hcomp := hd.hasFDerivAt.comp_hasDerivWithinAt s hxd
  refine hcomp.congr_deriv ?_
  change fderiv ℝ (hobfPsi f h α r.castSucc) (x s) (f (x s)) = _
  rw [← Dynamics.lieDeriv_def, hobfPsi_succ]
  ring

/-- Global closedness of `hobfViabilitySet` when the regularity hypotheses hold on `Set.univ`. -/
theorem isClosed_hobfViabilitySet {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ}
    (hf : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) f) (hh : ContDiff ℝ (k : ℕ∞ω) h)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r)) :
    IsClosed (hobfViabilitySet f h α) := by
  rw [hobfViabilitySet_def]
  refine isClosed_iInter fun r ↦ ?_
  have hcont : Continuous (hobfPsi f h α r.castSucc) :=
    continuousOn_univ.mp (continuousOn_hobfPsi isOpen_univ hf.contDiffOn hh.contDiffOn hα
      r.castSucc)
  exact isClosed_Ici.preimage hcont

end HOBFDefs

/-! ## 3. Counterexample to Unqualified Lemma 1 and Sharp Forward-Invariance Theorems -/

section CounterexampleAndLemma1

private noncomputable def barrierSlack (m : ℕ) (u : ℝ) : ℝ :=
  if 0 ≤ u then 0 else -((-u) ^ (m + 1))

private lemma barrierSlack_of_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : barrierSlack m u = 0 :=
  ite_eq_left hu

private lemma barrierSlack_of_neg (m : ℕ) {u : ℝ} (hu : u < 0) :
    barrierSlack m u = -((-u) ^ (m + 1)) :=
  ite_eq_right (not_le.mpr hu)

private lemma continuous_barrierSlack (m : ℕ) : Continuous (barrierSlack m) := by
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · refine (Continuous.continuousOn (by fun_prop : Continuous fun u : ℝ ↦ -((-u) ^ (m + 1)))).congr
      fun u hu ↦ ?_
    rcases (mem_Iic.mp hu).eq_or_lt with rfl | hlt
    · simp [barrierSlack]
    · exact barrierSlack_of_neg m hlt
  · exact continuousOn_const.congr fun u hu ↦ barrierSlack_of_nonneg m hu

private lemma hasDerivAt_barrierSlack (m : ℕ) (u : ℝ) :
    HasDerivAt (barrierSlack (m + 1)) (-(m + 2 : ℝ) * barrierSlack m u) u := by
  have hpoly : HasDerivAt (fun v : ℝ ↦ -((-v) ^ (m + 2))) ((m + 2 : ℝ) * (-u) ^ (m + 1)) u := by
    have h1 : HasDerivAt (fun v : ℝ ↦ (-v) ^ (m + 2))
        (((m + 2 : ℕ) : ℝ) * (-u) ^ (m + 1) * (-1)) u := by
      simpa using (hasDerivAt_id' u).neg.fun_pow (m + 2)
    simpa [Nat.cast_add, Nat.cast_ofNat] using h1.fun_neg.congr_deriv (by push_cast; ring)
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hev : barrierSlack (m + 1) =ᶠ[𝓝 u] fun v ↦ -((-v) ^ (m + 2)) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun v hv ↦ barrierSlack_of_neg (m + 1) hv
    rw [barrierSlack_of_neg m hlt]
    exact (hpoly.congr_of_eventuallyEq hev).congr_deriv (by ring)
  · have hd_right : HasDerivWithinAt (barrierSlack (m + 1)) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) 0).congr
        (fun v hv ↦ barrierSlack_of_nonneg (m + 1) hv) (barrierSlack_of_nonneg (m + 1) le_rfl)
    have hd_left : HasDerivWithinAt (barrierSlack (m + 1)) 0 (Iic 0) 0 := by
      have hsub : HasDerivWithinAt (fun v : ℝ ↦ -((-v) ^ (m + 2))) 0 (Iic 0) 0 := by
        simpa using hpoly.hasDerivWithinAt (s := Iic 0)
      exact hsub.congr (fun v hv ↦ by
        rcases (mem_Iic.mp hv).eq_or_lt with rfl | hlt
        · rw [barrierSlack_of_nonneg (m + 1) le_rfl]; simp
        · exact barrierSlack_of_neg (m + 1) hlt)
        (by rw [barrierSlack_of_nonneg (m + 1) le_rfl]; simp)
    have hfull : HasDerivWithinAt (barrierSlack (m + 1)) 0 (Ici 0 ∪ Iic 0) 0 :=
      hd_right.union hd_left
    rw [Ici_union_Iic, hasDerivWithinAt_univ] at hfull
    simpa [barrierSlack_of_nonneg m le_rfl] using hfull
  · have hev : barrierSlack (m + 1) =ᶠ[𝓝 u] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun v hv ↦ barrierSlack_of_nonneg (m + 1) hv.le
    rw [barrierSlack_of_nonneg m hgt.le, mul_zero]
    exact (hasDerivAt_const u 0).congr_of_eventuallyEq hev

private lemma contDiff_barrierSlack : ∀ m : ℕ, ContDiff ℝ (m : ℕ∞ω) (barrierSlack m)
  | 0 => by rw [Nat.cast_zero]; exact contDiff_zero.mpr (continuous_barrierSlack 0)
  | m + 1 => by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun u ↦ (hasDerivAt_barrierSlack m u).hasFDerivAt.differentiableAt, by simp, ?_⟩
      have hfderiv : fderiv ℝ (barrierSlack (m + 1)) =
          fun u ↦ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
            (-(m + 2 : ℝ) * barrierSlack m u) := by
        funext u
        apply ContinuousLinearMap.ext
        intro v
        rw [(hasDerivAt_barrierSlack m u).hasFDerivAt.fderiv]
        simp [smul_eq_mul]
        ring
      rw [hfderiv]
      exact (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).contDiff.comp
        (contDiff_const.mul (contDiff_barrierSlack m))

private noncomputable def slackIter (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => barrierSlack k
  | r + 1 => fun u ↦ -deriv (slackIter k r) u + slackIter k r u

private lemma slackIter_prop (k : ℕ) :
    ∀ r : ℕ, r ≤ k → (∀ u ≥ (0 : ℝ), slackIter k r u = 0) ∧
      ContDiff ℝ ((k - r : ℕ) : ℕ∞ω) (slackIter k r)
  | 0, _ => ⟨fun _ hu ↦ barrierSlack_of_nonneg k hu, contDiff_barrierSlack k⟩
  | r + 1, hr => by
      obtain ⟨hz_prev, hcd_prev⟩ := slackIter_prop k r (Nat.le_of_succ_le hr)
      have hcd1 : ContDiff ℝ (((k - (r + 1) : ℕ) : ℕ∞ω) + 1) (slackIter k r) := by
        simpa [show k - r = k - (r + 1) + 1 by omega] using hcd_prev
      have hd_prev : ContDiff ℝ ((k - (r + 1) : ℕ) : ℕ∞ω) (deriv (slackIter k r)) := by
        have hfl := hcd1.fderiv_right (m := ((k - (r + 1) : ℕ) : ℕ∞ω)) le_rfl
        have heq : deriv (slackIter k r) = fun u ↦ fderiv ℝ (slackIter k r) u 1 := by
          funext u
          have hda : DifferentiableAt ℝ (slackIter k r) u :=
            (hcd1.differentiable (by simp)).differentiableAt
          exact hda.hasFDerivAt.hasDerivAt.deriv
        rw [heq]
        exact hfl.clm_apply contDiff_const
      refine ⟨fun u hu ↦ ?_, hd_prev.neg.add (hcd_prev.of_le (by
        exact_mod_cast (by omega : k - (r + 1) ≤ k - r)))⟩
      have hd0 : deriv (slackIter k r) u = 0 := by
        have hdiff : DifferentiableAt ℝ (slackIter k r) u :=
          (hcd_prev.of_le (by exact_mod_cast (by omega : 1 ≤ k - r))).differentiable
            one_ne_zero u
        have hwithin : HasDerivWithinAt (slackIter k r) 0 (Ici 0) u :=
          (hasDerivWithinAt_const u (Ici 0) 0).congr (fun v hv ↦ hz_prev v hv) (hz_prev u hu)
        have hwithin' := hdiff.hasDerivAt.hasDerivWithinAt (s := Ici 0)
        exact ((uniqueDiffOn_Ici 0 u hu).eq_deriv _ hwithin' hwithin).trans rfl
      simp [slackIter, hd0, hz_prev u hu]

/-- **Counterexample to unqualified NBF viability-set forward invariance**:
for every order `k ≥ 1`, there exist a smooth globally Lipschitz constant vector field `f` on
`EuclideanSpace ℝ (Fin 1)`, a $C^k$ barrier function `h`, linear class-$\mathcal{K}$ gains
`α r = id`, and a global ODE solution `x` starting in `hobfViabilitySet f h α` such that
`IsNthOrderNBFWith f h α` (and `IsNthOrderNBF f h k`) holds, yet `x t ∉ hobfViabilitySet f h α`
(and `h (x t) < 0`) for every `t > 0`. -/
theorem counterexample_unqualified_lemma1 {k : ℕ} (hk : 0 < k) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 1) → ℝ) (α : Fin k → ℝ → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ f ∧ LipschitzWith 0 f ∧ ContDiff ℝ (k : ℕ∞ω) h ∧
      (∀ r : Fin k, ODE.IsClassK (α r) ∧ ContDiff ℝ ⊤ (α r)) ∧
      IsNthOrderNBFWith f h α ∧ IsNthOrderNBF f h k ∧
      ODE.IsGlobalForwardODESol f Set.univ 0 x ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ hobfViabilitySet f h α ∧
      ∀ t > (0 : ℝ), x t ∉ hobfViabilitySet f h α ∧ h (x t) < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ -e₀
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ barrierSlack k (p₀ z)
  let α : Fin k → ℝ → ℝ := fun _ ↦ id
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (-t) • e₀
  have hpsi_eq : ∀ r : Fin (k + 1), ∀ z : EuclideanSpace ℝ (Fin 1),
      hobfPsi f h α r z = slackIter k r.1 (p₀ z) := by
    refine Fin.induction (fun z ↦ by simp [h, slackIter]) (fun r ih z ↦ ?_)
    have hfun : hobfPsi f h α r.castSucc = fun w ↦ slackIter k r.1 (p₀ w) := funext ih
    have hcd : ContDiff ℝ ((k - r.1 : ℕ) : ℕ∞ω) (slackIter k r.1) :=
      (slackIter_prop k r.1 r.2.le).2
    have hdiff_s : DifferentiableAt ℝ (slackIter k r.1) (p₀ z) :=
      (hcd.of_le (by exact_mod_cast (by omega : 1 ≤ k - r.1))).differentiable one_ne_zero (p₀ z)
    have hfderiv : fderiv ℝ (fun w ↦ slackIter k r.1 (p₀ w)) z =
        (deriv (slackIter k r.1) (p₀ z)) • p₀ := by
      have hc := hdiff_s.hasDerivAt.comp_hasFDerivAt z p₀.hasFDerivAt
      simpa [Function.comp_def, smul_eq_mul] using hc.fderiv
    have hp₀_e₀ : p₀ (-e₀) = -1 := by simp [p₀, e₀]
    rw [hobfPsi_succ, hfun, Dynamics.lieDeriv_def, hfderiv]
    simp [f, hp₀_e₀, slackIter, α]
  have hnbf_with : IsNthOrderNBFWith f h α := by
    refine ⟨(contDiff_barrierSlack k).comp p₀.contDiff,
      fun _ ↦ ⟨ODE.isClassK_id, differentiable_id⟩, fun z hz ↦ ?_⟩
    have hz0 : 0 ≤ p₀ z := by
      have h0 := (mem_hobfViabilitySet_iff.mp hz) ⟨0, hk⟩
      rw [hpsi_eq] at h0
      by_contra hlt
      have hneg := barrierSlack_of_neg k (not_le.mp hlt)
      have hpos : 0 < (-p₀ z) ^ (k + 1) := pow_pos (by linarith [not_le.mp hlt]) (k + 1)
      simp only [Fin.castSucc_mk, slackIter] at h0
      linarith
    rw [hpsi_eq, Fin.val_last, (slackIter_prop k k le_rfl).1 (p₀ z) hz0]
  have hx_sol : ODE.IsGlobalForwardODESol f Set.univ 0 x := by
    refine ⟨by simp [x], fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    have hd : HasDerivAt x ((-1 : ℝ) • e₀) t := by
      simpa [x] using ((hasDerivAt_id' t).neg).smul_const e₀
    simpa [f, neg_one_smul] using hd.hasDerivWithinAt (s := Ici 0)
  refine ⟨f, h, α, x, contDiff_const, LipschitzWith.const (-e₀), hnbf_with.1,
    fun _ ↦ ⟨ODE.isClassK_id, contDiff_id⟩, hnbf_with, ⟨α, hnbf_with⟩, hx_sol, ?_, fun t ht ↦ ?_⟩
  · rw [mem_hobfViabilitySet_iff]
    intro r
    rw [hpsi_eq, Fin.val_castSucc, (slackIter_prop k r.1 r.2.le).1 (p₀ 0) (by simp [p₀])]
  · have hpx : p₀ (x t) = -t := by simp [p₀, x, e₀]
    have hneg : h (x t) < 0 := by
      dsimp [h]
      rw [hpx, barrierSlack_of_neg k (by linarith)]
      have hpos : 0 < (-(-t)) ^ (k + 1) := pow_pos (by linarith) (k + 1)
      linarith
    exact ⟨fun hmem ↦ by
      have h0 : 0 ≤ h (x t) := hobfViabilitySet_subset_safeSet hk f h α hmem
      linarith, hneg⟩

private lemma exists_closed_exit_last {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} {Ω : Set E}
    (hcont : ∀ r : Fin k, ContinuousOn (hobfPsi f h α r.castSucc) Ω)
    {x : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (hx_cont : ContinuousOn x (Icc 0 t))
    (hx_dom : ∀ s ∈ Icc 0 t, x s ∈ Ω) (hx0 : x 0 ∈ hobfViabilitySet f h α)
    (hxt : x t ∉ hobfViabilitySet f h α) :
    ∃ tstar ∈ Ico 0 t, x tstar ∈ hobfViabilitySet f h α ∧
      ∀ s ∈ Ioc tstar t, x s ∉ hobfViabilitySet f h α := by
  let S : Set ℝ := {s ∈ Icc 0 t | x s ∈ hobfViabilitySet f h α}
  have hS_eq : S = Icc 0 t ∩ ⋂ r : Fin k,
      {s ∈ Icc 0 t | 0 ≤ hobfPsi f h α r.castSucc (x s)} := by
    ext s
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_hobfViabilitySet_iff]
    exact ⟨fun ⟨hs, hr⟩ ↦ ⟨hs, fun r ↦ ⟨hs, hr r⟩⟩, fun ⟨hs, hr⟩ ↦ ⟨hs, fun r ↦ (hr r).2⟩⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine isClosed_Icc.inter (isClosed_iInter fun r ↦ ?_)
    exact ((hcont r).comp hx_cont fun s hs ↦ hx_dom s hs).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let tstar : ℝ := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hx0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ hxt (heq ▸ hmem.2)
  refine ⟨tstar, ⟨hmem.1.1, hlt⟩, hmem.2, fun s hs hxs ↦ ?_⟩
  exact (not_le_of_gt hs.1) (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩
    ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hxs⟩)

private lemma hobfPsi_downward_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) f Ω)
    (hh : ContDiffOn ℝ (k : ℕ∞ω) h Ω)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (hα0 : ∀ r : Fin k, α r 0 = 0) (hα_diff0 : ∀ r : Fin k, DifferentiableAt ℝ (α r) 0)
    {x : ℝ → E} {tstar t₁ : ℝ}
    (hx_cont : ContinuousOn x (Icc tstar t₁))
    (hx_dom : ∀ s ∈ Icc tstar t₁, x s ∈ Ω)
    (hx_deriv : ∀ s ∈ Ico tstar t₁, HasDerivWithinAt x (f (x s)) (Ici s) s)
    (hx_start : x tstar ∈ hobfViabilitySet f h α)
    (htop : ∀ r : Fin k, k - 1 - r.1 = 0 →
      ∀ s ∈ Icc tstar t₁, 0 ≤ hobfPsi f h α r.castSucc (x s)) :
    ∀ s ∈ Icc tstar t₁, x s ∈ hobfViabilitySet f h α := by
  have hdown : ∀ d : ℕ, ∀ r : Fin k, k - 1 - r.1 = d →
      ∀ s ∈ Icc tstar t₁, 0 ≤ hobfPsi f h α r.castSucc (x s) := by
    intro d
    induction d with
    | zero => exact htop
    | succ d ih =>
        intro r hr
        have hr_succ_lt : r.1 + 1 < k := by omega
        let r' : Fin k := ⟨r.1 + 1, hr_succ_lt⟩
        have hih := ih r' (by dsimp [r']; omega)
        have hcast : r'.castSucc = r.succ := rfl
        have hg_cont : ContinuousOn (fun s ↦ hobfPsi f h α r.castSucc (x s)) (Icc tstar t₁) :=
          (continuousOn_hobfPsi hΩ hf hh hα r.castSucc).comp hx_cont hx_dom
        have hgd : ∀ s ∈ Ico tstar t₁, HasDerivWithinAt (fun u ↦ hobfPsi f h α r.castSucc (x u))
            (hobfPsi f h α r.succ (x s) - α r (hobfPsi f h α r.castSucc (x s))) (Ici s) s :=
          fun s hs ↦ hasDerivWithinAt_hobfPsi_castSucc hΩ hf hh hα r
            (hx_dom s (Ico_subset_Icc_self hs)) (hx_deriv s hs)
        refine nonneg_of_hasDerivWithinAt_add_differentiableAt_Icc (hα0 r) (hα_diff0 r) hg_cont
          ((mem_hobfViabilitySet_iff.mp hx_start) r) hgd fun s hs ↦ ?_
        have hsucc_nonneg := hih s (Ico_subset_Icc_self hs)
        rw [hcast] at hsucc_nonneg
        linarith
  intro s hs
  rw [mem_hobfViabilitySet_iff]
  intro r
  exact hdown (k - 1 - r.1) r rfl s hs

/-- **High-order NBF forward invariance (neighborhood form, local trajectories)**: if `f` is
$C^{k-1}$ on open `Ω`, `h` is $C^k$ on `Ω`, each `α r` is $C^{k-1-r}$ with `α r 0 = 0` and
`DifferentiableAt ℝ (α r) 0`, and `0 ≤ hobfPsi f h α (Fin.last k)` on an open neighborhood `U` of
`hobfViabilitySet f h α ∩ Ω`, then every local forward ODE solution in `Ω` starting in
`hobfViabilitySet f h α` stays in `hobfViabilitySet f h α` on `[0, T]`. -/
theorem mem_hobfViabilitySet_of_isLocalForwardODESol_of_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} {Ω U : Set E}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hSU : hobfViabilitySet f h α ∩ Ω ⊆ U)
    (hf : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) f Ω) (hh : ContDiffOn ℝ (k : ℕ∞ω) h Ω)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (hα0 : ∀ r : Fin k, α r 0 = 0) (hα_diff0 : ∀ r : Fin k, DifferentiableAt ℝ (α r) 0)
    (hpsi : ∀ x ∈ U ∩ Ω, 0 ≤ hobfPsi f h α (Fin.last k) x)
    {x₀ : E} {T : ℝ} {x : ℝ → E} (hx₀ : x₀ ∈ hobfViabilitySet f h α)
    (hx : ODE.IsLocalForwardODESol f Ω x₀ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t ∈ hobfViabilitySet f h α := by
  by_cases hxt : x t ∈ hobfViabilitySet f h α
  · exact hxt
  · exfalso
    have hx_cont_t : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono (Icc_subset_Icc_right ht.2)
    have hx_dom_t : ∀ s ∈ Icc 0 t, x s ∈ Ω := fun s hs ↦ hx.mem_domain ⟨hs.1, hs.2.trans ht.2⟩
    have hx0_mem : x 0 ∈ hobfViabilitySet f h α := hx.apply_zero ▸ hx₀
    obtain ⟨tstar, htstar, hx_tstar, hx_out⟩ := exists_closed_exit_last
      (fun r ↦ continuousOn_hobfPsi hΩ hf hh hα r.castSucc) ht.1 hx_cont_t hx_dom_t hx0_mem hxt
    have htstar_U : x tstar ∈ U :=
      hSU ⟨hx_tstar, hx.mem_domain ⟨htstar.1, htstar.2.le.trans ht.2⟩⟩
    have htend : ContinuousWithinAt x (Icc 0 T) tstar :=
      hx.continuousOn tstar ⟨htstar.1, htstar.2.le.trans ht.2⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (htend (hU.mem_nhds htstar_U))
    let t₁ : ℝ := min t (tstar + δ / 2)
    have htstar_lt_t₁ : tstar < t₁ := lt_min htstar.2 (by linarith)
    have ht₁_le_t : t₁ ≤ t := min_le_left _ _
    have hx_U : ∀ s ∈ Icc tstar t₁, x s ∈ U := fun s hs ↦ by
      refine hball ⟨?_, ⟨htstar.1.trans hs.1, (hs.2.trans ht₁_le_t).trans ht.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, min_le_right t (tstar + δ / 2)]
    have hx_mem_t₁ := hobfPsi_downward_nonneg hΩ hf hh hα hα0 hα_diff0
      (hx.continuousOn.mono fun _ hs ↦ ⟨htstar.1.trans hs.1, (hs.2.trans ht₁_le_t).trans ht.2⟩)
      (fun s hs ↦ hx.mem_domain ⟨htstar.1.trans hs.1, (hs.2.trans ht₁_le_t).trans ht.2⟩)
      (fun s hs ↦ hx.hasDerivWithinAt_Ici
        ⟨htstar.1.trans hs.1, (hs.2.trans_le ht₁_le_t).trans_le ht.2⟩)
      hx_tstar (fun r hr s hs ↦ ?_) t₁ ⟨htstar_lt_t₁.le, le_rfl⟩
    · exact hx_out t₁ ⟨htstar_lt_t₁, ht₁_le_t⟩ hx_mem_t₁
    · have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) r.2
      have hsucc : r.succ = Fin.last k := Fin.ext (by dsimp; omega)
      have htop_s : 0 ≤ hobfPsi f h α (Fin.last k) (x s) :=
        hpsi (x s) ⟨hx_U s hs, hx.mem_domain ⟨htstar.1.trans hs.1,
          (hs.2.trans ht₁_le_t).trans ht.2⟩⟩
      rw [← hsucc] at htop_s
      have hg_cont : ContinuousOn (fun u ↦ hobfPsi f h α r.castSucc (x u)) (Icc tstar t₁) :=
        (continuousOn_hobfPsi hΩ hf hh hα r.castSucc).comp
          (hx.continuousOn.mono fun _ hu ↦ ⟨htstar.1.trans hu.1,
            (hu.2.trans ht₁_le_t).trans ht.2⟩)
          (fun _ hu ↦ hx.mem_domain ⟨htstar.1.trans hu.1, (hu.2.trans ht₁_le_t).trans ht.2⟩)
      have hgd : ∀ u ∈ Ico tstar t₁, HasDerivWithinAt (fun w ↦ hobfPsi f h α r.castSucc (x w))
          (hobfPsi f h α r.succ (x u) - α r (hobfPsi f h α r.castSucc (x u))) (Ici u) u :=
        fun u hu ↦ hasDerivWithinAt_hobfPsi_castSucc hΩ hf hh hα r
          (hx.mem_domain ⟨htstar.1.trans hu.1, (hu.2.le.trans ht₁_le_t).trans ht.2⟩)
          (hx.hasDerivWithinAt_Ici ⟨htstar.1.trans hu.1, (hu.2.trans_le ht₁_le_t).trans_le ht.2⟩)
      exact nonneg_of_hasDerivWithinAt_add_differentiableAt_Icc (hα0 r) (hα_diff0 r) hg_cont
        ((mem_hobfViabilitySet_iff.mp hx_tstar) r) hgd
        (fun u hu ↦ by
          have htop_u := hpsi (x u) ⟨hx_U u (Ico_subset_Icc_self hu),
            hx.mem_domain ⟨htstar.1.trans hu.1, (hu.2.le.trans ht₁_le_t).trans ht.2⟩⟩
          rw [← hsucc] at htop_u
          linarith) s hs

/-- **High-order NBF forward invariance (neighborhood form on an open domain `Ω`)**:
forward invariance of `hobfViabilitySet f h α` on `Ω` under `0 ≤ hobfPsi f h α (Fin.last k)` on
an open neighborhood `U` of `hobfViabilitySet f h α ∩ Ω`. -/
theorem hobfViabilitySet_isForwardInvariantOn_of_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} {Ω U : Set E}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hSU : hobfViabilitySet f h α ∩ Ω ⊆ U)
    (hf : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) f Ω) (hh : ContDiffOn ℝ (k : ℕ∞ω) h Ω)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (hα0 : ∀ r : Fin k, α r 0 = 0) (hα_diff0 : ∀ r : Fin k, DifferentiableAt ℝ (α r) 0)
    (hpsi : ∀ x ∈ U ∩ Ω, 0 ≤ hobfPsi f h α (Fin.last k) x) :
    ODE.IsForwardInvariantOn f Ω (hobfViabilitySet f h α) := fun _ hx₀ _ hx _ ht ↦
  mem_hobfViabilitySet_of_isLocalForwardODESol_of_nhds hΩ hU hSU hf hh hα hα0 hα_diff0 hpsi hx₀
    (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- **High-order NBF forward invariance (global neighborhood form on `Set.univ`)**. -/
theorem hobfViabilitySet_isForwardInvariant_of_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} {U : Set E}
    (hU : IsOpen U) (hSU : hobfViabilitySet f h α ⊆ U)
    (hf : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) f) (hh : ContDiff ℝ (k : ℕ∞ω) h)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (hα0 : ∀ r : Fin k, α r 0 = 0) (hα_diff0 : ∀ r : Fin k, DifferentiableAt ℝ (α r) 0)
    (hpsi : ∀ x ∈ U, 0 ≤ hobfPsi f h α (Fin.last k) x) :
    ODE.IsForwardInvariant f (hobfViabilitySet f h α) :=
  hobfViabilitySet_isForwardInvariantOn_of_nhds isOpen_univ hU (fun _ hx ↦ hSU hx.1)
    hf.contDiffOn hh.contDiffOn hα hα0 hα_diff0 fun x hx ↦ hpsi x hx.1

/-- **High-order NBF forward invariance (global `Set.univ` inequality form)**: if
`0 ≤ hobfPsi f h α (Fin.last k) x` for all `x : E`, then `hobfViabilitySet f h α` is globally
forward invariant. -/
theorem hobfViabilitySet_isForwardInvariant_of_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ}
    (hf : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) f) (hh : ContDiff ℝ (k : ℕ∞ω) h)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (hα0 : ∀ r : Fin k, α r 0 = 0) (hα_diff0 : ∀ r : Fin k, DifferentiableAt ℝ (α r) 0)
    (hpsi : ∀ x : E, 0 ≤ hobfPsi f h α (Fin.last k) x) :
    ODE.IsForwardInvariant f (hobfViabilitySet f h α) :=
  hobfViabilitySet_isForwardInvariant_of_nhds isOpen_univ (subset_univ _) hf hh hα hα0 hα_diff0
    fun x _ ↦ hpsi x

/-- **Node-level viability corollary**: under `IsNthOrderNBFWith f h α` with `0 < k`, `C^{k-1}`
drift `f`, $C^{k-1-r}$ gains `α r`, and `0 ≤ hobfPsi f h α (Fin.last k)` on an open neighborhood
`U` of `hobfViabilitySet f h α`, any global trajectory starting in `hobfViabilitySet f h α`
satisfies `0 ≤ h (x t)` for all `t ≥ 0`. -/
theorem safeSet_mem_of_isNthOrderNBFWith_of_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (hk : 0 < k) {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ}
    {U : Set E} (hnbf : IsNthOrderNBFWith f h α) (hU : IsOpen U)
    (hSU : hobfViabilitySet f h α ⊆ U) (hf : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) f)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (hpsi : ∀ x ∈ U, 0 ≤ hobfPsi f h α (Fin.last k) x)
    {x₀ : E} (hx₀ : x₀ ∈ hobfViabilitySet f h α) {x : ℝ → E}
    (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ {z : E | 0 ≤ h z} :=
  hobfViabilitySet_subset_safeSet hk f h α <|
    hobfViabilitySet_isForwardInvariant_of_nhds hU hSU hf hnbf.1 hα
      (fun r ↦ (hnbf.2.1 r).1.map_zero) (fun r ↦ (hnbf.2.1 r).2.differentiableAt) hpsi
      x₀ hx₀ x hx t ht

/-- **High-order NBF forward invariance (strict boundary / Nagumo tangency form, local
trajectories)**: for `0 < k`, if `hobfPsi f h α ⟨k - 1, _⟩ x = 0 → 0 < hobfPsi f h α (Fin.last k) x`
for every `x ∈ hobfViabilitySet f h α ∩ Ω`, then `hobfViabilitySet f h α` is forward invariant
along every local forward ODE solution in `Ω`. -/
theorem mem_hobfViabilitySet_of_isLocalForwardODESol_of_strict_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (hk : 0 < k)
    {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) f Ω)
    (hh : ContDiffOn ℝ (k : ℕ∞ω) h Ω)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (hα0 : ∀ r : Fin k, α r 0 = 0) (hα_diff0 : ∀ r : Fin k, DifferentiableAt ℝ (α r) 0)
    (hstrict : ∀ x ∈ hobfViabilitySet f h α ∩ Ω,
      hobfPsi f h α (⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : Fin k).castSucc x = 0 →
        0 < hobfPsi f h α (Fin.last k) x)
    {x₀ : E} {T : ℝ} {x : ℝ → E} (hx₀ : x₀ ∈ hobfViabilitySet f h α)
    (hx : ODE.IsLocalForwardODESol f Ω x₀ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t ∈ hobfViabilitySet f h α := by
  by_cases hxt : x t ∈ hobfViabilitySet f h α
  · exact hxt
  · exfalso
    have hx_cont_t : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono (Icc_subset_Icc_right ht.2)
    have hx_dom_t : ∀ s ∈ Icc 0 t, x s ∈ Ω := fun s hs ↦ hx.mem_domain ⟨hs.1, hs.2.trans ht.2⟩
    have hx0_mem : x 0 ∈ hobfViabilitySet f h α := hx.apply_zero ▸ hx₀
    obtain ⟨tstar, htstar, hx_tstar, hx_out⟩ := exists_closed_exit_last
      (fun r ↦ continuousOn_hobfPsi hΩ hf hh hα r.castSucc) ht.1 hx_cont_t hx_dom_t hx0_mem hxt
    let r₀ : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    let g₀ : ℝ → ℝ := fun s ↦ hobfPsi f h α r₀.castSucc (x s)
    have hg₀_tstar : 0 ≤ g₀ tstar := (mem_hobfViabilitySet_iff.mp hx_tstar) r₀
    have hex_t₁ : ∃ t₁ ∈ Ioc tstar t, ∀ s ∈ Icc tstar t₁, 0 ≤ g₀ s := by
      rcases hg₀_tstar.eq_or_lt with hzero | hpos
      · have hzero' : hobfPsi f h α r₀.castSucc (x tstar) = 0 := hzero.symm
        have htop_pos : 0 < hobfPsi f h α (Fin.last k) (x tstar) :=
          hstrict (x tstar) ⟨hx_tstar, hx.mem_domain ⟨htstar.1, htstar.2.le.trans ht.2⟩⟩ hzero'
        have hr₀_succ : r₀.succ = Fin.last k := Fin.ext (by dsimp [r₀]; omega)
        have hderiv : HasDerivWithinAt g₀ (hobfPsi f h α (Fin.last k) (x tstar)) (Ici tstar)
            tstar := by
          have hd := hasDerivWithinAt_hobfPsi_castSucc hΩ hf hh hα r₀
            (hx.mem_domain ⟨htstar.1, htstar.2.le.trans ht.2⟩)
            (hx.hasDerivWithinAt_Ici ⟨htstar.1, htstar.2.trans_le ht.2⟩)
          have hval : hobfPsi f h α r₀.succ (x tstar) -
              α r₀ (hobfPsi f h α r₀.castSucc (x tstar)) =
              hobfPsi f h α (Fin.last k) (x tstar) := by
            rw [hr₀_succ, hzero', hα0 r₀, sub_zero]
          exact hd.congr_deriv hval
        have hslope : Tendsto (slope g₀ tstar) (𝓝[>] tstar)
            (𝓝 (hobfPsi f h α (Fin.last k) (x tstar))) :=
          (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left
            (nhdsWithin_mono tstar fun _ (hs : tstar < _) ↦ ⟨hs.le, hs.ne'⟩)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
          (hslope (Ioi_mem_nhds htop_pos))
        let t₁ : ℝ := min t (tstar + δ / 2)
        have htstar_lt_t₁ : tstar < t₁ := lt_min htstar.2 (by linarith)
        refine ⟨t₁, ⟨htstar_lt_t₁, min_le_left _ _⟩, fun s hs ↦ ?_⟩
        rcases hs.1.eq_or_lt with rfl | hlt
        · exact hg₀_tstar
        · have hmem_ball : s ∈ Metric.ball tstar δ ∩ Ioi tstar := by
            refine ⟨?_, hlt⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
            linarith [hs.2, min_le_right t (tstar + δ / 2)]
          have hsp : 0 < slope g₀ tstar s := hball hmem_ball
          rw [slope_def_field, ← hzero, sub_zero] at hsp
          have hgs_pos : 0 < g₀ s := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hsp
          exact hgs_pos.le
      · have hg₀_cont : ContinuousWithinAt g₀ (Icc 0 T) tstar :=
          ((continuousOn_hobfPsi hΩ hf hh hα r₀.castSucc) (x tstar)
            (hx.mem_domain ⟨htstar.1, htstar.2.le.trans ht.2⟩)).comp
            (hx.continuousOn tstar ⟨htstar.1, htstar.2.le.trans ht.2⟩)
            (fun _ hs ↦ hx.mem_domain hs)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hg₀_cont (Ioi_mem_nhds hpos))
        let t₁ : ℝ := min t (tstar + δ / 2)
        have htstar_lt_t₁ : tstar < t₁ := lt_min htstar.2 (by linarith)
        refine ⟨t₁, ⟨htstar_lt_t₁, min_le_left _ _⟩, fun s hs ↦ ?_⟩
        have hs_mem : s ∈ Metric.ball tstar δ ∩ Icc 0 T := by
          refine ⟨?_, ⟨htstar.1.trans hs.1, (hs.2.trans (min_le_left _ _)).trans ht.2⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2, min_le_right t (tstar + δ / 2)]
        exact (hball hs_mem).le
    obtain ⟨t₁, ht₁, htop_bound⟩ := hex_t₁
    have hx_mem_t₁ := hobfPsi_downward_nonneg hΩ hf hh hα hα0 hα_diff0
      (hx.continuousOn.mono fun _ hs ↦ ⟨htstar.1.trans hs.1, (hs.2.trans ht₁.2).trans ht.2⟩)
      (fun s hs ↦ hx.mem_domain ⟨htstar.1.trans hs.1, (hs.2.trans ht₁.2).trans ht.2⟩)
      (fun s hs ↦ hx.hasDerivWithinAt_Ici
        ⟨htstar.1.trans hs.1, (hs.2.trans_le ht₁.2).trans_le ht.2⟩)
      hx_tstar (fun r _ ↦ by
        have hreq : r = r₀ := Fin.ext (by dsimp [r₀]; omega)
        rw [hreq]
        exact htop_bound) t₁ ⟨ht₁.1.le, le_rfl⟩
    exact hx_out t₁ ht₁ hx_mem_t₁

/-- **High-order NBF forward invariance (strict boundary form on an open domain `Ω`)**:
for `0 < k`, forward invariance of `hobfViabilitySet f h α` on `Ω` under the boundary condition
`hobfPsi f h α ⟨k - 1, _⟩ x = 0 → 0 < hobfPsi f h α (Fin.last k) x` on
`hobfViabilitySet f h α ∩ Ω`. -/
theorem hobfViabilitySet_isForwardInvariantOn_of_strict_boundary {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (hk : 0 < k) {f : E → E} {h : E → ℝ}
    {α : Fin k → ℝ → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ((k - 1 : ℕ) : ℕ∞ω) f Ω)
    (hh : ContDiffOn ℝ (k : ℕ∞ω) h Ω)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (hα0 : ∀ r : Fin k, α r 0 = 0) (hα_diff0 : ∀ r : Fin k, DifferentiableAt ℝ (α r) 0)
    (hstrict : ∀ x ∈ hobfViabilitySet f h α ∩ Ω,
      hobfPsi f h α (⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : Fin k).castSucc x = 0 →
        0 < hobfPsi f h α (Fin.last k) x) :
    ODE.IsForwardInvariantOn f Ω (hobfViabilitySet f h α) := fun _ hx₀ _ hx _ ht ↦
  mem_hobfViabilitySet_of_isLocalForwardODESol_of_strict_boundary hk hΩ hf hh hα hα0 hα_diff0
    hstrict hx₀ (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- **High-order NBF forward invariance (global strict boundary form on `Set.univ`)**. -/
theorem hobfViabilitySet_isForwardInvariant_of_strict_boundary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (hk : 0 < k) {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ}
    (hf : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) f) (hh : ContDiff ℝ (k : ℕ∞ω) h)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (hα0 : ∀ r : Fin k, α r 0 = 0) (hα_diff0 : ∀ r : Fin k, DifferentiableAt ℝ (α r) 0)
    (hstrict : ∀ x ∈ hobfViabilitySet f h α,
      hobfPsi f h α (⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : Fin k).castSucc x = 0 →
        0 < hobfPsi f h α (Fin.last k) x) :
    ODE.IsForwardInvariant f (hobfViabilitySet f h α) :=
  hobfViabilitySet_isForwardInvariantOn_of_strict_boundary hk isOpen_univ hf.contDiffOn
    hh.contDiffOn hα hα0 hα_diff0 fun x hx ↦ hstrict x hx.1

/-- **High-order NBF forward invariance (strict positivity on the viability set)**: if
`0 < hobfPsi f h α (Fin.last k) x` for all `x ∈ hobfViabilitySet f h α`, then
`hobfViabilitySet f h α` is globally forward invariant (with no open-neighborhood assumption). -/
theorem hobfViabilitySet_isForwardInvariant_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {f : E → E} {h : E → ℝ} {α : Fin k → ℝ → ℝ}
    (hf : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) f) (hh : ContDiff ℝ (k : ℕ∞ω) h)
    (hα : ∀ r : Fin k, ContDiff ℝ ((k - 1 - r.1 : ℕ) : ℕ∞ω) (α r))
    (hα0 : ∀ r : Fin k, α r 0 = 0) (hα_diff0 : ∀ r : Fin k, DifferentiableAt ℝ (α r) 0)
    (hpos : ∀ x ∈ hobfViabilitySet f h α, 0 < hobfPsi f h α (Fin.last k) x) :
    ODE.IsForwardInvariant f (hobfViabilitySet f h α) := by
  cases k with
  | zero =>
      intro _ hx₀ _ _ _ _
      simp [hobfViabilitySet_def]
  | succ m =>
      exact hobfViabilitySet_isForwardInvariant_of_strict_boundary (Nat.succ_pos m) hf hh hα
        hα0 hα_diff0 fun x hx _ ↦ hpos x hx

end CounterexampleAndLemma1

/-! ## 4. Concrete $k = 2$ Double-Integrator Active Witness on `EuclideanSpace ℝ (Fin 2)` -/

section DoubleIntegratorWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def p20 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
private noncomputable def p21 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

/-- Critically damped planar double-integrator vector field on `EuclideanSpace ℝ (Fin 2)`:
$\dot{x}_0 = x_1$, $\dot{x}_1 = -x_0 - 2 x_1$. -/
noncomputable def doubleIntDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (-x 0 - 2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Linear barrier function $h(x) = 1 - x_0$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleIntBarrier (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 - x 0

/-- Linear class-$\mathcal{K}$ gains $\alpha_0 = \alpha_1 = \mathrm{id}$ for `doubleIntBarrier`. -/
def doubleIntAlpha : Fin 2 → ℝ → ℝ := fun _ ↦ id

/-- Explicit boundary-originating solution $x(t) = (t e^{-t}, (1 - t) e^{-t})$ of
`doubleIntDrift` starting at $x(0) = (0, 1) \in \partial \mathcal{C}^2$. -/
noncomputable def doubleIntSol (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (t * Real.exp (-t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    ((1 - t) * Real.exp (-t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma doubleIntDrift_eq_clm :
    doubleIntDrift =
      ⇑(p21.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (-p20 - (2 : ℝ) • p21).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := by
  ext x i
  simp only [doubleIntDrift, p20, p21]
  rfl

private lemma doubleIntBarrier_eq : doubleIntBarrier = fun x ↦ 1 - p20 x := rfl

private lemma doubleIntDrift_apply_zero (x : E2) : doubleIntDrift x 0 = x 1 := by
  change ((x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (-x 0 - 2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = x.ofLp 1
  simp

private lemma doubleIntDrift_apply_one (x : E2) : doubleIntDrift x 1 = -x 0 - 2 * x 1 := by
  change ((x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (-x 0 - 2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = -x.ofLp 0 - 2 * x.ofLp 1
  simp

/-- Exact evaluation $\psi^0(x) = 1 - x_0$ for the double-integrator witness. -/
theorem doubleInt_hobfPsi_zero (x : EuclideanSpace ℝ (Fin 2)) :
    hobfPsi doubleIntDrift doubleIntBarrier doubleIntAlpha 0 x = 1 - x 0 := by
  simp [doubleIntBarrier]

/-- Exact evaluation $\psi^1(x) = 1 - x_0 - x_1$ for the double-integrator witness. -/
theorem doubleInt_hobfPsi_one (x : EuclideanSpace ℝ (Fin 2)) :
    hobfPsi doubleIntDrift doubleIntBarrier doubleIntAlpha 1 x = 1 - x 0 - x 1 := by
  have h0 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  rw [h0, hobfPsi_succ, hc0, hobfPsi_zero, doubleIntBarrier_eq]
  have hf : fderiv ℝ (fun y : E2 ↦ 1 - p20 y) x = -p20 := by
    simpa using ((hasFDerivAt_const (1 : ℝ) x).fun_sub p20.hasFDerivAt).fderiv
  rw [Dynamics.lieDeriv_def, hf]
  change -(p20 (doubleIntDrift x)) + (1 - p20 x) = 1 - x 0 - x 1
  have hp0 : p20 (doubleIntDrift x) = x 1 := doubleIntDrift_apply_zero x
  have hx0 : p20 x = x 0 := rfl
  linarith

/-- Exact evaluation $\psi^2(x) = 1$ everywhere on `EuclideanSpace ℝ (Fin 2)` for the
double-integrator witness. -/
theorem doubleInt_hobfPsi_two (x : EuclideanSpace ℝ (Fin 2)) :
    hobfPsi doubleIntDrift doubleIntBarrier doubleIntAlpha (Fin.last 2) x = 1 := by
  have h2 : Fin.last 2 = (1 : Fin 2).succ := rfl
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have hfun : hobfPsi doubleIntDrift doubleIntBarrier doubleIntAlpha 1 =
      fun y : E2 ↦ 1 - p20 y - p21 y := funext fun y ↦ by
    simpa [p20, p21] using doubleInt_hobfPsi_one y
  rw [h2, hobfPsi_succ, h1, hfun]
  have hf : fderiv ℝ (fun y : E2 ↦ 1 - p20 y - p21 y) x = -p20 - p21 := by
    simpa using
      (((hasFDerivAt_const (1 : ℝ) x).fun_sub p20.hasFDerivAt).fun_sub p21.hasFDerivAt).fderiv
  rw [Dynamics.lieDeriv_def, hf]
  change -(p20 (doubleIntDrift x)) - p21 (doubleIntDrift x) + (1 - p20 x - p21 x) = 1
  have hp0 : p20 (doubleIntDrift x) = x 1 := doubleIntDrift_apply_zero x
  have hp1 : p21 (doubleIntDrift x) = -x 0 - 2 * x 1 := doubleIntDrift_apply_one x
  have hx0 : p20 x = x 0 := rfl
  have hx1 : p21 x = x 1 := rfl
  linarith

/-- **Concrete $k = 2$ double-integrator active witness**: verifies `IsNthOrderNBF`,
`IsNthOrderNBFWith`, forward invariance of `C^1 ∩ C^2`, non-triviality of `C^1 ∩ C^2`, and an
explicit boundary-originating global ODE trajectory remaining inside `C^1 ∩ C^2` and
`{x | 0 ≤ h x}` for all `t ≥ 0`. -/
theorem doubleInt_nbf_witness :
    IsNthOrderNBF doubleIntDrift doubleIntBarrier 2 ∧
    IsNthOrderNBFWith doubleIntDrift doubleIntBarrier doubleIntAlpha ∧
    ODE.IsForwardInvariant doubleIntDrift
      (hobfViabilitySet doubleIntDrift doubleIntBarrier doubleIntAlpha) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      hobfViabilitySet doubleIntDrift doubleIntBarrier doubleIntAlpha ∧
    ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∉
      hobfViabilitySet doubleIntDrift doubleIntBarrier doubleIntAlpha ∧
    ODE.IsGlobalForwardODESol doubleIntDrift Set.univ
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) doubleIntSol ∧
    ∀ t ≥ (0 : ℝ),
      doubleIntSol t ∈ hobfViabilitySet doubleIntDrift doubleIntBarrier doubleIntAlpha ∧
      0 ≤ doubleIntBarrier (doubleIntSol t) := by
  let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hdrift_cd : ContDiff ℝ ((2 - 1 : ℕ) : ℕ∞ω) doubleIntDrift := by
    rw [doubleIntDrift_eq_clm]
    exact ContinuousLinearMap.contDiff _ |>.of_le le_top
  have hbar_cd : ContDiff ℝ (2 : ℕ∞ω) doubleIntBarrier := by
    rw [doubleIntBarrier_eq]
    exact (contDiff_const.sub p20.contDiff).of_le le_top
  have hnbf_with : IsNthOrderNBFWith doubleIntDrift doubleIntBarrier doubleIntAlpha :=
    ⟨hbar_cd, fun _ ↦ ⟨ODE.isClassK_id, differentiable_id⟩, fun x _ ↦ by
      rw [doubleInt_hobfPsi_two]; norm_num⟩
  have hinv : ODE.IsForwardInvariant doubleIntDrift
      (hobfViabilitySet doubleIntDrift doubleIntBarrier doubleIntAlpha) :=
    hobfViabilitySet_isForwardInvariant_of_univ hdrift_cd hbar_cd
      (fun _ ↦ contDiff_id.of_le le_top) (fun _ ↦ rfl) (fun _ ↦ differentiableAt_id)
      fun x ↦ by rw [doubleInt_hobfPsi_two]; norm_num
  have hzero_mem : (0 : E2) ∈
      hobfViabilitySet doubleIntDrift doubleIntBarrier doubleIntAlpha := by
    rw [mem_hobfViabilitySet_iff]
    intro r
    fin_cases r
    · change 0 ≤ hobfPsi doubleIntDrift doubleIntBarrier doubleIntAlpha 0 0
      rw [doubleInt_hobfPsi_zero]; simp
    · change 0 ≤ hobfPsi doubleIntDrift doubleIntBarrier doubleIntAlpha 1 0
      rw [doubleInt_hobfPsi_one]; simp
  have htwo_not_mem : ((2 : ℝ) • e₀) ∉
      hobfViabilitySet doubleIntDrift doubleIntBarrier doubleIntAlpha := fun hmem ↦ by
    have h0 := (mem_hobfViabilitySet_iff.mp hmem) (0 : Fin 2)
    change 0 ≤ hobfPsi doubleIntDrift doubleIntBarrier doubleIntAlpha 0 ((2 : ℝ) • e₀) at h0
    rw [doubleInt_hobfPsi_zero] at h0
    have hx0 : ((2 : ℝ) • e₀) 0 = 2 := by
      change ((2 : ℝ) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).ofLp 0 = 2
      simp
    linarith
  have hsol : ODE.IsGlobalForwardODESol doubleIntDrift Set.univ e₁ doubleIntSol := by
    refine ⟨by simp [doubleIntSol, e₁], fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id' t).fun_neg.exp).congr_deriv (by ring)
    have hd0 : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s)) ((1 - t) * Real.exp (-t)) t :=
      ((hasDerivAt_id' t).mul hexp).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.exp (-s))
        (-(t * Real.exp (-t)) - 2 * ((1 - t) * Real.exp (-t))) t :=
      ((((hasDerivAt_id' t).const_sub 1).mul hexp)).congr_deriv (by ring)
    have hfull := (hd0.smul_const e₀).add (hd1.smul_const e₁)
    refine (hfull.hasDerivWithinAt (s := Ici 0)).congr_deriv ?_
    ext i
    change ((1 - t) * Real.exp (-t)) * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp i +
      (-(t * Real.exp (-t)) - 2 * ((1 - t) * Real.exp (-t))) *
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp i =
      (doubleIntDrift (doubleIntSol t)).ofLp i
    have hs0 : doubleIntSol t 0 = t * Real.exp (-t) := by
      change ((t * Real.exp (-t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((1 - t) * Real.exp (-t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 =
        t * Real.exp (-t)
      simp
    have hs1 : doubleIntSol t 1 = (1 - t) * Real.exp (-t) := by
      change ((t * Real.exp (-t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((1 - t) * Real.exp (-t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 =
        (1 - t) * Real.exp (-t)
      simp
    change _ = ((doubleIntSol t 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-doubleIntSol t 0 - 2 * doubleIntSol t 1) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp i
    rw [hs0, hs1]
    fin_cases i <;> simp
  have hstart : e₁ ∈ hobfViabilitySet doubleIntDrift doubleIntBarrier doubleIntAlpha := by
    rw [mem_hobfViabilitySet_iff]
    intro r
    fin_cases r
    · change 0 ≤ hobfPsi doubleIntDrift doubleIntBarrier doubleIntAlpha 0 e₁
      rw [doubleInt_hobfPsi_zero]
      have he0 : e₁ 0 = 0 := by
        change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0
        simp
      linarith
    · change 0 ≤ hobfPsi doubleIntDrift doubleIntBarrier doubleIntAlpha 1 e₁
      rw [doubleInt_hobfPsi_one]
      have he0 : e₁ 0 = 0 := by
        change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0
        simp
      have he1 : e₁ 1 = 1 := by
        change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1
        simp
      linarith
  refine ⟨⟨doubleIntAlpha, hnbf_with⟩, hnbf_with, hinv, hzero_mem, htwo_not_mem, hsol,
    fun t ht ↦ ?_⟩
  have hmem := hinv e₁ hstart doubleIntSol hsol t ht
  exact ⟨hmem, hobfViabilitySet_subset_safeSet (by norm_num) _ _ _ hmem⟩

end DoubleIntegratorWitness

end Papers.arxiv_2310_03289
