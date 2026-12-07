module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Osvaldo Simeone,
   "Risk-Averse Decision Making with Multi-Level Reliability Guarantees", arXiv:2609.11524 (v1),
   https://arxiv.org/abs/2609.11524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Multi-Level Risk-Averse Decision Policy Optimization: Problem Formulation

This file formalizes Section 1 and Section 2 of `arXiv:2609.11524v1`: the multi-level risk-averse
decision policy optimization ($\mathrm{RA\text{-}DPO}$) problem, its single-level specialization,
the sandwich bounds connecting multi-level and single-level optimal values, a strict gap witness
when a single policy must serve multiple levels, and the two-policy tail-certificate separation
witness from the introduction.

## Main declarations

* `Papers.arxiv_2609_11524.rieszIntegralExt`: Positive linear Riesz–Hahn–Banach extension of the
  Bochner integral to functions bounded between $\mu$-integrable functions, coinciding with the
  Bochner integral on all integrable functions while satisfying unconditional monotonicity and
  linearity on bounded functions.
* `Papers.arxiv_2609_11524.IsOutageLevelSeq`: Monotone decreasing sequence of target outage
  probabilities $1 > \alpha_1 \ge \cdots \ge \alpha_K > 0$.
* `Papers.arxiv_2609_11524.IsSimplexWeight`: Nonnegative weights $w_1, \dots, w_K \ge 0$ summing
  to $1$.
* `Papers.arxiv_2609_11524.IsBoundedUtility`: Utility function $u : \mathcal{A} \times \mathcal{Y}
  \to [0, u_{\max}]$.
* `Papers.arxiv_2609_11524.IsRADPOFeasible`: Outage-guarded (inner-measure) feasibility of an
  action policy $a : \mathcal{X} \to \mathcal{A}$ and utility certificates
  $\nu_1, \dots, \nu_K : \mathcal{X} \to [0, u_{\max}]$ for
  $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$.
* `Papers.arxiv_2609_11524.radpoObj`, `Papers.arxiv_2609_11524.radpoOpt`: Weighted expected
  certificate objective $\sum_{k=1}^K w_k \mathbb{E}_X[\nu_k(X)]$ and optimal value
  $\mathrm{OPT}(\boldsymbol{\alpha})$.
* `Papers.arxiv_2609_11524.singleLevelOpt`: Single-level optimal value $\mathrm{OPT}(\alpha)$ for
  $K = 1$, together with the $K = 1$ consistency theorem `radpoOpt_fin_one_eq_singleLevelOpt`.
* `Papers.arxiv_2609_11524.radpo_sandwich`: Sandwich inequality
  $\mathrm{OPT}(\alpha_K) \le \mathrm{OPT}(\boldsymbol{\alpha}) \le \sum_{k=1}^K w_k
  \mathrm{OPT}(\alpha_k)$.
* `Papers.arxiv_2609_11524.exists_strict_radpo_sandwich_gap`: Concrete witness where
  $\mathrm{OPT}(\boldsymbol{\alpha}) < \sum_{k=1}^K w_k \mathrm{OPT}(\alpha_k)$.
* `Papers.arxiv_2609_11524.exists_matching_coarse_distinct_fine_certificates`: Concrete
  two-policy separation witness with identical maximum certificates at $\alpha_1 = 0.2$ ($5.25$)
  and strictly separated certificates at $\alpha_2 = 0.02$ ($4.65$ vs.\ $1.90$).

## Source correspondence

* `main.tex` (`arXiv:2609.11524v1`):
  * Section 1, Figure 1:
    `exists_matching_coarse_distinct_fine_certificates`
  * Section 2, Eq. (1): `IsOutageLevelSeq`
  * Section 2, Eqs. (2)–(3):
    `outage_measureReal_compl_le_iff_of_measurableSet`,
    `outage_measureReal_compl_le_iff_exists_measurableSet_subset`, `IsRADPOFeasible`,
    `isRADPOFeasible_iff_of_measurableSet`
  * Section 2, Definition 1, Eq. (4): `radpoObj`, `radpoFeasibleValSet`,
    `radpoOpt`, `radpoOpt_fin_one_eq_singleLevelOpt`
  * Section 2, Lemma 1, Eq. (5):
    `singleLevelOpt_le_radpoOpt`, `radpoOpt_le_sum_mul_singleLevelOpt`, `radpo_sandwich`,
    `exists_strict_radpo_sandwich_gap`

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2609_11524

/-! ### Positive linear expectation on integrable-bounded functions -/

/-- Submodule of functions $f : X \to \mathbb{R}$ bounded below and above by $\mu$-integrable
functions. -/
private def bddSubmodule {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Submodule ℝ (X → ℝ) where
  carrier := {f : X → ℝ |
    (∃ l : X → ℝ, Integrable l μ ∧ ∀ x, l x ≤ f x) ∧
      (∃ u : X → ℝ, Integrable u μ ∧ ∀ x, f x ≤ u x)}
  zero_mem' := ⟨⟨0, integrable_zero X ℝ μ, fun _ ↦ le_rfl⟩,
    ⟨0, integrable_zero X ℝ μ, fun _ ↦ le_rfl⟩⟩
  add_mem' := by
    rintro f g ⟨⟨lf, hlf_int, hlf⟩, ⟨uf, huf_int, huf⟩⟩ ⟨⟨lg, hlg_int, hlg⟩, ⟨ug, hug_int, hug⟩⟩
    exact ⟨⟨lf + lg, hlf_int.add hlg_int, fun x ↦ add_le_add (hlf x) (hlg x)⟩,
      ⟨uf + ug, huf_int.add hug_int, fun x ↦ add_le_add (huf x) (hug x)⟩⟩
  smul_mem' := by
    rintro c f ⟨⟨lf, hlf_int, hlf⟩, ⟨uf, huf_int, huf⟩⟩
    rcases le_or_gt 0 c with hc | hc
    · exact ⟨⟨c • lf, hlf_int.smul c, fun x ↦ mul_le_mul_of_nonneg_left (hlf x) hc⟩,
        ⟨c • uf, huf_int.smul c, fun x ↦ mul_le_mul_of_nonneg_left (huf x) hc⟩⟩
    · have hc' : c ≤ 0 := le_of_lt hc
      exact ⟨⟨c • uf, huf_int.smul c, fun x ↦ mul_le_mul_of_nonpos_left (huf x) hc'⟩,
        ⟨c • lf, hlf_int.smul c, fun x ↦ mul_le_mul_of_nonpos_left (hlf x) hc'⟩⟩

private theorem mem_bddSubmodule_of_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) :
    f ∈ bddSubmodule μ :=
  ⟨⟨f, hf, fun _ ↦ le_rfl⟩, ⟨f, hf, fun _ ↦ le_rfl⟩⟩

private def intSubmodule {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Submodule ℝ (bddSubmodule μ) where
  carrier := {f : bddSubmodule μ | Integrable f.1 μ}
  zero_mem' := integrable_zero X ℝ μ
  add_mem' := fun hf hg ↦ hf.add hg
  smul_mem' := fun c _ hf ↦ hf.smul c

private noncomputable def intLinearPMap {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (bddSubmodule μ) →ₗ.[ℝ] ℝ where
  domain := intSubmodule μ
  toFun := {
    toFun := fun f ↦ ∫ x, f.1.1 x ∂μ
    map_add' := fun f g ↦ integral_add f.2 g.2
    map_smul' := fun c f ↦ by
      change ∫ x, c * f.1.1 x ∂μ = c * ∫ x, f.1.1 x ∂μ
      exact integral_const_mul c f.1.1
  }

private def nonnegCone {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    PointedCone ℝ (bddSubmodule μ) where
  carrier := {f : bddSubmodule μ | ∀ x, 0 ≤ f.1 x}
  zero_mem' := fun _ ↦ le_rfl
  add_mem' := fun hf hg x ↦ add_nonneg (hf x) (hg x)
  smul_mem' := fun ⟨_c, hc⟩ _ hf x ↦ mul_nonneg hc (hf x)

private theorem exists_rieszIntegralLinear {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ∃ g : (bddSubmodule μ) →ₗ[ℝ] ℝ,
      (∀ x : (intLinearPMap μ).domain, g x = (intLinearPMap μ) x) ∧
        ∀ x ∈ nonnegCone μ, 0 ≤ g x := by
  apply riesz_extension (nonnegCone μ) (intLinearPMap μ)
  · intro f hf
    exact integral_nonneg hf
  · intro y
    rcases y.2.1 with ⟨l, hl_int, hly⟩
    refine ⟨⟨⟨-l, mem_bddSubmodule_of_integrable hl_int.neg⟩, hl_int.neg⟩, ?_⟩
    intro x
    change -l x + y.1 x ≥ 0
    linarith [hly x]

private noncomputable def rieszIntegralLinear {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (bddSubmodule μ) →ₗ[ℝ] ℝ :=
  (exists_rieszIntegralLinear μ).choose

private theorem rieszIntegralLinear_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : bddSubmodule μ) (hf : Integrable f.1 μ) :
    rieszIntegralLinear μ f = ∫ x, f.1 x ∂μ :=
  (exists_rieszIntegralLinear μ).choose_spec.1 ⟨f, hf⟩

private theorem rieszIntegralLinear_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : bddSubmodule μ) (hf : ∀ x, 0 ≤ f.1 x) :
    0 ≤ rieszIntegralLinear μ f :=
  (exists_rieszIntegralLinear μ).choose_spec.2 f hf

private theorem rieszIntegralLinear_mono {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : bddSubmodule μ) (hfg : ∀ x, f.1 x ≤ g.1 x) :
    rieszIntegralLinear μ f ≤ rieszIntegralLinear μ g := by
  rw [← sub_nonneg, ← LinearMap.map_sub]
  exact rieszIntegralLinear_nonneg (g - f) (fun x ↦ sub_nonneg.mpr (hfg x))

/-- Positive linear Riesz–Hahn–Banach extension of the Bochner integral to functions
$f : X \to \mathbb{R}$ bounded between $\mu$-integrable functions (taking value $0$ outside that
submodule). Coincides with the standard Bochner integral $\int x, f(x)\,d\mu(x)$ whenever $f$ is
$\mu$-integrable, and satisfies monotonicity and linearity on all bounded functions without
requiring measurability of intermediate suprema. -/
noncomputable def rieszIntegralExt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) : ℝ := by
  classical
  exact if hf : f ∈ bddSubmodule μ then rieszIntegralLinear μ ⟨f, hf⟩ else 0

private theorem rieszIntegralExt_of_mem_bddSubmodule {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : f ∈ bddSubmodule μ) :
    rieszIntegralExt μ f = rieszIntegralLinear μ ⟨f, hf⟩ := by
  simp [rieszIntegralExt, hf]

/-- `rieszIntegralExt` of a function bounded below by an integrable function is at most the
Bochner integral of any integrable majorant. -/
theorem rieszIntegralExt_le_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : X → ℝ} (hf_bdd : ∃ l : X → ℝ, Integrable l μ ∧ ∀ x, l x ≤ f x)
    (hh : Integrable h μ) (hfh : ∀ x, f x ≤ h x) :
    rieszIntegralExt μ f ≤ ∫ x, h x ∂μ := by
  have hf_mem : f ∈ bddSubmodule μ := ⟨hf_bdd, ⟨h, hh, hfh⟩⟩
  have hh_mem : h ∈ bddSubmodule μ := mem_bddSubmodule_of_integrable hh
  rw [rieszIntegralExt_of_mem_bddSubmodule hf_mem,
    ← rieszIntegralLinear_eq_integral ⟨h, hh_mem⟩ hh]
  exact rieszIntegralLinear_mono ⟨f, hf_mem⟩ ⟨h, hh_mem⟩ hfh

/-- The Bochner integral of any integrable minorant is at most `rieszIntegralExt` of a function
bounded above by an integrable function. -/
theorem integral_le_rieszIntegralExt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {l f : X → ℝ} (hl : Integrable l μ) (hlf : ∀ x, l x ≤ f x)
    (hf_ub : ∃ u : X → ℝ, Integrable u μ ∧ ∀ x, f x ≤ u x) :
    ∫ x, l x ∂μ ≤ rieszIntegralExt μ f := by
  have hf_mem : f ∈ bddSubmodule μ := ⟨⟨l, hl, hlf⟩, hf_ub⟩
  have hl_mem : l ∈ bddSubmodule μ := mem_bddSubmodule_of_integrable hl
  rw [rieszIntegralExt_of_mem_bddSubmodule hf_mem,
    ← rieszIntegralLinear_eq_integral ⟨l, hl_mem⟩ hl]
  exact rieszIntegralLinear_mono ⟨l, hl_mem⟩ ⟨f, hf_mem⟩ hlf

/-- On every $\mu$-integrable function $f$, `rieszIntegralExt μ f` coincides with the standard
Bochner integral $\int x, f(x)\,d\mu(x)$. -/
@[simp, grind =]
theorem rieszIntegralExt_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) :
    rieszIntegralExt μ f = ∫ x, f x ∂μ := by
  apply le_antisymm
  · exact rieszIntegralExt_le_integral ⟨f, hf, fun _ ↦ le_rfl⟩ hf (fun _ ↦ le_rfl)
  · exact integral_le_rieszIntegralExt hf (fun _ ↦ le_rfl) ⟨f, hf, fun _ ↦ le_rfl⟩

theorem rieszIntegralExt_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    rieszIntegralExt μ (fun _ : X ↦ (0 : ℝ)) = 0 := by
  have h0 : Integrable (fun _ : X ↦ (0 : ℝ)) μ := integrable_zero X ℝ μ
  rw [rieszIntegralExt_eq_integral h0, integral_zero]

theorem rieszIntegralExt_const_of_isFiniteMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ) :
    rieszIntegralExt μ (fun _ : X ↦ c) = μ.real Set.univ * c := by
  rw [rieszIntegralExt_eq_integral (integrable_const c), integral_const, smul_eq_mul]

theorem rieszIntegralExt_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c : ℝ) :
    rieszIntegralExt μ (fun _ : X ↦ c) = c := by
  rw [rieszIntegralExt_const_of_isFiniteMeasure, probReal_univ, one_mul]

/-- Monotonicity of `rieszIntegralExt` for functions bounded between integrable functions. -/
theorem rieszIntegralExt_mono {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x)
    (hf_bdd : ∃ l : X → ℝ, Integrable l μ ∧ ∀ x, l x ≤ f x)
    (hg_bdd : ∃ u : X → ℝ, Integrable u μ ∧ ∀ x, g x ≤ u x) :
    rieszIntegralExt μ f ≤ rieszIntegralExt μ g := by
  rcases hf_bdd with ⟨l, hl_int, hlf⟩
  rcases hg_bdd with ⟨u, hu_int, hgu⟩
  have hf_mem : f ∈ bddSubmodule μ :=
    ⟨⟨l, hl_int, hlf⟩, ⟨u, hu_int, fun x ↦ le_trans (hfg x) (hgu x)⟩⟩
  have hg_mem : g ∈ bddSubmodule μ :=
    ⟨⟨l, hl_int, fun x ↦ le_trans (hlf x) (hfg x)⟩, ⟨u, hu_int, hgu⟩⟩
  rw [rieszIntegralExt_of_mem_bddSubmodule hf_mem, rieszIntegralExt_of_mem_bddSubmodule hg_mem]
  exact rieszIntegralLinear_mono ⟨f, hf_mem⟩ ⟨g, hg_mem⟩ hfg

/-- Monotonicity of `rieszIntegralExt` on a finite measure space for nonnegative bounded
functions. -/
theorem rieszIntegralExt_mono_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f g : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x)
    (hg_ub : ∃ M : ℝ, ∀ x, g x ≤ M) :
    rieszIntegralExt μ f ≤ rieszIntegralExt μ g := by
  rcases hg_ub with ⟨M, hM⟩
  exact rieszIntegralExt_mono hfg ⟨fun _ ↦ 0, integrable_zero X ℝ μ, hf0⟩
    ⟨fun _ ↦ M, integrable_const M, hM⟩

/-- Nonnegativity of `rieszIntegralExt` when $f \ge 0$ admits an integrable majorant. -/
theorem rieszIntegralExt_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf_ub : ∃ u : X → ℝ, Integrable u μ ∧ ∀ x, f x ≤ u x) :
    0 ≤ rieszIntegralExt μ f := by
  have hf_mem : f ∈ bddSubmodule μ := ⟨⟨0, integrable_zero X ℝ μ, hf0⟩, hf_ub⟩
  rw [rieszIntegralExt_of_mem_bddSubmodule hf_mem]
  exact rieszIntegralLinear_nonneg ⟨f, hf_mem⟩ hf0

/-- Nonnegativity of `rieszIntegralExt` on a finite measure space for nonnegative bounded
functions. -/
theorem rieszIntegralExt_nonneg_of_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf_ub : ∃ M : ℝ, ∀ x, f x ≤ M) :
    0 ≤ rieszIntegralExt μ f := by
  rcases hf_ub with ⟨M, hM⟩
  exact rieszIntegralExt_nonneg hf0 ⟨fun _ ↦ M, integrable_const M, hM⟩

/-- Under a probability measure, `rieszIntegralExt μ f ≤ M` whenever $0 \le f(x) \le M$. -/
theorem rieszIntegralExt_le_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {M : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    rieszIntegralExt μ f ≤ M := by
  calc rieszIntegralExt μ f ≤ rieszIntegralExt μ (fun _ ↦ M) :=
        rieszIntegralExt_mono_of_nonneg hf0 hfM ⟨M, fun _ ↦ le_rfl⟩
    _ = M := rieszIntegralExt_const μ M

/-- Scalar homogeneity of `rieszIntegralExt` on functions bounded between integrable functions. -/
theorem rieszIntegralExt_smul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (c : ℝ) {f : X → ℝ}
    (hf_lb : ∃ l : X → ℝ, Integrable l μ ∧ ∀ x, l x ≤ f x)
    (hf_ub : ∃ u : X → ℝ, Integrable u μ ∧ ∀ x, f x ≤ u x) :
    rieszIntegralExt μ (fun x ↦ c * f x) = c * rieszIntegralExt μ f := by
  have hf_mem : f ∈ bddSubmodule μ := ⟨hf_lb, hf_ub⟩
  have hcf_mem : (fun x ↦ c * f x) ∈ bddSubmodule μ := (bddSubmodule μ).smul_mem c hf_mem
  rw [rieszIntegralExt_of_mem_bddSubmodule hcf_mem, rieszIntegralExt_of_mem_bddSubmodule hf_mem]
  exact (rieszIntegralLinear μ).map_smul c ⟨f, hf_mem⟩

/-- Scalar homogeneity of `rieszIntegralExt` on a finite measure space for bounded nonnegative
functions. -/
theorem rieszIntegralExt_smul_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (c : ℝ) {f : X → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf_ub : ∃ M : ℝ, ∀ x, f x ≤ M) :
    rieszIntegralExt μ (fun x ↦ c * f x) = c * rieszIntegralExt μ f := by
  rcases hf_ub with ⟨M, hM⟩
  exact rieszIntegralExt_smul c ⟨fun _ ↦ 0, integrable_zero X ℝ μ, hf0⟩
    ⟨fun _ ↦ M, integrable_const M, hM⟩

/-- Additivity of `rieszIntegralExt` on functions bounded between integrable functions. -/
theorem rieszIntegralExt_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ}
    (hf_lb : ∃ l : X → ℝ, Integrable l μ ∧ ∀ x, l x ≤ f x)
    (hf_ub : ∃ u : X → ℝ, Integrable u μ ∧ ∀ x, f x ≤ u x)
    (hg_lb : ∃ l : X → ℝ, Integrable l μ ∧ ∀ x, l x ≤ g x)
    (hg_ub : ∃ u : X → ℝ, Integrable u μ ∧ ∀ x, g x ≤ u x) :
    rieszIntegralExt μ (fun x ↦ f x + g x) = rieszIntegralExt μ f + rieszIntegralExt μ g := by
  have hf_mem : f ∈ bddSubmodule μ := ⟨hf_lb, hf_ub⟩
  have hg_mem : g ∈ bddSubmodule μ := ⟨hg_lb, hg_ub⟩
  have hfg_mem : (fun x ↦ f x + g x) ∈ bddSubmodule μ := (bddSubmodule μ).add_mem hf_mem hg_mem
  rw [rieszIntegralExt_of_mem_bddSubmodule hfg_mem, rieszIntegralExt_of_mem_bddSubmodule hf_mem,
    rieszIntegralExt_of_mem_bddSubmodule hg_mem]
  exact (rieszIntegralLinear μ).map_add ⟨f, hf_mem⟩ ⟨g, hg_mem⟩

/-- Subadditivity of `rieszIntegralExt`. -/
theorem rieszIntegralExt_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ}
    (hf_lb : ∃ l : X → ℝ, Integrable l μ ∧ ∀ x, l x ≤ f x)
    (hf_ub : ∃ u : X → ℝ, Integrable u μ ∧ ∀ x, f x ≤ u x)
    (hg_lb : ∃ l : X → ℝ, Integrable l μ ∧ ∀ x, l x ≤ g x)
    (hg_ub : ∃ u : X → ℝ, Integrable u μ ∧ ∀ x, g x ≤ u x) :
    rieszIntegralExt μ (fun x ↦ f x + g x) ≤ rieszIntegralExt μ f + rieszIntegralExt μ g :=
  le_of_eq (rieszIntegralExt_add hf_lb hf_ub hg_lb hg_ub)

/-- Finite-sum additivity of `rieszIntegralExt` on a finite measure space for bounded nonnegative
summands. -/
theorem rieszIntegralExt_sum_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf0 : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_ub : ∀ i ∈ s, ∃ M : ℝ, ∀ x, f i x ≤ M) :
    rieszIntegralExt μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, rieszIntegralExt μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfa0 : ∀ x, 0 ≤ f a x := hf0 a (Finset.mem_insert_self a s)
    rcases hf_ub a (Finset.mem_insert_self a s) with ⟨Ma, hMa⟩
    have hs0 : ∀ i ∈ s, ∀ x, 0 ≤ f i x := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs_ub : ∀ i ∈ s, ∃ M : ℝ, ∀ x, f i x ≤ M :=
      fun i hi ↦ hf_ub i (Finset.mem_insert_of_mem hi)
    have hsum0 : ∀ x, 0 ≤ ∑ i ∈ s, f i x :=
      fun x ↦ Finset.sum_nonneg (fun i hi ↦ hs0 i hi x)
    have hsum_ub : ∃ M : ℝ, ∀ x, ∑ i ∈ s, f i x ≤ M := by
      choose Mf hMf using hs_ub
      refine ⟨∑ i ∈ s.attach, Mf i.1 i.2, fun x ↦ ?_⟩
      rw [← Finset.sum_attach s]
      exact Finset.sum_le_sum (fun i _ ↦ hMf i.1 i.2 x)
    rcases hsum_ub with ⟨Ms, hMs⟩
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha,
      rieszIntegralExt_add
        ⟨fun _ ↦ 0, integrable_zero X ℝ μ, hfa0⟩
        ⟨fun _ ↦ Ma, integrable_const Ma, hMa⟩
        ⟨fun _ ↦ 0, integrable_zero X ℝ μ, hsum0⟩
        ⟨fun _ ↦ Ms, integrable_const Ms, hMs⟩,
      ih hs0 hs_ub]

/-- Finite-sum subadditivity of `rieszIntegralExt` on a finite measure space for bounded
nonnegative summands. -/
theorem rieszIntegralExt_sum_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf0 : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_ub : ∀ i ∈ s, ∃ M : ℝ, ∀ x, f i x ≤ M) :
    rieszIntegralExt μ (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, rieszIntegralExt μ (f i) :=
  le_of_eq (rieszIntegralExt_sum_eq s hf0 hf_ub)

/-- Shifting a bounded function downward by a constant $c$ under a probability measure shifts
`rieszIntegralExt` by $-c$. -/
theorem rieszIntegralExt_sub_const_ge {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (c : ℝ)
    (hf_lb : ∃ l : X → ℝ, Integrable l μ ∧ ∀ x, l x ≤ f x)
    (hf_ub : ∃ u : X → ℝ, Integrable u μ ∧ ∀ x, f x ≤ u x) :
    rieszIntegralExt μ f - c ≤ rieszIntegralExt μ (fun x ↦ f x - c) := by
  have hadd := rieszIntegralExt_add hf_lb hf_ub
    ⟨fun _ ↦ -c, integrable_const (-c), fun _ ↦ le_rfl⟩
    ⟨fun _ ↦ -c, integrable_const (-c), fun _ ↦ le_rfl⟩
  simp only [← sub_eq_add_neg, rieszIntegralExt_const] at hadd
  exact le_of_eq hadd.symm

/-! ### Section 2: Multi-Level Reliability Sequences, Weights, and Bounded Utilities -/

/-- Target outage probability sequence $\boldsymbol{\alpha} = (\alpha_1, \dots, \alpha_K)$
satisfying $1 > \alpha_1 \ge \cdots \ge \alpha_K > 0$. -/
def IsOutageLevelSeq {K : ℕ} (α : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 < α k ∧ α k < 1) ∧ Antitone α

theorem isOutageLevelSeq_def {K : ℕ} (α : Fin K → ℝ) :
    IsOutageLevelSeq α = ((∀ k : Fin K, 0 < α k ∧ α k < 1) ∧ Antitone α) := by
  rfl

@[simp, grind =]
theorem isOutageLevelSeq_iff {K : ℕ} {α : Fin K → ℝ} :
    IsOutageLevelSeq α ↔ (∀ k : Fin K, 0 < α k ∧ α k < 1) ∧ Antitone α :=
  Iff.rfl

theorem IsOutageLevelSeq.pos {K : ℕ} {α : Fin K → ℝ} (hα : IsOutageLevelSeq α) (k : Fin K) :
    0 < α k :=
  (hα.1 k).1

theorem IsOutageLevelSeq.nonneg {K : ℕ} {α : Fin K → ℝ} (hα : IsOutageLevelSeq α) (k : Fin K) :
    0 ≤ α k :=
  le_of_lt (hα.pos k)

theorem IsOutageLevelSeq.lt_one {K : ℕ} {α : Fin K → ℝ} (hα : IsOutageLevelSeq α) (k : Fin K) :
    α k < 1 :=
  (hα.1 k).2

theorem IsOutageLevelSeq.le_one {K : ℕ} {α : Fin K → ℝ} (hα : IsOutageLevelSeq α) (k : Fin K) :
    α k ≤ 1 :=
  le_of_lt (hα.lt_one k)

theorem IsOutageLevelSeq.antitone {K : ℕ} {α : Fin K → ℝ} (hα : IsOutageLevelSeq α) :
    Antitone α :=
  hα.2

theorem IsOutageLevelSeq.one_sub_pos {K : ℕ} {α : Fin K → ℝ} (hα : IsOutageLevelSeq α)
    (k : Fin K) :
    0 < 1 - α k :=
  sub_pos.mpr (hα.lt_one k)

theorem IsOutageLevelSeq.one_sub_lt_one {K : ℕ} {α : Fin K → ℝ} (hα : IsOutageLevelSeq α)
    (k : Fin K) :
    1 - α k < 1 :=
  sub_lt_self 1 (hα.pos k)

theorem IsOutageLevelSeq.monotone_one_sub {K : ℕ} {α : Fin K → ℝ} (hα : IsOutageLevelSeq α) :
    Monotone (fun k : Fin K ↦ 1 - α k) :=
  fun _ _ hjk ↦ sub_le_sub_left (hα.antitone hjk) 1

/-- Simplex weight vector $w = (w_1, \dots, w_K)$ satisfying $w_k \ge 0$ and
$\sum_{k=1}^K w_k = 1$. -/
def IsSimplexWeight {K : ℕ} (w : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ w k) ∧ ∑ k : Fin K, w k = 1

theorem isSimplexWeight_def {K : ℕ} (w : Fin K → ℝ) :
    IsSimplexWeight w = ((∀ k : Fin K, 0 ≤ w k) ∧ ∑ k : Fin K, w k = 1) := by
  rfl

@[simp, grind =]
theorem isSimplexWeight_iff {K : ℕ} {w : Fin K → ℝ} :
    IsSimplexWeight w ↔ (∀ k : Fin K, 0 ≤ w k) ∧ ∑ k : Fin K, w k = 1 :=
  Iff.rfl

theorem IsSimplexWeight.nonneg {K : ℕ} {w : Fin K → ℝ} (hw : IsSimplexWeight w) (k : Fin K) :
    0 ≤ w k :=
  hw.1 k

theorem IsSimplexWeight.sum_eq_one {K : ℕ} {w : Fin K → ℝ} (hw : IsSimplexWeight w) :
    ∑ k : Fin K, w k = 1 :=
  hw.2

theorem IsSimplexWeight.le_one {K : ℕ} {w : Fin K → ℝ} (hw : IsSimplexWeight w) (k : Fin K) :
    w k ≤ 1 := by
  rw [← hw.sum_eq_one]
  exact Finset.single_le_sum (fun i _ ↦ hw.nonneg i) (Finset.mem_univ k)

/-- Bounded utility function $u : \mathcal{A} \times \mathcal{Y} \to [0, u_{\max}]$. -/
def IsBoundedUtility {A Y : Type*} (u : A → Y → ℝ) (umax : ℝ) : Prop :=
  ∀ (a : A) (y : Y), 0 ≤ u a y ∧ u a y ≤ umax

theorem isBoundedUtility_def {A Y : Type*} (u : A → Y → ℝ) (umax : ℝ) :
    IsBoundedUtility u umax = ∀ (a : A) (y : Y), 0 ≤ u a y ∧ u a y ≤ umax := by
  rfl

@[simp, grind =]
theorem isBoundedUtility_iff {A Y : Type*} {u : A → Y → ℝ} {umax : ℝ} :
    IsBoundedUtility u umax ↔ ∀ (a : A) (y : Y), 0 ≤ u a y ∧ u a y ≤ umax :=
  Iff.rfl

theorem IsBoundedUtility.nonneg {A Y : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (a : A) (y : Y) :
    0 ≤ u a y :=
  (hu a y).1

theorem IsBoundedUtility.le_umax {A Y : Type*} {u : A → Y → ℝ} {umax : ℝ}
    (hu : IsBoundedUtility u umax) (a : A) (y : Y) :
    u a y ≤ umax :=
  (hu a y).2

theorem IsBoundedUtility.umax_nonneg {A Y : Type*} [Nonempty A] [Nonempty Y]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) :
    0 ≤ umax := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact le_trans (hu.nonneg a y) (hu.le_umax a y)

/-! ### Multi-Level Risk-Averse Decision Policy Optimization ($\mathrm{RA\text{-}DPO}$) -/

/-- On a probability space, an outage bound `P.real Eᶜ ≤ α` on the complement of a measurable
reliability event `E` is equivalent to the coverage lower bound `1 - α ≤ P.real E`. -/
theorem outage_measureReal_compl_le_iff_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {α : ℝ} :
    P.real Eᶜ ≤ α ↔ 1 - α ≤ P.real E := by
  have hsum : P.real E + P.real Eᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hE.compl, Set.union_compl_self, probReal_univ]
  constructor <;> intro h <;> linarith

/-- On a probability space, an outage bound `P.real Eᶜ ≤ α` is equivalent to the inner-measure
reliability guarantee `∃ M, MeasurableSet M ∧ M ⊆ E ∧ 1 - α ≤ P.real M`. -/
theorem outage_measureReal_compl_le_iff_exists_measurableSet_subset {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} {α : ℝ} :
    P.real Eᶜ ≤ α ↔ ∃ M : Set Ω, MeasurableSet M ∧ M ⊆ E ∧ 1 - α ≤ P.real M := by
  constructor
  · intro hout
    refine ⟨(toMeasurable P Eᶜ)ᶜ, (measurableSet_toMeasurable P Eᶜ).compl,
      fun p hp ↦ by by_contra hpE; exact hp (subset_toMeasurable P Eᶜ hpE), ?_⟩
    have hsum := outage_measureReal_compl_le_iff_of_measurableSet (P := P)
      (measurableSet_toMeasurable P Eᶜ).compl (α := α)
    rw [compl_compl] at hsum
    have htm : P.real (toMeasurable P Eᶜ) = P.real Eᶜ := by
      simp [Measure.real, measure_toMeasurable]
    exact hsum.mp (htm ▸ hout)
  · rintro ⟨M, hM, hME, hprob⟩
    have hle : P.real Eᶜ ≤ P.real Mᶜ := measureReal_mono (Set.compl_subset_compl.mpr hME)
    exact le_trans hle ((outage_measureReal_compl_le_iff_of_measurableSet hM).mpr hprob)

/-- Outage-guarded (inner-measure) feasibility of an action policy $a : \mathcal{X} \to
\mathcal{A}$ and utility certificates $\nu_1, \dots, \nu_K : \mathcal{X} \to [0, u_{\max}]$ for
the $K$-level problem $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$:
1. Bounded certificate range: $0 \le \nu_k(x) \le u_{\max}$ for all $k$ and $x$;
2. Marginal outage bound: $P\{(x, y) : u(a(x), y) < \nu_k(x)\} \le \alpha_k$ for all $k$
   (equivalent to $\Pr[u(a(X), Y) \ge \nu_k(X)] \ge 1 - \alpha_k$ on measurable events and to inner
   measure $\ge 1 - \alpha_k$ in general);
3. Graceful degradation ordering: $\nu_1(x) \ge \nu_2(x) \ge \cdots \ge \nu_K(x)$ for all $x$. -/
def IsRADPOFeasible {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ) {K : ℕ}
    (α : Fin K → ℝ) (a : X → A) (ν : Fin K → X → ℝ) : Prop :=
  (∀ (k : Fin K) (x : X), 0 ≤ ν k x ∧ ν k x ≤ umax) ∧
    (∀ k : Fin K, P.real {p : X × Y | u (a p.1) p.2 < ν k p.1} ≤ α k) ∧
    (∀ x : X, Antitone (fun k : Fin K ↦ ν k x))

theorem isRADPOFeasible_def {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ) {K : ℕ}
    (α : Fin K → ℝ) (a : X → A) (ν : Fin K → X → ℝ) :
    IsRADPOFeasible P u umax α a ν =
      ((∀ (k : Fin K) (x : X), 0 ≤ ν k x ∧ ν k x ≤ umax) ∧
        (∀ k : Fin K, P.real {p : X × Y | u (a p.1) p.2 < ν k p.1} ≤ α k) ∧
        (∀ x : X, Antitone (fun k : Fin K ↦ ν k x))) := by
  rfl

@[simp, grind =]
theorem isRADPOFeasible_iff {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ} :
    IsRADPOFeasible P u umax α a ν ↔
      (∀ (k : Fin K) (x : X), 0 ≤ ν k x ∧ ν k x ≤ umax) ∧
        (∀ k : Fin K, P.real {p : X × Y | u (a p.1) p.2 < ν k p.1} ≤ α k) ∧
        (∀ x : X, Antitone (fun k : Fin K ↦ ν k x)) :=
  Iff.rfl

/-- Whenever the superlevel events $\{(x, y) : \nu_k(x) \le u(a(x), y)\}$ are measurable,
`IsRADPOFeasible` is equivalent to the coverage lower bound
$1 - \alpha_k \le P(\{(x, y) : \nu_k(x) \le u(a(x), y)\})$. -/
theorem isRADPOFeasible_iff_of_measurableSet {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (hm : ∀ k : Fin K, MeasurableSet {p : X × Y | ν k p.1 ≤ u (a p.1) p.2}) :
    IsRADPOFeasible P u umax α a ν ↔
      (∀ (k : Fin K) (x : X), 0 ≤ ν k x ∧ ν k x ≤ umax) ∧
        (∀ k : Fin K, 1 - α k ≤ P.real {p : X × Y | ν k p.1 ≤ u (a p.1) p.2}) ∧
        (∀ x : X, Antitone (fun k : Fin K ↦ ν k x)) := by
  rw [isRADPOFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun k ↦ ?_
  have hc : {p : X × Y | u (a p.1) p.2 < ν k p.1} =
      {p : X × Y | ν k p.1 ≤ u (a p.1) p.2}ᶜ := by ext p; simp
  rw [hc]
  exact outage_measureReal_compl_le_iff_of_measurableSet (hm k)

theorem IsRADPOFeasible.cert_nonneg {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (h : IsRADPOFeasible P u umax α a ν) (k : Fin K) (x : X) :
    0 ≤ ν k x :=
  (h.1 k x).1

theorem IsRADPOFeasible.cert_le_umax {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (h : IsRADPOFeasible P u umax α a ν) (k : Fin K) (x : X) :
    ν k x ≤ umax :=
  (h.1 k x).2

theorem IsRADPOFeasible.outage_le {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (h : IsRADPOFeasible P u umax α a ν) (k : Fin K) :
    P.real {p : X × Y | u (a p.1) p.2 < ν k p.1} ≤ α k :=
  h.2.1 k

theorem IsRADPOFeasible.reliability_of_measurableSet {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (h : IsRADPOFeasible P u umax α a ν) (k : Fin K)
    (hm : MeasurableSet {p : X × Y | ν k p.1 ≤ u (a p.1) p.2}) :
    1 - α k ≤ P.real {p : X × Y | ν k p.1 ≤ u (a p.1) p.2} := by
  have hc : {p : X × Y | u (a p.1) p.2 < ν k p.1} =
      {p : X × Y | ν k p.1 ≤ u (a p.1) p.2}ᶜ := by ext p; simp
  exact (outage_measureReal_compl_le_iff_of_measurableSet hm).mp (hc ▸ h.outage_le k)

theorem IsRADPOFeasible.exists_measurableSet_subset {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (h : IsRADPOFeasible P u umax α a ν) (k : Fin K) :
    ∃ M : Set (X × Y), MeasurableSet M ∧
      M ⊆ {p : X × Y | ν k p.1 ≤ u (a p.1) p.2} ∧ 1 - α k ≤ P.real M := by
  have hc : {p : X × Y | u (a p.1) p.2 < ν k p.1} =
      {p : X × Y | ν k p.1 ≤ u (a p.1) p.2}ᶜ := by ext p; simp
  exact outage_measureReal_compl_le_iff_exists_measurableSet_subset.mp (hc ▸ h.outage_le k)

theorem IsRADPOFeasible.antitone {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (h : IsRADPOFeasible P u umax α a ν) (x : X) :
    Antitone (fun k : Fin K ↦ ν k x) :=
  h.2.2 x

/-- The zero certificate $\nu_k(x) = 0$ is feasible for any action policy $a : \mathcal{X} \to
\mathcal{A}$ whenever $u \in [0, u_{\max}]$ and $\alpha_k \ge 0$. -/
theorem isRADPOFeasible_zero {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y))
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (a : X → A) :
    IsRADPOFeasible P u umax α a (fun _ _ ↦ 0) := by
  refine ⟨fun _ _ ↦ ⟨le_rfl, humax⟩, fun k ↦ ?_, fun _ _ _ _ ↦ le_rfl⟩
  have heq : {p : X × Y | u (a p.1) p.2 < (0 : ℝ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp ↦ not_lt.mpr (hu.nonneg (a p.1) p.2) hp
  rw [heq, measureReal_empty]
  exact hα k

/-- Weighted multi-level certificate objective $\sum_{k=1}^K w_k \mathbb{E}_X[\nu_k(X)]$ for
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$. -/
noncomputable def radpoObj {X : Type*} [MeasurableSpace X] (P_X : Measure X)
    {K : ℕ} (w : Fin K → ℝ) (ν : Fin K → X → ℝ) : ℝ :=
  ∑ k : Fin K, w k * rieszIntegralExt P_X (ν k)

theorem radpoObj_def {X : Type*} [MeasurableSpace X] (P_X : Measure X)
    {K : ℕ} (w : Fin K → ℝ) (ν : Fin K → X → ℝ) :
    radpoObj P_X w ν = ∑ k : Fin K, w k * rieszIntegralExt P_X (ν k) := by
  rfl

/-- When each certificate $\nu_k$ is $P_X$-integrable, `radpoObj` coincides with the weighted sum
of standard Bochner expectations $\sum_{k=1}^K w_k \int \nu_k(x)\,dP_X(x)$. -/
@[simp, grind =]
theorem radpoObj_eq_sum_mul_integral {X : Type*} [MeasurableSpace X] {P_X : Measure X}
    {K : ℕ} (w : Fin K → ℝ) {ν : Fin K → X → ℝ} (hν : ∀ k : Fin K, Integrable (ν k) P_X) :
    radpoObj P_X w ν = ∑ k : Fin K, w k * ∫ x, ν k x ∂P_X := by
  unfold radpoObj
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [rieszIntegralExt_eq_integral (hν k)]

/-- For any bounded nonnegative certificate family $\nu_k : X \to [0, u_{\max}]$ and nonnegative
weights $w_k \ge 0$ on a finite measure space, `radpoObj` equals `rieszIntegralExt` of the
pointwise weighted sum $\sum_{k=1}^K w_k \nu_k(x)$. -/
theorem radpoObj_eq_rieszIntegralExt_sum {X : Type*} [MeasurableSpace X] (P_X : Measure X)
    [IsFiniteMeasure P_X] {umax : ℝ} {K : ℕ} {w : Fin K → ℝ}
    (hw : ∀ k : Fin K, 0 ≤ w k) {ν : Fin K → X → ℝ}
    (hν0 : ∀ (k : Fin K) (x : X), 0 ≤ ν k x)
    (hν_ub : ∀ (k : Fin K) (x : X), ν k x ≤ umax) :
    radpoObj P_X w ν = rieszIntegralExt P_X (fun x ↦ ∑ k : Fin K, w k * ν k x) := by
  rw [radpoObj_def, rieszIntegralExt_sum_eq Finset.univ
    (fun k _ x ↦ mul_nonneg (hw k) (hν0 k x))
    (fun k _ ↦ ⟨w k * umax, fun x ↦ mul_le_mul_of_nonneg_left (hν_ub k x) (hw k)⟩)]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  exact (rieszIntegralExt_smul_of_nonneg (w k) (hν0 k) ⟨umax, hν_ub k⟩).symm

theorem radpoObj_zero {X : Type*} [MeasurableSpace X] (P_X : Measure X)
    {K : ℕ} (w : Fin K → ℝ) :
    radpoObj P_X w (fun _ _ ↦ (0 : ℝ)) = 0 := by
  simp [radpoObj]

theorem radpoObj_const {X : Type*} [MeasurableSpace X] (P_X : Measure X)
    [IsProbabilityMeasure P_X] {K : ℕ} {w : Fin K → ℝ} (hw : IsSimplexWeight w) (c : ℝ) :
    radpoObj P_X w (fun _ _ ↦ c) = c := by
  unfold radpoObj
  simp_rw [rieszIntegralExt_const, ← Finset.sum_mul, hw.sum_eq_one, one_mul]

theorem radpoObj_nonneg {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} {K : ℕ} {α w : Fin K → ℝ}
    (hw : ∀ k : Fin K, 0 ≤ w k) {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible P u umax α a ν) :
    0 ≤ radpoObj P.fst w ν := by
  refine Finset.sum_nonneg (fun k _ ↦ mul_nonneg (hw k) ?_)
  exact rieszIntegralExt_nonneg_of_bdd (hfeas.cert_nonneg k) ⟨umax, hfeas.cert_le_umax k⟩

theorem radpoObj_le_sum_mul_umax {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} {K : ℕ} {α w : Fin K → ℝ}
    (hw : ∀ k : Fin K, 0 ≤ w k) {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible P u umax α a ν) :
    radpoObj P.fst w ν ≤ ∑ k : Fin K, w k * umax := by
  refine Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hw k))
  exact rieszIntegralExt_le_const (hfeas.cert_nonneg k) (hfeas.cert_le_umax k)

theorem radpoObj_le_umax {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} {K : ℕ} {α w : Fin K → ℝ}
    (hw : IsSimplexWeight w) {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible P u umax α a ν) :
    radpoObj P.fst w ν ≤ umax := by
  calc radpoObj P.fst w ν ≤ ∑ k : Fin K, w k * umax :=
        radpoObj_le_sum_mul_umax hw.nonneg hfeas
    _ = (∑ k : Fin K, w k) * umax := (Finset.sum_mul _ _ _).symm
    _ = umax := by rw [hw.sum_eq_one, one_mul]

/-- Set of achievable objective values for $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$. -/
def radpoFeasibleValSet {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ) {K : ℕ}
    (α w : Fin K → ℝ) : Set ℝ :=
  {v : ℝ | ∃ (a : X → A) (ν : Fin K → X → ℝ),
    IsRADPOFeasible P u umax α a ν ∧ v = radpoObj P.fst w ν}

theorem radpoFeasibleValSet_def {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ) {K : ℕ}
    (α w : Fin K → ℝ) :
    radpoFeasibleValSet P u umax α w =
      {v : ℝ | ∃ (a : X → A) (ν : Fin K → X → ℝ),
        IsRADPOFeasible P u umax α a ν ∧ v = radpoObj P.fst w ν} := by
  rfl

@[simp, grind =]
theorem mem_radpoFeasibleValSet_iff {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α w : Fin K → ℝ} {v : ℝ} :
    v ∈ radpoFeasibleValSet P u umax α w ↔
      ∃ (a : X → A) (ν : Fin K → X → ℝ),
        IsRADPOFeasible P u umax α a ν ∧ v = radpoObj P.fst w ν :=
  Iff.rfl

theorem zero_mem_radpoFeasibleValSet {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (w : Fin K → ℝ) :
    (0 : ℝ) ∈ radpoFeasibleValSet P u umax α w := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact ⟨fun _ ↦ a₀, fun _ _ ↦ 0, isRADPOFeasible_zero P hu humax hα (fun _ ↦ a₀),
    (radpoObj_zero P.fst w).symm⟩

theorem radpoFeasibleValSet_nonempty {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (w : Fin K → ℝ) :
    (radpoFeasibleValSet P u umax α w).Nonempty :=
  ⟨0, zero_mem_radpoFeasibleValSet P hu humax hα w⟩

theorem radpoFeasibleValSet_bddAbove {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (u : A → Y → ℝ) (umax : ℝ) {K : ℕ} (α : Fin K → ℝ)
    {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) :
    BddAbove (radpoFeasibleValSet P u umax α w) := by
  refine ⟨∑ k : Fin K, w k * umax, ?_⟩
  rintro _ ⟨a, ν, hfeas, rfl⟩
  exact radpoObj_le_sum_mul_umax hw hfeas

/-- Optimal value $\mathrm{OPT}(\boldsymbol{\alpha})$ of the $K$-level risk-averse decision policy
optimization problem $\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$. -/
noncomputable def radpoOpt {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ) {K : ℕ}
    (α w : Fin K → ℝ) : ℝ :=
  sSup (radpoFeasibleValSet P u umax α w)

theorem radpoOpt_def {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ) {K : ℕ}
    (α w : Fin K → ℝ) :
    radpoOpt P u umax α w = sSup (radpoFeasibleValSet P u umax α w) := by
  rfl

theorem le_radpoOpt_of_isRADPOFeasible {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} {K : ℕ} {α w : Fin K → ℝ}
    (hw : ∀ k : Fin K, 0 ≤ w k) {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible P u umax α a ν) :
    radpoObj P.fst w ν ≤ radpoOpt P u umax α w :=
  le_csSup (radpoFeasibleValSet_bddAbove P u umax α hw) ⟨a, ν, hfeas, rfl⟩

theorem radpoOpt_le_iff {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k)
    {B : ℝ} :
    radpoOpt P u umax α w ≤ B ↔
      ∀ (a : X → A) (ν : Fin K → X → ℝ),
        IsRADPOFeasible P u umax α a ν → radpoObj P.fst w ν ≤ B := by
  rw [radpoOpt, csSup_le_iff (radpoFeasibleValSet_bddAbove P u umax α hw)
    (radpoFeasibleValSet_nonempty P hu humax hα w)]
  constructor
  · intro h a ν hfeas
    exact h (radpoObj P.fst w ν) ⟨a, ν, hfeas, rfl⟩
  · rintro h _ ⟨a, ν, hfeas, rfl⟩
    exact h a ν hfeas

theorem radpoOpt_nonneg {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    0 ≤ radpoOpt P u umax α w :=
  le_csSup (radpoFeasibleValSet_bddAbove P u umax α hw)
    (zero_mem_radpoFeasibleValSet P hu humax hα w)

theorem radpoOpt_le_umax {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : IsSimplexWeight w) :
    radpoOpt P u umax α w ≤ umax := by
  rw [radpoOpt_le_iff hu humax hα hw.nonneg]
  intro a ν hfeas
  exact radpoObj_le_umax hw hfeas

/-- Optimality of an action policy $a^*$ and utility certificates $\nu_1^*, \dots, \nu_K^*$ for
$\mathrm{RA\text{-}DPO}(\boldsymbol{\alpha})$. -/
def IsRADPOOptimal {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (α w : Fin K → ℝ) (a : X → A) (ν : Fin K → X → ℝ) : Prop :=
  IsRADPOFeasible P u umax α a ν ∧ radpoObj P.fst w ν = radpoOpt P u umax α w

theorem isRADPOOptimal_def {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    {K : ℕ} (α w : Fin K → ℝ) (a : X → A) (ν : Fin K → X → ℝ) :
    IsRADPOOptimal P u umax α w a ν =
      (IsRADPOFeasible P u umax α a ν ∧ radpoObj P.fst w ν = radpoOpt P u umax α w) := by
  rfl

@[simp, grind =]
theorem isRADPOOptimal_iff {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ}
    {K : ℕ} {α w : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ} :
    IsRADPOOptimal P u umax α w a ν ↔
      IsRADPOFeasible P u umax α a ν ∧ radpoObj P.fst w ν = radpoOpt P u umax α w :=
  Iff.rfl

/-! ### Single-Level Specialization ($K = 1$) and Sandwich Bounds -/

/-- Outage-guarded single-level feasibility of an action policy $a : \mathcal{X} \to \mathcal{A}$
and utility certificate $\nu_0 : \mathcal{X} \to [0, u_{\max}]$ at target outage probability
$\alpha_0$: $0 \le \nu_0(x) \le u_{\max}$ and $P\{(x, y) : u(a(x), y) < \nu_0(x)\} \le \alpha_0$. -/
def IsSingleLevelFeasible {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    (α₀ : ℝ) (a : X → A) (ν₀ : X → ℝ) : Prop :=
  (∀ x : X, 0 ≤ ν₀ x ∧ ν₀ x ≤ umax) ∧
    P.real {p : X × Y | u (a p.1) p.2 < ν₀ p.1} ≤ α₀

theorem isSingleLevelFeasible_def {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    (α₀ : ℝ) (a : X → A) (ν₀ : X → ℝ) :
    IsSingleLevelFeasible P u umax α₀ a ν₀ =
      ((∀ x : X, 0 ≤ ν₀ x ∧ ν₀ x ≤ umax) ∧
        P.real {p : X × Y | u (a p.1) p.2 < ν₀ p.1} ≤ α₀) := by
  rfl

@[simp, grind =]
theorem isSingleLevelFeasible_iff {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ}
    {α₀ : ℝ} {a : X → A} {ν₀ : X → ℝ} :
    IsSingleLevelFeasible P u umax α₀ a ν₀ ↔
      (∀ x : X, 0 ≤ ν₀ x ∧ ν₀ x ≤ umax) ∧
        P.real {p : X × Y | u (a p.1) p.2 < ν₀ p.1} ≤ α₀ :=
  Iff.rfl

/-- Whenever the superlevel event $\{(x, y) : \nu_0(x) \le u(a(x), y)\}$ is measurable,
`IsSingleLevelFeasible` is equivalent to
$1 - \alpha_0 \le P(\{(x, y) : \nu_0(x) \le u(a(x), y)\})$. -/
theorem isSingleLevelFeasible_iff_of_measurableSet {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax α₀ : ℝ} {a : X → A} {ν₀ : X → ℝ}
    (hm : MeasurableSet {p : X × Y | ν₀ p.1 ≤ u (a p.1) p.2}) :
    IsSingleLevelFeasible P u umax α₀ a ν₀ ↔
      (∀ x : X, 0 ≤ ν₀ x ∧ ν₀ x ≤ umax) ∧
        1 - α₀ ≤ P.real {p : X × Y | ν₀ p.1 ≤ u (a p.1) p.2} := by
  rw [isSingleLevelFeasible_iff]
  refine and_congr_right fun _ ↦ ?_
  have hc : {p : X × Y | u (a p.1) p.2 < ν₀ p.1} =
      {p : X × Y | ν₀ p.1 ≤ u (a p.1) p.2}ᶜ := by ext p; simp
  rw [hc]
  exact outage_measureReal_compl_le_iff_of_measurableSet hm

theorem IsSingleLevelFeasible.reliability_of_measurableSet {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax α₀ : ℝ} {a : X → A} {ν₀ : X → ℝ}
    (h : IsSingleLevelFeasible P u umax α₀ a ν₀)
    (hm : MeasurableSet {p : X × Y | ν₀ p.1 ≤ u (a p.1) p.2}) :
    1 - α₀ ≤ P.real {p : X × Y | ν₀ p.1 ≤ u (a p.1) p.2} :=
  ((isSingleLevelFeasible_iff_of_measurableSet hm).mp h).2

theorem isSingleLevelFeasible_zero {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y))
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (a : X → A) :
    IsSingleLevelFeasible P u umax α₀ a (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ ⟨le_rfl, humax⟩, ?_⟩
  have heq : {p : X × Y | u (a p.1) p.2 < (0 : ℝ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp ↦ not_lt.mpr (hu.nonneg (a p.1) p.2) hp
  rw [heq, measureReal_empty]
  exact hα₀

theorem IsRADPOFeasible.isSingleLevelFeasible {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (h : IsRADPOFeasible P u umax α a ν) (k : Fin K) :
    IsSingleLevelFeasible P u umax (α k) a (ν k) :=
  ⟨h.1 k, h.2.1 k⟩

/-- Single-level expected certificate objective $\mathbb{E}_X[\nu_0(X)]$. -/
noncomputable def singleLevelObj {X : Type*} [MeasurableSpace X]
    (P_X : Measure X) (ν₀ : X → ℝ) : ℝ :=
  rieszIntegralExt P_X ν₀

theorem singleLevelObj_def {X : Type*} [MeasurableSpace X]
    (P_X : Measure X) (ν₀ : X → ℝ) :
    singleLevelObj P_X ν₀ = rieszIntegralExt P_X ν₀ := by
  rfl

@[simp, grind =]
theorem singleLevelObj_eq_integral {X : Type*} [MeasurableSpace X] {P_X : Measure X}
    {ν₀ : X → ℝ} (hν₀ : Integrable ν₀ P_X) :
    singleLevelObj P_X ν₀ = ∫ x, ν₀ x ∂P_X :=
  rieszIntegralExt_eq_integral hν₀

/-- Set of achievable objective values for single-level $\mathrm{RA\text{-}DPO}(\alpha_0)$. -/
def singleLevelFeasibleValSet {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ) (α₀ : ℝ) : Set ℝ :=
  {v : ℝ | ∃ (a : X → A) (ν₀ : X → ℝ),
    IsSingleLevelFeasible P u umax α₀ a ν₀ ∧ v = singleLevelObj P.fst ν₀}

theorem singleLevelFeasibleValSet_nonempty {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    (singleLevelFeasibleValSet P u umax α₀).Nonempty := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨0, fun _ ↦ a₀, fun _ ↦ 0, isSingleLevelFeasible_zero P hu humax hα₀ (fun _ ↦ a₀), ?_⟩
  simp [singleLevelObj]

theorem singleLevelFeasibleValSet_bddAbove {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (u : A → Y → ℝ) (umax : ℝ) (α₀ : ℝ) :
    BddAbove (singleLevelFeasibleValSet P u umax α₀) := by
  refine ⟨umax, ?_⟩
  rintro _ ⟨a, ν₀, hfeas, rfl⟩
  exact rieszIntegralExt_le_const (fun x ↦ (hfeas.1 x).1) (fun x ↦ (hfeas.1 x).2)

/-- Single-level optimal value $\mathrm{OPT}(\alpha_0)$ for $\mathrm{RA\text{-}DPO}(\alpha_0)$ with
$K = 1$. -/
noncomputable def singleLevelOpt {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ) (α₀ : ℝ) : ℝ :=
  sSup (singleLevelFeasibleValSet P u umax α₀)

theorem singleLevelOpt_def {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ) (α₀ : ℝ) :
    singleLevelOpt P u umax α₀ = sSup (singleLevelFeasibleValSet P u umax α₀) := by
  rfl

theorem le_singleLevelOpt_of_isSingleLevelFeasible {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {u : A → Y → ℝ} {umax : ℝ} {α₀ : ℝ} {a : X → A} {ν₀ : X → ℝ}
    (hfeas : IsSingleLevelFeasible P u umax α₀ a ν₀) :
    singleLevelObj P.fst ν₀ ≤ singleLevelOpt P u umax α₀ :=
  le_csSup (singleLevelFeasibleValSet_bddAbove P u umax α₀) ⟨a, ν₀, hfeas, rfl⟩

theorem singleLevelOpt_le_iff {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) {B : ℝ} :
    singleLevelOpt P u umax α₀ ≤ B ↔
      ∀ (a : X → A) (ν₀ : X → ℝ),
        IsSingleLevelFeasible P u umax α₀ a ν₀ → singleLevelObj P.fst ν₀ ≤ B := by
  rw [singleLevelOpt, csSup_le_iff (singleLevelFeasibleValSet_bddAbove P u umax α₀)
    (singleLevelFeasibleValSet_nonempty P hu humax hα₀)]
  constructor
  · intro h a ν₀ hfeas
    exact h (singleLevelObj P.fst ν₀) ⟨a, ν₀, hfeas, rfl⟩
  · rintro h _ ⟨a, ν₀, hfeas, rfl⟩
    exact h a ν₀ hfeas

/-- Consistency of $K = 1$ multi-level $\mathrm{RA\text{-}DPO}$ with single-level
$\mathrm{RA\text{-}DPO}$ when $w_1 = 1$. -/
theorem radpoOpt_fin_one_eq_singleLevelOpt {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ)
    (α w : Fin 1 → ℝ) (hw : w 0 = 1) :
    radpoOpt P u umax α w = singleLevelOpt P u umax (α 0) := by
  unfold radpoOpt singleLevelOpt
  congr 1
  ext v
  simp only [radpoFeasibleValSet, singleLevelFeasibleValSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ν, hfeas, rfl⟩
    refine ⟨a, ν 0, hfeas.isSingleLevelFeasible 0, ?_⟩
    simp [radpoObj, singleLevelObj, hw]
  · rintro ⟨a, ν₀, hfeas, rfl⟩
    refine ⟨a, fun _ ↦ ν₀, ?_, ?_⟩
    · refine ⟨fun k x ↦ ?_, fun k ↦ ?_, fun _ _ _ _ ↦ le_rfl⟩
      · rw [Fin.eq_zero k]
        exact hfeas.1 x
      · rw [Fin.eq_zero k]
        exact hfeas.2
    · simp [radpoObj, singleLevelObj, hw]

/-- Monotonicity of the single-level optimum $\mathrm{OPT}(\alpha)$ with respect to the allowed
outage probability $\alpha$. -/
theorem singleLevelOpt_mono {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (h₁₂ : α₁ ≤ α₂) :
    singleLevelOpt P u umax α₁ ≤ singleLevelOpt P u umax α₂ := by
  rw [singleLevelOpt_le_iff hu humax hα₁]
  intro a ν₀ hfeas
  exact le_singleLevelOpt_of_isSingleLevelFeasible ⟨hfeas.1, le_trans hfeas.2 h₁₂⟩

/-- Lower bound in the multi-level sandwich inequality: the optimal value
$\mathrm{OPT}(\boldsymbol{\alpha})$ is at least the single-level optimal value
$\mathrm{OPT}(\alpha_K)$ at the strictest reliability level $\alpha_K$. -/
theorem singleLevelOpt_le_radpoOpt {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {n : ℕ} {α w : Fin (n + 1) → ℝ} (hα : IsOutageLevelSeq α) (hw : IsSimplexWeight w) :
    singleLevelOpt P u umax (α (Fin.last n)) ≤ radpoOpt P u umax α w := by
  rw [singleLevelOpt_le_iff hu humax (hα.nonneg (Fin.last n))]
  intro a ν₀ hfeas
  have hradpo : IsRADPOFeasible P u umax α a (fun _ ↦ ν₀) := by
    refine ⟨fun _ x ↦ hfeas.1 x, fun k ↦ ?_, fun _ _ _ _ ↦ le_rfl⟩
    exact le_trans hfeas.2 (hα.antitone (Fin.le_last k))
  have hobj : radpoObj P.fst w (fun _ ↦ ν₀) = singleLevelObj P.fst ν₀ := by
    unfold radpoObj singleLevelObj
    rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
  rw [← hobj]
  exact le_radpoOpt_of_isRADPOFeasible hw.nonneg hradpo

/-- Upper bound in the multi-level sandwich inequality: the optimal value
$\mathrm{OPT}(\boldsymbol{\alpha})$ is at most the weighted average
$\sum_{k=1}^K w_k \mathrm{OPT}(\alpha_k)$ of the independently optimized single-level values. -/
theorem radpoOpt_le_sum_mul_singleLevelOpt {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    radpoOpt P u umax α w ≤ ∑ k : Fin K, w k * singleLevelOpt P u umax (α k) := by
  rw [radpoOpt_le_iff hu humax hα hw]
  intro a ν hfeas
  unfold radpoObj
  refine Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hw k))
  exact le_singleLevelOpt_of_isSingleLevelFeasible (hfeas.isSingleLevelFeasible k)

/-- Sandwich inequality bounding the multi-level optimum $\mathrm{OPT}(\boldsymbol{\alpha})$
between the strictest single-level optimum $\mathrm{OPT}(\alpha_K)$ and the weighted average of the
individual single-level optima $\sum_{k=1}^K w_k \mathrm{OPT}(\alpha_k)$. -/
theorem radpo_sandwich {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {n : ℕ} {α w : Fin (n + 1) → ℝ} (hα : IsOutageLevelSeq α) (hw : IsSimplexWeight w) :
    singleLevelOpt P u umax (α (Fin.last n)) ≤ radpoOpt P u umax α w ∧
      radpoOpt P u umax α w ≤ ∑ k : Fin (n + 1), w k * singleLevelOpt P u umax (α k) :=
  ⟨singleLevelOpt_le_radpoOpt P hu humax hα hw,
    radpoOpt_le_sum_mul_singleLevelOpt P hu humax hα.nonneg hw.nonneg⟩

/-! ### Concrete Witnesses: Strict Sandwich Gap and Figure 1 Tail-Certificate Separation -/

/-- Auxiliary two-point probability measure $(1 - p)\delta_{\text{false}} + p\delta_{\text{true}}$
on `Unit × Bool`. -/
private noncomputable def twoStateMeasure (q0 q1 : ℝ≥0∞) : Measure (Unit × Bool) :=
  q0 • Measure.dirac ((), false) + q1 • Measure.dirac ((), true)

private theorem twoStateMeasure_apply (q0 q1 : ℝ≥0∞) (S : Set (Unit × Bool)) :
    twoStateMeasure q0 q1 S =
      q0 * S.indicator 1 ((), false) + q1 * S.indicator 1 ((), true) := by
  simp [twoStateMeasure, Measure.dirac_apply]

private theorem isProbabilityMeasure_twoStateMeasure {q0 q1 : ℝ≥0∞} (hq : q0 + q1 = 1) :
    IsProbabilityMeasure (twoStateMeasure q0 q1) := by
  constructor
  rw [twoStateMeasure_apply]
  simp [hq]

private theorem twoStateMeasure_fst {q0 q1 : ℝ≥0∞} (hq : q0 + q1 = 1) :
    (twoStateMeasure q0 q1).fst = Measure.dirac () := by
  ext s hs
  rw [Measure.fst_apply hs, twoStateMeasure_apply]
  by_cases h : () ∈ s
  · simp [Set.indicator_of_mem, h, hq]
  · simp [Set.indicator_of_notMem, h]

private theorem rieszIntegralExt_dirac_unit (f : Unit → ℝ) :
    rieszIntegralExt (Measure.dirac ()) f = f () := by
  have hint : Integrable f (Measure.dirac ()) := integrable_dirac (by simp)
  rw [rieszIntegralExt_eq_integral hint, integral_dirac]

/-- Concrete witness showing that the upper bound in the multi-level sandwich inequality is
strictly greater than the multi-level optimum when a single shared policy $a(X)$ must serve both
reliability levels: for $K = 2$, $\alpha_1 = 1/2$, $\alpha_2 = 1/8$, and $w_1 = w_2 = 1/2$,
$\mathrm{OPT}(\boldsymbol{\alpha}) = 1 < 3/2 = \sum_{k=1}^2 w_k \mathrm{OPT}(\alpha_k)$. -/
theorem exists_strict_radpo_sandwich_gap :
    ∃ (P : Measure (Unit × Bool)) (_ : IsProbabilityMeasure P)
      (u : Bool → Bool → ℝ) (umax : ℝ) (α w : Fin 2 → ℝ),
      IsBoundedUtility u umax ∧ 0 ≤ umax ∧ IsOutageLevelSeq α ∧ IsSimplexWeight w ∧
      radpoOpt P u umax α w < ∑ k : Fin 2, w k * singleLevelOpt P u umax (α k) := by
  let P := twoStateMeasure (1 / 4 : ℝ≥0∞) (3 / 4 : ℝ≥0∞)
  have hq : (1 / 4 : ℝ≥0∞) + (3 / 4 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_twoStateMeasure hq
  have hPfst : P.fst = Measure.dirac () := twoStateMeasure_fst hq
  let u : Bool → Bool → ℝ := fun a y ↦
    match a, y with
    | false, true => 2
    | false, false => 0
    | true, _ => 1
  let α : Fin 2 → ℝ := ![1 / 2, 1 / 8]
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hu : IsBoundedUtility u 2 := by
    intro a y
    cases a <;> cases y <;> simp [u]
  have hα : IsOutageLevelSeq α := by
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k <;> simp [α] <;> norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢ ; norm_num
  have hw : IsSimplexWeight w := by
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k <;> simp [w]
    · simp [w, Fin.sum_univ_two]
      norm_num
  refine ⟨P, hP, u, 2, α, w, hu, by norm_num, hα, hw, ?_⟩
  have hPreal_true : P.real {p : Unit × Bool | p.2 = true} = 3 / 4 := by
    rw [measureReal_def, twoStateMeasure_apply]
    simp
  have hopt_upper : radpoOpt P u 2 α w ≤ 1 := by
    rw [radpoOpt_le_iff hu (by norm_num) hα.nonneg hw.nonneg]
    intro a ν hfeas
    have hobj : radpoObj P.fst w ν = (1 / 2 : ℝ) * ν 0 () + (1 / 2 : ℝ) * ν 1 () := by
      rw [radpoObj, hPfst, Fin.sum_univ_two, rieszIntegralExt_dirac_unit,
        rieszIntegralExt_dirac_unit]
      simp [w]
    rw [hobj]
    cases ha : a () with
    | false =>
      have hν0 : ν 0 () ≤ 2 := hfeas.cert_le_umax 0 ()
      have hν1 : ν 1 () ≤ 0 := by
        by_contra hlt
        push Not at hlt
        have hrel := hfeas.reliability_of_measurableSet 1 .of_discrete
        have hset : {p : Unit × Bool | ν 1 p.1 ≤ u (a p.1) p.2} ⊆
            {p : Unit × Bool | p.2 = true} := by
          rintro ⟨⟨⟩, y⟩ hy
          cases y with
          | false =>
            simp [ha, u] at hy
            linarith
          | true => rfl
        have hmeas : P.real {p : Unit × Bool | ν 1 p.1 ≤ u (a p.1) p.2} ≤ 3 / 4 := by
          rw [← hPreal_true]
          exact measureReal_mono hset
        have hα1 : 1 - α 1 = 7 / 8 := by simp [α]; norm_num
        linarith
      linarith
    | true =>
      have hν0 : ν 0 () ≤ 1 := by
        by_contra hlt
        push Not at hlt
        have hrel := hfeas.reliability_of_measurableSet 0 .of_discrete
        have hempty : {p : Unit × Bool | ν 0 p.1 ≤ u (a p.1) p.2} = ∅ := by
          ext ⟨⟨⟩, y⟩
          cases y <;> simp [ha, u, not_le.mpr hlt]
        rw [hempty, measureReal_empty] at hrel
        have hα0 : 1 - α 0 = 1 / 2 := by simp [α]; norm_num
        linarith
      have hν1 : ν 1 () ≤ 1 := le_trans (hfeas.antitone () (by decide : (0 : Fin 2) ≤ 1)) hν0
      linarith
  have hsingle0 : 2 ≤ singleLevelOpt P u 2 (α 0) := by
    have hfeas0 : IsSingleLevelFeasible P u 2 (α 0) (fun _ ↦ false) (fun _ ↦ 2) := by
      rw [isSingleLevelFeasible_iff_of_measurableSet .of_discrete]
      refine ⟨fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_⟩
      have hset : {p : Unit × Bool | (2 : ℝ) ≤ u false p.2} = {p : Unit × Bool | p.2 = true} := by
        ext ⟨⟨⟩, y⟩
        cases y <;> simp [u]
      rw [hset, hPreal_true]
      simp [α]
      norm_num
    have hle := le_singleLevelOpt_of_isSingleLevelFeasible hfeas0
    simpa [singleLevelObj, hPfst, rieszIntegralExt_dirac_unit] using hle
  have hsingle1 : 1 ≤ singleLevelOpt P u 2 (α 1) := by
    have hfeas1 : IsSingleLevelFeasible P u 2 (α 1) (fun _ ↦ true) (fun _ ↦ 1) := by
      rw [isSingleLevelFeasible_iff_of_measurableSet .of_discrete]
      refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
      have hset : {p : Unit × Bool | (1 : ℝ) ≤ u true p.2} = Set.univ := by
        ext ⟨⟨⟩, y⟩
        cases y <;> simp [u]
      rw [hset, probReal_univ]
      simp [α]
    have hle := le_singleLevelOpt_of_isSingleLevelFeasible hfeas1
    simpa [singleLevelObj, hPfst, rieszIntegralExt_dirac_unit] using hle
  have hsum : (3 / 2 : ℝ) ≤ ∑ k : Fin 2, w k * singleLevelOpt P u 2 (α k) := by
    rw [Fin.sum_univ_two]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  linarith

/-- Two-policy tail-certificate separation witness:
at outage levels $\alpha_1 = 0.2$ and $\alpha_2 = \alpha_1 / 10 = 0.02$ with $u_{\max} = 10$,
there exist two policies $a_A, a_B$ that achieve the exact same maximum feasible utility
certificate $\nu_1^A = \nu_1^B = 5.25$ at the coarse outage level $\alpha_1 = 0.2$, whereas at
the stringent outage level $\alpha_2 = 0.02$ policy $a_A$ certifies $\nu_2^A = 4.65$ while policy
$a_B$ can certify at most $\nu_2^B = 1.90 < \nu_2^A$. -/
theorem exists_matching_coarse_distinct_fine_certificates :
    ∃ (P : Measure (Unit × Bool)) (_ : IsProbabilityMeasure P)
      (u : Bool → Bool → ℝ) (α : Fin 2 → ℝ) (aA aB : Unit → Bool)
      (νA νB : Fin 2 → Unit → ℝ),
      IsBoundedUtility u 10 ∧ IsOutageLevelSeq α ∧
      α 0 = 1 / 5 ∧ α 1 = 1 / 50 ∧
      IsRADPOFeasible P u 10 α aA νA ∧
      IsRADPOFeasible P u 10 α aB νB ∧
      νA 0 () = 21 / 4 ∧ νB 0 () = 21 / 4 ∧
      (∀ ν₀ : Unit → ℝ, IsSingleLevelFeasible P u 10 (α 0) aA ν₀ → ν₀ () ≤ νA 0 ()) ∧
      (∀ ν₀ : Unit → ℝ, IsSingleLevelFeasible P u 10 (α 0) aB ν₀ → ν₀ () ≤ νB 0 ()) ∧
      νA 1 () = 93 / 20 ∧ νB 1 () = 19 / 10 ∧
      νB 1 () < νA 1 () ∧
      (∀ ν₁ : Unit → ℝ, IsSingleLevelFeasible P u 10 (α 1) aB ν₁ → ν₁ () ≤ νB 1 ()) := by
  let P := twoStateMeasure (1 / 5 : ℝ≥0∞) (4 / 5 : ℝ≥0∞)
  have hq : (1 / 5 : ℝ≥0∞) + (4 / 5 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 4 = 5 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_twoStateMeasure hq
  let u : Bool → Bool → ℝ := fun a y ↦
    match a, y with
    | false, true => 21 / 4
    | false, false => 93 / 20
    | true, true => 21 / 4
    | true, false => 19 / 10
  let α : Fin 2 → ℝ := ![1 / 5, 1 / 50]
  let aA : Unit → Bool := fun _ ↦ false
  let aB : Unit → Bool := fun _ ↦ true
  let νA : Fin 2 → Unit → ℝ := ![fun _ ↦ 21 / 4, fun _ ↦ 93 / 20]
  let νB : Fin 2 → Unit → ℝ := ![fun _ ↦ 21 / 4, fun _ ↦ 19 / 10]
  have hu : IsBoundedUtility u 10 := by
    intro a y
    cases a <;> cases y <;> simp [u] <;> norm_num
  have hα : IsOutageLevelSeq α := by
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k <;> simp [α] <;> norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢ ; norm_num
  have hPreal_true : P.real {p : Unit × Bool | p.2 = true} = 4 / 5 := by
    rw [measureReal_def, twoStateMeasure_apply]
    simp
  have hfeasA : IsRADPOFeasible P u 10 α aA νA := by
    rw [isRADPOFeasible_iff_of_measurableSet fun _ ↦ .of_discrete]
    refine ⟨?_, ?_, ?_⟩
    · intro k ⟨⟩
      fin_cases k <;> simp [νA] <;> norm_num
    · intro k
      fin_cases k
      · change 1 - α 0 ≤ P.real {p : Unit × Bool | νA 0 p.1 ≤ u (aA p.1) p.2}
        have hset : {p : Unit × Bool | νA 0 p.1 ≤ u (aA p.1) p.2} =
            {p : Unit × Bool | p.2 = true} := by
          ext ⟨⟨⟩, y⟩
          cases y <;> simp [νA, aA, u] ; norm_num
        rw [hset, hPreal_true]
        simp [α]
        norm_num
      · change 1 - α 1 ≤ P.real {p : Unit × Bool | νA 1 p.1 ≤ u (aA p.1) p.2}
        have hset : {p : Unit × Bool | νA 1 p.1 ≤ u (aA p.1) p.2} = Set.univ := by
          ext ⟨⟨⟩, y⟩
          cases y <;> simp [νA, aA, u] ; norm_num
        rw [hset, probReal_univ]
        simp [α]
    · intro ⟨⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp [νA] at hij ⊢ ; norm_num
  have hfeasB : IsRADPOFeasible P u 10 α aB νB := by
    rw [isRADPOFeasible_iff_of_measurableSet fun _ ↦ .of_discrete]
    refine ⟨?_, ?_, ?_⟩
    · intro k ⟨⟩
      fin_cases k <;> simp [νB] <;> norm_num
    · intro k
      fin_cases k
      · change 1 - α 0 ≤ P.real {p : Unit × Bool | νB 0 p.1 ≤ u (aB p.1) p.2}
        have hset : {p : Unit × Bool | νB 0 p.1 ≤ u (aB p.1) p.2} =
            {p : Unit × Bool | p.2 = true} := by
          ext ⟨⟨⟩, y⟩
          cases y <;> simp [νB, aB, u] ; norm_num
        rw [hset, hPreal_true]
        simp [α]
        norm_num
      · change 1 - α 1 ≤ P.real {p : Unit × Bool | νB 1 p.1 ≤ u (aB p.1) p.2}
        have hset : {p : Unit × Bool | νB 1 p.1 ≤ u (aB p.1) p.2} = Set.univ := by
          ext ⟨⟨⟩, y⟩
          cases y <;> simp [νB, aB, u] ; norm_num
        rw [hset, probReal_univ]
        simp [α]
    · intro ⟨⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp [νB] at hij ⊢ ; norm_num
  refine ⟨P, hP, u, α, aA, aB, νA, νB, hu, hα, rfl, rfl, hfeasA, hfeasB, rfl, rfl,
    ?_, ?_, rfl, rfl, by simp [νA, νB]; norm_num, ?_⟩
  · intro ν₀ hν₀
    by_contra hlt
    push Not at hlt
    have hrel := hν₀.reliability_of_measurableSet .of_discrete
    have hempty : {p : Unit × Bool | ν₀ p.1 ≤ u (aA p.1) p.2} = ∅ := by
      ext ⟨⟨⟩, y⟩
      cases y <;> simp [aA, u] <;> simp [νA] at hlt <;> linarith
    rw [hempty, measureReal_empty] at hrel
    simp [α] at hrel
    linarith
  · intro ν₀ hν₀
    by_contra hlt
    push Not at hlt
    have hrel := hν₀.reliability_of_measurableSet .of_discrete
    have hempty : {p : Unit × Bool | ν₀ p.1 ≤ u (aB p.1) p.2} = ∅ := by
      ext ⟨⟨⟩, y⟩
      cases y <;> simp [aB, u] <;> simp [νB] at hlt <;> linarith
    rw [hempty, measureReal_empty] at hrel
    simp [α] at hrel
    linarith
  · intro ν₁ hν₁
    by_contra hlt
    push Not at hlt
    have hrel := hν₁.reliability_of_measurableSet .of_discrete
    have hsub : {p : Unit × Bool | ν₁ p.1 ≤ u (aB p.1) p.2} ⊆
        {p : Unit × Bool | p.2 = true} := by
      rintro ⟨⟨⟩, y⟩ hy
      cases y with
      | false =>
        simp [aB, u] at hy
        simp [νB] at hlt
        linarith
      | true => rfl
    have hmeas : P.real {p : Unit × Bool | ν₁ p.1 ≤ u (aB p.1) p.2} ≤ 4 / 5 := by
      rw [← hPreal_true]
      exact measureReal_mono hsub
    simp [α] at hrel
    linarith

end Papers.arxiv_2609_11524
