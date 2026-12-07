module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, Paweł Przybyłowicz,
   "Convergence and stability of randomized implicit two-stage Runge-Kutta schemes",
   arXiv:2404.19059, https://arxiv.org/abs/2404.19059v1, DOI:
   https://doi.org/10.1007/s10543-024-01050-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19059.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-!
# Existence and Uniqueness of Implicit Runge–Kutta Schemes

Well-posedness of the semi-implicit randomized scheme `(S1)` (Lemma 1), the implicit randomized
scheme `(S2)` (Lemma 2), and their deterministic counterparts `(det S1)` and `(det S2)` under
the Lipschitz–step-size condition `L * h < 1`, proved under standard Lean axioms.

## Main declarations

- `IsUniformIID.measurable`, `ae_mem_Icc_of_hasLaw_uniform`,
  `measurable_of_ae_eq_completedGenFiltration`: measurability and `[0, 1]` support helpers for
  `IsUniformIID` and `completedGenFiltration`.
- `s2Step_ae_unique`, `exists_s2Step`, `existsUnique_isS2Sol`, `isS2Sol_measurable`: single-step
  and full-scheme existence, `ℱ_j`-adaptedness, and `μ`-a.e. uniqueness for `(S2)` (Lemma 2).
- `s1Step_ae_unique`, `exists_s1Step`, `existsUnique_isS1Sol`, `isS1Sol_measurable`: single-step
  and full-scheme existence, `ℱ_j`-adaptedness, and `μ`-a.e. uniqueness for `(S1)` (Lemma 1).
- `existsUnique_isDetS1Sol`, `existsUnique_isDetS2Sol`: deterministic existence and uniqueness
  for `(det S1)` and `(det S2)`.

## Source correspondence

- `main.tex` (`arXiv:2404.19059v1`):
  - Section 1: `\eqref{eq:detS1}`, `\eqref{eq:detS2}`.
  - Section 2.2: existence, uniqueness
    up to a null event, and `\mathcal{F}_j`-measurability of `(S1)` and `(S2)`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Papers.arxiv_2404_19059

section Helpers

/-- Measurability of each `τ j` (`1 ≤ j`) extracted from `IsUniformIID`. -/
lemma IsUniformIID.measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) : ∀ j, 1 ≤ j → Measurable (τ j) :=
  ((isUniformIID_iff μ τ).mp hτ).1

/-- If `X` has law `Uniform(0, 1)` under `μ`, then `X ω ∈ [0, 1]` for `μ`-a.e. `ω`. -/
lemma ae_mem_Icc_of_hasLaw_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (TauCeti.Probability.uniformMeasure 0 1) μ) :
    ∀ᵐ ω ∂μ, X ω ∈ Set.Icc 0 1 := by
  have h_ioc : ∀ᵐ ω ∂μ, X ω ∈ Set.Ioc 0 1 := by
    rw [hX.ae_iff measurableSet_Ioc.mem]
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  filter_upwards [h_ioc] with ω hω
  exact Set.Ioc_subset_Icc_self hω

/-- A function equal `μ`-a.e. to an `ℱ_j`-measurable function is `ℱ_j`-measurable. -/
lemma measurable_of_ae_eq_completedGenFiltration {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {μ : Measure Ω} [μ.IsComplete] {τ : ℕ → Ω → ℝ}
    (hτ : ∀ j, 1 ≤ j → Measurable (τ j)) {j : ℕ} {f g : Ω → β}
    (hg : @Measurable Ω β (completedGenFiltration τ μ hτ j) _ g) (hfg : f =ᵐ[μ] g) :
    @Measurable Ω β (completedGenFiltration τ μ hτ j) _ f := by
  intro s hs
  have h_ae : f ⁻¹' s =ᵐ[μ] g ⁻¹' s := by
    filter_upwards [hfg] with ω hω
    simp only [Set.mem_preimage, hω]
  exact Filtration.IsComplete.measurableSet_of_ae_eq (hg hs) h_ae

private lemma continuous_uncurry_projIcc {a b : ℝ} (hab : a ≤ b) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ)) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      f (Set.projIcc a b hab q.1 : ℝ) q.2) := by
  have hφ : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ((Set.projIcc a b hab q.1 : ℝ), q.2)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hmem : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
      ((Set.projIcc a b hab q.1 : ℝ), q.2) ∈ Set.Icc a b ×ˢ Set.univ :=
    fun q ↦ ⟨(Set.projIcc a b hab q.1).2, Set.mem_univ q.2⟩
  exact hf_cont.comp_continuous hφ hmem

private lemma contractingWith_s2Map {a b h L : ℝ} {d : ℕ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hLh : L * h < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (θ t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ContractingWith ⟨L * h, mul_nonneg hL hh⟩
      (fun x ↦ v + h • f (Set.projIcc a b hab θ : ℝ)
        ((1 - (Set.projIcc 0 1 zero_le_one t : ℝ)) • v +
          (Set.projIcc 0 1 zero_le_one t : ℝ) • x)) := by
  refine ⟨by exact_mod_cast hLh, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  set θ' : ℝ := (Set.projIcc a b hab θ : ℝ)
  set t' : ℝ := (Set.projIcc 0 1 zero_le_one t : ℝ)
  have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc 0 1 zero_le_one t).2
  have hθ'_mem : θ' ∈ Set.Icc a b := (Set.projIcc a b hab θ).2
  have h_diff : ((1 - t') • v + t' • x) - ((1 - t') • v + t' • y) = t' • (x - y) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub]
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hh]
  calc h * ‖f θ' ((1 - t') • v + t' • x) - f θ' ((1 - t') • v + t' • y)‖
      ≤ h * (L * ‖((1 - t') • v + t' • x) - ((1 - t') • v + t' • y)‖) :=
        mul_le_mul_of_nonneg_left (hf_lip θ' hθ'_mem _ _) hh
    _ = h * (L * (|t'| * ‖x - y‖)) := by rw [h_diff, norm_smul, Real.norm_eq_abs]
    _ ≤ h * (L * (1 * ‖x - y‖)) := by
        rw [abs_of_nonneg ht'_mem.1]; gcongr; exact ht'_mem.2
    _ = (⟨L * h, mul_nonneg hL hh⟩ : NNReal) * ‖x - y‖ := by
        change h * (L * (1 * ‖x - y‖)) = (L * h) * ‖x - y‖; ring

private lemma contractingWith_s1Map {a b h L : ℝ} {d : ℕ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hLh : L * h < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (θ t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ContractingWith ⟨L * h, mul_nonneg hL hh⟩
      (fun x ↦ v + ((Set.projIcc 0 1 zero_le_one t : ℝ) * h) •
        f (Set.projIcc a b hab θ : ℝ) x) := by
  refine ⟨by exact_mod_cast hLh, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  set θ' : ℝ := (Set.projIcc a b hab θ : ℝ)
  set t' : ℝ := (Set.projIcc 0 1 zero_le_one t : ℝ)
  have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc 0 1 zero_le_one t).2
  have hθ'_mem : θ' ∈ Set.Icc a b := (Set.projIcc a b hab θ).2
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (mul_nonneg ht'_mem.1 hh)]
  calc (t' * h) * ‖f θ' x - f θ' y‖
      ≤ (t' * h) * (L * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hf_lip θ' hθ'_mem x y) (mul_nonneg ht'_mem.1 hh)
    _ ≤ (1 * h) * (L * ‖x - y‖) := by gcongr; exact ht'_mem.2
    _ = (⟨L * h, mul_nonneg hL hh⟩ : NNReal) * ‖x - y‖ := by
        change (1 * h) * (L * ‖x - y‖) = (L * h) * ‖x - y‖; ring

private lemma s2Step_unique_pt {a b h L : ℝ} {d : ℕ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hLh : L * h < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {θ t : ℝ} (hθ : θ ∈ Set.Icc a b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {v x y : EuclideanSpace ℝ (Fin d)}
    (hx : x = v + h • f θ ((1 - t) • v + t • x))
    (hy : y = v + h • f θ ((1 - t) • v + t • y)) : x = y := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ v + h • f (Set.projIcc a b hab θ : ℝ)
      ((1 - (Set.projIcc 0 1 zero_le_one t : ℝ)) • v +
        (Set.projIcc 0 1 zero_le_one t : ℝ) • z)
  have hcw := contractingWith_s2Map hab hh hL hLh hf_lip θ t v
  have hp1 := Set.projIcc_of_mem hab hθ
  have hp2 := Set.projIcc_of_mem zero_le_one ht
  have hfx : Function.IsFixedPt F x := by
    change v + h • f _ _ = x; simpa only [hp1, hp2] using hx.symm
  have hfy : Function.IsFixedPt F y := by
    change v + h • f _ _ = y; simpa only [hp1, hp2] using hy.symm
  exact hcw.fixedPoint_unique' hfx hfy

private lemma s1Step_unique_pt {a b h L : ℝ} {d : ℕ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hLh : L * h < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {θ t : ℝ} (hθ : θ ∈ Set.Icc a b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {v x y : EuclideanSpace ℝ (Fin d)}
    (hx : x = v + (t * h) • f θ x) (hy : y = v + (t * h) • f θ y) : x = y := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ v + ((Set.projIcc 0 1 zero_le_one t : ℝ) * h) • f (Set.projIcc a b hab θ : ℝ) z
  have hcw := contractingWith_s1Map hab hh hL hLh hf_lip θ t v
  have hp1 := Set.projIcc_of_mem hab hθ
  have hp2 := Set.projIcc_of_mem zero_le_one ht
  have hfx : Function.IsFixedPt F x := by
    change v + _ • f _ _ = x; simpa only [hp1, hp2] using hx.symm
  have hfy : Function.IsFixedPt F y := by
    change v + _ • f _ _ = y; simpa only [hp1, hp2] using hy.symm
  exact hcw.fixedPoint_unique' hfx hfy

private noncomputable def s2PointwiseSol {a b h L : ℝ} {d : ℕ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hLh : L * h < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (θ t : ℝ) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (contractingWith_s2Map hab hh hL hLh hf_lip θ t v).fixedPoint _

private lemma s2PointwiseSol_eq {a b h L : ℝ} {d : ℕ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hLh : L * h < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {θ t : ℝ} (hθ : θ ∈ Set.Icc a b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    s2PointwiseSol hab hh hL hLh hf_lip θ t v =
      v + h • f θ ((1 - t) • v + t • s2PointwiseSol hab hh hL hLh hf_lip θ t v) := by
  have hp1 := Set.projIcc_of_mem hab hθ
  have hp2 := Set.projIcc_of_mem zero_le_one ht
  have hfp := (contractingWith_s2Map hab hh hL hLh hf_lip θ t v).fixedPoint_isFixedPt
  dsimp only [s2PointwiseSol]
  simpa only [hp1, hp2] using hfp.symm

private noncomputable def s1PointwiseSol {a b h L : ℝ} {d : ℕ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hLh : L * h < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (θ t : ℝ) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (contractingWith_s1Map hab hh hL hLh hf_lip θ t v).fixedPoint _

private lemma s1PointwiseSol_eq {a b h L : ℝ} {d : ℕ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hLh : L * h < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {θ t : ℝ} (hθ : θ ∈ Set.Icc a b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    s1PointwiseSol hab hh hL hLh hf_lip θ t v =
      v + (t * h) • f θ (s1PointwiseSol hab hh hL hLh hf_lip θ t v) := by
  have hp1 := Set.projIcc_of_mem hab hθ
  have hp2 := Set.projIcc_of_mem zero_le_one ht
  have hfp := (contractingWith_s1Map hab hh hL hLh hf_lip θ t v).fixedPoint_isFixedPt
  dsimp only [s1PointwiseSol]
  simpa only [hp1, hp2] using hfp.symm

private lemma measurable_fixedPoint_of_contracting {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [CompleteSpace E] [Nonempty E] [MeasurableSpace E] [BorelSpace E]
    {T : Ω → E → E} {c : NNReal} (hc : ∀ ω, ContractingWith c (T ω))
    {v0 : Ω → E} (hv0 : Measurable v0)
    (hT : ∀ v : Ω → E, Measurable v → Measurable (fun ω ↦ T ω (v ω))) :
    Measurable (fun ω ↦ (hc ω).fixedPoint (T ω)) := by
  have hv_meas : ∀ k : ℕ, Measurable (fun ω ↦ (T ω)^[k] (v0 ω)) := fun k ↦ by
    induction k with
    | zero => simpa using hv0
    | succ k ih => simpa only [Function.iterate_succ_apply'] using hT _ ih
  have h_lim : Tendsto (fun k ω ↦ (T ω)^[k] (v0 ω)) atTop
      (𝓝 (fun ω ↦ (hc ω).fixedPoint (T ω))) :=
    tendsto_pi_nhds.mpr fun ω ↦ (hc ω).tendsto_iterate_fixedPoint (v0 ω)
  exact measurable_of_tendsto_metrizable hv_meas h_lim

private lemma measurable_s2Map {Ω : Type*} [MeasurableSpace Ω] {a b h : ℝ} (hab : a ≤ b) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    {θ t : Ω → ℝ} (hθ : Measurable θ) (ht : Measurable t)
    {vprev v : Ω → EuclideanSpace ℝ (Fin d)} (hvprev : Measurable vprev) (hv : Measurable v) :
    Measurable (fun ω ↦ vprev ω + h • f (Set.projIcc a b hab (θ ω) : ℝ)
      ((1 - (Set.projIcc 0 1 zero_le_one (t ω) : ℝ)) • vprev ω +
        (Set.projIcc 0 1 zero_le_one (t ω) : ℝ) • v ω)) := by
  have hf_ext := (continuous_uncurry_projIcc hab hf_cont).measurable
  have ht' : Measurable (fun ω ↦ (Set.projIcc 0 1 zero_le_one (t ω) : ℝ)) :=
    (continuous_subtype_val.comp continuous_projIcc).measurable.comp ht
  have harg := (((measurable_const (a := (1 : ℝ))).sub ht').smul hvprev).add (ht'.smul hv)
  exact hvprev.add ((hf_ext.comp (hθ.prodMk harg)).const_smul h)

private lemma measurable_s1Map {Ω : Type*} [MeasurableSpace Ω] {a b h : ℝ} (hab : a ≤ b) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    {θ t : Ω → ℝ} (hθ : Measurable θ) (ht : Measurable t)
    {vprev v : Ω → EuclideanSpace ℝ (Fin d)} (hvprev : Measurable vprev) (hv : Measurable v) :
    Measurable (fun ω ↦ vprev ω + ((Set.projIcc 0 1 zero_le_one (t ω) : ℝ) * h) •
      f (Set.projIcc a b hab (θ ω) : ℝ) (v ω)) := by
  have hf_ext := (continuous_uncurry_projIcc hab hf_cont).measurable
  have ht' : Measurable (fun ω ↦ (Set.projIcc 0 1 zero_le_one (t ω) : ℝ) * h) :=
    ((continuous_subtype_val.comp continuous_projIcc).measurable.comp ht).mul_const h
  exact hvprev.add (ht'.smul (hf_ext.comp (hθ.prodMk hv)))

private lemma measurable_s1Update {Ω : Type*} [MeasurableSpace Ω] {a b h : ℝ} (hab : a ≤ b)
    {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    {θ : Ω → ℝ} (hθ : Measurable θ)
    {vprev v : Ω → EuclideanSpace ℝ (Fin d)} (hvprev : Measurable vprev) (hv : Measurable v) :
    Measurable (fun ω ↦ vprev ω + h • f (Set.projIcc a b hab (θ ω) : ℝ) (v ω)) :=
  hvprev.add (((continuous_uncurry_projIcc hab hf_cont).measurable.comp
    (hθ.prodMk hv)).const_smul h)

private lemma measurable_randGridPoint_completedGenFiltration {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [μ.IsComplete] (τ : ℕ → Ω → ℝ)
    (hτm : ∀ j, 1 ≤ j → Measurable (τ j)) (a b : ℝ) (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) :
    @Measurable Ω ℝ (completedGenFiltration τ μ hτm j) _ (randGridPoint a b n τ j) := by
  have hθ_eq : randGridPoint a b n τ j =
      fun ω ↦ gridPoint a b n (j - 1) + gridStep a b n * τ j ω :=
    funext (randGridPoint_def a b n τ j)
  rw [hθ_eq]
  exact ((measurable_tau_completedGenFiltration τ μ hτm hj1 le_rfl).const_mul
    (gridStep a b n)).const_add (gridPoint a b n (j - 1))

end Helpers

section S2Existence

/-- Single-step `μ`-a.e. uniqueness for scheme `(S2)`. -/
lemma s2Step_ae_unique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b) {n d j : ℕ} (hn : 0 < n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) {L : ℝ} (hL : 0 ≤ L) (hLh : L * gridStep a b n < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (hτj : HasLaw (τ j) (TauCeti.Probability.uniformMeasure 0 1) μ)
    {Vprev V₁ V₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (h₁ : ∀ᵐ ω ∂μ, V₁ ω = Vprev ω + gridStep a b n •
      f (randGridPoint a b n τ j ω) ((1 - τ j ω) • Vprev ω + τ j ω • V₁ ω))
    (h₂ : ∀ᵐ ω ∂μ, V₂ ω = Vprev ω + gridStep a b n •
      f (randGridPoint a b n τ j ω) ((1 - τ j ω) • Vprev ω + τ j ω • V₂ ω)) :
    V₁ =ᵐ[μ] V₂ := by
  filter_upwards [ae_mem_Icc_of_hasLaw_uniform hτj, h₁, h₂] with ω hτω h1ω h2ω
  exact s2Step_unique_pt hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
    (randGridPoint_mem_Icc hab.le hn hj1 hjn hτω) hτω h1ω h2ω

private lemma measurable_s2PointwiseSol {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [μ.IsComplete] {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {a b : ℝ} (hab : a < b) {n d : ℕ}
    {L : ℝ} (hL : 0 ≤ L) (hLh : L * gridStep a b n < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {j : ℕ} (hj1 : 1 ≤ j) {Vprev : Ω → EuclideanSpace ℝ (Fin d)}
    (hVprev : @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable (j - 1)) _ Vprev) :
    @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _
      (fun ω ↦ s2PointwiseSol hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
        (randGridPoint a b n τ j ω) (τ j ω) (Vprev ω)) := by
  let ℱ := completedGenFiltration τ μ hτ.measurable
  have hVprev_j : @Measurable Ω _ (ℱ j) _ Vprev := hVprev.mono (ℱ.mono (Nat.sub_le j 1)) le_rfl
  have hτj := measurable_tau_completedGenFiltration τ μ hτ.measurable hj1 le_rfl
  have hθj := measurable_randGridPoint_completedGenFiltration μ τ hτ.measurable a b n hj1
  exact @measurable_fixedPoint_of_contracting Ω (EuclideanSpace ℝ (Fin d)) (ℱ j)
    _ _ _ _ _ _ _ _ Vprev hVprev_j fun v hv ↦
      @measurable_s2Map Ω (ℱ j) a b (gridStep a b n) hab.le d f hf_cont
        (randGridPoint a b n τ j) (τ j) hθj hτj Vprev v hVprev_j hv

/-- Single-step existence, `ℱ_j`-measurability, and `μ`-a.e. uniqueness for `(S2)`. -/
lemma exists_s2Step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ)
    {a b : ℝ} (hab : a < b) {n d : ℕ} (hn : 0 < n)
    {L : ℝ} (hL : 0 ≤ L) (hLh : L * gridStep a b n < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {Vprev : Ω → EuclideanSpace ℝ (Fin d)}
    (hVprev : @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable (j - 1)) _ Vprev) :
    ∃ Vcurr : Ω → EuclideanSpace ℝ (Fin d),
      @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ Vcurr ∧
      (∀ᵐ ω ∂μ, Vcurr ω = Vprev ω + gridStep a b n •
        f (randGridPoint a b n τ j ω) ((1 - τ j ω) • Vprev ω + τ j ω • Vcurr ω)) ∧
      (∀ W : Ω → EuclideanSpace ℝ (Fin d),
        (∀ᵐ ω ∂μ, W ω = Vprev ω + gridStep a b n •
          f (randGridPoint a b n τ j ω) ((1 - τ j ω) • Vprev ω + τ j ω • W ω)) →
        W =ᵐ[μ] Vcurr) := by
  have hτlaw := ((isUniformIID_iff μ τ).mp hτ).2.1
  let Vcurr : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    s2PointwiseSol hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
      (randGridPoint a b n τ j ω) (τ j ω) (Vprev ω)
  have hVcurr_eq : ∀ᵐ ω ∂μ, Vcurr ω = Vprev ω + gridStep a b n •
      f (randGridPoint a b n τ j ω) ((1 - τ j ω) • Vprev ω + τ j ω • Vcurr ω) := by
    filter_upwards [ae_mem_Icc_of_hasLaw_uniform (hτlaw j hj1)] with ω hτω
    exact s2PointwiseSol_eq hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
      (randGridPoint_mem_Icc hab.le hn hj1 hjn hτω) hτω (Vprev ω)
  refine ⟨Vcurr, measurable_s2PointwiseSol hτ hab hL hLh hf_cont hf_lip hj1 hVprev,
    hVcurr_eq, fun W hW ↦ s2Step_ae_unique hab hn hj1 hjn hL hLh hf_lip (hτlaw j hj1) hW hVcurr_eq⟩

/-- Full-scheme existence, `ℱ_j`-adaptedness, and `μ`-a.e. uniqueness for `(S2)`. -/
theorem existsUnique_isS2Sol {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ)
    {a b : ℝ} (hab : a < b) {n d : ℕ} (hn : 0 < n)
    {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) (hLh : L * gridStep a b n < 1) :
    ∃ V : ℕ → Ω → EuclideanSpace ℝ (Fin d),
      IsS2Sol μ τ a b n d η f V ∧
      (∀ j ≤ n, @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ (V j)) ∧
      (∀ V' : ℕ → Ω → EuclideanSpace ℝ (Fin d), IsS2Sol μ τ a b n d η f V' →
        ∀ j ≤ n, V' j =ᵐ[μ] V j) := by
  have ⟨_, hf_cont, _, _, hf_lip⟩ := (inClassF_iff a b d K L ϱ η f).mp hF
  have hτlaw := ((isUniformIID_iff μ τ).mp hτ).2.1
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin d) := Nat.rec (fun _ ↦ η) fun k prev ω ↦
    s2PointwiseSol hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
      (randGridPoint a b n τ (k + 1) ω) (τ (k + 1) ω) (prev ω)
  have hVm : ∀ j, @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ (V j) := by
    intro j
    induction j with
    | zero =>
      exact @measurable_const (EuclideanSpace ℝ (Fin d)) Ω _
        (completedGenFiltration τ μ hτ.measurable 0) η
    | succ k ih =>
      exact measurable_s2PointwiseSol hτ hab hL hLh hf_cont hf_lip (Nat.succ_pos k) ih
  have hVeq : ∀ j, 1 ≤ j → j ≤ n → ∀ᵐ ω ∂μ, V j ω = V (j - 1) ω + gridStep a b n •
      f (randGridPoint a b n τ j ω) ((1 - τ j ω) • V (j - 1) ω + τ j ω • V j ω) := by
    intro j hj1 hj
    cases j with
    | zero => omega
    | succ k =>
      filter_upwards [ae_mem_Icc_of_hasLaw_uniform (hτlaw (k + 1) (Nat.succ_pos k))] with ω hτω
      exact s2PointwiseSol_eq hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
        (randGridPoint_mem_Icc hab.le hn (Nat.succ_pos k) hj hτω) hτω (V k ω)
  refine ⟨V, (isS2Sol_iff μ τ a b n d η f V).mpr ⟨rfl, hVeq⟩, fun j _ ↦ hVm j,
    fun V' hV' j hj ↦ ?_⟩
  have ⟨hV'0, hV'eq⟩ := (isS2Sol_iff μ τ a b n d η f V').mp hV'
  induction j with
  | zero => rw [hV'0]; rfl
  | succ j ih =>
    have hprev : V' j =ᵐ[μ] V j := ih (Nat.le_of_succ_le hj)
    have h1 : ∀ᵐ ω ∂μ, V' (j + 1) ω = V j ω + gridStep a b n •
        f (randGridPoint a b n τ (j + 1) ω)
          ((1 - τ (j + 1) ω) • V j ω + τ (j + 1) ω • V' (j + 1) ω) := by
      filter_upwards [hprev, hV'eq (j + 1) (Nat.succ_pos j) hj] with ω hω hstep
      simpa only [Nat.add_sub_cancel, hω] using hstep
    have h2 : ∀ᵐ ω ∂μ, V (j + 1) ω = V j ω + gridStep a b n •
        f (randGridPoint a b n τ (j + 1) ω)
          ((1 - τ (j + 1) ω) • V j ω + τ (j + 1) ω • V (j + 1) ω) := by
      simpa only [Nat.add_sub_cancel] using hVeq (j + 1) (Nat.succ_pos j) hj
    exact s2Step_ae_unique hab hn (Nat.succ_pos j) hj hL hLh hf_lip
      (hτlaw (j + 1) (Nat.succ_pos j)) h1 h2

/-- Any solution `V'` to `(S2)` is automatically `ℱ_j`-measurable for all `j ≤ n`. -/
lemma isS2Sol_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ)
    {a b : ℝ} (hab : a < b) {n d : ℕ} (hn : 0 < n)
    {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) (hLh : L * gridStep a b n < 1)
    {V' : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hV' : IsS2Sol μ τ a b n d η f V') :
    ∀ j ≤ n, @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ (V' j) := by
  obtain ⟨V, _, hVm, hVuniq⟩ := existsUnique_isS2Sol hτ hab hn hL hF hLh
  intro j hj
  exact measurable_of_ae_eq_completedGenFiltration hτ.measurable (hVm j hj) (hVuniq V' hV' j hj)

end S2Existence

section S1Existence

/-- Single-step `μ`-a.e. uniqueness for the implicit intermediate stage of `(S1)`. -/
lemma s1Step_ae_unique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} {a b : ℝ} (hab : a < b) {n d j : ℕ} (hn : 0 < n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) {L : ℝ} (hL : 0 ≤ L) (hLh : L * gridStep a b n < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (hτj : HasLaw (τ j) (TauCeti.Probability.uniformMeasure 0 1) μ)
    {Vprev W₁ W₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (h₁ : ∀ᵐ ω ∂μ, W₁ ω = Vprev ω + (τ j ω * gridStep a b n) •
      f (randGridPoint a b n τ j ω) (W₁ ω))
    (h₂ : ∀ᵐ ω ∂μ, W₂ ω = Vprev ω + (τ j ω * gridStep a b n) •
      f (randGridPoint a b n τ j ω) (W₂ ω)) :
    W₁ =ᵐ[μ] W₂ := by
  filter_upwards [ae_mem_Icc_of_hasLaw_uniform hτj, h₁, h₂] with ω hτω h1ω h2ω
  exact s1Step_unique_pt hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
    (randGridPoint_mem_Icc hab.le hn hj1 hjn hτω) hτω h1ω h2ω

private lemma measurable_s1PointwiseSol {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [μ.IsComplete] {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {a b : ℝ} (hab : a < b) {n d : ℕ}
    {L : ℝ} (hL : 0 ≤ L) (hLh : L * gridStep a b n < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {j : ℕ} (hj1 : 1 ≤ j) {Vprev : Ω → EuclideanSpace ℝ (Fin d)}
    (hVprev : @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable (j - 1)) _ Vprev) :
    @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _
      (fun ω ↦ s1PointwiseSol hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
        (randGridPoint a b n τ j ω) (τ j ω) (Vprev ω)) := by
  let ℱ := completedGenFiltration τ μ hτ.measurable
  have hVprev_j : @Measurable Ω _ (ℱ j) _ Vprev := hVprev.mono (ℱ.mono (Nat.sub_le j 1)) le_rfl
  have hτj := measurable_tau_completedGenFiltration τ μ hτ.measurable hj1 le_rfl
  have hθj := measurable_randGridPoint_completedGenFiltration μ τ hτ.measurable a b n hj1
  exact @measurable_fixedPoint_of_contracting Ω (EuclideanSpace ℝ (Fin d)) (ℱ j)
    _ _ _ _ _ _ _ _ Vprev hVprev_j fun v hv ↦
      @measurable_s1Map Ω (ℱ j) a b (gridStep a b n) hab.le d f hf_cont
        (randGridPoint a b n τ j) (τ j) hθj hτj Vprev v hVprev_j hv

/-- Single-step existence, `ℱ_j`-measurability, and `μ`-a.e. uniqueness for `(S1)`. -/
lemma exists_s1Step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ)
    {a b : ℝ} (hab : a < b) {n d : ℕ} (hn : 0 < n)
    {L : ℝ} (hL : 0 ≤ L) (hLh : L * gridStep a b n < 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {Vprev : Ω → EuclideanSpace ℝ (Fin d)}
    (hVprev : @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable (j - 1)) _ Vprev) :
    ∃ VtauCurr Vcurr : Ω → EuclideanSpace ℝ (Fin d),
      @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ VtauCurr ∧
      @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ Vcurr ∧
      (∀ᵐ ω ∂μ, VtauCurr ω = Vprev ω + (τ j ω * gridStep a b n) •
        f (randGridPoint a b n τ j ω) (VtauCurr ω)) ∧
      (∀ᵐ ω ∂μ, Vcurr ω = Vprev ω + gridStep a b n •
        f (randGridPoint a b n τ j ω) (VtauCurr ω)) ∧
      (∀ Wtau W : Ω → EuclideanSpace ℝ (Fin d),
        (∀ᵐ ω ∂μ, Wtau ω = Vprev ω + (τ j ω * gridStep a b n) •
          f (randGridPoint a b n τ j ω) (Wtau ω)) →
        (∀ᵐ ω ∂μ, W ω = Vprev ω + gridStep a b n •
          f (randGridPoint a b n τ j ω) (Wtau ω)) →
        Wtau =ᵐ[μ] VtauCurr ∧ W =ᵐ[μ] Vcurr) := by
  have hτlaw := ((isUniformIID_iff μ τ).mp hτ).2.1
  let ℱ := completedGenFiltration τ μ hτ.measurable
  let VtauCurr : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    s1PointwiseSol hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
      (randGridPoint a b n τ j ω) (τ j ω) (Vprev ω)
  have hVtau_m := measurable_s1PointwiseSol hτ hab hL hLh hf_cont hf_lip hj1 hVprev
  have hVtau_eq : ∀ᵐ ω ∂μ, VtauCurr ω = Vprev ω + (τ j ω * gridStep a b n) •
      f (randGridPoint a b n τ j ω) (VtauCurr ω) := by
    filter_upwards [ae_mem_Icc_of_hasLaw_uniform (hτlaw j hj1)] with ω hτω
    exact s1PointwiseSol_eq hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
      (randGridPoint_mem_Icc hab.le hn hj1 hjn hτω) hτω (Vprev ω)
  let Vcurr : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ Vprev ω + gridStep a b n •
    f (Set.projIcc a b hab.le (randGridPoint a b n τ j ω) : ℝ) (VtauCurr ω)
  have hVcurr_m : @Measurable Ω _ (ℱ j) _ Vcurr :=
    @measurable_s1Update Ω (ℱ j) a b (gridStep a b n) hab.le d f hf_cont
      (randGridPoint a b n τ j)
      (measurable_randGridPoint_completedGenFiltration μ τ hτ.measurable a b n hj1)
      Vprev VtauCurr (hVprev.mono (ℱ.mono (Nat.sub_le j 1)) le_rfl) hVtau_m
  have hVcurr_eq : ∀ᵐ ω ∂μ, Vcurr ω = Vprev ω + gridStep a b n •
      f (randGridPoint a b n τ j ω) (VtauCurr ω) := by
    filter_upwards [ae_mem_Icc_of_hasLaw_uniform (hτlaw j hj1)] with ω hτω
    have hθω := randGridPoint_mem_Icc hab.le hn hj1 hjn hτω
    change Vprev ω + gridStep a b n • f _ _ = _
    simp only [Set.projIcc_of_mem hab.le hθω]
  refine ⟨VtauCurr, Vcurr, hVtau_m, hVcurr_m, hVtau_eq, hVcurr_eq, fun Wtau W hWtau hW ↦ ?_⟩
  have htau_uniq := s1Step_ae_unique hab hn hj1 hjn hL hLh hf_lip (hτlaw j hj1) hWtau hVtau_eq
  refine ⟨htau_uniq, ?_⟩
  filter_upwards [htau_uniq, hW, hVcurr_eq] with ω hω1 hω2 hω3
  rw [hω2, hω3, hω1]

/-- Full-scheme existence, `ℱ_j`-adaptedness, and `μ`-a.e. uniqueness for `(S1)`. -/
theorem existsUnique_isS1Sol {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ)
    {a b : ℝ} (hab : a < b) {n d : ℕ} (hn : 0 < n)
    {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) (hLh : L * gridStep a b n < 1) :
    ∃ vTau V : ℕ → Ω → EuclideanSpace ℝ (Fin d),
      IsS1Sol μ τ a b n d η f vTau V ∧
      (∀ j ≤ n, @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ (vTau j)) ∧
      (∀ j ≤ n, @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ (V j)) ∧
      (∀ vTau' V' : ℕ → Ω → EuclideanSpace ℝ (Fin d), IsS1Sol μ τ a b n d η f vTau' V' →
        (∀ j, 1 ≤ j → j ≤ n → vTau' j =ᵐ[μ] vTau j) ∧ (∀ j ≤ n, V' j =ᵐ[μ] V j)) := by
  have ⟨_, hf_cont, _, _, hf_lip⟩ := (inClassF_iff a b d K L ϱ η f).mp hF
  have hτlaw := ((isUniformIID_iff μ τ).mp hτ).2.1
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    Nat.rec (fun _ ↦ η) fun k prev ω ↦
      prev ω + gridStep a b n • f (Set.projIcc a b hab.le (randGridPoint a b n τ (k + 1) ω) : ℝ)
        (s1PointwiseSol hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
          (randGridPoint a b n τ (k + 1) ω) (τ (k + 1) ω) (prev ω))
  let vTau : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun j ↦ match j with
    | 0 => fun _ ↦ η
    | k + 1 => fun ω ↦ s1PointwiseSol hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
        (randGridPoint a b n τ (k + 1) ω) (τ (k + 1) ω) (V k ω)
  have hVm : ∀ j, @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ (V j) := by
    intro j
    induction j with
    | zero =>
      exact @measurable_const (EuclideanSpace ℝ (Fin d)) Ω _
        (completedGenFiltration τ μ hτ.measurable 0) η
    | succ k ih =>
      have htau_m := measurable_s1PointwiseSol hτ hab hL hLh hf_cont hf_lip (Nat.succ_pos k) ih
      exact @measurable_s1Update Ω (completedGenFiltration τ μ hτ.measurable (k + 1)) a b
        (gridStep a b n) hab.le d f hf_cont (randGridPoint a b n τ (k + 1))
        (measurable_randGridPoint_completedGenFiltration μ τ hτ.measurable a b n (Nat.succ_pos k))
        (V k) (vTau (k + 1))
        (ih.mono ((completedGenFiltration τ μ hτ.measurable).mono (Nat.le_succ k)) le_rfl) htau_m
  have htaum : ∀ j, @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ (vTau j) := by
    intro j
    cases j with
    | zero =>
      exact @measurable_const (EuclideanSpace ℝ (Fin d)) Ω _
        (completedGenFiltration τ μ hτ.measurable 0) η
    | succ k =>
      exact measurable_s1PointwiseSol hτ hab hL hLh hf_cont hf_lip (Nat.succ_pos k) (hVm k)
  have hVeq : ∀ j, 1 ≤ j → j ≤ n →
      (∀ᵐ ω ∂μ, vTau j ω = V (j - 1) ω + (τ j ω * gridStep a b n) •
        f (randGridPoint a b n τ j ω) (vTau j ω)) ∧
      (∀ᵐ ω ∂μ, V j ω = V (j - 1) ω + gridStep a b n •
        f (randGridPoint a b n τ j ω) (vTau j ω)) := by
    intro j hj1 hj
    cases j with
    | zero => omega
    | succ k =>
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_mem_Icc_of_hasLaw_uniform (hτlaw (k + 1) (Nat.succ_pos k))] with ω hτω
        exact s1PointwiseSol_eq hab.le (gridStep_nonneg hab.le n) hL hLh hf_lip
          (randGridPoint_mem_Icc hab.le hn (Nat.succ_pos k) hj hτω) hτω (V k ω)
      · filter_upwards [ae_mem_Icc_of_hasLaw_uniform (hτlaw (k + 1) (Nat.succ_pos k))] with ω hτω
        have hθω := randGridPoint_mem_Icc hab.le hn (Nat.succ_pos k) hj hτω
        change V k ω + gridStep a b n • f _ _ = _
        simp only [Nat.add_sub_cancel, Set.projIcc_of_mem hab.le hθω]
        rfl
  refine ⟨vTau, V, (isS1Sol_iff μ τ a b n d η f vTau V).mpr ⟨rfl, hVeq⟩,
    fun j _ ↦ htaum j, fun j _ ↦ hVm j, fun vTau' V' hS1 ↦ ?_⟩
  have ⟨hS1_0, hS1_step⟩ := (isS1Sol_iff μ τ a b n d η f vTau' V').mp hS1
  have hV_uniq : ∀ j ≤ n, V' j =ᵐ[μ] V j := by
    intro j hj
    induction j with
    | zero => rw [hS1_0]; rfl
    | succ j ih =>
      have hprev : V' j =ᵐ[μ] V j := ih (Nat.le_of_succ_le hj)
      have htau1 : ∀ᵐ ω ∂μ, vTau' (j + 1) ω = V j ω + (τ (j + 1) ω * gridStep a b n) •
          f (randGridPoint a b n τ (j + 1) ω) (vTau' (j + 1) ω) := by
        filter_upwards [hprev, (hS1_step (j + 1) (Nat.succ_pos j) hj).1] with ω hω hstep
        simpa only [Nat.add_sub_cancel, hω] using hstep
      have htau2 : ∀ᵐ ω ∂μ, vTau (j + 1) ω = V j ω + (τ (j + 1) ω * gridStep a b n) •
          f (randGridPoint a b n τ (j + 1) ω) (vTau (j + 1) ω) := by
        simpa only [Nat.add_sub_cancel] using (hVeq (j + 1) (Nat.succ_pos j) hj).1
      have htau_eq := s1Step_ae_unique hab hn (Nat.succ_pos j) hj hL hLh hf_lip
        (hτlaw (j + 1) (Nat.succ_pos j)) htau1 htau2
      filter_upwards [hprev, htau_eq, (hS1_step (j + 1) (Nat.succ_pos j) hj).2,
        (hVeq (j + 1) (Nat.succ_pos j) hj).2] with ω hωp hωt hω1 hω2
      simp only [Nat.add_sub_cancel] at hω1 hω2
      rw [hω1, hω2, hωp, hωt]
  refine ⟨fun j hj1 hjn ↦ ?_, hV_uniq⟩
  have hprev := hV_uniq (j - 1) (Nat.le_trans (Nat.sub_le j 1) hjn)
  have htau1 : ∀ᵐ ω ∂μ, vTau' j ω = V (j - 1) ω + (τ j ω * gridStep a b n) •
      f (randGridPoint a b n τ j ω) (vTau' j ω) := by
    filter_upwards [hprev, (hS1_step j hj1 hjn).1] with ω hω hstep
    simpa only [hω] using hstep
  exact s1Step_ae_unique hab hn hj1 hjn hL hLh hf_lip
    (hτlaw j hj1) htau1 (hVeq j hj1 hjn).1

/-- Any solution `(vTau', V')` to `(S1)` is automatically `ℱ_j`-adapted on `{1, …, n}`
and `{0, …, n}` respectively. -/
lemma isS1Sol_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ)
    {a b : ℝ} (hab : a < b) {n d : ℕ} (hn : 0 < n)
    {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) (hLh : L * gridStep a b n < 1)
    {vTau' V' : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hS1 : IsS1Sol μ τ a b n d η f vTau' V') :
    (∀ j, 1 ≤ j → j ≤ n → @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _
      (vTau' j)) ∧
    (∀ j ≤ n, @Measurable Ω _ (completedGenFiltration τ μ hτ.measurable j) _ (V' j)) := by
  obtain ⟨vTau, V, _, htaum, hVm, huniq⟩ := existsUnique_isS1Sol hτ hab hn hL hF hLh
  obtain ⟨htau_ae, hV_ae⟩ := huniq vTau' V' hS1
  refine ⟨fun j hj1 hjn ↦ ?_, fun j hj ↦ ?_⟩
  · exact measurable_of_ae_eq_completedGenFiltration hτ.measurable
      (htaum j hjn) (htau_ae j hj1 hjn)
  · exact measurable_of_ae_eq_completedGenFiltration hτ.measurable (hVm j hj) (hV_ae j hj)

end S1Existence

section DeterministicExistence

private lemma half_mem_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

private lemma midpoint_mem_Icc {a b : ℝ} (hab : a < b) {n j : ℕ} (hn : 0 < n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    gridPoint a b n (j - 1) + gridStep a b n / 2 ∈ Set.Icc a b := by
  have h := randGridPoint_mem_Icc (τ := fun _ _ ↦ (1 / 2 : ℝ)) (ω := ())
    hab.le hn hj1 hjn half_mem_Icc
  simpa only [randGridPoint_def, mul_one_div] using h

/-- Existence and uniqueness of the deterministic implicit scheme `(det S2)` when `L * h < 1`. -/
theorem existsUnique_isDetS2Sol {a b : ℝ} (hab : a < b) {n d : ℕ} (hn : 0 < n)
    {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) (hLh : L * gridStep a b n < 1) :
    ∃ V : ℕ → EuclideanSpace ℝ (Fin d),
      IsDetS2Sol a b n d η f V ∧
      ∀ V' : ℕ → EuclideanSpace ℝ (Fin d), IsDetS2Sol a b n d η f V' →
        ∀ j ≤ n, V' j = V j := by
  have ⟨_, _, _, _, hf_lip⟩ := (inClassF_iff a b d K L ϱ η f).mp hF
  have hh : 0 ≤ gridStep a b n := gridStep_nonneg hab.le n
  let V : ℕ → EuclideanSpace ℝ (Fin d) :=
    Nat.rec η fun k prev ↦ s2PointwiseSol hab.le hh hL hLh hf_lip
      (gridPoint a b n k + gridStep a b n / 2) (1 / 2 : ℝ) prev
  have hVeq : ∀ j, 1 ≤ j → j ≤ n → V j = V (j - 1) + gridStep a b n •
      f (gridPoint a b n (j - 1) + gridStep a b n / 2)
        ((1 / 2 : ℝ) • V (j - 1) + (1 / 2 : ℝ) • V j) := by
    intro j hj1 hj
    cases j with
    | zero => omega
    | succ k =>
      have hθ := midpoint_mem_Icc hab hn (Nat.succ_pos k) hj
      simp only [Nat.succ_sub_one] at hθ ⊢
      have heq := s2PointwiseSol_eq hab.le hh hL hLh hf_lip hθ half_mem_Icc (V k)
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      simpa only [hhalf] using heq
  refine ⟨V, (isDetS2Sol_iff a b n d η f V).mpr ⟨rfl, hVeq⟩, fun V' hV' j hj ↦ ?_⟩
  have ⟨hV'0, hV'eq⟩ := (isDetS2Sol_iff a b n d η f V').mp hV'
  induction j with
  | zero => rw [hV'0]; rfl
  | succ j ih =>
    have hprev : V' j = V j := ih (Nat.le_of_succ_le hj)
    have h1 := hV'eq (j + 1) (Nat.succ_pos j) hj
    have h2 := hVeq (j + 1) (Nat.succ_pos j) hj
    have hθ := midpoint_mem_Icc hab hn (Nat.succ_pos j) hj
    simp only [Nat.succ_sub_one, hprev] at h1 h2 hθ
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    exact s2Step_unique_pt hab.le hh hL hLh hf_lip hθ half_mem_Icc
      (by simpa only [hhalf] using h1) (by simpa only [hhalf] using h2)

/-- Existence and uniqueness of the deterministic semi-implicit scheme `(det S1)` when
`L * h < 1`. -/
theorem existsUnique_isDetS1Sol {a b : ℝ} (hab : a < b) {n d : ℕ} (hn : 0 < n)
    {K L ϱ : ℝ} (hL : 0 ≤ L)
    {η : EuclideanSpace ℝ (Fin d)} {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : InClassF a b d K L ϱ η f) (hLh : L * gridStep a b n < 1) :
    ∃ vHalf V : ℕ → EuclideanSpace ℝ (Fin d),
      IsDetS1Sol a b n d η f vHalf V ∧
      ∀ vHalf' V' : ℕ → EuclideanSpace ℝ (Fin d), IsDetS1Sol a b n d η f vHalf' V' →
        (∀ j, 1 ≤ j → j ≤ n → vHalf' j = vHalf j) ∧ (∀ j ≤ n, V' j = V j) := by
  have ⟨_, _, _, _, hf_lip⟩ := (inClassF_iff a b d K L ϱ η f).mp hF
  have hh : 0 ≤ gridStep a b n := gridStep_nonneg hab.le n
  let V : ℕ → EuclideanSpace ℝ (Fin d) := Nat.rec η fun k prev ↦
    prev + gridStep a b n • f (gridPoint a b n k + gridStep a b n / 2)
      (s1PointwiseSol hab.le hh hL hLh hf_lip
        (gridPoint a b n k + gridStep a b n / 2) (1 / 2 : ℝ) prev)
  let vHalf : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ match j with
    | 0 => η
    | k + 1 => s1PointwiseSol hab.le hh hL hLh hf_lip
        (gridPoint a b n k + gridStep a b n / 2) (1 / 2 : ℝ) (V k)
  have hVeq : ∀ j, 1 ≤ j → j ≤ n →
      vHalf j = V (j - 1) + ((1 / 2 : ℝ) * gridStep a b n) •
        f (gridPoint a b n (j - 1) + gridStep a b n / 2) (vHalf j) ∧
      V j = V (j - 1) + gridStep a b n •
        f (gridPoint a b n (j - 1) + gridStep a b n / 2) (vHalf j) := by
    intro j hj1 hj
    cases j with
    | zero => omega
    | succ k =>
      have hθ := midpoint_mem_Icc hab hn (Nat.succ_pos k) hj
      simp only [Nat.succ_sub_one] at hθ ⊢
      exact ⟨s1PointwiseSol_eq hab.le hh hL hLh hf_lip hθ half_mem_Icc (V k), rfl⟩
  refine ⟨vHalf, V, (isDetS1Sol_iff a b n d η f vHalf V).mpr ⟨rfl, hVeq⟩,
    fun vHalf' V' hS1 ↦ ?_⟩
  have ⟨hS1_0, hS1_step⟩ := (isDetS1Sol_iff a b n d η f vHalf' V').mp hS1
  have hV_uniq : ∀ j ≤ n, V' j = V j := by
    intro j hj
    induction j with
    | zero => rw [hS1_0]; rfl
    | succ j ih =>
      have hprev : V' j = V j := ih (Nat.le_of_succ_le hj)
      have h1 := hS1_step (j + 1) (Nat.succ_pos j) hj
      have h2 := hVeq (j + 1) (Nat.succ_pos j) hj
      have hθ := midpoint_mem_Icc hab hn (Nat.succ_pos j) hj
      simp only [Nat.succ_sub_one, hprev] at h1 h2 hθ
      have hhalf_eq := s1Step_unique_pt hab.le hh hL hLh hf_lip hθ half_mem_Icc h1.1 h2.1
      rw [h1.2, h2.2, hhalf_eq]
  refine ⟨fun j hj1 hjn ↦ ?_, hV_uniq⟩
  have hprev := hV_uniq (j - 1) (Nat.le_trans (Nat.sub_le j 1) hjn)
  have h1 := (hS1_step j hj1 hjn).1
  have h2 := (hVeq j hj1 hjn).1
  rw [hprev] at h1
  exact s1Step_unique_pt hab.le hh hL hLh hf_lip
    (midpoint_mem_Icc hab hn hj1 hjn) half_mem_Icc h1 h2

end DeterministicExistence

end Papers.arxiv_2404_19059
