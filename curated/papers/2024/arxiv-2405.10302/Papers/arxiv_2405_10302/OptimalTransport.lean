module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawei Ge, Debarghya Mukherjee, Jianqing
   Fan, "Optimal Aggregation of Prediction Intervals under Unsupervised Domain Shift",
   arXiv:2405.10302 (v1), https://arxiv.org/abs/2405.10302. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10302.Defs
public import Papers.arxiv_2405_10302.RademacherAntitone
public import Papers.arxiv_2405_10302.ShrinkageAndChernoff

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Measure Transport Domain Shift: Width, Shrinkage, and Coverage Guarantees

Formalization of Section 3 (`OT_2.tex`) and its appendix proofs (`Appendix.tex:321-565`) from
Ge, Mukherjee, and Fan (`arXiv:2405.10302v1`), *Optimal Aggregation of Prediction Intervals under
Unsupervised Domain Shift*:

- Model aggregation LP equivalence for Algorithm 2 Step 1 (`OT_2.tex:52-60`).
- Non-uniqueness and non-optimality of measure-preserving transport maps (`OT_2.tex:128-131`,
  Remark `rem:OT_map`).
- Direct axiom-free proof of the Fan–Ge–Mukherjee (2023) Theorem 3.5 source width bound and
  Theorem `thm:width_OT` (`OT_2.tex:72-84`, `Appendix.tex:321-377`), plus its split-sample form.
- Lemma `lem:lambda_less_1` (`OT_2.tex:92-104`, `Appendix.tex:383-423`): high-probability bound on
  $p_{n_S}$, conditional Binomial Chernoff bounds on $\hat{\lambda}(\alpha) > 1$ (universal and
  moderate-deviation paper form), and joint two-sample bound.
- Theorem `thm:OT_alpha` (`OT_2.tex:111-125`, `Appendix.tex:499-565`): empirical-process $T_1$
  calibration bound, conditional-CDF Lipschitz $T_2$ transport perturbation bound, and conditional
  and joint $1 - c n_S^{-10}$ target-coverage guarantees.

## Main declarations

- `Papers.«arxiv-2405.10302».isAlg2Step1Minimizer_modelAggClass_iff`
- `Papers.«arxiv-2405.10302».rem_OT_map_nonunique`
- `Papers.«arxiv-2405.10302».transportMinWidth_eq_source_sInf`,
  `Papers.«arxiv-2405.10302».fan2023_step1_width_bound`,
  `Papers.«arxiv-2405.10302».thm_width_OT`, `Papers.«arxiv-2405.10302».thm_width_OT_split`
- `Papers.«arxiv-2405.10302».lem_lambda_less_1_tail_bound`,
  `Papers.«arxiv-2405.10302».lem_lambda_less_1_tail_bound_paper_form`,
  `Papers.«arxiv-2405.10302».alg2ShrinkageLevel_gt_one_imp`,
  `Papers.«arxiv-2405.10302».lem_lambda_less_1_cond_prob_universal`,
  `Papers.«arxiv-2405.10302».lem_lambda_less_1_cond_prob_paper`,
  `Papers.«arxiv-2405.10302».lem_lambda_less_1_joint`
- `Papers.«arxiv-2405.10302».thm_OT_alpha_T1_bound`,
  `Papers.«arxiv-2405.10302».thm_OT_alpha_T2_bound`,
  `Papers.«arxiv-2405.10302».thm_OT_alpha_cond`,
  `Papers.«arxiv-2405.10302».thm_OT_alpha_cond_of_small_tail`,
  `Papers.«arxiv-2405.10302».thm_OT_alpha_joint`

Lemma 2 (`lem_lambda_less_1_cond_prob_paper`, `lem_lambda_less_1_cond_prob_universal`)
distinguishes the moderate-deviation regime `p < α ≤ 2p` for the `6p` Chernoff denominator from
the universal Bernstein-type bound, and Theorem 4 (`thm_OT_alpha_cond`, `thm_OT_alpha_joint`)
uses `HasCondSqLipschitzCDF` on $Y^2 \mid X$ together with the empirical sandwich
$\alpha \le \hat{G}(\hat{\lambda}) \le \alpha + 1/m$; see `README.md ## Formalization Notes`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_10302

public section

/-! ### 1. Model Aggregation LP Remark and Transport Non-Uniqueness -/

section Remarks

/-- Model aggregation LP reformulation (`OT_2.tex:52-60`): Step 1 optimization of Algorithm 2 over
the nonnegative linear combination class `modelAggClass cand` is equivalent to minimizing the
linear objective over nonnegative weights subject to the linear feasibility constraints. -/
theorem isAlg2Step1Minimizer_modelAggClass_iff {β κ : Type*} [Fintype κ] {K : ℕ}
    (m₀ : β → ℝ) (cand : Fin K → β → ℝ) (dS1 : κ → β × ℝ) (f : β → ℝ) :
    IsAlg2Step1Minimizer m₀ (modelAggClass cand) dS1 f ↔
      ∃ c : Fin K → ℝ, (∀ j, 0 ≤ c j) ∧ f = (fun x ↦ ∑ j : Fin K, c j * cand j x) ∧
        (∀ i, resSq m₀ (dS1 i) ≤ ∑ j : Fin K, c j * cand j (dS1 i).1) ∧
        ∀ c' : Fin K → ℝ, (∀ j, 0 ≤ c' j) →
          (∀ i, resSq m₀ (dS1 i) ≤ ∑ j : Fin K, c' j * cand j (dS1 i).1) →
          empiricalExpectation dS1 (fun z ↦ ∑ j : Fin K, c j * cand j z.1) ≤
            empiricalExpectation dS1 (fun z ↦ ∑ j : Fin K, c' j * cand j z.1) := by
  rw [isAlg2Step1Minimizer_def, modelAggClass_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨c, hc_nn, rfl⟩, hfeas, hmin⟩
    exact ⟨c, hc_nn, rfl, hfeas, fun c' hc'_nn hfeas' ↦
      hmin (fun x ↦ ∑ j : Fin K, c' j * cand j x) ⟨c', hc'_nn, rfl⟩ hfeas'⟩
  · rintro ⟨c, hc_nn, rfl, hfeas, hmin⟩
    refine ⟨⟨c, hc_nn, rfl⟩, hfeas, fun g hg hfeas_g ↦ ?_⟩
    rcases hg with ⟨c', hc'_nn, rfl⟩; exact hmin c' hc'_nn hfeas_g

/-- Remark on measure-preserving transformations (`OT_2.tex:128-131`): `IsTransportShift` does not
require the transport map to be unique or $L^2$-optimal. On the unit interval with equal source
and target marginals `volume.restrict (Icc 0 1)` and degenerate response law `Measure.dirac 0`,
both `id` and `x ↦ 1 - x` satisfy `IsTransportShift`, while `x ↦ 1 - x` has strictly positive
$L^2$ transport cost whereas `id` has zero cost. -/
theorem rem_OT_map_nonunique :
    ∃ (P_S P_T : Measure (ℝ × ℝ)) (T₁ T₂ : ℝ → ℝ),
      IsTransportShift P_S P_T T₁ ∧ IsTransportShift P_S P_T T₂ ∧ T₁ ≠ T₂ ∧
        ∫ x, (T₁ x - x) ^ 2 ∂(P_T.map Prod.fst) <
          ∫ x, (T₂ x - x) ^ 2 ∂(P_T.map Prod.fst) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let ν : Measure ℝ := Measure.dirac (0 : ℝ)
  let P : Measure (ℝ × ℝ) := μ.prod ν
  let T₁ : ℝ → ℝ := id
  let T₂ : ℝ → ℝ := fun x ↦ 1 - x
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hPfst : P.map Prod.fst = μ := by simp [P, ν]
  have hP_comp : P = (P.map Prod.fst) ⊗ₘ (Kernel.const ℝ ν) := by
    rw [hPfst, Measure.compProd_const]
  have hcomap : ∀ (T : ℝ → ℝ) (hT : Measurable T),
      (Kernel.const ℝ ν).comap T hT = Kernel.const ℝ ν := fun T hT ↦
    Kernel.ext fun x ↦ by rw [Kernel.comap_apply]; rfl
  have hT₂_meas : Measurable T₂ := measurable_const.sub measurable_id
  have hT₂_map : μ.map T₂ = μ := by
    have hmp := ((volume : Measure ℝ).measurePreserving_sub_left (1 : ℝ)).restrict_preimage
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    have hpre : T₂ ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
      ext x; simp only [mem_preimage, mem_Icc, T₂]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre] at hmp; exact hmp.map_eq
  have hT₁_shift : IsTransportShift P P T₁ := by
    rw [isTransportShift_def]
    refine ⟨hP_prob, hP_prob, measurable_id, Kernel.const ℝ ν, inferInstance,
      by rw [Measure.map_id], hP_comp, ?_⟩
    rw [hcomap T₁ measurable_id]; exact hP_comp
  have hT₂_shift : IsTransportShift P P T₂ := by
    rw [isTransportShift_def]
    refine ⟨hP_prob, hP_prob, hT₂_meas, Kernel.const ℝ ν, inferInstance,
      by rw [hPfst, hT₂_map], hP_comp, ?_⟩
    rw [hcomap T₂ hT₂_meas]; exact hP_comp
  have hne : T₁ ≠ T₂ := fun h ↦ by have h0 := congrFun h 0; norm_num [T₁, T₂] at h0
  have hint₁ : ∫ x, (T₁ x - x) ^ 2 ∂(P.map Prod.fst) = 0 := by simp [T₁]
  have hint₂ : 0 < ∫ x, (T₂ x - x) ^ 2 ∂(P.map Prod.fst) := by
    rw [hPfst]
    have hcont : Continuous (fun x : ℝ ↦ (T₂ x - x) ^ 2) :=
      ((continuous_const.sub continuous_id).sub continuous_id).pow 2
    have hlow : ∀ x ∈ Icc (0 : ℝ) (1 / 4), (1 / 4 : ℝ) ≤ (T₂ x - x) ^ 2 := fun x hx ↦ by
      dsimp only [T₂]; have : (1 / 2 : ℝ) ≤ 1 - x - x := by linarith [hx.2]
      nlinarith
    have hsub : Icc (0 : ℝ) (1 / 4) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by norm_num)
    have hint_g : IntegrableOn (fun x : ℝ ↦ (T₂ x - x) ^ 2) (Icc (0 : ℝ) 1) volume :=
      hcont.integrableOn_Icc
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Icc (0 : ℝ) (1 / 4)) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
    have hset_ge : (1 / 16 : ℝ) ≤ ∫ x in Icc (0 : ℝ) (1 / 4), (T₂ x - x) ^ 2 ∂volume := by
      calc (1 / 16 : ℝ) = ∫ _ in Icc (0 : ℝ) (1 / 4), (1 / 4 : ℝ) ∂volume := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by norm_num)]; norm_num
        _ ≤ ∫ x in Icc (0 : ℝ) (1 / 4), (T₂ x - x) ^ 2 ∂volume :=
            setIntegral_mono_on hconst (hint_g.mono_set hsub) measurableSet_Icc hlow
    linarith [setIntegral_mono_set hint_g (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset]
  exact ⟨P, P, T₁, T₂, hT₁_shift, hT₂_shift, hne, hint₁.symm ▸ hint₂⟩

end Remarks

/-! ### 2. Width Bound under Measure Transport (`thm:width_OT`) -/

section WidthOT

private lemma hasCountablePointwiseDense_diff {α : Type*} {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) :
    HasCountablePointwiseDense {g : α → ℝ | ∃ f₁ ∈ ℱ, ∃ f₂ ∈ ℱ, g = fun x ↦ f₁ x - f₂ x} := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  refine ⟨(fun p : (α → ℝ) × (α → ℝ) ↦ fun x ↦ p.1 x - p.2 x) '' (ℱ₀ ×ˢ ℱ₀), ?_,
    (hcnt.prod hcnt).image _, ?_⟩
  · rintro _ ⟨⟨f₁, f₂⟩, ⟨hf₁, hf₂⟩, rfl⟩; exact ⟨f₁, hsub hf₁, f₂, hsub hf₂, rfl⟩
  · rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    obtain ⟨u₁, hu₁, hlim₁⟩ := hlim f₁ hf₁; obtain ⟨u₂, hu₂, hlim₂⟩ := hlim f₂ hf₂
    exact ⟨fun k x ↦ u₁ k x - u₂ k x, fun k ↦ ⟨(u₁ k, u₂ k), ⟨hu₁ k, hu₂ k⟩, rfl⟩,
      fun x ↦ (hlim₁ x).sub (hlim₂ x)⟩

private lemma empiricalRademacherComplexity_diff_eq_two_mul {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ C) (x : κ → α) :
    empiricalRademacherComplexity
        {g : α → ℝ | ∃ f₁ ∈ ℱ, ∃ f₂ ∈ ℱ, g = fun a ↦ f₁ a - f₂ a} x =
      2 * empiricalRademacherComplexity ℱ x := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have : Nonempty κ := hκ
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let 𝒢 : Set (α → ℝ) := {g : α → ℝ | ∃ f₁ ∈ ℱ, ∃ f₂ ∈ ℱ, g = fun a ↦ f₁ a - f₂ a}
  let q : (κ → ℤˣ) → (α → ℝ) → ℝ := fun ε f ↦
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)
  have hrad_le : ∀ (ε : κ → ℤˣ) (f : α → ℝ), f ∈ ℱ → |q ε f| ≤ C := fun ε f hf ↦ by
    dsimp only [q]; rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * |∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)|
        ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, |((ε i : ℤ) : ℝ) * f (x i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _i : κ, C := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hpos.le)
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hbdd f hf (x i)]
      _ = C := by simp [hpos.ne']
  have hbd_f : ∀ ε : κ → ℤˣ, BddAbove (q ε '' ℱ) := fun ε ↦
    ⟨C, fun _ ⟨f, hf, h⟩ ↦ h ▸ (le_abs_self _).trans (hrad_le ε f hf)⟩
  have hsplit : ∀ (ε : κ → ℤˣ) (f₁ f₂ : α → ℝ),
      q ε (fun a ↦ f₁ a - f₂ a) = q ε f₁ + q (-ε) f₂ := fun ε f₁ f₂ ↦ by
    dsimp only [q]
    simp only [Pi.neg_apply, Units.val_neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
      mul_sub, Finset.sum_sub_distrib]; ring
  have hsup_eq : ∀ ε : κ → ℤˣ,
      sSup (q ε '' 𝒢) = sSup (q ε '' ℱ) + sSup (q (-ε) '' ℱ) := fun ε ↦ by
    have h𝒢_ne : 𝒢.Nonempty := ⟨fun a ↦ f₀ a - f₀ a, f₀, hf₀, f₀, hf₀, rfl⟩
    have hbd_g : BddAbove (q ε '' 𝒢) := by
      refine ⟨C + C, ?_⟩; rintro _ ⟨_, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, rfl⟩; rw [hsplit]
      exact add_le_add ((le_abs_self _).trans (hrad_le ε f₁ hf₁))
        ((le_abs_self _).trans (hrad_le (-ε) f₂ hf₂))
    refine le_antisymm (csSup_le (h𝒢_ne.image _) ?_) (le_of_forall_pos_le_add fun η hη ↦ ?_)
    · rintro _ ⟨_, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, rfl⟩; rw [hsplit]
      exact add_le_add (le_csSup (hbd_f ε) (mem_image_of_mem _ hf₁))
        (le_csSup (hbd_f (-ε)) (mem_image_of_mem _ hf₂))
    · have hℱ_ne : ℱ.Nonempty := ⟨f₀, hf₀⟩
      obtain ⟨_, ⟨f₁, hf₁, rfl⟩, h₁⟩ :=
        exists_lt_of_lt_csSup (hℱ_ne.image (q ε)) (sub_lt_self _ (half_pos hη))
      obtain ⟨_, ⟨f₂, hf₂, rfl⟩, h₂⟩ :=
        exists_lt_of_lt_csSup (hℱ_ne.image (q (-ε))) (sub_lt_self _ (half_pos hη))
      have hle := le_csSup hbd_g (mem_image_of_mem (q ε) ⟨f₁, hf₁, f₂, hf₂, rfl⟩)
      rw [hsplit] at hle; linarith
  let _ := Classical.decEq κ
  change (𝔼 ε : κ → ℤˣ, sSup (q ε '' 𝒢)) = 2 * 𝔼 ε : κ → ℤˣ, sSup (q ε '' ℱ)
  simp_rw [hsup_eq, Finset.expect_add_distrib]
  have hsym : (𝔼 ε : κ → ℤˣ, sSup (q (-ε) '' ℱ)) = 𝔼 ε : κ → ℤˣ, sSup (q ε '' ℱ) :=
    Fintype.expect_equiv (Equiv.neg (κ → ℤˣ)) _ _ fun _ ↦ rfl
  rw [hsym, two_mul]

private lemma populationRademacherComplexity_diff_eq_two_mul {α : Type*} [MeasurableSpace α]
    (P : Measure α) (m : ℕ) {ℱ : Set (α → ℝ)} {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ C) :
    populationRademacherComplexity (Fin m) P
        {g : α → ℝ | ∃ f₁ ∈ ℱ, ∃ f₂ ∈ ℱ, g = fun a ↦ f₁ a - f₂ a} =
      2 * populationRademacherComplexity (Fin m) P ℱ := by
  simp_rw [populationRademacherComplexity_def,
    empiricalRademacherComplexity_diff_eq_two_mul hbdd, integral_const_mul]

/-- Equivalence between `transportMinWidth` on target `P_T` via `T₀` and the minimal source
integral over `P_S`-integrable functions in `ℱ` covering `Y^2` almost surely on `P_S`. -/
theorem transportMinWidth_eq_source_sInf {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P_S : Measure (β × ℝ)} {P_T : Measure (α × ℝ)} {T₀ : α → β}
    (hshift : IsTransportShift P_S P_T T₀) {ℱ : Set (β → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f) :
    transportMinWidth P_T T₀ ℱ =
      sInf ((fun f : β → ℝ ↦ ∫ z, f z.1 ∂P_S) ''
        {f ∈ ℱ | Integrable (fun z ↦ f z.1) P_S ∧ ∀ᵐ z ∂P_S, z.2 ^ 2 ≤ f z.1}) := by
  have hmap := hshift.map_transport_prod_eq
  have hm_tr : Measurable (fun z : α × ℝ ↦ (T₀ z.1, z.2)) :=
    (hshift.measurable_transport.comp measurable_fst).prodMk measurable_snd
  rw [transportMinWidth_def]; congr 1; ext r; constructor
  · rintro ⟨f, ⟨hf, hint_T, hcov⟩, rfl⟩
    have hE : MeasurableSet {z : β × ℝ | z.2 ^ 2 ≤ f z.1} :=
      measurableSet_le (measurable_snd.pow_const 2) ((hmeas f hf).comp measurable_fst)
    have hint_S : Integrable (fun z : β × ℝ ↦ f z.1) P_S := by
      rw [← hmap]
      exact (integrable_map_measure
        ((hmeas f hf).comp measurable_fst).aestronglyMeasurable hm_tr.aemeasurable).mpr hint_T
    exact ⟨f, ⟨hf, hint_S,
      (hshift.ae_comp_transport_iff (p := fun z : β × ℝ ↦ z.2 ^ 2 ≤ f z.1) hE).mp hcov⟩,
      (hshift.integral_comp_transport
        ((hmeas f hf).comp measurable_fst).aestronglyMeasurable).symm⟩
  · rintro ⟨f, ⟨hf, hint_S, hcov_S⟩, rfl⟩
    have hE : MeasurableSet {z : β × ℝ | z.2 ^ 2 ≤ f z.1} :=
      measurableSet_le (measurable_snd.pow_const 2) ((hmeas f hf).comp measurable_fst)
    have hint_T : Integrable (fun z : α × ℝ ↦ f (T₀ z.1)) P_T := by
      change Integrable (fun z : α × ℝ ↦ (fun w : β × ℝ ↦ f w.1) (T₀ z.1, z.2)) P_T
      exact (integrable_map_measure
        ((hmeas f hf).comp measurable_fst).aestronglyMeasurable hm_tr.aemeasurable).mp
        (hmap ▸ hint_S)
    exact ⟨f, ⟨hf, hint_T,
      (hshift.ae_comp_transport_iff (p := fun z : β × ℝ ↦ z.2 ^ 2 ≤ f z.1) hE).mpr hcov_S⟩,
      hshift.integral_comp_transport ((hmeas f hf).comp measurable_fst).aestronglyMeasurable⟩

/-- Direct proof of the Fan–Ge–Mukherjee (2023) Theorem 3.5 width guarantee on the source domain
under standard Lean axioms: with probability at least $1 - e^{-t}$ over $n$ i.i.d. labeled source
samples, every Step 1 minimizer $\hat{f}$ satisfies
$\mathbb{E}_S[\hat{f}(X)] \le \Delta_S + 4 \mathcal{R}_n(\mathcal{F}) +
4 B_{\mathcal{F}} \sqrt{t / (2 n)}$. -/
theorem fan2023_step1_width_bound {β : Type*} [MeasurableSpace β] {P_S : Measure (β × ℝ)}
    [IsProbabilityMeasure P_S] {n : ℕ} (hn : 0 < n) {ℱ : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B_ℱ : ℝ} (hB : 0 ≤ B_ℱ) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ)
    (hne : {f ∈ ℱ | ∀ᵐ z ∂P_S, z.2 ^ 2 ≤ f z.1}.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    let Δ_S := sInf ((fun f : β → ℝ ↦ ∫ z, f z.1 ∂P_S) ''
      {f ∈ ℱ | Integrable (fun z ↦ f z.1) P_S ∧ ∀ᵐ z ∂P_S, z.2 ^ 2 ≤ f z.1})
    1 - Real.exp (-t) ≤
      (Measure.pi fun _ : Fin n ↦ P_S).real
        {dS1 : Fin n → β × ℝ | ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
          ∫ z, fHat z.1 ∂P_S ≤ Δ_S + 4 * paperRademacher n (P_S.map Prod.fst) ℱ +
            4 * B_ℱ * √(t / (2 * (n : ℝ)))} := by
  intro Δ_S
  let Pn : Measure (Fin n → β × ℝ) := Measure.pi fun _ : Fin n ↦ P_S
  let S_cov : Set (β → ℝ) :=
    {f ∈ ℱ | Integrable (fun z ↦ f z.1) P_S ∧ ∀ᵐ z ∂P_S, z.2 ^ 2 ≤ f z.1}
  have hne_int : S_cov.Nonempty := by
    obtain ⟨f, hf, hcov⟩ := hne
    exact ⟨f, hf, Integrable.of_bound ((hmeas f hf).comp measurable_fst).aestronglyMeasurable B_ℱ
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd f hf z.1)), hcov⟩
  have hex_seq : ∀ k : ℕ, ∃ f ∈ S_cov, ∫ z, f z.1 ∂P_S < Δ_S + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne_int.image _)
      (lt_add_of_pos_right Δ_S (one_div_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)))
    exact ⟨f, hf, hlt⟩
  choose fk hfk_mem hfk_lt using hex_seq
  let 𝒢 : Set (β → ℝ) := {g : β → ℝ | ∃ f₁ ∈ ℱ, ∃ f₂ ∈ ℱ, g = fun x ↦ f₁ x - f₂ x}
  have hsep_G : HasCountablePointwiseDense 𝒢 := hasCountablePointwiseDense_diff hsep
  have hmeas_G : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩; exact (hmeas f₁ hf₁).sub (hmeas f₂ hf₂)
  have hbdd_G : ∀ g ∈ 𝒢, ∀ x, |g x| ≤ 2 * B_ℱ := by
    rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩ x
    linarith [abs_sub (f₁ x) (f₂ x), hbdd f₁ hf₁ x, hbdd f₂ hf₂ x]
  have hosc_G : ∀ g ∈ 𝒢, ∀ a b : β, |g a - g b| ≤ 4 * B_ℱ := fun g hg a b ↦ by
    linarith [abs_sub (g a) (g b), hbdd_G g hg a, hbdd_G g hg b]
  have : IsProbabilityMeasure (P_S.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hpac_X := measureReal_empiricalSupExcess_gt_two_mul_rad_add_le (P_S.map Prod.fst) hn
    hsep_G hmeas_G hbdd_G (by positivity : 0 ≤ 4 * B_ℱ) hosc_G ht
  rw [populationRademacherComplexity_diff_eq_two_mul (P_S.map Prod.fst) n hbdd] at hpac_X
  have hmp : MeasurePreserving (fun (dS1 : Fin n → β × ℝ) (i : Fin n) ↦ (dS1 i).1)
      Pn (Measure.pi fun _ : Fin n ↦ P_S.map Prod.fst) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i),
      Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable⟩
  let B_rad : Set (Fin n → β × ℝ) := {dS1 : Fin n → β × ℝ |
    4 * paperRademacher n (P_S.map Prod.fst) ℱ + 4 * B_ℱ * √(t / (2 * (n : ℝ))) <
      empiricalSupExcess (P_S.map Prod.fst) 𝒢 (fun i ↦ (dS1 i).1)}
  have hB_rad_le : Pn.real B_rad ≤ Real.exp (-t) := by
    have hpre : B_rad = (fun (dS1 : Fin n → β × ℝ) (i : Fin n) ↦ (dS1 i).1) ⁻¹'
        {x : Fin n → β |
          2 * (2 * populationRademacherComplexity (Fin n) (P_S.map Prod.fst) ℱ) +
            4 * B_ℱ * √(t / (2 * (n : ℝ))) < empiricalSupExcess (P_S.map Prod.fst) 𝒢 x} := by
      ext dS1; simp only [B_rad, mem_preimage, mem_ofPred_eq, paperRademacher_def]
      constructor <;> intro h <;> linarith
    obtain ⟨𝒢₀, hsub_G, hcnt_G, hlim_G⟩ := hsep_G
    have hmeas_exc : Measurable (empiricalSupExcess (P_S.map Prod.fst) 𝒢 : (Fin n → β) → ℝ) := by
      rw [show (empiricalSupExcess (P_S.map Prod.fst) 𝒢 : (Fin n → β) → ℝ) =
          empiricalSupExcess (P_S.map Prod.fst) 𝒢₀ from funext fun x ↦
        empiricalSupExcess_eq_of_pointwiseDense (P_S.map Prod.fst) hsub_G hmeas_G hbdd_G hlim_G x]
      exact measurable_empiricalSupExcess (P_S.map Prod.fst) hcnt_G
        fun g hg ↦ hmeas_G g (hsub_G hg)
    rw [hpre, measureReal_def,
      ← Measure.map_apply hmp.measurable (measurableSet_lt measurable_const hmeas_exc),
      hmp.map_eq, ← measureReal_def]
    exact hpac_X
  have hae_cov : ∀ᵐ dS1 ∂Pn, ∀ k : ℕ, ∀ i : Fin n, (dS1 i).2 ^ 2 ≤ fk k (dS1 i).1 := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro i
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ P_S) i).map_eq.symm ▸ (hfk_mem k).2.2)
  let N_cov : Set (Fin n → β × ℝ) :=
    {dS1 | ¬ ∀ k : ℕ, ∀ i : Fin n, (dS1 i).2 ^ 2 ≤ fk k (dS1 i).1}
  have hN_null : Pn N_cov = 0 := ae_iff.mp hae_cov
  let Good : Set (Fin n → β × ℝ) := {dS1 |
    ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
      ∫ z, fHat z.1 ∂P_S ≤ Δ_S + 4 * paperRademacher n (P_S.map Prod.fst) ℱ +
        4 * B_ℱ * √(t / (2 * (n : ℝ)))}
  have huniv : univ ⊆ Good ∪ (B_rad ∪ N_cov) := fun dS1 _ ↦ by
    by_cases h1 : dS1 ∈ B_rad
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : dS1 ∈ N_cov
      · exact Or.inr (Or.inr h2)
      · refine Or.inl fun fHat hfHat ↦ ?_
        rcases (isAlg2Step1Minimizer_def _ _ _ _).mp hfHat with ⟨hfHat_mem, _, hfHat_min⟩
        have hrad_le : empiricalSupExcess (P_S.map Prod.fst) 𝒢 (fun i ↦ (dS1 i).1) ≤
            4 * paperRademacher n (P_S.map Prod.fst) ℱ + 4 * B_ℱ * √(t / (2 * (n : ℝ))) :=
          not_lt.mp h1
        have hcov_all : ∀ k : ℕ, ∀ i : Fin n, (dS1 i).2 ^ 2 ≤ fk k (dS1 i).1 := not_not.mp h2
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        have hemp_le := hfHat_min (fk k) (hfk_mem k).1 fun i ↦ by simpa using hcov_all k i
        let g : β → ℝ := fun x ↦ fk k x - fHat x
        have hg_mem : g ∈ 𝒢 := ⟨fk k, (hfk_mem k).1, fHat, hfHat_mem, rfl⟩
        have hg_bdd : BddAbove ((fun h : β → ℝ ↦
            empiricalExpectation (fun i ↦ (dS1 i).1) h - ∫ x, h x ∂(P_S.map Prod.fst)) '' 𝒢) := by
          refine ⟨4 * B_ℱ, ?_⟩; rintro _ ⟨h, hh, rfl⟩
          have hint_h : Integrable h (P_S.map Prod.fst) :=
            Integrable.of_bound (hmeas_G h hh).aestronglyMeasurable (2 * B_ℱ)
              (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hbdd_G h hh x))
          have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
          exact (le_abs_self _).trans
            (abs_empiricalExpectation_sub_integral_le_of_osc (P_S.map Prod.fst) hint_h
              (hosc_G h hh) _)
        have hdiff_le_exc : empiricalExpectation (fun i ↦ (dS1 i).1) g -
            ∫ x, g x ∂(P_S.map Prod.fst) ≤
            empiricalSupExcess (P_S.map Prod.fst) 𝒢 (fun i ↦ (dS1 i).1) :=
          le_csSup hg_bdd (mem_image_of_mem _ hg_mem)
        have hint_g_eq : ∫ x, g x ∂(P_S.map Prod.fst) =
            (∫ z, fk k z.1 ∂P_S) - ∫ z, fHat z.1 ∂P_S := by
          rw [integral_map measurable_fst.aemeasurable (hmeas_G g hg_mem).aestronglyMeasurable]
          exact integral_sub (hfk_mem k).2.1
            (Integrable.of_bound ((hmeas _ hfHat_mem).comp measurable_fst).aestronglyMeasurable
              B_ℱ (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd _ hfHat_mem z.1)))
        have hemp_nn : 0 ≤ empiricalExpectation (fun i ↦ (dS1 i).1) g := by
          have : empiricalExpectation (fun i ↦ (dS1 i).1) g =
              empiricalExpectation dS1 (fun z ↦ fk k z.1) -
                empiricalExpectation dS1 (fun z ↦ fHat z.1) := by
            simp only [g, empiricalExpectation_def, Finset.sum_sub_distrib, mul_sub]
          linarith
        rw [hint_g_eq] at hdiff_le_exc
        linarith [hfk_lt k]
  have hbad_le : Pn.real (B_rad ∪ N_cov) ≤ Real.exp (-t) :=
    ((measureReal_union_le _ _).trans_eq (by simp [measureReal_def, hN_null])).trans hB_rad_le
  have h1 : 1 ≤ Pn.real Good + Pn.real (B_rad ∪ N_cov) :=
    (probReal_univ (μ := Pn)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

/-- Theorem `thm:width_OT` (`OT_2.tex:72-84`, `Appendix.tex:321-377`): under measure transport
`IsTransportShift P_S P_T T₀`, for a `B_ℱ`-bounded, `L_ℱ`-Lipschitz, pointwise-separable class
`ℱ`, with probability at least $1 - e^{-t}$ over $n_S$ i.i.d. labeled source samples, every
Step 1 minimizer $\hat{f}$ satisfies
$\mathbb{E}_T[\hat{f}(\hat{T}_0(X))] \le \Delta + 4 \mathcal{R}_{n_S}(\mathcal{F}) +
L_{\mathcal{F}} \mathbb{E}_T[d(\hat{T}_0(X), T_0(X))] + 4 B_{\mathcal{F}} \sqrt{t / (2 n_S)}$. -/
theorem thm_width_OT {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β] [MeasurableSpace β]
    {P_S : Measure (β × ℝ)} {P_T : Measure (α × ℝ)} {T₀ THat : α → β}
    (hshift : IsTransportShift P_S P_T T₀) (hTHat : Measurable THat)
    (hdist_int : Integrable (fun z : α × ℝ ↦ dist (THat z.1) (T₀ z.1)) P_T)
    {n_S : ℕ} (hn : 0 < n_S) {ℱ : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B_ℱ L_ℱ : ℝ} (hB : 0 ≤ B_ℱ) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ)
    (hlip : ∀ f ∈ ℱ, ∀ x y, |f x - f y| ≤ L_ℱ * dist x y)
    (hne : {f ∈ ℱ | ∀ᵐ z ∂P_T, z.2 ^ 2 ≤ f (T₀ z.1)}.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤
      (Measure.pi fun _ : Fin n_S ↦ P_S).real
        {dS1 : Fin n_S → β × ℝ | ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
          ∫ z, fHat (THat z.1) ∂P_T ≤
            transportMinWidth P_T T₀ ℱ + 4 * paperRademacher n_S (P_S.map Prod.fst) ℱ +
              L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T + 4 * B_ℱ * √(t / (2 * (n_S : ℝ)))} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have hne_S : {f ∈ ℱ | ∀ᵐ z ∂P_S, z.2 ^ 2 ≤ f z.1}.Nonempty := by
    obtain ⟨f, hf, hcov⟩ := hne
    have hE : MeasurableSet {z : β × ℝ | z.2 ^ 2 ≤ f z.1} :=
      measurableSet_le (measurable_snd.pow_const 2) ((hmeas f hf).comp measurable_fst)
    exact ⟨f, hf, (hshift.ae_comp_transport_iff (p := fun z : β × ℝ ↦ z.2 ^ 2 ≤ f z.1) hE).mp hcov⟩
  refine (fan2023_step1_width_bound hn hsep hmeas hB hbdd hne_S ht).trans
    (measureReal_mono fun dS1 hdS1 fHat hfHat ↦ ?_)
  have hsrc_le := hdS1 fHat hfHat
  rw [← transportMinWidth_eq_source_sInf hshift hmeas] at hsrc_le
  have hfHat_mem : fHat ∈ ℱ := ((isAlg2Step1Minimizer_def _ _ _ _).mp hfHat).1
  have hint_THat : Integrable (fun z : α × ℝ ↦ fHat (THat z.1)) P_T :=
    Integrable.of_bound
      ((hmeas fHat hfHat_mem).comp (hTHat.comp measurable_fst)).aestronglyMeasurable
      B_ℱ (ae_of_all P_T fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd fHat hfHat_mem (THat z.1)))
  have hint_T₀ : Integrable (fun z : α × ℝ ↦ fHat (T₀ z.1)) P_T :=
    Integrable.of_bound
      ((hmeas fHat hfHat_mem).comp
        (hshift.measurable_transport.comp measurable_fst)).aestronglyMeasurable
      B_ℱ (ae_of_all P_T fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd fHat hfHat_mem (T₀ z.1)))
  have htrans_eq : ∫ z, fHat (T₀ z.1) ∂P_T = ∫ z, fHat z.1 ∂P_S :=
    hshift.integral_comp_transport ((hmeas fHat hfHat_mem).comp measurable_fst).aestronglyMeasurable
  have hdiff_le : ∫ z, (fHat (THat z.1) - fHat (T₀ z.1)) ∂P_T ≤
      L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T := by
    rw [← integral_const_mul]
    exact integral_mono (hint_THat.sub hint_T₀) (hdist_int.const_mul L_ℱ) fun z ↦
      (le_abs_self _).trans (hlip fHat hfHat_mem (THat z.1) (T₀ z.1))
  have hdecomp : ∫ z, fHat (THat z.1) ∂P_T =
      ∫ z, fHat (T₀ z.1) ∂P_T + ∫ z, (fHat (THat z.1) - fHat (T₀ z.1)) ∂P_T := by
    rw [integral_sub hint_THat hint_T₀]; ring
  linarith

/-- Split-sample corollary of Theorem `thm:width_OT` for $n_S = 2 m$ when Step 1 uses the first
half sample $\mathcal{D}_{S,1}$ of size $m$, relating $\mathcal{R}_m(\mathcal{F})$ to
$2 \mathcal{R}_{2m}(\mathcal{F})$. -/
theorem thm_width_OT_split {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β]
    [MeasurableSpace β] {P_S : Measure (β × ℝ)} {P_T : Measure (α × ℝ)} {T₀ THat : α → β}
    (hshift : IsTransportShift P_S P_T T₀) (hTHat : Measurable THat)
    (hdist_int : Integrable (fun z : α × ℝ ↦ dist (THat z.1) (T₀ z.1)) P_T)
    {m : ℕ} (hm : 0 < m) {ℱ : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B_ℱ L_ℱ : ℝ} (hB : 0 ≤ B_ℱ) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ)
    (hlip : ∀ f ∈ ℱ, ∀ x y, |f x - f y| ≤ L_ℱ * dist x y)
    (hne : {f ∈ ℱ | ∀ᵐ z ∂P_T, z.2 ^ 2 ≤ f (T₀ z.1)}.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS1 : Fin m → β × ℝ | ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
          ∫ z, fHat (THat z.1) ∂P_T ≤
            transportMinWidth P_T T₀ ℱ + 8 * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ +
              L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T + 4 * B_ℱ * √(t / (2 * (m : ℝ)))} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure (P_S.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hhalf : paperRademacher m (P_S.map Prod.fst) ℱ ≤
      2 * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ := by
    rw [paperRademacher_def, paperRademacher_def]
    exact populationRademacherComplexity_le_two_mul_double (P_S.map Prod.fst) m hsep hmeas hbdd
  refine (thm_width_OT hshift hTHat hdist_int hm hsep hmeas hB hbdd hlip hne ht).trans
    (measureReal_mono fun dS1 hdS1 fHat hfHat ↦ ?_)
  linarith [hdS1 fHat hfHat]

end WidthOT

/-! ### 3. Shrinkage Factor Upper Bound (`lem:lambda_less_1`) -/

section ShrinkageLessOne

/-- Part 1 of Lemma `lem:lambda_less_1` (`OT_2.tex:102`, `Appendix.tex:410-423`): with probability
at least $1 - e^{-t}$ over the Step 1 sample $\mathcal{D}_{S,1}$ of size $m = n_S / 2$, every
Step 1 minimizer $\hat{f}$ satisfies
$\mathbb{P}_S(Y^2 \ge \hat{f}(X) + \delta) \le \frac{4}{\delta} \mathcal{R}_{2m}(\mathcal{F}) +
\sqrt{t / (2m)}$. -/
theorem lem_lambda_less_1_tail_bound {β : Type*} [MeasurableSpace β] {P_S : Measure (β × ℝ)}
    [IsProbabilityMeasure P_S] {m : ℕ} (hm : 0 < m) {ℱ : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B_ℱ : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS1 : Fin m → β × ℝ | ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
          P_S.real {z : β × ℝ | fHat z.1 + δ ≤ z.2 ^ 2} ≤
            (4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ + √(t / (2 * (m : ℝ)))} := by
  let Pn : Measure (Fin m → β × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  let ψ : (β × ℝ) → ℝ → ℝ := fun z u ↦ -otUpperSurrogate δ (u - z.2 ^ 2)
  let 𝒢 : Set (β × ℝ → ℝ) := (fun f z ↦ ψ z (f z.1)) '' ℱ
  have hψ_lip : ∀ z : β × ℝ, ∀ u v : ℝ, |ψ z u - ψ z v| ≤ δ⁻¹ * |u - v| := fun z u v ↦ by
    dsimp only [ψ]
    rw [show -otUpperSurrogate δ (u - z.2 ^ 2) - -otUpperSurrogate δ (v - z.2 ^ 2) =
        -(otUpperSurrogate δ (u - z.2 ^ 2) - otUpperSurrogate δ (v - z.2 ^ 2)) by ring, abs_neg]
    refine (abs_otUpperSurrogate_sub_le hδ (u - z.2 ^ 2) (v - z.2 ^ 2)).trans_eq ?_
    rw [show (u - z.2 ^ 2) - (v - z.2 ^ 2) = u - v by ring]
  have hsep_G : HasCountablePointwiseDense 𝒢 := by
    obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
    refine ⟨(fun f z ↦ ψ z (f z.1)) '' ℱ₀, image_mono hsub, hcnt.image _, ?_⟩
    rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu, huf⟩ := hlim f hf
    refine ⟨fun k z ↦ ψ z (u k z.1), fun k ↦ mem_image_of_mem _ (hu k), fun z ↦ ?_⟩
    have hcont : Continuous (ψ z) :=
      Metric.continuous_iff.mpr fun u₀ ε hε ↦ ⟨ε / (δ⁻¹ + 1), div_pos hε (by positivity),
        fun u₁ hu₁ ↦ by
          rw [Real.dist_eq] at hu₁ ⊢
          exact (hψ_lip z u₁ u₀).trans_lt (by
            calc δ⁻¹ * |u₁ - u₀| ≤ δ⁻¹ * (ε / (δ⁻¹ + 1)) := by gcongr
              _ < (δ⁻¹ + 1) * (ε / (δ⁻¹ + 1)) := by gcongr; linarith
              _ = ε := by field_simp [(by positivity : δ⁻¹ + 1 ≠ 0)])⟩
    exact hcont.continuousAt.tendsto.comp (huf z.1)
  have hmeas_ψ : ∀ f ∈ ℱ, Measurable (fun z : β × ℝ ↦ ψ z (f z.1)) := fun f hf ↦
    ((measurable_otUpperSurrogate δ).comp
      (((hmeas f hf).comp measurable_fst).sub (measurable_snd.pow_const 2))).neg
  have hmeas_G : ∀ g ∈ 𝒢, Measurable g := by rintro _ ⟨f, hf, rfl⟩; exact hmeas_ψ f hf
  have hbdd_ψ : ∀ f ∈ ℱ, ∀ z : β × ℝ, |ψ z (f z.1)| ≤ 1 := fun f _ z ↦ by
    dsimp only [ψ]; rw [abs_neg, abs_of_nonneg (otUpperSurrogate_nonneg δ _)]
    exact otUpperSurrogate_le_one δ _
  have hbdd_G : ∀ g ∈ 𝒢, ∀ z : β × ℝ, |g z| ≤ 1 := by rintro _ ⟨f, hf, rfl⟩ z; exact hbdd_ψ f hf z
  have hosc_G : ∀ g ∈ 𝒢, ∀ a b : β × ℝ, |g a - g b| ≤ 1 := by
    rintro _ ⟨f, _, rfl⟩ a b; dsimp only [ψ]
    exact abs_le.mpr ⟨by linarith [otUpperSurrogate_nonneg δ (f b.1 - b.2 ^ 2),
      otUpperSurrogate_le_one δ (f a.1 - a.2 ^ 2)],
      by linarith [otUpperSurrogate_nonneg δ (f a.1 - a.2 ^ 2),
        otUpperSurrogate_le_one δ (f b.1 - b.2 ^ 2)]⟩
  have hrad_contract : populationRademacherComplexity (Fin m) P_S 𝒢 ≤
      δ⁻¹ * paperRademacher m (P_S.map Prod.fst) ℱ := by
    rw [paperRademacher_def]
    exact populationRademacherComplexity_comp_coord_lipschitz_le P_S m hsep hmeas hbdd
      measurable_fst hmeas_ψ hbdd_ψ (inv_nonneg.mpr hδ.le) hψ_lip
  have : IsProbabilityMeasure (P_S.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hrad_half : paperRademacher m (P_S.map Prod.fst) ℱ ≤
      2 * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ := by
    rw [paperRademacher_def, paperRademacher_def]
    exact populationRademacherComplexity_le_two_mul_double (P_S.map Prod.fst) m hsep hmeas hbdd
  have htwo_rad_le : 2 * populationRademacherComplexity (Fin m) P_S 𝒢 ≤
      (4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ := by
    calc 2 * populationRademacherComplexity (Fin m) P_S 𝒢
        ≤ 2 * (δ⁻¹ * paperRademacher m (P_S.map Prod.fst) ℱ) :=
          mul_le_mul_of_nonneg_left hrad_contract zero_le_two
      _ ≤ 2 * (δ⁻¹ * (2 * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ)) := by gcongr
      _ = (4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ := by rw [div_eq_mul_inv]; ring
  have hpac := measureReal_empiricalSupExcess_gt_two_mul_rad_add_le P_S hm hsep_G hmeas_G hbdd_G
    zero_le_one hosc_G ht
  let Bad : Set (Fin m → β × ℝ) := {dS1 |
    2 * populationRademacherComplexity (Fin m) P_S 𝒢 + 1 * √(t / (2 * (m : ℝ))) <
      empiricalSupExcess P_S 𝒢 dS1}
  let Good : Set (Fin m → β × ℝ) := {dS1 |
    ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
      P_S.real {z : β × ℝ | fHat z.1 + δ ≤ z.2 ^ 2} ≤
        (4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ + √(t / (2 * (m : ℝ)))}
  have huniv : univ ⊆ Good ∪ Bad := fun dS1 _ ↦ by
    by_cases hbad : dS1 ∈ Bad
    · exact Or.inr hbad
    · refine Or.inl fun fHat hfHat ↦ ?_
      rcases (isAlg2Step1Minimizer_def _ _ _ _).mp hfHat with ⟨hfHat_mem, hfHat_feas, _⟩
      have hexc_le : empiricalSupExcess P_S 𝒢 dS1 ≤
          2 * populationRademacherComplexity (Fin m) P_S 𝒢 + √(t / (2 * (m : ℝ))) := by
        simpa only [Bad, mem_ofPred_eq, not_lt, one_mul] using hbad
      let E : Set (β × ℝ) := {z : β × ℝ | fHat z.1 + δ ≤ z.2 ^ 2}
      have hE_meas : MeasurableSet E :=
        measurableSet_le (((hmeas fHat hfHat_mem).comp measurable_fst).add measurable_const)
          (measurable_snd.pow_const 2)
      let g : β × ℝ → ℝ := fun z ↦ ψ z (fHat z.1)
      have hg_mem : g ∈ 𝒢 := ⟨fHat, hfHat_mem, rfl⟩
      have hint_sur : Integrable (fun z : β × ℝ ↦ otUpperSurrogate δ (fHat z.1 - z.2 ^ 2)) P_S :=
        Integrable.of_bound
          ((measurable_otUpperSurrogate δ).comp
            (((hmeas fHat hfHat_mem).comp measurable_fst).sub
              (measurable_snd.pow_const 2))).aestronglyMeasurable
          1 (ae_of_all P_S fun _ ↦ by
            rw [Real.norm_of_nonneg (otUpperSurrogate_nonneg δ _)]
            exact otUpperSurrogate_le_one δ _)
      have hprob_le : P_S.real E ≤ ∫ z, otUpperSurrogate δ (fHat z.1 - z.2 ^ 2) ∂P_S := by
        rw [← integral_indicator_one hE_meas]
        refine integral_mono ((integrable_indicator_iff hE_meas).mpr (integrable_const (1 : ℝ)))
          hint_sur fun z ↦ ?_
        by_cases hz : z ∈ E
        · rw [Set.indicator_of_mem hz, Pi.one_apply,
            otUpperSurrogate_eq_one_of_le hδ (by simp only [E, mem_ofPred_eq] at hz; linarith)]
        · rw [Set.indicator_of_notMem hz]; exact otUpperSurrogate_nonneg δ _
      have hemp_zero : empiricalExpectation dS1 g = 0 := by
        rw [empiricalExpectation_def, Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
        have hfe := hfHat_feas i; rw [resSq_zero] at hfe
        simp [g, ψ, otUpperSurrogate_eq_zero_of_nonneg hδ (sub_nonneg.mpr hfe)]
      have hbd_exc : BddAbove ((fun h : β × ℝ → ℝ ↦
          empiricalExpectation dS1 h - ∫ z, h z ∂P_S) '' 𝒢) := by
        refine ⟨1, ?_⟩; rintro _ ⟨h, hh, rfl⟩
        have hint_h : Integrable h P_S :=
          Integrable.of_bound (hmeas_G h hh).aestronglyMeasurable 1
            (ae_of_all P_S fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd_G h hh z))
        have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
        exact (le_abs_self _).trans
          (abs_empiricalExpectation_sub_integral_le_of_osc P_S hint_h (hosc_G h hh) dS1)
      have hsur_le : ∫ z, otUpperSurrogate δ (fHat z.1 - z.2 ^ 2) ∂P_S ≤
          empiricalSupExcess P_S 𝒢 dS1 := by
        have hsur_eq : ∫ z, otUpperSurrogate δ (fHat z.1 - z.2 ^ 2) ∂P_S =
            empiricalExpectation dS1 g - ∫ z, g z ∂P_S := by
          rw [hemp_zero, zero_sub]; linarith [integral_neg (μ := P_S)
            (fun z : β × ℝ ↦ otUpperSurrogate δ (fHat z.1 - z.2 ^ 2))]
        rw [hsur_eq]; exact le_csSup hbd_exc (mem_image_of_mem _ hg_mem)
      linarith
  have h1 : 1 ≤ Pn.real Good + Pn.real Bad :=
    (probReal_univ (μ := Pn)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

/-- Paper display form of `lem:lambda_less_1` (`OT_2.tex:102`): includes the nonnegative
fourth-moment term $\sqrt{\mathbb{E}_S[Y^4] / n_S}$ verbatim under $P_S$-integrability of
$Y^4$. -/
theorem lem_lambda_less_1_tail_bound_paper_form {β : Type*} [MeasurableSpace β]
    {P_S : Measure (β × ℝ)} [IsProbabilityMeasure P_S]
    (hy4 : Integrable (fun z : β × ℝ ↦ z.2 ^ 4) P_S)
    {m : ℕ} (hm : 0 < m) {ℱ : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B_ℱ : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS1 : Fin m → β × ℝ | ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
          P_S.real {z : β × ℝ | fHat z.1 + δ ≤ z.2 ^ 2} ≤
            (4 / δ) * (√((∫ z, z.2 ^ 4 ∂P_S) / ((2 * m : ℕ) : ℝ)) +
              paperRademacher (2 * m) (P_S.map Prod.fst) ℱ) + √(t / ((2 * m : ℕ) : ℝ))} := by
  have h4_nn : 0 ≤ ∫ z : β × ℝ, z.2 ^ 4 ∂P_S := by
    simpa only [Pi.zero_apply, integral_zero] using
      integral_mono (integrable_zero _ _ _) hy4 fun z ↦ by positivity
  have hnn : 0 ≤ (4 / δ) * √((∫ z, z.2 ^ 4 ∂P_S) / ((2 * m : ℕ) : ℝ)) :=
    mul_nonneg (div_nonneg (by norm_num) hδ.le)
      (Real.sqrt_zero.symm.le.trans (Real.sqrt_le_sqrt (div_nonneg h4_nn (by positivity))))
  refine (lem_lambda_less_1_tail_bound (P_S := P_S) hm hsep hmeas hbdd hδ ht).trans
    (measureReal_mono fun dS1 hdS1 fHat hfHat ↦ ?_)
  have hle := hdS1 fHat hfHat
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
  calc P_S.real {z : β × ℝ | fHat z.1 + δ ≤ z.2 ^ 2}
      ≤ (4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ + √(t / (2 * (m : ℝ))) := hle
    _ ≤ (4 / δ) * √((∫ z, z.2 ^ 4 ∂P_S) / ((2 * m : ℕ) : ℝ)) +
          ((4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ + √(t / ((2 * m : ℕ) : ℝ))) := by
        simpa only [hcast] using le_add_of_nonneg_left hnn
    _ = (4 / δ) * (√((∫ z, z.2 ^ 4 ∂P_S) / ((2 * m : ℕ) : ℝ)) +
          paperRademacher (2 * m) (P_S.map Prod.fst) ℱ) + √(t / ((2 * m : ℕ) : ℝ)) := by ring

/-- Deterministic implication (`Appendix.tex:392`): if `1 < alg2ShrinkageLevel ...`, then the
empirical miscoverage at `λ = 1` strictly exceeds `α_cov`. -/
theorem alg2ShrinkageLevel_gt_one_imp {β κ : Type*} [Fintype κ] {m₀ fInit : β → ℝ}
    {δ α_cov : ℝ} {dS2 : κ → β × ℝ} (hgt : 1 < alg2ShrinkageLevel m₀ δ α_cov fInit dS2) :
    α_cov < empiricalExpectation dS2
      (fun z ↦ if fInit z.1 + δ ≤ resSq m₀ z then (1 : ℝ) else 0) := by
  by_contra hle; push Not at hle
  let S : Set ℝ := {lam : ℝ | 0 < lam ∧ empiricalExpectation dS2
    (fun z ↦ if lam * (fInit z.1 + δ) ≤ resSq m₀ z then (1 : ℝ) else 0) ≤ α_cov}
  have hsInf_le : alg2ShrinkageLevel m₀ δ α_cov fInit dS2 ≤ 1 := by
    rw [alg2ShrinkageLevel_def]
    exact csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨zero_lt_one, by simpa only [one_mul] using hle⟩
  linarith

/-- Part 2 of Lemma `lem:lambda_less_1` (universal multiplicative Chernoff form): for any fixed
measurable `fInit` with outer tail probability `p < α_cov`,
$\mathbb{P}(\hat{\lambda}(\alpha) > 1 \mid \mathcal{D}_{S,1}) \le
\exp(-m (\alpha - p)^2 / (2 p + \frac{2}{3}(\alpha - p)))$. -/
theorem lem_lambda_less_1_cond_prob_universal {β : Type*} [MeasurableSpace β]
    {P_S : Measure (β × ℝ)} [IsProbabilityMeasure P_S] {m : ℕ} (hm : 0 < m)
    {fInit : β → ℝ} (hf : Measurable fInit) {δ α_cov : ℝ}
    (hα : P_S.real {z : β × ℝ | fInit z.1 + δ ≤ z.2 ^ 2} < α_cov) :
    let p := P_S.real {z : β × ℝ | fInit z.1 + δ ≤ z.2 ^ 2}
    (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS2 : Fin m → β × ℝ | 1 < alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2} ≤
      Real.exp (-(m : ℝ) * (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3)) := by
  intro p
  let E : Set (β × ℝ) := {z : β × ℝ | fInit z.1 + δ ≤ z.2 ^ 2}
  have hE : MeasurableSet E :=
    measurableSet_le ((hf.comp measurable_fst).add measurable_const) (measurable_snd.pow_const 2)
  have hsub : {dS2 : Fin m → β × ℝ | 1 < alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2} ⊆
      {dS2 : Fin m → β × ℝ | α_cov ≤ empiricalExpectation dS2 (E.indicator fun _ ↦ (1 : ℝ))} := by
    intro dS2 hdS2; rw [mem_ofPred_eq] at hdS2 ⊢
    have hlt := alg2ShrinkageLevel_gt_one_imp hdS2
    have heq : (fun z : β × ℝ ↦ if fInit z.1 + δ ≤ resSq (fun _ ↦ 0) z then (1 : ℝ) else 0) =
        E.indicator (fun _ ↦ (1 : ℝ)) := by
      funext z; by_cases hz : fInit z.1 + δ ≤ z.2 ^ 2
      · have hzE : z ∈ E := hz; rw [Set.indicator_of_mem hzE]; simp [hz]
      · have hzE : z ∉ E := hz; rw [Set.indicator_of_notMem hzE]; simp [hz]
    rw [heq] at hlt; exact hlt.le
  exact (measureReal_mono hsub).trans (binomial_ge_alpha_le_exp_universal hm hE hα)

/-- Part 2 of Lemma `lem:lambda_less_1` (`OT_2.tex:97`, moderate-deviation paper form): in the
regime `p < α_cov ≤ 2 * p`,
$\mathbb{P}(\hat{\lambda}(\alpha) > 1 \mid \mathcal{D}_{S,1}) \le
\exp(-(\alpha - p)^2 n_S / (6 p))$ with $n_S = 2 m$. -/
theorem lem_lambda_less_1_cond_prob_paper {β : Type*} [MeasurableSpace β]
    {P_S : Measure (β × ℝ)} [IsProbabilityMeasure P_S] {m : ℕ} (hm : 0 < m)
    {fInit : β → ℝ} (hf : Measurable fInit) {δ α_cov : ℝ}
    (hα_gt : P_S.real {z : β × ℝ | fInit z.1 + δ ≤ z.2 ^ 2} < α_cov)
    (hα_le : α_cov ≤ 2 * P_S.real {z : β × ℝ | fInit z.1 + δ ≤ z.2 ^ 2}) :
    let p := P_S.real {z : β × ℝ | fInit z.1 + δ ≤ z.2 ^ 2}
    (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS2 : Fin m → β × ℝ | 1 < alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2} ≤
      Real.exp (-((α_cov - p) ^ 2 * ((2 * m : ℕ) : ℝ)) / (6 * p)) := by
  intro p
  refine (lem_lambda_less_1_cond_prob_universal hm hf hα_gt).trans (Real.exp_le_exp.mpr ?_)
  have hfrac : (m : ℝ) * (α_cov - p) ^ 2 / (3 * p) ≤
      (m : ℝ) * (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  linarith [show -((α_cov - p) ^ 2 * ((2 * m : ℕ) : ℝ)) / (6 * p) =
      -((m : ℝ) * (α_cov - p) ^ 2 / (3 * p)) by push_cast; ring,
    show -(m : ℝ) * (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3) =
      -((m : ℝ) * (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3)) by ring]

private lemma chernoff_exp_mono_in_p {m : ℕ} {α_cov p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (h2α : p₂ < α_cov) :
    Real.exp (-(m : ℝ) * (α_cov - p₁) ^ 2 / (2 * p₁ + 2 * (α_cov - p₁) / 3)) ≤
      Real.exp (-(m : ℝ) * (α_cov - p₂) ^ 2 / (2 * p₂ + 2 * (α_cov - p₂) / 3)) := by
  refine Real.exp_le_exp.mpr ?_
  have hd₁ : 0 < 2 * p₁ + 2 * (α_cov - p₁) / 3 := by linarith
  have hd₂ : 0 < 2 * p₂ + 2 * (α_cov - p₂) / 3 := by linarith
  have hnum : (α_cov - p₂) ^ 2 ≤ (α_cov - p₁) ^ 2 := by nlinarith
  have hfrac : (m : ℝ) * (α_cov - p₂) ^ 2 / (2 * p₂ + 2 * (α_cov - p₂) / 3) ≤
      (m : ℝ) * (α_cov - p₁) ^ 2 / (2 * p₁ + 2 * (α_cov - p₁) / 3) := by
    calc (m : ℝ) * (α_cov - p₂) ^ 2 / (2 * p₂ + 2 * (α_cov - p₂) / 3)
        ≤ (m : ℝ) * (α_cov - p₁) ^ 2 / (2 * p₂ + 2 * (α_cov - p₂) / 3) := by gcongr
      _ ≤ (m : ℝ) * (α_cov - p₁) ^ 2 / (2 * p₁ + 2 * (α_cov - p₁) / 3) :=
          div_le_div_of_nonneg_left (by positivity) hd₁ (by linarith)
  linarith [show -(m : ℝ) * (α_cov - p₁) ^ 2 / (2 * p₁ + 2 * (α_cov - p₁) / 3) =
      -((m : ℝ) * (α_cov - p₁) ^ 2 / (2 * p₁ + 2 * (α_cov - p₁) / 3)) by ring,
    show -(m : ℝ) * (α_cov - p₂) ^ 2 / (2 * p₂ + 2 * (α_cov - p₂) / 3) =
      -((m : ℝ) * (α_cov - p₂) ^ 2 / (2 * p₂ + 2 * (α_cov - p₂) / 3)) by ring]

private lemma measurable_alg2ShrinkageLevel_joint {β κ : Type*} [MeasurableSpace β] [Fintype κ]
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {fSel : Ω₁ → β → ℝ}
    (hf_joint : Measurable (fun p : Ω₁ × β ↦ fSel p.1 p.2))
    {δ : ℝ} (hδ : 0 ≤ δ) (hf_nn : ∀ ω₁ x, 0 ≤ fSel ω₁ x) (α_cov : ℝ) :
    Measurable (fun p : Ω₁ × (κ → β × ℝ) ↦
      alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov (fSel p.1) p.2) := by
  refine measurable_of_Iic fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · let G : Ω₁ × (κ → β × ℝ) → ℝ → ℝ := fun p lam ↦
      empiricalExpectation p.2 (fun z ↦ if lam * (fSel p.1 z.1 + δ) ≤ z.2 ^ 2 then (1 : ℝ) else 0)
    have hG_meas : ∀ lam : ℝ, Measurable (fun p : Ω₁ × (κ → β × ℝ) ↦ G p lam) := fun lam ↦ by
      dsimp only [G]; simp_rw [empiricalExpectation_def]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      have hf_i : Measurable (fun p : Ω₁ × (κ → β × ℝ) ↦ fSel p.1 (p.2 i).1) :=
        hf_joint.comp (measurable_fst.prodMk (measurable_fst.comp
          ((measurable_pi_apply i).comp measurable_snd)))
      have hy_i : Measurable (fun p : Ω₁ × (κ → β × ℝ) ↦ (p.2 i).2 ^ 2) :=
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
      exact Measurable.ite
        (measurableSet_le (measurable_const.mul (hf_i.add measurable_const)) hy_i)
        measurable_const measurable_const
    have hG_anti : ∀ p, Antitone (G p) := fun p a b hab ↦
      empiricalExpectation_mono fun i ↦ by
        split_ifs with hb ha ha
        · exact le_rfl
        · exact False.elim (ha ((mul_le_mul_of_nonneg_right hab
            (add_nonneg (hf_nn p.1 _) hδ)).trans hb))
        · exact zero_le_one
        · exact le_rfl
    have hpre : (fun p : Ω₁ × (κ → β × ℝ) ↦
          alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov (fSel p.1) p.2) ⁻¹' Iic r =
        (⋃ n : ℕ, ⋃ (_ : 0 < n), {p | G p (n : ℝ) ≤ α_cov})ᶜ ∪
          ⋂ k : ℕ, {p | G p (r + 1 / ((k : ℝ) + 1)) ≤ α_cov} := by
      ext p; simp only [mem_preimage, mem_Iic, alg2ShrinkageLevel_def, resSq_zero, mem_union,
        mem_compl_iff, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
      let S : Set ℝ := {lam : ℝ | 0 < lam ∧ G p lam ≤ α_cov}
      have hS_ne : S.Nonempty ↔ ∃ n : ℕ, 0 < n ∧ G p (n : ℝ) ≤ α_cov := by
        refine ⟨?_, fun ⟨n, hn, hn_le⟩ ↦ ⟨n, Nat.cast_pos.mpr hn, hn_le⟩⟩
        rintro ⟨lam, _, hlam⟩; obtain ⟨n, hn⟩ := exists_nat_ge (max 1 lam)
        exact ⟨n, by exact_mod_cast (le_max_left 1 lam).trans hn,
          (hG_anti p ((le_max_right 1 lam).trans hn)).trans hlam⟩
      refine ⟨fun hs ↦ ?_, ?_⟩
      · by_cases hne : S.Nonempty
        · refine Or.inr fun k ↦ ?_
          obtain ⟨lam, hlam_mem, hlam_lt⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt hs
            (lt_add_of_pos_right r (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
          exact (hG_anti p hlam_lt.le).trans hlam_mem.2
        · exact Or.inl (hS_ne.not.mp hne)
      · rintro (hne | hforall)
        · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp (hS_ne.not.mpr hne)
          change sInf S ≤ r; rw [hS_empty, Real.sInf_empty]; exact hr
        · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
          have hmem : r + 1 / ((k : ℝ) + 1) ∈ S := ⟨by positivity, hforall k⟩
          exact (csInf_le hbdd hmem).trans (by linarith)
    rw [hpre]
    exact ((MeasurableSet.iUnion fun n : ℕ ↦
      MeasurableSet.iUnion fun _ : 0 < n ↦ (hG_meas (n : ℝ)) measurableSet_Iic).compl).union
      (MeasurableSet.iInter fun k : ℕ ↦ (hG_meas _) measurableSet_Iic)
  · have hemp : (fun p : Ω₁ × (κ → β × ℝ) ↦
        alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov (fSel p.1) p.2) ⁻¹' Iic r = ∅ := by
      ext p; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hr) (alg2ShrinkageLevel_nonneg _ _ _ _ _)
    rw [hemp]; exact MeasurableSet.empty

/-- Joint two-sample bound combining Parts 1 and 2 of Lemma `lem:lambda_less_1`: for any jointly
measurable Step 1 minimizer selector `fInit` (minimizing almost surely under `P_S^m`), when the
upper tail bound $p_{\mathrm{hi}} = (4/\delta)\mathcal{R}_{2m}(\mathcal{F}) + \sqrt{t / (2m)}$
lies strictly below $\alpha_{\mathrm{cov}}$, the joint probability of $\hat{\lambda}(\alpha) > 1$
over $(\mathcal{D}_{S,1}, \mathcal{D}_{S,2})$ is at most
$e^{-t} + \exp(-m (\alpha - p_{\mathrm{hi}})^2 / (2 p_{\mathrm{hi}} +
\frac{2}{3}(\alpha - p_{\mathrm{hi}})))$. -/
theorem lem_lambda_less_1_joint {β : Type*} [MeasurableSpace β] {P_S : Measure (β × ℝ)}
    [IsProbabilityMeasure P_S] {m : ℕ} (hm : 0 < m) {ℱ : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B_ℱ : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ) {δ α_cov t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    {fInit : (Fin m → β × ℝ) → β → ℝ}
    (hf_joint : Measurable (fun p : (Fin m → β × ℝ) × β ↦ fInit p.1 p.2))
    (hf_nn : ∀ dS1 x, 0 ≤ fInit dS1 x)
    (hf_min : ∀ᵐ dS1 ∂(Measure.pi fun _ : Fin m ↦ P_S),
      IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 (fInit dS1))
    (hgap : (4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ +
        √(t / (2 * (m : ℝ))) < α_cov) :
    let Pm := Measure.pi fun _ : Fin m ↦ P_S
    let p_hi := (4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ + √(t / (2 * (m : ℝ)))
    (Pm.prod Pm).real
        {p : (Fin m → β × ℝ) × (Fin m → β × ℝ) |
          1 < alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov (fInit p.1) p.2} ≤
      Real.exp (-t) +
        Real.exp (-(m : ℝ) * (α_cov - p_hi) ^ 2 / (2 * p_hi + 2 * (α_cov - p_hi) / 3)) := by
  intro Pm p_hi
  let E : Set ((Fin m → β × ℝ) × (Fin m → β × ℝ)) :=
    {p | 1 < alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov (fInit p.1) p.2}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_alg2ShrinkageLevel_joint hf_joint hδ.le hf_nn _)
  let G₁ : Set (Fin m → β × ℝ) :=
    {dS1 | P_S.real {z : β × ℝ | fInit dS1 z.1 + δ ≤ z.2 ^ 2} ≤ p_hi}
  have hG₁_meas : MeasurableSet G₁ := by
    have hS_meas : MeasurableSet {q : (Fin m → β × ℝ) × (β × ℝ) |
        fInit q.1 q.2.1 + δ ≤ q.2.2 ^ 2} :=
      measurableSet_le
        ((hf_joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
          measurable_const)
        ((measurable_snd.comp measurable_snd).pow_const 2)
    exact (measurable_measure_prodMk_left hS_meas).ennreal_toReal measurableSet_Iic
  have hG₁_ge : 1 - Real.exp (-t) ≤ Pm.real G₁ := by
    let N_min : Set (Fin m → β × ℝ) :=
      {dS1 | ¬ IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 (fInit dS1)}
    have hN_null : Pm N_min = 0 := ae_iff.mp hf_min
    have hsub : {dS1 : Fin m → β × ℝ | ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
        P_S.real {z : β × ℝ | fHat z.1 + δ ≤ z.2 ^ 2} ≤ p_hi} ⊆ G₁ ∪ N_min := fun dS1 hd ↦ by
      by_cases h : IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 (fInit dS1)
      · exact Or.inl (hd _ h)
      · exact Or.inr h
    have h1 : 1 - Real.exp (-t) ≤ Pm.real {dS1 : Fin m → β × ℝ |
        ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
          P_S.real {z : β × ℝ | fHat z.1 + δ ≤ z.2 ^ 2} ≤ p_hi} :=
      lem_lambda_less_1_tail_bound (P_S := P_S) hm hsep hmeas hbdd hδ ht
    exact h1.trans ((measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans_eq (by simp [measureReal_def, hN_null])))
  let q_ch : ℝ := Real.exp (-(m : ℝ) * (α_cov - p_hi) ^ 2 / (2 * p_hi + 2 * (α_cov - p_hi) / 3))
  have hprod_split : (Pm.prod Pm).real E ≤
      (Pm.prod Pm).real (E ∩ (G₁ ×ˢ univ)) + (Pm.prod Pm).real (G₁ᶜ ×ˢ univ) :=
    (measureReal_mono fun p hp ↦
      if h1 : p.1 ∈ G₁ then Or.inl ⟨hp, h1, trivial⟩ else Or.inr ⟨h1, trivial⟩).trans
      (measureReal_union_le _ _)
  have hterm2 : (Pm.prod Pm).real (G₁ᶜ ×ˢ univ) ≤ Real.exp (-t) := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
      measureReal_compl hG₁_meas, probReal_univ]; linarith
  have hterm1 : (Pm.prod Pm).real (E ∩ (G₁ ×ˢ univ)) ≤ q_ch := by
    refine measureReal_prod_le_of_ae_slice_le (hE_meas.inter (hG₁_meas.prod MeasurableSet.univ))
      (Real.exp_pos _).le ?_
    filter_upwards [hf_min] with dS1 hmin
    by_cases hd : dS1 ∈ G₁
    · have hslice_sub : {dS2 : Fin m → β × ℝ | (dS1, dS2) ∈ E ∩ (G₁ ×ˢ univ)} ⊆
          {dS2 : Fin m → β × ℝ | 1 < alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov (fInit dS1) dS2} :=
        fun _ h ↦ h.1
      have hp_le : P_S.real {z : β × ℝ | fInit dS1 z.1 + δ ≤ z.2 ^ 2} ≤ p_hi := hd
      have hf_dS1 : Measurable (fInit dS1) :=
        hmeas _ ((isAlg2Step1Minimizer_def _ _ _ _).mp hmin).1
      exact (measureReal_mono hslice_sub).trans
        ((lem_lambda_less_1_cond_prob_universal hm hf_dS1 (hp_le.trans_lt hgap)).trans
          (chernoff_exp_mono_in_p measureReal_nonneg hp_le hgap))
    · have hemp : {dS2 : Fin m → β × ℝ | (dS1, dS2) ∈ E ∩ (G₁ ×ˢ univ)} = ∅ := by
        ext dS2; simp [hd]
      rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  linarith

end ShrinkageLessOne

/-! ### 4. Target Coverage Guarantee (`thm:OT_alpha`) -/

section CoverageOT

/-- Empirical-process calibration bound for $T_1$ (`Appendix.tex:508-554`): for any fixed
measurable `fInit` with `fInit x + δ > 0` everywhere, under `HasCondSqLipschitzCDF P_S κ G` and
`0 ≤ α_cov < 1`, with probability at least $1 - e^{-t}$ over $\mathcal{D}_{S,2}$ of size $m$,
$|\mathbb{P}_S(Y^2 \ge \hat{\lambda}(\alpha)(f_{\mathrm{init}}(X) + \delta)) - \alpha| \le
1/m + 96/\sqrt{m} + \sqrt{t / (2m)}$. -/
theorem thm_OT_alpha_T1_bound {β : Type*} [MeasurableSpace β] {P_S : Measure (β × ℝ)}
    [IsProbabilityMeasure P_S] {κ : Kernel β ℝ} {G : ℝ}
    (hκ : HasCondSqLipschitzCDF P_S κ G) {m : ℕ} (hm : 0 < m)
    {fInit : β → ℝ} (hf : Measurable fInit) {δ α_cov t : ℝ}
    (hc_pos : ∀ x, 0 < fInit x + δ) (hα_nn : 0 ≤ α_cov) (hα_lt : α_cov < 1) (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS2 : Fin m → β × ℝ |
          |P_S.real {z : β × ℝ |
              alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 * (fInit z.1 + δ) ≤ z.2 ^ 2} -
            α_cov| ≤ 1 / (m : ℝ) + 96 / √(m : ℝ) + √(t / (2 * (m : ℝ)))} := by
  have hatom_sq := hκ.ae_atomless_sq
  rcases (hasCondSqLipschitzCDF_def P_S κ G).mp hκ with ⟨_, hκ_comp, _⟩
  let Pm : Measure (Fin m → β × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  let c : β → ℝ := fun x ↦ fInit x + δ
  have hc_meas : Measurable c := hf.add measurable_const
  have hc_nn : ∀ x, 0 ≤ c x := fun x ↦ (hc_pos x).le
  let 𝒢 : Set (β × ℝ → ℝ) := {g : β × ℝ → ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
    g = fun z ↦ if lam * c z.1 ≤ z.2 ^ 2 then (1 : ℝ) else 0}
  have hsep_G : HasCountablePointwiseDense 𝒢 :=
    hasCountablePointwiseDense_antitone_ge_mul c (fun z : β × ℝ ↦ z.2 ^ 2) hc_nn
  have hmeas_G : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨lam, _, rfl⟩
    exact Measurable.ite
      (measurableSet_le (measurable_const.mul (hc_meas.comp measurable_fst))
        (measurable_snd.pow_const 2))
      measurable_const measurable_const
  have hbdd_Icc : ∀ g ∈ 𝒢, ∀ z : β × ℝ, g z ∈ Icc (0 : ℝ) 1 := by
    rintro _ ⟨lam, _, rfl⟩ z; dsimp only; split_ifs <;> simp
  have hbdd_G : ∀ g ∈ 𝒢, ∀ z : β × ℝ, |g z| ≤ 1 := fun g hg z ↦
    abs_le.mpr ⟨by linarith [(hbdd_Icc g hg z).1], (hbdd_Icc g hg z).2⟩
  have hosc_G : ∀ g ∈ 𝒢, ∀ a b : β × ℝ, |g a - g b| ≤ 1 := fun g hg a b ↦
    abs_le.mpr ⟨by linarith [(hbdd_Icc g hg a).1, (hbdd_Icc g hg b).2],
      by linarith [(hbdd_Icc g hg a).2, (hbdd_Icc g hg b).1]⟩
  have hchain_G : ∀ g₁ ∈ 𝒢, ∀ g₂ ∈ 𝒢, (∀ z, g₁ z ≤ g₂ z) ∨ (∀ z, g₂ z ≤ g₁ z) := by
    rintro _ ⟨lam₁, _, rfl⟩ _ ⟨lam₂, _, rfl⟩
    rcases le_total lam₁ lam₂ with hle | hle
    · refine Or.inr fun z ↦ ?_; dsimp only; split_ifs with h2 h1 h1
      · exact le_rfl
      · exact False.elim (h1 ((mul_le_mul_of_nonneg_right hle (hc_nn z.1)).trans h2))
      · exact zero_le_one
      · exact le_rfl
    · refine Or.inl fun z ↦ ?_; dsimp only; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 ((mul_le_mul_of_nonneg_right hle (hc_nn z.1)).trans h1))
      · exact zero_le_one
      · exact le_rfl
  have hrad_le : absPopulationRademacherComplexity (Fin m) P_S 𝒢 ≤ 48 / √(m : ℝ) := by
    simpa only [mul_one] using absPopulationRademacherComplexity_antitone_le P_S hm hsep_G hmeas_G
      zero_le_one hbdd_Icc hchain_G
  have hpac := measureReal_empiricalSupDiscrepancy_gt_two_mul_absRad_add_le_of_osc P_S hm
    hsep_G hmeas_G hbdd_G zero_le_one hosc_G ht
  have hatom : ∀ᵐ x ∂(P_S.map Prod.fst), ∀ r : ℝ, 0 ≤ r →
      (κ x).real {y : ℝ | (y - (0 : ℝ)) ^ 2 = r} = 0 := by
    filter_upwards [hatom_sq] with x hx r hr; simpa only [sub_zero] using hx r hr
  have hae_pos := ae_pos_resSq hκ_comp measurable_const hatom m
  have hae_ties := ae_no_ties_div hκ_comp measurable_const hc_meas hc_pos hatom m
  let Bad_rad : Set (Fin m → β × ℝ) := {dS2 |
    2 * absPopulationRademacherComplexity (Fin m) P_S 𝒢 + 1 * √(t / (2 * (m : ℝ))) <
      empiricalSupDiscrepancy P_S 𝒢 dS2}
  let N_bad : Set (Fin m → β × ℝ) := {dS2 |
    ¬ ((∀ i : Fin m, 0 < resSq (fun _ ↦ 0) (dS2 i)) ∧
      ∀ i j : Fin m, i ≠ j →
        resSq (fun _ ↦ 0) (dS2 i) / c (dS2 i).1 ≠ resSq (fun _ ↦ 0) (dS2 j) / c (dS2 j).1)}
  have hN_null : Pm N_bad = 0 := ae_iff.mp (hae_pos.and hae_ties)
  let Good : Set (Fin m → β × ℝ) := {dS2 |
    |P_S.real {z : β × ℝ |
        alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 * (fInit z.1 + δ) ≤ z.2 ^ 2} -
      α_cov| ≤ 1 / (m : ℝ) + 96 / √(m : ℝ) + √(t / (2 * (m : ℝ)))}
  have huniv : univ ⊆ Good ∪ (Bad_rad ∪ N_bad) := fun dS2 _ ↦ by
    by_cases h1 : dS2 ∈ Bad_rad
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : dS2 ∈ N_bad
      · exact Or.inr (Or.inr h2)
      · refine Or.inl ?_
        obtain ⟨hr_pos, hties⟩ := not_not.mp h2
        have hdisc_le : empiricalSupDiscrepancy P_S 𝒢 dS2 ≤
            96 / √(m : ℝ) + √(t / (2 * (m : ℝ))) := by
          have hnot : empiricalSupDiscrepancy P_S 𝒢 dS2 ≤
              2 * absPopulationRademacherComplexity (Fin m) P_S 𝒢 + √(t / (2 * (m : ℝ))) := by
            simpa only [Bad_rad, mem_ofPred_eq, not_lt, one_mul] using h1
          linarith [show 2 * (48 / √(m : ℝ)) = 96 / √(m : ℝ) by ring]
        let lamStar : ℝ := alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2
        have hsand := alg2Shrinkage_empirical_sandwich hm (fun i ↦ hc_pos (dS2 i).1) hr_pos
          hα_nn hα_lt hties
        let g : β × ℝ → ℝ := fun z ↦ if lamStar * c z.1 ≤ z.2 ^ 2 then (1 : ℝ) else 0
        have hg_mem : g ∈ 𝒢 := ⟨lamStar, hsand.1.le, rfl⟩
        have hE_meas : MeasurableSet {z : β × ℝ | lamStar * c z.1 ≤ z.2 ^ 2} :=
          measurableSet_le (measurable_const.mul (hc_meas.comp measurable_fst))
            (measurable_snd.pow_const 2)
        have hint_g : ∫ z, g z ∂P_S = P_S.real {z : β × ℝ | lamStar * c z.1 ≤ z.2 ^ 2} := by
          have heq : g = {z : β × ℝ | lamStar * c z.1 ≤ z.2 ^ 2}.indicator (1 : β × ℝ → ℝ) := by
            funext z; by_cases hz : lamStar * c z.1 ≤ z.2 ^ 2
            · have hzE : z ∈ {z : β × ℝ | lamStar * c z.1 ≤ z.2 ^ 2} := hz
              rw [Set.indicator_of_mem hzE, Pi.one_apply]; simp [g, hz]
            · have hzE : z ∉ {z : β × ℝ | lamStar * c z.1 ≤ z.2 ^ 2} := hz
              rw [Set.indicator_of_notMem hzE]; simp [g, hz]
          rw [heq, integral_indicator_one hE_meas]
        have hbd_disc : BddAbove ((fun h : β × ℝ → ℝ ↦
            |empiricalExpectation dS2 h - ∫ z, h z ∂P_S|) '' 𝒢) := by
          refine ⟨1, ?_⟩; rintro _ ⟨h, hh, rfl⟩
          have hint_h : Integrable h P_S :=
            Integrable.of_bound (hmeas_G h hh).aestronglyMeasurable 1
              (ae_of_all P_S fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd_G h hh z))
          have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
          exact abs_empiricalExpectation_sub_integral_le_of_osc P_S hint_h (hosc_G h hh) dS2
        have hgap_g : |empiricalExpectation dS2 g - ∫ z, g z ∂P_S| ≤
            empiricalSupDiscrepancy P_S 𝒢 dS2 :=
          le_csSup hbd_disc (mem_image_of_mem _ hg_mem)
        have hemp_diff : |empiricalExpectation dS2 g - α_cov| ≤ 1 / (m : ℝ) := by
          have hlo : α_cov ≤ empiricalExpectation dS2 g := by
            simpa only [g, c, resSq_zero] using hsand.2.1
          have hhi : empiricalExpectation dS2 g ≤ α_cov + 1 / (m : ℝ) := by
            simpa only [g, c, resSq_zero] using hsand.2.2
          exact abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity], by linarith⟩
        rw [mem_ofPred_eq, show P_S.real {z : β × ℝ | lamStar * (fInit z.1 + δ) ≤ z.2 ^ 2} - α_cov =
            (∫ z, g z ∂P_S - empiricalExpectation dS2 g) + (empiricalExpectation dS2 g - α_cov) by
          rw [hint_g]; ring]
        calc |(∫ z, g z ∂P_S - empiricalExpectation dS2 g) + (empiricalExpectation dS2 g - α_cov)|
            ≤ |∫ z, g z ∂P_S - empiricalExpectation dS2 g| +
                |empiricalExpectation dS2 g - α_cov| := abs_add_le _ _
          _ = |empiricalExpectation dS2 g - ∫ z, g z ∂P_S| +
                |empiricalExpectation dS2 g - α_cov| := by rw [abs_sub_comm]
          _ ≤ (96 / √(m : ℝ) + √(t / (2 * (m : ℝ)))) + 1 / (m : ℝ) :=
              add_le_add (hgap_g.trans hdisc_le) hemp_diff
          _ = 1 / (m : ℝ) + 96 / √(m : ℝ) + √(t / (2 * (m : ℝ))) := by ring
  have hbad_le : Pm.real (Bad_rad ∪ N_bad) ≤ Real.exp (-t) := by
    calc Pm.real (Bad_rad ∪ N_bad) ≤ Pm.real Bad_rad + Pm.real N_bad := measureReal_union_le _ _
      _ = Pm.real Bad_rad := by simp [measureReal_def, hN_null]
      _ ≤ Real.exp (-t) := hpac
  have h1 : 1 ≤ Pm.real Good + Pm.real (Bad_rad ∪ N_bad) :=
    (probReal_univ (μ := Pm)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

/-- Deterministic transport perturbation bound for $T_2$ (`Appendix.tex:555-565`): under
`IsTransportShift P_S P_T T₀` and `HasCondSqLipschitzCDF P_S κ G`, for any `L_ℱ`-Lipschitz
measurable `fInit` with `0 ≤ fInit x + δ` and any `lam ≥ 0`,
$|\mathbb{P}_T(Y^2 \ge \lambda (f_{\mathrm{init}}(\hat{T}_0(X)) + \delta)) -
\mathbb{P}_T(Y^2 \ge \lambda (f_{\mathrm{init}}(T_0(X)) + \delta))| \le
\lambda G L_{\mathcal{F}} \mathbb{E}_T[d(\hat{T}_0(X), T_0(X))]$. -/
theorem thm_OT_alpha_T2_bound {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β]
    [MeasurableSpace β] {P_S : Measure (β × ℝ)} {P_T : Measure (α × ℝ)} {T₀ THat : α → β}
    (hshift : IsTransportShift P_S P_T T₀) {κ : Kernel β ℝ} {G : ℝ}
    (hκ : HasCondSqLipschitzCDF P_S κ G) (hG : 0 ≤ G) (hTHat : Measurable THat)
    (hdist_int : Integrable (fun z : α × ℝ ↦ dist (THat z.1) (T₀ z.1)) P_T)
    {fInit : β → ℝ} (hf : Measurable fInit) {δ L_ℱ lam : ℝ}
    (hc_nn : ∀ x, 0 ≤ fInit x + δ) (hlip : ∀ x y, |fInit x - fInit y| ≤ L_ℱ * dist x y)
    (hlam : 0 ≤ lam) :
    |P_T.real {z : α × ℝ | lam * (fInit (THat z.1) + δ) ≤ z.2 ^ 2} -
      P_T.real {z : α × ℝ | lam * (fInit (T₀ z.1) + δ) ≤ z.2 ^ 2}| ≤
      lam * G * L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T := by
  have hsurv_S := hκ.abs_survival_sub_le
  rcases (hasCondSqLipschitzCDF_def P_S κ G).mp hκ with ⟨_, hκ_comp, _⟩
  rcases (isTransportShift_def P_S P_T T₀).mp hshift with
    ⟨_, hPT_prob, hT₀, κ', _, hmarg, hS', hT'⟩
  have : IsProbabilityMeasure P_T := hPT_prob
  have hκ_eq : κ' =ᵐ[P_S.map Prod.fst] κ := Kernel.ae_eq_of_compProd_eq (hS'.symm.trans hκ_comp)
  have hκ_T : ∀ᵐ z ∂P_T, κ' (T₀ z.1) = κ (T₀ z.1) :=
    ae_of_ae_map measurable_fst.aemeasurable (ae_of_ae_map hT₀.aemeasurable (hmarg.symm ▸ hκ_eq))
  have hsurv_T : ∀ᵐ z ∂P_T, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |(κ (T₀ z.1)).real {y : ℝ | a ≤ y ^ 2} - (κ (T₀ z.1)).real {y : ℝ | b ≤ y ^ 2}| ≤
        G * |a - b| :=
    ae_of_ae_map measurable_fst.aemeasurable (ae_of_ae_map hT₀.aemeasurable (hmarg.symm ▸ hsurv_S))
  have hm_r_of : ∀ (h : α → ℝ), Measurable h →
      Measurable (fun x : α ↦ (κ' (T₀ x)).real {y : ℝ | h x ≤ y ^ 2}) := fun h hh ↦ by
    let E : Set (α × ℝ) := {z : α × ℝ | h z.1 ≤ z.2 ^ 2}
    have hE : MeasurableSet E :=
      measurableSet_le (hh.comp measurable_fst) (measurable_snd.pow_const 2)
    have hm_k : Measurable (fun x : α ↦ (κ'.comap T₀ hT₀) x (Prod.mk x ⁻¹' E)) :=
      Kernel.measurable_kernel_prodMk_left hE
    have heq : (fun x : α ↦ (κ' (T₀ x)).real {y : ℝ | h x ≤ y ^ 2}) =
        fun x : α ↦ ((κ'.comap T₀ hT₀) x (Prod.mk x ⁻¹' E)).toReal := by
      funext x; rw [Kernel.comap_apply, measureReal_def]; rfl
    rw [heq]; exact hm_k.ennreal_toReal
  have hprob_eq : ∀ (h : α → ℝ), Measurable h →
      P_T.real {z : α × ℝ | h z.1 ≤ z.2 ^ 2} =
        ∫ z, (κ' (T₀ z.1)).real {y : ℝ | h z.1 ≤ y ^ 2} ∂P_T := fun h hh ↦ by
    let E : Set (α × ℝ) := {z : α × ℝ | h z.1 ≤ z.2 ^ 2}
    have hE : MeasurableSet E :=
      measurableSet_le (hh.comp measurable_fst) (measurable_snd.pow_const 2)
    have hm_k : Measurable (fun x : α ↦ (κ'.comap T₀ hT₀) x (Prod.mk x ⁻¹' E)) :=
      Kernel.measurable_kernel_prodMk_left hE
    have htr : ∫ x, ((κ'.comap T₀ hT₀) x (Prod.mk x ⁻¹' E)).toReal ∂(P_T.map Prod.fst) =
        (∫⁻ x, (κ'.comap T₀ hT₀) x (Prod.mk x ⁻¹' E) ∂(P_T.map Prod.fst)).toReal :=
      integral_toReal hm_k.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)
    calc P_T.real E
        = ((P_T.map Prod.fst ⊗ₘ κ'.comap T₀ hT₀) E).toReal := by rw [measureReal_def, ← hT']
      _ = ∫ x, ((κ'.comap T₀ hT₀) x (Prod.mk x ⁻¹' E)).toReal ∂(P_T.map Prod.fst) := by
          rw [Measure.compProd_apply hE, ← htr]
      _ = ∫ x, (κ' (T₀ x)).real {y : ℝ | h x ≤ y ^ 2} ∂(P_T.map Prod.fst) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only; rw [Kernel.comap_apply, measureReal_def]; rfl)
      _ = ∫ z, (κ' (T₀ z.1)).real {y : ℝ | h z.1 ≤ y ^ 2} ∂P_T :=
          integral_map measurable_fst.aemeasurable (hm_r_of h hh).aestronglyMeasurable
  let h₁ : α → ℝ := fun x ↦ lam * (fInit (THat x) + δ)
  let h₂ : α → ℝ := fun x ↦ lam * (fInit (T₀ x) + δ)
  have hh₁ : Measurable h₁ := measurable_const.mul ((hf.comp hTHat).add measurable_const)
  have hh₂ : Measurable h₂ := measurable_const.mul ((hf.comp hT₀).add measurable_const)
  have hint_fn : ∀ (h : α → ℝ), Measurable h →
      Integrable (fun z : α × ℝ ↦ (κ' (T₀ z.1)).real {y : ℝ | h z.1 ≤ y ^ 2}) P_T := fun h hh ↦
    Integrable.of_bound ((hm_r_of h hh).comp measurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [hprob_eq h₁ hh₁, hprob_eq h₂ hh₂, ← integral_sub (hint_fn h₁ hh₁) (hint_fn h₂ hh₂)]
  calc |∫ z, ((κ' (T₀ z.1)).real {y : ℝ | h₁ z.1 ≤ y ^ 2} -
          (κ' (T₀ z.1)).real {y : ℝ | h₂ z.1 ≤ y ^ 2}) ∂P_T|
      ≤ ∫ z, |(κ' (T₀ z.1)).real {y : ℝ | h₁ z.1 ≤ y ^ 2} -
          (κ' (T₀ z.1)).real {y : ℝ | h₂ z.1 ≤ y ^ 2}| ∂P_T := abs_integral_le_integral_abs
    _ ≤ ∫ z, (lam * G * L_ℱ) * dist (THat z.1) (T₀ z.1) ∂P_T := by
        refine integral_mono_ae ((hint_fn h₁ hh₁).sub (hint_fn h₂ hh₂)).abs
          (hdist_int.const_mul _) ?_
        filter_upwards [hκ_T, hsurv_T] with z hz_k hz_s
        rw [hz_k]
        calc |(κ (T₀ z.1)).real {y : ℝ | h₁ z.1 ≤ y ^ 2} -
                (κ (T₀ z.1)).real {y : ℝ | h₂ z.1 ≤ y ^ 2}|
            ≤ G * |h₁ z.1 - h₂ z.1| :=
              hz_s (h₁ z.1) (h₂ z.1) (mul_nonneg hlam (hc_nn (THat z.1)))
                (mul_nonneg hlam (hc_nn (T₀ z.1)))
          _ = G * (lam * |fInit (THat z.1) - fInit (T₀ z.1)|) := by
              congr 1
              rw [show h₁ z.1 - h₂ z.1 = lam * (fInit (THat z.1) - fInit (T₀ z.1)) by
                dsimp [h₁, h₂]; ring, abs_mul, abs_of_nonneg hlam]
          _ ≤ G * (lam * (L_ℱ * dist (THat z.1) (T₀ z.1))) := by
              gcongr; exact hlip (THat z.1) (T₀ z.1)
          _ = (lam * G * L_ℱ) * dist (THat z.1) (T₀ z.1) := by ring
    _ = lam * G * L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T := integral_const_mul _ _

private lemma ot_alpha_const_arith {m : ℕ} (hm2 : 2 ≤ m) :
    1 / (m : ℝ) + 96 / √(m : ℝ) + √(10 * Real.log ((2 * m : ℕ) : ℝ) / (2 * (m : ℝ))) ≤
      150 * √(Real.log ((2 * m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have h2m_eq : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * (m : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  have hinv_m_le : 1 / (m : ℝ) ≤ 1 / √(m : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm_pos)
      ((Real.sqrt_le_sqrt (by nlinarith : (m : ℝ) ≤ (m : ℝ) ^ 2)).trans_eq (Real.sqrt_sq hm_pos.le))
  have hsqrt_rel : 1 / √(m : ℝ) = √2 * √(1 / (2 * (m : ℝ))) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hm_pos).ne']
  have hsq2_le : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hsq10_le : √(10 : ℝ) ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
  have hbase_le : √(1 / (2 * (m : ℝ))) ≤ √(Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_ge1 h2m_pos.le)
  rw [h2m_eq, show √(10 * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) =
      √10 * √(Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) by
    rw [show 10 * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)) =
        10 * (Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)]]
  have h96 : 96 / √(m : ℝ) = 96 * (1 / √(m : ℝ)) := by ring
  have h97 : 1 / (m : ℝ) + 96 / √(m : ℝ) ≤ 97 * (1 / √(m : ℝ)) := by linarith
  have h97' : 97 * (1 / √(m : ℝ)) ≤ 146 * √(Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) := by
    rw [hsqrt_rel]
    have hmul1 : 97 * (√2 * √(1 / (2 * (m : ℝ)))) ≤ 97 * ((3 / 2) * √(1 / (2 * (m : ℝ)))) := by
      gcongr
    have hmul2 : 97 * ((3 / 2) * √(1 / (2 * (m : ℝ)))) ≤ 146 * √(1 / (2 * (m : ℝ))) := by
      linarith [Real.sqrt_nonneg (1 / (2 * (m : ℝ)))]
    exact hmul1.trans (hmul2.trans (mul_le_mul_of_nonneg_left hbase_le (by norm_num)))
  have h4 : √10 * √(Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) ≤
      4 * √(Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) :=
    mul_le_mul_of_nonneg_right hsq10_le (Real.sqrt_nonneg _)
  linarith

private lemma exp_neg_ten_log_eq_rpow {n : ℕ} (hn : 0 < n) :
    Real.exp (-(10 * Real.log (n : ℝ))) = (n : ℝ) ^ (-10 : ℝ) := by
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn)]; congr 1; ring

private lemma chernoff_le_rpow_neg_ten {m : ℕ} {α_cov p : ℝ}
    (hp_nn : 0 ≤ p) (hp_half : p ≤ α_cov / 2) (hα_pos : 0 < α_cov)
    (hsize : 60 * Real.log ((2 * m : ℕ) : ℝ) ≤ (m : ℝ) * α_cov) (hm : 0 < m) :
    Real.exp (-(m : ℝ) * (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3)) ≤
      ((2 * m : ℕ) : ℝ) ^ (-10 : ℝ) := by
  rw [← exp_neg_ten_log_eq_rpow (by omega : 0 < 2 * m)]
  refine Real.exp_le_exp.mpr ?_
  have hratio : 3 * α_cov / 16 ≤ (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3) := by
    calc 3 * α_cov / 16 = (α_cov / 2) ^ 2 / (4 * α_cov / 3) := by field_simp [hα_pos.ne']; ring
      _ ≤ (α_cov - p) ^ 2 / (4 * α_cov / 3) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log ((2 * m : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m))
  have h10_le : 10 * Real.log ((2 * m : ℕ) : ℝ) ≤ (m : ℝ) * (3 * α_cov / 16) := by
    linarith [show (m : ℝ) * (3 * α_cov / 16) = (3 / 16) * ((m : ℝ) * α_cov) by ring]
  have hprod_ge := h10_le.trans (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg m))
  rw [show -(m : ℝ) * (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3) =
      -((m : ℝ) * ((α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3))) by ring]
  linarith

/-- Conditional Theorem `thm:OT_alpha` (general form retaining the explicit $\hat{\lambda}(\alpha)$
factor on the transport error term): for fixed `fInit` and $n_S = 2 m$ ($m \ge 2$), with
probability at least $1 - n_S^{-10}$ over $\mathcal{D}_{S,2}$,
$|\mathbb{P}_T(Y^2 \ge \hat{\lambda}(\alpha)(f_{\mathrm{init}}(\hat{T}_0(X)) + \delta)) - \alpha|
\le 150 \sqrt{\log n_S / n_S} +
\hat{\lambda}(\alpha) G L_{\mathcal{F}} \mathbb{E}_T[d(\hat{T}_0(X), T_0(X))]$. -/
theorem thm_OT_alpha_cond {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β]
    [MeasurableSpace β] {P_S : Measure (β × ℝ)} {P_T : Measure (α × ℝ)} {T₀ THat : α → β}
    (hshift : IsTransportShift P_S P_T T₀) {κ : Kernel β ℝ} {G : ℝ}
    (hκ : HasCondSqLipschitzCDF P_S κ G) (hG : 0 ≤ G) (hTHat : Measurable THat)
    (hdist_int : Integrable (fun z : α × ℝ ↦ dist (THat z.1) (T₀ z.1)) P_T)
    {m : ℕ} (hm2 : 2 ≤ m) {fInit : β → ℝ} (hf : Measurable fInit)
    {δ L_ℱ α_cov : ℝ} (hc_pos : ∀ x, 0 < fInit x + δ)
    (hlip : ∀ x y, |fInit x - fInit y| ≤ L_ℱ * dist x y)
    (hα_nn : 0 ≤ α_cov) (hα_lt : α_cov < 1) :
    let n_S : ℕ := 2 * m
    1 - (n_S : ℝ) ^ (-10 : ℝ) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS2 : Fin m → β × ℝ |
          |P_T.real {z : α × ℝ |
              alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 * (fInit (THat z.1) + δ) ≤
                z.2 ^ 2} - α_cov| ≤
            150 * √(Real.log (n_S : ℝ) / (n_S : ℝ)) +
              alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 * G * L_ℱ *
                ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T} := by
  intro n_S
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have ht_nn : 0 ≤ 10 * Real.log (n_S : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n_S)))
  have hT1 := thm_OT_alpha_T1_bound hκ (by omega : 0 < m) hf hc_pos hα_nn hα_lt ht_nn
  rw [exp_neg_ten_log_eq_rpow (by omega : 0 < n_S)] at hT1
  refine hT1.trans (measureReal_mono fun dS2 hdS2 ↦ ?_)
  let lamStar : ℝ := alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2
  have hlam_nn : 0 ≤ lamStar := alg2ShrinkageLevel_nonneg _ _ _ _ _
  have hE_S : MeasurableSet {z : β × ℝ | lamStar * (fInit z.1 + δ) ≤ z.2 ^ 2} :=
    measurableSet_le (measurable_const.mul ((hf.comp measurable_fst).add measurable_const))
      (measurable_snd.pow_const 2)
  have htrans_prob : P_T.real {z : α × ℝ | lamStar * (fInit (T₀ z.1) + δ) ≤ z.2 ^ 2} =
      P_S.real {z : β × ℝ | lamStar * (fInit z.1 + δ) ≤ z.2 ^ 2} :=
    hshift.measureReal_comp_transport hE_S
  have hT2 := thm_OT_alpha_T2_bound hshift hκ hG hTHat hdist_int hf (fun x ↦ (hc_pos x).le) hlip
    hlam_nn
  let pHat := P_T.real {z : α × ℝ | lamStar * (fInit (THat z.1) + δ) ≤ z.2 ^ 2}
  let pZero := P_T.real {z : α × ℝ | lamStar * (fInit (T₀ z.1) + δ) ≤ z.2 ^ 2}
  have htri : |pHat - α_cov| ≤ |pHat - pZero| +
      |P_S.real {z : β × ℝ | lamStar * (fInit z.1 + δ) ≤ z.2 ^ 2} - α_cov| := by
    rw [← htrans_prob, show pHat - α_cov = (pHat - pZero) + (pZero - α_cov) by ring]
    exact abs_add_le _ _
  rw [mem_ofPred_eq] at hdS2 ⊢; linarith [ot_alpha_const_arith hm2]

/-- Conditional Theorem `thm:OT_alpha` with $\hat{\lambda}(\alpha) \le 1$ absorbed via
`lem_lambda_less_1_cond_prob_universal`: when the outer tail probability satisfies
$p \le \alpha_{\mathrm{cov}} / 2$ and $60 \log n_S \le m \alpha_{\mathrm{cov}}$ ($n_S = 2m$,
$m \ge 2$), with probability at least $1 - 2 n_S^{-10}$ over $\mathcal{D}_{S,2}$,
$|\mathbb{P}_T(Y^2 \ge \hat{\lambda}(\alpha)(f_{\mathrm{init}}(\hat{T}_0(X)) + \delta)) - \alpha|
\le 150 \sqrt{\log n_S / n_S} + G L_{\mathcal{F}} \mathbb{E}_T[d(\hat{T}_0(X), T_0(X))]$. -/
theorem thm_OT_alpha_cond_of_small_tail {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β]
    [MeasurableSpace β] {P_S : Measure (β × ℝ)} {P_T : Measure (α × ℝ)} {T₀ THat : α → β}
    (hshift : IsTransportShift P_S P_T T₀) {κ : Kernel β ℝ} {G : ℝ}
    (hκ : HasCondSqLipschitzCDF P_S κ G) (hG : 0 ≤ G) (hTHat : Measurable THat)
    (hdist_int : Integrable (fun z : α × ℝ ↦ dist (THat z.1) (T₀ z.1)) P_T)
    {m : ℕ} (hm2 : 2 ≤ m) {fInit : β → ℝ} (hf : Measurable fInit)
    {δ L_ℱ α_cov : ℝ} (hc_pos : ∀ x, 0 < fInit x + δ)
    (hlip : ∀ x y, |fInit x - fInit y| ≤ L_ℱ * dist x y) (hL : 0 ≤ L_ℱ)
    (hα_pos : 0 < α_cov) (hα_lt : α_cov < 1)
    (hp_small : P_S.real {z : β × ℝ | fInit z.1 + δ ≤ z.2 ^ 2} ≤ α_cov / 2)
    (hsize : 60 * Real.log ((2 * m : ℕ) : ℝ) ≤ (m : ℝ) * α_cov) :
    let n_S : ℕ := 2 * m
    1 - 2 * (n_S : ℝ) ^ (-10 : ℝ) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS2 : Fin m → β × ℝ |
          |P_T.real {z : α × ℝ |
              alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 * (fInit (THat z.1) + δ) ≤
                z.2 ^ 2} - α_cov| ≤
            150 * √(Real.log (n_S : ℝ) / (n_S : ℝ)) +
              G * L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T} := by
  intro n_S
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  let Pm : Measure (Fin m → β × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  have hm : 0 < m := by omega
  have hcond := thm_OT_alpha_cond hshift hκ hG hTHat hdist_int hm2 hf hc_pos hlip
    hα_pos.le hα_lt
  have hlam_gt := (lem_lambda_less_1_cond_prob_universal hm hf (by linarith)).trans
    (chernoff_le_rpow_neg_ten measureReal_nonneg hp_small hα_pos hsize hm)
  let A : Set (Fin m → β × ℝ) := {dS2 |
    |P_T.real {z : α × ℝ |
        alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 * (fInit (THat z.1) + δ) ≤
          z.2 ^ 2} - α_cov| ≤
      150 * √(Real.log (n_S : ℝ) / (n_S : ℝ)) +
        alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 * G * L_ℱ *
          ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T}
  let B : Set (Fin m → β × ℝ) := {dS2 | 1 < alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2}
  let C : Set (Fin m → β × ℝ) := {dS2 |
    |P_T.real {z : α × ℝ |
        alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 * (fInit (THat z.1) + δ) ≤
          z.2 ^ 2} - α_cov| ≤
      150 * √(Real.log (n_S : ℝ) / (n_S : ℝ)) + G * L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T}
  have hsub : A ⊆ C ∪ B := fun dS2 hdS2 ↦ by
    by_cases hgt : dS2 ∈ B
    · exact Or.inr hgt
    · refine Or.inl ?_
      have hlam_le : alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 ≤ 1 := not_lt.mp hgt
      have hdist_nn : 0 ≤ ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T := integral_nonneg fun _ ↦ dist_nonneg
      have hmul_le : alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 * G * L_ℱ *
          ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T ≤ G * L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T := by
        calc alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 * G * L_ℱ *
              ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T
            = alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2 *
                (G * L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T) := by ring
          _ ≤ 1 * (G * L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T) :=
              mul_le_mul_of_nonneg_right hlam_le (by positivity)
          _ = G * L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T := one_mul _
      rw [mem_ofPred_eq] at hdS2 ⊢; linarith
  have hPm_le : Pm.real A ≤ Pm.real C + Pm.real B :=
    (measureReal_mono hsub).trans (measureReal_union_le C B)
  linarith

/-- Full joint Theorem `thm:OT_alpha` (`OT_2.tex:111-125`, `Appendix.tex:499-565`): for any
jointly measurable Step 1 minimizer selector `fInit` (minimizing almost surely under `P_S^m`),
under `IsTransportShift P_S P_T T₀`, `HasCondSqLipschitzCDF P_S κ G`, `B_ℱ`-bounded `L_ℱ`-Lipschitz
`ℱ`, and sample size $n_S = 2 m$ ($m \ge 2$) satisfying the Rademacher and logarithmic regimes
$(4 / \delta) \mathcal{R}_{n_S}(\mathcal{F}) + \sqrt{10 \log n_S / n_S} \le \alpha / 2$ and
$60 \log n_S \le m \alpha$, with joint probability at least $1 - 3 n_S^{-10}$ over
$(\mathcal{D}_{S,1}, \mathcal{D}_{S,2})$,
$|\mathbb{P}_T(Y^2 \ge \hat{\lambda}(\alpha)(\hat{f}_{\mathrm{init}}(\hat{T}_0(X)) + \delta)) -
\alpha| \le 150 \sqrt{\log n_S / n_S} + G L_{\mathcal{F}} \mathbb{E}_T[d(\hat{T}_0(X), T_0(X))]$.
-/
theorem thm_OT_alpha_joint {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β]
    [MeasurableSpace β] {P_S : Measure (β × ℝ)} {P_T : Measure (α × ℝ)} {T₀ THat : α → β}
    (hshift : IsTransportShift P_S P_T T₀) {κ : Kernel β ℝ} {G : ℝ}
    (hκ : HasCondSqLipschitzCDF P_S κ G) (hG : 0 ≤ G) (hTHat : Measurable THat)
    (hdist_int : Integrable (fun z : α × ℝ ↦ dist (THat z.1) (T₀ z.1)) P_T)
    {m : ℕ} (hm2 : 2 ≤ m) {ℱ : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B_ℱ L_ℱ δ α_cov : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ)
    (hlip : ∀ f ∈ ℱ, ∀ x y, |f x - f y| ≤ L_ℱ * dist x y) (hL : 0 ≤ L_ℱ)
    (hδ : 0 < δ) (hα_pos : 0 < α_cov) (hα_lt : α_cov < 1)
    {fInit : (Fin m → β × ℝ) → β → ℝ}
    (hf_joint : Measurable (fun p : (Fin m → β × ℝ) × β ↦ fInit p.1 p.2))
    (hf_nn : ∀ dS1 x, 0 ≤ fInit dS1 x)
    (hf_min : ∀ᵐ dS1 ∂(Measure.pi fun _ : Fin m ↦ P_S),
      IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 (fInit dS1))
    (hrad_small : (4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ +
        √(10 * Real.log ((2 * m : ℕ) : ℝ) / (2 * (m : ℝ))) ≤ α_cov / 2)
    (hsize : 60 * Real.log ((2 * m : ℕ) : ℝ) ≤ (m : ℝ) * α_cov) :
    let n_S : ℕ := 2 * m
    let Pm := Measure.pi fun _ : Fin m ↦ P_S
    1 - 3 * (n_S : ℝ) ^ (-10 : ℝ) ≤
      (Pm.prod Pm).real
        {p : (Fin m → β × ℝ) × (Fin m → β × ℝ) |
          |P_T.real {z : α × ℝ |
              alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov (fInit p.1) p.2 *
                (fInit p.1 (THat z.1) + δ) ≤ z.2 ^ 2} - α_cov| ≤
            150 * √(Real.log (n_S : ℝ) / (n_S : ℝ)) +
              G * L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T} := by
  intro n_S Pm
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have hm : 0 < m := by omega
  have hn_pos : 0 < n_S := by omega
  let rhs : ℝ := 150 * √(Real.log (n_S : ℝ) / (n_S : ℝ)) +
    G * L_ℱ * ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T
  let Good : Set ((Fin m → β × ℝ) × (Fin m → β × ℝ)) :=
    {p | |P_T.real {z : α × ℝ |
        alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov (fInit p.1) p.2 *
          (fInit p.1 (THat z.1) + δ) ≤ z.2 ^ 2} - α_cov| ≤ rhs}
  have hGood_meas : MeasurableSet Good := by
    have hlam_meas : Measurable (fun p : (Fin m → β × ℝ) × (Fin m → β × ℝ) ↦
        alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov (fInit p.1) p.2) :=
      measurable_alg2ShrinkageLevel_joint hf_joint hδ.le hf_nn α_cov
    have hE_prod : MeasurableSet {q : ((Fin m → β × ℝ) × (Fin m → β × ℝ)) × (α × ℝ) |
        alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov (fInit q.1.1) q.1.2 *
          (fInit q.1.1 (THat q.2.1) + δ) ≤ q.2.2 ^ 2} := by
      have hf_q : Measurable (fun q : ((Fin m → β × ℝ) × (Fin m → β × ℝ)) × (α × ℝ) ↦
          fInit q.1.1 (THat q.2.1)) :=
        hf_joint.comp ((measurable_fst.comp measurable_fst).prodMk
          (hTHat.comp (measurable_fst.comp measurable_snd)))
      exact measurableSet_le ((hlam_meas.comp measurable_fst).mul (hf_q.add measurable_const))
        ((measurable_snd.comp measurable_snd).pow_const 2)
    exact (continuous_abs.measurable.comp
      (((measurable_measure_prodMk_left hE_prod).ennreal_toReal).sub measurable_const))
        measurableSet_Iic
  let G₁ : Set (Fin m → β × ℝ) :=
    {dS1 | P_S.real {z : β × ℝ | fInit dS1 z.1 + δ ≤ z.2 ^ 2} ≤ α_cov / 2}
  have hG₁_meas : MeasurableSet G₁ := by
    have hS_meas : MeasurableSet {q : (Fin m → β × ℝ) × (β × ℝ) |
        fInit q.1 q.2.1 + δ ≤ q.2.2 ^ 2} :=
      measurableSet_le
        ((hf_joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
          measurable_const)
        ((measurable_snd.comp measurable_snd).pow_const 2)
    exact (measurable_measure_prodMk_left hS_meas).ennreal_toReal measurableSet_Iic
  have ht_nn : 0 ≤ 10 * Real.log (n_S : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n_S)))
  have hG₁_ge : 1 - (n_S : ℝ) ^ (-10 : ℝ) ≤ Pm.real G₁ := by
    let N_min : Set (Fin m → β × ℝ) :=
      {dS1 | ¬ IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 (fInit dS1)}
    have hN_null : Pm N_min = 0 := ae_iff.mp hf_min
    have h1 : 1 - Real.exp (-(10 * Real.log (n_S : ℝ))) ≤ Pm.real {dS1 : Fin m → β × ℝ |
        ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
          P_S.real {z : β × ℝ | fHat z.1 + δ ≤ z.2 ^ 2} ≤
            (4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ +
              √(10 * Real.log (n_S : ℝ) / (2 * (m : ℝ)))} :=
      lem_lambda_less_1_tail_bound (P_S := P_S) hm hsep hmeas hbdd hδ ht_nn
    rw [exp_neg_ten_log_eq_rpow hn_pos] at h1
    have hsub : {dS1 : Fin m → β × ℝ | ∀ fHat, IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 fHat →
        P_S.real {z : β × ℝ | fHat z.1 + δ ≤ z.2 ^ 2} ≤
          (4 / δ) * paperRademacher (2 * m) (P_S.map Prod.fst) ℱ +
            √(10 * Real.log (n_S : ℝ) / (2 * (m : ℝ)))} ⊆ G₁ ∪ N_min := fun dS1 hd ↦ by
      by_cases h : IsAlg2Step1Minimizer (fun _ ↦ 0) ℱ dS1 (fInit dS1)
      · exact Or.inl ((hd _ h).trans hrad_small)
      · exact Or.inr h
    exact h1.trans ((measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans_eq (by simp [measureReal_def, hN_null])))
  have hcompl_le : (Pm.prod Pm).real Goodᶜ ≤ 3 * (n_S : ℝ) ^ (-10 : ℝ) := by
    have hsplit : (Pm.prod Pm).real Goodᶜ ≤
        (Pm.prod Pm).real (Goodᶜ ∩ (G₁ ×ˢ univ)) + (Pm.prod Pm).real (G₁ᶜ ×ˢ univ) :=
      (measureReal_mono fun p hp ↦
        if h1 : p.1 ∈ G₁ then Or.inl ⟨hp, h1, trivial⟩ else Or.inr ⟨h1, trivial⟩).trans
        (measureReal_union_le _ _)
    have hterm2 : (Pm.prod Pm).real (G₁ᶜ ×ˢ univ) ≤ (n_S : ℝ) ^ (-10 : ℝ) := by
      rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
        measureReal_compl hG₁_meas, probReal_univ]; linarith
    have hterm1 : (Pm.prod Pm).real (Goodᶜ ∩ (G₁ ×ˢ univ)) ≤ 2 * (n_S : ℝ) ^ (-10 : ℝ) := by
      refine measureReal_prod_le_of_ae_slice_le
        (hGood_meas.compl.inter (hG₁_meas.prod MeasurableSet.univ)) (by positivity) ?_
      filter_upwards [hf_min] with dS1 hmin
      by_cases hd : dS1 ∈ G₁
      · have hslice_eq : {dS2 : Fin m → β × ℝ | (dS1, dS2) ∈ Goodᶜ ∩ (G₁ ×ˢ univ)} =
            {dS2 : Fin m → β × ℝ | (dS1, dS2) ∈ Good}ᶜ := by ext dS2; simp [hd]
        have hslice_meas : MeasurableSet {dS2 : Fin m → β × ℝ | (dS1, dS2) ∈ Good} :=
          hGood_meas.preimage measurable_prodMk_left
        rw [hslice_eq, measureReal_compl hslice_meas, probReal_univ]
        have hf_mem : fInit dS1 ∈ ℱ := ((isAlg2Step1Minimizer_def _ _ _ _).mp hmin).1
        have hcond : 1 - 2 * (n_S : ℝ) ^ (-10 : ℝ) ≤
            Pm.real {dS2 : Fin m → β × ℝ | (dS1, dS2) ∈ Good} :=
          thm_OT_alpha_cond_of_small_tail hshift hκ hG hTHat hdist_int hm2
            (hmeas _ hf_mem) (fun x ↦ add_pos_of_nonneg_of_pos (hf_nn dS1 x) hδ)
            (hlip _ hf_mem) hL hα_pos hα_lt hd hsize
        linarith
      · have hemp : {dS2 : Fin m → β × ℝ | (dS1, dS2) ∈ Goodᶜ ∩ (G₁ ×ˢ univ)} = ∅ := by
          ext dS2; simp [hd]
        rw [hemp, measureReal_empty]; positivity
    linarith
  rw [measureReal_compl hGood_meas, probReal_univ] at hcompl_le
  linarith

end CoverageOT

end

end Papers.arxiv_2405_10302
