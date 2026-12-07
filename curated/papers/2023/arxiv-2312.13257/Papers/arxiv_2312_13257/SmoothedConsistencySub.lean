module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.MEstimator.LogDensityStein
public import Papers.arxiv_2312_13257.Asymptotics
public import Papers.arxiv_2312_13257.Invariance

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Joint Jacobian Measurability, Noise Splitting, and Score Concentration

Supporting infrastructure for the smoothed Jacobian trace consistency proofs (`lm:diff_V` and
`lemma_vanishing`):
0. Joint Borel measurability and universal `[-n, n]` trace bounds for both unregularized and
   ridge-regularized residual score Jacobians (`measurable_unregJacobianTrace`,
   `measurable_ridgeJacobianTrace`, `abs_unregJacobianTrace_le`, `abs_ridgeJacobianTrace_le`),
   together with the independent smooth/nonsmooth noise splitting
   `measurePreserving_cgmtNoise_split`.
1. Score monotonicity (`lm_psi_increasing`) and log-density score
   norm concentration (`lem_phi_concentrates`).

## Main declarations

- `Papers.arxiv_2312_13257.measurable_jacobianTrace_of_isMinOn`,
  `Papers.arxiv_2312_13257.measurable_unregJacobianTrace`,
  `Papers.arxiv_2312_13257.measurable_ridgeMEstimator`,
  `Papers.arxiv_2312_13257.measurable_ridgeJacobianTrace`.
- `Papers.arxiv_2312_13257.abs_jacobianTrace_le_of_isMinOn`,
  `Papers.arxiv_2312_13257.abs_unregJacobianTrace_le`,
  `Papers.arxiv_2312_13257.abs_ridgeJacobianTrace_le`.
- `Papers.arxiv_2312_13257.measurePreserving_cgmtNoise_split_general`,
  `Papers.arxiv_2312_13257.measurePreserving_cgmtNoise_split`.
- `Papers.arxiv_2312_13257.lm_psi_increasing`,
  `Papers.arxiv_2312_13257.lem_phi_concentrates`.

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 1555–1740.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 0. Joint Measurability, Trace Bounds, and Noise-Splitting Infrastructure -/

section JointMeasurabilityAndSplitting

private lemma measurableSet_differentiableAt_with_param_measurable
    {α E E' : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [TopologicalSpace.SeparableSpace (E →L[ℝ] E')]
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E']
    {F : α → E → E'}
    (hFm : Measurable (Function.uncurry F))
    (hFc : ∀ a : α, Continuous (F a)) :
    MeasurableSet {p : α × E | DifferentiableAt ℝ (F p.1) p.2} := by
  obtain ⟨s_E, hsE_count, hsE_dense⟩ := TopologicalSpace.exists_countable_dense E
  obtain ⟨s_L, hsL_count, hsL_dense⟩ := TopologicalSpace.exists_countable_dense (E →L[ℝ] E')
  let A' (f : E → E') (L : E →L[ℝ] E') (r ε : ℝ) : Set E :=
    {x : E | ∀ y ∈ s_E, ∀ z ∈ s_E,
      dist y x < r / 2 → dist z x < r / 2 → ‖f z - f y - L (z - y)‖ ≤ ε * r}
  let D' (f : E → E') : Set E :=
    ⋂ e : ℕ, ⋃ m : ℕ, ⋂ p ≥ m, ⋂ q ≥ m, ⋃ L ∈ s_L,
      A' f L ((1 / 2 : ℝ) ^ p) ((1 / 2 : ℝ) ^ e) ∩
      A' f L ((1 / 2 : ℝ) ^ q) ((1 / 2 : ℝ) ^ e)
  have hA_of_A' : ∀ (f : E → E') (hf : Continuous f) (L : E →L[ℝ] E') {r ε : ℝ},
      0 < r → 0 < ε → ∀ {x : E}, x ∈ A' f L r ε →
        x ∈ FDerivMeasurableAux.A f L (r / 2) (3 * ε) := by
    intro f hf L r ε hr hε x hx
    refine ⟨r / 2, ⟨half_lt_self (half_pos hr), le_rfl⟩, fun y hy z hz ↦ ?_⟩
    have hle : ‖f z - f y - L (z - y)‖ ≤ ε * r := by
      by_contra hlt
      push Not at hlt
      let W : Set (E × E) :=
        (Metric.ball x (r / 2) ×ˢ Metric.ball x (r / 2)) ∩
          {p : E × E | ε * r < ‖f p.2 - f p.1 - L (p.2 - p.1)‖}
      have hW_open : IsOpen W := by
        refine (Metric.isOpen_ball.prod Metric.isOpen_ball).inter ?_
        have hcont : Continuous (fun p : E × E ↦ ‖f p.2 - f p.1 - L (p.2 - p.1)‖) :=
          ((hf.comp continuous_snd).sub (hf.comp continuous_fst) |>.sub
            (L.continuous.comp (continuous_snd.sub continuous_fst))).norm
        exact isOpen_lt continuous_const hcont
      obtain ⟨⟨u, v⟩, ⟨⟨hu_ball, hv_ball⟩, huv_lt⟩, hu_mem, hv_mem⟩ :=
        (hsE_dense.prod hsE_dense).inter_open_nonempty W hW_open ⟨(y, z), ⟨hy, hz⟩, hlt⟩
      have hu_dist : dist u x < r / 2 := Metric.mem_ball.mp hu_ball
      have hv_dist : dist v x < r / 2 := Metric.mem_ball.mp hv_ball
      exact absurd (hx u hu_mem v hv_mem hu_dist hv_dist) (not_le_of_gt huv_lt)
    have hlt' : ε * r < 3 * ε * (r / 2) := by nlinarith
    exact hle.trans_lt hlt'
  have hD'_eq : ∀ (f : E → E'), Continuous f →
      {x : E | DifferentiableAt ℝ f x} = D' f := by
    intro f hf
    ext x
    constructor
    · intro hdiff
      rw [mem_ofPred_eq] at hdiff
      simp only [D', mem_iInter, mem_iUnion, mem_inter_iff]
      intro e
      have hε : (0 : ℝ) < (1 / 2 : ℝ) ^ (e + 1) := by positivity
      obtain ⟨R, hR, hA⟩ := FDerivMeasurableAux.mem_A_of_differentiable hε hdiff
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hR (by norm_num : (1 : ℝ) / 2 < 1)
      obtain ⟨L₀, hL₀_ball, hL₀_mem⟩ :=
        Metric.dense_iff.mp hsL_dense (fderiv ℝ f x) ((1 / 2 : ℝ) ^ (e + 1)) hε
      refine ⟨m, fun p hp q hq ↦ ⟨L₀, hL₀_mem, ?_, ?_⟩⟩
      · intro y _ z _ hy hz
        have hp_lt : (1 / 2 : ℝ) ^ p < R :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hp).trans_lt hm
        obtain ⟨r', hr', hball⟩ := hA ((1 / 2 : ℝ) ^ p) ⟨by positivity, hp_lt⟩
        have h1 : ‖f z - f y - fderiv ℝ f x (z - y)‖ < (1 / 2 : ℝ) ^ (e + 1) * (1 / 2 : ℝ) ^ p :=
          hball y (Metric.mem_ball.mpr (hy.trans hr'.1)) z (Metric.mem_ball.mpr (hz.trans hr'.1))
        have hzy : ‖z - y‖ ≤ (1 / 2 : ℝ) ^ p := by
          rw [← dist_eq_norm]
          exact (dist_triangle_right z y x).trans (by linarith)
        have hL_diff : ‖L₀ - fderiv ℝ f x‖ ≤ (1 / 2 : ℝ) ^ (e + 1) := by
          rw [← dist_eq_norm]
          exact (Metric.mem_ball.mp hL₀_ball).le
        have h2 : ‖(L₀ - fderiv ℝ f x) (z - y)‖ ≤ (1 / 2 : ℝ) ^ (e + 1) * (1 / 2 : ℝ) ^ p :=
          ((L₀ - fderiv ℝ f x).le_opNorm _).trans
            (mul_le_mul hL_diff hzy (norm_nonneg _) (by positivity))
        calc ‖f z - f y - L₀ (z - y)‖
            = ‖(f z - f y - fderiv ℝ f x (z - y)) - (L₀ - fderiv ℝ f x) (z - y)‖ := by
              congr 1; simp only [sub_apply]; abel
          _ ≤ ‖f z - f y - fderiv ℝ f x (z - y)‖ + ‖(L₀ - fderiv ℝ f x) (z - y)‖ :=
              norm_sub_le _ _
          _ ≤ (1 / 2 : ℝ) ^ (e + 1) * (1 / 2 : ℝ) ^ p +
                (1 / 2 : ℝ) ^ (e + 1) * (1 / 2 : ℝ) ^ p := add_le_add h1.le h2
          _ = (1 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ p := by rw [pow_succ]; ring
      · intro y _ z _ hy hz
        have hq_lt : (1 / 2 : ℝ) ^ q < R :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq).trans_lt hm
        obtain ⟨r', hr', hball⟩ := hA ((1 / 2 : ℝ) ^ q) ⟨by positivity, hq_lt⟩
        have h1 : ‖f z - f y - fderiv ℝ f x (z - y)‖ < (1 / 2 : ℝ) ^ (e + 1) * (1 / 2 : ℝ) ^ q :=
          hball y (Metric.mem_ball.mpr (hy.trans hr'.1)) z (Metric.mem_ball.mpr (hz.trans hr'.1))
        have hzy : ‖z - y‖ ≤ (1 / 2 : ℝ) ^ q := by
          rw [← dist_eq_norm]
          exact (dist_triangle_right z y x).trans (by linarith)
        have hL_diff : ‖L₀ - fderiv ℝ f x‖ ≤ (1 / 2 : ℝ) ^ (e + 1) := by
          rw [← dist_eq_norm]
          exact (Metric.mem_ball.mp hL₀_ball).le
        have h2 : ‖(L₀ - fderiv ℝ f x) (z - y)‖ ≤ (1 / 2 : ℝ) ^ (e + 1) * (1 / 2 : ℝ) ^ q :=
          ((L₀ - fderiv ℝ f x).le_opNorm _).trans
            (mul_le_mul hL_diff hzy (norm_nonneg _) (by positivity))
        calc ‖f z - f y - L₀ (z - y)‖
            = ‖(f z - f y - fderiv ℝ f x (z - y)) - (L₀ - fderiv ℝ f x) (z - y)‖ := by
              congr 1; simp only [sub_apply]; abel
          _ ≤ ‖f z - f y - fderiv ℝ f x (z - y)‖ + ‖(L₀ - fderiv ℝ f x) (z - y)‖ :=
              norm_sub_le _ _
          _ ≤ (1 / 2 : ℝ) ^ (e + 1) * (1 / 2 : ℝ) ^ q +
                (1 / 2 : ℝ) ^ (e + 1) * (1 / 2 : ℝ) ^ q := add_le_add h1.le h2
          _ = (1 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ q := by rw [pow_succ]; ring
    · intro hxD'
      have hxD : x ∈ FDerivMeasurableAux.D f (Set.univ : Set (E →L[ℝ] E')) := by
        rw [FDerivMeasurableAux.D, mem_iInter]
        intro e
        have hx_e2 := mem_iInter.mp hxD' (e + 2)
        obtain ⟨m, hm⟩ := mem_iUnion.mp hx_e2
        simp only [mem_iUnion, mem_iInter, FDerivMeasurableAux.B, mem_inter_iff]
        refine ⟨m + 1, fun p hp q hq ↦ ?_⟩
        have hp' : m ≤ p - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (Nat.lt_succ_self m) hp)
        have hq' : m ≤ q - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (Nat.lt_succ_self m) hq)
        have hp_eq : p = (p - 1) + 1 := (Nat.succ_pred_eq_of_pos (lt_of_lt_of_le (Nat.succ_pos m)
          hp)).symm
        have hq_eq : q = (q - 1) + 1 := (Nat.succ_pred_eq_of_pos (lt_of_lt_of_le (Nat.succ_pos m)
          hq)).symm
        have hmpq := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hm (p - 1)) hp')
          (q - 1)) hq'
        obtain ⟨L, -, hLA⟩ := mem_iUnion₂.mp hmpq
        have hpow_p : (1 / 2 : ℝ) ^ (p - 1) / 2 = (1 / 2 : ℝ) ^ p := by
          nth_rw 2 [hp_eq]; rw [pow_succ]; ring
        have hpow_q : (1 / 2 : ℝ) ^ (q - 1) / 2 = (1 / 2 : ℝ) ^ q := by
          nth_rw 2 [hq_eq]; rw [pow_succ]; ring
        have he3 : (3 : ℝ) * (1 / 2 : ℝ) ^ (e + 2) ≤ (1 / 2 : ℝ) ^ e := by
          rw [pow_add]; norm_num
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) e]
        refine ⟨L, mem_univ L, ?_, ?_⟩
        · rw [← hpow_p]
          exact FDerivMeasurableAux.A_mono L _ he3
            (hA_of_A' f hf L (by positivity) (by positivity) hLA.1)
        · rw [← hpow_q]
          exact FDerivMeasurableAux.A_mono L _ he3
            (hA_of_A' f hf L (by positivity) (by positivity) hLA.2)
      have hres := FDerivMeasurableAux.D_subset_differentiable_set isComplete_univ hxD
      exact hres.1
  have heq : {p : α × E | DifferentiableAt ℝ (F p.1) p.2} =
      {p : α × E | p.2 ∈ D' (F p.1)} := by
    ext p
    exact Set.ext_iff.mp (hD'_eq (F p.1) (hFc p.1)) p.2
  rw [heq]
  have hset_eq : {p : α × E | p.2 ∈ D' (F p.1)} =
      ⋂ e : ℕ, ⋃ m : ℕ, ⋂ p ≥ m, ⋂ q ≥ m, ⋃ L ∈ s_L,
        {x : α × E | x.2 ∈ A' (F x.1) L ((1 / 2 : ℝ) ^ p) ((1 / 2 : ℝ) ^ e)} ∩
        {x : α × E | x.2 ∈ A' (F x.1) L ((1 / 2 : ℝ) ^ q) ((1 / 2 : ℝ) ^ e)} := by
    ext x
    simp [D']
  rw [hset_eq]
  refine MeasurableSet.iInter fun e ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.biUnion hsL_count fun L _ ↦ ?_
  have hA_meas : ∀ (r ε : ℝ),
      MeasurableSet {x : α × E | x.2 ∈ A' (F x.1) L r ε} := fun r ε ↦ by
    have hA_eq : {x : α × E | x.2 ∈ A' (F x.1) L r ε} =
        ⋂ y ∈ s_E, ⋂ z ∈ s_E,
          {x : α × E | dist y x.2 < r / 2}ᶜ ∪ {x : α × E | dist z x.2 < r / 2}ᶜ ∪
            {x : α × E | ‖F x.1 z - F x.1 y - L (z - y)‖ ≤ ε * r} := by
      ext x
      simp only [A', mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      constructor
      · intro hx y hy z hz
        by_cases hyx : dist y x.2 < r / 2
        · by_cases hzx : dist z x.2 < r / 2
          · exact Or.inr (hx y hy z hz hyx hzx)
          · exact Or.inl (Or.inr hzx)
        · exact Or.inl (Or.inl hyx)
      · intro hx y hy z hz hyx hzx
        rcases hx y hy z hz with (h1 | h2) | h3
        · exact absurd hyx h1
        · exact absurd hzx h2
        · exact h3
    rw [hA_eq]
    refine MeasurableSet.biInter hsE_count fun y _ ↦ MeasurableSet.biInter hsE_count fun z _ ↦ ?_
    have hm_y : Measurable (fun x : α × E ↦ dist y x.2) :=
      (continuous_const.dist continuous_id).measurable.comp measurable_snd
    have hm_z : Measurable (fun x : α × E ↦ dist z x.2) :=
      (continuous_const.dist continuous_id).measurable.comp measurable_snd
    have hm_Fy : Measurable (fun x : α × E ↦ F x.1 y) :=
      hFm.comp (measurable_fst.prodMk measurable_const)
    have hm_Fz : Measurable (fun x : α × E ↦ F x.1 z) :=
      hFm.comp (measurable_fst.prodMk measurable_const)
    have hm_diff : Measurable (fun x : α × E ↦ ‖F x.1 z - F x.1 y - L (z - y)‖) :=
      ((hm_Fz.sub hm_Fy).sub measurable_const).norm
    exact ((measurableSet_lt hm_y measurable_const).compl.union
      (measurableSet_lt hm_z measurable_const).compl).union
      (measurableSet_le hm_diff measurable_const)
  exact (hA_meas _ _).inter (hA_meas _ _)

private lemma measurable_fderiv_apply_with_param_measurable
    {α E E' : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [TopologicalSpace.SeparableSpace (E →L[ℝ] E')] [MeasurableSpace E'] [BorelSpace E']
    [SecondCountableTopology E']
    {F : α → E → E'}
    (hFm : Measurable (Function.uncurry F))
    (hFc : ∀ a : α, Continuous (F a)) (v : E) :
    Measurable (fun q : α × E ↦ fderiv ℝ (F q.1) q.2 v) := by
  classical
  let S : Set (α × E) := {q : α × E | DifferentiableAt ℝ (F q.1) q.2}
  have hS : MeasurableSet S :=
    measurableSet_differentiableAt_with_param_measurable hFm hFc
  let g : ℕ → α × E → E' := fun k q ↦
    if q ∈ S then ((k : ℝ) + 1) • (F q.1 (q.2 + ((k : ℝ) + 1)⁻¹ • v) - F q.1 q.2) else 0
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ by
    have hshift : Measurable (fun q : α × E ↦ q.2 + ((k : ℝ) + 1)⁻¹ • v) :=
      measurable_snd.add measurable_const
    have hF_shift : Measurable (fun q : α × E ↦ F q.1 (q.2 + ((k : ℝ) + 1)⁻¹ • v)) :=
      hFm.comp (measurable_fst.prodMk hshift)
    have hsmul : Measurable (fun q : α × E ↦
        ((k : ℝ) + 1) • (F q.1 (q.2 + ((k : ℝ) + 1)⁻¹ • v) - F q.1 q.2)) :=
      (hF_shift.sub hFm).const_smul ((k : ℝ) + 1)
    exact Measurable.ite hS hsmul measurable_const
  have htend : ∀ q : α × E, Tendsto (fun k : ℕ ↦ g k q) atTop (𝓝 (fderiv ℝ (F q.1) q.2 v)) :=
    fun q ↦ by
      by_cases hq : q ∈ S
      · have hdiff : DifferentiableAt ℝ (F q.1) q.2 := hq
        have hline : HasDerivAt (fun t : ℝ ↦ F q.1 (q.2 + t • v))
            (fderiv ℝ (F q.1) q.2 v) 0 := by
          have harg : HasDerivAt (fun t : ℝ ↦ q.2 + t • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q.2
          have hF0 : HasFDerivAt (F q.1) (fderiv ℝ (F q.1) q.2) (q.2 + (0 : ℝ) • v) := by
            simpa using hdiff.hasFDerivAt
          simpa [Function.comp_def] using hF0.comp_hasDerivAt 0 harg
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hline
        have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ one_div _)
            (Eventually.of_forall fun k ↦ inv_ne_zero (by positivity))
        have hlim := hslope.comp hseq
        refine hlim.congr fun k ↦ ?_
        dsimp only [Function.comp_def, g]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h), zero_add, zero_smul, add_zero, inv_inv]
      · have hnot : ¬ DifferentiableAt ℝ (F q.1) q.2 := hq
        simp only [g, ite_eq_right_iff.mpr (fun h ↦ absurd h hq),
          fderiv_zero_of_not_differentiableAt hnot]
        exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr htend)

/-- Joint Borel measurability of the Jacobian trace
`(G, ε) ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ) (ε' - G (hHat (G, ε')))) ε`
for any jointly measurable family `hHat` of global minimizers of `ridgeMEstimatorObj ρ μ G ε'`
(`0 ≤ μ`, including `μ = 0`). -/
theorem measurable_jacobianTrace_of_isMinOn {n p : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {μ : ℝ} (hμ : 0 ≤ μ)
    {hHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hmeas : Measurable hHat)
    (hopt : ∀ G ε', IsMinOn (ridgeMEstimatorObj ρ μ G ε') Set.univ (hHat (G, ε'))) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat (q.1, ε')))) q.2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.measurable
  let F : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun G ε' ↦ vecMap (deriv ρ) (ε' - G.toEuclideanLin (hHat (G, ε')))
  have hFm : Measurable (Function.uncurry F) := by
    have hm_lin : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        q.1.toEuclideanLin (hHat q)) := by
      have heq : (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
          q.1.toEuclideanLin (hHat q)) =
          fun q ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin p, q.1 i j * (hHat q) j) := by
        ext q i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          (Matrix.measurable_apply.comp measurable_fst).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hmeas))
    have hψ_cont : Continuous (vecMap (deriv ρ) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
      (lipschitzWith_vecMap hρ.lipschitzOne).continuous
    exact hψ_cont.measurable.comp (measurable_snd.sub hm_lin)
  have hFc : ∀ G : Matrix (Fin n) (Fin p) ℝ, Continuous (F G) := fun G ↦
    (ae_differentiableAt_and_norm_fderiv_le_one_of_isMinOn hn hμ hρ.convex hρ.differentiable
      hρ.lipschitzOne G (hopt G)).1.continuous
  have hsum_eq : (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      jacobianTrace (F q.1) q.2) =
      fun q ↦ ∑ i : Fin n, (fderiv ℝ (F q.1) q.2 (EuclideanSpace.single i 1)).ofLp i :=
    funext fun q ↦ jacobianTrace_eq_sum (F q.1) q.2
  rw [hsum_eq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp
    (measurable_fderiv_apply_with_param_measurable hFm hFc (EuclideanSpace.single i 1))

/-- Joint Borel measurability of the unregularized Jacobian trace
`(G, ε) ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ) (ε' - G (hHat (G, ε')))) ε`. -/
theorem measurable_unregJacobianTrace {n p : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {hHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hmeas : Measurable hHat)
    (hopt : ∀ G ε', IsMinOn (mEstimatorObj ρ G ε') Set.univ (hHat (G, ε'))) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat (q.1, ε')))) q.2) :=
  measurable_jacobianTrace_of_isMinOn hρ le_rfl hmeas fun G ε' ↦ by
    simpa only [show ridgeMEstimatorObj ρ 0 G ε' = mEstimatorObj ρ G ε' from
      funext (ridgeMEstimatorObj_zero_mu ρ G ε')] using hopt G ε'

/-- Joint Borel measurability of `(G, ε) ↦ ridgeMEstimator ρ μ G ε` for any `0 < n` and `0 < μ`. -/
theorem measurable_ridgeMEstimator {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {μ : ℝ} (hμ : 0 < μ) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      ridgeMEstimator ρ μ q.1 q.2) := by
  let : BorelSpace (Matrix (Fin n) (Fin p) ℝ) :=
    let hB : @BorelSpace (Matrix (Fin n) (Fin p) ℝ) Pi.topologicalSpace inferInstance :=
      inferInstanceAs (BorelSpace (Fin n → Fin p → ℝ))
    ⟨hB.measurable_eq⟩
  have hcont : Continuous (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      ridgeMEstimator ρ μ q.1 q.2) := by
    have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        ridgeMEstimator ρ μ z.2 z.1) := by
      open scoped Matrix.Norms.Frobenius in
      exact (locallyLipschitz_ridgeMEstimator (p := p) hn hμ hρ.convex hρ.differentiable
        hρ.lipschitzOne hρ.abs_deriv_le).continuous
    exact hcont0.comp continuous_swap
  exact hcont.measurable

/-- Joint Borel measurability of the ridge-smoothed Jacobian trace
`(G, ε) ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ) (ε' - G (ridgeMEstimator ρ μ G ε'))) ε`
for any `0 < μ`. -/
theorem measurable_ridgeJacobianTrace {n p : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {μ : ℝ} (hμ : 0 < μ) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 ε'))) q.2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.measurable
  exact measurable_jacobianTrace_of_isMinOn hρ hμ.le
    (hHat := fun q ↦ ridgeMEstimator ρ μ q.1 q.2) (measurable_ridgeMEstimator hn hρ hμ)
    fun G ε' ↦ isMinOn_ridgeMEstimator hμ hρ.convex hρ.differentiable G ε'

/-- Universal `[-n, n]` bound on `jacobianTrace` for any minimizer family of
`ridgeMEstimatorObj ρ μ G ε'` (`0 ≤ μ`). -/
theorem abs_jacobianTrace_le_of_isMinOn {n p : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {μ : ℝ} (hμ : 0 ≤ μ)
    {hHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hopt : ∀ G ε', IsMinOn (ridgeMEstimatorObj ρ μ G ε') Set.univ (hHat (G, ε')))
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    |jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - G.toEuclideanLin (hHat (G, ε')))) ε| ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [jacobianTrace_eq_sum]; simp
  have hop := (ae_differentiableAt_and_norm_fderiv_le_one_of_isMinOn hn hμ hρ.convex
    hρ.differentiable hρ.lipschitzOne G (hopt G)).2.2 ε
  calc |jacobianTrace (fun ε' ↦ vecMap (deriv ρ) (ε' - G.toEuclideanLin (hHat (G, ε')))) ε|
      ≤ (n : ℝ) * ‖fderiv ℝ (fun ε' ↦ vecMap (deriv ρ)
          (ε' - G.toEuclideanLin (hHat (G, ε')))) ε‖ := abs_jacobianTrace_le_card_mul_norm _ _
    _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg n)
    _ = (n : ℝ) := mul_one _

/-- Universal `[-n, n]` bound on the unregularized Jacobian trace everywhere. -/
theorem abs_unregJacobianTrace_le {n p : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {hHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hopt : ∀ G ε', IsMinOn (mEstimatorObj ρ G ε') Set.univ (hHat (G, ε')))
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    |jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - G.toEuclideanLin (hHat (G, ε')))) ε| ≤ (n : ℝ) :=
  abs_jacobianTrace_le_of_isMinOn hρ le_rfl (fun G ε' ↦ by
    simpa only [show ridgeMEstimatorObj ρ 0 G ε' = mEstimatorObj ρ G ε' from
      funext (ridgeMEstimatorObj_zero_mu ρ G ε')] using hopt G ε') G ε

/-- Universal `[-n, n]` bound on the ridge-smoothed Jacobian trace everywhere for `0 < μ`. -/
theorem abs_ridgeJacobianTrace_le {n p : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {μ : ℝ} (hμ : 0 < μ) (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    |jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))) ε| ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [jacobianTrace_eq_sum]; simp
  have hop := norm_fderiv_vecMap_ridge_le_one hn hμ hρ.convex hρ.differentiable hρ.lipschitzOne G ε
  exact (abs_jacobianTrace_le_card_mul_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg n)).trans_eq (mul_one _))

private lemma measurePreserving_prodProdProdComm
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μ₃] [SigmaFinite μ₄] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := by
  have hm : Measurable (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  refine ⟨hm, ?_⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (s ×ˢ t) =
      {p | (p.1.1, p.2.1) ∈ s ∧ (p.1.2, p.2.2) ∈ t} := rfl
  have heq : ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) {p | (p.1.1, p.2.1) ∈ s ∧ (p.1.2, p.2.2) ∈ t} =
      (μ₁.prod μ₃) s * (μ₂.prod μ₄) t := by
    let f_rhs : (α × β) → ℝ≥0∞ := fun ab ↦
      ∫⁻ cd : γ × δ, ({p : (α × β) × (γ × δ) | (p.1.1, p.2.1) ∈ s ∧
        (p.1.2, p.2.2) ∈ t}).indicator (fun _ ↦ 1) (ab, cd) ∂(μ₃.prod μ₄)
    rw [Measure.prod_apply (hpre ▸ hm (hs.prod ht))]
    have hinner : ∀ ab : α × β,
        (μ₃.prod μ₄) (Prod.mk ab ⁻¹'
          {p : (α × β) × (γ × δ) | (p.1.1, p.2.1) ∈ s ∧ (p.1.2, p.2.2) ∈ t}) =
          (∫⁻ c, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ab.1, c) ∂μ₃) *
          (∫⁻ d, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ab.2, d) ∂μ₄) := fun ab ↦ by
      have hset : Prod.mk ab ⁻¹'
          {p : (α × β) × (γ × δ) | (p.1.1, p.2.1) ∈ s ∧ (p.1.2, p.2.2) ∈ t} =
          (Prod.mk ab.1 ⁻¹' s) ×ˢ (Prod.mk ab.2 ⁻¹' t) := by
        ext ⟨c, d⟩; rfl
      rw [hset, Measure.prod_prod]
      have hs_ab : MeasurableSet (Prod.mk ab.1 ⁻¹' s) :=
        hs.preimage (measurable_const.prodMk measurable_id)
      have ht_ab : MeasurableSet (Prod.mk ab.2 ⁻¹' t) :=
        ht.preimage (measurable_const.prodMk measurable_id)
      rw [← lintegral_indicator_one hs_ab, ← lintegral_indicator_one ht_ab]
      rfl
    simp_rw [hinner]
    have hm1 : Measurable (fun a : α ↦ ∫⁻ c, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, c) ∂μ₃) :=
      (measurable_const.indicator hs).lintegral_prod_right'
    have hm2 : Measurable (fun b : β ↦ ∫⁻ d, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, d) ∂μ₄) :=
      (measurable_const.indicator ht).lintegral_prod_right'
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable,
      ← lintegral_indicator_one hs, ← lintegral_indicator_one ht]
    congr 1
    · exact (lintegral_prod _ (measurable_const.indicator hs).aemeasurable).symm
    · exact (lintegral_prod _ (measurable_const.indicator ht).aemeasurable).symm
  exact hpre ▸ heq

private lemma measurePreserving_cgmtNoise_split_pi (F_tilde F_smooth : Measure ℝ)
    [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth] (σ : ℝ) (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ p.1 i + σ * p.2 i)
      ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (Measure.pi fun _ : Fin n ↦ F_smooth))
      (Measure.pi fun _ : Fin n ↦
        (F_tilde.prod F_smooth).map (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)) := by
  let ν : Measure ℝ := (F_tilde.prod F_smooth).map (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_fst.add (continuous_const.mul continuous_snd)).measurable.aemeasurable).mpr
      inferInstance
  induction n with
  | zero =>
    refine ⟨measurable_pi_iff.mpr fun i ↦ Fin.elim0 i, Measure.ext fun s _ ↦ ?_⟩
    rcases eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        rwa [Subsingleton.elim y x]
      rw [hs_univ,
        Measure.map_apply (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i) MeasurableSet.univ,
        Set.preimage_univ, measure_univ, measure_univ]
  | succ m ih =>
    have mp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ F_tilde) 0
    have mp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ F_smooth) 0
    have mp_add1 : MeasurePreserving (fun q : ℝ × ℝ ↦ q.1 + σ * q.2) (F_tilde.prod F_smooth) ν :=
      ⟨(continuous_fst.add (continuous_const.mul continuous_snd)).measurable, rfl⟩
    have mp_cons := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
    have hcomp := mp_cons.comp
      ((mp_add1.prod ih).comp (measurePreserving_prodProdProdComm _ _ _ _ |>.comp (mp1.prod mp2)))
    have hmeas_target :
        Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ fun i ↦ p.1 i + σ * p.2 i) :=
      measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
    refine hcomp.congr hmeas_target (ae_of_all _ fun p ↦ ?_)
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
        (p.1 0 + σ * p.2 0, fun j : Fin m ↦ p.1 j.succ + σ * p.2 j.succ) =
      fun i ↦ p.1 i + σ * p.2 i
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Independent smooth/nonsmooth noise-splitting equivalence (`ε_i = δ_i + σ z_i`) for arbitrary
probability measures `F_tilde` and `F_smooth` on `ℝ`. -/
theorem measurePreserving_cgmtNoise_split_general (F_tilde F_smooth : Measure ℝ)
    [IsProbabilityMeasure F_tilde] [IsProbabilityMeasure F_smooth] (σ : ℝ) (n : ℕ) :
    MeasurePreserving
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ WithLp.toLp 2 (fun i ↦ p.1 i + σ * p.2 i))
      ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (Measure.pi fun _ : Fin n ↦ F_smooth))
      (cgmtNoiseMeasure F_tilde F_smooth σ n) := by
  let ν : Measure ℝ := (F_tilde.prod F_smooth).map (fun q : ℝ × ℝ ↦ q.1 + σ * q.2)
  have hmp_toLp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi fun _ : Fin n ↦ ν) (cgmtNoiseMeasure F_tilde F_smooth σ n) := by
    rw [cgmtNoiseMeasure_def]
    exact ⟨WithLp.measurable_toLp 2 (Fin n → ℝ), rfl⟩
  exact hmp_toLp.comp (measurePreserving_cgmtNoise_split_pi F_tilde F_smooth σ n)

/-- Independent smooth/nonsmooth noise-splitting equivalence (`ε_i = δ_i + σ z_i`) specialized to
`logDensityMeasure φ` and `prodLogDensityMeasure n φ`. -/
theorem measurePreserving_cgmtNoise_split (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde]
    (φ : ℝ → ℝ) [IsProbabilityMeasure (logDensityMeasure φ)] (σ : ℝ) (n : ℕ) :
    MeasurePreserving
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ WithLp.toLp 2 (fun i ↦ p.1 i + σ * p.2 i))
      ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n φ))
      (cgmtNoiseMeasure F_tilde (logDensityMeasure φ) σ n) := by
  rw [prodLogDensityMeasure_def]
  exact measurePreserving_cgmtNoise_split_general F_tilde (logDensityMeasure φ) σ n

end JointMeasurabilityAndSplitting

/-! ### 1. Basic Helpers (`lm:psi_increasing`, `lem:phi_concentrates`) -/

section BasicHelpers

/-- **Monotonicity of `1`-Lipschitz score**:
`‖vecMap ψ u - vecMap ψ v‖^2 ≤ ⟪vecMap ψ u - vecMap ψ v, u - v⟫_ℝ`. -/
theorem lm_psi_increasing {n : ℕ} {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (hlip : LipschitzWith 1 ψ) (u v : EuclideanSpace ℝ (Fin n)) :
    ‖vecMap ψ u - vecMap ψ v‖ ^ 2 ≤ ⟪vecMap ψ u - vecMap ψ v, u - v⟫_ℝ :=
  norm_vecMap_sub_sq_le_inner_one hmono hlip u v

/-- **Fisher information identity and high-dimensional score concentration
(`\label{lem:phi_concentrates}`, `main.tex:1727-1740`)**: for `C^2` potential `φ` with
`|φ''| ≤ B`, `∫ (φ')^2 dμ = ∫ φ'' dμ` and `ℙ(∑ i, φ'(z_i)^2 ≤ n (B + 1)) → 1`. -/
theorem lem_phi_concentrates {φ : ℝ → ℝ} {B : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B) [IsProbabilityMeasure (logDensityMeasure φ)] :
    (∫ x, deriv φ x ^ 2 ∂(logDensityMeasure φ) =
        ∫ x, deriv (deriv φ) x ∂(logDensityMeasure φ)) ∧
      Tendsto (fun n : ℕ ↦ (prodLogDensityMeasure n φ).real
        {z : Fin n → ℝ | (∑ i : Fin n, deriv φ (z i) ^ 2) ≤ (n : ℝ) * (B + 1)})
        atTop (𝓝 1) :=
  ⟨integral_deriv_sq_eq_integral_deriv_deriv_logDensityMeasure hφ hB,
    tendsto_measureReal_sum_deriv_sq_le hφ hB⟩

end BasicHelpers

end Papers.arxiv_2312_13257

end
