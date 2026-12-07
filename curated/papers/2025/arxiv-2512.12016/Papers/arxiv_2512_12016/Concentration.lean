module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Kamiar Asgari, Michael
   J. Neely, "Bandit-Based Rate Adaptation for a Single-Server Queue", arXiv:2512.12016 (v2),
   https://arxiv.org/abs/2512.12016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12016.Defs
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Sub-Gaussian and Predictable-Pull Concentration Inequalities

This module proves the random-count sub-Gaussian empirical-mean concentration bound of Appendix A
and the supermartingale Hoeffding tail bounds for rewards collected at predictable arm-selection
times used in Sections II and IV of Mevan Wijewardena, Kamiar Asgari, and Michael J. Neely,
*Bandit-Based Rate Adaptation for a Single-Server Queue* (`arXiv:2512.12016v2`).

## Main declarations

* `Papers.«arxiv-2512.12016».measureReal_empMean_ge_le_of_iIndepFun_subgaussian`: Random-count
  empirical-mean Hoeffding union bound for independent zero-mean `c`-sub-Gaussian sequences.
* `Papers.«arxiv-2512.12016».measureReal_predictable_pull_ge_le`: Upper-tail supermartingale
  Hoeffding bound for `[0, 1]` rewards collected at predictable selection times.
* `Papers.«arxiv-2512.12016».measureReal_predictable_pull_le_le`: Lower-tail supermartingale
  Hoeffding bound for `[0, 1]` rewards collected at predictable selection times.

## Source correspondence

* Lemma `\label{lemma:hoeff_with_dep}` (`main.tex:1080-1092`) ->
  `measureReal_empMean_ge_le_of_iIndepFun_subgaussian`
* Predictable-arm Hoeffding bounds in `\label{lemma:good_event_lemma}`, `\label{lem:UCB1}`, and
  `\label{lem:drift-t>kappa}` (`main.tex:1219-1235`, `1795-1809`, `2032-2058`) ->
  `measureReal_predictable_pull_ge_le`, `measureReal_predictable_pull_le_le`
-/

public section

namespace Papers.arxiv_2512_12016

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

/-! ### Sub-Gaussian empirical mean concentration with random sample count -/

private lemma tsum_inv_nat_succ_mul_succ :
    (∑' g : ℕ, (1 : ℝ) / (((g : ℝ) + 1) * ((g : ℝ) + 2))) = 1 := by
  have hterm : ∀ g : ℕ,
      (1 : ℝ) / (((g : ℝ) + 1) * ((g : ℝ) + 2)) =
        1 / ((g : ℝ) + 1) - 1 / ((g : ℝ) + 2) := fun g ↦ by
    have h1 : ((g : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((g : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  have hhas : HasSum (fun g : ℕ ↦ (1 : ℝ) / (((g : ℝ) + 1) * ((g : ℝ) + 2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun g ↦ by positivity)]
    have hsum : ∀ N : ℕ,
        (∑ g ∈ range N, (1 : ℝ) / (((g : ℝ) + 1) * ((g : ℝ) + 2))) =
          1 - 1 / ((N : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hterm n]
        push_cast
        ring
    simp_rw [hsum]
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub hlim
  exact hhas.tsum_eq

/-- Union-bound concentration for the empirical mean of independent `c`-sub-Gaussian variables
stopped at an arbitrary positive-integer random count `G`. -/
theorem measureReal_empMean_ge_le_of_iIndepFun_subgaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {G : Ω → ℕ} {c δ : ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hIndep : iIndepFun (fun g : {n : ℕ // 1 ≤ n} ↦ X g.1) P)
    (hSubG : ∀ g : {n : ℕ // 1 ≤ n}, HasSubgaussianMGF (X g.1) ⟨c ^ 2, sq_nonneg c⟩ P)
    (_hG_meas : Measurable G) (hG_pos : ∀ ω, 1 ≤ G ω) :
    P.real {ω |
      Real.sqrt (2 * c ^ 2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ)) ≤
        (∑ g ∈ Icc 1 (G ω), X g ω) / (G ω : ℝ)} ≤ δ := by
  let E : Set Ω := {ω |
    Real.sqrt (2 * c ^ 2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ)) ≤
      (∑ g ∈ Icc 1 (G ω), X g ω) / (G ω : ℝ)}
  let A : ℕ → Set Ω := fun k ↦
    {ω | Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) * c ^ 2 *
          Real.log (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / δ)) ≤
        ∑ g ∈ Icc 1 (k + 1), X g ω}
  have hsub : E ⊆ ⋃ k : ℕ, A k := by
    intro ω hω
    have hg1 : 1 ≤ G ω := hG_pos ω
    refine Set.mem_iUnion.mpr ⟨G ω - 1, ?_⟩
    have hgk : G ω - 1 + 1 = G ω := by omega
    dsimp only [A]
    rw [hgk]
    have hg_pos : (0 : ℝ) < (G ω : ℝ) := by exact_mod_cast hg1
    have hmul := mul_le_mul_of_nonneg_right hω hg_pos.le
    rw [div_mul_cancel₀ _ hg_pos.ne'] at hmul
    have hlog_nn : 0 ≤ Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hδ0]
      have : (1 : ℝ) ≤ (G ω : ℝ) := by exact_mod_cast hg1
      nlinarith
    have hrad :
        Real.sqrt (2 * c ^ 2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ)) *
          (G ω : ℝ) =
        Real.sqrt (2 * (G ω : ℝ) * c ^ 2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ)) := by
      calc Real.sqrt (2 * c ^ 2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ)) *
            (G ω : ℝ)
          = Real.sqrt (2 * c ^ 2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ)) *
            Real.sqrt ((G ω : ℝ) ^ 2) := by rw [Real.sqrt_sq hg_pos.le]
        _ = Real.sqrt (2 * c ^ 2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ) / (G ω : ℝ) *
            (G ω : ℝ) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (2 * (G ω : ℝ) * c ^ 2 * Real.log ((G ω : ℝ) * ((G ω : ℝ) + 1) / δ)) := by
            congr 1
            field_simp
    rwa [← hrad]
  have hbound_k : ∀ k : ℕ, P.real (A k) ≤ δ / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    intro k
    let s : Finset {n : ℕ // 1 ≤ n} :=
      (Icc 1 (k + 1)).attach.map
        ⟨fun x ↦ ⟨x.1, (mem_Icc.mp x.2).1⟩, fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hsum_eq : ∀ ω, (∑ i ∈ s, X i.1 ω) = ∑ g ∈ Icc 1 (k + 1), X g ω := fun ω ↦ by
      rw [Finset.sum_map]
      exact Finset.sum_attach (Icc 1 (k + 1)) (fun g ↦ X g ω)
    have hcard : s.card = k + 1 := by
      simp [s]
    let εk : ℝ := Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) * c ^ 2 *
      Real.log (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / δ))
    have hlog_nn : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / δ) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hδ0]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by nlinarith
      linarith
    let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep
      (c := fun _ ↦ v) (s := s) (fun i _ ↦ hSubG i) (ε := εk) (Real.sqrt_nonneg _)
    have hA_eq : A k = {ω | εk ≤ ∑ i ∈ s, X i.1 ω} := by
      ext ω
      simp [A, εk, hsum_eq]
    rw [hA_eq]
    refine hhoeff.trans ?_
    have hsum_v : ((∑ _i ∈ s, v : ℝ≥0) : ℝ) = ((k + 1 : ℕ) : ℝ) * c ^ 2 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      rfl
    have hexp_eq :
        -εk ^ 2 / (2 * ((∑ _i ∈ s, v : ℝ≥0) : ℝ)) =
          -Real.log (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / δ) := by
      have hrad_nn : 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) * c ^ 2 *
          Real.log (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / δ) := by positivity
      rw [hsum_v]
      dsimp only [εk]
      rw [Real.sq_sqrt hrad_nn]
      have hden : (2 : ℝ) * (((k + 1 : ℕ) : ℝ) * c ^ 2) ≠ 0 := by positivity
      field_simp
    rw [hexp_eq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    push_cast
    ring_nf
    exact le_rfl
  have hP_le : P E ≤ ∑' k : ℕ, P (A k) := (measure_mono hsub).trans (measure_iUnion_le A)
  have hsum_inv : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    have hhas : HasSum (fun g : ℕ ↦ (1 : ℝ) / (((g : ℝ) + 1) * ((g : ℝ) + 2))) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun g ↦ by positivity)]
      have hsum : ∀ N : ℕ,
          (∑ g ∈ range N, (1 : ℝ) / (((g : ℝ) + 1) * ((g : ℝ) + 2))) =
            1 - 1 / ((N : ℝ) + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
          field_simp
          push_cast
          ring
      simp_rw [hsum]
      have htend := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using htend
    exact hhas.summable
  have hsum_real : Summable (fun k : ℕ ↦ δ / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    have heq : (fun k : ℕ ↦ δ / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        fun k : ℕ ↦ δ * ((1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      ext k
      ring
    rw [heq]
    exact hsum_inv.mul_left δ
  have hP_enn : P E ≤ ENNReal.ofReal δ := by
    calc P E ≤ ∑' k : ℕ, P (A k) := hP_le
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (δ / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (hbound_k k)
      _ = ENNReal.ofReal (∑' k : ℕ, δ / (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_real).symm
      _ = ENNReal.ofReal δ := by
          congr 1
          calc (∑' k : ℕ, δ / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
              = ∑' k : ℕ, δ * ((1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
                  congr 1; ext k; ring
            _ = δ * ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := tsum_mul_left
            _ = δ := by rw [tsum_inv_nat_succ_mul_succ, mul_one]
  calc P.real E = (P E).toReal := rfl
    _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_enn
    _ = δ := ENNReal.toReal_ofReal hδ0.le

/-! ### Supermartingale Hoeffding concentration for predictable arm-selection times -/

private lemma integral_exp_predictable_le_one
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} {f : α → ℝ} {μ : ℝ} {u : ℕ}
    (hZ_meas : ∀ τ ∈ Icc 1 u, Measurable (Z τ))
    (hZ_indep : iIndepFun (fun τ : Icc 1 u ↦ Z τ.1) P)
    (hf_meas : Measurable f) (hf_mem : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ τ ∈ Icc 1 u, ∫ ω, f (Z τ ω) ∂P = μ)
    {pred : ∀ m : ℕ, (Icc 1 m → α) → Bool}
    (hpred_meas : ∀ m < u, Measurable (pred m))
    (η : ℝ) :
    ∀ m ≤ u,
      ∫ ω, Real.exp (∑ τ ∈ Icc 1 m,
        if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then
          η * (f (Z τ ω) - μ) - η ^ 2 / 8
        else 0) ∂P ≤ 1 := by
  intro m hm
  induction m with
  | zero => simp
  | succ n ih =>
    have hn_lt : n < u := by omega
    have hprev_le := ih hn_lt.le
    let histN : Ω → (Icc 1 n → α) := fun ω i ↦ Z i.1 ω
    have hhistN_meas : Measurable histN :=
      measurable_pi_iff.mpr fun i ↦ by
        obtain ⟨hi1, hi2⟩ := mem_Icc.mp i.2
        exact hZ_meas i.1 (mem_Icc.mpr ⟨hi1, by omega⟩)
    let M_func : (Icc 1 n → α) → ℝ := fun z ↦
      Real.exp (∑ τ ∈ (Icc 1 n).attach,
        if pred (τ.1 - 1) (fun i ↦ z ⟨i.1, mem_Icc.mpr ⟨(mem_Icc.mp i.2).1, by
            obtain ⟨_, hτ2⟩ := mem_Icc.mp τ.2
            obtain ⟨_, hi2⟩ := mem_Icc.mp i.2
            omega⟩⟩) = true then
          η * (f (z τ) - μ) - η ^ 2 / 8
        else 0)
    have hM_func_meas : Measurable M_func := by
      refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun τ _ ↦ ?_)
      have hτ_lt : τ.1 - 1 < u := by
        obtain ⟨_, hτ2⟩ := mem_Icc.mp τ.2
        omega
      have hres_meas : Measurable (fun z : Icc 1 n → α ↦
          (fun i : Icc 1 (τ.1 - 1) ↦ z ⟨i.1, mem_Icc.mpr ⟨(mem_Icc.mp i.2).1, by
            obtain ⟨_, hτ2⟩ := mem_Icc.mp τ.2
            obtain ⟨_, hi2⟩ := mem_Icc.mp i.2
            omega⟩⟩)) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hcond_meas : MeasurableSet {z : Icc 1 n → α |
          pred (τ.1 - 1) (fun i ↦ z ⟨i.1, mem_Icc.mpr ⟨(mem_Icc.mp i.2).1, by
            obtain ⟨_, hτ2⟩ := mem_Icc.mp τ.2
            obtain ⟨_, hi2⟩ := mem_Icc.mp i.2
            omega⟩⟩) = true} :=
        ((hpred_meas (τ.1 - 1) hτ_lt).comp hres_meas) (measurableSet_singleton true)
      exact Measurable.ite hcond_meas
        ((measurable_const.mul ((hf_meas.comp (measurable_pi_apply τ)).sub measurable_const)).sub
          measurable_const)
        measurable_const
    have hM_eq : ∀ ω, M_func (histN ω) =
        Real.exp (∑ τ ∈ Icc 1 n,
          if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then
            η * (f (Z τ ω) - μ) - η ^ 2 / 8
          else 0) := fun ω ↦ by
      dsimp only [M_func, histN]
      congr 1
      exact Finset.sum_attach (Icc 1 n) fun τ ↦
        if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then η * (f (Z τ ω) - μ) - η ^ 2 / 8 else 0
    have hM_bdd : ∀ ω, M_func (histN ω) ≤ Real.exp (n * (|η| + η ^ 2 / 8)) := fun ω ↦ by
      rw [hM_eq]
      refine Real.exp_le_exp.mpr ?_
      calc ∑ τ ∈ Icc 1 n,
            (if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then
              η * (f (Z τ ω) - μ) - η ^ 2 / 8 else 0)
          ≤ ∑ _τ ∈ Icc 1 n, (|η| + η ^ 2 / 8) := by
            refine Finset.sum_le_sum fun τ hτ ↦ ?_
            split_ifs
            · have hf_b := hf_mem (Z τ ω)
              obtain ⟨hτ1, hτ2⟩ := mem_Icc.mp hτ
              have hτu : τ ∈ Icc 1 u := mem_Icc.mpr ⟨hτ1, by omega⟩
              have hμ_b : μ ∈ Set.Icc (0 : ℝ) 1 := by
                rw [← hμ τ hτu]
                have hint : Integrable (fun ω' ↦ f (Z τ ω')) P :=
                  Integrable.of_mem_Icc 0 1 (hf_meas.comp (hZ_meas τ hτu)).aemeasurable
                    (Filter.Eventually.of_forall fun ω' ↦ hf_mem (Z τ ω'))
                exact ⟨integral_nonneg fun ω' ↦ (hf_mem (Z τ ω')).1,
                  (integral_mono hint (integrable_const 1) fun ω' ↦ (hf_mem (Z τ ω')).2).trans
                    (by simp)⟩
              have hdiff : |f (Z τ ω) - μ| ≤ 1 := by
                rw [abs_le]
                constructor <;> linarith [hf_b.1, hf_b.2, hμ_b.1, hμ_b.2]
              have hmul : η * (f (Z τ ω) - μ) ≤ |η| := by
                calc η * (f (Z τ ω) - μ) ≤ |η * (f (Z τ ω) - μ)| := le_abs_self _
                  _ = |η| * |f (Z τ ω) - μ| := abs_mul _ _
                  _ ≤ |η| * 1 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg η)
                  _ = |η| := mul_one _
              have hsq : 0 ≤ η ^ 2 / 8 := by positivity
              linarith
            · positivity
        _ = n * (|η| + η ^ 2 / 8) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    let F_func : (Icc 1 n → α) → ℝ := fun z ↦
      if pred n z = true then 0 else M_func z
    let G_func : (Icc 1 n → α) → ℝ := fun z ↦
      if pred n z = true then M_func z else 0
    have hF_meas : Measurable F_func :=
      Measurable.ite (hpred_meas n hn_lt (measurableSet_singleton true))
        measurable_const hM_func_meas
    have hG_meas : Measurable G_func :=
      Measurable.ite (hpred_meas n hn_lt (measurableSet_singleton true))
        hM_func_meas measurable_const
    let W : Ω → ℝ := fun ω ↦ Real.exp (η * (f (Z (n + 1) ω) - μ) - η ^ 2 / 8)
    have hn1_mem : n + 1 ∈ Icc 1 u := mem_Icc.mpr ⟨by omega, hm⟩
    have hW_meas : Measurable W :=
      Real.continuous_exp.measurable.comp
        ((measurable_const.mul ((hf_meas.comp (hZ_meas (n + 1) hn1_mem)).sub
          measurable_const)).sub measurable_const)
    have hindep_GW : IndepFun (fun ω ↦ G_func (histN ω)) W P := by
      let S_set : Finset (Icc 1 u) :=
        (Icc 1 n).attach.map
          ⟨fun i ↦ ⟨i.1, mem_Icc.mpr ⟨(mem_Icc.mp i.2).1,
            (mem_Icc.mp i.2).2.trans (by omega)⟩⟩,
           fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      let T_set : Finset (Icc 1 u) := {⟨n + 1, hn1_mem⟩}
      have hdisj : Disjoint S_set T_set := by
        rw [Finset.disjoint_singleton_right]
        intro hmem
        simp only [S_set, Finset.mem_map, Finset.mem_attach, true_and] at hmem
        obtain ⟨⟨j, hj⟩, heq⟩ := hmem
        have hj_eq : j = n + 1 := congrArg Subtype.val heq
        obtain ⟨_, hj2⟩ := mem_Icc.mp hj
        omega
      have hind_base := hZ_indep.indepFun_finset S_set T_set hdisj
        (fun i ↦ hZ_meas i.1 i.2)
      let φG : (S_set → α) → ℝ := fun s ↦
        G_func (fun i ↦ s ⟨⟨i.1, mem_Icc.mpr ⟨(mem_Icc.mp i.2).1,
          (mem_Icc.mp i.2).2.trans (by omega)⟩⟩, by
            simp only [S_set, Finset.mem_map, Finset.mem_attach, true_and]
            exact ⟨i, rfl⟩⟩)
      let φW : (T_set → α) → ℝ := fun t ↦
        Real.exp (η * (f (t ⟨⟨n + 1, hn1_mem⟩, Finset.mem_singleton_self _⟩) - μ) - η ^ 2 / 8)
      have hφG_meas : Measurable φG :=
        hG_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      have hφW_meas : Measurable φW :=
        Real.continuous_exp.measurable.comp
          ((measurable_const.mul ((hf_meas.comp (measurable_pi_apply _)).sub
            measurable_const)).sub measurable_const)
      exact hind_base.comp hφG_meas hφW_meas
    have hW_int_le : ∫ ω, W ω ∂P ≤ 1 := by
      have hsubG := hasSubgaussianMGF_of_mem_Icc (μ := P) (a := 0) (b := 1)
        (hf_meas.comp (hZ_meas (n + 1) hn1_mem)).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ hf_mem (Z (n + 1) ω))
      have hmean : ∫ ω, (f ∘ Z (n + 1)) ω ∂P = μ := hμ (n + 1) hn1_mem
      have hmgf := hsubG.mgf_le η
      simp only [mgf, Function.comp_apply] at hmgf
      have hmean' : ∫ ω, f (Z (n + 1) ω) ∂P = μ := hμ (n + 1) hn1_mem
      rw [hmean'] at hmgf
      have hnorm : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * η ^ 2 / 2 = η ^ 2 / 8 := by
        norm_num
        ring
      rw [hnorm] at hmgf
      have hW_eq : (fun ω ↦ W ω) =
          fun ω ↦ Real.exp (-(η ^ 2 / 8)) * Real.exp (η * (f (Z (n + 1) ω) - μ)) := by
        ext ω
        dsimp [W]
        rw [← Real.exp_add]
        ring_nf
      rw [hW_eq, integral_const_mul]
      calc Real.exp (-(η ^ 2 / 8)) * ∫ a, Real.exp (η * (f (Z (n + 1) a) - μ)) ∂P
          ≤ Real.exp (-(η ^ 2 / 8)) * Real.exp (η ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hstep_eq : (fun ω ↦ Real.exp (∑ τ ∈ Icc 1 (n + 1),
          if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then
            η * (f (Z τ ω) - μ) - η ^ 2 / 8
          else 0)) =
        fun ω ↦ F_func (histN ω) + G_func (histN ω) * W ω := by
      ext ω
      rw [Finset.sum_Icc_succ_top (by omega), Real.exp_add, ← hM_eq ω]
      have hpred_eq : pred (n + 1 - 1) (fun i ↦ Z i.1 ω) = pred n (histN ω) := rfl
      by_cases hpr : pred n (histN ω) = true
      · simp [F_func, G_func, histN, W, hpr]
      · simp [F_func, G_func, histN, W, hpr]
    have hint_F : Integrable (fun ω ↦ F_func (histN ω)) P :=
      Integrable.of_mem_Icc 0 (Real.exp (n * (|η| + η ^ 2 / 8)))
        (hF_meas.comp hhistN_meas).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp [F_func]
          split_ifs
          · exact ⟨le_rfl, (Real.exp_pos _).le⟩
          · exact ⟨by rw [hM_eq]; exact (Real.exp_pos _).le, hM_bdd ω⟩)
    have hint_G : Integrable (fun ω ↦ G_func (histN ω)) P :=
      Integrable.of_mem_Icc 0 (Real.exp (n * (|η| + η ^ 2 / 8)))
        (hG_meas.comp hhistN_meas).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp [G_func]
          split_ifs
          · exact ⟨by rw [hM_eq]; exact (Real.exp_pos _).le, hM_bdd ω⟩
          · exact ⟨le_rfl, (Real.exp_pos _).le⟩)
    have hint_W : Integrable W P := by
      refine Integrable.of_mem_Icc 0 (Real.exp (|η| + η ^ 2 / 8)) hW_meas.aemeasurable ?_
      refine Filter.Eventually.of_forall fun ω ↦ ⟨(Real.exp_pos _).le, ?_⟩
      refine Real.exp_le_exp.mpr ?_
      have hf_b := hf_mem (Z (n + 1) ω)
      have hμ_b : μ ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hμ (n + 1) hn1_mem]
        have hint : Integrable (fun ω' ↦ f (Z (n + 1) ω')) P :=
          Integrable.of_mem_Icc 0 1 (hf_meas.comp (hZ_meas (n + 1) hn1_mem)).aemeasurable
            (Filter.Eventually.of_forall fun ω' ↦ hf_mem (Z (n + 1) ω'))
        exact ⟨integral_nonneg fun ω' ↦ (hf_mem (Z (n + 1) ω')).1,
          (integral_mono hint (integrable_const 1) fun ω' ↦ (hf_mem (Z (n + 1) ω')).2).trans
            (by simp)⟩
      have hdiff : |f (Z (n + 1) ω) - μ| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hf_b.1, hf_b.2, hμ_b.1, hμ_b.2]
      have hmul : η * (f (Z (n + 1) ω) - μ) ≤ |η| := by
        calc η * (f (Z (n + 1) ω) - μ) ≤ |η * (f (Z (n + 1) ω) - μ)| := le_abs_self _
          _ = |η| * |f (Z (n + 1) ω) - μ| := abs_mul _ _
          _ ≤ |η| * 1 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg η)
          _ = |η| := mul_one _
      have hsq : 0 ≤ η ^ 2 / 8 := by positivity
      linarith
    have hint_GW : Integrable (fun ω ↦ G_func (histN ω) * W ω) P :=
      hindep_GW.integrable_mul hint_G hint_W
    rw [hstep_eq, integral_add hint_F hint_GW]
    have hind_int := hindep_GW.integral_mul_eq_mul_integral
      (hG_meas.comp hhistN_meas).aestronglyMeasurable hW_meas.aestronglyMeasurable
    change (∫ ω, F_func (histN ω) ∂P) + (∫ ω, ((fun ω' ↦ G_func (histN ω')) * W) ω ∂P) ≤ 1
    rw [hind_int]
    have hG_int_nn : 0 ≤ ∫ ω, G_func (histN ω) ∂P := by
      refine integral_nonneg fun ω ↦ ?_
      dsimp [G_func]
      split_ifs
      · rw [hM_eq]
        exact (Real.exp_pos _).le
      · exact le_rfl
    have hFG_eq : (fun ω ↦ F_func (histN ω) + G_func (histN ω)) =
        fun ω ↦ Real.exp (∑ τ ∈ Icc 1 n,
          if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then
            η * (f (Z τ ω) - μ) - η ^ 2 / 8
          else 0) := by
      ext ω
      dsimp [F_func, G_func]
      split_ifs <;> simp [hM_eq]
    calc (∫ ω, F_func (histN ω) ∂P) + (∫ ω, G_func (histN ω) ∂P) * (∫ ω, W ω ∂P)
        ≤ (∫ ω, F_func (histN ω) ∂P) + (∫ ω, G_func (histN ω) ∂P) * 1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hW_int_le hG_int_nn) _
      _ = ∫ ω, (F_func (histN ω) + G_func (histN ω)) ∂P := by
          rw [mul_one, ← integral_add hint_F hint_G]
      _ ≤ 1 := by rwa [hFG_eq]

/-- Upper-tail Hoeffding inequality at a fixed sample count `n` for bounded `[0, 1]` rewards
collected at predictable selection times. -/
theorem measureReal_predictable_pull_ge_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} {f : α → ℝ} {μ : ℝ} {u : ℕ}
    (hZ_meas : ∀ τ ∈ Icc 1 u, Measurable (Z τ))
    (hZ_indep : iIndepFun (fun τ : Icc 1 u ↦ Z τ.1) P)
    (hf_meas : Measurable f) (hf_mem : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ τ ∈ Icc 1 u, ∫ ω, f (Z τ ω) ∂P = μ)
    {pred : ∀ m : ℕ, (Icc 1 m → α) → Bool}
    (hpred_meas : ∀ m < u, Measurable (pred m))
    (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    P.real {ω |
      (∑ τ ∈ Icc 1 u, if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then 1 else 0) = n ∧
      (n : ℝ) * c ≤ ∑ τ ∈ Icc 1 u,
        if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then f (Z τ ω) - μ else 0} ≤
      Real.exp (-2 * (n : ℝ) * c ^ 2) := by
  let η : ℝ := 4 * c
  have hsuper := integral_exp_predictable_le_one hZ_meas hZ_indep hf_meas hf_mem hμ hpred_meas
    η u le_rfl
  let M : Ω → ℝ := fun ω ↦ Real.exp (∑ τ ∈ Icc 1 u,
    if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then η * (f (Z τ ω) - μ) - η ^ 2 / 8 else 0)
  let E : Set Ω := {ω |
    (∑ τ ∈ Icc 1 u, if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then 1 else 0) = n ∧
    (n : ℝ) * c ≤ ∑ τ ∈ Icc 1 u,
      if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then f (Z τ ω) - μ else 0}
  have hM_meas : Measurable M := by
    refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun τ hτ ↦ ?_)
    obtain ⟨hτ1, hτ2⟩ := mem_Icc.mp hτ
    have hτ_lt : τ - 1 < u := by omega
    have hhist_meas : Measurable (fun ω : Ω ↦ fun i : Icc 1 (τ - 1) ↦ Z i.1 ω) :=
      measurable_pi_iff.mpr fun i ↦ by
        obtain ⟨hi1, hi2⟩ := mem_Icc.mp i.2
        exact hZ_meas i.1 (mem_Icc.mpr ⟨hi1, by omega⟩)
    exact Measurable.ite (((hpred_meas (τ - 1) hτ_lt).comp hhist_meas)
      (measurableSet_singleton true))
      ((measurable_const.mul ((hf_meas.comp (hZ_meas τ hτ)).sub measurable_const)).sub
        measurable_const)
      measurable_const
  have hM_int : Integrable M P := by
    refine Integrable.of_mem_Icc 0 (Real.exp (u * (|η| + η ^ 2 / 8))) hM_meas.aemeasurable ?_
    refine Filter.Eventually.of_forall fun ω ↦ ⟨(Real.exp_pos _).le, ?_⟩
    refine Real.exp_le_exp.mpr ?_
    calc ∑ τ ∈ Icc 1 u,
          (if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then
            η * (f (Z τ ω) - μ) - η ^ 2 / 8 else 0)
        ≤ ∑ _τ ∈ Icc 1 u, (|η| + η ^ 2 / 8) := by
          refine Finset.sum_le_sum fun τ hτ ↦ ?_
          split_ifs
          · have hf_b := hf_mem (Z τ ω)
            have hμ_b : μ ∈ Set.Icc (0 : ℝ) 1 := by
              rw [← hμ τ hτ]
              have hint : Integrable (fun ω' ↦ f (Z τ ω')) P :=
                Integrable.of_mem_Icc 0 1 (hf_meas.comp (hZ_meas τ hτ)).aemeasurable
                  (Filter.Eventually.of_forall fun ω' ↦ hf_mem (Z τ ω'))
              exact ⟨integral_nonneg fun ω' ↦ (hf_mem (Z τ ω')).1,
                (integral_mono hint (integrable_const 1) fun ω' ↦ (hf_mem (Z τ ω')).2).trans
                  (by simp)⟩
            have hdiff : |f (Z τ ω) - μ| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith [hf_b.1, hf_b.2, hμ_b.1, hμ_b.2]
            have hmul : η * (f (Z τ ω) - μ) ≤ |η| := by
              calc η * (f (Z τ ω) - μ) ≤ |η * (f (Z τ ω) - μ)| := le_abs_self _
                _ = |η| * |f (Z τ ω) - μ| := abs_mul _ _
                _ ≤ |η| * 1 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg η)
                _ = |η| := mul_one _
            have hsq : 0 ≤ η ^ 2 / 8 := by positivity
            linarith
          · positivity
      _ = u * (|η| + η ^ 2 / 8) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hE_meas : MeasurableSet E := by
    have hcnt_meas : Measurable (fun ω : Ω ↦
        ∑ τ ∈ Icc 1 u, if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then (1 : ℕ) else 0) := by
      refine Finset.measurable_sum _ fun τ hτ ↦ ?_
      obtain ⟨hτ1, hτ2⟩ := mem_Icc.mp hτ
      have hτ_lt : τ - 1 < u := by omega
      have hhist_meas : Measurable (fun ω : Ω ↦ fun i : Icc 1 (τ - 1) ↦ Z i.1 ω) :=
        measurable_pi_iff.mpr fun i ↦ by
          obtain ⟨hi1, hi2⟩ := mem_Icc.mp i.2
          exact hZ_meas i.1 (mem_Icc.mpr ⟨hi1, by omega⟩)
      exact Measurable.ite (((hpred_meas (τ - 1) hτ_lt).comp hhist_meas)
        (measurableSet_singleton true)) measurable_const measurable_const
    have hdev_meas : Measurable (fun ω : Ω ↦
        ∑ τ ∈ Icc 1 u, if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then f (Z τ ω) - μ else 0) := by
      refine Finset.measurable_sum _ fun τ hτ ↦ ?_
      obtain ⟨hτ1, hτ2⟩ := mem_Icc.mp hτ
      have hτ_lt : τ - 1 < u := by omega
      have hhist_meas : Measurable (fun ω : Ω ↦ fun i : Icc 1 (τ - 1) ↦ Z i.1 ω) :=
        measurable_pi_iff.mpr fun i ↦ by
          obtain ⟨hi1, hi2⟩ := mem_Icc.mp i.2
          exact hZ_meas i.1 (mem_Icc.mpr ⟨hi1, by omega⟩)
      exact Measurable.ite (((hpred_meas (τ - 1) hτ_lt).comp hhist_meas)
        (measurableSet_singleton true))
        ((hf_meas.comp (hZ_meas τ hτ)).sub measurable_const) measurable_const
    exact (hcnt_meas (measurableSet_singleton n)).inter
      (measurableSet_le measurable_const hdev_meas)
  have hpointwise : ∀ ω, Set.indicator E (fun _ ↦ Real.exp (2 * (n : ℝ) * c ^ 2)) ω ≤ M ω := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      refine Real.exp_le_exp.mpr ?_
      obtain ⟨hcnt, hdev⟩ := hω
      have hsplit :
          (∑ τ ∈ Icc 1 u,
            if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then
              η * (f (Z τ ω) - μ) - η ^ 2 / 8 else 0) =
          η * (∑ τ ∈ Icc 1 u,
            if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then f (Z τ ω) - μ else 0) -
          (η ^ 2 / 8) * (∑ τ ∈ Icc 1 u,
            if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        split_ifs <;> ring
      have hcnt_real :
          (∑ τ ∈ Icc 1 u,
            if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then (1 : ℝ) else 0) = (n : ℝ) := by
        exact_mod_cast hcnt
      rw [hsplit, hcnt_real]
      have hmul : η * ((n : ℝ) * c) ≤ η * (∑ τ ∈ Icc 1 u,
          if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then f (Z τ ω) - μ else 0) :=
        mul_le_mul_of_nonneg_left hdev (by dsimp [η]; positivity)
      dsimp [η] at hmul ⊢
      nlinarith
    · rw [Set.indicator_of_notMem hω]
      exact (Real.exp_pos _).le
  have hint_ind : Integrable (Set.indicator E (fun _ ↦ Real.exp (2 * (n : ℝ) * c ^ 2))) P :=
    (integrable_const _).indicator hE_meas
  have hmarkov := (integral_mono hint_ind hM_int hpointwise).trans hsuper
  rw [integral_indicator_const _ hE_meas, smul_eq_mul] at hmarkov
  calc P.real E
      = P.real E * Real.exp (2 * (n : ℝ) * c ^ 2) * Real.exp (-2 * (n : ℝ) * c ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
          simp
    _ ≤ 1 * Real.exp (-2 * (n : ℝ) * c ^ 2) :=
          mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos _).le
    _ = Real.exp (-2 * (n : ℝ) * c ^ 2) := one_mul _

/-- Lower-tail Hoeffding inequality at a fixed sample count `n` for bounded `[0, 1]` rewards
collected at predictable selection times, deduced by applying `measureReal_predictable_pull_ge_le`
to `1 - f`. -/
theorem measureReal_predictable_pull_le_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} {f : α → ℝ} {μ : ℝ} {u : ℕ}
    (hZ_meas : ∀ τ ∈ Icc 1 u, Measurable (Z τ))
    (hZ_indep : iIndepFun (fun τ : Icc 1 u ↦ Z τ.1) P)
    (hf_meas : Measurable f) (hf_mem : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ τ ∈ Icc 1 u, ∫ ω, f (Z τ ω) ∂P = μ)
    {pred : ∀ m : ℕ, (Icc 1 m → α) → Bool}
    (hpred_meas : ∀ m < u, Measurable (pred m))
    (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    P.real {ω |
      (∑ τ ∈ Icc 1 u, if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then 1 else 0) = n ∧
      (n : ℝ) * c ≤ ∑ τ ∈ Icc 1 u,
        if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then μ - f (Z τ ω) else 0} ≤
      Real.exp (-2 * (n : ℝ) * c ^ 2) := by
  let f' : α → ℝ := fun z ↦ 1 - f z
  have hf'_meas : Measurable f' := measurable_const.sub hf_meas
  have hf'_mem : ∀ z, f' z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦
    ⟨by linarith [(hf_mem z).2], by linarith [(hf_mem z).1]⟩
  have hμ' : ∀ τ ∈ Icc 1 u, ∫ ω, f' (Z τ ω) ∂P = 1 - μ := fun τ hτ ↦ by
    have hint : Integrable (fun ω ↦ f (Z τ ω)) P :=
      Integrable.of_mem_Icc 0 1 (hf_meas.comp (hZ_meas τ hτ)).aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ hf_mem (Z τ ω))
    dsimp [f']
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul, hμ τ hτ]
  have h := measureReal_predictable_pull_ge_le hZ_meas hZ_indep hf'_meas hf'_mem hμ' hpred_meas
    n hc
  have heq : ∀ ω, (∑ τ ∈ Icc 1 u,
      if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then f' (Z τ ω) - (1 - μ) else 0) =
      ∑ τ ∈ Icc 1 u,
        if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then μ - f (Z τ ω) else 0 := fun ω ↦ by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    dsimp [f']
    split_ifs <;> ring
  simpa only [heq] using h

end Papers.arxiv_2512_12016
