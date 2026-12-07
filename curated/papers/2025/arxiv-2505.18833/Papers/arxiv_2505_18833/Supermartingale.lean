module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Henzinger, Kaushik Mallik, Pouya
   Sadeghi, Đorđe Žikelić, "Supermartingale Certificates for Quantitative Omega-regular
   Verification and Control", arXiv:2505.18833, https://arxiv.org/abs/2505.18833. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18833.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.SubGaussian

/-!
# Repulsing Safety and Büchi Liveness Supermartingale Engines

This module proves unconditionally under standard Lean axioms the two supermartingale soundness
theorems invoked in the proof of Theorem 1 (`thm:soundness`, Section 3.2) of Henzinger, Mallik,
Sadeghi, and Žikelić (`arXiv:2505.18833`):

- `SDS.stopped`: the modified SDS `𝒮_new` that turns `{x | V(x) ≥ 0}` into an absorbing sink
  (Section 3.2).
- `repulsing_supermartingale_safe_ge`: quantitative safety bound
  `ℙ^{𝒮, π}_{x₀}[Safe({x | V(x) ≥ 0})] ≥ 1 - exp(8 * η * ε / M²)` (Wang et al. 2021, Theorem 5.1;
  equation `(eq:eq1)`), proved via Hoeffding's lemma (`hasSubgaussianMGF_of_mem_Icc`) and an
  exponential supermartingale / Ville argument.
- `buchi_liveness_supermartingale_prob_eq_one`: almost-sure recurrence-or-exit theorem
  `ℙ^{𝒮, π}_{x₀}[Büchi(T) ∪ Reach({x | V_safe(x) ≥ 0})] = 1` (Chakarov et al. 2016; equation
  `(eq:eq2)`), proved via a telescoping `lintegral` descent on the stopped process `SDS.stopped`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2505_18833

/-! ## Stopped SDS Construction (`f_new`, Section 3.2) -/

/-- The modified SDS turning `{x | 0 ≤ V x}` into an absorbing sink: transitions proceed via `S.f`
while `V x < 0` and remain constant at `x` once `0 ≤ V x` (Section 3.2). -/
def SDS.stopped {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
    (S : SDS X U W) (V : X → ℝ) (hV : Measurable V) : SDS X U W where
  d := S.d
  isProb := S.isProb
  f x u w := if V x < 0 then S.f x u w else x
  measurable_f :=
    Measurable.ite (measurableSet_lt (hV.comp measurable_fst) measurable_const)
      S.measurable_f measurable_fst
  init := S.init
  measurableSet_init := S.measurableSet_init

@[simp]
theorem SDS.stopped_d {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
    (S : SDS X U W) (V : X → ℝ) (hV : Measurable V) : (S.stopped V hV).d = S.d := by rfl

@[simp]
theorem SDS.stopped_disturbanceLaw {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace W] (S : SDS X U W) (V : X → ℝ) (hV : Measurable V) :
    (S.stopped V hV).disturbanceLaw = S.disturbanceLaw := by
  simp only [SDS.disturbanceLaw_eq, SDS.stopped_d]

@[simp]
theorem SDS.stopped_f {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
    (S : SDS X U W) (V : X → ℝ) (hV : Measurable V) (x : X) (u : U) (w : W) :
    (S.stopped V hV).f x u w = if V x < 0 then S.f x u w else x := by rfl

section StoppedTrajLemmas

variable {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]

private theorem stopped_traj_eq_of_lt (S : SDS X U W) (V : X → ℝ) (hV : Measurable V)
    (π : X → U) (x₀ : X) (w : ℕ → W) :
    ∀ t, (∀ k < t, V (S.traj π x₀ w k) < 0) →
      (S.stopped V hV).traj π x₀ w t = S.traj π x₀ w t := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [SDS.traj_zero]
  | succ t ih =>
    intro hlt
    have heq : (S.stopped V hV).traj π x₀ w t = S.traj π x₀ w t :=
      ih fun k hk ↦ hlt k (Nat.lt_succ_of_lt hk)
    rw [SDS.traj_succ, SDS.traj_succ, SDS.stopped_f, heq]
    exact ite_eq_left (hlt t (Nat.lt_succ_self t))

private theorem stopped_traj_const_of_nonneg (S : SDS X U W) (V : X → ℝ) (hV : Measurable V)
    (π : X → U) (x₀ : X) (w : ℕ → W) {t : ℕ} (ht : 0 ≤ V ((S.stopped V hV).traj π x₀ w t)) :
    ∀ m, (S.stopped V hV).traj π x₀ w (t + m) = (S.stopped V hV).traj π x₀ w t := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, SDS.traj_succ, SDS.stopped_f, ih]
    exact ite_eq_right (not_lt.2 ht)

private theorem stopped_traj_nonneg_of_exists_le (S : SDS X U W) (V : X → ℝ) (hV : Measurable V)
    (π : X → U) (x₀ : X) (w : ℕ → W) {N : ℕ}
    (hex : ∃ t ≤ N, 0 ≤ V (S.traj π x₀ w t)) :
    0 ≤ V ((S.stopped V hV).traj π x₀ w N) := by
  classical
  have hex' : ∃ t : ℕ, 0 ≤ V (S.traj π x₀ w t) := by
    obtain ⟨t, _, ht⟩ := hex
    exact ⟨t, ht⟩
  let t₀ := Nat.find hex'
  have ht₀_spec : 0 ≤ V (S.traj π x₀ w t₀) := Nat.find_spec hex'
  have ht₀_le : t₀ ≤ N := by
    obtain ⟨t, htN, ht⟩ := hex
    exact le_trans (Nat.find_min' hex' ht) htN
  have hlt : ∀ k < t₀, V (S.traj π x₀ w k) < 0 := fun k hk ↦
    lt_of_not_ge (Nat.find_min hex' hk)
  have heq : (S.stopped V hV).traj π x₀ w t₀ = S.traj π x₀ w t₀ :=
    stopped_traj_eq_of_lt S V hV π x₀ w t₀ hlt
  have hge : 0 ≤ V ((S.stopped V hV).traj π x₀ w t₀) := heq ▸ ht₀_spec
  have hstay := stopped_traj_const_of_nonneg S V hV π x₀ w hge (N - t₀)
  rw [Nat.add_sub_cancel' ht₀_le] at hstay
  rwa [hstay]

/-- The stopped trajectory remains almost surely inside any one-step-invariant set `I`. -/
private theorem stopped_traj_ae_mem_inv (S : SDS X U W) {π : X → U} (hπ : Measurable π)
    {I : Set X} (hI : MeasurableSet I) {V : X → ℝ} (hV : Measurable V)
    {x₀ : X} (hx₀ : x₀ ∈ I)
    (hInv : ∀ x ∈ I, V x < 0 → ∀ᵐ w ∂S.d, S.f x (π x) w ∈ I) :
    ∀ t : ℕ, ∀ᵐ w ∂S.disturbanceLaw, (S.stopped V hV).traj π x₀ w t ∈ I := by
  intro t
  induction t with
  | zero =>
    exact ae_of_all _ fun _ ↦ by simpa only [SDS.traj_zero] using hx₀
  | succ t ih =>
    have hYmeas : Measurable (fun w : ℕ → W ↦ (S.stopped V hV).traj π x₀ w (t + 1)) :=
      (S.stopped V hV).measurable_traj_eval hπ x₀ (t + 1)
    have hNull : S.disturbanceLaw {w | (S.stopped V hV).traj π x₀ w (t + 1) ∉ I} = 0 := by
      have hset : {w | (S.stopped V hV).traj π x₀ w (t + 1) ∉ I} =
          (fun w : ℕ → W ↦ (S.stopped V hV).traj π x₀ w (t + 1)) ⁻¹' Iᶜ := rfl
      rw [hset, ← lintegral_indicator_one (hI.compl.preimage hYmeas)]
      have hrew : ∀ w : ℕ → W,
          ((fun w : ℕ → W ↦ (S.stopped V hV).traj π x₀ w (t + 1)) ⁻¹' Iᶜ).indicator 1 w =
          (fun (p : Fin t → W) (u : W) ↦
            Iᶜ.indicator (fun _ ↦ (1 : ENNReal))
              ((S.stopped V hV).step π ((S.stopped V hV).prefixTraj π x₀ t p) u))
            (fun i : Fin t ↦ w i.1) (w t) := by
        intro w
        classical
        dsimp only
        rw [← (S.stopped V hV).traj_eq_prefixTraj π x₀ w t]
        have hstep_eq : (S.stopped V hV).traj π x₀ w (t + 1) =
            (S.stopped V hV).step π ((S.stopped V hV).traj π x₀ w t) (w t) :=
          (S.stopped V hV).traj_succ π x₀ w t
        rw [Set.indicator_apply, Set.indicator_apply]
        simp only [Set.mem_preimage, Set.mem_compl_iff, Pi.one_apply, hstep_eq]
      rw [lintegral_congr hrew]
      have hgMeas : Measurable (Function.uncurry fun (p : Fin t → W) (u : W) ↦
          Iᶜ.indicator (fun _ ↦ (1 : ENNReal))
            ((S.stopped V hV).step π ((S.stopped V hV).prefixTraj π x₀ t p) u)) :=
        (measurable_const.indicator hI.compl).comp
          (((S.stopped V hV).measurable_step hπ).comp
            ((((S.stopped V hV).measurable_prefixTraj hπ x₀ t).comp measurable_fst).prodMk
              measurable_snd))
      rw [S.lintegral_splitAt t hgMeas]
      refine lintegral_eq_zero_iff (hgMeas.lintegral_prod_right'.comp
        (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)) |>.2 ?_
      filter_upwards [ih] with w hw
      dsimp only [Function.comp_apply, Function.uncurry, Pi.zero_apply]
      rw [← (S.stopped V hV).traj_eq_prefixTraj π x₀ w t]
      by_cases hlt : V ((S.stopped V hV).traj π x₀ w t) < 0
      · have hae := hInv _ hw hlt
        refine lintegral_eq_zero_iff ((measurable_const.indicator hI.compl).comp
          (((S.stopped V hV).measurable_step hπ).comp measurable_prodMk_left)) |>.2 ?_
        filter_upwards [hae] with u hu
        simp [Set.indicator, SDS.step_apply, SDS.stopped_f, hlt, hu]
      · refine lintegral_eq_zero_iff ((measurable_const.indicator hI.compl).comp
          (((S.stopped V hV).measurable_step hπ).comp measurable_prodMk_left)) |>.2 ?_
        exact ae_of_all _ fun u ↦ by simp [Set.indicator, SDS.step_apply, SDS.stopped_f, hlt, hw]
    exact mem_ae_iff.2 hNull

end StoppedTrajLemmas

/-! ## Quantitative Repulsing Supermartingale Safety Bound (Wang et al. 2021, Theorem 5.1) -/

section RepulsingSafety

variable {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]

/-- One-step Hoeffding exponential supermartingale inequality: if `Δ` takes values a.e. in
`[a, a + M]` with `M > 0` and has expectation `≤ -ε`, then with `λ = 8 * ε / M²` we have
`∫ exp(λ * Δ) ≤ 1`. -/
private theorem integral_exp_le_one_of_mem_Icc {μ : Measure W} [IsProbabilityMeasure μ]
    {Δ : W → ℝ} (hΔ : Measurable Δ) {a M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hBdd : ∀ᵐ w ∂μ, Δ w ∈ Set.Icc a (a + M))
    (hMean : ∫ w, Δ w ∂μ ≤ -ε) :
    ∫ w, Real.exp ((8 * ε / M ^ 2) * Δ w) ∂μ ≤ 1 := by
  set lam : ℝ := 8 * ε / M ^ 2
  have hlam : 0 < lam := div_pos (mul_pos (by norm_num) hε) (sq_pos_of_pos hM)
  have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hΔ.aemeasurable hBdd
  have hmgf := hsubG.mgf_le lam
  have hnorm : (‖(a + M) - a‖₊ : ℝ) = M := by
    rw [add_sub_cancel_left, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hM]
  have hfac : ∫ w, Real.exp (lam * Δ w) ∂μ =
      Real.exp (lam * μ[Δ]) * ∫ w, Real.exp (lam * (Δ w - μ[Δ])) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfac]
  have hbound1 : ∫ w, Real.exp (lam * (Δ w - μ[Δ])) ∂μ ≤ Real.exp (M ^ 2 * lam ^ 2 / 8) := by
    refine hmgf.trans_eq ?_
    congr 1
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hnorm]
    ring
  calc
    Real.exp (lam * μ[Δ]) * ∫ w, Real.exp (lam * (Δ w - μ[Δ])) ∂μ
      ≤ Real.exp (lam * (-ε)) * Real.exp (M ^ 2 * lam ^ 2 / 8) := by
        refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hMean hlam.le))
          hbound1 (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (lam * (-ε) + M ^ 2 * lam ^ 2 / 8) := (Real.exp_add _ _).symm
    _ = Real.exp 0 := by
        congr 1
        dsimp [lam]
        field_simp
        ring
    _ = 1 := Real.exp_zero

/-- **Repulsing Supermartingale Theorem** (Wang et al. 2021, Theorem 5.1; equation `(eq:eq1)`):
If `V : X → ℝ` starts at `V x₀ ≤ η ≤ 0` inside a measurable invariant `I`, and whenever `x ∈ I`
with `V x < 0` we have one-step invariance in `I`, strict expected decrease by `ε > 0`, and
bounded differences in `[β, β + M]` (`M > 0`), then
`ℙ^{𝒮, π}_{x₀}[Safe({x | 0 ≤ V x})] ≥ 1 - exp(8 * η * ε / M²)`. -/
theorem repulsing_supermartingale_safe_ge (S : SDS X U W) {π : X → U} (hπ : Measurable π)
    {I : Set X} (hI : MeasurableSet I) {V : X → ℝ} (hV : Measurable V)
    {η ε M β : ℝ} (hη : η ≤ 0) (hε : 0 < ε) (hM : 0 < M)
    {x₀ : X} (hx₀ : x₀ ∈ I) (hInit : V x₀ ≤ η)
    (hInv : ∀ x ∈ I, V x < 0 → ∀ᵐ w ∂S.d, S.f x (π x) w ∈ I)
    (hDec : ∀ x ∈ I, V x < 0 → (∫ w, V (S.f x (π x) w) ∂S.d) + ε ≤ V x)
    (hBdd : ∀ x ∈ I, V x < 0 →
      ∀ᵐ w ∂S.d, β ≤ V x - V (S.f x (π x) w) ∧ V x - V (S.f x (π x) w) ≤ β + M) :
    ENNReal.ofReal (1 - Real.exp (8 * η * ε / M ^ 2)) ≤
      S.pathMeasure π x₀ (safe {x | 0 ≤ V x}) := by
  by_cases hη0 : η = 0
  · subst hη0
    simp
  have hηlt : η < 0 := lt_of_le_of_ne hη hη0
  set lam : ℝ := 8 * ε / M ^ 2
  have hlam : 0 < lam := div_pos (mul_pos (by norm_num) hε) (sq_pos_of_pos hM)
  let Sstop := S.stopped V hV
  let Z : ℕ → (ℕ → W) → ENNReal :=
    fun t w ↦ ENNReal.ofReal (Real.exp (lam * V (Sstop.traj π x₀ w t)))
  have hYinv : ∀ t : ℕ, ∀ᵐ w ∂S.disturbanceLaw, Sstop.traj π x₀ w t ∈ I :=
    stopped_traj_ae_mem_inv S hπ hI hV hx₀ hInv
  -- Step 1: One-step exponential supermartingale decrease on the stopped trajectory.
  have hOneStep : ∀ x ∈ I,
      ∫⁻ u, ENNReal.ofReal (Real.exp (lam * V (Sstop.step π x u))) ∂S.d ≤
        ENNReal.ofReal (Real.exp (lam * V x)) := by
    intro x hxI
    by_cases hlt : V x < 0
    · have hΔmeas : Measurable (fun u : W ↦ V (S.f x (π x) u) - V x) :=
        (hV.comp ((S.measurable_step hπ).comp measurable_prodMk_left)).sub measurable_const
      have hΔbdd : ∀ᵐ u ∂S.d, V (S.f x (π x) u) - V x ∈ Set.Icc (-β - M) (-β) := by
        filter_upwards [hBdd x hxI hlt] with u ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      have hΔbdd' : ∀ᵐ u ∂S.d, V (S.f x (π x) u) - V x ∈ Set.Icc (-β - M) ((-β - M) + M) := by
        filter_upwards [hΔbdd] with u hu
        simpa [sub_add_cancel] using hu
      have hVnext_bdd : ∀ᵐ u ∂S.d, V (S.f x (π x) u) ∈ Set.Icc (V x - β - M) (V x - β) := by
        filter_upwards [hBdd x hxI hlt] with u ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      have hVnext_int : Integrable (fun u : W ↦ V (S.f x (π x) u)) S.d :=
        Integrable.of_mem_Icc (V x - β - M) (V x - β)
          (hV.comp ((S.measurable_step hπ).comp measurable_prodMk_left)).aemeasurable hVnext_bdd
      have hMean : ∫ u, (V (S.f x (π x) u) - V x) ∂S.d ≤ -ε := by
        rw [integral_sub hVnext_int (integrable_const (V x)), integral_const,
          probReal_univ, one_smul]
        linarith [hDec x hxI hlt]
      have hexp1 : ∫ u, Real.exp (lam * (V (S.f x (π x) u) - V x)) ∂S.d ≤ 1 :=
        integral_exp_le_one_of_mem_Icc hΔmeas hM hε hΔbdd' hMean
      have hexp_int : Integrable (fun u : W ↦ Real.exp (lam * V (S.f x (π x) u))) S.d := by
        have hstep_meas : Measurable (fun u : W ↦ V (S.f x (π x) u)) :=
          hV.comp ((S.measurable_step hπ).comp measurable_prodMk_left)
        refine Integrable.of_mem_Icc (Real.exp (lam * (V x - β - M)))
          (Real.exp (lam * (V x - β))) (Real.continuous_exp.measurable.comp
            (measurable_const.mul hstep_meas)).aemeasurable ?_
        filter_upwards [hVnext_bdd] with u ⟨h1, h2⟩
        exact ⟨Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hlam.le),
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hlam.le)⟩
      have hexp_le : ∫ u, Real.exp (lam * V (S.f x (π x) u)) ∂S.d ≤ Real.exp (lam * V x) := by
        have hrew : (fun u : W ↦ Real.exp (lam * V (S.f x (π x) u))) =
            fun u ↦ Real.exp (lam * V x) * Real.exp (lam * (V (S.f x (π x) u) - V x)) := by
          funext u
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hrew, integral_const_mul]
        calc
          Real.exp (lam * V x) * ∫ u, Real.exp (lam * (V (S.f x (π x) u) - V x)) ∂S.d
            ≤ Real.exp (lam * V x) * 1 :=
              mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
          _ = Real.exp (lam * V x) := mul_one _
      have hstep_eq : ∀ u : W, Sstop.step π x u = S.f x (π x) u := by
        intro u
        simp [Sstop, SDS.step_apply, SDS.stopped_f, hlt]
      simp_rw [hstep_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hexp_le
    · have hstep_eq : ∀ u : W, Sstop.step π x u = x := by
        intro u
        simp [Sstop, SDS.step_apply, SDS.stopped_f, hlt]
      simp_rw [hstep_eq]
      rw [lintegral_const, measure_univ, mul_one]
  -- Step 2: Expected value `∫⁻ Z t` is non-increasing in `t`.
  have hDecZ : ∀ t : ℕ, ∫⁻ w, Z (t + 1) w ∂S.disturbanceLaw ≤ ∫⁻ w, Z t w ∂S.disturbanceLaw := by
    intro t
    have hrew : ∀ w : ℕ → W, Z (t + 1) w =
        (fun (p : Fin t → W) (u : W) ↦
          ENNReal.ofReal (Real.exp (lam * V (Sstop.step π (Sstop.prefixTraj π x₀ t p) u))))
          (fun i : Fin t ↦ w i.1) (w t) := by
      intro w
      dsimp only [Z]
      rw [← Sstop.traj_eq_prefixTraj π x₀ w t, SDS.traj_succ]
      rfl
    simp_rw [hrew]
    have hgMeas : Measurable (Function.uncurry fun (p : Fin t → W) (u : W) ↦
        ENNReal.ofReal (Real.exp (lam * V (Sstop.step π (Sstop.prefixTraj π x₀ t p) u)))) := by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hV.comp ?_)))
      exact (Sstop.measurable_step hπ).comp
        (((Sstop.measurable_prefixTraj hπ x₀ t).comp measurable_fst).prodMk measurable_snd)
    rw [S.lintegral_splitAt t hgMeas]
    refine lintegral_mono_ae ?_
    filter_upwards [hYinv t] with w hw
    rw [← Sstop.traj_eq_prefixTraj π x₀ w t]
    exact hOneStep _ hw
  have hBoundZ : ∀ N : ℕ, ∫⁻ w, Z N w ∂S.disturbanceLaw ≤
      ENNReal.ofReal (Real.exp (8 * η * ε / M ^ 2)) := by
    intro N
    induction N with
    | zero =>
      have hZ0 : ∫⁻ w, Z 0 w ∂S.disturbanceLaw = ENNReal.ofReal (Real.exp (lam * V x₀)) := by
        simp only [Z, SDS.traj_zero, lintegral_const, measure_univ, mul_one]
      rw [hZ0]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hlam_eq : lam * η = 8 * η * ε / M ^ 2 := by
        dsimp [lam]
        ring
      rw [← hlam_eq]
      exact mul_le_mul_of_nonneg_left hInit hlam.le
    | succ N ih => exact (hDecZ N).trans ih
  -- Step 3: Markov inequality at finite horizon `N` and monotone limit `N → ∞`.
  let E : ℕ → Set (ℕ → W) := fun N ↦ {w | ∃ t ≤ N, 0 ≤ V (S.traj π x₀ w t)}
  have hEbound : ∀ N : ℕ,
      S.disturbanceLaw (E N) ≤ ENNReal.ofReal (Real.exp (8 * η * ε / M ^ 2)) := by
    intro N
    have hsub : E N ⊆ {w | 1 ≤ Z N w} := by
      intro w hw
      have hge : 0 ≤ V (Sstop.traj π x₀ w N) := stopped_traj_nonneg_of_exists_le S V hV π x₀ w hw
      have hexp : 1 ≤ Real.exp (lam * V (Sstop.traj π x₀ w N)) := by
        simpa using Real.exp_le_exp.2 (mul_nonneg hlam.le hge)
      simpa [Z] using ENNReal.ofReal_le_ofReal hexp
    have hmarkov : S.disturbanceLaw {w | 1 ≤ Z N w} ≤ ∫⁻ w, Z N w ∂S.disturbanceLaw := by
      have hZmeas : Measurable (Z N) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hV.comp (Sstop.measurable_traj_eval hπ x₀ N))))
      simpa using mul_meas_ge_le_lintegral₀ hZmeas.aemeasurable 1
    exact (measure_mono hsub).trans (hmarkov.trans (hBoundZ N))
  have hEmono : Monotone E := fun m n hmn w ⟨t, htm, ht⟩ ↦ ⟨t, le_trans htm hmn, ht⟩
  have hReach : S.pathMeasure π x₀ (reach {x | 0 ≤ V x}) ≤
      ENNReal.ofReal (Real.exp (8 * η * ε / M ^ 2)) := by
    have hUmeas : MeasurableSet {x : X | 0 ≤ V x} := measurableSet_le measurable_const hV
    rw [S.pathMeasure_apply hπ x₀ (measurableSet_reach hUmeas)]
    have hunion : S.traj π x₀ ⁻¹' reach {x | 0 ≤ V x} = ⋃ N : ℕ, E N := by
      ext w
      simp only [Set.mem_preimage, mem_reach_iff, Set.mem_ofPred_eq, Set.mem_iUnion, E]
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨t, t, le_rfl, ht⟩
      · rintro ⟨N, t, _, ht⟩
        exact ⟨t, ht⟩
    rw [hunion, hEmono.measure_iUnion]
    exact iSup_le hEbound
  -- Step 4: Complement to obtain the lower bound on `Safe({x | 0 ≤ V x})`.
  have : IsProbabilityMeasure (S.pathMeasure π x₀) := S.isProbabilityMeasure_pathMeasure hπ x₀
  have hUmeas : MeasurableSet {x : X | 0 ≤ V x} := measurableSet_le measurable_const hV
  have hSafeEq : S.pathMeasure π x₀ (safe {x | 0 ≤ V x}) =
      1 - S.pathMeasure π x₀ (reach {x | 0 ≤ V x}) := by
    rw [safe_eq_compl_reach, prob_compl_eq_one_sub (measurableSet_reach hUmeas)]
  rw [hSafeEq, ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hReach 1

end RepulsingSafety

/-! ## Almost-Sure Büchi Liveness Supermartingale Theorem (Chakarov et al. 2016) -/

section BuchiLiveness

variable {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]

/-- **Büchi Liveness Supermartingale Theorem** (Chakarov et al. 2016; equation `(eq:eq2)`):
If `V_live : X → ℝ` is non-negative on a measurable invariant `I`, strictly decreases in
expectation by `εL > 0` on `I ∩ {V_safe < 0} \ T`, and increases in expectation by at most
`ML > 0` on `I ∩ {V_safe < 0} ∩ T`, then almost surely every path either visits `T` infinitely
often or eventually reaches `{x | 0 ≤ V_safe x}`:
`ℙ^{𝒮, π}_{x₀}[Büchi(T) ∪ Reach({x | 0 ≤ V_safe x})] = 1`. -/
theorem buchi_liveness_supermartingale_prob_eq_one (S : SDS X U W) {π : X → U} (hπ : Measurable π)
    {I T : Set X} (hI : MeasurableSet I) (hT : MeasurableSet T)
    {Vsafe Vlive : X → ℝ} (hVsafe : Measurable Vsafe) (hVlive : Measurable Vlive)
    {εL ML : ℝ} (hεL : 0 < εL) (hML : 0 < ML)
    {x₀ : X} (hx₀ : x₀ ∈ I)
    (hInv : ∀ x ∈ I, Vsafe x < 0 → ∀ᵐ w ∂S.d, S.f x (π x) w ∈ I)
    (hNonneg : ∀ x ∈ I, 0 ≤ Vlive x)
    (hInt : ∀ x ∈ I, Vsafe x < 0 → Integrable (fun w ↦ Vlive (S.f x (π x) w)) S.d)
    (hDec : ∀ x ∈ I, Vsafe x < 0 → x ∉ T →
      (∫ w, Vlive (S.f x (π x) w) ∂S.d) + εL ≤ Vlive x)
    (hInc : ∀ x ∈ I, Vsafe x < 0 → x ∈ T →
      ∫ w, Vlive (S.f x (π x) w) ∂S.d ≤ Vlive x + ML) :
    S.pathMeasure π x₀ (buchi T ∪ reach {x | 0 ≤ Vsafe x}) = 1 := by
  let Sstop := S.stopped Vsafe hVsafe
  let T' : Set X := T ∪ {x | 0 ≤ Vsafe x}
  have hT' : MeasurableSet T' := hT.union (measurableSet_le measurable_const hVsafe)
  have hYinv : ∀ t : ℕ, ∀ᵐ w ∂S.disturbanceLaw, Sstop.traj π x₀ w t ∈ I :=
    stopped_traj_ae_mem_inv S hπ hI hVsafe hx₀ hInv
  let L : ℕ → (ℕ → W) → ENNReal := fun t w ↦ ENNReal.ofReal (Vlive (Sstop.traj π x₀ w t))
  -- Step 1: One-step lintegral inequalities for `Vlive` on the stopped SDS.
  have hStepBound : ∀ x ∈ I,
      ∫⁻ u, ENNReal.ofReal (Vlive (Sstop.step π x u)) ∂S.d ≤
        ENNReal.ofReal (Vlive x) + ENNReal.ofReal ML := by
    intro x hxI
    by_cases hlt : Vsafe x < 0
    · have hstep_eq : ∀ u : W, Sstop.step π x u = S.f x (π x) u := fun u ↦ by
        simp [Sstop, SDS.step_apply, SDS.stopped_f, hlt]
      simp_rw [hstep_eq]
      have hnn : ∀ᵐ u ∂S.d, 0 ≤ Vlive (S.f x (π x) u) := by
        filter_upwards [hInv x hxI hlt] with u hu using hNonneg _ hu
      rw [← ofReal_integral_eq_lintegral_ofReal (hInt x hxI hlt) hnn,
        ← ENNReal.ofReal_add (hNonneg x hxI) hML.le]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hxT : x ∈ T
      · exact hInc x hxI hlt hxT
      · linarith [hDec x hxI hlt hxT]
    · have hstep_eq : ∀ u : W, Sstop.step π x u = x := fun u ↦ by
        simp [Sstop, SDS.step_apply, SDS.stopped_f, hlt]
      simp_rw [hstep_eq]
      rw [lintegral_const, measure_univ, mul_one]
      exact le_self_add
  have hStepDec : ∀ x ∈ I, x ∉ T' →
      (∫⁻ u, ENNReal.ofReal (Vlive (Sstop.step π x u)) ∂S.d) + ENNReal.ofReal εL ≤
        ENNReal.ofReal (Vlive x) := by
    intro x hxI hxnot
    have hxnotT : x ∉ T := fun h ↦ hxnot (Or.inl h)
    have hlt : Vsafe x < 0 := lt_of_not_ge fun h ↦ hxnot (Or.inr h)
    have hstep_eq : ∀ u : W, Sstop.step π x u = S.f x (π x) u := fun u ↦ by
      simp [Sstop, SDS.step_apply, SDS.stopped_f, hlt]
    simp_rw [hstep_eq]
    have hnn : ∀ᵐ u ∂S.d, 0 ≤ Vlive (S.f x (π x) u) := by
      filter_upwards [hInv x hxI hlt] with u hu using hNonneg _ hu
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt x hxI hlt) hnn,
      ← ENNReal.ofReal_add (integral_nonneg_of_ae hnn) hεL.le]
    exact ENNReal.ofReal_le_ofReal (hDec x hxI hlt hxnotT)
  -- Step 2: `∫⁻ L N < ∞` for every `N : ℕ`.
  have hFinL : ∀ N : ℕ, ∫⁻ w, L N w ∂S.disturbanceLaw ≠ ⊤ := by
    intro N
    have hBound : ∫⁻ w, L N w ∂S.disturbanceLaw ≤
        ENNReal.ofReal (Vlive x₀) + (N : ENNReal) * ENNReal.ofReal ML := by
      induction N with
      | zero =>
        simp only [L, SDS.traj_zero, lintegral_const, measure_univ, mul_one, Nat.cast_zero,
          zero_mul, add_zero, le_rfl]
      | succ N ih =>
        have hrew : ∀ w : ℕ → W, L (N + 1) w =
            (fun (p : Fin N → W) (u : W) ↦
              ENNReal.ofReal (Vlive (Sstop.step π (Sstop.prefixTraj π x₀ N p) u)))
              (fun i : Fin N ↦ w i.1) (w N) := by
          intro w
          dsimp only [L]
          rw [← Sstop.traj_eq_prefixTraj π x₀ w N, SDS.traj_succ]
          rfl
        simp_rw [hrew]
        have hgMeas : Measurable (Function.uncurry fun (p : Fin N → W) (u : W) ↦
            ENNReal.ofReal (Vlive (Sstop.step π (Sstop.prefixTraj π x₀ N p) u))) :=
          ENNReal.measurable_ofReal.comp (hVlive.comp ((Sstop.measurable_step hπ).comp
            (((Sstop.measurable_prefixTraj hπ x₀ N).comp measurable_fst).prodMk measurable_snd)))
        rw [S.lintegral_splitAt N hgMeas]
        have hstepN : ∫⁻ w, (∫⁻ u,
              ENNReal.ofReal (Vlive (Sstop.step π (Sstop.prefixTraj π x₀ N (fun i : Fin N ↦ w i.1))
                u)) ∂S.d) ∂S.disturbanceLaw ≤
            (∫⁻ w, L N w ∂S.disturbanceLaw) + ENNReal.ofReal ML := by
          have hadd : (∫⁻ w, L N w ∂S.disturbanceLaw) + ENNReal.ofReal ML =
              ∫⁻ w, (L N w + ENNReal.ofReal ML) ∂S.disturbanceLaw := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          rw [hadd]
          refine lintegral_mono_ae ?_
          filter_upwards [hYinv N] with w hw
          rw [← Sstop.traj_eq_prefixTraj π x₀ w N]
          exact hStepBound _ hw
        calc
          _ ≤ (∫⁻ w, L N w ∂S.disturbanceLaw) + ENNReal.ofReal ML := hstepN
          _ ≤ (ENNReal.ofReal (Vlive x₀) + (N : ENNReal) * ENNReal.ofReal ML) +
                ENNReal.ofReal ML := by gcongr
          _ = ENNReal.ofReal (Vlive x₀) + ((N + 1 : ℕ) : ENNReal) * ENNReal.ofReal ML := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top⟩) hBound
  -- Step 3: For each fixed `N : ℕ`, the event `∀ t ≥ N, Y t ∉ T'` has measure `0`.
  have hNeverAfter : ∀ N : ℕ, S.disturbanceLaw {w | ∀ t ≥ N, Sstop.traj π x₀ w t ∉ T'} = 0 := by
    intro N
    let A : ℕ → Set (ℕ → W) := fun k ↦ {w | ∀ j < k, Sstop.traj π x₀ w (N + j) ∉ T'}
    let Ainf : Set (ℕ → W) := {w | ∀ t ≥ N, Sstop.traj π x₀ w t ∉ T'}
    have hAmeas : ∀ k, MeasurableSet (A k) := by
      intro k
      have hEq : A k = ⋂ j : Fin k,
          (fun w : ℕ → W ↦ Sstop.traj π x₀ w (N + j.1)) ⁻¹' T'ᶜ := by
        ext w
        simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
        exact ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩
      rw [hEq]
      exact MeasurableSet.iInter fun j ↦
        hT'.compl.preimage (Sstop.measurable_traj_eval hπ x₀ (N + j.1))
    have hAsub : ∀ k, Ainf ⊆ A k := by
      intro k w hw j _
      exact hw (N + j) (Nat.le_add_right N j)
    -- Prefix-only indicator for `A (k + 1)` using only the first `N + k` disturbances.
    let Apref : (k : ℕ) → Set (Fin (N + k) → W) := fun k ↦
      {p | ∀ j : Fin (k + 1),
        Sstop.prefixTraj π x₀ (N + j.1)
          (fun i : Fin (N + j.1) ↦ p ⟨i.1, by omega⟩) ∉ T'}
    have hApref_meas : ∀ k, MeasurableSet (Apref k) := by
      intro k
      have hEq : Apref k = ⋂ j : Fin (k + 1),
          (fun p : Fin (N + k) → W ↦
            Sstop.prefixTraj π x₀ (N + j.1)
              (fun i : Fin (N + j.1) ↦ p ⟨i.1, by omega⟩)) ⁻¹' T'ᶜ := by
        ext p
        simp [Apref]
      rw [hEq]
      refine MeasurableSet.iInter fun j ↦ hT'.compl.preimage ?_
      exact (Sstop.measurable_prefixTraj hπ x₀ (N + j.1)).comp
        (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (a := (⟨i.1, by omega⟩ : Fin (N + k))))
    have hApref_eq : ∀ k (w : ℕ → W),
        (fun i : Fin (N + k) ↦ w i.1) ∈ Apref k ↔ w ∈ A (k + 1) := by
      intro k w
      simp only [Apref, A, Set.mem_ofPred_eq]
      constructor
      · intro h j hj
        have := h ⟨j, hj⟩
        rwa [← Sstop.traj_eq_prefixTraj π x₀ w (N + j)] at this
      · intro h j
        rw [← Sstop.traj_eq_prefixTraj π x₀ w (N + j.1)]
        exact h j.1 j.2
    -- One-step descent: `∫⁻_{A (k+1)} L (N+k+1) + εL * ν(A (k+1)) ≤ ∫⁻_{A k} L (N+k)`.
    have hStepA : ∀ k : ℕ,
        (∫⁻ w in A (k + 1), L (N + (k + 1)) w ∂S.disturbanceLaw) +
            ENNReal.ofReal εL * S.disturbanceLaw (A (k + 1)) ≤
          ∫⁻ w in A k, L (N + k) w ∂S.disturbanceLaw := by
      intro k
      rw [← lintegral_indicator (hAmeas (k + 1)), ← lintegral_indicator (hAmeas k)]
      have hLHS_rew : ∀ w : ℕ → W,
          (A (k + 1)).indicator (L (N + (k + 1))) w =
            (fun (p : Fin (N + k) → W) (u : W) ↦
              (Apref k).indicator (fun _ ↦ (1 : ENNReal)) p *
                ENNReal.ofReal (Vlive (Sstop.step π (Sstop.prefixTraj π x₀ (N + k) p) u)))
              (fun i : Fin (N + k) ↦ w i.1) (w (N + k)) := by
        intro w
        have hmem := hApref_eq k w
        by_cases hw : w ∈ A (k + 1)
        · have hp : (fun i : Fin (N + k) ↦ w i.1) ∈ Apref k := hmem.2 hw
          simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hp, one_mul, L]
          rw [← Sstop.traj_eq_prefixTraj π x₀ w (N + k), ← Nat.add_assoc, SDS.traj_succ]
          rfl
        · have hp : (fun i : Fin (N + k) ↦ w i.1) ∉ Apref k := fun h ↦ hw (hmem.1 h)
          simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem hp, zero_mul]
      simp_rw [hLHS_rew]
      have hgMeas : Measurable (Function.uncurry fun (p : Fin (N + k) → W) (u : W) ↦
          (Apref k).indicator (fun _ ↦ (1 : ENNReal)) p *
            ENNReal.ofReal (Vlive (Sstop.step π (Sstop.prefixTraj π x₀ (N + k) p) u))) := by
        refine Measurable.mul
          ((measurable_const.indicator (hApref_meas k)).comp measurable_fst) ?_
        exact ENNReal.measurable_ofReal.comp (hVlive.comp ((Sstop.measurable_step hπ).comp
          (((Sstop.measurable_prefixTraj hπ x₀ (N + k)).comp measurable_fst).prodMk
            measurable_snd)))
      rw [S.lintegral_splitAt (N + k) hgMeas]
      have hterm2 : ENNReal.ofReal εL * S.disturbanceLaw (A (k + 1)) =
          ∫⁻ w, (A (k + 1)).indicator (fun _ ↦ ENNReal.ofReal εL) w ∂S.disturbanceLaw := by
        rw [lintegral_indicator (hAmeas (k + 1)), setLIntegral_const]
      rw [hterm2, ← lintegral_add_right _ (measurable_const.indicator (hAmeas (k + 1)))]
      refine lintegral_mono_ae ?_
      filter_upwards [hYinv (N + k)] with w hwI
      by_cases hwA : w ∈ A (k + 1)
      · have hp : (fun i : Fin (N + k) ↦ w i.1) ∈ Apref k := (hApref_eq k w).2 hwA
        have hwAk : w ∈ A k := fun j hj ↦ hwA j (Nat.lt_succ_of_lt hj)
        have hnotT' : Sstop.traj π x₀ w (N + k) ∉ T' := hwA k (Nat.lt_succ_self k)
        simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hwA, Set.indicator_of_mem hwAk,
          one_mul]
        rw [← Sstop.traj_eq_prefixTraj π x₀ w (N + k)]
        exact hStepDec _ hwI hnotT'
      · have hp : (fun i : Fin (N + k) ↦ w i.1) ∉ Apref k := fun h ↦ hwA ((hApref_eq k w).1 h)
        simp only [Set.indicator_of_notMem hp, Set.indicator_of_notMem hwA, zero_mul,
          lintegral_zero, add_zero, zero_le]
    -- Telescoping induction on `K`.
    have hTele : ∀ K : ℕ,
        (∫⁻ w in A K, L (N + K) w ∂S.disturbanceLaw) +
            (K : ENNReal) * (ENNReal.ofReal εL * S.disturbanceLaw Ainf) ≤
          ∫⁻ w, L N w ∂S.disturbanceLaw := by
      intro K
      induction K with
      | zero =>
        have hA0 : A 0 = Set.univ := by
          ext w
          simp [A]
        simp [hA0]
      | succ K ih =>
        have hmono : ENNReal.ofReal εL * S.disturbanceLaw Ainf ≤
            ENNReal.ofReal εL * S.disturbanceLaw (A (K + 1)) :=
          mul_le_mul_right (measure_mono (hAsub (K + 1))) (ENNReal.ofReal εL)
        calc
          (∫⁻ w in A (K + 1), L (N + (K + 1)) w ∂S.disturbanceLaw) +
              ((K + 1 : ℕ) : ENNReal) * (ENNReal.ofReal εL * S.disturbanceLaw Ainf)
            = ((∫⁻ w in A (K + 1), L (N + (K + 1)) w ∂S.disturbanceLaw) +
                ENNReal.ofReal εL * S.disturbanceLaw Ainf) +
              (K : ENNReal) * (ENNReal.ofReal εL * S.disturbanceLaw Ainf) := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
              ring
          _ ≤ ((∫⁻ w in A (K + 1), L (N + (K + 1)) w ∂S.disturbanceLaw) +
                ENNReal.ofReal εL * S.disturbanceLaw (A (K + 1))) +
              (K : ENNReal) * (ENNReal.ofReal εL * S.disturbanceLaw Ainf) := by
              gcongr
          _ ≤ (∫⁻ w in A K, L (N + K) w ∂S.disturbanceLaw) +
              (K : ENNReal) * (ENNReal.ofReal εL * S.disturbanceLaw Ainf) := by
              gcongr
              exact hStepA K
          _ ≤ ∫⁻ w, L N w ∂S.disturbanceLaw := ih
    -- Conclude `S.disturbanceLaw Ainf = 0` from finiteness of `∫⁻ L N`.
    by_contra hne
    have hpos : 0 < ENNReal.ofReal εL * S.disturbanceLaw Ainf :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.2 hεL).ne' hne
    have hle : ∀ K : ℕ, (K : ENNReal) * (ENNReal.ofReal εL * S.disturbanceLaw Ainf) ≤
        ∫⁻ w, L N w ∂S.disturbanceLaw := fun K ↦ le_trans le_add_self (hTele K)
    have htop : (⨆ K : ℕ, (K : ENNReal) * (ENNReal.ofReal εL * S.disturbanceLaw Ainf)) ≤
        ∫⁻ w, L N w ∂S.disturbanceLaw := iSup_le hle
    have hinf : (⨆ K : ℕ, (K : ENNReal) * (ENNReal.ofReal εL * S.disturbanceLaw Ainf)) = ⊤ := by
      rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul hpos.ne']
    rw [hinf] at htop
    exact hFinL N (top_le_iff.1 htop)
  -- Step 4: Combine across `N : ℕ` and relate stopped `Büchi(T')` back to `S.traj`.
  have hBuchiStopped : S.disturbanceLaw {w | ¬ (∃ᶠ t in atTop, Sstop.traj π x₀ w t ∈ T')} = 0 := by
    have hUnion : {w | ¬ (∃ᶠ t in atTop, Sstop.traj π x₀ w t ∈ T')} =
        ⋃ N : ℕ, {w | ∀ t ≥ N, Sstop.traj π x₀ w t ∉ T'} := by
      ext w
      simp [Filter.frequently_atTop]
    rw [hUnion]
    exact measure_iUnion_null hNeverAfter
  have hEqEvent : S.traj π x₀ ⁻¹' (buchi T ∪ reach {x | 0 ≤ Vsafe x}) =
      {w | ∃ᶠ t in atTop, Sstop.traj π x₀ w t ∈ T'} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_union, mem_buchi_iff, mem_reach_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (hB | ⟨t, ht⟩)
      · by_cases hReach : ∃ k, 0 ≤ Vsafe (S.traj π x₀ w k)
        · obtain ⟨k, hk⟩ := hReach
          have hge := stopped_traj_nonneg_of_exists_le S Vsafe hVsafe π x₀ w ⟨k, le_rfl, hk⟩
          rw [Filter.frequently_atTop]
          intro N
          refine ⟨max N k, le_max_left N k, Or.inr ?_⟩
          have hstay := stopped_traj_const_of_nonneg S Vsafe hVsafe π x₀ w hge (max N k - k)
          rw [Nat.add_sub_cancel' (le_max_right N k)] at hstay
          rwa [hstay]
        · push Not at hReach
          refine hB.mono fun t ht ↦ Or.inl ?_
          rwa [stopped_traj_eq_of_lt S Vsafe hVsafe π x₀ w t (fun k _ ↦ hReach k)]
      · have hge := stopped_traj_nonneg_of_exists_le S Vsafe hVsafe π x₀ w ⟨t, le_rfl, ht⟩
        rw [Filter.frequently_atTop]
        intro N
        refine ⟨max N t, le_max_left N t, Or.inr ?_⟩
        have hstay := stopped_traj_const_of_nonneg S Vsafe hVsafe π x₀ w hge (max N t - t)
        rw [Nat.add_sub_cancel' (le_max_right N t)] at hstay
        rwa [hstay]
    · intro hfreq
      by_cases hReach : ∃ k, 0 ≤ Vsafe (S.traj π x₀ w k)
      · exact Or.inr hReach
      · push Not at hReach
        left
        refine hfreq.mono fun t ht ↦ ?_
        have heq := stopped_traj_eq_of_lt S Vsafe hVsafe π x₀ w t (fun k _ ↦ hReach k)
        rw [heq] at ht
        rcases ht with htT | hge
        · exact htT
        · exact absurd hge (not_le.2 (hReach t))
  have hEventMeas : MeasurableSet (buchi T ∪ reach {x | 0 ≤ Vsafe x}) :=
    (measurableSet_buchi hT).union (measurableSet_reach (measurableSet_le measurable_const hVsafe))
  rw [S.pathMeasure_apply hπ x₀ hEventMeas, hEqEvent]
  have hCompl : S.disturbanceLaw {w | ∃ᶠ t in atTop, Sstop.traj π x₀ w t ∈ T'}ᶜ = 0 := by
    simpa [Set.compl_def] using hBuchiStopped
  have hMeasS : MeasurableSet {w | ∃ᶠ t in atTop, Sstop.traj π x₀ w t ∈ T'} :=
    (measurableSet_buchi hT').preimage (Sstop.measurable_traj hπ x₀)
  rw [prob_compl_eq_zero_iff hMeasS] at hCompl
  exact hCompl

end BuchiLiveness

end Papers.arxiv_2505_18833

end
