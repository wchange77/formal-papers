module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19131.EndingRuntime
public import Papers.arxiv_2605_19131.MiddleTransition

import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Dominating-Opinion Limit Law and Canonical Multi-Phase Sandwich

This module proves **Theorem 1.2**, the symmetric initial configuration
identities (`X_0 = n / 2`), the explicit Gaussian integral formula, and the canonical multi-phase
domination and runtime sandwich from Section 1 of Julian Becker and Konstantinos Panagiotou,
*Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`), verified under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19131.IsConsensusProcess.measureReal_eval_zero_eq_self_of_half` and
  `IsConsensusProcess.measureReal_dominatingOpinion_X_eq_half`: exact symmetry `P(X_t = 0) =
  P(X_t = n)` and `P(D_n = X) = P(D_n = Y) = 1 / 2` when `X_0 = n / 2` (Section 1.1, line 178).
* `Papers.arxiv_2605_19131.measureReal_Ici_zero_asympGaussian_eq_integral` and
  `measureReal_Ici_zero_asympGaussian_mem_Ioo`: explicit Gaussian integral formula for
  `P(Z ≥ 0) ∈ (0, 1)` (Section 1, line 123).
* `Papers.arxiv_2605_19131.exists_consensusLaw_dominatingOpinion_and_runtime_sandwich`: canonical
  multi-phase domination and runtime sandwich starting from any mesoscopic initial bias.
* `Papers.arxiv_2605_19131.tendsto_measureReal_dominatingOpinion_X` and
  `tendsto_measureReal_dominatingOpinion_Y`: **Theorem 1.2**.

## Source correspondence

* Section 1 (`\label{ssec:model}`, `main.tex:122–125, 178, 251–271`).
* Section 2.2 (`main.tex:636–649`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

/-! ### `X_0 = n / 2` Symmetry and Explicit Gaussian Integral -/

/-- Symmetric starting-state identity (Section 1.1, line 178): when `X_0 = n / 2` under a
symmetric `[0, 1]`-preserving update function `f`, `P(X_t = 0) = P(X_t = n)` at every round `t`. -/
theorem IsConsensusProcess.measureReal_eval_zero_eq_self_of_half {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, 1 - f (1 - x) = f x) {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n ((n : ℝ) / 2) X P) (t : ℕ) :
    P.real {ω | X t ω = 0} = P.real {ω | X t ω = (n : ℝ)} := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhalf_mem : (n : ℝ) / 2 ∈ Icc (0 : ℝ) (n : ℝ) := ⟨by positivity, by linarith⟩
  have hY : IsConsensusProcess f n ((n : ℝ) / 2) (Papers.arxiv_2605_19131.minorityCount n X) P :=
    (show (n : ℝ) - (n : ℝ) / 2 = (n : ℝ) / 2 by ring) ▸ hX.minorityCount hf hsym hn hhalf_mem
  have hset : ({ω : Ω | X t ω = 0} : Set Ω) =
      {ω | Papers.arxiv_2605_19131.minorityCount n X t ω = (n : ℝ)} := by
    ext ω; simp only [minorityCount_apply, mem_ofPred_eq, sub_eq_self]
  have hm : MeasurableSet ((fun w : ℕ → ℝ ↦ w t) ⁻¹' {(n : ℝ)}) :=
    (measurableSet_singleton _).preimage (measurable_pi_apply t)
  rw [hset,
    show ({ω : Ω | Papers.arxiv_2605_19131.minorityCount n X t ω = (n : ℝ)} : Set Ω) =
      (fun ω s ↦ Papers.arxiv_2605_19131.minorityCount n X s ω) ⁻¹'
        ((fun w : ℕ → ℝ ↦ w t) ⁻¹' {(n : ℝ)}) from rfl,
    hY.measureReal_path_preimage hm,
    show ({ω : Ω | X t ω = (n : ℝ)} : Set Ω) =
      (fun ω s ↦ X s ω) ⁻¹' ((fun w : ℕ → ℝ ↦ w t) ⁻¹' {(n : ℝ)}) from rfl,
    hX.measureReal_path_preimage hm]

/-- Symmetric dominating-opinion probabilities when `X_0 = n / 2`: under symmetric `f` with
absorbing endpoints `f(0) = 0`, `f(1) = 1` and `1 ≤ n`, both opinions win with probability
`1 / 2`. -/
theorem IsConsensusProcess.measureReal_dominatingOpinion_X_eq_half {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, 1 - f (1 - x) = f x) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n ((n : ℝ) / 2) X P) :
    P.real {ω | dominatingOpinion n X ω = some Opinion.X} = 1 / 2 ∧
      P.real {ω | dominatingOpinion n X ω = some Opinion.Y} = 1 / 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhalf_mem : (n : ℝ) / 2 ∈ Icc (0 : ℝ) (n : ℝ) := ⟨by positivity, by linarith⟩
  have hY : IsConsensusProcess f n ((n : ℝ) / 2) (Papers.arxiv_2605_19131.minorityCount n X) P :=
    (show (n : ℝ) - (n : ℝ) / 2 = (n : ℝ) / 2 by ring) ▸ hX.minorityCount hf hsym hn hhalf_mem
  have hm : MeasurableSet (dominatingOpinion n coordProcess ⁻¹' {some Opinion.X}) :=
    (measurableSet_singleton _).preimage (measurable_dominatingOpinion_coordProcess n)
  have hsetY : ({ω : Ω | dominatingOpinion n X ω = some Opinion.Y} : Set Ω) =
      (fun ω s ↦ Papers.arxiv_2605_19131.minorityCount n X s ω) ⁻¹'
        (dominatingOpinion n coordProcess ⁻¹' {some Opinion.X}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, dominatingOpinion_eq_some_Y_iff,
      dominatingOpinion_eq_some_X_iff, coordProcess_apply, minorityCount_apply, sub_sub_cancel]
  have hsetX : ({ω : Ω | dominatingOpinion n X ω = some Opinion.X} : Set Ω) =
      (fun ω s ↦ X s ω) ⁻¹' (dominatingOpinion n coordProcess ⁻¹' {some Opinion.X}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, dominatingOpinion_eq_some_X_iff,
      coordProcess_apply, minorityCount_apply]
  have heq : P.real {ω | dominatingOpinion n X ω = some Opinion.Y} =
      P.real {ω | dominatingOpinion n X ω = some Opinion.X} := by
    rw [hsetY, hsetX, hY.measureReal_path_preimage hm, hX.measureReal_path_preimage hm]
  have hsum := hX.measureReal_dominatingOpinion_add_eq_one hf hf0 hf1 hn
  exact ⟨by linarith, by linarith⟩

/-- Explicit Gaussian integral representation for `P(Z ≥ 0)` with `Z ~ N(d, 1 / (4(γ^2 - 1)))`
(Section 1, line 123). -/
theorem measureReal_Ici_zero_asympGaussian_eq_integral {γ : ℝ} (hγ : 1 < γ) (d : ℝ) :
    (gaussianReal d (asympVar γ)).real (Ici (0 : ℝ)) =
      √(2 * (γ ^ 2 - 1) / Real.pi) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-2 * (γ ^ 2 - 1) * (t - d) ^ 2) := by
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hγ
  have hγ2_pos : 0 < γ ^ 2 - 1 := by nlinarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hae_set : (Ici (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioi (0 : ℝ) := by
    have hdiff : Ici (0 : ℝ) \ Ioi (0 : ℝ) = {(0 : ℝ)} := by
      ext x; simp only [Set.mem_sdiff, mem_Ici, mem_Ioi, not_lt, mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
    exact ae_eq_set.mpr ⟨by rw [hdiff, measure_singleton],
      by rw [Set.sdiff_eq_empty.mpr Ioi_subset_Ici_self, measure_empty]⟩
  rw [measureReal_def, gaussianReal_apply_eq_integral d hv (Ici 0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ ↦
      gaussianPDFReal_nonneg d (asympVar γ) x),
    setIntegral_congr_set hae_set]
  have hpdf : ∀ t : ℝ, gaussianPDFReal d (asympVar γ) t =
      √(2 * (γ ^ 2 - 1) / Real.pi) * Real.exp (-2 * (γ ^ 2 - 1) * (t - d) ^ 2) := fun t ↦ by
    rw [gaussianPDFReal_def]
    dsimp only
    rw [coe_asympVar_of_gt_one hγ]
    congr 1
    · have hinside : 2 * Real.pi * (1 / (4 * (γ ^ 2 - 1))) =
          (2 * (γ ^ 2 - 1) / Real.pi)⁻¹ := by
        field_simp [hpi_pos.ne', hγ2_pos.ne']
        ring
      rw [hinside, Real.sqrt_inv, inv_inv]
    · congr 1
      field_simp [hγ2_pos.ne']
      ring
  simp_rw [hpdf, integral_const_mul]

/-- For every `1 < γ` and `d : ℝ`, the asymptotic winning probability
`(gaussianReal d (asympVar γ)).real (Ici 0)` lies strictly in `(0, 1)` (Section 1, line 123). -/
theorem measureReal_Ici_zero_asympGaussian_mem_Ioo {γ : ℝ} (hγ : 1 < γ) (d : ℝ) :
    (gaussianReal d (asympVar γ)).real (Ici (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by
  set ν := gaussianReal d (asympVar γ)
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hγ
  have hac := gaussianReal_absolutelyContinuous' d hv
  have hIoo_pos : ∀ {a b : ℝ}, a < b → 0 < ν.real (Ioo a b) := fun {a b} hab ↦ by
    have hvol : volume (Ioo a b) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    have hν_ne : ν (Ioo a b) ≠ 0 := fun h0 ↦ hvol (hac h0)
    exact ENNReal.toReal_pos hν_ne (measure_ne_top ν _)
  refine ⟨(hIoo_pos zero_lt_one).trans_le (measureReal_mono fun _ hx ↦ hx.1.le), ?_⟩
  have hcompl_pos : 0 < ν.real (Ici (0 : ℝ))ᶜ :=
    (hIoo_pos (neg_one_lt_zero : (-1 : ℝ) < 0)).trans_le (measureReal_mono fun x hx ↦ by
      rw [mem_compl_iff, mem_Ici, not_le]; exact hx.2)
  rw [probReal_compl_eq_one_sub measurableSet_Ici] at hcompl_pos
  linarith

/-! ### Generalized Deterministic `T_3` Sandwich & Canonical Multi-Phase Trajectory Bounds -/

private lemma deterministic_t3_sandwich_of_mul_le {f : ℝ → ℝ} {m : ℕ} {β γ c_q c : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (hc_q : 0 < c_q)
    (hquad : ∀ (t : ℕ), ∀ x ∈ Icc (0 : ℝ) (1 / 2), γ ^ t * x ≤ (2 * c_q + 2)⁻¹ →
      1 / 2 + γ ^ t * x * (1 - c_q * γ ^ t * x) ≤ f^[t] (1 / 2 + x))
    (hc_ge_q : c_q ≤ c) (hc_ge_mid : 2 * middleConst γ ≤ c)
    {a b n : ℕ} (hn : 1 ≤ n) (ha_small : γ ^ (-(a : ℝ)) ≤ (2 * c_q + 2)⁻¹)
    (ha_quarter : γ ^ (-(a : ℝ)) < 1 / 2) (hc_small : c * γ ^ (-(a : ℝ)) < 1)
    {C : ℝ} (hC : 1 ≤ C) {y₀ : ℝ} (hy₀_le_n : y₀ ≤ (n : ℝ))
    (hb₀_lo :
      C ^ (-(1 / 4 : ℝ)) * c * γ ^ (-(a : ℝ) + (b : ℝ)) * C * √(n : ℝ) ≤ y₀ - (n : ℝ) / 2)
    (hb₀_hi : max 2 (γ ^ (a + 1)) * (y₀ - (n : ℝ) / 2) ≤ (n : ℝ))
    (hL_gt_half : 1 / 2 <
      lowerFracVal f c γ a b C (Int.fract (Real.logb γ ((n : ℝ) / (y₀ - (n : ℝ) / 2)))))
    (hU_lt_one :
      upperFracVal f γ a b C (Int.fract (Real.logb γ ((n : ℝ) / (y₀ - (n : ℝ) / 2)))) < 1)
    {w : ℕ → ℝ} (hw0 : w 0 = y₀) (hw_mid : w ∈ middlePhasePathEvent f γ C n) :
    let b₀ := y₀ - (n : ℝ) / 2
    let Φ := Int.fract (Real.logb γ ((n : ℝ) / b₀))
    let s₃ := ⌊Real.logb γ ((n : ℝ) / b₀)⌋₊ - a + b
    let L := lowerFracVal f c γ a b C Φ
    let U := upperFracVal f γ a b C Φ
    1 ≤ s₃ ∧ a + 1 ≤ ⌊Real.logb γ ((n : ℝ) / b₀)⌋₊ ∧
      L * (n : ℝ) ≤ w s₃ ∧ w s₃ ≤ U * (n : ℝ) ∧
      ∀ r ≤ s₃, 0 < w r ∧ w r < (n : ℝ) := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hc_pos : 0 < c := hc_q.trans_le hc_ge_q
  set b₀ : ℝ := y₀ - (n : ℝ) / 2
  have hb₀_pos : 0 < b₀ := lt_of_lt_of_le (by positivity) hb₀_lo
  have hdiv_ge_max : max 2 (γ ^ (a + 1)) ≤ (n : ℝ) / b₀ := (le_div_iff₀ hb₀_pos).mpr hb₀_hi
  have hdiv_ge_pow : γ ^ (a + 1) ≤ (n : ℝ) / b₀ := (le_max_right 2 _).trans hdiv_ge_max
  have hdiv_ge_two : (2 : ℝ) ≤ (n : ℝ) / b₀ := (le_max_left 2 _).trans hdiv_ge_max
  have hx_mem : b₀ / (n : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨div_nonneg hb₀_pos.le hnpos.le, (div_le_iff₀ hnpos).mpr ?_⟩
    have h1 := (le_div_iff₀ hb₀_pos).mp hdiv_ge_two
    linarith
  set L_log : ℝ := Real.logb γ ((n : ℝ) / b₀)
  have hL_ge : ((a + 1 : ℕ) : ℝ) ≤ L_log := by
    rw [← Real.logb_rpow (x := ((a + 1 : ℕ) : ℝ)) hγ_pos hγ1.ne', Real.rpow_natCast]
    exact Real.logb_le_logb_of_le hγ1 (pow_pos hγ_pos _) hdiv_ge_pow
  have hL_nonneg : 0 ≤ L_log := (Nat.cast_nonneg _).trans hL_ge
  have ha1_le_floor : a + 1 ≤ ⌊L_log⌋₊ := Nat.le_floor hL_ge
  set s : ℕ := ⌊L_log⌋₊ - a
  set s₃ : ℕ := s + b
  set Φ : ℝ := Int.fract L_log
  have hs₃_pos : 1 ≤ s₃ := by omega
  have hΦ_nn : 0 ≤ Φ := Int.fract_nonneg L_log
  have hs_real : (s : ℝ) = L_log - Φ - (a : ℝ) := by
    have h1 : (s : ℝ) = (⌊L_log⌋₊ : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
    have h2 : (⌊L_log⌋₊ : ℝ) = (⌊L_log⌋ : ℝ) := by
      exact_mod_cast Int.natCast_floor_eq_floor hL_nonneg
    rw [h1, h2]
    dsimp only [Φ, Int.fract]; ring
  have hprod_eq : γ ^ s * (b₀ / (n : ℝ)) = γ ^ (-(a : ℝ) - Φ) := by
    have hnb_pos : 0 < (n : ℝ) / b₀ := div_pos hnpos hb₀_pos
    have hrpow : γ ^ L_log = (n : ℝ) / b₀ := Real.rpow_logb hγ_pos hγ1.ne' hnb_pos
    have hinv : b₀ / (n : ℝ) = γ ^ (-L_log) := by
      rw [Real.rpow_neg hγ_pos.le, hrpow, inv_div]
    rw [← Real.rpow_natCast γ s, hinv, ← Real.rpow_add hγ_pos, hs_real]
    congr 1; ring
  have hprod_le_a : γ ^ (-(a : ℝ) - Φ) ≤ γ ^ (-(a : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith)
  have hy₀_div_eq : y₀ / (n : ℝ) = 1 / 2 + b₀ / (n : ℝ) := by
    dsimp only [b₀]; field_simp [hnpos.ne']; ring
  have hy₀_half_one : y₀ / (n : ℝ) ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨by rw [hy₀_div_eq]; linarith [div_pos hb₀_pos hnpos], (div_le_one hnpos).mpr hy₀_le_n⟩
  have hy₀_div_Icc : y₀ / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hy₀_half_one.1], hy₀_half_one.2⟩
  have hγ_aΦ_pos : 0 < γ ^ (-(a : ℝ) - Φ) := Real.rpow_pos_of_pos hγ_pos _
  have hγ_aΦ_lt : γ ^ (-(a : ℝ) - Φ) < 1 / 2 := hprod_le_a.trans_lt ha_quarter
  set u_lo : ℝ := 1 / 2 + γ ^ (-(a : ℝ) - Φ) * (1 - c * γ ^ (-(a : ℝ)))
  set u_hi : ℝ := 1 / 2 + γ ^ (-(a : ℝ) - Φ)
  have hu_lo_Icc : u_lo ∈ Icc (0 : ℝ) 1 := by
    have h1 : 0 < 1 - c * γ ^ (-(a : ℝ)) := sub_pos.mpr hc_small
    have h2 : γ ^ (-(a : ℝ) - Φ) * (1 - c * γ ^ (-(a : ℝ))) ≤ γ ^ (-(a : ℝ) - Φ) * 1 :=
      mul_le_mul_of_nonneg_left
        (sub_le_self 1 (mul_nonneg hc_pos.le (Real.rpow_pos_of_pos hγ_pos (-(a : ℝ))).le))
        hγ_aΦ_pos.le
    exact ⟨by dsimp only [u_lo]; linarith [mul_pos hγ_aΦ_pos h1],
      by dsimp only [u_lo]; linarith⟩
  have hu_hi_half_one : u_hi ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨by dsimp only [u_hi]; linarith, by dsimp only [u_hi]; linarith⟩
  have hu_hi_Icc : u_hi ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu_hi_half_one.1], hu_hi_half_one.2⟩
  have hlo_s_c : u_lo ≤ f^[s] (y₀ / (n : ℝ)) := by
    rw [hy₀_div_eq]
    have hq := hquad s (b₀ / (n : ℝ)) hx_mem (hprod_eq ▸ hprod_le_a.trans ha_small)
    rw [mul_assoc c_q, hprod_eq] at hq
    have hfac : 1 - c * γ ^ (-(a : ℝ)) ≤ 1 - c_q * γ ^ (-(a : ℝ) - Φ) := by
      have h1 : c_q * γ ^ (-(a : ℝ) - Φ) ≤ c_q * γ ^ (-(a : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_le_a hc_q.le
      have h2 : c_q * γ ^ (-(a : ℝ)) ≤ c * γ ^ (-(a : ℝ)) :=
        mul_le_mul_of_nonneg_right hc_ge_q (Real.rpow_pos_of_pos hγ_pos _).le
      linarith
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfac hγ_aΦ_pos.le)).trans hq
  have hhi_s_c : f^[s] (y₀ / (n : ℝ)) ≤ u_hi := by
    rw [hy₀_div_eq]
    exact (hf.iterate_half_add_le hx_mem s).trans_eq (by rw [hprod_eq])
  have hs₃_iter : f^[s₃] (y₀ / (n : ℝ)) = f^[b] (f^[s] (y₀ / (n : ℝ))) := by
    dsimp only [s₃]; rw [Nat.add_comm s b, Function.iterate_add_apply]
  have hfs_Icc : f^[s] (y₀ / (n : ℝ)) ∈ Icc (0 : ℝ) 1 := hf.mapsTo_iterate s hy₀_div_Icc
  have hlo_s₃ : f^[b] u_lo ≤ f^[s₃] (y₀ / (n : ℝ)) :=
    hs₃_iter ▸ (hf.strictMonoOn_iterate b).monotoneOn hu_lo_Icc hfs_Icc hlo_s_c
  have hhi_s₃ : f^[s₃] (y₀ / (n : ℝ)) ≤ f^[b] u_hi :=
    hs₃_iter ▸ (hf.strictMonoOn_iterate b).monotoneOn hfs_Icc hu_hi_Icc hhi_s_c
  have hmono_t : Monotone (fun t : ℕ ↦ f^[t] (y₀ / (n : ℝ))) :=
    monotone_nat_of_le_succ fun t ↦ by
      have ht_mem := hf.mapsTo_iterate_Icc_half_one t hy₀_half_one
      rw [Function.iterate_succ_apply']
      rcases eq_or_lt_of_le ht_mem.1 with heq | hgt
      · rw [← heq, hf.apply_half]
      · rcases eq_or_lt_of_le ht_mem.2 with heq1 | hlt1
        · rw [heq1, hf.apply_one]
        · exact (hf.self_lt_apply ⟨hgt, hlt1⟩).le
  have hγs3_b0 : γ ^ s₃ * b₀ ≤ γ ^ (-(a : ℝ) + (b : ℝ)) * (n : ℝ) := by
    have h1 : γ ^ s₃ * b₀ = (γ ^ s * (b₀ / (n : ℝ))) * γ ^ b * (n : ℝ) := by
      dsimp only [s₃]; rw [pow_add]
      calc γ ^ s * γ ^ b * b₀ = γ ^ s * (b₀ / (n : ℝ) * (n : ℝ)) * γ ^ b := by
            rw [div_mul_cancel₀ _ hnpos.ne']; ring
        _ = (γ ^ s * (b₀ / (n : ℝ))) * γ ^ b * (n : ℝ) := by ring
    rw [h1, hprod_eq, ← Real.rpow_natCast γ b]
    calc γ ^ (-(a : ℝ) - Φ) * γ ^ (b : ℝ) * (n : ℝ)
        ≤ γ ^ (-(a : ℝ)) * γ ^ (b : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hprod_le_a (Real.rpow_pos_of_pos hγ_pos _).le) hnpos.le
      _ = γ ^ (-(a : ℝ) + (b : ℝ)) * (n : ℝ) := by rw [← Real.rpow_add hγ_pos]
  have hC_pow : √C * C ^ (1 / 4 : ℝ) = C ^ (-(1 / 4 : ℝ)) * C := by
    have h1 : √C * C ^ (1 / 4 : ℝ) = C ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hC_pos]; norm_num
    have h2 : C ^ (-(1 / 4 : ℝ)) * C = C ^ (3 / 4 : ℝ) := by
      calc C ^ (-(1 / 4 : ℝ)) * C = C ^ (-(1 / 4 : ℝ)) * C ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = C ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hC_pos]; norm_num
    exact h1.trans h2.symm
  have hC_inv : C ^ (1 / 4 : ℝ) * C ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hC_pos]; norm_num
  have herr_s3 : middleConst γ * γ ^ s₃ * √(C * (n : ℝ)) ≤
      1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hb₀_pos
    rw [Real.sqrt_mul hC_pos.le (n : ℝ)]
    have hmid_nn : 0 ≤ middleConst γ := by rw [middleConst_apply]; positivity
    calc middleConst γ * γ ^ s₃ * (√C * √(n : ℝ)) * b₀
        = middleConst γ * (γ ^ s₃ * b₀) * √C * √(n : ℝ) := by ring
      _ ≤ (c / 2) * (γ ^ (-(a : ℝ) + (b : ℝ)) * (n : ℝ)) * √C * √(n : ℝ) := by
          have hmc : middleConst γ ≤ c / 2 := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hmc hγs3_b0 (by positivity) (by positivity))
            (Real.sqrt_nonneg C)) hsq_pos.le
      _ = (1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ)) *
            ((√C * C ^ (1 / 4 : ℝ)) * c * γ ^ (-(a : ℝ) + (b : ℝ)) * √(n : ℝ)) := by
          calc (c / 2) * (γ ^ (-(a : ℝ) + (b : ℝ)) * (n : ℝ)) * √C * √(n : ℝ)
              = (c / 2) * (γ ^ (-(a : ℝ) + (b : ℝ)) * (n : ℝ)) * √C * √(n : ℝ) *
                  (C ^ (1 / 4 : ℝ) * C ^ (-(1 / 4 : ℝ))) := by rw [hC_inv, mul_one]
            _ = (1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ)) *
                  ((√C * C ^ (1 / 4 : ℝ)) * c * γ ^ (-(a : ℝ) + (b : ℝ)) * √(n : ℝ)) := by ring
      _ ≤ (1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ)) * b₀ := by
          rw [hC_pow]
          exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) hb₀_lo) (by positivity)
  have hstep_err : ∀ r ≤ s₃,
      |w r - f^[r] (y₀ / (n : ℝ)) * (n : ℝ)| ≤ 1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by
    intro r hr
    have hmr := mem_iInter.mp (middlePhasePathEvent_def f γ C n ▸ hw_mid) r
    simp only [mem_ofPred_eq, hw0, projIcc_of_mem zero_le_one hy₀_div_Icc] at hmr
    have hmid_nn : 0 ≤ middleConst γ := by rw [middleConst_apply]; positivity
    exact hmr.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hγ1.le hr) hmid_nn)
      (Real.sqrt_nonneg _)).trans herr_s3)
  have hfu_lo_Icc : f^[b] u_lo ∈ Icc (0 : ℝ) 1 := hf.mapsTo_iterate b hu_lo_Icc
  have hfu_hi_half : 1 / 2 ≤ f^[b] u_hi := (hf.mapsTo_iterate_Icc_half_one b hu_hi_half_one).1
  have hCq_pos : 0 < C ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hC_pos _
  rw [lowerFracVal_def] at hL_gt_half
  have h1Cq_pos : 0 < 1 - C ^ (-(1 / 4 : ℝ)) := by
    by_contra! hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hfu_lo_Icc.1 hle]
  have hCq_lt_half : C ^ (-(1 / 4 : ℝ)) < 1 / 2 := by
    have hle1 : f^[b] u_lo * (1 - C ^ (-(1 / 4 : ℝ))) ≤ 1 * (1 - C ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_right hfu_lo_Icc.2 h1Cq_pos.le
    linarith
  have hfu_lo_gt_half : 1 / 2 < f^[b] u_lo := by
    have hle2 : f^[b] u_lo * (1 - C ^ (-(1 / 4 : ℝ))) ≤ f^[b] u_lo * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hfu_lo_Icc.1
    linarith
  have habs_s₃ := abs_le.mp (hstep_err s₃ le_rfl)
  refine ⟨hs₃_pos, ha1_le_floor, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [lowerFracVal_def]
    have hm1 : 1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) ≤
        f^[b] u_lo * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfu_lo_gt_half.le hCq_pos.le) hnpos.le
    have hm2 : f^[b] u_lo * (n : ℝ) ≤ f^[s₃] (y₀ / (n : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hlo_s₃ hnpos.le
    have hm3 : f^[b] u_lo * (1 - C ^ (-(1 / 4 : ℝ))) * (n : ℝ) =
        f^[b] u_lo * (n : ℝ) - f^[b] u_lo * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by ring
    linarith [habs_s₃.1]
  · rw [upperFracVal_def]
    have hm1 : 1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) ≤
        f^[b] u_hi * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfu_hi_half hCq_pos.le) hnpos.le
    have hm2 : f^[s₃] (y₀ / (n : ℝ)) * (n : ℝ) ≤ f^[b] u_hi * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hhi_s₃ hnpos.le
    have hm3 : f^[b] u_hi * (1 + C ^ (-(1 / 4 : ℝ))) * (n : ℝ) =
        f^[b] u_hi * (n : ℝ) + f^[b] u_hi * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by ring
    linarith [habs_s₃.2]
  · have habs_r := abs_le.mp (hstep_err r hr)
    have hfr_lo : 1 / 2 ≤ f^[r] (y₀ / (n : ℝ)) :=
      (hf.mapsTo_iterate_Icc_half_one r hy₀_half_one).1
    have hfr_hi : f^[r] (y₀ / (n : ℝ)) ≤ f^[b] u_hi := (hmono_t hr).trans hhi_s₃
    refine ⟨?_, ?_⟩
    · have hm1 : 1 / 2 * (n : ℝ) ≤ f^[r] (y₀ / (n : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hfr_lo hnpos.le
      have hm2 : 1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) < 1 / 4 * (n : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith) hnpos
      linarith [habs_r.1]
    · have hm1 : f^[r] (y₀ / (n : ℝ)) * (n : ℝ) ≤ f^[b] u_hi * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hfr_hi hnpos.le
      have hm2 : 1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) ≤
          f^[b] u_hi * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfu_hi_half hCq_pos.le) hnpos.le
      have hm3 : f^[b] u_hi * (n : ℝ) + f^[b] u_hi * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) =
          upperFracVal f γ a b C Φ * (n : ℝ) := by rw [upperFracVal_def]; ring
      have hm4 : upperFracVal f γ a b C Φ * (n : ℝ) < 1 * (n : ℝ) :=
        mul_lt_mul_of_pos_right hU_lt_one hnpos
      linarith [habs_r.2]

private lemma dominatingOpinion_eq_some_X_of_shiftPath {n s₃ : ℕ} {w : ℕ → ℝ}
    (hunabs : ∀ r ≤ s₃, 0 < w r ∧ w r < (n : ℝ))
    (hshift : dominatingOpinion n coordProcess (shiftPath s₃ w) = some Opinion.X) :
    dominatingOpinion n coordProcess w = some Opinion.X := by
  rw [dominatingOpinion_eq_some_X_iff] at hshift ⊢
  simp only [coordProcess_apply, minorityCount_apply, shiftPath_apply] at hshift ⊢
  refine ⟨let ⟨u, hu⟩ := hshift.1; ⟨s₃ + u, hu⟩, ?_⟩
  rintro ⟨t, ht⟩
  rcases le_or_gt t s₃ with hle | hgt
  · linarith [(hunabs t hle).1]
  · exact hshift.2 ⟨t - s₃, by rwa [Nat.add_sub_of_le hgt.le]⟩

private lemma canonicalRuntime_eq_add_shiftPath_of_self {n s₃ : ℕ} {w : ℕ → ℝ}
    (hunabs : ∀ r ≤ s₃, 0 < w r ∧ w r < (n : ℝ))
    (hcoe : (canonicalRuntime n w : ℕ∞) = consensusTimeENat n coordProcess w)
    (hhit : w (canonicalRuntime n w) = (n : ℝ) ∨
      minorityCount n coordProcess (canonicalRuntime n w) w = (n : ℝ)) :
    canonicalRuntime n w = s₃ + canonicalRuntime n (shiftPath s₃ w) := by
  set R : ℕ := canonicalRuntime n w
  have hgt : s₃ < R := by
    by_contra! hle
    have hb := hunabs R hle
    simp only [minorityCount_apply, coordProcess_apply] at hhit
    rcases hhit with h1 | h2 <;> linarith
  have hshift_eq : consensusTimeENat n coordProcess (shiftPath s₃ w) = ((R - s₃ : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · rw [consensusTimeENat_def]
      exact biInf_le (fun u : ℕ ↦ (u : ℕ∞)) (by
        simp only [mem_ofPred_eq, coordProcess_apply, minorityCount_apply, shiftPath_apply,
          Nat.add_sub_of_le hgt.le] at hhit ⊢
        exact hhit)
    · rw [consensusTimeENat_def]
      refine le_iInf₂ fun u hu ↦ ?_
      have hleR : (R : ℕ∞) ≤ ((s₃ + u : ℕ) : ℕ∞) := by
        rw [hcoe, consensusTimeENat_def]
        exact biInf_le (fun t : ℕ ↦ (t : ℕ∞)) (by
          simp only [mem_ofPred_eq, coordProcess_apply, minorityCount_apply, shiftPath_apply]
            at hu ⊢
          exact hu)
      have hnat : R ≤ s₃ + u := Nat.cast_le.mp hleR
      exact Nat.cast_le.mpr (by omega)
  have hcan : canonicalRuntime n (shiftPath s₃ w) = R - s₃ := by
    change consensusTime n coordProcess (shiftPath s₃ w) = R - s₃
    rw [consensusTime_def, hshift_eq, ENat.toNat_natCast]
  rw [hcan]; omega

/-- Canonical multi-phase domination and runtime sandwich: for every `δ > 0`, choosing `a` large,
then `b` large, then `C` large, then `n` large ensures that for every initial `X`-count `y₀ ≤ n`
whose bias `b₀ = y₀ - n / 2` satisfies `C^{-1/4} c γ^{-a + b} C √n ≤ b₀` and
`max 2 (γ^{a + 1}) * b₀ ≤ n`, under `consensusLaw f n y₀` with probability at least
`1 - q_end n - exp(-C)` opinion `X` dominates and `R_n` lies within `⌈log_m ln n +
auxH(log_γ (n / b₀)) - 1 ± δ⌉`. -/
theorem exists_consensusLaw_dominatingOpinion_and_runtime_sandwich {f : ℝ → ℝ} {m : ℕ}
    {β γ : ℝ} (hf : IsMajorityTypeWith f m β γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ q_end : ℕ → ℝ, Tendsto q_end atTop (𝓝 0) ∧
      ∃ a₀ : ℕ, ∀ a ≥ a₀,
        ∃ b₀ : ℕ, ∀ b ≥ b₀,
          ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C ≥ C₀,
            ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n → ∀ {y₀ : ℝ},
              y₀ ≤ (n : ℝ) →
              C ^ (-(1 / 4 : ℝ)) * c * γ ^ (-(a : ℝ) + (b : ℝ)) * C * √(n : ℝ) ≤
                y₀ - (n : ℝ) / 2 →
              max 2 (γ ^ (a + 1)) * (y₀ - (n : ℝ) / 2) ≤ (n : ℝ) →
              1 - q_end n - Real.exp (-C) ≤
                (consensusLaw f n y₀).real {w |
                  let b_val := y₀ - (n : ℝ) / 2
                  let μ_val := Real.logb (m : ℝ) (Real.log (n : ℝ)) +
                    auxH f m γ (Real.logb γ ((n : ℝ) / b_val))
                  dominatingOpinion n coordProcess w = some Opinion.X ∧
                  ⌈μ_val - 1 - δ⌉ ≤ (canonicalRuntime n w : ℤ) ∧
                  (canonicalRuntime n w : ℤ) ≤ ⌈μ_val - 1 + δ⌉} := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  have hm1 : (1 : ℝ) < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hf.two_le_m
  obtain ⟨c_q, hc_q, hquad⟩ := hf.exists_quadratic_lower_bound_iterate
  let c : ℝ := max c_q (2 * middleConst γ)
  have hc_pos : 0 < c := hc_q.trans_le (le_max_left _ _)
  obtain ⟨δ₁, hδ₁_mem, epsPlus, epsMinus, eta, q_end, ht_epsP, ht_epsM, ht_eta, hq_end,
    heps_nn, hend_unif⟩ := exists_endingPhase_runtime_bounds_uniform hf
  obtain ⟨r_p, hr_p_pos, hr_p⟩ := Metric.tendsto_nhds_nhds.mp ht_epsP (δ / 4) (by positivity)
  obtain ⟨r_m, hr_m_pos, hr_m⟩ := Metric.tendsto_nhds_nhds.mp ht_epsM (δ / 4) (by positivity)
  let δ₂ : ℝ := min δ₁ (min (r_p / 2) (r_m / 2))
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_mem.1 (lt_min (half_pos hr_p_pos) (half_pos hr_m_pos))
  have hδ₂_le_δ₁ : δ₂ ≤ δ₁ := min_le_left _ _
  have heps_small : ∀ {x : ℝ}, x < 1 → 1 - x ≤ δ₂ →
      epsPlus x ≤ δ / 4 ∧ epsMinus x ≤ δ / 4 := fun {x} hx1 hx_le ↦ by
    have hdist_lt : ∀ {r_v : ℝ}, δ₂ ≤ r_v / 2 → 0 < r_v → dist x 1 < r_v :=
      fun {r_v} hle hr_pos ↦ by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx1), neg_sub]
        linarith
    have hp := hr_p (hdist_lt ((min_le_right _ _).trans (min_le_left _ _)) hr_p_pos)
    have hm := hr_m (hdist_lt ((min_le_right _ _).trans (min_le_right _ _)) hr_m_pos)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (heps_nn x).1] at hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (heps_nn x).2] at hm
    exact ⟨hp.le, hm.le⟩
  obtain ⟨a₁, ha₁⟩ := exists_lowerFracVal_upperFracVal_close_uniform hf hc_pos
    (ε := min δ₂ (δ / 4)) (lt_min hδ₂_pos (by positivity))
  obtain ⟨a₂, ha₂⟩ := hf.exists_auxGInnerTerm_sub_auxH_le (A := 0) (B := 1)
    (ε := δ / 4) (by positivity)
  have htend_γ_neg : Tendsto (fun a : ℕ ↦ γ ^ (-(a : ℝ))) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hγ1)).congr fun a ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.rpow_neg hγ_pos.le, Real.rpow_natCast]
  obtain ⟨a₃, ha₃⟩ := eventually_atTop.mp (htend_γ_neg.eventually
    (Iio_mem_nhds (lt_min (lt_min (by positivity : 0 < (2 * c_q + 2)⁻¹)
      (by norm_num : (0 : ℝ) < 1 / 2)) (inv_pos.mpr hc_pos))))
  refine ⟨c, hc_pos, q_end, hq_end, max (max a₁ a₂) a₃, fun a ha ↦ ?_⟩
  have ha_ge1 : a₁ ≤ a := ((le_max_left a₁ a₂).trans (le_max_left _ a₃)).trans ha
  have ha_ge2 : a₂ ≤ a := ((le_max_right a₁ a₂).trans (le_max_left _ a₃)).trans ha
  have ha_ge3 : a₃ ≤ a := (le_max_right _ a₃).trans ha
  have ha_small0 : γ ^ (-(a : ℝ)) < min (min ((2 * c_q + 2)⁻¹) (1 / 2)) c⁻¹ :=
    mem_Iio.mp (ha₃ a ha_ge3)
  have ha_small : γ ^ (-(a : ℝ)) ≤ (2 * c_q + 2)⁻¹ :=
    ((lt_min_iff.mp (lt_min_iff.mp ha_small0).1).1).le
  have ha_quarter : γ ^ (-(a : ℝ)) < 1 / 2 := (lt_min_iff.mp (lt_min_iff.mp ha_small0).1).2
  have hc_small : c * γ ^ (-(a : ℝ)) < 1 := by
    have hlt := mul_lt_mul_of_pos_left (lt_min_iff.mp ha_small0).2 hc_pos
    rwa [mul_inv_cancel₀ hc_pos.ne'] at hlt
  obtain ⟨b₁, hb₁⟩ := ha₁ a ha_ge1
  obtain ⟨_, b₂, hb₂⟩ := ha₂ a ha_ge2
  refine ⟨max b₁ b₂, fun b hb ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hLU_unif⟩ := hb₁ b ((le_max_left b₁ b₂).trans hb)
  have hinner_approx := hb₂ b ((le_max_right b₁ b₂).trans hb)
  refine ⟨max C₁ 1, le_max_right C₁ 1, fun C hC ↦ ?_⟩
  have hC_ge1_lu : C₁ ≤ C := (le_max_left C₁ 1).trans hC
  have hC_ge1 : 1 ≤ C := (le_max_right C₁ 1).trans hC
  have hU0_lt1 : upperFracVal f γ a b C 0 < 1 :=
    (hLU_unif C hC_ge1_lu 0 ⟨le_rfl, zero_le_one⟩).2.2.2.1
  have hU_le_U0 : ∀ φ ∈ Icc (0 : ℝ) 1, upperFracVal f γ a b C φ ≤ upperFracVal f γ a b C 0 :=
    fun φ hφ ↦ by
      rw [upperFracVal_def, upperFracVal_def, sub_zero]
      have hexp : γ ^ (-(a : ℝ) - φ) ≤ γ ^ (-(a : ℝ)) := by
        simpa only [sub_zero] using
          Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith [hφ.1] : -(a : ℝ) - φ ≤ -(a : ℝ) - 0)
      have harg_lo : 1 / 2 + γ ^ (-(a : ℝ) - φ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [Real.rpow_pos_of_pos hγ_pos (-(a : ℝ) - φ)],
          by linarith [hexp, ha_quarter]⟩
      have harg_hi : 1 / 2 + γ ^ (-(a : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [Real.rpow_pos_of_pos hγ_pos (-(a : ℝ))],
          by linarith [ha_quarter]⟩
      exact mul_le_mul_of_nonneg_right
        ((hf.strictMonoOn_iterate b).monotoneOn harg_lo harg_hi (by linarith [hexp]))
        (by positivity)
  have h1sub_U0_pos : 0 < 1 - upperFracVal f γ a b C 0 := sub_pos.mpr hU0_lt1
  have hrpow_neg_ev := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds h1sub_U0_pos)
  have heta_ev := (Metric.tendsto_nhds.mp ht_eta) (δ / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hrpow_neg_ev.and heta_ev)
  refine ⟨max N₁ 3, le_max_right N₁ 3, fun {n} hn {y₀} hy₀_le hb₀_lo hb₀_hi ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_right N₁ 3).trans hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨hn_rpow_lt, heta_n⟩ := hN₁ n ((le_max_left N₁ 3).trans hn)
  dsimp only [Function.comp_apply] at hn_rpow_lt
  rw [Real.dist_eq, sub_zero] at heta_n
  have heta_le : |eta n| ≤ δ / 4 := (mem_Iio.mp heta_n).le
  have hn_inv4_le : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 - upperFracVal f γ a b C 0 :=
    (mem_Iio.mp hn_rpow_lt).le
  set b_val : ℝ := y₀ - (n : ℝ) / 2
  have hb_pos : 0 < b_val := lt_of_lt_of_le (by positivity) hb₀_lo
  have hy₀_Icc : y₀ ∈ Icc (0 : ℝ) (n : ℝ) := ⟨by dsimp only [b_val] at hb_pos; linarith, hy₀_le⟩
  set L_log : ℝ := Real.logb γ ((n : ℝ) / b_val)
  set Φ : ℝ := Int.fract L_log
  have hΦ_Icc : Φ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg L_log, (Int.fract_lt_one L_log).le⟩
  obtain ⟨hL_gt_half, hL_le_mid, hmid_le_U, hU_lt_one, hL_close1, hLU_log_diff⟩ :=
    hLU_unif C hC_ge1_lu Φ hΦ_Icc
  set L := lowerFracVal f c γ a b C Φ
  set U := upperFracVal f γ a b C Φ
  set s₃ : ℕ := ⌊L_log⌋₊ - a + b
  set μ_val : ℝ := Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxH f m γ L_log
  set Q : Measure (ℕ → ℝ) := consensusLaw f n y₀
  have hcoord := isConsensusProcess_coordProcess f n y₀
  let pref : (ℕ → ℝ) → (Fin (s₃ + 1) → ℝ) := fun w i ↦ w i.1
  have hpref_meas : Measurable pref := measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
  let A_j (j : ℕ) : Set (Fin (s₃ + 1) → ℝ) :=
    (⋂ i : Fin (s₃ + 1), {v | 0 < v i ∧ v i < (n : ℝ)}) ∩ {v | v (Fin.last s₃) = (j : ℝ)}
  have hA_j_meas (j : ℕ) : MeasurableSet (A_j j) :=
    (MeasurableSet.iInter fun i ↦
      (measurableSet_Ioi.preimage (measurable_pi_apply i)).inter
        (measurableSet_Iio.preimage (measurable_pi_apply i))).inter
      ((measurableSet_singleton _).preimage (measurable_pi_apply _))
  let J_good : Finset ℕ :=
    (Finset.Iic n).filter fun j ↦ L * (n : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ U * (n : ℝ)
  have hdiv_ge_pow : γ ^ (a + 1) ≤ (n : ℝ) / b_val :=
    (le_max_right 2 _).trans ((le_div_iff₀ hb_pos).mpr hb₀_hi)
  have hL_ge : ((a + 1 : ℕ) : ℝ) ≤ L_log := by
    rw [← Real.logb_rpow (x := ((a + 1 : ℕ) : ℝ)) hγ_pos hγ1.ne', Real.rpow_natCast]
    exact Real.logb_le_logb_of_le hγ1 (pow_pos hγ_pos _) hdiv_ge_pow
  have hL_nn : 0 ≤ L_log := (Nat.cast_nonneg _).trans hL_ge
  have ha1_le_floor : a + 1 ≤ ⌊L_log⌋₊ := Nat.le_floor hL_ge
  have hs₃_pos : 1 ≤ s₃ := by dsimp only [s₃]; omega
  let B_end (j : ℕ) : Set (ℕ → ℝ) :=
    let x_j := (j : ℝ) / (n : ℝ)
    {u : ℕ → ℝ |
      dominatingOpinion n coordProcess u = some Opinion.X ∧
      ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) |Real.log (1 - x_j)| -
        epsMinus x_j - eta n⌉ ≤ (canonicalRuntime n u : ℤ) ∧
      (canonicalRuntime n u : ℤ) ≤
        ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) - Real.logb (m : ℝ) |Real.log (1 - x_j)| +
          epsPlus x_j + eta n⌉}
  have hB_end_meas (j : ℕ) : MeasurableSet (B_end j) :=
    ((measurableSet_singleton _).preimage (measurable_dominatingOpinion_coordProcess n)).inter
      ((measurableSet_Ici.preimage
        ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℤ)).comp
          (measurable_canonicalRuntime n))).inter
        (measurableSet_Iic.preimage
          ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℤ)).comp
            (measurable_canonicalRuntime n))))
  have hj_good_props : ∀ j ∈ J_good,
      1 - q_end n ≤ (consensusLaw f n (j : ℝ)).real (B_end j) ∧
      ∀ w : ℕ → ℝ,
        ((canonicalRuntime n w : ℕ∞) = consensusTimeENat n coordProcess w ∧
          (w (canonicalRuntime n w) = (n : ℝ) ∨
            minorityCount n coordProcess (canonicalRuntime n w) w = (n : ℝ))) →
        pref w ∈ A_j j → shiftPath s₃ w ∈ B_end j →
          dominatingOpinion n coordProcess w = some Opinion.X ∧
          ⌈μ_val - 1 - δ⌉ ≤ (canonicalRuntime n w : ℤ) ∧
          (canonicalRuntime n w : ℤ) ≤ ⌈μ_val - 1 + δ⌉ := by
    intro j hj
    obtain ⟨_, hLj, hjU⟩ := Finset.mem_filter.mp hj
    set x_j : ℝ := (j : ℝ) / (n : ℝ)
    have hL_le_xj : L ≤ x_j := (le_div_iff₀ hnpos).mpr hLj
    have hxj_le_U : x_j ≤ U := (div_le_iff₀ hnpos).mpr hjU
    have hU_le0 : U ≤ upperFracVal f γ a b C 0 := hU_le_U0 Φ hΦ_Icc
    have h1xj_lo : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 - x_j := hn_inv4_le.trans (by linarith)
    have h1xj_δ₂ : 1 - x_j ≤ δ₂ := by
      have : 1 - min δ₂ (δ / 4) ≤ L := hL_close1
      linarith [min_le_left δ₂ (δ / 4)]
    have h1xj_hi : 1 - x_j ≤ δ₁ := h1xj_δ₂.trans hδ₂_le_δ₁
    have hxj_lt1 : x_j < 1 := by linarith
    have hxjn_eq : x_j * (n : ℝ) = (j : ℝ) := div_mul_cancel₀ _ hnpos.ne'
    have hprob_end : 1 - q_end n ≤ (consensusLaw f n (j : ℝ)).real (B_end j) :=
      hend_unif hn3 h1xj_lo h1xj_hi (hxjn_eq ▸ isConsensusProcess_coordProcess f n (j : ℝ))
    obtain ⟨hepsP_j, hepsM_j⟩ := heps_small hxj_lt1 h1xj_δ₂
    have hlog_xj_close :
        |Real.logb (m : ℝ) |Real.log (1 - x_j)| -
          Real.logb (m : ℝ) (|Real.log (f^[b] (1 / 2 - γ ^ (-(a : ℝ) - Φ)))|)| ≤ δ / 4 := by
      have h1U_pos : 0 < 1 - U := sub_pos.mpr hU_lt_one
      have h1L_lt1 : 1 - L < 1 := by linarith
      have hmono_abs_log : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ ≤ u₂ → u₂ < 1 →
          Real.logb (m : ℝ) |Real.log u₂| ≤ Real.logb (m : ℝ) |Real.log u₁| :=
        fun {u₁ u₂} hu₁ h12 hu₂ ↦ by
          have hl₂_neg : Real.log u₂ < 0 := Real.log_neg (hu₁.trans_le h12) hu₂
          have hl₁_neg : Real.log u₁ < 0 := Real.log_neg hu₁ (h12.trans_lt hu₂)
          have habs_pos : 0 < |Real.log u₂| := abs_pos.mpr hl₂_neg.ne
          have habs_le : |Real.log u₂| ≤ |Real.log u₁| := by
            rw [abs_of_neg hl₂_neg, abs_of_neg hl₁_neg]
            exact neg_le_neg (Real.log_le_log hu₁ h12)
          exact Real.logb_le_logb_of_le hm1 habs_pos habs_le
      set fb_val := f^[b] (1 / 2 - γ ^ (-(a : ℝ) - Φ))
      have h1U_le_fb : 1 - U ≤ fb_val := by linarith [hmid_le_U]
      have hfb_le_1L : fb_val ≤ 1 - L := by linarith [hL_le_mid]
      have hxj_lo := hmono_abs_log (sub_pos.mpr hxj_lt1) (by linarith : 1 - x_j ≤ 1 - L) h1L_lt1
      have hxj_hi := hmono_abs_log h1U_pos (by linarith : 1 - U ≤ 1 - x_j)
        (by linarith : 1 - x_j < 1)
      have hfb_lo := hmono_abs_log (h1U_pos.trans_le h1U_le_fb) hfb_le_1L h1L_lt1
      have hfb_hi := hmono_abs_log h1U_pos h1U_le_fb (hfb_le_1L.trans_lt h1L_lt1)
      have hwidth : |Real.logb (m : ℝ) |Real.log (1 - U)| -
          Real.logb (m : ℝ) (|Real.log (1 - L)|)| ≤ δ / 4 :=
        hLU_log_diff.trans (min_le_right δ₂ (δ / 4))
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hwidth).1, (abs_le.mp hwidth).2],
        by linarith [(abs_le.mp hwidth).1, (abs_le.mp hwidth).2]⟩
    have hs₃_cast : (s₃ : ℝ) = (⌊L_log⌋₊ : ℝ) + ((b : ℝ) - (a : ℝ)) := by
      dsimp only [s₃]
      rw [Nat.cast_add, Nat.cast_sub (by omega : a ≤ ⌊L_log⌋₊)]
      ring
    have hH_split : auxH f m γ L_log = auxH f m γ Φ + (⌊L_log⌋₊ : ℝ) := by
      have hL_eq : L_log = Φ + ((⌊L_log⌋₊ : ℤ) : ℝ) := by
        have hfl : ((⌊L_log⌋₊ : ℤ) : ℝ) = (⌊L_log⌋ : ℝ) := by
          exact_mod_cast Int.natCast_floor_eq_floor hL_nn
        rw [hfl]; dsimp only [Φ, Int.fract]; ring
      conv_lhs => rw [hL_eq]
      rw [hf.auxH_add_int Φ (⌊L_log⌋₊ : ℤ), Int.cast_natCast]
    have hinner_Φ := hinner_approx Φ hΦ_Icc
    have hs₃_approx :
        |(s₃ : ℝ) + (Real.logb (m : ℝ) (Real.log (n : ℝ)) -
          Real.logb (m : ℝ) |Real.log (1 - x_j)|) - (μ_val - 1)| ≤ δ / 2 := by
      have hId : (s₃ : ℝ) + (Real.logb (m : ℝ) (Real.log (n : ℝ)) -
            Real.logb (m : ℝ) |Real.log (1 - x_j)|) - (μ_val - 1) =
          (1 + auxGInnerTerm f m γ a Φ b - auxH f m γ Φ) -
            (Real.logb (m : ℝ) |Real.log (1 - x_j)| -
              Real.logb (m : ℝ) |Real.log (f^[b] (1 / 2 - γ ^ (-(a : ℝ) - Φ)))|) := by
        dsimp only [μ_val]
        rw [hs₃_cast, hH_split, auxGInnerTerm_def]
        ring
      rw [hId]
      linarith [abs_sub (1 + auxGInnerTerm f m γ a Φ b - auxH f m γ Φ)
        (Real.logb (m : ℝ) |Real.log (1 - x_j)| -
          Real.logb (m : ℝ) |Real.log (f^[b] (1 / 2 - γ ^ (-(a : ℝ) - Φ)))|),
        hinner_Φ, hlog_xj_close]
    refine ⟨hprob_end, fun w ⟨hcoe, hhit⟩ hw_pref hu_end ↦ ?_⟩
    have hunabs : ∀ r ≤ s₃, 0 < w r ∧ w r < (n : ℝ) := fun r hr ↦
      mem_iInter.mp hw_pref.1 ⟨r, Nat.lt_succ_of_le hr⟩
    have hdom_X : dominatingOpinion n coordProcess w = some Opinion.X :=
      dominatingOpinion_eq_some_X_of_shiftPath hunabs hu_end.1
    have hrt_add : canonicalRuntime n w = s₃ + canonicalRuntime n (shiftPath s₃ w) :=
      canonicalRuntime_eq_add_shiftPath_of_self hunabs hcoe hhit
    have hrt_int :
        (canonicalRuntime n w : ℤ) = (s₃ : ℤ) + (canonicalRuntime n (shiftPath s₃ w) : ℤ) := by
      exact_mod_cast hrt_add
    refine ⟨hdom_X, ?_, ?_⟩
    · have hlo_u := hu_end.2.1
      have hceil_ge : ⌈μ_val - 1 - δ⌉ ≤
          (s₃ : ℤ) + ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) -
            Real.logb (m : ℝ) |Real.log (1 - x_j)| - epsMinus x_j - eta n⌉ := by
        rw [add_comm (s₃ : ℤ), ← Int.ceil_add_intCast, Int.cast_natCast]
        refine Int.ceil_mono ?_
        linarith [(abs_le.mp hs₃_approx).1, hepsM_j, (abs_le.mp heta_le).2]
      exact hceil_ge.trans (by linarith)
    · have hhi_u := hu_end.2.2
      have hceil_le :
          (s₃ : ℤ) + ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) -
            Real.logb (m : ℝ) |Real.log (1 - x_j)| + epsPlus x_j + eta n⌉ ≤ ⌈μ_val - 1 + δ⌉ := by
        rw [add_comm (s₃ : ℤ), ← Int.ceil_add_intCast, Int.cast_natCast]
        refine Int.ceil_mono ?_
        linarith [(abs_le.mp hs₃_approx).2, hepsP_j, (abs_le.mp heta_le).2]
      exact (by linarith : (canonicalRuntime n w : ℤ) ≤ _).trans hceil_le
  let G_goal : Set (ℕ → ℝ) := {w |
    dominatingOpinion n coordProcess w = some Opinion.X ∧
    ⌈μ_val - 1 - δ⌉ ≤ (canonicalRuntime n w : ℤ) ∧
    (canonicalRuntime n w : ℤ) ≤ ⌈μ_val - 1 + δ⌉}
  have hdisj_pref : Pairwise fun i j : ℕ ↦ Disjoint (pref ⁻¹' A_j i) (pref ⁻¹' A_j j) :=
    fun i j hij ↦ Set.disjoint_left.2 fun w h₁ h₂ ↦ hij (Nat.cast_injective
      ((by simpa [A_j, pref] using h₁.2 : w s₃ = (i : ℝ)).symm.trans
        (by simpa [A_j, pref] using h₂.2 : w s₃ = (j : ℝ))))
  have hsum_goal :
      ∑ j ∈ J_good, Q.real (pref ⁻¹' A_j j ∩ shiftPath s₃ ⁻¹' B_end j) ≤ Q.real G_goal := by
    rw [← measureReal_biUnion_finset
      (fun _ _ _ _ hij ↦ (hdisj_pref hij).mono inter_subset_left inter_subset_left)
      (fun j _ ↦ ((hA_j_meas j).preimage hpref_meas).inter
        ((hB_end_meas j).preimage (measurable_shiftPath s₃)))]
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hcoord.consensusTime_natCast_ae] with w hrt hw_un
    obtain ⟨j, hj, hw_j⟩ := mem_iUnion₂.mp hw_un
    have hrt' : (canonicalRuntime n w : ℕ∞) = consensusTimeENat n coordProcess w ∧
        (w (canonicalRuntime n w) = (n : ℝ) ∨
          minorityCount n coordProcess (canonicalRuntime n w) w = (n : ℝ)) := by
      simpa only [coordProcess_apply] using hrt
    exact (hj_good_props j hj).2 w hrt' hw_j.1 hw_j.2
  have hmarkov_sum :
      ∑ j ∈ J_good, Q.real (pref ⁻¹' A_j j ∩ shiftPath s₃ ⁻¹' B_end j) =
        ∑ j ∈ J_good, Q.real (pref ⁻¹' A_j j) * (consensusLaw f n (j : ℝ)).real (B_end j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := hcoord.measureReal_inter_shift_of_prefix_eq_natCast hs₃_pos j (hA_j_meas j)
      (fun w hw ↦ hw.2) (hB_end_meas j)
    have hpref_eq : (fun ω (i : Fin (s₃ + 1)) ↦ coordProcess i.1 ω) = pref := by
      ext ω i; rw [coordProcess_apply]
    have hshift_eq' : ({ω : ℕ → ℝ | (fun s ↦ coordProcess (s₃ + s) ω) ∈ B_end j} : Set (ℕ → ℝ)) =
        shiftPath s₃ ⁻¹' B_end j := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, coordProcess_apply]
      have hfn : (fun s ↦ ω (s₃ + s)) = shiftPath s₃ ω :=
        funext fun s ↦ (shiftPath_apply s₃ ω s).symm
      rw [hfn]
    simpa only [Q, hpref_eq, hshift_eq'] using h
  have hmid_sub :
      middlePhasePathEvent f γ C n ≤ᵐ[Q] ⋃ j ∈ J_good, pref ⁻¹' A_j j := by
    filter_upwards [hcoord.eval_zero_ae, hcoord.exists_nat_eq_ae hs₃_pos]
      with w hw0 ⟨j, hj_le, hj_eq⟩ hw_mid
    rw [coordProcess_apply] at hw0 hj_eq
    obtain ⟨_, _, hL_ws3, hws3_U, hunabs⟩ := deterministic_t3_sandwich_of_mul_le hf hc_q hquad
      (le_max_left _ _) (le_max_right _ _) hn1 ha_small ha_quarter hc_small hC_ge1 hy₀_le
      hb₀_lo hb₀_hi hL_gt_half hU_lt_one hw0 hw_mid
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hj_le,
      hj_eq ▸ hL_ws3, hj_eq ▸ hws3_U⟩, ?_⟩
    exact ⟨mem_iInter.mpr fun i ↦ hunabs i.1 (Nat.le_of_lt_succ i.2), hj_eq⟩
  have hmid_le_sum : 1 - Real.exp (-C) ≤ ∑ j ∈ J_good, Q.real (pref ⁻¹' A_j j) := by
    rw [← measureReal_biUnion_finset (fun _ _ _ _ hij ↦ hdisj_pref hij)
      (fun j _ ↦ (hA_j_meas j).preimage hpref_meas)]
    refine (measureReal_middlePhasePathEvent_ge hf hn1 hy₀_Icc hC_ge1).trans ?_
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hmid_sub)
  by_cases hq1 : 1 ≤ q_end n
  · have hexp_nn : 0 ≤ Real.exp (-C) := (Real.exp_pos _).le
    have hgoal_nn : 0 ≤ Q.real G_goal := measureReal_nonneg
    linarith
  · push Not at hq1
    have h1q_nn : 0 ≤ 1 - q_end n := by linarith
    have hprod_ge :
        (1 - q_end n) * (1 - Real.exp (-C)) ≤
          ∑ j ∈ J_good, Q.real (pref ⁻¹' A_j j) * (consensusLaw f n (j : ℝ)).real (B_end j) := by
      calc (1 - q_end n) * (1 - Real.exp (-C))
          ≤ (1 - q_end n) * ∑ j ∈ J_good, Q.real (pref ⁻¹' A_j j) :=
            mul_le_mul_of_nonneg_left hmid_le_sum h1q_nn
        _ = ∑ j ∈ J_good, Q.real (pref ⁻¹' A_j j) * (1 - q_end n) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ j ∈ J_good, Q.real (pref ⁻¹' A_j j) * (consensusLaw f n (j : ℝ)).real (B_end j) :=
            Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left (hj_good_props j hj).1 measureReal_nonneg
    have hq_nn : 0 ≤ q_end n := by
      have h0 := hend_unif hn3 hn_inv4_le (hδ₂_le_δ₁.trans le_rfl |> fun _ ↦
        (by
          have : 1 - min δ₂ (δ / 4) ≤ lowerFracVal f c γ a b C 0 :=
            (hLU_unif C hC_ge1_lu 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.1
          have hle0 : lowerFracVal f c γ a b C 0 ≤ upperFracVal f γ a b C 0 := by
            have hb1 := (hLU_unif C hC_ge1_lu 0 ⟨le_rfl, zero_le_one⟩).2.1
            have hb2 := (hLU_unif C hC_ge1_lu 0 ⟨le_rfl, zero_le_one⟩).2.2.1
            linarith
          linarith [min_le_left δ₂ (δ / 4), hδ₂_le_δ₁] :
          1 - upperFracVal f γ a b C 0 ≤ δ₁))
        (isConsensusProcess_coordProcess f n (upperFracVal f γ a b C 0 * (n : ℝ)))
      have h1_le : 1 - q_end n ≤ 1 :=
        h0.trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      linarith
    have hexp_nn : 0 ≤ Real.exp (-C) := (Real.exp_pos _).le
    have hprod_expand : 1 - q_end n - Real.exp (-C) ≤ (1 - q_end n) * (1 - Real.exp (-C)) := by
      have hmul_nn : 0 ≤ q_end n * Real.exp (-C) := mul_nonneg hq_nn hexp_nn
      linarith
    exact hprod_expand.trans (hprod_ge.trans (hmarkov_sum ▸ hsum_goal))

/-! ### Proof of Theorem 1.2 -/

private lemma isInitialConfig_sub_of_isInitialConfig {d : ℝ} {x₀ : ℕ → ℝ}
    (hx₀ : IsInitialConfig d x₀) :
    IsInitialConfig (-d) (fun n : ℕ ↦ (n : ℝ) - x₀ n) := by
  rw [isInitialConfig_iff] at hx₀ ⊢
  have heq : (fun n : ℕ ↦ (n : ℝ) - x₀ n - ((n : ℝ) / 2 + -d * √(n : ℝ))) =
      fun n : ℕ ↦ -(x₀ n - ((n : ℝ) / 2 + d * √(n : ℝ))) := by ext n; ring
  rw [heq]
  exact hx₀.neg_left

private lemma eventually_mem_Icc_of_isInitialConfig {d : ℝ} {x₀ : ℕ → ℝ}
    (hx₀ : IsInitialConfig d x₀) :
    ∀ᶠ n : ℕ in atTop, x₀ n ∈ Icc (0 : ℝ) (n : ℝ) :=
  hx₀.eventually_one_le_and_mem_Icc.mono fun _ h ↦ h.2

private lemma measureReal_dominatingOpinion_X_ge_asympGaussian_sub {f : ℝ → ℝ} {m : ℕ}
    {β γ : ℝ} (hf : IsMajorityTypeWith f m β γ) (d : ℝ) {x₀ : ℕ → ℝ}
    (hx₀ : IsInitialConfig d x₀) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (gaussianReal d (asympVar γ)).real (Ici (0 : ℝ)) - ε ≤
        (P n).real {ω | dominatingOpinion n (X n) ω = some Opinion.X} := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  set ν := gaussianReal d (asympVar γ)
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hγ1
  let _ := nullSingletonClass_gaussianReal (μ := d) hv
  have hnull_id : NullSingletonClass (ν.map (id : ℝ → ℝ)) := by rwa [Measure.map_id]
  obtain ⟨c, hc_pos, q_end, hq_end, a₀, ha₀⟩ :=
    exists_consensusLaw_dominatingOpinion_and_runtime_sandwich hf one_pos
  obtain ⟨b₀, hb₀⟩ := ha₀ a₀ le_rfl
  obtain ⟨C₀, hC₀_ge1, hsand_C⟩ := hb₀ b₀ le_rfl
  -- Choose `k ≥ 1` (`C = γ^k`) large enough:
  have hpow_atTop : Tendsto (fun k : ℕ ↦ γ ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hγ1
  have hrk_tend : Tendsto (fun k : ℕ ↦
      (γ ^ k) ^ (-(1 / 4 : ℝ)) * c * γ ^ (-(a₀ : ℝ) + (b₀ : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (γ ^ k) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hpow_atTop
    simpa [ zero_mul ] using
      (h0.mul_const c).mul_const (γ ^ (-(a₀ : ℝ) + (b₀ : ℝ)))
  have hpolya_k := tendsto_sSup_abs_measureReal_ge_sub_of_tendstoInDistribution
    (tendsto_scaledCltGaussian_along_pow hγ1 d)
  have hexp_k : Tendsto (fun k : ℕ ↦ Real.exp (-(γ ^ k))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hpow_atTop)
  let K_pdf : ℝ := (√(2 * Real.pi * (asympVar γ : ℝ)))⁻¹
  have hK_pdf_pos : 0 < K_pdf := by
    dsimp only [K_pdf]
    have hv_pos : (0 : ℝ) < (asympVar γ : ℝ) :=
      lt_of_le_of_ne (NNReal.coe_nonneg _) (by exact_mod_cast hv.symm)
    positivity
  have hk_ev :=
    (eventually_ge_atTop (1 : ℕ)).and <|
      (hpow_atTop.eventually (eventually_ge_atTop (max C₀ γ))).and <|
        (hexp_k.eventually (Iio_mem_nhds (by positivity : 0 < ε / 8))).and <|
          ((Metric.tendsto_nhds.mp hpolya_k) (ε / 8) (by positivity)).and <|
            (hrk_tend.eventually (Iio_mem_nhds (div_pos (by positivity : 0 < ε / 8) hK_pdf_pos)))
  obtain ⟨k, hk1, hCk_ge, hexp_lt, hpolya_lt, hrk_lt⟩ := hk_ev.exists
  set C : ℝ := γ ^ k
  have hC_ge_C₀ : C₀ ≤ C := (le_max_left C₀ γ).trans hCk_ge
  have hC_ge_γ : γ ≤ C := (le_max_right C₀ γ).trans hCk_ge
  have hC_ge1 : 1 ≤ C := hC₀_ge1.trans hC_ge_C₀
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  obtain ⟨N₀, hN₀_ge3, hsand⟩ := hsand_C C hC_ge_C₀
  set r_k : ℝ := C ^ (-(1 / 4 : ℝ)) * c * γ ^ (-(a₀ : ℝ) + (b₀ : ℝ))
  have hrk_pos : 0 < r_k := by dsimp only [r_k]; positivity
  set ν_k := gaussianReal (scaledCltMean γ d C) (scaledCltVar γ C)
  have hfloor_k : ⌊Real.logb γ C⌋₊ = k := by
    dsimp only [C]
    rw [← Real.rpow_natCast, Real.logb_rpow hγ_pos hγ1.ne', Nat.floor_natCast]
  have hv_k_ne : scaledCltVar γ C ≠ 0 := by
    rw [scaledCltVar_def, hfloor_k]
    refine div_ne_zero (cltVar_ne_zero hγ1 hk1) ?_
    intro h0
    have hcoe : (NNReal.mk (C ^ 2) (sq_nonneg C) : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [NNReal.coe_mk] at hcoe
    nlinarith
  -- `ν_k.real (Ici r_k) ≥ ν.real (Ici 0) - ε / 4`:
  have hνk_Ici : ν.real (Ici (0 : ℝ)) - ε / 4 ≤ ν_k.real (Ici r_k) := by
    have hdiff_ν : ν.real (Ici (0 : ℝ)) - ν.real (Ici r_k) ≤ ε / 8 := by
      have hsub : Ici (0 : ℝ) \ Ici r_k ⊆ Icc 0 r_k := fun x hx ↦
        ⟨hx.1, le_of_not_ge hx.2⟩
      have hsplit : ν.real (Ici (0 : ℝ)) ≤ ν.real (Ici r_k) + ν.real (Icc 0 r_k) := by
        calc ν.real (Ici (0 : ℝ))
            ≤ ν.real (Ici r_k ∪ Icc 0 r_k) := measureReal_mono fun x hx ↦ by
              by_cases h : r_k ≤ x
              exacts [Or.inl h, Or.inr ⟨hx, le_of_not_ge h⟩]
          _ ≤ ν.real (Ici r_k) + ν.real (Icc 0 r_k) := measureReal_union_le _ _
      have hIcc_le : ν.real (Icc 0 r_k) ≤ ε / 8 := by
        calc ν.real (Icc 0 r_k)
            ≤ K_pdf * (r_k - 0) := measureReal_Icc_gaussianReal_le d hv hrk_pos.le
          _ = K_pdf * r_k := by rw [sub_zero]
          _ ≤ K_pdf * ((ε / 8) / K_pdf) :=
              mul_le_mul_of_nonneg_left (mem_Iio.mp hrk_lt).le hK_pdf_pos.le
          _ = ε / 8 := mul_div_cancel₀ _ hK_pdf_pos.ne'
      linarith
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |ν_k.real {z | x ≤ z} - ν.real {z | x ≤ z}|) :=
      ⟨2, by rintro _ ⟨x, rfl⟩; exact (abs_sub _ _).trans (by
        have h1 : ν_k.real {z | x ≤ z} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have h2 : ν.real {z | x ≤ z} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]; linarith)⟩
    rw [Real.dist_eq, sub_zero] at hpolya_lt
    have hpt := (le_csSup hbdd ⟨r_k, rfl⟩).trans_lt ((le_abs_self _).trans_lt hpolya_lt)
    dsimp only at hpt
    change |ν_k.real (Ici r_k) - ν.real (Ici r_k)| < ε / 8 at hpt
    linarith [(abs_lt.mp hpt).1]
  -- Pick `R_hi > r_k` so `ν_k.real {z | R_hi < |z|} ≤ ε / 8`:
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_measure_norm_gt_of_isTightMeasureSet
      (isTightMeasureSet_singleton (μ := ν_k))).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 8))))
  let R_hi : ℝ := max R₀ (r_k + 1)
  have hR_hi_pos : 0 < R_hi := lt_of_lt_of_le (by positivity) (le_max_right R₀ (r_k + 1))
  have hνk_tail : ν_k.real {z : ℝ | R_hi < z} ≤ ε / 8 := by
    have hlt := hR₀ R_hi (le_max_left R₀ (r_k + 1))
    rw [iSup_singleton] at hlt
    have hle : ν_k {z : ℝ | R_hi < |z|} ≤ ENNReal.ofReal (ε / 8) := by
      simpa [Real.norm_eq_abs] using hlt.le
    calc ν_k.real {z : ℝ | R_hi < z}
        ≤ ν_k.real {z : ℝ | R_hi < |z|} :=
          measureReal_mono fun z hz ↦ lt_of_lt_of_le hz (le_abs_self z)
      _ ≤ (ENNReal.ofReal (ε / 8)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = ε / 8 := ENNReal.toReal_ofReal (by positivity)
  -- CLT convergence `(X n k - n / 2) / (C √n) → ν_k`:
  have hclt_k := tendstoInDistribution_cltNormalized hf hx₀ hX k
  have hclt_C : TendstoInDistribution (fun n ω ↦ cltNormalized n (X n k ω) / C)
      atTop id P ν_k := by
    have hcomp := hclt_k.continuous_comp (continuous_id.div_const C)
    have hlaw : HasLaw (fun u : ℝ ↦ u / C) ν_k (gaussianReal (cltMean γ d k) (cltVar γ k)) := by
      dsimp only [ν_k]
      rw [scaledCltMean_def, scaledCltVar_def, hfloor_k]
      exact gaussianReal_div_const (HasLaw.id (μ := gaussianReal (cltMean γ d k) (cltVar γ k))) C
    refine ⟨hcomp.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hlim_eq : (⟨Measure.map id ν_k, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨Measure.map ((fun x : ℝ ↦ id x / C) ∘ id)
          (gaussianReal (cltMean γ d k) (cltVar γ k)), inferInstance⟩ :=
      Subtype.ext (Measure.map_id.trans hlaw.map_eq.symm)
    rw [hlim_eq]
    exact hcomp.tendsto
  let _ : NullSingletonClass (ν_k.map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal hv_k_ne
  have hpolya_le := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    hclt_C.forall_aemeasurable aemeasurable_id).mp hclt_C
  have hpolya_ge := tendsto_sSup_abs_measureReal_ge_sub_of_tendstoInDistribution hclt_C
  have hsq_small : ∀ᶠ n : ℕ in atTop,
      max 2 (γ ^ (a₀ + 1)) * (R_hi * C * √(n : ℝ)) ≤ (n : ℝ) ∧
        (n : ℝ) / 2 + R_hi * C * √(n : ℝ) ≤ (n : ℝ) := by
    let M_c : ℝ := max (max 2 (γ ^ (a₀ + 1)) * (R_hi * C)) (2 * R_hi * C)
    have ht0 : Tendsto (fun n : ℕ ↦ M_c * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul M_c
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      ht0.eventually (Iio_mem_nhds one_pos)] with n hn1 hlt
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmul := mul_lt_mul_of_pos_right hlt hnpos
    have hrw : M_c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) = M_c * √(n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc M_c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)
          = M_c * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = M_c * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hnpos]; norm_num
    rw [hrw, one_mul] at hmul
    have h1 : max 2 (γ ^ (a₀ + 1)) * (R_hi * C * √(n : ℝ)) ≤ M_c * √(n : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    have h2 : 2 * R_hi * C * √(n : ℝ) ≤ M_c * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    exact ⟨h1.trans hmul.le, by linarith⟩
  filter_upwards [eventually_ge_atTop N₀, hsq_small,
    (Metric.tendsto_nhds.mp hq_end) (ε / 8) (by positivity),
    (Metric.tendsto_nhds.mp hpolya_ge) (ε / 16) (by positivity),
    (Metric.tendsto_nhds.mp hpolya_le) (ε / 16) (by positivity)]
    with n hnN₀ ⟨hmul_hi, hsum_le_n⟩ hq_n hge_n hle_n
  have hn1 : 1 ≤ n := by have := hN₀_ge3; omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hCsq_pos : 0 < C * √(n : ℝ) := mul_pos hC_pos hsq_pos
  -- Bound `(P n).real` on `[r_k, R_hi]` for `U_n := cltNormalized n (X n k) / C`:
  set U_n : Ω n → ℝ := fun ω ↦ cltNormalized n (X n k ω) / C
  have hUn_ae : AEMeasurable U_n (P n) := hclt_C.forall_aemeasurable n
  have hge_pt : ν_k.real (Ici r_k) - ε / 16 ≤ (P n).real {ω | r_k ≤ U_n ω} := by
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |(P n).real {ω | x ≤ U_n ω} - ν_k.real {z | x ≤ z}|) :=
      ⟨2, by rintro _ ⟨x, rfl⟩; exact (abs_sub _ _).trans (by
        have h1 : (P n).real {ω | x ≤ U_n ω} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have h2 : ν_k.real {z | x ≤ z} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]; linarith)⟩
    rw [Real.dist_eq, sub_zero] at hge_n
    have hpt := (le_csSup hbdd ⟨r_k, rfl⟩).trans_lt ((le_abs_self _).trans_lt hge_n)
    dsimp only at hpt
    change |(P n).real {ω | r_k ≤ U_n ω} - ν_k.real (Ici r_k)| < ε / 16 at hpt
    linarith [(abs_lt.mp hpt).1]
  have hhi_pt : (P n).real {ω | R_hi < U_n ω} ≤ ε / 8 + ε / 16 := by
    have hbdd := bddAbove_range_abs_measureReal_le_sub (P n) ν_k U_n id
    rw [Real.dist_eq, sub_zero] at hle_n
    have hpt := (le_csSup hbdd ⟨R_hi, rfl⟩).trans_lt ((le_abs_self _).trans_lt hle_n)
    dsimp only [id_eq] at hpt
    have hc1 : (P n).real {ω | R_hi < U_n ω} = 1 - (P n).real {ω | U_n ω ≤ R_hi} := by
      have hcomp_set : ({ω : Ω n | U_n ω ≤ R_hi} : Set (Ω n))ᶜ = {ω | R_hi < U_n ω} := by
        ext ω; simp
      rw [← hcomp_set]
      exact probReal_compl_eq_one_sub₀ (hUn_ae.nullMeasurable measurableSet_Iic)
    have hc2 : ν_k.real {z : ℝ | R_hi < z} = 1 - ν_k.real {z : ℝ | z ≤ R_hi} := by
      have hcomp_set : ({z : ℝ | z ≤ R_hi} : Set ℝ)ᶜ = {z | R_hi < z} := by ext z; simp
      rw [← hcomp_set]
      exact probReal_compl_eq_one_sub measurableSet_Iic
    linarith [(abs_lt.mp hpt).1, hνk_tail, hc1, hc2]
  have hband_prob : ν.real (Ici (0 : ℝ)) - 1 / 2 * ε ≤
      (P n).real {ω | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi} := by
    have hle_sum : (P n).real {ω | r_k ≤ U_n ω} ≤
        (P n).real {ω | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi} + (P n).real {ω | R_hi < U_n ω} := by
      calc (P n).real {ω | r_k ≤ U_n ω}
          ≤ (P n).real ({ω | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi} ∪ {ω | R_hi < U_n ω}) :=
            measureReal_mono fun ω hω ↦ by
              rcases le_or_gt (U_n ω) R_hi with h1 | h2
              exacts [Or.inl ⟨hω, h1⟩, Or.inr h2]
        _ ≤ _ := measureReal_union_le _ _
    linarith [hνk_Ici, hge_pt, hhi_pt]
  -- Partition `{r_k ≤ U_n ≤ R_hi}` into integer fibers `{X n k = m₀}`:
  let M_good : Finset ℕ := (Finset.Iic n).filter fun m₀ ↦
    r_k * C * √(n : ℝ) ≤ (m₀ : ℝ) - (n : ℝ) / 2 ∧
      (m₀ : ℝ) - (n : ℝ) / 2 ≤ R_hi * C * √(n : ℝ)
  have hae_band : ({ω : Ω n | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi} : Set (Ω n)) =ᵐ[P n]
      ⋃ m₀ ∈ M_good, {ω | X n k ω = (m₀ : ℝ)} := by
    filter_upwards [(hX n).exists_nat_eq_ae hk1] with ω ⟨m₀, hm₀_le, hm₀_eq⟩
    have hiff : (r_k ≤ U_n ω ∧ U_n ω ≤ R_hi) ↔
        (r_k * C * √(n : ℝ) ≤ (m₀ : ℝ) - (n : ℝ) / 2 ∧
          (m₀ : ℝ) - (n : ℝ) / 2 ≤ R_hi * C * √(n : ℝ)) := by
      dsimp only [U_n]
      rw [hm₀_eq, cltNormalized_apply, div_div, le_div_iff₀ (mul_pos hsq_pos hC_pos),
        div_le_iff₀ (mul_pos hsq_pos hC_pos)]
      exact and_congr (by constructor <;> (intro h; linarith))
        (by constructor <;> (intro h; linarith))
    simp only [M_good, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_Iic]
    exact ⟨fun h ↦ ⟨m₀, ⟨hm₀_le, hiff.mp h⟩, hm₀_eq⟩,
      fun ⟨m₁, ⟨_, hm₁_bd⟩, hm₁_eq⟩ ↦ by
        obtain rfl : m₁ = m₀ := Nat.cast_injective (hm₁_eq.symm.trans hm₀_eq)
        exact hiff.mpr hm₁_bd⟩
  let B_DX : Set (ℕ → ℝ) := dominatingOpinion n coordProcess ⁻¹' {some Opinion.X}
  have hB_DX_meas : MeasurableSet B_DX :=
    (measurableSet_singleton _).preimage (measurable_dominatingOpinion_coordProcess n)
  have hdisj_m : Pairwise fun i j : ℕ ↦
      Disjoint ({ω : Ω n | X n k ω = (i : ℝ)}) ({ω | X n k ω = (j : ℝ)}) :=
    fun i j hij ↦ Set.disjoint_left.2 fun ω h₁ h₂ ↦
      hij (Nat.cast_injective (h₁.symm.trans h₂))
  have hm_null (m₀ : ℕ) : NullMeasurableSet {ω : Ω n | X n k ω = (m₀ : ℝ)} (P n) :=
    ((hX n).aemeasurable_eval k).nullMeasurable (measurableSet_singleton _)
  have hshift_null : NullMeasurableSet {ω : Ω n | (fun s ↦ X n (k + s) ω) ∈ B_DX} (P n) := by
    have hpre : ({ω : Ω n | (fun s ↦ X n (k + s) ω) ∈ B_DX} : Set (Ω n)) =
        (fun ω t ↦ X n t ω) ⁻¹' (shiftPath k ⁻¹' B_DX) := by
      ext ω
      have hfn : (fun s ↦ X n (k + s) ω) = shiftPath k (fun t ↦ X n t ω) :=
        funext fun s ↦ (shiftPath_apply k (fun t ↦ X n t ω) s).symm
      simp [hfn]
    rw [hpre]
    exact ((hX n).aemeasurable_path).nullMeasurable (hB_DX_meas.preimage (measurable_shiftPath k))
  have hdom_ge_sum :
      ∑ m₀ ∈ M_good, (P n).real ({ω | X n k ω = (m₀ : ℝ)} ∩
        {ω | (fun s ↦ X n (k + s) ω) ∈ B_DX}) ≤
        (P n).real {ω | dominatingOpinion n (X n) ω = some Opinion.X} := by
    rw [← measureReal_biUnion_finset₀
      (fun _ _ _ _ hij ↦ ((hdisj_m hij).mono inter_subset_left inter_subset_left).aedisjoint)
      (fun m₀ _ ↦ (hm_null m₀).inter hshift_null)]
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [(hX n).dominatingOpinion_eq_some_ae hf.mapsTo hf.apply_zero hf.apply_one hn1]
      with ω ⟨_, hX_iff, _⟩ hw_un
    obtain ⟨m₀, _, _, hDX_shift⟩ := mem_iUnion₂.mp hw_un
    change dominatingOpinion n coordProcess (fun s ↦ X n (k + s) ω) = some Opinion.X at hDX_shift
    rw [dominatingOpinion_eq_some_X_iff] at hDX_shift
    obtain ⟨u, hu⟩ := hDX_shift.1
    rw [coordProcess_apply] at hu
    exact hX_iff.mpr ⟨k + u, hu⟩
  rw [Real.dist_eq, sub_zero] at hq_n
  have hq_le : q_end n ≤ ε / 8 := (le_abs_self _).trans (mem_Iio.mp hq_n).le
  have hexp_le : Real.exp (-C) ≤ ε / 8 := (mem_Iio.mp hexp_lt).le
  have hfac_ge : ∀ m₀ ∈ M_good,
      1 - ε / 4 ≤ (consensusLaw f n (m₀ : ℝ)).real B_DX := by
    intro m₀ hm₀
    obtain ⟨hm₀_le, hlo_m, hhi_m⟩ := Finset.mem_filter.mp hm₀
    have hmul_m : max 2 (γ ^ (a₀ + 1)) * ((m₀ : ℝ) - (n : ℝ) / 2) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hhi_m (by positivity)).trans hmul_hi
    have hs_m := hsand hnN₀ (Nat.cast_le.mpr (Finset.mem_Iic.mp hm₀_le)) hlo_m hmul_m
    have hle_m := hs_m.trans (measureReal_mono fun w hw ↦ hw.1)
    linarith
  by_cases hε4 : 1 ≤ ε / 4
  · have hν_le1 : ν.real (Ici (0 : ℝ)) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hnn : 0 ≤ (P n).real {ω | dominatingOpinion n (X n) ω = some Opinion.X} :=
      measureReal_nonneg
    linarith
  · push Not at hε4
    have h1ε_nn : 0 ≤ 1 - ε / 4 := by linarith
    have hsum_m_eq : ∑ m₀ ∈ M_good, (P n).real {ω | X n k ω = (m₀ : ℝ)} =
        (P n).real {ω | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi} := by
      rw [← measureReal_biUnion_finset₀ (fun _ _ _ _ hij ↦ (hdisj_m hij).aedisjoint)
        (fun m₀ _ ↦ hm_null m₀), measureReal_congr hae_band]
    have hchain : (1 - ε / 4) * (P n).real {ω | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi} ≤
        (P n).real {ω | dominatingOpinion n (X n) ω = some Opinion.X} := by
      calc (1 - ε / 4) * (P n).real {ω | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi}
          = ∑ m₀ ∈ M_good, (P n).real {ω | X n k ω = (m₀ : ℝ)} * (1 - ε / 4) := by
            rw [← hsum_m_eq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ m₀ ∈ M_good, (P n).real {ω | X n k ω = (m₀ : ℝ)} *
              (consensusLaw f n (m₀ : ℝ)).real B_DX :=
            Finset.sum_le_sum fun m₀ hm₀ ↦
              mul_le_mul_of_nonneg_left (hfac_ge m₀ hm₀) measureReal_nonneg
        _ = ∑ m₀ ∈ M_good, (P n).real ({ω | X n k ω = (m₀ : ℝ)} ∩
              {ω | (fun s ↦ X n (k + s) ω) ∈ B_DX}) :=
            Finset.sum_congr rfl fun m₀ _ ↦
              ((hX n).measureReal_eval_eq_inter_shift hk1 m₀ hB_DX_meas).symm
        _ ≤ (P n).real {ω | dominatingOpinion n (X n) ω = some Opinion.X} := hdom_ge_sum
    have hp_le1 : (P n).real {ω | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hprod_ge : (P n).real {ω | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi} - ε / 4 ≤
        (1 - ε / 4) * (P n).real {ω | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi} := by
      have : (ε / 4) * (P n).real {ω | r_k ≤ U_n ω ∧ U_n ω ≤ R_hi} ≤ (ε / 4) * 1 :=
        mul_le_mul_of_nonneg_left hp_le1 (by positivity)
      linarith
    linarith

/-- **Theorem 1.2** (`Opinion.X` part): for `X_0 = n / 2 + d √n + o(√n)` and
majority-type `f`, `P(D_n(X_0) = X) → P(Z ≥ 0)` where `Z ~ N(d, 1 / (4(γ^2 - 1)))`. -/
theorem tendsto_measureReal_dominatingOpinion_X {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (d : ℝ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | dominatingOpinion n (X n) ω = some Opinion.X})
      atTop (𝓝 ((gaussianReal d (asympVar γ)).real (Ici (0 : ℝ)))) := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hγ1
  let _ := nullSingletonClass_gaussianReal (μ := d) hv
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N_mem, hN_mem⟩ := eventually_atTop.mp (eventually_mem_Icc_of_isInitialConfig hx₀)
  let N_base : ℕ := max N_mem 1
  let x₀' : ℕ → ℝ := fun n ↦ if N_base ≤ n then (n : ℝ) - x₀ n else (n : ℝ) / 2
  have hx₀' : IsInitialConfig (-d) x₀' := by
    rw [isInitialConfig_iff]
    refine (isInitialConfig_iff.mp (isInitialConfig_sub_of_isInitialConfig hx₀)).congr' ?_
      EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop N_base] with n hn
    simp [x₀', hn]
  have hlo_X := measureReal_dominatingOpinion_X_ge_asympGaussian_sub hf d hx₀ hX (half_pos hε)
  have hlo_Y := measureReal_dominatingOpinion_X_ge_asympGaussian_sub hf (-d) hx₀'
    (fun n ↦ isConsensusProcess_coordProcess f n (x₀' n)) (half_pos hε)
  have hneg_gauss : (gaussianReal (-d) (asympVar γ)).real (Ici (0 : ℝ)) =
      1 - (gaussianReal d (asympVar γ)).real (Ici (0 : ℝ)) := by
    rw [← gaussianReal_map_neg (μ := d) (v := asympVar γ),
      map_measureReal_apply measurable_neg measurableSet_Ici]
    have hpre : Neg.neg ⁻¹' (Ici (0 : ℝ)) = Iic (0 : ℝ) := by ext z; simp
    have hae_compl : (Iic (0 : ℝ) : Set ℝ) =ᵐ[gaussianReal d (asympVar γ)] (Ici (0 : ℝ))ᶜ := by
      have hdiff : Iic (0 : ℝ) \ (Ici (0 : ℝ))ᶜ = {(0 : ℝ)} := by
        ext z
        simp only [Set.mem_sdiff, mem_Iic, mem_compl_iff, mem_Ici, not_not, mem_singleton_iff]
        exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
      have hdiff2 : (Ici (0 : ℝ))ᶜ \ Iic (0 : ℝ) = ∅ := by
        ext z
        simp only [Set.mem_sdiff, mem_compl_iff, mem_Ici, not_le, mem_Iic, mem_empty_iff_false,
          iff_false, not_and]
        exact fun hlt hgt ↦ lt_asymm hlt hgt
      exact ae_eq_set.mpr ⟨by rw [hdiff, measure_singleton], by rw [hdiff2, measure_empty]⟩
    rw [hpre, measureReal_congr hae_compl, probReal_compl_eq_one_sub measurableSet_Ici]
  filter_upwards [eventually_ge_atTop N_base, hlo_X, hlo_Y] with n hn h1 h2
  have hn1 : 1 ≤ n := (le_max_right N_mem 1).trans hn
  have hY_proc : IsConsensusProcess f n ((n : ℝ) - x₀ n)
      (Papers.arxiv_2605_19131.minorityCount n (X n)) (P n) :=
    (hX n).minorityCount hf.mapsTo hf.symm hn1 (hN_mem n ((le_max_left N_mem 1).trans hn))
  have hm_DX : MeasurableSet (dominatingOpinion n coordProcess ⁻¹' {some Opinion.X}) :=
    (measurableSet_singleton _).preimage (measurable_dominatingOpinion_coordProcess n)
  have hY_eq : (consensusLaw f n (x₀' n)).real
        {w | dominatingOpinion n coordProcess w = some Opinion.X} =
      (P n).real {ω | dominatingOpinion n (X n) ω = some Opinion.Y} := by
    have hx₀'_eq : x₀' n = (n : ℝ) - x₀ n := by simp only [x₀', hn, ↓reduceIte]
    have hset : ({ω : Ω n | dominatingOpinion n (X n) ω = some Opinion.Y} : Set (Ω n)) =
        (fun ω s ↦ Papers.arxiv_2605_19131.minorityCount n (X n) s ω) ⁻¹'
          (dominatingOpinion n coordProcess ⁻¹' {some Opinion.X}) := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, dominatingOpinion_eq_some_Y_iff,
        dominatingOpinion_eq_some_X_iff, coordProcess_apply, minorityCount_apply, sub_sub_cancel]
    rw [hx₀'_eq, hset, hY_proc.measureReal_path_preimage hm_DX]
    rfl
  have hsum_P := (hX n).measureReal_dominatingOpinion_add_eq_one
    hf.mapsTo hf.apply_zero hf.apply_one hn1
  rw [hY_eq, hneg_gauss] at h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 1.2** (`Opinion.Y` part): for `X_0 = n / 2 + d √n + o(√n)` and
majority-type `f`, `P(D_n(X_0) = Y) → P(Z ≤ 0)` where `Z ~ N(d, 1 / (4(γ^2 - 1)))`. -/
theorem tendsto_measureReal_dominatingOpinion_Y {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (d : ℝ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | dominatingOpinion n (X n) ω = some Opinion.Y})
      atTop (𝓝 ((gaussianReal d (asympVar γ)).real (Iic (0 : ℝ)))) := by
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hf.gamma_gt_one
  let _ := nullSingletonClass_gaussianReal (μ := d) hv
  have hae_compl : (Iic (0 : ℝ) : Set ℝ) =ᵐ[gaussianReal d (asympVar γ)] (Ici (0 : ℝ))ᶜ := by
    have hdiff : Iic (0 : ℝ) \ (Ici (0 : ℝ))ᶜ = {(0 : ℝ)} := by
      ext z; simp only [Set.mem_sdiff, mem_Iic, mem_compl_iff, mem_Ici, not_not, mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
    have hdiff2 : (Ici (0 : ℝ))ᶜ \ Iic (0 : ℝ) = ∅ := by
      ext z; simp only [Set.mem_sdiff, mem_compl_iff, mem_Ici, not_le, mem_Iic, mem_empty_iff_false,
        iff_false, not_and]
      exact fun hlt hgt ↦ lt_asymm hlt hgt
    exact ae_eq_set.mpr ⟨by rw [hdiff, measure_singleton], by rw [hdiff2, measure_empty]⟩
  have hlim_eq : (gaussianReal d (asympVar γ)).real (Iic (0 : ℝ)) =
      1 - (gaussianReal d (asympVar γ)).real (Ici (0 : ℝ)) := by
    rw [measureReal_congr hae_compl, probReal_compl_eq_one_sub measurableSet_Ici]
  rw [hlim_eq]
  refine (tendsto_const_nhds.sub
    (tendsto_measureReal_dominatingOpinion_X hf d hx₀ hX)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hsum := (hX n).measureReal_dominatingOpinion_add_eq_one
    hf.mapsTo hf.apply_zero hf.apply_one hn1
  linarith

end Papers.arxiv_2605_19131
