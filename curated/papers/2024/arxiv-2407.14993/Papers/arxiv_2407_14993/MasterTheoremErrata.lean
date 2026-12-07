module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14993.MasterTheorem

import Mathlib.Probability.Moments.Variance

/-!
# Erratum Counterexample for the Supremum Master Theorem

Formalizes under standard Lean axioms a genuine-carrier counterexample refuting the printed
sample-size / noise condition `a_n ≥ max 2 ((12 * γ * Cnoise / (dq * Cpack ^ (γ / dq))) ^ 4)` in
Theorem B.6(ii) (`\label{thm:lower:master:sup}`, `sec_app_master.tex`, lines 214–222 and 341).

## Main declaration

- `not_master_sup_of_printed_conds`: concrete witness on `X = unitCube 1`, `Cpack = 1 / 4`,
  `ρMinus = 1 / 4`, `ρPlus = 1 / 2`, `ζ = γ = 1`, `n = 7`, `a_n = Real.exp 12000000`,
  `Cnoise = 3000000 / a_n`, and `P = multivariateGaussian 0 ((1 / (2 * Cnoise)) • 1)` satisfying
  all hypotheses of `master_sup_lower_bound` (and global `psiMax`/`chiCount`) together with the
  printed `ha_max` condition, while a thresholding-and-inversion estimator achieves worst-case
  supremum-loss tail probability `≤ 1016064 / 6000000 < 1 / 4`.

## Source correspondence

- Theorem B.6(ii) (`\label{thm:lower:master:sup}`, `sec_app_master.tex`, lines 214–222, 337–341)
  — refuted under the printed `ha_max` by `not_master_sup_of_printed_conds`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2407_14993

noncomputable section

private lemma hasNoiseKLBound_smul_one_err {d : ℕ} {v : ℝ} (hv : 0 < v) :
    HasNoiseKLBound (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (v • 1))
      (1 / (2 * v)) := by
  refine hasNoiseKLBound_multivariateGaussian (Matrix.PosDef.one.smul hv) hv fun x ↦ ?_
  have hlin : Matrix.toEuclideanLin (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x = v • x := by
    ext i
    change (Matrix.toLpLin 2 2 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x).ofLp i = (v • x).ofLp i
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]

private lemma gaussian_coord_tail_le {v : ℝ} (hv : 0 < v) (j : Fin 2) {T : ℝ} (hT : 0 < T) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (v • 1))
      {w : EuclideanSpace ℝ (Fin 2) | T ≤ |w.ofLp j|} ≤ ENNReal.ofReal (v / T ^ 2) := by
  have hS : (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hv
  have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp j)
      (multivariateGaussian 0 (v • 1)) (gaussianReal 0 v.toNNReal) := by
    convert measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      hS.posSemidef (i := j) using 2
    · simp
    · rw [show (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) j j = v by simp]
  have hev : {w : EuclideanSpace ℝ (Fin 2) | T ≤ |w.ofLp j|} =
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp j) ⁻¹' {t : ℝ | T ≤ |t|} := rfl
  have hs : MeasurableSet {t : ℝ | T ≤ |t|} :=
    isClosed_Ici.measurableSet.preimage continuous_abs.measurable
  rw [hev, hmp.measure_preimage hs.nullMeasurableSet]
  have hcheb := meas_ge_le_variance_div_sq (μ := gaussianReal 0 v.toNNReal)
    (memLp_id_gaussianReal 2) hT
  dsimp only [id] at hcheb
  rw [integral_id_gaussianReal, variance_id_gaussianReal, Real.coe_toNNReal v hv.le] at hcheb
  convert hcheb using 2
  ext t; simp only [sub_zero]

private def errQLoc (k : Fin 7) : EuclideanSpace ℝ (Fin 1) :=
  ((-(1 / 4 : ℝ) + (k.1 : ℝ) / 4)) • basisVec 0

private noncomputable def errIdx (z : EuclideanSpace ℝ (Fin 1)) : Fin 7 :=
  ⟨min 6 ⌊4 * z.ofLp 0 + 3 / 2⌋₊, Nat.lt_of_le_of_lt (min_le_left _ _) (by omega)⟩

private lemma errQLoc_mem_ball_of_mem_Ioo {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z.ofLp 0 ∈ Set.Ioo (-(1 / 2 : ℝ)) (3 / 2)) {r : ℝ} (hr : 1 / 4 ≤ r) :
    errQLoc (errIdx z) ∈ Metric.ball z r := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖errQLoc (errIdx z) - z‖ =
      |(-(1 / 4 : ℝ) + ((errIdx z).1 : ℝ) / 4) - z.ofLp 0| := by
    have heq : (errQLoc (errIdx z) - z).ofLp 0 =
        (-(1 / 4 : ℝ) + ((errIdx z).1 : ℝ) / 4) - z.ofLp 0 := by
      simp [errQLoc]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, heq]
  rw [hnorm]
  refine lt_of_lt_of_le ?_ hr
  dsimp only [errIdx]
  set m : ℕ := ⌊4 * z.ofLp 0 + 3 / 2⌋₊
  rcases le_or_gt m 6 with hm6 | hm6
  · rw [min_eq_right hm6]
    by_cases hneg : 4 * z.ofLp 0 + 3 / 2 < 1
    · have hm0 : m = 0 := Nat.floor_eq_zero.mpr hneg
      rw [hm0, Nat.cast_zero, zero_div, add_zero, abs_lt]
      constructor <;> linarith [hz.1]
    · push Not at hneg
      have hlo : (m : ℝ) ≤ 4 * z.ofLp 0 + 3 / 2 := Nat.floor_le (by linarith)
      have hhi : 4 * z.ofLp 0 + 3 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_lt]; constructor <;> linarith
  · rw [min_eq_left hm6.le]
    have hlo : (7 : ℝ) ≤ 4 * z.ofLp 0 + 3 / 2 := by
      have : 7 ≤ m := hm6
      have hle : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      exact hle.trans (Nat.floor_le (by linarith [Nat.floor_pos.mp (by omega : 0 < m)]))
    rw [abs_lt]; constructor <;> linarith [hz.2]

private lemma scaled_cone_sub_le {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hg : g = fun w ↦ max 0 (1 - ‖w‖) • basisVec 0) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (z₁ z₂ x : EuclideanSpace ℝ (Fin 1)) :
    ‖r₁ • g (r₁⁻¹ • (x - z₁)) - r₂ • g (r₂⁻¹ • (x - z₂))‖ ≤ |r₁ - r₂| + ‖z₁ - z₂‖ := by
  have hrepr : ∀ {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin 1)),
      r • g (r⁻¹ • (x - z)) = max 0 (r - ‖x - z‖) • basisVec 0 := fun {r} hr z ↦ by
    subst hg; rw [smul_smul]; congr 1
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_sub, mul_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), mul_inv_cancel_left₀ hr.ne']
  rw [hrepr hr₁ z₁, hrepr hr₂ z₂, ← sub_smul, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs]
  have h1 : |max 0 (r₁ - ‖x - z₁‖) - max 0 (r₂ - ‖x - z₂‖)| ≤
      |(r₁ - ‖x - z₁‖) - (r₂ - ‖x - z₂‖)| := by
    rw [abs_sub_le_iff]; constructor
    · rcases le_total 0 (r₁ - ‖x - z₁‖) with ha | ha
      · rw [max_eq_right ha]
        linarith [le_max_right 0 (r₂ - ‖x - z₂‖),
          le_abs_self ((r₁ - ‖x - z₁‖) - (r₂ - ‖x - z₂‖))]
      · rw [max_eq_left ha]
        linarith [le_max_left 0 (r₂ - ‖x - z₂‖),
          abs_nonneg ((r₁ - ‖x - z₁‖) - (r₂ - ‖x - z₂‖))]
    · rcases le_total 0 (r₂ - ‖x - z₂‖) with hb | hb
      · rw [max_eq_right hb]
        linarith [le_max_right 0 (r₁ - ‖x - z₁‖),
          neg_le_abs ((r₁ - ‖x - z₁‖) - (r₂ - ‖x - z₂‖))]
      · rw [max_eq_left hb]
        linarith [le_max_left 0 (r₁ - ‖x - z₁‖),
          abs_nonneg ((r₁ - ‖x - z₁‖) - (r₂ - ‖x - z₂‖))]
  have h2 : |(r₁ - ‖x - z₁‖) - (r₂ - ‖x - z₂‖)| ≤ |r₁ - r₂| + |‖x - z₂‖ - ‖x - z₁‖| := by
    rw [show (r₁ - ‖x - z₁‖) - (r₂ - ‖x - z₂‖) = (r₁ - r₂) + (‖x - z₂‖ - ‖x - z₁‖) by ring]
    exact abs_add_le _ _
  have h3 : |‖x - z₂‖ - ‖x - z₁‖| ≤ ‖z₁ - z₂‖ := by
    simpa [norm_sub_rev z₁ z₂, show (x - z₂) - (x - z₁) = z₁ - z₂ by abel] using
      abs_norm_sub_norm_le (x - z₂) (x - z₁)
  exact h1.trans (h2.trans (add_le_add_right h3 _))

/-- **Genuine-carrier counterexample to printed Theorem B.6(ii)**: on `X = unitCube 1`,
`Cpack = 1 / 4`, `ρMinus = 1 / 4`, `ρPlus = 1 / 2`, `ζ = γ = 1`, `n = 7`,
`a_n = Real.exp 12000000`, `Cnoise = 3000000 / a_n`, and
`P = multivariateGaussian 0 ((1 / (2 * Cnoise)) • 1)`, every hypothesis of `master_sup_lower_bound`
(and global `psiMax` / `chiCount`) holds together with the printed `ha_max` bound, yet a
thresholding-and-inversion estimator achieves worst-case supremum-loss tail probability `< 1 / 4`.
-/
theorem not_master_sup_of_printed_conds :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (Θ : Set (Option (EuclideanSpace ℝ (Fin 1) × ℝ)))
      (q : Option (EuclideanSpace ℝ (Fin 1) × ℝ) → Fin 7 → EuclideanSpace ℝ (Fin 1))
      (u : Option (EuclideanSpace ℝ (Fin 1) × ℝ) → Fin 7 → EuclideanSpace ℝ (Fin 2))
      (fTarget : Option (EuclideanSpace ℝ (Fin 1) × ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (θ₀ : Option (EuclideanSpace ℝ (Fin 1) × ℝ))
      (θAlt : EuclideanSpace ℝ (Fin 1) → ℝ → Option (EuclideanSpace ℝ (Fin 1) × ℝ)),
      let a_n : ℝ := Real.exp 12000000
      let Cnoise : ℝ := 3000000 / a_n
      let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 / (2 * Cnoise)) • 1)
      let ρMinus : ℝ := 1 / 4
      let ρPlus : ℝ := 1 / 2
      let Cpack : ℝ := 1 / 4
      let ζ : ℝ := 1
      let γ : ℝ := 1
      HasNoiseKLBound P Cnoise ∧ Continuous g ∧ Function.support g ⊆ Metric.ball 0 1 ∧
      0 < supNorm g ∧ θ₀ ∈ Θ ∧ (∀ x ∈ X, fTarget θ₀ x = 0) ∧
      0 < ρMinus ∧ ρMinus < ρPlus ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, θAlt z r ∈ Θ) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, ∀ x ∈ X,
        fTarget (θAlt z r) x = r ^ ζ • g (r⁻¹ • (x - z)) + 0) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus, ∀ z, ∀ k : Fin 7, q θ₀ k ∉ Metric.ball z r →
        q (θAlt z r) k = q θ₀ k ∧ u (θAlt z r) k = u θ₀ k) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus,
        psiMax u θ₀ θAlt r ^ 2 * chiCount q θ₀ r ≤ ENNReal.ofReal (a_n * r ^ γ)) ∧
      (∀ r ∈ Set.Icc ρMinus ρPlus,
        psiMaxOn X u θ₀ θAlt r ^ 2 * chiCountOn X q θ₀ r ≤ ENNReal.ofReal (a_n * r ^ γ)) ∧
      HasInnerBallPacking X Cpack ρMinus ρPlus ∧
      max 2 (((12 * γ * Cnoise) / ((1 : ℝ) * Cpack ^ (γ / (1 : ℝ)))) ^ 4) ≤ a_n ∧
      (12 * γ * Cnoise / (1 : ℝ)) * a_n * (Real.log a_n)⁻¹ ≤ ρMinus ^ (-γ) ∧
      ρPlus ^ (-γ) ≤ (12 * γ * Cnoise / (1 : ℝ)) * a_n * (Real.log a_n)⁻¹ ∧
      (⨅ fHat : (Fin 7 → EuclideanSpace ℝ (Fin 2)) →
          (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        ⨆ θ : Θ, (obsLaw (u θ.1) P).real
          {y | ENNReal.ofReal ((1 / 2 : ℝ) * supNorm g *
              ((12 * γ * Cnoise / (1 : ℝ)) * a_n * (Real.log a_n)⁻¹) ^ (-(ζ / γ))) ≤
            supLoss X (fHat y) (fTarget θ.1)}) < 1 / 4 := by
  classical
  let X : Set (EuclideanSpace ℝ (Fin 1)) := unitCube 1
  let a_n : ℝ := Real.exp 12000000
  have ha_pos : 0 < a_n := Real.exp_pos _
  have hlog_eq : Real.log a_n = 12000000 := Real.log_exp _
  let Cnoise : ℝ := 3000000 / a_n
  have hCnoise_pos : 0 < Cnoise := by dsimp [Cnoise]; positivity
  let v : ℝ := 1 / (2 * Cnoise)
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have hv_eq : v = a_n / 6000000 := by
    dsimp [v, Cnoise]; field_simp [ha_pos.ne']; norm_num
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (v • 1)
  have hNoise : HasNoiseKLBound P Cnoise := by
    have heq : (1 / (2 * v) : ℝ) = Cnoise := by
      dsimp [v]; field_simp [hCnoise_pos.ne']
    exact heq ▸ hasNoiseKLBound_smul_one_err (d := 2) hv_pos
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun w ↦ max 0 (1 - ‖w‖) • basisVec 0
  have hg_cont : Continuous g :=
    (continuous_const.max (continuous_const.sub continuous_norm)).smul continuous_const
  have hg_supp : Function.support g ⊆ Metric.ball 0 1 := fun w hw ↦ by
    rw [Function.mem_support] at hw; by_contra hnot
    have hge : 1 ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hnot
    exact hw (by simp [g, max_eq_left (by linarith : 1 - ‖w‖ ≤ 0)])
  have hg_le1 : ∀ w, ‖g w‖ ≤ 1 := fun w ↦ by
    rw [norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [norm_nonneg w])
  have hsup_g : supNorm g = 1 := le_antisymm (supNorm_le_of_forall_le zero_le_one hg_le1)
    ((by simp [g, norm_basisVec] : (1 : ℝ) = ‖g 0‖).trans_le (norm_le_supNorm ⟨1, hg_le1⟩ 0))
  let B : ℝ := Real.sqrt (a_n / 56)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hB_sq : B ^ 2 = a_n / 56 := Real.sq_sqrt (by positivity)
  let Param := Option (EuclideanSpace ℝ (Fin 1) × ℝ)
  let Θ : Set Param := {none} ∪ {p | ∃ z r, p = some (z, r) ∧ r ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)}
  let q : Param → Fin 7 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ errQLoc
  let cz (z : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 + (z.ofLp 0 + 1 / 2) / 4) * B
  let cr (r : ℝ) : ℝ := (1 / 2 + (r - 1 / 4) * 2) * B
  let u : Param → Fin 7 → EuclideanSpace ℝ (Fin 2) := fun θ k ↦
    match θ with
    | none => 0
    | some (z, r) =>
        if z.ofLp 0 ∈ Set.Ioo (-(1 / 2 : ℝ)) (3 / 2) then
          if k = errIdx z then WithLp.toLp 2 ![cz z, cr r] else 0
        else 0
  let fTarget : Param → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun θ x ↦
    match θ with
    | none => 0
    | some (z, r) => r ^ (1 : ℝ) • g (r⁻¹ • (x - z))
  let θAlt : EuclideanSpace ℝ (Fin 1) → ℝ → Param := fun z r ↦ some (z, r)
  have hu_bound : ∀ r ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), ∀ z k,
      ‖u (θAlt z r) k - u none k‖ ≤ Real.sqrt (2 * B ^ 2) := fun r hr z k ↦ by
    dsimp [u, θAlt]; simp only [sub_zero]
    split_ifs with hz hkeq
    · have hcz : |cz z| ≤ B := by
        dsimp [cz]; rw [abs_mul, abs_of_pos hB_pos]
        refine mul_le_of_le_one_left hB_pos.le ?_
        rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      have hcr : |cr r| ≤ B := by
        dsimp [cr]; rw [abs_mul, abs_of_pos hB_pos]
        refine mul_le_of_le_one_left hB_pos.le ?_
        rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
      have hsq : ‖WithLp.toLp 2 ![cz z, cr r]‖ ^ 2 ≤ 2 * B ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have hcz' := abs_le.mp hcz
        have hcr' := abs_le.mp hcr
        nlinarith
      exact Real.le_sqrt_of_sq_le hsq
    · rw [norm_zero]; exact Real.sqrt_nonneg _
    · rw [norm_zero]; exact Real.sqrt_nonneg _
  have hPack : HasInnerBallPacking X (1 / 4) (1 / 4) (1 / 2) := by
    simpa only [pow_one] using
      hasInnerBallPacking_unitCube 1
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
  refine ⟨X, Θ, q, u, fTarget, g, none, θAlt, hNoise, hg_cont, hg_supp,
    by rw [hsup_g]; norm_num, Or.inl rfl, fun _ _ ↦ rfl, by norm_num, by norm_num,
    fun r hr z ↦ Or.inr ⟨z, r, rfl, hr⟩, fun _ _ _ _ _ ↦ by simp [fTarget, θAlt], ?_, ?_, ?_,
    hPack, ?_, ?_, ?_, ?_⟩
  · intro r hr z k hk
    refine ⟨rfl, ?_⟩
    dsimp [u, θAlt]
    split_ifs with hz hkeq
    · exfalso; exact hk (hkeq ▸ errQLoc_mem_ball_of_mem_Ioo hz hr.1)
    · rfl
    · rfl
  · intro r hr
    have hpsi : psiMax u none θAlt r ≤ ENNReal.ofReal (Real.sqrt (2 * B ^ 2)) := by
      rw [psiMax_def]
      exact iSup₂_le fun z k ↦
        ofReal_norm (u (θAlt z r) k - u none k) ▸ ENNReal.ofReal_le_ofReal (hu_bound r hr z k)
    have hchi : chiCount q none r ≤ 7 := by
      rw [chiCount_def]
      exact iSup_le fun z ↦ Nat.cast_le.mpr
        ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 7))
    have hprod : ENNReal.ofReal (Real.sqrt (2 * B ^ 2)) ^ 2 * (7 : ℝ≥0∞) ≤
        ENNReal.ofReal (a_n * r ^ (1 : ℝ)) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        show (7 : ℝ≥0∞) = ENNReal.ofReal 7 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hB_sq, Real.rpow_one]
      nlinarith [hr.1, ha_pos]
    exact (mul_le_mul' (pow_le_pow_left' hpsi 2) hchi).trans hprod
  · intro r hr
    have hpsi : psiMaxOn X u none θAlt r ≤ ENNReal.ofReal (Real.sqrt (2 * B ^ 2)) :=
      psiMaxOn_le_of_forall fun z _ k ↦ hu_bound r hr z k
    have hchi : chiCountOn X q none r ≤ 7 := by
      refine (chiCountOn_le_chiCount X q none r).trans ?_
      rw [chiCount_def]
      exact iSup_le fun z ↦ Nat.cast_le.mpr
        ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 7))
    have hprod : ENNReal.ofReal (Real.sqrt (2 * B ^ 2)) ^ 2 * (7 : ℝ≥0∞) ≤
        ENNReal.ofReal (a_n * r ^ (1 : ℝ)) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        show (7 : ℝ≥0∞) = ENNReal.ofReal 7 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hB_sq, Real.rpow_one]
      nlinarith [hr.1, ha_pos]
    exact (mul_le_mul' (pow_le_pow_left' hpsi 2) hchi).trans hprod
  · have ha_ge2 : (2 : ℝ) ≤ a_n := by
      linarith [Real.add_one_le_exp (12000000 : ℝ)]
    have ha_ge_big : (144000000 : ℝ) ≤ a_n := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 12000000) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
      norm_num at hsum; linarith
    have hratio_le1 :
        ((12 * (1 : ℝ) * Cnoise) / ((1 : ℝ) * (1 / 4 : ℝ) ^ ((1 : ℝ) / 1))) ≤ 1 := by
      have heq : ((12 * (1 : ℝ) * Cnoise) / ((1 : ℝ) * (1 / 4 : ℝ) ^ ((1 : ℝ) / 1))) =
          144000000 / a_n := by
        rw [div_one, Real.rpow_one]
        dsimp [Cnoise]; ring
      rw [heq, div_le_one ha_pos]
      exact ha_ge_big
    refine max_le ha_ge2 ((pow_le_one₀ (by positivity) hratio_le1).trans ?_)
    linarith
  · rw [hlog_eq, Real.rpow_neg_one]
    have heq : (12 * (1 : ℝ) * Cnoise / 1) * a_n * (12000000 : ℝ)⁻¹ = 3 := by
      dsimp [Cnoise]; field_simp [ha_pos.ne']; norm_num
    rw [heq]; norm_num
  · rw [hlog_eq, Real.rpow_neg_one]
    have heq : (12 * (1 : ℝ) * Cnoise / 1) * a_n * (12000000 : ℝ)⁻¹ = 3 := by
      dsimp [Cnoise]; field_simp [ha_pos.ne']; norm_num
    rw [heq]; norm_num
  · rw [hsup_g, hlog_eq]
    have hthresh_eq :
        (1 / 2 : ℝ) * 1 * ((12 * 1 * Cnoise / 1) * a_n * 12000000⁻¹) ^ (-(1 / 1 : ℝ)) =
          1 / 6 := by
      have heq : (12 * (1 : ℝ) * Cnoise / 1) * a_n * (12000000 : ℝ)⁻¹ = 3 := by
        dsimp [Cnoise]; field_simp [ha_pos.ne']; norm_num
      rw [heq, show -(1 / 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
    rw [hthresh_eq]
    let fHat₀ : (Fin 7 → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y x ↦
      let S := Finset.univ.filter fun k : Fin 7 ↦ B / 4 ≤ |(y k).ofLp 0|
      if hS : S.Nonempty then
        let k := S.min' hS
        let zHat : EuclideanSpace ℝ (Fin 1) := (4 * ((y k).ofLp 0 / B - 1 / 2) - 1 / 2) • basisVec 0
        let rHat : ℝ := max (1 / 4) (min (1 / 2) (1 / 4 + ((y k).ofLp 1 / B - 1 / 2) / 2))
        rHat ^ (1 : ℝ) • g (rHat⁻¹ • (x - zHat))
      else 0
    have htail_le : ∀ θ : Θ, (obsLaw (u θ.1) P).real
        {y | ENNReal.ofReal (1 / 6 : ℝ) ≤ supLoss X (fHat₀ y) (fTarget θ.1)} ≤
          1016064 / 6000000 := by
      intro ⟨θ, hθ⟩
      let E : Set (Fin 7 → EuclideanSpace ℝ (Fin 2)) :=
        {y | ∃ (k : Fin 7) (j : Fin 2), B / 36 ≤ |(y k - u θ k).ofLp j|}
      have hsub : {y | ENNReal.ofReal (1 / 6 : ℝ) ≤ supLoss X (fHat₀ y) (fTarget θ)} ⊆ E := by
        intro y hy; by_contra hyE
        have hgood : ∀ (k : Fin 7) (j : Fin 2), |(y k - u θ k).ofLp j| < B / 36 := by
          intro k j; by_contra hge; apply hyE; exact ⟨k, j, not_lt.mp hge⟩
        have hloss_lt : supLoss X (fHat₀ y) (fTarget θ) < ENNReal.ofReal (1 / 6 : ℝ) := by
          have hzero_case : (∀ k : Fin 7, u θ k = 0) →
              (∀ x ∈ X, fTarget θ x = 0) →
              supLoss X (fHat₀ y) (fTarget θ) < ENNReal.ofReal (1 / 6 : ℝ) := fun hu0 hf0 ↦ by
            have hS_emp : (Finset.univ.filter fun k : Fin 7 ↦ B / 4 ≤ |(y k).ofLp 0|) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro k _
              have h1 := hgood k 0
              rw [hu0 k, sub_zero] at h1
              exact not_le.mpr (h1.trans (by linarith [hB_pos]))
            have hfHat_zero : fHat₀ y = 0 := by dsimp [fHat₀]; rw [hS_emp]; simp; rfl
            have hsup0 : supLoss X (fHat₀ y) (fTarget θ) = 0 := by
              rw [hfHat_zero, supLoss_def]
              exact le_antisymm (iSup₂_le fun x hx ↦ by simp [hf0 x hx]) bot_le
            rw [hsup0]; exact ENNReal.ofReal_pos.mpr (by norm_num)
          rcases hθ with rfl | ⟨z, r, rfl, hr⟩
          · exact hzero_case (fun _ ↦ rfl) (fun _ _ ↦ rfl)
          · by_cases hz : z.ofLp 0 ∈ Set.Ioo (-(1 / 2 : ℝ)) (3 / 2)
            · have hS_eq :
                  (Finset.univ.filter fun k : Fin 7 ↦ B / 4 ≤ |(y k).ofLp 0|) = {errIdx z} := by
                rw [Finset.eq_singleton_iff_unique_mem]; constructor
                · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                  have hu_k0 : (u (some (z, r)) (errIdx z)).ofLp 0 = cz z := by
                    dsimp [u]; rw [ite_eq_left hz, ite_eq_left rfl]; simp
                  have hgd : |(y (errIdx z)).ofLp 0 - cz z| < B / 36 := by
                    simpa [hu_k0] using hgood (errIdx z) 0
                  have hcz_ge : B / 2 ≤ cz z := by
                    dsimp [cz]
                    have : 1 / 2 ≤ 1 / 2 + (z.ofLp 0 + 1 / 2) / 4 := by linarith [hz.1]
                    nlinarith
                  have hy_ge : B / 4 ≤ (y (errIdx z)).ofLp 0 := by
                    linarith [(abs_lt.mp hgd).1]
                  exact hy_ge.trans (le_abs_self _)
                · intro k hk
                  rw [Finset.mem_filter] at hk
                  by_contra hne
                  have hu_k : u (some (z, r)) k = 0 := by
                    dsimp [u]; rw [ite_eq_left hz, ite_eq_right hne]
                  have hgd : |(y k).ofLp 0| < B / 36 := by
                    simpa [hu_k] using hgood k 0
                  linarith [hk.2]
              have hS_ne : (Finset.univ.filter fun k : Fin 7 ↦ B / 4 ≤ |(y k).ofLp 0|).Nonempty :=
                ⟨errIdx z, hS_eq ▸ Finset.mem_singleton_self _⟩
              have hkmin : (Finset.univ.filter fun k : Fin 7 ↦
                  B / 4 ≤ |(y k).ofLp 0|).min' hS_ne = errIdx z := by
                have hm : (Finset.univ.filter fun k : Fin 7 ↦
                    B / 4 ≤ |(y k).ofLp 0|).min' hS_ne ∈ ({errIdx z} : Finset (Fin 7)) :=
                  hS_eq ▸ Finset.min'_mem _ hS_ne
                exact Finset.mem_singleton.mp hm
              let k0 := (Finset.univ.filter fun k : Fin 7 ↦ B / 4 ≤ |(y k).ofLp 0|).min' hS_ne
              let zHat : EuclideanSpace ℝ (Fin 1) :=
                (4 * ((y k0).ofLp 0 / B - 1 / 2) - 1 / 2) • basisVec 0
              let rHat : ℝ :=
                max (1 / 4) (min (1 / 2) (1 / 4 + ((y k0).ofLp 1 / B - 1 / 2) / 2))
              have hrHat_pos : 0 < rHat := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
              have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
              have hu_k0_0 : (u (some (z, r)) (errIdx z)).ofLp 0 = cz z := by
                dsimp [u]; rw [ite_eq_left hz, ite_eq_left rfl]; simp
              have hu_k0_1 : (u (some (z, r)) (errIdx z)).ofLp 1 = cr r := by
                dsimp [u]; rw [ite_eq_left hz, ite_eq_left rfl]; simp
              have hz_err : ‖zHat - z‖ < 4 * (B / 36) / B := by
                have hdiff : (zHat - z).ofLp 0 =
                    4 * ((y (errIdx z) - u (some (z, r)) (errIdx z)).ofLp 0) / B := by
                  have hk_eq : k0 = errIdx z := hkmin
                  have hzHat0 : zHat.ofLp 0 = 4 * ((y (errIdx z)).ofLp 0 / B - 1 / 2) - 1 / 2 := by
                    dsimp [zHat]; rw [hk_eq]; simp
                  rw [WithLp.ofLp_sub, Pi.sub_apply, hzHat0]
                  dsimp [cz] at hu_k0_0 ⊢
                  rw [hu_k0_0]
                  field_simp [hB_pos.ne']; ring
                have hnorm : ‖zHat - z‖ = |(zHat - z).ofLp 0| := by
                  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
                  simp [Real.sqrt_sq_eq_abs]
                rw [hnorm, hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                  abs_of_pos hB_pos]
                exact div_lt_div_of_pos_right
                  (mul_lt_mul_of_pos_left (hgood (errIdx z) 0) (by norm_num)) hB_pos
              have hr_err : |rHat - r| ≤ (1 / 2) * (B / 36) / B := by
                let rRaw : ℝ := 1 / 4 + ((y (errIdx z)).ofLp 1 / B - 1 / 2) / 2
                have hrHat_eq : rHat = max (1 / 4) (min (1 / 2) rRaw) := by
                  dsimp [rHat, rRaw, k0]; rw [hkmin]
                have hclamp : ∀ t : ℝ, |max (1 / 4) (min (1 / 2) t) - r| ≤ |t - r| := fun t ↦ by
                  rcases le_total t (1 / 4 : ℝ) with h1 | h1
                  · rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1,
                      abs_of_nonpos (sub_nonpos.mpr hr.1)]
                    exact (by linarith : -(1 / 4 - r) ≤ -(t - r)).trans (neg_le_abs _)
                  · rcases le_total (1 / 2 : ℝ) t with h2 | h2
                    · rw [min_eq_left h2, max_eq_right (by norm_num),
                        abs_of_nonneg (sub_nonneg.mpr hr.2)]
                      exact (by linarith : 1 / 2 - r ≤ t - r).trans (le_abs_self _)
                    · rw [min_eq_right h2, max_eq_right h1]
                have hr_diff : rRaw - r =
                    (1 / 2) * ((y (errIdx z) - u (some (z, r)) (errIdx z)).ofLp 1) / B := by
                  dsimp [rRaw]; rw [hu_k0_1]
                  dsimp [cr]; field_simp [hB_pos.ne']; ring
                rw [hrHat_eq]
                refine (hclamp rRaw).trans ?_
                rw [hr_diff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                  abs_of_pos hB_pos]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hgood (errIdx z) 1).le (by norm_num)) hB_pos.le
              have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
                  ‖fHat₀ y x - fTarget (some (z, r)) x‖ ≤ 9 / 72 := fun x ↦ by
                have hfHat_eq : fHat₀ y x = rHat ^ (1 : ℝ) • g (rHat⁻¹ • (x - zHat)) := by
                  dsimp [fHat₀]; split_ifs with hS'
                  · rfl
                  · exact absurd hS_ne hS'
                rw [hfHat_eq]
                dsimp [fTarget]
                rw [Real.rpow_one, Real.rpow_one]
                have hsc := scaled_cone_sub_le rfl hrHat_pos hr_pos zHat z x
                have h4 : 4 * (B / 36) / B = 4 / 36 := by field_simp [hB_pos.ne']
                have h12 : (1 / 2 : ℝ) * (B / 36) / B = 1 / 72 := by
                  field_simp [hB_pos.ne']; norm_num
                linarith
              have hsup_le : supLoss X (fHat₀ y) (fTarget (some (z, r))) ≤
                  ENNReal.ofReal (9 / 72 : ℝ) := by
                rw [supLoss_def]
                refine iSup₂_le fun x _ ↦ ?_
                rw [edist_dist, dist_eq_norm]
                exact ENNReal.ofReal_le_ofReal (hpt x)
              exact hsup_le.trans_lt
                ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
            · refine hzero_case (fun k ↦ by dsimp [u]; rw [ite_eq_right hz]) fun x hx ↦ ?_
              have hx0 := (mem_unitCube_iff.mp hx) 0
              dsimp [fTarget]; rw [Real.rpow_one]
              have hdist : r ≤ ‖x - z‖ := by
                have hcoord : 1 / 2 ≤ |x.ofLp 0 - z.ofLp 0| := by
                  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hz
                  rcases hz with hz_le | hz_ge
                  · exact (by linarith [hx0.1] : 1 / 2 ≤ x.ofLp 0 - z.ofLp 0).trans (le_abs_self _)
                  · exact (by linarith [hx0.2] : 1 / 2 ≤ -(x.ofLp 0 - z.ofLp 0)).trans
                      (neg_le_abs _)
                have hnorm : ‖x - z‖ = |x.ofLp 0 - z.ofLp 0| := by
                  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
                rw [hnorm]; exact hr.2.trans hcoord
              have hout : r⁻¹ • (x - z) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
                have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
                rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
                  abs_of_pos (inv_pos.mpr hr_pos), not_lt]
                exact (one_le_inv_mul₀ hr_pos).mpr hdist
              have hg0 : g (r⁻¹ • (x - z)) = 0 := by
                by_contra hne; exact hout (hg_supp (Function.mem_support.mpr hne))
              rw [hg0, smul_zero]
        exact (not_le_of_gt hloss_lt) hy
      have hE_le : (obsLaw (u θ) P) E ≤ ENNReal.ofReal (1016064 / 6000000) := by
        have hE_eq : E = ⋃ (k : Fin 7), ⋃ (j : Fin 2),
            {y : Fin 7 → EuclideanSpace ℝ (Fin 2) | B / 36 ≤ |(y k - u θ k).ofLp j|} := by
          ext y; simp [E]
        rw [hE_eq]
        refine (measure_iUnion_le _).trans ?_
        have hterm : ∀ k : Fin 7, (obsLaw (u θ) P) (⋃ j : Fin 2,
            {y : Fin 7 → EuclideanSpace ℝ (Fin 2) | B / 36 ≤ |(y k - u θ k).ofLp j|}) ≤
            ENNReal.ofReal (2 * (72576 / 6000000)) := fun k ↦ by
          refine (measure_iUnion_le _).trans ?_
          have hcoord : ∀ j : Fin 2, (obsLaw (u θ) P)
              {y : Fin 7 → EuclideanSpace ℝ (Fin 2) | B / 36 ≤ |(y k - u θ k).ofLp j|} ≤
              ENNReal.ofReal (72576 / 6000000) := fun j ↦ by
            have hev : {y : Fin 7 → EuclideanSpace ℝ (Fin 2) | B / 36 ≤ |(y k - u θ k).ofLp j|} =
                (fun y : Fin 7 → EuclideanSpace ℝ (Fin 2) ↦ y k) ⁻¹'
                  {w : EuclideanSpace ℝ (Fin 2) | B / 36 ≤ |(w - u θ k).ofLp j|} := rfl
            have hmeas : MeasurableSet
                {w : EuclideanSpace ℝ (Fin 2) | B / 36 ≤ |(w - u θ k).ofLp j|} :=
              isClosed_Ici.measurableSet.preimage
                ((continuous_abs.comp ((PiLp.continuous_apply 2 _ j).comp
                  (continuous_id.sub continuous_const))).measurable)
            rw [hev, obsLaw_def, (measurePreserving_eval (fun i ↦ shiftMeasure (u θ i) P) k
              ).measure_preimage hmeas.nullMeasurableSet, shiftMeasure_def,
              Measure.map_apply (measurable_const_add _) hmeas]
            have hshift : (fun x : EuclideanSpace ℝ (Fin 2) ↦ u θ k + x) ⁻¹'
                {w : EuclideanSpace ℝ (Fin 2) | B / 36 ≤ |(w - u θ k).ofLp j|} =
                {w : EuclideanSpace ℝ (Fin 2) | B / 36 ≤ |w.ofLp j|} := by
              ext w; simp [add_sub_cancel_left]
            rw [hshift]
            refine (gaussian_coord_tail_le hv_pos j (by positivity)).trans
              (ENNReal.ofReal_le_ofReal ?_)
            have hcalc : v / (B / 36) ^ 2 = 72576 / 6000000 := by
              rw [hv_eq, div_pow, hB_sq]; field_simp [ha_pos.ne']; norm_num
            exact hcalc.le
          rw [tsum_fintype]
          calc ∑ j : Fin 2, (obsLaw (u θ) P)
                {y : Fin 7 → EuclideanSpace ℝ (Fin 2) | B / 36 ≤ |(y k - u θ k).ofLp j|}
              ≤ ∑ _j : Fin 2, ENNReal.ofReal (72576 / 6000000) :=
                Finset.sum_le_sum fun j _ ↦ hcoord j
            _ = ENNReal.ofReal (2 * (72576 / 6000000)) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, Nat.cast_two, ← ENNReal.ofReal_mul (by norm_num)]
        rw [tsum_fintype]
        refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, Nat.cast_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      exact (measureReal_mono hsub).trans ((measureReal_def _ _ ▸ ENNReal.toReal_mono
        ENNReal.ofReal_ne_top hE_le).trans_eq (ENNReal.toReal_ofReal (by norm_num)))
    have : Nonempty Θ := ⟨⟨none, Or.inl rfl⟩⟩
    have hbdd_inf : BddBelow (range fun fHat : (Fin 7 → EuclideanSpace ℝ (Fin 2)) →
        (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ↦
        ⨆ θ : Θ, (obsLaw (u θ.1) P).real
          {y | ENNReal.ofReal (1 / 6 : ℝ) ≤ supLoss X (fHat y) (fTarget θ.1)}) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
    exact lt_of_le_of_lt (ciInf_le_of_le hbdd_inf fHat₀ (ciSup_le htail_le)) (by norm_num)

end

end Papers.arxiv_2407_14993

end
