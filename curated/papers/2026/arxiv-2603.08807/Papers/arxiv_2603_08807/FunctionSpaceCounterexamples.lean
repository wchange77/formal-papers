module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Time warping with Hellinger
   elasticity", arXiv:2603.08807 (v1), https://arxiv.org/abs/2603.08807. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_08807.FunctionSpaceDistance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Function-Space Counterexamples for Lemma 5 and Proposition 6

Formalization of the two exact scope boundaries for Section 3 (`\label{distance}`, lines
166–196) of Yuly Billig, *Time warping with Hellinger elasticity* (`arXiv:2603.08807v1`), under
standard Lean axioms:
1. Lemma 5 failure on `C(unitInterval, ℝ)` for all three penalties $\theta, S, H$ (and any
   $D$ with $H \le D \le \theta$): right-composition by `nonicDiffeo` does not preserve
   $d_D(f, g)$.
2. Proposition 6 separation failure on $B([0, 1], \mathbb{R})$ (`BoundedFun01 ℝ`) for all
   three penalties $\theta, S, H$ (and any $D$ with $H \le D \le \theta$): `ratIndFun` and
   its Möbius warp by $\sqrt{2}$ are distinct yet have $d_D(f, g) = 0$.
-/

public section

namespace Papers.arxiv_2603_08807

open Set Filter Topology intervalIntegral

/-! ### Estimates on `quadDiffeo` and failure of Lemma 5 on `C(unitInterval, ℝ)` -/

private theorem hasDerivWithinAt_quad01 (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ => (s + s ^ 2) / 2) ((1 + 2 * t) / 2) (Icc 0 1) t := by
  have h1 := hasDerivWithinAt_id t (Icc 0 1)
  have h2 : HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * t) (Icc 0 1) t := by
    simpa using hasDerivWithinAt_pow 2 t (s := Icc 0 1)
  exact (h1.fun_add h2).div_const 2

private theorem deriv01_quadDiffeo {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Diff01.quadDiffeo.deriv01 t = (1 + 2 * t) / 2 := by
  rw [Diff01.deriv01_def]
  have heq : EqOn Diff01.quadDiffeo (fun s : ℝ => (s + s ^ 2) / 2) (Icc 0 1) :=
    fun s hs => Diff01.quadDiffeo_apply_of_mem hs
  rw [derivWithin_congr heq (heq ht)]
  exact (hasDerivWithinAt_quad01 t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Quantitative lower bound $C(\mathrm{quadDiffeo}, \mathrm{id}) \ge 47 / 48$. -/
theorem hellingerSim_quadDiffeo_one_ge : (47 / 48 : ℝ) ≤ hellingerSim Diff01.quadDiffeo 1 := by
  let p : ℝ → ℝ := fun t => 1 + (t - 1 / 2) / 2 - (t - 1 / 2) ^ 2 / 4
  let F : ℝ → ℝ := fun t => t + (t - 1 / 2) ^ 2 / 4 - (t - 1 / 2) ^ 3 / 12
  have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (p t) t := fun t _ => by
    have ht : HasDerivAt (fun s : ℝ => s - 1 / 2) 1 t :=
      (hasDerivAt_id t).sub_const (1 / 2)
    have h2 : HasDerivAt (fun s : ℝ => (s - 1 / 2) ^ 2 / 4) ((t - 1 / 2) / 2) t := by
      have hp := (ht.pow 2).div_const 4
      convert hp using 1; ring
    have h3 : HasDerivAt (fun s : ℝ => (s - 1 / 2) ^ 3 / 12) ((t - 1 / 2) ^ 2 / 4) t := by
      have hp := (ht.pow 3).div_const 12
      convert hp using 1; ring
    exact ((hasDerivAt_id t).fun_add h2).fun_sub h3
  have hp_cont : Continuous p := by fun_prop
  have hint_p : (∫ t in (0 : ℝ)..1, p t) = 47 / 48 := by
    rw [integral_eq_sub_of_hasDerivAt hF_deriv
      (hp_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)]
    norm_num [F]
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, p t ≤ Real.sqrt (Diff01.quadDiffeo.deriv01 t) := by
    intro t ht; rw [deriv01_quadDiffeo ht]
    have hp_nn : 0 ≤ p t := by
      dsimp [p]; nlinarith [sq_nonneg (t - 1 / 2), ht.1, ht.2]
    rw [← Real.sqrt_sq hp_nn]
    apply Real.sqrt_le_sqrt
    have hdiff : (1 + 2 * t) / 2 - p t ^ 2 =
        (t - 1 / 2) ^ 2 * ((2 + 2 * (t - 1 / 2)) +
          (2 + 2 * (t - 1 / 2) - (t - 1 / 2) ^ 2)) / 16 := by
      dsimp [p]; ring
    have hu1 : -1 / 2 ≤ t - 1 / 2 := by linarith [ht.1]
    have hu2 : t - 1 / 2 ≤ 1 / 2 := by linarith [ht.2]
    have hf1 : 0 ≤ 2 + 2 * (t - 1 / 2) := by linarith
    have hf2 : 0 ≤ 2 + 2 * (t - 1 / 2) - (t - 1 / 2) ^ 2 := by nlinarith
    linarith [div_nonneg (mul_nonneg (sq_nonneg (t - 1 / 2)) (add_nonneg hf1 hf2))
      (by norm_num : (0 : ℝ) ≤ 16)]
  have h1 : EqOn (fun t => Real.sqrt (Diff01.quadDiffeo.deriv01 t) *
        Real.sqrt ((1 : Diff01).deriv01 t))
      (fun t => Real.sqrt (Diff01.quadDiffeo.deriv01 t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; intro t ht; dsimp
    rw [Diff01.deriv01_one ht, Real.sqrt_one, mul_one]
  have hcont_q : ContinuousOn (fun t => Real.sqrt (Diff01.quadDiffeo.deriv01 t)) (Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn Diff01.quadDiffeo.continuousOn_deriv01
  have hint_q : IntervalIntegrable (fun t => Real.sqrt (Diff01.quadDiffeo.deriv01 t))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le zero_le_one]
  rw [hellingerSim_def, integral_congr h1, ← hint_p]
  exact integral_mono_on zero_le_one (hp_cont.intervalIntegrable 0 1) hint_q hle

/-- Quantitative upper bound $\theta(\mathrm{quadDiffeo}, \mathrm{id}) < 1 / 4$. -/
theorem hellingerAngle_quadDiffeo_one_lt : hellingerAngle Diff01.quadDiffeo 1 < 1 / 4 := by
  have hbd := Real.sin_bound (x := (1 / 8 : ℝ)) (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at hbd
  have hsin_ge : (1 / 9 : ℝ) ≤ Real.sin (1 / 8) := by
    linarith [(abs_le.mp hbd).1]
  have hsin_sq : (1 / 9 : ℝ) ^ 2 ≤ Real.sin (1 / 8) ^ 2 := by nlinarith
  have hcos_eq : Real.cos (1 / 4 : ℝ) = 1 - 2 * Real.sin (1 / 8) ^ 2 := by
    rw [show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (1 / 8 : ℝ)]
  have hcos_lt : Real.cos (1 / 4 : ℝ) < hellingerSim Diff01.quadDiffeo 1 := by
    linarith [hellingerSim_quadDiffeo_one_ge]
  have hlt := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos_lt
    (hellingerSim_le_one Diff01.quadDiffeo 1)
  have harc : Real.arccos (Real.cos (1 / 4 : ℝ)) = 1 / 4 :=
    Real.arccos_cos (by norm_num) (by linarith [Real.two_le_pi])
  rwa [← hellingerAngle_def, harc] at hlt

private theorem hasDerivWithinAt_nonic (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ => (99 * (((2 * s - 1) ^ 9 + 1) / 2) + s) / 100)
      ((891 * (2 * t - 1) ^ 8 + 1) / 100) (Icc 0 1) t := by
  have hlin : HasDerivWithinAt (fun s : ℝ => 2 * s - 1) 2 (Icc 0 1) t := by
    simpa using ((hasDerivWithinAt_id t (Icc 0 1)).const_mul 2).sub_const 1
  have hpow : HasDerivWithinAt (fun s : ℝ => (2 * s - 1) ^ 9)
      (9 * (2 * t - 1) ^ 8 * 2) (Icc 0 1) t :=
    hlin.fun_pow 9
  have hmid : HasDerivWithinAt (fun s : ℝ => ((2 * s - 1) ^ 9 + 1) / 2)
      (9 * (2 * t - 1) ^ 8) (Icc 0 1) t := by
    convert (hpow.add_const 1).div_const 2 using 1; ring
  have hid : HasDerivWithinAt (fun s : ℝ => s) 1 (Icc 0 1) t := hasDerivWithinAt_id t (Icc 0 1)
  have hall : HasDerivWithinAt (fun s : ℝ => (99 * (((2 * s - 1) ^ 9 + 1) / 2) + s) / 100)
      ((99 * (9 * (2 * t - 1) ^ 8) + 1) / 100) (Icc 0 1) t :=
    ((hmid.const_mul 99).fun_add hid).div_const 100
  exact hall.congr_deriv (by ring)

/-- The degree-$9$ orientation-preserving $C^1$ diffeomorphism
$\gamma(t) = \frac{99}{100}\frac{(2t - 1)^9 + 1}{2} + \frac{1}{100}t$ on $[0, 1]$, which
is flat near $t = 1/2$ and breaks right-composition invariance of $d_D$. -/
noncomputable def nonicDiffeo : Diff01 :=
  Diff01.ofC1On (fun t => (99 * (((2 * t - 1) ^ 9 + 1) / 2) + t) / 100)
    (by norm_num) (by norm_num)
    (by
      rw [Diff01.contDiffOn_one_Icc_iff]
      refine ⟨fun t _ => (hasDerivWithinAt_nonic t).differentiableWithinAt, ?_⟩
      have hcongr : EqOn (derivWithin (fun s : ℝ =>
          (99 * (((2 * s - 1) ^ 9 + 1) / 2) + s) / 100) (Icc 0 1))
          (fun t => (891 * (2 * t - 1) ^ 8 + 1) / 100) (Icc 0 1) :=
        fun t ht => (hasDerivWithinAt_nonic t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [continuousOn_congr hcongr]; fun_prop)
    (fun t ht => by
      rw [(hasDerivWithinAt_nonic t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      have h8 : 0 ≤ (2 * t - 1) ^ 8 := by
        rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul]; exact sq_nonneg _
      linarith)

/-- Evaluation of `nonicDiffeo` on $[0, 1]$. -/
@[simp] theorem nonicDiffeo_apply_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nonicDiffeo t = (99 * (((2 * t - 1) ^ 9 + 1) / 2) + t) / 100 :=
  Diff01.ofC1On_apply_of_mem _ _ _ _ _ ht

private theorem nonic_gap :
    (1 / 16 : ℝ) < nonicDiffeo (1 / 8) - Diff01.quadDiffeo (nonicDiffeo (3 / 4)) := by
  have h18 : nonicDiffeo (1 / 8) =
      (99 * (((2 * (1 / 8 : ℝ) - 1) ^ 9 + 1) / 2) + 1 / 8) / 100 :=
    nonicDiffeo_apply_of_mem ⟨by norm_num, by norm_num⟩
  have h34 : nonicDiffeo (3 / 4) =
      (99 * (((2 * (3 / 4 : ℝ) - 1) ^ 9 + 1) / 2) + 3 / 4) / 100 :=
    nonicDiffeo_apply_of_mem ⟨by norm_num, by norm_num⟩
  have hq : Diff01.quadDiffeo (nonicDiffeo (3 / 4)) =
      (nonicDiffeo (3 / 4) + nonicDiffeo (3 / 4) ^ 2) / 2 :=
    Diff01.quadDiffeo_apply_of_mem (nonicDiffeo.mapsTo_Icc ⟨by norm_num, by norm_num⟩)
  rw [hq, h18, h34]; norm_num

/-- Counterexample to Lemma 5 on `C(unitInterval, ℝ)` for any penalty $D$ satisfying
$H \le D \le \theta$: right-composition by `nonicDiffeo` changes $d_D(f, g)$. -/
theorem exists_contMap_hellingerFunDist_compDiffeo_ne (D : RightInvariantDiffeoMetric)
    (hH : ∀ α β, hellingerDist α β ≤ D α β) (hθ : ∀ α β, D α β ≤ hellingerAngle α β) :
    ∃ (f g : C(unitInterval, ℝ)) (γ : Diff01),
      hellingerFunDist D (contMapToBoundedFun01 (compDiffeoC f γ))
          (contMapToBoundedFun01 (compDiffeoC g γ)) ≠
        hellingerFunDist D (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) := by
  let f : C(unitInterval, ℝ) := ofContinuousOnC (fun t => 10 * t) (by fun_prop)
  let g : C(unitInterval, ℝ) := compDiffeoC f Diff01.quadDiffeo
  refine ⟨f, g, nonicDiffeo, ne_of_gt ?_⟩
  have h_upper : hellingerFunDist D (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) <
      1 / 4 := by
    have hle := hellingerFunDist_le_add_supDist01 D (contMapToBoundedFun01 f)
      (contMapToBoundedFun01 g) Diff01.quadDiffeo
    have hg_eq : (contMapToBoundedFun01 g : ℝ → ℝ) =
        (contMapToBoundedFun01 f : ℝ → ℝ) ∘ Diff01.quadDiffeo := by
      dsimp [g]; rw [contMapToBoundedFun01_compDiffeoC, BoundedFun01.coe_compDiffeo]
    rw [hg_eq, supDist01_self, add_zero] at hle
    exact lt_of_le_of_lt hle (lt_of_le_of_lt (hθ _ _) hellingerAngle_quadDiffeo_one_lt)
  have h_lower : (1 / 3 : ℝ) ≤
      hellingerFunDist D (contMapToBoundedFun01 (compDiffeoC f nonicDiffeo))
        (contMapToBoundedFun01 (compDiffeoC g nonicDiffeo)) := by
    rw [hellingerFunDist_eq_inf_one]; apply le_csInf (range_nonempty _); rintro _ ⟨α, rfl⟩; dsimp
    have h34 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases le_or_gt (α (3 / 4)) (1 / 8) with hα_le | hα_gt
    · have hcs := hellingerSim_one_le_sqrt_add_sqrt α h34
      have hα_nn : 0 ≤ α (3 / 4) := (α.mapsTo_Icc h34).1
      have hsq1 : Real.sqrt ((3 / 4) * α (3 / 4)) ≤ 1 / 3 := by
        calc Real.sqrt ((3 / 4) * α (3 / 4))
            ≤ Real.sqrt (1 / 9) := Real.sqrt_le_sqrt (by linarith)
          _ = 1 / 3 := by
            rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsq2 : Real.sqrt ((1 - 3 / 4) * (1 - α (3 / 4))) ≤ 1 / 2 := by
        calc Real.sqrt ((1 - 3 / 4) * (1 - α (3 / 4)))
            ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (by linarith)
          _ = 1 / 2 := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsim : hellingerSim α 1 ≤ 5 / 6 := by linarith
      have hH_ge : (1 / 3 : ℝ) ≤ hellingerDist α 1 := by
        rw [hellingerDist_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith [hH α 1, supDist01_nonneg
        (contMapToBoundedFun01 (compDiffeoC f nonicDiffeo) ∘ α)
        (contMapToBoundedFun01 (compDiffeoC g nonicDiffeo))]
    · have hmono := nonicDiffeo.strictMono hα_gt
      have hf_eval : (contMapToBoundedFun01 (compDiffeoC f nonicDiffeo) ∘ α) (3 / 4) =
          10 * nonicDiffeo (α (3 / 4)) := by
        rw [Function.comp_apply, contMapToBoundedFun01_apply_of_mem _ (α.mapsTo_Icc h34),
          compDiffeoC_apply, ofContinuousOnC_apply, coe_toHomeomorphI]
      have hg_eval : contMapToBoundedFun01 (compDiffeoC g nonicDiffeo) (3 / 4) =
          10 * Diff01.quadDiffeo (nonicDiffeo (3 / 4)) := by
        rw [contMapToBoundedFun01_apply_of_mem _ h34, compDiffeoC_apply]
        dsimp [g]
        rw [compDiffeoC_apply, ofContinuousOnC_apply, coe_toHomeomorphI, coe_toHomeomorphI]
      have hdist : (1 / 3 : ℝ) ≤
          dist ((contMapToBoundedFun01 (compDiffeoC f nonicDiffeo) ∘ α) (3 / 4))
            (contMapToBoundedFun01 (compDiffeoC g nonicDiffeo) (3 / 4)) := by
        rw [hf_eval, hg_eval, Real.dist_eq, abs_of_pos (by linarith [nonic_gap])]
        linarith [nonic_gap]
      have hle_sup := dist_le_supDist01
        ((contMapToBoundedFun01 (compDiffeoC f nonicDiffeo)).isBounded_image_comp_diffeo α)
        (contMapToBoundedFun01 (compDiffeoC g nonicDiffeo)).isBounded_image_Icc h34
      linarith [D.nonneg α 1]
  linarith

/-- Specialization of the Lemma 5 counterexample on `C(unitInterval, ℝ)` to $d_\theta$. -/
theorem exists_contMap_hellingerAngleFunDist_compDiffeo_ne :
    ∃ (f g : C(unitInterval, ℝ)) (γ : Diff01),
      hellingerAngleFunDist (contMapToBoundedFun01 (compDiffeoC f γ))
          (contMapToBoundedFun01 (compDiffeoC g γ)) ≠
        hellingerAngleFunDist (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) := by
  simpa only [← hellingerAngleFunDist_def] using
    exists_contMap_hellingerFunDist_compDiffeo_ne hellingerAngleDiffeoMetric
      (fun α β => by
        rw [hellingerAngleDiffeoMetric_apply]; exact hellingerDist_le_hellingerAngle α β)
      (fun α β => by rw [hellingerAngleDiffeoMetric_apply])

/-- Specialization of the Lemma 5 counterexample on `C(unitInterval, ℝ)` to $d_S$. -/
theorem exists_contMap_hellingerSinFunDist_compDiffeo_ne :
    ∃ (f g : C(unitInterval, ℝ)) (γ : Diff01),
      hellingerSinFunDist (contMapToBoundedFun01 (compDiffeoC f γ))
          (contMapToBoundedFun01 (compDiffeoC g γ)) ≠
        hellingerSinFunDist (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) := by
  simpa only [← hellingerSinFunDist_def] using
    exists_contMap_hellingerFunDist_compDiffeo_ne hellingerSinDiffeoMetric
      (fun α β => by rw [hellingerSinDiffeoMetric_apply]; exact hellingerDist_le_hellingerSin α β)
      (fun α β => by rw [hellingerSinDiffeoMetric_apply]; exact hellingerSin_le_hellingerAngle α β)

/-- Specialization of the Lemma 5 counterexample on `C(unitInterval, ℝ)` to $d_H$. -/
theorem exists_contMap_hellingerDistFunDist_compDiffeo_ne :
    ∃ (f g : C(unitInterval, ℝ)) (γ : Diff01),
      hellingerDistFunDist (contMapToBoundedFun01 (compDiffeoC f γ))
          (contMapToBoundedFun01 (compDiffeoC g γ)) ≠
        hellingerDistFunDist (contMapToBoundedFun01 f) (contMapToBoundedFun01 g) := by
  simpa only [← hellingerDistFunDist_def] using
    exists_contMap_hellingerFunDist_compDiffeo_ne hellingerDistDiffeoMetric
      (fun α β => by rw [hellingerDistDiffeoMetric_apply])
      (fun α β => by
        rw [hellingerDistDiffeoMetric_apply]; exact hellingerDist_le_hellingerAngle α β)

/-! ### Counterexample to Proposition 6 separation on $B([0, 1], \mathbb{R})$ -/

/-- The Dirichlet indicator function $1_{\mathbb{Q}}$ on $[0, 1]$ as an element of
`BoundedFun01 ℝ`. -/
noncomputable def ratIndFun : BoundedFun01 ℝ :=
  BoundedFun01.ofBoundedOn (fun t => by classical exact if ∃ q : ℚ, (q : ℝ) = t then 1 else 0)
    (by
      have hfin : ({(0 : ℝ), 1} : Set ℝ).Finite := (Set.finite_singleton 1).insert 0
      refine hfin.isBounded.subset ?_
      rintro _ ⟨t, _, rfl⟩; dsimp; split_ifs <;> simp)

private theorem ratIndFun_apply_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ratIndFun t = by classical exact if ∃ q : ℚ, (q : ℝ) = t then 1 else 0 :=
  BoundedFun01.ofBoundedOn_apply_of_mem _ _ ht

private theorem moebius_denom_pos' {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 + (r - 1) * t := by
  have h : 1 + (r - 1) * t = (1 - t) + r * t := by ring
  rw [h]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hr ht0)

private theorem hasDerivWithinAt_moebius' {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ => r * s / (1 + (r - 1) * s))
      (r / (1 + (r - 1) * t) ^ 2) (Icc 0 1) t := by
  have hnum : HasDerivWithinAt (fun s : ℝ => r * s) r (Icc 0 1) t := by
    simpa using (hasDerivWithinAt_id t (Icc 0 1)).const_mul r
  have hden : HasDerivWithinAt (fun s : ℝ => 1 + (r - 1) * s) (r - 1) (Icc 0 1) t := by
    simpa using ((hasDerivWithinAt_id t (Icc 0 1)).const_mul (r - 1)).const_add 1
  exact (hnum.div hden (moebius_denom_pos' hr ht).ne').congr_deriv (by ring)

private theorem deriv01_moebiusDiffeo {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Diff01.moebiusDiffeo r hr).deriv01 t = r / (1 + (r - 1) * t) ^ 2 := by
  rw [Diff01.deriv01_def]
  have heq : EqOn (Diff01.moebiusDiffeo r hr)
      (fun s : ℝ => r * s / (1 + (r - 1) * s)) (Icc 0 1) :=
    fun s hs => Diff01.moebiusDiffeo_apply_of_mem r hr hs
  rw [derivWithin_congr heq (heq ht)]
  exact (hasDerivWithinAt_moebius' hr ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Quantitative lower bound $1 / \sqrt{r} \le C(\alpha_r, \mathrm{id})$ for Möbius
diffeomorphisms with $r \ge 1$. -/
theorem hellingerSim_moebiusDiffeo_one_ge {r : ℝ} (hr : 1 ≤ r) :
    1 / Real.sqrt r ≤ hellingerSim (Diff01.moebiusDiffeo r (lt_of_lt_of_le zero_lt_one hr)) 1 := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let α := Diff01.moebiusDiffeo r hr_pos
  have h1 : EqOn (fun t => Real.sqrt (α.deriv01 t) * Real.sqrt ((1 : Diff01).deriv01 t))
      (fun t => Real.sqrt (α.deriv01 t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; intro t ht; dsimp
    rw [Diff01.deriv01_one ht, Real.sqrt_one, mul_one]
  have hcont : ContinuousOn (fun t => Real.sqrt (α.deriv01 t)) (Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn α.continuousOn_deriv01
  have hint : IntervalIntegrable (fun t => Real.sqrt (α.deriv01 t)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le zero_le_one]
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, 1 / Real.sqrt r ≤ Real.sqrt (α.deriv01 t) := by
    intro t ht
    have hden_pos := moebius_denom_pos' hr_pos ht
    have hden_le : 1 + (r - 1) * t ≤ r := by nlinarith [ht.1, ht.2, hr]
    rw [deriv01_moebiusDiffeo hr_pos ht, Real.sqrt_div hr_pos.le,
      Real.sqrt_sq hden_pos.le]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hr_pos) hden_pos, one_mul,
      ← sq, Real.sq_sqrt hr_pos.le]
    exact hden_le
  have hconst : (∫ _ in (0 : ℝ)..1, 1 / Real.sqrt r) = 1 / Real.sqrt r := by simp
  rw [hellingerSim_def, integral_congr h1, ← hconst]
  exact integral_mono_on zero_le_one intervalIntegrable_const hint hle

private theorem moebius_rat_iff {q : ℚ} (hq : 0 < q) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∃ m : ℚ, (m : ℝ) = Diff01.moebiusDiffeo (q : ℝ) (Rat.cast_pos.mpr hq) u) ↔
      ∃ m : ℚ, (m : ℝ) = u := by
  have hqr : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  constructor
  · rintro ⟨m, hm⟩
    have hinv_u : u = Diff01.moebiusDiffeo (q⁻¹ : ℚ) (Rat.cast_pos.mpr (inv_pos.mpr hq))
        (Diff01.moebiusDiffeo (q : ℝ) hqr u) := by
      have h := (Diff01.moebiusDiffeo (q : ℝ) hqr).inv_apply_self u
      rw [Diff01.moebiusDiffeo_inv (q : ℝ) hqr] at h
      simpa [Rat.cast_inv] using h.symm
    have hmem := (Diff01.moebiusDiffeo (q : ℝ) hqr).mapsTo_Icc hu
    rw [hinv_u, ← hm, Diff01.moebiusDiffeo_apply_of_mem _ _ (hm ▸ hmem)]
    refine ⟨q⁻¹ * m / (1 + (q⁻¹ - 1) * m), ?_⟩
    push_cast; rfl
  · rintro ⟨m, rfl⟩
    rw [Diff01.moebiusDiffeo_apply_of_mem _ _ hu]
    refine ⟨q * m / (1 + (q - 1) * m), ?_⟩
    push_cast; rfl

/-- Counterexample to point separation in Proposition 6 on `BoundedFun01 ℝ` for any penalty
$D$ satisfying $D \le \theta$. -/
theorem exists_boundedFun01_ne_and_hellingerFunDist_eq_zero (D : RightInvariantDiffeoMetric)
    (hθ : ∀ α β, D α β ≤ hellingerAngle α β) :
    ∃ f g : BoundedFun01 ℝ, f ≠ g ∧ hellingerFunDist D f g = 0 := by
  classical
  have hr0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let γ₀ := Diff01.moebiusDiffeo (Real.sqrt 2) hr0
  let f : BoundedFun01 ℝ := ratIndFun
  let g : BoundedFun01 ℝ := ratIndFun.compDiffeo γ₀
  refine ⟨f, g, ?_, ?_⟩
  · intro hfg
    have hhalf : f (1 / 2) = g (1 / 2) := congrArg (fun u : BoundedFun01 ℝ => u (1 / 2)) hfg
    have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hf_val : f (1 / 2) = 1 := by
      dsimp [f]; rw [ratIndFun_apply_of_mem h12]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨1 / 2, by norm_num⟩)
    have hirr : ¬ ∃ q : ℚ, (q : ℝ) = Real.sqrt 2 / (Real.sqrt 2 + 1) := by
      rintro ⟨q, hq⟩
      have hne1 : q ≠ 1 := by
        intro hq1; rw [hq1, Rat.cast_one] at hq
        have h' := (div_eq_iff (by positivity : Real.sqrt 2 + 1 ≠ 0)).mp hq.symm
        linarith
      have hmul : (q : ℝ) * (Real.sqrt 2 + 1) = Real.sqrt 2 := by
        rw [hq, div_mul_cancel₀ _ (by positivity)]
      have hrat : Real.sqrt 2 = ((q / (1 - q) : ℚ) : ℝ) := by
        push_cast
        have h1q : (1 - (q : ℝ)) ≠ 0 := sub_ne_zero.mpr (fun h =>
          hne1 (Rat.cast_injective (by simpa using h.symm : (q : ℝ) = ((1 : ℚ) : ℝ))))
        field_simp; linarith
      exact irrational_sqrt_two.ne_rat (q / (1 - q)) hrat
    have hg_val : g (1 / 2) = 0 := by
      change ratIndFun (γ₀ (1 / 2)) = 0
      dsimp [γ₀]
      rw [Diff01.moebiusDiffeo_half, ratIndFun_apply_of_mem (by
        have hmem := (Diff01.moebiusDiffeo (Real.sqrt 2) hr0).mapsTo_Icc h12
        rwa [Diff01.moebiusDiffeo_half] at hmem)]
      split_ifs; rfl
    linarith
  · apply le_antisymm _ (hellingerFunDist_nonneg D f g)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let δ := min ε (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min hε (half_pos Real.pi_pos)
    have hδ_le : δ ≤ Real.pi := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
    have hcos_lt : Real.cos δ < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
        ⟨hδ_pos.le, hδ_le⟩ hδ_pos
    let c := max (1 / 2) (Real.cos δ)
    have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hc_lt : c < 1 := max_lt (by norm_num) hcos_lt
    have hc2_lt : Real.sqrt 2 * c ^ 2 < Real.sqrt 2 := by
      have : c ^ 2 < 1 := by nlinarith
      nlinarith
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hc2_lt
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := lt_trans (mul_pos hr0 (sq_pos_of_pos hc_pos)) hq_gt
    have hq_pos : 0 < q := Rat.cast_pos.mp hq_pos_r
    let r := Real.sqrt 2 / (q : ℝ)
    have hr_ge : 1 ≤ r := (one_le_div hq_pos_r).mpr hq_lt.le
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
    let α := Diff01.moebiusDiffeo r hr_pos
    have hα_eq : α = Diff01.moebiusDiffeo (q⁻¹ : ℚ) (Rat.cast_pos.mpr (inv_pos.mpr hq_pos)) *
        γ₀ := by
      dsimp [α, γ₀]
      rw [Diff01.moebiusDiffeo_mul]
      congr 1; simp [r, div_eq_inv_mul]
    have hsup : supDist01 (f ∘ α) g = 0 := by
      have hfun : (f ∘ α) = (g : ℝ → ℝ) := by
        ext t
        by_cases ht : t ∈ Icc (0 : ℝ) 1
        · change ratIndFun (α t) = ratIndFun (γ₀ t)
          rw [hα_eq, Diff01.mul_apply]
          have hγt := γ₀.mapsTo_Icc ht
          have hαt := (Diff01.moebiusDiffeo (q⁻¹ : ℚ)
            (Rat.cast_pos.mpr (inv_pos.mpr hq_pos))).mapsTo_Icc hγt
          have hiff := moebius_rat_iff (inv_pos.mpr hq_pos) hγt
          rw [ratIndFun_apply_of_mem hαt, ratIndFun_apply_of_mem hγt]
          split_ifs with h1 h2 h3
          · rfl
          · exact False.elim (h2 (hiff.mp h1))
          · exact False.elim (h1 (hiff.mpr h3))
          · rfl
        · rcases not_and_or.mp ht with ht0 | ht1
          · have hlt : t < 0 := lt_of_not_ge ht0
            rw [Function.comp_apply, α.eq_id_outside ht, f.eq_zero_of_lt hlt, g.eq_zero_of_lt hlt]
            change ratIndFun 0 = ratIndFun (γ₀ 0)
            simp [γ₀.map_zero]
          · have hgt : 1 < t := lt_of_not_ge ht1
            rw [Function.comp_apply, α.eq_id_outside ht, f.eq_one_of_gt hgt, g.eq_one_of_gt hgt]
            change ratIndFun 1 = ratIndFun (γ₀ 1)
            simp [γ₀.map_one]
      rw [hfun, supDist01_self]
    have hsim_gt : c < hellingerSim α 1 := by
      have hr_lt : r < 1 / c ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hc_pos)]
        dsimp [r]; rw [div_mul_eq_mul_div, div_lt_iff₀ hq_pos_r]; linarith
      have hsqrt_lt : Real.sqrt r < 1 / c := by
        rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]
        exact Real.sqrt_lt_sqrt hr_pos.le hr_lt
      have hc_lt_inv : c < 1 / Real.sqrt r := by
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr hr_pos)]
        have := mul_lt_mul_of_pos_left hsqrt_lt hc_pos
        rwa [mul_one_div_cancel hc_pos.ne'] at this
      exact lt_of_lt_of_le hc_lt_inv (hellingerSim_moebiusDiffeo_one_ge hr_ge)
    have hangle_le : hellingerAngle α 1 ≤ ε := by
      have hcos_le : Real.cos δ ≤ c := le_max_right _ _
      have hlt := Real.arccos_lt_arccos (Real.neg_one_le_cos δ)
        (lt_of_le_of_lt hcos_le hsim_gt) (hellingerSim_le_one α 1)
      rw [Real.arccos_cos hδ_pos.le hδ_le, ← hellingerAngle_def] at hlt
      exact le_trans hlt.le (min_le_left _ _)
    calc hellingerFunDist D f g ≤ D α 1 + supDist01 (f ∘ α) g :=
          hellingerFunDist_le_add_supDist01 D f g α
      _ = D α 1 := by rw [hsup, add_zero]
      _ ≤ hellingerAngle α 1 := hθ α 1
      _ ≤ ε := hangle_le

/-- Specialization of Proposition 6 separation failure on `BoundedFun01 ℝ` to $d_\theta$. -/
theorem exists_boundedFun01_ne_and_hellingerAngleFunDist_eq_zero :
    ∃ f g : BoundedFun01 ℝ, f ≠ g ∧ hellingerAngleFunDist f g = 0 := by
  simpa only [← hellingerAngleFunDist_def] using
    exists_boundedFun01_ne_and_hellingerFunDist_eq_zero hellingerAngleDiffeoMetric
      (fun α β => by rw [hellingerAngleDiffeoMetric_apply])

/-- Specialization of Proposition 6 separation failure on `BoundedFun01 ℝ` to $d_S$. -/
theorem exists_boundedFun01_ne_and_hellingerSinFunDist_eq_zero :
    ∃ f g : BoundedFun01 ℝ, f ≠ g ∧ hellingerSinFunDist f g = 0 := by
  simpa only [← hellingerSinFunDist_def] using
    exists_boundedFun01_ne_and_hellingerFunDist_eq_zero hellingerSinDiffeoMetric
      (fun α β => by rw [hellingerSinDiffeoMetric_apply]; exact hellingerSin_le_hellingerAngle α β)

/-- Specialization of Proposition 6 separation failure on `BoundedFun01 ℝ` to $d_H$. -/
theorem exists_boundedFun01_ne_and_hellingerDistFunDist_eq_zero :
    ∃ f g : BoundedFun01 ℝ, f ≠ g ∧ hellingerDistFunDist f g = 0 := by
  simpa only [← hellingerDistFunDist_def] using
    exists_boundedFun01_ne_and_hellingerFunDist_eq_zero hellingerDistDiffeoMetric
      (fun α β => by
        rw [hellingerDistDiffeoMetric_apply]; exact hellingerDist_le_hellingerAngle α β)

end Papers.arxiv_2603_08807
