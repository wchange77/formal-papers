module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan M. Lawrie, "Which Waveguide Network
   Realizes a Prescribed Transmission Profile? An Exact Forward Construction", arXiv:2606.23645
   (v1), https://arxiv.org/abs/2606.23645v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2606_23645.QuantumGraphLayer

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Resonant Edge Condition and Exact Waveguide Parameter Synthesis

Formalizes the shared passive intensity-to-reactance inversion, quarter-wave resonant edge
condition, refractive-index/phase/length synthesis formulas, parity-selection existence for
principal-branch $\arctan(b/a)$, pure-sine branch counterexample, and 1D/2D geometric separation
bounds from Sections V and VI (equations (37)–(39), (42)–(49), (51), and (53)–(55)) of Tristan M.
Lawrie, *Which Waveguide Network Realizes a Prescribed Transmission Profile? An Exact Forward
Construction* (`arXiv:2606.23645v1`).

## Main declarations

- `reactanceOfIntensity`, `normSq_transmissionOfReactance_reactanceOfIntensity`: target boundary
  reactance $F = \sqrt{1/T_{\mathrm{mag}} - 1}$ realizing any prescribed passive transmission
  intensity $T_{\mathrm{mag}} \in (0, 1]$ (equations (37)–(39) and (51)).
- `synthRefractiveIndex`, `synthRefractiveIndex_pos`: bond refractive index
  $n = 1 / \sqrt{a^2 + b^2} > 0$ (equations (47) and (53)).
- `synthMagneticPhaseArctan`, `synthRefractiveIndex_arctan_cos`,
  `synthRefractiveIndex_arctan_sin`, `exists_resonantIndex_arctan_sign`: principal-branch magnetic
  phase $\phi = \arctan(b/a)$, recovery under $(-1)^q a > 0$, and parity-selection existence of an
  admissible integer $q \ge B$ satisfying $(-1)^q a > 0$ whenever $a \ne 0$ (`main.tex`, line 1263).
- `synthMagneticPhaseArctan_pure_sine_counterexample`: proof that for a pure sine harmonic
  $(a, b) = (0, 1)$, no choice of $q \in \mathbb{Z}$ or real argument $r \in \mathbb{R}$ allows
  $((-1)^q / n)\cos(\arctan r) = 0$.
- `synthMagneticPhase`, `synthMagneticPhase_eq_arctan`, `synthRefractiveIndex_cos`,
  `synthRefractiveIndex_sin`: four-quadrant magnetic phase $\phi = \arg((-1)^q(a + i b))$
  extending $\arctan(b/a)$ conservatively and recovering $(a, b)$ unconditionally.
- `synthBondLength`, `cos_synthBondLength_eq_zero`, `sin_synthBondLength_eq_neg_one_zpow`,
  `mul_sin_synthBondLength_ne_zero`, `synthBondLength_pos_iff`: resonant bond length
  $\ell = \frac{\pi}{k n}(q + 1/2)$, quarter-wave identities (equations (42)–(43)), non-vanishing
  reactance denominator, and positivity characterization $q \ge 0$.
- `layerReactance_zero_synth`, `layerReactance_synth`: evaluation of `layerReactance` at the
  synthesized parameters recovering $a_0$ and $a_p\cos(k_y p \ell) + b_p\sin(k_y p \ell)$
  (equations (44)–(46)).
- `minResonantIndex1D`, `synthBondLength_ge_separation1D_iff`, `minResonantIndex1D_spec`,
  `minResonantIndex1D_nonneg`, `euclideanSeparation2D`, `minResonantIndex2D`,
  `synthBondLength_ge_euclidean2D_iff`, `minResonantIndex2D_spec`, `minResonantIndex2D_nonneg`:
  1D and 2D physical bond-length separation bounds (equations (48)–(49) and (54)–(55)).

## Source correspondence

- Compiled LaTeX `main.tex`, Section V (lines 936–1066, 1263),
  equations (37)–(39) and (42)–(49), and Section VI (lines 1312–1318, 1361–1396), equations (51)
  and (53)–(55).

## Formalization Notes

- Equations (47) and (53) write $\phi = \arctan(b/a)$, which recovers $(a, b)$ whenever $a \ne 0$
  upon choosing the parity of $q \in \mathbb{Z}$ so that $(-1)^q a > 0$
  (`exists_resonantIndex_arctan_sign`), as noted on line 1263, whereas pure sine harmonics
  ($a = 0, b \ne 0$) require $\phi = \pm\pi/2$
  (`synthMagneticPhaseArctan_pure_sine_counterexample`), supplied uniformly across all quadrants
  by `synthMagneticPhase`.
-/

public section

namespace Papers.arxiv_2606_23645

open Complex

section IntensityInversion

/-- Required real boundary reactance $F = \sqrt{1 / T_{\mathrm{mag}} - 1}$ realizing a prescribed
passive transmission intensity $T_{\mathrm{mag}} = |T|^2 \in (0, 1]$. -/
noncomputable def reactanceOfIntensity (T_mag : ℝ) : ℝ :=
  Real.sqrt (1 / T_mag - 1)

lemma reactanceOfIntensity_def (T_mag : ℝ) :
    reactanceOfIntensity T_mag = Real.sqrt (1 / T_mag - 1) := by rfl

/-- `reactanceOfIntensity` is nonnegative everywhere. -/
theorem reactanceOfIntensity_nonneg (T_mag : ℝ) : 0 ≤ reactanceOfIntensity T_mag :=
  Real.sqrt_nonneg _

/-- Recovering $F \ge 0$ from $T_{\mathrm{mag}} = 1 / (1 + F^2)$. -/
theorem reactanceOfIntensity_one_div_one_add_sq {F : ℝ} (hF : 0 ≤ F) :
    reactanceOfIntensity (1 / (1 + F ^ 2)) = F := by
  rw [reactanceOfIntensity_def, one_div_one_div, add_sub_cancel_left, Real.sqrt_sq hF]

@[simp]
lemma reactanceOfIntensity_inv_one_add_sq {F : ℝ} (hF : 0 ≤ F) :
    reactanceOfIntensity (1 + F ^ 2)⁻¹ = F := by
  rw [← one_div, reactanceOfIntensity_one_div_one_add_sq hF]

/-- Any prescribed transmission intensity $T_{\mathrm{mag}} \in (0, 1]$ is realized by the
reactance $F = \sqrt{1 / T_{\mathrm{mag}} - 1}$. -/
theorem normSq_transmissionOfReactance_reactanceOfIntensity {T_mag : ℝ}
    (hpos : 0 < T_mag) (hle : T_mag ≤ 1) :
    ‖transmissionOfReactance (reactanceOfIntensity T_mag : ℂ)‖ ^ 2 = T_mag := by
  rw [normSq_transmissionOfReactance_real]
  have hge : 1 ≤ 1 / T_mag := one_le_one_div hpos hle
  have hsq : reactanceOfIntensity T_mag ^ 2 = 1 / T_mag - 1 := by
    rw [reactanceOfIntensity_def]
    exact Real.sq_sqrt (sub_nonneg.mpr hge)
  rw [hsq, add_sub_cancel, one_div_one_div]

/-- Continuity of $x \mapsto \sqrt{1 / g(x) - 1}$ for any positive continuous intensity profile
$g : X \to (0, \infty)$. -/
theorem continuous_reactanceOfIntensity_comp {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} (hg : Continuous g) (hpos : ∀ x, 0 < g x) :
    Continuous (fun x ↦ reactanceOfIntensity (g x)) := by
  simp_rw [reactanceOfIntensity_def]
  exact Real.continuous_sqrt.comp
    ((continuous_const.div hg fun x ↦ (hpos x).ne').sub continuous_const)

end IntensityInversion

section HarmonicSynthesis

/-- Synthesized bond refractive index $n = 1 / \sqrt{a^2 + b^2}$ of a Fourier harmonic $(a, b)$. -/
noncomputable def synthRefractiveIndex (a b : ℝ) : ℝ :=
  1 / Real.sqrt (a ^ 2 + b ^ 2)

lemma synthRefractiveIndex_def (a b : ℝ) :
    synthRefractiveIndex a b = 1 / Real.sqrt (a ^ 2 + b ^ 2) := by rfl

/-- `synthRefractiveIndex` is strictly positive whenever $(a, b) \neq (0, 0)$. -/
theorem synthRefractiveIndex_pos {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < synthRefractiveIndex a b := by
  rw [synthRefractiveIndex_def]
  have hsum : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  exact one_div_pos.mpr (Real.sqrt_pos.mpr hsum)

/-- Principal-branch magnetic phase $\phi = \arctan(b / a)$. -/
noncomputable def synthMagneticPhaseArctan (a b : ℝ) : ℝ :=
  Real.arctan (b / a)

lemma synthMagneticPhaseArctan_def (a b : ℝ) :
    synthMagneticPhaseArctan a b = Real.arctan (b / a) := by rfl

private lemma neg_one_zpow_sq (q : ℤ) : ((-1 : ℝ) ^ q) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, neg_one_sq, one_zpow]

private lemma neg_one_zpow_mul_abs {a : ℝ} {q : ℤ} (hsign : 0 < (-1 : ℝ) ^ q * a) :
    (-1 : ℝ) ^ q * |a| = a := by
  have hsq : ((-1 : ℝ) ^ q) ^ 2 = 1 := neg_one_zpow_sq q
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · rw [h1, one_mul] at hsign ⊢
    exact abs_of_pos hsign
  · rw [hm1] at hsign ⊢
    rw [abs_of_neg (by linarith)]
    ring

/-- Principal-branch recovery of $a = ((-1)^q / n) \cos(\arctan(b/a))$ whenever $(-1)^q a > 0$. -/
theorem synthRefractiveIndex_arctan_cos {a b : ℝ} {q : ℤ} (hsign : 0 < (-1 : ℝ) ^ q * a) :
    ((-1 : ℝ) ^ q / synthRefractiveIndex a b) *
      Real.cos (synthMagneticPhaseArctan a b) = a := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hsign.ne'
  rw [synthRefractiveIndex_def, synthMagneticPhaseArctan_def, Real.cos_arctan, one_div,
    div_inv_eq_mul]
  have h1 : 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by field_simp [ha]
  rw [h1, Real.sqrt_div (add_nonneg (sq_nonneg a) (sq_nonneg b)), Real.sqrt_sq_eq_abs]
  have hpos : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b))).ne'
  calc
    (-1 : ℝ) ^ q * Real.sqrt (a ^ 2 + b ^ 2) * (1 / (Real.sqrt (a ^ 2 + b ^ 2) / |a|))
      = ((-1 : ℝ) ^ q * |a|) * (Real.sqrt (a ^ 2 + b ^ 2) / Real.sqrt (a ^ 2 + b ^ 2)) := by
        field_simp [hpos]
    _ = a := by rw [div_self hpos, mul_one, neg_one_zpow_mul_abs hsign]

/-- Principal-branch recovery of $b = ((-1)^q / n) \sin(\arctan(b/a))$ whenever $(-1)^q a > 0$. -/
theorem synthRefractiveIndex_arctan_sin {a b : ℝ} {q : ℤ} (hsign : 0 < (-1 : ℝ) ^ q * a) :
    ((-1 : ℝ) ^ q / synthRefractiveIndex a b) *
      Real.sin (synthMagneticPhaseArctan a b) = b := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hsign.ne'
  rw [synthRefractiveIndex_def, synthMagneticPhaseArctan_def, Real.sin_arctan, one_div,
    div_inv_eq_mul]
  have h1 : 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by field_simp [ha]
  rw [h1, Real.sqrt_div (add_nonneg (sq_nonneg a) (sq_nonneg b)), Real.sqrt_sq_eq_abs]
  have hpos : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b))).ne'
  calc
    (-1 : ℝ) ^ q * Real.sqrt (a ^ 2 + b ^ 2) * ((b / a) / (Real.sqrt (a ^ 2 + b ^ 2) / |a|))
      = (b / a) * ((-1 : ℝ) ^ q * |a|) *
          (Real.sqrt (a ^ 2 + b ^ 2) / Real.sqrt (a ^ 2 + b ^ 2)) := by
        field_simp [hpos]
    _ = b := by
        rw [div_self hpos, mul_one, neg_one_zpow_mul_abs hsign]
        exact div_mul_cancel₀ b ha

/-- Whenever $a \neq 0$, for every real lower bound $B \in \mathbb{R}$, there exists a nonnegative
integer $q \ge B$ such that $(-1)^q a > 0$, allowing principal-branch $\arctan(b/a)$ to recover
$(a, b)$ with $n > 0$. -/
theorem exists_resonantIndex_arctan_sign {a : ℝ} (ha : a ≠ 0) (B : ℝ) :
    ∃ q : ℤ, 0 ≤ q ∧ B ≤ (q : ℝ) ∧ 0 < (-1 : ℝ) ^ q * a := by
  let m : ℕ := Nat.ceil (max 0 B)
  have hm_ge0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_geB : B ≤ (m : ℝ) := (le_max_right 0 B).trans (Nat.le_ceil _)
  rcases lt_or_gt_of_ne ha with haneg | hapos
  · refine ⟨(2 * m + 1 : ℕ), by positivity, ?_, ?_⟩
    · push_cast; linarith
    · rw [zpow_natCast, Odd.neg_one_pow ⟨m, rfl⟩]
      linarith
  · refine ⟨(2 * m : ℕ), by positivity, ?_, ?_⟩
    · push_cast; linarith
    · rw [zpow_natCast, Even.neg_one_pow ⟨m, by ring⟩]
      linarith

/-- Quadrant-complete magnetic phase $\phi = \arg((-1)^q(a + i b))$ valid for all $(a, b) \neq
(0, 0)$ across all four quadrants. -/
noncomputable def synthMagneticPhase (a b : ℝ) (q : ℤ) : ℝ :=
  Complex.arg ((-1 : ℂ) ^ q * ((a : ℂ) + I * (b : ℂ)))

lemma synthMagneticPhase_def (a b : ℝ) (q : ℤ) :
    synthMagneticPhase a b q =
      Complex.arg ((-1 : ℂ) ^ q * ((a : ℂ) + I * (b : ℂ))) := by rfl

private lemma norm_neg_one_zpow_mul_complex (a b : ℝ) (q : ℤ) :
    ‖(-1 : ℂ) ^ q * ((a : ℂ) + I * (b : ℂ))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have hnonneg : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have hsq : ‖(a : ℂ) + I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hmul : ‖(a : ℂ) + I * (b : ℂ)‖ * ‖(a : ℂ) + I * (b : ℂ)‖ = a ^ 2 + b ^ 2 := by
    linear_combination hsq
  exact ((Real.sqrt_eq_iff_mul_self_eq hnonneg (norm_nonneg _)).mpr hmul.symm).symm

/-- Unconditional recovery of $a = ((-1)^q / n)\cos\phi$ for all $a, b \in \mathbb{R}$ and
$q \in \mathbb{Z}$. -/
theorem synthRefractiveIndex_cos (a b : ℝ) (q : ℤ) :
    ((-1 : ℝ) ^ q / synthRefractiveIndex a b) *
      Real.cos (synthMagneticPhase a b q) = a := by
  rw [synthRefractiveIndex_def, synthMagneticPhase_def, one_div, div_inv_eq_mul, mul_assoc,
    ← norm_neg_one_zpow_mul_complex a b q, Complex.norm_mul_cos_arg]
  have hz : (-1 : ℂ) ^ q = (((-1 : ℝ) ^ q : ℝ) : ℂ) := by push_cast; rfl
  rw [hz]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, zero_mul, sub_zero]
  linear_combination a * neg_one_zpow_sq q

/-- Unconditional recovery of $b = ((-1)^q / n)\sin\phi$ for all $a, b \in \mathbb{R}$ and
$q \in \mathbb{Z}$. -/
theorem synthRefractiveIndex_sin (a b : ℝ) (q : ℤ) :
    ((-1 : ℝ) ^ q / synthRefractiveIndex a b) *
      Real.sin (synthMagneticPhase a b q) = b := by
  rw [synthRefractiveIndex_def, synthMagneticPhase_def, one_div, div_inv_eq_mul, mul_assoc,
    ← norm_neg_one_zpow_mul_complex a b q, Complex.norm_mul_sin_arg]
  have hz : (-1 : ℂ) ^ q = (((-1 : ℝ) ^ q : ℝ) : ℂ) := by push_cast; rfl
  rw [hz]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  linear_combination b * neg_one_zpow_sq q

/-- Whenever $(-1)^q a > 0$, the four-quadrant phase `synthMagneticPhase a b q` coincides
identically with the principal-branch `synthMagneticPhaseArctan a b = \arctan(b / a)`. -/
theorem synthMagneticPhase_eq_arctan {a b : ℝ} {q : ℤ} (hsign : 0 < (-1 : ℝ) ^ q * a) :
    synthMagneticPhase a b q = synthMagneticPhaseArctan a b := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hsign.ne'
  have hn_pos : 0 < synthRefractiveIndex a b := synthRefractiveIndex_pos (Or.inl ha)
  have hcos_eq := synthRefractiveIndex_cos a b q
  have hsin_eq := synthRefractiveIndex_sin a b q
  have hsq : ((-1 : ℝ) ^ q) ^ 2 = 1 := neg_one_zpow_sq q
  have hq_ne : (-1 : ℝ) ^ q ≠ 0 := zpow_ne_zero q (by norm_num)
  have hc_ne : (-1 : ℝ) ^ q / synthRefractiveIndex a b ≠ 0 := div_ne_zero hq_ne hn_pos.ne'
  have hcos_pos : 0 < Real.cos (synthMagneticPhase a b q) := by
    have hprod : (1 / synthRefractiveIndex a b) * Real.cos (synthMagneticPhase a b q) =
        (-1 : ℝ) ^ q * a := by
      calc
        (1 / synthRefractiveIndex a b) * Real.cos (synthMagneticPhase a b q)
          = ((-1 : ℝ) ^ q) ^ 2 / synthRefractiveIndex a b *
              Real.cos (synthMagneticPhase a b q) := by rw [hsq]
        _ = (-1 : ℝ) ^ q * (((-1 : ℝ) ^ q / synthRefractiveIndex a b) *
              Real.cos (synthMagneticPhase a b q)) := by ring
        _ = (-1 : ℝ) ^ q * a := by rw [hcos_eq]
    have hinv_pos : 0 < 1 / synthRefractiveIndex a b := one_div_pos.mpr hn_pos
    exact pos_of_mul_pos_right (hprod.symm ▸ hsign) hinv_pos.le
  have hmem : synthMagneticPhase a b q ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [synthMagneticPhase_def]
    exact Complex.arg_mem_Ioc _
  have hlt_top : synthMagneticPhase a b q < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (hmem.2.trans (by linarith [Real.pi_pos]))
    linarith
  have hgt_bot : -(Real.pi / 2) < synthMagneticPhase a b q := by
    by_contra hle
    push Not at hle
    have hge : Real.pi / 2 ≤ -synthMagneticPhase a b q := by linarith
    have hle_pi : -synthMagneticPhase a b q ≤ Real.pi + Real.pi / 2 := by
      linarith [hmem.1, Real.pi_pos]
    have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le hge hle_pi
    rw [Real.cos_neg] at hnonpos
    linarith
  have htan : Real.tan (synthMagneticPhase a b q) = b / a := by
    calc
      Real.tan (synthMagneticPhase a b q)
        = Real.sin (synthMagneticPhase a b q) / Real.cos (synthMagneticPhase a b q) :=
          Real.tan_eq_sin_div_cos _
      _ = (((-1 : ℝ) ^ q / synthRefractiveIndex a b) * Real.sin (synthMagneticPhase a b q)) /
            (((-1 : ℝ) ^ q / synthRefractiveIndex a b) * Real.cos (synthMagneticPhase a b q)) :=
          (mul_div_mul_left _ _ hc_ne).symm
      _ = b / a := by rw [hsin_eq, hcos_eq]
  rw [synthMagneticPhaseArctan_def, ← htan, Real.arctan_tan hgt_bot hlt_top]

/-- Pure-sine harmonic counterexample for principal-branch $\arctan(b/a)$: at $(a, b) = (0, 1)$
(where $n = 1 > 0$), no resonant branch index $q \in \mathbb{Z}$ and no finite real argument
$r \in \mathbb{R}$ satisfies $((-1)^q / n)\cos(\arctan r) = 0 = a$, whereas
`synthMagneticPhase 0 1 q` recovers $(0, 1)$ for every $q \in \mathbb{Z}$. -/
theorem synthMagneticPhaseArctan_pure_sine_counterexample :
    (∀ q : ℤ, ∀ r : ℝ,
      ((-1 : ℝ) ^ q / synthRefractiveIndex 0 1) * Real.cos (Real.arctan r) ≠ 0) ∧
    (∀ q : ℤ,
      ((-1 : ℝ) ^ q / synthRefractiveIndex 0 1) * Real.cos (synthMagneticPhase 0 1 q) = 0 ∧
      ((-1 : ℝ) ^ q / synthRefractiveIndex 0 1) * Real.sin (synthMagneticPhase 0 1 q) = 1) := by
  refine ⟨fun q r ↦ ?_, fun q ↦ ⟨synthRefractiveIndex_cos 0 1 q, synthRefractiveIndex_sin 0 1 q⟩⟩
  have hn : synthRefractiveIndex 0 1 = 1 := by
    rw [synthRefractiveIndex_def]; norm_num
  have hq_ne : (-1 : ℝ) ^ q ≠ 0 := zpow_ne_zero q (by norm_num)
  have hcos_pos : 0 < Real.cos (Real.arctan r) := by
    rw [Real.cos_arctan]
    positivity
  rw [hn, div_one]
  exact mul_ne_zero hq_ne hcos_pos.ne'

end HarmonicSynthesis

section ResonantBondLength

/-- Synthesized quarter-wave resonant bond length $\ell = \frac{\pi}{k n}(q + \frac{1}{2})$. -/
noncomputable def synthBondLength (k n : ℝ) (q : ℤ) : ℝ :=
  (Real.pi / (k * n)) * ((q : ℝ) + 1 / 2)

lemma synthBondLength_def (k n : ℝ) (q : ℤ) :
    synthBondLength k n q = (Real.pi / (k * n)) * ((q : ℝ) + 1 / 2) := by rfl

/-- Quarter-wave cosine identity $\cos(k n \ell) = 0$ at `synthBondLength k n q`. -/
theorem cos_synthBondLength_eq_zero {k n : ℝ} (hk : k ≠ 0) (hn : n ≠ 0) (q : ℤ) :
    Real.cos (k * n * synthBondLength k n q) = 0 := by
  have harg : k * n * synthBondLength k n q = (q : ℝ) * Real.pi + Real.pi / 2 := by
    rw [synthBondLength_def]; field_simp [hk, hn]
  rw [harg, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]

/-- Quarter-wave sine identity $\sin(k n \ell) = (-1)^q$ at `synthBondLength k n q`. -/
theorem sin_synthBondLength_eq_neg_one_zpow {k n : ℝ} (hk : k ≠ 0) (hn : n ≠ 0) (q : ℤ) :
    Real.sin (k * n * synthBondLength k n q) = (-1 : ℝ) ^ q := by
  have harg : k * n * synthBondLength k n q = (q : ℝ) * Real.pi + Real.pi / 2 := by
    rw [synthBondLength_def]; field_simp [hk, hn]
  rw [harg, Real.sin_add_pi_div_two, Real.cos_int_mul_pi]

/-- At `synthBondLength k n q` with $k \neq 0$ and $n \neq 0$, the reactance denominator
$n \sin(k n \ell) = n (-1)^q$ is strictly nonzero (no standing-wave singularity). -/
theorem mul_sin_synthBondLength_ne_zero {k n : ℝ} (hk : k ≠ 0) (hn : n ≠ 0) (q : ℤ) :
    n * Real.sin (k * n * synthBondLength k n q) ≠ 0 := by
  rw [sin_synthBondLength_eq_neg_one_zpow hk hn q]
  exact mul_ne_zero hn (zpow_ne_zero q (by norm_num))

/-- Strict positivity of the synthesized metric bond length `synthBondLength k n q > 0` for
$k, n > 0$ holds if and only if $q \ge 0$. -/
theorem synthBondLength_pos_iff {k n : ℝ} {q : ℤ} (hk : 0 < k) (hn : 0 < n) :
    0 < synthBondLength k n q ↔ 0 ≤ q := by
  rw [synthBondLength_def]
  have hfac : 0 < Real.pi / (k * n) := div_pos Real.pi_pos (mul_pos hk hn)
  rw [mul_pos_iff_of_pos_left hfac]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hle : q ≤ -1 := Int.lt_add_one_iff.mp hlt
    have hleR : (q : ℝ) ≤ -1 := by exact_mod_cast hle
    linarith
  · intro h
    have hgeR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    linarith

/-- Evaluating `layerReactance` at the synthesized parameters $(n_p, \phi_p, \ell_p)$ recovers the
1D harmonic reactance $a_p \cos(k_y p \ell) + b_p \sin(k_y p \ell)$. -/
theorem layerReactance_synth {k ky ℓ a b : ℝ} (hk : k ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0)
    (p : ℕ) (q : ℤ) :
    layerReactance (k : ℂ) (synthRefractiveIndex a b : ℂ)
      (synthBondLength k (synthRefractiveIndex a b) q : ℂ)
      (ky : ℂ) (ℓ : ℂ) (synthMagneticPhase a b q : ℂ) p =
    ((a * Real.cos (ky * p * ℓ) + b * Real.sin (ky * p * ℓ) : ℝ) : ℂ) := by
  set n_p := synthRefractiveIndex a b
  set φ_p := synthMagneticPhase a b q
  have hn : n_p ≠ 0 := (synthRefractiveIndex_pos hab).ne'
  have hcos_res : Real.cos (k * n_p * synthBondLength k n_p q) = 0 :=
    cos_synthBondLength_eq_zero hk hn q
  have hsin_res : Real.sin (k * n_p * synthBondLength k n_p q) = (-1 : ℝ) ^ q :=
    sin_synthBondLength_eq_neg_one_zpow hk hn q
  have hreal : (Real.cos (ky * p * ℓ - φ_p) - Real.cos (k * n_p * synthBondLength k n_p q)) /
      (n_p * Real.sin (k * n_p * synthBondLength k n_p q)) =
      a * Real.cos (ky * p * ℓ) + b * Real.sin (ky * p * ℓ) := by
    rw [hcos_res, hsin_res, sub_zero, Real.cos_sub]
    have hq_ne : (-1 : ℝ) ^ q ≠ 0 := zpow_ne_zero q (by norm_num)
    have hdiv : ∀ x : ℝ, x / (n_p * (-1 : ℝ) ^ q) = ((-1 : ℝ) ^ q / n_p) * x := fun x ↦ by
      have hsq : ((-1 : ℝ) ^ q) ^ 2 = 1 := neg_one_zpow_sq q
      rw [div_eq_iff (mul_ne_zero hn hq_ne)]
      calc
        x = 1 * x := (one_mul _).symm
        _ = ((-1 : ℝ) ^ q) ^ 2 * x := by rw [hsq]
        _ = ((-1 : ℝ) ^ q / n_p) * x * (n_p * (-1 : ℝ) ^ q) := by field_simp [hn, hq_ne]
    rw [hdiv]
    calc
      ((-1 : ℝ) ^ q / n_p) *
          (Real.cos (ky * p * ℓ) * Real.cos φ_p + Real.sin (ky * p * ℓ) * Real.sin φ_p)
        = (((-1 : ℝ) ^ q / n_p) * Real.cos φ_p) * Real.cos (ky * p * ℓ) +
            (((-1 : ℝ) ^ q / n_p) * Real.sin φ_p) * Real.sin (ky * p * ℓ) := by ring
      _ = a * Real.cos (ky * p * ℓ) + b * Real.sin (ky * p * ℓ) := by
          rw [synthRefractiveIndex_cos a b q, synthRefractiveIndex_sin a b q]
  rw [layerReactance_def, ← hreal]
  push_cast
  rfl

/-- For $p = 0$ and $a_0 \ne 0$, evaluating `layerReactance` at $(n_0, \phi_0, \ell_0)$ recovers
the constant reactance offset $a_0$. -/
theorem layerReactance_zero_synth {k ky ℓ a₀ : ℝ} (hk : k ≠ 0) (ha₀ : a₀ ≠ 0) (q₀ : ℤ) :
    layerReactance (k : ℂ) (synthRefractiveIndex a₀ 0 : ℂ)
      (synthBondLength k (synthRefractiveIndex a₀ 0) q₀ : ℂ)
      (ky : ℂ) (ℓ : ℂ) (synthMagneticPhase a₀ 0 q₀ : ℂ) 0 = (a₀ : ℂ) := by
  rw [layerReactance_synth hk (Or.inl ha₀) 0 q₀]
  simp

/-- Minimum 1D resonant branch index $\lceil k n_p p \ell / \pi - 1/2 \rceil$ ensuring
$\ell_p \ge p \ell$ for $p \ge 1$. -/
noncomputable def minResonantIndex1D (k n_p ℓ : ℝ) (p : ℕ) : ℤ :=
  ⌈(k * n_p * p * ℓ) / Real.pi - 1 / 2⌉

lemma minResonantIndex1D_def (k n_p ℓ : ℝ) (p : ℕ) :
    minResonantIndex1D k n_p ℓ p = ⌈(k * n_p * p * ℓ) / Real.pi - 1 / 2⌉ := by rfl

/-- Equivalence between 1D physical bond realizability $\ell_p \ge p \ell$ and the resonant index
lower bound $q_p \ge k n_p p \ell / \pi - 1/2$. -/
theorem synthBondLength_ge_separation1D_iff {k n_p ℓ : ℝ} {p : ℕ} {q : ℤ}
    (hk : 0 < k) (hn : 0 < n_p) :
    (p : ℝ) * ℓ ≤ synthBondLength k n_p q ↔
      (k * n_p * p * ℓ) / Real.pi - 1 / 2 ≤ (q : ℝ) := by
  rw [synthBondLength_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkn : 0 < k * n_p := mul_pos hk hn
  constructor
  · intro h
    rw [sub_le_iff_le_add, div_le_iff₀ hpi]
    have h1 : (p : ℝ) * ℓ * (k * n_p) ≤ Real.pi * ((q : ℝ) + 1 / 2) := by
      have := mul_le_mul_of_nonneg_right h hkn.le
      have hrhs : (Real.pi / (k * n_p)) * ((q : ℝ) + 1 / 2) * (k * n_p) =
          Real.pi * ((q : ℝ) + 1 / 2) := by field_simp [hkn.ne']
      linarith
    linarith
  · intro h
    rw [sub_le_iff_le_add, div_le_iff₀ hpi] at h
    have h1 : (p : ℝ) * ℓ * (k * n_p) ≤ Real.pi * ((q : ℝ) + 1 / 2) := by linarith
    have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hkn.le)
    have hlhs : (p : ℝ) * ℓ * (k * n_p) * (k * n_p)⁻¹ = (p : ℝ) * ℓ := by field_simp [hkn.ne']
    have hrhs : Real.pi * ((q : ℝ) + 1 / 2) * (k * n_p)⁻¹ =
        (Real.pi / (k * n_p)) * ((q : ℝ) + 1 / 2) := by ring
    linarith

/-- Any integer resonant index $q_p \ge \mathrm{minResonantIndex1D}(k, n_p, \ell, p)$ yields a
physical bond length $\ell_p \ge p \ell$. -/
theorem minResonantIndex1D_spec {k n_p ℓ : ℝ} {p : ℕ} {q : ℤ}
    (hk : 0 < k) (hn : 0 < n_p) (hq : minResonantIndex1D k n_p ℓ p ≤ q) :
    (p : ℝ) * ℓ ≤ synthBondLength k n_p q := by
  rw [minResonantIndex1D_def] at hq
  exact (synthBondLength_ge_separation1D_iff hk hn).mpr (Int.ceil_le.mp hq)

/-- For every connection order $p$ with $k, n_p, \ell > 0$, `minResonantIndex1D` is nonnegative. -/
theorem minResonantIndex1D_nonneg {k n_p ℓ : ℝ} {p : ℕ}
    (hk : 0 < k) (hn : 0 < n_p) (hℓ : 0 < ℓ) :
    0 ≤ minResonantIndex1D k n_p ℓ p := by
  rw [minResonantIndex1D_def]
  by_contra hlt
  push Not at hlt
  have hle : ⌈(k * n_p * p * ℓ) / Real.pi - 1 / 2⌉ ≤ -1 := Int.lt_add_one_iff.mp hlt
  have hval : (k * n_p * p * ℓ) / Real.pi - 1 / 2 ≤ -1 := by
    have := Int.ceil_le.mp hle
    simpa using this
  have hnonneg : 0 ≤ (k * n_p * p * ℓ) / Real.pi := by positivity
  linarith

/-- Euclidean separation $\ell \sqrt{p^2 + q^2}$ between 2D lattice vertices separated by
$(p, q)$. -/
noncomputable def euclideanSeparation2D (ℓ : ℝ) (p q : ℤ) : ℝ :=
  ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

lemma euclideanSeparation2D_def (ℓ : ℝ) (p q : ℤ) :
    euclideanSeparation2D ℓ p q = ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by rfl

/-- Minimum 2D resonant branch index $\lceil k n_{p,q} \ell \sqrt{p^2 + q^2} / \pi - 1/2 \rceil$
ensuring $\ell_{p,q} \ge \ell \sqrt{p^2 + q^2}$. -/
noncomputable def minResonantIndex2D (k n_pq ℓ : ℝ) (p q : ℤ) : ℤ :=
  ⌈(k * n_pq * ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) / Real.pi - 1 / 2⌉

lemma minResonantIndex2D_def (k n_pq ℓ : ℝ) (p q : ℤ) :
    minResonantIndex2D k n_pq ℓ p q =
      ⌈(k * n_pq * ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) / Real.pi - 1 / 2⌉ := by rfl

/-- Equivalence between 2D physical bond realizability $\ell_{p,q} \ge \ell \sqrt{p^2 + q^2}$ and
the resonant index lower bound $Q_{p,q} \ge k n_{p,q} \ell \sqrt{p^2 + q^2} / \pi - 1/2$. -/
theorem synthBondLength_ge_euclidean2D_iff {k n_pq ℓ : ℝ} {p q Q : ℤ}
    (hk : 0 < k) (hn : 0 < n_pq) :
    euclideanSeparation2D ℓ p q ≤ synthBondLength k n_pq Q ↔
      (k * n_pq * ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) / Real.pi - 1 / 2 ≤ (Q : ℝ) := by
  rw [euclideanSeparation2D_def, synthBondLength_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkn : 0 < k * n_pq := mul_pos hk hn
  constructor
  · intro h
    rw [sub_le_iff_le_add, div_le_iff₀ hpi]
    have h1 : ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (k * n_pq) ≤
        Real.pi * ((Q : ℝ) + 1 / 2) := by
      have := mul_le_mul_of_nonneg_right h hkn.le
      have hrhs : (Real.pi / (k * n_pq)) * ((Q : ℝ) + 1 / 2) * (k * n_pq) =
          Real.pi * ((Q : ℝ) + 1 / 2) := by field_simp [hkn.ne']
      linarith
    linarith
  · intro h
    rw [sub_le_iff_le_add, div_le_iff₀ hpi] at h
    have h1 : ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (k * n_pq) ≤
        Real.pi * ((Q : ℝ) + 1 / 2) := by linarith
    have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hkn.le)
    have hlhs : ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (k * n_pq) * (k * n_pq)⁻¹ =
        ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by field_simp [hkn.ne']
    have hrhs : Real.pi * ((Q : ℝ) + 1 / 2) * (k * n_pq)⁻¹ =
        (Real.pi / (k * n_pq)) * ((Q : ℝ) + 1 / 2) := by ring
    linarith

/-- Any integer resonant index $Q_{p,q} \ge \mathrm{minResonantIndex2D}(k, n_{p,q}, \ell, p, q)$
yields a physical bond length $\ell_{p,q} \ge \ell \sqrt{p^2 + q^2}$. -/
theorem minResonantIndex2D_spec {k n_pq ℓ : ℝ} {p q Q : ℤ}
    (hk : 0 < k) (hn : 0 < n_pq) (hQ : minResonantIndex2D k n_pq ℓ p q ≤ Q) :
    euclideanSeparation2D ℓ p q ≤ synthBondLength k n_pq Q := by
  rw [minResonantIndex2D_def] at hQ
  exact (synthBondLength_ge_euclidean2D_iff hk hn).mpr (Int.ceil_le.mp hQ)

/-- For every $(p, q) \in \mathbb{Z}^2$ with $k, n_{p,q}, \ell > 0$, `minResonantIndex2D` is
nonnegative (`Q = 0` is already admissible whenever $k n_{p,q} \ell \sqrt{p^2 + q^2} / \pi \le
1/2$). -/
theorem minResonantIndex2D_nonneg {k n_pq ℓ : ℝ} (p q : ℤ)
    (hk : 0 < k) (hn : 0 < n_pq) (hℓ : 0 < ℓ) :
    0 ≤ minResonantIndex2D k n_pq ℓ p q := by
  rw [minResonantIndex2D_def]
  by_contra hlt
  push Not at hlt
  have hle : ⌈(k * n_pq * ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) / Real.pi - 1 / 2⌉ ≤ -1 :=
    Int.lt_add_one_iff.mp hlt
  have hval : (k * n_pq * ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) / Real.pi - 1 / 2 ≤ -1 := by
    have := Int.ceil_le.mp hle
    simpa using this
  have hnonneg : 0 ≤ (k * n_pq * ℓ * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) / Real.pi := by
    positivity
  linarith

end ResonantBondLength

end Papers.arxiv_2606_23645
