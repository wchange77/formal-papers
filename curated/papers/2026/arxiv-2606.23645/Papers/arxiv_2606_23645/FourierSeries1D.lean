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

public import PaperLib.Analysis.MetricGraph.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Periodic One-Dimensional Metric Graphs and Trigonometric Fourier Expansion

Formalizes the 1D periodic `MetricGraph` carriers and the trigonometric Fourier series expansion on
$[-\pi/\ell, \pi/\ell]$ from Section V (*Inverse Design of the Filter Transmission Profile*,
equations (40)–(41)) of Tristan M. Lawrie, *Which Waveguide Network Realizes a Prescribed
Transmission Profile? An Exact Forward Construction* (`arXiv:2606.23645v1`), together with the
exact Fourier decomposition of the 1D Poisson kernel reactance.

## Main declarations

- `filterMetricGraph1D`, `supportFilterMetricGraph1D`: 1D periodic waveguide filter metric
  multigraphs on `MetricGraph ℤ (ℤ × ℕ) (ℤ × Bool)` and restricted active connection sets
  `MetricGraph ℤ (ℤ × S) (ℤ × Bool)`.
- `fourierCosZero1D`, `fourierCos1D`, `fourierSin1D`, `hasSum_fourier1D_of_summable`: 1D
  trigonometric Fourier coefficients on $[-\pi/\ell, \pi/\ell]$ and pointwise Fourier convergence
  from summable cosine and sine coefficients via `AddCircle (2 * Real.pi / ℓ)`
  (equations (40)–(41)).
- `poissonReactance1D`, `continuous_poissonReactance1D`, `periodic_poissonReactance1D`,
  `fourier_poissonReactance1D`: smooth positive 1D Poisson kernel reactance and closed-form
  evaluation of all its cosine and sine Fourier coefficients.

## Source correspondence

- Compiled LaTeX `main.tex`, Section V (`sec: Fourier
  Representation`, lines 921–986), equations (40)–(41) (`eq:F_Fourier`).

## Formalization Notes

None for equations (40)–(41).
-/

public section

namespace Papers.arxiv_2606_23645

open Complex MeasureTheory Set

section FilterMetricGraph1D

/-- Collapsed 1D periodic waveguide filter metric multigraph (`MetricGraph ℤ (ℤ × ℕ) (ℤ × Bool)`):
vertices $m \in \mathbb{Z}$, internal bonds $(m, p)$ from $m$ to $m + p$ of length $\ell_p > 0$
(with $p = 0$ giving self-loops), and left (`false`) / right (`true`) external leads at each
vertex. -/
def filterMetricGraph1D (ℓ_seq : ℕ → ℝ) (hℓ_seq : ∀ p, 0 < ℓ_seq p) :
    MetricGraph ℤ (ℤ × ℕ) (ℤ × Bool) :=
  MetricGraph.ofEdgeLen Prod.fst (fun mp ↦ mp.1 + (mp.2 : ℤ))
    (fun mp ↦ ℓ_seq mp.2) (fun mp ↦ hℓ_seq mp.2) Prod.fst

lemma filterMetricGraph1D_def (ℓ_seq : ℕ → ℝ) (hℓ_seq : ∀ p, 0 < ℓ_seq p) :
    filterMetricGraph1D ℓ_seq hℓ_seq =
      MetricGraph.ofEdgeLen (BEdge := ℤ × ℕ) Prod.fst (fun mp ↦ mp.1 + (mp.2 : ℤ))
        (fun mp ↦ ℓ_seq mp.2) (fun mp ↦ hℓ_seq mp.2) Prod.fst := by rfl

@[simp] lemma filterMetricGraph1D_src (ℓ_seq : ℕ → ℝ) (hℓ_seq : ∀ p, 0 < ℓ_seq p) (mp : ℤ × ℕ) :
    (filterMetricGraph1D ℓ_seq hℓ_seq).src mp = mp.1 := by rfl

@[simp] lemma filterMetricGraph1D_tgt (ℓ_seq : ℕ → ℝ) (hℓ_seq : ∀ p, 0 < ℓ_seq p) (mp : ℤ × ℕ) :
    (filterMetricGraph1D ℓ_seq hℓ_seq).tgt mp = mp.1 + (mp.2 : ℤ) := by rfl

@[simp] lemma filterMetricGraph1D_edgeLen (ℓ_seq : ℕ → ℝ) (hℓ_seq : ∀ p, 0 < ℓ_seq p)
    (mp : ℤ × ℕ) :
    (filterMetricGraph1D ℓ_seq hℓ_seq).edgeLen mp = ℓ_seq mp.2 := by rfl

@[simp] lemma filterMetricGraph1D_rayOrigin (ℓ_seq : ℕ → ℝ) (hℓ_seq : ∀ p, 0 < ℓ_seq p)
    (r : ℤ × Bool) :
    (filterMetricGraph1D ℓ_seq hℓ_seq).rayOrigin r = r.1 := by rfl

/-- Periodic 1D waveguide filter metric multigraph restricted to a subset $S \subseteq \mathbb{N}$
of active connection orders (`MetricGraph ℤ (ℤ × S) (ℤ × Bool)`), with vertices $m \in \mathbb{Z}$,
internal bonds $(m, p)$ ($p \in S$) from $m$ to $m + p$ of length $\ell_p > 0$, and left/right
external leads at each vertex. -/
def supportFilterMetricGraph1D (S : Set ℕ) (ℓ_seq : S → ℝ) (hℓ_seq : ∀ p : S, 0 < ℓ_seq p) :
    MetricGraph ℤ (ℤ × S) (ℤ × Bool) :=
  MetricGraph.ofEdgeLen Prod.fst (fun mp ↦ mp.1 + (mp.2.1 : ℤ))
    (fun mp ↦ ℓ_seq mp.2) (fun mp ↦ hℓ_seq mp.2) Prod.fst

lemma supportFilterMetricGraph1D_def (S : Set ℕ) (ℓ_seq : S → ℝ)
    (hℓ_seq : ∀ p : S, 0 < ℓ_seq p) :
    supportFilterMetricGraph1D S ℓ_seq hℓ_seq =
      MetricGraph.ofEdgeLen (BEdge := ℤ × S) Prod.fst (fun mp ↦ mp.1 + (mp.2.1 : ℤ))
        (fun mp ↦ ℓ_seq mp.2) (fun mp ↦ hℓ_seq mp.2) Prod.fst := by rfl

@[simp] lemma supportFilterMetricGraph1D_src (S : Set ℕ) (ℓ_seq : S → ℝ)
    (hℓ_seq : ∀ p : S, 0 < ℓ_seq p) (mp : ℤ × S) :
    (supportFilterMetricGraph1D S ℓ_seq hℓ_seq).src mp = mp.1 := by rfl

@[simp] lemma supportFilterMetricGraph1D_tgt (S : Set ℕ) (ℓ_seq : S → ℝ)
    (hℓ_seq : ∀ p : S, 0 < ℓ_seq p) (mp : ℤ × S) :
    (supportFilterMetricGraph1D S ℓ_seq hℓ_seq).tgt mp = mp.1 + (mp.2.1 : ℤ) := by rfl

@[simp] lemma supportFilterMetricGraph1D_edgeLen (S : Set ℕ) (ℓ_seq : S → ℝ)
    (hℓ_seq : ∀ p : S, 0 < ℓ_seq p) (mp : ℤ × S) :
    (supportFilterMetricGraph1D S ℓ_seq hℓ_seq).edgeLen mp = ℓ_seq mp.2 := by rfl

@[simp] lemma supportFilterMetricGraph1D_rayOrigin (S : Set ℕ) (ℓ_seq : S → ℝ)
    (hℓ_seq : ∀ p : S, 0 < ℓ_seq p) (r : ℤ × Bool) :
    (supportFilterMetricGraph1D S ℓ_seq hℓ_seq).rayOrigin r = r.1 := by rfl

end FilterMetricGraph1D

section FourierExpansion1D

/-- Zeroth 1D Fourier cosine coefficient
$a_0 = \frac{\ell}{2\pi} \int_{-\pi/\ell}^{\pi/\ell} F(k_y)\,dk_y$ on $[-\pi/\ell, \pi/\ell]$. -/
noncomputable def fourierCosZero1D (ℓ : ℝ) (F : ℝ → ℝ) : ℝ :=
  (ℓ / (2 * Real.pi)) * ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), F ky

lemma fourierCosZero1D_def (ℓ : ℝ) (F : ℝ → ℝ) :
    fourierCosZero1D ℓ F =
      (ℓ / (2 * Real.pi)) * ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), F ky := by rfl

/-- $p$-th 1D Fourier cosine coefficient
$a_p = \frac{\ell}{\pi} \int_{-\pi/\ell}^{\pi/\ell} F(k_y)\cos(k_y p \ell)\,dk_y$ on
$[-\pi/\ell, \pi/\ell]$. -/
noncomputable def fourierCos1D (ℓ : ℝ) (F : ℝ → ℝ) (p : ℕ) : ℝ :=
  (ℓ / Real.pi) * ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), F ky * Real.cos (ky * p * ℓ)

lemma fourierCos1D_def (ℓ : ℝ) (F : ℝ → ℝ) (p : ℕ) :
    fourierCos1D ℓ F p =
      (ℓ / Real.pi) * ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), F ky * Real.cos (ky * p * ℓ) := by
  rfl

/-- $p$-th 1D Fourier sine coefficient
$b_p = \frac{\ell}{\pi} \int_{-\pi/\ell}^{\pi/\ell} F(k_y)\sin(k_y p \ell)\,dk_y$ on
$[-\pi/\ell, \pi/\ell]$. -/
noncomputable def fourierSin1D (ℓ : ℝ) (F : ℝ → ℝ) (p : ℕ) : ℝ :=
  (ℓ / Real.pi) * ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), F ky * Real.sin (ky * p * ℓ)

lemma fourierSin1D_def (ℓ : ℝ) (F : ℝ → ℝ) (p : ℕ) :
    fourierSin1D ℓ F p =
      (ℓ / Real.pi) * ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), F ky * Real.sin (ky * p * ℓ) := by
  rfl

private lemma circleLift1D_periodic (ℓ : ℝ) (F : ℝ → ℝ)
    (hper : ∀ ky, F (ky + 2 * Real.pi / ℓ) = F ky) :
    Function.Periodic (fun ky : ℝ ↦ (F ky : ℂ)) (2 * Real.pi / ℓ) := by
  intro ky; dsimp only; rw [hper ky]

private noncomputable def circleLift1D (ℓ : ℝ) (F : ℝ → ℝ)
    (hcont : Continuous F) (hper : ∀ ky, F (ky + 2 * Real.pi / ℓ) = F ky) :
    C(AddCircle (2 * Real.pi / ℓ), ℂ) where
  toFun := Function.Periodic.lift (circleLift1D_periodic ℓ F hper)
  continuous_toFun := by
    have hq : Topology.IsQuotientMap (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi / ℓ)) :=
      QuotientAddGroup.isOpenMap_coe.isQuotientMap (by fun_prop) QuotientAddGroup.mk_surjective
    rw [hq.continuous_iff]
    have hcomp : Function.Periodic.lift (circleLift1D_periodic ℓ F hper) ∘
        (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi / ℓ)) = fun ky : ℝ ↦ (F ky : ℂ) := by
      ext ky; simp [Function.Periodic.lift_coe]
    rw [hcomp]; exact Complex.continuous_ofReal.comp hcont

private lemma circleLift1D_apply_coe (ℓ : ℝ) (F : ℝ → ℝ)
    (hcont : Continuous F) (hper : ∀ ky, F (ky + 2 * Real.pi / ℓ) = F ky) (ky : ℝ) :
    circleLift1D ℓ F hcont hper (ky : AddCircle (2 * Real.pi / ℓ)) = (F ky : ℂ) := by
  simp [circleLift1D, Function.Periodic.lift_coe]

private def equivIntHalf1D : Unit ⊕ ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl p) => (p + 1 : ℕ)
    | Sum.inr (Sum.inr p) => -((p + 1 : ℕ) : ℤ)
  invFun n :=
    if n = 0 then Sum.inl ()
    else if 0 < n then Sum.inr (Sum.inl (n.natAbs - 1))
    else Sum.inr (Sum.inr (n.natAbs - 1))
  left_inv x := by
    rcases x with ⟨⟩ | ⟨p | p⟩
    · simp
    · dsimp only; split_ifs with h0 hpos
      · push_cast at h0; omega
      · rw [Int.natAbs_natCast]; congr 2
      · push_cast at hpos; omega
    · dsimp only; split_ifs with h0 hpos
      · push_cast at h0; omega
      · push_cast at hpos; omega
      · rw [Int.natAbs_neg, Int.natAbs_natCast]; congr 2
  right_inv n := by dsimp only; split_ifs with h0 hpos <;> dsimp only <;> omega

private lemma fourier_addCircle_coe (ℓ : ℝ) (hℓ : 0 < ℓ) (n : ℤ) (ky : ℝ) :
    @fourier (2 * Real.pi / ℓ) n (ky : AddCircle (2 * Real.pi / ℓ)) =
      Complex.exp (I * (ky * n * ℓ)) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hℓC : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
  push_cast; field_simp [hpi, hℓC]

private lemma fourierCoeff_circleLift1D_eq (ℓ : ℝ) (F : ℝ → ℝ) (hℓ : 0 < ℓ)
    [Fact (0 < 2 * Real.pi / ℓ)] (hcont : Continuous F)
    (hper : ∀ ky, F (ky + 2 * Real.pi / ℓ) = F ky) (n : ℤ) :
    fourierCoeff (circleLift1D ℓ F hcont hper) n =
      ((ℓ / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ),
          (F ky : ℂ) * Complex.exp (-I * (ky * n * ℓ)) := by
  let f := circleLift1D ℓ F hcont hper
  rw [fourierCoeff_eq_intervalIntegral f n (-Real.pi / ℓ)]
  have hb : -Real.pi / ℓ + 2 * Real.pi / ℓ = Real.pi / ℓ := by ring
  have hinv : (1 / (2 * Real.pi / ℓ) : ℝ) = ℓ / (2 * Real.pi) := by field_simp [hℓ.ne']
  rw [hb, hinv, Complex.real_smul]; congr 1
  refine intervalIntegral.integral_congr fun ky _ ↦ ?_
  rw [fourier_addCircle_coe ℓ hℓ (-n) ky, smul_eq_mul, mul_comm]
  dsimp only [f]; rw [circleLift1D_apply_coe]; congr 2; push_cast; ring

private lemma fourier1D_re_im_coeff (ℓ : ℝ) (F : ℝ → ℝ) (hℓ : 0 < ℓ)
    [Fact (0 < 2 * Real.pi / ℓ)] (hcont : Continuous F)
    (hper : ∀ ky, F (ky + 2 * Real.pi / ℓ) = F ky) (n : ℤ) :
    (fourierCoeff (circleLift1D ℓ F hcont hper) n).re =
      (ℓ / (2 * Real.pi)) *
        ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), F ky * Real.cos (ky * n * ℓ) ∧
    (fourierCoeff (circleLift1D ℓ F hcont hper) n).im =
      -(ℓ / (2 * Real.pi)) *
        ∫ ky in (-Real.pi / ℓ)..(Real.pi / ℓ), F ky * Real.sin (ky * n * ℓ) := by
  rw [fourierCoeff_circleLift1D_eq ℓ F hℓ hcont hper n]
  let g : ℝ → ℂ := fun ky ↦ (F ky : ℂ) * Complex.exp (-I * (ky * n * ℓ))
  have hint : IntervalIntegrable g volume (-Real.pi / ℓ) (Real.pi / ℓ) :=
    ((Complex.continuous_ofReal.comp hcont).mul
      (by fun_prop : Continuous fun ky : ℝ ↦ Complex.exp (-I * (ky * n * ℓ)))).intervalIntegrable
      _ _
  have hg_re (ky : ℝ) : (g ky).re = F ky * Real.cos (ky * n * ℓ) := by
    dsimp only [g]
    rw [show -I * ((ky : ℂ) * n * ℓ) = ((-(ky * n * ℓ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul, Real.cos_neg]
  have hg_im (ky : ℝ) : (g ky).im = -(F ky * Real.sin (ky * n * ℓ)) := by
    dsimp only [g]
    rw [show -I * ((ky : ℂ) * n * ℓ) = ((-(ky * n * ℓ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
      zero_mul, Real.sin_neg, mul_neg]
  refine ⟨?_, ?_⟩
  · rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hint]
    congr 1; exact intervalIntegral.integral_congr fun ky _ ↦ hg_re ky
  · rw [Complex.im_ofReal_mul, ← Complex.imCLM_apply,
      ← Complex.imCLM.intervalIntegral_comp_comm hint, neg_mul, ← mul_neg]
    congr 1; rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun ky _ ↦ hg_im ky

private lemma fourierCosZero1D_eq_fourierCoeff (ℓ : ℝ) (F : ℝ → ℝ) (hℓ : 0 < ℓ)
    [Fact (0 < 2 * Real.pi / ℓ)] (hcont : Continuous F)
    (hper : ∀ ky, F (ky + 2 * Real.pi / ℓ) = F ky) :
    (fourierCoeff (circleLift1D ℓ F hcont hper) 0).re = fourierCosZero1D ℓ F := by
  rw [(fourier1D_re_im_coeff ℓ F hℓ hcont hper 0).1, fourierCosZero1D_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]

private lemma fourierCoeff_nat_eq (ℓ : ℝ) (F : ℝ → ℝ) (hℓ : 0 < ℓ)
    [Fact (0 < 2 * Real.pi / ℓ)] (hcont : Continuous F)
    (hper : ∀ ky, F (ky + 2 * Real.pi / ℓ) = F ky) (p : ℕ) :
    fourierCoeff (circleLift1D ℓ F hcont hper) p =
      (1 / 2 : ℂ) * (fourierCos1D ℓ F p : ℂ) -
        ((1 / 2 : ℂ) * I) * (fourierSin1D ℓ F p : ℂ) ∧
    fourierCoeff (circleLift1D ℓ F hcont hper) (-p) =
      (1 / 2 : ℂ) * (fourierCos1D ℓ F p : ℂ) +
        ((1 / 2 : ℂ) * I) * (fourierSin1D ℓ F p : ℂ) := by
  have h1 := fourier1D_re_im_coeff ℓ F hℓ hcont hper p
  have h2 := fourier1D_re_im_coeff ℓ F hℓ hcont hper (-p)
  have h1_re : (fourierCoeff (circleLift1D ℓ F hcont hper) p).re =
      (1 / 2) * fourierCos1D ℓ F p := by rw [h1.1, fourierCos1D_def]; push_cast; ring
  have h1_im : (fourierCoeff (circleLift1D ℓ F hcont hper) p).im =
      -(1 / 2) * fourierSin1D ℓ F p := by rw [h1.2, fourierSin1D_def]; push_cast; ring
  have h2_re : (fourierCoeff (circleLift1D ℓ F hcont hper) (-p)).re =
      (1 / 2) * fourierCos1D ℓ F p := by
    rw [h2.1, fourierCos1D_def]
    have hfn : (fun ky' : ℝ ↦ F ky' * Real.cos (ky' * ((-p : ℤ) : ℝ) * ℓ)) =
        (fun ky' : ℝ ↦ F ky' * Real.cos (ky' * (p : ℝ) * ℓ)) := by
      ext ky'
      rw [show ky' * ((-p : ℤ) : ℝ) * ℓ = -(ky' * (p : ℝ) * ℓ) by push_cast; ring, Real.cos_neg]
    rw [hfn]; ring
  have h2_im : (fourierCoeff (circleLift1D ℓ F hcont hper) (-p)).im =
      (1 / 2) * fourierSin1D ℓ F p := by
    rw [h2.2, fourierSin1D_def]
    have hfn : (fun ky' : ℝ ↦ F ky' * Real.sin (ky' * ((-p : ℤ) : ℝ) * ℓ)) =
        (fun ky' : ℝ ↦ -(F ky' * Real.sin (ky' * (p : ℝ) * ℓ))) := by
      ext ky'
      rw [show ky' * ((-p : ℤ) : ℝ) * ℓ = -(ky' * (p : ℝ) * ℓ) by push_cast; ring,
        Real.sin_neg, mul_neg]
    rw [hfn, intervalIntegral.integral_neg]; ring
  refine ⟨?_, ?_⟩
  · rw [← Complex.re_add_im (fourierCoeff (circleLift1D ℓ F hcont hper) p), h1_re, h1_im]
    push_cast; ring
  · rw [← Complex.re_add_im (fourierCoeff (circleLift1D ℓ F hcont hper) (-p)), h2_re, h2_im]
    push_cast; ring

private lemma summable_fourierCoeff_of_cos_sin (ℓ : ℝ) (F : ℝ → ℝ) (hℓ : 0 < ℓ)
    [Fact (0 < 2 * Real.pi / ℓ)] (hcont : Continuous F)
    (hper : ∀ ky, F (ky + 2 * Real.pi / ℓ) = F ky)
    (hsumm_cos : Summable (fun p : ℕ ↦ fourierCos1D ℓ F (p + 1)))
    (hsumm_sin : Summable (fun p : ℕ ↦ fourierSin1D ℓ F (p + 1))) :
    Summable (fourierCoeff (circleLift1D ℓ F hcont hper)) := by
  let f := circleLift1D ℓ F hcont hper
  rw [← equivIntHalf1D.summable_iff]
  have hcosC := (Complex.ofRealCLM.summable hsumm_cos).mul_left (1 / 2 : ℂ)
  have hsinC := (Complex.ofRealCLM.summable hsumm_sin).mul_left ((1 / 2 : ℂ) * I)
  have hpos : Summable (fun p : ℕ ↦ (fourierCoeff f ∘ equivIntHalf1D) (Sum.inr (Sum.inl p))) :=
    (hcosC.sub hsinC).congr fun p ↦ (fourierCoeff_nat_eq ℓ F hℓ hcont hper (p + 1)).1.symm
  have hneg : Summable (fun p : ℕ ↦ (fourierCoeff f ∘ equivIntHalf1D) (Sum.inr (Sum.inr p))) :=
    (hcosC.add hsinC).congr fun p ↦ (fourierCoeff_nat_eq ℓ F hℓ hcont hper (p + 1)).2.symm
  exact ((hasSum_unique (f := fun u : Unit ↦
    (fourierCoeff f ∘ equivIntHalf1D) (Sum.inl u))).sum (hpos.hasSum.sum hneg.hasSum)).summable

private lemma paired_mode1D_re_eq (ℓ : ℝ) (F : ℝ → ℝ) (hℓ : 0 < ℓ)
    [Fact (0 < 2 * Real.pi / ℓ)] (hcont : Continuous F)
    (hper : ∀ ky, F (ky + 2 * Real.pi / ℓ) = F ky) (ky : ℝ) (p : ℕ) :
    (fourierCoeff (circleLift1D ℓ F hcont hper) p •
        @fourier (2 * Real.pi / ℓ) p (ky : AddCircle (2 * Real.pi / ℓ)) +
      fourierCoeff (circleLift1D ℓ F hcont hper) (-p) •
        @fourier (2 * Real.pi / ℓ) (-p) (ky : AddCircle (2 * Real.pi / ℓ))).re =
    fourierCos1D ℓ F p * Real.cos (ky * p * ℓ) +
      fourierSin1D ℓ F p * Real.sin (ky * p * ℓ) := by
  obtain ⟨hc1, hc2⟩ := fourierCoeff_nat_eq ℓ F hℓ hcont hper p
  have hexp1 : Complex.exp (I * (ky * ((p : ℤ) : ℂ) * ℓ)) =
      (Real.cos (ky * p * ℓ) : ℂ) + (Real.sin (ky * p * ℓ) : ℂ) * I := by
    rw [show (I * (ky * ((p : ℤ) : ℂ) * ℓ) : ℂ) = ((ky * p * ℓ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp2 : Complex.exp (I * (ky * ((-p : ℤ) : ℂ) * ℓ)) =
      (Real.cos (-(ky * p * ℓ)) : ℂ) + (Real.sin (-(ky * p * ℓ)) : ℂ) * I := by
    rw [show (I * (ky * ((-p : ℤ) : ℂ) * ℓ) : ℂ) = ((-(ky * p * ℓ) : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp only [Complex.add_re, smul_eq_mul, fourier_addCircle_coe ℓ hℓ, hc1, hc2, hexp1, hexp2]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

private lemma hasSum_pair_int1D (term : ℤ → ℂ) (S : ℂ) (hsum : HasSum term S) :
    HasSum (fun p : ℕ ↦ term (p + 1 : ℕ) + term (-((p + 1 : ℕ) : ℤ))) (S - term 0) := by
  have hsum_split : HasSum (term ∘ equivIntHalf1D) S := equivIntHalf1D.hasSum_iff.mpr hsum
  have hsumm_inr : Summable ((term ∘ equivIntHalf1D) ∘ Sum.inr) :=
    hsum_split.summable.comp_injective Sum.inr_injective
  have hpos := (hsumm_inr.comp_injective Sum.inl_injective).hasSum
  have hneg := (hsumm_inr.comp_injective Sum.inr_injective).hasSum
  have h0 : HasSum (fun u : Unit ↦ (term ∘ equivIntHalf1D) (Sum.inl u)) (term 0) :=
    hasSum_unique (f := fun u : Unit ↦ (term ∘ equivIntHalf1D) (Sum.inl u))
  have heq : S = term 0 + (_ + _) := hsum_split.unique (h0.sum (hpos.sum hneg))
  rw [← eq_sub_of_add_eq' heq.symm]
  exact (hpos.add hneg).congr_fun fun _ ↦ rfl

/-- Pointwise 1D trigonometric Fourier expansion over $p \ge 1$ for any continuous
$2\pi/\ell$-periodic function $F : \mathbb{R} \to \mathbb{R}$ whose cosine and sine Fourier
coefficients are summable. -/
theorem hasSum_fourier1D_of_summable (ℓ : ℝ) (F : ℝ → ℝ) (hℓ : 0 < ℓ)
    (hcont : Continuous F)
    (hper : ∀ ky, F (ky + 2 * Real.pi / ℓ) = F ky)
    (hsumm_cos : Summable (fun p : ℕ ↦ fourierCos1D ℓ F (p + 1)))
    (hsumm_sin : Summable (fun p : ℕ ↦ fourierSin1D ℓ F (p + 1)))
    (ky : ℝ) :
    HasSum (fun p : ℕ ↦
      fourierCos1D ℓ F (p + 1) * Real.cos (ky * (p + 1 : ℕ) * ℓ) +
        fourierSin1D ℓ F (p + 1) * Real.sin (ky * (p + 1 : ℕ) * ℓ))
      (F ky - fourierCosZero1D ℓ F) := by
  let _ : Fact (0 < 2 * Real.pi / ℓ) := ⟨div_pos (mul_pos zero_lt_two Real.pi_pos) hℓ⟩
  have hsummable := summable_fourierCoeff_of_cos_sin ℓ F hℓ hcont hper hsumm_cos hsumm_sin
  let f := circleLift1D ℓ F hcont hper
  let x : AddCircle (2 * Real.pi / ℓ) := (ky : AddCircle (2 * Real.pi / ℓ))
  have hsum_all := has_pointwise_sum_fourier_series_of_summable hsummable x
  have hsum_paired_c := hasSum_pair_int1D
    (fun n : ℤ ↦ fourierCoeff f n • @fourier (2 * Real.pi / ℓ) n x) (f x) hsum_all
  have hsum_paired_re := Complex.reCLM.hasSum hsum_paired_c
  have htarget_re : Complex.reCLM (f x -
      fourierCoeff f 0 • @fourier (2 * Real.pi / ℓ) 0 x) =
      F ky - fourierCosZero1D ℓ F := by
    simp only [Complex.reCLM_apply, map_sub, fourier_zero, smul_eq_mul, mul_one]
    have hfx : (f x).re = F ky := by dsimp only [f, x]; rw [circleLift1D_apply_coe]; simp
    rw [hfx, fourierCosZero1D_eq_fourierCoeff ℓ F hℓ hcont hper]
  rw [htarget_re] at hsum_paired_re
  exact hsum_paired_re.congr_fun fun p ↦
    (paired_mode1D_re_eq ℓ F hℓ hcont hper ky (p + 1)).symm

end FourierExpansion1D

section PoissonFourier1D

/-- 1D Poisson kernel reactance $F(k_y) = 3 / (5 - 4 \cos(k_y \ell))$ at radius $r = 1/2$. -/
noncomputable def poissonReactance1D (ℓ ky : ℝ) : ℝ :=
  3 / (5 - 4 * Real.cos (ky * ℓ))

lemma poissonReactance1D_def (ℓ ky : ℝ) :
    poissonReactance1D ℓ ky = 3 / (5 - 4 * Real.cos (ky * ℓ)) := by rfl

private def natSumNatEquivInt1D : ℕ ⊕ ℕ ≃ ℤ where
  toFun | Sum.inl m => Int.ofNat m | Sum.inr m => Int.negSucc m
  invFun | Int.ofNat m => Sum.inl m | Int.negSucc m => Sum.inr m
  left_inv x := by rcases x with _ | _ <;> rfl
  right_inv n := by rcases n with _ | _ <;> rfl

private lemma summable_inv_two_pow_natAbs1D : Summable (fun n : ℤ ↦ (2⁻¹ : ℝ) ^ n.natAbs) := by
  rw [← natSumNatEquivInt1D.summable_iff]
  have hg : HasSum (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ m) (1 - 2⁻¹)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : HasSum (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ (natSumNatEquivInt1D (Sum.inr m)).natAbs)
      ((2⁻¹ : ℝ) * (1 - 2⁻¹)⁻¹) :=
    (hg.mul_left (2⁻¹ : ℝ)).congr_fun fun m ↦ pow_succ' _ _
  exact (hg.sum h2).summable

private lemma tsum_poisson_kernel1D (θ : ℝ) :
    (∑' n : ℤ, (((2⁻¹ : ℝ) ^ n.natAbs : ℝ) : ℂ) * Complex.exp (I * ((n : ℂ) * (θ : ℂ)))) =
      ((3 / (5 - 4 * Real.cos θ) : ℝ) : ℂ) := by
  let term : ℤ → ℂ := fun n ↦
    (((2⁻¹ : ℝ) ^ n.natAbs : ℝ) : ℂ) * Complex.exp (I * ((n : ℂ) * (θ : ℂ)))
  set w : ℂ := Complex.exp (I * (θ : ℂ))
  set winv : ℂ := Complex.exp (-I * (θ : ℂ))
  have hw_norm : ‖(2⁻¹ : ℂ) * w‖ < 1 := by
    rw [norm_mul, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num),
      show w = Complex.exp ((θ : ℂ) * I) by dsimp [w]; ring_nf, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hwinv_norm : ‖(2⁻¹ : ℂ) * winv‖ < 1 := by
    rw [norm_mul, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num),
      show winv = Complex.exp (((-θ : ℝ) : ℂ) * I) by dsimp [winv]; push_cast; ring_nf,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hpos : HasSum ((term ∘ natSumNatEquivInt1D) ∘ Sum.inl) (1 - (2⁻¹ : ℂ) * w)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hw_norm).congr_fun fun m ↦ by
      change (((2⁻¹ : ℝ) ^ m : ℝ) : ℂ) * Complex.exp (I * ((m : ℂ) * (θ : ℂ))) =
        ((2⁻¹ : ℂ) * w) ^ m
      dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hneg : HasSum ((term ∘ natSumNatEquivInt1D) ∘ Sum.inr)
      (((2⁻¹ : ℂ) * winv) * (1 - (2⁻¹ : ℂ) * winv)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one hwinv_norm).mul_left ((2⁻¹ : ℂ) * winv)).congr_fun fun m ↦ by
      change (((2⁻¹ : ℝ) ^ (m + 1) : ℝ) : ℂ) *
        Complex.exp (I * ((Int.negSucc m : ℂ) * (θ : ℂ))) =
        ((2⁻¹ : ℂ) * winv) * ((2⁻¹ : ℂ) * winv) ^ m
      have hns : (Int.negSucc m : ℂ) = -((m : ℂ) + 1) := by push_cast; rfl
      dsimp only [winv]; rw [hns, ← pow_succ', mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hsum_all :
      HasSum term ((1 - (2⁻¹ : ℂ) * w)⁻¹ + ((2⁻¹ : ℂ) * winv) * (1 - (2⁻¹ : ℂ) * winv)⁻¹) :=
    natSumNatEquivInt1D.hasSum_iff.mp (hpos.sum hneg)
  change (∑' n : ℤ, term n) = _
  rw [hsum_all.tsum_eq]
  have hd1 : 1 - (2⁻¹ : ℂ) * w ≠ 0 := fun h ↦ by
    have : ‖(2⁻¹ : ℂ) * w‖ = 1 := by rw [← eq_of_sub_eq_zero h, norm_one]
    linarith
  have hd2 : 1 - (2⁻¹ : ℂ) * winv ≠ 0 := fun h ↦ by
    have : ‖(2⁻¹ : ℂ) * winv‖ = 1 := by rw [← eq_of_sub_eq_zero h, norm_one]
    linarith
  have hd1' : 2 - w ≠ 0 := fun h ↦ hd1 (by linear_combination (2⁻¹ : ℂ) * h)
  have hd2' : 2 - winv ≠ 0 := fun h ↦ hd2 (by linear_combination (2⁻¹ : ℂ) * h)
  have hww : w * winv = 1 := by
    dsimp [w, winv]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hwcos : w + winv = 2 * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; dsimp [w, winv]
    rw [show (θ : ℂ) * I = I * (θ : ℂ) by ring, show -(θ : ℂ) * I = -I * (θ : ℂ) by ring]; ring
  have hcomb : (1 - (2⁻¹ : ℂ) * w)⁻¹ + ((2⁻¹ : ℂ) * winv) * (1 - (2⁻¹ : ℂ) * winv)⁻¹ =
      (4 - w * winv) / ((2 - w) * (2 - winv)) := by
    field_simp [hd1, hd2, hd1', hd2']
    ring
  have hnum : (4 : ℂ) - w * winv = 3 := by rw [hww]; norm_num
  have hden_eq : (2 - w) * (2 - winv) = 5 - 4 * (Real.cos θ : ℂ) := by
    linear_combination -2 * hwcos + hww
  rw [hcomb, hnum, hden_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Continuity of `poissonReactance1D ℓ` on $\mathbb{R}$. -/
theorem continuous_poissonReactance1D (ℓ : ℝ) : Continuous (poissonReactance1D ℓ) := by
  have hden : ∀ ky : ℝ, 5 - 4 * Real.cos (ky * ℓ) ≠ 0 := fun ky ↦ by
    linarith [Real.cos_le_one (ky * ℓ)]
  change Continuous (fun ky : ℝ ↦ 3 / (5 - 4 * Real.cos (ky * ℓ)))
  exact continuous_const.div (by fun_prop) hden

/-- Periodicity of `poissonReactance1D ℓ` with period $2\pi / \ell$ when $\ell \neq 0$. -/
theorem periodic_poissonReactance1D {ℓ : ℝ} (hℓ : ℓ ≠ 0) (ky : ℝ) :
    poissonReactance1D ℓ (ky + 2 * Real.pi / ℓ) = poissonReactance1D ℓ ky := by
  rw [poissonReactance1D_def, poissonReactance1D_def,
    show (ky + 2 * Real.pi / ℓ) * ℓ = ky * ℓ + 2 * Real.pi by field_simp [hℓ],
    Real.cos_add_two_pi]

/-- Exact 1D Fourier coefficients of `poissonReactance1D ℓ` for $\ell > 0$:
$a_0 = 1$, $a_{p+1} = 2 \cdot 2^{-(p+1)}$, and $b_{p+1} = 0$ for all $p \in \mathbb{N}$. -/
theorem fourier_poissonReactance1D {ℓ : ℝ} (hℓ : 0 < ℓ) :
    fourierCosZero1D ℓ (poissonReactance1D ℓ) = 1 ∧
    (∀ p : ℕ, fourierCos1D ℓ (poissonReactance1D ℓ) (p + 1) = 2 * (2⁻¹ : ℝ) ^ (p + 1)) ∧
    (∀ p : ℕ, fourierSin1D ℓ (poissonReactance1D ℓ) (p + 1) = 0) := by
  let _ : Fact (0 < 2 * Real.pi / ℓ) := ⟨div_pos (mul_pos zero_lt_two Real.pi_pos) hℓ⟩
  have hcont := continuous_poissonReactance1D ℓ
  have hper := periodic_poissonReactance1D hℓ.ne'
  let f := circleLift1D ℓ (poissonReactance1D ℓ) hcont hper
  let c : ℤ → ℂ := fun n ↦ (((2⁻¹ : ℝ) ^ n.natAbs : ℝ) : ℂ)
  have hc : Summable (fun n : ℤ ↦ ‖c n‖) :=
    summable_inv_two_pow_natAbs1D.congr fun n ↦ by
      simp only [c, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ _)]
  have hf_eq : (⇑f : AddCircle (2 * Real.pi / ℓ) → ℂ) =
      fun x ↦ ∑' n : ℤ, @fourier (2 * Real.pi / ℓ) n x • c n := by
    funext x
    rcases QuotientAddGroup.mk_surjective x with ⟨ky, rfl⟩
    dsimp only [f]
    rw [circleLift1D_apply_coe, poissonReactance1D_def, ← tsum_poisson_kernel1D (ky * ℓ)]
    refine tsum_congr fun n ↦ ?_
    rw [fourier_addCircle_coe ℓ hℓ n ky, smul_eq_mul, mul_comm]
    dsimp only [c]; congr 2; push_cast; ring
  have hcoeff : ∀ n : ℤ, fourierCoeff (⇑f) n = c n := fun n ↦ by
    have hm := congrFun (fourierCoeff_tsum_fourier_smul (T := 2 * Real.pi / ℓ) hc) n
    rwa [← hf_eq] at hm
  refine ⟨?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [← fourierCosZero1D_eq_fourierCoeff ℓ (poissonReactance1D ℓ) hℓ hcont hper, hcoeff 0]
    simp [c]
  · have hre := congrArg Complex.re
      (fourierCoeff_nat_eq ℓ (poissonReactance1D ℓ) hℓ hcont hper (p + 1)).1
    rw [hcoeff (p + 1 : ℕ)] at hre
    simp only [c, Int.natAbs_natCast, Complex.ofReal_re, Complex.sub_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre
    linarith
  · have him := congrArg Complex.im
      (fourierCoeff_nat_eq ℓ (poissonReactance1D ℓ) hℓ hcont hper (p + 1)).1
    rw [hcoeff (p + 1 : ℕ)] at him
    simp only [c, Int.natAbs_natCast, Complex.ofReal_im, Complex.sub_im, Complex.mul_im,
      Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im] at him
    linarith

end PoissonFourier1D

end Papers.arxiv_2606_23645
