module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18804.ExamplesMulti

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 5.2 Spacecraft FMS Realization, Kronecker OCF, and Theorem 3 Specialization

Continuation of Section 5.2 of `arXiv:2608.18804v1`:

- Smooth extension `spacecraftSmoothB` realizing `IsFullyMeasuredMultiOutput 3 2` on regular
  orbital subdomains (`spacecraftSafeOrbitalDomain R_e δ` and `spacecraftStarDomain R_e δ`).
- Explicit Kronecker OCF pushforward (`spacecraftP_kroneckerOcf_pushforward`,
  `FMCF_arXiv.tex:890--893`).
- Bridge identities (`spacecraftObserverVectorField_eq_multiObserverVectorField`,
  `spacecraftFmsToOcfCoord_eq_multiFmsToOcfCoord`), specialization of Theorem 3 and Appendix C
  (`spacecraftP_star_thm3_and_ocf`), and multi-output observer error dynamics cancellation
  (`multiOcf_observer_error_dynamics`, `FMCF_arXiv.tex:892`).

## Source correspondence

- `FMCF_arXiv.tex` §5.2 (`(886)`--`(893)`). See `ErrataCounterexamples.lean` and `README.md`
  (`## Formalization Notes`) for compiling counterexamples to `(888)`--`(890)`, `(663)`, and
  `(1128)`.
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix

private lemma contDiff_coord_fin_ocf {n : ℕ} (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ x i) :=
  contDiff_pi.mp contDiff_id i

private lemma multiSectionEmbed32_odd_ocf (y : Fin 3 → ℝ) (i : Fin 6) (hi : i.val % 2 = 1) :
    multiSectionEmbed 3 2 (by decide) y i = 0 := by
  rw [multiSectionEmbed_apply]
  simp [hi]

/-! ### Smooth Realization of `IsFullyMeasuredMultiOutput` on Regular Orbital Domains -/

private noncomputable def smoothSqDist (δ : ℝ) (hδ : 0 < δ) (u : ℝ) : ℝ :=
  let b : ContDiffBump (0 : ℝ) :=
    ⟨δ ^ 2 / 2, δ ^ 2, by positivity, by linarith [sq_pos_of_pos hδ]⟩
  u + b u * (δ ^ 2 - u)

private lemma smoothSqDist_contDiff (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (smoothSqDist δ hδ) := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨δ ^ 2 / 2, δ ^ 2, by positivity, by linarith [sq_pos_of_pos hδ]⟩
  have hfn : smoothSqDist δ hδ = fun u : ℝ ↦ u + b u * (δ ^ 2 - u) := by
    unfold smoothSqDist
    rfl
  rw [hfn]
  exact contDiff_id.add (b.contDiff.mul (contDiff_const.sub contDiff_id))

private lemma smoothSqDist_pos (δ : ℝ) (hδ : 0 < δ) {u : ℝ} (hu : 0 ≤ u) :
    0 < smoothSqDist δ hδ u := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨δ ^ 2 / 2, δ ^ 2, by positivity, by linarith [sq_pos_of_pos hδ]⟩
  unfold smoothSqDist
  dsimp only
  by_cases h1 : u ≤ δ ^ 2 / 2
  · have hmem : u ∈ Metric.closedBall (0 : ℝ) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hu]
      exact h1
    rw [b.one_of_mem_closedBall hmem]
    linarith [sq_pos_of_pos hδ]
  · by_cases h2 : u ≤ δ ^ 2
    · have hb_nonneg : 0 ≤ b u := b.nonneg
      have hdiff_nonneg : 0 ≤ δ ^ 2 - u := by linarith
      have hprod : 0 ≤ b u * (δ ^ 2 - u) := mul_nonneg hb_nonneg hdiff_nonneg
      linarith [sq_pos_of_pos hδ]
    · have hnot : u ∉ Function.support b := by
        rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hu]
        linarith
      rw [Function.notMem_support.mp hnot]
      linarith [sq_pos_of_pos hδ]

private lemma smoothSqDist_eq_of_gt (δ : ℝ) (hδ : 0 < δ) {u : ℝ} (hu : δ ^ 2 < u) :
    smoothSqDist δ hδ u = u := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨δ ^ 2 / 2, δ ^ 2, by positivity, by linarith [sq_pos_of_pos hδ]⟩
  unfold smoothSqDist
  dsimp only
  have hu_pos : 0 < u := lt_trans (sq_pos_of_pos hδ) hu
  have hnot : u ∉ Function.support b := by
    rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (le_of_lt hu_pos)]
    linarith
  rw [Function.notMem_support.mp hnot]
  ring

private noncomputable def spacecraftSmoothB (m G M R_e ω_n δ : ℝ) (hδ : 0 < δ)
    (k : Fin 3) (r : Fin 2) (y : Fin 3 → ℝ) : ℝ :=
  if r.val = 0 then
    let u := smoothSqDist δ hδ ((R_e + y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2)
    match k.val with
    | 0 => -(1 / m) * (G * M * ((y 0 + R_e) * u ^ (-(3 : ℝ) / 2) - 1 / R_e ^ 2) - ω_n ^ 2 * y 0)
    | 1 => -(1 / m) * (G * M * (y 1 * u ^ (-(3 : ℝ) / 2)) - ω_n ^ 2 * y 1)
    | _ => -(1 / m) * (G * M * (y 2 * u ^ (-(3 : ℝ) / 2)))
  else
    match k.val with
    | 0 => (2 * ω_n / m) * y 1
    | 1 => -(2 * ω_n / m) * y 0
    | _ => 0

private lemma spacecraftSmoothB_contDiff (m G M R_e ω_n δ : ℝ) (hδ : 0 < δ)
    (k : Fin 3) (r : Fin 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spacecraftSmoothB m G M R_e ω_n δ hδ k r) := by
  fin_cases r
  · have hrad : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : Fin 3 → ℝ ↦ (R_e + y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2) :=
      (((contDiff_const.add (contDiff_coord_fin_ocf 0)).pow 2).add
        ((contDiff_coord_fin_ocf 1).pow 2)).add ((contDiff_coord_fin_ocf 2).pow 2)
    have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : Fin 3 → ℝ ↦ smoothSqDist δ hδ ((R_e + y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2)) :=
      (smoothSqDist_contDiff δ hδ).comp hrad
    have hrpow : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : Fin 3 → ℝ ↦
          (smoothSqDist δ hδ ((R_e + y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2)) ^ (-(3 : ℝ) / 2)) :=
      hu.rpow_const_of_ne fun y ↦
        ne_of_gt (smoothSqDist_pos δ hδ (by positivity))
    fin_cases k
    · have hfn : spacecraftSmoothB m G M R_e ω_n δ hδ ⟨0, by decide⟩ ⟨0, by decide⟩ =
          fun y : Fin 3 → ℝ ↦
            -(1 / m) * (G * M * ((y 0 + R_e) *
              (smoothSqDist δ hδ ((R_e + y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2)) ^ (-(3 : ℝ) / 2) -
              1 / R_e ^ 2) - ω_n ^ 2 * y 0) := by
        unfold spacecraftSmoothB
        rfl
      rw [hfn]
      exact contDiff_const.mul ((contDiff_const.mul
        ((((contDiff_coord_fin_ocf 0).add contDiff_const).mul hrpow).sub contDiff_const)).sub
        (contDiff_const.mul (contDiff_coord_fin_ocf 0)))
    · have hfn : spacecraftSmoothB m G M R_e ω_n δ hδ ⟨1, by decide⟩ ⟨0, by decide⟩ =
          fun y : Fin 3 → ℝ ↦
            -(1 / m) * (G * M * (y 1 *
              (smoothSqDist δ hδ ((R_e + y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2)) ^ (-(3 : ℝ) / 2)) -
              ω_n ^ 2 * y 1) := by
        unfold spacecraftSmoothB
        rfl
      rw [hfn]
      exact contDiff_const.mul ((contDiff_const.mul ((contDiff_coord_fin_ocf 1).mul hrpow)).sub
        (contDiff_const.mul (contDiff_coord_fin_ocf 1)))
    · have hfn : spacecraftSmoothB m G M R_e ω_n δ hδ ⟨2, by decide⟩ ⟨0, by decide⟩ =
          fun y : Fin 3 → ℝ ↦
            -(1 / m) * (G * M * (y 2 *
              (smoothSqDist δ hδ ((R_e + y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2)) ^ (-(3 : ℝ) / 2))) := by
        unfold spacecraftSmoothB
        rfl
      rw [hfn]
      exact contDiff_const.mul (contDiff_const.mul ((contDiff_coord_fin_ocf 2).mul hrpow))
  · fin_cases k
    · have hfn : spacecraftSmoothB m G M R_e ω_n δ hδ ⟨0, by decide⟩ ⟨1, by decide⟩ =
          fun y : Fin 3 → ℝ ↦ (2 * ω_n / m) * y 1 := by
        unfold spacecraftSmoothB
        rfl
      rw [hfn]
      exact contDiff_const.mul (contDiff_coord_fin_ocf 1)
    · have hfn : spacecraftSmoothB m G M R_e ω_n δ hδ ⟨1, by decide⟩ ⟨1, by decide⟩ =
          fun y : Fin 3 → ℝ ↦ -(2 * ω_n / m) * y 0 := by
        unfold spacecraftSmoothB
        rfl
      rw [hfn]
      exact contDiff_const.mul (contDiff_coord_fin_ocf 0)
    · have hfn : spacecraftSmoothB m G M R_e ω_n δ hδ ⟨2, by decide⟩ ⟨1, by decide⟩ =
          fun _ : Fin 3 → ℝ ↦ 0 := by
        unfold spacecraftSmoothB
        rfl
      rw [hfn]
      exact contDiff_const

private lemma spacecraftSmoothB_eq_multiPascalHessianB_of_gt (m G M R_e ω_n δ : ℝ) (hδ : 0 < δ)
    (k : Fin 3) (r : Fin 2) {y : Fin 3 → ℝ}
    (hy : δ ^ 2 < (R_e + y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2) :
    spacecraftSmoothB m G M R_e ω_n δ hδ k r y =
      multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) k r y := by
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [multiPascalHessianB_spacecraftP_zero]
    have h0 : multiSectionEmbed 3 2 (by decide) y 0 = y 0 :=
      multiSectionEmbed_blockStart 3 2 (by decide) y 0
    have h2 : multiSectionEmbed 3 2 (by decide) y 2 = y 1 :=
      multiSectionEmbed_blockStart 3 2 (by decide) y 1
    have h4 : multiSectionEmbed 3 2 (by decide) y 4 = y 2 :=
      multiSectionEmbed_blockStart 3 2 (by decide) y 2
    have h1 : multiSectionEmbed 3 2 (by decide) y 1 = 0 :=
      multiSectionEmbed32_odd_ocf y 1 (by decide)
    have h3 : multiSectionEmbed 3 2 (by decide) y 3 = 0 :=
      multiSectionEmbed32_odd_ocf y 3 (by decide)
    have hu : smoothSqDist δ hδ ((R_e + y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2) =
        spacecraftRadiusSq R_e (multiSectionEmbed 3 2 (by decide) y) := by
      rw [smoothSqDist_eq_of_gt δ hδ hy]
      simp [spacecraftRadiusSq_apply, h0, h2, h4]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp only [spacecraftSmoothB, spacecraftP_zero, hu, h0, h3, Fin.val_zero, ↓reduceIte]
      ring
    · simp only [spacecraftSmoothB, spacecraftP_one, hu, h2, h1, Fin.val_zero, Fin.val_one,
        ↓reduceIte]
      ring
    · simp only [spacecraftSmoothB, spacecraftP_two, hu, h4, Fin.val_zero, Fin.val_two, ↓reduceIte]
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp [multiPascalHessianB_spacecraftP_one_zero, spacecraftSmoothB]
    · simp [multiPascalHessianB_spacecraftP_one_one, spacecraftSmoothB]
    · simp [multiPascalHessianB_spacecraftP_one_two, spacecraftSmoothB]

/-- **Section 5.2 multi-output FMS realization**: for any `0 < δ`, the spacecraft relative motion
system admits globally `C^∞` output-injection generators realizing `IsFullyMeasuredMultiOutput 3 2`
on `spacecraftSafeOrbitalDomain R_e δ = {x | δ² < r²}` (`FMCF_arXiv.tex` `(886)`--`(889)`). -/
theorem spacecraftP_isFullyMeasured_safe (m G M R_e ω_n : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsFullyMeasuredMultiOutput 3 2 (by decide) (spacecraftP m G M R_e ω_n)
      (spacecraftSafeOrbitalDomain R_e δ) := by
  rw [isFullyMeasuredMultiOutput_def]
  refine ⟨spacecraftSmoothB m G M R_e ω_n δ hδ,
    fun k r ↦ (spacecraftSmoothB_contDiff m G M R_e ω_n δ hδ k r).contDiffOn, ?_⟩
  intro k x hx
  rw [spacecraftP_fms_decomposition m G M R_e ω_n k x, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one]
  simp only [iterMultiTotalDeriv_zero]
  have hy : δ ^ 2 < (R_e + multiOutputProj 3 2 (by decide) x 0) ^ 2 +
      multiOutputProj 3 2 (by decide) x 1 ^ 2 +
      multiOutputProj 3 2 (by decide) x 2 ^ 2 := by
    simpa [mem_spacecraftSafeOrbitalDomain, spacecraftRadiusSq_apply, multiOutputProj_apply]
      using hx
  rw [spacecraftSmoothB_eq_multiPascalHessianB_of_gt m G M R_e ω_n δ hδ k 0 hy]
  congr 1
  have hfn1 : (fun z : Fin 6 → ℝ ↦
      spacecraftSmoothB m G M R_e ω_n δ hδ k 1 (multiOutputProj 3 2 (by decide) z)) =
      fun z : Fin 6 → ℝ ↦
        multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) k 1
          (multiOutputProj 3 2 (by decide) z) := by
    ext z
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp [multiPascalHessianB_spacecraftP_one_zero, spacecraftSmoothB]
    · simp [multiPascalHessianB_spacecraftP_one_one, spacecraftSmoothB]
    · simp [multiPascalHessianB_spacecraftP_one_two, spacecraftSmoothB]
  rw [hfn1]

/-- Corollary on the convex open radial half-space `spacecraftStarDomain R_e δ = {x | δ < R_e + ρ₁}`
containing the circular reference orbit equilibrium `x = 0` (`0 < δ < R_e`). -/
theorem spacecraftP_isFullyMeasured_star (m G M R_e ω_n : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsFullyMeasuredMultiOutput 3 2 (by decide) (spacecraftP m G M R_e ω_n)
      (spacecraftStarDomain R_e δ) := by
  rw [isFullyMeasuredMultiOutput_def]
  obtain ⟨B, hB, hdecomp⟩ :=
    (isFullyMeasuredMultiOutput_def 3 2 (by decide) (spacecraftP m G M R_e ω_n)
      (spacecraftSafeOrbitalDomain R_e δ)).mp
      (spacecraftP_isFullyMeasured_safe m G M R_e ω_n hδ)
  refine ⟨B, fun k r ↦ (hB k r).mono (Set.image_mono fun _ hx ↦
    spacecraftStarDomain_subset_safeOrbitalDomain (le_of_lt hδ) hx), fun k x hx ↦
    hdecomp k x (spacecraftStarDomain_subset_safeOrbitalDomain (le_of_lt hδ) hx)⟩

/-! ### Kronecker Multi-Output OCF Pushforward (`FMCF_arXiv.tex` `(890)`--`(893)`) -/

/-- Observer-form vector field `f_p(x) = [v₁, p₁(x), v₂, p₂(x), v₃, p₃(x)]ᵀ` for the spacecraft
relative motion system (`FMCF_arXiv.tex` `(874)`--`(876)`). -/
noncomputable def spacecraftObserverVectorField (m G M R_e ω_n : ℝ)
    (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![x 1, spacecraftP m G M R_e ω_n 0 x, x 3, spacecraftP m G M R_e ω_n 1 x,
    x 5, spacecraftP m G M R_e ω_n 2 x]

@[simp]
theorem spacecraftObserverVectorField_apply (m G M R_e ω_n : ℝ) (x : Fin 6 → ℝ) (i : Fin 6) :
    spacecraftObserverVectorField m G M R_e ω_n x i =
      match i.val with
      | 0 => x 1
      | 1 => spacecraftP m G M R_e ω_n 0 x
      | 2 => x 3
      | 3 => spacecraftP m G M R_e ω_n 1 x
      | 4 => x 5
      | _ => spacecraftP m G M R_e ω_n 2 x := by
  unfold spacecraftObserverVectorField
  fin_cases i <;> rfl

/-- Explicit block-wise FMS-to-OCF coordinate transformation `z = Ψ'(x) ∈ ℝ⁶` for `spacecraftP`,
mapping `x = [ρ₁, v₁, ρ₂, v₂, ρ₃, v₃]ᵀ` to
`z = [v₁ - (2 ω_n / m) ρ₂, ρ₁, v₂ + (2 ω_n / m) ρ₁, ρ₂, v₃, ρ₃]ᵀ`. -/
noncomputable def spacecraftFmsToOcfCoord (m ω_n : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![x 1 - (2 * ω_n / m) * x 2, x 0, x 3 + (2 * ω_n / m) * x 0, x 2, x 5, x 4]

@[simp]
theorem spacecraftFmsToOcfCoord_apply (m ω_n : ℝ) (x : Fin 6 → ℝ) (i : Fin 6) :
    spacecraftFmsToOcfCoord m ω_n x i =
      match i.val with
      | 0 => x 1 - (2 * ω_n / m) * x 2
      | 1 => x 0
      | 2 => x 3 + (2 * ω_n / m) * x 0
      | 3 => x 2
      | 4 => x 5
      | _ => x 4 := by
  unfold spacecraftFmsToOcfCoord
  fin_cases i <;> rfl

/-- Stacked multi-output OCF injection vector `α(y) = [B_{k, r}(y)]_{0 ≤ k < 3, 0 ≤ r < 2}`
(`FMCF_arXiv.tex` `(890)`). -/
noncomputable def spacecraftOcfInjection (m G M R_e ω_n : ℝ) (y : Fin 3 → ℝ) (i : Fin 6) : ℝ :=
  multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)
    ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩ y

@[simp]
theorem spacecraftOcfInjection_apply (m G M R_e ω_n : ℝ) (y : Fin 3 → ℝ) (i : Fin 6) :
    spacecraftOcfInjection m G M R_e ω_n y i =
      multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)
        ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩ y := by
  unfold spacecraftOcfInjection
  rfl

private lemma spacecraftOcfInjection_even (m G M R_e ω_n : ℝ) (y : Fin 3 → ℝ) (a : Fin 3) :
    spacecraftOcfInjection m G M R_e ω_n y ⟨2 * a.val, by omega⟩ =
      spacecraftP m G M R_e ω_n a (multiSectionEmbed 3 2 (by decide) y) := by
  rw [spacecraftOcfInjection_apply]
  have hdiv : (⟨(2 * a.val) / 2, by omega⟩ : Fin 3) = a := by
    ext
    dsimp only
    omega
  have hmod : (⟨(2 * a.val) % 2, by omega⟩ : Fin 2) = 0 := by
    ext
    dsimp only
    omega
  rw [hdiv, hmod, multiPascalHessianB_spacecraftP_zero]

private lemma spacecraftOcfInjection_odd (m G M R_e ω_n : ℝ) (y : Fin 3 → ℝ) (a : Fin 3) :
    spacecraftOcfInjection m G M R_e ω_n y ⟨2 * a.val + 1, by omega⟩ =
      multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) a 1 y := by
  rw [spacecraftOcfInjection_apply]
  have hdiv : (⟨(2 * a.val + 1) / 2, by omega⟩ : Fin 3) = a := by
    ext
    dsimp only
    omega
  have hmod : (⟨(2 * a.val + 1) % 2, by omega⟩ : Fin 2) = 1 := by
    ext
    dsimp only
    omega
  rw [hdiv, hmod]

/-- **Kronecker OCF pushforward (`FMCF_arXiv.tex` `(890)`--`(893)`)**: globally on `ℝ⁶`, the
coordinate transformation `z = spacecraftFmsToOcfCoord m ω_n x` pushes the spacecraft observer
vector field forward to `ż = (I₃ ⊗ A₀) z + α((I₃ ⊗ C₀) z)` with output `y = (I₃ ⊗ C₀) z`. -/
theorem spacecraftP_kroneckerOcf_pushforward (m G M R_e ω_n : ℝ) (x : Fin 6 → ℝ) :
    fderiv ℝ (spacecraftFmsToOcfCoord m ω_n) x
        (spacecraftObserverVectorField m G M R_e ω_n x) =
      multiOcfMatrixA 3 2 *ᵥ spacecraftFmsToOcfCoord m ω_n x +
        spacecraftOcfInjection m G M R_e ω_n
          (multiOcfMatrixC 3 2 *ᵥ spacecraftFmsToOcfCoord m ω_n x) ∧
    multiOutputProj 3 2 (by decide) x =
      multiOcfMatrixC 3 2 *ᵥ spacecraftFmsToOcfCoord m ω_n x := by
  have hout : multiOutputProj 3 2 (by decide) x =
      multiOcfMatrixC 3 2 *ᵥ spacecraftFmsToOcfCoord m ω_n x := by
    ext a
    rw [multiOutputProj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    fin_cases a <;>
      simp [multiOcfMatrixC_apply, spacecraftFmsToOcfCoord_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk]
  refine ⟨?_, hout⟩
  rw [← hout]
  let c : ℝ := 2 * ω_n / m
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 6 ↦
      match i.val with
      | 0 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1 -
          c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2
      | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0
      | 2 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 3 +
          c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0
      | 3 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2
      | 4 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5
      | _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4
  have hmap : spacecraftFmsToOcfCoord m ω_n = L := by
    ext z i
    fin_cases i <;>
      simp [L, c, spacecraftFmsToOcfCoord_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  have hfd : fderiv ℝ (spacecraftFmsToOcfCoord m ω_n) x = L := by
    rw [hmap]
    exact L.fderiv
  have hLv : ∀ v : Fin 6 → ℝ, L v =
      ![v 1 - c * v 2, v 0, v 3 + c * v 0, v 2, v 5, v 4] := by
    intro v
    ext j
    fin_cases j <;> simp [L, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  have hAz : ∀ z : Fin 6 → ℝ, multiOcfMatrixA 3 2 *ᵥ z =
      ![0, z 0, 0, z 2, 0, z 4] := by
    intro z
    ext j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    fin_cases j <;> simp [multiOcfMatrixA_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  rw [hfd, hLv, hAz]
  have h0 : multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 0 = x 0 :=
    (multiSectionEmbed_blockStart 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 0).trans
      (multiOutputProj_apply 3 2 (by decide) x 0)
  have h2 : multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 2 = x 2 :=
    (multiSectionEmbed_blockStart 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 1).trans
      (multiOutputProj_apply 3 2 (by decide) x 1)
  have h4 : multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 4 = x 4 :=
    (multiSectionEmbed_blockStart 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 2).trans
      (multiOutputProj_apply 3 2 (by decide) x 2)
  have h1 : multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 1 = 0 :=
    multiSectionEmbed32_odd_ocf _ 1 (by decide)
  have h3 : multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 3 = 0 :=
    multiSectionEmbed32_odd_ocf _ 3 (by decide)
  have hsec_sq : spacecraftRadiusSq R_e
      (multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x)) =
      spacecraftRadiusSq R_e x := by
    simp only [spacecraftRadiusSq_apply, h0, h2, h4]
  have hinj0 : spacecraftOcfInjection m G M R_e ω_n (multiOutputProj 3 2 (by decide) x) 0 =
      spacecraftP m G M R_e ω_n 0
        (multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x)) :=
    spacecraftOcfInjection_even m G M R_e ω_n _ 0
  have hinj1 : spacecraftOcfInjection m G M R_e ω_n (multiOutputProj 3 2 (by decide) x) 1 =
      multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 0 1
        (multiOutputProj 3 2 (by decide) x) :=
    spacecraftOcfInjection_odd m G M R_e ω_n _ 0
  have hinj2 : spacecraftOcfInjection m G M R_e ω_n (multiOutputProj 3 2 (by decide) x) 2 =
      spacecraftP m G M R_e ω_n 1
        (multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x)) :=
    spacecraftOcfInjection_even m G M R_e ω_n _ 1
  have hinj3 : spacecraftOcfInjection m G M R_e ω_n (multiOutputProj 3 2 (by decide) x) 3 =
      multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 1 1
        (multiOutputProj 3 2 (by decide) x) :=
    spacecraftOcfInjection_odd m G M R_e ω_n _ 1
  have hinj4 : spacecraftOcfInjection m G M R_e ω_n (multiOutputProj 3 2 (by decide) x) 4 =
      spacecraftP m G M R_e ω_n 2
        (multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x)) :=
    spacecraftOcfInjection_even m G M R_e ω_n _ 2
  have hinj5 : spacecraftOcfInjection m G M R_e ω_n (multiOutputProj 3 2 (by decide) x) 5 =
      multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 2 1
        (multiOutputProj 3 2 (by decide) x) :=
    spacecraftOcfInjection_odd m G M R_e ω_n _ 2
  ext i
  rw [Pi.add_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [hinj0]
    simp only [Matrix.cons_val_zero, spacecraftObserverVectorField_apply,
      spacecraftP_zero, h0, h3, c, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hsec_sq]
    ring
  · rw [hinj1]
    simp [spacecraftObserverVectorField_apply, spacecraftFmsToOcfCoord_apply,
      multiPascalHessianB_spacecraftP_one_zero, multiOutputProj_apply, c]
  · rw [hinj2]
    simp [spacecraftObserverVectorField_apply, spacecraftP_one, h0, h1, h2, h4, c]
    ring
  · rw [hinj3]
    simp [spacecraftObserverVectorField_apply, spacecraftFmsToOcfCoord_apply,
      multiPascalHessianB_spacecraftP_one_one, multiOutputProj_apply, c]
  · rw [hinj4]
    simp [spacecraftObserverVectorField_apply, spacecraftP_two, h0, h2, h4]
  · rw [hinj5]
    simp [spacecraftObserverVectorField_apply, spacecraftFmsToOcfCoord_apply,
      multiPascalHessianB_spacecraftP_one_two]

/-! ### Bridge to `MultiOutputOcf` (`thm:PHm` + `app3`) and Observer Error Dynamics -/

/-- The Section 5.2 spacecraft vector field agrees with `multiObserverVectorField 3 2`. -/
theorem spacecraftObserverVectorField_eq_multiObserverVectorField (m G M R_e ω_n : ℝ) :
    spacecraftObserverVectorField m G M R_e ω_n =
      multiObserverVectorField 3 2 (by decide) (spacecraftP m G M R_e ω_n) := by
  ext x i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    spacecraftObserverVectorField_apply]
  · exact (multiObserverVectorField_apply_lt (ω := 3) (v := 2) (by decide)
      (spacecraftP m G M R_e ω_n) x 0 (by decide)).symm
  · exact (multiObserverVectorField_apply_last (ω := 3) (v := 2) (by decide)
      (spacecraftP m G M R_e ω_n) x 0).symm
  · exact (multiObserverVectorField_apply_lt (ω := 3) (v := 2) (by decide)
      (spacecraftP m G M R_e ω_n) x 2 (by decide)).symm
  · exact (multiObserverVectorField_apply_last (ω := 3) (v := 2) (by decide)
      (spacecraftP m G M R_e ω_n) x 1).symm
  · exact (multiObserverVectorField_apply_lt (ω := 3) (v := 2) (by decide)
      (spacecraftP m G M R_e ω_n) x 4 (by decide)).symm
  · exact (multiObserverVectorField_apply_last (ω := 3) (v := 2) (by decide)
      (spacecraftP m G M R_e ω_n) x 2).symm

private lemma ico_one_two_attach :
    (Finset.Ico 1 2).attach = {⟨1, by decide⟩} := by
  ext ⟨r, hr⟩
  rw [Finset.mem_Ico] at hr
  simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
  omega

/-- The explicit spacecraft OCF map `spacecraftFmsToOcfCoord m ω_n` coincides identically with
`multiFmsToOcfCoord 3 2` generated by `multiPascalHessianB 3 2 _ (spacecraftP m G M R_e ω_n)`.
-/
theorem spacecraftFmsToOcfCoord_eq_multiFmsToOcfCoord (m G M R_e ω_n : ℝ) (x : Fin 6 → ℝ) :
    spacecraftFmsToOcfCoord m ω_n x =
      multiFmsToOcfCoord 3 2 (by decide)
        (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x := by
  have hfin1 : ∀ h : 1 < 2, (⟨1, h⟩ : Fin 2) = 1 := fun _ ↦ rfl
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hb := multiFmsToOcfCoord_blockLt (ω := 3) (v := 2) (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x 0 0 (by decide)
    rw [ico_one_two_attach, Finset.sum_singleton] at hb
    change _ = multiFmsToOcfCoord 3 2 (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x
      ⟨2 * (0 : Fin 3).val + 0, by decide⟩
    rw [hb, spacecraftFmsToOcfCoord_apply]
    simp only [Nat.sub_self, iterMultiTotalDeriv_zero, hfin1,
      multiPascalHessianB_spacecraftP_one_zero, multiOutputProj_apply]
    rfl
  · have hb := multiFmsToOcfCoord_blockLast (ω := 3) (v := 2) (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x 0
    change _ = multiFmsToOcfCoord 3 2 (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x
      ⟨2 * (0 : Fin 3).val + (2 - 1), by decide⟩
    rw [hb, spacecraftFmsToOcfCoord_apply, multiOutputProj_apply]
    rfl
  · have hb := multiFmsToOcfCoord_blockLt (ω := 3) (v := 2) (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x 1 0 (by decide)
    rw [ico_one_two_attach, Finset.sum_singleton] at hb
    have hlhs : spacecraftFmsToOcfCoord m ω_n x 2 = x 3 + (2 * ω_n / m) * x 0 := rfl
    change spacecraftFmsToOcfCoord m ω_n x 2 =
      multiFmsToOcfCoord 3 2 (by decide)
        (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x
        ⟨2 * (1 : Fin 3).val + 0, by decide⟩
    rw [hlhs, hb]
    simp only [Nat.sub_self, iterMultiTotalDeriv_zero, hfin1,
      multiPascalHessianB_spacecraftP_one_one, multiOutputProj_apply]
    rw [show (⟨2 * (1 : Fin 3).val + (2 - 1 - 0), by decide⟩ : Fin 6) = 3 from rfl,
      show (⟨2 * (0 : Fin 3).val, by decide⟩ : Fin 6) = 0 from rfl]
    ring
  · have hb := multiFmsToOcfCoord_blockLast (ω := 3) (v := 2) (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x 1
    change _ = multiFmsToOcfCoord 3 2 (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x
      ⟨2 * (1 : Fin 3).val + (2 - 1), by decide⟩
    rw [hb, spacecraftFmsToOcfCoord_apply, multiOutputProj_apply]
    rfl
  · have hb := multiFmsToOcfCoord_blockLt (ω := 3) (v := 2) (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x 2 0 (by decide)
    rw [ico_one_two_attach, Finset.sum_singleton] at hb
    change _ = multiFmsToOcfCoord 3 2 (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x
      ⟨2 * (2 : Fin 3).val + 0, by decide⟩
    rw [hb, spacecraftFmsToOcfCoord_apply]
    simp only [Nat.sub_self, iterMultiTotalDeriv_zero, hfin1,
      multiPascalHessianB_spacecraftP_one_two, sub_zero]
    rfl
  · have hb := multiFmsToOcfCoord_blockLast (ω := 3) (v := 2) (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x 2
    change _ = multiFmsToOcfCoord 3 2 (by decide)
      (multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n)) x
      ⟨2 * (2 : Fin 3).val + (2 - 1), by decide⟩
    rw [hb, spacecraftFmsToOcfCoord_apply, multiOutputProj_apply]
    rfl

private lemma spacecraftStarDomain_fiber_mem (R_e δ : ℝ) {x : Fin 6 → ℝ}
    (hx : x ∈ spacecraftStarDomain R_e δ) (t : ℝ) :
    multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) +
      t • (x - multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x)) ∈
        spacecraftStarDomain R_e δ := by
  rw [mem_spacecraftStarDomain] at hx ⊢
  have h0 : multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 0 = x 0 :=
    (multiSectionEmbed_blockStart 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 0).trans
      (multiOutputProj_apply 3 2 (by decide) x 0)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h0, sub_self, mul_zero,
    add_zero]
  exact hx

private lemma spacecraftStarDomain_sec_mem {R_e δ : ℝ} (hδ_lt : δ < R_e) {x : Fin 6 → ℝ}
    (hx : x ∈ spacecraftStarDomain R_e δ) (j : Fin 3)
    {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) (multiOutputProj 3 2 (by decide) x j)) :
    multiSectionEmbed 3 2 (by decide) (prefixOutputVec j (multiOutputProj 3 2 (by decide) x) s) ∈
      spacecraftStarDomain R_e δ := by
  rw [mem_spacecraftStarDomain] at hx ⊢
  have h0 : multiSectionEmbed 3 2 (by decide)
      (prefixOutputVec j (multiOutputProj 3 2 (by decide) x) s) 0 =
      prefixOutputVec j (multiOutputProj 3 2 (by decide) x) s 0 :=
    multiSectionEmbed_blockStart 3 2 (by decide) _ 0
  rw [h0]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [prefixOutputVec_self]
    change s ∈ Set.uIcc (0 : ℝ) (multiOutputProj 3 2 (by decide) x 0) at hs
    rw [multiOutputProj_apply] at hs
    change s ∈ Set.uIcc (0 : ℝ) (x 0) at hs
    rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  · rw [prefixOutputVec_lt 1 0 (by decide), multiOutputProj_apply]
    exact hx
  · rw [prefixOutputVec_lt 2 0 (by decide), multiOutputProj_apply]
    exact hx

/-- **Theorem 3 and Appendix C applied to Section 5.2**: on the convex open radial half-space
`spacecraftStarDomain R_e δ = {x | δ < R_e + ρ₁}` (`0 < δ < R_e`), the spacecraft system satisfies
`IsFullyMeasuredMultiOutput` via Theorem 3 (`thm_multiPascalHessian_iff_multiFullyMeasured`),
the path-integral decomposition via `multiPascalHessianB`, and local Kronecker OCF transformation
around every `x₀ ∈ spacecraftStarDomain R_e δ` (including `x₀ = 0`) via
`thm_multiPascalHessian_ocf_transform`. -/
theorem spacecraftP_star_thm3_and_ocf (m G M R_e ω_n : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ_lt : δ < R_e) :
    IsFullyMeasuredMultiOutput 3 2 (by decide) (spacecraftP m G M R_e ω_n)
      (spacecraftStarDomain R_e δ) ∧
    (∀ k, ∀ x ∈ spacecraftStarDomain R_e δ,
      spacecraftP m G M R_e ω_n k x = ∑ r : Fin 2,
        iterMultiTotalDeriv 3 2 r.val
          (fun z ↦ multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) k r
            (multiOutputProj 3 2 (by decide) z)) x) ∧
    (∀ x₀ ∈ spacecraftStarDomain R_e δ,
      ∃ Φ : OpenPartialHomeomorph (Fin 6 → ℝ) (Fin 6 → ℝ),
        x₀ ∈ Φ.source ∧
        Φ.source ⊆ spacecraftStarDomain R_e δ ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ Φ.source ∧
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ.symm Φ.target ∧
        (∀ x ∈ Φ.source, Φ x = spacecraftFmsToOcfCoord m ω_n x) ∧
        (∀ x ∈ Φ.source,
          fderiv ℝ Φ x (spacecraftObserverVectorField m G M R_e ω_n x) =
            multiOcfMatrixA 3 2 *ᵥ Φ x +
              spacecraftOcfInjection m G M R_e ω_n (multiOcfMatrixC 3 2 *ᵥ Φ x)) ∧
        (∀ x ∈ Φ.source,
          multiOutputProj 3 2 (by decide) x = multiOcfMatrixC 3 2 *ᵥ Φ x)) := by
  let Ω := spacecraftStarDomain R_e δ
  have hΩ_open : IsOpen Ω := spacecraftStarDomain_isOpen R_e δ
  have hsub : Ω ⊆ spacecraftOrbitalDomain R_e :=
    (spacecraftStarDomain_subset_safeOrbitalDomain (le_of_lt hδ)).trans
      (spacecraftSafeOrbitalDomain_subset_orbitalDomain R_e δ)
  have hp_on : ∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spacecraftP m G M R_e ω_n k) Ω :=
    fun k ↦ (spacecraftP_contDiffOn m G M R_e ω_n k).mono hsub
  have hfiber : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) +
        t • (x - multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x)) ∈ Ω :=
    fun x hx t _ ↦ spacecraftStarDomain_fiber_mem R_e δ hx t
  have hsec : ∀ x ∈ Ω, ∀ j : Fin 3,
      ∀ s ∈ Set.uIcc (0 : ℝ) (multiOutputProj 3 2 (by decide) x j),
      multiSectionEmbed 3 2 (by decide)
        (prefixOutputVec j (multiOutputProj 3 2 (by decide) x) s) ∈ Ω :=
    fun x hx j s hs ↦ spacecraftStarDomain_sec_mem hδ_lt hx j hs
  have hph : SatisfiesMultiPascalHessian 3 2 (by decide) (spacecraftP m G M R_e ω_n) Ω := by
    rw [satisfiesMultiPascalHessian_def]
    intro k x hx i j
    exact (satisfiesMultiPascalHessian_def 3 2 (by decide) (spacecraftP m G M R_e ω_n)
      (spacecraftOrbitalDomain R_e)).mp (spacecraftP_satisfiesMultiPascalHessian m G M R_e ω_n)
      k x (hsub hx) i j
  refine ⟨(thm_multiPascalHessian_iff_multiFullyMeasured 3 2 (by decide)
      hΩ_open hp_on hfiber hsec).mpr hph,
    (multiPascalHessian_decomposition_eq 3 2 (by decide)
      hΩ_open hp_on hfiber hsec hph).2, ?_⟩
  intro x₀ hx₀
  obtain ⟨Φ, hx₀_src, hsrc_sub, hΦ, hΦ_symm, hΦ_eq, hpush, hout⟩ :=
    thm_multiPascalHessian_ocf_transform 3 2 (by decide)
      hΩ_open hp_on hfiber hsec hph hx₀
  refine ⟨Φ, hx₀_src, hsrc_sub, hΦ, hΦ_symm, ?_, ?_, hout⟩
  · intro x hx
    exact (hΦ_eq x hx).trans (spacecraftFmsToOcfCoord_eq_multiFmsToOcfCoord m G M R_e ω_n x).symm
  · intro x hx
    rw [spacecraftObserverVectorField_eq_multiObserverVectorField m G M R_e ω_n]
    exact hpush x hx

/-- Algebraic error-dynamics linearization `(892)` for a multi-output Kronecker OCF observer
`ẑ' = A ẑ + α(y) + L(y - C ẑ)`: output-injection cancellation gives `ė = (A - L C) e` for
`e = z - ẑ`. -/
theorem multiOcf_observer_error_dynamics {ω v : ℕ} (L : Matrix (Fin (ω * v)) (Fin ω) ℝ)
    (α : (Fin ω → ℝ) → (Fin (ω * v) → ℝ)) (z zHat : Fin (ω * v) → ℝ) :
    let y : Fin ω → ℝ := multiOcfMatrixC ω v *ᵥ z
    (multiOcfMatrixA ω v *ᵥ z + α y) -
        (multiOcfMatrixA ω v *ᵥ zHat + α y + L *ᵥ (y - multiOcfMatrixC ω v *ᵥ zHat)) =
      (multiOcfMatrixA ω v - L * multiOcfMatrixC ω v) *ᵥ (z - zHat) := by
  intro y
  have hLC : L *ᵥ (y - multiOcfMatrixC ω v *ᵥ zHat) =
      (L * multiOcfMatrixC ω v) *ᵥ (z - zHat) := by
    dsimp only [y]
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [Matrix.sub_mulVec, hLC]
  simp_rw [Matrix.mulVec_sub]
  abel

end Papers.arxiv_2608_18804
