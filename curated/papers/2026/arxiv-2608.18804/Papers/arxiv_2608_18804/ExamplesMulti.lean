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

public import Papers.arxiv_2608_18804.MultiOutputOcf

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 5.2 Multi-Output Spacecraft Relative Motion Example (Setup and Pascal--Hessian)

Formalizes the first half of Section 5.2 of `arXiv:2608.18804v1`:

- Sixth-order three-output spacecraft relative motion system (`spacecraftP`, `ω = 3, v = 2`) in
  the Reference Orbit Coordinate System (ROCS) (`FMCF_arXiv.tex` `(853)`--`(881)`).
- Regular orbital subdomains (`spacecraftOrbitalDomain`, `spacecraftSafeOrbitalDomain`,
  `spacecraftStarDomain`), circular equilibrium `spacecraftP_equilibrium_zero`, and `C^∞`
  smoothness (`spacecraftP_contDiffOn`).
- Verification of `SatisfiesMultiPascalHessian 3 2` on `spacecraftOrbitalDomain R_e` (`(883)`).
- Exact multi-output integral generators `B_{k, 0}` and `B_{k, 1}` (`B_{0, 1} = (2 ω_n / m) y₂`,
  `B_{1, 1} = -(2 ω_n / m) y₁`, `B_{2, 1} = 0`; correcting `FMCF_arXiv.tex:888--890`) and full
  FMS decomposition `spacecraftP_fms_decomposition`.

## Source correspondence

- `FMCF_arXiv.tex` §5.2 (`(853)`--`(888)`). See `ExamplesMultiOcf.lean` for the smooth FMS
  realization, Kronecker OCF pushforward, and Theorem 3 / Appendix C specialization, and
  `ErrataCounterexamples.lean` / `README.md` (`## Formalization Notes`) for compiling
  counterexamples.
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix

/-! ### Coordinate Derivative and Section Helpers -/

private lemma partialCoord_eq_of_hasDerivAt {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hdiff : DifferentiableAt ℝ g x) (i : Fin n) {c : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ g (x + t • (Pi.single i 1 : Fin n → ℝ))) c 0) :
    partialCoord i g x = c := by
  rw [partialCoord_def]
  let ei : Fin n → ℝ := Pi.single i 1
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • ei) ei 0 := by
    simpa [ei] using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
  have h0 : HasFDerivAt g (fderiv ℝ g (x + (0 : ℝ) • ei)) (x + (0 : ℝ) • ei) := by
    rw [zero_smul, add_zero]
    exact hdiff.hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ ↦ g (x + t • ei)) (fderiv ℝ g x ei) 0 := by
    have hcomp := h0.comp_hasDerivAt 0 hl
    rw [zero_smul, add_zero] at hcomp
    exact hcomp
  exact hc.unique hd

private lemma contDiff_coord_fin {n : ℕ} (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ x i) :=
  contDiff_pi.mp contDiff_id i

private lemma multiSectionEmbed32_odd (y : Fin 3 → ℝ) (i : Fin 6) (hi : i.val % 2 = 1) :
    multiSectionEmbed 3 2 (by decide) y i = 0 := by
  rw [multiSectionEmbed_apply]
  simp [hi]

/-! ### Section 5.2: Spacecraft Relative Motion System -/

/-- Squared orbital radius `r² = (R_e + ρ₁)² + ρ₂² + ρ₃²` in the Reference Orbit Coordinate System
(ROCS), with state ordering `[ρ₁, v₁, ρ₂, v₂, ρ₃, v₃]` (`FMCF_arXiv.tex` `(870)`, `(872)`). -/
def spacecraftRadiusSq (R_e : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  (R_e + x 0) ^ 2 + x 2 ^ 2 + x 4 ^ 2

@[simp]
theorem spacecraftRadiusSq_apply (R_e : ℝ) (x : Fin 6 → ℝ) :
    spacecraftRadiusSq R_e x = (R_e + x 0) ^ 2 + x 2 ^ 2 + x 4 ^ 2 := by
  unfold spacecraftRadiusSq
  rfl

/-- Physical orbital configuration domain `Ω_orb = {x ∈ ℝ⁶ | r² > 0}` away from the primary body's
center (`FMCF_arXiv.tex` `(870)`). -/
def spacecraftOrbitalDomain (R_e : ℝ) : Set (Fin 6 → ℝ) :=
  {x | 0 < spacecraftRadiusSq R_e x}

@[simp]
theorem mem_spacecraftOrbitalDomain (R_e : ℝ) (x : Fin 6 → ℝ) :
    x ∈ spacecraftOrbitalDomain R_e ↔ 0 < spacecraftRadiusSq R_e x := by
  unfold spacecraftOrbitalDomain
  rfl

/-- Strictly bounded-away-from-origin orbital domain `Ω_δ = {x ∈ ℝ⁶ | r² > δ²}` (`0 < δ`), on
which the inverse-cube gravitational term admits a globally smooth extension. -/
def spacecraftSafeOrbitalDomain (R_e δ : ℝ) : Set (Fin 6 → ℝ) :=
  {x | δ ^ 2 < spacecraftRadiusSq R_e x}

@[simp]
theorem mem_spacecraftSafeOrbitalDomain (R_e δ : ℝ) (x : Fin 6 → ℝ) :
    x ∈ spacecraftSafeOrbitalDomain R_e δ ↔ δ ^ 2 < spacecraftRadiusSq R_e x := by
  unfold spacecraftSafeOrbitalDomain
  rfl

/-- Convex open half-space `Ω_★ = {x ∈ ℝ⁶ | δ < R_e + ρ₁}` containing the circular reference orbit
equilibrium `x = 0` when `δ < R_e`. -/
def spacecraftStarDomain (R_e δ : ℝ) : Set (Fin 6 → ℝ) :=
  {x | δ < R_e + x 0}

@[simp]
theorem mem_spacecraftStarDomain (R_e δ : ℝ) (x : Fin 6 → ℝ) :
    x ∈ spacecraftStarDomain R_e δ ↔ δ < R_e + x 0 := by
  unfold spacecraftStarDomain
  rfl

/-- The full spacecraft orbital domain `spacecraftOrbitalDomain R_e` is open. -/
theorem spacecraftOrbitalDomain_isOpen (R_e : ℝ) :
    IsOpen (spacecraftOrbitalDomain R_e) := by
  have hfn : spacecraftOrbitalDomain R_e = {x | 0 < spacecraftRadiusSq R_e x} := by
    ext x
    exact mem_spacecraftOrbitalDomain R_e x
  rw [hfn]
  have hcont : Continuous (spacecraftRadiusSq R_e) := by
    have hsq : spacecraftRadiusSq R_e = fun x : Fin 6 → ℝ ↦
        (R_e + x 0) ^ 2 + x 2 ^ 2 + x 4 ^ 2 := by
      ext x
      exact spacecraftRadiusSq_apply R_e x
    rw [hsq]
    fun_prop
  exact isOpen_lt continuous_const hcont

/-- The safe spacecraft orbital domain `spacecraftSafeOrbitalDomain R_e δ` is open. -/
theorem spacecraftSafeOrbitalDomain_isOpen (R_e δ : ℝ) :
    IsOpen (spacecraftSafeOrbitalDomain R_e δ) := by
  have hfn : spacecraftSafeOrbitalDomain R_e δ = {x | δ ^ 2 < spacecraftRadiusSq R_e x} := by
    ext x
    exact mem_spacecraftSafeOrbitalDomain R_e δ x
  rw [hfn]
  have hcont : Continuous (spacecraftRadiusSq R_e) := by
    have hsq : spacecraftRadiusSq R_e = fun x : Fin 6 → ℝ ↦
        (R_e + x 0) ^ 2 + x 2 ^ 2 + x 4 ^ 2 := by
      ext x
      exact spacecraftRadiusSq_apply R_e x
    rw [hsq]
    fun_prop
  exact isOpen_lt continuous_const hcont

/-- The star-shaped radial orbital subdomain `spacecraftStarDomain R_e δ` is open. -/
theorem spacecraftStarDomain_isOpen (R_e δ : ℝ) :
    IsOpen (spacecraftStarDomain R_e δ) := by
  have hfn : spacecraftStarDomain R_e δ = {x | δ < R_e + x 0} := by
    ext x
    exact mem_spacecraftStarDomain R_e δ x
  rw [hfn]
  have hcont : Continuous (fun x : Fin 6 → ℝ ↦ R_e + x 0) := by fun_prop
  exact isOpen_lt continuous_const hcont

/-- The radial orbital half-space `spacecraftStarDomain R_e δ` is convex. -/
theorem spacecraftStarDomain_convex (R_e δ : ℝ) :
    Convex ℝ (spacecraftStarDomain R_e δ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_spacecraftStarDomain] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (a + b) * δ < a * (R_e + x 0) + b * (R_e + y 0) := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0 hb1
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have ha_lt : a * δ < a * (R_e + x 0) := mul_lt_mul_of_pos_left hx hapos
      have hb_le : b * δ ≤ b * (R_e + y 0) := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
      linarith
  calc δ = (a + b) * δ := by rw [hab, one_mul]
    _ < a * (R_e + x 0) + b * (R_e + y 0) := h1
    _ = (a + b) * R_e + (a * x 0 + b * y 0) := by ring
    _ = R_e + (a * x 0 + b * y 0) := by rw [hab, one_mul]

/-- The origin lies in `spacecraftStarDomain R_e δ` whenever `δ < R_e`. -/
theorem zero_mem_spacecraftStarDomain {R_e δ : ℝ} (hδ : δ < R_e) :
    (0 : Fin 6 → ℝ) ∈ spacecraftStarDomain R_e δ := by
  rw [mem_spacecraftStarDomain]
  simpa using hδ

/-- For `0 ≤ δ`, `spacecraftStarDomain R_e δ` embeds in `spacecraftSafeOrbitalDomain R_e δ`. -/
theorem spacecraftStarDomain_subset_safeOrbitalDomain {R_e δ : ℝ} (hδ : 0 ≤ δ) :
    spacecraftStarDomain R_e δ ⊆ spacecraftSafeOrbitalDomain R_e δ := by
  intro x hx
  rw [mem_spacecraftStarDomain] at hx
  rw [mem_spacecraftSafeOrbitalDomain, spacecraftRadiusSq_apply]
  have hsq : δ ^ 2 < (R_e + x 0) ^ 2 := by nlinarith
  have h2 : 0 ≤ x 2 ^ 2 := sq_nonneg _
  have h4 : 0 ≤ x 4 ^ 2 := sq_nonneg _
  linarith

/-- Every point of `spacecraftSafeOrbitalDomain R_e δ` lies in `spacecraftOrbitalDomain R_e`. -/
theorem spacecraftSafeOrbitalDomain_subset_orbitalDomain (R_e δ : ℝ) :
    spacecraftSafeOrbitalDomain R_e δ ⊆ spacecraftOrbitalDomain R_e := by
  intro x hx
  rw [mem_spacecraftSafeOrbitalDomain] at hx
  rw [mem_spacecraftOrbitalDomain]
  have h0 : 0 ≤ δ ^ 2 := sq_nonneg _
  linarith

/-- Nonlinear acceleration vector `p(x) = -(1/m) C(ω_n) v - (1/m) N(ρ, ω_n, R_e)` for the
spacecraft relative motion system in ROCS (`FMCF_arXiv.tex` `(859)`--`(881)`). -/
noncomputable def spacecraftP (m G M R_e ω_n : ℝ) (k : Fin 3) (x : Fin 6 → ℝ) : ℝ :=
  match k.val with
  | 0 =>
      -(1 / m) * (-2 * ω_n * x 3) -
        (1 / m) * (G * M * ((x 0 + R_e) * (spacecraftRadiusSq R_e x) ^ (-(3 : ℝ) / 2) -
          1 / R_e ^ 2) - ω_n ^ 2 * x 0)
  | 1 =>
      -(1 / m) * (2 * ω_n * x 1) -
        (1 / m) * (G * M * (x 2 * (spacecraftRadiusSq R_e x) ^ (-(3 : ℝ) / 2)) - ω_n ^ 2 * x 2)
  | _ =>
      -(1 / m) * (G * M * (x 4 * (spacecraftRadiusSq R_e x) ^ (-(3 : ℝ) / 2)))

@[simp]
theorem spacecraftP_zero (m G M R_e ω_n : ℝ) (x : Fin 6 → ℝ) :
    spacecraftP m G M R_e ω_n 0 x =
      -(1 / m) * (-2 * ω_n * x 3) -
        (1 / m) * (G * M * ((x 0 + R_e) * (spacecraftRadiusSq R_e x) ^ (-(3 : ℝ) / 2) -
          1 / R_e ^ 2) - ω_n ^ 2 * x 0) := by
  unfold spacecraftP
  rfl

@[simp]
theorem spacecraftP_one (m G M R_e ω_n : ℝ) (x : Fin 6 → ℝ) :
    spacecraftP m G M R_e ω_n 1 x =
      -(1 / m) * (2 * ω_n * x 1) -
        (1 / m) * (G * M * (x 2 * (spacecraftRadiusSq R_e x) ^ (-(3 : ℝ) / 2)) -
          ω_n ^ 2 * x 2) := by
  unfold spacecraftP
  rfl

@[simp]
theorem spacecraftP_two (m G M R_e ω_n : ℝ) (x : Fin 6 → ℝ) :
    spacecraftP m G M R_e ω_n 2 x =
      -(1 / m) * (G * M * (x 4 * (spacecraftRadiusSq R_e x) ^ (-(3 : ℝ) / 2))) := by
  unfold spacecraftP
  rfl

/-- At the reference orbit origin `x = 0` (`ρ = 0, v = 0`, `FMCF_arXiv.tex` `(857)`), the relative
acceleration `spacecraftP` vanishes identically for all `m, G, M, ω_n : ℝ` and `0 < R_e`. -/
theorem spacecraftP_equilibrium_zero {m G M R_e ω_n : ℝ} (hR : 0 < R_e) (k : Fin 3) :
    spacecraftP m G M R_e ω_n k 0 = 0 := by
  have hsq : spacecraftRadiusSq R_e 0 = R_e ^ 2 := by simp
  have hrpow : (R_e ^ 2) ^ (-(3 : ℝ) / 2) = 1 / R_e ^ 3 := by
    rw [← Real.rpow_natCast R_e 2, ← Real.rpow_mul (le_of_lt hR)]
    have hexp : ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -3 := by norm_num
    rw [hexp, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (le_of_lt hR), Real.rpow_natCast, one_div]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp only [spacecraftP_zero, Pi.zero_apply, hsq, hrpow]
    have hRne : R_e ≠ 0 := ne_of_gt hR
    have hterm : (0 + R_e) * (1 / R_e ^ 3) - 1 / R_e ^ 2 = 0 := by
      field_simp [hRne]
      ring
    rw [hterm]
    ring
  · simp
  · simp

private lemma spacecraftRadiusSq_contDiff (R_e : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spacecraftRadiusSq R_e) := by
  have hfn : spacecraftRadiusSq R_e = fun x : Fin 6 → ℝ ↦
      (R_e + x 0) ^ 2 + x 2 ^ 2 + x 4 ^ 2 := by
    ext x
    exact spacecraftRadiusSq_apply R_e x
  rw [hfn]
  exact (((contDiff_const.add (contDiff_coord_fin 0)).pow 2).add
    ((contDiff_coord_fin 2).pow 2)).add ((contDiff_coord_fin 4).pow 2)

/-- Each component `spacecraftP m G M R_e ω_n k` is `C^∞` on `spacecraftOrbitalDomain R_e`. -/
theorem spacecraftP_contDiffOn (m G M R_e ω_n : ℝ) (k : Fin 3) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spacecraftP m G M R_e ω_n k)
      (spacecraftOrbitalDomain R_e) := by
  have hrpow : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Fin 6 → ℝ ↦ (spacecraftRadiusSq R_e x) ^ (-(3 : ℝ) / 2))
      (spacecraftOrbitalDomain R_e) :=
    (spacecraftRadiusSq_contDiff R_e).contDiffOn.rpow_const_of_ne fun x hx ↦
      ne_of_gt ((mem_spacecraftOrbitalDomain R_e x).mp hx)
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : spacecraftP m G M R_e ω_n 0 = fun x : Fin 6 → ℝ ↦
        -(1 / m) * (-2 * ω_n * x 3) -
          (1 / m) * (G * M * ((x 0 + R_e) * (spacecraftRadiusSq R_e x) ^ (-(3 : ℝ) / 2) -
            1 / R_e ^ 2) - ω_n ^ 2 * x 0) :=
      funext (spacecraftP_zero m G M R_e ω_n)
    rw [hfn]
    refine (contDiff_const.mul (contDiff_const.mul (contDiff_coord_fin 3))).contDiffOn.sub ?_
    refine contDiffOn_const.mul
      (ContDiffOn.sub ?_ (contDiff_const.mul (contDiff_coord_fin 0)).contDiffOn)
    refine contDiffOn_const.mul (ContDiffOn.sub ?_ contDiffOn_const)
    exact ((contDiff_coord_fin 0).add contDiff_const).contDiffOn.mul hrpow
  · have hfn : spacecraftP m G M R_e ω_n 1 = fun x : Fin 6 → ℝ ↦
        -(1 / m) * (2 * ω_n * x 1) -
          (1 / m) * (G * M * (x 2 * (spacecraftRadiusSq R_e x) ^ (-(3 : ℝ) / 2)) -
            ω_n ^ 2 * x 2) :=
      funext (spacecraftP_one m G M R_e ω_n)
    rw [hfn]
    refine (contDiff_const.mul (contDiff_const.mul (contDiff_coord_fin 1))).contDiffOn.sub ?_
    refine contDiffOn_const.mul
      (ContDiffOn.sub ?_ (contDiff_const.mul (contDiff_coord_fin 2)).contDiffOn)
    exact contDiffOn_const.mul ((contDiff_coord_fin 2).contDiffOn.mul hrpow)
  · have hfn : spacecraftP m G M R_e ω_n 2 = fun x : Fin 6 → ℝ ↦
        -(1 / m) * (G * M * (x 4 * (spacecraftRadiusSq R_e x) ^ (-(3 : ℝ) / 2))) :=
      funext (spacecraftP_two m G M R_e ω_n)
    rw [hfn]
    exact contDiffOn_const.mul (contDiffOn_const.mul ((contDiff_coord_fin 4).contDiffOn.mul hrpow))

private lemma spacecraftRadiusSq_add_odd_smul (R_e : ℝ) (x : Fin 6 → ℝ) (j : Fin 6)
    (hj : j.val % 2 = 1) (t : ℝ) :
    spacecraftRadiusSq R_e (x + t • (Pi.single j 1 : Fin 6 → ℝ)) = spacecraftRadiusSq R_e x := by
  have hj0 : (0 : Fin 6) ≠ j := fun h ↦ by subst h; simp at hj
  have hj2 : (2 : Fin 6) ≠ j := fun h ↦ by subst h; simp at hj
  have hj4 : (4 : Fin 6) ≠ j := fun h ↦ by subst h; simp at hj
  simp [spacecraftRadiusSq_apply, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj2,
    Pi.single_eq_of_ne hj4]

private lemma partialCoord_spacecraftP_odd_on_orbitalDomain (m G M R_e ω_n : ℝ) (k : Fin 3)
    (j : Fin 6) (hj : j.val % 2 = 1) {x : Fin 6 → ℝ} (hx : x ∈ spacecraftOrbitalDomain R_e) :
    partialCoord j (spacecraftP m G M R_e ω_n k) x =
      if k.val = 0 ∧ j.val = 3 then 2 * ω_n / m
      else if k.val = 1 ∧ j.val = 1 then -(2 * ω_n / m)
      else 0 := by
  have hdiff : DifferentiableAt ℝ (spacecraftP m G M R_e ω_n k) x :=
    ((spacecraftP_contDiffOn m G M R_e ω_n k).contDiffAt
      ((spacecraftOrbitalDomain_isOpen R_e).mem_nhds hx)).differentiableAt (by simp)
  refine partialCoord_eq_of_hasDerivAt hdiff j ?_
  have hline : (fun t : ℝ ↦ spacecraftP m G M R_e ω_n k (x + t • (Pi.single j 1 : Fin 6 → ℝ))) =
      fun t : ℝ ↦ spacecraftP m G M R_e ω_n k x +
        (if k.val = 0 ∧ j.val = 3 then 2 * ω_n / m
         else if k.val = 1 ∧ j.val = 1 then -(2 * ω_n / m)
         else 0) * t := by
    ext t
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact absurd hj (by decide)
      · rw [spacecraftP_zero, spacecraftP_zero,
          spacecraftRadiusSq_add_odd_smul R_e x 1 (by decide) t]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        norm_num
      · exact absurd hj (by decide)
      · rw [spacecraftP_zero, spacecraftP_zero,
          spacecraftRadiusSq_add_odd_smul R_e x 3 (by decide) t]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        norm_num
        ring
      · exact absurd hj (by decide)
      · rw [spacecraftP_zero, spacecraftP_zero,
          spacecraftRadiusSq_add_odd_smul R_e x 5 (by decide) t]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        norm_num
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact absurd hj (by decide)
      · rw [spacecraftP_one, spacecraftP_one,
          spacecraftRadiusSq_add_odd_smul R_e x 1 (by decide) t]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        norm_num
        ring
      · exact absurd hj (by decide)
      · rw [spacecraftP_one, spacecraftP_one,
          spacecraftRadiusSq_add_odd_smul R_e x 3 (by decide) t]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        norm_num
      · exact absurd hj (by decide)
      · rw [spacecraftP_one, spacecraftP_one,
          spacecraftRadiusSq_add_odd_smul R_e x 5 (by decide) t]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        norm_num
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact absurd hj (by decide)
      · rw [spacecraftP_two, spacecraftP_two,
          spacecraftRadiusSq_add_odd_smul R_e x 1 (by decide) t]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        norm_num
      · exact absurd hj (by decide)
      · rw [spacecraftP_two, spacecraftP_two,
          spacecraftRadiusSq_add_odd_smul R_e x 3 (by decide) t]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        norm_num
      · exact absurd hj (by decide)
      · rw [spacecraftP_two, spacecraftP_two,
          spacecraftRadiusSq_add_odd_smul R_e x 5 (by decide) t]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        norm_num
  rw [hline]
  have hd := ((hasDerivAt_id (0 : ℝ)).const_mul
    (if k.val = 0 ∧ j.val = 3 then 2 * ω_n / m
     else if k.val = 1 ∧ j.val = 1 then -(2 * ω_n / m)
     else 0)).const_add (spacecraftP m G M R_e ω_n k x)
  simpa using hd

private lemma secondPartialCoord_spacecraftP_odd_right (m G M R_e ω_n : ℝ) (k : Fin 3)
    (i j : Fin 6) (hj : j.val % 2 = 1) {x : Fin 6 → ℝ} (hx : x ∈ spacecraftOrbitalDomain R_e) :
    secondPartialCoord i j (spacecraftP m G M R_e ω_n k) x = 0 := by
  rw [secondPartialCoord_def]
  let c : ℝ :=
    if k.val = 0 ∧ j.val = 3 then 2 * ω_n / m
    else if k.val = 1 ∧ j.val = 1 then -(2 * ω_n / m)
    else 0
  have hev : partialCoord j (spacecraftP m G M R_e ω_n k) =ᶠ[nhds x] fun _ ↦ c :=
    Filter.eventuallyEq_of_mem ((spacecraftOrbitalDomain_isOpen R_e).mem_nhds hx)
      fun y hy ↦ partialCoord_spacecraftP_odd_on_orbitalDomain m G M R_e ω_n k j hj hy
  rw [partialCoord_def, hev.fderiv_eq]
  simp

private lemma partialCoord_spacecraftP_even_add_odd (m G M R_e ω_n : ℝ) (k : Fin 3)
    (i j : Fin 6) (hi : i.val % 2 = 1) (hj : j.val % 2 = 0)
    {x : Fin 6 → ℝ} (hx : x ∈ spacecraftOrbitalDomain R_e) (t : ℝ) :
    partialCoord j (spacecraftP m G M R_e ω_n k) (x + t • (Pi.single i 1 : Fin 6 → ℝ)) =
      partialCoord j (spacecraftP m G M R_e ω_n k) x := by
  rw [partialCoord_def, partialCoord_def]
  let ei : Fin 6 → ℝ := Pi.single i 1
  let ej : Fin 6 → ℝ := Pi.single j 1
  have hxt : x + t • ei ∈ spacecraftOrbitalDomain R_e := by
    rw [mem_spacecraftOrbitalDomain] at hx ⊢
    dsimp [ei]
    rw [spacecraftRadiusSq_add_odd_smul R_e x i hi t]
    exact hx
  have hdiff1 : DifferentiableAt ℝ (spacecraftP m G M R_e ω_n k) (x + t • ei) :=
    ((spacecraftP_contDiffOn m G M R_e ω_n k).contDiffAt
      ((spacecraftOrbitalDomain_isOpen R_e).mem_nhds hxt)).differentiableAt (by simp)
  have hdiff0 : DifferentiableAt ℝ (spacecraftP m G M R_e ω_n k) x :=
    ((spacecraftP_contDiffOn m G M R_e ω_n k).contDiffAt
      ((spacecraftOrbitalDomain_isOpen R_e).mem_nhds hx)).differentiableAt (by simp)
  have hl1 : HasDerivAt (fun s : ℝ ↦ (x + t • ei) + s • ej) ej 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add (x + t • ei)
  have hl0 : HasDerivAt (fun s : ℝ ↦ x + s • ej) ej 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add x
  have hf1 : HasFDerivAt (spacecraftP m G M R_e ω_n k)
      (fderiv ℝ (spacecraftP m G M R_e ω_n k) ((x + t • ei) + (0 : ℝ) • ej))
      ((x + t • ei) + (0 : ℝ) • ej) := by
    rw [zero_smul, add_zero]
    exact hdiff1.hasFDerivAt
  have hc1 : HasDerivAt (fun s : ℝ ↦ spacecraftP m G M R_e ω_n k ((x + t • ei) + s • ej))
      (fderiv ℝ (spacecraftP m G M R_e ω_n k) (x + t • ei) ej) 0 := by
    have hcomp := hf1.comp_hasDerivAt 0 hl1
    rw [zero_smul, add_zero] at hcomp
    exact hcomp
  have hf0 : HasFDerivAt (spacecraftP m G M R_e ω_n k)
      (fderiv ℝ (spacecraftP m G M R_e ω_n k) (x + (0 : ℝ) • ej))
      (x + (0 : ℝ) • ej) := by
    rw [zero_smul, add_zero]
    exact hdiff0.hasFDerivAt
  have hc0 : HasDerivAt (fun s : ℝ ↦ spacecraftP m G M R_e ω_n k (x + s • ej))
      (fderiv ℝ (spacecraftP m G M R_e ω_n k) x ej) 0 := by
    have hcomp := hf0.comp_hasDerivAt 0 hl0
    rw [zero_smul, add_zero] at hcomp
    exact hcomp
  have hj1 : (1 : Fin 6) ≠ j := fun h ↦ by subst h; simp at hj
  have hj3 : (3 : Fin 6) ≠ j := fun h ↦ by subst h; simp at hj
  let d : ℝ :=
    if k.val = 0 ∧ i.val = 3 then (2 * ω_n / m) * t
    else if k.val = 1 ∧ i.val = 1 then -((2 * ω_n / m) * t)
    else 0
  have hshift : (fun s : ℝ ↦ spacecraftP m G M R_e ω_n k ((x + t • ei) + s • ej)) =
      fun s : ℝ ↦ spacecraftP m G M R_e ω_n k (x + s • ej) + d := by
    ext s
    have hcomm : (x + t • ei) + s • ej = (x + s • ej) + t • ei := by abel
    rw [hcomm]
    dsimp [ei, d]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact absurd hi (by decide)
      · rw [spacecraftP_zero, spacecraftP_zero,
          spacecraftRadiusSq_add_odd_smul R_e (x + s • ej) 1 (by decide) t]
        simp
      · exact absurd hi (by decide)
      · rw [spacecraftP_zero, spacecraftP_zero,
          spacecraftRadiusSq_add_odd_smul R_e (x + s • ej) 3 (by decide) t]
        dsimp [ej]
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hj3, mul_one, mul_zero, add_zero]
        norm_num
        ring
      · exact absurd hi (by decide)
      · rw [spacecraftP_zero, spacecraftP_zero,
          spacecraftRadiusSq_add_odd_smul R_e (x + s • ej) 5 (by decide) t]
        simp
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact absurd hi (by decide)
      · rw [spacecraftP_one, spacecraftP_one,
          spacecraftRadiusSq_add_odd_smul R_e (x + s • ej) 1 (by decide) t]
        dsimp [ej]
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hj1, mul_one, mul_zero, add_zero]
        norm_num
        ring
      · exact absurd hi (by decide)
      · rw [spacecraftP_one, spacecraftP_one,
          spacecraftRadiusSq_add_odd_smul R_e (x + s • ej) 3 (by decide) t]
        simp
      · exact absurd hi (by decide)
      · rw [spacecraftP_one, spacecraftP_one,
          spacecraftRadiusSq_add_odd_smul R_e (x + s • ej) 5 (by decide) t]
        simp
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact absurd hi (by decide)
      · rw [spacecraftP_two, spacecraftP_two,
          spacecraftRadiusSq_add_odd_smul R_e (x + s • ej) 1 (by decide) t]
        simp
      · exact absurd hi (by decide)
      · rw [spacecraftP_two, spacecraftP_two,
          spacecraftRadiusSq_add_odd_smul R_e (x + s • ej) 3 (by decide) t]
        simp
      · exact absurd hi (by decide)
      · rw [spacecraftP_two, spacecraftP_two,
          spacecraftRadiusSq_add_odd_smul R_e (x + s • ej) 5 (by decide) t]
        simp
  rw [hshift] at hc1
  exact hc1.unique (hc0.add_const d)

private lemma secondPartialCoord_spacecraftP_odd_even (m G M R_e ω_n : ℝ) (k : Fin 3)
    (i j : Fin 6) (hi : i.val % 2 = 1) (hj : j.val % 2 = 0)
    {x : Fin 6 → ℝ} (hx : x ∈ spacecraftOrbitalDomain R_e) :
    secondPartialCoord i j (spacecraftP m G M R_e ω_n k) x = 0 := by
  rw [secondPartialCoord_def]
  have hsmooth := (spacecraftP_contDiffOn m G M R_e ω_n k).contDiffAt
    ((spacecraftOrbitalDomain_isOpen R_e).mem_nhds hx)
  have hdiff_j : DifferentiableAt ℝ (partialCoord j (spacecraftP m G M R_e ω_n k)) x := by
    have hfn : partialCoord j (spacecraftP m G M R_e ω_n k) =
        fun y ↦ fderiv ℝ (spacecraftP m G M R_e ω_n k) y (Pi.single j (1 : ℝ)) := by
      ext y
      rw [partialCoord_def]
    rw [hfn]
    have hfd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fderiv ℝ (spacecraftP m G M R_e ω_n k)) x :=
      hsmooth.fderiv_right (by simp)
    exact (hfd.differentiableAt (by simp)).clm_apply (differentiableAt_const _)
  refine partialCoord_eq_of_hasDerivAt hdiff_j i ?_
  have hline : (fun t : ℝ ↦
      partialCoord j (spacecraftP m G M R_e ω_n k) (x + t • (Pi.single i 1 : Fin 6 → ℝ))) =
      fun _ : ℝ ↦ partialCoord j (spacecraftP m G M R_e ω_n k) x := by
    ext t
    exact partialCoord_spacecraftP_even_add_odd m G M R_e ω_n k i j hi hj hx t
  rw [hline]
  exact hasDerivAt_const 0 _

/-- **Section 5.2 verification**: the spacecraft relative motion system (`spacecraftP`) satisfies
the multi-output Pascal--Hessian condition (`SatisfiesMultiPascalHessian 3 2`) on the entire
physical orbital domain `spacecraftOrbitalDomain R_e` (`FMCF_arXiv.tex` `(883)`). -/
theorem spacecraftP_satisfiesMultiPascalHessian (m G M R_e ω_n : ℝ) :
    SatisfiesMultiPascalHessian 3 2 (by decide) (spacecraftP m G M R_e ω_n)
      (spacecraftOrbitalDomain R_e) := by
  rw [satisfiesMultiPascalHessian_def]
  intro k x hx i j
  dsimp only
  have hi2 : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  have hj2 : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
  rcases hi2 with hi0 | hi1 <;> rcases hj2 with hj0 | hj1
  · have hlt : i.val % 2 + j.val % 2 < 2 := by omega
    simp only [hlt, ↓reduceDIte]
    have ha_eq : (⟨2 * (i.val / 2), by omega⟩ : Fin 6) = i := by
      ext
      dsimp
      omega
    have hb_eq : (⟨2 * (j.val / 2) + (i.val % 2 + j.val % 2), by omega⟩ : Fin 6) = j := by
      ext
      dsimp
      omega
    rw [ha_eq, hb_eq]
    have hch : Nat.choose (i.val % 2 + j.val % 2) (i.val % 2) = 1 := by
      rw [hi0, hj0]
      rfl
    rw [hch, Nat.cast_one, one_mul]
  · have hlt : i.val % 2 + j.val % 2 < 2 := by omega
    simp only [hlt, ↓reduceDIte]
    have ha_eq : (⟨2 * (i.val / 2), by omega⟩ : Fin 6) = i := by
      ext
      dsimp
      omega
    have hb_eq : (⟨2 * (j.val / 2) + (i.val % 2 + j.val % 2), by omega⟩ : Fin 6) = j := by
      ext
      dsimp
      omega
    rw [ha_eq, hb_eq]
    have hch : Nat.choose (i.val % 2 + j.val % 2) (i.val % 2) = 1 := by
      rw [hi0, hj1]
      rfl
    rw [hch, Nat.cast_one, one_mul]
  · have hlt : i.val % 2 + j.val % 2 < 2 := by omega
    simp only [hlt, ↓reduceDIte]
    have hb_odd : (⟨2 * (j.val / 2) + (i.val % 2 + j.val % 2), by omega⟩ : Fin 6).val % 2 = 1 := by
      dsimp
      omega
    rw [secondPartialCoord_spacecraftP_odd_even m G M R_e ω_n k i j hi1 hj0 hx,
      secondPartialCoord_spacecraftP_odd_right m G M R_e ω_n k _ _ hb_odd hx,
      mul_zero]
  · have hnlt : ¬ (i.val % 2 + j.val % 2 < 2) := by omega
    simp only [hnlt, ↓reduceDIte]
    exact secondPartialCoord_spacecraftP_odd_right m G M R_e ω_n k i j hj1 hx

/-- Zeroth multi-output integral generator `B_{k, 0}(y) = p_k(y, 0)` (`FMCF_arXiv.tex` `(887)`). -/
theorem multiPascalHessianB_spacecraftP_zero (m G M R_e ω_n : ℝ) (k : Fin 3) (y : Fin 3 → ℝ) :
    multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) k 0 y =
      spacecraftP m G M R_e ω_n k (multiSectionEmbed 3 2 (by decide) y) :=
  multiPascalHessianB_zero (ω := 3) (v := 2) (by decide) (spacecraftP m G M R_e ω_n) k y

private lemma integral_partialCoord_spacecraftP_section (m G M R_e ω_n : ℝ) (k : Fin 3)
    (j : Fin 3) (y : Fin 3 → ℝ) :
    (∫ s in (0 : ℝ)..y j,
      partialCoord ⟨2 * j.val + 1, by omega⟩ (spacecraftP m G M R_e ω_n k)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec j y s))) =
      (if k.val = 0 ∧ j.val = 1 then 2 * ω_n / m
       else if k.val = 1 ∧ j.val = 0 then -(2 * ω_n / m)
       else 0) * y j := by
  let c : ℝ :=
    if k.val = 0 ∧ j.val = 1 then 2 * ω_n / m
    else if k.val = 1 ∧ j.val = 0 then -(2 * ω_n / m)
    else 0
  have hae : ∀ s : ℝ, s ≠ (if j.val = 0 then -R_e else 0) →
      partialCoord ⟨2 * j.val + 1, by omega⟩ (spacecraftP m G M R_e ω_n k)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec j y s)) = c := by
    intro s hs
    have horb : multiSectionEmbed 3 2 (by decide) (prefixOutputVec j y s) ∈
        spacecraftOrbitalDomain R_e := by
      rw [mem_spacecraftOrbitalDomain, spacecraftRadiusSq_apply]
      have h0 : multiSectionEmbed 3 2 (by decide) (prefixOutputVec j y s) 0 =
          prefixOutputVec j y s 0 :=
        multiSectionEmbed_blockStart 3 2 (by decide) (prefixOutputVec j y s) 0
      have h2 : multiSectionEmbed 3 2 (by decide) (prefixOutputVec j y s) 2 =
          prefixOutputVec j y s 1 :=
        multiSectionEmbed_blockStart 3 2 (by decide) (prefixOutputVec j y s) 1
      have h4 : multiSectionEmbed 3 2 (by decide) (prefixOutputVec j y s) 4 =
          prefixOutputVec j y s 2 :=
        multiSectionEmbed_blockStart 3 2 (by decide) (prefixOutputVec j y s) 2
      rw [h0, h2, h4]
      fin_cases j <;> dsimp only at hs ⊢
      · norm_num at hs
        have hself : prefixOutputVec 0 y s 0 = s := prefixOutputVec_self 0 y s
        have hgt1 : prefixOutputVec 0 y s 1 = 0 := prefixOutputVec_gt 0 1 (by decide) y s
        have hgt2 : prefixOutputVec 0 y s 2 = 0 := prefixOutputVec_gt 0 2 (by decide) y s
        simp only [Fin.zero_eta, hself, hgt1, hgt2]
        have hne : R_e + s ≠ 0 := fun h ↦ hs (by linarith)
        have hpos : 0 < (R_e + s) ^ 2 := sq_pos_of_ne_zero hne
        linarith
      · norm_num at hs
        have hself : prefixOutputVec 1 y s 1 = s := prefixOutputVec_self 1 y s
        have hgt2 : prefixOutputVec 1 y s 2 = 0 := prefixOutputVec_gt 1 2 (by decide) y s
        simp only [Fin.mk_one, hself, hgt2]
        have hpos : 0 < s ^ 2 := sq_pos_of_ne_zero hs
        have hsq0 : 0 ≤ (R_e + prefixOutputVec 1 y s 0) ^ 2 := sq_nonneg _
        linarith
      · norm_num at hs
        have hself : prefixOutputVec 2 y s 2 = s := prefixOutputVec_self 2 y s
        have h2eq : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
        simp only [h2eq, hself]
        have hpos : 0 < s ^ 2 := sq_pos_of_ne_zero hs
        have hsq0 : 0 ≤ (R_e + prefixOutputVec 2 y s 0) ^ 2 := sq_nonneg _
        have hsq1 : 0 ≤ prefixOutputVec 2 y s 1 ^ 2 := sq_nonneg _
        linarith
    have hodd : (⟨2 * j.val + 1, by omega⟩ : Fin 6).val % 2 = 1 := by
      dsimp only
      omega
    rw [partialCoord_spacecraftP_odd_on_orbitalDomain m G M R_e ω_n k
      ⟨2 * j.val + 1, by omega⟩ hodd horb]
    dsimp [c]
    fin_cases k <;> fin_cases j <;> simp
  have hae_eq : (fun s : ℝ ↦
      partialCoord ⟨2 * j.val + 1, by omega⟩ (spacecraftP m G M R_e ω_n k)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec j y s))) =ᶠ[
      MeasureTheory.ae MeasureTheory.volume] fun _ ↦ c := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (t := {if j.val = 0 then -R_e else 0}) ?_
      (MeasureTheory.measure_singleton _)
    intro s hs
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hs ⊢
    by_contra hne
    exact hs (hae s hne)
  rw [intervalIntegral.integral_congr_ae (hae_eq.mono fun s hs _ ↦ hs),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- First multi-output integral generator `B_{0, 1}(y) = (2 ω_n / m) y₂` for the radial channel
(arising from the Coriolis coupling `-2 ω_n v₂ / m` in `p₁`). -/
theorem multiPascalHessianB_spacecraftP_one_zero (m G M R_e ω_n : ℝ) (y : Fin 3 → ℝ) :
    multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 0 1 y =
      (2 * ω_n / m) * y 1 := by
  have hpos := multiPascalHessianB_pos (ω := 3) (v := 2) (by decide)
    (spacecraftP m G M R_e ω_n) 0 1 (by decide) y
  rw [hpos, Fin.sum_univ_three]
  simp only [Fin.val_one]
  have h0 : (∫ s in (0 : ℝ)..y 0,
      partialCoord ⟨2 * (0 : Fin 3).val + 1, by decide⟩ (spacecraftP m G M R_e ω_n 0)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec 0 y s))) =
      0 * y 0 := by
    simpa using integral_partialCoord_spacecraftP_section m G M R_e ω_n 0 0 y
  have h1 : (∫ s in (0 : ℝ)..y 1,
      partialCoord ⟨2 * (1 : Fin 3).val + 1, by decide⟩ (spacecraftP m G M R_e ω_n 0)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec 1 y s))) =
      (2 * ω_n / m) * y 1 := by
    simpa using integral_partialCoord_spacecraftP_section m G M R_e ω_n 0 1 y
  have h2 : (∫ s in (0 : ℝ)..y 2,
      partialCoord ⟨2 * (2 : Fin 3).val + 1, by decide⟩ (spacecraftP m G M R_e ω_n 0)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec 2 y s))) =
      0 * y 2 := by
    simpa using integral_partialCoord_spacecraftP_section m G M R_e ω_n 0 2 y
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  ring

/-- First multi-output integral generator `B_{1, 1}(y) = -(2 ω_n / m) y₁` for the along-track
channel (arising from the Coriolis coupling `2 ω_n v₁ / m` in `p₂`). -/
theorem multiPascalHessianB_spacecraftP_one_one (m G M R_e ω_n : ℝ) (y : Fin 3 → ℝ) :
    multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 1 1 y =
      -(2 * ω_n / m) * y 0 := by
  have hpos := multiPascalHessianB_pos (ω := 3) (v := 2) (by decide)
    (spacecraftP m G M R_e ω_n) 1 1 (by decide) y
  rw [hpos, Fin.sum_univ_three]
  simp only [Fin.val_one]
  have h0 : (∫ s in (0 : ℝ)..y 0,
      partialCoord ⟨2 * (0 : Fin 3).val + 1, by decide⟩ (spacecraftP m G M R_e ω_n 1)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec 0 y s))) =
      -(2 * ω_n / m) * y 0 := by
    simpa using integral_partialCoord_spacecraftP_section m G M R_e ω_n 1 0 y
  have h1 : (∫ s in (0 : ℝ)..y 1,
      partialCoord ⟨2 * (1 : Fin 3).val + 1, by decide⟩ (spacecraftP m G M R_e ω_n 1)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec 1 y s))) =
      0 * y 1 := by
    simpa using integral_partialCoord_spacecraftP_section m G M R_e ω_n 1 1 y
  have h2 : (∫ s in (0 : ℝ)..y 2,
      partialCoord ⟨2 * (2 : Fin 3).val + 1, by decide⟩ (spacecraftP m G M R_e ω_n 1)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec 2 y s))) =
      0 * y 2 := by
    simpa using integral_partialCoord_spacecraftP_section m G M R_e ω_n 1 2 y
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  ring

/-- First multi-output integral generator `B_{2, 1}(y) = 0` for the out-of-plane channel
(note that `FMCF_arXiv.tex:888--890` erroneously states `B_{k, 1}(y) = 0` for all `k = 1, 2, 3`;
see `erratum_spacecraftB1_counterexample` in `ErrataCounterexamples.lean`). -/
theorem multiPascalHessianB_spacecraftP_one_two (m G M R_e ω_n : ℝ) (y : Fin 3 → ℝ) :
    multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 2 1 y = 0 := by
  have hpos := multiPascalHessianB_pos (ω := 3) (v := 2) (by decide)
    (spacecraftP m G M R_e ω_n) 2 1 (by decide) y
  rw [hpos, Fin.sum_univ_three]
  simp only [Fin.val_one]
  have h0 : (∫ s in (0 : ℝ)..y 0,
      partialCoord ⟨2 * (0 : Fin 3).val + 1, by decide⟩ (spacecraftP m G M R_e ω_n 2)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec 0 y s))) =
      0 * y 0 := by
    simpa using integral_partialCoord_spacecraftP_section m G M R_e ω_n 2 0 y
  have h1 : (∫ s in (0 : ℝ)..y 1,
      partialCoord ⟨2 * (1 : Fin 3).val + 1, by decide⟩ (spacecraftP m G M R_e ω_n 2)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec 1 y s))) =
      0 * y 1 := by
    simpa using integral_partialCoord_spacecraftP_section m G M R_e ω_n 2 1 y
  have h2 : (∫ s in (0 : ℝ)..y 2,
      partialCoord ⟨2 * (2 : Fin 3).val + 1, by decide⟩ (spacecraftP m G M R_e ω_n 2)
        (multiSectionEmbed 3 2 (by decide) (prefixOutputVec 2 y s))) =
      0 * y 2 := by
    simpa using integral_partialCoord_spacecraftP_section m G M R_e ω_n 2 2 y
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  ring

/-- In the non-rotating frame (`ω_n = 0`), `B_{k, 1}(y) = 0` for every channel `k = 0, 1, 2`. -/
theorem multiPascalHessianB_spacecraftP_one_of_omega_zero (m G M R_e : ℝ) (k : Fin 3)
    (y : Fin 3 → ℝ) :
    multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e 0) k 1 y = 0 := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact (multiPascalHessianB_spacecraftP_one_zero m G M R_e 0 y).trans (by ring)
  · exact (multiPascalHessianB_spacecraftP_one_one m G M R_e 0 y).trans (by ring)
  · exact multiPascalHessianB_spacecraftP_one_two m G M R_e 0 y

private lemma iterMultiTotalDeriv32_one_linear (c0 c1 c2 : ℝ) (x : Fin 6 → ℝ) :
    iterMultiTotalDeriv 3 2 1
      (fun z : Fin 6 → ℝ ↦
        c0 * multiOutputProj 3 2 (by decide) z 0 +
        c1 * multiOutputProj 3 2 (by decide) z 1 +
        c2 * multiOutputProj 3 2 (by decide) z 2) x =
      c0 * x 1 + c1 * x 3 + c2 * x 5 := by
  rw [iterMultiTotalDeriv_succ, iterMultiTotalDeriv_zero, multiTotalDerivOp_def,
    Fin.sum_univ_three]
  have h1 : (Finset.univ : Finset (Fin 1)) = {⟨0, by decide⟩} := by
    ext l
    fin_cases l
    simp
  simp only [h1, Finset.sum_singleton, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : Fin 6 → ℝ ↦
        c0 * multiOutputProj 3 2 (by decide) z 0 +
        c1 * multiOutputProj 3 2 (by decide) z 1 +
        c2 * multiOutputProj 3 2 (by decide) z 2) := by
    have hfn : (fun z : Fin 6 → ℝ ↦
        c0 * multiOutputProj 3 2 (by decide) z 0 +
        c1 * multiOutputProj 3 2 (by decide) z 1 +
        c2 * multiOutputProj 3 2 (by decide) z 2) =
        fun z : Fin 6 → ℝ ↦ c0 * z 0 + c1 * z 2 + c2 * z 4 := by
      ext z
      simp [multiOutputProj_apply]
    rw [hfn]
    exact ((contDiff_const.mul (contDiff_coord_fin 0)).add
      (contDiff_const.mul (contDiff_coord_fin 2))).add
      (contDiff_const.mul (contDiff_coord_fin 4))
  have hdiff := (hsmooth.contDiffAt (x := x)).differentiableAt (by simp)
  have hp0 : partialCoord 0
      (fun z : Fin 6 → ℝ ↦
        c0 * multiOutputProj 3 2 (by decide) z 0 +
        c1 * multiOutputProj 3 2 (by decide) z 1 +
        c2 * multiOutputProj 3 2 (by decide) z 2) x = c0 := by
    refine partialCoord_eq_of_hasDerivAt hdiff 0 ?_
    have hline : (fun t : ℝ ↦
        c0 * multiOutputProj 3 2 (by decide) (x + t • (Pi.single 0 1 : Fin 6 → ℝ)) 0 +
        c1 * multiOutputProj 3 2 (by decide) (x + t • (Pi.single 0 1 : Fin 6 → ℝ)) 1 +
        c2 * multiOutputProj 3 2 (by decide) (x + t • (Pi.single 0 1 : Fin 6 → ℝ)) 2) =
        fun t : ℝ ↦ (c0 * x 0 + c1 * x 2 + c2 * x 4) + c0 * t := by
      ext t
      simp [multiOutputProj_apply]
      ring
    rw [hline]
    have hd := ((hasDerivAt_id (0 : ℝ)).const_mul c0).const_add (c0 * x 0 + c1 * x 2 + c2 * x 4)
    simpa using hd
  have hp2 : partialCoord 2
      (fun z : Fin 6 → ℝ ↦
        c0 * multiOutputProj 3 2 (by decide) z 0 +
        c1 * multiOutputProj 3 2 (by decide) z 1 +
        c2 * multiOutputProj 3 2 (by decide) z 2) x = c1 := by
    refine partialCoord_eq_of_hasDerivAt hdiff 2 ?_
    have hline : (fun t : ℝ ↦
        c0 * multiOutputProj 3 2 (by decide) (x + t • (Pi.single 2 1 : Fin 6 → ℝ)) 0 +
        c1 * multiOutputProj 3 2 (by decide) (x + t • (Pi.single 2 1 : Fin 6 → ℝ)) 1 +
        c2 * multiOutputProj 3 2 (by decide) (x + t • (Pi.single 2 1 : Fin 6 → ℝ)) 2) =
        fun t : ℝ ↦ (c0 * x 0 + c1 * x 2 + c2 * x 4) + c1 * t := by
      ext t
      simp [multiOutputProj_apply]
      ring
    rw [hline]
    have hd := ((hasDerivAt_id (0 : ℝ)).const_mul c1).const_add (c0 * x 0 + c1 * x 2 + c2 * x 4)
    simpa using hd
  have hp4 : partialCoord 4
      (fun z : Fin 6 → ℝ ↦
        c0 * multiOutputProj 3 2 (by decide) z 0 +
        c1 * multiOutputProj 3 2 (by decide) z 1 +
        c2 * multiOutputProj 3 2 (by decide) z 2) x = c2 := by
    refine partialCoord_eq_of_hasDerivAt hdiff 4 ?_
    have hline : (fun t : ℝ ↦
        c0 * multiOutputProj 3 2 (by decide) (x + t • (Pi.single 4 1 : Fin 6 → ℝ)) 0 +
        c1 * multiOutputProj 3 2 (by decide) (x + t • (Pi.single 4 1 : Fin 6 → ℝ)) 1 +
        c2 * multiOutputProj 3 2 (by decide) (x + t • (Pi.single 4 1 : Fin 6 → ℝ)) 2) =
        fun t : ℝ ↦ (c0 * x 0 + c1 * x 2 + c2 * x 4) + c2 * t := by
      ext t
      simp [multiOutputProj_apply]
      ring
    rw [hline]
    have hd := ((hasDerivAt_id (0 : ℝ)).const_mul c2).const_add (c0 * x 0 + c1 * x 2 + c2 * x 4)
    simpa using hd
  have hidx0 : (⟨0, by omega⟩ : Fin 6) = 0 := rfl
  have hidx1 : (⟨1, by omega⟩ : Fin 6) = 1 := rfl
  have hidx2 : (⟨2, by omega⟩ : Fin 6) = 2 := rfl
  have hidx3 : (⟨3, by omega⟩ : Fin 6) = 3 := rfl
  have hidx4 : (⟨4, by omega⟩ : Fin 6) = 4 := rfl
  have hidx5 : (⟨5, by omega⟩ : Fin 6) = 5 := rfl
  simp only [hidx0, hidx1, hidx2, hidx3, hidx4, hidx5, hp0, hp2, hp4]
  ring

/-- Exact explicit multi-output FMS decomposition
`p_k(x) = B_{k, 0}(y) + D B_{k, 1}(y)` (`FMCF_arXiv.tex` `(687)`) for `spacecraftP`. -/
theorem spacecraftP_fms_decomposition (m G M R_e ω_n : ℝ) (k : Fin 3) (x : Fin 6 → ℝ) :
    spacecraftP m G M R_e ω_n k x =
      ∑ r : Fin 2,
        iterMultiTotalDeriv 3 2 r.val
          (fun z ↦ multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) k r
            (multiOutputProj 3 2 (by decide) z)) x := by
  rw [Fin.sum_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one]
  simp only [iterMultiTotalDeriv_zero, multiPascalHessianB_spacecraftP_zero]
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
    multiSectionEmbed32_odd _ 1 (by decide)
  have h3 : multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x) 3 = 0 :=
    multiSectionEmbed32_odd _ 3 (by decide)
  have hsec_sq : spacecraftRadiusSq R_e
      (multiSectionEmbed 3 2 (by decide) (multiOutputProj 3 2 (by decide) x)) =
      spacecraftRadiusSq R_e x := by
    simp only [spacecraftRadiusSq_apply, h0, h2, h4]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hB1 : (fun z : Fin 6 → ℝ ↦
        multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 0 1
          (multiOutputProj 3 2 (by decide) z)) =
        fun z : Fin 6 → ℝ ↦
          0 * multiOutputProj 3 2 (by decide) z 0 +
          (2 * ω_n / m) * multiOutputProj 3 2 (by decide) z 1 +
          0 * multiOutputProj 3 2 (by decide) z 2 := by
      ext z
      simp only [multiPascalHessianB_spacecraftP_one_zero]
      ring
    rw [hB1, iterMultiTotalDeriv32_one_linear]
    simp only [spacecraftP_zero, h0, h3, hsec_sq]
    ring
  · have hB1 : (fun z : Fin 6 → ℝ ↦
        multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 1 1
          (multiOutputProj 3 2 (by decide) z)) =
        fun z : Fin 6 → ℝ ↦
          (-(2 * ω_n / m)) * multiOutputProj 3 2 (by decide) z 0 +
          0 * multiOutputProj 3 2 (by decide) z 1 +
          0 * multiOutputProj 3 2 (by decide) z 2 := by
      ext z
      simp only [multiPascalHessianB_spacecraftP_one_one]
      ring
    rw [hB1, iterMultiTotalDeriv32_one_linear]
    simp only [spacecraftP_one, h2, h1, hsec_sq]
    ring
  · have hB1 : (fun z : Fin 6 → ℝ ↦
        multiPascalHessianB 3 2 (by decide) (spacecraftP m G M R_e ω_n) 2 1
          (multiOutputProj 3 2 (by decide) z)) =
        fun z : Fin 6 → ℝ ↦
          0 * multiOutputProj 3 2 (by decide) z 0 +
          0 * multiOutputProj 3 2 (by decide) z 1 +
          0 * multiOutputProj 3 2 (by decide) z 2 := by
      ext z
      simp only [multiPascalHessianB_spacecraftP_one_two]
      ring
    rw [hB1, iterMultiTotalDeriv32_one_linear]
    simp only [spacecraftP_two, h4, hsec_sq]
    ring

end Papers.arxiv_2608_18804
