module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Gelsleichter Probst Curtarelli,
   Stephan Paul, and Anderson Wedderhoff Spengler, "Direction-of-Arrival and Noise Covariance
   Matrix joint estimation for beamforming", arXiv:2511.10639 (v1),
   https://arxiv.org/abs/2511.10639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2511_10639.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Direction-of-Arrival Broadband Cost Gradients and Pairwise Reductions

Formalizes Section 3.2 (DoA estimation) of Curtarelli, Paul, and Spengler, *"Direction-of-Arrival
and Noise Covariance Matrix joint estimation for beamforming"* (`arXiv:2511.10639v1`), proved
under standard Lean axioms:
1. Relative-coordinate steering matrix (`relBarRpEntry`, `binRelBarRp`), planar agreement with
   `outerSelf (binSteeringVec arr ...)`, and planar Hermitian symmetry.
2. Broadband DoA cost/Lagrangian (`doaBroadbandCost`, `doaLagrangian`), sensitivity and residual
   weights (`doaF1`, `doaF2`, `doaPairG`), shift invariance when `r_{[i,i]} = 0`, and exact
   `HasDerivAt` formulas for `∂ℱ/∂θ_b`, `∂ℱ/∂φ_b`, `∂ℒ/∂θ_b`, and `∂ℒ/∂φ_b`.
3. Pair reversal (`doaF1_swap`, `doaF2_swap`), planar antisymmetry
   `doaPairG_swap_of_planar_hermitian`, and non-planar counterexample
   `exists_nonPlanar_doaPairG_swap_ne` proving `λ = 0` is essential.
4. Upper-triangular `i < j` paired derivatives (`approxGradTheta`, `approxGradPhi`,
   `hasDerivAt_doaLagrangian_theta_paired_planar`, and
   `hasDerivAt_doaLagrangian_phi_paired_planar`).

## Main declarations

- `Papers.arxiv_2511_10639.relBarRpEntry`, `Papers.arxiv_2511_10639.binRelBarRp`,
  `Papers.arxiv_2511_10639.outerSelf_binSteeringVec_eq_binRelBarRp_of_planar`,
  `Papers.arxiv_2511_10639.isHermitian_binRelBarRp_of_planar`.
- `Papers.arxiv_2511_10639.doaBroadbandCost`, `Papers.arxiv_2511_10639.doaLagrangian`,
  `Papers.arxiv_2511_10639.doaLagrangian_zero_zeta`,
  `Papers.arxiv_2511_10639.doaF1`, `Papers.arxiv_2511_10639.doaF2`,
  `Papers.arxiv_2511_10639.doaPairG`,
  `Papers.arxiv_2511_10639.doaPairG_printed_eq_of_diag_zero`,
  `Papers.arxiv_2511_10639.hasDerivAt_doaLagrangian_theta`,
  `Papers.arxiv_2511_10639.hasDerivAt_doaLagrangian_phi`.
- `Papers.arxiv_2511_10639.doaPairG_swap_of_planar_hermitian`,
  `Papers.arxiv_2511_10639.exists_nonPlanar_doaPairG_swap_ne`,
  `Papers.arxiv_2511_10639.approxGradTheta`, `Papers.arxiv_2511_10639.approxGradPhi`,
  `Papers.arxiv_2511_10639.hasDerivAt_doaLagrangian_theta_paired_planar`,
  `Papers.arxiv_2511_10639.hasDerivAt_doaLagrangian_phi_paired_planar`.

## Source correspondence

- `parts/3.DoaEstimation.tex` (`arXiv:2511.10639v1`, Section 3.2, lines 127–178): relative
  interference matrix `R̄_{p;j}(θ_b, φ_b)` (lines 131–135); angular Lagrangian derivatives
  (`\label{eq:sec3:pdv_lagrangian_theta}`, lines 136–143)
  and factors `f_{1;j}`, `f_{2;j}`, `G_j` (`\label{eqs:sec3:parameters_pdv_lagrangian_dirs}`,
  lines 145–150); pair reversal (lines 152–167); and simplified `i < j` paired derivatives
  (`\label{eqs:sec3:pdv_cost_angles_simplified}`, lines 169–173).

## Formalization Notes

Documents and resolves the non-planar pair-reversal discrepancy in `parts/3.DoaEstimation.tex` of
`arXiv:2511.10639v1` (see `README.md#formalization-notes`; the omitted `-4π f₀ / (K c)` factor
in Eq. (28) is formalized in `DoaApproximations.lean`):
- Antisymmetry `G_{-j}(θ_b, φ_b) = -G_j(θ_b, φ_b)` (line 159) holds on planar arrays (`λ = 0`)
  with Hermitian covariances (`doaPairG_swap_of_planar_hermitian`), but fails on non-planar 3D
  arrays (`λ ≠ 0`) under `(r_j, ψ_j + π, -λ_j)` (`exists_nonPlanar_doaPairG_swap_ne`). (Line 150
  writes `R_{ỹ}[k] - R_{y,ε}[k]` instead of `R_{ỹ}[k] - R_y[k]`, which agrees on `G_j` when
  `r_{[i,i]} = 0` by `doaPairG_printed_eq_of_diag_zero`.)
-/

public section

open Complex Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2511_10639

/-! ### 1. Relative-coordinate interference steering matrix `R̄_p(θ, φ)` -/

/-- Complex phase entry `exp (-i α r cos (θ - ψ) cos (φ - λ))` of the relative-coordinate
interference steering matrix. -/
noncomputable def relBarRpEntry (α r ψ lam θ φ : ℝ) : ℂ :=
  Complex.exp (-((α * r * Real.cos (θ - ψ) * Real.cos (φ - lam) : ℝ) : ℂ) * Complex.I)

theorem relBarRpEntry_def (α r ψ lam θ φ : ℝ) :
    relBarRpEntry α r ψ lam θ φ =
      Complex.exp (-((α * r * Real.cos (θ - ψ) * Real.cos (φ - lam) : ℝ) : ℂ) * Complex.I) := by
  rfl

@[simp] theorem relBarRpEntry_zero_radius (α ψ lam θ φ : ℝ) : relBarRpEntry α 0 ψ lam θ φ = 1 := by
  simp [relBarRpEntry_def]

@[simp] theorem relBarRpEntry_zero_alpha (r ψ lam θ φ : ℝ) : relBarRpEntry 0 r ψ lam θ φ = 1 := by
  simp [relBarRpEntry_def]

/-- Conjugate-symmetry identity for planar relative coordinates (`λ = 0`): reversing a sensor pair
via `r₂ = r₁` and `ψ₂ = ψ₁ + π` conjugates `relBarRpEntry`. -/
theorem relBarRpEntry_swap_of_planar {α r₁ r₂ ψ₁ ψ₂ θ φ : ℝ}
    (hr : r₂ = r₁) (hψ : ψ₂ = ψ₁ + Real.pi) :
    relBarRpEntry α r₂ ψ₂ 0 θ φ = star (relBarRpEntry α r₁ ψ₁ 0 θ φ) := by
  rw [relBarRpEntry_def, relBarRpEntry_def, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hcos : Real.cos (θ - ψ₂) = -Real.cos (θ - ψ₁) := by
    rw [hψ, show θ - (ψ₁ + Real.pi) = (θ - ψ₁) - Real.pi by ring, Real.cos_sub_pi]
  rw [hr, hcos]; congr 1; push_cast; ring

/-- Frequency-bin relative interference steering matrix `R̄_p(θ, φ)[k]` parameterized by pairwise
relative spherical coordinates `(r i j, ψ i j, lam i j)`. -/
noncomputable def binRelBarRp {M : ℕ} (k : ℕ) (f₀ : ℝ) (K : ℕ) (c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (θ φ : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ relBarRpEntry (waveNumberBin k f₀ K c) (r i j) (ψ i j) (lam i j) θ φ

theorem binRelBarRp_def {M : ℕ} (k : ℕ) (f₀ : ℝ) (K : ℕ) (c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (θ φ : ℝ) :
    binRelBarRp k f₀ K c r ψ lam θ φ = Matrix.of fun i j ↦
      relBarRpEntry (waveNumberBin k f₀ K c) (r i j) (ψ i j) (lam i j) θ φ := by rfl

@[simp] theorem binRelBarRp_apply {M : ℕ} (k : ℕ) (f₀ : ℝ) (K : ℕ) (c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (θ φ : ℝ) (i j : Fin M) :
    binRelBarRp k f₀ K c r ψ lam θ φ i j =
      relBarRpEntry (waveNumberBin k f₀ K c) (r i j) (ψ i j) (lam i j) θ φ := by rfl

/-- For any planar sensor array `arr`, `outerSelf (binSteeringVec ...)` agrees entrywise with
`binRelBarRp ... r ψ 0` whenever `(r i j, ψ i j)` are the horizontal polar coordinates of the
displacement from sensor `j` to sensor `i`. -/
theorem outerSelf_binSteeringVec_eq_binRelBarRp_of_planar {M : ℕ} {arr : SensorArray M}
    (hpl : arr.IsPlanar) (k : ℕ) (f₀ : ℝ) (K : ℕ) (c : ℝ) (r ψ : Fin M → Fin M → ℝ)
    (hdx : ∀ i j : Fin M, (arr.sensors i).radius * Real.cos (arr.sensors i).azimuth -
      (arr.sensors j).radius * Real.cos (arr.sensors j).azimuth = r i j * Real.cos (ψ i j))
    (hdy : ∀ i j : Fin M, (arr.sensors i).radius * Real.sin (arr.sensors i).azimuth -
      (arr.sensors j).radius * Real.sin (arr.sensors j).azimuth = r i j * Real.sin (ψ i j))
    (θ φ : ℝ) :
    outerSelf (binSteeringVec arr k f₀ K c θ φ) = binRelBarRp k f₀ K c r ψ 0 θ φ := by
  ext i j
  rw [binSteeringVec_def, outerSelf_steeringVec_eq_rel_of_planar hpl _ θ φ (hdx i j) (hdy i j),
    binRelBarRp_apply, relBarRpEntry_def]
  simp only [Pi.zero_apply, sub_zero]

/-- Entrywise conjugate-transpose symmetry of `binRelBarRp` under planar pairwise coordinates. -/
theorem binRelBarRp_conj_entry_of_planar {M : ℕ} (k : ℕ) (f₀ : ℝ) (K : ℕ) (c : ℝ)
    {r ψ lam : Fin M → Fin M → ℝ} (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hlam : ∀ i j, lam i j = 0) (θ φ : ℝ) (i j : Fin M) :
    binRelBarRp k f₀ K c r ψ lam θ φ j i = star (binRelBarRp k f₀ K c r ψ lam θ φ i j) := by
  simp only [binRelBarRp_apply, hlam i j, hlam j i]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact relBarRpEntry_swap_of_planar (hr i j hij) (hψ i j hij)
  · simp [hdiag i]
  · simpa [star_star] using (congrArg star
      (relBarRpEntry_swap_of_planar (α := waveNumberBin k f₀ K c) (θ := θ) (φ := φ)
        (hr j i hji) (hψ j i hji))).symm

/-- Under planar pairwise coordinates (`r i i = 0`, `lam i j = 0`, and `r j i = r i j`,
`ψ j i = ψ i j + π` for `i < j`), `binRelBarRp` is Hermitian. -/
theorem isHermitian_binRelBarRp_of_planar {M : ℕ} (k : ℕ) (f₀ : ℝ) (K : ℕ) (c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hlam : ∀ i j, lam i j = 0) (θ φ : ℝ) :
    (binRelBarRp k f₀ K c r ψ lam θ φ).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, binRelBarRp_conj_entry_of_planar k f₀ K c hdiag hr hψ hlam θ φ i j,
    star_star]

/-! ### 2. Broadband DoA cost, Lagrangian, and exact partial derivatives -/

/-- Broadband Frobenius cost `ℱ(Σ, Θ_b)` as a function of interfering angles `(θ, φ)`. -/
noncomputable def doaBroadbandCost {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) : ℝ :=
  broadbandCost Ry barRx (fun k ↦ binRelBarRp k.1 f₀ K c r ψ lam θ φ) barRγ barRv ε σs

theorem doaBroadbandCost_def {M K : ℕ} (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (f₀ c : ℝ) (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ =
      broadbandCost Ry barRx (fun k ↦ binRelBarRp k.1 f₀ K c r ψ lam θ φ) barRγ barRv ε σs := by
  rfl

/-- Broadband slack-variable Lagrangian `ℒ(Σ, Θ_b, ζ, μ)` as a function of `(θ, φ)`. -/
noncomputable def doaLagrangian {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ φ : ℝ) : ℝ :=
  lagrangian Ry barRx (fun k ↦ binRelBarRp k.1 f₀ K c r ψ lam θ φ) barRγ barRv ε σs ζ μ

theorem doaLagrangian_def {M K : ℕ} (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (f₀ c : ℝ) (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    doaLagrangian Ry barRx barRγ barRv f₀ c r ψ lam ε σs ζ μ θ φ =
      lagrangian Ry barRx (fun k ↦ binRelBarRp k.1 f₀ K c r ψ lam θ φ) barRγ barRv ε σs ζ μ := by
  rfl

@[simp]
theorem doaLagrangian_zero_zeta {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (f₀ c : ℝ) (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs μ : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    doaLagrangian Ry barRx barRγ barRv f₀ c r ψ lam ε σs 0 μ θ φ =
      doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ := by
  simp [doaLagrangian_def, doaBroadbandCost_def, lagrangian_def]

/-- Azimuth angular sensitivity factor `sin(θ - ψ) cos(φ - λ)`. -/
noncomputable def doaF1 (θ φ ψ lam : ℝ) : ℝ := Real.sin (θ - ψ) * Real.cos (φ - lam)

theorem doaF1_def (θ φ ψ lam : ℝ) : doaF1 θ φ ψ lam = Real.sin (θ - ψ) * Real.cos (φ - lam) := by
  rfl

/-- Elevation angular sensitivity factor `cos(θ - ψ) sin(φ - λ)`. -/
noncomputable def doaF2 (θ φ ψ lam : ℝ) : ℝ := Real.cos (θ - ψ) * Real.sin (φ - lam)

theorem doaF2_def (θ φ ψ lam : ℝ) : doaF2 θ φ ψ lam = Real.cos (θ - ψ) * Real.sin (φ - lam) := by
  rfl

/-- Pairwise broadband cross-spectrum residual weight
`r_{ij} ∑_k k σ_p[k] Im(conj(residual_{ij}[k]) R̄_{p;ij}(θ, φ)[k])`. -/
noncomputable def doaPairG {M K : ℕ} (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (f₀ c : ℝ) (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ)
    (i j : Fin M) : ℝ :=
  r i j * ∑ k : Fin K, (k.1 : ℝ) * σs k .interferer *
    (star (modelResidual (Ry k) (barRx k) (binRelBarRp k.1 f₀ K c r ψ lam θ φ)
        (barRγ k) (barRv k) ε (σs k) i j) *
      relBarRpEntry (waveNumberBin k.1 f₀ K c) (r i j) (ψ i j) (lam i j) θ φ).im

theorem doaPairG_def {M K : ℕ} (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (f₀ c : ℝ) (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ)
    (i j : Fin M) :
    doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j =
      r i j * ∑ k : Fin K, (k.1 : ℝ) * σs k .interferer *
        (star (modelResidual (Ry k) (barRx k) (binRelBarRp k.1 f₀ K c r ψ lam θ φ)
            (barRγ k) (barRv k) ε (σs k) i j) *
          relBarRpEntry (waveNumberBin k.1 f₀ K c) (r i j) (ψ i j) (lam i j) θ φ).im := by rfl

@[simp] theorem doaPairG_diag_of_zero {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0) (ε : ℝ)
    (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) (i : Fin M) :
    doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i i = 0 := by simp [doaPairG_def, hdiag i]

/-- Whenever `∀ i, r i i = 0`, replacing `modelResidual` (`R_{ỹ} - R_y`) by the shifted
difference `R_{ỹ} - R_{y,ε}` leaves `doaPairG` unchanged for every pair `(i, j)`. -/
theorem doaPairG_printed_eq_of_diag_zero {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0) (ε : ℝ)
    (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) (i j : Fin M) :
    r i j * ∑ k : Fin K, (k.1 : ℝ) * σs k .interferer *
        (star ((modeledCMWith (barRx k) (binRelBarRp k.1 f₀ K c r ψ lam θ φ)
            (barRγ k) (barRv k) (σs k .desired) (σs k .interferer) (σs k .isotropic)
            (σs k .white) ε - shiftedObsCov (Ry k) ε) i j) *
          relBarRpEntry (waveNumberBin k.1 f₀ K c) (r i j) (ψ i j) (lam i j) θ φ).im =
      doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j := by
  by_cases hij : i = j
  · subst hij; simp [doaPairG_def, hdiag i]
  · rw [doaPairG_def]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiff : (modeledCMWith (barRx k) (binRelBarRp k.1 f₀ K c r ψ lam θ φ)
          (barRγ k) (barRv k) (σs k .desired) (σs k .interferer) (σs k .isotropic)
          (σs k .white) ε - shiftedObsCov (Ry k) ε) i j =
        modelResidual (Ry k) (barRx k) (binRelBarRp k.1 f₀ K c r ψ lam θ φ)
          (barRγ k) (barRv k) ε (σs k) i j := by
      rw [modelResidual_eq_modeledCMWith_sub, shiftedObsCov_def]
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
    rw [hdiff]

private lemma exp_neg_ofReal_mul_I (x : ℝ) :
    Complex.exp (-((x : ℝ) : ℂ) * Complex.I) = Real.cos x - Real.sin x * Complex.I := by
  rw [show -((x : ℝ) : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma hasDerivAt_normSq_exp_phase {g : ℝ → ℝ} {g' t σp : ℝ} (A : ℂ)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ ‖(σp : ℂ) * Complex.exp (-((g s : ℝ) : ℂ) * Complex.I) + A‖ ^ 2)
      (2 * σp * g' * (star ((σp : ℂ) * Complex.exp (-((g t : ℝ) : ℂ) * Complex.I) + A) *
        Complex.exp (-((g t : ℝ) : ℂ) * Complex.I)).im) t := by
  have hnorm : (fun s : ℝ ↦ ‖(σp : ℂ) * Complex.exp (-((g s : ℝ) : ℂ) * Complex.I) + A‖ ^ 2) =
      fun s : ℝ ↦ (σp * Real.cos (g s) + A.re) ^ 2 + (-(σp * Real.sin (g s)) + A.im) ^ 2 := by
    ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, exp_neg_ofReal_mul_I]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]; ring
  have hu : HasDerivAt (fun s : ℝ ↦ σp * Real.cos (g s) + A.re)
      (-(σp * Real.sin (g t) * g')) t := by
    convert ((hg.cos.const_mul σp).add_const A.re) using 1; ring
  have hv : HasDerivAt (fun s : ℝ ↦ -(σp * Real.sin (g s)) + A.im)
      (-(σp * Real.cos (g t) * g')) t := by
    convert (((hg.sin.const_mul σp).neg).add_const A.im) using 1; ring
  rw [hnorm]; convert (hu.pow 2).add (hv.pow 2) using 1
  rw [exp_neg_ofReal_mul_I, Complex.star_def]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]; ring

private lemma modelResidual_split_interferer {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σ : SourceTag → ℝ) (i j : Fin M) :
    modelResidual Ry barRx barRp barRγ barRv ε σ i j =
      (σ .interferer : ℂ) * barRp i j + ((σ .desired : ℂ) * barRx i j +
        (σ .isotropic : ℂ) * barRγ i j + (σ .white : ℂ) * barRv i j -
        shiftedObsCov Ry ε i j) := by
  rw [modelResidual_def, Matrix.sub_apply, Matrix.sum_apply, sum_sourceTag]
  simp only [Matrix.smul_apply, smul_eq_mul, sourceMatrices_desired,
    sourceMatrices_interferer, sourceMatrices_isotropic, sourceMatrices_white]; ring

private lemma hasDerivAt_doaBroadbandCost_aux {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ)
    (θ_fn φ_fn : ℝ → ℝ) (s₀ : ℝ) (f : Fin M → Fin M → ℝ)
    (hg : ∀ (α : ℝ) (i j : Fin M), HasDerivAt
      (fun t : ℝ ↦ α * r i j * Real.cos (θ_fn t - ψ i j) * Real.cos (φ_fn t - lam i j))
      (-(α * r i j * f i j)) s₀) :
    HasDerivAt
      (fun t : ℝ ↦ doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs (θ_fn t) (φ_fn t))
      (-(4 * Real.pi * f₀ / ((K : ℝ) * c)) * ∑ i : Fin M, ∑ j : Fin M, f i j *
        doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs (θ_fn s₀) (φ_fn s₀) i j) s₀ := by
  simp_rw [doaBroadbandCost_def, broadbandCost_def, freqCost_def,
    Matrix.frobenius_norm_sq_eq_sum_normSq, Complex.normSq_eq_norm_sq]
  have hterm : ∀ (k : Fin K) (i j : Fin M), HasDerivAt
      (fun t : ℝ ↦ ‖modelResidual (Ry k) (barRx k)
          (binRelBarRp k.1 f₀ K c r ψ lam (θ_fn t) (φ_fn t))
          (barRγ k) (barRv k) ε (σs k) i j‖ ^ 2)
      (-(4 * Real.pi * f₀ / ((K : ℝ) * c)) * (f i j * (r i j * ((k.1 : ℝ) * σs k .interferer *
        (star (modelResidual (Ry k) (barRx k)
            (binRelBarRp k.1 f₀ K c r ψ lam (θ_fn s₀) (φ_fn s₀))
            (barRγ k) (barRv k) ε (σs k) i j) *
          relBarRpEntry (waveNumberBin k.1 f₀ K c) (r i j) (ψ i j) (lam i j)
            (θ_fn s₀) (φ_fn s₀)).im)))) s₀ := fun k i j ↦ by
    set α : ℝ := waveNumberBin k.1 f₀ K c
    set A : ℂ := (σs k .desired : ℂ) * barRx k i j + (σs k .isotropic : ℂ) * barRγ k i j +
      (σs k .white : ℂ) * barRv k i j - shiftedObsCov (Ry k) ε i j
    simp_rw [modelResidual_split_interferer]
    convert hasDerivAt_normSq_exp_phase (σp := σs k .interferer) A (hg α i j) using 1
    · rfl
    · change _ = 2 * σs k .interferer * (-(α * r i j * f i j)) *
        (star ((σs k .interferer : ℂ) *
            binRelBarRp k.1 f₀ K c r ψ lam (θ_fn s₀) (φ_fn s₀) i j + A) *
          relBarRpEntry α (r i j) (ψ i j) (lam i j) (θ_fn s₀) (φ_fn s₀)).im
      rw [show α = 2 * Real.pi * ((k.1 : ℝ) * f₀ / ((K : ℝ) * c)) from waveNumberBin_def _ _ _ _]
      ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm k i j
  convert hsum using 1; conv_rhs => simp only [← Finset.mul_sum]
  congr 1; simp only [doaPairG_def, Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Exact partial derivative of `doaBroadbandCost` with respect to azimuth `θ`:
`-(4π f₀ / (K c)) ∑_{i,j} doaF1 θ φ (ψ i j) (lam i j) * doaPairG ... i j`. -/
theorem hasDerivAt_doaBroadbandCost_theta {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs t φ)
      (-(4 * Real.pi * f₀ / ((K : ℝ) * c)) * ∑ i : Fin M, ∑ j : Fin M,
        doaF1 θ φ (ψ i j) (lam i j) * doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j)
      θ := by
  refine hasDerivAt_doaBroadbandCost_aux Ry barRx barRγ barRv f₀ c r ψ lam ε σs
    (fun t ↦ t) (fun _ ↦ φ) θ (fun i j ↦ doaF1 θ φ (ψ i j) (lam i j)) fun α i j ↦ ?_
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t - ψ i j)) (-Real.sin (θ - ψ i j)) θ := by
    simpa using ((hasDerivAt_id θ).sub_const (ψ i j)).cos
  rw [doaF1_def]; convert (hcos.const_mul (α * r i j)).mul_const (Real.cos (φ - lam i j)) using 1
  ring

/-- Exact partial derivative of `doaBroadbandCost` with respect to elevation `φ`:
`-(4π f₀ / (K c)) ∑_{i,j} doaF2 θ φ (ψ i j) (lam i j) * doaPairG ... i j`. -/
theorem hasDerivAt_doaBroadbandCost_phi {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ doaBroadbandCost Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ t)
      (-(4 * Real.pi * f₀ / ((K : ℝ) * c)) * ∑ i : Fin M, ∑ j : Fin M,
        doaF2 θ φ (ψ i j) (lam i j) * doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j)
      φ := by
  refine hasDerivAt_doaBroadbandCost_aux Ry barRx barRγ barRv f₀ c r ψ lam ε σs
    (fun _ ↦ θ) (fun t ↦ t) φ (fun i j ↦ doaF2 θ φ (ψ i j) (lam i j)) fun α i j ↦ ?_
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t - lam i j)) (-Real.sin (φ - lam i j)) φ := by
    simpa using ((hasDerivAt_id φ).sub_const (lam i j)).cos
  rw [doaF2_def]; convert hcos.const_mul (α * r i j * Real.cos (θ - ψ i j)) using 1; ring

/-- Exact partial derivative of `doaLagrangian` with respect to azimuth `θ`. -/
theorem hasDerivAt_doaLagrangian_theta {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv f₀ c r ψ lam ε σs ζ μ t φ)
      (-(4 * Real.pi * f₀ / ((K : ℝ) * c)) * ∑ i : Fin M, ∑ j : Fin M,
        doaF1 θ φ (ψ i j) (lam i j) * doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j)
      θ := by
  simp_rw [doaLagrangian_def, lagrangian_def, ← doaBroadbandCost_def]
  exact (hasDerivAt_doaBroadbandCost_theta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ).sub_const
    (∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2))

/-- Exact partial derivative of `doaLagrangian` with respect to elevation `φ`. -/
theorem hasDerivAt_doaLagrangian_phi {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv f₀ c r ψ lam ε σs ζ μ θ t)
      (-(4 * Real.pi * f₀ / ((K : ℝ) * c)) * ∑ i : Fin M, ∑ j : Fin M,
        doaF2 θ φ (ψ i j) (lam i j) * doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j)
      φ := by
  simp_rw [doaLagrangian_def, lagrangian_def, ← doaBroadbandCost_def]
  exact (hasDerivAt_doaBroadbandCost_phi Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ).sub_const
    (∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2))

/-! ### 3. Pair reversal, planar antisymmetry, and non-planar swap counterexample -/

/-- Pair-reversal identity for `doaF1` under `(ψ₂, λ₂) = (ψ₁ + π, -λ₁)`. -/
theorem doaF1_swap {θ φ ψ₁ ψ₂ lam₁ lam₂ : ℝ} (hψ : ψ₂ = ψ₁ + Real.pi) (hlam : lam₂ = -lam₁) :
    doaF1 θ φ ψ₂ lam₂ = -(Real.sin (θ - ψ₁) * Real.cos (φ + lam₁)) := by
  rw [doaF1_def, hψ, hlam, show θ - (ψ₁ + Real.pi) = (θ - ψ₁) - Real.pi by ring, Real.sin_sub_pi,
    sub_neg_eq_add]; ring

/-- Pair-reversal identity for `doaF2` under `(ψ₂, λ₂) = (ψ₁ + π, -λ₁)`. -/
theorem doaF2_swap {θ φ ψ₁ ψ₂ lam₁ lam₂ : ℝ} (hψ : ψ₂ = ψ₁ + Real.pi) (hlam : lam₂ = -lam₁) :
    doaF2 θ φ ψ₂ lam₂ = -(Real.cos (θ - ψ₁) * Real.sin (φ + lam₁)) := by
  rw [doaF2_def, hψ, hlam, show θ - (ψ₁ + Real.pi) = (θ - ψ₁) - Real.pi by ring, Real.cos_sub_pi,
    sub_neg_eq_add]; ring

private lemma entry_eq_conj_of_isHermitian {M : ℕ} {H : Matrix (Fin M) (Fin M) ℂ}
    (hH : H.IsHermitian) (i j : Fin M) : H j i = (starRingEnd ℂ) (H i j) := by
  simpa [conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm

private lemma im_mul_star (a b : ℂ) : (a * star b).im = -(star a * b).im := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- On planar arrays (`lam = 0`) with Hermitian observed and source-component covariance matrices,
`doaPairG` is antisymmetric across reversed sensor pairs: `G_{ji} = -G_{ij}` for `i < j`. -/
theorem doaPairG_swap_of_planar_hermitian {M K : ℕ}
    {Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ} (f₀ c : ℝ)
    {r ψ lam : Fin M → Fin M → ℝ} (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hlam : ∀ i j, lam i j = 0) (hRy : ∀ k, (Ry k).IsHermitian)
    (hRx : ∀ k, (barRx k).IsHermitian) (hRγ : ∀ k, (barRγ k).IsHermitian)
    (hRv : ∀ k, (barRv k).IsHermitian) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ)
    {i j : Fin M} (hij : i < j) :
    doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ j i =
      -doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j := by
  rw [doaPairG_def, doaPairG_def, hr i j hij, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hRp := binRelBarRp_conj_entry_of_planar k.1 f₀ K c hdiag hr hψ hlam θ φ i j
  have hres_ji : modelResidual (Ry k) (barRx k) (binRelBarRp k.1 f₀ K c r ψ lam θ φ)
      (barRγ k) (barRv k) ε (σs k) j i =
      star (modelResidual (Ry k) (barRx k) (binRelBarRp k.1 f₀ K c r ψ lam θ φ)
        (barRγ k) (barRv k) ε (σs k) i j) := by
    simp only [modelResidual_def, shiftedObsCov_def, Matrix.sub_apply, sum_sourceTag,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sourceMatrices_desired,
      sourceMatrices_interferer, sourceMatrices_isotropic, sourceMatrices_white, map_sub, map_add,
      map_mul, Complex.star_def, Complex.conj_ofReal]
    rw [hRp, Complex.star_def, entry_eq_conj_of_isHermitian (hRx k),
      entry_eq_conj_of_isHermitian (hRγ k), entry_eq_conj_of_isHermitian (hRv k),
      entry_eq_conj_of_isHermitian (hRy k), entry_eq_conj_of_isHermitian Matrix.isHermitian_one]
  have hrel_ji : relBarRpEntry (waveNumberBin k.1 f₀ K c) (r i j) (ψ j i) (lam j i) θ φ =
      star (relBarRpEntry (waveNumberBin k.1 f₀ K c) (r i j) (ψ i j) (lam i j) θ φ) := by
    rw [hlam j i, hlam i j]; exact relBarRpEntry_swap_of_planar rfl (hψ i j hij)
  rw [hres_ji, hrel_ji, star_star, im_mul_star]; ring

private lemma doaPairG_two_bins_one {M : ℕ}
    (Ry barRx barRγ barRv : Fin 2 → Matrix (Fin M) (Fin M) ℂ)
    (r ψ lam : Fin M → Fin M → ℝ) (θ φ : ℝ) (i j : Fin M) :
    doaPairG Ry barRx barRγ barRv 343 343 r ψ lam 1 (fun _ _ ↦ 1) θ φ i j =
      r i j * (star (modelResidual (Ry 1) (barRx 1)
          (binRelBarRp 1 343 2 343 r ψ lam θ φ) (barRγ 1) (barRv 1) 1 (fun _ ↦ 1) i j) *
        relBarRpEntry (waveNumberBin 1 343 2 343) (r i j) (ψ i j) (lam i j) θ φ).im := by
  rw [doaPairG_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul, zero_add]

private lemma modelResidual_two_offdiag (barRx barRp : Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin 2} (hij : i ≠ j) :
    modelResidual ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) barRx barRp 1 1 1
      (fun _ ↦ 1) i j = barRp i j + barRx i j := by
  rw [modelResidual_split_interferer, shiftedObsCov_def]
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]

private lemma norm_toEuclideanPos_one (ψ₀ lam₀ : ℝ) :
    ‖(⟨1, ψ₀, lam₀⟩ : SphericalCoord).toEuclideanPos‖ = 1 := by
  have hsq : ‖(⟨1, ψ₀, lam₀⟩ : SphericalCoord).toEuclideanPos‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, SphericalCoord.toEuclideanPos_zero,
      SphericalCoord.toEuclideanPos_one, SphericalCoord.toEuclideanPos_two, Real.norm_eq_abs,
      sq_abs, one_mul]
    nlinarith [Real.cos_sq_add_sin_sq ψ₀, Real.cos_sq_add_sin_sq lam₀]
  nlinarith [norm_nonneg (⟨1, ψ₀, lam₀⟩ : SphericalCoord).toEuclideanPos]

private lemma sphericalIsotropicCov_pi_eq_one (arr : SensorArray 2)
    (hdist : ‖arr.euclideanPos 0 - arr.euclideanPos 1‖ = 1) :
    sphericalIsotropicCov arr Real.pi = 1 := by
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta, Fin.mk_one, sphericalIsotropicCov_apply]
    rw [hdist, mul_one, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]; simp
  · simp only [Fin.zero_eta, Fin.mk_one, sphericalIsotropicCov_apply]
    rw [norm_sub_rev, hdist, mul_one, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
    simp
  · simp

/-- Physical `2`-sensor non-planar counterexample (`K = 2`, `M = 2`, `f₀ = c = 343`, `ε = 1 > 0`,
`θ = 0`, `φ = π / 4`) with reference origin `arr.sensors 0 = ⟨0, 0, 0⟩`, nonnegative radii,
Euclidean relative displacements `(r, ψ, lam)`, `0 < r 0 1`, `barRx` from `binSteeringVec`, `barRγ`
from `sphericalIsotropicCov`, `barRv = 1`, `Ry ≻ 0`, and positive variances, yet violating
`doaPairG ... 1 0 = -doaPairG ... 0 1`; planar elevation `lam = 0` is thus essential. -/
theorem exists_nonPlanar_doaPairG_swap_ne :
    ∃ (arr : SensorArray 2) (Ry barRx barRγ barRv : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (r ψ lam : Fin 2 → Fin 2 → ℝ) (σs : Fin 2 → SourceTag → ℝ) (θ_d φ_d ε : ℝ),
      arr.sensors 0 = ⟨0, 0, 0⟩ ∧ (∀ m, 0 ≤ (arr.sensors m).radius) ∧ 0 < r 0 1 ∧ 0 < ε ∧
      (∀ i j, arr.euclideanPos i - arr.euclideanPos j =
        (⟨r i j, ψ i j, lam i j⟩ : SphericalCoord).toEuclideanPos) ∧
      (∀ k, barRx k = outerSelf (binSteeringVec arr k.1 343 2 343 θ_d φ_d)) ∧
      (∀ k, barRγ k = sphericalIsotropicCov arr (waveNumberBin k.1 343 2 343)) ∧
      (∀ k, barRv k = 1) ∧ (∀ k, (Ry k).PosDef) ∧ (∀ k, (Ry k).IsHermitian) ∧
      (∀ k, (barRx k).IsHermitian) ∧ (∀ k, (barRγ k).IsHermitian) ∧ (∀ k, (barRv k).IsHermitian) ∧
      (∀ k z, 0 < σs k z) ∧ (∀ i, r i i = 0) ∧ (∀ i j, r j i = r i j) ∧
      (∀ i j, i < j → ψ j i = ψ i j + Real.pi) ∧ (∀ i j, lam j i = -lam i j) ∧
      doaPairG Ry barRx barRγ barRv 343 343 r ψ lam ε σs 0 (Real.pi / 4) 1 0 ≠
        -doaPairG Ry barRx barRγ barRv 343 343 r ψ lam ε σs 0 (Real.pi / 4) 0 1 := by
  let arr : SensorArray 2 := ⟨![⟨0, 0, 0⟩, ⟨1, Real.pi, -(Real.pi / 4)⟩]⟩
  let r : Fin 2 → Fin 2 → ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let ψ : Fin 2 → Fin 2 → ℝ := Matrix.of ![![0, 0], ![Real.pi, 0]]
  let lam : Fin 2 → Fin 2 → ℝ := Matrix.of ![![0, Real.pi / 4], ![-(Real.pi / 4), 0]]
  let barRx : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦ outerSelf (binSteeringVec arr k.1 343 2 343 (Real.pi / 3) (-(Real.pi / 4)))
  let barRγ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦ sphericalIsotropicCov arr (waveNumberBin k.1 343 2 343)
  let Ry : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hdisp : ∀ i j, arr.euclideanPos i - arr.euclideanPos j =
      (⟨r i j, ψ i j, lam i j⟩ : SphericalCoord).toEuclideanPos := fun i j ↦ by
    ext m; fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [SensorArray.euclideanPos_def, SphericalCoord.toEuclideanPos_def, arr, r, ψ, lam]
  have hRy_pos : ∀ k, (Ry k).PosDef := fun _ ↦
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by norm_num))
  have hwn1 : waveNumberBin 1 343 2 343 = Real.pi := by rw [waveNumberBin_def]; norm_num; ring
  have hRγ1 : barRγ 1 = 1 := by
    dsimp only [barRγ, Fin.val_one]; rw [hwn1]
    exact sphericalIsotropicCov_pi_eq_one arr (by rw [hdisp 0 1]; exact norm_toEuclideanPos_one _ _)
  have hRx1 : barRx 1 = outerSelf ![1, Complex.I] := by
    dsimp only [barRx, Fin.val_one]; congr 1; ext m; fin_cases m
    · simp [steeringVec_def, arr]
    · simp only [Fin.mk_one, binSteeringVec_apply, steeringVec_def, hwn1, arr, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, sub_self, Real.cos_zero]
      rw [show Real.pi / 3 - Real.pi = -(Real.pi - Real.pi / 3) by ring, Real.cos_neg,
        Real.cos_pi_sub, Real.cos_pi_div_three, exp_neg_ofReal_mul_I,
        show Real.pi * -(1 / 2) = -(Real.pi / 2) by ring, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hrel01 : relBarRpEntry (waveNumberBin 1 343 2 343) (r 0 1) (ψ 0 1) (lam 0 1)
      0 (Real.pi / 4) = -1 := by
    rw [relBarRpEntry_def, hwn1, show r 0 1 = 1 from rfl, show ψ 0 1 = 0 from rfl,
      show lam 0 1 = Real.pi / 4 from rfl, sub_zero, sub_self, Real.cos_zero,
      exp_neg_ofReal_mul_I]; simp
  have hrel10 : relBarRpEntry (waveNumberBin 1 343 2 343) (r 1 0) (ψ 1 0) (lam 1 0)
      0 (Real.pi / 4) = 1 := by
    rw [relBarRpEntry_def, hwn1, show r 1 0 = 1 from rfl, show ψ 1 0 = Real.pi from rfl,
      show lam 1 0 = -(Real.pi / 4) from rfl,
      show Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]; simp
  have hG01 : doaPairG Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ lam 1 (fun _ _ ↦ 1)
      0 (Real.pi / 4) 0 1 = -1 := by
    rw [doaPairG_two_bins_one, hRγ1, hRx1, modelResidual_two_offdiag _ _ (by decide),
      binRelBarRp_apply, hrel01, show r 0 1 = 1 from rfl]; simp
  have hG10 : doaPairG Ry barRx barRγ (fun _ ↦ 1) 343 343 r ψ lam 1 (fun _ _ ↦ 1)
      0 (Real.pi / 4) 1 0 = -1 := by
    rw [doaPairG_two_bins_one, hRγ1, hRx1, modelResidual_two_offdiag _ _ (by decide),
      binRelBarRp_apply, hrel10, show r 1 0 = 1 from rfl]; simp
  refine ⟨arr, Ry, barRx, barRγ, fun _ ↦ 1, r, ψ, lam, fun _ _ ↦ 1, Real.pi / 3, -(Real.pi / 4),
    1, rfl, fun m ↦ by fin_cases m <;> norm_num [arr], zero_lt_one, zero_lt_one, hdisp,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hRy_pos, fun k ↦ (hRy_pos k).isHermitian,
    fun _ ↦ isHermitian_outerSelf _, fun _ ↦ isHermitian_sphericalIsotropicCov _ _,
    fun _ ↦ Matrix.isHermitian_one, fun _ _ ↦ zero_lt_one, fun i ↦ by fin_cases i <;> rfl,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [ψ],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [lam], ?_⟩
  rw [hG10, hG01]; norm_num

/-! ### 4. Paired `i < j` derivatives and printed simplified derivative erratum witness -/

private lemma sum_pair_antisymm {M : ℕ} (f g : Fin M → Fin M → ℝ)
    (hg_diag : ∀ i, g i i = 0) (hg : ∀ i j, i < j → g j i = -g i j) :
    (∑ i : Fin M, ∑ j : Fin M, f i j * g i j) =
      ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (f i j - f j i) * g i j := by
  have hsplit : ∀ i : Fin M, (∑ j : Fin M, f i j * g i j) =
      (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j * g i j) +
      (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j * g i j) := fun i ↦ by
    have huniv : (Finset.univ : Finset (Fin M)) = Finset.univ.filter (fun j ↦ i < j) ∪
        (insert i (Finset.univ.filter (fun j ↦ j < i))) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        true_and, true_iff]
      exact (lt_trichotomy i j).imp_right (Or.imp_left Eq.symm)
    have hdisj : Disjoint (Finset.univ.filter (fun j ↦ i < j))
        (insert i (Finset.univ.filter (fun j ↦ j < i))) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj1 hj2
      exact hj2.elim (fun h ↦ (lt_irrefl _) (h ▸ hj1)) (lt_asymm hj1)
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hdisj, Finset.sum_insert (by simp), hg_diag i, mul_zero, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j * g i j) =
      ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f j i * g j i := by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hg i j (Finset.mem_filter.mp hj).2]; ring

private theorem doaDerivThetaSum_eq_paired {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi) (hlam : ∀ i j, i < j → lam j i = -lam i j)
    (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ)
    (hG : ∀ i j, i < j → doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ j i =
      -doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j) :
    (∑ i : Fin M, ∑ j : Fin M, doaF1 θ φ (ψ i j) (lam i j) *
        doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j) =
      2 * Real.cos φ * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        Real.sin (θ - ψ i j) * Real.cos (lam i j) *
          doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j := by
  rw [sum_pair_antisymm _ _ (doaPairG_diag_of_zero Ry barRx barRγ barRv f₀ c r ψ lam hdiag ε σs
    θ φ) hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij := (Finset.mem_filter.mp hj).2
  rw [doaF1_swap (hψ i j hij) (hlam i j hij), doaF1_def, Real.cos_sub, Real.cos_add]; ring

private theorem doaDerivPhiSum_eq_paired {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi) (hlam : ∀ i j, i < j → lam j i = -lam i j)
    (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ)
    (hG : ∀ i j, i < j → doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ j i =
      -doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j) :
    (∑ i : Fin M, ∑ j : Fin M, doaF2 θ φ (ψ i j) (lam i j) *
        doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j) =
      2 * Real.sin φ * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        Real.cos (θ - ψ i j) * Real.cos (lam i j) *
          doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j := by
  rw [sum_pair_antisymm _ _ (doaPairG_diag_of_zero Ry barRx barRγ barRv f₀ c r ψ lam hdiag ε σs
    θ φ) hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij := (Finset.mem_filter.mp hj).2
  rw [doaF2_swap (hψ i j hij) (hlam i j hij), doaF2_def, Real.sin_sub, Real.sin_add]; ring

/-- Paired upper-triangular azimuth sum `∑_{i < j} sin(θ - ψ_{ij}) cos(λ_{ij}) G_{ij}`. -/
noncomputable def approxGradTheta {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) : ℝ :=
  ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    Real.sin (θ - ψ i j) * Real.cos (lam i j) *
      doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j

theorem approxGradTheta_def {M K : ℕ} (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (f₀ c : ℝ) (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    approxGradTheta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ =
      ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        Real.sin (θ - ψ i j) * Real.cos (lam i j) *
          doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j := by rfl

/-- Paired upper-triangular elevation sum `∑_{i < j} cos(θ - ψ_{ij}) cos(λ_{ij}) G_{ij}`. -/
noncomputable def approxGradPhi {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) : ℝ :=
  ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    Real.cos (θ - ψ i j) * Real.cos (lam i j) *
      doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j

theorem approxGradPhi_def {M K : ℕ} (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (f₀ c : ℝ) (r ψ lam : Fin M → Fin M → ℝ) (ε : ℝ) (σs : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    approxGradPhi Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ =
      ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        Real.cos (θ - ψ i j) * Real.cos (lam i j) *
          doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j := by rfl

private theorem hasDerivAt_doaLagrangian_theta_paired {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi) (hlam : ∀ i j, i < j → lam j i = -lam i j)
    (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ φ : ℝ)
    (hG : ∀ i j, i < j → doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ j i =
      -doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j) :
    HasDerivAt (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv f₀ c r ψ lam ε σs ζ μ t φ)
      (-(8 * Real.pi * f₀ / ((K : ℝ) * c)) * Real.cos φ *
        approxGradTheta Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ) θ := by
  have hd := hasDerivAt_doaLagrangian_theta Ry barRx barRγ barRv f₀ c r ψ lam ε σs ζ μ θ φ
  rw [doaDerivThetaSum_eq_paired Ry barRx barRγ barRv f₀ c r ψ lam hdiag hψ hlam ε σs θ φ hG,
    ← approxGradTheta_def] at hd
  convert hd using 1; ring

private theorem hasDerivAt_doaLagrangian_phi_paired {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ lam : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi) (hlam : ∀ i j, i < j → lam j i = -lam i j)
    (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ φ : ℝ)
    (hG : ∀ i j, i < j → doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ j i =
      -doaPairG Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ i j) :
    HasDerivAt (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv f₀ c r ψ lam ε σs ζ μ θ t)
      (-(8 * Real.pi * f₀ / ((K : ℝ) * c)) * Real.sin φ *
        approxGradPhi Ry barRx barRγ barRv f₀ c r ψ lam ε σs θ φ) φ := by
  have hd := hasDerivAt_doaLagrangian_phi Ry barRx barRγ barRv f₀ c r ψ lam ε σs ζ μ θ φ
  rw [doaDerivPhiSum_eq_paired Ry barRx barRγ barRv f₀ c r ψ lam hdiag hψ hlam ε σs θ φ hG,
    ← approxGradPhi_def] at hd
  convert hd using 1; ring

/-- Exact paired azimuth partial derivative of `doaLagrangian` on a planar array (`lam = 0`) with
Hermitian covariance matrices: `-(8π f₀ / (K c)) cos φ * approxGradTheta`. -/
theorem hasDerivAt_doaLagrangian_theta_paired_planar {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hRy : ∀ k, (Ry k).IsHermitian) (hRx : ∀ k, (barRx k).IsHermitian)
    (hRγ : ∀ k, (barRγ k).IsHermitian) (hRv : ∀ k, (barRv k).IsHermitian)
    (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv f₀ c r ψ 0 ε σs ζ μ t φ)
      (-(8 * Real.pi * f₀ / ((K : ℝ) * c)) * Real.cos φ *
        approxGradTheta Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ φ) θ := by
  exact hasDerivAt_doaLagrangian_theta_paired Ry barRx barRγ barRv f₀ c r ψ 0 hdiag hψ
    (fun _ _ _ ↦ by simp) ε σs ζ μ θ φ
    (fun _ _ hij ↦ doaPairG_swap_of_planar_hermitian f₀ c hdiag hr hψ (fun _ _ ↦ rfl)
      hRy hRx hRγ hRv ε σs θ φ hij)

/-- Exact paired elevation partial derivative of `doaLagrangian` on a planar array (`lam = 0`) with
Hermitian covariance matrices: `-(8π f₀ / (K c)) sin φ * approxGradPhi`. -/
theorem hasDerivAt_doaLagrangian_phi_paired_planar {M K : ℕ}
    (Ry barRx barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (f₀ c : ℝ)
    (r ψ : Fin M → Fin M → ℝ) (hdiag : ∀ i, r i i = 0)
    (hr : ∀ i j, i < j → r j i = r i j) (hψ : ∀ i j, i < j → ψ j i = ψ i j + Real.pi)
    (hRy : ∀ k, (Ry k).IsHermitian) (hRx : ∀ k, (barRx k).IsHermitian)
    (hRγ : ∀ k, (barRγ k).IsHermitian) (hRv : ∀ k, (barRv k).IsHermitian)
    (ε : ℝ) (σs ζ μ : Fin K → SourceTag → ℝ) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ doaLagrangian Ry barRx barRγ barRv f₀ c r ψ 0 ε σs ζ μ θ t)
      (-(8 * Real.pi * f₀ / ((K : ℝ) * c)) * Real.sin φ *
        approxGradPhi Ry barRx barRγ barRv f₀ c r ψ 0 ε σs θ φ) φ := by
  exact hasDerivAt_doaLagrangian_phi_paired Ry barRx barRγ barRv f₀ c r ψ 0 hdiag hψ
    (fun _ _ _ ↦ by simp) ε σs ζ μ θ φ
    (fun _ _ hij ↦ doaPairG_swap_of_planar_hermitian f₀ c hdiag hr hψ (fun _ _ ↦ rfl)
      hRy hRx hRγ hRv ε σs θ φ hij)

end Papers.arxiv_2511_10639
