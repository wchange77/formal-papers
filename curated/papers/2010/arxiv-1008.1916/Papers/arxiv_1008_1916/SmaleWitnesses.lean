module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. P. Ferreira, M. L. N. Goncalves, P. R.
   Oliveira, "Local convergence analysis of inexact Gauss-Newton like methods under majorant
   condition", arXiv:1008.1916v1, https://arxiv.org/abs/1008.1916. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1008_1916.SmaleConvergence

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Counterexample and Overdetermined Analytic Witness for Smale Convergence

Constructs a `C^∞` smooth bump counterexample showing why real analyticity cannot be weakened to
`C^1` or `C^∞` regularity in the Smale-type convergence theorems, and an explicit overdetermined
analytic nonlinear least-squares witness on
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` verifying joint satisfiability of every
hypothesis of `smaleInexactGaussNewton_converges` from Ferreira, Goncalves, and Oliveira, *Local
convergence analysis of inexact Gauss-Newton like methods under majorant condition*
(`arXiv:1008.1916v1`, Section 3.2).

## Main declarations

* `Papers.«arxiv-1008.1916».not_smale_converges_of_contDiff`: smooth bump counterexample showing
  that replacing real analyticity with `C^1` or `C^∞` regularity breaks convergence.
* `Papers.«arxiv-1008.1916».exists_overdetermined_smaleInexactGaussNewton_witness`: non-degenerate
  overdetermined real analytic witness on `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

* Section 3.2, Theorem 18 and Corollary 21:
  `not_smale_converges_of_contDiff`, `exists_overdetermined_smaleInexactGaussNewton_witness`.

## Formalization notes

* In Section 3.2, Theorem 18 and Corollary 21 assume `F : Ω → ℍ₂`
  is `C^1` rather than analytic on `Ω`, although the proof invokes Lemma 19. A
  `C^∞` bump perturbation near a stationary point in `B(0, r) \ {0}` satisfies all stated
  hypotheses (including closed range everywhere) while stalling the iteration
  (`not_smale_converges_of_contDiff`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProduct InnerProductSpace Nat

namespace Papers.arxiv_1008_1916

/-! ### Shared `γ = 1/2` helper and `C^1` counterexample (Theorem 18, Corollary 21) -/

section SmaleCounterexample

private lemma smaleGamma_half_of_d2_one {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Y)
    (hd2 : ‖iteratedFDeriv ℝ 2 F 0‖ = 1)
    (hvanish : ∀ k : ℕ, iteratedFDeriv ℝ (k + 3) F 0 = 0) :
    BddAbove (Set.range fun m : ℕ ↦
      ‖(((m + 2)! : ℝ)⁻¹ • iteratedFDeriv ℝ (m + 2) F 0)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))) ∧
      smaleGamma ℝ F 0 = 1 / 2 := by
  have hcoeff0 :
      ∀ m : ℕ, ‖(((m + 2)! : ℝ)⁻¹ • iteratedFDeriv ℝ (m + 2) F 0)‖ ^
          ((1 : ℝ) / ((m : ℝ) + 1)) = if m = 0 then (1 / 2 : ℝ) else 0 := by
    intro m; rcases m with _ | k
    · norm_num [norm_smul, hd2]
    · have hk : iteratedFDeriv ℝ (k + 1 + 2) F 0 = 0 := by
        simpa only [add_assoc] using hvanish k
      rw [hk, smul_zero, norm_zero, Real.zero_rpow (by positivity)]; simp
  have hBdd : BddAbove (Set.range fun m : ℕ ↦
      ‖(((m + 2)! : ℝ)⁻¹ • iteratedFDeriv ℝ (m + 2) F 0)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))) := by
    refine ⟨1 / 2, ?_⟩; rintro _ ⟨m, rfl⟩; dsimp only; rw [hcoeff0 m]; split_ifs <;> norm_num
  refine ⟨hBdd, ?_⟩; rw [smaleGamma_def]
  refine le_antisymm (csSup_le ⟨1 / 2, 0, by dsimp only; rw [hcoeff0 0]; simp⟩ ?_) ?_
  · rintro _ ⟨m, rfl⟩; dsimp only; rw [hcoeff0 m]; split_ifs <;> norm_num
  · have h0 := le_csSup hBdd ⟨0, rfl⟩; dsimp only at h0
    rw [hcoeff0 0, ite_eq_left rfl] at h0; exact h0

private noncomputable def smaleCounterexampleBump : ContDiffBump (1 / 10 : ℝ) :=
  ⟨1 / 40, 1 / 20, by norm_num, by norm_num⟩

private noncomputable def smaleCounterexampleF (x : ℝ) : ℝ :=
  (x + x ^ 2 / 2) * (1 - smaleCounterexampleBump x) + (x - 1 / 10) * smaleCounterexampleBump x

private noncomputable def smaleQuadraticBaseF (x : ℝ) : ℝ := x + x ^ 2 / 2

private noncomputable def smaleQuadraticBaseT : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ u • (1 : ℝ →L[ℝ] ℝ)
      map_add' := fun u v ↦ by rw [add_smul]
      map_smul' := fun c u ↦ by simp [mul_smul] }

private lemma fderiv_smaleQuadraticBaseF (x : ℝ) :
    fderiv ℝ smaleQuadraticBaseF x = (1 + x) • (1 : ℝ →L[ℝ] ℝ) := by
  have h1 : HasDerivAt smaleQuadraticBaseF (1 + x) x :=
    (show (1 : ℝ) + 2 * x ^ (2 - 1) / 2 = 1 + x by ring) ▸
      ((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2))
  rw [h1.hasFDerivAt.fderiv]; ext; simp [smul_eq_mul, mul_comm]

private lemma fderiv2_smaleQuadraticBaseF (x : ℝ) :
    fderiv ℝ (fderiv ℝ smaleQuadraticBaseF) x = smaleQuadraticBaseT := by
  rw [show fderiv ℝ smaleQuadraticBaseF = fun y : ℝ ↦ (1 + y) • (1 : ℝ →L[ℝ] ℝ) from
    funext fderiv_smaleQuadraticBaseF]
  refine HasFDerivAt.fderiv ?_; rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hzero : (fun h : ℝ ↦ (1 + (x + h)) • (1 : ℝ →L[ℝ] ℝ) - (1 + x) • (1 : ℝ →L[ℝ] ℝ) -
      smaleQuadraticBaseT h) = fun _ ↦ 0 := by
    funext h
    change (1 + (x + h)) • (1 : ℝ →L[ℝ] ℝ) - (1 + x) • (1 : ℝ →L[ℝ] ℝ) - h • (1 : ℝ →L[ℝ] ℝ) = 0
    rw [← sub_smul, ← sub_smul, show 1 + (x + h) - (1 + x) - h = 0 by ring, zero_smul]
  exact hzero ▸ Asymptotics.isLittleO_zero _ _

/-- Counterexample showing that replacing real analyticity with `C^1` or `C^∞` regularity breaks
Smale-type convergence of both inexact and exact-residual Gauss–Newton like methods: using a `C^∞`
bump perturbation supported in `(1 / 20, 3 / 20)` around `1 / 10`, all standing hypotheses
(including closed range everywhere) and Smale's parameter conditions at `xStar = 0` hold with
`γ = 1 / 2` and `1 / 10 ∈ B(0, r) \ {0}`, yet the iterates remain fixed at `1 / 10` and fail to
converge to `0`. -/
theorem not_smale_converges_of_contDiff :
    ∃ (F : ℝ → ℝ) (hClosed : IsClosed ((fderiv ℝ F 0).range : Set ℝ)),
      let Ω : Set ℝ := Set.univ; let xStar : ℝ := 0; let R : ℝ := 2
      let ϑ : ℝ := 0; let ω₁ : ℝ := 1; let ω₂ : ℝ := 0; let x₀ : ℝ := 1 / 10
      let B : ℕ → (ℝ →L[ℝ] ℝ) := fun _ ↦ 1; let P : ℕ → (ℝ →L[ℝ] ℝ) := fun _ ↦ 1
      let θ : ℕ → ℝ := fun _ ↦ 0; let rem : ℕ → ℝ := fun _ ↦ 0
      let c := ‖F xStar‖; let β := ‖moorePenrose (fderiv ℝ F xStar) hClosed‖
      let γ := smaleGamma ℝ F xStar; let κ := domainKappa Ω xStar R
      let α := 2 * Real.sqrt 2 * c * β ^ 2 * γ
      let r := smaleRadius c β γ κ ϑ ω₁ ω₂
      ContDiff ℝ (⊤ : ℕ∞) F ∧ ContDiffOn ℝ 1 F Ω ∧
        (∀ x ∈ Ω, IsClosed ((fderiv ℝ F x).range : Set ℝ)) ∧
        IsOpen Ω ∧ xStar ∈ Ω ∧ 0 < R ∧
        (fderiv ℝ F xStar).adjoint (F xStar) = 0 ∧ Function.Injective (fderiv ℝ F xStar) ∧
        BddAbove (Set.range fun m : ℕ ↦
          ‖(((m + 2)! : ℝ)⁻¹ • iteratedFDeriv ℝ (m + 2) F xStar)‖ ^ ((1 : ℝ) / ((m : ℝ) + 1))) ∧
        c = 0 ∧ β = 1 ∧ γ = 1 / 2 ∧ α = 0 ∧
        0 ≤ ϑ ∧ ϑ < 1 ∧ 0 ≤ ω₂ ∧ ω₂ < ω₁ ∧ ω₁ * (α + α * ϑ + ϑ) + ω₂ < 1 ∧
        0 < r ∧ x₀ ∈ Metric.ball xStar r \ {xStar} ∧ (∀ k, (B k).IsInvertible) ∧
        (∀ k, ‖(B k).inverse ∘L ((fderiv ℝ F (gaussNewtonLikeIter ℝ F B x₀ k)).adjoint ∘L
          fderiv ℝ F (gaussNewtonLikeIter ℝ F B x₀ k))‖ ≤ ω₁) ∧
        (∀ k, ‖(B k).inverse ∘L ((fderiv ℝ F (gaussNewtonLikeIter ℝ F B x₀ k)).adjoint ∘L
          fderiv ℝ F (gaussNewtonLikeIter ℝ F B x₀ k)) - 1‖ ≤ ω₂) ∧
        (∀ k, (P k).IsInvertible) ∧
        (∀ k, ‖P k (rem k)‖ ≤
          θ k * ‖P k ((fderiv ℝ F (inexactGaussNewtonIter ℝ F B rem x₀ k)).adjoint
            (F (inexactGaussNewtonIter ℝ F B rem x₀ k)))‖) ∧
        (∀ k, 0 ≤ θ k * opCond
            (P k ∘L ((fderiv ℝ F (inexactGaussNewtonIter ℝ F B rem x₀ k)).adjoint ∘L
              fderiv ℝ F (inexactGaussNewtonIter ℝ F B rem x₀ k))) ∧
          θ k * opCond (P k ∘L ((fderiv ℝ F (inexactGaussNewtonIter ℝ F B rem x₀ k)).adjoint ∘L
            fderiv ℝ F (inexactGaussNewtonIter ℝ F B rem x₀ k))) ≤ ϑ) ∧
        (∀ k, gaussNewtonLikeIter ℝ F B x₀ k = x₀) ∧
        (∀ k, inexactGaussNewtonIter ℝ F B rem x₀ k = x₀) ∧
        ¬ Tendsto (gaussNewtonLikeIter ℝ F B x₀) atTop (𝓝 xStar) ∧
        ¬ Tendsto (inexactGaussNewtonIter ℝ F B rem x₀) atTop (𝓝 xStar) := by
  have hClosed : IsClosed ((fderiv ℝ smaleCounterexampleF 0).range : Set ℝ) :=
    Submodule.isClosed_of_finiteDimensional _
  refine ⟨smaleCounterexampleF, hClosed, ?_⟩
  dsimp only
  rw [smaleRadius_def]
  dsimp only
  have hbump_cd : ContDiff ℝ (⊤ : ℕ∞) (smaleCounterexampleBump : ℝ → ℝ) :=
    smaleCounterexampleBump.contDiff
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) smaleCounterexampleF :=
    ((contDiff_id.add ((contDiff_id.pow 2).div_const 2)).mul (contDiff_const.sub hbump_cd)).add
      ((contDiff_id.sub contDiff_const).mul hbump_cd)
  have hev0 : smaleCounterexampleF =ᶠ[𝓝 0] smaleQuadraticBaseF := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 20)) ?_
    intro x hx; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have h0 := smaleCounterexampleBump.zero_of_le_dist (by
      change (1 / 20 : ℝ) ≤ |x - 1 / 10|; linarith [abs_lt.1 hx, neg_abs_le (x - 1 / 10)])
    simp only [smaleCounterexampleF, smaleQuadraticBaseF, h0, sub_zero, mul_one, mul_zero,
      add_zero]
  have hF0_val : smaleCounterexampleF 0 = 0 := by rw [hev0.eq_of_nhds]; simp [smaleQuadraticBaseF]
  have hfderiv0 : fderiv ℝ smaleCounterexampleF 0 = 1 := by
    rw [hev0.fderiv_eq, fderiv_smaleQuadraticBaseF]; simp
  have hinj : Function.Injective (fderiv ℝ smaleCounterexampleF 0) := by
    rw [hfderiv0]; exact Function.injective_id
  have hβ_eq : ‖moorePenrose (fderiv ℝ smaleCounterexampleF 0) hClosed‖ = 1 := by
    have hmp : moorePenrose (fderiv ℝ smaleCounterexampleF 0) hClosed = 1 := by
      ext
      have hmp1 := moorePenrose_apply_self
        (fderiv ℝ smaleCounterexampleF 0) hClosed hinj 1
      simpa only [hfderiv0, one_apply_eq_self] using hmp1
    rw [hmp, norm_one]
  have hd2_one : ‖iteratedFDeriv ℝ 2 smaleCounterexampleF 0‖ = 1 := by
    rw [(hev0.iteratedFDeriv ℝ 2).eq_of_nhds]
    have happly : ∀ v : Fin 2 → ℝ, iteratedFDeriv ℝ 2 smaleQuadraticBaseF 0 v = v 0 * v 1 := by
      intro v; rw [iteratedFDeriv_two_apply, fderiv2_smaleQuadraticBaseF 0]
      change (v 0 • (1 : ℝ →L[ℝ] ℝ)) (v 1) = v 0 * v 1; simp [smul_eq_mul]
    refine le_antisymm ?_ ?_
    · refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ ?_
      rw [happly v, one_mul, Fin.prod_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
    · have h1 := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 2 smaleQuadraticBaseF 0) (fun _ : Fin 2 ↦ (1 : ℝ))
      rw [happly] at h1
      simpa only [mul_one, norm_one, Finset.prod_const, Finset.card_fin, one_pow] using h1
  have hvanish : ∀ k : ℕ, iteratedFDeriv ℝ (k + 3) smaleCounterexampleF 0 = 0 := fun k ↦ by
    rw [(hev0.iteratedFDeriv ℝ (k + 3)).eq_of_nhds]; ext
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
      funext fderiv2_smaleQuadraticBaseF, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp
  obtain ⟨hBdd, hγ_eq⟩ := smaleGamma_half_of_d2_one smaleCounterexampleF hd2_one hvanish
  have hκ_eq : domainKappa (Set.univ : Set ℝ) 0 2 = 2 := by
    rw [domainKappa_def, show {t ∈ Set.Ico (0 : ℝ) 2 | Metric.ball (0 : ℝ) t ⊆ Set.univ} =
      Set.Ico 0 2 by ext t; simp]
    refine le_antisymm (csSup_le ⟨0, le_rfl, zero_lt_two⟩ fun _ ht ↦ ht.2.le)
      (le_of_forall_lt fun r hr ↦ ?_)
    have hmax : max r 0 < 2 := max_lt hr zero_lt_two
    have hle := le_csSup (⟨2, fun _ ht ↦ ht.2.le⟩ : BddAbove (Set.Ico (0 : ℝ) 2))
      (⟨by positivity, by linarith⟩ : (max r 0 + 2) / 2 ∈ Set.Ico (0 : ℝ) 2)
    linarith [le_max_left r 0]
  have hρ_gt : (1 / 10 : ℝ) <
      ((1 + 0) * 1 * 1 + 2 * (1 - 0 * 1 - 0) * (1 + 1) -
          Real.sqrt 2 * (1 / 2) * 1 * ((1 + 0) * 1 * 1) * 0 -
        Real.sqrt (((1 + 0) * 1 * 1 + 2 * (1 - 0 * 1 - 0) * (1 + 1) -
            Real.sqrt 2 * (1 / 2) * 1 * ((1 + 0) * 1 * 1) * 0) ^ 2 -
          4 * (1 - 0 * 1 - 0) * (1 + 1) *
            (1 - 0 * 1 - 0 - 2 * Real.sqrt 2 * 0 * 1 * ((1 + 0) * 1 * 1) * (1 / 2)))) /
        (2 * (1 - 0 * 1 - 0) * (1 / 2) * (1 + 1)) := by
    have hsimp :
        ((1 + 0 : ℝ) * 1 * 1 + 2 * (1 - 0 * 1 - 0) * (1 + 1) -
            Real.sqrt 2 * (1 / 2) * 1 * ((1 + 0) * 1 * 1) * 0 -
          Real.sqrt (((1 + 0) * 1 * 1 + 2 * (1 - 0 * 1 - 0) * (1 + 1) -
              Real.sqrt 2 * (1 / 2) * 1 * ((1 + 0) * 1 * 1) * 0) ^ 2 -
            4 * (1 - 0 * 1 - 0) * (1 + 1) *
              (1 - 0 * 1 - 0 - 2 * Real.sqrt 2 * 0 * 1 * ((1 + 0) * 1 * 1) * (1 / 2)))) /
          (2 * (1 - 0 * 1 - 0) * (1 / 2) * (1 + 1)) = (5 - Real.sqrt 17) / 2 := by ring_nf
    have hsqrt17 : Real.sqrt 17 < 24 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hsimp]; linarith
  have hev10 : smaleCounterexampleF =ᶠ[𝓝 (1 / 10 : ℝ)] fun x : ℝ ↦ x - 1 / 10 := by
    refine Filter.eventuallyEq_of_mem
      (Metric.ball_mem_nhds (1 / 10) (by norm_num : (0 : ℝ) < 1 / 40)) fun x hx ↦ ?_
    have h1 := smaleCounterexampleBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp only [smaleCounterexampleF, h1, sub_self, mul_zero, mul_one, zero_add]
  have hF10_val : smaleCounterexampleF (1 / 10) = 0 := by rw [hev10.eq_of_nhds]; ring
  have hfderiv10 : fderiv ℝ smaleCounterexampleF (1 / 10) = 1 := by
    have hd : HasDerivAt (fun x : ℝ ↦ x - (1 / 10 : ℝ)) 1 (1 / 10) :=
      (hasDerivAt_id (1 / 10 : ℝ)).sub_const (1 / 10)
    rw [hev10.fderiv_eq, hd.hasFDerivAt.fderiv]; ext; simp
  have hiter_inexact : ∀ k : ℕ,
      inexactGaussNewtonIter ℝ smaleCounterexampleF (fun _ ↦ 1) (fun _ ↦ 0) (1 / 10) k =
        1 / 10 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [inexactGaussNewtonIter_succ, ih, hF10_val, map_zero, neg_zero, add_zero, map_zero,
        add_zero]
  have hiter_like : ∀ k : ℕ,
      gaussNewtonLikeIter ℝ smaleCounterexampleF (fun _ ↦ 1) (1 / 10) k = 1 / 10 := fun k ↦ by
    rw [gaussNewtonLikeIter_def]; exact hiter_inexact k
  have hnot_tend_inexact :
      ¬ Tendsto (inexactGaussNewtonIter ℝ smaleCounterexampleF (fun _ ↦ 1) (fun _ ↦ 0) (1 / 10))
          atTop (𝓝 0) := by
    intro htend
    have heq := tendsto_nhds_unique htend (tendsto_const_nhds.congr fun k ↦ (hiter_inexact k).symm)
    norm_num at heq
  have hB_inv1 : ∀ k : ℕ, ((1 : ℝ →L[ℝ] ℝ).IsInvertible) :=
    fun _ ↦ ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ ℝ)
  have hinv1 : (1 : ℝ →L[ℝ] ℝ).inverse = 1 :=
    ContinuousLinearMap.inverse_eq (ContinuousLinearMap.comp_id 1) (ContinuousLinearMap.comp_id 1)
  have h11 : (1 : ℝ →L[ℝ] ℝ) ∘L (1 : ℝ →L[ℝ] ℝ) = 1 := rfl
  have hc_eq : ‖smaleCounterexampleF 0‖ = 0 := by simp [hF0_val]
  refine ⟨hF_cd, (hF_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn,
    fun _ _ ↦ Submodule.isClosed_of_finiteDimensional _, isOpen_univ, Set.mem_univ 0, zero_lt_two,
    by rw [hF0_val, map_zero], hinj, hBdd, hc_eq, hβ_eq, hγ_eq, by simp [hc_eq], le_rfl,
    zero_lt_one, le_rfl, zero_lt_one, by simp [hc_eq], ?_, ?_, hB_inv1, ?_, ?_, hB_inv1,
    fun _ ↦ by simp, fun _ ↦ by simp, hiter_like, hiter_inexact,
    by simpa only [gaussNewtonLikeIter_def] using hnot_tend_inexact, hnot_tend_inexact⟩
  · rw [hc_eq, hβ_eq, hγ_eq, hκ_eq]
    exact lt_min (by norm_num) ((by norm_num : (0 : ℝ) < 1 / 10).trans hρ_gt)
  · refine ⟨?_, by simp⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10),
      hc_eq, hβ_eq, hγ_eq, hκ_eq]
    exact lt_min (by norm_num) hρ_gt
  · intro k; rw [hiter_like k, hfderiv10, hinv1, ContinuousLinearMap.adjoint_one, h11, h11]
    exact ContinuousLinearMap.opNorm_le_bound (1 : ℝ →L[ℝ] ℝ) zero_le_one fun v ↦ by simp
  · intro k; rw [hiter_like k, hfderiv10, hinv1, ContinuousLinearMap.adjoint_one, h11, h11,
      sub_self, norm_zero]

end SmaleCounterexample

/-! ### Overdetermined analytic witness (Theorem 18) -/

section SmaleWitness

private noncomputable def smaleDiag2 (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0, b * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma smaleDiag2_comp (a₁ b₁ a₂ b₂ : ℝ) :
    smaleDiag2 a₁ b₁ ∘L smaleDiag2 a₂ b₂ = smaleDiag2 (a₁ * a₂) (b₁ * b₂) := by
  ext v i; fin_cases i <;> · change _ * (_ * v _) = (_ * _) * v _; ring

private lemma smaleDiag2_smul (c a b : ℝ) :
    c • smaleDiag2 a b = smaleDiag2 (c * a) (c * b) := by
  ext v i; fin_cases i <;> · change c * (_ * v _) = (c * _) * v _; ring

private lemma smaleDiag2_isInvertible {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (smaleDiag2 a b).IsInvertible ∧ (smaleDiag2 a b).inverse = smaleDiag2 a⁻¹ b⁻¹ := by
  have h1 : smaleDiag2 a b ∘L smaleDiag2 a⁻¹ b⁻¹ = 1 := by
    ext v i; fin_cases i
    · change a * (a⁻¹ * v 0) = v 0; field_simp [ha]
    · change b * (b⁻¹ * v 1) = v 1; field_simp [hb]
  have h2 : smaleDiag2 a⁻¹ b⁻¹ ∘L smaleDiag2 a b = 1 := by
    ext v i; fin_cases i
    · change a⁻¹ * (a * v 0) = v 0; field_simp [ha]
    · change b⁻¹ * (b * v 1) = v 1; field_simp [hb]
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse h1 h2, ContinuousLinearMap.inverse_eq h1 h2⟩

private lemma norm_smaleDiag2_le {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    ‖smaleDiag2 a b‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hsq : ‖smaleDiag2 a b v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (smaleDiag2 a b v 0) ^ 2 + (smaleDiag2 a b v 1) ^ 2 ≤ (M * ‖v‖) ^ 2
    have h0 : smaleDiag2 a b v 0 = a * v 0 := rfl
    have h1 : smaleDiag2 a b v 1 = b * v 1 := rfl
    have ha2 : a ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg a]) ha
    have hb2 : b ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg b]) hb
    rw [h0, h1, mul_pow, mul_pow, mul_pow, hv_sq]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg v))).mp hsq

private lemma norm_toLp2 (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; rfl
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma norm_toLp3 (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change a ^ 2 + b ^ 2 + c ^ 2 = a ^ 2 + b ^ 2 + c ^ 2; rfl
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private noncomputable def smaleWitnessF
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 + x 0 ^ 2 / 2, 2 * x 1, (1 / 4 : ℝ)]

private noncomputable def smaleWitnessDF (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(1 + x 0) * v 0, 2 * v 1, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i; · simp; ring
        · simp; ring
        · simp }

private noncomputable def smaleWitnessT :
    EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ WithLp.toLp 2 ![u 0 * v 0, 0, 0]
            map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [mul_add]
            map_smul' := fun c a ↦ by
              ext i; fin_cases i; · simp; ring
              · simp
              · simp }
      map_add' := fun u₁ u₂ ↦ by ext v i; fin_cases i <;> simp [add_mul]
      map_smul' := fun c u ↦ by
        ext v i; fin_cases i; · simp; ring
        · simp
        · simp }

private lemma hasFDerivAt_smaleWitnessF (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt smaleWitnessF (smaleWitnessDF x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (by positivity : 0 < 2 * c)]
    with h hh
  have hh_lt : ‖h‖ < 2 * c := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hh0_le : |h 0| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h 0
  have hh0_sq : h 0 ^ 2 ≤ ‖h‖ ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (h 0)]) hh0_le
  have hrem :
      smaleWitnessF (x + h) - smaleWitnessF x - smaleWitnessDF x h =
        WithLp.toLp 2 ![h 0 ^ 2 / 2, 0, 0] := by
    ext i; fin_cases i
    · change (x 0 + h 0 + (x 0 + h 0) ^ 2 / 2) - (x 0 + x 0 ^ 2 / 2) - (1 + x 0) * h 0 =
        h 0 ^ 2 / 2; ring
    · change 2 * (x 1 + h 1) - 2 * x 1 - 2 * h 1 = 0; ring
    · change (1 / 4 : ℝ) - 1 / 4 - 0 = 0; ring
  have hnorm_eq : ‖WithLp.toLp 2 ![h 0 ^ 2 / 2, 0, 0]‖ = h 0 ^ 2 / 2 := by
    rw [norm_toLp3]
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
      Real.sqrt_sq (by positivity : 0 ≤ h 0 ^ 2 / 2)
  rw [hrem, hnorm_eq]
  calc
    h 0 ^ 2 / 2 ≤ ‖h‖ ^ 2 / 2 := by linarith
    _ = (‖h‖ / 2) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)

private lemma analyticOnNhd_smaleWitnessF : AnalyticOnNhd ℝ smaleWitnessF Set.univ := by
  let eOut : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  let eIn : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := ContinuousLinearMap.proj 0 ∘L eIn
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := ContinuousLinearMap.proj 1 ∘L eIn
  have hcomp : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      fun i : Fin 3 ↦ ![x 0 + x 0 ^ 2 / 2, 2 * x 1, (1 / 4 : ℝ)] i) Set.univ := by
    refine AnalyticOnNhd.pi fun i ↦ ?_
    fin_cases i
    · change AnalyticOnNhd ℝ (fun x ↦ p0 x + p0 x ^ 2 / 2) Set.univ
      exact (p0.analyticOnNhd Set.univ).add (((p0.analyticOnNhd Set.univ).pow 2).div_const)
    · change AnalyticOnNhd ℝ (fun x ↦ 2 * p1 x) Set.univ
      exact analyticOnNhd_const.mul (p1.analyticOnNhd Set.univ)
    · change AnalyticOnNhd ℝ (fun _ ↦ (1 / 4 : ℝ)) Set.univ; exact analyticOnNhd_const
  exact (eOut.analyticOnNhd Set.univ).comp hcomp (mapsTo_univ _ _)

private lemma adjoint_comp_smaleWitnessDF_eq (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ smaleWitnessF x).adjoint ∘L fderiv ℝ smaleWitnessF x =
      smaleDiag2 ((1 + x 0) ^ 2) 4 := by
  rw [(hasFDerivAt_smaleWitnessF x).fderiv]
  ext u : 1; apply ext_inner_right ℝ; intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Fin.sum_univ_two]
  change (1 + x 0) * v 0 * ((1 + x 0) * u 0) + 2 * v 1 * (2 * u 1) + 0 * 0 =
    v 0 * ((1 + x 0) ^ 2 * u 0) + v 1 * (4 * u 1)
  ring

private lemma smaleWitness_grad_eq (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ smaleWitnessF x).adjoint (smaleWitnessF x) =
      WithLp.toLp 2 ![(1 + x 0) * (x 0 + x 0 ^ 2 / 2), 4 * x 1] := by
  rw [(hasFDerivAt_smaleWitnessF x).fderiv]
  apply ext_inner_right ℝ; intro v; rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Fin.sum_univ_two]
  change (1 + x 0) * v 0 * (x 0 + x 0 ^ 2 / 2) + 2 * v 1 * (2 * x 1) + 0 * (1 / 4) =
    v 0 * ((1 + x 0) * (x 0 + x 0 ^ 2 / 2)) + v 1 * (4 * x 1)
  ring

private lemma fderiv2_smaleWitnessF (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ smaleWitnessF) x = smaleWitnessT := by
  rw [show fderiv ℝ smaleWitnessF = smaleWitnessDF from
    funext fun y ↦ (hasFDerivAt_smaleWitnessF y).fderiv]
  refine HasFDerivAt.fderiv ?_; rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hzero : (fun h : EuclideanSpace ℝ (Fin 2) ↦
      smaleWitnessDF (x + h) - smaleWitnessDF x - smaleWitnessT h) = fun _ ↦ 0 := by
    funext h; ext v i; fin_cases i
    · change (1 + (x 0 + h 0)) * v 0 - (1 + x 0) * v 0 - h 0 * v 0 = 0; ring
    · change 2 * v 1 - 2 * v 1 - 0 = 0; ring
    · change (0 : ℝ) - 0 - 0 = 0; ring
  exact hzero ▸ Asymptotics.isLittleO_zero _ _

private noncomputable def smaleWitnessIterSeq
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => x₀
  | k + 1 =>
    let x := smaleWitnessIterSeq x₀ k
    let B := (9 / 10 : ℝ) • ((fderiv ℝ smaleWitnessF x).adjoint ∘L fderiv ℝ smaleWitnessF x)
    let rem := -(1 / 100 : ℝ) • ((fderiv ℝ smaleWitnessF x).adjoint (smaleWitnessF x))
    x + B.inverse (-((fderiv ℝ smaleWitnessF x).adjoint (smaleWitnessF x)) + rem)

private noncomputable def smaleWitnessB :
    ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  fun k ↦ (9 / 10 : ℝ) •
    ((fderiv ℝ smaleWitnessF (smaleWitnessIterSeq (WithLp.toLp 2 ![1 / 100, 0]) k)).adjoint ∘L
      fderiv ℝ smaleWitnessF (smaleWitnessIterSeq (WithLp.toLp 2 ![1 / 100, 0]) k))

private noncomputable def smaleWitnessP :
    ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ smaleDiag2 1 (1 / 4)

private noncomputable def smaleWitnessRem : ℕ → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ -(1 / 100 : ℝ) •
    ((fderiv ℝ smaleWitnessF (smaleWitnessIterSeq (WithLp.toLp 2 ![1 / 100, 0]) k)).adjoint
      (smaleWitnessF (smaleWitnessIterSeq (WithLp.toLp 2 ![1 / 100, 0]) k)))

private lemma smaleWitness_base_props :
    ∃ hClosed : IsClosed ((fderiv ℝ smaleWitnessF 0).range : Set (EuclideanSpace ℝ (Fin 3))),
      let β := ‖moorePenrose (fderiv ℝ smaleWitnessF 0) hClosed‖
      let γ := smaleGamma ℝ smaleWitnessF 0
      let α := 2 * Real.sqrt 2 * ‖smaleWitnessF 0‖ * β ^ 2 * γ
      let κ := domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2
      let r := smaleRadius ‖smaleWitnessF 0‖ β γ κ (1 / 10) (10 / 9) (1 / 9)
      ‖smaleWitnessF 0‖ = 1 / 4 ∧
      (fderiv ℝ smaleWitnessF 0).adjoint (smaleWitnessF 0) = 0 ∧
      Function.Injective (fderiv ℝ smaleWitnessF 0) ∧
      BddAbove (Set.range fun m : ℕ ↦
        ‖(((m + 2)! : ℝ)⁻¹ • iteratedFDeriv ℝ (m + 2) smaleWitnessF 0)‖ ^
          ((1 : ℝ) / ((m : ℝ) + 1))) ∧
      γ = 1 / 2 ∧
      (10 / 9 : ℝ) * (α + α * (1 / 10) + 1 / 10) + 1 / 9 < 1 ∧
      (1 / 100 : ℝ) < r := by
  have hfderiv_eq : ∀ x, fderiv ℝ smaleWitnessF x = smaleWitnessDF x :=
    fun x ↦ (hasFDerivAt_smaleWitnessF x).fderiv
  have hClosed : IsClosed ((fderiv ℝ smaleWitnessF 0).range : Set (EuclideanSpace ℝ (Fin 3))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hF0_norm : ‖smaleWitnessF 0‖ = 1 / 4 := by
    change ‖WithLp.toLp 2 ![(0 : ℝ) + 0 ^ 2 / 2, 2 * 0, 1 / 4]‖ = 1 / 4
    rw [norm_toLp3, show ((0 : ℝ) + 0 ^ 2 / 2) ^ 2 + (2 * 0) ^ 2 + (1 / 4 : ℝ) ^ 2 =
      (1 / 4) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hstat : (fderiv ℝ smaleWitnessF 0).adjoint (smaleWitnessF 0) = 0 := by
    rw [smaleWitness_grad_eq 0]; ext i; fin_cases i <;> simp
  have hnorm_lower : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ ‖fderiv ℝ smaleWitnessF 0 v‖ := by
    intro v; rw [hfderiv_eq 0]
    have hsq : ‖v‖ ^ 2 ≤ ‖smaleWitnessDF 0 v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three,
        Real.norm_eq_abs, sq_abs]
      change v 0 ^ 2 + v 1 ^ 2 ≤ ((1 + (0 : ℝ)) * v 0) ^ 2 + (2 * v 1) ^ 2 + 0 ^ 2
      nlinarith [sq_nonneg (v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hinj : Function.Injective (fderiv ℝ smaleWitnessF 0) :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ by
      have hle := hnorm_lower v; rw [hv, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg v))
  have hβ_eq : ‖moorePenrose (fderiv ℝ smaleWitnessF 0) hClosed‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have : CompleteSpace (fderiv ℝ smaleWitnessF 0).range := hClosed.completeSpace_coe
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_; rw [one_mul]
      calc ‖moorePenrose (fderiv ℝ smaleWitnessF 0) hClosed y‖
          ≤ ‖fderiv ℝ smaleWitnessF 0 (moorePenrose (fderiv ℝ smaleWitnessF 0) hClosed y)‖ :=
            hnorm_lower _
        _ = ‖(fderiv ℝ smaleWitnessF 0).range.starProjection y‖ := by
            rw [apply_moorePenrose_eq_starProjection (fderiv ℝ smaleWitnessF 0) hClosed y]
        _ ≤ ‖y‖ := (fderiv ℝ smaleWitnessF 0).range.norm_starProjection_apply_le y
    · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have hFe₀_norm : ‖fderiv ℝ smaleWitnessF 0 e₀‖ = 1 := by
        rw [hfderiv_eq 0]; change ‖WithLp.toLp 2 ![(1 + (0 : ℝ)) * 1, 2 * 0, 0]‖ = 1
        rw [norm_toLp3]; norm_num
      have hle := norm_le_norm_moorePenrose_mul_norm_apply
        (fderiv ℝ smaleWitnessF 0) hClosed hinj e₀
      rwa [show ‖e₀‖ = 1 by simp [e₀, norm_toLp2], hFe₀_norm, mul_one] at hle
  have hnorm_d2 : ‖iteratedFDeriv ℝ 2 smaleWitnessF 0‖ = 1 := by
    have happly : ∀ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
        iteratedFDeriv ℝ 2 smaleWitnessF 0 v = WithLp.toLp 2 ![v 0 0 * v 1 0, 0, 0] := by
      intro v; rw [iteratedFDeriv_two_apply, fderiv2_smaleWitnessF 0]; rfl
    refine le_antisymm ?_ ?_
    · refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ ?_
      rw [happly v, one_mul, norm_toLp3, show (v 0 0 * v 1 0) ^ 2 + 0 ^ 2 + 0 ^ 2 =
          (v 0 0 * v 1 0) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul, Fin.prod_univ_two]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v 0) 0)
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v 1) 0)
        (abs_nonneg _) (norm_nonneg _)
    · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have hle := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 2 smaleWitnessF 0) (fun _ : Fin 2 ↦ e₀)
      rw [show ‖iteratedFDeriv ℝ 2 smaleWitnessF 0 (fun _ ↦ e₀)‖ = 1 by
        rw [happly, norm_toLp3]; norm_num [e₀], show ‖e₀‖ = 1 by simp [e₀, norm_toLp2],
        Finset.prod_const, Finset.card_fin, one_pow, mul_one] at hle
      exact hle
  have hvanish : ∀ k : ℕ, iteratedFDeriv ℝ (k + 3) smaleWitnessF 0 = 0 := fun k ↦ by
    ext v; rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
      funext fderiv2_smaleWitnessF, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
  obtain ⟨hBdd, hγ_eq⟩ := smaleGamma_half_of_d2_one smaleWitnessF hnorm_d2 hvanish
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_lo : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hκ_ge : (1 / 2 : ℝ) ≤ domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2 := by
    rw [domainKappa_def]
    exact le_csSup ⟨2, fun _ ht ↦ ht.1.2.le⟩ ⟨⟨by norm_num, by norm_num⟩, Set.subset_univ _⟩
  set abar : ℝ :=
    11 / 9 + 2 * (7 / 9) * (1 + 1) - Real.sqrt 2 * (1 / 2) * 1 * (11 / 9) * (1 / 4)
  set disc : ℝ := abar ^ 2 - 4 * (7 / 9) * (1 + 1) *
    (7 / 9 - 2 * Real.sqrt 2 * (1 / 4) * 1 * (11 / 9) * (1 / 2))
  have habar_lo : (197 / 48 : ℝ) < abar := by dsimp only [abar]; linarith [hsqrt_lt]
  have habar_hi : abar < 1483 / 360 := by dsimp only [abar]; linarith [hsqrt_lo]
  have hdisc_lt : disc < 4 ^ 2 := by
    dsimp only [disc]
    have hsq : abar ^ 2 < (1483 / 360 : ℝ) ^ 2 := by nlinarith
    linarith [hsqrt_lt]
  have hsqrt_disc : Real.sqrt disc < 4 := (Real.sqrt_lt' (by norm_num)).2 hdisc_lt
  refine ⟨hClosed, hF0_norm, hstat, hinj, hBdd, hγ_eq, ?_, ?_⟩
  · rw [hF0_norm, hβ_eq, hγ_eq]; linarith [hsqrt_lt]
  · rw [smaleRadius_def]
    rw [hF0_norm, hβ_eq, hγ_eq]
    refine lt_min (by linarith) ?_
    have hgoal_eq :
        ((1 + 1 / 10 : ℝ) * (10 / 9) * 1 + 2 * (1 - 1 / 10 * (10 / 9) - 1 / 9) * (1 + 1) -
            Real.sqrt 2 * (1 / 2) * 1 * ((1 + 1 / 10) * (10 / 9) * 1) * (1 / 4) -
          Real.sqrt (((1 + 1 / 10) * (10 / 9) * 1 +
              2 * (1 - 1 / 10 * (10 / 9) - 1 / 9) * (1 + 1) -
              Real.sqrt 2 * (1 / 2) * 1 * ((1 + 1 / 10) * (10 / 9) * 1) * (1 / 4)) ^ 2 -
            4 * (1 - 1 / 10 * (10 / 9) - 1 / 9) * (1 + 1) *
              (1 - 1 / 10 * (10 / 9) - 1 / 9 -
                2 * Real.sqrt 2 * (1 / 4) * 1 * ((1 + 1 / 10) * (10 / 9) * 1) * (1 / 2)))) /
          (2 * (1 - 1 / 10 * (10 / 9) - 1 / 9) * (1 / 2) * (1 + 1)) =
        (abar - Real.sqrt disc) / (2 * (7 / 9) * (1 / 2) * (1 + 1)) := by
      dsimp only [disc, abar]; ring_nf
    rw [hgoal_eq]
    exact (lt_div_iff₀ (by norm_num)).2 (by linarith)

private lemma smaleWitness_seq_props :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 0]
    let θ : ℕ → ℝ := fun _ ↦ 1 / 100
    (∀ k, (smaleWitnessB k).IsInvertible) ∧
    (∀ k, ‖(smaleWitnessB k).inverse ∘L
      ((fderiv ℝ smaleWitnessF (inexactGaussNewtonIter ℝ smaleWitnessF
          smaleWitnessB smaleWitnessRem x₀ k)).adjoint ∘L
        fderiv ℝ smaleWitnessF (inexactGaussNewtonIter ℝ smaleWitnessF
          smaleWitnessB smaleWitnessRem x₀ k))‖ ≤ 10 / 9) ∧
    (∀ k, ‖(smaleWitnessB k).inverse ∘L
      ((fderiv ℝ smaleWitnessF (inexactGaussNewtonIter ℝ smaleWitnessF
          smaleWitnessB smaleWitnessRem x₀ k)).adjoint ∘L
        fderiv ℝ smaleWitnessF (inexactGaussNewtonIter ℝ smaleWitnessF
          smaleWitnessB smaleWitnessRem x₀ k)) - 1‖ ≤ 1 / 9) ∧
    (∀ k, (smaleWitnessP k).IsInvertible) ∧
    (∀ k, ‖smaleWitnessP k (smaleWitnessRem k)‖ ≤
      θ k * ‖smaleWitnessP k ((fderiv ℝ smaleWitnessF
          (inexactGaussNewtonIter ℝ smaleWitnessF smaleWitnessB smaleWitnessRem x₀ k)).adjoint
        (smaleWitnessF (inexactGaussNewtonIter ℝ smaleWitnessF
          smaleWitnessB smaleWitnessRem x₀ k)))‖) ∧
    (∀ k, 0 ≤ θ k * opCond (smaleWitnessP k ∘L
      ((fderiv ℝ smaleWitnessF (inexactGaussNewtonIter ℝ smaleWitnessF
          smaleWitnessB smaleWitnessRem x₀ k)).adjoint ∘L
        fderiv ℝ smaleWitnessF (inexactGaussNewtonIter ℝ smaleWitnessF
          smaleWitnessB smaleWitnessRem x₀ k))) ∧
      θ k * opCond (smaleWitnessP k ∘L
        ((fderiv ℝ smaleWitnessF (inexactGaussNewtonIter ℝ smaleWitnessF
            smaleWitnessB smaleWitnessRem x₀ k)).adjoint ∘L
          fderiv ℝ smaleWitnessF (inexactGaussNewtonIter ℝ smaleWitnessF
            smaleWitnessB smaleWitnessRem x₀ k))) ≤ 1 / 10) ∧
    smaleWitnessB 0 ≠ (fderiv ℝ smaleWitnessF x₀).adjoint ∘L fderiv ℝ smaleWitnessF x₀ ∧
    (∀ c : ℝ, smaleWitnessP 0 ≠ c • 1) ∧
    smaleWitnessRem 0 ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 0]
  let seq := smaleWitnessIterSeq x₀
  have hseq_eq : ∀ k : ℕ,
      inexactGaussNewtonIter ℝ smaleWitnessF smaleWitnessB smaleWitnessRem x₀ k = seq k := by
    intro k; induction k with | zero => rfl | succ k ih => rw [inexactGaussNewtonIter_succ, ih]; rfl
  have hP_inv : (smaleDiag2 1 (1 / 4)).IsInvertible :=
    (smaleDiag2_isInvertible one_ne_zero (by norm_num)).1
  have hseq_state : ∀ k : ℕ, |seq k 0| ≤ 1 / 100 ∧ seq k 1 = 0 := by
    intro k; induction k with
    | zero => simp [seq, smaleWitnessIterSeq, x₀]
    | succ k ih =>
      have hk0_abs := ih.1; have hk1 := ih.2
      have h1x_pos : 0 < 1 + seq k 0 := by linarith [abs_le.1 hk0_abs]
      have hB_eq : smaleWitnessB k =
          smaleDiag2 ((9 / 10 : ℝ) * (1 + seq k 0) ^ 2) ((9 / 10 : ℝ) * 4) := by
        change (9 / 10 : ℝ) •
          ((fderiv ℝ smaleWitnessF (seq k)).adjoint ∘L fderiv ℝ smaleWitnessF (seq k)) = _
        rw [adjoint_comp_smaleWitnessDF_eq, smaleDiag2_smul]
      have hB_inv_eq : (smaleWitnessB k).inverse =
          smaleDiag2 ((9 / 10 * (1 + seq k 0) ^ 2)⁻¹) ((9 / 10 * 4)⁻¹) := by
        rw [hB_eq]
        exact (smaleDiag2_isInvertible (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1x_pos.ne'))
          (by norm_num)).2
      have hstep_eq : seq (k + 1) = seq k + (smaleWitnessB k).inverse
          (-(101 / 100 : ℝ) •
            ((fderiv ℝ smaleWitnessF (seq k)).adjoint (smaleWitnessF (seq k)))) := by
        change seq k + (smaleWitnessB k).inverse (-((fderiv ℝ smaleWitnessF (seq k)).adjoint
            (smaleWitnessF (seq k))) + -(1 / 100 : ℝ) •
            ((fderiv ℝ smaleWitnessF (seq k)).adjoint (smaleWitnessF (seq k)))) = _
        congr 2; module
      have hnext0 : seq (k + 1) 0 =
          seq k 0 * ((-11 + 79 / 2 * seq k 0) / (90 * (1 + seq k 0))) := by
        rw [hstep_eq, PiLp.add_apply, hB_inv_eq, smaleWitness_grad_eq]
        change seq k 0 + (9 / 10 * (1 + seq k 0) ^ 2)⁻¹ *
            (-(101 / 100 : ℝ) * ((1 + seq k 0) * (seq k 0 + seq k 0 ^ 2 / 2))) = _
        field_simp [h1x_pos.ne']; ring
      have hnext1 : seq (k + 1) 1 = 0 := by
        rw [hstep_eq, PiLp.add_apply, hB_inv_eq, smaleWitness_grad_eq]
        change seq k 1 + (9 / 10 * 4)⁻¹ * (-(101 / 100 : ℝ) * (4 * seq k 1)) = 0
        rw [hk1]; ring
      refine ⟨?_, hnext1⟩; rw [hnext0, abs_mul]
      have hfac_abs : |(-11 + 79 / 2 * seq k 0) / (90 * (1 + seq k 0))| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.2 (mul_ne_zero (by norm_num) h1x_pos.ne')),
          abs_of_pos (mul_pos (by norm_num) h1x_pos)]
        have := abs_le.1 hk0_abs; exact abs_le.2 ⟨by linarith, by linarith⟩
      exact (mul_le_of_le_one_right (abs_nonneg _) hfac_abs).trans hk0_abs
  have hseq_op_props : ∀ k : ℕ,
      (smaleWitnessB k).IsInvertible ∧
      ‖(smaleWitnessB k).inverse ∘L ((fderiv ℝ smaleWitnessF (seq k)).adjoint ∘L
        fderiv ℝ smaleWitnessF (seq k))‖ ≤ 10 / 9 ∧
      ‖(smaleWitnessB k).inverse ∘L ((fderiv ℝ smaleWitnessF (seq k)).adjoint ∘L
        fderiv ℝ smaleWitnessF (seq k)) - 1‖ ≤ 1 / 9 ∧
      0 ≤ (1 / 100 : ℝ) * opCond (smaleWitnessP k ∘L ((fderiv ℝ smaleWitnessF (seq k)).adjoint ∘L
        fderiv ℝ smaleWitnessF (seq k))) ∧
      (1 / 100 : ℝ) * opCond (smaleWitnessP k ∘L ((fderiv ℝ smaleWitnessF (seq k)).adjoint ∘L
        fderiv ℝ smaleWitnessF (seq k))) ≤ 1 / 10 := by
    intro k
    have hk0_bounds := abs_le.1 (hseq_state k).1
    have h1x_lo : 99 / 100 ≤ 1 + seq k 0 := by linarith
    have hsq_hi : (1 + seq k 0) ^ 2 ≤ 2 := by nlinarith
    have hsq_ne : (1 + seq k 0) ^ 2 ≠ 0 := by nlinarith
    have hinv_lo : ((1 + seq k 0) ^ 2)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by nlinarith)]; nlinarith
    have hM_eq : (fderiv ℝ smaleWitnessF (seq k)).adjoint ∘L fderiv ℝ smaleWitnessF (seq k) =
        smaleDiag2 ((1 + seq k 0) ^ 2) 4 := adjoint_comp_smaleWitnessDF_eq (seq k)
    have hB_eq : smaleWitnessB k =
        smaleDiag2 ((9 / 10) * (1 + seq k 0) ^ 2) ((9 / 10) * 4) := by
      change (9 / 10 : ℝ) •
        ((fderiv ℝ smaleWitnessF (seq k)).adjoint ∘L fderiv ℝ smaleWitnessF (seq k)) = _
      rw [hM_eq, smaleDiag2_smul]
    obtain ⟨hB_inv, hB_inverse⟩ := smaleDiag2_isInvertible
      (a := (9 / 10) * (1 + seq k 0) ^ 2) (b := (9 / 10) * 4)
      (mul_ne_zero (by norm_num) hsq_ne) (by norm_num)
    have hBM :
        (smaleWitnessB k).inverse ∘L smaleDiag2 ((1 + seq k 0) ^ 2) 4 = (10 / 9 : ℝ) • 1 := by
      rw [hB_eq, hB_inverse, smaleDiag2_comp]; ext v i; fin_cases i
      · change (9 / 10 * (1 + seq k 0) ^ 2)⁻¹ * (1 + seq k 0) ^ 2 * v 0 = (10 / 9 : ℝ) * v 0
        field_simp [hsq_ne]
      · change (9 / 10 * 4)⁻¹ * 4 * v 1 = (10 / 9 : ℝ) * v 1; norm_num
    have hone_le : ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have hPM_eq : smaleWitnessP k ∘L smaleDiag2 ((1 + seq k 0) ^ 2) 4 =
        smaleDiag2 ((1 + seq k 0) ^ 2) 1 := by
      dsimp only [smaleWitnessP]; rw [smaleDiag2_comp]; congr 1 <;> norm_num
    have hPM_inv := smaleDiag2_isInvertible (a := (1 + seq k 0) ^ 2) (b := 1) hsq_ne one_ne_zero
    have hcond_PM : opCond (smaleWitnessP k ∘L smaleDiag2 ((1 + seq k 0) ^ 2) 4) ≤ 4 := by
      rw [hPM_eq, opCond_def, hPM_inv.2]
      have hn1 := norm_smaleDiag2_le (a := (1 + seq k 0) ^ 2) (b := 1) (M := 2) (by norm_num)
        (by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq_hi) (by norm_num)
      have hn2 := norm_smaleDiag2_le (a := ((1 + seq k 0) ^ 2)⁻¹) (b := (1 : ℝ)⁻¹) (M := 2)
        (by norm_num) (by rw [abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]; exact hinv_lo)
        (by norm_num)
      exact (mul_le_mul hn1 hn2 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    rw [hM_eq]; refine ⟨hB_eq ▸ hB_inv, ?_, ?_,
      mul_nonneg (by norm_num) (opCond_nonneg _), ?_⟩
    · rw [hBM, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) hone_le
    · rw [hBM, show (10 / 9 : ℝ) •
          (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) - 1 =
        (1 / 9 : ℝ) • 1 by ext v i; fin_cases i <;> · simp; ring,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) hone_le
    · exact (mul_le_mul_of_nonneg_left hcond_PM (by norm_num)).trans (by norm_num)
  have hrem0_ne : smaleWitnessRem 0 ≠ 0 := smul_ne_zero (by norm_num) fun h0 ↦ by
    change (fderiv ℝ smaleWitnessF x₀).adjoint (smaleWitnessF x₀) = 0 at h0
    rw [smaleWitness_grad_eq x₀] at h0
    have hv := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    change (1 + (1 / 100 : ℝ)) * (1 / 100 + (1 / 100) ^ 2 / 2) = 0 at hv; norm_num at hv
  have hB0_ne : smaleWitnessB 0 ≠
      (fderiv ℝ smaleWitnessF x₀).adjoint ∘L fderiv ℝ smaleWitnessF x₀ := by
    intro hEq
    change (9 / 10 : ℝ) • ((fderiv ℝ smaleWitnessF x₀).adjoint ∘L fderiv ℝ smaleWitnessF x₀) =
      (fderiv ℝ smaleWitnessF x₀).adjoint ∘L fderiv ℝ smaleWitnessF x₀ at hEq
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hval := congrArg (fun L ↦ (L e₀) 0) hEq
    rw [smul_apply, PiLp.smul_apply, smul_eq_mul, adjoint_comp_smaleWitnessDF_eq x₀] at hval
    have hm0 : smaleDiag2 ((1 + x₀ 0) ^ 2) 4 e₀ 0 = (1 + (1 / 100 : ℝ)) ^ 2 * 1 := rfl
    rw [hm0] at hval; norm_num at hval
  have hP0_nonscalar : ∀ c : ℝ, smaleWitnessP 0 ≠ c • 1 := by
    intro c hc
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h0 := congrArg (fun L ↦ (L e₀) 0) hc
    have h1 := congrArg (fun L ↦ (L e₁) 1) hc
    change (1 : ℝ) * 1 = c * 1 at h0; change (1 / 4 : ℝ) * 1 = c * 1 at h1; linarith
  refine ⟨fun k ↦ (hseq_op_props k).1,
    fun k ↦ by rw [hseq_eq k]; exact (hseq_op_props k).2.1,
    fun k ↦ by rw [hseq_eq k]; exact (hseq_op_props k).2.2.1,
    fun _ ↦ hP_inv,
    fun k ↦ by
      rw [hseq_eq k]
      change ‖smaleWitnessP k (-(1 / 100 : ℝ) •
          ((fderiv ℝ smaleWitnessF (seq k)).adjoint (smaleWitnessF (seq k))))‖ ≤ (1 / 100 : ℝ) *
        ‖smaleWitnessP k ((fderiv ℝ smaleWitnessF (seq k)).adjoint (smaleWitnessF (seq k)))‖
      rw [map_smul, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg],
    fun k ↦ by rw [hseq_eq k]; exact ⟨(hseq_op_props k).2.2.2.1, (hseq_op_props k).2.2.2.2⟩,
    hB0_ne, hP0_nonscalar, hrem0_ne⟩

/-- Non-degenerate overdetermined real analytic witness for `smaleInexactGaussNewton_converges`:
on `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`, the map
`F(x₀, x₁) = (x₀ + x₀ ^ 2 / 2, 2 * x₁, 1 / 4)` is analytic on `Set.univ` with `smaleGamma = 1 / 2`,
nonzero solution residual `‖F 0‖ = 1 / 4`, strictly approximate normal operators
`B k = (9 / 10) • F'(x k)^* F'(x k)`, non-scalar preconditioner `P k = diag(1, 1 / 4)`, positive
forcing term `ϑ = 1 / 10`, and nonzero initial residual `rem 0 ≠ 0`, satisfying every hypothesis
of `smaleInexactGaussNewton_converges`, remaining inside the convergence ball, and converging to
`0`. -/
theorem exists_overdetermined_smaleInexactGaussNewton_witness :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![x 0 + x 0 ^ 2 / 2, 2 * x 1, (1 / 4 : ℝ)]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let xStar : EuclideanSpace ℝ (Fin 2) := 0; let R : ℝ := 2
    let ϑ : ℝ := 1 / 10; let ω₁ : ℝ := 10 / 9; let ω₂ : ℝ := 1 / 9
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 0]
    ∃ (hClosed : IsClosed ((fderiv ℝ F xStar).range : Set (EuclideanSpace ℝ (Fin 3))))
      (B P : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (θ : ℕ → ℝ) (rem : ℕ → EuclideanSpace ℝ (Fin 2)),
      let c := ‖F xStar‖; let β := ‖moorePenrose (fderiv ℝ F xStar) hClosed‖
      let γ := smaleGamma ℝ F xStar; let κ := domainKappa Ω xStar R
      let r := smaleRadius c β γ κ ϑ ω₁ ω₂
      0 < γ ∧ γ = 1 / 2 ∧ 0 < ‖F xStar‖ ∧ 0 < ϑ ∧
      B 0 ≠ (fderiv ℝ F x₀).adjoint ∘L fderiv ℝ F x₀ ∧
      (P 0).IsInvertible ∧ (∀ c : ℝ, P 0 ≠ c • 1) ∧ 0 < θ 0 ∧ rem 0 ≠ 0 ∧ 0 < r ∧
      x₀ ∈ Metric.ball xStar r ∧
      (∀ k, inexactGaussNewtonIter ℝ F B rem x₀ k ∈ Metric.ball xStar r) ∧
      Tendsto (inexactGaussNewtonIter ℝ F B rem x₀) atTop (𝓝 xStar) := by
  dsimp only
  have hF_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![x 0 + x 0 ^ 2 / 2, 2 * x 1, (1 / 4 : ℝ)]) = smaleWitnessF := rfl
  rw [hF_eq]
  obtain ⟨hClosed, hF0_norm, hstat, hinj, hBdd, hγ_eq, hcond, hr_gt⟩ := smaleWitness_base_props
  obtain ⟨hB_inv, hB1, hB2, hP_inv, hrem_all, hθ_all, hB0_ne, hP0_nonscalar, hrem0_ne⟩ :=
    smaleWitness_seq_props
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 0]
  have hx₀_ball : x₀ ∈ Metric.ball 0
      (smaleRadius ‖smaleWitnessF 0‖ ‖moorePenrose (fderiv ℝ smaleWitnessF 0) hClosed‖
        (smaleGamma ℝ smaleWitnessF 0)
        (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2)
        (1 / 10) (10 / 9) (1 / 9)) := by
    rw [Metric.mem_ball, dist_zero_right, show ‖x₀‖ = 1 / 100 by simp [x₀, norm_toLp2]]
    exact hr_gt
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖x₀‖ = 1 / 100 := by simp [x₀, norm_toLp2]
    rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨hr_pos, hconv⟩ :=
    smaleInexactGaussNewton_converges isOpen_univ analyticOnNhd_smaleWitnessF (Set.mem_univ 0)
      (by norm_num : (0 : ℝ) < 2) hClosed hstat hinj hBdd (by norm_num) (by norm_num) hcond
  obtain ⟨_, _, hball_all, htend, _⟩ :=
    hconv x₀ hx₀_ball hx₀_ne smaleWitnessB smaleWitnessP (fun _ ↦ 1 / 100) smaleWitnessRem
      hB_inv hB1 hB2 hP_inv hrem_all hθ_all
  refine ⟨hClosed, smaleWitnessB, smaleWitnessP, fun _ ↦ 1 / 100, smaleWitnessRem,
    by rw [hγ_eq]; norm_num, hγ_eq,
    by change 0 < ‖smaleWitnessF 0‖; rw [hF0_norm]; norm_num,
    by norm_num, hB0_ne, hP_inv 0, hP0_nonscalar, by norm_num, hrem0_ne,
    hr_pos (by rw [hγ_eq]; norm_num), ?_, hball_all, htend⟩
  change x₀ ∈ Metric.ball 0
    (smaleRadius ‖smaleWitnessF 0‖ ‖moorePenrose (fderiv ℝ smaleWitnessF 0) hClosed‖
      (smaleGamma ℝ smaleWitnessF 0)
      (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2)
      (1 / 10) (10 / 9) (1 / 9))
  exact hx₀_ball

end SmaleWitness

end Papers.arxiv_1008_1916
