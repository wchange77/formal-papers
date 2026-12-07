module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Liu, Ziming Liu, Jeff Gore, "FOCUS:
   First Order Concentrated Updating Scheme", arXiv:2501.12243 (v1),
   https://arxiv.org/abs/2501.12243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12243.Landscape2D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# High-Dimensional Axially Symmetric Narrowing-Valley Loss Landscape

Formalization under standard Lean axioms of the high-dimensional axially symmetric narrowing-valley
loss landscape from Appendix B of Yizhou Liu, Ziming
Liu, and Jeff Gore, *FOCUS: First Order Concentrated Updating Scheme* (`arXiv:2501.12243v1`,
`FOCUS.tex`).

## Main declarations

- `Papers.arxiv_2501_12243.axialToyLoss`, `Papers.arxiv_2501_12243.axialToyLoss_def`,
  `Papers.arxiv_2501_12243.axialToyLoss_apply`,
  `Papers.arxiv_2501_12243.axialToyLoss_valleyFloor`,
  `Papers.arxiv_2501_12243.axialToyLoss_symm_single_zero`,
  `Papers.arxiv_2501_12243.tendsto_axialToyLoss_valleyFloor_atBot`,
  `Papers.arxiv_2501_12243.deriv_axialToyLoss_orth`,
  `Papers.arxiv_2501_12243.secondDeriv_axialToyLoss_orth_eq`,
  `Papers.arxiv_2501_12243.secondDeriv_axialToyLoss_orth_strictMono`,
  `Papers.arxiv_2501_12243.hasFDerivAt_axialToyLoss`,
  `Papers.arxiv_2501_12243.hasGradientAt_axialToyLoss`,
  `Papers.arxiv_2501_12243.gradient_axialToyLoss`,
  `Papers.arxiv_2501_12243.gradient_axialToyLoss_ne_zero`,
  `Papers.arxiv_2501_12243.axialToyLoss_zero_eq`,
  `Papers.arxiv_2501_12243.axialToyLoss_zero_eq_toyLossVec`,
  `Papers.arxiv_2501_12243.canonicalAxialToyLoss100`,
  `Papers.arxiv_2501_12243.canonicalAxialToyLoss100_def`,
  `Papers.arxiv_2501_12243.canonicalAxialToyLoss100_apply`,
  `Papers.arxiv_2501_12243.gradient_canonicalAxialToyLoss100_ne_zero`,
  `Papers.arxiv_2501_12243.secondDeriv_canonicalAxialToyLoss100_orth_eq`.

## Source correspondence

Corresponds to `FOCUS.tex` (`arXiv:2501.12243v1`), Appendix B
Figure 6:
- General `(n + 2)`-dimensional axially symmetric landscape under orthogonal rotation `Q`:
  `axialToyLoss`, `axialToyLoss_valleyFloor`, `tendsto_axialToyLoss_valleyFloor_atBot`,
  `secondDeriv_axialToyLoss_orth_eq`, `secondDeriv_axialToyLoss_orth_strictMono`,
  `gradient_axialToyLoss`, `gradient_axialToyLoss_ne_zero`, `axialToyLoss_zero_eq_toyLossVec`.
- `100`-dimensional instantiation (`n = 98`) from Figure 6 right panel: `canonicalAxialToyLoss100`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_12243

/-! ### High-dimensional axially symmetric narrowing-valley loss -/

section HighDimAxialLandscape

/-- High-dimensional axially symmetric narrowing-valley loss on `EuclideanSpace ℝ (Fin (n + 2))`
under an orthogonal transformation `Q`: coordinate `0` of `Q z` is the valley coordinate `u`,
and the remaining `n + 1` coordinates form the axially symmetric orthogonal vector `v`. -/
@[expose] noncomputable def axialToyLoss {n : ℕ} (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (z : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  (a / 2) * (Q z 0) ^ 2 * (∑ k : Fin (n + 1), (Q z k.succ) ^ 2) - c * (Q z 0)

/-- Definitional unfolding of `axialToyLoss`. -/
theorem axialToyLoss_def {n : ℕ} (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) :
    axialToyLoss a c Q = fun z ↦
      (a / 2) * (Q z 0) ^ 2 * (∑ k : Fin (n + 1), (Q z k.succ) ^ 2) - c * (Q z 0) := rfl

/-- Pointwise evaluation of `axialToyLoss`. -/
@[simp, grind =]
theorem axialToyLoss_apply {n : ℕ} (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (z : EuclideanSpace ℝ (Fin (n + 2))) :
    axialToyLoss a c Q z =
      (a / 2) * (Q z 0) ^ 2 * (∑ k : Fin (n + 1), (Q z k.succ) ^ 2) - c * (Q z 0) := rfl

/-- On the valley floor `∀ k : Fin (n + 1), Q z k.succ = 0`, `axialToyLoss a c Q z = -c * Q z 0`. -/
theorem axialToyLoss_valleyFloor {n : ℕ} {a c : ℝ}
    {Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))}
    {z : EuclideanSpace ℝ (Fin (n + 2))} (hv : ∀ k : Fin (n + 1), Q z k.succ = 0) :
    axialToyLoss a c Q z = -c * (Q z 0) := by
  simp [axialToyLoss_apply, hv]

/-- Along the valley-floor ray `u ↦ Q.symm (EuclideanSpace.single 0 u)`, `axialToyLoss` equals
`-c * u`. -/
theorem axialToyLoss_symm_single_zero {n : ℕ} (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) (u : ℝ) :
    axialToyLoss a c Q (Q.symm (EuclideanSpace.single 0 u)) = -c * u := by
  rw [axialToyLoss_valleyFloor]
  · simp
  · intro k
    simp [Fin.succ_ne_zero]

/-- For `c > 0`, `axialToyLoss a c Q` diverges to `-∞` along the valley floor
`u ↦ Q.symm (EuclideanSpace.single 0 u)` as `u → +∞`. -/
theorem tendsto_axialToyLoss_valleyFloor_atBot {n : ℕ} {a c : ℝ}
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) (hc : 0 < c) :
    Filter.Tendsto (fun u : ℝ ↦ axialToyLoss a c Q (Q.symm (EuclideanSpace.single 0 u)))
      Filter.atTop Filter.atBot := by
  simp_rw [axialToyLoss_symm_single_zero]
  exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) Filter.tendsto_id

private lemma axialToyLoss_add_smul_orth {n : ℕ} (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (z : EuclideanSpace ℝ (Fin (n + 2))) (k : Fin (n + 1)) (s : ℝ) :
    axialToyLoss a c Q (z + s • Q.symm (EuclideanSpace.single k.succ 1)) =
      (a / 2) * (Q z 0) ^ 2 *
        ((∑ j : Fin (n + 1), (Q z j.succ) ^ 2) + 2 * Q z k.succ * s + s ^ 2) -
        c * (Q z 0) := by
  rw [axialToyLoss_apply]
  have hQ0 : Q (z + s • Q.symm (EuclideanSpace.single k.succ 1)) 0 = Q z 0 := by
    simp [map_add, map_smul, Fin.succ_ne_zero]
  have hQsucc : ∀ j : Fin (n + 1),
      (Q (z + s • Q.symm (EuclideanSpace.single k.succ 1)) j.succ) ^ 2 =
        (Q z j.succ) ^ 2 + (if j = k then 2 * Q z k.succ * s + s ^ 2 else 0) := by
    intro j
    simp only [map_add, map_smul, Q.apply_symm_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, Fin.succ_inj]
    split_ifs with hjk
    · subst hjk; ring
    · ring
  rw [hQ0]
  simp_rw [hQsucc, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- First directional derivative of `axialToyLoss a c Q` along the `k`-th orthogonal direction
`Q.symm (EuclideanSpace.single k.succ 1)` at `z + t • Q.symm (EuclideanSpace.single k.succ 1)`. -/
theorem deriv_axialToyLoss_orth {n : ℕ} (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (z : EuclideanSpace ℝ (Fin (n + 2))) (k : Fin (n + 1)) (t : ℝ) :
    deriv (fun s : ℝ ↦ axialToyLoss a c Q (z + s • Q.symm (EuclideanSpace.single k.succ 1))) t =
      a * (Q z 0) ^ 2 * (Q z k.succ + t) := by
  simp_rw [axialToyLoss_add_smul_orth]
  set u := Q z 0
  set S := ∑ j : Fin (n + 1), (Q z j.succ) ^ 2
  set vk := Q z k.succ
  have hquad : HasDerivAt (fun s : ℝ ↦ S + 2 * vk * s + s ^ 2)
      (0 + 2 * vk * 1 + ↑2 * t ^ (2 - 1)) t :=
    ((hasDerivAt_const t S).add ((hasDerivAt_id t).const_mul (2 * vk))).add (hasDerivAt_pow 2 t)
  have hloss : HasDerivAt
      (fun s : ℝ ↦ (a / 2) * u ^ 2 * (S + 2 * vk * s + s ^ 2) - c * u)
      ((a / 2) * u ^ 2 * (0 + 2 * vk * 1 + ↑2 * t ^ (2 - 1))) t :=
    (hquad.const_mul ((a / 2) * u ^ 2)).sub_const (c * u)
  rw [hloss.deriv]
  ring

/-- Second directional derivative of `axialToyLoss a c Q` along any orthogonal basis vector
`Q.symm (EuclideanSpace.single k.succ 1)` equals `a * (Q z 0) ^ 2`, independent of `k`. -/
theorem secondDeriv_axialToyLoss_orth_eq {n : ℕ} (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (z : EuclideanSpace ℝ (Fin (n + 2))) (k : Fin (n + 1)) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      axialToyLoss a c Q (z + s • Q.symm (EuclideanSpace.single k.succ 1))) t) 0 =
      a * (Q z 0) ^ 2 := by
  simp_rw [deriv_axialToyLoss_orth]
  set u := Q z 0
  set vk := Q z k.succ
  have h1 : HasDerivAt (fun t : ℝ ↦ vk + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add vk
  have h2 : HasDerivAt (fun t : ℝ ↦ a * u ^ 2 * (vk + t)) (a * u ^ 2 * 1) 0 :=
    h1.const_mul (a * u ^ 2)
  rw [h2.deriv, mul_one]

/-- Along the valley floor `u ↦ Q.symm (EuclideanSpace.single 0 u)`, the orthogonal curvature of
`axialToyLoss a c Q` is strictly increasing for `0 ≤ u₁ < u₂` and `a > 0`. -/
theorem secondDeriv_axialToyLoss_orth_strictMono {n : ℕ} {a : ℝ} (c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (k : Fin (n + 1)) {u₁ u₂ : ℝ} (ha : 0 < a) (hu₁ : 0 ≤ u₁) (hu : u₁ < u₂) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      axialToyLoss a c Q (Q.symm (EuclideanSpace.single 0 u₁) +
        s • Q.symm (EuclideanSpace.single k.succ 1))) t) 0 <
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      axialToyLoss a c Q (Q.symm (EuclideanSpace.single 0 u₂) +
        s • Q.symm (EuclideanSpace.single k.succ 1))) t) 0 := by
  rw [secondDeriv_axialToyLoss_orth_eq, secondDeriv_axialToyLoss_orth_eq]
  simp only [Q.apply_symm_apply, PiLp.single_apply, ite_true]
  have hsq : u₁ ^ 2 < u₂ ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hsq ha

/-- Exact Fréchet derivative of `axialToyLoss a c Q` at `z`. -/
theorem hasFDerivAt_axialToyLoss {n : ℕ} (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (z : EuclideanSpace ℝ (Fin (n + 2))) :
    HasFDerivAt (axialToyLoss a c Q)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 2)))
        (Q.symm ((a * (Q z 0) * (∑ k : Fin (n + 1), (Q z k.succ) ^ 2) - c) •
            EuclideanSpace.single 0 1 +
          ∑ k : Fin (n + 1), (a * (Q z 0) ^ 2 * Q z k.succ) •
            EuclideanSpace.single k.succ 1)))
      z := by
  let Qclm : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hcoord : ∀ i : Fin (n + 2),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 2)) ↦ Q w i)
        ((EuclideanSpace.proj i).comp Qclm) z := fun i ↦
    ((EuclideanSpace.proj i).comp Qclm).hasFDerivAt
  have hu := hcoord 0
  have hvsq := HasFDerivAt.sum fun (k : Fin (n + 1)) (_ : k ∈ Finset.univ) ↦
    (hcoord k.succ).pow 2
  have hraw := (((hu.pow 2).const_mul (a / 2)).mul hvsq).sub (hu.const_mul c)
  have hcongr : HasFDerivAt (axialToyLoss a c Q) _ z :=
    hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp [axialToyLoss_apply])
  convert hcongr using 1
  ext h
  rw [InnerProductSpace.toDual_apply_apply, ← Q.inner_map_map, Q.apply_symm_apply,
    inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left, sum_inner]
  simp only [inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
    sub_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, Qclm, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Finset.sum_apply, sub_mul, Finset.mul_sum, Finset.sum_mul]
  have hsum_eq :
      ∑ x : Fin (n + 1), a * Q z 0 ^ 2 * Q z x.succ * Q h x.succ =
        ∑ x : Fin (n + 1), a / 2 * Q z 0 ^ 2 * (2 * Q z x.succ * Q h x.succ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hsum_eq0 :
      ∑ i : Fin (n + 1), a * Q z 0 * Q z i.succ ^ 2 * Q h 0 =
        ∑ x : Fin (n + 1), Q z x.succ ^ 2 * (a / 2 * (2 * Q z 0 * Q h 0)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hsum_eq, hsum_eq0]
  ring

/-- Exact gradient relation `HasGradientAt` for `axialToyLoss a c Q`. -/
theorem hasGradientAt_axialToyLoss {n : ℕ} (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (z : EuclideanSpace ℝ (Fin (n + 2))) :
    HasGradientAt (axialToyLoss a c Q)
      (Q.symm ((a * (Q z 0) * (∑ k : Fin (n + 1), (Q z k.succ) ^ 2) - c) •
          EuclideanSpace.single 0 1 +
        ∑ k : Fin (n + 1), (a * (Q z 0) ^ 2 * Q z k.succ) •
          EuclideanSpace.single k.succ 1))
      z :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_axialToyLoss a c Q z)

/-- Explicit formula for `gradient (axialToyLoss a c Q) z`. -/
theorem gradient_axialToyLoss {n : ℕ} (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (z : EuclideanSpace ℝ (Fin (n + 2))) :
    gradient (axialToyLoss a c Q) z =
      Q.symm ((a * (Q z 0) * (∑ k : Fin (n + 1), (Q z k.succ) ^ 2) - c) •
          EuclideanSpace.single 0 1 +
        ∑ k : Fin (n + 1), (a * (Q z 0) ^ 2 * Q z k.succ) •
          EuclideanSpace.single k.succ 1) :=
  (hasGradientAt_axialToyLoss a c Q z).gradient

/-- Whenever `c ≠ 0`, `axialToyLoss a c Q` has no stationary points anywhere in
`EuclideanSpace ℝ (Fin (n + 2))`. -/
theorem gradient_axialToyLoss_ne_zero {n : ℕ} {a c : ℝ}
    (Q : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (z : EuclideanSpace ℝ (Fin (n + 2))) (hc : c ≠ 0) :
    gradient (axialToyLoss a c Q) z ≠ 0 := by
  rw [gradient_axialToyLoss]
  set u := Q z 0
  set S := ∑ k : Fin (n + 1), (Q z k.succ) ^ 2
  set g₀ : EuclideanSpace ℝ (Fin (n + 2)) :=
    (a * u * S - c) • EuclideanSpace.single 0 1 +
      ∑ k : Fin (n + 1), (a * u ^ 2 * Q z k.succ) • EuclideanSpace.single k.succ 1
  intro hzero
  have hg₀ : g₀ = 0 := by
    calc
      g₀ = Q (Q.symm g₀) := (Q.apply_symm_apply g₀).symm
      _ = Q 0 := by rw [hzero]
      _ = 0 := map_zero Q
  have h0 : a * u * S = c := by
    have hi : inner ℝ (EuclideanSpace.single (0 : Fin (n + 2)) 1) g₀ = 0 := by
      rw [hg₀, inner_zero_right]
    dsimp only [g₀] at hi
    rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left, inner_sum] at hi
    simp_rw [inner_smul_right, EuclideanSpace.inner_single_left] at hi
    simp [Fin.succ_ne_zero] at hi
    linarith
  have hk : ∀ k : Fin (n + 1), a * u ^ 2 * Q z k.succ = 0 := by
    intro k
    have hi : inner ℝ (EuclideanSpace.single k.succ 1) g₀ = 0 := by
      rw [hg₀, inner_zero_right]
    dsimp only [g₀] at hi
    rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left, inner_sum] at hi
    simp_rw [inner_smul_right, EuclideanSpace.inner_single_left] at hi
    simp [Fin.succ_ne_zero] at hi
    simpa using hi
  have hS : a * u ^ 2 * S = 0 := by
    calc
      a * u ^ 2 * S = ∑ k : Fin (n + 1), (a * u ^ 2 * Q z k.succ) * Q z k.succ := by
        simp only [S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      _ = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hk k, zero_mul]
  have hcu : c * u = 0 := by
    calc
      c * u = (a * u * S) * u := by rw [h0]
      _ = a * u ^ 2 * S := by ring
      _ = 0 := hS
  rcases mul_eq_zero.mp hcu with rfl | hu0
  · exact hc rfl
  · rw [hu0, mul_zero, zero_mul] at h0
    exact hc h0.symm

/-- When `n = 0`, `axialToyLoss` under any `Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] _` reduces to
`(a / 2) * (Q z 0) ^ 2 * (Q z 1) ^ 2 - c * (Q z 0)`. -/
theorem axialToyLoss_zero_eq (a c : ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) :
    axialToyLoss a c Q z = (a / 2) * (Q z 0) ^ 2 * (Q z 1) ^ 2 - c * (Q z 0) := by
  simp [axialToyLoss_apply]

/-- When `n = 0`, `axialToyLoss` under `rotEquiv θ` agrees with `toyLossVec`. -/
theorem axialToyLoss_zero_eq_toyLossVec (a c θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    axialToyLoss a c (rotEquiv θ) z = toyLossVec a c θ z := by
  simp [axialToyLoss_apply, toyLossVec_apply, toyLoss_apply, rotEquiv_apply]

/-- `100`-dimensional axially symmetric narrowing-valley benchmark loss (`n = 98`, `a = 10`,
`c = 1 / 10`) under an orthogonal transformation `Q` on `EuclideanSpace ℝ (Fin 100)`. -/
@[expose] noncomputable def canonicalAxialToyLoss100
    (Q : EuclideanSpace ℝ (Fin 100) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 100))
    (z : EuclideanSpace ℝ (Fin 100)) : ℝ :=
  axialToyLoss 10 (1 / 10) Q z

/-- Definitional unfolding of `canonicalAxialToyLoss100`. -/
theorem canonicalAxialToyLoss100_def
    (Q : EuclideanSpace ℝ (Fin 100) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 100)) :
    canonicalAxialToyLoss100 Q = fun z ↦ axialToyLoss 10 (1 / 10) Q z := rfl

/-- Pointwise evaluation of `canonicalAxialToyLoss100`. -/
@[simp, grind =]
theorem canonicalAxialToyLoss100_apply
    (Q : EuclideanSpace ℝ (Fin 100) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 100))
    (z : EuclideanSpace ℝ (Fin 100)) :
    canonicalAxialToyLoss100 Q z = axialToyLoss 10 (1 / 10) Q z := rfl

/-- In `100` dimensions (`canonicalAxialToyLoss100 Q`), the gradient is everywhere nonzero. -/
theorem gradient_canonicalAxialToyLoss100_ne_zero
    (Q : EuclideanSpace ℝ (Fin 100) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 100))
    (z : EuclideanSpace ℝ (Fin 100)) :
    gradient (canonicalAxialToyLoss100 Q) z ≠ 0 := by
  rw [canonicalAxialToyLoss100_def]
  exact gradient_axialToyLoss_ne_zero Q z (by norm_num)

/-- In `100` dimensions, the orthogonal curvature along every transverse direction `k : Fin 99`
at `z` equals `10 * (Q z 0) ^ 2`. -/
theorem secondDeriv_canonicalAxialToyLoss100_orth_eq
    (Q : EuclideanSpace ℝ (Fin 100) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 100))
    (z : EuclideanSpace ℝ (Fin 100)) (k : Fin 99) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      canonicalAxialToyLoss100 Q (z + s • Q.symm (EuclideanSpace.single k.succ 1))) t) 0 =
      10 * (Q z 0) ^ 2 := by
  simp_rw [canonicalAxialToyLoss100_apply]
  exact secondDeriv_axialToyLoss_orth_eq 10 (1 / 10) Q z k

end HighDimAxialLandscape

end Papers.arxiv_2501_12243

end
