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

public import Papers.arxiv_2407_14993.OdeFlow
public import Papers.arxiv_2407_14993.Reduction

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Papers.arxiv_2407_14993.Kernels

/-!
# Deterministic Lower Bounds in the Snake Model

This module formalizes under standard Lean axioms the deterministic non-identifiability lower
bounds in the multi-trajectory snake model (`arXiv:2407.14993v1`, Section 4.3 and Appendix D.1):

1. **Detailed deterministic snake construction**: for `2 ≤ d`, `1 ≤ β`, positive smoothness bounds
   `L` and `Lβ`, and small tube radius `δ ∈ (0, δ₀]`, constructs a codimension-one initial grid
   `xInit` of cardinality `m = (1 + ⌈√d / (2 * δ)⌉₊) ^ (d - 1)` on `{0} × ℝ^{d - 1}` and smooth
   vector fields `f₀, f₁ ∈ odeSmoothClass d β L Lβ` (adding a `2r`-periodic lattice of disjoint
   radial bumps in coordinate `1` on top of constant drift `L 0 • basisVec 0`) whose trajectories
   from `xInit` agree identically for all `t ∈ ℝ`, cover `[0, 1]^d` within tube distance `δ`, and
   achieve `Lβ * δ ^ β` separation both at `x₀` and in `L^p([0, 1]^d)`.
2. **Consolidated deterministic snake lower bound**: deduces the single-constant formulation under
   `δ ∈ (0, C⁻¹]`, `0 < Tsum`, and `C * Tsum⁻¹ ≤ δ ^ (d - 1)` by extending the first trajectory's
   time horizon while preserving `tubeDist` via `trajectoryTube_mono_time`.

## Main declarations

* `snake_deterministic_details`: detailed lattice-bump non-identifiability theorem in pointwise
  norm and `euclideanLpLoss (unitCube d) p` on `snakeParamClass`.
* `snake_deterministic`: single-constant deterministic minimax-separation lower bound in the snake
  model.

## Source correspondence

* Theorem D.1 (`\label{thm:snake:deterministic:details}`, `sec_app_snake.tex`, lines 6–33) —
  `snake_deterministic_details`.
* Theorem 4.9 (`\label{thm:snake:deterministic}`, `sec_snake.tex`, lines 233–251) —
  `snake_deterministic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Disjoint bump lattice and `odeSmoothClass` membership -/

private lemma norm_iteratedFDeriv_le_of_mem_holderSeminormClass_natCast {d k : ℕ} {M : ℝ}
    (hM : 0 ≤ M) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : φ ∈ holderSeminormClass d (k : ℝ) M) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k φ x‖ ≤ M := by
  rcases k with _ | m
  · rw [Nat.cast_zero, mem_holderSeminormClass_zero_iff] at hφ
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hφ x
  · rw [mem_holderSeminormClass_natCast_iff] at hφ
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hφ
    let K : ℝ≥0 := ⟨M, hM⟩
    have hlip : LipschitzWith K (iteratedFDeriv ℝ m φ) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hφ.2 u v
    rw [← norm_fderiv_iteratedFDeriv]; exact norm_fderiv_le_of_lipschitz ℝ hlip

private def snakeRmax {β : ℝ} (L : Fin (strictFloorNat β + 1) → ℝ) (Lβ : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin (strictFloorNat β + 1) ↦
    (L k / ((Lβ / 2) * (3 : ℝ) ^ (strictFloorNat β + 1))) ^ (1 / (β - (k.1 : ℝ)))

private def snakeBumpCenter {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (k : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  z + WithLp.toLp 2 fun i : Fin d ↦ 2 * r * (k i : ℝ)

private lemma snakeBumpCenter_ofLp {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (k : Fin d → ℤ) (i : Fin d) :
    (snakeBumpCenter z r k).ofLp i = z.ofLp i + 2 * r * (k i : ℝ) := by
  simp [snakeBumpCenter]

private lemma dist_snakeBumpCenter_ge {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) {k₁ k₂ : Fin d → ℤ} (hne : k₁ ≠ k₂) :
    2 * r ≤ dist (snakeBumpCenter z r k₁) (snakeBumpCenter z r k₂) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, k₁ i ≠ k₂ i := Function.ne_iff.mp hne
  have h1 : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  have hcoord : 2 * r ≤ |coordProj i (snakeBumpCenter z r k₁ - snakeBumpCenter z r k₂)| := by
    have hdiff : coordProj i (snakeBumpCenter z r k₁ - snakeBumpCenter z r k₂) =
        2 * r * ((k₁ i : ℝ) - (k₂ i : ℝ)) := by
      simp [coordProj_apply, snakeBumpCenter_ofLp]; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
    exact le_mul_of_one_le_right (by positivity) h1
  rw [dist_eq_norm]; exact hcoord.trans (abs_coordProj_le i _)

private lemma support_scaledBump_subset_ball {d : ℕ} {β c r : ℝ} (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin d)) :
    Function.support (fun x ↦ c * bumpProto d β (r⁻¹ • (x - w))) ⊆ Metric.ball w r := by
  intro x hx
  have hne : bumpProto d β (r⁻¹ • (x - w)) ≠ 0 :=
    right_ne_zero_of_mul (Function.mem_support.mp hx)
  have hmem : r⁻¹ • (x - w) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rwa [← support_bumpProto d β, Function.mem_support]
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)] at hmem
  rw [Metric.mem_ball, dist_eq_norm]; simpa using (inv_mul_lt_iff₀ hr).mp hmem

private lemma locallyFinite_snakeBump_support {d : ℕ} {β c r : ℝ} (hr : 0 < r)
    (z x : EuclideanSpace ℝ (Fin d)) :
    ∃ U ∈ 𝓝 x, {k : Fin d → ℤ |
      (U ∩ Function.support (fun y ↦ c * bumpProto d β (r⁻¹ • (y - snakeBumpCenter z r k)))
        ).Nonempty}.Finite := by
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  let B : Fin d → Finset ℤ := fun i ↦
    Finset.Icc (⌊(x.ofLp i - z.ofLp i) / (2 * r)⌋ - 1) (⌈(x.ofLp i - z.ofLp i) / (2 * r)⌉ + 1)
  refine (Fintype.piFinset B).finite_toSet.subset fun k ⟨y, hyU, hyS⟩ ↦ ?_
  have hyB := support_scaledBump_subset_ball hr (snakeBumpCenter z r k) hyS
  have hdist : ‖x - snakeBumpCenter z r k‖ < 2 * r := by
    rw [← dist_eq_norm]
    calc dist x (snakeBumpCenter z r k)
        ≤ dist x y + dist y (snakeBumpCenter z r k) := dist_triangle _ _ _
      _ < r + r := add_lt_add (by simpa [Metric.mem_ball, dist_comm] using hyU) hyB
      _ = 2 * r := by ring
  rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i
  have hcoord : |(x.ofLp i - z.ofLp i) - 2 * r * (k i : ℝ)| < 2 * r := by
    have h1 := (abs_coordProj_le i (x - snakeBumpCenter z r k)).trans_lt hdist
    rwa [coordProj_apply, PiLp.sub_apply, snakeBumpCenter_ofLp, sub_add_eq_sub_sub] at h1
  have hdiv : |(x.ofLp i - z.ofLp i) / (2 * r) - (k i : ℝ)| < 1 := by
    have h2r : (0 : ℝ) < 2 * r := by positivity
    have hmul : 2 * r * |(x.ofLp i - z.ofLp i) / (2 * r) - (k i : ℝ)| < 2 * r * 1 := by
      calc 2 * r * |(x.ofLp i - z.ofLp i) / (2 * r) - (k i : ℝ)|
          = |(2 * r) * ((x.ofLp i - z.ofLp i) / (2 * r) - (k i : ℝ))| := by
            rw [abs_mul, abs_of_pos h2r]
        _ = |(x.ofLp i - z.ofLp i) - 2 * r * (k i : ℝ)| := by congr 1; field_simp [h2r.ne']
        _ < 2 * r * 1 := by linarith
    exact lt_of_mul_lt_mul_left hmul h2r.le
  rw [Finset.mem_Icc]
  have hlo : (⌊(x.ofLp i - z.ofLp i) / (2 * r)⌋ - 1 : ℤ) ≤ k i := by
    have hlt : ((⌊(x.ofLp i - z.ofLp i) / (2 * r)⌋ - 1 : ℤ) : ℝ) < (k i : ℝ) := by
      push_cast; linarith [(abs_lt.mp hdiv).2, Int.floor_le ((x.ofLp i - z.ofLp i) / (2 * r))]
    exact (Int.cast_lt.mp hlt).le
  have hhi : k i ≤ ⌈(x.ofLp i - z.ofLp i) / (2 * r)⌉ + 1 := by
    have hlt : (k i : ℝ) < ((⌈(x.ofLp i - z.ofLp i) / (2 * r)⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [(abs_lt.mp hdiv).1, Int.le_ceil ((x.ofLp i - z.ofLp i) / (2 * r))]
    exact (Int.cast_lt.mp hlt).le
  exact ⟨hlo, hhi⟩

private lemma snakePerturbedField_mem_odeSmoothClass {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ r : ℝ} (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ)
    (hr_pos : 0 < r) (hr_le : r ≤ snakeRmax L Lβ) (z : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ L 0 • basisVec ⟨0, by omega⟩ +
      (∑' k : Fin d → ℤ, (Lβ / 2) * r ^ β *
        bumpProto d β (r⁻¹ • (x - snakeBumpCenter z r k))) • basisVec ⟨1, hd⟩) ∈
      odeSmoothClass d β L Lβ := by
  have hd0 : 0 < d := by omega
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ (hL k).le
  let Mval : ℝ := (3 : ℝ) ^ (strictFloorNat β + 1)
  have hMval_pos : 0 < Mval := by positivity
  have hM_bound := norm_iteratedFDeriv_le_three_pow_of_support_ball hd0 hβ_pos
    (bumpProto_mem_holderSeminormClass d β) ((contDiff_bumpProto d β).of_le (by simp))
    (by rw [support_bumpProto])
  have hr_cond : ∀ m : Fin (strictFloorNat β + 1),
      (Lβ / 2) * r ^ (β - (m.1 : ℝ)) * Mval ≤ L m := fun m ↦ by
    have hm_lt : (m.1 : ℝ) < β := lt_of_le_of_lt
      (by exact_mod_cast Nat.lt_succ_iff.mp m.2) (strictFloorNat_lt_self hβ_pos)
    have hsub_pos : 0 < β - (m.1 : ℝ) := sub_pos.mpr hm_lt
    have hm_le : r ≤ (L m / ((Lβ / 2) * Mval)) ^ (1 / (β - (m.1 : ℝ))) :=
      hr_le.trans (Finset.inf'_le _ (Finset.mem_univ m))
    have hpow := Real.rpow_le_rpow hr_pos.le hm_le hsub_pos.le
    rw [← Real.rpow_mul (div_nonneg (hL_nn m) (mul_pos (half_pos hLβ) hMval_pos).le),
      one_div_mul_cancel hsub_pos.ne', Real.rpow_one,
      le_div_iff₀ (mul_pos (half_pos hLβ) hMval_pos)] at hpow
    linarith
  let g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k x ↦ (Lβ / 2) * r ^ β * bumpProto d β (r⁻¹ • (x - snakeBumpCenter z r k))
  have hg_class : ∀ k, g k ∈ holderClassScalar d β L (Lβ / 2) := fun k ↦ by
    have heq_g : g k = scaledShift β (Lβ / 2) r 0 (snakeBumpCenter z r k) (bumpProto d β) := by
      ext x; simp [g, scaledShift_apply]
    rw [heq_g]
    exact scaledShift_mem_holderClassScalar hβ_pos (bumpProto_mem_holderSeminormClass d β)
      (isTimesDifferentiable_of_contDiff_top (contDiff_bumpProto d β) _) (half_pos hLβ) hr_pos
      (M := fun _ ↦ Mval)
      (fun x ↦ by
        have h0 := hM_bound 0 (Nat.zero_le _) x
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0)
      (fun m _ x ↦ hM_bound m.1 (Nat.lt_succ_iff.mp m.2) x)
      (by simpa using hr_cond 0) (fun m _ ↦ hr_cond m) le_rfl
  have htsum_mem : (fun x ↦ ∑' k : Fin d → ℤ, g k x) ∈ holderClassScalar d β L Lβ := by
    have hadd := add_tsum_mem_holderClassScalar_of_disjoint_balls hd0 hβ_pos
      (z := snakeBumpCenter z r) (r := r) (g := g) (L_pert := fun m ↦ 2 * L m) (Lβ_pert := Lβ)
      (c := 0) (L := L) (Lβ := Lβ) (fun k₁ k₂ hne ↦ dist_snakeBumpCenter_ge z hr_pos hne)
      (fun k ↦ support_scaledBump_subset_ball hr_pos _)
      (fun k ↦ contDiff_const.mul ((contDiff_bumpProto d β).comp
        ((contDiff_id.sub contDiff_const).const_smul r⁻¹)))
      (locallyFinite_snakeBump_support hr_pos z) hLβ.le
      (fun k ↦ (mem_holderClassScalar_iff.mp (hg_class k)).1)
      (fun m k x ↦ by
        have hm := norm_iteratedFDeriv_le_of_mem_holderSeminormClass_natCast (hL_nn m)
          ((mem_holderClassScalar_iff.mp (hg_class k)).2 m) x
        linarith)
      (by rw [abs_zero, zero_add]; linarith) (fun m _ ↦ by linarith) le_rfl
      (fun m ↦ mul_nonneg zero_le_two (hL_nn m))
    simpa using hadd
  rw [mem_odeSmoothClass_iff]; intro j
  by_cases hj0 : j = ⟨0, hd0⟩
  · subst hj0
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (L 0 • basisVec ⟨0, hd0⟩ +
        (∑' k : Fin d → ℤ, g k x) • basisVec ⟨1, hd⟩).ofLp ⟨0, hd0⟩) = fun _ ↦ L 0 := by
      ext x; simp [basisVec_ofLp]
    rw [heq]; exact const_mem_holderClassScalar hβ_pos (by simp [abs_of_pos (hL 0)]) hL_nn hLβ.le
  · by_cases hj1 : j = ⟨1, hd⟩
    · subst hj1
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (L 0 • basisVec ⟨0, hd0⟩ +
          (∑' k : Fin d → ℤ, g k x) • basisVec ⟨1, hd⟩).ofLp ⟨1, hd⟩) =
          fun x ↦ ∑' k : Fin d → ℤ, g k x := by
        ext x; simp [basisVec_ofLp]
      rwa [heq]
    · have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (L 0 • basisVec ⟨0, hd0⟩ +
          (∑' k : Fin d → ℤ, g k x) • basisVec ⟨1, hd⟩).ofLp j) = fun _ ↦ 0 := by
        ext x; simp [basisVec_ofLp, hj0, hj1]
      rw [heq]; exact const_mem_holderClassScalar hβ_pos (by simp [hL_nn 0]) hL_nn hLβ.le

/-! ### 2. Codimension-one initial grid, tube covering, and trajectory avoidance -/

private def snakeGridPoint {d m₀ : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (idx : Fin (d - 1) → Fin (1 + m₀)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun l : Fin d ↦
    if hl : l.1 = 0 then 0
    else 2 * r * (Int.fract (z.ofLp l / (2 * r)) - 1 / 2 + ((idx ⟨l.1 - 1, by omega⟩).1 : ℝ))

private lemma deleteCoordProj_snakeGridPoint_ofLp {d m₀ : ℕ} (hd : 0 < d)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (idx : Fin (d - 1) → Fin (1 + m₀))
    (i : Fin (d - 1)) :
    (deleteCoordProj ⟨0, hd⟩ (snakeGridPoint z r idx)).ofLp i =
      2 * r * (Int.fract (z.ofLp ⟨i.1 + 1, by omega⟩ / (2 * r)) - 1 / 2 + ((idx i).1 : ℝ)) := by
  have h1 : (deleteCoordProj ⟨0, hd⟩ (snakeGridPoint z r idx)).ofLp i =
      (snakeGridPoint z r idx).ofLp ⟨i.1 + 1, by omega⟩ := by
    rw [deleteCoordProj_ofLp]
    exact congrArg (snakeGridPoint z r idx).ofLp (Fin.ext (by simp [Fin.succAbove]))
  rw [h1]
  simp [snakeGridPoint]

private lemma exists_grid_index_abs_sub_le {m₀ : ℕ} {r u θ : ℝ} (hr : 0 < r)
    (hm₀ : (2 * r)⁻¹ ≤ (m₀ : ℝ)) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ n : Fin (1 + m₀), |u - 2 * r * (θ - 1 / 2 + (n.1 : ℝ))| ≤ r := by
  have h2r : 0 < 2 * r := by positivity
  let w : ℝ := u / (2 * r) - θ
  let q : ℤ := ⌈w⌉
  have hq0 : 0 ≤ q := by
    have hgt : (-1 : ℝ) < w := by
      have hu_nn : 0 ≤ u / (2 * r) := div_nonneg hu.1 h2r.le
      dsimp [w]; linarith
    have hlt : (-1 : ℤ) < q := Int.lt_ceil.mpr (by simpa using hgt)
    omega
  have hq_le : q ≤ (m₀ : ℤ) := by
    refine Int.ceil_le.mpr ?_
    have hu_le : u / (2 * r) ≤ (2 * r)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr h2r.le) hu.2
    push_cast; dsimp [w]; linarith
  refine ⟨⟨q.toNat, by omega⟩, ?_⟩
  have hq_cast : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq0
  rw [hq_cast]
  have hw_le : w ≤ (q : ℝ) := Int.le_ceil w
  have hq_lt : (q : ℝ) < w + 1 := Int.ceil_lt_add_one w
  have habs_half : |w + 1 / 2 - (q : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : u - 2 * r * (θ - 1 / 2 + (q : ℝ)) = 2 * r * (w + 1 / 2 - (q : ℝ)) := by
    dsimp [w]; field_simp [h2r.ne']; ring
  rw [heq, abs_mul, abs_of_pos h2r]
  nlinarith

private lemma oneSidedHausdorffDist_snakeGrid_le {d m m₀ : ℕ} (hd : 2 ≤ d)
    (e : Fin m ≃ (Fin (d - 1) → Fin (1 + m₀))) {δ : ℝ} (hδ : 0 < δ)
    (hm₀ : (2 * (δ / Real.sqrt d))⁻¹ ≤ (m₀ : ℝ)) (z : EuclideanSpace ℝ (Fin d)) :
    let r : ℝ := δ / Real.sqrt d
    oneSidedHausdorffDist (unitCube (d - 1))
      (Set.range fun j : Fin m ↦ deleteCoordProj ⟨0, by omega⟩ (snakeGridPoint z r (e j))) ≤
      ENNReal.ofReal δ := by
  intro r
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hr_pos : 0 < r := div_pos hδ hsqrt_pos
  refine oneSidedHausdorffDist_le_of_forall fun a ha ↦ ?_
  have hcoord : ∀ i : Fin (d - 1), ∃ n : Fin (1 + m₀),
      |a.ofLp i - 2 * r * (Int.fract (z.ofLp ⟨i.1 + 1, by omega⟩ / (2 * r)) - 1 / 2 +
        (n.1 : ℝ))| ≤ r := fun i ↦
    exists_grid_index_abs_sub_le hr_pos hm₀ (mem_unitCube_iff.mp ha i)
      (Int.fract_nonneg _) (Int.fract_lt_one _)
  choose idx hidx using hcoord
  let j : Fin m := e.symm idx
  refine ⟨deleteCoordProj ⟨0, by omega⟩ (snakeGridPoint z r (e j)), ⟨j, rfl⟩, ?_⟩
  rw [edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [EuclideanSpace.norm_eq]
  have hsum_le : ∑ i : Fin (d - 1),
      ‖(a - deleteCoordProj ⟨0, by omega⟩ (snakeGridPoint z r (e j))).ofLp i‖ ^ 2 ≤ δ ^ 2 := by
    calc ∑ i : Fin (d - 1),
          ‖(a - deleteCoordProj ⟨0, by omega⟩ (snakeGridPoint z r (e j))).ofLp i‖ ^ 2
        ≤ ∑ _ : Fin (d - 1), r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, deleteCoordProj_snakeGridPoint_ofLp (by omega) z r (e j) i,
            e.apply_symm_apply, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos hr_pos]
          exact hidx i
      _ = ((d - 1 : ℕ) : ℝ) * r ^ 2 := by simp
      _ ≤ (d : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le d 1) (sq_nonneg r)
      _ = δ ^ 2 := by
          dsimp [r]; rw [div_pow, Real.sq_sqrt hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq hδ.le)

private lemma notMem_ball_snakeBumpCenter_of_grid {d m₀ : ℕ} (hd : 2 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (idx : Fin (d - 1) → Fin (1 + m₀)) (v : ℝ) (k : Fin d → ℤ) :
    snakeGridPoint z r idx + v • basisVec ⟨0, by omega⟩ ∉
      Metric.ball (snakeBumpCenter z r k) r := by
  rw [Metric.mem_ball, dist_eq_norm, not_lt]
  let i₁ : Fin d := ⟨1, hd⟩
  let fz : ℤ := ⌊z.ofLp i₁ / (2 * r)⌋
  let θ : ℝ := Int.fract (z.ofLp i₁ / (2 * r))
  let N : ℤ := ((idx ⟨0, by omega⟩).1 : ℤ) - fz - k i₁
  have hhalf : (1 / 2 : ℝ) ≤ |(N : ℝ) - 1 / 2| := by
    rcases le_or_gt N 0 with hN | hN
    · have hNr : (N : ℝ) ≤ 0 := by exact_mod_cast hN
      rw [abs_of_neg (by linarith)]; linarith
    · have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [abs_of_pos (by linarith)]; linarith
  have hz_decomp : z.ofLp i₁ = 2 * r * ((fz : ℝ) + θ) := by
    dsimp only [fz, θ]
    rw [Int.floor_add_fract, mul_div_cancel₀ _ (by positivity : (2 * r) ≠ 0)]
  have hcoord_eq : coordProj i₁
      ((snakeGridPoint z r idx + v • basisVec ⟨0, by omega⟩) - snakeBumpCenter z r k) =
      2 * r * ((N : ℝ) - 1 / 2) := by
    have hgrid : (snakeGridPoint z r idx).ofLp i₁ =
        2 * r * (θ - 1 / 2 + ((idx ⟨0, by omega⟩).1 : ℝ)) := by simp [snakeGridPoint, i₁, θ]
    have hbasis : (basisVec (⟨0, by omega⟩ : Fin d)).ofLp i₁ = 0 := by simp [basisVec_ofLp, i₁]
    rw [coordProj_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hgrid, hbasis, mul_zero, add_zero, snakeBumpCenter_ofLp, hz_decomp]
    dsimp only [N]; push_cast; ring
  have hcoord_ge : r ≤
      |coordProj i₁ ((snakeGridPoint z r idx + v • basisVec ⟨0, by omega⟩) -
        snakeBumpCenter z r k)| := by
    rw [hcoord_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]; nlinarith
  exact hcoord_ge.trans (abs_coordProj_le i₁ _)

/-! ### 3. Inner cube packing and `L^p([0, 1]^d)` multi-bump lower bound -/

private lemma bumpKernel_one_half_pos (d : ℕ) (β : ℝ) : 0 < bumpKernel d β (1 / 2) :=
  lt_of_le_of_ne ((isNonnegKernel_bumpKernel d β).nonneg (1 / 2))
    (Function.mem_support.mp (by rw [support_bumpKernel]; norm_num)).symm

private lemma card_Icc_ge_inv_eight_r {r zc : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    (1 / (8 * r) : ℝ) ≤
      ((Finset.Icc ⌈(r - zc) / (2 * r)⌉ ⌊(1 - r - zc) / (2 * r)⌋).card : ℝ) := by
  rcases hr with ⟨hr_pos, hr_four⟩
  let A : ℝ := (r - zc) / (2 * r)
  let B : ℝ := (1 - r - zc) / (2 * r)
  have h1_le_4r : (1 : ℝ) ≤ 1 / (4 * r) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hBA : 1 / (4 * r) ≤ B - A := by
    have hdiff : B - A = (1 - 2 * r) / (2 * r) := by dsimp [A, B]; ring
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hceil_lt : (⌈A⌉ : ℝ) < A + 1 := Int.ceil_lt_add_one A
  have hfloor_gt : B - 1 < (⌊B⌋ : ℝ) := by linarith [Int.lt_floor_add_one B]
  have hpos_real : (0 : ℝ) < (⌊B⌋ : ℝ) + 1 - (⌈A⌉ : ℝ) := by linarith
  have hle_int : ⌈A⌉ ≤ ⌊B⌋ := by
    have hlt_int : (0 : ℤ) < ⌊B⌋ + 1 - ⌈A⌉ :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    omega
  have hcard_int : ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℤ) = ⌊B⌋ + 1 - ⌈A⌉ :=
    Int.card_Icc_of_le ⌈A⌉ ⌊B⌋ (by omega)
  have hcard_real : ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℝ) = (⌊B⌋ : ℝ) + 1 - (⌈A⌉ : ℝ) := by
    exact_mod_cast hcard_int
  have hcard_ge_one : (1 : ℝ) ≤ ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨⌈A⌉, Finset.mem_Icc.mpr ⟨le_rfl, hle_int⟩⟩
  have hcard_ge_sub : 1 / (4 * r) - 1 ≤ ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℝ) := by linarith
  have hdiv : (1 / (4 * r)) / 2 = 1 / (8 * r) := by ring
  dsimp only [A, B] at hcard_ge_one hcard_ge_sub
  linarith

private def snakeSubCube {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.pi Set.univ fun i : Fin d ↦ Set.Icc (w.ofLp i) (w.ofLp i + s)

private lemma measurableSet_snakeSubCube {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    MeasurableSet (snakeSubCube w s) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage (PiLp.continuous_ofLp 2 _).measurable

private lemma volume_snakeSubCube {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    volume (snakeSubCube w s) = ENNReal.ofReal (s ^ d) := by
  dsimp only [snakeSubCube]
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_pow hs]

private lemma snakeSubCube_subset_ball_half {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    snakeSubCube w (r / (2 * Real.sqrt d)) ⊆ Metric.ball w r ∧
      ∀ x ∈ snakeSubCube w (r / (2 * Real.sqrt d)), ‖r⁻¹ • (x - w)‖ ≤ 1 / 2 := by
  let s : ℝ := r / (2 * Real.sqrt d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hs_pos : 0 < s := by positivity
  have hnorm : ∀ x ∈ snakeSubCube w s, ‖x - w‖ ≤ r / 2 := fun x hx ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖(x - w).ofLp i‖ ^ 2 ≤ (r / 2) ^ 2 := by
      calc ∑ i : Fin d, ‖(x - w).ofLp i‖ ^ 2
          ≤ ∑ _ : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rcases hx i trivial with ⟨hlo, hhi⟩
            rw [PiLp.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            nlinarith
        _ = (d : ℝ) * s ^ 2 := by simp
        _ = (r / 2) ^ 2 := by
            dsimp [s]; rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]; linarith [hnorm x hx]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left (hnorm x hx) (inv_pos.mpr hr).le).trans_eq
      (by field_simp [hr.ne'])

private lemma snake_lp_lower_bound {d : ℕ} (hd : 2 ≤ d) {β Lβ r p : ℝ}
    (hLβ : 0 < Lβ) (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hp : 1 ≤ p)
    (z : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : Continuous (fun x ↦ f₀ x - f₁ x))
    (hdiff_on_ball : ∀ (k : Fin d → ℤ) {x : EuclideanSpace ℝ (Fin d)},
      x ∈ Metric.ball (snakeBumpCenter z r k) r →
      ‖f₀ x - f₁ x‖ = (Lβ / 2) * r ^ β * bumpProto d β (r⁻¹ • (x - snakeBumpCenter z r k))) :
    ENNReal.ofReal
        ((bumpKernel d β (1 / 2) / 2) * ((16 * Real.sqrt d)⁻¹ ^ d) ^ (1 / p) * Lβ * r ^ β) ≤
      euclideanLpLoss (unitCube d) p f₀ f₁ := by
  have hd0 : 0 < d := by omega
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases hr with ⟨hr_pos, hr_four⟩
  let s : ℝ := r / (2 * Real.sqrt d)
  have hs_pos : 0 < s := by positivity
  let bhalf : ℝ := bumpKernel d β (1 / 2)
  have hbhalf_pos : 0 < bhalf := bumpKernel_one_half_pos d β
  let v : ℝ := (bhalf / 2) * Lβ * r ^ β
  have hv_pos : 0 < v := by positivity
  let I : Fin d → Finset ℤ := fun i ↦
    Finset.Icc ⌈(r - z.ofLp i) / (2 * r)⌉ ⌊(1 - r - z.ofLp i) / (2 * r)⌋
  let S_pack : Finset (Fin d → ℤ) := Fintype.piFinset I
  have hball_cube : ∀ k ∈ S_pack, Metric.ball (snakeBumpCenter z r k) r ⊆ unitCube d := by
    intro k hk x hx
    rw [Fintype.mem_piFinset] at hk
    rw [mem_unitCube_iff]; intro i
    rcases Finset.mem_Icc.mp (hk i) with ⟨hlo, hhi⟩
    have hc_lo : r ≤ (snakeBumpCenter z r k).ofLp i := by
      have h1 : (r - z.ofLp i) / (2 * r) ≤ (k i : ℝ) :=
        (Int.le_ceil _).trans (by exact_mod_cast hlo)
      have h2 := (div_le_iff₀ (by positivity : 0 < 2 * r)).mp h1
      rw [snakeBumpCenter_ofLp]; linarith
    have hc_hi : (snakeBumpCenter z r k).ofLp i ≤ 1 - r := by
      have h1 : (k i : ℝ) ≤ (1 - r - z.ofLp i) / (2 * r) :=
        (by exact_mod_cast hhi : (k i : ℝ) ≤ _).trans (Int.floor_le _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp h1
      rw [snakeBumpCenter_ofLp]; linarith
    have hdist : |x.ofLp i - (snakeBumpCenter z r k).ofLp i| < r := by
      rw [← PiLp.sub_apply, ← coordProj_apply]
      exact (abs_coordProj_le i (x - snakeBumpCenter z r k)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    exact ⟨by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2]⟩
  have hsub_ball : ∀ k, snakeSubCube (snakeBumpCenter z r k) s ⊆
      Metric.ball (snakeBumpCenter z r k) r :=
    fun k ↦ (snakeSubCube_subset_ball_half hd0 _ hr_pos).1
  have hdisj_sub : (S_pack : Set (Fin d → ℤ)).PairwiseDisjoint
      (fun k ↦ snakeSubCube (snakeBumpCenter z r k) s) := fun k₁ _ k₂ _ hne ↦
    Disjoint.mono (hsub_ball k₁) (hsub_ball k₂) (Metric.ball_disjoint_ball
      (by linarith [dist_snakeBumpCenter_ge z hr_pos hne]))
  have hon_sub : ∀ k ∈ S_pack, ∀ x ∈ snakeSubCube (snakeBumpCenter z r k) s,
      ENNReal.ofReal (v ^ p) ≤ ‖f₀ x - f₁ x‖ₑ ^ p := fun k _ x hx ↦ by
    have hnorm_ge : v ≤ ‖f₀ x - f₁ x‖ := by
      rw [hdiff_on_ball k (hsub_ball k hx), bumpProto_def]
      have hmono := (isMonotoneKernel_bumpKernel d β).mono (norm_nonneg _)
        ((snakeSubCube_subset_ball_half hd0 _ hr_pos).2 x hx)
      dsimp only [v, bhalf]
      exact (by ring : bumpKernel d β (1 / 2) / 2 * Lβ * r ^ β =
        (Lβ / 2 * r ^ β) * bumpKernel d β (1 / 2)).trans_le
        (mul_le_mul_of_nonneg_left hmono (by positivity))
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hv_pos.le hnorm_ge hp_pos.le)
  have hcard_ge : (1 / (8 * r)) ^ d ≤ (S_pack.card : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc (1 / (8 * r)) ^ d = ∏ _ : Fin d, (1 / (8 * r)) := by simp
      _ ≤ ∏ i : Fin d, ((I i).card : ℝ) := by
          gcongr with i; exact card_Icc_ge_inv_eight_r ⟨hr_pos, hr_four⟩
  have hpack_prod : (16 * Real.sqrt d)⁻¹ ^ d ≤ (S_pack.card : ℝ) * s ^ d := by
    calc (16 * Real.sqrt d)⁻¹ ^ d
        = (1 / (8 * r)) ^ d * s ^ d := by
          rw [← mul_pow]; congr 1; dsimp [s]
          field_simp [hr_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < d)).ne']
          ring
      _ ≤ (S_pack.card : ℝ) * s ^ d := mul_le_mul_of_nonneg_right hcard_ge (by positivity)
  rw [euclideanLpLoss_def, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top hf_cont.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le,
    eLpNorm'_eq_lintegral_eNorm]
  let target : ℝ := (bhalf / 2) * ((16 * Real.sqrt d)⁻¹ ^ d) ^ (1 / p) * Lβ * r ^ β
  have htarget_nn : 0 ≤ target := by positivity
  have hlint : ENNReal.ofReal (target ^ p) ≤
      ∫⁻ x in unitCube d, ‖f₀ x - f₁ x‖ₑ ^ p ∂volume := by
    refine le_trans ?_ (lintegral_mono_set
      (Set.iUnion₂_subset fun k hk ↦ (hsub_ball k).trans (hball_cube k hk)))
    rw [lintegral_biUnion_finset hdisj_sub (fun k _ ↦ measurableSet_snakeSubCube _ s)]
    have heach : ∀ k ∈ S_pack, ENNReal.ofReal (v ^ p * s ^ d) ≤
        ∫⁻ x in snakeSubCube (snakeBumpCenter z r k) s, ‖f₀ x - f₁ x‖ₑ ^ p ∂volume :=
      fun k hk ↦ by
        calc ENNReal.ofReal (v ^ p * s ^ d)
            = ENNReal.ofReal (v ^ p) * volume (snakeSubCube (snakeBumpCenter z r k) s) := by
              rw [volume_snakeSubCube _ hs_pos.le, ENNReal.ofReal_mul (by positivity)]
          _ = ∫⁻ _ in snakeSubCube (snakeBumpCenter z r k) s,
                ENNReal.ofReal (v ^ p) ∂volume := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in snakeSubCube (snakeBumpCenter z r k) s, ‖f₀ x - f₁ x‖ₑ ^ p ∂volume :=
              setLIntegral_mono' (measurableSet_snakeSubCube _ s) (hon_sub k hk)
    refine le_trans ?_ (Finset.sum_le_sum heach)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htp : target ^ p = ((16 * Real.sqrt d)⁻¹ ^ d) * v ^ p := by
      have ht_eq : target = ((16 * Real.sqrt d)⁻¹ ^ d) ^ (1 / p) * v := by dsimp [target, v]; ring
      rw [ht_eq, Real.mul_rpow (by positivity) hv_pos.le, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [htp, show (S_pack.card : ℝ) * (v ^ p * s ^ d) =
      ((S_pack.card : ℝ) * s ^ d) * v ^ p by ring]
    exact mul_le_mul_of_nonneg_right hpack_prod (by positivity)
  have hrpow := ENNReal.rpow_le_rpow hlint (by positivity : 0 ≤ 1 / p)
  rwa [← ENNReal.ofReal_rpow_of_nonneg htarget_nn hp_pos.le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow

/-! ### 4. Detailed and consolidated deterministic snake lower bounds -/

/-- Detailed deterministic lower bound in the snake model: for `2 ≤ d` and `1 ≤ β`, there exist
`c₁ > 0` depending only on `d, β` and `c₂ : ℝ → ℝ` with `c₂ p > 0` for `1 ≤ p` depending only on
`d, β, p` such that for any positive smoothness bounds `L` and `Lβ`, there exists `δ₀ > 0`
depending only on `d, β, L, Lβ` ensuring that for every `δ ∈ (0, δ₀]` and `x₀ ∈ ℝ^d`, with
`m = (1 + ⌈√d / (2 * δ)⌉₊) ^ (d - 1)`, `T_j = (L 0)⁻¹`, and `Tsum = m / L 0`, some initial grid
`xInit` and `f₀, f₁ ∈ odeSmoothClass d β L Lβ` belong to `snakeParamClass d β L Lβ δ Tsum`, induce
identical trajectories from `xInit` for all `t ∈ ℝ`, and achieve `Lβ * δ ^ β` separation at `x₀`
and in `L^p([0, 1]^d)`. -/
private lemma snakeRmax_pos {β : ℝ} {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ}
    (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ) : 0 < snakeRmax L Lβ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
    Real.rpow_pos_of_pos (div_pos (hL k) (by positivity)) _

private lemma one_le_snakeRmax_of_le {β : ℝ} (hβ : 0 < β) {L : Fin (strictFloorNat β + 1) → ℝ}
    {Lβ : ℝ} (hLβ : 0 < Lβ) (hL_ge : ∀ k, (3 : ℝ) ^ (strictFloorNat β + 1) * Lβ ≤ L k) :
    1 ≤ snakeRmax L Lβ := by
  rw [snakeRmax, Finset.le_inf'_iff]; intro k _
  have hden : 0 < (Lβ / 2) * (3 : ℝ) ^ (strictFloorNat β + 1) := by positivity
  have hk_lt : (k.1 : ℝ) < β :=
    lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (strictFloorNat_lt_self hβ)
  exact Real.one_le_rpow ((one_le_div hden).mpr
    (by linarith [hL_ge k, pow_pos (by norm_num : (0 : ℝ) < 3) (strictFloorNat β + 1)]))
    (one_div_nonneg.mpr (sub_pos.mpr hk_lt).le)

private lemma snake_deterministic_details_core {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (Real.sqrt d * min (1 / 4) (snakeRmax L Lβ)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (xInit : Fin ((1 + ⌈Real.sqrt d / (2 * δ)⌉₊) ^ (d - 1)) → EuclideanSpace ℝ (Fin d)),
      ∃ f₀ ∈ odeSmoothClass d β L Lβ, ∃ f₁ ∈ odeSmoothClass d β L Lβ,
        (⟨(1 + ⌈Real.sqrt d / (2 * δ)⌉₊) ^ (d - 1), f₀, xInit, fun _ ↦ (L 0)⁻¹⟩ :
          TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ
            ((((1 + ⌈Real.sqrt d / (2 * δ)⌉₊) ^ (d - 1) : ℕ) : ℝ) / L 0) ∧
        (⟨(1 + ⌈Real.sqrt d / (2 * δ)⌉₊) ^ (d - 1), f₁, xInit, fun _ ↦ (L 0)⁻¹⟩ :
          TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ
            ((((1 + ⌈Real.sqrt d / (2 * δ)⌉₊) ^ (d - 1) : ℕ) : ℝ) / L 0) ∧
        (∀ j t, odeFlow f₀ (xInit j) t = odeFlow f₁ (xInit j) t) ∧
        (bumpProto d β 0 / (2 * (Real.sqrt d) ^ β)) * Lβ * δ ^ β ≤ ‖f₀ x₀ - f₁ x₀‖ ∧
        ∀ {p : ℝ}, 1 ≤ p →
          ENNReal.ofReal (((bumpKernel d β (1 / 2) / (2 * (Real.sqrt d) ^ β)) *
            ((16 * Real.sqrt d)⁻¹ ^ d) ^ (1 / p)) * Lβ * δ ^ β) ≤
            euclideanLpLoss (unitCube d) p f₀ f₁ := by
  rcases hδ with ⟨hδ_pos, hδ_le⟩
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let rmax : ℝ := snakeRmax L Lβ
  let m₀ : ℕ := ⌈Real.sqrt d / (2 * δ)⌉₊
  let m : ℕ := (1 + m₀) ^ (d - 1)
  have hm_pos : 0 < m := pow_pos (Nat.add_pos_left zero_lt_one m₀) (d - 1)
  let T : Fin m → ℝ := fun _ ↦ (L 0)⁻¹
  let Tsum : ℝ := (m : ℝ) / L 0
  let r : ℝ := δ / Real.sqrt d
  have hr_pos : 0 < r := div_pos hδ_pos hsqrt_pos
  have hr_min : r ≤ min (1 / 4) rmax := by
    dsimp [r]; rw [div_le_iff₀ hsqrt_pos, mul_comm]; exact hδ_le
  have hr_four : r ≤ 1 / 4 := hr_min.trans (min_le_left _ _)
  have hr_rmax : r ≤ rmax := hr_min.trans (min_le_right _ _)
  have hcard_grid : Fintype.card (Fin (d - 1) → Fin (1 + m₀)) = m := by simp [m]
  let e : Fin m ≃ (Fin (d - 1) → Fin (1 + m₀)) := (Fintype.equivFinOfCardEq hcard_grid).symm
  let xInit : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ snakeGridPoint x₀ r (e j)
  let g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k x ↦ (Lβ / 2) * r ^ β * bumpProto d β (r⁻¹ • (x - snakeBumpCenter x₀ r k))
  let f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun _ ↦ L 0 • basisVec ⟨0, hd0⟩
  let f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ L 0 • basisVec ⟨0, hd0⟩ + (∑' k : Fin d → ℤ, g k x) • basisVec ⟨1, hd⟩
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ (hL k).le
  have hf₀_mem : f₀ ∈ odeSmoothClass d β L Lβ := by
    refine const_mem_odeSmoothClass hβ_pos (fun j ↦ ?_) hL_nn hLβ.le
    by_cases hj : j = ⟨0, hd0⟩
    · subst hj; simp [basisVec_ofLp, abs_of_pos (hL 0)]
    · simp [basisVec_ofLp, hj, hL_nn 0]
  have hf₁_mem : f₁ ∈ odeSmoothClass d β L Lβ :=
    snakePerturbedField_mem_odeSmoothClass hd hβ hL hLβ hr_pos hr_rmax x₀
  have hlin₀ : ∀ (j : Fin m) (t : ℝ),
      odeFlow f₀ (xInit j) t = xInit j + (L 0 * t) • basisVec ⟨0, hd0⟩ := fun j t ↦ by
    dsimp [f₀]; rw [odeFlow_const, mul_comm (L 0) t, mul_smul]
  have hlin₁ : ∀ (j : Fin m) (t : ℝ),
      odeFlow f₁ (xInit j) t = xInit j + (L 0 * t) • basisVec ⟨0, hd0⟩ := fun j t ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ xInit j + (L 0 * τ) • basisVec ⟨0, hd0⟩
    have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (f₁ (γ τ)) τ := fun τ ↦ by
      have hvec : HasDerivAt γ (L 0 • basisVec ⟨0, hd0⟩) τ := by
        simpa [γ] using (((hasDerivAt_id τ).const_mul (L 0)).smul_const
          (basisVec ⟨0, hd0⟩)).const_add (xInit j)
      have hgk0 : ∀ k : Fin d → ℤ, g k (γ τ) = 0 := fun k ↦ by
        by_contra hne
        exact notMem_ball_snakeBumpCenter_of_grid hd x₀ hr_pos (e j) (L 0 * τ) k
          (support_scaledBump_subset_ball hr_pos _ (Function.mem_support.mpr hne))
      rwa [show L 0 • basisVec ⟨0, hd0⟩ = f₁ (γ τ) by dsimp [f₁]; simp [hgk0]] at hvec
    have hu := eq_odeFlow_of_mem_odeSmoothClass hβ hL_nn hLβ.le hf₁_mem hγ_deriv
    rw [show γ 0 = xInit j by simp [γ]] at hu; exact congrFun hu.symm t
  have hm₀_ge : (2 * r)⁻¹ ≤ (m₀ : ℝ) := by
    have heq : (2 * r)⁻¹ = Real.sqrt d / (2 * δ) := by dsimp [r]; field_simp [hsqrt_pos.ne']
    rw [heq]; exact Nat.le_ceil _
  have hx0_zero : ∀ j : Fin m, (xInit j).ofLp ⟨0, hd0⟩ = 0 := fun j ↦ by
    simp [xInit, snakeGridPoint]
  have hT_pos : ∀ j : Fin m, 0 < T j := fun _ ↦ inv_pos.mpr (hL 0)
  have hT_sum : ∑ j : Fin m, T j = Tsum := by simp [T, Tsum, div_eq_mul_inv]
  have hhaus := oneSidedHausdorffDist_snakeGrid_le hd e hδ_pos hm₀_ge x₀
  have htube₀ : tubeDist (unitCube d) f₀ xInit T ≤ ENNReal.ofReal δ :=
    (tubeDist_le_oneSidedHausdorffDist_of_linear hd0 hm_pos (hL 0) hx0_zero
      (fun _ ↦ le_rfl) hlin₀).trans hhaus
  have htube₁ : tubeDist (unitCube d) f₁ xInit T ≤ ENNReal.ofReal δ :=
    (tubeDist_le_oneSidedHausdorffDist_of_linear hd0 hm_pos (hL 0) hx0_zero
      (fun _ ↦ le_rfl) hlin₁).trans hhaus
  have hon_ball_norm : ∀ (k : Fin d → ℤ) {x : EuclideanSpace ℝ (Fin d)},
      x ∈ Metric.ball (snakeBumpCenter x₀ r k) r → ‖f₀ x - f₁ x‖ = g k x := fun k {x} hx ↦ by
    have hsingle : (∑' k' : Fin d → ℤ, g k' x) = g k x := tsum_eq_single k fun k' hne ↦ by
      by_contra hgk'
      have hx' := support_scaledBump_subset_ball hr_pos _ (Function.mem_support.mpr hgk')
      exact Set.disjoint_left.mp (Metric.ball_disjoint_ball
        (by linarith [dist_snakeBumpCenter_ge x₀ hr_pos hne.symm])) hx hx'
    have hdiff : f₀ x - f₁ x = (-(g k x)) • basisVec ⟨1, hd⟩ := by
      dsimp [f₀, f₁]; rw [hsingle, sub_add_cancel_left, ← neg_smul]
    have hgk_nn : 0 ≤ g k x := by
      dsimp [g]; rw [bumpProto_def]
      exact mul_nonneg (by positivity) ((isNonnegKernel_bumpKernel d β).nonneg _)
    rw [hdiff, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hgk_nn]
  have hr_pow : r ^ β = δ ^ β / (Real.sqrt d) ^ β := by
    dsimp [r]; exact Real.div_rpow hδ_pos.le hsqrt_pos.le β
  refine ⟨xInit, f₀, hf₀_mem, f₁, hf₁_mem,
    mem_snakeParamClass_iff.mpr ⟨hm_pos, hf₀_mem, hT_pos, hT_sum, htube₀⟩,
    mem_snakeParamClass_iff.mpr ⟨hm_pos, hf₁_mem, hT_pos, hT_sum, htube₁⟩,
    fun j t ↦ (hlin₀ j t).trans (hlin₁ j t).symm, ?_, fun {p} hp ↦ ?_⟩
  · have hc0 : snakeBumpCenter x₀ r 0 = x₀ := by ext i; simp [snakeBumpCenter_ofLp]
    have hx₀_ball : x₀ ∈ Metric.ball (snakeBumpCenter x₀ r 0) r := by
      rw [hc0, Metric.mem_ball, dist_self]; exact hr_pos
    rw [hon_ball_norm 0 hx₀_ball]
    dsimp [g]; rw [hc0, sub_self, smul_zero, hr_pow]
    exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos hsqrt_pos β).ne'])
  · have hf_cont : Continuous (fun x ↦ f₀ x - f₁ x) :=
      (continuous_of_mem_holderClassVec hβ hL_nn hLβ.le (odeSmoothClass_def d β L Lβ ▸ hf₀_mem)).sub
        (continuous_of_mem_holderClassVec hβ hL_nn hLβ.le (odeSmoothClass_def d β L Lβ ▸ hf₁_mem))
    have hlp := snake_lp_lower_bound hd hLβ ⟨hr_pos, hr_four⟩ hp x₀ hf_cont hon_ball_norm
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hlp
    rw [hr_pow]; field_simp [(Real.rpow_pos_of_pos hsqrt_pos β).ne']

/-- Detailed deterministic lower bound in the snake model. -/
theorem snake_deterministic_details {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ : ℝ → ℝ, (∀ {p : ℝ}, 1 ≤ p → 0 < c₂ p) ∧
      ∀ {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ}, (∀ k, 0 < L k) → 0 < Lβ →
        ∃ δ₀ > (0 : ℝ), ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δ₀ →
          ∀ x₀ : EuclideanSpace ℝ (Fin d),
            let m : ℕ := (1 + ⌈Real.sqrt d / (2 * δ)⌉₊) ^ (d - 1)
            let T : Fin m → ℝ := fun _ ↦ (L 0)⁻¹
            let Tsum : ℝ := (m : ℝ) / L 0
            ∃ (xInit : Fin m → EuclideanSpace ℝ (Fin d)),
              ∃ f₀ ∈ odeSmoothClass d β L Lβ, ∃ f₁ ∈ odeSmoothClass d β L Lβ,
                (⟨m, f₀, xInit, T⟩ : TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ Tsum ∧
                (⟨m, f₁, xInit, T⟩ : TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ Tsum ∧
                (∀ (j : Fin m) (t : ℝ), odeFlow f₀ (xInit j) t = odeFlow f₁ (xInit j) t) ∧
                c₁ * Lβ * δ ^ β ≤ ‖f₀ x₀ - f₁ x₀‖ ∧
                ∀ {p : ℝ}, 1 ≤ p →
                  ENNReal.ofReal (c₂ p * Lβ * δ ^ β) ≤ euclideanLpLoss (unitCube d) p f₀ f₁ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  refine ⟨bumpProto d β 0 / (2 * (Real.sqrt d) ^ β),
    div_pos (bumpProto_zero_pos d β) (by positivity),
    fun p ↦ (bumpKernel d β (1 / 2) / (2 * (Real.sqrt d) ^ β)) *
      ((16 * Real.sqrt d)⁻¹ ^ d) ^ (1 / p),
    fun {p} _ ↦ by have := bumpKernel_one_half_pos d β; positivity,
    fun {L} {Lβ} hL hLβ ↦ ⟨Real.sqrt d * min (1 / 4) (snakeRmax L Lβ),
      mul_pos (Real.sqrt_pos.mpr hd_pos) (lt_min (by norm_num) (snakeRmax_pos hL hLβ)),
      fun hδ x₀ ↦ snake_deterministic_details_core hd hβ hL hLβ hδ x₀⟩⟩

/-- Uniform-radius deterministic lower bound valid for all `δ ∈ (0, √d / 4]` whenever
`∀ k, 3 ^ (strictFloorNat β + 1) * Lβ ≤ L k`. -/
theorem snake_deterministic_details_uniform {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ : ℝ → ℝ, (∀ {p : ℝ}, 1 ≤ p → 0 < c₂ p) ∧
      ∀ {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ}, 0 < Lβ →
        (∀ k, (3 : ℝ) ^ (strictFloorNat β + 1) * Lβ ≤ L k) →
        ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 (Real.sqrt d / 4) →
          ∀ x₀ : EuclideanSpace ℝ (Fin d),
            let m : ℕ := (1 + ⌈Real.sqrt d / (2 * δ)⌉₊) ^ (d - 1)
            let T : Fin m → ℝ := fun _ ↦ (L 0)⁻¹
            let Tsum : ℝ := (m : ℝ) / L 0
            ∃ (xInit : Fin m → EuclideanSpace ℝ (Fin d)),
              ∃ f₀ ∈ odeSmoothClass d β L Lβ, ∃ f₁ ∈ odeSmoothClass d β L Lβ,
                (⟨m, f₀, xInit, T⟩ : TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ Tsum ∧
                (⟨m, f₁, xInit, T⟩ : TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ Tsum ∧
                (∀ (j : Fin m) (t : ℝ), odeFlow f₀ (xInit j) t = odeFlow f₁ (xInit j) t) ∧
                c₁ * Lβ * δ ^ β ≤ ‖f₀ x₀ - f₁ x₀‖ ∧
                ∀ {p : ℝ}, 1 ≤ p →
                  ENNReal.ofReal (c₂ p * Lβ * δ ^ β) ≤ euclideanLpLoss (unitCube d) p f₀ f₁ := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  refine ⟨bumpProto d β 0 / (2 * (Real.sqrt d) ^ β),
    div_pos (bumpProto_zero_pos d β) (by positivity),
    fun p ↦ (bumpKernel d β (1 / 2) / (2 * (Real.sqrt d) ^ β)) *
      ((16 * Real.sqrt d)⁻¹ ^ d) ^ (1 / p),
    fun {p} _ ↦ by have := bumpKernel_one_half_pos d β; positivity,
    fun {L} {Lβ} hLβ hL_ge {δ} ⟨hδ_pos, hδ_le⟩ x₀ ↦ ?_⟩
  have hL : ∀ k, 0 < L k := fun k ↦ lt_of_lt_of_le (by positivity) (hL_ge k)
  have hrmax : 1 ≤ snakeRmax L Lβ := one_le_snakeRmax_of_le hβ_pos hLβ hL_ge
  have hδ' : δ ≤ Real.sqrt d * min (1 / 4) (snakeRmax L Lβ) := by
    rw [min_eq_left (by linarith)]; linarith
  exact snake_deterministic_details_core hd hβ hL hLβ ⟨hδ_pos, hδ'⟩ x₀

/-- Deterministic minimax-separation theorem in the snake model: for `2 ≤ d`, `1 ≤ β`, positive
smoothness bounds `L` and `Lβ`, and `1 ≤ p`, there exists `C > 0` depending only on
`d, β, L, Lβ, p` such that for every `x₀ ∈ unitCube d`, `δ ∈ (0, C⁻¹]`, and `Tsum > 0` satisfying
`C * Tsum⁻¹ ≤ δ ^ (d - 1)`, there exist `m`, `xInit`, `T`, and `f₀, f₁ ∈ odeSmoothClass d β L Lβ`
forming configurations in `snakeParamClass d β L Lβ δ Tsum` with identical trajectories from
`xInit` for all `t ∈ ℝ` and `δ ^ β` separation at `x₀` and in `L^p([0, 1]^d)`. -/
theorem snake_deterministic {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ p : ℝ} (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ)
    (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ x₀ ∈ unitCube d, ∀ δ ∈ Set.Ioc 0 C⁻¹,
      ∀ {Tsum : ℝ}, 0 < Tsum → C * Tsum⁻¹ ≤ δ ^ (d - 1) →
        ∃ (m : ℕ) (xInit : Fin m → EuclideanSpace ℝ (Fin d)) (T : Fin m → ℝ)
          (f₀ f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          (⟨m, f₀, xInit, T⟩ : TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ Tsum ∧
          (⟨m, f₁, xInit, T⟩ : TrajectoryFamily d) ∈ snakeParamClass d β L Lβ δ Tsum ∧
          (∀ (j : Fin m) (t : ℝ), odeFlow f₀ (xInit j) t = odeFlow f₁ (xInit j) t) ∧
          δ ^ β ≤ C * ‖f₀ x₀ - f₁ x₀‖ ∧
          ENNReal.ofReal (δ ^ β) ≤ ENNReal.ofReal C * euclideanLpLoss (unitCube d) p f₀ f₁ := by
  obtain ⟨c₁, hc₁, c₂, hc₂_fn, hdet0⟩ := snake_deterministic_details hd hβ
  obtain ⟨δ₀, hδ₀, hdet⟩ := hdet0 hL hLβ
  have hc₂ : 0 < c₂ p := hc₂_fn hp
  have hL0 : 0 < L 0 := hL 0
  let C_m : ℝ := (2 + Real.sqrt d / 2) ^ (d - 1) / L 0
  have hCm_pos : 0 < C_m := by positivity
  let K_pt : ℝ := c₁ * Lβ
  let K_lp : ℝ := c₂ p * Lβ
  have hK_pt : 0 < K_pt := mul_pos hc₁ hLβ
  have hK_lp : 0 < K_lp := mul_pos hc₂ hLβ
  let C : ℝ := max 1 (max δ₀⁻¹ (max C_m (max K_pt⁻¹ K_lp⁻¹)))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun x₀ _ δ ⟨hδ_pos, hδ_le⟩ {Tsum} hTsum_pos hTsum_le ↦ ?_⟩
  have hδ_one : δ ≤ 1 := hδ_le.trans ((inv_anti₀ zero_lt_one (le_max_left _ _)).trans_eq inv_one)
  have hδ_δ₀ : δ ≤ δ₀ := hδ_le.trans
    ((inv_anti₀ (inv_pos.mpr hδ₀) ((le_max_left _ _).trans (le_max_right _ _))).trans_eq
      (inv_inv δ₀))
  obtain ⟨xInit, f₀, hf₀, f₁, hf₁, hθ₀, hθ₁, hflow, hpt, hlp_fn⟩ := hdet ⟨hδ_pos, hδ_δ₀⟩ x₀
  have hlp := hlp_fn hp
  let m : ℕ := (1 + ⌈Real.sqrt d / (2 * δ)⌉₊) ^ (d - 1)
  have hm_pos : 0 < m := pow_pos (Nat.add_pos_left zero_lt_one _) _
  have hm_div_le : (m : ℝ) / L 0 ≤ Tsum := by
    have hbase : ((1 + ⌈Real.sqrt d / (2 * δ)⌉₊ : ℕ) : ℝ) ≤ (2 + Real.sqrt d / 2) / δ := by
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt d / (2 * δ))).le
      have h2 : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
      have hdiv_eq : Real.sqrt d / (2 * δ) = (Real.sqrt d / 2) / δ := by ring
      rw [Nat.cast_add, Nat.cast_one, add_div]; linarith
    have hm_pow : (m : ℝ) ≤ (2 + Real.sqrt d / 2) ^ (d - 1) / δ ^ (d - 1) := by
      rw [Nat.cast_pow, ← div_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbase (d - 1)
    have hCm_le_C : C_m ≤ C :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hCm_T : C_m * Tsum⁻¹ ≤ δ ^ (d - 1) := (mul_le_mul_of_nonneg_right hCm_le_C
      (inv_nonneg.mpr hTsum_pos.le)).trans hTsum_le
    have hCm_div : C_m / δ ^ (d - 1) ≤ Tsum := by
      rw [div_le_iff₀ (pow_pos hδ_pos _), mul_comm Tsum]
      exact (by field_simp [hTsum_pos.ne'] : C_m = (C_m * Tsum⁻¹) * Tsum).trans_le
        (mul_le_mul_of_nonneg_right hCm_T hTsum_pos.le)
    calc (m : ℝ) / L 0
        ≤ ((2 + Real.sqrt d / 2) ^ (d - 1) / δ ^ (d - 1)) / L 0 :=
          div_le_div_of_nonneg_right hm_pow hL0.le
      _ = C_m / δ ^ (d - 1) := by dsimp [C_m]; ring
      _ ≤ Tsum := hCm_div
  let j₀ : Fin m := ⟨0, hm_pos⟩
  let T_ext : Fin m → ℝ := fun j ↦
    if j = j₀ then Tsum - ((m - 1 : ℕ) : ℝ) * (L 0)⁻¹ else (L 0)⁻¹
  have hT_ge : ∀ j : Fin m, (L 0)⁻¹ ≤ T_ext j := fun j ↦ by
    dsimp only [T_ext]; split_ifs with hj
    · have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
      have hsum_m : ((m - 1 : ℕ) : ℝ) * (L 0)⁻¹ + (L 0)⁻¹ = (m : ℝ) / L 0 := by
        rw [div_eq_mul_inv, ← hm1]; ring
      linarith
    · exact le_rfl
  have hT_ext_pos : ∀ j : Fin m, 0 < T_ext j := fun j ↦ (inv_pos.mpr hL0).trans_le (hT_ge j)
  have hT_ext_sum : ∑ j : Fin m, T_ext j = Tsum := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have herase : ∑ j ∈ Finset.univ.erase j₀, T_ext j = ((m - 1 : ℕ) : ℝ) * (L 0)⁻¹ := by
      have hcongr : ∑ j ∈ Finset.univ.erase j₀, T_ext j =
          ∑ _ ∈ Finset.univ.erase j₀, (L 0)⁻¹ :=
        Finset.sum_congr rfl fun j hj ↦ by simp [T_ext, Finset.ne_of_mem_erase hj]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin, nsmul_eq_mul]
    have hj₀_val : T_ext j₀ = Tsum - ((m - 1 : ℕ) : ℝ) * (L 0)⁻¹ := by simp [T_ext]
    rw [hj₀_val, herase]; ring
  have htube_mono : ∀ {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      tubeDist (unitCube d) f xInit (fun _ ↦ (L 0)⁻¹) ≤ ENNReal.ofReal δ →
      tubeDist (unitCube d) f xInit T_ext ≤ ENNReal.ofReal δ := fun {f} hle ↦ by
    rw [tubeDist_le_ofReal_iff hδ_pos.le] at hle ⊢
    exact fun δ' hδ' ↦ (hle δ' hδ').trans
      (Set.iUnion_mono fun j ↦ trajectoryTube_mono_time (hT_ge j))
  rcases mem_snakeParamClass_iff.mp hθ₀ with ⟨_, _, _, _, htube₀⟩
  rcases mem_snakeParamClass_iff.mp hθ₁ with ⟨_, _, _, _, htube₁⟩
  refine ⟨m, xInit, T_ext, f₀, f₁,
    mem_snakeParamClass_iff.mpr ⟨hm_pos, hf₀, hT_ext_pos, hT_ext_sum, htube_mono htube₀⟩,
    mem_snakeParamClass_iff.mpr ⟨hm_pos, hf₁, hT_ext_pos, hT_ext_sum, htube_mono htube₁⟩,
    hflow, ?_, ?_⟩
  · have hC_pt : K_pt⁻¹ ≤ C :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
    exact (by field_simp [hK_pt.ne'] : δ ^ β = K_pt⁻¹ * (K_pt * δ ^ β)).trans_le
      (mul_le_mul hC_pt hpt (mul_nonneg hK_pt.le (Real.rpow_nonneg hδ_pos.le β)) hC_pos.le)
  · have hC_lp : K_lp⁻¹ ≤ C :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
    exact (by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hK_lp.le), inv_mul_cancel_left₀ hK_lp.ne'] :
      ENNReal.ofReal (δ ^ β) = ENNReal.ofReal K_lp⁻¹ * ENNReal.ofReal (K_lp * δ ^ β)).trans_le
      (mul_le_mul (ENNReal.ofReal_le_ofReal hC_lp) hlp bot_le bot_le)

end
end Papers.arxiv_2407_14993
end
