module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Lu Liu, Haibo Ji, Xinghu Wang,
   "Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
   Directed Networks", arXiv:2111.08471 (v1), https://arxiv.org/abs/2111.08471, DOI:
   https://doi.org/10.1109/TCYB.2022.3191938. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08471.Defs
public import Papers.arxiv_2111_08471.DigraphLaplacian
public import Papers.arxiv_2111_08471.EstimatorLyapunov
public import Papers.arxiv_2111_08471.MatrixAndPerturbed
public import Papers.arxiv_2111_08471.ProblemAndEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Shared Quadratic Lyapunov Energies and Perturbation ISS Closure (`arXiv:2111.08471v1`)

Shared quadratic Lyapunov functions, derivative bounds, error norm equivalences, and
input-to-state exponential decay closure for Jin Zhang, Lu Liu, Haibo Ji, and Xinghu Wang,
*Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
Directed Networks* (`arXiv:2111.08471v1`).

## Main declarations

* `V1_lyap`, `V2_lyap`, `V1_lyap_bounds`, `V2_lyap_bounds`: Consensus/integrator quadratic energy
  `V₁` and Hurwitz-block quadratic energy `V₂` (reused for `V₃` in the observer analysis), with
  uniform coercivity and upper bounds.
* `V1_lyap_hasDerivWithinAt`, `V2_lyap_hasDerivWithinAt`, `V2_lyap_hasDerivWithinAt_lyap`,
  `V1_lyap_deriv_bound`: Differentiability and parameterized dissipation inequality
  (`arXiv.tex:367-427`, `824-838`).
* `agent_mat_dot_le`, `sum_tildeX_tildeRho_equiv`, `sum_eucNorm_sq_le_three_mul`,
  `exp_norm_sq_bridge`: Shared Young/Cauchy-Schwarz cross-term bounds and error-coordinate norm
  equivalence.
* `pert_term_bound`, `pert_iss_exp_decay`: Universal perturbation estimate for the
  `Z_N(t)⁻¹ - R⁻¹` mismatch and tail ISS exponential decay closure shared by Theorems 1 and 2.

## Source correspondence

* Section III-A (`arXiv.tex:358-484`) and Appendix (`arXiv.tex:821-871`).

## Formalization Notes

* None in these Lyapunov and ISS estimates.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_08471

section SharedLyapunovEnergy

/-- Shared consensus/integrator quadratic Lyapunov energy
`V₁ = (1/2) (C x̃)ᵀ (R ⊗ I_q) (C x̃) + (1/2) (C x̃ + ṽ)ᵀ (R ⊗ I_q) (C x̃ + ṽ)`. -/
noncomputable def V1_lyap {N q : ℕ} (r : Fin N → ℝ) (cX tildeV : Fin N → Fin q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin N, r i * (cX i ⬝ᵥ cX i)) +
    (1 / 2 : ℝ) * (∑ i : Fin N, r i * ((cX i + tildeV i) ⬝ᵥ (cX i + tildeV i)))

/-- Definitional unfolding of `V1_lyap`. -/
theorem V1_lyap_def {N q : ℕ} (r : Fin N → ℝ) (cX tildeV : Fin N → Fin q → ℝ) :
    V1_lyap r cX tildeV =
      (1 / 2 : ℝ) * (∑ i : Fin N, r i * (cX i ⬝ᵥ cX i)) +
        (1 / 2 : ℝ) * (∑ i : Fin N, r i * ((cX i + tildeV i) ⬝ᵥ (cX i + tildeV i))) := by rfl

/-- Shared regulator/observer-error quadratic Lyapunov energy `V₂ = ∑ i, e_iᵀ P_i e_i`. -/
def V2_lyap {N : ℕ} {n : Fin N → ℕ}
    (P_c : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (e : ∀ i : Fin N, Fin (n i) → ℝ) : ℝ :=
  ∑ i : Fin N, e i ⬝ᵥ (P_c i *ᵥ e i)

/-- Definitional unfolding of `V2_lyap`. -/
theorem V2_lyap_def {N : ℕ} {n : Fin N → ℕ}
    (P_c : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (e : ∀ i : Fin N, Fin (n i) → ℝ) :
    V2_lyap P_c e = ∑ i : Fin N, e i ⬝ᵥ (P_c i *ᵥ e i) := by rfl

/-- Quadratic lower and upper bounds for `V1_lyap` when `0 ≤ rMin ≤ r_i ≤ rMax`. -/
theorem V1_lyap_bounds {N q : ℕ} {r : Fin N → ℝ} {rMin rMax : ℝ}
    (hrMin_nn : 0 ≤ rMin) (hrMin : ∀ i : Fin N, rMin ≤ r i) (hrMax : ∀ i : Fin N, r i ≤ rMax)
    (cX tildeV : Fin N → Fin q → ℝ) :
    (rMin / 6) * ((∑ i : Fin N, cX i ⬝ᵥ cX i) + ∑ i : Fin N, tildeV i ⬝ᵥ tildeV i) ≤
      V1_lyap r cX tildeV ∧
    V1_lyap r cX tildeV ≤
      (3 * rMax / 2) * ((∑ i : Fin N, cX i ⬝ᵥ cX i) + ∑ i : Fin N, tildeV i ⬝ᵥ tildeV i) := by
  have hpoint : ∀ i : Fin N,
      (1 / 6 : ℝ) * (cX i ⬝ᵥ cX i + tildeV i ⬝ᵥ tildeV i) ≤
        (1 / 2 : ℝ) * (cX i ⬝ᵥ cX i + (cX i + tildeV i) ⬝ᵥ (cX i + tildeV i)) ∧
      (1 / 2 : ℝ) * (cX i ⬝ᵥ cX i + (cX i + tildeV i) ⬝ᵥ (cX i + tildeV i)) ≤
        (3 / 2 : ℝ) * (cX i ⬝ᵥ cX i + tildeV i ⬝ᵥ tildeV i) := fun i ↦ by
    have hsq := dotProduct_self_nonneg ((3 : ℝ) • cX i + (2 : ℝ) • tildeV i)
    have hsub := dotProduct_self_nonneg (cX i - tildeV i)
    simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul] at hsq hsub
    rw [dotProduct_comm (tildeV i) (cX i)] at hsq hsub
    have h2 : (cX i + tildeV i) ⬝ᵥ (cX i + tildeV i) =
        cX i ⬝ᵥ cX i + 2 * (cX i ⬝ᵥ tildeV i) + tildeV i ⬝ᵥ tildeV i := by
      simp only [dotProduct_add, add_dotProduct]; rw [dotProduct_comm (tildeV i) (cX i)]; ring
    exact ⟨by linarith [dotProduct_self_nonneg (cX i)],
      by linarith [dotProduct_self_nonneg (tildeV i)]⟩
  have hV1 : V1_lyap r cX tildeV = ∑ i : Fin N,
      r i * ((1 / 2 : ℝ) * (cX i ⬝ᵥ cX i + (cX i + tildeV i) ⬝ᵥ (cX i + tildeV i))) := by
    rw [V1_lyap_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hV1]
  constructor <;> rw [← Finset.sum_add_distrib, Finset.mul_sum] <;>
    refine Finset.sum_le_sum fun i _ ↦ ?_
  · have hnn : 0 ≤ cX i ⬝ᵥ cX i + tildeV i ⬝ᵥ tildeV i :=
      add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)
    calc (rMin / 6) * (cX i ⬝ᵥ cX i + tildeV i ⬝ᵥ tildeV i)
      _ ≤ r i * ((1 / 6 : ℝ) * (cX i ⬝ᵥ cX i + tildeV i ⬝ᵥ tildeV i)) :=
          (mul_le_mul_of_nonneg_right (hrMin i) (by positivity)).trans_eq' (by ring)
      _ ≤ r i * ((1 / 2 : ℝ) * (cX i ⬝ᵥ cX i + (cX i + tildeV i) ⬝ᵥ (cX i + tildeV i))) :=
          mul_le_mul_of_nonneg_left (hpoint i).1 (hrMin_nn.trans (hrMin i))
  · have hpos : 0 ≤ (3 / 2 : ℝ) * (cX i ⬝ᵥ cX i + tildeV i ⬝ᵥ tildeV i) :=
      mul_nonneg (by norm_num) (add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _))
    calc r i * ((1 / 2 : ℝ) * (cX i ⬝ᵥ cX i + (cX i + tildeV i) ⬝ᵥ (cX i + tildeV i)))
      _ ≤ r i * ((3 / 2 : ℝ) * (cX i ⬝ᵥ cX i + tildeV i ⬝ᵥ tildeV i)) :=
          mul_le_mul_of_nonneg_left (hpoint i).2 (hrMin_nn.trans (hrMin i))
      _ ≤ (3 * rMax / 2) * (cX i ⬝ᵥ cX i + tildeV i ⬝ᵥ tildeV i) :=
          (mul_le_mul_of_nonneg_right (hrMax i) hpos).trans_eq (by ring)

/-- Quadratic lower and upper bounds for `V2_lyap` when each `P_c i` is positive definite. -/
theorem V2_lyap_bounds {N : ℕ} {n : Fin N → ℕ} [Nonempty (Fin N)]
    {P_c : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ} (hP : ∀ i : Fin N, (P_c i).PosDef) :
    ∃ μ_min > (0 : ℝ), ∃ μ_max > (0 : ℝ), ∀ e : ∀ i : Fin N, Fin (n i) → ℝ,
      μ_min * (∑ i : Fin N, e i ⬝ᵥ e i) ≤ V2_lyap P_c e ∧
      V2_lyap P_c e ≤ μ_max * (∑ i : Fin N, e i ⬝ᵥ e i) := by
  choose μ₁ hμ₁ μ₂ hμ₂ hbounds using fun i : Fin N ↦ posDef_rayleigh_bounds (hP i)
  let μMin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ₁
  let μMax : ℝ := Finset.univ.sup' Finset.univ_nonempty μ₂
  have hμMin : 0 < μMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ₁ i
  have hμMax : 0 < μMax := lt_of_lt_of_le (hμ₂ (Classical.arbitrary _))
    (Finset.le_sup' μ₂ (Finset.mem_univ (Classical.arbitrary _)))
  refine ⟨μMin, hμMin, μMax, hμMax, fun e ↦ ?_⟩
  rw [V2_lyap_def, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Finset.inf'_le μ₁ (Finset.mem_univ i))
      (dotProduct_self_nonneg _)).trans (hbounds i (e i)).1
  · exact (hbounds i (e i)).2.trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' μ₂ (Finset.mem_univ i)) (dotProduct_self_nonneg _))

/-- Differentiability of `s ↦ M *ᵥ u s` along a differentiable curve `u`. -/
theorem hasDerivWithinAt_mulVec {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    {u : ℝ → Fin b → ℝ} {u' : Fin b → ℝ} {S : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' S t) :
    HasDerivWithinAt (fun s ↦ M *ᵥ u s) (M *ᵥ u') S t := by
  rw [hasDerivWithinAt_pi]; intro i
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivWithinAt.fun_sum fun j _ ↦ ((hasDerivWithinAt_pi.mp hu) j).const_mul (M i j)

private lemma hasDerivWithinAt_dotProduct {d : ℕ} {u v : ℝ → Fin d → ℝ} {u' v' : Fin d → ℝ}
    {S : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' S t) (hv : HasDerivWithinAt v v' S t) :
    HasDerivWithinAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') S t := by
  refine (HasDerivWithinAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) ↦
    ((hasDerivWithinAt_pi.mp hu) k).mul ((hasDerivWithinAt_pi.mp hv) k)).congr_deriv ?_
  simp [dotProduct, Finset.sum_add_distrib]

private lemma hasDerivWithinAt_half_weighted_sum {N q : ℕ} {r : Fin N → ℝ}
    {u : ℝ → Fin N → Fin q → ℝ} {u' : Fin N → Fin q → ℝ} {S : Set ℝ} {t : ℝ}
    (hu : ∀ i : Fin N, HasDerivWithinAt (fun s ↦ u s i) (u' i) S t) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ∑ i : Fin N, r i * (u s i ⬝ᵥ u s i))
      (∑ i : Fin N, r i * (u t i ⬝ᵥ u' i)) S t := by
  have hd : ∀ i : Fin N, HasDerivWithinAt (fun s ↦ r i * (u s i ⬝ᵥ u s i))
      (r i * (2 * (u t i ⬝ᵥ u' i))) S t := fun i ↦
    ((hasDerivWithinAt_dotProduct (hu i) (hu i)).congr_deriv
      (by rw [dotProduct_comm (u' i), two_mul])).const_mul (r i)
  refine ((HasDerivWithinAt.fun_sum fun i _ ↦ hd i).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Derivative of `t ↦ V1_lyap r (cX t) (tildeV t)` along differentiable curves on `S`. -/
theorem V1_lyap_hasDerivWithinAt {N q : ℕ} {r : Fin N → ℝ}
    {cX tildeV : ℝ → Fin N → Fin q → ℝ} {cX' tildeV' : Fin N → Fin q → ℝ}
    {S : Set ℝ} {t : ℝ}
    (hcX : ∀ i : Fin N, HasDerivWithinAt (fun s ↦ cX s i) (cX' i) S t)
    (hv : ∀ i : Fin N, HasDerivWithinAt (fun s ↦ tildeV s i) (tildeV' i) S t) :
    HasDerivWithinAt (fun s ↦ V1_lyap r (cX s) (tildeV s))
      (∑ i : Fin N, r i * (cX t i ⬝ᵥ cX' i) +
        ∑ i : Fin N, r i * ((cX t i + tildeV t i) ⬝ᵥ (cX' i + tildeV' i))) S t := by
  simpa only [V1_lyap_def] using (hasDerivWithinAt_half_weighted_sum (r := r) hcX).fun_add
    (hasDerivWithinAt_half_weighted_sum (r := r) fun i ↦ (hcX i).fun_add (hv i))

/-- Derivative of `t ↦ V2_lyap P_c (e t)` along differentiable curves on `S`. -/
theorem V2_lyap_hasDerivWithinAt {N : ℕ} {n : Fin N → ℕ}
    {P_c : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {e : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {e' : ∀ i : Fin N, Fin (n i) → ℝ}
    {S : Set ℝ} {t : ℝ}
    (he : ∀ i : Fin N, HasDerivWithinAt (fun s ↦ e s i) (e' i) S t) :
    HasDerivWithinAt (fun s ↦ V2_lyap P_c (e s))
      (∑ i : Fin N, (e' i ⬝ᵥ (P_c i *ᵥ e t i) + e t i ⬝ᵥ (P_c i *ᵥ e' i))) S t := by
  simpa only [V2_lyap_def] using HasDerivWithinAt.fun_sum fun i _ ↦
    hasDerivWithinAt_dotProduct (he i) (hasDerivWithinAt_mulVec (P_c i) (he i))

/-- Derivative of `t ↦ V2_lyap P_c (e t)` when `e'_i = M_i e_i + pert_i`, `P_{c,i}` is
symmetric, and `M_iᵀ P_{c,i} + P_{c,i} M_i = -I`. -/
theorem V2_lyap_hasDerivWithinAt_lyap {N : ℕ} {n : Fin N → ℕ}
    {M P_c : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hSymm : ∀ i : Fin N, (P_c i).IsSymm)
    (hLyap : ∀ i : Fin N, (M i)ᵀ * P_c i + P_c i * M i = -1)
    {e : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {pert : ∀ i : Fin N, Fin (n i) → ℝ}
    {S : Set ℝ} {t : ℝ}
    (he : ∀ i : Fin N, HasDerivWithinAt (fun s ↦ e s i) (M i *ᵥ e t i + pert i) S t) :
    HasDerivWithinAt (fun s ↦ V2_lyap P_c (e s))
      (-(∑ i : Fin N, e t i ⬝ᵥ e t i) + 2 * ∑ i : Fin N, e t i ⬝ᵥ (P_c i *ᵥ pert i)) S t := by
  refine (V2_lyap_hasDerivWithinAt he).congr_deriv ?_
  have hterm : ∀ i : Fin N,
      (M i *ᵥ e t i + pert i) ⬝ᵥ (P_c i *ᵥ e t i) +
        e t i ⬝ᵥ (P_c i *ᵥ (M i *ᵥ e t i + pert i)) =
      -(e t i ⬝ᵥ e t i) + 2 * (e t i ⬝ᵥ (P_c i *ᵥ pert i)) := fun i ↦ by
    have h1_left : (M i *ᵥ e t i) ⬝ᵥ (P_c i *ᵥ e t i) =
        e t i ⬝ᵥ ((M i)ᵀ *ᵥ (P_c i *ᵥ e t i)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec (P_c i *ᵥ e t i) (M i) (e t i),
        ← Matrix.mulVec_transpose, dotProduct_comm]
    have h1 : (M i *ᵥ e t i) ⬝ᵥ (P_c i *ᵥ e t i) + e t i ⬝ᵥ (P_c i *ᵥ (M i *ᵥ e t i)) =
        -(e t i ⬝ᵥ e t i) := by
      rw [h1_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← dotProduct_add,
        ← Matrix.add_mulVec, hLyap i, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
    have h2 : pert i ⬝ᵥ (P_c i *ᵥ e t i) = e t i ⬝ᵥ (P_c i *ᵥ pert i) := by
      rw [Matrix.dotProduct_mulVec (pert i) (P_c i) (e t i), ← Matrix.mulVec_transpose,
        (hSymm i).eq, dotProduct_comm]
    rw [add_dotProduct, Matrix.mulVec_add, dotProduct_add]; linarith
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Weighted Young inequality `2 (a ⬝ᵥ b) ≤ (1 / δ) (a ⬝ᵥ a) + δ (b ⬝ᵥ b)` for `δ > 0`. -/
theorem two_dotProduct_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (a b : Fin d → ℝ) :
    2 * (a ⬝ᵥ b) ≤ (1 / δ) * (a ⬝ᵥ a) + δ * (b ⬝ᵥ b) := by
  have hsq := dotProduct_self_nonneg (δ⁻¹ • a - b)
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hsq
  rw [dotProduct_comm b a] at hsq
  have hmul : 0 ≤ δ * (δ⁻¹ ^ 2 * (a ⬝ᵥ a) - 2 * δ⁻¹ * (a ⬝ᵥ b) + (b ⬝ᵥ b)) :=
    mul_nonneg hδ.le (by linarith)
  have hident : δ * (δ⁻¹ ^ 2 * (a ⬝ᵥ a) - 2 * δ⁻¹ * (a ⬝ᵥ b) + (b ⬝ᵥ b)) =
      (1 / δ) * (a ⬝ᵥ a) - 2 * (a ⬝ᵥ b) + δ * (b ⬝ᵥ b) := by field_simp [hδ.ne']
  linarith

/-- Weighted absolute Young inequality `2 |a ⬝ᵥ b| ≤ β (a ⬝ᵥ a) + (1 / β) (b ⬝ᵥ b)` (`β > 0`). -/
theorem two_abs_dotProduct_le_weighted {d : ℕ} {β : ℝ} (hβ : 0 < β) (a b : Fin d → ℝ) :
    2 * |a ⬝ᵥ b| ≤ β * (a ⬝ᵥ a) + (1 / β) * (b ⬝ᵥ b) := by
  have h1 := two_dotProduct_le (inv_pos.mpr hβ) a b
  have h2 := two_dotProduct_le (inv_pos.mpr hβ) (-a) b
  simp only [one_div, inv_inv, neg_dotProduct, dotProduct_neg, neg_neg] at h1 h2
  have h3 : |a ⬝ᵥ b| ≤ (β * (a ⬝ᵥ a) + (1 / β) * (b ⬝ᵥ b)) / 2 := by
    rw [one_div]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma neg_dotProduct_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (a b : Fin d → ℝ) :
    -(a ⬝ᵥ b) ≤ (1 / δ) * (b ⬝ᵥ b) + (δ / 4) * (a ⬝ᵥ a) := by
  have h := two_dotProduct_le (δ := δ / 2) (half_pos hδ) (-b) a
  have hsimp : 2 * ((-b) ⬝ᵥ a) = -(2 * (a ⬝ᵥ b)) := by
    rw [neg_dotProduct, dotProduct_comm b a]; ring
  have hneg : (-b) ⬝ᵥ (-b) = b ⬝ᵥ b := by simp [dotProduct_neg, neg_dotProduct]
  rw [hsimp, hneg, show (1 : ℝ) / (δ / 2) = 2 * (1 / δ) by ring] at h
  linarith

/-- Cross-term Young bound `2 r (u ⬝ᵥ (C (M e))) ≤ (cNormSq / δ) ‖u‖² + δ mNormSq ‖e‖²`. -/
theorem agent_mat_dot_le {q ni : ℕ} {C : Matrix (Fin q) (Fin ni) ℝ}
    {M : Matrix (Fin ni) (Fin ni) ℝ} {r cNormSq mNormSq δ : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ 1)
    (hcNormSq : ∀ u : Fin q → ℝ, (Cᵀ *ᵥ u) ⬝ᵥ (Cᵀ *ᵥ u) ≤ cNormSq * (u ⬝ᵥ u))
    (hmNormSq : ∀ v : Fin ni → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ mNormSq * (v ⬝ᵥ v))
    (hδ : 0 < δ) (u : Fin q → ℝ) (e : Fin ni → ℝ) :
    2 * (r * (u ⬝ᵥ (C *ᵥ (M *ᵥ e)))) ≤
      (cNormSq / δ) * (u ⬝ᵥ u) + δ * mNormSq * (e ⬝ᵥ e) := by
  let a := Cᵀ *ᵥ u; let b := r • (M *ᵥ e)
  have hdot : r * (u ⬝ᵥ (C *ᵥ (M *ᵥ e))) = a ⬝ᵥ b := by
    dsimp only [a, b]; rw [dotProduct_smul, smul_eq_mul]; congr 1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hb_le : b ⬝ᵥ b ≤ mNormSq * (e ⬝ᵥ e) := by
    dsimp only [b]; rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hr_sq : r * r ≤ 1 := by nlinarith
    have hm_nn := dotProduct_self_nonneg (M *ᵥ e)
    calc r * (r * ((M *ᵥ e) ⬝ᵥ (M *ᵥ e))) ≤ 1 * ((M *ᵥ e) ⬝ᵥ (M *ᵥ e)) := by nlinarith
      _ ≤ mNormSq * (e ⬝ᵥ e) := by rw [one_mul]; exact hmNormSq e
  rw [hdot]
  calc 2 * (a ⬝ᵥ b) ≤ (1 / δ) * (a ⬝ᵥ a) + δ * (b ⬝ᵥ b) := two_dotProduct_le hδ a b
    _ ≤ (1 / δ) * (cNormSq * (u ⬝ᵥ u)) + δ * (mNormSq * (e ⬝ᵥ e)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hcNormSq u) (by positivity))
          (mul_le_mul_of_nonneg_left hb_le hδ.le)
    _ = (cNormSq / δ) * (u ⬝ᵥ u) + δ * mNormSq * (e ⬝ᵥ e) := by ring

/-- Quadratic Lipschitz bound `‖∇ f_i(cX_i + y*) - ∇ f_i(y*)‖² ≤ MMax² ‖cX_i‖²`. -/
theorem h_dot_le_MMax_sq {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)] {MMax : ℝ}
    (hMMax : ∀ i : Fin N, M i ≤ MMax) (cX : Fin N → Fin q → ℝ) (i : Fin N) :
    let h := (gradient (f i) (WithLp.toLp 2 (cX i + (yStar f hCost).ofLp))).ofLp -
      (gradient (f i) (yStar f hCost)).ofLp
    h ⬝ᵥ h ≤ MMax ^ 2 * (cX i ⬝ᵥ cX i) := by
  intro h
  let y₁ := WithLp.toLp 2 (cX i + (yStar f hCost).ofLp); let y₂ := yStar f hCost
  have hdiff_eq : (y₁ - y₂).ofLp = cX i := by ext k; simp [y₁, y₂]
  have hh_norm : h ⬝ᵥ h = ‖gradient (f i) y₁ - gradient (f i) y₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
  have hc_norm : ‖y₁ - y₂‖ ^ 2 = cX i ⬝ᵥ cX i := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      hdiff_eq]
  rw [hh_norm, ← hc_norm]
  calc ‖gradient (f i) y₁ - gradient (f i) y₂‖ ^ 2
    _ ≤ (M i * ‖y₁ - y₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (localCost_grad_lipschitz hCost i y₁ y₂) 2
    _ ≤ (MMax * ‖y₁ - y₂‖) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (hCost.M_pos i).le (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hMMax i) (norm_nonneg _)) 2
    _ = MMax ^ 2 * ‖y₁ - y₂‖ ^ 2 := by ring

private lemma kronecker_one_mulVec_stackProd {N q : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → Fin q → ℝ) (i : Fin N) (k : Fin q) :
    ((M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ stackProd v) (i, k) =
      ∑ j : Fin N, M i j * v j k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Ne.symm h])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  simp [stackProd_apply]

/-- Shared `V1_lyap` derivative inequality (`arXiv.tex:367-427`, `824-838`), parameterized by
arbitrary `cBKErr` (`= 0` for state feedback, `= C B K x̆` for output feedback) and `pertTerm`
(`= (r_i⁻¹ - (z_i^i)⁻¹) • (h_i + ∇f_i(y*))`). -/
theorem V1_lyap_deriv_bound {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : StateFeedbackParams sys)
    {r : Fin N → ℝ} {rMin mMin MMax cNormSq acNormSq δ : ℝ}
    (hr_pos : ∀ i : Fin N, 0 < r i) (hr_le : ∀ i : Fin N, r i ≤ 1)
    (hr_left : r ᵥ* A.outLaplacian = 0) (hrMin : ∀ i : Fin N, rMin ≤ r i)
    (hmMin : ∀ i : Fin N, mMin ≤ m i) (hMMax : ∀ i : Fin N, M i ≤ MMax)
    (hcNormSq : ∀ i (u : Fin q → ℝ), ((sys.C i)ᵀ *ᵥ u) ⬝ᵥ ((sys.C i)ᵀ *ᵥ u) ≤ cNormSq * (u ⬝ᵥ u))
    (hacNormSq : ∀ i (v : Fin (n i) → ℝ),
      ((sys.A i - sys.B i * P.K i) *ᵥ v) ⬝ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ v) ≤
        acNormSq * (v ⬝ᵥ v))
    (hδ : 0 < δ)
    (cX tildeV : Fin N → Fin q → ℝ) (e : ∀ i : Fin N, Fin (n i) → ℝ)
    (hv_sum : ∑ i : Fin N, r i • tildeV i = 0)
    (cBKErr pertTerm : Fin N → Fin q → ℝ) :
    have := hG.nonempty_agents
    let h : Fin N → Fin q → ℝ := fun i ↦
      (gradient (f i) (WithLp.toLp 2 (cX i + (yStar f hCost).ofLp))).ofLp -
        (gradient (f i) (yStar f hCost)).ofLp
    let cX' : Fin N → Fin q → ℝ := fun i ↦
      sys.C i *ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ e i) - (r i)⁻¹ • h i -
        P.γ₁ • (∑ j : Fin N, A i j • (cX i - cX j)) - P.γ₂ • tildeV i +
        cBKErr i + pertTerm i
    let tildeV' : Fin N → Fin q → ℝ := fun i ↦
      P.γ₁ • (∑ j : Fin N, A i j • (cX i - cX j))
    ∑ i : Fin N, r i * (cX i ⬝ᵥ cX' i) +
      ∑ i : Fin N, r i * ((cX i + tildeV i) ⬝ᵥ (cX' i + tildeV' i)) ≤
      -(2 * mMin - (MMax ^ 2 + cNormSq) / δ) * (∑ i : Fin N, cX i ⬝ᵥ cX i) -
        (P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (4 * δ)) * (∑ i : Fin N, tildeV i ⬝ᵥ tildeV i) -
        (P.γ₁ * spectralGap A r - P.γ₂ ^ 2 / δ) *
          (consensusOrthProj (stackProd cX) ⬝ᵥ consensusOrthProj (stackProd cX)) +
        2 * δ * acNormSq * (∑ i : Fin N, e i ⬝ᵥ e i) +
        (2 * ∑ i : Fin N, r i * (cX i ⬝ᵥ cBKErr i) +
          ∑ i : Fin N, r i * (tildeV i ⬝ᵥ cBKErr i)) +
        (2 * ∑ i : Fin N, r i * (cX i ⬝ᵥ pertTerm i) +
          ∑ i : Fin N, r i * (tildeV i ⬝ᵥ pertTerm i)) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _ h cX' tildeV'
  let lapX : Fin N → Fin q → ℝ := fun i ↦ ∑ j : Fin N, A i j • (cX i - cX j)
  let acE : Fin N → Fin q → ℝ := fun i ↦ sys.C i *ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ e i)
  have hexpand :
      ∑ i : Fin N, r i * (cX i ⬝ᵥ cX' i) +
        ∑ i : Fin N, r i * ((cX i + tildeV i) ⬝ᵥ (cX' i + tildeV' i)) =
      -2 * (∑ i : Fin N, cX i ⬝ᵥ h i) - P.γ₁ * (∑ i : Fin N, r i * (cX i ⬝ᵥ lapX i)) +
        2 * (∑ i : Fin N, r i * (cX i ⬝ᵥ acE i)) - (∑ i : Fin N, tildeV i ⬝ᵥ h i) -
        2 * P.γ₂ * (∑ i : Fin N, r i * (cX i ⬝ᵥ tildeV i)) -
        P.γ₂ * (∑ i : Fin N, r i * (tildeV i ⬝ᵥ tildeV i)) +
        (∑ i : Fin N, r i * (tildeV i ⬝ᵥ acE i)) +
        (2 * ∑ i : Fin N, r i * (cX i ⬝ᵥ cBKErr i) +
          ∑ i : Fin N, r i * (tildeV i ⬝ᵥ cBKErr i)) +
        (2 * ∑ i : Fin N, r i * (cX i ⬝ᵥ pertTerm i) +
          ∑ i : Fin N, r i * (tildeV i ⬝ᵥ pertTerm i)) := by
    have hterm : ∀ i : Fin N,
        r i * (cX i ⬝ᵥ cX' i) + r i * ((cX i + tildeV i) ⬝ᵥ (cX' i + tildeV' i)) =
        -2 * (cX i ⬝ᵥ h i) - P.γ₁ * (r i * (cX i ⬝ᵥ lapX i)) +
          2 * (r i * (cX i ⬝ᵥ acE i)) - (tildeV i ⬝ᵥ h i) -
          2 * P.γ₂ * (r i * (cX i ⬝ᵥ tildeV i)) - P.γ₂ * (r i * (tildeV i ⬝ᵥ tildeV i)) +
          r i * (tildeV i ⬝ᵥ acE i) +
          (2 * (r i * (cX i ⬝ᵥ cBKErr i)) + r i * (tildeV i ⬝ᵥ cBKErr i)) +
          (2 * (r i * (cX i ⬝ᵥ pertTerm i)) + r i * (tildeV i ⬝ᵥ pertTerm i)) := fun i ↦ by
      have hri : r i * (r i)⁻¹ = 1 := mul_inv_cancel₀ (hr_pos i).ne'
      have hc' : cX' i = acE i - (r i)⁻¹ • h i - P.γ₁ • lapX i - P.γ₂ • tildeV i +
          cBKErr i + pertTerm i := rfl
      have hct' : cX' i + tildeV' i =
          acE i - (r i)⁻¹ • h i - P.γ₂ • tildeV i + cBKErr i + pertTerm i := by
        rw [hc']; change acE i - _ - P.γ₁ • lapX i - _ + _ + _ + P.γ₁ • lapX i = _; abel
      rw [hc', hct']
      simp only [dotProduct_add, add_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm (tildeV i) (acE i), dotProduct_comm (tildeV i) (h i)]
      have h1 : r i * ((r i)⁻¹ * (cX i ⬝ᵥ h i)) = cX i ⬝ᵥ h i := by rw [← mul_assoc, hri, one_mul]
      have h2' : r i * ((r i)⁻¹ * (h i ⬝ᵥ tildeV i)) = h i ⬝ᵥ tildeV i := by
        rw [← mul_assoc, hri, one_mul]
      simp only [mul_add, mul_sub, h1, h2']; ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hexpand]
  have hsum_mono : -2 * (∑ i : Fin N, cX i ⬝ᵥ h i) ≤ -2 * mMin * (∑ i : Fin N, cX i ⬝ᵥ cX i) := by
    have hmono : ∀ i : Fin N, mMin * (cX i ⬝ᵥ cX i) ≤ cX i ⬝ᵥ h i := fun i ↦ by
      let y₁ := WithLp.toLp 2 (cX i + (yStar f hCost).ofLp); let y₂ := yStar f hCost
      have hdiff_eq : (y₁ - y₂).ofLp = cX i := by ext k; simp [y₁, y₂]
      have hsm := localCost_strongMonotone hCost i y₁ y₂
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hdiff_eq] at hsm
      exact (mul_le_mul_of_nonneg_right (hmMin i) (dotProduct_self_nonneg _)).trans hsm
    have hsum : mMin * (∑ i, cX i ⬝ᵥ cX i) ≤ ∑ i, cX i ⬝ᵥ h i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hmono i
    exact (mul_le_mul_of_nonpos_left hsum (by norm_num)).trans_eq (by ring)
  have hgap :
      spectralGap A r * (consensusOrthProj (stackProd cX) ⬝ᵥ consensusOrthProj (stackProd cX)) ≤
        ∑ i : Fin N, r i * (cX i ⬝ᵥ lapX i) := by
    have h1 := spectralGap_mul_consensusOrthProj_le hG hr_pos hr_left (stackProd cX)
    rw [dotProduct_symWeightedLaplacian_kronecker_eq] at h1
    have h2 : (stackProd cX) ⬝ᵥ (((Matrix.diagonal r * A.outLaplacian) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ stackProd cX) =
        ∑ i : Fin N, r i * (cX i ⬝ᵥ lapX i) := by
      simp only [dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [stackProd_apply, kronecker_one_mulVec_stackProd]
      have hL : (∑ j : Fin N, A.outLaplacian i j * cX j k) = lapX i k := by
        simpa [Matrix.mulVec, dotProduct, lapX, Finset.sum_apply, smul_eq_mul] using
          Matrix.outLaplacian_mulVec_apply A (fun j ↦ cX j k) i
      simp_rw [Matrix.diagonal_mul, mul_assoc, ← Finset.mul_sum, hL]; ring
    linarith
  have hvh_sum : -(∑ i : Fin N, tildeV i ⬝ᵥ h i) ≤
      (MMax ^ 2 / δ) * (∑ i : Fin N, cX i ⬝ᵥ cX i) +
        (δ / 4) * (∑ i : Fin N, tildeV i ⬝ᵥ tildeV i) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmul : (1 / δ) * (h i ⬝ᵥ h i) ≤ (MMax ^ 2 / δ) * (cX i ⬝ᵥ cX i) :=
      (mul_le_mul_of_nonneg_left (h_dot_le_MMax_sq hCost hMMax cX i)
        (by positivity)).trans_eq (by ring)
    linarith [neg_dotProduct_le hδ (tildeV i) (h i)]
  have hcross : -(2 * P.γ₂ * (∑ i : Fin N, r i * (cX i ⬝ᵥ tildeV i))) ≤
      (P.γ₂ ^ 2 / δ) * (consensusOrthProj (stackProd cX) ⬝ᵥ consensusOrthProj (stackProd cX)) +
        δ * (∑ i : Fin N, tildeV i ⬝ᵥ tildeV i) := by
    have habs :=
      abs_dotProduct_diag_kronecker_le (fun i ↦ (hr_pos i).le) hr_le hv_sum (stackProd cX)
    have hdot_eq : (stackProd cX) ⬝ᵥ ((Matrix.diagonal r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ
        stackProd tildeV) = ∑ i : Fin N, r i * (cX i ⬝ᵥ tildeV i) := by
      simp only [dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [stackProd_apply, kronecker_one_mulVec_stackProd]
      simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]; ring
    rw [hdot_eq] at habs
    have hle_abs : -(2 * P.γ₂ * (∑ i : Fin N, r i * (cX i ⬝ᵥ tildeV i))) ≤
        2 * P.γ₂ * |∑ i : Fin N, r i * (cX i ⬝ᵥ tildeV i)| := by
      have := neg_le_abs (∑ i : Fin N, r i * (cX i ⬝ᵥ tildeV i)); nlinarith [P.γ₂_pos]
    let nP := eucNorm (consensusOrthProj (stackProd cX))
    let nV := eucNorm (stackProd tildeV)
    have hmul_le : 2 * P.γ₂ * (nP * nV) ≤ (P.γ₂ ^ 2 / δ) * (nP ^ 2) + δ * (nV ^ 2) := by
      have hsq : 0 ≤ (P.γ₂ * nP - δ * nV) ^ 2 := sq_nonneg _
      have hδ_le : δ * (2 * P.γ₂ * (nP * nV)) ≤ δ * ((P.γ₂ ^ 2 / δ) * (nP ^ 2) + δ * (nV ^ 2)) := by
        rw [show δ * ((P.γ₂ ^ 2 / δ) * nP ^ 2 + δ * nV ^ 2) = P.γ₂ ^ 2 * nP ^ 2 + δ ^ 2 * nV ^ 2
          by field_simp [hδ.ne']]
        linarith
      exact le_of_mul_le_mul_left hδ_le hδ
    have hv_norm : nV ^ 2 = ∑ i : Fin N, tildeV i ⬝ᵥ tildeV i := eucNorm_stackProd_sq tildeV
    have hp_norm : nP ^ 2 = consensusOrthProj (stackProd cX) ⬝ᵥ consensusOrthProj (stackProd cX) :=
      eucNorm_sq _
    rw [hv_norm, hp_norm] at hmul_le
    exact hle_abs.trans ((mul_le_mul_of_nonneg_left habs (by linarith [P.γ₂_pos])).trans hmul_le)
  have hvv_bound : -(P.γ₂ * (∑ i : Fin N, r i * (tildeV i ⬝ᵥ tildeV i))) ≤
      -(P.γ₂ * rMin * (∑ i : Fin N, tildeV i ⬝ᵥ tildeV i)) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_right (hrMin i) (dotProduct_self_nonneg (tildeV i))
    rw [← Finset.mul_sum] at hsum; nlinarith [P.γ₂_pos]
  have hacE_cX : 2 * (∑ i : Fin N, r i * (cX i ⬝ᵥ acE i)) ≤
      (cNormSq / δ) * (∑ i : Fin N, cX i ⬝ᵥ cX i) + δ * acNormSq * (∑ i : Fin N, e i ⬝ᵥ e i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      agent_mat_dot_le (hr_pos i) (hr_le i) (hcNormSq i) (hacNormSq i) hδ (cX i) (e i)
  have hacE_v : ∑ i : Fin N, r i * (tildeV i ⬝ᵥ acE i) ≤
      (cNormSq / (4 * δ)) * (∑ i : Fin N, tildeV i ⬝ᵥ tildeV i) +
        δ * acNormSq * (∑ i : Fin N, e i ⬝ᵥ e i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h2 := agent_mat_dot_le (hr_pos i) (hr_le i) (hcNormSq i) (hacNormSq i) (δ := 2 * δ)
      (by positivity) (tildeV i) (e i)
    dsimp only [acE]
    linarith [show (cNormSq / (2 * δ) * (tildeV i ⬝ᵥ tildeV i) + 2 * δ * acNormSq *
      (e i ⬝ᵥ e i)) / 2 = (cNormSq / (4 * δ)) * (tildeV i ⬝ᵥ tildeV i) +
        δ * acNormSq * (e i ⬝ᵥ e i) by ring]
  have hgap_neg : -P.γ₁ * (∑ i : Fin N, r i * (cX i ⬝ᵥ lapX i)) ≤
      -(P.γ₁ * spectralGap A r *
        (consensusOrthProj (stackProd cX) ⬝ᵥ consensusOrthProj (stackProd cX))) := by
    nlinarith [P.γ₁_pos, hgap]
  have hsum_le :
      -2 * (∑ i : Fin N, cX i ⬝ᵥ h i) - P.γ₁ * (∑ i : Fin N, r i * (cX i ⬝ᵥ lapX i)) +
        2 * (∑ i : Fin N, r i * (cX i ⬝ᵥ acE i)) - (∑ i : Fin N, tildeV i ⬝ᵥ h i) -
        2 * P.γ₂ * (∑ i : Fin N, r i * (cX i ⬝ᵥ tildeV i)) -
        P.γ₂ * (∑ i : Fin N, r i * (tildeV i ⬝ᵥ tildeV i)) +
        (∑ i : Fin N, r i * (tildeV i ⬝ᵥ acE i)) ≤
      -(2 * mMin - (MMax ^ 2 + cNormSq) / δ) * (∑ i : Fin N, cX i ⬝ᵥ cX i) -
        (P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (4 * δ)) * (∑ i : Fin N, tildeV i ⬝ᵥ tildeV i) -
        (P.γ₁ * spectralGap A r - P.γ₂ ^ 2 / δ) *
          (consensusOrthProj (stackProd cX) ⬝ᵥ consensusOrthProj (stackProd cX)) +
        2 * δ * acNormSq * (∑ i : Fin N, e i ⬝ᵥ e i) := by
    have htot := add_le_add
      (add_le_add (add_le_add hsum_mono hgap_neg) (add_le_add hacE_cX hvh_sum))
      (add_le_add (add_le_add hcross hvv_bound) hacE_v)
    exact (le_of_eq (by ring)).trans (htot.trans_eq (by ring))
  linarith

end SharedLyapunovEnergy

section ErrorEquivalenceAndPerturbationISS

/-- Two-sided quadratic norm equivalence between `(tildeX, tildeRho)` and `(C tildeX, e)` where
`e_i = tildeX_i - Ψ_i tildeRho_i`. -/
theorem sum_tildeX_tildeRho_equiv {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (P : StateFeedbackParams sys)
    (cNormSq psiNormSq : ℝ) (hpsiNormSq_nn : 0 ≤ psiNormSq)
    (hcNormSq : ∀ i (v : Fin (n i) → ℝ), (sys.C i *ᵥ v) ⬝ᵥ (sys.C i *ᵥ v) ≤ cNormSq * (v ⬝ᵥ v))
    (hpsiNormSq : ∀ i (u : Fin q → ℝ),
      (P.Psi i *ᵥ u) ⬝ᵥ (P.Psi i *ᵥ u) ≤ psiNormSq * (u ⬝ᵥ u))
    (tildeX : ∀ i : Fin N, Fin (n i) → ℝ) (tildeRho : Fin N → Fin q → ℝ) :
    let cX : Fin N → Fin q → ℝ := fun i ↦ sys.C i *ᵥ tildeX i
    let e : ∀ i : Fin N, Fin (n i) → ℝ := fun i ↦ tildeX i - P.Psi i *ᵥ tildeRho i
    (∑ i : Fin N, tildeX i ⬝ᵥ tildeX i) + (∑ i : Fin N, tildeRho i ⬝ᵥ tildeRho i) ≤
      (2 + 4 * psiNormSq) * (∑ i : Fin N, cX i ⬝ᵥ cX i) +
        (2 + (2 + 4 * psiNormSq) * cNormSq) * (∑ i : Fin N, e i ⬝ᵥ e i) ∧
    (∑ i : Fin N, cX i ⬝ᵥ cX i) + (∑ i : Fin N, e i ⬝ᵥ e i) ≤
      (cNormSq + 2) * (∑ i : Fin N, tildeX i ⬝ᵥ tildeX i) +
        (2 * psiNormSq) * (∑ i : Fin N, tildeRho i ⬝ᵥ tildeRho i) := by
  intro cX e
  have hadd_sq : ∀ {d : ℕ} (a b : Fin d → ℝ),
      (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := fun a b ↦ by
    have h := dotProduct_self_nonneg (a - b)
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_add, add_dotProduct] at h ⊢
    rw [dotProduct_comm b a] at h ⊢; linarith
  have hsub_sq : ∀ {d : ℕ} (a b : Fin d → ℝ),
      (a - b) ⬝ᵥ (a - b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := fun a b ↦ by
    simpa only [sub_eq_add_neg, dotProduct_neg, neg_dotProduct, neg_neg] using hadd_sq a (-b)
  have hrho_le : ∀ i : Fin N,
      tildeRho i ⬝ᵥ tildeRho i ≤ 2 * (cX i ⬝ᵥ cX i) + 2 * cNormSq * (e i ⬝ᵥ e i) := fun i ↦ by
    have hrho_eq : tildeRho i = cX i - sys.C i *ᵥ e i := by
      dsimp only [cX, e]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, P.triplet_valid.outputEq i, Matrix.one_mulVec]
      abel
    have h1 := hsub_sq (cX i) (sys.C i *ᵥ e i)
    rw [← hrho_eq] at h1; linarith [hcNormSq i (e i)]
  have hx_le : ∀ i : Fin N,
      tildeX i ⬝ᵥ tildeX i ≤ 2 * (e i ⬝ᵥ e i) + 2 * psiNormSq * (tildeRho i ⬝ᵥ tildeRho i) :=
    fun i ↦ by
      have h1 := hadd_sq (e i) (P.Psi i *ᵥ tildeRho i)
      rw [show e i + P.Psi i *ᵥ tildeRho i = tildeX i by simp [e]] at h1
      linarith [hpsiNormSq i (tildeRho i)]
  constructor <;> rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib] <;> refine Finset.sum_le_sum fun i _ ↦ ?_
  · nlinarith [hx_le i, hrho_le i, hpsiNormSq_nn]
  · have hc := hcNormSq i (tildeX i)
    have he : e i ⬝ᵥ e i ≤ 2 * (tildeX i ⬝ᵥ tildeX i) +
        2 * psiNormSq * (tildeRho i ⬝ᵥ tildeRho i) := by
      linarith [hsub_sq (tildeX i) (P.Psi i *ᵥ tildeRho i), hpsiNormSq i (tildeRho i)]
    linarith

/-- Equivalence between `(‖u‖ + ‖v‖ + ‖w‖)²` and `‖u‖² + ‖v‖² + ‖w‖²`. -/
theorem sum_eucNorm_sq_le_three_mul {N : ℕ} {n : Fin N → ℕ} {q : ℕ}
    (u : ∀ i : Fin N, Fin (n i) → ℝ) (v w : Fin N → Fin q → ℝ) :
    (eucNorm (stackVec u) + eucNorm (stackProd v) + eucNorm (stackProd w)) ^ 2 ≤
      3 * ((∑ i, u i ⬝ᵥ u i) + (∑ i, v i ⬝ᵥ v i) + (∑ i, w i ⬝ᵥ w i)) ∧
    (∑ i, u i ⬝ᵥ u i) + (∑ i, v i ⬝ᵥ v i) + (∑ i, w i ⬝ᵥ w i) ≤
      (eucNorm (stackVec u) + eucNorm (stackProd v) + eucNorm (stackProd w)) ^ 2 := by
  have ha := eucNorm_nonneg (stackVec u); have hb := eucNorm_nonneg (stackProd v)
  have hc := eucNorm_nonneg (stackProd w)
  rw [← eucNorm_stackVec_sq u, ← eucNorm_stackProd_sq v, ← eucNorm_stackProd_sq w]
  exact ⟨by nlinarith [sq_nonneg (eucNorm (stackVec u) - eucNorm (stackProd v)),
      sq_nonneg (eucNorm (stackProd v) - eucNorm (stackProd w)),
      sq_nonneg (eucNorm (stackVec u) - eucNorm (stackProd w))], by nlinarith⟩

/-- Algebraic bridge converting a quadratic Lyapunov decay `V_t ≤ V_0 exp(-(eps / m_up) t)` into
a linear-in-norm exponential decay bound. -/
theorem exp_norm_sq_bridge (N₀ Nt S₀ St m₁ m₂ V₀ Vt eps m_up t : ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm_up : 0 < m_up) (hN₀ : 0 ≤ N₀)
    (hNt_le : Nt ^ 2 ≤ 3 * St) (hS₀_le : S₀ ≤ N₀ ^ 2) (hbt : m₁ * St ≤ Vt) (hb0 : V₀ ≤ m₂ * S₀)
    (hVt : Vt ≤ V₀ * Real.exp (-(eps / m_up) * t)) :
    Nt ≤ (Real.sqrt (3 * m₂ / m₁) + 1) * N₀ * Real.exp (-(eps / (2 * m_up)) * t) := by
  have hexp_nn : 0 ≤ Real.exp (-(eps / m_up) * t) := (Real.exp_pos _).le
  have hS_le : St ≤ (m₂ / m₁) * S₀ * Real.exp (-(eps / m_up) * t) :=
    ((le_div_iff₀' hm₁).mpr (hbt.trans (hVt.trans
      (mul_le_mul_of_nonneg_right hb0 hexp_nn)))).trans_eq (by ring)
  have hC_nn : 0 ≤ 3 * m₂ / m₁ := by positivity
  have hK_le : 3 * m₂ / m₁ ≤ (Real.sqrt (3 * m₂ / m₁) + 1) ^ 2 := by
    nlinarith [Real.sq_sqrt hC_nn, Real.sqrt_nonneg (3 * m₂ / m₁)]
  have hexp_sq : Real.exp (-(eps / m_up) * t) = (Real.exp (-(eps / (2 * m_up)) * t)) ^ 2 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; field_simp [hm_up.ne']
  refine le_of_sq_le_sq ?_ (by positivity)
  calc Nt ^ 2 ≤ 3 * St := hNt_le
    _ ≤ (3 * m₂ / m₁) * S₀ * Real.exp (-(eps / m_up) * t) :=
        (mul_le_mul_of_nonneg_left hS_le (by norm_num)).trans_eq (by ring)
    _ ≤ (3 * m₂ / m₁) * N₀ ^ 2 * (Real.exp (-(eps / (2 * m_up)) * t)) ^ 2 := by
        rw [← hexp_sq]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hS₀_le hC_nn) hexp_nn
    _ ≤ ((Real.sqrt (3 * m₂ / m₁) + 1) * N₀ * Real.exp (-(eps / (2 * m_up)) * t)) ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le (sq_nonneg _))
          (sq_nonneg _)).trans_eq (by ring)

/-- Universal quadratic bound for the `Z_N(t)⁻¹ - R⁻¹` perturbation contribution in `V̇`
(shared by Steps 2–3 of Theorems 1 and 2). -/
theorem pert_term_bound {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    {r d : Fin N → ℝ} {MMax η β : ℝ}
    (hr_pos : ∀ i : Fin N, 0 < r i) (hr_le : ∀ i : Fin N, r i ≤ 1)
    (hMMax : ∀ i : Fin N, M i ≤ MMax) (hη : 0 ≤ η) (hd : ∀ i : Fin N, |d i| ≤ η)
    (hβ : 0 < β) (cX tildeV : Fin N → Fin q → ℝ) :
    let gStar : Fin N → Fin q → ℝ := fun i ↦ (gradient (f i) (yStar f hCost)).ofLp
    let h : Fin N → Fin q → ℝ := fun i ↦
      (gradient (f i) (WithLp.toLp 2 (cX i + (yStar f hCost).ofLp))).ofLp - gStar i
    let pert : Fin N → Fin q → ℝ := fun i ↦ d i • (h i + gStar i)
    2 * ∑ i : Fin N, r i * (cX i ⬝ᵥ pert i) + ∑ i : Fin N, r i * (tildeV i ⬝ᵥ pert i) ≤
      (η * (1 + 2 * MMax ^ 2) + β) *
        ((∑ i : Fin N, cX i ⬝ᵥ cX i) + ∑ i : Fin N, tildeV i ⬝ᵥ tildeV i) +
      (2 * η ^ 2 / β) * ∑ i : Fin N, gStar i ⬝ᵥ gStar i := by
  intro gStar h pert
  have hpoint : ∀ i : Fin N,
      2 * (r i * (cX i ⬝ᵥ pert i)) + r i * (tildeV i ⬝ᵥ pert i) ≤
        (η * (1 + 2 * MMax ^ 2) + β) * (cX i ⬝ᵥ cX i + tildeV i ⬝ᵥ tildeV i) +
          (2 * η ^ 2 / β) * (gStar i ⬝ᵥ gStar i) := fun i ↦ by
    have hrd_abs : |r i * d i| ≤ η := by
      rw [abs_mul, abs_of_pos (hr_pos i)]
      exact (mul_le_mul_of_nonneg_right (hr_le i) (abs_nonneg _)).trans (by simpa using hd i)
    have hrd_sq : (r i * d i) ^ 2 ≤ η ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hrd_abs 2
    have hsplit : 2 * (r i * (cX i ⬝ᵥ pert i)) + r i * (tildeV i ⬝ᵥ pert i) =
        2 * (r i * d i) * (cX i ⬝ᵥ h i) + (r i * d i) * (tildeV i ⬝ᵥ h i) +
          2 * (cX i ⬝ᵥ ((r i * d i) • gStar i)) +
          tildeV i ⬝ᵥ ((r i * d i) • gStar i) := by
      dsimp only [pert]; simp only [smul_add, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    have hh_sq : h i ⬝ᵥ h i ≤ MMax ^ 2 * (cX i ⬝ᵥ cX i) := h_dot_le_MMax_sq hCost hMMax cX i
    have hcX_h : 2 * (r i * d i) * (cX i ⬝ᵥ h i) ≤
        η * (cX i ⬝ᵥ cX i + MMax ^ 2 * (cX i ⬝ᵥ cX i)) := by
      have hy := two_abs_dotProduct_le_weighted zero_lt_one (cX i) (h i)
      simp only [one_div, inv_one, one_mul] at hy
      have h1 : 2 * (r i * d i) * (cX i ⬝ᵥ h i) ≤ |r i * d i| * (2 * |cX i ⬝ᵥ h i|) := by
        have hle := le_abs_self ((r i * d i) * (cX i ⬝ᵥ h i))
        rw [abs_mul] at hle; linarith
      have h2 : |r i * d i| * (2 * |cX i ⬝ᵥ h i|) ≤ η * (cX i ⬝ᵥ cX i + h i ⬝ᵥ h i) :=
        mul_le_mul hrd_abs hy (by positivity) hη
      nlinarith [hh_sq, hη]
    have htv_h : (r i * d i) * (tildeV i ⬝ᵥ h i) ≤
        (η / 2) * (tildeV i ⬝ᵥ tildeV i + MMax ^ 2 * (cX i ⬝ᵥ cX i)) := by
      have hy := two_abs_dotProduct_le_weighted zero_lt_one (tildeV i) (h i)
      simp only [one_div, inv_one, one_mul] at hy
      have h1 : (r i * d i) * (tildeV i ⬝ᵥ h i) ≤ |r i * d i| * |tildeV i ⬝ᵥ h i| := by
        simpa only [abs_mul] using le_abs_self ((r i * d i) * (tildeV i ⬝ᵥ h i))
      have h2 : |r i * d i| * |tildeV i ⬝ᵥ h i| ≤ η * ((tildeV i ⬝ᵥ tildeV i + h i ⬝ᵥ h i) / 2) :=
        mul_le_mul hrd_abs (by linarith) (abs_nonneg _) hη
      nlinarith [hh_sq, hη]
    have hg_sq : ((r i * d i) • gStar i) ⬝ᵥ ((r i * d i) • gStar i) ≤
        η ^ 2 * (gStar i ⬝ᵥ gStar i) := by
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right hrd_sq (dotProduct_self_nonneg _)
    have hcX_g : 2 * (cX i ⬝ᵥ ((r i * d i) • gStar i)) ≤
        β * (cX i ⬝ᵥ cX i) + (η ^ 2 / β) * (gStar i ⬝ᵥ gStar i) := by
      have hy := two_abs_dotProduct_le_weighted hβ (cX i) ((r i * d i) • gStar i)
      have h1 := le_abs_self (cX i ⬝ᵥ ((r i * d i) • gStar i))
      have h2 : (1 / β) * (((r i * d i) • gStar i) ⬝ᵥ ((r i * d i) • gStar i)) ≤
          (η ^ 2 / β) * (gStar i ⬝ᵥ gStar i) :=
        (mul_le_mul_of_nonneg_left hg_sq (one_div_nonneg.mpr hβ.le)).trans_eq (by ring)
      linarith
    have htv_g : tildeV i ⬝ᵥ ((r i * d i) • gStar i) ≤
        β * (tildeV i ⬝ᵥ tildeV i) + (η ^ 2 / β) * (gStar i ⬝ᵥ gStar i) := by
      have hy := two_abs_dotProduct_le_weighted hβ (tildeV i) ((r i * d i) • gStar i)
      have h1 : tildeV i ⬝ᵥ ((r i * d i) • gStar i) ≤
          2 * |tildeV i ⬝ᵥ ((r i * d i) • gStar i)| := by
        linarith [le_abs_self (tildeV i ⬝ᵥ ((r i * d i) • gStar i)),
          abs_nonneg (tildeV i ⬝ᵥ ((r i * d i) • gStar i))]
      have h2 : (1 / β) * (((r i * d i) • gStar i) ⬝ᵥ ((r i * d i) • gStar i)) ≤
          (η ^ 2 / β) * (gStar i ⬝ᵥ gStar i) :=
        (mul_le_mul_of_nonneg_left hg_sq (one_div_nonneg.mpr hβ.le)).trans_eq (by ring)
      linarith
    have hc_nn := dotProduct_self_nonneg (cX i)
    have hv_nn := dotProduct_self_nonneg (tildeV i)
    have hη_mc : 0 ≤ η * (MMax ^ 2 * (cX i ⬝ᵥ cX i)) :=
      mul_nonneg hη (mul_nonneg (sq_nonneg MMax) hc_nn)
    have hη_v : 0 ≤ η * (tildeV i ⬝ᵥ tildeV i) := mul_nonneg hη hv_nn
    rw [hsplit]
    linarith [hcX_h, htv_h, hcX_g, htv_g, hη_mc, hη_v,
      show (η * (1 + 2 * MMax ^ 2) + β) * (cX i ⬝ᵥ cX i + tildeV i ⬝ᵥ tildeV i) +
          (2 * η ^ 2 / β) * (gStar i ⬝ᵥ gStar i) =
        η * (cX i ⬝ᵥ cX i + MMax ^ 2 * (cX i ⬝ᵥ cX i)) +
          (η / 2) * (tildeV i ⬝ᵥ tildeV i + MMax ^ 2 * (cX i ⬝ᵥ cX i)) +
          (β * (cX i ⬝ᵥ cX i) + (η ^ 2 / β) * (gStar i ⬝ᵥ gStar i)) +
          (β * (tildeV i ⬝ᵥ tildeV i) + (η ^ 2 / β) * (gStar i ⬝ᵥ gStar i)) +
          (η / 2) * (MMax ^ 2 * (cX i ⬝ᵥ cX i)) + (η / 2) * (tildeV i ⬝ᵥ tildeV i) +
          2 * (η * (MMax ^ 2 * (tildeV i ⬝ᵥ tildeV i))) by ring,
      mul_nonneg hη (mul_nonneg (sq_nonneg MMax) hv_nn)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ hpoint i

/-- Shared tail-ISS exponential decay closure for composite Lyapunov energies driven by the
exponentially decaying estimator mismatch `(r_i)⁻¹ - (z_i^i(t))⁻¹`. The resulting decay rate
`lam = min (eps / (4 * m_up)) α_Z > 0` is independent of initial conditions. -/
theorem pert_iss_exp_decay {N q : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A)
    {MMax C_Z α_Z m_low m_up eps : ℝ}
    (hMMax : ∀ i : Fin N, M i ≤ MMax)
    (hCZ : 0 < C_Z) (hαZ : 0 < α_Z) (hm_low : 0 < m_low) (hm_up : 0 < m_up) (heps : 0 < eps)
    {z : ℝ → Fin N → Fin N → ℝ}
    (hz_bound : ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
      |(leftEigenvector A i)⁻¹ - (z t i i)⁻¹| ≤ C_Z * Real.exp (-α_Z * t))
    {cX tildeV : ℝ → Fin N → Fin q → ℝ} {S V V' : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ici 0))
    (hV_bounds : ∀ t ∈ Ici (0 : ℝ), m_low * S t ≤ V t ∧ V t ≤ m_up * S t)
    (hS_ge : ∀ t ∈ Ici (0 : ℝ),
      (∑ i : Fin N, cX t i ⬝ᵥ cX t i) + (∑ i : Fin N, tildeV t i ⬝ᵥ tildeV t i) ≤ S t)
    (hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici 0) t)
    (hV'_le : ∀ t ∈ Ici (0 : ℝ),
      have := hG.nonempty_agents
      let pert : Fin N → Fin q → ℝ := fun i ↦
        ((leftEigenvector A i)⁻¹ - (z t i i)⁻¹) •
          (((gradient (f i) (WithLp.toLp 2 (cX t i + (yStar f hCost).ofLp))).ofLp -
            (gradient (f i) (yStar f hCost)).ofLp) + (gradient (f i) (yStar f hCost)).ofLp)
      V' t ≤ -eps * S t +
        (2 * ∑ i : Fin N, leftEigenvector A i * (cX t i ⬝ᵥ pert i) +
          ∑ i : Fin N, leftEigenvector A i * (tildeV t i ⬝ᵥ pert i))) :
    let lam := min (eps / (4 * m_up)) α_Z
    ∃ K_V > (0 : ℝ), ∀ t ≥ (0 : ℝ), V t ≤ K_V * Real.exp (-lam * t) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro lam
  let r := leftEigenvector A
  have hr_pos := leftEigenvector_pos hG
  have hr_le := leftEigenvector_le_one hG
  let gStarSq : ℝ := ∑ i : Fin N,
    (gradient (f i) (yStar f hCost)).ofLp ⬝ᵥ (gradient (f i) (yStar f hCost)).ofLp
  have hgStarSq_nn : 0 ≤ gStarSq := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
  have hS_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ S t := fun t ht ↦
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)).trans (hS_ge t ht)
  have hV_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t := fun t ht ↦
    (mul_nonneg hm_low.le (hS_nn t ht)).trans (hV_bounds t ht).1
  let c0_num : ℝ := C_Z * (1 + 2 * MMax ^ 2) + 1
  let c_0 : ℝ := c0_num / m_low
  let d_0 : ℝ := 2 * C_Z ^ 2 * gStarSq
  let μ : ℝ := eps / (2 * m_up)
  let A_iss : ℝ := 8 * C_Z ^ 2 * gStarSq / eps
  have hlim : Tendsto (fun t : ℝ ↦ C_Z * (1 + 2 * MMax ^ 2) * Real.exp (-α_Z * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hαZ) tendsto_id)).const_mul
        (C_Z * (1 + 2 * MMax ^ 2))
  obtain ⟨T_raw, hT_raw⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by positivity :
    0 < eps / 4)))
  let T₀ : ℝ := max T_raw 0
  have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
  have hpre : ∀ t ∈ Ico 0 T₀, V' t ≤ c_0 * V t + d_0 := fun t ht ↦ by
    have hd_bd : ∀ i : Fin N, |(r i)⁻¹ - (z t i i)⁻¹| ≤ C_Z := fun i ↦
      (hz_bound t ht.1 i).trans (mul_le_of_le_one_right hCZ.le
        (Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hαZ])))
    have hpt := pert_term_bound hCost hr_pos hr_le hMMax hCZ.le hd_bd zero_lt_one (cX t) (tildeV t)
    dsimp only at hpt
    have hV' := hV'_le t ht.1; dsimp only at hV'
    have hS_le_V : S t ≤ V t / m_low := (le_div_iff₀' hm_low).mpr (hV_bounds t ht.1).1
    have hcoeff_nn : 0 ≤ c0_num := by dsimp only [c0_num]; positivity
    have hmul : c0_num * S t ≤ c_0 * V t :=
      (mul_le_mul_of_nonneg_left hS_le_V hcoeff_nn).trans_eq (by dsimp only [c_0]; ring)
    have hsum_le : c0_num * ((∑ i, cX t i ⬝ᵥ cX t i) + ∑ i, tildeV t i ⬝ᵥ tildeV t i) ≤
        c0_num * S t := mul_le_mul_of_nonneg_left (hS_ge t ht.1) hcoeff_nn
    have hneg_eps : -eps * S t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hS_nn t ht.1)
    have hd0_eq : 2 * C_Z ^ 2 / 1 * gStarSq = d_0 := by dsimp only [d_0]; ring
    dsimp only [gStarSq] at hd0_eq
    linarith
  have htail : ∀ t ∈ Ici T₀, V' t ≤ -μ * V t + A_iss * Real.exp (-2 * α_Z * t) := fun t ht ↦ by
    have ht0 : 0 ≤ t := hT₀_nn.trans ht
    let η : ℝ := C_Z * Real.exp (-α_Z * t)
    have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
    have hpt := pert_term_bound hCost hr_pos hr_le hMMax hη_nn (hz_bound t ht0)
      (by positivity : 0 < eps / 4) (cX t) (tildeV t)
    dsimp only at hpt
    have hV' := hV'_le t ht0; dsimp only at hV'
    have hsmall : η * (1 + 2 * MMax ^ 2) ≤ eps / 4 := by
      have h1 := (hT_raw t ((le_max_left T_raw 0).trans ht)).le
      dsimp only [η]; linarith
    have hS_nn_sum : 0 ≤ (∑ i, cX t i ⬝ᵥ cX t i) + ∑ i, tildeV t i ⬝ᵥ tildeV t i :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)
    have h1 : (η * (1 + 2 * MMax ^ 2) + eps / 4) *
        ((∑ i, cX t i ⬝ᵥ cX t i) + ∑ i, tildeV t i ⬝ᵥ tildeV t i) ≤ (eps / 2) * S t :=
      (mul_le_mul_of_nonneg_right (by linarith) hS_nn_sum).trans
        (mul_le_mul_of_nonneg_left (hS_ge t ht0) (by positivity))
    have hV_div : -(eps / 2) * S t ≤ -μ * V t := by
      have hdiv : V t / m_up ≤ S t :=
        (div_le_iff₀ hm_up).mpr ((hV_bounds t ht0).2.trans_eq (mul_comm m_up (S t)))
      exact (mul_le_mul_of_nonpos_left hdiv (by linarith)).trans_eq (by dsimp only [μ]; ring)
    have hexp_sq : 2 * η ^ 2 / (eps / 4) * gStarSq = A_iss * Real.exp (-2 * α_Z * t) := by
      have hsq : Real.exp (-α_Z * t) ^ 2 = Real.exp (-2 * α_Z * t) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; ring
      dsimp only [η, A_iss]; rw [mul_pow, hsq]; field_simp [heps.ne']; ring
    dsimp only [gStarSq] at hexp_sq
    linarith
  have hdec := iss_quadratic_exp_decay_tail hT₀_nn (by dsimp only [d_0]; positivity)
    (by dsimp only [μ]; positivity) (by dsimp only [A_iss]; positivity) hαZ hV_cont hV_nn hVd
    hpre htail
  have hlam_eq : min (μ / 2) α_Z = lam := by dsimp only [μ, lam]; congr 1; ring
  rw [hlam_eq] at hdec
  let c₁ := max c_0 1
  let B₀ := (V 0 + d_0 / c₁) * Real.exp (c₁ * T₀)
  let K_raw := (B₀ + A_iss / (2 * α_Z - lam)) * Real.exp (lam * T₀)
  have hlam_le_α : lam ≤ α_Z := min_le_right _ _
  have hden : 0 < 2 * α_Z - lam := by linarith
  have hc₁ : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_nn : 0 ≤ K_raw := by
    have hV0 := hV_nn 0 (le_refl 0)
    have hd0_nn : 0 ≤ d_0 := by dsimp only [d_0]; positivity
    have hA_nn : 0 ≤ A_iss := by dsimp only [A_iss]; positivity
    dsimp only [K_raw, B₀]; positivity
  refine ⟨K_raw + 1, by linarith, fun t ht ↦ ?_⟩
  exact (hdec t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

end ErrorEquivalenceAndPerturbationISS

end Papers.arxiv_2111_08471
