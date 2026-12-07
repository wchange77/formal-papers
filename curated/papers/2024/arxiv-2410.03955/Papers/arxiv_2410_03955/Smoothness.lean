module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Li, Wendi Yu, Yao Yao, Wei Tong,
   Yingbin Liang, Qihang Lin, Tianbao Yang, "A Retention-Centric Framework for Continual
   Learning with Guaranteed Model Developmental Safety", arXiv:2410.03955 (v1),
   https://arxiv.org/abs/2410.03955. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2410_03955.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Regularity Assumptions, Polyak--Łojasiewicz Equivalence, and Objective Smoothness

This module formalizes the regularity assumptions on the compositional contrastive scores and
retention constraints, the equivalence between the Jacobian regularity condition and the
canonical `TauCeti.IsPolyakLojasiewicz` inequality on the quadratic penalty `H`, and exact Fréchet
gradients and `TauCeti.HasLipschitzGrad` smoothness bounds for `F`, `H`, and `Φ = F + H` from
`arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.ScoreSmoothBounded`,
  `Papers.arxiv_2410_03955.ConstraintSmoothBounded`: Lipschitz, smoothness, and range regularity
  predicates for the inner score functions `(g₁, g₂)` and retention constraints `h`.
* `Papers.arxiv_2410_03955.compositionalGrad`, `Papers.arxiv_2410_03955.quadPenaltyGrad`,
  `Papers.arxiv_2410_03955.penalizedGrad`: exact Riesz gradients of `F`, `H`, and `Φ = F + H`.
* `Papers.arxiv_2410_03955.jacobian_full_rank_iff_polyak_lojasiewicz`,
  `Papers.arxiv_2410_03955.isPolyakLojasiewicz_quadPenaltyTerm_iff_jacobian_full_rank`,
  `Papers.arxiv_2410_03955.isPolyakLojasiewicz_quadPenaltyTerm_of_jacobian_full_rank`:
  pointwise and global `TauCeti.IsPolyakLojasiewicz` equivalences for the Jacobian regularity
  condition $\|\nabla \mathbf{h}(w)[\mathbf{h}(w)]_+\| \ge \delta \|[\mathbf{h}(w)]_+\|$.
* `Papers.arxiv_2410_03955.hasLipschitzGrad_compositionalObj`,
  `Papers.arxiv_2410_03955.compositionalObj_abs_and_grad_le`,
  `Papers.arxiv_2410_03955.hasLipschitzGrad_quadPenaltyTerm`,
  `Papers.arxiv_2410_03955.hasLipschitzGrad_penalizedObjective`: smoothness and uniform
  value/gradient bounds for `F`, `H`, and `Φ`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * `\label{assumption1}`, and the Remark on
    Polyak--Łojasiewicz equivalence (lines 801--817, 1650--1654): `ScoreSmoothBounded`,
    `ConstraintSmoothBounded`, `jacobian_full_rank_iff_polyak_lojasiewicz`,
    `isPolyakLojasiewicz_quadPenaltyTerm_iff_jacobian_full_rank`,
    `isPolyakLojasiewicz_quadPenaltyTerm_of_jacobian_full_rank`,
    `hasLipschitzGrad_compositionalObj`, `compositionalObj_abs_and_grad_le`,
    `hasLipschitzGrad_quadPenaltyTerm`, `hasLipschitzGrad_penalizedObjective`.

## Formalization notes

* Smoothness of `quadPenaltyTerm` requires a uniform bound `C_h` on `max (h k w) 0` (explicit in
  `ConstraintSmoothBounded`); see `Papers/arxiv_2410_03955/README.md`.
-/

public section

namespace Papers.arxiv_2410_03955

open Real
open scoped InnerProductSpace

section SmoothnessAndAssumptions

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Norm bound `‖u‖ ≤ L` deduced from Fréchet differentiability with Riesz gradient `u` at `w` and
global `L`-Lipschitz continuity of `φ`. -/
theorem norm_grad_le_of_hasFDerivAt_lipschitz {φ : W → ℝ} {u : W} {w : W} {L : ℝ} (hL : 0 ≤ L)
    (hd : HasFDerivAt φ (innerSL ℝ u) w) (hlip : ∀ x y : W, |φ x - φ y| ≤ L * ‖x - y‖) :
    ‖u‖ ≤ L := by
  by_cases hu : u = 0
  · simp [hu, hL]
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hcont : Continuous (fun t : ℝ ↦ w + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim_w : Filter.Tendsto (fun t : ℝ ↦ w + t • u) (nhdsWithin 0 (Set.Ioi 0)) (nhds w) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htend := (hasFDerivAt_iff_tendsto.mp hd).comp hlim_w
    have hsub : ‖u‖ - L ≤ 0 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Function.comp_apply, add_sub_cancel_left, innerSL_apply_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]
      have h1 : |φ (w + t • u) - φ w| ≤ L * (t * ‖u‖) := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_assoc] using hlip (w + t • u) w
      have h2 : t * ‖u‖ ^ 2 - |φ (w + t • u) - φ w| ≤
          |φ (w + t • u) - φ w - t * ‖u‖ ^ 2| := by
        linarith [neg_abs_le (φ (w + t • u) - φ w - t * ‖u‖ ^ 2),
          le_abs_self (φ (w + t • u) - φ w)]
      have htu : 0 < t * ‖u‖ := mul_pos ht hpos
      rw [← div_eq_inv_mul, le_div_iff₀ htu]
      nlinarith
    linarith

/-- Smoothness and positive-range regularity for a pair of inner score functions `(g₁, g₂)`:
`L_g`-Lipschitz continuity, `L_dg`-smoothness, and range `[c_g, C_g]` with `0 < c_g`. -/
def ScoreSmoothBounded {n₀ : ℕ} (L_g L_dg c_g C_g : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) : Prop :=
  0 ≤ L_g ∧ 0 < c_g ∧ c_g ≤ C_g ∧
  (∀ i w w', |g₁ i w - g₁ i w'| ≤ L_g * ‖w - w'‖) ∧
  (∀ i w w', |g₂ i w - g₂ i w'| ≤ L_g * ‖w - w'‖) ∧
  (∀ i, TauCeti.HasLipschitzGrad L_dg (g₁ i) (gradG₁ i)) ∧
  (∀ i, TauCeti.HasLipschitzGrad L_dg (g₂ i) (gradG₂ i)) ∧
  (∀ i w, c_g ≤ g₁ i w ∧ g₁ i w ≤ C_g) ∧
  (∀ i w, c_g ≤ g₂ i w ∧ g₂ i w ≤ C_g)

theorem scoreSmoothBounded_def {n₀ : ℕ} (L_g L_dg c_g C_g : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) :
    ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂ =
      (0 ≤ L_g ∧ 0 < c_g ∧ c_g ≤ C_g ∧
      (∀ i w w', |g₁ i w - g₁ i w'| ≤ L_g * ‖w - w'‖) ∧
      (∀ i w w', |g₂ i w - g₂ i w'| ≤ L_g * ‖w - w'‖) ∧
      (∀ i, TauCeti.HasLipschitzGrad L_dg (g₁ i) (gradG₁ i)) ∧
      (∀ i, TauCeti.HasLipschitzGrad L_dg (g₂ i) (gradG₂ i)) ∧
      (∀ i w, c_g ≤ g₁ i w ∧ g₁ i w ≤ C_g) ∧
      (∀ i w, c_g ≤ g₂ i w ∧ g₂ i w ≤ C_g)) := by rfl

/-- Smoothness, Lipschitz continuity, and boundedness of retention constraint functions `h_k`:
`L_h`-Lipschitz continuity, `L_dh`-smoothness, and uniform bound `|h_k(w)| ≤ C_h`. -/
def ConstraintSmoothBounded {m : ℕ} (L_h L_dh C_h : ℝ) (h : Fin m → W → ℝ)
    (gradH : Fin m → W → W) : Prop :=
  0 ≤ L_h ∧ 0 ≤ C_h ∧
  (∀ k w w', |h k w - h k w'| ≤ L_h * ‖w - w'‖) ∧
  (∀ k, TauCeti.HasLipschitzGrad L_dh (h k) (gradH k)) ∧
  (∀ k w, |h k w| ≤ C_h)

theorem constraintSmoothBounded_def {m : ℕ} (L_h L_dh C_h : ℝ) (h : Fin m → W → ℝ)
    (gradH : Fin m → W → W) :
    ConstraintSmoothBounded L_h L_dh C_h h gradH =
      (0 ≤ L_h ∧ 0 ≤ C_h ∧
      (∀ k w w', |h k w - h k w'| ≤ L_h * ‖w - w'‖) ∧
      (∀ k, TauCeti.HasLipschitzGrad L_dh (h k) (gradH k)) ∧
      (∀ k w, |h k w| ≤ C_h)) := by rfl

/-- Exact Riesz gradient of `compositionalObj`:
$\nabla F(w) = \frac{\tau}{n_0} \sum_{i=1}^{n_0}
\left(\frac{\nabla g_{1i}(w)}{g_{1i}(w)} + \frac{\nabla g_{2i}(w)}{g_{2i}(w)}\right)$. -/
noncomputable def compositionalGrad {n₀ : ℕ} (τ : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) (w : W) : W :=
  (n₀ : ℝ)⁻¹ • ∑ i : Fin n₀,
    ((τ / g₁ i w) • gradG₁ i w + (τ / g₂ i w) • gradG₂ i w)

theorem compositionalGrad_def {n₀ : ℕ} (τ : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) :
    compositionalGrad τ g₁ g₂ gradG₁ gradG₂ = fun w ↦
      (n₀ : ℝ)⁻¹ • ∑ i : Fin n₀,
        ((τ / g₁ i w) • gradG₁ i w + (τ / g₂ i w) • gradG₂ i w) := by rfl

@[simp]
theorem compositionalGrad_apply {n₀ : ℕ} (τ : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) (w : W) :
    compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w =
      (n₀ : ℝ)⁻¹ • ∑ i : Fin n₀,
        ((τ / g₁ i w) • gradG₁ i w + (τ / g₂ i w) • gradG₂ i w) := by rfl

/-- Exact Riesz gradient of `quadPenaltyTerm`:
$\nabla H(w) = \frac{\beta}{m} \sum_{k=1}^m [h_k(w)]_+ \nabla h_k(w)$. -/
noncomputable def quadPenaltyGrad {m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (gradH : Fin m → W → W)
    (w : W) : W :=
  (β / (m : ℝ)) • jacobianLinComb gradH w (fun k ↦ max (h k w) 0)

theorem quadPenaltyGrad_def {m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (gradH : Fin m → W → W) :
    quadPenaltyGrad β h gradH =
      fun w ↦ (β / (m : ℝ)) • jacobianLinComb gradH w (fun k ↦ max (h k w) 0) := by rfl

@[simp]
theorem quadPenaltyGrad_apply {m : ℕ} (β : ℝ) (h : Fin m → W → ℝ) (gradH : Fin m → W → W)
    (w : W) :
    quadPenaltyGrad β h gradH w =
      (β / (m : ℝ)) • jacobianLinComb gradH w (fun k ↦ max (h k w) 0) := by rfl

/-- Exact Riesz gradient of `penalizedObjective`: $\nabla \Phi(w) = \nabla F(w) + \nabla H(w)$. -/
noncomputable def penalizedGrad {n₀ m : ℕ} (τ β : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) (h : Fin m → W → ℝ) (gradH : Fin m → W → W) (w : W) : W :=
  compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w + quadPenaltyGrad β h gradH w

theorem penalizedGrad_def {n₀ m : ℕ} (τ β : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) (h : Fin m → W → ℝ) (gradH : Fin m → W → W) :
    penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH =
      fun w ↦ compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w + quadPenaltyGrad β h gradH w := by rfl

@[simp]
theorem penalizedGrad_apply {n₀ m : ℕ} (τ β : ℝ) (g₁ g₂ : Fin n₀ → W → ℝ)
    (gradG₁ gradG₂ : Fin n₀ → W → W) (h : Fin m → W → ℝ) (gradH : Fin m → W → W) (w : W) :
    penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH w =
      compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w + quadPenaltyGrad β h gradH w := by rfl

/-- Equivalence between the Jacobian regularity condition
$\|\nabla \mathbf{h}(w)[\mathbf{h}(w)]_+\| \ge \delta \|[\mathbf{h}(w)]_+\|$ and the
Polyak--Łojasiewicz inequality $\|\nabla H(w)\|^2 \ge \frac{2 \delta^2 \beta}{m} H(w)$. -/
theorem jacobian_full_rank_iff_polyak_lojasiewicz {m : ℕ} (hm : 0 < m) {β δ : ℝ} (hβ : 0 < β)
    (hδ : 0 ≤ δ) (h : Fin m → W → ℝ) (gradH : Fin m → W → W) (w : W) :
    δ * ‖posPartVec (fun k ↦ h k w)‖ ≤
        ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖ ↔
      (2 * δ ^ 2 * β / (m : ℝ)) * quadPenaltyTerm β h w ≤
        ‖quadPenaltyGrad β h gradH w‖ ^ 2 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hscale : 0 < (β / (m : ℝ)) ^ 2 := by positivity
  rw [quadPenaltyTerm_eq_norm_posPartVec_sq, quadPenaltyGrad_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hβ hmR), mul_pow]
  have hrhs : (2 * δ ^ 2 * β / (m : ℝ)) * (β / (2 * (m : ℝ)) * ‖posPartVec (fun k ↦ h k w)‖ ^ 2) =
      (β / (m : ℝ)) ^ 2 * (δ * ‖posPartVec (fun k ↦ h k w)‖) ^ 2 := by
    field_simp
  rw [hrhs, mul_le_mul_iff_right₀ hscale]
  exact ⟨fun hle ↦ pow_le_pow_left₀ (by positivity) hle 2,
    fun hsq ↦ nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by nlinarith)⟩

/-- Global equivalence between the Jacobian regularity condition and the canonical
Polyak--Łojasiewicz inequality `TauCeti.IsPolyakLojasiewicz` for `quadPenaltyTerm`:
$\forall w, \|\nabla \mathbf{h}(w)[\mathbf{h}(w)]_+\| \ge \delta \|[\mathbf{h}(w)]_+\|$ holds if
and only if `H` satisfies `TauCeti.IsPolyakLojasiewicz` with constant $\delta^2 \beta / m$ and
optimal value `0`. -/
theorem isPolyakLojasiewicz_quadPenaltyTerm_iff_jacobian_full_rank {m : ℕ} (hm : 0 < m)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (h : Fin m → W → ℝ) (gradH : Fin m → W → W) :
    (∀ w : W, δ * ‖posPartVec (fun k ↦ h k w)‖ ≤
        ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) ↔
      TauCeti.IsPolyakLojasiewicz (δ ^ 2 * β / (m : ℝ)) 0 (quadPenaltyTerm β h)
        (quadPenaltyGrad β h gradH) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hμ : 0 < δ ^ 2 * β / (m : ℝ) := div_pos (mul_pos (sq_pos_of_pos hδ) hβ) hmR
  have hcoeff : 2 * (δ ^ 2 * β / (m : ℝ)) = 2 * δ ^ 2 * β / (m : ℝ) := by ring
  rw [TauCeti.isPolyakLojasiewicz_iff]
  constructor
  · intro hfull
    refine ⟨hμ, fun w ↦ ⟨quadPenaltyTerm_nonneg hβ.le h w, ?_⟩⟩
    rw [sub_zero, hcoeff]
    exact (jacobian_full_rank_iff_polyak_lojasiewicz hm hβ hδ.le h gradH w).mp (hfull w)
  · rintro ⟨_, hpl⟩ w
    refine (jacobian_full_rank_iff_polyak_lojasiewicz hm hβ hδ.le h gradH w).mpr ?_
    have hw := (hpl w).2
    rwa [sub_zero, hcoeff] at hw

/-- Canonical `TauCeti.IsPolyakLojasiewicz` inequality for `quadPenaltyTerm` with parameter
$\delta^2 \beta / m$ and minimum value `0` under the global Jacobian regularity condition. -/
theorem isPolyakLojasiewicz_quadPenaltyTerm_of_jacobian_full_rank {m : ℕ} (hm : 0 < m)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hfull : ∀ w : W, δ * ‖posPartVec (fun k ↦ h k w)‖ ≤
      ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) :
    TauCeti.IsPolyakLojasiewicz (δ ^ 2 * β / (m : ℝ)) 0 (quadPenaltyTerm β h)
      (quadPenaltyGrad β h gradH) :=
  (isPolyakLojasiewicz_quadPenaltyTerm_iff_jacobian_full_rank hm hβ hδ h gradH).mp hfull

/-- Lipschitz bound for the outer derivative $u \mapsto \tau / u$ on $[c_g, \infty)$:
$|\tau / u - \tau / v| \le (\tau / c_g^2) |u - v|$. -/
theorem abs_tau_div_sub_le {τ c_g u v : ℝ} (hτ : 0 ≤ τ) (hc : 0 < c_g) (hu : c_g ≤ u)
    (hv : c_g ≤ v) : |τ / u - τ / v| ≤ (τ / c_g ^ 2) * |u - v| := by
  have hu0 : 0 < u := hc.trans_le hu
  have hv0 : 0 < v := hc.trans_le hv
  have hprod : c_g ^ 2 ≤ u * v := by nlinarith
  have hrew : τ / u - τ / v = τ * (v - u) / (u * v) := by field_simp
  rw [hrew, abs_div, abs_mul, abs_of_nonneg hτ, abs_sub_comm, abs_of_pos (mul_pos hu0 hv0),
    div_eq_mul_inv, mul_right_comm]
  have hinv : (u * v)⁻¹ ≤ (c_g ^ 2)⁻¹ := inv_anti₀ (by positivity) hprod
  calc τ * (u * v)⁻¹ * |u - v|
      ≤ τ * (c_g ^ 2)⁻¹ * |u - v| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hτ) (abs_nonneg _)
    _ = (τ / c_g ^ 2) * |u - v| := by rw [div_eq_mul_inv]

private lemma hasLipschitzGrad_tau_log_comp {τ L_g L_dg c_g C_g : ℝ} {g : W → ℝ} {gradG : W → W}
    (hτ : 0 ≤ τ) (hL_g : 0 ≤ L_g) (hc : 0 < c_g)
    (hlip : ∀ w w', |g w - g w'| ≤ L_g * ‖w - w'‖)
    (hsmooth : TauCeti.HasLipschitzGrad L_dg g gradG)
    (hbdd : ∀ w, c_g ≤ g w ∧ g w ≤ C_g) :
    TauCeti.HasLipschitzGrad (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2)
      (fun w ↦ τ * Real.log (g w)) (fun w ↦ (τ / g w) • gradG w) := by
  have hL_dg : 0 ≤ L_dg := hsmooth.nonneg
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by positivity, fun w ↦ ?_, fun w w' ↦ ?_⟩
  · have hgw : g w ≠ 0 := (hc.trans_le (hbdd w).1).ne'
    have hlog : HasDerivAt (fun t : ℝ ↦ τ * Real.log t) (τ / g w) (g w) := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hgw).const_mul τ
    have hcomp := hlog.comp_hasFDerivAt w (hsmooth.hasFDerivAt w)
    have hfun : ((fun t : ℝ ↦ τ * Real.log t) ∘ g) = fun x ↦ τ * Real.log (g x) := rfl
    rw [hfun] at hcomp
    refine hcomp.congr_fderiv ?_
    ext v
    simp
  · have hnorm' : ‖gradG w'‖ ≤ L_g :=
      norm_grad_le_of_hasFDerivAt_lipschitz hL_g (hsmooth.hasFDerivAt w') hlip
    have hsplit : (τ / g w) • gradG w - (τ / g w') • gradG w' =
        (τ / g w) • (gradG w - gradG w') + (τ / g w - τ / g w') • gradG w' := by
      rw [smul_sub, sub_smul]; abel
    have htau_le : |τ / g w| ≤ τ / c_g := by
      rw [abs_of_nonneg (div_nonneg hτ (hc.trans_le (hbdd w).1).le)]
      exact div_le_div_of_nonneg_left hτ hc (hbdd w).1
    calc ‖(τ / g w) • gradG w - (τ / g w') • gradG w'‖
        = ‖(τ / g w) • (gradG w - gradG w') + (τ / g w - τ / g w') • gradG w'‖ := by rw [hsplit]
      _ ≤ ‖(τ / g w) • (gradG w - gradG w')‖ + ‖(τ / g w - τ / g w') • gradG w'‖ :=
          norm_add_le _ _
      _ = |τ / g w| * ‖gradG w - gradG w'‖ + |τ / g w - τ / g w'| * ‖gradG w'‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (τ / c_g) * (L_dg * ‖w - w'‖) +
            ((τ / c_g ^ 2) * (L_g * ‖w - w'‖)) * L_g := by
          refine add_le_add (mul_le_mul htau_le (hsmooth.lipschitz w w') (norm_nonneg _)
            (by positivity)) ?_
          have hdf : |τ / g w - τ / g w'| ≤ (τ / c_g ^ 2) * (L_g * ‖w - w'‖) :=
            (abs_tau_div_sub_le hτ hc (hbdd w).1 (hbdd w').1).trans
              (mul_le_mul_of_nonneg_left (hlip w w') (by positivity))
          exact mul_le_mul hdf hnorm' (norm_nonneg _) (by positivity)
      _ = (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2) * ‖w - w'‖ := by ring

/-- Smoothness of `compositionalObj` with constant
$L_F = 2 (L_{\nabla g} (\tau / c_g) + (\tau / c_g^2) L_g^2)$. -/
theorem hasLipschitzGrad_compositionalObj {n₀ : ℕ} (hn₀ : 0 < n₀) {τ L_g L_dg c_g C_g : ℝ}
    (hτ : 0 ≤ τ) {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    (hreg : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂) :
    TauCeti.HasLipschitzGrad (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2))
      (compositionalObj τ g₁ g₂) (compositionalGrad τ g₁ g₂ gradG₁ gradG₂) := by
  rcases hreg with ⟨hL_g, hc_g, _, hlip₁, hlip₂, hsm₁, hsm₂, hbdd₁, hbdd₂⟩
  let L₁ := L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2
  have h1 : ∀ i : Fin n₀, TauCeti.HasLipschitzGrad L₁ (fun w ↦ τ * Real.log (g₁ i w))
      (fun w ↦ (τ / g₁ i w) • gradG₁ i w) :=
    fun i ↦ hasLipschitzGrad_tau_log_comp hτ hL_g hc_g (hlip₁ i) (hsm₁ i) (hbdd₁ i)
  have h2 : ∀ i : Fin n₀, TauCeti.HasLipschitzGrad L₁ (fun w ↦ τ * Real.log (g₂ i w))
      (fun w ↦ (τ / g₂ i w) • gradG₂ i w) :=
    fun i ↦ hasLipschitzGrad_tau_log_comp hτ hL_g hc_g (hlip₂ i) (hsm₂ i) (hbdd₂ i)
  have hL₁ : 0 ≤ L₁ := (h1 ⟨0, hn₀⟩).nonneg
  have hn₀R : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by positivity, fun w ↦ ?_, fun w w' ↦ ?_⟩
  · have hsum : HasFDerivAt
        (fun x ↦ ∑ i : Fin n₀, (τ * Real.log (g₁ i x) + τ * Real.log (g₂ i x)))
        (∑ i : Fin n₀, (innerSL ℝ ((τ / g₁ i w) • gradG₁ i w) +
          innerSL ℝ ((τ / g₂ i w) • gradG₂ i w))) w := by
      have hs := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        ((h1 i).hasFDerivAt w).add ((h2 i).hasFDerivAt w)
      have hfn : (∑ i : Fin n₀, ((fun x ↦ τ * Real.log (g₁ i x)) +
          (fun x ↦ τ * Real.log (g₂ i x)))) =
          fun x ↦ ∑ i : Fin n₀, (τ * Real.log (g₁ i x) + τ * Real.log (g₂ i x)) := by
        ext x; simp
      rwa [hfn] at hs
    have hmul := hsum.const_mul (n₀ : ℝ)⁻¹
    have hfn2 : (fun y ↦ (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀,
        (τ * Real.log (g₁ i y) + τ * Real.log (g₂ i y))) = compositionalObj τ g₁ g₂ := by
      ext y; simp
    rw [hfn2] at hmul
    refine hmul.congr_fderiv ?_
    ext v
    simp [compositionalGrad_apply, Finset.mul_sum]
  · rw [compositionalGrad_apply, compositionalGrad_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn₀R), ← Finset.sum_sub_distrib]
    calc (n₀ : ℝ)⁻¹ * ‖∑ i : Fin n₀, (((τ / g₁ i w) • gradG₁ i w + (τ / g₂ i w) • gradG₂ i w) -
            ((τ / g₁ i w') • gradG₁ i w' + (τ / g₂ i w') • gradG₂ i w'))‖
        ≤ (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, ‖((τ / g₁ i w) • gradG₁ i w - (τ / g₁ i w') • gradG₁ i w') +
            ((τ / g₂ i w) • gradG₂ i w - (τ / g₂ i w') • gradG₂ i w')‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
          exact le_of_eq (congr_arg Norm.norm (by abel))
      _ ≤ (n₀ : ℝ)⁻¹ * ∑ _ : Fin n₀, (2 * L₁ * ‖w - w'‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          exact (norm_add_le _ _).trans (by linarith [(h1 i).lipschitz w w', (h2 i).lipschitz w w'])
      _ = 2 * L₁ * ‖w - w'‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn₀R.ne']

/-- Uniform value bound $|F(w)| \le \max(\tau |\log(c_g^2)|, \tau |\log(C_g^2)|)$ and gradient
norm bound $\|\nabla F(w)\| \le 2 (\tau / c_g) L_g$ under `ScoreSmoothBounded`. -/
theorem compositionalObj_abs_and_grad_le {n₀ : ℕ} (hn₀ : 0 < n₀) {τ L_g L_dg c_g C_g : ℝ}
    (hτ : 0 ≤ τ) {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    (hreg : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂) (w : W) :
    |compositionalObj τ g₁ g₂ w| ≤
        max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) ∧
      ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w‖ ≤ 2 * (τ / c_g) * L_g := by
  rcases hreg with ⟨hL_g, hc_g, _, hlip₁, hlip₂, hsm₁, hsm₂, hbdd₁, hbdd₂⟩
  have hn₀R : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  constructor
  · rw [compositionalObj_apply, abs_mul, abs_of_pos (inv_pos.mpr hn₀R)]
    have hterm : ∀ i : Fin n₀, |τ * Real.log (g₁ i w) + τ * Real.log (g₂ i w)| ≤
        max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) := fun i ↦ by
      have hg1_pos : 0 < g₁ i w := hc_g.trans_le (hbdd₁ i w).1
      have hg2_pos : 0 < g₂ i w := hc_g.trans_le (hbdd₂ i w).1
      have hprod_lo : c_g ^ 2 ≤ g₁ i w * g₂ i w := by nlinarith [(hbdd₁ i w).1, (hbdd₂ i w).1]
      have hprod_hi : g₁ i w * g₂ i w ≤ C_g ^ 2 := by nlinarith [(hbdd₁ i w).2, (hbdd₂ i w).2]
      have hlog_lo : Real.log (c_g ^ 2) ≤ Real.log (g₁ i w * g₂ i w) :=
        Real.log_le_log (by positivity) hprod_lo
      have hlog_hi : Real.log (g₁ i w * g₂ i w) ≤ Real.log (C_g ^ 2) :=
        Real.log_le_log (mul_pos hg1_pos hg2_pos) hprod_hi
      have hsum_log : τ * Real.log (g₁ i w) + τ * Real.log (g₂ i w) =
          τ * Real.log (g₁ i w * g₂ i w) := by
        rw [← mul_add, Real.log_mul hg1_pos.ne' hg2_pos.ne']
      rw [hsum_log, abs_mul, abs_of_nonneg hτ]
      have habs : |Real.log (g₁ i w * g₂ i w)| ≤
          max |Real.log (c_g ^ 2)| |Real.log (C_g ^ 2)| := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have h1 : -max |Real.log (c_g ^ 2)| |Real.log (C_g ^ 2)| ≤
              -|Real.log (c_g ^ 2)| := neg_le_neg (le_max_left _ _)
          linarith [neg_abs_le (Real.log (c_g ^ 2))]
        · have h2 : |Real.log (C_g ^ 2)| ≤
              max |Real.log (c_g ^ 2)| |Real.log (C_g ^ 2)| := le_max_right _ _
          linarith [le_abs_self (Real.log (C_g ^ 2))]
      calc τ * |Real.log (g₁ i w * g₂ i w)|
          ≤ τ * max |Real.log (c_g ^ 2)| |Real.log (C_g ^ 2)| :=
            mul_le_mul_of_nonneg_left habs hτ
        _ = max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) := mul_max_of_nonneg _ _ hτ
    calc (n₀ : ℝ)⁻¹ * |∑ i : Fin n₀, (τ * Real.log (g₁ i w) + τ * Real.log (g₂ i w))|
        ≤ (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, |τ * Real.log (g₁ i w) + τ * Real.log (g₂ i w)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n₀ : ℝ)⁻¹ * ∑ _ : Fin n₀,
            max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn₀R.ne']
  · rw [compositionalGrad_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn₀R)]
    calc (n₀ : ℝ)⁻¹ * ‖∑ i : Fin n₀,
          ((τ / g₁ i w) • gradG₁ i w + (τ / g₂ i w) • gradG₂ i w)‖
        ≤ (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀,
            ‖(τ / g₁ i w) • gradG₁ i w + (τ / g₂ i w) • gradG₂ i w‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n₀ : ℝ)⁻¹ * ∑ _ : Fin n₀, (2 * (τ / c_g) * L_g) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          have hng1 : ‖gradG₁ i w‖ ≤ L_g :=
            norm_grad_le_of_hasFDerivAt_lipschitz hL_g ((hsm₁ i).hasFDerivAt w) (hlip₁ i)
          have hng2 : ‖gradG₂ i w‖ ≤ L_g :=
            norm_grad_le_of_hasFDerivAt_lipschitz hL_g ((hsm₂ i).hasFDerivAt w) (hlip₂ i)
          have ht1 : |τ / g₁ i w| ≤ τ / c_g := by
            rw [abs_of_nonneg (div_nonneg hτ (hc_g.trans_le (hbdd₁ i w).1).le)]
            exact div_le_div_of_nonneg_left hτ hc_g (hbdd₁ i w).1
          have ht2 : |τ / g₂ i w| ≤ τ / c_g := by
            rw [abs_of_nonneg (div_nonneg hτ (hc_g.trans_le (hbdd₂ i w).1).le)]
            exact div_le_div_of_nonneg_left hτ hc_g (hbdd₂ i w).1
          calc ‖(τ / g₁ i w) • gradG₁ i w + (τ / g₂ i w) • gradG₂ i w‖
              ≤ ‖(τ / g₁ i w) • gradG₁ i w‖ + ‖(τ / g₂ i w) • gradG₂ i w‖ := norm_add_le _ _
            _ = |τ / g₁ i w| * ‖gradG₁ i w‖ + |τ / g₂ i w| * ‖gradG₂ i w‖ := by
                simp only [norm_smul, Real.norm_eq_abs]
            _ ≤ (τ / c_g) * L_g + (τ / c_g) * L_g :=
                add_le_add (mul_le_mul ht1 hng1 (norm_nonneg _) (by positivity))
                  (mul_le_mul ht2 hng2 (norm_nonneg _) (by positivity))
            _ = 2 * (τ / c_g) * L_g := by ring
      _ = 2 * (τ / c_g) * L_g := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn₀R.ne']

/-- Nonexpansiveness of the positive part: $|\max(a, 0) - \max(b, 0)| \le |a - b|$. -/
theorem abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; constructor <;> linarith
  · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_left hb]; constructor <;> linarith

/-- Smoothness of `quadPenaltyTerm` with constant $\beta (L_{\nabla h} C_h + L_h^2)$. -/
theorem hasLipschitzGrad_quadPenaltyTerm {m : ℕ} (hm : 0 < m) {β L_h L_dh C_h : ℝ}
    (hβ : 0 ≤ β) {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hreg : ConstraintSmoothBounded L_h L_dh C_h h gradH) :
    TauCeti.HasLipschitzGrad (β * (L_dh * C_h + L_h ^ 2))
      (quadPenaltyTerm β h) (quadPenaltyGrad β h gradH) := by
  rcases hreg with ⟨hL_h, hC_h, hlip, hsm, hbdd⟩
  have hL_dh : 0 ≤ L_dh := (hsm ⟨0, hm⟩).nonneg
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by positivity, fun w ↦ ?_, fun w w' ↦ ?_⟩
  · have hterm : ∀ k : Fin m, HasFDerivAt (fun x ↦ (β / 2) * max (h k x) 0 ^ 2)
        (innerSL ℝ ((β * max (h k w) 0) • gradH k w)) w := fun k ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ β * posPartSqHalf t) (β * max (h k w) 0) (h k w) :=
        (hasDerivAt_posPartSqHalf (h k w)).const_mul β
      have hcomp := hd1.comp_hasFDerivAt w ((hsm k).hasFDerivAt w)
      have hfun : ((fun t : ℝ ↦ β * posPartSqHalf t) ∘ h k) =
          fun x ↦ (β / 2) * max (h k x) 0 ^ 2 := by
        ext x; simp [posPartSqHalf_apply]; ring
      rw [hfun] at hcomp
      refine hcomp.congr_fderiv ?_
      ext v; simp
    have hsum := (HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).const_mul (m : ℝ)⁻¹
    have hfn2 : (fun y ↦ (m : ℝ)⁻¹ * (∑ i : Fin m, fun x ↦ (β / 2) * max (h i x) 0 ^ 2) y) =
        quadPenaltyTerm β h := by
      ext y; simp
    rw [hfn2] at hsum
    refine hsum.congr_fderiv ?_
    ext v
    simp only [quadPenaltyGrad_apply, jacobianLinComb_apply, FunLike.coe_smul,
      FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, innerSL_apply_apply,
      real_inner_smul_left, sum_inner, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · rw [quadPenaltyGrad_apply, quadPenaltyGrad_apply, jacobianLinComb_apply, jacobianLinComb_apply,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hβ hmR.le),
      ← Finset.sum_sub_distrib]
    calc (β / (m : ℝ)) * ‖∑ k : Fin m,
          (max (h k w) 0 • gradH k w - max (h k w') 0 • gradH k w')‖
        ≤ (β / (m : ℝ)) * ∑ k : Fin m,
            ‖max (h k w) 0 • (gradH k w - gradH k w') +
              (max (h k w) 0 - max (h k w') 0) • gradH k w'‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ ?_)) (by positivity)
          exact le_of_eq (congr_arg Norm.norm (by rw [smul_sub, sub_smul]; abel))
      _ ≤ (β / (m : ℝ)) * ∑ _ : Fin m, ((L_dh * C_h + L_h ^ 2) * ‖w - w'‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
          have hmax_le : |max (h k w) 0| ≤ C_h := by
            rw [abs_of_nonneg (le_max_right _ _)]
            exact max_le ((le_abs_self _).trans (hbdd k w)) hC_h
          have hng : ‖gradH k w'‖ ≤ L_h :=
            norm_grad_le_of_hasFDerivAt_lipschitz hL_h ((hsm k).hasFDerivAt w') (hlip k)
          have hdm : |max (h k w) 0 - max (h k w') 0| ≤ L_h * ‖w - w'‖ :=
            (abs_max_zero_sub_le _ _).trans (hlip k w w')
          calc ‖max (h k w) 0 • (gradH k w - gradH k w') +
                (max (h k w) 0 - max (h k w') 0) • gradH k w'‖
              ≤ |max (h k w) 0| * ‖gradH k w - gradH k w'‖ +
                  |max (h k w) 0 - max (h k w') 0| * ‖gradH k w'‖ := by
                simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
                  (max (h k w) 0 • (gradH k w - gradH k w'))
                  ((max (h k w) 0 - max (h k w') 0) • gradH k w')
            _ ≤ C_h * (L_dh * ‖w - w'‖) + (L_h * ‖w - w'‖) * L_h :=
                add_le_add (mul_le_mul hmax_le ((hsm k).lipschitz w w') (norm_nonneg _) hC_h)
                  (mul_le_mul hdm hng (norm_nonneg _) (by positivity))
            _ = (L_dh * C_h + L_h ^ 2) * ‖w - w'‖ := by ring
      _ = β * (L_dh * C_h + L_h ^ 2) * ‖w - w'‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

/-- Smoothness of `penalizedObjective` with constant $L_\beta = L_F + \beta L_H$. -/
theorem hasLipschitzGrad_penalizedObjective {n₀ m : ℕ} (hn₀ : 0 < n₀) (hm : 0 < m)
    {τ β L_g L_dg c_g C_g L_h L_dh C_h : ℝ} (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH) :
    TauCeti.HasLipschitzGrad
      (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2) + β * (L_dh * C_h + L_h ^ 2))
      (penalizedObjective τ β g₁ g₂ h)
      (penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH) := by
  have hF := hasLipschitzGrad_compositionalObj hn₀ hτ hregG
  have hH := hasLipschitzGrad_quadPenaltyTerm hm hβ hregH
  have hLF := hF.nonneg
  have hLH := hH.nonneg
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by positivity, fun w ↦ ?_, fun w w' ↦ ?_⟩
  · have hadd := (hF.hasFDerivAt w).add (hH.hasFDerivAt w)
    have hfn : compositionalObj τ g₁ g₂ + quadPenaltyTerm β h =
        penalizedObjective τ β g₁ g₂ h := by
      ext x; simp
    rw [hfn] at hadd
    refine hadd.congr_fderiv ?_
    ext v
    simp [penalizedGrad_apply]
  · simp only [penalizedGrad_apply]
    calc ‖(compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w + quadPenaltyGrad β h gradH w) -
          (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w' + quadPenaltyGrad β h gradH w')‖
        ≤ ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w -
            compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w'‖ +
          ‖quadPenaltyGrad β h gradH w - quadPenaltyGrad β h gradH w'‖ := by
          simpa [add_sub_add_comm] using norm_add_le
            (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w -
              compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w')
            (quadPenaltyGrad β h gradH w - quadPenaltyGrad β h gradH w')
      _ ≤ (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2) + β * (L_dh * C_h + L_h ^ 2)) *
            ‖w - w'‖ := by
          linarith [hF.lipschitz w w', hH.lipschitz w w']

end SmoothnessAndAssumptions

end Papers.arxiv_2410_03955
