module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Moharrer, Khashayar Kamran, Edmund
   Yeh, Stratis Ioannidis, "Robust Regression via Model Based Methods", arXiv:2106.10759 (v1),
   https://arxiv.org/abs/2106.10759. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10759.OadmBasics

/-!
# Wang--Banerjee Theorem 6 (`lem:oadm`) Regret and Feasibility Convergence

This module proves the monotonicity cross-term lemma, Wang--Banerjee Theorem 6 (``)
objective regret bound (``), repaired feasibility sum bound
(``), and deterministic $O(\log T / T)$ feasibility convergence rate
(``) for constrained OADM in Moharrer, Kamran, Yeh, and Ioannidis, *Robust
Regression via Model Based Methods* (`arXiv:2106.10759v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10759.oadm_cross_inner_nonneg`: monotonicity of the $\theta_2$-subgradient
  condition yields $\langle \theta_1^{t+1} - \theta_2^{t+1}, \theta_2^{t+1} - \theta_2^t \rangle
  \ge 0$ at every iteration.
- `Papers.arxiv_2106_10759.oadm_regret_sum_le`: general OADM regret bound ``.
- `Papers.arxiv_2106_10759.oadm_feasibility_sum_le`: repaired OADM feasibility sum bound
  ``.
- `Papers.arxiv_2106_10759.oadm_avg_feasibility_sq_le`: deterministic $O(\log T / T)$
  averaged feasibility convergence ``.

## Source correspondence

- Lemma 1 (``), ``, ``,
  ``, and ``: `suppl.tex`, lines 54--85.

## Formalization notes

- `` (`suppl.tex`, lines 62--64) omits a diameter factor $D_{\mathcal{C}}$ in
  its first term and writes $\log(T + 1)$ instead of $1 + \log T$ for $\sum_{t=1}^T t^{-1}$;
  this module proves the repaired bound $\frac{2}{\beta}(L_F + L_G) D_{\mathcal{C}} (1 + \log T)
  + (1 + \frac{h}{\beta}) D_{\mathcal{C}}^2$, and uses the unscaled Wang--Banerjee dual update
  $\lambda_{t+1} = \lambda_t + \rho_t(\theta_1^{t+1} - \theta_2^{t+1})$ with constrained
  $\theta_1 \in \mathcal{C}$ and $0 \in \mathcal{C}$. See
  `Papers/arxiv_2106_10759/Counterexamples.lean` and `Papers/arxiv_2106_10759/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2106_10759

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Strong-Convexity/Lipschitz Margin and Harmonic Telescoping Helpers -/

private theorem sub_le_lip_sub_strongConvex {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ L : ℝ} (hφ_sc : StrongConvexOn C μ φ)
    (hφ_lip : ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |φ θ₁ - φ θ₂| ≤ L * ‖θ₁ - θ₂‖)
    {a b : EuclideanSpace ℝ (Fin d)} (ha : a ∈ C) (hb : b ∈ C) :
    φ a - φ b ≤ L * ‖a - b‖ - (μ / 2) * ‖a - b‖ ^ 2 := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ z - (μ / 2) * ‖z‖ ^ 2
  have hψ_conv : ConvexOn ℝ C ψ := strongConvexOn_iff_convex.mp hφ_sc
  have hA : φ a - φ b + (μ / 2) * ‖a - b‖ ^ 2 - L * ‖a - b‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hτ : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
        τ * ((μ / 2) * ‖a - b‖ ^ 2) < φ a - φ b + (μ / 2) * ‖a - b‖ ^ 2 - L * ‖a - b‖ := by
      let B := (μ / 2) * ‖a - b‖ ^ 2
      by_cases hB : B ≤ 0
      · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
        have h1 : (1 / 2 : ℝ) * B ≤ 0 := by nlinarith
        dsimp [B] at h1
        linarith
      · push Not at hB
        let A := φ a - φ b + (μ / 2) * ‖a - b‖ ^ 2 - L * ‖a - b‖
        let τ := min (1 / 2) (A / (2 * B))
        refine ⟨τ, lt_min (by norm_num) (div_pos hpos (by positivity)),
          (min_le_left _ _).trans_lt (by norm_num), ?_⟩
        have h1 : τ * B ≤ (A / (2 * B)) * B :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
        have h2 : (A / (2 * B)) * B = A / 2 := by field_simp [hB.ne']
        dsimp [A, B, τ] at h1 h2
        linarith
    obtain ⟨τ, hτ0, hτ1, hτ_lt⟩ := hτ
    let zτ : EuclideanSpace ℝ (Fin d) := (1 - τ) • a + τ • b
    have hzτ : zτ ∈ C := hφ_sc.1 ha hb (sub_nonneg.mpr hτ1.le) hτ0.le (by ring)
    have hcvx := hψ_conv.2 ha hb (sub_nonneg.mpr hτ1.le) hτ0.le (by ring)
    simp only [ψ, smul_eq_mul] at hcvx
    have hz_diff : a - zτ = τ • (a - b) := by
      simp only [zτ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hnorm_z : ‖a - zτ‖ = τ * ‖a - b‖ := by
      rw [hz_diff, norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]
    have hlip_τ : φ a - φ zτ ≤ τ * (L * ‖a - b‖) := by
      calc φ a - φ zτ ≤ |φ a - φ zτ| := le_abs_self _
        _ ≤ L * ‖a - zτ‖ := hφ_lip a ha zτ hzτ
        _ = τ * (L * ‖a - b‖) := by rw [hnorm_z]; ring
    have hnorm_sq_id :
        ‖zτ‖ ^ 2 - (1 - τ) * ‖a‖ ^ 2 - τ * ‖b‖ ^ 2 = -(τ * (1 - τ)) * ‖a - b‖ ^ 2 := by
      have h1 : zτ = (1 - τ) • a + τ • b := rfl
      rw [h1, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ1.le), abs_of_pos hτ0,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hcvx' :
        φ zτ ≤ (1 - τ) * φ a + τ * φ b - (μ / 2) * (τ * (1 - τ)) * ‖a - b‖ ^ 2 := by
      change φ zτ - (μ / 2) * ‖zτ‖ ^ 2 ≤
        (1 - τ) * (φ a - (μ / 2) * ‖a‖ ^ 2) + τ * (φ b - (μ / 2) * ‖b‖ ^ 2) at hcvx
      have hid_quad :
          (μ / 2) * ‖zτ‖ ^ 2 - (1 - τ) * ((μ / 2) * ‖a‖ ^ 2) - τ * ((μ / 2) * ‖b‖ ^ 2) =
            -(μ / 2) * (τ * (1 - τ)) * ‖a - b‖ ^ 2 := by
        calc (μ / 2) * ‖zτ‖ ^ 2 - (1 - τ) * ((μ / 2) * ‖a‖ ^ 2) - τ * ((μ / 2) * ‖b‖ ^ 2)
            = (μ / 2) * (‖zτ‖ ^ 2 - (1 - τ) * ‖a‖ ^ 2 - τ * ‖b‖ ^ 2) := by ring
          _ = (μ / 2) * (-(τ * (1 - τ)) * ‖a - b‖ ^ 2) := by rw [hnorm_sq_id]
          _ = -(μ / 2) * (τ * (1 - τ)) * ‖a - b‖ ^ 2 := by ring
      linarith [hcvx, hid_quad]
    have hstep :
        τ * (φ a - φ b + (μ / 2) * ‖a - b‖ ^ 2 - L * ‖a - b‖) ≤
          τ * (τ * ((μ / 2) * ‖a - b‖ ^ 2)) := by
      linarith
    have hdiv := le_of_mul_le_mul_left hstep hτ0
    linarith
  linarith

private theorem sum_inv_add_two_le_log (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 2)) ≤ Real.log ((T : ℝ) + 1) := by
  have hterm :
      ∀ t : ℕ, 1 / ((t : ℝ) + 2) ≤ Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1) := by
    intro t
    have hx1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hx2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hx2 hx1)
    rw [Real.log_div hx2.ne' hx1.ne', inv_div] at hlog
    have hsub : 1 - ((t : ℝ) + 1) / ((t : ℝ) + 2) = 1 / ((t : ℝ) + 2) := by
      field_simp [hx2.ne']
      ring
    linarith
  calc ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 2))
      ≤ ∑ t ∈ Finset.range T, (Real.log (((t + 1 : ℕ) : ℝ) + 1) - Real.log ((t : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [show ((t + 1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 by push_cast; ring]
        exact hterm t
    _ = Real.log ((T : ℝ) + 1) - Real.log ((0 : ℝ) + 1) := by
        simpa using Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) T
    _ = Real.log ((T : ℝ) + 1) := by simp

private theorem sum_inv_add_one_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1)) ≤ 1 + Real.log (T : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one]
  have htail :
      ∑ k ∈ Finset.range m, (1 / (((k : ℝ) + 1) + 1)) ≤ Real.log ((m : ℝ) + 1) := by
    simpa [add_assoc, one_add_one_eq_two] using sum_inv_add_two_le_log m
  push_cast
  linarith

private theorem telescoping_weighted_nonneg_le_zero {a v : ℕ → ℝ} (hv0 : v 0 = 0)
    (hv_nn : ∀ t : ℕ, 0 ≤ v t) (ha_nn : ∀ t : ℕ, 0 ≤ a t) (ha_anti : ∀ t : ℕ, a (t + 1) ≤ a t)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, a t * (v t - v (t + 1)) ≤ 0 := by
  have hmain : ∀ n : ℕ,
      ∑ t ∈ Finset.range n, a t * (v t - v (t + 1)) ≤
        if n = 0 then 0 else -(a (n - 1) * v n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      cases k with
      | zero => simp [hv0]
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at ih ⊢
        have hstep : (a (m + 1) - a m) * v (m + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha_anti m)) (hv_nn (m + 1))
        linarith
  have hfin := hmain T
  cases T with
  | zero => simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hfin
    have hnonneg : 0 ≤ a k * v (k + 1) := mul_nonneg (ha_nn k) (hv_nn (k + 1))
    linarith

private theorem abs_sub_le_lip_mul_diam {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hC_bdd : Bornology.IsBounded C)
    (hφ_lip : ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |φ θ₁ - φ θ₂| ≤ L * ‖θ₁ - θ₂‖)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin d)} (h₁ : θ₁ ∈ C) (h₂ : θ₂ ∈ C) :
    |φ θ₁ - φ θ₂| ≤ L * Metric.diam C := by
  by_cases hL : 0 ≤ L
  · refine (hφ_lip θ₁ h₁ θ₂ h₂).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hC_bdd h₁ h₂
  · push Not at hL
    have hdiam0 : Metric.diam C = 0 := by
      refine le_antisymm ?_ Metric.diam_nonneg
      refine Metric.diam_le_of_forall_dist_le le_rfl fun u hu v hv ↦ ?_
      rw [dist_eq_norm]
      by_contra hpos
      push Not at hpos
      have hneg : L * ‖u - v‖ < 0 := mul_neg_of_neg_of_pos hL hpos
      linarith [abs_nonneg (φ u - φ v), hφ_lip u hu v hv]
    have hle0 : |φ θ₁ - φ θ₂| ≤ 0 :=
      (hφ_lip θ₁ h₁ θ₂ h₂).trans (mul_nonpos_of_nonpos_of_nonneg hL.le (norm_nonneg _))
    simp [hdiam0, le_antisymm hle0 (abs_nonneg _)]

/-! ### Monotonicity Cross-Term and Per-Round Inequality -/

private theorem oadm_theta2_variational {d : ℕ} {h β : ℝ}
    {ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hβ : 0 < β) (hC_closed : IsClosed C) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g) (s : ℕ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ C) :
    g (oadmTheta2 h β ft g C (s + 1)) - g w -
        ⟪oadmLam h β ft g C (s + 1), oadmTheta2 h β ft g C (s + 1) - w⟫_ℝ ≤
      -(β / 2) * ‖oadmTheta2 h β ft g C (s + 1) - w‖ ^ 2 := by
  have hspec := oadmStepTheta2_spec ⟨0, h0⟩ hC_closed hg_cont hg_sc
    (by positivity : 0 < β + β * ((s : ℝ) + 1))
    (θ₁Next := oadmTheta1 h β ft g C (s + 1)) (lam := oadmLam h β ft g C s)
  rw [← oadmTheta2_succ h β ft g C s] at hspec
  let θ₁N := oadmTheta1 h β ft g C (s + 1)
  let θ₂N := oadmTheta2 h β ft g C (s + 1)
  let ρ := β * ((s : ℝ) + 1)
  have hMin2' : ∀ z ∈ C,
      g θ₂N + ⟪-oadmLam h β ft g C s, θ₂N⟫_ℝ + (ρ / 2) * ‖θ₂N - θ₁N‖ ^ 2 +
        (0 / 2) * ‖θ₂N - 0‖ ^ 2 ≤
      g z + ⟪-oadmLam h β ft g C s, z⟫_ℝ + (ρ / 2) * ‖z - θ₁N‖ ^ 2 + (0 / 2) * ‖z - 0‖ ^ 2 := by
    intro z hz
    have h2 := hspec.2.1 z hz
    rw [inner_sub_right, inner_sub_right, norm_sub_rev θ₁N θ₂N, norm_sub_rev θ₁N z] at h2
    simp only [inner_neg_left, zero_div, zero_mul, add_zero]
    linarith
  have hvar := oadm_strongConvexOn_isMinOn_variational_le hg_sc hspec.1 hMin2' hw
  have hlam :
      oadmLam h β ft g C (s + 1) =
        -(-oadmLam h β ft g C s + ρ • (θ₂N - θ₁N) + (0 : ℝ) • (θ₂N - 0)) := by
    rw [oadmLam_succ, oadmStepLam_def, zero_smul, add_zero, neg_add, neg_neg, ← smul_neg, neg_sub]
  rw [hlam, inner_neg_left, sub_neg_eq_add]
  exact hvar

/-- Monotonicity of the $\theta_2$-update subdifferential yields nonnegativity of the cross inner
product $\langle \theta_1^{t+1} - \theta_2^{t+1}, \theta_2^{t+1} - \theta_2^t \rangle \ge 0$ for
every $t$. -/
theorem oadm_cross_inner_nonneg {d : ℕ} {h β : ℝ}
    {ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hβ : 0 < β) (hC_closed : IsClosed C) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ) (t : ℕ) :
    0 ≤ ⟪oadmTheta1 h β ft g C (t + 1) - oadmTheta2 h β ft g C (t + 1),
      oadmTheta2 h β ft g C (t + 1) - oadmTheta2 h β ft g C t⟫_ℝ := by
  have hρ : 0 < β * ((t : ℝ) + 1) := by positivity
  have hθ₂_mem : ∀ k : ℕ, oadmTheta2 h β ft g C k ∈ C :=
    oadmTheta2_mem hβ hC_closed h0 hg_cont hg_sc
  have hlam_inner : 0 ≤ ⟪oadmLam h β ft g C (t + 1) - oadmLam h β ft g C t,
      oadmTheta2 h β ft g C (t + 1) - oadmTheta2 h β ft g C t⟫_ℝ := by
    cases t with
    | zero =>
      have hv := oadm_theta2_variational (h := h) (ft := ft) hβ hC_closed h0 hg_cont hg_sc 0 h0
      simp only [zero_add, hg0, sub_zero] at hv
      simp only [zero_add, oadmLam_zero, sub_zero, oadmTheta2_zero]
      have hg_pos : 0 ≤ g (oadmTheta2 h β ft g C 1) := hg_nonneg _ (hθ₂_mem 1)
      have hb_pos : 0 ≤ (β / 2) * ‖oadmTheta2 h β ft g C 1‖ ^ 2 := by positivity
      linarith
    | succ s =>
      have hv1 := oadm_theta2_variational (h := h) (ft := ft) hβ hC_closed h0 hg_cont hg_sc s
        (hθ₂_mem (s + 2))
      have hv2 := oadm_theta2_variational (h := h) (ft := ft) hβ hC_closed h0 hg_cont hg_sc (s + 1)
        (hθ₂_mem (s + 1))
      have hflip1 :
          ⟪oadmLam h β ft g C (s + 1),
              oadmTheta2 h β ft g C (s + 1) - oadmTheta2 h β ft g C (s + 2)⟫_ℝ =
            -⟪oadmLam h β ft g C (s + 1),
              oadmTheta2 h β ft g C (s + 2) - oadmTheta2 h β ft g C (s + 1)⟫_ℝ := by
        rw [← neg_sub (oadmTheta2 h β ft g C (s + 2)), inner_neg_right]
      have hb1 :
          0 ≤ (β / 2) * ‖oadmTheta2 h β ft g C (s + 1) - oadmTheta2 h β ft g C (s + 2)‖ ^ 2 := by
        positivity
      have hb2 :
          0 ≤ (β / 2) * ‖oadmTheta2 h β ft g C (s + 2) - oadmTheta2 h β ft g C (s + 1)‖ ^ 2 := by
        positivity
      rw [inner_sub_left]
      linarith [hv1, hv2, hflip1]
  rw [oadmLam_succ, oadmStepLam_def, add_sub_cancel_left, real_inner_smul_left] at hlam_inner
  exact nonneg_of_mul_nonneg_right hlam_inner hρ

private theorem oadm_per_round_ineq {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {h β ρ γ : ℝ} {θ₁Prev θ₁Next θ₂Prev θ₂Next lamPrev θStar : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ)
    (hf_sc : StrongConvexOn C h f) (hg_sc : StrongConvexOn C β g)
    (hθ₁N : θ₁Next ∈ C) (hθ₂N : θ₂Next ∈ C) (hθS : θStar ∈ C)
    (hcross : 0 ≤ ⟪θ₁Next - θ₂Next, θ₂Next - θ₂Prev⟫_ℝ)
    (hMin1 : ∀ w ∈ C,
      f θ₁Next + ⟪lamPrev, θ₁Next - θ₂Prev⟫_ℝ + (ρ / 2) * ‖θ₁Next - θ₂Prev‖ ^ 2 +
        (γ / 2) * ‖θ₁Next - θ₁Prev‖ ^ 2 ≤
      f w + ⟪lamPrev, w - θ₂Prev⟫_ℝ + (ρ / 2) * ‖w - θ₂Prev‖ ^ 2 +
        (γ / 2) * ‖w - θ₁Prev‖ ^ 2)
    (hMin2 : ∀ w ∈ C,
      g θ₂Next + ⟪lamPrev, θ₁Next - θ₂Next⟫_ℝ + (ρ / 2) * ‖θ₁Next - θ₂Next‖ ^ 2 ≤
      g w + ⟪lamPrev, θ₁Next - w⟫_ℝ + (ρ / 2) * ‖θ₁Next - w‖ ^ 2) :
    let lamNext := lamPrev + ρ • (θ₁Next - θ₂Next)
    f θ₁Next + g θ₂Next - (f θStar + g θStar) + (h / 2) * ‖θ₁Next - θStar‖ ^ 2 +
        (β / 2) * ‖θ₂Next - θStar‖ ^ 2 ≤
      (1 / (2 * ρ)) * (‖lamPrev‖ ^ 2 - ‖lamNext‖ ^ 2) +
        (ρ / 2) * (‖θ₂Prev - θStar‖ ^ 2 - ‖θ₂Next - θStar‖ ^ 2) +
        (γ / 2) * (‖θ₁Prev - θStar‖ ^ 2 - ‖θ₁Next - θStar‖ ^ 2 - ‖θ₁Next - θ₁Prev‖ ^ 2) -
        (ρ / 2) * (‖θ₁Next - θ₂Next‖ ^ 2 + ‖θ₂Next - θ₂Prev‖ ^ 2) := by
  intro lamNext
  have h1 :
      f θ₁Next - f θStar +
          ⟪lamPrev + ρ • (θ₁Next - θ₂Prev) + γ • (θ₁Next - θ₁Prev), θ₁Next - θStar⟫_ℝ ≤
        -(h / 2) * ‖θ₁Next - θStar‖ ^ 2 := by
    refine oadm_strongConvexOn_isMinOn_variational_le hf_sc hθ₁N ?_ hθS
    intro w hw
    linarith [hMin1 w hw, inner_sub_right (𝕜 := ℝ) lamPrev θ₁Next θ₂Prev,
      inner_sub_right (𝕜 := ℝ) lamPrev w θ₂Prev]
  have h2 :
      g θ₂Next - g θStar + ⟪-lamPrev + ρ • (θ₂Next - θ₁Next), θ₂Next - θStar⟫_ℝ ≤
        -(β / 2) * ‖θ₂Next - θStar‖ ^ 2 := by
    have hMin2' : ∀ w ∈ C,
        g θ₂Next + ⟪-lamPrev, θ₂Next⟫_ℝ + (ρ / 2) * ‖θ₂Next - θ₁Next‖ ^ 2 +
          (0 / 2) * ‖θ₂Next - 0‖ ^ 2 ≤
        g w + ⟪-lamPrev, w⟫_ℝ + (ρ / 2) * ‖w - θ₁Next‖ ^ 2 + (0 / 2) * ‖w - 0‖ ^ 2 := by
      intro w hw
      have hw0 := hMin2 w hw
      rw [inner_sub_right lamPrev θ₁Next θ₂Next,
        inner_sub_right lamPrev θ₁Next w, norm_sub_rev θ₁Next θ₂Next,
        norm_sub_rev θ₁Next w] at hw0
      have hneg : ∀ z : EuclideanSpace ℝ (Fin d), ⟪-lamPrev, z⟫_ℝ = -⟪lamPrev, z⟫_ℝ :=
        fun z ↦ inner_neg_left _ _
      simp only [zero_div, zero_mul, add_zero, hneg]
      linarith
    have hv := oadm_strongConvexOn_isMinOn_variational_le hg_sc hθ₂N hMin2' hθS
    simpa [zero_smul, add_zero] using hv
  have hsum :
      f θ₁Next + g θ₂Next - (f θStar + g θStar) + (h / 2) * ‖θ₁Next - θStar‖ ^ 2 +
          (β / 2) * ‖θ₂Next - θStar‖ ^ 2 ≤
        -(⟪lamPrev + ρ • (θ₁Next - θ₂Prev) + γ • (θ₁Next - θ₁Prev), θ₁Next - θStar⟫_ℝ +
          ⟪-lamPrev + ρ • (θ₂Next - θ₁Next), θ₂Next - θStar⟫_ℝ) := by
    linarith
  have hlam_sq :
      ‖lamNext‖ ^ 2 =
        ‖lamPrev‖ ^ 2 + 2 * ρ * ⟪lamPrev, θ₁Next - θ₂Next⟫_ℝ +
          ρ ^ 2 * ‖θ₁Next - θ₂Next‖ ^ 2 := by
    simp only [lamNext]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    ring
  have hθ₁_sq :
      2 * ⟪θ₁Next - θ₁Prev, θ₁Next - θStar⟫_ℝ =
        ‖θ₁Next - θ₁Prev‖ ^ 2 + ‖θ₁Next - θStar‖ ^ 2 - ‖θ₁Prev - θStar‖ ^ 2 := by
    have hdiff : θ₁Prev - θStar = (θ₁Next - θStar) - (θ₁Next - θ₁Prev) := by abel
    have hsq := norm_sub_sq_real (θ₁Next - θStar) (θ₁Next - θ₁Prev)
    rw [← hdiff] at hsq
    linarith [hsq, real_inner_comm (θ₁Next - θStar) (θ₁Next - θ₁Prev)]
  have hθ₂_cross :
      2 * ⟪θ₂Next - θ₂Prev, θ₂Next - θStar⟫_ℝ =
        ‖θ₂Next - θ₂Prev‖ ^ 2 + ‖θ₂Next - θStar‖ ^ 2 - ‖θ₂Prev - θStar‖ ^ 2 := by
    have hdiff : θ₂Prev - θStar = (θ₂Next - θStar) - (θ₂Next - θ₂Prev) := by abel
    have hsq := norm_sub_sq_real (θ₂Next - θStar) (θ₂Next - θ₂Prev)
    rw [← hdiff] at hsq
    linarith [hsq, real_inner_comm (θ₂Next - θStar) (θ₂Next - θ₂Prev)]
  have hsplit :
      ⟪lamPrev + ρ • (θ₁Next - θ₂Prev) + γ • (θ₁Next - θ₁Prev), θ₁Next - θStar⟫_ℝ +
          ⟪-lamPrev + ρ • (θ₂Next - θ₁Next), θ₂Next - θStar⟫_ℝ =
        ⟪lamPrev, θ₁Next - θ₂Next⟫_ℝ + ρ * ‖θ₁Next - θ₂Next‖ ^ 2 +
          ρ * (⟪θ₂Next - θ₂Prev, θ₁Next - θ₂Next⟫_ℝ +
            (‖θ₂Next - θ₂Prev‖ ^ 2 + ‖θ₂Next - θStar‖ ^ 2 - ‖θ₂Prev - θStar‖ ^ 2) / 2) +
          γ * ((‖θ₁Next - θ₁Prev‖ ^ 2 + ‖θ₁Next - θStar‖ ^ 2 - ‖θ₁Prev - θStar‖ ^ 2) / 2) := by
    have hsub1 : θ₁Next - θ₂Prev = (θ₁Next - θ₂Next) + (θ₂Next - θ₂Prev) := by abel
    have hsub2 : θ₂Next - θ₁Next = -(θ₁Next - θ₂Next) := by abel
    have hsub3 : (θ₁Next - θStar) - (θ₂Next - θStar) = θ₁Next - θ₂Next := by abel
    have hcross2 :
        ⟪θ₂Next - θ₂Prev, θ₁Next - θStar⟫_ℝ =
          ⟪θ₂Next - θ₂Prev, θ₁Next - θ₂Next⟫_ℝ + ⟪θ₂Next - θ₂Prev, θ₂Next - θStar⟫_ℝ := by
      have heq : θ₁Next - θStar = (θ₁Next - θ₂Next) + (θ₂Next - θStar) := by abel
      rw [heq, inner_add_right]
    have h12 :
        ⟪θ₁Next - θ₂Next, θ₁Next - θStar⟫_ℝ - ⟪θ₁Next - θ₂Next, θ₂Next - θStar⟫_ℝ =
          ‖θ₁Next - θ₂Next‖ ^ 2 := by
      rw [← inner_sub_right, hsub3, real_inner_self_eq_norm_sq]
    have hlam12 :
        ⟪lamPrev, θ₁Next - θStar⟫_ℝ - ⟪lamPrev, θ₂Next - θStar⟫_ℝ =
          ⟪lamPrev, θ₁Next - θ₂Next⟫_ℝ := by
      rw [← inner_sub_right, hsub3]
    have hθ₁_half : ⟪θ₁Next - θ₁Prev, θ₁Next - θStar⟫_ℝ =
        (‖θ₁Next - θ₁Prev‖ ^ 2 + ‖θ₁Next - θStar‖ ^ 2 - ‖θ₁Prev - θStar‖ ^ 2) / 2 := by
      linarith [hθ₁_sq]
    have hθ₂_half : ⟪θ₂Next - θ₂Prev, θ₂Next - θStar⟫_ℝ =
        (‖θ₂Next - θ₂Prev‖ ^ 2 + ‖θ₂Next - θStar‖ ^ 2 - ‖θ₂Prev - θStar‖ ^ 2) / 2 := by
      linarith [hθ₂_cross]
    have hlam_eq : ⟪lamPrev, θ₁Next - θStar⟫_ℝ =
        ⟪lamPrev, θ₁Next - θ₂Next⟫_ℝ + ⟪lamPrev, θ₂Next - θStar⟫_ℝ := by linarith [hlam12]
    have h12_eq : ⟪θ₁Next - θ₂Next, θ₁Next - θStar⟫_ℝ =
        ‖θ₁Next - θ₂Next‖ ^ 2 + ⟪θ₁Next - θ₂Next, θ₂Next - θStar⟫_ℝ := by linarith [h12]
    simp only [hsub1, hsub2, inner_add_left, inner_neg_left, real_inner_smul_left]
    rw [hcross2, hθ₁_half, hθ₂_half, hlam_eq, h12_eq]
    ring
  have hnorm_sum_cross :
      2 * ⟪θ₂Next - θ₂Prev, θ₁Next - θ₂Next⟫_ℝ + ‖θ₂Next - θ₂Prev‖ ^ 2 + ‖θ₁Next - θ₂Next‖ ^ 2 =
        ‖θ₁Next - θ₂Prev‖ ^ 2 := by
    have heq : θ₁Next - θ₂Prev = (θ₁Next - θ₂Next) + (θ₂Next - θ₂Prev) := by abel
    rw [heq, norm_add_sq_real, real_inner_comm (θ₁Next - θ₂Next)]
    ring
  have hid_eq :
      -(⟪lamPrev, θ₁Next - θ₂Next⟫_ℝ + ρ * ‖θ₁Next - θ₂Next‖ ^ 2 +
          ρ * (⟪θ₂Next - θ₂Prev, θ₁Next - θ₂Next⟫_ℝ +
            (‖θ₂Next - θ₂Prev‖ ^ 2 + ‖θ₂Next - θStar‖ ^ 2 - ‖θ₂Prev - θStar‖ ^ 2) / 2) +
          γ * ((‖θ₁Next - θ₁Prev‖ ^ 2 + ‖θ₁Next - θStar‖ ^ 2 - ‖θ₁Prev - θStar‖ ^ 2) / 2)) =
        (1 / (2 * ρ)) * (‖lamPrev‖ ^ 2 - ‖lamNext‖ ^ 2) +
          (ρ / 2) * (‖θ₂Prev - θStar‖ ^ 2 - ‖θ₂Next - θStar‖ ^ 2) +
          (γ / 2) * (‖θ₁Prev - θStar‖ ^ 2 - ‖θ₁Next - θStar‖ ^ 2 - ‖θ₁Next - θ₁Prev‖ ^ 2) -
          (ρ / 2) * ‖θ₁Next - θ₂Prev‖ ^ 2 := by
    rw [hlam_sq, ← hnorm_sum_cross]
    field_simp [hρ.ne']
    ring
  have hdrop :
      (ρ / 2) * (‖θ₁Next - θ₂Next‖ ^ 2 + ‖θ₂Next - θ₂Prev‖ ^ 2) ≤
        (ρ / 2) * ‖θ₁Next - θ₂Prev‖ ^ 2 := by
    rw [← hnorm_sum_cross]
    have hc := hcross
    rw [real_inner_comm] at hc
    nlinarith [hρ, hc]
  linarith

/-! ### General OADM Theorem 6 (`lem:oadm`) Regret and Feasibility Bounds -/

/-- General Wang--Banerjee Theorem 6 (``) objective regret bound
`` for constrained OADM (`suppl.tex`, lines 58--61). -/
theorem oadm_regret_sum_le {d : ℕ} {h β LF : ℝ}
    {ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θStar : EuclideanSpace ℝ (Fin d)} (T : ℕ)
    (hh : 0 < h) (hβ : 0 < β) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθS : θStar ∈ C)
    (hf_cont : ∀ t < T, ContinuousOn (ft t) C)
    (hf_sc : ∀ t < T, StrongConvexOn C h (ft t))
    (hf_lip : ∀ t < T, ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |ft t θ₁ - ft t θ₂| ≤ LF * ‖θ₁ - θ₂‖)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ) :
    ∑ t ∈ Finset.range T,
        (ft t (oadmTheta1 h β ft g C t) + g (oadmTheta2 h β ft g C (t + 1)) -
          (ft t θStar + g θStar)) ≤
      (LF ^ 2 / (2 * h)) * Real.log ((T : ℝ) + 1) +
        ((β + h) / 2) * (Metric.diam C) ^ 2 := by
  let θ₁ := oadmTheta1 h β ft g C
  let θ₂ := oadmTheta2 h β ft g C
  let lam := oadmLam h β ft g C
  have hθ₁_mem : ∀ t ≤ T, θ₁ t ∈ C := fun t ht ↦
    oadmTheta1_mem hh hβ hC_closed h0 (fun s hs ↦ hf_cont s (lt_of_lt_of_le hs ht))
      (fun s hs ↦ hf_sc s (lt_of_lt_of_le hs ht))
  have hθ₂_mem : ∀ t : ℕ, θ₂ t ∈ C := oadmTheta2_mem hβ hC_closed h0 hg_cont hg_sc
  have hstep : ∀ t ∈ Finset.range T,
      ft t (θ₁ t) + g (θ₂ (t + 1)) - (ft t θStar + g θStar) ≤
        (LF ^ 2 / (2 * h)) * (1 / ((t : ℝ) + 2)) +
        (1 / (2 * (β * ((t : ℝ) + 1)))) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) +
        ((β * ((t : ℝ) + 1)) / 2 * ‖θ₂ t - θStar‖ ^ 2 -
          (β * (((t + 1 : ℕ) : ℝ) + 1)) / 2 * ‖θ₂ (t + 1) - θStar‖ ^ 2) +
        ((h * ((t : ℝ) + 1)) / 2 * ‖θ₁ t - θStar‖ ^ 2 -
          (h * (((t + 1 : ℕ) : ℝ) + 1)) / 2 * ‖θ₁ (t + 1) - θStar‖ ^ 2) := by
    intro t ht
    have htT := Finset.mem_range.mp ht
    have hρ : 0 < β * ((t : ℝ) + 1) := by positivity
    have hspec1 := oadmStepTheta1_spec ⟨0, h0⟩ hC_closed (hf_cont t htT) (hf_sc t htT)
      (by positivity : 0 < h + β * ((t : ℝ) + 1) + h * ((t : ℝ) + 1))
      (θ₁Prev := θ₁ t) (θ₂ := θ₂ t) (lam := lam t)
    have hspec2 := oadmStepTheta2_spec ⟨0, h0⟩ hC_closed hg_cont hg_sc
      (by positivity : 0 < β + β * ((t : ℝ) + 1)) (θ₁Next := θ₁ (t + 1)) (lam := lam t)
    rw [← oadmTheta1_succ h β ft g C t] at hspec1
    rw [← oadmTheta2_succ h β ft g C t] at hspec2
    have hcross := oadm_cross_inner_nonneg (h := h) (ft := ft) hβ hC_closed h0 hg_cont hg_sc
      hg0 hg_nonneg t
    have hpr := oadm_per_round_ineq hρ (hf_sc t htT) hg_sc (hθ₁_mem (t + 1) htT) (hθ₂_mem (t + 1))
      hθS hcross hspec1.2.1 hspec2.2.1
    dsimp only [θ₁, θ₂, lam] at hpr
    rw [← oadmStepLam_def, ← oadmLam_succ h β ft g C t] at hpr
    change ft t (θ₁ (t + 1)) + g (θ₂ (t + 1)) - (ft t θStar + g θStar) +
        (h / 2) * ‖θ₁ (t + 1) - θStar‖ ^ 2 + (β / 2) * ‖θ₂ (t + 1) - θStar‖ ^ 2 ≤
      (1 / (2 * (β * ((t : ℝ) + 1)))) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) +
        ((β * ((t : ℝ) + 1)) / 2) * (‖θ₂ t - θStar‖ ^ 2 - ‖θ₂ (t + 1) - θStar‖ ^ 2) +
        ((h * ((t : ℝ) + 1)) / 2) * (‖θ₁ t - θStar‖ ^ 2 - ‖θ₁ (t + 1) - θStar‖ ^ 2 -
          ‖θ₁ (t + 1) - θ₁ t‖ ^ 2) -
        ((β * ((t : ℝ) + 1)) / 2) *
          (‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2) at hpr
    have hlip := sub_le_lip_sub_strongConvex (hf_sc t htT) (hf_lip t htT)
      (hθ₁_mem t htT.le) (hθ₁_mem (t + 1) htT)
    rw [norm_sub_rev (θ₁ t) (θ₁ (t + 1))] at hlip
    have hyoung :
        LF * ‖θ₁ (t + 1) - θ₁ t‖ - ((h * ((t : ℝ) + 2)) / 2) * ‖θ₁ (t + 1) - θ₁ t‖ ^ 2 ≤
          (LF ^ 2 / (2 * h)) * (1 / ((t : ℝ) + 2)) := by
      set r := ‖θ₁ (t + 1) - θ₁ t‖
      set η := h * ((t : ℝ) + 2)
      have hη : 0 < η := by positivity
      have hsq : 0 ≤ (η / 2) * (r - LF / η) ^ 2 := by positivity
      have hid : (LF ^ 2 / (2 * h)) * (1 / ((t : ℝ) + 2)) = LF ^ 2 / (2 * η) := by
        dsimp [η]; field_simp [hh.ne']
      have hdiff : LF ^ 2 / (2 * η) - (LF * r - (η / 2) * r ^ 2) = (η / 2) * (r - LF / η) ^ 2 := by
        field_simp [hη.ne']; ring
      linarith
    have hdrop : 0 ≤ ((β * ((t : ℝ) + 1)) / 2) *
        (‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2) := by positivity
    push_cast
    linarith
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hlog :
      (LF ^ 2 / (2 * h)) * ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 2)) ≤
        (LF ^ 2 / (2 * h)) * Real.log ((T : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (sum_inv_add_two_le_log T) (by positivity)
  have hlam :
      ∑ t ∈ Finset.range T,
          (1 / (2 * (β * ((t : ℝ) + 1)))) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) ≤ 0 := by
    refine telescoping_weighted_nonneg_le_zero (by simp [lam]) (fun t ↦ sq_nonneg _)
      (fun t ↦ by positivity) (fun t ↦ ?_) T
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    nlinarith [hβ]
  have htel2 :
      ∑ t ∈ Finset.range T,
          ((β * ((t : ℝ) + 1)) / 2 * ‖θ₂ t - θStar‖ ^ 2 -
            (β * (((t + 1 : ℕ) : ℝ) + 1)) / 2 * ‖θ₂ (t + 1) - θStar‖ ^ 2) ≤
        (β / 2) * (Metric.diam C) ^ 2 := by
    have heq := Finset.sum_range_sub'
      (fun t : ℕ ↦ (β * ((t : ℝ) + 1)) / 2 * ‖θ₂ t - θStar‖ ^ 2) T
    have hpos : 0 ≤ (β * ((T : ℝ) + 1)) / 2 * ‖θ₂ T - θStar‖ ^ 2 := by positivity
    have hdiam : ‖θ₂ 0 - θStar‖ ^ 2 ≤ (Metric.diam C) ^ 2 := by
      have hd : ‖θ₂ 0 - θStar‖ ≤ Metric.diam C := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hC_bdd (hθ₂_mem 0) hθS
      nlinarith [norm_nonneg (θ₂ 0 - θStar), Metric.diam_nonneg (s := C)]
    have hb : (β * ((0 : ℝ) + 1)) / 2 * ‖θ₂ 0 - θStar‖ ^ 2 ≤ (β / 2) * (Metric.diam C) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hdiam (by positivity : 0 ≤ β / 2)
    linarith
  have htel1 :
      ∑ t ∈ Finset.range T,
          ((h * ((t : ℝ) + 1)) / 2 * ‖θ₁ t - θStar‖ ^ 2 -
            (h * (((t + 1 : ℕ) : ℝ) + 1)) / 2 * ‖θ₁ (t + 1) - θStar‖ ^ 2) ≤
        (h / 2) * (Metric.diam C) ^ 2 := by
    have heq := Finset.sum_range_sub'
      (fun t : ℕ ↦ (h * ((t : ℝ) + 1)) / 2 * ‖θ₁ t - θStar‖ ^ 2) T
    have hpos : 0 ≤ (h * ((T : ℝ) + 1)) / 2 * ‖θ₁ T - θStar‖ ^ 2 := by positivity
    have hdiam : ‖θ₁ 0 - θStar‖ ^ 2 ≤ (Metric.diam C) ^ 2 := by
      have hd : ‖θ₁ 0 - θStar‖ ≤ Metric.diam C := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hC_bdd (hθ₁_mem 0 (Nat.zero_le T)) hθS
      nlinarith [norm_nonneg (θ₁ 0 - θStar), Metric.diam_nonneg (s := C)]
    have hh_le :
        (h * ((0 : ℝ) + 1)) / 2 * ‖θ₁ 0 - θStar‖ ^ 2 ≤ (h / 2) * (Metric.diam C) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hdiam (by positivity : 0 ≤ h / 2)
    linarith
  dsimp only [θ₁, θ₂, lam] at hsum hlog hlam htel2 htel1
  linarith

/-- Repaired Wang--Banerjee Theorem 6 (``) feasibility sum bound
`` for constrained OADM with $T \ge 1$ (`suppl.tex`, lines 62--64; see
`Papers/arxiv_2106_10759/README.md` `## Formalization Notes`). -/
theorem oadm_feasibility_sum_le {d : ℕ} {h β LF LG : ℝ}
    {ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hT : 1 ≤ T) (hh : 0 < h) (hβ : 0 < β)
    (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθS : θStar ∈ C)
    (hf_cont : ∀ t < T, ContinuousOn (ft t) C)
    (hf_sc : ∀ t < T, StrongConvexOn C h (ft t))
    (hf_lip : ∀ t < T, ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |ft t θ₁ - ft t θ₂| ≤ LF * ‖θ₁ - θ₂‖)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg_lip : ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |g θ₁ - g θ₂| ≤ LG * ‖θ₁ - θ₂‖)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ) :
    ∑ t ∈ Finset.range T,
        (‖oadmTheta1 h β ft g C (t + 1) - oadmTheta2 h β ft g C (t + 1)‖ ^ 2 +
          ‖oadmTheta2 h β ft g C (t + 1) - oadmTheta2 h β ft g C t‖ ^ 2) ≤
      (2 / β) * (LF + LG) * Metric.diam C * (1 + Real.log (T : ℝ)) +
        (1 + h / β) * (Metric.diam C) ^ 2 := by
  let θ₁ := oadmTheta1 h β ft g C
  let θ₂ := oadmTheta2 h β ft g C
  let lam := oadmLam h β ft g C
  have hθ₁_mem : ∀ t ≤ T, θ₁ t ∈ C := fun t ht ↦
    oadmTheta1_mem hh hβ hC_closed h0 (fun s hs ↦ hf_cont s (lt_of_lt_of_le hs ht))
      (fun s hs ↦ hf_sc s (lt_of_lt_of_le hs ht))
  have hθ₂_mem : ∀ t : ℕ, θ₂ t ∈ C := oadmTheta2_mem hβ hC_closed h0 hg_cont hg_sc
  have hstep : ∀ t ∈ Finset.range T,
      ‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2 ≤
        (2 / β) * (LF + LG) * Metric.diam C * (1 / ((t : ℝ) + 1)) +
        (1 / (β * ((t : ℝ) + 1)) ^ 2) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) +
        (‖θ₂ t - θStar‖ ^ 2 - ‖θ₂ (t + 1) - θStar‖ ^ 2) +
        (h / β) * (‖θ₁ t - θStar‖ ^ 2 - ‖θ₁ (t + 1) - θStar‖ ^ 2) := by
    intro t ht
    have htT := Finset.mem_range.mp ht
    set ρ := β * ((t : ℝ) + 1)
    have hρ : 0 < ρ := by positivity
    have hspec1 := oadmStepTheta1_spec ⟨0, h0⟩ hC_closed (hf_cont t htT) (hf_sc t htT)
      (by positivity : 0 < h + ρ + h * ((t : ℝ) + 1))
      (θ₁Prev := θ₁ t) (θ₂ := θ₂ t) (lam := lam t)
    have hspec2 := oadmStepTheta2_spec ⟨0, h0⟩ hC_closed hg_cont hg_sc
      (by positivity : 0 < β + ρ) (θ₁Next := θ₁ (t + 1)) (lam := lam t)
    rw [← oadmTheta1_succ h β ft g C t] at hspec1
    rw [← oadmTheta2_succ h β ft g C t] at hspec2
    have hcross := oadm_cross_inner_nonneg (h := h) (ft := ft) hβ hC_closed h0 hg_cont hg_sc
      hg0 hg_nonneg t
    have hpr := oadm_per_round_ineq hρ (hf_sc t htT) hg_sc (hθ₁_mem (t + 1) htT) (hθ₂_mem (t + 1))
      hθS hcross hspec1.2.1 hspec2.2.1
    dsimp only [θ₁, θ₂, lam, ρ] at hpr
    rw [← oadmStepLam_def, ← oadmLam_succ h β ft g C t] at hpr
    change ft t (θ₁ (t + 1)) + g (θ₂ (t + 1)) - (ft t θStar + g θStar) +
        (h / 2) * ‖θ₁ (t + 1) - θStar‖ ^ 2 + (β / 2) * ‖θ₂ (t + 1) - θStar‖ ^ 2 ≤
      (1 / (2 * ρ)) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) +
        (ρ / 2) * (‖θ₂ t - θStar‖ ^ 2 - ‖θ₂ (t + 1) - θStar‖ ^ 2) +
        ((h * ((t : ℝ) + 1)) / 2) * (‖θ₁ t - θStar‖ ^ 2 - ‖θ₁ (t + 1) - θStar‖ ^ 2 -
          ‖θ₁ (t + 1) - θ₁ t‖ ^ 2) -
        (ρ / 2) * (‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2) at hpr
    have hdiff_obj :
        ft t θStar + g θStar - (ft t (θ₁ (t + 1)) + g (θ₂ (t + 1))) ≤
          (LF + LG) * Metric.diam C := by
      have hf_d := (le_abs_self _).trans
        (abs_sub_le_lip_mul_diam hC_bdd (hf_lip t htT) hθS (hθ₁_mem (t + 1) htT))
      have hg_d := (le_abs_self _).trans
        (abs_sub_le_lip_mul_diam hC_bdd hg_lip hθS (hθ₂_mem (t + 1)))
      linarith
    have hdrop_sc :
        0 ≤ (h / 2) * ‖θ₁ (t + 1) - θStar‖ ^ 2 + (β / 2) * ‖θ₂ (t + 1) - θStar‖ ^ 2 +
          ((h * ((t : ℝ) + 1)) / 2) * ‖θ₁ (t + 1) - θ₁ t‖ ^ 2 := by
      positivity
    have hmul_ρ :
        (ρ / 2) * (‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2) ≤
          (LF + LG) * Metric.diam C +
            (1 / (2 * ρ)) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) +
            (ρ / 2) * (‖θ₂ t - θStar‖ ^ 2 - ‖θ₂ (t + 1) - θStar‖ ^ 2) +
            ((h * ((t : ℝ) + 1)) / 2) * (‖θ₁ t - θStar‖ ^ 2 - ‖θ₁ (t + 1) - θStar‖ ^ 2) := by
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul_ρ (by positivity : 0 ≤ 2 / ρ)
    have hL :
        (2 / ρ) * ((ρ / 2) * (‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2)) =
          ‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2 := by
      field_simp [hρ.ne']
    have hR :
        (2 / ρ) * ((LF + LG) * Metric.diam C +
            (1 / (2 * ρ)) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) +
            (ρ / 2) * (‖θ₂ t - θStar‖ ^ 2 - ‖θ₂ (t + 1) - θStar‖ ^ 2) +
            ((h * ((t : ℝ) + 1)) / 2) * (‖θ₁ t - θStar‖ ^ 2 - ‖θ₁ (t + 1) - θStar‖ ^ 2)) =
          (2 / β) * (LF + LG) * Metric.diam C * (1 / ((t : ℝ) + 1)) +
            (1 / ρ ^ 2) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) +
            (‖θ₂ t - θStar‖ ^ 2 - ‖θ₂ (t + 1) - θStar‖ ^ 2) +
            (h / β) * (‖θ₁ t - θStar‖ ^ 2 - ‖θ₁ (t + 1) - θStar‖ ^ 2) := by
      dsimp [ρ]
      have ht_pos : (t : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hρ.ne', hβ.ne', ht_pos]
    linarith
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hlog :
      (2 / β) * (LF + LG) * Metric.diam C * ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1)) ≤
        (2 / β) * (LF + LG) * Metric.diam C * (1 + Real.log (T : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (sum_inv_add_one_le_one_add_log hT) ?_
    have hnonneg : 0 ≤ (LF + LG) * Metric.diam C := by
      have hft_d := abs_sub_le_lip_mul_diam hC_bdd (hf_lip 0 hT) h0 h0
      have hg_d := abs_sub_le_lip_mul_diam hC_bdd hg_lip h0 h0
      simp only [sub_self, abs_zero] at hft_d hg_d
      linarith
    have := mul_le_mul_of_nonneg_left hnonneg (by positivity : 0 ≤ 2 / β)
    linarith
  have hlam :
      ∑ t ∈ Finset.range T, (1 / (β * ((t : ℝ) + 1)) ^ 2) * (‖lam t‖ ^ 2 - ‖lam (t + 1)‖ ^ 2) ≤
        0 := by
    refine telescoping_weighted_nonneg_le_zero (by simp [lam]) (fun t ↦ sq_nonneg _)
      (fun t ↦ by positivity) (fun t ↦ ?_) T
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hle : β * ((t : ℝ) + 1) ≤ β * (((t + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      nlinarith [hβ]
    nlinarith [show 0 < β * ((t : ℝ) + 1) by positivity]
  have htel2 :
      ∑ t ∈ Finset.range T, (‖θ₂ t - θStar‖ ^ 2 - ‖θ₂ (t + 1) - θStar‖ ^ 2) ≤
        (Metric.diam C) ^ 2 := by
    have heq := Finset.sum_range_sub' (fun t : ℕ ↦ ‖θ₂ t - θStar‖ ^ 2) T
    have hpos : 0 ≤ ‖θ₂ T - θStar‖ ^ 2 := sq_nonneg _
    have hdiam : ‖θ₂ 0 - θStar‖ ^ 2 ≤ (Metric.diam C) ^ 2 := by
      have hd : ‖θ₂ 0 - θStar‖ ≤ Metric.diam C := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hC_bdd (hθ₂_mem 0) hθS
      nlinarith [norm_nonneg (θ₂ 0 - θStar), Metric.diam_nonneg (s := C)]
    linarith
  have htel1 :
      (h / β) * ∑ t ∈ Finset.range T, (‖θ₁ t - θStar‖ ^ 2 - ‖θ₁ (t + 1) - θStar‖ ^ 2) ≤
        (h / β) * (Metric.diam C) ^ 2 := by
    have heq := Finset.sum_range_sub' (fun t : ℕ ↦ ‖θ₁ t - θStar‖ ^ 2) T
    have hpos : 0 ≤ ‖θ₁ T - θStar‖ ^ 2 := sq_nonneg _
    have hdiam : ‖θ₁ 0 - θStar‖ ^ 2 ≤ (Metric.diam C) ^ 2 := by
      have hd : ‖θ₁ 0 - θStar‖ ≤ Metric.diam C := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hC_bdd (hθ₁_mem 0 (Nat.zero_le T)) hθS
      nlinarith [norm_nonneg (θ₁ 0 - θStar), Metric.diam_nonneg (s := C)]
    have hsub_le : ∑ t ∈ Finset.range T, (‖θ₁ t - θStar‖ ^ 2 - ‖θ₁ (t + 1) - θStar‖ ^ 2) ≤
        (Metric.diam C) ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_left hsub_le (by positivity)
  have hid_diam :
      (1 + h / β) * (Metric.diam C) ^ 2 =
        (Metric.diam C) ^ 2 + (h / β) * (Metric.diam C) ^ 2 := by ring
  dsimp only [θ₁, θ₂, lam] at hsum hlog hlam htel2 htel1
  simp only [Finset.sum_add_distrib]
  linarith

private theorem norm_sum_sq_le_card_mul_sum_norm_sq {d : ℕ}
    (s : Finset ℕ) (u : ℕ → EuclideanSpace ℝ (Fin d)) :
    ‖∑ t ∈ s, u t‖ ^ 2 ≤ (s.card : ℝ) * ∑ t ∈ s, ‖u t‖ ^ 2 := by
  have htri : ‖∑ t ∈ s, u t‖ ≤ ∑ t ∈ s, ‖u t‖ := norm_sum_le s u
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ (1 : ℝ)) (fun t ↦ ‖u t‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hnonneg : 0 ≤ ‖∑ t ∈ s, u t‖ := norm_nonneg _
  have hsq : ‖∑ t ∈ s, u t‖ ^ 2 ≤
      (Real.sqrt (s.card : ℝ) * Real.sqrt (∑ t ∈ s, ‖u t‖ ^ 2)) ^ 2 := by
    nlinarith [htri.trans hcs]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  exact hsq

/-- Deterministic $O(\log T / T)$ feasibility bound for the time-averaged OADM iterates
(`suppl.tex`, lines 70--85; ``), using the repaired feasibility sum bound. -/
theorem oadm_avg_feasibility_sq_le {d : ℕ} {h β LF LG : ℝ}
    {ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hT : 1 ≤ T) (hh : 0 < h) (hβ : 0 < β)
    (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθS : θStar ∈ C)
    (hf_cont : ∀ t < T, ContinuousOn (ft t) C)
    (hf_sc : ∀ t < T, StrongConvexOn C h (ft t))
    (hf_lip : ∀ t < T, ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |ft t θ₁ - ft t θ₂| ≤ LF * ‖θ₁ - θ₂‖)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg_lip : ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |g θ₁ - g θ₂| ≤ LG * ‖θ₁ - θ₂‖)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ) :
    ‖oadmAvgTheta1 h β ft g C T - oadmAvgTheta2 h β ft g C T‖ ^ 2 ≤
      (2 / (T : ℝ)) *
        ((2 / β) * (LF + LG) * Metric.diam C * (1 + Real.log (T : ℝ)) +
          (1 + h / β) * (Metric.diam C) ^ 2) := by
  let θ₁ := oadmTheta1 h β ft g C
  let θ₂ := oadmTheta2 h β ft g C
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsplit :
      oadmAvgTheta1 h β ft g C T - oadmAvgTheta2 h β ft g C T =
        (1 / (T : ℝ)) •
          ((∑ t ∈ Finset.range T, (θ₁ t - θ₂ t)) +
            (∑ t ∈ Finset.range T, (θ₂ t - θ₂ (t + 1)))) := by
    rw [oadmAvgTheta1_def, oadmAvgTheta2_def, ← smul_sub, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    abel
  have hquad_add : ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    rw [norm_add_sq_real]
    nlinarith [real_inner_le_norm x y, sq_nonneg (‖x‖ - ‖y‖)]
  have hnorm_eq :
      ‖oadmAvgTheta1 h β ft g C T - oadmAvgTheta2 h β ft g C T‖ ^ 2 =
        (1 / (T : ℝ) ^ 2) *
          ‖(∑ t ∈ Finset.range T, (θ₁ t - θ₂ t)) +
            (∑ t ∈ Finset.range T, (θ₂ t - θ₂ (t + 1)))‖ ^ 2 := by
    rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    congr 1
    field_simp [hTpos.ne']
  have hsum_shift :
      ∑ t ∈ Finset.range T, ‖θ₁ t - θ₂ t‖ ^ 2 ≤
        ∑ t ∈ Finset.range T, ‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    rw [Finset.sum_range_succ']
    simp only [θ₁, θ₂, oadmTheta1_zero, oadmTheta2_zero, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg ‖oadmTheta1 h β ft g C (m + 1) - oadmTheta2 h β ft g C (m + 1)‖]
  have hsum_rev :
      ∑ t ∈ Finset.range T, ‖θ₂ t - θ₂ (t + 1)‖ ^ 2 =
        ∑ t ∈ Finset.range T, ‖θ₂ (t + 1) - θ₂ t‖ ^ 2 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [norm_sub_rev]
  have hcs1 := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.range T) (fun t ↦ θ₁ t - θ₂ t)
  have hcs2 := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.range T) (fun t ↦ θ₂ t - θ₂ (t + 1))
  simp only [Finset.card_range] at hcs1 hcs2
  have hcomb :
      ‖oadmAvgTheta1 h β ft g C T - oadmAvgTheta2 h β ft g C T‖ ^ 2 ≤
        (2 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 + ‖θ₂ (t + 1) - θ₂ t‖ ^ 2) := by
    rw [hnorm_eq, Finset.sum_add_distrib]
    have hq := hquad_add (∑ t ∈ Finset.range T, (θ₁ t - θ₂ t))
      (∑ t ∈ Finset.range T, (θ₂ t - θ₂ (t + 1)))
    have h12 :
        ‖(∑ t ∈ Finset.range T, (θ₁ t - θ₂ t)) +
            (∑ t ∈ Finset.range T, (θ₂ t - θ₂ (t + 1)))‖ ^ 2 ≤
          2 * (T : ℝ) * (∑ t ∈ Finset.range T, ‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 +
            ∑ t ∈ Finset.range T, ‖θ₂ (t + 1) - θ₂ t‖ ^ 2) := by
      have hcs1' :
          ‖∑ t ∈ Finset.range T, (θ₁ t - θ₂ t)‖ ^ 2 ≤
            (T : ℝ) * ∑ t ∈ Finset.range T, ‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 :=
        hcs1.trans (mul_le_mul_of_nonneg_left hsum_shift hTpos.le)
      have hcs2' :
          ‖∑ t ∈ Finset.range T, (θ₂ t - θ₂ (t + 1))‖ ^ 2 ≤
            (T : ℝ) * ∑ t ∈ Finset.range T, ‖θ₂ (t + 1) - θ₂ t‖ ^ 2 := by
        simpa [hsum_rev] using hcs2
      rw [mul_add, mul_assoc, mul_assoc]
      linarith [hq, hcs1', hcs2']
    have hmul := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 1 / (T : ℝ) ^ 2)
    have hid :
        (1 / (T : ℝ) ^ 2) * (2 * (T : ℝ) *
            (∑ t ∈ Finset.range T, ‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 +
              ∑ t ∈ Finset.range T, ‖θ₂ (t + 1) - θ₂ t‖ ^ 2)) =
          (2 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖θ₁ (t + 1) - θ₂ (t + 1)‖ ^ 2 +
            ∑ t ∈ Finset.range T, ‖θ₂ (t + 1) - θ₂ t‖ ^ 2) := by
      field_simp [hTpos.ne']
    linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_left
    (oadm_feasibility_sum_le hT hh hβ hC_closed hC_bdd h0 hθS hf_cont hf_sc hf_lip
      hg_cont hg_sc hg_lip hg0 hg_nonneg) (by positivity))

end Papers.arxiv_2106_10759
