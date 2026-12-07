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

public import Papers.arxiv_2106_10759.OnlineAdmm

import Mathlib.Analysis.Convex.Combination

/-!
# Online ADMM Update Operators, Iterate Sequence, and Feasibility Invariants

This module defines the constrained OADM update steps `(10a)--(10c)` (using the unscaled
Wang--Banerjee dual update $\lambda_{t+1} = \lambda_t + \rho_t (\theta_1^{t+1} -
\theta_2^{t+1})$), proves completed-square equivalences and optimality characterizations for the
$\theta_1$- and $\theta_2$-updates, and establishes membership and prefix-dependence properties for
the iterate sequence and its time averages for Moharrer, Kamran, Yeh, and Ioannidis, *Robust
Regression via Model Based Methods* (`arXiv:2106.10759v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10759.oadmTheta1Obj_eq_completed_square` and
  `Papers.arxiv_2106_10759.oadmTheta2Obj_eq_completed_square`: equivalence between the augmented
  Lagrangian form and the scaled-dual completed-square updates `(10a)--(10b)`.
- `Papers.arxiv_2106_10759.oadmStepTheta1`, `Papers.arxiv_2106_10759.oadmStepTheta2`,
  `Papers.arxiv_2106_10759.oadmStepLam`, `Papers.arxiv_2106_10759.oadmScaledDual`,
  `Papers.arxiv_2106_10759.oadmStepTheta1_spec`, and
  `Papers.arxiv_2106_10759.oadmStepTheta2_spec`: update operators and their unique-minimizer
  specifications.
- `Papers.arxiv_2106_10759.oadmIterates`, `Papers.arxiv_2106_10759.oadmTheta1`,
  `Papers.arxiv_2106_10759.oadmTheta2`, `Papers.arxiv_2106_10759.oadmLam`,
  `Papers.arxiv_2106_10759.oadmAvgTheta1`, `Papers.arxiv_2106_10759.oadmAvgTheta2`,
  `Papers.arxiv_2106_10759.oadmIterates_congr`, `Papers.arxiv_2106_10759.oadmTheta1_mem`,
  `Papers.arxiv_2106_10759.oadmTheta2_mem`, `Papers.arxiv_2106_10759.oadmAvgTheta1_mem`, and
  `Papers.arxiv_2106_10759.oadmAvgTheta2_mem`: iterate definitions, prefix dependence, and
  feasibility invariants on $\mathcal{C}$.

## Source correspondence

- SADM update steps `(10a)--(10c)` and averaged iterates: `main.tex`, lines 479--487 and 569--571.
- Constrained $\theta_1, \theta_2$ updates and $(0, 0, 0)$ initialization: `suppl.tex`, lines
  231--239.
-/

public section

namespace Papers.arxiv_2106_10759

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Completed-Square Equivalences and OADM Update Operators -/

private noncomputable def oadmTheta1Obj {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ γ : ℝ) (θ₁Prev θ₂ lam θ₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f θ₁ + ⟪lam, θ₁ - θ₂⟫_ℝ + (ρ / 2) * ‖θ₁ - θ₂‖ ^ 2 + (γ / 2) * ‖θ₁ - θ₁Prev‖ ^ 2

private noncomputable def oadmTheta2Obj {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ) (θ₁Next lam θ₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g θ₂ + ⟪lam, θ₁Next - θ₂⟫_ℝ + (ρ / 2) * ‖θ₁Next - θ₂‖ ^ 2

/-- Completed-square equivalence for the $\theta_1$-update objective `(10a)` (`main.tex`,
line 482). -/
theorem oadmTheta1Obj_eq_completed_square {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (γ : ℝ) (θ₁Prev θ₂ lam θ₁ : EuclideanSpace ℝ (Fin d)) :
    f θ₁ + ⟪lam, θ₁ - θ₂⟫_ℝ + (ρ / 2) * ‖θ₁ - θ₂‖ ^ 2 + (γ / 2) * ‖θ₁ - θ₁Prev‖ ^ 2 =
      f θ₁ + (ρ / 2) * ‖θ₁ - θ₂ + ρ⁻¹ • lam‖ ^ 2 + (γ / 2) * ‖θ₁ - θ₁Prev‖ ^ 2 -
        (2 * ρ)⁻¹ * ‖lam‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, real_inner_comm (θ₁ - θ₂)]
  simp only [mul_pow, sq_abs, inv_pow]
  field_simp [hρ]
  ring

/-- Completed-square equivalence for the $\theta_2$-update objective `(10b)` (`main.tex`,
line 483). -/
theorem oadmTheta2Obj_eq_completed_square {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (θ₁Next lam θ₂ : EuclideanSpace ℝ (Fin d)) :
    g θ₂ + ⟪lam, θ₁Next - θ₂⟫_ℝ + (ρ / 2) * ‖θ₁Next - θ₂‖ ^ 2 =
      g θ₂ + (ρ / 2) * ‖θ₁Next - θ₂ + ρ⁻¹ • lam‖ ^ 2 - (2 * ρ)⁻¹ * ‖lam‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    real_inner_comm (θ₁Next - θ₂)]
  simp only [mul_pow, sq_abs, inv_pow]
  field_simp [hρ]
  ring

/-- Single constrained OADM primal $\theta_1$-update step `(10a)` (`main.tex`, line 482). -/
noncomputable def oadmStepTheta1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ γ : ℝ)
    (θ₁Prev θ₂ lam : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃! z : EuclideanSpace ℝ (Fin d),
      z ∈ C ∧ ∀ w ∈ C, oadmTheta1Obj f ρ γ θ₁Prev θ₂ lam z ≤
        oadmTheta1Obj f ρ γ θ₁Prev θ₂ lam w
  then Classical.choose h
  else 0

/-- Single constrained OADM primal $\theta_2$-update step `(10b)` (`main.tex`, line 483). -/
noncomputable def oadmStepTheta2 {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (θ₁Next lam : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃! z : EuclideanSpace ℝ (Fin d),
      z ∈ C ∧ ∀ w ∈ C, oadmTheta2Obj g ρ θ₁Next lam z ≤ oadmTheta2Obj g ρ θ₁Next lam w
  then Classical.choose h
  else 0

/-- Unscaled OADM dual update $\lambda_{t+1} = \lambda_t + \rho (\theta_1^{t+1} -
\theta_2^{t+1})$. -/
def oadmStepLam {d : ℕ} (ρ : ℝ) (θ₁Next θ₂Next lam : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  lam + ρ • (θ₁Next - θ₂Next)

theorem oadmStepLam_def {d : ℕ} (ρ : ℝ) (θ₁Next θ₂Next lam : EuclideanSpace ℝ (Fin d)) :
    oadmStepLam ρ θ₁Next θ₂Next lam = lam + ρ • (θ₁Next - θ₂Next) := by
  rfl

/-- Scaled dual variable $u_t = \rho_t^{-1} \lambda_t$ with $\rho_t = \beta (t + 1)$. -/
noncomputable def oadmScaledDual {d : ℕ} (β : ℝ) (t : ℕ)
    (lam : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (β * ((t : ℝ) + 1))⁻¹ • lam

theorem oadmScaledDual_def {d : ℕ} (β : ℝ) (t : ℕ) (lam : EuclideanSpace ℝ (Fin d)) :
    oadmScaledDual β t lam = (β * ((t : ℝ) + 1))⁻¹ • lam := by
  rfl

theorem oadmStepTheta1_spec {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {ρ γ μ : ℝ}
    {θ₁Prev θ₂ lam : EuclideanSpace ℝ (Fin d)}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hf_cont : ContinuousOn f C) (hf_sc : StrongConvexOn C μ f)
    (hμ : 0 < μ + ρ + γ) :
    let θ₁Next := oadmStepTheta1 f C ρ γ θ₁Prev θ₂ lam
    θ₁Next ∈ C ∧
      (∀ w ∈ C,
        f θ₁Next + ⟪lam, θ₁Next - θ₂⟫_ℝ + (ρ / 2) * ‖θ₁Next - θ₂‖ ^ 2 +
          (γ / 2) * ‖θ₁Next - θ₁Prev‖ ^ 2 ≤
        f w + ⟪lam, w - θ₂⟫_ℝ + (ρ / 2) * ‖w - θ₂‖ ^ 2 + (γ / 2) * ‖w - θ₁Prev‖ ^ 2) ∧
      (ρ ≠ 0 → ∀ w ∈ C,
        f θ₁Next + (ρ / 2) * ‖θ₁Next - θ₂ + ρ⁻¹ • lam‖ ^ 2 +
          (γ / 2) * ‖θ₁Next - θ₁Prev‖ ^ 2 ≤
        f w + (ρ / 2) * ‖w - θ₂ + ρ⁻¹ • lam‖ ^ 2 + (γ / 2) * ‖w - θ₁Prev‖ ^ 2) := by
  have hcont : ContinuousOn (oadmTheta1Obj f ρ γ θ₁Prev θ₂ lam) C := by
    have h1 : Continuous (fun θ₁ : EuclideanSpace ℝ (Fin d) ↦ ⟪lam, θ₁ - θ₂⟫_ℝ) :=
      continuous_const.inner (continuous_id.sub continuous_const)
    have h2 : Continuous (fun θ₁ : EuclideanSpace ℝ (Fin d) ↦ (ρ / 2) * ‖θ₁ - θ₂‖ ^ 2) :=
      continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2)
    have h3 : Continuous (fun θ₁ : EuclideanSpace ℝ (Fin d) ↦ (γ / 2) * ‖θ₁ - θ₁Prev‖ ^ 2) :=
      continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2)
    exact ((hf_cont.add h1.continuousOn).add h2.continuousOn).add h3.continuousOn
  have hsc : StrongConvexOn C (μ + ρ + γ) (oadmTheta1Obj f ρ γ θ₁Prev θ₂ lam) := by
    have h1 : StrongConvexOn C μ (fun θ₁ ↦ f θ₁ + ⟪lam, θ₁ - θ₂⟫_ℝ) := by
      rw [strongConvexOn_iff_convex] at hf_sc ⊢
      refine ⟨hf_sc.1, fun u hu v hv s t hs ht hst ↦ ?_⟩
      have hbase := hf_sc.2 hu hv hs ht hst
      simp only [smul_eq_mul] at hbase ⊢
      have hsub : (s • u + t • v) - θ₂ = s • (u - θ₂) + t • (v - θ₂) := by
        calc (s • u + t • v) - θ₂
            = (s • u + t • v) - (1 : ℝ) • θ₂ := by rw [one_smul]
          _ = (s • u + t • v) - (s + t) • θ₂ := by rw [hst]
          _ = s • (u - θ₂) + t • (v - θ₂) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      linarith
    have h2 : StrongConvexOn C (μ + ρ)
        (fun θ₁ ↦ f θ₁ + ⟪lam, θ₁ - θ₂⟫_ℝ + (ρ / 2) * ‖θ₁ - θ₂‖ ^ 2) := by
      rw [strongConvexOn_iff_convex] at h1 ⊢
      refine ⟨h1.1, fun u hu v hv s t hs ht hst ↦ ?_⟩
      have hbase := h1.2 hu hv hs ht hst
      simp only [smul_eq_mul] at hbase ⊢
      have hq : ∀ z : EuclideanSpace ℝ (Fin d),
          (ρ / 2) * ‖z - θ₂‖ ^ 2 - (ρ / 2) * ‖z‖ ^ 2 = -ρ * ⟪z, θ₂⟫_ℝ + (ρ / 2) * ‖θ₂‖ ^ 2 := by
        intro z; rw [norm_sub_sq_real]; ring
      have hs' : ∀ z : EuclideanSpace ℝ (Fin d),
          (f z + ⟪lam, z - θ₂⟫_ℝ + (ρ / 2) * ‖z - θ₂‖ ^ 2) - (μ + ρ) / 2 * ‖z‖ ^ 2 =
            ((f z + ⟪lam, z - θ₂⟫_ℝ) - μ / 2 * ‖z‖ ^ 2) +
              (-ρ * ⟪z, θ₂⟫_ℝ + (ρ / 2) * ‖θ₂‖ ^ 2) := fun z ↦ by
        linarith [hq z]
      rw [hs' (s • u + t • v), hs' u, hs' v, inner_add_left, real_inner_smul_left,
        real_inner_smul_left]
      have haff : -ρ * (s * ⟪u, θ₂⟫_ℝ + t * ⟪v, θ₂⟫_ℝ) + (ρ / 2) * ‖θ₂‖ ^ 2 =
          s * (-ρ * ⟪u, θ₂⟫_ℝ + (ρ / 2) * ‖θ₂‖ ^ 2) +
            t * (-ρ * ⟪v, θ₂⟫_ℝ + (ρ / 2) * ‖θ₂‖ ^ 2) := by
        calc -ρ * (s * ⟪u, θ₂⟫_ℝ + t * ⟪v, θ₂⟫_ℝ) + (ρ / 2) * ‖θ₂‖ ^ 2
            = -ρ * (s * ⟪u, θ₂⟫_ℝ + t * ⟪v, θ₂⟫_ℝ) + (1 : ℝ) * ((ρ / 2) * ‖θ₂‖ ^ 2) := by
              rw [one_mul]
          _ = -ρ * (s * ⟪u, θ₂⟫_ℝ + t * ⟪v, θ₂⟫_ℝ) + (s + t) * ((ρ / 2) * ‖θ₂‖ ^ 2) := by rw [hst]
          _ = s * (-ρ * ⟪u, θ₂⟫_ℝ + (ρ / 2) * ‖θ₂‖ ^ 2) +
                t * (-ρ * ⟪v, θ₂⟫_ℝ + (ρ / 2) * ‖θ₂‖ ^ 2) := by ring
      linarith
    rw [strongConvexOn_iff_convex] at h2 ⊢
    refine ⟨h2.1, fun u hu v hv s t hs ht hst ↦ ?_⟩
    have hbase := h2.2 hu hv hs ht hst
    simp only [smul_eq_mul] at hbase ⊢
    have hq : ∀ z : EuclideanSpace ℝ (Fin d),
        (γ / 2) * ‖z - θ₁Prev‖ ^ 2 - (γ / 2) * ‖z‖ ^ 2 =
          -γ * ⟪z, θ₁Prev⟫_ℝ + (γ / 2) * ‖θ₁Prev‖ ^ 2 := fun z ↦ by
      rw [norm_sub_sq_real]; ring
    have hs' : ∀ z : EuclideanSpace ℝ (Fin d),
        oadmTheta1Obj f ρ γ θ₁Prev θ₂ lam z - (μ + ρ + γ) / 2 * ‖z‖ ^ 2 =
          ((f z + ⟪lam, z - θ₂⟫_ℝ + (ρ / 2) * ‖z - θ₂‖ ^ 2) - (μ + ρ) / 2 * ‖z‖ ^ 2) +
            (-γ * ⟪z, θ₁Prev⟫_ℝ + (γ / 2) * ‖θ₁Prev‖ ^ 2) := fun z ↦ by
      dsimp [oadmTheta1Obj]; linarith [hq z]
    rw [hs' (s • u + t • v), hs' u, hs' v, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    have haff : -γ * (s * ⟪u, θ₁Prev⟫_ℝ + t * ⟪v, θ₁Prev⟫_ℝ) + (γ / 2) * ‖θ₁Prev‖ ^ 2 =
        s * (-γ * ⟪u, θ₁Prev⟫_ℝ + (γ / 2) * ‖θ₁Prev‖ ^ 2) +
          t * (-γ * ⟪v, θ₁Prev⟫_ℝ + (γ / 2) * ‖θ₁Prev‖ ^ 2) := by
      calc -γ * (s * ⟪u, θ₁Prev⟫_ℝ + t * ⟪v, θ₁Prev⟫_ℝ) + (γ / 2) * ‖θ₁Prev‖ ^ 2
          = -γ * (s * ⟪u, θ₁Prev⟫_ℝ + t * ⟪v, θ₁Prev⟫_ℝ) +
              (1 : ℝ) * ((γ / 2) * ‖θ₁Prev‖ ^ 2) := by rw [one_mul]
        _ = -γ * (s * ⟪u, θ₁Prev⟫_ℝ + t * ⟪v, θ₁Prev⟫_ℝ) +
              (s + t) * ((γ / 2) * ‖θ₁Prev‖ ^ 2) := by rw [hst]
        _ = s * (-γ * ⟪u, θ₁Prev⟫_ℝ + (γ / 2) * ‖θ₁Prev‖ ^ 2) +
              t * (-γ * ⟪v, θ₁Prev⟫_ℝ + (γ / 2) * ‖θ₁Prev‖ ^ 2) := by ring
    linarith
  have hex := oadm_existsUnique_isMinOn_of_strongConvexOn hC_ne hC_closed hcont hsc hμ
  dsimp only [oadmStepTheta1]
  rw [dite_eq_left hex]
  have hspec := (Classical.choose_spec hex).1
  refine ⟨hspec.1, hspec.2, fun hρ_ne w hw ↦ ?_⟩
  have hmin := hspec.2 w hw
  dsimp [oadmTheta1Obj] at hmin
  rw [oadmTheta1Obj_eq_completed_square f hρ_ne γ θ₁Prev θ₂ lam,
    oadmTheta1Obj_eq_completed_square f hρ_ne γ θ₁Prev θ₂ lam] at hmin
  exact (sub_le_sub_iff_right _).mp hmin

theorem oadmStepTheta2_spec {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {ρ μ : ℝ}
    {θ₁Next lam : EuclideanSpace ℝ (Fin d)}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C μ g)
    (hμ : 0 < μ + ρ) :
    let θ₂Next := oadmStepTheta2 g C ρ θ₁Next lam
    θ₂Next ∈ C ∧
      (∀ w ∈ C,
        g θ₂Next + ⟪lam, θ₁Next - θ₂Next⟫_ℝ + (ρ / 2) * ‖θ₁Next - θ₂Next‖ ^ 2 ≤
        g w + ⟪lam, θ₁Next - w⟫_ℝ + (ρ / 2) * ‖θ₁Next - w‖ ^ 2) ∧
      (ρ ≠ 0 → ∀ w ∈ C,
        g θ₂Next + (ρ / 2) * ‖θ₁Next - θ₂Next + ρ⁻¹ • lam‖ ^ 2 ≤
        g w + (ρ / 2) * ‖θ₁Next - w + ρ⁻¹ • lam‖ ^ 2) := by
  have hcont : ContinuousOn (oadmTheta2Obj g ρ θ₁Next lam) C := by
    have h1 : Continuous (fun θ₂ : EuclideanSpace ℝ (Fin d) ↦ ⟪lam, θ₁Next - θ₂⟫_ℝ) :=
      continuous_const.inner (continuous_const.sub continuous_id)
    have h2 : Continuous (fun θ₂ : EuclideanSpace ℝ (Fin d) ↦ (ρ / 2) * ‖θ₁Next - θ₂‖ ^ 2) :=
      continuous_const.mul (((continuous_const.sub continuous_id).norm).pow 2)
    exact (hg_cont.add h1.continuousOn).add h2.continuousOn
  have hsc : StrongConvexOn C (μ + ρ) (oadmTheta2Obj g ρ θ₁Next lam) := by
    rw [strongConvexOn_iff_convex] at hg_sc ⊢
    refine ⟨hg_sc.1, fun u hu v hv s t hs ht hst ↦ ?_⟩
    have hbase := hg_sc.2 hu hv hs ht hst
    simp only [smul_eq_mul] at hbase ⊢
    have hsub : θ₁Next - (s • u + t • v) = s • (θ₁Next - u) + t • (θ₁Next - v) := by
      calc θ₁Next - (s • u + t • v)
          = (1 : ℝ) • θ₁Next - (s • u + t • v) := by rw [one_smul]
        _ = (s + t) • θ₁Next - (s • u + t • v) := by rw [hst]
        _ = s • (θ₁Next - u) + t • (θ₁Next - v) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hq : ∀ z : EuclideanSpace ℝ (Fin d),
        (ρ / 2) * ‖θ₁Next - z‖ ^ 2 - (ρ / 2) * ‖z‖ ^ 2 =
          -ρ * ⟪z, θ₁Next⟫_ℝ + (ρ / 2) * ‖θ₁Next‖ ^ 2 := fun z ↦ by
      rw [norm_sub_rev θ₁Next z, norm_sub_sq_real]; ring
    have hs' : ∀ z : EuclideanSpace ℝ (Fin d),
        oadmTheta2Obj g ρ θ₁Next lam z - (μ + ρ) / 2 * ‖z‖ ^ 2 =
          (g z - μ / 2 * ‖z‖ ^ 2) + ⟪lam, θ₁Next - z⟫_ℝ +
            (-ρ * ⟪z, θ₁Next⟫_ℝ + (ρ / 2) * ‖θ₁Next‖ ^ 2) := fun z ↦ by
      dsimp [oadmTheta2Obj]; linarith [hq z]
    rw [hs' (s • u + t • v), hs' u, hs' v, hsub, inner_add_right, inner_smul_right,
      inner_smul_right, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have haff : -ρ * (s * ⟪u, θ₁Next⟫_ℝ + t * ⟪v, θ₁Next⟫_ℝ) + (ρ / 2) * ‖θ₁Next‖ ^ 2 =
        s * (-ρ * ⟪u, θ₁Next⟫_ℝ + (ρ / 2) * ‖θ₁Next‖ ^ 2) +
          t * (-ρ * ⟪v, θ₁Next⟫_ℝ + (ρ / 2) * ‖θ₁Next‖ ^ 2) := by
      calc -ρ * (s * ⟪u, θ₁Next⟫_ℝ + t * ⟪v, θ₁Next⟫_ℝ) + (ρ / 2) * ‖θ₁Next‖ ^ 2
          = -ρ * (s * ⟪u, θ₁Next⟫_ℝ + t * ⟪v, θ₁Next⟫_ℝ) +
              (1 : ℝ) * ((ρ / 2) * ‖θ₁Next‖ ^ 2) := by rw [one_mul]
        _ = -ρ * (s * ⟪u, θ₁Next⟫_ℝ + t * ⟪v, θ₁Next⟫_ℝ) +
              (s + t) * ((ρ / 2) * ‖θ₁Next‖ ^ 2) := by rw [hst]
        _ = s * (-ρ * ⟪u, θ₁Next⟫_ℝ + (ρ / 2) * ‖θ₁Next‖ ^ 2) +
              t * (-ρ * ⟪v, θ₁Next⟫_ℝ + (ρ / 2) * ‖θ₁Next‖ ^ 2) := by ring
    linarith
  have hex := oadm_existsUnique_isMinOn_of_strongConvexOn hC_ne hC_closed hcont hsc hμ
  dsimp only [oadmStepTheta2]
  rw [dite_eq_left hex]
  have hspec := (Classical.choose_spec hex).1
  refine ⟨hspec.1, hspec.2, fun hρ_ne w hw ↦ ?_⟩
  have hmin := hspec.2 w hw
  dsimp [oadmTheta2Obj] at hmin
  rw [oadmTheta2Obj_eq_completed_square g hρ_ne θ₁Next lam,
    oadmTheta2Obj_eq_completed_square g hρ_ne θ₁Next lam] at hmin
  exact (sub_le_sub_iff_right _).mp hmin

/-! ### General OADM Iterates and Feasibility Invariants -/

/-- General 0-indexed constrained OADM iterate sequence $(\theta_1^t, \theta_2^t, \lambda_t)$
starting from $(0, 0, 0)$ with $\rho_t = \beta (t + 1)$ and $\gamma_t = h (t + 1)$. -/
noncomputable def oadmIterates {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (0, 0, 0)
  | t + 1 =>
    let prev := oadmIterates h β ft g C t
    let ρ := β * ((t : ℝ) + 1)
    let γ := h * ((t : ℝ) + 1)
    let θ₁Next := oadmStepTheta1 (ft t) C ρ γ prev.1 prev.2.1 prev.2.2
    let θ₂Next := oadmStepTheta2 g C ρ θ₁Next prev.2.2
    let lamNext := oadmStepLam ρ θ₁Next θ₂Next prev.2.2
    (θ₁Next, θ₂Next, lamNext)

/-- First primal OADM iterate $\theta_1^t$. -/
noncomputable def oadmTheta1 {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (oadmIterates h β ft g C t).1

/-- Second primal OADM iterate $\theta_2^t$. -/
noncomputable def oadmTheta2 {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (oadmIterates h β ft g C t).2.1

/-- Dual OADM iterate $\lambda^t$. -/
noncomputable def oadmLam {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (oadmIterates h β ft g C t).2.2

theorem oadmTheta1_def {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ) :
    oadmTheta1 h β ft g C t = (oadmIterates h β ft g C t).1 := by
  rfl

theorem oadmTheta2_def {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ) :
    oadmTheta2 h β ft g C t = (oadmIterates h β ft g C t).2.1 := by
  rfl

theorem oadmLam_def {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ) :
    oadmLam h β ft g C t = (oadmIterates h β ft g C t).2.2 := by
  rfl

theorem oadmIterates_zero {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    oadmIterates h β ft g C 0 = (0, 0, 0) := by
  rfl

@[simp]
theorem oadmTheta1_zero {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    oadmTheta1 h β ft g C 0 = 0 := by
  rfl

@[simp]
theorem oadmTheta2_zero {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    oadmTheta2 h β ft g C 0 = 0 := by
  rfl

@[simp]
theorem oadmLam_zero {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    oadmLam h β ft g C 0 = 0 := by
  rfl

theorem oadmTheta1_succ {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ) :
    oadmTheta1 h β ft g C (t + 1) =
      oadmStepTheta1 (ft t) C (β * ((t : ℝ) + 1)) (h * ((t : ℝ) + 1))
        (oadmTheta1 h β ft g C t) (oadmTheta2 h β ft g C t) (oadmLam h β ft g C t) := by
  rfl

theorem oadmTheta2_succ {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ) :
    oadmTheta2 h β ft g C (t + 1) =
      oadmStepTheta2 g C (β * ((t : ℝ) + 1))
        (oadmTheta1 h β ft g C (t + 1)) (oadmLam h β ft g C t) := by
  rfl

theorem oadmLam_succ {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ) :
    oadmLam h β ft g C (t + 1) =
      oadmStepLam (β * ((t : ℝ) + 1))
        (oadmTheta1 h β ft g C (t + 1)) (oadmTheta2 h β ft g C (t + 1))
        (oadmLam h β ft g C t) := by
  rfl

/-- Prefix dependence: the iterate at index $t$ depends only on $f_0, \dots, f_{t - 1}$. -/
theorem oadmIterates_congr {d : ℕ} (h β : ℝ)
    (ft₁ ft₂ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ)
    (hft : ∀ s < t, ft₁ s = ft₂ s) :
    oadmIterates h β ft₁ g C t = oadmIterates h β ft₂ g C t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih fun s hs ↦ hft s (Nat.lt_succ_of_lt hs)
    have hcurr : ft₁ t = ft₂ t := hft t (Nat.lt_succ_self t)
    simp only [oadmIterates, hprev, hcurr]

theorem oadmTheta1_congr {d : ℕ} (h β : ℝ)
    (ft₁ ft₂ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (t : ℕ)
    (hft : ∀ s < t, ft₁ s = ft₂ s) :
    oadmTheta1 h β ft₁ g C t = oadmTheta1 h β ft₂ g C t :=
  congrArg Prod.fst (oadmIterates_congr h β ft₁ ft₂ g C t hft)

theorem oadmTheta1_mem {d : ℕ} {h β : ℝ}
    {ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hh : 0 < h) (hβ : 0 < β) (hC_closed : IsClosed C) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C)
    {t : ℕ}
    (hf_cont : ∀ s < t, ContinuousOn (ft s) C)
    (hf_sc : ∀ s < t, StrongConvexOn C h (ft s)) :
    oadmTheta1 h β ft g C t ∈ C := by
  cases t with
  | zero => simpa using h0
  | succ s =>
    have hspec := oadmStepTheta1_spec ⟨0, h0⟩ hC_closed
      (hf_cont s (Nat.lt_succ_self s)) (hf_sc s (Nat.lt_succ_self s))
      (by positivity : 0 < h + β * ((s : ℝ) + 1) + h * ((s : ℝ) + 1))
      (θ₁Prev := oadmTheta1 h β ft g C s) (θ₂ := oadmTheta2 h β ft g C s)
      (lam := oadmLam h β ft g C s)
    rw [← oadmTheta1_succ] at hspec
    exact hspec.1

theorem oadmTheta2_mem {d : ℕ} {h β : ℝ}
    {ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hβ : 0 < β) (hC_closed : IsClosed C) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g) (t : ℕ) :
    oadmTheta2 h β ft g C t ∈ C := by
  cases t with
  | zero => simpa using h0
  | succ s =>
    have hspec := oadmStepTheta2_spec ⟨0, h0⟩ hC_closed hg_cont hg_sc
      (by positivity : 0 < β + β * ((s : ℝ) + 1))
      (θ₁Next := oadmTheta1 h β ft g C (s + 1)) (lam := oadmLam h β ft g C s)
    rw [← oadmTheta2_succ] at hspec
    exact hspec.1

/-- Time-averaged first primal iterate $\bar{\theta}_1^T = \frac{1}{T} \sum_{t=0}^{T-1}
\theta_1^t$ (`main.tex`, line 569). -/
noncomputable def oadmAvgTheta1 {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, oadmTheta1 h β ft g C t

/-- Time-averaged second primal iterate $\bar{\theta}_2^T = \frac{1}{T} \sum_{t=0}^{T-1}
\theta_2^{t+1}$ (`main.tex`, line 569). -/
noncomputable def oadmAvgTheta2 {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, oadmTheta2 h β ft g C (t + 1)

theorem oadmAvgTheta1_def {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (T : ℕ) :
    oadmAvgTheta1 h β ft g C T =
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, oadmTheta1 h β ft g C t := by
  rfl

theorem oadmAvgTheta2_def {d : ℕ} (h β : ℝ)
    (ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (T : ℕ) :
    oadmAvgTheta2 h β ft g C T =
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, oadmTheta2 h β ft g C (t + 1) := by
  rfl

private theorem avg_mem_of_convex {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_conv : Convex ℝ C) {T : ℕ} (hT : 1 ≤ T)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} (hu : ∀ t ∈ Finset.range T, u t ∈ C) :
    (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, u t ∈ C := by
  have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have hsum := hC_conv.sum_mem (t := Finset.range T) (w := fun _ ↦ (1 / (T : ℝ))) (z := u)
    (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, nsmul_eq_mul, hTne]) hu
  simpa [Finset.smul_sum] using hsum

theorem oadmAvgTheta1_mem {d : ℕ} {h β : ℝ}
    {ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hh : 0 < h) (hβ : 0 < β) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) {T : ℕ} (hT : 1 ≤ T)
    (hf_cont : ∀ t < T, ContinuousOn (ft t) C)
    (hf_sc : ∀ t < T, StrongConvexOn C h (ft t)) :
    oadmAvgTheta1 h β ft g C T ∈ C := by
  refine avg_mem_of_convex hC_conv hT fun t ht ↦ ?_
  have htT := Finset.mem_range.mp ht
  exact oadmTheta1_mem hh hβ hC_closed h0 (fun s hs ↦ hf_cont s (hs.trans htT))
    (fun s hs ↦ hf_sc s (hs.trans htT))

theorem oadmAvgTheta2_mem {d : ℕ} {h β : ℝ}
    {ft : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hβ : 0 < β) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) {T : ℕ} (hT : 1 ≤ T)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g) :
    oadmAvgTheta2 h β ft g C T ∈ C := by
  exact avg_mem_of_convex hC_conv hT fun t _ ↦
    oadmTheta2_mem hβ hC_closed h0 hg_cont hg_sc (t + 1)

end Papers.arxiv_2106_10759
