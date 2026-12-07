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
public import Papers.arxiv_2111_08471.LyapunovEnergy
public import Papers.arxiv_2111_08471.ProblemAndEquilibrium

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Distributed State-Feedback Controller and Theorem 1 (`arXiv:2111.08471v1`)

Formalization under standard Lean axioms of the distributed state-feedback control law `(6)` and
Theorem 1 (``) for Jin Zhang, Lu Liu, Haibo Ji, and Xinghu Wang,
*Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
Directed Networks* (`arXiv:2111.08471v1`).

## Main declarations

* `nominal_stateFeedback_exp_stable`: Step 1 (`arXiv.tex:347-475`) — uniform exponential
  stability of the nominal auxiliary system `(9)` on the weighted zero-sum subspace
  `∑ i, r_i v_i(0) = 0` under gain inequalities `(26)`.
* `exists_stateFeedbackSol`: Global existence on `[0, ∞)` of closed-loop state-feedback
  trajectories solving `(2)+(6)` from arbitrary `(x₀, ρ₀)`.
* `stateFeedback_exp_converges_of_gains`: Steps 2–3 (`arXiv.tex:476-484`) — exponential
  convergence of all outputs `y_i(t)` to `y*` under any gains satisfying `(26)`.
* `theorem1_state_feedback_of_params`, `theorem1_state_feedback`: Theorem 1 (``,
  `arXiv.tex:332-334`): existence of gains `γ₁, γ₂ > 0` satisfying `(26)`, global closed-loop
  trajectory existence, and exponential optimal output consensus `Y(t) → 1_N ⊗ y*` at a uniform
  rate `α > 0`.

## Source correspondence

* Section III-A (`arXiv.tex:235-485`): Gain conditions `(26)`, Steps 1–3, and Theorem 1
  (``, `arXiv.tex:332-485`).

## Formalization Notes

* None in Theorem 1 or Section III-A.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_08471

section StateFeedbackAnalysis

private lemma stateFeedback_error_derivs {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : StateFeedbackParams sys)
    {x : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {ρ v : ℝ → Fin N → Fin q → ℝ}
    {z : ℝ → Fin N → Fin N → ℝ}
    (x_deriv : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ x s i)
        (sys.A i *ᵥ x t i + sys.B i *ᵥ
          (-(P.K i *ᵥ x t i) + P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i -
            (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i)) (Ici 0) t)
    (rho_deriv : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ ρ s i)
        (omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i) (Ici 0) t)
    (v_deriv : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ v s i)
        (P.γ₁ • ∑ j : Fin N, A i j • (sys.C i *ᵥ x t i - sys.C j *ᵥ x t j)) (Ici 0) t) :
    have := hG.nonempty_agents
    ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ sys.C i *ᵥ (x s i - eqXBar f hCost P i))
        (sys.C i *ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ
            ((x t i - eqXBar f hCost P i) - P.Psi i *ᵥ (ρ t i - eqRhoBar f hCost i))) -
          (leftEigenvector A i)⁻¹ •
            ((gradient (f i) (WithLp.toLp 2
              (sys.C i *ᵥ (x t i - eqXBar f hCost P i) + (yStar f hCost).ofLp))).ofLp -
              (gradient (f i) (yStar f hCost)).ofLp) -
          P.γ₁ • (∑ j : Fin N, A i j •
            (sys.C i *ᵥ (x t i - eqXBar f hCost P i) -
              sys.C j *ᵥ (x t j - eqXBar f hCost P j))) -
          P.γ₂ • (v t i - eqVBar f hCost P (leftEigenvector A) i) + 0 +
          ((leftEigenvector A i)⁻¹ - (z t i i)⁻¹) •
            (((gradient (f i) (WithLp.toLp 2
              (sys.C i *ᵥ (x t i - eqXBar f hCost P i) + (yStar f hCost).ofLp))).ofLp -
              (gradient (f i) (yStar f hCost)).ofLp) +
              (gradient (f i) (yStar f hCost)).ofLp)) (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ v s i - eqVBar f hCost P (leftEigenvector A) i)
        (P.γ₁ • ∑ j : Fin N, A i j •
          (sys.C i *ᵥ (x t i - eqXBar f hCost P i) -
            sys.C j *ᵥ (x t j - eqXBar f hCost P j))) (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ (x s i - eqXBar f hCost P i) -
          P.Psi i *ᵥ (ρ s i - eqRhoBar f hCost i))
        ((sys.A i - sys.B i * P.K i) *ᵥ
          ((x t i - eqXBar f hCost P i) - P.Psi i *ᵥ (ρ t i - eqRhoBar f hCost i)))
        (Ici 0) t := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _ t ht i
  let r := leftEigenvector A
  let cX := fun s j ↦ sys.C j *ᵥ (x s j - eqXBar f hCost P j)
  let tildeV := fun s j ↦ v s j - eqVBar f hCost P r j
  let e := fun s j ↦ (x s j - eqXBar f hCost P j) - P.Psi j *ᵥ (ρ s j - eqRhoBar f hCost j)
  let gStar := (gradient (f i) (yStar f hCost)).ofLp
  let h := (gradient (f i) (WithLp.toLp 2 (cX t i + (yStar f hCost).ofLp))).ofLp - gStar
  let pert := ((r i)⁻¹ - (z t i i)⁻¹) • (h + gStar)
  have hCx : ∀ j : Fin N, sys.C j *ᵥ x t j = cX t j + (yStar f hCost).ofLp := fun j ↦ by
    dsimp only [cX]; rw [Matrix.mulVec_sub, output_eqXBar, sub_add_cancel]
  have hlap : (∑ j : Fin N, A i j • (sys.C i *ᵥ x t i - sys.C j *ᵥ x t j)) =
      ∑ j : Fin N, A i j • (cX t i - cX t j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hCx i, hCx j, add_sub_add_right_eq_sub]
  have hv_d : HasDerivWithinAt (fun s ↦ tildeV s i)
      (P.γ₁ • ∑ j : Fin N, A i j • (cX t i - cX t j)) (Ici 0) t := by
    simpa only [tildeV, ← hlap] using (v_deriv t ht i).sub_const (eqVBar f hCost P r i)
  let ω := omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i
  have hbar_diff : eqXBar f hCost P i - P.Psi i *ᵥ eqRhoBar f hCost i = 0 :=
    (P.hurwitz_K i).mulVec_bijective.1
      (by rw [(isNominalEquilibrium_eqPoint A f hCost P r).state_eq i, Matrix.mulVec_zero])
  have he_eq : x t i - P.Psi i *ᵥ ρ t i = e t i := by
    dsimp only [e]
    rw [Matrix.mulVec_sub, ← sub_zero (x t i - P.Psi i *ᵥ ρ t i), ← hbar_diff]; abel
  have hx_rhs : sys.A i *ᵥ x t i + sys.B i *ᵥ
      (-(P.K i *ᵥ x t i) + P.Ups i *ᵥ ω - (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i) =
      (sys.A i - sys.B i * P.K i) *ᵥ e t i + P.Psi i *ᵥ ω := by
    rw [← he_eq]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.sub_mulVec,
      Matrix.sub_mul, Matrix.mulVec_mulVec, P.triplet_valid.inputEq i,
      ← Matrix.mul_assoc (sys.B i), P.triplet_valid.stateEq i]
    abel
  have hx_d : HasDerivWithinAt (fun s ↦ x s i - eqXBar f hCost P i)
      ((sys.A i - sys.B i * P.K i) *ᵥ e t i + P.Psi i *ᵥ ω) (Ici 0) t :=
    ((x_deriv t ht i).congr_deriv hx_rhs).sub_const (eqXBar f hCost P i)
  have hρ_d : HasDerivWithinAt (fun s ↦ ρ s i - eqRhoBar f hCost i) ω (Ici 0) t :=
    (rho_deriv t ht i).sub_const (eqRhoBar f hCost i)
  have he_d : HasDerivWithinAt (fun s ↦ e s i)
      ((sys.A i - sys.B i * P.K i) *ᵥ e t i) (Ici 0) t :=
    (hx_d.sub (hasDerivWithinAt_mulVec (P.Psi i) hρ_d)).congr_deriv (by abel)
  have hcX_d : HasDerivWithinAt (fun s ↦ cX s i)
      (sys.C i *ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ e t i) + ω) (Ici 0) t := by
    have hCP : sys.C i *ᵥ (P.Psi i *ᵥ ω) = ω := by
      rw [Matrix.mulVec_mulVec, P.triplet_valid.outputEq i, Matrix.one_mulVec]
    refine (hasDerivWithinAt_mulVec (sys.C i) hx_d).congr_deriv ?_
    rw [Matrix.mulVec_add, hCP]
  have hω_eq : ω = -(r i)⁻¹ • h - P.γ₁ • (∑ j : Fin N, A i j • (cX t i - cX t j)) -
      P.γ₂ • tildeV t i + 0 + pert := by
    have hg_eq : (gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ x t i))).ofLp = h + gStar := by
      dsimp only [h]; rw [hCx i]; abel
    have hv_eq : v t i = tildeV t i + eqVBar f hCost P r i := by dsimp only [tildeV]; abel
    have heq_v : -(P.γ₂ • eqVBar f hCost P r i) = (r i)⁻¹ • gStar := by
      have hrho := (isNominalEquilibrium_eqPoint A f hCost P r).rho_eq i
      rw [output_eqXBar, WithLp.toLp_ofLp, sub_eq_zero] at hrho
      simpa only [neg_neg] using (congrArg Neg.neg hrho).symm
    dsimp only [ω]; rw [omegaTerm_def]; dsimp only
    rw [hlap, hg_eq, hv_eq, add_zero]
    dsimp only [pert]
    simp only [neg_smul, sub_smul, smul_add, ← heq_v]; abel
  refine ⟨hcX_d.congr_deriv ?_, hv_d, he_d⟩
  rw [hω_eq]; simp only [cX, tildeV, e, r, h, gStar, pert, sub_add_cancel, neg_smul]; abel

private lemma composite_lyap_core {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : StateFeedbackParams sys)
    {rMin mMin MMax cNormSq acNormSq δ : ℝ}
    (hrMin_pos : 0 < rMin) (hrMin : ∀ i : Fin N, rMin ≤ leftEigenvector A i)
    (hmMin : ∀ i : Fin N, mMin ≤ m i) (hMMax : ∀ i : Fin N, M i ≤ MMax)
    (hcNormSq : ∀ i (u : Fin q → ℝ), ((sys.C i)ᵀ *ᵥ u) ⬝ᵥ ((sys.C i)ᵀ *ᵥ u) ≤ cNormSq * (u ⬝ᵥ u))
    (hacNormSq_nn : 0 ≤ acNormSq)
    (hacNormSq : ∀ i (v : Fin (n i) → ℝ),
      ((sys.A i - sys.B i * P.K i) *ᵥ v) ⬝ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ v) ≤
        acNormSq * (v ⬝ᵥ v))
    (hδ : 0 < δ)
    (hcond1 : 0 < 2 * mMin - (MMax ^ 2 + cNormSq) / δ)
    (hcond2 : 0 < P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (4 * δ))
    (hcond3 : 0 < P.γ₁ * spectralGap A (leftEigenvector A) - P.γ₂ ^ 2 / δ) :
    have := hG.nonempty_agents
    ∃ (P_c : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ) (δ_c m_low m_up eps : ℝ),
      0 < δ_c ∧ 0 < m_low ∧ 0 < m_up ∧ 0 < eps ∧
      (∀ (cX tildeV : Fin N → Fin q → ℝ) (e : ∀ i : Fin N, Fin (n i) → ℝ),
        m_low * ((∑ i, cX i ⬝ᵥ cX i) + (∑ i, tildeV i ⬝ᵥ tildeV i) + (∑ i, e i ⬝ᵥ e i)) ≤
          V1_lyap (leftEigenvector A) cX tildeV + δ_c * V2_lyap P_c e ∧
        V1_lyap (leftEigenvector A) cX tildeV + δ_c * V2_lyap P_c e ≤
          m_up * ((∑ i, cX i ⬝ᵥ cX i) + (∑ i, tildeV i ⬝ᵥ tildeV i) + (∑ i, e i ⬝ᵥ e i))) ∧
      (∀ {cX tildeV : ℝ → Fin N → Fin q → ℝ} {e : ℝ → ∀ i : Fin N, Fin (n i) → ℝ}
        {pert : ℝ → Fin N → Fin q → ℝ},
        (∀ t ∈ Ici (0 : ℝ), ∑ i : Fin N, leftEigenvector A i • tildeV t i = 0) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ cX s i)
            (sys.C i *ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ e t i) -
              (leftEigenvector A i)⁻¹ •
                ((gradient (f i) (WithLp.toLp 2 (cX t i + (yStar f hCost).ofLp))).ofLp -
                  (gradient (f i) (yStar f hCost)).ofLp) -
              P.γ₁ • (∑ j : Fin N, A i j • (cX t i - cX t j)) - P.γ₂ • tildeV t i +
              0 + pert t i) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ tildeV s i)
            (P.γ₁ • ∑ j : Fin N, A i j • (cX t i - cX t j)) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ e s i) ((sys.A i - sys.B i * P.K i) *ᵥ e t i) (Ici 0) t) →
        ∃ V' : ℝ → ℝ, ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ V1_lyap (leftEigenvector A) (cX s) (tildeV s) +
              δ_c * V2_lyap P_c (e s)) (V' t) (Ici 0) t ∧
          V' t ≤ -eps *
            ((∑ i, cX t i ⬝ᵥ cX t i) + (∑ i, tildeV t i ⬝ᵥ tildeV t i) + (∑ i, e t i ⬝ᵥ e t i)) +
            (2 * ∑ i, leftEigenvector A i * (cX t i ⬝ᵥ pert t i) +
              ∑ i, leftEigenvector A i * (tildeV t i ⬝ᵥ pert t i))) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _
  let r := leftEigenvector A
  have hr_pos := leftEigenvector_pos hG
  have hr_le := leftEigenvector_le_one hG
  have hr_left := leftEigenvector_vecMul_outLaplacian hG
  choose P_c hP_c_pd hLyap using fun i : Fin N ↦ exists_posDef_lyapunov_neg_one (P.hurwitz_K i)
  have hP_c_symm : ∀ i : Fin N, (P_c i).IsSymm := fun i ↦ (hP_c_pd i).isHermitian.isSymm
  obtain ⟨μ_min, hμ_min, μ_max, hμ_max, hV2_b⟩ := V2_lyap_bounds hP_c_pd
  let δ_c : ℝ := 2 * δ * acNormSq + 1
  let m_low : ℝ := min (rMin / 6) (δ_c * μ_min)
  let m_up : ℝ := max (3 / 2 : ℝ) (δ_c * μ_max)
  let c₁ : ℝ := 2 * mMin - (MMax ^ 2 + cNormSq) / δ
  let c₂ : ℝ := P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (4 * δ)
  let eps : ℝ := min c₁ (min c₂ 1)
  have hδc_pos : 0 < δ_c := by dsimp only [δ_c]; positivity
  refine ⟨P_c, δ_c, m_low, m_up, eps, hδc_pos, by positivity, by positivity,
    lt_min hcond1 (lt_min hcond2 zero_lt_one), ?_, ?_⟩
  · intro cX tildeV e
    have h1 := V1_lyap_bounds hrMin_pos.le hrMin hr_le cX tildeV
    have h2 := hV2_b e
    have hnn1 : 0 ≤ (∑ i, cX i ⬝ᵥ cX i) + (∑ i, tildeV i ⬝ᵥ tildeV i) :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)
    have hnn2 : 0 ≤ ∑ i, e i ⬝ᵥ e i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hl1 := mul_le_mul_of_nonneg_right (min_le_left (rMin / 6) (δ_c * μ_min)) hnn1
    have hl2 := mul_le_mul_of_nonneg_right (min_le_right (rMin / 6) (δ_c * μ_min)) hnn2
    have hu1 := mul_le_mul_of_nonneg_right (le_max_left (3 / 2 : ℝ) (δ_c * μ_max)) hnn1
    have hu2 := mul_le_mul_of_nonneg_right (le_max_right (3 / 2 : ℝ) (δ_c * μ_max)) hnn2
    have h2l : (δ_c * μ_min) * (∑ i, e i ⬝ᵥ e i) ≤ δ_c * V2_lyap P_c e := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2.1 hδc_pos.le
    have h2u : δ_c * V2_lyap P_c e ≤ (δ_c * μ_max) * (∑ i, e i ⬝ᵥ e i) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2.2 hδc_pos.le
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · intro cX tildeV e pert hv_sum hcX_d hv_d he_d
    let cX' : ℝ → Fin N → Fin q → ℝ := fun t i ↦
      sys.C i *ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ e t i) - (r i)⁻¹ •
        ((gradient (f i) (WithLp.toLp 2 (cX t i + (yStar f hCost).ofLp))).ofLp -
          (gradient (f i) (yStar f hCost)).ofLp) -
      P.γ₁ • (∑ j : Fin N, A i j • (cX t i - cX t j)) - P.γ₂ • tildeV t i + 0 + pert t i
    let tildeV' : ℝ → Fin N → Fin q → ℝ := fun t i ↦
      P.γ₁ • (∑ j : Fin N, A i j • (cX t i - cX t j))
    refine ⟨fun t ↦ (∑ i, r i * (cX t i ⬝ᵥ cX' t i) +
        ∑ i, r i * ((cX t i + tildeV t i) ⬝ᵥ (cX' t i + tildeV' t i))) +
        δ_c * -(∑ i, e t i ⬝ᵥ e t i), fun t ht ↦ ?_⟩
    have hd1 := V1_lyap_hasDerivWithinAt (r := r) (hcX_d t ht) (hv_d t ht)
    have hd2 := V2_lyap_hasDerivWithinAt_lyap hP_c_symm hLyap (S := Ici 0) (t := t)
      (pert := fun _ ↦ 0) (fun i ↦ by simpa only [add_zero] using he_d t ht i)
    simp only [Matrix.mulVec_zero, dotProduct_zero, Finset.sum_const_zero, mul_zero, add_zero]
      at hd2
    refine ⟨hd1.fun_add (hd2.const_mul δ_c), ?_⟩
    have hV1 := V1_lyap_deriv_bound hCost hG P hr_pos hr_le hr_left hrMin hmMin hMMax hcNormSq
      hacNormSq hδ (cX t) (tildeV t) (e t) (hv_sum t ht) 0 (pert t)
    dsimp only at hV1
    simp only [Pi.zero_apply, dotProduct_zero, mul_zero, Finset.sum_const_zero, add_zero] at hV1
    have hScX : 0 ≤ ∑ i, cX t i ⬝ᵥ cX t i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSv : 0 ≤ ∑ i, tildeV t i ⬝ᵥ tildeV t i :=
      Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSe : 0 ≤ ∑ i, e t i ⬝ᵥ e t i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hgap_le : -(P.γ₁ * spectralGap A r - P.γ₂ ^ 2 / δ) *
        (consensusOrthProj (stackProd (cX t)) ⬝ᵥ consensusOrthProj (stackProd (cX t))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcond3.le)
        (dotProduct_self_nonneg (consensusOrthProj (stackProd (cX t))))
    have hm1 := neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left c₁ (min c₂ 1)) hScX)
    have hm2 := neg_le_neg
      (mul_le_mul_of_nonneg_right ((min_le_right c₁ (min c₂ 1)).trans (min_le_left c₂ 1)) hSv)
    have hm3 := neg_le_neg
      (mul_le_mul_of_nonneg_right ((min_le_right c₁ (min c₂ 1)).trans (min_le_right c₂ 1)) hSe)
    have he_coeff : 2 * δ * acNormSq * (∑ i, e t i ⬝ᵥ e t i) + δ_c * -(∑ i, e t i ⬝ᵥ e t i) =
        -(1 * ∑ i, e t i ⬝ᵥ e t i) := by dsimp only [δ_c]; ring
    dsimp only [c₁, c₂] at hm1 hm2
    dsimp only [cX', tildeV', r]
    simp only [add_zero]
    linarith

private lemma composite_lyap_err_bounds {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (P : StateFeedbackParams sys)
    {r : Fin N → ℝ} {P_c : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {δ_c m_low m_up cNormSq psiNormSq : ℝ}
    (hm_low : 0 < m_low) (hm_up : 0 < m_up)
    (hcNormSq_nn : 0 ≤ cNormSq) (hpsiNormSq_nn : 0 ≤ psiNormSq)
    (hcNormSq : ∀ i (u : Fin q → ℝ), ((sys.C i)ᵀ *ᵥ u) ⬝ᵥ ((sys.C i)ᵀ *ᵥ u) ≤ cNormSq * (u ⬝ᵥ u))
    (hpsiNormSq : ∀ i (u : Fin q → ℝ), (P.Psi i *ᵥ u) ⬝ᵥ (P.Psi i *ᵥ u) ≤ psiNormSq * (u ⬝ᵥ u))
    (hV_b : ∀ (cX tildeV : Fin N → Fin q → ℝ) (e : ∀ i, Fin (n i) → ℝ),
      m_low * ((∑ i, cX i ⬝ᵥ cX i) + (∑ i, tildeV i ⬝ᵥ tildeV i) + (∑ i, e i ⬝ᵥ e i)) ≤
        V1_lyap r cX tildeV + δ_c * V2_lyap P_c e ∧
      V1_lyap r cX tildeV + δ_c * V2_lyap P_c e ≤
        m_up * ((∑ i, cX i ⬝ᵥ cX i) + (∑ i, tildeV i ⬝ᵥ tildeV i) + (∑ i, e i ⬝ᵥ e i)))
    (tildeX : ∀ i : Fin N, Fin (n i) → ℝ) (tildeRho tildeV : Fin N → Fin q → ℝ) :
    (m_low / max (2 + 4 * psiNormSq) (max (2 + (2 + 4 * psiNormSq) * cNormSq) 1)) *
        ((∑ i, tildeX i ⬝ᵥ tildeX i) + (∑ i, tildeRho i ⬝ᵥ tildeRho i) +
          (∑ i, tildeV i ⬝ᵥ tildeV i)) ≤
      V1_lyap r (fun i ↦ sys.C i *ᵥ tildeX i) tildeV +
        δ_c * V2_lyap P_c (fun i ↦ tildeX i - P.Psi i *ᵥ tildeRho i) ∧
    V1_lyap r (fun i ↦ sys.C i *ᵥ tildeX i) tildeV +
        δ_c * V2_lyap P_c (fun i ↦ tildeX i - P.Psi i *ᵥ tildeRho i) ≤
      (m_up * max (cNormSq + 2) (max (2 * psiNormSq) 1)) *
        ((∑ i, tildeX i ⬝ᵥ tildeX i) + (∑ i, tildeRho i ⬝ᵥ tildeRho i) +
          (∑ i, tildeV i ⬝ᵥ tildeV i)) := by
  have hcMV : ∀ i (w : Fin (n i) → ℝ), (sys.C i *ᵥ w) ⬝ᵥ (sys.C i *ᵥ w) ≤ cNormSq * (w ⬝ᵥ w) :=
    fun i w ↦ transpose_mulVec_bound_to_mulVec_bound (sys.C i) hcNormSq_nn (hcNormSq i) w
  have heqv := sum_tildeX_tildeRho_equiv sys P cNormSq psiNormSq hpsiNormSq_nn hcMV hpsiNormSq
    tildeX tildeRho
  dsimp only at heqv
  have hVb := hV_b (fun i ↦ sys.C i *ᵥ tildeX i) tildeV
    (fun i ↦ tildeX i - P.Psi i *ᵥ tildeRho i)
  let c₁ := max (2 + 4 * psiNormSq) (max (2 + (2 + 4 * psiNormSq) * cNormSq) 1)
  let c₂ := max (cNormSq + 2) (max (2 * psiNormSq) 1)
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans (le_max_right _ _))
  have hSc : 0 ≤ ∑ i, (sys.C i *ᵥ tildeX i) ⬝ᵥ (sys.C i *ᵥ tildeX i) :=
    Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
  have hSe : 0 ≤ ∑ i, (tildeX i - P.Psi i *ᵥ tildeRho i) ⬝ᵥ
      (tildeX i - P.Psi i *ᵥ tildeRho i) := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
  have hSx : 0 ≤ ∑ i, tildeX i ⬝ᵥ tildeX i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
  have hSr : 0 ≤ ∑ i, tildeRho i ⬝ᵥ tildeRho i :=
    Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
  have hSv : 0 ≤ ∑ i, tildeV i ⬝ᵥ tildeV i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
  have hup : (∑ i, tildeX i ⬝ᵥ tildeX i) + (∑ i, tildeRho i ⬝ᵥ tildeRho i) +
      (∑ i, tildeV i ⬝ᵥ tildeV i) ≤ c₁ * ((∑ i, (sys.C i *ᵥ tildeX i) ⬝ᵥ
        (sys.C i *ᵥ tildeX i)) + (∑ i, tildeV i ⬝ᵥ tildeV i) +
        (∑ i, (tildeX i - P.Psi i *ᵥ tildeRho i) ⬝ᵥ (tildeX i - P.Psi i *ᵥ tildeRho i))) := by
    nlinarith [heqv.1,
      le_max_left (2 + 4 * psiNormSq) (max (2 + (2 + 4 * psiNormSq) * cNormSq) 1),
      (le_max_left (2 + (2 + 4 * psiNormSq) * cNormSq) 1).trans
        (le_max_right (2 + 4 * psiNormSq) _),
      (le_max_right (2 + (2 + 4 * psiNormSq) * cNormSq) 1).trans
        (le_max_right (2 + 4 * psiNormSq) _)]
  have hlow : (∑ i, (sys.C i *ᵥ tildeX i) ⬝ᵥ (sys.C i *ᵥ tildeX i)) +
      (∑ i, tildeV i ⬝ᵥ tildeV i) + (∑ i, (tildeX i - P.Psi i *ᵥ tildeRho i) ⬝ᵥ
        (tildeX i - P.Psi i *ᵥ tildeRho i)) ≤ c₂ * ((∑ i, tildeX i ⬝ᵥ tildeX i) +
        (∑ i, tildeRho i ⬝ᵥ tildeRho i) + (∑ i, tildeV i ⬝ᵥ tildeV i)) := by
    nlinarith [heqv.2, le_max_left (cNormSq + 2) (max (2 * psiNormSq) 1),
      (le_max_left (2 * psiNormSq) 1).trans (le_max_right (cNormSq + 2) _),
      (le_max_right (2 * psiNormSq) 1).trans (le_max_right (cNormSq + 2) _)]
  refine ⟨?_, (hVb.2.trans (mul_le_mul_of_nonneg_left hlow hm_up.le)).trans_eq (by ring)⟩
  rw [div_mul_eq_mul_div, div_le_iff₀' hc₁_pos]
  nlinarith [hVb.1]

/-- **Step 1 (`arXiv.tex:347-475`)**: Under the gain conditions `(26)`, the nominal auxiliary
closed-loop system `(9)` is uniformly exponentially stable at `(eqXBar, eqRhoBar, eqVBar)` on the
weighted zero-sum invariant subspace `∑ i, r_i v_i(0) = 0`. -/
theorem nominal_stateFeedback_exp_stable {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : StateFeedbackParams sys)
    {rMin mMin MMax cNormSq acNormSq psiNormSq δ : ℝ}
    (hrMin_pos : 0 < rMin) (hrMin : ∀ i : Fin N, rMin ≤ leftEigenvector A i)
    (hmMin : ∀ i : Fin N, mMin ≤ m i) (hMMax : ∀ i : Fin N, M i ≤ MMax)
    (hcNormSq_nn : 0 ≤ cNormSq)
    (hcNormSq : ∀ i (u : Fin q → ℝ), ((sys.C i)ᵀ *ᵥ u) ⬝ᵥ ((sys.C i)ᵀ *ᵥ u) ≤ cNormSq * (u ⬝ᵥ u))
    (hacNormSq_nn : 0 ≤ acNormSq)
    (hacNormSq : ∀ i (v : Fin (n i) → ℝ),
      ((sys.A i - sys.B i * P.K i) *ᵥ v) ⬝ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ v) ≤
        acNormSq * (v ⬝ᵥ v))
    (hpsiNormSq_nn : 0 ≤ psiNormSq)
    (hpsiNormSq : ∀ i (u : Fin q → ℝ), (P.Psi i *ᵥ u) ⬝ᵥ (P.Psi i *ᵥ u) ≤ psiNormSq * (u ⬝ᵥ u))
    (hδ : 0 < δ)
    (hcond1 : 0 < 2 * mMin - (MMax ^ 2 + cNormSq) / δ)
    (hcond2 : 0 < P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (4 * δ))
    (hcond3 : 0 < P.γ₁ * spectralGap A (leftEigenvector A) - P.γ₂ ^ 2 / δ) :
    have := hG.nonempty_agents
    let r := leftEigenvector A
    ∃ K > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ {x : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {ρ v : ℝ → Fin N → Fin q → ℝ},
        (∑ i : Fin N, r i • v 0 i = 0) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ x s i)
            (sys.A i *ᵥ x t i + sys.B i *ᵥ
              (-(P.K i *ᵥ x t i) +
                P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (fun _ j ↦ r j) i -
                (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i)) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ ρ s i)
            (omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (fun _ j ↦ r j) i) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ v s i)
            (P.γ₁ • ∑ j : Fin N, A i j • (sys.C i *ᵥ x t i - sys.C j *ᵥ x t j)) (Ici 0) t) →
        ∀ t ≥ (0 : ℝ),
          eucNorm (stackVec fun i ↦ x t i - eqXBar f hCost P i) +
            eucNorm (stackProd fun i ↦ ρ t i - eqRhoBar f hCost i) +
            eucNorm (stackProd fun i ↦ v t i - eqVBar f hCost P r i) ≤
          K * (eucNorm (stackVec fun i ↦ x 0 i - eqXBar f hCost P i) +
            eucNorm (stackProd fun i ↦ ρ 0 i - eqRhoBar f hCost i) +
            eucNorm (stackProd fun i ↦ v 0 i - eqVBar f hCost P r i)) * Real.exp (-α * t) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _ r
  obtain ⟨P_c, δ_c, m_low, m_up, eps, _, hm_low, hm_up, heps, hV_b, hV_d⟩ :=
    composite_lyap_core hCost hG P hrMin_pos hrMin hmMin hMMax hcNormSq hacNormSq_nn
      hacNormSq hδ hcond1 hcond2 hcond3
  let m₁ : ℝ := m_low / max (2 + 4 * psiNormSq) (max (2 + (2 + 4 * psiNormSq) * cNormSq) 1)
  let m₂ : ℝ := m_up * max (cNormSq + 2) (max (2 * psiNormSq) 1)
  have hm₁ : 0 < m₁ := div_pos hm_low
    (lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans (le_max_right _ _)))
  have hm₂ : 0 < m₂ := mul_pos hm_up
    (lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans (le_max_right _ _)))
  refine ⟨Real.sqrt (3 * m₂ / m₁) + 1, by positivity, eps / (2 * m_up), by positivity,
    fun {x ρ v} hv0 hx_d hρ_d hv_d t ht ↦ ?_⟩
  let tx : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun s i ↦ x s i - eqXBar f hCost P i
  let tr : ℝ → Fin N → Fin q → ℝ := fun s i ↦ ρ s i - eqRhoBar f hCost i
  let tv : ℝ → Fin N → Fin q → ℝ := fun s i ↦ v s i - eqVBar f hCost P r i
  let cX : ℝ → Fin N → Fin q → ℝ := fun s i ↦ sys.C i *ᵥ tx s i
  let e : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun s i ↦ tx s i - P.Psi i *ᵥ tr s i
  let V : ℝ → ℝ := fun s ↦ V1_lyap (leftEigenvector A) (cX s) (tv s) + δ_c * V2_lyap P_c (e s)
  have hv_sum : ∀ s ∈ Ici (0 : ℝ), ∑ i : Fin N, leftEigenvector A i • tv s i = 0 := fun s hs ↦ by
    have h1 := sum_leftEigenvector_smul_v_eq_of_init hG hv0 hv_d s hs
    have h2 := sum_smul_eqVBar f hCost P (leftEigenvector_pos hG)
    dsimp only [tv, r]; simp only [smul_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]
  have hderivs := stateFeedback_error_derivs hCost hG P (z := fun _ _ j ↦ r j) hx_d hρ_d hv_d
  obtain ⟨V', hV'_d⟩ := hV_d (cX := cX) (tildeV := tv) (e := e) (pert := fun _ _ ↦ 0)
    hv_sum (fun s hs i ↦ (hderivs s hs i).1.congr_deriv (by
      dsimp only [cX, tv, e, tx, tr, r]; rw [sub_self, zero_smul]))
    (fun s hs i ↦ (hderivs s hs i).2.1) (fun s hs i ↦ (hderivs s hs i).2.2)
  have hV_le : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -(eps / m_up) * V s := fun s hs ↦ by
    have hd : V' s ≤ -eps *
        ((∑ i, cX s i ⬝ᵥ cX s i) + (∑ i, tv s i ⬝ᵥ tv s i) + (∑ i, e s i ⬝ᵥ e s i)) := by
      simpa only [dotProduct_zero, mul_zero, Finset.sum_const_zero, add_zero] using (hV'_d s hs).2
    have hdiv : V s / m_up ≤
        (∑ i, cX s i ⬝ᵥ cX s i) + (∑ i, tv s i ⬝ᵥ tv s i) + (∑ i, e s i ⬝ᵥ e s i) :=
      (div_le_iff₀ hm_up).mpr ((hV_b (cX s) (tv s) (e s)).2.trans_eq (mul_comm _ _))
    exact hd.trans ((mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr heps.le)).trans_eq (by ring))
  have hVt : V t ≤ V 0 * Real.exp (-(eps / m_up) * t) := by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (fun s hs ↦ (hV'_d s hs).1.continuousWithinAt)
      (fun s hs ↦ (hV'_d s hs).1.mono (Ici_subset_Ici.mpr hs)) hV_le ht
    rwa [sub_zero] at h
  let N₀ := eucNorm (stackVec (tx 0)) + eucNorm (stackProd (tr 0)) + eucNorm (stackProd (tv 0))
  let Nt := eucNorm (stackVec (tx t)) + eucNorm (stackProd (tr t)) + eucNorm (stackProd (tv t))
  let S₀ := (∑ i, tx 0 i ⬝ᵥ tx 0 i) + (∑ i, tr 0 i ⬝ᵥ tr 0 i) + (∑ i, tv 0 i ⬝ᵥ tv 0 i)
  let St := (∑ i, tx t i ⬝ᵥ tx t i) + (∑ i, tr t i ⬝ᵥ tr t i) + (∑ i, tv t i ⬝ᵥ tv t i)
  have hN0_nn : 0 ≤ N₀ := add_nonneg (add_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
    (eucNorm_nonneg _)
  have hNt_le : Nt ^ 2 ≤ 3 * St := (sum_eucNorm_sq_le_three_mul (tx t) (tr t) (tv t)).1
  have hS0_le : S₀ ≤ N₀ ^ 2 := (sum_eucNorm_sq_le_three_mul (tx 0) (tr 0) (tv 0)).2
  have hbt : m₁ * St ≤ V t :=
    (composite_lyap_err_bounds sys P hm_low hm_up hcNormSq_nn hpsiNormSq_nn hcNormSq hpsiNormSq
      hV_b (tx t) (tr t) (tv t)).1
  have hb0 : V 0 ≤ m₂ * S₀ :=
    (composite_lyap_err_bounds sys P hm_low hm_up hcNormSq_nn hpsiNormSq_nn hcNormSq hpsiNormSq
      hV_b (tx 0) (tr 0) (tv 0)).2
  exact exp_norm_sq_bridge N₀ Nt S₀ St m₁ m₂ (V 0) (V t) eps m_up t hm₁ hm₂ hm_up hN0_nn hNt_le
    hS0_le hbt hb0 hVt

private noncomputable def sfField {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) (P : StateFeedbackParams sys)
    (z : Fin N → Fin N → ℝ)
    (ξ : (∀ i : Fin N, Fin (n i) → ℝ) × (Fin N → Fin q → ℝ) × (Fin N → Fin q → ℝ)) :
    (∀ i : Fin N, Fin (n i) → ℝ) × (Fin N → Fin q → ℝ) × (Fin N → Fin q → ℝ) :=
  (fun i ↦ sys.A i *ᵥ ξ.1 i + sys.B i *ᵥ
      (-(P.K i *ᵥ ξ.1 i) + P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ ξ.1 ξ.2.2 z i -
        (P.Phi i - P.K i * P.Psi i) *ᵥ ξ.2.1 i),
   fun i ↦ omegaTerm sys A f P.γ₁ P.γ₂ ξ.1 ξ.2.2 z i,
   fun i ↦ P.γ₁ • ∑ j : Fin N, A i j • (sys.C i *ᵥ ξ.1 i - sys.C j *ᵥ ξ.1 j))

private lemma sfFlow_lip {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (P : StateFeedbackParams sys) {zMin : ℝ} (hzMin : 0 < zMin)
    (zEff : ℝ → Fin N → Fin N → ℝ) (hzEff_ge : ∀ τ i, zMin ≤ zEff τ i i) :
    ∃ K_lip : ℝ, ∀ τ ξ₁ ξ₂,
      ‖sfField sys A f P (zEff τ) ξ₁ - sfField sys A f P (zEff τ) ξ₂‖ ≤ K_lip * ‖ξ₁ - ξ₂‖ := by
  let opN : ∀ {a b}, Matrix (Fin a) (Fin b) ℝ → ℝ := fun M ↦ ‖M.mulVecLin.toContinuousLinearMap‖
  let K_v : Fin N → ℝ := fun i ↦
    |P.γ₁| * ∑ j : Fin N, |A i j| * (opN (sys.C i) + opN (sys.C j))
  let K_ω : Fin N → ℝ := fun i ↦ zMin⁻¹ * (M i * (q : ℝ) * opN (sys.C i)) + K_v i + |P.γ₂|
  let K_x : Fin N → ℝ := fun i ↦ opN (sys.A i) + opN (sys.B i) *
    (opN (P.K i) + opN (P.Ups i) * K_ω i + opN (P.Phi i - P.K i * P.Psi i))
  let K_lip : ℝ := max (∑ i, K_x i) (max (∑ i, K_ω i) (∑ i, K_v i))
  have hKv_nn : ∀ i, 0 ≤ K_v i := fun i ↦ by dsimp only [K_v, opN]; positivity
  have hKω_nn : ∀ i, 0 ≤ K_ω i := fun i ↦ by
    have := hKv_nn i; have := (hCost.M_pos i).le; dsimp only [K_ω, opN]; positivity
  have hKx_nn : ∀ i, 0 ≤ K_x i := fun i ↦ by
    have := hKω_nn i; dsimp only [K_x, opN]; positivity
  have hK_nn : 0 ≤ K_lip := le_trans (Finset.sum_nonneg fun i _ ↦ hKx_nn i) (le_max_left _ _)
  refine ⟨K_lip, fun τ ξ₁ ξ₂ ↦ ?_⟩
  have hξ1 : ‖ξ₁.1 - ξ₂.1‖ ≤ ‖ξ₁ - ξ₂‖ := norm_fst_le (ξ₁ - ξ₂)
  have hξρ : ‖ξ₁.2.1 - ξ₂.2.1‖ ≤ ‖ξ₁ - ξ₂‖ := (norm_fst_le _).trans (norm_snd_le (ξ₁ - ξ₂))
  have hξv : ‖ξ₁.2.2 - ξ₂.2.2‖ ≤ ‖ξ₁ - ξ₂‖ := (norm_snd_le _).trans (norm_snd_le (ξ₁ - ξ₂))
  have hlap_bd : ∀ i, ‖(sfField sys A f P (zEff τ) ξ₁).2.2 i -
      (sfField sys A f P (zEff τ) ξ₂).2.2 i‖ ≤ K_v i * ‖ξ₁ - ξ₂‖ := fun i ↦
    (laplacian_diff_bound sys A P.γ₁ ξ₁.1 ξ₂.1 i).trans (mul_le_mul_of_nonneg_left hξ1 (hKv_nn i))
  have hω_lip : ∀ i, ‖(sfField sys A f P (zEff τ) ξ₁).2.1 i -
      (sfField sys A f P (zEff τ) ξ₂).2.1 i‖ ≤ K_ω i * ‖ξ₁ - ξ₂‖ := fun i ↦ by
    have hz_abs : |(zEff τ i i)⁻¹| ≤ zMin⁻¹ := by
      have hpos := hzMin.trans_le (hzEff_ge τ i)
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact (inv_le_inv₀ hpos hzMin).mpr (hzEff_ge τ i)
    have hCx : ‖sys.C i *ᵥ ξ₁.1 i - sys.C i *ᵥ ξ₂.1 i‖ ≤ opN (sys.C i) * ‖ξ₁ - ξ₂‖ :=
      (mulVec_sub_norm_le _ _ _).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ξ₁.1 - ξ₂.1) i).trans hξ1) (norm_nonneg _))
    have hg_bd : ‖-((zEff τ i i)⁻¹ • ((gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ ξ₁.1 i))).ofLp -
        (gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ ξ₂.1 i))).ofLp))‖ ≤
        zMin⁻¹ * (M i * (q : ℝ) * opN (sys.C i)) * ‖ξ₁ - ξ₂‖ := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hz_abs ((grad_ofLp_lip hCost i _ _).trans (mul_le_mul_of_nonneg_left hCx
        (mul_nonneg (hCost.M_pos i).le (Nat.cast_nonneg q)))) (norm_nonneg _)
        (inv_nonneg.mpr hzMin.le)).trans_eq (by ring)
    have hv_bd : ‖P.γ₂ • ξ₁.2.2 i - P.γ₂ • ξ₂.2.2 i‖ ≤ |P.γ₂| * ‖ξ₁ - ξ₂‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ξ₁.2.2 - ξ₂.2.2) i).trans hξv)
        (abs_nonneg _)
    have hsub : (sfField sys A f P (zEff τ) ξ₁).2.1 i - (sfField sys A f P (zEff τ) ξ₂).2.1 i =
        -((zEff τ i i)⁻¹ • ((gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ ξ₁.1 i))).ofLp -
          (gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ ξ₂.1 i))).ofLp)) -
        ((sfField sys A f P (zEff τ) ξ₁).2.2 i - (sfField sys A f P (zEff τ) ξ₂).2.2 i) -
        (P.γ₂ • ξ₁.2.2 i - P.γ₂ • ξ₂.2.2 i) := by
      dsimp only [sfField]; simp only [omegaTerm_def, smul_sub]; abel
    rw [hsub]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add hg_bd (hlap_bd i))) hv_bd)).trans_eq (by dsimp only [K_ω]; ring)
  have hx_lip : ‖(sfField sys A f P (zEff τ) ξ₁).1 - (sfField sys A f P (zEff τ) ξ₂).1‖ ≤
      K_lip * ‖ξ₁ - ξ₂‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))).mpr fun i ↦ ?_
    have hA_b := (mulVec_sub_norm_le (sys.A i) (ξ₁.1 i) (ξ₂.1 i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ξ₁.1 - ξ₂.1) i).trans hξ1) (norm_nonneg _))
    have hK_b := (mulVec_sub_norm_le (P.K i) (ξ₁.1 i) (ξ₂.1 i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ξ₁.1 - ξ₂.1) i).trans hξ1) (norm_nonneg _))
    have hU_b := (mulVec_sub_norm_le (P.Ups i) _ _).trans
      (mul_le_mul_of_nonneg_left (hω_lip i) (norm_nonneg _))
    have hP_b := (mulVec_sub_norm_le (P.Phi i - P.K i * P.Psi i) (ξ₁.2.1 i) (ξ₂.2.1 i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ξ₁.2.1 - ξ₂.2.1) i).trans hξρ)
        (norm_nonneg _))
    have hinner : ‖(-(P.K i *ᵥ ξ₁.1 i) + P.Ups i *ᵥ (sfField sys A f P (zEff τ) ξ₁).2.1 i -
          (P.Phi i - P.K i * P.Psi i) *ᵥ ξ₁.2.1 i) -
        (-(P.K i *ᵥ ξ₂.1 i) + P.Ups i *ᵥ (sfField sys A f P (zEff τ) ξ₂).2.1 i -
          (P.Phi i - P.K i * P.Psi i) *ᵥ ξ₂.2.1 i)‖ ≤
        (opN (P.K i) + opN (P.Ups i) * K_ω i + opN (P.Phi i - P.K i * P.Psi i)) * ‖ξ₁ - ξ₂‖ := by
      have hsplit :
          (-(P.K i *ᵥ ξ₁.1 i) + P.Ups i *ᵥ (sfField sys A f P (zEff τ) ξ₁).2.1 i -
            (P.Phi i - P.K i * P.Psi i) *ᵥ ξ₁.2.1 i) -
          (-(P.K i *ᵥ ξ₂.1 i) + P.Ups i *ᵥ (sfField sys A f P (zEff τ) ξ₂).2.1 i -
            (P.Phi i - P.K i * P.Psi i) *ᵥ ξ₂.2.1 i) =
          -(P.K i *ᵥ ξ₁.1 i - P.K i *ᵥ ξ₂.1 i) +
            (P.Ups i *ᵥ (sfField sys A f P (zEff τ) ξ₁).2.1 i -
              P.Ups i *ᵥ (sfField sys A f P (zEff τ) ξ₂).2.1 i) -
            ((P.Phi i - P.K i * P.Psi i) *ᵥ ξ₁.2.1 i -
              (P.Phi i - P.K i * P.Psi i) *ᵥ ξ₂.2.1 i) := by abel
      rw [hsplit]
      have htri := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_neg _).trans_le hK_b) hU_b)) hP_b)
      exact htri.trans_eq (by ring)
    have hB_b := (mulVec_sub_norm_le (sys.B i) _ _).trans
      (mul_le_mul_of_nonneg_left hinner (norm_nonneg _))
    have hKxi : K_x i ≤ K_lip :=
      (Finset.single_le_sum (fun j _ ↦ hKx_nn j) (Finset.mem_univ i)).trans (le_max_left _ _)
    rw [Pi.sub_apply]; dsimp only [sfField]; rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hA_b hB_b).trans
      ((le_of_eq (by dsimp only [K_x, opN]; ring)).trans
        (mul_le_mul_of_nonneg_right hKxi (norm_nonneg _))))
  have hρ_lip : ‖(sfField sys A f P (zEff τ) ξ₁).2.1 - (sfField sys A f P (zEff τ) ξ₂).2.1‖ ≤
      K_lip * ‖ξ₁ - ξ₂‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))).mpr fun i ↦
      (hω_lip i).trans (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ ↦ hKω_nn j)
        (Finset.mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _))) (norm_nonneg _))
  have hv_lip : ‖(sfField sys A f P (zEff τ) ξ₁).2.2 - (sfField sys A f P (zEff τ) ξ₂).2.2‖ ≤
      K_lip * ‖ξ₁ - ξ₂‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))).mpr fun i ↦
      (hlap_bd i).trans (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ ↦ hKv_nn j)
        (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le hx_lip (max_le hρ_lip hv_lip)

/-- Global existence of solutions on `[0, ∞)` to the state-feedback closed-loop system `(2)+(6)`
from arbitrary initial `(x₀, ρ₀)` with `v_i(0) = 0` and `z_i(0) = e_i`. -/
theorem exists_stateFeedbackSol {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : StateFeedbackParams sys)
    (x₀ : ∀ i : Fin N, Fin (n i) → ℝ) (ρ₀ : Fin N → Fin q → ℝ) :
    ∃ (x : ℝ → ∀ i : Fin N, Fin (n i) → ℝ) (ρ v : ℝ → Fin N → Fin q → ℝ)
      (z : ℝ → Fin N → Fin N → ℝ),
      IsStateFeedbackSol sys A f P x ρ v z ∧ x 0 = x₀ ∧ ρ 0 = ρ₀ := by
  let E := (∀ i : Fin N, Fin (n i) → ℝ) × (Fin N → Fin q → ℝ) × (Fin N → Fin q → ℝ)
  let zEff : ℝ → Fin N → Fin N → ℝ := fun τ i j ↦
    NormedSpace.exp ((max τ 0) • (-A.outLaplacian)) i j
  obtain ⟨zMin, hzMin, hz_ge⟩ := exists_pos_le_exp_neg_outLaplacian_diag hG
  have hzEff_ge : ∀ τ i, zMin ≤ zEff τ i i := fun τ i ↦ hz_ge (max τ 0) (le_max_right τ 0) i
  have hzEff_inv_cont : ∀ i, Continuous fun τ : ℝ ↦ (zEff τ i i)⁻¹ := fun i ↦
    (((Matrix.continuous_exp_smul (-A.outLaplacian)).matrix_elem i i).comp
      (continuous_id.max continuous_const)).inv₀ fun τ ↦ (hzMin.trans_le (hzEff_ge τ i)).ne'
  have hgrad_cont : ∀ i, Continuous fun u : Fin q → ℝ ↦
      (gradient (f i) (WithLp.toLp 2 u)).ofLp := fun i ↦
    Metric.continuous_iff.mpr fun u' ε hε ↦ by
      have hMq : 0 < M i * (q : ℝ) + 1 := by
        linarith [mul_nonneg (hCost.M_pos i).le (Nat.cast_nonneg q)]
      refine ⟨ε / (M i * (q : ℝ) + 1), div_pos hε hMq, fun v hv ↦ ?_⟩
      rw [dist_eq_norm] at hv ⊢
      have hbd : (M i * (q : ℝ)) * ‖v - u'‖ ≤ (M i * (q : ℝ) + 1) * ‖v - u'‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      exact (grad_ofLp_lip hCost i v u').trans_lt
        (hbd.trans_lt ((mul_lt_mul_of_pos_left hv hMq).trans_eq (mul_div_cancel₀ ε hMq.ne')))
  let F : ℝ → E → E := fun τ ξ ↦ sfField sys A f P (zEff τ) ξ
  have hω_cont : ∀ i, Continuous fun p : ℝ × E ↦ (F p.1 p.2).2.1 i := fun i ↦ by
    have hx_c : ∀ j, Continuous fun p : ℝ × E ↦ p.2.1 j := fun j ↦
      (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    have hv_c : Continuous fun p : ℝ × E ↦ p.2.2.2 i :=
      (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hc_c : ∀ j, Continuous fun p : ℝ × E ↦ sys.C j *ᵥ p.2.1 j := fun j ↦
      continuous_const.matrix_mulVec (hx_c j)
    dsimp only [F, sfField]; simp_rw [omegaTerm_def]
    exact ((((hzEff_inv_cont i).comp continuous_fst).smul
      ((hgrad_cont i).comp (hc_c i))).neg.sub ((continuous_finsetSum Finset.univ fun j _ ↦
        ((hc_c i).sub (hc_c j)).const_smul (A i j)).const_smul P.γ₁)).sub (hv_c.const_smul P.γ₂)
  have hF_cont : Continuous (Function.uncurry F) := by
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_)
      (Continuous.prodMk (continuous_pi hω_cont) (continuous_pi fun i ↦ ?_))
    · have hx_c : Continuous fun p : ℝ × E ↦ p.2.1 i :=
        (continuous_apply i).comp (continuous_fst.comp continuous_snd)
      have hρ_c : Continuous fun p : ℝ × E ↦ p.2.2.1 i :=
        (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
      exact (continuous_const.matrix_mulVec hx_c).add (continuous_const.matrix_mulVec
        (((continuous_const.matrix_mulVec hx_c).neg.add
          (continuous_const.matrix_mulVec (hω_cont i))).sub (continuous_const.matrix_mulVec hρ_c)))
    · have hx_c : ∀ j, Continuous fun p : ℝ × E ↦ p.2.1 j := fun j ↦
        (continuous_apply j).comp (continuous_fst.comp continuous_snd)
      exact (continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_const.matrix_mulVec (hx_c i)).sub
          (continuous_const.matrix_mulVec (hx_c j))).const_smul (A i j)).const_smul P.γ₁
  obtain ⟨K_lip, hF_lip⟩ := sfFlow_lip hCost P hzMin zEff hzEff_ge
  let γ := ODE.nonautFlowGlobal F 0 (x₀, ρ₀, 0)
  let x : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun t ↦ (γ t).1
  let ρ : ℝ → Fin N → Fin q → ℝ := fun t ↦ (γ t).2.1
  let v : ℝ → Fin N → Fin q → ℝ := fun t ↦ (γ t).2.2
  let z : ℝ → Fin N → Fin N → ℝ := fun t i j ↦ NormedSpace.exp (t • (-A.outLaplacian)) i j
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (F t (γ t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 (x₀, ρ₀, 0)
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_d t).continuousAt
  have hz_eff_eq : ∀ t ≥ (0 : ℝ), zEff t = z t := fun t ht ↦ by
    ext i j; simp only [zEff, z, max_eq_left ht]
  refine ⟨x, ρ, v, z, ?_, by simp [x, γ], by simp [ρ, γ]⟩
  refine ⟨?_, (continuous_fst.comp (continuous_snd.comp hγ_cont)).continuousOn,
    (continuous_snd.comp (continuous_snd.comp hγ_cont)).continuousOn, ?_,
    fun i ↦ by simp [v, γ], fun i j ↦ by simp [z, Matrix.one_apply],
    fun t ht i ↦ exp_neg_outLaplacian_diag_pos hG ht i, ?_, ?_, ?_, ?_⟩
  · rw [show (fun t ↦ stackVec (x t)) = fun t ⟨i, j⟩ ↦ x t i j from
      funext fun t ↦ funext fun ⟨i, j⟩ ↦ stackVec_apply (x t) i j]
    exact (continuous_pi fun ⟨i, j⟩ ↦ ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst.comp hγ_cont)))).continuousOn
  · exact (continuous_pi fun i ↦ continuous_pi fun j ↦
      (Matrix.continuous_exp_smul (-A.outLaplacian)).matrix_elem i j).continuousOn
  · intro t ht i
    have hd := (hasDerivAt_pi.mp (hasFDerivAt_fst.comp_hasDerivAt t (hγ_d t)) i).hasDerivWithinAt
      (s := Ici 0)
    rw [← hz_eff_eq t ht]
    convert hd using 1 <;> rfl
  · intro t ht i
    have hd := (hasDerivAt_pi.mp
      (hasFDerivAt_fst.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t (hγ_d t)))
      i).hasDerivWithinAt (s := Ici 0)
    rw [← hz_eff_eq t ht]
    convert hd using 1 <;> rfl
  · intro t _ i
    have hd := (hasDerivAt_pi.mp
      (hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t (hγ_d t)))
      i).hasDerivWithinAt (s := Ici 0)
    convert hd using 1 <;> rfl
  · intro t _ i
    have hd := hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul_left (-A.outLaplacian) t) i
    exact (hd.congr_deriv (neg_outLaplacian_mul_apply A (z t) i)).hasDerivWithinAt

/-- **Steps 2–3 (`arXiv.tex:476-484`)**: Under any state-feedback parameters satisfying the gain
conditions `(26)`, every closed-loop solution of `(2)+(6)` converges exponentially to the unique
global optimal consensus output `1_N ⊗ y*` at a uniform rate `α > 0`. -/
theorem stateFeedback_exp_converges_of_gains {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : StateFeedbackParams sys)
    {rMin mMin MMax cNormSq acNormSq δ : ℝ}
    (hrMin_pos : 0 < rMin) (hrMin : ∀ i : Fin N, rMin ≤ leftEigenvector A i)
    (hmMin : ∀ i : Fin N, mMin ≤ m i) (hMMax : ∀ i : Fin N, M i ≤ MMax)
    (hcNormSq : ∀ i (u : Fin q → ℝ), ((sys.C i)ᵀ *ᵥ u) ⬝ᵥ ((sys.C i)ᵀ *ᵥ u) ≤ cNormSq * (u ⬝ᵥ u))
    (hacNormSq_nn : 0 ≤ acNormSq)
    (hacNormSq : ∀ i (v : Fin (n i) → ℝ),
      ((sys.A i - sys.B i * P.K i) *ᵥ v) ⬝ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ v) ≤
        acNormSq * (v ⬝ᵥ v))
    (hδ : 0 < δ)
    (hcond1 : 0 < 2 * mMin - (MMax ^ 2 + cNormSq) / δ)
    (hcond2 : 0 < P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (4 * δ))
    (hcond3 : 0 < P.γ₁ * spectralGap A (leftEigenvector A) - P.γ₂ ^ 2 / δ) :
    have := hG.nonempty_agents
    ∃ α > (0 : ℝ), ∀ {x : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {ρ v : ℝ → Fin N → Fin q → ℝ}
      {z : ℝ → Fin N → Fin N → ℝ},
      IsStateFeedbackSol sys A f P x ρ v z →
      ∃ K > (0 : ℝ), ∀ t ≥ (0 : ℝ),
        eucNorm (agentOutput sys (x t) - replicateOut N (yStar f hCost).ofLp) ≤
          K * Real.exp (-α * t) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _
  let r := leftEigenvector A
  obtain ⟨C_Z, hCZ, α_Z, hαZ, hz_exp⟩ := inv_exp_neg_outLaplacian_diag_sub_inv_r_exp_converges hG
  obtain ⟨P_c, δ_c, m_low, m_up, eps, _, hm_low, hm_up, heps, hV_b, hV_d⟩ :=
    composite_lyap_core hCost hG P hrMin_pos hrMin hmMin hMMax hcNormSq hacNormSq_nn
      hacNormSq hδ hcond1 hcond2 hcond3
  let lam := min (eps / (4 * m_up)) α_Z
  refine ⟨lam / 2, half_pos (lt_min (by positivity) hαZ), fun {x ρ v z} hsol ↦ ?_⟩
  let tx : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun s i ↦ x s i - eqXBar f hCost P i
  let tr : ℝ → Fin N → Fin q → ℝ := fun s i ↦ ρ s i - eqRhoBar f hCost i
  let tv : ℝ → Fin N → Fin q → ℝ := fun s i ↦ v s i - eqVBar f hCost P r i
  let cX : ℝ → Fin N → Fin q → ℝ := fun s i ↦ sys.C i *ᵥ tx s i
  let e : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun s i ↦ tx s i - P.Psi i *ᵥ tr s i
  let S : ℝ → ℝ := fun s ↦
    (∑ i, cX s i ⬝ᵥ cX s i) + (∑ i, tv s i ⬝ᵥ tv s i) + (∑ i, e s i ⬝ᵥ e s i)
  let V : ℝ → ℝ := fun s ↦ V1_lyap r (cX s) (tv s) + δ_c * V2_lyap P_c (e s)
  have hz_eq : ∀ t ≥ (0 : ℝ), ∀ i j : Fin N,
      z t i j = NormedSpace.exp (t • (-A.outLaplacian)) i j :=
    z_sol_eq_exp_neg_outLaplacian hsol.z_cont hsol.z_init hsol.z_deriv
  have hz_bound : ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
      |(r i)⁻¹ - (z t i i)⁻¹| ≤ C_Z * Real.exp (-α_Z * t) := fun t ht i ↦ by
    rw [abs_sub_comm, hz_eq t ht i i]; exact hz_exp t ht i
  have hv_sum : ∀ s ∈ Ici (0 : ℝ), ∑ i : Fin N, r i • tv s i = 0 := fun s hs ↦ by
    have h1 := sum_leftEigenvector_smul_v_eq_zero hG hsol.v_init hsol.v_deriv s hs
    have h2 := sum_smul_eqVBar f hCost P (leftEigenvector_pos hG)
    dsimp only [tv, r]; simp only [smul_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]
  have hderivs := stateFeedback_error_derivs hCost hG P hsol.x_deriv hsol.rho_deriv hsol.v_deriv
  let pert : ℝ → Fin N → Fin q → ℝ := fun s i ↦
    ((r i)⁻¹ - (z s i i)⁻¹) •
      (((gradient (f i) (WithLp.toLp 2 (cX s i + (yStar f hCost).ofLp))).ofLp -
        (gradient (f i) (yStar f hCost)).ofLp) + (gradient (f i) (yStar f hCost)).ofLp)
  obtain ⟨V', hV'_d⟩ := hV_d (cX := cX) (tildeV := tv) (e := e) (pert := pert)
    hv_sum (fun s hs i ↦ (hderivs s hs i).1) (fun s hs i ↦ (hderivs s hs i).2.1)
    (fun s hs i ↦ (hderivs s hs i).2.2)
  have hV_cont : ContinuousOn V (Ici 0) := fun s hs ↦ (hV'_d s hs).1.continuousWithinAt
  have hS_ge : ∀ t ∈ Ici (0 : ℝ),
      (∑ i, cX t i ⬝ᵥ cX t i) + (∑ i, tv t i ⬝ᵥ tv t i) ≤ S t := fun t _ ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)
  obtain ⟨K_V, hKV, hV_dec⟩ := pert_iss_exp_decay hCost hG hMMax hCZ hαZ hm_low hm_up heps
    hz_bound hV_cont (fun t _ ↦ hV_b (cX t) (tv t) (e t)) hS_ge
    (fun t ht ↦ (hV'_d t ht).1) (fun t ht ↦ (hV'_d t ht).2)
  let K : ℝ := Real.sqrt (K_V / m_low) + 1
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  have h_sum_cX : (∑ i, cX t i ⬝ᵥ cX t i) ≤ S t := by
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
      dotProduct_self_nonneg (tv t i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
      dotProduct_self_nonneg (e t i)
    dsimp only [S]; linarith
  have h_out_sq : eucNorm (agentOutput sys (x t) - replicateOut N (yStar f hCost).ofLp) ^ 2 ≤
      (K_V / m_low) * Real.exp (-lam * t) := by
    rw [agentOutput_sub_replicateOut_sq hCost P (x t)]
    calc ∑ i, cX t i ⬝ᵥ cX t i ≤ S t := h_sum_cX
      _ ≤ V t / m_low := (le_div_iff₀' hm_low).mpr (hV_b (cX t) (tv t) (e t)).1
      _ ≤ (K_V * Real.exp (-lam * t)) / m_low := div_le_div_of_nonneg_right (hV_dec t ht) hm_low.le
      _ = (K_V / m_low) * Real.exp (-lam * t) := by ring
  have hK_sq : K_V / m_low ≤ K ^ 2 := by
    have hnn : 0 ≤ K_V / m_low := by positivity
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (K_V / m_low)]
  have hexp_sq : Real.exp (-lam * t) = (Real.exp (-(lam / 2) * t)) ^ 2 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hexp_sq] at h_out_sq
  exact h_out_sq.trans ((mul_le_mul_of_nonneg_right hK_sq (sq_nonneg _)).trans_eq (by ring))

/-- **Theorem 1 (``, parameterized version)**: Given arbitrary regulator triplets
and Hurwitz feedback gains `K_i` (with `(Υ, Φ, Ψ)` and `K` fixed), there exist positive gains
`γ₁, γ₂ > 0` satisfying `(26)` such that every state-feedback trajectory of `(2)+(6)` from any
initial `(x₀, ρ₀)` converges exponentially at a uniform rate `α > 0` to `1_N ⊗ y*`. -/
theorem theorem1_state_feedback_of_params {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A)
    (Ups Phi : ∀ i : Fin N, Matrix (Fin (p i)) (Fin q) ℝ)
    (Psi : ∀ i : Fin N, Matrix (Fin (n i)) (Fin q) ℝ)
    (K_fb : ∀ i : Fin N, Matrix (Fin (p i)) (Fin (n i)) ℝ)
    (hTrip : IsRegulatorTriplet sys Ups Phi Psi)
    (hK_hurwitz : ∀ i : Fin N, (sys.A i - sys.B i * K_fb i).IsHurwitzStable) :
    have := hG.nonempty_agents
    ∃ (γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂),
      let P : StateFeedbackParams sys :=
        ⟨Ups, Phi, Psi, K_fb, γ₁, γ₂, hTrip, hK_hurwitz, hγ₁, hγ₂⟩
      ∃ α > (0 : ℝ), ∀ (x₀ : ∀ i : Fin N, Fin (n i) → ℝ) (ρ₀ : Fin N → Fin q → ℝ),
        ∃ (x : ℝ → ∀ i : Fin N, Fin (n i) → ℝ) (ρ v : ℝ → Fin N → Fin q → ℝ)
          (z : ℝ → Fin N → Fin N → ℝ),
          IsStateFeedbackSol sys A f P x ρ v z ∧ x 0 = x₀ ∧ ρ 0 = ρ₀ ∧
          (∀ {x' : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {ρ' v' : ℝ → Fin N → Fin q → ℝ}
            {z' : ℝ → Fin N → Fin N → ℝ},
            IsStateFeedbackSol sys A f P x' ρ' v' z' →
            ∃ K > (0 : ℝ), ∀ t ≥ (0 : ℝ),
              eucNorm (agentOutput sys (x' t) - replicateOut N (yStar f hCost).ofLp) ≤
                K * Real.exp (-α * t)) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _
  let r := leftEigenvector A
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  let mMin : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  let MMax : ℝ := Finset.univ.sup' Finset.univ_nonempty M
  let cNormSq : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ frobNormSq (sys.C i)
  let acNormSq : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun i ↦ frobNormSq (sys.A i - sys.B i * K_fb i)
  have hrMin_pos : 0 < rMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ leftEigenvector_pos hG i
  have hmMin_pos : 0 < mMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hCost.m_pos i
  have hrMin : ∀ i, rMin ≤ r i := fun i ↦ Finset.inf'_le r (Finset.mem_univ i)
  have hmMin : ∀ i, mMin ≤ m i := fun i ↦ Finset.inf'_le m (Finset.mem_univ i)
  have hMMax : ∀ i, M i ≤ MMax := fun i ↦ Finset.le_sup' M (Finset.mem_univ i)
  have hcNormSq_nn : 0 ≤ cNormSq := le_trans (frobNormSq_nonneg _)
    (Finset.le_sup' (fun i ↦ frobNormSq (sys.C i)) (Finset.mem_univ (Classical.arbitrary _)))
  have hacNormSq_nn : 0 ≤ acNormSq := le_trans (frobNormSq_nonneg _)
    (Finset.le_sup' (fun i ↦ frobNormSq (sys.A i - sys.B i * K_fb i))
      (Finset.mem_univ (Classical.arbitrary _)))
  have hcNormSq : ∀ i u, ((sys.C i)ᵀ *ᵥ u) ⬝ᵥ ((sys.C i)ᵀ *ᵥ u) ≤ cNormSq * (u ⬝ᵥ u) :=
    fun i u ↦ (dotProduct_mulVec_le_frobNormSq (sys.C i)ᵀ u).trans
      (mul_le_mul_of_nonneg_right ((frobNormSq_transpose (sys.C i)).le.trans
        (Finset.le_sup' (fun j ↦ frobNormSq (sys.C j)) (Finset.mem_univ i)))
        (dotProduct_self_nonneg u))
  have hacNormSq : ∀ i v,
      ((sys.A i - sys.B i * K_fb i) *ᵥ v) ⬝ᵥ ((sys.A i - sys.B i * K_fb i) *ᵥ v) ≤
        acNormSq * (v ⬝ᵥ v) := fun i v ↦
    (dotProduct_mulVec_le_frobNormSq (sys.A i - sys.B i * K_fb i) v).trans
      (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun j ↦ frobNormSq (sys.A j - sys.B j * K_fb j)) (Finset.mem_univ i))
        (dotProduct_self_nonneg v))
  have hlam2 : 0 < spectralGap A r :=
    spectralGap_pos hG (leftEigenvector_pos hG) (leftEigenvector_vecMul_outLaplacian hG)
  let δ : ℝ := (MMax ^ 2 + cNormSq) / (2 * mMin) + 1
  have hδ : 0 < δ := by positivity
  let γ₂ : ℝ := (5 * δ ^ 2 + cNormSq) / (4 * δ * rMin) + 1
  have hγ₂ : 0 < γ₂ := by positivity
  let γ₁ : ℝ := γ₂ ^ 2 / (spectralGap A r * δ) + 1
  have hγ₁ : 0 < γ₁ := by positivity
  have hcond1 : 0 < 2 * mMin - (MMax ^ 2 + cNormSq) / δ := by
    have hlt : (MMax ^ 2 + cNormSq) / (2 * mMin) < δ := by dsimp only [δ]; linarith
    have hm_gt : MMax ^ 2 + cNormSq < 2 * mMin * δ :=
      (div_lt_iff₀' (by positivity : 0 < 2 * mMin)).mp hlt
    have hdiv_lt : (MMax ^ 2 + cNormSq) / δ < 2 * mMin :=
      (div_lt_iff₀ hδ).mpr (by linarith)
    linarith
  have hcond2 : 0 < γ₂ * rMin - 5 * δ / 4 - cNormSq / (4 * δ) := by
    have hlt : (5 * δ ^ 2 + cNormSq) / (4 * δ * rMin) < γ₂ := by dsimp only [γ₂]; linarith
    have h1 : 5 * δ ^ 2 + cNormSq < γ₂ * (4 * δ * rMin) :=
      (div_lt_iff₀ (by positivity : 0 < 4 * δ * rMin)).mp hlt
    have h2 : 5 * δ / 4 + cNormSq / (4 * δ) = (5 * δ ^ 2 + cNormSq) / (4 * δ) := by
      field_simp [hδ.ne']
    rw [sub_sub, h2, sub_pos, div_lt_iff₀ (by positivity : 0 < 4 * δ)]
    nlinarith
  have hcond3 : 0 < γ₁ * spectralGap A r - γ₂ ^ 2 / δ := by
    have hlt : γ₂ ^ 2 / (spectralGap A r * δ) < γ₁ := by dsimp only [γ₁]; linarith
    have h1 : γ₂ ^ 2 < γ₁ * (spectralGap A r * δ) :=
      (div_lt_iff₀ (mul_pos hlam2 hδ)).mp hlt
    rw [sub_pos, div_lt_iff₀ hδ]
    linarith
  let P : StateFeedbackParams sys := ⟨Ups, Phi, Psi, K_fb, γ₁, γ₂, hTrip, hK_hurwitz, hγ₁, hγ₂⟩
  obtain ⟨α, hα, hconv⟩ := stateFeedback_exp_converges_of_gains hCost hG P hrMin_pos hrMin hmMin
    hMMax hcNormSq hacNormSq_nn hacNormSq hδ hcond1 hcond2 hcond3
  refine ⟨γ₁, γ₂, hγ₁, hγ₂, α, hα, fun x₀ ρ₀ ↦ ?_⟩
  obtain ⟨x, ρ, v, z, hsol, hx0, hρ0⟩ := exists_stateFeedbackSol hCost hG P x₀ ρ₀
  exact ⟨x, ρ, v, z, hsol, hx0, hρ0, fun hsol' ↦ hconv hsol'⟩

/-- **Theorem 1 (``, `arXiv.tex:332-334`)**: Suppose Assumptions 1–3
(`AssumpCost`, `AssumpGraph`, `AssumpRegulator`) hold. Then there exist admissible state-feedback
controller parameters `P` (`γ₁, γ₂ > 0`) such that for every initial condition `(x₀, ρ₀)` there
exists a closed-loop solution on `[0, ∞)` and every closed-loop output trajectory `Y(t)` converges
exponentially to the global optimal consensus vector `1_N ⊗ y*` at a uniform rate `α > 0`. -/
theorem theorem1_state_feedback {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (hReg : AssumpRegulator sys) :
    have := hG.nonempty_agents
    ∃ P : StateFeedbackParams sys, ∃ α > (0 : ℝ),
      ∀ (x₀ : ∀ i : Fin N, Fin (n i) → ℝ) (ρ₀ : Fin N → Fin q → ℝ),
        ∃ (x : ℝ → ∀ i : Fin N, Fin (n i) → ℝ) (ρ v : ℝ → Fin N → Fin q → ℝ)
          (z : ℝ → Fin N → Fin N → ℝ),
          IsStateFeedbackSol sys A f P x ρ v z ∧ x 0 = x₀ ∧ ρ 0 = ρ₀ ∧
          (∀ {x' : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {ρ' v' : ℝ → Fin N → Fin q → ℝ}
            {z' : ℝ → Fin N → Fin N → ℝ},
            IsStateFeedbackSol sys A f P x' ρ' v' z' →
            ∃ K > (0 : ℝ), ∀ t ≥ (0 : ℝ),
              eucNorm (agentOutput sys (x' t) - replicateOut N (yStar f hCost).ofLp) ≤
                K * Real.exp (-α * t)) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _
  obtain ⟨Ups, Phi, Psi, hTrip⟩ := lemma5_regulator_triplets hReg
  have hK : ∀ i : Fin N, ∃ K_i : Matrix (Fin (p i)) (Fin (n i)) ℝ,
      (sys.A i - sys.B i * K_i).IsHurwitzStable := fun i ↦ by
    obtain ⟨K₀, hK₀⟩ := Matrix.isContinuousStabilizable_iff.mp (hReg.stabilizable i)
    refine ⟨-K₀, ?_⟩
    simpa only [Matrix.mul_neg, sub_neg_eq_add] using hK₀
  choose K_fb hK_hurwitz using hK
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, α, hα, hres⟩ :=
    theorem1_state_feedback_of_params hCost hG Ups Phi Psi K_fb hTrip hK_hurwitz
  exact ⟨⟨Ups, Phi, Psi, K_fb, γ₁, γ₂, hTrip, hK_hurwitz, hγ₁, hγ₂⟩, α, hα, hres⟩

end StateFeedbackAnalysis

end Papers.arxiv_2111_08471
