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
# Observer-Based Output-Feedback Controller and Theorem 2 (`arXiv:2111.08471v1`)

Formalization under standard Lean axioms of the distributed observer-based output-feedback control
law `(29)` and Theorem 2 (``, Appendix ``) for Jin Zhang, Lu Liu,
Haibo Ji, and Xinghu Wang, *Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems
Over Weight-Unbalanced Directed Networks* (`arXiv:2111.08471v1`).

## Main declarations

* `IsOutputNominalEquilibrium`, `output_equilibrium_coincides`: Nominal equilibrium equations
  `(34)` for `x̆_i = x_i - x̂_i` and characterization `x̆̄ = 0`, reducing `(x̄, ρ̄, v̄)` to the
  state-feedback nominal equilibrium.
* `nominal_outputFeedback_exp_stable`: Nominal exponential stability of `(35)` using the composite
  Lyapunov function `V̄ = V₁ + δ_c V₂ + δ_o V₃` with `δ_o = 2 δ ‖B K‖² + 1` (`arXiv.tex:821-870`).
* `exists_outputFeedbackSol`: Global existence on `[0, ∞)` of closed-loop observer-based
  output-feedback trajectories solving `(2)+(29)` from arbitrary `(x₀, x̂₀, ρ₀)`.
* `outputFeedback_exp_converges_of_gains`: Exponential convergence of both output consensus errors
  `y_i(t) → y*` and observer estimation errors `x_i(t) - x̂_i(t) → 0` under the Appendix gain
  conditions (`arXiv.tex:862-869`).
* `theorem2_output_feedback_of_params`, `theorem2_output_feedback`: Theorem 2 (``,
  `arXiv.tex:537-543`, Appendix `755-872`).

## Source correspondence

* Section III-B (`arXiv.tex:499-543`): Equations `(29)`–`(31)` and Theorem 2 (``).
* Appendix (`arXiv.tex:755-872`): Equations `(33)`–`(40)` and gain conditions (`arXiv.tex:862-869`).

## Formalization Notes

* None in Theorem 2 or the Appendix proof.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_08471

section OutputFeedbackAnalysis

/-- Equilibrium condition `(34)` (`arXiv.tex:796-803`) for the nominal output-feedback system
`(35)` in error coordinates `x̆ = x - x̂`. -/
structure IsOutputNominalEquilibrium {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) (P : OutputFeedbackParams sys)
    (r : Fin N → ℝ)
    (xBar xBreveBar : ∀ i : Fin N, Fin (n i) → ℝ)
    (ρBar vBar : Fin N → Fin q → ℝ) : Prop where
  /-- Equation `(34a)`: `(A_i - B_i K_i)(x̄_i - Ψ_i ρ̄_i) + B_i K_i x̆̄_i = 0`. -/
  state_eq : ∀ i : Fin N,
    (sys.A i - sys.B i * P.K i) *ᵥ (xBar i - P.Psi i *ᵥ ρBar i) +
      (sys.B i * P.K i) *ᵥ xBreveBar i = 0
  /-- Equation `(34b)`: `(A_i - H_i C_i) x̆̄_i = 0`. -/
  breve_eq : ∀ i : Fin N, (sys.A i - P.H i * sys.C i) *ᵥ xBreveBar i = 0
  /-- Equation `(34c)`: `-(r_i)⁻¹ ∇ f_i(C_i x̄_i) - γ_2 v̄_i = 0`. -/
  rho_eq : ∀ i : Fin N,
    -((r i)⁻¹ • (gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ xBar i))).ofLp) -
      P.γ₂ • vBar i = 0
  /-- Equation `(34d)`: `γ_1 ∑_j a_{ij} (C_i x̄_i - C_j x̄_j) = 0`. -/
  v_eq : ∀ i : Fin N,
    P.γ₁ • (∑ j : Fin N, A i j • (sys.C i *ᵥ xBar i - sys.C j *ᵥ xBar j)) = 0

/-- Since `A_i - H_i C_i` is Hurwitz (`arXiv.tex:804`), `(34b)` implies `x̆̄ = 0`, so `(34)`
coincides with the state-feedback nominal equilibrium equations and optimality (`ȳ_i = y*`). -/
theorem output_equilibrium_coincides {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : OutputFeedbackParams sys)
    {r : Fin N → ℝ} (hr_pos : ∀ i : Fin N, 0 < r i)
    {xBar xBreveBar : ∀ i : Fin N, Fin (n i) → ℝ} {ρBar vBar : Fin N → Fin q → ℝ}
    (hEq : IsOutputNominalEquilibrium sys A f P r xBar xBreveBar ρBar vBar)
    (hv_sum : ∑ i : Fin N, r i • vBar i = 0) :
    have := hG.nonempty_agents
    (∀ i : Fin N, xBreveBar i = 0) ∧
      (∀ i : Fin N, sys.C i *ᵥ xBar i = (yStar f hCost).ofLp) ∧
      (agentOutput sys xBar ∈ consensusSet A q ∧
        IsMinOn (liftCost f) (consensusSet A q) (agentOutput sys xBar)) ∧
      xBar = eqXBar f hCost P.toStateFeedbackParams ∧
      ρBar = eqRhoBar f hCost ∧
      vBar = eqVBar f hCost P.toStateFeedbackParams r := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  have hxBreve : ∀ i : Fin N, xBreveBar i = 0 := fun i ↦ by
    obtain ⟨P_o, hP_o, hLyap⟩ := exists_posDef_lyapunov_neg_one (P.hurwitz_H i)
    let M_i := sys.A i - P.H i * sys.C i
    have hM0 : M_i *ᵥ xBreveBar i = 0 := hEq.breve_eq i
    have h1 : (M_i *ᵥ xBreveBar i) ⬝ᵥ (P_o *ᵥ xBreveBar i) = 0 := by rw [hM0, zero_dotProduct]
    have h2 : xBreveBar i ⬝ᵥ (P_o *ᵥ (M_i *ᵥ xBreveBar i)) = 0 := by
      rw [hM0, Matrix.mulVec_zero, dotProduct_zero]
    have hleft : (M_i *ᵥ xBreveBar i) ⬝ᵥ (P_o *ᵥ xBreveBar i) =
        xBreveBar i ⬝ᵥ (M_iᵀ *ᵥ (P_o *ᵥ xBreveBar i)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec (P_o *ᵥ xBreveBar i) M_i (xBreveBar i),
        ← Matrix.mulVec_transpose, dotProduct_comm]
    have hsum : -(xBreveBar i ⬝ᵥ xBreveBar i) = 0 := by
      have hcalc : (M_i *ᵥ xBreveBar i) ⬝ᵥ (P_o *ᵥ xBreveBar i) +
          xBreveBar i ⬝ᵥ (P_o *ᵥ (M_i *ᵥ xBreveBar i)) = -(xBreveBar i ⬝ᵥ xBreveBar i) := by
        rw [hleft, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← dotProduct_add,
          ← Matrix.add_mulVec, hLyap, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
      linarith
    have hdot0 : xBreveBar i ⬝ᵥ xBreveBar i = 0 := by linarith
    by_contra hne
    exact (hP_o.dotProduct_mulVec_pos hne).ne' <| by
      rcases eq_or_ne (xBreveBar i) 0 with h | h
      · exact (hne h).elim
      · have hnorm := Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ ↦ mul_self_nonneg (xBreveBar i k)) |>.mp hdot0
        exfalso; apply hne; ext k; exact mul_self_eq_zero.mp (hnorm k (Finset.mem_univ k))
  have hNom : IsNominalEquilibrium sys A f P.toStateFeedbackParams r xBar ρBar vBar :=
    { state_eq := fun i ↦ by
        simpa only [hxBreve i, Matrix.mulVec_zero, add_zero] using hEq.state_eq i
      rho_eq := hEq.rho_eq
      v_eq := hEq.v_eq }
  have hL6 := lemma6_equilibrium_optimality hCost hG P.toStateFeedbackParams hr_pos hNom hv_sum
  exact ⟨hxBreve, hL6⟩

private lemma outputFeedback_error_derivs {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : OutputFeedbackParams sys)
    {x xHat : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {ρ v : ℝ → Fin N → Fin q → ℝ}
    {z : ℝ → Fin N → Fin N → ℝ}
    (x_deriv : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ x s i)
        (sys.A i *ᵥ x t i + sys.B i *ᵥ
          (-(P.K i *ᵥ xHat t i) + P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i -
            (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i)) (Ici 0) t)
    (xHat_deriv : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ xHat s i)
        (sys.A i *ᵥ xHat t i +
          sys.B i *ᵥ
            (-(P.K i *ᵥ xHat t i) + P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i -
              (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i) +
          P.H i *ᵥ (sys.C i *ᵥ x t i - sys.C i *ᵥ xHat t i)) (Ici 0) t)
    (rho_deriv : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ ρ s i)
        (omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i) (Ici 0) t)
    (v_deriv : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ v s i)
        (P.γ₁ • ∑ j : Fin N, A i j • (sys.C i *ᵥ x t i - sys.C j *ᵥ x t j)) (Ici 0) t) :
    have := hG.nonempty_agents
    let P_sf := P.toStateFeedbackParams
    ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ sys.C i *ᵥ (x s i - eqXBar f hCost P_sf i))
        (sys.C i *ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ
            ((x t i - eqXBar f hCost P_sf i) - P.Psi i *ᵥ (ρ t i - eqRhoBar f hCost i))) -
          (leftEigenvector A i)⁻¹ •
            ((gradient (f i) (WithLp.toLp 2
              (sys.C i *ᵥ (x t i - eqXBar f hCost P_sf i) + (yStar f hCost).ofLp))).ofLp -
              (gradient (f i) (yStar f hCost)).ofLp) -
          P.γ₁ • (∑ j : Fin N, A i j •
            (sys.C i *ᵥ (x t i - eqXBar f hCost P_sf i) -
              sys.C j *ᵥ (x t j - eqXBar f hCost P_sf j))) -
          P.γ₂ • (v t i - eqVBar f hCost P_sf (leftEigenvector A) i) +
          sys.C i *ᵥ ((sys.B i * P.K i) *ᵥ (x t i - xHat t i)) +
          ((leftEigenvector A i)⁻¹ - (z t i i)⁻¹) •
            (((gradient (f i) (WithLp.toLp 2
              (sys.C i *ᵥ (x t i - eqXBar f hCost P_sf i) + (yStar f hCost).ofLp))).ofLp -
              (gradient (f i) (yStar f hCost)).ofLp) +
              (gradient (f i) (yStar f hCost)).ofLp)) (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ v s i - eqVBar f hCost P_sf (leftEigenvector A) i)
        (P.γ₁ • ∑ j : Fin N, A i j •
          (sys.C i *ᵥ (x t i - eqXBar f hCost P_sf i) -
            sys.C j *ᵥ (x t j - eqXBar f hCost P_sf j))) (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ (x s i - eqXBar f hCost P_sf i) -
          P.Psi i *ᵥ (ρ s i - eqRhoBar f hCost i))
        ((sys.A i - sys.B i * P.K i) *ᵥ
            ((x t i - eqXBar f hCost P_sf i) - P.Psi i *ᵥ (ρ t i - eqRhoBar f hCost i)) +
          (sys.B i * P.K i) *ᵥ (x t i - xHat t i))
        (Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ x s i - xHat s i)
        ((sys.A i - P.H i * sys.C i) *ᵥ (x t i - xHat t i)) (Ici 0) t := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _ P_sf t ht i
  let r := leftEigenvector A
  let cX := fun s j ↦ sys.C j *ᵥ (x s j - eqXBar f hCost P_sf j)
  let tildeV := fun s j ↦ v s j - eqVBar f hCost P_sf r j
  let e := fun s j ↦ (x s j - eqXBar f hCost P_sf j) - P.Psi j *ᵥ (ρ s j - eqRhoBar f hCost j)
  let xBreve := fun s j ↦ x s j - xHat s j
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
    simpa only [tildeV, ← hlap] using (v_deriv t ht i).sub_const (eqVBar f hCost P_sf r i)
  let ω := omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i
  have hbar_diff : eqXBar f hCost P_sf i - P.Psi i *ᵥ eqRhoBar f hCost i = 0 :=
    (P.hurwitz_K i).mulVec_bijective.1
      (by rw [(isNominalEquilibrium_eqPoint A f hCost P_sf r).state_eq i, Matrix.mulVec_zero])
  have he_eq : x t i - P.Psi i *ᵥ ρ t i = e t i := by
    dsimp only [e]
    rw [Matrix.mulVec_sub, ← sub_zero (x t i - P.Psi i *ᵥ ρ t i), ← hbar_diff]; abel
  have hx_rhs : sys.A i *ᵥ x t i + sys.B i *ᵥ
      (-(P.K i *ᵥ xHat t i) + P.Ups i *ᵥ ω - (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i) =
      (sys.A i - sys.B i * P.K i) *ᵥ e t i + P.Psi i *ᵥ ω +
        (sys.B i * P.K i) *ᵥ xBreve t i := by
    rw [← he_eq]
    have hK_split : P.K i *ᵥ xHat t i = P.K i *ᵥ x t i - P.K i *ᵥ xBreve t i := by
      dsimp only [xBreve]; rw [Matrix.mulVec_sub]; abel
    rw [hK_split]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.sub_mulVec,
      Matrix.sub_mul, Matrix.mulVec_mulVec, P.triplet_valid.inputEq i,
      ← Matrix.mul_assoc (sys.B i), P.triplet_valid.stateEq i]
    abel
  have hx_d : HasDerivWithinAt (fun s ↦ x s i - eqXBar f hCost P_sf i)
      ((sys.A i - sys.B i * P.K i) *ᵥ e t i + P.Psi i *ᵥ ω +
        (sys.B i * P.K i) *ᵥ xBreve t i) (Ici 0) t :=
    ((x_deriv t ht i).congr_deriv hx_rhs).sub_const (eqXBar f hCost P_sf i)
  have hρ_d : HasDerivWithinAt (fun s ↦ ρ s i - eqRhoBar f hCost i) ω (Ici 0) t :=
    (rho_deriv t ht i).sub_const (eqRhoBar f hCost i)
  have he_d : HasDerivWithinAt (fun s ↦ e s i)
      ((sys.A i - sys.B i * P.K i) *ᵥ e t i + (sys.B i * P.K i) *ᵥ xBreve t i) (Ici 0) t :=
    (hx_d.sub (hasDerivWithinAt_mulVec (P.Psi i) hρ_d)).congr_deriv (by abel)
  have hxBreve_d : HasDerivWithinAt (fun s ↦ xBreve s i)
      ((sys.A i - P.H i * sys.C i) *ᵥ xBreve t i) (Ici 0) t := by
    refine ((x_deriv t ht i).sub (xHat_deriv t ht i)).congr_deriv ?_
    dsimp only [xBreve]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel
  have hcX_d : HasDerivWithinAt (fun s ↦ cX s i)
      (sys.C i *ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ e t i) + ω +
        sys.C i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i)) (Ici 0) t := by
    have hCP : sys.C i *ᵥ (P.Psi i *ᵥ ω) = ω := by
      rw [Matrix.mulVec_mulVec, P.triplet_valid.outputEq i, Matrix.one_mulVec]
    refine (hasDerivWithinAt_mulVec (sys.C i) hx_d).congr_deriv ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hCP]
  have hω_eq : ω = -(r i)⁻¹ • h - P.γ₁ • (∑ j : Fin N, A i j • (cX t i - cX t j)) -
      P.γ₂ • tildeV t i + pert := by
    have hg_eq : (gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ x t i))).ofLp = h + gStar := by
      dsimp only [h]; rw [hCx i]; abel
    have hv_eq : v t i = tildeV t i + eqVBar f hCost P_sf r i := by dsimp only [tildeV]; abel
    have heq_v : -(P.γ₂ • eqVBar f hCost P_sf r i) = (r i)⁻¹ • gStar := by
      have hrho := (isNominalEquilibrium_eqPoint A f hCost P_sf r).rho_eq i
      rw [output_eqXBar, WithLp.toLp_ofLp, sub_eq_zero] at hrho
      simpa only [neg_neg] using (congrArg Neg.neg hrho).symm
    dsimp only [ω]; rw [omegaTerm_def]; dsimp only
    rw [hlap, hg_eq, hv_eq]
    dsimp only [pert]
    simp only [neg_smul, sub_smul, smul_add, ← heq_v]; abel
  refine ⟨hcX_d.congr_deriv ?_, hv_d, he_d, hxBreve_d⟩
  rw [hω_eq]
  simp only [cX, tildeV, e, xBreve, r, h, gStar, pert, sub_add_cancel, neg_smul]; abel

private lemma of_composite_lyap_core {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : OutputFeedbackParams sys)
    {rMin mMin MMax cNormSq acNormSq bkNormSq δ : ℝ}
    (hrMin_pos : 0 < rMin) (hrMin : ∀ i : Fin N, rMin ≤ leftEigenvector A i)
    (hmMin : ∀ i : Fin N, mMin ≤ m i) (hMMax : ∀ i : Fin N, M i ≤ MMax)
    (hcNormSq : ∀ i (u : Fin q → ℝ), ((sys.C i)ᵀ *ᵥ u) ⬝ᵥ ((sys.C i)ᵀ *ᵥ u) ≤ cNormSq * (u ⬝ᵥ u))
    (hacNormSq_nn : 0 ≤ acNormSq)
    (hacNormSq : ∀ i (v : Fin (n i) → ℝ),
      ((sys.A i - sys.B i * P.K i) *ᵥ v) ⬝ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ v) ≤
        acNormSq * (v ⬝ᵥ v))
    (hbkNormSq_nn : 0 ≤ bkNormSq)
    (hbkNormSq : ∀ i (v : Fin (n i) → ℝ),
      ((sys.B i * P.K i) *ᵥ v) ⬝ᵥ ((sys.B i * P.K i) *ᵥ v) ≤ bkNormSq * (v ⬝ᵥ v))
    (hδ : 0 < δ)
    (hcond1 : 0 < 2 * mMin - (MMax ^ 2 + 2 * cNormSq) / δ)
    (hcond2 : 0 < P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (2 * δ))
    (hcond3 : 0 < P.γ₁ * spectralGap A (leftEigenvector A) - P.γ₂ ^ 2 / δ) :
    have := hG.nonempty_agents
    ∃ (P_c P_o : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (δ_c δ_o m_low m_up eps : ℝ),
      0 < δ_c ∧ 0 < δ_o ∧ 0 < m_low ∧ 0 < m_up ∧ 0 < eps ∧
      (∀ (cX tildeV : Fin N → Fin q → ℝ) (e xBreve : ∀ i : Fin N, Fin (n i) → ℝ),
        m_low * ((∑ i, cX i ⬝ᵥ cX i) + (∑ i, tildeV i ⬝ᵥ tildeV i) +
            (∑ i, e i ⬝ᵥ e i) + (∑ i, xBreve i ⬝ᵥ xBreve i)) ≤
          V1_lyap (leftEigenvector A) cX tildeV + δ_c * V2_lyap P_c e +
            δ_o * V2_lyap P_o xBreve ∧
        V1_lyap (leftEigenvector A) cX tildeV + δ_c * V2_lyap P_c e +
            δ_o * V2_lyap P_o xBreve ≤
          m_up * ((∑ i, cX i ⬝ᵥ cX i) + (∑ i, tildeV i ⬝ᵥ tildeV i) +
            (∑ i, e i ⬝ᵥ e i) + (∑ i, xBreve i ⬝ᵥ xBreve i))) ∧
      (∀ {cX tildeV : ℝ → Fin N → Fin q → ℝ} {e xBreve : ℝ → ∀ i : Fin N, Fin (n i) → ℝ}
        {pert : ℝ → Fin N → Fin q → ℝ},
        (∀ t ∈ Ici (0 : ℝ), ∑ i : Fin N, leftEigenvector A i • tildeV t i = 0) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ cX s i)
            (sys.C i *ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ e t i) -
              (leftEigenvector A i)⁻¹ •
                ((gradient (f i) (WithLp.toLp 2 (cX t i + (yStar f hCost).ofLp))).ofLp -
                  (gradient (f i) (yStar f hCost)).ofLp) -
              P.γ₁ • (∑ j : Fin N, A i j • (cX t i - cX t j)) - P.γ₂ • tildeV t i +
              sys.C i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i) + pert t i) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ tildeV s i)
            (P.γ₁ • ∑ j : Fin N, A i j • (cX t i - cX t j)) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ e s i)
            ((sys.A i - sys.B i * P.K i) *ᵥ e t i + (sys.B i * P.K i) *ᵥ xBreve t i)
            (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ xBreve s i)
            ((sys.A i - P.H i * sys.C i) *ᵥ xBreve t i) (Ici 0) t) →
        ∃ V' : ℝ → ℝ, ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ V1_lyap (leftEigenvector A) (cX s) (tildeV s) +
              δ_c * V2_lyap P_c (e s) + δ_o * V2_lyap P_o (xBreve s)) (V' t) (Ici 0) t ∧
          V' t ≤ -eps * ((∑ i, cX t i ⬝ᵥ cX t i) + (∑ i, tildeV t i ⬝ᵥ tildeV t i) +
              (∑ i, e t i ⬝ᵥ e t i) + (∑ i, xBreve t i ⬝ᵥ xBreve t i)) +
            (2 * ∑ i, leftEigenvector A i * (cX t i ⬝ᵥ pert t i) +
              ∑ i, leftEigenvector A i * (tildeV t i ⬝ᵥ pert t i))) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _
  let r := leftEigenvector A
  have hr_pos := leftEigenvector_pos hG
  have hr_le := leftEigenvector_le_one hG
  have hr_left := leftEigenvector_vecMul_outLaplacian hG
  choose P_c hP_c_pd hLyap_c using fun i : Fin N ↦ exists_posDef_lyapunov_neg_one (P.hurwitz_K i)
  choose P_o hP_o_pd hLyap_o using fun i : Fin N ↦ exists_posDef_lyapunov_neg_one (P.hurwitz_H i)
  have hP_c_symm : ∀ i : Fin N, (P_c i).IsSymm := fun i ↦ (hP_c_pd i).isHermitian.isSymm
  have hP_o_symm : ∀ i : Fin N, (P_o i).IsSymm := fun i ↦ (hP_o_pd i).isHermitian.isSymm
  obtain ⟨μc_min, hμc_min, μc_max, hμc_max, hV2_b⟩ := V2_lyap_bounds hP_c_pd
  obtain ⟨μo_min, hμo_min, μo_max, hμo_max, hV3_b⟩ := V2_lyap_bounds hP_o_pd
  let pcBkNormSq : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun i ↦ frobNormSq (P_c i * (sys.B i * P.K i))
  have hpcBk_nn : 0 ≤ pcBkNormSq := le_trans (frobNormSq_nonneg _)
    (Finset.le_sup' (fun i ↦ frobNormSq (P_c i * (sys.B i * P.K i)))
      (Finset.mem_univ (Classical.arbitrary _)))
  have hpcBk : ∀ i v, ((P_c i * (sys.B i * P.K i)) *ᵥ v) ⬝ᵥ
      ((P_c i * (sys.B i * P.K i)) *ᵥ v) ≤ pcBkNormSq * (v ⬝ᵥ v) := fun i v ↦
    (dotProduct_mulVec_le_frobNormSq _ v).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun j ↦ frobNormSq (P_c j * (sys.B j * P.K j))) (Finset.mem_univ i))
      (dotProduct_self_nonneg v))
  let δ_c : ℝ := 4 * δ * acNormSq + 1
  let δ_o : ℝ := 2 * δ * bkNormSq + 2 * δ_c ^ 2 * pcBkNormSq + 1
  have hδc_pos : 0 < δ_c := by dsimp only [δ_c]; positivity
  have hδo_pos : 0 < δ_o := by dsimp only [δ_o]; positivity
  let m_low : ℝ := min (rMin / 6) (min (δ_c * μc_min) (δ_o * μo_min))
  let m_up : ℝ := max (3 / 2 : ℝ) (max (δ_c * μc_max) (δ_o * μo_max))
  let c₁ : ℝ := 2 * mMin - (MMax ^ 2 + 2 * cNormSq) / δ
  let c₂ : ℝ := P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (2 * δ)
  let eps : ℝ := min c₁ (min c₂ (1 / 2))
  refine ⟨P_c, P_o, δ_c, δ_o, m_low, m_up, eps, hδc_pos, hδo_pos,
    by positivity, by positivity, lt_min hcond1 (lt_min hcond2 (by norm_num)), ?_, ?_⟩
  · intro cX tildeV e xBreve
    have h1 := V1_lyap_bounds hrMin_pos.le hrMin hr_le cX tildeV
    have h2 := hV2_b e
    have h3 := hV3_b xBreve
    have hnn1 : 0 ≤ (∑ i, cX i ⬝ᵥ cX i) + (∑ i, tildeV i ⬝ᵥ tildeV i) :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _)
    have hnn2 : 0 ≤ ∑ i, e i ⬝ᵥ e i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hnn3 : 0 ≤ ∑ i, xBreve i ⬝ᵥ xBreve i :=
      Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hm1 := min_le_left (rMin / 6) (min (δ_c * μc_min) (δ_o * μo_min))
    have hm2 := (min_le_right (rMin / 6) (min (δ_c * μc_min) (δ_o * μo_min))).trans
      (min_le_left (δ_c * μc_min) (δ_o * μo_min))
    have hm3 := (min_le_right (rMin / 6) (min (δ_c * μc_min) (δ_o * μo_min))).trans
      (min_le_right (δ_c * μc_min) (δ_o * μo_min))
    have hM1 := le_max_left (3 / 2 : ℝ) (max (δ_c * μc_max) (δ_o * μo_max))
    have hM2 := (le_max_left (δ_c * μc_max) (δ_o * μo_max)).trans (le_max_right (3 / 2 : ℝ) _)
    have hM3 := (le_max_right (δ_c * μc_max) (δ_o * μo_max)).trans (le_max_right (3 / 2 : ℝ) _)
    have hl1 := mul_le_mul_of_nonneg_right hm1 hnn1
    have hl2 := mul_le_mul_of_nonneg_right hm2 hnn2
    have hl3 := mul_le_mul_of_nonneg_right hm3 hnn3
    have hu1 := mul_le_mul_of_nonneg_right hM1 hnn1
    have hu2 := mul_le_mul_of_nonneg_right hM2 hnn2
    have hu3 := mul_le_mul_of_nonneg_right hM3 hnn3
    have h2l : (δ_c * μc_min) * (∑ i, e i ⬝ᵥ e i) ≤ δ_c * V2_lyap P_c e := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2.1 hδc_pos.le
    have h2u : δ_c * V2_lyap P_c e ≤ (δ_c * μc_max) * (∑ i, e i ⬝ᵥ e i) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2.2 hδc_pos.le
    have h3l : (δ_o * μo_min) * (∑ i, xBreve i ⬝ᵥ xBreve i) ≤ δ_o * V2_lyap P_o xBreve := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3.1 hδo_pos.le
    have h3u : δ_o * V2_lyap P_o xBreve ≤ (δ_o * μo_max) * (∑ i, xBreve i ⬝ᵥ xBreve i) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3.2 hδo_pos.le
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · intro cX tildeV e xBreve pert hv_sum hcX_d hv_d he_d hxBreve_d
    let cX' : ℝ → Fin N → Fin q → ℝ := fun t i ↦
      sys.C i *ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ e t i) - (r i)⁻¹ •
        ((gradient (f i) (WithLp.toLp 2 (cX t i + (yStar f hCost).ofLp))).ofLp -
          (gradient (f i) (yStar f hCost)).ofLp) -
      P.γ₁ • (∑ j : Fin N, A i j • (cX t i - cX t j)) - P.γ₂ • tildeV t i +
      sys.C i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i) + pert t i
    let tildeV' : ℝ → Fin N → Fin q → ℝ := fun t i ↦
      P.γ₁ • (∑ j : Fin N, A i j • (cX t i - cX t j))
    refine ⟨fun t ↦ (∑ i, r i * (cX t i ⬝ᵥ cX' t i) +
        ∑ i, r i * ((cX t i + tildeV t i) ⬝ᵥ (cX' t i + tildeV' t i))) +
        δ_c * (-(∑ i, e t i ⬝ᵥ e t i) +
          2 * ∑ i, e t i ⬝ᵥ (P_c i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i))) +
        δ_o * -(∑ i, xBreve t i ⬝ᵥ xBreve t i), fun t ht ↦ ?_⟩
    have hd1 := V1_lyap_hasDerivWithinAt (r := r) (hcX_d t ht) (hv_d t ht)
    have hd2 := V2_lyap_hasDerivWithinAt_lyap hP_c_symm hLyap_c (S := Ici 0) (t := t)
      (pert := fun i ↦ (sys.B i * P.K i) *ᵥ xBreve t i) (he_d t ht)
    have hd3 := V2_lyap_hasDerivWithinAt_lyap hP_o_symm hLyap_o (S := Ici 0) (t := t)
      (pert := fun _ ↦ 0) (fun i ↦ by simpa only [add_zero] using hxBreve_d t ht i)
    simp only [Matrix.mulVec_zero, dotProduct_zero, Finset.sum_const_zero, mul_zero, add_zero]
      at hd3
    refine ⟨(hd1.fun_add (hd2.const_mul δ_c)).fun_add (hd3.const_mul δ_o), ?_⟩
    let cBKErr : Fin N → Fin q → ℝ := fun i ↦ sys.C i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i)
    have hV1 := V1_lyap_deriv_bound hCost hG P.toStateFeedbackParams hr_pos hr_le hr_left
      hrMin hmMin hMMax hcNormSq hacNormSq hδ (cX t) (tildeV t) (e t) (hv_sum t ht)
      cBKErr (pert t)
    dsimp only [cBKErr] at hV1
    have hcBK_cX : 2 * ∑ i : Fin N, r i * (cX t i ⬝ᵥ
          (sys.C i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i))) ≤
        (cNormSq / δ) * (∑ i, cX t i ⬝ᵥ cX t i) +
          δ * bkNormSq * (∑ i, xBreve t i ⬝ᵥ xBreve t i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦
        agent_mat_dot_le (hr_pos i) (hr_le i) (hcNormSq i) (hbkNormSq i) hδ
          (cX t i) (xBreve t i)
    have hcBK_tv : ∑ i : Fin N, r i * (tildeV t i ⬝ᵥ
          (sys.C i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i))) ≤
        (cNormSq / (4 * δ)) * (∑ i, tildeV t i ⬝ᵥ tildeV t i) +
          δ * bkNormSq * (∑ i, xBreve t i ⬝ᵥ xBreve t i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h2 := agent_mat_dot_le (hr_pos i) (hr_le i) (hcNormSq i) (hbkNormSq i) (δ := 2 * δ)
        (by positivity) (tildeV t i) (xBreve t i)
      linarith [show (cNormSq / (2 * δ) * (tildeV t i ⬝ᵥ tildeV t i) + 2 * δ * bkNormSq *
          (xBreve t i ⬝ᵥ xBreve t i)) / 2 =
        (cNormSq / (4 * δ)) * (tildeV t i ⬝ᵥ tildeV t i) +
          δ * bkNormSq * (xBreve t i ⬝ᵥ xBreve t i) by ring]
    have hV2_cross : 2 * δ_c * ∑ i : Fin N, e t i ⬝ᵥ (P_c i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i)) ≤
        (1 / 2 : ℝ) * (∑ i, e t i ⬝ᵥ e t i) +
          (2 * δ_c ^ 2 * pcBkNormSq) * (∑ i, xBreve t i ⬝ᵥ xBreve t i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      let a := e t i
      let b := δ_c • ((P_c i * (sys.B i * P.K i)) *ᵥ xBreve t i)
      have hdot : 2 * δ_c * (e t i ⬝ᵥ (P_c i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i))) =
          2 * (a ⬝ᵥ b) := by
        dsimp only [a, b]; rw [dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec]; ring
      have hy := two_dotProduct_le (δ := (2 : ℝ)) zero_lt_two a b
      have hb_le : 2 * (b ⬝ᵥ b) ≤ 2 * δ_c ^ 2 * pcBkNormSq * (xBreve t i ⬝ᵥ xBreve t i) := by
        dsimp only [b]
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        calc 2 * (δ_c * (δ_c * (((P_c i * (sys.B i * P.K i)) *ᵥ xBreve t i) ⬝ᵥ
              ((P_c i * (sys.B i * P.K i)) *ᵥ xBreve t i))))
          _ ≤ 2 * (δ_c * (δ_c * (pcBkNormSq * (xBreve t i ⬝ᵥ xBreve t i)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hpcBk i (xBreve t i)) hδc_pos.le) hδc_pos.le) (by norm_num)
          _ = 2 * δ_c ^ 2 * pcBkNormSq * (xBreve t i ⬝ᵥ xBreve t i) := by ring
      rw [hdot]; linarith
    have hScX : 0 ≤ ∑ i, cX t i ⬝ᵥ cX t i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSv : 0 ≤ ∑ i, tildeV t i ⬝ᵥ tildeV t i :=
      Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSe : 0 ≤ ∑ i, e t i ⬝ᵥ e t i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSxB : 0 ≤ ∑ i, xBreve t i ⬝ᵥ xBreve t i :=
      Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hgap_le : -(P.γ₁ * spectralGap A r - P.γ₂ ^ 2 / δ) *
        (consensusOrthProj (stackProd (cX t)) ⬝ᵥ consensusOrthProj (stackProd (cX t))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcond3.le)
        (dotProduct_self_nonneg (consensusOrthProj (stackProd (cX t))))
    have heps1 : eps ≤ c₁ := min_le_left _ _
    have heps2 : eps ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
    have heps3 : eps ≤ (1 / 2 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    have hm1 := neg_le_neg (mul_le_mul_of_nonneg_right heps1 hScX)
    have hm2 := neg_le_neg (mul_le_mul_of_nonneg_right heps2 hSv)
    have hm3 := neg_le_neg (mul_le_mul_of_nonneg_right heps3 hSe)
    have hm4 := neg_le_neg (mul_le_mul_of_nonneg_right (heps3.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
      hSxB)
    have he_coeff : 2 * δ * acNormSq * (∑ i, e t i ⬝ᵥ e t i) + δ_c * -(∑ i, e t i ⬝ᵥ e t i) +
        (1 / 2 : ℝ) * (∑ i, e t i ⬝ᵥ e t i) ≤ -(1 / 2 : ℝ) * (∑ i, e t i ⬝ᵥ e t i) := by
      have hnonneg : 0 ≤ 2 * δ * acNormSq * (∑ i, e t i ⬝ᵥ e t i) :=
        mul_nonneg (mul_nonneg (by positivity) hacNormSq_nn) hSe
      dsimp only [δ_c]; linarith
    have hxB_coeff : 2 * δ * bkNormSq * (∑ i, xBreve t i ⬝ᵥ xBreve t i) +
        2 * δ_c ^ 2 * pcBkNormSq * (∑ i, xBreve t i ⬝ᵥ xBreve t i) +
        δ_o * -(∑ i, xBreve t i ⬝ᵥ xBreve t i) = -1 * (∑ i, xBreve t i ⬝ᵥ xBreve t i) := by
      dsimp only [δ_o]; ring
    have hc1_eq : (2 * mMin - (MMax ^ 2 + cNormSq) / δ) - cNormSq / δ = c₁ := by
      dsimp only [c₁]; ring
    have hc2_eq : (P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (4 * δ)) - cNormSq / (4 * δ) = c₂ := by
      dsimp only [c₂]; ring
    have hV1' : ∑ i, r i * (cX t i ⬝ᵥ cX' t i) +
          ∑ i, r i * ((cX t i + tildeV t i) ⬝ᵥ (cX' t i + tildeV' t i)) ≤
        -(2 * mMin - (MMax ^ 2 + cNormSq) / δ) * (∑ i, cX t i ⬝ᵥ cX t i) -
          (P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (4 * δ)) * (∑ i, tildeV t i ⬝ᵥ tildeV t i) -
          (P.γ₁ * spectralGap A r - P.γ₂ ^ 2 / δ) *
            (consensusOrthProj (stackProd (cX t)) ⬝ᵥ consensusOrthProj (stackProd (cX t))) +
          2 * δ * acNormSq * (∑ i, e t i ⬝ᵥ e t i) +
          (2 * ∑ i, r i * (cX t i ⬝ᵥ (sys.C i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i))) +
            ∑ i, r i * (tildeV t i ⬝ᵥ (sys.C i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i)))) +
          (2 * ∑ i, r i * (cX t i ⬝ᵥ pert t i) +
            ∑ i, r i * (tildeV t i ⬝ᵥ pert t i)) := by
      dsimp only [cX', tildeV', r]; exact hV1
    have hadd_1 :
        ∑ i, r i * (cX t i ⬝ᵥ cX' t i) +
          ∑ i, r i * ((cX t i + tildeV t i) ⬝ᵥ (cX' t i + tildeV' t i)) ≤
        -c₁ * (∑ i, cX t i ⬝ᵥ cX t i) - c₂ * (∑ i, tildeV t i ⬝ᵥ tildeV t i) +
          2 * δ * acNormSq * (∑ i, e t i ⬝ᵥ e t i) +
          2 * δ * bkNormSq * (∑ i, xBreve t i ⬝ᵥ xBreve t i) +
          (2 * ∑ i, r i * (cX t i ⬝ᵥ pert t i) +
            ∑ i, r i * (tildeV t i ⬝ᵥ pert t i)) := by
      have hcm1 : c₁ * (∑ i, cX t i ⬝ᵥ cX t i) =
          (2 * mMin - (MMax ^ 2 + cNormSq) / δ) * (∑ i, cX t i ⬝ᵥ cX t i) -
            (cNormSq / δ) * (∑ i, cX t i ⬝ᵥ cX t i) := by
        rw [← hc1_eq]; ring
      have hcm2 : c₂ * (∑ i, tildeV t i ⬝ᵥ tildeV t i) =
          (P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (4 * δ)) * (∑ i, tildeV t i ⬝ᵥ tildeV t i) -
            (cNormSq / (4 * δ)) * (∑ i, tildeV t i ⬝ᵥ tildeV t i) := by
        rw [← hc2_eq]; ring
      linarith only [hV1', hcBK_cX, hcBK_tv, hgap_le, hcm1, hcm2]
    have hadd_2 :
        δ_c * (-(∑ i, e t i ⬝ᵥ e t i) +
            2 * ∑ i, e t i ⬝ᵥ (P_c i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i))) =
          δ_c * -(∑ i, e t i ⬝ᵥ e t i) +
            2 * δ_c * ∑ i, e t i ⬝ᵥ (P_c i *ᵥ ((sys.B i * P.K i) *ᵥ xBreve t i)) := by ring
    dsimp only [r] at hadd_1
    linarith only [hadd_1, hadd_2, hV2_cross, he_coeff, hxB_coeff, hm1, hm2, hm3, hm4]

private lemma sum_four_eucNorm_sq_equiv {N : ℕ} {n : Fin N → ℕ} {q : ℕ}
    (u x : ∀ i : Fin N, Fin (n i) → ℝ) (v w : Fin N → Fin q → ℝ) :
    (eucNorm (stackVec u) + eucNorm (stackVec x) + eucNorm (stackProd v) +
        eucNorm (stackProd w)) ^ 2 ≤
      4 * ((∑ i, u i ⬝ᵥ u i) + (∑ i, x i ⬝ᵥ x i) + (∑ i, v i ⬝ᵥ v i) +
        (∑ i, w i ⬝ᵥ w i)) ∧
    (∑ i, u i ⬝ᵥ u i) + (∑ i, x i ⬝ᵥ x i) + (∑ i, v i ⬝ᵥ v i) + (∑ i, w i ⬝ᵥ w i) ≤
      (eucNorm (stackVec u) + eucNorm (stackVec x) + eucNorm (stackProd v) +
        eucNorm (stackProd w)) ^ 2 := by
  have ha := eucNorm_nonneg (stackVec u); have hb := eucNorm_nonneg (stackVec x)
  have hc := eucNorm_nonneg (stackProd v); have hd := eucNorm_nonneg (stackProd w)
  rw [← eucNorm_stackVec_sq u, ← eucNorm_stackVec_sq x,
    ← eucNorm_stackProd_sq v, ← eucNorm_stackProd_sq w]
  exact ⟨by nlinarith only [sq_nonneg (eucNorm (stackVec u) - eucNorm (stackVec x)),
      sq_nonneg (eucNorm (stackVec u) - eucNorm (stackProd v)),
      sq_nonneg (eucNorm (stackVec u) - eucNorm (stackProd w)),
      sq_nonneg (eucNorm (stackVec x) - eucNorm (stackProd v)),
      sq_nonneg (eucNorm (stackVec x) - eucNorm (stackProd w)),
      sq_nonneg (eucNorm (stackProd v) - eucNorm (stackProd w))],
    by nlinarith only [ha, hb, hc, hd]⟩

/-- **Nominal exponential stability (`arXiv.tex:806-870`)**: Under the Appendix gain conditions
(`arXiv.tex:862-869`), the nominal auxiliary system `(35)` is uniformly exponentially stable at
`(eqXBar, 0, eqRhoBar, eqVBar)` on `∑ i, r_i v_i(0) = 0`. -/
theorem nominal_outputFeedback_exp_stable {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : OutputFeedbackParams sys)
    {rMin mMin MMax cNormSq acNormSq bkNormSq psiNormSq δ : ℝ}
    (hrMin_pos : 0 < rMin) (hrMin : ∀ i : Fin N, rMin ≤ leftEigenvector A i)
    (hmMin : ∀ i : Fin N, mMin ≤ m i) (hMMax : ∀ i : Fin N, M i ≤ MMax)
    (hcNormSq_nn : 0 ≤ cNormSq)
    (hcNormSq : ∀ i (u : Fin q → ℝ), ((sys.C i)ᵀ *ᵥ u) ⬝ᵥ ((sys.C i)ᵀ *ᵥ u) ≤ cNormSq * (u ⬝ᵥ u))
    (hacNormSq_nn : 0 ≤ acNormSq)
    (hacNormSq : ∀ i (v : Fin (n i) → ℝ),
      ((sys.A i - sys.B i * P.K i) *ᵥ v) ⬝ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ v) ≤
        acNormSq * (v ⬝ᵥ v))
    (hbkNormSq_nn : 0 ≤ bkNormSq)
    (hbkNormSq : ∀ i (v : Fin (n i) → ℝ),
      ((sys.B i * P.K i) *ᵥ v) ⬝ᵥ ((sys.B i * P.K i) *ᵥ v) ≤ bkNormSq * (v ⬝ᵥ v))
    (hpsiNormSq_nn : 0 ≤ psiNormSq)
    (hpsiNormSq : ∀ i (u : Fin q → ℝ), (P.Psi i *ᵥ u) ⬝ᵥ (P.Psi i *ᵥ u) ≤ psiNormSq * (u ⬝ᵥ u))
    (hδ : 0 < δ)
    (hcond1 : 0 < 2 * mMin - (MMax ^ 2 + 2 * cNormSq) / δ)
    (hcond2 : 0 < P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (2 * δ))
    (hcond3 : 0 < P.γ₁ * spectralGap A (leftEigenvector A) - P.γ₂ ^ 2 / δ) :
    have := hG.nonempty_agents
    let r := leftEigenvector A
    let P_sf := P.toStateFeedbackParams
    ∃ K > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ {x xHat : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {ρ v : ℝ → Fin N → Fin q → ℝ},
        (∑ i : Fin N, r i • v 0 i = 0) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ x s i)
            (sys.A i *ᵥ x t i + sys.B i *ᵥ
              (-(P.K i *ᵥ xHat t i) +
                P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (fun _ j ↦ r j) i -
                (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i)) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ xHat s i)
            (sys.A i *ᵥ xHat t i +
              sys.B i *ᵥ
                (-(P.K i *ᵥ xHat t i) +
                  P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (fun _ j ↦ r j) i -
                  (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i) +
              P.H i *ᵥ (sys.C i *ᵥ x t i - sys.C i *ᵥ xHat t i)) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ ρ s i)
            (omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (fun _ j ↦ r j) i) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ v s i)
            (P.γ₁ • ∑ j : Fin N, A i j • (sys.C i *ᵥ x t i - sys.C j *ᵥ x t j)) (Ici 0) t) →
        ∀ t ≥ (0 : ℝ),
          eucNorm (stackVec fun i ↦ x t i - eqXBar f hCost P_sf i) +
            eucNorm (stackVec fun i ↦ x t i - xHat t i) +
            eucNorm (stackProd fun i ↦ ρ t i - eqRhoBar f hCost i) +
            eucNorm (stackProd fun i ↦ v t i - eqVBar f hCost P_sf r i) ≤
          K * (eucNorm (stackVec fun i ↦ x 0 i - eqXBar f hCost P_sf i) +
            eucNorm (stackVec fun i ↦ x 0 i - xHat 0 i) +
            eucNorm (stackProd fun i ↦ ρ 0 i - eqRhoBar f hCost i) +
            eucNorm (stackProd fun i ↦ v 0 i - eqVBar f hCost P_sf r i)) * Real.exp (-α * t) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _ r P_sf
  obtain ⟨P_c, P_o, δ_c, δ_o, m_low, m_up, eps, _, _, hm_low, hm_up, heps, hV_b, hV_d⟩ :=
    of_composite_lyap_core hCost hG P hrMin_pos hrMin hmMin hMMax hcNormSq hacNormSq_nn
      hacNormSq hbkNormSq_nn hbkNormSq hδ hcond1 hcond2 hcond3
  let c₁ : ℝ := max (2 + 4 * psiNormSq) (max (2 + (2 + 4 * psiNormSq) * cNormSq) 1)
  let c₂ : ℝ := max (cNormSq + 2) (max (2 * psiNormSq) 1)
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans (le_max_right _ _))
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans (le_max_right _ _))
  let m₁ : ℝ := m_low / c₁
  let m₂ : ℝ := m_up * c₂
  have hm₁ : 0 < m₁ := div_pos hm_low hc₁_pos
  have hm₂ : 0 < m₂ := mul_pos hm_up hc₂_pos
  refine ⟨Real.sqrt (4 * m₂ / m₁) + 1, by positivity, eps / (2 * m_up), by positivity,
    fun {x xHat ρ v} hv0 hx_d hxHat_d hρ_d hv_d t ht ↦ ?_⟩
  let tx : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun s i ↦ x s i - eqXBar f hCost P_sf i
  let xB : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun s i ↦ x s i - xHat s i
  let tr : ℝ → Fin N → Fin q → ℝ := fun s i ↦ ρ s i - eqRhoBar f hCost i
  let tv : ℝ → Fin N → Fin q → ℝ := fun s i ↦ v s i - eqVBar f hCost P_sf r i
  let cX : ℝ → Fin N → Fin q → ℝ := fun s i ↦ sys.C i *ᵥ tx s i
  let e : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun s i ↦ tx s i - P.Psi i *ᵥ tr s i
  let V : ℝ → ℝ := fun s ↦
    V1_lyap r (cX s) (tv s) + δ_c * V2_lyap P_c (e s) + δ_o * V2_lyap P_o (xB s)
  have hv_sum : ∀ s ∈ Ici (0 : ℝ), ∑ i : Fin N, r i • tv s i = 0 := fun s hs ↦ by
    have h1 := sum_leftEigenvector_smul_v_eq_of_init hG hv0 hv_d s hs
    have h2 := sum_smul_eqVBar f hCost P_sf (leftEigenvector_pos hG)
    dsimp only [tv, r]; simp only [smul_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]
  have hderivs := outputFeedback_error_derivs hCost hG P (z := fun _ _ j ↦ r j)
    hx_d hxHat_d hρ_d hv_d
  obtain ⟨V', hV'_d⟩ := hV_d (cX := cX) (tildeV := tv) (e := e) (xBreve := xB)
    (pert := fun _ _ ↦ 0) hv_sum (fun s hs i ↦ (hderivs s hs i).1.congr_deriv (by
      dsimp only [cX, tv, e, xB, tx, tr, r, P_sf]; rw [sub_self, zero_smul]))
    (fun s hs i ↦ (hderivs s hs i).2.1) (fun s hs i ↦ (hderivs s hs i).2.2.1)
    (fun s hs i ↦ (hderivs s hs i).2.2.2)
  have hV_le : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -(eps / m_up) * V s := fun s hs ↦ by
    have hd : V' s ≤ -eps * ((∑ i, cX s i ⬝ᵥ cX s i) + (∑ i, tv s i ⬝ᵥ tv s i) +
        (∑ i, e s i ⬝ᵥ e s i) + (∑ i, xB s i ⬝ᵥ xB s i)) := by
      simpa only [dotProduct_zero, mul_zero, Finset.sum_const_zero, add_zero] using (hV'_d s hs).2
    have hdiv : V s / m_up ≤ (∑ i, cX s i ⬝ᵥ cX s i) + (∑ i, tv s i ⬝ᵥ tv s i) +
        (∑ i, e s i ⬝ᵥ e s i) + (∑ i, xB s i ⬝ᵥ xB s i) :=
      (div_le_iff₀ hm_up).mpr ((hV_b (cX s) (tv s) (e s) (xB s)).2.trans_eq (mul_comm _ _))
    exact hd.trans ((mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr heps.le)).trans_eq (by ring))
  have hVt : V t ≤ V 0 * Real.exp (-(eps / m_up) * t) := by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (fun s hs ↦ (hV'_d s hs).1.continuousWithinAt)
      (fun s hs ↦ (hV'_d s hs).1.mono (Ici_subset_Ici.mpr hs)) hV_le ht
    rwa [sub_zero] at h
  have hcMV : ∀ i (w : Fin (n i) → ℝ), (sys.C i *ᵥ w) ⬝ᵥ (sys.C i *ᵥ w) ≤ cNormSq * (w ⬝ᵥ w) :=
    fun i w ↦ transpose_mulVec_bound_to_mulVec_bound (sys.C i) hcNormSq_nn (hcNormSq i) w
  have heqv := fun s ↦ sum_tildeX_tildeRho_equiv sys P_sf cNormSq psiNormSq hpsiNormSq_nn hcMV
    hpsiNormSq (tx s) (tr s)
  let N_of : ℝ → ℝ := fun s ↦ eucNorm (stackVec (tx s)) + eucNorm (stackVec (xB s)) +
    eucNorm (stackProd (tr s)) + eucNorm (stackProd (tv s))
  let S_of : ℝ → ℝ := fun s ↦ (∑ i, tx s i ⬝ᵥ tx s i) + (∑ i, xB s i ⬝ᵥ xB s i) +
    (∑ i, tr s i ⬝ᵥ tr s i) + (∑ i, tv s i ⬝ᵥ tv s i)
  have hbt : m₁ * S_of t ≤ V t := by
    have ht1 := (heqv t).1; dsimp only at ht1
    have hSc : 0 ≤ ∑ i, cX t i ⬝ᵥ cX t i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSe : 0 ≤ ∑ i, e t i ⬝ᵥ e t i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSv : 0 ≤ ∑ i, tv t i ⬝ᵥ tv t i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSxB : 0 ≤ ∑ i, xB t i ⬝ᵥ xB t i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hcA := mul_le_mul_of_nonneg_right
      (le_max_left (2 + 4 * psiNormSq) (max (2 + (2 + 4 * psiNormSq) * cNormSq) 1)) hSc
    have hcB := mul_le_mul_of_nonneg_right
      ((le_max_left (2 + (2 + 4 * psiNormSq) * cNormSq) 1).trans
        (le_max_right (2 + 4 * psiNormSq) _)) hSe
    have hcC := mul_le_mul_of_nonneg_right
      ((le_max_right (2 + (2 + 4 * psiNormSq) * cNormSq) 1).trans
        (le_max_right (2 + 4 * psiNormSq) _)) hSxB
    have hcD := mul_le_mul_of_nonneg_right
      ((le_max_right (2 + (2 + 4 * psiNormSq) * cNormSq) 1).trans
        (le_max_right (2 + 4 * psiNormSq) _)) hSv
    have hup : S_of t ≤ c₁ * ((∑ i, cX t i ⬝ᵥ cX t i) + (∑ i, tv t i ⬝ᵥ tv t i) +
        (∑ i, e t i ⬝ᵥ e t i) + (∑ i, xB t i ⬝ᵥ xB t i)) := by
      dsimp only [S_of, c₁] at *
      linarith only [ht1, hcA, hcB, hcC, hcD]
    rw [show m₁ = m_low / c₁ from rfl, div_mul_eq_mul_div, div_le_iff₀' hc₁_pos]
    exact (mul_le_mul_of_nonneg_left hup hm_low.le).trans
      ((mul_left_comm m_low c₁ _).trans_le
        (mul_le_mul_of_nonneg_left (hV_b (cX t) (tv t) (e t) (xB t)).1 hc₁_pos.le))
  have hb0 : V 0 ≤ m₂ * S_of 0 := by
    have h0 := (heqv 0).2; dsimp only at h0
    have hSx : 0 ≤ ∑ i, tx 0 i ⬝ᵥ tx 0 i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSr : 0 ≤ ∑ i, tr 0 i ⬝ᵥ tr 0 i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSv : 0 ≤ ∑ i, tv 0 i ⬝ᵥ tv 0 i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hSxB : 0 ≤ ∑ i, xB 0 i ⬝ᵥ xB 0 i := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_nonneg _
    have hcA := mul_le_mul_of_nonneg_right (le_max_left (cNormSq + 2) (max (2 * psiNormSq) 1)) hSx
    have hcB := mul_le_mul_of_nonneg_right
      ((le_max_left (2 * psiNormSq) 1).trans (le_max_right (cNormSq + 2) _)) hSr
    have hcC := mul_le_mul_of_nonneg_right
      ((le_max_right (2 * psiNormSq) 1).trans (le_max_right (cNormSq + 2) _)) hSxB
    have hcD := mul_le_mul_of_nonneg_right
      ((le_max_right (2 * psiNormSq) 1).trans (le_max_right (cNormSq + 2) _)) hSv
    have hlow : (∑ i, cX 0 i ⬝ᵥ cX 0 i) + (∑ i, tv 0 i ⬝ᵥ tv 0 i) +
        (∑ i, e 0 i ⬝ᵥ e 0 i) + (∑ i, xB 0 i ⬝ᵥ xB 0 i) ≤ c₂ * S_of 0 := by
      dsimp only [S_of, c₂] at *
      linarith only [h0, hcA, hcB, hcC, hcD]
    exact ((hV_b (cX 0) (tv 0) (e 0) (xB 0)).2.trans
      (mul_le_mul_of_nonneg_left hlow hm_up.le)).trans_eq (by ring)
  have hNt_le : N_of t ^ 2 ≤ 4 * S_of t := (sum_four_eucNorm_sq_equiv (tx t) (xB t) (tr t) (tv t)).1
  have hS0_le : S_of 0 ≤ N_of 0 ^ 2 := (sum_four_eucNorm_sq_equiv (tx 0) (xB 0) (tr 0) (tv 0)).2
  have hexp_nn : 0 ≤ Real.exp (-(eps / m_up) * t) := (Real.exp_pos _).le
  have hS_le : S_of t ≤ (m₂ / m₁) * S_of 0 * Real.exp (-(eps / m_up) * t) :=
    ((le_div_iff₀' hm₁).mpr
      (hbt.trans (hVt.trans (mul_le_mul_of_nonneg_right hb0 hexp_nn)))).trans_eq (by ring)
  have hC_nn : 0 ≤ 4 * m₂ / m₁ := by positivity
  have hK_le : 4 * m₂ / m₁ ≤ (Real.sqrt (4 * m₂ / m₁) + 1) ^ 2 := by
    nlinarith only [Real.sq_sqrt hC_nn, Real.sqrt_nonneg (4 * m₂ / m₁)]
  have hexp_sq : Real.exp (-(eps / m_up) * t) = (Real.exp (-(eps / (2 * m_up)) * t)) ^ 2 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; field_simp [hm_up.ne']
  have hN0_nn : 0 ≤ N_of 0 :=
    add_nonneg (add_nonneg (add_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)) (eucNorm_nonneg _))
      (eucNorm_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  calc N_of t ^ 2 ≤ 4 * S_of t := hNt_le
    _ ≤ (4 * m₂ / m₁) * S_of 0 * Real.exp (-(eps / m_up) * t) :=
        (mul_le_mul_of_nonneg_left hS_le (by norm_num)).trans_eq (by ring)
    _ ≤ (4 * m₂ / m₁) * N_of 0 ^ 2 * (Real.exp (-(eps / (2 * m_up)) * t)) ^ 2 := by
        rw [← hexp_sq]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hS0_le hC_nn) hexp_nn
    _ ≤ ((Real.sqrt (4 * m₂ / m₁) + 1) * N_of 0 * Real.exp (-(eps / (2 * m_up)) * t)) ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le (sq_nonneg _))
          (sq_nonneg _)).trans_eq (by ring)

private noncomputable def ofField {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) (P : OutputFeedbackParams sys)
    (z : Fin N → Fin N → ℝ)
    (ζ : (∀ i : Fin N, Fin (n i) → ℝ) × (∀ i : Fin N, Fin (n i) → ℝ) ×
      (Fin N → Fin q → ℝ) × (Fin N → Fin q → ℝ)) :
    (∀ i : Fin N, Fin (n i) → ℝ) × (∀ i : Fin N, Fin (n i) → ℝ) ×
      (Fin N → Fin q → ℝ) × (Fin N → Fin q → ℝ) :=
  (fun i ↦ sys.A i *ᵥ ζ.1 i + sys.B i *ᵥ (-(P.K i *ᵥ ζ.2.1 i) +
      P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ ζ.1 ζ.2.2.2 z i -
      (P.Phi i - P.K i * P.Psi i) *ᵥ ζ.2.2.1 i),
   fun i ↦ sys.A i *ᵥ ζ.2.1 i + sys.B i *ᵥ (-(P.K i *ᵥ ζ.2.1 i) +
      P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ ζ.1 ζ.2.2.2 z i -
      (P.Phi i - P.K i * P.Psi i) *ᵥ ζ.2.2.1 i) +
      P.H i *ᵥ (sys.C i *ᵥ ζ.1 i - sys.C i *ᵥ ζ.2.1 i),
   fun i ↦ omegaTerm sys A f P.γ₁ P.γ₂ ζ.1 ζ.2.2.2 z i,
   fun i ↦ P.γ₁ • ∑ j : Fin N, A i j • (sys.C i *ᵥ ζ.1 i - sys.C j *ᵥ ζ.1 j))

private lemma ofFlow_lip {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (P : OutputFeedbackParams sys) {zMin : ℝ} (hzMin : 0 < zMin)
    (zEff : ℝ → Fin N → Fin N → ℝ) (hzEff_ge : ∀ τ i, zMin ≤ zEff τ i i) :
    ∃ K_lip : ℝ, ∀ τ ζ₁ ζ₂,
      ‖ofField sys A f P (zEff τ) ζ₁ - ofField sys A f P (zEff τ) ζ₂‖ ≤ K_lip * ‖ζ₁ - ζ₂‖ := by
  let opN : ∀ {a b}, Matrix (Fin a) (Fin b) ℝ → ℝ := fun M ↦ ‖M.mulVecLin.toContinuousLinearMap‖
  let K_v : Fin N → ℝ := fun i ↦
    |P.γ₁| * ∑ j : Fin N, |A i j| * (opN (sys.C i) + opN (sys.C j))
  let K_ω : Fin N → ℝ := fun i ↦ zMin⁻¹ * (M i * (q : ℝ) * opN (sys.C i)) + K_v i + |P.γ₂|
  let K_u : Fin N → ℝ := fun i ↦
    opN (P.K i) + opN (P.Ups i) * K_ω i + opN (P.Phi i - P.K i * P.Psi i)
  let K_x : Fin N → ℝ := fun i ↦ opN (sys.A i) + opN (sys.B i) * K_u i
  let K_xH : Fin N → ℝ := fun i ↦ opN (sys.A i) + opN (sys.B i) * K_u i +
    2 * opN (P.H i) * opN (sys.C i)
  let K_lip : ℝ := max (∑ i, K_x i) (max (∑ i, K_xH i) (max (∑ i, K_ω i) (∑ i, K_v i)))
  have hKv_nn : ∀ i, 0 ≤ K_v i := fun i ↦ by dsimp only [K_v, opN]; positivity
  have hKω_nn : ∀ i, 0 ≤ K_ω i := fun i ↦ by
    have := hKv_nn i; have := (hCost.M_pos i).le; dsimp only [K_ω, opN]; positivity
  have hKu_nn : ∀ i, 0 ≤ K_u i := fun i ↦ by have := hKω_nn i; dsimp only [K_u, opN]; positivity
  have hKx_nn : ∀ i, 0 ≤ K_x i := fun i ↦ by have := hKu_nn i; dsimp only [K_x, opN]; positivity
  have hKxH_nn : ∀ i, 0 ≤ K_xH i := fun i ↦ by
    have := hKx_nn i; dsimp only [K_xH, opN]; positivity
  have hK_nn : 0 ≤ K_lip := le_trans (Finset.sum_nonneg fun i _ ↦ hKx_nn i) (le_max_left _ _)
  refine ⟨K_lip, fun τ ζ₁ ζ₂ ↦ ?_⟩
  have hζ1 : ‖ζ₁.1 - ζ₂.1‖ ≤ ‖ζ₁ - ζ₂‖ := norm_fst_le (ζ₁ - ζ₂)
  have hζxH : ‖ζ₁.2.1 - ζ₂.2.1‖ ≤ ‖ζ₁ - ζ₂‖ := (norm_fst_le _).trans (norm_snd_le (ζ₁ - ζ₂))
  have hζρ : ‖ζ₁.2.2.1 - ζ₂.2.2.1‖ ≤ ‖ζ₁ - ζ₂‖ :=
    (norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le (ζ₁ - ζ₂)))
  have hζv : ‖ζ₁.2.2.2 - ζ₂.2.2.2‖ ≤ ‖ζ₁ - ζ₂‖ :=
    (norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le (ζ₁ - ζ₂)))
  have hlap_bd : ∀ i, ‖(ofField sys A f P (zEff τ) ζ₁).2.2.2 i -
      (ofField sys A f P (zEff τ) ζ₂).2.2.2 i‖ ≤ K_v i * ‖ζ₁ - ζ₂‖ := fun i ↦
    (laplacian_diff_bound sys A P.γ₁ ζ₁.1 ζ₂.1 i).trans (mul_le_mul_of_nonneg_left hζ1 (hKv_nn i))
  have hω_lip : ∀ i, ‖(ofField sys A f P (zEff τ) ζ₁).2.2.1 i -
      (ofField sys A f P (zEff τ) ζ₂).2.2.1 i‖ ≤ K_ω i * ‖ζ₁ - ζ₂‖ := fun i ↦ by
    have hz_abs : |(zEff τ i i)⁻¹| ≤ zMin⁻¹ := by
      have hpos := hzMin.trans_le (hzEff_ge τ i)
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact (inv_le_inv₀ hpos hzMin).mpr (hzEff_ge τ i)
    have hCx : ‖sys.C i *ᵥ ζ₁.1 i - sys.C i *ᵥ ζ₂.1 i‖ ≤ opN (sys.C i) * ‖ζ₁ - ζ₂‖ :=
      (mulVec_sub_norm_le _ _ _).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ζ₁.1 - ζ₂.1) i).trans hζ1) (norm_nonneg _))
    have hg_bd : ‖-((zEff τ i i)⁻¹ • ((gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ ζ₁.1 i))).ofLp -
        (gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ ζ₂.1 i))).ofLp))‖ ≤
        zMin⁻¹ * (M i * (q : ℝ) * opN (sys.C i)) * ‖ζ₁ - ζ₂‖ := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hz_abs ((grad_ofLp_lip hCost i _ _).trans (mul_le_mul_of_nonneg_left hCx
        (mul_nonneg (hCost.M_pos i).le (Nat.cast_nonneg q)))) (norm_nonneg _)
        (inv_nonneg.mpr hzMin.le)).trans_eq (by ring)
    have hv_bd : ‖P.γ₂ • ζ₁.2.2.2 i - P.γ₂ • ζ₂.2.2.2 i‖ ≤ |P.γ₂| * ‖ζ₁ - ζ₂‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ζ₁.2.2.2 - ζ₂.2.2.2) i).trans hζv)
        (abs_nonneg _)
    have hsub : (ofField sys A f P (zEff τ) ζ₁).2.2.1 i -
        (ofField sys A f P (zEff τ) ζ₂).2.2.1 i =
        -((zEff τ i i)⁻¹ • ((gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ ζ₁.1 i))).ofLp -
          (gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ ζ₂.1 i))).ofLp)) -
        ((ofField sys A f P (zEff τ) ζ₁).2.2.2 i - (ofField sys A f P (zEff τ) ζ₂).2.2.2 i) -
        (P.γ₂ • ζ₁.2.2.2 i - P.γ₂ • ζ₂.2.2.2 i) := by
      dsimp only [ofField]; simp only [omegaTerm_def, smul_sub]; abel
    rw [hsub]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add hg_bd (hlap_bd i))) hv_bd)).trans_eq (by dsimp only [K_ω]; ring)
  have hu_lip : ∀ i,
      ‖(-(P.K i *ᵥ ζ₁.2.1 i) + P.Ups i *ᵥ (ofField sys A f P (zEff τ) ζ₁).2.2.1 i -
          (P.Phi i - P.K i * P.Psi i) *ᵥ ζ₁.2.2.1 i) -
        (-(P.K i *ᵥ ζ₂.2.1 i) + P.Ups i *ᵥ (ofField sys A f P (zEff τ) ζ₂).2.2.1 i -
          (P.Phi i - P.K i * P.Psi i) *ᵥ ζ₂.2.2.1 i)‖ ≤ K_u i * ‖ζ₁ - ζ₂‖ := fun i ↦ by
    have hK_b := (mulVec_sub_norm_le (P.K i) (ζ₁.2.1 i) (ζ₂.2.1 i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ζ₁.2.1 - ζ₂.2.1) i).trans hζxH) (norm_nonneg _))
    have hU_b := (mulVec_sub_norm_le (P.Ups i) _ _).trans
      (mul_le_mul_of_nonneg_left (hω_lip i) (norm_nonneg _))
    have hP_b := (mulVec_sub_norm_le (P.Phi i - P.K i * P.Psi i) (ζ₁.2.2.1 i) (ζ₂.2.2.1 i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ζ₁.2.2.1 - ζ₂.2.2.1) i).trans hζρ)
        (norm_nonneg _))
    have hsplit :
        (-(P.K i *ᵥ ζ₁.2.1 i) + P.Ups i *ᵥ (ofField sys A f P (zEff τ) ζ₁).2.2.1 i -
          (P.Phi i - P.K i * P.Psi i) *ᵥ ζ₁.2.2.1 i) -
        (-(P.K i *ᵥ ζ₂.2.1 i) + P.Ups i *ᵥ (ofField sys A f P (zEff τ) ζ₂).2.2.1 i -
          (P.Phi i - P.K i * P.Psi i) *ᵥ ζ₂.2.2.1 i) =
        -(P.K i *ᵥ ζ₁.2.1 i - P.K i *ᵥ ζ₂.2.1 i) +
          (P.Ups i *ᵥ (ofField sys A f P (zEff τ) ζ₁).2.2.1 i -
            P.Ups i *ᵥ (ofField sys A f P (zEff τ) ζ₂).2.2.1 i) -
          ((P.Phi i - P.K i * P.Psi i) *ᵥ ζ₁.2.2.1 i -
            (P.Phi i - P.K i * P.Psi i) *ᵥ ζ₂.2.2.1 i) := by abel
    rw [hsplit]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_neg _).trans_le hK_b) hU_b)) hP_b)).trans_eq (by dsimp only [K_u]; ring)
  have hx_lip : ‖(ofField sys A f P (zEff τ) ζ₁).1 - (ofField sys A f P (zEff τ) ζ₂).1‖ ≤
      K_lip * ‖ζ₁ - ζ₂‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))).mpr fun i ↦ ?_
    have hA_b := (mulVec_sub_norm_le (sys.A i) (ζ₁.1 i) (ζ₂.1 i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ζ₁.1 - ζ₂.1) i).trans hζ1) (norm_nonneg _))
    have hB_b := (mulVec_sub_norm_le (sys.B i) _ _).trans
      (mul_le_mul_of_nonneg_left (hu_lip i) (norm_nonneg _))
    have hKxi : K_x i ≤ K_lip :=
      (Finset.single_le_sum (fun j _ ↦ hKx_nn j) (Finset.mem_univ i)).trans (le_max_left _ _)
    rw [Pi.sub_apply]; dsimp only [ofField]; rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hA_b hB_b).trans
      ((le_of_eq (by dsimp only [K_x, opN]; ring)).trans
        (mul_le_mul_of_nonneg_right hKxi (norm_nonneg _))))
  have hxH_lip : ‖(ofField sys A f P (zEff τ) ζ₁).2.1 - (ofField sys A f P (zEff τ) ζ₂).2.1‖ ≤
      K_lip * ‖ζ₁ - ζ₂‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))).mpr fun i ↦ ?_
    have hA_b := (mulVec_sub_norm_le (sys.A i) (ζ₁.2.1 i) (ζ₂.2.1 i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ζ₁.2.1 - ζ₂.2.1) i).trans hζxH) (norm_nonneg _))
    have hB_b := (mulVec_sub_norm_le (sys.B i) _ _).trans
      (mul_le_mul_of_nonneg_left (hu_lip i) (norm_nonneg _))
    have hCx1 := (mulVec_sub_norm_le (sys.C i) (ζ₁.1 i) (ζ₂.1 i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ζ₁.1 - ζ₂.1) i).trans hζ1) (norm_nonneg _))
    have hCx2 := (mulVec_sub_norm_le (sys.C i) (ζ₁.2.1 i) (ζ₂.2.1 i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (ζ₁.2.1 - ζ₂.2.1) i).trans hζxH) (norm_nonneg _))
    have hH_b : ‖P.H i *ᵥ (sys.C i *ᵥ ζ₁.1 i - sys.C i *ᵥ ζ₁.2.1 i) -
        P.H i *ᵥ (sys.C i *ᵥ ζ₂.1 i - sys.C i *ᵥ ζ₂.2.1 i)‖ ≤
        (2 * opN (P.H i) * opN (sys.C i)) * ‖ζ₁ - ζ₂‖ := by
      have hdiff : (sys.C i *ᵥ ζ₁.1 i - sys.C i *ᵥ ζ₁.2.1 i) -
          (sys.C i *ᵥ ζ₂.1 i - sys.C i *ᵥ ζ₂.2.1 i) =
          (sys.C i *ᵥ ζ₁.1 i - sys.C i *ᵥ ζ₂.1 i) - (sys.C i *ᵥ ζ₁.2.1 i - sys.C i *ᵥ ζ₂.2.1 i) :=
        by abel
      refine (mulVec_sub_norm_le (P.H i) _ _).trans ?_
      rw [hdiff]
      exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hCx1 hCx2))
        (norm_nonneg _)).trans_eq (by dsimp only [opN]; ring)
    have hKxHi : K_xH i ≤ K_lip :=
      (Finset.single_le_sum (fun j _ ↦ hKxH_nn j) (Finset.mem_univ i)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    rw [Pi.sub_apply]; dsimp only [ofField]
    have hsplit : (sys.A i *ᵥ ζ₁.2.1 i + sys.B i *ᵥ (-(P.K i *ᵥ ζ₁.2.1 i) +
          P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ ζ₁.1 ζ₁.2.2.2 (zEff τ) i -
          (P.Phi i - P.K i * P.Psi i) *ᵥ ζ₁.2.2.1 i) +
          P.H i *ᵥ (sys.C i *ᵥ ζ₁.1 i - sys.C i *ᵥ ζ₁.2.1 i)) -
        (sys.A i *ᵥ ζ₂.2.1 i + sys.B i *ᵥ (-(P.K i *ᵥ ζ₂.2.1 i) +
          P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ ζ₂.1 ζ₂.2.2.2 (zEff τ) i -
          (P.Phi i - P.K i * P.Psi i) *ᵥ ζ₂.2.2.1 i) +
          P.H i *ᵥ (sys.C i *ᵥ ζ₂.1 i - sys.C i *ᵥ ζ₂.2.1 i)) =
        (sys.A i *ᵥ ζ₁.2.1 i - sys.A i *ᵥ ζ₂.2.1 i) +
          (sys.B i *ᵥ (-(P.K i *ᵥ ζ₁.2.1 i) + P.Ups i *ᵥ
              (ofField sys A f P (zEff τ) ζ₁).2.2.1 i -
            (P.Phi i - P.K i * P.Psi i) *ᵥ ζ₁.2.2.1 i) -
           sys.B i *ᵥ (-(P.K i *ᵥ ζ₂.2.1 i) + P.Ups i *ᵥ
              (ofField sys A f P (zEff τ) ζ₂).2.2.1 i -
            (P.Phi i - P.K i * P.Psi i) *ᵥ ζ₂.2.2.1 i)) +
          (P.H i *ᵥ (sys.C i *ᵥ ζ₁.1 i - sys.C i *ᵥ ζ₁.2.1 i) -
           P.H i *ᵥ (sys.C i *ᵥ ζ₂.1 i - sys.C i *ᵥ ζ₂.2.1 i)) := by
      dsimp only [ofField]; abel
    rw [hsplit]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA_b hB_b))
      hH_b)).trans ((le_of_eq (by dsimp only [K_xH, opN]; ring)).trans
        (mul_le_mul_of_nonneg_right hKxHi (norm_nonneg _)))
  have hρ_lip : ‖(ofField sys A f P (zEff τ) ζ₁).2.2.1 -
      (ofField sys A f P (zEff τ) ζ₂).2.2.1‖ ≤ K_lip * ‖ζ₁ - ζ₂‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))).mpr fun i ↦
      (hω_lip i).trans (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ ↦ hKω_nn j)
        (Finset.mem_univ i)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))) (norm_nonneg _))
  have hv_lip : ‖(ofField sys A f P (zEff τ) ζ₁).2.2.2 -
      (ofField sys A f P (zEff τ) ζ₂).2.2.2‖ ≤ K_lip * ‖ζ₁ - ζ₂‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))).mpr fun i ↦
      (hlap_bd i).trans (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ ↦ hKv_nn j)
        (Finset.mem_univ i)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))) (norm_nonneg _))
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le hx_lip (max_le hxH_lip (max_le hρ_lip hv_lip))

/-- Global existence of solutions on `[0, ∞)` to the observer-based output-feedback closed-loop
system `(2)+(29)` from arbitrary initial `(x₀, x̂₀, ρ₀)` with `v_i(0) = 0` and `z_i(0) = e_i`. -/
theorem exists_outputFeedbackSol {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : OutputFeedbackParams sys)
    (x₀ xHat₀ : ∀ i : Fin N, Fin (n i) → ℝ) (ρ₀ : Fin N → Fin q → ℝ) :
    ∃ (x xHat : ℝ → ∀ i : Fin N, Fin (n i) → ℝ) (ρ v : ℝ → Fin N → Fin q → ℝ)
      (z : ℝ → Fin N → Fin N → ℝ),
      IsOutputFeedbackSol sys A f P x xHat ρ v z ∧
        x 0 = x₀ ∧ xHat 0 = xHat₀ ∧ ρ 0 = ρ₀ := by
  let E := (∀ i : Fin N, Fin (n i) → ℝ) × (∀ i : Fin N, Fin (n i) → ℝ) ×
    (Fin N → Fin q → ℝ) × (Fin N → Fin q → ℝ)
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
  let F : ℝ → E → E := fun τ ζ ↦ ofField sys A f P (zEff τ) ζ
  have hω_cont : ∀ i, Continuous fun p : ℝ × E ↦ (F p.1 p.2).2.2.1 i := fun i ↦ by
    have hx_c : ∀ j, Continuous fun p : ℝ × E ↦ p.2.1 j := fun j ↦
      (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    have hv_c : Continuous fun p : ℝ × E ↦ p.2.2.2.2 i :=
      (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))
    have hc_c : ∀ j, Continuous fun p : ℝ × E ↦ sys.C j *ᵥ p.2.1 j := fun j ↦
      continuous_const.matrix_mulVec (hx_c j)
    dsimp only [F, ofField]; simp_rw [omegaTerm_def]
    exact ((((hzEff_inv_cont i).comp continuous_fst).smul
      ((hgrad_cont i).comp (hc_c i))).neg.sub ((continuous_finsetSum Finset.univ fun j _ ↦
        ((hc_c i).sub (hc_c j)).const_smul (A i j)).const_smul P.γ₁)).sub (hv_c.const_smul P.γ₂)
  have hF_cont : Continuous (Function.uncurry F) := by
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (Continuous.prodMk
      (continuous_pi fun i ↦ ?_) (Continuous.prodMk (continuous_pi hω_cont)
      (continuous_pi fun i ↦ ?_)))
    · have hx_c : Continuous fun p : ℝ × E ↦ p.2.1 i :=
        (continuous_apply i).comp (continuous_fst.comp continuous_snd)
      have hxH_c : Continuous fun p : ℝ × E ↦ p.2.2.1 i :=
        (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have hρ_c : Continuous fun p : ℝ × E ↦ p.2.2.2.1 i :=
        (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp continuous_snd)))
      exact (continuous_const.matrix_mulVec hx_c).add (continuous_const.matrix_mulVec
        (((continuous_const.matrix_mulVec hxH_c).neg.add
          (continuous_const.matrix_mulVec (hω_cont i))).sub (continuous_const.matrix_mulVec hρ_c)))
    · have hx_c : Continuous fun p : ℝ × E ↦ p.2.1 i :=
        (continuous_apply i).comp (continuous_fst.comp continuous_snd)
      have hxH_c : Continuous fun p : ℝ × E ↦ p.2.2.1 i :=
        (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have hρ_c : Continuous fun p : ℝ × E ↦ p.2.2.2.1 i :=
        (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp continuous_snd)))
      have hC_diff : Continuous fun p : ℝ × E ↦
          sys.C i *ᵥ p.2.1 i - sys.C i *ᵥ p.2.2.1 i :=
        (continuous_const.matrix_mulVec hx_c).sub (continuous_const.matrix_mulVec hxH_c)
      exact ((continuous_const.matrix_mulVec hxH_c).add (continuous_const.matrix_mulVec
        (((continuous_const.matrix_mulVec hxH_c).neg.add
          (continuous_const.matrix_mulVec (hω_cont i))).sub
          (continuous_const.matrix_mulVec hρ_c)))).add
        (continuous_const.matrix_mulVec hC_diff)
    · have hx_c : ∀ j, Continuous fun p : ℝ × E ↦ p.2.1 j := fun j ↦
        (continuous_apply j).comp (continuous_fst.comp continuous_snd)
      exact (continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_const.matrix_mulVec (hx_c i)).sub
          (continuous_const.matrix_mulVec (hx_c j))).const_smul (A i j)).const_smul P.γ₁
  obtain ⟨K_lip, hF_lip⟩ := ofFlow_lip hCost P hzMin zEff hzEff_ge
  let γ := ODE.nonautFlowGlobal F 0 (x₀, xHat₀, ρ₀, 0)
  let x : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun t ↦ (γ t).1
  let xHat : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun t ↦ (γ t).2.1
  let ρ : ℝ → Fin N → Fin q → ℝ := fun t ↦ (γ t).2.2.1
  let v : ℝ → Fin N → Fin q → ℝ := fun t ↦ (γ t).2.2.2
  let z : ℝ → Fin N → Fin N → ℝ := fun t i j ↦ NormedSpace.exp (t • (-A.outLaplacian)) i j
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (F t (γ t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 (x₀, xHat₀, ρ₀, 0)
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_d t).continuousAt
  have hz_eff_eq : ∀ t ≥ (0 : ℝ), zEff t = z t := fun t ht ↦ by
    ext i j; simp only [zEff, z, max_eq_left ht]
  refine ⟨x, xHat, ρ, v, z, ?_, by simp [x, γ], by simp [xHat, γ], by simp [ρ, γ]⟩
  refine ⟨?_, ?_,
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hγ_cont))).continuousOn,
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hγ_cont))).continuousOn,
    ?_, fun i ↦ by simp [v, γ], fun i j ↦ by simp [z, Matrix.one_apply],
    fun t ht i ↦ exp_neg_outLaplacian_diag_pos hG ht i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun t ↦ stackVec (x t)) = fun t ⟨i, j⟩ ↦ x t i j from
      funext fun t ↦ funext fun ⟨i, j⟩ ↦ stackVec_apply (x t) i j]
    exact (continuous_pi fun ⟨i, j⟩ ↦ ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst.comp hγ_cont)))).continuousOn
  · rw [show (fun t ↦ stackVec (xHat t)) = fun t ⟨i, j⟩ ↦ xHat t i j from
      funext fun t ↦ funext fun ⟨i, j⟩ ↦ stackVec_apply (xHat t) i j]
    exact (continuous_pi fun ⟨i, j⟩ ↦ ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp hγ_cont))))).continuousOn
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
  · intro t ht i
    have hd := (hasDerivAt_pi.mp
      (hasFDerivAt_fst.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t
        (hasFDerivAt_snd.comp_hasDerivAt t (hγ_d t)))) i).hasDerivWithinAt (s := Ici 0)
    rw [← hz_eff_eq t ht]
    convert hd using 1 <;> rfl
  · intro t _ i
    have hd := (hasDerivAt_pi.mp
      (hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t
        (hasFDerivAt_snd.comp_hasDerivAt t (hγ_d t)))) i).hasDerivWithinAt (s := Ici 0)
    convert hd using 1 <;> rfl
  · intro t _ i
    have hd := hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul_left (-A.outLaplacian) t) i
    exact (hd.congr_deriv (neg_outLaplacian_mul_apply A (z t) i)).hasDerivWithinAt

/-- Exponential convergence of all outputs `y_i(t)` to `y*` and observer errors
`x_i(t) - x̂_i(t)` to `0` under any gains satisfying the Appendix conditions
(`arXiv.tex:862-869`). -/
theorem outputFeedback_exp_converges_of_gains {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (P : OutputFeedbackParams sys)
    {rMin mMin MMax cNormSq acNormSq bkNormSq δ : ℝ}
    (hrMin_pos : 0 < rMin) (hrMin : ∀ i : Fin N, rMin ≤ leftEigenvector A i)
    (hmMin : ∀ i : Fin N, mMin ≤ m i) (hMMax : ∀ i : Fin N, M i ≤ MMax)
    (hcNormSq : ∀ i (u : Fin q → ℝ), ((sys.C i)ᵀ *ᵥ u) ⬝ᵥ ((sys.C i)ᵀ *ᵥ u) ≤ cNormSq * (u ⬝ᵥ u))
    (hacNormSq_nn : 0 ≤ acNormSq)
    (hacNormSq : ∀ i (v : Fin (n i) → ℝ),
      ((sys.A i - sys.B i * P.K i) *ᵥ v) ⬝ᵥ ((sys.A i - sys.B i * P.K i) *ᵥ v) ≤
        acNormSq * (v ⬝ᵥ v))
    (hbkNormSq_nn : 0 ≤ bkNormSq)
    (hbkNormSq : ∀ i (v : Fin (n i) → ℝ),
      ((sys.B i * P.K i) *ᵥ v) ⬝ᵥ ((sys.B i * P.K i) *ᵥ v) ≤ bkNormSq * (v ⬝ᵥ v))
    (hδ : 0 < δ)
    (hcond1 : 0 < 2 * mMin - (MMax ^ 2 + 2 * cNormSq) / δ)
    (hcond2 : 0 < P.γ₂ * rMin - 5 * δ / 4 - cNormSq / (2 * δ))
    (hcond3 : 0 < P.γ₁ * spectralGap A (leftEigenvector A) - P.γ₂ ^ 2 / δ) :
    have := hG.nonempty_agents
    ∃ α > (0 : ℝ), ∀ {x xHat : ℝ → ∀ i : Fin N, Fin (n i) → ℝ}
      {ρ v : ℝ → Fin N → Fin q → ℝ} {z : ℝ → Fin N → Fin N → ℝ},
      IsOutputFeedbackSol sys A f P x xHat ρ v z →
      ∃ K > (0 : ℝ), ∀ t ≥ (0 : ℝ),
        eucNorm (agentOutput sys (x t) - replicateOut N (yStar f hCost).ofLp) +
          eucNorm (stackVec fun i ↦ x t i - xHat t i) ≤ K * Real.exp (-α * t) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _
  let r := leftEigenvector A
  let P_sf := P.toStateFeedbackParams
  obtain ⟨C_Z, hCZ, α_Z, hαZ, hz_exp⟩ := inv_exp_neg_outLaplacian_diag_sub_inv_r_exp_converges hG
  obtain ⟨P_c, P_o, δ_c, δ_o, m_low, m_up, eps, _, _, hm_low, hm_up, heps, hV_b, hV_d⟩ :=
    of_composite_lyap_core hCost hG P hrMin_pos hrMin hmMin hMMax hcNormSq hacNormSq_nn
      hacNormSq hbkNormSq_nn hbkNormSq hδ hcond1 hcond2 hcond3
  let lam := min (eps / (4 * m_up)) α_Z
  refine ⟨lam / 2, half_pos (lt_min (by positivity) hαZ), fun {x xHat ρ v z} hsol ↦ ?_⟩
  let tx : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun s i ↦ x s i - eqXBar f hCost P_sf i
  let xB : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun s i ↦ x s i - xHat s i
  let tr : ℝ → Fin N → Fin q → ℝ := fun s i ↦ ρ s i - eqRhoBar f hCost i
  let tv : ℝ → Fin N → Fin q → ℝ := fun s i ↦ v s i - eqVBar f hCost P_sf r i
  let cX : ℝ → Fin N → Fin q → ℝ := fun s i ↦ sys.C i *ᵥ tx s i
  let e : ℝ → ∀ i : Fin N, Fin (n i) → ℝ := fun s i ↦ tx s i - P.Psi i *ᵥ tr s i
  let S : ℝ → ℝ := fun s ↦ (∑ i, cX s i ⬝ᵥ cX s i) + (∑ i, tv s i ⬝ᵥ tv s i) +
    (∑ i, e s i ⬝ᵥ e s i) + (∑ i, xB s i ⬝ᵥ xB s i)
  let V : ℝ → ℝ := fun s ↦
    V1_lyap r (cX s) (tv s) + δ_c * V2_lyap P_c (e s) + δ_o * V2_lyap P_o (xB s)
  have hz_eq : ∀ t ≥ (0 : ℝ), ∀ i j : Fin N,
      z t i j = NormedSpace.exp (t • (-A.outLaplacian)) i j :=
    z_sol_eq_exp_neg_outLaplacian hsol.z_cont hsol.z_init hsol.z_deriv
  have hz_bound : ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
      |(r i)⁻¹ - (z t i i)⁻¹| ≤ C_Z * Real.exp (-α_Z * t) := fun t ht i ↦ by
    rw [abs_sub_comm, hz_eq t ht i i]; exact hz_exp t ht i
  have hv_sum : ∀ s ∈ Ici (0 : ℝ), ∑ i : Fin N, r i • tv s i = 0 := fun s hs ↦ by
    have h1 := sum_leftEigenvector_smul_v_eq_zero hG hsol.v_init hsol.v_deriv s hs
    have h2 := sum_smul_eqVBar f hCost P_sf (leftEigenvector_pos hG)
    dsimp only [tv, r]; simp only [smul_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]
  have hderivs := outputFeedback_error_derivs hCost hG P
    hsol.x_deriv hsol.xHat_deriv hsol.rho_deriv hsol.v_deriv
  let pert : ℝ → Fin N → Fin q → ℝ := fun s i ↦
    ((r i)⁻¹ - (z s i i)⁻¹) •
      (((gradient (f i) (WithLp.toLp 2 (cX s i + (yStar f hCost).ofLp))).ofLp -
        (gradient (f i) (yStar f hCost)).ofLp) + (gradient (f i) (yStar f hCost)).ofLp)
  obtain ⟨V', hV'_d⟩ := hV_d (cX := cX) (tildeV := tv) (e := e) (xBreve := xB) (pert := pert)
    hv_sum (fun s hs i ↦ (hderivs s hs i).1) (fun s hs i ↦ (hderivs s hs i).2.1)
    (fun s hs i ↦ (hderivs s hs i).2.2.1) (fun s hs i ↦ (hderivs s hs i).2.2.2)
  have hV_cont : ContinuousOn V (Ici 0) := fun s hs ↦ (hV'_d s hs).1.continuousWithinAt
  have hS_ge : ∀ t ∈ Ici (0 : ℝ),
      (∑ i, cX t i ⬝ᵥ cX t i) + (∑ i, tv t i ⬝ᵥ tv t i) ≤ S t := fun t _ ↦ by
    have hSe := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
      dotProduct_self_nonneg (e t i)
    have hSxB := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
      dotProduct_self_nonneg (xB t i)
    dsimp only [S]; linarith
  obtain ⟨K_V, hKV, hV_dec⟩ := pert_iss_exp_decay hCost hG hMMax hCZ hαZ hm_low hm_up heps
    hz_bound hV_cont (fun t _ ↦ hV_b (cX t) (tv t) (e t) (xB t)) hS_ge
    (fun t ht ↦ (hV'_d t ht).1) (fun t ht ↦ (hV'_d t ht).2)
  let K : ℝ := Real.sqrt (2 * K_V / m_low) + 1
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  have hsum_bd : (∑ i, cX t i ⬝ᵥ cX t i) + (∑ i, xB t i ⬝ᵥ xB t i) ≤ S t := by
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
      dotProduct_self_nonneg (tv t i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
      dotProduct_self_nonneg (e t i)
    dsimp only [S]; linarith
  have hsq_sum : (eucNorm (agentOutput sys (x t) - replicateOut N (yStar f hCost).ofLp) +
      eucNorm (stackVec (xB t))) ^ 2 ≤ (2 * K_V / m_low) * Real.exp (-lam * t) := by
    have h1 : (eucNorm (agentOutput sys (x t) - replicateOut N (yStar f hCost).ofLp) +
        eucNorm (stackVec (xB t))) ^ 2 ≤ 2 * (eucNorm (agentOutput sys (x t) -
          replicateOut N (yStar f hCost).ofLp) ^ 2 + eucNorm (stackVec (xB t)) ^ 2) := by
      nlinarith [sq_nonneg (eucNorm (agentOutput sys (x t) - replicateOut N (yStar f hCost).ofLp) -
        eucNorm (stackVec (xB t)))]
    rw [agentOutput_sub_replicateOut_sq hCost P_sf (x t), eucNorm_stackVec_sq (xB t)] at h1
    calc (eucNorm (agentOutput sys (x t) - replicateOut N (yStar f hCost).ofLp) +
          eucNorm (stackVec (xB t))) ^ 2
      _ ≤ 2 * ((∑ i, cX t i ⬝ᵥ cX t i) + (∑ i, xB t i ⬝ᵥ xB t i)) := h1
      _ ≤ 2 * S t := mul_le_mul_of_nonneg_left hsum_bd (by norm_num)
      _ ≤ 2 * (V t / m_low) := mul_le_mul_of_nonneg_left
          ((le_div_iff₀' hm_low).mpr (hV_b (cX t) (tv t) (e t) (xB t)).1) (by norm_num)
      _ ≤ 2 * ((K_V * Real.exp (-lam * t)) / m_low) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hV_dec t ht) hm_low.le) (by norm_num)
      _ = (2 * K_V / m_low) * Real.exp (-lam * t) := by ring
  have hK_sq : 2 * K_V / m_low ≤ K ^ 2 := by
    have hnn : 0 ≤ 2 * K_V / m_low := by positivity
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (2 * K_V / m_low)]
  have hexp_sq : Real.exp (-lam * t) = (Real.exp (-(lam / 2) * t)) ^ 2 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hexp_sq] at hsq_sum
  exact hsq_sum.trans ((mul_le_mul_of_nonneg_right hK_sq (sq_nonneg _)).trans_eq (by ring))

/-- **Theorem 2 (``, parameterized version)**: Given arbitrary regulator triplets
and Hurwitz feedback/observer gains `(K_i, H_i)`, there exist positive gains `γ₁, γ₂ > 0`
satisfying the Appendix conditions (`arXiv.tex:862-869`) such that every output-feedback
trajectory of `(2)+(29)` from any initial `(x₀, x̂₀, ρ₀)` achieves exponential optimal output
consensus `Y(t) → 1_N ⊗ y*` and observer error convergence `x(t) - x̂(t) → 0` at a uniform rate
`α > 0`. -/
theorem theorem2_output_feedback_of_params {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A)
    (Ups Phi : ∀ i : Fin N, Matrix (Fin (p i)) (Fin q) ℝ)
    (Psi : ∀ i : Fin N, Matrix (Fin (n i)) (Fin q) ℝ)
    (K_fb : ∀ i : Fin N, Matrix (Fin (p i)) (Fin (n i)) ℝ)
    (H_ob : ∀ i : Fin N, Matrix (Fin (n i)) (Fin q) ℝ)
    (hTrip : IsRegulatorTriplet sys Ups Phi Psi)
    (hK_hurwitz : ∀ i : Fin N, (sys.A i - sys.B i * K_fb i).IsHurwitzStable)
    (hH_hurwitz : ∀ i : Fin N, (sys.A i - H_ob i * sys.C i).IsHurwitzStable) :
    have := hG.nonempty_agents
    ∃ (γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂),
      let P : OutputFeedbackParams sys :=
        ⟨⟨Ups, Phi, Psi, K_fb, γ₁, γ₂, hTrip, hK_hurwitz, hγ₁, hγ₂⟩, H_ob, hH_hurwitz⟩
      ∃ α > (0 : ℝ), ∀ (x₀ xHat₀ : ∀ i : Fin N, Fin (n i) → ℝ) (ρ₀ : Fin N → Fin q → ℝ),
        ∃ (x xHat : ℝ → ∀ i : Fin N, Fin (n i) → ℝ) (ρ v : ℝ → Fin N → Fin q → ℝ)
          (z : ℝ → Fin N → Fin N → ℝ),
          IsOutputFeedbackSol sys A f P x xHat ρ v z ∧
            x 0 = x₀ ∧ xHat 0 = xHat₀ ∧ ρ 0 = ρ₀ ∧
          (∀ {x' xHat' : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {ρ' v' : ℝ → Fin N → Fin q → ℝ}
            {z' : ℝ → Fin N → Fin N → ℝ},
            IsOutputFeedbackSol sys A f P x' xHat' ρ' v' z' →
            ∃ K > (0 : ℝ), ∀ t ≥ (0 : ℝ),
              eucNorm (agentOutput sys (x' t) - replicateOut N (yStar f hCost).ofLp) +
                eucNorm (stackVec fun i ↦ x' t i - xHat' t i) ≤ K * Real.exp (-α * t)) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _
  let r := leftEigenvector A
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  let mMin : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  let MMax : ℝ := Finset.univ.sup' Finset.univ_nonempty M
  let cNormSq : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ frobNormSq (sys.C i)
  let acNormSq : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun i ↦ frobNormSq (sys.A i - sys.B i * K_fb i)
  let bkNormSq : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun i ↦ frobNormSq (sys.B i * K_fb i)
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
  have hbkNormSq_nn : 0 ≤ bkNormSq := le_trans (frobNormSq_nonneg _)
    (Finset.le_sup' (fun i ↦ frobNormSq (sys.B i * K_fb i))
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
  have hbkNormSq : ∀ i v,
      ((sys.B i * K_fb i) *ᵥ v) ⬝ᵥ ((sys.B i * K_fb i) *ᵥ v) ≤ bkNormSq * (v ⬝ᵥ v) := fun i v ↦
    (dotProduct_mulVec_le_frobNormSq (sys.B i * K_fb i) v).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun j ↦ frobNormSq (sys.B j * K_fb j)) (Finset.mem_univ i))
      (dotProduct_self_nonneg v))
  have hlam2 : 0 < spectralGap A r :=
    spectralGap_pos hG (leftEigenvector_pos hG) (leftEigenvector_vecMul_outLaplacian hG)
  let δ : ℝ := (MMax ^ 2 + 2 * cNormSq) / (2 * mMin) + 1
  have hδ : 0 < δ := by positivity
  let γ₂ : ℝ := (5 * δ ^ 2 + 2 * cNormSq) / (4 * δ * rMin) + 1
  have hγ₂ : 0 < γ₂ := by positivity
  let γ₁ : ℝ := γ₂ ^ 2 / (spectralGap A r * δ) + 1
  have hγ₁ : 0 < γ₁ := by positivity
  have hcond1 : 0 < 2 * mMin - (MMax ^ 2 + 2 * cNormSq) / δ := by
    have hlt : (MMax ^ 2 + 2 * cNormSq) / (2 * mMin) < δ := by dsimp only [δ]; linarith
    have hm_gt : MMax ^ 2 + 2 * cNormSq < 2 * mMin * δ :=
      (div_lt_iff₀' (by positivity : 0 < 2 * mMin)).mp hlt
    have hdiv_lt : (MMax ^ 2 + 2 * cNormSq) / δ < 2 * mMin :=
      (div_lt_iff₀ hδ).mpr (by linarith)
    linarith
  have hcond2 : 0 < γ₂ * rMin - 5 * δ / 4 - cNormSq / (2 * δ) := by
    have hlt : (5 * δ ^ 2 + 2 * cNormSq) / (4 * δ * rMin) < γ₂ := by dsimp only [γ₂]; linarith
    have h1 : 5 * δ ^ 2 + 2 * cNormSq < γ₂ * (4 * δ * rMin) :=
      (div_lt_iff₀ (by positivity : 0 < 4 * δ * rMin)).mp hlt
    have h2 : 5 * δ / 4 + cNormSq / (2 * δ) = (5 * δ ^ 2 + 2 * cNormSq) / (4 * δ) := by
      field_simp [hδ.ne']; ring
    rw [sub_sub, h2, sub_pos, div_lt_iff₀ (by positivity : 0 < 4 * δ)]
    nlinarith
  have hcond3 : 0 < γ₁ * spectralGap A r - γ₂ ^ 2 / δ := by
    have hlt : γ₂ ^ 2 / (spectralGap A r * δ) < γ₁ := by dsimp only [γ₁]; linarith
    have h1 : γ₂ ^ 2 < γ₁ * (spectralGap A r * δ) :=
      (div_lt_iff₀ (mul_pos hlam2 hδ)).mp hlt
    rw [sub_pos, div_lt_iff₀ hδ]
    linarith
  let P : OutputFeedbackParams sys :=
    ⟨⟨Ups, Phi, Psi, K_fb, γ₁, γ₂, hTrip, hK_hurwitz, hγ₁, hγ₂⟩, H_ob, hH_hurwitz⟩
  obtain ⟨α, hα, hconv⟩ := outputFeedback_exp_converges_of_gains hCost hG P hrMin_pos hrMin hmMin
    hMMax hcNormSq hacNormSq_nn hacNormSq hbkNormSq_nn hbkNormSq hδ hcond1 hcond2 hcond3
  refine ⟨γ₁, γ₂, hγ₁, hγ₂, α, hα, fun x₀ xHat₀ ρ₀ ↦ ?_⟩
  obtain ⟨x, xHat, ρ, v, z, hsol, hx0, hxH0, hρ0⟩ := exists_outputFeedbackSol hCost hG P x₀ xHat₀ ρ₀
  exact ⟨x, xHat, ρ, v, z, hsol, hx0, hxH0, hρ0, fun hsol' ↦ hconv hsol'⟩

/-- **Theorem 2 (``, `arXiv.tex:537-543`, Appendix `755-872`)**: Suppose
Assumptions 1–3 (`AssumpCost`, `AssumpGraph`, `AssumpRegulator`) hold and each `(A_i, C_i)` is
detectable. Then there exist admissible output-feedback controller parameters `P` (`γ₁, γ₂ > 0`)
such that for every initial condition `(x₀, x̂₀, ρ₀)` there exists a closed-loop solution on
`[0, ∞)` and every closed-loop trajectory converges exponentially so that `Y(t) → 1_N ⊗ y*` and
`x(t) - x̂(t) → 0` at a uniform rate `α > 0`. -/
theorem theorem2_output_feedback {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A) (hReg : AssumpRegulator sys)
    (hDet : ∀ i : Fin N, Matrix.IsContinuousDetectable (sys.A i) (sys.C i)) :
    have := hG.nonempty_agents
    ∃ P : OutputFeedbackParams sys, ∃ α > (0 : ℝ),
      ∀ (x₀ xHat₀ : ∀ i : Fin N, Fin (n i) → ℝ) (ρ₀ : Fin N → Fin q → ℝ),
        ∃ (x xHat : ℝ → ∀ i : Fin N, Fin (n i) → ℝ) (ρ v : ℝ → Fin N → Fin q → ℝ)
          (z : ℝ → Fin N → Fin N → ℝ),
          IsOutputFeedbackSol sys A f P x xHat ρ v z ∧
            x 0 = x₀ ∧ xHat 0 = xHat₀ ∧ ρ 0 = ρ₀ ∧
          (∀ {x' xHat' : ℝ → ∀ i : Fin N, Fin (n i) → ℝ} {ρ' v' : ℝ → Fin N → Fin q → ℝ}
            {z' : ℝ → Fin N → Fin N → ℝ},
            IsOutputFeedbackSol sys A f P x' xHat' ρ' v' z' →
            ∃ K > (0 : ℝ), ∀ t ≥ (0 : ℝ),
              eucNorm (agentOutput sys (x' t) - replicateOut N (yStar f hCost).ofLp) +
                eucNorm (stackVec fun i ↦ x' t i - xHat' t i) ≤ K * Real.exp (-α * t)) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  intro _
  obtain ⟨Ups, Phi, Psi, hTrip⟩ := lemma5_regulator_triplets hReg
  have hK : ∀ i : Fin N, ∃ K_i : Matrix (Fin (p i)) (Fin (n i)) ℝ,
      (sys.A i - sys.B i * K_i).IsHurwitzStable := fun i ↦ by
    obtain ⟨K₀, hK₀⟩ := Matrix.isContinuousStabilizable_iff.mp (hReg.stabilizable i)
    refine ⟨-K₀, ?_⟩
    simpa only [Matrix.mul_neg, sub_neg_eq_add] using hK₀
  have hH : ∀ i : Fin N, ∃ H_i : Matrix (Fin (n i)) (Fin q) ℝ,
      (sys.A i - H_i * sys.C i).IsHurwitzStable := fun i ↦ by
    obtain ⟨H₀, hH₀⟩ := Matrix.isContinuousDetectable_iff.mp (hDet i)
    refine ⟨-H₀, ?_⟩
    simpa only [Matrix.neg_mul, sub_neg_eq_add] using hH₀
  choose K_fb hK_hurwitz using hK
  choose H_ob hH_hurwitz using hH
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, α, hα, hres⟩ :=
    theorem2_output_feedback_of_params hCost hG Ups Phi Psi K_fb H_ob hTrip
      hK_hurwitz hH_hurwitz
  exact ⟨⟨⟨Ups, Phi, Psi, K_fb, γ₁, γ₂, hTrip, hK_hurwitz, hγ₁, hγ₂⟩, H_ob, hH_hurwitz⟩,
    α, hα, hres⟩

end OutputFeedbackAnalysis

end Papers.arxiv_2111_08471
