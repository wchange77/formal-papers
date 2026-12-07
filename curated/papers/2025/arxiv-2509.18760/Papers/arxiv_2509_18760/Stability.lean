module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine P. Leeman, Johannes Köhler,
   Melanie N. Zeilinger, "Guaranteed Robust Nonlinear MPC via Disturbance Feedback",
   arXiv:2509.18760, https://arxiv.org/abs/2509.18760. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InputStability
public import Papers.arxiv_2509_18760.RecursiveFeasibility

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Optimal Value Function, Minimizer Existence, and Value Bounds

Optimal value function and optimal candidate characterization, existence of global RMPC minimizers
via right-diagonal tube contraction and finite-dimensional Weierstrass compactness, and quadratic
lower and global upper value-function sandwich bounds in Lean with standard Lean axioms for
*Guaranteed Robust Nonlinear MPC via Disturbance Feedback* (`arXiv:2509.18760v1`).

## Main declarations

- `Papers.arxiv_2509_18760.closedLoopRollout_const_eq_discreteDisturbanceTraj`,
  `Papers.arxiv_2509_18760.optimalValue`, `Papers.arxiv_2509_18760.IsOptimalRMPCCandidate`,
  `Papers.arxiv_2509_18760.optimalValue_le_cost`, `Papers.arxiv_2509_18760.optimalValue_nonneg`,
  `Papers.arxiv_2509_18760.isOptimalRMPCCandidate_iff_le`: rollout bridge, optimal RMPC value
  function, and minimality characterization.
- `Papers.arxiv_2509_18760.IsAdmissibleConstraintSet.exists_norm_bound`,
  `Papers.arxiv_2509_18760.matrix_entry_le_of_sum_ball`,
  `Papers.arxiv_2509_18760.exists_isOptimalRMPCCandidate`,
  `Papers.arxiv_2509_18760.exists_isOptimalRMPCCandidate_lagrangeOverbound_const`: polytopic norm
  and disturbance-entry bounds, and existence of global RMPC minimizers on the feasible region.
- `Papers.arxiv_2509_18760.optimalValue_ge_stateQuadForm`,
  `Papers.arxiv_2509_18760.exists_pos_mul_norm_sq_le_optimalValue`,
  `Papers.arxiv_2509_18760.terminalRolloutCandidate`,
  `Papers.arxiv_2509_18760.terminalPolytope_subset_feasibleRegion`,
  `Papers.arxiv_2509_18760.optimalValue_le_terminalCost_on_terminalPolytope`,
  `Papers.arxiv_2509_18760.exists_optimalValue_bddAbove_on_feasibleRegion`,
  `Papers.arxiv_2509_18760.exists_global_quad_upper_bound_optimalValue`: quadratic coercivity,
  local terminal upper bound, and global quadratic upper bound on the feasible region.

## Source correspondence

- §IV-B Stability (`\label{sec:stab}`, `root.tex` lines 389–426): `optimalValue`,
  `IsOptimalRMPCCandidate`, `exists_isOptimalRMPCCandidate`, `optimalValue_ge_stateQuadForm`,
  `optimalValue_le_terminalCost_on_terminalPolytope`,
  `exists_global_quad_upper_bound_optimalValue`. One-step dissipation and closed-loop regional
  ISS results continue in `Papers.arxiv_2509_18760.ClosedLoopISS`.

## Formalization Notes

- None in this module; see `Papers/arxiv_2509_18760/ClosedLoopISS.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace Papers.arxiv_2509_18760

/-! ## §IV-B Optimal Value Function and Optimal RMPC Candidates -/

section OptimalValue

/-- Under a time-invariant state-feedback policy $\kappa$, `closedLoopRollout` coincides with the
autonomous uncertain trajectory `Dynamics.discreteDisturbanceTraj` of
$(x, w') \mapsto f(x, \kappa(x)) + E(x, \kappa(x)) w'$. -/
@[simp]
theorem closedLoopRollout_const_eq_discreteDisturbanceTraj {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (κ : (Fin nx → ℝ) → (Fin nu → ℝ))
    (w : ℕ → Fin nx → ℝ) :
    closedLoopRollout f E x₀ (fun _ ↦ κ) w =
      Dynamics.discreteDisturbanceTraj (fun x w' ↦ nonlinearStep f E x (κ x) w') x₀ w := by
  funext t
  induction t with
  | zero => simp [closedLoopRollout_zero]
  | succ t ih => simp [closedLoopRollout_succ, ih]

/-- Optimal finite-horizon RMPC value function $V_T^\star(x)$ defined as the infimum of
`RMPCCandidate.cost Q R P T` over all nominal-anchored RMPC-feasible candidates at $x$. -/
noncomputable def optimalValue {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ) (x : Fin nx → ℝ) : ℝ :=
  sInf ((RMPCCandidate.cost Q R P T) ''
    {cand | IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand})

theorem optimalValue_def {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ) (x : Fin nx → ℝ) :
    optimalValue f σ c b cf bf Q R P T x =
      sInf ((RMPCCandidate.cost Q R P T) ''
        {cand | IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand}) :=
  rfl

/-- Predicate stating that `cand` is a nominal-anchored RMPC-feasible global minimizer attaining
`optimalValue` at state $x$. -/
def IsOptimalRMPCCandidate {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ)
    (x : Fin nx → ℝ) (cand : RMPCCandidate nx nu) : Prop :=
  IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand ∧
    cand.cost Q R P T = optimalValue f σ c b cf bf Q R P T x

theorem isOptimalRMPCCandidate_def {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ)
    (x : Fin nx → ℝ) (cand : RMPCCandidate nx nu) :
    IsOptimalRMPCCandidate f σ c b cf bf Q R P T x cand ↔
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand ∧
        cand.cost Q R P T = optimalValue f σ c b cf bf Q R P T x :=
  Iff.rfl

theorem IsOptimalRMPCCandidate.feasible {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ}
    {x : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsOptimalRMPCCandidate f σ c b cf bf Q R P T x cand) :
    IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand :=
  h.1

theorem IsOptimalRMPCCandidate.cost_eq {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ}
    {x : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsOptimalRMPCCandidate f σ c b cf bf Q R P T x cand) :
    cand.cost Q R P T = optimalValue f σ c b cf bf Q R P T x :=
  h.2

private lemma bddBelow_feasibleCostImage {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (T : ℕ) (x : Fin nx → ℝ) :
    BddBelow ((RMPCCandidate.cost Q R P T) ''
      {cand | IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨cand, _, rfl⟩
  rw [RMPCCandidate.cost_def]
  exact rmpcCost_nonneg hQ hR hP T cand.z cand.v cand.ψx cand.ψu

/-- Under positive-semidefinite cost weights $Q, R, P$, `optimalValue` is bounded above by the cost
of any nominal-anchored RMPC-feasible candidate at $x$. -/
theorem optimalValue_le_cost {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ}
    {x : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand) :
    optimalValue f σ c b cf bf Q R P T x ≤ cand.cost Q R P T := by
  rw [optimalValue_def]
  exact csInf_le (bddBelow_feasibleCostImage hQ hR hP T x) ⟨cand, hfeas, rfl⟩

/-- Under positive-semidefinite cost weights $Q, R, P$, `optimalValue` is everywhere nonnegative. -/
theorem optimalValue_nonneg {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (T : ℕ) (x : Fin nx → ℝ) :
    0 ≤ optimalValue f σ c b cf bf Q R P T x := by
  rw [optimalValue_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨cand, _, rfl⟩
  rw [RMPCCandidate.cost_def]
  exact rmpcCost_nonneg hQ hR hP T cand.z cand.v cand.ψx cand.ψu

/-- Any feasible RMPC candidate whose cost is at most that of every feasible candidate at $x$
attains `optimalValue` (without sign assumptions on $Q, R, P$). -/
theorem isOptimalRMPCCandidate_of_le {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ}
    {x : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand)
    (hle : ∀ cand', IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand' →
      cand.cost Q R P T ≤ cand'.cost Q R P T) :
    IsOptimalRMPCCandidate f σ c b cf bf Q R P T x cand := by
  rw [isOptimalRMPCCandidate_def, optimalValue_def]
  have hBdd : BddBelow ((RMPCCandidate.cost Q R P T) ''
      {cand' | IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand'}) :=
    ⟨cand.cost Q R P T, by rintro _ ⟨cand', hcand', rfl⟩; exact hle cand' hcand'⟩
  refine ⟨hfeas, le_antisymm ?_ (csInf_le hBdd ⟨cand, hfeas, rfl⟩)⟩
  exact le_csInf ⟨cand.cost Q R P T, cand, hfeas, rfl⟩
    (by rintro _ ⟨cand', hcand', rfl⟩; exact hle cand' hcand')

/-- Variational characterization of `IsOptimalRMPCCandidate` under positive-semidefinite cost
weights $Q, R, P$. -/
theorem isOptimalRMPCCandidate_iff_le {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (x : Fin nx → ℝ) (cand : RMPCCandidate nx nu) :
    IsOptimalRMPCCandidate f σ c b cf bf Q R P T x cand ↔
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand ∧
        ∀ cand', IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand' →
          cand.cost Q R P T ≤ cand'.cost Q R P T :=
  ⟨fun h ↦ ⟨h.feasible, fun _ h' ↦ h.cost_eq ▸ optimalValue_le_cost hQ hR hP h'⟩,
    fun ⟨hfeas, hle⟩ ↦ isOptimalRMPCCandidate_of_le hfeas hle⟩

end OptimalValue

/-! ## Existence of Global RMPC Minimizers via Right-Diagonal Contraction and Compactness -/

section MinimizerExistence

private noncomputable def contractDiag {nx : ℕ} (s' s : Fin nx → ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.diagonal fun i ↦ if s i = 0 then 0 else s' i / s i

private lemma contractDiag_entry_abs_le_one {nx : ℕ} {s' s : Fin nx → ℝ}
    (hs' : 0 ≤ s') (hle : s' ≤ s) (col : Fin nx) :
    |if s col = 0 then (0 : ℝ) else s' col / s col| ≤ 1 := by
  split_ifs with hs0
  · simp
  · have hs_pos : 0 < s col := lt_of_le_of_ne ((hs' col).trans (hle col)) (Ne.symm hs0)
    rw [abs_div, abs_of_nonneg (hs' col), abs_of_pos hs_pos, div_le_one hs_pos]
    exact hle col

private lemma diagonal_mul_contractDiag {nx : ℕ} {s' s : Fin nx → ℝ}
    (hs' : 0 ≤ s') (hle : s' ≤ s) :
    Matrix.diagonal s * contractDiag s' s = Matrix.diagonal s' := by
  ext i j
  simp only [contractDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with hij hs0
  · subst hij; have hsi : s' i ≤ 0 := hs0 ▸ hle i
    simpa [hs0] using (le_antisymm hsi (hs' i)).symm
  · subst hij; exact mul_div_cancel₀ (s' i) hs0
  · rfl

private noncomputable def contractStep {nx nu : ℕ}
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (j₀ : ℕ) (cand : RMPCCandidate nx nu) : RMPCCandidate nx nu :=
  let τ' := concatTubeInfNorm (cand.Φx j₀) (cand.Φu j₀) (cand.ψx j₀) (cand.ψu j₀) j₀
  let D := contractDiag (σ (cand.z j₀) (cand.v j₀) τ') (σ (cand.z j₀) (cand.v j₀) (cand.τ j₀))
  { z := cand.z
    v := cand.v
    ψx := cand.ψx
    ψu := cand.ψu
    Φx := fun k j ↦ if j = j₀ ∧ j₀ < k then cand.Φx k j₀ * D else cand.Φx k j
    Φu := fun k j ↦ if j = j₀ ∧ j₀ < k then cand.Φu k j₀ * D else cand.Φu k j
    τ := fun k ↦ if k = j₀ then τ' else cand.τ k }

private lemma contractStep_preserves {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ} {x : Fin nx → ℝ}
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hmono : ∀ z v, (z, v) ∈ constraintPolytope c b → MonotoneOn (σ z v) (Set.Ici 0))
    {j₀ : ℕ} (hj₀ : j₀ < T) {cand : RMPCCandidate nx nu}
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand)
    (htight : ∀ k < j₀,
      concatTubeInfNorm (cand.Φx k) (cand.Φu k) (cand.ψx k) (cand.ψu k) k = cand.τ k) :
    let c' := contractStep σ j₀ cand
    IsAnchoredNominalRMPCFeasible f σ c b cf bf T x c' ∧
      c'.cost Q R P T = cand.cost Q R P T ∧
      ∀ k < j₀ + 1,
        concatTubeInfNorm (c'.Φx k) (c'.Φu k) (c'.ψx k) (c'.ψu k) k = c'.τ k := by
  intro c'
  have hlit := hfeas.toLiteral
  let τ' := concatTubeInfNorm (cand.Φx j₀) (cand.Φu j₀) (cand.ψx j₀) (cand.ψu j₀) j₀
  have hτ'_nn : 0 ≤ τ' := concatTubeInfNorm_nonneg _ _ _ _ _
  have hτ'_le : τ' ≤ cand.τ j₀ := hlit.concatTubeInfNorm_le_tau hj₀
  have hzv : (cand.z j₀, cand.v j₀) ∈ constraintPolytope c b := hfeas.nominal_mem hj₀
  have hs'_nn : 0 ≤ σ (cand.z j₀) (cand.v j₀) τ' := hσ.sigma_nonneg hzv hτ'_nn
  have hs_le : σ (cand.z j₀) (cand.v j₀) τ' ≤ σ (cand.z j₀) (cand.v j₀) (cand.τ j₀) :=
    hmono (cand.z j₀) (cand.v j₀) hzv hτ'_nn (hτ'_nn.trans hτ'_le) hτ'_le
  let D := contractDiag (σ (cand.z j₀) (cand.v j₀) τ') (σ (cand.z j₀) (cand.v j₀) (cand.τ j₀))
  have hd_mem : ∀ w ∈ unitInfBall nx, D *ᵥ w ∈ unitInfBall nx := by
    intro w hw; rw [mem_unitInfBall_iff] at hw ⊢; intro col
    dsimp only [D, contractDiag]; rw [mulVec_diagonal, abs_mul]
    have h1 := contractDiag_entry_abs_le_one hs'_nn hs_le col
    calc
      |if σ (cand.z j₀) (cand.v j₀) (cand.τ j₀) col = 0 then 0
        else σ (cand.z j₀) (cand.v j₀) τ' col /
          σ (cand.z j₀) (cand.v j₀) (cand.τ j₀) col| * |w col|
        ≤ 1 * 1 := mul_le_mul h1 (hw col) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  let liftD : ℕ → (ℕ → Fin nx → ℝ) → ℕ → Fin nx → ℝ :=
    fun k d j ↦ if j = j₀ ∧ j₀ < k then D *ᵥ d j₀ else d j
  have hlift_mem : ∀ {k : ℕ} {d : ℕ → Fin nx → ℝ}, (∀ j < k, d j ∈ unitInfBall nx) →
      ∀ j < k, liftD k d j ∈ unitInfBall nx := fun {k} {d} hd j hj ↦ by
    dsimp only [liftD]; split_ifs with h
    · exact hd_mem (d j₀) (hd j₀ h.2)
    · exact hd j hj
  have hsum_x : ∀ (k : ℕ) (d : ℕ → Fin nx → ℝ),
      (∑ j ∈ Finset.range k, c'.Φx k j *ᵥ d j) =
        ∑ j ∈ Finset.range k, cand.Φx k j *ᵥ liftD k d j := fun k d ↦
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [c', contractStep, liftD]; split_ifs with h
      · rw [h.1, mulVec_mulVec]
      · rfl
  have hsum_u : ∀ (k : ℕ) (d : ℕ → Fin nx → ℝ),
      (∑ j ∈ Finset.range k, c'.Φu k j *ᵥ d j) =
        ∑ j ∈ Finset.range k, cand.Φu k j *ᵥ liftD k d j := fun k d ↦
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [c', contractStep, liftD]; split_ifs with h
      · rw [h.1, mulVec_mulVec]
      · rfl
  have hconcat_eq_of_le : ∀ {k : ℕ}, k ≤ j₀ →
      concatTubeInfNorm (c'.Φx k) (c'.Φu k) (c'.ψx k) (c'.ψu k) k =
        concatTubeInfNorm (cand.Φx k) (cand.Φu k) (cand.ψx k) (cand.ψu k) k := by
    intro k hk; rw [concatTubeInfNorm_def, concatTubeInfNorm_def]
    congr 1; refine Finset.sup_congr rfl fun r _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : ¬(j = j₀ ∧ j₀ < k) := by have := Finset.mem_range.mp hj; omega
    dsimp only [c', contractStep]; simp only [hjk, ↓reduceIte]
  have hconcat_le : ∀ k : ℕ,
      concatTubeInfNorm (c'.Φx k) (c'.Φu k) (c'.ψx k) (c'.ψu k) k ≤
        concatTubeInfNorm (cand.Φx k) (cand.Φu k) (cand.ψx k) (cand.ψu k) k := by
    intro k
    rw [concatTubeInfNorm_le_iff _ _ _ _ k (concatTubeInfNorm_nonneg _ _ _ _ _)]
    intro d hd
    change ‖(cand.ψx k + ∑ j ∈ Finset.range k, c'.Φx k j *ᵥ d j,
        cand.ψu k + ∑ j ∈ Finset.range k, c'.Φu k j *ᵥ d j)‖ ≤ _
    rw [hsum_x k d, hsum_u k d]
    exact norm_tubeDeviation_le_concatTubeInfNorm (cand.Φx k) (cand.Φu k)
      (cand.ψx k) (cand.ψu k) k (hlift_mem hd)
  refine ⟨⟨?_, fun k hk ↦ hfeas.nominal_mem hk⟩, rfl, ?_⟩
  · rw [isLiteralRMPCFeasible_def]
    refine ⟨hlit.nominalTrajectory, hlit.ψx_zero, hlit.z_terminal, ?_, ?_,
      fun k hk ↦ hlit.ψx_step hk, ?_, ?_, ?_⟩
    · intro j hj; dsimp only [c', contractStep]
      by_cases hjj : j = j₀
      · subst hjj; simp only [true_and, Nat.lt_succ_self, ↓reduceIte]
        rw [hlit.Φx_diag hj]; exact diagonal_mul_contractDiag hs'_nn hs_le
      · simp only [hjj, false_and, ↓reduceIte]; exact hlit.Φx_diag hj
    · intro j hj k hjk hk; dsimp only [c', contractStep]
      by_cases hjj : j = j₀
      · subst hjj; simp only [true_and, hjk, Nat.lt_succ_of_lt hjk, ↓reduceIte]
        rw [hlit.Φx_step hj hjk hk, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      · simp only [hjj, false_and, ↓reduceIte]; exact hlit.Φx_step hj hjk hk
    · intro k hk; rw [← forall_mem_constraintPolytope_iff_tightened]; intro p hp
      rw [mem_jointTube_iff] at hp; rcases hp with ⟨d, hd, hp1, hp2⟩
      refine hlit.jointTube_subset_constraintPolytope hk p ?_
      rw [mem_jointTube_iff]
      exact ⟨liftD k d, hlift_mem hd, hp1.trans (by rw [hsum_x k d]; rfl),
        hp2.trans (by rw [hsum_u k d]; rfl)⟩
    · rw [← forall_mem_terminalPolytope_iff_tightened]; intro y hy
      rw [mem_stateTube_iff] at hy; rcases hy with ⟨d, hd, rfl⟩
      refine hlit.stateTube_terminal_subset _ ?_
      rw [mem_stateTube_iff]
      refine ⟨liftD T d, hlift_mem hd, ?_⟩
      change 0 + cand.ψx T + ∑ j ∈ Finset.range T, c'.Φx T j *ᵥ d j = _
      rw [hsum_x T d]
    · intro k hk; by_cases hkj : k = j₀
      · subst hkj; have hEq := hconcat_eq_of_le le_rfl
        dsimp only [c', contractStep] at hEq ⊢; simp only [↓reduceIte]; exact hEq.le
      · have hle := (hconcat_le k).trans (hlit.concatTubeInfNorm_le_tau hk)
        dsimp only [c', contractStep] at hle ⊢; simp only [hkj, ↓reduceIte]; exact hle
  · intro k hk; by_cases hkj : k = j₀
    · subst hkj; have hEq := hconcat_eq_of_le le_rfl
      dsimp only [c', contractStep] at hEq ⊢; simpa only [↓reduceIte] using hEq
    · have hklt : k < j₀ := by omega
      have hEq := (hconcat_eq_of_le hklt.le).trans (htight k hklt)
      dsimp only [c', contractStep] at hEq ⊢; simpa only [hkj, ↓reduceIte] using hEq

private lemma exists_tight_tau_candidate {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ} {x : Fin nx → ℝ}
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hmono : ∀ z v, (z, v) ∈ constraintPolytope c b → MonotoneOn (σ z v) (Set.Ici 0))
    {cand : RMPCCandidate nx nu}
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand) :
    ∃ cand' : RMPCCandidate nx nu,
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand' ∧
      cand'.cost Q R P T = cand.cost Q R P T ∧
      ∀ k < T,
        concatTubeInfNorm (cand'.Φx k) (cand'.Φu k) (cand'.ψx k) (cand'.ψu k) k = cand'.τ k := by
  have hind : ∀ m ≤ T, ∃ cand' : RMPCCandidate nx nu,
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand' ∧
      cand'.cost Q R P T = cand.cost Q R P T ∧
      ∀ k < m,
        concatTubeInfNorm (cand'.Φx k) (cand'.Φu k) (cand'.ψx k) (cand'.ψu k) k = cand'.τ k := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨cand, hfeas, rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨cm, hcm_feas, hcm_cost, hcm_tight⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨hf, hc, ht⟩ :=
        contractStep_preserves (Q := Q) (R := R) (P := P) hσ hmono hm hcm_feas hcm_tight
      exact ⟨contractStep σ m cm, hf, hc.trans hcm_cost, ht⟩
  exact hind T le_rfl

private abbrev FiniteParams (nx nu T : ℕ) : Type :=
  (Fin (T + 1) → Fin nx → ℝ) × (Fin T → Fin nu → ℝ) ×
  (Fin (T + 1) → Fin nx → ℝ) × (Fin T → Fin nu → ℝ) ×
  (Fin (T + 1) → Fin T → Fin nx → Fin nx → ℝ) ×
  (Fin T → Fin T → Fin nu → Fin nx → ℝ)

private def decZ {nx nu T : ℕ} (p : FiniteParams nx nu T) (k : ℕ) : Fin nx → ℝ :=
  if hk : k < T + 1 then p.1 ⟨k, hk⟩ else 0

private def decV {nx nu T : ℕ} (p : FiniteParams nx nu T) (k : ℕ) : Fin nu → ℝ :=
  if hk : k < T then p.2.1 ⟨k, hk⟩ else 0

private def decΨx {nx nu T : ℕ} (p : FiniteParams nx nu T) (k : ℕ) : Fin nx → ℝ :=
  if hk : k < T + 1 then p.2.2.1 ⟨k, hk⟩ else 0

private def decΨu {nx nu T : ℕ} (p : FiniteParams nx nu T) (k : ℕ) : Fin nu → ℝ :=
  if hk : k < T then p.2.2.2.1 ⟨k, hk⟩ else 0

private def decΦx {nx nu T : ℕ} (p : FiniteParams nx nu T) (k j : ℕ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  if hk : k < T + 1 then
    if hj : j < T then
      if j < k then Matrix.of (p.2.2.2.2.1 ⟨k, hk⟩ ⟨j, hj⟩) else 0
    else 0
  else 0

private def decΦu {nx nu T : ℕ} (p : FiniteParams nx nu T) (k j : ℕ) :
    Matrix (Fin nu) (Fin nx) ℝ :=
  if hk : k < T then
    if hj : j < T then
      if j < k then Matrix.of (p.2.2.2.2.2 ⟨k, hk⟩ ⟨j, hj⟩) else 0
    else 0
  else 0

private noncomputable def decodeCandidate {nx nu T : ℕ}
    (p : FiniteParams nx nu T) : RMPCCandidate nx nu where
  z := decZ p
  v := decV p
  ψx := decΨx p
  ψu := decΨu p
  Φx := decΦx p
  Φu := decΦu p
  τ := fun k ↦ if k < T then concatTubeInfNorm (decΦx p k) (decΦu p k) (decΨx p k) (decΨu p k) k
    else 0

private def encodeCandidate {nx nu T : ℕ}
    (cand : RMPCCandidate nx nu) : FiniteParams nx nu T :=
  (fun k ↦ cand.z k.val,
   fun k ↦ cand.v k.val,
   fun k ↦ cand.ψx k.val,
   fun k ↦ cand.ψu k.val,
   fun k j r col ↦ if j.val < k.val then cand.Φx k.val j.val r col else 0,
   fun k j r col ↦ if j.val < k.val then cand.Φu k.val j.val r col else 0)

private lemma decode_encode_feasible_and_cost {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {T : ℕ} {x : Fin nx → ℝ}
    {cand : RMPCCandidate nx nu}
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand)
    (htight : ∀ k < T,
      concatTubeInfNorm (cand.Φx k) (cand.Φu k) (cand.ψx k) (cand.ψu k) k = cand.τ k) :
    let p := encodeCandidate (T := T) cand
    IsAnchoredNominalRMPCFeasible f σ c b cf bf T x (decodeCandidate p) ∧
      (∀ (k : Fin (T + 1)) (j : Fin T), ¬(j.val < k.val) → p.2.2.2.2.1 k j = 0) ∧
      (∀ (k : Fin T) (j : Fin T), ¬(j.val < k.val) → p.2.2.2.2.2 k j = 0) ∧
      (decodeCandidate p).cost Q R P T = cand.cost Q R P T := by
  intro p
  let dc := decodeCandidate p
  have hlit := hfeas.toLiteral
  have hz_eq : ∀ {k : ℕ}, k < T + 1 → dc.z k = cand.z k := fun {k} hk ↦ by
    change decZ p k = _; simp only [decZ, hk, ↓reduceDIte]; rfl
  have hv_eq : ∀ {k : ℕ}, k < T → dc.v k = cand.v k := fun {k} hk ↦ by
    change decV p k = _; simp only [decV, hk, ↓reduceDIte]; rfl
  have hψx_eq : ∀ {k : ℕ}, k < T + 1 → dc.ψx k = cand.ψx k := fun {k} hk ↦ by
    change decΨx p k = _; simp only [decΨx, hk, ↓reduceDIte]; rfl
  have hψu_eq : ∀ {k : ℕ}, k < T → dc.ψu k = cand.ψu k := fun {k} hk ↦ by
    change decΨu p k = _; simp only [decΨu, hk, ↓reduceDIte]; rfl
  have hΦx_eq : ∀ {k j : ℕ}, k < T + 1 → j < T → j < k → dc.Φx k j = cand.Φx k j :=
    fun {k} {j} hk hj hjk ↦ by
      change decΦx p k j = _
      simp only [decΦx, hk, hj, hjk, ↓reduceDIte, ↓reduceIte]
      ext r col; simp [p, encodeCandidate, hjk]
  have hΦu_eq : ∀ {k j : ℕ}, k < T → j < T → j < k → dc.Φu k j = cand.Φu k j :=
    fun {k} {j} hk hj hjk ↦ by
      change decΦu p k j = _
      simp only [decΦu, hk, hj, hjk, ↓reduceDIte, ↓reduceIte]
      ext r col; simp [p, encodeCandidate, hjk]
  have hconcat_eq : ∀ {k : ℕ}, k < T →
      concatTubeInfNorm (dc.Φx k) (dc.Φu k) (dc.ψx k) (dc.ψu k) k =
        concatTubeInfNorm (cand.Φx k) (cand.Φu k) (cand.ψx k) (cand.ψu k) k := by
    intro k hk; have hk1 : k < T + 1 := Nat.lt_succ_of_lt hk
    rw [concatTubeInfNorm_def, concatTubeInfNorm_def, hψx_eq hk1, hψu_eq hk]
    congr 1; refine Finset.sup_congr rfl fun r _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [hΦx_eq hk1 (lt_trans hjk hk) hjk, hΦu_eq hk (lt_trans hjk hk) hjk]
  have hτ_eq : ∀ {k : ℕ}, k < T → dc.τ k = cand.τ k := fun {k} hk ↦ by
    have hdef : dc.τ k = concatTubeInfNorm (dc.Φx k) (dc.Φu k) (dc.ψx k) (dc.ψu k) k := by
      simp [dc, decodeCandidate, hk]
    rw [hdef, hconcat_eq hk, htight k hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isAnchoredNominalRMPCFeasible_def]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [isLiteralRMPCFeasible_def]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [isNominalTrajectory_def]; intro k hk
        rw [hz_eq (Nat.succ_lt_succ hk), hz_eq (Nat.lt_succ_of_lt hk), hv_eq hk]
        exact hlit.nominalTrajectory.step hk
      · rw [hψx_eq (Nat.zero_lt_succ T), hz_eq (Nat.zero_lt_succ T)]; exact hlit.ψx_zero
      · rw [hz_eq (Nat.lt_succ_self T)]; exact hlit.z_terminal
      · intro j hj
        rw [hΦx_eq (Nat.succ_lt_succ hj) hj (Nat.lt_succ_self j),
          hz_eq (Nat.lt_succ_of_lt hj), hv_eq hj, hτ_eq hj]
        exact hlit.Φx_diag hj
      · intro j hj k hjk hk
        rw [hΦx_eq (Nat.succ_lt_succ hk) hj (Nat.lt_succ_of_lt hjk),
          hΦx_eq (Nat.lt_succ_of_lt hk) hj hjk, hΦu_eq hk hj hjk,
          hz_eq (Nat.lt_succ_of_lt hk), hv_eq hk]
        exact hlit.Φx_step hj hjk hk
      · intro k hk
        rw [hψx_eq (Nat.succ_lt_succ hk), hψx_eq (Nat.lt_succ_of_lt hk),
          hz_eq (Nat.lt_succ_of_lt hk), hv_eq hk, hψu_eq hk]
        exact hlit.ψx_step hk
      · intro k hk i; have hk1 : k < T + 1 := Nat.lt_succ_of_lt hk
        rw [hz_eq hk1, hψx_eq hk1, hv_eq hk, hψu_eq hk]
        have hsum : (∑ j ∈ Finset.range k,
            vecL1Norm (fun col ↦ ∑ r : Fin nx ⊕ Fin nu,
              c i r * Sum.elim (dc.Φx k j) (dc.Φu k j) r col)) =
            ∑ j ∈ Finset.range k,
              vecL1Norm (fun col ↦ ∑ r : Fin nx ⊕ Fin nu,
                c i r * Sum.elim (cand.Φx k j) (cand.Φu k j) r col) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjk : j < k := Finset.mem_range.mp hj
            rw [hΦx_eq hk1 (lt_trans hjk hk) hjk, hΦu_eq hk (lt_trans hjk hk) hjk]
        rw [hsum]
        exact ((isLiteralRMPCFeasible_def _ _ _ _ _ _ _ _ _).mp hlit).2.2.2.2.2.2.1 k hk i
      · intro i; have hT1 : T < T + 1 := Nat.lt_succ_self T; rw [hψx_eq hT1]
        have hsum : (∑ j ∈ Finset.range T,
            vecL1Norm (fun col ↦ ∑ r : Fin nx, cf i r * dc.Φx T j r col)) =
            ∑ j ∈ Finset.range T,
              vecL1Norm (fun col ↦ ∑ r : Fin nx, cf i r * cand.Φx T j r col) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjT : j < T := Finset.mem_range.mp hj
            rw [hΦx_eq hT1 hjT hjT]
        rw [hsum]
        exact ((isLiteralRMPCFeasible_def _ _ _ _ _ _ _ _ _).mp hlit).2.2.2.2.2.2.2.1 i
      · intro k hk; rw [hconcat_eq hk, hτ_eq hk]; exact (htight k hk).le
    · rw [hz_eq (Nat.lt_succ_of_lt hk), hv_eq hk]; exact hfeas.nominal_mem hk
  · intro k j hnot; ext r col; change (if j.val < k.val then _ else 0) = 0
    simp [hnot]
  · intro k j hnot; ext r col; change (if j.val < k.val then _ else 0) = 0
    simp [hnot]
  · rw [RMPCCandidate.cost_def, RMPCCandidate.cost_def, rmpcCost_def, rmpcCost_def]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkT : k < T := Finset.mem_range.mp hk
      rw [hz_eq (Nat.lt_succ_of_lt hkT), hψx_eq (Nat.lt_succ_of_lt hkT), hv_eq hkT, hψu_eq hkT]
    · rw [hz_eq (Nat.lt_succ_self T), hψx_eq (Nat.lt_succ_self T)]

private lemma continuous_finset_sup_nnreal {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {g : ι → α → ℝ≥0} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ s.sup fun i ↦ g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i₀ s hi₀ ih =>
    simp only [Finset.sup_insert]
    exact (hg i₀ (Finset.mem_insert_self i₀ s)).max
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_decΦx {nx nu T : ℕ} (k j : ℕ) (r col : Fin nx) :
    Continuous (fun p : FiniteParams nx nu T ↦ decΦx p k j r col) := by
  dsimp [decΦx]; split_ifs with hk hj hjk
  · exact (continuous_apply col).comp ((continuous_apply r).comp
      ((continuous_apply (⟨j, hj⟩ : Fin T)).comp
        ((continuous_apply (⟨k, hk⟩ : Fin (T + 1))).comp
          (continuous_fst.comp (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

private lemma continuous_decΦu {nx nu T : ℕ} (k j : ℕ) (r : Fin nu) (col : Fin nx) :
    Continuous (fun p : FiniteParams nx nu T ↦ decΦu p k j r col) := by
  dsimp [decΦu]; split_ifs with hk hj hjk
  · exact (continuous_apply col).comp ((continuous_apply r).comp
      ((continuous_apply (⟨j, hj⟩ : Fin T)).comp
        ((continuous_apply (⟨k, hk⟩ : Fin T)).comp
          (continuous_snd.comp (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

private lemma continuous_decZ {nx nu T : ℕ} (k : ℕ) :
    Continuous (fun p : FiniteParams nx nu T ↦ decZ p k) := by
  dsimp [decZ]; split_ifs with hk
  · exact (continuous_apply (⟨k, hk⟩ : Fin (T + 1))).comp continuous_fst
  · exact continuous_const

private lemma continuous_decV {nx nu T : ℕ} (k : ℕ) :
    Continuous (fun p : FiniteParams nx nu T ↦ decV p k) := by
  dsimp [decV]; split_ifs with hk
  · exact (continuous_apply (⟨k, hk⟩ : Fin T)).comp (continuous_fst.comp continuous_snd)
  · exact continuous_const

private lemma continuous_decΨx {nx nu T : ℕ} (k : ℕ) :
    Continuous (fun p : FiniteParams nx nu T ↦ decΨx p k) := by
  dsimp [decΨx]; split_ifs with hk
  · exact (continuous_apply (⟨k, hk⟩ : Fin (T + 1))).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  · exact continuous_const

private lemma continuous_decΨu {nx nu T : ℕ} (k : ℕ) :
    Continuous (fun p : FiniteParams nx nu T ↦ decΨu p k) := by
  dsimp [decΨu]; split_ifs with hk
  · exact (continuous_apply (⟨k, hk⟩ : Fin T)).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  · exact continuous_const

private lemma isClosed_feasibleFiniteParams {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hσ_cont : Continuous (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) × ℝ ↦ σ q.1 q.2.1 q.2.2))
    (T : ℕ) (x : Fin nx → ℝ) :
    IsClosed {p : FiniteParams nx nu T |
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T x (decodeCandidate p) ∧
        (∀ (k : Fin (T + 1)) (j : Fin T), ¬(j.val < k.val) → p.2.2.2.2.1 k j = 0) ∧
        (∀ (k : Fin T) (j : Fin T), ¬(j.val < k.val) → p.2.2.2.2.2 k j = 0)} := by
  have hcSumΦ : ∀ (k j : ℕ) (r : Fin nx ⊕ Fin nu) (col : Fin nx),
      Continuous (fun p : FiniteParams nx nu T ↦ Sum.elim (decΦx p k j) (decΦu p k j) r col) :=
    fun k j r col ↦ r.casesOn (fun ix ↦ continuous_decΦx k j ix col)
      (fun iu ↦ continuous_decΦu k j iu col)
  have hcSumΨ : ∀ (k : ℕ) (r : Fin nx ⊕ Fin nu),
      Continuous (fun p : FiniteParams nx nu T ↦ Sum.elim (decΨx p k) (decΨu p k) r) :=
    fun k r ↦ r.casesOn (fun ix ↦ (continuous_apply ix).comp (continuous_decΨx k))
      (fun iu ↦ (continuous_apply iu).comp (continuous_decΨu k))
  have hcτ : ∀ k : ℕ, Continuous (fun p : FiniteParams nx nu T ↦ (decodeCandidate p).τ k) := by
    intro k; dsimp [decodeCandidate]; split_ifs
    · simp_rw [concatTubeInfNorm_def]
      exact NNReal.continuous_coe.comp (continuous_finset_sup_nnreal _ fun r _ ↦
        (continuous_nnNorm.comp (hcSumΨ k r)).add (continuous_finsetSum _ fun j _ ↦
          continuous_finsetSum _ fun col _ ↦ continuous_nnNorm.comp (hcSumΦ k j r col)))
    · exact continuous_const
  have hf_cont : Continuous f := hf.continuous
  have hfderiv_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hcA : ∀ (k : ℕ) (r col : Fin nx), Continuous (fun p : FiniteParams nx nu T ↦
      stateJacobian f (decZ p k) (decV p k) r col) := fun k r col ↦ by
    simp_rw [stateJacobian_apply]
    exact (continuous_apply r).comp
      ((ContinuousLinearMap.apply ℝ (Fin nx → ℝ) (Pi.single col 1, 0)).continuous.comp
        (hfderiv_cont.comp ((continuous_decZ k).prodMk (continuous_decV k))))
  have hcB : ∀ (k : ℕ) (r : Fin nx) (col : Fin nu), Continuous (fun p : FiniteParams nx nu T ↦
      inputJacobian f (decZ p k) (decV p k) r col) := fun k r col ↦ by
    simp_rw [inputJacobian_apply]
    exact (continuous_apply r).comp
      ((ContinuousLinearMap.apply ℝ (Fin nx → ℝ) (0, Pi.single col 1)).continuous.comp
        (hfderiv_cont.comp ((continuous_decZ k).prodMk (continuous_decV k))))
  have hc1 : IsClosed {p : FiniteParams nx nu T |
      IsNominalTrajectory f T (decodeCandidate p).z (decodeCandidate p).v} := by
    simp only [isNominalTrajectory_def, Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_eq (continuous_decZ (k + 1))
      (hf_cont.comp ((continuous_decZ k).prodMk (continuous_decV k)))
  have hc2 : IsClosed {p : FiniteParams nx nu T |
      (decodeCandidate p).ψx 0 = x - (decodeCandidate p).z 0} :=
    isClosed_eq (continuous_decΨx 0) (continuous_const.sub (continuous_decZ 0))
  have hc3 : IsClosed {p : FiniteParams nx nu T | (decodeCandidate p).z T = 0} :=
    isClosed_eq (continuous_decZ T) continuous_const
  have hc4 : IsClosed {p : FiniteParams nx nu T | ∀ j < T, (decodeCandidate p).Φx (j + 1) j =
      Matrix.diagonal (σ ((decodeCandidate p).z j) ((decodeCandidate p).v j)
        ((decodeCandidate p).τ j))} := by
    simp only [← Matrix.ext_iff, Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun r ↦
      isClosed_iInter fun col ↦ isClosed_eq (continuous_decΦx (j + 1) j r col) ?_
    simp only [Matrix.diagonal_apply]; split_ifs
    · exact (continuous_apply r).comp
        (hσ_cont.comp ((continuous_decZ j).prodMk ((continuous_decV j).prodMk (hcτ j))))
    · exact continuous_const
  have hc5 : IsClosed {p : FiniteParams nx nu T | ∀ j < T, ∀ k, j < k → k < T →
      (decodeCandidate p).Φx (k + 1) j =
        stateJacobian f ((decodeCandidate p).z k) ((decodeCandidate p).v k) *
          (decodeCandidate p).Φx k j +
        inputJacobian f ((decodeCandidate p).z k) ((decodeCandidate p).v k) *
          (decodeCandidate p).Φu k j} := by
    simp only [← Matrix.ext_iff, Matrix.add_apply, Matrix.mul_apply, Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun r ↦
      isClosed_iInter fun col ↦ isClosed_eq (continuous_decΦx (k + 1) j r col) ?_
    exact (continuous_finsetSum _ fun s _ ↦ (hcA k r s).mul (continuous_decΦx k j s col)).add
      (continuous_finsetSum _ fun s _ ↦ (hcB k r s).mul (continuous_decΦu k j s col))
  have hc6 : IsClosed {p : FiniteParams nx nu T | ∀ k < T, (decodeCandidate p).ψx (k + 1) =
      ltvStep f ((decodeCandidate p).z k) ((decodeCandidate p).v k)
        ((decodeCandidate p).ψx k) ((decodeCandidate p).ψu k)} := by
    simp only [ltvStep_def, Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_decΨx (k + 1)) (continuous_pi fun r ↦ ?_)
    simp_rw [Pi.add_apply, mulVec, dotProduct]
    exact (continuous_finsetSum _ fun col _ ↦ (hcA k r col).mul
        ((continuous_apply col).comp (continuous_decΨx k))).add
      (continuous_finsetSum _ fun col _ ↦ (hcB k r col).mul
        ((continuous_apply col).comp (continuous_decΨu k)))
  have hc7 : IsClosed {p : FiniteParams nx nu T | ∀ k < T, ∀ i : Fin nc,
      (∑ j ∈ Finset.range k, vecL1Norm (fun col ↦ ∑ r : Fin nx ⊕ Fin nu,
          c i r * Sum.elim ((decodeCandidate p).Φx k j) ((decodeCandidate p).Φu k j) r col)) +
        c i ⬝ᵥ Sum.elim ((decodeCandidate p).z k + (decodeCandidate p).ψx k)
          ((decodeCandidate p).v k + (decodeCandidate p).ψu k) + b i ≤ 0} := by
    simp only [vecL1Norm_def, dotProduct, Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun i ↦
      isClosed_le ?_ continuous_const
    refine ((continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun col _ ↦
      continuous_abs.comp (continuous_finsetSum _ fun r _ ↦
        continuous_const.mul (hcSumΦ k j r col))).add ?_).add continuous_const
    exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul (r.casesOn
      (fun ix ↦ (continuous_apply ix).comp ((continuous_decZ k).add (continuous_decΨx k)))
      (fun iu ↦ (continuous_apply iu).comp ((continuous_decV k).add (continuous_decΨu k))))
  have hc8 : IsClosed {p : FiniteParams nx nu T | ∀ i : Fin nf,
      (∑ j ∈ Finset.range T,
        vecL1Norm (fun col ↦ ∑ r : Fin nx, cf i r * (decodeCandidate p).Φx T j r col)) +
        cf i ⬝ᵥ (decodeCandidate p).ψx T + bf i ≤ 0} := by
    simp only [vecL1Norm_def, dotProduct, Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
    refine ((continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun col _ ↦
      continuous_abs.comp (continuous_finsetSum _ fun r _ ↦
        continuous_const.mul (continuous_decΦx T j r col))).add ?_).add continuous_const
    exact continuous_finsetSum _ fun r _ ↦
      continuous_const.mul ((continuous_apply r).comp (continuous_decΨx T))
  have hc9 : IsClosed {p : FiniteParams nx nu T | ∀ k < T,
      concatTubeInfNorm ((decodeCandidate p).Φx k) ((decodeCandidate p).Φu k)
        ((decodeCandidate p).ψx k) ((decodeCandidate p).ψu k) k ≤ (decodeCandidate p).τ k} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun hk ↦ ?_
    convert isClosed_univ (X := FiniteParams nx nu T) using 1
    ext p; simp [decodeCandidate, hk]
  have hc10 : IsClosed {p : FiniteParams nx nu T |
      ∀ k < T, ((decodeCandidate p).z k, (decodeCandidate p).v k) ∈ constraintPolytope c b} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      (isClosed_constraintPolytope c b).preimage ((continuous_decZ k).prodMk (continuous_decV k))
  have hc11 : IsClosed {p : FiniteParams nx nu T |
      ∀ (k : Fin (T + 1)) (j : Fin T), ¬(j.val < k.val) → p.2.2.2.2.1 k j = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply j).comp ((continuous_apply k).comp (continuous_fst.comp
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
        continuous_const
  have hc12 : IsClosed {p : FiniteParams nx nu T |
      ∀ (k : Fin T) (j : Fin T), ¬(j.val < k.val) → p.2.2.2.2.2 k j = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply j).comp ((continuous_apply k).comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
        continuous_const
  convert (((((((((((hc1.inter hc2).inter hc3).inter hc4).inter hc5).inter hc6).inter hc7).inter
    hc8).inter hc9).inter hc10).inter hc11).inter hc12) using 1
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isAnchoredNominalRMPCFeasible_def,
    isLiteralRMPCFeasible_def]; tauto

/-- Every admissible compact state-input constraint polytope containing the origin is contained in
a centered $\ell_\infty$ ball of nonnegative radius $R_{\mathcal{C}} \ge 0$. -/
theorem IsAdmissibleConstraintSet.exists_norm_bound {nx nu nc : ℕ}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    (hadm : IsAdmissibleConstraintSet c b) :
    ∃ R_C : ℝ, 0 ≤ R_C ∧ ∀ p ∈ constraintPolytope c b, ‖p‖ ≤ R_C := by
  obtain ⟨R, hR⟩ := hadm.isBounded.subset_closedBall (0 : (Fin nx → ℝ) × (Fin nu → ℝ))
  have h0 : (0 : ℝ) ≤ R := by simpa [dist_self] using Metric.mem_closedBall.mp (hR hadm.zero_mem)
  exact ⟨R, h0, fun p hp ↦ by
    have hmem := Metric.mem_closedBall.mp (hR hp)
    rwa [dist_zero_right] at hmem⟩

private lemma terminalPolytope_norm_le_of_constraint_bound {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} {R_C : ℝ}
    (hC_bound : ∀ p ∈ constraintPolytope c b, ‖p‖ ≤ R_C)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    {y : Fin nx → ℝ} (hy : y ∈ terminalPolytope cf bf) :
    ‖y‖ ≤ R_C :=
  (le_max_left ‖y‖ ‖Kf *ᵥ y‖).trans (hC_bound _ (hRPI.state_input_mem hy))

private lemma single_mem_unitInfBall {nx : ℕ} (col : Fin nx) :
    (Pi.single col (1 : ℝ) : Fin nx → ℝ) ∈ unitInfBall nx := by
  rw [mem_unitInfBall_iff]; intro i; by_cases hi : i = col <;> simp [hi]

/-- Coordinatewise entry bound extracted from Minkowskian disturbance-sum containment: if
$\|\mathrm{center} + \sum_{q < k} M_q d_q\|_\infty \le R_{\mathcal{C}}$ for all disturbance
sequences $d_q \in \mathcal{B}^{n_{\mathrm{x}}}$, then
$|(M_j)_{r,\mathrm{col}}| \le R_{\mathcal{C}}$ for every $j < k$. -/
theorem matrix_entry_le_of_sum_ball {m nx : ℕ} (R_C : ℝ) (k : ℕ)
    (center : Fin m → ℝ) (M : ℕ → Matrix (Fin m) (Fin nx) ℝ)
    (hbound : ∀ d : ℕ → Fin nx → ℝ, (∀ q < k, d q ∈ unitInfBall nx) →
      ‖center + ∑ q ∈ Finset.range k, M q *ᵥ d q‖ ≤ R_C)
    {j : ℕ} (hj : j < k) (r : Fin m) (col : Fin nx) :
    |M j r col| ≤ R_C := by
  let dP : ℕ → Fin nx → ℝ := fun q ↦ if q = j then Pi.single col 1 else 0
  let dM : ℕ → Fin nx → ℝ := fun q ↦ if q = j then -(Pi.single col 1) else 0
  have hdP : ∀ q < k, dP q ∈ unitInfBall nx := fun q _ ↦ by
    dsimp only [dP]; split_ifs
    · exact single_mem_unitInfBall col
    · exact zero_mem_unitInfBall nx
  have hdM : ∀ q < k, dM q ∈ unitInfBall nx := fun q _ ↦ by
    dsimp only [dM]; split_ifs
    · exact neg_mem_unitInfBall (single_mem_unitInfBall col)
    · exact zero_mem_unitInfBall nx
  have hsumP : (∑ q ∈ Finset.range k, M q *ᵥ dP q) = M j *ᵥ Pi.single col 1 := by
    rw [Finset.sum_eq_single j]
    · simp [dP]
    · intro q _ hqj; simp [dP, hqj]
    · intro hjr; exact absurd (Finset.mem_range.mpr hj) hjr
  have hsumM : (∑ q ∈ Finset.range k, M q *ᵥ dM q) = -(M j *ᵥ Pi.single col 1) := by
    rw [Finset.sum_eq_single j]
    · simp [dM, mulVec_neg]
    · intro q _ hqj; simp [dM, hqj]
    · intro hjr; exact absurd (Finset.mem_range.mpr hj) hjr
  have hbP : ‖center + M j *ᵥ Pi.single col 1‖ ≤ R_C := by
    rw [← hsumP]; exact hbound dP hdP
  have hbM : ‖center - M j *ᵥ Pi.single col 1‖ ≤ R_C := by
    rw [sub_eq_add_neg, ← hsumM]; exact hbound dM hdM
  have hnP : |(center + M j *ᵥ Pi.single col 1) r| ≤ R_C := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ r).trans hbP
  have hnM : |(center - M j *ᵥ Pi.single col 1) r| ≤ R_C := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ r).trans hbM
  have hmul : (M j *ᵥ Pi.single col 1) r = M j r col := by
    rw [mulVec_apply]
    simp [dotProduct, Pi.single_apply]
  have hdiff : (center + M j *ᵥ Pi.single col 1) r -
      (center - M j *ᵥ Pi.single col 1) r = 2 * M j r col := by
    simp only [Pi.add_apply, Pi.sub_apply, hmul]; ring
  have h2 : |2 * M j r col| ≤ 2 * R_C := by
    rw [← hdiff]; exact (abs_sub _ _).trans (by linarith [hnP, hnM])
  rw [abs_mul, abs_of_pos two_pos] at h2; linarith

private lemma feasible_tube_entry_bounds {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ} {x : Fin nx → ℝ}
    {cand : RMPCCandidate nx nu} {R_C : ℝ}
    (hC_bound : ∀ p ∈ constraintPolytope c b, ‖p‖ ≤ R_C)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand) :
    (∀ k < T, ∀ j < k, ∀ (r col : Fin nx), |cand.Φx k j r col| ≤ R_C) ∧
    (∀ k < T, ∀ j < k, ∀ (r : Fin nu) (col : Fin nx), |cand.Φu k j r col| ≤ R_C) ∧
    (∀ j < T, ∀ (r col : Fin nx), |cand.Φx T j r col| ≤ R_C) := by
  have hlit := hfeas.toLiteral
  refine ⟨fun k hk j hjk r col ↦ ?_, fun k hk j hjk r col ↦ ?_, fun j hj r col ↦ ?_⟩
  · refine matrix_entry_le_of_sum_ball R_C k (cand.z k + cand.ψx k) (cand.Φx k) (fun d hd ↦ ?_)
      hjk r col
    let q : (Fin nx → ℝ) × (Fin nu → ℝ) :=
      (cand.z k + cand.ψx k + ∑ i ∈ Finset.range k, cand.Φx k i *ᵥ d i,
       cand.v k + cand.ψu k + ∑ i ∈ Finset.range k, cand.Φu k i *ᵥ d i)
    have hq : q ∈ jointTube (cand.z k) (cand.ψx k) (cand.v k) (cand.ψu k)
        (cand.Φx k) (cand.Φu k) k := mem_jointTube_iff.mpr ⟨d, hd, rfl, rfl⟩
    exact (le_max_left ‖q.1‖ ‖q.2‖).trans
      (hC_bound q (hlit.jointTube_subset_constraintPolytope hk q hq))
  · refine matrix_entry_le_of_sum_ball R_C k (cand.v k + cand.ψu k) (cand.Φu k) (fun d hd ↦ ?_)
      hjk r col
    let q : (Fin nx → ℝ) × (Fin nu → ℝ) :=
      (cand.z k + cand.ψx k + ∑ i ∈ Finset.range k, cand.Φx k i *ᵥ d i,
       cand.v k + cand.ψu k + ∑ i ∈ Finset.range k, cand.Φu k i *ᵥ d i)
    have hq : q ∈ jointTube (cand.z k) (cand.ψx k) (cand.v k) (cand.ψu k)
        (cand.Φx k) (cand.Φu k) k := mem_jointTube_iff.mpr ⟨d, hd, rfl, rfl⟩
    exact (le_max_right ‖q.1‖ ‖q.2‖).trans
      (hC_bound q (hlit.jointTube_subset_constraintPolytope hk q hq))
  · refine matrix_entry_le_of_sum_ball R_C T (cand.ψx T) (cand.Φx T) (fun d hd ↦ ?_) hj r col
    have hy : 0 + cand.ψx T + ∑ i ∈ Finset.range T, cand.Φx T i *ᵥ d i ∈
        stateTube 0 (cand.ψx T) (cand.Φx T) T := mem_stateTube_iff.mpr ⟨d, hd, rfl⟩
    have hy' : cand.ψx T + ∑ i ∈ Finset.range T, cand.Φx T i *ᵥ d i ∈ terminalPolytope cf bf := by
      simpa only [zero_add] using hlit.stateTube_terminal_subset _ hy
    exact terminalPolytope_norm_le_of_constraint_bound hC_bound hRPI hy'

private lemma feasible_state_input_norms_le {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ} {x : Fin nx → ℝ}
    {cand : RMPCCandidate nx nu} {R_C : ℝ}
    (hC_bound : ∀ p ∈ constraintPolytope c b, ‖p‖ ≤ R_C)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand) :
    (∀ k < T, ‖(cand.z k + cand.ψx k, cand.v k + cand.ψu k)‖ ≤ R_C) ∧
    ‖cand.ψx T‖ ≤ R_C := by
  have hlit := hfeas.toLiteral
  refine ⟨fun k hk ↦ hC_bound _ (hlit.jointTube_subset_constraintPolytope hk _
    (jointTube_center_mem _ _ _ _ _ _ k)), ?_⟩
  exact terminalPolytope_norm_le_of_constraint_bound hC_bound hRPI
    (hlit.stateTube_terminal_subset _ (mem_stateTube_iff.mpr
      ⟨fun _ ↦ 0, fun _ _ ↦ zero_mem_unitInfBall nx, by simp⟩))

private lemma feasibleFiniteParams_subset_closedBall {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ} {x : Fin nx → ℝ}
    {R_C : ℝ} (hRC : 0 ≤ R_C)
    (hC_bound : ∀ p ∈ constraintPolytope c b, ‖p‖ ≤ R_C)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf) :
    {p : FiniteParams nx nu T |
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T x (decodeCandidate p) ∧
        (∀ (k : Fin (T + 1)) (j : Fin T), ¬(j.val < k.val) → p.2.2.2.2.1 k j = 0) ∧
        (∀ (k : Fin T) (j : Fin T), ¬(j.val < k.val) → p.2.2.2.2.2 k j = 0)} ⊆
      Metric.closedBall (0 : FiniteParams nx nu T) (2 * R_C) := by
  rintro p ⟨hfeas, hzero_x, hzero_u⟩
  have hlit := hfeas.toLiteral
  obtain ⟨hstage, hψT⟩ := feasible_state_input_norms_le hC_bound hRPI hfeas
  obtain ⟨hΦx_le, hΦu_le, hΦT_le⟩ := feasible_tube_entry_bounds hC_bound hRPI hfeas
  have h2RC : 0 ≤ 2 * R_C := by positivity
  rw [Metric.mem_closedBall, dist_zero_right]
  simp only [Prod.norm_def, max_le_iff]
  refine ⟨pi_norm_le_iff_of_nonneg h2RC |>.mpr fun k ↦ ?_,
    pi_norm_le_iff_of_nonneg h2RC |>.mpr fun k ↦ ?_,
    pi_norm_le_iff_of_nonneg h2RC |>.mpr fun k ↦ ?_,
    pi_norm_le_iff_of_nonneg h2RC |>.mpr fun k ↦ ?_,
    pi_norm_le_iff_of_nonneg h2RC |>.mpr fun k ↦
      pi_norm_le_iff_of_nonneg h2RC |>.mpr fun j ↦
      pi_norm_le_iff_of_nonneg h2RC |>.mpr fun r ↦
      pi_norm_le_iff_of_nonneg h2RC |>.mpr fun col ↦ ?_,
    pi_norm_le_iff_of_nonneg h2RC |>.mpr fun k ↦
      pi_norm_le_iff_of_nonneg h2RC |>.mpr fun j ↦
      pi_norm_le_iff_of_nonneg h2RC |>.mpr fun r ↦
      pi_norm_le_iff_of_nonneg h2RC |>.mpr fun col ↦ ?_⟩
  · have hz_eq : p.1 k = decZ p k.val := by simp [decZ, k.isLt]
    rw [hz_eq]
    by_cases hk : k.val < T
    · exact ((le_max_left _ _).trans (hC_bound _ (hfeas.nominal_mem hk))).trans (by linarith)
    · have hkt : k.val = T := by omega
      have hzT : decZ p k.val = 0 := by rw [hkt]; exact hlit.z_terminal
      rw [hzT, norm_zero]; exact h2RC
  · have hv_eq : p.2.1 k = decV p k.val := by simp [decV, k.isLt]
    rw [hv_eq]
    exact ((le_max_right _ _).trans (hC_bound _ (hfeas.nominal_mem k.isLt))).trans (by linarith)
  · by_cases hk : k.val < T
    · have hsum : ‖decZ p k.val + decΨx p k.val‖ ≤ R_C := (le_max_left _ _).trans (hstage k.val hk)
      have hz1 : ‖decZ p k.val‖ ≤ R_C :=
        (le_max_left _ _).trans (hC_bound _ (hfeas.nominal_mem hk))
      have heq : p.2.2.1 k = (decZ p k.val + decΨx p k.val) - decZ p k.val := by
        simp [decZ, decΨx, k.isLt]
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add hsum hz1 |>.trans_eq (by ring))
    · have hkt : k.val = T := by omega
      have hψeq : decΨx p k.val = p.2.2.1 k := by simp [decΨx, k.isLt]
      rw [← hψeq, hkt]; exact hψT.trans (by linarith)
  · have hsum : ‖decV p k.val + decΨu p k.val‖ ≤ R_C :=
      (le_max_right _ _).trans (hstage k.val k.isLt)
    have hv1 : ‖decV p k.val‖ ≤ R_C :=
      (le_max_right _ _).trans (hC_bound _ (hfeas.nominal_mem k.isLt))
    have heq : p.2.2.2.1 k = (decV p k.val + decΨu p k.val) - decV p k.val := by
      simp [decV, decΨu, k.isLt]
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hsum hv1 |>.trans_eq (by ring))
  · by_cases hjk : j.val < k.val
    · have hM : p.2.2.2.2.1 k j r col = decΦx p k.val j.val r col := by
        simp [decΦx, k.isLt, j.isLt, hjk]
      rw [Real.norm_eq_abs, hM]
      by_cases hk : k.val < T
      · exact (hΦx_le k.val hk j.val hjk r col).trans (by linarith)
      · have hkt : k.val = T := by omega
        have hM' : decΦx p k.val j.val r col = decΦx p T j.val r col := by rw [hkt]
        rw [hM']; exact (hΦT_le j.val j.isLt r col).trans (by linarith)
    · rw [hzero_x k j hjk]; simp [h2RC]
  · by_cases hjk : j.val < k.val
    · have hM : p.2.2.2.2.2 k j r col = decΦu p k.val j.val r col := by
        simp [decΦu, k.isLt, j.isLt, hjk]
      rw [Real.norm_eq_abs, hM]
      exact (hΦu_le k.val k.isLt j.val hjk r col).trans (by linarith)
    · rw [hzero_u k j hjk]; simp [h2RC]

private lemma continuous_decodedCost {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ) :
    Continuous (fun p : FiniteParams nx nu T ↦ (decodeCandidate p).cost Q R P T) := by
  have hcQuad : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ),
      Continuous (fun v : Fin n → ℝ ↦ v ⬝ᵥ (M *ᵥ v)) := fun {n} M ↦ by
    change Continuous (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i * ∑ j : Fin n, M i j * v j)
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
  simp_rw [RMPCCandidate.cost_def, rmpcCost_def, stageCost_def, terminalCost_def]
  refine (continuous_finsetSum _ fun k _ ↦ ?_).add
    ((hcQuad P).comp ((continuous_decZ T).add (continuous_decΨx T)))
  exact ((hcQuad Q).comp ((continuous_decZ k).add (continuous_decΨx k))).add
    ((hcQuad R).comp ((continuous_decV k).add (continuous_decΨu k)))

/-- Existence of a global RMPC minimizer: under standing well-posedness, admissibility, uncertain
linearization overbound, terminal RPI property, continuity of $\sigma$, and monotonicity of
$\sigma(z, v, \cdot)$ on $[0, \infty)$, every state $x$ in `feasibleRegion` admits an
`IsOptimalRMPCCandidate`. -/
theorem exists_isOptimalRMPCCandidate {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hσ_cont : Continuous (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) × ℝ ↦ σ q.1 q.2.1 q.2.2))
    (hσ_mono : ∀ z v, (z, v) ∈ constraintPolytope c b → MonotoneOn (σ z v) (Set.Ici 0))
    {x : Fin nx → ℝ} (hx : x ∈ feasibleRegion f σ c b cf bf T) :
    ∃ cand : RMPCCandidate nx nu,
      IsOptimalRMPCCandidate f σ c b cf bf Q R P T x cand := by
  obtain ⟨cand₀, hcand₀⟩ := mem_feasibleRegion_iff.mp hx
  obtain ⟨cand₀', hcand₀'_feas, _, hcand₀'_tight⟩ :=
    exists_tight_tau_candidate (Q := Q) (R := R) (P := P) hσ hσ_mono hcand₀
  obtain ⟨hcand₀'_dec, hzx₀, hzu₀, _⟩ :=
    decode_encode_feasible_and_cost Q R P hcand₀'_feas hcand₀'_tight
  let S : Set (FiniteParams nx nu T) := {p |
    IsAnchoredNominalRMPCFeasible f σ c b cf bf T x (decodeCandidate p) ∧
      (∀ (k : Fin (T + 1)) (j : Fin T), ¬(j.val < k.val) → p.2.2.2.2.1 k j = 0) ∧
      (∀ (k : Fin T) (j : Fin T), ¬(j.val < k.val) → p.2.2.2.2.2 k j = 0)}
  obtain ⟨R_C, hRC, hC_bound⟩ := hadm.exists_norm_bound
  have hS_comp : IsCompact S := IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : FiniteParams nx nu T) (2 * R_C))
    (isClosed_feasibleFiniteParams hsys.contDiff_f hσ_cont T x)
    (feasibleFiniteParams_subset_closedBall hRC hC_bound hRPI)
  obtain ⟨p_opt, hp_opt_mem, hp_opt_min⟩ :=
    hS_comp.exists_isMinOn ⟨encodeCandidate cand₀', hcand₀'_dec, hzx₀, hzu₀⟩
      (continuous_decodedCost Q R P T).continuousOn
  refine ⟨decodeCandidate p_opt, isOptimalRMPCCandidate_of_le hp_opt_mem.1 fun cand' hcand' ↦ ?_⟩
  obtain ⟨cand'', hcand''_feas, hcand''_cost, hcand''_tight⟩ :=
    exists_tight_tau_candidate (Q := Q) (R := R) (P := P) hσ hσ_mono hcand'
  obtain ⟨hcand''_dec, hzx'', hzu'', hcost''⟩ :=
    decode_encode_feasible_and_cost Q R P hcand''_feas hcand''_tight
  have hmin := hp_opt_min (show encodeCandidate cand'' ∈ S from ⟨hcand''_dec, hzx'', hzu''⟩)
  change (decodeCandidate p_opt).cost Q R P T ≤
    (decodeCandidate (encodeCandidate cand'')).cost Q R P T at hmin
  linarith

/-- Existence of a global RMPC minimizer instantiated for the Lagrange Hessian overbound with
constant disturbance matrix $E \equiv E_0$. -/
theorem exists_isOptimalRMPCCandidate_lagrangeOverbound_const {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E₀ : Matrix (Fin nx) (Fin nx) ℝ}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f (fun _ ↦ E₀))
    (hadm : IsAdmissibleConstraintSet c b)
    (hRPI : IsTerminalRPISet f (lagrangeOverbound f (fun _ ↦ E₀) (constraintPolytope c b))
      c b (terminalPolytope cf bf) Kf)
    {x : Fin nx → ℝ}
    (hx : x ∈ feasibleRegion f (lagrangeOverbound f (fun _ ↦ E₀) (constraintPolytope c b))
      c b cf bf T) :
    ∃ cand : RMPCCandidate nx nu,
      IsOptimalRMPCCandidate f (lagrangeOverbound f (fun _ ↦ E₀) (constraintPolytope c b))
        c b cf bf Q R P T x cand := by
  let σ := lagrangeOverbound f (fun _ ↦ E₀) (constraintPolytope c b)
  have hσ := isUncertainLinearizationBound_lagrangeOverbound_of_const
    (E₀ := E₀) hsys.contDiff_f hadm.isCompact (convex_constraintPolytope c b)
  have hσ_cont : Continuous (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) × ℝ ↦ σ q.1 q.2.1 q.2.2) := by
    refine continuous_pi fun i ↦ ?_
    simp only [σ, lagrangeOverbound_apply]
    exact ((continuous_snd.comp continuous_snd).pow 2 |>.mul continuous_const).add continuous_const
  have hσ_mono : ∀ z v, (z, v) ∈ constraintPolytope c b → MonotoneOn (σ z v) (Set.Ici 0) := by
    intro z v _ τ₁ hτ₁ τ₂ hτ₂ hle i
    simp only [σ, lagrangeOverbound_apply]
    have hsq : τ₁ ^ 2 ≤ τ₂ ^ 2 := pow_le_pow_left₀ hτ₁ hle 2
    have hcurv := curvatureBound_nonneg f (fun _ ↦ E₀) (constraintPolytope c b) i
    nlinarith
  exact exists_isOptimalRMPCCandidate Q R P hsys hadm hσ hRPI hσ_cont hσ_mono hx

end MinimizerExistence

/-! ## §IV-B Value-Function Sandwich Bounds -/

section ValueBounds

/-- Lower quadratic bound $x^\top Q x \le V_T^\star(x)$ on the feasible region when $T > 0$ and
$Q, R, P \succeq 0$. -/
theorem optimalValue_ge_stateQuadForm {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef) (hT : 0 < T)
    {x : Fin nx → ℝ} (hx : x ∈ feasibleRegion f σ c b cf bf T) :
    x ⬝ᵥ (Q *ᵥ x) ≤ optimalValue f σ c b cf bf Q R P T x := by
  obtain ⟨cand₀, hcand₀⟩ := mem_feasibleRegion_iff.mp hx
  rw [optimalValue_def]
  refine le_csInf ⟨cand₀.cost Q R P T, cand₀, hcand₀, rfl⟩ ?_
  rintro _ ⟨cand, hcand, rfl⟩
  have hx0 : cand.z 0 + cand.ψx 0 = x := by rw [hcand.toLiteral.ψx_zero]; abel
  have h0_mem : 0 ∈ Finset.range T := Finset.mem_range.mpr hT
  have hstage0 : stageCost Q R x (cand.v 0 + cand.ψu 0) ≤
      ∑ k ∈ Finset.range T, stageCost Q R (cand.z k + cand.ψx k) (cand.v k + cand.ψu k) := by
    rw [← hx0]
    exact Finset.single_le_sum
      (f := fun k ↦ stageCost Q R (cand.z k + cand.ψx k) (cand.v k + cand.ψu k))
      (fun k _ ↦ stageCost_nonneg hQ hR _ _) h0_mem
  have hterm : 0 ≤ terminalCost P (cand.z T + cand.ψx T) := terminalCost_nonneg hP _
  have hqx := stateQuadForm_le_stageCost (Q := Q) hR x (cand.v 0 + cand.ψu 0)
  rw [RMPCCandidate.cost_def, rmpcCost_def]
  linarith

/-- Quadratic coercivity lower bound $c_1 \|x\|_\infty^2 \le V_T^\star(x)$ on `feasibleRegion` when
$T > 0$, $Q \succ 0$, and $R, P \succeq 0$. -/
theorem exists_pos_mul_norm_sq_le_optimalValue {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ}
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP : P.PosSemidef) (hT : 0 < T) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ x ∈ feasibleRegion f σ c b cf bf T,
        c₁ * ‖x‖ ^ 2 ≤ optimalValue f σ c b cf bf Q R P T x := by
  obtain ⟨c₁, hc₁, hbound⟩ := exists_pos_mul_norm_sq_le_terminalCost hQ
  exact ⟨c₁, hc₁, fun x hx ↦
    (hbound x).trans (optimalValue_ge_stateQuadForm hQ.posSemidef hR hP hT hx)⟩

/-- Terminal-controller rollout candidate starting from $x \in \mathcal{X}_{\mathrm{f}}$ around
the zero nominal trajectory $(z, v) = (0, 0)$ under the linear terminal feedback $K_{\mathrm{f}}$.
-/
noncomputable def terminalRolloutCandidate {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (x : Fin nx → ℝ) : RMPCCandidate nx nu where
  z := 0
  v := 0
  ψx := fun k ↦ (closedLoopTerminalMat f Kf ^ k) *ᵥ x
  ψu := fun k ↦ Kf *ᵥ ((closedLoopTerminalMat f Kf ^ k) *ᵥ x)
  Φx := fun k j ↦
    if j < k then (closedLoopTerminalMat f Kf ^ (k - 1 - j)) * terminalSigma σ Xf Kf else 0
  Φu := fun k j ↦
    if j < k then Kf * ((closedLoopTerminalMat f Kf ^ (k - 1 - j)) * terminalSigma σ Xf Kf)
    else 0
  τ := fun _ ↦ terminalRadius Xf Kf

theorem terminalRolloutCandidate_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (x : Fin nx → ℝ) :
    terminalRolloutCandidate f σ Xf Kf x =
      { z := 0
        v := 0
        ψx := fun k ↦ (closedLoopTerminalMat f Kf ^ k) *ᵥ x
        ψu := fun k ↦ Kf *ᵥ ((closedLoopTerminalMat f Kf ^ k) *ᵥ x)
        Φx := fun k j ↦
          if j < k then (closedLoopTerminalMat f Kf ^ (k - 1 - j)) * terminalSigma σ Xf Kf else 0
        Φu := fun k j ↦
          if j < k then Kf * ((closedLoopTerminalMat f Kf ^ (k - 1 - j)) * terminalSigma σ Xf Kf)
          else 0
        τ := fun _ ↦ terminalRadius Xf Kf } :=
  rfl

private lemma mulVec_finset_sum_stab {m n : ℕ} {ι : Type*}
    (M : Matrix (Fin m) (Fin n) ℝ) (s : Finset ι) (v : ι → Fin n → ℝ) :
    M *ᵥ (∑ j ∈ s, v j) = ∑ j ∈ s, M *ᵥ v j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, mulVec_add, ih]

private lemma terminalRollout_tube_mem {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    {x : Fin nx → ℝ} (hx : x ∈ terminalPolytope cf bf) (k : ℕ)
    {d : ℕ → Fin nx → ℝ} (hd : ∀ j < k, d j ∈ unitInfBall nx) :
    let tc := terminalRolloutCandidate f σ (terminalPolytope cf bf) Kf x
    tc.ψx k + ∑ j ∈ Finset.range k, tc.Φx k j *ᵥ d j ∈ terminalPolytope cf bf := by
  let Xf := terminalPolytope cf bf
  let Acl := closedLoopTerminalMat f Kf
  let sigf := terminalSigma σ Xf Kf
  induction k with
  | zero => simpa [terminalRolloutCandidate] using hx
  | succ k ih =>
    have ihk := ih fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)
    have hsplit : (terminalRolloutCandidate f σ Xf Kf x).ψx (k + 1) +
        ∑ j ∈ Finset.range (k + 1),
          (terminalRolloutCandidate f σ Xf Kf x).Φx (k + 1) j *ᵥ d j =
        Acl *ᵥ ((terminalRolloutCandidate f σ Xf Kf x).ψx k +
          ∑ j ∈ Finset.range k, (terminalRolloutCandidate f σ Xf Kf x).Φx k j *ᵥ d j) +
        sigf *ᵥ d k := by
      simp only [terminalRolloutCandidate, Finset.sum_range_succ, Nat.lt_succ_self, ↓reduceIte,
        Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
      rw [pow_succ', ← mulVec_mulVec, mulVec_add, mulVec_finset_sum_stab]
      have hsum : (∑ j ∈ Finset.range k,
          (if j < k + 1 then Acl ^ (k - j) * sigf else 0) *ᵥ d j) =
          ∑ j ∈ Finset.range k,
            Acl *ᵥ ((if j < k then Acl ^ (k - 1 - j) * sigf else 0) *ᵥ d j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        simp only [Nat.lt_succ_of_lt hjk, hjk, ↓reduceIte]
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show k - j = k - 1 - j + 1 by omega]
      rw [hsum]; abel
    change (terminalRolloutCandidate f σ Xf Kf x).ψx (k + 1) +
      ∑ j ∈ Finset.range (k + 1),
        (terminalRolloutCandidate f σ Xf Kf x).Φx (k + 1) j *ᵥ d j ∈ Xf
    rw [hsplit]
    exact ((isTerminalRPISet_def f σ c b Xf Kf).mp hRPI).1 _ ihk (d k) (hd k (Nat.lt_succ_self k))

/-- Every state $x \in \mathcal{X}_{\mathrm{f}}$ admits `terminalRolloutCandidate` as a
nominal-anchored RMPC-feasible candidate for every horizon $T \in \mathbb{N}$. -/
theorem terminalRolloutCandidate_feasible {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} (T : ℕ)
    (hf0 : f (0, 0) = 0)
    (hadm : IsAdmissibleConstraintSet c b)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    {x : Fin nx → ℝ} (hx : x ∈ terminalPolytope cf bf) :
    IsAnchoredNominalRMPCFeasible f σ c b cf bf T x
      (terminalRolloutCandidate f σ (terminalPolytope cf bf) Kf x) := by
  let Xf := terminalPolytope cf bf
  let tc := terminalRolloutCandidate f σ Xf Kf x
  obtain ⟨_, hτf_nn, hτf_le⟩ := hRPI.isBounded_and_radius_bounds hadm.isBounded ⟨x, hx⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ ↦ hadm.zero_mem⟩
  · intro _ _; exact hf0.symm
  · simp [terminalRolloutCandidate]
  · rfl
  · intro j _
    simp [terminalRolloutCandidate, terminalSigma_def]
  · intro j _ k hjk _
    simp only [terminalRolloutCandidate, Nat.lt_succ_of_lt hjk, hjk, ↓reduceIte,
      Nat.add_sub_cancel]
    have hpow : closedLoopTerminalMat f Kf ^ (k - j) * terminalSigma σ Xf Kf =
        (terminalStateJac f + terminalInputJac f * Kf) *
          (closedLoopTerminalMat f Kf ^ (k - 1 - j) * terminalSigma σ Xf Kf) := by
      rw [← closedLoopTerminalMat_def, ← Matrix.mul_assoc, ← pow_succ',
        show k - j = k - 1 - j + 1 by omega]
    rw [hpow, Matrix.add_mul, Matrix.mul_assoc, terminalStateJac_def, terminalInputJac_def]
    rfl
  · intro k _
    simp only [terminalRolloutCandidate, Pi.zero_apply]
    rw [pow_succ', ← mulVec_mulVec, closedLoopTerminalMat_mulVec]
  · intro k _; rw [← forall_mem_constraintPolytope_iff_tightened]; intro p hp
    rw [mem_jointTube_iff] at hp; rcases hp with ⟨d, hd, hp1, hp2⟩
    have hdx_mem := terminalRollout_tube_mem hRPI hx k hd
    have hp1' : p.1 = tc.ψx k + ∑ j ∈ Finset.range k, tc.Φx k j *ᵥ d j := by
      simpa [tc, terminalRolloutCandidate] using hp1
    have hp2' : p.2 = Kf *ᵥ p.1 := by
      rw [hp2, hp1', mulVec_add, mulVec_finset_sum_stab]
      have hsum : (∑ j ∈ Finset.range k, tc.Φu k j *ᵥ d j) =
          ∑ j ∈ Finset.range k, Kf *ᵥ (tc.Φx k j *ᵥ d j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjk : j < k := Finset.mem_range.mp hj
          simp [tc, terminalRolloutCandidate, hjk, mulVec_mulVec]
      change 0 + Kf *ᵥ (closedLoopTerminalMat f Kf ^ k *ᵥ x) +
          ∑ j ∈ Finset.range k, tc.Φu k j *ᵥ d j = _
      rw [hsum]; simp [tc, terminalRolloutCandidate]
    have hp_eq : p = (p.1, Kf *ᵥ p.1) := Prod.ext rfl hp2'
    rw [hp_eq]
    exact hRPI.state_input_mem (hp1' ▸ hdx_mem)
  · rw [← forall_mem_terminalPolytope_iff_tightened]; intro y hy
    rw [mem_stateTube_iff] at hy; rcases hy with ⟨d, hd, rfl⟩
    simpa [tc, terminalRolloutCandidate] using terminalRollout_tube_mem hRPI hx T hd
  · intro k _
    change concatTubeInfNorm (tc.Φx k) (tc.Φu k) (tc.ψx k) (tc.ψu k) k ≤ terminalRadius Xf Kf
    rw [concatTubeInfNorm_le_iff _ _ _ _ k hτf_nn]; intro d hd
    have hdx_mem := terminalRollout_tube_mem hRPI hx k hd
    have hdu : tc.ψu k + ∑ j ∈ Finset.range k, tc.Φu k j *ᵥ d j =
        Kf *ᵥ (tc.ψx k + ∑ j ∈ Finset.range k, tc.Φx k j *ᵥ d j) := by
      rw [mulVec_add, mulVec_finset_sum_stab]
      have hsum : (∑ j ∈ Finset.range k, tc.Φu k j *ᵥ d j) =
          ∑ j ∈ Finset.range k, Kf *ᵥ (tc.Φx k j *ᵥ d j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjk : j < k := Finset.mem_range.mp hj
          simp [tc, terminalRolloutCandidate, hjk, mulVec_mulVec]
      rw [hsum]; simp [tc, terminalRolloutCandidate]
    rw [hdu]; exact hτf_le _ hdx_mem

/-- The terminal polytope $\mathcal{X}_{\mathrm{f}}$ is contained in `feasibleRegion`. -/
theorem terminalPolytope_subset_feasibleRegion {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} (T : ℕ)
    (hf0 : f (0, 0) = 0)
    (hadm : IsAdmissibleConstraintSet c b)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf) :
    terminalPolytope cf bf ⊆ feasibleRegion f σ c b cf bf T :=
  fun _ hx ↦ ⟨_, terminalRolloutCandidate_feasible T hf0 hadm hRPI hx⟩

/-- Under `IsTerminalLyapunovDecrease`, the cost of `terminalRolloutCandidate` is at most
`terminalCost P x` for every $x \in \mathbb{R}^{n_{\mathrm{x}}}$. -/
theorem terminalRolloutCandidate_cost_le {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ))
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    (hLyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf)
    (T : ℕ) (x : Fin nx → ℝ) :
    (terminalRolloutCandidate f σ Xf Kf x).cost Q R P T ≤ terminalCost P x := by
  let Acl := closedLoopTerminalMat f Kf
  have htele : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, stageCost Q R ((Acl ^ k) *ᵥ x) (Kf *ᵥ ((Acl ^ k) *ᵥ x))) +
        terminalCost P ((Acl ^ n) *ᵥ x) ≤ terminalCost P x := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ', ← mulVec_mulVec]
      linarith [hLyap.quadratic_le ((Acl ^ n) *ᵥ x)]
  simpa [RMPCCandidate.cost_def, rmpcCost_def, terminalRolloutCandidate] using htele T

/-- Local upper bound $V_T^\star(x) \le x^\top P x$ on the terminal polytope
$\mathcal{X}_{\mathrm{f}}$. -/
theorem optimalValue_le_terminalCost_on_terminalPolytope {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {Kf : Matrix (Fin nu) (Fin nx) ℝ} (T : ℕ)
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf)
    {x : Fin nx → ℝ} (hx : x ∈ terminalPolytope cf bf) :
    optimalValue f σ c b cf bf Q R P T x ≤ terminalCost P x :=
  (optimalValue_le_cost hQ hR hP
    (terminalRolloutCandidate_feasible T hsys.f_zero hadm hRPI hx)).trans
    (terminalRolloutCandidate_cost_le f σ (terminalPolytope cf bf) hLyap T x)

/-- Uniform upper bound $M \ge 0$ on `optimalValue` across the entire `feasibleRegion` when
$\mathcal{C}$ is compact and $\mathcal{X}_{\mathrm{f}} \times K_{\mathrm{f}}
\mathcal{X}_{\mathrm{f}} \subseteq \mathcal{C}$. -/
theorem exists_optimalValue_bddAbove_on_feasibleRegion {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Kf : Matrix (Fin nu) (Fin nx) ℝ} (T : ℕ)
    (hadm : IsAdmissibleConstraintSet c b)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ feasibleRegion f σ c b cf bf T,
        optimalValue f σ c b cf bf Q R P T x ≤ M := by
  obtain ⟨R_C, _hRC, hC_bound⟩ := hadm.exists_norm_bound
  let M : ℝ := (T : ℝ) * ((nx * matInfNorm Q + nu * matInfNorm R) * R_C ^ 2) +
    (nx * matInfNorm P) * R_C ^ 2
  have hQ_nn : 0 ≤ (nx : ℝ) * matInfNorm Q := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg _)
  have hR_nn : 0 ≤ (nu : ℝ) * matInfNorm R := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg _)
  have hP_nn : 0 ≤ (nx : ℝ) * matInfNorm P := mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg _)
  refine ⟨M, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨cand, hcand⟩ := mem_feasibleRegion_iff.mp hx
  obtain ⟨hstage, hψT⟩ := feasible_state_input_norms_le hC_bound hRPI hcand
  have hcost_le : cand.cost Q R P T ≤ M := by
    rw [RMPCCandidate.cost_def, rmpcCost_def, hcand.toLiteral.z_terminal, zero_add]
    have hs1 : (∑ k ∈ Finset.range T,
        stageCost Q R (cand.z k + cand.ψx k) (cand.v k + cand.ψu k)) ≤
        (T : ℝ) * ((nx * matInfNorm Q + nu * matInfNorm R) * R_C ^ 2) := by
      calc (∑ k ∈ Finset.range T, stageCost Q R (cand.z k + cand.ψx k) (cand.v k + cand.ψu k))
          ≤ ∑ _k ∈ Finset.range T, (nx * matInfNorm Q + nu * matInfNorm R) * R_C ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkT : k < T := Finset.mem_range.mp hk
            have hn2 := pow_le_pow_left₀ (norm_nonneg _) (hstage k hkT) 2
            exact (stageCost_le_mul_norm_sq Q R _ _).trans
              (mul_le_mul_of_nonneg_left hn2 (add_nonneg hQ_nn hR_nn))
        _ = _ := by simp
    have hs2 : terminalCost P (cand.ψx T) ≤ (nx * matInfNorm P) * R_C ^ 2 :=
      (terminalCost_le_mul_norm_sq P _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hψT 2) hP_nn)
    exact add_le_add hs1 hs2
  exact (optimalValue_le_cost hQ hR hP hcand).trans hcost_le

/-- Global quadratic upper bound $V_T^\star(x) \le c_2 \|x\|_\infty^2$ across all of
`feasibleRegion`, combining the local terminal upper bound on
$0 \in \mathrm{int}(\mathcal{X}_{\mathrm{f}})$ with the global uniform upper bound on
`feasibleRegion`. -/
theorem exists_global_quad_upper_bound_optimalValue {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ} {Kf : Matrix (Fin nu) (Fin nx) ℝ} (T : ℕ)
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hLyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ x ∈ feasibleRegion f σ c b cf bf T,
        optimalValue f σ c b cf bf Q R P T x ≤ c₂ * ‖x‖ ^ 2 := by
  obtain ⟨δ, hδ, hball⟩ := hXf.exists_closedBall_subset
  obtain ⟨M, hM, hbdd⟩ :=
    exists_optimalValue_bddAbove_on_feasibleRegion Q R P T hadm hQ hR hP hRPI
  let c_loc : ℝ := max ((nx : ℝ) * matInfNorm P) 1
  have hc_loc : 0 < c_loc := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hloc : ∀ x ∈ feasibleRegion f σ c b cf bf T, ‖x‖ ≤ δ →
      optimalValue f σ c b cf bf Q R P T x ≤ c_loc * ‖x‖ ^ 2 := by
    intro y _ hyδ
    have hxXf : y ∈ terminalPolytope cf bf :=
      hball (by simpa [Metric.mem_closedBall, dist_zero_right] using hyδ)
    have hV := optimalValue_le_terminalCost_on_terminalPolytope T hsys hadm hQ hR hP hRPI hLyap hxXf
    have hP_le : terminalCost P y ≤ c_loc * ‖y‖ ^ 2 :=
      (terminalCost_le_mul_norm_sq P y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    exact hV.trans hP_le
  obtain ⟨c₂, hc₂, _, hglob⟩ :=
    PaperLib.Dynamics.exists_pow_upper_bound_of_local_and_bddAbove
      two_ne_zero hδ hc_loc hM hloc hbdd
  exact ⟨c₂, hc₂, hglob⟩

end ValueBounds

end Papers.arxiv_2509_18760
