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

public import Papers.arxiv_2509_18760.Linearization
public import Papers.arxiv_2509_18760.Setup

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Disturbance Tubes, Polytopic Tightening, RMPC Problem, and Terminal Ingredients

Minkowski state/input/joint reachable tubes, exact variational characterization of
`concatTubeInfNorm`, exact $\ell_1$ support-function polytopic tightening equivalences,
finite-horizon RMPC feasibility predicates (`IsLiteralRMPCFeasible` and
`IsAnchoredNominalRMPCFeasible`), terminal RPI and Lyapunov decrease ingredients, and a
non-degenerate planar nonlinear witness for *Guaranteed Robust Nonlinear MPC via Disturbance
Feedback* (`arXiv:2509.18760v1`).

## Main declarations

- `Papers.arxiv_2509_18760.stateTube`, `Papers.arxiv_2509_18760.inputTube`,
  `Papers.arxiv_2509_18760.jointTube`, `Papers.arxiv_2509_18760.concatTubeInfNorm`,
  `Papers.arxiv_2509_18760.concatTubeInfNorm_le_iff`,
  `Papers.arxiv_2509_18760.forall_mem_constraintPolytope_iff_tightened`,
  `Papers.arxiv_2509_18760.terminalPolytope`,
  `Papers.arxiv_2509_18760.forall_mem_terminalPolytope_iff_tightened`.
- `Papers.arxiv_2509_18760.rmpcCost`, `Papers.arxiv_2509_18760.RMPCCandidate`,
  `Papers.arxiv_2509_18760.IsLiteralRMPCFeasible`,
  `Papers.arxiv_2509_18760.IsAnchoredNominalRMPCFeasible`.
- `Papers.arxiv_2509_18760.terminalStateJac`, `Papers.arxiv_2509_18760.terminalInputJac`,
  `Papers.arxiv_2509_18760.closedLoopTerminalMat`, `Papers.arxiv_2509_18760.terminalRadius`,
  `Papers.arxiv_2509_18760.terminalSigma`, `Papers.arxiv_2509_18760.IsTerminalRPISet`,
  `Papers.arxiv_2509_18760.IsTerminalLyapunovDecrease`,
  `Papers.arxiv_2509_18760.exists_nondegenerate_rmpc_witness`.

## Source correspondence

- §III-A & §III-B: `stateTube`, `inputTube`, `jointTube`, `concatTubeInfNorm`,
  `terminalPolytope`, `rmpcCost`, `RMPCCandidate`, `IsLiteralRMPCFeasible`,
  `IsAnchoredNominalRMPCFeasible`.
- §IV-A & §IV-B: `terminalStateJac`,
  `terminalInputJac`, `closedLoopTerminalMat`, `terminalRadius`, `terminalSigma`,
  `IsTerminalRPISet`, `IsTerminalLyapunovDecrease`.

## Formalization Notes

- Problem `\label{eq:nonlinear_sls}` constrains the tightened tubes around
  $(z_k + \psi_k^{\mathrm{x}}, v_k + \psi_k^{\mathrm{u}})$ to lie in $\mathcal{C}$, whereas
  applying Assumption 1 around the linearization point $(z_k, v_k)$ requires
  $(z_k, v_k) \in \mathcal{C}$. Both `IsLiteralRMPCFeasible` and
  `IsAnchoredNominalRMPCFeasible` are provided. See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace Papers.arxiv_2509_18760

/-! ## §III-A & §III-B Reachable Tubes, Tightening Equivalences, and RMPC Problem -/

section TubesAndRMPC

/-- State reachable tube
$\mathcal{R}_{\mathrm{x}}(z, \psi^{\mathrm{x}}, \Phi^{\mathrm{x}}_{(k)}) =
\{z + \psi^{\mathrm{x}}\} \oplus
  \bigoplus_{j=0}^{k-1} \Phi^{\mathrm{x}}_{k,j}\mathcal{B}^{n_{\mathrm{x}}}$. -/
def stateTube {nx : ℕ} (z ψx : Fin nx → ℝ)
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (k : ℕ) : Set (Fin nx → ℝ) :=
  {x | ∃ d : Fin k → Fin nx → ℝ, (∀ j : Fin k, d j ∈ unitInfBall nx) ∧
    x = z + ψx + ∑ j : Fin k, Φx j.val *ᵥ d j}

/-- Input reachable tube
$\mathcal{R}_{\mathrm{u}}(v, \psi^{\mathrm{u}}, \Phi^{\mathrm{u}}_{(k)}) =
\{v + \psi^{\mathrm{u}}\} \oplus
  \bigoplus_{j=0}^{k-1} \Phi^{\mathrm{u}}_{k,j}\mathcal{B}^{n_{\mathrm{x}}}$. -/
def inputTube {nx nu : ℕ} (v ψu : Fin nu → ℝ)
    (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (k : ℕ) : Set (Fin nu → ℝ) :=
  {u | ∃ d : Fin k → Fin nx → ℝ, (∀ j : Fin k, d j ∈ unitInfBall nx) ∧
    u = v + ψu + ∑ j : Fin k, Φu j.val *ᵥ d j}

/-- Joint state-input reachable tube parameterized by a shared disturbance sequence
$d_0, \dots, d_{k-1} \in \mathcal{B}^{n_{\mathrm{x}}}$. -/
def jointTube {nx nu : ℕ}
    (z ψx : Fin nx → ℝ) (v ψu : Fin nu → ℝ)
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (k : ℕ) : Set ((Fin nx → ℝ) × (Fin nu → ℝ)) :=
  {p | ∃ d : Fin k → Fin nx → ℝ, (∀ j : Fin k, d j ∈ unitInfBall nx) ∧
    p.1 = z + ψx + ∑ j : Fin k, Φx j.val *ᵥ d j ∧
    p.2 = v + ψu + ∑ j : Fin k, Φu j.val *ᵥ d j}

@[simp]
theorem mem_stateTube_iff {nx : ℕ} {z ψx : Fin nx → ℝ}
    {Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {k : ℕ} {x : Fin nx → ℝ} :
    x ∈ stateTube z ψx Φx k ↔
      ∃ d : ℕ → Fin nx → ℝ, (∀ j < k, d j ∈ unitInfBall nx) ∧
        x = z + ψx + ∑ j ∈ Finset.range k, Φx j *ᵥ d j := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun j ↦ if hj : j < k then d ⟨j, hj⟩ else 0, fun j hj ↦ ?_, ?_⟩
    · simp [hj, hd ⟨j, hj⟩]
    · congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.isLt]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun j ↦ d j.val, fun j ↦ hd j.val j.isLt, ?_⟩
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]

@[simp]
theorem mem_inputTube_iff {nx nu : ℕ} {v ψu : Fin nu → ℝ}
    {Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ} {k : ℕ} {u : Fin nu → ℝ} :
    u ∈ inputTube v ψu Φu k ↔
      ∃ d : ℕ → Fin nx → ℝ, (∀ j < k, d j ∈ unitInfBall nx) ∧
        u = v + ψu + ∑ j ∈ Finset.range k, Φu j *ᵥ d j := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun j ↦ if hj : j < k then d ⟨j, hj⟩ else 0, fun j hj ↦ ?_, ?_⟩
    · simp [hj, hd ⟨j, hj⟩]
    · congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.isLt]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun j ↦ d j.val, fun j ↦ hd j.val j.isLt, ?_⟩
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]

@[simp]
theorem mem_jointTube_iff {nx nu : ℕ}
    {z ψx : Fin nx → ℝ} {v ψu : Fin nu → ℝ}
    {Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {k : ℕ} {p : (Fin nx → ℝ) × (Fin nu → ℝ)} :
    p ∈ jointTube z ψx v ψu Φx Φu k ↔
      ∃ d : ℕ → Fin nx → ℝ, (∀ j < k, d j ∈ unitInfBall nx) ∧
        p.1 = z + ψx + ∑ j ∈ Finset.range k, Φx j *ᵥ d j ∧
        p.2 = v + ψu + ∑ j ∈ Finset.range k, Φu j *ᵥ d j := by
  constructor
  · rintro ⟨d, hd, h1, h2⟩
    refine ⟨fun j ↦ if hj : j < k then d ⟨j, hj⟩ else 0, fun j hj ↦ ?_, ?_, ?_⟩
    · simp [hj, hd ⟨j, hj⟩]
    · rw [h1, ← Fin.sum_univ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.isLt]
    · rw [h2, ← Fin.sum_univ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.isLt]
  · rintro ⟨d, hd, h1, h2⟩
    refine ⟨fun j ↦ d j.val, fun j ↦ hd j.val j.isLt, ?_, ?_⟩
    · rw [h1, ← Fin.sum_univ_eq_sum_range]
    · rw [h2, ← Fin.sum_univ_eq_sum_range]

theorem jointTube_center_mem {nx nu : ℕ}
    (z ψx : Fin nx → ℝ) (v ψu : Fin nu → ℝ)
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (k : ℕ) :
    (z + ψx, v + ψu) ∈ jointTube z ψx v ψu Φx Φu k := by
  rw [mem_jointTube_iff]
  refine ⟨fun _ ↦ 0, fun _ _ ↦ zero_mem_unitInfBall nx, by simp, by simp⟩

theorem jointTube_fst_mem_stateTube {nx nu : ℕ}
    {z ψx : Fin nx → ℝ} {v ψu : Fin nu → ℝ}
    {Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {k : ℕ} {p : (Fin nx → ℝ) × (Fin nu → ℝ)}
    (hp : p ∈ jointTube z ψx v ψu Φx Φu k) :
    p.1 ∈ stateTube z ψx Φx k := by
  rcases hp with ⟨d, hd, h1, _⟩
  exact ⟨d, hd, h1⟩

theorem jointTube_snd_mem_inputTube {nx nu : ℕ}
    {z ψx : Fin nx → ℝ} {v ψu : Fin nu → ℝ}
    {Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {k : ℕ} {p : (Fin nx → ℝ) × (Fin nu → ℝ)}
    (hp : p ∈ jointTube z ψx v ψu Φx Φu k) :
    p.2 ∈ inputTube v ψu Φu k := by
  rcases hp with ⟨d, hd, _, h2⟩
  exact ⟨d, hd, h2⟩

/-- Row-sum $\ell_\infty$ norm $\|[\Phi_{(k)}, \psi_k]\|_\infty$ of the horizontally concatenated
matrix built from $\Phi^{\mathrm{x}}_{k,j}$, $\Phi^{\mathrm{u}}_{k,j}$ ($0 \le j < k$) and
$(\psi^{\mathrm{x}}_k, \psi^{\mathrm{u}}_k)$. -/
def concatTubeInfNorm {nx nu : ℕ}
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (ψx : Fin nx → ℝ) (ψu : Fin nu → ℝ) (k : ℕ) : ℝ :=
  ((Finset.univ : Finset (Fin nx ⊕ Fin nu)).sup fun r ↦
    ‖Sum.elim ψx ψu r‖₊ + ∑ j ∈ Finset.range k, ∑ c : Fin nx, ‖Sum.elim (Φx j) (Φu j) r c‖₊ :
    ℝ≥0)

theorem concatTubeInfNorm_nonneg {nx nu : ℕ}
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (ψx : Fin nx → ℝ) (ψu : Fin nu → ℝ) (k : ℕ) :
    0 ≤ concatTubeInfNorm Φx Φu ψx ψu k :=
  NNReal.coe_nonneg _

theorem concatTubeInfNorm_row_le {nx nu : ℕ}
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (ψx : Fin nx → ℝ) (ψu : Fin nu → ℝ) (k : ℕ) (r : Fin nx ⊕ Fin nu) :
    |Sum.elim ψx ψu r| +
        ∑ j ∈ Finset.range k, ∑ c : Fin nx, |Sum.elim (Φx j) (Φu j) r c| ≤
      concatTubeInfNorm Φx Φu ψx ψu k := by
  have hle : ‖Sum.elim ψx ψu r‖₊ +
        ∑ j ∈ Finset.range k, ∑ c : Fin nx, ‖Sum.elim (Φx j) (Φu j) r c‖₊ ≤
      (Finset.univ : Finset (Fin nx ⊕ Fin nu)).sup fun r' ↦
        ‖Sum.elim ψx ψu r'‖₊ +
          ∑ j ∈ Finset.range k, ∑ c : Fin nx, ‖Sum.elim (Φx j) (Φu j) r' c‖₊ :=
    Finset.le_sup (f := fun r' ↦ ‖Sum.elim ψx ψu r'‖₊ +
      ∑ j ∈ Finset.range k, ∑ c : Fin nx, ‖Sum.elim (Φx j) (Φu j) r' c‖₊) (Finset.mem_univ r)
  have hcoe : ((‖Sum.elim ψx ψu r‖₊ +
        ∑ j ∈ Finset.range k, ∑ c : Fin nx, ‖Sum.elim (Φx j) (Φu j) r c‖₊ : ℝ≥0) : ℝ) ≤
      concatTubeInfNorm Φx Φu ψx ψu k := by
    exact_mod_cast hle
  simpa [NNReal.coe_add, NNReal.coe_sum, coe_nnNorm] using hcoe

@[simp]
theorem concatTubeInfNorm_zero {nx nu : ℕ}
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (ψx : Fin nx → ℝ) (ψu : Fin nu → ℝ) :
    concatTubeInfNorm Φx Φu ψx ψu 0 = ‖(ψx, ψu)‖ := by
  have hEq : concatTubeInfNorm Φx Φu ψx ψu 0 = ‖Sum.elim ψx ψu‖ := by
    simp only [concatTubeInfNorm, Finset.range_zero, Finset.sum_empty, add_zero]
    rw [Pi.norm_def]
  exact hEq.trans (norm_sumElim ψx ψu)

/-- Forward tube-radius bound: for any admissible disturbance realization
$d_j \in \mathcal{B}^{n_{\mathrm{x}}}$ ($j < k$), the deviation
$(\psi^{\mathrm{x}} + \sum_{j<k}\Phi^{\mathrm{x}}_j d_j,\;
\psi^{\mathrm{u}} + \sum_{j<k}\Phi^{\mathrm{u}}_j d_j)$ has $\ell_\infty$ norm at most
`concatTubeInfNorm Φx Φu ψx ψu k`. -/
theorem norm_tubeDeviation_le_concatTubeInfNorm {nx nu : ℕ}
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (ψx : Fin nx → ℝ) (ψu : Fin nu → ℝ) (k : ℕ)
    {d : ℕ → Fin nx → ℝ} (hd : ∀ j < k, d j ∈ unitInfBall nx) :
    ‖(ψx + ∑ j ∈ Finset.range k, Φx j *ᵥ d j,
        ψu + ∑ j ∈ Finset.range k, Φu j *ᵥ d j)‖ ≤
      concatTubeInfNorm Φx Φu ψx ψu k := by
  rw [← norm_sumElim, pi_norm_le_iff_of_nonneg (concatTubeInfNorm_nonneg _ _ _ _ _)]
  intro r
  rw [Real.norm_eq_abs]
  have hrow : Sum.elim (ψx + ∑ j ∈ Finset.range k, Φx j *ᵥ d j)
        (ψu + ∑ j ∈ Finset.range k, Φu j *ᵥ d j) r =
      Sum.elim ψx ψu r + ∑ j ∈ Finset.range k, ∑ c : Fin nx,
        Sum.elim (fun r' ↦ Φx j r') (fun r' ↦ Φu j r') r c * d j c := by
    cases r with
    | inl ix =>
      simp only [Sum.elim_inl, Pi.add_apply, Finset.sum_apply, mulVec, dotProduct]
    | inr iu =>
      simp only [Sum.elim_inr, Pi.add_apply, Finset.sum_apply, mulVec, dotProduct]
  rw [hrow]
  have habs_add :
      |Sum.elim ψx ψu r + ∑ j ∈ Finset.range k, ∑ c : Fin nx,
          Sum.elim (fun r' ↦ Φx j r') (fun r' ↦ Φu j r') r c * d j c| ≤
        |Sum.elim ψx ψu r| + ∑ j ∈ Finset.range k, ∑ c : Fin nx,
          |Sum.elim (Φx j) (Φu j) r c| := by
    refine (abs_add_le _ _).trans ?_
    refine add_le_add le_rfl ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j hj ↦ ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hdj : |d j c| ≤ 1 := mem_unitInfBall_iff.mp (hd j (Finset.mem_range.mp hj)) c
    have hcoef :
        Sum.elim (fun r' ↦ Φx j r') (fun r' ↦ Φu j r') r c = Sum.elim (Φx j) (Φu j) r c := by
      cases r <;> rfl
    rw [hcoef, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hdj
  exact habs_add.trans (concatTubeInfNorm_row_le Φx Φu ψx ψu k r)

/-- Exact variational characterization of `concatTubeInfNorm`: for $\tau \ge 0$,
`concatTubeInfNorm Φx Φu ψx ψu k ≤ τ` holds if and only if every disturbance sequence
$d_j \in \mathcal{B}^{n_{\mathrm{x}}}$ ($j < k$) yields a tube deviation of $\ell_\infty$ norm
at most $\tau$. -/
theorem concatTubeInfNorm_le_iff {nx nu : ℕ}
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (ψx : Fin nx → ℝ) (ψu : Fin nu → ℝ) (k : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    concatTubeInfNorm Φx Φu ψx ψu k ≤ τ ↔
      ∀ d : ℕ → Fin nx → ℝ, (∀ j < k, d j ∈ unitInfBall nx) →
        ‖(ψx + ∑ j ∈ Finset.range k, Φx j *ᵥ d j,
            ψu + ∑ j ∈ Finset.range k, Φu j *ᵥ d j)‖ ≤ τ := by
  constructor
  · intro hle d hd
    exact (norm_tubeDeviation_le_concatTubeInfNorm Φx Φu ψx ψu k hd).trans hle
  · intro hbound
    lift τ to ℝ≥0 using hτ
    rw [concatTubeInfNorm, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro r _
    let Φrow : ℕ → Fin nx → ℝ := fun j c ↦ Sum.elim (Φx j) (Φu j) r c
    let s : ℝ := if 0 ≤ Sum.elim ψx ψu r then 1 else -1
    let d : ℕ → Fin nx → ℝ := fun j c ↦ if 0 ≤ s * Φrow j c then 1 else -1
    have hd : ∀ j < k, d j ∈ unitInfBall nx := by
      intro j _
      rw [mem_unitInfBall_iff]
      intro c
      dsimp [d]
      split_ifs <;> simp
    have hcomp := hbound d hd
    rw [← norm_sumElim, pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg τ)] at hcomp
    have hr := hcomp r
    rw [Real.norm_eq_abs] at hr
    have hrow_eq :
        Sum.elim (ψx + ∑ j ∈ Finset.range k, Φx j *ᵥ d j)
            (ψu + ∑ j ∈ Finset.range k, Φu j *ᵥ d j) r =
          Sum.elim ψx ψu r + ∑ j ∈ Finset.range k, ∑ c : Fin nx, Φrow j c * d j c := by
      cases r with
      | inl ix =>
        simp only [Φrow, Sum.elim_inl, Pi.add_apply, Finset.sum_apply, mulVec, dotProduct]
        rfl
      | inr iu =>
        simp only [Φrow, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, mulVec, dotProduct]
        rfl
    rw [hrow_eq] at hr
    have hs_abs : |s| = 1 := by
      dsimp [s]
      split_ifs <;> norm_num
    have hs_psi : s * Sum.elim ψx ψu r = |Sum.elim ψx ψu r| := by
      dsimp [s]
      split_ifs with hp
      · rw [one_mul, abs_of_nonneg hp]
      · push Not at hp
        rw [neg_one_mul, abs_of_neg hp]
    have hs_phi : ∀ j c, s * (Φrow j c * d j c) = |Φrow j c| := by
      intro j c
      have hmul : s * (Φrow j c * d j c) = (s * Φrow j c) * d j c := by ring
      rw [hmul]
      dsimp [d]
      split_ifs with hp
      · rw [mul_one, ← abs_of_nonneg hp, abs_mul, hs_abs, one_mul]
      · push Not at hp
        rw [mul_neg_one, ← abs_of_neg hp, abs_mul, hs_abs, one_mul]
    have hsum_eq :
        s * (Sum.elim ψx ψu r + ∑ j ∈ Finset.range k, ∑ c : Fin nx, Φrow j c * d j c) =
          |Sum.elim ψx ψu r| + ∑ j ∈ Finset.range k, ∑ c : Fin nx, |Φrow j c| := by
      rw [mul_add, hs_psi, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ hs_phi j c
    have habs_val :
        |Sum.elim ψx ψu r| + ∑ j ∈ Finset.range k, ∑ c : Fin nx, |Φrow j c| ≤
          |Sum.elim ψx ψu r + ∑ j ∈ Finset.range k, ∑ c : Fin nx, Φrow j c * d j c| := by
      have hprod :
          |s * (Sum.elim ψx ψu r + ∑ j ∈ Finset.range k, ∑ c : Fin nx, Φrow j c * d j c)| =
            |Sum.elim ψx ψu r + ∑ j ∈ Finset.range k, ∑ c : Fin nx, Φrow j c * d j c| := by
        rw [abs_mul, hs_abs, one_mul]
      rw [← hprod, ← hsum_eq]
      exact le_abs_self _
    have hfinal : ((‖Sum.elim ψx ψu r‖₊ +
        ∑ j ∈ Finset.range k, ∑ c : Fin nx, ‖Φrow j c‖₊ : ℝ≥0) : ℝ) ≤ (τ : ℝ) := by
      simpa [NNReal.coe_add, NNReal.coe_sum, coe_nnNorm] using habs_val.trans hr
    exact_mod_cast hfinal

/-- Exact $\ell_1$ support-function tightening equivalence for polytopic state-input constraints:
every point in `jointTube z ψx v ψu Φx Φu k` lies in `constraintPolytope c b` if and only if
$\sum_{j=0}^{k-1} \|c_i^\top \Phi_{k,j}\|_1 + c_i^\top (z + \psi^{\mathrm{x}},\,
v + \psi^{\mathrm{u}}) + b_i \le 0$ for all $i$. -/
theorem forall_mem_constraintPolytope_iff_tightened {nx nu nc : ℕ}
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (z ψx : Fin nx → ℝ) (v ψu : Fin nu → ℝ)
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (k : ℕ) :
    (∀ p ∈ jointTube z ψx v ψu Φx Φu k, p ∈ constraintPolytope c b) ↔
      ∀ i : Fin nc,
        (∑ j ∈ Finset.range k,
          vecL1Norm (fun col ↦ ∑ r : Fin nx ⊕ Fin nu, c i r * Sum.elim (Φx j) (Φu j) r col)) +
        c i ⬝ᵥ Sum.elim (z + ψx) (v + ψu) + b i ≤ 0 := by
  have hdot_expand : ∀ (i : Fin nc) (d : ℕ → Fin nx → ℝ),
      c i ⬝ᵥ Sum.elim (z + ψx + ∑ j ∈ Finset.range k, Φx j *ᵥ d j)
          (v + ψu + ∑ j ∈ Finset.range k, Φu j *ᵥ d j) =
        c i ⬝ᵥ Sum.elim (z + ψx) (v + ψu) +
          ∑ j ∈ Finset.range k,
            (fun col ↦ ∑ r : Fin nx ⊕ Fin nu, c i r * Sum.elim (Φx j) (Φu j) r col) ⬝ᵥ d j := by
    intro i d
    rw [dotProduct]
    have hsplit : ∀ r : Fin nx ⊕ Fin nu,
        Sum.elim (z + ψx + ∑ j ∈ Finset.range k, Φx j *ᵥ d j)
          (v + ψu + ∑ j ∈ Finset.range k, Φu j *ᵥ d j) r =
          Sum.elim (z + ψx) (v + ψu) r +
            ∑ j ∈ Finset.range k, ∑ col : Fin nx,
              Sum.elim (fun r' ↦ Φx j r') (fun r' ↦ Φu j r') r col * d j col := by
      rintro (ix | iu) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, mulVec, dotProduct]
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [dotProduct, Finset.sum_mul, mul_assoc]
  constructor
  · intro h i
    let rowVec : ℕ → Fin nx → ℝ := fun j col ↦
      ∑ r : Fin nx ⊕ Fin nu, c i r * Sum.elim (Φx j) (Φu j) r col
    have hchoose : ∀ j : ℕ, ∃ dj ∈ unitInfBall nx, rowVec j ⬝ᵥ dj = vecL1Norm (rowVec j) :=
      fun j ↦ exists_mem_unitInfBall_dotProduct_eq_vecL1Norm (rowVec j)
    choose d hd_mem hd_eq using hchoose
    have hp_mem :
        (z + ψx + ∑ j ∈ Finset.range k, Φx j *ᵥ d j,
          v + ψu + ∑ j ∈ Finset.range k, Φu j *ᵥ d j) ∈
          jointTube z ψx v ψu Φx Φu k := by
      rw [mem_jointTube_iff]
      exact ⟨d, fun j _ ↦ hd_mem j, rfl, rfl⟩
    have hcon := h _ hp_mem i
    rw [hdot_expand] at hcon
    have hsum_eq :
        (∑ j ∈ Finset.range k, rowVec j ⬝ᵥ d j) =
          ∑ j ∈ Finset.range k, vecL1Norm (rowVec j) :=
      Finset.sum_congr rfl fun j _ ↦ hd_eq j
    change c i ⬝ᵥ Sum.elim (z + ψx) (v + ψu) +
        (∑ j ∈ Finset.range k, rowVec j ⬝ᵥ d j) + b i ≤ 0 at hcon
    rw [hsum_eq] at hcon
    dsimp [rowVec] at hcon
    linarith
  · intro h p hp i
    rw [mem_jointTube_iff] at hp
    rcases hp with ⟨d, hd, hp1, hp2⟩
    rw [hp1, hp2, hdot_expand]
    have hle :
        (∑ j ∈ Finset.range k,
            (fun col ↦ ∑ r : Fin nx ⊕ Fin nu, c i r * Sum.elim (Φx j) (Φu j) r col) ⬝ᵥ d j) ≤
          ∑ j ∈ Finset.range k,
            vecL1Norm (fun col ↦ ∑ r : Fin nx ⊕ Fin nu, c i r * Sum.elim (Φx j) (Φu j) r col) :=
      Finset.sum_le_sum fun j hj ↦
        dotProduct_le_vecL1Norm_of_mem_unitInfBall _ (hd j (Finset.mem_range.mp hj))
    linarith [h i]

/-- Polytopic terminal set
$\mathcal{X}_{\mathrm{f}} = \{x \in \mathbb{R}^{n_{\mathrm{x}}} \mid
c_{i,\mathrm{f}}^\top x + b_{i,\mathrm{f}} \le 0,\; i = 1, \dots, n_{\mathrm{f}}\}$. -/
def terminalPolytope {nx nf : ℕ}
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ) : Set (Fin nx → ℝ) :=
  {x | ∀ i : Fin nf, cf i ⬝ᵥ x + bf i ≤ 0}

@[simp, grind =]
theorem mem_terminalPolytope_iff {nx nf : ℕ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ} {x : Fin nx → ℝ} :
    x ∈ terminalPolytope cf bf ↔ ∀ i : Fin nf, cf i ⬝ᵥ x + bf i ≤ 0 :=
  Iff.rfl

theorem isClosed_terminalPolytope {nx nf : ℕ}
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ) :
    IsClosed (terminalPolytope cf bf) := by
  have hEq : terminalPolytope cf bf =
      ⋂ i : Fin nf, {x : Fin nx → ℝ | cf i ⬝ᵥ x + bf i ≤ 0} := by
    ext x
    simp [terminalPolytope]
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  have hcont : Continuous (fun x : Fin nx → ℝ ↦ (∑ j : Fin nx, cf i j * x j) + bf i) :=
    (continuous_finsetSum _ fun j _ ↦ Continuous.mul continuous_const (continuous_apply j)).add
      continuous_const
  simpa [dotProduct] using hcont

theorem convex_terminalPolytope {nx nf : ℕ}
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ) :
    Convex ℝ (terminalPolytope cf bf) := by
  intro x hx y hy a₁ a₂ ha₁ ha₂ ha12 i
  change cf i ⬝ᵥ (a₁ • x + a₂ • y) + bf i ≤ 0
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hx' := mul_le_mul_of_nonneg_left (hx i) ha₁
  have hy' := mul_le_mul_of_nonneg_left (hy i) ha₂
  calc
    a₁ * (cf i ⬝ᵥ x) + a₂ * (cf i ⬝ᵥ y) + bf i
      = a₁ * (cf i ⬝ᵥ x) + a₂ * (cf i ⬝ᵥ y) + (a₁ + a₂) * bf i := by rw [ha12, one_mul]
    _ = a₁ * (cf i ⬝ᵥ x + bf i) + a₂ * (cf i ⬝ᵥ y + bf i) := by ring
    _ ≤ a₁ * 0 + a₂ * 0 := add_le_add hx' hy'
    _ = 0 := by ring

/-- Terminal-set interior assumption $0 \in \mathrm{int}(\mathcal{X}_{\mathrm{f}})$. -/
def IsOriginInteriorTerminalSet {nx nf : ℕ}
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ) : Prop :=
  (0 : Fin nx → ℝ) ∈ interior (terminalPolytope cf bf)

theorem IsOriginInteriorTerminalSet.zero_mem {nx nf : ℕ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (h : IsOriginInteriorTerminalSet cf bf) :
    (0 : Fin nx → ℝ) ∈ terminalPolytope cf bf :=
  interior_subset h

theorem IsOriginInteriorTerminalSet.exists_closedBall_subset {nx nf : ℕ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (h : IsOriginInteriorTerminalSet cf bf) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall (0 : Fin nx → ℝ) δ ⊆ terminalPolytope cf bf := by
  rw [IsOriginInteriorTerminalSet, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h
  rcases h with ⟨ε, hε, hsub⟩
  refine ⟨ε / 2, half_pos hε, fun x hx ↦ hsub ?_⟩
  rw [Metric.mem_ball]
  exact (Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hε)

/-- Exact $\ell_1$ support-function tightening equivalence for the terminal polytope
$\mathcal{X}_{\mathrm{f}}$ around $z_T = 0$: every point in
`stateTube 0 (ψx T) (Φx T) T` lies in `terminalPolytope cf bf` if and only if
$\sum_{j=0}^{T-1} \|c_{i,\mathrm{f}}^\top \Phi^{\mathrm{x}}_{T,j}\|_1 + c_{i,\mathrm{f}}^\top
\psi^{\mathrm{x}}_T + b_{i,\mathrm{f}} \le 0$ for all $i$. -/
theorem forall_mem_terminalPolytope_iff_tightened {nx nf : ℕ}
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (ψxT : Fin nx → ℝ) (ΦxT : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ) :
    (∀ x ∈ stateTube 0 ψxT ΦxT T, x ∈ terminalPolytope cf bf) ↔
      ∀ i : Fin nf,
        (∑ j ∈ Finset.range T, vecL1Norm (fun col ↦ ∑ r : Fin nx, cf i r * ΦxT j r col)) +
          cf i ⬝ᵥ ψxT + bf i ≤ 0 := by
  have hdot_expand : ∀ (i : Fin nf) (d : ℕ → Fin nx → ℝ),
      cf i ⬝ᵥ (0 + ψxT + ∑ j ∈ Finset.range T, ΦxT j *ᵥ d j) =
        cf i ⬝ᵥ ψxT +
          ∑ j ∈ Finset.range T, (fun col ↦ ∑ r : Fin nx, cf i r * ΦxT j r col) ⬝ᵥ d j := by
    intro i d
    rw [zero_add, dotProduct_add, dotProduct]
    congr 1
    simp only [Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul, mul_assoc]
  constructor
  · intro h i
    let rowVec : ℕ → Fin nx → ℝ := fun j col ↦ ∑ r : Fin nx, cf i r * ΦxT j r col
    have hchoose : ∀ j : ℕ, ∃ dj ∈ unitInfBall nx, rowVec j ⬝ᵥ dj = vecL1Norm (rowVec j) :=
      fun j ↦ exists_mem_unitInfBall_dotProduct_eq_vecL1Norm (rowVec j)
    choose d hd_mem hd_eq using hchoose
    have hx_mem : (0 + ψxT + ∑ j ∈ Finset.range T, ΦxT j *ᵥ d j) ∈ stateTube 0 ψxT ΦxT T := by
      rw [mem_stateTube_iff]
      exact ⟨d, fun j _ ↦ hd_mem j, rfl⟩
    have hcon := h _ hx_mem i
    rw [hdot_expand] at hcon
    have hsum_eq :
        (∑ j ∈ Finset.range T, rowVec j ⬝ᵥ d j) =
          ∑ j ∈ Finset.range T, vecL1Norm (rowVec j) :=
      Finset.sum_congr rfl fun j _ ↦ hd_eq j
    change cf i ⬝ᵥ ψxT + (∑ j ∈ Finset.range T, rowVec j ⬝ᵥ d j) + bf i ≤ 0 at hcon
    rw [hsum_eq] at hcon
    dsimp [rowVec] at hcon
    linarith
  · intro h x hx i
    rw [mem_stateTube_iff] at hx
    rcases hx with ⟨d, hd, rfl⟩
    rw [hdot_expand]
    have hle :
        (∑ j ∈ Finset.range T, (fun col ↦ ∑ r : Fin nx, cf i r * ΦxT j r col) ⬝ᵥ d j) ≤
          ∑ j ∈ Finset.range T,
            vecL1Norm (fun col ↦ ∑ r : Fin nx, cf i r * ΦxT j r col) :=
      Finset.sum_le_sum fun j hj ↦
        dotProduct_le_vecL1Norm_of_mem_unitInfBall _ (hd j (Finset.mem_range.mp hj))
    linarith [h i]

/-- Finite-horizon RMPC objective
$J_T(\mathbf{z}, \mathbf{v}, \bm{\psi}, \bm{\Phi}) =
\sum_{k=0}^{T-1} \ell(z_k + \psi_k^{\mathrm{x}},\, v_k + \psi_k^{\mathrm{u}}) +
\ell_{\mathrm{f}}(z_T + \psi_T^{\mathrm{x}})$. -/
def rmpcCost {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (ψx : ℕ → Fin nx → ℝ) (ψu : ℕ → Fin nu → ℝ) : ℝ :=
  (∑ k ∈ Finset.range T, stageCost Q R (z k + ψx k) (v k + ψu k)) +
    terminalCost P (z T + ψx T)

theorem rmpcCost_def {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (ψx : ℕ → Fin nx → ℝ) (ψu : ℕ → Fin nu → ℝ) :
    rmpcCost Q R P T z v ψx ψu =
      (∑ k ∈ Finset.range T, stageCost Q R (z k + ψx k) (v k + ψu k)) +
        terminalCost P (z T + ψx T) :=
  rfl

theorem rmpcCost_nonneg {nx nu : ℕ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef) (T : ℕ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (ψx : ℕ → Fin nx → ℝ) (ψu : ℕ → Fin nu → ℝ) :
    0 ≤ rmpcCost Q R P T z v ψx ψu :=
  add_nonneg
    (Finset.sum_nonneg fun k _ ↦ stageCost_nonneg hQ hR (z k + ψx k) (v k + ψu k))
    (terminalCost_nonneg hP (z T + ψx T))

/-- Decision variables $(\mathbf{z}, \mathbf{v}, \bm{\psi}^{\mathrm{x}}, \bm{\psi}^{\mathrm{u}},
\bm{\Phi}^{\mathrm{x}}, \bm{\Phi}^{\mathrm{u}}, \bm{\tau})$ of the finite-horizon RMPC
optimization problem. -/
@[ext]
structure RMPCCandidate (nx nu : ℕ) where
  /-- Nominal state sequence $z_k \in \mathbb{R}^{n_{\mathrm{x}}}$. -/
  z : ℕ → Fin nx → ℝ
  /-- Nominal input sequence $v_k \in \mathbb{R}^{n_{\mathrm{u}}}$. -/
  v : ℕ → Fin nu → ℝ
  /-- Auxiliary state deviation trajectory $\psi_k^{\mathrm{x}} \in \mathbb{R}^{n_{\mathrm{x}}}$. -/
  ψx : ℕ → Fin nx → ℝ
  /-- Auxiliary input deviation trajectory $\psi_k^{\mathrm{u}} \in \mathbb{R}^{n_{\mathrm{u}}}$. -/
  ψu : ℕ → Fin nu → ℝ
  /-- Closed-loop state disturbance-response blocks $\Phi_{k,j}^{\mathrm{x}}$. -/
  Φx : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ
  /-- Closed-loop input disturbance-response blocks $\Phi_{k,j}^{\mathrm{u}}$. -/
  Φu : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ
  /-- Linearization error tube radii $\tau_k \in \mathbb{R}$. -/
  τ : ℕ → ℝ

/-- Objective evaluation of an `RMPCCandidate`. -/
def RMPCCandidate.cost {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ) (cand : RMPCCandidate nx nu) : ℝ :=
  rmpcCost Q R P T cand.z cand.v cand.ψx cand.ψu

/-- Exact literal feasibility of the finite-horizon RMPC problem at current state $x_t$. -/
def IsLiteralRMPCFeasible {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (T : ℕ) (xt : Fin nx → ℝ) (cand : RMPCCandidate nx nu) : Prop :=
  IsNominalTrajectory f T cand.z cand.v ∧
  cand.ψx 0 = xt - cand.z 0 ∧
  cand.z T = 0 ∧
  (∀ j < T, cand.Φx (j + 1) j = Matrix.diagonal (σ (cand.z j) (cand.v j) (cand.τ j))) ∧
  (∀ j < T, ∀ k, j < k → k < T →
    cand.Φx (k + 1) j =
      stateJacobian f (cand.z k) (cand.v k) * cand.Φx k j +
        inputJacobian f (cand.z k) (cand.v k) * cand.Φu k j) ∧
  (∀ k < T, cand.ψx (k + 1) = ltvStep f (cand.z k) (cand.v k) (cand.ψx k) (cand.ψu k)) ∧
  (∀ k < T, ∀ i : Fin nc,
    (∑ j ∈ Finset.range k,
      vecL1Norm (fun col ↦ ∑ r : Fin nx ⊕ Fin nu,
        c i r * Sum.elim (cand.Φx k j) (cand.Φu k j) r col)) +
      c i ⬝ᵥ Sum.elim (cand.z k + cand.ψx k) (cand.v k + cand.ψu k) + b i ≤ 0) ∧
  (∀ i : Fin nf,
    (∑ j ∈ Finset.range T,
      vecL1Norm (fun col ↦ ∑ r : Fin nx, cf i r * cand.Φx T j r col)) +
      cf i ⬝ᵥ cand.ψx T + bf i ≤ 0) ∧
  (∀ k < T, concatTubeInfNorm (cand.Φx k) (cand.Φu k) (cand.ψx k) (cand.ψu k) k ≤ cand.τ k)

/-- Nominal-anchored RMPC feasibility, additionally requiring $(z_k, v_k) \in \mathcal{C}$ for
every $k < T$ so that the linearization error overbound around $(z_k, v_k)$ applies. -/
def IsAnchoredNominalRMPCFeasible {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (T : ℕ) (xt : Fin nx → ℝ) (cand : RMPCCandidate nx nu) : Prop :=
  IsLiteralRMPCFeasible f σ c b cf bf T xt cand ∧
    ∀ k < T, (cand.z k, cand.v k) ∈ constraintPolytope c b

theorem IsAnchoredNominalRMPCFeasible.toLiteral {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt cand) :
    IsLiteralRMPCFeasible f σ c b cf bf T xt cand :=
  h.1

theorem IsLiteralRMPCFeasible.jointTube_subset_constraintPolytope {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) {k : ℕ} (hk : k < T) :
    ∀ p ∈ jointTube (cand.z k) (cand.ψx k) (cand.v k) (cand.ψu k)
        (cand.Φx k) (cand.Φu k) k,
      p ∈ constraintPolytope c b :=
  (forall_mem_constraintPolytope_iff_tightened c b (cand.z k) (cand.ψx k)
    (cand.v k) (cand.ψu k) (cand.Φx k) (cand.Φu k) k).mpr (h.2.2.2.2.2.2.1 k hk)

theorem IsLiteralRMPCFeasible.stateTube_terminal_subset {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) :
    ∀ x ∈ stateTube 0 (cand.ψx T) (cand.Φx T) T, x ∈ terminalPolytope cf bf :=
  (forall_mem_terminalPolytope_iff_tightened cf bf (cand.ψx T) (cand.Φx T) T).mpr
    h.2.2.2.2.2.2.2.1

theorem IsLiteralRMPCFeasible.tau_nonneg {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) {k : ℕ} (hk : k < T) :
    0 ≤ cand.τ k :=
  (concatTubeInfNorm_nonneg _ _ _ _ _).trans (h.2.2.2.2.2.2.2.2 k hk)

theorem IsLiteralRMPCFeasible.head_mem_constraintPolytope {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} (hT : 0 < T) {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) :
    (xt, cand.v 0 + cand.ψu 0) ∈ constraintPolytope c b := by
  have hp := jointTube_center_mem (cand.z 0) (cand.ψx 0) (cand.v 0) (cand.ψu 0)
    (cand.Φx 0) (cand.Φu 0) 0
  have hmem := h.jointTube_subset_constraintPolytope hT _ hp
  have hz : cand.z 0 + cand.ψx 0 = xt := by
    rw [h.2.1]
    abel
  simpa [hz] using hmem

end TubesAndRMPC

/-! ## §IV Terminal RPI Set, Terminal Error Radius, and Lyapunov Decrease -/

section TerminalIngredients

/-- Terminal state Jacobian $A_{\mathrm{f}} = A(0, 0)$. -/
noncomputable def terminalStateJac {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)) : Matrix (Fin nx) (Fin nx) ℝ :=
  stateJacobian f 0 0

/-- Terminal input Jacobian $B_{\mathrm{f}} = B(0, 0)$. -/
noncomputable def terminalInputJac {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)) : Matrix (Fin nx) (Fin nu) ℝ :=
  inputJacobian f 0 0

/-- Closed-loop terminal linear matrix
$A_{\mathrm{cl}} = A_{\mathrm{f}} + B_{\mathrm{f}} K_{\mathrm{f}}$. -/
noncomputable def closedLoopTerminalMat {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (Kf : Matrix (Fin nu) (Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  terminalStateJac f + terminalInputJac f * Kf

theorem closedLoopTerminalMat_mulVec {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (Kf : Matrix (Fin nu) (Fin nx) ℝ) (dx : Fin nx → ℝ) :
    closedLoopTerminalMat f Kf *ᵥ dx = ltvStep f 0 0 dx (Kf *ᵥ dx) := by
  rw [closedLoopTerminalMat, terminalStateJac, terminalInputJac, ltvStep_def, add_mulVec,
    mulVec_mulVec]

/-- Terminal linearization radius $\tau_{\mathrm{f}} = \sup_{\Delta x \in \mathcal{X}_{\mathrm{f}}}
\|(\Delta x, K_{\mathrm{f}} \Delta x)\|_\infty$. -/
noncomputable def terminalRadius {nx nu : ℕ}
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  sSup ((fun dx ↦ ‖(dx, Kf *ᵥ dx)‖) '' Xf)

/-- Terminal error bound diagonal matrix
$\Sigma_{\mathrm{f}} = \mathrm{diag}(\sigma(0, 0, \tau_{\mathrm{f}}))$. -/
noncomputable def terminalSigma {nx nu : ℕ}
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.diagonal (σ 0 0 (terminalRadius Xf Kf))

/-- Terminal robust positive invariance (RPI) and constraint satisfaction condition:
$A_{\mathrm{cl}}\mathcal{X}_{\mathrm{f}} \oplus \Sigma_{\mathrm{f}}\mathcal{B}^{n_{\mathrm{x}}}
\subseteq \mathcal{X}_{\mathrm{f}}$ and $\mathcal{X}_{\mathrm{f}} \times K_{\mathrm{f}}
\mathcal{X}_{\mathrm{f}} \subseteq \mathcal{C}$. -/
def IsTerminalRPISet {nx nu nc : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  (∀ x ∈ Xf, ∀ d ∈ unitInfBall nx,
    closedLoopTerminalMat f Kf *ᵥ x + terminalSigma σ Xf Kf *ᵥ d ∈ Xf) ∧
  (∀ x ∈ Xf, ∀ y ∈ Xf, (x, Kf *ᵥ y) ∈ constraintPolytope c b)

theorem IsTerminalRPISet.state_input_mem {nx nu nc : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {Xf : Set (Fin nx → ℝ)} {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    (h : IsTerminalRPISet f σ c b Xf Kf) {x : Fin nx → ℝ} (hx : x ∈ Xf) :
    (x, Kf *ᵥ x) ∈ constraintPolytope c b :=
  h.2 x hx x hx

/-- If $\mathcal{C}$ is compact (in fact bounded) and nonempty terminal set
$\mathcal{X}_{\mathrm{f}}$ satisfies $\mathcal{X}_{\mathrm{f}} \times K_{\mathrm{f}}
\mathcal{X}_{\mathrm{f}} \subseteq \mathcal{C}$, then $\mathcal{X}_{\mathrm{f}}$ is bounded,
$\tau_{\mathrm{f}} \ge 0$, and $\|(dx, K_{\mathrm{f}} dx)\|_\infty \le \tau_{\mathrm{f}}$ for every
$dx \in \mathcal{X}_{\mathrm{f}}$. -/
theorem IsTerminalRPISet.isBounded_and_radius_bounds {nx nu nc : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {Xf : Set (Fin nx → ℝ)} {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    (hC : Bornology.IsBounded (constraintPolytope c b))
    (hRPI : IsTerminalRPISet f σ c b Xf Kf) (hne : Xf.Nonempty) :
    Bornology.IsBounded Xf ∧ 0 ≤ terminalRadius Xf Kf ∧
      ∀ dx ∈ Xf, ‖(dx, Kf *ᵥ dx)‖ ≤ terminalRadius Xf Kf := by
  obtain ⟨R, hR⟩ := hC.subset_closedBall (0, 0)
  have hsub : ∀ dx ∈ Xf, ‖(dx, Kf *ᵥ dx)‖ ≤ R := by
    intro dx hdx
    have hmem : (dx, Kf *ᵥ dx) ∈ constraintPolytope c b := hRPI.state_input_mem hdx
    have hball : dist (dx, Kf *ᵥ dx) (0, 0) ≤ R := Metric.mem_closedBall.mp (hR hmem)
    simpa [dist_eq_norm] using hball
  have hXf_bdd : Bornology.IsBounded Xf := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin nx → ℝ)]
    refine ⟨R, fun dx hdx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_left ‖dx‖ ‖Kf *ᵥ dx‖).trans (hsub dx hdx)
  have hBdd : BddAbove ((fun dx ↦ ‖(dx, Kf *ᵥ dx)‖) '' Xf) := by
    refine ⟨R, ?_⟩
    rintro r ⟨dx, hdx, rfl⟩
    exact hsub dx hdx
  have hle : ∀ dx ∈ Xf, ‖(dx, Kf *ᵥ dx)‖ ≤ terminalRadius Xf Kf :=
    fun dx hdx ↦ le_csSup hBdd ⟨dx, hdx, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨hXf_bdd, (norm_nonneg _).trans (hle x₀ hx₀), hle⟩

/-- Terminal Lyapunov decrease matrix inequality
$A_{\mathrm{cl}}^\top P A_{\mathrm{cl}} - P + Q + K_{\mathrm{f}}^\top R K_{\mathrm{f}} \preceq 0$,
expressed as positive semidefiniteness of $P - (A_{\mathrm{cl}}^\top P A_{\mathrm{cl}} + Q +
K_{\mathrm{f}}^\top R K_{\mathrm{f}})$. -/
def IsTerminalLyapunovDecrease {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (Kf : Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  (P - (Aclᵀ * P * Acl + Q + Kfᵀ * R * Kf)).PosSemidef

theorem isTerminalLyapunovDecrease_iff_quadratic_le {nx nu : ℕ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ}
    {Acl : Matrix (Fin nx) (Fin nx) ℝ} {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    (hH : (P - (Aclᵀ * P * Acl + Q + Kfᵀ * R * Kf)).IsHermitian) :
    IsTerminalLyapunovDecrease Q R P Acl Kf ↔
      ∀ x : Fin nx → ℝ,
        terminalCost P (Acl *ᵥ x) - terminalCost P x + stageCost Q R x (Kf *ᵥ x) ≤ 0 := by
  have hquad : ∀ x : Fin nx → ℝ,
      x ⬝ᵥ ((P - (Aclᵀ * P * Acl + Q + Kfᵀ * R * Kf)) *ᵥ x) =
        terminalCost P x - (terminalCost P (Acl *ᵥ x) + stageCost Q R x (Kf *ᵥ x)) := by
    intro x
    rw [terminalCost_def, terminalCost_def, stageCost_def]
    simp only [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add]
    have h1' : x ⬝ᵥ ((Aclᵀ * (P * Acl)) *ᵥ x) = (Acl *ᵥ x) ⬝ᵥ ((P * Acl) *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have h2' : x ⬝ᵥ ((Kfᵀ * (R * Kf)) *ᵥ x) = (Kf *ᵥ x) ⬝ᵥ ((R * Kf) *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have h1'' : (Acl *ᵥ x) ⬝ᵥ ((P * Acl) *ᵥ x) = (Acl *ᵥ x) ⬝ᵥ (P *ᵥ (Acl *ᵥ x)) := by
      rw [mulVec_mulVec]
    have h2'' : (Kf *ᵥ x) ⬝ᵥ ((R * Kf) *ᵥ x) = (Kf *ᵥ x) ⬝ᵥ (R *ᵥ (Kf *ᵥ x)) := by
      rw [mulVec_mulVec]
    rw [Matrix.mul_assoc Aclᵀ P Acl, Matrix.mul_assoc Kfᵀ R Kf, h1', h1'', h2', h2'']
    ring
  rw [IsTerminalLyapunovDecrease, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hnonneg⟩ x
    have hx : 0 ≤ x ⬝ᵥ ((P - (Aclᵀ * P * Acl + Q + Kfᵀ * R * Kf)) *ᵥ x) := by
      simpa using hnonneg x
    linarith [hquad x]
  · intro hle
    refine ⟨hH, fun x ↦ ?_⟩
    simpa only [star_trivial] using (show 0 ≤ x ⬝ᵥ ((P - (Aclᵀ * P * Acl + Q + Kfᵀ * R * Kf)) *ᵥ x)
      by linarith [hquad x, hle x])

/-- One-step terminal quadratic Lyapunov inequality: for every $x$,
$(A_{\mathrm{cl}} x)^\top P (A_{\mathrm{cl}} x) - x^\top P x + \ell(x, K_{\mathrm{f}} x) \le 0$. -/
theorem IsTerminalLyapunovDecrease.quadratic_le {nx nu : ℕ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {P : Matrix (Fin nx) (Fin nx) ℝ}
    {Acl : Matrix (Fin nx) (Fin nx) ℝ} {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    (h : IsTerminalLyapunovDecrease Q R P Acl Kf) (x : Fin nx → ℝ) :
    terminalCost P (Acl *ᵥ x) - terminalCost P x + stageCost Q R x (Kf *ᵥ x) ≤ 0 :=
  (isTerminalLyapunovDecrease_iff_quadratic_le h.isHermitian).mp h x

theorem concatTubeInfNorm_def {nx nu : ℕ}
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (ψx : Fin nx → ℝ) (ψu : Fin nu → ℝ) (k : ℕ) :
    concatTubeInfNorm Φx Φu ψx ψu k =
      ((Finset.univ : Finset (Fin nx ⊕ Fin nu)).sup fun r ↦
        ‖Sum.elim ψx ψu r‖₊ +
          ∑ j ∈ Finset.range k, ∑ c : Fin nx, ‖Sum.elim (Φx j) (Φu j) r c‖₊ : ℝ≥0) :=
  rfl

theorem terminalPolytope_def {nx nf : ℕ}
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ) :
    terminalPolytope cf bf = {x | ∀ i : Fin nf, cf i ⬝ᵥ x + bf i ≤ 0} :=
  rfl

theorem isOriginInteriorTerminalSet_def {nx nf : ℕ}
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ) :
    IsOriginInteriorTerminalSet cf bf ↔ (0 : Fin nx → ℝ) ∈ interior (terminalPolytope cf bf) :=
  Iff.rfl

theorem RMPCCandidate.cost_def {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ) (cand : RMPCCandidate nx nu) :
    cand.cost Q R P T = rmpcCost Q R P T cand.z cand.v cand.ψx cand.ψu :=
  rfl

theorem isLiteralRMPCFeasible_def {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (T : ℕ) (xt : Fin nx → ℝ) (cand : RMPCCandidate nx nu) :
    IsLiteralRMPCFeasible f σ c b cf bf T xt cand ↔
      IsNominalTrajectory f T cand.z cand.v ∧
      cand.ψx 0 = xt - cand.z 0 ∧
      cand.z T = 0 ∧
      (∀ j < T, cand.Φx (j + 1) j = Matrix.diagonal (σ (cand.z j) (cand.v j) (cand.τ j))) ∧
      (∀ j < T, ∀ k, j < k → k < T →
        cand.Φx (k + 1) j =
          stateJacobian f (cand.z k) (cand.v k) * cand.Φx k j +
            inputJacobian f (cand.z k) (cand.v k) * cand.Φu k j) ∧
      (∀ k < T, cand.ψx (k + 1) = ltvStep f (cand.z k) (cand.v k) (cand.ψx k) (cand.ψu k)) ∧
      (∀ k < T, ∀ i : Fin nc,
        (∑ j ∈ Finset.range k,
          vecL1Norm (fun col ↦ ∑ r : Fin nx ⊕ Fin nu,
            c i r * Sum.elim (cand.Φx k j) (cand.Φu k j) r col)) +
          c i ⬝ᵥ Sum.elim (cand.z k + cand.ψx k) (cand.v k + cand.ψu k) + b i ≤ 0) ∧
      (∀ i : Fin nf,
        (∑ j ∈ Finset.range T,
          vecL1Norm (fun col ↦ ∑ r : Fin nx, cf i r * cand.Φx T j r col)) +
          cf i ⬝ᵥ cand.ψx T + bf i ≤ 0) ∧
      (∀ k < T, concatTubeInfNorm (cand.Φx k) (cand.Φu k) (cand.ψx k) (cand.ψu k) k ≤ cand.τ k) :=
  Iff.rfl

theorem isAnchoredNominalRMPCFeasible_def {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (T : ℕ) (xt : Fin nx → ℝ) (cand : RMPCCandidate nx nu) :
    IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt cand ↔
      IsLiteralRMPCFeasible f σ c b cf bf T xt cand ∧
        ∀ k < T, (cand.z k, cand.v k) ∈ constraintPolytope c b :=
  Iff.rfl

theorem terminalStateJac_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)) :
    terminalStateJac f = stateJacobian f 0 0 :=
  rfl

theorem terminalInputJac_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)) :
    terminalInputJac f = inputJacobian f 0 0 :=
  rfl

theorem closedLoopTerminalMat_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (Kf : Matrix (Fin nu) (Fin nx) ℝ) :
    closedLoopTerminalMat f Kf = terminalStateJac f + terminalInputJac f * Kf :=
  rfl

theorem terminalRadius_def {nx nu : ℕ}
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ) :
    terminalRadius Xf Kf = sSup ((fun dx ↦ ‖(dx, Kf *ᵥ dx)‖) '' Xf) :=
  rfl

theorem terminalSigma_def {nx nu : ℕ}
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ) :
    terminalSigma σ Xf Kf = Matrix.diagonal (σ 0 0 (terminalRadius Xf Kf)) :=
  rfl

theorem isTerminalRPISet_def {nx nu nc : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ) :
    IsTerminalRPISet f σ c b Xf Kf ↔
      (∀ x ∈ Xf, ∀ d ∈ unitInfBall nx,
        closedLoopTerminalMat f Kf *ᵥ x + terminalSigma σ Xf Kf *ᵥ d ∈ Xf) ∧
      (∀ x ∈ Xf, ∀ y ∈ Xf, (x, Kf *ᵥ y) ∈ constraintPolytope c b) :=
  Iff.rfl

theorem isTerminalLyapunovDecrease_def {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (Kf : Matrix (Fin nu) (Fin nx) ℝ) :
    IsTerminalLyapunovDecrease Q R P Acl Kf ↔
      (P - (Aclᵀ * P * Acl + Q + Kfᵀ * R * Kf)).PosSemidef :=
  Iff.rfl

end TerminalIngredients

/-! ## Non-Vacuity Witness: Nonlinear 1D/Planar Bounded Stabilization Instance -/

section NonVacuityWitness

private noncomputable def witnessF (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ (1 / 4 : ℝ) * (p.1 0) ^ 2 + p.2 0

private noncomputable def witnessE (_ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 4 : ℝ)

private def witnessC : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)
  | 0 => Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  | 1 => Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)
  | 2 => Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  | 3 => Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)

private def witnessB : Fin 4 → ℝ := fun _ ↦ -1

private lemma posSemidef_diagonal_real {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all
  · simp only [mulVec_diagonal, dotProduct, star_trivial]
    exact Finset.sum_nonneg fun i _ ↦ by
      have hsq : 0 ≤ x i * x i := mul_self_nonneg (x i)
      nlinarith [hd i, hsq]

private lemma posDef_diagonal_real {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all
  · simp only [star_trivial, mulVec_diagonal, dotProduct]
    have hx_ne : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i₀, hi₀⟩ := hx_ne
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · nlinarith [hd i, sq_nonneg (x i)]
    · have hsq : 0 < x i₀ * x i₀ := mul_self_pos.mpr hi₀
      nlinarith [hd i₀, hsq]

private noncomputable def witnessSigma :
    (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
  fun _ _ τ _ ↦ (1 / 4 : ℝ) * τ ^ 2 + (1 / 4 : ℝ)

private def witnessCf : Fin 2 → Fin 1 → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ -1

private noncomputable def witnessBf : Fin 2 → ℝ := fun _ ↦ -(1 / 2 : ℝ)

private noncomputable def witnessCand : RMPCCandidate 1 1 where
  z := fun _ _ ↦ 0
  v := fun _ _ ↦ 0
  ψx := fun _ _ ↦ 0
  ψu := fun _ _ ↦ 0
  Φx := fun k j ↦ if k = 1 ∧ j = 0 then Matrix.diagonal (witnessSigma 0 0 0) else 0
  Φu := fun _ _ ↦ 0
  τ := fun _ ↦ 0

private lemma mem_witnessC_iff (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    p ∈ constraintPolytope witnessC witnessB ↔ |p.1 0| ≤ 1 ∧ |p.2 0| ≤ 1 := by
  rw [mem_constraintPolytope_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [witnessC, witnessB, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr] at h0 h1 h2 h3
    rw [abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2⟩ i
    rw [abs_le] at h1 h2
    fin_cases i <;>
      simp [witnessC, witnessB, dotProduct, Fintype.sum_sum_type] <;>
      linarith

private lemma mem_witnessXf_iff (x : Fin 1 → ℝ) :
    x ∈ terminalPolytope witnessCf witnessBf ↔ |x 0| ≤ (1 / 2 : ℝ) := by
  rw [mem_terminalPolytope_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [witnessCf, witnessBf, dotProduct, Fin.sum_univ_one] at h0 h1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro h i
    rw [abs_le] at h
    fin_cases i <;> simp [witnessCf, witnessBf, dotProduct] <;> linarith

private lemma witnessF_fderiv (z v dx du : Fin 1 → ℝ) :
    fderiv ℝ witnessF (z, v) (dx, du) = fun _ ↦ (1 / 2 : ℝ) * z 0 * dx 0 + du 0 := by
  let L : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦
      ((1 / 2 : ℝ) * z 0) • ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) +
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  have hhas : HasFDerivAt witnessF L (z, v) := by
    rw [hasFDerivAt_pi]
    intro _
    have hx0 : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) (z, v) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).hasFDerivAt
    have hu0 : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) (z, v) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).hasFDerivAt
    have hsq : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0 * p.1 0)
        (z 0 • ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) +
          z 0 • ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
            (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)))) (z, v) :=
      hx0.mul hx0
    have hmul := hsq.const_mul (1 / 4 : ℝ)
    have hpow : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (1 / 4 : ℝ) * (p.1 0) ^ 2 + p.2 0) =
        fun p ↦ (1 / 4 : ℝ) * (p.1 0 * p.1 0) + p.2 0 := by
      ext p; ring
    change HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (1 / 4 : ℝ) * (p.1 0) ^ 2 + p.2 0) _ (z, v)
    rw [hpow]
    convert hmul.add hu0 using 1
    ext p
    · simp [smul_eq_mul]; ring
    · simp
  rw [hhas.fderiv]
  ext _
  simp [L, smul_eq_mul]

private lemma witness_linearizationBound :
    IsUncertainLinearizationBound witnessF witnessE
      (constraintPolytope witnessC witnessB) witnessSigma := by
  intro x u z v w τ _ _ hw hτ i
  have hltv : ltvStep witnessF z v (x - z) (u - v) =
      fun _ ↦ (1 / 2 : ℝ) * z 0 * (x 0 - z 0) + (u 0 - v 0) := by
    rw [ltvStep_eq_fderiv, witnessF_fderiv]; rfl
  have hdiff : (witnessF (z, v) + ltvStep witnessF z v (x - z) (u - v) -
      nonlinearStep witnessF witnessE x u w) i =
      -(1 / 4 : ℝ) * (x 0 - z 0) ^ 2 - (1 / 4 : ℝ) * w 0 := by
    rw [hltv, Pi.sub_apply, Pi.add_apply, nonlinearStep_apply]
    simp only [witnessF, witnessE, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one]
    ring
  rw [vecAbs_apply, hdiff]
  have hx_le : |x 0 - z 0| ≤ τ := by
    have h1 : |x 0 - z 0| ≤ ‖x - z‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - z) 0
    exact h1.trans ((le_max_left ‖x - z‖ ‖u - v‖).trans hτ)
  have hsq : (x 0 - z 0) ^ 2 ≤ τ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x 0 - z 0)) hx_le 2
  have hw0 : |w 0| ≤ 1 := mem_unitInfBall_iff.mp hw 0
  have hfin : |-(1 / 4 : ℝ) * (x 0 - z 0) ^ 2 - (1 / 4 : ℝ) * w 0| ≤
      (1 / 4 : ℝ) * τ ^ 2 + (1 / 4 : ℝ) := by
    calc
      |-(1 / 4 : ℝ) * (x 0 - z 0) ^ 2 - (1 / 4 : ℝ) * w 0|
        ≤ |-(1 / 4 : ℝ) * (x 0 - z 0) ^ 2| + |(1 / 4 : ℝ) * w 0| := abs_sub _ _
      _ = (1 / 4 : ℝ) * (x 0 - z 0) ^ 2 + (1 / 4 : ℝ) * |w 0| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _),
            abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 4 : ℝ) * τ ^ 2 + (1 / 4 : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num))
            (mul_le_mul_of_nonneg_left hw0 (by norm_num))
      _ = (1 / 4 : ℝ) * τ ^ 2 + (1 / 4 : ℝ) := by ring
  simpa [witnessSigma] using hfin

private lemma witness_terminalRPI (hXf_int : IsOriginInteriorTerminalSet witnessCf witnessBf)
    (hAcl : closedLoopTerminalMat witnessF (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0) :
    IsTerminalRPISet witnessF witnessSigma witnessC witnessB
      (terminalPolytope witnessCf witnessBf) 0 := by
  have hrad_bdd : ∀ y ∈ terminalPolytope witnessCf witnessBf,
      ‖(y, (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y)‖ ≤ (1 / 2 : ℝ) := by
    intro y hy
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, by simp⟩
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro k
    rw [Fin.fin_one_eq_zero k, Real.norm_eq_abs]
    exact (mem_witnessXf_iff y).mp hy
  constructor
  · intro x _ d hd
    rw [mem_witnessXf_iff, hAcl, Matrix.zero_mulVec, zero_add, terminalSigma]
    have hrad_le : terminalRadius (terminalPolytope witnessCf witnessBf)
        (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (1 / 2 : ℝ) := by
      refine csSup_le ⟨‖((0 : Fin 1 → ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 0)‖,
        ⟨0, hXf_int.zero_mem, rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hrad_bdd y hy
    have hrad_nn : 0 ≤ terminalRadius (terminalPolytope witnessCf witnessBf)
        (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine le_csSup ⟨1 / 2, by rintro _ ⟨y, hy, rfl⟩; exact hrad_bdd y hy⟩
        ⟨0, hXf_int.zero_mem, by simp⟩
    have hrad_sq := pow_le_pow_left₀ hrad_nn hrad_le 2
    have hd0 : |d 0| ≤ 1 := mem_unitInfBall_iff.mp hd 0
    simp only [mulVec_diagonal, witnessSigma]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    nlinarith
  · intro x hx _ _
    rw [mem_witnessC_iff]
    exact ⟨((mem_witnessXf_iff x).mp hx).trans (by norm_num), by simp⟩

private lemma witness_anchoredFeasible
    (hwell : IsWellPosedSystem witnessF witnessE)
    (hadm : IsAdmissibleConstraintSet witnessC witnessB) :
    IsAnchoredNominalRMPCFeasible witnessF witnessSigma witnessC witnessB
      witnessCf witnessBf 1 0 witnessCand := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ ↦ hadm.zero_mem⟩
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    exact hwell.f_zero.symm
  · ext i; simp [witnessCand]
  · ext i; simp [witnessCand]
  · intro j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    ext r c
    simp [witnessCand, Matrix.diagonal, witnessSigma]
  · intro j _ k hjk hk; omega
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    ext i
    rw [ltvStep_def]
    change (0 : ℝ) = (stateJacobian witnessF 0 0 *ᵥ 0 + inputJacobian witnessF 0 0 *ᵥ 0) i
    simp
  · intro k hk i
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    have hi := hadm.zero_mem i
    change witnessC i ⬝ᵥ Sum.elim (0 : Fin 1 → ℝ) 0 + witnessB i ≤ 0 at hi
    have hz : ((fun _ : Fin 1 ↦ (0 : ℝ)) + fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext; simp
    simpa only [witnessCand, Finset.range_zero, Finset.sum_empty, zero_add, hz] using hi
  · intro i
    have hsum : (∑ j ∈ Finset.range 1,
        vecL1Norm (fun col ↦ ∑ r : Fin 1, witnessCf i r * witnessCand.Φx 1 j r col)) ≤
        (1 / 4 : ℝ) := by
      rw [Finset.range_one, Finset.sum_singleton, vecL1Norm_def]
      simp only [witnessCand, Fin.sum_univ_one]
      norm_num [Matrix.diagonal, witnessSigma]
      have hcf : |witnessCf i 0| ≤ 1 := by fin_cases i <;> norm_num [witnessCf]
      nlinarith
    have hdot : witnessCf i ⬝ᵥ witnessCand.ψx 1 = 0 := by simp [witnessCand, dotProduct]
    have hbf : witnessBf i = -(1 / 2 : ℝ) := rfl
    rw [hdot, hbf]
    linarith
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp [witnessCand]

/-- Non-vacuity witness showing that a nonlinear system with box constraints, quadratic cost,
`IsWellPosedSystem`, `IsAdmissibleConstraintSet`, `IsUncertainLinearizationBound`,
`IsTerminalRPISet`, `IsTerminalLyapunovDecrease`, and `IsAnchoredNominalRMPCFeasible` (at
$x_t = 0$) is simultaneously inhabited by a genuine nonlinear $C^2$ system. -/
theorem exists_nondegenerate_rmpc_witness :
    ∃ (f : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (E : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (σ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (c : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)) (b : Fin 4 → ℝ)
      (cf : Fin 2 → Fin 1 → ℝ) (bf : Fin 2 → ℝ)
      (Q : Matrix (Fin 1) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (P : Matrix (Fin 1) (Fin 1) ℝ) (Kf : Matrix (Fin 1) (Fin 1) ℝ)
      (cand : RMPCCandidate 1 1),
      IsWellPosedSystem f E ∧
      IsAdmissibleConstraintSet c b ∧
      IsOriginInteriorTerminalSet cf bf ∧
      Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧
      IsUncertainLinearizationBound f E (constraintPolytope c b) σ ∧
      IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf ∧
      IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat f Kf) Kf ∧
      IsAnchoredNominalRMPCFeasible f σ c b cf bf 1 0 cand := by
  let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (1 : ℝ))
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (1 : ℝ))
  let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (2 : ℝ))
  let Kf : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hwell : IsWellPosedSystem witnessF witnessE := by
    refine ⟨?_, by ext _; simp [witnessF], continuous_const, fun _ _ ↦ ?_⟩
    · refine contDiff_pi.mpr fun _ ↦ ?_
      have hx0 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst
      have hu0 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) :=
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd
      exact (contDiff_const.mul (hx0.pow 2)).add hu0
    · simp only [witnessE, Matrix.det_fin_one, Matrix.of_apply]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hadm : IsAdmissibleConstraintSet witnessC witnessB := by
    refine ⟨?_, ?_⟩
    · have hEq : constraintPolytope witnessC witnessB = Metric.closedBall (0, 0) 1 := by
        ext p
        rw [mem_witnessC_iff, Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff,
          pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
        simp [Real.norm_eq_abs]
      rw [hEq]
      exact isCompact_closedBall _ _
    · rw [zero_mem_constraintPolytope_iff]
      intro _; norm_num [witnessB]
  have hXf_int : IsOriginInteriorTerminalSet witnessCf witnessBf := by
    rw [IsOriginInteriorTerminalSet, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
    rw [mem_witnessXf_iff]
    have hnorm : ‖x‖ < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    exact h0.trans hnorm.le
  have hAcl : closedLoopTerminalMat witnessF Kf = 0 := by
    ext i j
    simp only [closedLoopTerminalMat, Kf, Matrix.mul_zero, add_zero, terminalStateJac,
      stateJacobian_apply]
    have hval := congrFun (witnessF_fderiv 0 0 (Pi.single j (1 : ℝ)) 0) i
    simpa only [Pi.zero_apply, mul_zero, zero_mul, add_zero, Matrix.zero_apply] using hval
  have hlyap : IsTerminalLyapunovDecrease Q R P (closedLoopTerminalMat witnessF Kf) Kf := by
    rw [IsTerminalLyapunovDecrease, hAcl]
    have hmat : P - (0ᵀ * P * 0 + Q + Kfᵀ * R * Kf) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [P, Q, Kf]; norm_num
    rw [hmat]
    exact posSemidef_diagonal_real fun _ ↦ zero_le_one
  refine ⟨witnessF, witnessE, witnessSigma, witnessC, witnessB, witnessCf, witnessBf,
    Q, R, P, Kf, witnessCand, hwell, hadm, hXf_int,
    posDef_diagonal_real fun _ ↦ zero_lt_one,
    posDef_diagonal_real fun _ ↦ zero_lt_one,
    posDef_diagonal_real fun _ ↦ by norm_num,
    witness_linearizationBound, witness_terminalRPI hXf_int hAcl, hlyap,
    witness_anchoredFeasible hwell hadm⟩

end NonVacuityWitness


end Papers.arxiv_2509_18760
