module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar
   Mulagaleti, Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva,
   "Configuration-Constrained Tube MPC for Tracking", arXiv:2405.03629,
   https://arxiv.org/abs/2405.03629, DOI: https://doi.org/10.1109/LCSYS.2024.3408750. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar Mulagaleti,
Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva, "Configuration-Constrained Tube MPC for
Tracking", arXiv:2405.03629 (v1), https://arxiv.org/abs/2405.03629, DOI:
10.1109/LCSYS.2024.3408750. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2405_03629.ImplementedMPC

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Closed-Loop Recursive Feasibility, Lyapunov Descent, and Asymptotic Stability

Formalization of Section 3.3 ("Closed-Loop Control Law") of Filippo Badalamenti, Sampath Kumar
Mulagaleti, Alberto Bemporad,
Boris Houska, and Mario Eduardo Villanueva, *Configuration-Constrained Tube MPC for Tracking*
(`arXiv:2405.03629v1`):

1. **Shifted candidate trajectory, receding-horizon rollout, and Corollary 1(i) recursive
   feasibility**:
   - Unique optimal vertex weight selector `optimalVertexWeight` and receding-horizon closed-loop
     state rollout `closedLoopTrajectory` driven by any feasible solver `(x, r) ↦ sol x r` under
     arbitrary reference sequences $(r_t)_{t \in \mathbb{N}}$, disturbances $w_t \in \mathcal{W}$,
     and model realizations $(A_t, B_t) \in \Delta$.
   - Shifted tube and control sequences `shiftedTubeSeq` and `shiftedControlSeq`, one-step
     reference-independent shifted feasibility `isFeasibleImplementedCCTMPC_shifted`, and
     all-time receding-horizon recursive feasibility `corollary1_part_i_recursive_feasibility`.
2. **Lyapunov function $\mathcal{L}$, Assumption 2, and unconditional descent consequences**:
   - Lyapunov function `cctmpcLyapunov`
     ($\mathcal{L}(x, r) := \mathcal{C}^*(x, r) - \mathcal{C}_{\mathrm{o}}(r)$), lower bound
     `optimalRCIValue_le_implementedCCTMPCValue`, one-step shifted objective decrease
     `implementedCCTMPCObj_shifted_le`, one-step Lyapunov descent `cctmpcLyapunov_next_le`,
     strict decrease when $(y_0^*, u_0^*) \ne (y_{\mathrm{s}}^*, u_{\mathrm{s}}^*)$, finite-horizon
     telescoping bound `sum_trackingStageCost_le_cctmpcLyapunov`, summability and convergence of
     the tracking error $(y_{t,0}^* - y_{\mathrm{s},t}^*, u_{t,0}^* - u_{\mathrm{s},t}^*) \to 0$,
   - Unique optimal RCI pair under Assumption 2 (`IsStrictlyConvexRCIStageCost`,
     `isOptimalRCI_unique_of_strictConvexOn`), sublevel-set boundedness
     (`exists_mem_closedBall_of_strictConvexOn`), convergence of optimal minimizers once
     $\mathcal{C}^*(x_t, r) \to \mathcal{C}_{\mathrm{o}}(r)$
     (`tendsto_minimizers_of_tendsto_implementedCCTMPCValue`), and geometric Lyapunov decay
     (`cctmpcLyapunov_geometric_decay_and_convergence`).

## Main declarations

- `Papers.arxiv_2405_03629.optimalVertexWeight`,
  `Papers.arxiv_2405_03629.isOptimalVertexWeight_optimalVertexWeight`,
  `Papers.arxiv_2405_03629.closedLoopTrajectory`,
  `Papers.arxiv_2405_03629.shiftedTubeSeq`,
  `Papers.arxiv_2405_03629.shiftedControlSeq`,
  `Papers.arxiv_2405_03629.isFeasibleImplementedCCTMPC_shifted`,
  `Papers.arxiv_2405_03629.corollary1_part_i_recursive_feasibility`.
- `Papers.arxiv_2405_03629.cctmpcLyapunov`,
  `Papers.arxiv_2405_03629.optimalRCIValue_le_implementedCCTMPCValue`,
  `Papers.arxiv_2405_03629.implementedCCTMPCObj_shifted_le`,
  `Papers.arxiv_2405_03629.cctmpcLyapunov_next_le`,
  `Papers.arxiv_2405_03629.cctmpcLyapunov_strict_decrease_of_ne`,
  `Papers.arxiv_2405_03629.sum_trackingStageCost_le_cctmpcLyapunov`,
  `Papers.arxiv_2405_03629.tendsto_trackingStageCost_zero`,
  `Papers.arxiv_2405_03629.tendsto_tube_sub_rci_zero`,
  `Papers.arxiv_2405_03629.IsStrictlyConvexRCIStageCost`,
  `Papers.arxiv_2405_03629.isOptimalRCI_unique_of_strictConvexOn`,
  `Papers.arxiv_2405_03629.exists_mem_closedBall_of_strictConvexOn`,
  `Papers.arxiv_2405_03629.tendsto_minimizers_of_tendsto_implementedCCTMPCValue`,
  `Papers.arxiv_2405_03629.cctmpcLyapunov_geometric_decay_and_convergence`.

## Source correspondence

In `cctmpc_t.tex` (`\label{sec:Sect3}`, Section 3.3):
- `\label{ass:strictly_convex}`: `IsStrictlyConvexRCIStageCost`,
  `isOptimalRCI_unique_of_strictConvexOn`, `exists_mem_closedBall_of_strictConvexOn`.
- `\label{thm::stability}`: `optimalVertexWeight`, `closedLoopTrajectory`, `shiftedTubeSeq`,
  `shiftedControlSeq`, `isFeasibleImplementedCCTMPC_shifted`,
  `corollary1_part_i_recursive_feasibility`, `cctmpcLyapunov`,
  `optimalRCIValue_le_implementedCCTMPCValue`, `implementedCCTMPCObj_shifted_le`,
  `cctmpcLyapunov_next_le`, `cctmpcLyapunov_strict_decrease_of_ne`,
  `sum_trackingStageCost_le_cctmpcLyapunov`, `tendsto_trackingStageCost_zero`,
  `tendsto_tube_sub_rci_zero`, `tendsto_minimizers_of_tendsto_implementedCCTMPCValue`,
  `cctmpcLyapunov_geometric_decay_and_convergence` (see `Convergence.lean` for the non-circular
  repaired Corollary 1(ii) and `Counterexample.lean` for the unguarded Corollary 1(ii)
  counterexample).
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2405_03629

/-! ## Section 3.3.2: Shifted Candidate Trajectory and Corollary 1(i) Recursive Feasibility -/

section RecursiveFeasibility

variable {p v e m n_x n_u n_z : Type*}
variable [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype v]

/-- Canonical selector returning the unique minimum-norm simplex weight vector solving the vertex
weight QP in `\label{eq:MPC_control_law}` whenever a minimizer exists (and `0` otherwise). -/
noncomputable def optimalVertexWeight
    (V : v → Matrix n_x m ℝ) (y₀ : m → ℝ) (x : n_x → ℝ) : v → ℝ := by
  classical
  exact if h : ∃ lam : v → ℝ, IsOptimalVertexWeight V y₀ x lam then h.choose else 0

/-- Under `HasVertexParameterization F E V`, whenever $y_0 \in \mathcal{E}$ and $x \in X(y_0)$,
`optimalVertexWeight V y₀ x` satisfies `IsOptimalVertexWeight V y₀ x`. -/
theorem isOptimalVertexWeight_optimalVertexWeight
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ} {V : v → Matrix n_x m ℝ}
    (hV : HasVertexParameterization F E V)
    {y₀ : m → ℝ} (hy₀ : y₀ ∈ configCone E)
    {x : n_x → ℝ} (hx : x ∈ configPolytope F y₀) :
    IsOptimalVertexWeight V y₀ x (optimalVertexWeight V y₀ x) := by
  have hex : ∃ lam : v → ℝ, IsOptimalVertexWeight V y₀ x lam :=
    (existsUnique_isOptimalVertexWeight_of_mem_configPolytope hV hy₀ hx).exists
  unfold optimalVertexWeight
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Uniqueness characterization of `optimalVertexWeight`: any minimizer of the vertex weight QP
coincides with `optimalVertexWeight V y₀ x`. -/
theorem optimalVertexWeight_eq_of_isOptimalVertexWeight
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ} {V : v → Matrix n_x m ℝ}
    (hV : HasVertexParameterization F E V)
    {y₀ : m → ℝ} (hy₀ : y₀ ∈ configCone E)
    {x : n_x → ℝ} (hx : x ∈ configPolytope F y₀)
    {lam : v → ℝ} (hlam : IsOptimalVertexWeight V y₀ x lam) :
    optimalVertexWeight V y₀ x = lam :=
  (existsUnique_isOptimalVertexWeight_of_mem_configPolytope hV hy₀ hx).unique
    (isOptimalVertexWeight_optimalVertexWeight hV hy₀ hx) hlam

/-- Receding-horizon closed-loop state trajectory generated by re-solving the CCTMPC problem via
`sol x_t (r t)` at every time step $t$ and applying the minimum-norm vertex control law
$\mu(x_t, r_t)$ under model realization $(A_t, B_t) = \mathrm{AB}(t)$ and disturbance $w_t$. -/
noncomputable def closedLoopTrajectory
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (sol : (n_x → ℝ) → (n_z → ℝ) →
      (ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ))
    (AB : ℕ → Matrix n_x n_x ℝ × Matrix n_x n_u ℝ)
    (w : ℕ → n_x → ℝ) (r : ℕ → n_z → ℝ) (x₀ : n_x → ℝ) : ℕ → n_x → ℝ
  | 0 => x₀
  | t + 1 =>
    let x_t := closedLoopTrajectory V U sol AB w r x₀ t
    let s_t := sol x_t (r t)
    closedLoopNextState (AB t).1 (AB t).2 U x_t
      (optimalVertexWeight V (s_t.1 0) x_t) (s_t.2.1 0) (w t)

@[simp]
lemma closedLoopTrajectory_zero
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (sol : (n_x → ℝ) → (n_z → ℝ) →
      (ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ))
    (AB : ℕ → Matrix n_x n_x ℝ × Matrix n_x n_u ℝ)
    (w : ℕ → n_x → ℝ) (r : ℕ → n_z → ℝ) (x₀ : n_x → ℝ) :
    closedLoopTrajectory V U sol AB w r x₀ 0 = x₀ := by
  unfold closedLoopTrajectory; rfl

@[simp]
lemma closedLoopTrajectory_succ
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (sol : (n_x → ℝ) → (n_z → ℝ) →
      (ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ))
    (AB : ℕ → Matrix n_x n_x ℝ × Matrix n_x n_u ℝ)
    (w : ℕ → n_x → ℝ) (r : ℕ → n_z → ℝ) (x₀ : n_x → ℝ) (t : ℕ) :
    closedLoopTrajectory V U sol AB w r x₀ (t + 1) =
      let x_t := closedLoopTrajectory V U sol AB w r x₀ t
      let s_t := sol x_t (r t)
      closedLoopNextState (AB t).1 (AB t).2 U x_t
        (optimalVertexWeight V (s_t.1 0) x_t) (s_t.2.1 0) (w t) := by
  conv_lhs => unfold closedLoopTrajectory

/-- Shifted candidate tube parameter sequence
$\tilde{\mathbf{y}} := [y_1^*, \dots, y_N^*, \gamma y_N^* + (1 - \gamma) y_{\mathrm{s}}^*]$. -/
def shiftedTubeSeq
    (γ : ℝ) (N : ℕ) (y : ℕ → m → ℝ) (y_s : m → ℝ) (k : ℕ) : m → ℝ :=
  if k < N then y (k + 1) else contractTarget γ (y N) y_s

omit [Fintype m] in
/-- Definitional expansion of `shiftedTubeSeq`. -/
theorem shiftedTubeSeq_def
    (γ : ℝ) (N : ℕ) (y : ℕ → m → ℝ) (y_s : m → ℝ) (k : ℕ) :
    shiftedTubeSeq γ N y y_s k =
      if k < N then y (k + 1) else contractTarget γ (y N) y_s := by
  unfold shiftedTubeSeq; rfl

omit [Fintype m] in
@[simp]
lemma shiftedTubeSeq_of_lt
    (γ : ℝ) {N : ℕ} (y : ℕ → m → ℝ) (y_s : m → ℝ) {k : ℕ} (hk : k < N) :
    shiftedTubeSeq γ N y y_s k = y (k + 1) := by
  simp [shiftedTubeSeq, hk]

omit [Fintype m] in
@[simp]
lemma shiftedTubeSeq_self
    (γ : ℝ) (N : ℕ) (y : ℕ → m → ℝ) (y_s : m → ℝ) :
    shiftedTubeSeq γ N y y_s N = contractTarget γ (y N) y_s := by
  simp [shiftedTubeSeq]

/-- Shifted candidate vertex control sequence
$\tilde{\mathbf{u}} := [u_1^*, \dots, u_N^*, \gamma u_N^* + (1 - \gamma) u_{\mathrm{s}}^*]$. -/
def shiftedControlSeq
    (γ : ℝ) (N : ℕ) (u : ℕ → v × n_u → ℝ) (u_s : v × n_u → ℝ) (k : ℕ) : v × n_u → ℝ :=
  if k < N then u (k + 1) else γ • u N + (1 - γ) • u_s

omit [Fintype n_u] [Fintype v] in
/-- Definitional expansion of `shiftedControlSeq`. -/
theorem shiftedControlSeq_def
    (γ : ℝ) (N : ℕ) (u : ℕ → v × n_u → ℝ) (u_s : v × n_u → ℝ) (k : ℕ) :
    shiftedControlSeq γ N u u_s k =
      if k < N then u (k + 1) else γ • u N + (1 - γ) • u_s := by
  unfold shiftedControlSeq; rfl

omit [Fintype n_u] [Fintype v] in
@[simp]
lemma shiftedControlSeq_of_lt
    (γ : ℝ) {N : ℕ} (u : ℕ → v × n_u → ℝ) (u_s : v × n_u → ℝ) {k : ℕ} (hk : k < N) :
    shiftedControlSeq γ N u u_s k = u (k + 1) := by
  simp [shiftedControlSeq, hk]

omit [Fintype n_u] [Fintype v] in
@[simp]
lemma shiftedControlSeq_self
    (γ : ℝ) (N : ℕ) (u : ℕ → v × n_u → ℝ) (u_s : v × n_u → ℝ) :
    shiftedControlSeq γ N u u_s N = γ • u N + (1 - γ) • u_s := by
  simp [shiftedControlSeq]

/-- One-step shifted feasibility theorem: if
$(\mathbf{y}, \mathbf{u}, y_{\mathrm{s}}, u_{\mathrm{s}})$ is feasible for the implemented
CCTMPC problem at state $x_t$ and `lam_t` satisfies `IsVertexConvexComb V (y 0) x_t lam_t`,
then for every $(A_t, B_t) \in \Delta$ and $w_t \in \mathcal{W}$, the shifted candidate
$(\tilde{\mathbf{y}}, \tilde{\mathbf{u}}, y_{\mathrm{s}}, u_{\mathrm{s}})$ is feasible for the
implemented CCTMPC problem at the next closed-loop state $x_{t+1}$. -/
theorem isFeasibleImplementedCCTMPC_shifted
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hd : IsDisturbanceSupport F 𝒲 d)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰)
    {N : ℕ} {x_t : n_x → ℝ}
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hfeas : IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x_t y u y_s u_s)
    {lam_t : v → ℝ} (hlam : IsVertexConvexComb V (y 0) x_t lam_t)
    {AB : Matrix n_x n_x ℝ × Matrix n_x n_u ℝ} (hAB : AB ∈ uncertaintyPolytope A B)
    {w_t : n_x → ℝ} (hw : w_t ∈ 𝒲) :
    IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N
      (closedLoopNextState AB.1 AB.2 U x_t lam_t (u 0) w_t)
      (shiftedTubeSeq γ N y y_s) (shiftedControlSeq γ N u u_s) y_s u_s := by
  rw [isFeasibleImplementedCCTMPC_iff] at hfeas ⊢
  rcases hfeas with ⟨_, hs, hstep, hN⟩
  have htr₀ : (y 0, u 0, shiftedTubeSeq γ N y y_s 0) ∈ transitionSet A B F E V U d 𝒳 𝒰 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simpa using hN
    · simpa [shiftedTubeSeq, hN_pos] using hstep 0 hN_pos
  have hnext :=
    (mpcControlLaw_mem_and_closedLoopNextState_mem_configPolytope htr₀ hlam hd h𝒳 h𝒰).2.2
      AB hAB w_t hw
  refine ⟨mem_configPolytope_iff.mp hnext, hs, ?_, ?_⟩
  · intro k hk
    rw [shiftedTubeSeq_of_lt γ y y_s hk, shiftedControlSeq_of_lt γ u u_s hk]
    by_cases hk1 : k + 1 < N
    · rw [shiftedTubeSeq_of_lt γ y y_s hk1]
      exact hstep (k + 1) hk1
    · have hk_eq : k + 1 = N := by omega
      rw [hk_eq, shiftedTubeSeq_self]
      exact hN
  · rw [shiftedTubeSeq_self, shiftedControlSeq_self]
    exact mem_terminalControlSet_iff.mp
      (contractTarget_mem_transitionSet hγ₀ hγ₁ h𝒳 h𝒰 hs (mem_terminalControlSet_iff.mpr hN))

/-- All-time receding-horizon recursive feasibility (Corollary 1(i)): if the implemented CCTMPC
problem is feasible at $x_0$, then for any receding-horizon feasible solver `sol` (in particular,
re-solving the CCTMPC QP at every step for arbitrary time-varying references $r_t$), any
uncertainty sequence $(A_t, B_t) \in \Delta$, and any disturbance sequence $w_t \in \mathcal{W}$,
along the actual closed-loop rollout $x_t := \mathrm{closedLoopTrajectory}\ V\ U\ \mathrm{sol}\
\mathrm{AB}\ w\ r\ x_0\ t$, the implemented CCTMPC problem remains feasible at $x_t$, the
minimum-norm vertex weight QP is uniquely solved, $x_t \in \mathcal{X}$, and
$\mu(x_t, r_t) \in \mathcal{U}$ for all $t \in \mathbb{N}$. -/
theorem corollary1_part_i_recursive_feasibility
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hV : HasVertexParameterization F E V)
    (hd : IsDisturbanceSupport F 𝒲 d)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰)
    {N : ℕ} {x₀ : n_x → ℝ}
    (hfeas₀ : (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x₀).Nonempty)
    (sol : (n_x → ℝ) → (n_z → ℝ) →
      (ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ))
    (hsol : ∀ x r_val,
      (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty →
      IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x
        (sol x r_val).1 (sol x r_val).2.1 (sol x r_val).2.2.1 (sol x r_val).2.2.2)
    (AB : ℕ → Matrix n_x n_x ℝ × Matrix n_x n_u ℝ)
    (hAB : ∀ t : ℕ, AB t ∈ uncertaintyPolytope A B)
    (w : ℕ → n_x → ℝ) (hw : ∀ t : ℕ, w t ∈ 𝒲)
    (r : ℕ → n_z → ℝ) :
    ∀ t : ℕ,
      let x_t := closedLoopTrajectory V U sol AB w r x₀ t
      let s_t := sol x_t (r t)
      let lam_t := optimalVertexWeight V (s_t.1 0) x_t
      (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x_t).Nonempty ∧
        IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x_t
          s_t.1 s_t.2.1 s_t.2.2.1 s_t.2.2.2 ∧
        IsOptimalVertexWeight V (s_t.1 0) x_t lam_t ∧
        x_t ∈ 𝒳 ∧
        mpcControlLaw U lam_t (s_t.2.1 0) ∈ 𝒰 := by
  have hstep_from_ne :
      ∀ (x : n_x → ℝ) (r_val : n_z → ℝ),
        (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty →
        let s := sol x r_val
        let lam := optimalVertexWeight V (s.1 0) x
        IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x
            s.1 s.2.1 s.2.2.1 s.2.2.2 ∧
          IsOptimalVertexWeight V (s.1 0) x lam ∧
          x ∈ 𝒳 ∧
          mpcControlLaw U lam (s.2.1 0) ∈ 𝒰 := by
    intro x r_val hne
    have hfeas := hsol x r_val hne
    have hfeas' := isFeasibleImplementedCCTMPC_iff.mp hfeas
    have htr₀ :
        ((sol x r_val).1 0, (sol x r_val).2.1 0,
          shiftedTubeSeq γ N (sol x r_val).1 (sol x r_val).2.2.1 0) ∈
          transitionSet A B F E V U d 𝒳 𝒰 := by
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · simpa using hfeas'.2.2.2
      · simpa [shiftedTubeSeq, hN_pos] using hfeas'.2.2.1 0 hN_pos
    have hlam := isOptimalVertexWeight_optimalVertexWeight hV
      (mem_configCone_iff.mpr (mem_transitionSet_iff.mp htr₀).1)
      (mem_configPolytope_iff.mpr hfeas'.1)
    have hmem := mpcControlLaw_mem_and_closedLoopNextState_mem_configPolytope
      htr₀ ((isOptimalVertexWeight_def _ _ _ _).mp hlam).1 hd h𝒳 h𝒰
    exact ⟨hfeas, hlam, hmem.1, hmem.2.1⟩
  intro t
  induction t with
  | zero =>
    rw [closedLoopTrajectory_zero]
    exact ⟨hfeas₀, hstep_from_ne x₀ (r 0) hfeas₀⟩
  | succ t ih =>
    rcases ih with ⟨_, hfeas_t, hlam_t, _, _⟩
    let x_t := closedLoopTrajectory V U sol AB w r x₀ t
    let s_t := sol x_t (r t)
    let lam_t := optimalVertexWeight V (s_t.1 0) x_t
    have hfeas_next_sol :=
      isFeasibleImplementedCCTMPC_shifted hγ₀ hγ₁ hd h𝒳 h𝒰 hfeas_t
        ((isOptimalVertexWeight_def _ _ _ _).mp hlam_t).1 (hAB t) (hw t)
    have hne_next :
        (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N
          (closedLoopTrajectory V U sol AB w r x₀ (t + 1))).Nonempty := by
      refine ⟨(shiftedTubeSeq γ N s_t.1 s_t.2.2.1, shiftedControlSeq γ N s_t.2.1 s_t.2.2.2,
        s_t.2.2.1, s_t.2.2.2), ?_⟩
      rw [implementedCCTMPCFeasibleSet_def, Set.mem_ofPred_eq, closedLoopTrajectory_succ]
      exact hfeas_next_sol
    exact ⟨hne_next,
      hstep_from_ne (closedLoopTrajectory V U sol AB w r x₀ (t + 1)) (r (t + 1)) hne_next⟩

end RecursiveFeasibility

/-! ## Section 3.3.3: Lyapunov Function, Descent, Assumption 2, and Repaired Corollary 1(ii) -/

section AsymptoticStability

variable {p v e m n_x n_u n_z : Type*}
variable [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype v]

/-- Lyapunov function
$\mathcal{L}(x, r) := \mathcal{C}^*(x, r) - \mathcal{C}_{\mathrm{o}}(r)$. -/
noncomputable def cctmpcLyapunov
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) (r : n_z → ℝ) : ℝ :=
  implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r -
    optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r

/-- Definitional expansion of `cctmpcLyapunov`. -/
theorem cctmpcLyapunov_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) (r : n_z → ℝ) :
    cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r =
      implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r -
        optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r := by
  unfold cctmpcLyapunov; rfl

/-- Lower bound on the optimal implemented CCTMPC value: when $P \succeq 0$, $Q \succeq 0$,
$\ell(\cdot, \cdot, r)$ is bounded below on `rciParameterSet`, and the implemented CCTMPC problem
is feasible at $x$, $\mathcal{C}_{\mathrm{o}}(r) \le \mathcal{C}^*(x, r)$ and
$0 \le \mathcal{L}(x, r)$. -/
theorem optimalRCIValue_le_implementedCCTMPCValue
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ} {r : n_z → ℝ}
    (hbdd : BddBelow ((fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r) ''
      rciParameterSet A B F E V U d 𝒳 𝒰))
    (hfeas : (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty) :
    optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r ≤
      implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r ∧
    0 ≤ cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r := by
  have hle :
      optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r ≤
        implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r := by
    rw [implementedCCTMPCValue_def]
    refine le_csInf (hfeas.image _) ?_
    rintro _ ⟨⟨y, u, y_s, u_s⟩, hsol, rfl⟩
    rw [implementedCCTMPCFeasibleSet_def, Set.mem_ofPred_eq] at hsol
    exact optimalRCIValue_le_implementedCCTMPCObj hP hQ hbdd hsol
  exact ⟨hle, by rw [cctmpcLyapunov_def]; exact sub_nonneg.mpr hle⟩

/-- One-step objective decrease for the shifted candidate $(\tilde{\mathbf{y}}, \tilde{\mathbf{u}},
y_{\mathrm{s}}, u_{\mathrm{s}})$: when $Q + \gamma^2 P \preceq P$ and $N \ge 1$,
$J(\tilde{\mathbf{y}}, \tilde{\mathbf{u}}, y_{\mathrm{s}}, u_{\mathrm{s}}, r) +
\|(y_0 - y_{\mathrm{s}}, u_0 - u_{\mathrm{s}})\|_Q^2 \le
J(\mathbf{y}, \mathbf{u}, y_{\mathrm{s}}, u_{\mathrm{s}}, r)$. -/
theorem implementedCCTMPCObj_shifted_le
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    {γ : ℝ} (hPQ : (P - (Q + γ ^ 2 • P)).PosSemidef)
    {N : ℕ} (hN : 0 < N) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    implementedCCTMPCObj ℓ P Q N r
        (shiftedTubeSeq γ N y y_s) (shiftedControlSeq γ N u u_s) y_s u_s +
      trackingStageCost Q (y 0) (u 0) y_s u_s ≤
      implementedCCTMPCObj ℓ P Q N r y u y_s u_s := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hsum_orig :
      ∑ k ∈ Finset.range (M + 1), trackingStageCost Q (y k) (u k) y_s u_s =
        trackingStageCost Q (y 0) (u 0) y_s u_s +
          ∑ k ∈ Finset.range M, trackingStageCost Q (y (k + 1)) (u (k + 1)) y_s u_s := by
    rw [Finset.sum_range_succ', add_comm]
  have hsum_shift :
      ∑ k ∈ Finset.range (M + 1),
        trackingStageCost Q (shiftedTubeSeq γ (M + 1) y y_s k)
          (shiftedControlSeq γ (M + 1) u u_s k) y_s u_s =
        (∑ k ∈ Finset.range M, trackingStageCost Q (y (k + 1)) (u (k + 1)) y_s u_s) +
          trackingStageCost Q (y (M + 1)) (u (M + 1)) y_s u_s := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < M + 1 := Nat.lt_succ_of_lt (Finset.mem_range.mp hk)
      rw [shiftedTubeSeq_of_lt γ y y_s hk_lt, shiftedControlSeq_of_lt γ u u_s hk_lt]
    · have hM_lt : M < M + 1 := Nat.lt_succ_self M
      rw [shiftedTubeSeq_of_lt γ y y_s hM_lt, shiftedControlSeq_of_lt γ u u_s hM_lt]
  have hterm_shift :
      trackingStageCost P (shiftedTubeSeq γ (M + 1) y y_s (M + 1))
        (shiftedControlSeq γ (M + 1) u u_s (M + 1)) y_s u_s =
        γ ^ 2 * trackingStageCost P (y (M + 1)) (u (M + 1)) y_s u_s := by
    rw [shiftedTubeSeq_self, shiftedControlSeq_self, contractTarget_def]
    exact trackingStageCost_contract P γ (y (M + 1)) (u (M + 1)) y_s u_s
  have hdecay :
      trackingStageCost Q (y (M + 1)) (u (M + 1)) y_s u_s +
        γ ^ 2 * trackingStageCost P (y (M + 1)) (u (M + 1)) y_s u_s ≤
        trackingStageCost P (y (M + 1)) (u (M + 1)) y_s u_s := by
    rw [trackingStageCost_def, trackingStageCost_def]
    exact quadNormSq_add_le_of_posSemidef_sub hPQ
      (pairVec (y (M + 1) - y_s) (u (M + 1) - u_s))
  rw [implementedCCTMPCObj_def, implementedCCTMPCObj_def, hsum_orig, hsum_shift, hterm_shift]
  linarith

/-- One-step optimal value and Lyapunov decrease along the closed-loop trajectory for a constant
reference $r$:
$\mathcal{C}^*(x_{t+1}, r) + \|(y_0^* - y_{\mathrm{s}}^*, u_0^* - u_{\mathrm{s}}^*)\|_Q^2 \le
\mathcal{C}^*(x_t, r)$ and
$\mathcal{L}(x_{t+1}, r) + \|(y_0^* - y_{\mathrm{s}}^*, u_0^* - u_{\mathrm{s}}^*)\|_Q^2 \le
\mathcal{L}(x_t, r)$. -/
theorem cctmpcLyapunov_next_le
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hPQ : (P - (Q + γ ^ 2 • P)).PosSemidef)
    (hd : IsDisturbanceSupport F 𝒲 d)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰)
    {N : ℕ} (hN : 0 < N) {x_t : n_x → ℝ} {r : n_z → ℝ}
    (hbdd : BddBelow ((fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r) ''
      rciParameterSet A B F E V U d 𝒳 𝒰))
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hopt : IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N x_t r y u y_s u_s)
    {lam_t : v → ℝ} (hlam : IsVertexConvexComb V (y 0) x_t lam_t)
    {AB : Matrix n_x n_x ℝ × Matrix n_x n_u ℝ} (hAB : AB ∈ uncertaintyPolytope A B)
    {w_t : n_x → ℝ} (hw : w_t ∈ 𝒲) :
    implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N
        (closedLoopNextState AB.1 AB.2 U x_t lam_t (u 0) w_t) r +
      trackingStageCost Q (y 0) (u 0) y_s u_s ≤
      implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x_t r ∧
    cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N
        (closedLoopNextState AB.1 AB.2 U x_t lam_t (u 0) w_t) r +
      trackingStageCost Q (y 0) (u 0) y_s u_s ≤
      cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N x_t r := by
  have hopt' := (isOptimalImplementedCCTMPC_def A B F E V U d 𝒳 𝒰 ℓ P Q γ N x_t r y u y_s u_s).mp
    hopt
  have hfeas_shift :=
    isFeasibleImplementedCCTMPC_shifted hγ₀ hγ₁ hd h𝒳 h𝒰 hopt'.1 hlam hAB hw
  have hval_next_le :
      implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N
        (closedLoopNextState AB.1 AB.2 U x_t lam_t (u 0) w_t) r ≤
        implementedCCTMPCObj ℓ P Q N r
          (shiftedTubeSeq γ N y y_s) (shiftedControlSeq γ N u u_s) y_s u_s := by
    rw [implementedCCTMPCValue_def]
    refine csInf_le ⟨optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r, ?_⟩
      ⟨(shiftedTubeSeq γ N y y_s, shiftedControlSeq γ N u u_s, y_s, u_s),
        by rw [implementedCCTMPCFeasibleSet_def, Set.mem_ofPred_eq]; exact hfeas_shift, rfl⟩
    rintro _ ⟨⟨y', u', y_s', u_s'⟩, hsol, rfl⟩
    rw [implementedCCTMPCFeasibleSet_def, Set.mem_ofPred_eq] at hsol
    exact optimalRCIValue_le_implementedCCTMPCObj hP hQ hbdd hsol
  have hval_curr := implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC hopt
  have hobj_shift := implementedCCTMPCObj_shifted_le ℓ hPQ hN r y u y_s u_s
  have h1 :
      implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N
          (closedLoopNextState AB.1 AB.2 U x_t lam_t (u 0) w_t) r +
        trackingStageCost Q (y 0) (u 0) y_s u_s ≤
        implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x_t r := by
    linarith
  refine ⟨h1, ?_⟩
  rw [cctmpcLyapunov_def, cctmpcLyapunov_def]
  linarith

/-- Strict one-step Lyapunov decrease whenever $(y_0^*, u_0^*) \ne (y_{\mathrm{s}}^*,
u_{\mathrm{s}}^*)$ (in particular whenever $y_0^* \ne y_{\mathrm{s}}^*$). -/
theorem cctmpcLyapunov_strict_decrease_of_ne
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosDef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hPQ : (P - (Q + γ ^ 2 • P)).PosSemidef)
    (hd : IsDisturbanceSupport F 𝒲 d)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰)
    {N : ℕ} (hN : 0 < N) {x_t : n_x → ℝ} {r : n_z → ℝ}
    (hbdd : BddBelow ((fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r) ''
      rciParameterSet A B F E V U d 𝒳 𝒰))
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hopt : IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N x_t r y u y_s u_s)
    (hne : y 0 ≠ y_s ∨ u 0 ≠ u_s)
    {lam_t : v → ℝ} (hlam : IsVertexConvexComb V (y 0) x_t lam_t)
    {AB : Matrix n_x n_x ℝ × Matrix n_x n_u ℝ} (hAB : AB ∈ uncertaintyPolytope A B)
    {w_t : n_x → ℝ} (hw : w_t ∈ 𝒲) :
    cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N
        (closedLoopNextState AB.1 AB.2 U x_t lam_t (u 0) w_t) r <
      cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N x_t r := by
  have hle :=
    (cctmpcLyapunov_next_le hP hQ.posSemidef hγ₀ hγ₁ hPQ hd h𝒳 h𝒰 hN hbdd hopt hlam hAB hw).2
  have hpos : 0 < trackingStageCost Q (y 0) (u 0) y_s u_s := by
    refine lt_of_le_of_ne (trackingStageCost_nonneg hQ.posSemidef (y 0) (u 0) y_s u_s) ?_
    intro h0
    have hEq := (trackingStageCost_eq_zero_iff hQ (y 0) (u 0) y_s u_s).mp h0.symm
    rcases hne with hy | hu
    · exact hy hEq.1
    · exact hu hEq.2
  linarith

/-- Finite-horizon telescoping bound along any closed-loop optimal sequence:
$\sum_{t=0}^{T-1} \|(y_{t,0}^* - y_{\mathrm{s},t}^*, u_{t,0}^* - u_{\mathrm{s},t}^*)\|_Q^2 \le
\mathcal{L}(x_0, r) - \mathcal{L}(x_T, r) \le \mathcal{L}(x_0, r)$. -/
theorem sum_trackingStageCost_le_cctmpcLyapunov
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    {L : ℕ → ℝ}
    {y₀_seq y_s_seq : ℕ → m → ℝ}
    {u₀_seq u_s_seq : ℕ → v × n_u → ℝ}
    (hL_nonneg : ∀ t : ℕ, 0 ≤ L t)
    (hL_step : ∀ t : ℕ,
      L (t + 1) + trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t) ≤ L t)
    (T : ℕ) :
    (∑ t ∈ Finset.range T,
      trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t)) + L T ≤ L 0 ∧
    (∑ t ∈ Finset.range T,
      trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t)) ≤ L 0 := by
  have h1 :
      (∑ t ∈ Finset.range T,
        trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t)) + L T ≤ L 0 := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have hstep := hL_step T
      linarith
  exact ⟨h1, by linarith [hL_nonneg T]⟩

/-- The tracking stage cost sequence
$\|(y_{t,0}^* - y_{\mathrm{s},t}^*, u_{t,0}^* - u_{\mathrm{s},t}^*)\|_Q^2$ is summable and
converges to $0$ as $t \to \infty$. -/
theorem tendsto_trackingStageCost_zero
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosSemidef)
    {L : ℕ → ℝ}
    {y₀_seq y_s_seq : ℕ → m → ℝ}
    {u₀_seq u_s_seq : ℕ → v × n_u → ℝ}
    (hL_nonneg : ∀ t : ℕ, 0 ≤ L t)
    (hL_step : ∀ t : ℕ,
      L (t + 1) + trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t) ≤ L t) :
    Summable (fun t ↦ trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t)) ∧
      Tendsto (fun t ↦ trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t))
        atTop (𝓝 0) := by
  have hSummable :
      Summable (fun t ↦ trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t)) :=
    summable_of_sum_range_le
      (fun t ↦ trackingStageCost_nonneg hQ (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t))
      (fun T ↦ (sum_trackingStageCost_le_cctmpcLyapunov hL_nonneg hL_step T).2)
  exact ⟨hSummable, hSummable.tendsto_atTop_zero⟩

/-- Helper lemma: if $c \|z_t - z_0\|^2 \le g_t$ with $c > 0$ and $g_t \to 0$, then
$z_t \to z_0$. -/
private lemma tendsto_of_mul_norm_sub_sq_le {α : Type*} [Fintype α]
    {c : ℝ} (hc : 0 < c) {z : ℕ → α → ℝ} {z₀ : α → ℝ} {g : ℕ → ℝ}
    (hle : ∀ t : ℕ, c * ‖z t - z₀‖ ^ 2 ≤ g t)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 z₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hSq : Tendsto (fun t ↦ ‖z t - z₀‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ sq_nonneg ‖z t - z₀‖)
      (fun t ↦ (le_div_iff₀' hc).mpr (hle t)) ?_
    simpa using hg.div_const c
  have hSqrt : Tendsto (fun t ↦ Real.sqrt (‖z t - z₀‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hSq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hSqrt

/-- When $Q \succ 0$, the one-step Lyapunov decrease drives the tube and control tracking
deviations $y_{t,0}^* - y_{\mathrm{s},t}^*$ and $u_{t,0}^* - u_{\mathrm{s},t}^*$ to $0$ as
$t \to \infty$. -/
theorem tendsto_tube_sub_rci_zero
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosDef)
    {L : ℕ → ℝ}
    {y₀_seq y_s_seq : ℕ → m → ℝ}
    {u₀_seq u_s_seq : ℕ → v × n_u → ℝ}
    (hL_nonneg : ∀ t : ℕ, 0 ≤ L t)
    (hL_step : ∀ t : ℕ,
      L (t + 1) + trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t) ≤ L t) :
    Tendsto (fun t ↦ y₀_seq t - y_s_seq t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ u₀_seq t - u_s_seq t) atTop (𝓝 0) := by
  have hStageZero := (tendsto_trackingStageCost_zero hQ.posSemidef hL_nonneg hL_step).2
  obtain ⟨c, hc_pos, hbound⟩ := exists_pos_mul_norm_sq_le_trackingStageCost hQ
  refine ⟨tendsto_of_mul_norm_sub_sq_le hc_pos (fun t ↦ by
      simpa using (hbound (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t)).1) hStageZero,
    tendsto_of_mul_norm_sub_sq_le hc_pos (fun t ↦ by
      simpa using (hbound (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t)).2) hStageZero⟩

/-! ### Assumption 2: Strict Convexity of $\ell$ and Uniqueness of the Optimal RCI Pair -/

/-- Strict convexity of the RCI stage cost $(y, u) \mapsto \ell(y, u, r)$ on
`rciParameterSet`. -/
def IsStrictlyConvexRCIStageCost
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ) (r : n_z → ℝ) : Prop :=
  StrictConvexOn ℝ (rciParameterSet A B F E V U d 𝒳 𝒰) (fun yu ↦ ℓ yu.1 yu.2 r)

/-- Definitional expansion of `IsStrictlyConvexRCIStageCost`. -/
theorem isStrictlyConvexRCIStageCost_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ) (r : n_z → ℝ) :
    IsStrictlyConvexRCIStageCost A B F E V U d 𝒳 𝒰 ℓ r =
      StrictConvexOn ℝ (rciParameterSet A B F E V U d 𝒳 𝒰) (fun yu ↦ ℓ yu.1 yu.2 r) := by
  unfold IsStrictlyConvexRCIStageCost; rfl

/-- When `IsStrictlyConvexRCIStageCost` holds, the optimal RCI parameter pair
$(y_{\mathrm{o}}(r), u_{\mathrm{o}}(r))$ is unique. -/
theorem isOptimalRCI_unique_of_strictConvexOn
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ} {r : n_z → ℝ}
    (hstrict : IsStrictlyConvexRCIStageCost A B F E V U d 𝒳 𝒰 ℓ r)
    {y₁ y₂ : m → ℝ} {u₁ u₂ : v × n_u → ℝ}
    (hopt₁ : IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r y₁ u₁)
    (hopt₂ : IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r y₂ u₂) :
    (y₁, u₁) = (y₂, u₂) := by
  rw [isStrictlyConvexRCIStageCost_def] at hstrict
  rw [isOptimalRCI_def] at hopt₁ hopt₂
  by_contra hne
  have hmid_mem :
      ((2⁻¹ : ℝ) • (y₁, u₁) + (2⁻¹ : ℝ) • (y₂, u₂)) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 :=
    hstrict.1 hopt₁.1 hopt₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hmid_lt :=
    hstrict.2 hopt₁.1 hopt₂.1 hne (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
  have hle₁ := hopt₁.2 ((2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂)
    ((2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂) hmid_mem
  have hle₂ := hopt₂.2 y₁ u₁ hopt₁.1
  have hle₃ := hopt₁.2 y₂ u₂ hopt₂.1
  change ℓ ((2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂) ((2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂) r <
    (2⁻¹ : ℝ) * ℓ y₁ u₁ r + (2⁻¹ : ℝ) * ℓ y₂ u₂ r at hmid_lt
  linarith

/-! ### Sublevel Boundedness and Minimizer Convergence under Assumption 2 -/

private lemma exists_pos_gap_on_sphere_of_strictConvexOn
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ} {r : n_z → ℝ}
    {y_o : m → ℝ} {u_o : v × n_u → ℝ}
    (h𝒳_closed : IsClosed 𝒳) (h𝒰_closed : IsClosed 𝒰)
    (hopt_o : IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r y_o u_o)
    (hstrict : IsStrictlyConvexRCIStageCost A B F E V U d 𝒳 𝒰 ℓ r)
    (hℓ_cont : Continuous (fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ z ∈ rciParameterSet A B F E V U d 𝒳 𝒰, dist z (y_o, u_o) < ε) ∨
      ∃ δ > 0, ∀ z ∈ rciParameterSet A B F E V U d 𝒳 𝒰,
        ε ≤ dist z (y_o, u_o) →
          (dist z (y_o, u_o) / ε) * δ ≤ ℓ z.1 z.2 r - ℓ y_o u_o r := by
  let S := rciParameterSet A B F E V U d 𝒳 𝒰
  let z₀ : (m → ℝ) × (v × n_u → ℝ) := (y_o, u_o)
  have hS_closed : IsClosed S := isClosed_rciParameterSet A B F E V U d h𝒳_closed h𝒰_closed
  have hstrict' : StrictConvexOn ℝ S (fun yu ↦ ℓ yu.1 yu.2 r) :=
    (isStrictlyConvexRCIStageCost_def A B F E V U d 𝒳 𝒰 ℓ r).mp hstrict
  have hopt_o' := (isOptimalRCI_def A B F E V U d 𝒳 𝒰 ℓ r y_o u_o).mp hopt_o
  let K : Set ((m → ℝ) × (v × n_u → ℝ)) := S ∩ Metric.sphere z₀ ε
  have hproj : ∀ z ∈ S, ε ≤ dist z z₀ →
      let θ : ℝ := ε / dist z z₀
      0 < θ ∧ θ ≤ 1 ∧ ((1 - θ) • z₀ + θ • z) ∈ K := by
    intro z hz hge
    have hdist_pos : 0 < dist z z₀ := lt_of_lt_of_le hε hge
    let θ : ℝ := ε / dist z z₀
    have hθ_pos : 0 < θ := div_pos hε hdist_pos
    have hθ_le : θ ≤ 1 := (div_le_one hdist_pos).mpr hge
    refine ⟨hθ_pos, hθ_le, hstrict'.1 hopt_o'.1 hz (sub_nonneg.mpr hθ_le) hθ_pos.le
      (sub_add_cancel 1 θ), ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsub : (1 - θ) • z₀ + θ • z - z₀ = θ • (z - z₀) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hθ_pos.le, ← dist_eq_norm]
    exact div_mul_cancel₀ ε hdist_pos.ne'
  by_cases hK_ne : K.Nonempty
  · right
    have hK_compact : IsCompact K := (isCompact_sphere z₀ ε).inter_left hS_closed
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      hK_compact.exists_isMinOn hK_ne hℓ_cont.continuousOn
    have hw₀_ne : w₀ ≠ z₀ := by
      intro h
      have hs : dist w₀ z₀ = ε := Metric.mem_sphere.mp hw₀_mem.2
      rw [h, dist_self] at hs
      linarith
    have hδ_pos : 0 < ℓ w₀.1 w₀.2 r - ℓ y_o u_o r := by
      have hle : ℓ y_o u_o r ≤ ℓ w₀.1 w₀.2 r := hopt_o'.2 w₀.1 w₀.2 hw₀_mem.1
      have hne : ℓ y_o u_o r ≠ ℓ w₀.1 w₀.2 r := by
        intro heq
        have hw₀_opt : IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r w₀.1 w₀.2 := by
          rw [isOptimalRCI_def]
          exact ⟨hw₀_mem.1, fun y' u' hmem' ↦ heq ▸ hopt_o'.2 y' u' hmem'⟩
        have hEq := isOptimalRCI_unique_of_strictConvexOn hstrict hw₀_opt hopt_o
        exact hw₀_ne hEq
      exact sub_pos.mpr (lt_of_le_of_ne hle hne)
    refine ⟨ℓ w₀.1 w₀.2 r - ℓ y_o u_o r, hδ_pos, fun z hz hge ↦ ?_⟩
    obtain ⟨hθ_pos, hθ_le, hw_mem⟩ := hproj z hz hge
    set θ : ℝ := ε / dist z z₀
    have hdist_pos : 0 < dist z z₀ := lt_of_lt_of_le hε hge
    have hmin_le : ℓ w₀.1 w₀.2 r ≤ ℓ ((1 - θ) • z₀ + θ • z).1 ((1 - θ) • z₀ + θ • z).2 r :=
      hw₀_min hw_mem
    have hconv_le :
        ℓ ((1 - θ) • z₀ + θ • z).1 ((1 - θ) • z₀ + θ • z).2 r ≤
          (1 - θ) * ℓ y_o u_o r + θ * ℓ z.1 z.2 r :=
      hstrict'.convexOn.2 hopt_o'.1 hz (sub_nonneg.mpr hθ_le) hθ_pos.le (sub_add_cancel 1 θ)
    have hθ_gap : ℓ w₀.1 w₀.2 r - ℓ y_o u_o r ≤ θ * (ℓ z.1 z.2 r - ℓ y_o u_o r) := by linarith
    have hinv_pos : 0 < dist z z₀ / ε := div_pos hdist_pos hε
    have hmul := mul_le_mul_of_nonneg_left hθ_gap hinv_pos.le
    have hcancel : (dist z z₀ / ε) * θ = 1 := by
      dsimp only [θ]
      field_simp [hε.ne', hdist_pos.ne']
    calc
      (dist z z₀ / ε) * (ℓ w₀.1 w₀.2 r - ℓ y_o u_o r)
          ≤ (dist z z₀ / ε) * (θ * (ℓ z.1 z.2 r - ℓ y_o u_o r)) := hmul
      _ = ((dist z z₀ / ε) * θ) * (ℓ z.1 z.2 r - ℓ y_o u_o r) := by ring
      _ = ℓ z.1 z.2 r - ℓ y_o u_o r := by rw [hcancel, one_mul]
  · left
    intro z hz
    by_contra hlt
    push Not at hlt
    obtain ⟨_, _, hw_mem⟩ := hproj z hz hlt
    exact hK_ne ⟨_, hw_mem⟩

/-- Sublevel-set boundedness under Assumption 2 (`IsStrictlyConvexRCIStageCost`): in finite
dimensions, if $\mathcal{X}, \mathcal{U}$ are closed and $\ell(\cdot, \cdot, r)$ is continuous and
strictly convex on `rciParameterSet` with minimizer $(y_{\mathrm{o}}, u_{\mathrm{o}})$, then every
sublevel set $\{(y, u) \in \mathrm{rciParameterSet} \mid \ell(y, u, r) \le M\}$ is contained in a
closed ball around $(y_{\mathrm{o}}, u_{\mathrm{o}})$. -/
theorem exists_mem_closedBall_of_strictConvexOn
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ} {r : n_z → ℝ}
    {y_o : m → ℝ} {u_o : v × n_u → ℝ}
    (h𝒳_closed : IsClosed 𝒳) (h𝒰_closed : IsClosed 𝒰)
    (hopt_o : IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r y_o u_o)
    (hstrict : IsStrictlyConvexRCIStageCost A B F E V U d 𝒳 𝒰 ℓ r)
    (hℓ_cont : Continuous (fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r))
    (M : ℝ) :
    ∃ R : ℝ, ∀ y u, (y, u) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 →
      ℓ y u r ≤ M → (y, u) ∈ Metric.closedBall (y_o, u_o) R := by
  rcases exists_pos_gap_on_sphere_of_strictConvexOn h𝒳_closed h𝒰_closed hopt_o hstrict hℓ_cont
      zero_lt_one with hsmall | ⟨δ, hδ_pos, hgap⟩
  · refine ⟨1, fun y u hmem _ ↦ ?_⟩
    rw [Metric.mem_closedBall]
    exact (hsmall (y, u) hmem).le
  · refine ⟨max 1 ((M - ℓ y_o u_o r) / δ), fun y u hmem hle ↦ ?_⟩
    rw [Metric.mem_closedBall]
    by_cases hlt : dist (y, u) (y_o, u_o) < 1
    · exact hlt.le.trans (le_max_left _ _)
    · push Not at hlt
      have h1 := hgap (y, u) hmem hlt
      rw [div_one] at h1
      have h2 : dist (y, u) (y_o, u_o) * δ ≤ M - ℓ y_o u_o r := by linarith
      exact ((le_div_iff₀ hδ_pos).mpr h2).trans (le_max_right _ _)

/-- Convergence of the optimal tube and artificial RCI minimizers once the optimal CCTMPC cost
$\mathcal{C}^*(x_t, r)$ converges to $\mathcal{C}_{\mathrm{o}}(r)$, assuming only Assumption 2
(`IsStrictlyConvexRCIStageCost`) and continuity of $\ell(\cdot, \cdot, r)$ on closed constraints
$\mathcal{X}, \mathcal{U}$. -/
theorem tendsto_minimizers_of_tendsto_implementedCCTMPCValue
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef)
    (h𝒳_closed : IsClosed 𝒳) (h𝒰_closed : IsClosed 𝒰)
    {γ : ℝ} {N : ℕ} {r : n_z → ℝ}
    {y_o : m → ℝ} {u_o : v × n_u → ℝ}
    (hopt_o : IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r y_o u_o)
    (hstrict : IsStrictlyConvexRCIStageCost A B F E V U d 𝒳 𝒰 ℓ r)
    (hℓ_cont : Continuous (fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r))
    {x_seq : ℕ → n_x → ℝ}
    {y_seq : ℕ → ℕ → m → ℝ} {u_seq : ℕ → ℕ → v × n_u → ℝ}
    {y_s_seq : ℕ → m → ℝ} {u_s_seq : ℕ → v × n_u → ℝ}
    (hopt_seq : ∀ t : ℕ,
      IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r
        (y_seq t) (u_seq t) (y_s_seq t) (u_s_seq t))
    (hC_tendsto : Tendsto
      (fun t ↦ implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r)
      atTop (𝓝 (optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r))) :
    Tendsto (fun t ↦ cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r)
        atTop (𝓝 0) ∧
      Tendsto y_s_seq atTop (𝓝 y_o) ∧
      Tendsto u_s_seq atTop (𝓝 u_o) ∧
      ∀ k ≤ N,
        Tendsto (fun t ↦ y_seq t k) atTop (𝓝 y_o) ∧
          Tendsto (fun t ↦ u_seq t k) atTop (𝓝 u_o) := by
  have hCo_eq : optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r = ℓ y_o u_o r :=
    optimalRCIValue_eq_of_isOptimalRCI hopt_o
  have hopt_o' := (isOptimalRCI_def A B F E V U d 𝒳 𝒰 ℓ r y_o u_o).mp hopt_o
  have hL_tendsto :
      Tendsto (fun t ↦ cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r)
        atTop (𝓝 0) := by
    have hsub := hC_tendsto.sub_const (optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r)
    simpa only [sub_self, ← cctmpcLyapunov_def] using hsub
  have hL_eq :
      ∀ t : ℕ,
        cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r =
          (ℓ (y_s_seq t) (u_s_seq t) r - ℓ y_o u_o r) +
            (∑ k ∈ Finset.range N,
              trackingStageCost Q (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t)) +
            trackingStageCost P (y_seq t N) (u_seq t N) (y_s_seq t) (u_s_seq t) := by
    intro t
    rw [cctmpcLyapunov_def, implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC (hopt_seq t),
      hCo_eq, implementedCCTMPCObj_def]
    ring
  have h_rci_mem :
      ∀ t : ℕ, (y_s_seq t, u_s_seq t) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 := by
    intro t
    have ht := (isOptimalImplementedCCTMPC_def A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r
      (y_seq t) (u_seq t) (y_s_seq t) (u_s_seq t)).mp (hopt_seq t)
    exact mem_rciParameterSet_iff.mpr (isFeasibleImplementedCCTMPC_iff.mp ht.1).2.1
  have h_sum_nonneg :
      ∀ t : ℕ,
        0 ≤ ∑ k ∈ Finset.range N,
          trackingStageCost Q (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t) :=
    fun t ↦ Finset.sum_nonneg fun k _ ↦
      trackingStageCost_nonneg hQ.posSemidef (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t)
  have h_term_nonneg :
      ∀ t : ℕ, 0 ≤ trackingStageCost P (y_seq t N) (u_seq t N) (y_s_seq t) (u_s_seq t) :=
    fun t ↦ trackingStageCost_nonneg hP.posSemidef
      (y_seq t N) (u_seq t N) (y_s_seq t) (u_s_seq t)
  have h_rci_nonneg :
      ∀ t : ℕ, 0 ≤ ℓ (y_s_seq t) (u_s_seq t) r - ℓ y_o u_o r :=
    fun t ↦ sub_nonneg.mpr (hopt_o'.2 (y_s_seq t) (u_s_seq t) (h_rci_mem t))
  have h_gap_le_L :
      ∀ t : ℕ, ℓ (y_s_seq t) (u_s_seq t) r - ℓ y_o u_o r ≤
        cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r := by
    intro t
    have h2 := h_sum_nonneg t
    have h3 := h_term_nonneg t
    rw [hL_eq t]
    linarith
  have hyu_s_tendsto :
      Tendsto (fun t ↦ (y_s_seq t, u_s_seq t)) atTop (𝓝 (y_o, u_o)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_pos_gap_on_sphere_of_strictConvexOn h𝒳_closed h𝒰_closed hopt_o hstrict hℓ_cont
        hε with hsmall | ⟨δ, hδ_pos, hgap⟩
    · exact ⟨0, fun t _ ↦ hsmall (y_s_seq t, u_s_seq t) (h_rci_mem t)⟩
    · obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hL_tendsto) δ hδ_pos
      refine ⟨T, fun t ht ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have h1 := hgap (y_s_seq t, u_s_seq t) (h_rci_mem t) hlt
      have hge1 : 1 ≤ dist (y_s_seq t, u_s_seq t) (y_o, u_o) / ε :=
        (one_le_div hε).mpr hlt
      have hδ_le : δ ≤ ℓ (y_s_seq t) (u_s_seq t) r - ℓ y_o u_o r := by
        calc
          δ = 1 * δ := (one_mul δ).symm
          _ ≤ (dist (y_s_seq t, u_s_seq t) (y_o, u_o) / ε) * δ :=
            mul_le_mul_of_nonneg_right hge1 hδ_pos.le
          _ ≤ ℓ (y_s_seq t) (u_s_seq t) r - ℓ y_o u_o r := h1
      have hLt : cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r < δ := by
        have hd := hT t ht
        rw [Real.dist_eq, sub_zero] at hd
        exact (le_abs_self _).trans_lt hd
      linarith [h_gap_le_L t]
  have hy_s_tendsto : Tendsto y_s_seq atTop (𝓝 y_o) :=
    (continuous_fst.tendsto (y_o, u_o)).comp hyu_s_tendsto
  have hu_s_tendsto : Tendsto u_s_seq atTop (𝓝 u_o) :=
    (continuous_snd.tendsto (y_o, u_o)).comp hyu_s_tendsto
  refine ⟨hL_tendsto, hy_s_tendsto, hu_s_tendsto, fun k hk ↦ ?_⟩
  rcases lt_or_eq_of_le hk with hk_lt | hk_eq
  · obtain ⟨c_Q, hc_Q, hQ_bound⟩ := exists_pos_mul_norm_sq_le_trackingStageCost hQ
    have hstage_le_L :
        ∀ t : ℕ,
          trackingStageCost Q (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t) ≤
            cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ N (x_seq t) r := by
      intro t
      have h_in_sum :
          trackingStageCost Q (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t) ≤
            ∑ j ∈ Finset.range N,
              trackingStageCost Q (y_seq t j) (u_seq t j) (y_s_seq t) (u_s_seq t) :=
        Finset.single_le_sum
          (fun j _ ↦ trackingStageCost_nonneg hQ.posSemidef
            (y_seq t j) (u_seq t j) (y_s_seq t) (u_s_seq t))
          (Finset.mem_range.mpr hk_lt)
      have h1 := h_rci_nonneg t
      have h3 := h_term_nonneg t
      rw [hL_eq t]
      linarith
    have hy_sub : Tendsto (fun t ↦ y_seq t k - y_s_seq t) atTop (𝓝 0) :=
      tendsto_of_mul_norm_sub_sq_le hc_Q (fun t ↦ by
        simpa using ((hQ_bound (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t)).1).trans
          (hstage_le_L t)) hL_tendsto
    have hu_sub : Tendsto (fun t ↦ u_seq t k - u_s_seq t) atTop (𝓝 0) :=
      tendsto_of_mul_norm_sub_sq_le hc_Q (fun t ↦ by
        simpa using ((hQ_bound (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t)).2).trans
          (hstage_le_L t)) hL_tendsto
    refine ⟨?_, ?_⟩
    · simpa using hy_sub.add hy_s_tendsto
    · simpa using hu_sub.add hu_s_tendsto
  · subst hk_eq
    obtain ⟨c_P, hc_P, hP_bound⟩ := exists_pos_mul_norm_sq_le_trackingStageCost hP
    have hterm_le_L :
        ∀ t : ℕ,
          trackingStageCost P (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t) ≤
            cctmpcLyapunov A B F E V U d 𝒳 𝒰 ℓ P Q γ k (x_seq t) r := by
      intro t
      have h1 := h_rci_nonneg t
      have h2 := h_sum_nonneg t
      rw [hL_eq t]
      linarith
    have hy_sub : Tendsto (fun t ↦ y_seq t k - y_s_seq t) atTop (𝓝 0) :=
      tendsto_of_mul_norm_sub_sq_le hc_P (fun t ↦ by
        simpa using ((hP_bound (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t)).1).trans
          (hterm_le_L t)) hL_tendsto
    have hu_sub : Tendsto (fun t ↦ u_seq t k - u_s_seq t) atTop (𝓝 0) :=
      tendsto_of_mul_norm_sub_sq_le hc_P (fun t ↦ by
        simpa using ((hP_bound (y_seq t k) (u_seq t k) (y_s_seq t) (u_s_seq t)).2).trans
          (hterm_le_L t)) hL_tendsto
    refine ⟨?_, ?_⟩
    · simpa using hy_sub.add hy_s_tendsto
    · simpa using hu_sub.add hu_s_tendsto

/-- Geometric Lyapunov decay: if the one-step Lyapunov decrease inequality
$\mathcal{L}_{t+1} + s_Q(y_{t,0}^*, u_{t,0}^*, y_{\mathrm{s},t}^*, u_{\mathrm{s},t}^*) \le
\mathcal{L}_t$ is paired with the observability/dominance bound
$\mathcal{L}_t \le \kappa \, s_Q(y_{t,0}^*, u_{t,0}^*, y_{\mathrm{s},t}^*, u_{\mathrm{s},t}^*)$
for some $\kappa > 1$, then $\mathcal{L}_t \le (1 - \kappa^{-1})^t \mathcal{L}_0$ and
$\lim_{t \to \infty} \mathcal{L}_t = 0$. -/
theorem cctmpcLyapunov_geometric_decay_and_convergence
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    {L : ℕ → ℝ}
    {y₀_seq y_s_seq : ℕ → m → ℝ}
    {u₀_seq u_s_seq : ℕ → v × n_u → ℝ}
    {κ : ℝ} (hκ : 1 < κ)
    (hL_nonneg : ∀ t : ℕ, 0 ≤ L t)
    (hL_step : ∀ t : ℕ,
      L (t + 1) + trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t) ≤ L t)
    (hL_dom : ∀ t : ℕ,
      L t ≤ κ * trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t)) :
    (∀ t : ℕ, L t ≤ (1 - κ⁻¹) ^ t * L 0) ∧
      Tendsto L atTop (𝓝 0) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hrate_nonneg : 0 ≤ 1 - κ⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hκ.le)
  have hrate_lt_one : 1 - κ⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hκ_pos)
  have hpow : ∀ t : ℕ, L t ≤ (1 - κ⁻¹) ^ t * L 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstage : κ⁻¹ * L t ≤
          trackingStageCost Q (y₀_seq t) (u₀_seq t) (y_s_seq t) (u_s_seq t) := by
        rw [inv_mul_le_iff₀ hκ_pos]
        exact hL_dom t
      have hstep := hL_step t
      have hnext : L (t + 1) ≤ (1 - κ⁻¹) * L t := by linarith
      calc
        L (t + 1) ≤ (1 - κ⁻¹) * L t := hnext
        _ ≤ (1 - κ⁻¹) * ((1 - κ⁻¹) ^ t * L 0) :=
          mul_le_mul_of_nonneg_left ih hrate_nonneg
        _ = (1 - κ⁻¹) ^ (t + 1) * L 0 := by rw [pow_succ', mul_assoc]
  refine ⟨hpow, ?_⟩
  refine squeeze_zero hL_nonneg hpow ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate_nonneg hrate_lt_one).mul_const (L 0)

end AsymptoticStability

end Papers.arxiv_2405_03629
