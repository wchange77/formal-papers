module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anilkumar Parsi, Marcell Bartos, Amber
   Srivastava, Sebastien Gros, Roy S. Smith, "Once upon a time step: A closed-loop approach to
   robust MPC design", arXiv:2303.11021 (v1), https://arxiv.org/abs/2303.11021v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Closed-Loop Robust MPC: Plant Model, Nominal Rollout, and Online MPC Feasibility

Formalization of the uncertain linear fractional transformation (LFT) plant model, polytopic
uncertainty/disturbance/constraint sets, nominal rollout, tightened online MPC feasibility,
terminal set parameterization, and flexible online MPC formulation from Anilkumar Parsi, Marcell
Bartos, Amber Srivastava, Sebastien Gros, and Roy S. Smith, *Once upon a time step: A closed-loop
approach to robust MPC design* (`arXiv:2303.11021v1`, `CLR_main.tex`,
Sections 2, 3, 5.1, and 5.4.1).

## Main declarations

- `Papers.arxiv_2303_11021.UncertainLFTPlant` and its channel, dynamics, polytopic set,
  Euclidean bridge, and terminal-set API (`outputChan`, `nomStep`, `step`, `step_eq_expanded`,
  `uncertaintySet`, `disturbanceSet`, `constraintSet`, `euclidDisturbanceSet`,
  `euclidConstraintSet`, `termSetMatrix`, `termSetRhs`, `mem_matrixPolyhedron_termSet_iff`).
- `Papers.arxiv_2303_11021.nomRollout`, `nomRollout_eq_pow_add_sum`.
- `Papers.arxiv_2303_11021.IsOnlineMPCFeasible`, `feasibleInputSeqs`, `feasibleFirstInputs`,
  `first_mem_feasibleFirstInputs`.
- `Papers.arxiv_2303_11021.IsFlexMPCFeasible`, `flexFeasibleInputSeqs`,
  `flexFeasibleFirstInputs`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2303_11021

/-! ### 1. Uncertain LTI System with LFT Uncertainty and Terminal Set Parameterization -/

/-- Discrete-time linear time-invariant plant with linear fractional transformation (LFT)
uncertainty $\Delta_k \in \mathcal{P} = \mathrm{co}\{\Delta^1, \dots, \Delta^{n_\Delta}\}$,
polytopic disturbance set $\mathcal{W} = \{w \mid H_w w \le h_w\}$, and coupled polytopic
state-input constraint set $\mathcal{C} = \{(x, u) \mid F x + G u \le b\}$. -/
@[ext]
structure UncertainLFTPlant (n_x n_u n_p n_w n_Δ n_Hw n_c : ℕ) where
  /-- Nominal state transition matrix $A \in \mathbb{R}^{n_x \times n_x}$. -/
  A : Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Nominal control input matrix $B \in \mathbb{R}^{n_x \times n_u}$. -/
  B : Matrix (Fin n_x) (Fin n_u) ℝ
  /-- Uncertainty input matrix $B_p \in \mathbb{R}^{n_x \times n_p}$. -/
  Bp : Matrix (Fin n_x) (Fin n_p) ℝ
  /-- Disturbance input matrix $B_w \in \mathbb{R}^{n_x \times n_w}$. -/
  Bw : Matrix (Fin n_x) (Fin n_w) ℝ
  /-- Uncertainty output state matrix $D_x \in \mathbb{R}^{n_p \times n_x}$. -/
  Dx : Matrix (Fin n_p) (Fin n_x) ℝ
  /-- Uncertainty output control matrix $D_u \in \mathbb{R}^{n_p \times n_u}$. -/
  Du : Matrix (Fin n_p) (Fin n_u) ℝ
  /-- Uncertainty output disturbance feedthrough matrix $D_w \in \mathbb{R}^{n_p \times n_w}$. -/
  Dw : Matrix (Fin n_p) (Fin n_w) ℝ
  /-- Vertex family $\{\Delta^j\}_{j=1}^{n_\Delta}$ generating $\mathcal{P}$. -/
  ΔVert : Fin n_Δ → Matrix (Fin n_p) (Fin n_p) ℝ
  /-- Half-space matrix $H_w \in \mathbb{R}^{n_{H_w} \times n_w}$ defining $\mathcal{W}$. -/
  Hw : Matrix (Fin n_Hw) (Fin n_w) ℝ
  /-- Half-space right-hand side $h_w \in \mathbb{R}^{n_{H_w}}$ defining $\mathcal{W}$. -/
  hw : Fin n_Hw → ℝ
  /-- State constraint matrix $F \in \mathbb{R}^{n_c \times n_x}$ defining $\mathcal{C}$. -/
  F : Matrix (Fin n_c) (Fin n_x) ℝ
  /-- Input constraint matrix $G \in \mathbb{R}^{n_c \times n_u}$ defining $\mathcal{C}$. -/
  G : Matrix (Fin n_c) (Fin n_u) ℝ
  /-- Constraint right-hand side $b \in \mathbb{R}^{n_c}$ defining $\mathcal{C}$. -/
  b : Fin n_c → ℝ

namespace UncertainLFTPlant

variable {n_x n_u n_p n_w n_Δ n_Hw n_c : ℕ}
  (sys : UncertainLFTPlant n_x n_u n_p n_w n_Δ n_Hw n_c)

/-- Uncertainty output channel $q_k = D_x x_k + D_u u_k + D_w w_k$. -/
def outputChan (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_w → ℝ) : Fin n_p → ℝ :=
  sys.Dx *ᵥ x + sys.Du *ᵥ u + sys.Dw *ᵥ w

/-- Definitional equality for `UncertainLFTPlant.outputChan`. -/
lemma outputChan_def (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_w → ℝ) :
    sys.outputChan x u w = sys.Dx *ᵥ x + sys.Du *ᵥ u + sys.Dw *ᵥ w := rfl

/-- Coordinatewise evaluation of `UncertainLFTPlant.outputChan`. -/
@[simp, grind =] lemma outputChan_apply (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_w → ℝ)
    (i : Fin n_p) : sys.outputChan x u w i = (sys.Dx *ᵥ x + sys.Du *ᵥ u + sys.Dw *ᵥ w) i := rfl

/-- Zero evaluation of `UncertainLFTPlant.outputChan`. -/
@[simp] lemma outputChan_zero : sys.outputChan 0 0 0 = 0 := by simp [outputChan_def]

/-- Nominal (perturbation- and disturbance-free) state update $x_{k+1} = A x_k + B u_k$. -/
def nomStep (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) : Fin n_x → ℝ := sys.A *ᵥ x + sys.B *ᵥ u

/-- Definitional equality for `UncertainLFTPlant.nomStep`. -/
lemma nomStep_def (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    sys.nomStep x u = sys.A *ᵥ x + sys.B *ᵥ u := rfl

/-- Coordinatewise evaluation of `UncertainLFTPlant.nomStep`. -/
@[simp, grind =] lemma nomStep_apply (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (i : Fin n_x) :
    sys.nomStep x u i = (sys.A *ᵥ x + sys.B *ᵥ u) i := rfl

/-- Zero evaluation of `UncertainLFTPlant.nomStep`. -/
@[simp] lemma nomStep_zero : sys.nomStep 0 0 = 0 := by simp [nomStep_def]

/-- Uncertain LFT state update
$x_{k+1} = A x_k + B u_k + B_p \Delta_k (D_x x_k + D_u u_k + D_w w_k) + B_w w_k$. -/
def step (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_w → ℝ)
    (Δ : Matrix (Fin n_p) (Fin n_p) ℝ) : Fin n_x → ℝ :=
  sys.A *ᵥ x + sys.B *ᵥ u + sys.Bp *ᵥ (Δ *ᵥ sys.outputChan x u w) + sys.Bw *ᵥ w

/-- Definitional equality for `UncertainLFTPlant.step`. -/
lemma step_def (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_w → ℝ)
    (Δ : Matrix (Fin n_p) (Fin n_p) ℝ) : sys.step x u w Δ =
      sys.A *ᵥ x + sys.B *ᵥ u + sys.Bp *ᵥ (Δ *ᵥ sys.outputChan x u w) + sys.Bw *ᵥ w := rfl

/-- Coordinatewise evaluation of `UncertainLFTPlant.step`. -/
@[simp, grind =] lemma step_apply (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_w → ℝ)
    (Δ : Matrix (Fin n_p) (Fin n_p) ℝ) (i : Fin n_x) : sys.step x u w Δ i =
      (sys.A *ᵥ x + sys.B *ᵥ u + sys.Bp *ᵥ (Δ *ᵥ sys.outputChan x u w) + sys.Bw *ᵥ w) i := rfl

/-- Under zero disturbance and zero model uncertainty, `UncertainLFTPlant.step` reduces to
`UncertainLFTPlant.nomStep`. -/
@[simp] lemma step_zero_zero (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    sys.step x u 0 0 = sys.nomStep x u := by simp [step_def, nomStep_def]

/-- Expanded affine-in-`(x, u, w)` form of `UncertainLFTPlant.step` for fixed uncertainty `Δ`. -/
theorem step_eq_expanded (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (w : Fin n_w → ℝ)
    (Δ : Matrix (Fin n_p) (Fin n_p) ℝ) : sys.step x u w Δ =
      (sys.A + sys.Bp * Δ * sys.Dx) *ᵥ x + (sys.B + sys.Bp * Δ * sys.Du) *ᵥ u +
        (sys.Bw + sys.Bp * Δ * sys.Dw) *ᵥ w := by
  rw [step_def, outputChan_def]
  simp only [mulVec_add, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- Polytopic uncertainty set $\mathcal{P} = \mathrm{co}\{\Delta^1, \dots, \Delta^{n_\Delta}\}$
generated by `sys.ΔVert`. -/
def uncertaintySet : Set (Matrix (Fin n_p) (Fin n_p) ℝ) := convexHull ℝ (Set.range sys.ΔVert)

/-- Definitional equality for `UncertainLFTPlant.uncertaintySet`. -/
lemma uncertaintySet_def : sys.uncertaintySet = convexHull ℝ (Set.range sys.ΔVert) := rfl

/-- Membership characterization for `UncertainLFTPlant.uncertaintySet`. -/
@[simp, grind =] lemma mem_uncertaintySet_iff {Δ : Matrix (Fin n_p) (Fin n_p) ℝ} :
    Δ ∈ sys.uncertaintySet ↔ Δ ∈ convexHull ℝ (Set.range sys.ΔVert) := Iff.rfl

/-- `UncertainLFTPlant.uncertaintySet` is convex over `ℝ`. -/
theorem convex_uncertaintySet : Convex ℝ sys.uncertaintySet :=
  convex_convexHull ℝ (Set.range sys.ΔVert)

/-- Every generator vertex `sys.ΔVert j` belongs to `UncertainLFTPlant.uncertaintySet`. -/
theorem vertex_mem_uncertaintySet (j : Fin n_Δ) : sys.ΔVert j ∈ sys.uncertaintySet :=
  subset_convexHull ℝ (Set.range sys.ΔVert) ⟨j, rfl⟩

/-- Polytopic exogenous disturbance set $\mathcal{W} = \{w \in \mathbb{R}^{n_w} \mid H_w w \le
h_w\}$. -/
def disturbanceSet : Set (Fin n_w → ℝ) := Matrix.matrixPolyhedron sys.Hw sys.hw

/-- Definitional equality for `UncertainLFTPlant.disturbanceSet`. -/
lemma disturbanceSet_def : sys.disturbanceSet = Matrix.matrixPolyhedron sys.Hw sys.hw := rfl

/-- Membership characterization for `UncertainLFTPlant.disturbanceSet`. -/
@[simp, grind =] lemma mem_disturbanceSet_iff {w : Fin n_w → ℝ} :
    w ∈ sys.disturbanceSet ↔ sys.Hw *ᵥ w ≤ sys.hw := Iff.rfl

/-- `UncertainLFTPlant.disturbanceSet` is convex over `ℝ`. -/
theorem convex_disturbanceSet : Convex ℝ sys.disturbanceSet :=
  Matrix.convex_matrixPolyhedron sys.Hw sys.hw

/-- `UncertainLFTPlant.disturbanceSet` is closed in the product topology. -/
theorem isClosed_disturbanceSet : IsClosed sys.disturbanceSet :=
  Matrix.isClosed_matrixPolyhedron sys.Hw sys.hw

/-- Coupled state-input polytopic constraint set
$\mathcal{C} = \{(x, u) \in \mathbb{R}^{n_x} \times \mathbb{R}^{n_u} \mid F x + G u \le b\}$. -/
def constraintSet : Set ((Fin n_x → ℝ) × (Fin n_u → ℝ)) :=
  {p | sys.F *ᵥ p.1 + sys.G *ᵥ p.2 ≤ sys.b}

/-- Definitional equality for `UncertainLFTPlant.constraintSet`. -/
lemma constraintSet_def :
    sys.constraintSet = {p | sys.F *ᵥ p.1 + sys.G *ᵥ p.2 ≤ sys.b} := rfl

/-- Membership characterization for `UncertainLFTPlant.constraintSet`. -/
@[simp, grind =] lemma mem_constraintSet_iff {p : (Fin n_x → ℝ) × (Fin n_u → ℝ)} :
    p ∈ sys.constraintSet ↔ sys.F *ᵥ p.1 + sys.G *ᵥ p.2 ≤ sys.b := Iff.rfl

/-- `UncertainLFTPlant.constraintSet` is convex over `ℝ`. -/
theorem convex_constraintSet : Convex ℝ sys.constraintSet := by
  intro p hp q hq a b' ha hb' hab c
  have hlin : (sys.F *ᵥ (a • p + b' • q).1 + sys.G *ᵥ (a • p + b' • q).2) c =
      a * (sys.F *ᵥ p.1 + sys.G *ᵥ p.2) c + b' * (sys.F *ᵥ q.1 + sys.G *ᵥ q.2) c := by
    change (sys.F *ᵥ (a • p.1 + b' • q.1) + sys.G *ᵥ (a • p.2 + b' • q.2)) c = _
    rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  calc (sys.F *ᵥ (a • p + b' • q).1 + sys.G *ᵥ (a • p + b' • q).2) c
      = a * (sys.F *ᵥ p.1 + sys.G *ᵥ p.2) c + b' * (sys.F *ᵥ q.1 + sys.G *ᵥ q.2) c := hlin
    _ ≤ a * sys.b c + b' * sys.b c :=
        add_le_add (mul_le_mul_of_nonneg_left (hp c) ha) (mul_le_mul_of_nonneg_left (hq c) hb')
    _ = sys.b c := by rw [← add_mul, hab, one_mul]

/-- `UncertainLFTPlant.constraintSet` is closed in the product topology. -/
theorem isClosed_constraintSet : IsClosed sys.constraintSet := by
  have heq : sys.constraintSet = ⋂ c : Fin n_c,
      {p : (Fin n_x → ℝ) × (Fin n_u → ℝ) | (sys.F *ᵥ p.1 + sys.G *ᵥ p.2) c ≤ sys.b c} := by
    ext p; simp [Pi.le_def]
  rw [heq]
  refine isClosed_iInter fun c ↦ isClosed_le ?_ continuous_const
  change Continuous fun p : (Fin n_x → ℝ) × (Fin n_u → ℝ) ↦
    (∑ j : Fin n_x, sys.F c j * p.1 j) + ∑ j : Fin n_u, sys.G c j * p.2 j
  fun_prop

/-- Euclidean-space counterpart of `UncertainLFTPlant.disturbanceSet` via `WithLp.equiv 2`. -/
def euclidDisturbanceSet : Set (EuclideanSpace ℝ (Fin n_w)) :=
  (WithLp.equiv 2 (Fin n_w → ℝ)) ⁻¹' sys.disturbanceSet

/-- Definitional equality for `UncertainLFTPlant.euclidDisturbanceSet`. -/
lemma euclidDisturbanceSet_def :
    sys.euclidDisturbanceSet = (WithLp.equiv 2 (Fin n_w → ℝ)) ⁻¹' sys.disturbanceSet := rfl

/-- Membership characterization for `UncertainLFTPlant.euclidDisturbanceSet`. -/
@[simp, grind =] lemma mem_euclidDisturbanceSet_iff {w : EuclideanSpace ℝ (Fin n_w)} :
    w ∈ sys.euclidDisturbanceSet ↔ WithLp.equiv 2 (Fin n_w → ℝ) w ∈ sys.disturbanceSet :=
  Iff.rfl

/-- `UncertainLFTPlant.euclidDisturbanceSet` is convex over `ℝ`. -/
theorem convex_euclidDisturbanceSet : Convex ℝ sys.euclidDisturbanceSet := by
  intro w₁ hw₁ w₂ hw₂ a b' ha hb' hab
  have hlin : WithLp.equiv 2 (Fin n_w → ℝ) (a • w₁ + b' • w₂) =
      a • WithLp.equiv 2 (Fin n_w → ℝ) w₁ + b' • WithLp.equiv 2 (Fin n_w → ℝ) w₂ := by
    ext i; rfl
  rw [mem_euclidDisturbanceSet_iff, hlin]; exact sys.convex_disturbanceSet hw₁ hw₂ ha hb' hab

private lemma continuous_withLpEquiv (d : ℕ) : Continuous (WithLp.equiv 2 (Fin d → ℝ)) :=
  continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i

/-- `UncertainLFTPlant.euclidDisturbanceSet` is closed in `EuclideanSpace ℝ (Fin n_w)`. -/
theorem isClosed_euclidDisturbanceSet : IsClosed sys.euclidDisturbanceSet :=
  sys.isClosed_disturbanceSet.preimage (continuous_withLpEquiv n_w)

/-- Euclidean-space counterpart of `UncertainLFTPlant.constraintSet` via `WithLp.equiv 2`. -/
def euclidConstraintSet : Set (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u)) :=
  {p | (WithLp.equiv 2 (Fin n_x → ℝ) p.1, WithLp.equiv 2 (Fin n_u → ℝ) p.2) ∈ sys.constraintSet}

/-- Definitional equality for `UncertainLFTPlant.euclidConstraintSet`. -/
lemma euclidConstraintSet_def : sys.euclidConstraintSet = {p |
    (WithLp.equiv 2 (Fin n_x → ℝ) p.1,
      WithLp.equiv 2 (Fin n_u → ℝ) p.2) ∈ sys.constraintSet} := rfl

/-- Membership characterization for `UncertainLFTPlant.euclidConstraintSet`. -/
@[simp, grind =] lemma mem_euclidConstraintSet_iff
    {p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u)} : p ∈ sys.euclidConstraintSet ↔
      (WithLp.equiv 2 (Fin n_x → ℝ) p.1,
        WithLp.equiv 2 (Fin n_u → ℝ) p.2) ∈ sys.constraintSet := Iff.rfl

/-- `UncertainLFTPlant.euclidConstraintSet` is convex over `ℝ`. -/
theorem convex_euclidConstraintSet : Convex ℝ sys.euclidConstraintSet := by
  intro p hp q hq a b' ha hb' hab
  have hlin : (WithLp.equiv 2 (Fin n_x → ℝ) (a • p + b' • q).1,
        WithLp.equiv 2 (Fin n_u → ℝ) (a • p + b' • q).2) =
      a • (WithLp.equiv 2 (Fin n_x → ℝ) p.1, WithLp.equiv 2 (Fin n_u → ℝ) p.2) +
        b' • (WithLp.equiv 2 (Fin n_x → ℝ) q.1, WithLp.equiv 2 (Fin n_u → ℝ) q.2) := by
    ext i <;> rfl
  rw [mem_euclidConstraintSet_iff, hlin]; exact sys.convex_constraintSet hp hq ha hb' hab

/-- `UncertainLFTPlant.euclidConstraintSet` is closed in
`EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u)`. -/
theorem isClosed_euclidConstraintSet : IsClosed sys.euclidConstraintSet :=
  sys.isClosed_constraintSet.preimage (((continuous_withLpEquiv n_x).comp continuous_fst).prodMk
    ((continuous_withLpEquiv n_u).comp continuous_snd))

/-- Terminal constraint matrix $Y \in \mathbb{R}^{(k'+1)n_c \times n_x}$ parameterized by
terminal state-feedback gain $K_Y$ and horizon $k' \in \mathbb{N}$ via stacked blocks
$(F + G K_Y)(A + B K_Y)^i$ for $i \in \{0, \dots, k'\}$. -/
def termSetMatrix (K_Y : Matrix (Fin n_u) (Fin n_x) ℝ) (k' : ℕ) :
    Matrix (Fin (k' + 1) × Fin n_c) (Fin n_x) ℝ :=
  Matrix.of fun (i, c) a ↦ ((sys.F + sys.G * K_Y) * (sys.A + sys.B * K_Y) ^ i.1) c a

/-- Definitional equality for `UncertainLFTPlant.termSetMatrix`. -/
lemma termSetMatrix_def (K_Y : Matrix (Fin n_u) (Fin n_x) ℝ) (k' : ℕ) : sys.termSetMatrix K_Y k' =
    Matrix.of fun (i, c) a ↦ ((sys.F + sys.G * K_Y) * (sys.A + sys.B * K_Y) ^ i.1) c a := rfl

/-- Entry evaluation of `UncertainLFTPlant.termSetMatrix`. -/
@[simp, grind =] lemma termSetMatrix_apply (K_Y : Matrix (Fin n_u) (Fin n_x) ℝ) (k' : ℕ)
    (p : Fin (k' + 1) × Fin n_c) (a : Fin n_x) : sys.termSetMatrix K_Y k' p a =
      ((sys.F + sys.G * K_Y) * (sys.A + sys.B * K_Y) ^ p.1.1) p.2 a := rfl

/-- Terminal constraint right-hand side $z \in \mathbb{R}^{(k'+1)n_c}$ repeating $b$ across all
$k' + 1$ invariance steps. -/
def termSetRhs (k' : ℕ) : Fin (k' + 1) × Fin n_c → ℝ := fun (_, c) ↦ sys.b c

/-- Definitional equality for `UncertainLFTPlant.termSetRhs`. -/
lemma termSetRhs_def (k' : ℕ) : sys.termSetRhs k' = fun (_, c) ↦ sys.b c := rfl

/-- Entry evaluation of `UncertainLFTPlant.termSetRhs`. -/
@[simp, grind =] lemma termSetRhs_apply (k' : ℕ) (p : Fin (k' + 1) × Fin n_c) :
    sys.termSetRhs k' p = sys.b p.2 := rfl

/-- Membership in `Matrix.matrixPolyhedron (sys.termSetMatrix K_Y k') (sys.termSetRhs k')`
is equivalent to `sys.constraintSet` satisfaction along the first `k' + 1` nominal closed-loop
steps under $u = K_Y x$. -/
theorem mem_matrixPolyhedron_termSet_iff (K_Y : Matrix (Fin n_u) (Fin n_x) ℝ) (k' : ℕ)
    (x : Fin n_x → ℝ) :
    x ∈ Matrix.matrixPolyhedron (sys.termSetMatrix K_Y k') (sys.termSetRhs k') ↔
      ∀ i : Fin (k' + 1), (((sys.A + sys.B * K_Y) ^ i.1) *ᵥ x,
        K_Y *ᵥ (((sys.A + sys.B * K_Y) ^ i.1) *ᵥ x)) ∈ sys.constraintSet := by
  rw [Matrix.mem_matrixPolyhedron_iff]
  simp only [Pi.le_def, Prod.forall, termSetRhs_apply, mem_constraintSet_iff]
  refine forall_congr' fun i ↦ forall_congr' fun c ↦ ?_
  have h1 : (sys.termSetMatrix K_Y k' *ᵥ x) (i, c) =
      (((sys.F + sys.G * K_Y) * (sys.A + sys.B * K_Y) ^ i.1) *ᵥ x) c := rfl
  rw [h1, Matrix.add_mul, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

end UncertainLFTPlant

/-! ### 2. Nominal Rollout and Online MPC Feasibility Sets -/

/-- Nominal predicted state trajectory $\hat{\mathbf{x}} = (\hat{x}_0, \dots, \hat{x}_N)$
evolving from initial state `x` under control sequence `u` via $\hat{x}_0 = x$ and
$\hat{x}_{i+1} = A \hat{x}_i + B u_i$. -/
def nomRollout {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (N : ℕ) (x : Fin n_x → ℝ)
    (u : Fin N → Fin n_u → ℝ) (r : Fin (N + 1)) : Fin n_x → ℝ :=
  Nat.rec (motive := fun _ ↦ Fin n_x → ℝ) x
    (fun k prev ↦ if h : k < N then A *ᵥ prev + B *ᵥ u ⟨k, h⟩ else 0) r.1

/-- Definitional equality for `nomRollout`. -/
lemma nomRollout_def {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (N : ℕ) (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    nomRollout A B N x u = fun r ↦ Nat.rec (motive := fun _ ↦ Fin n_x → ℝ) x
      (fun k prev ↦ if h : k < N then A *ᵥ prev + B *ᵥ u ⟨k, h⟩ else 0) r.1 := rfl

/-- Initial state of `nomRollout` at step `0`. -/
@[simp, grind =] lemma nomRollout_zero {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (N : ℕ) (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    nomRollout A B N x u 0 = x := rfl

/-- One-step nominal transition of `nomRollout` at step `i.succ`. -/
@[simp, grind =] lemma nomRollout_succ {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (N : ℕ) (x : Fin n_x → ℝ)
    (u : Fin N → Fin n_u → ℝ) (i : Fin N) :
    nomRollout A B N x u i.succ = A *ᵥ nomRollout A B N x u i.castSucc + B *ᵥ u i := by
  change (if h : i.1 < N then
      A *ᵥ nomRollout A B N x u i.castSucc + B *ᵥ u ⟨i.1, h⟩ else 0) =
    A *ᵥ nomRollout A B N x u i.castSucc + B *ᵥ u i
  split_ifs with h <;> [rfl; exact absurd i.isLt h]

private lemma nomRollout_aux {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (N : ℕ) (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    ∀ (k : ℕ) (hk : k < N + 1), nomRollout A B N x u ⟨k, hk⟩ =
      A ^ k *ᵥ x + ∑ m : Fin N, if m.1 < k then (A ^ (k - 1 - m.1) * B) *ᵥ u m else 0
  | 0, hk => by have h0 : (⟨0, hk⟩ : Fin (N + 1)) = 0 := Fin.ext rfl; simp [h0]
  | k + 1, hk => by
    have hkN : k < N := Nat.lt_of_succ_lt_succ hk
    have hk1 : k < N + 1 := Nat.lt_succ_of_lt hkN
    let i : Fin N := ⟨k, hkN⟩
    have hisucc : (⟨k + 1, hk⟩ : Fin (N + 1)) = i.succ := Fin.ext rfl
    have hicast : i.castSucc = ⟨k, hk1⟩ := Fin.ext rfl
    rw [hisucc, nomRollout_succ, hicast, nomRollout_aux A B N x u k hk1,
      mulVec_add, mulVec_mulVec, ← pow_succ']
    have hsum_mul :
        A *ᵥ (∑ m : Fin N, if m.1 < k then (A ^ (k - 1 - m.1) * B) *ᵥ u m else 0) =
          ∑ m : Fin N, if m.1 < k then (A ^ (k - m.1) * B) *ᵥ u m else 0 := by
      ext r; simp only [mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · have hexp : k - 1 - m.1 + 1 = k - m.1 := by omega
        have hmat : (A *ᵥ ((A ^ (k - 1 - m.1) * B) *ᵥ u m)) r =
            ((A ^ (k - m.1) * B) *ᵥ u m) r := by
          rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', hexp]
        exact hmat
      · simp
    rw [hsum_mul]
    have hsplit :
        (∑ m : Fin N, if m.1 < k + 1 then (A ^ (k + 1 - 1 - m.1) * B) *ᵥ u m else 0) =
          (∑ m : Fin N, if m.1 < k then (A ^ (k - m.1) * B) *ᵥ u m else 0) + B *ᵥ u i := by
      have hterm : ∀ m : Fin N,
          (if m.1 < k + 1 then (A ^ (k + 1 - 1 - m.1) * B) *ᵥ u m else 0) =
            (if m.1 < k then (A ^ (k - m.1) * B) *ᵥ u m else 0) +
              (if m = i then B *ᵥ u i else 0) := by
        intro m
        by_cases hmk : m.1 < k
        · have hne : m ≠ i := fun h ↦ by simp [i, h] at hmk
          have hmk1 : m.1 < k + 1 := Nat.lt_succ_of_lt hmk; simp [hmk, hmk1, hne]
        · by_cases hmeq : m = i
          · subst hmeq; simp [i]
          · have hm_gt : k < m.1 := by have : m.1 ≠ k := fun h ↦ hmeq (Fin.ext h); omega
            have hnot1 : ¬ m.1 < k + 1 := by omega
            simp [hmk, hnot1, hmeq]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp
    rw [hsplit]; abel

/-- Explicit closed-form convolution formula for `nomRollout`:
$\hat{x}_r = A^r x + \sum_{m < r} A^{r - 1 - m} B u_m$. -/
theorem nomRollout_eq_pow_add_sum {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (N : ℕ) (x : Fin n_x → ℝ)
    (u : Fin N → Fin n_u → ℝ) (r : Fin (N + 1)) : nomRollout A B N x u r =
      A ^ r.1 *ᵥ x + ∑ m : Fin N, if m.1 < r.1 then (A ^ (r.1 - 1 - m.1) * B) *ᵥ u m else 0 := by
  have hr : (⟨r.1, r.isLt⟩ : Fin (N + 1)) = r := Fin.ext rfl
  rw [← hr]; exact nomRollout_aux A B N x u r.1 r.isLt

section OnlineMPC

variable {n_x n_u n_p n_w n_Δ n_Hw n_c n_Y : ℕ}
  (sys : UncertainLFTPlant n_x n_u n_p n_w n_Δ n_Hw n_c)

/-- Feasibility predicate for the online tightened MPC optimization problem at initial state
`x_k`, predicted nominal state trajectory `x_hat`, and predicted input sequence `u_hat`. -/
def IsOnlineMPCFeasible (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) (x_k : Fin n_x → ℝ)
    (x_hat : Fin (N + 1) → Fin n_x → ℝ) (u_hat : Fin N → Fin n_u → ℝ) : Prop :=
  x_hat 0 = x_k ∧
    (∀ i : Fin N, sys.A *ᵥ x_hat i.castSucc + sys.B *ᵥ u_hat i = x_hat i.succ) ∧
    (∀ i : Fin N, sys.F *ᵥ x_hat i.castSucc + sys.G *ᵥ u_hat i ≤ sys.b - t_stage i) ∧
    Y *ᵥ x_hat (Fin.last N) ≤ z - t_term

/-- Definitional equality for `IsOnlineMPCFeasible`. -/
lemma isOnlineMPCFeasible_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) (x_k : Fin n_x → ℝ)
    (x_hat : Fin (N + 1) → Fin n_x → ℝ) (u_hat : Fin N → Fin n_u → ℝ) :
    IsOnlineMPCFeasible sys N Y z t_stage t_term x_k x_hat u_hat = (x_hat 0 = x_k ∧
      (∀ i : Fin N, sys.A *ᵥ x_hat i.castSucc + sys.B *ᵥ u_hat i = x_hat i.succ) ∧
      (∀ i : Fin N, sys.F *ᵥ x_hat i.castSucc + sys.G *ᵥ u_hat i ≤ sys.b - t_stage i) ∧
      Y *ᵥ x_hat (Fin.last N) ≤ z - t_term) := rfl

lemma eq_nomRollout_of_dynamics {N : ℕ} {x_k : Fin n_x → ℝ}
    {x_hat : Fin (N + 1) → Fin n_x → ℝ} {u_hat : Fin N → Fin n_u → ℝ} (h0 : x_hat 0 = x_k)
    (hdyn : ∀ i : Fin N, sys.A *ᵥ x_hat i.castSucc + sys.B *ᵥ u_hat i = x_hat i.succ) :
    x_hat = nomRollout sys.A sys.B N x_k u_hat := by
  ext r a
  suffices h : ∀ k : ℕ, (hk : k < N + 1) →
      x_hat ⟨k, hk⟩ = nomRollout sys.A sys.B N x_k u_hat ⟨k, hk⟩ from
    congrFun (h r.1 r.isLt) a
  intro k
  induction k with
  | zero =>
    intro hk
    have hzero : (⟨0, hk⟩ : Fin (N + 1)) = 0 := Fin.ext rfl
    rw [hzero, h0, nomRollout_zero]
  | succ k ih =>
    intro hk
    have hkN : k < N := Nat.lt_of_succ_lt_succ hk
    have hk1 : k < N + 1 := Nat.lt_succ_of_lt hkN
    let i : Fin N := ⟨k, hkN⟩
    have hisucc : (⟨k + 1, hk⟩ : Fin (N + 1)) = i.succ := Fin.ext rfl
    have hicast : i.castSucc = ⟨k, hk1⟩ := Fin.ext rfl
    rw [hisucc, ← hdyn i, hicast, ih hk1, ← hicast, nomRollout_succ]

/-- Characterization of `IsOnlineMPCFeasible` eliminating `x_hat` via `nomRollout`. -/
theorem isOnlineMPCFeasible_iff_eq_nomRollout (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (x_k : Fin n_x → ℝ) (x_hat : Fin (N + 1) → Fin n_x → ℝ) (u_hat : Fin N → Fin n_u → ℝ) :
    IsOnlineMPCFeasible sys N Y z t_stage t_term x_k x_hat u_hat ↔
      x_hat = nomRollout sys.A sys.B N x_k u_hat ∧
        (∀ i : Fin N, sys.F *ᵥ nomRollout sys.A sys.B N x_k u_hat i.castSucc + sys.G *ᵥ u_hat i ≤
          sys.b - t_stage i) ∧
        Y *ᵥ nomRollout sys.A sys.B N x_k u_hat (Fin.last N) ≤ z - t_term := by
  constructor
  · rintro ⟨h0, hdyn, hstage, hterm⟩
    have hx := eq_nomRollout_of_dynamics sys h0 hdyn; subst hx; exact ⟨rfl, hstage, hterm⟩
  · rintro ⟨rfl, hstage, hterm⟩
    exact ⟨nomRollout_zero sys.A sys.B N x_k u_hat,
      fun i ↦ (nomRollout_succ sys.A sys.B N x_k u_hat i).symm, hstage, hterm⟩

/-- Set $\mathcal{U}(x_k)$ of feasible open-loop control input sequences for the online MPC
problem at state `x_k`. -/
def feasibleInputSeqs (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) (x_k : Fin n_x → ℝ) :
    Set (Fin N → Fin n_u → ℝ) :=
  {u_hat | ∃ x_hat, IsOnlineMPCFeasible sys N Y z t_stage t_term x_k x_hat u_hat}

/-- Definitional equality for `feasibleInputSeqs`. -/
lemma feasibleInputSeqs_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) (x_k : Fin n_x → ℝ) :
    feasibleInputSeqs sys N Y z t_stage t_term x_k =
      {u_hat | ∃ x_hat, IsOnlineMPCFeasible sys N Y z t_stage t_term x_k x_hat u_hat} := rfl

/-- Membership characterization for `feasibleInputSeqs` via `nomRollout`. -/
@[simp, grind =] lemma mem_feasibleInputSeqs_iff (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (x_k : Fin n_x → ℝ) (u_hat : Fin N → Fin n_u → ℝ) :
    u_hat ∈ feasibleInputSeqs sys N Y z t_stage t_term x_k ↔
      IsOnlineMPCFeasible sys N Y z t_stage t_term x_k
        (nomRollout sys.A sys.B N x_k u_hat) u_hat := by
  constructor
  · rintro ⟨x_hat, h⟩
    obtain ⟨rfl, _⟩ :=
      (isOnlineMPCFeasible_iff_eq_nomRollout sys N Y z t_stage t_term x_k x_hat u_hat).mp h
    exact h
  · intro h; exact ⟨nomRollout sys.A sys.B N x_k u_hat, h⟩

/-- Set $\mathcal{U}_0(x_k)$ of first-step control inputs $u_{0|k}$ belonging to at least one
feasible open-loop sequence in $\mathcal{U}(x_k)$. -/
def feasibleFirstInputs (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) (x_k : Fin n_x → ℝ) :
    Set (Fin n_u → ℝ) :=
  {u₀ | ∃ u_hat ∈ feasibleInputSeqs sys N Y z t_stage t_term x_k, u_hat ⟨0, hN⟩ = u₀}

/-- Definitional equality for `feasibleFirstInputs`. -/
lemma feasibleFirstInputs_def (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (x_k : Fin n_x → ℝ) : feasibleFirstInputs sys N hN Y z t_stage t_term x_k =
      {u₀ | ∃ u_hat ∈ feasibleInputSeqs sys N Y z t_stage t_term x_k, u_hat ⟨0, hN⟩ = u₀} := rfl

/-- Membership characterization for `feasibleFirstInputs`. -/
@[simp, grind =] lemma mem_feasibleFirstInputs_iff (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) (x_k : Fin n_x → ℝ) (u₀ : Fin n_u → ℝ) :
    u₀ ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x_k ↔
      ∃ u_hat ∈ feasibleInputSeqs sys N Y z t_stage t_term x_k, u_hat ⟨0, hN⟩ = u₀ := Iff.rfl

/-- The first component `u_hat ⟨0, hN⟩` of any sequence in `feasibleInputSeqs` belongs to
`feasibleFirstInputs`. -/
theorem first_mem_feasibleFirstInputs {N : ℕ} (hN : 0 < N) {Y : Matrix (Fin n_Y) (Fin n_x) ℝ}
    {z : Fin n_Y → ℝ} {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {x_k : Fin n_x → ℝ} {u_hat : Fin N → Fin n_u → ℝ}
    (hu : u_hat ∈ feasibleInputSeqs sys N Y z t_stage t_term x_k) :
    u_hat ⟨0, hN⟩ ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x_k :=
  ⟨u_hat, hu, rfl⟩

/-- Feasibility predicate for the flexible online MPC formulation enforcing nominal dynamics,
the un-tightened first-step constraint $F \hat{x}_{0|k} + G \hat{u}_{0|k} \le b$, and general
designer constraints $\Phi_x \hat{x}_{0|k} + \Phi_u \hat{\mathbf{u}}_k \le \phi$. -/
def IsFlexMPCFeasible {n_Φ : ℕ} (N : ℕ) (hN : 0 < N) (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ)
    (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ) (φ : Fin n_Φ → ℝ) (x_k : Fin n_x → ℝ)
    (x_hat : Fin (N + 1) → Fin n_x → ℝ) (u_hat : Fin N → Fin n_u → ℝ) : Prop :=
  x_hat 0 = x_k ∧ (∀ i : Fin N, sys.A *ᵥ x_hat i.castSucc + sys.B *ᵥ u_hat i = x_hat i.succ) ∧
    sys.F *ᵥ x_hat 0 + sys.G *ᵥ u_hat ⟨0, hN⟩ ≤ sys.b ∧
    Φ_x *ᵥ x_hat 0 + Φ_u *ᵥ Function.uncurry u_hat ≤ φ

/-- Definitional equality for `IsFlexMPCFeasible`. -/
lemma isFlexMPCFeasible_def {n_Φ : ℕ} (N : ℕ) (hN : 0 < N) (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ)
    (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ) (φ : Fin n_Φ → ℝ) (x_k : Fin n_x → ℝ)
    (x_hat : Fin (N + 1) → Fin n_x → ℝ) (u_hat : Fin N → Fin n_u → ℝ) :
    IsFlexMPCFeasible sys N hN Φ_x Φ_u φ x_k x_hat u_hat = (x_hat 0 = x_k ∧
      (∀ i : Fin N, sys.A *ᵥ x_hat i.castSucc + sys.B *ᵥ u_hat i = x_hat i.succ) ∧
      sys.F *ᵥ x_hat 0 + sys.G *ᵥ u_hat ⟨0, hN⟩ ≤ sys.b ∧
      Φ_x *ᵥ x_hat 0 + Φ_u *ᵥ Function.uncurry u_hat ≤ φ) := rfl

/-- Set of feasible open-loop input sequences for the flexible online MPC formulation at `x_k`. -/
def flexFeasibleInputSeqs {n_Φ : ℕ} (N : ℕ) (hN : 0 < N) (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ)
    (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ) (φ : Fin n_Φ → ℝ) (x_k : Fin n_x → ℝ) :
    Set (Fin N → Fin n_u → ℝ) :=
  {u_hat | ∃ x_hat, IsFlexMPCFeasible sys N hN Φ_x Φ_u φ x_k x_hat u_hat}

/-- Definitional equality for `flexFeasibleInputSeqs`. -/
lemma flexFeasibleInputSeqs_def {n_Φ : ℕ} (N : ℕ) (hN : 0 < N)
    (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ) (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ)
    (φ : Fin n_Φ → ℝ) (x_k : Fin n_x → ℝ) : flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ x_k =
      {u_hat | ∃ x_hat, IsFlexMPCFeasible sys N hN Φ_x Φ_u φ x_k x_hat u_hat} := rfl

/-- Membership characterization for `flexFeasibleInputSeqs` via `nomRollout`. -/
@[simp, grind =] lemma mem_flexFeasibleInputSeqs_iff {n_Φ : ℕ} (N : ℕ) (hN : 0 < N)
    (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ) (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ)
    (φ : Fin n_Φ → ℝ) (x_k : Fin n_x → ℝ) (u_hat : Fin N → Fin n_u → ℝ) :
    u_hat ∈ flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ x_k ↔
      IsFlexMPCFeasible sys N hN Φ_x Φ_u φ x_k (nomRollout sys.A sys.B N x_k u_hat) u_hat := by
  constructor
  · rintro ⟨x_hat, h0, hdyn, hfirst, hphi⟩
    have hx := eq_nomRollout_of_dynamics sys h0 hdyn; subst hx; exact ⟨h0, hdyn, hfirst, hphi⟩
  · intro h; exact ⟨nomRollout sys.A sys.B N x_k u_hat, h⟩

/-- Set of feasible first-step control inputs for the flexible online MPC formulation at `x_k`. -/
def flexFeasibleFirstInputs {n_Φ : ℕ} (N : ℕ) (hN : 0 < N) (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ)
    (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ) (φ : Fin n_Φ → ℝ) (x_k : Fin n_x → ℝ) :
    Set (Fin n_u → ℝ) :=
  {u₀ | ∃ u_hat ∈ flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ x_k, u_hat ⟨0, hN⟩ = u₀}

/-- Definitional equality for `flexFeasibleFirstInputs`. -/
lemma flexFeasibleFirstInputs_def {n_Φ : ℕ} (N : ℕ) (hN : 0 < N)
    (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ) (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ)
    (φ : Fin n_Φ → ℝ) (x_k : Fin n_x → ℝ) : flexFeasibleFirstInputs sys N hN Φ_x Φ_u φ x_k =
      {u₀ | ∃ u_hat ∈ flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ x_k, u_hat ⟨0, hN⟩ = u₀} := rfl

/-- Membership characterization for `flexFeasibleFirstInputs`. -/
@[simp, grind =] lemma mem_flexFeasibleFirstInputs_iff {n_Φ : ℕ} (N : ℕ) (hN : 0 < N)
    (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ) (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ)
    (φ : Fin n_Φ → ℝ) (x_k : Fin n_x → ℝ) (u₀ : Fin n_u → ℝ) :
    u₀ ∈ flexFeasibleFirstInputs sys N hN Φ_x Φ_u φ x_k ↔
      ∃ u_hat ∈ flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ x_k, u_hat ⟨0, hN⟩ = u₀ := Iff.rfl

end OnlineMPC

end Papers.arxiv_2303_11021
