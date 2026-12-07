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

public import Papers.arxiv_2303_11021.Defs
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Condensed MPC Polytope $\mathbb{P}_0$, Cost Matrices, and One-Step Prediction Identity

Formalization of the condensed block-matrix reformulation of Section 4 (`eq:FeasCond_k`–
`eq:s_k+1`) and quadratic trajectory cost of Section 5.3 from *Once upon a time step: A
closed-loop approach to robust MPC design* (`arXiv:2303.11021v1`,
`CLR_main.tex`):

- Constraint/prediction block matrices `Hxu`, `Sx`, `Su`, `Smat`, `bVec`, `tVec`, condensed polytope
  `polytopeP0` ($\mathbb{P}_0$), and its state projection `polytopeP0x` ($\mathbb{P}_{0,x}$).
- Topological properties: closedness, convexity, and compactness of `polytopeP0` and
  `polytopeP0x` whenever `sys.constraintSet` is compact and nonempty and `0 < N`.
- Quadratic cost `onlineMPCQuadCost`, block-diagonal cost matrix `trajCostMatrix` ($Q_s$), positive
  definiteness of `Q_s` and `S_uᵀ Q_s S_u`, and the `Optimization.qpObj` bridge.
- One-step nominal shift matrix `Lmat` and uncertainty channel extraction matrix `Dxu`, proving
  `S_mat_mulVec_step_eq`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2303_11021

section CondensedMatrices

variable {n_x n_u n_p n_w n_Δ n_Hw n_c n_Y : ℕ}
  (sys : UncertainLFTPlant n_x n_u n_p n_w n_Δ n_Hw n_c)

/-- Stacked stage-and-terminal constraint matrix $\mathbf{H}_{xu}$ mapping predicted
state-input trajectories $(\hat{\mathbf{x}}_k, \hat{\mathbf{u}}_k)$ to constraint left-hand
sides. -/
def Hxu (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) :
    Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y) ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl (i, c), Sum.inl (r, a) => if r = i.castSucc then sys.F c a else 0
    | Sum.inl (i, c), Sum.inr (m, j) => if i = m then sys.G c j else 0
    | Sum.inr q, Sum.inl (r, a) => if r = Fin.last N then Y q a else 0
    | Sum.inr _, Sum.inr _ => 0

/-- Definitional equality for `Hxu`. -/
lemma H_xu_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) : Hxu sys N Y =
    Matrix.of fun row col ↦ match row, col with
      | Sum.inl (i, c), Sum.inl (r, a) => if r = i.castSucc then sys.F c a else 0
      | Sum.inl (i, c), Sum.inr (m, j) => if i = m then sys.G c j else 0
      | Sum.inr q, Sum.inl (r, a) => if r = Fin.last N then Y q a else 0
      | Sum.inr _, Sum.inr _ => 0 := rfl

/-- Entry evaluation of `Hxu`. -/
@[simp, grind =] lemma H_xu_apply (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (row : (Fin N × Fin n_c) ⊕ Fin n_Y)
    (col : (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) :
    Hxu sys N Y row col = match row, col with
      | Sum.inl (i, c), Sum.inl (r, a) => if r = i.castSucc then sys.F c a else 0
      | Sum.inl (i, c), Sum.inr (m, j) => if i = m then sys.G c j else 0
      | Sum.inr q, Sum.inl (r, a) => if r = Fin.last N then Y q a else 0
      | Sum.inr _, Sum.inr _ => 0 := rfl

/-- Unforced trajectory prediction matrix $\mathbf{S}_x$ mapping initial state $x_k$ to
stacked powers $[x_k^\top, (A x_k)^\top, \dots, (A^N x_k)^\top, 0]^\top$. -/
def Sx (N : ℕ) : Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (Fin n_x) ℝ :=
  Matrix.of fun row a' ↦ match row with | Sum.inl (r, a) => (sys.A ^ r.1) a a' | Sum.inr _ => 0

/-- Definitional equality for `Sx`. -/
lemma S_x_def (N : ℕ) : Sx sys N = Matrix.of fun row a' ↦
    match row with | Sum.inl (r, a) => (sys.A ^ r.1) a a' | Sum.inr _ => 0 := rfl

/-- Entry evaluation of `Sx`. -/
@[simp, grind =] lemma S_x_apply (N : ℕ)
    (row : (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (a' : Fin n_x) : Sx sys N row a' =
      match row with | Sum.inl (r, a) => (sys.A ^ r.1) a a' | Sum.inr _ => 0 := rfl

/-- Forced trajectory prediction matrix $\mathbf{S}_u$ mapping open-loop control sequence
$\hat{\mathbf{u}}_k$ to the Toeplitz state response stacked above $I_{N n_u}$. -/
def Su (N : ℕ) : Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (Fin N × Fin n_u) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl (r, a), (m, j) =>
      if m.1 < r.1 then (sys.A ^ (r.1 - 1 - m.1) * sys.B) a j else 0
    | Sum.inr (i, j'), (m, j) => if i = m ∧ j' = j then 1 else 0

/-- Definitional equality for `Su`. -/
lemma S_u_def (N : ℕ) : Su sys N = Matrix.of fun row col ↦ match row, col with
    | Sum.inl (r, a), (m, j) =>
      if m.1 < r.1 then (sys.A ^ (r.1 - 1 - m.1) * sys.B) a j else 0
    | Sum.inr (i, j'), (m, j) => if i = m ∧ j' = j then 1 else 0 := rfl

/-- Entry evaluation of `Su`. -/
@[simp, grind =] lemma S_u_apply (N : ℕ)
    (row : (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (col : Fin N × Fin n_u) :
    Su sys N row col = match row, col with
      | Sum.inl (r, a), (m, j) =>
        if m.1 < r.1 then (sys.A ^ (r.1 - 1 - m.1) * sys.B) a j else 0
      | Sum.inr (i, j'), (m, j) => if i = m ∧ j' = j then 1 else 0 := rfl

/-- Condensed trajectory prediction matrix $\mathbf{S} = [\mathbf{S}_x \;\; \mathbf{S}_u]$
mapping $\mathbf{s}_k = [x_k^\top \;\; \hat{\mathbf{u}}_k^\top]^\top$ to
$[\hat{\mathbf{x}}_k^\top \;\; \hat{\mathbf{u}}_k^\top]^\top$. -/
def Smat (N : ℕ) : Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u))
    (Fin n_x ⊕ (Fin N × Fin n_u)) ℝ := Matrix.fromCols (Sx sys N) (Su sys N)

/-- Definitional equality for `Smat`. -/
lemma S_mat_def (N : ℕ) : Smat sys N = Matrix.fromCols (Sx sys N) (Su sys N) := rfl

/-- Left-block entry evaluation of `Smat`. -/
@[simp, grind =] lemma S_mat_apply_inl (N : ℕ)
    (row : (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (a' : Fin n_x) :
    Smat sys N row (Sum.inl a') = Sx sys N row a' := rfl

/-- Right-block entry evaluation of `Smat`. -/
@[simp, grind =] lemma S_mat_apply_inr (N : ℕ)
    (row : (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (col : Fin N × Fin n_u) :
    Smat sys N row (Sum.inr col) = Su sys N row col := rfl

/-- Action of `Smat` on $\mathbf{s} = [x^\top \;\; u^\top]^\top$, reproducing the stacked nominal
state rollout `nomRollout sys.A sys.B N x u` paired with `u`. -/
theorem S_mat_mulVec_eq (N : ℕ) (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    Smat sys N *ᵥ Sum.elim x (Function.uncurry u) =
      Sum.elim (Function.uncurry (nomRollout sys.A sys.B N x u)) (Function.uncurry u) := by
  rw [S_mat_def, Matrix.fromCols_mulVec_sumElim]
  ext row; rcases row with ⟨r, a⟩ | ⟨i, j'⟩
  · have hx : (Sx sys N *ᵥ x) (Sum.inl (r, a)) = (sys.A ^ r.1 *ᵥ x) a := by
      simp [mulVec, dotProduct]
    have hu : (Su sys N *ᵥ Function.uncurry u) (Sum.inl (r, a)) =
        (∑ m : Fin N, if m.1 < r.1 then (sys.A ^ (r.1 - 1 - m.1) * sys.B) *ᵥ u m else 0) a := by
      simp only [mulVec, dotProduct, S_u_apply, Function.uncurry_apply_pair,
        Fintype.sum_prod_type, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> [rfl; simp]
    have hroll := congrFun (nomRollout_eq_pow_add_sum sys.A sys.B N x u r) a
    simp only [Pi.add_apply, Sum.elim_inl, Function.uncurry_apply_pair] at hroll ⊢
    rw [hx, hu, hroll]
  · have hx : (Sx sys N *ᵥ x) (Sum.inr (i, j')) = 0 := by simp [mulVec, dotProduct]
    have hu : (Su sys N *ᵥ Function.uncurry u) (Sum.inr (i, j')) = u i j' := by
      simp only [mulVec, dotProduct, S_u_apply, Function.uncurry_apply_pair,
        Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j']
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j'))
      · intro m _ hm; simp [Ne.symm hm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    simp [hx, hu]

/-- Action of `Su sys N` on `z`, decomposing into `Smat sys N *ᵥ Sum.elim 0 z` and showing
injectivity of `Su sys N` via the lower control identity block. -/
theorem S_u_mulVec_eq (N : ℕ) (u : Fin N → Fin n_u → ℝ) :
    Su sys N *ᵥ Function.uncurry u =
      Sum.elim (Function.uncurry (nomRollout sys.A sys.B N 0 u)) (Function.uncurry u) := by
  have h := S_mat_mulVec_eq sys N 0 u
  rw [S_mat_def, Matrix.fromCols_mulVec_sumElim, mulVec_zero, zero_add] at h
  exact h

/-- `Su sys N *ᵥ z` determines `z` via its `Sum.inr` block, hence `Su sys N` is injective on
vectors. -/
theorem S_u_mulVec_injective (N : ℕ) : Function.Injective (Su sys N).mulVec := by
  intro z₁ z₂ h
  have h1 := S_u_mulVec_eq sys N (Function.curry z₁)
  have h2 := S_u_mulVec_eq sys N (Function.curry z₂)
  simp only [Function.uncurry_curry] at h1 h2
  ext p
  have hp := congrFun (h1.symm.trans (h.trans h2)) (Sum.inr p)
  simpa using hp

/-- `Smat sys N` is injective on vectors: `Smat sys N *ᵥ s` uniquely determines both initial
state `s ∘ Sum.inl` and open-loop controls `s ∘ Sum.inr`. -/
theorem S_mat_mulVec_injective (N : ℕ) : Function.Injective (Smat sys N).mulVec := by
  intro s₁ s₂ h
  have h1 := S_mat_mulVec_eq sys N (s₁ ∘ Sum.inl) (Function.curry (s₁ ∘ Sum.inr))
  have h2 := S_mat_mulVec_eq sys N (s₂ ∘ Sum.inl) (Function.curry (s₂ ∘ Sum.inr))
  have hs1 : Sum.elim (s₁ ∘ Sum.inl) (Function.uncurry (Function.curry (s₁ ∘ Sum.inr))) = s₁ := by
    ext (i | p) <;> simp
  have hs2 : Sum.elim (s₂ ∘ Sum.inl) (Function.uncurry (Function.curry (s₂ ∘ Sum.inr))) = s₂ := by
    ext (i | p) <;> simp
  rw [hs1, Function.uncurry_curry] at h1
  rw [hs2, Function.uncurry_curry] at h2
  have heq := h1.symm.trans (h.trans h2)
  ext (i | p)
  · have hi := congrFun heq (Sum.inl (0, i))
    simpa [Function.uncurry, nomRollout_zero] using hi
  · have hp := congrFun heq (Sum.inr p)
    simpa [Function.uncurry] using hp

/-- Action of `Hxu sys N Y` on a stacked state-input trajectory. -/
theorem H_xu_mulVec_eq (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (x_hat : Fin (N + 1) → Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    Hxu sys N Y *ᵥ Sum.elim (Function.uncurry x_hat) (Function.uncurry u) =
      Sum.elim (fun p : Fin N × Fin n_c ↦ (sys.F *ᵥ x_hat p.1.castSucc + sys.G *ᵥ u p.1) p.2)
        (Y *ᵥ x_hat (Fin.last N)) := by
  ext row; rcases row with ⟨i, c⟩ | q
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, H_xu_apply, Function.uncurry_apply_pair, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i.castSucc]
    · rw [Finset.sum_eq_single i]
      · simp; rfl
      · exact fun m _ hm ↦ by simp [Ne.symm hm]
      · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
    · exact fun r _ hr ↦ by simp [hr]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i.castSucc))
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, H_xu_apply, Function.uncurry_apply_pair, ite_mul, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (Fin.last N)]
    · simp
    · exact fun r _ hr ↦ by simp [hr]
    · exact fun hN ↦ False.elim (hN (Finset.mem_univ (Fin.last N)))

/-- Stacked nominal constraint right-hand side
$\mathbf{b} = [\mathbf{1}_N^\top \otimes b^\top \;\; z^\top]^\top$. -/
def bVec (N : ℕ) (z : Fin n_Y → ℝ) : (Fin N × Fin n_c) ⊕ Fin n_Y → ℝ :=
  Sum.elim (fun p : Fin N × Fin n_c ↦ sys.b p.2) z

/-- Definitional equality for `bVec`. -/
lemma b_vec_def (N : ℕ) (z : Fin n_Y → ℝ) :
    bVec sys N z = Sum.elim (fun p : Fin N × Fin n_c ↦ sys.b p.2) z := rfl

/-- Stage-block evaluation of `bVec`. -/
@[simp, grind =] lemma b_vec_apply_inl (N : ℕ) (z : Fin n_Y → ℝ) (p : Fin N × Fin n_c) :
    bVec sys N z (Sum.inl p) = sys.b p.2 := rfl

/-- Terminal-block evaluation of `bVec`. -/
@[simp, grind =] lemma b_vec_apply_inr (N : ℕ) (z : Fin n_Y → ℝ) (q : Fin n_Y) :
    bVec sys N z (Sum.inr q) = z q := rfl

/-- Stacked constraint tightening vector
$\mathbf{t} = [t_0^\top \;\; \dots \;\; t_{N-1}^\top \;\; t_N^\top]^\top$. -/
def tVec {n_c n_Y : ℕ} (N : ℕ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    (Fin N × Fin n_c) ⊕ Fin n_Y → ℝ := Sum.elim (Function.uncurry t_stage) t_term

/-- Definitional equality for `tVec`. -/
lemma t_vec_def {n_c n_Y : ℕ} (N : ℕ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    tVec N t_stage t_term = Sum.elim (Function.uncurry t_stage) t_term := rfl

/-- Stage-block evaluation of `tVec`. -/
@[simp, grind =] lemma t_vec_apply_inl {n_c n_Y : ℕ} (N : ℕ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) (p : Fin N × Fin n_c) :
    tVec N t_stage t_term (Sum.inl p) = t_stage p.1 p.2 := rfl

/-- Terminal-block evaluation of `tVec`. -/
@[simp, grind =] lemma t_vec_apply_inr {n_c n_Y : ℕ} (N : ℕ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) (q : Fin n_Y) :
    tVec N t_stage t_term (Sum.inr q) = t_term q := rfl

/-- Condensed feasible state-input polytope
$\mathbb{P}_0 = \{\mathbf{s} \mid \mathbf{H}_{xu} \mathbf{S} \mathbf{s} \le \mathbf{b} -
\mathbf{t}\}$. -/
def polytopeP0 (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    Set ((Fin n_x ⊕ (Fin N × Fin n_u)) → ℝ) :=
  Matrix.matrixPolyhedron (Hxu sys N Y * Smat sys N) (bVec sys N z - tVec N t_stage t_term)

/-- Definitional equality for `polytopeP0`. -/
lemma polytopeP0_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    polytopeP0 sys N Y z t_stage t_term = Matrix.matrixPolyhedron (Hxu sys N Y * Smat sys N)
      (bVec sys N z - tVec N t_stage t_term) := rfl

/-- Membership characterization for `polytopeP0`. -/
@[simp, grind =] lemma mem_polytopeP0_iff (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (s : (Fin n_x ⊕ (Fin N × Fin n_u)) → ℝ) : s ∈ polytopeP0 sys N Y z t_stage t_term ↔
      (Hxu sys N Y * Smat sys N) *ᵥ s ≤ bVec sys N z - tVec N t_stage t_term := Iff.rfl

/-- `polytopeP0` is convex over `ℝ`. -/
theorem convex_polytopeP0 (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    Convex ℝ (polytopeP0 sys N Y z t_stage t_term) := Matrix.convex_matrixPolyhedron _ _

/-- `polytopeP0` is closed in the product topology. -/
theorem isClosed_polytopeP0 (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    IsClosed (polytopeP0 sys N Y z t_stage t_term) := Matrix.isClosed_matrixPolyhedron _ _

/-- Equivalence between condensed polytope membership `Sum.elim x (Function.uncurry u) ∈
polytopeP0` and `IsOnlineMPCFeasible` along `nomRollout sys.A sys.B N x u`. -/
theorem mem_polytopeP0_iff_isOnlineMPCFeasible (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    Sum.elim x (Function.uncurry u) ∈ polytopeP0 sys N Y z t_stage t_term ↔
      IsOnlineMPCFeasible sys N Y z t_stage t_term x (nomRollout sys.A sys.B N x u) u := by
  rw [mem_polytopeP0_iff, ← mulVec_mulVec, S_mat_mulVec_eq, H_xu_mulVec_eq,
    isOnlineMPCFeasible_iff_eq_nomRollout]
  simp only [Pi.le_def, Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.sub_apply, b_vec_apply_inl, b_vec_apply_inr, t_vec_apply_inl, t_vec_apply_inr]
  tauto

/-- Bridge between membership in `polytopeP0` and `Optimization.IsQPFeasible`. -/
theorem mem_polytopeP0_iff_isQPFeasible (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (s : (Fin n_x ⊕ (Fin N × Fin n_u)) → ℝ) : s ∈ polytopeP0 sys N Y z t_stage t_term ↔
      Optimization.IsQPFeasible (Hxu sys N Y * Smat sys N)
        (bVec sys N z - tVec N t_stage t_term) s := by
  rw [mem_polytopeP0_iff, Optimization.isQPFeasible_iff]; rfl

/-- State projection $\mathbb{P}_{0,x}$ of `polytopeP0` onto the initial state block
$\mathbb{R}^{n_x}$, coinciding with $\{x \mid \mathcal{U}(x) \neq \emptyset\}$. -/
def polytopeP0x (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) : Set (Fin n_x → ℝ) :=
  {x | ∃ u : Fin N → Fin n_u → ℝ, Sum.elim x (Function.uncurry u) ∈
    polytopeP0 sys N Y z t_stage t_term}

/-- Definitional equality for `polytopeP0x`. -/
lemma polytopeP0x_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    polytopeP0x sys N Y z t_stage t_term =
      {x | ∃ u : Fin N → Fin n_u → ℝ, Sum.elim x (Function.uncurry u) ∈
        polytopeP0 sys N Y z t_stage t_term} := rfl

/-- Membership in `polytopeP0x` holds if and only if `feasibleInputSeqs ... x` is nonempty. -/
@[simp, grind =] lemma mem_polytopeP0x_iff_nonempty (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (x : Fin n_x → ℝ) : x ∈ polytopeP0x sys N Y z t_stage t_term ↔
      (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty := by
  simp only [polytopeP0x_def, Set.mem_ofPred_eq, mem_polytopeP0_iff_isOnlineMPCFeasible,
    Set.Nonempty, mem_feasibleInputSeqs_iff]

/-- `polytopeP0x` is the linear projection of `polytopeP0` onto `Fin n_x → ℝ`. -/
theorem polytopeP0x_eq_image (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    polytopeP0x sys N Y z t_stage t_term =
      (fun s : (Fin n_x ⊕ (Fin N × Fin n_u)) → ℝ ↦ fun i ↦ s (Sum.inl i)) ''
        polytopeP0 sys N Y z t_stage t_term := by
  ext x; constructor
  · rintro ⟨u, hu⟩
    exact ⟨Sum.elim x (Function.uncurry u), hu, funext fun _ ↦ rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨Function.curry (s ∘ Sum.inr), ?_⟩
    have hEq : Sum.elim (fun i ↦ s (Sum.inl i))
        (Function.uncurry (Function.curry (s ∘ Sum.inr))) = s := by
      ext (i | p) <;> rfl
    rwa [hEq]

private lemma norm_bound_of_constraintSet_compact (hC : IsCompact sys.constraintSet)
    (hC_ne : sys.constraintSet.Nonempty) (rhs : Fin n_c → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : (Fin n_x → ℝ) × (Fin n_u → ℝ),
      sys.F *ᵥ p.1 + sys.G *ᵥ p.2 ≤ rhs → ‖p‖ ≤ B := by
  by_cases hc0 : IsEmpty (Fin n_c)
  · have hsub : (univ : Set ((Fin n_x → ℝ) × (Fin n_u → ℝ))) = sys.constraintSet := by
      ext p
      simp only [mem_univ, sys.mem_constraintSet_iff, true_iff]
      exact fun c ↦ isEmptyElim c
    have hcomp_univ : IsCompact (univ : Set ((Fin n_x → ℝ) × (Fin n_u → ℝ))) := hsub ▸ hC
    obtain ⟨B, hB⟩ := hcomp_univ.isBounded.subset_closedBall 0
    refine ⟨max B 0, le_max_right _ _, fun p _ ↦ ?_⟩
    have hp := hB (mem_univ p)
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    exact hp.trans (le_max_left _ _)
  · rw [not_isEmpty_iff] at hc0
    obtain ⟨p₀, hp₀⟩ := hC_ne
    obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall 0
    have hrec : ∀ p : (Fin n_x → ℝ) × (Fin n_u → ℝ),
        sys.F *ᵥ p.1 + sys.G *ᵥ p.2 ≤ 0 → p = 0 := by
      intro p hp
      by_contra hp_ne
      have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
      let k : ℕ := Nat.ceil ((R₀ + ‖p₀‖ + 1) / ‖p‖)
      have hk_ge : (R₀ + ‖p₀‖ + 1) / ‖p‖ ≤ k := Nat.le_ceil _
      have hmem : p₀ + (k : ℝ) • p ∈ sys.constraintSet := by
        intro c
        have hlin : (sys.F *ᵥ (p₀ + (k : ℝ) • p).1 + sys.G *ᵥ (p₀ + (k : ℝ) • p).2) c =
            (sys.F *ᵥ p₀.1 + sys.G *ᵥ p₀.2) c +
              (k : ℝ) * (sys.F *ᵥ p.1 + sys.G *ᵥ p.2) c := by
          change (sys.F *ᵥ (p₀.1 + (k : ℝ) • p.1) + sys.G *ᵥ (p₀.2 + (k : ℝ) • p.2)) c = _
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hlin]
        have hmul : (k : ℝ) * (sys.F *ᵥ p.1 + sys.G *ᵥ p.2) c ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (hp c)
        linarith [hp₀ c]
      have hball := hR₀ hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      have hkn : (k : ℝ) * ‖p‖ = ‖(k : ℝ) • p‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
      have hk_le : ‖(k : ℝ) • p‖ ≤ R₀ + ‖p₀‖ := by
        calc ‖(k : ℝ) • p‖ = ‖(p₀ + (k : ℝ) • p) - p₀‖ := by simp
          _ ≤ ‖p₀ + (k : ℝ) • p‖ + ‖p₀‖ := norm_sub_le _ _
          _ ≤ R₀ + ‖p₀‖ := by linarith
      have hk_gt : R₀ + ‖p₀‖ + 1 ≤ (k : ℝ) * ‖p‖ := (div_le_iff₀ hp_pos).mp hk_ge
      linarith
    let S : Set ((Fin n_x → ℝ) × (Fin n_u → ℝ)) := Metric.sphere 0 1
    by_cases hSne : S.Nonempty
    · let f : (Fin n_x → ℝ) × (Fin n_u → ℝ) → ℝ := fun p ↦
        Finset.univ.sup' Finset.univ_nonempty fun c : Fin n_c ↦ (sys.F *ᵥ p.1 + sys.G *ᵥ p.2) c
      have hf_cont : Continuous f := by
        dsimp only [f]
        refine Continuous.finset_sup'_apply Finset.univ_nonempty fun c _ ↦ ?_
        change Continuous fun p : (Fin n_x → ℝ) × (Fin n_u → ℝ) ↦
          (∑ j : Fin n_x, sys.F c j * p.1 j) + ∑ j : Fin n_u, sys.G c j * p.2 j
        fun_prop
      obtain ⟨p₁, hp₁S, hp₁min⟩ :=
        (isCompact_sphere (0 : (Fin n_x → ℝ) × (Fin n_u → ℝ)) 1).exists_isMinOn
          hSne hf_cont.continuousOn
      have hμ_pos : 0 < f p₁ := by
        by_contra hle
        push Not at hle
        have hle0 : sys.F *ᵥ p₁.1 + sys.G *ᵥ p₁.2 ≤ 0 := fun c ↦
          (Finset.le_sup' (fun c' ↦ (sys.F *ᵥ p₁.1 + sys.G *ᵥ p₁.2) c')
            (Finset.mem_univ c)).trans hle
        have hp₁0 := hrec p₁ hle0
        rw [Metric.mem_sphere, dist_zero_right, hp₁0, norm_zero] at hp₁S
        norm_num at hp₁S
      let M : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty rhs)
      refine ⟨M / f p₁, div_nonneg (le_max_left _ _) hμ_pos.le, fun p hp ↦ ?_⟩
      by_cases hp0 : p = 0
      · rw [hp0, norm_zero]; exact div_nonneg (le_max_left _ _) hμ_pos.le
      · have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
        let q : (Fin n_x → ℝ) × (Fin n_u → ℝ) := (‖p‖⁻¹) • p
        have hqS : q ∈ S := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnp.le), inv_mul_cancel₀ hnp.ne']
        have hfq_ge : f p₁ ≤ f q := hp₁min hqS
        have hfq_le : f q ≤ ‖p‖⁻¹ * M := by
          refine Finset.sup'_le _ _ fun c _ ↦ ?_
          have hlin : (sys.F *ᵥ q.1 + sys.G *ᵥ q.2) c =
              ‖p‖⁻¹ * (sys.F *ᵥ p.1 + sys.G *ᵥ p.2) c := by
            change (sys.F *ᵥ (‖p‖⁻¹ • p.1) + sys.G *ᵥ (‖p‖⁻¹ • p.2)) c = _
            rw [mulVec_smul, mulVec_smul]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hlin]
          have hc_le : (sys.F *ᵥ p.1 + sys.G *ᵥ p.2) c ≤ M :=
            (hp c).trans ((Finset.le_sup' rhs (Finset.mem_univ c)).trans (le_max_right _ _))
          exact mul_le_mul_of_nonneg_left hc_le (inv_nonneg.mpr hnp.le)
        have hmul : ‖p‖ * f p₁ ≤ M := by
          have h1 := mul_le_mul_of_nonneg_left (hfq_ge.trans hfq_le) hnp.le
          rwa [← mul_assoc, mul_inv_cancel₀ hnp.ne', one_mul] at h1
        exact (le_div_iff₀ hμ_pos).mpr hmul
    · refine ⟨0, le_rfl, fun p _ ↦ ?_⟩
      by_cases hp0 : p = 0
      · simp [hp0]
      · have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
        exfalso
        refine hSne ⟨‖p‖⁻¹ • p, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnp.le), inv_mul_cancel₀ hnp.ne']

/-- When `sys.constraintSet` is compact and nonempty and `0 < N`, the condensed polytope
`polytopeP0` is compact. -/
theorem isCompact_polytopeP0 (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (hC : IsCompact sys.constraintSet) (hC_ne : sys.constraintSet.Nonempty) :
    IsCompact (polytopeP0 sys N Y z t_stage t_term) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hB : ∀ i : Fin N, ∃ B : ℝ, 0 ≤ B ∧ ∀ p : (Fin n_x → ℝ) × (Fin n_u → ℝ),
      sys.F *ᵥ p.1 + sys.G *ᵥ p.2 ≤ sys.b - t_stage i → ‖p‖ ≤ B :=
    fun i ↦ norm_bound_of_constraintSet_compact sys hC hC_ne (sys.b - t_stage i)
  choose B hB_nn hB_bd using hB
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ B i
  have hbdd : polytopeP0 sys N Y z t_stage t_term ⊆ Metric.closedBall 0 R := by
    intro s hs
    let x : Fin n_x → ℝ := fun a ↦ s (Sum.inl a)
    let u : Fin N → Fin n_u → ℝ := fun i j ↦ s (Sum.inr (i, j))
    have hs_eq : Sum.elim x (Function.uncurry u) = s := by ext (a | ⟨i, j⟩) <;> rfl
    rw [← hs_eq, mem_polytopeP0_iff_isOnlineMPCFeasible] at hs
    rcases hs with ⟨_, _, hstage, _⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg]
    · rintro (a | ⟨i, j⟩)
      · have h0 := hB_bd ⟨0, hN⟩
          (nomRollout sys.A sys.B N x u (⟨0, hN⟩ : Fin N).castSucc, u ⟨0, hN⟩) (hstage ⟨0, hN⟩)
        have hR0 : B ⟨0, hN⟩ ≤ R := Finset.le_sup' B (Finset.mem_univ ⟨0, hN⟩)
        have hx0 : ‖x‖ ≤ ‖(nomRollout sys.A sys.B N x u (⟨0, hN⟩ : Fin N).castSucc, u ⟨0, hN⟩)‖ :=
          by
          have hcast : (⟨0, hN⟩ : Fin N).castSucc = 0 := Fin.ext rfl
          rw [hcast, nomRollout_zero]; exact le_max_left _ _
        have ha : ‖x a‖ ≤ ‖x‖ := norm_le_pi_norm x a
        exact ha.trans (hx0.trans (h0.trans hR0))
      · have hi := hB_bd i (nomRollout sys.A sys.B N x u i.castSucc, u i) (hstage i)
        have hRi : B i ≤ R := Finset.le_sup' B (Finset.mem_univ i)
        have hu : ‖u i‖ ≤ ‖(nomRollout sys.A sys.B N x u i.castSucc, u i)‖ := le_max_right _ _
        have hj : ‖u i j‖ ≤ ‖u i‖ := norm_le_pi_norm (u i) j
        exact hj.trans (hu.trans (hi.trans hRi))
    · exact (hB_nn ⟨0, hN⟩).trans (Finset.le_sup' B (Finset.mem_univ ⟨0, hN⟩))
  exact (isCompact_closedBall (0 : (Fin n_x ⊕ (Fin N × Fin n_u)) → ℝ) R).of_isClosed_subset
    (isClosed_polytopeP0 sys N Y z t_stage t_term) hbdd

/-- When `sys.constraintSet` is compact and nonempty and `0 < N`, the feasible state projection
`polytopeP0x` is compact. -/
theorem isCompact_polytopeP0x (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (hC : IsCompact sys.constraintSet) (hC_ne : sys.constraintSet.Nonempty) :
    IsCompact (polytopeP0x sys N Y z t_stage t_term) := by
  rw [polytopeP0x_eq_image]
  refine (isCompact_polytopeP0 sys N hN Y z t_stage t_term hC hC_ne).image ?_
  exact continuous_pi fun i ↦ continuous_apply (Sum.inl i)

/-- Quadratic MPC stage-plus-terminal cost along predicted trajectories `x_hat` and `u_hat`. -/
noncomputable def onlineMPCQuadCost (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ) (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_hat : Fin (N + 1) → Fin n_x → ℝ) (u_hat : Fin N → Fin n_u → ℝ) : ℝ :=
  x_hat (Fin.last N) ⬝ᵥ (Q_N *ᵥ x_hat (Fin.last N)) +
    ∑ i : Fin N, (x_hat i.castSucc ⬝ᵥ (Q_x *ᵥ x_hat i.castSucc) + u_hat i ⬝ᵥ (Q_u *ᵥ u_hat i))

/-- Definitional equality for `onlineMPCQuadCost`. -/
lemma onlineMPCQuadCost_def (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ) (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_hat : Fin (N + 1) → Fin n_x → ℝ) (u_hat : Fin N → Fin n_u → ℝ) :
    onlineMPCQuadCost N Q_x Q_u Q_N x_hat u_hat =
      x_hat (Fin.last N) ⬝ᵥ (Q_N *ᵥ x_hat (Fin.last N)) + ∑ i : Fin N,
        (x_hat i.castSucc ⬝ᵥ (Q_x *ᵥ x_hat i.castSucc) + u_hat i ⬝ᵥ (Q_u *ᵥ u_hat i)) := rfl

/-- Block-diagonal trajectory cost matrix $Q_s$ on stacked trajectories
$(\hat{\mathbf{x}}, \hat{\mathbf{u}})$. -/
def trajCostMatrix (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ) (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) :
    Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u))
      ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl (r, a), Sum.inl (r', a') =>
      if r = r' then (if r = Fin.last N then Q_N a a' else Q_x a a') else 0
    | Sum.inr (i, j), Sum.inr (i', j') => if i = i' then Q_u j j' else 0
    | _, _ => 0

/-- Definitional equality for `trajCostMatrix`. -/
lemma trajCostMatrix_def (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ) (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) :
    trajCostMatrix N Q_x Q_u Q_N = Matrix.of fun row col ↦ match row, col with
      | Sum.inl (r, a), Sum.inl (r', a') =>
        if r = r' then (if r = Fin.last N then Q_N a a' else Q_x a a') else 0
      | Sum.inr (i, j), Sum.inr (i', j') => if i = i' then Q_u j j' else 0
      | _, _ => 0 := rfl

/-- Entry evaluation of `trajCostMatrix`. -/
@[simp, grind =] lemma trajCostMatrix_apply (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ) (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ)
    (row col : (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) :
    trajCostMatrix N Q_x Q_u Q_N row col = match row, col with
      | Sum.inl (r, a), Sum.inl (r', a') =>
        if r = r' then (if r = Fin.last N then Q_N a a' else Q_x a a') else 0
      | Sum.inr (i, j), Sum.inr (i', j') => if i = i' then Q_u j j' else 0
      | _, _ => 0 := rfl

/-- Quadratic form expansion of `trajCostMatrix` on stacked vectors. -/
theorem trajCostMatrix_quadForm (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ) (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_hat : Fin (N + 1) → Fin n_x → ℝ) (u_hat : Fin N → Fin n_u → ℝ) :
    Sum.elim (Function.uncurry x_hat) (Function.uncurry u_hat) ⬝ᵥ
        (trajCostMatrix N Q_x Q_u Q_N *ᵥ
          Sum.elim (Function.uncurry x_hat) (Function.uncurry u_hat)) =
      onlineMPCQuadCost N Q_x Q_u Q_N x_hat u_hat := by
  have hz : Sum.elim (Function.uncurry x_hat) (Function.uncurry u_hat) ⬝ᵥ
        (trajCostMatrix N Q_x Q_u Q_N *ᵥ
          Sum.elim (Function.uncurry x_hat) (Function.uncurry u_hat)) =
      (∑ r : Fin (N + 1), x_hat r ⬝ᵥ ((if r = Fin.last N then Q_N else Q_x) *ᵥ x_hat r)) +
        ∑ i : Fin N, u_hat i ⬝ᵥ (Q_u *ᵥ u_hat i) := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, trajCostMatrix_apply, Function.uncurry_apply_pair,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · congr 1; refine Finset.sum_congr rfl fun a' _ ↦ ?_
        by_cases h : r = Fin.last N <;> simp [h]
      · intro r' _ hr'; simp [Ne.symm hr']
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hz, onlineMPCQuadCost_def, Fin.sum_univ_castSucc]
  have hcast : (∑ i : Fin N, x_hat i.castSucc ⬝ᵥ
      ((if i.castSucc = Fin.last N then Q_N else Q_x) *ᵥ x_hat i.castSucc)) =
      ∑ i : Fin N, x_hat i.castSucc ⬝ᵥ (Q_x *ᵥ x_hat i.castSucc) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.castSucc_ne_last i]
  have hlast_if : (if Fin.last N = Fin.last N then Q_N else Q_x) = Q_N := by simp
  rw [hcast, hlast_if, Finset.sum_add_distrib]; abel

/-- Positive definiteness of the block-diagonal trajectory cost matrix `trajCostMatrix`
whenever `Q_x`, `Q_u`, and `Q_N` are positive definite. -/
theorem posDef_trajCostMatrix (N : ℕ) {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ}
    {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ} {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef) :
    (trajCostMatrix N Q_x Q_u Q_N).PosDef := by
  have hHerm : (trajCostMatrix N Q_x Q_u Q_N).IsHermitian := by
    ext (⟨r, a⟩ | ⟨i, j⟩) (⟨r', a'⟩ | ⟨i', j'⟩)
    · simp only [conjTranspose_apply, star_trivial, trajCostMatrix_apply]
      by_cases hrr' : r = r'
      · subst hrr'; simp only [ite_true]
        by_cases hN : r = Fin.last N
        · simp only [hN, ite_true]
          exact (congrFun (congrFun hQN.isHermitian.eq a') a).symm
        · simp only [hN, ite_false]
          exact (congrFun (congrFun hQx.isHermitian.eq a') a).symm
      · simp [hrr', Ne.symm hrr']
    · simp
    · simp
    · simp only [conjTranspose_apply, star_trivial, trajCostMatrix_apply]
      by_cases hii' : i = i'
      · subst hii'; simp only [ite_true]
        exact (congrFun (congrFun hQu.isHermitian.eq j') j).symm
      · simp [hii', Ne.symm hii']
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun z hz ↦ ?_
  let x_hat : Fin (N + 1) → Fin n_x → ℝ := Function.curry (z ∘ Sum.inl)
  let u_hat : Fin N → Fin n_u → ℝ := Function.curry (z ∘ Sum.inr)
  have hz_eq : Sum.elim (Function.uncurry x_hat) (Function.uncurry u_hat) = z := by
    ext (p | p) <;> rfl
  rw [star_trivial, ← hz_eq, trajCostMatrix_quadForm, onlineMPCQuadCost_def]
  have hx_nn : ∀ r : Fin N, 0 ≤ x_hat r.castSucc ⬝ᵥ (Q_x *ᵥ x_hat r.castSucc) := fun r ↦ by
    simpa using hQx.posSemidef.dotProduct_mulVec_nonneg (x_hat r.castSucc)
  have hu_nn : ∀ i : Fin N, 0 ≤ u_hat i ⬝ᵥ (Q_u *ᵥ u_hat i) := fun i ↦ by
    simpa using hQu.posSemidef.dotProduct_mulVec_nonneg (u_hat i)
  have hN_nn : 0 ≤ x_hat (Fin.last N) ⬝ᵥ (Q_N *ᵥ x_hat (Fin.last N)) := by
    simpa using hQN.posSemidef.dotProduct_mulVec_nonneg (x_hat (Fin.last N))
  have hsum_nn : 0 ≤ ∑ i : Fin N,
      (x_hat i.castSucc ⬝ᵥ (Q_x *ᵥ x_hat i.castSucc) + u_hat i ⬝ᵥ (Q_u *ᵥ u_hat i)) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg (hx_nn i) (hu_nn i)
  by_cases hlast0 : x_hat (Fin.last N) ≠ 0
  · have hpos := hQN.dotProduct_mulVec_pos hlast0
    rw [star_trivial] at hpos; linarith
  · push Not at hlast0
    have hnot_all : ∃ i : Fin N, x_hat i.castSucc ≠ 0 ∨ u_hat i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hz; rw [← hz_eq]; ext (⟨r, a⟩ | ⟨i, j⟩)
      · by_cases hr : r = Fin.last N
        · subst hr; exact congrFun hlast0 a
        · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hr
          exact congrFun (hall i).1 a
      · exact congrFun (hall i).2 j
    obtain ⟨i, hi⟩ := hnot_all
    have hi_pos : 0 < x_hat i.castSucc ⬝ᵥ (Q_x *ᵥ x_hat i.castSucc) +
        u_hat i ⬝ᵥ (Q_u *ᵥ u_hat i) := by
      rcases hi with hx | hu
      · have hp := hQx.dotProduct_mulVec_pos hx
        rw [star_trivial] at hp; linarith [hu_nn i]
      · have hp := hQu.dotProduct_mulVec_pos hu
        rw [star_trivial] at hp; linarith [hx_nn i]
    have hle : x_hat i.castSucc ⬝ᵥ (Q_x *ᵥ x_hat i.castSucc) + u_hat i ⬝ᵥ (Q_u *ᵥ u_hat i) ≤
        ∑ k : Fin N,
          (x_hat k.castSucc ⬝ᵥ (Q_x *ᵥ x_hat k.castSucc) + u_hat k ⬝ᵥ (Q_u *ᵥ u_hat k)) :=
      Finset.single_le_sum (fun k _ ↦ add_nonneg (hx_nn k) (hu_nn k)) (Finset.mem_univ i)
    linarith

/-- Positive definiteness of `(Su sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Su sys N`. -/
theorem posDef_Su_transpose_mul_trajCostMatrix (N : ℕ)
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef) :
    ((Su sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Su sys N).PosDef := by
  simpa [Matrix.mul_assoc] using
    (posDef_trajCostMatrix N hQx hQu hQN).conjTranspose_mul_mul_same
      (S_u_mulVec_injective sys N)

/-- Positive definiteness of `(Smat sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Smat sys N`. -/
theorem posDef_Smat_transpose_mul_trajCostMatrix (N : ℕ)
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef) :
    ((Smat sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Smat sys N).PosDef := by
  simpa [Matrix.mul_assoc] using
    (posDef_trajCostMatrix N hQx hQu hQN).conjTranspose_mul_mul_same
      (S_mat_mulVec_injective sys N)

/-- Equivalence between `onlineMPCQuadCost` and `Optimization.qpObj` with Hessian
$2 \, \mathbf{S}^\top Q_s \mathbf{S}$ and zero linear gradient along `nomRollout`. -/
theorem onlineMPCQuadCost_eq_qpObj (N : ℕ) (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ) (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    onlineMPCQuadCost N Q_x Q_u Q_N (nomRollout sys.A sys.B N x u) u =
      Optimization.qpObj
        ((2 : ℝ) • ((Smat sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Smat sys N))
        0 (Sum.elim x (Function.uncurry u)) := by
  let x_hat := nomRollout sys.A sys.B N x u
  let z : (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u) → ℝ :=
    Sum.elim (Function.uncurry x_hat) (Function.uncurry u)
  have hS : Smat sys N *ᵥ Sum.elim x (Function.uncurry u) = z := S_mat_mulVec_eq sys N x u
  have hqp : Optimization.qpObj
        ((2 : ℝ) • ((Smat sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Smat sys N))
        0 (Sum.elim x (Function.uncurry u)) =
      z ⬝ᵥ (trajCostMatrix N Q_x Q_u Q_N *ᵥ z) := by
    have hdot : Sum.elim x (Function.uncurry u) ⬝ᵥ
        ((Smat sys N)ᵀ *ᵥ (trajCostMatrix N Q_x Q_u Q_N *ᵥ z)) =
        z ⬝ᵥ (trajCostMatrix N Q_x Q_u Q_N *ᵥ z) := by
      have hgen : ∀ (s' : Fin n_x ⊕ (Fin N × Fin n_u) → ℝ)
          (w' : (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u) → ℝ),
          s' ⬝ᵥ ((Smat sys N)ᵀ *ᵥ w') = (Smat sys N *ᵥ s') ⬝ᵥ w' := by
        intro s' w'; simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hgen, hS]
    rw [Optimization.qpObj_zero_grad, smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul,
      Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hS, hdot]
  rw [hqp, trajCostMatrix_quadForm]

/-- One-step nominal state-input shift matrix $\mathbf{L}$ mapping $\mathbf{s}_k =
[x_k^\top \;\; \hat{\mathbf{u}}_k^\top]^\top$ to $\mathbf{S}_x (A x_k + B u_{0|k})$. -/
def Lmat (N : ℕ) :
    Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (Fin n_x ⊕ (Fin N × Fin n_u)) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl (r, a), Sum.inl a' => (sys.A ^ (r.1 + 1)) a a'
    | Sum.inl (r, a), Sum.inr (m, j) => if m.1 = 0 then (sys.A ^ r.1 * sys.B) a j else 0
    | Sum.inr _, _ => 0

/-- Definitional equality for `Lmat`. -/
lemma L_mat_def (N : ℕ) : Lmat sys N = Matrix.of fun row col ↦ match row, col with
    | Sum.inl (r, a), Sum.inl a' => (sys.A ^ (r.1 + 1)) a a'
    | Sum.inl (r, a), Sum.inr (m, j) => if m.1 = 0 then (sys.A ^ r.1 * sys.B) a j else 0
    | Sum.inr _, _ => 0 := rfl

/-- Entry evaluation of `Lmat`. -/
@[simp, grind =] lemma L_mat_apply (N : ℕ)
    (row : (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (col : Fin n_x ⊕ (Fin N × Fin n_u)) :
    Lmat sys N row col = match row, col with
      | Sum.inl (r, a), Sum.inl a' => (sys.A ^ (r.1 + 1)) a a'
      | Sum.inl (r, a), Sum.inr (m, j) => if m.1 = 0 then (sys.A ^ r.1 * sys.B) a j else 0
      | Sum.inr _, _ => 0 := rfl

/-- Uncertainty channel extraction matrix $D_{xu} = [D_x \;\; D_u \;\; 0_{n_p, (N-1)n_u}]$
mapping $\mathbf{s}_k = [x_k^\top \;\; \hat{\mathbf{u}}_k^\top]^\top$ to $D_x x_k + D_u u_{0|k}$.
-/
def Dxu (N : ℕ) : Matrix (Fin n_p) (Fin n_x ⊕ (Fin N × Fin n_u)) ℝ :=
  Matrix.of fun p col ↦ match col with
    | Sum.inl a' => sys.Dx p a'
    | Sum.inr (m, j) => if m.1 = 0 then sys.Du p j else 0

/-- Definitional equality for `Dxu`. -/
lemma D_xu_def (N : ℕ) : Dxu sys N = Matrix.of fun p col ↦ match col with
    | Sum.inl a' => sys.Dx p a' | Sum.inr (m, j) => if m.1 = 0 then sys.Du p j else 0 := rfl

/-- Entry evaluation of `Dxu`. -/
@[simp, grind =] lemma D_xu_apply (N : ℕ) (p : Fin n_p) (col : Fin n_x ⊕ (Fin N × Fin n_u)) :
    Dxu sys N p col = match col with
      | Sum.inl a' => sys.Dx p a' | Sum.inr (m, j) => if m.1 = 0 then sys.Du p j else 0 := rfl

/-- Action of `Lmat sys N` on a stacked state-input vector `Sum.elim x (Function.uncurry u)`. -/
theorem L_mat_mulVec_eq (N : ℕ) (hN : 0 < N) (x : Fin n_x → ℝ)
    (u : Fin N → Fin n_u → ℝ) :
    Lmat sys N *ᵥ Sum.elim x (Function.uncurry u) =
      Sx sys N *ᵥ (sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hN⟩) := by
  ext row; rcases row with ⟨r, a⟩ | ⟨i, j'⟩
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, L_mat_apply, Function.uncurry_apply_pair, S_x_apply]
    have hsum_u : (∑ m : Fin N, ∑ j : Fin n_u,
          (if m.1 = 0 then (sys.A ^ r.1 * sys.B) a j else 0) * u m j) =
        ∑ j : Fin n_u, (sys.A ^ r.1 * sys.B) a j * u ⟨0, hN⟩ j := by
      rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
      · simp
      · exact fun m _ hm ↦ by have hm0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h); simp [hm0]
      · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ (⟨0, hN⟩ : Fin N)))
    rw [hsum_u]
    have h1 : (∑ a' : Fin n_x, (sys.A ^ (r.1 + 1)) a a' * x a') =
        (sys.A ^ r.1 *ᵥ (sys.A *ᵥ x)) a := by rw [mulVec_mulVec, ← pow_succ]; rfl
    have h2 : (∑ j : Fin n_u, (sys.A ^ r.1 * sys.B) a j * u ⟨0, hN⟩ j) =
        (sys.A ^ r.1 *ᵥ (sys.B *ᵥ u ⟨0, hN⟩)) a := by rw [mulVec_mulVec]; rfl
    rw [h1, h2, ← Pi.add_apply, ← mulVec_add]; rfl
  · simp [mulVec, dotProduct]

/-- Action of `Dxu sys N` on a stacked state-input vector `Sum.elim x (Function.uncurry u)`. -/
theorem D_xu_mulVec_eq (N : ℕ) (hN : 0 < N) (x : Fin n_x → ℝ)
    (u : Fin N → Fin n_u → ℝ) :
    Dxu sys N *ᵥ Sum.elim x (Function.uncurry u) = sys.Dx *ᵥ x + sys.Du *ᵥ u ⟨0, hN⟩ := by
  ext p
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, D_xu_apply, Function.uncurry_apply_pair, Pi.add_apply]
  congr 1; rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
  · simp
  · exact fun m _ hm ↦ by have hm0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h); simp [hm0]
  · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ (⟨0, hN⟩ : Fin N)))

/-- Exact next-step condensed trajectory decomposition:
$\mathbf{S} \mathbf{s}_{k+1} = (\mathbf{L} + \mathbf{S}_x B_p \Delta D_{xu}) \mathbf{s}_k +
\mathbf{S}_x (B_w + B_p \Delta D_w) w + \mathbf{S}_u \hat{\mathbf{u}}_{k+1}$. -/
theorem S_mat_mulVec_step_eq (N : ℕ) (hN : 0 < N) (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ)
    (w : Fin n_w → ℝ) (Δ : Matrix (Fin n_p) (Fin n_p) ℝ) (u_next : Fin N → Fin n_u → ℝ) :
    Smat sys N *ᵥ Sum.elim (sys.step x (u ⟨0, hN⟩) w Δ) (Function.uncurry u_next) =
      (Lmat sys N + Sx sys N * sys.Bp * Δ * Dxu sys N) *ᵥ Sum.elim x (Function.uncurry u) +
        (Sx sys N * (sys.Bw + sys.Bp * Δ * sys.Dw)) *ᵥ w +
        Su sys N *ᵥ Function.uncurry u_next := by
  let s := Sum.elim x (Function.uncurry u)
  rw [S_mat_def, Matrix.fromCols_mulVec_sumElim, add_mulVec]
  have hstep : sys.step x (u ⟨0, hN⟩) w Δ = (sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hN⟩) +
      sys.Bp *ᵥ (Δ *ᵥ (Dxu sys N *ᵥ s)) + (sys.Bw + sys.Bp * Δ * sys.Dw) *ᵥ w := by
    rw [sys.step_def, sys.outputChan_def, D_xu_mulVec_eq sys N hN x u]
    simp only [mulVec_add, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]; abel
  have hSx : Sx sys N *ᵥ sys.step x (u ⟨0, hN⟩) w Δ =
      Lmat sys N *ᵥ s + (Sx sys N * sys.Bp * Δ * Dxu sys N) *ᵥ s +
        (Sx sys N * (sys.Bw + sys.Bp * Δ * sys.Dw)) *ᵥ w := by
    rw [hstep, mulVec_add, mulVec_add, L_mat_mulVec_eq sys N hN x u]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [hSx]

end CondensedMatrices

end Papers.arxiv_2303_11021
