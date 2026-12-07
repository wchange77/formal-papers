module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhang,
   "An Adaptive Symplectic Proximal Point Algorithm: Faster Convergence and Improved Numerical
   Performance", arXiv:2610.02963, https://arxiv.org/abs/2610.02963.
   Original paper copyright (c) 2026 Yi Zhang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2610_02963.StrongMonotone

/-!
# LASSO Splitting Equivalence and Basis Pursuit Saddle-Point Models

Formalization of the constrained ADMM-splitting LASSO reformulation, the Basis Pursuit primal
problem, its extended-real Lagrangian minimax saddle duality, saddle-point optimality
characterization, and an explicit $2 \times 3$ Basis Pursuit saddle-point witness, proved under
standard Lean axioms.

## Main declarations

All declarations below live in namespace `Papers.arxiv_2610_02963`:

- `lassoSplitObj`, `lassoSplitObj_self`, `image_lassoSplitObj_diag_eq_range_lassoObj`,
  `bddBelow_range_lassoObj`, `bddBelow_image_lassoSplitObj_diag`,
  `image_lassoSplitObj_diag_nonempty`, `csInf_lassoSplitObj_diag_eq_csInf_lassoObj`,
  `isMinOn_lassoSplitObj_diag_iff`: ADMM-splitting objective, optimal-value equality, and minimizer
  correspondence for the constrained LASSO formulation.
- `basisPursuitObj`, `basisPursuitObj_nonneg`, `basisPursuitObj_zero`,
  `basisPursuitObj_eq_zero_iff`, `basisPursuitSaddleObj`, `basisPursuitSaddleObj_zero_right`:
  primal $\ell_1$ objective and Lagrangian saddle objective for Basis Pursuit.
- `bddAbove_range_basisPursuitSaddleObj_iff`, `csSup_range_basisPursuitSaddleObj_of_eq`,
  `iSup_basisPursuitSaddleObj_coe_ereal`, `iInf_iSup_basisPursuitSaddleObj_eq`: dual supremum
  dichotomy and extended-real minimax equivalence.
- `IsBasisPursuitSaddlePoint`, `IsBasisPursuitSaddlePoint.eq_of_saddlePoint`,
  `IsBasisPursuitSaddlePoint.basisPursuitSaddleObj_eq`,
  `IsBasisPursuitSaddlePoint.basisPursuitObj_le_of_feasible`: saddle-point optimality
  characterization for Basis Pursuit.
- `exists_basisPursuit_fin2_fin3_saddlePoint_witness`: non-degenerate $2 \times 3$ underdetermined
  Basis Pursuit saddle-point inhabitation witness.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2610.02963`):
- `\label{eq:lasso2}` (Section 4.2, lines 539–544): `lassoSplitObj`, `lassoSplitObj_self`,
  `image_lassoSplitObj_diag_eq_range_lassoObj`, `bddBelow_range_lassoObj`,
  `bddBelow_image_lassoSplitObj_diag`, `csInf_lassoSplitObj_diag_eq_csInf_lassoObj`,
  `isMinOn_lassoSplitObj_diag_iff`.
- `\label{eq:basispursuit}` (Section 4.3, lines 587–595): `basisPursuitObj`,
  `basisPursuitSaddleObj`, `bddAbove_range_basisPursuitSaddleObj_iff`,
  `csSup_range_basisPursuitSaddleObj_of_eq`, `iSup_basisPursuitSaddleObj_coe_ereal`,
  `iInf_iSup_basisPursuitSaddleObj_eq`, `IsBasisPursuitSaddlePoint`,
  `IsBasisPursuitSaddlePoint.eq_of_saddlePoint`,
  `IsBasisPursuitSaddlePoint.basisPursuitObj_le_of_feasible`.

## Formalization Notes

None.
-/

@[expose] public section

open MonotoneOperator
open scoped InnerProductSpace

namespace Papers.arxiv_2610_02963

/-! ### Constrained ADMM-Splitting LASSO Equivalence -/

section LassoSplit

variable {m n : ℕ}

/-- Split LASSO objective $\frac{1}{2} \|M u - b\|_2^2 + \lambda \|v\|_1$ for ADMM splitting
over $(u, v) \in \mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def lassoSplitObj (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (lam : ℝ) (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / 2 * ‖WithLp.toLp 2 (M.mulVec u.ofLp) - b‖ ^ 2 + lam * ∑ i : Fin n, |v i|

/-- Definitional unfolding of `lassoSplitObj`. -/
theorem lassoSplitObj_def (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (lam : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    lassoSplitObj M b lam u v =
      1 / 2 * ‖WithLp.toLp 2 (M.mulVec u.ofLp) - b‖ ^ 2 + lam * ∑ i : Fin n, |v i| := rfl

/-- On the diagonal $u = v$, `lassoSplitObj` reduces to the unconstrained LASSO objective
`lassoObj`. -/
@[simp, grind =]
theorem lassoSplitObj_self (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    lassoSplitObj M b lam u u = lassoObj M b lam u := by
  rw [lassoSplitObj_def, lassoObj_def]

/-- Exact set-image equality between the split LASSO objective restricted to the diagonal
constraint $u = v$ and the range of `lassoObj`. -/
theorem image_lassoSplitObj_diag_eq_range_lassoObj (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        lassoSplitObj M b lam p.1 p.2) '' {p | p.1 = p.2} =
      Set.range (lassoObj M b lam) := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨u, by rw [huv, lassoSplitObj_self]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u, rfl, lassoSplitObj_self M b lam u⟩

/-- Nonnegativity of `lassoObj` when $\lambda \ge 0$. -/
theorem lassoObj_nonneg (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lassoObj M b lam u := by
  rw [lassoObj_def]
  have hsum : 0 ≤ ∑ i : Fin n, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

/-- When $\lambda \ge 0$, the range of `lassoObj M b lam` is bounded below. -/
theorem bddBelow_range_lassoObj (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow (Set.range (lassoObj M b lam)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact lassoObj_nonneg M b hlam u

/-- When $\lambda \ge 0$, the image of the split LASSO objective over the feasible diagonal
$\{(u, v) \mid u = v\}$ is bounded below. -/
theorem bddBelow_image_lassoSplitObj_diag (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      lassoSplitObj M b lam p.1 p.2) '' {p | p.1 = p.2}) := by
  rw [image_lassoSplitObj_diag_eq_range_lassoObj]
  exact bddBelow_range_lassoObj M b hlam

/-- Nonemptiness of the image of the split LASSO objective over the feasible diagonal
$\{(u, v) \mid u = v\}$. -/
theorem image_lassoSplitObj_diag_nonempty (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      lassoSplitObj M b lam p.1 p.2) '' {p | p.1 = p.2}).Nonempty :=
  ⟨lassoSplitObj M b lam 0 0, ⟨(0, 0), rfl, rfl⟩⟩

/-- Exact equality of optimal values between the ADMM-splitting LASSO problem on $\{u = v\}$
and the unconstrained LASSO problem. -/
theorem csInf_lassoSplitObj_diag_eq_csInf_lassoObj (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    sInf ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        lassoSplitObj M b lam p.1 p.2) '' {p | p.1 = p.2}) =
      sInf (Set.range (lassoObj M b lam)) := by
  rw [image_lassoSplitObj_diag_eq_range_lassoObj]

/-- Minimizer correspondence: a feasible pair $p = (p_1, p_2)$ with $p_1 = p_2$ minimizes the
split LASSO objective on $\{q \mid q_1 = q_2\}$ if and only if $p_1$ globally minimizes
`lassoObj`. -/
theorem isMinOn_lassoSplitObj_diag_iff (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hp : p.1 = p.2) :
    IsMinOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        lassoSplitObj M b lam q.1 q.2) {q | q.1 = q.2} p ↔
      ∀ u : EuclideanSpace ℝ (Fin n), lassoObj M b lam p.1 ≤ lassoObj M b lam u := by
  rw [isMinOn_iff]
  constructor
  · intro hmin u
    have hq := hmin (u, u) rfl
    change lassoSplitObj M b lam p.1 p.2 ≤ lassoSplitObj M b lam u u at hq
    rw [← hp, lassoSplitObj_self, lassoSplitObj_self] at hq
    exact hq
  · intro hmin q hq
    change lassoSplitObj M b lam p.1 p.2 ≤ lassoSplitObj M b lam q.1 q.2
    rw [← hp, ← hq, lassoSplitObj_self, lassoSplitObj_self]
    exact hmin q.1

end LassoSplit

/-! ### Basis Pursuit Primal Problem and Lagrangian Minimax Saddle Duality -/

section BasisPursuit

variable {m n : ℕ}

/-- Primal Basis Pursuit $\ell_1$ objective $\|u\|_1 = \sum_{i=1}^n |u_i|$ on
$\mathbb{R}^n$. -/
noncomputable def basisPursuitObj (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |u i|

/-- Definitional unfolding of `basisPursuitObj`. -/
theorem basisPursuitObj_def (u : EuclideanSpace ℝ (Fin n)) :
    basisPursuitObj u = ∑ i : Fin n, |u i| := rfl

/-- Nonnegativity of `basisPursuitObj`. -/
theorem basisPursuitObj_nonneg (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ basisPursuitObj u := by
  rw [basisPursuitObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Evaluation of `basisPursuitObj` at $0$. -/
@[simp, grind =]
theorem basisPursuitObj_zero : basisPursuitObj (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [basisPursuitObj_def]

/-- Positivity characterization: $\|u\|_1 = 0$ if and only if $u = 0$. -/
theorem basisPursuitObj_eq_zero_iff (u : EuclideanSpace ℝ (Fin n)) :
    basisPursuitObj u = 0 ↔ u = 0 := by
  rw [basisPursuitObj_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [PiLp.ext_iff]

/-- Lagrangian saddle objective $\|u\|_1 + \langle v, M u - b \rangle$ for the Basis Pursuit
problem $\min_u \|u\|_1$ subject to $M u = b$. -/
noncomputable def basisPursuitSaddleObj (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  basisPursuitObj u + ⟪v, WithLp.toLp 2 (M.mulVec u.ofLp) - b⟫_ℝ

/-- Definitional unfolding of `basisPursuitSaddleObj`. -/
theorem basisPursuitSaddleObj_def (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    basisPursuitSaddleObj M b u v =
      basisPursuitObj u + ⟪v, WithLp.toLp 2 (M.mulVec u.ofLp) - b⟫_ℝ := rfl

/-- Evaluation of `basisPursuitSaddleObj` at $v = 0$. -/
@[simp, grind =]
theorem basisPursuitSaddleObj_zero_right (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    basisPursuitSaddleObj M b u 0 = basisPursuitObj u := by
  rw [basisPursuitSaddleObj_def, inner_zero_left, add_zero]

private lemma basisPursuitSaddleObj_eq_of_eq {M : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin n)}
    (h : WithLp.toLp 2 (M.mulVec u.ofLp) = b) (v : EuclideanSpace ℝ (Fin m)) :
    basisPursuitSaddleObj M b u v = basisPursuitObj u := by
  rw [basisPursuitSaddleObj_def, h, sub_self, inner_zero_right, add_zero]

/-- Dual supremum dichotomy: for fixed $u \in \mathbb{R}^n$, the range
`Set.range (basisPursuitSaddleObj M b u)` is bounded above if and only if $u$ satisfies the
equality constraint $M u = b$. -/
theorem bddAbove_range_basisPursuitSaddleObj_iff (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    BddAbove (Set.range (basisPursuitSaddleObj M b u)) ↔ WithLp.toLp 2 (M.mulVec u.ofLp) = b := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hne
    set r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (M.mulVec u.ofLp) - b
    have hr : r ≠ 0 := sub_ne_zero.mpr hne
    have hnorm : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
    let t : ℝ := (C - basisPursuitObj u + 1) / ‖r‖ ^ 2
    have hle : basisPursuitSaddleObj M b u (t • r) ≤ C := hC (Set.mem_range_self _)
    have heval : basisPursuitSaddleObj M b u (t • r) = C + 1 := by
      rw [basisPursuitSaddleObj_def]
      change basisPursuitObj u + ⟪t • r, r⟫_ℝ = C + 1
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      dsimp only [t]
      rw [div_mul_cancel₀ _ hnorm.ne']
      ring
    linarith
  · intro heq
    refine ⟨basisPursuitObj u, ?_⟩
    rintro _ ⟨v, rfl⟩
    rw [basisPursuitSaddleObj_eq_of_eq heq v]

/-- When $M u = b$, the real supremum of `basisPursuitSaddleObj M b u` over $v \in \mathbb{R}^m$
equals `basisPursuitObj u`. -/
theorem csSup_range_basisPursuitSaddleObj_of_eq {M : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin n)}
    (h : WithLp.toLp 2 (M.mulVec u.ofLp) = b) :
    sSup (Set.range (basisPursuitSaddleObj M b u)) = basisPursuitObj u := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨v, rfl⟩
    rw [basisPursuitSaddleObj_eq_of_eq h v]
  · rw [← basisPursuitSaddleObj_zero_right M b u]
    exact le_csSup ((bddAbove_range_basisPursuitSaddleObj_iff M b u).mpr h) (Set.mem_range_self 0)

/-- Extended-real dual supremum of the Basis Pursuit Lagrangian:
$\sup_{v \in \mathbb{R}^m} (\|u\|_1 + \langle v, M u - b \rangle)$ equals $\|u\|_1$ when
$M u = b$ and $+\infty$ otherwise. -/
theorem iSup_basisPursuitSaddleObj_coe_ereal (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    (⨆ v : EuclideanSpace ℝ (Fin m), ((basisPursuitSaddleObj M b u v : ℝ) : EReal)) =
      if WithLp.toLp 2 (M.mulVec u.ofLp) = b then ((basisPursuitObj u : ℝ) : EReal) else ⊤ := by
  by_cases h : WithLp.toLp 2 (M.mulVec u.ofLp) = b
  · simp only [h, ↓reduceIte]
    have hfun : (fun v : EuclideanSpace ℝ (Fin m) ↦
        ((basisPursuitSaddleObj M b u v : ℝ) : EReal)) =
        fun _ ↦ ((basisPursuitObj u : ℝ) : EReal) := by
      funext v
      rw [basisPursuitSaddleObj_eq_of_eq h v]
    rw [hfun, iSup_const]
  · simp only [h, ↓reduceIte, iSup_eq_top]
    intro a ha
    cases a using EReal.rec with
    | bot =>
      refine ⟨0, ?_⟩
      exact EReal.bot_lt_coe _
    | top =>
      exact (lt_irrefl (⊤ : EReal) ha).elim
    | coe x =>
      set r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (M.mulVec u.ofLp) - b
      have hr : r ≠ 0 := sub_ne_zero.mpr h
      have hnorm : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
      let t : ℝ := (x + 1 - basisPursuitObj u) / ‖r‖ ^ 2
      refine ⟨t • r, ?_⟩
      have heval : basisPursuitSaddleObj M b u (t • r) = x + 1 := by
        rw [basisPursuitSaddleObj_def]
        change basisPursuitObj u + ⟪t • r, r⟫_ℝ = x + 1
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        dsimp only [t]
        rw [div_mul_cancel₀ _ hnorm.ne']
        ring
      rw [heval, EReal.coe_lt_coe_iff]
      linarith

/-- Extended-real minimax equivalence for Basis Pursuit:
$\inf_{u \in \mathbb{R}^n} \sup_{v \in \mathbb{R}^m} (\|u\|_1 + \langle v, M u - b \rangle) =
\inf_{u : M u = b} \|u\|_1$. -/
theorem iInf_iSup_basisPursuitSaddleObj_eq (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (⨅ u : EuclideanSpace ℝ (Fin n), ⨆ v : EuclideanSpace ℝ (Fin m),
        ((basisPursuitSaddleObj M b u v : ℝ) : EReal)) =
      ⨅ (u : EuclideanSpace ℝ (Fin n)) (_ : WithLp.toLp 2 (M.mulVec u.ofLp) = b),
        ((basisPursuitObj u : ℝ) : EReal) := by
  refine iInf_congr fun u ↦ ?_
  rw [iSup_basisPursuitSaddleObj_coe_ereal]
  by_cases h : WithLp.toLp 2 (M.mulVec u.ofLp) = b
  · simp [h]
  · simp [h]

/-- Saddle-point optimality predicate for the Basis Pursuit Lagrangian: $(u^*, v^*)$ is a
saddle point of `basisPursuitSaddleObj M b` if $v^*$ maximizes in $v$ at $u^*$ and $u^*$ minimizes
in $u$ at $v^*$. -/
def IsBasisPursuitSaddlePoint (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (uStar : EuclideanSpace ℝ (Fin n)) (vStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ v : EuclideanSpace ℝ (Fin m),
    basisPursuitSaddleObj M b uStar v ≤ basisPursuitSaddleObj M b uStar vStar) ∧
  (∀ u : EuclideanSpace ℝ (Fin n),
    basisPursuitSaddleObj M b uStar vStar ≤ basisPursuitSaddleObj M b u vStar)

/-- Definitional unfolding of `IsBasisPursuitSaddlePoint`. -/
theorem isBasisPursuitSaddlePoint_def (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (uStar : EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin m)) :
    IsBasisPursuitSaddlePoint M b uStar vStar ↔
      (∀ v : EuclideanSpace ℝ (Fin m),
        basisPursuitSaddleObj M b uStar v ≤ basisPursuitSaddleObj M b uStar vStar) ∧
      (∀ u : EuclideanSpace ℝ (Fin n),
        basisPursuitSaddleObj M b uStar vStar ≤ basisPursuitSaddleObj M b u vStar) := Iff.rfl

/-- Characterization of `IsBasisPursuitSaddlePoint`. -/
@[simp, grind =]
theorem isBasisPursuitSaddlePoint_iff (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (uStar : EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin m)) :
    IsBasisPursuitSaddlePoint M b uStar vStar ↔
      (∀ v : EuclideanSpace ℝ (Fin m),
        basisPursuitSaddleObj M b uStar v ≤ basisPursuitSaddleObj M b uStar vStar) ∧
      (∀ u : EuclideanSpace ℝ (Fin n),
        basisPursuitSaddleObj M b uStar vStar ≤ basisPursuitSaddleObj M b u vStar) := Iff.rfl

/-- Every saddle point $(u^*, v^*)$ of the Basis Pursuit Lagrangian satisfies primal feasibility
$M u^* = b$. -/
theorem IsBasisPursuitSaddlePoint.eq_of_saddlePoint {M : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {uStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} (h : IsBasisPursuitSaddlePoint M b uStar vStar) :
    WithLp.toLp 2 (M.mulVec uStar.ofLp) = b := by
  rw [← bddAbove_range_basisPursuitSaddleObj_iff]
  refine ⟨basisPursuitSaddleObj M b uStar vStar, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact h.1 v

/-- At any saddle point $(u^*, v^*)$, the Basis Pursuit Lagrangian evaluates to $\|u^*\|_1$. -/
theorem IsBasisPursuitSaddlePoint.basisPursuitSaddleObj_eq {M : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {uStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} (h : IsBasisPursuitSaddlePoint M b uStar vStar) :
    basisPursuitSaddleObj M b uStar vStar = basisPursuitObj uStar :=
  basisPursuitSaddleObj_eq_of_eq h.eq_of_saddlePoint vStar

/-- Every saddle point $(u^*, v^*)$ of the Basis Pursuit Lagrangian yields a primal minimizer
$u^*$ of $\|u\|_1$ over the feasible set $\{u \mid M u = b\}$. -/
theorem IsBasisPursuitSaddlePoint.basisPursuitObj_le_of_feasible {M : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {uStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} (h : IsBasisPursuitSaddlePoint M b uStar vStar)
    {u : EuclideanSpace ℝ (Fin n)} (hu : WithLp.toLp 2 (M.mulVec u.ofLp) = b) :
    basisPursuitObj uStar ≤ basisPursuitObj u := by
  calc
    basisPursuitObj uStar = basisPursuitSaddleObj M b uStar vStar := h.basisPursuitSaddleObj_eq.symm
    _ ≤ basisPursuitSaddleObj M b u vStar := h.2 u
    _ = basisPursuitObj u := basisPursuitSaddleObj_eq_of_eq hu vStar

end BasisPursuit

/-! ### Non-Degenerate `2 × 3` Basis Pursuit Saddle-Point Witness -/

section Witness

/-- Non-degenerate $2 \times 3$ underdetermined Basis Pursuit witness: exhibits an explicit
matrix $M \in \mathbb{R}^{2 \times 3}$, nonzero target $b \in \mathbb{R}^2$, nonzero sparse primal
solution $u^* \in \mathbb{R}^3$, nonzero dual multiplier $v^* \in \mathbb{R}^2$, and distinct
feasible vector $u_{\mathrm{alt}} \in \mathbb{R}^3$ satisfying the saddle-point condition with
$\|u^*\|_1 < \|u_{\mathrm{alt}}\|_1$. -/
theorem exists_basisPursuit_fin2_fin3_saddlePoint_witness :
    ∃ (M : Matrix (Fin 2) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (uStar : EuclideanSpace ℝ (Fin 3)) (vStar : EuclideanSpace ℝ (Fin 2))
      (uAlt : EuclideanSpace ℝ (Fin 3)),
      b ≠ 0 ∧ uStar ≠ 0 ∧ vStar ≠ 0 ∧ uAlt ≠ uStar ∧
      IsBasisPursuitSaddlePoint M b uStar vStar ∧
      WithLp.toLp 2 (M.mulVec uAlt.ofLp) = b ∧
      basisPursuitObj uStar < basisPursuitObj uAlt := by
  let M : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if j = 2 then 1 else if i.1 = j.1 then 1 else 0
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let uStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let vStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2), -(1 / 2)]
  let uAlt : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  have hb_ne : b ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [b] at h0
  have huStar_ne : uStar ≠ 0 := by
    intro h
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    norm_num [uStar] at h2
  have hvStar_ne : vStar ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [vStar] at h0
  have huAlt_ne : uAlt ≠ uStar := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    norm_num [uAlt, uStar] at h0
  have hmulVec0 : ∀ u : EuclideanSpace ℝ (Fin 3),
      WithLp.toLp 2 (M.mulVec u.ofLp) 0 = u 0 + u 2 := by
    intro u
    change ∑ j : Fin 3, M 0 j * u j = u 0 + u 2
    simp only [M, Fin.sum_univ_three, Matrix.of_apply]
    norm_num
  have hmulVec1 : ∀ u : EuclideanSpace ℝ (Fin 3),
      WithLp.toLp 2 (M.mulVec u.ofLp) 1 = u 1 + u 2 := by
    intro u
    change ∑ j : Fin 3, M 1 j * u j = u 1 + u 2
    simp only [M, Fin.sum_univ_three, Matrix.of_apply]
    norm_num
  have huStar_eq : WithLp.toLp 2 (M.mulVec uStar.ofLp) = b := by
    ext i
    fin_cases i
    · change WithLp.toLp 2 (M.mulVec uStar.ofLp) 0 = b 0
      rw [hmulVec0 uStar]
      norm_num [uStar, b]
    · change WithLp.toLp 2 (M.mulVec uStar.ofLp) 1 = b 1
      rw [hmulVec1 uStar]
      norm_num [uStar, b]
  have huAlt_eq : WithLp.toLp 2 (M.mulVec uAlt.ofLp) = b := by
    ext i
    fin_cases i
    · change WithLp.toLp 2 (M.mulVec uAlt.ofLp) 0 = b 0
      rw [hmulVec0 uAlt]
      norm_num [uAlt, b]
    · change WithLp.toLp 2 (M.mulVec uAlt.ofLp) 1 = b 1
      rw [hmulVec1 uAlt]
      norm_num [uAlt, b]
  have hsaddle : IsBasisPursuitSaddlePoint M b uStar vStar := by
    rw [isBasisPursuitSaddlePoint_iff]
    refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
    · rw [basisPursuitSaddleObj_eq_of_eq huStar_eq v,
        basisPursuitSaddleObj_eq_of_eq huStar_eq vStar]
    · rw [basisPursuitSaddleObj_eq_of_eq huStar_eq vStar, basisPursuitSaddleObj_def,
        basisPursuitObj_def, basisPursuitObj_def, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
      change |uStar 0| + |uStar 1| + |uStar 2| ≤
        |u 0| + |u 1| + |u 2| +
          ((WithLp.toLp 2 (M.mulVec u.ofLp) 0 - b 0) * vStar 0 +
            (WithLp.toLp 2 (M.mulVec u.ofLp) 1 - b 1) * vStar 1)
      rw [hmulVec0 u, hmulVec1 u]
      have h0 : 0 ≤ |u 0| - 1 / 2 * u 0 := by linarith [le_abs_self (u 0), neg_le_abs (u 0)]
      have h1 : 0 ≤ |u 1| - 1 / 2 * u 1 := by linarith [le_abs_self (u 1), neg_le_abs (u 1)]
      have h2 : 0 ≤ |u 2| - u 2 := sub_nonneg.mpr (le_abs_self (u 2))
      have hv0 : vStar 0 = -(1 / 2) := rfl
      have hv1 : vStar 1 = -(1 / 2) := rfl
      have hb0 : b 0 = 1 := rfl
      have hb1 : b 1 = 1 := rfl
      have hs0 : uStar 0 = 0 := rfl
      have hs1 : uStar 1 = 0 := rfl
      have hs2 : uStar 2 = 1 := rfl
      rw [hv0, hv1, hb0, hb1, hs0, hs1, hs2]
      norm_num
      linarith
  have hlt : basisPursuitObj uStar < basisPursuitObj uAlt := by
    rw [basisPursuitObj_def, basisPursuitObj_def, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [uStar, uAlt]
  exact ⟨M, b, uStar, vStar, uAlt, hb_ne, huStar_ne, hvStar_ne, huAlt_ne, hsaddle, huAlt_eq, hlt⟩

end Witness

end Papers.arxiv_2610_02963
