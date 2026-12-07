module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theo Guyard, Cédric Herzet, Clément Elvira,
   Ayşe-Nur Arslan, "A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized
   Problems", arXiv:2406.03504 (v1), https://arxiv.org/abs/2406.03504v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Problem Formulation and Branch-and-Bound Decision-Tree Regions

Core definitions and structural lemmas for the $\ell_0$-regularized problem $(\mathscr{P})$ and
branch-and-bound decision-tree regions of Theo Guyard, Cédric Herzet, Clément Elvira, and
Ayşe-Nur Arslan, *"A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized Problems"*
(`arXiv:2406.03504v1`, Sections 1, 2.1, 2.3, and 3.1).

Standing hypotheses `(H₁)` and `(H₂)` (proper, closed, convex extended-real functionals) are
represented directly on `VariationalAnalysis.InGamma0`, support cardinality on
`EuclideanSpace.l0Norm`, indicator functionals on `TauCeti.erealIndicator`, and Fenchel conjugation
on `TauCeti.fenchelConjugate`.

## Main declarations

* `Papers.arxiv_2406_03504.matrixCol`, `Papers.arxiv_2406_03504.l0ScalarReg`,
  `Papers.arxiv_2406_03504.l0RegFunc`, `Papers.arxiv_2406_03504.l0PrimalObj`,
  `Papers.arxiv_2406_03504.l0OptimalVal`:
  dictionary columns $\mathbf{a}_i$, separable regularizer
  $g(\mathbf{x}) = \lambda \|\mathbf{x}\|_0 + \sum_{i=1}^n h(x_i)$ on `EuclideanSpace.l0Norm`, and
  primal problem $(\mathscr{P})$.
* `Papers.arxiv_2406_03504.BnBNode`, `Papers.arxiv_2406_03504.BnBNode.root`,
  `Papers.arxiv_2406_03504.BnBNode.region`, `Papers.arxiv_2406_03504.BnBNode.childZero`,
  `Papers.arxiv_2406_03504.BnBNode.childOne`, `Papers.arxiv_2406_03504.BnBNode.IsSuccessor`,
  `Papers.arxiv_2406_03504.BnBNode.IsDirectSuccessor`,
  `Papers.arxiv_2406_03504.BnBNode.directSuccessors`:
  decision-tree nodes $\nu = (\mathcal{S}_0, \mathcal{S}_1, \mathcal{S}_\bullet)$, feasible
  regions $\mathcal{X}^\nu$, branching children $\nu_{0,i}, \nu_{1,i}$, Definition 1 (successors
  and direct successors), and the finite set of $2|\mathcal{S}_\bullet|$ direct successors.

## Source correspondence

Read against `sections/{introduction,bnb,screening}.tex`
(`arXiv:2406.03504v1`):

* `\label{prob:prob}`, `\label{eq:regfunc}` (`introduction.tex:8–25`):
  `EuclideanSpace.l0Norm`, `l0ScalarReg`, `l0RegFunc`, `l0PrimalObj`, `l0OptimalVal`.
* `\label{eq:region}`, `\label{eq:direct-one}` (`bnb.tex:25–104`):
  `BnBNode`, `BnBNode.root`, `BnBNode.region`, `BnBNode.childZero`, `BnBNode.childOne`.
* `\label{def:successor}`, `\label{eq:direct-successor}`
  (`screening.tex:42–60, 142–148`): `BnBNode.IsSuccessor`, `BnBNode.IsDirectSuccessor`,
  `BnBNode.directSuccessors`, `BnBNode.card_directSuccessors`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_03504

/-! ### 1. Euclidean matrix–vector and column inner-product helpers -/

section MatrixEuclidean

variable {m n : ℕ}

/-- The $i$-th column $\mathbf{a}_i \in \mathbb{R}^m$ of $\mathbf{A} \in \mathbb{R}^{m \times n}$,
represented in `EuclideanSpace ℝ (Fin m)`. -/
def matrixCol (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ A j i)

/-- Defining formula of `matrixCol`. -/
theorem matrixCol_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    matrixCol A i = WithLp.toLp 2 (fun j ↦ A j i) := by rfl

/-- Coordinate evaluation of `matrixCol`. -/
@[simp, grind =]
theorem matrixCol_apply (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (j : Fin m) :
    matrixCol A i j = A j i := by rfl

private lemma toEuclideanLin_apply (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin m) : Matrix.toEuclideanLin A x j = ∑ i : Fin n, A j i * x i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The $i$-th coordinate of $\mathbf{A}^\mathrm{T} \mathbf{u}$ equals the Euclidean inner product
$\langle \mathbf{a}_i, \mathbf{u} \rangle$. -/
theorem toEuclideanLin_transpose_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    Matrix.toEuclideanLin Aᵀ u i = ⟪matrixCol A i, u⟫_ℝ := by
  rw [toEuclideanLin_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matrixCol_apply, Matrix.transpose_apply, mul_comm]

end MatrixEuclidean

/-! ### 2. The $\ell_0$-regularized problem $(\mathscr{P})$ -/

section ProblemFormulation

private lemma ereal_coe_add_assoc (r : ℝ) (a b : EReal) :
    ((r : EReal) + a) + b = (r : EReal) + (a + b) := by
  induction a <;> induction b <;> simp [← EReal.coe_add, add_assoc]

private lemma ereal_add_coe_assoc (a : EReal) (r : ℝ) (b : EReal) :
    (a + (r : EReal)) + b = a + ((r : EReal) + b) := by
  induction a <;> induction b <;> simp [← EReal.coe_add, add_assoc]

private lemma ereal_coe_add_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) (φ : ι → EReal) :
    ((∑ i ∈ s, r i : ℝ) : EReal) + ∑ i ∈ s, φ i = ∑ i ∈ s, ((r i : EReal) + φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt, Finset.sum_insert hjt, EReal.coe_add]
    calc
      ((r j : EReal) + ((∑ i ∈ t, r i : ℝ) : EReal)) + (φ j + ∑ i ∈ t, φ i)
          = (r j : EReal) + (((∑ i ∈ t, r i : ℝ) : EReal) + (φ j + ∑ i ∈ t, φ i)) :=
        ereal_coe_add_assoc _ _ _
      _ = (r j : EReal) + (φ j + (((∑ i ∈ t, r i : ℝ) : EReal) + ∑ i ∈ t, φ i)) := by
        congr 1
        rw [← ereal_coe_add_assoc, add_comm ((∑ i ∈ t, r i : ℝ) : EReal) (φ j),
          ereal_add_coe_assoc]
      _ = ((r j : EReal) + φ j) + ∑ i ∈ t, ((r i : EReal) + φ i) := by
        rw [ih, ← ereal_coe_add_assoc]

/-- Coordinatewise scalar $\ell_0$-plus-perturbation regularizer
$g_i(t) = \lambda \mathbf{1}_{t \ne 0} + h(t)$. -/
def l0ScalarReg (lam : ℝ) (h : ℝ → EReal) (t : ℝ) : EReal :=
  ((if t = 0 then (0 : ℝ) else lam) : EReal) + h t

/-- Defining formula of `l0ScalarReg`. -/
theorem l0ScalarReg_def (lam : ℝ) (h : ℝ → EReal) (t : ℝ) :
    l0ScalarReg lam h t = ((if t = 0 then (0 : ℝ) else lam) : EReal) + h t := by rfl

/-- At `0`, `l0ScalarReg lam h 0` simplifies to `h 0`. -/
@[simp, grind =]
theorem l0ScalarReg_zero (lam : ℝ) (h : ℝ → EReal) : l0ScalarReg lam h 0 = h 0 := by
  simp [l0ScalarReg_def]

/-- Away from `0`, `l0ScalarReg lam h t` equals `lam + h t`. -/
theorem l0ScalarReg_of_ne_zero (lam : ℝ) (h : ℝ → EReal) {t : ℝ} (ht : t ≠ 0) :
    l0ScalarReg lam h t = (lam : EReal) + h t := by
  simp [l0ScalarReg_def, ht]

/-- The separable $\ell_0$-regularization functional
$g(\mathbf{x}) = \lambda \|\mathbf{x}\|_0 + \sum_{i=1}^n h(x_i)$. -/
def l0RegFunc {n : ℕ} (lam : ℝ) (h : ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((lam * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) + ∑ i : Fin n, h (x i)

/-- Defining formula of `l0RegFunc`. -/
theorem l0RegFunc_def {n : ℕ} (lam : ℝ) (h : ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    l0RegFunc lam h x =
      ((lam * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) + ∑ i : Fin n, h (x i) := by rfl

/-- Coordinatewise separable decomposition $g(\mathbf{x}) = \sum_{i=1}^n g_i(x_i)$. -/
theorem l0RegFunc_eq_sum_l0ScalarReg {n : ℕ} (lam : ℝ) (h : ℝ → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    l0RegFunc lam h x = ∑ i : Fin n, l0ScalarReg lam h (x i) := by
  classical
  rw [l0RegFunc_def]
  have hcard : lam * (EuclideanSpace.l0Norm x : ℝ) =
      ∑ i : Fin n, (if x i = 0 then (0 : ℝ) else lam) := by
    rw [EuclideanSpace.l0Norm_def, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcard, ereal_coe_add_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i = 0 <;> simp [l0ScalarReg_def, hxi]

/-- At `0`, if `h 0 = 0`, `l0RegFunc lam h 0 = 0`. -/
@[simp]
theorem l0RegFunc_zero_of_eq_zero {n : ℕ} (lam : ℝ) {h : ℝ → EReal} (hh0 : h 0 = 0) :
    l0RegFunc lam h (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l0RegFunc_def, hh0]

/-- Primal objective $\mathbf{x} \mapsto f(\mathbf{A}\mathbf{x}) + g(\mathbf{x})$ of the
$\ell_0$-regularized minimization problem. -/
def l0PrimalObj {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  f (Matrix.toEuclideanLin A x) + l0RegFunc lam h x

/-- Defining formula of `l0PrimalObj`. -/
theorem l0PrimalObj_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    l0PrimalObj f A lam h x = f (Matrix.toEuclideanLin A x) + l0RegFunc lam h x := by rfl

/-- Optimal value $p^\star = \inf_{\mathbf{x} \in \mathbb{R}^n} f(\mathbf{A}\mathbf{x}) +
g(\mathbf{x})$ of the $\ell_0$-regularized minimization problem. -/
def l0OptimalVal {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (h : ℝ → EReal) : EReal :=
  ⨅ x : EuclideanSpace ℝ (Fin n), l0PrimalObj f A lam h x

/-- Defining formula of `l0OptimalVal`. -/
theorem l0OptimalVal_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) :
    l0OptimalVal f A lam h = ⨅ x : EuclideanSpace ℝ (Fin n), l0PrimalObj f A lam h x := by rfl

/-- Every primal vector $\mathbf{x} \in \mathbb{R}^n$ yields an upper bound on $p^\star$. -/
theorem l0OptimalVal_le {m n : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (h : ℝ → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    l0OptimalVal f A lam h ≤ l0PrimalObj f A lam h x :=
  iInf_le (l0PrimalObj f A lam h) x

end ProblemFormulation

/-! ### 3. Branch-and-bound nodes, regions, branching, and successor relations -/

section BnBNode

/-- A branch-and-bound decision-tree node
$\nu = (\mathcal{S}_0, \mathcal{S}_1, \mathcal{S}_\bullet)$ partitioning `Fin n` into zero-fixed
indices `sZero`, nonzero-fixed indices `sOne`, and undecided indices `sFree`. -/
@[ext]
structure BnBNode (n : ℕ) where
  /-- Indices fixed to zero ($\mathcal{S}_0$). -/
  sZero : Finset (Fin n)
  /-- Indices constrained to be nonzero ($\mathcal{S}_1$). -/
  sOne : Finset (Fin n)
  /-- Free/undecided indices ($\mathcal{S}_\bullet$). -/
  sFree : Finset (Fin n)
  /-- Disjointness $\mathcal{S}_0 \cap \mathcal{S}_1 = \emptyset$. -/
  disjoint_sZero_sOne : Disjoint sZero sOne
  /-- Disjointness $\mathcal{S}_0 \cap \mathcal{S}_\bullet = \emptyset$. -/
  disjoint_sZero_sFree : Disjoint sZero sFree
  /-- Disjointness $\mathcal{S}_1 \cap \mathcal{S}_\bullet = \emptyset$. -/
  disjoint_sOne_sFree : Disjoint sOne sFree
  /-- Exhaustiveness $\mathcal{S}_0 \cup \mathcal{S}_1 \cup \mathcal{S}_\bullet =
  \llbracket 1, n \rrbracket$. -/
  union_eq_univ : sZero ∪ sOne ∪ sFree = Finset.univ

namespace BnBNode

variable {n : ℕ}

/-- Decidable equality on `BnBNode n` via its three finite index sets. -/
instance instDecidableEq (n : ℕ) : DecidableEq (BnBNode n) := fun ν ν' ↦
  decidable_of_iff (ν.sZero = ν'.sZero ∧ ν.sOne = ν'.sOne ∧ ν.sFree = ν'.sFree)
    ⟨fun ⟨h0, h1, hf⟩ ↦ BnBNode.ext h0 h1 hf,
     fun h ↦ ⟨congrArg sZero h, congrArg sOne h, congrArg sFree h⟩⟩

/-- Every coordinate belongs to `sZero`, `sOne`, or `sFree`. -/
theorem mem_sZero_or_mem_sOne_or_mem_sFree (ν : BnBNode n) (i : Fin n) :
    i ∈ ν.sZero ∨ i ∈ ν.sOne ∨ i ∈ ν.sFree := by
  have hi : i ∈ ν.sZero ∪ ν.sOne ∪ ν.sFree := ν.union_eq_univ.symm ▸ Finset.mem_univ i
  simpa only [Finset.mem_union, or_assoc] using hi

/-- An index in `sZero` does not belong to `sOne`. -/
theorem notMem_sOne_of_mem_sZero {ν : BnBNode n} {i : Fin n} (hi : i ∈ ν.sZero) :
    i ∉ ν.sOne := Finset.disjoint_left.mp ν.disjoint_sZero_sOne hi

/-- An index in `sZero` does not belong to `sFree`. -/
theorem notMem_sFree_of_mem_sZero {ν : BnBNode n} {i : Fin n} (hi : i ∈ ν.sZero) :
    i ∉ ν.sFree := Finset.disjoint_left.mp ν.disjoint_sZero_sFree hi

/-- An index in `sOne` does not belong to `sZero`. -/
theorem notMem_sZero_of_mem_sOne {ν : BnBNode n} {i : Fin n} (hi : i ∈ ν.sOne) :
    i ∉ ν.sZero := Finset.disjoint_right.mp ν.disjoint_sZero_sOne hi

/-- An index in `sOne` does not belong to `sFree`. -/
theorem notMem_sFree_of_mem_sOne {ν : BnBNode n} {i : Fin n} (hi : i ∈ ν.sOne) :
    i ∉ ν.sFree := Finset.disjoint_left.mp ν.disjoint_sOne_sFree hi

/-- An index in `sFree` does not belong to `sZero`. -/
theorem notMem_sZero_of_mem_sFree {ν : BnBNode n} {i : Fin n} (hi : i ∈ ν.sFree) :
    i ∉ ν.sZero := Finset.disjoint_right.mp ν.disjoint_sZero_sFree hi

/-- An index in `sFree` does not belong to `sOne`. -/
theorem notMem_sOne_of_mem_sFree {ν : BnBNode n} {i : Fin n} (hi : i ∈ ν.sFree) :
    i ∉ ν.sOne := Finset.disjoint_right.mp ν.disjoint_sOne_sFree hi

/-- `i ∈ ν.sFree` iff `i` is in neither `ν.sZero` nor `ν.sOne`. -/
theorem mem_sFree_iff (ν : BnBNode n) (i : Fin n) :
    i ∈ ν.sFree ↔ i ∉ ν.sZero ∧ i ∉ ν.sOne := by
  refine ⟨fun hi ↦ ⟨notMem_sZero_of_mem_sFree hi, notMem_sOne_of_mem_sFree hi⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  rcases ν.mem_sZero_or_mem_sOne_or_mem_sFree i with hi | hi | hi
  · exact absurd hi h0
  · exact absurd hi h1
  · exact hi

/-- `sFree` is uniquely determined by `sZero` and `sOne`. -/
theorem sFree_eq_compl (ν : BnBNode n) : ν.sFree = Finset.univ \ (ν.sZero ∪ ν.sOne) := by
  ext i
  simp [ν.mem_sFree_iff, not_or]

/-- Two `BnBNode`s with the same `sZero` and `sOne` are equal. -/
theorem ext_sZero_sOne {ν ν' : BnBNode n} (h0 : ν.sZero = ν'.sZero) (h1 : ν.sOne = ν'.sOne) :
    ν = ν' := by
  ext i
  · rw [h0]
  · rw [h1]
  · rw [ν.sFree_eq_compl, ν'.sFree_eq_compl, h0, h1]

/-- The cardinalities of `sZero`, `sOne`, and `sFree` sum to `n`. -/
theorem card_sZero_add_card_sOne_add_card_sFree (ν : BnBNode n) :
    ν.sZero.card + ν.sOne.card + ν.sFree.card = n := by
  have hd01 := Finset.card_union_of_disjoint ν.disjoint_sZero_sOne
  have hd01f : Disjoint (ν.sZero ∪ ν.sOne) ν.sFree :=
    Finset.disjoint_union_left.mpr ⟨ν.disjoint_sZero_sFree, ν.disjoint_sOne_sFree⟩
  have huniv := congrArg Finset.card ν.union_eq_univ
  rw [Finset.card_union_of_disjoint hd01f, hd01, Finset.card_univ, Fintype.card_fin] at huniv
  exact huniv

/-- Root node $\nu_0 = (\emptyset, \emptyset, \llbracket 1, n \rrbracket)$. -/
def root (n : ℕ) : BnBNode n where
  sZero := ∅
  sOne := ∅
  sFree := Finset.univ
  disjoint_sZero_sOne := Finset.disjoint_empty_left _
  disjoint_sZero_sFree := Finset.disjoint_empty_left _
  disjoint_sOne_sFree := Finset.disjoint_empty_left _
  union_eq_univ := by simp

@[simp, grind =] theorem root_sZero (n : ℕ) : (root n).sZero = ∅ := by rfl
@[simp, grind =] theorem root_sOne (n : ℕ) : (root n).sOne = ∅ := by rfl
@[simp, grind =] theorem root_sFree (n : ℕ) : (root n).sFree = Finset.univ := by rfl

/-- Feasible region $\mathcal{X}^\nu = \{\mathbf{x} \in \mathbb{R}^n \mid
\mathbf{x}_{\mathcal{S}_0} = \mathbf{0},\ \mathbf{x}_{\mathcal{S}_1} \ne \mathbf{0}\}$
with coordinatewise zero and nonzero support constraints. -/
def region (ν : BnBNode n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i ∈ ν.sZero, x i = 0) ∧ (∀ i ∈ ν.sOne, x i ≠ 0)}

/-- Defining formula of `BnBNode.region`. -/
theorem region_def (ν : BnBNode n) :
    ν.region = {x | (∀ i ∈ ν.sZero, x i = 0) ∧ (∀ i ∈ ν.sOne, x i ≠ 0)} := by rfl

/-- Membership characterization for `BnBNode.region`. -/
@[simp, grind =]
theorem mem_region_iff {ν : BnBNode n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ν.region ↔ (∀ i ∈ ν.sZero, x i = 0) ∧ (∀ i ∈ ν.sOne, x i ≠ 0) := by rfl

/-- At the root node $\nu_0$, $\mathcal{X}^{\nu_0} = \mathbb{R}^n$. -/
@[simp, grind =]
theorem region_root (n : ℕ) : (root n).region = Set.univ := by
  ext x
  simp [mem_region_iff]

/-- Every node region $\mathcal{X}^\nu$ is nonempty (witnessed by the indicator of
$\mathcal{S}_1$). -/
theorem region_nonempty (ν : BnBNode n) : ν.region.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ ν.sOne then 1 else 0), ?_⟩
  rw [mem_region_iff]
  exact ⟨fun i hi ↦ by simp [notMem_sOne_of_mem_sZero hi], fun i hi ↦ by simp [hi]⟩

/-- Zero-branch child node $\nu_{0,i} = (\mathcal{S}_0 \cup \{i\}, \mathcal{S}_1,
\mathcal{S}_\bullet \setminus \{i\})$ for $i \in \mathcal{S}_\bullet$. -/
def childZero (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) : BnBNode n where
  sZero := ν.sZero ∪ {i}
  sOne := ν.sOne
  sFree := ν.sFree \ {i}
  disjoint_sZero_sOne := Finset.disjoint_union_left.mpr
    ⟨ν.disjoint_sZero_sOne, Finset.disjoint_singleton_left.mpr (notMem_sOne_of_mem_sFree hi)⟩
  disjoint_sZero_sFree := Finset.disjoint_union_left.mpr
    ⟨ν.disjoint_sZero_sFree.mono_right Finset.sdiff_subset, by simp⟩
  disjoint_sOne_sFree := ν.disjoint_sOne_sFree.mono_right Finset.sdiff_subset
  union_eq_univ := by
    ext j
    have hj := ν.mem_sZero_or_mem_sOne_or_mem_sFree j
    by_cases hji : j = i <;> simp_all

@[simp, grind =]
theorem childZero_sZero (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) :
    (ν.childZero i hi).sZero = ν.sZero ∪ {i} := by rfl

@[simp, grind =]
theorem childZero_sOne (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) :
    (ν.childZero i hi).sOne = ν.sOne := by rfl

@[simp, grind =]
theorem childZero_sFree (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) :
    (ν.childZero i hi).sFree = ν.sFree \ {i} := by rfl

/-- Nonzero-branch child node $\nu_{1,i} = (\mathcal{S}_0, \mathcal{S}_1 \cup \{i\},
\mathcal{S}_\bullet \setminus \{i\})$ for $i \in \mathcal{S}_\bullet$. -/
def childOne (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) : BnBNode n where
  sZero := ν.sZero
  sOne := ν.sOne ∪ {i}
  sFree := ν.sFree \ {i}
  disjoint_sZero_sOne := Finset.disjoint_union_right.mpr
    ⟨ν.disjoint_sZero_sOne, Finset.disjoint_singleton_right.mpr (notMem_sZero_of_mem_sFree hi)⟩
  disjoint_sZero_sFree := ν.disjoint_sZero_sFree.mono_right Finset.sdiff_subset
  disjoint_sOne_sFree := Finset.disjoint_union_left.mpr
    ⟨ν.disjoint_sOne_sFree.mono_right Finset.sdiff_subset, by simp⟩
  union_eq_univ := by
    ext j
    have hj := ν.mem_sZero_or_mem_sOne_or_mem_sFree j
    by_cases hji : j = i <;> simp_all

@[simp, grind =]
theorem childOne_sZero (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) :
    (ν.childOne i hi).sZero = ν.sZero := by rfl

@[simp, grind =]
theorem childOne_sOne (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) :
    (ν.childOne i hi).sOne = ν.sOne ∪ {i} := by rfl

@[simp, grind =]
theorem childOne_sFree (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) :
    (ν.childOne i hi).sFree = ν.sFree \ {i} := by rfl

/-- Branching at any $i \in \mathcal{S}_\bullet$ partitions $\mathcal{X}^\nu$ into
$\mathcal{X}^{\nu_{0,i}} \cup \mathcal{X}^{\nu_{1,i}}$. -/
theorem region_eq_childZero_union_childOne (ν : BnBNode n) {i : Fin n} (hi : i ∈ ν.sFree) :
    ν.region = (ν.childZero i hi).region ∪ (ν.childOne i hi).region := by
  ext x
  simp only [mem_region_iff, childZero_sZero, childZero_sOne, childOne_sZero, childOne_sOne,
    Finset.mem_union, Finset.mem_singleton, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    by_cases hxi : x i = 0
    · left
      exact ⟨fun j hj ↦ hj.elim (h0 j) (fun hji ↦ hji ▸ hxi), h1⟩
    · right
      exact ⟨h0, fun j hj ↦ hj.elim (h1 j) (fun hji ↦ hji ▸ hxi)⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨fun j hj ↦ h0 j (Or.inl hj), h1⟩
    · exact ⟨h0, fun j hj ↦ h1 j (Or.inl hj)⟩

/-- The child regions $\mathcal{X}^{\nu_{0,i}}$ and $\mathcal{X}^{\nu_{1,i}}$ are disjoint. -/
theorem disjoint_region_childZero_childOne (ν : BnBNode n) {i : Fin n} (hi : i ∈ ν.sFree) :
    Disjoint (ν.childZero i hi).region (ν.childOne i hi).region := by
  refine Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_
  exact hx1.2 i (Finset.mem_union_right _ (Finset.mem_singleton_self i))
    (hx0.1 i (Finset.mem_union_right _ (Finset.mem_singleton_self i)))

/-- Node $\nu'$ is a *successor* of $\nu$ when $\mathcal{S}_0 \subseteq \mathcal{S}_0'$ and
$\mathcal{S}_1 \subseteq \mathcal{S}_1'$. -/
def IsSuccessor (ν ν' : BnBNode n) : Prop :=
  ν.sZero ⊆ ν'.sZero ∧ ν.sOne ⊆ ν'.sOne

/-- Defining condition of `BnBNode.IsSuccessor`. -/
theorem isSuccessor_def (ν ν' : BnBNode n) :
    ν.IsSuccessor ν' ↔ ν.sZero ⊆ ν'.sZero ∧ ν.sOne ⊆ ν'.sOne := by rfl

/-- Simp unfolding of `BnBNode.IsSuccessor`. -/
@[simp, grind =]
theorem isSuccessor_iff {ν ν' : BnBNode n} :
    ν.IsSuccessor ν' ↔ ν.sZero ⊆ ν'.sZero ∧ ν.sOne ⊆ ν'.sOne := by rfl

/-- Reflexivity of `IsSuccessor`. -/
@[refl]
theorem IsSuccessor.refl (ν : BnBNode n) : ν.IsSuccessor ν :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩

/-- Transitivity of `IsSuccessor`. -/
theorem IsSuccessor.trans {ν₁ ν₂ ν₃ : BnBNode n} (h₁₂ : ν₁.IsSuccessor ν₂)
    (h₂₃ : ν₂.IsSuccessor ν₃) : ν₁.IsSuccessor ν₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Antisymmetry of `IsSuccessor`. -/
theorem IsSuccessor.antisymm {ν ν' : BnBNode n} (h : ν.IsSuccessor ν') (h' : ν'.IsSuccessor ν) :
    ν = ν' :=
  ext_sZero_sOne (Finset.Subset.antisymm h.1 h'.1) (Finset.Subset.antisymm h.2 h'.2)

/-- Every node is a successor of the root node $\nu_0$. -/
theorem isSuccessor_root (ν : BnBNode n) : (root n).IsSuccessor ν := by
  simp

/-- If $\nu'$ is a successor of $\nu$, then $\mathcal{S}_\bullet' \subseteq \mathcal{S}_\bullet$. -/
theorem IsSuccessor.sFree_subset {ν ν' : BnBNode n} (h : ν.IsSuccessor ν') :
    ν'.sFree ⊆ ν.sFree := by
  intro i hi
  rw [mem_sFree_iff] at hi ⊢
  exact ⟨fun h0 ↦ hi.1 (h.1 h0), fun h1 ↦ hi.2 (h.2 h1)⟩

/-- Newly zero-fixed indices $\mathcal{S}_0' \setminus \mathcal{S}_0$ come from
$\mathcal{S}_\bullet$. -/
theorem IsSuccessor.sZero_sdiff_subset_sFree {ν ν' : BnBNode n} (h : ν.IsSuccessor ν') :
    ν'.sZero \ ν.sZero ⊆ ν.sFree := by
  intro i hi
  rw [Finset.mem_sdiff] at hi
  rw [mem_sFree_iff]
  exact ⟨hi.2, fun h1 ↦ notMem_sOne_of_mem_sZero hi.1 (h.2 h1)⟩

/-- Newly nonzero-fixed indices $\mathcal{S}_1' \setminus \mathcal{S}_1$ come from
$\mathcal{S}_\bullet$. -/
theorem IsSuccessor.sOne_sdiff_subset_sFree {ν ν' : BnBNode n} (h : ν.IsSuccessor ν') :
    ν'.sOne \ ν.sOne ⊆ ν.sFree := by
  intro i hi
  rw [Finset.mem_sdiff] at hi
  rw [mem_sFree_iff]
  exact ⟨fun h0 ↦ notMem_sZero_of_mem_sOne hi.1 (h.1 h0), hi.2⟩

/-- $\mathcal{S}_0' \setminus \mathcal{S}_0$ and $\mathcal{S}_1' \setminus \mathcal{S}_1$ are
disjoint. -/
theorem disjoint_sZero_sdiff_sOne_sdiff (ν ν' : BnBNode n) :
    Disjoint (ν'.sZero \ ν.sZero) (ν'.sOne \ ν.sOne) :=
  ν'.disjoint_sZero_sOne.mono Finset.sdiff_subset Finset.sdiff_subset

/-- For any successor $\nu'$ of $\nu$, $\mathcal{S}_\bullet$ is the disjoint union of
$\mathcal{S}_\bullet'$, $\mathcal{S}_0' \setminus \mathcal{S}_0$, and
$\mathcal{S}_1' \setminus \mathcal{S}_1$. -/
theorem IsSuccessor.sFree_eq_union {ν ν' : BnBNode n} (h : ν.IsSuccessor ν') :
    ν.sFree = ν'.sFree ∪ (ν'.sZero \ ν.sZero) ∪ (ν'.sOne \ ν.sOne) := by
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_sFree_iff]
  constructor
  · rintro ⟨h0, h1⟩
    rcases ν'.mem_sZero_or_mem_sOne_or_mem_sFree i with hi0 | hi1 | hif
    · exact Or.inl (Or.inr ⟨hi0, h0⟩)
    · exact Or.inr ⟨hi1, h1⟩
    · rw [mem_sFree_iff] at hif
      exact Or.inl (Or.inl hif)
  · rintro ((⟨h0', h1'⟩ | ⟨_, h0⟩) | ⟨_, h1⟩)
    · exact ⟨fun h0 ↦ h0' (h.1 h0), fun h1 ↦ h1' (h.2 h1)⟩
    · exact ⟨h0, fun h1 ↦ notMem_sOne_of_mem_sZero (by assumption) (h.2 h1)⟩
    · exact ⟨fun h0 ↦ notMem_sZero_of_mem_sOne (by assumption) (h.1 h0), h1⟩

/-- If $\nu'$ is a successor of $\nu$, then $\mathcal{X}^{\nu'} \subseteq \mathcal{X}^\nu$. -/
theorem IsSuccessor.region_subset {ν ν' : BnBNode n} (h : ν.IsSuccessor ν') :
    ν'.region ⊆ ν.region := fun _ hx ↦
  ⟨fun i hi ↦ hx.1 i (h.1 hi), fun i hi ↦ hx.2 i (h.2 hi)⟩

/-- `childZero` is a successor. -/
theorem isSuccessor_childZero (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) :
    ν.IsSuccessor (ν.childZero i hi) :=
  ⟨Finset.subset_union_left, Finset.Subset.refl _⟩

/-- `childOne` is a successor. -/
theorem isSuccessor_childOne (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) :
    ν.IsSuccessor (ν.childOne i hi) :=
  ⟨Finset.Subset.refl _, Finset.subset_union_left⟩

/-- Compatibility of `IsSuccessor` with `childZero` on a shared free index
$i \in \mathcal{S}_\bullet'$. -/
theorem IsSuccessor.childZero {ν ν' : BnBNode n} (h : ν.IsSuccessor ν') {i : Fin n}
    (hi' : i ∈ ν'.sFree) :
    (ν.childZero i (h.sFree_subset hi')).IsSuccessor (ν'.childZero i hi') :=
  ⟨Finset.union_subset_union_left h.1, h.2⟩

/-- Compatibility of `IsSuccessor` with `childOne` on a shared free index
$i \in \mathcal{S}_\bullet'$. -/
theorem IsSuccessor.childOne {ν ν' : BnBNode n} (h : ν.IsSuccessor ν') {i : Fin n}
    (hi' : i ∈ ν'.sFree) :
    (ν.childOne i (h.sFree_subset hi')).IsSuccessor (ν'.childOne i hi') :=
  ⟨h.1, Finset.union_subset_union_left h.2⟩

/-- Node $\nu'$ is a *direct successor* of $\nu$ when $\nu'$ is a successor of $\nu$ and
$(\mathcal{S}_0' \setminus \mathcal{S}_0) \cup (\mathcal{S}_1' \setminus \mathcal{S}_1) = \{i\}$
for some $i \in \mathcal{S}_\bullet$. -/
def IsDirectSuccessor (ν ν' : BnBNode n) : Prop :=
  ν.IsSuccessor ν' ∧ ∃ i ∈ ν.sFree, (ν'.sZero \ ν.sZero) ∪ (ν'.sOne \ ν.sOne) = {i}

/-- Defining condition of `BnBNode.IsDirectSuccessor`. -/
theorem isDirectSuccessor_def (ν ν' : BnBNode n) :
    ν.IsDirectSuccessor ν' ↔
      ν.IsSuccessor ν' ∧ ∃ i ∈ ν.sFree, (ν'.sZero \ ν.sZero) ∪ (ν'.sOne \ ν.sOne) = {i} := by rfl

/-- `ν.childZero i hi` is a direct successor of `ν`. -/
theorem isDirectSuccessor_childZero (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) :
    ν.IsDirectSuccessor (ν.childZero i hi) := by
  refine ⟨ν.isSuccessor_childZero i hi, i, hi, ?_⟩
  ext j
  simp only [childZero_sZero, childZero_sOne, Finset.sdiff_self, Finset.union_empty,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  exact ⟨fun ⟨hj, hj0⟩ ↦ hj.resolve_left hj0,
    fun hji ↦ ⟨Or.inr hji, hji ▸ notMem_sZero_of_mem_sFree hi⟩⟩

/-- `ν.childOne i hi` is a direct successor of `ν`. -/
theorem isDirectSuccessor_childOne (ν : BnBNode n) (i : Fin n) (hi : i ∈ ν.sFree) :
    ν.IsDirectSuccessor (ν.childOne i hi) := by
  refine ⟨ν.isSuccessor_childOne i hi, i, hi, ?_⟩
  ext j
  simp only [childOne_sZero, childOne_sOne, Finset.sdiff_self, Finset.empty_union,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  exact ⟨fun ⟨hj, hj1⟩ ↦ hj.resolve_left hj1,
    fun hji ↦ ⟨Or.inr hji, hji ▸ notMem_sOne_of_mem_sFree hi⟩⟩

/-- Direct successors of $\nu$ are precisely the nodes $\nu_{0,i}$ and $\nu_{1,i}$ for
$i \in \mathcal{S}_\bullet$. -/
theorem isDirectSuccessor_iff_eq_childZero_or_childOne (ν ν' : BnBNode n) :
    ν.IsDirectSuccessor ν' ↔
      ∃ (i : Fin n) (hi : i ∈ ν.sFree), ν' = ν.childZero i hi ∨ ν' = ν.childOne i hi := by
  constructor
  · rintro ⟨hsucc, i, hi, hunion⟩
    refine ⟨i, hi, ?_⟩
    have hi_mem : i ∈ (ν'.sZero \ ν.sZero) ∪ (ν'.sOne \ ν.sOne) :=
      hunion.symm ▸ Finset.mem_singleton_self i
    rcases Finset.mem_union.mp hi_mem with hi0 | hi1
    · left
      apply ext_sZero_sOne
      · ext j
        simp only [childZero_sZero, Finset.mem_union, Finset.mem_singleton]
        refine ⟨fun hj' ↦ ?_, fun hj ↦ hj.elim (fun hj0 ↦ hsucc.1 hj0)
          (fun hji ↦ hji ▸ (Finset.mem_sdiff.mp hi0).1)⟩
        by_cases hj0 : j ∈ ν.sZero
        · exact Or.inl hj0
        · have hj_u : j ∈ (ν'.sZero \ ν.sZero) ∪ (ν'.sOne \ ν.sOne) :=
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj', hj0⟩)
          exact Or.inr (Finset.mem_singleton.mp (hunion ▸ hj_u))
      · ext j
        simp only [childZero_sOne]
        refine ⟨fun hj' ↦ ?_, fun hj1 ↦ hsucc.2 hj1⟩
        by_contra hj1
        have hj_u : j ∈ (ν'.sZero \ ν.sZero) ∪ (ν'.sOne \ ν.sOne) :=
          Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj', hj1⟩)
        have hji : j = i := Finset.mem_singleton.mp (hunion ▸ hj_u)
        exact notMem_sOne_of_mem_sZero (Finset.mem_sdiff.mp hi0).1 (hji ▸ hj')
    · right
      apply ext_sZero_sOne
      · ext j
        simp only [childOne_sZero]
        refine ⟨fun hj' ↦ ?_, fun hj0 ↦ hsucc.1 hj0⟩
        by_contra hj0
        have hj_u : j ∈ (ν'.sZero \ ν.sZero) ∪ (ν'.sOne \ ν.sOne) :=
          Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj', hj0⟩)
        have hji : j = i := Finset.mem_singleton.mp (hunion ▸ hj_u)
        exact notMem_sZero_of_mem_sOne (Finset.mem_sdiff.mp hi1).1 (hji ▸ hj')
      · ext j
        simp only [childOne_sOne, Finset.mem_union, Finset.mem_singleton]
        refine ⟨fun hj' ↦ ?_, fun hj ↦ hj.elim (fun hj1 ↦ hsucc.2 hj1)
          (fun hji ↦ hji ▸ (Finset.mem_sdiff.mp hi1).1)⟩
        by_cases hj1 : j ∈ ν.sOne
        · exact Or.inl hj1
        · have hj_u : j ∈ (ν'.sZero \ ν.sZero) ∪ (ν'.sOne \ ν.sOne) :=
            Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj', hj1⟩)
          exact Or.inr (Finset.mem_singleton.mp (hunion ▸ hj_u))
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact ν.isDirectSuccessor_childZero i hi
    · exact ν.isDirectSuccessor_childOne i hi

/-- Every direct successor is a successor. -/
theorem IsDirectSuccessor.isSuccessor {ν ν' : BnBNode n} (h : ν.IsDirectSuccessor ν') :
    ν.IsSuccessor ν' := h.1

/-- Every direct successor removes exactly one index from `sFree`. -/
theorem IsDirectSuccessor.card_sFree_add_one {ν ν' : BnBNode n} (h : ν.IsDirectSuccessor ν') :
    ν'.sFree.card + 1 = ν.sFree.card := by
  obtain ⟨i, hi, rfl | rfl⟩ := (ν.isDirectSuccessor_iff_eq_childZero_or_childOne ν').mp h
  · simpa [childZero_sFree, Finset.sdiff_singleton_eq_erase] using Finset.card_erase_add_one hi
  · simpa [childOne_sFree, Finset.sdiff_singleton_eq_erase] using Finset.card_erase_add_one hi

/-- Finite set $\{\nu_{0,i} \mid i \in \mathcal{S}_\bullet\} \cup
\{\nu_{1,i} \mid i \in \mathcal{S}_\bullet\}$ of all direct successors of $\nu$. -/
def directSuccessors (ν : BnBNode n) : Finset (BnBNode n) :=
  ν.sFree.attach.image (fun i ↦ ν.childZero i.1 i.2) ∪
    ν.sFree.attach.image (fun i ↦ ν.childOne i.1 i.2)

/-- Membership in `ν.directSuccessors` agrees with `ν.IsDirectSuccessor`. -/
@[simp, grind =]
theorem mem_directSuccessors_iff {ν ν' : BnBNode n} :
    ν' ∈ ν.directSuccessors ↔ ν.IsDirectSuccessor ν' := by
  rw [directSuccessors, Finset.mem_union, Finset.mem_image, Finset.mem_image,
    isDirectSuccessor_iff_eq_childZero_or_childOne]
  constructor
  · rintro (⟨⟨i, hi⟩, _, rfl⟩ | ⟨⟨i, hi⟩, _, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
    · exact Or.inr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩

/-- A node $\nu$ has exactly $2 |\mathcal{S}_\bullet|$ direct successors. -/
theorem card_directSuccessors (ν : BnBNode n) :
    ν.directSuccessors.card = 2 * ν.sFree.card := by
  rw [directSuccessors, Finset.card_union_of_disjoint]
  · have hinj0 : Function.Injective (fun i : {i // i ∈ ν.sFree} ↦ ν.childZero i.1 i.2) := by
      intro a b hab
      apply Subtype.ext
      have h0 := congrArg sZero hab
      have ha : a.1 ∈ (ν.childZero b.1 b.2).sZero :=
        h0 ▸ Finset.mem_union_right _ (Finset.mem_singleton_self a.1)
      rcases Finset.mem_union.mp ha with ha0 | hab'
      · exact absurd ha0 (notMem_sZero_of_mem_sFree a.2)
      · exact Finset.mem_singleton.mp hab'
    have hinj1 : Function.Injective (fun i : {i // i ∈ ν.sFree} ↦ ν.childOne i.1 i.2) := by
      intro a b hab
      apply Subtype.ext
      have h1 := congrArg sOne hab
      have ha : a.1 ∈ (ν.childOne b.1 b.2).sOne :=
        h1 ▸ Finset.mem_union_right _ (Finset.mem_singleton_self a.1)
      rcases Finset.mem_union.mp ha with ha1 | hab'
      · exact absurd ha1 (notMem_sOne_of_mem_sFree a.2)
      · exact Finset.mem_singleton.mp hab'
    rw [Finset.card_image_of_injective _ hinj0, Finset.card_image_of_injective _ hinj1,
      Finset.card_attach, two_mul]
  · refine Finset.disjoint_left.mpr fun μ hμ0 hμ1 ↦ ?_
    obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hμ0
    obtain ⟨⟨j, hj⟩, _, heq⟩ := Finset.mem_image.mp hμ1
    have hi0 : i ∈ (ν.childOne j hj).sZero :=
      congrArg sZero heq ▸ Finset.mem_union_right _ (Finset.mem_singleton_self i)
    exact notMem_sZero_of_mem_sFree hi hi0

end BnBNode
end BnBNode

end Papers.arxiv_2406_03504

end
