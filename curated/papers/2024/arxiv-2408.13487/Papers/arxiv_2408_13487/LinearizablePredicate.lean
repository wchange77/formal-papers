module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Cao, Liyong Lin, Lele Li, "Towards
   Automatic Linearization via SMT Solving", arXiv:2408.13487 (v1),
   https://arxiv.org/abs/2408.13487v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linearizable Predicates via Mixed-Integer Linear Inequalities

Formalization of the predicate-linearization framework from Section 2.2 ("Methodology") of
Jian Cao, Liyong Lin, and Lele Li, *"Towards Automatic Linearization via SMT Solving"*,
`arXiv:2408.13487v1` (`ijcai19-multiauthor.tex`, lines 230–255).

Given a domain box $D = D_0 \times \dots \times D_{m-1} \subseteq \mathbb{R}^m$ and a predicate
$\Phi : \mathbb{R}^m \to \mathrm{Prop}$, an $(l, k)$-reduction of $\Phi$ on $D$ is a real matrix
$X \in \mathbb{R}^{l \times (m + k + 1)}$ with $l$ linear inequalities and $k$ auxiliary binary
variables $\mathbf{u} \in \{0, 1\}^k$ such that for every $\mathbf{y} \in D$,
$$\Phi(\mathbf{y}) \iff \exists \mathbf{u} \in \{0, 1\}^k,\;
  X [\mathbf{y}, \mathbf{u}, 1]^T \le \mathbf{0}.$$

## Main declarations

- **Domain boxes, binary tuples, and block matrices**: `domainBox`, `IsBinaryTuple`,
  `finite_isBinaryTuple`, `augVec`, `SatisfiesMatrixIneq`, `contPart`, `binPart`, `constPart`,
  `ofParts`, `mulVec_augVec`, `mulVec_ofParts`.
- **`(l, k)`-linearizability and literal preprint formula**: `IsReductionOn`, `IsLKReduction`,
  `IsLKLinearizable`, `IsLiteralLKReduction`, `IsLiteralLKLinearizable`,
  `isLiteralLKReduction_zero_iff`, `IsLKReduction.isLiteralLKReduction`,
  `IsLKLinearizable.isLiteralLKLinearizable`, `isLiteralLKLinearizable_one_one`.
- **Projection and union-of-polyhedra characterizations**: `liftedFeasibleSet`,
  `isLKReduction_iff_proj_eq`, `slicePolyhedron`, `satisfiesMatrixIneq_iff_mem_slicePolyhedron`,
  `convex_slicePolyhedron`, `isClosed_slicePolyhedron`, `isLKReduction_iff_eq_biUnion_polyhedra`,
  `isClosed_feasibleSet_of_isLKLinearizable`, `not_isLinearizable_ne_zero`.
- **Linearizability, base cases, monotonicity, and finite-family conjunctions**:
  `IsLinearizable`, `isLKLinearizable_const_true`, `isLKLinearizable_const_false`,
  `isLKLinearizable_affine_le`, `isLKLinearizable_affine_eq`, `IsLKLinearizable.mono_rows`,
  `IsLKLinearizable.mono_bools`, `IsLKLinearizable.mono`, `IsLKLinearizable.and`,
  `isLKLinearizable_fin_all`, `isLinearizable_fin_all`.

## Source correspondence

Corresponds to Section 2.2 ("Methodology", lines 230–255) of
`ijcai19-multiauthor.tex` (`arXiv:2408.13487v1`):

- **Definition 1** (lines 234–242): `IsLKReduction`, `IsLKLinearizable`, and the literal formula
  `IsLiteralLKReduction`, `IsLiteralLKLinearizable`.
- **Remark 1** (lines 243–245): `liftedFeasibleSet`, `isLKReduction_iff_proj_eq`,
  `slicePolyhedron`, `convex_slicePolyhedron`, `isLKReduction_iff_eq_biUnion_polyhedra`.
- **Remark 2** (lines 246–248): identifying a reduction with its coefficient matrix `X`.
- **Definition 2** (lines 249–252): `IsLinearizable`.
- **Remark 3** (lines 253–255): extension from a single predicate to finite families of
  predicates (`IsLKLinearizable.and`, `isLKLinearizable_fin_all`, `isLinearizable_fin_all`).

## Formalization Notes

1. **Quantifier placement in Definition 1 (lines 234–242)**: The compiled preprint writes
   $\exists \mathbf{X} \in \mathbb{R}^{l \times (m+k+1)},
   \forall \mathbf{y} \in D_1 \times \dots \times D_m,
   \bigvee_{\mathbf{u} \in \{0,1\}^k}
   (\Phi(\mathbf{y}) \iff \mathbf{X}[\mathbf{y}, \mathbf{u}, 1]^T \le \mathbf{0})$,
   placing the disjunction over $\mathbf{u} \in \{0,1\}^k$ outside the biconditional rather than
   inside
   ($\Phi(\mathbf{y}) \iff
   \bigvee_{\mathbf{u} \in \{0,1\}^k} \mathbf{X}[\mathbf{y}, \mathbf{u}, 1]^T \le \mathbf{0}$).
   When $k = 0$ both formulas coincide (`isLiteralLKReduction_zero_iff`), whereas for $k \ge 1$
   the literal formula holds for every predicate $\Phi$ via the single row $2 u_1 - 1 \le 0$
   (`isLiteralLKLinearizable_one_one`, choosing $u_1 = 0$ when $\Phi(\mathbf{y})$ holds and
   $u_1 = 1$ when $\Phi(\mathbf{y})$ fails). Both the counterexample condition (line 258 /
   Formula 2, line 273) and Example 3 (line 507) use the intended MILP-projection equivalence.
2. **Projection target in Remark 1 (lines 243–245)**: Remark 1 states informally that the
   $\mathbf{y}$-projection of the inequality system spans $D_1 \times \dots \times D_m$; more
   precisely, the $\mathbf{y}$-projection of the mixed-integer feasible set over
   $(D_1 \times \dots \times D_m) \times \{0,1\}^k$ equals
   $\{\mathbf{y} \in D_1 \times \dots \times D_m \mid \Phi(\mathbf{y})\}$
   (`isLKReduction_iff_proj_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2408_13487

open scoped Matrix

/-! ### Domain boxes, binary tuples, and augmented matrix inequalities -/

section DomainAndMatrix

/-- The Cartesian product domain box $D_0 \times \dots \times D_{m-1} \subseteq \mathbb{R}^m$. -/
def domainBox {m : ℕ} (D : Fin m → Set ℝ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ D

/-- Definitional equality for `domainBox`. -/
lemma domainBox_def {m : ℕ} (D : Fin m → Set ℝ) :
    domainBox D = Set.pi Set.univ D :=
  rfl

/-- Membership in `domainBox D` holds iff every coordinate `y j` lies in `D j`. -/
@[simp, grind =]
lemma mem_domainBox_iff {m : ℕ} {D : Fin m → Set ℝ} {y : Fin m → ℝ} :
    y ∈ domainBox D ↔ ∀ j : Fin m, y j ∈ D j := by
  simp [domainBox]

/-- A real tuple `u : Fin k → ℝ` is binary if every coordinate belongs to `{0, 1}`. -/
def IsBinaryTuple {k : ℕ} (u : Fin k → ℝ) : Prop :=
  ∀ r : Fin k, Optimization.IsBinary (u r)

/-- Definitional equality for `IsBinaryTuple`. -/
lemma isBinaryTuple_def {k : ℕ} (u : Fin k → ℝ) :
    IsBinaryTuple u = ∀ r : Fin k, Optimization.IsBinary (u r) :=
  rfl

/-- A tuple `u : Fin k → ℝ` is binary iff each coordinate satisfies `Optimization.IsBinary`. -/
@[simp, grind =]
lemma isBinaryTuple_iff {k : ℕ} {u : Fin k → ℝ} :
    IsBinaryTuple u ↔ ∀ r : Fin k, Optimization.IsBinary (u r) :=
  Iff.rfl

/-- The zero tuple `0 : Fin k → ℝ` is binary. -/
lemma isBinaryTuple_zero {k : ℕ} : IsBinaryTuple (0 : Fin k → ℝ) :=
  fun _ ↦ Optimization.isBinary_zero

/-- The set $\{0, 1\}^k$ of binary tuples in `Fin k → ℝ` is finite. -/
lemma finite_isBinaryTuple {k : ℕ} : Set.Finite {u : Fin k → ℝ | IsBinaryTuple u} := by
  have hbin : Set.Finite {x : ℝ | Optimization.IsBinary x} := by
    have heq : {x : ℝ | Optimization.IsBinary x} = ({0, 1} : Set ℝ) := by
      ext x
      simp [Optimization.isBinary_iff]
    rw [heq]
    exact (Set.finite_singleton 1).insert 0
  have hpi : {u : Fin k → ℝ | IsBinaryTuple u} =
      Set.pi Set.univ (fun _ : Fin k ↦ {x : ℝ | Optimization.IsBinary x}) := by
    ext u
    simp [IsBinaryTuple]
  rw [hpi]
  exact Set.Finite.pi fun _ ↦ hbin

/-- The augmented column vector `[y, u, 1]ᵀ : Fin (m + k + 1) → ℝ` formed from continuous
coordinates `y : Fin m → ℝ`, binary coordinates `u : Fin k → ℝ`, and constant entry `1`. -/
def augVec {m k : ℕ} (y : Fin m → ℝ) (u : Fin k → ℝ) : Fin (m + k + 1) → ℝ :=
  Fin.addCases (Fin.addCases y u) (fun _ ↦ 1)

/-- Definitional equality for `augVec`. -/
lemma augVec_def {m k : ℕ} (y : Fin m → ℝ) (u : Fin k → ℝ) :
    augVec y u = Fin.addCases (Fin.addCases y u) (fun _ ↦ 1) :=
  rfl

/-- On continuous coordinates `j : Fin m`, `augVec y u` evaluates to `y j`. -/
@[simp]
lemma augVec_castAdd_castAdd {m k : ℕ} (y : Fin m → ℝ) (u : Fin k → ℝ) (j : Fin m) :
    augVec y u (Fin.castAdd 1 (Fin.castAdd k j)) = y j := by
  simp [augVec]

/-- On binary coordinates `r : Fin k`, `augVec y u` evaluates to `u r`. -/
@[simp]
lemma augVec_castAdd_natAdd {m k : ℕ} (y : Fin m → ℝ) (u : Fin k → ℝ) (r : Fin k) :
    augVec y u (Fin.castAdd 1 (Fin.natAdd m r)) = u r := by
  simp [augVec]

/-- On the constant coordinate `Fin.natAdd (m + k) t`, `augVec y u` evaluates to `1`. -/
@[simp]
lemma augVec_natAdd {m k : ℕ} (y : Fin m → ℝ) (u : Fin k → ℝ) (t : Fin 1) :
    augVec y u (Fin.natAdd (m + k) t) = 1 := by
  simp [augVec]

/-- A pair `(y, u)` satisfies the linear inequality system `X *ᵥ augVec y u ≤ 0`. -/
def SatisfiesMatrixIneq {m l k : ℕ} (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ)
    (y : Fin m → ℝ) (u : Fin k → ℝ) : Prop :=
  ∀ i : Fin l, (X *ᵥ augVec y u) i ≤ 0

/-- Definitional equality for `SatisfiesMatrixIneq`. -/
lemma satisfiesMatrixIneq_def {m l k : ℕ} (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ)
    (y : Fin m → ℝ) (u : Fin k → ℝ) :
    SatisfiesMatrixIneq X y u = ∀ i : Fin l, (X *ᵥ augVec y u) i ≤ 0 :=
  rfl

/-- `SatisfiesMatrixIneq X y u` holds iff every row of `X *ᵥ augVec y u` is nonpositive. -/
@[simp, grind =]
lemma satisfiesMatrixIneq_iff {m l k : ℕ} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ}
    {y : Fin m → ℝ} {u : Fin k → ℝ} :
    SatisfiesMatrixIneq X y u ↔ ∀ i : Fin l, (X *ᵥ augVec y u) i ≤ 0 :=
  Iff.rfl

/-- Continuous-variable coefficient block `Matrix (Fin l) (Fin m) ℝ` of `X`. -/
def contPart {m l k : ℕ} (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) :
    Matrix (Fin l) (Fin m) ℝ :=
  Matrix.of fun i j ↦ X i (Fin.castAdd 1 (Fin.castAdd k j))

/-- Binary-variable coefficient block `Matrix (Fin l) (Fin k) ℝ` of `X`. -/
def binPart {m l k : ℕ} (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) :
    Matrix (Fin l) (Fin k) ℝ :=
  Matrix.of fun i r ↦ X i (Fin.castAdd 1 (Fin.natAdd m r))

/-- Constant column `Fin l → ℝ` of `X`. -/
def constPart {m l k : ℕ} (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) : Fin l → ℝ :=
  fun i ↦ X i (Fin.natAdd (m + k) 0)

/-- Assemble an augmented inequality matrix `Matrix (Fin l) (Fin (m + k + 1)) ℝ` from its
continuous block `A`, binary block `B`, and constant column `c`. -/
def ofParts {m l k : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin l) (Fin k) ℝ)
    (c : Fin l → ℝ) : Matrix (Fin l) (Fin (m + k + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.addCases (Fin.addCases (A i) (B i)) (fun _ ↦ c i)

/-- Extracting `contPart` from `ofParts A B c` recovers `A`. -/
@[simp]
lemma contPart_ofParts {m l k : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin l) (Fin k) ℝ) (c : Fin l → ℝ) :
    contPart (ofParts A B c) = A := by
  ext i j
  simp [contPart, ofParts]

/-- Extracting `binPart` from `ofParts A B c` recovers `B`. -/
@[simp]
lemma binPart_ofParts {m l k : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin l) (Fin k) ℝ) (c : Fin l → ℝ) :
    binPart (ofParts A B c) = B := by
  ext i r
  simp [binPart, ofParts]

/-- Extracting `constPart` from `ofParts A B c` recovers `c`. -/
@[simp]
lemma constPart_ofParts {m l k : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin l) (Fin k) ℝ) (c : Fin l → ℝ) :
    constPart (ofParts A B c) = c := by
  ext i
  simp [constPart, ofParts]

/-- Row-wise block expansion of `(X *ᵥ augVec y u) i`. -/
theorem mulVec_augVec {m l k : ℕ} (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ)
    (y : Fin m → ℝ) (u : Fin k → ℝ) (i : Fin l) :
    (X *ᵥ augVec y u) i = (contPart X *ᵥ y) i + (binPart X *ᵥ u) i + constPart X i := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [contPart, binPart, constPart, Matrix.mulVec, dotProduct]

/-- Row-wise block expansion of `(ofParts A B c *ᵥ augVec y u) i`. -/
@[simp]
theorem mulVec_ofParts {m l k : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin l) (Fin k) ℝ) (c : Fin l → ℝ) (y : Fin m → ℝ) (u : Fin k → ℝ) (i : Fin l) :
    (ofParts A B c *ᵥ augVec y u) i = (A *ᵥ y) i + (B *ᵥ u) i + c i := by
  rw [mulVec_augVec, contPart_ofParts, binPart_ofParts, constPart_ofParts]

end DomainAndMatrix

/-! ### `(l, k)`-linearizability and the literal preprint formula -/

section LKLinearizable

/-- A matrix `X : Matrix (Fin l) (Fin (m + k + 1)) ℝ` is an `(l, k)`-reduction of `Φ` on `U`
if for every `y ∈ U`, `Φ y` holds iff there exists a binary tuple `u ∈ {0, 1}^k` satisfying
`X *ᵥ augVec y u ≤ 0`. -/
def IsReductionOn {m : ℕ} (U : Set (Fin m → ℝ)) (Φ : (Fin m → ℝ) → Prop) (l k : ℕ)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) : Prop :=
  ∀ y ∈ U, Φ y ↔ ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ SatisfiesMatrixIneq X y u

/-- Definitional equality for `IsReductionOn`. -/
lemma isReductionOn_def {m : ℕ} (U : Set (Fin m → ℝ)) (Φ : (Fin m → ℝ) → Prop) (l k : ℕ)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) :
    IsReductionOn U Φ l k X =
      ∀ y ∈ U, Φ y ↔ ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ SatisfiesMatrixIneq X y u :=
  rfl

/-- Unfolding lemma for `IsReductionOn`. -/
@[simp, grind =]
lemma isReductionOn_iff {m : ℕ} {U : Set (Fin m → ℝ)} {Φ : (Fin m → ℝ) → Prop} {l k : ℕ}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} :
    IsReductionOn U Φ l k X ↔
      ∀ y ∈ U, Φ y ↔ ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ SatisfiesMatrixIneq X y u :=
  Iff.rfl

/-- A matrix `X` is an `(l, k)`-reduction of `Φ` on domain box `D` if it is a reduction of `Φ` on
`domainBox D`. -/
def IsLKReduction {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop) (l k : ℕ)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) : Prop :=
  IsReductionOn (domainBox D) Φ l k X

/-- Definitional equality for `IsLKReduction`. -/
lemma isLKReduction_def {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop) (l k : ℕ)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) :
    IsLKReduction D Φ l k X = IsReductionOn (domainBox D) Φ l k X :=
  rfl

/-- Unfolding lemma for `IsLKReduction`. -/
lemma isLKReduction_iff {m : ℕ} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop} {l k : ℕ}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} :
    IsLKReduction D Φ l k X ↔
      ∀ y ∈ domainBox D, Φ y ↔ ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ SatisfiesMatrixIneq X y u :=
  Iff.rfl

/-- A predicate `Φ` is `(l, k)`-linearizable on `D` if it admits an `(l, k)`-reduction `X`. -/
def IsLKLinearizable {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop) (l k : ℕ) : Prop :=
  ∃ X : Matrix (Fin l) (Fin (m + k + 1)) ℝ, IsLKReduction D Φ l k X

/-- Definitional equality for `IsLKLinearizable`. -/
lemma isLKLinearizable_def {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop) (l k : ℕ) :
    IsLKLinearizable D Φ l k =
      ∃ X : Matrix (Fin l) (Fin (m + k + 1)) ℝ, IsLKReduction D Φ l k X :=
  rfl

/-- Unfolding lemma for `IsLKLinearizable`. -/
lemma isLKLinearizable_iff {m : ℕ} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop} {l k : ℕ} :
    IsLKLinearizable D Φ l k ↔
      ∃ X : Matrix (Fin l) (Fin (m + k + 1)) ℝ, IsLKReduction D Φ l k X :=
  Iff.rfl

/-- The literal quantifier placement from the preprint: for every `y ∈ domainBox D`, there exists
`u ∈ {0, 1}^k` such that `Φ y ↔ SatisfiesMatrixIneq X y u`. -/
def IsLiteralLKReduction {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop) (l k : ℕ)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) : Prop :=
  ∀ y ∈ domainBox D, ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ (Φ y ↔ SatisfiesMatrixIneq X y u)

/-- Definitional equality for `IsLiteralLKReduction`. -/
lemma isLiteralLKReduction_def {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop) (l k : ℕ)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) :
    IsLiteralLKReduction D Φ l k X =
      ∀ y ∈ domainBox D, ∃ u : Fin k → ℝ, IsBinaryTuple u ∧ (Φ y ↔ SatisfiesMatrixIneq X y u) :=
  rfl

/-- Existence of a matrix satisfying `IsLiteralLKReduction D Φ l k`. -/
def IsLiteralLKLinearizable {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop)
    (l k : ℕ) : Prop :=
  ∃ X : Matrix (Fin l) (Fin (m + k + 1)) ℝ, IsLiteralLKReduction D Φ l k X

/-- Definitional equality for `IsLiteralLKLinearizable`. -/
lemma isLiteralLKLinearizable_def {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop)
    (l k : ℕ) :
    IsLiteralLKLinearizable D Φ l k =
      ∃ X : Matrix (Fin l) (Fin (m + k + 1)) ℝ, IsLiteralLKReduction D Φ l k X :=
  rfl

/-- When `k = 0`, `IsLiteralLKReduction` coincides with `IsLKReduction` because `Fin 0 → ℝ` is a
subsingleton inhabited by `0`. -/
theorem isLiteralLKReduction_zero_iff {m l : ℕ} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + 0 + 1)) ℝ} :
    IsLiteralLKReduction D Φ l 0 X ↔ IsLKReduction D Φ l 0 X := by
  refine forall₂_congr fun y _ ↦ ?_
  constructor
  · rintro ⟨u, _, hu⟩
    have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0
    exact ⟨fun hΦ ↦ ⟨0, isBinaryTuple_zero, hu.mp hΦ⟩,
      fun ⟨v, _, hv⟩ ↦ hu.mpr (Subsingleton.elim v 0 ▸ hv)⟩
  · intro h
    refine ⟨0, isBinaryTuple_zero, ⟨fun hΦ ↦ ?_, fun hsat ↦ h.mpr ⟨0, isBinaryTuple_zero, hsat⟩⟩⟩
    obtain ⟨v, _, hv⟩ := h.mp hΦ
    exact Subsingleton.elim v 0 ▸ hv

/-- Every `(l, k)`-reduction satisfies the literal formula `IsLiteralLKReduction`. -/
theorem IsLKReduction.isLiteralLKReduction {m l k : ℕ} {D : Fin m → Set ℝ}
    {Φ : (Fin m → ℝ) → Prop} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ}
    (h : IsLKReduction D Φ l k X) :
    IsLiteralLKReduction D Φ l k X := by
  classical
  intro y hy
  rcases Classical.em (Φ y) with hΦ | hnΦ
  · obtain ⟨u, hu, hsat⟩ := (h y hy).mp hΦ
    exact ⟨u, hu, iff_of_true hΦ hsat⟩
  · refine ⟨0, isBinaryTuple_zero, iff_of_false hnΦ fun hsat ↦ ?_⟩
    exact hnΦ ((h y hy).mpr ⟨0, isBinaryTuple_zero, hsat⟩)

/-- Every `(l, k)`-linearizable predicate satisfies `IsLiteralLKLinearizable`. -/
theorem IsLKLinearizable.isLiteralLKLinearizable {m l k : ℕ} {D : Fin m → Set ℝ}
    {Φ : (Fin m → ℝ) → Prop} (h : IsLKLinearizable D Φ l k) :
    IsLiteralLKLinearizable D Φ l k :=
  let ⟨X, hX⟩ := h
  ⟨X, hX.isLiteralLKReduction⟩

/-- With `k = 1` auxiliary binary variable, every predicate `Φ` satisfies
`IsLiteralLKLinearizable D Φ 1 1` via the single inequality `2 * u 0 - 1 ≤ 0`. -/
theorem isLiteralLKLinearizable_one_one {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop) :
    IsLiteralLKLinearizable D Φ 1 1 := by
  classical
  refine ⟨ofParts (0 : Matrix (Fin 1) (Fin m) ℝ) (Matrix.of fun _ _ ↦ 2) (fun _ ↦ -1),
    fun y _ ↦ ?_⟩
  rcases Classical.em (Φ y) with hΦ | hnΦ
  · refine ⟨0, isBinaryTuple_zero, iff_of_true hΦ fun i ↦ ?_⟩
    fin_cases i
    rw [mulVec_ofParts]
    simp
  · refine ⟨fun _ ↦ 1, fun _ ↦ Optimization.isBinary_one, iff_of_false hnΦ fun hsat ↦ ?_⟩
    have h0 := hsat 0
    rw [mulVec_ofParts] at h0
    simp [Matrix.mulVec, dotProduct] at h0

end LKLinearizable

/-! ### Projection and union-of-polyhedra characterizations -/

section PolyhedraAndProjection

/-- The lifted mixed-integer feasible set in `(Fin m → ℝ) × (Fin k → ℝ)` consisting of pairs
`(y, u)` with `y ∈ domainBox D`, `u ∈ {0, 1}^k`, and `X *ᵥ augVec y u ≤ 0`. -/
def liftedFeasibleSet {m l k : ℕ} (D : Fin m → Set ℝ)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) : Set ((Fin m → ℝ) × (Fin k → ℝ)) :=
  {p | p.1 ∈ domainBox D ∧ IsBinaryTuple p.2 ∧ SatisfiesMatrixIneq X p.1 p.2}

/-- Definitional equality for `liftedFeasibleSet`. -/
lemma liftedFeasibleSet_def {m l k : ℕ} (D : Fin m → Set ℝ)
    (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ) :
    liftedFeasibleSet D X =
      {p | p.1 ∈ domainBox D ∧ IsBinaryTuple p.2 ∧ SatisfiesMatrixIneq X p.1 p.2} :=
  rfl

/-- Membership characterization for `liftedFeasibleSet`. -/
@[simp, grind =]
lemma mem_liftedFeasibleSet_iff {m l k : ℕ} {D : Fin m → Set ℝ}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} {p : (Fin m → ℝ) × (Fin k → ℝ)} :
    p ∈ liftedFeasibleSet D X ↔
      p.1 ∈ domainBox D ∧ IsBinaryTuple p.2 ∧ SatisfiesMatrixIneq X p.1 p.2 :=
  Iff.rfl

/-- `X` is an `(l, k)`-reduction of `Φ` on `D` iff the projection of `liftedFeasibleSet D X` onto
the continuous variables `y` equals `{y ∈ domainBox D | Φ y}`. -/
theorem isLKReduction_iff_proj_eq {m l k : ℕ} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} :
    IsLKReduction D Φ l k X ↔
      (Prod.fst '' liftedFeasibleSet D X) = {y ∈ domainBox D | Φ y} := by
  constructor
  · intro h
    ext y
    constructor
    · rintro ⟨⟨y', u⟩, ⟨hy', hu, hsat⟩, rfl⟩
      exact ⟨hy', (h y' hy').mpr ⟨u, hu, hsat⟩⟩
    · rintro ⟨hy, hΦ⟩
      obtain ⟨u, hu, hsat⟩ := (h y hy).mp hΦ
      exact ⟨⟨y, u⟩, ⟨hy, hu, hsat⟩, rfl⟩
  · intro h y hy
    have hy' : y ∈ Prod.fst '' liftedFeasibleSet D X ↔ y ∈ {y ∈ domainBox D | Φ y} := by
      rw [h]
    constructor
    · intro hΦ
      obtain ⟨⟨y', u⟩, ⟨_, hu, hsat⟩, rfl⟩ := hy'.mpr ⟨hy, hΦ⟩
      exact ⟨u, hu, hsat⟩
    · rintro ⟨u, hu, hsat⟩
      exact (hy'.mp ⟨⟨y, u⟩, ⟨hy, hu, hsat⟩, rfl⟩).2

/-- For a fixed binary tuple `u : Fin k → ℝ`, the continuous `y`-slice of `X *ᵥ augVec y u ≤ 0`
expressed as a half-space polyhedron `{y | contPart X *ᵥ y ≤ -(binPart X *ᵥ u) - constPart X}`. -/
def slicePolyhedron {m l k : ℕ} (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ)
    (u : Fin k → ℝ) : Set (Fin m → ℝ) :=
  (contPart X).halfspacePolyhedron (fun i ↦ -(binPart X *ᵥ u) i - constPart X i)

/-- Definitional equality for `slicePolyhedron`. -/
lemma slicePolyhedron_def {m l k : ℕ} (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ)
    (u : Fin k → ℝ) :
    slicePolyhedron X u =
      (contPart X).halfspacePolyhedron (fun i ↦ -(binPart X *ᵥ u) i - constPart X i) :=
  rfl

/-- Membership in `slicePolyhedron X u` unfolds to the continuous half-space inequalities. -/
@[simp, grind =]
lemma mem_slicePolyhedron_iff {m l k : ℕ} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ}
    {u : Fin k → ℝ} {y : Fin m → ℝ} :
    y ∈ slicePolyhedron X u ↔
      contPart X *ᵥ y ≤ fun i ↦ -(binPart X *ᵥ u) i - constPart X i :=
  Iff.rfl

/-- A pair `(y, u)` satisfies `X *ᵥ augVec y u ≤ 0` iff `y ∈ slicePolyhedron X u`. -/
theorem satisfiesMatrixIneq_iff_mem_slicePolyhedron {m l k : ℕ}
    {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} {y : Fin m → ℝ} {u : Fin k → ℝ} :
    SatisfiesMatrixIneq X y u ↔ y ∈ slicePolyhedron X u := by
  simp only [satisfiesMatrixIneq_iff, mem_slicePolyhedron_iff, Pi.le_def, mulVec_augVec]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> linarith

/-- Every `u`-slice `slicePolyhedron X u` is convex in `Fin m → ℝ`. -/
theorem convex_slicePolyhedron {m l k : ℕ} (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ)
    (u : Fin k → ℝ) : Convex ℝ (slicePolyhedron X u) :=
  (contPart X).convex_halfspacePolyhedron _

/-- Every `u`-slice `slicePolyhedron X u` is closed in `Fin m → ℝ`. -/
theorem isClosed_slicePolyhedron {m l k : ℕ} (X : Matrix (Fin l) (Fin (m + k + 1)) ℝ)
    (u : Fin k → ℝ) : IsClosed (slicePolyhedron X u) :=
  (contPart X).isClosed_halfspacePolyhedron _

/-- `X` is an `(l, k)`-reduction of `Φ` on `D` iff the feasible subset `{y ∈ domainBox D | Φ y}`
equals the intersection of `domainBox D` with the finite union of polyhedra
`⋃ u ∈ {u | IsBinaryTuple u}, slicePolyhedron X u`. -/
theorem isLKReduction_iff_eq_biUnion_polyhedra {m l k : ℕ} {D : Fin m → Set ℝ}
    {Φ : (Fin m → ℝ) → Prop} {X : Matrix (Fin l) (Fin (m + k + 1)) ℝ} :
    IsLKReduction D Φ l k X ↔
      {y ∈ domainBox D | Φ y} =
        domainBox D ∩ ⋃ u ∈ {u : Fin k → ℝ | IsBinaryTuple u}, slicePolyhedron X u := by
  simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred, exists_prop,
    ← satisfiesMatrixIneq_iff_mem_slicePolyhedron, IsLKReduction, isReductionOn_iff]
  constructor
  · intro h y
    exact ⟨fun ⟨hy, hΦ⟩ ↦ ⟨hy, (h y hy).mp hΦ⟩, fun ⟨hy, hu⟩ ↦ ⟨hy, (h y hy).mpr hu⟩⟩
  · intro h y hy
    exact ⟨fun hΦ ↦ (h y).mp ⟨hy, hΦ⟩ |>.2, fun hu ↦ (h y).mpr ⟨hy, hu⟩ |>.2⟩

/-- If `domainBox D` is closed and `Φ` is `(l, k)`-linearizable on `D`, then
`{y ∈ domainBox D | Φ y}` is closed in `Fin m → ℝ`. -/
theorem isClosed_feasibleSet_of_isLKLinearizable {m l k : ℕ} {D : Fin m → Set ℝ}
    {Φ : (Fin m → ℝ) → Prop} (hD : IsClosed (domainBox D)) (h : IsLKLinearizable D Φ l k) :
    IsClosed {y ∈ domainBox D | Φ y} := by
  obtain ⟨X, hX⟩ := h
  rw [isLKReduction_iff_eq_biUnion_polyhedra.mp hX]
  exact hD.inter (finite_isBinaryTuple.isClosed_biUnion fun u _ ↦ isClosed_slicePolyhedron X u)

end PolyhedraAndProjection

/-! ### Linearizability, base cases, monotonicity, and finite-family composition -/

section LinearizableAndComposition

/-- A predicate `Φ` is linearizable on `D` if it is `(l, k)`-linearizable for some `l ≥ 1`
and `k : ℕ`. -/
def IsLinearizable {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop) : Prop :=
  ∃ l ≥ 1, ∃ k : ℕ, IsLKLinearizable D Φ l k

/-- Definitional equality for `IsLinearizable`. -/
lemma isLinearizable_def {m : ℕ} (D : Fin m → Set ℝ) (Φ : (Fin m → ℝ) → Prop) :
    IsLinearizable D Φ = ∃ l ≥ 1, ∃ k : ℕ, IsLKLinearizable D Φ l k :=
  rfl

/-- Unfolding lemma for `IsLinearizable`. -/
lemma isLinearizable_iff {m : ℕ} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop} :
    IsLinearizable D Φ ↔ ∃ l ≥ 1, ∃ k : ℕ, IsLKLinearizable D Φ l k :=
  Iff.rfl

/-- On `ℝ`, the non-closed predicate `y 0 ≠ 0` is not linearizable for any `(l, k)`. -/
theorem not_isLinearizable_ne_zero :
    ¬ IsLinearizable (fun _ : Fin 1 ↦ (Set.univ : Set ℝ)) (fun y ↦ y 0 ≠ 0) := by
  rintro ⟨l, _, k, hlk⟩
  have hD : IsClosed (domainBox fun _ : Fin 1 ↦ (Set.univ : Set ℝ)) := by
    have huniv : domainBox (fun _ : Fin 1 ↦ (Set.univ : Set ℝ)) = Set.univ := by
      ext y
      simp
    rw [huniv]
    exact isClosed_univ
  have hclosed := isClosed_feasibleSet_of_isLKLinearizable hD hlk
  have hset : {y ∈ domainBox (fun _ : Fin 1 ↦ (Set.univ : Set ℝ)) | y 0 ≠ 0} =
      ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ))ᶜ := by
    ext y
    simp only [Set.mem_ofPred, mem_domainBox_iff, Set.mem_univ, implies_true, true_and,
      Set.mem_compl_iff, Set.mem_singleton_iff, ne_eq, not_iff_not]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
    fin_cases i
    exact h
  rw [hset, isClosed_compl_iff, Metric.isOpen_iff] at hclosed
  obtain ⟨ε, hε, hball⟩ := hclosed (0 : Fin 1 → ℝ) rfl
  let y : Fin 1 → ℝ := fun _ ↦ ε / 2
  have hy_ball : y ∈ Metric.ball (0 : Fin 1 → ℝ) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    simp [y, abs_of_pos hε]
    linarith
  have hy0 : y 0 = 0 := congr_fun (hball hy_ball) 0
  simp [y] at hy0
  linarith

/-- The identically true predicate is `(1, 0)`-linearizable on any domain box `D`. -/
theorem isLKLinearizable_const_true {m : ℕ} (D : Fin m → Set ℝ) :
    IsLKLinearizable D (fun _ ↦ True) 1 0 := by
  refine ⟨0, fun y _ ↦ ⟨fun _ ↦ ⟨0, isBinaryTuple_zero, fun i ↦ ?_⟩, fun _ ↦ trivial⟩⟩
  simp

/-- The identically false predicate is `(1, 0)`-linearizable on any domain box `D`. -/
theorem isLKLinearizable_const_false {m : ℕ} (D : Fin m → Set ℝ) :
    IsLKLinearizable D (fun _ ↦ False) 1 0 := by
  refine ⟨ofParts (0 : Matrix (Fin 1) (Fin m) ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ ↦ 1),
    fun y _ ↦ ⟨False.elim, fun ⟨u, _, hu⟩ ↦ ?_⟩⟩
  have h0 := hu 0
  simp at h0
  linarith

/-- Every affine half-space predicate `a ⬝ᵥ y ≤ b` is `(1, 0)`-linearizable on any domain box
`D`. -/
theorem isLKLinearizable_affine_le {m : ℕ} (D : Fin m → Set ℝ) (a : Fin m → ℝ) (b : ℝ) :
    IsLKLinearizable D (fun y ↦ a ⬝ᵥ y ≤ b) 1 0 := by
  let A : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ ↦ a
  refine ⟨ofParts A (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ ↦ -b), fun y _ ↦ ?_⟩
  have hmul : (A *ᵥ y) 0 = a ⬝ᵥ y := rfl
  constructor
  · intro hy
    refine ⟨0, isBinaryTuple_zero, fun i ↦ ?_⟩
    fin_cases i
    dsimp
    simp only [mulVec_ofParts, Matrix.zero_mulVec, Pi.zero_apply, add_zero, hmul]
    linarith
  · rintro ⟨u, _, hu⟩
    have h0 := hu 0
    simp only [mulVec_ofParts, Matrix.zero_mulVec, Pi.zero_apply, add_zero, hmul] at h0
    linarith

/-- Every affine hyperplane predicate `a ⬝ᵥ y = b` is `(2, 0)`-linearizable on any domain box
`D`. -/
theorem isLKLinearizable_affine_eq {m : ℕ} (D : Fin m → Set ℝ) (a : Fin m → ℝ) (b : ℝ) :
    IsLKLinearizable D (fun y ↦ a ⬝ᵥ y = b) 2 0 := by
  let A : Matrix (Fin 2) (Fin m) ℝ := Matrix.of fun i : Fin 2 ↦ if i = 0 then a else -a
  refine ⟨ofParts A (0 : Matrix (Fin 2) (Fin 0) ℝ) (fun i : Fin 2 ↦ if i = 0 then -b else b),
    fun y _ ↦ ?_⟩
  have hmul0 : (A *ᵥ y) 0 = a ⬝ᵥ y := rfl
  have hmul1 : (A *ᵥ y) 1 = -(a ⬝ᵥ y) := by
    have hrow1 : (A *ᵥ y) 1 = (-a) ⬝ᵥ y := rfl
    rw [hrow1, neg_dotProduct]
  constructor
  · intro hy
    refine ⟨0, isBinaryTuple_zero, fun i ↦ ?_⟩
    fin_cases i <;> dsimp <;>
      simp only [mulVec_ofParts, Matrix.zero_mulVec, Pi.zero_apply, add_zero,
        ↓reduceIte, Fin.reduceEq] <;> linarith
  · rintro ⟨u, _, hu⟩
    have h0 := hu 0
    have h1 := hu 1
    simp only [mulVec_ofParts, Matrix.zero_mulVec, Pi.zero_apply, add_zero,
      ↓reduceIte, Fin.reduceEq] at h0 h1
    linarith

/-- Adding unused zero rows preserves `(l, k)`-linearizability: if `l ≤ l'`, then
`IsLKLinearizable D Φ l k → IsLKLinearizable D Φ l' k`. -/
theorem IsLKLinearizable.mono_rows {m : ℕ} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {l l' k : ℕ} (hll' : l ≤ l') (h : IsLKLinearizable D Φ l k) :
    IsLKLinearizable D Φ l' k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hll'
  obtain ⟨X, hX⟩ := h
  let X' : Matrix (Fin (l + d)) (Fin (m + k + 1)) ℝ :=
    Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ X i₁ j) (fun _ ↦ 0) i
  have hrow_left : ∀ (y : Fin m → ℝ) (u : Fin k → ℝ) (i₁ : Fin l),
      (X' *ᵥ augVec y u) (Fin.castAdd d i₁) = (X *ᵥ augVec y u) i₁ := by
    intro y u i₁
    simp only [X', Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_left]
  have hrow_right : ∀ (y : Fin m → ℝ) (u : Fin k → ℝ) (i₂ : Fin d),
      (X' *ᵥ augVec y u) (Fin.natAdd l i₂) = 0 := by
    intro y u i₂
    simp only [X', Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right, zero_mul,
      Finset.sum_const_zero]
  refine ⟨X', fun y hy ↦ (hX y hy).trans ?_⟩
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hsat i
    induction i using Fin.addCases with
    | left i₁ => exact (hrow_left y u i₁) ▸ hsat i₁
    | right i₂ => exact (hrow_right y u i₂) ▸ le_rfl
  · intro hsat i₁
    exact (hrow_left y u i₁) ▸ hsat (Fin.castAdd d i₁)

/-- Adding unused binary variables with zero columns preserves `(l, k)`-linearizability: if
`k ≤ k'`, then `IsLKLinearizable D Φ l k → IsLKLinearizable D Φ l k'`. -/
theorem IsLKLinearizable.mono_bools {m : ℕ} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {l k k' : ℕ} (hkk' : k ≤ k') (h : IsLKLinearizable D Φ l k) :
    IsLKLinearizable D Φ l k' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  obtain ⟨X, hX⟩ := h
  let B' : Matrix (Fin l) (Fin (k + d)) ℝ :=
    Matrix.of fun i ↦ Fin.addCases (binPart X i) (fun _ ↦ 0)
  let X' : Matrix (Fin l) (Fin (m + (k + d) + 1)) ℝ :=
    ofParts (contPart X) B' (constPart X)
  have hmul : ∀ (y : Fin m → ℝ) (u' : Fin (k + d) → ℝ) (i : Fin l),
      (X' *ᵥ augVec y u') i = (X *ᵥ augVec y (fun r ↦ u' (Fin.castAdd d r))) i := by
    intro y u' i
    rw [mulVec_ofParts, mulVec_augVec]
    congr 1
    congr 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp [B', Matrix.mulVec, dotProduct]
  refine ⟨X', fun y hy ↦ (hX y hy).trans ?_⟩
  constructor
  · rintro ⟨u, hu, hsat⟩
    refine ⟨Fin.addCases u (fun _ ↦ 0), fun r ↦ ?_, fun i ↦ ?_⟩
    · induction r using Fin.addCases with
      | left r₁ => simpa only [Fin.addCases_left] using hu r₁
      | right r₂ => simpa only [Fin.addCases_right] using Optimization.isBinary_zero
    · rw [hmul]
      simp only [Fin.addCases_left]
      exact hsat i
  · rintro ⟨u', hu', hsat'⟩
    refine ⟨fun r ↦ u' (Fin.castAdd d r), fun r ↦ hu' (Fin.castAdd d r), fun i ↦ ?_⟩
    rw [← hmul]
    exact hsat' i

/-- Joint monotonicity of `(l, k)`-linearizability in both row count `l` and binary variable
count `k`. -/
theorem IsLKLinearizable.mono {m : ℕ} {D : Fin m → Set ℝ} {Φ : (Fin m → ℝ) → Prop}
    {l l' k k' : ℕ} (hll' : l ≤ l') (hkk' : k ≤ k') (h : IsLKLinearizable D Φ l k) :
    IsLKLinearizable D Φ l' k' :=
  (h.mono_rows hll').mono_bools hkk'

/-- Conjunction of two linearizable predicates: if `Φ₁` is `(l₁, k₁)`-linearizable and `Φ₂` is
`(l₂, k₂)`-linearizable on `D`, then `fun y ↦ Φ₁ y ∧ Φ₂ y` is
`(l₁ + l₂, k₁ + k₂)`-linearizable on `D`. -/
theorem IsLKLinearizable.and {m : ℕ} {D : Fin m → Set ℝ} {Φ₁ Φ₂ : (Fin m → ℝ) → Prop}
    {l₁ k₁ l₂ k₂ : ℕ} (h₁ : IsLKLinearizable D Φ₁ l₁ k₁) (h₂ : IsLKLinearizable D Φ₂ l₂ k₂) :
    IsLKLinearizable D (fun y ↦ Φ₁ y ∧ Φ₂ y) (l₁ + l₂) (k₁ + k₂) := by
  obtain ⟨X₁, hX₁⟩ := h₁
  obtain ⟨X₂, hX₂⟩ := h₂
  let A : Matrix (Fin (l₁ + l₂)) (Fin m) ℝ :=
    Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ contPart X₁ i₁ j) (fun i₂ ↦ contPart X₂ i₂ j) i
  let B : Matrix (Fin (l₁ + l₂)) (Fin (k₁ + k₂)) ℝ :=
    Matrix.of (Fin.addCases
      (fun i₁ ↦ Fin.addCases (binPart X₁ i₁) (fun _ ↦ 0))
      (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (binPart X₂ i₂)))
  let c : Fin (l₁ + l₂) → ℝ := Fin.addCases (constPart X₁) (constPart X₂)
  let X : Matrix (Fin (l₁ + l₂)) (Fin (m + (k₁ + k₂) + 1)) ℝ := ofParts A B c
  have hrow₁ : ∀ (y : Fin m → ℝ) (u : Fin (k₁ + k₂) → ℝ) (i₁ : Fin l₁),
      (X *ᵥ augVec y u) (Fin.castAdd l₂ i₁) =
        (X₁ *ᵥ augVec y (fun r₁ ↦ u (Fin.castAdd k₂ r₁))) i₁ := by
    intro y u i₁
    rw [mulVec_ofParts, mulVec_augVec]
    have hA : (A *ᵥ y) (Fin.castAdd l₂ i₁) = (contPart X₁ *ᵥ y) i₁ := by
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_left]
    have hB : (B *ᵥ u) (Fin.castAdd l₂ i₁) =
        (binPart X₁ *ᵥ fun r₁ ↦ u (Fin.castAdd k₂ r₁)) i₁ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
      simp [B, Matrix.mulVec, dotProduct]
    have hc : c (Fin.castAdd l₂ i₁) = constPart X₁ i₁ := by
      simp only [c, Fin.addCases_left]
    rw [hA, hB, hc]
  have hrow₂ : ∀ (y : Fin m → ℝ) (u : Fin (k₁ + k₂) → ℝ) (i₂ : Fin l₂),
      (X *ᵥ augVec y u) (Fin.natAdd l₁ i₂) =
        (X₂ *ᵥ augVec y (fun r₂ ↦ u (Fin.natAdd k₁ r₂))) i₂ := by
    intro y u i₂
    rw [mulVec_ofParts, mulVec_augVec]
    have hA : (A *ᵥ y) (Fin.natAdd l₁ i₂) = (contPart X₂ *ᵥ y) i₂ := by
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right]
    have hB : (B *ᵥ u) (Fin.natAdd l₁ i₂) =
        (binPart X₂ *ᵥ fun r₂ ↦ u (Fin.natAdd k₁ r₂)) i₂ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
      simp [B, Matrix.mulVec, dotProduct]
    have hc : c (Fin.natAdd l₁ i₂) = constPart X₂ i₂ := by
      simp only [c, Fin.addCases_right]
    rw [hA, hB, hc]
  refine ⟨X, fun y hy ↦ ?_⟩
  constructor
  · rintro ⟨hΦ₁, hΦ₂⟩
    obtain ⟨u₁, hu₁, hs₁⟩ := (hX₁ y hy).mp hΦ₁
    obtain ⟨u₂, hu₂, hs₂⟩ := (hX₂ y hy).mp hΦ₂
    refine ⟨Fin.addCases u₁ u₂, fun r ↦ ?_, fun i ↦ ?_⟩
    · induction r using Fin.addCases with
      | left r₁ => simpa only [Fin.addCases_left] using hu₁ r₁
      | right r₂ => simpa only [Fin.addCases_right] using hu₂ r₂
    · induction i using Fin.addCases with
      | left i₁ =>
        rw [hrow₁]
        simp only [Fin.addCases_left]
        exact hs₁ i₁
      | right i₂ =>
        rw [hrow₂]
        simp only [Fin.addCases_right]
        exact hs₂ i₂
  · rintro ⟨u, hu, hs⟩
    refine ⟨(hX₁ y hy).mpr ⟨fun r₁ ↦ u (Fin.castAdd k₂ r₁), fun r₁ ↦ hu (Fin.castAdd k₂ r₁),
      fun i₁ ↦ ?_⟩, (hX₂ y hy).mpr ⟨fun r₂ ↦ u (Fin.natAdd k₁ r₂),
      fun r₂ ↦ hu (Fin.natAdd k₁ r₂), fun i₂ ↦ ?_⟩⟩
    · rw [← hrow₁]
      exact hs (Fin.castAdd l₂ i₁)
    · rw [← hrow₂]
      exact hs (Fin.natAdd l₁ i₂)

/-- Conjunction of a finite family of `(l r, k r)`-linearizable predicates is
`(∑ r, l r, ∑ r, k r)`-linearizable. -/
theorem isLKLinearizable_fin_all {m p : ℕ} {D : Fin m → Set ℝ}
    (Φ : Fin p → (Fin m → ℝ) → Prop) (l k : Fin p → ℕ)
    (h : ∀ r, IsLKLinearizable D (Φ r) (l r) (k r)) :
    IsLKLinearizable D (fun y ↦ ∀ r, Φ r y) (∑ r, l r) (∑ r, k r) := by
  induction p with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨0, fun y _ ↦ ⟨fun _ ↦ ⟨0, isBinaryTuple_zero, fun i ↦ Fin.elim0 i⟩,
      fun _ r ↦ Fin.elim0 r⟩⟩
  | succ p ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hiff : (fun y ↦ ∀ r : Fin (p + 1), Φ r y) =
        (fun y ↦ Φ 0 y ∧ ∀ r : Fin p, Φ r.succ y) := by
      ext y
      simp only [Fin.forall_fin_succ]
    rw [hiff]
    exact (h 0).and (ih (fun r ↦ Φ r.succ) (fun r ↦ l r.succ) (fun r ↦ k r.succ)
      (fun r ↦ h r.succ))

/-- Conjunction of a finite family of linearizable predicates is linearizable. -/
theorem isLinearizable_fin_all {m p : ℕ} {D : Fin m → Set ℝ}
    (Φ : Fin p → (Fin m → ℝ) → Prop) (h : ∀ r, IsLinearizable D (Φ r)) :
    IsLinearizable D (fun y ↦ ∀ r, Φ r y) := by
  classical
  choose l _ k hlk using h
  have hsum := isLKLinearizable_fin_all Φ l k hlk
  exact ⟨max 1 (∑ r, l r), le_max_left 1 _, ∑ r, k r, hsum.mono_rows (le_max_right 1 _)⟩

end LinearizableAndComposition

end Papers.arxiv_2408_13487
