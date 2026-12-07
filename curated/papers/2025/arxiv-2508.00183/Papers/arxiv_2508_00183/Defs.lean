module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Fang Li, Mary Wootters, "Improved
   Bounds on Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2508.00183
   (v1), https://arxiv.org/abs/2508.00183. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.InformationTheory.Hamming

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Core Definitions for Quantized Linear Computation Protocols

This module collects the core mathematical definitions and basic API lemmas for exact and
approximate quantized linear computation protocols (`arXiv:2508.00183`,
Sections II.A, III.B, and IV, `arXiv:2508.00183v1`):

1. **Quantized linear functionals and column subspaces**: `quantizedLinearFun`,
   `quantizedFunctionClass`, `targetMatrix`, `card_colIndex_targetMatrix`, `matrixCol`,
   `colSubspace`.
2. **Exact $\mathcal{A}$-protocols and feasible pairs**: `Protocol`, `PmOneProtocol`,
   `protocolEquivFinMatrix`, `pmOneAlphabet`, `coeSignVec`, `allOnesSignVec`, `negSignVec`,
   `IsFeasiblePair`, `IsPmOneFeasiblePair`.
3. **Block protocols**: `BlockProtocol`, `BlockProtocol.encodingMatrix`,
   `BlockProtocol.toPmOneProtocol`.
4. **Approximate recovery protocols**: `l2SqNorm`, `ApproxProtocol`, `PmOneApproxProtocol`,
   `Protocol.toApproxProtocol`, `IsApproxFeasiblePair`, `IsPmOneApproxFeasiblePair`.

## Main declarations

- `Papers.arxiv_2508_00183.quantizedLinearFun`,
  `Papers.arxiv_2508_00183.quantizedFunctionClass`,
  `Papers.arxiv_2508_00183.targetMatrix`, `Papers.arxiv_2508_00183.colSubspace`
- `Papers.arxiv_2508_00183.Protocol`, `Papers.arxiv_2508_00183.protocolEquivFinMatrix`,
  `Papers.arxiv_2508_00183.pmOneAlphabet`, `Papers.arxiv_2508_00183.PmOneProtocol`,
  `Papers.arxiv_2508_00183.IsFeasiblePair`, `Papers.arxiv_2508_00183.IsPmOneFeasiblePair`
- `Papers.arxiv_2508_00183.BlockProtocol`,
  `Papers.arxiv_2508_00183.BlockProtocol.encodingMatrix`,
  `Papers.arxiv_2508_00183.BlockProtocol.toPmOneProtocol`
- `Papers.arxiv_2508_00183.l2SqNorm`, `Papers.arxiv_2508_00183.ApproxProtocol`,
  `Papers.arxiv_2508_00183.PmOneApproxProtocol`,
  `Papers.arxiv_2508_00183.IsApproxFeasiblePair`,
  `Papers.arxiv_2508_00183.IsPmOneApproxFeasiblePair`

## Source correspondence

- `v2/formulation.tex`:
  - Lines 10–27: `quantizedLinearFun`,
    `quantizedFunctionClass`, `targetMatrix`, `Protocol`, `PmOneProtocol`,
    `protocolEquivFinMatrix`, `IsFeasiblePair`, `IsPmOneFeasiblePair`.
- `v2/lower_bound.tex`:
  - Lines 68–74: `BlockProtocol`, `BlockProtocol.encodingMatrix`, `BlockProtocol.toPmOneProtocol`.
- `v2/approx.tex`:
  - Lines 2–9: `l2SqNorm`, `ApproxProtocol`, `PmOneApproxProtocol`, `IsApproxFeasiblePair`,
    `IsPmOneApproxFeasiblePair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00183

open Filter Finset Function Matrix Set
open scoped Kronecker Matrix Topology

/-! ### 1. Quantized linear functions, column subspaces, and exact protocols -/

/-- The linear functional $f_{\mathbf{w}}(\mathbf{x}) = \mathbf{w}^{\mathrm{T}}\mathbf{x}$ on
$\mathbb{R}^k$ associated to a weight vector $\mathbf{w} \in \mathbb{R}^k$. -/
def quantizedLinearFun {k : ℕ} (w x : Fin k → ℝ) : ℝ :=
  dotProduct w x

theorem quantizedLinearFun_def {k : ℕ} (w x : Fin k → ℝ) :
    quantizedLinearFun w x = dotProduct w x := by rfl

@[simp, grind =]
theorem quantizedLinearFun_apply {k : ℕ} (w x : Fin k → ℝ) :
    quantizedLinearFun w x = ∑ i : Fin k, w i * x i := by rfl

/-- The quantized linear function class
$\mathcal{F}_{\mathcal{A}} = \{f_{\mathbf{w}} \mid \mathbf{w} \in \mathcal{A}^k\}$ for a finite
coefficient set $\mathcal{A} \subset \mathbb{R}$. -/
def quantizedFunctionClass (A : Finset ℝ) (k : ℕ) : Set ((Fin k → ℝ) → ℝ) :=
  { f | ∃ w : Fin k → A, f = quantizedLinearFun (fun i ↦ (w i : ℝ)) }

theorem quantizedFunctionClass_def (A : Finset ℝ) (k : ℕ) :
    quantizedFunctionClass A k =
      { f | ∃ w : Fin k → A, f = quantizedLinearFun (fun i ↦ (w i : ℝ)) } := by rfl

@[simp, grind =]
theorem mem_quantizedFunctionClass_iff (A : Finset ℝ) (k : ℕ) (f : (Fin k → ℝ) → ℝ) :
    f ∈ quantizedFunctionClass A k ↔
      ∃ w : Fin k → A, f = quantizedLinearFun (fun i ↦ (w i : ℝ)) := Iff.rfl

/-- The target coefficient matrix $\mathbf{W} \in \mathbb{R}^{k \times s}$ with
$s = \lvert\mathcal{A}\rvert^k$, whose columns are the vectors $\mathbf{w} \in \mathcal{A}^k$. -/
def targetMatrix (A : Finset ℝ) (k : ℕ) : Matrix (Fin k) (Fin k → A) ℝ :=
  Matrix.of fun i w ↦ (w i : ℝ)

theorem targetMatrix_def (A : Finset ℝ) (k : ℕ) :
    targetMatrix A k = Matrix.of fun i w ↦ (w i : ℝ) := by rfl

@[simp, grind =]
theorem targetMatrix_apply (A : Finset ℝ) (k : ℕ) (i : Fin k) (w : Fin k → A) :
    targetMatrix A k i w = (w i : ℝ) := by rfl

/-- The number of columns of `targetMatrix A k` is $s = \lvert\mathcal{A}\rvert^k$. -/
theorem card_colIndex_targetMatrix (A : Finset ℝ) (k : ℕ) :
    Fintype.card (Fin k → A) = A.card ^ k := by
  simp

/-- The $j$-th column of an encoding matrix $\mathbf{D} \in \mathbb{R}^{k \times n}$ as a vector in
$\mathbb{R}^k$. -/
def matrixCol {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (j : Fin n) : Fin k → ℝ :=
  fun i ↦ D i j

theorem matrixCol_def {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (j : Fin n) :
    matrixCol D j = fun i ↦ D i j := by rfl

@[simp, grind =]
theorem matrixCol_apply {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (j : Fin n) (i : Fin k) :
    matrixCol D j i = D i j := by rfl

/-- The subspace of $\mathbb{R}^k$ spanned by the columns $\mathbf{D}|_{\mathcal{S}}$ indexed by
$\mathcal{S} \subseteq [n]$. -/
def colSubspace {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (S : Finset (Fin n)) :
    Submodule ℝ (Fin k → ℝ) :=
  Submodule.span ℝ (matrixCol D '' (S : Set (Fin n)))

theorem colSubspace_def {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (S : Finset (Fin n)) :
    colSubspace D S = Submodule.span ℝ (matrixCol D '' (S : Set (Fin n))) := by rfl

/-- Monotonicity of `colSubspace D S` in the column subset `S`. -/
theorem colSubspace_mono {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) {S T : Finset (Fin n)}
    (hST : S ⊆ T) : colSubspace D S ≤ colSubspace D T :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hST))

/-- The dimension of $\mathrm{span}(\mathbf{D}|_{\mathcal{S}})$ is at most
$\lvert\mathcal{S}\rvert$. -/
theorem finrank_colSubspace_le {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (S : Finset (Fin n)) :
    Module.finrank ℝ (colSubspace D S) ≤ S.card := by
  classical
  rw [colSubspace_def, ← Finset.coe_image]
  exact (@finrank_span_finset_le_card ℝ (Fin k → ℝ) _ _ _ _ (S.image (matrixCol D))).trans
    Finset.card_image_le

/-- If `a : Fin n → ℝ` is supported in `S`, then `D *ᵥ a` lies in `colSubspace D S`. -/
theorem mulVec_mem_colSubspace_of_support_subset {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ)
    {a : Fin n → ℝ} {S : Finset (Fin n)} (hS : ∀ j : Fin n, a j ≠ 0 → j ∈ S) :
    D *ᵥ a ∈ colSubspace D S := by
  have hEq : D *ᵥ a = ∑ j ∈ S, a j • matrixCol D j := by
    have huniv : D *ᵥ a = ∑ j : Fin n, a j • matrixCol D j := by
      ext i
      simp [mulVec, dotProduct, mul_comm]
    rw [huniv]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    have h0 : a j = 0 := by
      by_contra hne
      exact hj (hS j hne)
    rw [h0, zero_smul]
  rw [hEq]
  refine Submodule.sum_mem (colSubspace D S) fun j hj ↦ ?_
  exact Submodule.smul_mem _ (a j) (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- An $\mathcal{A}$-protocol with parameters $(k, n, \ell)$: consists of
an encoding matrix $\mathbf{D} \in \mathbb{R}^{k \times n}$ and a decoding matrix
$\mathbf{A} \in \mathbb{R}^{n \times s}$ ($s = \lvert\mathcal{A}\rvert^k$) such that
$\mathbf{W} = \mathbf{D}\mathbf{A}$ and $\lVert\mathbf{a}\rVert_0 \le \ell$ for every column
$\mathbf{a}$ of $\mathbf{A}$. -/
@[ext]
structure Protocol (A : Finset ℝ) (k n ℓ : ℕ) where
  /-- Encoding matrix $\mathbf{D} \in \mathbb{R}^{k \times n}$. -/
  encodingMatrix : Matrix (Fin k) (Fin n) ℝ
  /-- Decoding matrix $\mathbf{A} \in \mathbb{R}^{n \times s}$ with columns indexed by
  $\mathbf{w} \in \mathcal{A}^k$. -/
  decodingMatrix : Matrix (Fin n) (Fin k → A) ℝ
  /-- Exact matrix factorization $\mathbf{D}\mathbf{A} = \mathbf{W}$. -/
  mul_eq_targetMatrix : encodingMatrix * decodingMatrix = targetMatrix A k
  /-- Query sparsity bound $\lVert\mathbf{a}\rVert_0 \le \ell$ on every column of $\mathbf{A}$. -/
  col_hammingNorm_le : ∀ w : Fin k → A, hammingNorm (fun j ↦ decodingMatrix j w) ≤ ℓ

namespace Protocol

variable {A : Finset ℝ} {k n ℓ : ℕ}

/-- The decoding column $\mathbf{a} \in \mathbb{R}^n$ of `P.decodingMatrix` corresponding to
$\mathbf{w} \in \mathcal{A}^k$. -/
def decodeCol (P : Protocol A k n ℓ) (w : Fin k → A) : Fin n → ℝ :=
  fun j ↦ P.decodingMatrix j w

theorem decodeCol_def (P : Protocol A k n ℓ) (w : Fin k → A) :
    P.decodeCol w = fun j ↦ P.decodingMatrix j w := by rfl

@[simp, grind =]
theorem decodeCol_apply (P : Protocol A k n ℓ) (w : Fin k → A) (j : Fin n) :
    P.decodeCol w j = P.decodingMatrix j w := by rfl

/-- The linear encoding map $\mathbf{y} = \mathbf{D}^{\mathrm{T}}\mathbf{x} \in \mathbb{R}^n$ for
$\mathbf{x} \in \mathbb{R}^k$. -/
def encodeVec (P : Protocol A k n ℓ) (x : Fin k → ℝ) : Fin n → ℝ :=
  P.encodingMatrixᵀ *ᵥ x

theorem encodeVec_def (P : Protocol A k n ℓ) (x : Fin k → ℝ) :
    P.encodeVec x = P.encodingMatrixᵀ *ᵥ x := by rfl

/-- Every decoding column $\mathbf{a}$ has at most $\ell$ nonzero entries. -/
theorem hammingNorm_decodeCol_le (P : Protocol A k n ℓ) (w : Fin k → A) :
    hammingNorm (P.decodeCol w) ≤ ℓ :=
  P.col_hammingNorm_le w

/-- Columnwise factorization identity $\mathbf{D}\mathbf{a} = \mathbf{w}$. -/
@[simp]
theorem mulVec_decodeCol (P : Protocol A k n ℓ) (w : Fin k → A) :
    P.encodingMatrix *ᵥ P.decodeCol w = fun i ↦ (w i : ℝ) := by
  ext i
  have h := congrFun (congrFun P.mul_eq_targetMatrix i) w
  simpa [mulVec, dotProduct, Matrix.mul_apply, decodeCol] using h

/-- Linear recovery identity: for $\mathbf{y} = \mathbf{D}^{\mathrm{T}}\mathbf{x}$ and decoding
column $\mathbf{a}$, $f_{\mathbf{w}}(\mathbf{x}) = \mathbf{w}^{\mathrm{T}}\mathbf{x} =
\mathbf{a}^{\mathrm{T}}\mathbf{D}^{\mathrm{T}}\mathbf{x} = \mathbf{a}^{\mathrm{T}}\mathbf{y}$. -/
theorem dotProduct_decodeCol_encodeVec (P : Protocol A k n ℓ) (w : Fin k → A) (x : Fin k → ℝ) :
    dotProduct (P.decodeCol w) (P.encodeVec x) =
      quantizedLinearFun (fun i ↦ (w i : ℝ)) x := by
  rw [encodeVec, dotProduct_mulVec, vecMul_transpose, mulVec_decodeCol, quantizedLinearFun]

/-- Monotonicity of `Protocol` in the query budget `ℓ`. -/
def monoAccess (P : Protocol A k n ℓ) {ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') : Protocol A k n ℓ' where
  encodingMatrix := P.encodingMatrix
  decodingMatrix := P.decodingMatrix
  mul_eq_targetMatrix := P.mul_eq_targetMatrix
  col_hammingNorm_le w := (P.col_hammingNorm_le w).trans hℓ

/-- The support of `P.decodeCol w` as a `Finset (Fin n)`. -/
noncomputable def querySupport (P : Protocol A k n ℓ) (w : Fin k → A) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ P.decodeCol w j ≠ 0

theorem querySupport_def (P : Protocol A k n ℓ) (w : Fin k → A) :
    P.querySupport w = Finset.univ.filter fun j ↦ P.decodeCol w j ≠ 0 := by rfl

@[simp]
theorem card_querySupport_eq_hammingNorm (P : Protocol A k n ℓ) (w : Fin k → A) :
    (P.querySupport w).card = hammingNorm (P.decodeCol w) := by rfl

/-- The query support of any decoding column has cardinality at most the access parameter $\ell$. -/
theorem card_querySupport_le (P : Protocol A k n ℓ) (w : Fin k → A) :
    (P.querySupport w).card ≤ ℓ :=
  P.col_hammingNorm_le w

/-- Every weight vector $\mathbf{w} \in \mathcal{A}^k$ lies in the span of the columns of
$\mathbf{D}$ indexed by `P.querySupport w`. -/
theorem mem_colSubspace_querySupport (P : Protocol A k n ℓ) (w : Fin k → A) :
    (fun i ↦ (w i : ℝ)) ∈ colSubspace P.encodingMatrix (P.querySupport w) := by
  rw [← P.mulVec_decodeCol w]
  refine mulVec_mem_colSubspace_of_support_subset P.encodingMatrix fun j hj ↦ ?_
  rw [querySupport_def, Finset.mem_filter]
  exact ⟨Finset.mem_univ j, hj⟩

/-- When $\ell \le n$, every weight vector $\mathbf{w} \in \mathcal{A}^k$ lies in the span of
$\mathbf{D}|_{\mathcal{S}}$ for some subset $\mathcal{S} \in \binom{[n]}{\ell}$ of size exactly
$\ell$ (Footnote 2 of `v2/formulation.tex`). -/
theorem exists_mem_powersetCard_mem_colSubspace (P : Protocol A k n ℓ) (hℓ : ℓ ≤ n)
    (w : Fin k → A) :
    ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
      (fun i ↦ (w i : ℝ)) ∈ colSubspace P.encodingMatrix S := by
  obtain ⟨S, hSub, hCard⟩ := Finset.exists_superset_card_eq
    (s := P.querySupport w) (n := ℓ) (P.card_querySupport_le w) (by simpa using hℓ)
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hCard⟩, ?_⟩
  exact colSubspace_mono P.encodingMatrix hSub (P.mem_colSubspace_querySupport w)

end Protocol

/-- Equivalence between `Protocol A k n ℓ` and pairs of `Fin s`-indexed matrices
$(\mathbf{D} \in \mathbb{R}^{k \times n}, \mathbf{A} \in \mathbb{R}^{n \times s})$ with
$\mathbf{D}\mathbf{A} = \mathbf{W}$ under any column enumeration
`e : Fin s ≃ (Fin k → A)`. -/
def protocolEquivFinMatrix (A : Finset ℝ) (k n ℓ s : ℕ) (e : Fin s ≃ (Fin k → A)) :
    Protocol A k n ℓ ≃
      { p : Matrix (Fin k) (Fin n) ℝ × Matrix (Fin n) (Fin s) ℝ //
        p.1 * p.2 = (targetMatrix A k).submatrix id e ∧
          ∀ r : Fin s, hammingNorm (fun j ↦ p.2 j r) ≤ ℓ } where
  toFun P :=
    ⟨(P.encodingMatrix, P.decodingMatrix.submatrix id e), by
      refine ⟨?_, fun r ↦ P.col_hammingNorm_le (e r)⟩
      ext i r
      have h := congrFun (congrFun P.mul_eq_targetMatrix i) (e r)
      simpa [Matrix.mul_apply] using h⟩
  invFun p :=
    { encodingMatrix := p.1.1
      decodingMatrix := p.1.2.submatrix id e.symm
      mul_eq_targetMatrix := by
        ext i w
        have h := congrFun (congrFun p.2.1 i) (e.symm w)
        simpa [Matrix.mul_apply] using h
      col_hammingNorm_le := fun w ↦ p.2.2 (e.symm w) }
  left_inv P := by
    ext i j
    · rfl
    · simp
  right_inv p := by
    ext i j
    · rfl
    · simp

/-! ### 2. The canonical sign alphabet $\mathcal{A} = \{\pm 1\}$ and feasible pairs -/

/-- The canonical binary sign alphabet $\mathcal{A} = \{1, -1\} \subset \mathbb{R}$. -/
noncomputable def pmOneAlphabet : Finset ℝ := {1, -1}

theorem pmOneAlphabet_def : pmOneAlphabet = ({1, -1} : Finset ℝ) := by rfl

@[simp, grind =]
theorem mem_pmOneAlphabet_iff (x : ℝ) : x ∈ pmOneAlphabet ↔ x = 1 ∨ x = -1 := by
  simp [pmOneAlphabet]

/-- `1` belongs to `pmOneAlphabet`. -/
theorem one_mem_pmOneAlphabet : (1 : ℝ) ∈ pmOneAlphabet := by
  simp [pmOneAlphabet]

/-- `-1` belongs to `pmOneAlphabet`. -/
theorem neg_one_mem_pmOneAlphabet : (-1 : ℝ) ∈ pmOneAlphabet := by
  simp [pmOneAlphabet]

@[simp]
theorem card_pmOneAlphabet : pmOneAlphabet.card = 2 := by
  rw [pmOneAlphabet, Finset.card_pair]
  norm_num

/-- Every element of `pmOneAlphabet` has square equal to `1`. -/
@[simp]
theorem sq_coe_pmOneAlphabet (a : pmOneAlphabet) : (a : ℝ) ^ 2 = 1 := by
  rcases mem_pmOneAlphabet_iff (a : ℝ) |>.mp a.2 with h | h <;> simp [h]

/-- Every element of `pmOneAlphabet` is nonzero. -/
theorem coe_pmOneAlphabet_ne_zero (a : pmOneAlphabet) : (a : ℝ) ≠ 0 := by
  rcases mem_pmOneAlphabet_iff (a : ℝ) |>.mp a.2 with h | h <;> linarith

/-- Two distinct elements of `pmOneAlphabet` are negatives of each other. -/
theorem coe_eq_neg_of_ne {a b : pmOneAlphabet} (h : a ≠ b) : (a : ℝ) = -(b : ℝ) := by
  have hne : (a : ℝ) ≠ (b : ℝ) := fun hc ↦ h (Subtype.ext hc)
  rcases mem_pmOneAlphabet_iff (a : ℝ) |>.mp a.2 with ha | ha <;>
    rcases mem_pmOneAlphabet_iff (b : ℝ) |>.mp b.2 with hb | hb
  · exact False.elim (hne (ha.trans hb.symm))
  · linarith
  · linarith
  · exact False.elim (hne (ha.trans hb.symm))

/-- Coercion of a sign vector $\mathbf{w} \in \{\pm 1\}^k$ to $\mathbb{R}^k$. -/
def coeSignVec {k : ℕ} (w : Fin k → pmOneAlphabet) : Fin k → ℝ :=
  fun i ↦ (w i : ℝ)

theorem coeSignVec_def {k : ℕ} (w : Fin k → pmOneAlphabet) :
    coeSignVec w = fun i ↦ (w i : ℝ) := by rfl

@[simp, grind =]
theorem coeSignVec_apply {k : ℕ} (w : Fin k → pmOneAlphabet) (i : Fin k) :
    coeSignVec w i = (w i : ℝ) := by rfl

/-- Coercion from $\{\pm 1\}^k$ to $\mathbb{R}^k$ is injective. -/
theorem coeSignVec_injective (k : ℕ) : Function.Injective (coeSignVec (k := k)) := by
  intro u v huv
  ext i
  exact congrFun huv i

/-- There are exactly $2^k$ sign vectors in $\{\pm 1\}^k$. -/
theorem card_signVec (k : ℕ) : Fintype.card (Fin k → pmOneAlphabet) = 2 ^ k := by
  simp

/-- The all-ones sign vector $(1, 1, \dots, 1) \in \{\pm 1\}^k$. -/
def allOnesSignVec (k : ℕ) : Fin k → pmOneAlphabet :=
  fun _ ↦ ⟨1, one_mem_pmOneAlphabet⟩

@[simp, grind =]
theorem coe_allOnesSignVec_apply (k : ℕ) (i : Fin k) :
    (allOnesSignVec k i : ℝ) = 1 := by rfl

/-- Coordinatewise coercion of `allOnesSignVec k` equals `1`. -/
theorem coeSignVec_allOnesSignVec (k : ℕ) (i : Fin k) :
    coeSignVec (allOnesSignVec k) i = 1 := by rfl

/-- The sign vector equal to $1$ everywhere except coordinate $i$, where it equals $-1$. -/
def singleFlipSignVec {k : ℕ} (i : Fin k) : Fin k → pmOneAlphabet :=
  fun j ↦ if j = i then ⟨-1, neg_one_mem_pmOneAlphabet⟩ else ⟨1, one_mem_pmOneAlphabet⟩

@[simp, grind =]
theorem coe_singleFlipSignVec_apply {k : ℕ} (i j : Fin k) :
    (singleFlipSignVec i j : ℝ) = if j = i then -1 else 1 := by
  by_cases h : j = i <;> simp [singleFlipSignVec, h]

/-- Coordinatewise negation $-\mathbf{w} \in \{\pm 1\}^k$ of a sign vector. -/
def negSignVec {k : ℕ} (w : Fin k → pmOneAlphabet) : Fin k → pmOneAlphabet :=
  fun i ↦ ⟨-(w i : ℝ), by
    rcases mem_pmOneAlphabet_iff (w i : ℝ) |>.mp (w i).2 with h | h <;>
      simp [mem_pmOneAlphabet_iff, h]⟩

@[simp, grind =]
theorem coeSignVec_negSignVec {k : ℕ} (w : Fin k → pmOneAlphabet) :
    coeSignVec (negSignVec w) = -coeSignVec w := by rfl

@[simp, grind =]
theorem coe_negSignVec_apply {k : ℕ} (w : Fin k → pmOneAlphabet) (i : Fin k) :
    (negSignVec w i : ℝ) = -(w i : ℝ) := by rfl

@[simp]
theorem negSignVec_negSignVec {k : ℕ} (w : Fin k → pmOneAlphabet) :
    negSignVec (negSignVec w) = w :=
  funext fun i ↦ Subtype.ext (neg_neg (w i : ℝ))

/-- For $k \ge 1$, coordinatewise negation has no fixed points on $\{\pm 1\}^k$. -/
theorem negSignVec_ne_self {k : ℕ} (hk : 1 ≤ k) (w : Fin k → pmOneAlphabet) :
    negSignVec w ≠ w := by
  intro h
  have h0 : (-(w ⟨0, hk⟩ : ℝ)) = (w ⟨0, hk⟩ : ℝ) := by
    simpa [negSignVec] using congrArg (fun v : Fin k → pmOneAlphabet ↦ (v ⟨0, hk⟩ : ℝ)) h
  exact coe_pmOneAlphabet_ne_zero (w ⟨0, hk⟩) (by linarith)

/-- Hamming distance on `Fin k → pmOneAlphabet` agrees with Hamming distance on `Fin k → ℝ`. -/
@[simp]
theorem hammingDist_coeSignVec {k : ℕ} (u v : Fin k → pmOneAlphabet) :
    hammingDist (coeSignVec u) (coeSignVec v) = hammingDist u v := by
  simp only [hammingDist, coeSignVec_apply, ne_eq, Subtype.coe_inj]

/-- For any two sign vectors $\mathbf{u}, \mathbf{v} \in \{\pm 1\}^k$,
$d_{\mathrm{H}}(\mathbf{u}, \mathbf{v}) + d_{\mathrm{H}}(\mathbf{u}, -\mathbf{v}) = k$. -/
theorem hammingDist_add_hammingDist_negSignVec {k : ℕ} (u v : Fin k → pmOneAlphabet) :
    hammingDist u v + hammingDist u (negSignVec v) = k := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k ↦ u i ≠ v i)
  have hneg : (Finset.univ.filter fun i : Fin k ↦ ¬(u i ≠ v i)) =
      Finset.univ.filter fun i : Fin k ↦ u i ≠ negSignVec v i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    constructor
    · intro hEq
      rw [hEq]
      intro hnegEq
      have h0 : (v i : ℝ) = -(v i : ℝ) := by
        simpa [negSignVec] using congrArg (fun a : pmOneAlphabet ↦ (a : ℝ)) hnegEq
      exact coe_pmOneAlphabet_ne_zero (v i) (by linarith)
    · intro hne
      by_contra hne_uv
      have hnegEq : (u i : ℝ) = -(v i : ℝ) := coe_eq_neg_of_ne hne_uv
      exact hne (Subtype.ext hnegEq)
  rw [hammingDist, hammingDist, ← hneg, hpart, Finset.card_univ, Fintype.card_fin]

/-- A $\{\pm 1\}$-protocol with parameters $(k, n, \ell)$. -/
abbrev PmOneProtocol (k n ℓ : ℕ) := Protocol pmOneAlphabet k n ℓ

/-- A pair $(\nu, \lambda) \in \mathbb{R}^2$ is $\mathcal{A}$-feasible if
there exists an infinite family of $\mathcal{A}$-protocols with parameters
$\{(k_i, n_i, \ell_i)\}_{i \ge 0}$ with $k_i$ strictly increasing such that
$\lim_{i \to \infty} (n_i / k_i, \ell_i / k_i) = (\nu, \lambda)$. -/
def IsFeasiblePair (A : Finset ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ (k n ℓ : ℕ → ℕ), StrictMono k ∧
    (∀ i, Nonempty (Protocol A (k i) (n i) (ℓ i))) ∧
    Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (ℓ i : ℝ) / (k i : ℝ))) atTop (nhds p)

theorem isFeasiblePair_def (A : Finset ℝ) (p : ℝ × ℝ) :
    IsFeasiblePair A p ↔
      ∃ (k n ℓ : ℕ → ℕ), StrictMono k ∧
        (∀ i, Nonempty (Protocol A (k i) (n i) (ℓ i))) ∧
        Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (ℓ i : ℝ) / (k i : ℝ))) atTop (nhds p) :=
  Iff.rfl

/-- A pair $(\nu, \lambda) \in \mathbb{R}^2$ is $\{\pm 1\}$-feasible. -/
def IsPmOneFeasiblePair (p : ℝ × ℝ) : Prop :=
  IsFeasiblePair pmOneAlphabet p

theorem isPmOneFeasiblePair_def (p : ℝ × ℝ) :
    IsPmOneFeasiblePair p ↔ IsFeasiblePair pmOneAlphabet p := Iff.rfl

/-! ### 3. Block $\{\pm 1\}$-protocols -/

/-- An $m$-block $\{\pm 1\}$-protocol with block parameters $(k_0, n_0, \ell_0)$
(`v2/lower_bound.tex` lines 68–74), encoding matrix $\mathbf{D} = \mathbf{I}_m \otimes \mathbf{M}$,
and per-block query budget $\ell_0$. -/
@[ext]
structure BlockProtocol (k₀ n₀ ℓ₀ m : ℕ) where
  /-- Single-block encoding matrix $\mathbf{M} \in \mathbb{R}^{k_0 \times n_0}$. -/
  blockMatrix : Matrix (Fin k₀) (Fin n₀) ℝ
  /-- Full $m$-block decoding matrix $\mathbf{A} \in \mathbb{R}^{(m n_0) \times 2^{m k_0}}$. -/
  decodingMatrix : Matrix (Fin (m * n₀)) (Fin (m * k₀) → pmOneAlphabet) ℝ
  /-- Exact matrix factorization $(\mathbf{I}_m \otimes \mathbf{M})\mathbf{A} = \mathbf{W}$. -/
  mul_eq_targetMatrix :
    (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ blockMatrix).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm) * decodingMatrix =
      targetMatrix pmOneAlphabet (m * k₀)
  /-- Per-block query sparsity bound $\lVert\mathbf{a}_b\rVert_0 \le \ell_0$ for each block
  $b \in [m]$. -/
  block_hammingNorm_le :
    ∀ (w : Fin (m * k₀) → pmOneAlphabet) (b : Fin m),
      hammingNorm (fun j₀ : Fin n₀ ↦ decodingMatrix (finProdFinEquiv (b, j₀)) w) ≤ ℓ₀

namespace BlockProtocol

variable {k₀ n₀ ℓ₀ m : ℕ}

/-- The block-diagonal encoding matrix $\mathbf{D} = \mathbf{I}_m \otimes \mathbf{M}$ of a
`BlockProtocol`. -/
def encodingMatrix (P : BlockProtocol k₀ n₀ ℓ₀ m) :
    Matrix (Fin (m * k₀)) (Fin (m * n₀)) ℝ :=
  ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ P.blockMatrix).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

theorem encodingMatrix_def (P : BlockProtocol k₀ n₀ ℓ₀ m) :
    P.encodingMatrix =
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ P.blockMatrix).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

@[simp, grind =]
theorem encodingMatrix_apply (P : BlockProtocol k₀ n₀ ℓ₀ m)
    (i : Fin (m * k₀)) (j : Fin (m * n₀)) :
    P.encodingMatrix i j =
      if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
        P.blockMatrix (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      else 0 := by
  simp [encodingMatrix, kroneckerMap_apply, Matrix.one_apply]

/-- Every `BlockProtocol k₀ n₀ ℓ₀ m` induces a `PmOneProtocol (m * k₀) (m * n₀) (m * ℓ₀)`. -/
def toPmOneProtocol (P : BlockProtocol k₀ n₀ ℓ₀ m) :
    PmOneProtocol (m * k₀) (m * n₀) (m * ℓ₀) where
  encodingMatrix := P.encodingMatrix
  decodingMatrix := P.decodingMatrix
  mul_eq_targetMatrix := P.mul_eq_targetMatrix
  col_hammingNorm_le w := by
    have hEq : hammingNorm (fun j : Fin (m * n₀) ↦ P.decodingMatrix j w) =
        ∑ b : Fin m,
          hammingNorm (fun j₀ : Fin n₀ ↦ P.decodingMatrix (finProdFinEquiv (b, j₀)) w) := by
      rw [← Equiv.hammingNorm_comp finProdFinEquiv]
      simp only [hammingNorm, Finset.card_filter, Function.comp_apply]
      rw [Fintype.sum_prod_type]
    rw [hEq]
    calc ∑ b : Fin m, hammingNorm (fun j₀ : Fin n₀ ↦ P.decodingMatrix (finProdFinEquiv (b, j₀)) w)
        ≤ ∑ _b : Fin m, ℓ₀ := Finset.sum_le_sum fun b _ ↦ P.block_hammingNorm_le w b
      _ = m * ℓ₀ := by simp

@[simp]
theorem toPmOneProtocol_encodingMatrix (P : BlockProtocol k₀ n₀ ℓ₀ m) :
    P.toPmOneProtocol.encodingMatrix = P.encodingMatrix := by rfl

@[simp]
theorem toPmOneProtocol_decodingMatrix (P : BlockProtocol k₀ n₀ ℓ₀ m) :
    P.toPmOneProtocol.decodingMatrix = P.decodingMatrix := by rfl

end BlockProtocol

/-! ### 4. Squared $\ell_2$-norm, Cauchy–Schwarz, and $\varepsilon$-approximation protocols -/

/-- The squared Euclidean $\ell_2$-norm $\lVert\mathbf{v}\rVert_2^2 = \sum_{i=1}^k v_i^2$ of a
vector $\mathbf{v} \in \mathbb{R}^k$. -/
def l2SqNorm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (v i) ^ 2

theorem l2SqNorm_def {k : ℕ} (v : Fin k → ℝ) : l2SqNorm v = ∑ i : Fin k, (v i) ^ 2 := by rfl

@[simp, grind =]
theorem l2SqNorm_apply {k : ℕ} (v : Fin k → ℝ) : l2SqNorm v = ∑ i : Fin k, (v i) ^ 2 := by rfl

/-- The squared Euclidean norm $\lVert\mathbf{v}\rVert_2^2$ is nonnegative. -/
theorem l2SqNorm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ l2SqNorm v :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)

/-- The squared Euclidean norm of the zero vector vanishes. -/
theorem l2SqNorm_zero (k : ℕ) : l2SqNorm (0 : Fin k → ℝ) = 0 := by simp [l2SqNorm]

/-- Every sign vector $\mathbf{w} \in \{\pm 1\}^k$ has squared Euclidean norm equal to $k$. -/
theorem l2SqNorm_coeSignVec {k : ℕ} (w : Fin k → pmOneAlphabet) :
    l2SqNorm (coeSignVec w) = (k : ℝ) := by simp [l2SqNorm]

/-- Cauchy–Schwarz inequality on $\mathbb{R}^k$:
$(\mathbf{u}^{\mathrm{T}}\mathbf{v})^2 \le
\lVert\mathbf{u}\rVert_2^2 \lVert\mathbf{v}\rVert_2^2$. -/
theorem sq_dotProduct_le_l2SqNorm_mul_l2SqNorm {k : ℕ} (u v : Fin k → ℝ) :
    (dotProduct u v) ^ 2 ≤ l2SqNorm u * l2SqNorm v := by
  simpa [dotProduct, l2SqNorm] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) u v

/-- An $\varepsilon$-approximation protocol over coefficient alphabet $\mathcal{A}$ with parameters
$(k, n, \ell)$ (`v2/approx.tex` lines 5–9). -/
@[ext]
structure ApproxProtocol (A : Finset ℝ) (ε : ℝ) (k n ℓ : ℕ) where
  /-- Encoding matrix $\mathbf{D} \in \mathbb{R}^{k \times n}$. -/
  encodingMatrix : Matrix (Fin k) (Fin n) ℝ
  /-- Recovery matrix $\mathbf{A} \in \mathbb{R}^{n \times s}$ ($s = \lvert\mathcal{A}\rvert^k$). -/
  decodingMatrix : Matrix (Fin n) (Fin k → A) ℝ
  /-- Columnwise squared $\ell_2$-error bound
  $\lVert\mathbf{w} - \mathbf{D}\mathbf{a}\rVert_2^2 \le \varepsilon k$. -/
  col_l2SqNorm_sub_le : ∀ w : Fin k → A,
    l2SqNorm (fun i ↦ targetMatrix A k i w - (encodingMatrix * decodingMatrix) i w) ≤ ε * (k : ℝ)
  /-- Query sparsity bound $\lVert\mathbf{a}\rVert_0 \le \ell$ on every column of $\mathbf{A}$. -/
  col_hammingNorm_le : ∀ w : Fin k → A, hammingNorm (fun j ↦ decodingMatrix j w) ≤ ℓ

/-- An $\varepsilon$-approximation protocol over $\mathcal{A} = \{\pm 1\}$. -/
abbrev PmOneApproxProtocol (ε : ℝ) (k n ℓ : ℕ) := ApproxProtocol pmOneAlphabet ε k n ℓ

namespace ApproxProtocol

variable {A : Finset ℝ} {ε : ℝ} {k n ℓ : ℕ}

/-- The decoding column $\mathbf{a} \in \mathbb{R}^n$ of `P.decodingMatrix` for $\mathbf{w}$. -/
def decodeCol (P : ApproxProtocol A ε k n ℓ) (w : Fin k → A) : Fin n → ℝ :=
  fun j ↦ P.decodingMatrix j w

theorem decodeCol_def (P : ApproxProtocol A ε k n ℓ) (w : Fin k → A) :
    P.decodeCol w = fun j ↦ P.decodingMatrix j w := by rfl

@[simp, grind =]
theorem decodeCol_apply (P : ApproxProtocol A ε k n ℓ) (w : Fin k → A) (j : Fin n) :
    P.decodeCol w j = P.decodingMatrix j w := by rfl

/-- The linear encoding map $\mathbf{y} = \mathbf{D}^{\mathrm{T}}\mathbf{x} \in \mathbb{R}^n$. -/
def encodeVec (P : ApproxProtocol A ε k n ℓ) (x : Fin k → ℝ) : Fin n → ℝ :=
  P.encodingMatrixᵀ *ᵥ x

theorem encodeVec_def (P : ApproxProtocol A ε k n ℓ) (x : Fin k → ℝ) :
    P.encodeVec x = P.encodingMatrixᵀ *ᵥ x := by rfl

/-- Every decoding column $\mathbf{a}$ has at most $\ell$ nonzero entries. -/
theorem hammingNorm_decodeCol_le (P : ApproxProtocol A ε k n ℓ) (w : Fin k → A) :
    hammingNorm (P.decodeCol w) ≤ ℓ := P.col_hammingNorm_le w

/-- Vector form of the columnwise squared $\ell_2$-error bound
$\lVert\mathbf{w} - \mathbf{D}\mathbf{a}\rVert_2^2 \le \varepsilon k$. -/
theorem l2SqNorm_sub_mulVec_decodeCol_le (P : ApproxProtocol A ε k n ℓ) (w : Fin k → A) :
    l2SqNorm (fun i ↦ (w i : ℝ) - (P.encodingMatrix *ᵥ P.decodeCol w) i) ≤ ε * (k : ℝ) := by
  simpa [mulVec, dotProduct, Matrix.mul_apply, decodeCol, targetMatrix_apply] using
    P.col_l2SqNorm_sub_le w

/-- Cauchy–Schwarz recovery bound (`v2/approx.tex` line 7, first inequality):
$\lvert\mathbf{w}^{\mathrm{T}}\mathbf{x} - \mathbf{a}^{\mathrm{T}}\mathbf{y}\rvert^2 \le
\lVert\mathbf{w} - \mathbf{D}\mathbf{a}\rVert_2^2 \lVert\mathbf{x}\rVert_2^2$. -/
theorem sq_sub_dotProduct_decodeCol_encodeVec_le_mul_l2SqNorm
    (P : ApproxProtocol A ε k n ℓ) (w : Fin k → A) (x : Fin k → ℝ) :
    (quantizedLinearFun (fun i ↦ (w i : ℝ)) x -
        dotProduct (P.decodeCol w) (P.encodeVec x)) ^ 2 ≤
      l2SqNorm (fun i ↦ (w i : ℝ) - (P.encodingMatrix *ᵥ P.decodeCol w) i) * l2SqNorm x := by
  have hdiff : quantizedLinearFun (fun i ↦ (w i : ℝ)) x -
      dotProduct (P.decodeCol w) (P.encodeVec x) =
      dotProduct (fun i ↦ (w i : ℝ) - (P.encodingMatrix *ᵥ P.decodeCol w) i) x := by
    rw [encodeVec, dotProduct_mulVec, vecMul_transpose, quantizedLinearFun_def, ← sub_dotProduct]
    rfl
  rw [hdiff]
  exact sq_dotProduct_le_l2SqNorm_mul_l2SqNorm _ x

/-- Linear approximate recovery bound (`v2/approx.tex` lines 3 and 7):
$\lvert\mathbf{w}^{\mathrm{T}}\mathbf{x} - \mathbf{a}^{\mathrm{T}}\mathbf{y}\rvert^2 \le
\varepsilon k \lVert\mathbf{x}\rVert_2^2$. -/
theorem sq_sub_dotProduct_decodeCol_encodeVec_le
    (P : ApproxProtocol A ε k n ℓ) (w : Fin k → A) (x : Fin k → ℝ) :
    (quantizedLinearFun (fun i ↦ (w i : ℝ)) x -
        dotProduct (P.decodeCol w) (P.encodeVec x)) ^ 2 ≤
      ε * (k : ℝ) * l2SqNorm x :=
  (P.sq_sub_dotProduct_decodeCol_encodeVec_le_mul_l2SqNorm w x).trans
    (mul_le_mul_of_nonneg_right (P.l2SqNorm_sub_mulVec_decodeCol_le w) (l2SqNorm_nonneg x))

/-- Normalized linear approximate recovery bound (`v2/approx.tex` lines 4 and 7) for unit vectors
$\lVert\mathbf{x}\rVert_2^2 = 1$. -/
theorem sq_sub_dotProduct_decodeCol_encodeVec_le_of_l2SqNorm_eq_one
    (P : ApproxProtocol A ε k n ℓ) (w : Fin k → A) {x : Fin k → ℝ} (hx : l2SqNorm x = 1) :
    (quantizedLinearFun (fun i ↦ (w i : ℝ)) x -
        dotProduct (P.decodeCol w) (P.encodeVec x)) ^ 2 ≤ ε * (k : ℝ) := by
  have h := P.sq_sub_dotProduct_decodeCol_encodeVec_le w x
  rwa [hx, mul_one] at h

/-- Monotonicity of `ApproxProtocol` in the error tolerance $\varepsilon$. -/
def monoEps (P : ApproxProtocol A ε k n ℓ) {ε' : ℝ} (hε : ε ≤ ε') :
    ApproxProtocol A ε' k n ℓ where
  encodingMatrix := P.encodingMatrix
  decodingMatrix := P.decodingMatrix
  col_l2SqNorm_sub_le w :=
    (P.col_l2SqNorm_sub_le w).trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg k))
  col_hammingNorm_le := P.col_hammingNorm_le

/-- Monotonicity of `ApproxProtocol` in the query budget $\ell$. -/
def monoAccess (P : ApproxProtocol A ε k n ℓ) {ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    ApproxProtocol A ε k n ℓ' where
  encodingMatrix := P.encodingMatrix
  decodingMatrix := P.decodingMatrix
  col_l2SqNorm_sub_le := P.col_l2SqNorm_sub_le
  col_hammingNorm_le w := (P.col_hammingNorm_le w).trans hℓ

end ApproxProtocol

/-- Every exact $\mathcal{A}$-protocol is an $\varepsilon$-approximation protocol for any
$\varepsilon \ge 0$. -/
def Protocol.toApproxProtocol {A : Finset ℝ} {k n ℓ : ℕ} (P : Protocol A k n ℓ) {ε : ℝ}
    (hε : 0 ≤ ε) : ApproxProtocol A ε k n ℓ where
  encodingMatrix := P.encodingMatrix
  decodingMatrix := P.decodingMatrix
  col_l2SqNorm_sub_le w := by
    rw [P.mul_eq_targetMatrix]
    simpa [l2SqNorm] using mul_nonneg hε (Nat.cast_nonneg k)
  col_hammingNorm_le := P.col_hammingNorm_le

/-- A pair $(\nu, \lambda) \in \mathbb{R}^2$ is $\varepsilon$-approximately $\mathcal{A}$-feasible
(`v2/approx.tex` line 9). -/
def IsApproxFeasiblePair (A : Finset ℝ) (ε : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ (k n ℓ : ℕ → ℕ), StrictMono k ∧
    (∀ i, Nonempty (ApproxProtocol A ε (k i) (n i) (ℓ i))) ∧
    Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (ℓ i : ℝ) / (k i : ℝ))) atTop (nhds p)

theorem isApproxFeasiblePair_def (A : Finset ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    IsApproxFeasiblePair A ε p ↔
      ∃ (k n ℓ : ℕ → ℕ), StrictMono k ∧
        (∀ i, Nonempty (ApproxProtocol A ε (k i) (n i) (ℓ i))) ∧
        Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (ℓ i : ℝ) / (k i : ℝ))) atTop (nhds p) :=
  Iff.rfl

/-- A pair $(\nu, \lambda) \in \mathbb{R}^2$ is $\varepsilon$-approximately $\{\pm 1\}$-feasible. -/
def IsPmOneApproxFeasiblePair (ε : ℝ) (p : ℝ × ℝ) : Prop :=
  IsApproxFeasiblePair pmOneAlphabet ε p

theorem isPmOneApproxFeasiblePair_def (ε : ℝ) (p : ℝ × ℝ) :
    IsPmOneApproxFeasiblePair ε p ↔ IsApproxFeasiblePair pmOneAlphabet ε p := Iff.rfl

/-- Monotonicity of `IsApproxFeasiblePair` in the error tolerance $\varepsilon$. -/
theorem IsApproxFeasiblePair.monoEps {A : Finset ℝ} {ε ε' : ℝ} {p : ℝ × ℝ}
    (hp : IsApproxFeasiblePair A ε p) (hε : ε ≤ ε') : IsApproxFeasiblePair A ε' p := by
  rcases hp with ⟨k, n, ℓ, hk, hP, hlim⟩
  exact ⟨k, n, ℓ, hk, fun i ↦ ⟨(Classical.choice (hP i)).monoEps hε⟩, hlim⟩

/-- Monotonicity of `IsPmOneApproxFeasiblePair` in the error tolerance $\varepsilon$. -/
theorem IsPmOneApproxFeasiblePair.monoEps {ε ε' : ℝ} {p : ℝ × ℝ}
    (hp : IsPmOneApproxFeasiblePair ε p) (hε : ε ≤ ε') : IsPmOneApproxFeasiblePair ε' p :=
  IsApproxFeasiblePair.monoEps hp hε

/-- Every exactly $\mathcal{A}$-feasible pair is $\varepsilon$-approximately feasible for all
$\varepsilon \ge 0$. -/
theorem IsFeasiblePair.toIsApproxFeasiblePair {A : Finset ℝ} {p : ℝ × ℝ}
    (hp : IsFeasiblePair A p) {ε : ℝ} (hε : 0 ≤ ε) : IsApproxFeasiblePair A ε p := by
  rcases hp with ⟨k, n, ℓ, hk, hP, hlim⟩
  exact ⟨k, n, ℓ, hk, fun i ↦ ⟨(Classical.choice (hP i)).toApproxProtocol hε⟩, hlim⟩

end Papers.arxiv_2508_00183
