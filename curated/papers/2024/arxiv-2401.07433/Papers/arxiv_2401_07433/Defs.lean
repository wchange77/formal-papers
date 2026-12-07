module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Farsiabi, Hamid Ebrahimzad, Masoud
   Ardakani, Chuandong Li, "Fast Successive-Cancellation Decoding of 2 x 2 Kernel Non-Binary
   Polar Codes: Identification, Decoding and Simplification", arXiv:2401.07433 (v1),
   https://arxiv.org/abs/2401.07433. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# Core Definitions for Fast SC Decoding of 2 x 2 Kernel Non-Binary Polar Codes

This module defines the algebraic and decoding primitives for non-binary polar codes constructed
over a field $F$ using $2 \times 2$ lower-triangular Arıkan kernels $\mathbf{G}_2$:

* Recursive and `Matrix.kroneckerPower`-compatible definitions of the generator matrix
  $\mathbf{G}_2^{\otimes k}$, its facilitator matrix $\boldsymbol{\mathsf{F}}_2^{\bigotimes k}$,
  and the normalized matrix $\overline{\mathbf{G}}_2^{\bigotimes k}$.
* Binary-tree node indexing $(\nu, s)$, active and frozen index sets $\mathcal{A}_{(\nu,s)}$ and
  $\mathcal{A}^c_{(\nu,s)}$, and node encoding $\mathbf{c}^{(\nu,s)}$.
* LLR-domain symbol messages, configuration sets $\mathcal{S}_\phi$, multiplicative and additive
  LLR permutations, hard-decision operator $\mathcal{H}$, check-node (SPA and EMS) and
  variable-node updates, upward hard-symbol combination, and the LNBSC recursive tree decoder.
* The improved non-binary single-parity-check decoder (Algorithm 1) and latency model.

## Main declarations

* `Papers.arxiv_2401_07433.arikanKernel`, `Papers.arxiv_2401_07433.kronPowFin`,
  `Papers.arxiv_2401_07433.polarGen`, `Papers.arxiv_2401_07433.facilitatorBase`,
  `Papers.arxiv_2401_07433.facilitatorGen`, `Papers.arxiv_2401_07433.normPolarGen`.
* `Papers.arxiv_2401_07433.activeNodeSet`, `Papers.arxiv_2401_07433.frozenNodeSet`,
  `Papers.arxiv_2401_07433.nodeInputSlice`, `Papers.arxiv_2401_07433.nodeCodeword`,
  `Papers.arxiv_2401_07433.normNodeCodeword`.
* `Papers.arxiv_2401_07433.confSet`, `Papers.arxiv_2401_07433.permMul`,
  `Papers.arxiv_2401_07433.permAdd`, `Papers.arxiv_2401_07433.hardDecision`,
  `Papers.arxiv_2401_07433.cnUpdateSPA`, `Papers.arxiv_2401_07433.cnUpdateEMS`,
  `Papers.arxiv_2401_07433.vnUpdate`, `Papers.arxiv_2401_07433.upwardCombine`,
  `Papers.arxiv_2401_07433.lnbscDecode`, `Papers.arxiv_2401_07433.improvedNBSPCDecode`.

## Source correspondence

* `NBPC_fastSCDec.tex` (`arXiv:2401.07433v1`):
  - Section II.B: Eqs. (1)–(2).
  - Section III: Eqs. (3)–(16), Definition 1.
  - Section IV: Definitions 2–3, facilitator matrix (Eq. (17)), normalized generator matrix
    (Eq. (18)), Eq. (20), and Algorithm 1.

## Formalization notes

* Under the active LLR permutation convention
  `permMul γ l θ = l (γ⁻¹ * θ)` required by Eqs. (6), (8), (10), (11), (27), (35), (43), and (47),
  Example 1 swaps forward/backward indexing for $\boldsymbol{\Pi}^\times_\alpha$ (recording
  $\boldsymbol{\Pi}^\times_{\alpha^{-1}}$ instead).
-/

public section

namespace Papers.arxiv_2401_07433

open scoped Matrix Kronecker

section KroneckerAndPolar

variable {F : Type*}

/-- Big-endian half-split equivalence `Fin (2 ^ (k + 1)) ≃ Fin 2 × Fin (2 ^ k)` mapping
`i` to `(i / 2^k, i % 2^k)`. -/
def bitSplitEquiv (k : ℕ) : Fin (2 ^ (k + 1)) ≃ Fin 2 × Fin (2 ^ k) where
  toFun i :=
    (⟨i.1 / 2 ^ k, by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
      simpa [pow_succ', mul_comm] using i.isLt⟩,
     ⟨i.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩)
  invFun p :=
    ⟨p.1.1 * 2 ^ k + p.2.1, by
      have hp1 : p.1.1 < 2 := p.1.isLt
      have hp2 : p.2.1 < 2 ^ k := p.2.isLt
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      nlinarith⟩
  left_inv i := Fin.ext (Nat.div_add_mod' i.1 (2 ^ k))
  right_inv p := by
    have hk : 0 < 2 ^ k := Nat.two_pow_pos k
    ext
    · simp only
      rw [mul_comm p.1.1 (2 ^ k), Nat.mul_add_div hk, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · simp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]

/-- Definitional formula for `bitSplitEquiv` forward map. -/
@[simp]
theorem bitSplitEquiv_fst_val (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    (bitSplitEquiv k i).1.1 = i.1 / 2 ^ k := by
  unfold bitSplitEquiv
  rfl

@[simp]
theorem bitSplitEquiv_snd_val (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    (bitSplitEquiv k i).2.1 = i.1 % 2 ^ k := by
  unfold bitSplitEquiv
  rfl

@[simp]
theorem bitSplitEquiv_symm_val (k : ℕ) (p : Fin 2 × Fin (2 ^ k)) :
    ((bitSplitEquiv k).symm p).1 = p.1.1 * 2 ^ k + p.2.1 := by
  unfold bitSplitEquiv
  rfl

/-- Big-endian sum-split equivalence `Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) ⊕ Fin (2 ^ k)` mapping
indices `< 2^k` to `.inl` and `>= 2^k` to `.inr`. -/
def halfSumEquiv (k : ℕ) : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) ⊕ Fin (2 ^ k) :=
  (bitSplitEquiv k).trans
    { toFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      invFun := Sum.elim (fun j ↦ (0, j)) (fun j ↦ (1, j))
      left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Forward characterization of `halfSumEquiv`. -/
theorem halfSumEquiv_apply (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    halfSumEquiv k i =
      if (bitSplitEquiv k i).1 = 0 then Sum.inl (bitSplitEquiv k i).2
      else Sum.inr (bitSplitEquiv k i).2 := by
  unfold halfSumEquiv
  rfl

@[simp]
theorem halfSumEquiv_symm_inl (k : ℕ) (j : Fin (2 ^ k)) :
    ((halfSumEquiv k).symm (.inl j)).1 = j.1 := by
  unfold halfSumEquiv
  simp

@[simp]
theorem halfSumEquiv_symm_inr (k : ℕ) (j : Fin (2 ^ k)) :
    ((halfSumEquiv k).symm (.inr j)).1 = 2 ^ k + j.1 := by
  unfold halfSumEquiv
  simp

/-- The $2 \times 2$ non-binary Arıkan kernel
$\mathbf{G}_2 = \begin{bmatrix} \mu & 0 \\ \gamma & \delta \end{bmatrix}$ over $F$. -/
def arikanKernel [Zero F] (μ γ δ : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![μ, 0], ![γ, δ]]

/-- Definitional expansion of `arikanKernel`. -/
theorem arikanKernel_def [Zero F] (μ γ δ : F) :
    arikanKernel μ γ δ = Matrix.of ![![μ, 0], ![γ, δ]] := by
  unfold arikanKernel
  rfl

@[simp]
theorem arikanKernel_apply [Zero F] (μ γ δ : F) (i j : Fin 2) :
    arikanKernel μ γ δ i j = ![![μ, 0], ![γ, δ]] i j := by
  unfold arikanKernel
  rfl

/-- Explicit inverse of the $2 \times 2$ kernel `arikanKernel μ γ δ`:
$\begin{bmatrix} \mu^{-1} & 0 \\ -\gamma (\mu \delta)^{-1} & \delta^{-1} \end{bmatrix}$. -/
def arikanKernelInv [Field F] (μ γ δ : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![μ⁻¹, 0], ![-(γ / (μ * δ)), δ⁻¹]]

/-- Definitional expansion of `arikanKernelInv`. -/
theorem arikanKernelInv_def [Field F] (μ γ δ : F) :
    arikanKernelInv μ γ δ = Matrix.of ![![μ⁻¹, 0], ![-(γ / (μ * δ)), δ⁻¹]] := by
  unfold arikanKernelInv
  rfl

@[simp]
theorem arikanKernelInv_apply [Field F] (μ γ δ : F) (i j : Fin 2) :
    arikanKernelInv μ γ δ i j = ![![μ⁻¹, 0], ![-(γ / (μ * δ)), δ⁻¹]] i j := by
  unfold arikanKernelInv
  rfl

/-- Recursive $k$-th Kronecker power of a $2 \times 2$ matrix $A$ indexed by `Fin (2 ^ k)` in
big-endian order: `kronPowFin A 0 = 1`, and `kronPowFin A (k + 1)` reindexes
`A ⊗ₖ kronPowFin A k` via `bitSplitEquiv k`. -/
def kronPowFin [Zero F] [One F] [Mul F] (A : Matrix (Fin 2) (Fin 2) F) :
    (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F
  | 0 => 1
  | k + 1 => (A ⊗ₖ kronPowFin A k).submatrix (bitSplitEquiv k) (bitSplitEquiv k)

/-- Definitional base case `kronPowFin A 0 = 1`. -/
@[simp]
theorem kronPowFin_zero [Zero F] [One F] [Mul F] (A : Matrix (Fin 2) (Fin 2) F) :
    kronPowFin A 0 = 1 := by
  rfl

/-- Definitional step case `kronPowFin A (k + 1)`. -/
theorem kronPowFin_succ [Zero F] [One F] [Mul F] (A : Matrix (Fin 2) (Fin 2) F) (k : ℕ) :
    kronPowFin A (k + 1) =
      (A ⊗ₖ kronPowFin A k).submatrix (bitSplitEquiv k) (bitSplitEquiv k) := by
  rfl

/-- Entry formula for `kronPowFin A (k + 1)` in terms of `bitSplitEquiv k`. -/
@[simp]
theorem kronPowFin_succ_apply [Zero F] [One F] [Mul F] (A : Matrix (Fin 2) (Fin 2) F) (k : ℕ)
    (i j : Fin (2 ^ (k + 1))) :
    kronPowFin A (k + 1) i j =
      A (bitSplitEquiv k i).1 (bitSplitEquiv k j).1 *
        kronPowFin A k (bitSplitEquiv k i).2 (bitSplitEquiv k j).2 := by
  rw [kronPowFin_succ]
  rfl

/-- The $k$-th Kronecker power $\mathbf{G}_2^{\otimes k}$ of the $2 \times 2$ Arıkan kernel
with coefficients $(\mu, \gamma, \delta)$. -/
def polarGen [Zero F] [One F] [Mul F] (μ γ δ : F) (k : ℕ) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F :=
  kronPowFin (arikanKernel μ γ δ) k

/-- Definitional formula for `polarGen`. -/
theorem polarGen_def [Zero F] [One F] [Mul F] (μ γ δ : F) (k : ℕ) :
    polarGen μ γ δ k = kronPowFin (arikanKernel μ γ δ) k := by
  unfold polarGen
  rfl

@[simp]
theorem polarGen_zero [Zero F] [One F] [Mul F] (μ γ δ : F) :
    polarGen μ γ δ 0 = 1 := by
  unfold polarGen
  simp

theorem polarGen_succ [Zero F] [One F] [Mul F] (μ γ δ : F) (k : ℕ) :
    polarGen μ γ δ (k + 1) =
      (arikanKernel μ γ δ ⊗ₖ polarGen μ γ δ k).submatrix
        (bitSplitEquiv k) (bitSplitEquiv k) := by
  unfold polarGen
  exact kronPowFin_succ (arikanKernel μ γ δ) k

/-- The facilitator base matrix
$\boldsymbol{\mathsf{F}}_2 = \begin{bmatrix} 1 & 0 \\ \gamma/\mu & 1 \end{bmatrix}$. -/
def facilitatorBase [Field F] (μ γ : F) : Matrix (Fin 2) (Fin 2) F :=
  arikanKernel (1 : F) (γ / μ) (1 : F)

/-- Definitional formula for `facilitatorBase`. -/
theorem facilitatorBase_def [Field F] (μ γ : F) :
    facilitatorBase μ γ = arikanKernel (1 : F) (γ / μ) (1 : F) := by
  unfold facilitatorBase
  rfl

@[simp]
theorem facilitatorBase_apply [Field F] (μ γ : F) (i j : Fin 2) :
    facilitatorBase μ γ i j = arikanKernel (1 : F) (γ / μ) (1 : F) i j := by
  unfold facilitatorBase
  rfl

/-- The $k$-th Kronecker power $\boldsymbol{\mathsf{F}}_2^{\bigotimes k}$ of the facilitator
matrix. -/
def facilitatorGen [Field F] (μ γ : F) (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F :=
  kronPowFin (facilitatorBase μ γ) k

/-- Definitional formula for `facilitatorGen`. -/
theorem facilitatorGen_def [Field F] (μ γ : F) (k : ℕ) :
    facilitatorGen μ γ k = kronPowFin (facilitatorBase μ γ) k := by
  unfold facilitatorGen
  rfl

@[simp]
theorem facilitatorGen_zero [Field F] (μ γ : F) :
    facilitatorGen μ γ 0 = 1 := by
  unfold facilitatorGen
  simp

/-- Inverse generator matrix
$\mathbf{G}_2^{\bigotimes k^{-1}} = (\mathbf{G}_2^{-1})^{\otimes k}$. -/
def polarGenInv [Field F] (μ γ δ : F) (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F :=
  kronPowFin (arikanKernelInv μ γ δ) k

/-- Definitional formula for `polarGenInv`. -/
theorem polarGenInv_def [Field F] (μ γ δ : F) (k : ℕ) :
    polarGenInv μ γ δ k = kronPowFin (arikanKernelInv μ γ δ) k := by
  unfold polarGenInv
  rfl

/-- First column $\mathbf{g}_0^{(k)^{-1}}$ of $(\mathbf{G}_2^{\otimes k})^{-1}$. -/
def polarInvFirstCol [Field F] (μ γ δ : F) (k : ℕ) (i : Fin (2 ^ k)) : F :=
  polarGenInv μ γ δ k i 0

/-- Definitional formula for `polarInvFirstCol`. -/
theorem polarInvFirstCol_def [Field F] (μ γ δ : F) (k : ℕ) (i : Fin (2 ^ k)) :
    polarInvFirstCol μ γ δ k i = polarGenInv μ γ δ k i 0 := by
  unfold polarInvFirstCol
  rfl

/-- Last row $\mathbf{r}_{2^k - 1}^{(k)}$ of $\mathbf{G}_2^{\otimes k}$. -/
def polarLastRow [Zero F] [One F] [Mul F] (μ γ δ : F) (k : ℕ) (j : Fin (2 ^ k)) : F :=
  polarGen μ γ δ k ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ j

/-- Definitional formula for `polarLastRow`. -/
theorem polarLastRow_def [Zero F] [One F] [Mul F] (μ γ δ : F) (k : ℕ) (j : Fin (2 ^ k)) :
    polarLastRow μ γ δ k j =
      polarGen μ γ δ k ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ j := by
  unfold polarLastRow
  rfl

/-- Normalized generator matrix
$\overline{\mathbf{G}}_2^{\bigotimes k} = \mathbf{G}_2^{\bigotimes k}
\mathrm{diag}(\mathbf{g}_0^{(k)^{-1}})$. -/
def normPolarGen [Field F] (μ γ δ : F) (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F :=
  polarGen μ γ δ k * Matrix.diagonal (polarInvFirstCol μ γ δ k)

/-- Definitional formula for `normPolarGen`. -/
theorem normPolarGen_def [Field F] (μ γ δ : F) (k : ℕ) :
    normPolarGen μ γ δ k = polarGen μ γ δ k * Matrix.diagonal (polarInvFirstCol μ γ δ k) := by
  unfold normPolarGen
  rfl

@[simp]
theorem normPolarGen_apply [Field F] (μ γ δ : F) (k : ℕ) (i j : Fin (2 ^ k)) :
    normPolarGen μ γ δ k i j = polarGen μ γ δ k i j * polarInvFirstCol μ γ δ k j := by
  unfold normPolarGen
  simp [Matrix.mul_diagonal]

end KroneckerAndPolar

section TreeAndEncoding

variable {F : Type*}

/-- Information index subset $\mathcal{A}_{(\nu, s)} \subseteq \{0, \dots, 2^s - 1\}$ at tree
node $(\nu, s)$ (with $s \le n$ and $\nu < 2^{n - s}$), where index $i$ corresponds to leaf
$2^s \nu + i$. -/
def activeNodeSet {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) :
    Finset (Fin (2 ^ s)) :=
  Finset.univ.filter fun i : Fin (2 ^ s) ↦
    ∃ h : 2 ^ s * ν + i.1 < 2 ^ n, ⟨2 ^ s * ν + i.1, h⟩ ∈ infoSet

/-- Frozen index subset $\mathcal{A}^c_{(\nu, s)} \subseteq \{0, \dots, 2^s - 1\}$ at tree
node $(\nu, s)$. -/
def frozenNodeSet {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) (ν s : ℕ) :
    Finset (Fin (2 ^ s)) :=
  Finset.univ.filter fun i : Fin (2 ^ s) ↦
    ∃ h : 2 ^ s * ν + i.1 < 2 ^ n, ⟨2 ^ s * ν + i.1, h⟩ ∉ infoSet

/-- Membership in `activeNodeSet`. -/
@[simp]
theorem mem_activeNodeSet_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ}
    {i : Fin (2 ^ s)} :
    i ∈ activeNodeSet infoSet ν s ↔
      ∃ h : 2 ^ s * ν + i.1 < 2 ^ n, ⟨2 ^ s * ν + i.1, h⟩ ∈ infoSet := by
  simp [activeNodeSet]

/-- Membership in `frozenNodeSet`. -/
@[simp]
theorem mem_frozenNodeSet_iff {n : ℕ} {infoSet : Finset (Fin (2 ^ n))} {ν s : ℕ}
    {i : Fin (2 ^ s)} :
    i ∈ frozenNodeSet infoSet ν s ↔
      ∃ h : 2 ^ s * ν + i.1 < 2 ^ n, ⟨2 ^ s * ν + i.1, h⟩ ∉ infoSet := by
  simp [frozenNodeSet]

/-- For valid tree nodes ($s \le n$ and $\nu < 2^{n - s}$), `2 ^ s * ν + i.1 < 2 ^ n` holds
automatically for all `i : Fin (2 ^ s)`. -/
theorem node_leaf_lt {n ν s : ℕ} (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) (i : Fin (2 ^ s)) :
    2 ^ s * ν + i.1 < 2 ^ n := by
  have hpow : 2 ^ n = 2 ^ s * 2 ^ (n - s) := by
    rw [← pow_add, Nat.add_sub_cancel' hsn]
  rw [hpow]
  have h1 : ν + 1 ≤ 2 ^ (n - s) := hν
  have h2 : i.1 < 2 ^ s := i.isLt
  nlinarith

/-- Slice of the polar input vector $\mathbf{u}$ corresponding to node $(\nu, s)$:
`nodeInputSlice u ν s hsn hν i = u (2^s * ν + i)`. -/
def nodeInputSlice {n : ℕ} (u : Fin (2 ^ n) → F) (ν s : ℕ) (hsn : s ≤ n)
    (hν : ν < 2 ^ (n - s)) (i : Fin (2 ^ s)) : F :=
  u ⟨2 ^ s * ν + i.1, node_leaf_lt hsn hν i⟩

/-- Definitional formula for `nodeInputSlice`. -/
theorem nodeInputSlice_def {n : ℕ} (u : Fin (2 ^ n) → F) (ν s : ℕ) (hsn : s ≤ n)
    (hν : ν < 2 ^ (n - s)) :
    nodeInputSlice u ν s hsn hν =
      fun i ↦ u ⟨2 ^ s * ν + i.1, node_leaf_lt hsn hν i⟩ := by
  unfold nodeInputSlice
  rfl

@[simp]
theorem nodeInputSlice_apply {n : ℕ} (u : Fin (2 ^ n) → F) (ν s : ℕ) (hsn : s ≤ n)
    (hν : ν < 2 ^ (n - s)) (i : Fin (2 ^ s)) :
    nodeInputSlice u ν s hsn hν i = u ⟨2 ^ s * ν + i.1, node_leaf_lt hsn hν i⟩ := by
  unfold nodeInputSlice
  rfl

/-- Predicate expressing that `u : Fin (2 ^ n) → F` is a valid polar input with respect to
`infoSet` (zeros at all frozen positions `i ∉ infoSet`). -/
def IsPolarInput [Zero F] {n : ℕ} (infoSet : Finset (Fin (2 ^ n)))
    (u : Fin (2 ^ n) → F) : Prop :=
  ∀ i : Fin (2 ^ n), i ∉ infoSet → u i = 0

/-- Characterization of `IsPolarInput`. -/
@[simp]
theorem isPolarInput_iff [Zero F] {n : ℕ} {infoSet : Finset (Fin (2 ^ n))}
    {u : Fin (2 ^ n) → F} :
    IsPolarInput infoSet u ↔ ∀ i : Fin (2 ^ n), i ∉ infoSet → u i = 0 := by
  unfold IsPolarInput
  exact Iff.rfl

/-- Polar codeword $\mathbf{c}^T = \mathbf{u}^T \mathbf{G}_2^{\otimes n}$ for a full-length
input vector `u : Fin (2 ^ n) → F`. -/
def polarEncode [CommSemiring F] {n : ℕ} (μ γ δ : F) (u : Fin (2 ^ n) → F) :
    Fin (2 ^ n) → F :=
  u ᵥ* polarGen μ γ δ n

/-- Definitional formula for `polarEncode`. -/
theorem polarEncode_def [CommSemiring F] {n : ℕ} (μ γ δ : F) (u : Fin (2 ^ n) → F) :
    polarEncode μ γ δ u = u ᵥ* polarGen μ γ δ n := by
  unfold polarEncode
  rfl

/-- Output codeword $\mathbf{c}^{(\nu, s)}$ of tree node $(\nu, s)$ defined by
$\mathbf{c}^{(\nu,s)^T} = \mathbf{u}_{N_s\nu}^{N_s(\nu+1)-1^T} \mathbf{G}_2^{\bigotimes s}$. -/
def nodeCodeword [CommSemiring F] {n : ℕ} (μ γ δ : F) (u : Fin (2 ^ n) → F)
    (ν s : ℕ) (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) : Fin (2 ^ s) → F :=
  nodeInputSlice u ν s hsn hν ᵥ* polarGen μ γ δ s

/-- Definitional formula for `nodeCodeword`. -/
theorem nodeCodeword_def [CommSemiring F] {n : ℕ} (μ γ δ : F) (u : Fin (2 ^ n) → F)
    (ν s : ℕ) (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) :
    nodeCodeword μ γ δ u ν s hsn hν = nodeInputSlice u ν s hsn hν ᵥ* polarGen μ γ δ s := by
  unfold nodeCodeword
  rfl

/-- Normalized codeword $\tilde{\mathbf{c}}^{(\nu, s)}$ defined by
$\tilde{\mathbf{c}}^{(\nu,s)^T} = \mathbf{u}_{N_s\nu}^{N_s(\nu+1)-1^T}
\overline{\mathbf{G}}_2^{\bigotimes s}$. -/
def normNodeCodeword [Field F] {n : ℕ} (μ γ δ : F) (u : Fin (2 ^ n) → F)
    (ν s : ℕ) (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) : Fin (2 ^ s) → F :=
  nodeInputSlice u ν s hsn hν ᵥ* normPolarGen μ γ δ s

/-- Definitional formula for `normNodeCodeword`. -/
theorem normNodeCodeword_def [Field F] {n : ℕ} (μ γ δ : F) (u : Fin (2 ^ n) → F)
    (ν s : ℕ) (hsn : s ≤ n) (hν : ν < 2 ^ (n - s)) :
    normNodeCodeword μ γ δ u ν s hsn hν =
      nodeInputSlice u ν s hsn hν ᵥ* normPolarGen μ γ δ s := by
  unfold normNodeCodeword
  rfl

end TreeAndEncoding

section LLRAndSCDecoding

variable {F : Type*}

/-- Channel symbol-LLR (Eq. 3):
$\ell^{\mathrm{ch}}_{i,\theta} = \ln(p(c_i = \hat{\theta} \mid \mathbf{y}) /
p(c_i = \theta \mid \mathbf{y}))$. -/
noncomputable def channelSymbolLLR (p : F → ℝ) (hatTheta theta : F) : ℝ :=
  Real.log (p hatTheta / p theta)

/-- Definitional formula for `channelSymbolLLR`. -/
theorem channelSymbolLLR_def (p : F → ℝ) (hatTheta theta : F) :
    channelSymbolLLR p hatTheta theta = Real.log (p hatTheta / p theta) := by
  unfold channelSymbolLLR
  rfl

/-- Hard bit decision $\mathrm{HD}(\eta) = 0$ if $\eta > 0$ else $1$ (Eq. 5). -/
noncomputable def hardBitDecision (η : ℝ) : ZMod 2 :=
  if 0 < η then 0 else 1

/-- Definitional formula for `hardBitDecision`. -/
theorem hardBitDecision_def (η : ℝ) :
    hardBitDecision η = if 0 < η then 0 else 1 := by
  unfold hardBitDecision
  rfl

/-- Bit-LLR to symbol-LLR conversion (Eq. 4):
$\ell^{\mathrm{ch}}_{i,\theta} = \sum_{j=0}^{p-1} (\theta(j) \oplus \mathrm{HD}(\eta_{ip+j}))
|\eta_{ip+j}|$. -/
noncomputable def bitToSymbolLLR (p : ℕ) (η : Fin p → ℝ) (thetaVec : Fin p → ZMod 2) : ℝ :=
  ∑ j : Fin p, (if thetaVec j ≠ hardBitDecision (η j) then 1 else 0) * |η j|

/-- Definitional formula for `bitToSymbolLLR`. -/
theorem bitToSymbolLLR_def (p : ℕ) (η : Fin p → ℝ) (thetaVec : Fin p → ZMod 2) :
    bitToSymbolLLR p η thetaVec =
      ∑ j : Fin p, (if thetaVec j ≠ hardBitDecision (η j) then 1 else 0) * |η j| := by
  unfold bitToSymbolLLR
  rfl

/-- Configuration set $\mathcal{S}_\phi = \{(\zeta_0, \zeta_1) \in F \times F \mid
\zeta_0 + \zeta_1 = \phi\}$ (Definition 1). -/
def confSet [Add F] (φ : F) : Set (F × F) :=
  {p : F × F | p.1 + p.2 = φ}

/-- Membership in `confSet`. -/
@[simp]
theorem mem_confSet_iff [Add F] {φ : F} {p : F × F} :
    p ∈ confSet φ ↔ p.1 + p.2 = φ := by
  unfold confSet
  exact Iff.rfl

/-- Finset form of the configuration set $\mathcal{S}_\phi$ over a finite field. -/
def confFinset [Fintype F] [DecidableEq F] [Add F] (φ : F) : Finset (F × F) :=
  Finset.univ.filter fun p : F × F ↦ p.1 + p.2 = φ

/-- Membership in `confFinset`. -/
@[simp]
theorem mem_confFinset_iff [Fintype F] [DecidableEq F] [Add F] {φ : F} {p : F × F} :
    p ∈ confFinset φ ↔ p.1 + p.2 = φ := by
  simp [confFinset]

/-- Multiplicative LLR permutation $\boldsymbol{\Pi}^\times_\gamma \boldsymbol{\ell}$ for
$\gamma \neq 0$: `(permMul γ l) θ = l (γ⁻¹ * θ)`, giving the LLR vector of $\gamma c$ from
that of $c$. -/
def permMul [GroupWithZero F] (γ : F) (l : F → ℝ) (θ : F) : ℝ :=
  l (γ⁻¹ * θ)

/-- Definitional formula for `permMul`. -/
theorem permMul_def [GroupWithZero F] (γ : F) (l : F → ℝ) :
    permMul γ l = fun θ ↦ l (γ⁻¹ * θ) := by
  unfold permMul
  rfl

@[simp]
theorem permMul_apply [GroupWithZero F] (γ : F) (l : F → ℝ) (θ : F) :
    permMul γ l θ = l (γ⁻¹ * θ) := by
  unfold permMul
  rfl

/-- Multiplicative LLR permutation matrix $\boldsymbol{\Pi}^\times_\gamma$ over $F \times F$. -/
def permMulMatrix [Field F] [DecidableEq F] (γ : F) : Matrix F F ℝ :=
  Matrix.of fun θ ζ ↦ if ζ = γ⁻¹ * θ then 1 else 0

/-- Matrix multiplication by `permMulMatrix γ` agrees with `permMul γ` when `γ ≠ 0`. -/
@[simp]
theorem permMulMatrix_mulVec [Field F] [Fintype F] [DecidableEq F] {γ : F} (l : F → ℝ) :
    permMulMatrix γ *ᵥ l = permMul γ l := by
  ext θ
  simp [permMulMatrix, Matrix.mulVec, dotProduct, permMul]

/-- Composition law `permMul a (permMul b l) = permMul (a * b) l` for nonzero `a, b`. -/
theorem permMul_permMul [CommGroupWithZero F] (a b : F) (l : F → ℝ) :
    permMul a (permMul b l) = permMul (a * b) l := by
  ext θ
  simp [mul_assoc]

/-- Inverse law `permMul γ⁻¹ (permMul γ l) = l` for `γ ≠ 0`. -/
@[simp]
theorem permMul_inv_cancel [CommGroupWithZero F] {γ : F} (hγ : γ ≠ 0) (l : F → ℝ) :
    permMul γ⁻¹ (permMul γ l) = l := by
  ext θ
  simp [hγ]

/-- Additive LLR permutation $\boldsymbol{\Pi}^+_\beta \boldsymbol{\ell}$:
`(permAdd β l) θ = l (θ - β)`, giving the LLR vector of $c + \beta$ from that of $c$. -/
def permAdd [AddGroup F] (β : F) (l : F → ℝ) (θ : F) : ℝ :=
  l (θ - β)

/-- Definitional formula for `permAdd`. -/
theorem permAdd_def [AddGroup F] (β : F) (l : F → ℝ) :
    permAdd β l = fun θ ↦ l (θ - β) := by
  unfold permAdd
  rfl

@[simp]
theorem permAdd_apply [AddGroup F] (β : F) (l : F → ℝ) (θ : F) :
    permAdd β l θ = l (θ - β) := by
  unfold permAdd
  rfl

/-- Additive LLR permutation matrix $\boldsymbol{\Pi}^+_\beta$ over $F \times F$. -/
def permAddMatrix [AddGroup F] [DecidableEq F] (β : F) : Matrix F F ℝ :=
  Matrix.of fun θ ζ ↦ if ζ = θ - β then 1 else 0

/-- Matrix multiplication by `permAddMatrix β` agrees with `permAdd β`. -/
@[simp]
theorem permAddMatrix_mulVec [AddGroup F] [Fintype F] [DecidableEq F] (β : F) (l : F → ℝ) :
    permAddMatrix β *ᵥ l = permAdd β l := by
  ext θ
  simp [permAddMatrix, Matrix.mulVec, dotProduct, permAdd]

/-- Non-binary hard decision $\mathcal{H}(\boldsymbol{\ell}) = \arg\min_{\phi \in F} \ell_\phi$
on an LLR vector `l : F → ℝ` (Eq. 14). -/
noncomputable def hardDecision [Fintype F] [Nonempty F] (l : F → ℝ) : F :=
  Classical.choose (Finset.univ.exists_min_image l Finset.univ_nonempty)

/-- The symbol returned by `hardDecision l` minimizes `l` over all elements of `F`. -/
theorem hardDecision_le [Fintype F] [Nonempty F] (l : F → ℝ) (θ : F) :
    l (hardDecision l) ≤ l θ :=
  (Classical.choose_spec (Finset.univ.exists_min_image l Finset.univ_nonempty)).2
    θ (Finset.mem_univ θ)

/-- Column-wise hard decision $\mathcal{H}(\mathbf{L})$ on a matrix of LLR vectors. -/
noncomputable def hardDecisionCols [Fintype F] [Nonempty F] {ι : Type*}
    (L : ι → (F → ℝ)) (i : ι) : F :=
  hardDecision (L i)

@[simp]
theorem hardDecisionCols_apply [Fintype F] [Nonempty F] {ι : Type*}
    (L : ι → (F → ℝ)) (i : ι) :
    hardDecisionCols L i = hardDecision (L i) := by
  unfold hardDecisionCols
  rfl

/-- Hard decision restricted to a nonempty finite subset `S` of `F` (used in Algorithm 1 for
finding the second minimum over $F \setminus \{\chi_i\}$). -/
noncomputable def hardDecisionOn (S : Finset F) (hS : S.Nonempty)
    (l : F → ℝ) : F :=
  Classical.choose (S.exists_min_image l hS)

theorem hardDecisionOn_mem (S : Finset F) (hS : S.Nonempty) (l : F → ℝ) :
    hardDecisionOn S hS l ∈ S :=
  (Classical.choose_spec (S.exists_min_image l hS)).1

theorem hardDecisionOn_le (S : Finset F) (hS : S.Nonempty) (l : F → ℝ)
    {x : F} (hx : x ∈ S) :
    l (hardDecisionOn S hS l) ≤ l x :=
  (Classical.choose_spec (S.exists_min_image l hS)).2 x hx

/-- Check-node pre-permutation $\tilde{\boldsymbol{\ell}}_1 =
\boldsymbol{\Pi}^\times_\gamma \boldsymbol{\Pi}^\times_{\delta^{-1}} \boldsymbol{\ell}_1$
(Eq. 6). -/
def cnPrePerm [Field F] (γ δ : F) (l : F → ℝ) : F → ℝ :=
  permMul γ (permMul δ⁻¹ l)

@[simp]
theorem cnPrePerm_apply [Field F] (γ δ : F) (l : F → ℝ) (θ : F) :
    cnPrePerm γ δ l θ = l (δ * (γ⁻¹ * θ)) := by
  simp [cnPrePerm]

/-- Exact sum-product (SPA) check-node update $\mathcal{C}_{\mathrm{SPA}}$ toward the left
child (Eqs. 7–8). -/
noncomputable def cnUpdateSPA [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (l₀ l₁ : F → ℝ) : F → ℝ :=
  permMul μ⁻¹ fun φ ↦
    -Real.log (∑ p ∈ confFinset φ, Real.exp (-(l₀ p.1 + cnPrePerm γ δ l₁ p.2)))

/-- Extended min-sum (EMS) check-node update $\mathcal{C}_{\mathrm{EMS}}$ toward the left
child (Eqs. 6, 8, and Remark 2 / Eq. 8'). -/
noncomputable def cnUpdateEMS [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (l₀ l₁ : F → ℝ) : F → ℝ :=
  permMul μ⁻¹ fun φ ↦
    Finset.inf' (confFinset φ)
      ⟨(φ, 0), by simp⟩
      fun p ↦ l₀ p.1 + cnPrePerm γ δ l₁ p.2

@[simp]
theorem cnUpdateSPA_apply [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (l₀ l₁ : F → ℝ) (θ : F) :
    cnUpdateSPA μ γ δ l₀ l₁ θ =
      -Real.log (∑ p ∈ confFinset (μ * θ), Real.exp (-(l₀ p.1 + l₁ (δ * (γ⁻¹ * p.2))))) := by
  unfold cnUpdateSPA
  simp

@[simp]
theorem cnUpdateEMS_apply [Field F] [Fintype F] [DecidableEq F]
    (μ γ δ : F) (l₀ l₁ : F → ℝ) (θ : F) :
    cnUpdateEMS μ γ δ l₀ l₁ θ =
      Finset.inf' (confFinset (μ * θ))
        ⟨(μ * θ, 0), by simp⟩
        fun p ↦ l₀ p.1 + l₁ (δ * (γ⁻¹ * p.2)) := by
  unfold cnUpdateEMS
  simp

/-- Unnormalized variable-node update $\acute{\boldsymbol{\ell}}$ toward the right child
(Eqs. 9–11). -/
def vnUpdateRaw [Field F] (μ γ δ : F) (χ₀ : F) (l₀ l₁ : F → ℝ) (φ : F) : ℝ :=
  permMul γ⁻¹ (permAdd (μ * χ₀) l₀) φ + permMul δ⁻¹ l₁ φ

@[simp]
theorem vnUpdateRaw_apply [Field F] (μ γ δ : F) (χ₀ : F) (l₀ l₁ : F → ℝ) (φ : F) :
    vnUpdateRaw μ γ δ χ₀ l₀ l₁ φ = l₀ (γ * φ - μ * χ₀) + l₁ (δ * φ) := by
  simp [vnUpdateRaw]

/-- Bias-removed variable-node update $\boldsymbol{\ell}$ toward the right child (Eq. 12). -/
noncomputable def vnUpdate [Field F] [Fintype F] [Nonempty F]
    (μ γ δ : F) (χ₀ : F) (l₀ l₁ : F → ℝ) (φ : F) : ℝ :=
  let raw := vnUpdateRaw μ γ δ χ₀ l₀ l₁
  raw φ - raw (hardDecision raw)

theorem vnUpdate_def [Field F] [Fintype F] [Nonempty F]
    (μ γ δ : F) (χ₀ : F) (l₀ l₁ : F → ℝ) (φ : F) :
    vnUpdate μ γ δ χ₀ l₀ l₁ φ =
      vnUpdateRaw μ γ δ χ₀ l₀ l₁ φ -
        vnUpdateRaw μ γ δ χ₀ l₀ l₁ (hardDecision (vnUpdateRaw μ γ δ χ₀ l₀ l₁)) := by
  unfold vnUpdate
  rfl

/-- Upward hard-symbol combination (Eq. 13) mapping child estimates `χL, χR : Fin m → F`
to the parent estimate `Fin (2 * m) → F` (via `halfSumEquiv`). -/
def upwardCombine [Semiring F] {k : ℕ} (μ γ δ : F)
    (χL χR : Fin (2 ^ k) → F) (i : Fin (2 ^ (k + 1))) : F :=
  match halfSumEquiv k i with
  | Sum.inl j => μ * χL j + γ * χR j
  | Sum.inr j => δ * χR j

@[simp]
theorem upwardCombine_symm_inl [Semiring F] {k : ℕ} (μ γ δ : F)
    (χL χR : Fin (2 ^ k) → F) (j : Fin (2 ^ k)) :
    upwardCombine μ γ δ χL χR ((halfSumEquiv k).symm (.inl j)) = μ * χL j + γ * χR j := by
  unfold upwardCombine
  simp

@[simp]
theorem upwardCombine_symm_inr [Semiring F] {k : ℕ} (μ γ δ : F)
    (χL χR : Fin (2 ^ k) → F) (j : Fin (2 ^ k)) :
    upwardCombine μ γ δ χL χR ((halfSumEquiv k).symm (.inr j)) = δ * χR j := by
  unfold upwardCombine
  simp

/-- Standard LLR-domain non-binary SC (LNBSC) recursive tree decoder (Eqs. 6–14), parametrized
by the check-node rule `cnRule` (either `cnUpdateSPA` or `cnUpdateEMS`). -/
noncomputable def lnbscDecode [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) :
    (s : ℕ) → s ≤ n → (ν : ℕ) → ν < 2 ^ (n - s) → (Fin (2 ^ s) → (F → ℝ)) →
      Fin (2 ^ s) → F
  | 0, h0, ν, hν, L => fun _ ↦
      if ⟨2 ^ 0 * ν + 0, node_leaf_lt h0 hν 0⟩ ∈ infoSet then
        hardDecision (L 0)
      else 0
  | s + 1, hs, ν, hν, L =>
      let hsn : s ≤ n := Nat.le_of_succ_le hs
      let hpow : 2 ^ (n - s) = 2 * 2 ^ (n - (s + 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      let hνL : 2 * ν < 2 ^ (n - s) := by rw [hpow]; omega
      let hνR : 2 * ν + 1 < 2 ^ (n - s) := by rw [hpow]; omega
      let lL (k : Fin (2 ^ s)) : F → ℝ :=
        cnRule μ γ δ
          (L ((halfSumEquiv s).symm (.inl k)))
          (L ((halfSumEquiv s).symm (.inr k)))
      let χL := lnbscDecode cnRule μ γ δ infoSet s hsn (2 * ν) hνL lL
      let lR (k : Fin (2 ^ s)) : F → ℝ :=
        vnUpdate μ γ δ (χL k)
          (L ((halfSumEquiv s).symm (.inl k)))
          (L ((halfSumEquiv s).symm (.inr k)))
      let χR := lnbscDecode cnRule μ γ δ infoSet s hsn (2 * ν + 1) hνR lR
      upwardCombine μ γ δ χL χR

@[simp]
theorem lnbscDecode_zero [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) {n : ℕ} (infoSet : Finset (Fin (2 ^ n)))
    (h0 : 0 ≤ n) (ν : ℕ) (hν : ν < 2 ^ (n - 0)) (L : Fin (2 ^ 0) → (F → ℝ)) (i : Fin (2 ^ 0)) :
    lnbscDecode cnRule μ γ δ infoSet 0 h0 ν hν L i =
      if ⟨2 ^ 0 * ν + 0, node_leaf_lt h0 hν 0⟩ ∈ infoSet then hardDecision (L 0) else 0 := by
  rfl

theorem lnbscDecode_succ [Field F] [Fintype F] [DecidableEq F]
    (cnRule : F → F → F → (F → ℝ) → (F → ℝ) → (F → ℝ))
    (μ γ δ : F) {n : ℕ} (infoSet : Finset (Fin (2 ^ n)))
    (s : ℕ) (hs : s + 1 ≤ n) (ν : ℕ) (hν : ν < 2 ^ (n - (s + 1)))
    (L : Fin (2 ^ (s + 1)) → (F → ℝ)) :
    lnbscDecode cnRule μ γ δ infoSet (s + 1) hs ν hν L =
      let hsn : s ≤ n := Nat.le_of_succ_le hs
      let hpow : 2 ^ (n - s) = 2 * 2 ^ (n - (s + 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      let hνL : 2 * ν < 2 ^ (n - s) := by rw [hpow]; omega
      let hνR : 2 * ν + 1 < 2 ^ (n - s) := by rw [hpow]; omega
      let lL (k : Fin (2 ^ s)) : F → ℝ :=
        cnRule μ γ δ
          (L ((halfSumEquiv s).symm (.inl k)))
          (L ((halfSumEquiv s).symm (.inr k)))
      let χL := lnbscDecode cnRule μ γ δ infoSet s hsn (2 * ν) hνL lL
      let lR (k : Fin (2 ^ s)) : F → ℝ :=
        vnUpdate μ γ δ (χL k)
          (L ((halfSumEquiv s).symm (.inl k)))
          (L ((halfSumEquiv s).symm (.inr k)))
      let χR := lnbscDecode cnRule μ γ δ infoSet s hsn (2 * ν + 1) hνR lR
      upwardCombine μ γ δ χL χR := by
  rfl

end LLRAndSCDecoding

section ImprovedNBSPC

variable {F : Type*}

/-- Improved non-binary single-parity-check (SPC) decoding algorithm (Algorithm 1), for a
length-$m$ LLR matrix `L : Fin m → (F → ℝ)` over a finite field $F$
of size $q \ge 2$ (`Nontrivial F`). When `m ≥ 2` and the hard-decision vector has nonzero sum,
it compares the lowest-penalty single-symbol parity-fixing flip against the lowest-penalty
paired two-symbol flip anchored at the smallest second-minimum LLR. -/
noncomputable def improvedNBSPCDecode [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) (L : Fin m → (F → ℝ)) : Fin m → F :=
  let χ : Fin m → F := hardDecisionCols L
  if ∑ i : Fin m, χ i = 0 then
    χ
  else
    let ψ : Fin m → F := fun i ↦ ∑ j ∈ Finset.univ.erase i, χ j
    let w : Fin m → ℝ := fun i ↦ L i (ψ i)
    let ψ' : Fin m → F := fun i ↦
      let S := Finset.univ.erase (χ i)
      have hS : S.Nonempty := by
        obtain ⟨b, hb⟩ := exists_ne (χ i)
        exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩
      hardDecisionOn S hS (L i)
    let w' : Fin m → ℝ := fun i ↦ L i (ψ' i)
    have hmPos : 0 < m := by omega
    have : Nonempty (Fin m) := ⟨⟨0, hmPos⟩⟩
    let κ : Fin m := hardDecision w
    let κ' : Fin m := hardDecision w'
    let S_idx : Finset (Fin m) := Finset.univ.erase κ'
    have hS_idx : S_idx.Nonempty := by
      have hcard : 1 < (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j, hj⟩ := Finset.exists_mem_ne hcard κ'
      exact ⟨j, Finset.mem_erase.mpr ⟨hj.2, hj.1⟩⟩
    let ψBar : Fin m → F := fun i ↦
      ∑ j ∈ (Finset.univ.erase i).erase κ', χ j + ψ' κ'
    let wBar : Fin m → ℝ := fun i ↦ L i (ψBar i)
    let κBar : Fin m :=
      Classical.choose (S_idx.exists_min_image wBar hS_idx)
    if w (κ) < wBar κBar + w' κ' then
      Function.update χ κ (ψ κ)
    else
      Function.update (Function.update χ κ' (ψ' κ')) κBar (ψBar κBar)

/-- Simplified single-error version (shaded gray lines of Algorithm 1) for an SPC node of
length $m \ge 1$. -/
noncomputable def simpleNBSPCDecode [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (L : Fin m → (F → ℝ)) : Fin m → F :=
  let χ : Fin m → F := hardDecisionCols L
  if ∑ i : Fin m, χ i = 0 then
    χ
  else
    let ψ : Fin m → F := fun i ↦ ∑ j ∈ Finset.univ.erase i, χ j
    let w : Fin m → ℝ := fun i ↦ L i (ψ i)
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let κ : Fin m := hardDecision w
    Function.update χ κ (ψ κ)

/-- Definitional formula for `improvedNBSPCDecode` in terms of `hardDecisionCols` and
two-error vs single-error comparison. -/
theorem improvedNBSPCDecode_def [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) (L : Fin m → (F → ℝ)) :
    improvedNBSPCDecode hm L =
      let χ : Fin m → F := hardDecisionCols L
      if ∑ i : Fin m, χ i = 0 then
        χ
      else
        let ψ : Fin m → F := fun i ↦ ∑ j ∈ Finset.univ.erase i, χ j
        let w : Fin m → ℝ := fun i ↦ L i (ψ i)
        let ψ' : Fin m → F := fun i ↦
          let S := Finset.univ.erase (χ i)
          have hS : S.Nonempty := by
            obtain ⟨b, hb⟩ := exists_ne (χ i)
            exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩
          hardDecisionOn S hS (L i)
        let w' : Fin m → ℝ := fun i ↦ L i (ψ' i)
        have hmPos : 0 < m := by omega
        have : Nonempty (Fin m) := ⟨⟨0, hmPos⟩⟩
        let κ : Fin m := hardDecision w
        let κ' : Fin m := hardDecision w'
        let S_idx : Finset (Fin m) := Finset.univ.erase κ'
        have hS_idx : S_idx.Nonempty := by
          have hcard : 1 < (Finset.univ : Finset (Fin m)).card := by
            rw [Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨j, hj⟩ := Finset.exists_mem_ne hcard κ'
          exact ⟨j, Finset.mem_erase.mpr ⟨hj.2, hj.1⟩⟩
        let ψBar : Fin m → F := fun i ↦
          ∑ j ∈ (Finset.univ.erase i).erase κ', χ j + ψ' κ'
        let wBar : Fin m → ℝ := fun i ↦ L i (ψBar i)
        let κBar : Fin m :=
          Classical.choose (S_idx.exists_min_image wBar hS_idx)
        if w κ < wBar κBar + w' κ' then
          Function.update χ κ (ψ κ)
        else
          Function.update (Function.update χ κ' (ψ' κ')) κBar (ψBar κBar) := by
  unfold improvedNBSPCDecode
  rfl

/-- Definitional formula for `simpleNBSPCDecode`. -/
theorem simpleNBSPCDecode_def [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (L : Fin m → (F → ℝ)) :
    simpleNBSPCDecode hm L =
      let χ : Fin m → F := hardDecisionCols L
      if ∑ i : Fin m, χ i = 0 then
        χ
      else
        let ψ : Fin m → F := fun i ↦ ∑ j ∈ Finset.univ.erase i, χ j
        let w : Fin m → ℝ := fun i ↦ L i (ψ i)
        have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        let κ : Fin m := hardDecision w
        Function.update χ κ (ψ κ) := by
  unfold simpleNBSPCDecode
  rfl

end ImprovedNBSPC

section LatencyDefinitions

/-- Special node classifications identified in fast-LNBSC decoding (Section IV). -/
inductive SpecialNodeKind
  | rate0
  | rate1
  | mRep
  | mSpc
  | typeI
  | typeII
  | typeIII
  | typeIV
  | typeV
  | gmRep (sourceLatency : ℕ)
  | gmPc (parityIsRate0 : Bool) (parityLatency : ℕ)
  deriving DecidableEq, Repr

/-- Standard LNBSC decoding time-step count $4N - 4$ for block length $N = 2^n$ (Section VI). -/
def standardLNBSCLatency (n : ℕ) : ℕ :=
  4 * 2 ^ n - 4

/-- Definitional formula for `standardLNBSCLatency`. -/
theorem standardLNBSCLatency_def (n : ℕ) :
    standardLNBSCLatency n = 4 * 2 ^ n - 4 := by
  unfold standardLNBSCLatency
  rfl

/-- Time-step latency of a special node in fast-LNBSC under Assumptions 1–7 of Section VI
(using the full Algorithm 1 M-SPC decoder of latency 3). -/
def specialNodeLatency : SpecialNodeKind → ℕ
  | .rate0 => 0
  | .rate1 => 0
  | .mRep => 2
  | .mSpc => 3
  | .typeI => 2
  | .typeII => 4
  | .typeIII => 3
  | .typeIV => 7
  | .typeV => 6
  | .gmRep sLat => 1 + sLat
  | .gmPc true _ => 3
  | .gmPc false pLat => 5 + pLat

@[simp]
theorem specialNodeLatency_rate0 : specialNodeLatency .rate0 = 0 := by rfl

@[simp]
theorem specialNodeLatency_rate1 : specialNodeLatency .rate1 = 0 := by rfl

@[simp]
theorem specialNodeLatency_mRep : specialNodeLatency .mRep = 2 := by rfl

@[simp]
theorem specialNodeLatency_mSpc : specialNodeLatency .mSpc = 3 := by rfl

@[simp]
theorem specialNodeLatency_typeI : specialNodeLatency .typeI = 2 := by rfl

@[simp]
theorem specialNodeLatency_typeII : specialNodeLatency .typeII = 4 := by rfl

@[simp]
theorem specialNodeLatency_typeIII : specialNodeLatency .typeIII = 3 := by rfl

@[simp]
theorem specialNodeLatency_typeIV : specialNodeLatency .typeIV = 7 := by rfl

@[simp]
theorem specialNodeLatency_typeV : specialNodeLatency .typeV = 6 := by rfl

@[simp]
theorem specialNodeLatency_gmRep (sLat : ℕ) :
    specialNodeLatency (.gmRep sLat) = 1 + sLat := by rfl

@[simp]
theorem specialNodeLatency_gmPc_true (pLat : ℕ) :
    specialNodeLatency (.gmPc true pLat) = 3 := by rfl

@[simp]
theorem specialNodeLatency_gmPc_false (pLat : ℕ) :
    specialNodeLatency (.gmPc false pLat) = 5 + pLat := by rfl

/-- Latency of a binary tree of special nodes: internal non-special nodes incur 2 steps for CN
plus 2 steps for VN (4 steps total) plus the sum/sequential combination of left and right child
latencies under SC schedule. -/
inductive FastDecTree : ℕ → Type
  | special {s : ℕ} (kind : SpecialNodeKind) : FastDecTree s
  | internal {s : ℕ} (left right : FastDecTree s) : FastDecTree (s + 1)

/-- Sequential SC time-step count of a pruned fast-LNBSC decoding tree. -/
def fastTreeLatency : {s : ℕ} → FastDecTree s → ℕ
  | _, .special kind => specialNodeLatency kind
  | _, .internal left right => 4 + fastTreeLatency left + fastTreeLatency right

@[simp]
theorem fastTreeLatency_special {s : ℕ} (kind : SpecialNodeKind) :
    fastTreeLatency (FastDecTree.special (s := s) kind) = specialNodeLatency kind := by rfl

@[simp]
theorem fastTreeLatency_internal {s : ℕ} (left right : FastDecTree s) :
    fastTreeLatency (FastDecTree.internal left right) =
      4 + fastTreeLatency left + fastTreeLatency right := by rfl

end LatencyDefinitions

end Papers.arxiv_2401_07433
