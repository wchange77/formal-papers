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

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2401_07433.BasicSpecialNodes

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Generalized Non-Binary Polar Codes, Simplified Structure, Latency Analysis, and Witnesses

This module formalizes Sections V and VI of Farsiabi et al., together with concrete intended-domain
instantiations over $\mathbb{GF}(4)$ (`GaloisField 2 2`) and $\mathbb{GF}(16)$ (`GaloisField 2 4`)
from Section VII, the complete node-classification and latency analysis of the length-$16$ tree in
Figure 2, and formal counterexamples documenting the five statement discrepancies recorded in
`README.md#formalization-notes`:

* **Section V**: Generalized non-binary polar codes (G-NBPCs) with node-wise
  polarization-kernel coefficients `NodeKernel`, recursive generator matrices `genNBPCMatrix`,
  encoding `genNBPCEncode`, equivalence to `polarGen` and `polarEncode` for constant kernels,
  the simplified threshold condition `IsSimplifiedNBPC`, reduction below $s_0$ to the binary Arıkan
  kernel $\mathbf{G}_2 = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}^{\otimes s}$, elimination of
  all multiplicative LLR permutations and post-multiplications over characteristic-$2$ fields, and
  the length-$8$, $s_0 = 2$ structure of Figure 4.
* **Section VI**: Unpruned decoding trees `fullLNBSCFastTree`, the baseline time-step identity
  `fastTreeLatency (fullLNBSCFastTree infoSet n 0) = 4 * 2 ^ n - 4`, strict special-node latency
  improvements over `standardLNBSCLatency`, exact subtree-pruning latency savings via
  `FastDecContext`, and concrete verification on Figure 2 (`binarytree-eps-converted-to.pdf`).
* **Section VII & Non-Vacuity Witnesses**: Concrete $\mathbb{GF}(4)$ and $\mathbb{GF}(16)$
  instantiations (with primitive root $\alpha$ of $x^4 + x + 1 = 0$ and kernel
  $(\mu, \gamma, \delta) = (1, \alpha^4, 1)$) jointly inhabiting all standing hypotheses.
* **Errata Counterexamples**: Formal disproofs over `ZMod 3`, `GaloisField 2 2`, and exact block
  dimensions for Footnote 1, Example 1, Type-IV, Type-V ($s = 2$), and GM-PC.

## Main declarations

* `Papers.arxiv_2401_07433.NodeKernel`, `Papers.arxiv_2401_07433.genNBPCMatrix`,
  `Papers.arxiv_2401_07433.genNBPCEncode`, `Papers.arxiv_2401_07433.IsSimplifiedNBPC`.
* `Papers.arxiv_2401_07433.genNBPCMatrix_const_eq_polarGen`,
  `Papers.arxiv_2401_07433.genNBPCMatrix_eq_binaryArikan_below_threshold`,
  `Papers.arxiv_2401_07433.perm_elimination_below_threshold`.
* `Papers.arxiv_2401_07433.fullLNBSCFastTree`,
  `Papers.arxiv_2401_07433.fastTreeLatency_fullLNBSCFastTree`,
  `Papers.arxiv_2401_07433.FastDecContext`,
  `Papers.arxiv_2401_07433.fastTreeLatency_plug_sub`.
* `Papers.arxiv_2401_07433.fig2InfoSet`, `Papers.arxiv_2401_07433.example3_fig2_node_sets`,
  `Papers.arxiv_2401_07433.fig2_special_nodes`,
  `Papers.arxiv_2401_07433.exists_gf16_primitive_root`,
  `Papers.arxiv_2401_07433.gf16_sectionVII_witness`.
* `Papers.arxiv_2401_07433.errata_footnote1_zmod3_counterexample`,
  `Papers.arxiv_2401_07433.errata_example1_permMulMatrix_mismatch`,
  `Papers.arxiv_2401_07433.errata_typeIV_block_length_mismatch`,
  `Papers.arxiv_2401_07433.errata_typeV_level2_underflow`,
  `Papers.arxiv_2401_07433.errata_gmpc_block_length_mismatch`.

## Source correspondence

* `NBPC_fastSCDec.tex` (`arXiv:2401.07433v1`):
  - Section III Figure 2 (`L118`) and Section IV Example 3 (`L280`).
  - Section V (`\label{sec:Gnbpc}`, `L681–L718`): Eqs. (46)–(49) and Figure 4.
  - Section VI (`L729–L749`): Assumptions 1–7, baseline LNBSC latency $4N - 4$, and special-node
    time-step counts.
  - Section VII (`L754–L788`): $\mathbb{GF}(16)$ setup with $f(x) = x^4 + x + 1$ and
    $(\mu, \gamma, \delta) = (1, \alpha^4, 1)$.

## Formalization Notes

* Footnote 1 (`L84`) remarks that the method applies to any non-binary field, whereas Lemma 1
  and Lemma 2 rely on characteristic $2$
  (`errata_footnote1_zmod3_counterexample`).
* Example 1 (`L175–L185`) prints $\boldsymbol{\Pi}^\times_{\alpha^{-1}}$ in place of
  $\boldsymbol{\Pi}^\times_\alpha$ under the active LLR scaling convention of Eqs. (6), (8),
  and (20) (`errata_example1_permMulMatrix_mismatch`).
* In Section IV.H (`L576`), repeating each of the $2^{s-2}$ entries of $\mathbf{g}_0^{(s-2)^{-1}}$
  along $\mathbf{1}_{N_s/4 \times 1}$ gives length $2^{s-2} \cdot (2^s / 4) \neq 2^s$ for $s \neq 4$
  instead of block size $4$ (`errata_typeIV_block_length_mismatch`).
* In Section IV.I (`L594`), the level bound $s \ge 2$ for Type-V nodes allows $s = 2$ ($N_s = 4$),
  where $N_s - 5 = -1 < 0$ and $s - 3 < 0$; the valid bound is $s \ge 3$
  (`errata_typeV_level2_underflow`).
* In Section IV.K (`L661`), repeating each of the $2^{s-s'}$ entries of
  $\mathbf{g}_0^{(s-s')^{-1}}$ along $\mathbf{1}_{2^{s-s'} \times 1}$ gives length
  $2^{s-s'} \cdot 2^{s-s'} \neq 2^s$ whenever $2s' \neq s$, instead of block size $N_{s'} = 2^{s'}$
  (`errata_gmpc_block_length_mismatch`).
-/

public section

namespace Papers.arxiv_2401_07433

open scoped Matrix

section GeneralizedNBPC

variable {F : Type*}

/-- Variable polarization-kernel assignment for a generalized non-binary polar code (G-NBPC),
assigning kernel coefficients $(\mu^{(\nu, s)}, \gamma^{(\nu, s)}, \delta^{(\nu, s)})$ in $F$
to each tree node $(\nu, s)$. -/
@[ext]
structure NodeKernel (F : Type*) where
  /-- Upper-left kernel coefficient $\mu^{(\nu, s)}$ at node $(\nu, s)$. -/
  μ : ℕ → ℕ → F
  /-- Lower-left kernel coefficient $\gamma^{(\nu, s)}$ at node $(\nu, s)$. -/
  γ : ℕ → ℕ → F
  /-- Lower-right kernel coefficient $\delta^{(\nu, s)}$ at node $(\nu, s)$. -/
  δ : ℕ → ℕ → F

/-- Constant node-kernel assignment setting $(\mu^{(\nu, s)}, \gamma^{(\nu, s)}, \delta^{(\nu, s)})
= (\mu, \gamma, \delta)$ at every node $(\nu, s)$. -/
def NodeKernel.const (μ γ δ : F) : NodeKernel F :=
  ⟨fun _ _ ↦ μ, fun _ _ ↦ γ, fun _ _ ↦ δ⟩

@[simp]
theorem NodeKernel.const_μ (μ γ δ : F) (ν s : ℕ) :
    (NodeKernel.const μ γ δ).μ ν s = μ := by
  unfold NodeKernel.const
  rfl

@[simp]
theorem NodeKernel.const_γ (μ γ δ : F) (ν s : ℕ) :
    (NodeKernel.const μ γ δ).γ ν s = γ := by
  unfold NodeKernel.const
  rfl

@[simp]
theorem NodeKernel.const_δ (μ γ δ : F) (ν s : ℕ) :
    (NodeKernel.const μ γ δ).δ ν s = δ := by
  unfold NodeKernel.const
  rfl

/-- Recursive generator matrix $\boldsymbol{\mathcal{G}}^{(\nu, s)}$ of size $2^s \times 2^s$
associated with node $(\nu, s)$ of a generalized non-binary polar code: equal to $I_1$ at $s = 0$,
and formed at level $s + 1$ from the block matrix
$\begin{bmatrix} \mu^{(\nu, s+1)} \boldsymbol{\mathcal{G}}^{(2\nu, s)} & 0 \\
\gamma^{(\nu, s+1)} \boldsymbol{\mathcal{G}}^{(2\nu+1, s)} &
\delta^{(\nu, s+1)} \boldsymbol{\mathcal{G}}^{(2\nu+1, s)} \end{bmatrix}$ via `halfSumEquiv s`. -/
def genNBPCMatrix [Semiring F] (K : NodeKernel F) (ν : ℕ) :
    (s : ℕ) → Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) F
  | 0 => 1
  | s + 1 =>
    (Matrix.fromBlocks
      (K.μ ν (s + 1) • genNBPCMatrix K (2 * ν) s) 0
      (K.γ ν (s + 1) • genNBPCMatrix K (2 * ν + 1) s)
      (K.δ ν (s + 1) • genNBPCMatrix K (2 * ν + 1) s)).submatrix
        (halfSumEquiv s) (halfSumEquiv s)

@[simp]
theorem genNBPCMatrix_zero [Semiring F] (K : NodeKernel F) (ν : ℕ) :
    genNBPCMatrix K ν 0 = 1 := by
  rw [genNBPCMatrix]

/-- Recursive block formula for `genNBPCMatrix K ν (s + 1)`. -/
theorem genNBPCMatrix_succ [Semiring F] (K : NodeKernel F) (ν s : ℕ) :
    genNBPCMatrix K ν (s + 1) =
      (Matrix.fromBlocks
        (K.μ ν (s + 1) • genNBPCMatrix K (2 * ν) s) 0
        (K.γ ν (s + 1) • genNBPCMatrix K (2 * ν + 1) s)
        (K.δ ν (s + 1) • genNBPCMatrix K (2 * ν + 1) s)).submatrix
          (halfSumEquiv s) (halfSumEquiv s) := by
  rw [genNBPCMatrix]

/-- Reindexing `genNBPCMatrix K ν (s + 1)` by `(halfSumEquiv s).symm` recovers the $2 \times 2$
block matrix of child generator matrices. -/
theorem genNBPCMatrix_submatrix_halfSumEquiv [Semiring F] (K : NodeKernel F) (ν s : ℕ) :
    (genNBPCMatrix K ν (s + 1)).submatrix (halfSumEquiv s).symm (halfSumEquiv s).symm =
      Matrix.fromBlocks
        (K.μ ν (s + 1) • genNBPCMatrix K (2 * ν) s) 0
        (K.γ ν (s + 1) • genNBPCMatrix K (2 * ν + 1) s)
        (K.δ ν (s + 1) • genNBPCMatrix K (2 * ν + 1) s) := by
  ext i j
  simp [genNBPCMatrix_succ]

/-- At level $s = 1$, `genNBPCMatrix K ν 1` coincides with the $2 \times 2$ Arıkan kernel
`arikanKernel (K.μ ν 1) (K.γ ν 1) (K.δ ν 1)`. -/
theorem genNBPCMatrix_one [Semiring F] (K : NodeKernel F) (ν : ℕ) :
    genNBPCMatrix K ν 1 = arikanKernel (K.μ ν 1) (K.γ ν 1) (K.δ ν 1) := by
  have hb0 : bitSplitEquiv 0 ⟨0, by decide⟩ = (0, 0) :=
    Prod.ext (Fin.ext (by rw [bitSplitEquiv_fst_val]; decide))
      (Fin.ext (by rw [bitSplitEquiv_snd_val]; decide))
  have hb1 : bitSplitEquiv 0 ⟨1, by decide⟩ = (1, 0) :=
    Prod.ext (Fin.ext (by rw [bitSplitEquiv_fst_val]; decide))
      (Fin.ext (by rw [bitSplitEquiv_snd_val]; decide))
  have h0 : halfSumEquiv 0 (0 : Fin (2 ^ 1)) = Sum.inl (0 : Fin (2 ^ 0)) := by
    change halfSumEquiv 0 ⟨0, by decide⟩ = _
    rw [halfSumEquiv_apply, hb0]
    simp
  have h1 : halfSumEquiv 0 (1 : Fin (2 ^ 1)) = Sum.inr (0 : Fin (2 ^ 0)) := by
    change halfSumEquiv 0 ⟨1, by decide⟩ = _
    rw [halfSumEquiv_apply, hb1]
    simp
  ext i j
  rw [genNBPCMatrix_succ, Matrix.submatrix_apply, genNBPCMatrix_zero, genNBPCMatrix_zero]
  fin_cases i <;> fin_cases j
  · change (Matrix.fromBlocks _ _ _ _) (halfSumEquiv 0 0) (halfSumEquiv 0 0) = _
    rw [h0]; simp
  · change (Matrix.fromBlocks _ _ _ _) (halfSumEquiv 0 0) (halfSumEquiv 0 1) = _
    rw [h0, h1]; simp
  · change (Matrix.fromBlocks _ _ _ _) (halfSumEquiv 0 1) (halfSumEquiv 0 0) = _
    rw [h0, h1]; simp
  · change (Matrix.fromBlocks _ _ _ _) (halfSumEquiv 0 1) (halfSumEquiv 0 1) = _
    rw [h1]; simp

/-- Generalized non-binary polar codeword encoding
$\mathbf{c}^T = \mathbf{u}^T \boldsymbol{\mathcal{G}}^{(0, n)}$ for an input vector
`u : Fin (2 ^ n) → F`. -/
def genNBPCEncode [Semiring F] (K : NodeKernel F) {n : ℕ}
    (u : Fin (2 ^ n) → F) : Fin (2 ^ n) → F :=
  u ᵥ* genNBPCMatrix K 0 n

/-- Definitional expansion of `genNBPCEncode`. -/
theorem genNBPCEncode_def [Semiring F] (K : NodeKernel F) {n : ℕ}
    (u : Fin (2 ^ n) → F) :
    genNBPCEncode K u = u ᵥ* genNBPCMatrix K 0 n := by
  unfold genNBPCEncode
  rfl

/-- When all node kernel coefficients are fixed to $(\mu, \gamma, \delta)$, the recursive G-NBPC
generator matrix `genNBPCMatrix (NodeKernel.const μ γ δ) ν s` equals the Kronecker power
`polarGen μ γ δ s` at every node $(\nu, s)$. -/
theorem genNBPCMatrix_const_eq_polarGen [CommSemiring F] (μ γ δ : F) (ν s : ℕ) :
    genNBPCMatrix (NodeKernel.const μ γ δ) ν s = polarGen μ γ δ s := by
  induction s generalizing ν with
  | zero => simp
  | succ s ih =>
    rw [genNBPCMatrix_succ, NodeKernel.const_μ, NodeKernel.const_γ, NodeKernel.const_δ,
      ih (2 * ν), ih (2 * ν + 1), ← polarGen_submatrix_halfSumEquiv μ γ δ s]
    ext i j
    simp

/-- When all node kernel coefficients are fixed to $(\mu, \gamma, \delta)$, `genNBPCEncode`
coincides with `polarEncode μ γ δ`. -/
theorem genNBPCEncode_const_eq_polarEncode [CommSemiring F] {n : ℕ} (μ γ δ : F)
    (u : Fin (2 ^ n) → F) :
    genNBPCEncode (NodeKernel.const μ γ δ) u = polarEncode μ γ δ u := by
  rw [genNBPCEncode_def, genNBPCMatrix_const_eq_polarGen, polarEncode_def]

/-- Simplified G-NBPC threshold condition: all kernel coefficients at levels $1 \le s < s_0$
are set to $1$. -/
def IsSimplifiedNBPC [One F] (K : NodeKernel F) (s0 : ℕ) : Prop :=
  ∀ ν s : ℕ, 1 ≤ s → s < s0 → K.μ ν s = 1 ∧ K.γ ν s = 1 ∧ K.δ ν s = 1

@[simp]
theorem isSimplifiedNBPC_iff [One F] {K : NodeKernel F} {s0 : ℕ} :
    IsSimplifiedNBPC K s0 ↔
      ∀ ν s : ℕ, 1 ≤ s → s < s0 → K.μ ν s = 1 ∧ K.γ ν s = 1 ∧ K.δ ν s = 1 := by
  unfold IsSimplifiedNBPC
  exact Iff.rfl

/-- Under `IsSimplifiedNBPC K s0`, every node $(\nu, s)$ at level $s < s_0$ has generator matrix
equal to the unscaled Arıkan Kronecker power `polarGen 1 1 1 s`. -/
theorem genNBPCMatrix_eq_binaryArikan_below_threshold [CommSemiring F]
    {K : NodeKernel F} {s0 : ℕ} (hK : IsSimplifiedNBPC K s0) (ν : ℕ) {s : ℕ} (hs : s < s0) :
    genNBPCMatrix K ν s = polarGen (1 : F) 1 1 s := by
  induction s generalizing ν with
  | zero => simp
  | succ s ih =>
    rcases (isSimplifiedNBPC_iff.mp hK) ν (s + 1) (by omega) hs with ⟨hμ, hγ, hδ⟩
    rw [genNBPCMatrix_succ, hμ, hγ, hδ, ih (2 * ν) (by omega), ih (2 * ν + 1) (by omega),
      ← polarGen_submatrix_halfSumEquiv (1 : F) 1 1 s]
    ext i j
    simp

/-- Multiplicative LLR permutation by `1` is the identity map. -/
@[simp]
theorem permMul_one_eq [GroupWithZero F] (l : F → ℝ) :
    permMul (1 : F) l = l := by
  ext θ
  simp

/-- Check-node pre-permutation `cnPrePerm 1 1` with unit kernel coefficients is the identity. -/
@[simp]
theorem cnPrePerm_one_one [Field F] (l : F → ℝ) :
    cnPrePerm (1 : F) 1 l = l := by
  ext θ
  simp

/-- For unit kernel coefficients `(1, 1, 1)`, the last row `polarLastRow 1 1 1 s` is the all-ones
vector over any commutative semiring. -/
theorem polarLastRow_one [CommSemiring F] (s : ℕ) :
    polarLastRow (1 : F) 1 1 s = fun _ ↦ 1 := by
  induction s with
  | zero =>
    ext j
    have hj : j = 0 := Fin.ext (by have h := j.isLt; simp only [pow_zero] at h; omega)
    subst hj
    simp [polarLastRow_def]
  | succ s ih =>
    ext j
    rw [polarLastRow_succ, ih]
    simp

/-- Over a field of characteristic $2$, the first column `polarInvFirstCol 1 1 1 s` of the inverse
generator matrix for unit kernel coefficients `(1, 1, 1)` is the all-ones vector. -/
theorem polarInvFirstCol_one [Field F] [CharP F 2] (s : ℕ) :
    polarInvFirstCol (1 : F) 1 1 s = fun _ ↦ 1 := by
  induction s with
  | zero =>
    ext i
    have hi : i = 0 := Fin.ext (by have h := i.isLt; simp only [pow_zero] at h; omega)
    subst hi
    simp [polarInvFirstCol_def, polarGenInv_def]
  | succ s ih =>
    ext i
    rw [polarInvFirstCol_succ, ih]
    simp [CharTwo.neg_eq]

/-- Over a field of characteristic $2$, the normalized generator matrix `normPolarGen 1 1 1 s`
equals `polarGen 1 1 1 s` without diagonal rescaling. -/
theorem normPolarGen_one_eq_polarGen [Field F] [CharP F 2] (s : ℕ) :
    normPolarGen (1 : F) 1 1 s = polarGen (1 : F) 1 1 s := by
  ext i j
  rw [normPolarGen_apply, polarInvFirstCol_one, mul_one]

/-- For unit kernel coefficients over a characteristic-$2$ field, `mRepDecode 1 1 1 s` eliminates
all pre-permutations and post-multiplications, reducing to a direct LLR column sum followed by
`hardDecision`. -/
theorem mRepDecode_binary_kernel [Field F] [Fintype F] [CharP F 2] (s : ℕ)
    (L : Fin (2 ^ s) → (F → ℝ)) :
    mRepDecode (1 : F) 1 1 s L =
      fun _ ↦ hardDecision (fun θ ↦ ∑ i : Fin (2 ^ s), L i θ) := by
  ext j
  rw [mRepDecode_def, polarInvFirstCol_one, polarLastRow_one]
  simp

/-- For unit kernel coefficients over a characteristic-$2$ field, `mSpcDecode 1 1 1 s hs`
eliminates all pre-permutations and post-multiplications, reducing directly to
`improvedNBSPCDecode`. -/
theorem mSpcDecode_binary_kernel [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (s : ℕ) (hs : 1 ≤ s) (L : Fin (2 ^ s) → (F → ℝ)) :
    mSpcDecode (1 : F) 1 1 s hs L =
      improvedNBSPCDecode
        (by have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs; omega) L := by
  ext i
  rw [mSpcDecode_def, polarInvFirstCol_one, polarLastRow_one]
  simp

/-- Main simplification theorem for G-NBPCs below threshold $s_0$ over characteristic-$2$ fields:
for every node $(\nu, s)$ with $s < s_0$, the generator matrix reduces to `polarGen 1 1 1 s`,
both `polarInvFirstCol` and `polarLastRow` are identically $1$, `normPolarGen` equals `polarGen`,
all LLR pre-permutations vanish, and `mRepDecode` reduces to unpermuted LLR summation. -/
theorem perm_elimination_below_threshold [Field F] [Fintype F] [CharP F 2]
    {K : NodeKernel F} {s0 : ℕ} (hK : IsSimplifiedNBPC K s0) (ν : ℕ) {s : ℕ} (hs : s < s0)
    (L : Fin (2 ^ s) → (F → ℝ)) :
    genNBPCMatrix K ν s = polarGen (1 : F) 1 1 s ∧
      polarInvFirstCol (1 : F) 1 1 s = (fun _ ↦ 1) ∧
      polarLastRow (1 : F) 1 1 s = (fun _ ↦ 1) ∧
      normPolarGen (1 : F) 1 1 s = polarGen (1 : F) 1 1 s ∧
      (∀ (i : Fin (2 ^ s)) (l : F → ℝ), permMul (polarInvFirstCol (1 : F) 1 1 s i) l = l) ∧
      mRepDecode (1 : F) 1 1 s L =
        fun _ ↦ hardDecision (fun θ ↦ ∑ i : Fin (2 ^ s), L i θ) := by
  refine ⟨genNBPCMatrix_eq_binaryArikan_below_threshold hK ν hs,
    polarInvFirstCol_one s, polarLastRow_one s, normPolarGen_one_eq_polarGen s, ?_,
    mRepDecode_binary_kernel s L⟩
  intro i l
  rw [polarInvFirstCol_one]
  exact permMul_one_eq l

/-- Node-kernel family for the length-$8$ ($n = 3$) G-NBPC of Figure 4 with simplification
threshold $s_0 = 2$: all four level-$1$ units have coefficients $(1, 1, 1)$, while the two
level-$2$ units and the root level-$3$ unit carry arbitrary optimized coefficients. -/
def fig4SimplifiedKernel [One F] (μ2 γ2 δ2 : Fin 2 → F) (μ3 γ3 δ3 : F) : NodeKernel F where
  μ ν s :=
    if s = 1 then 1
    else if s = 2 then μ2 ⟨ν % 2, Nat.mod_lt _ (by decide)⟩
    else μ3
  γ ν s :=
    if s = 1 then 1
    else if s = 2 then γ2 ⟨ν % 2, Nat.mod_lt _ (by decide)⟩
    else γ3
  δ ν s :=
    if s = 1 then 1
    else if s = 2 then δ2 ⟨ν % 2, Nat.mod_lt _ (by decide)⟩
    else δ3

/-- The length-$8$ G-NBPC kernel of Figure 4 satisfies `IsSimplifiedNBPC` at threshold $s_0 = 2$,
reducing every level-$1$ polarization unit to the unscaled binary kernel while retaining the
optimized coefficients at levels $s = 2, 3$. -/
theorem fig4SimplifiedKernel_properties [CommSemiring F]
    (μ2 γ2 δ2 : Fin 2 → F) (μ3 γ3 δ3 : F) :
    let K := fig4SimplifiedKernel μ2 γ2 δ2 μ3 γ3 δ3
    IsSimplifiedNBPC K 2 ∧
      (∀ ν : ℕ, genNBPCMatrix K ν 1 = arikanKernel (1 : F) 1 1) ∧
      K.γ 0 2 = γ2 0 ∧ K.γ 1 2 = γ2 1 ∧ K.γ 0 3 = γ3 := by
  intro K
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isSimplifiedNBPC_iff]
    intro ν s hs1 hs2
    have hs : s = 1 := by omega
    subst hs
    dsimp [K]
    unfold fig4SimplifiedKernel
    simp
  · intro ν
    rw [genNBPCMatrix_one]
    dsimp [K]
    unfold fig4SimplifiedKernel
    simp
  · dsimp [K]; unfold fig4SimplifiedKernel; simp
  · dsimp [K]; unfold fig4SimplifiedKernel; simp
  · dsimp [K]; unfold fig4SimplifiedKernel; simp

end GeneralizedNBPC

section LatencyAnalysis

/-- Complete unpruned binary decoding tree of height `s` rooted at node `(ν, s)` for an
information set `infoSet`, where only height-`0` leaves are classified as `.rate1` or `.rate0`
and every internal node performs full CN and VN updates. -/
def fullLNBSCFastTree {n : ℕ} (infoSet : Finset (Fin (2 ^ n))) :
    (s : ℕ) → (ν : ℕ) → FastDecTree s
  | 0, ν =>
    if h : ν < 2 ^ n then
      if (⟨ν, h⟩ : Fin (2 ^ n)) ∈ infoSet then .special .rate1 else .special .rate0
    else
      .special .rate0
  | s + 1, ν =>
    .internal (fullLNBSCFastTree infoSet s (2 * ν))
      (fullLNBSCFastTree infoSet s (2 * ν + 1))

/-- Baseline LNBSC latency theorem: the sequential SC decoding latency of the unpruned tree
`fullLNBSCFastTree infoSet s ν` of height `s` is `standardLNBSCLatency s = 4 * 2 ^ s - 4`. -/
theorem fastTreeLatency_fullLNBSCFastTree {n : ℕ} (infoSet : Finset (Fin (2 ^ n)))
    (s ν : ℕ) :
    fastTreeLatency (fullLNBSCFastTree infoSet s ν) = standardLNBSCLatency s := by
  induction s generalizing ν with
  | zero =>
    rw [standardLNBSCLatency_def]
    unfold fullLNBSCFastTree
    split_ifs <;> simp
  | succ s ih =>
    unfold fullLNBSCFastTree
    rw [fastTreeLatency_internal, ih (2 * ν), ih (2 * ν + 1),
      standardLNBSCLatency_def, standardLNBSCLatency_def]
    have hpos : 1 ≤ 2 ^ s := Nat.two_pow_pos s
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    omega

/-- Predicate characterizing an unpruned `FastDecTree` in which `.special` nodes appear exclusively
at leaf level `s = 0` as `.rate0` or `.rate1`. -/
inductive IsUnprunedFastTree : {s : ℕ} → FastDecTree s → Prop
  | leaf_rate0 : IsUnprunedFastTree (s := 0) (.special .rate0)
  | leaf_rate1 : IsUnprunedFastTree (s := 0) (.special .rate1)
  | internal {s : ℕ} {l r : FastDecTree s} :
      IsUnprunedFastTree l → IsUnprunedFastTree r → IsUnprunedFastTree (.internal l r)

/-- Every unpruned decoding tree of height `n` has latency `standardLNBSCLatency n = 4 * 2^n - 4`,
independent of the information/frozen leaf pattern. -/
theorem fastTreeLatency_eq_standard_of_isUnpruned {s : ℕ} {t : FastDecTree s}
    (ht : IsUnprunedFastTree t) :
    fastTreeLatency t = standardLNBSCLatency s := by
  induction ht with
  | leaf_rate0 => simp [standardLNBSCLatency_def]
  | leaf_rate1 => simp [standardLNBSCLatency_def]
  | @internal s l r _ _ ihl ihr =>
    rw [fastTreeLatency_internal, ihl, ihr, standardLNBSCLatency_def, standardLNBSCLatency_def]
    have hpos : 1 ≤ 2 ^ s := Nat.two_pow_pos s
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    omega

/-- Binary decoding-tree context representing a height-`n` tree with a single subtree hole at
height `s`. -/
inductive FastDecContext (s : ℕ) : ℕ → Type
  | here : FastDecContext s s
  | left {k : ℕ} (ctx : FastDecContext s k) (right : FastDecTree k) :
      FastDecContext s (k + 1)
  | right {k : ℕ} (left : FastDecTree k) (ctx : FastDecContext s k) :
      FastDecContext s (k + 1)

/-- Plug a height-`s` decoding subtree into a `FastDecContext s n`. -/
def FastDecContext.plug {s : ℕ} : {n : ℕ} → FastDecContext s n → FastDecTree s → FastDecTree n
  | _, .here, t => t
  | _, .left ctx r, t => .internal (ctx.plug t) r
  | _, .right l ctx, t => .internal l (ctx.plug t)

@[simp]
theorem FastDecContext.plug_here {s : ℕ} (t : FastDecTree s) :
    FastDecContext.here.plug t = t := by
  rfl

@[simp]
theorem FastDecContext.plug_left {s k : ℕ} (ctx : FastDecContext s k) (r : FastDecTree k)
    (t : FastDecTree s) :
    (FastDecContext.left ctx r).plug t = .internal (ctx.plug t) r := by
  rfl

@[simp]
theorem FastDecContext.plug_right {s k : ℕ} (l : FastDecTree k) (ctx : FastDecContext s k)
    (t : FastDecTree s) :
    (FastDecContext.right l ctx).plug t = .internal l (ctx.plug t) := by
  rfl

/-- Latency additivity of plugging a subtree into a `FastDecContext`. -/
theorem fastTreeLatency_plug_add {s n : ℕ} (ctx : FastDecContext s n)
    (t₁ t₂ : FastDecTree s) :
    fastTreeLatency (ctx.plug t₁) + fastTreeLatency t₂ =
      fastTreeLatency (ctx.plug t₂) + fastTreeLatency t₁ := by
  induction ctx with
  | here =>
    simp [add_comm]
  | left ctx r ih =>
    simp only [FastDecContext.plug_left, fastTreeLatency_internal]
    omega
  | right l ctx ih =>
    simp only [FastDecContext.plug_right, fastTreeLatency_internal]
    omega

/-- Subtree pruning latency-saving theorem: replacing an unpruned subtree
`fullLNBSCFastTree infoSet s ν` of height `s` inside any context `ctx` by a pruned subtree `t`
with `fastTreeLatency t ≤ standardLNBSCLatency s` reduces the total decoding latency by exactly
`standardLNBSCLatency s - fastTreeLatency t`. -/
theorem fastTreeLatency_plug_sub {m s n : ℕ} (infoSet : Finset (Fin (2 ^ m))) (ν : ℕ)
    (ctx : FastDecContext s n) {t : FastDecTree s}
    (hle : fastTreeLatency t ≤ standardLNBSCLatency s) :
    fastTreeLatency (ctx.plug t) =
      fastTreeLatency (ctx.plug (fullLNBSCFastTree infoSet s ν)) -
        (standardLNBSCLatency s - fastTreeLatency t) := by
  have hadd := fastTreeLatency_plug_add ctx t (fullLNBSCFastTree infoSet s ν)
  rw [fastTreeLatency_fullLNBSCFastTree] at hadd
  omega

/-- Strict latency reduction under subtree pruning whenever
`fastTreeLatency t < standardLNBSCLatency s`. -/
theorem fastTreeLatency_plug_lt {m s n : ℕ} (infoSet : Finset (Fin (2 ^ m))) (ν : ℕ)
    (ctx : FastDecContext s n) {t : FastDecTree s}
    (hlt : fastTreeLatency t < standardLNBSCLatency s) :
    fastTreeLatency (ctx.plug t) <
      fastTreeLatency (ctx.plug (fullLNBSCFastTree infoSet s ν)) := by
  have hadd := fastTreeLatency_plug_add ctx t (fullLNBSCFastTree infoSet s ν)
  rw [fastTreeLatency_fullLNBSCFastTree] at hadd
  omega

/-- Every dedicated special-node decoder strictly improves upon the unpruned LNBSC latency
`standardLNBSCLatency s = 4 * 2^s - 4` at its valid node levels (`1 ≤ s` for Rate-0, Rate-1,
M-REP, M-SPC, Type-I, and Rate-0-parity GM-PC; `2 ≤ s` for Type-II, Type-III, Type-IV, and
nonzero-rate GM-PC; `3 ≤ s` for Type-V; and `s' < s` for GM-REP), and satisfies the structural
identities relating Type-II to GM-REP and Type-IV to GM-PC. -/
theorem specialNodeLatency_lt_standard :
    (∀ s : ℕ, 1 ≤ s →
      specialNodeLatency .rate0 < standardLNBSCLatency s ∧
      specialNodeLatency .rate1 < standardLNBSCLatency s ∧
      specialNodeLatency .mRep < standardLNBSCLatency s ∧
      specialNodeLatency .mSpc < standardLNBSCLatency s ∧
      specialNodeLatency .typeI < standardLNBSCLatency s ∧
      ∀ pLat, specialNodeLatency (.gmPc true pLat) < standardLNBSCLatency s) ∧
    (∀ s : ℕ, 2 ≤ s →
      specialNodeLatency .typeII < standardLNBSCLatency s ∧
      specialNodeLatency .typeIII < standardLNBSCLatency s ∧
      specialNodeLatency .typeIV < standardLNBSCLatency s) ∧
    (∀ s : ℕ, 3 ≤ s → specialNodeLatency .typeV < standardLNBSCLatency s) ∧
    (∀ s s' sLat : ℕ, s' < s → sLat ≤ standardLNBSCLatency s' →
      specialNodeLatency (.gmRep sLat) < standardLNBSCLatency s) ∧
    (∀ s s' pLat : ℕ, 1 ≤ s' → s' < s → pLat ≤ standardLNBSCLatency s' →
      specialNodeLatency (.gmPc false pLat) < standardLNBSCLatency s) ∧
    specialNodeLatency .typeII = specialNodeLatency (.gmRep (specialNodeLatency .mSpc)) ∧
    specialNodeLatency .typeIV =
      specialNodeLatency (.gmPc false (specialNodeLatency .mRep)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp, by simp⟩
  · intro s hs
    have hpow : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
    simp only [specialNodeLatency_rate0, specialNodeLatency_rate1, specialNodeLatency_mRep,
      specialNodeLatency_mSpc, specialNodeLatency_typeI, specialNodeLatency_gmPc_true,
      standardLNBSCLatency_def]
    refine ⟨by omega, by omega, by omega, by omega, by omega, fun _ ↦ by omega⟩
  · intro s hs
    have hpow : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
    simp only [specialNodeLatency_typeII, specialNodeLatency_typeIII, specialNodeLatency_typeIV,
      standardLNBSCLatency_def]
    omega
  · intro s hs
    have hpow : 2 ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
    simp only [specialNodeLatency_typeV, standardLNBSCLatency_def]
    omega
  · intro s s' sLat hlt hsLat
    have hpos : 1 ≤ 2 ^ s' := Nat.two_pow_pos s'
    have hpow : 2 * 2 ^ s' ≤ 2 ^ s := by
      calc 2 * 2 ^ s' = 2 ^ (s' + 1) := (pow_succ' 2 s').symm
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hlt
    rw [specialNodeLatency_gmRep]
    rw [standardLNBSCLatency_def] at hsLat ⊢
    omega
  · intro s s' pLat hs'1 hlt hpLat
    have hpos : 2 ^ 1 ≤ 2 ^ s' := Nat.pow_le_pow_right (by omega) hs'1
    have hpow : 2 * 2 ^ s' ≤ 2 ^ s := by
      calc 2 * 2 ^ s' = 2 ^ (s' + 1) := (pow_succ' 2 s').symm
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hlt
    rw [specialNodeLatency_gmPc_false]
    rw [standardLNBSCLatency_def] at hpLat ⊢
    omega

end LatencyAnalysis

section Figure2AndWitnesses

/-- Information index set $\mathcal{I} = \{5, 6, 7, 9, 10, 11, 12, 13, 14, 15\}$ of the length-$16$
($n = 4$) binary-tree representation in Figure 2 (`binarytree-eps-converted-to.pdf`) and
Example 3. -/
def fig2InfoSet : Finset (Fin (2 ^ 4)) :=
  {5, 6, 7, 9, 10, 11, 12, 13, 14, 15}

/-- Verification of Example 3 on Figure 2: at level $s = 3$, the left child $(0, 3)$ has active set
$\mathcal{A}_{(0, 3)} = \{5, 6, 7\}$ and the right child $(1, 3)$ has frozen set
$\mathcal{A}^c_{(1, 3)} = \{0\}$. -/
theorem example3_fig2_node_sets :
    activeNodeSet fig2InfoSet 0 3 = {5, 6, 7} ∧
      frozenNodeSet fig2InfoSet 1 3 = {0} := by
  unfold fig2InfoSet
  constructor
  · ext i
    rw [mem_activeNodeSet_iff]
    fin_cases i <;> decide
  · ext i
    rw [mem_frozenNodeSet_iff]
    fin_cases i <;> decide

/-- Complete special-node classification of the Figure 2 tree at levels $s = 2$ and $s = 3$:
`(0, 2)` is Rate-0, `(1, 2)` and `(2, 2)` are M-SPC, `(3, 2)` is Rate-1, `(1, 3)` is a length-$8$
M-SPC node, and `(0, 3)` decomposes into Rate-0 left child `(0, 2)` and M-SPC right child `(1, 2)`
(Type-II active pattern `{5, 6, 7}`). -/
theorem fig2_special_nodes :
    IsRate0Node fig2InfoSet 0 2 ∧
      IsMSPCNode fig2InfoSet 1 2 ∧
      IsMSPCNode fig2InfoSet 2 2 ∧
      IsRate1Node fig2InfoSet 3 2 ∧
      IsMSPCNode fig2InfoSet 1 3 ∧
      activeNodeSet fig2InfoSet 0 3 = {5, 6, 7} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, example3_fig2_node_sets.1⟩
  · rw [isRate0Node_iff]
    unfold fig2InfoSet
    ext i
    rw [mem_activeNodeSet_iff]
    fin_cases i <;> decide
  · rw [isMSPCNode_iff]
    refine ⟨by omega, ?_⟩
    unfold fig2InfoSet
    ext i
    rw [mem_frozenNodeSet_iff]
    fin_cases i <;> decide
  · rw [isMSPCNode_iff]
    refine ⟨by omega, ?_⟩
    unfold fig2InfoSet
    ext i
    rw [mem_frozenNodeSet_iff]
    fin_cases i <;> decide
  · rw [isRate1Node_iff]
    unfold fig2InfoSet
    ext i
    rw [mem_frozenNodeSet_iff]
    fin_cases i <;> decide
  · rw [isMSPCNode_iff]
    exact ⟨by omega, example3_fig2_node_sets.2⟩

/-- Level-$2$-pruned fast-LNBSC decoding tree for Figure 2, pruning `(0, 2)` as Rate-0,
`(1, 2)` and `(2, 2)` as M-SPC, and `(3, 2)` as Rate-1. -/
def fig2PrunedTreeLevel2 : FastDecTree 4 :=
  .internal
    (.internal (.special .rate0) (.special .mSpc))
    (.internal (.special .mSpc) (.special .rate1))

/-- Maximally pruned fast-LNBSC decoding tree for Figure 2 at level $s = 3$, pruning `(0, 3)`
as a Type-II node and `(1, 3)` as a length-$8$ M-SPC node. -/
def fig2PrunedTreeLevel3 : FastDecTree 4 :=
  .internal (.special .typeII) (.special .mSpc)

/-- Exact decoding time-step comparison on Figure 2 ($N = 16$): unpruned LNBSC consumes $60$
time steps, level-$2$ pruning consumes $18$ time steps, and level-$3$ pruning consumes $11$
time steps. -/
theorem fig2_latency_comparison :
    fastTreeLatency (fullLNBSCFastTree fig2InfoSet 4 0) = 60 ∧
      fastTreeLatency fig2PrunedTreeLevel2 = 18 ∧
      fastTreeLatency fig2PrunedTreeLevel3 = 11 := by
  rw [fastTreeLatency_fullLNBSCFastTree, standardLNBSCLatency_def]
  unfold fig2PrunedTreeLevel2 fig2PrunedTreeLevel3
  simp

/-- Concrete $(16, 8)$ code `rateHalf16InfoSet` with $K = 8$ active leaves (rate $1/2$)
exhibiting simultaneous M-REP nodes `(0, 2)` and `(2, 2)` and M-SPC nodes `(1, 2)` and `(3, 2)`. -/
def rateHalf16InfoSet : Finset (Fin (2 ^ 4)) :=
  {3, 5, 6, 7, 11, 13, 14, 15}

/-- Verification that `rateHalf16InfoSet` has cardinality $8$ (rate $K / N = 8 / 16 = 1/2$)
and simultaneously contains M-REP nodes `(0, 2)` and `(2, 2)` and M-SPC nodes `(1, 2)` and
`(3, 2)`. -/
theorem rateHalf16InfoSet_nodes :
    rateHalf16InfoSet.card = 8 ∧
      IsMRepNode rateHalf16InfoSet 0 2 ∧
      IsMSPCNode rateHalf16InfoSet 1 2 ∧
      IsMRepNode rateHalf16InfoSet 2 2 ∧
      IsMSPCNode rateHalf16InfoSet 3 2 := by
  unfold rateHalf16InfoSet
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [isMRepNode_iff]; ext i; rw [mem_activeNodeSet_iff]; fin_cases i <;> decide
  · rw [isMSPCNode_iff]; refine ⟨by omega, ?_⟩
    ext i; rw [mem_frozenNodeSet_iff]; fin_cases i <;> decide
  · rw [isMRepNode_iff]; ext i; rw [mem_activeNodeSet_iff]; fin_cases i <;> decide
  · rw [isMSPCNode_iff]; refine ⟨by omega, ?_⟩
    ext i; rw [mem_frozenNodeSet_iff]; fin_cases i <;> decide

/-- Joint non-vacuity witness over $\mathbb{GF}(4)$ (`GaloisField 2 2`): there exist a primitive
root $\omega \in \mathbb{GF}(4)$ of $x^2 + x + 1 = 0$ and a nonzero valid polar input `u` for
`fig2InfoSet` such that $(\mu, \gamma, \delta) = (1, \omega, 1)$ satisfies all standing field and
kernel hypotheses (`Nat.card = 4`, `CharP = 2`, $\mu, \gamma, \delta \neq 0$, $\gamma \neq 1$),
producing a nonzero codeword at M-SPC node `(1, 2)` whose normalized codeword lies in
`TauCeti.singleParityCheckCode`. -/
theorem gf4_intended_domain_witness :
    Nat.card (GaloisField 2 2) = 4 ∧
      ∃ (ω : GaloisField 2 2) (u : Fin (2 ^ 4) → GaloisField 2 2),
        ω ^ 2 + ω + 1 = 0 ∧
        ω ≠ 0 ∧ ω ≠ 1 ∧
        IsPolarInput fig2InfoSet u ∧
        nodeCodeword (1 : GaloisField 2 2) ω 1 u 1 2 (by decide) (by decide) ≠ 0 ∧
        normNodeCodeword (1 : GaloisField 2 2) ω 1 u 1 2 (by decide) (by decide) ∈
          TauCeti.singleParityCheckCode (GaloisField 2 2) (Fin (2 ^ 2)) := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  refine ⟨hcard, ?_⟩
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  rcases (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hcard).mp hω with
    ⟨hω0, hω1⟩
  let u : Fin (2 ^ 4) → GaloisField 2 2 := fun i ↦ if i = 7 then 1 else 0
  have hu : IsPolarInput fig2InfoSet u := by
    rw [isPolarInput_iff]
    intro i hi
    have hne : i ≠ 7 := fun h ↦ hi (by subst h; unfold fig2InfoSet; decide)
    simp [u, hne]
  have hspc : IsMSPCNode fig2InfoSet 1 2 := fig2_special_nodes.2.1
  have hmem := normNodeCodeword_mem_singleParityCheckCode hu (γ := ω)
    (one_ne_zero : (1 : GaloisField 2 2) ≠ 0) (one_ne_zero : (1 : GaloisField 2 2) ≠ 0)
    (ν := 1) (s := 2) (by decide) (by decide) hspc
  have hnz : nodeCodeword (1 : GaloisField 2 2) ω 1 u 1 2 (by decide) (by decide) ≠ 0 := by
    intro hzero
    have hval := congrFun hzero 3
    rw [nodeCodeword_def, Pi.zero_apply] at hval
    have hslice : nodeInputSlice u 1 2 (by decide) (by decide) = ![0, 0, 0, 1] := by
      ext j
      fin_cases j <;> simp [nodeInputSlice_apply, u]
    rw [hslice] at hval
    simp only [Matrix.vecMul, dotProduct] at hval
    have hb1 : bitSplitEquiv 1 (3 : Fin 4) = (1, 1) :=
      Prod.ext (Fin.ext (by rw [bitSplitEquiv_fst_val]; decide))
        (Fin.ext (by rw [bitSplitEquiv_snd_val]; decide))
    have hb0 : bitSplitEquiv 0 (1 : Fin 2) = (1, 0) :=
      Prod.ext (Fin.ext (by rw [bitSplitEquiv_fst_val]; decide))
        (Fin.ext (by rw [bitSplitEquiv_snd_val]; decide))
    have hp33 : polarGen (1 : GaloisField 2 2) ω 1 2 3 3 = 1 := by
      rw [polarGen_def, kronPowFin_succ_apply, kronPowFin_succ_apply, kronPowFin_zero, hb1, hb0]
      simp
    have hval' : polarGen (1 : GaloisField 2 2) ω 1 2 3 3 = 0 := by
      simpa [Fin.sum_univ_four] using hval
    rw [hp33] at hval'
    exact one_ne_zero hval'
  exact ⟨ω, u, hω, hω0, hω1, hu, hnz, hmem⟩

/-- Every field of order $16$ contains a primitive root $\alpha$ of $f(x) = x^4 + x + 1 = 0$,
satisfying $\alpha^{15} = 1$, $\alpha^3 \neq 1$, $\alpha^5 \neq 1$, and producing a non-trivial
Section VII polarization coefficient $\gamma = \alpha^4 \notin \{0, 1\}$. -/
theorem exists_primitive_root_of_natCard_eq_sixteen {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 16) :
    ∃ α : F, α ^ 4 + α + 1 = 0 ∧ α ^ 15 = 1 ∧ α ^ 3 ≠ 1 ∧ α ^ 5 ≠ 1 ∧
      α ^ 4 ≠ 0 ∧ α ^ 4 ≠ 1 := by
  classical
  let instFT : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 16 := by simpa only [Nat.card_eq_fintype_card] using hF
  have hchar : CharP F 2 :=
    charP_of_card_eq_prime_pow (hcard.trans (by norm_num : 16 = 2 ^ 4))
  have htwo : (2 : F) = 0 := CharTwo.two_eq_zero
  let P : Polynomial F :=
    (Polynomial.X ^ 4 + Polynomial.X) *
      ((Polynomial.X ^ 4 + Polynomial.X) ^ 2 + (Polynomial.X ^ 4 + Polynomial.X) + 1)
  have hP_deg : P.natDegree = 12 := by
    dsimp [P]
    compute_degree!
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP_deg
    omega
  have hroots_lt : P.roots.toFinset.card < (Finset.univ : Finset F).card := by
    have h1 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have h2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    rw [Finset.card_univ, hcard]
    omega
  obtain ⟨α, _, hnotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hroots_lt
  have heval_ne : Polynomial.eval α P ≠ 0 := by
    intro hev
    exact hnotMem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr hev))
  have hpow16 : α ^ 16 = α := by
    have h := FiniteField.pow_card α
    rwa [hcard] at h
  have hfac : Polynomial.eval α P * (α ^ 4 + α + 1) = 0 := by
    let y : F := α ^ 4 + α
    have hev : Polynomial.eval α P = y * (y ^ 2 + y + 1) := by
      dsimp [P, y]
      simp
    have hy4 : y ^ 4 = α ^ 16 + α ^ 4 := by
      have hy2 : y ^ 2 = α ^ 8 + α ^ 2 := by
        dsimp [y]
        linear_combination α ^ 5 * htwo
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = (α ^ 8 + α ^ 2) ^ 2 := by rw [hy2]
        _ = α ^ 16 + α ^ 4 := by linear_combination α ^ 10 * htwo
    rw [hev]
    calc y * (y ^ 2 + y + 1) * (α ^ 4 + α + 1)
        = y * (y ^ 2 + y + 1) * (y + 1) := rfl
      _ = y ^ 4 + y + (2 : F) * (y ^ 3 + y ^ 2) := by ring
      _ = (α ^ 16 + α ^ 4) + (α ^ 4 + α) + 0 * (y ^ 3 + y ^ 2) := by rw [hy4, htwo]
      _ = (α + α ^ 4) + (α ^ 4 + α) := by rw [hpow16]; ring
      _ = (2 : F) * (α ^ 4 + α) := by ring
      _ = 0 := by rw [htwo, zero_mul]
  have hα : α ^ 4 + α + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left heval_ne
  have hα0 : α ≠ 0 := by
    rintro rfl
    simp at hα
  have hα15 : α ^ 15 = 1 := by
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one α hα0
  have hα3 : α ^ 3 ≠ 1 := by
    intro h3
    have h10 : (1 : F) = 0 := by linear_combination hα - α * h3 - htwo * α
    exact one_ne_zero h10
  have hα5 : α ^ 5 ≠ 1 := by
    intro h5
    have hsq : α ^ 2 + α + 1 = 0 := by linear_combination α * hα - h5
    exact hα3 (TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hsq)
  have hα4_0 : α ^ 4 ≠ 0 := pow_ne_zero 4 hα0
  have hα4_1 : α ^ 4 ≠ 1 := by
    intro h4
    apply hα0
    linear_combination hα - h4 - htwo
  exact ⟨α, hα, hα15, hα3, hα5, hα4_0, hα4_1⟩

/-- Instantiation on `GaloisField 2 4`: existence of a primitive root $\alpha \in \mathbb{GF}(16)$
of $f(x) = x^4 + x + 1 = 0$. -/
theorem exists_gf16_primitive_root :
    ∃ α : GaloisField 2 4, α ^ 4 + α + 1 = 0 ∧ α ^ 15 = 1 ∧ α ^ 3 ≠ 1 ∧ α ^ 5 ≠ 1 ∧
      α ^ 4 ≠ 0 ∧ α ^ 4 ≠ 1 :=
  exists_primitive_root_of_natCard_eq_sixteen (GaloisField.card 2 4 (by decide))

/-- Section VII simulation-field witness on `GaloisField 2 4` ($\mathbb{GF}(16)$): with primitive
root $\alpha$ of $x^4 + x + 1 = 0$ and kernel $(\mu, \gamma, \delta) = (1, \alpha^4, 1)$,
`GaloisField 2 4` has cardinality $16$ and characteristic $2$, `polarGen 1 (α ^ 4) 1 n` is
invertible for every $n$, and both fixed-kernel NBPCs and simplified G-NBPCs ($s_0 = 8$ at
$n = 10$, $N = 1024$, as in Figure 8 and Table II) are jointly inhabited with non-trivial
coefficients. -/
theorem gf16_sectionVII_witness :
    Nat.card (GaloisField 2 4) = 16 ∧
      ∃ (α : GaloisField 2 4) (K : NodeKernel (GaloisField 2 4)),
        α ^ 4 + α + 1 = 0 ∧
        α ^ 4 ≠ 0 ∧ α ^ 4 ≠ 1 ∧
        (∀ n : ℕ, IsUnit (polarGen (1 : GaloisField 2 4) (α ^ 4) 1 n)) ∧
        IsSimplifiedNBPC K 8 ∧
        K.γ 0 10 = α ^ 10 ∧ K.γ 0 9 = α ^ 11 ∧ K.γ 1 9 = α ^ 9 ∧
        (∀ ν s : ℕ, s < 8 →
          genNBPCMatrix K ν s = polarGen (1 : GaloisField 2 4) 1 1 s) := by
  refine ⟨GaloisField.card 2 4 (by decide), ?_⟩
  obtain ⟨α, hα, _, _, _, hγ0, hγ1⟩ := exists_gf16_primitive_root
  let K : NodeKernel (GaloisField 2 4) :=
    { μ := fun _ _ ↦ 1
      γ := fun ν s ↦
        if s < 8 then 1
        else if s = 10 then α ^ 10
        else if s = 9 ∧ ν = 0 then α ^ 11
        else if s = 9 then α ^ 9
        else α ^ 7
      δ := fun _ _ ↦ 1 }
  have hsimp : IsSimplifiedNBPC K 8 := by
    rw [isSimplifiedNBPC_iff]
    intro ν s _ hs8
    simp [K, hs8]
  refine ⟨α, K, hα, hγ0, hγ1,
    fun n ↦ isUnit_polarGen one_ne_zero one_ne_zero n,
    hsimp, ?_, ?_, ?_,
    fun ν s hs ↦ genNBPCMatrix_eq_binaryArikan_below_threshold hsimp ν hs⟩
  · simp [K]
  · simp [K]
  · simp [K]

end Figure2AndWitnesses

section ErrataCounterexamples

private lemma permMulMatrix_apply_permMul {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (γ θ ζ : F) :
    permMulMatrix γ θ ζ = permMul γ (fun x ↦ if x = ζ then (1 : ℝ) else 0) θ := by
  let instFT : Fintype F := Fintype.ofFinite F
  let v : F → ℝ := fun x ↦ if x = ζ then 1 else 0
  have hv := congrFun (permMulMatrix_mulVec (γ := γ) v) θ
  have hlhs : (permMulMatrix γ *ᵥ v) θ = permMulMatrix γ θ ζ := by
    simp [Matrix.mulVec, dotProduct, v]
  rw [← hlhs]
  exact hv

/-- **Errata 1 (Footnote 1 vs. Lemmas 1 and 2)**: Over the odd-characteristic non-binary field
`ZMod 3` with nonzero kernel coefficients $\mu = \gamma = \delta = 1$, both Lemma 2 and Lemma 1
fail at level $k = 1$: entry $1$ of
$\mathrm{diag}(\mathbf{g}_0^{(1)^{-1}}) \mathbf{r}_1^{(1)}$ equals $2 \neq 1 = (\gamma/\mu)^1$,
and entry $(1, 1)$ of $\overline{\mathbf{G}}_2^{\otimes 1}$ is nonzero ($2 \neq 0$) yet unequal
to $\mathsf{f}_{0, 1}^{(1)} = 1$. -/
theorem errata_footnote1_zmod3_counterexample :
    (1 : ZMod 3) ≠ 0 ∧
      (Matrix.diagonal (polarInvFirstCol (1 : ZMod 3) 1 1 1) *ᵥ
        polarLastRow (1 : ZMod 3) 1 1 1) 1 ≠ ((1 : ZMod 3) / 1) ^ 1 ∧
      normPolarGen (1 : ZMod 3) 1 1 1 1 1 ≠ 0 ∧
      normPolarGen (1 : ZMod 3) 1 1 1 1 1 ≠ facilitatorGen (1 : ZMod 3) 1 1 1 0 := by
  have hb0 : bitSplitEquiv 0 (0 : Fin 2) = (0, 0) :=
    Prod.ext (Fin.ext (by rw [bitSplitEquiv_fst_val]; decide))
      (Fin.ext (by rw [bitSplitEquiv_snd_val]; decide))
  have hb1 : bitSplitEquiv 0 (1 : Fin 2) = (1, 0) :=
    Prod.ext (Fin.ext (by rw [bitSplitEquiv_fst_val]; decide))
      (Fin.ext (by rw [bitSplitEquiv_snd_val]; decide))
  have hg1 : polarInvFirstCol (1 : ZMod 3) 1 1 1 1 = 2 := by
    rw [polarInvFirstCol_def, polarGenInv_def, kronPowFin_succ_apply, hb0, hb1, kronPowFin_zero]
    have hm1 : (-1 : ZMod 3) = 2 := by decide
    simpa using hm1
  have hp11 : polarGen (1 : ZMod 3) 1 1 1 1 1 = 1 := by
    rw [polarGen_def, kronPowFin_succ_apply, hb1, kronPowFin_zero]
    simp
  have hr1 : polarLastRow (1 : ZMod 3) 1 1 1 1 = 1 := by
    rw [polarLastRow_def]
    exact hp11
  have hn11 : normPolarGen (1 : ZMod 3) 1 1 1 1 1 = 2 := by
    rw [normPolarGen_apply, hp11, hg1, one_mul]
  have hf10 : facilitatorGen (1 : ZMod 3) 1 1 1 0 = 1 := by
    rw [facilitatorGen_col0]
    simp
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_diagonal, hg1, hr1, mul_one, div_self (by decide : (1 : ZMod 3) ≠ 0),
      one_pow]
    decide
  · rw [hn11]
    decide
  · rw [hn11, hf10]
    decide

/-- **Errata 2 (Example 1 permutation matrix indexing)**: Over any field $F$ of order $4$ with
$\alpha^2 + \alpha + 1 = 0$, indexing $F$ by $[0, 1, \alpha, \alpha^2]$ via
`TauCeti.finFourEquiv`, the active LLR permutation matrix `permMulMatrix α` equals
`[[1, 0, 0, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]]`, whereas the matrix
`[[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0]]` printed in Example 1 equals
`permMulMatrix α⁻¹`, and the two matrices are distinct. -/
theorem errata_example1_permMulMatrix_mismatch {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hF : Nat.card F = 4) {α : F} (hα : α ^ 2 + α + 1 = 0) :
    let e := TauCeti.finFourEquiv hF hα
    (permMulMatrix α).submatrix e e =
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]] ∧
    (permMulMatrix α⁻¹).submatrix e e =
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]] ∧
    (permMulMatrix α).submatrix e e ≠ (permMulMatrix α⁻¹).submatrix e e := by
  intro e
  have hmat1 : (permMulMatrix α).submatrix e e =
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]] := by
    ext i j
    rw [Matrix.submatrix_apply, permMulMatrix_apply_permMul]
    have hex : permMul α (fun x ↦ if x = e j then (1 : ℝ) else 0) (e i) =
        (![if e 0 = e j then (1 : ℝ) else 0, if e 3 = e j then 1 else 0,
           if e 1 = e j then 1 else 0, if e 2 = e j then 1 else 0] : Fin 4 → ℝ) i :=
      congrFun (gf4_example_permMul hF hα (fun x ↦ if x = e j then (1 : ℝ) else 0)).1 i
    simp only [e.injective.eq_iff] at hex
    rw [hex]
    fin_cases i <;> fin_cases j <;> simp
  have hmat2 : (permMulMatrix α⁻¹).submatrix e e =
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]] := by
    ext i j
    rw [Matrix.submatrix_apply, permMulMatrix_apply_permMul]
    have hex : permMul α⁻¹ (fun x ↦ if x = e j then (1 : ℝ) else 0) (e i) =
        (![if e 0 = e j then (1 : ℝ) else 0, if e 2 = e j then 1 else 0,
           if e 3 = e j then 1 else 0, if e 1 = e j then 1 else 0] : Fin 4 → ℝ) i :=
      congrFun (gf4_example_permMul hF hα (fun x ↦ if x = e j then (1 : ℝ) else 0)).2 i
    simp only [e.injective.eq_iff] at hex
    rw [hex]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨hmat1, hmat2, ?_⟩
  rw [hmat1, hmat2]
  intro hEq
  have h12 := congrFun (congrFun hEq 1) 2
  norm_num at h12

/-- **Errata 3 (Type-IV weight-vector block size)**: Repeating each of the $2^{s-2}$ entries of
$\mathbf{g}_0^{(s-2)^{-1}}$ along $\mathbf{1}_{N_s/4 \times 1}$ produces total length
$2^{s-2} \cdot (2^s / 4)$, which equals $4 \neq 8 = 2^3$ at $s = 3$ and matches $2^s$ (for
$s \ge 2$) if and only if $s = 4$; repeating each entry $4$ times ($\mathbf{1}_{4 \times 1}$)
yields length $2^s$ for every $s \ge 2$. -/
theorem errata_typeIV_block_length_mismatch :
    2 ^ (3 - 2) * (2 ^ 3 / 4) = 4 ∧
      2 ^ (3 - 2) * (2 ^ 3 / 4) ≠ 2 ^ 3 ∧
      (∀ s : ℕ, 2 ≤ s → (2 ^ (s - 2) * (2 ^ s / 4) = 2 ^ s ↔ s = 4)) ∧
      (∀ s : ℕ, 2 ≤ s → 2 ^ (s - 2) * 4 = 2 ^ s) := by
  have hrep : ∀ s : ℕ, 2 ≤ s → 2 ^ (s - 2) * 4 = 2 ^ s := by
    intro s hs
    calc 2 ^ (s - 2) * 4 = 2 ^ (s - 2) * 2 ^ 2 := rfl
      _ = 2 ^ (s - 2 + 2) := (pow_add 2 (s - 2) 2).symm
      _ = 2 ^ s := by congr 1; omega
  refine ⟨by decide, by decide, ?_, hrep⟩
  intro s hs
  have hdiv : 2 ^ s / 4 = 2 ^ (s - 2) := by
    rw [← hrep s hs, Nat.mul_div_cancel _ (by decide)]
  rw [hdiv, ← pow_add]
  constructor
  · intro hEq
    have hexp := Nat.pow_right_injective (by decide : 1 < 2) hEq
    omega
  · rintro rfl
    rfl

/-- **Errata 4 (Type-V level bound $s = 2$ underflow)**: At level $s = 2$ ($N_s = 2^2 = 4$),
the integer index $2^s - 5$ equals $-1 < 0$ (outside $\{0, \dots, 2^s - 1\}$), whereas
$0 \le (2 : \mathbb{Z})^s - 5$ holds if and only if $3 \le s$. -/
theorem errata_typeV_level2_underflow :
    ((2 : ℤ) ^ 2 - 5 = -1) ∧
      ¬ (0 ≤ (2 : ℤ) ^ 2 - 5) ∧
      (∀ s : ℕ, 0 ≤ (2 : ℤ) ^ s - 5 ↔ 3 ≤ s) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro s
  constructor
  · intro h
    by_contra hlt
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl | rfl <;> norm_num at h
  · intro hs
    have hpow : (8 : ℤ) ≤ (2 : ℤ) ^ s := by
      calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
        _ ≤ (2 : ℤ) ^ s := pow_le_pow_right₀ (by norm_num) hs
    omega

/-- **Errata 5 (GM-PC weight-vector block size)**: Repeating each of the $2^{s-s'}$ entries of
$\mathbf{g}_0^{(s-s')^{-1}}$ along $\mathbf{1}_{2^{s-s'} \times 1}$ produces total length
$2^{s-s'} \cdot 2^{s-s'}$, which equals $16 \neq 8 = 2^3$ at $(s, s') = (3, 1)$ and matches $2^s$
(for $s' \le s$) if and only if $2 s' = s$; repeating each entry $N_{s'} = 2^{s'}$ times
($\mathbf{1}_{N_{s'} \times 1}$) yields length $2^s$ for every $s' \le s$. -/
theorem errata_gmpc_block_length_mismatch :
    2 ^ (3 - 1) * 2 ^ (3 - 1) = 16 ∧
      2 ^ (3 - 1) * 2 ^ (3 - 1) ≠ 2 ^ 3 ∧
      (∀ s s' : ℕ, s' ≤ s → (2 ^ (s - s') * 2 ^ (s - s') = 2 ^ s ↔ 2 * s' = s)) ∧
      (∀ s s' : ℕ, s' ≤ s → 2 ^ (s - s') * 2 ^ s' = 2 ^ s) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro s s' hle
    rw [← pow_add]
    constructor
    · intro hEq
      have hexp := Nat.pow_right_injective (by decide : 1 < 2) hEq
      omega
    · intro h2
      congr 1
      omega
  · intro s s' hle
    rw [← pow_add, Nat.sub_add_cancel hle]

end ErrataCounterexamples

end Papers.arxiv_2401_07433
