module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, Evgeny Belyaev, Peter
   Trifonov, "Distributed Video Coding Based on Polar Codes", arXiv:2301.07566 (v1),
   https://arxiv.org/abs/2301.07566v1, DOI: https://doi.org/10.1109/LCOMM.2023.3237285. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PolarCode.Transform
public import PaperLib.LinearAlgebra.Matrix.MonomialPower
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.Probability.Distributions.Laplace.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Basic Distributed Video Coding Framework and Nested Slepian-Wolf Coding

Formalizes the notations, Wyner-Ziv distributed video coding (DVC) pipeline, nested parity-check
Slepian-Wolf coding framework, Laplace correlation noise model, and QCIF codec parameters from
Sections II-A, II-B (including Figure 1), and V of Grigorii Trofimiuk, Evgeny Belyaev, and Peter
Trifonov, *Distributed Video Coding Based on Polar Codes*, IEEE Communications Letters, vol. 27,
no. 3, pp. 836--840, 2023 (`arXiv:2301.07566v1`). All results use standard Lean axioms and
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source correspondence

* Section II-A (`background.tex:3-8`): `subvector`, `vecConcat`,
  `kroneckerPowerMat_arikanKernel_eq_polarTransformMatrix`, `transpose_kroneckerPowerMat`.
* Section II-B.1--II-B.2, Figure 1 (`background.tex:9-37`, `TikzWZ2.tex`): `blockCoordEquiv`,
  `extractDctBand`, `assembleDctBands`, `dctBandEquiv`, `bandLength_eq_mul_div_sixteen`,
  `Quantizer`, `quantMatrixBitDepth`, `quantizeBand`, `extractBitplane`, `reassembleBitplanes`.
* Section II-B.3 & II-B.5 (`background.tex:38-65, 74-86`):
  `stageRowEmbedding`, `stageParityCheck`, `stageDeltaMatrix`, `stageLinearCode`, `fullSyndrome`,
  `stageSyndrome`, `syndromeChunk`, `recoverBitplaneFromFullSyndrome`, `bpEarlyTerminationAt`,
  `matchesSyndromeAndCrc`, `sclCrcSelectUnique`.
* Section II-B.4 (`background.tex:66-73`): `laplacePDFReal_inv_eq`,
  `laplacePDFReal_inv_self`, `laplacePDFReal_inv_pos`, `laplacePDFReal_inv_symm`,
  `laplacePDFReal_inv_le_iff_abs_le`, `integral_laplacePDFReal_inv`,
  `integral_sub_laplaceMeasure_inv`, `variance_laplaceMeasure_inv`.
* Section V (`numeric.tex:1-10`): `qcifWidth`, `qcifHeight`,
  `qcifWidthBlocks`, `qcifHeightBlocks`, `qcifBandLength`, `experimentalSclListSize`,
  `experimentalLdpcaCrcBits`, `experimentalPolarCrcBits`, `qcif_band_length_eq`,
  `qcif_mother_polar_length`, `experimentalCodeDimension`, `experimentalCodeDimension_properties`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07566

open Matrix MeasureTheory Real Set
open scoped BigOperators Kronecker Matrix

/-! ### Section II-A: Subvectors, Vector Concatenation, and Kronecker Powers -/

section SubvectorConcat

variable {α : Type*}

/-- The subvector $u_a^b = (u_a, \dots, u_b)$ of length $b + 1 - a$ extracted from `u`. -/
def subvector {n : ℕ} (u : Fin n → α) (a b : ℕ) (h : b < n) : Fin (b + 1 - a) → α :=
  fun k => u ⟨a + k.val, by omega⟩

/-- Definitional expansion of `subvector`. -/
theorem subvector_def {n : ℕ} (u : Fin n → α) (a b : ℕ) (h : b < n) :
    subvector u a b h = fun k => u ⟨a + k.val, by omega⟩ := by rfl

/-- Evaluation of `subvector` at index `k` shifts the index by `a`. -/
@[simp, grind =]
theorem subvector_apply {n : ℕ} (u : Fin n → α) (a b : ℕ) (h : b < n) (k : Fin (b + 1 - a)) :
    subvector u a b h k = u ⟨a + k.val, by omega⟩ := by rfl

/-- Extracting $u_0^{n-1}$ for $n > 0$ recovers `u` at every coordinate. -/
theorem subvector_zero_pred_apply {n : ℕ} (u : Fin n → α) (hn : 0 < n) (k : Fin (n - 1 + 1 - 0)) :
    subvector u 0 (n - 1) (by omega) k = u ⟨k.val, by omega⟩ := by simp

/-- Extracting a single-element subvector $u_a^a$ evaluates to $u_a$. -/
theorem subvector_self_apply {n : ℕ} (u : Fin n → α) (a : ℕ) (ha : a < n)
    (k : Fin (a + 1 - a)) : subvector u a a ha k = u ⟨a, ha⟩ := by
  have hk : k.val = 0 := by omega
  simp [hk]

/-- Taking a subvector of a subvector shifts the starting offset additively. -/
theorem subvector_subvector_apply {n : ℕ} (u : Fin n → α) (a b c d : ℕ)
    (hb : b < n) (hd : d < b + 1 - a) (k : Fin (d + 1 - c)) :
    subvector (subvector u a b hb) c d hd k =
      subvector u (a + c) (a + d) (by omega) ⟨k.val, by omega⟩ := by simp [Nat.add_assoc]

/-- Concatenation $a.b$ of a length-$m$ vector `a` and a length-$n$ vector `b`. -/
def vecConcat {m n : ℕ} (a : Fin m → α) (b : Fin n → α) : Fin (m + n) → α :=
  fun i => if h : i.val < m then a ⟨i.val, h⟩ else b ⟨i.val - m, by omega⟩

/-- Definitional expansion of `vecConcat`. -/
theorem vecConcat_def {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    vecConcat a b = fun i => if h : i.val < m then a ⟨i.val, h⟩ else b ⟨i.val - m, by omega⟩ := by
  rfl

/-- Evaluation of `vecConcat` on an index $i < m$ returns $a_i$. -/
@[simp, grind =]
theorem vecConcat_left {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    (i : Fin (m + n)) (hi : i.val < m) : vecConcat a b i = a ⟨i.val, hi⟩ := by
  simp [vecConcat_def, hi]

/-- Evaluation of `vecConcat` on an index $i \ge m$ returns $b_{i - m}$. -/
@[simp, grind =]
theorem vecConcat_right {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    (i : Fin (m + n)) (hi : m ≤ i.val) : vecConcat a b i = b ⟨i.val - m, by omega⟩ := by
  have hnot : ¬ i.val < m := by omega
  simp [vecConcat_def, hnot]

/-- Extracting the prefix $(a.b)_0^{m-1}$ of a concatenation recovers `a`. -/
theorem subvector_vecConcat_left_apply {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    (hm : 0 < m) (k : Fin (m - 1 + 1 - 0)) :
    subvector (vecConcat a b) 0 (m - 1) (by omega) k = a ⟨k.val, by omega⟩ := by
  have hk : k.val < m := by omega
  simp [hk]

/-- Extracting the suffix $(a.b)_m^{m+n-1}$ of a concatenation recovers `b`. -/
theorem subvector_vecConcat_right_apply {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    (hn : 0 < n) (k : Fin (m + n - 1 + 1 - m)) :
    subvector (vecConcat a b) m (m + n - 1) (by omega) k = b ⟨k.val, by omega⟩ := by simp

/-- Splitting `u` of length $m + n$ into prefix and suffix and concatenating recovers `u`. -/
@[simp]
theorem vecConcat_split {m n : ℕ} (u : Fin (m + n) → α) :
    vecConcat (fun i : Fin m => u ⟨i.val, by omega⟩)
      (fun j : Fin n => u ⟨m + j.val, by omega⟩) = u := by
  ext i
  by_cases hi : i.val < m
  · simp [hi]
  · have hge : m ≤ i.val := by omega
    have hEq : m + (i.val - m) = i.val := by omega
    simp [hge, hEq]

end SubvectorConcat

/-- The $m$-fold Kronecker power `Matrix.kroneckerPowerMat` of Arıkan's kernel equals
`InformationTheory.polarTransformMatrix m`. -/
theorem kroneckerPowerMat_arikanKernel_eq_polarTransformMatrix (m : ℕ) :
    Matrix.kroneckerPowerMat InformationTheory.arikanKernel m =
      InformationTheory.polarTransformMatrix m := by
  induction m with
  | zero => rw [Matrix.kroneckerPowerMat_zero, InformationTheory.polarTransformMatrix_zero]
  | succ m ih =>
    rw [Matrix.kroneckerPowerMat_succ, ih]
    let e : Fin (2 ^ m) × Fin 2 ≃ Fin (2 ^ (m + 1)) := finProdFinEquiv
    have h_eq : e = InformationTheory.finProdTwoEquiv m := by
      ext ⟨i, a⟩
      change (finProdFinEquiv (i, a)).val = (InformationTheory.finProdTwoEquiv m (i, a)).val
      simp [InformationTheory.finProdTwoEquiv_apply]; omega
    change (InformationTheory.polarTransformMatrix m ⊗ₖ InformationTheory.arikanKernel).submatrix
        e.symm e.symm = InformationTheory.polarTransformMatrix (m + 1)
    rw [← InformationTheory.polarTransformMatrix_succ_submatrix_finProdTwoEquiv m, h_eq,
      Matrix.submatrix_submatrix]
    simp

/-- Transposition commutes with `Matrix.kroneckerPowerMat`: $(A^{\otimes m})^\top =
(A^\top)^{\otimes m}$. -/
theorem transpose_kroneckerPowerMat {R : Type*} [MulZeroOneClass R] {d e : ℕ}
    (A : Matrix (Fin d) (Fin e) R) (m : ℕ) :
    (Matrix.kroneckerPowerMat A m)ᵀ = Matrix.kroneckerPowerMat Aᵀ m := by
  induction m with
  | zero => ext i j; fin_cases i; fin_cases j; rfl
  | succ m ih =>
    change (Matrix.kronMat (Matrix.kroneckerPowerMat A m) A)ᵀ =
      Matrix.kronMat (Matrix.kroneckerPowerMat Aᵀ m) Aᵀ
    rw [Matrix.kronMat_def, Matrix.kronMat_def]
    ext i j
    simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, ← ih]

/-! ### Section II-B.1 & II-B.2: $4 \times 4$ Block DCT Band Decomposition and Quantization -/

/-- Flattens a 2D block coordinate $(b_x, b_y)$ into a 1D band index via `finProdFinEquiv`. -/
def blockCoordEquiv (wBlocks hBlocks : ℕ) :
    Fin wBlocks × Fin hBlocks ≃ Fin (wBlocks * hBlocks) := finProdFinEquiv

/-- Definitional expansion of `blockCoordEquiv`. -/
theorem blockCoordEquiv_def (wBlocks hBlocks : ℕ) :
    blockCoordEquiv wBlocks hBlocks = finProdFinEquiv := by rfl

section DctBands

variable {α : Type*} {wBlocks hBlocks : ℕ} (s : Fin 4 × Fin 4 ≃ Fin 16)

/-- Extracts the $\phi$-th DCT band $X^{(\phi)}$ from a frame of $4 \times 4$ DCT blocks. -/
def extractDctBand (blocks : Fin wBlocks × Fin hBlocks → Matrix (Fin 4) (Fin 4) α) (φ : Fin 16) :
    Fin (wBlocks * hBlocks) → α :=
  fun k => blocks ((blockCoordEquiv wBlocks hBlocks).symm k) (s.symm φ).1 (s.symm φ).2

/-- Definitional expansion of `extractDctBand`. -/
theorem extractDctBand_def (blocks : Fin wBlocks × Fin hBlocks → Matrix (Fin 4) (Fin 4) α)
    (φ : Fin 16) : extractDctBand s blocks φ = fun k =>
      blocks ((blockCoordEquiv wBlocks hBlocks).symm k) (s.symm φ).1 (s.symm φ).2 := by rfl

/-- Pointwise evaluation of `extractDctBand`. -/
@[simp, grind =]
theorem extractDctBand_apply (blocks : Fin wBlocks × Fin hBlocks → Matrix (Fin 4) (Fin 4) α)
    (φ : Fin 16) (k : Fin (wBlocks * hBlocks)) : extractDctBand s blocks φ k =
      blocks ((blockCoordEquiv wBlocks hBlocks).symm k) (s.symm φ).1 (s.symm φ).2 := by rfl

/-- Reassembles the 16 DCT bands into the $w_B \times h_B$ grid of $4 \times 4$ DCT blocks. -/
def assembleDctBands (bands : Fin 16 → Fin (wBlocks * hBlocks) → α) :
    Fin wBlocks × Fin hBlocks → Matrix (Fin 4) (Fin 4) α :=
  fun b => Matrix.of fun i j => bands (s (i, j)) (blockCoordEquiv wBlocks hBlocks b)

/-- Definitional expansion of `assembleDctBands`. -/
theorem assembleDctBands_def (bands : Fin 16 → Fin (wBlocks * hBlocks) → α) :
    assembleDctBands s bands =
      fun b => Matrix.of fun i j => bands (s (i, j)) (blockCoordEquiv wBlocks hBlocks b) := by rfl

/-- Pointwise evaluation of `assembleDctBands`. -/
@[simp, grind =]
theorem assembleDctBands_apply (bands : Fin 16 → Fin (wBlocks * hBlocks) → α)
    (b : Fin wBlocks × Fin hBlocks) (i j : Fin 4) :
    assembleDctBands s bands b i j =
      bands (s (i, j)) (blockCoordEquiv wBlocks hBlocks b) := by rfl

/-- Reassembling the 16 extracted DCT bands recovers the original $4 \times 4$ DCT blocks. -/
@[simp]
theorem assembleDctBands_extractDctBand
    (blocks : Fin wBlocks × Fin hBlocks → Matrix (Fin 4) (Fin 4) α) :
    assembleDctBands s (extractDctBand s blocks) = blocks := by ext b i j; simp

/-- Extracting the 16 DCT bands from a reassembled block grid recovers the original bands. -/
@[simp]
theorem extractDctBand_assembleDctBands (bands : Fin 16 → Fin (wBlocks * hBlocks) → α) :
    extractDctBand s (assembleDctBands s bands) = bands := by ext φ k; simp

/-- Bijection between a $w_B \times h_B$ grid of $4 \times 4$ DCT blocks and the 16 DCT bands. -/
def dctBandEquiv (α : Type*) (wBlocks hBlocks : ℕ) (s : Fin 4 × Fin 4 ≃ Fin 16) :
    (Fin wBlocks × Fin hBlocks → Matrix (Fin 4) (Fin 4) α) ≃
      (Fin 16 → Fin (wBlocks * hBlocks) → α) where
  toFun := extractDctBand s
  invFun := assembleDctBands s
  left_inv := assembleDctBands_extractDctBand s
  right_inv := extractDctBand_assembleDctBands s

/-- Forward application of `dctBandEquiv` is `extractDctBand`. -/
@[simp, grind =]
theorem dctBandEquiv_apply (blocks : Fin wBlocks × Fin hBlocks → Matrix (Fin 4) (Fin 4) α) :
    dctBandEquiv α wBlocks hBlocks s blocks = extractDctBand s blocks := by rfl

/-- Inverse application of `dctBandEquiv` is `assembleDctBands`. -/
@[simp, grind =]
theorem dctBandEquiv_symm_apply (bands : Fin 16 → Fin (wBlocks * hBlocks) → α) :
    (dctBandEquiv α wBlocks hBlocks s).symm bands = assembleDctBands s bands := by rfl

end DctBands

/-- For a frame of width $4 w_B$ and height $4 h_B$, the block count equals $w \cdot h / 16$. -/
theorem bandLength_eq_mul_div_sixteen (wBlocks hBlocks : ℕ) :
    (4 * wBlocks) * (4 * hBlocks) / 16 = wBlocks * hBlocks := by
  have h : (4 * wBlocks) * (4 * hBlocks) = 16 * (wBlocks * hBlocks) := by ring
  rw [h, Nat.mul_div_right _ (by decide)]

/-- An $M$-level quantizer $Q_\phi$ mapping coefficients to $\mu$-bit labels with $M \le 2^\mu$. -/
structure Quantizer (α : Type*) (μ : ℕ) where
  /-- Number of quantization levels $M_\phi$. -/
  levels : ℕ
  /-- Quantization map $Q_\phi : \alpha \to (\mathrm{Fin}(\mu) \to \mathbb{F}_2)$. -/
  quantize : α → (Fin μ → ZMod 2)
  /-- Level bound $M_\phi \le 2^{\mu_\phi}$. -/
  levels_le_two_pow : levels ≤ 2 ^ μ
  /-- The image of `quantize` has at most `levels` distinct binary labels. -/
  ncard_range_le_levels : (Set.range quantize).ncard ≤ levels

/-- A $\mu$-bit `Quantizer` produces at most $2^\mu$ distinct output binary labels. -/
theorem Quantizer.ncard_range_le_two_pow {α : Type*} {μ : ℕ} (Q : Quantizer α μ) :
    (Set.range Q.quantize).ncard ≤ 2 ^ μ := Q.ncard_range_le_levels.trans Q.levels_le_two_pow

/-- Looks up the bit-depth $\mu_\phi = \mathbf{Q}_f[i, j]$ for band $\phi = s(i, j)$. -/
def quantMatrixBitDepth (Qf : Matrix (Fin 4) (Fin 4) ℕ) (s : Fin 4 × Fin 4 ≃ Fin 16)
    (φ : Fin 16) : ℕ := Qf (s.symm φ).1 (s.symm φ).2

/-- Definitional expansion of `quantMatrixBitDepth`. -/
theorem quantMatrixBitDepth_def (Qf : Matrix (Fin 4) (Fin 4) ℕ) (s : Fin 4 × Fin 4 ≃ Fin 16)
    (φ : Fin 16) : quantMatrixBitDepth Qf s φ = Qf (s.symm φ).1 (s.symm φ).2 := by rfl

/-- Evaluating `quantMatrixBitDepth` at $\phi = s(i, j)$ returns $\mathbf{Q}_f[i, j]$. -/
@[simp, grind =]
theorem quantMatrixBitDepth_apply_scan (Qf : Matrix (Fin 4) (Fin 4) ℕ)
    (s : Fin 4 × Fin 4 ≃ Fin 16) (i j : Fin 4) :
    quantMatrixBitDepth Qf s (s (i, j)) = Qf i j := by simp [quantMatrixBitDepth_def]

/-- Coordinatewise quantization $\widehat{X}^{(\phi)}_i = Q_\phi(X^{(\phi)}_i)$ of a band. -/
def quantizeBand {α : Type*} {n μ : ℕ} (Q : Quantizer α μ) (X : Fin n → α) :
    Fin n → (Fin μ → ZMod 2) := fun i => Q.quantize (X i)

/-- Definitional expansion of `quantizeBand`. -/
theorem quantizeBand_def {α : Type*} {n μ : ℕ} (Q : Quantizer α μ) (X : Fin n → α) :
    quantizeBand Q X = fun i => Q.quantize (X i) := by rfl

/-- Pointwise evaluation of `quantizeBand`. -/
@[simp, grind =]
theorem quantizeBand_apply {α : Type*} {n μ : ℕ} (Q : Quantizer α μ) (X : Fin n → α)
    (i : Fin n) : quantizeBand Q X i = Q.quantize (X i) := by rfl

section Bitplanes

variable {n μ : ℕ}

/-- Extracts the $l$-th bitplane $b^{(l, \phi)} \in \mathbb{F}_2^n$ from a quantized band. -/
def extractBitplane (Xhat : Fin n → (Fin μ → ZMod 2)) (l : Fin μ) : Fin n → ZMod 2 :=
  fun i => Xhat i l

/-- Definitional expansion of `extractBitplane`. -/
theorem extractBitplane_def (Xhat : Fin n → (Fin μ → ZMod 2)) (l : Fin μ) :
    extractBitplane Xhat l = fun i => Xhat i l := by rfl

/-- Pointwise evaluation of `extractBitplane`. -/
@[simp, grind =]
theorem extractBitplane_apply (Xhat : Fin n → (Fin μ → ZMod 2)) (l : Fin μ) (i : Fin n) :
    extractBitplane Xhat l i = Xhat i l := by rfl

/-- Reassembles $\mu$ bitplanes back into the quantized band $\widehat{X}^{(\phi)}$. -/
def reassembleBitplanes (bitplanes : Fin μ → (Fin n → ZMod 2)) : Fin n → (Fin μ → ZMod 2) :=
  fun i l => bitplanes l i

/-- Definitional expansion of `reassembleBitplanes`. -/
theorem reassembleBitplanes_def (bitplanes : Fin μ → (Fin n → ZMod 2)) :
    reassembleBitplanes bitplanes = fun i l => bitplanes l i := by rfl

/-- Pointwise evaluation of `reassembleBitplanes`. -/
@[simp, grind =]
theorem reassembleBitplanes_apply (bitplanes : Fin μ → (Fin n → ZMod 2)) (i : Fin n) (l : Fin μ) :
    reassembleBitplanes bitplanes i l = bitplanes l i := by rfl

/-- Reassembling all extracted bitplanes recovers the quantized band $\widehat{X}^{(\phi)}$. -/
@[simp]
theorem reassembleBitplanes_extractBitplane (Xhat : Fin n → (Fin μ → ZMod 2)) :
    reassembleBitplanes (extractBitplane Xhat) = Xhat := by rfl

/-- Extracting the $l$-th bitplane from a reassembled quantized band recovers bitplane `l`. -/
@[simp]
theorem extractBitplane_reassembleBitplanes (bitplanes : Fin μ → (Fin n → ZMod 2)) (l : Fin μ) :
    extractBitplane (reassembleBitplanes bitplanes) l = bitplanes l := by rfl

end Bitplanes

/-! ### Section II-B.3 & II-B.5: Nested Parity-Check Slepian-Wolf Encoding and Decoding -/

section NestedSwc

variable {n ω : ℕ}

/-- Row-index inclusion $\mathrm{Fin}(n - k_i) \hookrightarrow \mathrm{Fin}(n)$ for the first
$n - k_i$ rows of $\mathcal{H}_{\omega - 1}$. -/
def stageRowEmbedding (k : Fin ω → ℕ) (hk : ∀ i, k i ≤ n) (i : Fin ω) :
    Fin (n - k i) ↪ Fin n where
  toFun r := ⟨r.val, by have := hk i; omega⟩
  inj' r₁ r₂ h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Evaluation of `stageRowEmbedding`. -/
@[simp, grind =]
theorem stageRowEmbedding_apply (k : Fin ω → ℕ) (hk : ∀ i, k i ≤ n) (i : Fin ω)
    (r : Fin (n - k i)) : (stageRowEmbedding k hk i r).val = r.val := by rfl

variable (H_full : Matrix (Fin n) (Fin n) (ZMod 2)) (k : Fin ω → ℕ) (hk : ∀ i, k i ≤ n)

/-- Stage-$i$ parity-check matrix $\mathcal{H}_i$ of the first $n - k_i$ rows of `H_full`. -/
def stageParityCheck (i : Fin ω) : Matrix (Fin (n - k i)) (Fin n) (ZMod 2) :=
  H_full.submatrix (stageRowEmbedding k hk i) id

/-- Definitional expansion of `stageParityCheck`. -/
theorem stageParityCheck_def (i : Fin ω) :
    stageParityCheck H_full k hk i = H_full.submatrix (stageRowEmbedding k hk i) id := by rfl

/-- Entrywise evaluation of `stageParityCheck`. -/
@[simp, grind =]
theorem stageParityCheck_apply (i : Fin ω) (r : Fin (n - k i)) (c : Fin n) :
    stageParityCheck H_full k hk i r c = H_full ⟨r.val, by have := hk i; omega⟩ c := by rfl

/-- Incremental parity-check block $D_{i, j}$ of rows $n - k_i$ through $n - k_j - 1$. -/
def stageDeltaMatrix (i j : Fin ω) (hij : k j ≤ k i) :
    Matrix (Fin (k i - k j)) (Fin n) (ZMod 2) :=
  Matrix.of fun r c => H_full ⟨n - k i + r.val, by have := hk i; omega⟩ c

/-- Definitional expansion of `stageDeltaMatrix`. -/
theorem stageDeltaMatrix_def (i j : Fin ω) (hij : k j ≤ k i) :
    stageDeltaMatrix H_full k hk i j hij =
      Matrix.of fun r c => H_full ⟨n - k i + r.val, by have := hk i; omega⟩ c := by rfl

/-- Entrywise evaluation of `stageDeltaMatrix`. -/
@[simp, grind =]
theorem stageDeltaMatrix_apply (i j : Fin ω) (hij : k j ≤ k i) (r : Fin (k i - k j)) (c : Fin n) :
    stageDeltaMatrix H_full k hk i j hij r c =
      H_full ⟨n - k i + r.val, by have := hk i; omega⟩ c := by rfl

/-- Stacking $\mathcal{H}_i$ above $D_{i, j}$ yields $\mathcal{H}_j$. -/
theorem stageParityCheck_split_row (i j : Fin ω) (hij : k j ≤ k i) (r : Fin (n - k j))
    (c : Fin n) :
    stageParityCheck H_full k hk j r c =
      if hr : r.val < n - k i then stageParityCheck H_full k hk i ⟨r.val, hr⟩ c
      else stageDeltaMatrix H_full k hk i j hij
        ⟨r.val - (n - k i), by have := hk i; omega⟩ c := by
  split_ifs with hr
  · simp
  · have hEq : n - k i + (r.val - (n - k i)) = r.val := by omega
    simp [hEq]

/-- The stage-$i$ linear code $\mathcal{C}_i = \ker(\mathcal{H}_i) \subseteq \mathbb{F}_2^n$. -/
def stageLinearCode (i : Fin ω) : TauCeti.LinearCode (ZMod 2) (Fin n) :=
  (stageParityCheck H_full k hk i).checkedBy

/-- Definitional expansion of `stageLinearCode`. -/
theorem stageLinearCode_def (i : Fin ω) :
    stageLinearCode H_full k hk i = (stageParityCheck H_full k hk i).checkedBy := by rfl

/-- A vector $x \in \mathbb{F}_2^n$ belongs to $\mathcal{C}_i$ iff $\mathcal{H}_i x^\top = 0$. -/
@[simp, grind =]
theorem mem_stageLinearCode_iff (i : Fin ω) (x : Fin n → ZMod 2) :
    x ∈ stageLinearCode H_full k hk i ↔ stageParityCheck H_full k hk i *ᵥ x = 0 := by
  rw [stageLinearCode_def, Matrix.mem_checkedBy_iff]

/-- When $k_i$ is antitone, the linear codes form a descending nested chain
$\mathcal{C}_{\omega-1} \subseteq \dots \subseteq \mathcal{C}_0$. -/
theorem stageLinearCode_antitone (h_anti : Antitone k) :
    Antitone (stageLinearCode H_full k hk) := by
  intro i j hij x hx
  rw [mem_stageLinearCode_iff] at hx ⊢
  have hkj : k j ≤ k i := h_anti hij
  ext r
  have hr : r.val < n - k j := by have := r.isLt; omega
  simpa [Matrix.mulVec, dotProduct] using congrFun hx ⟨r.val, hr⟩

/-- Linear independence of the rows of `H_full` passes to every prefix parity-check matrix. -/
theorem linearIndependent_row_stageParityCheck (hli : LinearIndependent (ZMod 2) H_full.row)
    (i : Fin ω) : LinearIndependent (ZMod 2) (stageParityCheck H_full k hk i).row :=
  hli.comp (stageRowEmbedding k hk i) (stageRowEmbedding k hk i).injective

/-- When `H_full` has linearly independent rows, $\dim_{\mathbb{F}_2} \mathcal{C}_i = k_i$. -/
@[simp]
theorem finrank_stageLinearCode (hli : LinearIndependent (ZMod 2) H_full.row) (i : Fin ω) :
    Module.finrank (ZMod 2) (stageLinearCode H_full k hk i) = k i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [stageLinearCode_def, Matrix.finrank_checkedBy]
  have hli_stage := linearIndependent_row_stageParityCheck H_full k hk hli i
  rw [hli_stage.rank_matrix, Fintype.card_fin, Fintype.card_fin]
  have hki := hk i
  omega

/-- At any stage $i$ with $k_i = 0$, the linear code $\mathcal{C}_i$ is the zero code $\{0\}$. -/
theorem stageLinearCode_eq_bot_of_eq_zero (hli : LinearIndependent (ZMod 2) H_full.row)
    (i : Fin ω) (hi : k i = 0) : stageLinearCode H_full k hk i = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Submodule.finrank_eq_zero, finrank_stageLinearCode H_full k hk hli i, hi]

/-- The full $n$-bit syndrome $h^{(b, l)} = b \mathcal{H}_{\omega - 1}^\top$. -/
def fullSyndrome (b : Fin n → ZMod 2) : Fin n → ZMod 2 := b ᵥ* H_fullᵀ

/-- Definitional expansion of `fullSyndrome`. -/
theorem fullSyndrome_def (b : Fin n → ZMod 2) : fullSyndrome H_full b = b ᵥ* H_fullᵀ := by rfl

/-- The full syndrome $b \mathcal{H}_{\omega - 1}^\top$ equals $\mathcal{H}_{\omega - 1} *ᵥ b$. -/
@[simp, grind =]
theorem fullSyndrome_eq_mulVec (b : Fin n → ZMod 2) : fullSyndrome H_full b = H_full *ᵥ b :=
  Matrix.vecMul_transpose H_full b

/-- The stage-$i$ syndrome $h_0^{n - k_i - 1} = b \mathcal{H}_i^\top$. -/
def stageSyndrome (i : Fin ω) (b : Fin n → ZMod 2) : Fin (n - k i) → ZMod 2 :=
  b ᵥ* (stageParityCheck H_full k hk i)ᵀ

/-- Definitional expansion of `stageSyndrome`. -/
theorem stageSyndrome_def (i : Fin ω) (b : Fin n → ZMod 2) :
    stageSyndrome H_full k hk i b = b ᵥ* (stageParityCheck H_full k hk i)ᵀ := by rfl

/-- The stage-$i$ syndrome $b \mathcal{H}_i^\top$ coincides with $\mathcal{H}_i *ᵥ b$. -/
@[simp, grind =]
theorem stageSyndrome_eq_mulVec (i : Fin ω) (b : Fin n → ZMod 2) :
    stageSyndrome H_full k hk i b = stageParityCheck H_full k hk i *ᵥ b :=
  Matrix.vecMul_transpose (stageParityCheck H_full k hk i) b

/-- Each coordinate $r < n - k_i$ of the stage-$i$ syndrome agrees with the full syndrome. -/
@[simp, grind =]
theorem stageSyndrome_apply (i : Fin ω) (b : Fin n → ZMod 2) (r : Fin (n - k i)) :
    stageSyndrome H_full k hk i b r = fullSyndrome H_full b ⟨r.val, by have := hk i; omega⟩ := by
  simp [Matrix.mulVec, dotProduct]

/-- For $k_i < n$, `stageSyndrome` is the prefix subvector $h_0^{n - k_i - 1}$ of
`fullSyndrome`. -/
theorem subvector_fullSyndrome_eq_stageSyndrome (i : Fin ω) (hki : k i < n)
    (b : Fin n → ZMod 2) (r : Fin (n - k i - 1 + 1 - 0)) :
    subvector (fullSyndrome H_full b) 0 (n - k i - 1) (by omega) r =
      stageSyndrome H_full k hk i b ⟨r.val, by omega⟩ := by simp

/-- Incremental syndrome chunk $b D_{i, j}^\top$ sent when advancing from stage `i` to `j`. -/
def syndromeChunk (i j : Fin ω) (hij : k j ≤ k i) (b : Fin n → ZMod 2) :
    Fin (k i - k j) → ZMod 2 := b ᵥ* (stageDeltaMatrix H_full k hk i j hij)ᵀ

/-- Definitional expansion of `syndromeChunk`. -/
theorem syndromeChunk_def (i j : Fin ω) (hij : k j ≤ k i) (b : Fin n → ZMod 2) :
    syndromeChunk H_full k hk i j hij b = b ᵥ* (stageDeltaMatrix H_full k hk i j hij)ᵀ := by rfl

/-- Coordinate `r` of `syndromeChunk` equals coordinate $n - k_i + r$ of `fullSyndrome`. -/
@[simp, grind =]
theorem syndromeChunk_apply (i j : Fin ω) (hij : k j ≤ k i) (b : Fin n → ZMod 2)
    (r : Fin (k i - k j)) :
    syndromeChunk H_full k hk i j hij b r =
      fullSyndrome H_full b ⟨n - k i + r.val, by have := hk i; omega⟩ := by
  rw [syndromeChunk_def, Matrix.vecMul_transpose, fullSyndrome_eq_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- A candidate `v` satisfies the stage-$i$ syndrome equation iff $v - b \in \mathcal{C}_i$. -/
theorem stageSyndrome_eq_iff_sub_mem_stageLinearCode (i : Fin ω) (v b : Fin n → ZMod 2) :
    v ᵥ* (stageParityCheck H_full k hk i)ᵀ = stageSyndrome H_full k hk i b ↔
      v - b ∈ stageLinearCode H_full k hk i := by
  rw [mem_stageLinearCode_iff, stageSyndrome_eq_mulVec,
    Matrix.vecMul_transpose, Matrix.mulVec_sub, sub_eq_zero]

/-- Final-stage bitplane recovery $h_0^{n-1} (\mathcal{H}_{\omega - 1}^\top)^{-1}$. -/
def recoverBitplaneFromFullSyndrome (h : Fin n → ZMod 2) : Fin n → ZMod 2 := h ᵥ* (H_fullᵀ)⁻¹

/-- Definitional expansion of `recoverBitplaneFromFullSyndrome`. -/
theorem recoverBitplaneFromFullSyndrome_def (h : Fin n → ZMod 2) :
    recoverBitplaneFromFullSyndrome H_full h = h ᵥ* (H_fullᵀ)⁻¹ := by rfl

/-- When `H_full` is invertible, multiplying `fullSyndrome` by `(H_fullᵀ)⁻¹` recovers `b`. -/
theorem recoverBitplaneFromFullSyndrome_fullSyndrome (hUnit : IsUnit H_full.det)
    (b : Fin n → ZMod 2) :
    recoverBitplaneFromFullSyndrome H_full (fullSyndrome H_full b) = b := by
  have hUnitT : IsUnit H_fullᵀ.det := by simpa [Matrix.det_transpose] using hUnit
  rw [recoverBitplaneFromFullSyndrome_def, fullSyndrome_def, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ hUnitT, Matrix.vecMul_one]

end NestedSwc

section DecoderPredicates

variable {n t : ℕ} {ρ : Type*} (Hi : Matrix ρ (Fin n) (ZMod 2))

/-- BP early-termination: 5 consecutive iterations agree on a wrong-syndrome decision. -/
def bpEarlyTerminationAt (syndrome : ρ → ZMod 2) (hardDecision : ℕ → (Fin n → ZMod 2))
    (t : ℕ) : Prop :=
  (∀ m : Fin 5, hardDecision (t + m.val) = hardDecision t) ∧ hardDecision t ᵥ* Hiᵀ ≠ syndrome

/-- Definitional expansion of `bpEarlyTerminationAt`. -/
theorem bpEarlyTerminationAt_def (syndrome : ρ → ZMod 2) (hardDecision : ℕ → (Fin n → ZMod 2))
    (t : ℕ) : bpEarlyTerminationAt Hi syndrome hardDecision t ↔
      (∀ m : Fin 5, hardDecision (t + m.val) = hardDecision t) ∧
        hardDecision t ᵥ* Hiᵀ ≠ syndrome := Iff.rfl

/-- If BP early termination triggers at `t`, all 5 consecutive decisions violate the syndrome. -/
theorem bpEarlyTerminationAt_syndrome_ne (syndrome : ρ → ZMod 2)
    (hardDecision : ℕ → (Fin n → ZMod 2)) (t : ℕ)
    (hTerm : bpEarlyTerminationAt Hi syndrome hardDecision t) (m : Fin 5) :
    hardDecision (t + m.val) ᵥ* Hiᵀ ≠ syndrome := by rw [hTerm.1 m]; exact hTerm.2

/-- Predicate stating that `v` matches both the target syndrome coset and the $t$-bit CRC. -/
def matchesSyndromeAndCrc (crc : (Fin n → ZMod 2) → (Fin t → ZMod 2))
    (targetSyndrome : ρ → ZMod 2) (targetCrc : Fin t → ZMod 2) (v : Fin n → ZMod 2) : Prop :=
  v ᵥ* Hiᵀ = targetSyndrome ∧ crc v = targetCrc

/-- Definitional expansion of `matchesSyndromeAndCrc`. -/
@[simp, grind =]
theorem matchesSyndromeAndCrc_iff (crc : (Fin n → ZMod 2) → (Fin t → ZMod 2))
    (targetSyndrome : ρ → ZMod 2) (targetCrc : Fin t → ZMod 2) (v : Fin n → ZMod 2) :
    matchesSyndromeAndCrc Hi crc targetSyndrome targetCrc v ↔
      v ᵥ* Hiᵀ = targetSyndrome ∧ crc v = targetCrc := Iff.rfl

/-- The true bitplane `b` always satisfies `matchesSyndromeAndCrc` for its own syndrome/CRC. -/
theorem matchesSyndromeAndCrc_self (crc : (Fin n → ZMod 2) → (Fin t → ZMod 2))
    (b : Fin n → ZMod 2) : matchesSyndromeAndCrc Hi crc (b ᵥ* Hiᵀ) (crc b) b := ⟨rfl, rfl⟩

/-- In SCL decoding with list `S` and $t$-bit CRC, if `b ∈ S` has no CRC collision in `S`, then
`b` is the unique candidate in `S` matching both syndrome and CRC. -/
theorem sclCrcSelectUnique (crc : (Fin n → ZMod 2) → (Fin t → ZMod 2))
    (S : Finset (Fin n → ZMod 2)) (b : Fin n → ZMod 2) (hb : b ∈ S)
    (hNoCollision : ∀ v ∈ S, crc v = crc b → v = b) :
    ∃! v, v ∈ S ∧ matchesSyndromeAndCrc Hi crc (b ᵥ* Hiᵀ) (crc b) v :=
  ⟨b, ⟨hb, matchesSyndromeAndCrc_self Hi crc b⟩, fun v ⟨hvS, _, hCrc⟩ => hNoCollision v hvS hCrc⟩

end DecoderPredicates

/-! ### Section II-B.4: Side Information Laplace Correlation Noise Model -/

/-- Canonical Laplace density `laplacePDFReal s α⁻¹` at rate $\alpha > 0$ (scale $\alpha^{-1}$)
equals $\frac{\alpha}{2} e^{-\alpha |x - s|}$. -/
theorem laplacePDFReal_inv_eq {α : ℝ} (hα : 0 < α) (s x : ℝ) :
    TauCeti.Probability.laplacePDFReal s α⁻¹ x = (α / 2) * Real.exp (-α * |x - s|) := by
  rw [TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hα)]
  congr 1
  · rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  · congr 1; rw [div_inv_eq_mul]; ring

/-- At $x = s$, the Laplace density with rate $\alpha > 0$ equals $\alpha / 2$. -/
theorem laplacePDFReal_inv_self {α : ℝ} (hα : 0 < α) (s : ℝ) :
    TauCeti.Probability.laplacePDFReal s α⁻¹ s = α / 2 := by rw [laplacePDFReal_inv_eq hα]; simp

/-- The Laplace density with rate $\alpha > 0$ is strictly positive everywhere. -/
theorem laplacePDFReal_inv_pos {α : ℝ} (hα : 0 < α) (s x : ℝ) :
    0 < TauCeti.Probability.laplacePDFReal s α⁻¹ x :=
  TauCeti.Probability.laplacePDFReal_pos (inv_pos.mpr hα) s x

/-- The Laplace correlation noise density is symmetric around the side-information value `s`. -/
theorem laplacePDFReal_inv_symm (α s u : ℝ) :
    TauCeti.Probability.laplacePDFReal s α⁻¹ (s - u) =
      TauCeti.Probability.laplacePDFReal s α⁻¹ (s + u) := by
  by_cases hα : 0 < α
  · simp [laplacePDFReal_inv_eq hα, abs_neg]
  · simp [TauCeti.Probability.laplacePDFReal_of_nonpos (inv_nonpos.mpr (le_of_not_gt hα))]

/-- For $\alpha > 0$, the Laplace density is decreasing in the distance $|x - s|$ from `s`. -/
theorem laplacePDFReal_inv_le_iff_abs_le {α : ℝ} (hα : 0 < α) (s x₁ x₂ : ℝ) :
    TauCeti.Probability.laplacePDFReal s α⁻¹ x₂ ≤
        TauCeti.Probability.laplacePDFReal s α⁻¹ x₁ ↔ |x₁ - s| ≤ |x₂ - s| := by
  rw [laplacePDFReal_inv_eq hα, laplacePDFReal_inv_eq hα,
    mul_le_mul_iff_right₀ (by linarith : 0 < α / 2), Real.exp_le_exp]
  constructor <;> intro h <;> nlinarith

/-- The Laplace correlation noise density integrates to $1$ over $\mathbb{R}$ for $\alpha > 0$. -/
theorem integral_laplacePDFReal_inv {α : ℝ} (hα : 0 < α) (s : ℝ) :
    (∫ x : ℝ, TauCeti.Probability.laplacePDFReal s α⁻¹ x) = 1 :=
  TauCeti.Probability.integral_laplacePDFReal (inv_pos.mpr hα) s

/-- The Laplace correlation noise $V = X - S$ has mean $0$ under `laplaceMeasure s α⁻¹`. -/
theorem integral_sub_laplaceMeasure_inv (α s : ℝ) :
    (∫ x : ℝ, (x - s) ∂TauCeti.Probability.laplaceMeasure s α⁻¹) = 0 :=
  TauCeti.Probability.integral_sub_const_laplaceMeasure s

/-- Under `laplaceMeasure s α⁻¹` with rate $\alpha > 0$, the variance is $2 / \alpha^2$. -/
theorem variance_laplaceMeasure_inv {α : ℝ} (hα : 0 < α) (s : ℝ) :
    ProbabilityTheory.variance id (TauCeti.Probability.laplaceMeasure s α⁻¹) = 2 / α ^ 2 := by
  rw [TauCeti.Probability.variance_id_laplaceMeasure (inv_pos.mpr hα) s, inv_pow, div_eq_mul_inv]

/-! ### Section V: Experimental QCIF Video and Nested Polar/LDPCA Codec Parameters -/

/-- QCIF video frame width $w = 176$ pixels. -/
def qcifWidth : ℕ := 176
/-- QCIF video frame height $h = 144$ pixels. -/
def qcifHeight : ℕ := 144
/-- Number of horizontal $4 \times 4$ DCT blocks in a QCIF frame ($176 / 4 = 44$). -/
def qcifWidthBlocks : ℕ := 44
/-- Number of vertical $4 \times 4$ DCT blocks in a QCIF frame ($144 / 4 = 36$). -/
def qcifHeightBlocks : ℕ := 36
/-- Slepian-Wolf codeword and DCT band length $n = 1584$ for a $176 \times 144$ QCIF frame. -/
def qcifBandLength : ℕ := 1584
/-- Slepian-Wolf SCL decoder list size $L = 32$. -/
def experimentalSclListSize : ℕ := 32
/-- $12$-bit CRC length used for LDPCA Slepian-Wolf feedback decoding. -/
def experimentalLdpcaCrcBits : ℕ := 12
/-- $28$-bit CRC length used for shortened polar SCL decoding. -/
def experimentalPolarCrcBits : ℕ := 28

/-- A $176 \times 144$ QCIF frame decomposes into $44 \times 36 = 1584$ blocks of size
$4 \times 4$, yielding DCT bands of length $n = 176 \cdot 144 / 16 = 1584$. -/
theorem qcif_band_length_eq :
    qcifWidth = 4 * qcifWidthBlocks ∧ qcifHeight = 4 * qcifHeightBlocks ∧
      qcifWidthBlocks * qcifHeightBlocks = qcifBandLength ∧
      qcifWidth * qcifHeight / 16 = qcifBandLength := by decide

/-- For $n = 1584$, the mother polar code exponent is $m = \lceil \log_2 1584 \rceil = 11$ and
the mother polar code length is $N = 2^{11} = 2048$. -/
theorem qcif_mother_polar_length :
    Nat.clog 2 qcifBandLength = 11 ∧ 2 ^ Nat.clog 2 qcifBandLength = 2048 := by decide

/-- The 65-term arithmetic progression of experimental nested code dimensions
$k_i = 1536 - 24 i$ for $i \in \mathrm{Fin}(65)$, listing $1536, 1512, \dots, 48, 24, 0$ in steps
of $24$. Note that $1584 / 24 = 66$, while the listed progression starting at $1536$ down to $0$
in steps of $24$ has $65$ strictly decreasing dimensions (avoiding `ℕ`-subtraction underflow). -/
def experimentalCodeDimension (i : Fin 65) : ℕ := 1536 - 24 * i.val

/-- Definitional expansion of `experimentalCodeDimension`. -/
theorem experimentalCodeDimension_def (i : Fin 65) :
    experimentalCodeDimension i = 1536 - 24 * i.val := by rfl

/-- The experimental code dimension sequence starts at $1536$, ends at $0$, is bounded by
`qcifBandLength` ($1584$), and is strictly decreasing (`StrictAnti`). -/
theorem experimentalCodeDimension_properties :
    experimentalCodeDimension ⟨0, by decide⟩ = 1536 ∧
      experimentalCodeDimension ⟨64, by decide⟩ = 0 ∧
      (∀ i : Fin 65, experimentalCodeDimension i ≤ qcifBandLength) ∧
      StrictAnti experimentalCodeDimension := by
  refine ⟨rfl, rfl, fun i => ?_, fun i j hij => ?_⟩
  · simp only [experimentalCodeDimension_def, qcifBandLength]; omega
  · simp only [experimentalCodeDimension_def]; have := j.isLt; have : i.val < j.val := hij; omega

end Papers.arxiv_2301_07566
