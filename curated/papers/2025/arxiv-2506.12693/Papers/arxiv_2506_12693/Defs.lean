module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Xi Chen, Shirin Jalali,
   "Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework",
   arXiv:2506.12693 (v1), https://arxiv.org/abs/2506.12693v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lossy Compression Codes and Compression-Based Maximum Likelihood Denoisers

This module formalizes the foundational definitions and deterministic projection inequalities of
Section 3 and Appendix A of Ali Zafari, Xi Chen, and Shirin Jalali,
*Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework*
(`arXiv:2506.12693v1`), proved under standard Lean axioms:

1. **Per-symbol mean squared error** (`perSymbolMSE`) on the canonical Euclidean signal space
   `EuclideanSpace ℝ (Fin n)`.
2. **Lossy compression codes** (`LossyCompressionCode`) operating at rate $R$ and worst-case
   per-symbol MSE distortion $\delta$ over a signal class $\mathcal{Q} \subseteq \mathbb{R}^n$,
   together with their codebook (`LossyCompressionCode.codebook`), integer-bit-rate constructors
   (`LossyCompressionCode.ofBitRate`, `LossyCompressionCode.ofRestrictedBitRate`), and
   nearest-codeword projection (`LossyCompressionCode.nearestCodeword`).
3. **Compression-based maximum likelihood denoisers** (`nllLoss`) and their three specializations:
   - Additive white Gaussian noise (AWGN) nearest-codeword denoiser (`awgnLoss`, `IsAWGNDenoiser`,
     `LossyCompressionCode.awgnDenoiser`, `gaussianCondDensity`, `nllLoss_gaussianCondDensity`);
   - Poisson maximum likelihood denoiser (`poissonMLLoss`, `IsPoissonMLDenoiser`,
     `LossyCompressionCode.poissonMLDenoiser`, `nllLoss_poissonPMF`);
   - Poisson normalized squared-error surrogate denoiser (`poissonMSELoss`, `IsPoissonMSEDenoiser`,
     `LossyCompressionCode.poissonMSEDenoiser`).
4. **Box-constrained signal predicates and deterministic inequalities** (`InOpenBox`,
   `norm_sub_sq_le_of_inOpenBox`, `norm_sub_sq_sub_two_mul_inner_le`,
   `norm_sub_sq_le_of_norm_sub_sq_le`, `norm_le_of_sq_le_quad`, `norm_le_of_sq_le_symm`).

## Main declarations

* `Papers.arxiv_2506_12693.perSymbolMSE`: per-symbol mean squared error
  $\frac{1}{n} \|x - y\|_2^2$ on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2506_12693.LossyCompressionCode`: a lossy compression code for a signal class
  $Q \subseteq \mathbb{R}^n$ operating at rate $R \ge 0$ and per-symbol distortion $\delta \ge 0$.
* `Papers.arxiv_2506_12693.LossyCompressionCode.codebook`,
  `Papers.arxiv_2506_12693.LossyCompressionCode.ofBitRate`,
  `Papers.arxiv_2506_12693.LossyCompressionCode.ofRestrictedBitRate`,
  `Papers.arxiv_2506_12693.LossyCompressionCode.nearestCodeword`: codebook, bit-rate
  constructors, and nearest-codeword oracle projection
  $\tilde{x} \in \arg\min_{c \in \mathcal{C}} \|x - c\|_2^2$.
* `Papers.arxiv_2506_12693.nllLoss`, `Papers.arxiv_2506_12693.awgnLoss`,
  `Papers.arxiv_2506_12693.IsAWGNDenoiser`,
  `Papers.arxiv_2506_12693.LossyCompressionCode.awgnDenoiser`,
  `Papers.arxiv_2506_12693.gaussianCondDensity`,
  `Papers.arxiv_2506_12693.nllLoss_gaussianCondDensity`,
  `Papers.arxiv_2506_12693.nllLoss_gaussianCondDensity_le_iff`: general negative log-likelihood
  objective and AWGN compression-based ML denoiser.
* `Papers.arxiv_2506_12693.poissonMLLoss`, `Papers.arxiv_2506_12693.IsPoissonMLDenoiser`,
  `Papers.arxiv_2506_12693.LossyCompressionCode.poissonMLDenoiser`,
  `Papers.arxiv_2506_12693.nllLoss_poissonPMF`: Poisson compression-based ML denoiser and
  negative log-likelihood decomposition.
* `Papers.arxiv_2506_12693.poissonMSELoss`, `Papers.arxiv_2506_12693.IsPoissonMSEDenoiser`,
  `Papers.arxiv_2506_12693.LossyCompressionCode.poissonMSEDenoiser`: Poisson normalized
  squared-error compression-based denoiser.
* `Papers.arxiv_2506_12693.InOpenBox`,
  `Papers.arxiv_2506_12693.abs_sub_lt_of_inOpenBox`,
  `Papers.arxiv_2506_12693.norm_sub_sq_le_of_inOpenBox`: open-box coordinate bounds.
* `Papers.arxiv_2506_12693.norm_sub_sq_sub_two_mul_inner_le`,
  `Papers.arxiv_2506_12693.norm_sub_sq_le_of_norm_sub_sq_le`,
  `Papers.arxiv_2506_12693.norm_le_of_sq_le_quad`,
  `Papers.arxiv_2506_12693.norm_le_of_sq_le_symm`: deterministic projection and quadratic
  completion-of-square inequalities.

## Source correspondence

* Section 3 (`sec:compression-denoising`, `main.tex` lines 248–256):
  `perSymbolMSE`, `LossyCompressionCode`, `LossyCompressionCode.codebook`,
  `LossyCompressionCode.ofBitRate`, `LossyCompressionCode.ofRestrictedBitRate`,
  `LossyCompressionCode.nearestCodeword`.
* Section 3 (`sec:compression-denoising`, `main.tex` line 262 and `eq:comp-denoiser-awgn`,
  `eq:ML-Poiss`, `eq:Poisson-MSE`, lines 259–283):
  `nllLoss`, `awgnLoss`, `IsAWGNDenoiser`, `LossyCompressionCode.awgnDenoiser`, `poissonMLLoss`,
  `IsPoissonMLDenoiser`, `LossyCompressionCode.poissonMLDenoiser`, `poissonMSELoss`,
  `IsPoissonMSEDenoiser`, `LossyCompressionCode.poissonMSEDenoiser`.
* Appendix A.2 (`sec:additive-noise-recovery`, `eq:error-bound-gaussian`, `eq:error-bound-whp`,
  `eq:bound-thm1-final`, `main.tex` lines 968–1007) and Appendix A.5 (`main.tex` lines 1331–1342):
  `norm_sub_sq_sub_two_mul_inner_le`, `norm_sub_sq_le_of_norm_sub_sq_le`,
  `norm_le_of_sq_le_quad`, `norm_le_of_sq_le_symm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_12693

open scoped InnerProductSpace Nat

noncomputable section

/-! ### 1. Canonical Euclidean signal carrier and per-symbol MSE -/

/-- Per-symbol mean squared error $\frac{1}{n} \|x - y\|_2^2$ between two $n$-dimensional signals
$x, y \in \mathbb{R}^n$. -/
def perSymbolMSE (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (n : ℝ)) * ‖x - y‖ ^ 2

/-- Definitional expansion of `perSymbolMSE`. -/
theorem perSymbolMSE_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    perSymbolMSE n x y = (1 / (n : ℝ)) * ‖x - y‖ ^ 2 :=
  rfl

/-- The per-symbol MSE between a signal and itself is zero. -/
@[simp, grind =]
theorem perSymbolMSE_self (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    perSymbolMSE n x x = 0 := by
  simp [perSymbolMSE]

/-- Per-symbol MSE is non-negative. -/
theorem perSymbolMSE_nonneg (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ perSymbolMSE n x y := by
  unfold perSymbolMSE
  positivity

/-- Per-symbol MSE is symmetric in its two signal arguments. -/
theorem perSymbolMSE_comm (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    perSymbolMSE n x y = perSymbolMSE n y x := by
  simp only [perSymbolMSE, norm_sub_rev]

/-- For positive dimension $n > 0$, the squared Euclidean distance equals $n$ times the per-symbol
mean squared error. -/
theorem norm_sub_sq_eq_mul_perSymbolMSE {n : ℕ} (hn : 0 < n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - y‖ ^ 2 = (n : ℝ) * perSymbolMSE n x y := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold perSymbolMSE
  field_simp [hn']

/-- In `EuclideanSpace ℝ (Fin n)`, the squared Euclidean norm equals the sum of squared
coordinates. -/
theorem norm_sq_eq_sum (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖x.ofLp i‖)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- In `EuclideanSpace ℝ (Fin n)`, the squared Euclidean distance equals the sum of squared
coordinate differences. -/
theorem norm_sub_sq_eq_sum (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - y‖ ^ 2 = ∑ i : Fin n, (x i - y i) ^ 2 :=
  norm_sq_eq_sum n (x - y)

/-! ### 2. Lossy compression code -/

/-- A lossy compression code for a signal class $Q \subseteq \mathbb{R}^n$, consisting of a finite
nonempty index type, an encoder `encode`, a decoder `decode`, a rate $R \ge 0$ bounding the
codebook cardinality by $|\mathrm{Index}| \le 2^R$, and a worst-case per-symbol MSE distortion
bound $\delta \ge 0$ satisfying $\|x - \mathrm{decode}(\mathrm{encode}(x))\|_2^2 \le n \delta$ for
all $x \in Q$. -/
structure LossyCompressionCode (n : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The finite index alphabet of the compression code. -/
  Index : Type
  /-- Finiteness instance on the codeword index type. -/
  [fintypeIndex : Fintype Index]
  /-- Nonemptiness instance on the codeword index type. -/
  [nonemptyIndex : Nonempty Index]
  /-- Encoder mapping signals in $\mathbb{R}^n$ to codeword indices. -/
  encode : EuclideanSpace ℝ (Fin n) → Index
  /-- Decoder mapping codeword indices to reconstructed signals in $\mathbb{R}^n$. -/
  decode : Index → EuclideanSpace ℝ (Fin n)
  /-- Compression rate $R$ (in bits per signal block). -/
  rate : ℝ
  /-- Worst-case per-symbol mean squared error distortion $\delta$ on $Q$. -/
  distortion : ℝ
  /-- Non-negativity of the compression rate $R \ge 0$. -/
  rate_nonneg : 0 ≤ rate
  /-- Non-negativity of the distortion parameter $\delta \ge 0$. -/
  distortion_nonneg : 0 ≤ distortion
  /-- Cardinality bound on the index set: $|\mathrm{Index}| \le 2^R$. -/
  card_le : (Fintype.card Index : ℝ) ≤ (2 : ℝ) ^ rate
  /-- Worst-case squared Euclidean distortion bound over the signal class $Q$. -/
  mse_bound : ∀ x ∈ Q, ‖x - decode (encode x)‖ ^ 2 ≤ (n : ℝ) * distortion

attribute [instance] LossyCompressionCode.fintypeIndex LossyCompressionCode.nonemptyIndex

namespace LossyCompressionCode

variable {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}

/-- The codebook $\mathcal{C} = \{\mathrm{decode}(i) : i \in \mathrm{Index}\} \subseteq
\mathbb{R}^n$ of reconstructions produced by the decoder of a lossy compression code. -/
def codebook (C : LossyCompressionCode n Q) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range C.decode

/-- Definitional expansion of `LossyCompressionCode.codebook`. -/
theorem codebook_def (C : LossyCompressionCode n Q) :
    C.codebook = Set.range C.decode :=
  rfl

/-- A vector belongs to the codebook if and only if it is in the range of `decode`. -/
@[simp, grind =]
theorem mem_codebook_iff (C : LossyCompressionCode n Q)
    {c : EuclideanSpace ℝ (Fin n)} :
    c ∈ C.codebook ↔ ∃ i : C.Index, C.decode i = c :=
  Iff.rfl

/-- Every decoded index belongs to the codebook. -/
theorem decode_mem_codebook (C : LossyCompressionCode n Q) (i : C.Index) :
    C.decode i ∈ C.codebook :=
  ⟨i, rfl⟩

/-- The reconstruction `C.decode (C.encode x)` of any signal belongs to the codebook. -/
theorem decode_encode_mem_codebook (C : LossyCompressionCode n Q)
    (x : EuclideanSpace ℝ (Fin n)) :
    C.decode (C.encode x) ∈ C.codebook :=
  C.decode_mem_codebook (C.encode x)

/-- The codebook of a lossy compression code is nonempty. -/
theorem codebook_nonempty (C : LossyCompressionCode n Q) :
    C.codebook.Nonempty :=
  Set.range_nonempty C.decode

/-- For any signal $x \in Q$, the Euclidean reconstruction error satisfies
$\|x - \mathrm{decode}(\mathrm{encode}(x))\|_2 \le \sqrt{n \delta}$. -/
theorem norm_sub_decode_encode_le (C : LossyCompressionCode n Q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) :
    ‖x - C.decode (C.encode x)‖ ≤ Real.sqrt ((n : ℝ) * C.distortion) := by
  rw [← Real.sqrt_sq (norm_nonneg (x - C.decode (C.encode x)))]
  exact Real.sqrt_le_sqrt (C.mse_bound x hx)

/-- For $n > 0$ and any signal $x \in Q$, the root-mean-square reconstruction error satisfies
$\frac{1}{\sqrt{n}} \|x - \mathrm{decode}(\mathrm{encode}(x))\|_2 \le \sqrt{\delta}$. -/
theorem div_sqrt_norm_sub_decode_encode_le (C : LossyCompressionCode n Q)
    (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) :
    (1 / Real.sqrt (n : ℝ)) * ‖x - C.decode (C.encode x)‖ ≤ Real.sqrt C.distortion := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hbound := C.norm_sub_decode_encode_le hx
  rw [Real.sqrt_mul hn_pos.le] at hbound
  calc
    (1 / Real.sqrt (n : ℝ)) * ‖x - C.decode (C.encode x)‖
      ≤ (1 / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt C.distortion) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = Real.sqrt C.distortion := by
        field_simp [hsqrt_pos.ne']

/-- For $n > 0$ and any signal $x \in Q$, the per-symbol MSE of the code reconstruction is at most
$\delta$. -/
theorem perSymbolMSE_decode_encode_le (C : LossyCompressionCode n Q)
    (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) :
    perSymbolMSE n x (C.decode (C.encode x)) ≤ C.distortion := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold perSymbolMSE
  calc
    (1 / (n : ℝ)) * ‖x - C.decode (C.encode x)‖ ^ 2
      ≤ (1 / (n : ℝ)) * ((n : ℝ) * C.distortion) :=
        mul_le_mul_of_nonneg_left (C.mse_bound x hx) (by positivity)
    _ = C.distortion := by
        field_simp [hn_pos.ne']

/-- Constructor for a lossy compression code from an integer bit-rate encoder
$f : \mathbb{R}^n \to \mathrm{Fin}(2^R)$ and decoder $g : \mathrm{Fin}(2^R) \to \mathbb{R}^n$
operating at rate $R \in \mathbb{N}$ and distortion $\delta \ge 0$. -/
def ofBitRate (n R : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin (2 ^ R))
    (g : Fin (2 ^ R) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmse : ∀ x ∈ Q, ‖x - g (f x)‖ ^ 2 ≤ (n : ℝ) * δ) :
    LossyCompressionCode n Q where
  Index := Fin (2 ^ R)
  fintypeIndex := inferInstance
  nonemptyIndex := ⟨⟨0, Nat.two_pow_pos R⟩⟩
  encode := f
  decode := g
  rate := (R : ℝ)
  distortion := δ
  rate_nonneg := Nat.cast_nonneg R
  distortion_nonneg := hδ
  card_le := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  mse_bound := hmse

@[simp]
theorem ofBitRate_rate (n R : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin (2 ^ R))
    (g : Fin (2 ^ R) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmse : ∀ x ∈ Q, ‖x - g (f x)‖ ^ 2 ≤ (n : ℝ) * δ) :
    (ofBitRate n R Q f g δ hδ hmse).rate = (R : ℝ) :=
  rfl

@[simp]
theorem ofBitRate_distortion (n R : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin (2 ^ R))
    (g : Fin (2 ^ R) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmse : ∀ x ∈ Q, ‖x - g (f x)‖ ^ 2 ≤ (n : ℝ) * δ) :
    (ofBitRate n R Q f g δ hδ hmse).distortion = δ :=
  rfl

@[simp]
theorem ofBitRate_encode (n R : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin (2 ^ R))
    (g : Fin (2 ^ R) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmse : ∀ x ∈ Q, ‖x - g (f x)‖ ^ 2 ≤ (n : ℝ) * δ) :
    (ofBitRate n R Q f g δ hδ hmse).encode = f :=
  rfl

@[simp]
theorem ofBitRate_decode (n R : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin (2 ^ R))
    (g : Fin (2 ^ R) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmse : ∀ x ∈ Q, ‖x - g (f x)‖ ^ 2 ≤ (n : ℝ) * δ) :
    (ofBitRate n R Q f g δ hδ hmse).decode = g :=
  rfl

/-- Constructor for a lossy compression code from a domain-restricted encoder
$f : Q \to \mathrm{Fin}(2^R)$ and decoder $g : \mathrm{Fin}(2^R) \to \mathbb{R}^n$ operating at
rate $R \in \mathbb{N}$ and distortion $\delta \ge 0$. -/
def ofRestrictedBitRate (n R : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n)))
    (f : Q → Fin (2 ^ R))
    (g : Fin (2 ^ R) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmse : ∀ x : Q, ‖x.1 - g (f x)‖ ^ 2 ≤ (n : ℝ) * δ) :
    LossyCompressionCode n Q := by
  classical
  exact ofBitRate n R Q
    (fun x ↦ if hx : x ∈ Q then f ⟨x, hx⟩ else ⟨0, Nat.two_pow_pos R⟩)
    g δ hδ (fun x hx ↦ by simpa [hx] using hmse ⟨x, hx⟩)

/-! ### 3. Nearest codeword in the codebook -/

/-- Index of a nearest codeword in the codebook to $x$ in Euclidean norm, selected via
`Finset.univ.exists_min_image`. -/
def nearestCodewordIndex (C : LossyCompressionCode n Q)
    (x : EuclideanSpace ℝ (Fin n)) : C.Index :=
  Classical.choose <|
    Finset.univ.exists_min_image (fun i : C.Index ↦ ‖x - C.decode i‖ ^ 2) Finset.univ_nonempty

/-- A nearest codeword $\tilde{x} \in \arg\min_{c \in \mathcal{C}} \|x - c\|_2^2$ in the codebook
of $C$ to a signal $x \in \mathbb{R}^n$. -/
def nearestCodeword (C : LossyCompressionCode n Q)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  C.decode (C.nearestCodewordIndex x)

/-- Definitional expansion of `LossyCompressionCode.nearestCodeword`. -/
theorem nearestCodeword_def (C : LossyCompressionCode n Q)
    (x : EuclideanSpace ℝ (Fin n)) :
    C.nearestCodeword x = C.decode (C.nearestCodewordIndex x) :=
  rfl

/-- The nearest codeword $\tilde{x}$ belongs to the codebook $\mathcal{C}$. -/
theorem nearestCodeword_mem_codebook (C : LossyCompressionCode n Q)
    (x : EuclideanSpace ℝ (Fin n)) :
    C.nearestCodeword x ∈ C.codebook :=
  C.decode_mem_codebook (C.nearestCodewordIndex x)

/-- The nearest codeword minimizes squared Euclidean distance over all codeword indices. -/
theorem norm_sub_nearestCodeword_sq_le (C : LossyCompressionCode n Q)
    (x : EuclideanSpace ℝ (Fin n)) (i : C.Index) :
    ‖x - C.nearestCodeword x‖ ^ 2 ≤ ‖x - C.decode i‖ ^ 2 := by
  unfold nearestCodeword nearestCodewordIndex
  exact (Classical.choose_spec <|
    Finset.univ.exists_min_image
      (fun j : C.Index ↦ ‖x - C.decode j‖ ^ 2) Finset.univ_nonempty).2 i (Finset.mem_univ i)

/-- The nearest codeword minimizes squared Euclidean distance over all elements of the codebook. -/
theorem norm_sub_nearestCodeword_sq_le_of_mem (C : LossyCompressionCode n Q)
    (x : EuclideanSpace ℝ (Fin n)) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ C.codebook) :
    ‖x - C.nearestCodeword x‖ ^ 2 ≤ ‖x - c‖ ^ 2 := by
  rcases hc with ⟨i, rfl⟩
  exact C.norm_sub_nearestCodeword_sq_le x i

/-- The nearest codeword minimizes Euclidean distance over all codeword indices. -/
theorem norm_sub_nearestCodeword_le (C : LossyCompressionCode n Q)
    (x : EuclideanSpace ℝ (Fin n)) (i : C.Index) :
    ‖x - C.nearestCodeword x‖ ≤ ‖x - C.decode i‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (x - C.nearestCodeword x)),
      ← Real.sqrt_sq (norm_nonneg (x - C.decode i))]
  exact Real.sqrt_le_sqrt (C.norm_sub_nearestCodeword_sq_le x i)

/-- For any signal $x \in Q$, the squared Euclidean distance from $x$ to its nearest codeword
$\tilde{x}$ is at most $n \delta$. -/
theorem norm_sub_nearestCodeword_sq_le_mul_distortion (C : LossyCompressionCode n Q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) :
    ‖x - C.nearestCodeword x‖ ^ 2 ≤ (n : ℝ) * C.distortion :=
  (C.norm_sub_nearestCodeword_sq_le x (C.encode x)).trans (C.mse_bound x hx)

/-- For any signal $x \in Q$, the Euclidean distance from $x$ to its nearest codeword $\tilde{x}$
is at most $\sqrt{n \delta}$. -/
theorem norm_sub_nearestCodeword_le_sqrt (C : LossyCompressionCode n Q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) :
    ‖x - C.nearestCodeword x‖ ≤ Real.sqrt ((n : ℝ) * C.distortion) := by
  rw [← Real.sqrt_sq (norm_nonneg (x - C.nearestCodeword x))]
  exact Real.sqrt_le_sqrt (C.norm_sub_nearestCodeword_sq_le_mul_distortion hx)

end LossyCompressionCode

export LossyCompressionCode (codebook codebook_def mem_codebook_iff decode_mem_codebook
  decode_encode_mem_codebook codebook_nonempty norm_sub_decode_encode_le
  div_sqrt_norm_sub_decode_encode_le perSymbolMSE_decode_encode_le nearestCodewordIndex
  nearestCodeword nearestCodeword_def nearestCodeword_mem_codebook
  norm_sub_nearestCodeword_sq_le norm_sub_nearestCodeword_sq_le_of_mem
  norm_sub_nearestCodeword_le norm_sub_nearestCodeword_sq_le_mul_distortion
  norm_sub_nearestCodeword_le_sqrt)

/-! ### 4. Compression-based ML denoiser and its specializations -/

section Denoisers

variable {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}

/-- Separable negative log-likelihood objective
$\mathcal{L}(c; y) = -\sum_{i=1}^n \log p(y_i \mid c_i)$ for a coordinatewise conditional density
or probability mass function $p(y_i \mid c_i)$. -/
def nllLoss (p : ℝ → ℝ → ℝ) (c y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i : Fin n, Real.log (p (y i) (c i))

/-- Definitional expansion of `nllLoss`. -/
theorem nllLoss_def (p : ℝ → ℝ → ℝ) (c y : EuclideanSpace ℝ (Fin n)) :
    nllLoss p c y = -∑ i : Fin n, Real.log (p (y i) (c i)) :=
  rfl

/-- AWGN denoising objective $\|y - c\|_2^2$. -/
def awgnLoss (c y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖y - c‖ ^ 2

/-- Definitional expansion of `awgnLoss`. -/
theorem awgnLoss_def (c y : EuclideanSpace ℝ (Fin n)) :
    awgnLoss c y = ‖y - c‖ ^ 2 :=
  rfl

/-- Predicate characterizing an AWGN compression-based ML denoiser output
$\hat{x} \in \arg\min_{c \in \mathcal{C}} \|y - c\|_2^2$. -/
def IsAWGNDenoiser (C : LossyCompressionCode n Q)
    (y xhat : EuclideanSpace ℝ (Fin n)) : Prop :=
  xhat ∈ C.codebook ∧ ∀ c ∈ C.codebook, ‖y - xhat‖ ^ 2 ≤ ‖y - c‖ ^ 2

/-- Definitional expansion of `IsAWGNDenoiser`. -/
@[simp, grind =]
theorem isAWGNDenoiser_iff (C : LossyCompressionCode n Q)
    (y xhat : EuclideanSpace ℝ (Fin n)) :
    IsAWGNDenoiser C y xhat ↔
      xhat ∈ C.codebook ∧ ∀ c ∈ C.codebook, ‖y - xhat‖ ^ 2 ≤ ‖y - c‖ ^ 2 :=
  Iff.rfl

/-- Codeword index minimizing the AWGN denoising loss $\|y - \mathrm{decode}(i)\|_2^2$. -/
def LossyCompressionCode.awgnDenoiserIndex (C : LossyCompressionCode n Q)
    (y : EuclideanSpace ℝ (Fin n)) : C.Index :=
  Classical.choose <|
    Finset.univ.exists_min_image (fun i : C.Index ↦ ‖y - C.decode i‖ ^ 2) Finset.univ_nonempty

/-- Concrete AWGN compression-based ML denoiser
$\hat{x} \in \arg\min_{c \in \mathcal{C}} \|y - c\|_2^2$. -/
def LossyCompressionCode.awgnDenoiser (C : LossyCompressionCode n Q)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  C.decode (C.awgnDenoiserIndex y)

/-- Definitional expansion of `LossyCompressionCode.awgnDenoiser`. -/
theorem LossyCompressionCode.awgnDenoiser_def (C : LossyCompressionCode n Q)
    (y : EuclideanSpace ℝ (Fin n)) :
    C.awgnDenoiser y = C.decode (C.awgnDenoiserIndex y) :=
  rfl

/-- The concrete AWGN denoiser `C.awgnDenoiser y` satisfies `IsAWGNDenoiser C y`. -/
theorem LossyCompressionCode.isAWGNDenoiser_awgnDenoiser (C : LossyCompressionCode n Q)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsAWGNDenoiser C y (C.awgnDenoiser y) := by
  refine ⟨C.decode_mem_codebook (C.awgnDenoiserIndex y), ?_⟩
  rintro c ⟨i, rfl⟩
  unfold LossyCompressionCode.awgnDenoiser LossyCompressionCode.awgnDenoiserIndex
  exact (Classical.choose_spec <|
    Finset.univ.exists_min_image
      (fun j : C.Index ↦ ‖y - C.decode j‖ ^ 2) Finset.univ_nonempty).2 i (Finset.mem_univ i)

/-- Univariate Gaussian conditional density
$p(y_i \mid c_i) = \frac{1}{\sqrt{2\pi}\sigma_z}
\exp\left(-\frac{(y_i - c_i)^2}{2\sigma_z^2}\right)$
with standard deviation $\sigma_z$. -/
def gaussianCondDensity (σ_z : ℝ) (y_i c_i : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * σ_z)) * Real.exp (-(y_i - c_i) ^ 2 / (2 * σ_z ^ 2))

/-- Definitional expansion of `gaussianCondDensity`. -/
theorem gaussianCondDensity_def (σ_z y_i c_i : ℝ) :
    gaussianCondDensity σ_z y_i c_i =
      (1 / (Real.sqrt (2 * Real.pi) * σ_z)) * Real.exp (-(y_i - c_i) ^ 2 / (2 * σ_z ^ 2)) :=
  rfl

/-- Under an i.i.d. $\mathcal{N}(0, \sigma_z^2)$ noise model with $\sigma_z > 0$, the negative
log-likelihood objective decomposes into an additive constant plus
$\frac{1}{2\sigma_z^2} \|y - c\|_2^2$. -/
theorem nllLoss_gaussianCondDensity {σ_z : ℝ} (hσ : 0 < σ_z)
    (c y : EuclideanSpace ℝ (Fin n)) :
    nllLoss (gaussianCondDensity σ_z) c y =
      (n : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * σ_z) + ‖y - c‖ ^ 2 / (2 * σ_z ^ 2) := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdenom : 0 < Real.sqrt (2 * Real.pi) * σ_z := mul_pos hpi hσ
  have hlog : ∀ i : Fin n,
      Real.log (gaussianCondDensity σ_z (y i) (c i)) =
        -(Real.log (Real.sqrt (2 * Real.pi) * σ_z) + (y i - c i) ^ 2 / (2 * σ_z ^ 2)) := by
    intro i
    unfold gaussianCondDensity
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', one_div, Real.log_inv, Real.log_exp]
    ring
  unfold nllLoss
  simp_rw [hlog, Finset.sum_neg_distrib, neg_neg, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
    ← norm_sub_sq_eq_sum]

/-- Under an i.i.d. $\mathcal{N}(0, \sigma_z^2)$ noise model with $\sigma_z > 0$, minimizing the
negative log-likelihood over $c \in \mathcal{C}$ is equivalent to minimizing $\|y - c\|_2^2$. -/
theorem nllLoss_gaussianCondDensity_le_iff {σ_z : ℝ} (hσ : 0 < σ_z)
    (c₁ c₂ y : EuclideanSpace ℝ (Fin n)) :
    nllLoss (gaussianCondDensity σ_z) c₁ y ≤ nllLoss (gaussianCondDensity σ_z) c₂ y ↔
      ‖y - c₁‖ ^ 2 ≤ ‖y - c₂‖ ^ 2 := by
  rw [nllLoss_gaussianCondDensity hσ c₁ y, nllLoss_gaussianCondDensity hσ c₂ y,
    add_le_add_iff_left, div_le_div_iff_of_pos_right (by positivity)]

/-- Poisson maximum likelihood denoising loss
$\sum_{i=1}^n (\alpha c_i - y_i \log c_i)$ under scaling parameter $\alpha$. -/
def poissonMLLoss (α : ℝ) (c y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (α * c i - y i * Real.log (c i))

/-- Definitional expansion of `poissonMLLoss`. -/
theorem poissonMLLoss_def (α : ℝ) (c y : EuclideanSpace ℝ (Fin n)) :
    poissonMLLoss α c y = ∑ i : Fin n, (α * c i - y i * Real.log (c i)) :=
  rfl

/-- Predicate characterizing a Poisson compression-based ML denoiser output
$\hat{x} \in \arg\min_{c \in \mathcal{C}} \sum_{i=1}^n (\alpha c_i - y_i \log c_i)$. -/
def IsPoissonMLDenoiser (C : LossyCompressionCode n Q) (α : ℝ)
    (y xhat : EuclideanSpace ℝ (Fin n)) : Prop :=
  xhat ∈ C.codebook ∧ ∀ c ∈ C.codebook, poissonMLLoss α xhat y ≤ poissonMLLoss α c y

/-- Definitional expansion of `IsPoissonMLDenoiser`. -/
@[simp, grind =]
theorem isPoissonMLDenoiser_iff (C : LossyCompressionCode n Q) (α : ℝ)
    (y xhat : EuclideanSpace ℝ (Fin n)) :
    IsPoissonMLDenoiser C α y xhat ↔
      xhat ∈ C.codebook ∧ ∀ c ∈ C.codebook, poissonMLLoss α xhat y ≤ poissonMLLoss α c y :=
  Iff.rfl

/-- Codeword index minimizing the Poisson ML denoising loss `poissonMLLoss α (C.decode i) y`. -/
def LossyCompressionCode.poissonMLDenoiserIndex (C : LossyCompressionCode n Q) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : C.Index :=
  Classical.choose <|
    Finset.univ.exists_min_image
      (fun i : C.Index ↦ poissonMLLoss α (C.decode i) y) Finset.univ_nonempty

/-- Concrete Poisson compression-based ML denoiser
$\hat{x} \in \arg\min_{c \in \mathcal{C}} \sum_{i=1}^n (\alpha c_i - y_i \log c_i)$. -/
def LossyCompressionCode.poissonMLDenoiser (C : LossyCompressionCode n Q) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  C.decode (C.poissonMLDenoiserIndex α y)

/-- Definitional expansion of `LossyCompressionCode.poissonMLDenoiser`. -/
theorem LossyCompressionCode.poissonMLDenoiser_def (C : LossyCompressionCode n Q) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    C.poissonMLDenoiser α y = C.decode (C.poissonMLDenoiserIndex α y) :=
  rfl

/-- The concrete Poisson ML denoiser `C.poissonMLDenoiser α y` satisfies
`IsPoissonMLDenoiser C α y`. -/
theorem LossyCompressionCode.isPoissonMLDenoiser_poissonMLDenoiser
    (C : LossyCompressionCode n Q) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    IsPoissonMLDenoiser C α y (C.poissonMLDenoiser α y) := by
  refine ⟨C.decode_mem_codebook (C.poissonMLDenoiserIndex α y), ?_⟩
  rintro c ⟨i, rfl⟩
  unfold LossyCompressionCode.poissonMLDenoiser LossyCompressionCode.poissonMLDenoiserIndex
  exact (Classical.choose_spec <|
    Finset.univ.exists_min_image
      (fun j : C.Index ↦ poissonMLLoss α (C.decode j) y) Finset.univ_nonempty).2
    i (Finset.mem_univ i)

/-- Under an independent $\mathrm{Poisson}(\alpha c_i)$ observation model with $\alpha > 0$ and
$c_i > 0$, the negative log-likelihood of count observations $y \in \mathbb{N}^n$ equals
`poissonMLLoss` plus a $c$-independent additive constant
$\sum_{i=1}^n (\log(y_i!) - y_i \log \alpha)$. -/
theorem nllLoss_poissonPMF {α : ℝ} (hα : 0 < α)
    (c : EuclideanSpace ℝ (Fin n)) (hc : ∀ i : Fin n, 0 < c i) (y : Fin n → ℕ) :
    -∑ i : Fin n, Real.log (Real.exp (-α * c i) * (α * c i) ^ (y i) / ((y i)! : ℝ)) =
      poissonMLLoss α c (WithLp.toLp 2 fun i ↦ (y i : ℝ)) +
        ∑ i : Fin n, (Real.log ((y i)! : ℝ) - (y i : ℝ) * Real.log α) := by
  have hterm : ∀ i : Fin n,
      -Real.log (Real.exp (-α * c i) * (α * c i) ^ (y i) / ((y i)! : ℝ)) =
        (α * c i - (y i : ℝ) * Real.log (c i)) +
          (Real.log ((y i)! : ℝ) - (y i : ℝ) * Real.log α) := by
    intro i
    have hci : 0 < c i := hc i
    have hαc : 0 < α * c i := mul_pos hα hci
    have hfact : (0 : ℝ) < ((y i)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (y i))
    have hnum : 0 < Real.exp (-α * c i) * (α * c i) ^ (y i) :=
      mul_pos (Real.exp_pos _) (pow_pos hαc (y i))
    rw [Real.log_div hnum.ne' hfact.ne',
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hαc (y i)).ne',
      Real.log_exp, Real.log_pow, Real.log_mul hα.ne' hci.ne']
    ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [hterm, Finset.sum_add_distrib]
  rfl

/-- Normalized squared-error surrogate loss $\|c - \frac{1}{\alpha} y\|_2^2$ for Poisson
compression-based denoising. -/
def poissonMSELoss (α : ℝ) (c y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖c - (1 / α) • y‖ ^ 2

/-- Definitional expansion of `poissonMSELoss`. -/
theorem poissonMSELoss_def (α : ℝ) (c y : EuclideanSpace ℝ (Fin n)) :
    poissonMSELoss α c y = ‖c - (1 / α) • y‖ ^ 2 :=
  rfl

/-- Predicate characterizing a Poisson normalized squared-error compression-based denoiser output
$\hat{x} \in \arg\min_{c \in \mathcal{C}} \|c - \frac{1}{\alpha} y\|_2^2$. -/
def IsPoissonMSEDenoiser (C : LossyCompressionCode n Q) (α : ℝ)
    (y xhat : EuclideanSpace ℝ (Fin n)) : Prop :=
  xhat ∈ C.codebook ∧ ∀ c ∈ C.codebook, ‖xhat - (1 / α) • y‖ ^ 2 ≤ ‖c - (1 / α) • y‖ ^ 2

/-- Definitional expansion of `IsPoissonMSEDenoiser`. -/
@[simp, grind =]
theorem isPoissonMSEDenoiser_iff (C : LossyCompressionCode n Q) (α : ℝ)
    (y xhat : EuclideanSpace ℝ (Fin n)) :
    IsPoissonMSEDenoiser C α y xhat ↔
      xhat ∈ C.codebook ∧ ∀ c ∈ C.codebook, ‖xhat - (1 / α) • y‖ ^ 2 ≤ ‖c - (1 / α) • y‖ ^ 2 :=
  Iff.rfl

/-- Codeword index minimizing the Poisson normalized MSE denoising loss
$\|\mathrm{decode}(i) - \frac{1}{\alpha} y\|_2^2$. -/
def LossyCompressionCode.poissonMSEDenoiserIndex (C : LossyCompressionCode n Q) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : C.Index :=
  Classical.choose <|
    Finset.univ.exists_min_image
      (fun i : C.Index ↦ ‖C.decode i - (1 / α) • y‖ ^ 2) Finset.univ_nonempty

/-- Concrete Poisson normalized MSE compression-based denoiser
$\hat{x} \in \arg\min_{c \in \mathcal{C}} \|c - \frac{1}{\alpha} y\|_2^2$. -/
def LossyCompressionCode.poissonMSEDenoiser (C : LossyCompressionCode n Q) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  C.decode (C.poissonMSEDenoiserIndex α y)

/-- Definitional expansion of `LossyCompressionCode.poissonMSEDenoiser`. -/
theorem LossyCompressionCode.poissonMSEDenoiser_def (C : LossyCompressionCode n Q) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    C.poissonMSEDenoiser α y = C.decode (C.poissonMSEDenoiserIndex α y) :=
  rfl

/-- The concrete Poisson normalized MSE denoiser `C.poissonMSEDenoiser α y` satisfies
`IsPoissonMSEDenoiser C α y`. -/
theorem LossyCompressionCode.isPoissonMSEDenoiser_poissonMSEDenoiser
    (C : LossyCompressionCode n Q) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    IsPoissonMSEDenoiser C α y (C.poissonMSEDenoiser α y) := by
  refine ⟨C.decode_mem_codebook (C.poissonMSEDenoiserIndex α y), ?_⟩
  rintro c ⟨i, rfl⟩
  unfold LossyCompressionCode.poissonMSEDenoiser LossyCompressionCode.poissonMSEDenoiserIndex
  exact (Classical.choose_spec <|
    Finset.univ.exists_min_image
      (fun j : C.Index ↦ ‖C.decode j - (1 / α) • y‖ ^ 2) Finset.univ_nonempty).2
    i (Finset.mem_univ i)

end Denoisers

export LossyCompressionCode (awgnDenoiserIndex awgnDenoiser awgnDenoiser_def
  isAWGNDenoiser_awgnDenoiser poissonMLDenoiserIndex poissonMLDenoiser poissonMLDenoiser_def
  isPoissonMLDenoiser_poissonMLDenoiser poissonMSEDenoiserIndex poissonMSEDenoiser
  poissonMSEDenoiser_def isPoissonMSEDenoiser_poissonMSEDenoiser)

/-! ### 5. Box-constrained signal predicate and deterministic basic inequalities -/

section DeterministicBounds

variable {n : ℕ}

/-- Predicate asserting that every coordinate of $x \in \mathbb{R}^n$ lies strictly inside the open
interval $(x_{\min}, x_{\max})$. -/
def InOpenBox (x_min x_max : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, x i ∈ Set.Ioo x_min x_max

/-- Definitional expansion of `InOpenBox`. -/
@[simp, grind =]
theorem inOpenBox_iff (x_min x_max : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    InOpenBox x_min x_max x ↔ ∀ i : Fin n, x_min < x i ∧ x i < x_max :=
  Iff.rfl

/-- If two signals $x, c \in (x_{\min}, x_{\max})^n$ lie in the same open box, each coordinate
difference satisfies $|x_i - c_i| < x_{\max} - x_{\min}$. -/
theorem abs_sub_lt_of_inOpenBox {x_min x_max : ℝ} {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c) (i : Fin n) :
    |x i - c i| < x_max - x_min := by
  have hxi := hx i
  have hci := hc i
  rw [Set.mem_Ioo] at hxi hci
  rw [abs_lt]
  constructor <;> linarith

/-- If two signals $x, c \in (x_{\min}, x_{\max})^n$ lie in the open box with
$x_{\min} < x_{\max}$, their squared Euclidean distance is bounded by
$\|x - c\|_2^2 \le n (x_{\max} - x_{\min})^2$. -/
theorem norm_sub_sq_le_of_inOpenBox {x_min x_max : ℝ} (h_lt : x_min < x_max)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c) :
    ‖x - c‖ ^ 2 ≤ (n : ℝ) * (x_max - x_min) ^ 2 := by
  have h_pos : 0 ≤ x_max - x_min := sub_nonneg.mpr h_lt.le
  rw [norm_sub_sq_eq_sum]
  calc
    ∑ i : Fin n, (x i - c i) ^ 2
      = ∑ i : Fin n, |x i - c i| ^ 2 := by simp only [sq_abs]
    _ ≤ ∑ _i : Fin n, (x_max - x_min) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := le_of_lt (abs_sub_lt_of_inOpenBox hx hc i)
        nlinarith [abs_nonneg (x i - c i), h_pos]
    _ = (n : ℝ) * (x_max - x_min) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Fundamental deterministic projection identity: if
$\|\hat{x} - v\|_2^2 \le \|\tilde{x} - v\|_2^2$, expanding around the ground-truth signal $x$ and
cancelling $\|v - x\|_2^2$ yields
$\|\hat{x} - x\|_2^2 - 2\langle v - x, \hat{x} - x\rangle \le
\|\tilde{x} - x\|_2^2 - 2\langle v - x, \tilde{x} - x\rangle$. -/
theorem norm_sub_sq_sub_two_mul_inner_le
    (x : EuclideanSpace ℝ (Fin n)) {xhat xtilde v : EuclideanSpace ℝ (Fin n)}
    (h : ‖xhat - v‖ ^ 2 ≤ ‖xtilde - v‖ ^ 2) :
    ‖xhat - x‖ ^ 2 - 2 * ⟪v - x, xhat - x⟫_ℝ ≤
      ‖xtilde - x‖ ^ 2 - 2 * ⟪v - x, xtilde - x⟫_ℝ := by
  have hdecomp : ∀ a : EuclideanSpace ℝ (Fin n),
      ‖a - v‖ ^ 2 = ‖a - x‖ ^ 2 - 2 * ⟪v - x, a - x⟫_ℝ + ‖v - x‖ ^ 2 := by
    intro a
    have hsub : a - v = (a - x) - (v - x) := by abel
    rw [hsub, norm_sub_sq_real, real_inner_comm]
  rw [hdecomp xhat, hdecomp xtilde] at h
  linarith

/-- Fundamental deterministic projection inequality: if
$\|\hat{x} - v\|_2^2 \le \|\tilde{x} - v\|_2^2$, then
$\|\hat{x} - x\|_2^2 \le \|\tilde{x} - x\|_2^2 + 2|\langle v - x, \hat{x} - x\rangle| +
2|\langle v - x, \tilde{x} - x\rangle|$. -/
theorem norm_sub_sq_le_of_norm_sub_sq_le
    (x : EuclideanSpace ℝ (Fin n)) {xhat xtilde v : EuclideanSpace ℝ (Fin n)}
    (h : ‖xhat - v‖ ^ 2 ≤ ‖xtilde - v‖ ^ 2) :
    ‖xhat - x‖ ^ 2 ≤
      ‖xtilde - x‖ ^ 2 + 2 * |⟪v - x, xhat - x⟫_ℝ| + 2 * |⟪v - x, xtilde - x⟫_ℝ| := by
  have h1 := norm_sub_sq_sub_two_mul_inner_le x h
  have h2 : ⟪v - x, xhat - x⟫_ℝ ≤ |⟪v - x, xhat - x⟫_ℝ| := le_abs_self _
  have h3 : -⟪v - x, xtilde - x⟫_ℝ ≤ |⟪v - x, xtilde - x⟫_ℝ| := neg_le_abs _
  linarith

/-- Quadratic completion-of-square bound: if $0 \le E$, $0 \le D$, $0 \le t_2 \le t_1$, and
$E^2 \le D^2 + 2 t_1 E + 2 t_2 D$, then
$E \le D + t_1 + t_2 + \sqrt{t_1^2 - t_2^2}$. -/
theorem norm_le_of_sq_le_quad {E D t₁ t₂ : ℝ}
    (hE : 0 ≤ E) (hD : 0 ≤ D) (ht₂ : 0 ≤ t₂) (ht : t₂ ≤ t₁)
    (hquad : E ^ 2 ≤ D ^ 2 + 2 * t₁ * E + 2 * t₂ * D) :
    E ≤ D + t₁ + t₂ + Real.sqrt (t₁ ^ 2 - t₂ ^ 2) := by
  rw [← Real.sqrt_sq hE]
  have hdiff_nonneg : 0 ≤ t₁ ^ 2 - t₂ ^ 2 := by nlinarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (t₁ ^ 2 - t₂ ^ 2) := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt (t₁ ^ 2 - t₂ ^ 2) ^ 2 = t₁ ^ 2 - t₂ ^ 2 :=
    Real.sq_sqrt hdiff_nonneg
  have hsq : (E - t₁) ^ 2 ≤ (D + t₂ + Real.sqrt (t₁ ^ 2 - t₂ ^ 2)) ^ 2 := by
    nlinarith [hD, ht₂, ht, hquad, hsqrt_nonneg, hsqrt_sq]
  rw [Real.sqrt_sq hE]
  by_contra hlt
  push Not at hlt
  nlinarith

/-- Symmetric specialization of the quadratic completion-of-square bound ($t_2 = t_1$): if
$0 \le D$, $0 \le t_1$, and $E^2 \le D^2 + 2 t_1 E + 2 t_1 D$, then $E \le D + 2 t_1$. -/
theorem norm_le_of_sq_le_symm {E D t₁ : ℝ}
    (hD : 0 ≤ D) (ht₁ : 0 ≤ t₁)
    (hquad : E ^ 2 ≤ D ^ 2 + 2 * t₁ * E + 2 * t₁ * D) :
    E ≤ D + 2 * t₁ := by
  have hsq : (E - t₁) ^ 2 ≤ (D + t₁) ^ 2 := by
    nlinarith [hD, ht₁, hquad]
  by_contra hlt
  push Not at hlt
  nlinarith

end DeterministicBounds

end

end Papers.arxiv_2506_12693

end
