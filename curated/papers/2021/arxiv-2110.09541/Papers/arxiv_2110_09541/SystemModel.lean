module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Arvinte, Jonathan I. Tamir,
   "Wideband and Entropy-Aware Deep Soft Bit Quantization", arXiv:2110.09541 (v1),
   https://arxiv.org/abs/2110.09541. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Wideband Soft Bit Quantization System Model

Formalization of the wideband wireless communications system model (Section II), row-wise
encoder (Section III-A), fixed uniform latent quantizer and straight-through gradient estimator
(Section III-B), and row-wise decoder and end-to-end training objective (Section III-E) from
Arvinte and Tamir (`arXiv:2110.09541v1`), verified under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2110_09541

open Finset Filter Topology

section SystemModel

/-- Complex baseband output `y = h * x + n` of a single additive white Gaussian noise (AWGN)
subcarrier channel with complex gain `h`, transmitted constellation symbol `x`, and noise `n`
(Eq. 1 of Arvinte and Tamir). -/
def awgnChannelOutput (h x n : ℂ) : ℂ :=
  h * x + n

/-- Unfolding lemma for `awgnChannelOutput`. -/
@[simp]
theorem awgnChannelOutput_def (h x n : ℂ) : awgnChannelOutput h x n = h * x + n :=
  rfl

/-- Recovering the additive noise `n` from the received signal `y = h * x + n`. -/
theorem awgnChannelOutput_sub_mul (h x n : ℂ) :
    awgnChannelOutput h x n - h * x = n := by
  simp [awgnChannelOutput]

/-- Subset of `K`-bit label vectors `u : Fin K → Bool` whose `k`-th bit equals `b`. -/
def bitPartition (K : ℕ) (k : Fin K) (b : Bool) : Finset (Fin K → Bool) :=
  Finset.univ.filter fun u : Fin K → Bool => u k = b

/-- Membership criterion for `bitPartition`. -/
@[simp]
theorem mem_bitPartition {K : ℕ} {k : Fin K} {b : Bool} {u : Fin K → Bool} :
    u ∈ bitPartition K k b ↔ u k = b := by
  simp [bitPartition]

/-- Every bit partition `bitPartition K k b` is nonempty whenever `0 < K`. -/
theorem bitPartition_nonempty {K : ℕ} (hK : 0 < K) (k : Fin K) (b : Bool) :
    (bitPartition K k b).Nonempty := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK) with ⟨m, rfl⟩
  refine ⟨fun _ => b, ?_⟩
  simp [bitPartition]

/-- Bit partitions corresponding to distinct bit values `b₁ ≠ b₂` at position `k` are disjoint. -/
theorem bitPartition_disjoint {K : ℕ} (k : Fin K) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    Disjoint (bitPartition K k b₁) (bitPartition K k b₂) := by
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
  rw [mem_bitPartition] at hu₁ hu₂
  exact hb (hu₁.symm.trans hu₂)

/-- The `true` and `false` partitions at bit position `k` cover all `K`-bit vectors. -/
theorem bitPartition_union {K : ℕ} (k : Fin K) :
    bitPartition K k true ∪ bitPartition K k false = Finset.univ := by
  ext u
  cases h : u k <;> simp [bitPartition, h]

/-- Each bit partition of `K`-bit vectors has cardinality `2 ^ (K - 1)` when `0 < K`. -/
theorem card_bitPartition {K : ℕ} (hK : 0 < K) (k : Fin K) (b : Bool) :
    (bitPartition K k b).card = 2 ^ (K - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK) with ⟨m, rfl⟩
  have hcard :
      (bitPartition (m + 1) k b).card =
        Fintype.card { u : Fin (m + 1) → Bool // u k = b } := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun u hu => u) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, mem_bitPartition.mp hu⟩
    · intro _ _ _ _ h
      exact h
    · intro u hu
      exact ⟨u, mem_bitPartition.mpr (Finset.mem_filter.mp hu).2, rfl⟩
  let e : (Fin m → Bool) ≃ { u : Fin (m + 1) → Bool // u k = b } :=
    { toFun := fun v => ⟨Fin.insertNth k b v, by simp⟩
      invFun := fun u => Fin.removeNth k u.1
      left_inv := fun v => by simp
      right_inv := by
        rintro ⟨u, hu⟩
        apply Subtype.ext
        dsimp only
        rw [← hu, Fin.insertNth_removeNth, Function.update_eq_self] }
  rw [hcard, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp

/-- Unnormalized AWGN likelihood sum over all `K`-bit labels whose `k`-th bit equals `b`. -/
noncomputable def mlBitLikelihoodSum {K : ℕ} (constellation : (Fin K → Bool) → ℂ)
    (σn : ℝ) (y h : ℂ) (k : Fin K) (b : Bool) : ℝ :=
  ∑ u ∈ bitPartition K k b, Real.exp (-(‖y - h * constellation u‖ ^ 2 / σn ^ 2))

/-- Maximum-likelihood bit log-likelihood ratio (LLR) for the `k`-th bit of a `K`-bit
constellation symbol received over an AWGN channel with gain `h` and noise standard
deviation `σn` (Eq. 2 of Arvinte and Tamir). -/
noncomputable def mlBitLLR {K : ℕ} (constellation : (Fin K → Bool) → ℂ)
    (σn : ℝ) (y h : ℂ) (k : Fin K) : ℝ :=
  Real.log
    (mlBitLikelihoodSum constellation σn y h k true /
      mlBitLikelihoodSum constellation σn y h k false)

/-- Positivity of the numerator likelihood sum in `mlBitLLR` whenever `0 < K`. -/
theorem mlBitLLR_num_pos {K : ℕ} (hK : 0 < K) (constellation : (Fin K → Bool) → ℂ)
    (σn : ℝ) (y h : ℂ) (k : Fin K) :
    0 < mlBitLikelihoodSum constellation σn y h k true :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (bitPartition_nonempty hK k true)

/-- Positivity of the denominator likelihood sum in `mlBitLLR` whenever `0 < K`. -/
theorem mlBitLLR_den_pos {K : ℕ} (hK : 0 < K) (constellation : (Fin K → Bool) → ℂ)
    (σn : ℝ) (y h : ℂ) (k : Fin K) :
    0 < mlBitLikelihoodSum constellation σn y h k false :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (bitPartition_nonempty hK k false)

/-- Decomposition of `mlBitLLR` into the difference of log-likelihood sums for `0 < K`. -/
theorem mlBitLLR_eq_log_sub {K : ℕ} (hK : 0 < K) (constellation : (Fin K → Bool) → ℂ)
    (σn : ℝ) (y h : ℂ) (k : Fin K) :
    mlBitLLR constellation σn y h k =
      Real.log (mlBitLikelihoodSum constellation σn y h k true) -
        Real.log (mlBitLikelihoodSum constellation σn y h k false) :=
  Real.log_div
    (ne_of_gt (mlBitLLR_num_pos hK constellation σn y h k))
    (ne_of_gt (mlBitLLR_den_pos hK constellation σn y h k))

/-- Soft bit representation `Λ = tanh(L / 2)` of a log-likelihood ratio `L`
(Section II of Arvinte and Tamir). -/
noncomputable def softBit (L : ℝ) : ℝ :=
  Real.tanh (L / 2)

/-- Wideband soft bit matrix `Λ_{i, k} = tanh(L_{i, k} / 2)` across `N` subcarriers and
`K` bits per symbol (Section II of Arvinte and Tamir). -/
noncomputable def widebandSoftBitMatrix {N K : ℕ} (L : Matrix (Fin N) (Fin K) ℝ) :
    Matrix (Fin N) (Fin K) ℝ :=
  Matrix.of fun i k => softBit (L i k)

/-- Entrywise evaluation of `widebandSoftBitMatrix`. -/
@[simp]
theorem widebandSoftBitMatrix_apply {N K : ℕ} (L : Matrix (Fin N) (Fin K) ℝ)
    (i : Fin N) (k : Fin K) :
    widebandSoftBitMatrix L i k = softBit (L i k) :=
  rfl

/-- A zero log-likelihood ratio maps to a zero soft bit. -/
@[simp]
theorem softBit_zero : softBit 0 = 0 := by
  simp [softBit]

/-- Negating a log-likelihood ratio negates the corresponding soft bit. -/
theorem softBit_neg (L : ℝ) : softBit (-L) = -softBit L := by
  simp [softBit, neg_div, Real.tanh_neg]

/-- Every finite log-likelihood ratio produces a soft bit strictly bounded by `1` in magnitude. -/
theorem abs_softBit_lt_one (L : ℝ) : |softBit L| < 1 := by
  unfold softBit
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _)]
  rw [div_lt_one (Real.cosh_pos _)]
  have hsq : Real.sinh (L / 2) ^ 2 < Real.cosh (L / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (L / 2)]
  nlinarith [abs_nonneg (Real.sinh (L / 2)), sq_abs (Real.sinh (L / 2)), Real.cosh_pos (L / 2)]

/-- Every finite log-likelihood ratio produces a soft bit in the open interval `(-1, 1)`. -/
theorem softBit_mem_Ioo (L : ℝ) : softBit L ∈ Set.Ioo (-1) 1 :=
  abs_lt.mp (abs_softBit_lt_one L)

/-- Every entry of `widebandSoftBitMatrix L` lies in the open interval `(-1, 1)`. -/
theorem widebandSoftBitMatrix_entry_mem_Ioo {N K : ℕ} (L : Matrix (Fin N) (Fin K) ℝ)
    (i : Fin N) (k : Fin K) :
    widebandSoftBitMatrix L i k ∈ Set.Ioo (-1) 1 :=
  softBit_mem_Ioo (L i k)

private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (nhds 1) := by
  have heq : Real.tanh = fun x => (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have hneg : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hneg, Real.exp_neg]
    field_simp [hexp]
  rw [heq]
  have hbot : Tendsto (fun x : ℝ => -2 * x) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
  have hexp0 : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hbot
  have hnum : Tendsto (fun x : ℝ => 1 - Real.exp (-2 * x)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hexp0
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-2 * x)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hexp0
  convert hnum.div hden (by norm_num : (1 : ℝ) ≠ 0) using 1
  norm_num

/-- In the high-SNR limit `L → +∞`, `softBit L` converges to `+1`. -/
theorem tendsto_softBit_atTop : Tendsto softBit atTop (nhds 1) := by
  have hhalf : Tendsto (fun L : ℝ => L / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  exact tendsto_tanh_atTop.comp hhalf

/-- In the high-SNR limit `L → -∞`, `softBit L` converges to `-1`. -/
theorem tendsto_softBit_atBot : Tendsto softBit atBot (nhds (-1)) := by
  have h1 : Tendsto (fun L : ℝ => -softBit (-L)) atBot (nhds (-1)) :=
    (tendsto_softBit_atTop.comp tendsto_neg_atBot_atTop).neg
  have heq : (fun L : ℝ => -softBit (-L)) = softBit := by
    ext L
    rw [softBit_neg, neg_neg]
  rwa [heq] at h1

/-- Sample-weighted mean squared error distortion between a wideband soft bit matrix `Λ` and
its reconstruction `Λtilde` with damping constant `ε` (Eq. 3 of Arvinte and Tamir). -/
noncomputable def weightedMSEDistortion {N K : ℕ} (ε : ℝ)
    (Λ Λtilde : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  (1 / ((N : ℝ) * (K : ℝ))) *
    ∑ i : Fin N, ∑ k : Fin K, (Λ i k - Λtilde i k) ^ 2 / (|Λ i k| + ε)

/-- Nonnegativity of `weightedMSEDistortion` for any positive damping constant `ε > 0`. -/
theorem weightedMSEDistortion_nonneg {N K : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Λ Λtilde : Matrix (Fin N) (Fin K) ℝ) :
    0 ≤ weightedMSEDistortion ε Λ Λtilde := by
  unfold weightedMSEDistortion
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_)
  exact div_nonneg (sq_nonneg _) (by linarith [abs_nonneg (Λ i k)])

/-- Zero self-distortion `D(Λ, Λ) = 0`. -/
@[simp]
theorem weightedMSEDistortion_self {N K : ℕ} (ε : ℝ) (Λ : Matrix (Fin N) (Fin K) ℝ) :
    weightedMSEDistortion ε Λ Λ = 0 := by
  simp [weightedMSEDistortion]

/-- For `N, K ≥ 1` and `ε > 0`, `weightedMSEDistortion ε Λ Λtilde = 0` holds if and only if
`Λ = Λtilde`. -/
theorem weightedMSEDistortion_eq_zero_iff {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {ε : ℝ} (hε : 0 < ε) (Λ Λtilde : Matrix (Fin N) (Fin K) ℝ) :
    weightedMSEDistortion ε Λ Λtilde = 0 ↔ Λ = Λtilde := by
  constructor
  · intro hzero
    unfold weightedMSEDistortion at hzero
    have hNK : (1 / ((N : ℝ) * (K : ℝ))) ≠ 0 := by
      have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      positivity
    have hsum : ∑ i : Fin N, ∑ k : Fin K, (Λ i k - Λtilde i k) ^ 2 / (|Λ i k| + ε) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hNK
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ ∑ k : Fin K, (Λ i k - Λtilde i k) ^ 2 / (|Λ i k| + ε) := fun i _ =>
      Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (by linarith [abs_nonneg (Λ i k)])
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hsum
    ext i k
    have hi := hsum i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      div_nonneg (sq_nonneg _) (by linarith [abs_nonneg (Λ i j)])] at hi
    have hik := hi k (Finset.mem_univ k)
    have hden : |Λ i k| + ε ≠ 0 := by linarith [abs_nonneg (Λ i k)]
    have hsq : (Λ i k - Λtilde i k) ^ 2 = 0 := (div_eq_zero_iff.mp hik).resolve_right hden
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    exact weightedMSEDistortion_self ε Λ

/-- `weightedMSEDistortion` fails symmetry for every `ε > 0` (Section II of Arvinte and Tamir). -/
theorem weightedMSEDistortion_not_symmetric {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ Λtilde : Matrix (Fin 1) (Fin 1) ℝ,
      weightedMSEDistortion ε Λ Λtilde ≠ weightedMSEDistortion ε Λtilde Λ := by
  refine ⟨0, Matrix.of fun _ _ => 1, ?_⟩
  simp only [weightedMSEDistortion, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Nat.cast_one, mul_one, div_self (one_ne_zero : (1 : ℝ) ≠ 0), one_mul, Matrix.zero_apply,
    abs_zero, zero_add, zero_sub, even_two, Even.neg_pow, one_pow, Matrix.of_apply, abs_one,
    sub_zero]
  intro heq
  have h1 : ε ≠ 0 := ne_of_gt hε
  have h2 : 1 + ε ≠ 0 := by linarith
  rw [div_eq_div_iff h1 h2] at heq
  linarith

/-- `weightedMSEDistortion` violates the triangle inequality for every `ε > 0`
(Section II of Arvinte and Tamir). -/
theorem weightedMSEDistortion_not_triangle {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ₁ Λ₂ Λ₃ : Matrix (Fin 1) (Fin 1) ℝ,
      weightedMSEDistortion ε Λ₁ Λ₃ >
        weightedMSEDistortion ε Λ₁ Λ₂ + weightedMSEDistortion ε Λ₂ Λ₃ := by
  refine ⟨0, Matrix.of fun _ _ => 1, Matrix.of fun _ _ => 2, ?_⟩
  simp only [gt_iff_lt, weightedMSEDistortion, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Nat.cast_one, mul_one, div_self (one_ne_zero : (1 : ℝ) ≠ 0), one_mul,
    Matrix.zero_apply, abs_zero, zero_add, zero_sub, even_two, Even.neg_pow, Matrix.of_apply,
    abs_one, one_pow]
  have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
  have h12 : (1 - (2 : ℝ)) ^ 2 = 1 := by norm_num
  have h2eps : (2 : ℝ) / ε = 1 / ε + 1 / ε := by ring
  rw [h2, h12]
  have hlt1 : 1 / (1 + ε) < 1 / ε :=
    one_div_lt_one_div_of_lt hε (by linarith)
  have hlt2 : (2 : ℝ) / ε < 4 / ε :=
    div_lt_div_of_pos_right (by norm_num) hε
  linarith

end SystemModel

section EncoderQuantizerDecoder

/-- Row-wise application of a vector mapping `φ : (Fin d₁ → α) → (Fin d₂ → β)` to each row
`A i` of an `N × d₁` matrix `A`, stacking the outputs into an `N × d₂` matrix
(Eqs. 4 and 7 of Arvinte and Tamir). -/
def rowwiseApply {N d₁ d₂ : ℕ} {α β : Type*}
    (φ : (Fin d₁ → α) → (Fin d₂ → β)) (A : Matrix (Fin N) (Fin d₁) α) :
    Matrix (Fin N) (Fin d₂) β :=
  Matrix.of fun i j => φ (A i) j

/-- Entrywise evaluation of `rowwiseApply`. -/
@[simp]
theorem rowwiseApply_apply {N d₁ d₂ : ℕ} {α β : Type*}
    (φ : (Fin d₁ → α) → (Fin d₂ → β)) (A : Matrix (Fin N) (Fin d₁) α)
    (i : Fin N) (j : Fin d₂) :
    rowwiseApply φ A i j = φ (A i) j :=
  rfl

/-- Each row of `rowwiseApply φ A` equals `φ` applied to the corresponding row of `A`. -/
theorem rowwiseApply_row {N d₁ d₂ : ℕ} {α β : Type*}
    (φ : (Fin d₁ → α) → (Fin d₂ → β)) (A : Matrix (Fin N) (Fin d₁) α) (i : Fin N) :
    rowwiseApply φ A i = φ (A i) :=
  rfl

/-- Sequential row-wise maps compose row-wise. -/
theorem rowwiseApply_comp {N d₁ d₂ d₃ : ℕ} {α β γ : Type*}
    (ψ : (Fin d₂ → β) → (Fin d₃ → γ)) (φ : (Fin d₁ → α) → (Fin d₂ → β))
    (A : Matrix (Fin N) (Fin d₁) α) :
    rowwiseApply ψ (rowwiseApply φ A) = rowwiseApply (ψ ∘ φ) A :=
  rfl

/-- Fixed uniform scalar quantizer codebook of size `M` covering `[-a, a]` with equally spaced
levels `-a + 2 * a * (j / (M - 1))` (Sections III-B and IV-A of Arvinte and Tamir). -/
noncomputable def uniformCodebook (a : ℝ) (M : ℕ) (j : Fin M) : ℝ :=
  -a + 2 * a * ((j : ℝ) / ((M - 1 : ℕ) : ℝ))

/-- The initial entry `j = 0` of `uniformCodebook a M` equals `-a` whenever `0 < M`. -/
theorem uniformCodebook_zero {a : ℝ} {M : ℕ} (hM : 0 < M) :
    uniformCodebook a M ⟨0, hM⟩ = -a := by
  simp [uniformCodebook]

/-- The final entry `j = M - 1` of `uniformCodebook a M` equals `a` whenever `2 ≤ M`. -/
theorem uniformCodebook_last {a : ℝ} {M : ℕ} (hM : 2 ≤ M) :
    uniformCodebook a M ⟨M - 1, by omega⟩ = a := by
  unfold uniformCodebook
  have hne : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [div_self hne]
  ring

/-- Every entry of `uniformCodebook a M` lies in `[-a, a]` when `0 < a` and `2 ≤ M`. -/
theorem uniformCodebook_mem_Icc {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 2 ≤ M) (j : Fin M) :
    uniformCodebook a M j ∈ Set.Icc (-a) a := by
  unfold uniformCodebook
  have hden_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_le : (j : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_pred_of_lt j.isLt
  have hfrac_nonneg : 0 ≤ (j : ℝ) / ((M - 1 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hden_pos.le
  have hfrac_le_one : (j : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hden_pos).mpr hj_le
  constructor <;> nlinarith

/-- `uniformCodebook a M` is strictly increasing for `0 < a` and `2 ≤ M`. -/
theorem strictMono_uniformCodebook {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 2 ≤ M) :
    StrictMono (uniformCodebook a M) := by
  intro i j hij
  unfold uniformCodebook
  have hden_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hdiv : (i : ℝ) / ((M - 1 : ℕ) : ℝ) < (j : ℝ) / ((M - 1 : ℕ) : ℝ) :=
    div_lt_div_of_pos_right hij' hden_pos
  nlinarith

/-- Straight-through estimator backward pass `z_{Q, bw} = c + z` where `c = sg[Q(z) - z]` is
treated as a constant detached from automatic differentiation (Eq. 5 of Arvinte and Tamir). -/
def straightThroughBackward (c z : ℝ) : ℝ :=
  c + z

/-- Unfolding lemma for `straightThroughBackward`. -/
@[simp]
theorem straightThroughBackward_def (c z : ℝ) : straightThroughBackward c z = c + z :=
  rfl

/-- At the detached residual `c = Q z - z`, `straightThroughBackward` agrees with the forward
quantizer value `Q z`. -/
theorem straightThroughBackward_eval (Q : ℝ → ℝ) (z : ℝ) :
    straightThroughBackward (Q z - z) z = Q z :=
  sub_add_cancel (Q z) z

/-- The derivative of `straightThroughBackward c` with respect to `z` is identically `1`
(Section III-B of Arvinte and Tamir). -/
theorem hasDerivAt_straightThroughBackward (c z : ℝ) :
    HasDerivAt (straightThroughBackward c) 1 z := by
  convert (hasDerivAt_id z).const_add c using 1
  rfl

/-- End-to-end training loss `L = D(Λ, Λtilde) + α * H` combining sample-weighted soft-bit
reconstruction distortion and soft-entropy regularization (Eq. 8 of Arvinte and Tamir). -/
noncomputable def endToEndLoss {N K : ℕ} (ε α : ℝ)
    (Λ Λtilde : Matrix (Fin N) (Fin K) ℝ) (entropy : ℝ) : ℝ :=
  weightedMSEDistortion ε Λ Λtilde + α * entropy

/-- Unfolding lemma for `endToEndLoss`. -/
@[simp]
theorem endToEndLoss_def {N K : ℕ} (ε α : ℝ)
    (Λ Λtilde : Matrix (Fin N) (Fin K) ℝ) (entropy : ℝ) :
    endToEndLoss ε α Λ Λtilde entropy = weightedMSEDistortion ε Λ Λtilde + α * entropy :=
  rfl

/-- When the rate-distortion trade-off weight `α = 0`, `endToEndLoss` reduces to
`weightedMSEDistortion`. -/
theorem endToEndLoss_zero_alpha {N K : ℕ} (ε : ℝ)
    (Λ Λtilde : Matrix (Fin N) (Fin K) ℝ) (entropy : ℝ) :
    endToEndLoss ε 0 Λ Λtilde entropy = weightedMSEDistortion ε Λ Λtilde := by
  simp [endToEndLoss]

/-- Nonnegativity of `endToEndLoss` when `ε > 0`, `α ≥ 0`, and `entropy ≥ 0`. -/
theorem endToEndLoss_nonneg {N K : ℕ} {ε α entropy : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hH : 0 ≤ entropy)
    (Λ Λtilde : Matrix (Fin N) (Fin K) ℝ) :
    0 ≤ endToEndLoss ε α Λ Λtilde entropy :=
  add_nonneg (weightedMSEDistortion_nonneg hε Λ Λtilde) (mul_nonneg hα hH)

/-- For nonnegative `α` and `entropy`, `endToEndLoss` upper-bounds `weightedMSEDistortion`. -/
theorem endToEndLoss_ge_distortion {N K : ℕ} {ε α entropy : ℝ}
    (hα : 0 ≤ α) (hH : 0 ≤ entropy)
    (Λ Λtilde : Matrix (Fin N) (Fin K) ℝ) :
    weightedMSEDistortion ε Λ Λtilde ≤ endToEndLoss ε α Λ Λtilde entropy := by
  unfold endToEndLoss
  linarith [mul_nonneg hα hH]

end EncoderQuantizerDecoder

end Papers.arxiv_2110_09541
