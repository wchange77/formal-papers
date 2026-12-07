module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabuzima Nayak, Ripon Patgiri, "countBF: A
   General-purpose High Accuracy and Space Efficient Counting Bloom Filter", arXiv:2106.04364,
   https://arxiv.org/abs/2106.04364. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2106_04364.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# countBF: False-Positive Probability, Memory Requirement, and Prime-Dimension CRT Analysis

This module formalizes Section 4 (`Analysis`, `main.tex:1001-1005`) and the prime-dimension
addressing and memory-decomposition formulas of Section 2 (`main.tex:65, 74`) and Section 3
(`main.tex:999`) of Sabuzima Nayak and Ripon Patgiri, *"countBF: A General-purpose High Accuracy
and Space Efficient Counting Bloom Filter"* (`arXiv:2106.04364`).

## Main definitions

* `Papers.arxiv_2106_04364.primeDimX`, `Papers.arxiv_2106_04364.primeDimY`,
  `Papers.arxiv_2106_04364.layoutOfPrimeIndex`:
  prime-array dimension selection `X = PN_{i+3}`, `Y = PN_{i-3}` (`main.tex:1003`).
* `Papers.arxiv_2106_04364.usableBits`, `Papers.arxiv_2106_04364.totalWastedBits`,
  `Papers.arxiv_2106_04364.totalMB`:
  total bit allocation, counter-usable bits, wasted remainder bits, and megabyte formula
  `X * Y * β / (8 * 1024 * 1024)` (`main.tex:74, 999, 1003`).
* `Papers.arxiv_2106_04364.addr2D`, `Papers.arxiv_2106_04364.addr3D`:
  modular 2D cell-addressing and 3D counter-addressing maps (`main.tex:97, 135, 170, 1005`).
* `Papers.arxiv_2106_04364.bloomFPP`, `Papers.arxiv_2106_04364.optimalHashCount`,
  `Papers.arxiv_2106_04364.bloomMemoryRequirement`:
  the Bloom filter false-positive probability `(1 - exp(-k * n / m)) ^ k`, optimal hash count
  `k = (m / n) * log 2`, and memory requirement `m = -(n * log ε) / (log 2) ^ 2` (`main.tex:1003`).

## Main results

* `Papers.arxiv_2106_04364.primeDimY_lt_primeDimX`,
  `Papers.arxiv_2106_04364.coprime_primeDimX_primeDimY`:
  distinctness, primality, and coprimality of the selected dimensions `X = PN_{i+3}` and
  `Y = PN_{i-3}`.
* `Papers.arxiv_2106_04364.addr2D_bijective`,
  `Papers.arxiv_2106_04364.addr3D_bijective_iff`:
  Chinese Remainder Theorem characterization of 2D cell coverage (always bijective) and 3D
  counter-space coverage (bijective iff `gcd(x, η) = 1` and `gcd(y, η) = 1`).
* `Papers.arxiv_2106_04364.prob_bit_unset_eq`,
  `Papers.arxiv_2106_04364.one_sub_inv_pow_le_exp`,
  `Papers.arxiv_2106_04364.prob_bit_set_ge`:
  exact single-bit unset probability `(1 - 1 / m) ^ (k * n)` and exponential bound
  `≤ exp(-(k * n) / m)`.
* `Papers.arxiv_2106_04364.bloomFPP_optimal_le`,
  `Papers.arxiv_2106_04364.log_bloomFPP_optimal`,
  `Papers.arxiv_2106_04364.bloomFPP_optimal_eq_iff`:
  global optimality of `k* = (m / n) * log 2` minimizing `bloomFPP m n k` over all `k > 0`,
  together with `log ε = -(m / n) * (log 2) ^ 2` and `m = -(n * log ε) / (log 2) ^ 2`.
-/

public section

namespace Papers.arxiv_2106_04364

/-! ### Prime-dimension selection and memory decomposition (`main.tex:65, 74, 999, 1003`) -/

/-- Prime dimension `X = PN_{i + 3}` selected from the sequence of primes (`main.tex:1003`). -/
noncomputable def primeDimX (i : ℕ) : ℕ := Nat.nth Nat.Prime (i + 3)

/-- Prime dimension `Y = PN_{i - 3}` selected from the sequence of primes (`main.tex:1003`). -/
noncomputable def primeDimY (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 3)

/-- `primeDimX i` is always prime. -/
theorem prime_primeDimX (i : ℕ) : Nat.Prime (primeDimX i) := by
  unfold primeDimX
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 3)

/-- `primeDimY i` is always prime. -/
theorem prime_primeDimY (i : ℕ) : Nat.Prime (primeDimY i) := by
  unfold primeDimY
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i - 3)

/-- `primeDimY i` is strictly smaller than `primeDimX i` for every index `i`. -/
theorem primeDimY_lt_primeDimX (i : ℕ) : primeDimY i < primeDimX i := by
  unfold primeDimX primeDimY
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- The chosen prime dimensions `X = PN_{i+3}` and `Y = PN_{i-3}` are always distinct. -/
theorem primeDimX_ne_primeDimY (i : ℕ) : primeDimX i ≠ primeDimY i :=
  ne_of_gt (primeDimY_lt_primeDimX i)

/-- The chosen prime dimensions `X` and `Y` are always coprime. -/
theorem coprime_primeDimX_primeDimY (i : ℕ) : Nat.Coprime (primeDimX i) (primeDimY i) :=
  (Nat.coprime_primes (prime_primeDimX i) (prime_primeDimY i)).mpr (primeDimX_ne_primeDimY i)

/-- Construct a `CountBFLayout` directly from cell width `β`, counter width `α`, and prime
index `i` using `X = PN_{i+3}`, `Y = PN_{i-3}` (`main.tex:1003`). -/
noncomputable def layoutOfPrimeIndex (β α i : ℕ) (hα : 1 ≤ α) (hαβ : α ≤ β) :
    CountBFLayout where
  cellBits := β
  counterBits := α
  dimX := primeDimX i
  dimY := primeDimY i
  counterBits_pos := hα
  counterBits_le_cellBits := hαβ
  prime_dimX := prime_primeDimX i
  prime_dimY := prime_primeDimY i
  dimX_ne_dimY := primeDimX_ne_primeDimY i

/-- Total bits actively used by counters across all `x * y` cells. -/
def usableBits (L : CountBFLayout) : ℕ := L.dimX * L.dimY * (L.counterBits * L.eta)

/-- Total unused (wasted) padding bits across all `x * y` cells (`main.tex:74, 999`). -/
def totalWastedBits (L : CountBFLayout) : ℕ := L.dimX * L.dimY * L.wastedBits

/-- Total memory consumption in megabytes `X * Y * β / (8 * 1024 * 1024)` (`main.tex:1003`). -/
noncomputable def totalMB (L : CountBFLayout) : ℝ :=
  (L.totalBits : ℝ) / (8 * 1024 * 1024)

/-- Exact partition of total allocated bits into counter-usable bits and wasted remainder bits. -/
theorem usableBits_add_totalWastedBits (L : CountBFLayout) :
    usableBits L + totalWastedBits L = L.totalBits := by
  unfold usableBits totalWastedBits
  rw [CountBFLayout.totalBits_eq, ← Nat.mul_add]
  have hpart : L.counterBits * L.eta + L.wastedBits = L.cellBits :=
    mul_countersPerCell_add_wastedBitsPerCell L.cellBits L.counterBits
  rw [hpart]

/-- Equivalent form of `totalMB` with denominator `8388608` bits per megabyte. -/
theorem totalMB_eq (L : CountBFLayout) :
    totalMB L = ((L.dimX * L.dimY * L.cellBits : ℕ) : ℝ) / 8388608 := by
  unfold totalMB
  rw [CountBFLayout.totalBits_eq]
  norm_num

/-! ### Prime-dimension CRT addressing theorems (`main.tex:65, 97, 1005`) -/

/-- The 2D cell-addressing map `h ↦ (h % x, h % y)` on one period `Fin (x * y)`. -/
def addr2D (L : CountBFLayout) (h : Fin (L.dimX * L.dimY)) : Fin L.dimX × Fin L.dimY :=
  (L.rowIndex h.val, L.colIndex h.val)

/-- The 3D counter-addressing map `h ↦ (h % x, h % y, h % η)` on one period
`Fin (x * y * η)`. -/
def addr3D (L : CountBFLayout) (h : Fin L.totalCounters) : L.Addr :=
  L.addr h.val

/-- Semantic evaluation of `addr3D L`. -/
@[simp]
theorem addr3D_apply (L : CountBFLayout) (h : Fin L.totalCounters) :
    addr3D L h = L.addr h.val := by rfl

/-- Because `x` and `y` are distinct primes, they are coprime. -/
theorem coprime_dimX_dimY (L : CountBFLayout) : Nat.Coprime L.dimX L.dimY :=
  (Nat.coprime_primes L.prime_dimX L.prime_dimY).mpr L.dimX_ne_dimY

/-- Chinese Remainder Theorem for the 2D array: `(h % x, h % y)` is always a bijection from
`Fin (x * y)` onto `Fin x × Fin y` (`main.tex:65, 1005`). -/
theorem addr2D_bijective (L : CountBFLayout) : Function.Bijective (addr2D L) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro a b hab
  have hx : a.val ≡ b.val [MOD L.dimX] := by
    have h1 := congrArg (fun p ↦ p.1.val) hab
    simpa [addr2D, Nat.ModEq] using h1
  have hy : a.val ≡ b.val [MOD L.dimY] := by
    have h2 := congrArg (fun p ↦ p.2.val) hab
    simpa [addr2D, Nat.ModEq] using h2
  have hxy : a.val ≡ b.val [MOD L.dimX * L.dimY] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (coprime_dimX_dimY L)).mp ⟨hx, hy⟩
  apply Fin.ext
  have ha : a.val % (L.dimX * L.dimY) = a.val := Nat.mod_eq_of_lt a.isLt
  have hb : b.val % (L.dimX * L.dimY) = b.val := Nat.mod_eq_of_lt b.isLt
  simpa [Nat.ModEq, ha, hb] using hxy

/-- Exact Chinese Remainder Theorem characterization of 3D counter-space coverage:
`h ↦ (h % x, h % y, h % η)` bijects `Fin (x * y * η)` onto `Fin x × Fin y × Fin η`
if and only if `x` and `y` are both coprime to `η`. -/
theorem addr3D_bijective_iff (L : CountBFLayout) :
    Function.Bijective (addr3D L) ↔ Nat.Coprime L.dimX L.eta ∧ Nat.Coprime L.dimY L.eta := by
  constructor
  · intro hbij
    have hinj := hbij.1
    constructor
    · by_contra hnc
      have hdvd : L.dimX ∣ L.eta := not_not.mp (L.prime_dimX.coprime_iff_not_dvd.not.mp hnc)
      let m : ℕ := L.dimY * L.eta
      have hm_pos : 0 < m := Nat.mul_pos L.dimY_pos L.eta_pos
      have hm_lt : m < L.totalCounters := by
        rw [CountBFLayout.totalCounters_eq]
        have h1 : 1 < L.dimX := L.prime_dimX.one_lt
        have hmul : 1 * (L.dimY * L.eta) < L.dimX * (L.dimY * L.eta) :=
          Nat.mul_lt_mul_of_pos_right h1 hm_pos
        simpa [m, Nat.mul_assoc] using hmul
      have h0_lt : 0 < L.totalCounters := lt_trans hm_pos hm_lt
      have heq : addr3D L ⟨m, hm_lt⟩ = addr3D L ⟨0, h0_lt⟩ := by
        unfold addr3D
        simp only [CountBFLayout.addr_eq]
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · simp only [CountBFLayout.rowIndex_val, Nat.zero_mod]
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd L.dimY)
        · simp only [CountBFLayout.colIndex_val, Nat.zero_mod]
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_right L.dimY L.eta)
        · simp only [CountBFLayout.slotIndex_val, Nat.zero_mod]
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_left L.eta L.dimY)
      have hfin := hinj heq
      have hm0 : m = 0 := congrArg Fin.val hfin
      omega
    · by_contra hnc
      have hdvd : L.dimY ∣ L.eta := not_not.mp (L.prime_dimY.coprime_iff_not_dvd.not.mp hnc)
      let m : ℕ := L.dimX * L.eta
      have hm_pos : 0 < m := Nat.mul_pos L.dimX_pos L.eta_pos
      have hm_lt : m < L.totalCounters := by
        rw [CountBFLayout.totalCounters_eq]
        have h1 : 1 < L.dimY := L.prime_dimY.one_lt
        have hmul : 1 * (L.dimX * L.eta) < L.dimY * (L.dimX * L.eta) :=
          Nat.mul_lt_mul_of_pos_right h1 hm_pos
        have hcomm : L.dimY * (L.dimX * L.eta) = L.dimX * L.dimY * L.eta := by ring
        simpa [m, hcomm] using hmul
      have h0_lt : 0 < L.totalCounters := lt_trans hm_pos hm_lt
      have heq : addr3D L ⟨m, hm_lt⟩ = addr3D L ⟨0, h0_lt⟩ := by
        unfold addr3D
        simp only [CountBFLayout.addr_eq]
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · simp only [CountBFLayout.rowIndex_val, Nat.zero_mod]
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_right L.dimX L.eta)
        · simp only [CountBFLayout.colIndex_val, Nat.zero_mod]
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd L.dimX)
        · simp only [CountBFLayout.slotIndex_val, Nat.zero_mod]
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_left L.eta L.dimX)
      have hfin := hinj heq
      have hm0 : m = 0 := congrArg Fin.val hfin
      omega
  · rintro ⟨hxη, hyη⟩
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [CountBFLayout.totalCounters_eq, Nat.mul_assoc]⟩
    intro a b hab
    have hx : a.val ≡ b.val [MOD L.dimX] := by
      have h1 := congrArg (fun p ↦ p.1.val) hab
      simpa [addr3D, CountBFLayout.addr_eq, Nat.ModEq] using h1
    have hy : a.val ≡ b.val [MOD L.dimY] := by
      have h2 := congrArg (fun p ↦ p.2.1.val) hab
      simpa [addr3D, CountBFLayout.addr_eq, Nat.ModEq] using h2
    have hη : a.val ≡ b.val [MOD L.eta] := by
      have h3 := congrArg (fun p ↦ p.2.2.val) hab
      simpa [addr3D, CountBFLayout.addr_eq, Nat.ModEq] using h3
    have hxy : a.val ≡ b.val [MOD L.dimX * L.dimY] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (coprime_dimX_dimY L)).mp ⟨hx, hy⟩
    have hxyη : a.val ≡ b.val [MOD L.dimX * L.dimY * L.eta] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (hxη.mul_left hyη)).mp ⟨hxy, hη⟩
    apply Fin.ext
    have ha : a.val % (L.dimX * L.dimY * L.eta) = a.val := Nat.mod_eq_of_lt a.isLt
    have hb : b.val % (L.dimX * L.dimY * L.eta) = b.val := Nat.mod_eq_of_lt b.isLt
    simpa [Nat.ModEq, ha, hb] using hxyη

/-- Sufficient condition for full counter-space bijectivity: whenever `η < x` and `η < y`,
`addr3D L` is a bijection (`x` and `y` are primes larger than `η`, hence cannot divide `η`). -/
theorem addr3D_bijective_of_eta_lt (L : CountBFLayout)
    (hx : L.eta < L.dimX) (hy : L.eta < L.dimY) :
    Function.Bijective (addr3D L) := by
  rw [addr3D_bijective_iff]
  exact ⟨L.prime_dimX.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt L.eta_pos hx),
         L.prime_dimY.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt L.eta_pos hy)⟩

/-! ### Exact single-bit probability and exponential bound (`main.tex:1003`) -/

/-- Exact probability that a fixed bit/counter `c : Fin m` is not set by any of `k` independent
uniform hash functions applied to `n` items (`main.tex:1003`): `(1 - 1 / m) ^ (k * n)`. -/
theorem prob_bit_unset_eq (m k n : ℕ) [NeZero m] (c : Fin m) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin k → Fin m)).toOuterMeasure
      { f | ∀ (i : Fin n) (j : Fin k), f i j ≠ c }).toReal =
      (1 - 1 / (m : ℝ)) ^ (k * n) := by
  have : Nonempty (Fin m) := ⟨c⟩
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard : (Finset.univ.filter fun f : Fin n → Fin k → Fin m ↦
      ∀ (i : Fin n) (j : Fin k), f i j ≠ c).card = (m - 1) ^ (k * n) := by
    let e : { f : Fin n → Fin k → Fin m // ∀ i j, f i j ≠ c } ≃
        (Fin n → Fin k → { x : Fin m // x ≠ c }) :=
      { toFun := fun ⟨f, hf⟩ i j ↦ ⟨f i j, hf i j⟩
        invFun := fun g ↦ ⟨fun i j ↦ (g i j).val, fun i j ↦ (g i j).property⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e]
    simp only [Fintype.card_pi, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, Nat.mul_comm]
  simp only [Set.mem_ofPred_eq]
  rw [hcard]
  have htot : Fintype.card (Fin n → Fin k → Fin m) = m ^ (k * n) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, Nat.mul_comm]
  rw [htot]
  have hm1 : 1 ≤ m := NeZero.one_le
  push_cast [Nat.cast_sub hm1]
  rw [← div_pow, sub_div, div_self (ne_of_gt hm)]

/-- Standard exponential upper bound (`main.tex:1003`):
`(1 - 1 / m) ^ (k * n) ≤ exp(-(k * n) / m)` for all `m > 0`. -/
theorem one_sub_inv_pow_le_exp {m : ℕ} (hm : 0 < m) (k n : ℕ) :
    (1 - 1 / (m : ℝ)) ^ (k * n) ≤ Real.exp (-((k * n : ℝ) / m)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1m : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hnonneg : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hmR]
    exact h1m
  have hbase : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (m : ℝ)))
    linarith
  calc
    (1 - 1 / (m : ℝ)) ^ (k * n)
      ≤ (Real.exp (-(1 / (m : ℝ)))) ^ (k * n) := pow_le_pow_left₀ hnonneg hbase (k * n)
    _ = Real.exp ((k * n : ℕ) * (-(1 / (m : ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (-((k * n : ℝ) / m)) := by
      congr 1
      push_cast
      ring

/-- Lower bound on the single-bit set probability (`main.tex:1003`):
`1 - exp(-(k * n) / m) ≤ P(bit c is set)`. -/
theorem prob_bit_set_ge (m k n : ℕ) [NeZero m] (c : Fin m) :
    1 - Real.exp (-((k * n : ℝ) / m)) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin k → Fin m)).toOuterMeasure
        { f | ∃ (i : Fin n) (j : Fin k), f i j = c }).toReal := by
  have : Nonempty (Fin m) := ⟨c⟩
  have hunset := prob_bit_unset_eq m k n c
  have hexp := one_sub_inv_pow_le_exp (NeZero.pos m) k n
  have hsum :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin k → Fin m)).toOuterMeasure
        { f | ∃ (i : Fin n) (j : Fin k), f i j = c }).toReal +
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin k → Fin m)).toOuterMeasure
        { f | ∀ (i : Fin n) (j : Fin k), f i j ≠ c }).toReal = 1 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin n → Fin k → Fin m) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [← add_div, div_eq_one_iff_eq (ne_of_gt htot_pos)]
    norm_cast
    simp only [Set.mem_ofPred_eq]
    have hcomp :
        (Finset.univ.filter fun f : Fin n → Fin k → Fin m ↦
          ∃ (i : Fin n) (j : Fin k), f i j = c) =
        (Finset.univ.filter fun f : Fin n → Fin k → Fin m ↦
          ¬ ∀ (i : Fin n) (j : Fin k), f i j ≠ c) := by
      ext f
      simp
    rw [hcomp, Nat.add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  linarith

/-! ### Asymptotic Bloom filter FPP optimization and memory formula (`main.tex:1003`) -/

/-- Asymptotic Bloom filter false-positive probability `ε = (1 - exp(-k * n / m)) ^ k`
(`main.tex:1003`). -/
noncomputable def bloomFPP (m n k : ℝ) : ℝ :=
  (1 - Real.exp (-(k * n) / m)) ^ k

/-- Optimal number of hash functions `k* = (m / n) * log 2` (`main.tex:1003`). -/
noncomputable def optimalHashCount (m n : ℝ) : ℝ :=
  (m / n) * Real.log 2

/-- Conventional Bloom filter bit-memory requirement `m = -(n * log ε) / (log 2) ^ 2`
(`main.tex:1003`). -/
noncomputable def bloomMemoryRequirement (n ε : ℝ) : ℝ :=
  -(n * Real.log ε) / (Real.log 2) ^ 2

/-- Auxiliary symmetry-derivative function `N(p) = (1 - p) log(1 - p) - p log p`. -/
private noncomputable def auxN (p : ℝ) : ℝ :=
  (1 - p) * Real.log (1 - p) - p * Real.log p

private theorem auxN_zero : auxN 0 = 0 := by
  unfold auxN
  simp

private theorem auxN_half : auxN (1 / 2) = 0 := by
  unfold auxN
  have h1 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h1]
  ring

private theorem continuous_auxN : Continuous auxN := by
  unfold auxN
  have h1 : Continuous fun p : ℝ ↦ (1 - p) * Real.log (1 - p) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact h1.sub Real.continuous_mul_log

private theorem hasDerivAt_auxN {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt auxN (-(2 + Real.log (p * (1 - p)))) p := by
  unfold auxN
  have h1p : 0 < 1 - p := by linarith
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
    (hasDerivAt_id p).const_sub (1 : ℝ)
  have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - p)) p :=
    hsub.log (ne_of_gt h1p)
  have hterm1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - p) + (1 - p) * ((-1) / (1 - p))) p :=
    hsub.mul hlog1
  have hlog2 : HasDerivAt Real.log (1 / p) p := by
    simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hp0)
  have hterm2 : HasDerivAt (fun x : ℝ ↦ x * Real.log x)
      (1 * Real.log p + p * (1 / p)) p :=
    (hasDerivAt_id p).mul hlog2
  have hdiff := hterm1.sub hterm2
  convert hdiff using 1
  rw [Real.log_mul (ne_of_gt hp0) (ne_of_gt h1p)]
  field_simp [ne_of_gt hp0, ne_of_gt h1p]
  ring

/-- `auxN p ≥ 0` on `(0, 1/2]`, proved directly by the Mean Value Theorem and strict
monotonicity of `p ↦ p * (1 - p)` on `(0, 1/2)`. -/
private theorem auxN_nonneg {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    0 ≤ auxN p := by
  rcases eq_or_lt_of_le hp_half with rfl | hlt
  · rw [auxN_half]
  · by_contra hneg
    have hNp : auxN p < 0 := lt_of_not_ge hneg
    have hmvt1 : ∃ c₁ ∈ Set.Ioo (0 : ℝ) p,
        -(2 + Real.log (c₁ * (1 - c₁))) = (auxN p - auxN 0) / (p - 0) :=
      exists_hasDerivAt_eq_slope auxN (fun x ↦ -(2 + Real.log (x * (1 - x)))) hp0
        continuous_auxN.continuousOn
        (fun x hx ↦ hasDerivAt_auxN hx.1 (by linarith [hx.2]))
    have hmvt2 : ∃ c₂ ∈ Set.Ioo p (1 / 2),
        -(2 + Real.log (c₂ * (1 - c₂))) = (auxN (1 / 2) - auxN p) / (1 / 2 - p) :=
      exists_hasDerivAt_eq_slope auxN (fun x ↦ -(2 + Real.log (x * (1 - x)))) hlt
        continuous_auxN.continuousOn
        (fun x hx ↦ hasDerivAt_auxN (lt_trans hp0 hx.1) (by linarith [hx.2]))
    rcases hmvt1 with ⟨c₁, hc₁, hslope1⟩
    rcases hmvt2 with ⟨c₂, hc₂, hslope2⟩
    have hneg1 : -(2 + Real.log (c₁ * (1 - c₁))) < 0 := by
      rw [hslope1, auxN_zero, sub_zero, sub_zero]
      exact div_neg_of_neg_of_pos hNp hp0
    have hpos2 : 0 < -(2 + Real.log (c₂ * (1 - c₂))) := by
      rw [hslope2, auxN_half, zero_sub]
      exact div_pos (neg_pos.mpr hNp) (by linarith)
    have hprod_pos1 : 0 < c₁ * (1 - c₁) := mul_pos hc₁.1 (by linarith [hc₁.2])
    have hprod_lt : c₁ * (1 - c₁) < c₂ * (1 - c₂) := by
      have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
      have hsum : c₁ + c₂ < 1 := by linarith [hc₁.2, hc₂.2]
      nlinarith
    have hlog_lt : Real.log (c₁ * (1 - c₁)) < Real.log (c₂ * (1 - c₂)) :=
      Real.log_lt_log hprod_pos1 hprod_lt
    linarith

/-- Key logarithmic inequality underlying Bloom filter optimality:
`log p * log (1 - p) ≤ (log 2) ^ 2` for every `p ∈ (0, 1)`. -/
theorem log_mul_log_one_sub_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.log p * Real.log (1 - p) ≤ (Real.log 2) ^ 2 := by
  have hhalf_eq : Real.log (1 / 2 : ℝ) * Real.log (1 - 1 / 2 : ℝ) = (Real.log 2) ^ 2 := by
    have h1 : (1 - 1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [h1, one_div, Real.log_inv]
    ring
  suffices hleft : ∀ q : ℝ, 0 < q → q ≤ 1 / 2 →
      Real.log q * Real.log (1 - q) ≤ (Real.log 2) ^ 2 by
    by_cases hle : p ≤ 1 / 2
    · exact hleft p hp0 hle
    · have h1p0 : 0 < 1 - p := by linarith
      have h1ple : 1 - p ≤ 1 / 2 := by linarith
      have hsym : Real.log p * Real.log (1 - p) = Real.log (1 - p) * Real.log (1 - (1 - p)) := by
        have : 1 - (1 - p) = p := by ring
        rw [this, mul_comm]
      rw [hsym]
      exact hleft (1 - p) h1p0 h1ple
  intro q hq0 hqle
  rcases eq_or_lt_of_le hqle with rfl | hqlt
  · rw [hhalf_eq]
  · rw [← hhalf_eq]
    let g : ℝ → ℝ := fun x ↦ Real.log x * Real.log (1 - x)
    let g' : ℝ → ℝ := fun x ↦ auxN x / (x * (1 - x))
    have hderiv : ∀ x ∈ Set.Ioo q (1 / 2), HasDerivAt g (g' x) x := by
      intro x hx
      have hx0 : 0 < x := lt_trans hq0 hx.1
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hd1 : HasDerivAt Real.log (1 / x) x := by
        simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hx0)
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        (hasDerivAt_id x).const_sub (1 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - x)) x :=
        hsub.log (ne_of_gt h1x)
      have hmul := hd1.mul hd2
      convert hmul using 1
      unfold g' auxN
      field_simp [ne_of_gt hx0, ne_of_gt h1x]
      ring
    have hcont : ContinuousOn g (Set.Icc q (1 / 2)) := by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hq0 hx.1)
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      exact ((Real.continuousAt_log hx0).mul
        ((Real.continuousAt_log h1x).comp
          (continuousAt_const.sub continuousAt_id))).continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hqlt hcont hderiv
    have hc0 : 0 < c := lt_trans hq0 hc.1
    have hc12 : c ≤ 1 / 2 := le_of_lt hc.2
    have hN : 0 ≤ auxN c := auxN_nonneg hc0 hc12
    have hden : 0 < c * (1 - c) := mul_pos hc0 (by linarith [hc.2])
    have hg'_nonneg : 0 ≤ g' c := div_nonneg hN (le_of_lt hden)
    have hdiff_nonneg : 0 ≤ (g (1 / 2) - g q) / (1 / 2 - q) := by
      rw [← hslope]
      exact hg'_nonneg
    have hnum_nonneg : 0 ≤ g (1 / 2) - g q := by
      have hpos : 0 < 1 / 2 - q := by linarith
      exact (div_nonneg_iff.mp hdiff_nonneg).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    dsimp only [g] at hnum_nonneg
    linarith

/-- Evaluation of `bloomFPP` at the optimal hash count `k* = (m / n) * log 2` (`main.tex:1003`):
`bloomFPP m n k* = (1 / 2) ^ k*`. -/
theorem bloomFPP_optimal (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    bloomFPP m n (optimalHashCount m n) = (1 / 2 : ℝ) ^ (optimalHashCount m n) := by
  unfold bloomFPP optimalHashCount
  have harg : -(((m / n) * Real.log 2) * n) / m = -Real.log 2 := by
    field_simp [ne_of_gt hm, ne_of_gt hn]
  rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Logarithm of the optimal false-positive probability (`main.tex:1003`):
`log ε = -(m / n) * (log 2) ^ 2`. -/
theorem log_bloomFPP_optimal (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    Real.log (bloomFPP m n (optimalHashCount m n)) = -(m / n) * (Real.log 2) ^ 2 := by
  rw [bloomFPP_optimal m n hm hn, Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2), one_div,
    Real.log_inv]
  unfold optimalHashCount
  ring

/-- Global optimality of `k* = (m / n) * log 2` (`main.tex:1003`): for every `m > 0`, `n > 0`,
and `k > 0`, `bloomFPP m n ((m / n) * log 2) ≤ bloomFPP m n k`. -/
theorem bloomFPP_optimal_le {m n k : ℝ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    bloomFPP m n (optimalHashCount m n) ≤ bloomFPP m n k := by
  let p : ℝ := Real.exp (-(k * n) / m)
  have harg_neg : -(k * n) / m < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos (mul_pos hk hn) hm)
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p < 1 := Real.exp_lt_one_iff.mpr harg_neg
  have h1p : 0 < 1 - p := by linarith
  have hopt_pos : 0 < bloomFPP m n (optimalHashCount m n) := by
    rw [bloomFPP_optimal m n hm hn]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hfpp_pos : 0 < bloomFPP m n k := Real.rpow_pos_of_pos h1p k
  rw [← Real.log_le_log_iff hopt_pos hfpp_pos, log_bloomFPP_optimal m n hm hn]
  unfold bloomFPP
  rw [Real.log_rpow h1p]
  have hlogp : Real.log p = -(k * n) / m := Real.log_exp _
  have hk_eq : k = -(m / n) * Real.log p := by
    rw [hlogp]
    field_simp [ne_of_gt hm, ne_of_gt hn]
  have hlog_eq : k * Real.log (1 - p) = -(m / n) * (Real.log p * Real.log (1 - p)) := by
    rw [hk_eq]
    ring
  rw [hlog_eq]
  have hineq := log_mul_log_one_sub_le hp0 hp1
  have hmn : 0 < m / n := div_pos hm hn
  nlinarith

/-- Exact memory requirement equivalence (`main.tex:1003`): for `m > 0`, `n > 0`, `ε > 0`,
achieving optimal FPP `ε` holds iff `m = -(n * log ε) / (log 2) ^ 2`. -/
theorem bloomFPP_optimal_eq_iff {m n ε : ℝ} (hm : 0 < m) (hn : 0 < n) (hε : 0 < ε) :
    bloomFPP m n (optimalHashCount m n) = ε ↔ m = bloomMemoryRequirement n ε := by
  have hopt_pos : 0 < bloomFPP m n (optimalHashCount m n) := by
    rw [bloomFPP_optimal m n hm hn]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [← Real.log_injOn_pos.eq_iff hopt_pos hε, log_bloomFPP_optimal m n hm hn]
  unfold bloomMemoryRequirement
  constructor
  · intro h
    have hmul : -(m / n) * (Real.log 2) ^ 2 = Real.log ε := h
    field_simp [ne_of_gt hn, hlog2] at hmul ⊢
    linarith
  · intro h
    rw [h]
    field_simp [ne_of_gt hn, hlog2]

end Papers.arxiv_2106_04364
