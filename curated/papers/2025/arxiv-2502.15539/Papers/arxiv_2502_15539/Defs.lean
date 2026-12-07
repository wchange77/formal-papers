module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragnar Groot Koerkamp, "PtrHash: Minimal
   Perfect Hashing at RAM Throughput", arXiv:2502.15539, https://arxiv.org/abs/2502.15539, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2025.21. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PtrHash Core Definitions, Arithmetic Primitives, and Parameter Relations

Core mathematical definitions and basic properties from Sections 1, 2, and 3.1 of
Ragnar Groot Koerkamp, *PtrHash: Minimal Perfect Hashing at RAM Throughput*
(`arXiv:2502.15539`, `main.tex`).

## Main definitions

- `IsPHF` / `IsMPHF`: perfect and minimal perfect hash functions on a finite key set (§1, L163–167).
- `mulHi` / `mulLo` / `hi64` / `lo64` / `relPos`: high/low 64-bit multiplication and relative
  in-part coordinate (§3.1, Eq. `(1)` `eq:partbucket`, L345–364).
- `partFn` / `bucketFn` / `globalBucket`: part, local bucket, and global bucket indices (§3.1,
  L358–375).
- `fxHash` / `pilotHash`: FxHash mixing multiplication on keys and 8-bit pilots (§3.1, Eq. `(3)`,
  L395–408).
- `reducePow2`: power-of-two slot reduction (§3.1, L421–435).
- `numBuckets` / `numParts`: bucket and part count formulas (§3.1, L463–486).

## Main results

- `isMPHF_iff_isPHF` and `card_le_of_isPHF`: pigeonhole equivalence between minimal perfect and
  codomain-`n` perfect hashing.
- `card_bijective_fin_eq_factorial`, `logb_pow_div_factorial_le`, `logb_pow_div_factorial_ge`:
  exact bijection count `n!` out of `n ^ n` functions and quantitative sandwich around
  `n * log₂ e` (§2, L256–263).
- `card_mulHi_fiber_bounds`: equal-sized partition of `[2^w]` into `P` parts by `mulHi`.
- `odd_iff_coprime_two_pow`, `fxHash_bijective_of_odd`, `pilotHash_injective_of_odd`: odd-constant
  multiplication is bijective modulo `2 ^ w`, hence collision-free (§3.1, L405–408).
- `pow2_roundup_empty_frac_lt_half`: rounding `S` to a power of two leaves `< 50%` empty slots
  (§3.1, L432–434).
- `vigna_alpha99_equiv`: algebraic reduction of Vigna's sharding bound at `α = 0.99` to
  `α * S ≥ 80_000 * ln(n / 80_000)` (§3.1, Eq. `(4)`, L475–485).
-/

public section

namespace Papers.arxiv_2502_15539

/-! ### Section 1: Hash Functions, Perfect Hash Functions, and Minimal Perfect Hash Functions -/

/-- A hash function `f : κ → ℕ` is a *perfect hash function* (PHF) on a finite set of keys `K`
into `[m] := {0, …, m - 1}` if it maps every key of `K` into `[m]` and is injective on `K`
(`main.tex:163–165`). -/
def IsPHF {κ : Type*} (K : Finset κ) (m : ℕ) (f : κ → ℕ) : Prop :=
  (∀ k ∈ K, f k < m) ∧ Set.InjOn f K

/-- A hash function `f : κ → ℕ` is a *minimal perfect hash function* (MPHF) on a finite set of
keys `K` of cardinality `n = K.card` if it maps `K` bijectively onto `[n] := {0, …, n - 1}`
(`main.tex:166–167`). -/
def IsMPHF {κ : Type*} (K : Finset κ) (f : κ → ℕ) : Prop :=
  Set.BijOn f K (Finset.range K.card)

/-- Characterization of `IsPHF`. -/
theorem isPHF_iff {κ : Type*} {K : Finset κ} {m : ℕ} {f : κ → ℕ} :
    IsPHF K m f ↔ (∀ k ∈ K, f k < m) ∧ Set.InjOn f K :=
  Iff.rfl

/-- Characterization of `IsMPHF`. -/
theorem isMPHF_iff {κ : Type*} {K : Finset κ} {f : κ → ℕ} :
    IsMPHF K f ↔ Set.BijOn f K (Finset.range K.card) :=
  Iff.rfl

/-- Any perfect hash function on `K` into `[m]` requires `K.card ≤ m` (`main.tex:165`). -/
theorem card_le_of_isPHF {κ : Type*} {K : Finset κ} {m : ℕ} {f : κ → ℕ}
    (hf : IsPHF K m f) : K.card ≤ m := by
  classical
  have hsub : K.image f ⊆ Finset.range m := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (hf.1 k hk)
  calc
    K.card = (K.image f).card := (Finset.card_image_of_injOn hf.2).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

/-- On a finite key set `K` of size `n`, a function `f` is a minimal perfect hash function if and
only if it is a perfect hash function into `[n]` (`main.tex:165–167`). -/
theorem isMPHF_iff_isPHF {κ : Type*} {K : Finset κ} {f : κ → ℕ} :
    IsMPHF K f ↔ IsPHF K K.card f := by
  classical
  constructor
  · intro hf
    exact ⟨fun k hk ↦ Finset.mem_range.mp (hf.mapsTo hk), hf.injOn⟩
  · intro hf
    have hmaps : Set.MapsTo f (K : Set κ) (Finset.range K.card : Set ℕ) := by
      intro k hk
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hf.1 k hk))
    have hsub : K.image f ⊆ Finset.range K.card := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (hf.1 k hk)
    have hcard : (K.image f).card = (Finset.range K.card).card := by
      rw [Finset.card_image_of_injOn hf.2, Finset.card_range]
    have himg : K.image f = Finset.range K.card := Finset.eq_of_subset_of_card_le hsub hcard.ge
    refine ⟨hmaps, hf.2, ?_⟩
    intro y hy
    have hy' : y ∈ K.image f := himg.symm ▸ Finset.mem_coe.mp hy
    rcases Finset.mem_image.mp hy' with ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

/-- The image of `K` under a minimal perfect hash function is `Finset.range K.card`. -/
theorem image_eq_range_of_isMPHF {κ : Type*} [DecidableEq ℕ] {K : Finset κ} {f : κ → ℕ}
    (hf : IsMPHF K f) : K.image f = Finset.range K.card := by
  ext y
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact Finset.mem_range.mp (hf.mapsTo hk)
  · intro hy
    rcases hf.surjOn (Finset.mem_coe.mpr (Finset.mem_range.mpr hy)) with ⟨k, hk, hfk⟩
    exact ⟨k, hk, hfk⟩

/-- A minimal perfect hash function on `K` induces an explicit bijection `K ≃ Fin K.card`
(`main.tex:167`). -/
noncomputable def isMPHF_equivFin {κ : Type*} {K : Finset κ} {f : κ → ℕ}
    (hf : IsMPHF K f) : K ≃ Fin K.card :=
  Equiv.ofBijective
    (fun k : K ↦ ⟨f k.1, Finset.mem_range.mp (hf.mapsTo k.2)⟩)
    ⟨fun a b h ↦ Subtype.ext (hf.injOn a.2 b.2 (congrArg Fin.val h)),
     fun y ↦ by
       rcases hf.surjOn (Finset.mem_coe.mpr (Finset.mem_range.mpr y.2)) with ⟨k, hk, hfk⟩
       exact ⟨⟨k, hk⟩, Fin.ext hfk⟩⟩

/-! ### Section 2: Space Lower Bound Combinatorics (`main.tex:255–263`) -/

/-- Out of the `n ^ n` functions `Fin n → Fin n`, exactly `n!` are bijective (i.e., minimal
perfect hash functions on `Fin n`) (`main.tex:259–260`). -/
theorem card_bijective_fin_eq_factorial (n : ℕ) :
    (Finset.univ.filter fun f : Fin n → Fin n ↦ Function.Bijective f).card = n.factorial := by
  classical
  have hbij :
      Fintype.card { f : Fin n → Fin n // Function.Bijective f } =
        Fintype.card (Equiv.Perm (Fin n)) := by
    refine Fintype.card_congr
      { toFun := fun f ↦ Equiv.ofBijective f.1 f.2
        invFun := fun e ↦ ⟨e, e.bijective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun e ↦ by ext x; rfl }
  rw [← Fintype.card_subtype, hbij, Fintype.card_perm, Fintype.card_fin]

/-- Elementary Stirling-type upper bound `n! ≤ e · n · (n / e) ^ n` for all `n ≥ 1`. -/
theorem factorial_le_exp_mul_pow_div_exp {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hlog : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have hsub : (1 : ℝ) - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have hexp : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) := by
      have hmul : (1 : ℝ) ≤ ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlog hk1_pos.le
        rwa [mul_one_div_cancel hk1_pos.ne'] at this
      have hrew : ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / (k : ℝ)) =
          Real.log ((((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1)) := by
        rw [Real.log_pow]
        push_cast
        rfl
      rw [hrew] at hmul
      calc
        Real.exp 1 ≤ Real.exp (Real.log ((((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1))) :=
          Real.exp_le_exp.mpr hmul
        _ = (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) :=
          Real.exp_log (pow_pos (div_pos hk1_pos hk_pos) _)
    have hstep :
        Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤
          Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
      have h1 : Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k =
          (k : ℝ) ^ (k + 1) / (Real.exp 1) ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          rw [div_pow, pow_succ, pow_succ]
          field_simp [he_pos.ne']
          ring
      have h2 : Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) =
          ((k : ℝ) + 1) ^ (k + 1) / (Real.exp 1) ^ k := by
        rw [div_pow, pow_succ]
        field_simp [he_pos.ne']
        ring
      rw [h1, h2]
      have hexp' : Real.exp 1 * (k : ℝ) ^ (k + 1) ≤ ((k : ℝ) + 1) ^ (k + 1) := by
        rw [div_pow] at hexp
        exact (le_div_iff₀ (pow_pos hk_pos _)).mp hexp
      cases k with
      | zero => omega
      | succ m =>
        rw [div_le_div_iff₀ (pow_pos he_pos _) (pow_pos he_pos _)]
        have hpow_eq : (Real.exp 1) ^ (m + 1) = (Real.exp 1) ^ m * Real.exp 1 := pow_succ _ _
        simp only [Nat.add_sub_cancel]
        rw [hpow_eq]
        nlinarith [pow_pos he_pos m]
    calc
      (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      _ ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left ih hk1_pos.le
      _ ≤ ((k : ℝ) + 1) * (Real.exp 1 * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hstep hk1_pos.le
      _ = Real.exp 1 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
        push_cast
        ring

/-- Upper bound on the information content `log₂(n^n / n!) ≤ n · log₂(e)` (`main.tex:260–261`). -/
theorem logb_pow_div_factorial_le (n : ℕ) :
    Real.logb 2 ((n : ℝ) ^ n / (n.factorial : ℝ)) ≤ (n : ℝ) * Real.logb 2 (Real.exp 1) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
      Real.pow_div_factorial_le_exp (n : ℝ) hn_pos.le n
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hpos : (0 : ℝ) < (n : ℝ) ^ n / (n.factorial : ℝ) := div_pos (pow_pos hn_pos n) hfac_pos
    calc
      Real.logb 2 ((n : ℝ) ^ n / (n.factorial : ℝ))
          ≤ Real.logb 2 (Real.exp (n : ℝ)) := Real.logb_le_logb_of_le h2 hpos hterm
      _ = Real.logb 2 ((Real.exp 1) ^ n) := by rw [← Real.exp_nat_mul, mul_one]
      _ = (n : ℝ) * Real.logb 2 (Real.exp 1) := by rw [Real.logb_pow]

/-- Lower bound `n · log₂(e) - log₂(e · n) ≤ log₂(n^n / n!)` for all `n ≥ 1`, confirming
`log₂(n^n / n!) = n · log₂(e) - O(log n)` (`main.tex:260–261`). -/
theorem logb_pow_div_factorial_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.logb 2 (Real.exp 1) - Real.logb 2 (Real.exp 1 * (n : ℝ)) ≤
      Real.logb 2 ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hupper := factorial_le_exp_mul_pow_div_exp hn
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hratio : (Real.exp 1) ^ n / (Real.exp 1 * (n : ℝ)) ≤ (n : ℝ) ^ n / (n.factorial : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos he_pos hn_pos) hfac_pos]
    have hrhs : (Real.exp 1) ^ n * (n.factorial : ℝ) ≤
        (Real.exp 1) ^ n * (Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) :=
      mul_le_mul_of_nonneg_left hupper (pow_nonneg he_pos.le n)
    have hsimp : (Real.exp 1) ^ n * (Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) =
        (n : ℝ) ^ n * (Real.exp 1 * (n : ℝ)) := by
      rw [div_pow]
      field_simp [he_pos.ne']
    linarith
  have hlhs_pos : (0 : ℝ) < (Real.exp 1) ^ n / (Real.exp 1 * (n : ℝ)) :=
    div_pos (pow_pos he_pos n) (mul_pos he_pos hn_pos)
  calc
    (n : ℝ) * Real.logb 2 (Real.exp 1) - Real.logb 2 (Real.exp 1 * (n : ℝ))
        = Real.logb 2 ((Real.exp 1) ^ n) - Real.logb 2 (Real.exp 1 * (n : ℝ)) := by
          rw [Real.logb_pow]
    _ = Real.logb 2 ((Real.exp 1) ^ n / (Real.exp 1 * (n : ℝ))) :=
          (Real.logb_div (pow_ne_zero n he_pos.ne') (mul_ne_zero he_pos.ne' hn_pos.ne')).symm
    _ ≤ Real.logb 2 ((n : ℝ) ^ n / (n.factorial : ℝ)) :=
          Real.logb_le_logb_of_le h2 hlhs_pos hratio

/-! ### Section 3.1: High/Low Multiplication, Fast-Range Partitioning, and Buckets -/

/-- High bits `⌊(a · b) / 2^w⌋` of the `(2w)`-bit product of `a` and `b` (`main.tex:348–350`). -/
@[expose] def mulHi (w a b : ℕ) : ℕ :=
  (a * b) / 2 ^ w

/-- Low `w` bits `(a · b) mod 2^w` of the product of `a` and `b` (`main.tex:350`). -/
@[expose] def mulLo (w a b : ℕ) : ℕ :=
  (a * b) % 2 ^ w

/-- High 64 bits `hi(a · b) = ⌊(a · b) / 2^64⌋` (`main.tex:348–350`). -/
abbrev hi64 (a b : ℕ) : ℕ :=
  mulHi 64 a b

/-- Low 64 bits `lo(a · b) = (a · b) mod 2^64` (`main.tex:350`). -/
abbrev lo64 (a b : ℕ) : ℕ :=
  mulLo 64 a b

/-- Division formula for `hi64`. -/
theorem hi64_eq_div (a b : ℕ) : hi64 a b = (a * b) / 2 ^ 64 :=
  rfl

/-- Exact Euclidean decomposition `mulHi w a b * 2^w + mulLo w a b = a * b`. -/
theorem mulHi_mul_pow_add_mulLo (w a b : ℕ) :
    mulHi w a b * 2 ^ w + mulLo w a b = a * b := by
  simpa [mulHi, mulLo, Nat.mul_comm] using Nat.div_add_mod (a * b) (2 ^ w)

/-- The low `w` bits of a product are strictly less than `2 ^ w`. -/
theorem mulLo_lt (w a b : ℕ) : mulLo w a b < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

/-- Fast-range bound: if `h < 2 ^ w` and `0 < P`, then `mulHi w P h < P` (`main.tex:348`). -/
theorem mulHi_lt {w P h : ℕ} (hP : 0 < P) (hh : h < 2 ^ w) : mulHi w P h < P := by
  rw [mulHi, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]
  exact Nat.mul_lt_mul_of_pos_left hh hP

/-- `mulHi w P` is monotone in its second argument. -/
theorem mulHi_mono_right (w P : ℕ) : Monotone (mulHi w P) := by
  intro a b hab
  exact Nat.div_le_div_right (Nat.mul_le_mul_left P hab)

/-- Exact interval characterization of the `p`-th fast-range fiber. -/
theorem mulHi_eq_iff {w P h p : ℕ} :
    mulHi w P h = p ↔ p * 2 ^ w ≤ P * h ∧ P * h < (p + 1) * 2 ^ w := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  constructor
  · intro heq
    have hdiv := mulHi_mul_pow_add_mulLo w P h
    have hmod := mulLo_lt w P h
    rw [heq] at hdiv
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    rw [mulHi]
    have hge : p ≤ (P * h) / 2 ^ w := (Nat.le_div_iff_mul_le hpos).mpr hlo
    have hlt : (P * h) / 2 ^ w < p + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
    omega

/-- Exact interval characterization for `hi64`. -/
theorem hi64_eq_iff {P h p : ℕ} :
    hi64 P h = p ↔ p * 2 ^ 64 ≤ P * h ∧ P * h < (p + 1) * 2 ^ 64 :=
  mulHi_eq_iff

private theorem le_mul_iff_ceil_le {X P h : ℕ} (hP : 0 < P) :
    X ≤ P * h ↔ (X + P - 1) / P ≤ h := by
  have h1 : (X + P - 1) / P ≤ h ↔ X + P - 1 < (h + 1) * P := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hP]
  rw [h1]
  have hmul : (h + 1) * P = P * h + P := by ring
  omega

/-- Equal-partition property of fast-range (`main.tex:346–348`): every part `p ∈ [P]` receives
either `⌊2^w / P⌋` or `⌈2^w / P⌉` hash values from `[2^w]`. -/
theorem card_mulHi_fiber_bounds {w P p : ℕ} (hP : 0 < P) (hp : p < P) :
    2 ^ w / P ≤ ((Finset.range (2 ^ w)).filter (fun h ↦ mulHi w P h = p)).card ∧
      ((Finset.range (2 ^ w)).filter (fun h ↦ mulHi w P h = p)).card ≤ (2 ^ w + P - 1) / P := by
  set a := (p * 2 ^ w + P - 1) / P
  set b := ((p + 1) * 2 ^ w + P - 1) / P
  have hb_le : b ≤ 2 ^ w := by
    have h1 : (p + 1) * 2 ^ w ≤ P * 2 ^ w := Nat.mul_le_mul_right _ hp
    have h2 : (p + 1) * 2 ^ w + P - 1 < (2 ^ w + 1) * P := by
      have hmul : (2 ^ w + 1) * P = P * 2 ^ w + P := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hP).mpr h2)
  have hfilter :
      (Finset.range (2 ^ w)).filter (fun h ↦ mulHi w P h = p) = Finset.Ico a b := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, mulHi_eq_iff]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      refine ⟨(le_mul_iff_ceil_le hP).mp hlo, ?_⟩
      by_contra hge
      push Not at hge
      have := (le_mul_iff_ceil_le hP).mpr hge
      omega
    · rintro ⟨ha, hb⟩
      refine ⟨hb.trans_le hb_le, (le_mul_iff_ceil_le hP).mpr ha, ?_⟩
      by_contra hge
      push Not at hge
      have := (le_mul_iff_ceil_le hP).mp hge
      omega
  rw [hfilter, Nat.card_Ico]
  set q := 2 ^ w / P
  set r := 2 ^ w % P
  have hqr : P * q + r = 2 ^ w := by
    simpa [q, r] using Nat.div_add_mod (2 ^ w) P
  have hr : r < P := Nat.mod_lt _ hP
  set s := (p * 2 ^ w + P - 1) % P
  have has : P * a + s = p * 2 ^ w + P - 1 := by
    simpa [a, s] using Nat.div_add_mod (p * 2 ^ w + P - 1) P
  have hs : s < P := Nat.mod_lt _ hP
  have hsum : (p + 1) * 2 ^ w + P - 1 = P * (a + q) + (s + r) := by
    have hadd : (p + 1) * 2 ^ w = p * 2 ^ w + 2 ^ w := by ring
    have hdist : P * (a + q) = P * a + P * q := Nat.mul_add P a q
    omega
  have hb_eq : b = a + q + (s + r) / P := by
    dsimp [b]
    rw [hsum, Nat.mul_add_div hP]
  have hsr_le : (s + r) / P ≤ 1 := by
    have hlt : s + r < 2 * P := by omega
    have hdiv : (s + r) / P < 2 := (Nat.div_lt_iff_lt_mul hP).mpr hlt
    omega
  have hba : b - a = q + (s + r) / P := by
    rw [hb_eq, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [hba]
  constructor
  · exact Nat.le_add_right q _
  · by_cases hr0 : r = 0
    · have hsr0 : (s + r) / P = 0 := Nat.div_eq_of_lt (by omega)
      have hceil : (2 ^ w + P - 1) / P = q := by
        have h1 : 2 ^ w + P - 1 = P * q + (P - 1) := by omega
        rw [h1, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hsr0, hceil, Nat.add_zero]
    · have hceil : (2 ^ w + P - 1) / P = q + 1 := by
        have hdist1 : P * (q + 1) = P * q + P := by ring
        have h1 : 2 ^ w + P - 1 = P * (q + 1) + (r - 1) := by omega
        rw [h1, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hceil]
      exact Nat.add_le_add_left hsr_le q

/-- Relative position `x = lo(P · h) / 2^w ∈ [0, 1)` inside a part (`main.tex:361`). -/
noncomputable def relPos (w P h : ℕ) : ℝ :=
  (mulLo w P h : ℝ) / (2 : ℝ) ^ w

/-- Semantic formula for `relPos`. -/
theorem relPos_eq (w P h : ℕ) : relPos w P h = (mulLo w P h : ℝ) / (2 : ℝ) ^ w := by
  rfl

/-- The relative position `relPos w P h` always lies in `[0, 1)`. -/
theorem relPos_mem_Ico (w P h : ℕ) : relPos w P h ∈ Set.Ico (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
  rw [relPos, div_lt_one hpos]
  exact_mod_cast mulLo_lt w P h

/-- Exact decomposition `mulHi w P h + relPos w P h = P · (h / 2^w)`. -/
theorem mulHi_add_relPos (w P h : ℕ) :
    (mulHi w P h : ℝ) + relPos w P h = (P : ℝ) * ((h : ℝ) / (2 : ℝ) ^ w) := by
  have hpos : (2 : ℝ) ^ w ≠ 0 := by positivity
  have hnat : ((mulHi w P h * 2 ^ w + mulLo w P h : ℕ) : ℝ) = ((P * h : ℕ) : ℝ) :=
    congrArg Nat.cast (mulHi_mul_pow_add_mulLo w P h)
  push_cast at hnat
  rw [relPos]
  field_simp [hpos]
  linarith

/-- Part index `part(k) := hi(P · h(k))` (`main.tex:360`). -/
@[expose] def partFn (P : ℕ) (h : BitVec 64) : ℕ :=
  hi64 P h.toNat

/-- Division formula for `partFn`. -/
theorem partFn_eq_div (P : ℕ) (h : BitVec 64) : partFn P h = (P * h.toNat) / 2 ^ 64 :=
  rfl

/-- Per-part bucket index `bucket(k) := hi(B · ⌊2^64 · γ(x)⌋)` (`main.tex:362`). -/
noncomputable def bucketFn (B : ℕ) (γ : ℝ → ℝ) (P : ℕ) (h : BitVec 64) : ℕ :=
  hi64 B ⌊(2 : ℝ) ^ 64 * γ (relPos 64 P h.toNat)⌋₊

/-- Semantic formula for `bucketFn`. -/
theorem bucketFn_eq (B : ℕ) (γ : ℝ → ℝ) (P : ℕ) (h : BitVec 64) :
    bucketFn B γ P h = hi64 B ⌊(2 : ℝ) ^ 64 * γ (relPos 64 P h.toNat)⌋₊ := by
  rfl

/-- Global bucket index `part(k) · B + bucket(k) ∈ [P · B]` addressing the pilot array
(`main.tex:323–329, 370–375`). -/
noncomputable def globalBucket (P B : ℕ) (γ : ℝ → ℝ) (h : BitVec 64) : ℕ :=
  partFn P h * B + bucketFn B γ P h

/-- Semantic decomposition of `globalBucket` into part offset and per-part bucket index. -/
theorem globalBucket_eq (P B : ℕ) (γ : ℝ → ℝ) (h : BitVec 64) :
    globalBucket P B γ h = partFn P h * B + bucketFn B γ P h := by
  rfl

/-- `partFn P h < P` whenever `0 < P`. -/
theorem partFn_lt {P : ℕ} (hP : 0 < P) (h : BitVec 64) : partFn P h < P :=
  mulHi_lt hP h.isLt

/-- `bucketFn B γ P h < B` whenever `0 < B` and `γ` maps `[0, 1)` into `[0, 1)`. -/
theorem bucketFn_lt {B P : ℕ} (hB : 0 < B) {γ : ℝ → ℝ}
    (hγ : ∀ x ∈ Set.Ico (0 : ℝ) 1, γ x ∈ Set.Ico (0 : ℝ) 1) (h : BitVec 64) :
    bucketFn B γ P h < B := by
  have hx := hγ _ (relPos_mem_Ico 64 P h.toNat)
  have hlt : ⌊(2 : ℝ) ^ 64 * γ (relPos 64 P h.toNat)⌋₊ < 2 ^ 64 := by
    rw [Nat.floor_lt (mul_nonneg (by positivity) hx.1)]
    have hmul : (2 : ℝ) ^ 64 * γ (relPos 64 P h.toNat) < (2 : ℝ) ^ 64 * 1 :=
      mul_lt_mul_of_pos_left hx.2 (by positivity)
    simpa only [mul_one, Nat.cast_pow, Nat.cast_ofNat] using hmul
  exact mulHi_lt hB hlt

/-- `globalBucket P B γ h < P * B` whenever `0 < P`, `0 < B`, and `γ : [0, 1) → [0, 1)`. -/
theorem globalBucket_lt {P B : ℕ} (hP : 0 < P) (hB : 0 < B) {γ : ℝ → ℝ}
    (hγ : ∀ x ∈ Set.Ico (0 : ℝ) 1, γ x ∈ Set.Ico (0 : ℝ) 1) (h : BitVec 64) :
    globalBucket P B γ h < P * B := by
  have hp := partFn_lt hP h
  have hb := bucketFn_lt (P := P) hB hγ h
  have h1 : partFn P h * B + B ≤ P * B := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right B hp
  dsimp [globalBucket]
  omega

/-! ### Section 3.1: FxHash Invertibility Modulo `2^w` (`main.tex:395–408`) -/

/-- FxHash mixing multiplication `h(k) := C · k (mod 2^w)` on `w`-bit words (`main.tex:405–408`). -/
@[expose] def fxHash (w : ℕ) (C k : BitVec w) : BitVec w :=
  C * k

/-- Pilot hash `h_p(p) := C · (p ⊕ seed) (mod 2^w)` for 8-bit pilots (`main.tex:400–402`). -/
@[expose] def pilotHash (w : ℕ) (C seed : BitVec w) (p : BitVec 8) : BitVec w :=
  C * (p.zeroExtend w ^^^ seed)

/-- An integer `C` is odd if and only if `gcd(C, 2^w) = 1` for `w > 0` (`main.tex:407`). -/
theorem odd_iff_coprime_two_pow {w C : ℕ} (hw : 0 < w) :
    Odd C ↔ Nat.Coprime C (2 ^ w) := by
  rw [← Nat.coprime_two_right, Nat.coprime_pow_right_iff hw]

/-- Multiplication by an odd constant `C` is invertible modulo `2^w`, hence bijective (and
collision-free) on `BitVec w` (`main.tex:405–408`). -/
theorem fxHash_bijective_of_odd {w : ℕ} (C : BitVec w) (hC : Odd C.toNat) :
    Function.Bijective (fxHash w C) := by
  cases w with
  | zero =>
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, fun b ↦ ⟨b, Subsingleton.elim _ _⟩⟩
  | succ m =>
    have hcop : Nat.Coprime C.toNat (2 ^ (m + 1)) :=
      (odd_iff_coprime_two_pow (Nat.succ_pos m)).mp hC
    have hu : IsUnit (C.toNat : ZMod (2 ^ (m + 1))) :=
      (ZMod.isUnit_iff_coprime C.toNat (2 ^ (m + 1))).mpr hcop
    rcases hu with ⟨u, hu_eq⟩
    have hinj : Function.Injective (fxHash (m + 1) C) := by
      intro x y hxy
      have hmod : (C.toNat * x.toNat : ℕ) % 2 ^ (m + 1) =
          (C.toNat * y.toNat : ℕ) % 2 ^ (m + 1) := by
        simpa [fxHash, BitVec.toNat_mul] using congrArg BitVec.toNat hxy
      have hz : ((C.toNat : ZMod (2 ^ (m + 1))) * (x.toNat : ZMod (2 ^ (m + 1)))) =
          ((C.toNat : ZMod (2 ^ (m + 1))) * (y.toNat : ZMod (2 ^ (m + 1)))) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
        exact hmod
      rw [← hu_eq] at hz
      have hz' : (x.toNat : ZMod (2 ^ (m + 1))) = (y.toNat : ZMod (2 ^ (m + 1))) :=
        u.isUnit.mul_left_cancel hz
      have hval : x.toNat = y.toNat := by
        have hmodxy := (ZMod.natCast_eq_natCast_iff' x.toNat y.toNat (2 ^ (m + 1))).mp hz'
        rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmodxy
      exact BitVec.eq_of_toNat_eq hval
    have : Finite (BitVec (m + 1)) :=
      Finite.of_injective BitVec.toFin (fun _ _ h ↦ BitVec.eq_of_toFin_eq h)
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- Odd-constant FxHash is collision-free (injective) on `BitVec 64` (`main.tex:405–408`). -/
theorem fxHash_injective_of_odd {w : ℕ} (C : BitVec w) (hC : Odd C.toNat) :
    Function.Injective (fxHash w C) :=
  (fxHash_bijective_of_odd C hC).1

/-- Distinct 8-bit pilots hash to distinct `w`-bit values under `pilotHash` whenever `8 ≤ w`
and `C` is odd (`main.tex:400–408`). -/
theorem pilotHash_injective_of_odd {w : ℕ} (hw : 8 ≤ w) (C seed : BitVec w)
    (hC : Odd C.toNat) : Function.Injective (pilotHash w C seed) := by
  intro p₁ p₂ hEq
  have hxor : p₁.zeroExtend w ^^^ seed = p₂.zeroExtend w ^^^ seed :=
    fxHash_injective_of_odd C hC hEq
  have hze : p₁.zeroExtend w = p₂.zeroExtend w := by
    have := congrArg (· ^^^ seed) hxor
    simpa [BitVec.xor_assoc] using this
  have htoNat : p₁.toNat = p₂.toNat := by
    have h := congrArg BitVec.toNat hze
    have hpow : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.zero_lt_two hw
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (p₁.isLt.trans_le hpow),
      Nat.mod_eq_of_lt (p₂.isLt.trans_le hpow)] using h
  exact BitVec.eq_of_toNat_eq htoNat

/-! ### Section 3.1: Slot Reduction and Power-of-Two Overhead (`main.tex:421–442`) -/

/-- Power-of-two slot reduction `reduce(x, S) := hi(C · x) mod S` (`main.tex:427–429`). -/
@[expose] def reducePow2 (C x : BitVec 64) (S : ℕ) : ℕ :=
  hi64 C.toNat x.toNat % S

/-- `reducePow2 C x S < S` for every positive slot count `S`. -/
theorem reducePow2_lt (C x : BitVec 64) {S : ℕ} (hS : 0 < S) : reducePow2 C x S < S :=
  Nat.mod_lt _ hS

/-- When `S = 2 ^ r`, `reducePow2` reduces to a single multiplication, shift, and bitmask
`hi(C · x) &&& (2^r - 1)` (`main.tex:427–428`). -/
theorem reducePow2_eq_and_mask (C x : BitVec 64) (r : ℕ) :
    reducePow2 C x (2 ^ r) = hi64 C.toNat x.toNat &&& (2 ^ r - 1) := by
  rw [reducePow2, Nat.and_two_pow_sub_one_eq_mod]

/-- Restricting the number of slots `S` to a power of two (`S = 2 ^ ⌈log₂ m⌉` for `m ≥ 1`)
leaves strictly less than `50%` empty slots (`main.tex:432–434`). -/
theorem pow2_roundup_empty_frac_lt_half {m : ℕ} (hm : 0 < m) :
    ((2 ^ Nat.clog 2 m - m : ℕ) : ℝ) / (2 ^ Nat.clog 2 m : ℝ) < 1 / 2 := by
  have hle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog Nat.one_lt_two m
  have hlt : 2 ^ Nat.clog 2 m < 2 * m := by
    by_cases hm1 : m = 1
    · subst hm1
      norm_num
    · have hcpos : 0 < Nat.clog 2 m := Nat.clog_pos Nat.one_lt_two (by omega)
      have hpred : 2 ^ (Nat.clog 2 m - 1) < m := by
        by_contra hge
        push Not at hge
        have hcle := Nat.clog_le_of_le_pow hge
        omega
      have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
        cases h : Nat.clog 2 m with
        | zero => omega
        | succ k => simp [pow_succ, mul_comm]
      omega
  have hSpos : (0 : ℝ) < (2 ^ Nat.clog 2 m : ℝ) := by positivity
  rw [div_lt_div_iff₀ hSpos (by norm_num : (0 : ℝ) < 2)]
  have hcast : ((2 ^ Nat.clog 2 m - m : ℕ) : ℝ) = (2 : ℝ) ^ Nat.clog 2 m - (m : ℝ) := by
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  rw [hcast]
  have hlt' : (2 : ℝ) ^ Nat.clog 2 m < 2 * (m : ℝ) := by exact_mod_cast hlt
  linarith

/-! ### Section 3.1: Parameter Selection and Vigna's Formula (`main.tex:463–486`) -/

/-- Number of buckets per part `B = ⌈(α · S) / λ⌉` (`main.tex:465–466`). -/
noncomputable def numBuckets (α lam : ℝ) (S : ℕ) : ℕ :=
  ⌈α * (S : ℝ) / lam⌉₊

/-- Number of parts `P = ⌈n / (α · S)⌉` (`main.tex:468`). -/
noncomputable def numParts (α : ℝ) (n S : ℕ) : ℕ :=
  ⌈(n : ℝ) / (α * (S : ℝ))⌉₊

/-- Total slots `P · S` is at least `n / α` (`main.tex:468, 602–603`). -/
theorem totalSlots_ge_div_alpha {α : ℝ} {n S : ℕ} (hα : 0 < α) (hS : 0 < S) :
    (n : ℝ) / α ≤ (numParts α n S * S : ℕ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hceil : (n : ℝ) / (α * (S : ℝ)) ≤ (numParts α n S : ℝ) := Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_right hceil hSpos.le
  rw [Nat.cast_mul]
  calc
    (n : ℝ) / α = (n : ℝ) / (α * (S : ℝ)) * (S : ℝ) := by field_simp [hα.ne', hSpos.ne']
    _ ≤ (numParts α n S : ℝ) * (S : ℝ) := hmul

/-- Total slots `P · S` is at least `n` whenever `0 < α ≤ 1` and `0 < S`. -/
theorem totalSlots_ge_keys {α : ℝ} {n S : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hS : 0 < S) :
    n ≤ numParts α n S * S := by
  have h1 := totalSlots_ge_div_alpha (n := n) hα0 hS
  have h2 : (n : ℝ) ≤ (n : ℝ) / α :=
    (le_div_iff₀ hα0).mpr (mul_le_of_le_one_right (by positivity) hα1)
  exact_mod_cast h2.trans h1

/-- Exact algebraic equivalence between Vigna's ε-cost sharding inequality (`main.tex:475–479`)
and PtrHash's concrete parameter formula `α · S ≥ 80_000 · ln(n / 80_000)` at `α = 0.99`
(`main.tex:480–483`). -/
theorem vigna_alpha99_equiv {n S : ℕ} (hn : 80000 < n) (hS : 0 < S) :
    let α : ℝ := (99 : ℝ) / 100
    let ε : ℝ := (1 - α) / 2
    (n : ℝ) / (α * (S : ℝ)) ≤
        ((n : ℝ) * ε ^ 2 / 2) / Real.log ((n : ℝ) * ε ^ 2 / 2) ↔
      (80000 : ℝ) * Real.log ((n : ℝ) / 80000) ≤ α * (S : ℝ) := by
  intro α ε
  have hε2 : (n : ℝ) * ε ^ 2 / 2 = (n : ℝ) / 80000 := by
    dsimp [ε, α]
    ring
  rw [hε2]
  have hαS_pos : (0 : ℝ) < α * (S : ℝ) := by
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    dsimp [α]
    positivity
  have hratio_gt_one : (1 : ℝ) < (n : ℝ) / 80000 := by
    rw [one_lt_div (by norm_num : (0 : ℝ) < 80000)]
    exact_mod_cast hn
  have hlog_pos : (0 : ℝ) < Real.log ((n : ℝ) / 80000) := Real.log_pos hratio_gt_one
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  rw [div_le_div_iff₀ hαS_pos hlog_pos]
  constructor
  · intro h
    have hmul : (n : ℝ) * ((80000 : ℝ) * Real.log ((n : ℝ) / 80000)) ≤
        (n : ℝ) * (α * (S : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 80000)
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hn_pos.le
    linarith

end Papers.arxiv_2502_15539

end
