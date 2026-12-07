module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabuzima Nayak, Ripon Patgiri, "RobustBF: A
   High Accuracy and Memory Efficient 2D Bloom Filter", arXiv:2106.04365,
   https://arxiv.org/abs/2106.04365. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2106_04365.Defs

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RobustBF: Prime Dimensions, Chinese Remainder Uniformity, and Algorithm 1 (`selectPrime`)

Number-theoretic analysis of the 2D Bloom filter address mapping `(h % X, h % Y, h % β)` from
Section 2.2 (`main.tex:145-149`) and Section 4.1 (`main.tex:782-799`), together with Algorithm 1
(`selectPrime`, `algo1`, `main.tex:785-797`) from Sabuzima Nayak and Ripon Patgiri,
*RobustBF: A High Accuracy and Memory Efficient 2D Bloom Filter* (`arXiv:2106.04365`).

## Main definitions

* `Papers.arxiv_2106_04365.hashAddressMod`: restriction of `TwoDBloomFilter.hashAddress` to
  `Fin (X * Y * β) → Fin X × Fin Y × Fin β`.
* `Papers.arxiv_2106_04365.hashAddressEquiv`: CRT equivalence
  `Fin (X * Y * β) ≃ Fin X × Fin Y × Fin β` for pairwise coprime `(X, Y, β)`.
* `Papers.arxiv_2106_04365.selectPrimeList`, `selectPrimeNth`: Algorithm 1 (`algo1`) over a
  finite prime list and over Mathlib's `Nat.nth Nat.Prime`.
* `Papers.arxiv_2106_04365.robustBFDimX`, `robustBFDimY`, `robustBFBits`: prime dimensions
  `X = P_{i+3}`, `Y = P_{i-3}`, and bit count `X * Y * β` (`main.tex:799`).

## Main results

* `Papers.arxiv_2106_04365.hashAddressMod_bijective_iff`: `hashAddressMod` is bijective iff
  `X, Y, β` are pairwise coprime.
* `Papers.arxiv_2106_04365.card_image_hashAddressMod`: the reachable bit image has exact size
  `Nat.lcm (Nat.lcm X Y) β`, strictly smaller than `X * Y * β` whenever pairwise coprimality
  fails.
* `Papers.arxiv_2106_04365.map_hashAddressMod_uniform`: uniform hashes modulo `X * Y * β` push
  forward via `hashAddressMod` to the exact uniform distribution on `Fin X × Fin Y × Fin β`.
* `Papers.arxiv_2106_04365.fpp_increases_of_not_coprime`: non-coprime dimensions strictly
  increase both the independence FPP and the Poisson-approximation FPP (`main.tex:783`).
* `Papers.arxiv_2106_04365.selectPrimeList_eq_some_iff`, `robustBFDim_straddle`,
  `robustBFBits_bounds_of_bertrand`: correctness of Algorithm 1, prime straddling `Y < t < X`,
  and Bertrand-postulate memory envelope around `m / 2`.
* `Papers.arxiv_2106_04365.selectPrimeNth_four_eq_two`,
  `Papers.arxiv_2106_04365.robustBFDimX_collides_with_61`: boundary witnesses for small `t`
  (`i < 3`) and `X = β = 61` (`main.tex:783, 799`).
-/

public section

namespace Papers.arxiv_2106_04365

/-! ## Chinese Remainder Analysis of 2DBF Address Mapping -/

/-- Restriction of the 2DBF address map `h ↦ (h % X, h % Y, h % β)` to `Fin (X * Y * β)`. -/
def hashAddressMod (X Y β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) :
    Fin (X * Y * β) → Fin X × Fin Y × Fin β :=
  fun h ↦ TwoDBloomFilter.hashAddress X Y β hX hY hβ h.val

/-- Projection formula for `hashAddressMod`. -/
theorem hashAddressMod_eq (X Y β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (h : Fin (X * Y * β)) :
    hashAddressMod X Y β hX hY hβ h =
      TwoDBloomFilter.hashAddress X Y β hX hY hβ h.val := by
  rfl

/-- `lcm (lcm X Y) β` is positive whenever `X, Y, β > 0`. -/
theorem lcm_lcm_pos {X Y β : ℕ} (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) :
    0 < Nat.lcm (Nat.lcm X Y) β := by
  have hXY : 0 < Nat.lcm X Y := Nat.lcm_pos hX hY
  exact Nat.lcm_pos hXY hβ

/-- `lcm (lcm X Y) β` divides `X * Y * β`. -/
theorem lcm_lcm_dvd_mul (X Y β : ℕ) : Nat.lcm (Nat.lcm X Y) β ∣ X * Y * β := by
  have h1 : Nat.lcm X Y ∣ X * Y := Nat.lcm_dvd (dvd_mul_right X Y) (dvd_mul_left Y X)
  have h2 : Nat.lcm (Nat.lcm X Y) β ∣ Nat.lcm X Y * β :=
    Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  exact dvd_trans h2 (Nat.mul_dvd_mul_right h1 β)

/-- `lcm (lcm X Y) β = X * Y * β` iff `X, Y, β` are pairwise coprime (for positive `X, Y, β`). -/
theorem lcm_lcm_eq_mul_iff {X Y β : ℕ} (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) :
    Nat.lcm (Nat.lcm X Y) β = X * Y * β ↔
      Nat.Coprime X Y ∧ Nat.Coprime X β ∧ Nat.Coprime Y β := by
  constructor
  · intro heq
    have hXY_le : Nat.lcm X Y ≤ X * Y :=
      Nat.le_of_dvd (Nat.mul_pos hX hY) (Nat.lcm_dvd (dvd_mul_right X Y) (dvd_mul_left Y X))
    have hL_le : Nat.lcm (Nat.lcm X Y) β ≤ Nat.lcm X Y * β :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.lcm_pos hX hY) hβ)
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hmul_le : Nat.lcm X Y * β ≤ X * Y * β := Nat.mul_le_mul_right β hXY_le
    have hL_eq : Nat.lcm (Nat.lcm X Y) β = Nat.lcm X Y * β := le_antisymm hL_le (heq ▸ hmul_le)
    have hXY_mul_eq : Nat.lcm X Y * β = X * Y * β := hL_eq.symm.trans heq
    have hXY_eq : Nat.lcm X Y = X * Y := Nat.eq_of_mul_eq_mul_right hβ hXY_mul_eq
    have hgcdXY : Nat.gcd X Y = 1 := by
      have hprod := Nat.gcd_mul_lcm X Y
      rw [hXY_eq] at hprod
      have hpos : 0 < X * Y := Nat.mul_pos hX hY
      nlinarith
    have hgcdXYβ : Nat.gcd (X * Y) β = 1 := by
      have hprod := Nat.gcd_mul_lcm (Nat.lcm X Y) β
      rw [hL_eq, hXY_eq] at hprod
      have hpos : 0 < X * Y * β := Nat.mul_pos (Nat.mul_pos hX hY) hβ
      nlinarith
    have hcopXYβ : Nat.Coprime (X * Y) β := hgcdXYβ
    exact ⟨hgcdXY, (Nat.coprime_mul_iff_left.mp hcopXYβ).1, (Nat.coprime_mul_iff_left.mp hcopXYβ).2⟩
  · rintro ⟨hXY, hXβ, hYβ⟩
    rw [Nat.Coprime.lcm_eq_mul hXY]
    exact Nat.Coprime.lcm_eq_mul (Nat.Coprime.mul_left hXβ hYβ)

/-- Exact size of the reachable bit image of `hashAddressMod` is `lcm (lcm X Y) β`. -/
theorem card_image_hashAddressMod (X Y β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) :
    (Finset.univ.image (hashAddressMod X Y β hX hY hβ)).card =
      Nat.lcm (Nat.lcm X Y) β := by
  set L := Nat.lcm (Nat.lcm X Y) β with hL_def
  have hL_pos : 0 < L := lcm_lcm_pos hX hY hβ
  have hL_dvd : L ∣ X * Y * β := lcm_lcm_dvd_mul X Y β
  have hL_le : L ≤ X * Y * β := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hX hY) hβ) hL_dvd
  have hX_dvd : X ∣ L := dvd_trans (Nat.dvd_lcm_left X Y) (Nat.dvd_lcm_left (Nat.lcm X Y) β)
  have hY_dvd : Y ∣ L := dvd_trans (Nat.dvd_lcm_right X Y) (Nat.dvd_lcm_left (Nat.lcm X Y) β)
  have hβ_dvd : β ∣ L := Nat.dvd_lcm_right (Nat.lcm X Y) β
  let g : Fin L → Fin X × Fin Y × Fin β :=
    fun t ↦ TwoDBloomFilter.hashAddress X Y β hX hY hβ t.val
  have hImg :
      Finset.univ.image (hashAddressMod X Y β hX hY hβ) = Finset.univ.image g := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hashAddressMod, g]
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨⟨h.val % L, Nat.mod_lt h.val hL_pos⟩, ?_⟩
      rw [TwoDBloomFilter.hashAddress_eq_iff]
      simp [Nat.mod_mod_of_dvd _ hX_dvd, Nat.mod_mod_of_dvd _ hY_dvd,
        Nat.mod_mod_of_dvd _ hβ_dvd]
    · rintro ⟨t, rfl⟩
      exact ⟨⟨t.val, Nat.lt_of_lt_of_le t.isLt hL_le⟩, rfl⟩
  rw [hImg]
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hXeq : a.val % X = b.val % X := by
      have := congrArg (fun p ↦ p.1.val) hab
      simpa [g] using this
    have hYeq : a.val % Y = b.val % Y := by
      have := congrArg (fun p ↦ p.2.1.val) hab
      simpa [g] using this
    have hβeq : a.val % β = b.val % β := by
      have := congrArg (fun p ↦ p.2.2.val) hab
      simpa [g] using this
    have hModX : a.val ≡ b.val [MOD X] := hXeq
    have hModY : a.val ≡ b.val [MOD Y] := hYeq
    have hModβ : a.val ≡ b.val [MOD β] := hβeq
    have hEqVal : a.val = b.val := by
      rcases le_total a.val b.val with hle | hle
      · have hdX : X ∣ b.val - a.val := (Nat.modEq_iff_dvd' hle).mp hModX
        have hdY : Y ∣ b.val - a.val := (Nat.modEq_iff_dvd' hle).mp hModY
        have hdβ : β ∣ b.val - a.val := (Nat.modEq_iff_dvd' hle).mp hModβ
        have hdL : L ∣ b.val - a.val := Nat.lcm_dvd (Nat.lcm_dvd hdX hdY) hdβ
        have hlt : b.val - a.val < L := by omega
        have hzero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdL hlt
        omega
      · have hdX : X ∣ a.val - b.val := (Nat.modEq_iff_dvd' hle).mp hModX.symm
        have hdY : Y ∣ a.val - b.val := (Nat.modEq_iff_dvd' hle).mp hModY.symm
        have hdβ : β ∣ a.val - b.val := (Nat.modEq_iff_dvd' hle).mp hModβ.symm
        have hdL : L ∣ a.val - b.val := Nat.lcm_dvd (Nat.lcm_dvd hdX hdY) hdβ
        have hlt : a.val - b.val < L := by omega
        have hzero : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdL hlt
        omega
    exact Fin.ext hEqVal
  rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]

/-- **CRT Bijection Characterization (`main.tex:145, 149, 783`)**: `hashAddressMod` is bijective
onto all `X * Y * β` bit positions if and only if `X`, `Y`, and `β` are pairwise coprime. -/
theorem hashAddressMod_bijective_iff (X Y β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) :
    Function.Bijective (hashAddressMod X Y β hX hY hβ) ↔
      Nat.Coprime X Y ∧ Nat.Coprime X β ∧ Nat.Coprime Y β := by
  have hcard_eq : Fintype.card (Fin (X * Y * β)) = Fintype.card (Fin X × Fin Y × Fin β) := by
    simp [mul_assoc]
  rw [← lcm_lcm_eq_mul_iff hX hY hβ, ← card_image_hashAddressMod X Y β hX hY hβ]
  constructor
  · intro hbij
    rw [Finset.card_image_of_injective _ hbij.1, Finset.card_univ, Fintype.card_fin]
  · intro hcard
    have hinj : Function.Injective (hashAddressMod X Y β hX hY hβ) := by
      have hcard' :
          (Finset.univ.image (hashAddressMod X Y β hX hY hβ)).card =
            (Finset.univ : Finset (Fin (X * Y * β))).card := by
        simpa using hcard
      intro a b hab
      exact (Finset.card_image_iff.mp hcard') (Finset.mem_univ a) (Finset.mem_univ b) hab
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩

/-- Explicit equivalence `Fin (X * Y * β) ≃ Fin X × Fin Y × Fin β` induced by `hashAddressMod`
when `X, Y, β` are pairwise coprime. -/
noncomputable def hashAddressEquiv (X Y β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hXY : Nat.Coprime X Y) (hXβ : Nat.Coprime X β) (hYβ : Nat.Coprime Y β) :
    Fin (X * Y * β) ≃ Fin X × Fin Y × Fin β :=
  Equiv.ofBijective (hashAddressMod X Y β hX hY hβ)
    ((hashAddressMod_bijective_iff X Y β hX hY hβ).mpr ⟨hXY, hXβ, hYβ⟩)

@[simp]
theorem hashAddressEquiv_apply (X Y β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hXY : Nat.Coprime X Y) (hXβ : Nat.Coprime X β) (hYβ : Nat.Coprime Y β)
    (h : Fin (X * Y * β)) :
    hashAddressEquiv X Y β hX hY hβ hXY hXβ hYβ h = hashAddressMod X Y β hX hY hβ h := by
  rfl

/-- Pairwise distinct prime dimensions `X, Y, β` guarantee bijective addressability of all
`X * Y * β` bits (`main.tex:145, 149, 783`). -/
theorem hashAddressMod_bijective_of_primes {X Y β : ℕ}
    (hpX : X.Prime) (hpY : Y.Prime) (hpβ : β.Prime)
    (hXY : X ≠ Y) (hXβ : X ≠ β) (hYβ : Y ≠ β) :
    Function.Bijective (hashAddressMod X Y β hpX.pos hpY.pos hpβ.pos) := by
  rw [hashAddressMod_bijective_iff]
  exact ⟨(Nat.coprime_primes hpX hpY).mpr hXY,
    (Nat.coprime_primes hpX hpβ).mpr hXβ,
    (Nat.coprime_primes hpY hpβ).mpr hYβ⟩

/-- **Uniformity of 2DBF coordinates under CRT**: pushing
`Cslib.Probability.PMF.uniformOfFintype (Fin (X * Y * β))` forward along `hashAddressMod` yields
the exact uniform distribution on `Fin X × Fin Y × Fin β` when `X, Y, β` are pairwise coprime. -/
theorem map_hashAddressMod_uniform (X Y β : ℕ) [NeZero X] [NeZero Y] [NeZero β]
    (hXY : Nat.Coprime X Y) (hXβ : Nat.Coprime X β) (hYβ : Nat.Coprime Y β) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin (X * Y * β))).map
        (hashAddressMod X Y β (NeZero.pos X) (NeZero.pos Y) (NeZero.pos β)) =
      Cslib.Probability.PMF.uniformOfFintype (Fin X × Fin Y × Fin β) := by
  have hbij :=
    (hashAddressMod_bijective_iff X Y β (NeZero.pos X) (NeZero.pos Y) (NeZero.pos β)).mpr
      ⟨hXY, hXβ, hYβ⟩
  change (Cslib.Probability.PMF.uniformOfFintype (Fin (X * Y * β))).bind
      (fun a ↦ PMF.pure (hashAddressMod X Y β (NeZero.pos X) (NeZero.pos Y) (NeZero.pos β) a)) = _
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_bijective hbij (k := PMF.pure) (fun _ ↦ rfl)]
  simp [PMF.bind_pure]

/-- Whenever pairwise coprimality of `(X, Y, β)` fails, the reachable bit image is strictly
smaller than `X * Y * β`. -/
theorem card_image_hashAddressMod_lt_of_not_coprime {X Y β : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hnot : ¬ (Nat.Coprime X Y ∧ Nat.Coprime X β ∧ Nat.Coprime Y β)) :
    (Finset.univ.image (hashAddressMod X Y β hX hY hβ)).card < X * Y * β := by
  rw [card_image_hashAddressMod]
  have hle : Nat.lcm (Nat.lcm X Y) β ≤ X * Y * β :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hX hY) hβ) (lcm_lcm_dvd_mul X Y β)
  have hne : Nat.lcm (Nat.lcm X Y) β ≠ X * Y * β := fun heq ↦
    hnot ((lcm_lcm_eq_mul_iff hX hY hβ).mp heq)
  exact lt_of_le_of_ne hle hne

/-- Strict decrease of the independence Bloom-filter FPP `(1 - (1 - 1 / m)^(n*k))^k` in `m`. -/
theorem indepFPP_strictAnti_m {m₁ m₂ n k : ℕ}
    (hm₁ : 0 < m₁) (hmlt : m₁ < m₂) (hn : 0 < n) (hk : 0 < k) :
    (1 - (1 - 1 / (m₂ : ℝ)) ^ (n * k)) ^ k <
      (1 - (1 - 1 / (m₁ : ℝ)) ^ (n * k)) ^ k := by
  have hm₁R : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂R : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (lt_trans hm₁ hmlt)
  have hltR : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hmlt
  have hinv : 1 / (m₂ : ℝ) < 1 / (m₁ : ℝ) := one_div_lt_one_div_of_lt hm₁R hltR
  have hsub : 1 - 1 / (m₁ : ℝ) < 1 - 1 / (m₂ : ℝ) := by linarith
  have hnonneg₁ : 0 ≤ 1 - 1 / (m₁ : ℝ) := by
    have : 1 / (m₁ : ℝ) ≤ 1 := by
      rw [div_le_one hm₁R]
      exact_mod_cast hm₁
    linarith
  have hnk_pos : 0 < n * k := Nat.mul_pos hn hk
  have hpow : (1 - 1 / (m₁ : ℝ)) ^ (n * k) < (1 - 1 / (m₂ : ℝ)) ^ (n * k) :=
    pow_lt_pow_left₀ hsub hnonneg₁ (Nat.ne_of_gt hnk_pos)
  have hbase : 1 - (1 - 1 / (m₂ : ℝ)) ^ (n * k) < 1 - (1 - 1 / (m₁ : ℝ)) ^ (n * k) := by
    linarith
  have hbase_nonneg : 0 ≤ 1 - (1 - 1 / (m₂ : ℝ)) ^ (n * k) := by
    have hlt1 : 1 - 1 / (m₂ : ℝ) ≤ 1 := by
      have : (0 : ℝ) < 1 / (m₂ : ℝ) := one_div_pos.mpr hm₂R
      linarith
    have hnn : 0 ≤ 1 - 1 / (m₂ : ℝ) := by
      have : 1 / (m₂ : ℝ) ≤ 1 := by
        rw [div_le_one hm₂R]
        have : 1 ≤ m₂ := lt_trans hm₁ hmlt
        exact_mod_cast this
      linarith
    have hpow_le : (1 - 1 / (m₂ : ℝ)) ^ (n * k) ≤ 1 := pow_le_one₀ hnn hlt1
    linarith
  exact pow_lt_pow_left₀ hbase hbase_nonneg (Nat.ne_of_gt hk)

/-- Strict decrease of the exponential FPP `(1 - exp(-(k*n / m)))^k` in `m`. -/
theorem approxFPP_strictAnti_m {m₁ m₂ : ℝ} {n k : ℕ}
    (hm₁ : 0 < m₁) (hmlt : m₁ < m₂) (hn : 0 < n) (hk : 0 < k) :
    (1 - Real.exp (-((k * n : ℝ) / m₂))) ^ k <
      (1 - Real.exp (-((k * n : ℝ) / m₁))) ^ k := by
  have hm₂ : 0 < m₂ := lt_trans hm₁ hmlt
  have hkn_pos : (0 : ℝ) < (k * n : ℝ) := by positivity
  have hdiv : (k * n : ℝ) / m₂ < (k * n : ℝ) / m₁ :=
    div_lt_div_of_pos_left hkn_pos hm₁ hmlt
  have hexp : Real.exp (-((k * n : ℝ) / m₁)) < Real.exp (-((k * n : ℝ) / m₂)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hbase : 1 - Real.exp (-((k * n : ℝ) / m₂)) < 1 - Real.exp (-((k * n : ℝ) / m₁)) := by
    linarith
  have hbase_nonneg : 0 ≤ 1 - Real.exp (-((k * n : ℝ) / m₂)) := by
    have harg : -((k * n : ℝ) / m₂) ≤ 0 := by
      have : 0 ≤ (k * n : ℝ) / m₂ := div_nonneg (le_of_lt hkn_pos) (le_of_lt hm₂)
      linarith
    have : Real.exp (-((k * n : ℝ) / m₂)) ≤ 1 := Real.exp_le_one_iff.mpr harg
    linarith
  exact pow_lt_pow_left₀ hbase hbase_nonneg (Nat.ne_of_gt hk)

/-- **Non-coprime dimensions strictly increase FPP (`main.tex:783`)**: when `(X, Y, β)` are not
pairwise coprime, the reachable bit count `m_eff = lcm (lcm X Y) β` is strictly less than
`m_tot = X * Y * β`, strictly increasing both the independence and Poisson FPP formulas. -/
theorem fpp_increases_of_not_coprime {X Y β n k : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hn : 0 < n) (hk : 0 < k)
    (hnot : ¬ (Nat.Coprime X Y ∧ Nat.Coprime X β ∧ Nat.Coprime Y β)) :
    let m_eff := Nat.lcm (Nat.lcm X Y) β
    let m_tot := X * Y * β
    (1 - (1 - 1 / (m_tot : ℝ)) ^ (n * k)) ^ k <
      (1 - (1 - 1 / (m_eff : ℝ)) ^ (n * k)) ^ k ∧
    (1 - Real.exp (-((k * n : ℝ) / (m_tot : ℝ)))) ^ k <
      (1 - Real.exp (-((k * n : ℝ) / (m_eff : ℝ)))) ^ k := by
  dsimp only
  have hpos : 0 < Nat.lcm (Nat.lcm X Y) β := lcm_lcm_pos hX hY hβ
  have hlt : Nat.lcm (Nat.lcm X Y) β < X * Y * β := by
    rw [← card_image_hashAddressMod X Y β hX hY hβ]
    exact card_image_hashAddressMod_lt_of_not_coprime hX hY hβ hnot
  exact ⟨indepFPP_strictAnti_m hpos hlt hn hk,
    approxFPP_strictAnti_m (Nat.cast_pos.mpr hpos) (Nat.cast_lt.mpr hlt) hn hk⟩

/-! ## Algorithm 1 (`selectPrime`, `algo1`, `main.tex:785-799`) -/

/-- Existence of a prime index `i` with `Nat.nth Nat.Prime i > t` for any real threshold `t`. -/
theorem exists_nth_prime_gt (t : ℝ) : ∃ i : ℕ, t < (Nat.nth Nat.Prime i : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 1)
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  rw [Nat.nth_count hp]
  have hlt : N < p := by omega
  have hltR : (N : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hlt
  linarith

/-- Algorithm 1 (`algo1`, `main.tex:785-797`) on a finite array `P : List ℕ`: returns the first
0-based index `i` with `P[i] > t`, or `none` if no entry exceeds `t`. -/
noncomputable def selectPrimeList (P : List ℕ) (t : ℝ) : Option ℕ :=
  P.findIdx? (fun p : ℕ ↦ @decide (t < (p : ℝ)) (Classical.propDecidable _))

/-- Algorithm 1 (`algo1`, `main.tex:785-797`) over the infinite prime sequence `Nat.nth Nat.Prime`:
returns the least 0-based index `i` such that `Nat.nth Nat.Prime i > t`. -/
noncomputable def selectPrimeNth (t : ℝ) : ℕ :=
  @Nat.find (fun i : ℕ ↦ t < (Nat.nth Nat.Prime i : ℝ)) (Classical.decPred _)
    (exists_nth_prime_gt t)

/-- Row dimension `X = P_{i+3}` of `robustBF` (`main.tex:799`). -/
noncomputable def robustBFDimX (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 3)

/-- Column dimension `Y = P_{i-3}` of `robustBF` (`main.tex:799`). -/
noncomputable def robustBFDimY (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i - 3)

/-- Total allocated memory in bits `X * Y * β` (`main.tex:799`). -/
def robustBFBits (X Y β : ℕ) : ℕ :=
  X * Y * β

/-- Correctness of Algorithm 1 on a finite list `P`: `selectPrimeList P t = some i` iff `i` is
the least index in `P` with `P[i] > t` (`main.tex:785-797`). -/
theorem selectPrimeList_eq_some_iff (P : List ℕ) (t : ℝ) (i : ℕ) :
    selectPrimeList P t = some i ↔
      ∃ hi : i < P.length, t < (P[i] : ℝ) ∧ ∀ j < i, ∀ hj : j < P.length, (P[j] : ℝ) ≤ t := by
  simp only [selectPrimeList, List.findIdx?_eq_some_iff_getElem, decide_eq_true_eq, not_lt]
  constructor
  · rintro ⟨hi, hgt, hle⟩
    exact ⟨hi, hgt, fun j hj _ ↦ hle j hj⟩
  · rintro ⟨hi, hgt, hle⟩
    exact ⟨hi, hgt, fun j hj ↦ hle j hj (lt_trans hj hi)⟩

/-- `selectPrimeList P t = none` iff every element of `P` is at most `t`. -/
theorem selectPrimeList_eq_none_iff (P : List ℕ) (t : ℝ) :
    selectPrimeList P t = none ↔ ∀ p ∈ P, (p : ℝ) ≤ t := by
  simp only [selectPrimeList, List.findIdx?_eq_none_iff, decide_eq_false_iff_not, not_lt]

/-- `selectPrimeNth t` always returns an index whose prime strictly exceeds `t`. -/
theorem lt_nth_prime_selectPrimeNth (t : ℝ) :
    t < (Nat.nth Nat.Prime (selectPrimeNth t) : ℝ) :=
  @Nat.find_spec (fun i : ℕ ↦ t < (Nat.nth Nat.Prime i : ℝ)) (Classical.decPred _)
    (exists_nth_prime_gt t)

/-- Minimality of `selectPrimeNth t`: every earlier prime index satisfies `P_j ≤ t`. -/
theorem nth_prime_le_of_lt_selectPrimeNth {t : ℝ} {j : ℕ} (hj : j < selectPrimeNth t) :
    (Nat.nth Nat.Prime j : ℝ) ≤ t := by
  have hnot : ¬ (t < (Nat.nth Nat.Prime j : ℝ)) :=
    @Nat.find_min (fun i : ℕ ↦ t < (Nat.nth Nat.Prime i : ℝ)) (Classical.decPred _)
      (exists_nth_prime_gt t) j hj
  exact le_of_not_gt hnot

/-- Exact characterization of `selectPrimeNth t = i`. -/
theorem selectPrimeNth_eq_iff (t : ℝ) (i : ℕ) :
    selectPrimeNth t = i ↔
      t < (Nat.nth Nat.Prime i : ℝ) ∧ ∀ j < i, (Nat.nth Nat.Prime j : ℝ) ≤ t := by
  constructor
  · rintro rfl
    exact ⟨lt_nth_prime_selectPrimeNth t, fun j hj ↦ nth_prime_le_of_lt_selectPrimeNth hj⟩
  · rintro ⟨hgt, hle⟩
    have hle1 : selectPrimeNth t ≤ i :=
      @Nat.find_min' (fun k : ℕ ↦ t < (Nat.nth Nat.Prime k : ℝ)) (Classical.decPred _)
        (exists_nth_prime_gt t) i hgt
    have hle2 : i ≤ selectPrimeNth t := by
      by_contra hlt
      have hlt' : selectPrimeNth t < i := lt_of_not_ge hlt
      have h1 := hle (selectPrimeNth t) hlt'
      have h2 := lt_nth_prime_selectPrimeNth t
      linarith
    exact le_antisymm hle1 hle2

/-- Algorithm 1 on the `N`-element prime prefix agrees with `selectPrimeNth` whenever
`selectPrimeNth t < N`. -/
theorem selectPrimeList_nth_prefix {N : ℕ} {t : ℝ} (hN : selectPrimeNth t < N) :
    selectPrimeList (List.ofFn (fun j : Fin N ↦ Nat.nth Nat.Prime j.val)) t =
      some (selectPrimeNth t) := by
  rw [selectPrimeList_eq_some_iff]
  refine ⟨by simpa using hN, ?_, ?_⟩
  · simpa using lt_nth_prime_selectPrimeNth t
  · intro j hj _
    simpa using nth_prime_le_of_lt_selectPrimeNth hj

/-- For `t ≥ 5` (`P_2 = 5`), `selectPrimeNth t ≥ 3`, preventing index underflow in `Y = P_{i-3}`. -/
theorem three_le_selectPrimeNth_of_five_le {t : ℝ} (ht : 5 ≤ t) : 3 ≤ selectPrimeNth t := by
  by_contra hlt
  have hle : selectPrimeNth t ≤ 2 := by omega
  have hmono : Nat.nth Nat.Prime (selectPrimeNth t) ≤ Nat.nth Nat.Prime 2 :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
  rw [Nat.nth_prime_two_eq_five] at hmono
  have hcast : (Nat.nth Nat.Prime (selectPrimeNth t) : ℝ) ≤ 5 := by exact_mod_cast hmono
  linarith [lt_nth_prime_selectPrimeNth t]

/-- `robustBFDimX i` is prime for every `i`. -/
theorem robustBFDimX_prime (i : ℕ) : (robustBFDimX i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 3)

/-- `robustBFDimY i` is prime for every `i`. -/
theorem robustBFDimY_prime (i : ℕ) : (robustBFDimY i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i - 3)

/-- For `i ≥ 3`, `Y = P_{i-3} < P_i < P_{i+3} = X`, so `X` and `Y` are distinct coprime primes
(`main.tex:783, 799`). -/
theorem robustBFDimY_lt_robustBFDimX {i : ℕ} (hi : 3 ≤ i) :
    robustBFDimY i < robustBFDimX i :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- For `i ≥ 3`, `robustBFDimX i` and `robustBFDimY i` are coprime. -/
theorem robustBFDimX_coprime_robustBFDimY {i : ℕ} (hi : 3 ≤ i) :
    (robustBFDimX i).Coprime (robustBFDimY i) :=
  (Nat.coprime_primes (robustBFDimX_prime i) (robustBFDimY_prime i)).mpr
    (ne_of_gt (robustBFDimY_lt_robustBFDimX hi))

/-- **Straddling theorem (`main.tex:783, 799`)**: for `t ≥ 5`, the selected dimensions strictly
straddle `t`, i.e., `Y = P_{i-3} < t < P_{i+3} = X`. -/
theorem robustBFDim_straddle {t : ℝ} (ht : 5 ≤ t) :
    (robustBFDimY (selectPrimeNth t) : ℝ) < t ∧ t < (robustBFDimX (selectPrimeNth t) : ℝ) := by
  have hi : 3 ≤ selectPrimeNth t := three_le_selectPrimeNth_of_five_le ht
  have hYlt : Nat.nth Nat.Prime (selectPrimeNth t - 3) <
      Nat.nth Nat.Prime (selectPrimeNth t - 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hprev : (Nat.nth Nat.Prime (selectPrimeNth t - 1) : ℝ) ≤ t :=
    nth_prime_le_of_lt_selectPrimeNth (by omega)
  have hXgt : Nat.nth Nat.Prime (selectPrimeNth t) <
      Nat.nth Nat.Prime (selectPrimeNth t + 3) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  constructor
  · have hcast : (robustBFDimY (selectPrimeNth t) : ℝ) <
        (Nat.nth Nat.Prime (selectPrimeNth t - 1) : ℝ) := by
      exact_mod_cast hYlt
    linarith
  · have hcast : (Nat.nth Nat.Prime (selectPrimeNth t) : ℝ) <
        (robustBFDimX (selectPrimeNth t) : ℝ) := by
      exact_mod_cast hXgt
    linarith [lt_nth_prime_selectPrimeNth t]

/-- Consecutive prime bound via Bertrand's postulate: `P_{k+1} ≤ 2 * P_k`. -/
theorem nth_prime_succ_le_two_mul (k : ℕ) :
    Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  set p := Nat.nth Nat.Prime k
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  obtain ⟨q, hq, hpq, hq2p⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hk_lt_cq : k < Nat.count Nat.Prime q := by
    have hcount_p : Nat.count Nat.Prime p = k :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
    rw [← hcount_p]
    exact Nat.count_strict_mono hp hpq
  have hle_cq : k + 1 ≤ Nat.count Nat.Prime q := hk_lt_cq
  have hmono : Nat.nth Nat.Prime (k + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle_cq
  rw [Nat.nth_count hq] at hmono
  exact le_trans hmono hq2p

/-- Three-step prime growth bound via Bertrand's postulate: `P_{k+3} ≤ 8 * P_k`. -/
theorem nth_prime_add_three_le_eight_mul (k : ℕ) :
    Nat.nth Nat.Prime (k + 3) ≤ 8 * Nat.nth Nat.Prime k := by
  have h1 : Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k :=
    nth_prime_succ_le_two_mul k
  have h2 : Nat.nth Nat.Prime (k + 2) ≤ 2 * Nat.nth Nat.Prime (k + 1) :=
    nth_prime_succ_le_two_mul (k + 1)
  have h3 : Nat.nth Nat.Prime (k + 3) ≤ 2 * Nat.nth Nat.Prime (k + 2) :=
    nth_prime_succ_le_two_mul (k + 2)
  omega

/-- **Memory envelope around `m / 2` (`main.tex:780, 783, 799`)**: for target bit budget `m > 0`,
cell width `β > 0`, `q = m / (2 * β)`, and `t = √q ≥ 5`, Algorithm 1 allocates
`X * Y * β` bits satisfying `m / 16 < X * Y * β < 8 * m`. -/
theorem robustBFBits_bounds_of_bertrand {m : ℝ} {β : ℕ}
    (hm : 0 < m) (hβ : 0 < β) (ht : 5 ≤ Real.sqrt (m / (2 * (β : ℝ)))) :
    let i := selectPrimeNth (Real.sqrt (m / (2 * (β : ℝ))))
    m / 16 < (robustBFBits (robustBFDimX i) (robustBFDimY i) β : ℝ) ∧
      (robustBFBits (robustBFDimX i) (robustBFDimY i) β : ℝ) < 8 * m := by
  dsimp only
  set t := Real.sqrt (m / (2 * (β : ℝ)))
  set i := selectPrimeNth t
  have hi : 3 ≤ i := three_le_selectPrimeNth_of_five_le ht
  have hβR : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr hβ
  have ht_pos : 0 < t := by linarith
  have ht_sq : t ^ 2 = m / (2 * (β : ℝ)) :=
    Real.sq_sqrt (div_nonneg (le_of_lt hm) (by positivity))
  have ht_sq_β : t ^ 2 * (β : ℝ) = m / 2 := by
    rw [ht_sq]
    field_simp [ne_of_gt hβR]
  have hstraddle := robustBFDim_straddle ht
  have hPi_gt : t < (Nat.nth Nat.Prime i : ℝ) := lt_nth_prime_selectPrimeNth t
  have hPi_le_8Y : Nat.nth Nat.Prime i ≤ 8 * robustBFDimY i := by
    have h := nth_prime_add_three_le_eight_mul (i - 3)
    have heq : i - 3 + 3 = i := by omega
    rw [heq] at h
    exact h
  have hY_lower : t / 8 < (robustBFDimY i : ℝ) := by
    have hcast : (Nat.nth Nat.Prime i : ℝ) ≤ 8 * (robustBFDimY i : ℝ) := by
      exact_mod_cast hPi_le_8Y
    linarith
  have hPi_le_2t : (Nat.nth Nat.Prime i : ℝ) ≤ 2 * t := by
    have h1 := nth_prime_succ_le_two_mul (i - 1)
    have heq : i - 1 + 1 = i := by omega
    rw [heq] at h1
    have hprev : (Nat.nth Nat.Prime (i - 1) : ℝ) ≤ t :=
      nth_prime_le_of_lt_selectPrimeNth (by omega)
    have hcast : (Nat.nth Nat.Prime i : ℝ) ≤ 2 * (Nat.nth Nat.Prime (i - 1) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hX_upper : (robustBFDimX i : ℝ) ≤ 16 * t := by
    have h1 : (robustBFDimX i : ℝ) ≤ 8 * (Nat.nth Nat.Prime i : ℝ) := by
      exact_mod_cast nth_prime_add_three_le_eight_mul i
    linarith
  have hbits_eq :
      (robustBFBits (robustBFDimX i) (robustBFDimY i) β : ℝ) =
        (robustBFDimX i : ℝ) * (robustBFDimY i : ℝ) * (β : ℝ) := by
    simp [robustBFBits]
  rw [hbits_eq]
  constructor
  · have hXY : (t / 8) * t < (robustBFDimY i : ℝ) * (robustBFDimX i : ℝ) :=
      mul_lt_mul'' hY_lower hstraddle.2 (by positivity) (by positivity)
    have hmul : (t / 8) * t * (β : ℝ) < (robustBFDimX i : ℝ) * (robustBFDimY i : ℝ) * (β : ℝ) := by
      have hcomm : (robustBFDimY i : ℝ) * (robustBFDimX i : ℝ) =
          (robustBFDimX i : ℝ) * (robustBFDimY i : ℝ) := mul_comm _ _
      rw [← hcomm]
      exact mul_lt_mul_of_pos_right hXY hβR
    have hlhs : (t / 8) * t * (β : ℝ) = m / 16 := by
      calc
        (t / 8) * t * (β : ℝ) = (t ^ 2 * (β : ℝ)) / 8 := by ring
        _ = (m / 2) / 8 := by rw [ht_sq_β]
        _ = m / 16 := by ring
    linarith
  · have hX_pos : (0 : ℝ) < (robustBFDimX i : ℝ) := Nat.cast_pos.mpr (robustBFDimX_prime i).pos
    have hXY : (robustBFDimX i : ℝ) * (robustBFDimY i : ℝ) < (16 * t) * t := by
      have h1 : (robustBFDimX i : ℝ) * (robustBFDimY i : ℝ) < (robustBFDimX i : ℝ) * t :=
        mul_lt_mul_of_pos_left hstraddle.1 hX_pos
      have h2 : (robustBFDimX i : ℝ) * t ≤ (16 * t) * t :=
        mul_le_mul_of_nonneg_right hX_upper (le_of_lt ht_pos)
      exact lt_of_lt_of_le h1 h2
    have hmul : (robustBFDimX i : ℝ) * (robustBFDimY i : ℝ) * (β : ℝ) < (16 * t) * t * (β : ℝ) :=
      mul_lt_mul_of_pos_right hXY hβR
    have hrhs : (16 * t) * t * (β : ℝ) = 8 * m := by
      calc
        (16 * t) * t * (β : ℝ) = 16 * (t ^ 2 * (β : ℝ)) := by ring
        _ = 16 * (m / 2) := by rw [ht_sq_β]
        _ = 8 * m := by ring
    linarith

/-! ## Formalization Note Boundary Witnesses (`main.tex:783, 799`) -/

/-- **Boundary witness (small `t` index underflow)**: at `t = 4`, Algorithm 1 returns 0-based
index `2` (1-based index `3`, since `P_2 = 5 > 4`), where `i - 3` underflows 1-based indexing. -/
theorem selectPrimeNth_four_eq_two : selectPrimeNth 4 = 2 := by
  rw [selectPrimeNth_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [Nat.nth_prime_two_eq_five]
    norm_num
  · intro j hj
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · rw [Nat.nth_prime_zero_eq_two]; norm_num
    · rw [Nat.nth_prime_one_eq_three]; norm_num

private theorem nth_prime_eq_of_count {p k : ℕ} (hp : p.Prime)
    (hcount : Nat.count Nat.Prime p = k) : Nat.nth Nat.Prime k = p := by
  rw [← hcount, Nat.nth_count hp]

private theorem nth_prime_eleven : Nat.nth Nat.Prime 11 = 37 :=
  nth_prime_eq_of_count (by decide) (by decide)

private theorem nth_prime_thirteen : Nat.nth Nat.Prime 13 = 43 :=
  nth_prime_eq_of_count (by decide) (by decide)

private theorem nth_prime_fourteen : Nat.nth Nat.Prime 14 = 47 :=
  nth_prime_eq_of_count (by decide) (by decide)

private theorem nth_prime_seventeen : Nat.nth Nat.Prime 17 = 61 :=
  nth_prime_eq_of_count (by decide) (by decide)

/-- **Formalization Note Witness (`main.tex:149, 783, 799`)**: at `t = 44`, Algorithm 1 selects
`i = 14` (`P_14 = 47`), producing distinct primes `X = P_17 = 61` and `Y = P_11 = 37`. Because
`X = β = 61`, pairwise coprimality of `(X, Y, β)` fails and only `2257 < 137677` bit positions
are reachable — a `61×` reduction in effective bit capacity. -/
theorem robustBFDimX_collides_with_61 :
    selectPrimeNth 44 = 14 ∧
    robustBFDimX 14 = 61 ∧
    robustBFDimY 14 = 37 ∧
    (Finset.univ.image
      (hashAddressMod 61 37 61 (by omega) (by omega) (by omega))).card = 2257 ∧
    2257 < robustBFBits 61 37 61 := by
  have hsel : selectPrimeNth 44 = 14 := by
    rw [selectPrimeNth_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [nth_prime_fourteen]; norm_num
    · intro j hj
      have hle : j ≤ 13 := by omega
      have hmono : Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime 13 :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
      rw [nth_prime_thirteen] at hmono
      have hcast : (Nat.nth Nat.Prime j : ℝ) ≤ 43 := by exact_mod_cast hmono
      linarith
  have hX : robustBFDimX 14 = 61 := nth_prime_seventeen
  have hY : robustBFDimY 14 = 37 := nth_prime_eleven
  have hcard :
      (Finset.univ.image
        (hashAddressMod 61 37 61 (by omega) (by omega) (by omega))).card = 2257 := by
    rw [card_image_hashAddressMod]
    decide
  exact ⟨hsel, hX, hY, hcard, by decide⟩

end Papers.arxiv_2106_04365
