module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir-Salar Esteki, Hossein Moradian, and Solmaz S. Kia, "The fastest linearly converging
discrete-time average consensus using buffered information", arXiv:2206.09916 (v1),
https://arxiv.org/abs/2206.09916. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Kuruklis Characteristic Polynomial and Trigonometric Parameterization

This module develops the foundational definitions, polynomial API, and trigonometric
monotonicity theory for the Kuruklis (1994) delay characteristic polynomial
`kuruklisPoly c d = X ^ (d + 1) - X ^ d + C (c : ℂ)` with real parameter `c` and delay `d : ℕ`:

1. **Basic polynomial and maximum root-modulus API**: monicity, degree `d + 1`, nonemptiness of
   roots, attainment of `kuruklisMaxRootMod c d`, disk characterizations `kuruklisMaxRootMod_lt_iff`
   and `kuruklisMaxRootMod_le_iff`, continuity of `c ↦ kuruklisMaxRootMod c d`, the critical
   parameter `kuruklisCrit d` with exact values for `d = 1, ..., 5`, and `kuruklisLowerBound`.
2. **Trigonometric monotonicity and `kuruklisAngle`**: strict monotonicity of
   `r(θ) = sin(dθ) / sin((d + 1)θ)` and `c(θ) = sin(dθ)^d * sin θ / sin((d + 1)θ)^(d + 1)` on
   `(0, π / (d + 1))`, unique angle inversion `kuruklisAngle d r`, `kuruklisUpperBound`, and
   explicit polar root witnesses for `c > kuruklisCrit d`.

The downstream Rouché root counting, Kuruklis disk theorem, monotonicity, simplicity, and smooth
branch results live in `Papers.arxiv_2206_09916.KuruklisDisk`.

## Main declarations

* `Papers.arxiv_2206_09916.kuruklisPoly`, `Papers.arxiv_2206_09916.kuruklisMaxRootMod`,
  `Papers.arxiv_2206_09916.kuruklisCrit`, `Papers.arxiv_2206_09916.kuruklisLowerBound`,
  `Papers.arxiv_2206_09916.kuruklisAngle`, `Papers.arxiv_2206_09916.kuruklisUpperBound`.
* `Papers.arxiv_2206_09916.continuous_kuruklisMaxRootMod`,
  `Papers.arxiv_2206_09916.kuruklisCrit_strictAnti`,
  `Papers.arxiv_2206_09916.kuruklisCrit_one`–`Papers.arxiv_2206_09916.kuruklisCrit_five`.
* `Papers.arxiv_2206_09916.sin_nat_pos_of_mem_Ioo`,
  `Papers.arxiv_2206_09916.sin_succ_pos_of_mem_Ioo`,
  `Papers.arxiv_2206_09916.strictMonoOn_sin_div_sin_succ`,
  `Papers.arxiv_2206_09916.existsUnique_kuruklisAngle`,
  `Papers.arxiv_2206_09916.kuruklisAngle_strictMono`,
  `Papers.arxiv_2206_09916.strictMonoOn_kuruklisParam`.
* `Papers.arxiv_2206_09916.kuruklisPoly_isRoot_polar`,
  `Papers.arxiv_2206_09916.exists_angle_param_eq`,
  `Papers.arxiv_2206_09916.exists_complex_root_of_kuruklisCrit_lt`.

## Source correspondence

- `main.tex` (`arXiv:2206.09916v1`, Appendix, lines 669–700):
  - Lemma VII.1 (`main.tex:669-679`, Kuruklis 1994 characteristic polynomial and angle definitions):
    `Papers.arxiv_2206_09916.kuruklisPoly`, `Papers.arxiv_2206_09916.kuruklisCrit`,
    `Papers.arxiv_2206_09916.kuruklisAngle`, `Papers.arxiv_2206_09916.kuruklisLowerBound`,
    `Papers.arxiv_2206_09916.kuruklisUpperBound`.
  - Table I (`main.tex:683-700`): `Papers.arxiv_2206_09916.kuruklisCrit_one`–`kuruklisCrit_five`.

## Formalization Notes

Lemma VII.1 (`main.tex:670`) prints $d \in \mathbb{Z}_{>1}$ before Table I's $d = 1$ entry; the
formalization covers $d \ge 1$ (`1 ≤ d`).
-/

public section

namespace Papers.arxiv_2206_09916

open Filter Metric Topology Polynomial
open scoped Polynomial

/-! ### 1. Definitions and Basic Polynomial API -/

section BasicAPI

/-- The Kuruklis characteristic polynomial `s^(d + 1) - s^d + c` over `ℂ` for real parameter `c`
and delay `d : ℕ`. -/
noncomputable def kuruklisPoly (c : ℝ) (d : ℕ) : Polynomial ℂ :=
  X ^ (d + 1) - X ^ d + C (c : ℂ)

/-- Definitional equality for `kuruklisPoly`. -/
theorem kuruklisPoly_def (c : ℝ) (d : ℕ) :
    kuruklisPoly c d = X ^ (d + 1) - X ^ d + C (c : ℂ) := by rfl

/-- Evaluation formula for `kuruklisPoly`. -/
@[simp, grind =]
theorem eval_kuruklisPoly (c : ℝ) (d : ℕ) (s : ℂ) :
    (kuruklisPoly c d).eval s = s ^ (d + 1) - s ^ d + (c : ℂ) := by
  simp [kuruklisPoly_def]

/-- Root characterization for `kuruklisPoly`. -/
@[grind =]
theorem isRoot_kuruklisPoly_iff (c : ℝ) (d : ℕ) (s : ℂ) :
    (kuruklisPoly c d).IsRoot s ↔ s ^ (d + 1) - s ^ d + (c : ℂ) = 0 := by
  rw [IsRoot.def, eval_kuruklisPoly]

private lemma kuruklisPoly_tail_degree_lt (c : ℝ) (d : ℕ) :
    (-X ^ d + C (c : ℂ)).degree < ((d + 1 : ℕ) : WithBot ℕ) := by
  refine (degree_add_le _ _).trans_lt ?_
  rw [degree_neg, degree_X_pow]
  exact max_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
    (degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.succ_pos d)))

/-- `kuruklisPoly c d` is monic for every `c : ℝ` and `d : ℕ`. -/
@[simp] theorem kuruklisPoly_monic (c : ℝ) (d : ℕ) : (kuruklisPoly c d).Monic := by
  simpa only [kuruklisPoly_def, sub_eq_add_neg, add_assoc] using
    monic_X_pow_add (kuruklisPoly_tail_degree_lt c d)

/-- `kuruklisPoly c d` is nonzero for every `c : ℝ` and `d : ℕ`. -/
@[simp] theorem kuruklisPoly_ne_zero (c : ℝ) (d : ℕ) : kuruklisPoly c d ≠ 0 :=
  (kuruklisPoly_monic c d).ne_zero

/-- `kuruklisPoly c d` has natural degree `d + 1`. -/
@[simp] theorem natDegree_kuruklisPoly (c : ℝ) (d : ℕ) : (kuruklisPoly c d).natDegree = d + 1 := by
  have heq : kuruklisPoly c d = X ^ (d + 1) + (-X ^ d + C (c : ℂ)) := by
    rw [kuruklisPoly_def, sub_eq_add_neg, add_assoc]
  have hlt : (-X ^ d + C (c : ℂ)).degree < (X ^ (d + 1) : Polynomial ℂ).degree := by
    rw [degree_X_pow]; exact kuruklisPoly_tail_degree_lt c d
  rw [heq, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

/-- `kuruklisPoly c d` has degree `d + 1`. -/
@[simp] theorem degree_kuruklisPoly (c : ℝ) (d : ℕ) : (kuruklisPoly c d).degree = d + 1 := by
  rw [degree_eq_natDegree (kuruklisPoly_ne_zero c d), natDegree_kuruklisPoly]; norm_cast

/-- The complex root set of `kuruklisPoly c d` is nonempty. -/
theorem kuruklisPoly_roots_nonempty (c : ℝ) (d : ℕ) :
    {s : ℂ | (kuruklisPoly c d).IsRoot s}.Nonempty := by
  have hpos : 0 < (kuruklisPoly c d).degree := by
    rw [degree_kuruklisPoly]; exact_mod_cast Nat.succ_pos d
  exact IsAlgClosed.exists_root (kuruklisPoly c d) hpos.ne'

private lemma kuruklisPoly_root_norms_finite (c : ℝ) (d : ℕ) :
    (norm '' {s : ℂ | (kuruklisPoly c d).IsRoot s}).Finite :=
  ((kuruklisPoly c d).roots.toFinset.finite_toSet.subset fun _ hs ↦
    Multiset.mem_toFinset.mpr ((mem_roots (kuruklisPoly_ne_zero c d)).mpr hs)).image norm

/-- Maximum modulus among complex roots of `kuruklisPoly c d`. -/
noncomputable def kuruklisMaxRootMod (c : ℝ) (d : ℕ) : ℝ :=
  sSup (norm '' {s : ℂ | (kuruklisPoly c d).IsRoot s})

/-- Definitional equality for `kuruklisMaxRootMod`. -/
theorem kuruklisMaxRootMod_def (c : ℝ) (d : ℕ) :
    kuruklisMaxRootMod c d = sSup (norm '' {s : ℂ | (kuruklisPoly c d).IsRoot s}) := by rfl

/-- `kuruklisMaxRootMod c d` is attained by some root of `kuruklisPoly c d`. -/
theorem exists_root_norm_eq_kuruklisMaxRootMod (c : ℝ) (d : ℕ) :
    ∃ s : ℂ, (kuruklisPoly c d).IsRoot s ∧ ‖s‖ = kuruklisMaxRootMod c d :=
  (kuruklisPoly_root_norms_finite c d).isCompact.sSup_mem
    ((kuruklisPoly_roots_nonempty c d).image norm)

/-- `kuruklisMaxRootMod c d` is nonnegative. -/
theorem kuruklisMaxRootMod_nonneg (c : ℝ) (d : ℕ) : 0 ≤ kuruklisMaxRootMod c d := by
  obtain ⟨s, _, hnorm⟩ := exists_root_norm_eq_kuruklisMaxRootMod c d
  exact hnorm ▸ norm_nonneg s

/-- Every root of `kuruklisPoly c d` has modulus at most `kuruklisMaxRootMod c d`. -/
theorem norm_le_kuruklisMaxRootMod {c : ℝ} {d : ℕ} {s : ℂ} (hs : (kuruklisPoly c d).IsRoot s) :
    ‖s‖ ≤ kuruklisMaxRootMod c d :=
  le_csSup (kuruklisPoly_root_norms_finite c d).bddAbove ⟨s, hs, rfl⟩

/-- `kuruklisMaxRootMod c d < R` iff every complex root of `kuruklisPoly c d` has modulus
strictly less than `R`. -/
theorem kuruklisMaxRootMod_lt_iff {c : ℝ} {d : ℕ} {R : ℝ} :
    kuruklisMaxRootMod c d < R ↔ ∀ s : ℂ, (kuruklisPoly c d).IsRoot s → ‖s‖ < R := by
  refine ⟨fun hlt s hs ↦ (norm_le_kuruklisMaxRootMod hs).trans_lt hlt, fun h ↦ ?_⟩
  obtain ⟨s, hs, hnorm⟩ := exists_root_norm_eq_kuruklisMaxRootMod c d; exact hnorm ▸ h s hs

/-- `kuruklisMaxRootMod c d ≤ R` iff every complex root of `kuruklisPoly c d` has modulus at most
`R`. -/
theorem kuruklisMaxRootMod_le_iff {c : ℝ} {d : ℕ} {R : ℝ} :
    kuruklisMaxRootMod c d ≤ R ↔ ∀ s : ℂ, (kuruklisPoly c d).IsRoot s → ‖s‖ ≤ R := by
  refine ⟨fun hle s hs ↦ (norm_le_kuruklisMaxRootMod hs).trans hle, fun h ↦ ?_⟩
  obtain ⟨s, hs, hnorm⟩ := exists_root_norm_eq_kuruklisMaxRootMod c d; exact hnorm ▸ h s hs

/-- Continuity of `c ↦ kuruklisMaxRootMod c d` in the parameter `c : ℝ`. -/
theorem continuous_kuruklisMaxRootMod (d : ℕ) :
    Continuous (fun c : ℝ ↦ kuruklisMaxRootMod c d) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hroots⟩ := (kuruklisPoly_monic t₀ d).exists_prod_X_sub_C_norm_sub_lt hε
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  have hcoeff : ∀ i < (kuruklisPoly t₀ d).natDegree,
      ‖(kuruklisPoly t d).coeff i - (kuruklisPoly t₀ d).coeff i‖ < δ := fun i _ ↦ by
    have hdiff : kuruklisPoly t d - kuruklisPoly t₀ d = C ((t - t₀ : ℝ) : ℂ) := by
      simp only [kuruklisPoly_def, Complex.ofReal_sub, map_sub]; ring
    rw [← coeff_sub, hdiff, coeff_C]
    split_ifs <;> [rwa [Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]; simpa using hδ]
  obtain ⟨a, b, ha, hb, hab⟩ := hroots (kuruklisPoly t d) (kuruklisPoly_monic t d) (by simp) hcoeff
  have hroot_le : ∀ {u : ℝ} {v : Fin (kuruklisPoly t₀ d).natDegree → ℂ},
      kuruklisPoly u d = ∏ i, (X - C (v i)) → ∀ i, ‖v i‖ ≤ kuruklisMaxRootMod u d :=
    fun hu i ↦ norm_le_kuruklisMaxRootMod (by
      rw [IsRoot.def, hu, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  have hsup_lt : ∀ {u₁ u₂ : ℝ} {v₁ v₂ : Fin (kuruklisPoly t₀ d).natDegree → ℂ},
      kuruklisPoly u₁ d = ∏ i, (X - C (v₁ i)) → (∀ i, ‖v₁ i‖ ≤ kuruklisMaxRootMod u₁ d) →
      kuruklisPoly u₂ d = ∏ i, (X - C (v₂ i)) → (∀ i, ‖v₂ i - v₁ i‖ < ε) →
      kuruklisMaxRootMod u₂ d < kuruklisMaxRootMod u₁ d + ε := by
    intro u₁ u₂ v₁ v₂ _ hv₁ hu₂ hdiff
    obtain ⟨s, hs, hsnorm⟩ := exists_root_norm_eq_kuruklisMaxRootMod u₂ d
    rw [IsRoot.def, hu₂, eval_prod, Finset.prod_eq_zero_iff] at hs
    obtain ⟨i, _, hi⟩ := hs; rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    have hle : ‖v₂ i‖ ≤ ‖v₁ i‖ + ‖v₂ i - v₁ i‖ := by
      simpa [sub_add_cancel] using norm_add_le (v₁ i) (v₂ i - v₁ i)
    linarith [hv₁ i, hdiff i, show kuruklisMaxRootMod u₂ d = ‖v₂ i‖ by rw [← hsnorm, hi]]
  have hupper := hsup_lt ha (hroot_le ha) hb fun i ↦ by simpa [norm_sub_rev] using hab i
  have hlower := hsup_lt hb (hroot_le hb) ha hab
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Critical parameter value `d^d / (d + 1)^(d + 1)` at which the maximum root modulus attains its
minimum `d / (d + 1)`. -/
noncomputable def kuruklisCrit (d : ℕ) : ℝ := (d : ℝ) ^ d / (d + 1 : ℝ) ^ (d + 1)

/-- Definitional equality for `kuruklisCrit`. -/
theorem kuruklisCrit_def (d : ℕ) : kuruklisCrit d = (d : ℝ) ^ d / (d + 1 : ℝ) ^ (d + 1) := by rfl

/-- For `1 ≤ d`, `kuruklisCrit d` is strictly positive. -/
theorem kuruklisCrit_pos {d : ℕ} (hd : 1 ≤ d) : 0 < kuruklisCrit d := by
  rw [kuruklisCrit_def]; exact div_pos (pow_pos (by exact_mod_cast hd) d) (by positivity)

/-- `kuruklisCrit` is strictly decreasing for `1 ≤ d`. -/
theorem kuruklisCrit_strictAnti {d : ℕ} (hd : 1 ≤ d) : kuruklisCrit (d + 1) < kuruklisCrit d := by
  rw [kuruklisCrit_def, kuruklisCrit_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hge : (-2 : ℝ) ≤ -(1 / (d + 1 : ℝ) ^ 2) := by
    have : 1 / (d + 1 : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith); linarith
  have hbern : ((d + 1 : ℝ) ^ 2 - d) / (d + 1 : ℝ) ^ 2 ≤
      ((d : ℝ) * (d + 2)) ^ d / (d + 1 : ℝ) ^ (2 * d) := by
    have h1 : (1 + -(1 / (d + 1 : ℝ) ^ 2)) ^ d =
        ((d : ℝ) * (d + 2)) ^ d / (d + 1 : ℝ) ^ (2 * d) := by
      rw [show 1 + -(1 / (d + 1 : ℝ) ^ 2) = ((d : ℝ) * (d + 2)) / (d + 1 : ℝ) ^ 2 by
        field_simp; ring, div_pow, ← pow_mul]
    rw [show ((d + 1 : ℝ) ^ 2 - d) / (d + 1 : ℝ) ^ 2 = 1 + d * -(1 / (d + 1 : ℝ) ^ 2) by
      field_simp; ring, ← h1]; exact one_add_mul_le_pow hge d
  have hmul : ((d + 1 : ℝ) ^ 2 - d) * (d + 2) ^ 2 / (d + 1 : ℝ) ^ 4 ≤
      ((d : ℝ) ^ d * (d + 2) ^ (d + 2)) / (d + 1 : ℝ) ^ (2 * d + 2) := by
    have h := mul_le_mul_of_nonneg_right hbern (by positivity : (0 : ℝ) ≤ (d + 2) ^ 2 / (d + 1) ^ 2)
    have hpow_d : (d + 1 : ℝ) ^ (2 * d) * (d + 1 : ℝ) ^ 2 = (d + 1 : ℝ) ^ (2 * d + 2) := by
      rw [← pow_add]
    have hpow_n : ((d : ℝ) * (d + 2)) ^ d * (d + 2) ^ 2 = (d : ℝ) ^ d * (d + 2) ^ (d + 2) := by
      rw [mul_pow, mul_assoc, ← pow_add]
    rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, hpow_d, hpow_n] at h
    simpa [show (2 : ℕ) + 2 = 4 by rfl] using h
  have hpoly : (d + 1 : ℝ) ^ 4 < ((d + 1 : ℝ) ^ 2 - d) * (d + 2) ^ 2 := by
    have : ((d + 1 : ℝ) ^ 2 - d) * (d + 2) ^ 2 - (d + 1 : ℝ) ^ 4 =
        (d : ℝ) ^ 3 + 3 * (d : ℝ) ^ 2 + 4 * d + 3 := by ring
    nlinarith [hd_pos]
  have hpow : (d + 1 : ℝ) ^ (2 * d + 2) < (d : ℝ) ^ d * (d + 2) ^ (d + 2) :=
    (one_lt_div (by positivity : (0 : ℝ) < (d + 1 : ℝ) ^ (2 * d + 2))).mp
      (((one_lt_div (by positivity : (0 : ℝ) < (d + 1 : ℝ) ^ 4)).mpr hpoly).trans_le hmul)
  calc (d + 1 : ℝ) ^ (d + 1) * (d + 1 : ℝ) ^ (d + 1)
      = (d + 1 : ℝ) ^ (2 * d + 2) := by rw [← pow_add]; ring_nf
    _ < (d : ℝ) ^ d * (d + 2 : ℝ) ^ (d + 2) := hpow
    _ = (d : ℝ) ^ d * (d + 1 + 1 : ℝ) ^ (d + 1 + 1) := by ring_nf

/-- Exact critical value for `d = 1`: `kuruklisCrit 1 = 1 / 4`. -/
theorem kuruklisCrit_one : kuruklisCrit 1 = 1 / 4 := by rw [kuruklisCrit_def]; norm_num

/-- Exact critical value for `d = 2`: `kuruklisCrit 2 = 4 / 27`. -/
theorem kuruklisCrit_two : kuruklisCrit 2 = 4 / 27 := by rw [kuruklisCrit_def]; norm_num

/-- Exact critical value for `d = 3`: `kuruklisCrit 3 = 27 / 256`. -/
theorem kuruklisCrit_three : kuruklisCrit 3 = 27 / 256 := by rw [kuruklisCrit_def]; norm_num

/-- Exact critical value for `d = 4`: `kuruklisCrit 4 = 256 / 3125`. -/
theorem kuruklisCrit_four : kuruklisCrit 4 = 256 / 3125 := by rw [kuruklisCrit_def]; norm_num

/-- Exact critical value for `d = 5`: `kuruklisCrit 5 = 3125 / 46656`. -/
theorem kuruklisCrit_five : kuruklisCrit 5 = 3125 / 46656 := by rw [kuruklisCrit_def]; norm_num

/-- Lower critical parameter bound `(|a| - 1) / |a|^(d + 1)`. -/
noncomputable def kuruklisLowerBound (d : ℕ) (a : ℝ) : ℝ := (|a| - 1) / |a| ^ (d + 1)

/-- Definitional equality for `kuruklisLowerBound`. -/
theorem kuruklisLowerBound_def (d : ℕ) (a : ℝ) :
    kuruklisLowerBound d a = (|a| - 1) / |a| ^ (d + 1) := by rfl

end BasicAPI

/-! ### 2. Trigonometric Monotonicity and `kuruklisAngle` -/

section TrigMonotonicity

private lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) : |Real.sin (n * θ)| ≤ n * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc |Real.sin (n * θ) * Real.cos θ + Real.cos (n * θ) * Real.sin θ|
        ≤ |Real.sin (n * θ)| * |Real.cos θ| + |Real.cos (n * θ)| * |Real.sin θ| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |Real.sin (n * θ)| * 1 + 1 * |Real.sin θ| := by gcongr <;> exact Real.abs_cos_le_one _
      _ ≤ (n + 1 : ℝ) * |Real.sin θ| := by linarith

/-- Positivity of `sin(kθ)` on `(0, π / (d + 1))` for `1 ≤ k ≤ d`. -/
theorem sin_nat_pos_of_mem_Ioo {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / (d + 1))) : 0 < Real.sin (k * θ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk_le : (k : ℝ) ≤ d := by exact_mod_cast hkd
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hk_pos hθ.1) ?_
  have h1 : (k : ℝ) * θ < k * (Real.pi / (d + 1)) := mul_lt_mul_of_pos_left hθ.2 hk_pos
  have h2 : (k : ℝ) * (Real.pi / (d + 1)) ≤ Real.pi := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  exact h1.trans_le h2

/-- Positivity of `sin((d + 1)θ)` on `(0, π / (d + 1))`. -/
theorem sin_succ_pos_of_mem_Ioo {d : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / (d + 1))) : 0 < Real.sin ((d + 1 : ℝ) * θ) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hθ.1)
    ((mul_lt_mul_of_pos_left hθ.2 (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))

private lemma cos_succ_lt_one_of_mem_Ioo {d : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / (d + 1))) : Real.cos ((d + 1 : ℝ) * θ) < 1 := by
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have h1 := mul_pos hd1 hθ.1
  have h2 := (mul_lt_mul_of_pos_left hθ.2 hd1).trans_eq (mul_div_cancel₀ _ hd1.ne')
  simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2.le⟩ h1

/-- Strict monotonicity of `θ ↦ sin(dθ) / sin((d + 1)θ)` on `(0, π / (d + 1))` for `1 ≤ d`. -/
theorem strictMonoOn_sin_div_sin_succ {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (fun θ : ℝ ↦ Real.sin (d * θ) / Real.sin ((d + 1) * θ))
      (Set.Ioo 0 (Real.pi / (d + 1))) := by
  have hderiv : ∀ θ ∈ Set.Ioo 0 (Real.pi / (d + 1)),
      HasDerivAt (fun x : ℝ ↦ Real.sin (d * x) / Real.sin ((d + 1) * x))
        ((d * Real.cos (d * θ) * Real.sin ((d + 1) * θ) -
            (d + 1) * Real.sin (d * θ) * Real.cos ((d + 1) * θ)) /
          Real.sin ((d + 1) * θ) ^ 2) θ := fun θ hθ ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.sin (d * x)) (Real.cos (d * θ) * d) θ := by
      simpa using (hasDerivAt_const_mul (x := θ) (d : ℝ)).sin
    have h2 : HasDerivAt (fun x ↦ Real.sin ((d + 1) * x))
        (Real.cos ((d + 1) * θ) * (d + 1)) θ := by
      simpa using (hasDerivAt_const_mul (x := θ) (d + 1 : ℝ)).sin
    convert h1.div h2 (sin_succ_pos_of_mem_Ioo hθ).ne' using 1; ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _)
    (fun θ hθ ↦ (hderiv θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ (hderiv θ (interior_subset hθ)).hasDerivWithinAt) fun θ hθ ↦ ?_
  have hθ' := interior_subset hθ
  have hsin_d := sin_nat_pos_of_mem_Ioo hd le_rfl hθ'
  have hsin_1 : 0 < Real.sin θ := by simpa using sin_nat_pos_of_mem_Ioo le_rfl hd hθ'
  have hle_sin : Real.sin (d * θ) ≤ d * Real.sin θ := by
    have := abs_sin_nat_mul_le d θ; rwa [abs_of_pos hsin_d, abs_of_pos hsin_1] at this
  have hdiff : Real.sin ((d + 1 : ℝ) * θ) * Real.cos (d * θ) -
      Real.cos ((d + 1 : ℝ) * θ) * Real.sin (d * θ) = Real.sin θ := by
    rw [← Real.sin_sub]; ring_nf
  have hnum_eq : d * Real.cos (d * θ) * Real.sin ((d + 1) * θ) -
      (d + 1) * Real.sin (d * θ) * Real.cos ((d + 1) * θ) =
      d * Real.sin θ - Real.sin (d * θ) * Real.cos ((d + 1) * θ) := by
    linear_combination (d : ℝ) * hdiff
  have hmul_lt : Real.sin (d * θ) * Real.cos ((d + 1) * θ) < Real.sin (d * θ) := by
    simpa using mul_lt_mul_of_pos_left (cos_succ_lt_one_of_mem_Ioo hθ') hsin_d
  rw [hnum_eq]; exact div_pos (by linarith) (pow_pos (sin_succ_pos_of_mem_Ioo hθ') 2)

private lemma tendsto_sin_nat_div_sin_succ_zero (k d : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun θ : ℝ ↦ Real.sin (k * θ) / Real.sin ((d + 1) * θ))
      (𝓝[>] 0) (𝓝 ((k : ℝ) / (d + 1))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let g : ℝ → ℝ := fun θ ↦ (k * Real.sinc (k * θ)) / ((d + 1) * Real.sinc ((d + 1) * θ))
  have hcont : ContinuousAt g 0 := ContinuousAt.div
    (continuousAt_const.mul (Real.continuous_sinc.continuousAt.comp
      (continuousAt_const.mul continuousAt_id)))
    (continuousAt_const.mul (Real.continuous_sinc.continuousAt.comp
      (continuousAt_const.mul continuousAt_id)))
    (by simp only [mul_zero, Real.sinc_zero, mul_one, ne_eq]; positivity)
  have heq : (fun θ : ℝ ↦ Real.sin (k * θ) / Real.sin ((d + 1) * θ)) =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ; dsimp [g]
    rw [Real.sinc_of_ne_zero (mul_ne_zero hk_pos.ne' hθ_ne),
      Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hθ_ne)]; field_simp
  exact Tendsto.congr' heq.symm
    (by simpa [g, Real.sinc_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds)

private lemma tendsto_sin_nat_div_sin_succ_atTop {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    Tendsto (fun θ : ℝ ↦ Real.sin (k * θ) / Real.sin ((d + 1) * θ))
      (𝓝[<] (Real.pi / (d + 1))) atTop := by
  set θ₀ : ℝ := Real.pi / (d + 1); have hθ₀_pos : 0 < θ₀ := div_pos Real.pi_pos (by positivity)
  have hsin_pos : 0 < Real.sin (k * θ₀) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk_le : (k : ℝ) ≤ d := by exact_mod_cast hkd
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hk_pos hθ₀_pos) ?_
    dsimp [θ₀]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_num : Tendsto (fun θ : ℝ ↦ Real.sin (k * θ)) (𝓝[<] θ₀) (𝓝 (Real.sin (k * θ₀))) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hsin_den : Tendsto (fun θ : ℝ ↦ Real.sin ((d + 1) * θ)) (𝓝[<] θ₀) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hval : Real.sin ((d + 1 : ℝ) * θ₀) = 0 := by
        rw [show (d + 1 : ℝ) * θ₀ = Real.pi from mul_div_cancel₀ _ (by positivity), Real.sin_pi]
      exact hval ▸ (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hθ₀_pos] with θ hθ; exact sin_succ_pos_of_mem_Ioo hθ
  have hinv : Tendsto (fun θ : ℝ ↦ (Real.sin ((d + 1) * θ))⁻¹) (𝓝[<] θ₀) atTop :=
    fun s hs ↦ tendsto_inv_nhdsGT_zero.comp hsin_den hs
  simpa only [div_eq_mul_inv] using hsin_num.pos_mul_atTop hsin_pos hinv

private lemma lt_of_strictMonoOn_tendsto_nhdsGT {B L : ℝ} {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Set.Ioo 0 B)) (hlim : Tendsto f (𝓝[>] 0) (𝓝 L))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 B) : L < f θ := by
  have hhalf : θ / 2 ∈ Set.Ioo 0 B := ⟨half_pos hθ.1, (half_lt_self hθ.1).trans hθ.2⟩
  have hle : L ≤ f (θ / 2) := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hθ.1)] with t ht
    exact (hmono.le_iff_le ⟨ht.1, ht.2.trans hhalf.2⟩ hhalf).mpr ht.2.le)
  exact hle.trans_lt (hmono hhalf hθ (half_lt_self hθ.1))

private lemma existsUnique_Ioo_of_strictMono {B L : ℝ} (hB : 0 < B) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo 0 B)) (hmono : StrictMonoOn f (Set.Ioo 0 B))
    (hlim0 : Tendsto f (𝓝[>] 0) (𝓝 L)) (hlimB : Tendsto f (𝓝[<] B) atTop)
    {y : ℝ} (hy : L < y) : ∃! θ : ℝ, θ ∈ Set.Ioo 0 B ∧ f θ = y := by
  obtain ⟨θ₁, hθ₁_lt, hθ₁_mem⟩ :=
    ((hlim0.eventually (gt_mem_nhds hy)).and (Ioo_mem_nhdsGT hB)).exists
  obtain ⟨θ₂, hθ₂_gt, hθ₂_mem⟩ :=
    ((hlimB.eventually (eventually_gt_atTop y)).and (Ioo_mem_nhdsLT hθ₁_mem.2)).exists
  have hsub : Set.Icc θ₁ θ₂ ⊆ Set.Ioo 0 B := fun θ hθ ↦
    ⟨hθ₁_mem.1.trans_le hθ.1, hθ.2.trans_lt hθ₂_mem.2⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
    intermediate_value_Icc hθ₂_mem.1.le (hcont.mono hsub) ⟨hθ₁_lt.le, hθ₂_gt.le⟩
  exact ⟨θ, ⟨hsub hθ_mem, hθ_eq⟩, fun ψ ⟨hψ, hψ_eq⟩ ↦
    hmono.injOn hψ (hsub hθ_mem) (hψ_eq.trans hθ_eq.symm)⟩

/-- Existence and uniqueness of the Kuruklis angle in `(0, π / (d + 1))` solving
`sin(dφ) / sin((d + 1)φ) = r` for `1 ≤ d` and `d / (d + 1) < r`. -/
theorem existsUnique_kuruklisAngle {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr : (d : ℝ) / (d + 1) < r) :
    ∃! φ : ℝ, φ ∈ Set.Ioo 0 (Real.pi / (d + 1)) ∧
      Real.sin (d * φ) / Real.sin ((d + 1) * φ) = r :=
  existsUnique_Ioo_of_strictMono (div_pos Real.pi_pos (by positivity))
    (fun θ hθ ↦ ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.div
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
      (sin_succ_pos_of_mem_Ioo hθ).ne').continuousWithinAt)
    (strictMonoOn_sin_div_sin_succ hd) (tendsto_sin_nat_div_sin_succ_zero d d hd)
    (tendsto_sin_nat_div_sin_succ_atTop hd le_rfl) hr

/-- For `1 ≤ d` and `r > d / (d + 1)`, the unique angle `φ ∈ (0, π / (d + 1))` solving
`sin(dφ) / sin((d + 1)φ) = r`; returns `0` outside this domain. -/
noncomputable def kuruklisAngle (d : ℕ) (r : ℝ) : ℝ :=
  if h : 1 ≤ d ∧ (d : ℝ) / (d + 1) < r then
    Classical.choose (existsUnique_kuruklisAngle h.1 h.2).exists
  else 0

/-- For `1 ≤ d` and `r > d / (d + 1)`, `kuruklisAngle d r ∈ (0, π / (d + 1))`. -/
theorem kuruklisAngle_mem_Ioo {d : ℕ} {r : ℝ} (hd : 1 ≤ d) (hr : (d : ℝ) / (d + 1) < r) :
    kuruklisAngle d r ∈ Set.Ioo 0 (Real.pi / (d + 1)) := by
  have h : 1 ≤ d ∧ (d : ℝ) / (d + 1) < r := ⟨hd, hr⟩; simp only [kuruklisAngle, h]
  exact (Classical.choose_spec (existsUnique_kuruklisAngle h.1 h.2).exists).1

/-- For `1 ≤ d` and `r > d / (d + 1)`, `kuruklisAngle d r` solves
`sin(dφ) / sin((d + 1)φ) = r`. -/
theorem kuruklisAngle_spec {d : ℕ} {r : ℝ} (hd : 1 ≤ d) (hr : (d : ℝ) / (d + 1) < r) :
    Real.sin (d * kuruklisAngle d r) / Real.sin ((d + 1) * kuruklisAngle d r) = r := by
  have h : 1 ≤ d ∧ (d : ℝ) / (d + 1) < r := ⟨hd, hr⟩; simp only [kuruklisAngle, h]
  exact (Classical.choose_spec (existsUnique_kuruklisAngle h.1 h.2).exists).2

/-- Lower bound `d / (d + 1) < sin(dφ) / sin((d + 1)φ)` on `(0, π / (d + 1))` for `1 ≤ d`. -/
theorem div_lt_sin_div_sin_succ {d : ℕ} (hd : 1 ≤ d) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / (d + 1))) :
    (d : ℝ) / (d + 1) < Real.sin (d * φ) / Real.sin ((d + 1) * φ) :=
  lt_of_strictMonoOn_tendsto_nhdsGT (strictMonoOn_sin_div_sin_succ hd)
    (tendsto_sin_nat_div_sin_succ_zero d d hd) hφ

/-- Uniqueness characterization of `kuruklisAngle`. -/
theorem kuruklisAngle_eq {d : ℕ} {r φ : ℝ} (hd : 1 ≤ d)
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / (d + 1)))
    (hsolve : Real.sin (d * φ) / Real.sin ((d + 1) * φ) = r) :
    kuruklisAngle d r = φ := by
  have hr : (d : ℝ) / (d + 1) < r := hsolve ▸ div_lt_sin_div_sin_succ hd hφ
  exact (strictMonoOn_sin_div_sin_succ hd).injOn (kuruklisAngle_mem_Ioo hd hr) hφ
    ((kuruklisAngle_spec hd hr).trans hsolve.symm)

/-- For `1 ≤ d`, `kuruklisAngle d` is strictly increasing on `(d / (d + 1), ∞)`. -/
theorem kuruklisAngle_strictMono {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (kuruklisAngle d) (Set.Ioi ((d : ℝ) / (d + 1))) := by
  intro r₁ hr₁ r₂ hr₂ hlt; have h1 := kuruklisAngle_mem_Ioo hd hr₁
  have h2 := kuruklisAngle_mem_Ioo hd hr₂; by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · have hs1 := kuruklisAngle_spec hd hr₁; have hs2 := kuruklisAngle_spec hd hr₂
    rw [heq, hs1] at hs2; linarith
  · have hmono := (strictMonoOn_sin_div_sin_succ hd) h2 h1 hgt; dsimp only at hmono
    rw [kuruklisAngle_spec hd hr₁, kuruklisAngle_spec hd hr₂] at hmono; linarith

/-- Upper critical parameter bound `sqrt(a^2 + 1 - 2|a| cos φ) / |a|^(d + 1)` where
`φ = kuruklisAngle d (1 / |a|)`. -/
noncomputable def kuruklisUpperBound (d : ℕ) (a : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + 1 - 2 * |a| * Real.cos (kuruklisAngle d (1 / |a|))) / |a| ^ (d + 1)

/-- Definitional equality for `kuruklisUpperBound`. -/
theorem kuruklisUpperBound_def (d : ℕ) (a : ℝ) :
    kuruklisUpperBound d a =
      Real.sqrt (a ^ 2 + 1 - 2 * |a| * Real.cos (kuruklisAngle d (1 / |a|))) / |a| ^ (d + 1) := by
  rfl

/-- Symmetry of `kuruklisUpperBound` under taking absolute value. -/
theorem kuruklisUpperBound_abs (d : ℕ) (a : ℝ) :
    kuruklisUpperBound d |a| = kuruklisUpperBound d a := by simp [kuruklisUpperBound_def]

private lemma sin_sub_mul_cos_pos {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / (d + 1))) :
    0 < Real.sin (d * θ) - d * Real.sin θ * Real.cos ((d + 1) * θ) := by
  let g : ℝ → ℝ := fun x ↦ Real.sin (d * x) - d * Real.sin x * Real.cos ((d + 1) * x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (d * (d + 2) * Real.sin x * Real.sin ((d + 1) * x)) x :=
    fun x ↦ by
      have h1 : HasDerivAt (fun t ↦ Real.sin (d * t)) (Real.cos (d * x) * d) x := by
        simpa using (hasDerivAt_const_mul (x := x) (d : ℝ)).sin
      have h2 : HasDerivAt (fun t ↦ Real.cos ((d + 1) * t))
          (-Real.sin ((d + 1) * x) * (d + 1)) x := by
        simpa using (hasDerivAt_const_mul (x := x) (d + 1 : ℝ)).cos
      have hcos : Real.cos (d * x) =
          Real.cos ((d + 1) * x) * Real.cos x + Real.sin ((d + 1) * x) * Real.sin x := by
        rw [← Real.cos_sub]; ring_nf
      refine (h1.sub (((Real.hasDerivAt_sin x).const_mul (d : ℝ)).mul h2)).congr_deriv ?_
      rw [hcos]; ring
  have hmono : StrictMonoOn g (Set.Ico 0 (Real.pi / (d + 1))) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico _ _)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Ico] at hx; have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hsin1 : 0 < Real.sin x := by simpa using sin_nat_pos_of_mem_Ioo le_rfl hd hx
    have hsin2 := sin_succ_pos_of_mem_Ioo hx; positivity
  simpa [g] using hmono ⟨le_rfl, div_pos Real.pi_pos (by positivity)⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1

private lemma strictMonoOn_sin_div_sin_succ_one {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (fun θ : ℝ ↦ Real.sin θ / Real.sin ((d + 1) * θ))
      (Set.Ioo 0 (Real.pi / (d + 1))) := by
  have hderiv : ∀ θ ∈ Set.Ioo 0 (Real.pi / (d + 1)),
      HasDerivAt (fun x : ℝ ↦ Real.sin x / Real.sin ((d + 1) * x))
        ((Real.cos θ * Real.sin ((d + 1) * θ) -
            (d + 1) * Real.sin θ * Real.cos ((d + 1) * θ)) /
          Real.sin ((d + 1) * θ) ^ 2) θ := fun θ hθ ↦ by
    have h2 : HasDerivAt (fun x ↦ Real.sin ((d + 1) * x))
        (Real.cos ((d + 1) * θ) * (d + 1)) θ := by
      simpa using (hasDerivAt_const_mul (x := θ) (d + 1 : ℝ)).sin
    convert (Real.hasDerivAt_sin θ).div h2 (sin_succ_pos_of_mem_Ioo hθ).ne' using 1; ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _)
    (fun θ hθ ↦ (hderiv θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ (hderiv θ (interior_subset hθ)).hasDerivWithinAt) fun θ hθ ↦ ?_
  have hθ' := interior_subset hθ
  have hsin_d : Real.sin ((d + 1 : ℝ) * θ) * Real.cos θ -
      Real.cos ((d + 1 : ℝ) * θ) * Real.sin θ = Real.sin (d * θ) := by rw [← Real.sin_sub]; ring_nf
  have hnum : Real.cos θ * Real.sin ((d + 1) * θ) -
      (d + 1) * Real.sin θ * Real.cos ((d + 1) * θ) =
      Real.sin (d * θ) - d * Real.sin θ * Real.cos ((d + 1) * θ) := by linear_combination hsin_d
  rw [hnum]; exact div_pos (sin_sub_mul_cos_pos hd hθ') (pow_pos (sin_succ_pos_of_mem_Ioo hθ') 2)

/-- Strict monotonicity of the Kuruklis parameter curve
`θ ↦ sin(dθ)^d * sin θ / sin((d + 1)θ)^(d + 1)` on `(0, π / (d + 1))` for `1 ≤ d`. -/
theorem strictMonoOn_kuruklisParam {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (fun θ : ℝ ↦ Real.sin (d * θ) ^ d * Real.sin θ / Real.sin ((d + 1) * θ) ^ (d + 1))
      (Set.Ioo 0 (Real.pi / (d + 1))) := by
  have heq : ∀ θ : ℝ, Real.sin (d * θ) ^ d * Real.sin θ / Real.sin ((d + 1) * θ) ^ (d + 1) =
      (Real.sin (d * θ) / Real.sin ((d + 1) * θ)) ^ d *
        (Real.sin θ / Real.sin ((d + 1) * θ)) := fun θ ↦ by rw [div_pow, pow_succ]; ring
  intro θ₁ hθ₁ θ₂ hθ₂ hlt; dsimp only; rw [heq θ₁, heq θ₂]
  have hr1 : 0 < Real.sin (d * θ₁) / Real.sin ((d + 1) * θ₁) :=
    div_pos (sin_nat_pos_of_mem_Ioo hd le_rfl hθ₁) (sin_succ_pos_of_mem_Ioo hθ₁)
  have hh1 : 0 < Real.sin θ₁ / Real.sin ((d + 1) * θ₁) :=
    div_pos (by simpa using sin_nat_pos_of_mem_Ioo le_rfl hd hθ₁) (sin_succ_pos_of_mem_Ioo hθ₁)
  exact mul_lt_mul'' (pow_lt_pow_left₀ (strictMonoOn_sin_div_sin_succ hd hθ₁ hθ₂ hlt) hr1.le
    (by omega)) (strictMonoOn_sin_div_sin_succ_one hd hθ₁ hθ₂ hlt) (pow_nonneg hr1.le d) hh1.le

private lemma tendsto_kuruklisParam_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun θ : ℝ ↦ Real.sin (d * θ) ^ d * Real.sin θ / Real.sin ((d + 1) * θ) ^ (d + 1))
      (𝓝[>] 0) (𝓝 (kuruklisCrit d)) := by
  have hlim1 := (tendsto_sin_nat_div_sin_succ_zero d d hd).pow d
  have hlim2 : Tendsto (fun θ : ℝ ↦ Real.sin θ / Real.sin ((d + 1) * θ))
      (𝓝[>] 0) (𝓝 (1 / (d + 1 : ℝ))) := by simpa using tendsto_sin_nat_div_sin_succ_zero 1 d le_rfl
  have hprod := hlim1.mul hlim2
  rw [show ((d : ℝ) / (d + 1)) ^ d * (1 / (d + 1 : ℝ)) = kuruklisCrit d by
    rw [kuruklisCrit_def, div_pow, pow_succ]; field_simp] at hprod
  exact hprod.congr fun θ ↦ by rw [div_pow, pow_succ]; ring

private lemma tendsto_kuruklisParam_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun θ : ℝ ↦ Real.sin (d * θ) ^ d * Real.sin θ / Real.sin ((d + 1) * θ) ^ (d + 1))
      (𝓝[<] (Real.pi / (d + 1))) atTop := by
  have hr := (tendsto_pow_atTop (by omega : d ≠ 0)).comp
    (tendsto_sin_nat_div_sin_succ_atTop hd le_rfl)
  have hh : Tendsto (fun θ : ℝ ↦ Real.sin θ / Real.sin ((d + 1) * θ))
      (𝓝[<] (Real.pi / (d + 1))) atTop := by
    simpa using tendsto_sin_nat_div_sin_succ_atTop le_rfl hd
  exact (hr.atTop_mul_atTop₀ hh).congr fun θ ↦ by
    dsimp only [Function.comp_apply]; rw [div_pow, pow_succ]; ring

/-- For `1 ≤ d` and `θ ∈ (0, π / (d + 1))`, the Kuruklis parameter strictly exceeds
`kuruklisCrit d`. -/
theorem kuruklisCrit_lt_kuruklisParam {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / (d + 1))) :
    kuruklisCrit d <
      Real.sin (d * θ) ^ d * Real.sin θ / Real.sin ((d + 1) * θ) ^ (d + 1) :=
  lt_of_strictMonoOn_tendsto_nhdsGT (strictMonoOn_kuruklisParam hd)
    (tendsto_kuruklisParam_zero hd) hθ

/-- Trigonometric parameterization of `kuruklisUpperBound d a` for `0 < |a| < (d + 1) / d`. -/
theorem kuruklisUpperBound_eq_kuruklisParam {d : ℕ} (hd : 1 ≤ d) {a : ℝ}
    (ha0 : a ≠ 0) (ha_lt : |a| < (d + 1 : ℝ) / d) :
    kuruklisUpperBound d a =
      Real.sin (d * kuruklisAngle d (1 / |a|)) ^ d *
          Real.sin (kuruklisAngle d (1 / |a|)) /
        Real.sin ((d + 1) * kuruklisAngle d (1 / |a|)) ^ (d + 1) := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha0
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (d : ℝ) / (d + 1) < 1 / |a| := by
    rw [div_lt_div_iff₀ (by positivity) ha_pos]; linarith [(lt_div_iff₀ hd_pos).mp ha_lt]
  set φ := kuruklisAngle d (1 / |a|)
  have hφ : φ ∈ Set.Ioo 0 (Real.pi / (d + 1)) := kuruklisAngle_mem_Ioo hd hr
  have hsin_d := sin_nat_pos_of_mem_Ioo hd le_rfl hφ
  have hsin_1 : 0 < Real.sin φ := by
    simpa only [Nat.cast_one, one_mul] using sin_nat_pos_of_mem_Ioo le_rfl hd hφ
  have hsin_s := sin_succ_pos_of_mem_Ioo hφ
  have ha_eq : |a| = Real.sin ((d + 1) * φ) / Real.sin (d * φ) := by
    have := congrArg Inv.inv (kuruklisAngle_spec hd hr); simpa [inv_div, φ] using this.symm
  have htrig : Real.sin ((d + 1) * φ) ^ 2 + Real.sin (d * φ) ^ 2 -
      2 * Real.sin ((d + 1) * φ) * Real.sin (d * φ) * Real.cos φ = Real.sin φ ^ 2 := by
    rw [show (d + 1 : ℝ) * φ = d * φ + φ by ring, Real.sin_add]
    nlinarith [Real.cos_sq_add_sin_sq (d * φ), Real.cos_sq_add_sin_sq φ]
  have hrad : a ^ 2 + 1 - 2 * |a| * Real.cos φ = (Real.sin φ / Real.sin (d * φ)) ^ 2 := by
    rw [← sq_abs a, ha_eq, div_pow, div_pow]; field_simp [hsin_d.ne']; linarith [htrig]
  have ha_pow : |a| ^ (d + 1) = (Real.sin ((d + 1) * φ) / Real.sin (d * φ)) ^ (d + 1) := by
    rw [ha_eq]
  rw [kuruklisUpperBound_def]
  change Real.sqrt (a ^ 2 + 1 - 2 * |a| * Real.cos φ) / |a| ^ (d + 1) = _
  rw [hrad, Real.sqrt_sq (div_pos hsin_1 hsin_d).le, ha_pow, div_pow, pow_succ (Real.sin (d * φ)) d]
  field_simp [hsin_d.ne', hsin_s.ne']

/-- Trigonometric parameterization of `kuruklisUpperBound d (1 / R)` for `d / (d + 1) < R`. -/
theorem kuruklisUpperBound_inv_eq_kuruklisParam {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : (d : ℝ) / (d + 1) < R) :
    kuruklisUpperBound d (1 / R) =
      Real.sin (d * kuruklisAngle d R) ^ d * Real.sin (kuruklisAngle d R) /
        Real.sin ((d + 1) * kuruklisAngle d R) ^ (d + 1) := by
  have hR_pos : 0 < R := (div_pos (by exact_mod_cast hd) (by positivity)).trans hR
  have hinv_lt : |1 / R| < (d + 1 : ℝ) / d := by
    rw [abs_of_pos (one_div_pos.mpr hR_pos), div_lt_div_iff₀ hR_pos (by exact_mod_cast hd)]
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < d + 1)).mp hR]
  rw [kuruklisUpperBound_eq_kuruklisParam hd (one_div_ne_zero hR_pos.ne') hinv_lt,
    abs_of_pos (one_div_pos.mpr hR_pos), one_div_div, div_one]

/-- Strict inequality `kuruklisCrit d < kuruklisUpperBound d (1 / R)` for `d / (d + 1) < R`. -/
theorem kuruklisCrit_lt_kuruklisUpperBound_inv {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : (d : ℝ) / (d + 1) < R) : kuruklisCrit d < kuruklisUpperBound d (1 / R) := by
  rw [kuruklisUpperBound_inv_eq_kuruklisParam hd hR]
  exact kuruklisCrit_lt_kuruklisParam hd (kuruklisAngle_mem_Ioo hd hR)

/-- Radical form of `kuruklisUpperBound d (1 / R)` for `d / (d + 1) < R`. -/
theorem kuruklisUpperBound_inv_eq {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : (d : ℝ) / (d + 1) < R) :
    kuruklisUpperBound d (1 / R) =
      R ^ d * Real.sqrt (R ^ 2 + 1 - 2 * R * Real.cos (kuruklisAngle d R)) := by
  have hR_pos : 0 < R := (div_pos (by exact_mod_cast hd) (by positivity)).trans hR
  rw [kuruklisUpperBound_def, abs_of_pos (one_div_pos.mpr hR_pos), one_div_div, div_one]
  have hnum : (1 / R) ^ 2 + 1 - 2 * (1 / R) * Real.cos (kuruklisAngle d R) =
      (R ^ 2 + 1 - 2 * R * Real.cos (kuruklisAngle d R)) / R ^ 2 := by
    field_simp [hR_pos.ne']; ring
  rw [hnum, Real.sqrt_div (by nlinarith [sq_nonneg (R - 1), Real.cos_le_one (kuruklisAngle d R)]),
    Real.sqrt_sq hR_pos.le, one_div, inv_pow, pow_succ]
  field_simp [hR_pos.ne']; rw [pow_succ]; ring

/-- Explicit polar root identity: for `θ ∈ (0, π / (d + 1))`,
`(sin(dθ) / sin((d + 1)θ)) * exp(i θ)` is a root of `kuruklisPoly c d` for
`c = sin(dθ)^d * sin θ / sin((d + 1)θ)^(d + 1)`. -/
theorem kuruklisPoly_isRoot_polar {d : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / (d + 1))) :
    (kuruklisPoly (Real.sin (d * θ) ^ d * Real.sin θ / Real.sin ((d + 1) * θ) ^ (d + 1)) d).IsRoot
      (((Real.sin (d * θ) / Real.sin ((d + 1) * θ)) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hsin_s : Real.sin ((d + 1 : ℝ) * θ) ≠ 0 := (sin_succ_pos_of_mem_Ioo hθ).ne'
  set r : ℝ := Real.sin (d * θ) / Real.sin ((d + 1) * θ)
  set c : ℝ := Real.sin (d * θ) ^ d * Real.sin θ / Real.sin ((d + 1) * θ) ^ (d + 1)
  have hc_eq : c = r ^ d * Real.sin θ / Real.sin ((d + 1) * θ) := by
    dsimp [c, r]; rw [div_pow, pow_succ]; ring
  set w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw_eq : (((Real.sin (d * θ) / Real.sin ((d + 1) * θ)) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I)) = w := by dsimp [w, r]; rw [Complex.ofReal_div]
  rw [isRoot_kuruklisPoly_iff, hw_eq]
  have hw_pow : ∀ n : ℕ, w ^ n = (r : ℂ) ^ n * Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) :=
    fun n ↦ by dsimp [w]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hsub : w ^ (d + 1) - w ^ d =
      (r : ℂ) ^ d * ((r : ℂ) * Complex.exp (((d + 1 : ℝ) * θ : ℝ) * Complex.I) -
        Complex.exp (((d : ℝ) * θ : ℝ) * Complex.I)) := by
    rw [hw_pow (d + 1), hw_pow d, pow_succ']; push_cast; ring
  have him : ((r : ℂ) * Complex.exp (((d + 1 : ℝ) * θ : ℝ) * Complex.I) -
      Complex.exp (((d : ℝ) * θ : ℝ) * Complex.I)).im = 0 := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]
    have hsin_s' : Real.sin (d * θ + θ) ≠ 0 := by simpa [add_mul] using hsin_s
    dsimp [r]
    rw [show (d + 1 : ℝ) * θ = d * θ + θ by ring, div_mul_eq_mul_div,
      mul_div_cancel_right₀ _ hsin_s', sub_self]
  have hre : ((r : ℂ) * Complex.exp (((d + 1 : ℝ) * θ : ℝ) * Complex.I) -
      Complex.exp (((d : ℝ) * θ : ℝ) * Complex.I)).re = -Real.sin θ / Real.sin ((d + 1) * θ) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
    dsimp [r]
    have hdiff : Real.sin (d * θ) * Real.cos ((d + 1) * θ) -
        Real.cos (d * θ) * Real.sin ((d + 1) * θ) = -Real.sin θ := by
      have : Real.sin (d * θ - (d + 1) * θ) = Real.sin (-θ) := by ring_nf
      rwa [Real.sin_sub, Real.sin_neg] at this
    rw [div_mul_eq_mul_div, div_sub' hsin_s]; linear_combination hdiff / Real.sin ((d + 1) * θ)
  refine Complex.ext ?_ ?_
  · rw [Complex.add_re, hsub, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hre, Complex.ofReal_re, hc_eq, Complex.zero_re]; ring
  · rw [Complex.add_im, hsub, Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, him, mul_zero, Complex.ofReal_im, add_zero,
      Complex.zero_im]

/-- For `1 ≤ d` and `c > kuruklisCrit d`, there is a unique angle `θ ∈ (0, π / (d + 1))`
such that `sin(dθ)^d * sin θ / sin((d + 1)θ)^(d + 1) = c`. -/
theorem exists_angle_param_eq {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : kuruklisCrit d < c) :
    ∃! θ : ℝ, θ ∈ Set.Ioo 0 (Real.pi / (d + 1)) ∧
      Real.sin (d * θ) ^ d * Real.sin θ / Real.sin ((d + 1) * θ) ^ (d + 1) = c :=
  existsUnique_Ioo_of_strictMono (div_pos Real.pi_pos (by positivity))
    (fun θ hθ ↦ (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow d).mul
      Real.continuous_sin).continuousAt.div
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow (d + 1)).continuousAt
      (pow_ne_zero _ (sin_succ_pos_of_mem_Ioo hθ).ne') |>.continuousWithinAt)
    (strictMonoOn_kuruklisParam hd) (tendsto_kuruklisParam_zero hd)
    (tendsto_kuruklisParam_atTop hd) hc

/-- Explicit complex root witness for `c > kuruklisCrit d` (`1 ≤ d`) with modulus
`> d / (d + 1)`. -/
theorem exists_complex_root_of_kuruklisCrit_lt {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc : kuruklisCrit d < c) :
    ∃ θ ∈ Set.Ioo 0 (Real.pi / (d + 1)),
      Real.sin (d * θ) ^ d * Real.sin θ / Real.sin ((d + 1) * θ) ^ (d + 1) = c ∧
      (kuruklisPoly c d).IsRoot
        (((Real.sin (d * θ) / Real.sin ((d + 1) * θ)) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∧
      (d : ℝ) / (d + 1) <
        ‖((Real.sin (d * θ) / Real.sin ((d + 1) * θ)) : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  obtain ⟨θ, ⟨hθ, hc_eq⟩, _⟩ := exists_angle_param_eq hd hc
  have hr_pos := div_pos (sin_nat_pos_of_mem_Ioo hd le_rfl hθ) (sin_succ_pos_of_mem_Ioo hθ)
  refine ⟨θ, hθ, hc_eq, by simpa [hc_eq] using kuruklisPoly_isRoot_polar hθ, ?_⟩
  rw [norm_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact div_lt_sin_div_sin_succ hd hθ

end TrigMonotonicity

end Papers.arxiv_2206_09916

end
