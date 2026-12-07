module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1005_2442.Defs

/-!
# Algebraic, Matrix, and Diophantine Foundations for Degenerate Second-Order Systems

Foundational algebraic, Gram-matrix, and rational/irrational phase-gap density theorems supporting
the Section VI characterization of critical arrival probabilities for second-order systems in
Yilin Mo and Bruno Sinopoli, *Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations* (`arXiv:1005.2442v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- **Modified Dirichlet periodicity & phase representation**: `modifiedDirichlet_add_int`,
  `modifiedDirichlet_sub_int`, `modifiedDirichlet_one_sub`, `modifiedDirichlet_lt_one_of_not_int`,
  `exists_nat_coprime_of_rat_Ioo_one`, `two_div_one_sub_modifiedDirichlet_rat`,
  `exists_phase_Ioo_of_norm_eq_one_ne_one`, `phase_Ioo_inj`, `exists_phase_Ioo_of_norm_eq_and_ne`.
- **Detectable `2 × 2` degeneracy & rank-1 Gram congruence**:
  `isNonDegenerateSystem_fin2_iff_of_col_ne_zero`, `isUnstableCritNonDegenerateSystem_fin2_iff_gen`,
  `isUnstableCritNonDegenerateSystem_fin2_iff`,
  `not_isUnstableCritNonDegenerateSystem_fin2_iff`, `isNonDegenerateSystem_fin2_iff`,
  `not_isNonDegenerateSystem_fin2_iff`, `degenerate_fin2_gram_congruence`,
  `degenerate_fin2_structure_of_not_isUnstableCrit`.
- **Deterministic `2 × 2` phase-Gramian & trace/det identities**: `phaseRankOne`, `phaseGramian`,
  `zeroIndexedInfiniteGramian`, `zeroIndexedInfiniteGramian_eq_conj_phaseGramian`,
  `trace_phaseGramian`, `det_phaseGramian_im`, `re_det_phaseGramian`, `posDef_phaseGramian_iff`,
  `re_trace_inv_phaseGramian`.
- **Rational and irrational phase-gap density estimates**: `two_sub_two_re_exp_eq_zero_iff`,
  `two_sub_two_re_exp_bounds_rat`, `card_filter_not_dvd_range`,
  `card_filter_not_dvd_range_add_mul`, `summable_rat_phase_gap_series_iff`,
  `rat_phase_gap_threshold_iff`, `summable_rat_phase_gap_series_of_rpow_iff`,
  `one_sub_inv_sq_lt_one_sub_rpow_rat`, `two_sub_two_re_exp_pos_of_irrational`,
  `irrational_phase_good_set_density`, `summable_irrational_phase_gap_series`.

## Source correspondence

`journal2009kalman.tex` (Section III, lines 178–200; Section VI,
lines 918–1116):
- `\label{theorem:critdeg}`, degeneracy characterization & complex rank-1 congruence
  (lines 180–199, 922–969): `isUnstableCritNonDegenerateSystem_fin2_iff`,
  `not_isNonDegenerateSystem_fin2_iff`, `degenerate_fin2_gram_congruence`.
- `\Xi`, `\eqref{eq:traceanddet42degsys}`, `\eqref{eq:traceeqtraceoverdet}` (lines 971–1035):
  `phaseRankOne`, `phaseGramian`, `trace_phaseGramian`, `re_det_phaseGramian`,
  `posDef_phaseGramian_iff`, `re_trace_inv_phaseGramian`.
- Rational phase gap counting and root-test convergence (lines 996–1011, 1055–1067):
  `two_sub_two_re_exp_bounds_rat`, `summable_rat_phase_gap_series_of_rpow_iff`.
- Irrational phase gap density and convergence (lines 1071–1105):
  `irrational_phase_good_set_density`, `summable_irrational_phase_gap_series`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter Matrix ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Topology

/-! ### 1. Modified Dirichlet Periodicity and Unit-Circle Phase Representation -/

private lemma rat_add_int_den (q : ℚ) (k : ℤ) : (q + (k : ℚ)).den = q.den := by
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hdiv : ((q.num + k * (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) = q + (k : ℚ) := by
    push_cast; rw [add_div, mul_div_cancel_right₀ _ hden0, Rat.num_div_den]
  have hcop : Nat.Coprime (q.num + k * (q.den : ℤ)).natAbs q.den := by
    rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.dvd_one.mp; rw [← q.reduced.gcd_eq_one]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _); rw [← Int.natCast_dvd]
    have hd1 : ((Nat.gcd (q.num + k * (q.den : ℤ)).natAbs q.den : ℕ) : ℤ) ∣
        q.num + k * (q.den : ℤ) := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : ((Nat.gcd (q.num + k * (q.den : ℤ)).natAbs q.den : ℕ) : ℤ) ∣ (q.den : ℤ) :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    simpa only [add_sub_cancel_right] using Int.dvd_sub hd1 (dvd_mul_of_dvd_right hd2 k)
  rw [← hdiv]
  exact Int.ofNat.inj (Rat.den_div_eq_of_coprime (a := q.num + k * (q.den : ℤ))
    (b := (q.den : ℤ)) (Int.natCast_pos.mpr q.den_pos) (by simpa using hcop))

/-- Integer shift invariance of the modified Dirichlet function: `D_M(x + k) = D_M(x)`. -/
theorem modifiedDirichlet_add_int (x : ℝ) (k : ℤ) :
    modifiedDirichlet (x + (k : ℝ)) = modifiedDirichlet x := by
  by_cases hx : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hx
    rw [show (q : ℝ) + (k : ℝ) = ((q + (k : ℚ) : ℚ) : ℝ) by push_cast; rfl,
      modifiedDirichlet_rat, modifiedDirichlet_rat, rat_add_int_den]
  · have hirr1 : Irrational x := fun ⟨q, hq⟩ ↦ hx ⟨q, hq⟩
    have hirr2 : Irrational (x + (k : ℝ)) := fun ⟨q, hq⟩ ↦
      hx ⟨q - k, by push_cast; linarith⟩
    rw [modifiedDirichlet_eq_zero_of_irrational hirr2,
      modifiedDirichlet_eq_zero_of_irrational hirr1]

/-- Integer subtraction invariance of the modified Dirichlet function: `D_M(x - k) = D_M(x)`. -/
theorem modifiedDirichlet_sub_int (x : ℝ) (k : ℤ) :
    modifiedDirichlet (x - (k : ℝ)) = modifiedDirichlet x := by
  simpa [sub_eq_add_neg] using modifiedDirichlet_add_int x (-k)

/-- Reflection-period invariance: `D_M(1 - x) = D_M(x)`. -/
theorem modifiedDirichlet_one_sub (x : ℝ) : modifiedDirichlet (1 - x) = modifiedDirichlet x := by
  rw [sub_eq_add_neg, add_comm, ← Int.cast_one, modifiedDirichlet_add_int, modifiedDirichlet_neg]

/-- For every non-integer `x : ℝ`, `D_M(x) < 1`. -/
theorem modifiedDirichlet_lt_one_of_not_int {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    modifiedDirichlet x < 1 := by
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hrat
    have hden_ne : q.den ≠ 1 := fun h1 ↦ hx q.num (by
      have hq : q = (q.num : ℚ) := by rw [← Rat.num_div_den q, h1]; simp
      exact_mod_cast hq)
    have h2 : (2 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast (by have := q.den_pos; omega : 2 ≤ q.den)
    rw [modifiedDirichlet_rat, div_lt_one (by positivity)]; linarith
  · rw [modifiedDirichlet_eq_zero_of_irrational fun ⟨q, hq⟩ ↦ hrat ⟨q, hq⟩]; norm_num

/-- Any rational multiple `φ / (2 * π)` with `φ ∈ (0, 2π)` has an irreducible representation
`p_num / q` with `0 < p_num < q`, `2 ≤ q`, and `D_M(φ / (2 * π)) = 1 / q`. -/
theorem exists_nat_coprime_of_rat_Ioo_one {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (hrat : ∃ q₀ : ℚ, (q₀ : ℝ) = φ / (2 * Real.pi)) :
    ∃ p_num q : ℕ, 0 < p_num ∧ p_num < q ∧ 2 ≤ q ∧ Nat.Coprime p_num q ∧
      φ / (2 * Real.pi) = (p_num : ℝ) / (q : ℝ) ∧
      modifiedDirichlet (φ / (2 * Real.pi)) = (1 : ℝ) / (q : ℝ) := by
  obtain ⟨q₀, hq₀⟩ := hrat
  have hpi : 0 < 2 * Real.pi := by positivity
  have hq0_pos : (0 : ℚ) < q₀ := by exact_mod_cast hq₀ ▸ div_pos hφ.1 hpi
  have hq0_lt1 : q₀ < 1 := by exact_mod_cast hq₀ ▸ (div_lt_one hpi).mpr hφ.2
  have hnum_pos : 0 < q₀.num := Rat.num_pos.mpr hq0_pos
  have hnum_lt_den : q₀.num < (q₀.den : ℤ) := by
    have hdiv : (q₀.num : ℚ) / (q₀.den : ℚ) < 1 := by rwa [Rat.num_div_den]
    exact_mod_cast (div_lt_one (by exact_mod_cast q₀.den_pos : (0 : ℚ) < q₀.den)).mp hdiv
  refine ⟨q₀.num.toNat, q₀.den, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have hna : q₀.num.natAbs = q₀.num.toNat := by omega
    rw [← hna]; exact q₀.reduced
  · rw [← hq₀]
    have hcast : (q₀.num.toNat : ℤ) = q₀.num := Int.toNat_of_nonneg hnum_pos.le
    calc (q₀ : ℝ) = (((q₀.num : ℚ) / (q₀.den : ℚ) : ℚ) : ℝ) := by rw [Rat.num_div_den]
      _ = (q₀.num.toNat : ℝ) / (q₀.den : ℝ) := by rw [← hcast]; push_cast; rfl
  · rw [← hq₀, modifiedDirichlet_rat]

/-- Algebraic simplification `2 / (1 - D_M(p_num / q)) = 2 * q / (q - 1)` for `2 ≤ q` and
coprime `p_num, q`. -/
theorem two_div_one_sub_modifiedDirichlet_rat {p_num q : ℕ} (hq : 2 ≤ q)
    (hcop : Nat.Coprime p_num q) :
    (2 : ℝ) / (1 - modifiedDirichlet ((p_num : ℝ) / (q : ℝ))) = (2 * (q : ℝ)) / ((q : ℝ) - 1) := by
  have hdm := modifiedDirichlet_int_div (r := (p_num : ℤ)) (by omega : 0 < q) (by simpa using hcop)
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [show modifiedDirichlet ((p_num : ℝ) / (q : ℝ)) = (1 : ℝ) / (q : ℝ) by simpa using hdm]
  field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 1 ≠ 0 by linarith]

/-- Every unit-modulus `z ≠ 1` in `ℂ` is `exp(I * φ)` for some `φ ∈ (0, 2π)`. -/
theorem exists_phase_Ioo_of_norm_eq_one_ne_one {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ∃ φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * φ) = z := by
  have hexp_arg : Complex.exp (Complex.I * z.arg) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
  have harg_mem : z.arg ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  rcases lt_trichotomy z.arg 0 with hneg | hzero | hpos
  · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith [harg_mem.1], by linarith⟩, ?_⟩
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp_arg,
      show Complex.I * ↑(2 * Real.pi) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  · exact absurd (by rw [← hexp_arg, hzero]; simp) hne
  · exact ⟨z.arg, ⟨hpos, by linarith [harg_mem.2, Real.pi_pos]⟩, hexp_arg⟩

/-- Injectivity of `φ ↦ exp (I * φ)` on `(0, 2π)`. -/
theorem phase_Ioo_inj {φ₁ φ₂ : ℝ} (h₁ : φ₁ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (h₂ : φ₂ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (heq : Complex.exp (Complex.I * φ₁) = Complex.exp (Complex.I * φ₂)) : φ₁ = φ₂ := by
  have hdiff : Complex.exp (Complex.I * ((φ₁ - φ₂ : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff
  have hre : φ₁ - φ₂ = k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk; simpa [mul_assoc] using him
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases Int.lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [h₁.1, h₂.2, Real.pi_pos]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [h₁.2, h₂.1, Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul] at hre; linarith

/-- If `‖a‖ = ‖b‖`, `0 < ‖a‖`, and `a ≠ b`, there exists `φ ∈ (0, 2π)` such that
`a = b * exp (I * φ)`. -/
theorem exists_phase_Ioo_of_norm_eq_and_ne {a b : ℂ} (hnorm : ‖a‖ = ‖b‖) (ha0 : 0 < ‖a‖)
    (hne : a ≠ b) : ∃ φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), a = b * Complex.exp (Complex.I * φ) := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ ha0.ne')
  have hz : ‖a / b‖ = 1 := by rw [norm_div, hnorm, div_self (hnorm ▸ ha0.ne')]
  have hzne : a / b ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hb0).mp h)
  obtain ⟨φ, hφ, hexp⟩ := exists_phase_Ioo_of_norm_eq_one_ne_one hz hzne
  exact ⟨φ, hφ, by rw [hexp, mul_div_cancel₀ _ hb0]⟩

/-! ### 2. Detectable `2 × 2` Degeneracy Characterization and Rank-1 Gram Congruence -/

section FinTwoDegeneracy

private lemma isOneStepObservable_fin2_iff_rank_eq_two {m : Type*} (C : Matrix m (Fin 2) ℂ) :
    IsOneStepObservable C ↔ C.rank = 2 := by
  simpa using isOneStepObservable_iff_rank_eq_card C

private lemma isOneStepObservable_blockObs_univ_iff {m n 𝕜 : Type*} [Fintype n] [CommRing 𝕜]
    (C : Matrix m n 𝕜) : IsOneStepObservable (blockObs C Finset.univ) ↔ IsOneStepObservable C := by
  rw [isOneStepObservable_iff, isOneStepObservable_iff]
  let S := (Finset.univ : Finset n)
  have h1 : ∀ z : n → 𝕜, ∀ r, (blockObs C Finset.univ *ᵥ (fun i : S ↦ z i.1)) r = (C *ᵥ z) r :=
    fun z r ↦ by
      simp only [Matrix.mulVec, dotProduct, blockObs_apply]
      exact Finset.sum_coe_sort Finset.univ (fun j ↦ C r j * z j)
  have h2 : ∀ z : S → 𝕜, ∀ r,
      (C *ᵥ (fun i : n ↦ z ⟨i, Finset.mem_univ i⟩)) r = (blockObs C Finset.univ *ᵥ z) r :=
    fun z r ↦ by
      simp only [Matrix.mulVec, dotProduct, blockObs_apply]
      exact (Finset.sum_coe_sort Finset.univ
        (fun j ↦ C r j * z ⟨j, Finset.mem_univ j⟩)).symm
  exact ⟨fun h x y hxy ↦ funext fun i ↦ congrFun (h (a₁ := fun i : S ↦ x i.1)
      (a₂ := fun i : S ↦ y i.1) (funext fun r ↦ by
        rw [h1 x r, h1 y r]; exact congrFun hxy r)) ⟨i, Finset.mem_univ i⟩,
    fun h x y hxy ↦ funext fun ⟨i, _⟩ ↦ congrFun (h (a₁ := fun i : n ↦ x ⟨i, Finset.mem_univ i⟩)
      (a₂ := fun i : n ↦ y ⟨i, Finset.mem_univ i⟩) (funext fun r ↦ by
        rw [h2 x r, h2 y r]; exact congrFun hxy r)) i⟩

private lemma isOneStepObservable_blockObs_singleton_iff {m n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Field 𝕜] (C : Matrix m n 𝕜) (i : n) :
    IsOneStepObservable (blockObs C {i}) ↔ C *ᵥ Pi.single i 1 ≠ 0 := by
  rw [isOneStepObservable_iff]
  have hmul : ∀ (v : ({i} : Finset n) → 𝕜),
      blockObs C {i} *ᵥ v = v ⟨i, Finset.mem_singleton_self i⟩ • (C *ᵥ Pi.single i 1) := fun v ↦ by
    ext r
    simp only [Matrix.mulVec, dotProduct, blockObs_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨i, Finset.mem_singleton_self i⟩
        (fun j _ hj ↦ absurd (Subtype.ext (Finset.mem_singleton.mp j.2)) hj)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [mul_comm]
  constructor
  · intro h h0
    have heq : blockObs C {i} *ᵥ (fun _ ↦ (1 : 𝕜)) = blockObs C {i} *ᵥ (fun _ ↦ 0) := by
      rw [hmul, hmul, one_smul, zero_smul, h0]
    exact one_ne_zero (congrFun (h heq) ⟨i, Finset.mem_singleton_self i⟩)
  · intro hne x y hxy
    rw [hmul, hmul] at hxy
    have hdiff : (x ⟨i, Finset.mem_singleton_self i⟩ - y ⟨i, Finset.mem_singleton_self i⟩) •
        (C *ᵥ Pi.single i 1) = 0 := by rw [sub_smul, hxy, sub_self]
    have hs := (smul_eq_zero.mp hdiff).resolve_right hne
    ext ⟨j, hj⟩; obtain rfl : j = i := Finset.mem_singleton.mp hj; exact sub_eq_zero.mp hs

private lemma isOneStepObservable_blockObs_of_isOneStepObservable {m n 𝕜 : Type*} [Fintype n]
    [CommRing 𝕜] {C : Matrix m n 𝕜} (hC : IsOneStepObservable C) (ℐ : Finset n) :
    IsOneStepObservable (blockObs C ℐ) :=
  isOneStepObservable_blockObs_of_subset C (Finset.subset_univ ℐ)
    ((isOneStepObservable_blockObs_univ_iff C).mpr hC)

private lemma col_ne_zero_of_isComplexDetectable {m : Type*} [Fintype m] {lam : Fin 2 → ℂ}
    {C : Matrix m (Fin 2) ℂ} (hdet : IsComplexDetectable (diagonal lam) C) {i : Fin 2}
    (hi : 1 ≤ ‖lam i‖) : C *ᵥ Pi.single i 1 ≠ 0 := by
  refine hdet.mulVec_ne_zero_of_eigenvector
    (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h i)) ?_ hi
  ext j; by_cases hj : j = i <;> simp [hj, mulVec_diagonal]

private lemma rank_eq_one_of_rank_lt_two_of_col_ne_zero {m : Type*} {C : Matrix m (Fin 2) ℂ}
    {i : Fin 2} (hcol : C *ᵥ Pi.single i 1 ≠ 0) (hrank : C.rank < 2) : C.rank = 1 := by
  have hnot0 : C.rank ≠ 0 := fun h0r ↦ by
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0r
    exact hcol (DFunLike.congr_fun h0r (Pi.single i 1))
  omega

private lemma fin2_finset_cases (ℐ : Finset (Fin 2)) :
    ℐ = ∅ ∨ ℐ = {0} ∨ ℐ = {1} ∨ ℐ = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ ℐ <;> by_cases h1 : (1 : Fin 2) ∈ ℐ
  · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]

/-- For a `2 × 2` system with nonzero columns, non-degeneracy holds iff `‖lam 0‖ ≠ ‖lam 1‖` or
`C.rank = 2`. -/
theorem isNonDegenerateSystem_fin2_iff_of_col_ne_zero {m : Type*} (lam : Fin 2 → ℂ)
    (C : Matrix m (Fin 2) ℂ) (hcol : ∀ i : Fin 2, C *ᵥ Pi.single i 1 ≠ 0) :
    IsNonDegenerateSystem lam C ↔ ‖lam 0‖ ≠ ‖lam 1‖ ∨ C.rank = 2 := by
  rw [isNonDegenerateSystem_iff]
  constructor
  · intro h
    by_cases hnorm : ‖lam 0‖ = ‖lam 1‖
    · right
      have huniv : IsEquiblock lam Finset.univ := by
        rw [isEquiblock_iff]; intro i _ j _; fin_cases i <;> fin_cases j <;> simp [hnorm]
      exact (isOneStepObservable_fin2_iff_rank_eq_two C).mp
        ((isOneStepObservable_blockObs_univ_iff C).mp (h Finset.univ huniv))
    · exact Or.inl hnorm
  · rintro (hne | hrank) ℐ hℐ
    · rcases fin2_finset_cases ℐ with rfl | rfl | rfl | rfl
      · exact isOneStepObservable_of_isEmpty _
      · exact (isOneStepObservable_blockObs_singleton_iff C 0).mpr (hcol 0)
      · exact (isOneStepObservable_blockObs_singleton_iff C 1).mpr (hcol 1)
      · rw [isEquiblock_iff] at hℐ
        exact absurd (hℐ 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1)) hne
    · exact isOneStepObservable_blockObs_of_isOneStepObservable
        ((isOneStepObservable_fin2_iff_rank_eq_two C).mpr hrank) ℐ

/-- Unstable/critically stable non-degeneracy dichotomy for any detectable `2 × 2` diagonal
system with `‖lam 1‖ ≤ ‖lam 0‖`: holds iff `‖lam 0‖ < 1`, `‖lam 1‖ < ‖lam 0‖`, or
`C.rank = 2`. -/
theorem isUnstableCritNonDegenerateSystem_fin2_iff_gen {m : Type*} [Fintype m]
    {lam : Fin 2 → ℂ} {C : Matrix m (Fin 2) ℂ} (hdet : IsComplexDetectable (diagonal lam) C)
    (hle : ‖lam 1‖ ≤ ‖lam 0‖) :
    IsUnstableCritNonDegenerateSystem lam C ↔ ‖lam 0‖ < 1 ∨ ‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2 := by
  rw [isUnstableCritNonDegenerateSystem_iff]
  constructor
  · intro h
    by_cases h0 : ‖lam 0‖ < 1
    · exact Or.inl h0
    · right
      by_cases hlt : ‖lam 1‖ < ‖lam 0‖
      · exact Or.inl hlt
      · right
        have h0' : 1 ≤ ‖lam 0‖ := not_lt.mp h0
        have heq : ‖lam 0‖ = ‖lam 1‖ := le_antisymm (not_lt.mp hlt) hle
        have huniv : IsEquiblock lam Finset.univ := by
          rw [isEquiblock_iff]; intro i _ j _; fin_cases i <;> fin_cases j <;> simp [heq]
        have huc : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 1 ≤ ‖lam i‖ := fun i _ ↦ by
          fin_cases i <;> dsimp <;> linarith
        exact (isOneStepObservable_fin2_iff_rank_eq_two C).mp
          ((isOneStepObservable_blockObs_univ_iff C).mp (h Finset.univ huniv huc))
  · rintro (h0 | hlt | hrank) ℐ hℐ huc
    · rcases fin2_finset_cases ℐ with rfl | rfl | rfl | rfl
      · exact isOneStepObservable_of_isEmpty _
      · exfalso; linarith [huc 0 (Finset.mem_singleton_self 0)]
      · exfalso; linarith [huc 1 (Finset.mem_singleton_self 1)]
      · exfalso; linarith [huc 0 (Finset.mem_univ 0)]
    · rcases fin2_finset_cases ℐ with rfl | rfl | rfl | rfl
      · exact isOneStepObservable_of_isEmpty _
      · exact (isOneStepObservable_blockObs_singleton_iff C 0).mpr
          (col_ne_zero_of_isComplexDetectable hdet (huc 0 (Finset.mem_singleton_self 0)))
      · exact (isOneStepObservable_blockObs_singleton_iff C 1).mpr
          (col_ne_zero_of_isComplexDetectable hdet (huc 1 (Finset.mem_singleton_self 1)))
      · exfalso; rw [isEquiblock_iff] at hℐ
        linarith [hℐ 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1)]
    · exact isOneStepObservable_blockObs_of_isOneStepObservable
        ((isOneStepObservable_fin2_iff_rank_eq_two C).mpr hrank) ℐ

/-- Unstable/critically stable non-degeneracy dichotomy for detectable `2 × 2` diagonal systems
with `‖lam 1‖ ≤ ‖lam 0‖` and `1 ≤ ‖lam 0‖`. -/
theorem isUnstableCritNonDegenerateSystem_fin2_iff {m : Type*} [Fintype m] {lam : Fin 2 → ℂ}
    {C : Matrix m (Fin 2) ℂ} (hdet : IsComplexDetectable (diagonal lam) C)
    (hle : ‖lam 1‖ ≤ ‖lam 0‖) (h0 : 1 ≤ ‖lam 0‖) :
    IsUnstableCritNonDegenerateSystem lam C ↔ ‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2 := by
  rw [isUnstableCritNonDegenerateSystem_fin2_iff_gen hdet hle]
  exact ⟨fun h ↦ h.resolve_left (not_lt.mpr h0), fun h ↦ Or.inr h⟩

/-- Characterization of `¬ IsUnstableCritNonDegenerateSystem` for detectable `2 × 2` diagonal
systems with `‖lam 1‖ ≤ ‖lam 0‖`. -/
theorem not_isUnstableCritNonDegenerateSystem_fin2_iff {m : Type*} [Fintype m] {lam : Fin 2 → ℂ}
    {C : Matrix m (Fin 2) ℂ} (hdet : IsComplexDetectable (diagonal lam) C)
    (hle : ‖lam 1‖ ≤ ‖lam 0‖) :
    ¬ IsUnstableCritNonDegenerateSystem lam C ↔ 1 ≤ ‖lam 0‖ ∧ ‖lam 0‖ = ‖lam 1‖ ∧ C.rank = 1 := by
  rw [isUnstableCritNonDegenerateSystem_fin2_iff_gen hdet hle]
  push Not
  refine ⟨fun ⟨h0, hge, hne2⟩ ↦ ⟨h0, le_antisymm hge hle, ?_⟩,
    fun ⟨h0, heq, hr⟩ ↦ ⟨h0, heq.le, by omega⟩⟩
  have hle2 : C.rank ≤ 2 := by simpa using rank_le_card_width C
  exact rank_eq_one_of_rank_lt_two_of_col_ne_zero (col_ne_zero_of_isComplexDetectable hdet h0)
    (by omega)

/-- Non-degeneracy dichotomy for detectable `2 × 2` diagonal systems with `1 ≤ ‖lam 1‖ ≤ ‖lam 0‖`:
`IsNonDegenerateSystem lam C ↔ ‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2`. -/
theorem isNonDegenerateSystem_fin2_iff {m : Type*} [Fintype m] {lam : Fin 2 → ℂ}
    {C : Matrix m (Fin 2) ℂ} (hdet : IsComplexDetectable (diagonal lam) C)
    (hle : ‖lam 1‖ ≤ ‖lam 0‖) (h1 : 1 ≤ ‖lam 1‖) :
    IsNonDegenerateSystem lam C ↔ ‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2 := by
  have hcol : ∀ i : Fin 2, C *ᵥ Pi.single i 1 ≠ 0 := fun i ↦
    col_ne_zero_of_isComplexDetectable hdet (by fin_cases i <;> dsimp <;> linarith)
  rw [isNonDegenerateSystem_fin2_iff_of_col_ne_zero lam C hcol]
  exact or_congr_left ⟨fun hne ↦ lt_of_le_of_ne hle hne.symm, fun hlt ↦ hlt.ne'⟩

/-- Negated non-degeneracy dichotomy for detectable `2 × 2` diagonal systems with
`1 ≤ ‖lam 1‖ ≤ ‖lam 0‖`. -/
theorem not_isNonDegenerateSystem_fin2_iff {m : Type*} [Fintype m] {lam : Fin 2 → ℂ}
    {C : Matrix m (Fin 2) ℂ} (hdet : IsComplexDetectable (diagonal lam) C)
    (hle : ‖lam 1‖ ≤ ‖lam 0‖) (h1 : 1 ≤ ‖lam 1‖) :
    ¬ IsNonDegenerateSystem lam C ↔ ‖lam 0‖ = ‖lam 1‖ ∧ C.rank = 1 := by
  rw [isNonDegenerateSystem_fin2_iff hdet hle h1]
  push Not
  refine ⟨fun ⟨hge, hne2⟩ ↦ ⟨le_antisymm hge hle, ?_⟩, fun ⟨heq, hr⟩ ↦ ⟨heq.le, by omega⟩⟩
  have hle2 : C.rank ≤ 2 := by simpa using rank_le_card_width C
  exact rank_eq_one_of_rank_lt_two_of_col_ne_zero
    (col_ne_zero_of_isComplexDetectable hdet (h1.trans hle)) (by omega)

/-- Rank-1 Gram congruence and distinct-eigenvalue theorem for degenerate detectable `2 × 2`
systems with `1 ≤ ‖lam 0‖ = ‖lam 1‖` and `C.rank < 2`. -/
theorem degenerate_fin2_gram_congruence {m : Type*} [Fintype m] {lam : Fin 2 → ℂ}
    {C : Matrix m (Fin 2) ℂ} (hdet : IsComplexDetectable (diagonal lam) C)
    (h0 : 1 ≤ ‖lam 0‖) (heq : ‖lam 0‖ = ‖lam 1‖) (hrank : C.rank < 2) :
    lam 0 ≠ lam 1 ∧ C.rank = 1 ∧
      ∃ D : Matrix (Fin 2) (Fin 2) ℂ,
        IsUnit D ∧ D * diagonal lam = diagonal lam * D ∧
          Cᴴ * C = Dᴴ * (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)) * D := by
  have hnot_obs : ¬ IsOneStepObservable C := by
    rw [isOneStepObservable_fin2_iff_rank_eq_two]; omega
  rw [isOneStepObservable_iff] at hnot_obs
  obtain ⟨x, y, hxy, hne_xy⟩ := Function.not_injective_iff.mp hnot_obs
  let v : Fin 2 → ℂ := x - y
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne_xy
  have hCv : C *ᵥ v = 0 := by rw [mulVec_sub, hxy, sub_self]
  have hlam_ne : lam 0 ≠ lam 1 := fun hlam_eq ↦ hdet.mulVec_ne_zero_of_eigenvector hv_ne (by
    ext i; fin_cases i <;> simp [mulVec_diagonal, hlam_eq]) h0 hCv
  have hcol0 : C *ᵥ Pi.single 0 1 ≠ 0 := col_ne_zero_of_isComplexDetectable hdet h0
  have hcol1 : C *ᵥ Pi.single 1 1 ≠ 0 := col_ne_zero_of_isComplexDetectable hdet (heq ▸ h0)
  have hrank1 : C.rank = 1 := rank_eq_one_of_rank_lt_two_of_col_ne_zero hcol0 hrank
  let c₀ : m → ℂ := C *ᵥ Pi.single 0 1
  let c₁ : m → ℂ := C *ᵥ Pi.single 1 1
  have hcomb : ∀ r : m, v 0 * c₀ r + v 1 * c₁ r = 0 := fun r ↦ by
    simpa [c₀, c₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, mul_comm] using
      congrFun hCv r
  have hv1 : v 1 ≠ 0 := fun hv1_0 ↦ hcol0 (by
    have hv0 : v 0 ≠ 0 := fun hv0_0 ↦ hv_ne (by ext i; fin_cases i <;> assumption)
    ext r; have hr := hcomb r; rw [hv1_0, zero_mul, add_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left hv0)
  let κ : ℂ := -(v 0 / v 1)
  have hc₁_eq : ∀ r : m, c₁ r = κ * c₀ r := fun r ↦ by
    have hr := hcomb r; dsimp [κ]; field_simp [hv1]; linear_combination hr
  have hκ_ne : κ ≠ 0 := fun hκ0 ↦ hcol1 (by ext r; simp [c₁, hc₁_eq r, hκ0])
  let s : ℝ := ∑ r : m, ‖c₀ r‖ ^ 2
  have hs_pos : 0 < s := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hcol0
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hr₀))
      (Finset.single_le_sum (f := fun r ↦ ‖c₀ r‖ ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ r₀))
  let a : ℝ := Real.sqrt s
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hs_pos
  have ha_sq : ((a : ℂ) ^ 2) = ∑ r : m, starRingEnd ℂ (c₀ r) * c₀ r := by
    calc ((a : ℂ) ^ 2) = ((s : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hs_pos.le
      _ = ∑ r : m, ((‖c₀ r‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
      _ = ∑ r : m, starRingEnd ℂ (c₀ r) * c₀ r :=
        Finset.sum_congr rfl fun r _ ↦ by rw [Complex.ofReal_pow, ← Complex.conj_mul']
  let d : Fin 2 → ℂ := ![(a : ℂ), κ * (a : ℂ)]
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp [D, d, isUnit_iff_ne_zero, ha_pos.ne', hκ_ne]
  have hD_comm : D * diagonal lam = diagonal lam * D := by
    ext i j; by_cases hij : i = j <;> simp [D, hij, mul_comm]
  have hC_eq : Cᴴ * C = Dᴴ * (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)) * D := by
    ext i j
    have hc0_col : ∀ r : m, C r 0 = c₀ r := fun r ↦ by simp [c₀]
    have hc1_col : ∀ r : m, C r 1 = c₁ r := fun r ↦ by simp [c₁]
    have hLHS : (Cᴴ * C) i j = ∑ r : m, starRingEnd ℂ (C r i) * C r j := by
      simp [Matrix.mul_apply]
    have hRHS : (Dᴴ * (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)) * D) i j =
        starRingEnd ℂ (d i) * d j := by
      fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hLHS, hRHS]
    fin_cases i <;> fin_cases j <;> dsimp [d]
    · simp only [Complex.conj_ofReal, ← pow_two, ha_sq]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hc0_col]
    · simp only [Complex.conj_ofReal]
      rw [← mul_assoc, mul_comm (a : ℂ) κ, mul_assoc, ← pow_two, ha_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hc0_col, hc1_col, hc₁_eq r]; ring
    · simp only [map_mul, Complex.conj_ofReal]
      rw [mul_assoc, ← pow_two, ha_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hc1_col, hc0_col, hc₁_eq r, map_mul]; ring
    · simp only [map_mul, Complex.conj_ofReal]
      rw [show starRingEnd ℂ κ * (a : ℂ) * (κ * (a : ℂ)) =
        (starRingEnd ℂ κ * κ) * ((a : ℂ) ^ 2) by ring, ha_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hc1_col, hc₁_eq r, map_mul]; ring
  exact ⟨hlam_ne, hrank1, D, hD_unit, hD_comm, hC_eq⟩

/-- Combined degeneracy structure theorem directly from `¬ IsUnstableCritNonDegenerateSystem`. -/
theorem degenerate_fin2_structure_of_not_isUnstableCrit {m : Type*} [Fintype m]
    {lam : Fin 2 → ℂ} {C : Matrix m (Fin 2) ℂ} (hdet : IsComplexDetectable (diagonal lam) C)
    (hle : ‖lam 1‖ ≤ ‖lam 0‖) (hdeg : ¬ IsUnstableCritNonDegenerateSystem lam C) :
    1 ≤ ‖lam 0‖ ∧ ‖lam 0‖ = ‖lam 1‖ ∧ lam 0 ≠ lam 1 ∧ C.rank = 1 ∧
      ∃ D : Matrix (Fin 2) (Fin 2) ℂ,
        IsUnit D ∧ D * diagonal lam = diagonal lam * D ∧
          Cᴴ * C = Dᴴ * (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)) * D := by
  obtain ⟨h0, heq, hrank1⟩ := (not_isUnstableCritNonDegenerateSystem_fin2_iff hdet hle).mp hdeg
  obtain ⟨hlam_ne, _, D, hD_unit, hD_comm, hC_eq⟩ :=
    degenerate_fin2_gram_congruence hdet h0 heq (by omega)
  exact ⟨h0, heq, hlam_ne, hrank1, D, hD_unit, hD_comm, hC_eq⟩

end FinTwoDegeneracy

/-! ### 3. Deterministic `2 × 2` Phase-Gramian and Trace/Determinant Identities -/

section PhaseGramian

/-- Elementary `2 × 2` rank-one phase matrix `[[1, z⁻¹ ^ (i + 1)], [z ^ (i + 1), 1]]`. -/
noncomputable def phaseRankOne (z : ℂ) (i : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b : Fin 2 ↦
    if a = 0 then (if b = 0 then 1 else z⁻¹ ^ (i + 1)) else (if b = 0 then z ^ (i + 1) else 1)

lemma phaseRankOne_def (z : ℂ) (i : ℕ) :
    phaseRankOne z i = Matrix.of fun a b : Fin 2 ↦
      if a = 0 then (if b = 0 then 1 else z⁻¹ ^ (i + 1))
      else (if b = 0 then z ^ (i + 1) else 1) := rfl

@[simp, grind =] lemma phaseRankOne_zero_zero (z : ℂ) (i : ℕ) : phaseRankOne z i 0 0 = 1 := rfl
@[simp, grind =] lemma phaseRankOne_zero_one (z : ℂ) (i : ℕ) :
    phaseRankOne z i 0 1 = z⁻¹ ^ (i + 1) := rfl
@[simp, grind =] lemma phaseRankOne_one_zero (z : ℂ) (i : ℕ) :
    phaseRankOne z i 1 0 = z ^ (i + 1) := rfl
@[simp, grind =] lemma phaseRankOne_one_one (z : ℂ) (i : ℕ) : phaseRankOne z i 1 1 = 1 := rfl

private lemma star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right (by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp)

private lemma star_inv_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z⁻¹ = z := by
  rw [← star_eq_inv_of_norm_eq_one hz, star_star]

/-- When `‖z‖ = 1`, `phaseRankOne z i` is Hermitian. -/
theorem isHermitian_phaseRankOne {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) :
    (phaseRankOne z i).IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [star_pow, star_eq_inv_of_norm_eq_one hz]

/-- When `‖z‖ = 1`, `phaseRankOne z i` is positive semidefinite. -/
theorem posSemidef_phaseRankOne {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) :
    (phaseRankOne z i).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_phaseRankOne hz i) fun x ↦ ?_
  let w : ℂ := x 0 + z⁻¹ ^ (i + 1) * x 1
  have hzz : z ^ (i + 1) * z⁻¹ ^ (i + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mp (by simp [hz])), one_pow]
  have hquad : star x ⬝ᵥ (phaseRankOne z i *ᵥ x) = star w * w := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, phaseRankOne_zero_zero,
      phaseRankOne_zero_one, phaseRankOne_one_zero, phaseRankOne_one_one, one_mul, w, star_add,
      star_mul, star_pow, star_inv_eq_of_norm_eq_one hz]
    calc star (x 0) * (x 0 + z⁻¹ ^ (i + 1) * x 1) + star (x 1) * (z ^ (i + 1) * x 0 + x 1)
        = star (x 0) * x 0 + star (x 0) * (z⁻¹ ^ (i + 1) * x 1) +
            star (x 1) * z ^ (i + 1) * x 0 +
            star (x 1) * (z ^ (i + 1) * z⁻¹ ^ (i + 1)) * x 1 := by rw [hzz, mul_one]; ring
      _ = (star (x 0) + star (x 1) * z ^ (i + 1)) * (x 0 + z⁻¹ ^ (i + 1) * x 1) := by ring
  rw [hquad, RCLike.nonneg_iff]
  simp only [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
    Complex.ofReal_re, RCLike.im_to_complex]
  exact ⟨by positivity, Complex.ofReal_im _⟩

/-- Normalized `2 × 2` phase-Gramian matrix `\Xi`. -/
noncomputable def phaseGramian (r : ℝ) (z : ℂ) (γ : ℕ → Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑' i : ℕ, if γ i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) • phaseRankOne z i else 0

lemma phaseGramian_def (r : ℝ) (z : ℂ) (γ : ℕ → Bool) :
    phaseGramian r z γ =
      ∑' i : ℕ, if γ i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) • phaseRankOne z i else 0 := rfl

/-- Zero-indexed infinite-horizon intermittent observability Gramian
`∑' i, γ_i (A⁻¹ ^ (i + 1))ᴴ * (Cᴴ * C) * (A⁻¹ ^ (i + 1))`. -/
noncomputable def zeroIndexedInfiniteGramian {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) (γ : ℕ → Bool) : Matrix n n 𝕜 :=
  ∑' i : ℕ, if γ i then (A⁻¹ ^ (i + 1))ᴴ * (Cᴴ * C) * (A⁻¹ ^ (i + 1)) else 0

lemma zeroIndexedInfiniteGramian_def {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) :
    zeroIndexedInfiniteGramian A C γ =
      ∑' i : ℕ, if γ i then (A⁻¹ ^ (i + 1))ᴴ * (Cᴴ * C) * (A⁻¹ ^ (i + 1)) else 0 := rfl

private lemma summable_inv_pow_two_mul {r : ℝ} (hr : 1 < r) :
    Summable (fun i : ℕ ↦ (r ^ (2 * (i + 1)))⁻¹) := by
  have hgeom : Summable (fun i : ℕ ↦ (r ^ 2)⁻¹ * ((r ^ 2)⁻¹) ^ i) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by nlinarith))).mul_left _
  exact hgeom.congr fun i ↦ by rw [← pow_succ', inv_pow, ← pow_mul]

private lemma summable_gamma_inv_pow {r : ℝ} (hr : 1 < r) (γ : ℕ → Bool) :
    Summable (fun i : ℕ ↦ if γ i then (r ^ (2 * (i + 1)))⁻¹ else 0) :=
  Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
    (fun i ↦ by split_ifs; exacts [le_rfl, by positivity]) (summable_inv_pow_two_mul hr)

private lemma summable_gamma_inv_pow_complex {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1)
    (γ : ℕ → Bool) :
    Summable (fun i : ℕ ↦ if γ i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) * z ^ (i + 1) else 0) :=
  Summable.of_norm_bounded (summable_gamma_inv_pow hr γ) fun i ↦ by
    split_ifs <;> simp [hz, abs_of_pos (by linarith : 0 < r)]

/-- Entrywise summability of the `phaseGramian` series for `1 < r` and `‖z‖ = 1`. -/
theorem summable_phaseGramian_term {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1)
    (γ : ℕ → Bool) :
    Summable (fun i : ℕ ↦
      if γ i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) • phaseRankOne z i else 0) := by
  change Summable (fun i : ℕ ↦ (fun a b ↦
    (if γ i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) • phaseRankOne z i else 0) a b) :
    ℕ → Fin 2 → Fin 2 → ℂ)
  rw [Pi.summable]; intro a; rw [Pi.summable]; intro b
  refine Summable.of_norm_bounded (summable_gamma_inv_pow hr γ) fun i ↦ ?_
  by_cases hγ : γ i
  · have hnorm_entry : ‖phaseRankOne z i a b‖ = 1 := by
      fin_cases a <;> fin_cases b <;> simp [hz]
    simp [hγ, hnorm_entry, abs_of_pos (by linarith : 0 < r)]
  · simp [hγ]

private lemma matrix_tsum_apply {m n α : Type*} [TopologicalSpace α] [AddCommMonoid α]
    [T2Space α] {f : ℕ → Matrix m n α} (hf : Summable f) (a : m) (b : n) :
    (∑' i : ℕ, f i) a b = ∑' i : ℕ, f i a b :=
  (hf.hasSum.map (⟨⟨fun M : Matrix m n α ↦ M a b, rfl⟩, fun _ _ ↦ rfl⟩ :
    Matrix m n α →+ α) ((continuous_apply b).comp (continuous_apply a))).tsum_eq.symm

/-- Scalar diagonal and off-diagonal entry characterization of `phaseGramian`:
`phaseGramian r z γ 0 0 = phaseGramian r z γ 1 1 = (S₀ : ℂ)` and
`phaseGramian r z γ 0 1 = star (phaseGramian r z γ 1 0)`. -/
theorem phaseGramian_entries {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1) (γ : ℕ → Bool) :
    let S₀ : ℝ := ∑' i : ℕ, if γ i then (r ^ (2 * (i + 1)))⁻¹ else 0
    let S₁ : ℂ := ∑' i : ℕ, if γ i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) * z ^ (i + 1) else 0
    phaseGramian r z γ 0 0 = (S₀ : ℂ) ∧
    phaseGramian r z γ 1 1 = (S₀ : ℂ) ∧
    phaseGramian r z γ 1 0 = S₁ ∧
    phaseGramian r z γ 0 1 = star S₁ := by
  intro S₀ S₁
  have hs := summable_phaseGramian_term hr hz γ
  have hS0_ofReal : (S₀ : ℂ) =
      ∑' i : ℕ, (if γ i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) else 0) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun i ↦ by split_ifs <;> simp
  have hS1_star : star S₁ =
      ∑' i : ℕ, (if γ i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) * z⁻¹ ^ (i + 1) else 0) := by
    rw [tsum_star]; refine tsum_congr fun i ↦ ?_
    split_ifs <;> simp [star_pow, star_eq_inv_of_norm_eq_one hz, RCLike.star_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [phaseGramian_def, matrix_tsum_apply hs, hS0_ofReal]
    exact tsum_congr fun i ↦ by split_ifs <;> simp
  · rw [phaseGramian_def, matrix_tsum_apply hs, hS0_ofReal]
    exact tsum_congr fun i ↦ by split_ifs <;> simp
  · rw [phaseGramian_def, matrix_tsum_apply hs]
    exact tsum_congr fun i ↦ by split_ifs <;> simp [smul_eq_mul]
  · rw [phaseGramian_def, matrix_tsum_apply hs, hS1_star]
    exact tsum_congr fun i ↦ by split_ifs <;> simp [smul_eq_mul]

/-- `phaseGramian r z γ` is Hermitian for `1 < r` and `‖z‖ = 1`. -/
theorem isHermitian_phaseGramian {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1) (γ : ℕ → Bool) :
    (phaseGramian r z γ).IsHermitian := by
  obtain ⟨h00, h11, h10, h01⟩ := phaseGramian_entries hr hz γ
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [h00, h11, h10, h01, RCLike.star_def, Complex.conj_ofReal]

private lemma re_quad_fin_two_hermitian {M : Matrix (Fin 2) (Fin 2) ℂ} {a : ℝ} {b : ℂ}
    (h00 : M 0 0 = (a : ℂ)) (h11 : M 1 1 = (a : ℂ)) (h10 : M 1 0 = b) (h01 : M 0 1 = star b)
    (x : Fin 2 → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) =
      ((a * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + 2 * Complex.re (star (x 0) * star b * x 1) : ℝ) : ℂ) ∧
    (a - ‖b‖) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤
      a * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + 2 * Complex.re (star (x 0) * star b * x 1) := by
  have hconj : star (star (x 0) * star b * x 1) = star (x 1) * b * x 0 := by
    simp only [star_mul, star_star]; ring
  have hsum_c : star (x 0) * star b * x 1 + star (x 1) * b * x 0 =
      ((2 * Complex.re (star (x 0) * star b * x 1) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.add_re, ← hconj, RCLike.star_def, Complex.conj_re, Complex.ofReal_re]; ring
    · rw [Complex.add_im, ← hconj, RCLike.star_def, Complex.conj_im, Complex.ofReal_im]; ring
  have h0_sq : star (x 0) * ((a : ℂ) * x 0) = (a : ℂ) * ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_assoc, mul_comm (star (x 0)) (a : ℂ), mul_assoc, RCLike.star_def,
      Complex.conj_mul', Complex.ofReal_pow]
  have h1_sq : star (x 1) * ((a : ℂ) * x 1) = (a : ℂ) * ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_assoc, mul_comm (star (x 1)) (a : ℂ), mul_assoc, RCLike.star_def,
      Complex.conj_mul', Complex.ofReal_pow]
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      ((a * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + 2 * Complex.re (star (x 0) * star b * x 1) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h11, h10, h01]
    calc star (x 0) * ((a : ℂ) * x 0 + star b * x 1) + star (x 1) * (b * x 0 + (a : ℂ) * x 1)
        = (star (x 0) * ((a : ℂ) * x 0) + star (x 1) * ((a : ℂ) * x 1)) +
            (star (x 0) * star b * x 1 + star (x 1) * b * x 0) := by ring
      _ = _ := by rw [h0_sq, h1_sq, hsum_c]; push_cast; ring
  have hcs : |2 * Complex.re (star (x 0) * star b * x 1)| ≤ ‖b‖ * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
    have h1 : |Complex.re (star (x 0) * star b * x 1)| ≤ ‖x 0‖ * ‖b‖ * ‖x 1‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by simp)
    have h4 : 2 * (‖x 0‖ * ‖x 1‖) ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      simpa [mul_assoc] using two_mul_le_add_sq ‖x 0‖ ‖x 1‖
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |Complex.re (star (x 0) * star b * x 1)|
        ≤ ‖b‖ * (2 * (‖x 0‖ * ‖x 1‖)) := by linarith
      _ ≤ ‖b‖ * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := mul_le_mul_of_nonneg_left h4 (norm_nonneg b)
  exact ⟨hquad, by linarith [(abs_le.mp hcs).1]⟩

/-- `phaseGramian r z γ` is positive semidefinite for `1 < r` and `‖z‖ = 1`. -/
theorem posSemidef_phaseGramian {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1) (γ : ℕ → Bool) :
    (phaseGramian r z γ).PosSemidef := by
  obtain ⟨h00, h11, h10, h01⟩ := phaseGramian_entries hr hz γ
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_phaseGramian hr hz γ) fun x ↦ ?_
  let S₀ : ℝ := ∑' i : ℕ, if γ i then (r ^ (2 * (i + 1)))⁻¹ else 0
  let S₁ : ℂ := ∑' i : ℕ, if γ i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) * z ^ (i + 1) else 0
  have hS1_le : ‖S₁‖ ≤ S₀ := by
    refine (norm_tsum_le_tsum_norm
      (summable_gamma_inv_pow_complex hr hz γ).norm).trans (le_of_eq ?_)
    exact tsum_congr fun i ↦ by split_ifs <;> simp [hz, abs_of_pos (by linarith : 0 < r)]
  obtain ⟨hquad, hbd⟩ := re_quad_fin_two_hermitian h00 h11 h10 h01 x
  rw [hquad, RCLike.nonneg_iff]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, RCLike.im_to_complex]
  exact ⟨le_trans (mul_nonneg (sub_nonneg.mpr hS1_le) (by positivity)) hbd, Complex.ofReal_im _⟩

/-- Exact congruence identity connecting `zeroIndexedInfiniteGramian (diagonal lam) C γ` to
`Dᴴ * phaseGramian ‖lam 0‖ z γ * D` when `lam 1 = lam 0 * z` (`‖z‖ = 1`), `1 < ‖lam 0‖`, and
`Cᴴ * C = Dᴴ * ones2 * D` for a matrix `D` commuting with `diagonal lam`. -/
theorem zeroIndexedInfiniteGramian_eq_conj_phaseGramian {m : Type*} [Fintype m]
    {lam : Fin 2 → ℂ} {C : Matrix m (Fin 2) ℂ} (hr : 1 < ‖lam 0‖) {z : ℂ} (hz : ‖z‖ = 1)
    (hlam1 : lam 1 = lam 0 * z) {D : Matrix (Fin 2) (Fin 2) ℂ}
    (hD_comm : D * diagonal lam = diagonal lam * D)
    (hC_eq : Cᴴ * C = Dᴴ * (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)) * D) (γ : ℕ → Bool) :
    zeroIndexedInfiniteGramian (diagonal lam) C γ = Dᴴ * phaseGramian ‖lam 0‖ z γ * D := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal lam
  let ones2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)
  have hlam0_ne : lam 0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hlam1_ne : lam 1 ≠ 0 := by
    rw [hlam1]; exact mul_ne_zero hlam0_ne (norm_ne_zero_iff.mp (by simp [hz]))
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp [A, isUnit_iff_ne_zero, hlam0_ne, hlam1_ne]
  have hA_inv : A⁻¹ * A = 1 := nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
  have hA_mul_inv : A * A⁻¹ = 1 := mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
  have hD_comm_inv : D * A⁻¹ = A⁻¹ * D := by
    calc D * A⁻¹ = (A⁻¹ * A) * D * A⁻¹ := by rw [hA_inv, Matrix.one_mul]
      _ = A⁻¹ * (A * D) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (D * A) * A⁻¹ := by rw [← show D * A = A * D from hD_comm]
      _ = A⁻¹ * D := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hA_mul_inv, Matrix.mul_one]
  have hD_comm_inv_pow : ∀ k : ℕ, D * A⁻¹ ^ k = A⁻¹ ^ k * D := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mul_assoc, hD_comm_inv, Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc, ← pow_succ']
  have hA_inv_eq : A⁻¹ = diagonal (fun i ↦ (lam i)⁻¹) := Matrix.inv_eq_right_inv (by
    ext i j; by_cases hij : i = j
    · subst hij; have hne : lam i ≠ 0 := by fin_cases i <;> assumption
      rw [Matrix.mul_diagonal]; simp [A, hne]
    · simp [A, hij])
  have hterm_eq : ∀ i : ℕ, (A⁻¹ ^ (i + 1))ᴴ * ones2 * (A⁻¹ ^ (i + 1)) =
      (((‖lam 0‖ ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) • phaseRankOne z i := fun i ↦ by
    have hpow : A⁻¹ ^ (i + 1) = diagonal (fun j ↦ (lam j)⁻¹ ^ (i + 1)) := by
      rw [hA_inv_eq, Matrix.diagonal_pow]; rfl
    rw [hpow, Matrix.diagonal_conjTranspose]
    have hnorm0 : (starRingEnd ℂ (lam 0) ^ (i + 1))⁻¹ * (lam 0 ^ (i + 1))⁻¹ =
        ((‖lam 0‖ : ℂ) ^ (2 * (i + 1)))⁻¹ := by
      rw [← inv_pow, ← inv_pow, ← mul_pow, ← mul_inv, Complex.conj_mul', inv_pow, ← pow_mul]
    have hstar_z : starRingEnd ℂ z = z⁻¹ := by
      simpa [RCLike.star_def] using star_eq_inv_of_norm_eq_one hz
    have hzz : z ^ (i + 1) * z⁻¹ ^ (i + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mp (by simp [hz])), one_pow]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, ones2, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_pow]
    fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, inv_pow, Pi.star_apply, star_inv₀,
        star_pow, RCLike.star_def, mul_one, zero_ne_one, add_zero, one_ne_zero, mul_zero,
        phaseRankOne_zero_zero]
      exact hnorm0
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, inv_pow, Pi.star_apply, star_inv₀,
        star_pow, RCLike.star_def, mul_one, zero_ne_one, add_zero, Fin.mk_one, mul_zero,
        zero_add, phaseRankOne_zero_one, hlam1, mul_pow]
      rw [mul_inv, ← mul_assoc, hnorm0]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one, inv_pow, Pi.star_apply,
        star_inv₀, star_pow, RCLike.star_def, zero_add, Fin.zero_eta, mul_zero, add_zero,
        phaseRankOne_one_zero, hlam1, mul_pow, star_mul, hstar_z]
      rw [mul_inv, inv_inv]
      calc (z ^ (i + 1) * (starRingEnd ℂ (lam 0) ^ (i + 1))⁻¹) * (lam 0 ^ (i + 1))⁻¹
          = ((starRingEnd ℂ (lam 0) ^ (i + 1))⁻¹ * (lam 0 ^ (i + 1))⁻¹) * z ^ (i + 1) := by ring
        _ = _ := by rw [hnorm0]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one, inv_pow, Pi.star_apply,
        star_inv₀, star_pow, RCLike.star_def, zero_add, zero_ne_one, mul_zero,
        phaseRankOne_one_one, hlam1, mul_pow, star_mul, hstar_z]
      rw [mul_inv, mul_inv, inv_inv]
      calc (z ^ (i + 1) * (starRingEnd ℂ (lam 0) ^ (i + 1))⁻¹) *
            ((lam 0 ^ (i + 1))⁻¹ * (z ^ (i + 1))⁻¹)
          = ((starRingEnd ℂ (lam 0) ^ (i + 1))⁻¹ * (lam 0 ^ (i + 1))⁻¹) *
              (z ^ (i + 1) * z⁻¹ ^ (i + 1)) := by rw [inv_pow]; ring
        _ = _ := by rw [hnorm0, hzz, mul_one]
  let T : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦
    if γ i then (((‖lam 0‖ ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) • phaseRankOne z i else 0
  have hT_summable : ∀ k l : Fin 2, Summable (fun i : ℕ ↦ T i k l) := fun k l ↦
    Pi.summable.mp (Pi.summable.mp (summable_phaseGramian_term hr hz γ) k) l
  have hterm_conj : ∀ i : ℕ,
      (if γ i then (A⁻¹ ^ (i + 1))ᴴ * (Cᴴ * C) * (A⁻¹ ^ (i + 1)) else 0) = Dᴴ * T i * D := by
    intro i; by_cases hγ : γ i
    · simp only [hγ, ↓reduceIte, T, ← hterm_eq i, hC_eq]
      have hH : (A⁻¹ ^ (i + 1))ᴴ * Dᴴ = Dᴴ * (A⁻¹ ^ (i + 1))ᴴ := by
        simpa [conjTranspose_mul] using congrArg conjTranspose (hD_comm_inv_pow (i + 1))
      calc (A⁻¹ ^ (i + 1))ᴴ * (Dᴴ * ones2 * D) * (A⁻¹ ^ (i + 1))
          = ((A⁻¹ ^ (i + 1))ᴴ * Dᴴ) * ones2 * (D * A⁻¹ ^ (i + 1)) := by simp only [Matrix.mul_assoc]
        _ = Dᴴ * ((A⁻¹ ^ (i + 1))ᴴ * ones2 * (A⁻¹ ^ (i + 1))) * D := by
          rw [hH, hD_comm_inv_pow]; simp only [Matrix.mul_assoc]
    · simp [hγ, T]
  have hmul_entry : ∀ a b : Fin 2, ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (Dᴴ * M * D) a b = ∑ k : Fin 2, ∑ l : Fin 2, Dᴴ a k * M k l * D l b := fun a b M ↦ by
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hDT_summable : Summable (fun i : ℕ ↦ Dᴴ * T i * D) := by
    change Summable (fun i : ℕ ↦ (fun a b ↦ (Dᴴ * T i * D) a b) : ℕ → Fin 2 → Fin 2 → ℂ)
    rw [Pi.summable]; intro a; rw [Pi.summable]; intro b
    simp_rw [hmul_entry a b]
    exact summable_sum fun k _ ↦ summable_sum fun l _ ↦
      ((hT_summable k l).mul_left _).mul_right _
  have hsum_lhs : zeroIndexedInfiniteGramian (diagonal lam) C γ = ∑' i : ℕ, Dᴴ * T i * D := by
    rw [zeroIndexedInfiniteGramian_def]; exact tsum_congr hterm_conj
  ext a b
  rw [hsum_lhs, matrix_tsum_apply hDT_summable]
  simp_rw [hmul_entry a b]
  rw [Summable.tsum_finsetSum fun k _ ↦ summable_sum fun l _ ↦
    ((hT_summable k l).mul_left _).mul_right _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Summable.tsum_finsetSum fun l _ ↦ ((hT_summable k l).mul_left _).mul_right _]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [tsum_mul_right, tsum_mul_left, ← matrix_tsum_apply (summable_phaseGramian_term hr hz γ) k l]
  rfl

/-- Exact trace identity `(phaseGramian r z γ).trace = 2 * ∑' i, γ_i * r ^ (-2(i+1))`. -/
theorem trace_phaseGramian {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1) (γ : ℕ → Bool) :
    (phaseGramian r z γ).trace =
      ((2 * ∑' i : ℕ, if γ i then (r ^ (2 * (i + 1)))⁻¹ else 0 : ℝ) : ℂ) := by
  obtain ⟨h00, h11, _, _⟩ := phaseGramian_entries hr hz γ
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply]
  rw [Fin.sum_univ_two, h00, h11]; push_cast; ring

/-- The determinant of `phaseGramian r z γ` has zero imaginary part. -/
theorem det_phaseGramian_im {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1) (γ : ℕ → Bool) :
    Complex.im (phaseGramian r z γ).det = 0 := by
  obtain ⟨h00, h11, h10, h01⟩ := phaseGramian_entries hr hz γ
  rw [Matrix.det_fin_two, h00, h11, h10, h01, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_im]

private lemma tsum_prod_symm_split {f : ℕ → ℕ → ℝ} (hf : Summable (Function.uncurry f))
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∑' i : ℕ, ∑' j : ℕ, f i j = ∑' i : ℕ, ∑' j : ℕ, if i < j then 2 * f i j else 0 := by
  let g : ℕ × ℕ → ℝ := fun p ↦ if p.1 < p.2 then 2 * f p.1 p.2 else 0
  have hg_sum : Summable g := Summable.of_norm_bounded (hf.abs.mul_left 2) fun ⟨i, j⟩ ↦ by
    dsimp [g]; split_ifs
    · simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_rfl]
    · simp
  have hswap_f : ∑' p : ℕ × ℕ, f p.1 p.2 = ∑' p : ℕ × ℕ, f p.2 p.1 :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p ↦ f p.1 p.2)).symm
  have hswap_g : ∑' p : ℕ × ℕ, g p = ∑' p : ℕ × ℕ, g (Prod.swap p) :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq g).symm
  have h2 : 2 * ∑' p : ℕ × ℕ, f p.1 p.2 = 2 * ∑' p : ℕ × ℕ, g p := calc
    2 * ∑' p : ℕ × ℕ, f p.1 p.2
        = (∑' p : ℕ × ℕ, f p.1 p.2) + (∑' p : ℕ × ℕ, f p.2 p.1) := by rw [two_mul, hswap_f]
      _ = ∑' p : ℕ × ℕ, (f p.1 p.2 + f p.2 p.1) :=
        (hf.tsum_add ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hf)).symm
      _ = ∑' p : ℕ × ℕ, (g p + g (Prod.swap p)) := tsum_congr fun ⟨i, j⟩ ↦ by
        dsimp [g, Prod.swap]; rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, not_lt.mpr hij.le, two_mul, hsymm j i]
        · simp [hdiag i]
        · simp [hji, not_lt.mpr hji.le, two_mul, hsymm i j]
      _ = (∑' p : ℕ × ℕ, g p) + (∑' p : ℕ × ℕ, g (Prod.swap p)) :=
        hg_sum.tsum_add ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_sum)
      _ = 2 * ∑' p : ℕ × ℕ, g p := by rw [← hswap_g, two_mul]
  have heq : ∑' p : ℕ × ℕ, f p.1 p.2 = ∑' p : ℕ × ℕ, g p := by linarith
  change (∑' (b : ℕ) (c : ℕ), Function.uncurry f (b, c)) =
    ∑' (b : ℕ) (c : ℕ), (fun p : ℕ × ℕ ↦ if p.1 < p.2 then 2 * f p.1 p.2 else 0) (b, c)
  rw [← hf.tsum_prod, ← hg_sum.tsum_prod]; exact heq

/-- Exact determinant formula for the `2 × 2` phase Gramian:
`Re(det(phaseGramian r z γ)) = ∑' i, ∑' j,
if i < j ∧ γ i ∧ γ j then r^{-2(i+1)} r^{-2(j+1)} (2 - 2 Re(z^{j-i})) else 0`. -/
theorem re_det_phaseGramian {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1) (γ : ℕ → Bool) :
    Complex.re (phaseGramian r z γ).det =
      ∑' i : ℕ, ∑' j : ℕ,
        if i < j ∧ γ i = true ∧ γ j = true then
          (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ * (2 - 2 * Complex.re (z ^ (j - i)))
        else 0 := by
  obtain ⟨h00, h11, h10, h01⟩ := phaseGramian_entries hr hz γ
  let a : ℕ → ℝ := fun i ↦ if γ i then (r ^ (2 * (i + 1)))⁻¹ else 0
  let S₀ : ℝ := ∑' i : ℕ, a i
  let S₁ : ℂ := ∑' i : ℕ, (a i : ℂ) * z ^ (i + 1)
  have ha_sum : Summable a := summable_gamma_inv_pow hr γ
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ by dsimp [a]; split_ifs <;> positivity
  have ha_norm : Summable (fun i ↦ ‖a i‖) := ha_sum.norm
  have hc_norm : Summable (fun i ↦ ‖(a i : ℂ) * z ^ (i + 1)‖) :=
    ha_sum.congr fun i ↦ by simp [hz, abs_of_nonneg (ha_nonneg i)]
  have hstar_norm : Summable (fun j ↦ ‖(a j : ℂ) * z⁻¹ ^ (j + 1)‖) :=
    ha_sum.congr fun j ↦ by simp [hz, abs_of_nonneg (ha_nonneg j)]
  have hS0_prod_sum : Summable (fun p : ℕ × ℕ ↦ a p.1 * a p.2) :=
    summable_mul_of_summable_norm ha_norm ha_norm
  have hS0_prod : S₀ ^ 2 = ∑' p : ℕ × ℕ, a p.1 * a p.2 := by
    rw [pow_two, tsum_mul_tsum_of_summable_norm ha_norm ha_norm]
  have hS1_star : star S₁ = ∑' j : ℕ, (a j : ℂ) * z⁻¹ ^ (j + 1) := by
    rw [tsum_star]; exact tsum_congr fun j ↦ by
      simp [star_pow, star_eq_inv_of_norm_eq_one hz, RCLike.star_def]
  have hprod_c_sum : Summable (fun p : ℕ × ℕ ↦
      ((a p.1 * a p.2 : ℝ) : ℂ) * (z ^ (p.1 + 1) * z⁻¹ ^ (p.2 + 1))) :=
    (summable_mul_of_summable_norm hc_norm hstar_norm).congr fun p ↦ by push_cast; ring
  have hre_le : ∀ i j, |Complex.re (z ^ (i + 1) * z⁻¹ ^ (j + 1))| ≤ 1 := fun i j ↦
    (Complex.abs_re_le_norm _).trans_eq (by simp [hz])
  have hprod_re_sum : Summable (fun p : ℕ × ℕ ↦
      a p.1 * a p.2 * Complex.re (z ^ (p.1 + 1) * z⁻¹ ^ (p.2 + 1))) :=
    Summable.of_norm_bounded hS0_prod_sum fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (ha_nonneg p.1) (ha_nonneg p.2))]
      exact mul_le_of_le_one_right (mul_nonneg (ha_nonneg p.1) (ha_nonneg p.2)) (hre_le p.1 p.2)
  have hre_S1 : Complex.re (S₁ * star S₁) = ∑' p : ℕ × ℕ,
      a p.1 * a p.2 * Complex.re (z ^ (p.1 + 1) * z⁻¹ ^ (p.2 + 1)) := by
    have hS1_prod : S₁ * star S₁ = ∑' p : ℕ × ℕ,
        ((a p.1 * a p.2 : ℝ) : ℂ) * (z ^ (p.1 + 1) * z⁻¹ ^ (p.2 + 1)) := by
      rw [hS1_star, tsum_mul_tsum_of_summable_norm hc_norm hstar_norm]
      exact tsum_congr fun p ↦ by push_cast; ring
    rw [hS1_prod, Complex.re_tsum hprod_c_sum]
    exact tsum_congr fun p ↦ Complex.re_ofReal_mul _ _
  let f : ℕ → ℕ → ℝ := fun i j ↦ a i * a j * (1 - Complex.re (z ^ (i + 1) * z⁻¹ ^ (j + 1)))
  have hf_sum : Summable (Function.uncurry f) :=
    (hS0_prod_sum.sub hprod_re_sum).congr fun ⟨i, j⟩ ↦ by dsimp [f]; ring
  have hdet_eq : Complex.re (phaseGramian r z γ).det = ∑' i : ℕ, ∑' j : ℕ, f i j := by
    have hS1_eq : phaseGramian r z γ 1 0 = S₁ := by
      rw [h10]; exact tsum_congr fun i ↦ by dsimp [a]; split_ifs <;> simp
    have hS1_star_eq : phaseGramian r z γ 0 1 = star S₁ := by rw [h01, ← h10, hS1_eq]
    have hdet_re : Complex.re (phaseGramian r z γ).det = S₀ ^ 2 - Complex.re (S₁ * star S₁) := by
      rw [Matrix.det_fin_two, h00, h11, hS1_star_eq, hS1_eq, Complex.sub_re,
        ← Complex.ofReal_mul, Complex.ofReal_re, pow_two, mul_comm (star S₁) S₁]
    rw [hdet_re, hS0_prod, hre_S1, ← hS0_prod_sum.tsum_sub hprod_re_sum]
    calc ∑' p : ℕ × ℕ,
          (a p.1 * a p.2 - a p.1 * a p.2 * Complex.re (z ^ (p.1 + 1) * z⁻¹ ^ (p.2 + 1)))
        = ∑' p : ℕ × ℕ, Function.uncurry f p := tsum_congr fun ⟨i, j⟩ ↦ by dsimp [f]; ring
      _ = ∑' i : ℕ, ∑' j : ℕ, f i j := hf_sum.tsum_prod
  have hzz : ∀ k : ℕ, z ^ k * z⁻¹ ^ k = 1 := fun k ↦ by
    rw [← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mp (by simp [hz])), one_pow]
  have hsymm : ∀ i j, f i j = f j i := fun i j ↦ by
    dsimp [f]
    have hstar : star (z ^ (i + 1) * z⁻¹ ^ (j + 1)) = z ^ (j + 1) * z⁻¹ ^ (i + 1) := by
      simp [star_pow, star_eq_inv_of_norm_eq_one hz, mul_comm]
    rw [← hstar, RCLike.star_def, Complex.conj_re, mul_comm (a i) (a j)]
  have hdiag : ∀ i, f i i = 0 := fun i ↦ by
    dsimp [f]; rw [hzz (i + 1), Complex.one_re, sub_self, mul_zero]
  rw [hdet_eq, tsum_prod_symm_split hf_sum hsymm hdiag]
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  by_cases hij : i < j
  · have hz_pow : z ^ (i + 1) * z⁻¹ ^ (j + 1) = z⁻¹ ^ (j - i) := by
      have hsplit : j + 1 = (i + 1) + (j - i) := by omega
      rw [hsplit, pow_add z⁻¹ (i + 1) (j - i), ← mul_assoc, hzz (i + 1), one_mul]
    have hre_z : Complex.re (z⁻¹ ^ (j - i)) = Complex.re (z ^ (j - i)) := by
      have hstar : star (z ^ (j - i)) = z⁻¹ ^ (j - i) := by
        simp [star_pow, star_eq_inv_of_norm_eq_one hz]
      rw [← hstar, RCLike.star_def, Complex.conj_re]
    by_cases hγi : γ i = true <;> by_cases hγj : γ j = true
    · simp only [f, a, hij, hγi, hγj, and_self, ↓reduceIte, hz_pow, hre_z]; ring
    all_goals simp [f, a, hij, hγi, hγj]
  · simp [hij]

/-- `phaseGramian r z γ` is positive definite iff `0 < Re(det(phaseGramian r z γ))`. -/
theorem posDef_phaseGramian_iff {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1) (γ : ℕ → Bool) :
    (phaseGramian r z γ).PosDef ↔ 0 < Complex.re (phaseGramian r z γ).det := by
  obtain ⟨h00, h11, h10, h01⟩ := phaseGramian_entries hr hz γ
  let S₀ : ℝ := ∑' i : ℕ, if γ i then (r ^ (2 * (i + 1)))⁻¹ else 0
  let S₁ : ℂ := ∑' i : ℕ, if γ i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) * z ^ (i + 1) else 0
  have hS0_nonneg : 0 ≤ S₀ := tsum_nonneg fun i ↦ by split_ifs <;> positivity
  have hdet_eq : Complex.re (phaseGramian r z γ).det = S₀ ^ 2 - ‖S₁‖ ^ 2 := by
    have h01' : phaseGramian r z γ 0 1 = star S₁ := h01
    have h10' : phaseGramian r z γ 1 0 = S₁ := h10
    rw [Matrix.det_fin_two, h00, h11, h01', h10', RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re,
      ← pow_two]
  constructor
  · intro hpd; have hpos := hpd.det_pos; rw [RCLike.pos_iff] at hpos; exact hpos.1
  · intro hdet_pos
    rw [hdet_eq] at hdet_pos
    have hnorm_lt : ‖S₁‖ < S₀ := by nlinarith [norm_nonneg S₁]
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_phaseGramian hr hz γ) fun x hx ↦ ?_
    have hsum_pos : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx; fin_cases i
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hi)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hi))
    obtain ⟨hquad, hbd⟩ := re_quad_fin_two_hermitian h00 h11 h10 h01 x
    rw [hquad, RCLike.pos_iff]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, RCLike.im_to_complex]
    exact ⟨lt_of_lt_of_le (mul_pos (sub_pos.mpr hnorm_lt) hsum_pos) hbd, Complex.ofReal_im _⟩

/-- Exact `2 × 2` inverse trace identity for positive definite `phaseGramian r z γ`:
`0 < Re(det(phaseGramian r z γ))` and `Re(trace((phaseGramian r z γ)⁻¹)) =
Re(trace(phaseGramian r z γ)) / Re(det(phaseGramian r z γ))`. -/
theorem re_trace_inv_phaseGramian {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1)
    {γ : ℕ → Bool} (hpos : (phaseGramian r z γ).PosDef) :
    0 < Complex.re (phaseGramian r z γ).det ∧
      Complex.re ((phaseGramian r z γ)⁻¹).trace =
        Complex.re (phaseGramian r z γ).trace / Complex.re (phaseGramian r z γ).det := by
  refine ⟨(posDef_phaseGramian_iff hr hz γ).mp hpos, ?_⟩
  let M := phaseGramian r z γ
  have hdet_real : M.det = (Complex.re M.det : ℂ) :=
    Complex.ext rfl (det_phaseGramian_im hr hz γ)
  have htr_real : M.trace = (Complex.re M.trace : ℂ) := by
    rw [trace_phaseGramian hr hz γ]; simp
  have hadj_tr : M.adjugate.trace = M.trace := by
    rw [Matrix.trace]; simp_rw [Matrix.diag_apply]
    rw [Fin.sum_univ_two, Matrix.adjugate_fin_two]
    simp [Matrix.trace, Fin.sum_univ_two, add_comm]
  have hinv : M⁻¹ = M.det⁻¹ • M.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [show (phaseGramian r z γ)⁻¹ = M⁻¹ from rfl, hinv, Matrix.trace_smul, smul_eq_mul, hadj_tr,
    hdet_real, htr_real, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
    div_eq_inv_mul]
  simp only [Complex.ofReal_re]

end PhaseGramian

/-! ### 4. Rational and Irrational Phase Gap Density Estimates -/

section RationalPhaseGaps

private lemma re_exp_I_mul_pow (φ : ℝ) (d : ℕ) :
    Complex.re ((Complex.exp (Complex.I * φ)) ^ d) = Real.cos ((d : ℝ) * φ) := by
  rw [← Complex.exp_nat_mul, show (d : ℕ) * (Complex.I * φ) =
    (((d : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

private lemma cos_mul_nat_eq_one_iff (k : ℕ) (φ : ℝ) :
    Real.cos ((k : ℝ) * φ) = 1 ↔ ∃ m : ℤ, (k : ℝ) * φ = (m : ℝ) * (2 * Real.pi) := by
  rw [Real.cos_eq_one_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩

/-- Zero-gap characterization for rational phase `φ / (2π) = p_num / q`:
`2 - 2 Re(exp(I * φ) ^ d) = 0 ↔ q ∣ d`. -/
theorem two_sub_two_re_exp_eq_zero_iff {p_num q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p_num q) {φ : ℝ} (hφ : φ / (2 * Real.pi) = (p_num : ℝ) / (q : ℝ))
    (d : ℕ) :
    2 - 2 * Complex.re ((Complex.exp (Complex.I * φ)) ^ d) = 0 ↔ q ∣ d := by
  rw [re_exp_I_mul_pow, sub_eq_zero, eq_comm, mul_eq_left₀ (by norm_num : (2 : ℝ) ≠ 0),
    cos_mul_nat_eq_one_iff]
  have hφ_eq : φ = 2 * Real.pi * ((p_num : ℝ) / (q : ℝ)) :=
    ((div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp hφ).trans (mul_comm _ _)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · rintro ⟨m, hm⟩
    rw [hφ_eq] at hm
    have hreal : (d : ℝ) * (p_num : ℝ) = (m : ℝ) * (q : ℝ) := by
      have hm1 : (d : ℝ) * ((p_num : ℝ) / (q : ℝ)) = (m : ℝ) := by nlinarith [Real.pi_pos]
      calc (d : ℝ) * (p_num : ℝ)
          = (d : ℝ) * ((p_num : ℝ) / (q : ℝ)) * (q : ℝ) := by field_simp [hq0]
        _ = (m : ℝ) * (q : ℝ) := by rw [hm1]
    have hint : (d : ℤ) * (p_num : ℤ) = m * (q : ℤ) := by exact_mod_cast hreal
    have hm_nonneg : 0 ≤ m := nonneg_of_mul_nonneg_left
      (hint ▸ mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg p_num))
      (by exact_mod_cast hq)
    have hdvd_nat : q ∣ d * p_num := ⟨m.toNat, by
      have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
      exact_mod_cast (show (d : ℤ) * p_num = (q : ℤ) * m.toNat by
        rw [hm_eq, mul_comm (q : ℤ) m, hint])⟩
    exact hcop.symm.dvd_of_dvd_mul_right hdvd_nat
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℤ) * (p_num : ℤ), ?_⟩
    rw [hφ_eq]; push_cast; field_simp [hq0]

private lemma cos_two_pi_mul_div_le {q m : ℕ} (hq : 2 ≤ q) (hm1 : 1 ≤ m) (hmq : 2 * m ≤ q) :
    Real.cos (2 * Real.pi * ((m : ℝ) / (q : ℝ))) ≤ Real.cos (2 * Real.pi / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h2_le : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hm_le : (2 : ℝ) * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmq
  refine Real.antitoneOn_cos ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_
  · rw [div_le_iff₀ hq_pos]; nlinarith [Real.pi_pos]
  · rw [← mul_div_assoc, div_le_iff₀ hq_pos]; nlinarith [Real.pi_pos]
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm1)) hq_pos.le

/-- Uniform rational gap bounds: for `2 ≤ q` and `¬ q ∣ d`,
`0 < 2 - 2 cos(2π / q) ≤ 2 - 2 Re(exp(I * φ) ^ d) ≤ 4`. -/
theorem two_sub_two_re_exp_bounds_rat {p_num q : ℕ} (hq : 2 ≤ q)
    (hcop : Nat.Coprime p_num q) {φ : ℝ} (hφ : φ / (2 * Real.pi) = (p_num : ℝ) / (q : ℝ))
    {d : ℕ} (hd : ¬ q ∣ d) :
    0 < 2 - 2 * Real.cos (2 * Real.pi / (q : ℝ)) ∧
    2 - 2 * Real.cos (2 * Real.pi / (q : ℝ)) ≤
      2 - 2 * Complex.re ((Complex.exp (Complex.I * φ)) ^ d) ∧
    2 - 2 * Complex.re ((Complex.exp (Complex.I * φ)) ^ d) ≤ 4 := by
  have h2le : 2 ≤ q := hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hφ_eq : φ = 2 * Real.pi * ((p_num : ℝ) / (q : ℝ)) :=
    ((div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp hφ).trans (mul_comm _ _)
  have hcos_lt : Real.cos (2 * Real.pi / (q : ℝ)) < 1 := by
    have h1 : 2 * Real.pi / (q : ℝ) ≤ Real.pi := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2le
      rw [div_le_iff₀ hq_pos]; nlinarith [Real.pi_pos]
    exact (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, h1⟩
      (by positivity)).trans_eq Real.cos_zero
  let k : ℕ := (d * p_num) / q
  let r_rem : ℕ := (d * p_num) % q
  have hrem_ne : r_rem ≠ 0 := fun h0 ↦
    hd (hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0))
  have hrem_ge : 1 ≤ r_rem := Nat.pos_of_ne_zero hrem_ne
  have hrem_lt : r_rem < q := Nat.mod_lt _ (by omega)
  have hsplit : (d : ℝ) * φ =
      (k : ℝ) * (2 * Real.pi) + 2 * Real.pi * ((r_rem : ℝ) / (q : ℝ)) := by
    have hnat : d * p_num = k * q + r_rem := by dsimp [k, r_rem]; rw [mul_comm k q, Nat.div_add_mod]
    rw [hφ_eq]
    calc (d : ℝ) * (2 * Real.pi * ((p_num : ℝ) / (q : ℝ)))
        = 2 * Real.pi * (((k * q + r_rem : ℕ) : ℝ) / (q : ℝ)) := by
          rw [← hnat]; push_cast; ring
      _ = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi * ((r_rem : ℝ) / (q : ℝ)) := by
        push_cast; field_simp [hq_pos.ne']
  have hcos_per : Real.cos ((d : ℝ) * φ) = Real.cos (2 * Real.pi * ((r_rem : ℝ) / (q : ℝ))) := by
    rw [hsplit, add_comm, Real.cos_add_nat_mul_two_pi]
  have hcos_le : Real.cos (2 * Real.pi * ((r_rem : ℝ) / (q : ℝ))) ≤
      Real.cos (2 * Real.pi / (q : ℝ)) := by
    by_cases hhalf : 2 * r_rem ≤ q
    · exact cos_two_pi_mul_div_le h2le hrem_ge hhalf
    · push Not at hhalf
      have harg : 2 * Real.pi * ((r_rem : ℝ) / (q : ℝ)) =
          2 * Real.pi - 2 * Real.pi * (((q - r_rem : ℕ) : ℝ) / (q : ℝ)) := by
        rw [Nat.cast_sub hrem_lt.le]; field_simp [hq_pos.ne']; ring
      rw [harg, Real.cos_two_pi_sub]
      exact cos_two_pi_mul_div_le h2le (by omega) (by omega)
  rw [re_exp_I_mul_pow, hcos_per]
  exact ⟨by linarith, by linarith,
    by linarith [Real.neg_one_le_cos (2 * Real.pi * ((r_rem : ℝ) / (q : ℝ)))]⟩

/-- Cardinality of `S_{q, d} = {l < d | ¬ q ∣ l}` for `1 ≤ q` and `1 ≤ d`:
`(d - 1) - (d - 1) / q`. -/
theorem card_filter_not_dvd_range {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    ((Finset.range d).filter (fun l ↦ ¬ q ∣ l)).card = (d - 1) - (d - 1) / q := by
  have hdvd_card : ((Finset.range d).filter (fun l ↦ q ∣ l)).card = (d - 1) / q + 1 := by
    have himg : Finset.image (fun k ↦ q * k) (Finset.range ((d - 1) / q + 1)) =
        (Finset.range d).filter (fun l ↦ q ∣ l) := by
      ext l; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hmul_le : q * k ≤ d - 1 := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp (Nat.lt_succ_iff.mp hk)
        exact ⟨by omega, dvd_mul_right q k⟩
      · rintro ⟨hl, k, rfl⟩
        refine ⟨k, Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hq).mpr ?_), rfl⟩
        rw [mul_comm]; omega
    rw [← himg, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)),
      Finset.card_range]
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range d) (fun l ↦ q ∣ l)
  rw [Finset.card_range, hdvd_card] at hsum; omega

/-- Exact affine formula for `|S_{q, m*q + rem}| = m * (q - 1) + (rem - 1)` when `1 ≤ rem < q`. -/
theorem card_filter_not_dvd_range_add_mul {q m rem : ℕ} (hq : 1 ≤ q) (hrem1 : 1 ≤ rem)
    (hremq : rem < q) :
    ((Finset.range (m * q + rem)).filter (fun l ↦ ¬ q ∣ l)).card = m * (q - 1) + (rem - 1) := by
  rw [card_filter_not_dvd_range hq (by omega)]
  have hsub : m * q + rem - 1 = (rem - 1) + m * q := by omega
  have hdiv : ((rem - 1) + m * q) / q = m := by
    rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
  have hmq : m ≤ m * q := Nat.le_mul_of_pos_right m hq
  rw [hsub, hdiv, show rem - 1 + m * q - m = (m * q - m) + (rem - 1) by omega,
    show m * (q - 1) = m * q - m by rw [Nat.mul_sub_left_distrib, mul_one]]

/-- Exact geometric-series summability characterization for the rational gap-density series
`∑' d ∈ S_{q, ∞}, p * (1 - p)^|S_{q, d}| * w^d` with `p ∈ (0, 1]` and `1 < w`. -/
theorem summable_rat_phase_gap_series_iff {q : ℕ} (hq : 2 ≤ q) {w p : ℝ} (hw : 1 < w)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    Summable (fun d : {d : ℕ // ¬ q ∣ d} ↦
      p * (1 - p) ^ ((Finset.range d.1).filter (fun l ↦ ¬ q ∣ l)).card * w ^ d.1) ↔
      (1 - p) ^ (q - 1) * w ^ q < 1 := by
  have hscale : Summable (fun d : {d : ℕ // ¬ q ∣ d} ↦
      p * (1 - p) ^ ((Finset.range d.1).filter (fun l ↦ ¬ q ∣ l)).card * w ^ d.1) ↔
      Summable (fun d : {d : ℕ // ¬ q ∣ d} ↦
        (1 - p) ^ ((Finset.range d.1).filter (fun l ↦ ¬ q ∣ l)).card * w ^ d.1) := by
    rw [show (fun d : {d : ℕ // ¬ q ∣ d} ↦
      p * (1 - p) ^ ((Finset.range d.1).filter (fun l ↦ ¬ q ∣ l)).card * w ^ d.1) =
      fun d ↦ p * ((1 - p) ^ ((Finset.range d.1).filter (fun l ↦ ¬ q ∣ l)).card * w ^ d.1) by
      funext d; ring, summable_mul_left_iff hp.1.ne']
  rw [hscale]
  rcases eq_or_lt_of_le hp.2 with rfl | hp_lt1
  · refine iff_of_true (summable_of_ne_finset_zero (s := {⟨1, fun hdvd ↦
      (Nat.le_of_dvd (by norm_num) hdvd).not_gt hq⟩}) fun d hd ↦ ?_) (by
      simp [zero_pow (by omega : q - 1 ≠ 0)])
    have hd_ne0 : d.1 ≠ 0 := fun h0 ↦ d.2 (h0 ▸ dvd_zero q)
    have hd_ne1 : d.1 ≠ 1 := fun h1 ↦ hd (by simp [Subtype.ext_iff, h1])
    have h1_mem : 1 ∈ (Finset.range d.1).filter (fun l ↦ ¬ q ∣ l) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fun hdvd ↦ (Nat.le_of_dvd (by norm_num) hdvd).not_gt hq⟩
    simp [sub_self, zero_pow (Finset.card_pos.mpr ⟨1, h1_mem⟩).ne']
  · let e : ℕ × Fin (q - 1) ≃ {d : ℕ // ¬ q ∣ d} :=
      { toFun := fun ⟨m, rem⟩ ↦ ⟨m * q + (rem.1 + 1), fun hdvd ↦ by
          have hmod : (m * q + (rem.1 + 1)) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)] at hmod; omega⟩
        invFun := fun d ↦ (d.1 / q, ⟨d.1 % q - 1, by
          have hmod_ne : d.1 % q ≠ 0 := fun h0 ↦ d.2 (Nat.dvd_of_mod_eq_zero h0)
          have hmod_lt : d.1 % q < q := Nat.mod_lt _ (by omega); omega⟩)
        left_inv := fun ⟨m, rem⟩ ↦ by
          ext
          · dsimp only
            rw [mul_comm m q, Nat.mul_add_div (by omega : 0 < q),
              Nat.div_eq_of_lt (by omega : rem.1 + 1 < q), add_zero]
          · dsimp only
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega : rem.1 + 1 < q)]; omega
        right_inv := fun d ↦ by
          have hmod_ne : d.1 % q ≠ 0 := fun h0 ↦ d.2 (Nat.dvd_of_mod_eq_zero h0)
          ext; dsimp only; have := Nat.div_add_mod d.1 q; rw [mul_comm] at this; omega }
    rw [← e.summable_iff]
    change Summable (fun x : ℕ × Fin (q - 1) ↦
      (1 - p) ^ ((Finset.range (e x).1).filter (fun l ↦ ¬ q ∣ l)).card * w ^ (e x).1) ↔ _
    rw [show (fun x : ℕ × Fin (q - 1) ↦
      (1 - p) ^ ((Finset.range (e x).1).filter (fun l ↦ ¬ q ∣ l)).card * w ^ (e x).1) =
      fun x ↦ ((1 - p) ^ x.2.1 * w ^ (x.2.1 + 1)) * ((1 - p) ^ (q - 1) * w ^ q) ^ x.1 by
      funext ⟨m, rem⟩
      have hcard := card_filter_not_dvd_range_add_mul (by omega : 1 ≤ q)
        (by omega : 1 ≤ rem.1 + 1) (by omega : rem.1 + 1 < q) (m := m)
      change (1 - p) ^ ((Finset.range (m * q + (rem.1 + 1))).filter (fun l ↦ ¬ q ∣ l)).card *
        w ^ (m * q + (rem.1 + 1)) = _
      rw [hcard, show rem.1 + 1 - 1 = rem.1 by omega, pow_add, pow_add, pow_mul, pow_mul]; ring]
    have hprod_sum : Summable (fun x : ℕ × Fin (q - 1) ↦
        ((1 - p) ^ x.2.1 * w ^ (x.2.1 + 1)) * ((1 - p) ^ (q - 1) * w ^ q) ^ x.1) ↔
        ∀ rem : Fin (q - 1), Summable (fun m : ℕ ↦
          ((1 - p) ^ rem.1 * w ^ (rem.1 + 1)) * ((1 - p) ^ (q - 1) * w ^ q) ^ m) := by
      let f : ℕ × Fin (q - 1) → ℝ := fun x ↦
        ((1 - p) ^ x.2.1 * w ^ (x.2.1 + 1)) * ((1 - p) ^ (q - 1) * w ^ q) ^ x.1
      constructor
      · intro hs rem
        change Summable (f ∘ fun m : ℕ ↦ (m, rem))
        exact hs.comp_injective fun _ _ h ↦ congrArg Prod.fst h
      · intro hs
        have hfiber : ∀ r : Fin (q - 1), Summable (fun x : ℕ × Fin (q - 1) ↦
            if x.2 = r then f x else 0) := fun r ↦
          (Function.Injective.summable_iff (f := fun x : ℕ × Fin (q - 1) ↦
            if x.2 = r then f x else 0) (g := fun m : ℕ ↦ (m, r))
            (fun _ _ h ↦ congrArg Prod.fst h) fun x hx ↦ by
              have hne : x.2 ≠ r := fun hxr ↦ hx ⟨x.1, Prod.ext rfl hxr.symm⟩
              simp [hne]).mp (by
            change Summable (fun m : ℕ ↦ if (m, r).2 = r then f (m, r) else 0)
            simp only [↓reduceIte]; exact hs r)
        have hsum_eq : f = fun x ↦ ∑ r : Fin (q - 1), if x.2 = r then f x else 0 := by
          funext x; simp
        change Summable f; rw [hsum_eq]
        exact summable_sum fun r _ ↦ hfiber r
    rw [hprod_sum]
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
    have hrem_iff : ∀ rem : Fin (q - 1), Summable (fun m : ℕ ↦
        ((1 - p) ^ rem.1 * w ^ (rem.1 + 1)) * ((1 - p) ^ (q - 1) * w ^ q) ^ m) ↔
        (1 - p) ^ (q - 1) * w ^ q < 1 := fun rem ↦ by
      rw [summable_mul_left_iff (by positivity : (1 - p) ^ rem.1 * w ^ (rem.1 + 1) ≠ 0),
        summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg (by positivity)]
    exact ⟨fun h ↦ (hrem_iff ⟨0, by omega⟩).mp (h ⟨0, by omega⟩),
      fun hlt rem ↦ (hrem_iff rem).mpr hlt⟩

/-- Equivalence between `(1 - p) ^ (q - 1) * (r ^ 2) ^ q < 1` and the critical threshold
`1 - r ^ (-(2 * q) / (q - 1)) < p` for `2 ≤ q`, `1 < r`, `p ∈ (0, 1]`. -/
theorem rat_phase_gap_threshold_iff {q : ℕ} (hq : 2 ≤ q) {r p : ℝ} (hr : 1 < r)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - p) ^ (q - 1) * (r ^ 2) ^ q < 1 ↔
      1 - r ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1))) < p := by
  have hr_pos : 0 < r := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rcases eq_or_lt_of_le hp.2 with rfl | hp_lt1
  · have hrpow_pos : 0 < r ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1))) := Real.rpow_pos_of_pos hr_pos _
    simp [zero_pow (by omega : q - 1 ≠ 0), hrpow_pos]
  · have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
    have hmul_inv : (1 - p) ^ (q - 1) * (r ^ 2) ^ q < 1 ↔
        (1 - p) ^ (q - 1) < (r ^ 2) ^ (-(q : ℤ)) := by
      rw [← lt_div_iff₀ (by positivity : 0 < (r ^ 2) ^ q), div_eq_mul_inv, one_mul,
        ← zpow_natCast (r ^ 2) q, ← _root_.zpow_neg]
    rw [hmul_inv,
      show ((1 - p) ^ (q - 1) : ℝ) = (1 - p) ^ ((q : ℝ) - 1) by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one],
      show (r ^ 2) ^ (-(q : ℤ)) = r ^ (-(2 * (q : ℝ))) by
        rw [_root_.zpow_neg, zpow_natCast, ← pow_mul, ← Real.rpow_natCast,
          ← Real.rpow_neg hr_pos.le]
        push_cast; ring_nf]
    have hpow_iff : (1 - p) ^ ((q : ℝ) - 1) < r ^ (-(2 * (q : ℝ))) ↔
        1 - p < (r ^ (-(2 * (q : ℝ)))) ^ (((q : ℝ) - 1)⁻¹) :=
      ⟨fun h ↦ by
        have h1 := Real.rpow_lt_rpow (by positivity) h (inv_pos.mpr hqm1_pos)
        rwa [← Real.rpow_mul h1p_pos.le, mul_inv_cancel₀ hqm1_pos.ne', Real.rpow_one] at h1,
      fun h ↦ by
        have h1 := Real.rpow_lt_rpow h1p_pos.le h hqm1_pos
        rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hqm1_pos.ne', Real.rpow_one] at h1⟩
    rw [hpow_iff, ← Real.rpow_mul hr_pos.le,
      show -(2 * (q : ℝ)) * ((q : ℝ) - 1)⁻¹ = -((2 * (q : ℝ)) / ((q : ℝ) - 1)) by ring]
    exact sub_lt_comm

/-- Combined rational phase-gap summability iff threshold inequality. -/
theorem summable_rat_phase_gap_series_of_rpow_iff {q : ℕ} (hq : 2 ≤ q) {r p : ℝ} (hr : 1 < r)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    Summable (fun d : {d : ℕ // ¬ q ∣ d} ↦
      p * (1 - p) ^ ((Finset.range d.1).filter (fun l ↦ ¬ q ∣ l)).card * (r ^ 2) ^ d.1) ↔
      1 - r ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1))) < p :=
  (summable_rat_phase_gap_series_iff hq (by nlinarith : 1 < r ^ 2) hp).trans
    (rat_phase_gap_threshold_iff hq hr hp)

/-- Strict threshold monotonicity `1 - r^(-2) < 1 - r^(-2q/(q-1))` for `2 ≤ q` and `1 < r`. -/
theorem one_sub_inv_sq_lt_one_sub_rpow_rat {q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 1 < r) :
    1 - r ^ (-2 : ℝ) < 1 - r ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1))) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hexp_lt : -((2 * (q : ℝ)) / ((q : ℝ) - 1)) < -2 := by
    rw [neg_lt_neg_iff, lt_div_iff₀ (by linarith : (0 : ℝ) < (q : ℝ) - 1)]; linarith
  linarith [Real.rpow_lt_rpow_of_exponent_lt hr hexp_lt]

end RationalPhaseGaps

section IrrationalPhaseGaps

private lemma one_sub_cos_sub_le (x y : ℝ) :
    1 - Real.cos (x - y) ≤ 2 * (1 - Real.cos x) + 2 * (1 - Real.cos y) := by
  have hhalf : ∀ t : ℝ, 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := fun t ↦ by
    have hcos := Real.cos_two_mul (t / 2)
    have hsq := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hcos; linarith
  rw [hhalf (x - y), hhalf x, hhalf y, show (x - y) / 2 = x / 2 - y / 2 by ring, Real.sin_sub]
  have hcs_x : Real.cos (x / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (x / 2), sq_nonneg (Real.sin (x / 2))]
  have hcs_y : Real.cos (y / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (y / 2), sq_nonneg (Real.sin (y / 2))]
  nlinarith [sq_nonneg (Real.sin (x / 2) * Real.cos (y / 2) +
    Real.cos (x / 2) * Real.sin (y / 2)),
    sq_nonneg (Real.sin (x / 2)), sq_nonneg (Real.sin (y / 2))]

/-- For irrational `φ / (2π)`, every positive power `k ≥ 1` has `0 < 2 - 2 Re(exp(I * φ) ^ k)`. -/
theorem two_sub_two_re_exp_pos_of_irrational {φ : ℝ} (hirr : Irrational (φ / (2 * Real.pi)))
    {k : ℕ} (hk : 1 ≤ k) :
    0 < 2 - 2 * Complex.re ((Complex.exp (Complex.I * φ)) ^ k) := by
  rw [re_exp_I_mul_pow]
  have hne1 : Real.cos ((k : ℝ) * φ) ≠ 1 := fun hcos1 ↦ by
    obtain ⟨m, hm⟩ := (cos_mul_nat_eq_one_iff k φ).mp hcos1
    have hrat : (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) = φ / (2 * Real.pi) := by
      push_cast
      rw [div_eq_div_iff (by exact_mod_cast (by omega : k ≠ 0)) (by positivity)]
      linarith
    exact hirr ⟨(m : ℚ) / (k : ℚ), hrat⟩
  linarith [lt_of_le_of_ne (Real.cos_le_one ((k : ℝ) * φ)) hne1]

/-- Irrational phase gap density estimate: for `Irrational (φ / (2π))` and any integer `M ≥ 2`,
there exists `ε > 0` such that `T_ε = {l | 1 ≤ l ∧ ε < 2 - 2 Re(exp(I * φ)^l)}` excludes `0`,
is infinite, and satisfies `(M - 1) * d ≤ M * |T_ε ∩ [0, d)| + M * (M - 1)` for all `d`. -/
theorem irrational_phase_good_set_density {φ : ℝ} (hirr : Irrational (φ / (2 * Real.pi)))
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ ε > (0 : ℝ),
      let z := Complex.exp (Complex.I * φ)
      let T : Set ℕ := {l : ℕ | 1 ≤ l ∧ ε < 2 - 2 * Complex.re (z ^ l)}
      0 ∉ T ∧ T.Infinite ∧
        ∀ d : ℕ, (M - 1) * d ≤
          M * ((Finset.range d).filter (fun l ↦ 1 ≤ l ∧ ε < 2 - 2 * Complex.re (z ^ l))).card +
            M * (M - 1) := by
  let z := Complex.exp (Complex.I * φ)
  have hI_ne : (Finset.Ico 1 M).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  let δ : ℝ := (Finset.Ico 1 M).inf' hI_ne (fun k ↦ 2 - 2 * Complex.re (z ^ k))
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hI_ne).mpr fun k hk ↦
    two_sub_two_re_exp_pos_of_irrational hirr (Finset.mem_Ico.mp hk).1
  refine ⟨δ / 5, by positivity, ?_⟩
  dsimp only
  have hno_two_bad : ∀ a b : ℕ, 1 ≤ a → a < b → b - a < M →
      ¬ (1 ≤ a ∧ δ / 5 < 2 - 2 * Complex.re (z ^ a)) →
      1 ≤ b ∧ δ / 5 < 2 - 2 * Complex.re (z ^ b) := by
    intro a b ha hab hba ha_not; refine ⟨by omega, ?_⟩; by_contra hb_not
    have ha_le : 2 - 2 * Complex.re (z ^ a) ≤ δ / 5 := by push Not at ha_not; exact ha_not ha
    have hb_le : 2 - 2 * Complex.re (z ^ b) ≤ δ / 5 := by linarith
    have hδ_le : δ ≤ 2 - 2 * Complex.re (z ^ (b - a)) :=
      Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨by omega, hba⟩)
    simp only [z, re_exp_I_mul_pow] at hδ_le ha_le hb_le
    rw [Nat.cast_sub hab.le, sub_mul] at hδ_le
    linarith [one_sub_cos_sub_le ((b : ℝ) * φ) ((a : ℝ) * φ)]
  have hblock_card : ∀ m : ℕ, M - 1 ≤ ((Finset.Ico (m * M + 1) ((m + 1) * M + 1)).filter
      (fun l ↦ 1 ≤ l ∧ δ / 5 < 2 - 2 * Complex.re (z ^ l))).card := fun m ↦ by
    let B := Finset.Ico (m * M + 1) ((m + 1) * M + 1)
    have hB_card : B.card = M := by dsimp [B]; rw [Nat.card_Ico]; ring_nf; omega
    have hbad_le :
        (B.filter (fun l ↦ ¬ (1 ≤ l ∧ δ / 5 < 2 - 2 * Complex.re (z ^ l)))).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Ico] at ha hb
      have hstep : (m + 1) * M = m * M + M := by ring
      by_contra hne; rcases lt_or_gt_of_ne hne with hab | hba
      · exact hb.2 (hno_two_bad a b (by omega) hab (by omega) ha.2)
      · exact ha.2 (hno_two_bad b a (by omega) hba (by omega) hb.2)
    have hsum := Finset.card_filter_add_card_filter_not (s := B)
      (fun l ↦ 1 ≤ l ∧ δ / 5 < 2 - 2 * Complex.re (z ^ l))
    dsimp only [B] at hB_card hbad_le hsum
    omega
  have hinf : ({l : ℕ | 1 ≤ l ∧ δ / 5 < 2 - 2 * Complex.re (z ^ l)} : Set ℕ).Infinite :=
    Set.infinite_iff_exists_gt.mpr fun N ↦ by
      have hge1 : 1 ≤ ((Finset.Ico (N * M + 1) ((N + 1) * M + 1)).filter
          (fun l ↦ 1 ≤ l ∧ δ / 5 < 2 - 2 * Complex.re (z ^ l))).card := by
        have := hblock_card N; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hge1
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      exact ⟨x, hx.2, by have := Nat.le_mul_of_pos_right N (by omega : 0 < M); omega⟩
  have hbound : ∀ d : ℕ, (M - 1) * d ≤
      M * ((Finset.range d).filter (fun l ↦ 1 ≤ l ∧ δ / 5 < 2 - 2 * Complex.re (z ^ l))).card +
        M * (M - 1) := fun d ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp
    let K : ℕ := (d - 1) / M
    let fB : ℕ → Finset ℕ := fun m ↦ (Finset.Ico (m * M + 1) ((m + 1) * M + 1)).filter
      (fun l ↦ 1 ≤ l ∧ δ / 5 < 2 - 2 * Complex.re (z ^ l))
    have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) fB := fun m₁ _ m₂ _ hmne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [fB, Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      rcases lt_or_gt_of_ne hmne with h12 | h21
      · have : (m₁ + 1) * M ≤ m₂ * M := Nat.mul_le_mul_right M h12; omega
      · have : (m₂ + 1) * M ≤ m₁ * M := Nat.mul_le_mul_right M h21; omega
    have hsub : (Finset.range K).biUnion fB ⊆
        (Finset.range d).filter (fun l ↦ 1 ≤ l ∧ δ / 5 < 2 - 2 * Complex.re (z ^ l)) := by
      intro x hx; rw [Finset.mem_biUnion] at hx; obtain ⟨m, hm, hxm⟩ := hx
      simp only [fB, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm hxm ⊢
      have hmM : (m + 1) * M ≤ K * M := Nat.mul_le_mul_right M hm
      have hKM : K * M ≤ d - 1 := Nat.div_mul_le_self (d - 1) M
      exact ⟨by omega, hxm.2⟩
    have hcard_bi : K * (M - 1) ≤
        ((Finset.range d).filter (fun l ↦ 1 ≤ l ∧ δ / 5 < 2 - 2 * Complex.re (z ^ l))).card := calc
      K * (M - 1) = ∑ _ ∈ Finset.range K, (M - 1) := by simp
      _ ≤ ∑ m ∈ Finset.range K, (fB m).card := Finset.sum_le_sum fun m _ ↦ hblock_card m
      _ = ((Finset.range K).biUnion fB).card := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card hsub
    have hK_lt : d ≤ (K + 1) * M := by
      have hlt : d - 1 < K * M + M := Nat.lt_div_mul_add (by omega : 0 < M)
      rw [add_mul, one_mul]; omega
    calc (M - 1) * d ≤ (M - 1) * ((K + 1) * M) := Nat.mul_le_mul_left _ hK_lt
      _ = M * (K * (M - 1)) + M * (M - 1) := by ring
      _ ≤ _ := by gcongr
  exact ⟨by simp, hinf, hbound⟩

/-- Convergence of the irrational-phase gap-density series for every `p ∈ (1 - w⁻¹, 1]`. -/
theorem summable_irrational_phase_gap_series {φ : ℝ} (hirr : Irrational (φ / (2 * Real.pi)))
    {w p : ℝ} (hw : 1 < w) (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hp_gt : 1 - w⁻¹ < p) :
    ∃ ε > (0 : ℝ),
      let z := Complex.exp (Complex.I * φ)
      let T : Set ℕ := {l : ℕ | 1 ≤ l ∧ ε < 2 - 2 * Complex.re (z ^ l)}
      0 ∉ T ∧ T.Infinite ∧
        Summable (fun d : T ↦
          p * (1 - p) ^ ((Finset.range d.1).filter
            (fun l ↦ 1 ≤ l ∧ ε < 2 - 2 * Complex.re (z ^ l))).card * w ^ d.1) := by
  have hw0 : 0 < w := by linarith
  obtain ⟨M, hM2, hM_lt⟩ : ∃ M : ℕ, 2 ≤ M ∧ (1 - p) ^ (M - 1) * w ^ M < 1 := by
    rcases eq_or_lt_of_le hp.2 with rfl | hp_lt1
    · exact ⟨2, le_rfl, by simp⟩
    · have hprod_lt1 : (1 - p) * w < 1 :=
        (lt_div_iff₀ hw0).mp (by simpa [one_div] using show 1 - p < w⁻¹ by linarith)
      have htend := tendsto_pow_atTop_nhds_zero_of_lt_one
        (mul_nonneg (by linarith [hp.2]) hw0.le) hprod_lt1
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (inv_pos.mpr hw0))).exists_forall_of_atTop
      refine ⟨max k 1 + 1, by omega, ?_⟩
      rw [Nat.add_sub_cancel, pow_succ', mul_left_comm, ← mul_pow]
      calc w * ((1 - p) * w) ^ max k 1 < w * w⁻¹ :=
          mul_lt_mul_of_pos_left (hk _ (le_max_left _ _)) hw0
        _ = 1 := mul_inv_cancel₀ hw0.ne'
  obtain ⟨ε, hε_pos, h0_not, hinf, hbound⟩ := irrational_phase_good_set_density hirr hM2
  refine ⟨ε, hε_pos, h0_not, hinf, ?_⟩
  let z := Complex.exp (Complex.I * φ)
  let c : ℕ → ℕ := fun d ↦
    ((Finset.range d).filter (fun l ↦ 1 ≤ l ∧ ε < 2 - 2 * Complex.re (z ^ l))).card
  have hsum_nat : Summable (fun d : ℕ ↦ p * (1 - p) ^ c d * w ^ d) := by
    rcases eq_or_lt_of_le hp.2 with rfl | hp_lt1
    · refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun d hd ↦ ?_
      rw [Finset.mem_range, not_lt] at hd
      have hc_pos : c d ≠ 0 := fun hc0 ↦ by
        have hbd := hbound d; change (M - 1) * d ≤ M * c d + M * (M - 1) at hbd
        rw [hc0, mul_zero, zero_add] at hbd
        have h1 : (M - 1) * (M + 1) ≤ (M - 1) * d := Nat.mul_le_mul_left _ hd
        nlinarith [show 1 ≤ M - 1 by omega]
      simp [sub_self, zero_pow hc_pos]
    · have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
      have h1p_nonneg : 0 ≤ 1 - p := h1p_pos.le
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      let ρ : ℝ := ((1 - p) ^ (M - 1) * w ^ M) ^ ((M : ℝ)⁻¹)
      have hρ_nonneg : 0 ≤ ρ := Real.rpow_nonneg (by positivity) _
      have hρ_lt1 : ρ < 1 := Real.rpow_lt_one (by positivity) hM_lt (inv_pos.mpr hM_pos)
      have hρ_pow : ρ ^ M = (1 - p) ^ (M - 1) * w ^ M := by
        dsimp [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          inv_mul_cancel₀ hM_pos.ne', Real.rpow_one]
      let K : ℝ := p * ((1 - p) ^ (M - 1))⁻¹
      have hK_nonneg : 0 ≤ K := mul_nonneg hp.1.le (inv_nonneg.mpr (pow_nonneg h1p_nonneg _))
      refine Summable.of_nonneg_of_le (fun d ↦ mul_nonneg (mul_nonneg hp.1.le
        (pow_nonneg h1p_nonneg _)) (pow_nonneg hw0.le _)) (fun d ↦ ?_)
        ((summable_geometric_of_lt_one hρ_nonneg hρ_lt1).mul_left K)
      refine le_of_pow_le_pow_left₀ (by omega : M ≠ 0) (mul_nonneg hK_nonneg
        (pow_nonneg hρ_nonneg _)) ?_
      have hpow_le' : (1 - p) ^ (M * c d) ≤
          ((1 - p) ^ (M * (M - 1)))⁻¹ * (1 - p) ^ ((M - 1) * d) := by
        rw [mul_comm (((1 - p) ^ (M * (M - 1)))⁻¹), ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos h1p_pos _), ← pow_add]
        exact pow_le_pow_of_le_one h1p_nonneg (by linarith [hp.1]) (hbound d)
      calc (p * (1 - p) ^ c d * w ^ d) ^ M
          = p ^ M * (1 - p) ^ (M * c d) * (w ^ M) ^ d := by
            rw [mul_pow, mul_pow, ← pow_mul (1 - p) (c d) M, mul_comm (c d) M,
              ← pow_mul w d M, mul_comm d M, pow_mul w M d]
        _ ≤ p ^ M * (((1 - p) ^ (M * (M - 1)))⁻¹ * (1 - p) ^ ((M - 1) * d)) * (w ^ M) ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le'
              (pow_nonneg hp.1.le M)) (pow_nonneg (pow_nonneg hw0.le M) d)
        _ = (K * ρ ^ d) ^ M := by
            rw [mul_pow, mul_pow, ← pow_mul ρ d M, mul_comm d M, pow_mul ρ M d, hρ_pow,
              inv_pow ((1 - p) ^ (M - 1)) M, ← pow_mul (1 - p) (M - 1) M,
              mul_comm (M - 1) M]; ring
  exact hsum_nat.comp_injective Subtype.coe_injective

end IrrationalPhaseGaps

end Papers.arxiv_1005_2442
