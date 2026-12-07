module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilin Mo, Bruno Sinopoli, "Towards Finding
   the Critical Value for Kalman Filtering with Intermittent Observations", arXiv:1005.2442 (v1),
   https://arxiv.org/abs/1005.2442v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1005_2442.DegenerateOrderTwo

/-!
# Complete Second-Order Dichotomy, Witnesses, and Section III/VI Counterexamples

This module completes the formalization of Yilin Mo and Bruno Sinopoli, *Towards Finding the
Critical Value for Kalman Filtering with Intermittent Observations* (`arXiv:1005.2442v1`):

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- **Complete second-order critical arrival probability dichotomy**:
  `theorem_critdeg_diagonal`, `theorem_critdeg`, `theorem_critdeg_real`.
- **Joint intended-domain non-vacuity witnesses**:
  `criticalvaluefordegsystem_witness`, `criticalvaluefordegsystem2_witness`,
  `critdeg_real_complexConj_witness`.
- **Section III and Section VI compiled-source discrepancy counterexamples**:
  `critdeg_stable_equal_eig_and_deg_block_counterexample`,
  `criticalvaluefordegsystem_missing_parens_counterexample`,
  `degenerate_real_system_complex_gram_counterexample`,
  `boundfordet1_missing_factor_counterexample`,
  `firstHit_wrong_geom_exponent_counterexample`.

## Source correspondence

`journal2009kalman.tex`:
- Section III (`\label{theorem:critdeg}`, lines 178–200) and Section VI (lines 1113–1116):
  `theorem_critdeg_diagonal`, `theorem_critdeg`, `theorem_critdeg_real`.

## Formalization Notes

See `README.md#formalization-notes` for full citations and commentary on the Section III and
Section VI discrepancies witnessed by the counterexamples in this module.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal MatrixOrder Topology

/-! ### 1. Phase invariance and pole-placement helpers for `theorem_critdeg` -/

section DichotomyHelpers

private lemma modifiedDirichlet_eq_of_phase_rel {lam : Fin 2 → ℂ} (h0 : lam 0 ≠ 0)
    (h1 : lam 1 ≠ 0) {φ φ' : ℝ}
    (hrel1 : lam 1 = lam 0 * Complex.exp (Complex.I * φ'))
    (hrel0 : lam 0 = lam 1 * Complex.exp (Complex.I * φ)) :
    modifiedDirichlet (φ / (2 * Real.pi)) = modifiedDirichlet (φ' / (2 * Real.pi)) := by
  have hprod : Complex.exp (Complex.I * ((φ + φ' : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    have hmul : lam 0 * (Complex.exp (Complex.I * φ') * Complex.exp (Complex.I * φ)) =
        lam 0 * 1 := by
      calc lam 0 * (Complex.exp (Complex.I * φ') * Complex.exp (Complex.I * φ))
          = (lam 0 * Complex.exp (Complex.I * φ')) * Complex.exp (Complex.I * φ) :=
            (mul_assoc _ _ _).symm
        _ = lam 1 * Complex.exp (Complex.I * φ) := by rw [← hrel1]
        _ = lam 0 * 1 := by rw [← hrel0, mul_one]
    have _ := h1
    simpa only [mul_comm] using mul_left_cancel₀ h0 hmul
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hprod
  have him : φ + φ' = (k : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc] using congrArg Complex.im hk
  have hdiv : φ / (2 * Real.pi) = -(φ' / (2 * Real.pi)) + (k : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]; linarith
  rw [hdiv, modifiedDirichlet_add_int, modifiedDirichlet_neg]

private lemma unstable_deg_dirichlet_formula {m : Type*} [Fintype m] [DecidableEq m]
    {lam : Fin 2 → ℂ} {C : Matrix m (Fin 2) ℂ}
    (hdet : IsComplexDetectable (diagonal lam) C) (hunst : 1 < ‖lam 0‖)
    (heq : ‖lam 0‖ = ‖lam 1‖) (hrank : C.rank < 2)
    {φ : ℝ} (hphase0 : lam 0 = lam 1 * Complex.exp (Complex.I * φ)) :
    normalizedCriticalProb (diagonal lam) C =
      1 - ‖lam 0‖ ^ (-((2 : ℝ) / (1 - modifiedDirichlet (φ / (2 * Real.pi))))) := by
  have hr_pos : 0 < ‖lam 0‖ := zero_lt_one.trans hunst
  have h0_ne : lam 0 ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have h1_ne : lam 1 ≠ 0 := norm_ne_zero_iff.mp (heq ▸ hr_pos.ne')
  obtain ⟨hlam_ne, _, _⟩ := degenerate_fin2_gram_congruence hdet hunst.le heq hrank
  obtain ⟨φ', hφ'_mem, hphase1⟩ := exists_phase_Ioo_of_norm_eq_and_ne heq.symm
    (heq ▸ hr_pos) hlam_ne.symm
  have hdm_eq := modifiedDirichlet_eq_of_phase_rel h0_ne h1_ne hphase1 hphase0
  rw [hdm_eq, normalizedCriticalProb_def]
  by_cases hrat : ∃ q₀ : ℚ, (q₀ : ℝ) = φ' / (2 * Real.pi)
  · obtain ⟨p_num, q, hp_pos, hpq, hq2, hcop, hφ'_rat, _⟩ :=
      exists_nat_coprime_of_rat_Ioo_one hφ'_mem hrat
    have hthm := theorem_criticalvaluefordegsystem_diagonal lam C hdet hunst heq hrank
      hphase1 hp_pos hpq hcop hφ'_rat PosDef.one PosDef.one PosDef.one
    rw [hthm.1, hφ'_rat, two_div_one_sub_modifiedDirichlet_rat hq2 hcop]
  · have hirr : Irrational (φ' / (2 * Real.pi)) := fun ⟨q₀, hq₀⟩ ↦ hrat ⟨q₀, hq₀⟩
    have hthm := theorem_criticalvaluefordegsystem2_diagonal lam C hdet hunst heq hrank
      hphase1 hirr PosDef.one PosDef.one PosDef.one
    rw [hthm.1, modifiedDirichlet_eq_zero_of_irrational hirr]
    have hpow : ‖lam 0‖ ^ (-((2 : ℝ) / (1 - 0))) = ‖lam 0‖⁻¹ ^ 2 := by
      rw [sub_zero, div_one, Real.rpow_neg hr_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
    rw [hpow]

private lemma isComplexDetectable_smul_of_deg_crit {m : Type*} [Fintype m]
    {lam : Fin 2 → ℂ} {C : Matrix m (Fin 2) ℂ}
    (hdet : IsComplexDetectable (diagonal lam) C)
    (hn0 : ‖lam 0‖ = 1) (hn1 : ‖lam 1‖ = 1) (hrank : C.rank < 2)
    {α : ℝ} (hα : 0 < α) :
    IsComplexDetectable (diagonal (fun i ↦ (α : ℂ) * lam i)) C := by
  classical
  have heq : ‖lam 0‖ = ‖lam 1‖ := hn0.trans hn1.symm
  have hnot_obs : ¬ IsOneStepObservable C := by
    rw [isOneStepObservable_iff_rank_eq_card]; simp; omega
  rw [isOneStepObservable_iff] at hnot_obs
  obtain ⟨x, y, hxy, hne_xy⟩ := Function.not_injective_iff.mp hnot_obs
  let v : Fin 2 → ℂ := x - y
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne_xy
  have hCv : C *ᵥ v = 0 := by rw [mulVec_sub, hxy, sub_self]
  have hlam_ne : lam 0 ≠ lam 1 :=
    (degenerate_fin2_gram_congruence hdet hn0.ge heq hrank).1
  have hcol0 : C *ᵥ Pi.single 0 1 ≠ 0 :=
    hdet.mulVec_ne_zero_of_eigenvector
      (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0))
      (by ext j; fin_cases j <;> simp [mulVec_diagonal]) hn0.ge
  have hcol1 : C *ᵥ Pi.single 1 1 ≠ 0 :=
    hdet.mulVec_ne_zero_of_eigenvector
      (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 1))
      (by ext j; fin_cases j <;> simp [mulVec_diagonal]) hn1.ge
  have hcomb : ∀ r : m, v 0 * C r 0 + v 1 * C r 1 = 0 := fun r ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hCv r
  have hv0 : v 0 ≠ 0 := fun hv0_0 ↦ hcol1 (by
    have hv1 : v 1 ≠ 0 := fun hv1_0 ↦ hv_ne (by ext i; fin_cases i <;> assumption)
    ext r; have hr := hcomb r; rw [hv0_0, zero_mul, zero_add] at hr
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (mul_eq_zero.mp hr).resolve_left hv1)
  have hv1 : v 1 ≠ 0 := fun hv1_0 ↦ hcol0 (by
    ext r; have hr := hcomb r; rw [hv1_0, zero_mul, add_zero] at hr
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (mul_eq_zero.mp hr).resolve_left hv0)
  obtain ⟨r₀, hr₀_col⟩ := Function.ne_iff.mp hcol0
  have hc0 : C r₀ 0 ≠ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hr₀_col
  have hc1 : C r₀ 1 ≠ 0 := fun hc1_0 ↦ hc0 (by
    have hr := hcomb r₀; rw [hc1_0, mul_zero, add_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left hv0)
  let a₀ : ℂ := (α : ℂ) * lam 0
  let a₁ : ℂ := (α : ℂ) * lam 1
  let d : ℂ := a₀ - a₁
  have hd_ne : d ≠ 0 := by
    dsimp only [d, a₀, a₁]; rw [← mul_sub]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne') (sub_ne_zero.mpr hlam_ne)
  let L : Matrix (Fin 2) m ℂ := Matrix.of fun i r ↦
    if r = r₀ then (if i = 0 then a₀ ^ 2 / (C r₀ 0 * d) else -(a₁ ^ 2 / (C r₀ 1 * d))) else 0
  let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal (fun i ↦ (α : ℂ) * lam i) - L * C
  have hLC : ∀ i j : Fin 2, (L * C) i j =
      (if i = 0 then a₀ ^ 2 / (C r₀ 0 * d) else -(a₁ ^ 2 / (C r₀ 1 * d))) * C r₀ j := fun i j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single r₀]
    · simp [L]
    · intro r _ hr; simp [L, hr]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  have hM_sq : M ^ 2 = 0 := by
    ext i j
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.sub_apply, hLC, diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      dsimp only [a₀, a₁, d] <;> field_simp [hc0, hc1, hd_ne] <;> ring
  have hM_pow : ∀ k : ℕ, 2 ≤ k → M ^ k = 0 := fun k hk ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hM_sq, Matrix.zero_mul]
  rw [isComplexDetectable_iff]
  refine ⟨L, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun k hk ↦ (hM_pow k hk).symm⟩)⟩

private lemma rank_mul_unit_eq_two_iff {m : Type*} (C : Matrix m (Fin 2) ℂ)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : IsUnit V) : (C * V).rank = 2 ↔ C.rank = 2 := by
  have h1 := isOneStepObservable_iff_rank_eq_card (C * V)
  have h2 := isOneStepObservable_iff_rank_eq_card C
  simp only [Fintype.card_fin] at h1 h2
  rw [← h1, ← h2]
  exact isOneStepObservable_mul_unit_iff C hV

private lemma rank_map_ofReal_eq_two_iff {m : Type*} (C : Matrix m (Fin 2) ℝ) :
    (C.map Complex.ofRealHom).rank = 2 ↔ C.rank = 2 := by
  have h1 := isOneStepObservable_iff_rank_eq_card (C.map Complex.ofRealHom)
  have h2 := isOneStepObservable_iff_rank_eq_card C
  simp only [Fintype.card_fin] at h1 h2
  rw [← h1, ← h2]
  exact isOneStepObservable_map_ofReal_iff C

end DichotomyHelpers

/-! ### 2. Complete Second-Order Critical Value Dichotomy -/

section SecondOrderMain

/-- **Complete second-order critical arrival probability dichotomy (`diagonal` form)**:
for a complex-detectable `2 × 2` diagonal system `(diagonal lam, C)` with ordered eigenvalues
`‖lam 1‖ ≤ ‖lam 0‖`:
1. If `‖lam 0‖ ≤ 1` (stable or critically stable), `normalizedCriticalProb = 0` and
   `criticalArrivalProb = 0` for all `Q, S₀, R > 0`.
2. If `‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2` (non-degenerate unstable/critically stable equiblocks),
   `normalizedCriticalProb = if 1 < ‖lam 0‖ then 1 - ‖lam 0‖⁻¹ ^ 2 else 0` (and
   `max (1 - ‖lam 0‖⁻¹ ^ 2) 0` when `0 < ‖lam 0‖`).
3. If `1 ≤ ‖lam 0‖` and `¬ (‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2)` (unstable or critically stable
   degenerate case `‖lam 0‖ = ‖lam 1‖`, `C.rank = 1`), then `lam 0 ≠ lam 1` and for any `φ : ℝ`
   with `lam 0 = lam 1 * exp (I * φ)`,
   `normalizedCriticalProb = max (1 - ‖lam 0‖ ^ (-2 / (1 - D_M(φ / (2π))))) 0 =
   1 - ‖lam 0‖ ^ (-2 / (1 - D_M(φ / (2π))))`. -/
theorem theorem_critdeg_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (lam : Fin 2 → ℂ) (C : Matrix m (Fin 2) ℂ)
    (hdet : IsComplexDetectable (diagonal lam) C) (hle : ‖lam 1‖ ≤ ‖lam 0‖) :
    (‖lam 0‖ ≤ 1 →
      normalizedCriticalProb (diagonal lam) C = 0 ∧
      ∀ {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}, Q.PosDef → S₀.PosDef → R.PosDef →
        criticalArrivalProb (diagonal lam) C Q S₀ R = 0) ∧
    ((‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2) →
      normalizedCriticalProb (diagonal lam) C =
        (if 1 < ‖lam 0‖ then 1 - ‖lam 0‖⁻¹ ^ 2 else 0) ∧
      (0 < ‖lam 0‖ → normalizedCriticalProb (diagonal lam) C = max (1 - ‖lam 0‖⁻¹ ^ 2) 0) ∧
      ∀ {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}, Q.PosDef → S₀.PosDef → R.PosDef →
        criticalArrivalProb (diagonal lam) C Q S₀ R =
          if 1 < ‖lam 0‖ then 1 - ‖lam 0‖⁻¹ ^ 2 else 0) ∧
    (1 ≤ ‖lam 0‖ → ¬ (‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2) →
      ‖lam 0‖ = ‖lam 1‖ ∧ C.rank = 1 ∧ lam 0 ≠ lam 1 ∧
      ∀ {φ : ℝ}, lam 0 = lam 1 * Complex.exp (Complex.I * φ) →
        let val : ℝ := 1 - ‖lam 0‖ ^ (-((2 : ℝ) / (1 - modifiedDirichlet (φ / (2 * Real.pi)))))
        normalizedCriticalProb (diagonal lam) C = val ∧
        normalizedCriticalProb (diagonal lam) C = max val 0 ∧
        ∀ {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ},
          Q.PosDef → S₀.PosDef → R.PosDef → criticalArrivalProb (diagonal lam) C Q S₀ R = val) := by
  have hrho : Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖) = ‖lam 0‖ := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (fun i : Fin 2 ↦ ‖lam i‖) (Finset.mem_univ 0))
    fin_cases i <;> [exact le_rfl; exact hle]
  have hnd_branch : (‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2) →
      normalizedCriticalProb (diagonal lam) C =
        (if 1 < ‖lam 0‖ then 1 - ‖lam 0‖⁻¹ ^ 2 else 0) ∧
      (0 < ‖lam 0‖ → normalizedCriticalProb (diagonal lam) C = max (1 - ‖lam 0‖⁻¹ ^ 2) 0) ∧
      ∀ {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}, Q.PosDef → S₀.PosDef → R.PosDef →
        criticalArrivalProb (diagonal lam) C Q S₀ R =
          if 1 < ‖lam 0‖ then 1 - ‖lam 0‖⁻¹ ^ 2 else 0 := fun hcond ↦ by
    have hnd : IsUnstableCritNonDegenerateSystem lam C :=
      (isUnstableCritNonDegenerateSystem_fin2_iff_gen hdet hle).mpr (Or.inr hcond)
    have hthm := theorem_critnondeg_diagonal lam C hdet hnd
    refine ⟨hrho ▸ hthm.1, fun hpos ↦ hrho ▸ hthm.2.2.1 (hrho.symm ▸ hpos.ne'),
      fun {_ _ _} hQ hS₀ hR ↦ hrho ▸ hthm.2.1 hQ hS₀ hR⟩
  have hle1_branch : ‖lam 0‖ ≤ 1 →
      normalizedCriticalProb (diagonal lam) C = 0 ∧
      ∀ {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}, Q.PosDef → S₀.PosDef → R.PosDef →
        criticalArrivalProb (diagonal lam) C Q S₀ R = 0 := fun hle1 ↦ by
    have hncp0 : normalizedCriticalProb (diagonal lam) C = 0 := by
      by_cases hnd : IsUnstableCritNonDegenerateSystem lam C
      · have hthm := theorem_critnondeg_diagonal lam C hdet hnd
        have hnot : ¬ (1 < Finset.univ.sup' Finset.univ_nonempty (‖lam ·‖)) := by
          rw [hrho]; exact not_lt.mpr hle1
        rw [hthm.1]; simp [hnot]
      · obtain ⟨h0_ge1, heq, hlam_ne, hrank1, _⟩ :=
          degenerate_fin2_structure_of_not_isUnstableCrit hdet hle hnd
        have hn0 : ‖lam 0‖ = 1 := le_antisymm hle1 h0_ge1
        have hn1 : ‖lam 1‖ = 1 := heq.symm.trans hn0
        obtain ⟨φ₀, hφ₀_mem, hphase0⟩ := exists_phase_Ioo_of_norm_eq_and_ne heq
          (hn0 ▸ zero_lt_one) hlam_ne
        let ℐ : Finset (Fin 2) := Finset.univ.filter fun i ↦ 1 ≤ ‖lam i‖
        have hℐ_eq : ℐ = Finset.univ := by
          ext i; fin_cases i <;> simp [ℐ, hn0, hn1]
        have hrel := theorem_relaxation lam C hdet
        let e : ℐ ≃ Fin 2 :=
          { toFun := Subtype.val
            invFun := fun i ↦ ⟨i, by simp [hℐ_eq]⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hA_sub : ∀ α : ℝ,
            ((α : ℂ) • blockMatrix (diagonal lam) ℐ).submatrix e.symm e.symm =
              diagonal (fun i : Fin 2 ↦ (α : ℂ) * lam i) := fun α ↦ by
          ext i j; by_cases hij : i = j <;> simp [e, hij]
        have hC_sub : (blockObs C ℐ).submatrix id e.symm = C := by
          ext r i; simp [e, blockObs_apply]
        let exp0 : ℝ := (2 : ℝ) / (1 - modifiedDirichlet (φ₀ / (2 * Real.pi)))
        have hg_eq : ∀ α : ℝ, 1 < α →
            normalizedCriticalProb ((α : ℂ) • blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) =
              1 - α ^ (-exp0) := fun α hα ↦ by
          have hα0 : 0 < α := zero_lt_one.trans hα
          rw [← normalizedCriticalProb_submatrix_equiv e.symm
            ((α : ℂ) • blockMatrix (diagonal lam) ℐ) (blockObs C ℐ), hA_sub α, hC_sub]
          let lam_α : Fin 2 → ℂ := fun i ↦ (α : ℂ) * lam i
          have hdet_α : IsComplexDetectable (diagonal lam_α) C :=
            isComplexDetectable_smul_of_deg_crit hdet hn0 hn1 (by omega) hα0
          have hunst_α : 1 < ‖lam_α 0‖ := by
            simp [lam_α, Complex.norm_real, Real.norm_of_nonneg hα0.le, hn0, hα]
          have heq_α : ‖lam_α 0‖ = ‖lam_α 1‖ := by simp [lam_α, hn0, hn1]
          have hphase_α : lam_α 0 = lam_α 1 * Complex.exp (Complex.I * φ₀) := by
            dsimp only [lam_α]; rw [mul_assoc, ← hphase0]
          have hform := unstable_deg_dirichlet_formula hdet_α hunst_α heq_α (by omega) hphase_α
          have hnorm_α : ‖lam_α 0‖ = α := by
            simp [lam_α, Complex.norm_real, Real.norm_of_nonneg hα0.le, hn0]
          simpa only [hnorm_α, exp0] using hform
        have hlim_rhs : Tendsto (fun α : ℝ ↦ 1 - α ^ (-exp0)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          have hcont : ContinuousAt (fun α : ℝ ↦ 1 - α ^ (-exp0)) 1 :=
            ContinuousAt.sub continuousAt_const
              (Real.continuousAt_rpow_const 1 (-exp0) (Or.inl one_ne_zero))
          have hval1 : (1 : ℝ) - (1 : ℝ) ^ (-exp0) = 0 := by simp
          exact hval1 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
        let g : ℝ → ℝ := fun α ↦
          normalizedCriticalProb ((α : ℂ) • blockMatrix (diagonal lam) ℐ) (blockObs C ℐ)
        have hlim_g : Tendsto (fun α : ℝ ↦ 1 - α ^ (-exp0)) (𝓝[>] (1 : ℝ))
            (𝓝 (sInf (g '' Set.Ioi 1))) :=
          hrel.2.2.1.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ hg_eq α hα)
        have hle0 : normalizedCriticalProb (diagonal lam) C ≤ 0 :=
          (tendsto_nhds_unique hlim_g hlim_rhs) ▸ hrel.2.2.2
        exact le_antisymm hle0 (criticalArrivalProb_nonneg _ _ _ _ _)
    exact ⟨hncp0, fun {_ _ _} hQ hS₀ hR ↦
      (theorem_independent (diagonal lam) C hQ hS₀ hR).1.trans hncp0⟩
  refine ⟨hle1_branch, hnd_branch, fun hge1 hnot ↦ ?_⟩
  have hdeg : ¬ IsUnstableCritNonDegenerateSystem lam C := fun hnd ↦ by
    rcases (isUnstableCritNonDegenerateSystem_fin2_iff_gen hdet hle).mp hnd with hlt1 | hcond
    · linarith
    · exact hnot hcond
  obtain ⟨_, heq, hlam_ne, hrank1, _⟩ :=
    degenerate_fin2_structure_of_not_isUnstableCrit hdet hle hdeg
  refine ⟨heq, hrank1, hlam_ne, fun {φ} hphase0 ↦ ?_⟩
  intro val
  rcases eq_or_lt_of_le hge1 with hn1 | hunst
  · have hval0 : val = 0 := by dsimp only [val]; rw [← hn1, Real.one_rpow, sub_self]
    have hncp0 := (hle1_branch hn1.symm.le).1
    exact ⟨hncp0.trans hval0.symm, hncp0.trans (by rw [hval0, max_self]),
      fun {_ _ _} hQ hS₀ hR ↦ ((hle1_branch hn1.symm.le).2 hQ hS₀ hR).trans hval0.symm⟩
  · have hncp : normalizedCriticalProb (diagonal lam) C = val :=
      unstable_deg_dirichlet_formula hdet hunst heq (by omega) hphase0
    have hval_nonneg : 0 ≤ val := by
      have hnot_int : ∀ k : ℤ, φ / (2 * Real.pi) ≠ (k : ℝ) := fun k hk ↦ hlam_ne (by
        have hφ_eq : φ = (k : ℝ) * (2 * Real.pi) := by
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          exact (div_eq_iff h2pi).mp hk
        have hexp1 : Complex.exp (Complex.I * φ) = 1 := by
          rw [hφ_eq]; push_cast
          rw [show Complex.I * ((k : ℂ) * (2 * ↑Real.pi)) = ↑k * (2 * ↑Real.pi * Complex.I) by ring]
          exact Complex.exp_int_mul_two_pi_mul_I k
        rw [hphase0, hexp1, mul_one])
      have hdm_lt1 : modifiedDirichlet (φ / (2 * Real.pi)) < 1 :=
        modifiedDirichlet_lt_one_of_not_int hnot_int
      have hexp_neg : -((2 : ℝ) / (1 - modifiedDirichlet (φ / (2 * Real.pi)))) < 0 := by
        rw [neg_lt_zero]; exact div_pos zero_lt_two (sub_pos.mpr hdm_lt1)
      dsimp only [val]
      linarith [Real.rpow_lt_one_of_one_lt_of_neg hunst hexp_neg]
    exact ⟨hncp, hncp.trans (max_eq_left hval_nonneg).symm,
      fun {_ _ _} hQ hS₀ hR ↦ (theorem_independent (diagonal lam) C hQ hS₀ hR).1.trans hncp⟩

/-- **Complete second-order critical arrival probability dichotomy (complex diagonalizable form)**:
transfers `theorem_critdeg_diagonal` across any invertible eigenvector basis
`V⁻¹ * A * V = diagonal lam` (`‖lam 1‖ ≤ ‖lam 0‖`), expressing `C.rank = 2` directly on `C`. -/
theorem theorem_critdeg {m : Type*} [Fintype m] [DecidableEq m]
    (A V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ) (C : Matrix m (Fin 2) ℂ)
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = diagonal lam)
    (hdet : IsComplexDetectable A C) (hle : ‖lam 1‖ ≤ ‖lam 0‖) :
    (‖lam 0‖ ≤ 1 →
      ∀ {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}, Q.PosDef → S₀.PosDef → R.PosDef →
        criticalArrivalProb A C Q S₀ R = 0) ∧
    ((‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2) →
      ∀ {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}, Q.PosDef → S₀.PosDef → R.PosDef →
        criticalArrivalProb A C Q S₀ R = (if 1 < ‖lam 0‖ then 1 - ‖lam 0‖⁻¹ ^ 2 else 0) ∧
        (0 < ‖lam 0‖ → criticalArrivalProb A C Q S₀ R = max (1 - ‖lam 0‖⁻¹ ^ 2) 0)) ∧
    (1 ≤ ‖lam 0‖ → ¬ (‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2) →
      ‖lam 0‖ = ‖lam 1‖ ∧ C.rank = 1 ∧ lam 0 ≠ lam 1 ∧
      ∀ {φ : ℝ}, lam 0 = lam 1 * Complex.exp (Complex.I * φ) →
        ∀ {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ},
          Q.PosDef → S₀.PosDef → R.PosDef →
          criticalArrivalProb A C Q S₀ R =
            1 - ‖lam 0‖ ^ (-((2 : ℝ) / (1 - modifiedDirichlet (φ / (2 * Real.pi))))) ∧
          criticalArrivalProb A C Q S₀ R =
            max (1 - ‖lam 0‖ ^ (-((2 : ℝ) / (1 - modifiedDirichlet (φ / (2 * Real.pi)))))) 0) := by
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hV
  have hdet_diag : IsComplexDetectable (diagonal lam) (C * V) :=
    (isComplexDiagonalizable_isComplexDetectable_iff hV hdiag C).2.mp hdet
  have hthm := theorem_critdeg_diagonal lam (C * V) hdet_diag hle
  have hncp_eq : normalizedCriticalProb A C = normalizedCriticalProb (diagonal lam) (C * V) := by
    rw [← normalizedCriticalProb_conj A C hV_unit, hdiag]
  have hrank_iff : (C * V).rank = 2 ↔ C.rank = 2 := rank_mul_unit_eq_two_iff C hV_unit
  refine ⟨fun hle1 {Q S₀ R} hQ hS₀ hR ↦ ?_, fun hcond {Q S₀ R} hQ hS₀ hR ↦ ?_,
    fun hge1 hnot ↦ ?_⟩
  · rw [(theorem_independent A C hQ hS₀ hR).1, hncp_eq, (hthm.1 hle1).1]
  · have hcond' : ‖lam 1‖ < ‖lam 0‖ ∨ (C * V).rank = 2 := hcond.imp_right hrank_iff.mpr
    have hb := hthm.2.1 hcond'
    have hcap : criticalArrivalProb A C Q S₀ R = normalizedCriticalProb (diagonal lam) (C * V) :=
      (theorem_independent A C hQ hS₀ hR).1.trans hncp_eq
    exact ⟨hcap.trans hb.1, fun hpos ↦ hcap.trans (hb.2.1 hpos)⟩
  · have hnot' : ¬ (‖lam 1‖ < ‖lam 0‖ ∨ (C * V).rank = 2) :=
      fun hc ↦ hnot (hc.imp_right hrank_iff.mp)
    obtain ⟨heq, hCV_rank1, hlam_ne, hform⟩ := hthm.2.2 hge1 hnot'
    have hC_rank1 : C.rank = 1 := by
      have hle2 : C.rank ≤ 2 := by simpa using rank_le_card_width C
      have hne2 : C.rank ≠ 2 := fun h2 ↦ hnot (Or.inr h2)
      have hne0 : C.rank ≠ 0 := fun h0 ↦ by
        rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
        have hC0 : C = 0 := by
          ext r j
          have hv := congrFun (DFunLike.congr_fun h0 (Pi.single j 1)) r
          fin_cases j <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv
        rw [hC0, Matrix.zero_mul, Matrix.rank_zero] at hCV_rank1
        exact one_ne_zero hCV_rank1.symm
      omega
    refine ⟨heq, hC_rank1, hlam_ne, fun {φ} hphase {Q S₀ R} hQ hS₀ hR ↦ ?_⟩
    have hf := hform hphase
    have hcap : criticalArrivalProb A C Q S₀ R = normalizedCriticalProb (diagonal lam) (C * V) :=
      (theorem_independent A C hQ hS₀ hR).1.trans hncp_eq
    exact ⟨hcap.trans hf.1, hcap.trans hf.2.1⟩

/-- **Real second-order critical arrival probability dichotomy**: transfers `theorem_critdeg` to
real detectable systems `(A, C)` (`A ∈ ℝ^{2×2}`, `Q, S₀, R > 0`) complex-diagonalizable via
`V⁻¹ * A.map ofRealHom * V = diagonal lam` (`‖lam 1‖ ≤ ‖lam 0‖`), covering complex-conjugate
eigenvalue pairs directly on real state-space matrices. -/
theorem theorem_critdeg_real {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix m (Fin 2) ℝ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ)
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A.map Complex.ofRealHom * V = diagonal lam)
    (hdet : IsDetectable A C) (hle : ‖lam 1‖ ≤ ‖lam 0‖)
    {Q S₀ : Matrix (Fin 2) (Fin 2) ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    (‖lam 0‖ ≤ 1 → criticalArrivalProb A C Q S₀ R = 0) ∧
    ((‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2) →
      criticalArrivalProb A C Q S₀ R = (if 1 < ‖lam 0‖ then 1 - ‖lam 0‖⁻¹ ^ 2 else 0) ∧
      (0 < ‖lam 0‖ → criticalArrivalProb A C Q S₀ R = max (1 - ‖lam 0‖⁻¹ ^ 2) 0)) ∧
    (1 ≤ ‖lam 0‖ → ¬ (‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2) →
      ‖lam 0‖ = ‖lam 1‖ ∧ C.rank = 1 ∧ lam 0 ≠ lam 1 ∧
      ∀ {φ : ℝ}, lam 0 = lam 1 * Complex.exp (Complex.I * φ) →
        criticalArrivalProb A C Q S₀ R =
          1 - ‖lam 0‖ ^ (-((2 : ℝ) / (1 - modifiedDirichlet (φ / (2 * Real.pi))))) ∧
        criticalArrivalProb A C Q S₀ R =
          max (1 - ‖lam 0‖ ^ (-((2 : ℝ) / (1 - modifiedDirichlet (φ / (2 * Real.pi)))))) 0) := by
  have hthm := theorem_critdeg (A.map Complex.ofRealHom) V lam (C.map Complex.ofRealHom)
    hV hdiag (isDetectable_isComplexDetectable hdet) hle
  have hcap : criticalArrivalProb A C Q S₀ R =
      criticalArrivalProb (A.map Complex.ofRealHom) (C.map Complex.ofRealHom)
        (Q.map Complex.ofRealHom) (S₀.map Complex.ofRealHom) (R.map Complex.ofRealHom) :=
    (criticalArrivalProb_map_ofReal A C hQ.posSemidef hS₀.posSemidef hR).symm
  have hQℂ := posDef_map_ofReal hQ
  have hS₀ℂ := posDef_map_ofReal hS₀
  have hRℂ := posDef_map_ofReal hR
  have hrank_iff := rank_map_ofReal_eq_two_iff C
  refine ⟨fun hle1 ↦ hcap.trans (hthm.1 hle1 hQℂ hS₀ℂ hRℂ),
    fun hcond ↦ ?_, fun hge1 hnot ↦ ?_⟩
  · have hb := hthm.2.1 (hcond.imp_right hrank_iff.mpr) hQℂ hS₀ℂ hRℂ
    exact ⟨hcap.trans hb.1, fun hpos ↦ hcap.trans (hb.2 hpos)⟩
  · have hnot' : ¬ (‖lam 1‖ < ‖lam 0‖ ∨ (C.map Complex.ofRealHom).rank = 2) :=
      fun hc ↦ hnot (hc.imp_right hrank_iff.mp)
    obtain ⟨heq, hCℂ_rank1, hlam_ne, hform⟩ := hthm.2.2 hge1 hnot'
    have hC_rank1 : C.rank = 1 := by
      have hle2 : C.rank ≤ 2 := by simpa using rank_le_card_width C
      have hne2 : C.rank ≠ 2 := fun h2 ↦ hnot (Or.inr h2)
      have hne0 : C.rank ≠ 0 := fun h0 ↦ by
        rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
        have hC0 : C = 0 := by
          ext r j
          have hv := congrFun (DFunLike.congr_fun h0 (Pi.single j 1)) r
          fin_cases j <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv
        rw [hC0, Matrix.map_zero _ (map_zero _), Matrix.rank_zero] at hCℂ_rank1
        exact one_ne_zero hCℂ_rank1.symm
      omega
    refine ⟨heq, hC_rank1, hlam_ne, fun {φ} hphase ↦ ?_⟩
    have hf := hform hphase hQℂ hS₀ℂ hRℂ
    exact ⟨hcap.trans hf.1, hcap.trans hf.2⟩

end SecondOrderMain

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Joint non-vacuity witness for rational-phase second-order degenerate systems**: on the
benchmark unstable degenerate rational-phase system `A = diag(2, -2)`, `C = [1, 1]` (`φ = π`,
`p_num = 1`, `q = 2`), all hypotheses hold simultaneously and `p_c = 15 / 16` (strictly exceeding
Sinopoli's lower bound `1 - |2|^{-2} = 3 / 4`). -/
theorem criticalvaluefordegsystem_witness :
    let lam : Fin 2 → ℂ := ![(2 : ℂ), -2]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    IsComplexDetectable (diagonal lam) C ∧
    1 < ‖lam 0‖ ∧ ‖lam 0‖ = ‖lam 1‖ ∧ C.rank < 2 ∧
    lam 1 = lam 0 * Complex.exp (Complex.I * Real.pi) ∧
    criticalArrivalProb (diagonal lam) C 1 1 1 = 15 / 16 := by
  intro lam C
  have hdetℝ := isDetectable_diagonal_two_negTwo
  have hAmap : (diagonal ![(2 : ℝ), -2]).map Complex.ofRealHom = diagonal lam := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam]
  have hCmap : (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)).map Complex.ofRealHom = C := by
    ext i j; fin_cases i; fin_cases j <;> simp [C]
  have hdet : IsComplexDetectable (diagonal lam) C := by
    rw [← hAmap, ← hCmap]; exact isDetectable_isComplexDetectable hdetℝ
  have hunst : 1 < ‖lam 0‖ := by simp [lam]
  have heq : ‖lam 0‖ = ‖lam 1‖ := by simp [lam, norm_neg]
  have hrank : C.rank < 2 := by
    have h := rank_le_height C; simpa using h.trans_lt (by decide : (1 : ℕ) < 2)
  have hphase : lam 1 = lam 0 * Complex.exp (Complex.I * Real.pi) := by
    simp only [lam, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_comm Complex.I ↑Real.pi, Complex.exp_pi_mul_I]; ring
  have hφ_rat : Real.pi / (2 * Real.pi) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast; field_simp [hpi]
  have hthm := theorem_criticalvaluefordegsystem_diagonal lam C hdet hunst heq hrank
    hphase (by decide : 0 < 1) (by decide : 1 < 2) (by decide : Nat.Coprime 1 2) hφ_rat
    PosDef.one PosDef.one PosDef.one
  refine ⟨hdet, hunst, heq, hrank, hphase, hthm.1.trans ?_⟩
  have h2 : ‖lam 0‖ = 2 := by simp [lam]
  rw [h2]
  have hrpow : (2 : ℝ) ^ (-((2 * ((2 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) - 1))) = 1 / 16 := by
    rw [show -((2 * ((2 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) - 1)) = (-4 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  linarith

/-- **Joint non-vacuity witness for irrational-phase second-order degenerate systems**: on the
unstable degenerate irrational-phase system `A = diag(2, 2 exp(i π √2))`, `C = [1, 1]`
(`φ / (2π) = √2 / 2` irrational), all hypotheses hold simultaneously and `p_c = 3 / 4`. -/
theorem criticalvaluefordegsystem2_witness :
    let φ : ℝ := Real.pi * Real.sqrt 2
    let lam : Fin 2 → ℂ := ![(2 : ℂ), (2 : ℂ) * Complex.exp (Complex.I * φ)]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    IsComplexDetectable (diagonal lam) C ∧
    1 < ‖lam 0‖ ∧ ‖lam 0‖ = ‖lam 1‖ ∧ C.rank < 2 ∧
    Irrational (φ / (2 * Real.pi)) ∧
    criticalArrivalProb (diagonal lam) C 1 1 1 = 3 / 4 := by
  intro φ lam C
  have hirr : Irrational (φ / (2 * Real.pi)) := by
    have heq_div : φ / (2 * Real.pi) = Real.sqrt 2 / 2 := by
      dsimp only [φ]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
    rw [heq_div]
    intro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨2 * q, by push_cast; linarith⟩
  have hlam_ne : lam 0 ≠ lam 1 := fun h ↦ by
    have hexp1 : Complex.exp (Complex.I * φ) = 1 := by
      have hmul : (2 : ℂ) * 1 = (2 : ℂ) * Complex.exp (Complex.I * φ) := by simpa [lam] using h
      exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hmul).symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have him : φ = (k : ℝ) * (2 * Real.pi) := by simpa [mul_assoc] using congrArg Complex.im hk
    have hrat : φ / (2 * Real.pi) = ((k : ℚ) : ℝ) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [him, mul_div_cancel_right₀ _ h2pi]; simp
    exact hirr ⟨k, hrat.symm⟩
  let d : ℂ := lam 0 - lam 1
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hlam_ne
  let L : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦
    if i = 0 then lam 0 ^ 2 / d else -(lam 1 ^ 2 / d)
  have hdet : IsComplexDetectable (diagonal lam) C := by
    have hsq : (diagonal lam - L * C) ^ 2 = 0 := by
      ext i j; rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, L, C, Matrix.of_apply,
          diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero,
          ↓reduceIte, mul_one] <;>
        dsimp only [d] <;> field_simp [hd_ne] <;> ring
    have hpow : ∀ k : ℕ, 2 ≤ k → (diagonal lam - L * C) ^ k = 0 := fun k hk ↦ by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, hsq, Matrix.zero_mul]
    exact ⟨L, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun k hk ↦ (hpow k hk).symm⟩)⟩
  have hunst : 1 < ‖lam 0‖ := by simp [lam]
  have heq : ‖lam 0‖ = ‖lam 1‖ := by
    simp only [lam, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul]
    rw [mul_comm Complex.I ↑φ, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hrank : C.rank < 2 := (rank_le_height C).trans_lt (by decide)
  have hthm := theorem_criticalvaluefordegsystem2_diagonal lam C hdet hunst heq hrank
    rfl hirr PosDef.one PosDef.one PosDef.one
  refine ⟨hdet, hunst, heq, hrank, hirr, hthm.1.trans ?_⟩
  simp [lam]; norm_num

/-- **Joint non-vacuity witness for `theorem_critdeg_real` on a real rotation-dilation system**:
`A = [[0, -2], [2, 0]]`, `C = [[1, 0]]` has complex-conjugate eigenvalues `±2i` (`φ = π`,
`D_M(1/2) = 1/2`), is detectable with positive definite covariances over `ℝ`, and has
`criticalArrivalProb = 15 / 16`. -/
theorem critdeg_real_complexConj_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -2) else (if j = 0 then 2 else 0)
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let V : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else (if j = 0 then -Complex.I else Complex.I)
    let lam : Fin 2 → ℂ := ![2 * Complex.I, -2 * Complex.I]
    IsDetectable A C ∧ IsUnit V.det ∧
    V⁻¹ * A.map Complex.ofRealHom * V = diagonal lam ∧
    criticalArrivalProb A C 1 1 1 = 15 / 16 := by
  intro A C V lam
  have hdetA : IsDetectable A C := by
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 2
    have hnil : IsNilpotent (A - L * C) := ⟨2, by
      ext i j; rw [pow_two]; fin_cases i <;> fin_cases j <;>
        simp [A, C, L, Matrix.mul_apply]⟩
    rw [isDetectable_iff]; exact ⟨L, hnil.isSchurStable⟩
  have hVdet_eq : V.det = 2 * Complex.I := by
    rw [Matrix.det_fin_two]; simp [V]; ring
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (by rw [hVdet_eq]; simp)
  have hAV : A.map Complex.ofRealHom * V = V * diagonal lam := by
    have h2I' : Complex.I * (2 * Complex.I) = -2 := by
      calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, V, lam, Matrix.mul_apply, Fin.sum_univ_two, h2I']
  have hdiag : V⁻¹ * A.map Complex.ofRealHom * V = diagonal lam := by
    rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, nonsing_inv_mul V hV, Matrix.one_mul]
  have hle : ‖lam 1‖ ≤ ‖lam 0‖ := by simp [lam]
  have hthm := theorem_critdeg_real A C V lam hV hdiag hdetA hle PosDef.one PosDef.one PosDef.one
  have hunst : 1 < ‖lam 0‖ := by simp [lam]
  have hnot : ¬ (‖lam 1‖ < ‖lam 0‖ ∨ C.rank = 2) := by
    push Not
    refine ⟨by simp [lam], ?_⟩
    have hle1 : C.rank ≤ 1 := rank_le_height C
    omega
  have hphase : lam 0 = lam 1 * Complex.exp (Complex.I * Real.pi) := by
    simp only [lam, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_comm Complex.I ↑Real.pi, Complex.exp_pi_mul_I]; ring
  have hcap := (hthm.2.2 hunst.le hnot).2.2.2 hphase
  refine ⟨hdetA, hV, hdiag, hcap.1.trans ?_⟩
  have hdm : modifiedDirichlet (Real.pi / (2 * Real.pi)) = 1 / 2 := by
    have hdiv : Real.pi / (2 * Real.pi) = ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; push_cast; field_simp [hpi]
    rw [hdiv, modifiedDirichlet_int_div (by decide) (by decide)]; norm_num
  have hn0 : ‖lam 0‖ = 2 := by simp [lam]
  rw [hn0, hdm]
  have hrpow : (2 : ℝ) ^ (-((2 : ℝ) / (1 - 1 / 2))) = 1 / 16 := by
    rw [show -((2 : ℝ) / (1 - 1 / 2)) = (-4 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  linarith

end NonVacuityWitnesses

/-! ### 4. Section III and Section VI Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- **Counterexample for stable equal-eigenvalue division-by-zero and stable-block degeneracy in
second-order dichotomy**:
1. On the stable detectable diagonal system `A = diag(1/2, 1/2)`, `C = [1, 0]` (`Q = S₀ = R = 1`),
   neither `|\lambda_1| > |\lambda_2|` nor `rank(C) = 2` holds, yet `|\lambda_1| = |\lambda_2| < 1`
   gives `p_c = 0` and `\lambda_1 = \lambda_2` forces `φ = 0` mod `2π`, where `1 - D_M(0) = 0` makes
   the exponent `-2 / (1 - D_M(\varphi / (2\pi)))` degenerate.
2. On the detectable diagonal system `A = diag(2, 1/2)`, `C = [1, 0]` (`Q = S₀ = R = 1`),
   `|\lambda_1| > |\lambda_2|` holds and `p_c = 3 / 4`, yet `{1}` is a degenerate equiblock
   (`¬ IsNonDegenerateSystem`), showing that `|\lambda_1| > |\lambda_2| ∨ rank(C) = 2`
   characterizes non-degeneracy of the *unstable/critically stable* equiblocks rather than full
   system non-degeneracy. -/
theorem critdeg_stable_equal_eig_and_deg_block_counterexample :
    let lam₁ : Fin 2 → ℂ := ![(1 / 2 : ℂ), 1 / 2]
    let lam₂ : Fin 2 → ℂ := ![(2 : ℂ), 1 / 2]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    (IsComplexDetectable (diagonal lam₁) C ∧ ‖lam₁ 1‖ ≤ ‖lam₁ 0‖ ∧
      ¬ (‖lam₁ 1‖ < ‖lam₁ 0‖ ∨ C.rank = 2) ∧ lam₁ 0 = lam₁ 1 * Complex.exp (Complex.I * 0) ∧
      1 - modifiedDirichlet ((0 : ℝ) / (2 * Real.pi)) = 0 ∧
      criticalArrivalProb (diagonal lam₁) C 1 1 1 = 0) ∧
    (IsComplexDetectable (diagonal lam₂) C ∧ ‖lam₂ 1‖ < ‖lam₂ 0‖ ∧
      IsUnstableCritNonDegenerateSystem lam₂ C ∧ ¬ IsNonDegenerateSystem lam₂ C ∧
      criticalArrivalProb (diagonal lam₂) C 1 1 1 = 3 / 4) := by
  intro lam₁ lam₂ C
  have hrank_le1 : C.rank ≤ 1 := rank_le_height C
  have hdet₁ : IsComplexDetectable (diagonal lam₁) C := by
    rw [isComplexDetectable_iff_forall_mem_spectrum]
    refine ⟨0, fun μ hμ ↦ ?_⟩
    rw [Matrix.zero_mul, sub_zero, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det] at hμ
    have hdet_eq : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - diagonal lam₁).det =
        (μ - 1 / 2) * (μ - 1 / 2) := by
      rw [Matrix.det_fin_two]; simp [lam₁]
    have h0 : (μ - 1 / 2) * (μ - 1 / 2) = 0 := by
      by_contra hne; exact hμ (isUnit_iff_ne_zero.mpr (hdet_eq ▸ hne))
    rcases mul_eq_zero.mp h0 with h | h <;> (rw [sub_eq_zero.mp h]; norm_num)
  have hthm₁ := theorem_critdeg_diagonal lam₁ C hdet₁ (by simp [lam₁])
  have hcap₁ : criticalArrivalProb (diagonal lam₁) C 1 1 1 = 0 :=
    (hthm₁.1 (by norm_num [lam₁])).2 PosDef.one PosDef.one PosDef.one
  have hdet₂ : IsComplexDetectable (diagonal lam₂) C := by
    let L : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 2 else 0
    rw [isComplexDetectable_iff_forall_mem_spectrum]
    refine ⟨L, fun μ hμ ↦ ?_⟩
    have hsub : diagonal lam₂ - L * C = diagonal ![(0 : ℂ), 1 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lam₂, L, C, Matrix.mul_apply]
    rw [hsub, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det] at hμ
    have hdet_eq : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - diagonal ![(0 : ℂ), 1 / 2]).det =
        μ * (μ - 1 / 2) := by
      rw [Matrix.det_fin_two]; simp
    have h0 : μ * (μ - 1 / 2) = 0 := by
      by_contra hne; exact hμ (isUnit_iff_ne_zero.mpr (hdet_eq ▸ hne))
    rcases mul_eq_zero.mp h0 with rfl | h
    · norm_num
    · rw [sub_eq_zero.mp h]; norm_num
  have hlt₂ : ‖lam₂ 1‖ < ‖lam₂ 0‖ := by norm_num [lam₂]
  have huc₂ : IsUnstableCritNonDegenerateSystem lam₂ C :=
    (isUnstableCritNonDegenerateSystem_fin2_iff_gen hdet₂ hlt₂.le).mpr (Or.inr (Or.inl hlt₂))
  have hnot_nd₂ : ¬ IsNonDegenerateSystem lam₂ C := by
    rw [isNonDegenerateSystem_iff]; intro h
    have heq1 : IsEquiblock lam₂ ({1} : Finset (Fin 2)) := by
      rw [isEquiblock_iff]; intro i hi j hj
      rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]
    have hobs1 := h {1} heq1
    rw [isOneStepObservable_iff] at hobs1
    have h0 : blockObs C {1} *ᵥ (fun _ ↦ (1 : ℂ)) = blockObs C {1} *ᵥ (fun _ ↦ 0) := by
      ext r; fin_cases r; simp [Matrix.mulVec, dotProduct, blockObs_apply, C]
    exact one_ne_zero (congrFun (hobs1 h0) ⟨1, Finset.mem_singleton_self 1⟩)
  have hthm₂ := theorem_critdeg_diagonal lam₂ C hdet₂ hlt₂.le
  have hcap₂ : criticalArrivalProb (diagonal lam₂) C 1 1 1 = 3 / 4 := by
    rw [(hthm₂.2.1 (Or.inl hlt₂)).2.2 PosDef.one PosDef.one PosDef.one]
    norm_num [lam₂]
  refine ⟨⟨hdet₁, by simp [lam₁], ?_, by simp [lam₁], by simp, hcap₁⟩,
    ⟨hdet₂, hlt₂, huc₂, hnot_nd₂, hcap₂⟩⟩
  push Not; exact ⟨by simp [lam₁], by omega⟩

/-- **Counterexample for missing exponent parentheses in rational-phase degenerate threshold**:
`1 - |\lambda_1|^{-2q/q-1}` differs from `1 - |\lambda_1|^{-2q/(q-1)}`; on the detectable unstable
degenerate system `A = diag(2, -2)`, `C = [1, 1]` (`q = 2`), unparenthesized `-2q/q - 1 = -3`
yields `7 / 8` whereas `criticalArrivalProb = 15 / 16`. -/
theorem criticalvaluefordegsystem_missing_parens_counterexample :
    let lam : Fin 2 → ℂ := ![(2 : ℂ), -2]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let q : ℝ := 2
    IsComplexDetectable (diagonal lam) C ∧ 1 < ‖lam 0‖ ∧ ‖lam 0‖ = ‖lam 1‖ ∧ C.rank < 2 ∧
    criticalArrivalProb (diagonal lam) C 1 1 1 = 15 / 16 ∧
    1 - ‖lam 0‖ ^ ((-2 * q) / q - 1) = 7 / 8 ∧
    criticalArrivalProb (diagonal lam) C 1 1 1 ≠ 1 - ‖lam 0‖ ^ ((-2 * q) / q - 1) := by
  intro lam C q
  obtain ⟨hdet, hunst, heq, hrank, _, hcap⟩ := criticalvaluefordegsystem_witness
  have hwrong : 1 - ‖lam 0‖ ^ ((-2 * q) / q - 1) = 7 / 8 := by
    have hn : ‖lam 0‖ = 2 := by simp [lam]
    rw [hn, show (-2 * q) / q - 1 = (-3 : ℝ) by norm_num [q], Real.rpow_neg (by norm_num),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  exact ⟨hdet, hunst, heq, hrank, hcap, hwrong, by rw [hcap, hwrong]; norm_num⟩

/-- **Counterexample for real-entry `C^H C = [[a^2, ab], [ab, b^2]]` assumption**: for the real
detectable rotation-dilation system `A = [[0, -2], [2, 0]]`, `C = [1, 1]` diagonalized by
`V = [[1, 1], [-i, i]]`, the transformed observation matrix `C̃ = C * V` has
`(C̃ᴴ * C̃) 0 1 = 2i` (`Im ≠ 0`), so no real scalars `a, b : ℝ` satisfy `(C̃ᴴ * C̃) 0 1 = a * b`;
complex diagonal congruence `degenerate_fin2_gram_congruence` resolves this cleanly. -/
theorem degenerate_real_system_complex_gram_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -2) else (if j = 0 then 2 else 0)
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let V : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else (if j = 0 then -Complex.I else Complex.I)
    let lam : Fin 2 → ℂ := ![2 * Complex.I, -2 * Complex.I]
    let Ctilde : Matrix (Fin 1) (Fin 2) ℂ := C.map Complex.ofRealHom * V
    IsDetectable A C ∧ IsUnit V.det ∧
    V⁻¹ * A.map Complex.ofRealHom * V = diagonal lam ∧
    Ctilde.rank = 1 ∧
    (Ctildeᴴ * Ctilde) 0 1 = 2 * Complex.I ∧
    ¬ ∃ a b : ℝ, (Ctildeᴴ * Ctilde) 0 1 = ((a * b : ℝ) : ℂ) := by
  intro A C V lam Ctilde
  have hdetA : IsDetectable A C := by
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 1
    have hnil : IsNilpotent (A - L * C) := ⟨2, by
      ext i j; rw [pow_two]; fin_cases i <;> fin_cases j <;>
        simp [A, C, L, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
    rw [isDetectable_iff]; exact ⟨L, hnil.isSchurStable⟩
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (by rw [Matrix.det_fin_two]; simp [V])
  have hAV : A.map Complex.ofRealHom * V = V * diagonal lam := by
    have h2I' : Complex.I * (2 * Complex.I) = -2 := by
      calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, V, lam, Matrix.mul_apply, Fin.sum_univ_two, h2I']
  have hdiag : V⁻¹ * A.map Complex.ofRealHom * V = diagonal lam := by
    rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, nonsing_inv_mul V hV, Matrix.one_mul]
  have hdet_diag : IsComplexDetectable (diagonal lam) Ctilde :=
    (isComplexDiagonalizable_isComplexDetectable_iff hV hdiag (C.map Complex.ofRealHom)).2.mp
      (isDetectable_isComplexDetectable hdetA)
  have hrank_lt2 : Ctilde.rank < 2 := (rank_le_height Ctilde).trans_lt (by decide)
  have hrank1 : Ctilde.rank = 1 :=
    (degenerate_fin2_gram_congruence hdet_diag (by simp [lam]) (by simp [lam]) hrank_lt2).2.1
  have h01 : (Ctildeᴴ * Ctilde) 0 1 = 2 * Complex.I := by
    suffices (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I by
      simpa [Ctilde, C, V, Matrix.mul_apply, Fin.sum_univ_two, RCLike.star_def] using this
    calc (1 + Complex.I) * (1 + Complex.I)
        = 1 + 2 * Complex.I + Complex.I * Complex.I := by ring
      _ = 2 * Complex.I := by rw [Complex.I_mul_I]; ring
  refine ⟨hdetA, hV, hdiag, hrank1, h01, ?_⟩
  rintro ⟨a, b, hab⟩
  have him := congrArg Complex.im (h01.symm.trans hab)
  simp at him

/-- **Counterexample for omitted `(2 - z^{i-j} - z^{j-i})` factor in phase-Gramian determinant**:
on `r = 2`, `z = -1` (`q = 2`) and `γ = fun _ ↦ true`, `Re(det(phaseGramian 2 (-1) γ)) = 16 / 225`
whereas the unweighted active-pair sum equals `4 / 225`. -/
theorem boundfordet1_missing_factor_counterexample :
    let r : ℝ := 2
    let z : ℂ := -1
    let γ : ℕ → Bool := fun _ ↦ true
    let unweighted : ℝ :=
      ∑' i : ℕ, ∑' j : ℕ,
        if i < j ∧ ¬ 2 ∣ (j - i) then (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0
    Complex.re (phaseGramian r z γ).det = 16 / 225 ∧
    unweighted = 4 / 225 ∧
    Complex.re (phaseGramian r z γ).det ≠ unweighted := by
  intro r z γ unweighted
  have hr : 1 < r := by norm_num [r]
  have hz : ‖z‖ = 1 := by simp [z]
  obtain ⟨h00, h11, h10, h01⟩ := phaseGramian_entries hr hz γ
  have hS0 : (∑' i : ℕ, (r ^ (2 * (i + 1)))⁻¹) = 1 / 3 := by
    have hterm : ∀ i : ℕ, (r ^ (2 * (i + 1)))⁻¹ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i := fun i ↦ by
      dsimp only [r]; rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ', mul_inv, ← inv_pow]
      norm_num
    simp_rw [hterm, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hS1 : (∑' i : ℕ, (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) * z ^ (i + 1)) = (-1 / 5 : ℂ) := by
    have hterm : ∀ i : ℕ, (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) * z ^ (i + 1) =
        (-1 / 4 : ℂ) * (-1 / 4 : ℂ) ^ i := fun i ↦ by
      dsimp only [r, z]; push_cast
      rw [pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num, pow_succ' (4 : ℂ) i, pow_succ' (-1 : ℂ) i,
        mul_inv, ← inv_pow]
      have hp : (4 : ℂ)⁻¹ ^ i * (-1 : ℂ) ^ i = (-1 / 4 : ℂ) ^ i := by
        rw [← mul_pow]; congr 1; norm_num
      calc (4⁻¹ * 4⁻¹ ^ i) * ((-1 : ℂ) * (-1 : ℂ) ^ i)
          = (-1 / 4 : ℂ) * (4⁻¹ ^ i * (-1 : ℂ) ^ i) := by ring
        _ = (-1 / 4 : ℂ) * (-1 / 4 : ℂ) ^ i := by rw [hp]
    simp_rw [hterm, tsum_mul_left]
    rw [tsum_geometric_of_norm_lt_one (show ‖(-1 / 4 : ℂ)‖ < 1 by norm_num)]
    norm_num
  have hdet_val : Complex.re (phaseGramian r z γ).det = 16 / 225 := by
    rw [Matrix.det_fin_two, h00, h11, h01, h10]
    simp only [γ, ↓reduceIte, hS0, hS1, RCLike.star_def]
    norm_num
  have hfactor : ∀ i j : ℕ,
      (if i < j ∧ γ i = true ∧ γ j = true then
        (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ * (2 - 2 * Complex.re (z ^ (j - i)))
      else 0) =
      4 * (if i < j ∧ ¬ 2 ∣ (j - i) then (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0) :=
    fun i j ↦ by
      simp only [γ, and_self, and_true]
      by_cases hij : i < j
      · by_cases hd : 2 ∣ (j - i)
        · have hzpow : z ^ (j - i) = 1 := by
            obtain ⟨k, hk⟩ := hd; rw [hk, pow_mul]; norm_num [z]
          simp only [hij, hd, not_true_eq_false, and_false, ↓reduceIte, hzpow, Complex.one_re]
          ring
        · have hmod : (j - i) % 2 = 1 := by omega
          have hzpow : z ^ (j - i) = -1 := by
            rw [← Nat.div_add_mod (j - i) 2, hmod, pow_add, pow_mul]; norm_num [z]
          simp only [hij, hd, not_false_eq_true, and_self, ↓reduceIte, hzpow]
          norm_num; ring
      · simp [hij]
  have hrel : Complex.re (phaseGramian r z γ).det = 4 * unweighted := by
    rw [re_det_phaseGramian hr hz γ]
    simp_rw [hfactor, tsum_mul_left]
    rfl
  have hunw : unweighted = 4 / 225 := by linarith
  exact ⟨hdet_val, hunw, by linarith⟩

/-- **Counterexample for first-hit geometric-series exponent**: since `P(\tau_1 = i) =
(1 - p)^{i - 1} p` (`i ≥ 1`), `\mathbb{E}[\lambda^{2\tau_1}] = \sum_{i=1}^\infty p (1 - p)^{i - 1}
\lambda^{2i}`; for `\lambda = 2` (`w = 4`) and `p = 7 / 8`, the true expectation is `7` while
`\sum_{i=1}^\infty p (1 - p)^i \lambda^{2i}` gives `7 / 8`. -/
theorem firstHit_wrong_geom_exponent_counterexample :
    let p : ℝ := 7 / 8
    let w : ℝ := 4
    (∫⁻ γ : ℕ → Bool, ENNReal.ofReal (w ^ (firstHit γ + 1))
      ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)))).toReal = 7 ∧
    (∑' a : ℕ, p * (1 - p) ^ (a + 1) * w ^ (a + 1)) = 7 / 8 ∧
    (∫⁻ γ : ℕ → Bool, ENNReal.ofReal (w ^ (firstHit γ + 1))
      ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)))).toReal ≠
      ∑' a : ℕ, p * (1 - p) ^ (a + 1) * w ^ (a + 1) := by
  intro p w
  have hp : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num [p], by norm_num [p]⟩
  have hlint := lintegral_pow_firstHit hp (by norm_num [w] : (0 : ℝ) ≤ w)
  have hval_enn : ∫⁻ γ : ℕ → Bool, ENNReal.ofReal (w ^ (firstHit γ + 1))
      ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) = ENNReal.ofReal 7 := by
    rw [hlint]
    have h1 : p * w = 7 / 2 := by norm_num [p, w]
    have h2 : (1 - p) * w = 1 / 2 := by norm_num [p, w]
    rw [h1, h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have htrue : (∫⁻ γ : ℕ → Bool, ENNReal.ofReal (w ^ (firstHit γ + 1))
      ∂(Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)))).toReal = 7 := by
    rw [hval_enn, ENNReal.toReal_ofReal (by norm_num)]
  have hwrong : (∑' a : ℕ, p * (1 - p) ^ (a + 1) * w ^ (a + 1)) = 7 / 8 := by
    have hterm : ∀ a : ℕ, p * (1 - p) ^ (a + 1) * w ^ (a + 1) =
        (7 / 16 : ℝ) * (1 / 2 : ℝ) ^ a := fun a ↦ by
      dsimp only [p, w]
      rw [show (1 : ℝ) - 7 / 8 = 1 / 8 by norm_num, pow_succ', pow_succ']
      have hp2 : (1 / 8 : ℝ) ^ a * (4 : ℝ) ^ a = (1 / 2 : ℝ) ^ a := by
        rw [← mul_pow]; norm_num
      calc 7 / 8 * ((1 / 8 : ℝ) * (1 / 8) ^ a) * (4 * 4 ^ a)
          = (7 / 16 : ℝ) * ((1 / 8 : ℝ) ^ a * 4 ^ a) := by ring
        _ = (7 / 16 : ℝ) * (1 / 2 : ℝ) ^ a := by rw [hp2]
    simp_rw [hterm, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact ⟨htrue, hwrong, by rw [htrue, hwrong]; norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_1005_2442
