module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Gelsleichter Probst Curtarelli,
   Stephan Paul, and Anderson Wedderhoff Spengler, "Direction-of-Arrival and Noise Covariance
   Matrix joint estimation for beamforming", arXiv:2511.10639 (v1),
   https://arxiv.org/abs/2511.10639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_10639.ActiveSetAnalysis

/-!
# General Constrained Variance Minimization Across All Frequency Bins

Formalizes global orthant-constrained single-bin and broadband variance estimation without
requiring full-rank positive definiteness of `gramMatrix` (resolving singular frequency bins such
as the DC bin `k = 0` where all steering outer products and `sphericalIsotropicCov` collapse to the
all-ones matrix), for Curtarelli, Paul, and Spengler, *"Direction-of-Arrival and Noise Covariance
Matrix joint estimation for beamforming"* (`arXiv:2511.10639v1`), proved under standard Lean
axioms:

1. **Feasible linearly independent active-set family**: `validActiveSets`, collecting those subsets
   `C : Finset SourceTag` (among all `2^4 = 16` subsets) whose inactive principal Gram submatrix on
   `Cᶜ` is strictly positive definite and whose reduced solution `activeSetSolve ... C` is
   coordinatewise nonnegative, always inhabited by `Finset.univ` (`activeSetSolve ... univ = 0`).
2. **Unconditional single-bin global optimality**: `generalConstrainedVariances`, proved via strong
   induction on support cardinality (combining Carathéodory nullspace reduction on singular
   submatrices with convex boundary-hit interpolation toward `activeSetSolve` on nonsingular
   submatrices) to globally minimize `freqCost` over `{τ : SourceTag → ℝ | ∀ z, 0 ≤ τ z}` with zero
   rank or positive-definiteness assumptions (`isMinOn_nonneg_generalConstrainedVariances`), while
   agreeing identically with `constrainedVariances` whenever `gramMatrix` is positive definite
   (`generalConstrainedVariances_eq_constrainedVariances`).
3. **Broadband binwise optimality**: `broadbandCost_generalConstrainedVariances_le`, minimizing
   `broadbandCost` over all nonnegative `Fin K → SourceTag → ℝ` across all `K` bins (including DC).

## Main declarations

- `Papers.arxiv_2511_10639.validActiveSets`,
  `Papers.arxiv_2511_10639.univ_mem_validActiveSets`,
  `Papers.arxiv_2511_10639.validActiveSets_nonempty`.
- `Papers.arxiv_2511_10639.generalConstrainedVariances`,
  `Papers.arxiv_2511_10639.isMinOn_nonneg_generalConstrainedVariances`,
  `Papers.arxiv_2511_10639.generalConstrainedVariances_eq_constrainedVariances`,
  `Papers.arxiv_2511_10639.broadbandCost_generalConstrainedVariances_le`.

## Source correspondence

- `parts/3.DoaEstimation.tex` (`arXiv:2511.10639v1`): broadband Frobenius cost decoupling across
  frequency bins (`\label{eq:sec3:cost_function_broadband}`, lines 32–35) and `2^4 = 16` active-set
  bound with fallback all-zero candidate (lines 123–125).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for active-set and Theorem 1–2 notes.
-/

public section

open Complex Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2511_10639

/-- Finite family of active constraint subsets `C : Finset SourceTag` whose inactive principal Gram
submatrix on `Cᶜ` is strictly positive definite and whose reduced solution `activeSetSolve` is
nonnegative on all four coordinates. -/
noncomputable def validActiveSets {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    Finset (Finset SourceTag) := by
  classical
  exact Finset.univ.filter fun C : Finset SourceTag ↦
    ((gramMatrix barRx barRp barRγ barRv).submatrix
      (↑· : ↥Cᶜ → SourceTag) (↑· : ↥Cᶜ → SourceTag)).PosDef ∧
    ∀ z, 0 ≤ activeSetSolve Ry barRx barRp barRγ barRv ε C z

theorem mem_validActiveSets_iff {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ} {ε : ℝ}
    {C : Finset SourceTag} :
    C ∈ validActiveSets Ry barRx barRp barRγ barRv ε ↔
      ((gramMatrix barRx barRp barRγ barRv).submatrix
        (↑· : ↥Cᶜ → SourceTag) (↑· : ↥Cᶜ → SourceTag)).PosDef ∧
      ∀ z, 0 ≤ activeSetSolve Ry barRx barRp barRγ barRv ε C z := by
  classical
  simp [validActiveSets]

/-- The all-active subset `Finset.univ` (giving the fallback zero variance vector `0`) always
belongs to `validActiveSets`, regardless of whether `gramMatrix` is singular. -/
theorem univ_mem_validActiveSets {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    Finset.univ ∈ validActiveSets Ry barRx barRp barRγ barRv ε := by
  rw [mem_validActiveSets_iff]
  refine ⟨?_, fun z ↦ by simp [activeSetSolve_univ]⟩
  have hherm : ((gramMatrix barRx barRp barRγ barRv).submatrix
      (↑· : ↥(Finset.univ : Finset SourceTag)ᶜ → SourceTag)
      (↑· : ↥(Finset.univ : Finset SourceTag)ᶜ → SourceTag)).IsHermitian := by
    ext i j
    exact False.elim (Finset.notMem_empty i.1 (by simpa using i.2))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  exact False.elim (hx (funext fun i ↦ False.elim (Finset.notMem_empty i.1 (by simpa using i.2))))

/-- `validActiveSets` is nonempty for all covariance inputs and regularization parameters. -/
theorem validActiveSets_nonempty {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    (validActiveSets Ry barRx barRp barRγ barRv ε).Nonempty :=
  ⟨Finset.univ, univ_mem_validActiveSets Ry barRx barRp barRγ barRv ε⟩

private lemma freqCost_activeSetSolve_add_eq {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    {C : Finset SourceTag}
    (hPD : ((gramMatrix barRx barRp barRγ barRv).submatrix
      (↑· : ↥Cᶜ → SourceTag) (↑· : ↥Cᶜ → SourceTag)).PosDef)
    {h : SourceTag → ℝ} (hh : ∀ z ∈ C, h z = 0) :
    freqCost Ry barRx barRp barRγ barRv ε
        (activeSetSolve Ry barRx barRp barRγ barRv ε C + h) =
      freqCost Ry barRx barRp barRγ barRv ε (activeSetSolve Ry barRx barRp barRγ barRv ε C) +
        (1 / 2 : ℝ) * (h ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ h)) := by
  have horth : h ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ
      activeSetSolve Ry barRx barRp barRγ barRv ε C -
        gramRhs Ry barRx barRp barRγ barRv ε) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ C
    · simp [hh z hz]
    · have hnorm := gramMatrix_mulVec_activeSetSolve_eq_of_submatrix_posDef Ry hPD ε hz
      simp [Pi.sub_apply, hnorm]
  rw [freqCost_add_eq, horth, add_zero]

private lemma exists_null_dir_of_not_posDef_submatrix {M : ℕ}
    (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) {C : Finset SourceTag}
    (hnot : ¬ ((gramMatrix barRx barRp barRγ barRv).submatrix
      (↑· : ↥Cᶜ → SourceTag) (↑· : ↥Cᶜ → SourceTag)).PosDef) :
    ∃ d : SourceTag → ℝ,
      (∀ z ∈ C, d z = 0) ∧
      (∃ z ∈ Cᶜ, 0 < d z) ∧
      ∑ z : SourceTag, (d z : ℂ) • sourceMatrices barRx barRp barRγ barRv z = 0 := by
  let A := gramMatrix barRx barRp barRγ barRv
  let A_II := A.submatrix (↑· : ↥Cᶜ → SourceTag) (↑· : ↥Cᶜ → SourceTag)
  have hherm : A_II.IsHermitian := by
    ext i j
    simp [A_II, A, gramMatrix_apply, entryInner_symm]
  have hex : ∃ u₀ : ↥Cᶜ → ℝ, u₀ ≠ 0 ∧ star u₀ ⬝ᵥ (A_II *ᵥ u₀) ≤ 0 := by
    by_contra h
    push Not at h
    exact hnot (Matrix.PosDef.of_dotProduct_mulVec_pos hherm h)
  obtain ⟨u₀, hu₀_ne, hu₀_le⟩ := hex
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ↥Cᶜ, u₀ i₀ ≠ 0 := Function.ne_iff.mp hu₀_ne
  let u : ↥Cᶜ → ℝ := if 0 < u₀ i₀ then u₀ else -u₀
  have hu_pos : 0 < u i₀ := by
    by_cases hpos : 0 < u₀ i₀
    · simp [u, hpos]
    · have hlt : u₀ i₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hi₀
      simp [u, hpos]
      linarith
  have hu_quad_le : u ⬝ᵥ (A_II *ᵥ u) ≤ 0 := by
    by_cases hpos : 0 < u₀ i₀
    · simpa [u, hpos] using hu₀_le
    · simpa [u, hpos, mulVec_neg, dotProduct_neg, neg_dotProduct] using hu₀_le
  let d : SourceTag → ℝ := fun z ↦ if hz : z ∈ Cᶜ then u ⟨z, hz⟩ else 0
  have hdC : ∀ z ∈ C, d z = 0 := fun z hz ↦ by
    simp only [d, Finset.notMem_compl.mpr hz, ↓reduceDIte]
  have hdCc : ∀ j : ↥Cᶜ, d j.1 = u j := fun j ↦ by
    simp only [d, j.2, ↓reduceDIte]
  have hd_pos : ∃ z ∈ Cᶜ, 0 < d z := ⟨i₀.1, i₀.2, (hdCc i₀).symm ▸ hu_pos⟩
  have hquad_eq : d ⬝ᵥ (A *ᵥ d) = u ⬝ᵥ (A_II *ᵥ u) := by
    have hrow : ∀ i : ↥Cᶜ, (A *ᵥ d) i.1 = (A_II *ᵥ u) i := fun i ↦ by
      rw [mulVec, dotProduct, ← Finset.sum_add_sum_compl C]
      have h0 : ∑ j ∈ C, A i.1 j * d j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hdC j hj, mul_zero]
      rw [h0, zero_add, ← Finset.sum_coe_sort Cᶜ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hdCc j]; rfl
    rw [dotProduct, ← Finset.sum_add_sum_compl C]
    have h0 : ∑ i ∈ C, d i * (A *ᵥ d) i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hdC i hi, zero_mul]
    rw [h0, zero_add, ← Finset.sum_coe_sort Cᶜ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdCc i, hrow i]
  have hd_nonneg : 0 ≤ d ⬝ᵥ (A *ᵥ d) := by
    rw [dotProduct_mulVec_gramMatrix_eq]; positivity
  have hd_zero : d ⬝ᵥ (A *ᵥ d) = 0 := le_antisymm (hquad_eq ▸ hu_quad_le) hd_nonneg
  have hnorm_sq :
      2 * ‖∑ z : SourceTag, (d z : ℂ) • sourceMatrices barRx barRp barRγ barRv z‖ ^ 2 = 0 := by
    rw [← dotProduct_mulVec_gramMatrix_eq]; exact hd_zero
  have hsum_zero : ∑ z : SourceTag, (d z : ℂ) • sourceMatrices barRx barRp barRγ barRv z = 0 := by
    have hn0 : ‖∑ z : SourceTag, (d z : ℂ) • sourceMatrices barRx barRp barRγ barRv z‖ = 0 := by
      nlinarith [norm_nonneg
        (∑ z : SourceTag, (d z : ℂ) • sourceMatrices barRx barRp barRγ barRv z)]
    exact norm_eq_zero.mp hn0
  exact ⟨d, hdC, hd_pos, hsum_zero⟩

private lemma exists_validActiveSets_freqCost_le_aux {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    ∀ n : ℕ, ∀ τ : SourceTag → ℝ,
      (Finset.univ.filter (fun z : SourceTag ↦ τ z ≠ 0)).card ≤ n →
      (∀ z, 0 ≤ τ z) →
      ∃ C ∈ validActiveSets Ry barRx barRp barRγ barRv ε,
        freqCost Ry barRx barRp barRγ barRv ε (activeSetSolve Ry barRx barRp barRγ barRv ε C) ≤
          freqCost Ry barRx barRp barRγ barRv ε τ
  | 0, τ, hcard, _ => by
      have hsupp : Finset.univ.filter (fun z : SourceTag ↦ τ z ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hτ0 : τ = 0 := by
        ext z
        by_contra hz
        have hmem : z ∈ (∅ : Finset SourceTag) :=
          hsupp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
        exact Finset.notMem_empty z hmem
      refine ⟨Finset.univ, univ_mem_validActiveSets Ry barRx barRp barRγ barRv ε, ?_⟩
      rw [activeSetSolve_univ, hτ0]
  | n + 1, τ, hcard, hτ => by
      set S : Finset SourceTag := Finset.univ.filter (fun z : SourceTag ↦ τ z ≠ 0)
      by_cases hle : S.card ≤ n
      · exact exists_validActiveSets_freqCost_le_aux Ry barRx barRp barRγ barRv ε n τ hle hτ
      have hcard_eq : S.card = n + 1 := by omega
      classical
      let C : Finset SourceTag := Sᶜ
      have hτC : ∀ z ∈ C, τ z = 0 := fun z hz ↦ by
        have hnotS : z ∉ S := by simpa [C] using hz
        by_contra hne
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)
      have hτS_pos : ∀ z ∈ S, 0 < τ z := fun z hz ↦
        lt_of_le_of_ne (hτ z) ((Finset.mem_filter.mp hz).2).symm
      by_cases hPD : ((gramMatrix barRx barRp barRγ barRv).submatrix
          (↑· : ↥Cᶜ → SourceTag) (↑· : ↥Cᶜ → SourceTag)).PosDef
      · let sol := activeSetSolve Ry barRx barRp barRγ barRv ε C
        by_cases hfeas : ∀ z, 0 ≤ sol z
        · refine ⟨C, mem_validActiveSets_iff.mpr ⟨hPD, hfeas⟩, ?_⟩
          have hh : ∀ z ∈ C, (τ - sol) z = 0 := fun z hz ↦ by
            simp [sol, hτC z hz, activeSetSolve_eq_zero_of_mem Ry barRx barRp barRγ barRv ε hz]
          have heq : sol + (τ - sol) = τ := add_sub_cancel sol τ
          have hexp := freqCost_activeSetSolve_add_eq Ry barRx barRp barRγ barRv ε hPD hh
          rw [heq] at hexp
          have hpsd : 0 ≤ (τ - sol) ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ (τ - sol)) := by
            rw [dotProduct_mulVec_gramMatrix_eq]; positivity
          linarith
        · push Not at hfeas
          obtain ⟨z₀, hz₀_neg⟩ := hfeas
          let Q : Finset SourceTag := Finset.univ.filter fun z ↦ sol z < 0
          have hQ_ne : Q.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀_neg⟩⟩
          have hQ_sub : ∀ z ∈ Q, z ∈ S := fun z hz ↦ by
            have hlt : sol z < 0 := (Finset.mem_filter.mp hz).2
            by_contra hnotS
            have hzC : z ∈ C := Finset.mem_compl.mpr hnotS
            have h0 : sol z = 0 := activeSetSolve_eq_zero_of_mem Ry barRx barRp barRγ barRv ε hzC
            linarith
          obtain ⟨zstar, hzstar_Q, hzstar_min⟩ :=
            Finset.exists_min_image Q (fun z ↦ τ z / (τ z - sol z)) hQ_ne
          have hzstar_S : zstar ∈ S := hQ_sub zstar hzstar_Q
          have hτ_pos : 0 < τ zstar := hτS_pos zstar hzstar_S
          have hsol_neg : sol zstar < 0 := (Finset.mem_filter.mp hzstar_Q).2
          have hden_pos : 0 < τ zstar - sol zstar := by linarith
          set α : ℝ := τ zstar / (τ zstar - sol zstar)
          have hα_pos : 0 < α := div_pos hτ_pos hden_pos
          have hα_lt_one : α < 1 := (div_lt_one hden_pos).mpr (by linarith)
          let τ' : SourceTag → ℝ := sol + (1 - α) • (τ - sol)
          have hτ'_eq : ∀ z, τ' z = (1 - α) * τ z + α * sol z := fun z ↦ by
            simp only [τ', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          have hτ'_nn : ∀ z, 0 ≤ τ' z := fun z ↦ by
            rw [hτ'_eq z]
            by_cases hneg : sol z < 0
            · have hzQ : z ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hneg⟩
              have hdenz : 0 < τ z - sol z := by linarith [hτ z]
              have hle_div : α ≤ τ z / (τ z - sol z) := hzstar_min z hzQ
              have hmul : α * (τ z - sol z) ≤ τ z := (le_div_iff₀ hdenz).mp hle_div
              linarith
            · have hsol_nn : 0 ≤ sol z := le_of_not_gt hneg
              nlinarith [hτ z]
          have hsupp_ssub : (Finset.univ.filter (fun z : SourceTag ↦ τ' z ≠ 0)) ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
            · by_contra hnotS
              have hzC : z ∈ C := Finset.mem_compl.mpr hnotS
              have hsol0 : sol z = 0 :=
                activeSetSolve_eq_zero_of_mem Ry barRx barRp barRγ barRv ε hzC
              have h0 : τ' z = 0 := by
                rw [hτ'_eq z, hτC z hzC, hsol0]
                ring
              exact (Finset.mem_filter.mp hz).2 h0
            · have hz_zero : τ' zstar = 0 := by
                rw [hτ'_eq zstar]
                have hmul : α * (τ zstar - sol zstar) = τ zstar := div_mul_cancel₀ _ hden_pos.ne'
                linarith
              have hmem : zstar ∈ Finset.univ.filter (fun z : SourceTag ↦ τ' z ≠ 0) :=
                heq ▸ hzstar_S
              exact (Finset.mem_filter.mp hmem).2 hz_zero
          have hcard' : (Finset.univ.filter fun z ↦ τ' z ≠ 0).card ≤ n := by
            have hlt := Finset.card_lt_card hsupp_ssub
            omega
          have hcost_le : freqCost Ry barRx barRp barRγ barRv ε τ' ≤
              freqCost Ry barRx barRp barRγ barRv ε τ := by
            have hh : ∀ z ∈ C, (τ - sol) z = 0 := fun z hz ↦ by
              simp [sol, hτC z hz, activeSetSolve_eq_zero_of_mem Ry barRx barRp barRγ barRv ε hz]
            have hh' : ∀ z ∈ C, ((1 - α) • (τ - sol)) z = 0 := fun z hz ↦ by
              simp [hh z hz]
            have hexp1 := freqCost_activeSetSolve_add_eq Ry barRx barRp barRγ barRv ε hPD hh
            rw [show sol + (τ - sol) = τ from add_sub_cancel sol τ] at hexp1
            have hexp2 := freqCost_activeSetSolve_add_eq Ry barRx barRp barRγ barRv ε hPD hh'
            have hq_smul : ((1 - α) • (τ - sol)) ⬝ᵥ
                (gramMatrix barRx barRp barRγ barRv *ᵥ ((1 - α) • (τ - sol))) =
                (1 - α) ^ 2 * ((τ - sol) ⬝ᵥ
                  (gramMatrix barRx barRp barRγ barRv *ᵥ (τ - sol))) := by
              rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
              ring
            have hpsd : 0 ≤ (τ - sol) ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ (τ - sol)) := by
              rw [dotProduct_mulVec_gramMatrix_eq]; positivity
            have hsq_le : (1 - α) ^ 2 ≤ 1 := by nlinarith
            have hprod_le : (1 - α) ^ 2 *
                ((τ - sol) ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ (τ - sol))) ≤
                (τ - sol) ⬝ᵥ (gramMatrix barRx barRp barRγ barRv *ᵥ (τ - sol)) := by
              nlinarith
            dsimp only [τ']
            linarith
          obtain ⟨C₀, hC₀_mem, hC₀_le⟩ :=
            exists_validActiveSets_freqCost_le_aux Ry barRx barRp barRγ barRv ε n τ' hcard' hτ'_nn
          exact ⟨C₀, hC₀_mem, hC₀_le.trans hcost_le⟩
      · obtain ⟨d, hdC, ⟨z₀, hz₀_Cc, hz₀_pos⟩, hsum_zero⟩ :=
          exists_null_dir_of_not_posDef_submatrix barRx barRp barRγ barRv hPD
        let P : Finset SourceTag := Finset.univ.filter fun z ↦ 0 < d z
        have hP_ne : P.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀_pos⟩⟩
        have hP_sub : ∀ z ∈ P, z ∈ S := fun z hz ↦ by
          have hd_pos : 0 < d z := (Finset.mem_filter.mp hz).2
          by_contra hnotS
          have hzC : z ∈ C := Finset.mem_compl.mpr hnotS
          linarith [hdC z hzC]
        obtain ⟨zstar, hzstar_P, hzstar_min⟩ :=
          Finset.exists_min_image P (fun z ↦ τ z / d z) hP_ne
        have hzstar_S : zstar ∈ S := hP_sub zstar hzstar_P
        have hd_pos : 0 < d zstar := (Finset.mem_filter.mp hzstar_P).2
        have hτ_pos : 0 < τ zstar := hτS_pos zstar hzstar_S
        set t : ℝ := τ zstar / d zstar
        have ht_nn : 0 ≤ t := le_of_lt (div_pos hτ_pos hd_pos)
        let τ' : SourceTag → ℝ := τ - t • d
        have hτ'_nn : ∀ z, 0 ≤ τ' z := fun z ↦ by
          simp only [τ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hpos : 0 < d z
          · have hzP : z ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hpos⟩
            have hmul : t * d z ≤ τ z := (le_div_iff₀ hpos).mp (hzstar_min z hzP)
            linarith
          · have hd_le : d z ≤ 0 := le_of_not_gt hpos
            have hmul_le : t * d z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nn hd_le
            linarith [hτ z]
        have hsupp_ssub : (Finset.univ.filter fun z ↦ τ' z ≠ 0) ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
          · by_contra hnotS
            have hzC : z ∈ C := Finset.mem_compl.mpr hnotS
            have h0 : τ' z = 0 := by simp [τ', hτC z hzC, hdC z hzC]
            exact (Finset.mem_filter.mp hz).2 h0
          · have hz_zero : τ' zstar = 0 := by
              simp only [τ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              exact sub_eq_zero.mpr (div_mul_cancel₀ (τ zstar) hd_pos.ne').symm
            have hmem : zstar ∈ Finset.univ.filter (fun z ↦ τ' z ≠ 0) := heq ▸ hzstar_S
            exact (Finset.mem_filter.mp hmem).2 hz_zero
        have hcard' : (Finset.univ.filter fun z ↦ τ' z ≠ 0).card ≤ n := by
          have hlt := Finset.card_lt_card hsupp_ssub
          omega
        have hcost_eq : freqCost Ry barRx barRp barRγ barRv ε τ' =
            freqCost Ry barRx barRp barRγ barRv ε τ := by
          have hres : modelResidual Ry barRx barRp barRγ barRv ε τ' =
              modelResidual Ry barRx barRp barRγ barRv ε τ := by
            have hlin : (∑ z : SourceTag, (τ' z : ℂ) • sourceMatrices barRx barRp barRγ barRv z) =
                ∑ z : SourceTag, (τ z : ℂ) • sourceMatrices barRx barRp barRγ barRv z := by
              calc (∑ z : SourceTag, (τ' z : ℂ) • sourceMatrices barRx barRp barRγ barRv z)
                  = (∑ z : SourceTag, (τ z : ℂ) • sourceMatrices barRx barRp barRγ barRv z) -
                      (t : ℂ) • ∑ z : SourceTag,
                        (d z : ℂ) • sourceMatrices barRx barRp barRγ barRv z := by
                      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl fun z _ ↦ ?_
                      simp [τ', sub_smul, mul_smul]
                _ = ∑ z : SourceTag, (τ z : ℂ) • sourceMatrices barRx barRp barRγ barRv z := by
                      rw [hsum_zero, smul_zero, sub_zero]
            rw [modelResidual_def, modelResidual_def, hlin]
          rw [freqCost_def, freqCost_def, hres]
        obtain ⟨C₀, hC₀_mem, hC₀_le⟩ :=
          exists_validActiveSets_freqCost_le_aux Ry barRx barRp barRγ barRv ε n τ' hcard' hτ'_nn
        exact ⟨C₀, hC₀_mem, hC₀_le.trans_eq hcost_eq⟩

/-- General orthant-constrained single-bin variance minimizer selecting an active subset
`C ∈ validActiveSets` of minimum `freqCost`, requiring no positive-definiteness assumption on
`gramMatrix`. -/
noncomputable def generalConstrainedVariances {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) : SourceTag → ℝ :=
  let S := validActiveSets Ry barRx barRp barRγ barRv ε
  let C := (Finset.exists_min_image S
    (fun D ↦ freqCost Ry barRx barRp barRγ barRv ε
      (activeSetSolve Ry barRx barRp barRγ barRv ε D))
    (validActiveSets_nonempty Ry barRx barRp barRγ barRv ε)).choose
  activeSetSolve Ry barRx barRp barRγ barRv ε C

/-- `generalConstrainedVariances` is realized by some valid active constraint subset
`C ∈ validActiveSets`. -/
theorem exists_mem_validActiveSets_generalConstrainedVariances {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    ∃ C ∈ validActiveSets Ry barRx barRp barRγ barRv ε,
      generalConstrainedVariances Ry barRx barRp barRγ barRv ε =
        activeSetSolve Ry barRx barRp barRγ barRv ε C := by
  let S := validActiveSets Ry barRx barRp barRγ barRv ε
  let hmin := Finset.exists_min_image S
    (fun D ↦ freqCost Ry barRx barRp barRγ barRv ε
      (activeSetSolve Ry barRx barRp barRγ barRv ε D))
    (validActiveSets_nonempty Ry barRx barRp barRγ barRv ε)
  exact ⟨hmin.choose, hmin.choose_spec.1, rfl⟩

/-- Unconditional global optimality on the nonnegative orthant: for **every** covariance tuple
(including singular frequency bins such as `k = 0`), `generalConstrainedVariances` is nonnegative
and globally minimizes `freqCost` over `{τ : SourceTag → ℝ | ∀ z, 0 ≤ τ z}`. -/
theorem isMinOn_nonneg_generalConstrainedVariances {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    (∀ z, 0 ≤ generalConstrainedVariances Ry barRx barRp barRγ barRv ε z) ∧
      ∀ τ : SourceTag → ℝ, (∀ z, 0 ≤ τ z) →
        freqCost Ry barRx barRp barRγ barRv ε
            (generalConstrainedVariances Ry barRx barRp barRγ barRv ε) ≤
          freqCost Ry barRx barRp barRγ barRv ε τ := by
  let S := validActiveSets Ry barRx barRp barRγ barRv ε
  let hmin := Finset.exists_min_image S
    (fun D ↦ freqCost Ry barRx barRp barRγ barRv ε
      (activeSetSolve Ry barRx barRp barRγ barRv ε D))
    (validActiveSets_nonempty Ry barRx barRp barRγ barRv ε)
  have hC_mem : hmin.choose ∈ S := hmin.choose_spec.1
  have hC_le : ∀ D ∈ S,
      freqCost Ry barRx barRp barRγ barRv ε
          (activeSetSolve Ry barRx barRp barRγ barRv ε hmin.choose) ≤
        freqCost Ry barRx barRp barRγ barRv ε
          (activeSetSolve Ry barRx barRp barRγ barRv ε D) := hmin.choose_spec.2
  refine ⟨(mem_validActiveSets_iff.mp hC_mem).2, fun τ hτ ↦ ?_⟩
  have hcard : (Finset.univ.filter (fun z : SourceTag ↦ τ z ≠ 0)).card ≤
      Fintype.card SourceTag := Finset.card_le_univ _
  obtain ⟨D, hD_mem, hD_cost⟩ := exists_validActiveSets_freqCost_le_aux
    Ry barRx barRp barRγ barRv ε (Fintype.card SourceTag) τ hcard hτ
  exact (hC_le D hD_mem).trans hD_cost

/-- Whenever `gramMatrix` is strictly positive definite, `generalConstrainedVariances` agrees
identically with `constrainedVariances`. -/
theorem generalConstrainedVariances_eq_constrainedVariances {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) :
    generalConstrainedVariances Ry barRx barRp barRγ barRv ε =
      constrainedVariances Ry barRx barRp barRγ barRv ε := by
  obtain ⟨hnn, hmin⟩ := isMinOn_nonneg_generalConstrainedVariances Ry barRx barRp barRγ barRv ε
  exact eq_constrainedVariances_of_isMinOn hA ε hnn hmin

/-- Unconditional binwise decoupling of broadband nonnegative variance estimation: applying
`generalConstrainedVariances` independently in each frequency bin minimizes `broadbandCost` over
all nonnegative broadband variance arrays `Fin K → SourceTag → ℝ` with zero rank or
positive-definiteness assumptions on any bin. -/
theorem broadbandCost_generalConstrainedVariances_le {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) {σs : Fin K → SourceTag → ℝ} (hσs : ∀ k z, 0 ≤ σs k z) :
    broadbandCost Ry barRx barRp barRγ barRv ε
        (fun k ↦ generalConstrainedVariances (Ry k) (barRx k) (barRp k) (barRγ k) (barRv k) ε) ≤
      broadbandCost Ry barRx barRp barRγ barRv ε σs := by
  rw [broadbandCost_def, broadbandCost_def]
  exact Finset.sum_le_sum fun k _ ↦
    (isMinOn_nonneg_generalConstrainedVariances
      (Ry k) (barRx k) (barRp k) (barRγ k) (barRv k) ε).2 (σs k) (hσs k)

end Papers.arxiv_2511_10639
