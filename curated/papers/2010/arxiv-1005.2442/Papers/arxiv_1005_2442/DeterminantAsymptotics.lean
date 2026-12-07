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
# Equiblock Gaussian Elimination, Determinant Asymptotics, and Benchmark Examples

This module formalizes the Section III concrete non-degeneracy benchmark examples and the key
linear-algebraic / asymptotic lemmas for non-degenerate intermittent Kalman
filtering systems in Yilin Mo and Bruno Sinopoli, *Towards Finding the Critical Value for Kalman
Filtering with Intermittent Observations* (`arXiv:1005.2442v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- **Matrix power Loewner bound**: `posSemidef_pow_le_smul_one_of_le_smul_one`.
- **Section III concrete benchmark examples**: `isDegenerateEquiblock_two_negTwo`,
  `not_isNonDegenerateSystem_two_negTwo`, `isDetectable_diagonal_two_negTwo`,
  `isNonDegenerateSystem_two_negTwo_three_negThree`,
  `maxEquiblockDim_two_negTwo_three_negThree`,
  `isDetectable_diagonal_two_negTwo_three_negThree`,
  `not_isOneStepObservable_two_negTwo_three_negThree`.
- **Equiblock Gaussian elimination**:
  `exists_equiblock_dual_rows`, `lemma_gaussianelimination`.
- **Cumulative gaps & determinant asymptotics**:
  `cumGap`, `scaledExpMatrix`, `lemma_determinant`.
- **Information-matrix inverse asymptotics**:
  `lemma_asymptotics_ordered_threshold`, `lemma_asymptotics_ordered`, `exists_sorted_eigen_equiv`,
  `lemma_asymptotics_threshold`, `lemma_asymptotics`.

## Source correspondence

`journal2009kalman.tex`:
- Section III benchmark examples (lines 159–163): `isDegenerateEquiblock_two_negTwo`,
  `not_isNonDegenerateSystem_two_negTwo`, `isDetectable_diagonal_two_negTwo`,
  `isNonDegenerateSystem_two_negTwo_three_negThree`,
  `maxEquiblockDim_two_negTwo_three_negThree`,
  `isDetectable_diagonal_two_negTwo_three_negThree`,
  `not_isOneStepObservable_two_negTwo_three_negThree`.
- `\label{lemma:gaussianelimination}` (lines 609–615): `exists_equiblock_dual_rows`,
  `lemma_gaussianelimination`.
- `\label{lemma:determinant}`, `\eqref{eq:asymptotic}` (lines 616–632, 642–672):
  `cumGap`, `scaledExpMatrix`, `lemma_determinant`.
- `\label{lemma:asymptotics}` (lines 634–641, 674–734): `lemma_asymptotics_ordered_threshold`,
  `lemma_asymptotics_ordered`, `lemma_asymptotics_threshold`, `lemma_asymptotics`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter Matrix
open scoped BigOperators ComplexOrder MatrixOrder Topology

private lemma ofReal_nonneg_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 ≤ r) :
    (0 : 𝕜) ≤ (r : 𝕜) := by
  rw [RCLike.nonneg_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma ofReal_pos_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r) :
    (0 : 𝕜) < (r : 𝕜) := by
  rw [RCLike.pos_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

/-! ### 1. Matrix Power Loewner Bound via Unitary Diagonalization -/

section MatrixPowerBound

/-- If `P` is positive semidefinite over `[RCLike 𝕜]` and `P ≤ (c : 𝕜) • 1`, then
`P ^ q ≤ ((c ^ q : ℝ) : 𝕜) • 1` for every `q : ℕ`. -/
theorem posSemidef_pow_le_smul_one_of_le_smul_one {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {P : Matrix n n 𝕜} (hP : P.PosSemidef) {c : ℝ}
    (hle : P ≤ (c : 𝕜) • (1 : Matrix n n 𝕜)) (q : ℕ) :
    P ^ q ≤ ((c ^ q : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := by
  let U : Matrix n n 𝕜 := (hP.1.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
  have hspec : P = U * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hP.1.spectral_theorem
  have hspec_pow : ∀ k : ℕ,
      P ^ k = U * diagonal (fun i ↦ ((hP.1.eigenvalues i ^ k : ℝ) : 𝕜)) * Uᴴ := by
    intro k
    induction k with
    | zero => simp only [pow_zero, RCLike.ofReal_one, diagonal_one, Matrix.mul_one, hUU]
    | succ k ih =>
      rw [pow_succ, ih]
      calc (U * diagonal (fun i ↦ ((hP.1.eigenvalues i ^ k : ℝ) : 𝕜)) * Uᴴ) * P
          = (U * diagonal (fun i ↦ ((hP.1.eigenvalues i ^ k : ℝ) : 𝕜)) * Uᴴ) *
              (U * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * Uᴴ) := congrArg _ hspec
        _ = U * (diagonal (fun i ↦ ((hP.1.eigenvalues i ^ k : ℝ) : 𝕜)) * (Uᴴ * U) *
              diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ ((hP.1.eigenvalues i ^ k : ℝ) : 𝕜)) *
              diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) * Uᴴ := by rw [hU'U, Matrix.mul_one]
        _ = U * diagonal (fun i ↦ ((hP.1.eigenvalues i ^ (k + 1) : ℝ) : 𝕜)) * Uᴴ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, pow_succ, RCLike.ofReal_mul]
  have heig_le : ∀ i : n, hP.1.eigenvalues i ≤ c := fun i ↦ by
    have hdiff : ((c : 𝕜) • (1 : Matrix n n 𝕜) - P).PosSemidef := hle
    have hconj : (Uᴴ * ((c : 𝕜) • (1 : Matrix n n 𝕜) - P) * U).PosSemidef := by
      simpa only [conjTranspose_conjTranspose] using hdiff.mul_mul_conjTranspose_same Uᴴ
    have hc1 : Uᴴ * ((c : 𝕜) • (1 : Matrix n n 𝕜)) * U = diagonal (fun _ : n ↦ (c : 𝕜)) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU'U, smul_one_eq_diagonal]
    have hPU : Uᴴ * P * U = diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
      calc Uᴴ * P * U
          = Uᴴ * (U * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * Uᴴ) * U :=
            congrArg (fun M ↦ Uᴴ * M * U) hspec
        _ = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
            rw [hU'U, Matrix.one_mul, Matrix.mul_one]
    have hdiag : (diagonal (fun j : n ↦ ((c - hP.1.eigenvalues j : ℝ) : 𝕜))).PosSemidef := by
      have hsub : Uᴴ * ((c : 𝕜) • (1 : Matrix n n 𝕜) - P) * U =
          diagonal (fun j : n ↦ ((c - hP.1.eigenvalues j : ℝ) : 𝕜)) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hc1, hPU]
        ext a b; by_cases hab : a = b <;> simp [hab, RCLike.ofReal_sub]
      rwa [← hsub]
    have hi := posSemidef_diagonal_iff.mp hdiag i
    rw [RCLike.nonneg_iff] at hi
    linarith [show 0 ≤ c - hP.1.eigenvalues i by simpa [RCLike.ofReal_re] using hi.1]
  have hc1q : ((c ^ q : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) =
      U * diagonal (fun _ : n ↦ ((c ^ q : ℝ) : 𝕜)) * Uᴴ := by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
  rw [le_iff, hc1q, hspec_pow q, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ U
  have hdiag_sub : diagonal (fun _ : n ↦ ((c ^ q : ℝ) : 𝕜)) -
      diagonal (fun i ↦ ((hP.1.eigenvalues i ^ q : ℝ) : 𝕜)) =
      diagonal (fun i ↦ ((c ^ q - hP.1.eigenvalues i ^ q : ℝ) : 𝕜)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, RCLike.ofReal_sub]
  rw [hdiag_sub, posSemidef_diagonal_iff]
  exact fun i ↦ ofReal_nonneg_rclike (sub_nonneg.mpr
    (pow_le_pow_left₀ (hP.eigenvalues_nonneg i) (heig_le i) q))

end MatrixPowerBound

/-! ### 2. Section III Concrete Benchmark Examples -/

section BenchmarkExamples

/-- The benchmark system `(diag(2, -2), [1, 1])` has `Finset.univ` as a degenerate equiblock. -/
theorem isDegenerateEquiblock_two_negTwo :
    IsDegenerateEquiblock ![(2 : ℂ), -2]
      (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) Finset.univ := by
  rw [isDegenerateEquiblock_iff]
  refine ⟨?_, fun hobs ↦ ?_⟩
  · rw [isEquiblock_iff]
    intro i _ j _; fin_cases i <;> fin_cases j <;> simp [norm_neg]
  · have hle := hobs.card_le; simp at hle

/-- The benchmark system `(diag(2, -2), [1, 1])` is degenerate (`¬ IsNonDegenerateSystem`). -/
theorem not_isNonDegenerateSystem_two_negTwo :
    ¬ IsNonDegenerateSystem ![(2 : ℂ), -2]
      (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) := by
  rw [isNonDegenerateSystem_iff_not_exists_isDegenerateEquiblock]
  exact fun h ↦ h ⟨Finset.univ, isDegenerateEquiblock_two_negTwo⟩

/-- The benchmark system `(diag(2, -2), [1, 1])` is detectable (via a nilpotent observer error
matrix). -/
theorem isDetectable_diagonal_two_negTwo :
    IsDetectable (diagonal ![(2 : ℝ), -2])
      (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), -2]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)
  let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
    if i = 0 then (1 : ℝ) else -1
  have hnil : IsNilpotent (A - L * C) := by
    refine ⟨2, ?_⟩
    ext i j; rw [pow_two]
    fin_cases i <;> fin_cases j <;>
      simp [A, C, L, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [isDetectable_iff]; exact ⟨L, hnil.isSchurStable⟩

/-- The benchmark system `(diag(2, -2, 3, -3), [I_2, I_2])` is non-degenerate. -/
theorem isNonDegenerateSystem_two_negTwo_three_negThree :
    IsNonDegenerateSystem ![(2 : ℂ), -2, 3, -3]
      (Matrix.of fun (r : Fin 2) (c : Fin 4) ↦ if r.1 = c.1 % 2 then (1 : ℝ) else 0) := by
  let C : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun (r : Fin 2) (c : Fin 4) ↦ if r.1 = c.1 % 2 then (1 : ℝ) else 0
  rw [isNonDegenerateSystem_iff]
  intro ℐ hℐ
  rw [isEquiblock_iff] at hℐ; rw [isOneStepObservable_iff]
  intro x y hxy; ext a
  have hrow : ∀ r : Fin 2, ((blockObs C ℐ) *ᵥ x) r = ((blockObs C ℐ) *ᵥ y) r :=
    fun r ↦ congrFun hxy r
  have ha : a.1 ∈ ℐ := a.2
  have hobs_val : ∀ (a₀ b₀ : Fin 4) (hb₀ : b₀ ∉ ℐ) (r : Fin 2),
      (C r a₀ = 1 ∧ ∀ c : Fin 4, c ≠ a₀ → c ≠ b₀ → C r c = 0) →
      a.1 = a₀ → x a = y a := fun a₀ b₀ hb₀ r ⟨hra₀, hother⟩ ha_eq ↦ by
    have hsum : ∀ v : ℐ → ℝ, ((blockObs C ℐ) *ᵥ v) r = v a := fun v ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
      · rw [blockObs_apply, ha_eq, hra₀, one_mul]
      · intro b _ hba
        rw [blockObs_apply, hother b.1 (fun h ↦ hba (Subtype.ext (h.trans ha_eq.symm)))
          (fun h ↦ hb₀ (h ▸ b.2)), zero_mul]
      · intro ha'; exact absurd (Finset.mem_univ a) ha'
    simpa [hsum x, hsum y] using hrow r
  rcases a with ⟨a₁, ha₁⟩; fin_cases a₁
  · have hnot2 : (2 : Fin 4) ∉ ℐ := fun h2 ↦ by have heq := hℐ 0 ha 2 h2; simp at heq
    exact hobs_val 0 2 hnot2 0 ⟨by simp [C], fun c h0 h2 ↦ by fin_cases c <;> simp_all [C]⟩ rfl
  · have hnot3 : (3 : Fin 4) ∉ ℐ := fun h3 ↦ by have heq := hℐ 1 ha 3 h3; simp at heq
    exact hobs_val 1 3 hnot3 1 ⟨by simp [C], fun c h1 h3 ↦ by fin_cases c <;> simp_all [C]⟩ rfl
  · have hnot0 : (0 : Fin 4) ∉ ℐ := fun h0 ↦ by have heq := hℐ 2 ha 0 h0; simp at heq
    exact hobs_val 2 0 hnot0 0 ⟨by simp [C], fun c h2 h0 ↦ by fin_cases c <;> simp_all [C]⟩ rfl
  · have hnot1 : (1 : Fin 4) ∉ ℐ := fun h1 ↦ by have heq := hℐ 3 ha 1 h1; simp at heq
    exact hobs_val 3 1 hnot1 1 ⟨by simp [C], fun c h3 h1 ↦ by fin_cases c <;> simp_all [C]⟩ rfl

/-- The maximum equiblock dimension of `(2, -2, 3, -3)` is `2`. -/
theorem maxEquiblockDim_two_negTwo_three_negThree :
    maxEquiblockDim ![(2 : ℂ), -2, 3, -3] = 2 := by
  let lam : Fin 4 → ℂ := ![(2 : ℂ), -2, 3, -3]
  have h2 : 2 ≤ maxEquiblockDim lam := by
    have hℐ : IsEquiblock lam ({0, 1} : Finset (Fin 4)) := by
      rw [isEquiblock_iff]; intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [lam, norm_neg]
    simpa using card_le_maxEquiblockDim hℐ
  have hle : maxEquiblockDim lam ≤ 2 := by
    obtain ⟨ℐ, hℐ, hcard⟩ := exists_isEquiblock_card_eq_maxEquiblockDim lam
    rw [isEquiblock_iff] at hℐ; rw [← hcard]
    by_cases h01 : (0 : Fin 4) ∈ ℐ ∨ (1 : Fin 4) ∈ ℐ
    · have hsub : ℐ ⊆ ({0, 1} : Finset (Fin 4)) := fun x hx ↦ by
        have hnot2 : x ≠ 2 := fun hx2 ↦ by
          rcases h01 with h0 | h1 <;> [have h := hℐ 0 h0 x hx; have h := hℐ 1 h1 x hx] <;>
            (rw [hx2] at h; simp [lam] at h)
        have hnot3 : x ≠ 3 := fun hx3 ↦ by
          rcases h01 with h0 | h1 <;> [have h := hℐ 0 h0 x hx; have h := hℐ 1 h1 x hx] <;>
            (rw [hx3] at h; simp [lam] at h)
        fin_cases x <;> simp_all
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : ℐ ⊆ ({2, 3} : Finset (Fin 4)) := fun x hx ↦ by
        push Not at h01; fin_cases x
        · exact absurd hx h01.1
        · exact absurd hx h01.2
        · simp
        · simp
      exact (Finset.card_le_card hsub).trans (by decide)
  exact le_antisymm hle h2

/-- The benchmark system `(diag(2, -2, 3, -3), [I_2, I_2])` is detectable (via a nilpotent observer
error matrix). -/
theorem isDetectable_diagonal_two_negTwo_three_negThree :
    IsDetectable (diagonal ![(2 : ℝ), -2, 3, -3])
      (Matrix.of fun (r : Fin 2) (c : Fin 4) ↦ if r.1 = c.1 % 2 then (1 : ℝ) else 0) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![(2 : ℝ), -2, 3, -3]
  let C : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun (r : Fin 2) (c : Fin 4) ↦ if r.1 = c.1 % 2 then (1 : ℝ) else 0
  let L : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
    match i.1, j.1 with
    | 0, 0 => -4 | 1, 1 => 4 | 2, 0 => 9 | 3, 1 => -9 | _, _ => 0
  have hnil : IsNilpotent (A - L * C) := by
    refine ⟨2, ?_⟩
    ext i j; rw [pow_two]
    fin_cases i <;> fin_cases j <;>
      simp [A, C, L, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [isDetectable_iff]; exact ⟨L, hnil.isSchurStable⟩

/-- The benchmark system `(diag(2, -2, 3, -3), [I_2, I_2])` is not one-step observable (`[I_2, I_2]`
has 2 rows and 4 columns). -/
theorem not_isOneStepObservable_two_negTwo_three_negThree :
    ¬ IsOneStepObservable
      (Matrix.of fun (r : Fin 2) (c : Fin 4) ↦ if r.1 = c.1 % 2 then (1 : ℝ) else 0) := by
  intro hobs; have hle := hobs.card_le; simp at hle

end BenchmarkExamples

/-! ### 3. Equiblock Gaussian Elimination -/

section GaussianElimination

/-- Row-vector form of equiblock Gaussian elimination: for any non-degenerate system `(lam, C)`,
there exist row vectors `L i : m → ℂ` (`i : n`) such that `(L i ᵥ* C) i = 1` and
`(L i ᵥ* C) j = 0` whenever `‖lam i‖ = ‖lam j‖` and `j ≠ i`. -/
theorem exists_equiblock_dual_rows {n m : Type*} [Finite n] [Fintype m]
    {lam : n → ℂ} {C : Matrix m n ℂ} (hnd : IsNonDegenerateSystem lam C) :
    ∃ L : n → (m → ℂ),
      (∀ i : n, (L i ᵥ* C) i = 1) ∧
      (∀ i j : n, ‖lam i‖ = ‖lam j‖ → j ≠ i → (L i ᵥ* C) j = 0) := by
  classical
  have := Fintype.ofFinite n
  have hex : ∀ i : n, ∃ l : m → ℂ,
      (l ᵥ* C) i = 1 ∧ (∀ j : n, ‖lam i‖ = ‖lam j‖ → j ≠ i → (l ᵥ* C) j = 0) := by
    intro i
    let ℐ : Finset n := Finset.univ.filter (fun j ↦ ‖lam j‖ = ‖lam i‖)
    have hi : i ∈ ℐ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hℐ : IsEquiblock lam ℐ := by
      rw [isEquiblock_iff]
      intro a ha b hb; rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
    have hG : ((blockObs C ℐ)ᴴ * blockObs C ℐ).PosDef :=
      (isOneStepObservable_iff_posDef_conjTranspose_mul_self (blockObs C ℐ)).mp (hnd ℐ hℐ)
    let G : Matrix ℐ ℐ ℂ := (blockObs C ℐ)ᴴ * blockObs C ℐ
    let M : Matrix ℐ m ℂ := G⁻¹ * (blockObs C ℐ)ᴴ
    have hMG : M * blockObs C ℐ = 1 := by
      have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
      exact (Matrix.mul_assoc _ _ _).trans (nonsing_inv_mul G hGdet)
    refine ⟨M ⟨i, hi⟩, ?_, ?_⟩
    · simpa only [Matrix.mul_apply, Matrix.one_apply_eq, vecMul, dotProduct, blockObs_apply] using
        congrFun (congrFun hMG ⟨i, hi⟩) ⟨i, hi⟩
    · intro j hnorm hne
      have hj : j ∈ ℐ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnorm.symm⟩
      have hij : (⟨i, hi⟩ : ℐ) ≠ ⟨j, hj⟩ := fun heq ↦ hne.symm (congrArg Subtype.val heq)
      simpa only [Matrix.mul_apply, Matrix.one_apply_ne hij, vecMul, dotProduct, blockObs_apply]
        using congrFun (congrFun hMG ⟨i, hi⟩) ⟨j, hj⟩
  choose L hL1 hL0 using hex
  exact ⟨L, hL1, hL0⟩

/-- **Equiblock Gaussian elimination**: for any non-degenerate system `IsNonDegenerateSystem lam C`,
there exists `L : Matrix n m ℂ` such that `(L * C) i i = 1` for all `i : n`, and
`(L * C) i j = 0` whenever `‖lam i‖ = ‖lam j‖` and `j ≠ i`. -/
theorem lemma_gaussianelimination {n m : Type*} [Finite n] [Fintype m]
    {lam : n → ℂ} {C : Matrix m n ℂ} (hnd : IsNonDegenerateSystem lam C) :
    ∃ L : Matrix n m ℂ,
      (∀ i : n, (L * C) i i = 1) ∧
      (∀ i j : n, ‖lam i‖ = ‖lam j‖ → j ≠ i → (L * C) i j = 0) := by
  obtain ⟨Lrow, h1, h0⟩ := exists_equiblock_dual_rows hnd
  refine ⟨Matrix.of Lrow, fun i ↦ ?_, fun i j hnorm hne ↦ ?_⟩
  · simpa only [Matrix.mul_apply, of_apply, vecMul, dotProduct] using h1 i
  · simpa only [Matrix.mul_apply, of_apply, vecMul, dotProduct] using h0 i j hnorm hne

end GaussianElimination

/-! ### 4. Cumulative Gaps, Scaled Exponential Matrix, and Determinant Asymptotics -/

section DeterminantAsymptotics

/-- Cumulative observation-time exponents $i_k = \sum_{m \le k} \Delta_m$ for `Δ : Fin d → ℕ`. -/
def cumGap {d : ℕ} (Δ : Fin d → ℕ) (k : Fin d) : ℕ :=
  ∑ m : Fin d, if m ≤ k then Δ m else 0

lemma cumGap_def {d : ℕ} (Δ : Fin d → ℕ) (k : Fin d) :
    cumGap Δ k = ∑ m : Fin d, if m ≤ k then Δ m else 0 := rfl

@[simp, grind =] lemma cumGap_apply {d : ℕ} (Δ : Fin d → ℕ) (k : Fin d) :
    cumGap Δ k = ∑ m : Fin d, if m ≤ k then Δ m else 0 := rfl

theorem cumGap_monotone {d : ℕ} (Δ : Fin d → ℕ) : Monotone (cumGap Δ) := by
  intro a b hab
  refine Finset.sum_le_sum fun m _ ↦ ?_
  split_ifs with hma hmb
  · exact le_rfl
  · exact absurd (hma.trans hab) hmb
  · exact Nat.zero_le _
  · exact le_rfl

theorem cumGap_strictMono_of_pos {d : ℕ} {Δ : Fin d → ℕ} (hΔ : ∀ k, 1 ≤ Δ k) :
    StrictMono (cumGap Δ) := by
  intro a b hab
  rw [cumGap_apply, cumGap_apply]
  have hle : ∀ m ∈ Finset.univ, (if m ≤ a then Δ m else 0) ≤ (if m ≤ b then Δ m else 0) := by
    intro m _; split_ifs with hma hmb
    · exact le_rfl
    · exact absurd (hma.trans hab.le) hmb
    · exact Nat.zero_le _
    · exact le_rfl
  refine Finset.sum_lt_sum hle ⟨b, Finset.mem_univ b, ?_⟩
  simp only [hab.not_ge, ↓reduceIte, le_refl]
  exact hΔ b

theorem cumGap_zero {d : ℕ} (Δ : Fin (d + 1) → ℕ) : cumGap Δ 0 = Δ 0 := by
  rw [cumGap_apply, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0; simp [hm0]
  · intro h; exact absurd (Finset.mem_univ 0) h

theorem cumGap_castSucc_add_succ {d : ℕ} (Δ : Fin (d + 1) → ℕ) (k : Fin d) :
    cumGap Δ k.castSucc + Δ k.succ = cumGap Δ k.succ := by
  rw [cumGap_apply, cumGap_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k.succ),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k.succ)]
  have h0 : (if k.succ ≤ k.castSucc then Δ k.succ else 0) = 0 := by
    simp [Fin.castSucc_lt_succ.not_ge]
  have h1 : (if k.succ ≤ k.succ then Δ k.succ else 0) = Δ k.succ := by simp
  rw [h0, zero_add, h1, add_comm (Δ k.succ)]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmne : m ≠ k.succ := (Finset.mem_erase.mp hm).1
  have hiff : m ≤ k.castSucc ↔ m ≤ k.succ :=
    ⟨fun h ↦ h.trans (Fin.castSucc_le_succ k), fun h ↦ by
      rcases h.eq_or_lt with rfl | hlt
      · exact absurd rfl hmne
      · exact Fin.le_castSucc_iff.mpr hlt⟩
  simp [hiff]

/-- Scaled exponential matrix $U$ with `(r, c)` entry `l r c * (lam c)⁻¹ ^ idx r`. -/
noncomputable def scaledExpMatrix {d : ℕ} (l : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℂ)
    (idx : Fin d → ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r c ↦ l r c * (lam c)⁻¹ ^ (idx r)

lemma scaledExpMatrix_def {d : ℕ} (l : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℂ)
    (idx : Fin d → ℕ) :
    scaledExpMatrix l lam idx = Matrix.of fun r c ↦ l r c * (lam c)⁻¹ ^ (idx r) := rfl

@[simp, grind =] lemma scaledExpMatrix_apply {d : ℕ} (l : Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → ℂ) (idx : Fin d → ℕ) (r c : Fin d) :
    scaledExpMatrix l lam idx r c = l r c * (lam c)⁻¹ ^ (idx r) := rfl

private lemma prod_Ici_le_prod_Ici_perm_of_antitone {d : ℕ} {f : Fin d → ℝ}
    (hf_nn : ∀ k, 0 ≤ f k) (hf_anti : ∀ a b : Fin d, a ≤ b → f b ≤ f a)
    (m : Fin d) (σ : Equiv.Perm (Fin d)) :
    ∏ k ∈ Finset.Ici m, f k ≤ ∏ k ∈ Finset.Ici m, f (σ k) := by
  let A : Finset (Fin d) := Finset.Ici m
  let B : Finset (Fin d) := A.image σ
  have hB_prod : ∏ k ∈ A, f (σ k) = ∏ y ∈ B, f y :=
    (Finset.prod_image (s := A) fun x _ y _ h ↦ σ.injective h).symm
  have hcard : (A \ B).card = (B \ A).card := by
    have hAB : A.card = B.card := (Finset.card_image_of_injective A σ.injective).symm
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2; omega
  have hA_split : ∏ k ∈ A, f k = (∏ k ∈ A ∩ B, f k) * (∏ k ∈ A \ B, f k) := by
    have hd : Disjoint (A ∩ B) (A \ B) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hu : A ∩ B ∪ A \ B = A := by ext x; simp
    rw [← Finset.prod_union hd, hu]
  have hB_split : ∏ y ∈ B, f y = (∏ y ∈ A ∩ B, f y) * (∏ y ∈ B \ A, f y) := by
    have hd : Disjoint (A ∩ B) (B \ A) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hu : A ∩ B ∪ B \ A = B := by ext x; simp; tauto
    rw [← Finset.prod_union hd, hu]
  have hdiff_le : ∏ k ∈ A \ B, f k ≤ ∏ y ∈ B \ A, f y := by
    calc ∏ k ∈ A \ B, f k
        ≤ ∏ _k ∈ A \ B, f m := Finset.prod_le_prod₀ (fun k _ ↦ hf_nn k)
            fun k hk ↦ hf_anti m k (Finset.mem_Ici.mp (Finset.mem_sdiff.mp hk).1)
      _ = f m ^ (A \ B).card := Finset.prod_const _
      _ = f m ^ (B \ A).card := by rw [hcard]
      _ = ∏ _y ∈ B \ A, f m := (Finset.prod_const _).symm
      _ ≤ ∏ y ∈ B \ A, f y := Finset.prod_le_prod₀ (fun _ _ ↦ hf_nn m)
            fun y hy ↦ hf_anti y m (le_of_not_ge (by
              simpa [A, Finset.mem_Ici] using (Finset.mem_sdiff.mp hy).2))
  rw [hB_prod, hA_split, hB_split]
  exact mul_le_mul_of_nonneg_left hdiff_le (Finset.prod_nonneg fun k _ ↦ hf_nn k)

private lemma prod_pow_cumGap {d : ℕ} {α : Type*} [CommMonoid α] (f : Fin d → α)
    (Δ : Fin d → ℕ) :
    (∏ r : Fin d, f r ^ cumGap Δ r) =
      ∏ m : Fin d, (∏ r ∈ Finset.Ici m, f r) ^ Δ m := by
  have hterm : ∀ r : Fin d, f r ^ cumGap Δ r =
      ∏ m : Fin d, if m ≤ r then f r ^ Δ m else 1 := fun r ↦ by
    rw [cumGap_apply, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin d ↦ m ≤ r)
    (fun r ↦ if m ≤ r then f r ^ Δ m else 1)]
  have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ m ≤ r),
      if m ≤ r then f r ^ Δ m else 1) = (∏ r ∈ Finset.Ici m, f r) ^ Δ m := by
    have hfilt : Finset.univ.filter (fun r : Fin d ↦ m ≤ r) = Finset.Ici m := by ext r; simp
    rw [hfilt, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun r hr ↦ by simp [Finset.mem_Ici.mp hr]
  have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ ¬ m ≤ r),
      if m ≤ r then f r ^ Δ m else 1) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
  rw [h1, h2, mul_one]

/-- **Determinant asymptotic lemma**: if `lam : Fin d → ℂ` has nonzero entries with antitone
moduli and `l` has unit diagonal and vanishes on off-diagonal equiblock pairs (`i ≠ j` and
`‖lam i‖ = ‖lam j‖`), then `(scaledExpMatrix l lam (cumGap Δ)).det / ∏ k, (lam k)⁻¹ ^ cumGap Δ k`
tends to `1` as `Δ → ∞` in all coordinates. -/
theorem lemma_determinant {d : ℕ} (lam : Fin d → ℂ) (hlam_ne : ∀ k : Fin d, lam k ≠ 0)
    (hlam_anti : ∀ a b : Fin d, a ≤ b → ‖lam b‖ ≤ ‖lam a‖)
    (l : Matrix (Fin d) (Fin d) ℂ) (hdiag : ∀ i : Fin d, l i i = 1)
    (hoff : ∀ i j : Fin d, i ≠ j → ‖lam i‖ = ‖lam j‖ → l i j = 0) :
    Filter.Tendsto
      (fun Δ : Fin d → ℕ ↦
        (scaledExpMatrix l lam (cumGap Δ)).det / ∏ k : Fin d, (lam k)⁻¹ ^ (cumGap Δ k))
      (Filter.pi fun _ ↦ Filter.atTop) (nhds 1) := by
  let term : Equiv.Perm (Fin d) → (Fin d → ℕ) → ℂ := fun σ Δ ↦
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r : Fin d, l r (σ r)) *
      ((∏ r : Fin d, (lam (σ r))⁻¹ ^ (cumGap Δ r)) /
        (∏ k : Fin d, (lam k)⁻¹ ^ (cumGap Δ k)))
  have hrewrite : ∀ Δ : Fin d → ℕ,
      (scaledExpMatrix l lam (cumGap Δ)).det / ∏ k : Fin d, (lam k)⁻¹ ^ (cumGap Δ k) =
        ∑ σ : Equiv.Perm (Fin d), term σ Δ := fun Δ ↦ by
    rw [← det_transpose, det_apply', Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp_rw [transpose_apply, scaledExpMatrix_apply, Finset.prod_mul_distrib]
    ring
  simp_rw [hrewrite]
  have hterm_lim : ∀ σ : Equiv.Perm (Fin d),
      Filter.Tendsto (term σ) (Filter.pi fun _ ↦ Filter.atTop)
        (nhds (if σ = 1 then (1 : ℂ) else 0)) := by
    intro σ
    by_cases hσ1 : σ = 1
    · subst hσ1
      simp only [↓reduceIte]
      refine tendsto_const_nhds.congr fun Δ ↦ ?_
      have hden_ne : (∏ k : Fin d, (lam k)⁻¹ ^ (cumGap Δ k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (inv_ne_zero (hlam_ne k))
      dsimp only [term]
      simp only [Equiv.Perm.coe_one, id_eq, map_one, Units.val_one, Int.cast_one, hdiag,
        Finset.prod_const_one, mul_one, div_self hden_ne]
    · simp only [hσ1, ↓reduceIte]
      by_cases heq_norm : ∀ k : Fin d, ‖lam (σ k)‖ = ‖lam k‖
      · have hzero : ∏ r : Fin d, l r (σ r) = 0 := by
          obtain ⟨k, hk⟩ : ∃ k : Fin d, σ k ≠ k := by
            by_contra hnone; push Not at hnone; exact hσ1 (Equiv.ext hnone)
          exact Finset.prod_eq_zero (Finset.mem_univ k) (hoff k (σ k) hk.symm (heq_norm k).symm)
        simp [term, hzero]
      · push Not at heq_norm
        let S_ne : Finset (Fin d) := Finset.univ.filter (fun k ↦ ‖lam (σ k)‖ ≠ ‖lam k‖)
        have hS_ne : S_ne.Nonempty := by
          obtain ⟨k, hk⟩ := heq_norm
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
        let kstar : Fin d := S_ne.max' hS_ne
        have hkstar_ne : ‖lam (σ kstar)‖ ≠ ‖lam kstar‖ :=
          (Finset.mem_filter.mp (S_ne.max'_mem hS_ne)).2
        have hgt_eq : ∀ k : Fin d, kstar < k → ‖lam (σ k)‖ = ‖lam k‖ := fun k hk ↦ by
          by_contra hne
          exact hk.not_ge (S_ne.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩))
        let q : Fin d → ℂ := fun r ↦ lam r / lam (σ r)
        let Q : Fin d → ℂ := fun m ↦ ∏ r ∈ Finset.Ici m, q r
        have hratio : ∀ Δ : Fin d → ℕ,
            (∏ r : Fin d, (lam (σ r))⁻¹ ^ (cumGap Δ r)) /
              (∏ k : Fin d, (lam k)⁻¹ ^ (cumGap Δ k)) = ∏ m : Fin d, Q m ^ Δ m := fun Δ ↦ by
          rw [← Finset.prod_div_distrib]
          have hq : ∀ r : Fin d, (lam (σ r))⁻¹ ^ cumGap Δ r / (lam r)⁻¹ ^ cumGap Δ r =
              q r ^ cumGap Δ r := fun r ↦ by
            rw [← div_pow, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
          simp_rw [hq, prod_pow_cumGap q Δ]
          rfl
        have hQ_le_one : ∀ m : Fin d, ‖Q m‖ ≤ 1 := fun m ↦ by
          have hrearr := prod_Ici_le_prod_Ici_perm_of_antitone
            (fun k ↦ norm_nonneg (lam k)) hlam_anti m σ
          have hden_pos : 0 < ∏ r ∈ Finset.Ici m, ‖lam (σ r)‖ :=
            Finset.prod_pos fun r _ ↦ norm_pos_iff.mpr (hlam_ne (σ r))
          have hnormQ : ‖Q m‖ = (∏ r ∈ Finset.Ici m, ‖lam r‖) /
              (∏ r ∈ Finset.Ici m, ‖lam (σ r)‖) := by
            simp only [Q, q, norm_prod, norm_div, Finset.prod_div_distrib]
          rw [hnormQ, div_le_one hden_pos]; exact hrearr
        have hQ_lt_one : ‖Q kstar‖ < 1 := by
          have hrearr := prod_Ici_le_prod_Ici_perm_of_antitone
            (fun k ↦ norm_nonneg (lam k)) hlam_anti kstar σ
          have hsplit_eq : Finset.Ici kstar \ {kstar} = Finset.Ioi kstar := by
            ext x; simp [lt_iff_le_and_ne, ne_comm]
          have hsplit1 : ∏ r ∈ Finset.Ici kstar, ‖lam r‖ =
              ‖lam kstar‖ * ∏ r ∈ Finset.Ioi kstar, ‖lam r‖ := by
            rw [← Finset.mul_prod_erase (Finset.Ici kstar) (fun r ↦ ‖lam r‖)
              (Finset.mem_Ici.mpr le_rfl), ← Finset.sdiff_singleton_eq_erase, hsplit_eq]
          have hsplit2 : ∏ r ∈ Finset.Ici kstar, ‖lam (σ r)‖ =
              ‖lam (σ kstar)‖ * ∏ r ∈ Finset.Ioi kstar, ‖lam (σ r)‖ := by
            rw [← Finset.mul_prod_erase (Finset.Ici kstar) (fun r ↦ ‖lam (σ r)‖)
              (Finset.mem_Ici.mpr le_rfl), ← Finset.sdiff_singleton_eq_erase, hsplit_eq]
          have htail : ∏ r ∈ Finset.Ioi kstar, ‖lam (σ r)‖ =
              ∏ r ∈ Finset.Ioi kstar, ‖lam r‖ :=
            Finset.prod_congr rfl fun r hr ↦ hgt_eq r (Finset.mem_Ioi.mp hr)
          have htail_pos : 0 < ∏ r ∈ Finset.Ioi kstar, ‖lam r‖ :=
            Finset.prod_pos fun r _ ↦ norm_pos_iff.mpr (hlam_ne r)
          rw [hsplit1, hsplit2, htail] at hrearr
          have hle_k : ‖lam kstar‖ ≤ ‖lam (σ kstar)‖ := le_of_mul_le_mul_right hrearr htail_pos
          have hlt_k : ‖lam kstar‖ < ‖lam (σ kstar)‖ := lt_of_le_of_ne hle_k hkstar_ne.symm
          have hnormQ : ‖Q kstar‖ = (∏ r ∈ Finset.Ici kstar, ‖lam r‖) /
              (∏ r ∈ Finset.Ici kstar, ‖lam (σ r)‖) := by
            simp only [Q, q, norm_prod, norm_div, Finset.prod_div_distrib]
          rw [hnormQ, hsplit1, hsplit2, htail, mul_div_mul_right _ _ htail_pos.ne']
          exact (div_lt_one (norm_pos_iff.mpr (hlam_ne (σ kstar)))).mpr hlt_k
        let C_pref : ℝ := ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin d, l r (σ r)‖
        have hbound : ∀ Δ : Fin d → ℕ, ‖term σ Δ‖ ≤ C_pref * ‖Q kstar‖ ^ Δ kstar := fun Δ ↦ by
          dsimp only [term]
          rw [hratio Δ, norm_mul, norm_prod]
          simp_rw [norm_pow]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kstar)]
          refine mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) ?_
          exact Finset.prod_le_one₀ (fun m _ ↦ pow_nonneg (norm_nonneg _) _)
            fun m _ ↦ pow_le_one₀ (norm_nonneg _) (hQ_le_one m)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
        have hpow_lim : Filter.Tendsto (fun Δ : Fin d → ℕ ↦ ‖Q kstar‖ ^ Δ kstar)
            (Filter.pi fun _ ↦ Filter.atTop) (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hQ_lt_one).comp
            (Filter.tendsto_eval_pi _ kstar)
        simpa using hpow_lim.const_mul C_pref
  have hsum_lim := tendsto_finsetSum Finset.univ fun σ _ ↦ hterm_lim σ
  simpa using hsum_lim

end DeterminantAsymptotics

/-! ### 5. Information-Matrix Asymptotics -/

section Asymptotics

private lemma strictMono_nat_le {a b : ℕ} {f : Fin a → Fin b} (hf : StrictMono f) (k : Fin a) :
    k.1 ≤ (f k).1 := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩ :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) hlt)

private lemma strictMono_fin_le_succ {n : ℕ} {f : Fin n → Fin (n + 1)} (hf : StrictMono f)
    (k : Fin n) : (f k).1 ≤ k.1 + 1 := by
  let g : Fin n → Fin (n + 1) := fun u ↦ Fin.rev (f (Fin.rev u))
  have hg : StrictMono g := fun u v huv ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr huv))
  have hle := strictMono_nat_le hg (Fin.rev k)
  simp only [g, Fin.rev_rev, Fin.val_rev] at hle
  have hf_lt : (f k).1 < n + 1 := (f k).2
  have hk_lt : k.1 < n := k.2
  omega

private lemma prod_Ici_le_prod_Ici_perm_of_monotone {d : ℕ} {f : Fin d → ℝ}
    (hf_pos : ∀ k, 0 < f k) (hf_mono : ∀ a b : Fin d, a ≤ b → f a ≤ f b)
    (m : Fin d) (σ : Equiv.Perm (Fin d)) :
    ∏ k ∈ Finset.Ici m, f (σ k) ≤ ∏ k ∈ Finset.Ici m, f k := by
  have hrearr := prod_Ici_le_prod_Ici_perm_of_antitone (f := fun k ↦ (f k)⁻¹)
    (fun k ↦ (inv_pos.mpr (hf_pos k)).le)
    (fun a b hab ↦ inv_anti₀ (hf_pos a) (hf_mono a b hab)) m σ
  simp_rw [Finset.prod_inv_distrib] at hrearr
  have hpos1 : 0 < ∏ k ∈ Finset.Ici m, f k := Finset.prod_pos fun k _ ↦ hf_pos k
  have hpos2 : 0 < ∏ k ∈ Finset.Ici m, f (σ k) := Finset.prod_pos fun k _ ↦ hf_pos (σ k)
  exact (inv_le_inv₀ hpos1 hpos2).mp hrearr

private lemma prod_pow_le_prod_pow_of_monotone {n : ℕ} {a : Fin n → ℝ} {e : Fin n → ℕ}
    (ha_pos : ∀ k, 0 < a k) (ha_mono : ∀ x y : Fin n, x ≤ y → a x ≤ a y)
    (he_mono : ∀ x y : Fin n, x ≤ y → e x ≤ e y) (τ : Equiv.Perm (Fin n)) :
    ∏ k : Fin n, a (τ k) ^ e k ≤ ∏ k : Fin n, a k ^ e k := by
  let δ : Fin n → ℕ := fun k ↦
    if h : k.1 = 0 then e k else e k - e ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
  have he_eq : ∀ r : Fin n, e r = cumGap δ r := fun r ↦ by
    rcases r with ⟨r, hr⟩
    induction r with
    | zero =>
      rw [cumGap_apply, Finset.sum_eq_single ⟨0, hr⟩]
      · simp [δ]
      · intro m _ hm0
        have hnle : ¬ m ≤ ⟨0, hr⟩ := by
          simp only [Fin.le_def]
          have hmpos : 0 < m.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0)
          omega
        simp [hnle]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_lt hr
      have hsucc : cumGap δ ⟨k, hk_lt⟩ + δ ⟨k + 1, hr⟩ = cumGap δ ⟨k + 1, hr⟩ := by
        rw [cumGap_apply, cumGap_apply,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨k + 1, hr⟩),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨k + 1, hr⟩)]
        have h0 : (if (⟨k + 1, hr⟩ : Fin n) ≤ ⟨k, hk_lt⟩ then δ ⟨k + 1, hr⟩ else 0) = 0 := by
          simp [Fin.le_def]
        have h1 : (if (⟨k + 1, hr⟩ : Fin n) ≤ ⟨k + 1, hr⟩ then δ ⟨k + 1, hr⟩ else 0) =
            δ ⟨k + 1, hr⟩ := by simp
        rw [h0, zero_add, h1, add_comm (δ ⟨k + 1, hr⟩)]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmne : m ≠ ⟨k + 1, hr⟩ := (Finset.mem_erase.mp hm).1
        have hmne' : m.1 ≠ k + 1 := fun h ↦ hmne (Fin.ext h)
        have hiff : m ≤ ⟨k, hk_lt⟩ ↔ m ≤ ⟨k + 1, hr⟩ := by
          simp only [Fin.le_def]; omega
        simp [hiff]
      rw [← hsucc, ← ih hk_lt]
      have hle : e ⟨k, hk_lt⟩ ≤ e ⟨k + 1, hr⟩ := he_mono _ _ (Fin.mk_le_mk.mpr (Nat.le_succ k))
      simp only [δ, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceDIte]
      omega
  have hden_pos : 0 < ∏ k : Fin n, a k ^ e k :=
    Finset.prod_pos fun k _ ↦ pow_pos (ha_pos k) _
  rw [← div_le_one hden_pos, ← Finset.prod_div_distrib]
  have hdiv : ∀ k : Fin n, a (τ k) ^ e k / a k ^ e k = (a (τ k) / a k) ^ cumGap δ k := fun k ↦ by
    rw [he_eq k, div_pow]
  simp_rw [hdiv, prod_pow_cumGap (fun k ↦ a (τ k) / a k) δ]
  refine Finset.prod_le_one₀ (fun m _ ↦ pow_nonneg (Finset.prod_nonneg fun k _ ↦
    (div_pos (ha_pos (τ k)) (ha_pos k)).le) _) fun m _ ↦ pow_le_one₀
    (Finset.prod_nonneg fun k _ ↦ (div_pos (ha_pos (τ k)) (ha_pos k)).le) ?_
  rw [Finset.prod_div_distrib, div_le_one (Finset.prod_pos fun k _ ↦ ha_pos k)]
  exact prod_Ici_le_prod_Ici_perm_of_monotone ha_pos ha_mono m τ

private lemma minor_perm_bound {n : ℕ} {lam : Fin (n + 1) → ℂ} (hunst : ∀ i, 1 < ‖lam i‖)
    (hanti : ∀ a b : Fin (n + 1), a ≤ b → ‖lam b‖ ≤ ‖lam a‖) (Δ : Fin (n + 1) → ℕ)
    (i j : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) (hσ : σ j = i) :
    ∏ r ∈ Finset.univ.erase j, ‖lam (σ r)‖⁻¹ ^ cumGap Δ r ≤
      ∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc := by
  let S : Finset (Fin (n + 1)) := Finset.univ.erase j
  let T : Finset (Fin (n + 1)) := Finset.univ.erase i
  let eS : Fin n ≃o S := S.orderIsoOfFin (by simp [S])
  let eT : Fin n ≃o T := T.orderIsoOfFin (by simp [T])
  have hσ_mem : ∀ r ∈ S, σ r ∈ T := fun r hr ↦
    Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hr).1 (σ.injective (h.trans hσ.symm)),
      Finset.mem_univ _⟩
  let τFun : Fin n → Fin n := fun k ↦ eT.symm ⟨σ (eS k).1, hσ_mem (eS k).1 (eS k).2⟩
  have hτ_inj : Function.Injective τFun := fun a b hab ↦ by
    have h1 := congrArg eT hab
    simp only [τFun, OrderIso.apply_symm_apply, Subtype.mk.injEq] at h1
    exact eS.injective (Subtype.ext (σ.injective h1))
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_eq : ∀ k : Fin n, (eT (τ k)).1 = σ (eS k).1 := fun k ↦ by simp [τ, τFun]
  have hLHS : ∏ r ∈ S, ‖lam (σ r)‖⁻¹ ^ cumGap Δ r =
      ∏ k : Fin n, ‖lam (eT (τ k)).1‖⁻¹ ^ cumGap Δ (eS k).1 := by
    have h1 : ∏ r ∈ S, ‖lam (σ r)‖⁻¹ ^ cumGap Δ r =
        ∏ x : S, ‖lam (σ x.1)‖⁻¹ ^ cumGap Δ x.1 := (Finset.prod_coe_sort S _).symm
    rw [h1, ← Fintype.prod_equiv eS.toEquiv (fun k ↦ ‖lam (σ (eS k).1)‖⁻¹ ^ cumGap Δ (eS k).1)
      (fun x : S ↦ ‖lam (σ x.1)‖⁻¹ ^ cumGap Δ x.1) (fun _ ↦ rfl)]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hτ_eq k]
  let a : Fin n → ℝ := fun k ↦ ‖lam (eT k).1‖⁻¹
  have ha_pos : ∀ k, 0 < a k := fun k ↦ inv_pos.mpr (lt_trans zero_lt_one (hunst _))
  have ha_mono : ∀ x y : Fin n, x ≤ y → a x ≤ a y := fun x y hxy ↦
    inv_anti₀ (lt_trans zero_lt_one (hunst _)) (hanti _ _ (eT.monotone hxy))
  have he_mono : ∀ x y : Fin n, x ≤ y → cumGap Δ (eS x).1 ≤ cumGap Δ (eS y).1 := fun x y hxy ↦
    cumGap_monotone Δ (eS.monotone hxy)
  rw [hLHS]
  refine (prod_pow_le_prod_pow_of_monotone ha_pos ha_mono he_mono τ).trans
    (Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (ha_pos k).le _) fun k _ ↦ ?_)
  have hSm : StrictMono (fun u : Fin n ↦ (eS u).1) := fun _ _ h ↦ eS.strictMono h
  have hTm : StrictMono (fun u : Fin n ↦ (eT u).1) := fun _ _ h ↦ eT.strictMono h
  calc a k ^ cumGap Δ (eS k).1
      ≤ a k ^ cumGap Δ k.castSucc :=
        pow_le_pow_of_le_one (ha_pos k).le (inv_le_one_of_one_le₀ (hunst _).le)
          (cumGap_monotone Δ (Fin.le_def.mpr (strictMono_nat_le hSm k)))
    _ ≤ ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc :=
        pow_le_pow_left₀ (ha_pos k).le (inv_anti₀ (lt_trans zero_lt_one (hunst _))
          (hanti _ _ (Fin.le_def.mpr (strictMono_fin_le_succ hTm k)))) _

private lemma posSemidef_entry_norm_sq_le {n 𝕜 : Type*} [Finite n] [RCLike 𝕜]
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) (i j : n) :
    ‖M i j‖ ^ 2 ≤ RCLike.re (M i i) * RCLike.re (M j j) := by
  classical
  have := Fintype.ofFinite n
  have hMii : 0 ≤ RCLike.re (M i i) := by
    have := hM.diag_nonneg (i := i); rw [RCLike.nonneg_iff] at this; exact this.1
  have hMjj : 0 ≤ RCLike.re (M j j) := by
    have := hM.diag_nonneg (i := j); rw [RCLike.nonneg_iff] at this; exact this.1
  by_cases hij : i = j
  · subst hij
    have him : RCLike.im (M i i) = 0 := by
      have := hM.diag_nonneg (i := i); rw [RCLike.nonneg_iff] at this; exact this.2
    have hnorm : ‖M i i‖ = RCLike.re (M i i) := by
      have hsq : ‖M i i‖ ^ 2 = RCLike.re (M i i) ^ 2 := by
        rw [RCLike.norm_sq_eq_def, him, mul_zero, add_zero, sq]
      have habs : |‖M i i‖| = RCLike.re (M i i) := by
        have := (sq_eq_sq₀ (norm_nonneg (M i i)) hMii).mp hsq
        rwa [abs_of_nonneg (norm_nonneg (M i i))]
      linarith [habs, abs_of_nonneg (norm_nonneg (M i i))]
    rw [hnorm, sq]
  · have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * RCLike.re (M i i) - 2 * t * ‖M i j‖ ^ 2 +
        ‖M i j‖ ^ 2 * RCLike.re (M j j) := fun t ↦ by
      let v : n → 𝕜 := (t : 𝕜) • Pi.single i 1 - (M j i) • Pi.single j 1
      have hv := RCLike.nonneg_iff.mp (hM.2 (Finsupp.onFinset Finset.univ v
        fun _ _ ↦ Finset.mem_univ _))
      have hsum_eq : (Finsupp.onFinset Finset.univ v fun _ _ ↦ Finset.mem_univ _).sum
          (fun a xa ↦ (Finsupp.onFinset Finset.univ v fun _ _ ↦ Finset.mem_univ _).sum
            fun b xb ↦ star xa * M a b * xb) =
          (t : 𝕜) * star (t : 𝕜) * M i i - (t : 𝕜) * M j i * M i j -
            star (t : 𝕜) * star (M j i) * M j i + star (M j i) * M j i * M j j := by
        have hF1 : (Finsupp.onFinset Finset.univ v fun _ _ ↦ Finset.mem_univ _).sum
            (fun a xa ↦ (Finsupp.onFinset Finset.univ v fun _ _ ↦ Finset.mem_univ _).sum
              fun b xb ↦ star xa * M a b * xb) =
            ∑ a : n, ∑ b : n, star (v a) * M a b * v b := by
          rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
          simp
        rw [hF1]
        have hzero_a : ∀ a ∈ Finset.univ, a ≠ i ∧ a ≠ j →
            (∑ b : n, star (v a) * M a b * v b) = 0 := fun a _ ⟨ha1, ha2⟩ ↦
          Finset.sum_eq_zero fun b _ ↦ by
            have hva : v a = 0 := by
              change (t : 𝕜) * (Pi.single i (1 : 𝕜) : n → 𝕜) a -
                M j i * (Pi.single j (1 : 𝕜) : n → 𝕜) a = 0
              rw [Pi.single_eq_of_ne ha1, Pi.single_eq_of_ne ha2, mul_zero, mul_zero, sub_zero]
            rw [hva, star_zero, zero_mul, zero_mul]
        have hv0 : ∀ b : n, b ≠ i ∧ b ≠ j → v b = 0 := fun b ⟨hb1, hb2⟩ ↦ by
          change (t : 𝕜) * (Pi.single i (1 : 𝕜) : n → 𝕜) b -
            M j i * (Pi.single j (1 : 𝕜) : n → 𝕜) b = 0
          rw [Pi.single_eq_of_ne hb1, Pi.single_eq_of_ne hb2, mul_zero, mul_zero, sub_zero]
        have hsum_pair : ∀ (g : n → 𝕜), (∀ x : n, x ≠ i ∧ x ≠ j → g x = 0) →
            (∑ x : n, g x) = g i + g j := fun g hg ↦
          Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij
            fun x _ hne ↦ hg x hne
        have hsum_ab : ∑ a : n, ∑ b : n, star (v a) * M a b * v b =
            (∑ b : n, star (v i) * M i b * v b) + (∑ b : n, star (v j) * M j b * v b) :=
          hsum_pair _ fun a ha ↦ hzero_a a (Finset.mem_univ a) ha
        have hrow_i : ∑ b : n, star (v i) * M i b * v b =
            star (v i) * M i i * v i + star (v i) * M i j * v j :=
          hsum_pair _ fun b hb ↦ by rw [hv0 b hb, mul_zero]
        have hrow_j : ∑ b : n, star (v j) * M j b * v b =
            star (v j) * M j i * v i + star (v j) * M j j * v j :=
          hsum_pair _ fun b hb ↦ by rw [hv0 b hb, mul_zero]
        have hvi : v i = (t : 𝕜) := by
          change (t : 𝕜) * (Pi.single i (1 : 𝕜) : n → 𝕜) i -
            M j i * (Pi.single j (1 : 𝕜) : n → 𝕜) i = (t : 𝕜)
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, mul_one, mul_zero, sub_zero]
        have hvj : v j = -M j i := by
          change (t : 𝕜) * (Pi.single i (1 : 𝕜) : n → 𝕜) j -
            M j i * (Pi.single j (1 : 𝕜) : n → 𝕜) j = -M j i
          rw [Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, mul_zero, mul_one, zero_sub]
        rw [hsum_ab, hrow_i, hrow_j, hvi, hvj, star_neg,
          show star (t : 𝕜) = (t : 𝕜) from RCLike.conj_ofReal t]
        ring
      have hMji : M j i = star (M i j) := (hM.1.apply j i).symm
      have hnorm_sq : star (M i j) * M i j = ((‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
        rw [mul_comm, show star (M i j) = starRingEnd 𝕜 (M i j) from rfl, RCLike.mul_conj,
          ← RCLike.ofReal_pow]
      have hnorm_sq2 : star (M j i) * M j i = ((‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
        rw [hMji, star_star, mul_comm, hnorm_sq]
      have hstar_t : star (t : 𝕜) = (t : 𝕜) := RCLike.conj_ofReal t
      have hre : RCLike.re ((t : 𝕜) * star (t : 𝕜) * M i i - (t : 𝕜) * M j i * M i j -
          star (t : 𝕜) * star (M j i) * M j i + star (M j i) * M j i * M j j) =
          t ^ 2 * RCLike.re (M i i) - 2 * t * ‖M i j‖ ^ 2 + ‖M i j‖ ^ 2 * RCLike.re (M j j) := by
        have h1 : (t : 𝕜) * M j i * M i j = (t : 𝕜) * ((‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
          rw [mul_assoc, hMji, hnorm_sq]
        have h2 : star (t : 𝕜) * star (M j i) * M j i = (t : 𝕜) * ((‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
          rw [hstar_t, mul_assoc, hnorm_sq2]
        have h3 : star (M j i) * M j i * M j j = ((‖M i j‖ ^ 2 : ℝ) : 𝕜) * M j j := by
          rw [hnorm_sq2]
        have h4 : (t : 𝕜) * star (t : 𝕜) * M i i = ((t ^ 2 : ℝ) : 𝕜) * M i i := by
          rw [hstar_t]; norm_cast; rw [sq]
        rw [h1, h2, h3, h4]
        simp only [map_add, map_sub, RCLike.re_ofReal_mul, RCLike.ofReal_re]; ring
      rw [hsum_eq, hre] at hv; exact hv.1
    by_cases hjj0 : RCLike.re (M j j) = 0
    · have h0 : ‖M i j‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖M i j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        let t : ℝ := ‖M i j‖ ^ 2 / (1 + RCLike.re (M i i))
        have ht_pos : 0 < t := div_pos (sq_pos_of_pos hpos) (by linarith)
        have hq := hquad t
        rw [hjj0, mul_zero, add_zero] at hq
        have h1 : t * RCLike.re (M i i) ≤ ‖M i j‖ ^ 2 := by
          rw [show t * RCLike.re (M i i) =
              ‖M i j‖ ^ 2 * (RCLike.re (M i i) / (1 + RCLike.re (M i i))) by dsimp [t]; ring]
          exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (by linarith)).mpr (by linarith))
        nlinarith [sq_pos_of_pos hpos]
      rw [h0, zero_pow two_ne_zero]; exact mul_nonneg hMii hMjj
    · have hjj_pos : 0 < RCLike.re (M j j) := lt_of_le_of_ne hMjj (Ne.symm hjj0)
      nlinarith [hquad (RCLike.re (M j j))]

private lemma posSemidef_le_smul_one_imp_entry_norm_le {n 𝕜 : Type*} [Finite n] [DecidableEq n]
    [RCLike 𝕜] {M : Matrix n n 𝕜} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hle : M ≤ (c : 𝕜) • (1 : Matrix n n 𝕜)) (i j : n) : ‖M i j‖ ≤ c := by
  have := Fintype.ofFinite n
  have hdiag : ∀ k : n, RCLike.re (M k k) ≤ c := fun k ↦ by
    have hd := (le_iff.mp hle).diag_nonneg (i := k)
    rw [RCLike.nonneg_iff, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, map_sub, RCLike.ofReal_re, sub_nonneg] at hd
    exact hd.1
  have hjj : 0 ≤ RCLike.re (M j j) := by
    have := hM.diag_nonneg (i := j); rw [RCLike.nonneg_iff] at this; exact this.1
  have hsq : ‖M i j‖ ^ 2 ≤ c ^ 2 :=
    (posSemidef_entry_norm_sq_le hM i j).trans
      (by rw [sq]; exact mul_le_mul (hdiag i) (hdiag j) hjj hc)
  exact (abs_le_of_sq_le_sq' hsq hc).2

private lemma diagonal_inv_eq {n : Type*} [Fintype n] [DecidableEq n] {lam : n → ℂ}
    (hlam : ∀ i : n, lam i ≠ 0) :
    (diagonal lam)⁻¹ = diagonal (fun i ↦ (lam i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [hlam i]
  · simp [hij]

private lemma infoSum_lower_bound_of_dual {n : ℕ} {m : Type*} [Fintype m]
    (lam : Fin (n + 1) → ℂ) (hlam_ne : ∀ k, lam k ≠ 0) (C : Matrix m (Fin (n + 1)) ℂ)
    (L : Matrix (Fin (n + 1)) m ℂ) (Δ : Fin (n + 1) → ℕ) :
    let n_l : ℝ := 1 + ∑ j : Fin (n + 1), ∑ k : m, ‖L j k‖ ^ 2
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := scaledExpMatrix (L * C) lam (cumGap Δ)
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      ∑ j : Fin (n + 1), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
        ((diagonal lam)⁻¹ ^ cumGap Δ j))
    0 < n_l ∧ ((n_l⁻¹ : ℝ) : ℂ) • (Uᴴ * U) ≤ S := by
  classical
  intro n_l U S
  have hn_l_pos : 0 < n_l := by positivity
  refine ⟨hn_l_pos, ?_⟩
  have hL_le : ∀ j : Fin (n + 1),
      ((Matrix.of (fun (_ : Fin 1) k ↦ L j k))ᴴ * Matrix.of (fun (_ : Fin 1) k ↦ L j k)) ≤
        (n_l : ℂ) • (1 : Matrix m m ℂ) := fun j ↦ by
    let rj : Matrix (Fin 1) m ℂ := Matrix.of (fun _ k ↦ L j k)
    have hrj_psd : (rjᴴ * rj).PosSemidef := posSemidef_conjTranspose_mul_self rj
    have htr : Complex.re (rjᴴ * rj).trace ≤ n_l := by
      have htr_eq : Complex.re (rjᴴ * rj).trace = ∑ k : m, ‖L j k‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
          Fintype.sum_unique]
        change (∑ x : m, star (rj 0 x) * rj 0 x).re = ∑ k : m, ‖L j k‖ ^ 2
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hterm_sq : star (rj 0 k) * rj 0 k = ((‖L j k‖ ^ 2 : ℝ) : ℂ) := by
          simp only [rj, of_apply, mul_comm, show star (L j k) = starRingEnd ℂ (L j k) from rfl,
            RCLike.mul_conj]
          norm_cast
        rw [hterm_sq, Complex.ofReal_re]
      rw [htr_eq]
      have hj_le : ∑ k : m, ‖L j k‖ ^ 2 ≤ ∑ j' : Fin (n + 1), ∑ k : m, ‖L j' k‖ ^ 2 :=
        Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖L j' k‖)
          (Finset.mem_univ j)
      change ∑ k : m, ‖L j k‖ ^ 2 ≤ 1 + ∑ j' : Fin (n + 1), ∑ k : m, ‖L j' k‖ ^ 2
      linarith
    have hle2 : (Complex.re (rjᴴ * rj).trace : ℂ) • (1 : Matrix m m ℂ) ≤
        (n_l : ℂ) • (1 : Matrix m m ℂ) := by
      rw [le_iff, ← sub_smul, ← Complex.ofReal_sub]
      exact PosSemidef.one.smul (ofReal_nonneg_rclike (sub_nonneg.mpr htr))
    exact (posSemidef_le_re_trace_smul_one hrj_psd).trans hle2
  have hterm : ∀ j : Fin (n + 1),
      (Matrix.of (fun (_ : Fin 1) c ↦ U j c))ᴴ * Matrix.of (fun (_ : Fin 1) c ↦ U j c) ≤
        (n_l : ℂ) • (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j)) := fun j ↦ by
    let B : Matrix m (Fin (n + 1)) ℂ := C * ((diagonal lam)⁻¹ ^ cumGap Δ j)
    let rj : Matrix (Fin 1) m ℂ := Matrix.of (fun _ k ↦ L j k)
    have hconj : Bᴴ * (rjᴴ * rj) * B ≤ Bᴴ * ((n_l : ℂ) • (1 : Matrix m m ℂ)) * B := by
      rw [le_iff]
      have hdiff : Bᴴ * ((n_l : ℂ) • (1 : Matrix m m ℂ)) * B - Bᴴ * (rjᴴ * rj) * B =
          Bᴴ * ((n_l : ℂ) • (1 : Matrix m m ℂ) - rjᴴ * rj) * B := by
        calc Bᴴ * ((n_l : ℂ) • (1 : Matrix m m ℂ)) * B - Bᴴ * (rjᴴ * rj) * B
            = Bᴴ * ((n_l : ℂ) • (1 : Matrix m m ℂ) * B - (rjᴴ * rj) * B) := by
              rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = Bᴴ * ((n_l : ℂ) • (1 : Matrix m m ℂ) - rjᴴ * rj) * B := by
              rw [← Matrix.sub_mul, Matrix.mul_assoc]
      rw [hdiff]
      exact (le_iff.mp (hL_le j)).conjTranspose_mul_mul_same B
    have hrB : rj * B = Matrix.of (fun (_ : Fin 1) c ↦ U j c) := by
      have hrB_entry : ∀ c : Fin (n + 1),
          (rj * B) 0 c = (Matrix.of (fun (_ : Fin 1) c ↦ U j c)) 0 c := fun c ↦ by
        simp only [rj, B, Matrix.mul_apply, of_apply, U, scaledExpMatrix_apply,
          diagonal_inv_eq hlam_ne, diagonal_pow]
        calc ∑ x : m, L j x *
                ∑ y : Fin (n + 1), C x y * diagonal (fun i ↦ (lam i)⁻¹ ^ cumGap Δ j) y c
            = ∑ x : m, L j x * (C x c * (lam c)⁻¹ ^ cumGap Δ j) :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [Finset.sum_eq_single c (fun y _ hy ↦ by simp [diagonal_apply_ne _ hy])
                  (fun hc ↦ absurd (Finset.mem_univ c) hc)]
                simp
          _ = (∑ x : m, L j x * C x c) * (lam c)⁻¹ ^ cumGap Δ j := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
      ext r c; fin_cases r; exact hrB_entry c
    have hLHS : Bᴴ * (rjᴴ * rj) * B =
        (Matrix.of (fun (_ : Fin 1) c ↦ U j c))ᴴ * Matrix.of (fun (_ : Fin 1) c ↦ U j c) := by
      rw [← hrB]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    have hRHS : Bᴴ * ((n_l : ℂ) • (1 : Matrix m m ℂ)) * B =
        (n_l : ℂ) • (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      congr 1; simp only [B, conjTranspose_mul, Matrix.mul_assoc]
    rwa [hLHS, hRHS] at hconj
  have hsum_le : Uᴴ * U ≤ (n_l : ℂ) • S := by
    have hU_sum : Uᴴ * U = ∑ j : Fin (n + 1),
        (Matrix.of (fun (_ : Fin 1) c ↦ U j c))ᴴ * Matrix.of (fun (_ : Fin 1) c ↦ U j c) := by
      ext r c; simp [Matrix.mul_apply, Matrix.sum_apply]
    rw [hU_sum, Finset.smul_sum, le_iff, ← Finset.sum_sub_distrib]
    exact posSemidef_sum Finset.univ fun j _ ↦ hterm j
  rw [le_iff]
  have hscaled := (le_iff.mp hsum_le).smul
    (ofReal_nonneg_rclike (𝕜 := ℂ) (inv_pos.mpr hn_l_pos).le)
  have h1 : (((n_l⁻¹ : ℝ) : ℂ) • ((n_l : ℂ) • S - Uᴴ * U)) =
      S - ((n_l⁻¹ : ℝ) : ℂ) • (Uᴴ * U) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_l_pos.ne',
      Complex.ofReal_one, one_smul]
  rwa [← h1]

private lemma scaledExpMatrix_inv_entry_bound {n : ℕ} (lam : Fin (n + 1) → ℂ)
    (hunst : ∀ i : Fin (n + 1), 1 < ‖lam i‖)
    (hanti : ∀ a b : Fin (n + 1), a ≤ b → ‖lam b‖ ≤ ‖lam a‖)
    (l : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Δ : Fin (n + 1) → ℕ)
    (hball : ‖(scaledExpMatrix l lam (cumGap Δ)).det /
      (∏ k : Fin (n + 1), (lam k)⁻¹ ^ cumGap Δ k) - 1‖ < 1 / 2) :
    let M_l : ℝ := 1 + ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), ‖l r c‖
    let ρ : ℝ := ((n + 1).factorial : ℝ) * M_l ^ n
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := scaledExpMatrix l lam (cumGap Δ)
    U.det ≠ 0 ∧ ∀ i j : Fin (n + 1),
      ‖(U⁻¹) i j‖ ≤ 2 * ρ * ∏ k : Fin (n + 1), ‖lam k‖ ^ Δ k := by
  intro M_l ρ U
  have hM_l_nn : 0 ≤ M_l := by positivity
  have hM_l_le : ∀ r c : Fin (n + 1), ‖l r c‖ ≤ M_l := fun r c ↦ by
    have h1 : ‖l r c‖ ≤ ∑ c' : Fin (n + 1), ‖l r c'‖ :=
      Finset.single_le_sum (fun c' _ ↦ norm_nonneg (l r c')) (Finset.mem_univ c)
    have h2 : (∑ c' : Fin (n + 1), ‖l r c'‖) ≤
        ∑ r' : Fin (n + 1), ∑ c' : Fin (n + 1), ‖l r' c'‖ :=
      Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun c' _ ↦ norm_nonneg (l r' c'))
        (Finset.mem_univ r)
    change ‖l r c‖ ≤ 1 + ∑ r' : Fin (n + 1), ∑ c' : Fin (n + 1), ‖l r' c'‖
    linarith
  have hlam_ne : ∀ k : Fin (n + 1), lam k ≠ 0 := fun k hk ↦ by
    have := hunst k; rw [hk, norm_zero] at this; linarith
  let P : ℂ := ∏ k : Fin (n + 1), (lam k)⁻¹ ^ cumGap Δ k
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (inv_ne_zero (hlam_ne k)))
  have hU_det_lo : ‖P‖ / 2 ≤ ‖U.det‖ := by
    have hsub : 1 - ‖U.det / P‖ ≤ ‖U.det / P - 1‖ := by
      have h := abs_le.mp (abs_norm_sub_norm_le (1 : ℂ) (U.det / P))
      simpa [norm_one, norm_sub_rev] using h.2
    have hhalf : (1 / 2 : ℝ) ≤ ‖U.det‖ / ‖P‖ := by rw [← norm_div]; linarith
    calc ‖P‖ / 2 = (1 / 2) * ‖P‖ := by ring
      _ ≤ (‖U.det‖ / ‖P‖) * ‖P‖ := mul_le_mul_of_nonneg_right hhalf hP_pos.le
      _ = ‖U.det‖ := div_mul_cancel₀ _ hP_pos.ne'
  refine ⟨norm_pos_iff.mp (lt_of_lt_of_le (half_pos hP_pos) hU_det_lo), fun i j ↦ ?_⟩
  have hO_eq : (U⁻¹) i j = U.det⁻¹ * U.adjugate i j := by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  have hadj_le : ‖U.adjugate i j‖ ≤ ρ * ∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc := by
    rw [adjugate_apply, ← det_transpose, det_apply']
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ σ : Equiv.Perm (Fin (n + 1)),
        ‖((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin (n + 1), (U.updateRow j (Pi.single i 1)) r (σ r)‖ ≤
          M_l ^ n * ∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc := fun σ ↦ by
      rw [norm_mul, show ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 by
        cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
        | inl h => simp [h]
        | inr h => simp [h], one_mul, norm_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      by_cases hσj : σ j = i
      · rw [updateRow_self, hσj, Pi.single_eq_same, norm_one, one_mul]
        calc ∏ r ∈ Finset.univ.erase j, ‖(U.updateRow j (Pi.single i 1)) r (σ r)‖
            ≤ ∏ r ∈ Finset.univ.erase j, (M_l * (‖lam (σ r)‖⁻¹ ^ cumGap Δ r)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r hr ↦ by
                rw [updateRow_ne (Finset.mem_erase.mp hr).1,
                  show U r (σ r) = l r (σ r) * (lam (σ r))⁻¹ ^ cumGap Δ r by rfl,
                  norm_mul, norm_pow, norm_inv]
                exact mul_le_mul_of_nonneg_right (hM_l_le r (σ r)) (by positivity)
          _ = M_l ^ n * ∏ r ∈ Finset.univ.erase j, ‖lam (σ r)‖⁻¹ ^ cumGap Δ r := by
              rw [Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.add_sub_cancel]
          _ ≤ M_l ^ n * ∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc :=
              mul_le_mul_of_nonneg_left (minor_perm_bound hunst hanti Δ i j σ hσj)
                (pow_nonneg hM_l_nn _)
      · rw [updateRow_self, Pi.single_eq_of_ne hσj, norm_zero, zero_mul]
        exact mul_nonneg (pow_nonneg hM_l_nn _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    calc ∑ σ : Equiv.Perm (Fin (n + 1)),
            ‖((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ r : Fin (n + 1), (U.updateRow j (Pi.single i 1)) r (σ r)‖
        ≤ ∑ _σ : Equiv.Perm (Fin (n + 1)),
            (M_l ^ n * ∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc) :=
          Finset.sum_le_sum fun σ _ ↦ hterm_le σ
      _ = ρ * ∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc := by
          simp [ρ, Fintype.card_perm, Fintype.card_fin, mul_assoc]
  have hratio_eq : (∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc) / ‖P‖ =
      ∏ k : Fin (n + 1), ‖lam k‖ ^ Δ k := by
    have hP_norm : ‖P‖ = (‖lam 0‖⁻¹ ^ Δ 0) * ∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.succ := by
      dsimp only [P]
      rw [Fin.prod_univ_succ, cumGap_zero, norm_mul, norm_pow, norm_inv, norm_prod]
      simp only [norm_pow, norm_inv]
    have htail_div : (∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc) /
        (∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.succ) =
        ∏ k : Fin n, ‖lam k.succ‖ ^ Δ k.succ := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← cumGap_castSucc_add_succ Δ k, pow_add, inv_pow, inv_pow]
      have hk_ne : ‖lam k.succ‖ ≠ 0 := (lt_trans zero_lt_one (hunst k.succ)).ne'
      field_simp
    rw [hP_norm, Fin.prod_univ_succ]
    calc (∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc) /
          (‖lam 0‖⁻¹ ^ Δ 0 * ∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.succ)
        = (‖lam 0‖⁻¹ ^ Δ 0)⁻¹ * ((∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc) /
            (∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.succ)) := by ring
      _ = ‖lam 0‖ ^ Δ 0 * ∏ k : Fin n, ‖lam k.succ‖ ^ Δ k.succ := by
          rw [htail_div, inv_pow, inv_inv]
  rw [hO_eq, norm_mul, norm_inv, inv_mul_eq_div]
  calc ‖U.adjugate i j‖ / ‖U.det‖
      ≤ (ρ * ∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc) / (‖P‖ / 2) :=
        div_le_div₀ (by positivity) hadj_le (half_pos hP_pos) hU_det_lo
    _ = 2 * ρ * ((∏ k : Fin n, ‖lam k.succ‖⁻¹ ^ cumGap Δ k.castSucc) / ‖P‖) := by ring
    _ = 2 * ρ * ∏ k : Fin (n + 1), ‖lam k‖ ^ Δ k := by rw [hratio_eq]

private lemma asymptotics_ordered_core {n : ℕ} {m : Type*} [Fintype m]
    (lam : Fin (n + 1) → ℂ) (C : Matrix m (Fin (n + 1)) ℂ)
    (hnd : IsNonDegenerateSystem lam C) (hunst : ∀ i : Fin (n + 1), 1 < ‖lam i‖)
    (hanti : ∀ a b : Fin (n + 1), a ≤ b → ‖lam b‖ ≤ ‖lam a‖) :
    ∃ β > (0 : ℝ), ∀ᶠ Δ : Fin (n + 1) → ℕ in Filter.pi (fun _ ↦ Filter.atTop),
      (∑ j : Fin (n + 1), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
        ((diagonal lam)⁻¹ ^ cumGap Δ j))).PosDef ∧
      (∑ j : Fin (n + 1), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
        ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ ≤
        ((β * ∏ j : Fin (n + 1), ‖lam j‖ ^ (2 * Δ j) : ℝ) : ℂ) •
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  obtain ⟨L, hL1, hL0⟩ := lemma_gaussianelimination hnd
  let l : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := L * C
  let n_l : ℝ := 1 + ∑ j : Fin (n + 1), ∑ k : m, ‖L j k‖ ^ 2
  let M_l : ℝ := 1 + ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), ‖l r c‖
  let ρ : ℝ := ((n + 1).factorial : ℝ) * M_l ^ n
  let β : ℝ := n_l * ((n + 1) ^ 2 : ℝ) * (2 * ρ) ^ 2
  have hn_l_pos : 0 < n_l := by positivity
  have hρ_pos : 0 < ρ := by positivity
  have hβ_pos : 0 < β := by positivity
  have hlam_ne : ∀ k : Fin (n + 1), lam k ≠ 0 := fun k hk ↦ by
    have := hunst k; rw [hk, norm_zero] at this; linarith
  have hdet_lim := lemma_determinant lam hlam_ne hanti l hL1
    fun i j hij hnorm ↦ hL0 i j hnorm hij.symm
  have hev_det : ∀ᶠ Δ : Fin (n + 1) → ℕ in Filter.pi (fun _ ↦ Filter.atTop),
      ‖(scaledExpMatrix l lam (cumGap Δ)).det /
        (∏ k : Fin (n + 1), (lam k)⁻¹ ^ cumGap Δ k) - 1‖ < 1 / 2 := by
    simpa [Complex.dist_eq] using (Metric.tendsto_nhds.mp hdet_lim) (1 / 2) (by norm_num)
  refine ⟨β, hβ_pos, hev_det.mono fun Δ hΔ_ball ↦ ?_⟩
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    ∑ j : Fin (n + 1), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
      ((diagonal lam)⁻¹ ^ cumGap Δ j))
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := scaledExpMatrix l lam (cumGap Δ)
  obtain ⟨hU_det_ne, hO_entry⟩ := scaledExpMatrix_inv_entry_bound lam hunst hanti l Δ hΔ_ball
  have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hU_det_ne)
  have hUU_pd : (Uᴴ * U).PosDef :=
    PosDef.conjTranspose_mul_self U (mulVec_injective_iff_isUnit.mpr hU_unit)
  have hS_ge : ((n_l⁻¹ : ℝ) : ℂ) • (Uᴴ * U) ≤ S :=
    (infoSum_lower_bound_of_dual lam hlam_ne C L Δ).2
  have hleft_pd : (((n_l⁻¹ : ℝ) : ℂ) • (Uᴴ * U)).PosDef :=
    hUU_pd.smul (ofReal_pos_rclike (inv_pos.mpr hn_l_pos))
  have hS_pd : S.PosDef := add_sub_cancel (((n_l⁻¹ : ℝ) : ℂ) • (Uᴴ * U)) S ▸
    hleft_pd.add_posSemidef hS_ge
  refine ⟨hS_pd, ?_⟩
  have hSinv_le := inv_le_inv_of_posDef hleft_pd hS_ge
  have hleft_inv : (((n_l⁻¹ : ℝ) : ℂ) • (Uᴴ * U))⁻¹ = (n_l : ℂ) • (U⁻¹ * (U⁻¹)ᴴ) := by
    have hUU_det := (Matrix.isUnit_iff_isUnit_det _).mp hUU_pd.isUnit
    have hinv_UU : (Uᴴ * U)⁻¹ = U⁻¹ * (U⁻¹)ᴴ := by
      refine Matrix.inv_eq_right_inv ?_
      have h1 : U * U⁻¹ = 1 := mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU_det_ne)
      have h2 : Uᴴ * (U⁻¹)ᴴ = 1 := by
        simpa only [conjTranspose_mul, conjTranspose_one] using
          congrArg conjTranspose (nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU_det_ne))
      calc (Uᴴ * U) * (U⁻¹ * (U⁻¹)ᴴ) = Uᴴ * (U * U⁻¹) * (U⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, h2]
    rw [← hinv_UU]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hn_l_pos.ne', Complex.ofReal_one, one_smul,
      mul_nonsing_inv (Uᴴ * U) hUU_det]
  rw [hleft_inv] at hSinv_le
  let O : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U⁻¹
  have hOO_psd : (O * Oᴴ).PosSemidef := posSemidef_self_mul_conjTranspose O
  have htr_le : Complex.re (O * Oᴴ).trace ≤
      ((n + 1) ^ 2 : ℝ) * (2 * ρ) ^ 2 * ∏ k : Fin (n + 1), ‖lam k‖ ^ (2 * Δ k) := by
    have htr_eq : Complex.re (O * Oᴴ).trace =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖O i j‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm_sq : ∀ i j : Fin (n + 1), O i j * star (O i j) = ((‖O i j‖ ^ 2 : ℝ) : ℂ) :=
        fun i j ↦ by
          rw [show star (O i j) = starRingEnd ℂ (O i j) from rfl, RCLike.mul_conj]
          norm_cast
      simp_rw [hterm_sq, Complex.ofReal_re]
    have hprod_sq : (∏ k : Fin (n + 1), ‖lam k‖ ^ Δ k) ^ 2 =
        ∏ k : Fin (n + 1), ‖lam k‖ ^ (2 * Δ k) := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun k _ ↦ by rw [← pow_mul, mul_comm 2]
    rw [htr_eq]
    calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖O i j‖ ^ 2
        ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1),
            ((2 * ρ) ^ 2 * ∏ k : Fin (n + 1), ‖lam k‖ ^ (2 * Δ k)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have h1 := sq_le_sq' (by linarith [norm_nonneg (O i j),
              show 0 ≤ 2 * ρ * ∏ k : Fin (n + 1), ‖lam k‖ ^ Δ k by positivity]) (hO_entry i j)
            rwa [mul_pow, hprod_sq] at h1
      _ = ((n + 1) ^ 2 : ℝ) * (2 * ρ) ^ 2 * ∏ k : Fin (n + 1), ‖lam k‖ ^ (2 * Δ k) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
  have h1 := posSemidef_le_re_trace_smul_one hOO_psd
  have h2 : (n_l : ℂ) • (O * Oᴴ) ≤ (n_l : ℂ) • ((Complex.re (O * Oᴴ).trace : ℂ) •
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
    rw [le_iff, ← smul_sub]
    exact (le_iff.mp h1).smul (ofReal_nonneg_rclike hn_l_pos.le)
  have h3 : (n_l : ℂ) • ((Complex.re (O * Oᴴ).trace : ℂ) •
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ≤
      ((β * ∏ j : Fin (n + 1), ‖lam j‖ ^ (2 * Δ j) : ℝ) : ℂ) •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    rw [smul_smul, ← Complex.ofReal_mul, le_iff, ← sub_smul, ← Complex.ofReal_sub]
    refine PosSemidef.one.smul (ofReal_nonneg_rclike (sub_nonneg.mpr ?_))
    calc n_l * Complex.re (O * Oᴴ).trace
        ≤ n_l * (((n + 1) ^ 2 : ℝ) * (2 * ρ) ^ 2 * ∏ k : Fin (n + 1), ‖lam k‖ ^ (2 * Δ k)) :=
          mul_le_mul_of_nonneg_left htr_le hn_l_pos.le
      _ = β * ∏ j : Fin (n + 1), ‖lam j‖ ^ (2 * Δ j) := by dsimp [β]; ring
  exact hSinv_le.trans (h2.trans h3)

private lemma asymptotics_limsup_bounds {d' : ℕ} {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (lam : n → ℂ) (C : Matrix m n ℂ) (e : Fin d' ≃ n)
    (hunst_e : ∀ j : Fin d', 1 < ‖lam (e j)‖) {β : ℝ} (hβ : 0 < β)
    (hev : ∀ᶠ Δ : Fin d' → ℕ in Filter.pi (fun _ ↦ Filter.atTop),
      (∑ j : Fin d', (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
        ((diagonal lam)⁻¹ ^ cumGap Δ j))).PosDef ∧
      (∑ j : Fin d', (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
        ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ ≤
        ((β * ∏ j : Fin d', ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
          (1 : Matrix n n ℂ)) :
    (∀ v : n → ℂ, (∑ k : n, ‖v k‖ ^ 2 ≤ 1) →
      Filter.limsup (fun Δ : Fin d' → ℕ ↦
        Complex.re (star v ⬝ᵥ ((∑ j : Fin d', (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ *
          Cᴴ * C * ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ *ᵥ v)) /
          ∏ j : Fin d', ‖lam (e j)‖ ^ (2 * Δ j))
        (Filter.pi fun _ ↦ Filter.atTop) ≤ β) ∧
    (∀ i j : n,
      Filter.limsup (fun Δ : Fin d' → ℕ ↦
        ‖(∑ k : Fin d', (((diagonal lam)⁻¹ ^ cumGap Δ k)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ k)))⁻¹ i j‖ /
          ∏ k : Fin d', ‖lam (e k)‖ ^ (2 * Δ k))
        (Filter.pi fun _ ↦ Filter.atTop) ≤ β) := by
  have hden_pos : ∀ Δ : Fin d' → ℕ,
      0 < ∏ j : Fin d', ‖lam (e j)‖ ^ (2 * Δ j) := fun Δ ↦
    Finset.prod_pos fun j _ ↦ pow_pos (lt_trans zero_lt_one (hunst_e j)) _
  refine ⟨fun v hv ↦ ?_, fun i j ↦ ?_⟩
  · have hquad_ev : ∀ᶠ Δ : Fin d' → ℕ in Filter.pi (fun _ ↦ Filter.atTop),
        0 ≤ Complex.re (star v ⬝ᵥ ((∑ j : Fin d', (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ *ᵥ v)) / ∏ j : Fin d', ‖lam (e j)‖ ^ (2 * Δ j) ∧
        Complex.re (star v ⬝ᵥ ((∑ j : Fin d', (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ *ᵥ v)) /
            ∏ j : Fin d', ‖lam (e j)‖ ^ (2 * Δ j) ≤ β := by
      refine hev.mono fun Δ ⟨hS_pd, hle⟩ ↦ ?_
      have h0 := hS_pd.inv.posSemidef.re_dotProduct_nonneg v
      have hdiff_nn := (le_iff.mp hle).re_dotProduct_nonneg v
      have hsmul_re : Complex.re (star v ⬝ᵥ ((((β * ∏ j : Fin d',
          ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) *ᵥ v)) =
          (β * ∏ j : Fin d', ‖lam (e j)‖ ^ (2 * Δ j)) * ∑ k : n, ‖v k‖ ^ 2 := by
        rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        congr 1; simp only [dotProduct]
        change (∑ x : n, star (v x) * v x).re = ∑ k : n, ‖v k‖ ^ 2
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hvk : star (v k) * v k = ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm (star (v k)), show star (v k) = starRingEnd ℂ (v k) from rfl,
            RCLike.mul_conj]; norm_cast
        rw [hvk, Complex.ofReal_re]
      rw [sub_mulVec, dotProduct_sub] at hdiff_nn
      change 0 ≤ (star v ⬝ᵥ (((β * ∏ j : Fin d', ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
        (1 : Matrix n n ℂ)) *ᵥ v - star v ⬝ᵥ ((∑ j : Fin d', (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ *
          Cᴴ * C * ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ *ᵥ v)).re at hdiff_nn
      rw [Complex.sub_re] at hdiff_nn; change 0 ≤ Complex.re _ - _ at hdiff_nn
      rw [hsmul_re, sub_nonneg] at hdiff_nn
      refine ⟨div_nonneg h0 (hden_pos Δ).le, (div_le_iff₀ (hden_pos Δ)).mpr ?_⟩
      calc Complex.re (star v ⬝ᵥ ((∑ j : Fin d', (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
              ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ *ᵥ v))
          ≤ (β * ∏ j : Fin d', ‖lam (e j)‖ ^ (2 * Δ j)) * ∑ k : n, ‖v k‖ ^ 2 := hdiff_nn
        _ ≤ (β * ∏ j : Fin d', ‖lam (e j)‖ ^ (2 * Δ j)) * 1 :=
            mul_le_mul_of_nonneg_left hv (mul_nonneg hβ.le (hden_pos Δ).le)
        _ = β * ∏ j : Fin d', ‖lam (e j)‖ ^ (2 * Δ j) := mul_one _
    exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le _
      (hquad_ev.mono fun _ h ↦ h.1)) (hquad_ev.mono fun _ h ↦ h.2)
  · have hent_ev : ∀ᶠ Δ : Fin d' → ℕ in Filter.pi (fun _ ↦ Filter.atTop),
        0 ≤ ‖(∑ k : Fin d', (((diagonal lam)⁻¹ ^ cumGap Δ k)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ k)))⁻¹ i j‖ / ∏ k : Fin d', ‖lam (e k)‖ ^ (2 * Δ k) ∧
        ‖(∑ k : Fin d', (((diagonal lam)⁻¹ ^ cumGap Δ k)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ k)))⁻¹ i j‖ /
            ∏ k : Fin d', ‖lam (e k)‖ ^ (2 * Δ k) ≤ β := by
      refine hev.mono fun Δ ⟨hS_pd, hle⟩ ↦ ⟨div_nonneg (norm_nonneg _) (hden_pos Δ).le, ?_⟩
      rw [div_le_iff₀ (hden_pos Δ)]
      exact posSemidef_le_smul_one_imp_entry_norm_le hS_pd.inv.posSemidef
        (mul_nonneg hβ.le (hden_pos Δ).le) hle i j
    exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le _
      (hent_ev.mono fun _ h ↦ h.1)) (hent_ev.mono fun _ h ↦ h.2)

/-- Ordered `Fin d` eventual asymptotic information-matrix bound, together with the `limsup`
bounds on normalized quadratic forms and matrix entries. -/
theorem lemma_asymptotics_ordered {d : ℕ} {m : Type*} [Fintype m]
    (lam : Fin d → ℂ) (C : Matrix m (Fin d) ℂ)
    (hnd : IsNonDegenerateSystem lam C) (hunst : ∀ i : Fin d, 1 < ‖lam i‖)
    (hanti : ∀ a b : Fin d, a ≤ b → ‖lam b‖ ≤ ‖lam a‖) :
    ∃ β > (0 : ℝ),
      (∀ᶠ Δ : Fin d → ℕ in Filter.pi (fun _ ↦ Filter.atTop),
        (∑ j : Fin d, (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j))).PosDef ∧
        (∑ j : Fin d, (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ ≤
          ((β * ∏ j : Fin d, ‖lam j‖ ^ (2 * Δ j) : ℝ) : ℂ) •
            (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
      (∀ v : Fin d → ℂ, (∑ k : Fin d, ‖v k‖ ^ 2 ≤ 1) →
        Filter.limsup (fun Δ : Fin d → ℕ ↦
          Complex.re (star v ⬝ᵥ ((∑ j : Fin d, (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
            ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ *ᵥ v)) /
            ∏ j : Fin d, ‖lam j‖ ^ (2 * Δ j))
          (Filter.pi fun _ ↦ Filter.atTop) ≤ β) ∧
      (∀ i j : Fin d,
        Filter.limsup (fun Δ : Fin d → ℕ ↦
          ‖(∑ k : Fin d, (((diagonal lam)⁻¹ ^ cumGap Δ k)ᴴ * Cᴴ * C *
            ((diagonal lam)⁻¹ ^ cumGap Δ k)))⁻¹ i j‖ /
            ∏ k : Fin d, ‖lam k‖ ^ (2 * Δ k))
          (Filter.pi fun _ ↦ Filter.atTop) ≤ β) := by
  have hev_ex : ∃ β > (0 : ℝ), ∀ᶠ Δ : Fin d → ℕ in Filter.pi (fun _ ↦ Filter.atTop),
      (∑ j : Fin d, (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
        ((diagonal lam)⁻¹ ^ cumGap Δ j))).PosDef ∧
      (∑ j : Fin d, (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
        ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ ≤
        ((β * ∏ j : Fin d, ‖lam j‖ ^ (2 * Δ j) : ℝ) : ℂ) •
          (1 : Matrix (Fin d) (Fin d) ℂ) := by
    cases d with
    | zero =>
      refine ⟨1, zero_lt_one, Eventually.of_forall fun Δ ↦ ⟨?_, ?_⟩⟩
      · rw [Subsingleton.elim (∑ j : Fin 0, (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j))) (1 : Matrix (Fin 0) (Fin 0) ℂ)]; exact PosDef.one
      · rw [Subsingleton.elim ((∑ j : Fin 0, (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹) (((1 * ∏ j : Fin 0, ‖lam j‖ ^ (2 * Δ j) : ℝ) : ℂ) •
            (1 : Matrix (Fin 0) (Fin 0) ℂ))]
    | succ n => exact asymptotics_ordered_core lam C hnd hunst hanti
  obtain ⟨β, hβ, hev⟩ := hev_ex
  obtain ⟨hq, he⟩ := asymptotics_limsup_bounds lam C (Equiv.refl (Fin d)) hunst hβ hev
  exact ⟨β, hβ, hev, hq, he⟩

/-- Ordered `Fin d` explicit threshold form of the asymptotic information-matrix bound: there exist
`β > 0` and thresholds `ξ : Fin d → ℕ` (`1 ≤ ξ j` so `cumGap Δ` is strictly increasing) above
which the finite information matrix is positive definite and its inverse is bounded by
`β * ∏ j, ‖lam j‖ ^ (2 * Δ j) • 1`. -/
theorem lemma_asymptotics_ordered_threshold {d : ℕ} {m : Type*} [Fintype m]
    (lam : Fin d → ℂ) (C : Matrix m (Fin d) ℂ)
    (hnd : IsNonDegenerateSystem lam C) (hunst : ∀ i : Fin d, 1 < ‖lam i‖)
    (hanti : ∀ a b : Fin d, a ≤ b → ‖lam b‖ ≤ ‖lam a‖) :
    ∃ β > (0 : ℝ), ∃ ξ : Fin d → ℕ, (∀ j, 1 ≤ ξ j) ∧
      ∀ Δ : Fin d → ℕ, (∀ j, ξ j ≤ Δ j) →
        (∑ j : Fin d, (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j))).PosDef ∧
        (∑ j : Fin d, (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ ≤
          ((β * ∏ j : Fin d, ‖lam j‖ ^ (2 * Δ j) : ℝ) : ℂ) •
            (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨β, hβ, hev, _, _⟩ := lemma_asymptotics_ordered lam C hnd hunst hanti
  obtain ⟨I, _, t, ht_top, ht_sub⟩ := Filter.mem_pi.mp hev
  choose a ha using fun j : Fin d ↦ Filter.eventually_atTop.mp (ht_top j)
  refine ⟨β, hβ, fun j ↦ max 1 (a j), fun j ↦ le_max_left 1 (a j), fun Δ hΔ ↦ ?_⟩
  exact ht_sub fun j _ ↦ ha j (Δ j) ((le_max_right 1 (a j)).trans (hΔ j))

/-- Existence of a sorting equivalence `e : Fin (Fintype.card n) ≃ n` arranging `lam : n → ℂ`
in nonincreasing modulus order `a ≤ b → ‖lam (e b)‖ ≤ ‖lam (e a)‖`. -/
theorem exists_sorted_eigen_equiv {n : Type*} [Fintype n] (lam : n → ℂ) :
    ∃ e : Fin (Fintype.card n) ≃ n,
      ∀ a b : Fin (Fintype.card n), a ≤ b → ‖lam (e b)‖ ≤ ‖lam (e a)‖ := by
  let e₀ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let σ : Equiv.Perm (Fin (Fintype.card n)) := Tuple.sortDesc (fun k ↦ ‖lam (e₀ k)‖)
  exact ⟨σ.trans e₀, fun _ _ hab ↦ Tuple.antitone_sortDesc (fun k ↦ ‖lam (e₀ k)‖) hab⟩

private lemma isNonDegenerateSystem_comp_equiv {n n' m : Type*}
    (e : n' ≃ n) {lam : n → ℂ} {C : Matrix m n ℂ} (hnd : IsNonDegenerateSystem lam C) :
    IsNonDegenerateSystem (lam ∘ e) (C.submatrix id e) := by
  classical
  rw [isNonDegenerateSystem_iff]
  intro ℐ hℐ
  rw [isEquiblock_iff] at hℐ
  have hIm : IsEquiblock lam (ℐ.image e) := by
    rw [isEquiblock_iff]
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hℐ x' hx' y' hy'
  have hobs := hnd (ℐ.image e) hIm
  rw [isOneStepObservable_iff] at hobs ⊢
  intro x y hxy
  let phi : ℐ ≃ (ℐ.image e) :=
    { toFun := fun a ↦ ⟨e a.1, Finset.mem_image_of_mem e a.2⟩
      invFun := fun b ↦ ⟨e.symm b.1, by
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2
        rwa [← hab, e.symm_apply_apply]⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }
  have hmul : ∀ (v : ℐ → ℂ) (r : m),
      ((blockObs C (ℐ.image e)) *ᵥ (v ∘ phi.symm)) r = ((blockObs (C.submatrix id e) ℐ) *ᵥ v) r :=
    fun v r ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact (Fintype.sum_equiv phi (fun a ↦ blockObs (C.submatrix id e) ℐ r a * v a)
        (fun b ↦ blockObs C (ℐ.image e) r b * (v ∘ phi.symm) b) fun a ↦ by
          simp [blockObs_apply, phi]).symm
  have hxy' : (blockObs C (ℐ.image e)) *ᵥ (x ∘ phi.symm) =
      (blockObs C (ℐ.image e)) *ᵥ (y ∘ phi.symm) := by
    ext r; rw [hmul x r, hmul y r, congrFun hxy r]
  have heq := hobs hxy'; ext a; simpa using congrFun heq (phi a)

private lemma infoSum_submatrix_equiv {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (e : Fin (Fintype.card n) ≃ n) (lam : n → ℂ) (C : Matrix m n ℂ) (idx : ι → ℕ) (s : Finset ι) :
    (∑ j ∈ s, (((diagonal lam)⁻¹ ^ idx j)ᴴ * Cᴴ * C * ((diagonal lam)⁻¹ ^ idx j))).submatrix e e =
      ∑ j ∈ s, (((diagonal (lam ∘ e))⁻¹ ^ idx j)ᴴ * (C.submatrix id e)ᴴ * (C.submatrix id e) *
        ((diagonal (lam ∘ e))⁻¹ ^ idx j)) := by
  have hdiag_sub : ∀ k : ℕ, ((diagonal lam)⁻¹ ^ k).submatrix e e = (diagonal (lam ∘ e))⁻¹ ^ k := by
    intro k
    have hd : (diagonal lam).submatrix e e = diagonal (lam ∘ e) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [← hd, inv_submatrix_equiv]
    clear hd; induction k with
    | zero => ext a b; by_cases hab : a = b <;> simp [hab]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      exact (submatrix_mul_equiv ((diagonal lam)⁻¹ ^ k) (diagonal lam)⁻¹ e e e).symm
  ext a b; simp only [submatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_eq : (((diagonal lam)⁻¹ ^ idx j)ᴴ * Cᴴ * C * ((diagonal lam)⁻¹ ^ idx j)).submatrix e e =
      ((diagonal (lam ∘ e))⁻¹ ^ idx j)ᴴ * (C.submatrix id e)ᴴ * (C.submatrix id e) *
        ((diagonal (lam ∘ e))⁻¹ ^ idx j) := by
    rw [← hdiag_sub (idx j)]
    have h1 : (((diagonal lam)⁻¹ ^ idx j)ᴴ * Cᴴ * C * ((diagonal lam)⁻¹ ^ idx j)).submatrix e e =
        (((diagonal lam)⁻¹ ^ idx j)ᴴ * Cᴴ * C).submatrix e e *
          ((diagonal lam)⁻¹ ^ idx j).submatrix e e := (submatrix_mul_equiv _ _ e e e).symm
    have h2 : (((diagonal lam)⁻¹ ^ idx j)ᴴ * Cᴴ * C).submatrix e e =
        (((diagonal lam)⁻¹ ^ idx j)ᴴ * Cᴴ).submatrix e id * C.submatrix id e :=
      (submatrix_mul_equiv _ _ e (Equiv.refl m) e).symm
    have h3 : (((diagonal lam)⁻¹ ^ idx j)ᴴ * Cᴴ).submatrix e id =
        ((diagonal lam)⁻¹ ^ idx j)ᴴ.submatrix e e * Cᴴ.submatrix e id := by
      ext r c; simp only [submatrix_apply, Matrix.mul_apply, id_eq]
      exact (Fintype.sum_equiv e (fun x ↦ ((diagonal lam)⁻¹ ^ idx j)ᴴ (e r) (e x) * Cᴴ (e x) c)
        (fun y ↦ ((diagonal lam)⁻¹ ^ idx j)ᴴ (e r) y * Cᴴ y c) (fun _ ↦ rfl)).symm
    have hCh : Cᴴ.submatrix e id = (C.submatrix id e)ᴴ := by ext r c; simp
    have hdiagh : ∀ M : Matrix n n ℂ, Mᴴ.submatrix e e = (M.submatrix e e)ᴴ := fun M ↦ by
      ext r c; simp
    rw [h1, h2, h3, hCh, hdiagh]
  exact congrFun (congrFun hj_eq a) b

/-- Index-polymorphic explicit threshold form of the asymptotic information-matrix bound over an
arbitrary finite index type `n` equipped with a modulus-sorting equivalence
`e : Fin (Fintype.card n) ≃ n`. -/
theorem lemma_asymptotics_threshold {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (lam : n → ℂ) (C : Matrix m n ℂ) (hnd : IsNonDegenerateSystem lam C)
    (hunst : ∀ i : n, 1 < ‖lam i‖)
    (e : Fin (Fintype.card n) ≃ n)
    (he : ∀ a b : Fin (Fintype.card n), a ≤ b → ‖lam (e b)‖ ≤ ‖lam (e a)‖) :
    ∃ β > (0 : ℝ), ∃ ξ : Fin (Fintype.card n) → ℕ, (∀ j, 1 ≤ ξ j) ∧
      ∀ Δ : Fin (Fintype.card n) → ℕ, (∀ j, ξ j ≤ Δ j) →
        (∑ j : Fin (Fintype.card n), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j))).PosDef ∧
        (∑ j : Fin (Fintype.card n), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ ≤
          ((β * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
            (1 : Matrix n n ℂ) := by
  obtain ⟨β, hβ, ξ, hξ1, hbound⟩ := lemma_asymptotics_ordered_threshold (lam ∘ e)
    (C.submatrix id e) (isNonDegenerateSystem_comp_equiv e hnd) (fun i ↦ hunst (e i)) he
  refine ⟨β, hβ, ξ, hξ1, fun Δ hΔ ↦ ?_⟩
  obtain ⟨hpd, hle⟩ := hbound Δ hΔ
  have hsub_eq := infoSum_submatrix_equiv e lam C (cumGap Δ) Finset.univ
  let S : Matrix n n ℂ := ∑ j : Fin (Fintype.card n),
    (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C * ((diagonal lam)⁻¹ ^ cumGap Δ j))
  have hS_pd : S.PosDef := by
    rw [← hsub_eq] at hpd
    have hpd' := hpd.submatrix e.symm.injective
    rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at hpd'
  refine ⟨hS_pd, ?_⟩
  rw [le_iff, ← posSemidef_submatrix_equiv e]
  have hsub_rhs : (((β * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
      (1 : Matrix n n ℂ)).submatrix e e =
      ((β * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
        (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hinv_sub : S⁻¹.submatrix e e = (S.submatrix e e)⁻¹ := (inv_submatrix_equiv S e e).symm
  have hsub_mat : (((β * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
      (1 : Matrix n n ℂ) - S⁻¹).submatrix e e =
      ((β * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
        (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - (S.submatrix e e)⁻¹ := by
    ext a b
    simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← hinv_sub]; by_cases hab : a = b <;> simp [hab]
  rw [hsub_mat, hsub_eq]; exact hle

/-- **Index-polymorphic asymptotic information-matrix bound**: for any non-degenerate system
`(lam, C)` with all eigenvalues unstable (`1 < ‖lam i‖`) and sorting equivalence
`e : Fin (Fintype.card n) ≃ n`, there exists `β > 0` such that eventually as all gaps `Δ → ∞`,
the finite sum `∑ j, (A^{-i_j})ᴴ Cᴴ C A^{-i_j}` is positive definite and its inverse is bounded
by `β * ∏ j, ‖lam (e j)‖ ^ (2 * Δ j) • 1`, with corresponding `limsup` bounds `≤ β` for normalized
quadratic forms and matrix entries. -/
theorem lemma_asymptotics {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (lam : n → ℂ) (C : Matrix m n ℂ) (hnd : IsNonDegenerateSystem lam C)
    (hunst : ∀ i : n, 1 < ‖lam i‖)
    (e : Fin (Fintype.card n) ≃ n)
    (he : ∀ a b : Fin (Fintype.card n), a ≤ b → ‖lam (e b)‖ ≤ ‖lam (e a)‖) :
    ∃ β > (0 : ℝ),
      (∀ᶠ Δ : Fin (Fintype.card n) → ℕ in Filter.pi (fun _ ↦ Filter.atTop),
        (∑ j : Fin (Fintype.card n), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j))).PosDef ∧
        (∑ j : Fin (Fintype.card n), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ * Cᴴ * C *
          ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ ≤
          ((β * ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * Δ j) : ℝ) : ℂ) •
            (1 : Matrix n n ℂ)) ∧
      (∀ v : n → ℂ, (∑ k : n, ‖v k‖ ^ 2 ≤ 1) →
        Filter.limsup (fun Δ : Fin (Fintype.card n) → ℕ ↦
          Complex.re (star v ⬝ᵥ ((∑ j : Fin (Fintype.card n), (((diagonal lam)⁻¹ ^ cumGap Δ j)ᴴ *
            Cᴴ * C * ((diagonal lam)⁻¹ ^ cumGap Δ j)))⁻¹ *ᵥ v)) /
            ∏ j : Fin (Fintype.card n), ‖lam (e j)‖ ^ (2 * Δ j))
          (Filter.pi fun _ ↦ Filter.atTop) ≤ β) ∧
      (∀ i j : n,
        Filter.limsup (fun Δ : Fin (Fintype.card n) → ℕ ↦
          ‖(∑ k : Fin (Fintype.card n), (((diagonal lam)⁻¹ ^ cumGap Δ k)ᴴ * Cᴴ * C *
            ((diagonal lam)⁻¹ ^ cumGap Δ k)))⁻¹ i j‖ /
            ∏ k : Fin (Fintype.card n), ‖lam (e k)‖ ^ (2 * Δ k))
          (Filter.pi fun _ ↦ Filter.atTop) ≤ β) := by
  obtain ⟨β, hβ, ξ, _, hthresh⟩ := lemma_asymptotics_threshold lam C hnd hunst e he
  have hev := (Filter.eventually_pi fun j ↦ Filter.eventually_ge_atTop (ξ j)).mono
    fun Δ hΔ ↦ hthresh Δ hΔ
  obtain ⟨hq, he'⟩ := asymptotics_limsup_bounds lam C e (fun j ↦ hunst (e j)) hβ hev
  exact ⟨β, hβ, hev, hq, he'⟩

end Asymptotics

end Papers.arxiv_1005_2442
