module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinethemba Neliswa Mamba, Pawel
   Danielewicz, "Analysis of Iterative Deblurring: No Explicit Noise", arXiv:2407.03458,
   https://arxiv.org/abs/2407.03458. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockCyclicBand
public import PaperLib.NumericalAnalysis.LinearAlgebra.RichardsonLucy
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Blurring Matrices, Model Point-Spread Kernels, and Spectral Symmetries (Section 2)

Formalization of the forward blurring model, three-bin and five-bin periodic point-spread
matrices, and shift/reflection symmetry degeneracy analysis from Section 2 (`Blurring Matrices
and Their Singular Value Decomposition`) of Sinethemba Neliswa Mamba and Pawel Danielewicz,
*Analysis of Iterative Deblurring: No Explicit Noise* (`a_draft.tex`,
arXiv:2407.03458, revision dated 2025-11-04):

1. **Forward blurring, probability conservation, and grayscale bounds**: `isProbConserving`,
   `sum_mulVec_of_isProbConserving`, and `grayscale_mem_Icc_of_mulVec`.
2. **Three-bin and five-bin cyclic blurring matrices**: `threeBinMatrix` (`\eqref{eq:t3}`),
   `fiveBinMatrix` (`\eqref{eq:t5}`), `pixelSpike`, `constVec`, entrywise nonnegativity,
   symmetry, cyclic bandwidth bounds, column-stochasticity for all `n ≥ 3` and `n ≥ 5`, and
   `12`-bin delta-spike responses (Figs. 1(a) and 2(a)).
3. **Difference-kernel symmetries and degeneracy dichotomy**: `IsDifferenceKernelMatrix`,
   `cyclicShiftVec`, `cyclicReflectVec`, eigenspace preservation under cyclic shifts and
   reflections, the degeneracy theorem `finrank_eigenspace_ge_two_of_ne` (`dim ≥ 2` whenever an
   eigenvector is not mapped to `±v` by all shifts and reflections), constant eigenvector `1`
   (`mulVec_constVec_one_of_isProbConserving`), and maximally alternating eigenvector `altVec`
   (`cyclicShiftVec_one_altVec`, `threeBinMatrix_twelve_mulVec_altVec`).

## Main declarations

- **General blurring & model matrices**: `Papers.arxiv_2407_03458.isProbConserving`,
  `Papers.arxiv_2407_03458.sum_mulVec_of_isProbConserving`,
  `Papers.arxiv_2407_03458.grayscale_mem_Icc_of_mulVec`,
  `Papers.arxiv_2407_03458.pixelSpike`, `Papers.arxiv_2407_03458.constVec`,
  `Papers.arxiv_2407_03458.threeBinMatrix`, `Papers.arxiv_2407_03458.fiveBinMatrix`,
  `Papers.arxiv_2407_03458.threeBinMatrix_mem_colStochastic`,
  `Papers.arxiv_2407_03458.fiveBinMatrix_mem_colStochastic`,
  `Papers.arxiv_2407_03458.threeBinMatrix_twelve_mulVec_pixelSpike_five`,
  `Papers.arxiv_2407_03458.fiveBinMatrix_twelve_mulVec_pixelSpike_five`.
- **Symmetry & degeneracy dichotomy**:
  `Papers.arxiv_2407_03458.IsDifferenceKernelMatrix`,
  `Papers.arxiv_2407_03458.cyclicShiftVec`, `Papers.arxiv_2407_03458.cyclicReflectVec`,
  `Papers.arxiv_2407_03458.finrank_eigenspace_ge_two_of_ne`,
  `Papers.arxiv_2407_03458.altVec`, `Papers.arxiv_2407_03458.cyclicShiftVec_one_altVec`,
  `Papers.arxiv_2407_03458.mulVec_constVec_one_of_isProbConserving`,
  `Papers.arxiv_2407_03458.threeBinMatrix_twelve_mulVec_altVec`.

## Source correspondence

- `a_draft.tex`, Section 2:
  - Eq. `\eqref{main}` and probability conservation (`:113–119`):
    `isProbConserving`, `sum_mulVec_of_isProbConserving`, `grayscale_mem_Icc_of_mulVec`.
  - Eqs. `\eqref{eq:t3}`–`\eqref{eq:t5}` (`:125–148`) and Figs. 1(a), 2(a): `threeBinMatrix`,
    `fiveBinMatrix`, `threeBinMatrix_mem_colStochastic`, `fiveBinMatrix_mem_colStochastic`,
    `threeBinMatrix_twelve_mulVec_pixelSpike_five`, `fiveBinMatrix_twelve_mulVec_pixelSpike_five`.
  - Symmetry and degeneracy dichotomy (`:214–216`): `IsDifferenceKernelMatrix`,
    `cyclicShiftVec`, `cyclicReflectVec`, `finrank_eigenspace_ge_two_of_ne`, `altVec`,
    `cyclicShiftVec_one_altVec`, `mulVec_constVec_one_of_isProbConserving`,
    `threeBinMatrix_twelve_mulVec_altVec`.

## Formalization Notes

None in this module (see `NormalEqAndSVD.lean` and `README.md#formalization-notes` for
the positive-definiteness note at `a_draft.tex:195`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2407_03458

/-! ### 1. Probability Conservation, Grayscale Bounds, and Model Blurring Matrices -/

section BlurringMatrices

/-- Probability conservation for a square blurring matrix: every column sum equals `1`. -/
def isProbConserving {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i : Fin n, Matrix.colMass T i = 1

/-- Definitional expansion of `isProbConserving`. -/
theorem isProbConserving_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    isProbConserving T ↔ ∀ i : Fin n, ∑ j : Fin n, T j i = 1 :=
  Iff.rfl

/-- Any column-stochastic matrix satisfies `isProbConserving`. -/
theorem isProbConserving_of_mem_colStochastic {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ Matrix.colStochastic ℝ (Fin n)) : isProbConserving T :=
  fun i ↦ Matrix.colMass_eq_one_of_mem_colStochastic hT i

/-- A probability-conserving matrix preserves total pixel intensity `∑ i, F i`. -/
theorem sum_mulVec_of_isProbConserving {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : isProbConserving T) (F : Fin n → ℝ) :
    ∑ j : Fin n, (T *ᵥ F) j = ∑ i : Fin n, F i := by
  rw [← Matrix.sum_colMass_mul_eq_sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hT i, one_mul]

/-- If `T` is entrywise nonnegative, symmetric, and probability-conserving, and every entry of `F`
lies in the grayscale interval `[0, 1]`, then every entry of `T *ᵥ F` lies in `[0, 1]`. -/
theorem grayscale_mem_Icc_of_mulVec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ j i, 0 ≤ T j i) (hprob : isProbConserving T) (hsym : T.IsSymm)
    {F : Fin n → ℝ} (hF : ∀ i, F i ∈ Set.Icc (0 : ℝ) 1) (j : Fin n) :
    (T *ᵥ F) j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨show 0 ≤ ∑ i : Fin n, T j i * F i from
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnn j i) (hF i).1, ?_⟩
  have hrow : ∑ i : Fin n, T j i = 1 := by
    simpa only [Matrix.colMass_apply, hsym.apply] using hprob j
  calc ∑ i : Fin n, T j i * F i
      ≤ ∑ i : Fin n, T j i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hF i).2 (hnn j i)
    _ = 1 := by simpa only [mul_one] using hrow

/-- Unit-intensity single-pixel vector on `Fin n` supported at index `i₀`. -/
def pixelSpike (n : ℕ) (i₀ : Fin n) : Fin n → ℝ :=
  fun i ↦ if i = i₀ then 1 else 0

@[simp, grind =]
theorem pixelSpike_apply (n : ℕ) (i₀ i : Fin n) :
    pixelSpike n i₀ i = if i = i₀ then 1 else 0 :=
  rfl

/-- Constant vector on `Fin n` with every coordinate equal to `c`. -/
def constVec (n : ℕ) (c : ℝ) : Fin n → ℝ :=
  fun _ ↦ c

@[simp, grind =]
theorem constVec_apply (n : ℕ) (c : ℝ) (i : Fin n) :
    constVec n c i = c :=
  rfl

/-- Three-bin symmetric cyclic blurring matrix (`0.550`, `0.225`, `0` modulo `n`). -/
noncomputable def threeBinMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i ↦
    if Matrix.cyclicDist j i = 0 then (11 / 20 : ℝ)
    else if Matrix.cyclicDist j i = 1 then (9 / 40 : ℝ)
    else 0

@[simp, grind =]
theorem threeBinMatrix_apply (n : ℕ) (j i : Fin n) :
    threeBinMatrix n j i =
      if Matrix.cyclicDist j i = 0 then (11 / 20 : ℝ)
      else if Matrix.cyclicDist j i = 1 then (9 / 40 : ℝ)
      else 0 :=
  rfl

/-- Five-bin symmetric cyclic blurring matrix (`0.250`, `0.250`, `0.125`, `0` modulo `n`). -/
noncomputable def fiveBinMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i ↦
    if Matrix.cyclicDist j i = 0 then (1 / 4 : ℝ)
    else if Matrix.cyclicDist j i = 1 then (1 / 4 : ℝ)
    else if Matrix.cyclicDist j i = 2 then (1 / 8 : ℝ)
    else 0

@[simp, grind =]
theorem fiveBinMatrix_apply (n : ℕ) (j i : Fin n) :
    fiveBinMatrix n j i =
      if Matrix.cyclicDist j i = 0 then (1 / 4 : ℝ)
      else if Matrix.cyclicDist j i = 1 then (1 / 4 : ℝ)
      else if Matrix.cyclicDist j i = 2 then (1 / 8 : ℝ)
      else 0 :=
  rfl

/-- `threeBinMatrix n` is entrywise nonnegative for all `n`. -/
theorem threeBinMatrix_nonneg (n : ℕ) (j i : Fin n) : 0 ≤ threeBinMatrix n j i := by
  rw [threeBinMatrix_apply]
  split_ifs <;> norm_num

/-- `fiveBinMatrix n` is entrywise nonnegative for all `n`. -/
theorem fiveBinMatrix_nonneg (n : ℕ) (j i : Fin n) : 0 ≤ fiveBinMatrix n j i := by
  rw [fiveBinMatrix_apply]
  split_ifs <;> norm_num

/-- `threeBinMatrix n` is symmetric for all `n`. -/
theorem isSymm_threeBinMatrix (n : ℕ) : (threeBinMatrix n).IsSymm := by
  ext j i
  simp [threeBinMatrix_apply, Matrix.cyclicDist_comm]

/-- `fiveBinMatrix n` is symmetric for all `n`. -/
theorem isSymm_fiveBinMatrix (n : ℕ) : (fiveBinMatrix n).IsSymm := by
  ext j i
  simp [fiveBinMatrix_apply, Matrix.cyclicDist_comm]

/-- `threeBinMatrix n` has cyclic bandwidth `1`. -/
theorem isCyclicBanded_threeBinMatrix (n : ℕ) : Matrix.IsCyclicBanded 1 (threeBinMatrix n) := by
  intro j i hij
  simp only [threeBinMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- `fiveBinMatrix n` has cyclic bandwidth `2`. -/
theorem isCyclicBanded_fiveBinMatrix (n : ℕ) : Matrix.IsCyclicBanded 2 (fiveBinMatrix n) := by
  intro j i hij
  simp only [fiveBinMatrix_apply]
  split_ifs <;> first | rfl | omega

private lemma finVal_add_eq {n : ℕ} (a b : Fin n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma finVal_sub_eq {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.sub_def]
  dsimp only
  split_ifs with h
  · rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show n - b.val + a.val = n + a.val - b.val by omega, Nat.mod_eq_of_lt (by omega)]

/-- On `Fin n`, `i + k ≠ i - k` whenever `0 < k` and `2 * k < n`. -/
lemma add_k_ne_sub_k_of_two_mul_lt {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (i : Fin n) :
    i + ⟨k, by omega⟩ ≠ i - ⟨k, by omega⟩ := by
  intro h
  have hval := congrArg Fin.val h
  simp only [finVal_add_eq, finVal_sub_eq] at hval
  have hi := i.isLt
  split_ifs at hval <;> omega

/-- Cyclic distance between `i ± k` and `i` equals `k` whenever `2 * k ≤ n`. -/
lemma cyclicDist_add_nat {n : ℕ} (k : ℕ) (hk : 2 * k ≤ n) (i : Fin n) :
    Matrix.cyclicDist (i + ⟨k, by have := i.isLt; omega⟩) i = k ∧
      Matrix.cyclicDist (i - ⟨k, by have := i.isLt; omega⟩) i = k := by
  have hi := i.isLt
  have hstep : Matrix.cyclicDist (i + ⟨k, by omega⟩) i = k := by
    rcases lt_or_ge (i.val + k) n with hlt | hge
    · have hle : i.val ≤ (i + ⟨k, by omega⟩).val := by
        simp only [finVal_add_eq]; split_ifs <;> omega
      rw [Matrix.cyclicDist_of_le hle]
      simp only [finVal_add_eq]
      split_ifs <;> omega
    · have hle : (i + ⟨k, by omega⟩).val ≤ i.val := by
        simp only [finVal_add_eq]; split_ifs <;> omega
      rw [Matrix.cyclicDist_comm, Matrix.cyclicDist_of_le hle]
      simp only [finVal_add_eq]
      split_ifs <;> omega
  have hstep2 : Matrix.cyclicDist (i - ⟨k, by omega⟩) i = k := by
    have hsub : (i - ⟨k, by omega⟩) + ⟨k, by omega⟩ = i := by
      apply Fin.ext
      simp only [finVal_add_eq, finVal_sub_eq]
      split_ifs <;> omega
    have htrans : Matrix.cyclicDist (i - ⟨k, by omega⟩) i =
        Matrix.cyclicDist ((i - ⟨k, by omega⟩) + ⟨k, by omega⟩) (i + ⟨k, by omega⟩) :=
      (Matrix.cyclicDist_add_right _ _ _).symm
    rw [htrans, hsub, Matrix.cyclicDist_comm, hstep]
  exact ⟨hstep, hstep2⟩

/-- Characterization of `Matrix.cyclicDist j i = k` as `j = i ± k` whenever `2 * k < n`. -/
lemma cyclicDist_eq_val_iff_of_two_mul_lt {n : ℕ} (k : ℕ) (hk : 2 * k < n) (j i : Fin n) :
    Matrix.cyclicDist j i = k ↔ j = i + ⟨k, by omega⟩ ∨ j = i - ⟨k, by omega⟩ := by
  have hi := i.isLt; have hj := j.isLt
  constructor
  · intro hd
    rcases le_or_gt i.val j.val with hle | hgt
    · rw [Matrix.cyclicDist_of_le hle] at hd
      rcases le_or_gt (j.val - i.val) (n - (j.val - i.val)) with h1 | h2
      · rw [min_eq_left h1] at hd
        left
        apply Fin.ext
        simp only [finVal_add_eq]
        split_ifs <;> omega
      · rw [min_eq_right (le_of_lt h2)] at hd
        right
        apply Fin.ext
        simp only [finVal_sub_eq]
        split_ifs <;> omega
    · rw [Matrix.cyclicDist_comm, Matrix.cyclicDist_of_le (le_of_lt hgt)] at hd
      rcases le_or_gt (i.val - j.val) (n - (i.val - j.val)) with h1 | h2
      · rw [min_eq_left h1] at hd
        right
        apply Fin.ext
        simp only [finVal_sub_eq]
        split_ifs <;> omega
      · rw [min_eq_right (le_of_lt h2)] at hd
        left
        apply Fin.ext
        simp only [finVal_add_eq]
        split_ifs <;> omega
  · rintro (rfl | rfl)
    · exact (cyclicDist_add_nat k (by omega) i).1
    · exact (cyclicDist_add_nat k (by omega) i).2

/-- `threeBinMatrix n` is column-stochastic for every `n ≥ 3`. -/
theorem threeBinMatrix_mem_colStochastic {n : ℕ} (hn : 3 ≤ n) :
    threeBinMatrix n ∈ Matrix.colStochastic ℝ (Fin n) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨threeBinMatrix_nonneg n, fun i ↦ ?_⟩
  let e1 : Fin n := ⟨1, by omega⟩
  have hne : ∀ (a b : Fin n), Matrix.cyclicDist a i ≠ Matrix.cyclicDist b i → a ≠ b :=
    fun _ _ h hEq ↦ h (by rw [hEq])
  have hp1 : Matrix.cyclicDist (i + e1) i = 1 := (cyclicDist_add_nat 1 (by omega) i).1
  have hm1 : Matrix.cyclicDist (i - e1) i = 1 := (cyclicDist_add_nat 1 (by omega) i).2
  have h12 : i + e1 ≠ i - e1 :=
    add_k_ne_sub_k_of_two_mul_lt (by omega) (by omega : 2 * 1 < n) i
  let s : Finset (Fin n) := {i, i + e1, i - e1}
  have hzero : ∀ j ∉ s, threeBinMatrix n j i = 0 := fun j hj ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hd0 : Matrix.cyclicDist j i ≠ 0 := by simp [hj.1]
    have hd1 : Matrix.cyclicDist j i ≠ 1 := by
      rw [ne_eq, cyclicDist_eq_val_iff_of_two_mul_lt 1 (by omega)]
      exact fun h ↦ h.elim hj.2.1 hj.2.2
    simp [threeBinMatrix_apply, hd0, hd1]
  rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ hzero j hj]
  rw [Finset.sum_insert (by simp [
      hne i (i + e1) (by rw [ne_eq, hp1, Matrix.cyclicDist_self]; omega),
      hne i (i - e1) (by rw [ne_eq, hm1, Matrix.cyclicDist_self]; omega)]),
    Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
  have v0 : threeBinMatrix n i i = 11 / 20 := by simp [threeBinMatrix_apply]
  have v1 : threeBinMatrix n (i + e1) i = 9 / 40 := by simp [threeBinMatrix_apply, hp1]
  have v2 : threeBinMatrix n (i - e1) i = 9 / 40 := by simp [threeBinMatrix_apply, hm1]
  rw [v0, v1, v2]
  norm_num

/-- `fiveBinMatrix n` is column-stochastic for every `n ≥ 5`. -/
theorem fiveBinMatrix_mem_colStochastic {n : ℕ} (hn : 5 ≤ n) :
    fiveBinMatrix n ∈ Matrix.colStochastic ℝ (Fin n) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fiveBinMatrix_nonneg n, fun i ↦ ?_⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  have hne : ∀ (a b : Fin n), Matrix.cyclicDist a i ≠ Matrix.cyclicDist b i → a ≠ b :=
    fun _ _ h hEq ↦ h (by rw [hEq])
  have hp1 : Matrix.cyclicDist (i + e1) i = 1 := (cyclicDist_add_nat 1 (by omega) i).1
  have hm1 : Matrix.cyclicDist (i - e1) i = 1 := (cyclicDist_add_nat 1 (by omega) i).2
  have hp2 : Matrix.cyclicDist (i + e2) i = 2 := (cyclicDist_add_nat 2 (by omega) i).1
  have hm2 : Matrix.cyclicDist (i - e2) i = 2 := (cyclicDist_add_nat 2 (by omega) i).2
  have h12 : i + e1 ≠ i - e1 :=
    add_k_ne_sub_k_of_two_mul_lt (by omega) (by omega : 2 * 1 < n) i
  have h34 : i + e2 ≠ i - e2 :=
    add_k_ne_sub_k_of_two_mul_lt (by omega) (by omega : 2 * 2 < n) i
  let s : Finset (Fin n) := {i, i + e1, i - e1, i + e2, i - e2}
  have hzero : ∀ j ∉ s, fiveBinMatrix n j i = 0 := fun j hj ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hd0 : Matrix.cyclicDist j i ≠ 0 := by simp [hj.1]
    have hd1 : Matrix.cyclicDist j i ≠ 1 := by
      rw [ne_eq, cyclicDist_eq_val_iff_of_two_mul_lt 1 (by omega)]
      exact fun h ↦ h.elim hj.2.1 hj.2.2.1
    have hd2 : Matrix.cyclicDist j i ≠ 2 := by
      rw [ne_eq, cyclicDist_eq_val_iff_of_two_mul_lt 2 (by omega)]
      exact fun h ↦ h.elim hj.2.2.2.1 hj.2.2.2.2
    simp [fiveBinMatrix_apply, hd0, hd1, hd2]
  rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ hzero j hj]
  rw [Finset.sum_insert (by simp [
      hne i (i + e1) (by rw [ne_eq, hp1, Matrix.cyclicDist_self]; omega),
      hne i (i - e1) (by rw [ne_eq, hm1, Matrix.cyclicDist_self]; omega),
      hne i (i + e2) (by rw [ne_eq, hp2, Matrix.cyclicDist_self]; omega),
      hne i (i - e2) (by rw [ne_eq, hm2, Matrix.cyclicDist_self]; omega)]),
    Finset.sum_insert (by simp [h12,
      hne (i + e1) (i + e2) (by rw [ne_eq, hp1, hp2]; omega),
      hne (i + e1) (i - e2) (by rw [ne_eq, hp1, hm2]; omega)]),
    Finset.sum_insert (by simp [
      hne (i - e1) (i + e2) (by rw [ne_eq, hm1, hp2]; omega),
      hne (i - e1) (i - e2) (by rw [ne_eq, hm1, hm2]; omega)]),
    Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
  have v0 : fiveBinMatrix n i i = 1 / 4 := by simp [fiveBinMatrix_apply]
  have v1 : fiveBinMatrix n (i + e1) i = 1 / 4 := by simp [fiveBinMatrix_apply, hp1]
  have v2 : fiveBinMatrix n (i - e1) i = 1 / 4 := by simp [fiveBinMatrix_apply, hm1]
  have v3 : fiveBinMatrix n (i + e2) i = 1 / 8 := by simp [fiveBinMatrix_apply, hp2]
  have v4 : fiveBinMatrix n (i - e2) i = 1 / 8 := by simp [fiveBinMatrix_apply, hm2]
  rw [v0, v1, v2, v3, v4]
  norm_num

private lemma sum_fin_twelve (f : Fin 12 → ℝ) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  ring

/-- Exact three-bin blurring of `pixelSpike 12 5`. -/
theorem threeBinMatrix_twelve_mulVec_pixelSpike_five :
    threeBinMatrix 12 *ᵥ pixelSpike 12 5 =
      ![0, 0, 0, 0, 9 / 40, 11 / 20, 9 / 40, 0, 0, 0, 0, 0] := by
  ext j
  simp only [Matrix.mulVec, dotProduct, sum_fin_twelve]
  fin_cases j <;>
    simp [pixelSpike_apply, threeBinMatrix_apply, Matrix.cyclicDist_def]

/-- Exact five-bin blurring of `pixelSpike 12 5`. -/
theorem fiveBinMatrix_twelve_mulVec_pixelSpike_five :
    fiveBinMatrix 12 *ᵥ pixelSpike 12 5 =
      ![0, 0, 0, 1 / 8, 1 / 4, 1 / 4, 1 / 4, 1 / 8, 0, 0, 0, 0] := by
  ext j
  simp only [Matrix.mulVec, dotProduct, sum_fin_twelve]
  fin_cases j <;>
    simp [pixelSpike_apply, fiveBinMatrix_apply, Matrix.cyclicDist_def]

end BlurringMatrices

/-! ### 2. Shift/Reflection Symmetries and Degeneracy Dichotomy -/

section SymmetriesAndDegeneracy

/-- A square real matrix `T` is a difference-kernel cyclic matrix if its entry `T j i` depends
solely on `Matrix.cyclicDist j i`. -/
def IsDifferenceKernelMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ φ : ℕ → ℝ, ∀ j i : Fin n, T j i = φ (Matrix.cyclicDist j i)

theorem isDifferenceKernelMatrix_threeBinMatrix (n : ℕ) :
    IsDifferenceKernelMatrix (threeBinMatrix n) :=
  ⟨fun d ↦ if d = 0 then (11 / 20 : ℝ) else if d = 1 then (9 / 40 : ℝ) else 0,
    fun _ _ ↦ rfl⟩

theorem isDifferenceKernelMatrix_fiveBinMatrix (n : ℕ) :
    IsDifferenceKernelMatrix (fiveBinMatrix n) :=
  ⟨fun d ↦ if d = 0 then (1 / 4 : ℝ) else if d = 1 then (1 / 4 : ℝ) else if d = 2 then (1 / 8 : ℝ)
    else 0, fun _ _ ↦ rfl⟩

/-- Cyclic index shift on `Fin n → ℝ`, sending `i` to `v (i - s)`. -/
def cyclicShiftVec {n : ℕ} (s : Fin n) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ v (i - s)

/-- Cyclic index reflection around `k : Fin n`, sending `i` to `v (k + k - i)`. -/
def cyclicReflectVec {n : ℕ} (k : Fin n) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ v (k + k - i)

@[simp, grind =]
theorem cyclicShiftVec_apply {n : ℕ} (s : Fin n) (v : Fin n → ℝ) (i : Fin n) :
    cyclicShiftVec s v i = v (i - s) :=
  rfl

@[simp, grind =]
theorem cyclicReflectVec_apply {n : ℕ} (k : Fin n) (v : Fin n → ℝ) (i : Fin n) :
    cyclicReflectVec k v i = v (k + k - i) :=
  rfl

private lemma cyclicDist_reflect {n : ℕ} (k j i : Fin n) :
    Matrix.cyclicDist (k + k - j) (k + k - i) = Matrix.cyclicDist j i := by
  have hk := k.isLt; have hj := j.isLt; have hi := i.isLt
  rcases le_or_gt (k + k - i).val (k + k - j).val with h1 | h2 <;>
    rcases le_or_gt i.val j.val with h3 | h4
  · rw [Matrix.cyclicDist_of_le h1, Matrix.cyclicDist_of_le h3]
    simp only [finVal_sub_eq, finVal_add_eq] at h1 ⊢
    split_ifs at h1 ⊢ <;> omega
  · rw [Matrix.cyclicDist_of_le h1, Matrix.cyclicDist_comm, Matrix.cyclicDist_of_le (le_of_lt h4)]
    simp only [finVal_sub_eq, finVal_add_eq] at h1 ⊢
    split_ifs at h1 ⊢ <;> omega
  · rw [Matrix.cyclicDist_comm, Matrix.cyclicDist_of_le (le_of_lt h2), Matrix.cyclicDist_of_le h3]
    simp only [finVal_sub_eq, finVal_add_eq] at h2 ⊢
    split_ifs at h2 ⊢ <;> omega
  · rw [Matrix.cyclicDist_comm, Matrix.cyclicDist_of_le (le_of_lt h2),
      Matrix.cyclicDist_comm j i, Matrix.cyclicDist_of_le (le_of_lt h4)]
    simp only [finVal_sub_eq, finVal_add_eq] at h2 ⊢
    split_ifs at h2 ⊢ <;> omega

private def finSubRightEquiv {n : ℕ} (s : Fin n) : Fin n ≃ Fin n where
  toFun i := i - s
  invFun i := i + s
  left_inv i := Fin.ext (by
    rw [finVal_add_eq, finVal_sub_eq]; have := i.isLt; have := s.isLt; split_ifs <;> omega)
  right_inv i := Fin.ext (by
    rw [finVal_sub_eq, finVal_add_eq]; have := i.isLt; have := s.isLt; split_ifs <;> omega)

private def finReflectEquiv {n : ℕ} (k : Fin n) : Fin n ≃ Fin n where
  toFun i := k + k - i
  invFun i := k + k - i
  left_inv i := Fin.ext (by
    simp only [finVal_sub_eq, finVal_add_eq]; have := i.isLt; have := k.isLt; split_ifs <;> omega)
  right_inv i := Fin.ext (by
    simp only [finVal_sub_eq, finVal_add_eq]; have := i.isLt; have := k.isLt; split_ifs <;> omega)

/-- Any difference-kernel matrix is symmetric. -/
theorem IsDifferenceKernelMatrix.isSymm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsDifferenceKernelMatrix T) : T.IsSymm := by
  rcases hT with ⟨φ, hφ⟩
  ext j i
  rw [Matrix.transpose_apply, hφ i j, hφ j i, Matrix.cyclicDist_comm]

/-- A difference-kernel matrix commutes with cyclic index shifts. -/
theorem IsDifferenceKernelMatrix.mulVec_cyclicShiftVec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsDifferenceKernelMatrix T) (s : Fin n) (v : Fin n → ℝ) :
    T *ᵥ cyclicShiftVec s v = cyclicShiftVec s (T *ᵥ v) := by
  rcases hT with ⟨φ, hφ⟩
  ext j
  simp only [Matrix.mulVec, dotProduct, cyclicShiftVec_apply]
  refine Fintype.sum_equiv (finSubRightEquiv s) _ _ fun i ↦ ?_
  simp only [finSubRightEquiv, Equiv.coe_fn_mk]
  rw [hφ j i, hφ (j - s) (i - s), Matrix.cyclicDist_sub_right]

/-- A difference-kernel matrix commutes with cyclic index reflections around any center `k`. -/
theorem IsDifferenceKernelMatrix.mulVec_cyclicReflectVec {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsDifferenceKernelMatrix T) (k : Fin n) (v : Fin n → ℝ) :
    T *ᵥ cyclicReflectVec k v = cyclicReflectVec k (T *ᵥ v) := by
  rcases hT with ⟨φ, hφ⟩
  ext j
  simp only [Matrix.mulVec, dotProduct, cyclicReflectVec_apply]
  refine Fintype.sum_equiv (finReflectEquiv k) _ _ fun i ↦ ?_
  simp only [finReflectEquiv, Equiv.coe_fn_mk]
  rw [hφ j i, hφ (k + k - j) (k + k - i), cyclicDist_reflect]

private lemma eq_or_eq_neg_of_finrank_eigenspace_eq_one {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {μ : ℝ} (hdim : Module.finrank ℝ (Module.End.eigenspace T.mulVecLin μ) = 1)
    {v w : Fin n → ℝ} (hv0 : v ≠ 0) (hv : T *ᵥ v = μ • v) (hw : T *ᵥ w = μ • w)
    (hnorm : dotProduct w w = dotProduct v v) :
    w = v ∨ w = -v := by
  let E := Module.End.eigenspace T.mulVecLin μ
  have hv_mem : v ∈ E := Module.End.mem_eigenspace_iff.mpr hv
  have hw_mem : w ∈ E := Module.End.mem_eigenspace_iff.mpr hw
  have hvE0 : (⟨v, hv_mem⟩ : E) ≠ 0 := fun h0 ↦ hv0 (congrArg Subtype.val h0)
  have hspan := (finrank_eq_one_iff_of_ne_zero' ⟨v, hv_mem⟩ hvE0).mp hdim
  obtain ⟨c, hc⟩ := hspan ⟨w, hw_mem⟩
  have hw_eq : w = c • v := (congrArg Subtype.val hc).symm
  have hvv : 0 < dotProduct v v := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    simp only [dotProduct, ← sq]
    exact lt_of_lt_of_le (sq_pos_iff.mpr hi₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i₀))
  rw [hw_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hnorm
  have hsq_eq : c ^ 2 = 1 := by
    have : (c ^ 2 - 1) * dotProduct v v = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hvv.ne')
  rcases sq_eq_one_iff.mp hsq_eq with rfl | rfl
  · left; rw [hw_eq, one_smul]
  · right; rw [hw_eq, neg_one_smul]

/-- Symmetry-degeneracy dichotomy: for any difference-kernel matrix `T`, if a nonzero eigenvector
`v` is not mapped to `±v` by all cyclic shifts and reflections, then its eigenspace has dimension
at least `2`. -/
theorem finrank_eigenspace_ge_two_of_ne {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsDifferenceKernelMatrix T) {μ : ℝ} {v : Fin n → ℝ} (hv0 : v ≠ 0)
    (hv : T *ᵥ v = μ • v)
    (hfail : (∃ s : Fin n, cyclicShiftVec s v ≠ v ∧ cyclicShiftVec s v ≠ -v) ∨
      (∃ k : Fin n, cyclicReflectVec k v ≠ v ∧ cyclicReflectVec k v ≠ -v)) :
    2 ≤ Module.finrank ℝ (Module.End.eigenspace T.mulVecLin μ) := by
  have hv_mem : v ∈ Module.End.eigenspace T.mulVecLin μ := Module.End.mem_eigenspace_iff.mpr hv
  have hpos : 0 < Module.finrank ℝ (Module.End.eigenspace T.mulVecLin μ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv_mem⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩
  by_contra hlt
  have hdim1 : Module.finrank ℝ (Module.End.eigenspace T.mulVecLin μ) = 1 := by omega
  rcases hfail with ⟨s, hs1, hs2⟩ | ⟨k, hk1, hk2⟩
  · have hshift : T *ᵥ cyclicShiftVec s v = μ • cyclicShiftVec s v := by
      rw [hT.mulVec_cyclicShiftVec s v, hv]; rfl
    have hnorm : dotProduct (cyclicShiftVec s v) (cyclicShiftVec s v) = dotProduct v v := by
      simp only [dotProduct, cyclicShiftVec_apply]
      exact Fintype.sum_equiv (finSubRightEquiv s) _ _ fun _ ↦ rfl
    exact (eq_or_eq_neg_of_finrank_eigenspace_eq_one hdim1 hv0 hv hshift hnorm).elim hs1 hs2
  · have hrefl : T *ᵥ cyclicReflectVec k v = μ • cyclicReflectVec k v := by
      rw [hT.mulVec_cyclicReflectVec k v, hv]; rfl
    have hnorm : dotProduct (cyclicReflectVec k v) (cyclicReflectVec k v) = dotProduct v v := by
      simp only [dotProduct, cyclicReflectVec_apply]
      exact Fintype.sum_equiv (finReflectEquiv k) _ _ fun _ ↦ rfl
    exact (eq_or_eq_neg_of_finrank_eigenspace_eq_one hdim1 hv0 hv hrefl hnorm).elim hk1 hk2

/-- Maximally alternating vector `i ↦ (-1)^i` on `Fin n`. -/
def altVec (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (-1 : ℝ) ^ (i : ℕ)

@[simp, grind =]
theorem altVec_apply (n : ℕ) (i : Fin n) :
    altVec n i = (-1 : ℝ) ^ (i : ℕ) :=
  rfl

/-- On an even ring `Fin n`, `altVec n` is shift-antisymmetric under unit shift and
reflection-invariant around every pixel `k`. -/
theorem cyclicShiftVec_one_altVec {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    cyclicShiftVec (⟨1, by omega⟩ : Fin n) (altVec n) = -altVec n ∧
      ∀ k : Fin n, cyclicReflectVec k (altVec n) = altVec n := by
  have hpar : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := fun a b h ↦ by
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_pow, one_mul, one_mul, h]
  obtain ⟨m, rfl⟩ := hn
  let e1 : Fin (m + m) := ⟨1, by omega⟩
  refine ⟨funext fun i ↦ ?_, fun k ↦ funext fun i ↦ ?_⟩
  · simp only [cyclicShiftVec_apply, Pi.neg_apply, altVec_apply]
    have hi := i.isLt
    have hsub : (i - e1 : Fin (m + m)).val = (i.val + (m + m) - 1) % (m + m) := by
      rw [Fin.sub_def]
      dsimp only [e1]
      congr 1; omega
    rw [hsub]
    rcases le_or_gt 1 i.val with hge | hlt
    · rw [show i.val + (m + m) - 1 = (i.val - 1) + (m + m) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      rw [hpar (i.val - 1) (i.val + 1) (by omega), pow_succ, mul_neg_one]
    · have hi0 : i.val = 0 := by omega
      rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega), pow_zero]
      rw [hpar (m + m - 1) 1 (by omega), pow_one]
  · simp only [cyclicReflectVec_apply, altVec_apply]
    have hkk : (k + k - i : Fin (m + m)).val = (2 * k.val + (m + m) - i.val) % (m + m) := by
      have hk := k.isLt; have hi := i.isLt
      rw [Fin.sub_def, Fin.val_add]
      dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hkk]
    have hmod : ((2 * k.val + (m + m) - i.val) % (m + m)) % 2 = i.val % 2 := by
      have hdiv := Nat.div_add_mod (2 * k.val + (m + m) - i.val) (m + m)
      have heven : ((m + m) * ((2 * k.val + (m + m) - i.val) / (m + m))) % 2 = 0 := by
        rw [Nat.mul_mod, show (m + m) % 2 = 0 by omega, zero_mul, Nat.zero_mod]
      have hi := i.isLt
      omega
    exact hpar _ _ hmod

/-- The constant vector `1` is an eigenvector with eigenvalue `1` of any symmetric
probability-conserving matrix, and every orthogonal vector has zero coordinate sum. -/
theorem mulVec_constVec_one_of_isProbConserving {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hprob : isProbConserving T) (hsym : T.IsSymm) :
    T *ᵥ constVec n 1 = constVec n 1 ∧
      ∀ v : Fin n → ℝ, dotProduct (constVec n 1) v = 0 → ∑ i, v i = 0 := by
  refine ⟨funext fun j ↦ ?_, fun v hv ↦ by simpa [dotProduct, constVec_apply] using hv⟩
  simp only [Matrix.mulVec, dotProduct, constVec_apply, mul_one]
  simpa only [Matrix.colMass_apply, hsym.apply] using hprob j

/-- `altVec 12` is an eigenvector of `threeBinMatrix 12` with eigenvalue `1 / 10` (`= 0.1`) and
lies in `ker (fiveBinMatrix 12)`. -/
theorem threeBinMatrix_twelve_mulVec_altVec :
    threeBinMatrix 12 *ᵥ altVec 12 = (1 / 10 : ℝ) • altVec 12 ∧
      fiveBinMatrix 12 *ᵥ altVec 12 = 0 := by
  constructor
  · ext j
    simp only [Matrix.mulVec, dotProduct, sum_fin_twelve, Pi.smul_apply, smul_eq_mul]
    fin_cases j <;>
      simp [altVec_apply, threeBinMatrix_apply, Matrix.cyclicDist_def] <;>
      norm_num
  · ext j
    simp only [Matrix.mulVec, dotProduct, sum_fin_twelve, Pi.zero_apply]
    fin_cases j <;>
      simp [altVec_apply, fiveBinMatrix_apply, Matrix.cyclicDist_def] <;>
      norm_num

end SymmetriesAndDegeneracy

end Papers.arxiv_2407_03458
