module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan R. Pote, Bhaskar D. Rao, "Maximum
   Likelihood-based Gridless DoA Estimation Using Structured Covariance Matrix Recovery and SBL
   with Grid Refinement", arXiv:2210.03266 (v1), https://arxiv.org/abs/2210.03266v1, DOI:
   https://doi.org/10.1109/TSP.2023.3254919. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03266.Defs

/-!
# Structured Covariance Recovery, Hole-Free Arrays, and Majorization–Minimization SDP

This module formalizes Section III.A and Section III.B of `arXiv:2210.03266v1` under standard
Lean axioms:

- **Difference coarray, aperture formula, and hole-free injectivity**: `differenceCoarray`,
  `differenceCoarray_symm`, `mem_differenceCoarray_bounds`,
  `aperture_sub_one_mem_differenceCoarray`, `aperture_eq_max_lag_add_one`, lag invariance of
  `dictionaryMatrix` and `sblCov`, `HasNoHoles`,
  `hasNoHoles_iff_differenceCoarray_eq`, `structCovInv`, `structCovInv_structCovMat`,
  `injective_structCovMat_iff`, and `hasNoHoles_ulaGridArray`.
- **Concrete examples and Remark 4**: `example1Array` (`{0, 1, 3}`), `example2Array` (`{0, 1, 4}`),
  explicit `3 × 3` matrix identities matching Figure 1, and `remark4_toeplitz_psd_strictly_stronger`
  showing that aperture-Toeplitz PSD is strictly stronger than `structCovMat` PSD.
- **Taylor `log det` majorization, Schur-complement SDP, Algorithm 1, Remark 3, and Remark 6**:
  `structCovMMTraceObj`, `structCovMMMajorizer`, `structCovMLECost_le_tangent`,
  `mem_hypograph_re_log_det_structCovMat_le_tangent`, `structCovSDPObj`, `StructCovSDPFeasible`,
  `isLeast_structCovSDPObj`, `structCovSDP_eq_majorized`, `structCovInitVec`,
  `re_trace_inv_initVec_mul`, `IsStructCovMMDescentStep`, `IsGlobalMinStructCovSDP`,
  `structCovMLECost_mmStep_le`, `structCovMLECost_mmStep_lt`, `antitone_structCovMLECost_of_mmSeq`,
  and `remark6_aperture_vandermonde`.
- **Non-vacuity witness**: `structuredCovariance_nonvacuity_witness`.

## Source correspondence

- `main.tex` Section III.A:
  majorization–minimization of `log det(Toep(v) + λ I)`, Schur-complement SDP, Algorithm 1
  (`StructCovMLE`), and identity initialization (Remark 3).
- `main.tex` Section III.B:
  difference coarray, exact aperture formula, lag invariance, hole-free injectivity, Examples 1–2,
  Remarks 4–6, and general missing-sensor majorization–minimization SDP.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2210_03266

/-! ### 1. Difference Coarray, Aperture Formula, Lag Invariance & Hole-Free Injectivity -/

section DifferenceCoarray

/-- Difference coarray `𝔻 = {p_i - p_j | i, j : Fin M}` of integer lags realized by a uniform-grid
array `A : UniformGridArray M` (`main.tex` Section III.B). -/
def differenceCoarray {M : ℕ} (A : UniformGridArray M) : Set ℤ :=
  {z | ∃ i j : Fin M, (A.pos i : ℤ) - A.pos j = z}

/-- Definitional expansion of `differenceCoarray`. -/
theorem differenceCoarray_def {M : ℕ} (A : UniformGridArray M) :
    differenceCoarray A = {z | ∃ i j : Fin M, (A.pos i : ℤ) - A.pos j = z} := by
  rfl

/-- Membership characterization for `differenceCoarray`. -/
@[simp, grind =]
theorem mem_differenceCoarray_iff {M : ℕ} (A : UniformGridArray M) (z : ℤ) :
    z ∈ differenceCoarray A ↔ ∃ i j : Fin M, (A.pos i : ℤ) - A.pos j = z := by
  rfl

/-- The difference coarray is symmetric about `0`: if `z ∈ differenceCoarray A`, then `-z` is also
in `differenceCoarray A`. -/
theorem differenceCoarray_symm {M : ℕ} {A : UniformGridArray M} {z : ℤ}
    (hz : z ∈ differenceCoarray A) : -z ∈ differenceCoarray A := by
  rcases (mem_differenceCoarray_iff A z).mp hz with ⟨i, j, hij⟩
  exact (mem_differenceCoarray_iff A (-z)).mpr ⟨j, i, by omega⟩

/-- Symmetry equivalence `-z ∈ differenceCoarray A ↔ z ∈ differenceCoarray A`. -/
theorem neg_mem_differenceCoarray_iff {M : ℕ} (A : UniformGridArray M) (z : ℤ) :
    -z ∈ differenceCoarray A ↔ z ∈ differenceCoarray A :=
  ⟨fun h ↦ neg_neg z ▸ differenceCoarray_symm h, differenceCoarray_symm⟩

/-- Every lag in `differenceCoarray A` lies strictly between `-A.aperture` and `A.aperture`. -/
theorem mem_differenceCoarray_bounds {M : ℕ} {A : UniformGridArray M} {z : ℤ}
    (hz : z ∈ differenceCoarray A) : -(A.aperture : ℤ) < z ∧ z < A.aperture := by
  rcases (mem_differenceCoarray_iff A z).mp hz with ⟨i, j, rfl⟩
  have hi : A.pos i < A.aperture := A.pos_lt i
  have hj : A.pos j < A.aperture := A.pos_lt j
  omega

/-- When `0 < M`, the maximum lag `A.aperture - 1` belongs to `differenceCoarray A`. -/
theorem aperture_sub_one_mem_differenceCoarray {M : ℕ} (A : UniformGridArray M) (hM : 0 < M) :
    ((A.aperture : ℤ) - 1) ∈ differenceCoarray A := by
  refine (mem_differenceCoarray_iff A _).mpr
    ⟨⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, ⟨0, hM⟩, ?_⟩
  have hzero : A.pos ⟨0, hM⟩ = 0 := A.pos_zero hM
  have hlast : A.pos ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ + 1 = A.aperture := A.pos_last hM
  omega

/-- **Exact aperture formula**: for `0 < M`, `(A.aperture : ℤ) - 1` is the
maximum element of `differenceCoarray A`, i.e. `M_apt = max_{d ∈ 𝔻} d + 1`. -/
theorem aperture_eq_max_lag_add_one {M : ℕ} (A : UniformGridArray M) (hM : 0 < M) :
    ((A.aperture : ℤ) - 1) ∈ differenceCoarray A ∧
      ∀ z ∈ differenceCoarray A, z ≤ (A.aperture : ℤ) - 1 :=
  ⟨aperture_sub_one_mem_differenceCoarray A hM,
    fun _ hz ↦ by linarith [(mem_differenceCoarray_bounds hz).2]⟩

/-- Entrywise expansion of `Φ diag(γ) Φ^H` for `Φ = dictionaryMatrix (realPositions A) u`
(`main.tex` Section III.B). -/
theorem dictionaryMatrix_mul_diagonal_mul_conjTranspose_apply {M G : ℕ} (A : UniformGridArray M)
    (u : Fin G → ℝ) (γ : Fin G → ℝ) (m n : Fin M) :
    (dictionaryMatrix (realPositions A) u * Matrix.diagonal (fun g ↦ (γ g : ℂ)) *
      (dictionaryMatrix (realPositions A) u)ᴴ) m n =
      ∑ g : Fin G, (γ g : ℂ) *
        Complex.exp (-(((A.pos m : ℤ) - A.pos n : ℤ) : ℂ) * Real.pi * Complex.I * u g) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, dictionaryMatrix_apply,
    steeringVec_apply, realPositions_apply, Complex.ofReal_natCast]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hstar : star (Complex.exp (-(A.pos n : ℂ) * Real.pi * Complex.I * u g)) =
      Complex.exp ((A.pos n : ℂ) * Real.pi * Complex.I * u g) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hstar, mul_comm _ (γ g : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Difference-coarray lag invariance of `Φ diag(γ) Φ^H`**: entries `(m, n)` and `(m', n')`
coincide whenever `A.pos m - A.pos n = A.pos m' - A.pos n'` (`main.tex` Section III.B). -/
theorem dictionaryMatrix_cov_entry_eq_of_lag_eq {M G : ℕ} (A : UniformGridArray M)
    (u : Fin G → ℝ) (γ : Fin G → ℝ) {m n m' n' : Fin M}
    (hlag : (A.pos m : ℤ) - A.pos n = (A.pos m' : ℤ) - A.pos n') :
    (dictionaryMatrix (realPositions A) u * Matrix.diagonal (fun g ↦ (γ g : ℂ)) *
      (dictionaryMatrix (realPositions A) u)ᴴ) m n =
      (dictionaryMatrix (realPositions A) u * Matrix.diagonal (fun g ↦ (γ g : ℂ)) *
        (dictionaryMatrix (realPositions A) u)ᴴ) m' n' := by
  rw [dictionaryMatrix_mul_diagonal_mul_conjTranspose_apply,
    dictionaryMatrix_mul_diagonal_mul_conjTranspose_apply, hlag]

/-- **Difference-coarray lag invariance of `sblCov`**: entries `(m, n)` and `(m', n')` of
`sblCov (dictionaryMatrix (realPositions A) u) γ lam` coincide whenever
`A.pos m - A.pos n = A.pos m' - A.pos n'`. -/
theorem sblCov_entry_eq_of_lag_eq {M G : ℕ} (A : UniformGridArray M) (u : Fin G → ℝ)
    (γ : Fin G → ℝ) (lam : ℝ) {m n m' n' : Fin M}
    (hlag : (A.pos m : ℤ) - A.pos n = (A.pos m' : ℤ) - A.pos n') :
    sblCov (dictionaryMatrix (realPositions A) u) γ lam m n =
      sblCov (dictionaryMatrix (realPositions A) u) γ lam m' n' := by
  rw [sblCov_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    dictionaryMatrix_cov_entry_eq_of_lag_eq A u γ hlag]
  congr 1
  have hdiag : m = n ↔ m' = n' := by
    have hpos : A.pos m = A.pos n ↔ A.pos m' = A.pos n' := by omega
    simpa only [A.strictMono.injective.eq_iff] using hpos
  by_cases hmn : m = n
  · have hm'n' : m' = n' := hdiag.mp hmn
    subst hmn hm'n'
    simp
  · have hm'n' : m' ≠ n' := fun h ↦ hmn (hdiag.mpr h)
    simp [Matrix.one_apply_ne hmn, Matrix.one_apply_ne hm'n']

/-- A uniform-grid array `A` has **no holes** in its difference coarray if every nonnegative lag
`0 ≤ d < A.aperture` belongs to `differenceCoarray A` (`main.tex` Section III.B). -/
def HasNoHoles {M : ℕ} (A : UniformGridArray M) : Prop :=
  ∀ d : Fin A.aperture, (d.1 : ℤ) ∈ differenceCoarray A

/-- Definitional expansion of `HasNoHoles`. -/
theorem hasNoHoles_def {M : ℕ} (A : UniformGridArray M) :
    HasNoHoles A ↔ ∀ d : Fin A.aperture, (d.1 : ℤ) ∈ differenceCoarray A := by
  rfl

/-- `HasNoHoles A` holds iff `differenceCoarray A` equals the full symmetric integer interval
`(-A.aperture, A.aperture)`. -/
theorem hasNoHoles_iff_differenceCoarray_eq {M : ℕ} (A : UniformGridArray M) :
    HasNoHoles A ↔ differenceCoarray A = Set.Ioo (-(A.aperture : ℤ)) (A.aperture : ℤ) := by
  constructor
  · intro hA
    ext z
    refine ⟨fun hz ↦ mem_differenceCoarray_bounds hz, fun hz ↦ ?_⟩
    rcases Set.mem_Ioo.mp hz with ⟨hlo, hhi⟩
    by_cases hz0 : 0 ≤ z
    · have hd : z.toNat < A.aperture := by omega
      simpa [Int.toNat_of_nonneg hz0] using hA ⟨z.toNat, hd⟩
    · have hneg : 0 ≤ -z := by omega
      have hd : (-z).toNat < A.aperture := by omega
      have hmem : -z ∈ differenceCoarray A := by
        simpa [Int.toNat_of_nonneg hneg] using hA ⟨(-z).toNat, hd⟩
      exact neg_neg z ▸ differenceCoarray_symm hmem
  · intro heq d
    rw [heq]
    exact ⟨by omega, by exact_mod_cast d.isLt⟩

/-- Left-inverse extractor `T⁻¹(R)` for `structCovMat A` (`main.tex` Section III.B): for each lag
`d : Fin A.aperture`, extracts `R i j` at a witness pair `(i, j)` with `i ≤ j` and
`A.pos j - A.pos i = d.1` (defaulting to `0` if lag `d` is missing). -/
def structCovInv {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) :
    Fin A.aperture → ℂ :=
  fun d ↦
    if h : ∃ p : Fin M × Fin M, p.1 ≤ p.2 ∧ A.pos p.2 - A.pos p.1 = d.1 then
      R (Classical.choose h).1 (Classical.choose h).2
    else 0

/-- Definitional expansion of `structCovInv`. -/
theorem structCovInv_def {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ) :
    structCovInv A R = fun d ↦
      if h : ∃ p : Fin M × Fin M, p.1 ≤ p.2 ∧ A.pos p.2 - A.pos p.1 = d.1 then
        R (Classical.choose h).1 (Classical.choose h).2
      else 0 := by
  rfl

/-- If lag `d` is realized in `differenceCoarray A` and every upper pair `(i, j)` with lag `d`
has `R i j = c`, then `structCovInv A R d = c`. -/
theorem structCovInv_eq_of_forall {M : ℕ} {A : UniformGridArray M}
    {R : Matrix (Fin M) (Fin M) ℂ} {d : Fin A.aperture} {c : ℂ}
    (hd : (d.1 : ℤ) ∈ differenceCoarray A)
    (hR : ∀ i j : Fin M, i ≤ j → A.pos j - A.pos i = d.1 → R i j = c) :
    structCovInv A R d = c := by
  have hex : ∃ p : Fin M × Fin M, p.1 ≤ p.2 ∧ A.pos p.2 - A.pos p.1 = d.1 := by
    rcases (mem_differenceCoarray_iff A (d.1 : ℤ)).mp hd with ⟨i, j, hij⟩
    have hpos : A.pos j ≤ A.pos i := by omega
    exact ⟨⟨j, i⟩, A.strictMono.le_iff_le.mp hpos, by dsimp; omega⟩
  rw [structCovInv_def]
  dsimp only
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  exact hR _ _ hspec.1 hspec.2

/-- When `A` has no holes in its difference coarray, `structCovInv A` is an exact left inverse
to `structCovMat A`. -/
theorem structCovInv_structCovMat {M : ℕ} (A : UniformGridArray M) (hA : HasNoHoles A)
    (v : Fin A.aperture → ℂ) :
    structCovInv A (structCovMat A v) = v := by
  ext d
  refine structCovInv_eq_of_forall (hA d) fun i j hij hlag ↦ ?_
  rw [structCovMat_apply_le A v hij]
  congr 1
  exact Fin.ext hlag

/-- **Injectivity iff hole-free difference coarray** (`main.tex` Section III.B):
`structCovMat A : (Fin A.aperture → ℂ) → Matrix (Fin M) (Fin M) ℂ` is injective if and only if
`A` has no holes. -/
theorem injective_structCovMat_iff {M : ℕ} (A : UniformGridArray M) :
    Function.Injective (structCovMat A) ↔ HasNoHoles A := by
  constructor
  · intro hinj d
    by_contra hd
    let v₀ : Fin A.aperture → ℂ := 0
    let v₁ : Fin A.aperture → ℂ := Pi.single d 1
    have hEq : structCovMat A v₀ = structCovMat A v₁ := by
      ext i j
      by_cases hij : i ≤ j
      · have hne : (⟨A.pos j - A.pos i, by have := A.pos_lt j; omega⟩ : Fin A.aperture) ≠ d := by
          intro heq
          apply hd
          refine (mem_differenceCoarray_iff A (d.1 : ℤ)).mpr ⟨j, i, ?_⟩
          have hle : A.pos i ≤ A.pos j := A.strictMono.monotone hij
          have hval : A.pos j - A.pos i = d.1 := congrArg Fin.val heq
          omega
        rw [structCovMat_apply_le A v₀ hij, structCovMat_apply_le A v₁ hij]
        simp [v₀, v₁, hne]
      · have hlt : j < i := lt_of_not_ge hij
        have hne : (⟨A.pos i - A.pos j, by have := A.pos_lt i; omega⟩ : Fin A.aperture) ≠ d := by
          intro heq
          apply hd
          refine (mem_differenceCoarray_iff A (d.1 : ℤ)).mpr ⟨i, j, ?_⟩
          have hlt' : A.pos j < A.pos i := A.strictMono hlt
          have hval : A.pos i - A.pos j = d.1 := congrArg Fin.val heq
          omega
        rw [structCovMat_apply_lt A v₀ hlt, structCovMat_apply_lt A v₁ hlt]
        simp [v₀, v₁, hne]
    have hv : v₀ = v₁ := hinj hEq
    have h01 : (0 : ℂ) = 1 := by simpa [v₀, v₁] using congrFun hv d
    exact zero_ne_one h01
  · intro hA v w hvw
    calc v = structCovInv A (structCovMat A v) := (structCovInv_structCovMat A hA v).symm
      _ = structCovInv A (structCovMat A w) := by rw [hvw]
      _ = w := structCovInv_structCovMat A hA w

/-- Every full ULA `ulaGridArray M hM` (`0 < M`) has no holes in its difference coarray. -/
theorem hasNoHoles_ulaGridArray {M : ℕ} (hM : 0 < M) : HasNoHoles (ulaGridArray M hM) := by
  intro d
  refine (mem_differenceCoarray_iff (ulaGridArray M hM) (d.1 : ℤ)).mpr
    ⟨⟨d.1, d.isLt⟩, ⟨0, hM⟩, ?_⟩
  simp

/-- On a full ULA, `structCovInv (ulaGridArray M hM)` recovers `v` from
`Matrix.toeplitzFromFirstRow M v`. -/
theorem structCovInv_toeplitzFromFirstRow {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) :
    structCovInv (ulaGridArray M hM) (Matrix.toeplitzFromFirstRow M v) = v := by
  rw [← structCovMat_ulaGridArray hM v]
  exact structCovInv_structCovMat (ulaGridArray M hM) (hasNoHoles_ulaGridArray hM) v

end DifferenceCoarray

/-! ### 2. Concrete Examples 1 & 2 (`fig:Egstructcovmat`) and Remark 4 -/

section ConcreteExamples

/-- **Example 1** (`main.tex` Section III.B, Figure 1(a)): 3-sensor sparse array at normalized
positions `ℙ = {0, 1, 3}` with aperture `M_apt = 4`. -/
@[expose]
def example1Array : UniformGridArray 3 where
  aperture := 4
  aperture_pos := by decide
  pos := ![0, 1, 3]
  pos_zero := fun _ ↦ by rfl
  strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  pos_lt := fun i ↦ by fin_cases i <;> decide
  pos_last := fun _ ↦ by rfl

/-- Aperture of `example1Array` equals `4`. -/
@[simp, grind =]
theorem example1Array_aperture : example1Array.aperture = 4 := by
  rfl

/-- Sensor positions of `example1Array` equal `![0, 1, 3]`. -/
@[simp, grind =]
theorem example1Array_pos (i : Fin 3) : example1Array.pos i = ![0, 1, 3] i := by
  rfl

/-- `example1Array` has no holes in its difference coarray (`𝔻 = {-3, -2, -1, 0, 1, 2, 3}`). -/
theorem hasNoHoles_example1Array : HasNoHoles example1Array := by
  intro d
  fin_cases d
  · exact (mem_differenceCoarray_iff _ _).mpr ⟨0, 0, by decide⟩
  · exact (mem_differenceCoarray_iff _ _).mpr ⟨1, 0, by decide⟩
  · exact (mem_differenceCoarray_iff _ _).mpr ⟨2, 1, by decide⟩
  · exact (mem_differenceCoarray_iff _ _).mpr ⟨2, 0, by decide⟩

/-- Explicit `3 × 3` matrix form of `structCovMat example1Array v` matching Figure 1(a). -/
theorem structCovMat_example1Array (v : Fin 4 → ℂ) :
    structCovMat example1Array v =
      ![![v 0, v 1, v 3],
        ![star (v 1), v 0, v 2],
        ![star (v 3), star (v 2), v 0]] := by
  have hdef := structCovMat_def example1Array v
  rw [hdef]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> rfl

/-- `structCovInv example1Array` is a left inverse to `structCovMat example1Array`. -/
theorem structCovInv_structCovMat_example1Array (v : Fin 4 → ℂ) :
    structCovInv example1Array (structCovMat example1Array v) = v :=
  structCovInv_structCovMat example1Array hasNoHoles_example1Array v

/-- `structCovMat example1Array` is injective. -/
theorem injective_structCovMat_example1Array : Function.Injective (structCovMat example1Array) :=
  (injective_structCovMat_iff example1Array).mpr hasNoHoles_example1Array

/-- **Example 2** (`main.tex` Section III.B, Figure 1(b)): 3-sensor sparse array at normalized
positions `ℙ = {0, 1, 4}` with aperture `M_apt = 5` and a hole at lag `±2`. -/
@[expose]
def example2Array : UniformGridArray 3 where
  aperture := 5
  aperture_pos := by decide
  pos := ![0, 1, 4]
  pos_zero := fun _ ↦ by rfl
  strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  pos_lt := fun i ↦ by fin_cases i <;> decide
  pos_last := fun _ ↦ by rfl

/-- Aperture of `example2Array` equals `5`. -/
@[simp, grind =]
theorem example2Array_aperture : example2Array.aperture = 5 := by
  rfl

/-- Sensor positions of `example2Array` equal `![0, 1, 4]`. -/
@[simp, grind =]
theorem example2Array_pos (i : Fin 3) : example2Array.pos i = ![0, 1, 4] i := by
  rfl

/-- Lag `2` is missing from `differenceCoarray example2Array`. -/
theorem two_not_mem_differenceCoarray_example2Array :
    (2 : ℤ) ∉ differenceCoarray example2Array := by
  intro h
  rcases (mem_differenceCoarray_iff example2Array 2).mp h with ⟨i, j, hij⟩
  fin_cases i <;> fin_cases j <;> contradiction

/-- `example2Array` has a hole in its difference coarray (`lag 2` is absent). -/
theorem not_hasNoHoles_example2Array : ¬ HasNoHoles example2Array := by
  intro h
  exact two_not_mem_differenceCoarray_example2Array (h ⟨2, by decide⟩)

/-- Explicit `3 × 3` matrix form of `structCovMat example2Array v` matching Figure 1(b), in which
entry `v 2` never appears. -/
theorem structCovMat_example2Array (v : Fin 5 → ℂ) :
    structCovMat example2Array v =
      ![![v 0, v 1, v 4],
        ![star (v 1), v 0, v 3],
        ![star (v 4), star (v 3), v 0]] := by
  have hdef := structCovMat_def example2Array v
  rw [hdef]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> rfl

/-- `structCovMat example2Array` is not injective. -/
theorem not_injective_structCovMat_example2Array :
    ¬ Function.Injective (structCovMat example2Array) := by
  rw [injective_structCovMat_iff]
  exact not_hasNoHoles_example2Array

private lemma isHermitian_structCovMat_example1_witness :
    (structCovMat example1Array ![1, (4 / 5 : ℂ), 0, 0]).IsHermitian := by
  have hsm := structCovMat_example1Array ![1, (4 / 5 : ℂ), 0, 0]
  rw [Matrix.IsHermitian]
  ext i j
  rw [Matrix.conjTranspose_apply, hsm]
  fin_cases i <;> fin_cases j <;> simp

/-- **Remark 4** (`main.tex` Section III.B): imposing `(Toep v).PosSemidef` implies
`(structCovMat A v).PosSemidef`, and is strictly stronger even on hole-free arrays: on
`example1Array`, `v = ![1, 4 / 5, 0, 0]` makes `structCovMat example1Array v` positive definite
(hence PSD), yet `Matrix.toeplitzFromFirstRow 4 v` is not positive semidefinite. -/
theorem remark4_toeplitz_psd_strictly_stronger :
    (∀ {M : ℕ} (A : UniformGridArray M) (v : Fin A.aperture → ℂ),
      (Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef → (structCovMat A v).PosSemidef) ∧
      (let v : Fin 4 → ℂ := ![1, (4 / 5 : ℂ), 0, 0]
      (structCovMat example1Array v).PosDef ∧ (structCovMat example1Array v).PosSemidef ∧
        ¬ (Matrix.toeplitzFromFirstRow 4 v).PosSemidef) := by
  refine ⟨fun A _ hv ↦ posSemidef_structCovMat_of_posSemidef_toeplitzFromFirstRow A hv, ?_⟩
  dsimp only
  let v : Fin 4 → ℂ := ![1, (4 / 5 : ℂ), 0, 0]
  have hPD : (structCovMat example1Array v).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos isHermitian_structCovMat_example1_witness
      fun x hx ↦ ?_
    have hmat : ∀ i j : Fin 3, structCovMat example1Array v i j =
        ![![1, (4 / 5 : ℂ), 0],
          ![(4 / 5 : ℂ), 1, 0],
          ![0, 0, 1]] i j := by
      intro i j
      rw [structCovMat_example1Array]
      fin_cases i <;> fin_cases j <;> simp [v]
    have hquad : star x ⬝ᵥ structCovMat example1Array v *ᵥ x =
        ((1 / 5 : ℝ) : ℂ) * (star (x 0) * x 0 + star (x 1) * x 1) +
          ((4 / 5 : ℝ) : ℂ) * (star (x 0 + x 1) * (x 0 + x 1)) + star (x 2) * x 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, hmat]
      simp [star_add]
      ring
    have hre : Complex.re (star x ⬝ᵥ structCovMat example1Array v *ᵥ x) =
        (1 / 5 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) +
          (4 / 5 : ℝ) * ‖x 0 + x 1‖ ^ 2 + ‖x 2‖ ^ 2 := by
      rw [hquad]
      simp only [Complex.star_def]
      rw [Complex.conj_mul', Complex.conj_mul', Complex.conj_mul', Complex.conj_mul']
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← Complex.ofReal_pow]
    have hpos : 0 < Complex.re (star x ⬝ᵥ structCovMat example1Array v *ᵥ x) := by
      rw [hre]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i
        fin_cases i <;> tauto
      have h0 : 0 ≤ ‖x 0‖ ^ 2 := sq_nonneg _
      have h1 : 0 ≤ ‖x 1‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖x 2‖ ^ 2 := sq_nonneg _
      have h01 : 0 ≤ ‖x 0 + x 1‖ ^ 2 := sq_nonneg _
      rcases hne with hne0 | hne1 | hne2
      · have hp : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne0); linarith
      · have hp : 0 < ‖x 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne1); linarith
      · have hp : 0 < ‖x 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne2); linarith
    exact Complex.lt_def.mpr ⟨hpos, (isHermitian_structCovMat_example1_witness
      |>.im_star_dotProduct_mulVec_mul_self x).symm⟩
  have hNotPSD : ¬ (Matrix.toeplitzFromFirstRow 4 v).PosSemidef := by
    intro hPSD
    let y : Fin 4 → ℂ := ![1, -1, 1, -1]
    have hnn := hPSD.dotProduct_mulVec_nonneg y
    have hquad : star y ⬝ᵥ Matrix.toeplitzFromFirstRow 4 v *ᵥ y = (-4 / 5 : ℂ) := by
      have hT : ∀ i j : Fin 4, Matrix.toeplitzFromFirstRow 4 v i j =
          ![![1, (4 / 5 : ℂ), 0, 0],
            ![(4 / 5 : ℂ), 1, (4 / 5 : ℂ), 0],
            ![0, (4 / 5 : ℂ), 1, (4 / 5 : ℂ)],
            ![0, 0, (4 / 5 : ℂ), 1]] i j := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [v, Matrix.toeplitzFromFirstRow_apply_le, Matrix.toeplitzFromFirstRow_apply_lt]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, y, Pi.star_apply]
      simp_rw [hT]
      norm_num
    rw [hquad] at hnn
    have hre : (0 : ℝ) ≤ (-4 / 5 : ℝ) := by
      simpa using (Complex.le_def.mp hnn).1
    norm_num at hre
  exact ⟨hPD, hPD.posSemidef, hNotPSD⟩

end ConcreteExamples

/-! ### 3. Taylor `log det` Majorization, Schur-Complement SDP, Algorithm 1 & Remarks 3, 6 -/

section MajorizationSDP

/-- Majorized trace objective (with `vPrev`-constant dropped) from `eq:nulacost`:
`Re tr((T(vPrev) + λ I)⁻¹ T(v)) + Re tr((T(v) + λ I)⁻¹ R)`. -/
def structCovMMTraceObj {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (vPrev : Fin A.aperture → ℂ) (lam : ℝ) (v : Fin A.aperture → ℂ) : ℝ :=
  Complex.re ((structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ * structCovMat A v).trace +
    Complex.re ((structCovMat A v + (lam : ℂ) • 1)⁻¹ * R).trace

/-- Definitional expansion of `structCovMMTraceObj`. -/
theorem structCovMMTraceObj_def {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (vPrev : Fin A.aperture → ℂ) (lam : ℝ) (v : Fin A.aperture → ℂ) :
    structCovMMTraceObj A R vPrev lam v =
      Complex.re ((structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ * structCovMat A v).trace +
        Complex.re ((structCovMat A v + (lam : ℂ) • 1)⁻¹ * R).trace := by
  rfl

/-- Full first-order tangent majorizer of `structCovMLECost A R · lam` at iterate `vPrev`. -/
def structCovMMMajorizer {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (vPrev : Fin A.aperture → ℂ) (lam : ℝ) (v : Fin A.aperture → ℂ) : ℝ :=
  Real.log (Complex.re (structCovMat A vPrev + (lam : ℂ) • 1).det) +
    Complex.re ((structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ * structCovMat A (v - vPrev)).trace +
    Complex.re ((structCovMat A v + (lam : ℂ) • 1)⁻¹ * R).trace

/-- Definitional expansion of `structCovMMMajorizer`. -/
theorem structCovMMMajorizer_def {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (vPrev : Fin A.aperture → ℂ) (lam : ℝ) (v : Fin A.aperture → ℂ) :
    structCovMMMajorizer A R vPrev lam v =
      Real.log (Complex.re (structCovMat A vPrev + (lam : ℂ) • 1).det) +
        Complex.re ((structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ * structCovMat A (v - vPrev)).trace +
        Complex.re ((structCovMat A v + (lam : ℂ) • 1)⁻¹ * R).trace := by
  rfl

/-- Relationship between the full majorizer `structCovMMMajorizer` and the dropped-constant
trace objective `structCovMMTraceObj` (`eq:nulacost`). -/
theorem structCovMMMajorizer_eq_const_add_traceObj {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (vPrev : Fin A.aperture → ℂ) (lam : ℝ)
    (v : Fin A.aperture → ℂ) :
    structCovMMMajorizer A R vPrev lam v =
      (Real.log (Complex.re (structCovMat A vPrev + (lam : ℂ) • 1).det) -
        Complex.re ((structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ * structCovMat A vPrev).trace) +
        structCovMMTraceObj A R vPrev lam v := by
  rw [structCovMMMajorizer_def, structCovMMTraceObj_def, structCovMat_sub, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re]
  ring

/-- `structCovMMMajorizer` touches `structCovMLECost` at `v = vPrev`. -/
@[simp]
theorem structCovMMMajorizer_self {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (vPrev : Fin A.aperture → ℂ) (lam : ℝ) :
    structCovMMMajorizer A R vPrev lam vPrev = structCovMLECost A R vPrev lam := by
  rw [structCovMMMajorizer_def, sub_self, structCovMat_zero, Matrix.mul_zero, Matrix.trace_zero,
    Complex.zero_re, add_zero, structCovMLECost_def, gaussNegLogLik_def]

/-- First-order concavity upper bound: `structCovMLECost A R v lam ≤ structCovMMMajorizer A R vPrev
lam v` whenever both `T(vPrev) + λ I` and `T(v) + λ I` are positive definite. -/
theorem structCovMLECost_le_structCovMMMajorizer {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {vPrev v : Fin A.aperture → ℂ} {lam : ℝ}
    (hPrev : (structCovMat A vPrev + (lam : ℂ) • 1).PosDef)
    (hNext : (structCovMat A v + (lam : ℂ) • 1).PosDef) :
    structCovMLECost A R v lam ≤ structCovMMMajorizer A R vPrev lam v := by
  rw [structCovMLECost_def, gaussNegLogLik_def, structCovMMMajorizer_def]
  have hlog := Matrix.re_log_det_le_add_re_trace_mul_sub hPrev hNext
  have hdiff : (structCovMat A v + (lam : ℂ) • 1) - (structCovMat A vPrev + (lam : ℂ) • 1) =
      structCovMat A (v - vPrev) := by
    rw [structCovMat_sub]
    abel
  rw [hdiff] at hlog
  linarith

/-- **Taylor majorization inequality for `StructCovMLE`** (`main.tex` Section III.A & III.B):
bounding `structCovMLECost A R v lam` by its tangent majorizer at `vPrev`, with equality at
`v = vPrev`. -/
theorem structCovMLECost_le_tangent {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {vPrev v : Fin A.aperture → ℂ} {lam : ℝ}
    (hPrev : (structCovMat A vPrev + (lam : ℂ) • 1).PosDef)
    (hNext : (structCovMat A v + (lam : ℂ) • 1).PosDef) :
    structCovMLECost A R v lam ≤
      structCovMLECost A R vPrev lam +
        Complex.re ((structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ * structCovMat A (v - vPrev)).trace +
        (Complex.re ((structCovMat A v + (lam : ℂ) • 1)⁻¹ * R).trace -
          Complex.re ((structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ * R).trace) := by
  have hmaj := structCovMLECost_le_structCovMMMajorizer A R hPrev hNext
  rw [structCovMMMajorizer_def] at hmaj
  simp only [structCovMLECost_def, gaussNegLogLik_def] at hmaj ⊢
  linarith

/-- Difference form of majorization using `structCovMMTraceObj`:
`MLE(v) - MLE(vPrev) ≤ mmTraceObj(v) - mmTraceObj(vPrev)`. -/
theorem structCovMLECost_sub_le_mmTraceObj_sub {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) {vPrev v : Fin A.aperture → ℂ} {lam : ℝ}
    (hPrev : (structCovMat A vPrev + (lam : ℂ) • 1).PosDef)
    (hNext : (structCovMat A v + (lam : ℂ) • 1).PosDef) :
    structCovMLECost A R v lam - structCovMLECost A R vPrev lam ≤
      structCovMMTraceObj A R vPrev lam v - structCovMMTraceObj A R vPrev lam vPrev := by
  have h := structCovMLECost_le_structCovMMMajorizer A R hPrev hNext
  rw [structCovMMMajorizer_eq_const_add_traceObj] at h
  have hself := structCovMMMajorizer_self A R vPrev lam
  rw [structCovMMMajorizer_eq_const_add_traceObj] at hself
  linarith

/-- **Supporting hyperplane to the `log det` hypograph** (`main.tex` Section III.A):
any `p = (v, t)` in `{q : (v, t) | t ≤ log Re det (T(v) + λ I)}` lies below the tangent hyperplane
at `vPrev`. -/
theorem mem_hypograph_re_log_det_structCovMat_le_tangent {M : ℕ} (A : UniformGridArray M)
    {vPrev : Fin A.aperture → ℂ} {lam : ℝ} {p : (Fin A.aperture → ℂ) × ℝ}
    (hPrev : (structCovMat A vPrev + (lam : ℂ) • 1).PosDef)
    (hNext : (structCovMat A p.1 + (lam : ℂ) • 1).PosDef)
    (hp : p ∈ {q : (Fin A.aperture → ℂ) × ℝ |
      q.2 ≤ Real.log (Complex.re (structCovMat A q.1 + (lam : ℂ) • 1).det)}) :
    p.2 ≤ Real.log (Complex.re (structCovMat A vPrev + (lam : ℂ) • 1).det) +
      Complex.re ((structCovMat A vPrev +
        (lam : ℂ) • 1)⁻¹ * structCovMat A (p.1 - vPrev)).trace := by
  have ht : p.2 ≤ Real.log (Complex.re (structCovMat A p.1 + (lam : ℂ) • 1).det) := hp
  have hlog := Matrix.re_log_det_le_add_re_trace_mul_sub hPrev hNext
  have hdiff : (structCovMat A p.1 + (lam : ℂ) • 1) - (structCovMat A vPrev + (lam : ℂ) • 1) =
      structCovMat A (p.1 - vPrev) := by
    rw [structCovMat_sub]
    abel
  rw [hdiff] at hlog
  linarith

/-- Schur-complement SDP objective function:
`Re tr((T(vPrev) + λ I)⁻¹ T(v)) + Re tr(U R)`. -/
def structCovSDPObj {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (vPrev : Fin A.aperture → ℂ) (lam : ℝ) (v : Fin A.aperture → ℂ)
    (U : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Complex.re ((structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ * structCovMat A v).trace +
    Complex.re (U * R).trace

/-- Definitional expansion of `structCovSDPObj`. -/
theorem structCovSDPObj_def {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (vPrev : Fin A.aperture → ℂ) (lam : ℝ) (v : Fin A.aperture → ℂ)
    (U : Matrix (Fin M) (Fin M) ℂ) :
    structCovSDPObj A R vPrev lam v U =
      Complex.re ((structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ * structCovMat A v).trace +
        Complex.re (U * R).trace := by
  rfl

/-- Feasibility predicate for the Schur-complement SDP:
`(v, lam)` is feasible for `StructCovMLE` and `[[U, I], [I, T(v) + λ I]] ⪰ 0`. -/
def StructCovSDPFeasible {M : ℕ} (A : UniformGridArray M) (v : Fin A.aperture → ℂ) (lam : ℝ)
    (U : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  StructCovFeasible A v lam ∧
    (Matrix.fromBlocks U 1 1 (structCovMat A v + (lam : ℂ) • 1)).PosSemidef

/-- Definitional expansion of `StructCovSDPFeasible`. -/
theorem structCovSDPFeasible_def {M : ℕ} (A : UniformGridArray M) (v : Fin A.aperture → ℂ)
    (lam : ℝ) (U : Matrix (Fin M) (Fin M) ℂ) :
    StructCovSDPFeasible A v lam U ↔
      StructCovFeasible A v lam ∧
        (Matrix.fromBlocks U 1 1 (structCovMat A v + (lam : ℂ) • 1)).PosSemidef := by
  rfl

/-- Any `StructCovFeasible A v lam` extends to a `StructCovSDPFeasible` point by setting
`U = (structCovMat A v + (lam : ℂ) • 1)⁻¹`. -/
theorem structCovSDPFeasible_self {M : ℕ} (A : UniformGridArray M) {v : Fin A.aperture → ℂ}
    {lam : ℝ} (hv : StructCovFeasible A v lam) :
    StructCovSDPFeasible A v lam (structCovMat A v + (lam : ℂ) • 1)⁻¹ :=
  ⟨hv, Matrix.fromBlocks_inv_one_posSemidef ((structCovFeasible_def A v lam).mp hv).2.2⟩

/-- Evaluation of `structCovSDPObj` at `U = (structCovMat A v + (lam : ℂ) • 1)⁻¹`. -/
theorem structCovSDPObj_self_inv {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (vPrev : Fin A.aperture → ℂ) (lam : ℝ) (v : Fin A.aperture → ℂ) :
    structCovSDPObj A R vPrev lam v (structCovMat A v + (lam : ℂ) • 1)⁻¹ =
      structCovMMTraceObj A R vPrev lam v := by
  rfl

/-- For any feasible `(v, U)`, `structCovMMTraceObj` lower-bounds `structCovSDPObj`. -/
theorem structCovMMTraceObj_le_structCovSDPObj {M : ℕ} (A : UniformGridArray M)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) (vPrev : Fin A.aperture → ℂ)
    {lam : ℝ} {v : Fin A.aperture → ℂ} {U : Matrix (Fin M) (Fin M) ℂ}
    (hSDP : StructCovSDPFeasible A v lam U) :
    structCovMMTraceObj A R vPrev lam v ≤ structCovSDPObj A R vPrev lam v U := by
  rw [structCovMMTraceObj_def, structCovSDPObj_def]
  have hC : (structCovMat A v + (lam : ℂ) • 1).PosDef :=
    ((structCovFeasible_def A v lam).mp hSDP.1).2.2
  have htr := Matrix.re_trace_inv_mul_le_of_fromBlocks hC hR hSDP.2
  linarith

/-- **Schur-complement SDP variational characterization**: for fixed feasible `(v, lam)`,
`structCovMMTraceObj A R vPrev lam v` is the least value of `structCovSDPObj A R vPrev lam v U`
over all `U` satisfying `StructCovSDPFeasible A v lam U`, attained at `U = (T(v) + λ I)⁻¹`. -/
theorem isLeast_structCovSDPObj {M : ℕ} (A : UniformGridArray M)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) (vPrev : Fin A.aperture → ℂ)
    {lam : ℝ} {v : Fin A.aperture → ℂ} (hv : StructCovFeasible A v lam) :
    IsLeast {t : ℝ | ∃ U : Matrix (Fin M) (Fin M) ℂ,
        StructCovSDPFeasible A v lam U ∧ t = structCovSDPObj A R vPrev lam v U}
      (structCovMMTraceObj A R vPrev lam v) := by
  refine ⟨⟨(structCovMat A v + (lam : ℂ) • 1)⁻¹, structCovSDPFeasible_self A hv, rfl⟩, ?_⟩
  rintro _ ⟨U, hSDP, rfl⟩
  exact structCovMMTraceObj_le_structCovSDPObj A hR vPrev hSDP

/-- **Equivalence between the majorized problem (`eq:nulacost`) and the Schur-complement SDP
(`eq:genarr`)**: for `R.PosSemidef`, `(T(vPrev) + λ I).PosDef`, and a feasible baseline `v₀` (which
implies `0 ≤ lam`), minimizing over `(v, U)` in the SDP yields the same infimum as minimizing
`structCovMMTraceObj` over `v`, and for every feasible `v` the `U`-infimum equals
`structCovMMTraceObj`. -/
theorem structCovSDP_eq_majorized {M : ℕ} (A : UniformGridArray M)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) {vPrev : Fin A.aperture → ℂ} {lam : ℝ}
    (hPrev : (structCovMat A vPrev + (lam : ℂ) • 1).PosDef)
    (v₀ : Fin A.aperture → ℂ) (hv₀ : StructCovFeasible A v₀ lam) :
    (∀ v, StructCovFeasible A v lam →
      sInf {t : ℝ | ∃ U : Matrix (Fin M) (Fin M) ℂ,
        StructCovSDPFeasible A v lam U ∧ t = structCovSDPObj A R vPrev lam v U} =
        structCovMMTraceObj A R vPrev lam v) ∧
      sInf {t : ℝ | ∃ v U, StructCovSDPFeasible A v lam U ∧
        t = structCovSDPObj A R vPrev lam v U} =
        sInf {t : ℝ | ∃ v, StructCovFeasible A v lam ∧
          t = structCovMMTraceObj A R vPrev lam v} := by
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · have hL := isLeast_structCovSDPObj A hR vPrev hv
    exact le_antisymm (csInf_le ⟨_, hL.2⟩ hL.1) (le_csInf ⟨_, hL.1⟩ hL.2)
  · have hnonneg_mm : ∀ v, StructCovFeasible A v lam →
        0 ≤ structCovMMTraceObj A R vPrev lam v := by
      intro v hv
      rw [structCovMMTraceObj_def]
      have hfv := (structCovFeasible_def A v lam).mp hv
      have hTv_psd : (structCovMat A v).PosSemidef :=
        posSemidef_structCovMat_of_posSemidef_toeplitzFromFirstRow A hfv.1
      have h1 : 0 ≤ Complex.re ((structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ *
          structCovMat A v).trace :=
        hPrev.inv.posSemidef.re_trace_mul_nonneg hTv_psd
      have h2 : 0 ≤ Complex.re ((structCovMat A v + (lam : ℂ) • 1)⁻¹ * R).trace :=
        hfv.2.2.inv.posSemidef.re_trace_mul_nonneg hR
      linarith
    have hbdd_sdp : BddBelow {t : ℝ | ∃ v U, StructCovSDPFeasible A v lam U ∧
        t = structCovSDPObj A R vPrev lam v U} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, U, hSDP, rfl⟩
      exact le_trans (hnonneg_mm v hSDP.1) (structCovMMTraceObj_le_structCovSDPObj A hR vPrev hSDP)
    have hne_mm : {t : ℝ | ∃ v, StructCovFeasible A v lam ∧
        t = structCovMMTraceObj A R vPrev lam v}.Nonempty :=
      ⟨_, v₀, hv₀, rfl⟩
    apply le_antisymm
    · refine csInf_le_csInf hbdd_sdp hne_mm ?_
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, _, structCovSDPFeasible_self A hv, rfl⟩
    · refine le_csInf ⟨_, v₀, _, structCovSDPFeasible_self A hv₀, rfl⟩ ?_
      rintro _ ⟨v, U, hSDP, rfl⟩
      have hmem : structCovMMTraceObj A R vPrev lam v ∈
          {t : ℝ | ∃ v', StructCovFeasible A v' lam ∧ t = structCovMMTraceObj A R vPrev lam v'} :=
        ⟨v, hSDP.1, rfl⟩
      exact le_trans (csInf_le ⟨0, fun _ ⟨v', hv', ht⟩ ↦ ht ▸ hnonneg_mm v' hv'⟩ hmem)
        (structCovMMTraceObj_le_structCovSDPObj A hR vPrev hSDP)

/-- On a full ULA `ulaGridArray M hM`, `structCovSDPObj` and `StructCovSDPFeasible` specialize
directly to the Toeplitz SDP in `eq:sdptoep`. -/
theorem structCovSDP_ulaGridArray {M : ℕ} (hM : 0 < M) (R : Matrix (Fin M) (Fin M) ℂ)
    (vPrev v : Fin M → ℂ) (lam : ℝ) (U : Matrix (Fin M) (Fin M) ℂ) :
    structCovSDPObj (ulaGridArray M hM) R vPrev lam v U =
      Complex.re ((Matrix.toeplitzFromFirstRow M vPrev + (lam : ℂ) • 1)⁻¹ *
        Matrix.toeplitzFromFirstRow M v).trace + Complex.re (U * R).trace ∧
      (StructCovSDPFeasible (ulaGridArray M hM) v lam U ↔
        (Matrix.toeplitzFromFirstRow M v).PosSemidef ∧ 0 ≤ lam ∧
          (Matrix.toeplitzFromFirstRow M v + (lam : ℂ) • 1).PosDef ∧
          (Matrix.fromBlocks U 1 1
            (Matrix.toeplitzFromFirstRow M v + (lam : ℂ) • 1)).PosSemidef) := by
  have hmPrev : structCovMat (ulaGridArray M hM) vPrev = Matrix.toeplitzFromFirstRow M vPrev :=
    structCovMat_ulaGridArray hM vPrev
  have hm : structCovMat (ulaGridArray M hM) v = Matrix.toeplitzFromFirstRow M v :=
    structCovMat_ulaGridArray hM v
  have hobj := structCovSDPObj_def (ulaGridArray M hM) R vPrev lam v U
  have hsdp := structCovSDPFeasible_def (ulaGridArray M hM) v lam U
  have hcov : StructCovFeasible (ulaGridArray M hM) v lam ↔
      (Matrix.toeplitzFromFirstRow M v).PosSemidef ∧ 0 ≤ lam ∧
        (structCovMat (ulaGridArray M hM) v + (lam : ℂ) • 1).PosDef :=
    structCovFeasible_def (ulaGridArray M hM) v lam
  rw [hmPrev, hm] at hobj
  rw [hm] at hsdp hcov
  exact ⟨hobj, by simp only [hsdp, hcov, and_assoc]⟩

/-- Identity-covariance initialization vector `v₀ = e₁ = [1, 0, ..., 0]^T` used in Algorithm 1
(`alg:glssr`) and Remark 3 (`rem:initial`). -/
def structCovInitVec (n : ℕ) : Fin n → ℂ :=
  fun (d : Fin n) ↦ if (d : ℕ) = 0 then (1 : ℂ) else 0

/-- Definitional expansion of `structCovInitVec`. -/
theorem structCovInitVec_def (n : ℕ) :
    structCovInitVec n = fun (d : Fin n) ↦ if (d : ℕ) = 0 then (1 : ℂ) else 0 := by
  rfl

/-- Entrywise evaluation of `structCovInitVec`. -/
@[simp, grind =]
theorem structCovInitVec_apply (n : ℕ) (d : Fin n) :
    structCovInitVec n d = if (d : ℕ) = 0 then (1 : ℂ) else 0 := by
  rfl

/-- At `v₀ = structCovInitVec A.aperture`, the structured covariance matrix equals the identity. -/
@[simp]
theorem structCovMat_initVec {M : ℕ} (A : UniformGridArray M) :
    structCovMat A (structCovInitVec A.aperture) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [structCovMat_diag]
    simp
  · by_cases hle : i ≤ j
    · have hlt : i < j := lt_of_le_of_ne hle hij
      have hpos : A.pos i < A.pos j := A.strictMono hlt
      rw [structCovMat_apply_le A _ hle, Matrix.one_apply_ne hij, structCovInitVec_apply]
      split_ifs with h
      · exact absurd h (by dsimp; omega)
      · rfl
    · have hlt : j < i := lt_of_not_ge hle
      have hpos : A.pos j < A.pos i := A.strictMono hlt
      rw [structCovMat_apply_lt A _ hlt, Matrix.one_apply_ne hij, structCovInitVec_apply]
      split_ifs with h
      · exact absurd h (by dsimp; omega)
      · simp

/-- At `v₀ = structCovInitVec n`, the aperture-level Toeplitz matrix equals the identity. -/
@[simp]
theorem toeplitzFromFirstRow_initVec (n : ℕ) :
    Matrix.toeplitzFromFirstRow n (structCovInitVec n) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.toeplitzFromFirstRow_diag]
    simp
  · by_cases hle : i ≤ j
    · have hlt : i < j := lt_of_le_of_ne hle hij
      rw [Matrix.toeplitzFromFirstRow_apply_le _ hle, Matrix.one_apply_ne hij,
        structCovInitVec_apply]
      split_ifs with h
      · exact absurd h (by dsimp; omega)
      · rfl
    · have hlt : j < i := lt_of_not_ge hle
      rw [Matrix.toeplitzFromFirstRow_apply_lt _ hlt, Matrix.one_apply_ne hij,
        structCovInitVec_apply]
      split_ifs with h
      · exact absurd h (by dsimp; omega)
      · simp

/-- The initial vector `structCovInitVec A.aperture` is feasible for every `0 ≤ lam`. -/
theorem structCovFeasible_initVec {M : ℕ} (A : UniformGridArray M) {lam : ℝ} (hlam : 0 ≤ lam) :
    StructCovFeasible A (structCovInitVec A.aperture) lam := by
  rw [structCovFeasible_def]
  refine ⟨?_, hlam, ?_⟩
  · rw [toeplitzFromFirstRow_initVec]
    exact Matrix.PosSemidef.one
  · rw [structCovMat_initVec]
    have h1lam : 0 < 1 + lam := by linarith
    have heq : (1 : Matrix (Fin M) (Fin M) ℂ) + (lam : ℂ) • 1 =
        (1 + lam : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    rw [heq]
    exact (Matrix.PosDef.one (n := Fin M) (R := ℂ)).smul h1lam

/-- **Remark 3**: initializing with `v₀ = structCovInitVec A.aperture`
reduces the majorized weighted-trace term to `(1 + lam)⁻¹ * Re tr(T(v))` (and directly to
`Re tr(T(v))` when `lam = 0`). -/
theorem re_trace_inv_initVec_mul {M : ℕ} (A : UniformGridArray M) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : Fin A.aperture → ℂ) :
    Complex.re ((structCovMat A (structCovInitVec A.aperture) + (lam : ℂ) • 1)⁻¹ *
      structCovMat A v).trace = (1 + lam)⁻¹ * Complex.re (structCovMat A v).trace := by
  have h1lam : (1 + lam : ℝ) ≠ 0 := by linarith
  have hC : structCovMat A (structCovInitVec A.aperture) + (lam : ℂ) • 1 =
      (((1 + lam : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    rw [structCovMat_initVec]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hinv : ((((1 + lam : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))⁻¹ =
      ((((1 + lam)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ h1lam, Complex.ofReal_one, one_smul]
  rw [hC, hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- One step of the majorization–minimization SDP algorithm (`alg:glssr`): `vNext` admits an
epigraph matrix `U` such that `(vNext, U)` is `StructCovSDPFeasible` and achieves SDP objective at
most that of `(vPrev, (T(vPrev) + λ I)⁻¹)`. -/
def IsStructCovMMDescentStep {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (lam : ℝ) (vPrev vNext : Fin A.aperture → ℂ) : Prop :=
  ∃ U : Matrix (Fin M) (Fin M) ℂ,
    StructCovSDPFeasible A vNext lam U ∧
      structCovSDPObj A R vPrev lam vNext U ≤
        structCovSDPObj A R vPrev lam vPrev (structCovMat A vPrev + (lam : ℂ) • 1)⁻¹

/-- Definitional expansion of `IsStructCovMMDescentStep`. -/
theorem isStructCovMMDescentStep_def {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (lam : ℝ) (vPrev vNext : Fin A.aperture → ℂ) :
    IsStructCovMMDescentStep A R lam vPrev vNext ↔
      ∃ U : Matrix (Fin M) (Fin M) ℂ,
        StructCovSDPFeasible A vNext lam U ∧
          structCovSDPObj A R vPrev lam vNext U ≤
            structCovSDPObj A R vPrev lam vPrev (structCovMat A vPrev + (lam : ℂ) • 1)⁻¹ := by
  rfl

/-- Global optimality predicate for one subproblem SDP (`eq:sdptoep` / `eq:genarr`). -/
def IsGlobalMinStructCovSDP {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (vPrev : Fin A.aperture → ℂ) (lam : ℝ) (vStar : Fin A.aperture → ℂ)
    (UStar : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  StructCovSDPFeasible A vStar lam UStar ∧
    ∀ v U, StructCovSDPFeasible A v lam U →
      structCovSDPObj A R vPrev lam vStar UStar ≤ structCovSDPObj A R vPrev lam v U

/-- Definitional expansion of `IsGlobalMinStructCovSDP`. -/
theorem isGlobalMinStructCovSDP_def {M : ℕ} (A : UniformGridArray M)
    (R : Matrix (Fin M) (Fin M) ℂ) (vPrev : Fin A.aperture → ℂ) (lam : ℝ)
    (vStar : Fin A.aperture → ℂ) (UStar : Matrix (Fin M) (Fin M) ℂ) :
    IsGlobalMinStructCovSDP A R vPrev lam vStar UStar ↔
      StructCovSDPFeasible A vStar lam UStar ∧
        ∀ v U, StructCovSDPFeasible A v lam U →
          structCovSDPObj A R vPrev lam vStar UStar ≤ structCovSDPObj A R vPrev lam v U := by
  rfl

/-- Every global minimizer `(vStar, UStar)` of the subproblem SDP produces an MM descent step from
any feasible `vPrev`. -/
theorem IsGlobalMinStructCovSDP.isStructCovMMDescentStep {M : ℕ} {A : UniformGridArray M}
    {R : Matrix (Fin M) (Fin M) ℂ} {vPrev vStar : Fin A.aperture → ℂ} {lam : ℝ}
    {UStar : Matrix (Fin M) (Fin M) ℂ} (hvPrev : StructCovFeasible A vPrev lam)
    (hmin : IsGlobalMinStructCovSDP A R vPrev lam vStar UStar) :
    IsStructCovMMDescentStep A R lam vPrev vStar :=
  ⟨UStar, hmin.1, hmin.2 vPrev _ (structCovSDPFeasible_self A hvPrev)⟩

/-- **Monotonic descent of one MM SDP step**: `structCovMLECost A R vNext lam ≤
structCovMLECost A R vPrev lam`. -/
theorem structCovMLECost_mmStep_le {M : ℕ} (A : UniformGridArray M)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) {lam : ℝ}
    {vPrev vNext : Fin A.aperture → ℂ} (hvPrev : StructCovFeasible A vPrev lam)
    (hstep : IsStructCovMMDescentStep A R lam vPrev vNext) :
    structCovMLECost A R vNext lam ≤ structCovMLECost A R vPrev lam := by
  rcases hstep with ⟨U, hSDP, hobj⟩
  have hCprev := ((structCovFeasible_def A vPrev lam).mp hvPrev).2.2
  have hCnext := ((structCovFeasible_def A vNext lam).mp hSDP.1).2.2
  have h1 := structCovMLECost_sub_le_mmTraceObj_sub A R hCprev hCnext
  have h2 := structCovMMTraceObj_le_structCovSDPObj A hR vPrev hSDP
  rw [structCovSDPObj_self_inv] at hobj
  linarith

/-- **Strict descent of one MM SDP step**: whenever `structCovMat A vNext ≠ structCovMat A vPrev`,
`structCovMLECost A R vNext lam < structCovMLECost A R vPrev lam`. -/
theorem structCovMLECost_mmStep_lt {M : ℕ} (A : UniformGridArray M)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) {lam : ℝ}
    {vPrev vNext : Fin A.aperture → ℂ} (hvPrev : StructCovFeasible A vPrev lam)
    (hstep : IsStructCovMMDescentStep A R lam vPrev vNext)
    (hne : structCovMat A vNext ≠ structCovMat A vPrev) :
    structCovMLECost A R vNext lam < structCovMLECost A R vPrev lam := by
  rcases hstep with ⟨U, hSDP, hobj⟩
  have hCprev := ((structCovFeasible_def A vPrev lam).mp hvPrev).2.2
  have hCnext := ((structCovFeasible_def A vNext lam).mp hSDP.1).2.2
  have hCne : structCovMat A vPrev + (lam : ℂ) • 1 ≠ structCovMat A vNext + (lam : ℂ) • 1 :=
    fun heq ↦ hne (add_right_cancel heq).symm
  have hlog := Matrix.re_log_det_lt_add_re_trace_mul_sub hCprev hCnext hCne
  have hdiff : (structCovMat A vNext + (lam : ℂ) • 1) - (structCovMat A vPrev + (lam : ℂ) • 1) =
      structCovMat A vNext - structCovMat A vPrev := by
    abel
  rw [hdiff, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hlog
  have h2 := structCovMMTraceObj_le_structCovSDPObj A hR vPrev hSDP
  rw [structCovMMTraceObj_def] at h2
  rw [structCovSDPObj_self_inv, structCovMMTraceObj_def] at hobj
  simp only [structCovMLECost_def, gaussNegLogLik_def]
  linarith

/-- **Algorithm 1 monotonic convergence along iterates**: any MM sequence
starting from `structCovInitVec A.aperture` maintains feasibility and monotonically decreases
`structCovMLECost` across all iterations (and in particular for any finite horizon `ITER`). -/
theorem antitone_structCovMLECost_of_mmSeq {M : ℕ} (A : UniformGridArray M)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    (vSeq : ℕ → Fin A.aperture → ℂ) (h0 : vSeq 0 = structCovInitVec A.aperture)
    (hsteps : ∀ k, IsStructCovMMDescentStep A R lam (vSeq k) (vSeq (k + 1))) :
    (∀ k, StructCovFeasible A (vSeq k) lam) ∧
      Antitone (fun k ↦ structCovMLECost A R (vSeq k) lam) ∧
      (∀ iter : ℕ, structCovMLECost A R (vSeq iter) lam ≤ structCovMLECost A R (vSeq 0) lam) := by
  have hfeas : ∀ k, StructCovFeasible A (vSeq k) lam := by
    intro k
    induction k with
    | zero =>
      rw [h0]
      exact structCovFeasible_initVec A hlam
    | succ k _ =>
      rcases hsteps k with ⟨_, hSDP, _⟩
      exact hSDP.1
  have hanti : Antitone (fun k ↦ structCovMLECost A R (vSeq k) lam) :=
    antitone_nat_of_succ_le fun k ↦ structCovMLECost_mmStep_le A hR (hfeas k) (hsteps k)
  exact ⟨hfeas, hanti, fun iter ↦ hanti (Nat.zero_le iter)⟩

/-- **Remark 6** (`main.tex` Section III.B): if the aperture-level Toeplitz matrix
`T_full := Matrix.toeplitzFromFirstRow A.aperture v` is positive semidefinite and singular, then it
uniquely decomposes into `D < A.aperture` steering outer products at distinct DoAs
`θ : Fin D → [-π / 2, π / 2)` with positive powers `p`, and compressing `T_full` via the physical
sensor submatrix yields `structCovMat A v` as the corresponding `M × M` steering-sum covariance. -/
theorem remark6_aperture_vandermonde {M : ℕ} (A : UniformGridArray M)
    {v : Fin A.aperture → ℂ}
    (hPSD : (Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef)
    (hNotPD : ¬ (Matrix.toeplitzFromFirstRow A.aperture v).PosDef) :
    ∃ (D : ℕ) (p : Fin D → ℝ)
      (θ : Fin D → Set.Ico (-Real.pi / 2) (Real.pi / 2)),
      D < A.aperture ∧ (∀ k, 0 < p k) ∧ Function.Injective θ ∧
        Matrix.toeplitzFromFirstRow A.aperture v =
          ∑ k : Fin D, (p k : ℂ) • Matrix.vecMulVec
            (steeringVec (ulaPositions A.aperture) (Real.sin (θ k).1))
            (star (steeringVec (ulaPositions A.aperture) (Real.sin (θ k).1))) ∧
        structCovMat A v =
          ∑ k : Fin D, (p k : ℂ) • Matrix.vecMulVec
            (steeringVec (realPositions A) (Real.sin (θ k).1))
            (star (steeringVec (realPositions A) (Real.sin (θ k).1))) ∧
        (∀ (D' : ℕ) (p' : Fin D' → ℝ)
          (θ' : Fin D' → Set.Ico (-Real.pi / 2) (Real.pi / 2)),
          D' < A.aperture → (∀ k, 0 < p' k) → Function.Injective θ' →
          Matrix.toeplitzFromFirstRow A.aperture v =
            ∑ k : Fin D', (p' k : ℂ) • Matrix.vecMulVec
              (steeringVec (ulaPositions A.aperture) (Real.sin (θ' k).1))
              (star (steeringVec (ulaPositions A.aperture) (Real.sin (θ' k).1))) →
          ∃ e : Fin D ≃ Fin D', (∀ k, θ' (e k) = θ k) ∧ (∀ k, p' (e k) = p k)) := by
  classical
  obtain ⟨D, p, z, hD_lt, hp_pos, hz_inj, hz_norm, hT_eq⟩ :=
    Matrix.exists_vandermonde_decomposition_of_not_posDef A.aperture_pos
      (Matrix.isToeplitz_toeplitzFromFirstRow v) hPSD hNotPD
  have hu : ∀ k : Fin D,
      ∃! u : ℝ, u ∈ Set.Ico (-1 : ℝ) 1 ∧
        Complex.exp (-(u : ℂ) * Real.pi * Complex.I) = z k :=
    fun k ↦ Matrix.existsUnique_mem_Ico_exp_neg_pi_mul_I (hz_norm k)
  let u : Fin D → Set.Ico (-1 : ℝ) 1 :=
    fun k ↦ ⟨Classical.choose (hu k).exists, (Classical.choose_spec (hu k).exists).1⟩
  have hu_exp : ∀ k : Fin D, Complex.exp (-((u k).1 : ℂ) * Real.pi * Complex.I) = z k :=
    fun k ↦ (Classical.choose_spec (hu k).exists).2
  let θ : Fin D → Set.Ico (-Real.pi / 2) (Real.pi / 2) := fun k ↦ angleDirEquiv.symm (u k)
  have hsin_eq : ∀ k : Fin D, Real.sin (θ k).1 = (u k).1 := fun k ↦ by
    rw [← coe_angleDirEquiv (θ k)]
    exact congrArg Subtype.val (angleDirEquiv.apply_symm_apply (u k))
  have hθ_exp : ∀ k : Fin D,
      Complex.exp (-(Real.sin (θ k).1 : ℂ) * Real.pi * Complex.I) = z k := fun k ↦ by
    rw [hsin_eq k, hu_exp k]
  have hθ_inj : Function.Injective θ := by
    intro k₁ k₂ h12
    apply hz_inj
    rw [← hθ_exp k₁, ← hθ_exp k₂, h12]
  have hFull_eq : Matrix.toeplitzFromFirstRow A.aperture v =
      ∑ k : Fin D, (p k : ℂ) • Matrix.vecMulVec
        (steeringVec (ulaPositions A.aperture) (Real.sin (θ k).1))
        (star (steeringVec (ulaPositions A.aperture) (Real.sin (θ k).1))) := by
    rw [hT_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [steeringVec_ulaPositions_eq_toeplitzSteeringVec, hθ_exp k]
  have hSub_eq : structCovMat A v =
      ∑ k : Fin D, (p k : ℂ) • Matrix.vecMulVec
        (steeringVec (realPositions A) (Real.sin (θ k).1))
        (star (steeringVec (realPositions A) (Real.sin (θ k).1))) := by
    rw [structCovMat_eq_submatrix_toeplitzFromFirstRow, hFull_eq]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, steeringVec_apply, ulaPositions_apply, realPositions_apply]
  refine ⟨D, p, θ, hD_lt, hp_pos, hθ_inj, hFull_eq, hSub_eq, ?_⟩
  intro D' p' θ' hD'_lt hp'_pos hθ'_inj hFull'_eq
  let z' : Fin D' → ℂ := fun k ↦ Complex.exp (-(Real.sin (θ' k).1 : ℂ) * Real.pi * Complex.I)
  have hz'_inj : Function.Injective z' := by
    intro k₁ k₂ h12
    have hexp : Complex.exp (-((angleDirEquiv (θ' k₁) : ℝ) : ℂ) * Real.pi * Complex.I) =
        Complex.exp (-((angleDirEquiv (θ' k₂) : ℝ) : ℂ) * Real.pi * Complex.I) := by
      simpa only [coe_angleDirEquiv] using h12
    have hsin12 : (angleDirEquiv (θ' k₁) : ℝ) = (angleDirEquiv (θ' k₂) : ℝ) :=
      Matrix.injOn_exp_neg_pi_mul_I (angleDirEquiv (θ' k₁)).2 (angleDirEquiv (θ' k₂)).2 hexp
    exact hθ'_inj (angleDirEquiv.injective (Subtype.ext hsin12))
  have hT'_eq : Matrix.toeplitzFromFirstRow A.aperture v =
      ∑ k : Fin D', (p' k : ℂ) • Matrix.vecMulVec
        (Matrix.toeplitzSteeringVec A.aperture (z' k))
        (star (Matrix.toeplitzSteeringVec A.aperture (z' k))) := by
    rw [hFull'_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [steeringVec_ulaPositions_eq_toeplitzSteeringVec]
  obtain ⟨e, he_z, he_p⟩ := Matrix.vandermonde_decomposition_unique hD_lt hD'_lt hp_pos hp'_pos
    hz_inj hz'_inj (hT_eq.symm.trans hT'_eq)
  refine ⟨e, fun k ↦ ?_, he_p⟩
  have hz_eq : Complex.exp (-((angleDirEquiv (θ' (e k)) : ℝ) : ℂ) * Real.pi * Complex.I) =
      Complex.exp (-((angleDirEquiv (θ k) : ℝ) : ℂ) * Real.pi * Complex.I) := by
    have h1 := he_z k
    rw [← hθ_exp k] at h1
    simpa only [z', coe_angleDirEquiv] using h1
  have hsin_eq' : (angleDirEquiv (θ' (e k)) : ℝ) = (angleDirEquiv (θ k) : ℝ) :=
    Matrix.injOn_exp_neg_pi_mul_I (angleDirEquiv (θ' (e k))).2 (angleDirEquiv (θ k)).2 hz_eq
  exact angleDirEquiv.injective (Subtype.ext hsin_eq')

end MajorizationSDP

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

private lemma nonvacuity_C1_inv_eq :
    let v₁ : Fin 4 → ℂ := fun _ ↦ 1
    let U₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      1 - ((1 / 4 : ℝ) : ℂ) • Matrix.of (fun _ _ ↦ (1 : ℂ))
    (structCovMat example1Array v₁ + (1 : ℂ) • 1)⁻¹ = U₁ := by
  intro v₁ U₁
  refine Matrix.inv_eq_right_inv ?_
  have hT1 : structCovMat example1Array v₁ = Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v₁, structCovMat_example1Array]
  rw [hT1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U₁, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- **Non-vacuity witness**: on the 3-sensor missing-sensor array `example1Array` (`{0, 1, 3}`),
with non-diagonal PSD covariance `R = vecMulVec ![2, 2, 2] (star ![2, 2, 2])` and `lam = 1`, the
Algorithm 1 initialization `v₀ = structCovInitVec 4` is feasible, satisfies Remark 3, and admits
an explicit feasible SDP iterate `(v₁, U₁)` that strictly decreases `structCovMLECost`. -/
theorem structuredCovariance_nonvacuity_witness :
    let R : Matrix (Fin 3) (Fin 3) ℂ := Matrix.vecMulVec ![2, 2, 2] (star ![2, 2, 2])
    let v₀ : Fin 4 → ℂ := structCovInitVec 4
    let v₁ : Fin 4 → ℂ := fun _ ↦ 1
    let U₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      1 - ((1 / 4 : ℝ) : ℂ) • Matrix.of (fun _ _ ↦ (1 : ℂ))
    R.PosSemidef ∧ R 0 1 ≠ 0 ∧ StructCovFeasible example1Array v₀ 1 ∧
      Complex.re ((structCovMat example1Array v₀ + (1 : ℂ) • 1)⁻¹ *
        structCovMat example1Array v₁).trace =
          (1 + 1 : ℝ)⁻¹ * Complex.re (structCovMat example1Array v₁).trace ∧
      StructCovSDPFeasible example1Array v₁ 1 U₁ ∧
      IsStructCovMMDescentStep example1Array R 1 v₀ v₁ ∧
      structCovMLECost example1Array R v₁ 1 < structCovMLECost example1Array R v₀ 1 := by
  dsimp only
  let R : Matrix (Fin 3) (Fin 3) ℂ := Matrix.vecMulVec ![2, 2, 2] (star ![2, 2, 2])
  let v₀ : Fin 4 → ℂ := structCovInitVec 4
  let v₁ : Fin 4 → ℂ := fun _ ↦ 1
  let U₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    1 - ((1 / 4 : ℝ) : ℂ) • Matrix.of (fun _ _ ↦ (1 : ℂ))
  have hR_psd : R.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have hR_nd : R 0 1 ≠ 0 := by simp [R]
  have hv0 : StructCovFeasible example1Array v₀ 1 :=
    structCovFeasible_initVec example1Array zero_le_one
  have hT0 : structCovMat example1Array v₀ = 1 := structCovMat_initVec example1Array
  have hrem3 : Complex.re ((structCovMat example1Array v₀ + (1 : ℂ) • 1)⁻¹ *
      structCovMat example1Array v₁).trace =
      (1 + 1 : ℝ)⁻¹ * Complex.re (structCovMat example1Array v₁).trace :=
    re_trace_inv_initVec_mul example1Array zero_le_one v₁
  have hToep1 : (Matrix.toeplitzFromFirstRow 4 v₁).PosSemidef := by
    have heq : Matrix.toeplitzFromFirstRow 4 v₁ =
        Matrix.vecMulVec (fun _ : Fin 4 ↦ (1 : ℂ)) (star (fun _ : Fin 4 ↦ (1 : ℂ))) := by
      ext i j
      by_cases hij : i ≤ j
      · simp [v₁, Matrix.toeplitzFromFirstRow_apply_le _ hij, Matrix.vecMulVec_apply]
      · simp [v₁, Matrix.toeplitzFromFirstRow_apply_lt _ (lt_of_not_ge hij),
          Matrix.vecMulVec_apply]
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hv1 : StructCovFeasible example1Array v₁ 1 :=
    structCovFeasible_of_pos example1Array hToep1 zero_lt_one
  have hU1_eq : U₁ = (structCovMat example1Array v₁ + ((1 : ℝ) : ℂ) • 1)⁻¹ :=
    nonvacuity_C1_inv_eq.symm
  have hSDP1 : StructCovSDPFeasible example1Array v₁ 1 U₁ := by
    rw [hU1_eq]
    exact structCovSDPFeasible_self example1Array hv1
  have hC0 : (structCovMat example1Array v₀ + ((1 : ℝ) : ℂ) • 1)⁻¹ =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hT0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hR_apply : ∀ i j : Fin 3, R i j = (4 : ℂ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [R] <;> norm_num
  have hU1_apply : ∀ i j : Fin 3, U₁ i j = if i = j then (3 / 4 : ℂ) else (-1 / 4 : ℂ) := by
    intro i j
    by_cases hij : i = j <;> simp [U₁, hij] <;> norm_num
  have hobj1 : structCovSDPObj example1Array R v₀ 1 v₁ U₁ = (9 / 2 : ℝ) := by
    have hT1 : structCovMat example1Array v₁ = Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [v₁, structCovMat_example1Array]
    have hdef1 := structCovSDPObj_def example1Array R v₀ 1 v₁ U₁
    rw [hdef1, hC0, hT1]
    have htr1 : Complex.re ((((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) *
        Matrix.of (fun _ _ ↦ (1 : ℂ))).trace) = (3 / 2 : ℝ) := by
      simp [Matrix.trace]
      norm_num
    have htr2 : Complex.re (U₁ * R).trace = (3 : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
        hU1_apply, hR_apply]
      norm_num
    rw [htr1, htr2]
    norm_num
  have hobj0 : structCovSDPObj example1Array R v₀ 1 v₀
      (structCovMat example1Array v₀ + ((1 : ℝ) : ℂ) • 1)⁻¹ = (15 / 2 : ℝ) := by
    have hdef0 := structCovSDPObj_def example1Array R v₀ 1 v₀
      (structCovMat example1Array v₀ + ((1 : ℝ) : ℂ) • 1)⁻¹
    rw [hdef0, hC0, hT0]
    have htr1 : Complex.re ((((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) * 1).trace) =
        (3 / 2 : ℝ) := by
      simp [Matrix.trace]
      norm_num
    have htr2 : Complex.re ((((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) * R).trace) =
        (6 : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hR_apply]
      norm_num
    rw [htr1, htr2]
    norm_num
  have hcmp : structCovSDPObj example1Array R v₀ 1 v₁ U₁ ≤
      structCovSDPObj example1Array R v₀ 1 v₀
        (structCovMat example1Array v₀ + ((1 : ℝ) : ℂ) • 1)⁻¹ := by
    rw [hobj1, hobj0]
    norm_num
  have hstep : IsStructCovMMDescentStep example1Array R 1 v₀ v₁ :=
    ⟨U₁, hSDP1, hcmp⟩
  have hne : structCovMat example1Array v₁ ≠ structCovMat example1Array v₀ := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [hT0, structCovMat_example1Array] at h01
    simp [v₁] at h01
  exact ⟨hR_psd, hR_nd, hv0, hrem3, hSDP1, hstep,
    structCovMLECost_mmStep_lt example1Array hR_psd hv0 hstep hne⟩

end NonVacuity

end Papers.arxiv_2210_03266
