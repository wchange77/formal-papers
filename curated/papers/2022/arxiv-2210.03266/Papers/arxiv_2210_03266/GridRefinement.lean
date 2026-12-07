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
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Gridless SBL with Likelihood-Based Grid Refinement (Section IV)

This module formalizes Section IV (Introduction, Section IV.A, and Section IV.B) of
`arXiv:2210.03266v1` under standard Lean axioms, built on `Papers.arxiv_2210_03266.Defs`,
`PaperLib.Analysis.Matrix.ComplexLogDet`, and
`PaperLib.Analysis.Toeplitz.VandermondeDecomposition`:

- **Section IV introduction (Arbitrary Non-Uniform Linear Arrays)**:
  `realNonnegCoarray`, `card_realNonnegCoarray_le`, constant diagonal structure
  `sblCov_dictionaryMatrix_diag` / `sblCov_dictionaryMatrix_diag_eq`, the concrete 6-sensor array
  `arbitExamplePos = ![0, 1, 2.1, 3.5, 4.7, 10]` with exact 16-element coarray
  `{0, 1, 1.1, 1.2, 1.4, 2.1, 2.5, 2.6, 3.5, 3.7, 4.7, 5.3, 6.5, 7.9, 9, 10}`
  (`16 = M(M + 1)/2 - (M - 1)`), floor aperture `⌊M_apt⌋ = 11`, and non-Toeplitz covariance.
- **Section IV.A (Grid Point Adjustment around Peaks)**:
  `sblLeaveOneOutCov`, `sblLOOScale`, `sblLOOResponse`, `sblLOORatio`, `replaceDictCol`,
  `sblCost_eq_leaveOneOut_add_rankOneGain`, `sblNeighOptGamma`, `sblNeighOptGain`,
  closed-form gain optimization, ratio antitonicity, `mvdrBeamformer` (distortionless constraint,
  strict minimum-variance optimality, and ratio identity), sequential peak-adjustment descent
  (`sblCost_peakAdjust_le`, `sblCost_peakAdjust_lt`), and non-overlap
  `disjoint_peak_intervals_of_lt`.
- **Section IV.B (Multi-Resolution Grid Refinement, Fig. 2 `\label{fig:twostepproc}`)**:
  `uniformDirectionGrid`, `pruneGridIndices`, `localSubgrid`, `(4g + 1)` cardinality and
  spacing theorems, combined refined grid `refinedDirectionGrid` with peak/neighbor containment
  (`mem_refinedDirectionGrid_peak_and_neighbors`) and cardinality bounds
  (`card_refinedDirectionGrid_le_pruned`, `card_refinedDirectionGrid_le`,
  `card_refinedDirectionGrid_le_init`), and multi-round resolution scaling
  `effectiveGridResolution` (`150 * 3^4 = 12150`).
- **Concrete off-grid non-vacuity witness**: `gridRefinement_nonvacuity_witness`.

## Source correspondence

- `main.tex` Section IV (lines 783–794): arbitrary real sensor array example `P`, difference
  coarray `D`, cardinality `16 = M(M + 1)/2 - (M - 1)`, and floor aperture `⌊M_apt⌋`.
- `main.tex` Section IV.A (lines 794–834): leave-one-out SBL splitting,
  neighborhood optimization, closed-form `γ_opt(u)` and `L(γ_opt(u), u)`,
  ratio maximization, MVDR beamformer optimality, and peak-adjustment
  descent.
- `main.tex` Section IV.B (lines 849–856, Fig. 2 `\label{fig:twostepproc}`, and Section VI.F
  lines 949–950): pruning, `(4g + 1)` local subgrid refinement, grid-size containment, and
  resolution scaling.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2210_03266

/-! ### 1. Arbitrary Non-Uniform Linear Arrays & Real Nonnegative Difference Coarray -/

section ArbitraryGeometry

/-- Set of nonnegative pairwise sensor separations `{|p_i - p_j| : i, j : Fin M}` of an
arbitrary real-valued linear array `p : Fin M → ℝ` (`main.tex` Section IV). -/
def realNonnegCoarray {M : ℕ} (p : Fin M → ℝ) : Finset ℝ :=
  (Finset.univ : Finset (Fin M × Fin M)).image fun ij ↦ |p ij.1 - p ij.2|

/-- Definitional expansion of `realNonnegCoarray`. -/
theorem realNonnegCoarray_def {M : ℕ} (p : Fin M → ℝ) :
    realNonnegCoarray p =
      (Finset.univ : Finset (Fin M × Fin M)).image fun ij ↦ |p ij.1 - p ij.2| := by
  rfl

/-- Membership characterization for `realNonnegCoarray`. -/
@[simp, grind =]
theorem mem_realNonnegCoarray_iff {M : ℕ} (p : Fin M → ℝ) (d : ℝ) :
    d ∈ realNonnegCoarray p ↔ ∃ i j : Fin M, |p i - p j| = d := by
  simp [realNonnegCoarray_def]

/-- Lag `0` belongs to `realNonnegCoarray p` whenever the array is nonempty (`0 < M`). -/
theorem zero_mem_realNonnegCoarray {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) :
    (0 : ℝ) ∈ realNonnegCoarray p :=
  (mem_realNonnegCoarray_iff p 0).mpr ⟨⟨0, hM⟩, ⟨0, hM⟩, by simp⟩

/-- **Coarray cardinality bound** (`main.tex` Section IV): any `M`-element linear array (`0 < M`)
realizes at most `M * (M + 1) / 2 - (M - 1)` distinct nonnegative pairwise lags, since all `M`
diagonal pairs collapse to `0` and symmetric pairs `(i, j)` and `(j, i)` share `|p_i - p_j|`. -/
theorem card_realNonnegCoarray_le {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) :
    (realNonnegCoarray p).card ≤ M * (M + 1) / 2 - (M - 1) := by
  let U : Finset (Fin M × Fin M) := Finset.univ.filter fun ij ↦ ij.1 < ij.2
  have hsub : realNonnegCoarray p ⊆ insert 0 (U.image fun ij ↦ |p ij.1 - p ij.2|) := by
    intro d hd
    rcases (mem_realNonnegCoarray_iff p d).mp hd with ⟨i, j, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), by simp [U, hij], rfl⟩)
    · simp
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(j, i), by simp [U, hji], abs_sub_comm (p j) (p i)⟩)
  have hU_card : U.card = M * (M - 1) / 2 := by
    have hsigma : U.card = ∑ i : Fin M, (M - (i.1 + 1)) := by
      have hmap : U.card =
          (Finset.univ.sigma fun i : Fin M ↦ Finset.univ.filter fun j : Fin M ↦ i < j).card := by
        have hU_eq : U = (Finset.univ.sigma fun i : Fin M ↦
            Finset.univ.filter fun j : Fin M ↦ i < j).map
            ⟨fun x ↦ (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩ := by
          ext ⟨i, j⟩
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_sigma]
          constructor
          · intro hij
            exact ⟨⟨i, j⟩, hij, rfl⟩
          · rintro ⟨⟨a, b⟩, hab, h⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact hab
        rw [hU_eq, Finset.card_map]
      rw [hmap, Finset.card_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hset : (Finset.univ.filter fun j : Fin M ↦ i < j) =
          (Finset.Ico (i.1 + 1) M).attach.map
            ⟨fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩, fun a b h ↦ by
              ext; exact congrArg Fin.val h⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        constructor
        · intro hij
          exact ⟨j.1, ⟨Nat.succ_le_of_lt hij, j.isLt⟩, Fin.ext rfl⟩
        · rintro ⟨k, ⟨h1, _⟩, hk⟩
          rw [← hk]
          exact h1
      rw [hset, Finset.card_map, Finset.card_attach, Nat.card_Ico]
    rw [hsigma]
    clear hsigma hsub U p
    induction M with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ m =>
        have hsplit := Fin.sum_univ_castSucc (fun i : Fin (m + 2) ↦ m + 2 - (i.1 + 1))
        simp only [Fin.val_castSucc, Fin.val_last] at hsplit
        have hsum_succ : ∑ i : Fin (m + 1), (m + 2 - (i.1 + 1)) =
            (∑ i : Fin (m + 1), (m + 1 - (i.1 + 1))) + (m + 1) := by
          calc ∑ i : Fin (m + 1), (m + 2 - (i.1 + 1))
              = ∑ i : Fin (m + 1), (m + 1 - (i.1 + 1) + 1) :=
                  Finset.sum_congr rfl fun i _ ↦ by omega
            _ = (∑ i : Fin (m + 1), (m + 1 - (i.1 + 1))) + ∑ _i : Fin (m + 1), 1 :=
                  Finset.sum_add_distrib
            _ = (∑ i : Fin (m + 1), (m + 1 - (i.1 + 1))) + (m + 1) := by simp
        have hih := ih (Nat.succ_pos m)
        rw [Nat.add_sub_cancel] at hih
        have hstep : (m + 2) * (m + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
          rw [show (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring,
            Nat.add_mul_div_left _ _ zero_lt_two]
        change ∑ i : Fin (m + 2), (m + 2 - (i.1 + 1)) = (m + 2) * (m + 2 - 1) / 2
        rw [hsplit, show m + 2 - (m + 1 + 1) = 0 by omega, add_zero, hsum_succ, hih,
          show m + 2 - 1 = m + 1 by omega, hstep]
  have hbound : (realNonnegCoarray p).card ≤ 1 + M * (M - 1) / 2 := by
    calc (realNonnegCoarray p).card
        ≤ (insert 0 (U.image fun ij ↦ |p ij.1 - p ij.2|)).card := Finset.card_le_card hsub
      _ ≤ (U.image fun ij ↦ |p ij.1 - p ij.2|).card + 1 := Finset.card_insert_le _ _
      _ ≤ U.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 1 + M * (M - 1) / 2 := by rw [hU_card, add_comm]
  have hid : 1 + M * (M - 1) / 2 = M * (M + 1) / 2 - (M - 1) := by
    cases M with
    | zero => omega
    | succ n =>
      have hdiv : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
        rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring,
          Nat.add_mul_div_left _ _ zero_lt_two]
      rw [Nat.add_sub_cancel, show n + 1 + 1 = n + 2 from rfl, hdiv, mul_comm (n + 1) n]
      omega
  omega

/-- Concrete Section IV non-uniform sensor positions `P = {0, 1, 2.1, 3.5, 4.7, 10}`
(`main.tex` line 788). -/
def arbitExamplePos : Fin 6 → ℝ :=
  ![0, 1, 21 / 10, 35 / 10, 47 / 10, 10]

/-- Definitional expansion of `arbitExamplePos`. -/
theorem arbitExamplePos_def :
    arbitExamplePos = ![0, 1, 21 / 10, 35 / 10, 47 / 10, 10] := by
  rfl

/-- `arbitExamplePos` is strictly increasing. -/
theorem arbitExamplePos_strictMono : StrictMono arbitExamplePos := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [arbitExamplePos_def] at hij ⊢ <;> norm_num

private def arbitExamplePos10 : Fin 6 → ℤ :=
  ![0, 10, 21, 35, 47, 100]

private def arbitExampleLags10 : Finset ℤ :=
  {0, 10, 11, 12, 14, 21, 25, 26, 35, 37, 47, 53, 65, 79, 90, 100}

private lemma arbitExamplePos_cast (i : Fin 6) :
    arbitExamplePos i = (arbitExamplePos10 i : ℝ) / 10 := by
  fin_cases i <;> norm_num [arbitExamplePos_def, arbitExamplePos10]

/-- **Section IV coarray identity and aperture (`main.tex` line 788)**:
for `arbitExamplePos = {0, 1, 2.1, 3.5, 4.7, 10}`, the nonnegative difference coarray equals
`{0, 1, 1.1, 1.2, 1.4, 2.1, 2.5, 2.6, 3.5, 3.7, 4.7, 5.3, 6.5, 7.9, 9, 10}`, attains exact
cardinality `16 = 6 * (6 + 1) / 2 - (6 - 1)`, and has floor aperture `⌊M_apt⌋ = 11`. -/
theorem arbitExamplePos_coarray_and_aperture :
    realNonnegCoarray arbitExamplePos =
      ({0, 1, 11 / 10, 12 / 10, 14 / 10, 21 / 10, 25 / 10, 26 / 10,
        35 / 10, 37 / 10, 47 / 10, 53 / 10, 65 / 10, 79 / 10, 9, 10} : Finset ℝ) ∧
      (realNonnegCoarray arbitExamplePos).card = 16 ∧
      (realNonnegCoarray arbitExamplePos).card = 6 * (6 + 1) / 2 - (6 - 1) ∧
      Nat.floor ((arbitExamplePos 5 - arbitExamplePos 0) + 1) = 11 := by
  have hZ_eq : (Finset.univ : Finset (Fin 6 × Fin 6)).image
      (fun ij ↦ |arbitExamplePos10 ij.1 - arbitExamplePos10 ij.2|) = arbitExampleLags10 := by
    decide
  have hZ_card : arbitExampleLags10.card = 16 := by decide
  have hinj : Function.Injective (fun z : ℤ ↦ (z : ℝ) / 10) := by
    intro a b h
    exact Int.cast_injective (by linarith : (a : ℝ) = b)
  have hcoarray : realNonnegCoarray arbitExamplePos =
      arbitExampleLags10.image (fun z : ℤ ↦ (z : ℝ) / 10) := by
    rw [realNonnegCoarray_def, ← hZ_eq, Finset.image_image]
    refine Finset.image_congr fun ij _ ↦ ?_
    simp only [Function.comp_apply, arbitExamplePos_cast, ← sub_div, abs_div,
      show |(10 : ℝ)| = 10 by norm_num, ← Int.cast_sub, ← Int.cast_abs]
  have htarget :
      ({0, 1, 11 / 10, 12 / 10, 14 / 10, 21 / 10, 25 / 10, 26 / 10,
        35 / 10, 37 / 10, 47 / 10, 53 / 10, 65 / 10, 79 / 10, 9, 10} : Finset ℝ) =
      arbitExampleLags10.image (fun z : ℤ ↦ (z : ℝ) / 10) := by
    simp only [arbitExampleLags10, Finset.image_insert, Finset.image_singleton]
    norm_num
  have hcard_R : (realNonnegCoarray arbitExamplePos).card = 16 := by
    rw [hcoarray, Finset.card_image_of_injective _ hinj, hZ_card]
  have hfloor : Nat.floor ((arbitExamplePos 5 - arbitExamplePos 0) + 1) = 11 := by
    have hval : (arbitExamplePos 5 - arbitExamplePos 0) + 1 = (11 : ℕ) := by
      norm_num [arbitExamplePos_def]
    rw [hval, Nat.floor_natCast]
  refine ⟨by rw [hcoarray, htarget], hcard_R, by rw [hcard_R], hfloor⟩

private lemma mul_diagonal_eq {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix (Fin M) ι ℂ) (d : ι → ℂ) :
    Φ * Matrix.diagonal d = Matrix.of fun m g ↦ Φ m g * d g := by
  ext m g
  exact Matrix.mul_diagonal d Φ m g

/-- **Non-Toeplitz covariance on `arbitExamplePos` (`main.tex` line 788)**:
for unit-power single source at `u = ![1]`, the covariance `sblCov Φ ![1] 1` on `arbitExamplePos`
fails to be Toeplitz (`entry (0, 1)` differs from `(1, 2)`). -/
theorem arbitExamplePos_sblCov_not_isToeplitz :
    ¬ (sblCov (dictionaryMatrix arbitExamplePos ![1]) ![1] 1).IsToeplitz := by
  intro htoep
  have h01_12 := htoep 0 1 1 2 (by simp)
  have h01 : sblCov (dictionaryMatrix arbitExamplePos ![1]) ![1] 1 0 1 = -1 := by
    rw [sblCov_def, mul_diagonal_eq]
    simp [Matrix.mul_apply, dictionaryMatrix_apply, steeringVec_apply, arbitExamplePos_def,
      Matrix.one_apply_ne (by decide : (0 : Fin 6) ≠ 1)]
  have h12 : sblCov (dictionaryMatrix arbitExamplePos ![1]) ![1] 1 1 2 =
      Complex.exp ((11 / 10 : ℝ) * Real.pi * Complex.I) := by
    rw [sblCov_def, mul_diagonal_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      dictionaryMatrix_apply, steeringVec_apply, arbitExamplePos_def, Fin.sum_univ_one,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 6) ≠ 2), smul_zero, add_zero,
      Matrix.cons_val_zero, Complex.ofReal_one, mul_one]
    rw [show ![(0 : ℝ), 1, 21 / 10, 35 / 10, 47 / 10, 10] 1 = 1 from rfl,
      show ![(0 : ℝ), 1, 21 / 10, 35 / 10, 47 / 10, 10] 2 = 21 / 10 from rfl]
    have hstar2 : star (Complex.exp (-((21 / 10 : ℝ) : ℂ) * Real.pi * Complex.I)) =
        Complex.exp (((21 / 10 : ℝ) : ℂ) * Real.pi * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hstar2, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h01, h12] at h01_12
  have hneg1 : (-1 : ℂ) = Complex.exp (-((-1 : ℝ) : ℂ) * Real.pi * Complex.I) := by
    simp [Complex.exp_pi_mul_I]
  have h11 : Complex.exp ((11 / 10 : ℝ) * Real.pi * Complex.I) =
      Complex.exp (-((9 / 10 : ℝ) : ℂ) * Real.pi * Complex.I) := by
    have h2pi : ((11 / 10 : ℝ) : ℂ) * Real.pi * Complex.I =
        (-(9 / 10 : ℝ) : ℂ) * Real.pi * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [h2pi, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hneg1, h11] at h01_12
  have hinj := Matrix.injOn_exp_neg_pi_mul_I
    (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Set.Ico (-1 : ℝ) 1)
    (⟨by norm_num, by norm_num⟩ : (9 / 10 : ℝ) ∈ Set.Ico (-1 : ℝ) 1) h01_12
  norm_num at hinj

/-- **Constant diagonal entries of SBL covariance on arbitrary arrays (`main.tex` line 788)**:
because every entry of `steeringVec p (u g)` has unit modulus, every diagonal entry `(m, m)`
of `sblCov (dictionaryMatrix p u) γ lam` equals `(∑ g : Fin G, (γ g : ℂ)) + (lam : ℂ)`. -/
theorem sblCov_dictionaryMatrix_diag {M G : ℕ} (p : Fin M → ℝ) (u : Fin G → ℝ)
    (γ : Fin G → ℝ) (lam : ℝ) (m : Fin M) :
    sblCov (dictionaryMatrix p u) γ lam m m = (∑ g : Fin G, (γ g : ℂ)) + (lam : ℂ) := by
  rw [sblCov_def, mul_diagonal_eq]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    dictionaryMatrix_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hnorm : steeringVec p (u g) m * star (steeringVec p (u g) m) = 1 := by
    change steeringVec p (u g) m * starRingEnd ℂ (steeringVec p (u g) m) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_steeringVec_apply]
    norm_num
  calc steeringVec p (u g) m * (γ g : ℂ) * star (steeringVec p (u g) m)
      = (steeringVec p (u g) m * star (steeringVec p (u g) m)) * (γ g : ℂ) := by ring
    _ = (γ g : ℂ) := by rw [hnorm, one_mul]

/-- **Equal diagonal entries of SBL covariance (`main.tex` line 788)**:
for any sensor geometry `p : Fin M → ℝ`, any two diagonal entries `(m₁, m₁)` and `(m₂, m₂)` of
`sblCov (dictionaryMatrix p u) γ lam` are equal. -/
theorem sblCov_dictionaryMatrix_diag_eq {M G : ℕ} (p : Fin M → ℝ) (u : Fin G → ℝ)
    (γ : Fin G → ℝ) (lam : ℝ) (m₁ m₂ : Fin M) :
    sblCov (dictionaryMatrix p u) γ lam m₁ m₁ = sblCov (dictionaryMatrix p u) γ lam m₂ m₂ := by
  rw [sblCov_dictionaryMatrix_diag, sblCov_dictionaryMatrix_diag]

end ArbitraryGeometry

/-! ### 2. Section IV.A — Leave-One-Out Splitting, Closed-Form Optimization & MVDR -/

section LeaveOneOutOptimization

/-- Leave-one-out SBL covariance matrix `C_{-i} = Φ_{-i} Γ_{-i} Φ_{-i}^H + λ I` obtained by
deleting the `i`-th grid atom (`main.tex` line 795). -/
def sblLeaveOneOutCov {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (γ : Fin G → ℝ) (lam : ℝ)
    (i : Fin G) : Matrix (Fin M) (Fin M) ℂ :=
  sblCov Φ (Function.update γ i 0) lam

/-- Definitional expansion of `sblLeaveOneOutCov`. -/
theorem sblLeaveOneOutCov_def {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (γ : Fin G → ℝ)
    (lam : ℝ) (i : Fin G) :
    sblLeaveOneOutCov Φ γ lam i = sblCov Φ (Function.update γ i 0) lam := by
  rfl

/-- `sblLeaveOneOutCov` equals the explicit deleted-column expression `Φ_{-i} Γ_{-i} Φ_{-i}^H + λ I`
over `{g : Fin G // g ≠ i}` (`main.tex` lines 795–799). -/
theorem sblLeaveOneOutCov_eq_submatrix {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (γ : Fin G → ℝ)
    (lam : ℝ) (i : Fin G) :
    sblLeaveOneOutCov Φ γ lam i =
      Φ.submatrix id (Subtype.val : {g : Fin G // g ≠ i} → Fin G) *
          Matrix.diagonal (fun g : {g : Fin G // g ≠ i} ↦ (γ g.1 : ℂ)) *
          (Φ.submatrix id (Subtype.val : {g : Fin G // g ≠ i} → Fin G))ᴴ +
        (lam : ℂ) • 1 := by
  rw [sblLeaveOneOutCov_def, sblCov_def, mul_diagonal_eq, mul_diagonal_eq]
  congr 1
  ext m n
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, id_eq]
  have hleft :
      ∑ g : Fin G, Φ m g * (Function.update γ i 0 g : ℂ) * star (Φ n g) =
        ∑ g ∈ Finset.univ.erase i, Φ m g * (γ g : ℂ) * star (Φ n g) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hg)]
  rw [hleft]
  refine (Finset.sum_bij (fun g _ ↦ g.1) (fun g _ ↦ Finset.mem_erase.mpr ⟨g.2, Finset.mem_univ _⟩)
    (fun g₁ _ g₂ _ h ↦ Subtype.ext h)
    (fun g hg ↦ ⟨⟨g, Finset.ne_of_mem_erase hg⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Decomposition of `sblCov Φ γ lam` into `C_{-i}` plus the `i`-th rank-one atom
`γ_i • φ_i φ_i^H`. -/
theorem sblCov_eq_leaveOneOutCov_add_rankOne {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (γ : Fin G → ℝ) (lam : ℝ) (i : Fin G) :
    sblCov Φ γ lam =
      sblLeaveOneOutCov Φ γ lam i +
        (γ i : ℂ) • Matrix.vecMulVec (fun m ↦ Φ m i) (star fun m ↦ Φ m i) := by
  rw [sblLeaveOneOutCov_def, sblCov_def, sblCov_def, mul_diagonal_eq, mul_diagonal_eq]
  ext m n
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ
      (fun g ↦ Φ m g * (Function.update γ i 0 g : ℂ) * star (Φ n g)) (Finset.mem_univ i),
    Function.update_self, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
  have hsum : ∑ x ∈ Finset.univ.erase i, Φ m x * (γ x : ℂ) * star (Φ n x) =
      ∑ x ∈ Finset.univ.erase i, Φ m x * (Function.update γ i 0 x : ℂ) * star (Φ n x) := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hg)]
  rw [hsum]
  ring

/-- `sblLeaveOneOutCov` is Hermitian. -/
theorem isHermitian_sblLeaveOneOutCov {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (γ : Fin G → ℝ)
    (lam : ℝ) (i : Fin G) : (sblLeaveOneOutCov Φ γ lam i).IsHermitian :=
  isHermitian_sblCov Φ (Function.update γ i 0) lam

/-- When `∀ g ≠ i, 0 ≤ γ g` and `0 ≤ lam`, `sblLeaveOneOutCov` is positive semidefinite. -/
theorem posSemidef_sblLeaveOneOutCov {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) {γ : Fin G → ℝ}
    {i : Fin G} (hγ : ∀ g, g ≠ i → 0 ≤ γ g) {lam : ℝ} (hlam : 0 ≤ lam) :
    (sblLeaveOneOutCov Φ γ lam i).PosSemidef := by
  rw [sblLeaveOneOutCov_def]
  refine posSemidef_sblCov Φ (fun g ↦ ?_) hlam
  by_cases hg : g = i
  · subst hg; simp
  · simpa [Function.update_of_ne hg] using hγ g hg

/-- When `∀ g ≠ i, 0 ≤ γ g` and `0 < lam`, `sblLeaveOneOutCov` is positive definite. -/
theorem posDef_sblLeaveOneOutCov {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) {γ : Fin G → ℝ}
    {i : Fin G} (hγ : ∀ g, g ≠ i → 0 ≤ γ g) {lam : ℝ} (hlam : 0 < lam) :
    (sblLeaveOneOutCov Φ γ lam i).PosDef := by
  rw [sblLeaveOneOutCov_def]
  refine posDef_sblCov Φ (fun g ↦ ?_) hlam
  by_cases hg : g = i
  · subst hg; simp
  · simpa [Function.update_of_ne hg] using hγ g hg

/-- Replacing column `i` of dictionary `Φ` with vector `φ : Fin M → ℂ`. -/
def replaceDictCol {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (i : Fin G) (φ : Fin M → ℂ) :
    Matrix (Fin M) (Fin G) ℂ :=
  Matrix.of fun m g ↦ if g = i then φ m else Φ m g

/-- Definitional expansion of `replaceDictCol`. -/
theorem replaceDictCol_def {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (i : Fin G) (φ : Fin M → ℂ) :
    replaceDictCol Φ i φ = Matrix.of fun m g ↦ if g = i then φ m else Φ m g := by
  rfl

/-- Entrywise evaluation of `replaceDictCol`. -/
@[simp, grind =]
theorem replaceDictCol_apply {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (i : Fin G) (φ : Fin M → ℂ)
    (m : Fin M) (g : Fin G) :
    replaceDictCol Φ i φ m g = if g = i then φ m else Φ m g := by
  rfl

/-- Replacing column `i` of `Φ` and updating `γ i` leaves `sblLeaveOneOutCov` invariant. -/
@[simp]
theorem sblLeaveOneOutCov_replaceDictCol_update {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (γ : Fin G → ℝ) (lam : ℝ) (i : Fin G) (φ : Fin M → ℂ) (γ' : ℝ) :
    sblLeaveOneOutCov (replaceDictCol Φ i φ) (Function.update γ i γ') lam i =
      sblLeaveOneOutCov Φ γ lam i := by
  rw [sblLeaveOneOutCov_def, sblLeaveOneOutCov_def, sblCov_def, sblCov_def,
    mul_diagonal_eq, mul_diagonal_eq]
  congr 1
  ext m n
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    replaceDictCol_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : g = i
  · subst hg; simp
  · simp [hg]

/-- Leave-one-out precision quadratic form `s(φ) = Re(φ^H C_{-i}⁻¹ φ)` (`main.tex` line 805). -/
def sblLOOScale {M : ℕ} (Cminus : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) : ℝ :=
  Complex.re (star φ ⬝ᵥ Cminus⁻¹ *ᵥ φ)

/-- Definitional expansion of `sblLOOScale`. -/
theorem sblLOOScale_def {M : ℕ} (Cminus : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    sblLOOScale Cminus φ = Complex.re (star φ ⬝ᵥ Cminus⁻¹ *ᵥ φ) := by
  rfl

/-- Leave-one-out data-response quadratic form `q(φ) = Re(φ^H C_{-i}⁻¹ R C_{-i}⁻¹ φ)`
(`main.tex` line 805). -/
def sblLOOResponse {M : ℕ} (Cminus R : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) : ℝ :=
  Complex.re (star φ ⬝ᵥ (Cminus⁻¹ * R * Cminus⁻¹) *ᵥ φ)

/-- Definitional expansion of `sblLOOResponse`. -/
theorem sblLOOResponse_def {M : ℕ} (Cminus R : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    sblLOOResponse Cminus R φ = Complex.re (star φ ⬝ᵥ (Cminus⁻¹ * R * Cminus⁻¹) *ᵥ φ) := by
  rfl

/-- Leave-one-out ratio criterion `R(φ) = q(φ) / s(φ)`. -/
def sblLOORatio {M : ℕ} (Cminus R : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) : ℝ :=
  sblLOOResponse Cminus R φ / sblLOOScale Cminus φ

/-- Definitional expansion of `sblLOORatio`. -/
theorem sblLOORatio_def {M : ℕ} (Cminus R : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    sblLOORatio Cminus R φ = sblLOOResponse Cminus R φ / sblLOOScale Cminus φ := by
  rfl

/-- When `Cminus.PosDef` and `φ ≠ 0`, `0 < sblLOOScale Cminus φ`. -/
theorem sblLOOScale_pos {M : ℕ} {Cminus : Matrix (Fin M) (Fin M) ℂ} (hC : Cminus.PosDef)
    {φ : Fin M → ℂ} (hφ : φ ≠ 0) : 0 < sblLOOScale Cminus φ :=
  hC.inv.re_dotProduct_pos hφ

/-- On a nonempty array (`NeZero M`), `0 < sblLOOScale Cminus (steeringVec p u)` whenever
`Cminus.PosDef`. -/
theorem sblLOOScale_steeringVec_pos {M : ℕ} [NeZero M] {Cminus : Matrix (Fin M) (Fin M) ℂ}
    (hC : Cminus.PosDef) (p : Fin M → ℝ) (u : ℝ) :
    0 < sblLOOScale Cminus (steeringVec p u) :=
  sblLOOScale_pos hC (steeringVec_ne_zero p u)

/-- When `Cminus.PosDef` and `R.PosSemidef`, `0 ≤ sblLOOResponse Cminus R φ`. -/
theorem sblLOOResponse_nonneg {M : ℕ} {Cminus R : Matrix (Fin M) (Fin M) ℂ} (hC : Cminus.PosDef)
    (hR : R.PosSemidef) (φ : Fin M → ℂ) : 0 ≤ sblLOOResponse Cminus R φ := by
  rw [sblLOOResponse_def]
  have hpsd : (Cminus⁻¹ * R * Cminus⁻¹).PosSemidef := by
    have h := hR.mul_mul_conjTranspose_same Cminus⁻¹
    rwa [hC.inv.isHermitian.eq] at h
  exact hpsd.re_dotProduct_nonneg φ

/-- **Exact leave-one-out splitting of the SBL cost**:
`sblCost Φ R γ lam = gaussNegLogLik C_{-i} R + sblRankOneGain (γ i) s_i q_i` whenever
`C_{-i} = sblLeaveOneOutCov Φ γ lam i` is positive definite, `R` is Hermitian, and `0 ≤ γ i`. -/
theorem sblCost_eq_leaveOneOut_add_rankOneGain {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.IsHermitian) {γ : Fin G → ℝ} (lam : ℝ) (i : Fin G)
    (hC : (sblLeaveOneOutCov Φ γ lam i).PosDef) (hγi : 0 ≤ γ i) :
    let Cminus := sblLeaveOneOutCov Φ γ lam i
    let φi := fun m ↦ Φ m i
    (sblCov Φ γ lam).PosDef ∧
      sblCost Φ R γ lam =
        gaussNegLogLik Cminus R +
          Matrix.sblRankOneGain (γ i) (sblLOOScale Cminus φi) (sblLOOResponse Cminus R φi) := by
  intro Cminus φi
  have hsplit := Matrix.re_log_det_add_re_trace_inv_mul_rankOne hC hR hγi φi
  have hcov : sblCov Φ γ lam = Cminus + (γ i : ℂ) • Matrix.vecMulVec φi (star φi) :=
    sblCov_eq_leaveOneOutCov_add_rankOne Φ γ lam i
  refine ⟨hcov ▸ hsplit.1, ?_⟩
  rw [sblCost_def, hcov, gaussNegLogLik_def, gaussNegLogLik_def,
    Matrix.sblRankOneGain_def, sblLOOScale_def, sblLOOResponse_def]
  linarith [hsplit.2.2]

/-- Variant of `sblCost_eq_leaveOneOut_add_rankOneGain` comparing directly with
`sblCost Φ R (Function.update γ i 0) lam`. -/
theorem sblCost_eq_update_zero_add_rankOneGain {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.IsHermitian) {γ : Fin G → ℝ} (lam : ℝ) (i : Fin G)
    (hC : (sblLeaveOneOutCov Φ γ lam i).PosDef) (hγi : 0 ≤ γ i) :
    sblCost Φ R γ lam =
      sblCost Φ R (Function.update γ i 0) lam +
        Matrix.sblRankOneGain (γ i) (sblLOOScale (sblLeaveOneOutCov Φ γ lam i) (fun m ↦ Φ m i))
          (sblLOOResponse (sblLeaveOneOutCov Φ γ lam i) R (fun m ↦ Φ m i)) := by
  have h := sblCost_eq_leaveOneOut_add_rankOneGain Φ hR lam i hC hγi
  simpa only [sblCost_def, sblLeaveOneOutCov_def] using h.2

/-- Exact SBL cost after replacing dictionary column `i` by `φ` and updating power `γ i` to `γ'`
(`0 ≤ γ'`). -/
theorem sblCost_replaceDictCol_update {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.IsHermitian) (γ : Fin G → ℝ) (lam : ℝ) (i : Fin G)
    (φ : Fin M → ℂ) {γ' : ℝ} (hγ' : 0 ≤ γ') (hC : (sblLeaveOneOutCov Φ γ lam i).PosDef) :
    let Cminus := sblLeaveOneOutCov Φ γ lam i
    (sblCov (replaceDictCol Φ i φ) (Function.update γ i γ') lam).PosDef ∧
      sblCost (replaceDictCol Φ i φ) R (Function.update γ i γ') lam =
        gaussNegLogLik Cminus R +
          Matrix.sblRankOneGain γ' (sblLOOScale Cminus φ) (sblLOOResponse Cminus R φ) := by
  intro Cminus
  have hC' : (sblLeaveOneOutCov (replaceDictCol Φ i φ) (Function.update γ i γ') lam i).PosDef := by
    simpa [sblLeaveOneOutCov_replaceDictCol_update] using hC
  have hγi' : 0 ≤ Function.update γ i γ' i := by simpa using hγ'
  have hcol : (fun m ↦ replaceDictCol Φ i φ m i) = φ := by
    ext m; simp
  have hsplit := sblCost_eq_leaveOneOut_add_rankOneGain (replaceDictCol Φ i φ) hR lam i hC' hγi'
  simpa [Cminus, sblLeaveOneOutCov_replaceDictCol_update, hcol] using hsplit

/-- Closed-form optimal power `γ_opt(φ) = sblRankOneOptGamma s(φ) q(φ)` (`main.tex` line 806). -/
def sblNeighOptGamma {M : ℕ} (Cminus R : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) : ℝ :=
  Matrix.sblRankOneOptGamma (sblLOOScale Cminus φ) (sblLOOResponse Cminus R φ)

/-- Definitional expansion of `sblNeighOptGamma`. -/
theorem sblNeighOptGamma_def {M : ℕ} (Cminus R : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    sblNeighOptGamma Cminus R φ =
      Matrix.sblRankOneOptGamma (sblLOOScale Cminus φ) (sblLOOResponse Cminus R φ) := by
  rfl

/-- `sblNeighOptGamma` is always nonnegative. -/
@[simp]
theorem sblNeighOptGamma_nonneg {M : ℕ} (Cminus R : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    0 ≤ sblNeighOptGamma Cminus R φ :=
  Matrix.sblRankOneOptGamma_nonneg _ _

/-- Closed-form optimal rank-one gain `L(γ_opt(φ), φ)` (`main.tex` line 811). -/
def sblNeighOptGain {M : ℕ} (Cminus R : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) : ℝ :=
  Matrix.sblRankOneGain (sblNeighOptGamma Cminus R φ)
    (sblLOOScale Cminus φ) (sblLOOResponse Cminus R φ)

/-- Definitional expansion of `sblNeighOptGain`. -/
theorem sblNeighOptGain_def {M : ℕ} (Cminus R : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    sblNeighOptGain Cminus R φ =
      Matrix.sblRankOneGain (sblNeighOptGamma Cminus R φ)
        (sblLOOScale Cminus φ) (sblLOOResponse Cminus R φ) := by
  rfl

/-- **Closed-form value of `L(γ_opt(u), u)` (`main.tex` line 811)**:
equals `log(q / s) - q / s + 1` when `q > s`, and `0` when `q ≤ s`. -/
theorem sblNeighOptGain_eq {M : ℕ} {Cminus : Matrix (Fin M) (Fin M) ℂ}
    (R : Matrix (Fin M) (Fin M) ℂ) (hC : Cminus.PosDef) {φ : Fin M → ℂ} (hφ : φ ≠ 0) :
    sblNeighOptGain Cminus R φ =
      if sblLOOResponse Cminus R φ > sblLOOScale Cminus φ then
        Real.log (sblLOORatio Cminus R φ) - sblLOORatio Cminus R φ + 1
      else 0 := by
  rw [sblNeighOptGain_def, sblNeighOptGamma_def, sblLOORatio_def]
  exact Matrix.sblRankOneGain_opt (sblLOOScale_pos hC hφ)

/-- **Optimality of `sblNeighOptGamma` (`main.tex` eq. `\label{eq:neighopt}`)**:
`sblNeighOptGain Cminus R φ ≤ sblRankOneGain γ (sblLOOScale Cminus φ) (sblLOOResponse Cminus R φ)`
for all `0 ≤ γ`. -/
theorem sblNeighOptGain_le_sblRankOneGain {M : ℕ} {Cminus : Matrix (Fin M) (Fin M) ℂ}
    (R : Matrix (Fin M) (Fin M) ℂ) (hC : Cminus.PosDef) {φ : Fin M → ℂ} (hφ : φ ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    sblNeighOptGain Cminus R φ ≤
      Matrix.sblRankOneGain γ (sblLOOScale Cminus φ) (sblLOOResponse Cminus R φ) := by
  rw [sblNeighOptGain_def, sblNeighOptGamma_def]
  exact Matrix.sblRankOneGain_opt_le (sblLOOScale_pos hC hφ) hγ

/-- `sblNeighOptGain Cminus R φ ≤ 0` whenever `Cminus.PosDef` and `φ ≠ 0` (`main.tex` line 815). -/
theorem sblNeighOptGain_nonpos {M : ℕ} {Cminus : Matrix (Fin M) (Fin M) ℂ}
    (R : Matrix (Fin M) (Fin M) ℂ) (hC : Cminus.PosDef) {φ : Fin M → ℂ} (hφ : φ ≠ 0) :
    sblNeighOptGain Cminus R φ ≤ 0 := by
  rw [sblNeighOptGain_def, sblNeighOptGamma_def]
  exact Matrix.sblRankOneGain_opt_nonpos (sblLOOScale_pos hC hφ)

/-- Zero-gain characterization (`main.tex` line 815): `L(γ_opt, φ) = 0 ↔ q(φ) ≤ s(φ)`. -/
theorem sblNeighOptGain_eq_zero_iff {M : ℕ} {Cminus : Matrix (Fin M) (Fin M) ℂ}
    (R : Matrix (Fin M) (Fin M) ℂ) (hC : Cminus.PosDef) {φ : Fin M → ℂ} (hφ : φ ≠ 0) :
    sblNeighOptGain Cminus R φ = 0 ↔ sblLOOResponse Cminus R φ ≤ sblLOOScale Cminus φ := by
  rw [sblNeighOptGain_def, sblNeighOptGamma_def]
  exact Matrix.sblRankOneGain_opt_eq_zero_iff (sblLOOScale_pos hC hφ)

/-- **Ratio antitonicity (`main.tex` line 822)**: higher ratio `sblLOORatio Cminus R φ` yields
smaller or equal optimal gain `sblNeighOptGain Cminus R φ`. -/
theorem sblNeighOptGain_antitone_ratio {M : ℕ} {Cminus : Matrix (Fin M) (Fin M) ℂ}
    (R : Matrix (Fin M) (Fin M) ℂ) (hC : Cminus.PosDef) {φ₁ φ₂ : Fin M → ℂ}
    (hφ₁ : φ₁ ≠ 0) (hφ₂ : φ₂ ≠ 0)
    (hratio : sblLOORatio Cminus R φ₁ ≤ sblLOORatio Cminus R φ₂) :
    sblNeighOptGain Cminus R φ₂ ≤ sblNeighOptGain Cminus R φ₁ := by
  rw [sblNeighOptGain_def, sblNeighOptGain_def, sblNeighOptGamma_def, sblNeighOptGamma_def]
  rw [sblLOORatio_def, sblLOORatio_def] at hratio
  exact Matrix.sblRankOneGain_opt_antitone_ratio
    (sblLOOScale_pos hC hφ₁) (sblLOOScale_pos hC hφ₂) hratio

/-- **Neighborhood optimization reduction**:
any maximizer of `sblLOORatio Cminus R (steeringVec p u)` over a search set `S` minimizes
`sblNeighOptGain Cminus R (steeringVec p u)` over `S`; moreover, when `S` contains at least one
point with `q(u) > s(u)`, minimizing `sblNeighOptGain` on `S` is equivalent to maximizing
`sblLOORatio` on `{u ∈ S | q(u) > s(u)}`. -/
theorem isMaxOn_sblLOORatio_imp_isMinOn_sblNeighOptGain {M : ℕ} [NeZero M]
    {Cminus : Matrix (Fin M) (Fin M) ℂ} (R : Matrix (Fin M) (Fin M) ℂ) (hC : Cminus.PosDef)
    (p : Fin M → ℝ) (S : Set ℝ) {uStar : ℝ}
    (hmax : IsMaxOn (fun u ↦ sblLOORatio Cminus R (steeringVec p u)) S uStar) :
    IsMinOn (fun u ↦ sblNeighOptGain Cminus R (steeringVec p u)) S uStar := by
  intro u hu
  exact sblNeighOptGain_antitone_ratio R hC (steeringVec_ne_zero p u)
    (steeringVec_ne_zero p uStar) (hmax hu)

/-- Exact equivalence between minimizing `sblNeighOptGain` on `S` and maximizing `sblLOORatio` on
`{u ∈ S | s(u) < q(u)}` whenever improvement is possible on `S`. -/
theorem isMinOn_sblNeighOptGain_iff_isMaxOn_sblLOORatio {M : ℕ} [NeZero M]
    {Cminus : Matrix (Fin M) (Fin M) ℂ} (R : Matrix (Fin M) (Fin M) ℂ) (hC : Cminus.PosDef)
    (p : Fin M → ℝ) (S : Set ℝ) {uStar : ℝ}
    (himprov : ∃ u₁ ∈ S,
      sblLOOScale Cminus (steeringVec p u₁) < sblLOOResponse Cminus R (steeringVec p u₁)) :
    IsMinOn (fun u ↦ sblNeighOptGain Cminus R (steeringVec p u)) S uStar ↔
      sblLOOScale Cminus (steeringVec p uStar) < sblLOOResponse Cminus R (steeringVec p uStar) ∧
        IsMaxOn (fun u ↦ sblLOORatio Cminus R (steeringVec p u))
          {u ∈ S | sblLOOScale Cminus (steeringVec p u) <
            sblLOOResponse Cminus R (steeringVec p u)} uStar := by
  constructor
  · intro hmin
    rcases himprov with ⟨u₁, hu₁S, hlt₁⟩
    have hgain₁_lt : sblNeighOptGain Cminus R (steeringVec p u₁) < 0 := by
      have hle0 := sblNeighOptGain_nonpos R hC (steeringVec_ne_zero p u₁)
      have hne0 : sblNeighOptGain Cminus R (steeringVec p u₁) ≠ 0 := by
        rw [ne_eq, sblNeighOptGain_eq_zero_iff R hC (steeringVec_ne_zero p u₁)]
        exact not_le.mpr hlt₁
      exact lt_of_le_of_ne hle0 hne0
    have hgain_star_lt : sblNeighOptGain Cminus R (steeringVec p uStar) < 0 :=
      lt_of_le_of_lt (hmin hu₁S) hgain₁_lt
    have hlt_star :
        sblLOOScale Cminus (steeringVec p uStar) <
          sblLOOResponse Cminus R (steeringVec p uStar) := by
      by_contra hle
      have h0 : sblNeighOptGain Cminus R (steeringVec p uStar) = 0 :=
        (sblNeighOptGain_eq_zero_iff R hC (steeringVec_ne_zero p uStar)).mpr (not_lt.mp hle)
      linarith
    refine ⟨hlt_star, fun u ⟨huS, hlt_u⟩ ↦ ?_⟩
    have hgle : sblNeighOptGain Cminus R (steeringVec p uStar) ≤
        sblNeighOptGain Cminus R (steeringVec p u) := hmin huS
    change sblLOORatio Cminus R (steeringVec p u) ≤ sblLOORatio Cminus R (steeringVec p uStar)
    rw [sblNeighOptGain_eq R hC (steeringVec_ne_zero p uStar),
      sblNeighOptGain_eq R hC (steeringVec_ne_zero p u),
      ite_eq_left hlt_star, ite_eq_left hlt_u] at hgle
    set r₁ := sblLOORatio Cminus R (steeringVec p u)
    set r₂ := sblLOORatio Cminus R (steeringVec p uStar)
    have hs₁ : 0 < sblLOOScale Cminus (steeringVec p u) :=
      sblLOOScale_steeringVec_pos hC p u
    have hs₂ : 0 < sblLOOScale Cminus (steeringVec p uStar) :=
      sblLOOScale_steeringVec_pos hC p uStar
    have hr₁_gt : 1 < r₁ := (one_lt_div hs₁).mpr hlt_u
    have hr₂_gt : 1 < r₂ := (one_lt_div hs₂).mpr hlt_star
    by_contra hgt
    have hr_lt : r₂ < r₁ := lt_of_not_ge hgt
    have hlog : Real.log (r₁ / r₂) ≤ r₁ / r₂ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (zero_lt_one.trans hr₁_gt) (zero_lt_one.trans hr₂_gt))
    rw [Real.log_div (zero_lt_one.trans hr₁_gt).ne' (zero_lt_one.trans hr₂_gt).ne'] at hlog
    have hstrict : r₁ / r₂ - 1 < r₁ - r₂ := by
      rw [show r₁ / r₂ - 1 = (r₁ - r₂) / r₂ by field_simp [(zero_lt_one.trans hr₂_gt).ne']]
      exact div_lt_self (sub_pos.mpr hr_lt) hr₂_gt
    linarith
  · rintro ⟨hlt_star, hmax⟩ u huS
    change sblNeighOptGain Cminus R (steeringVec p uStar) ≤
      sblNeighOptGain Cminus R (steeringVec p u)
    by_cases hlt_u :
        sblLOOScale Cminus (steeringVec p u) < sblLOOResponse Cminus R (steeringVec p u)
    · exact sblNeighOptGain_antitone_ratio R hC (steeringVec_ne_zero p u)
        (steeringVec_ne_zero p uStar) (hmax ⟨huS, hlt_u⟩)
    · rw [(sblNeighOptGain_eq_zero_iff R hC (steeringVec_ne_zero p u)).mpr (not_lt.mp hlt_u)]
      exact sblNeighOptGain_nonpos R hC (steeringVec_ne_zero p uStar)

/-- **Minimum Variance Distortionless Response (MVDR) beamformer (`main.tex` line 827)**:
`w(φ) = (C⁻¹ φ) / (φ^H C⁻¹ φ)`. -/
def mvdrBeamformer {M : ℕ} (C : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) : Fin M → ℂ :=
  ((1 / (sblLOOScale C φ : ℂ)) : ℂ) • (C⁻¹ *ᵥ φ)

/-- Definitional expansion of `mvdrBeamformer`. -/
theorem mvdrBeamformer_def {M : ℕ} (C : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    mvdrBeamformer C φ = ((1 / (sblLOOScale C φ : ℂ)) : ℂ) • (C⁻¹ *ᵥ φ) := by
  rfl

private lemma star_dotProduct_inv_mulVec_eq_ofReal {M : ℕ} {C : Matrix (Fin M) (Fin M) ℂ}
    (hC : C.PosDef) (φ : Fin M → ℂ) :
    star φ ⬝ᵥ C⁻¹ *ᵥ φ = (sblLOOScale C φ : ℂ) :=
  Complex.ext rfl (hC.inv.isHermitian.im_star_dotProduct_mulVec_mul_self φ)

/-- **Distortionless constraint**: `w(φ)^H φ = 1` whenever `C.PosDef` and `φ ≠ 0`. -/
theorem mvdrBeamformer_distortionless {M : ℕ} {C : Matrix (Fin M) (Fin M) ℂ} (hC : C.PosDef)
    {φ : Fin M → ℂ} (hφ : φ ≠ 0) :
    star (mvdrBeamformer C φ) ⬝ᵥ φ = 1 := by
  have hs_pos : 0 < sblLOOScale C φ := sblLOOScale_pos hC hφ
  have hs_ne : (sblLOOScale C φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hstar_s : star ((1 / (sblLOOScale C φ : ℂ)) : ℂ) = 1 / (sblLOOScale C φ : ℂ) := by
    simp
  rw [mvdrBeamformer_def, star_smul, smul_dotProduct, hstar_s, smul_eq_mul, Matrix.star_mulVec,
    hC.inv.isHermitian.eq, ← Matrix.dotProduct_mulVec, star_dotProduct_inv_mulVec_eq_ofReal hC φ,
    one_div, inv_mul_cancel₀ hs_ne]

/-- **MVDR beamformer interference-plus-noise output power (`main.tex` line 826)**:
`Re(w(φ)^H C w(φ)) = 1 / s(φ)`. -/
theorem mvdrBeamformer_interference_power {M : ℕ} {C : Matrix (Fin M) (Fin M) ℂ} (hC : C.PosDef)
    {φ : Fin M → ℂ} (hφ : φ ≠ 0) :
    Complex.re (star (mvdrBeamformer C φ) ⬝ᵥ C *ᵥ mvdrBeamformer C φ) =
      1 / sblLOOScale C φ := by
  have hCCinv : C *ᵥ (C⁻¹ *ᵥ φ) = φ := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit),
      Matrix.one_mulVec]
  have hCw : C *ᵥ mvdrBeamformer C φ = (1 / (sblLOOScale C φ : ℂ)) • φ := by
    rw [mvdrBeamformer_def, Matrix.mulVec_smul, hCCinv]
  have hquad : star (mvdrBeamformer C φ) ⬝ᵥ C *ᵥ mvdrBeamformer C φ =
      1 / (sblLOOScale C φ : ℂ) := by
    rw [hCw, dotProduct_smul, smul_eq_mul, mvdrBeamformer_distortionless hC hφ, mul_one]
  rw [hquad]
  norm_cast

/-- **MVDR beamformer total measured output power (`main.tex` line 826)**:
`Re(w(φ)^H R w(φ)) = q(φ) / s(φ) ^ 2` whenever `C.PosDef` and `R.IsHermitian`. -/
theorem mvdrBeamformer_signal_power {M : ℕ} {C R : Matrix (Fin M) (Fin M) ℂ} (hC : C.PosDef)
    (hR : R.IsHermitian) (φ : Fin M → ℂ) :
    Complex.re (star (mvdrBeamformer C φ) ⬝ᵥ R *ᵥ mvdrBeamformer C φ) =
      sblLOOResponse C R φ / sblLOOScale C φ ^ 2 := by
  have hq : star φ ⬝ᵥ (C⁻¹ * R * C⁻¹) *ᵥ φ = (sblLOOResponse C R φ : ℂ) := by
    have hHerm : (C⁻¹ * R * C⁻¹).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hC.inv.isHermitian.eq, hR.eq, Matrix.mul_assoc]
    exact Complex.ext rfl (hHerm.im_star_dotProduct_mulVec_mul_self φ)
  have hstar_c : star ((1 / (sblLOOScale C φ : ℂ)) : ℂ) = 1 / (sblLOOScale C φ : ℂ) := by
    simp
  have hquad : star (mvdrBeamformer C φ) ⬝ᵥ R *ᵥ mvdrBeamformer C φ =
      ((sblLOOResponse C R φ / sblLOOScale C φ ^ 2 : ℝ) : ℂ) := by
    rw [mvdrBeamformer_def, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, hstar_c, Matrix.star_mulVec, hC.inv.isHermitian.eq,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hq]
    push_cast
    ring
  rw [hquad, Complex.ofReal_re]

/-- **MVDR minimum-variance optimality and uniqueness (`main.tex` line 827)**:
among all distortionless beamformers `w` satisfying `star w ⬝ᵥ φ = 1`, `mvdrBeamformer C φ`
uniquely minimizes the interference-plus-noise output variance `Re(w^H C w)`. -/
theorem mvdrBeamformer_isLeast_variance {M : ℕ} {C : Matrix (Fin M) (Fin M) ℂ} (hC : C.PosDef)
    {φ : Fin M → ℂ} (hφ : φ ≠ 0) :
    IsLeast {v : ℝ | ∃ w : Fin M → ℂ, star w ⬝ᵥ φ = 1 ∧ v = Complex.re (star w ⬝ᵥ C *ᵥ w)}
        (Complex.re (star (mvdrBeamformer C φ) ⬝ᵥ C *ᵥ mvdrBeamformer C φ)) ∧
      ∀ w : Fin M → ℂ, star w ⬝ᵥ φ = 1 →
        Complex.re (star w ⬝ᵥ C *ᵥ w) =
          Complex.re (star (mvdrBeamformer C φ) ⬝ᵥ C *ᵥ mvdrBeamformer C φ) →
        w = mvdrBeamformer C φ := by
  let w₀ := mvdrBeamformer C φ
  have hw₀_dist : star w₀ ⬝ᵥ φ = 1 := mvdrBeamformer_distortionless hC hφ
  have hCCinv : C *ᵥ (C⁻¹ *ᵥ φ) = φ := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit),
      Matrix.one_mulVec]
  have hCw₀ : C *ᵥ w₀ = (1 / (sblLOOScale C φ : ℂ)) • φ := by
    rw [show w₀ = mvdrBeamformer C φ from rfl, mvdrBeamformer_def, Matrix.mulVec_smul, hCCinv]
  have hquad_expand : ∀ w : Fin M → ℂ, star w ⬝ᵥ φ = 1 →
      star (w - w₀) ⬝ᵥ C *ᵥ (w - w₀) =
        star w ⬝ᵥ C *ᵥ w - star w₀ ⬝ᵥ C *ᵥ w₀ := by
    intro w hw
    have hwCw₀ : star w ⬝ᵥ C *ᵥ w₀ = 1 / (sblLOOScale C φ : ℂ) := by
      rw [hCw₀, dotProduct_smul, smul_eq_mul, hw, mul_one]
    have hw₀Cw : star w₀ ⬝ᵥ C *ᵥ w = 1 / (sblLOOScale C φ : ℂ) := by
      calc star w₀ ⬝ᵥ C *ᵥ w
          = (star w₀ ᵥ* C) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
        _ = star (C *ᵥ w₀) ⬝ᵥ w := by rw [Matrix.star_mulVec, hC.isHermitian.eq]
        _ = star (star w ⬝ᵥ (C *ᵥ w₀)) := by simp [dotProduct, mul_comm]
        _ = star (1 / (sblLOOScale C φ : ℂ)) := by rw [hwCw₀]
        _ = 1 / (sblLOOScale C φ : ℂ) := by simp
    have hw₀Cw₀ : star w₀ ⬝ᵥ C *ᵥ w₀ = 1 / (sblLOOScale C φ : ℂ) := by
      rw [hCw₀, dotProduct_smul, smul_eq_mul, hw₀_dist, mul_one]
    rw [star_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub,
      hwCw₀, hw₀Cw, hw₀Cw₀]
    ring
  refine ⟨⟨⟨w₀, hw₀_dist, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hnn : 0 ≤ Complex.re (star (w - w₀) ⬝ᵥ C *ᵥ (w - w₀)) :=
      hC.posSemidef.re_dotProduct_nonneg (w - w₀)
    rw [hquad_expand w hw, Complex.sub_re] at hnn
    dsimp only [w₀] at hnn
    linarith
  · intro w hw heq
    have hzero : Complex.re (star (w - w₀) ⬝ᵥ C *ᵥ (w - w₀)) = 0 := by
      rw [hquad_expand w hw, Complex.sub_re, heq, sub_self]
    by_contra hne
    have hpos := hC.re_dotProduct_pos (sub_ne_zero.mpr hne)
    exact (lt_of_lt_of_eq hpos hzero).false

/-- **Exact MVDR ratio identity (`main.tex` lines 825–827)**:
`sblLOORatio C R φ` equals the ratio of MVDR measured output power `Re(w(φ)^H R w(φ))` to MVDR
expected interference-plus-noise power `Re(w(φ)^H C w(φ))`. -/
theorem sblLOORatio_eq_mvdr_ratio {M : ℕ} {C R : Matrix (Fin M) (Fin M) ℂ} (hC : C.PosDef)
    (hR : R.IsHermitian) {φ : Fin M → ℂ} (hφ : φ ≠ 0) :
    sblLOORatio C R φ =
      Complex.re (star (mvdrBeamformer C φ) ⬝ᵥ R *ᵥ mvdrBeamformer C φ) /
        Complex.re (star (mvdrBeamformer C φ) ⬝ᵥ C *ᵥ mvdrBeamformer C φ) := by
  have hs_ne : sblLOOScale C φ ≠ 0 := (sblLOOScale_pos hC hφ).ne'
  rw [mvdrBeamformer_signal_power hC hR, mvdrBeamformer_interference_power hC hφ,
    sblLOORatio_def]
  field_simp

/-- **Sequential peak-adjustment descent (`main.tex` lines 831–833)**:
replacing `(Φ · i, γ i)` at `Φ · i = steeringVec p uCurr` with `(steeringVec p uStar, γOpt uStar)`
where `uStar` minimizes `sblNeighOptGain` (or maximizes `sblLOORatio`) over a search set `S`
containing `uCurr` monotonically decreases (never increases) `sblCost`, and strictly decreases it
whenever `sblNeighOptGain` strictly improves upon `sblRankOneGain (γ i) s(uCurr) q(uCurr)`. -/
theorem sblCost_peakAdjust_le {M G : ℕ} [NeZero M] (Φ : Matrix (Fin M) (Fin G) ℂ)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.IsHermitian) {γ : Fin G → ℝ} (lam : ℝ) (i : Fin G)
    (hC : (sblLeaveOneOutCov Φ γ lam i).PosDef) (hγi : 0 ≤ γ i)
    (p : Fin M → ℝ) {uCurr uStar : ℝ} (hcol : (fun m ↦ Φ m i) = steeringVec p uCurr)
    (S : Set ℝ) (huCurr : uCurr ∈ S)
    (hmin : IsMinOn (fun u ↦ sblNeighOptGain (sblLeaveOneOutCov Φ γ lam i) R (steeringVec p u))
      S uStar) :
    let Cminus := sblLeaveOneOutCov Φ γ lam i
    let φStar := steeringVec p uStar
    let γStar := sblNeighOptGamma Cminus R φStar
    sblCost (replaceDictCol Φ i φStar) R (Function.update γ i γStar) lam ≤ sblCost Φ R γ lam := by
  intro Cminus φStar γStar
  have h1 := (sblCost_eq_leaveOneOut_add_rankOneGain Φ hR lam i hC hγi).2
  have h2 := (sblCost_replaceDictCol_update Φ hR γ lam i φStar
    (sblNeighOptGamma_nonneg Cminus R φStar) hC).2
  have hopt_curr :
      sblNeighOptGain Cminus R (steeringVec p uCurr) ≤
        Matrix.sblRankOneGain (γ i) (sblLOOScale Cminus (fun m ↦ Φ m i))
          (sblLOOResponse Cminus R (fun m ↦ Φ m i)) := by
    rw [hcol]
    exact sblNeighOptGain_le_sblRankOneGain R hC (steeringVec_ne_zero p uCurr) hγi
  have hopt_star :
      Matrix.sblRankOneGain γStar (sblLOOScale Cminus φStar) (sblLOOResponse Cminus R φStar) ≤
        sblNeighOptGain Cminus R (steeringVec p uCurr) :=
    hmin huCurr
  linarith

/-- Strict descent criterion for sequential peak adjustment (`main.tex` lines 831–833). -/
theorem sblCost_peakAdjust_lt {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.IsHermitian) {γ : Fin G → ℝ} (lam : ℝ) (i : Fin G)
    (hC : (sblLeaveOneOutCov Φ γ lam i).PosDef) (hγi : 0 ≤ γ i)
    (p : Fin M → ℝ) (uStar : ℝ)
    (hlt : sblNeighOptGain (sblLeaveOneOutCov Φ γ lam i) R (steeringVec p uStar) <
      Matrix.sblRankOneGain (γ i) (sblLOOScale (sblLeaveOneOutCov Φ γ lam i) (fun m ↦ Φ m i))
        (sblLOOResponse (sblLeaveOneOutCov Φ γ lam i) R (fun m ↦ Φ m i))) :
    let Cminus := sblLeaveOneOutCov Φ γ lam i
    let φStar := steeringVec p uStar
    let γStar := sblNeighOptGamma Cminus R φStar
    sblCost (replaceDictCol Φ i φStar) R (Function.update γ i γStar) lam < sblCost Φ R γ lam := by
  intro Cminus φStar γStar
  have h1 := (sblCost_eq_leaveOneOut_add_rankOneGain Φ hR lam i hC hγi).2
  have h2 := (sblCost_replaceDictCol_update Φ hR γ lam i φStar
    (sblNeighOptGamma_nonneg Cminus R φStar) hC).2
  have hgain :
      Matrix.sblRankOneGain γStar (sblLOOScale Cminus φStar) (sblLOOResponse Cminus R φStar) =
        sblNeighOptGain Cminus R φStar := rfl
  linarith

/-- **Non-overlap of peak search neighborhoods (`main.tex` line 804 & footnote 5)**:
if grid points are separated by at least `2 / G` and `δ < 1 / G`, then closed intervals
`[u k - δ, u k + δ]` and `[u l - δ, u l + δ]` are disjoint for distinct `k ≠ l`. -/
theorem disjoint_peak_intervals_of_lt {G : ℕ} {K : ℕ} (u : Fin K → ℝ) {δ : ℝ}
    (hδ : δ < 1 / (G : ℝ)) (hsep : ∀ k l : Fin K, k ≠ l → (2 : ℝ) / (G : ℝ) ≤ |u k - u l|)
    {k l : Fin K} (hkl : k ≠ l) :
    Disjoint (Set.Icc (u k - δ) (u k + δ)) (Set.Icc (u l - δ) (u l + δ)) := by
  rw [Set.disjoint_left]
  intro x hxk hxl
  have hdist : |u k - u l| ≤ 2 * δ := by
    rw [abs_le]
    constructor <;> linarith [hxk.1, hxk.2, hxl.1, hxl.2]
  have hge := hsep k l hkl
  have h2 : 2 * δ < 2 / (G : ℝ) := by
    have : 2 * (1 / (G : ℝ)) = 2 / (G : ℝ) := by ring
    linarith
  linarith

end LeaveOneOutOptimization

/-! ### 3. Section IV.B — Multi-Resolution Grid Refinement & Complexity Containment -/

section MultiResolutionRefinement

/-- Initial uniform direction grid of size `G` on `[-1, 1)` with spacing `2 / G`
(`main.tex` lines 804, 850). -/
def uniformDirectionGrid (G : ℕ) : Fin G → ℝ :=
  fun k ↦ -1 + 2 * (k : ℝ) / (G : ℝ)

/-- Definitional expansion of `uniformDirectionGrid`. -/
theorem uniformDirectionGrid_def (G : ℕ) :
    uniformDirectionGrid G = fun k : Fin G ↦ -1 + 2 * (k : ℝ) / (G : ℝ) := by
  rfl

/-- Entrywise evaluation of `uniformDirectionGrid`. -/
@[simp, grind =]
theorem uniformDirectionGrid_apply (G : ℕ) (k : Fin G) :
    uniformDirectionGrid G k = -1 + 2 * (k : ℝ) / (G : ℝ) := by
  rfl

/-- Every point of `uniformDirectionGrid G` lies in `[-1, 1)` when `0 < G`. -/
theorem uniformDirectionGrid_mem_Ico {G : ℕ} (hG : 0 < G) (k : Fin G) :
    uniformDirectionGrid G k ∈ Set.Ico (-1 : ℝ) 1 := by
  have hGr : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have hk_lt : (k : ℝ) < G := Nat.cast_lt.mpr k.isLt
  rw [uniformDirectionGrid_apply]
  refine ⟨?_, ?_⟩
  · have : 0 ≤ 2 * (k : ℝ) / (G : ℝ) := by positivity
    linarith
  · have : 2 * (k : ℝ) / (G : ℝ) < 2 := by
      rw [div_lt_iff₀ hGr]
      linarith
    linarith

/-- Consecutive uniform grid points are separated by `2 / G`, and distinct points by at least
`2 / G` (`main.tex` line 804). -/
theorem uniformDirectionGrid_sep {G : ℕ} (hG : 0 < G) {k l : Fin G} (hkl : k ≠ l) :
    (2 : ℝ) / (G : ℝ) ≤ |uniformDirectionGrid G k - uniformDirectionGrid G l| := by
  have hGr : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  rw [uniformDirectionGrid_apply, uniformDirectionGrid_apply]
  have hdiff : (-1 + 2 * (k : ℝ) / G) - (-1 + 2 * (l : ℝ) / G) =
      2 / (G : ℝ) * ((k : ℝ) - (l : ℝ)) := by ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos zero_lt_two hGr)]
  have h1 : (1 : ℝ) ≤ |(k : ℝ) - (l : ℝ)| := by
    have hne : k.1 ≠ l.1 := Fin.val_ne_of_ne hkl
    rcases lt_or_gt_of_ne hne with h | h
    · have : (k.1 : ℝ) + 1 ≤ (l.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (l.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  calc 2 / (G : ℝ) = (2 / (G : ℝ)) * 1 := (mul_one _).symm
    _ ≤ (2 / (G : ℝ)) * |(k : ℝ) - (l : ℝ)| :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg zero_lt_two.le hGr.le)

/-- Step 1 of multi-resolution grid refinement (`main.tex` line 851): prune grid points with
`γ_est i < γ_thresh`, retaining `{i | γ_thresh ≤ γ_est i}`. -/
def pruneGridIndices {G : ℕ} (γEst : Fin G → ℝ) (γThresh : ℝ) : Finset (Fin G) :=
  Finset.univ.filter fun i ↦ γThresh ≤ γEst i

/-- Definitional expansion of `pruneGridIndices`. -/
theorem pruneGridIndices_def {G : ℕ} (γEst : Fin G → ℝ) (γThresh : ℝ) :
    pruneGridIndices γEst γThresh = Finset.univ.filter fun i ↦ γThresh ≤ γEst i := by
  rfl

/-- Membership characterization for `pruneGridIndices`: an index survives iff `¬ γEst i < γThresh`.
-/
@[simp, grind =]
theorem mem_pruneGridIndices_iff {G : ℕ} (γEst : Fin G → ℝ) (γThresh : ℝ) (i : Fin G) :
    i ∈ pruneGridIndices γEst γThresh ↔ ¬ γEst i < γThresh := by
  simp [pruneGridIndices_def, not_lt]

/-- Surviving pruned indices never exceed the current grid size `G`. -/
theorem card_pruneGridIndices_le {G : ℕ} (γEst : Fin G → ℝ) (γThresh : ℝ) :
    (pruneGridIndices γEst γThresh).card ≤ G := by
  simpa [pruneGridIndices_def] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin G)) (fun i ↦ γThresh ≤ γEst i))

/-- Step 2 of multi-resolution grid refinement (`main.tex` line 854): `(4g + 1)` local subgrid
points in `[uCenter - 4 / GPrev, uCenter + 4 / GPrev]` with finer spacing `(1 / g) * (2 / GPrev)`.
-/
def localSubgrid (uCenter : ℝ) (GPrev g : ℕ) : Fin (4 * g + 1) → ℝ :=
  fun m ↦ uCenter + (((m : ℤ) - (2 * g : ℤ) : ℤ) : ℝ) * (2 / ((g : ℝ) * (GPrev : ℝ)))

/-- Definitional expansion of `localSubgrid`. -/
theorem localSubgrid_def (uCenter : ℝ) (GPrev g : ℕ) :
    localSubgrid uCenter GPrev g =
      fun m : Fin (4 * g + 1) ↦
        uCenter + (((m : ℤ) - (2 * g : ℤ) : ℤ) : ℝ) * (2 / ((g : ℝ) * (GPrev : ℝ))) := by
  rfl

/-- Entrywise evaluation of `localSubgrid`. -/
@[simp, grind =]
theorem localSubgrid_apply (uCenter : ℝ) (GPrev g : ℕ) (m : Fin (4 * g + 1)) :
    localSubgrid uCenter GPrev g m =
      uCenter + (((m : ℤ) - (2 * g : ℤ) : ℤ) : ℝ) * (2 / ((g : ℝ) * (GPrev : ℝ))) := by
  rfl

/-- Endpoints and previous neighboring grid points `uCenter ± {0, 2, 4} / GPrev` included in
`localSubgrid` (`main.tex` line 854). -/
theorem localSubgrid_endpoints_and_prev {uCenter : ℝ} {GPrev g : ℕ} (hG : 0 < GPrev) (hg : 0 < g) :
    localSubgrid uCenter GPrev g ⟨0, Nat.succ_pos _⟩ = uCenter - 4 / (GPrev : ℝ) ∧
      localSubgrid uCenter GPrev g ⟨g, by omega⟩ = uCenter - 2 / (GPrev : ℝ) ∧
      localSubgrid uCenter GPrev g ⟨2 * g, by omega⟩ = uCenter ∧
      localSubgrid uCenter GPrev g ⟨3 * g, by omega⟩ = uCenter + 2 / (GPrev : ℝ) ∧
      localSubgrid uCenter GPrev g ⟨4 * g, by omega⟩ = uCenter + 4 / (GPrev : ℝ) := by
  have hGr : (GPrev : ℝ) ≠ 0 := (Nat.cast_pos.mpr hG).ne'
  have hgr : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [localSubgrid_apply] <;> push_cast <;> field_simp <;> ring

/-- Step size between consecutive points of `localSubgrid` is `(1 / g) * (2 / GPrev)`
(`main.tex` line 854). -/
theorem localSubgrid_step (uCenter : ℝ) (GPrev g : ℕ) {m : ℕ} (hm : m + 1 < 4 * g + 1) :
    localSubgrid uCenter GPrev g ⟨m + 1, hm⟩ -
        localSubgrid uCenter GPrev g ⟨m, Nat.lt_of_succ_lt hm⟩ =
      (1 / (g : ℝ)) * (2 / (GPrev : ℝ)) := by
  simp only [localSubgrid_apply]
  push_cast
  ring

/-- `localSubgrid` is strictly increasing and lies inside
`[uCenter - 4 / GPrev, uCenter + 4 / GPrev]` whenever `0 < GPrev` and `0 < g`. -/
theorem strictMono_localSubgrid_and_mem_Icc (uCenter : ℝ) {GPrev g : ℕ} (hG : 0 < GPrev)
    (hg : 0 < g) :
    StrictMono (localSubgrid uCenter GPrev g) ∧
      ∀ m : Fin (4 * g + 1),
        localSubgrid uCenter GPrev g m ∈
          Set.Icc (uCenter - 4 / (GPrev : ℝ)) (uCenter + 4 / (GPrev : ℝ)) := by
  have hstep_pos : 0 < 2 / ((g : ℝ) * (GPrev : ℝ)) := by positivity
  have hs : StrictMono (localSubgrid uCenter GPrev g) := by
    intro m₁ m₂ hm
    rw [localSubgrid_apply, localSubgrid_apply]
    have hlt : (((m₁ : ℤ) - (2 * g : ℤ) : ℤ) : ℝ) < (((m₂ : ℤ) - (2 * g : ℤ) : ℤ) : ℝ) := by
      have : (m₁ : ℤ) < m₂ := Int.ofNat_lt.mpr hm
      exact_mod_cast Int.sub_lt_sub_right this (2 * g : ℤ)
    linarith [mul_lt_mul_of_pos_right hlt hstep_pos]
  refine ⟨hs, fun m ↦ ?_⟩
  have h0 := (localSubgrid_endpoints_and_prev (uCenter := uCenter) hG hg).1
  have h4 := (localSubgrid_endpoints_and_prev (uCenter := uCenter) hG hg).2.2.2.2
  have hm0 : (⟨0, Nat.succ_pos _⟩ : Fin (4 * g + 1)) ≤ m := Fin.zero_le m
  have hm4 : m ≤ ⟨4 * g, by omega⟩ := Nat.le_of_lt_succ m.isLt
  exact ⟨h0 ▸ hs.monotone hm0, h4 ▸ hs.monotone hm4⟩

/-- The image of `localSubgrid uCenter GPrev g` has exact cardinality `4 * g + 1` when
`0 < GPrev` and `0 < g` (`main.tex` line 854). -/
theorem card_image_localSubgrid (uCenter : ℝ) {GPrev g : ℕ} (hG : 0 < GPrev) (hg : 0 < g) :
    (Finset.univ.image (localSubgrid uCenter GPrev g)).card = 4 * g + 1 := by
  have hinj := (strictMono_localSubgrid_and_mem_Icc uCenter hG hg).1.injective
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Combined direction grid produced by one multi-resolution refinement step (`main.tex`
lines 850–856 and Fig. 2 `\label{fig:twostepproc}`): the union of pruned surviving grid points
`{uGrid i | γThresh ≤ γEst i}` and the `K` local `(4g + 1)`-point subgrids centered at the
selected peak indices `jPeak : Fin K → Fin GCurr`. -/
def refinedDirectionGrid {GCurr K : ℕ} (uGrid : Fin GCurr → ℝ) (γEst : Fin GCurr → ℝ)
    (γThresh : ℝ) (jPeak : Fin K → Fin GCurr) (g : ℕ) : Finset ℝ :=
  (pruneGridIndices γEst γThresh).image uGrid ∪
    Finset.univ.biUnion fun k : Fin K ↦ Finset.univ.image (localSubgrid (uGrid (jPeak k)) GCurr g)

/-- Definitional expansion of `refinedDirectionGrid`. -/
theorem refinedDirectionGrid_def {GCurr K : ℕ} (uGrid : Fin GCurr → ℝ) (γEst : Fin GCurr → ℝ)
    (γThresh : ℝ) (jPeak : Fin K → Fin GCurr) (g : ℕ) :
    refinedDirectionGrid uGrid γEst γThresh jPeak g =
      (pruneGridIndices γEst γThresh).image uGrid ∪
        Finset.univ.biUnion fun k : Fin K ↦
          Finset.univ.image (localSubgrid (uGrid (jPeak k)) GCurr g) := by
  rfl

/-- **Refined-grid cardinality bound in terms of pruned survivors (`main.tex` line 854)**:
the combined grid `refinedDirectionGrid uGrid γEst γThresh jPeak g` contains at most
`(pruneGridIndices γEst γThresh).card + K * (4 * g + 1)` distinct directions. -/
theorem card_refinedDirectionGrid_le_pruned {GCurr K : ℕ} (uGrid : Fin GCurr → ℝ)
    (γEst : Fin GCurr → ℝ) (γThresh : ℝ) (jPeak : Fin K → Fin GCurr) (g : ℕ) :
    (refinedDirectionGrid uGrid γEst γThresh jPeak g).card ≤
      (pruneGridIndices γEst γThresh).card + K * (4 * g + 1) := by
  rw [refinedDirectionGrid_def]
  calc ((pruneGridIndices γEst γThresh).image uGrid ∪
          Finset.univ.biUnion fun k : Fin K ↦
            Finset.univ.image (localSubgrid (uGrid (jPeak k)) GCurr g)).card
      ≤ ((pruneGridIndices γEst γThresh).image uGrid).card +
          (Finset.univ.biUnion fun k : Fin K ↦
            Finset.univ.image (localSubgrid (uGrid (jPeak k)) GCurr g)).card :=
        Finset.card_union_le _ _
    _ ≤ (pruneGridIndices γEst γThresh).card +
          ∑ k : Fin K, (Finset.univ.image (localSubgrid (uGrid (jPeak k)) GCurr g)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le
    _ ≤ (pruneGridIndices γEst γThresh).card + ∑ _k : Fin K, (4 * g + 1) := by
        refine Nat.add_le_add_left (Finset.sum_le_sum fun _ _ ↦ ?_) _
        exact Finset.card_image_le.trans (by simp)
    _ = (pruneGridIndices γEst γThresh).card + K * (4 * g + 1) := by
        simp

/-- **Grid-size upper bound per refinement round (`main.tex` line 854 & Section VI.F Fig. 4(b))**:
since at most `GCurr` grid points survive pruning, the refined direction grid has cardinality at
most `GCurr + K * (4 * g + 1)`. -/
theorem card_refinedDirectionGrid_le {GCurr K : ℕ} (uGrid : Fin GCurr → ℝ)
    (γEst : Fin GCurr → ℝ) (γThresh : ℝ) (jPeak : Fin K → Fin GCurr) (g : ℕ) :
    (refinedDirectionGrid uGrid γEst γThresh jPeak g).card ≤ GCurr + K * (4 * g + 1) :=
  (card_refinedDirectionGrid_le_pruned uGrid γEst γThresh jPeak g).trans
    (Nat.add_le_add_right (card_pruneGridIndices_le γEst γThresh) _)

/-- **Complexity-containment bound (`main.tex` line 854)**:
choosing `g` and pruning threshold so that
`(pruneGridIndices γEst γThresh).card + K * (4 * g + 1) ≤ GInit` keeps the refined grid size
bounded by `GInit`. -/
theorem card_refinedDirectionGrid_le_init {GCurr GInit K : ℕ} (uGrid : Fin GCurr → ℝ)
    (γEst : Fin GCurr → ℝ) (γThresh : ℝ) (jPeak : Fin K → Fin GCurr) (g : ℕ)
    (hbudget : (pruneGridIndices γEst γThresh).card + K * (4 * g + 1) ≤ GInit) :
    (refinedDirectionGrid uGrid γEst γThresh jPeak g).card ≤ GInit :=
  (card_refinedDirectionGrid_le_pruned uGrid γEst γThresh jPeak g).trans hbudget

/-- **Peak and neighboring grid point containment (`main.tex` line 854 & Fig. 2)**:
when `0 < GCurr` and `0 < g`, each selected peak `uGrid (jPeak k)` and its neighboring points
`uGrid (jPeak k) ± {2, 4} / GCurr` belong to `refinedDirectionGrid`. -/
theorem mem_refinedDirectionGrid_peak_and_neighbors {GCurr K : ℕ} (hG : 0 < GCurr) {g : ℕ}
    (hg : 0 < g) (uGrid : Fin GCurr → ℝ) (γEst : Fin GCurr → ℝ) (γThresh : ℝ)
    (jPeak : Fin K → Fin GCurr) (k : Fin K) :
    uGrid (jPeak k) - 4 / (GCurr : ℝ) ∈ refinedDirectionGrid uGrid γEst γThresh jPeak g ∧
      uGrid (jPeak k) - 2 / (GCurr : ℝ) ∈ refinedDirectionGrid uGrid γEst γThresh jPeak g ∧
      uGrid (jPeak k) ∈ refinedDirectionGrid uGrid γEst γThresh jPeak g ∧
      uGrid (jPeak k) + 2 / (GCurr : ℝ) ∈ refinedDirectionGrid uGrid γEst γThresh jPeak g ∧
      uGrid (jPeak k) + 4 / (GCurr : ℝ) ∈ refinedDirectionGrid uGrid γEst γThresh jPeak g := by
  have hsub : ∀ m : Fin (4 * g + 1),
      localSubgrid (uGrid (jPeak k)) GCurr g m ∈
        refinedDirectionGrid uGrid γEst γThresh jPeak g := by
    intro m
    rw [refinedDirectionGrid_def]
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    localSubgrid_endpoints_and_prev (uCenter := uGrid (jPeak k)) hG hg
  exact ⟨h0 ▸ hsub ⟨0, Nat.succ_pos _⟩, h1 ▸ hsub ⟨g, by omega⟩,
    h2 ▸ hsub ⟨2 * g, by omega⟩, h3 ▸ hsub ⟨3 * g, by omega⟩, h4 ▸ hsub ⟨4 * g, by omega⟩⟩

/-- Effective local grid resolution `G₀ * g ^ r` after `r` multi-resolution refinement rounds
(`main.tex` lines 854–855 & Section VI.F line 950). -/
def effectiveGridResolution (G0 g r : ℕ) : ℕ :=
  G0 * g ^ r

/-- Definitional expansion of `effectiveGridResolution`. -/
theorem effectiveGridResolution_def (G0 g r : ℕ) :
    effectiveGridResolution G0 g r = G0 * g ^ r := by
  rfl

/-- Inductive step for `effectiveGridResolution`: each refinement round scales resolution by `g`. -/
theorem effectiveGridResolution_succ (G0 g r : ℕ) :
    effectiveGridResolution G0 g (r + 1) = effectiveGridResolution G0 g r * g := by
  rw [effectiveGridResolution_def, effectiveGridResolution_def, pow_succ, mul_assoc]

/-- Concrete Section VI.F parameter check (`main.tex` line 950): for `G₀ = 150`, `g = 3`, after
5 iterations (`r = 4` refinement rounds), the local resolution corresponds to `150 * 3^4 = 12150`.
-/
theorem effectiveGridResolution_sec6_example :
    effectiveGridResolution 150 3 4 = 12150 := by
  norm_num [effectiveGridResolution_def]

end MultiResolutionRefinement

/-! ### 4. Concrete Off-Grid Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Concrete off-grid non-uniform array non-vacuity witness** (`M = 2`, `G = 2`, `L = 2`):
for non-integer sensor positions `p = ![0, 3 / 2]`, coarse grid `uGrid = ![-2 / 3, 0]`,
sample covariance `R = sampleCov ![![2, -2 * I], ![1, I]]` (`R.PosDef`, `R 0 1 ≠ 0`),
initial weights `γ = ![0, 1]`, noise `lam = 1`, and true off-grid direction `uStar = 1 / 3`:
1. `uStar` is strictly off the coarse grid (`uStar ≠ uGrid 0` and `uStar ≠ uGrid 1`), and the
   SBL covariance has equal diagonal entries `(0, 0)` and `(1, 1)`.
2. `C₋₀ = sblLeaveOneOutCov Φ γ 1 0 = !![2, 1; 1, 2]` is positive definite with
   `s(uStar) = 4 / 3` and `q(uStar) = 34 / 9 > 4 / 3`, so `γ_opt(uStar) = 11 / 8 > 0`,
   `R(uStar) = 17 / 6 > 5 / 2 = R(uGrid 0)`, and
   `L(γ_opt(uStar), uStar) < L(γ_opt(uGrid 0), uGrid 0) < 0`.
3. `mvdrBeamformer C₋₀ φStar` is distortionless (`= 1`), attains the exact MVDR variance
   `1 / s(uStar) = 3 / 4`, strictly below the naive distortionless weight `![1, 0]` (`2`), and
   satisfies the MVDR ratio identity `17 / 6`.
4. Replacing column `0` with `steeringVec p uStar` and weight `γ 0` with `11 / 8` strictly
   decreases `sblCost`.
5. Pruning `γEst = ![11 / 8, 10⁻¹ / 100]` at `10⁻¹ / 10` leaves `{0}`, refines with `g = 3`
   to a `13 = 4 * 3 + 1` local subgrid with step `1 / 3`, and bounds the combined
   `refinedDirectionGrid` cardinality by `14`. -/
theorem gridRefinement_nonvacuity_witness :
    let p : Fin 2 → ℝ := ![0, 3 / 2]
    let uGrid : Fin 2 → ℝ := ![-2 / 3, 0]
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := dictionaryMatrix p uGrid
    let Y : Fin 2 → Fin 2 → ℂ := ![![(2 : ℂ), -2 * Complex.I], ![(1 : ℂ), Complex.I]]
    let R : Matrix (Fin 2) (Fin 2) ℂ := sampleCov Y
    let γ : Fin 2 → ℝ := ![0, 1]
    let lam : ℝ := 1
    let Cminus := sblLeaveOneOutCov Φ γ lam 0
    let uStar : ℝ := 1 / 3
    let φStar := steeringVec p uStar
    let wStar := mvdrBeamformer Cminus φStar
    R.PosDef ∧ R 0 1 ≠ 0 ∧ uStar ≠ uGrid 0 ∧ uStar ≠ uGrid 1 ∧
      sblCov (dictionaryMatrix p uGrid) γ lam 0 0 =
        sblCov (dictionaryMatrix p uGrid) γ lam 1 1 ∧
      Cminus.PosDef ∧
      sblLOOScale Cminus φStar = 4 / 3 ∧
      sblLOOResponse Cminus R φStar = 34 / 9 ∧
      sblLOORatio Cminus R (steeringVec p (uGrid 0)) < sblLOORatio Cminus R φStar ∧
      sblNeighOptGamma Cminus R φStar = 11 / 8 ∧
      sblNeighOptGain Cminus R φStar < sblNeighOptGain Cminus R (steeringVec p (uGrid 0)) ∧
      sblNeighOptGain Cminus R φStar < 0 ∧
      star wStar ⬝ᵥ φStar = 1 ∧
      Complex.re (star wStar ⬝ᵥ Cminus *ᵥ wStar) = 3 / 4 ∧
      Complex.re (star wStar ⬝ᵥ Cminus *ᵥ wStar) <
        Complex.re (star (![(1 : ℂ), 0]) ⬝ᵥ Cminus *ᵥ ![(1 : ℂ), 0]) ∧
      sblLOORatio Cminus R φStar =
        Complex.re (star wStar ⬝ᵥ R *ᵥ wStar) / Complex.re (star wStar ⬝ᵥ Cminus *ᵥ wStar) ∧
      sblCost (replaceDictCol Φ 0 φStar) R
          (Function.update γ 0 (sblNeighOptGamma Cminus R φStar)) lam <
        sblCost Φ R γ lam ∧
      pruneGridIndices ![11 / 8, (1 / 10000 : ℝ)] (1 / 1000) = {0} ∧
      (Finset.univ.image (localSubgrid (uGrid 0) 2 3)).card = 13 ∧
      (refinedDirectionGrid uGrid ![11 / 8, (1 / 10000 : ℝ)] (1 / 1000)
        (fun _ : Fin 1 ↦ 0) 3).card ≤ 14 := by
  intro p uGrid Φ Y R γ lam Cminus uStar φStar wStar
  have hcol0 : (fun m ↦ Φ m 0) = ![(1 : ℂ), -1] := by
    ext m
    fin_cases m
    · simp [Φ, p, uGrid, dictionaryMatrix_apply]
    · dsimp only [Φ]
      rw [dictionaryMatrix_apply, steeringVec_apply]
      change Complex.exp (-(p 1 : ℂ) * Real.pi * Complex.I * (uGrid 0 : ℂ)) = -1
      have hp1 : (p 1 : ℂ) = 3 / 2 := by norm_num [p]
      have hu0 : (uGrid 0 : ℂ) = -2 / 3 := by norm_num [uGrid]
      rw [hp1, hu0, show -(3 / 2 : ℂ) * Real.pi * Complex.I * (-2 / 3) =
          Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have hcol1 : (fun m ↦ Φ m 1) = ![(1 : ℂ), 1] := by
    ext m
    fin_cases m <;> simp [Φ, p, uGrid, dictionaryMatrix_apply, steeringVec_apply]
  have hφ0 : steeringVec p (uGrid 0) = ![(1 : ℂ), -1] := by
    ext m
    simpa [Φ, dictionaryMatrix_apply] using congrFun hcol0 m
  have hφStar : φStar = ![(1 : ℂ), -Complex.I] := by
    ext m
    fin_cases m
    · simp [φStar, p, steeringVec_apply]
    · dsimp only [φStar]
      rw [steeringVec_apply]
      change Complex.exp (-(p 1 : ℂ) * Real.pi * Complex.I * (uStar : ℂ)) = -Complex.I
      have hp1 : (p 1 : ℂ) = 3 / 2 := by norm_num [p]
      have huS : (uStar : ℂ) = 1 / 3 := by norm_num [uStar]
      rw [hp1, huS, show -(3 / 2 : ℂ) * Real.pi * Complex.I * (1 / 3) =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp
  have hR_eq : R = ((3 / 2 : ℝ) : ℂ) • Matrix.vecMulVec φStar (star φStar) + 1 := by
    rw [show R = sampleCov Y from rfl, sampleCov_def, hφStar]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Fin.sum_univ_two, Y]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf; norm_num [Complex.I_sq]
  have hR_pd : R.PosDef := by
    rw [hR_eq, add_comm]
    exact (Matrix.PosDef.one (n := Fin 2) (R := ℂ)).add_smul_vecMulVec_star (by norm_num) φStar
  have hR_mat :
      R = Matrix.of ![![(5 / 2 : ℂ), (3 / 2 : ℂ) * Complex.I],
        ![-(3 / 2 : ℂ) * Complex.I, (5 / 2 : ℂ)]] := by
    rw [hR_eq, hφStar]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hR_01 : R 0 1 ≠ 0 := by
    rw [hR_mat]
    simp
  have hu_off0 : uStar ≠ uGrid 0 := by norm_num [uStar, uGrid]
  have hu_off1 : uStar ≠ uGrid 1 := by norm_num [uStar, uGrid]
  have hdiag :
      sblCov (dictionaryMatrix p uGrid) γ lam 0 0 =
        sblCov (dictionaryMatrix p uGrid) γ lam 1 1 :=
    sblCov_dictionaryMatrix_diag_eq p uGrid γ lam 0 1
  have hC_pos : Cminus.PosDef :=
    posDef_sblLeaveOneOutCov Φ (fun g _ ↦ by fin_cases g <;> norm_num [γ]) (by norm_num [lam])
  have hC_eq : Cminus = Matrix.of ![![(2 : ℂ), 1], ![1, 2]] := by
    rw [show Cminus = sblLeaveOneOutCov Φ γ lam 0 from rfl, sblLeaveOneOutCov_def, sblCov_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, γ, lam,
        show Φ 0 1 = 1 from congrFun hcol1 0, show Φ 1 1 = 1 from congrFun hcol1 1] <;> norm_num
  have hCinv : Cminus⁻¹ = ((1 / 3 : ℝ) : ℂ) • Matrix.of ![![(2 : ℂ), -1], ![-1, 2]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hC_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hs_star : sblLOOScale Cminus φStar = 4 / 3 := by
    rw [sblLOOScale_def, hCinv, hφStar]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hq_star : sblLOOResponse Cminus R φStar = 34 / 9 := by
    rw [sblLOOResponse_def, hCinv, hR_mat, hφStar]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    ring_nf
  have hs_0 : sblLOOScale Cminus (steeringVec p (uGrid 0)) = 2 := by
    rw [sblLOOScale_def, hCinv, hφ0]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hq_0 : sblLOOResponse Cminus R (steeringVec p (uGrid 0)) = 5 := by
    rw [sblLOOResponse_def, hCinv, hR_mat, hφ0]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    ring_nf
  have hratio_lt : sblLOORatio Cminus R (steeringVec p (uGrid 0)) < sblLOORatio Cminus R φStar := by
    rw [sblLOORatio_def, sblLOORatio_def, hs_0, hq_0, hs_star, hq_star]
    norm_num
  have hgamma_star : sblNeighOptGamma Cminus R φStar = 11 / 8 := by
    rw [sblNeighOptGamma_def, Matrix.sblRankOneOptGamma_def, hs_star, hq_star]
    split_ifs <;> norm_num at *
  have hgain_star_lt_0 :
      sblNeighOptGain Cminus R φStar < sblNeighOptGain Cminus R (steeringVec p (uGrid 0)) := by
    rw [sblNeighOptGain_eq R hC_pos (steeringVec_ne_zero p uStar),
      sblNeighOptGain_eq R hC_pos (steeringVec_ne_zero p (uGrid 0)),
      ite_eq_left (by rw [hs_star, hq_star]; norm_num),
      ite_eq_left (by rw [hs_0, hq_0]; norm_num)]
    have hlog : Real.log ((17 / 6 : ℝ) / (5 / 2 : ℝ)) ≤ (17 / 6 : ℝ) / (5 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at hlog
    rw [show sblLOORatio Cminus R φStar = 17 / 6 by
          rw [sblLOORatio_def, hq_star, hs_star]; norm_num,
      show sblLOORatio Cminus R (steeringVec p (uGrid 0)) = 5 / 2 by
        rw [sblLOORatio_def, hq_0, hs_0]]
    linarith
  have hgain_neg : sblNeighOptGain Cminus R φStar < 0 := by
    have hle := sblNeighOptGain_nonpos R hC_pos (steeringVec_ne_zero p uStar)
    have hne : sblNeighOptGain Cminus R φStar ≠ 0 := by
      rw [ne_eq, sblNeighOptGain_eq_zero_iff R hC_pos (steeringVec_ne_zero p uStar)]
      change ¬ sblLOOResponse Cminus R φStar ≤ sblLOOScale Cminus φStar
      rw [hs_star, hq_star]
      norm_num
    exact lt_of_le_of_ne hle hne
  have hw_dist : star wStar ⬝ᵥ φStar = 1 :=
    mvdrBeamformer_distortionless hC_pos (steeringVec_ne_zero p uStar)
  have hw_pow : Complex.re (star wStar ⬝ᵥ Cminus *ᵥ wStar) = 3 / 4 := by
    rw [show wStar = mvdrBeamformer Cminus φStar from rfl,
      mvdrBeamformer_interference_power hC_pos (steeringVec_ne_zero p uStar), hs_star]
    norm_num
  have hw_subopt : Complex.re (star wStar ⬝ᵥ Cminus *ᵥ wStar) <
      Complex.re (star (![(1 : ℂ), 0]) ⬝ᵥ Cminus *ᵥ ![(1 : ℂ), 0]) := by
    have hnaive : Complex.re (star (![(1 : ℂ), 0]) ⬝ᵥ Cminus *ᵥ ![(1 : ℂ), 0]) = 2 := by
      rw [hC_eq]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  have hw_ratio : sblLOORatio Cminus R φStar =
      Complex.re (star wStar ⬝ᵥ R *ᵥ wStar) / Complex.re (star wStar ⬝ᵥ Cminus *ᵥ wStar) :=
    sblLOORatio_eq_mvdr_ratio hC_pos hR_pd.isHermitian (steeringVec_ne_zero p uStar)
  have hcost_lt :
      sblCost (replaceDictCol Φ 0 φStar) R
          (Function.update γ 0 (sblNeighOptGamma Cminus R φStar)) lam <
        sblCost Φ R γ lam := by
    refine sblCost_peakAdjust_lt Φ hR_pd.isHermitian lam 0 hC_pos (by norm_num [γ]) p uStar ?_
    have hcurr0 : Matrix.sblRankOneGain (γ 0) (sblLOOScale Cminus (fun m ↦ Φ m 0))
        (sblLOOResponse Cminus R (fun m ↦ Φ m 0)) = 0 := by
      simp [γ]
    rw [hcurr0]
    exact hgain_neg
  have hprune : pruneGridIndices ![11 / 8, (1 / 10000 : ℝ)] (1 / 1000) = {0} := by
    ext i
    fin_cases i <;> simp [pruneGridIndices_def] <;> norm_num
  have hcard13 : (Finset.univ.image (localSubgrid (uGrid 0) 2 3)).card = 13 := by
    simpa using card_image_localSubgrid (uGrid 0) (by norm_num : 0 < 2) (by norm_num : 0 < 3)
  have hrefined_card :
      (refinedDirectionGrid uGrid ![11 / 8, (1 / 10000 : ℝ)] (1 / 1000)
        (fun _ : Fin 1 ↦ 0) 3).card ≤ 14 :=
    card_refinedDirectionGrid_le_init uGrid ![11 / 8, (1 / 10000 : ℝ)] (1 / 1000)
      (fun _ : Fin 1 ↦ 0) 3 (by rw [hprune]; norm_num)
  exact ⟨hR_pd, hR_01, hu_off0, hu_off1, hdiag, hC_pos, hs_star, hq_star, hratio_lt, hgamma_star,
    hgain_star_lt_0, hgain_neg, hw_dist, hw_pow, hw_subopt, hw_ratio, hcost_lt, hprune, hcard13,
    hrefined_card⟩

end NonVacuityWitness

end Papers.arxiv_2210_03266
