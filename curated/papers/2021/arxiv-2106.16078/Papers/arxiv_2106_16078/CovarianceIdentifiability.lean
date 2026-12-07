module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2106_16078.MomentDynamics

/-!
# Noise-Covariance Identifiability and Equivalence Classes

This module formalizes the identifiability analysis of multiplicative-noise covariance matrices
from Section 3.1 of Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler
Summers, *Identification of Linear Systems with Multiplicative Noise from Multiple Trajectory
Data*, arXiv:2106.16078v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_16078.lowerTriRank`,
  `Papers.arxiv_2106_16078.card_lowerTriIdx_lt_eq_rank`,
  `Papers.arxiv_2106_16078.lowerTriRank_one_based`:
  column-major rank position formula for `LowerTriIdx n`, matching `(i - 1)(n - i / 2) + j` in
  1-based indexing from Proposition 1.
- `Papers.arxiv_2106_16078.tildeSigmaA'_diag_diag`,
  `Papers.arxiv_2106_16078.tildeSigmaA'_diag_offDiag`,
  `Papers.arxiv_2106_16078.tildeSigmaA'_offDiag_diag`,
  `Papers.arxiv_2106_16078.tildeSigmaA'_offDiag_offDiag`,
  `Papers.arxiv_2106_16078.tildeSigmaB'_diag_diag`,
  `Papers.arxiv_2106_16078.tildeSigmaB'_diag_offDiag`,
  `Papers.arxiv_2106_16078.tildeSigmaB'_offDiag_diag`,
  `Papers.arxiv_2106_16078.tildeSigmaB'_offDiag_offDiag`,
  `Papers.arxiv_2106_16078.T1_mul_blockReshapeG_mul_Q1`,
  `Papers.arxiv_2106_16078.momentDynamics_invariant_of_same_tildeSigma`:
  Proposition 1 entrywise identifiability formulas and Remark 1 observational equivalence of
  second-moment trajectories.
- `Papers.arxiv_2106_16078.skewPairVec`, `Papers.arxiv_2106_16078.E_alpha`,
  `Papers.arxiv_2106_16078.E_beta`, `Papers.arxiv_2106_16078.SigmaA_of_alpha`,
  `Papers.arxiv_2106_16078.SigmaB_of_beta`, `Papers.arxiv_2106_16078.equivClassA`,
  `Papers.arxiv_2106_16078.equivClassB`, `Papers.arxiv_2106_16078.equivClassSigma`,
  `Papers.arxiv_2106_16078.alphaStar`, `Papers.arxiv_2106_16078.betaStar`,
  `Papers.arxiv_2106_16078.mem_equivClassA_self`,
  `Papers.arxiv_2106_16078.mem_equivClassB_self`,
  `Papers.arxiv_2106_16078.mem_equivClassSigma_self`:
  covariance equivalence classes `S*(tildeSigmaA')`, `S*(tildeSigmaB')`, and `S*_Sigma`.

## Source correspondence

- Section 3.1 (`lines 260–331`): Proposition 1 (`thm:identifiability`) and Remark 1
  (`rmk:equiv_class_covar`): `lowerTriRank`, `card_lowerTriIdx_lt_eq_rank`,
  `lowerTriRank_one_based`, `tildeSigmaA'_*`, `tildeSigmaB'_*`, `T1_mul_blockReshapeG_mul_Q1`,
  `momentDynamics_invariant_of_same_tildeSigma`.
- Section 3.1 (`lines 333–347`): covariance equivalence classes (`eq_equivalent_class`):
  `skewPairVec`, `E_alpha`, `E_beta`, `SigmaA_of_alpha`, `SigmaB_of_beta`, `equivClassA`,
  `equivClassB`, `equivClassSigma`, `alphaStar`, `betaStar`, `mem_equivClass*_self`.
-/

@[expose] public section

namespace Papers.arxiv_2106_16078

open Matrix
open scoped Kronecker

/-! ### Proposition 1 (`thm:identifiability`) and Remark 1 (`rmk:equiv_class_covar`) -/

/-- 0-based column-major rank of an upper-triangular index `p = (i, j)` (`i ≤ j`) in
`LowerTriIdx n`, equal to `i * (2 * n - i - 1) / 2 + j`, corresponding to the 1-based row/column
position `(i - 1) * (n - i / 2) + j` in Proposition 1 (`thm:identifiability`, lines 299–315). -/
def lowerTriRank {n : ℕ} (p : LowerTriIdx n) : ℕ :=
  p.1.1.val * (2 * n - p.1.1.val - 1) / 2 + p.1.2.val

/-- **Proposition 1 (`thm:identifiability`), column-major rank counting formula**:
for any `p = (i, j) : LowerTriIdx n` (`0 ≤ i ≤ j < n`), the number of elements of `LowerTriIdx n`
strictly preceding `p` in column-major order `a * n + b < i * n + j` is exactly
`lowerTriRank p = i * (2 * n - i - 1) / 2 + j`, obtained by subtracting the `i * (i + 1) / 2`
removed lower-triangular entries from the `i * n + j` preceding full-vectorization entries. -/
theorem card_lowerTriIdx_lt_eq_rank {n : ℕ} (p : LowerTriIdx n) :
    (Finset.univ.filter (fun q : LowerTriIdx n ↦
      q.1.1.val * n + q.1.2.val < p.1.1.val * n + p.1.2.val)).card =
      lowerTriRank p := by
  rcases p with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
  change i ≤ j at hij
  have hn : 0 < n := by omega
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1.val * n + q.2.val < i * n + j)
  let Sle : Finset (Fin n × Fin n) := S.filter (fun q ↦ q.1 ≤ q.2)
  let Sgt : Finset (Fin n × Fin n) := S.filter (fun q ↦ ¬ q.1 ≤ q.2)
  have hpart : Sle.card + Sgt.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun q ↦ q.1 ≤ q.2)
  have hS : S.card = i * n + j := by
    rw [← Finset.card_range (i * n + j)]
    refine Finset.card_bij (fun q _ ↦ q.1.val * n + q.2.val) ?_ ?_ ?_
    · intro q hq
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
    · intro q₁ _ q₂ _ h
      have hdiv := congrArg (· / n) h
      have ha : q₁.1.val = q₂.1.val := by
        simpa [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt q₁.2.isLt,
          Nat.div_eq_of_lt q₂.2.isLt] using hdiv
      have hb : q₁.2.val = q₂.2.val := by rw [ha] at h; omega
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    · intro k hk
      have hk_lt : k < i * n + j := Finset.mem_range.mp hk
      have hk_nn : k < n * n := by nlinarith
      have hdiv_lt : k / n < n := Nat.div_lt_of_lt_mul hk_nn
      have hmod_lt : k % n < n := Nat.mod_lt k hn
      refine ⟨(⟨k / n, hdiv_lt⟩, ⟨k % n, hmod_lt⟩), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [Nat.div_add_mod'] using hk_lt
      · exact Nat.div_add_mod' k n
  have hSle :
      (Finset.univ.filter (fun q : LowerTriIdx n ↦
        q.1.1.val * n + q.1.2.val < i * n + j)).card = Sle.card := by
    refine Finset.card_bij (fun (q : LowerTriIdx n) _ ↦ q.1) ?_ ?_ ?_
    · intro q hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, q.2⟩
    · intro q₁ _ q₂ _ h
      exact Subtype.ext h
    · intro q hq
      obtain ⟨hqS, hqle⟩ := Finset.mem_filter.mp hq
      exact ⟨⟨q, hqle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hqS).2⟩,
        rfl⟩
  have hSgt : Sgt.card = (i + 1) * i / 2 := by
    have hcard : (Finset.univ : Finset (StrictPairIdx (i + 1))).card = (i + 1) * i / 2 := by
      simpa using card_strictPairIdx (i + 1)
    rw [← hcard]
    symm
    refine Finset.card_bij
      (fun (r : StrictPairIdx (i + 1)) _ ↦
        (⟨r.1.2.val, by omega⟩, ⟨r.1.1.val, by omega⟩)) ?_ ?_ ?_
    · intro r _
      have hr : r.1.1.val < r.1.2.val := r.2
      have ha_le : r.1.2.val ≤ i := by omega
      have hlt : r.1.2.val * n + r.1.1.val < i * n + j := by
        rcases eq_or_lt_of_le ha_le with h_eq | h_lt
        · rw [h_eq]; omega
        · nlinarith [r.1.1.isLt]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      exact not_le_of_gt hr
    · intro r₁ _ r₂ _ h
      have h1 : r₁.1.2.val = r₂.1.2.val := by
        simpa using congrArg (fun x : Fin n × Fin n ↦ x.1.val) h
      have h2 : r₁.1.1.val = r₂.1.1.val := by
        simpa using congrArg (fun x : Fin n × Fin n ↦ x.2.val) h
      exact Subtype.ext (Prod.ext (Fin.ext h2) (Fin.ext h1))
    · intro q hq
      obtain ⟨hqS, hqgt⟩ := Finset.mem_filter.mp hq
      have hlt : q.1.val * n + q.2.val < i * n + j := (Finset.mem_filter.mp hqS).2
      have hba : q.2.val < q.1.val := lt_of_not_ge hqgt
      have ha_lt : q.1.val < i + 1 := by
        by_contra hge
        have : (i + 1) * n ≤ q.1.val * n := Nat.mul_le_mul_right n (by omega)
        nlinarith
      refine ⟨⟨(⟨q.2.val, by omega⟩, ⟨q.1.val, ha_lt⟩), hba⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  have heven1 : 2 ∣ (i + 1) * i := by
    simpa [mul_comm] using (Nat.even_mul_succ_self i).two_dvd
  have hsum_eq : i * (2 * n - i - 1) + (i + 1) * i = 2 * (i * n) := by
    have h1 : i ≤ 2 * n := by omega
    have h2 : 1 ≤ 2 * n - i := by omega
    zify [h1, h2]
    ring
  have heven2 : 2 ∣ i * (2 * n - i - 1) := by
    obtain ⟨k, hk⟩ := heven1
    refine ⟨i * n - k, ?_⟩
    omega
  rw [hSle, lowerTriRank]
  dsimp only
  omega

/-- Exact equivalence between `lowerTriRank p + 1` and the 1-based column-major formula
`(i - 1) * (n - i / 2) + j` stated in Proposition 1 (`thm:identifiability`, lines 299–315). -/
theorem lowerTriRank_one_based {n : ℕ} (p : LowerTriIdx n) :
    let I : ℝ := (p.1.1.val : ℝ) + 1
    let J : ℝ := (p.1.2.val : ℝ) + 1
    (I - 1) * ((n : ℝ) - I / 2) + J = (lowerTriRank p : ℝ) + 1 := by
  rcases p with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
  have heven1 : 2 ∣ (i + 1) * i := by
    simpa [mul_comm] using (Nat.even_mul_succ_self i).two_dvd
  have hsum_eq : i * (2 * n - i - 1) + (i + 1) * i = 2 * (i * n) := by
    have h1 : i ≤ 2 * n := by omega
    have h2 : 1 ≤ 2 * n - i := by omega
    zify [h1, h2]
    ring
  have heven2 : 2 ∣ i * (2 * n - i - 1) := by
    obtain ⟨k, hk⟩ := heven1
    refine ⟨i * n - k, ?_⟩
    omega
  have hcast : ((i * (2 * n - i - 1) / 2 : ℕ) : ℝ) = (i : ℝ) * (2 * (n : ℝ) - (i : ℝ) - 1) / 2 := by
    have hmul : (2 : ℝ) * ((i * (2 * n - i - 1) / 2 : ℕ) : ℝ) =
        (i : ℝ) * (2 * (n : ℝ) - (i : ℝ) - 1) := by
      have hnat : 2 * (i * (2 * n - i - 1) / 2) = i * (2 * n - i - 1) :=
        Nat.mul_div_cancel' heven2
      have hnatR : ((2 * (i * (2 * n - i - 1) / 2) : ℕ) : ℝ) = ((i * (2 * n - i - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast [Nat.cast_sub (show i ≤ 2 * n by omega),
        Nat.cast_sub (show 1 ≤ 2 * n - i by omega)] at hnatR
      linarith
    linarith
  dsimp only [lowerTriRank]
  push_cast
  rw [hcast]
  ring

/-- **Proposition 1 (`thm:identifiability`), entry formula (1) for `tildeSigmaA'`**:
at diagonal row `(i, i)` and diagonal column `(k, k)`,
`tildeSigmaA' (blockReshapeG SigmaA) ⟨(i, i), le_rfl⟩ ⟨(k, k), le_rfl⟩ = SigmaA (k, i) (k, i)`. -/
theorem tildeSigmaA'_diag_diag {n : ℕ}
    (SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (i k : Fin n) :
    tildeSigmaA' (blockReshapeG SigmaA) ⟨(i, i), le_rfl⟩ ⟨(k, k), le_rfl⟩ =
      SigmaA (k, i) (k, i) := by
  rw [tildeSigmaA'_def, mul_Q1_diag, P1_mul_apply, blockReshapeG_apply]

/-- **Proposition 1 (`thm:identifiability`), entry formula (2) for `tildeSigmaA'`**:
for symmetric `SigmaA`, at diagonal row `(i, i)` and off-diagonal column `(k, l)` (`k < l`),
`tildeSigmaA' (blockReshapeG SigmaA) ⟨(i, i), le_rfl⟩ ⟨(k, l), hkl.le⟩ = 2 * SigmaA (k, i) (l, i)`.
-/
theorem tildeSigmaA'_diag_offDiag {n : ℕ}
    {SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hSymm : SigmaA.IsSymm)
    (i : Fin n) {k l : Fin n} (hkl : k < l) :
    tildeSigmaA' (blockReshapeG SigmaA) ⟨(i, i), le_rfl⟩ ⟨(k, l), hkl.le⟩ =
      2 * SigmaA (k, i) (l, i) := by
  rw [tildeSigmaA'_def, mul_Q1_offDiag _ _ hkl, P1_mul_apply, P1_mul_apply, blockReshapeG_apply,
    blockReshapeG_apply, hSymm.apply (l, i) (k, i), two_mul]

/-- **Proposition 1 (`thm:identifiability`), entry formula (3) for `tildeSigmaA'`**:
at off-diagonal row `(i, j)` (`i < j`) and diagonal column `(k, k)`,
`tildeSigmaA' (blockReshapeG SigmaA) ⟨(i, j), hij.le⟩ ⟨(k, k), le_rfl⟩ = SigmaA (k, i) (k, j)`. -/
theorem tildeSigmaA'_offDiag_diag {n : ℕ}
    (SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    {i j : Fin n} (hij : i < j) (k : Fin n) :
    tildeSigmaA' (blockReshapeG SigmaA) ⟨(i, j), hij.le⟩ ⟨(k, k), le_rfl⟩ =
      SigmaA (k, i) (k, j) := by
  rw [tildeSigmaA'_def, mul_Q1_diag, P1_mul_apply, blockReshapeG_apply]

/-- **Proposition 1 (`thm:identifiability`), entry formula (4) for `tildeSigmaA'`**:
at off-diagonal row `(i, j)` (`i < j`) and off-diagonal column `(k, l)` (`k < l`),
`tildeSigmaA' (blockReshapeG SigmaA)` equals `SigmaA (k, i) (l, j) + SigmaA (l, i) (k, j)`. -/
theorem tildeSigmaA'_offDiag_offDiag {n : ℕ}
    (SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    {i j k l : Fin n} (hij : i < j) (hkl : k < l) :
    tildeSigmaA' (blockReshapeG SigmaA) ⟨(i, j), hij.le⟩ ⟨(k, l), hkl.le⟩ =
      SigmaA (k, i) (l, j) + SigmaA (l, i) (k, j) := by
  rw [tildeSigmaA'_def, mul_Q1_offDiag _ _ hkl, P1_mul_apply, P1_mul_apply, blockReshapeG_apply,
    blockReshapeG_apply]

/-- **Proposition 1 (`thm:identifiability`), entry formula (1) for `tildeSigmaB'`**:
at diagonal row `(i, i)` and diagonal column `(p, p)`,
`tildeSigmaB' (blockReshapeG SigmaB) ⟨(i, i), le_rfl⟩ ⟨(p, p), le_rfl⟩ = SigmaB (p, i) (p, i)`. -/
theorem tildeSigmaB'_diag_diag {n m : ℕ}
    (SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (i : Fin n) (p : Fin m) :
    tildeSigmaB' (blockReshapeG SigmaB) ⟨(i, i), le_rfl⟩ ⟨(p, p), le_rfl⟩ =
      SigmaB (p, i) (p, i) := by
  rw [tildeSigmaB'_def, Q2_def, mul_Q1_diag, P1_mul_apply, blockReshapeG_apply]

/-- **Proposition 1 (`thm:identifiability`), entry formula (2) for `tildeSigmaB'`**:
for symmetric `SigmaB`, at diagonal row `(i, i)` and off-diagonal column `(p, q)` (`p < q`),
`tildeSigmaB' (blockReshapeG SigmaB) ⟨(i, i), le_rfl⟩ ⟨(p, q), hpq.le⟩ = 2 * SigmaB (p, i) (q, i)`.
-/
theorem tildeSigmaB'_diag_offDiag {n m : ℕ}
    {SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} (hSymm : SigmaB.IsSymm)
    (i : Fin n) {p q : Fin m} (hpq : p < q) :
    tildeSigmaB' (blockReshapeG SigmaB) ⟨(i, i), le_rfl⟩ ⟨(p, q), hpq.le⟩ =
      2 * SigmaB (p, i) (q, i) := by
  rw [tildeSigmaB'_def, Q2_def, mul_Q1_offDiag _ _ hpq, P1_mul_apply, P1_mul_apply,
    blockReshapeG_apply, blockReshapeG_apply, hSymm.apply (q, i) (p, i), two_mul]

/-- **Proposition 1 (`thm:identifiability`), entry formula (3) for `tildeSigmaB'`**:
at off-diagonal row `(i, j)` (`i < j`) and diagonal column `(p, p)`,
`tildeSigmaB' (blockReshapeG SigmaB) ⟨(i, j), hij.le⟩ ⟨(p, p), le_rfl⟩ = SigmaB (p, i) (p, j)`. -/
theorem tildeSigmaB'_offDiag_diag {n m : ℕ}
    (SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    {i j : Fin n} (hij : i < j) (p : Fin m) :
    tildeSigmaB' (blockReshapeG SigmaB) ⟨(i, j), hij.le⟩ ⟨(p, p), le_rfl⟩ =
      SigmaB (p, i) (p, j) := by
  rw [tildeSigmaB'_def, Q2_def, mul_Q1_diag, P1_mul_apply, blockReshapeG_apply]

/-- **Proposition 1 (`thm:identifiability`), entry formula (4) for `tildeSigmaB'`**:
at off-diagonal row `(i, j)` (`i < j`) and off-diagonal column `(p, q)` (`p < q`),
`tildeSigmaB' (blockReshapeG SigmaB)` equals `SigmaB (p, i) (q, j) + SigmaB (q, i) (p, j)`. -/
theorem tildeSigmaB'_offDiag_offDiag {n m : ℕ}
    (SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    {i j : Fin n} {p q : Fin m} (hij : i < j) (hpq : p < q) :
    tildeSigmaB' (blockReshapeG SigmaB) ⟨(i, j), hij.le⟩ ⟨(p, q), hpq.le⟩ =
      SigmaB (p, i) (q, j) + SigmaB (q, i) (p, j) := by
  rw [tildeSigmaB'_def, Q2_def, mul_Q1_offDiag _ _ hpq, P1_mul_apply, P1_mul_apply,
    blockReshapeG_apply, blockReshapeG_apply]

/-- For symmetric `SigmaA`, `T_1 (G(SigmaA)) Q_1 = G(SigmaA) Q_1`. -/
theorem T1_mul_blockReshapeG_mul_Q1 {n : ℕ}
    {SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hSymm : SigmaA.IsSymm) :
    T1 n * blockReshapeG SigmaA * Q1 n = blockReshapeG SigmaA * Q1 n := by
  have hswap : ∀ (i j : Fin n) (r : LowerTriIdx n),
      (blockReshapeG SigmaA * Q1 n) (i, j) r = (blockReshapeG SigmaA * Q1 n) (j, i) r := by
    intro i j ⟨⟨k, l⟩, hkl⟩
    change k ≤ l at hkl
    rcases eq_or_lt_of_le hkl with rfl | hlt
    · rw [mul_Q1_diag, mul_Q1_diag, blockReshapeG_apply, blockReshapeG_apply,
        hSymm.apply (k, j) (k, i)]
    · rw [mul_Q1_offDiag _ _ hlt, mul_Q1_offDiag _ _ hlt, blockReshapeG_apply, blockReshapeG_apply,
        blockReshapeG_apply, blockReshapeG_apply, hSymm.apply (k, j) (l, i),
        hSymm.apply (l, j) (k, i), add_comm]
  ext ⟨i, j⟩ r
  have hassoc :
      T1 n * blockReshapeG SigmaA * Q1 n = Q1 n * (P1 n * (blockReshapeG SigmaA * Q1 n)) := by
    simp only [T1_def, Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Finset.sum_eq_single (symmPair (i, j))]
  · simp only [Q1_apply, ↓reduceIte, one_mul, P1_mul_apply]
    rcases (symmPair_eq_iff (i, j) (symmPair (i, j))).mp rfl with h | h
    · rw [← h]
    · have h' : (symmPair (i, j)).1 = (j, i) := Prod.swap_inj.mp h.symm
      rw [h', hswap j i]
  · intro p _ hp
    simp [Q1_apply, hp.symm]
  · intro habs
    exact (habs (Finset.mem_univ _)).elim

/-- **Observational equivalence of second-moment trajectories (Remark 1)**: any two noise
covariance pairs `(SigmaA₁', SigmaB₁')` and `(SigmaA₂', SigmaB₂')` with the same reduced
projections `tildeSigmaA'` and `tildeSigmaB'` generate identical reduced and full second-moment
trajectories `(tildeX_t, Q_1 tildeX_t)` for all `t : ℕ` and all input sequences. -/
theorem momentDynamics_invariant_of_same_tildeSigma {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (SigmaA₁' SigmaA₂' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (SigmaB₁' SigmaB₂' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ)
    (hA : tildeSigmaA' SigmaA₁' = tildeSigmaA' SigmaA₂')
    (hB : tildeSigmaB' SigmaB₁' = tildeSigmaB' SigmaB₂')
    (tildeX₀ : LowerTriIdx n → ℝ) (tildeU : ℕ → LowerTriIdx m → ℝ)
    (W : ℕ → Fin m × Fin n → ℝ) (W' : ℕ → Fin n × Fin m → ℝ) (t : ℕ) :
    reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA₁') (tildeSigmaB' SigmaB₁')
        tildeX₀ tildeU W W' t =
      reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA₂') (tildeSigmaB' SigmaB₂')
        tildeX₀ tildeU W W' t ∧
    Q1 n *ᵥ reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA₁') (tildeSigmaB' SigmaB₁')
        tildeX₀ tildeU W W' t =
      Q1 n *ᵥ reducedSecondMomentTrajectory A B (tildeSigmaA' SigmaA₂') (tildeSigmaB' SigmaB₂')
        tildeX₀ tildeU W W' t := by
  rw [hA, hB]
  exact ⟨rfl, rfl⟩

/-! ### Covariance Equivalence Classes `S*(tildeSigmaA')`, `S*(tildeSigmaB')`, and `S*_Sigma` -/

/-- Basis difference vector `e_{(i, j)} - e_{(j, i)}` on `Fin n × Fin n` associated with a strict
pair `ij : StrictPairIdx n`. -/
def skewPairVec {n : ℕ} (ij : StrictPairIdx n) : Fin n × Fin n → ℝ :=
  fun q ↦ (if q = ij.1 then 1 else 0) - (if q = ij.1.swap then 1 else 0)

theorem skewPairVec_apply {n : ℕ} (ij : StrictPairIdx n) (q : Fin n × Fin n) :
    skewPairVec ij q = (if q = ij.1 then 1 else 0) - (if q = ij.1.swap then 1 else 0) := rfl

@[simp, grind =]
theorem skewPairVec_swap {n : ℕ} (ij : StrictPairIdx n) (q : Fin n × Fin n) :
    skewPairVec ij q.swap = -skewPairVec ij q := by
  have h1 : (q.swap = ij.1) ↔ (q = ij.1.swap) := Prod.swap_eq_iff_eq_swap
  have h2 : (q.swap = ij.1.swap) ↔ (q = ij.1) := Prod.swap_inj
  simp only [skewPairVec, h1, h2]
  ring

@[simp, grind =]
theorem skewPairVec_diag {n : ℕ} (ij : StrictPairIdx n) (i : Fin n) :
    skewPairVec ij (i, i) = 0 := by
  have h1 : (i, i) ≠ ij.1 := fun h ↦ by
    have ha := (Prod.ext_iff.mp h).1
    have hb := (Prod.ext_iff.mp h).2
    exact ij.2.ne (ha.symm.trans hb)
  have h2 : (i, i) ≠ ij.1.swap := fun h ↦ by
    have ha := (Prod.ext_iff.mp h).1
    have hb := (Prod.ext_iff.mp h).2
    exact ij.2.ne (hb.symm.trans ha)
  simp [skewPairVec, h1, h2]

theorem skewPairVec_of_lt {n : ℕ} (ij : StrictPairIdx n) {a b : Fin n} (hab : a < b) :
    skewPairVec ij (a, b) = if ij = ⟨(a, b), hab⟩ then 1 else 0 := by
  rcases ij with ⟨⟨i, j⟩, hij⟩
  have hswap : (a, b) ≠ (j, i) := by
    intro h
    have h1 : a = j := (Prod.ext_iff.mp h).1
    have h2 : b = i := (Prod.ext_iff.mp h).2
    subst h1 h2
    exact lt_asymm hab hij
  have heq : ((a, b) = (i, j)) ↔ ((⟨(i, j), hij⟩ : StrictPairIdx n) = ⟨(a, b), hab⟩) := by
    rw [Subtype.ext_iff, eq_comm]
  simp [skewPairVec, Prod.swap, hswap, heq]

/-- Nullspace perturbation matrix
`E_α = ∑_{i<j, k<l} α_{ij,kl} (e_{(i,j)} - e_{(j,i)}) (e_{(k,l)} - e_{(l,k)})ᵀ`. -/
def E_alpha {n : ℕ} (α : StrictPairIdx n → StrictPairIdx n → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  ∑ ij : StrictPairIdx n, ∑ kl : StrictPairIdx n,
    α ij kl • outerMat (skewPairVec ij) (skewPairVec kl)

theorem E_alpha_def {n : ℕ} (α : StrictPairIdx n → StrictPairIdx n → ℝ) :
    E_alpha α =
      ∑ ij : StrictPairIdx n, ∑ kl : StrictPairIdx n,
        α ij kl • outerMat (skewPairVec ij) (skewPairVec kl) := rfl

/-- Nullspace perturbation matrix
`E_β = ∑_{i<j, p<q} β_{ij,pq} (e_{(i,j)} - e_{(j,i)}) (e_{(p,q)} - e_{(q,p)})ᵀ`. -/
def E_beta {n m : ℕ} (β : StrictPairIdx n → StrictPairIdx m → ℝ) :
    Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ :=
  ∑ ij : StrictPairIdx n, ∑ pq : StrictPairIdx m,
    β ij pq • outerMat (skewPairVec ij) (skewPairVec pq)

theorem E_beta_def {n m : ℕ} (β : StrictPairIdx n → StrictPairIdx m → ℝ) :
    E_beta β =
      ∑ ij : StrictPairIdx n, ∑ pq : StrictPairIdx m,
        β ij pq • outerMat (skewPairVec ij) (skewPairVec pq) := rfl

@[simp, grind =]
theorem E_alpha_zero {n : ℕ} :
    E_alpha (0 : StrictPairIdx n → StrictPairIdx n → ℝ) = 0 := by
  simp [E_alpha]

theorem E_alpha_add {n : ℕ} (α₁ α₂ : StrictPairIdx n → StrictPairIdx n → ℝ) :
    E_alpha (α₁ + α₂) = E_alpha α₁ + E_alpha α₂ := by
  simp only [E_alpha, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem E_alpha_smul {n : ℕ} (c : ℝ) (α : StrictPairIdx n → StrictPairIdx n → ℝ) :
    E_alpha (c • α) = c • E_alpha α := by
  simp only [E_alpha, Pi.smul_apply, smul_smul, ← smul_eq_mul, Finset.smul_sum]

@[simp, grind =]
theorem E_beta_zero {n m : ℕ} :
    E_beta (0 : StrictPairIdx n → StrictPairIdx m → ℝ) = 0 := by
  simp [E_beta]

theorem E_beta_add {n m : ℕ} (β₁ β₂ : StrictPairIdx n → StrictPairIdx m → ℝ) :
    E_beta (β₁ + β₂) = E_beta β₁ + E_beta β₂ := by
  simp only [E_beta, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem E_beta_smul {n m : ℕ} (c : ℝ) (β : StrictPairIdx n → StrictPairIdx m → ℝ) :
    E_beta (c • β) = c • E_beta β := by
  simp only [E_beta, Pi.smul_apply, smul_smul, ← smul_eq_mul, Finset.smul_sum]

@[simp, grind =]
theorem E_alpha_swap_left {n : ℕ} (α : StrictPairIdx n → StrictPairIdx n → ℝ)
    (q₁ q₂ : Fin n × Fin n) :
    E_alpha α q₁.swap q₂ = -E_alpha α q₁ q₂ := by
  simp [E_alpha, Matrix.sum_apply, outerMat_apply, skewPairVec_swap, ← Finset.sum_neg_distrib]

@[simp, grind =]
theorem E_alpha_swap_right {n : ℕ} (α : StrictPairIdx n → StrictPairIdx n → ℝ)
    (q₁ q₂ : Fin n × Fin n) :
    E_alpha α q₁ q₂.swap = -E_alpha α q₁ q₂ := by
  simp [E_alpha, Matrix.sum_apply, outerMat_apply, skewPairVec_swap, ← Finset.sum_neg_distrib]

@[grind =]
theorem E_alpha_swap_both {n : ℕ} (α : StrictPairIdx n → StrictPairIdx n → ℝ)
    (q₁ q₂ : Fin n × Fin n) :
    E_alpha α q₁.swap q₂.swap = E_alpha α q₁ q₂ := by
  rw [E_alpha_swap_left, E_alpha_swap_right, neg_neg]

@[simp, grind =]
theorem E_alpha_diag_left {n : ℕ} (α : StrictPairIdx n → StrictPairIdx n → ℝ)
    (i : Fin n) (q₂ : Fin n × Fin n) :
    E_alpha α (i, i) q₂ = 0 := by
  simp [E_alpha, Matrix.sum_apply, outerMat_apply]

@[simp, grind =]
theorem E_alpha_diag_right {n : ℕ} (α : StrictPairIdx n → StrictPairIdx n → ℝ)
    (q₁ : Fin n × Fin n) (k : Fin n) :
    E_alpha α q₁ (k, k) = 0 := by
  simp [E_alpha, Matrix.sum_apply, outerMat_apply]

@[simp, grind =]
theorem E_alpha_of_lt_of_lt {n : ℕ} (α : StrictPairIdx n → StrictPairIdx n → ℝ)
    {i j k l : Fin n} (hij : i < j) (hkl : k < l) :
    E_alpha α (i, j) (k, l) = α ⟨(i, j), hij⟩ ⟨(k, l), hkl⟩ := by
  simp [E_alpha, Matrix.sum_apply, outerMat_apply, skewPairVec_of_lt _ hij, skewPairVec_of_lt _ hkl]

@[simp, grind =]
theorem E_beta_swap_left {n m : ℕ} (β : StrictPairIdx n → StrictPairIdx m → ℝ)
    (q₁ : Fin n × Fin n) (q₂ : Fin m × Fin m) :
    E_beta β q₁.swap q₂ = -E_beta β q₁ q₂ := by
  simp [E_beta, Matrix.sum_apply, outerMat_apply, skewPairVec_swap, ← Finset.sum_neg_distrib]

@[simp, grind =]
theorem E_beta_swap_right {n m : ℕ} (β : StrictPairIdx n → StrictPairIdx m → ℝ)
    (q₁ : Fin n × Fin n) (q₂ : Fin m × Fin m) :
    E_beta β q₁ q₂.swap = -E_beta β q₁ q₂ := by
  simp [E_beta, Matrix.sum_apply, outerMat_apply, skewPairVec_swap, ← Finset.sum_neg_distrib]

@[simp, grind =]
theorem E_beta_diag_left {n m : ℕ} (β : StrictPairIdx n → StrictPairIdx m → ℝ)
    (i : Fin n) (q₂ : Fin m × Fin m) :
    E_beta β (i, i) q₂ = 0 := by
  simp [E_beta, Matrix.sum_apply, outerMat_apply]

@[simp, grind =]
theorem E_beta_diag_right {n m : ℕ} (β : StrictPairIdx n → StrictPairIdx m → ℝ)
    (q₁ : Fin n × Fin n) (p : Fin m) :
    E_beta β q₁ (p, p) = 0 := by
  simp [E_beta, Matrix.sum_apply, outerMat_apply]

@[simp, grind =]
theorem E_beta_of_lt_of_lt {n m : ℕ} (β : StrictPairIdx n → StrictPairIdx m → ℝ)
    {i j : Fin n} {p q : Fin m} (hij : i < j) (hpq : p < q) :
    E_beta β (i, j) (p, q) = β ⟨(i, j), hij⟩ ⟨(p, q), hpq⟩ := by
  simp [E_beta, Matrix.sum_apply, outerMat_apply, skewPairVec_of_lt _ hij, skewPairVec_of_lt _ hpq]

/-- Right multiplication by `Q_1` annihilates `E_α`: `E_alpha α * Q1 n = 0`. -/
@[simp, grind =]
theorem E_alpha_mul_Q1 {n : ℕ} (α : StrictPairIdx n → StrictPairIdx n → ℝ) :
    E_alpha α * Q1 n = 0 := by
  ext q₁ ⟨⟨k, l⟩, hkl⟩
  change k ≤ l at hkl
  rcases eq_or_lt_of_le hkl with rfl | hlt
  · rw [mul_Q1_diag, E_alpha_diag_right, Matrix.zero_apply]
  · rw [mul_Q1_offDiag _ _ hlt]
    have hswap : (l, k) = (k, l).swap := rfl
    rw [hswap, E_alpha_swap_right, add_neg_cancel, Matrix.zero_apply]

/-- Right multiplication by `Q_2` annihilates `E_β`: `E_beta β * Q2 m = 0`. -/
@[simp, grind =]
theorem E_beta_mul_Q2 {n m : ℕ} (β : StrictPairIdx n → StrictPairIdx m → ℝ) :
    E_beta β * Q2 m = 0 := by
  ext q₁ ⟨⟨p, q⟩, hpq⟩
  change p ≤ q at hpq
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · rw [Q2_def, mul_Q1_diag, E_beta_diag_right, Matrix.zero_apply]
  · rw [Q2_def, mul_Q1_offDiag _ _ hlt]
    have hswap : (q, p) = (p, q).swap := rfl
    rw [hswap, E_beta_swap_right, add_neg_cancel, Matrix.zero_apply]

/-- Parameterized family of state-noise covariance candidates
`Sigma_A(α) = F(Q_1 tildeSigmaA' Q_1ᵀ D_n + E_α, n, n, n, n)`. -/
noncomputable def SigmaA_of_alpha {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (α : StrictPairIdx n → StrictPairIdx n → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  blockReshapeF (Q1 n * tildeSA * (Q1 n)ᵀ * Dn n + E_alpha α)

theorem SigmaA_of_alpha_def {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (α : StrictPairIdx n → StrictPairIdx n → ℝ) :
    SigmaA_of_alpha tildeSA α =
      blockReshapeF (Q1 n * tildeSA * (Q1 n)ᵀ * Dn n + E_alpha α) := rfl

/-- Parameterized family of input-noise covariance candidates
`Sigma_B(β) = F(Q_1 tildeSigmaB' Q_2ᵀ D_m + E_β, n, m, n, m)`. -/
noncomputable def SigmaB_of_beta {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (β : StrictPairIdx n → StrictPairIdx m → ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  blockReshapeF (Q1 n * tildeSB * (Q2 m)ᵀ * Dm m + E_beta β)

theorem SigmaB_of_beta_def {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (β : StrictPairIdx n → StrictPairIdx m → ℝ) :
    SigmaB_of_beta tildeSB β =
      blockReshapeF (Q1 n * tildeSB * (Q2 m)ᵀ * Dm m + E_beta β) := rfl

/-- Every candidate `SigmaA_of_alpha tildeSA α` projects under `P_1 G(·) Q_1` back to `tildeSA`. -/
@[simp, grind =]
theorem tildeSigmaA'_blockReshapeG_SigmaA_of_alpha {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (α : StrictPairIdx n → StrictPairIdx n → ℝ) :
    tildeSigmaA' (blockReshapeG (SigmaA_of_alpha tildeSA α)) = tildeSA := by
  rw [SigmaA_of_alpha, blockReshapeG_blockReshapeF, tildeSigmaA'_def, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc (P1 n) (E_alpha α) (Q1 n), E_alpha_mul_Q1, Matrix.mul_zero,
    add_zero]
  calc P1 n * (Q1 n * tildeSA * (Q1 n)ᵀ * Dn n) * Q1 n
      = (P1 n * Q1 n) * tildeSA * ((Q1 n)ᵀ * Dn n * Q1 n) := by simp only [Matrix.mul_assoc]
    _ = tildeSA := by rw [P1_mul_Q1, Q1_transpose_mul_Dn_mul_Q1, Matrix.one_mul, Matrix.mul_one]

/-- Every candidate `SigmaB_of_beta tildeSB β` projects under `P_1 G(·) Q_2` back to `tildeSB`. -/
@[simp, grind =]
theorem tildeSigmaB'_blockReshapeG_SigmaB_of_beta {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (β : StrictPairIdx n → StrictPairIdx m → ℝ) :
    tildeSigmaB' (blockReshapeG (SigmaB_of_beta tildeSB β)) = tildeSB := by
  rw [SigmaB_of_beta, blockReshapeG_blockReshapeF, tildeSigmaB'_def, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc (P1 n) (E_beta β) (Q2 m), E_beta_mul_Q2, Matrix.mul_zero,
    add_zero]
  calc P1 n * (Q1 n * tildeSB * (Q2 m)ᵀ * Dm m) * Q2 m
      = (P1 n * Q1 n) * tildeSB * ((Q2 m)ᵀ * Dm m * Q2 m) := by simp only [Matrix.mul_assoc]
    _ = tildeSB := by
        rw [P1_mul_Q1, Q2_def, Dm_def, Q1_transpose_mul_Dn_mul_Q1, Matrix.one_mul, Matrix.mul_one]

/-- Entry evaluation of `Q_1 tildeS Q_1ᵀ D_m` at `(q₁, q₂)`:
`tildeS (symmPair q₁) (symmPair q₂) * (if q₂.1 = q₂.2 then 1 else 1 / 2)`. -/
theorem Q1_mul_mul_Q1_transpose_mul_Dn_apply {n m : ℕ}
    (tildeS : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (q₁ : Fin n × Fin n) (q₂ : Fin m × Fin m) :
    (Q1 n * tildeS * (Q1 m)ᵀ * Dn m) q₁ q₂ =
      tildeS (symmPair q₁) (symmPair q₂) * (if q₂.1 = q₂.2 then 1 else (1 / 2 : ℝ)) := by
  rw [Dn_def, Matrix.mul_diagonal]
  congr 1
  simp only [Matrix.mul_apply, Q1_apply, transpose_apply]
  rw [Finset.sum_eq_single (symmPair q₂)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (symmPair q₁)]
    · simp
    · intro p _ hp
      simp [hp.symm]
    · intro habs
      exact (habs (Finset.mem_univ _)).elim
  · intro p _ hp
    simp [hp.symm]
  · intro habs
    exact (habs (Finset.mem_univ _)).elim

/-- Every matrix `SigmaA_of_alpha tildeSA α` is symmetric (`IsSymm`), for arbitrary `tildeSA` and
arbitrary `α : StrictPairIdx n → StrictPairIdx n → ℝ`. -/
theorem isSymm_SigmaA_of_alpha {n : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (α : StrictPairIdx n → StrictPairIdx n → ℝ) :
    (SigmaA_of_alpha tildeSA α).IsSymm := by
  ext ⟨j, i⟩ ⟨l, k⟩
  simp only [transpose_apply, SigmaA_of_alpha, blockReshapeF_apply, Matrix.add_apply,
    Q1_mul_mul_Q1_transpose_mul_Dn_apply]
  have h1 : symmPair (k, i) = symmPair (i, k) := symmPair_swap (i, k)
  have h2 : symmPair (l, j) = symmPair (j, l) := symmPair_swap (j, l)
  have h3 : (l = j) ↔ (j = l) := eq_comm
  have h4 : E_alpha α (k, i) (l, j) = E_alpha α (i, k) (j, l) :=
    E_alpha_swap_both α (i, k) (j, l)
  simp [h1, h2, h3, h4]

/-- Every matrix `SigmaB_of_beta tildeSB β` is symmetric (`IsSymm`), for arbitrary `tildeSB` and
arbitrary `β : StrictPairIdx n → StrictPairIdx m → ℝ`. -/
theorem isSymm_SigmaB_of_beta {n m : ℕ}
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ)
    (β : StrictPairIdx n → StrictPairIdx m → ℝ) :
    (SigmaB_of_beta tildeSB β).IsSymm := by
  ext ⟨q, i⟩ ⟨p, j⟩
  simp only [transpose_apply, SigmaB_of_beta, blockReshapeF_apply, Matrix.add_apply, Q2_def,
    Dm_def, Q1_mul_mul_Q1_transpose_mul_Dn_apply]
  have h1 : symmPair (j, i) = symmPair (i, j) := symmPair_swap (i, j)
  have h2 : symmPair (p, q) = symmPair (q, p) := symmPair_swap (q, p)
  have h3 : (p = q) ↔ (q = p) := eq_comm
  have h4 : E_beta β (j, i) (p, q) = E_beta β (i, j) (q, p) := by
    change E_beta β (i, j).swap (q, p).swap = E_beta β (i, j) (q, p)
    rw [E_beta_swap_left, E_beta_swap_right, neg_neg]
  simp [h1, h2, h3, h4]

/-- Equivalence class `S*(tildeSigmaA')` of positive-semidefinite state-noise covariance matrices
generating the reduced operator `tildeSA`. -/
def equivClassA {n : ℕ} (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ) :
    Set (Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :=
  { S | ∃ α : StrictPairIdx n → StrictPairIdx n → ℝ,
      S = SigmaA_of_alpha tildeSA α ∧ S.PosSemidef }

/-- Equivalence class `S*(tildeSigmaB')` of positive-semidefinite input-noise covariance matrices
generating the reduced operator `tildeSB`. -/
def equivClassB {n m : ℕ} (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) :
    Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :=
  { S | ∃ β : StrictPairIdx n → StrictPairIdx m → ℝ,
      S = SigmaB_of_beta tildeSB β ∧ S.PosSemidef }

/-- Joint covariance equivalence class `S*_Sigma = S*(tildeSigmaA') × S*(tildeSigmaB')`. -/
def equivClassSigma {n m : ℕ}
    (tildeSA : Matrix (LowerTriIdx n) (LowerTriIdx n) ℝ)
    (tildeSB : Matrix (LowerTriIdx n) (LowerTriIdx m) ℝ) :
    Set (Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ × Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :=
  equivClassA tildeSA ×ˢ equivClassB tildeSB

/-- Canonical parameter `α^*(SigmaA)` recovering a symmetric matrix `SigmaA` from its reduced
projection `tildeSigmaA' (blockReshapeG SigmaA)`. -/
noncomputable def alphaStar {n : ℕ}
    (SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    StrictPairIdx n → StrictPairIdx n → ℝ :=
  fun ij kl ↦
    (SigmaA (kl.1.1, ij.1.1) (kl.1.2, ij.1.2) - SigmaA (kl.1.2, ij.1.1) (kl.1.1, ij.1.2)) / 2

theorem alphaStar_apply {n : ℕ}
    (SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (ij kl : StrictPairIdx n) :
    alphaStar SigmaA ij kl =
      (SigmaA (kl.1.1, ij.1.1) (kl.1.2, ij.1.2) - SigmaA (kl.1.2, ij.1.1) (kl.1.1, ij.1.2)) / 2 :=
  rfl

/-- Canonical parameter `β^*(SigmaB)` recovering a symmetric matrix `SigmaB` from its reduced
projection `tildeSigmaB' (blockReshapeG SigmaB)`. -/
noncomputable def betaStar {n m : ℕ}
    (SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    StrictPairIdx n → StrictPairIdx m → ℝ :=
  fun ij pq ↦
    (SigmaB (pq.1.1, ij.1.1) (pq.1.2, ij.1.2) - SigmaB (pq.1.2, ij.1.1) (pq.1.1, ij.1.2)) / 2

theorem betaStar_apply {n m : ℕ}
    (SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (ij : StrictPairIdx n) (pq : StrictPairIdx m) :
    betaStar SigmaB ij pq =
      (SigmaB (pq.1.1, ij.1.1) (pq.1.2, ij.1.2) - SigmaB (pq.1.2, ij.1.1) (pq.1.1, ij.1.2)) / 2 :=
  rfl

/-- Any symmetric matrix `SigmaA` is recovered exactly by `SigmaA_of_alpha` at `alphaStar SigmaA`.
-/
theorem SigmaA_of_alpha_alphaStar {n : ℕ}
    {SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hSymm : SigmaA.IsSymm) :
    SigmaA_of_alpha (tildeSigmaA' (blockReshapeG SigmaA)) (alphaStar SigmaA) = SigmaA := by
  rw [SigmaA_of_alpha]
  conv_rhs => rw [← blockReshapeF_blockReshapeG SigmaA]
  congr 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Q1_mul_mul_Q1_transpose_mul_Dn_apply, blockReshapeG_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [symmPair_of_le hij.le]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · simp only [symmPair_of_le hkl.le, tildeSigmaA'_offDiag_offDiag SigmaA hij hkl,
        hkl.ne, ↓reduceIte, E_alpha_of_lt_of_lt _ hij hkl, alphaStar]
      ring
    · simp only [symmPair_of_le le_rfl, tildeSigmaA'_offDiag_diag SigmaA hij k,
        ↓reduceIte, E_alpha_diag_right]
      ring
    · have hswap : (k, l) = (l, k).swap := rfl
      simp only [symmPair_of_gt hlk, tildeSigmaA'_offDiag_offDiag SigmaA hij hlk,
        hlk.ne', ↓reduceIte]
      rw [hswap, E_alpha_swap_right, E_alpha_of_lt_of_lt _ hij hlk]
      simp only [alphaStar]
      ring
  · rw [symmPair_of_le le_rfl, E_alpha_diag_left, add_zero]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · simp only [symmPair_of_le hkl.le, tildeSigmaA'_diag_offDiag hSymm i hkl, hkl.ne, ↓reduceIte]
      ring
    · simp only [symmPair_of_le le_rfl, tildeSigmaA'_diag_diag SigmaA i k, ↓reduceIte, mul_one]
    · simp only [symmPair_of_gt hlk, tildeSigmaA'_diag_offDiag hSymm i hlk, hlk.ne', ↓reduceIte,
        hSymm.apply (l, i) (k, i)]
      ring
  · have hswapL : (i, j) = (j, i).swap := rfl
    rw [symmPair_of_gt hji, hswapL, E_alpha_swap_left]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · simp only [symmPair_of_le hkl.le, tildeSigmaA'_offDiag_offDiag SigmaA hji hkl,
        hkl.ne, ↓reduceIte, E_alpha_of_lt_of_lt _ hji hkl, alphaStar]
      rw [hSymm.apply (k, i) (l, j)]
      ring
    · simp only [symmPair_of_le le_rfl, tildeSigmaA'_offDiag_diag SigmaA hji k,
        ↓reduceIte, E_alpha_diag_right]
      rw [hSymm.apply (k, j) (k, i)]
      ring
    · have hswapR : (k, l) = (l, k).swap := rfl
      simp only [symmPair_of_gt hlk, tildeSigmaA'_offDiag_offDiag SigmaA hji hlk,
        hlk.ne', ↓reduceIte]
      rw [hswapR, E_alpha_swap_right, E_alpha_of_lt_of_lt _ hji hlk]
      simp only [alphaStar]
      rw [hSymm.apply (k, i) (l, j)]
      ring

/-- Any symmetric matrix `SigmaB` is recovered exactly by `SigmaB_of_beta` at `betaStar SigmaB`. -/
theorem SigmaB_of_beta_betaStar {n m : ℕ}
    {SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} (hSymm : SigmaB.IsSymm) :
    SigmaB_of_beta (tildeSigmaB' (blockReshapeG SigmaB)) (betaStar SigmaB) = SigmaB := by
  rw [SigmaB_of_beta]
  conv_rhs => rw [← blockReshapeF_blockReshapeG SigmaB]
  congr 1
  ext ⟨i, j⟩ ⟨p, q⟩
  simp only [Matrix.add_apply, Q2_def, Dm_def, Q1_mul_mul_Q1_transpose_mul_Dn_apply,
    blockReshapeG_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [symmPair_of_le hij.le]
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · simp only [symmPair_of_le hpq.le, tildeSigmaB'_offDiag_offDiag SigmaB hij hpq,
        hpq.ne, ↓reduceIte, E_beta_of_lt_of_lt _ hij hpq, betaStar]
      ring
    · simp only [symmPair_of_le le_rfl, tildeSigmaB'_offDiag_diag SigmaB hij p,
        ↓reduceIte, E_beta_diag_right]
      ring
    · have hswap : (p, q) = (q, p).swap := rfl
      simp only [symmPair_of_gt hqp, tildeSigmaB'_offDiag_offDiag SigmaB hij hqp,
        hqp.ne', ↓reduceIte]
      rw [hswap, E_beta_swap_right, E_beta_of_lt_of_lt _ hij hqp]
      simp only [betaStar]
      ring
  · rw [symmPair_of_le le_rfl, E_beta_diag_left, add_zero]
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · simp only [symmPair_of_le hpq.le, tildeSigmaB'_diag_offDiag hSymm i hpq, hpq.ne, ↓reduceIte]
      ring
    · simp only [symmPair_of_le le_rfl, tildeSigmaB'_diag_diag SigmaB i p, ↓reduceIte, mul_one]
    · simp only [symmPair_of_gt hqp, tildeSigmaB'_diag_offDiag hSymm i hqp, hqp.ne', ↓reduceIte,
        hSymm.apply (q, i) (p, i)]
      ring
  · have hswapL : (i, j) = (j, i).swap := rfl
    rw [symmPair_of_gt hji, hswapL, E_beta_swap_left]
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · simp only [symmPair_of_le hpq.le, tildeSigmaB'_offDiag_offDiag SigmaB hji hpq,
        hpq.ne, ↓reduceIte, E_beta_of_lt_of_lt _ hji hpq, betaStar]
      rw [hSymm.apply (p, i) (q, j)]
      ring
    · simp only [symmPair_of_le le_rfl, tildeSigmaB'_offDiag_diag SigmaB hji p,
        ↓reduceIte, E_beta_diag_right]
      rw [hSymm.apply (p, j) (p, i)]
      ring
    · have hswapR : (p, q) = (q, p).swap := rfl
      simp only [symmPair_of_gt hqp, tildeSigmaB'_offDiag_offDiag SigmaB hji hqp,
        hqp.ne', ↓reduceIte]
      rw [hswapR, E_beta_swap_right, E_beta_of_lt_of_lt _ hji hqp]
      simp only [betaStar]
      rw [hSymm.apply (p, i) (q, j)]
      ring

/-- Every positive-semidefinite covariance matrix `SigmaA` belongs to its own equivalence class
`equivClassA (tildeSigmaA' (blockReshapeG SigmaA))`. -/
theorem mem_equivClassA_self {n : ℕ}
    {SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hPSD : SigmaA.PosSemidef) :
    SigmaA ∈ equivClassA (tildeSigmaA' (blockReshapeG SigmaA)) :=
  ⟨alphaStar SigmaA, (SigmaA_of_alpha_alphaStar hPSD.isHermitian.isSymm).symm, hPSD⟩

/-- Every positive-semidefinite covariance matrix `SigmaB` belongs to its own equivalence class
`equivClassB (tildeSigmaB' (blockReshapeG SigmaB))`. -/
theorem mem_equivClassB_self {n m : ℕ}
    {SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} (hPSD : SigmaB.PosSemidef) :
    SigmaB ∈ equivClassB (tildeSigmaB' (blockReshapeG SigmaB)) :=
  ⟨betaStar SigmaB, (SigmaB_of_beta_betaStar hPSD.isHermitian.isSymm).symm, hPSD⟩

/-- Every positive-semidefinite covariance pair `(SigmaA, SigmaB)` belongs to
`equivClassSigma (tildeSigmaA' (blockReshapeG SigmaA)) (tildeSigmaB' (blockReshapeG SigmaB))`. -/
theorem mem_equivClassSigma_self {n m : ℕ}
    {SigmaA : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ}
    (hA : SigmaA.PosSemidef) (hB : SigmaB.PosSemidef) :
    (SigmaA, SigmaB) ∈
      equivClassSigma (tildeSigmaA' (blockReshapeG SigmaA))
        (tildeSigmaB' (blockReshapeG SigmaB)) :=
  ⟨mem_equivClassA_self hA, mem_equivClassB_self hB⟩

end Papers.arxiv_2106_16078
