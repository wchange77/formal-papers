module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Anastasios Kyrillidis,
   "i-SpaSP: Structured Neural Pruning via Sparse Signal Recovery", arXiv:2112.04905 (v1),
   https://arxiv.org/abs/2112.04905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04905.TwoLayerConvergence
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Compressible Noise Bounds and Asymptotic Pruning Error Rates (Lemma 3 and Theorem 4)

This module formalizes Section 5 and Appendix
B.4 of `arXiv:2112.04905v1` (`i-SpaSP`), connecting power-law row-compressibility of the hidden
representation matrix $H = \sigma(W^{(0)} X)$ with the Frobenius output-residual convergence bound
for two-layer ReLU feed-forward networks:

1. **Lemma 3 and universal-quantifier counterexample**:
   `bestSparseRowDecomp` constructs the canonical decomposition $H = Z + E$ with
   $Z = H_{\mathcal{D}, :}$ supported on the top-$s$ coordinates
   $\mathcal{D} = \mathrm{supp}(\mu(H)_s)$ of the column-sum vector $\mu(H)$. Under
   $p$-row-compressibility ($0 < p < 1$, $s \ge 1$), `bestSparseRowDecomp_noise_bound` and
   `exists_rowSparse_decomp_noise_bound` establish $\|\mu(E)\|_1 \le R s^{1 - 1/p} / (1/p - 1)$.
   Conversely, `noise_bound_universal_counterexample` refutes the literal universal-quantifier
   reading of Lemma 3 ("for arbitrary $s$-row-sparse $Z$ and $E$ with $H = Z + E$") via a
   $2 \times 1$ ReLU hidden layer with $Z = 0$, $E = H$.
2. **Theorem 4, polynomial rates, and asymptotic `IsBigO` bounds**:
   `iSpaSP_final_bound_of_t` combines Lemma 3 and Theorem 2 (`iSpaSP_vfrob_bound`) for arbitrary
   $t \in \mathbb{N}$; `iSpaSP_final_bound` derives the large-$t$ bound
   $\|V_t\|_F \le 14 \|W^{(1)}\|_F R \cdot \frac{s^{1/2 - 1/p} p (2\sqrt{s} + 1)}{1 - p}$
   (treating both $R = 0$ and $R > 0$); `iSpaSP_final_bound_poly_rate` and its specializations
   at $p \in \{3/4, 1/2, 1/4\}$ deduce the $\mathcal{O}(s^{1 - 1/p})$ decay rates; and
   `iSpaSP_final_bound_isBigO` / `iSpaSP_final_bound_poly_isBigO` formalize the
   `Asymptotics.IsBigO` rates along `Filter.atTop` with explicit `‖W^{(1)}_s‖_F` on the
   right-hand side (avoiding any uniform upper bound on `‖W^{(1)}_s‖_F` that would conflict with
   RIP at growing hidden dimension).
3. **Joint intended-domain non-vacuity**: `exists_twoLayer_nondegenerate_compressible_instance`
   exhibits a non-degenerate $4$-neuron two-layer ReLU network simultaneously satisfying
   `SatisfiesRIPAssumption 2 W1`, `IsRowCompressible (1/2) 2 (twoLayerHidden W0 X)`,
   $W^{(1)} \ne 0$, $X \ne 0$, and $H \ne 0$, and `exists_twoLayer_pruning_family_instance`
   constructs a growing-width pruning family (`s < d_hid s` for all `s ≥ 1`) satisfying all
   hypotheses of the `IsBigO` theorems with nonzero residual at every iteration `t`.

All declarations are proved under standard Lean axioms inside
`namespace Papers.arxiv_2112_04905`.

## Main declarations

- `Papers.arxiv_2112_04905.bestSparseRowDecomp`,
  `Papers.arxiv_2112_04905.bestSparseRowDecomp_def`,
  `Papers.arxiv_2112_04905.bestSparseRowDecomp_fst`,
  `Papers.arxiv_2112_04905.bestSparseRowDecomp_snd`,
  `Papers.arxiv_2112_04905.bestSparseRowDecomp_add`,
  `Papers.arxiv_2112_04905.isRowSparse_bestSparseRowDecomp_fst`,
  `Papers.arxiv_2112_04905.bestSparseRowDecomp_noise_bound`,
  `Papers.arxiv_2112_04905.exists_rowSparse_decomp_noise_bound`,
  `Papers.arxiv_2112_04905.noise_bound_universal_counterexample`,
  `Papers.arxiv_2112_04905.not_noise_bound_universal`.
- `Papers.arxiv_2112_04905.iSpaSP_final_bound_of_t`,
  `Papers.arxiv_2112_04905.iSpaSP_final_bound`,
  `Papers.arxiv_2112_04905.iSpaSP_final_bound_poly_rate`,
  `Papers.arxiv_2112_04905.iSpaSP_final_bound_rate_three_quarters`,
  `Papers.arxiv_2112_04905.iSpaSP_final_bound_rate_one_half`,
  `Papers.arxiv_2112_04905.iSpaSP_final_bound_rate_one_quarter`,
  `Papers.arxiv_2112_04905.iSpaSP_final_bound_isBigO`,
  `Papers.arxiv_2112_04905.iSpaSP_final_bound_poly_isBigO`,
  `Papers.arxiv_2112_04905.exists_twoLayer_nondegenerate_compressible_instance`,
  `Papers.arxiv_2112_04905.exists_twoLayer_pruning_family_instance`.

## Source correspondence

Corresponds to `i-SpaSP_l4dc2022.tex` (`arXiv:2112.04905v1`):
- Section 5 `\label{L:noise_bound}` and Appendix B.4: `bestSparseRowDecomp`,
  `bestSparseRowDecomp_noise_bound`, `exists_rowSparse_decomp_noise_bound`,
  `noise_bound_universal_counterexample`, `not_noise_bound_universal`.
- Section 5 `\label{T:final_bound}` and $p \in \{3/4, 1/2, 1/4\}$ rates:
  `iSpaSP_final_bound_of_t`, `iSpaSP_final_bound`, `iSpaSP_final_bound_poly_rate`,
  `iSpaSP_final_bound_rate_three_quarters`, `iSpaSP_final_bound_rate_one_half`,
  `iSpaSP_final_bound_rate_one_quarter`, `iSpaSP_final_bound_isBigO`,
  `iSpaSP_final_bound_poly_isBigO`.

## Formalization notes

See `README.md#formalization-notes` regarding the quantifier convention in Lemma 3: the bound
holds for an optimal $s$-row-sparse decomposition
$H = Z + E$ (`exists_rowSparse_decomp_noise_bound`), not for arbitrary $s$-row-sparse
decompositions (`noise_bound_universal_counterexample`).
-/

public section

namespace Papers.arxiv_2112_04905

open Matrix
open PaperLib.Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Lemma 3: Optimal $s$-row-sparse decomposition and counterexample -/

section NoiseBound

variable {d_hid B : Type*}

/-- Canonical best-$s$-sparse row decomposition `(Z, E)` of `H` obtained by retaining rows in the
top-$s$ support `D = sparseSupport (bestSparseApprox s (matrixColSum H))` of `μ(H)`. -/
noncomputable def bestSparseRowDecomp [Fintype d_hid] [Fintype B] [DecidableEq d_hid]
    (s : ℕ) (H : Matrix d_hid B ℝ) : Matrix d_hid B ℝ × Matrix d_hid B ℝ :=
  let D := sparseSupport (bestSparseApprox s (matrixColSum H))
  (rowMask D H, H - rowMask D H)

/-- Definitional unfolding of `bestSparseRowDecomp`. -/
lemma bestSparseRowDecomp_def [Fintype d_hid] [Fintype B] [DecidableEq d_hid]
    (s : ℕ) (H : Matrix d_hid B ℝ) :
    bestSparseRowDecomp s H =
      (rowMask (sparseSupport (bestSparseApprox s (matrixColSum H))) H,
        H - rowMask (sparseSupport (bestSparseApprox s (matrixColSum H))) H) := by rfl

/-- First component `Z` of `bestSparseRowDecomp s H`. -/
@[simp]
lemma bestSparseRowDecomp_fst [Fintype d_hid] [Fintype B] [DecidableEq d_hid]
    (s : ℕ) (H : Matrix d_hid B ℝ) :
    (bestSparseRowDecomp s H).1 =
      rowMask (sparseSupport (bestSparseApprox s (matrixColSum H))) H := by rfl

/-- Second (residual) component `E` of `bestSparseRowDecomp s H`. -/
@[simp]
lemma bestSparseRowDecomp_snd [Fintype d_hid] [Fintype B] [DecidableEq d_hid]
    (s : ℕ) (H : Matrix d_hid B ℝ) :
    (bestSparseRowDecomp s H).2 =
      H - rowMask (sparseSupport (bestSparseApprox s (matrixColSum H))) H := by rfl

/-- The two components of `bestSparseRowDecomp s H` sum back to `H`. -/
lemma bestSparseRowDecomp_add [Fintype d_hid] [Fintype B] [DecidableEq d_hid]
    (s : ℕ) (H : Matrix d_hid B ℝ) :
    (bestSparseRowDecomp s H).1 + (bestSparseRowDecomp s H).2 = H := by
  rw [bestSparseRowDecomp_fst, bestSparseRowDecomp_snd, add_sub_cancel]

/-- The first component of `bestSparseRowDecomp s H` is $s$-row-sparse. -/
theorem isRowSparse_bestSparseRowDecomp_fst [Fintype d_hid] [Fintype B] [DecidableEq d_hid]
    (s : ℕ) (H : Matrix d_hid B ℝ) :
    IsRowSparse s (bestSparseRowDecomp s H).1 := by
  rw [bestSparseRowDecomp_fst]
  exact isRowSparse_rowMask (card_sparseSupport_bestSparseApprox_le s (matrixColSum H)) H

/-- Sharp constructive $\ell_1$ noise bound for `bestSparseRowDecomp`: if $H$ is
$p$-row-compressible with magnitude $R$ ($0 < p < 1$) and $s \ge 1$, then the residual component
$E = H - H_{\mathcal{D}, :}$ satisfies $\|\mu(E)\|_1 \le R s^{1 - 1/p} / (1/p - 1)$. -/
theorem bestSparseRowDecomp_noise_bound [Fintype d_hid] [Fintype B] [DecidableEq d_hid]
    {s : ℕ} {p R : ℝ} {H : Matrix d_hid B ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hs : 1 ≤ s) (hcomp : IsRowCompressible p R H) :
    vecL1Norm (matrixColSum (bestSparseRowDecomp s H).2) ≤
      R * (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1) := by
  rw [bestSparseRowDecomp_snd, matrixColSum_sub, matrixColSum_rowMask,
    vecRestrict_sparseSupport_bestSparseApprox]
  exact vecL1Norm_sub_bestSparseApprox_le_of_isPowerLawCompressible hp0 hp1
    (by omega : 0 < s) (isRowCompressible_iff.mp hcomp)

/-- **Lemma 3**: For every $p$-row-compressible matrix $H$ with
magnitude $R$ ($0 < p < 1$) and every $s \ge 1$, there exists an $s$-row-sparse decomposition
$H = Z + E$ satisfying $\|\mu(E)\|_1 \le R s^{1 - 1/p} / (1/p - 1)$. -/
theorem exists_rowSparse_decomp_noise_bound [Fintype d_hid] [Fintype B]
    {s : ℕ} {p R : ℝ} {H : Matrix d_hid B ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hs : 1 ≤ s) (hcomp : IsRowCompressible p R H) :
    ∃ Z E : Matrix d_hid B ℝ, IsRowSparse s Z ∧ H = Z + E ∧
      vecL1Norm (matrixColSum E) ≤ R * (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1) := by
  classical
  exact ⟨(bestSparseRowDecomp s H).1, (bestSparseRowDecomp s H).2,
    isRowSparse_bestSparseRowDecomp_fst s H,
    (bestSparseRowDecomp_add s H).symm,
    bestSparseRowDecomp_noise_bound hp0 hp1 hs hcomp⟩

/-- Counterexample to the literal universal-quantifier reading of Lemma 3: on the $2 \times 1$
ReLU hidden layer $H = [2, 1/2]^\top$ with
$s = 1$, $p = 1/2$, $R = 2$, $H$ is $(1/2)$-row-compressible with magnitude $2$, yet the valid
$1$-row-sparse decomposition $H = 0 + H$ has $\|\mu(E)\|_1 = 5/2 > 2 = R s^{1 - 1/p} / (1/p - 1)$.
-/
theorem noise_bound_universal_counterexample :
    let W0 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)], ![1 / 2]]
    let H : Matrix (Fin 2) (Fin 1) ℝ := twoLayerHidden W0 X
    let Z : Matrix (Fin 2) (Fin 1) ℝ := 0
    let E : Matrix (Fin 2) (Fin 1) ℝ := H
    IsRowCompressible (1 / 2) 2 H ∧
      IsRowSparse 1 Z ∧
      H = Z + E ∧
      (2 : ℝ) * ((1 : ℕ) : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) / (1 / (1 / 2 : ℝ) - 1) <
        vecL1Norm (matrixColSum E) := by
  dsimp only
  set W0 : Matrix (Fin 2) (Fin 2) ℝ := 1
  set X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)], ![1 / 2]]
  set H : Matrix (Fin 2) (Fin 1) ℝ := twoLayerHidden W0 X
  set Z : Matrix (Fin 2) (Fin 1) ℝ := 0
  set E : Matrix (Fin 2) (Fin 1) ℝ := H
  have hcol : matrixColSum H = ![(2 : ℝ), 1 / 2] := by
    ext i
    fin_cases i <;>
      simp [H, W0, X, matrixColSum_apply, twoLayerHidden_apply, NeuralNetwork.relu_def]
  refine ⟨?_, isRowSparse_zero 1, (zero_add H).symm, ?_⟩
  · rw [isRowCompressible_iff, isPowerLawCompressible_iff, hcol]
    refine ⟨by norm_num, fun k hk ↦ ?_⟩
    simp only [Fintype.card_fin] at hk
    interval_cases k
    · have hle : TauCeti.decreasingRearrangement
          (fun j : Fin 2 ↦ |![(2 : ℝ), 1 / 2] j|) 0 ≤ 2 :=
        TauCeti.decreasingRearrangement_le_of_card_le (by norm_num) (s := ∅) (by simp)
          (fun i _ ↦ by fin_cases i <;> norm_num)
      have hrhs : (2 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) = 2 := by norm_num
      linarith
    · have hle : TauCeti.decreasingRearrangement
          (fun j : Fin 2 ↦ |![(2 : ℝ), 1 / 2] j|) 1 ≤ 1 / 2 :=
        TauCeti.decreasingRearrangement_le_of_card_le (by norm_num) (s := {0}) (by simp)
          (fun i hi ↦ by
            fin_cases i
            · exact (hi (Finset.mem_singleton_self 0)).elim
            · norm_num)
      have hrhs : (2 : ℝ) / ((1 + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      linarith
  · have hE : vecL1Norm (matrixColSum E) = 5 / 2 := by
      rw [vecL1Norm_def, Fin.sum_univ_two]
      change |matrixColSum H 0| + |matrixColSum H 1| = 5 / 2
      rw [hcol]
      norm_num
    have hlhs : (2 : ℝ) * ((1 : ℕ) : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) / (1 / (1 / 2 : ℝ) - 1) = 2 := by
      norm_num
    linarith

/-- Explicit negation of the universal-quantifier reading of Lemma 3. -/
theorem not_noise_bound_universal :
    ¬ ∀ (H Z E : Matrix (Fin 2) (Fin 1) ℝ),
        IsRowCompressible (1 / 2) 2 H → IsRowSparse 1 Z → H = Z + E →
          vecL1Norm (matrixColSum E) ≤
            (2 : ℝ) * ((1 : ℕ) : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) / (1 / (1 / 2 : ℝ) - 1) := by
  intro hall
  obtain ⟨hc, hz, hsum, hlt⟩ := noise_bound_universal_counterexample
  have hle := hall _ _ _ hc hz hsum
  linarith

end NoiseBound

/-! ### 2. Theorem 4: Finite-`t`, asymptotic, and `IsBigO` bounds -/

section FinalBound

variable {d_in d_hid d_out B : Type*}

private lemma noise_bound_coeff_mul_eq {s : ℕ} {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hs : 1 ≤ s) :
    (14 + 7 / Real.sqrt s) * (R * (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)) =
      7 * R * ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hrpow : (s : ℝ) ^ (1 - 1 / p) = Real.sqrt s * (s : ℝ) ^ (1 / 2 - 1 / p) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]
    congr 1
    ring
  have h1p : 1 / p - 1 = (1 - p) / p := by
    field_simp [hp0.ne']
  have h1mp : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [hrpow, h1p]
  field_simp [hp0.ne', h1mp, hsqrt_pos.ne']
  ring

/-- Finite-iteration version of Theorem 4: combining Theorem 2
(`iSpaSP_vfrob_bound`) and Lemma 3 (`exists_rowSparse_decomp_noise_bound`) for any $t \in
\mathbb{N}$, $s \ge 1$, and $p \in (0, 1)$. -/
theorem iSpaSP_final_bound_of_t (t : ℕ) {s : ℕ} {p R : ℝ}
    [Fintype d_in] [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    {W0 : Matrix d_hid d_in ℝ} {W1 : Matrix d_out d_hid ℝ} {X : Matrix d_in B ℝ}
    (hs : 1 ≤ s) (hp0 : 0 < p) (hp1 : p < 1)
    (hRIP : SatisfiesRIPAssumption s W1)
    (hcomp : IsRowCompressible p R (twoLayerHidden W0 X)) :
    ‖iSpaSPResidual t s W1 (twoLayerHidden W0 X)‖ ≤
      ‖W1‖ * ((0.444 : ℝ) ^ t * vecL2Norm (matrixColSum (twoLayerHidden W0 X)) +
        7 * R * ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p))) := by
  obtain ⟨Z, E, hZ, hH, hE⟩ := exists_rowSparse_decomp_noise_bound hp0 hp1 hs hcomp
  have hvf := iSpaSP_vfrob_bound t hs hRIP hZ hH
  have hcoeff_nonneg : 0 ≤ 14 + 7 / Real.sqrt s := by positivity
  have hE_mul := mul_le_mul_of_nonneg_left hE hcoeff_nonneg
  rw [noise_bound_coeff_mul_eq hp0 hp1 hs] at hE_mul
  have hinner : (0.444 : ℝ) ^ t * vecL2Norm (matrixColSum (twoLayerHidden W0 X)) +
        (14 + 7 / Real.sqrt s) * vecL1Norm (matrixColSum E) ≤
      (0.444 : ℝ) ^ t * vecL2Norm (matrixColSum (twoLayerHidden W0 X)) +
        7 * R * ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p)) :=
    add_le_add le_rfl hE_mul
  exact hvf.trans (mul_le_mul_of_nonneg_left hinner (norm_nonneg W1))

/-- **Theorem 4**: Under Assumption `\ref{assm:rip}` and
$p$-row-compressibility ($0 < p < 1$) of $H = \sigma(W^{(0)} X)$ with magnitude $R$, for $s \ge 1$
and sufficiently large iteration count $t \ge T_0$,
$$\|V_t\|_F \le 14 \|W^{(1)}\|_F R \cdot \frac{s^{1/2 - 1/p} p (2\sqrt{s} + 1)}{1 - p}.$$ -/
theorem iSpaSP_final_bound {s : ℕ} {p R : ℝ}
    [Fintype d_in] [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    {W0 : Matrix d_hid d_in ℝ} {W1 : Matrix d_out d_hid ℝ} {X : Matrix d_in B ℝ}
    (hs : 1 ≤ s) (hp0 : 0 < p) (hp1 : p < 1)
    (hRIP : SatisfiesRIPAssumption s W1)
    (hcomp : IsRowCompressible p R (twoLayerHidden W0 X)) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      ‖iSpaSPResidual t s W1 (twoLayerHidden W0 X)‖ ≤
        (14 * ‖W1‖ * R) *
          ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p)) := by
  have hR_nonneg : 0 ≤ R := (isRowCompressible_iff.mp hcomp).nonneg
  rcases eq_or_lt_of_le hR_nonneg with rfl | hR_pos
  · refine ⟨0, fun t _ ↦ ?_⟩
    have hzero : matrixColSum (twoLayerHidden W0 X) = 0 :=
      (isRowCompressible_iff.mp hcomp).eq_zero_of_zero
    have hft := iSpaSP_final_bound_of_t t hs hp0 hp1 hRIP hcomp
    rw [hzero, vecL2Norm_zero] at hft
    simpa using hft
  · set C : ℝ := 7 * R * ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p))
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hC_pos : 0 < C := by
      dsimp only [C]
      have hrpow_pos : 0 < (s : ℝ) ^ (1 / 2 - 1 / p) := Real.rpow_pos_of_pos hs_pos _
      have hsqrt_pos : 0 < 2 * Real.sqrt s + 1 := by positivity
      have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
      positivity
    have hlim : Filter.Tendsto
        (fun t : ℕ ↦ (0.444 : ℝ) ^ t * vecL2Norm (matrixColSum (twoLayerHidden W0 X)))
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun t : ℕ ↦ (0.444 : ℝ) ^ t) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.mul_const (vecL2Norm (matrixColSum (twoLayerHidden W0 X)))
    have hev : ∀ᶠ t in Filter.atTop,
        (0.444 : ℝ) ^ t * vecL2Norm (matrixColSum (twoLayerHidden W0 X)) < C :=
      (tendsto_order.1 hlim).2 C hC_pos
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have hft := iSpaSP_final_bound_of_t t hs hp0 hp1 hRIP hcomp
    have hdecay : (0.444 : ℝ) ^ t * vecL2Norm (matrixColSum (twoLayerHidden W0 X)) ≤ C :=
      (hT₀ t ht).le
    have hmul : ‖W1‖ * ((0.444 : ℝ) ^ t * vecL2Norm (matrixColSum (twoLayerHidden W0 X)) + C) ≤
        ‖W1‖ * (C + C) :=
      mul_le_mul_of_nonneg_left (add_le_add hdecay le_rfl) (norm_nonneg W1)
    have halg : ‖W1‖ * (C + C) =
        (14 * ‖W1‖ * R) *
          ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p)) := by
      dsimp only [C]
      ring
    exact hft.trans (hmul.trans_eq halg)

/-- Pure polynomial-in-`s` decay rate from Theorem 4: since
$2\sqrt{s} + 1 \le 3\sqrt{s}$ for $s \ge 1$, $\|V_t\|_F \le \frac{42 \|W^{(1)}\|_F R p}{1 - p}
s^{1 - 1/p}$ for all sufficiently large $t$. -/
theorem iSpaSP_final_bound_poly_rate {s : ℕ} {p R : ℝ}
    [Fintype d_in] [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    {W0 : Matrix d_hid d_in ℝ} {W1 : Matrix d_out d_hid ℝ} {X : Matrix d_in B ℝ}
    (hs : 1 ≤ s) (hp0 : 0 < p) (hp1 : p < 1)
    (hRIP : SatisfiesRIPAssumption s W1)
    (hcomp : IsRowCompressible p R (twoLayerHidden W0 X)) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      ‖iSpaSPResidual t s W1 (twoLayerHidden W0 X)‖ ≤
        (42 * ‖W1‖ * R * p / (1 - p)) * (s : ℝ) ^ (1 - 1 / p) := by
  obtain ⟨T₀, hT₀⟩ := iSpaSP_final_bound hs hp0 hp1 hRIP hcomp
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have hbase := hT₀ t ht
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsqrt_ge1 : 1 ≤ Real.sqrt s := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs_ge1
  have hlin : 2 * Real.sqrt s + 1 ≤ 3 * Real.sqrt s := by linarith
  have hR_nonneg : 0 ≤ R := (isRowCompressible_iff.mp hcomp).nonneg
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hfac_nonneg : 0 ≤ (14 * ‖W1‖ * R) * ((s : ℝ) ^ (1 / 2 - 1 / p) * p / (1 - p)) := by
    have hw : 0 ≤ ‖W1‖ := norm_nonneg W1
    have hrp : 0 ≤ (s : ℝ) ^ (1 / 2 - 1 / p) := Real.rpow_nonneg hs_pos.le _
    positivity
  have hstep : (14 * ‖W1‖ * R) *
        ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p)) ≤
      (14 * ‖W1‖ * R) *
        ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (3 * Real.sqrt s) / (1 - p)) := by
    have hrewrite1 : (14 * ‖W1‖ * R) *
          ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p)) =
        ((14 * ‖W1‖ * R) * ((s : ℝ) ^ (1 / 2 - 1 / p) * p / (1 - p))) *
          (2 * Real.sqrt s + 1) := by ring
    have hrewrite2 : (14 * ‖W1‖ * R) *
          ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (3 * Real.sqrt s) / (1 - p)) =
        ((14 * ‖W1‖ * R) * ((s : ℝ) ^ (1 / 2 - 1 / p) * p / (1 - p))) *
          (3 * Real.sqrt s) := by ring
    rw [hrewrite1, hrewrite2]
    exact mul_le_mul_of_nonneg_left hlin hfac_nonneg
  have hrpow : (s : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt s = (s : ℝ) ^ (1 - 1 / p) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]
    congr 1
    ring
  have halg : (14 * ‖W1‖ * R) *
        ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (3 * Real.sqrt s) / (1 - p)) =
      (42 * ‖W1‖ * R * p / (1 - p)) * (s : ℝ) ^ (1 - 1 / p) := by
    calc (14 * ‖W1‖ * R) * ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (3 * Real.sqrt s) / (1 - p))
      _ = (42 * ‖W1‖ * R * p / (1 - p)) * ((s : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt s) := by ring
      _ = (42 * ‖W1‖ * R * p / (1 - p)) * (s : ℝ) ^ (1 - 1 / p) := by rw [hrpow]
  exact hbase.trans (hstep.trans_eq halg)

/-- Specialization of Theorem 4 to $p = 3/4$:
$\|V_t\|_F = \mathcal{O}(s^{-1/3})$. -/
theorem iSpaSP_final_bound_rate_three_quarters {s : ℕ} {R : ℝ}
    [Fintype d_in] [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    {W0 : Matrix d_hid d_in ℝ} {W1 : Matrix d_out d_hid ℝ} {X : Matrix d_in B ℝ}
    (hs : 1 ≤ s) (hRIP : SatisfiesRIPAssumption s W1)
    (hcomp : IsRowCompressible (3 / 4) R (twoLayerHidden W0 X)) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      ‖iSpaSPResidual t s W1 (twoLayerHidden W0 X)‖ ≤
        (126 * ‖W1‖ * R) * (s : ℝ) ^ (-1 / 3 : ℝ) := by
  obtain ⟨T₀, hT₀⟩ := iSpaSP_final_bound_poly_rate hs (by norm_num) (by norm_num) hRIP hcomp
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have h := hT₀ t ht
  have hcoeff : 42 * ‖W1‖ * R * (3 / 4 : ℝ) / (1 - (3 / 4 : ℝ)) = 126 * ‖W1‖ * R := by ring
  have hexp : (1 : ℝ) - 1 / (3 / 4 : ℝ) = -1 / 3 := by norm_num
  rwa [hcoeff, hexp] at h

/-- Specialization of Theorem 4 to $p = 1/2$:
$\|V_t\|_F = \mathcal{O}(s^{-1})$. -/
theorem iSpaSP_final_bound_rate_one_half {s : ℕ} {R : ℝ}
    [Fintype d_in] [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    {W0 : Matrix d_hid d_in ℝ} {W1 : Matrix d_out d_hid ℝ} {X : Matrix d_in B ℝ}
    (hs : 1 ≤ s) (hRIP : SatisfiesRIPAssumption s W1)
    (hcomp : IsRowCompressible (1 / 2) R (twoLayerHidden W0 X)) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      ‖iSpaSPResidual t s W1 (twoLayerHidden W0 X)‖ ≤
        (42 * ‖W1‖ * R) * (s : ℝ) ^ (-1 : ℝ) := by
  obtain ⟨T₀, hT₀⟩ := iSpaSP_final_bound_poly_rate hs (by norm_num) (by norm_num) hRIP hcomp
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have h := hT₀ t ht
  have hcoeff : 42 * ‖W1‖ * R * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) = 42 * ‖W1‖ * R := by ring
  have hexp : (1 : ℝ) - 1 / (1 / 2 : ℝ) = -1 := by norm_num
  rwa [hcoeff, hexp] at h

/-- Specialization of Theorem 4 to $p = 1/4$:
$\|V_t\|_F = \mathcal{O}(s^{-3})$. -/
theorem iSpaSP_final_bound_rate_one_quarter {s : ℕ} {R : ℝ}
    [Fintype d_in] [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    {W0 : Matrix d_hid d_in ℝ} {W1 : Matrix d_out d_hid ℝ} {X : Matrix d_in B ℝ}
    (hs : 1 ≤ s) (hRIP : SatisfiesRIPAssumption s W1)
    (hcomp : IsRowCompressible (1 / 4) R (twoLayerHidden W0 X)) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      ‖iSpaSPResidual t s W1 (twoLayerHidden W0 X)‖ ≤
        (14 * ‖W1‖ * R) * (s : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨T₀, hT₀⟩ := iSpaSP_final_bound_poly_rate hs (by norm_num) (by norm_num) hRIP hcomp
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have h := hT₀ t ht
  have hcoeff : 42 * ‖W1‖ * R * (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ)) = 14 * ‖W1‖ * R := by ring
  have hexp : (1 : ℝ) - 1 / (1 / 4 : ℝ) = -3 := by norm_num
  rwa [hcoeff, hexp] at h

/-- Asymptotic `Asymptotics.IsBigO` formulation of Theorem 4 along
`Filter.atTop`, retaining `‖W1 s‖` explicitly on the right-hand side so that both RIP (`W1 s`
has `≥ √(9/10) * √(d_hid s)`) and genuine pruning (`s < d_hid s`) remain jointly satisfiable. -/
theorem iSpaSP_final_bound_isBigO
    {d_in d_hid d_out B : ℕ → Type*}
    [∀ s, Fintype (d_in s)] [∀ s, Fintype (d_hid s)]
    [∀ s, Fintype (d_out s)] [∀ s, Fintype (B s)] [∀ s, DecidableEq (d_hid s)]
    {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (W0 : ∀ s, Matrix (d_hid s) (d_in s) ℝ)
    (W1 : ∀ s, Matrix (d_out s) (d_hid s) ℝ)
    (X : ∀ s, Matrix (d_in s) (B s) ℝ)
    (hRIP : ∀ s, 1 ≤ s → SatisfiesRIPAssumption s (W1 s))
    (hcomp : ∀ s, 1 ≤ s → IsRowCompressible p R (twoLayerHidden (W0 s) (X s))) :
    ∃ T₀ : ℕ → ℕ, ∀ t : ℕ → ℕ, (∀ᶠ s in Filter.atTop, T₀ s ≤ t s) →
      (fun s ↦ ‖iSpaSPResidual (t s) s (W1 s) (twoLayerHidden (W0 s) (X s))‖)
        =O[Filter.atTop]
        (fun s : ℕ ↦ ‖W1 s‖ *
          ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p))) := by
  have hT : ∀ s : ℕ, ∃ T : ℕ, 1 ≤ s → ∀ t ≥ T,
      ‖iSpaSPResidual t s (W1 s) (twoLayerHidden (W0 s) (X s))‖ ≤
        (14 * ‖W1 s‖ * R) *
          ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p)) := by
    intro s
    by_cases hs : 1 ≤ s
    · obtain ⟨T, hT⟩ := iSpaSP_final_bound hs hp0 hp1 (hRIP s hs) (hcomp s hs)
      exact ⟨T, fun _ ↦ hT⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose T₀ hT₀ using hT
  refine ⟨T₀, fun t ht ↦ ?_⟩
  refine Asymptotics.IsBigO.of_bound (14 * R) ?_
  filter_upwards [Filter.eventually_ge_atTop 1, ht] with s hs hts
  have hbound := hT₀ s hs (t s) hts
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hrhs_nonneg :
      0 ≤ ‖W1 s‖ * ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p)) := by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hrp : 0 ≤ (s : ℝ) ^ (1 / 2 - 1 / p) := Real.rpow_nonneg hs0 _
    positivity
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  calc ‖iSpaSPResidual (t s) s (W1 s) (twoLayerHidden (W0 s) (X s))‖
    _ ≤ (14 * ‖W1 s‖ * R) *
          ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p)) := hbound
    _ = (14 * R) *
          (‖W1 s‖ * ((s : ℝ) ^ (1 / 2 - 1 / p) * p * (2 * Real.sqrt s + 1) / (1 - p))) := by
        ring

/-- Asymptotic `Asymptotics.IsBigO` polynomial rate `O(‖W1 s‖ * s ^ (1 - 1 / p))` along
`Filter.atTop` without any uniform upper bound on `‖W1 s‖`. -/
theorem iSpaSP_final_bound_poly_isBigO
    {d_in d_hid d_out B : ℕ → Type*}
    [∀ s, Fintype (d_in s)] [∀ s, Fintype (d_hid s)]
    [∀ s, Fintype (d_out s)] [∀ s, Fintype (B s)] [∀ s, DecidableEq (d_hid s)]
    {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (W0 : ∀ s, Matrix (d_hid s) (d_in s) ℝ)
    (W1 : ∀ s, Matrix (d_out s) (d_hid s) ℝ)
    (X : ∀ s, Matrix (d_in s) (B s) ℝ)
    (hRIP : ∀ s, 1 ≤ s → SatisfiesRIPAssumption s (W1 s))
    (hcomp : ∀ s, 1 ≤ s → IsRowCompressible p R (twoLayerHidden (W0 s) (X s))) :
    ∃ T₀ : ℕ → ℕ, ∀ t : ℕ → ℕ, (∀ᶠ s in Filter.atTop, T₀ s ≤ t s) →
      (fun s ↦ ‖iSpaSPResidual (t s) s (W1 s) (twoLayerHidden (W0 s) (X s))‖)
        =O[Filter.atTop] (fun s : ℕ ↦ ‖W1 s‖ * (s : ℝ) ^ (1 - 1 / p)) := by
  have hT : ∀ s : ℕ, ∃ T : ℕ, 1 ≤ s → ∀ t ≥ T,
      ‖iSpaSPResidual t s (W1 s) (twoLayerHidden (W0 s) (X s))‖ ≤
        (42 * ‖W1 s‖ * R * p / (1 - p)) * (s : ℝ) ^ (1 - 1 / p) := by
    intro s
    by_cases hs : 1 ≤ s
    · obtain ⟨T, hT⟩ := iSpaSP_final_bound_poly_rate hs hp0 hp1 (hRIP s hs) (hcomp s hs)
      exact ⟨T, fun _ ↦ hT⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose T₀ hT₀ using hT
  refine ⟨T₀, fun t ht ↦ ?_⟩
  refine Asymptotics.IsBigO.of_bound (42 * R * p / (1 - p)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1, ht] with s hs hts
  have hbound := hT₀ s hs (t s) hts
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hrhs_nonneg : 0 ≤ ‖W1 s‖ * (s : ℝ) ^ (1 - 1 / p) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg s) _)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  calc ‖iSpaSPResidual (t s) s (W1 s) (twoLayerHidden (W0 s) (X s))‖
    _ ≤ (42 * ‖W1 s‖ * R * p / (1 - p)) * (s : ℝ) ^ (1 - 1 / p) := hbound
    _ = (42 * R * p / (1 - p)) * (‖W1 s‖ * (s : ℝ) ^ (1 - 1 / p)) := by ring

/-! ### 3. Joint intended-domain non-vacuity -/

/-- Joint intended-domain non-vacuity for Theorems 2 and 4: a non-degenerate $4$-neuron
two-layer ReLU network (`W0 = I_4`, `W1 = I_4`, `B = Fin 2`, `X ≠ 0`, `s = 2`, `p = 1/2`, `R = 2`)
where `SatisfiesRIPAssumption 2 W1`, `IsRowCompressible (1/2) 2 (twoLayerHidden W0 X)`,
$W^{(1)} \ne 0$, $X \ne 0$, and $H \ne 0$ all hold simultaneously. -/
theorem exists_twoLayer_nondegenerate_compressible_instance :
    ∃ (W0 : Matrix (Fin 4) (Fin 4) ℝ) (W1 : Matrix (Fin 4) (Fin 4) ℝ)
      (X : Matrix (Fin 4) (Fin 2) ℝ),
      SatisfiesRIPAssumption 2 W1 ∧
        IsRowCompressible (1 / 2) 2 (twoLayerHidden W0 X) ∧
        W1 ≠ 0 ∧
        X ≠ 0 ∧
        twoLayerHidden W0 X ≠ 0 := by
  let W0 : Matrix (Fin 4) (Fin 4) ℝ := 1
  let W1 : Matrix (Fin 4) (Fin 4) ℝ := 1
  let X : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of ![![(3 / 2 : ℝ), 1 / 2], ![1 / 4, 1 / 4], ![1 / 9, 1 / 9], ![0, 0]]
  refine ⟨W0, W1, X,
    satisfiesRIPAssumption_of_isOrthonormalCols Matrix.isOrthonormalCols_one 2, ?_, ?_, ?_, ?_⟩
  · have hcol : matrixColSum (twoLayerHidden W0 X) = ![(2 : ℝ), 1 / 2, 2 / 9, 0] := by
      ext i
      fin_cases i <;>
        simp [W0, X, matrixColSum_apply, twoLayerHidden_apply, NeuralNetwork.relu_def] <;>
        norm_num
    rw [isRowCompressible_iff, isPowerLawCompressible_iff, hcol]
    refine ⟨by norm_num, fun k hk ↦ ?_⟩
    simp only [Fintype.card_fin] at hk
    interval_cases k
    · have hle : TauCeti.decreasingRearrangement
          (fun j : Fin 4 ↦ |![(2 : ℝ), 1 / 2, 2 / 9, 0] j|) 0 ≤ 2 :=
        TauCeti.decreasingRearrangement_le_of_card_le (by norm_num) (s := ∅) (by simp)
          (fun i _ ↦ by fin_cases i <;> norm_num)
      have hrhs : (2 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) = 2 := by norm_num
      linarith
    · have hle : TauCeti.decreasingRearrangement
          (fun j : Fin 4 ↦ |![(2 : ℝ), 1 / 2, 2 / 9, 0] j|) 1 ≤ 1 / 2 :=
        TauCeti.decreasingRearrangement_le_of_card_le (by norm_num) (s := {0}) (by simp)
          (fun i hi ↦ by
            fin_cases i
            · exact (hi (Finset.mem_singleton_self 0)).elim
            all_goals norm_num)
      have hrhs : (2 : ℝ) / ((1 + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      linarith
    · have hle : TauCeti.decreasingRearrangement
          (fun j : Fin 4 ↦ |![(2 : ℝ), 1 / 2, 2 / 9, 0] j|) 2 ≤ 2 / 9 :=
        TauCeti.decreasingRearrangement_le_of_card_le (by norm_num) (s := {0, 1}) (by decide)
          (fun i hi ↦ by
            fin_cases i <;> simp at hi <;> norm_num)
      have hrhs : (2 : ℝ) / ((2 + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) = 2 / 9 := by norm_num
      linarith
    · have hle : TauCeti.decreasingRearrangement
          (fun j : Fin 4 ↦ |![(2 : ℝ), 1 / 2, 2 / 9, 0] j|) 3 ≤ 0 :=
        TauCeti.decreasingRearrangement_le_of_card_le (by norm_num) (s := {0, 1, 2}) (by decide)
          (fun i hi ↦ by
            fin_cases i <;> simp at hi
            norm_num)
      have hrhs : (2 : ℝ) / ((3 + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) = 1 / 8 := by norm_num
      linarith
  · intro h0
    have h1 : W1 0 0 = (0 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 := congrFun (congrFun h0 0) 0
    simp [W1] at h1
  · intro h0
    have h1 : X 0 0 = (0 : Matrix (Fin 4) (Fin 2) ℝ) 0 0 := congrFun (congrFun h0 0) 0
    norm_num [X] at h1
  · intro h0
    have h1 : twoLayerHidden W0 X 0 0 = (0 : Matrix (Fin 4) (Fin 2) ℝ) 0 0 :=
      congrFun (congrFun h0 0) 0
    simp [W0, X, twoLayerHidden_apply, NeuralNetwork.relu_def] at h1
    norm_num at h1

/-- Joint intended-domain non-vacuity for `iSpaSP_final_bound_isBigO` and
`iSpaSP_final_bound_poly_isBigO`: exhibits a growing-width two-layer ReLU pruning family
with `d_hid s = Fin (2 * s + 1)` (so `s < Fintype.card (d_hid s)` for every `s ≥ 1`),
uniformly satisfying `SatisfiesRIPAssumption s (W1 s)`, `IsRowCompressible (1/2) 1`, and
strictly nonzero residual `iSpaSPResidual t s (W1 s) (twoLayerHidden (W0 s) (X s)) ≠ 0` at every
iteration `t`. -/
theorem exists_twoLayer_pruning_family_instance :
    ∃ (W0 : ∀ s, Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ)
      (W1 : ∀ s, Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ)
      (X : ∀ s, Matrix (Fin (2 * s + 1)) (Fin 1) ℝ),
      (∀ s, 1 ≤ s → s < Fintype.card (Fin (2 * s + 1))) ∧
      (∀ s, 1 ≤ s → SatisfiesRIPAssumption s (W1 s)) ∧
      (∀ s, 1 ≤ s → IsRowCompressible (1 / 2) 1 (twoLayerHidden (W0 s) (X s))) ∧
      (∀ s, 1 ≤ s → ∀ t : ℕ,
        iSpaSPResidual t s (W1 s) (twoLayerHidden (W0 s) (X s)) ≠ 0) := by
  let W0 : ∀ s, Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ := fun _ ↦ 1
  let W1 : ∀ s, Matrix (Fin (2 * s + 1)) (Fin (2 * s + 1)) ℝ := fun _ ↦ 1
  let X : ∀ s, Matrix (Fin (2 * s + 1)) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun i _ ↦ ((i.1 + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have hX_nonneg : ∀ s i j, 0 ≤ X s i j :=
    fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hH_eq : ∀ s, twoLayerHidden (W0 s) (X s) = X s := by
    intro s
    rw [twoLayerHidden_def]
    dsimp only [W0]
    rw [Matrix.one_mul]
    ext i j
    rw [reluMatrix_apply, NeuralNetwork.relu_eq_self_of_nonneg (hX_nonneg s i j)]
  have hcol : ∀ s i, matrixColSum (X s) i = ((i.1 + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    intro s i
    simp [X, matrixColSum_apply]
  refine ⟨W0, W1, X, fun s hs ↦ ?_,
    fun s _ ↦ satisfiesRIPAssumption_of_isOrthonormalCols Matrix.isOrthonormalCols_one s,
    fun s _ ↦ ?_, fun s hs t h0 ↦ ?_⟩
  · simp only [Fintype.card_fin]
    omega
  · rw [hH_eq s, isRowCompressible_iff, isPowerLawCompressible_iff]
    refine ⟨zero_le_one, fun k _ ↦ ?_⟩
    let S : Finset (Fin (2 * s + 1)) := Finset.univ.filter fun j ↦ j.1 < k
    have hS_card : S.card ≤ k := by
      have hinj : S.card ≤ (Finset.range k).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin (2 * s + 1) ↦ j.1) ?_ ?_
        · intro j hj
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S] at hj
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj)
        · intro a _ b _ hab
          exact Fin.ext hab
      simpa only [Finset.card_range] using hinj
    refine TauCeti.decreasingRearrangement_le_of_card_le (by positivity) hS_card fun i hi ↦ ?_
    have hki : k ≤ i.1 := by
      by_contra hlt
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_of_not_ge hlt⟩)
    rw [hcol s i, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ hki
    have hpow : ((i.1 + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hk_pos hk_le (by norm_num)
    refine hpow.trans_eq ?_
    rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_neg hk_pos.le, one_div]
  · let A : Finset (Fin (2 * s + 1)) :=
      iSpaSPActiveSet t s (W1 s) (twoLayerHidden (W0 s) (X s))
    have hcard : A.card < (Finset.univ : Finset (Fin (2 * s + 1))).card := by
      have hle := card_iSpaSPActiveSet_le t s (W1 s) (twoLayerHidden (W0 s) (X s))
      simp only [Finset.card_univ, Fintype.card_fin]
      exact hle.trans_lt (by omega)
    have hne : A ≠ Finset.univ := fun heq ↦ by
      rw [heq] at hcard
      exact lt_irrefl _ hcard
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (2 * s + 1), i₀ ∉ A := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_univ_iff_forall.mpr h)
    have hzero := congr_fun (congr_fun h0 i₀) 0
    rw [iSpaSPResidual_eq_mul_sub_rowMask] at hzero
    change (W1 s * (twoLayerHidden (W0 s) (X s) -
      rowMask (iSpaSPActiveSet t s (W1 s) (twoLayerHidden (W0 s) (X s)))
        (twoLayerHidden (W0 s) (X s)))) i₀ 0 = 0 at hzero
    dsimp only [W1] at hzero
    rw [Matrix.one_mul, Matrix.sub_apply, rowMask_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hi₀ h).elim), sub_zero, hH_eq s] at hzero
    have hpos : (0 : ℝ) < X s i₀ 0 := Real.rpow_pos_of_pos (by positivity) _
    exact hpos.ne' hzero

end FinalBound

end Papers.arxiv_2112_04905
