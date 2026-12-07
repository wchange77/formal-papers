module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javier A. Lemus, Benjamin Herrmann,
"Multi-objective SINDy for parameterized model discovery from single transient trajectory data",
arXiv:2405.08771 (v1), https://arxiv.org/abs/2405.08771v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_08771.Benchmarks
public import Papers.arxiv_2405_08771.MultiObjective
public import Papers.arxiv_2405_08771.OscillatorLorenz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Full-Degree Monomial Benchmark Libraries, Hard-Constraint Counterexample, and Non-Identifiability

Formalization under standard Lean axioms of the complete total-degree-bounded multivariate
state-parameter monomial candidate libraries (`D = 5, 4, 3, 4`), exact sparse benchmark
factorizations, noiseless overdetermined hard-constraint counterexample, and single-transient /
attractor-only non-identifiability vs. combined recovery theorems from Lemus and Herrmann,
*Multi-objective SINDy for parameterized model discovery from single transient trajectory data*
(`arXiv:2405.08771v1`, `manuscript_arxiv.tex`).

## Main declarations

- `stateParamMonomial`, `monomialTotalDeg`, `MonomialDegLe`, `fullMonomialLibrary`,
  `existsUnique_monomialDegLe_of_deg_le`, `card_monomialDegLe_saddleNode`,
  `card_monomialDegLe_hopf`, `mkMonomial`, `monomialCoeffTerm`, `sparseMonomialCoeff`,
  `entryZeroNorm_sparseMonomialCoeff`.
- `saddleNodeTrueCoeff`, `entryZeroNorm_saddleNodeTrueCoeff`,
  `saddleNode_libraryMatrix_mul_trueCoeff`, `hopfTrueCoeff`, `entryZeroNorm_hopfTrueCoeff`,
  `hopf_libraryMatrix_mul_trueCoeff`, `stuartLandauTrueCoeff`,
  `entryZeroNorm_stuartLandauTrueCoeff`, `stuartLandau_libraryMatrix_mul_trueCoeff`,
  `lorenzTrueCoeff`, `entryZeroNorm_lorenzTrueCoeff`, `lorenz_libraryMatrix_mul_trueCoeff`,
  `lorenz4DTrueCoeff`, `lorenz4DSubspaceCoeff`, `lorenz4D_libraryMatrix_mul_trueCoeff`.
- `saddleNodeActiveSet`, `SaddleNodeInactiveIdx`, `card_saddleNodeInactiveIdx`,
  `saddleNodeSparsityConstraint`, `saddleNodeCounterexampleStates`,
  `saddleNodeCounterexampleParams`, `saddleNodeCounterexample_is_stable_equilibrium`,
  `saddleNode_overdetermined_hard_constraint_counterexample`,
  `exists_saddleNode_overdetermined_hard_constraint_counterexample`.
- `saddleNodeParamBlindCoeff`, `single_transient_param_nonidentifiable`,
  `fixedPoint_attractor_only_zero_strict_min`, `saddleNode_equilibria_zero_beats_true`,
  `hopfLinearCenterCoeff`, `entryZeroNorm_hopfLinearCenterCoeff`,
  `hopf_attractor_only_linear_center_beats_true`, `hopf_fullMonomialLibrary_attractor_syzygy`,
  `lorenz4D_subspace_attractor_collapse`, `lorenz4D_transient_plus_attractor_identifies`.

## Source correspondence

Formalizes `manuscript_arxiv.tex` (`arXiv:2405.08771v1`):
- Sections 2.2 & 3.2 (lines 163–168, 204–208): noiseless overdetermined hard-constraint
  counterexample on `saddleNodeField` in the full 21-monomial degree-$\le 5$ library ($d = 21$,
  $p = 18$ inactive-monomial constraints, $n d - p = 3$ active coefficients, $r = 4$ equilibria).
- Section 5 intro (`\label{sec:results}`, line 365) and Section 5.1 (lines 387–408): complete
  multivariate state-parameter monomial candidate libraries of total degrees $\le 5, 4, 3, 4$,
  sparsity-pattern recovery, Hopf attractor syzygy on `MonomialDegLe 2 4`, and single-transient /
  attractor-only non-identifiability vs. combined recovery.

## Formalization Notes

Provides the noiseless saddle-node counterexample for Section 2.2 / 3.2 hard-constraint solvability;
see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_08771

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Full total-degree-bounded state-parameter monomial libraries -/

section FullMonomialLibraries

private lemma frobenius_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ r : m, ∑ c : n, (M r c) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma entry_sq_le_frobenius_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (r : m) (c : n) : (M r c) ^ 2 ≤ ‖M‖ ^ 2 := by
  rw [frobenius_sq_eq_sum]
  exact (Finset.single_le_sum (f := fun k : n ↦ (M r k) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ c)).trans
    (Finset.single_le_sum (f := fun j : m ↦ ∑ k : n, (M j k) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))

/-- Multivariate state-parameter monomial $\bigl(\prod_{i=0}^{n-1} x_i^{e_i}\bigr)\mu^{e_\mu}$. -/
@[expose] def stateParamMonomial {n : ℕ} (e : Fin n → ℕ) (eμ : ℕ) (x : Fin n → ℝ) (μ : ℝ) : ℝ :=
  (∏ i : Fin n, x i ^ e i) * μ ^ eμ

lemma stateParamMonomial_def {n : ℕ} (e : Fin n → ℕ) (eμ : ℕ) :
    stateParamMonomial e eμ = fun x μ ↦ (∏ i : Fin n, x i ^ e i) * μ ^ eμ := rfl
@[simp, grind =] lemma stateParamMonomial_apply {n : ℕ} (e : Fin n → ℕ) (eμ : ℕ)
    (x : Fin n → ℝ) (μ : ℝ) :
    stateParamMonomial e eμ x μ = (∏ i : Fin n, x i ^ e i) * μ ^ eμ := rfl

/-- Total degree $\bigl(\sum_{i=0}^{n-1} e_i\bigr) + e_\mu$ of a state-parameter monomial. -/
@[expose] def monomialTotalDeg {n : ℕ} (e : Fin n → ℕ) (eμ : ℕ) : ℕ := (∑ i : Fin n, e i) + eμ

lemma monomialTotalDeg_def {n : ℕ} (e : Fin n → ℕ) (eμ : ℕ) :
    monomialTotalDeg e eμ = (∑ i : Fin n, e i) + eμ := rfl
@[simp, grind =] lemma monomialTotalDeg_apply {n : ℕ} (e : Fin n → ℕ) (eμ : ℕ) :
    monomialTotalDeg e eμ = (∑ i : Fin n, e i) + eμ := rfl

/-- Finite index carrier of all state-parameter monomials in $n$ state variables and parameter $\mu$
of total degree at most $D$. -/
abbrev MonomialDegLe (n D : ℕ) : Type :=
  {p : (Fin n → Fin (D + 1)) × Fin (D + 1) //
    monomialTotalDeg (fun i ↦ (p.1 i : ℕ)) (p.2 : ℕ) ≤ D}

/-- Complete multivariate state-parameter monomial candidate library of total degree at most $D$. -/
@[expose] def fullMonomialLibrary (n D : ℕ) (m : MonomialDegLe n D) (x : Fin n → ℝ) (μ : ℝ) : ℝ :=
  stateParamMonomial (fun i ↦ (m.1.1 i : ℕ)) (m.1.2 : ℕ) x μ

lemma fullMonomialLibrary_def (n D : ℕ) (m : MonomialDegLe n D) :
    fullMonomialLibrary n D m = stateParamMonomial (fun i ↦ (m.1.1 i : ℕ)) (m.1.2 : ℕ) := rfl
@[simp, grind =] lemma fullMonomialLibrary_apply (n D : ℕ) (m : MonomialDegLe n D)
    (x : Fin n → ℝ) (μ : ℝ) :
    fullMonomialLibrary n D m x μ =
      (∏ i : Fin n, x i ^ (m.1.1 i : ℕ)) * μ ^ (m.1.2 : ℕ) := rfl

/-- Bijective completeness of `MonomialDegLe n D`: every exponent pair `(e, eμ)` in
$\mathbb{N}^n \times \mathbb{N}$ of total degree `monomialTotalDeg e eμ ≤ D` corresponds to a
unique index `m : MonomialDegLe n D`, and `fullMonomialLibrary n D m` equals
`stateParamMonomial e eμ`. -/
theorem existsUnique_monomialDegLe_of_deg_le {n D : ℕ} {e : Fin n → ℕ} {eμ : ℕ}
    (hdeg : monomialTotalDeg e eμ ≤ D) :
    ∃! m : MonomialDegLe n D,
      (∀ i : Fin n, (m.1.1 i : ℕ) = e i) ∧ (m.1.2 : ℕ) = eμ ∧
        ∀ (x : Fin n → ℝ) (μ : ℝ), fullMonomialLibrary n D m x μ = stateParamMonomial e eμ x μ := by
  have he_lt : ∀ i : Fin n, e i < D + 1 := fun i ↦ by
    have hle : e i ≤ ∑ j : Fin n, e j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [monomialTotalDeg_apply] at hdeg; omega
  have heμ_lt : eμ < D + 1 := by rw [monomialTotalDeg_apply] at hdeg; omega
  let m₀ : MonomialDegLe n D := ⟨(fun i ↦ ⟨e i, he_lt i⟩, ⟨eμ, heμ_lt⟩), by simpa using hdeg⟩
  refine ⟨m₀, ⟨fun _ ↦ rfl, rfl, fun _ _ ↦ rfl⟩, fun m ⟨hm1, hm2, _⟩ ↦ ?_⟩
  apply Subtype.ext; apply Prod.ext
  · funext i; exact Fin.ext (hm1 i)
  · exact Fin.ext hm2

/-- Exact candidate count $\binom{5 + 2}{2} = 21$ of the degree-$\le 5$ saddle-node library
`MonomialDegLe 1 5`. -/
theorem card_monomialDegLe_saddleNode : Fintype.card (MonomialDegLe 1 5) = 21 := by decide

/-- Exact candidate count $\binom{4 + 3}{3} = 35$ of the degree-$\le 4$ Hopf library
`MonomialDegLe 2 4`. -/
theorem card_monomialDegLe_hopf : Fintype.card (MonomialDegLe 2 4) = 35 := by decide

/-- Constructor for an element of `MonomialDegLe n D` from bounded exponents. -/
@[expose] def mkMonomial {n D : ℕ} (e : Fin n → Fin (D + 1)) (eμ : Fin (D + 1))
    (h : monomialTotalDeg (fun i ↦ (e i : ℕ)) (eμ : ℕ) ≤ D) : MonomialDegLe n D :=
  ⟨(e, eμ), h⟩

@[simp, grind =] lemma mkMonomial_coe {n D : ℕ} (e : Fin n → Fin (D + 1)) (eμ : Fin (D + 1))
    (h : monomialTotalDeg (fun i ↦ (e i : ℕ)) (eμ : ℕ) ≤ D) :
    (mkMonomial e eμ h : (Fin n → Fin (D + 1)) × Fin (D + 1)) = (e, eμ) := rfl

lemma fullMonomialLibrary_mkMonomial {n D : ℕ}
    (e : Fin n → Fin (D + 1)) (eμ : Fin (D + 1))
    (h : monomialTotalDeg (fun i ↦ (e i : ℕ)) (eμ : ℕ) ≤ D) (x : Fin n → ℝ) (μ : ℝ) :
    fullMonomialLibrary n D (mkMonomial e eμ h) x μ =
      (∏ i : Fin n, x i ^ (e i : ℕ)) * μ ^ (eμ : ℕ) := rfl

/-- Single-entry coefficient matrix in `Matrix (MonomialDegLe n D) (Fin n) ℝ` placing scalar `c` at
row `m₀` and state equation `i₀`. -/
@[expose] def monomialCoeffTerm {n D : ℕ} (m₀ : MonomialDegLe n D) (i₀ : Fin n) (c : ℝ) :
    Matrix (MonomialDegLe n D) (Fin n) ℝ :=
  Matrix.of fun m i ↦ if m = m₀ ∧ i = i₀ then c else 0

@[simp, grind =] lemma monomialCoeffTerm_apply {n D : ℕ} (m₀ : MonomialDegLe n D) (i₀ : Fin n)
    (c : ℝ) (m : MonomialDegLe n D) (i : Fin n) :
    monomialCoeffTerm m₀ i₀ c m i = if m = m₀ ∧ i = i₀ then c else 0 := rfl

/-- Sparse coefficient matrix in `Matrix (MonomialDegLe n D) (Fin n) ℝ` assembled from a finite
table of active `(monomial, equation, weight)` triples. -/
@[expose] def sparseMonomialCoeff {n D K : ℕ} (terms : Fin K → (MonomialDegLe n D × Fin n) × ℝ) :
    Matrix (MonomialDegLe n D) (Fin n) ℝ :=
  ∑ k : Fin K, monomialCoeffTerm (terms k).1.1 (terms k).1.2 (terms k).2

@[simp, grind =] lemma sparseMonomialCoeff_apply {n D K : ℕ}
    (terms : Fin K → (MonomialDegLe n D × Fin n) × ℝ) (m : MonomialDegLe n D) (i : Fin n) :
    sparseMonomialCoeff terms m i =
      ∑ k : Fin K, if m = (terms k).1.1 ∧ i = (terms k).1.2 then (terms k).2 else 0 := by
  simp [sparseMonomialCoeff, Matrix.sum_apply]

private lemma libraryMatrix_mul_monomialCoeffTerm {M : Type*} {n D : ℕ}
    (x : M → Fin n → ℝ) (μ : M → ℝ) (m₀ : MonomialDegLe n D) (i₀ : Fin n) (c : ℝ)
    (j : M) (i : Fin n) :
    (libraryMatrix (fullMonomialLibrary n D) x μ * monomialCoeffTerm m₀ i₀ c) j i =
      if i = i₀ then fullMonomialLibrary n D m₀ (x j) (μ j) * c else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi]

private lemma libraryMatrix_mul_sparseMonomialCoeff_apply {M : Type*} {n D K : ℕ}
    (x : M → Fin n → ℝ) (μ : M → ℝ) (terms : Fin K → (MonomialDegLe n D × Fin n) × ℝ)
    (j : M) (i : Fin n) :
    (libraryMatrix (fullMonomialLibrary n D) x μ * sparseMonomialCoeff terms) j i =
      ∑ k : Fin K, if i = (terms k).1.2 then
        fullMonomialLibrary n D (terms k).1.1 (x j) (μ j) * (terms k).2 else 0 := by
  rw [sparseMonomialCoeff, Matrix.mul_sum]
  simp only [Matrix.sum_apply, libraryMatrix_mul_monomialCoeffTerm]

private lemma sparseMonomialCoeff_apply_at {n D K : ℕ}
    {terms : Fin K → (MonomialDegLe n D × Fin n) × ℝ}
    (hinj : Function.Injective fun k : Fin K ↦ (terms k).1) (k : Fin K) :
    sparseMonomialCoeff terms (terms k).1.1 (terms k).1.2 = (terms k).2 := by
  rw [sparseMonomialCoeff]
  simp only [Matrix.sum_apply, monomialCoeffTerm_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    have hne : (terms k).1 ≠ (terms b).1 := fun h ↦ hb (hinj h).symm
    split_ifs with h
    · exact False.elim (hne (Prod.ext h.1 h.2))
    · rfl
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Exact `Matrix.entryZeroNorm` count of `sparseMonomialCoeff terms` whenever the `(monomial, col)`
positions are pairwise distinct and all listed weights are nonzero. -/
theorem entryZeroNorm_sparseMonomialCoeff {n D K : ℕ}
    {terms : Fin K → (MonomialDegLe n D × Fin n) × ℝ}
    (hinj : Function.Injective fun k : Fin K ↦ (terms k).1)
    (hnez : ∀ k : Fin K, (terms k).2 ≠ 0) :
    (sparseMonomialCoeff terms).entryZeroNorm = K := by
  have hset : {p : MonomialDegLe n D × Fin n |
      sparseMonomialCoeff terms p.1 p.2 ≠ 0}.toFinite.toFinset =
      Finset.univ.image (fun k : Fin K ↦ (terms k).1) := by
    ext ⟨m, i⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      apply hne
      rw [sparseMonomialCoeff]
      simp only [Matrix.sum_apply, monomialCoeffTerm_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with h
      · exact False.elim (hnot k (Prod.ext h.1.symm h.2.symm))
      · rfl
    · rintro ⟨k, hk⟩
      have hm : m = (terms k).1.1 := (congrArg Prod.fst hk).symm
      have hi : i = (terms k).1.2 := (congrArg Prod.snd hk).symm
      rw [hm, hi, sparseMonomialCoeff_apply_at hinj k]
      exact hnez k
  rw [Matrix.entryZeroNorm_def, hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]

end FullMonomialLibraries

/-! ### 2. Exact sparse representations of the four benchmark systems in `fullMonomialLibrary` -/

section BenchmarkRepresentations

private lemma sum_fin3 (f : Fin 3 → ℝ) : (∑ k : Fin 3, f k) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma sum_fin7 (f : Fin 7 → ℝ) :
    (∑ k : Fin 7, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  iterate 3 rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_four]; rfl

private lemma sum_fin20 (f : Fin 20 → ℝ) :
    (∑ k : Fin 20, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
  iterate 12 rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_eight]; rfl

-- Saddle-node (n = 1, D = 5): 1, x, μ, x^3
private def snMonConst : MonomialDegLe 1 5 := mkMonomial ![0] 0 (by decide)
private def snMonX : MonomialDegLe 1 5 := mkMonomial ![1] 0 (by decide)
private def snMonMu : MonomialDegLe 1 5 := mkMonomial ![0] 1 (by decide)
private def snMonX3 : MonomialDegLe 1 5 := mkMonomial ![3] 0 (by decide)

private def saddleNodeTerms : Fin 3 → (MonomialDegLe 1 5 × Fin 1) × ℝ :=
  ![((snMonX, 0), 1), ((snMonMu, 0), 1), ((snMonX3, 0), -1)]

/-- Sparse ground-truth coefficient matrix $\Xi_{\mathrm{true}} \in \mathbb{R}^{21 \times 1}$ of
`saddleNodeField` ($\dot{x} = \mu + x - x^3$) in the full degree-$\le 5$ library
`fullMonomialLibrary 1 5`. -/
def saddleNodeTrueCoeff : Matrix (MonomialDegLe 1 5) (Fin 1) ℝ :=
  sparseMonomialCoeff saddleNodeTerms

/-- Exact $\ell_0$ support count $\|\Xi_{\mathrm{true}}\|_0 = 3$ of `saddleNodeTrueCoeff`. -/
@[simp] theorem entryZeroNorm_saddleNodeTrueCoeff : saddleNodeTrueCoeff.entryZeroNorm = 3 := by
  refine entryZeroNorm_sparseMonomialCoeff (List.nodup_ofFn.mp (by decide)) fun k ↦ ?_
  fin_cases k <;> norm_num [saddleNodeTerms]

/-- Exact matrix factorization $\Theta \Xi_{\mathrm{true}} = \dot{X}$ for `saddleNodeField` in the
full 21-monomial degree-$\le 5$ library `fullMonomialLibrary 1 5`. -/
theorem saddleNode_libraryMatrix_mul_trueCoeff {M : Type*}
    (x xdot : M → Fin 1 → ℝ) (μ : M → ℝ)
    (hxdot : ∀ j : M, xdot j 0 = saddleNodeField (μ j) (x j 0)) :
    libraryMatrix (fullMonomialLibrary 1 5) x μ * saddleNodeTrueCoeff = derivMatrix xdot := by
  ext j i; fin_cases i
  rw [Fin.mk_zero, derivMatrix_apply, hxdot j, saddleNodeField_apply, saddleNodeTrueCoeff,
    libraryMatrix_mul_sparseMonomialCoeff_apply, sum_fin3]
  simp [saddleNodeTerms, snMonX, snMonMu, snMonX3]; ring

-- Hopf normal form (n = 2, D = 4)
private def hopfMonX : MonomialDegLe 2 4 := mkMonomial ![1, 0] 0 (by decide)
private def hopfMonY : MonomialDegLe 2 4 := mkMonomial ![0, 1] 0 (by decide)
private def hopfMonXMu : MonomialDegLe 2 4 := mkMonomial ![1, 0] 1 (by decide)
private def hopfMonYMu : MonomialDegLe 2 4 := mkMonomial ![0, 1] 1 (by decide)
private def hopfMonX3 : MonomialDegLe 2 4 := mkMonomial ![3, 0] 0 (by decide)
private def hopfMonXY2 : MonomialDegLe 2 4 := mkMonomial ![1, 2] 0 (by decide)
private def hopfMonX2Y : MonomialDegLe 2 4 := mkMonomial ![2, 1] 0 (by decide)
private def hopfMonY3 : MonomialDegLe 2 4 := mkMonomial ![0, 3] 0 (by decide)

private def hopfTerms : Fin 8 → (MonomialDegLe 2 4 × Fin 2) × ℝ :=
  ![((hopfMonY, 0), -1), ((hopfMonXMu, 0), 1), ((hopfMonX3, 0), -1), ((hopfMonXY2, 0), -1),
    ((hopfMonX, 1), 1), ((hopfMonYMu, 1), 1), ((hopfMonX2Y, 1), -1), ((hopfMonY3, 1), -1)]

/-- Sparse ground-truth coefficient matrix $\Xi_{\mathrm{true}} \in \mathbb{R}^{35 \times 2}$ of
`hopfField` in the full degree-$\le 4$ library `fullMonomialLibrary 2 4`. -/
def hopfTrueCoeff : Matrix (MonomialDegLe 2 4) (Fin 2) ℝ :=
  sparseMonomialCoeff hopfTerms

/-- Exact $\ell_0$ support count $\|\Xi_{\mathrm{true}}\|_0 = 8$ of `hopfTrueCoeff`. -/
@[simp] theorem entryZeroNorm_hopfTrueCoeff : hopfTrueCoeff.entryZeroNorm = 8 := by
  refine entryZeroNorm_sparseMonomialCoeff (List.nodup_ofFn.mp (by decide)) fun k ↦ ?_
  fin_cases k <;> norm_num [hopfTerms]

/-- Exact matrix factorization $\Theta \Xi_{\mathrm{true}} = \dot{X}$ for `hopfField` in the full
35-monomial degree-$\le 4$ library `fullMonomialLibrary 2 4`. -/
theorem hopf_libraryMatrix_mul_trueCoeff {M : Type*}
    (x xdot : M → Fin 2 → ℝ) (μ : M → ℝ)
    (hxdot : ∀ j : M, xdot j = hopfField (μ j) (x j)) :
    libraryMatrix (fullMonomialLibrary 2 4) x μ * hopfTrueCoeff = derivMatrix xdot := by
  ext j i
  rw [derivMatrix_apply, hxdot j, hopfTrueCoeff, libraryMatrix_mul_sparseMonomialCoeff_apply,
    Fin.sum_univ_eight]
  fin_cases i <;>
    simp [hopfTerms, hopfMonX, hopfMonY, hopfMonXMu, hopfMonYMu, hopfMonX3, hopfMonXY2,
      hopfMonX2Y, hopfMonY3, Fin.prod_univ_two] <;> ring

-- Coupled Stuart-Landau oscillators (n = 4, D = 3)
private def slMon0 : MonomialDegLe 4 3 := mkMonomial ![1, 0, 0, 0] 0 (by decide)
private def slMon1 : MonomialDegLe 4 3 := mkMonomial ![0, 1, 0, 0] 0 (by decide)
private def slMon2 : MonomialDegLe 4 3 := mkMonomial ![0, 0, 1, 0] 0 (by decide)
private def slMon3 : MonomialDegLe 4 3 := mkMonomial ![0, 0, 0, 1] 0 (by decide)
private def slMon4 : MonomialDegLe 4 3 := mkMonomial ![3, 0, 0, 0] 0 (by decide)
private def slMon5 : MonomialDegLe 4 3 := mkMonomial ![1, 2, 0, 0] 0 (by decide)
private def slMon6 : MonomialDegLe 4 3 := mkMonomial ![2, 1, 0, 0] 0 (by decide)
private def slMon7 : MonomialDegLe 4 3 := mkMonomial ![0, 3, 0, 0] 0 (by decide)
private def slMon8 : MonomialDegLe 4 3 := mkMonomial ![0, 0, 3, 0] 0 (by decide)
private def slMon9 : MonomialDegLe 4 3 := mkMonomial ![0, 0, 1, 2] 0 (by decide)
private def slMon10 : MonomialDegLe 4 3 := mkMonomial ![0, 0, 2, 1] 0 (by decide)
private def slMon11 : MonomialDegLe 4 3 := mkMonomial ![0, 0, 0, 3] 0 (by decide)
private def slMon12 : MonomialDegLe 4 3 := mkMonomial ![1, 0, 1, 0] 1 (by decide)
private def slMon13 : MonomialDegLe 4 3 := mkMonomial ![0, 1, 0, 1] 1 (by decide)
private def slMon14 : MonomialDegLe 4 3 := mkMonomial ![1, 0, 0, 1] 1 (by decide)
private def slMon15 : MonomialDegLe 4 3 := mkMonomial ![0, 1, 1, 0] 1 (by decide)

private def stuartLandauTerms (R₁ R₂ ω₁ ω₂ : ℝ) :
    Fin 20 → (MonomialDegLe 4 3 × Fin 4) × ℝ :=
  ![((slMon0, 0), R₁ ^ 2), ((slMon1, 0), -ω₁), ((slMon4, 0), -1), ((slMon5, 0), -1),
    ((slMon12, 0), 1), ((slMon13, 0), 1),
    ((slMon0, 1), ω₁), ((slMon1, 1), R₁ ^ 2), ((slMon6, 1), -1), ((slMon7, 1), -1),
    ((slMon14, 1), 1), ((slMon15, 1), -1),
    ((slMon2, 2), R₂ ^ 2), ((slMon3, 2), -ω₂), ((slMon8, 2), -1), ((slMon9, 2), -1),
    ((slMon2, 3), ω₂), ((slMon3, 3), R₂ ^ 2), ((slMon10, 3), -1), ((slMon11, 3), -1)]

/-- Sparse ground-truth coefficient matrix $\Xi_{\mathrm{true}} \in \mathbb{R}^{56 \times 4}$ of
`stuartLandauField` in the full degree-$\le 3$ library `fullMonomialLibrary 4 3`. -/
def stuartLandauTrueCoeff (R₁ R₂ ω₁ ω₂ : ℝ) : Matrix (MonomialDegLe 4 3) (Fin 4) ℝ :=
  sparseMonomialCoeff (stuartLandauTerms R₁ R₂ ω₁ ω₂)

/-- Whenever $R_1, R_2, \omega_1, \omega_2 \ne 0$,
`(stuartLandauTrueCoeff R₁ R₂ ω₁ ω₂).entryZeroNorm = 20`. -/
theorem entryZeroNorm_stuartLandauTrueCoeff {R₁ R₂ ω₁ ω₂ : ℝ}
    (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0) (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) :
    (stuartLandauTrueCoeff R₁ R₂ ω₁ ω₂).entryZeroNorm = 20 := by
  let code : MonomialDegLe 4 3 × Fin 4 → ℕ := fun p ↦
    (((((p.1.1.1 0 : ℕ) * 4 + p.1.1.1 1) * 4 + p.1.1.1 2) * 4 + p.1.1.1 3) * 4 + p.1.1.2) * 4 +
      p.2
  let keys : Fin 20 → MonomialDegLe 4 3 × Fin 4 :=
    ![(slMon0, 0), (slMon1, 0), (slMon4, 0), (slMon5, 0), (slMon12, 0), (slMon13, 0),
      (slMon0, 1), (slMon1, 1), (slMon6, 1), (slMon7, 1), (slMon14, 1), (slMon15, 1),
      (slMon2, 2), (slMon3, 2), (slMon8, 2), (slMon9, 2),
      (slMon2, 3), (slMon3, 3), (slMon10, 3), (slMon11, 3)]
  have hcode_inj : Function.Injective (code ∘ keys) := List.nodup_ofFn.mp (by decide)
  have heq_fst : (fun k : Fin 20 ↦ (stuartLandauTerms R₁ R₂ ω₁ ω₂ k).1) = keys := by
    funext k; fin_cases k <;> rfl
  rw [stuartLandauTrueCoeff]
  refine entryZeroNorm_sparseMonomialCoeff (heq_fst ▸ hcode_inj.of_comp) fun k ↦ ?_
  fin_cases k <;> simp [stuartLandauTerms, hR₁, hR₂, hω₁, hω₂]

/-- Exact matrix factorization $\Theta \Xi_{\mathrm{true}} = \dot{X}$ for `stuartLandauField` in
the full degree-$\le 3$ library `fullMonomialLibrary 4 3`. -/
theorem stuartLandau_libraryMatrix_mul_trueCoeff {M : Type*} (R₁ R₂ ω₁ ω₂ : ℝ)
    (x xdot : M → Fin 4 → ℝ) (μ : M → ℝ)
    (hxdot : ∀ j : M, xdot j = stuartLandauField R₁ R₂ ω₁ ω₂ (μ j) (x j)) :
    libraryMatrix (fullMonomialLibrary 4 3) x μ * stuartLandauTrueCoeff R₁ R₂ ω₁ ω₂ =
      derivMatrix xdot := by
  ext j i
  rw [derivMatrix_apply, hxdot j, stuartLandauTrueCoeff,
    libraryMatrix_mul_sparseMonomialCoeff_apply, sum_fin20]
  fin_cases i <;>
    simp [stuartLandauTerms, slMon0, slMon1, slMon2, slMon3, slMon4, slMon5, slMon6, slMon7,
      slMon8, slMon9, slMon10, slMon11, slMon12, slMon13, slMon14, slMon15, Fin.prod_univ_four] <;>
    ring

-- Lorenz system (n = 3, D = 4)
private def lorMonX : MonomialDegLe 3 4 := mkMonomial ![1, 0, 0] 0 (by decide)
private def lorMonY : MonomialDegLe 3 4 := mkMonomial ![0, 1, 0] 0 (by decide)
private def lorMonZ : MonomialDegLe 3 4 := mkMonomial ![0, 0, 1] 0 (by decide)
private def lorMonXMu : MonomialDegLe 3 4 := mkMonomial ![1, 0, 0] 1 (by decide)
private def lorMonXY : MonomialDegLe 3 4 := mkMonomial ![1, 1, 0] 0 (by decide)
private def lorMonXZ : MonomialDegLe 3 4 := mkMonomial ![1, 0, 1] 0 (by decide)

private def lorenzTerms (σ β : ℝ) : Fin 7 → (MonomialDegLe 3 4 × Fin 3) × ℝ :=
  ![((lorMonX, 0), -σ), ((lorMonY, 0), σ),
    ((lorMonY, 1), -1), ((lorMonXMu, 1), 1), ((lorMonXZ, 1), -1),
    ((lorMonZ, 2), -β), ((lorMonXY, 2), 1)]

/-- Sparse ground-truth coefficient matrix $\Xi_{\mathrm{true}}(\sigma, \beta) \in
\mathbb{R}^{70 \times 3}$ of `lorenzField` in the full degree-$\le 4$ library
`fullMonomialLibrary 3 4`. -/
def lorenzTrueCoeff (σ β : ℝ) : Matrix (MonomialDegLe 3 4) (Fin 3) ℝ :=
  sparseMonomialCoeff (lorenzTerms σ β)

/-- Whenever $\sigma \ne 0$ and $\beta \ne 0$, `(lorenzTrueCoeff σ β).entryZeroNorm = 7`. -/
theorem entryZeroNorm_lorenzTrueCoeff {σ β : ℝ} (hσ : σ ≠ 0) (hβ : β ≠ 0) :
    (lorenzTrueCoeff σ β).entryZeroNorm = 7 := by
  let code : MonomialDegLe 3 4 × Fin 3 → ℕ := fun p ↦
    ((((p.1.1.1 0 : ℕ) * 5 + p.1.1.1 1) * 5 + p.1.1.1 2) * 5 + p.1.1.2) * 3 + p.2
  let keys : Fin 7 → MonomialDegLe 3 4 × Fin 3 :=
    ![(lorMonX, 0), (lorMonY, 0), (lorMonY, 1), (lorMonXMu, 1), (lorMonXZ, 1),
      (lorMonZ, 2), (lorMonXY, 2)]
  have hcode_inj : Function.Injective (code ∘ keys) := List.nodup_ofFn.mp (by decide)
  have heq_fst : (fun k : Fin 7 ↦ (lorenzTerms σ β k).1) = keys := by
    funext k; fin_cases k <;> rfl
  rw [lorenzTrueCoeff]
  refine entryZeroNorm_sparseMonomialCoeff (heq_fst ▸ hcode_inj.of_comp) fun k ↦ ?_
  fin_cases k <;> simp [lorenzTerms, hσ, hβ]

/-- Exact matrix factorization $\Theta \Xi_{\mathrm{true}}(\sigma, \beta) = \dot{X}$ for
`lorenzField` in the full degree-$\le 4$ library `fullMonomialLibrary 3 4`. -/
theorem lorenz_libraryMatrix_mul_trueCoeff {M : Type*} (σ β : ℝ)
    (x xdot : M → Fin 3 → ℝ) (μ : M → ℝ)
    (hxdot : ∀ j : M, xdot j = lorenzField σ β (μ j) (x j)) :
    libraryMatrix (fullMonomialLibrary 3 4) x μ * lorenzTrueCoeff σ β = derivMatrix xdot := by
  ext j i
  rw [derivMatrix_apply, hxdot j, lorenzTrueCoeff, libraryMatrix_mul_sparseMonomialCoeff_apply,
    sum_fin7]
  fin_cases i <;>
    simp [lorenzTerms, lorMonX, lorMonY, lorMonZ, lorMonXMu, lorMonXY, lorMonXZ,
      Fin.prod_univ_three] <;> ring

-- Augmented 4D Lorenz system (n = 4, D = 4)
private def lor4MonX : MonomialDegLe 4 4 := mkMonomial ![1, 0, 0, 0] 0 (by decide)
private def lor4MonY : MonomialDegLe 4 4 := mkMonomial ![0, 1, 0, 0] 0 (by decide)
private def lor4MonZ : MonomialDegLe 4 4 := mkMonomial ![0, 0, 1, 0] 0 (by decide)
private def lor4MonW : MonomialDegLe 4 4 := mkMonomial ![0, 0, 0, 1] 0 (by decide)
private def lor4MonXMu : MonomialDegLe 4 4 := mkMonomial ![1, 0, 0, 0] 1 (by decide)
private def lor4MonXY : MonomialDegLe 4 4 := mkMonomial ![1, 1, 0, 0] 0 (by decide)
private def lor4MonXZ : MonomialDegLe 4 4 := mkMonomial ![1, 0, 1, 0] 0 (by decide)

private def lorenz4DSubspaceTerms (σ β : ℝ) : Fin 7 → (MonomialDegLe 4 4 × Fin 4) × ℝ :=
  ![((lor4MonX, 0), -σ), ((lor4MonY, 0), σ),
    ((lor4MonY, 1), -1), ((lor4MonXMu, 1), 1), ((lor4MonXZ, 1), -1),
    ((lor4MonZ, 2), -β), ((lor4MonXY, 2), 1)]

/-- Subspace-collapsed coefficient matrix $\Xi_{\mathrm{sub}}(\sigma, \beta)$ of `lorenz4DField` in
`fullMonomialLibrary 4 4`, omitting the off-attractor decay term $\dot{x}_3 = -x_3$. -/
def lorenz4DSubspaceCoeff (σ β : ℝ) : Matrix (MonomialDegLe 4 4) (Fin 4) ℝ :=
  sparseMonomialCoeff (lorenz4DSubspaceTerms σ β)

/-- Sparse ground-truth coefficient matrix $\Xi_{\mathrm{true}}(\sigma, \beta)$ of `lorenz4DField`
in the full degree-$\le 4$ library `fullMonomialLibrary 4 4`. -/
def lorenz4DTrueCoeff (σ β : ℝ) : Matrix (MonomialDegLe 4 4) (Fin 4) ℝ :=
  lorenz4DSubspaceCoeff σ β + monomialCoeffTerm lor4MonW 3 (-1)

/-- Exact matrix factorization $\Theta \Xi_{\mathrm{true}}(\sigma, \beta) = \dot{X}$ for
`lorenz4DField` in `fullMonomialLibrary 4 4`. -/
theorem lorenz4D_libraryMatrix_mul_trueCoeff {M : Type*} (σ β : ℝ)
    (x xdot : M → Fin 4 → ℝ) (μ : M → ℝ)
    (hxdot : ∀ j : M, xdot j = lorenz4DField σ β (μ j) (x j)) :
    libraryMatrix (fullMonomialLibrary 4 4) x μ * lorenz4DTrueCoeff σ β = derivMatrix xdot := by
  ext j i
  rw [derivMatrix_apply, hxdot j, lorenz4DTrueCoeff, Matrix.mul_add, Matrix.add_apply,
    lorenz4DSubspaceCoeff, libraryMatrix_mul_sparseMonomialCoeff_apply,
    libraryMatrix_mul_monomialCoeffTerm, sum_fin7]
  fin_cases i <;>
    simp [lorenz4DSubspaceTerms, lor4MonX, lor4MonY, lor4MonZ, lor4MonW, lor4MonXMu, lor4MonXY,
      lor4MonXZ, Fin.prod_univ_four] <;> ring

end BenchmarkRepresentations

/-! ### 3. Noiseless saddle-node overdetermined hard-constraint counterexample -/

section HardConstraintCounterexample

private lemma mulVec_apply_sum {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (v : n → ℝ) (i : m) :
    (M *ᵥ v) i = ∑ j : n, M i j * v j := rfl

/-- Three-element active monomial set $\{x_0, \mu, x_0^3\} \subset \mathrm{MonomialDegLe}\,1\,5$ of
`saddleNodeField`. -/
def saddleNodeActiveSet : Finset (MonomialDegLe 1 5) := {snMonX, snMonMu, snMonX3}

/-- Index type of the $p = 18$ inactive monomials in `MonomialDegLe 1 5` outside
`saddleNodeActiveSet`. -/
abbrev SaddleNodeInactiveIdx : Type := {m : MonomialDegLe 1 5 // m ∉ saddleNodeActiveSet}

/-- Exact constraint count $p = 18$ (`n * d - p = 21 - 18 = 3` active coefficients) of
`SaddleNodeInactiveIdx`. -/
theorem card_saddleNodeInactiveIdx : Fintype.card SaddleNodeInactiveIdx = 18 := by decide

/-- Sparsity-constraint matrix $C \in \mathbb{R}^{18 \times (1 \times 21)}$ enforcing
$\xi_{(0, m)} = 0$ on all $18$ inactive monomials $m \notin \mathrm{saddleNodeActiveSet}$. -/
def saddleNodeSparsityConstraint :
    Matrix SaddleNodeInactiveIdx (Fin 1 × MonomialDegLe 1 5) ℝ :=
  Matrix.of fun m q ↦ if q = (0, m.1) then 1 else 0

/-- Four distinct outer-branch equilibrium states $x_j \in \{-2, -1, 1, 2\}$ of
`saddleNodeField`. -/
def saddleNodeCounterexampleStates (j : Fin 4) : Fin 1 → ℝ :=
  if j = 0 then ![-2] else if j = 1 then ![-1] else if j = 2 then ![1] else ![2]

/-- Parameter values $\mu_j = x_j^3 - x_j \in \{-6, 0, 0, 6\}$ pairing with
`saddleNodeCounterexampleStates` to form exact equilibria of `saddleNodeField`. -/
def saddleNodeCounterexampleParams (j : Fin 4) : ℝ :=
  if j = 0 then -6 else if j = 1 then 0 else if j = 2 then 0 else 6

/-- The four sample pairs `(saddleNodeCounterexampleStates j, saddleNodeCounterexampleParams j)`
have pairwise distinct states and are strictly linearly stable equilibria ($1 - 3 x_j^2 < 0$) of
`saddleNodeField`. -/
theorem saddleNodeCounterexample_is_stable_equilibrium :
    Function.Injective saddleNodeCounterexampleStates ∧
      (∀ j : Fin 4, saddleNodeField (saddleNodeCounterexampleParams j)
        (saddleNodeCounterexampleStates j 0) = 0) ∧
      ∀ j : Fin 4, 1 - 3 * (saddleNodeCounterexampleStates j 0) ^ 2 < 0 := by
  refine ⟨fun j₁ j₂ h ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h0 := congrFun h 0
    fin_cases j₁ <;> fin_cases j₂ <;>
      first | rfl | norm_num [saddleNodeCounterexampleStates] at h0
  · fin_cases j <;>
      norm_num [saddleNodeField_apply, saddleNodeCounterexampleStates,
        saddleNodeCounterexampleParams]
  · fin_cases j <;> norm_num [saddleNodeCounterexampleStates]

private lemma sum_on_saddleNodeActiveSet {f : MonomialDegLe 1 5 → ℝ}
    (hzero : ∀ m ∉ saddleNodeActiveSet, f m = 0) :
    (∑ m : MonomialDegLe 1 5, f m) = f snMonX + f snMonMu + f snMonX3 := by
  rw [← Finset.sum_subset (Finset.subset_univ saddleNodeActiveSet) (fun m _ hm ↦ hzero m hm)]
  have hne1 : snMonX ≠ snMonMu := by decide
  have hne2 : snMonX ≠ snMonX3 := by decide
  have hne3 : snMonMu ≠ snMonX3 := by decide
  simp [saddleNodeActiveSet, hne1, hne2, hne3, add_assoc]

private lemma saddleNodeTrueCoeff_apply_inactive {m : MonomialDegLe 1 5}
    (hm : m ∉ saddleNodeActiveSet) : saddleNodeTrueCoeff m 0 = 0 := by
  simp only [saddleNodeActiveSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  rw [saddleNodeTrueCoeff, sparseMonomialCoeff_apply, sum_fin3]
  simp [saddleNodeTerms, hm.1, hm.2.1, hm.2.2]

private lemma saddleNodeTrueCoeff_snMonX : saddleNodeTrueCoeff snMonX 0 = 1 := by
  have h12 : snMonX ≠ snMonMu := by decide
  have h13 : snMonX ≠ snMonX3 := by decide
  rw [saddleNodeTrueCoeff, sparseMonomialCoeff_apply, sum_fin3]
  simp [saddleNodeTerms, h12, h13]

private lemma saddleNodeTrueCoeff_snMonMu : saddleNodeTrueCoeff snMonMu 0 = 1 := by
  have h21 : snMonMu ≠ snMonX := by decide
  have h23 : snMonMu ≠ snMonX3 := by decide
  rw [saddleNodeTrueCoeff, sparseMonomialCoeff_apply, sum_fin3]
  simp [saddleNodeTerms, h21, h23]

private lemma saddleNodeTrueCoeff_snMonX3 : saddleNodeTrueCoeff snMonX3 0 = -1 := by
  have h31 : snMonX3 ≠ snMonX := by decide
  have h32 : snMonX3 ≠ snMonMu := by decide
  rw [saddleNodeTrueCoeff, sparseMonomialCoeff_apply, sum_fin3]
  simp [saddleNodeTerms, h31, h32]

private lemma eq_mul_trueCoeff_of_combinedConstraint_eq_zero
    {u : Fin 1 × MonomialDegLe 1 5 → ℝ}
    (hu : combinedConstraint
      (libraryMatrix (fullMonomialLibrary 1 5) saddleNodeCounterexampleStates
        saddleNodeCounterexampleParams)
      saddleNodeSparsityConstraint *ᵥ u = 0) :
    ∀ m : MonomialDegLe 1 5, u (0, m) = u (0, snMonX) * saddleNodeTrueCoeff m 0 := by
  have hsplit := (combinedConstraint_mulVec_eq_iff
    (libraryMatrix (fullMonomialLibrary 1 5) saddleNodeCounterexampleStates
      saddleNodeCounterexampleParams)
    saddleNodeSparsityConstraint (0 : Fin 1 × Fin 4 → ℝ)
    (0 : SaddleNodeInactiveIdx → ℝ) u).mp (by simpa using hu)
  have hinact : ∀ m ∉ saddleNodeActiveSet, u (0, m) = 0 := fun m hm ↦ by
    have hr := congrFun hsplit.2 ⟨m, hm⟩
    rw [mulVec_apply_sum, Finset.sum_eq_single ((0 : Fin 1), m)] at hr
    · simpa [saddleNodeSparsityConstraint] using hr
    · intro q _ hq; simp [saddleNodeSparsityConstraint, hq]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hrow_eval : ∀ r : Fin 4,
      saddleNodeCounterexampleStates r 0 * u (0, snMonX) +
        saddleNodeCounterexampleParams r * u (0, snMonMu) +
        saddleNodeCounterexampleStates r 0 ^ 3 * u (0, snMonX3) = 0 := fun r ↦ by
    have hr := congrFun hsplit.1 (0, r)
    rw [Pi.zero_apply, mulVec_apply_sum, Fintype.sum_prod_type, Fin.sum_univ_one] at hr
    rw [sum_on_saddleNodeActiveSet (fun m hm ↦ by simp [hinact m hm])] at hr
    simpa [blockDiagLibrary_apply, libraryMatrix_apply, snMonX, snMonMu, snMonX3] using hr
  have hr1 := hrow_eval 1
  have hr0 := hrow_eval 0
  simp only [saddleNodeCounterexampleStates, saddleNodeCounterexampleParams, Fin.isValue,
    ↓reduceIte, one_ne_zero, Matrix.cons_val_zero] at hr1 hr0
  have hmu : u (0, snMonMu) = u (0, snMonX) := by linarith
  have hx3 : u (0, snMonX3) = -u (0, snMonX) := by linarith
  intro m
  by_cases hm : m ∈ saddleNodeActiveSet
  · simp only [saddleNodeActiveSet, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · rw [saddleNodeTrueCoeff_snMonX, mul_one]
    · rw [hmu, saddleNodeTrueCoeff_snMonMu, mul_one]
    · rw [hx3, saddleNodeTrueCoeff_snMonX3]; ring
  · rw [hinact m hm, saddleNodeTrueCoeff_apply_inactive hm, mul_zero]

/-- Overdetermined noiseless hard-constraint counterexample on `saddleNodeField` in the full
21-monomial degree-$\le 5$ library `MonomialDegLe 1 5`: with $n = 1$, $d = 21$, $p = 18$ sparsity
constraints zeroing the inactive monomials ($n d - p = 3$ active coefficients), and $r = 4$
distinct stable equilibria, $n r = 4 > 3 = n d - p$ (`combinedConstraint Θatt C` is $22 \times 21$
with linearly dependent rows), yet for any noiseless transient dataset with at least one
off-equilibrium sample, `saddleNodeTrueCoeff.vec` is the unique primal `IsConstrainedLS` minimizer,
while a perturbed attractor velocity vector renders the hard constraints infeasible. -/
theorem saddleNode_overdetermined_hard_constraint_counterexample {m : ℕ}
    (xtr xtrdot : Fin m → Fin 1 → ℝ) (μtr : Fin m → ℝ)
    (hxtr : ∀ j : Fin m, xtrdot j 0 = saddleNodeField (μtr j) (xtr j 0))
    (hneq : ∃ j₀ : Fin m, saddleNodeField (μtr j₀) (xtr j₀ 0) ≠ 0) :
    let Θtr := libraryMatrix (fullMonomialLibrary 1 5) xtr μtr
    let Θatt := libraryMatrix (fullMonomialLibrary 1 5)
      saddleNodeCounterexampleStates saddleNodeCounterexampleParams
    let C := saddleNodeSparsityConstraint
    ¬ (Fintype.card (Fin 1) * Fintype.card (Fin 4) ≤
        Fintype.card (Fin 1) * Fintype.card (MonomialDegLe 1 5) -
          Fintype.card SaddleNodeInactiveIdx) ∧
      ¬ Function.Injective (combinedConstraint Θatt C)ᵀ.mulVec ∧
      Function.Injective (Matrix.fromRows (blockDiagLibrary (n := Fin 1) Θtr)
        (combinedConstraint Θatt C)).mulVec ∧
      IsConstrainedLS (blockDiagLibrary (n := Fin 1) Θtr) (derivMatrix xtrdot).vec
        (combinedConstraint Θatt C) (Sum.elim 0 0) saddleNodeTrueCoeff.vec ∧
      (∃! ξ : Fin 1 × MonomialDegLe 1 5 → ℝ,
        IsConstrainedLS (blockDiagLibrary (n := Fin 1) Θtr) (derivMatrix xtrdot).vec
          (combinedConstraint Θatt C) (Sum.elim 0 0) ξ) ∧
      ∃ xattdot' : Fin 1 × Fin 4 → ℝ,
        ¬ ∃ ξ : Fin 1 × MonomialDegLe 1 5 → ℝ,
          combinedConstraint Θatt C *ᵥ ξ = Sum.elim xattdot' 0 := by
  dsimp only
  let Θtr := libraryMatrix (fullMonomialLibrary 1 5) xtr μtr
  let Θatt := libraryMatrix (fullMonomialLibrary 1 5)
    saddleNodeCounterexampleStates saddleNodeCounterexampleParams
  let C := saddleNodeSparsityConstraint
  have hdim : ¬ (Fintype.card (Fin 1) * Fintype.card (Fin 4) ≤
      Fintype.card (Fin 1) * Fintype.card (MonomialDegLe 1 5) -
        Fintype.card SaddleNodeInactiveIdx) := by
    rw [Fintype.card_fin, Fintype.card_fin, card_monomialDegLe_saddleNode,
      card_saddleNodeInactiveIdx]
    decide
  obtain ⟨j₀, hj₀⟩ := hneq
  have hker_zero : ∀ u : Fin 1 × MonomialDegLe 1 5 → ℝ,
      blockDiagLibrary (n := Fin 1) Θtr *ᵥ u = 0 → combinedConstraint Θatt C *ᵥ u = 0 → u = 0 := by
    intro u hAu hCu
    have hmul := eq_mul_trueCoeff_of_combinedConstraint_eq_zero hCu
    have htr_j₀ := congrFun hAu (0, j₀)
    rw [Pi.zero_apply, mulVec_apply_sum, Fintype.sum_prod_type, Fin.sum_univ_one] at htr_j₀
    rw [sum_on_saddleNodeActiveSet (fun k hk ↦ by
      rw [hmul k, saddleNodeTrueCoeff_apply_inactive hk, mul_zero, mul_zero])] at htr_j₀
    rw [hmul snMonMu, hmul snMonX3, saddleNodeTrueCoeff_snMonMu,
      saddleNodeTrueCoeff_snMonX3] at htr_j₀
    have hprod : u (0, snMonX) * saddleNodeField (μtr j₀) (xtr j₀ 0) = 0 := by
      have hlin : xtr j₀ 0 * u (0, snMonX) + μtr j₀ * u (0, snMonX) +
          xtr j₀ 0 ^ 3 * (u (0, snMonX) * -1) = 0 := by
        simpa [Θtr, snMonX, snMonMu, snMonX3] using htr_j₀
      rw [saddleNodeField_apply]
      linear_combination hlin
    have huX : u (0, snMonX) = 0 := (mul_eq_zero.mp hprod).resolve_right hj₀
    ext ⟨i, k⟩; fin_cases i; rw [Fin.mk_zero, hmul k, huX, zero_mul]; rfl
  have hstack_inj : Function.Injective
      (Matrix.fromRows (blockDiagLibrary (n := Fin 1) Θtr)
        (combinedConstraint Θatt C)).mulVec := fun ξ₁ ξ₂ h ↦ by
    have hsub : Matrix.fromRows (blockDiagLibrary (n := Fin 1) Θtr)
        (combinedConstraint Θatt C) *ᵥ (ξ₁ - ξ₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    exact sub_eq_zero.mp (hker_zero (ξ₁ - ξ₂)
      (by ext p; simpa [Matrix.fromRows_mulVec] using congrFun hsub (Sum.inl p))
      (by ext p; simpa [Matrix.fromRows_mulVec] using congrFun hsub (Sum.inr p)))
  have hv_tr : blockDiagLibrary (n := Fin 1) Θtr *ᵥ saddleNodeTrueCoeff.vec =
      (derivMatrix xtrdot).vec := by
    rw [blockDiagLibrary_mulVec_vec, saddleNode_libraryMatrix_mul_trueCoeff xtr xtrdot μtr hxtr]
  have hv_att : blockDiagLibrary (n := Fin 1) Θatt *ᵥ saddleNodeTrueCoeff.vec = 0 := by
    rw [blockDiagLibrary_mulVec_vec,
      saddleNode_libraryMatrix_mul_trueCoeff saddleNodeCounterexampleStates 0
        saddleNodeCounterexampleParams
        (fun j ↦ (saddleNodeCounterexample_is_stable_equilibrium.2.1 j).symm)]
    ext ⟨i, j⟩; rfl
  have hv_C : C *ᵥ saddleNodeTrueCoeff.vec = 0 := by
    ext ⟨k, hk⟩
    rw [Pi.zero_apply, mulVec_apply_sum, Finset.sum_eq_single ((0 : Fin 1), k)]
    · simp [C, saddleNodeSparsityConstraint, Matrix.vec, saddleNodeTrueCoeff_apply_inactive hk]
    · intro q _ hq; simp [C, saddleNodeSparsityConstraint, hq]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hv_feas : combinedConstraint Θatt C *ᵥ saddleNodeTrueCoeff.vec =
      Sum.elim (0 : Fin 1 × Fin 4 → ℝ) (0 : SaddleNodeInactiveIdx → ℝ) :=
    (combinedConstraint_mulVec_eq_iff Θatt C
      (0 : Fin 1 × Fin 4 → ℝ) (0 : SaddleNodeInactiveIdx → ℝ)
      saddleNodeTrueCoeff.vec).mpr ⟨hv_att, hv_C⟩
  have hv_ls : IsConstrainedLS (blockDiagLibrary (n := Fin 1) Θtr) (derivMatrix xtrdot).vec
      (combinedConstraint Θatt C) (Sum.elim 0 0) saddleNodeTrueCoeff.vec := by
    rw [isConstrainedLS_iff]; refine ⟨hv_feas, fun η _ ↦ ?_⟩; rw [hv_tr, sub_self]; simp
  refine ⟨hdim, fun hinj ↦ hdim (hard_constraint_card_bound Θatt C hinj), hstack_inj, hv_ls,
    ⟨saddleNodeTrueCoeff.vec, hv_ls, fun ξ hξ ↦ ?_⟩, ?_⟩
  · dsimp only at hξ; rw [isConstrainedLS_iff] at hξ
    have hle := hξ.2 saddleNodeTrueCoeff.vec hv_feas
    dsimp only [Θtr] at hv_tr
    rw [hv_tr, sub_self, WithLp.toLp_zero, norm_zero] at hle
    have hnorm0 : ‖WithLp.toLp 2 (blockDiagLibrary (n := Fin 1) Θtr *ᵥ ξ -
        (derivMatrix xtrdot).vec)‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hAξ : blockDiagLibrary (n := Fin 1) Θtr *ᵥ ξ = (derivMatrix xtrdot).vec :=
      sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0))
    exact sub_eq_zero.mp (hker_zero (ξ - saddleNodeTrueCoeff.vec)
      (by rw [Matrix.mulVec_sub, hAξ, hv_tr, sub_self])
      (by rw [Matrix.mulVec_sub, hξ.1, hv_feas, sub_self]))
  · refine ⟨fun p ↦ if p = (0, 2) then 1 else 0, fun ⟨ξ, hξ⟩ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := (combinedConstraint_mulVec_eq_iff Θatt C _
      (0 : SaddleNodeInactiveIdx → ℝ) ξ).mp hξ
    have hinact : ∀ k ∉ saddleNodeActiveSet, ξ (0, k) = 0 := fun k hk ↦ by
      have hr := congrFun h2 ⟨k, hk⟩
      rw [Pi.zero_apply, mulVec_apply_sum, Finset.sum_eq_single ((0 : Fin 1), k)] at hr
      · simpa [C, saddleNodeSparsityConstraint] using hr
      · intro q _ hq; simp [C, saddleNodeSparsityConstraint, hq]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hr1 := congrFun h1 (0, 1)
    have hr2 := congrFun h1 (0, 2)
    rw [mulVec_apply_sum, Fintype.sum_prod_type, Fin.sum_univ_one,
      sum_on_saddleNodeActiveSet (fun k hk ↦ by simp [hinact k hk])] at hr1 hr2
    simp [Θatt, blockDiagLibrary_apply, libraryMatrix_apply, snMonX, snMonMu, snMonX3,
      saddleNodeCounterexampleStates, saddleNodeCounterexampleParams] at hr1 hr2
    linarith

/-- Self-contained instantiation of `saddleNode_overdetermined_hard_constraint_counterexample` at
the non-equilibrium transient sample $(x_{\mathrm{tr}}, \mu_{\mathrm{tr}}) = (0, 1)$. -/
theorem exists_saddleNode_overdetermined_hard_constraint_counterexample :
    ∃ (Θtr : Matrix (Fin 1) (MonomialDegLe 1 5) ℝ) (Xtrdot : Matrix (Fin 1) (Fin 1) ℝ)
      (Θatt : Matrix (Fin 4) (MonomialDegLe 1 5) ℝ)
      (C : Matrix SaddleNodeInactiveIdx (Fin 1 × MonomialDegLe 1 5) ℝ),
      ¬ Function.Injective (combinedConstraint Θatt C)ᵀ.mulVec ∧
        (∃! ξ : Fin 1 × MonomialDegLe 1 5 → ℝ,
          IsConstrainedLS (blockDiagLibrary (n := Fin 1) Θtr)
            Xtrdot.vec (combinedConstraint Θatt C) (Sum.elim 0 0) ξ) ∧
        ¬ ∀ (b : Fin 1 × Fin 1 → ℝ) (d : (Fin 1 × Fin 4) ⊕ SaddleNodeInactiveIdx → ℝ),
          ∃! ξ : Fin 1 × MonomialDegLe 1 5 → ℝ,
            IsConstrainedLS (blockDiagLibrary (n := Fin 1) Θtr) b
              (combinedConstraint Θatt C) d ξ := by
  have hmain := saddleNode_overdetermined_hard_constraint_counterexample ![![(0 : ℝ)]]
    ![![(1 : ℝ)]] ![(1 : ℝ)] (fun j ↦ by fin_cases j; simp [saddleNodeField_apply])
    ⟨0, by simp [saddleNodeField_apply]⟩
  refine ⟨_, derivMatrix ![![(1 : ℝ)]], _, saddleNodeSparsityConstraint,
    hmain.2.1, hmain.2.2.2.2.1, fun hall ↦ ?_⟩
  obtain ⟨xattdot', hno⟩ := hmain.2.2.2.2.2
  obtain ⟨ξ, hξ, _⟩ := hall (derivMatrix ![![(1 : ℝ)]]).vec (Sum.elim xattdot' 0)
  exact hno ⟨ξ, (isConstrainedLS_iff.mp hξ).1⟩

end HardConstraintCounterexample

/-! ### 4. Single-transient and attractor-only non-identifiability vs. combined recovery -/

section NonIdentifiabilityAndCollapse

private lemma sindyL0Objective_of_mul_eq {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    {Xdot : Matrix m n ℝ} {Θ : Matrix m d ℝ} {Ξ : Matrix d n ℝ} (h : Θ * Ξ = Xdot) (lam : ℝ) :
    sindyL0Objective Xdot Θ lam Ξ = lam * (Ξ.entryZeroNorm : ℝ) := by
  rw [sindyL0Objective_def, h, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]

private lemma error_pos_and_not_sameSparsity {d n : Type*} [Fintype d] [Fintype n]
    {Ξ Ξtrue : Matrix d n ℝ} (j : d) (i : n) (h0 : Ξ j i = 0) (ht : Ξtrue j i ≠ 0) :
    0 < modelCoeffError Ξ Ξtrue ∧ ¬ SameSparsityPattern Ξ Ξtrue := by
  have htrue_ne : Ξtrue ≠ 0 := fun hz ↦ ht (by simpa using congrFun (congrFun hz j) i)
  have hne : Ξ ≠ Ξtrue := fun heq ↦ ht (by rw [← heq, h0])
  exact ⟨(modelCoeffError_pos_iff htrue_ne).mpr hne,
    fun hsp ↦ ((sameSparsityPattern_iff.mp hsp j i).mpr ht) h0⟩

/-- Parameter-blind coefficient matrix in `MonomialDegLe 1 5` representing the constant-parameter
dynamics $\dot{x} = \mu_0 \cdot 1 + x - x^3$ along a single trajectory at $\mu = \mu_0$. -/
def saddleNodeParamBlindCoeff (μ0 : ℝ) : Matrix (MonomialDegLe 1 5) (Fin 1) ℝ :=
  sparseMonomialCoeff ![((snMonConst, 0), μ0), ((snMonX, 0), 1), ((snMonX3, 0), -1)]

private lemma entryZeroNorm_saddleNodeParamBlindCoeff_le (μ0 : ℝ) :
    (saddleNodeParamBlindCoeff μ0).entryZeroNorm ≤ 3 := by
  let S : Finset (MonomialDegLe 1 5 × Fin 1) := {(snMonConst, 0), (snMonX, 0), (snMonX3, 0)}
  have hcard : S.card = 3 := by decide
  rw [Matrix.entryZeroNorm_def, ← hcard]
  refine Finset.card_le_card fun ⟨m, i⟩ hp ↦ ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
  fin_cases i
  by_contra hnot
  apply hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
  have h1 : m ≠ snMonConst := fun h ↦ hnot.1 ⟨h, rfl⟩
  have h2 : m ≠ snMonX := fun h ↦ hnot.2.1 ⟨h, rfl⟩
  have h3 : m ≠ snMonX3 := fun h ↦ hnot.2.2 ⟨h, rfl⟩
  rw [saddleNodeParamBlindCoeff, sparseMonomialCoeff_apply, sum_fin3]
  simp [h1, h2, h3]

private lemma entryZeroNorm_saddleNodeParamBlindCoeff_zero :
    (saddleNodeParamBlindCoeff 0).entryZeroNorm = 2 := by
  have heq : saddleNodeParamBlindCoeff 0 =
      sparseMonomialCoeff ![((snMonX, 0), 1), ((snMonX3, 0), -1)] := by
    ext m i; fin_cases i
    rw [saddleNodeParamBlindCoeff, sparseMonomialCoeff_apply, sparseMonomialCoeff_apply,
      sum_fin3, Fin.sum_univ_two]
    simp
  rw [heq]
  refine entryZeroNorm_sparseMonomialCoeff (List.nodup_ofFn.mp (by decide)) fun k ↦ ?_
  fin_cases k <;> norm_num

/-- Single-transient parameter non-identifiability on `saddleNodeField` in the full 21-monomial
degree-$\le 5$ library: along any constant-$\mu_0$ trajectory,
`libraryMatrix (fullMonomialLibrary 1 5) x (fun _ ↦ μ0)` is column-rank-deficient, and
`saddleNodeParamBlindCoeff μ0` achieves zero transient loss, positive `modelCoeffError`, wrong
sparsity pattern, and `sindyL0Objective` no larger than `saddleNodeTrueCoeff` for $\lambda \ge 0$
(strictly smaller when $\mu_0 = 0$ and $\lambda > 0$). -/
theorem single_transient_param_nonidentifiable {M : Type*} [Fintype M]
    (x xtrdot : M → Fin 1 → ℝ) (μ0 : ℝ)
    (hxtr : ∀ j : M, xtrdot j 0 = saddleNodeField μ0 (x j 0)) :
    let Θtr := libraryMatrix (fullMonomialLibrary 1 5) x (fun _ ↦ μ0)
    let Xtrdot := derivMatrix xtrdot
    ¬ Function.Injective Θtr.mulVec ∧
      0 < modelCoeffError (saddleNodeParamBlindCoeff μ0) saddleNodeTrueCoeff ∧
      ¬ SameSparsityPattern (saddleNodeParamBlindCoeff μ0) saddleNodeTrueCoeff ∧
      transientLoss Xtrdot Θtr (saddleNodeParamBlindCoeff μ0) = 0 ∧
      (∀ {lam : ℝ}, 0 ≤ lam → sindyL0Objective Xtrdot Θtr lam (saddleNodeParamBlindCoeff μ0) ≤
        sindyL0Objective Xtrdot Θtr lam saddleNodeTrueCoeff) ∧
      (μ0 = 0 → ∀ {lam : ℝ}, 0 < lam →
        sindyL0Objective Xtrdot Θtr lam (saddleNodeParamBlindCoeff 0) <
          sindyL0Objective Xtrdot Θtr lam saddleNodeTrueCoeff) := by
  dsimp only
  have hne_cm : snMonConst ≠ snMonMu := by decide
  have hne_mx : snMonMu ≠ snMonX := by decide
  have hne_mx3 : snMonMu ≠ snMonX3 := by decide
  have hnot_inj : ¬ Function.Injective
      (libraryMatrix (fullMonomialLibrary 1 5) x (fun _ ↦ μ0)).mulVec := fun hinj ↦ by
    let v : MonomialDegLe 1 5 → ℝ := Pi.single snMonConst μ0 - Pi.single snMonMu 1
    have hmul : libraryMatrix (fullMonomialLibrary 1 5) x (fun _ ↦ μ0) *ᵥ v =
        libraryMatrix (fullMonomialLibrary 1 5) x (fun _ ↦ μ0) *ᵥ 0 := by
      ext j
      simp [v, Matrix.mulVec_sub, Matrix.col_apply, snMonConst, snMonMu]
    have hmu := congrFun (hinj hmul) snMonMu
    simp [v, Pi.single_eq_of_ne hne_cm.symm] at hmu
  have hblind_mu : saddleNodeParamBlindCoeff μ0 snMonMu 0 = 0 := by
    rw [saddleNodeParamBlindCoeff, sparseMonomialCoeff_apply, sum_fin3]
    simp [hne_cm.symm, hne_mx, hne_mx3]
  have htrue_mu : saddleNodeTrueCoeff snMonMu 0 ≠ 0 := by
    rw [saddleNodeTrueCoeff_snMonMu]; exact one_ne_zero
  obtain ⟨herr, hnosp⟩ := error_pos_and_not_sameSparsity snMonMu 0 hblind_mu htrue_mu
  have hmul_blind : libraryMatrix (fullMonomialLibrary 1 5) x (fun _ ↦ μ0) *
      saddleNodeParamBlindCoeff μ0 = derivMatrix xtrdot := by
    ext j i; fin_cases i
    rw [Fin.mk_zero, derivMatrix_apply, hxtr j, saddleNodeField_apply, saddleNodeParamBlindCoeff,
      libraryMatrix_mul_sparseMonomialCoeff_apply, sum_fin3]
    simp [snMonConst, snMonX, snMonX3]; ring
  have hmul_true := saddleNode_libraryMatrix_mul_trueCoeff x xtrdot (fun _ ↦ μ0) hxtr
  have hloss_blind : transientLoss (derivMatrix xtrdot)
      (libraryMatrix (fullMonomialLibrary 1 5) x (fun _ ↦ μ0))
      (saddleNodeParamBlindCoeff μ0) = 0 := by
    rw [transientLoss_def, hmul_blind, sub_self, norm_zero, zero_pow two_ne_zero]
  refine ⟨hnot_inj, herr, hnosp, hloss_blind, fun {lam} hlam ↦ ?_, fun hμ0 {lam} hlam ↦ ?_⟩
  · rw [sindyL0Objective_of_mul_eq hmul_blind, sindyL0Objective_of_mul_eq hmul_true,
      entryZeroNorm_saddleNodeTrueCoeff]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast entryZeroNorm_saddleNodeParamBlindCoeff_le μ0) hlam
  · subst hμ0
    rw [sindyL0Objective_of_mul_eq hmul_blind, sindyL0Objective_of_mul_eq hmul_true,
      entryZeroNorm_saddleNodeParamBlindCoeff_zero, entryZeroNorm_saddleNodeTrueCoeff]
    norm_num; linarith

/-- Fixed-point attractor-only collapse to $\dot{x} = 0$: on any fixed-point attractor dataset
($\dot{X}_{\mathrm{att}} = 0$) and any $\lambda > 0$, `0 : Matrix d n ℝ` is the strictly unique
global minimizer of `sindyL0Objective 0 Θatt lam`. -/
theorem fixedPoint_attractor_only_zero_strict_min {ratt d n : Type*}
    [Fintype ratt] [Fintype d] [Fintype n] (Θatt : Matrix ratt d ℝ) {lam : ℝ} (hlam : 0 < lam) :
    sindyL0Objective (0 : Matrix ratt n ℝ) Θatt lam 0 = 0 ∧
      ∀ Ξ : Matrix d n ℝ, Ξ ≠ 0 → sindyL0Objective (0 : Matrix ratt n ℝ) Θatt lam 0 <
        sindyL0Objective (0 : Matrix ratt n ℝ) Θatt lam Ξ := by
  have hzero : sindyL0Objective (0 : Matrix ratt n ℝ) Θatt lam 0 = 0 := by
    rw [sindyL0Objective_of_mul_eq (Matrix.mul_zero Θatt), Matrix.entryZeroNorm_zero,
      Nat.cast_zero, mul_zero]
  refine ⟨hzero, fun Ξ hΞ ↦ ?_⟩
  rw [hzero, sindyL0Objective_def]
  have hcast : (1 : ℝ) ≤ (Ξ.entryZeroNorm : ℝ) :=
    by exact_mod_cast Nat.pos_of_ne_zero (mt (Matrix.entryZeroNorm_eq_zero_iff Ξ).mp hΞ)
  nlinarith [sq_nonneg ‖(0 : Matrix ratt n ℝ) - Θatt * Ξ‖]

/-- Specialization of fixed-point attractor collapse to equilibrium ensembles of `saddleNodeField`
in `fullMonomialLibrary 1 5`: for every $\lambda > 0$, $\Xi = 0$ achieves objective
$0 < 3\lambda$. -/
theorem saddleNode_equilibria_zero_beats_true {R : Type*} [Fintype R]
    (x : R → Fin 1 → ℝ) (μ : R → ℝ)
    (heq : ∀ j : R, saddleNodeField (μ j) (x j 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    let Θatt := libraryMatrix (fullMonomialLibrary 1 5) x μ
    sindyL0Objective (0 : Matrix R (Fin 1) ℝ) Θatt lam 0 = 0 ∧
      sindyL0Objective (0 : Matrix R (Fin 1) ℝ) Θatt lam saddleNodeTrueCoeff = 3 * lam ∧
      sindyL0Objective (0 : Matrix R (Fin 1) ℝ) Θatt lam 0 <
        sindyL0Objective (0 : Matrix R (Fin 1) ℝ) Θatt lam saddleNodeTrueCoeff := by
  dsimp only
  have h0 := (fixedPoint_attractor_only_zero_strict_min
    (n := Fin 1) (libraryMatrix (fullMonomialLibrary 1 5) x μ) hlam).1
  have hmul : libraryMatrix (fullMonomialLibrary 1 5) x μ * saddleNodeTrueCoeff = 0 := by
    have hm := saddleNode_libraryMatrix_mul_trueCoeff x 0 μ (fun j ↦ (heq j).symm)
    ext j i; simpa using congrFun (congrFun hm j) i
  have htrue : sindyL0Objective (0 : Matrix R (Fin 1) ℝ)
      (libraryMatrix (fullMonomialLibrary 1 5) x μ) lam saddleNodeTrueCoeff = 3 * lam := by
    rw [sindyL0Objective_of_mul_eq hmul, entryZeroNorm_saddleNodeTrueCoeff]; norm_num; ring
  exact ⟨h0, htrue, by linarith⟩

/-- Two-term parameter-independent linear-center coefficient matrix in `MonomialDegLe 2 4`
representing $(\dot{x}_0, \dot{x}_1) = (-x_1, x_0)$. -/
def hopfLinearCenterCoeff : Matrix (MonomialDegLe 2 4) (Fin 2) ℝ :=
  sparseMonomialCoeff ![((hopfMonY, 0), -1), ((hopfMonX, 1), 1)]

/-- Exact $\ell_0$ support count $\|\Xi_{\mathrm{center}}\|_0 = 2$ of `hopfLinearCenterCoeff`. -/
@[simp] theorem entryZeroNorm_hopfLinearCenterCoeff :
    hopfLinearCenterCoeff.entryZeroNorm = 2 := by
  rw [hopfLinearCenterCoeff]
  refine entryZeroNorm_sparseMonomialCoeff (List.nodup_ofFn.mp (by decide)) fun k ↦ ?_
  fin_cases k <;> norm_num

/-- Hopf attractor-only collapse to the two-term linear center in the full 35-monomial
degree-$\le 4$ library `fullMonomialLibrary 2 4`: on any attractor dataset `(x, μ)` drawn from the
origin $x_j = 0$ and/or `hopfLimitCycle` with $\mu_j \ge 0$, `hopfLinearCenterCoeff` achieves zero
attractor residual with $\|\Xi_{\mathrm{center}}\|_0 = 2 < 8 = \|\Xi_{\mathrm{true}}\|_0$, strictly
beating `hopfTrueCoeff` in `sindyL0Objective` for all $\lambda > 0$. -/
theorem hopf_attractor_only_linear_center_beats_true {R : Type*} [Fintype R]
    (x xdot : R → Fin 2 → ℝ) (μ : R → ℝ)
    (hxdot : ∀ j : R, xdot j = hopfField (μ j) (x j))
    (hatt : ∀ j : R, x j = 0 ∨ ∃ φ t : ℝ, 0 ≤ μ j ∧ x j = hopfLimitCycle (μ j) φ t)
    {lam : ℝ} (hlam : 0 < lam) :
    let Xattdot := derivMatrix xdot
    let Θatt := libraryMatrix (fullMonomialLibrary 2 4) x μ
    attractorLoss Xattdot Θatt hopfLinearCenterCoeff = 0 ∧
      0 < modelCoeffError hopfLinearCenterCoeff hopfTrueCoeff ∧
      ¬ SameSparsityPattern hopfLinearCenterCoeff hopfTrueCoeff ∧
      sindyL0Objective Xattdot Θatt lam hopfLinearCenterCoeff = 2 * lam ∧
      sindyL0Objective Xattdot Θatt lam hopfTrueCoeff = 8 * lam ∧
      sindyL0Objective Xattdot Θatt lam hopfLinearCenterCoeff <
        sindyL0Objective Xattdot Θatt lam hopfTrueCoeff := by
  dsimp only
  have hmul_center : libraryMatrix (fullMonomialLibrary 2 4) x μ * hopfLinearCenterCoeff =
      derivMatrix xdot := by
    ext j i
    rw [derivMatrix_apply, hxdot j, hopfLinearCenterCoeff,
      libraryMatrix_mul_sparseMonomialCoeff_apply, Fin.sum_univ_two]
    rcases hatt j with hzero | ⟨φ, t, hμ, hcyc⟩
    · fin_cases i <;> simp [hzero, hopfMonX, hopfMonY, Fin.prod_univ_two]
    · have hrad : x j 0 ^ 2 + x j 1 ^ 2 = μ j := by rw [hcyc]; exact hopfLimitCycle_radiusSq hμ φ t
      fin_cases i <;> simp [hopfMonX, hopfMonY, Fin.prod_univ_two]
      · linear_combination x j 0 * hrad
      · linear_combination x j 1 * hrad
  have hmul_true := hopf_libraryMatrix_mul_trueCoeff x xdot μ hxdot
  have hcenter_xmu : hopfLinearCenterCoeff hopfMonXMu 0 = 0 := by
    have hne1 : hopfMonXMu ≠ hopfMonY := by decide
    have hne2 : hopfMonXMu ≠ hopfMonX := by decide
    rw [hopfLinearCenterCoeff, sparseMonomialCoeff_apply, Fin.sum_univ_two]
    simp [hne1, hne2]
  have htrue_xmu : hopfTrueCoeff hopfMonXMu 0 ≠ 0 := by
    have hinj_h : Function.Injective fun k : Fin 8 ↦ (hopfTerms k).1 :=
      List.nodup_ofFn.mp (by decide)
    have hval : hopfTrueCoeff hopfMonXMu 0 = 1 := by
      simpa [hopfTrueCoeff, hopfTerms] using sparseMonomialCoeff_apply_at hinj_h 1
    rw [hval]; exact one_ne_zero
  obtain ⟨herr, hnosp⟩ := error_pos_and_not_sameSparsity hopfMonXMu 0 hcenter_xmu htrue_xmu
  have hobj_center : sindyL0Objective (derivMatrix xdot)
      (libraryMatrix (fullMonomialLibrary 2 4) x μ) lam hopfLinearCenterCoeff = 2 * lam := by
    rw [sindyL0Objective_of_mul_eq hmul_center, entryZeroNorm_hopfLinearCenterCoeff]
    norm_num; ring
  have hobj_true : sindyL0Objective (derivMatrix xdot)
      (libraryMatrix (fullMonomialLibrary 2 4) x μ) lam hopfTrueCoeff = 8 * lam := by
    rw [sindyL0Objective_of_mul_eq hmul_true, entryZeroNorm_hopfTrueCoeff]; norm_num; ring
  refine ⟨?_, herr, hnosp, hobj_center, hobj_true, by linarith⟩
  rw [attractorLoss_def, hmul_center, sub_self, norm_zero, zero_pow two_ne_zero]

/-- Column-rank deficiency of the full 35-monomial degree-$\le 4$ Hopf library
`libraryMatrix (fullMonomialLibrary 2 4) x μ` on any dataset of supercritical Hopf equilibria and
limit-cycle points, induced by the cubic syzygy $x_0 \mu - x_0^3 - x_0 x_1^2 = 0$. -/
theorem hopf_fullMonomialLibrary_attractor_syzygy {R : Type*}
    (x : R → Fin 2 → ℝ) (μ : R → ℝ)
    (hatt : ∀ j : R, x j = 0 ∨ (0 ≤ μ j ∧ ∃ φ t : ℝ, x j = hopfLimitCycle (μ j) φ t)) :
    (∃ v : MonomialDegLe 2 4 → ℝ, v ≠ 0 ∧
      libraryMatrix (fullMonomialLibrary 2 4) x μ *ᵥ v = 0) ∧
      ¬ Function.Injective (libraryMatrix (fullMonomialLibrary 2 4) x μ).mulVec := by
  have hk12 : hopfMonXMu ≠ hopfMonX3 := by decide
  have hk13 : hopfMonXMu ≠ hopfMonXY2 := by decide
  let v : MonomialDegLe 2 4 → ℝ :=
    Pi.single hopfMonXMu 1 - Pi.single hopfMonX3 1 - Pi.single hopfMonXY2 1
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hk := congrFun hv0 hopfMonXMu
    simp [v, Pi.single_eq_of_ne hk12, Pi.single_eq_of_ne hk13] at hk
  have hmul0 : libraryMatrix (fullMonomialLibrary 2 4) x μ *ᵥ v = 0 := by
    ext j
    suffices x j 0 * μ j - x j 0 ^ 3 - x j 0 * x j 1 ^ 2 = 0 by
      simpa [v, Matrix.mulVec_sub, Matrix.col_apply, hopfMonXMu, hopfMonX3, hopfMonXY2,
        Fin.prod_univ_two] using this
    rcases hatt j with hzero | ⟨hμ, φ, t, hcyc⟩
    · simp [hzero]
    · have hrad : x j 0 ^ 2 + x j 1 ^ 2 = μ j := by rw [hcyc]; exact hopfLimitCycle_radiusSq hμ φ t
      linear_combination -x j 0 * hrad
  exact ⟨⟨v, hv_ne, hmul0⟩, fun hinj ↦ hv_ne (hinj (hmul0.trans (Matrix.mulVec_zero _).symm))⟩

private lemma lorenz4DSubspaceCoeff_col_three (σ β : ℝ) (m : MonomialDegLe 4 4) :
    lorenz4DSubspaceCoeff σ β m 3 = 0 := by
  rw [lorenz4DSubspaceCoeff, sparseMonomialCoeff_apply, sum_fin7]
  simp [lorenz4DSubspaceTerms]

private lemma entryZeroNorm_lorenz4DTrueCoeff_eq_succ (σ β : ℝ) :
    (lorenz4DTrueCoeff σ β).entryZeroNorm = (lorenz4DSubspaceCoeff σ β).entryZeroNorm + 1 := by
  let S : Finset (MonomialDegLe 4 4 × Fin 4) :=
    {p : MonomialDegLe 4 4 × Fin 4 | lorenz4DSubspaceCoeff σ β p.1 p.2 ≠ 0}.toFinite.toFinset
  have hnot_mem : (lor4MonW, (3 : Fin 4)) ∉ S := by simp [S, lorenz4DSubspaceCoeff_col_three]
  have hins : {p : MonomialDegLe 4 4 × Fin 4 |
      lorenz4DTrueCoeff σ β p.1 p.2 ≠ 0}.toFinite.toFinset = insert (lor4MonW, 3) S := by
    ext ⟨m, i⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert, Prod.mk.injEq, S,
      lorenz4DTrueCoeff, Matrix.add_apply, monomialCoeffTerm_apply]
    by_cases hw : m = lor4MonW ∧ i = 3
    · rcases hw with ⟨rfl, rfl⟩; simp [lorenz4DSubspaceCoeff_col_three]
    · simp [hw]
  rw [Matrix.entryZeroNorm_def, Matrix.entryZeroNorm_def, hins,
    Finset.card_insert_of_notMem hnot_mem]

/-- Four-dimensional Lorenz subspace-attractor collapse in `fullMonomialLibrary 4 4`: on any
attractor dataset of `lorenz4DField` inside $\{x \in \mathbb{R}^4 \mid x_3 = 0\}$,
`lorenz4DSubspaceCoeff` keeps zero attractor loss while strictly reducing `sindyL0Objective` by
$\lambda > 0$. -/
theorem lorenz4D_subspace_attractor_collapse {R : Type*} [Fintype R] (σ β : ℝ)
    (xatt xattdot : R → Fin 4 → ℝ) (μatt : R → ℝ)
    (hxattdot : ∀ j : R, xattdot j = lorenz4DField σ β (μatt j) (xatt j))
    (hsub : ∀ j : R, xatt j 3 = 0) {lam : ℝ} (hlam : 0 < lam) :
    let Xattdot := derivMatrix xattdot
    let Θatt := libraryMatrix (fullMonomialLibrary 4 4) xatt μatt
    attractorLoss Xattdot Θatt (lorenz4DSubspaceCoeff σ β) = 0 ∧
      0 < modelCoeffError (lorenz4DSubspaceCoeff σ β) (lorenz4DTrueCoeff σ β) ∧
      ¬ SameSparsityPattern (lorenz4DSubspaceCoeff σ β) (lorenz4DTrueCoeff σ β) ∧
      sindyL0Objective Xattdot Θatt lam (lorenz4DSubspaceCoeff σ β) + lam =
        sindyL0Objective Xattdot Θatt lam (lorenz4DTrueCoeff σ β) ∧
      sindyL0Objective Xattdot Θatt lam (lorenz4DSubspaceCoeff σ β) <
        sindyL0Objective Xattdot Θatt lam (lorenz4DTrueCoeff σ β) := by
  dsimp only
  have hmul_sub : libraryMatrix (fullMonomialLibrary 4 4) xatt μatt * lorenz4DSubspaceCoeff σ β =
      derivMatrix xattdot := by
    ext j i
    rw [derivMatrix_apply, hxattdot j, lorenz4DSubspaceCoeff,
      libraryMatrix_mul_sparseMonomialCoeff_apply, sum_fin7]
    fin_cases i <;>
      simp [hsub j, lorenz4DSubspaceTerms, lor4MonX, lor4MonY, lor4MonZ, lor4MonXMu, lor4MonXY,
        lor4MonXZ, Fin.prod_univ_four] <;> ring
  have hmul_true := lorenz4D_libraryMatrix_mul_trueCoeff σ β xatt xattdot μatt hxattdot
  have htrue_w : lorenz4DTrueCoeff σ β lor4MonW 3 ≠ 0 := by
    simp [lorenz4DTrueCoeff, lorenz4DSubspaceCoeff_col_three]
  obtain ⟨herr, hnosp⟩ := error_pos_and_not_sameSparsity lor4MonW 3
    (lorenz4DSubspaceCoeff_col_three σ β lor4MonW) htrue_w
  have hdiff : sindyL0Objective (derivMatrix xattdot)
      (libraryMatrix (fullMonomialLibrary 4 4) xatt μatt) lam (lorenz4DSubspaceCoeff σ β) + lam =
        sindyL0Objective (derivMatrix xattdot)
          (libraryMatrix (fullMonomialLibrary 4 4) xatt μatt) lam (lorenz4DTrueCoeff σ β) := by
    rw [sindyL0Objective_of_mul_eq hmul_sub, sindyL0Objective_of_mul_eq hmul_true,
      entryZeroNorm_lorenz4DTrueCoeff_eq_succ]
    push_cast; ring
  refine ⟨?_, herr, hnosp, hdiff, by linarith⟩
  rw [attractorLoss_def, hmul_sub, sub_self, norm_zero, zero_pow two_ne_zero]

/-- Transient-plus-attractor recovery of $\dot{x}_3 = -x_3$ in `lorenz4DField` on
`fullMonomialLibrary 4 4`: any transient sample with $x_{\mathrm{tr}}(j_0)_3 \ne 0$ forces
transient residual $\ge x_{\mathrm{tr}}(j_0)_3^2 > 0$ for `lorenz4DSubspaceCoeff`, while
`lorenz4DTrueCoeff` achieves zero `transientLoss`, zero `attractorLoss`, zero unpenalized
`musindyObjective`, and strictly lower `musindyObjective` for all $\alpha \ge 0$ and
$\lambda < x_{\mathrm{tr}}(j_0)_3^2$. -/
theorem lorenz4D_transient_plus_attractor_identifies {M R : Type*} [Fintype M] [Fintype R]
    (σ β : ℝ) (xtr xtrdot : M → Fin 4 → ℝ) (μtr : M → ℝ)
    (hxtrdot : ∀ j : M, xtrdot j = lorenz4DField σ β (μtr j) (xtr j))
    {j₀ : M} (hj₀ : xtr j₀ 3 ≠ 0)
    (xatt xattdot : R → Fin 4 → ℝ) (μatt : R → ℝ)
    (hxattdot : ∀ j : R, xattdot j = lorenz4DField σ β (μatt j) (xatt j)) :
    let Xtrdot := derivMatrix xtrdot
    let Θtr := libraryMatrix (fullMonomialLibrary 4 4) xtr μtr
    let Xattdot := derivMatrix xattdot
    let Θatt := libraryMatrix (fullMonomialLibrary 4 4) xatt μatt
    (xtr j₀ 3) ^ 2 ≤ transientLoss Xtrdot Θtr (lorenz4DSubspaceCoeff σ β) ∧
      0 < transientLoss Xtrdot Θtr (lorenz4DSubspaceCoeff σ β) ∧
      transientLoss Xtrdot Θtr (lorenz4DTrueCoeff σ β) = 0 ∧
      attractorLoss Xattdot Θatt (lorenz4DTrueCoeff σ β) = 0 ∧
      (∀ α : ℝ, musindyObjective Xtrdot Θtr Xattdot Θatt α 0 (lorenz4DTrueCoeff σ β) = 0) ∧
      ∀ {α lam : ℝ}, 0 ≤ α → lam < (xtr j₀ 3) ^ 2 →
        musindyObjective Xtrdot Θtr Xattdot Θatt α lam (lorenz4DTrueCoeff σ β) <
          musindyObjective Xtrdot Θtr Xattdot Θatt α lam (lorenz4DSubspaceCoeff σ β) := by
  dsimp only
  let Xtrdot := derivMatrix xtrdot
  let Θtr := libraryMatrix (fullMonomialLibrary 4 4) xtr μtr
  let Xattdot := derivMatrix xattdot
  let Θatt := libraryMatrix (fullMonomialLibrary 4 4) xatt μatt
  have hres_entry : (Xtrdot - Θtr * lorenz4DSubspaceCoeff σ β) j₀ 3 = -xtr j₀ 3 := by
    dsimp only [Xtrdot, Θtr]
    rw [Matrix.sub_apply, derivMatrix_apply, hxtrdot j₀, lorenz4DField_three_coord,
      lorenz4DSubspaceCoeff, libraryMatrix_mul_sparseMonomialCoeff_apply, sum_fin7]
    simp [lorenz4DSubspaceTerms]
  have htr_lower : (xtr j₀ 3) ^ 2 ≤ transientLoss Xtrdot Θtr (lorenz4DSubspaceCoeff σ β) := by
    rw [transientLoss_def]
    calc (xtr j₀ 3) ^ 2 = (-xtr j₀ 3) ^ 2 := by ring
      _ = ((Xtrdot - Θtr * lorenz4DSubspaceCoeff σ β) j₀ 3) ^ 2 := by rw [hres_entry]
      _ ≤ ‖Xtrdot - Θtr * lorenz4DSubspaceCoeff σ β‖ ^ 2 := entry_sq_le_frobenius_sq _ j₀ 3
  have hmul_tr := lorenz4D_libraryMatrix_mul_trueCoeff σ β xtr xtrdot μtr hxtrdot
  have hmul_att := lorenz4D_libraryMatrix_mul_trueCoeff σ β xatt xattdot μatt hxattdot
  have htr_zero : transientLoss Xtrdot Θtr (lorenz4DTrueCoeff σ β) = 0 := by
    rw [transientLoss_def, hmul_tr, sub_self, norm_zero, zero_pow two_ne_zero]
  have hatt_zero : attractorLoss Xattdot Θatt (lorenz4DTrueCoeff σ β) = 0 := by
    rw [attractorLoss_def, hmul_att, sub_self, norm_zero, zero_pow two_ne_zero]
  refine ⟨htr_lower, lt_of_lt_of_le (sq_pos_of_ne_zero hj₀) htr_lower, htr_zero, hatt_zero,
    fun α ↦ by rw [musindyObjective_def, htr_zero, hatt_zero]; ring, fun {α lam} hα hlam ↦ ?_⟩
  rw [musindyObjective_def, musindyObjective_def, htr_zero, hatt_zero,
    entryZeroNorm_lorenz4DTrueCoeff_eq_succ]
  push_cast
  nlinarith [htr_lower,
    mul_nonneg hα (attractorLoss_nonneg Xattdot Θatt (lorenz4DSubspaceCoeff σ β))]

end NonIdentifiabilityAndCollapse

end Papers.arxiv_2405_08771
