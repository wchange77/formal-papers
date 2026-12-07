module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Becker, Holger Hermanns, "Stability
   Checking of Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)",
   arXiv:2606.24880, https://arxiv.org/abs/2606.24880. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Markov Jump Linear Systems: Definitions, Paths, GMP Kernel, and Moment Operators

This module formalizes Section 2 of Lena Becker and Holger Hermanns, *Stability Checking of
Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)*
(`arXiv:2606.24880`), establishing the core carriers and identities under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_24880.MJLS`: a discrete-time Markov jump linear system (MJLS)
  `J = (P, {A_1, ..., A_m})` with `m` discrete modes, row-stochastic transition matrix `P`,
  and `n × n` real state matrices `A_θ`.
* `Papers.arxiv_2606_24880.MJLSState`: the hybrid state space `S_J = ℝ^n × Fin m`.
* `Papers.arxiv_2606_24880.MJLS.IsValidInfPath`, `MJLS.infPaths`, `MJLS.finPaths`,
  `MJLS.cylinder`, `MJLS.sigmaAlgebra`: finite and infinite paths, cylinder sets, and the
  cylinder σ-algebra `Σ^J`.
* `Papers.arxiv_2606_24880.MJLS.gmpKernel`, `MJLS.pathMeasure`: the GMP stochastic kernel
  `Q` from Eq. (1) (`eq:gmp-lifting`) and the induced path probability measure via
  `TauCeti.Probability.markovChainLaw`.
* `Papers.arxiv_2606_24880.MJLS.firstMoment`, `MJLS.secondMoment`, `MJLS.condFirstMoment`,
  `MJLS.condSecondMoment`: first and uncentred second moments and their mode-restricted versions.
* `Papers.arxiv_2606_24880.MJLS.meanOp`, `MJLS.secondMomentOp`: the linear moment-propagation
  operators `B_J` and `T_J`, together with `blockSum`, `modeKronVec`, `matVec`, `matUnvec`, and
  `matVech`.

## Main results

* `Papers.arxiv_2606_24880.MJLS.gmpKernel_apply`: Eq. (1) (`eq:gmp-lifting`).
* `Papers.arxiv_2606_24880.MJLS.pathMeasure_cylinder`: probability of every finite-path
  cylinder set equals the product of mode transition probabilities.
* `Papers.arxiv_2606_24880.MJLS.condFirstMoment_succ` and
  `Papers.arxiv_2606_24880.MJLS.condSecondMoment_succ`: step recurrences for conditional
  first and second moments.
* `Papers.arxiv_2606_24880.MJLS.firstMoment_eq_blockSum_meanOp_pow`: Eq. (2) (`eq:exp-via-bj`),
  and its second-moment analog `MJLS.matVec_secondMoment_eq_blockSum_secondMomentOp_pow`.
-/

public section

namespace Papers.arxiv_2606_24880

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker ENNReal

/-- A discrete-time Markov jump linear system (MJLS) with `m` discrete modes and `n` continuous
state variables: a row-stochastic transition matrix `P ∈ ℝ^{m × m}` and mode state matrices
`A_θ ∈ ℝ^{n × n}` (`main.tex` Section 2). -/
@[ext]
structure MJLS (m n : ℕ) where
  /-- Mode transition probability matrix `P`. -/
  transition : Matrix (Fin m) (Fin m) ℝ
  /-- `P` is row-stochastic (`0 ≤ P i j` and `∑ j, P i j = 1`). -/
  rowStochastic : transition ∈ Matrix.rowStochastic ℝ (Fin m)
  /-- Linear continuous dynamics `A_θ` for each mode `θ`. -/
  stateMatrix : Fin m → Matrix (Fin n) (Fin n) ℝ

/-- The hybrid state space `S_J = ℝ^n × {1, ..., m}` of an MJLS. -/
public abbrev MJLSState (m n : ℕ) : Type := (Fin n → ℝ) × Fin m

/-- Lower-triangular index pairs `(i, j)` with `j ≤ i`, of cardinality `n(n + 1)/2`. -/
public abbrev LowerTriIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.2 ≤ p.1}

/-- The block-sum operator `sum^{m·|ι|}_{|ι|}` summing the `m` blocks of a vector in `R^{m × ι}`. -/
def blockSum {m : ℕ} {ι R : Type*} [AddCommMonoid R] (v : Fin m × ι → R) : ι → R :=
  fun r ↦ ∑ θ : Fin m, v (θ, r)

/-- Kronecker product `e_θ ⊗ x` embedding `x : ι → R` into block `θ` of `Fin m × ι → R`. -/
def modeKronVec {m : ℕ} {ι R : Type*} [Zero R] (θ : Fin m) (x : ι → R) : Fin m × ι → R :=
  fun p ↦ if p.1 = θ then x p.2 else 0

/-- Block-diagonal matrix `blkdiag(M_1, ..., M_m)` indexed by `Fin m × ι`. -/
def blkdiag {m : ℕ} {ι R : Type*} [Zero R] (M : Fin m → Matrix ι ι R) :
    Matrix (Fin m × ι) (Fin m × ι) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

/-- Vectorization `vec(X)` of an `n × n` matrix into `Fin n × Fin n → R`. -/
def matVec {n : ℕ} {R : Type*} (X : Matrix (Fin n) (Fin n) R) : Fin n × Fin n → R :=
  fun p ↦ X p.1 p.2

/-- De-vectorization `vec⁻¹(v)` reconstructing an `n × n` matrix from `Fin n × Fin n → R`. -/
def matUnvec {n : ℕ} {R : Type*} (v : Fin n × Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ v (i, j)

/-- Half-vectorization `vech(X)` stacking the lower-triangular entries `j ≤ i` of an `n × n`
matrix. -/
def matVech {n : ℕ} {R : Type*} (X : Matrix (Fin n) (Fin n) R) : LowerTriIdx n → R :=
  fun p ↦ X p.1.1 p.1.2

section LinearHelpers

variable {m n : ℕ} {ι R : Type*}

/-- Coordinate evaluation of `blockSum`. -/
theorem blockSum_apply [AddCommMonoid R] (v : Fin m × ι → R) (r : ι) :
    blockSum v r = ∑ θ : Fin m, v (θ, r) := by
  unfold blockSum; rfl

@[simp]
theorem blockSum_zero [AddCommMonoid R] :
    blockSum (m := m) (ι := ι) (0 : Fin m × ι → R) = 0 := by
  ext r
  simp [blockSum_apply]

@[simp]
theorem blockSum_add [AddCommMonoid R] (v w : Fin m × ι → R) :
    blockSum (v + w) = blockSum v + blockSum w := by
  ext r
  simp [blockSum_apply, Finset.sum_add_distrib]

@[simp]
theorem blockSum_smul {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
    (c : S) (v : Fin m × ι → R) :
    blockSum (c • v) = c • blockSum v := by
  ext r
  simp [blockSum_apply, Finset.smul_sum]

/-- `blockSum` commutes with finite sums. -/
theorem blockSum_sum {α : Type*} [AddCommMonoid R] (s : Finset α) (f : α → Fin m × ι → R) :
    blockSum (∑ a ∈ s, f a) = ∑ a ∈ s, blockSum (f a) := by
  ext r
  simp only [blockSum_apply, Finset.sum_apply]
  exact Finset.sum_comm

/-- Coordinate evaluation of `modeKronVec`. -/
theorem modeKronVec_apply [Zero R] (θ : Fin m) (x : ι → R) (p : Fin m × ι) :
    modeKronVec θ x p = if p.1 = θ then x p.2 else 0 := by
  unfold modeKronVec; rfl

@[simp]
theorem blockSum_modeKronVec [AddCommMonoid R] (θ : Fin m) (x : ι → R) :
    blockSum (modeKronVec θ x) = x := by
  ext r
  simp [blockSum_apply, modeKronVec_apply]

@[simp]
theorem modeKronVec_zero [Zero R] (θ : Fin m) :
    modeKronVec θ (0 : ι → R) = 0 := by
  ext p
  simp [modeKronVec_apply]

/-- Entry evaluation of `blkdiag`. -/
theorem blkdiag_apply [Zero R] (M : Fin m → Matrix ι ι R) (p q : Fin m × ι) :
    blkdiag M p q = if p.1 = q.1 then M p.1 p.2 q.2 else 0 := by
  unfold blkdiag; rfl

/-- Coordinate evaluation of `matVec`. -/
theorem matVec_apply (X : Matrix (Fin n) (Fin n) R) (p : Fin n × Fin n) :
    matVec X p = X p.1 p.2 := by
  unfold matVec; rfl

/-- Entry evaluation of `matUnvec`. -/
theorem matUnvec_apply (v : Fin n × Fin n → R) (i j : Fin n) :
    matUnvec v i j = v (i, j) := by
  unfold matUnvec; rfl

@[simp]
theorem matUnvec_matVec (X : Matrix (Fin n) (Fin n) R) :
    matUnvec (matVec X) = X := by
  ext i j
  rw [matUnvec_apply, matVec_apply]

@[simp]
theorem matVec_matUnvec (v : Fin n × Fin n → R) :
    matVec (matUnvec v) = v := by
  ext ⟨i, j⟩
  rw [matVec_apply, matUnvec_apply]

/-- Coordinate evaluation of `matVech`. -/
theorem matVech_apply (X : Matrix (Fin n) (Fin n) R) (p : LowerTriIdx n) :
    matVech X p = X p.1.1 p.1.2 := by
  unfold matVech; rfl

/-- The cardinality of lower-triangular indices of an `n × n` matrix is `n(n + 1)/2`. -/
theorem card_lowerTriIdx (n : ℕ) : Fintype.card (LowerTriIdx n) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hcard : Fintype.card (LowerTriIdx (k + 1)) =
        ∑ i : Fin (k + 1), (i.1 + 1) := by
      have e : LowerTriIdx (k + 1) ≃ Σ i : Fin (k + 1), Fin (i.1 + 1) :=
        { toFun := fun ⟨⟨i, j⟩, hji⟩ ↦ ⟨i, ⟨j.1, Nat.lt_succ_of_le hji⟩⟩
          invFun := fun ⟨i, j⟩ ↦ ⟨⟨i, ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩⟩,
            Nat.le_of_lt_succ j.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      simp
    rw [hcard, Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin k, ((i.castSucc : Fin (k + 1)).1 + 1) = k * (k + 1) / 2 := by
      have e : LowerTriIdx k ≃ Σ i : Fin k, Fin (i.1 + 1) :=
        { toFun := fun ⟨⟨i, j⟩, hji⟩ ↦ ⟨i, ⟨j.1, Nat.lt_succ_of_le hji⟩⟩
          invFun := fun ⟨i, j⟩ ↦ ⟨⟨i, ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩⟩,
            Nat.le_of_lt_succ j.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [← ih, Fintype.card_congr e, Fintype.card_sigma]
      simp [Fin.val_castSucc]
    rw [hprev, Fin.val_last]
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Vectorization of `A X Aᵀ` equals `(A ⊗ₖ A) *ᵥ vec(X)`. -/
theorem matVec_mul_mul_transpose [CommSemiring R] (A X : Matrix (Fin n) (Fin n) R) :
    matVec (A * X * Aᵀ) = (A ⊗ₖ A) *ᵥ matVec X := by
  ext ⟨r, s⟩
  simp only [matVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end LinearHelpers

namespace MJLS

variable {m n : ℕ} (J : MJLS m n)

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (B : Set α) :
    (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private theorem continuous_stepMap :
    Continuous fun s : MJLSState m n ↦ J.stateMatrix s.2 *ᵥ s.1 := by
  refine continuous_pi fun r ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ c : Fin n, Continuous fun s : MJLSState m n ↦ J.stateMatrix s.2 r c * s.1 c :=
    fun c ↦
      Continuous.mul
        (continuous_of_discreteTopology (f := fun θ : Fin m ↦ J.stateMatrix θ r c) |>.comp
          continuous_snd)
        ((continuous_apply c).comp continuous_fst)
  classical
  have hsum : ∀ (S : Finset (Fin n)),
      Continuous fun s : MJLSState m n ↦ ∑ c ∈ S, J.stateMatrix s.2 r c * s.1 c := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

/-- Every transition probability of an MJLS is nonnegative. -/
theorem transition_nonneg (i j : Fin m) : 0 ≤ J.transition i j :=
  Matrix.nonneg_of_mem_rowStochastic J.rowStochastic

/-- Every row of an MJLS transition matrix sums to `1`. -/
theorem sum_transition_row (i : Fin m) : ∑ j : Fin m, J.transition i j = 1 :=
  Matrix.sum_row_of_mem_rowStochastic J.rowStochastic i

/-- Every transition probability of an MJLS is at most `1`. -/
theorem transition_le_one (i j : Fin m) : J.transition i j ≤ 1 :=
  Matrix.le_one_of_mem_rowStochastic J.rowStochastic

/-- Product of mode transition probabilities along a finite mode sequence `θ_0, ..., θ_k`. -/
def modeProb {k : ℕ} (θs : Fin (k + 1) → Fin m) : ℝ :=
  ∏ i : Fin k, J.transition (θs i.castSucc) (θs i.succ)

/-- Every finite mode sequence has nonnegative cylinder probability. -/
theorem modeProb_nonneg {k : ℕ} (θs : Fin (k + 1) → Fin m) : 0 ≤ J.modeProb θs :=
  Finset.prod_nonneg fun _ _ ↦ J.transition_nonneg _ _

/-- A length-`0` mode sequence has probability `1`. -/
@[simp]
theorem modeProb_zero (θs : Fin 1 → Fin m) : J.modeProb θs = 1 := by
  unfold modeProb
  simp

/-- Continuous state after applying modes `θ_0, ..., θ_{t-1}` to initial vector `x`. -/
def evolveState (x : Fin n → ℝ) {k : ℕ} (θs : Fin (k + 1) → Fin m) : Fin (k + 1) → Fin n → ℝ
  | ⟨0, _⟩ => x
  | ⟨t + 1, ht⟩ =>
    J.stateMatrix (θs ⟨t, Nat.lt_of_succ_lt ht⟩) *ᵥ
      evolveState x θs ⟨t, Nat.lt_of_succ_lt ht⟩

@[simp]
theorem evolveState_zero (x : Fin n → ℝ) {k : ℕ} (θs : Fin (k + 1) → Fin m) :
    J.evolveState x θs 0 = x := by
  unfold evolveState; rfl

/-- One-step evolution law for `evolveState`. -/
theorem evolveState_succ (x : Fin n → ℝ) {k : ℕ} (θs : Fin (k + 1) → Fin m) (i : Fin k) :
    J.evolveState x θs i.succ =
      J.stateMatrix (θs i.castSucc) *ᵥ J.evolveState x θs i.castSucc := by
  rcases i with ⟨t, ht⟩
  conv_lhs => unfold evolveState
  rfl

/-- Finite path `(x_0, θ_0) ... (x_k, θ_k)` determined by initial vector `x` and mode sequence
`θs`. -/
def finPathOfModes (x : Fin n → ℝ) {k : ℕ} (θs : Fin (k + 1) → Fin m) :
    Fin (k + 1) → MJLSState m n :=
  fun i ↦ (J.evolveState x θs i, θs i)

/-- An infinite sequence of states is a valid infinite path of `J` iff every transition has
strictly positive probability and `x_{i+1} = A_{θ_i} x_i` (`main.tex` Section 2). -/
def IsValidInfPath (π : ℕ → MJLSState m n) : Prop :=
  ∀ i : ℕ, 0 < J.transition (π i).2 (π (i + 1)).2 ∧
    (π (i + 1)).1 = J.stateMatrix (π i).2 *ᵥ (π i).1

/-- A finite sequence of `k + 1` states is a valid finite path of length `k` in `J`. -/
def IsValidFinPath {k : ℕ} (π : Fin (k + 1) → MJLSState m n) : Prop :=
  ∀ i : Fin k, 0 < J.transition (π i.castSucc).2 (π i.succ).2 ∧
    (π i.succ).1 = J.stateMatrix (π i.castSucc).2 *ᵥ (π i.castSucc).1

/-- The set `Paths(x, θ)` of all valid infinite paths starting at `(x, θ)`. -/
def infPaths (s : MJLSState m n) : Set (ℕ → MJLSState m n) :=
  {π | π 0 = s ∧ J.IsValidInfPath π}

/-- The set `Paths_k(x, θ)` of all valid finite paths of length `k` starting at `(x, θ)`. -/
def finPaths (k : ℕ) (s : MJLSState m n) : Set (Fin (k + 1) → MJLSState m n) :=
  {π | π 0 = s ∧ J.IsValidFinPath π}

/-- The cylinder set `Cyl(π)` of all valid infinite extensions of a finite path `π`. -/
def cylinder {k : ℕ} (π : Fin (k + 1) → MJLSState m n) : Set (ℕ → MJLSState m n) :=
  {ω | J.IsValidInfPath ω ∧ ∀ i : Fin (k + 1), ω i.1 = π i}

/-- The σ-algebra `Σ^J` generated by cylinder sets of all finite paths in `J` (`main.tex`
Section 2). -/
@[instance_reducible]
def sigmaAlgebra : MeasurableSpace (ℕ → MJLSState m n) :=
  MeasurableSpace.generateFrom
    {E | ∃ (k : ℕ) (π : Fin (k + 1) → MJLSState m n), J.IsValidFinPath π ∧ E = J.cylinder π}

/-- Membership characterization of `IsValidInfPath`. -/
theorem isValidInfPath_iff (π : ℕ → MJLSState m n) :
    J.IsValidInfPath π ↔
      ∀ i : ℕ, 0 < J.transition (π i).2 (π (i + 1)).2 ∧
        (π (i + 1)).1 = J.stateMatrix (π i).2 *ᵥ (π i).1 := by
  unfold IsValidInfPath; rfl

/-- Membership characterization of `IsValidFinPath`. -/
theorem isValidFinPath_iff {k : ℕ} (π : Fin (k + 1) → MJLSState m n) :
    J.IsValidFinPath π ↔
      ∀ i : Fin k, 0 < J.transition (π i.castSucc).2 (π i.succ).2 ∧
        (π i.succ).1 = J.stateMatrix (π i.castSucc).2 *ᵥ (π i.castSucc).1 := by
  unfold IsValidFinPath; rfl

/-- Membership characterization of `infPaths`. -/
theorem mem_infPaths_iff (s : MJLSState m n) (π : ℕ → MJLSState m n) :
    π ∈ J.infPaths s ↔ π 0 = s ∧ J.IsValidInfPath π := by
  unfold infPaths; rfl

/-- Membership characterization of `finPaths`. -/
theorem mem_finPaths_iff (k : ℕ) (s : MJLSState m n) (π : Fin (k + 1) → MJLSState m n) :
    π ∈ J.finPaths k s ↔ π 0 = s ∧ J.IsValidFinPath π := by
  unfold finPaths; rfl

/-- Membership characterization of `cylinder`. -/
theorem mem_cylinder_iff {k : ℕ} (π : Fin (k + 1) → MJLSState m n) (ω : ℕ → MJLSState m n) :
    ω ∈ J.cylinder π ↔ J.IsValidInfPath ω ∧ ∀ i : Fin (k + 1), ω i.1 = π i := by
  unfold cylinder; rfl

/-- Every valid finite path starting at `s` is uniquely determined by its mode sequence. -/
theorem eq_finPathOfModes_of_mem_finPaths {k : ℕ} {s : MJLSState m n}
    {π : Fin (k + 1) → MJLSState m n} (hπ : π ∈ J.finPaths k s) :
    π = J.finPathOfModes s.1 (fun i ↦ (π i).2) := by
  funext ⟨t, ht⟩
  refine Prod.ext ?_ rfl
  induction t with
  | zero =>
    have h0 : (⟨0, ht⟩ : Fin (k + 1)) = 0 := rfl
    rw [h0, hπ.1]
    simp [finPathOfModes]
  | succ t ih =>
    have ht' : t < k := Nat.lt_of_succ_lt_succ ht
    have hstep := (hπ.2 ⟨t, ht'⟩).2
    have hprev := ih (Nat.lt_of_succ_lt ht)
    have hsucc : (⟨t + 1, ht⟩ : Fin (k + 1)) = (⟨t, ht'⟩ : Fin k).succ := rfl
    have hcast : (⟨t, Nat.lt_of_succ_lt ht⟩ : Fin (k + 1)) = (⟨t, ht'⟩ : Fin k).castSucc := rfl
    rw [hsucc, hstep, ← hcast, hprev]
    simp only [finPathOfModes, hcast]
    exact (J.evolveState_succ s.1 (fun i ↦ (π i).2) ⟨t, ht'⟩).symm

/-- The set of valid finite paths of length `k` from `s` is finite. -/
theorem finite_finPaths (k : ℕ) (s : MJLSState m n) : (J.finPaths k s).Finite := by
  refine (Set.finite_range (fun θs : Fin (k + 1) → Fin m ↦ J.finPathOfModes s.1 θs)).subset ?_
  intro π hπ
  exact ⟨fun i ↦ (π i).2, (J.eq_finPathOfModes_of_mem_finPaths hπ).symm⟩

/-- Every cylinder set of a finite path is measurable in `Σ^J`. -/
theorem measurableSet_cylinder {k : ℕ} {π : Fin (k + 1) → MJLSState m n}
    (hπ : J.IsValidFinPath π) : MeasurableSet[J.sigmaAlgebra] (J.cylinder π) :=
  MeasurableSpace.measurableSet_generateFrom ⟨k, π, hπ, rfl⟩

/-- The set of all valid infinite paths is product-Borel measurable. -/
theorem measurableSet_isValidInfPath : MeasurableSet {ω | J.IsValidInfPath ω} := by
  have hEq : {ω | J.IsValidInfPath ω} =
      ⋂ i : ℕ, ({ω : ℕ → MJLSState m n | 0 < J.transition (ω i).2 (ω (i + 1)).2} ∩
        {ω : ℕ → MJLSState m n | (ω (i + 1)).1 = J.stateMatrix (ω i).2 *ᵥ (ω i).1}) := by
    ext ω
    simp [IsValidInfPath]
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
  · have hmeas : Measurable fun ω : ℕ → MJLSState m n ↦
        J.transition (ω i).2 (ω (i + 1)).2 := by
      have h1 : Measurable fun ω : ℕ → MJLSState m n ↦ ((ω i).2, (ω (i + 1)).2) :=
        (measurable_snd.comp (measurable_pi_apply i)).prodMk
          (measurable_snd.comp (measurable_pi_apply (i + 1)))
      exact (Measurable.of_discrete (f := fun p : Fin m × Fin m ↦ J.transition p.1 p.2)).comp h1
    exact measurableSet_lt measurable_const hmeas
  · have hL : Measurable fun ω : ℕ → MJLSState m n ↦ (ω (i + 1)).1 :=
      measurable_fst.comp (measurable_pi_apply (i + 1))
    have hR : Measurable fun ω : ℕ → MJLSState m n ↦ J.stateMatrix (ω i).2 *ᵥ (ω i).1 :=
      J.continuous_stepMap.measurable.comp (measurable_pi_apply i)
    exact measurableSet_eq_fun hL hR

/-- The cylinder σ-algebra `Σ^J` is a sub-σ-algebra of the product Borel σ-algebra on `S_J^ω`. -/
theorem sigmaAlgebra_le_pi : J.sigmaAlgebra ≤ MeasurableSpace.pi := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro E ⟨k, π, _, rfl⟩
  have hcyl : J.cylinder π =
      {ω | J.IsValidInfPath ω} ∩
        ⋂ i : Fin (k + 1), (fun ω : ℕ → MJLSState m n ↦ ω i.1) ⁻¹' {π i} := by
    ext ω
    simp [cylinder]
  rw [hcyl]
  exact J.measurableSet_isValidInfPath.inter
    (MeasurableSet.iInter fun i ↦ measurable_pi_apply i.1 (measurableSet_singleton _))

/-- The GMP stochastic kernel `Q` from Eq. (1) (`eq:gmp-lifting`):
`Q((x, θ), B) = ∑_{θ'} 1_B(A_θ x, θ') · P(θ, θ')`. -/
noncomputable def gmpKernel : ProbabilityTheory.Kernel (MJLSState m n) (MJLSState m n) where
  toFun s := ∑ θ' : Fin m,
    ENNReal.ofReal (J.transition s.2 θ') • Measure.dirac (J.stateMatrix s.2 *ᵥ s.1, θ')
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hEq : (fun s : MJLSState m n ↦
        (∑ θ' : Fin m, ENNReal.ofReal (J.transition s.2 θ') •
          Measure.dirac (J.stateMatrix s.2 *ᵥ s.1, θ')) B) =
        fun s ↦ ∑ θ' : Fin m, ENNReal.ofReal (J.transition s.2 θ') *
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (J.stateMatrix s.2 *ᵥ s.1, θ') := by
      ext s
      rw [measure_finset_sum_apply]
      refine Finset.sum_congr rfl fun θ' _ ↦ ?_
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
      rfl
    rw [hEq]
    refine Finset.measurable_sum _ fun θ' _ ↦ Measurable.mul ?_ ?_
    · exact (Measurable.of_discrete (f := fun θ : Fin m ↦ ENNReal.ofReal (J.transition θ θ'))).comp
        measurable_snd
    · have hstep : Continuous fun s : MJLSState m n ↦ (J.stateMatrix s.2 *ᵥ s.1, θ') :=
        J.continuous_stepMap.prodMk continuous_const
      exact (measurable_const.indicator hB).comp hstep.measurable

instance instIsMarkovKernelGmpKernel : ProbabilityTheory.IsMarkovKernel J.gmpKernel := by
  constructor
  intro s
  constructor
  change (∑ θ' : Fin m, ENNReal.ofReal (J.transition s.2 θ') •
      Measure.dirac (J.stateMatrix s.2 *ᵥ s.1, θ')) Set.univ = 1
  rw [measure_finset_sum_apply]
  have hterm : ∀ θ' : Fin m,
      (ENNReal.ofReal (J.transition s.2 θ') •
        Measure.dirac (J.stateMatrix s.2 *ᵥ s.1, θ')) Set.univ =
      ENNReal.ofReal (J.transition s.2 θ') := fun θ' ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun θ' _ ↦ J.transition_nonneg s.2 θ'),
    J.sum_transition_row s.2, ENNReal.ofReal_one]

/-- Evaluation of `Q` on any set `B` (without requiring measurability of `B`, since
`MJLSState m n` has measurable singletons). -/
theorem gmpKernel_apply_set (s : MJLSState m n) (B : Set (MJLSState m n)) :
    J.gmpKernel s B =
      ∑ θ' : Fin m, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (J.stateMatrix s.2 *ᵥ s.1, θ') *
        ENNReal.ofReal (J.transition s.2 θ') := by
  change (∑ θ' : Fin m, ENNReal.ofReal (J.transition s.2 θ') •
      Measure.dirac (J.stateMatrix s.2 *ᵥ s.1, θ')) B = _
  rw [measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun θ' _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply, mul_comm]
  rfl

/-- Eq. (1) (`eq:gmp-lifting`): evaluation of the lifted GMP kernel `Q` on a measurable set `B`. -/
theorem gmpKernel_apply (s : MJLSState m n) {B : Set (MJLSState m n)} (_hB : MeasurableSet B) :
    J.gmpKernel s B =
      ∑ θ' : Fin m, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (J.stateMatrix s.2 *ᵥ s.1, θ') *
        ENNReal.ofReal (J.transition s.2 θ') :=
  J.gmpKernel_apply_set s B

/-- Evaluation of `Q` on a singleton `{(x', θ')}`. -/
theorem gmpKernel_apply_singleton (s t : MJLSState m n) :
    J.gmpKernel s {t} =
      if t.1 = J.stateMatrix s.2 *ᵥ s.1 then ENNReal.ofReal (J.transition s.2 t.2) else 0 := by
  rw [J.gmpKernel_apply s (measurableSet_singleton t)]
  split_ifs with hx
  · rw [Finset.sum_eq_single t.2]
    · have ht : (J.stateMatrix s.2 *ᵥ s.1, t.2) = t := Prod.ext hx.symm rfl
      rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr ht), one_mul]
    · intro θ' _ hne
      have hne' : (J.stateMatrix s.2 *ᵥ s.1, θ') ≠ t := fun h ↦ hne (congrArg Prod.snd h)
      simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne')]
    · intro h; exact absurd (Finset.mem_univ t.2) h
  · refine Finset.sum_eq_zero fun θ' _ ↦ ?_
    have hne' : (J.stateMatrix s.2 *ᵥ s.1, θ') ≠ t := fun h ↦ hx (congrArg Prod.fst h).symm
    simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne')]

/-- Integration against the lifted GMP kernel `Q((x, θ), dξ)` equals the transition-weighted sum
over successor modes `θ'` (used in `lem:gmp-equiv-algo`). -/
theorem integral_gmpKernel (s : MJLSState m n) (f : MJLSState m n → ℝ) :
    ∫ ξ, f ξ ∂(J.gmpKernel s) =
      ∑ θ' : Fin m, J.transition s.2 θ' * f (J.stateMatrix s.2 *ᵥ s.1, θ') := by
  change ∫ ξ, f ξ ∂(∑ θ' : Fin m, ENNReal.ofReal (J.transition s.2 θ') •
      Measure.dirac (J.stateMatrix s.2 *ᵥ s.1, θ')) = _
  rw [integral_finsetSum_measure (fun θ' _ ↦ Integrable.smul_measure (integrable_dirac (by simp))
    ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun θ' _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (J.transition_nonneg _ _),
    smul_eq_mul]

/-- The canonical path probability measure `Pr` on `S_J^ω` starting at initial state `s`,
constructed via `TauCeti.Probability.markovChainLaw` on `J.gmpKernel`. -/
noncomputable def pathMeasure (s : MJLSState m n) : Measure (ℕ → MJLSState m n) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s) J.gmpKernel

instance instIsProbabilityMeasurePathMeasure (s : MJLSState m n) :
    IsProbabilityMeasure (J.pathMeasure s) :=
  inferInstanceAs (IsProbabilityMeasure
    (TauCeti.Probability.markovChainLaw (Measure.dirac s) J.gmpKernel))

/-- Almost every trajectory under `J.pathMeasure s` is a valid infinite path starting at `s`. -/
theorem pathMeasure_ae_mem_infPaths (s : MJLSState m n) :
    ∀ᵐ ω ∂(J.pathMeasure s), ω ∈ J.infPaths s := by
  have h0 : ∀ᵐ ω ∂(J.pathMeasure s), ω 0 = s :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero J.gmpKernel s
  have hstep : ∀ i : ℕ, ∀ᵐ ω ∂(J.pathMeasure s),
      0 < J.transition (ω i).2 (ω (i + 1)).2 ∧
        (ω (i + 1)).1 = J.stateMatrix (ω i).2 *ᵥ (ω i).1 := by
    intro i
    let E : Set (MJLSState m n × MJLSState m n) :=
      {p | 0 < J.transition p.1.2 p.2.2 ∧ p.2.1 = J.stateMatrix p.1.2 *ᵥ p.1.1}
    have hE : MeasurableSet E := by
      have h1 : Measurable fun p : MJLSState m n × MJLSState m n ↦
          J.transition p.1.2 p.2.2 :=
        (Measurable.of_discrete (f := fun q : Fin m × Fin m ↦ J.transition q.1 q.2)).comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      have h2 : Measurable fun p : MJLSState m n × MJLSState m n ↦ p.2.1 :=
        measurable_fst.comp measurable_snd
      have h3 : Measurable fun p : MJLSState m n × MJLSState m n ↦
          J.stateMatrix p.1.2 *ᵥ p.1.1 :=
        J.continuous_stepMap.measurable.comp measurable_fst
      exact (measurableSet_lt measurable_const h1).inter (measurableSet_eq_fun h2 h3)
    have hmeasPair : Measurable fun ω : ℕ → MJLSState m n ↦ (ω i, ω (i + 1)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1))
    rw [ae_iff]
    have hpre : {ω : ℕ → MJLSState m n | ¬(0 < J.transition (ω i).2 (ω (i + 1)).2 ∧
        (ω (i + 1)).1 = J.stateMatrix (ω i).2 *ᵥ (ω i).1)} =
        (fun ω ↦ (ω i, ω (i + 1))) ⁻¹' Eᶜ := rfl
    rw [hpre, ← Measure.map_apply hmeasPair hE.compl,
      show (J.pathMeasure s).map (fun ω ↦ (ω i, ω (i + 1))) =
        ((J.pathMeasure s).map fun ω ↦ ω i) ⊗ₘ J.gmpKernel from
        TauCeti.Probability.markovChainLaw_map_pair_succ _ _ i]
    rw [Measure.compProd_apply hE.compl]
    refine lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hE.compl) |>.mpr ?_
    refine Filter.Eventually.of_forall fun u ↦ ?_
    change (∑ θ' : Fin m, ENNReal.ofReal (J.transition u.2 θ') •
      Measure.dirac (J.stateMatrix u.2 *ᵥ u.1, θ')) (Prod.mk u ⁻¹' Eᶜ) = 0
    have hslice : MeasurableSet (Prod.mk u ⁻¹' Eᶜ) := measurable_prodMk_left hE.compl
    rw [measure_finset_sum_apply]
    refine Finset.sum_eq_zero fun θ' _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hslice]
    by_cases hpos : 0 < J.transition u.2 θ'
    · simp [E, hpos]
    · have hzero : J.transition u.2 θ' = 0 :=
        le_antisymm (not_lt.mp hpos) (J.transition_nonneg u.2 θ')
      simp [hzero]
  filter_upwards [h0, ae_all_iff.mpr hstep] with ω hω0 hωstep
  exact ⟨hω0, hωstep⟩

/-- `Pr(Paths(x, θ)) = 1`. -/
theorem pathMeasure_infPaths (s : MJLSState m n) :
    J.pathMeasure s (J.infPaths s) = 1 := by
  have hcompl : J.pathMeasure s (J.infPaths s)ᶜ = 0 := by
    have hae := J.pathMeasure_ae_mem_infPaths s
    rw [ae_iff] at hae
    exact hae
  have hEq : J.infPaths s =
      (fun ω : ℕ → MJLSState m n ↦ ω 0) ⁻¹' {s} ∩ {ω | J.IsValidInfPath ω} := by
    ext ω
    simp [infPaths]
  have hmeas : MeasurableSet (J.infPaths s) := by
    rw [hEq]
    exact (measurable_pi_apply 0 (measurableSet_singleton s)).inter J.measurableSet_isValidInfPath
  have huniv := measure_univ (μ := J.pathMeasure s)
  rw [← Set.union_compl_self (J.infPaths s), measure_union disjoint_compl_right hmeas.compl,
    hcompl, add_zero] at huniv
  exact huniv

/-- Probability of any finite-path cylinder set `Cyl((x_0, θ_0)...(x_k, θ_k))` starting at `s`
equals `∏_{i=0}^{k-1} P(θ_i, θ_{i+1})` (`main.tex` Section 2). -/
theorem pathMeasure_cylinder {k : ℕ} {s : MJLSState m n} {π : Fin (k + 1) → MJLSState m n}
    (hπ : π ∈ J.finPaths k s) :
    J.pathMeasure s (J.cylinder π) = ENNReal.ofReal (J.modeProb (fun i ↦ (π i).2)) := by
  let pref : (ℕ → MJLSState m n) → (Fin (k + 1) → MJLSState m n) :=
    fun ω i ↦ ω i.1
  have hprefMeas : Measurable pref := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hAe : J.cylinder π =ᵐ[J.pathMeasure s] pref ⁻¹' {π} := by
    filter_upwards [J.pathMeasure_ae_mem_infPaths s] with ω hω
    change (ω ∈ J.cylinder π) ↔ (pref ω ∈ ({π} : Set _))
    simp only [cylinder, Set.mem_ofPred_eq, Set.mem_singleton_iff, pref]
    constructor
    · intro h; funext i; exact h.2 i
    · intro h; exact ⟨hω.2, fun i ↦ congrFun h i⟩
  rw [measure_congr hAe, ← Measure.map_apply hprefMeas (measurableSet_singleton π)]
  rw [show (J.pathMeasure s).map pref {π} =
      Measure.dirac s {π 0} * ∏ i : Fin k, J.gmpKernel (π i.castSucc) {π i.succ} from
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton _ _ k π]
  rw [hπ.1, Measure.dirac_apply' _ (measurableSet_singleton s), Set.indicator_of_mem rfl,
    Pi.one_apply, one_mul]
  have hprod : ∏ i : Fin k, J.gmpKernel (π i.castSucc) {π i.succ} =
      ∏ i : Fin k, ENNReal.ofReal (J.transition (π i.castSucc).2 (π i.succ).2) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [J.gmpKernel_apply_singleton]
    simp [(hπ.2 i).2]
  rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ J.transition_nonneg _ _)]
  rfl

/-- One-step Markov disintegration of `J.pathMeasure s` for shift-measurable events. -/
theorem pathMeasure_step (s : MJLSState m n) {E : Set (ℕ → MJLSState m n)}
    (hE : MeasurableSet E) :
    J.pathMeasure s {ω | (fun t ↦ ω (t + 1)) ∈ E} =
      ∑ θ' : Fin m, ENNReal.ofReal (J.transition s.2 θ') *
        J.pathMeasure (J.stateMatrix s.2 *ᵥ s.1, θ') E := by
  have hshiftMeas : Measurable (TauCeti.Probability.shift (MJLSState m n)) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + 1)
  have hstep1 : J.pathMeasure s {ω | (fun t ↦ ω (t + 1)) ∈ E} =
      ((J.pathMeasure s).map (TauCeti.Probability.shift (MJLSState m n))) E :=
    (Measure.map_apply hshiftMeas hE).symm
  have hlaw : (J.pathMeasure s).map (TauCeti.Probability.shift (MJLSState m n)) =
      TauCeti.Probability.markovChainLaw (J.gmpKernel s) J.gmpKernel := by
    have h1 := Measure.markovChainLaw_map_shift_iterate (ν := Measure.dirac s)
      (κ := J.gmpKernel) 1
    simp only [Function.iterate_one, pow_one] at h1
    change (TauCeti.Probability.markovChainLaw (Measure.dirac s) J.gmpKernel).map
        (TauCeti.Probability.shift (MJLSState m n)) = _
    rw [h1, Measure.dirac_bind (Kernel.measurable _)]
  rw [hstep1, hlaw, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE J.gmpKernel.markovChainKernel.aemeasurable]
  change ∫⁻ u, J.gmpKernel.markovChainKernel u E ∂(∑ θ' : Fin m,
      ENNReal.ofReal (J.transition s.2 θ') • Measure.dirac (J.stateMatrix s.2 *ᵥ s.1, θ')) = _
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun θ' _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_coe _ hE),
    ProbabilityTheory.Kernel.markovChainKernel_apply]
  rfl

/-- Mode-restricted first moment `E_{(x, θ)}[x(k) | θ(k) = θ']` (`main.tex` Section 2.1). -/
def condFirstMoment (s : MJLSState m n) (k : ℕ) (θ' : Fin m) : Fin n → ℝ :=
  ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2 ∧ θs (Fin.last k) = θ',
    J.modeProb θs • J.evolveState s.1 θs (Fin.last k)

/-- Expanded mode-sequence sum formula for `condFirstMoment`. -/
theorem condFirstMoment_eq_sum_modes (s : MJLSState m n) (k : ℕ) (θ' : Fin m) :
    J.condFirstMoment s k θ' =
      ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2 ∧ θs (Fin.last k) = θ',
        J.modeProb θs • J.evolveState s.1 θs (Fin.last k) := by
  unfold condFirstMoment; rfl

/-- First moment `E_{(x, θ)}[x(k)]` at time `k` (`main.tex` Section 2.1). -/
def firstMoment (s : MJLSState m n) (k : ℕ) : Fin n → ℝ :=
  ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2,
    J.modeProb θs • J.evolveState s.1 θs (Fin.last k)

/-- Mode-restricted uncentred second moment `V_{(x, θ)}[x(k) | θ(k) = θ']` (`main.tex`
Section 2.1). -/
def condSecondMoment (s : MJLSState m n) (k : ℕ) (θ' : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2 ∧ θs (Fin.last k) = θ',
    J.modeProb θs •
      Matrix.vecMulVec (J.evolveState s.1 θs (Fin.last k)) (J.evolveState s.1 θs (Fin.last k))

/-- Expanded mode-sequence sum formula for `condSecondMoment`. -/
theorem condSecondMoment_eq_sum_modes (s : MJLSState m n) (k : ℕ) (θ' : Fin m) :
    J.condSecondMoment s k θ' =
      ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2 ∧ θs (Fin.last k) = θ',
        J.modeProb θs •
          Matrix.vecMulVec (J.evolveState s.1 θs (Fin.last k))
            (J.evolveState s.1 θs (Fin.last k)) := by
  unfold condSecondMoment; rfl

/-- Uncentred second moment `V_{(x, θ)}[x(k)]` at time `k` (`main.tex` Section 2.1). -/
def secondMoment (s : MJLSState m n) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2,
    J.modeProb θs •
      Matrix.vecMulVec (J.evolveState s.1 θs (Fin.last k)) (J.evolveState s.1 θs (Fin.last k))

/-- `firstMoment` equals the exact finite-path sum over `Paths_k(s)` from `main.tex` Section 2.1
(valid paths with strictly positive transitions). -/
theorem firstMoment_eq_sum_finPaths (s : MJLSState m n) (k : ℕ) :
    J.firstMoment s k =
      ∑ π ∈ (J.finite_finPaths k s).toFinset,
        J.modeProb (fun i ↦ (π i).2) • (π (Fin.last k)).1 := by
  classical
  unfold firstMoment
  have hfilter :
      ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2,
        J.modeProb θs • J.evolveState s.1 θs (Fin.last k) =
      ∑ θs : Fin (k + 1) → Fin m with
          θs 0 = s.2 ∧ ∀ i : Fin k, 0 < J.transition (θs i.castSucc) (θs i.succ),
        J.modeProb θs • J.evolveState s.1 θs (Fin.last k) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro θs hθs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs ⊢
      exact hθs.1
    · intro θs hθs hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs hnot
      have hex : ∃ i : Fin k, ¬(0 < J.transition (θs i.castSucc) (θs i.succ)) := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hθs, hall⟩
      rcases hex with ⟨i, hi⟩
      have hzero : J.transition (θs i.castSucc) (θs i.succ) = 0 :=
        le_antisymm (not_lt.mp hi) (J.transition_nonneg _ _)
      have hprob : J.modeProb θs = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      simp [hprob]
  rw [hfilter]
  refine Finset.sum_bij (fun θs _ ↦ J.finPathOfModes s.1 θs) ?_ ?_ ?_ ?_
  · intro θs hθs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, fun i ↦ ⟨hθs.2 i, J.evolveState_succ s.1 θs i⟩⟩
    exact Prod.ext (J.evolveState_zero s.1 θs) hθs.1
  · intro θ₁ _ θ₂ _ heq
    funext i
    exact congrArg (fun π ↦ (π i).2) heq
  · intro π hπ
    rw [Set.Finite.mem_toFinset] at hπ
    refine ⟨fun i ↦ (π i).2, ?_, (J.eq_finPathOfModes_of_mem_finPaths hπ).symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨congrArg Prod.snd hπ.1, fun i ↦ (hπ.2 i).1⟩
  · intro θs _
    rfl

/-- `secondMoment` equals the exact finite-path sum over `Paths_k(s)` from `main.tex`
Section 2.1. -/
theorem secondMoment_eq_sum_finPaths (s : MJLSState m n) (k : ℕ) :
    J.secondMoment s k =
      ∑ π ∈ (J.finite_finPaths k s).toFinset,
        J.modeProb (fun i ↦ (π i).2) • Matrix.vecMulVec (π (Fin.last k)).1 (π (Fin.last k)).1 := by
  classical
  unfold secondMoment
  have hfilter :
      ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2,
        J.modeProb θs •
          Matrix.vecMulVec (J.evolveState s.1 θs (Fin.last k))
            (J.evolveState s.1 θs (Fin.last k)) =
      ∑ θs : Fin (k + 1) → Fin m with
          θs 0 = s.2 ∧ ∀ i : Fin k, 0 < J.transition (θs i.castSucc) (θs i.succ),
        J.modeProb θs •
          Matrix.vecMulVec (J.evolveState s.1 θs (Fin.last k))
            (J.evolveState s.1 θs (Fin.last k)) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro θs hθs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs ⊢
      exact hθs.1
    · intro θs hθs hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs hnot
      have hex : ∃ i : Fin k, ¬(0 < J.transition (θs i.castSucc) (θs i.succ)) := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hθs, hall⟩
      rcases hex with ⟨i, hi⟩
      have hzero : J.transition (θs i.castSucc) (θs i.succ) = 0 :=
        le_antisymm (not_lt.mp hi) (J.transition_nonneg _ _)
      have hprob : J.modeProb θs = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      simp [hprob]
  rw [hfilter]
  refine Finset.sum_bij (fun θs _ ↦ J.finPathOfModes s.1 θs) ?_ ?_ ?_ ?_
  · intro θs hθs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, fun i ↦ ⟨hθs.2 i, J.evolveState_succ s.1 θs i⟩⟩
    exact Prod.ext (J.evolveState_zero s.1 θs) hθs.1
  · intro θ₁ _ θ₂ _ heq
    funext i
    exact congrArg (fun π ↦ (π i).2) heq
  · intro π hπ
    rw [Set.Finite.mem_toFinset] at hπ
    refine ⟨fun i ↦ (π i).2, ?_, (J.eq_finPathOfModes_of_mem_finPaths hπ).symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨congrArg Prod.snd hπ.1, fun i ↦ (hπ.2 i).1⟩
  · intro θs _
    rfl

/-- Summing conditional first moments over all terminal modes recovers `E_{(x, θ)}[x(k)]`. -/
theorem sum_condFirstMoment (s : MJLSState m n) (k : ℕ) :
    ∑ θ' : Fin m, J.condFirstMoment s k θ' = J.firstMoment s k := by
  classical
  unfold condFirstMoment firstMoment
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun θs : Fin (k + 1) → Fin m ↦ θs (Fin.last k))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun θ' _ ↦ ?_
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext θs
  simp [and_comm]

/-- Summing conditional second moments over all terminal modes recovers `V_{(x, θ)}[x(k)]`. -/
theorem sum_condSecondMoment (s : MJLSState m n) (k : ℕ) :
    ∑ θ' : Fin m, J.condSecondMoment s k θ' = J.secondMoment s k := by
  classical
  unfold condSecondMoment secondMoment
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun θs : Fin (k + 1) → Fin m ↦ θs (Fin.last k))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun θ' _ ↦ ?_
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext θs
  simp [and_comm]

/-- Every uncentred second moment matrix is symmetric. -/
theorem secondMoment_transpose (s : MJLSState m n) (k : ℕ) :
    (J.secondMoment s k)ᵀ = J.secondMoment s k := by
  unfold secondMoment
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun θs _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- At time `0`, `E_{(x, θ)}[x(0) | θ(0) = θ'] = x` if `θ' = θ` and `0` otherwise. -/
theorem condFirstMoment_zero (s : MJLSState m n) (θ' : Fin m) :
    J.condFirstMoment s 0 θ' = if θ' = s.2 then s.1 else 0 := by
  classical
  unfold condFirstMoment modeProb
  split_ifs with h
  · rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ s.2)]
    · simp
    · intro θs hθs hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
      exfalso
      apply hne
      funext i
      rw [Fin.eq_zero i]
      exact hθs.1
    · intro hnot
      exfalso
      apply hnot
      simp [h]
  · refine Finset.sum_eq_zero fun θs hθs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
    exact absurd (hθs.2.symm.trans hθs.1) h

/-- At time `0`, `V_{(x, θ)}[x(0) | θ(0) = θ'] = x xᵀ` if `θ' = θ` and `0` otherwise. -/
theorem condSecondMoment_zero (s : MJLSState m n) (θ' : Fin m) :
    J.condSecondMoment s 0 θ' = if θ' = s.2 then Matrix.vecMulVec s.1 s.1 else 0 := by
  classical
  unfold condSecondMoment modeProb
  split_ifs with h
  · rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ s.2)]
    · simp
    · intro θs hθs hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
      exfalso
      apply hne
      funext i
      rw [Fin.eq_zero i]
      exact hθs.1
    · intro hnot
      exfalso
      apply hnot
      simp [h]
  · refine Finset.sum_eq_zero fun θs hθs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
    exact absurd (hθs.2.symm.trans hθs.1) h

/-- At time `0`, `E_{(x, θ)}[x(0)] = x`. -/
@[simp]
theorem firstMoment_zero (s : MJLSState m n) : J.firstMoment s 0 = s.1 := by
  rw [← J.sum_condFirstMoment s 0]
  simp [J.condFirstMoment_zero]

/-- At time `0`, `V_{(x, θ)}[x(0)] = x xᵀ`. -/
@[simp]
theorem secondMoment_zero (s : MJLSState m n) :
    J.secondMoment s 0 = Matrix.vecMulVec s.1 s.1 := by
  rw [← J.sum_condSecondMoment s 0]
  simp [J.condSecondMoment_zero]

/-- Mode-sum expression for `firstMoment`. -/
theorem firstMoment_eq_sum_modes (s : MJLSState m n) (k : ℕ) :
    J.firstMoment s k =
      ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2,
        J.modeProb θs • J.evolveState s.1 θs (Fin.last k) := by
  unfold firstMoment; rfl

/-- Mode-sum expression for `secondMoment`. -/
theorem secondMoment_eq_sum_modes (s : MJLSState m n) (k : ℕ) :
    J.secondMoment s k =
      ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2,
        J.modeProb θs •
          Matrix.vecMulVec (J.evolveState s.1 θs (Fin.last k))
            (J.evolveState s.1 θs (Fin.last k)) := by
  unfold secondMoment; rfl

/-- Appending a terminal mode `θ'` preserves earlier continuous states along `evolveState`. -/
theorem evolveState_snoc (x : Fin n → ℝ) {k : ℕ}
    (θs : Fin (k + 1) → Fin m) (θ' : Fin m) (i : Fin (k + 1)) :
    J.evolveState x (Fin.snoc (α := fun _ ↦ Fin m) θs θ') i.castSucc = J.evolveState x θs i := by
  rcases i with ⟨t, ht⟩
  induction t with
  | zero =>
    have h1 : (⟨0, ht⟩ : Fin (k + 1)).castSucc = 0 := rfl
    have h2 : (⟨0, ht⟩ : Fin (k + 1)) = 0 := rfl
    rw [h1, h2, J.evolveState_zero, J.evolveState_zero]
  | succ t ih =>
    have ht' : t < k := Nat.lt_of_succ_lt_succ ht
    have hL : (⟨t + 1, ht⟩ : Fin (k + 1)).castSucc =
        (⟨t, Nat.lt_succ_of_lt ht'⟩ : Fin (k + 1)).succ := rfl
    have hR : (⟨t + 1, ht⟩ : Fin (k + 1)) = (⟨t, ht'⟩ : Fin k).succ := rfl
    rw [hL, J.evolveState_succ, hR, J.evolveState_succ]
    have hcast : (⟨t, Nat.lt_succ_of_lt ht'⟩ : Fin (k + 1)).castSucc =
        (⟨t, ht'⟩ : Fin k).castSucc.castSucc := rfl
    have hcast' : (⟨t, ht'⟩ : Fin k).castSucc = ⟨t, Nat.lt_of_succ_lt ht⟩ := rfl
    rw [hcast, Fin.snoc_castSucc (α := fun _ ↦ Fin m), hcast', ih (Nat.lt_of_succ_lt ht)]

/-- Appending a terminal mode `θ'` multiplies `modeProb` by the last transition probability. -/
theorem modeProb_snoc {k : ℕ} (θs : Fin (k + 1) → Fin m) (θ' : Fin m) :
    J.modeProb (Fin.snoc (α := fun _ ↦ Fin m) θs θ') =
      J.modeProb θs * J.transition (θs (Fin.last k)) θ' := by
  unfold modeProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h2 : (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := rfl
    rw [Fin.snoc_castSucc (α := fun _ ↦ Fin m), h2, Fin.snoc_castSucc (α := fun _ ↦ Fin m)]
  · have h2 : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
    rw [Fin.snoc_castSucc (α := fun _ ↦ Fin m), h2, Fin.snoc_last (α := fun _ ↦ Fin m)]

/-- Step recurrence for conditional first moments (`main.tex` Section 2.1):
`E_{(x,θ)}[x(k+1) | θ(k+1) = j] = ∑_i P(i, j) · A_i · E_{(x,θ)}[x(k) | θ(k) = i]`. -/
theorem condFirstMoment_succ (s : MJLSState m n) (k : ℕ) (j : Fin m) :
    J.condFirstMoment s (k + 1) j =
      ∑ i : Fin m, J.transition i j • (J.stateMatrix i *ᵥ J.condFirstMoment s k i) := by
  classical
  unfold condFirstMoment
  have hbij :
      ∑ θs : Fin (k + 2) → Fin m with θs 0 = s.2 ∧ θs (Fin.last (k + 1)) = j,
        J.modeProb θs • J.evolveState s.1 θs (Fin.last (k + 1)) =
      ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2,
        J.modeProb (Fin.snoc (α := fun _ ↦ Fin m) θs j) •
          J.evolveState s.1 (Fin.snoc (α := fun _ ↦ Fin m) θs j) (Fin.last (k + 1)) := by
    refine (Finset.sum_bij (fun θs _ ↦ Fin.snoc (α := fun _ ↦ Fin m) θs j) ?_ ?_ ?_ ?_).symm
    · intro θs hθs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs ⊢
      refine ⟨?_, Fin.snoc_last (α := fun _ ↦ Fin m) _ _⟩
      have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc (α := fun _ ↦ Fin m)]
      exact hθs
    · intro θ₁ _ θ₂ _ heq
      funext i
      have hi := congrFun heq i.castSucc
      simpa [Fin.snoc_castSucc] using hi
    · intro θs hθs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
      refine ⟨Fin.init θs, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.init]
        exact hθs.1
      · rw [← hθs.2]
        exact Fin.snoc_init_self θs
    · intro _ _; rfl
  rw [hbij]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun θs : Fin (k + 1) → Fin m ↦ θs (Fin.last k))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr ?_ ?_
  · ext θs; simp [and_comm]
  · intro θs hθs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
    have hlast : J.evolveState s.1 (Fin.snoc (α := fun _ ↦ Fin m) θs j) (Fin.last (k + 1)) =
        J.stateMatrix i *ᵥ J.evolveState s.1 θs (Fin.last k) := by
      have hstep := J.evolveState_succ s.1 (Fin.snoc (α := fun _ ↦ Fin m) θs j) (Fin.last k)
      have hsucc : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
      rw [hsucc] at hstep
      rw [hstep, Fin.snoc_castSucc (α := fun _ ↦ Fin m), J.evolveState_snoc, hθs.2]
    rw [hlast, J.modeProb_snoc, hθs.2, Matrix.mulVec_smul, smul_smul, mul_comm (J.modeProb θs)]

/-- Step recurrence for conditional second moments (`main.tex` Section 2.1):
`V_{(x,θ)}[x(k+1) | θ(k+1) = j] = ∑_i P(i, j) · A_i · V_{(x,θ)}[x(k) | θ(k) = i] · A_iᵀ`. -/
theorem condSecondMoment_succ (s : MJLSState m n) (k : ℕ) (j : Fin m) :
    J.condSecondMoment s (k + 1) j =
      ∑ i : Fin m,
        J.transition i j •
          (J.stateMatrix i * J.condSecondMoment s k i * (J.stateMatrix i)ᵀ) := by
  classical
  unfold condSecondMoment
  have hbij :
      ∑ θs : Fin (k + 2) → Fin m with θs 0 = s.2 ∧ θs (Fin.last (k + 1)) = j,
        J.modeProb θs •
          Matrix.vecMulVec (J.evolveState s.1 θs (Fin.last (k + 1)))
            (J.evolveState s.1 θs (Fin.last (k + 1))) =
      ∑ θs : Fin (k + 1) → Fin m with θs 0 = s.2,
        J.modeProb (Fin.snoc (α := fun _ ↦ Fin m) θs j) •
          Matrix.vecMulVec
            (J.evolveState s.1 (Fin.snoc (α := fun _ ↦ Fin m) θs j) (Fin.last (k + 1)))
            (J.evolveState s.1 (Fin.snoc (α := fun _ ↦ Fin m) θs j) (Fin.last (k + 1))) := by
    refine (Finset.sum_bij (fun θs _ ↦ Fin.snoc (α := fun _ ↦ Fin m) θs j) ?_ ?_ ?_ ?_).symm
    · intro θs hθs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs ⊢
      refine ⟨?_, Fin.snoc_last (α := fun _ ↦ Fin m) _ _⟩
      have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc (α := fun _ ↦ Fin m)]
      exact hθs
    · intro θ₁ _ θ₂ _ heq
      funext i
      have hi := congrFun heq i.castSucc
      simpa [Fin.snoc_castSucc] using hi
    · intro θs hθs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
      refine ⟨Fin.init θs, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.init]
        exact hθs.1
      · rw [← hθs.2]
        exact Fin.snoc_init_self θs
    · intro _ _; rfl
  rw [hbij]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun θs : Fin (k + 1) → Fin m ↦ θs (Fin.last k))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr ?_ ?_
  · ext θs; simp [and_comm]
  · intro θs hθs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθs
    have hlast : J.evolveState s.1 (Fin.snoc (α := fun _ ↦ Fin m) θs j) (Fin.last (k + 1)) =
        J.stateMatrix i *ᵥ J.evolveState s.1 θs (Fin.last k) := by
      have hstep := J.evolveState_succ s.1 (Fin.snoc (α := fun _ ↦ Fin m) θs j) (Fin.last k)
      have hsucc : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
      rw [hsucc] at hstep
      rw [hstep, Fin.snoc_castSucc (α := fun _ ↦ Fin m), J.evolveState_snoc, hθs.2]
    rw [hlast, J.modeProb_snoc, hθs.2]
    have hvv : Matrix.vecMulVec (J.stateMatrix i *ᵥ J.evolveState s.1 θs (Fin.last k))
          (J.stateMatrix i *ᵥ J.evolveState s.1 θs (Fin.last k)) =
        J.stateMatrix i *
          Matrix.vecMulVec (J.evolveState s.1 θs (Fin.last k))
            (J.evolveState s.1 θs (Fin.last k)) *
          (J.stateMatrix i)ᵀ := by
      ext r c
      simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hvv, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (J.modeProb θs)]

/-- The first-moment propagation operator
`B_J = (Pᵀ ⊗ I_n) · blkdiag(A_1, ..., A_m)` (`main.tex` Section 2.1). -/
def meanOp : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  (J.transitionᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * blkdiag J.stateMatrix

/-- The second-moment propagation operator
`T_J = (Pᵀ ⊗ I_{n²}) · blkdiag(A_1 ⊗ A_1, ..., A_m ⊗ A_m)` (`main.tex` Section 2.1). -/
def secondMomentOp : Matrix (Fin m × (Fin n × Fin n)) (Fin m × (Fin n × Fin n)) ℝ :=
  (J.transitionᵀ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)) *
    blkdiag (fun θ ↦ J.stateMatrix θ ⊗ₖ J.stateMatrix θ)

/-- Entry formula for `B_J`: `B_J (j, r) (i, c) = P(i, j) * A_i(r, c)`. -/
theorem meanOp_apply (j i : Fin m) (r c : Fin n) :
    J.meanOp (j, r) (i, c) = J.transition i j * J.stateMatrix i r c := by
  unfold meanOp
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · simp [blkdiag_apply]
    · intro s _ hs
      simp [blkdiag_apply, hs.symm]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [blkdiag_apply, hi']
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Entry formula for `T_J`:
`T_J (j, (r₁, r₂)) (i, (c₁, c₂)) = P(i, j) * A_i(r₁, c₁) * A_i(r₂, c₂)`. -/
theorem secondMomentOp_apply (j i : Fin m) (r c : Fin n × Fin n) :
    J.secondMomentOp (j, r) (i, c) =
      J.transition i j * (J.stateMatrix i r.1 c.1 * J.stateMatrix i r.2 c.2) := by
  unfold secondMomentOp
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · simp [blkdiag_apply]
    · intro s _ hs
      simp [blkdiag_apply, hs.symm]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [blkdiag_apply, hi']
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Multiplying a stacked mode-vector by `B_J` performs the conditional first-moment step. -/
theorem meanOp_mulVec (v : Fin m × Fin n → ℝ) (j : Fin m) (r : Fin n) :
    (J.meanOp *ᵥ v) (j, r) =
      ∑ i : Fin m, J.transition i j * (J.stateMatrix i *ᵥ fun c ↦ v (i, c)) r := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, J.meanOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Multiplying a stacked vectorized mode-matrix by `T_J` performs the conditional second-moment
step. -/
theorem secondMomentOp_mulVec (v : Fin m × (Fin n × Fin n) → ℝ) (j : Fin m) (r : Fin n × Fin n) :
    (J.secondMomentOp *ᵥ v) (j, r) =
      ∑ i : Fin m,
        J.transition i j *
          ((J.stateMatrix i ⊗ₖ J.stateMatrix i) *ᵥ fun c ↦ v (i, c)) r := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, J.secondMomentOp_apply,
    Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  ring

/-- Stacked conditional first moments evolve by powers of `B_J`:
`((B_J^k) *ᵥ (e_θ ⊗ x)) (j, r) = E_{(x,θ)}[x(k) | θ(k) = j]_r`. -/
theorem meanOp_pow_mulVec_modeKronVec (s : MJLSState m n) (k : ℕ) (j : Fin m) (r : Fin n) :
    ((J.meanOp ^ k) *ᵥ modeKronVec s.2 s.1) (j, r) = J.condFirstMoment s k j r := by
  induction k generalizing j r with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, modeKronVec_apply, J.condFirstMoment_zero]
    split_ifs <;> rfl
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, J.meanOp_mulVec, J.condFirstMoment_succ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    ext c
    exact ih i c

/-- Stacked vectorized conditional second moments evolve by powers of `T_J`. -/
theorem secondMomentOp_pow_mulVec_modeKronVec (s : MJLSState m n) (k : ℕ) (j : Fin m)
    (r : Fin n × Fin n) :
    ((J.secondMomentOp ^ k) *ᵥ modeKronVec s.2 (matVec (Matrix.vecMulVec s.1 s.1))) (j, r) =
      matVec (J.condSecondMoment s k j) r := by
  induction k generalizing j r with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, modeKronVec_apply, matVec_apply, J.condSecondMoment_zero]
    split_ifs
    · rw [matVec_apply]
    · rfl
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, J.secondMomentOp_mulVec, J.condSecondMoment_succ]
    simp only [matVec_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hfun : (fun c ↦ ((J.secondMomentOp ^ k) *ᵥ
        modeKronVec s.2 (matVec (Matrix.vecMulVec s.1 s.1))) (i, c)) =
        matVec (J.condSecondMoment s k i) := by
      ext c
      exact ih i c
    rw [hfun, ← matVec_mul_mul_transpose, matVec_apply]

/-- Eq. (2) (`eq:exp-via-bj`):
`E_{(x,θ)}[x(k)] = sum^{mn}_n (B_J^k (e_θ ⊗ x))`. -/
theorem firstMoment_eq_blockSum_meanOp_pow (s : MJLSState m n) (k : ℕ) :
    J.firstMoment s k = blockSum ((J.meanOp ^ k) *ᵥ modeKronVec s.2 s.1) := by
  ext r
  rw [← J.sum_condFirstMoment s k, Finset.sum_apply, blockSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (J.meanOp_pow_mulVec_modeKronVec s k j r).symm

/-- Second-moment counterpart of Eq. (2):
`vec(V_{(x,θ)}[x(k)]) = sum^{mn²}_{n²} (T_J^k (e_θ ⊗ vec(x xᵀ)))`. -/
theorem matVec_secondMoment_eq_blockSum_secondMomentOp_pow (s : MJLSState m n) (k : ℕ) :
    matVec (J.secondMoment s k) =
      blockSum ((J.secondMomentOp ^ k) *ᵥ modeKronVec s.2 (matVec (Matrix.vecMulVec s.1 s.1))) := by
  ext ⟨r₁, r₂⟩
  rw [← J.sum_condSecondMoment s k, matVec_apply, Matrix.sum_apply, blockSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (J.secondMomentOp_pow_mulVec_modeKronVec s k j (r₁, r₂)).symm

end MJLS

end Papers.arxiv_2606_24880
