module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1005_2442.IndependenceAndBlocks

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Batch Information Formulation and Kalman Filter Equivalence

Batch linear-Gaussian measurement stacking and exact batch maximum-likelihood / Kalman
filter covariance and state-estimate equivalence for invertible
linear systems in Yilin Mo and Bruno Sinopoli, *Towards Finding the Critical Value for Kalman
Filtering with Intermittent Observations* (`arXiv:1005.2442v1`, Section V.A).

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- **Stacked batch operators**:
  `batchF`, `batchG`, `batchT`, `ActiveBatchRow`, `batchGamma`, `batchTildeT`, `batchQBlk`,
  `batchRBlk`, `batchNoiseCov`, `batchMaskedNoiseCov`, `batchTildeTGram`,
  `batchTildeTGram_eq_sum`, `batchInfoMatrix`, `batchFilterGain`.
- **Measurement relations & positivity**:
  `batchStateSeq`, `batchMeasurementRelation`, `batchLinearForm`, `posDef_batchNoiseCov`,
  `posDef_batchMaskedNoiseCov`, `posDef_batchInfoMatrix`.
- **Batch ML / Kalman equivalence & errata witness**:
  `kalmanFilterState`, `intermittentRiccati_eq_batchInfoMatrix_inv`,
  `batchEstimate_eq_kalmanFilterState`, `lemma_kalmanerror`,
  `kalmangain_untilded_counterexample`.

## Source correspondence

`journal2009kalman.tex` (Section V.A, lines 340–476):
- `\eqref{eq:relationloss}`–`\eqref{eq:linearform}`: `batchF`, `batchG`, `batchT`, `batchGamma`,
  `batchTildeT`, `batchNoiseCov`, `batchMaskedNoiseCov`, `batchTildeTGram_eq_sum`,
  `batchMeasurementRelation`, `batchLinearForm`.
- `\label{lemma:kalmanerror}`, `\eqref{eq:kalmangain}`, `\eqref{eq:kalmanerror}`:
  `intermittentRiccati_eq_batchInfoMatrix_inv`, `batchEstimate_eq_kalmanFilterState`,
  `lemma_kalmanerror`.

## Formalization Notes

In `journal2009kalman.tex` (line 439, `arXiv:1005.2442v1`), `\eqref{eq:kalmangain}` omits the
tilde on `T_k^H` before `\mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1} \widetilde Y_k`; the
dimensionally consistent factor is `\widetilde T_k^H`, witnessed by
`kalmangain_untilded_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter Matrix ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Topology

/-! ### 1. Stacked Batch Matrices and Measurement Identities -/

section BatchDefinitions

/-- Backward-shift lower-triangular process-noise matrix `F_k`, indexed on `Fin (k + 1) × n`:
block `(r, c)` is `A⁻¹ ^ (r - c + 1)` for `c ≤ r` and `0` for `r < c` (index `r = 0` corresponds
to time `k`, index `k` to time `0`). -/
noncomputable def batchF {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (k : ℕ) : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) 𝕜 :=
  Matrix.of fun r c ↦ if c.1 ≤ r.1 then (A⁻¹ ^ (r.1.1 - c.1.1 + 1)) r.2 c.2 else 0
lemma batchF_def {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜] (A : Matrix n n 𝕜)
    (k : ℕ) : batchF A k =
      Matrix.of fun r c ↦ if c.1 ≤ r.1 then (A⁻¹ ^ (r.1.1 - c.1.1 + 1)) r.2 c.2 else 0 := rfl
@[simp, grind =] lemma batchF_apply {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (k : ℕ) (r c : Fin (k + 1) × n) :
    batchF A k r c = if c.1 ≤ r.1 then (A⁻¹ ^ (r.1.1 - c.1.1 + 1)) r.2 c.2 else 0 := rfl

/-- Observation-stacking matrix `G_k` mapping `(Fin (k + 1) × n)` process shocks to
`(Fin (k + 1) × m) ⊕ n`: diagonal blocks `C` on `Fin (k + 1) × m` and `I_n` on the terminal `k`-th
block for the initial-state row `Sum.inr`. -/
def batchG {n m 𝕜 : Type*} [Zero 𝕜] [One 𝕜] [DecidableEq n] (C : Matrix m n 𝕜) (k : ℕ) :
    Matrix ((Fin (k + 1) × m) ⊕ n) (Fin (k + 1) × n) 𝕜 :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl (i, a) => if i = c.1 then C a c.2 else 0
    | Sum.inr a => if c.1.1 = k then (1 : Matrix n n 𝕜) a c.2 else 0
lemma batchG_def {n m 𝕜 : Type*} [Zero 𝕜] [One 𝕜] [DecidableEq n] (C : Matrix m n 𝕜) (k : ℕ) :
    batchG C k = Matrix.of fun r c ↦ match r with
      | Sum.inl (i, a) => if i = c.1 then C a c.2 else 0
      | Sum.inr a => if c.1.1 = k then (1 : Matrix n n 𝕜) a c.2 else 0 := rfl

@[simp, grind =] lemma batchG_inl {n m 𝕜 : Type*} [Zero 𝕜] [One 𝕜] [DecidableEq n]
    (C : Matrix m n 𝕜) (k : ℕ) (i : Fin (k + 1)) (a : m) (c : Fin (k + 1) × n) :
    batchG C k (Sum.inl (i, a)) c = if i = c.1 then C a c.2 else 0 := rfl
@[simp, grind =] lemma batchG_inr {n m 𝕜 : Type*} [Zero 𝕜] [One 𝕜] [DecidableEq n]
    (C : Matrix m n 𝕜) (k : ℕ) (a : n) (c : Fin (k + 1) × n) :
    batchG C k (Sum.inr a) c = if c.1.1 = k then (1 : Matrix n n 𝕜) a c.2 else 0 := rfl

/-- Batch state-to-measurement regressor matrix `T_k`: blocks `C * A⁻¹ ^ (i + 1)` for
`i : Fin (k + 1)` (time `k - i`) and terminal prior block `A⁻¹ ^ (k + 1)`. -/
noncomputable def batchT {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (k : ℕ) : Matrix ((Fin (k + 1) × m) ⊕ n) n 𝕜 :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl (i, a) => (C * A⁻¹ ^ (i.1 + 1)) a c | Sum.inr a => (A⁻¹ ^ (k + 1)) a c
lemma batchT_def {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜] (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) (k : ℕ) : batchT A C k = Matrix.of fun r c ↦ match r with
      | Sum.inl (i, a) => (C * A⁻¹ ^ (i.1 + 1)) a c | Sum.inr a => (A⁻¹ ^ (k + 1)) a c := rfl
@[simp, grind =] lemma batchT_inl {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (k : ℕ) (i : Fin (k + 1)) (a : m) (c : n) :
    batchT A C k (Sum.inl (i, a)) c = (C * A⁻¹ ^ (i.1 + 1)) a c := rfl
@[simp, grind =] lemma batchT_inr {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (k : ℕ) (a c : n) :
    batchT A C k (Sum.inr a) c = (A⁻¹ ^ (k + 1)) a c := rfl

/-- Boolean indicator selecting active rows in `\Gamma_k`: observation `(i, a)` is active iff
`γ (k - i) = true`, and prior rows `Sum.inr a` are always active. -/
def batchActivePred {m n : Type*} (γ : ℕ → Bool) (k : ℕ) : (Fin (k + 1) × m) ⊕ n → Bool
  | Sum.inl (i, _) => γ (k - i.1) | Sum.inr _ => true
lemma batchActivePred_def {m n : Type*} (γ : ℕ → Bool) (k : ℕ) :
    batchActivePred (m := m) (n := n) γ k = fun r ↦ match r with
      | Sum.inl (i, _) => γ (k - i.1) | Sum.inr _ => true := rfl
@[simp, grind =] lemma batchActivePred_inl {m n : Type*} (γ : ℕ → Bool) (k : ℕ)
    (i : Fin (k + 1)) (a : m) :
    batchActivePred (m := m) (n := n) γ k (Sum.inl (i, a)) = γ (k - i.1) := rfl
@[simp, grind =] lemma batchActivePred_inr {m n : Type*} (γ : ℕ → Bool) (k : ℕ) (a : n) :
    batchActivePred (m := m) (n := n) γ k (Sum.inr a) = true := rfl

/-- Active (observed) row subtype for `\Gamma_k`: measurement slot `(i, a)` (`i` corresponds to
time `k - i`) is included iff `γ (k - i) = true`, and every initial-state slot `Sum.inr a` is
always included. -/
abbrev ActiveBatchRow (m n : Type*) (γ : ℕ → Bool) (k : ℕ) : Type _ :=
  {r : (Fin (k + 1) × m) ⊕ n // batchActivePred (m := m) (n := n) γ k r = true}
lemma activeBatchRow_mem_inl {m n : Type*} {γ : ℕ → Bool} {k : ℕ} (i : Fin (k + 1)) (a : m)
    (h : γ (k - i.1) = true) :
    (⟨Sum.inl (i, a), h⟩ : ActiveBatchRow m n γ k).1 = Sum.inl (i, a) := rfl

/-- Row-selection matrix `\Gamma_k` extracting nonzero rows of
`\mathrm{diag}(\gamma_k I_m,\dots,\gamma_0 I_m, I_n)`. -/
def batchGamma (m n : Type*) {𝕜 : Type*} [Zero 𝕜] [One 𝕜] [DecidableEq m] [DecidableEq n]
    (γ : ℕ → Bool) (k : ℕ) : Matrix (ActiveBatchRow m n γ k) ((Fin (k + 1) × m) ⊕ n) 𝕜 :=
  Matrix.of fun r c ↦ if r.1 = c then 1 else 0
lemma batchGamma_def (m n : Type*) {𝕜 : Type*} [Zero 𝕜] [One 𝕜] [DecidableEq m] [DecidableEq n]
    (γ : ℕ → Bool) (k : ℕ) :
    batchGamma (𝕜 := 𝕜) m n γ k = Matrix.of fun r c ↦ if r.1 = c then 1 else 0 := rfl
@[simp, grind =] lemma batchGamma_apply (m n : Type*) {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    [DecidableEq m] [DecidableEq n] (γ : ℕ → Bool) (k : ℕ) (r : ActiveBatchRow m n γ k)
    (c : (Fin (k + 1) × m) ⊕ n) :
    batchGamma (𝕜 := 𝕜) m n γ k r c = if r.1 = c then 1 else 0 := rfl

/-- Compressed batch regressor `\widetilde T_k = \Gamma_k T_k`. -/
noncomputable def batchTildeT {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool)
    (k : ℕ) : Matrix (ActiveBatchRow m n γ k) n 𝕜 :=
  batchGamma m n γ k * batchT A C k
lemma batchTildeT_def {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    batchTildeT A C γ k = batchGamma m n γ k * batchT A C k := rfl
@[simp, grind =] lemma batchTildeT_apply {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool)
    (k : ℕ) (r : ActiveBatchRow m n γ k) (c : n) :
    batchTildeT A C γ k r c = batchT A C k r.1 c := by
  simp only [batchTildeT_def, Matrix.mul_apply, batchGamma_apply]
  rw [Finset.sum_eq_single r.1 (fun x _ hx ↦ by simp [Ne.symm hx])
    (fun h ↦ absurd (Finset.mem_univ r.1) h)]
  simp

/-- Block-diagonal process noise covariance `\mathrm{diag}(Q,\dots,Q)` on `Fin (k + 1) × n`. -/
def batchQBlk {n 𝕜 : Type*} [Zero 𝕜] (Q : Matrix n n 𝕜) (k : ℕ) :
    Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) 𝕜 :=
  Matrix.of fun a b ↦ if a.1 = b.1 then Q a.2 b.2 else 0
lemma batchQBlk_def {n 𝕜 : Type*} [Zero 𝕜] (Q : Matrix n n 𝕜) (k : ℕ) :
    batchQBlk Q k = Matrix.of fun a b ↦ if a.1 = b.1 then Q a.2 b.2 else 0 := rfl
@[simp, grind =] lemma batchQBlk_apply {n 𝕜 : Type*} [Zero 𝕜] (Q : Matrix n n 𝕜) (k : ℕ)
    (a b : Fin (k + 1) × n) : batchQBlk Q k a b = if a.1 = b.1 then Q a.2 b.2 else 0 := rfl

/-- Block-diagonal measurement/initial noise covariance `\mathrm{diag}(R,\dots,R,\Sigma_0)`. -/
def batchRBlk {n m 𝕜 : Type*} [Zero 𝕜] (S₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (k : ℕ) :
    Matrix ((Fin (k + 1) × m) ⊕ n) ((Fin (k + 1) × m) ⊕ n) 𝕜 :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (i, a), Sum.inl (j, b) => if i = j then R a b else 0
    | Sum.inr a, Sum.inr b => S₀ a b | _, _ => 0
lemma batchRBlk_def {n m 𝕜 : Type*} [Zero 𝕜] (S₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (k : ℕ) :
    batchRBlk S₀ R k = Matrix.of fun r c ↦ match r, c with
      | Sum.inl (i, a), Sum.inl (j, b) => if i = j then R a b else 0
      | Sum.inr a, Sum.inr b => S₀ a b | _, _ => 0 := rfl
@[simp, grind =] lemma batchRBlk_inl_inl {n m 𝕜 : Type*} [Zero 𝕜] (S₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (k : ℕ) (i j : Fin (k + 1)) (a b : m) :
    batchRBlk S₀ R k (Sum.inl (i, a)) (Sum.inl (j, b)) = if i = j then R a b else 0 := rfl
@[simp, grind =] lemma batchRBlk_inr_inr {n m 𝕜 : Type*} [Zero 𝕜] (S₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (k : ℕ) (a b : n) : batchRBlk S₀ R k (Sum.inr a) (Sum.inr b) = S₀ a b := rfl
@[simp, grind =] lemma batchRBlk_inl_inr {n m 𝕜 : Type*} [Zero 𝕜] (S₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (k : ℕ) (p : Fin (k + 1) × m) (b : n) :
    batchRBlk S₀ R k (Sum.inl p) (Sum.inr b) = 0 := rfl
@[simp, grind =] lemma batchRBlk_inr_inl {n m 𝕜 : Type*} [Zero 𝕜] (S₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (k : ℕ) (a : n) (q : Fin (k + 1) × m) :
    batchRBlk S₀ R k (Sum.inr a) (Sum.inl q) = 0 := rfl

/-- Full stacked error covariance `\mathrm{Cov}(e_k) = G_k F_k (I \otimes Q) F_k^H G_k^H +
\mathrm{diag}(R,\dots,R,\Sigma_0)`. -/
noncomputable def batchNoiseCov {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q S₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (k : ℕ) :
    Matrix ((Fin (k + 1) × m) ⊕ n) ((Fin (k + 1) × m) ⊕ n) 𝕜 :=
  batchG C k * (batchF A k * batchQBlk Q k * (batchF A k)ᴴ) * (batchG C k)ᴴ + batchRBlk S₀ R k

lemma batchNoiseCov_def {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q S₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (k : ℕ) :
    batchNoiseCov A C Q S₀ R k =
      batchG C k * (batchF A k * batchQBlk Q k * (batchF A k)ᴴ) * (batchG C k)ᴴ +
        batchRBlk S₀ R k := rfl

/-- Conditional stacked error covariance `\mathrm{Cov}(\widetilde e_k \mid \Gamma_k) =
\Gamma_k \mathrm{Cov}(e_k) \Gamma_k^H`. -/
noncomputable def batchMaskedNoiseCov {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q S₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    Matrix (ActiveBatchRow m n γ k) (ActiveBatchRow m n γ k) 𝕜 :=
  batchGamma m n γ k * batchNoiseCov A C Q S₀ R k * (batchGamma m n γ k)ᴴ

lemma batchMaskedNoiseCov_def {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q S₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    batchMaskedNoiseCov A C Q S₀ R γ k =
      batchGamma m n γ k * batchNoiseCov A C Q S₀ R k * (batchGamma m n γ k)ᴴ := rfl

/-- Normalized batch information Gram matrix `\widetilde T_k^H \widetilde T_k`. -/
noncomputable def batchTildeTGram {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) (k : ℕ) : Matrix n n 𝕜 :=
  (batchTildeT A C γ k)ᴴ * batchTildeT A C γ k

lemma batchTildeTGram_def {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    batchTildeTGram A C γ k = (batchTildeT A C γ k)ᴴ * batchTildeT A C γ k := rfl

/-- Block-sum expansion of `\widetilde T_k^H \widetilde T_k` into active observation terms
`(A⁻¹ ^ (i + 1))ᴴ * Cᴴ * C * (A⁻¹ ^ (i + 1))` and the terminal prior term
`(A⁻¹ ^ (k + 1))ᴴ * (A⁻¹ ^ (k + 1))`. -/
theorem batchTildeTGram_eq_sum {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) (k : ℕ) :
    batchTildeTGram A C γ k =
      (∑ i : Fin (k + 1),
        if γ (k - i.1) then ((A⁻¹ ^ (i.1 + 1))ᴴ * Cᴴ * C * (A⁻¹ ^ (i.1 + 1))) else 0) +
      (A⁻¹ ^ (k + 1))ᴴ * (A⁻¹ ^ (k + 1)) := by
  ext a b
  rw [batchTildeTGram_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply]
  have hsum : (∑ r : ActiveBatchRow m n γ k,
      (batchTildeT A C γ k)ᴴ a r * batchTildeT A C γ k r b) =
      ∑ r : (Fin (k + 1) × m) ⊕ n,
        if batchActivePred (m := m) (n := n) γ k r then
          star (batchT A C k r a) * batchT A C k r b else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ ↦ r.1) (fun r _ ↦ by simp [r.2])
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ ?_) (fun r _ ↦ by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hγ : γ (k - i.1)
    · simp only [batchActivePred_inl, hγ, ↓reduceIte, batchT_inl]
      rw [Matrix.mul_assoc ((A⁻¹ ^ (i.1 + 1))ᴴ * Cᴴ) C (A⁻¹ ^ (i.1 + 1)),
        ← conjTranspose_mul C (A⁻¹ ^ (i.1 + 1)), Matrix.mul_apply]
      rfl
    · simp [batchActivePred_inl, hγ]

/-- Generalized least-squares information matrix
`\widetilde T_k^H \mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1} \widetilde T_k`. -/
noncomputable def batchInfoMatrix {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q S₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ) : Matrix n n 𝕜 :=
  (batchTildeT A C γ k)ᴴ * (batchMaskedNoiseCov A C Q S₀ R γ k)⁻¹ * batchTildeT A C γ k

lemma batchInfoMatrix_def {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q S₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    batchInfoMatrix A C Q S₀ R γ k =
      (batchTildeT A C γ k)ᴴ * (batchMaskedNoiseCov A C Q S₀ R γ k)⁻¹ * batchTildeT A C γ k :=
  rfl

/-- Batch GLS state-estimator matrix gain
`(\widetilde T_k^H \mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1} \widetilde T_k)^{-1}
\widetilde T_k^H \mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1}`. -/
noncomputable def batchFilterGain {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q S₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    Matrix n (ActiveBatchRow m n γ k) 𝕜 :=
  (batchInfoMatrix A C Q S₀ R γ k)⁻¹ * (batchTildeT A C γ k)ᴴ *
    (batchMaskedNoiseCov A C Q S₀ R γ k)⁻¹

lemma batchFilterGain_def {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q S₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    batchFilterGain A C Q S₀ R γ k =
      (batchInfoMatrix A C Q S₀ R γ k)⁻¹ * (batchTildeT A C γ k)ᴴ *
        (batchMaskedNoiseCov A C Q S₀ R γ k)⁻¹ := rfl

end BatchDefinitions

/-! ### 2. Stacked Measurement Identities and Kalman / Batch GLS Equivalence -/

section BatchMeasurementAndKalmanEquiv

private lemma inv_pow_mul_pow_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (s t : ℕ) :
    A⁻¹ ^ s * A ^ t = if s ≤ t then A ^ (t - s) else A⁻¹ ^ (s - t) := by
  have hinvA : A⁻¹ * A = 1 := nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    cases t with
    | zero => simp [pow_succ']
    | succ t =>
      rw [pow_succ, pow_succ' A t, Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹ A, hinvA,
        Matrix.one_mul, ih t]; simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

/-- Deterministic state-transition trajectory `x_0, x_1, ..., x_k` driven by `w_0, ..., w_k`. -/
def batchStateSeq {n 𝕜 : Type*} [Fintype n] [CommRing 𝕜] (A : Matrix n n 𝕜) (x₀ : n → 𝕜)
    (w : ℕ → n → 𝕜) : ℕ → n → 𝕜
  | 0 => x₀ | t + 1 => A *ᵥ batchStateSeq A x₀ w t + w t
@[simp] lemma batchStateSeq_zero {n 𝕜 : Type*} [Fintype n] [CommRing 𝕜] (A : Matrix n n 𝕜)
    (x₀ : n → 𝕜) (w : ℕ → n → 𝕜) : batchStateSeq A x₀ w 0 = x₀ := rfl
@[simp] lemma batchStateSeq_succ {n 𝕜 : Type*} [Fintype n] [CommRing 𝕜] (A : Matrix n n 𝕜)
    (x₀ : n → 𝕜) (w : ℕ → n → 𝕜) (t : ℕ) :
    batchStateSeq A x₀ w (t + 1) = A *ᵥ batchStateSeq A x₀ w t + w t := rfl

private lemma batchStateSeq_eq_sum {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (x₀ : n → 𝕜) (w : ℕ → n → 𝕜) (t : ℕ) :
    batchStateSeq A x₀ w t = A ^ t *ᵥ x₀ + ∑ r ∈ Finset.range t, A ^ (t - 1 - r) *ᵥ w r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [batchStateSeq_succ, ih, mulVec_add, add_assoc, mulVec_mulVec, ← pow_succ']
    congr 1
    rw [Matrix.mulVec_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mulVec]
    exact congrArg (· + w t) (Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [mulVec_mulVec, ← pow_succ', show t - 1 - r + 1 = t - r by omega])

private lemma batchStateSeq_back_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (x₀ : n → 𝕜) (w : ℕ → n → 𝕜) (k s : ℕ) (hs : s ≤ k + 1) :
    A⁻¹ ^ (k + 1 - s) *ᵥ batchStateSeq A x₀ w (k + 1) -
        ∑ j ∈ Finset.Ico s (k + 1), A⁻¹ ^ (j + 1 - s) *ᵥ w j =
      batchStateSeq A x₀ w s := by
  rw [batchStateSeq_eq_sum A x₀ w (k + 1), batchStateSeq_eq_sum A x₀ w s, mulVec_add,
    mulVec_mulVec (v := x₀), inv_pow_mul_pow_eq hA (k + 1 - s) (k + 1), ite_eq_left (by omega),
    show k + 1 - (k + 1 - s) = s by omega, Matrix.mulVec_sum,
    show Finset.range (k + 1) = Finset.range s ∪ Finset.Ico s (k + 1) from by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  have hpre : ∑ x ∈ Finset.range s, A⁻¹ ^ (k + 1 - s) *ᵥ (A ^ (k + 1 - 1 - x) *ᵥ w x) =
      ∑ r ∈ Finset.range s, A ^ (s - 1 - r) *ᵥ w r := Finset.sum_congr rfl fun r hr ↦ by
    rw [Finset.mem_range] at hr
    rw [mulVec_mulVec, inv_pow_mul_pow_eq hA (k + 1 - s) (k + 1 - 1 - r),
      ite_eq_left (by omega), show k + 1 - 1 - r - (k + 1 - s) = s - 1 - r by omega]
  have hpost : ∑ x ∈ Finset.Ico s (k + 1), A⁻¹ ^ (k + 1 - s) *ᵥ (A ^ (k + 1 - 1 - x) *ᵥ w x) =
      ∑ j ∈ Finset.Ico s (k + 1), A⁻¹ ^ (j + 1 - s) *ᵥ w j := Finset.sum_congr rfl fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    rw [mulVec_mulVec, inv_pow_mul_pow_eq hA (k + 1 - s) (k + 1 - 1 - j),
      ite_eq_right (by omega), show k + 1 - s - (k + 1 - 1 - j) = j + 1 - s by omega]
  rw [hpre, hpost]; abel

/-- Stacked full observation–error identity: with `y_t = C x_t + v_t`,
`Y_k = T_k x_{k+1} + (-G_k F_k w + [v, x̄₀ - x₀])`. -/
theorem batchMeasurementRelation {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) (C : Matrix m n 𝕜)
    (x₀ xbar₀ : n → 𝕜) (w : ℕ → n → 𝕜) (v : ℕ → m → 𝕜) (k : ℕ) :
    let Y : (Fin (k + 1) × m) ⊕ n → 𝕜 := fun r ↦ match r with
      | Sum.inl (i, a) => (C *ᵥ batchStateSeq A x₀ w (k - i.1) + v (k - i.1)) a
      | Sum.inr a => xbar₀ a
    let Wvec : Fin (k + 1) × n → 𝕜 := fun c ↦ w (k - c.1.1) c.2
    let Vvec : (Fin (k + 1) × m) ⊕ n → 𝕜 := fun r ↦ match r with
      | Sum.inl (i, a) => v (k - i.1) a
      | Sum.inr a => (xbar₀ - x₀) a
    Y = batchT A C k *ᵥ batchStateSeq A x₀ w (k + 1) +
      (-(batchG C k * batchF A k) *ᵥ Wvec + Vvec) := by
  classical
  intro Y Wvec Vvec
  have hFW : ∀ (l : Fin (k + 1)) (b : n),
      ∑ c : Fin (k + 1), ∑ d : n, batchF A k (l, b) (c, d) * Wvec (c, d) =
        (∑ j ∈ Finset.Ico (k - l.1) (k + 1), A⁻¹ ^ (j + 1 - (k - l.1)) *ᵥ w j) b := fun l b ↦ by
    calc ∑ c : Fin (k + 1), ∑ d : n, batchF A k (l, b) (c, d) * Wvec (c, d)
        = ∑ c : Fin (k + 1), if c ≤ l then
            ((A⁻¹ ^ (l.1 - c.1 + 1)) *ᵥ w (k - c.1)) b else 0 := Finset.sum_congr rfl fun c _ ↦ by
            by_cases hcl : c ≤ l <;> simp [hcl, Matrix.mulVec, dotProduct, Wvec]
      _ = ∑ c ∈ Finset.Iic l, ((A⁻¹ ^ (l.1 - c.1 + 1)) *ᵥ w (k - c.1)) b := by
          rw [← Finset.sum_filter]; congr 1; ext c; simp
      _ = ∑ j ∈ Finset.Ico (k - l.1) (k + 1), (A⁻¹ ^ (j + 1 - (k - l.1)) *ᵥ w j) b :=
          Finset.sum_nbij' (fun c : Fin (k + 1) ↦ k - c.1) (fun j ↦ ⟨k - j, by omega⟩)
            (fun c hc ↦ by simp only [Finset.mem_Iic, Fin.le_def] at hc; rw [Finset.mem_Ico]; omega)
            (fun j hj ↦ by
              simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_Iic, Fin.le_def]; omega)
            (fun c hc ↦ by simp only [Finset.mem_Iic, Fin.le_def] at hc; ext; dsimp; omega)
            (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; dsimp; omega)
            (fun c hc ↦ by
              simp only [Finset.mem_Iic, Fin.le_def] at hc
              rw [show k - c.1 + 1 - (k - l.1) = l.1 - c.1 + 1 by omega])
      _ = (∑ j ∈ Finset.Ico (k - l.1) (k + 1), A⁻¹ ^ (j + 1 - (k - l.1)) *ᵥ w j) b := by
          simp [Finset.sum_apply]
  have hGF : ∀ r : (Fin (k + 1) × m) ⊕ n, ((batchG C k * batchF A k) *ᵥ Wvec) r = match r with
      | Sum.inl (i, a) =>
          (C *ᵥ ∑ j ∈ Finset.Ico (k - i.1) (k + 1), A⁻¹ ^ (j + 1 - (k - i.1)) *ᵥ w j) a
      | Sum.inr a => (∑ j ∈ Finset.range (k + 1), A⁻¹ ^ (j + 1) *ᵥ w j) a := fun r ↦ by
    rw [← mulVec_mulVec]
    cases r with
    | inl p => rcases p with ⟨i, a⟩
               simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, batchG_inl, ite_mul,
                 zero_mul]
               rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl.symm])
                 (fun h ↦ absurd (Finset.mem_univ i) h)]
               simp only [↓reduceIte]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hFW i b]
    | inr a =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, batchG_inr, ite_mul, zero_mul]
      let lk : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      rw [Finset.sum_eq_single lk (fun l _ hl ↦ by simp [show l.1 ≠ k from fun h ↦ hl (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ lk) h)]
      simp only [show lk.1 = k from rfl, ↓reduceIte, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]; rw [hFW lk a]; simp [lk]
  ext r; simp only [Pi.add_apply, neg_mulVec]
  cases r with
  | inl p => rcases p with ⟨i, a⟩
             have hback := batchStateSeq_back_eq hA x₀ w k (k - i.1) (by omega)
             rw [show k + 1 - (k - i.1) = i.1 + 1 by omega] at hback
             have hT : (batchT A C k *ᵥ batchStateSeq A x₀ w (k + 1)) (Sum.inl (i, a)) =
                 (C *ᵥ (A⁻¹ ^ (i.1 + 1) *ᵥ batchStateSeq A x₀ w (k + 1))) a := by
               rw [mulVec_mulVec]; rfl
             have hGF_ia := hGF (Sum.inl (i, a)); dsimp only at hGF_ia
             change Y (Sum.inl (i, a)) = (batchT A C k *ᵥ batchStateSeq A x₀ w (k + 1))
               (Sum.inl (i, a)) + (-((batchG C k * batchF A k) *ᵥ Wvec) (Sum.inl (i, a)) +
               Vvec (Sum.inl (i, a)))
             rw [hT, hGF_ia]
             have hsub : (C *ᵥ (A⁻¹ ^ (i.1 + 1) *ᵥ batchStateSeq A x₀ w (k + 1))) a -
                 (C *ᵥ ∑ j ∈ Finset.Ico (k - i.1) (k + 1), A⁻¹ ^ (j + 1 - (k - i.1)) *ᵥ w j) a =
                 (C *ᵥ batchStateSeq A x₀ w (k - i.1)) a := by
               rw [← Pi.sub_apply, ← mulVec_sub, hback]
             dsimp only [Y, Vvec]; simp only [Pi.add_apply]; linear_combination -hsub
  | inr a =>
    have hback := batchStateSeq_back_eq hA x₀ w k 0 (Nat.zero_le _)
    have hico : Finset.Ico 0 (k + 1) = Finset.range (k + 1) := by ext x; simp
    simp only [Nat.sub_zero, hico, batchStateSeq_zero] at hback
    have hT : (batchT A C k *ᵥ batchStateSeq A x₀ w (k + 1)) (Sum.inr a) =
        (A⁻¹ ^ (k + 1) *ᵥ batchStateSeq A x₀ w (k + 1)) a := by
      simp [Matrix.mulVec, dotProduct, batchT_inr]
    have hGF_a := hGF (Sum.inr a); dsimp only at hGF_a
    change Y (Sum.inr a) = (batchT A C k *ᵥ batchStateSeq A x₀ w (k + 1)) (Sum.inr a) +
      (-((batchG C k * batchF A k) *ᵥ Wvec) (Sum.inr a) + Vvec (Sum.inr a))
    rw [hT, hGF_a]
    have hx₀ : (A⁻¹ ^ (k + 1) *ᵥ batchStateSeq A x₀ w (k + 1)) a -
        (∑ j ∈ Finset.range (k + 1), A⁻¹ ^ (j + 1) *ᵥ w j) a = x₀ a := by
      rw [← Pi.sub_apply, hback]
    dsimp only [Y, Vvec]; simp only [Pi.sub_apply]; linear_combination -hx₀

/-- Masked batch linear model: `\widetilde Y_k = \widetilde T_k x_{k+1} + \widetilde e_k` where
`\widetilde Y_k = \Gamma_k Y_k` and `\widetilde e_k = \Gamma_k e_k`. -/
theorem batchLinearForm {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [CommRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) (C : Matrix m n 𝕜) (x₀ xbar₀ : n → 𝕜)
    (w : ℕ → n → 𝕜) (v : ℕ → m → 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    let Y : (Fin (k + 1) × m) ⊕ n → 𝕜 := fun r ↦ match r with
      | Sum.inl (i, a) => (C *ᵥ batchStateSeq A x₀ w (k - i.1) + v (k - i.1)) a
      | Sum.inr a => xbar₀ a
    let Wvec : Fin (k + 1) × n → 𝕜 := fun c ↦ w (k - c.1.1) c.2
    let Vvec : (Fin (k + 1) × m) ⊕ n → 𝕜 := fun r ↦ match r with
      | Sum.inl (i, a) => v (k - i.1) a
      | Sum.inr a => (xbar₀ - x₀) a
    let e := -(batchG C k * batchF A k) *ᵥ Wvec + Vvec
    batchGamma m n γ k *ᵥ Y =
      batchTildeT A C γ k *ᵥ batchStateSeq A x₀ w (k + 1) + batchGamma m n γ k *ᵥ e := by
  intro Y Wvec Vvec e
  have hrel := batchMeasurementRelation hA C x₀ xbar₀ w v k
  change Y = batchT A C k *ᵥ batchStateSeq A x₀ w (k + 1) + e at hrel
  rw [hrel, mulVec_add, batchTildeT_def, ← mulVec_mulVec]

private lemma isHermitian_batchQBlk {n 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {Q : Matrix n n 𝕜}
    (hQ : Q.IsHermitian) (k : ℕ) : (batchQBlk Q k).IsHermitian := by
  ext a b; rw [conjTranspose_apply, batchQBlk_apply, batchQBlk_apply]
  by_cases hab : a.1 = b.1
  · simp only [hab, ↓reduceIte]; simpa only [conjTranspose_apply] using
      congrFun (congrFun hQ.eq a.2) b.2
  · simp only [hab, Ne.symm hab, ↓reduceIte, star_zero]

private lemma batchQBlk_mulVec {n 𝕜 : Type*} [Fintype n] [CommRing 𝕜] (Q : Matrix n n 𝕜) (k : ℕ)
    (x : Fin (k + 1) × n → 𝕜) (i : Fin (k + 1)) (a : n) :
    (batchQBlk Q k *ᵥ x) (i, a) = (Q *ᵥ (fun b ↦ x (i, b))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, batchQBlk_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp

private lemma posSemidef_batchQBlk {n 𝕜 : Type*} [Finite n] [RCLike 𝕜]
    {Q : Matrix n n 𝕜} (hQ : Q.PosSemidef) (k : ℕ) : (batchQBlk Q k).PosSemidef := by
  have := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_batchQBlk hQ.1 k) fun x ↦ ?_
  rw [show star x ⬝ᵥ (batchQBlk Q k *ᵥ x) =
      ∑ i : Fin (k + 1), star (fun a ↦ x (i, a)) ⬝ᵥ (Q *ᵥ (fun a ↦ x (i, a))) by
    rw [dotProduct, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun a _ ↦ by rw [batchQBlk_mulVec]; rfl]
  exact Finset.sum_nonneg fun i _ ↦ hQ.dotProduct_mulVec_nonneg _

private lemma posDef_batchRBlk {n m 𝕜 : Type*} [Finite n] [Finite m] [RCLike 𝕜]
    {S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hS₀ : S₀.PosDef) (hR : R.PosDef) (k : ℕ) :
    (batchRBlk S₀ R k).PosDef := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  have hH : (batchRBlk S₀ R k).IsHermitian := by
    ext (⟨i, a⟩ | a) (⟨j, b⟩ | b) <;> simp [conjTranspose_apply]
    · by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        simpa [conjTranspose_apply] using congrFun (congrFun hR.1.eq a) b
      · simp [hij, Ne.symm hij]
    · simpa [conjTranspose_apply] using congrFun (congrFun hS₀.1.eq a) b
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun x hx ↦ ?_⟩
  have hmul_inl : ∀ (i : Fin (k + 1)) (a : m), (batchRBlk S₀ R k *ᵥ x) (Sum.inl (i, a)) =
      (R *ᵥ (fun b ↦ x (Sum.inl (i, b)))) a := fun i a ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      batchRBlk_inl_inl, batchRBlk_inl_inr, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  have hquad : star x ⬝ᵥ (batchRBlk S₀ R k *ᵥ x) =
      (∑ i : Fin (k + 1), star (fun a ↦ x (Sum.inl (i, a))) ⬝ᵥ
        (R *ᵥ (fun a ↦ x (Sum.inl (i, a))))) +
      star (fun a ↦ x (Sum.inr a)) ⬝ᵥ (S₀ *ᵥ (fun a ↦ x (Sum.inr a))) := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hmul_inl]; rfl
    · exact Finset.sum_congr rfl fun a _ ↦ by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hquad]
  have h1 : ∀ i : Fin (k + 1),
      0 ≤ star (fun a ↦ x (Sum.inl (i, a))) ⬝ᵥ (R *ᵥ (fun a ↦ x (Sum.inl (i, a)))) := fun i ↦
    hR.posSemidef.dotProduct_mulVec_nonneg _
  have h2 := hS₀.posSemidef.dotProduct_mulVec_nonneg (fun a ↦ x (Sum.inr a))
  by_cases hx_inr : (fun a ↦ x (Sum.inr a)) = 0
  · obtain ⟨⟨i₀, a₀⟩ | a, hr⟩ := Function.ne_iff.mp hx
    · have hi₀ : (fun a ↦ x (Sum.inl (i₀, a))) ≠ 0 := fun h0 ↦ hr (congrFun h0 a₀)
      have hsum_pos : 0 < ∑ i : Fin (k + 1),
          star (fun a ↦ x (Sum.inl (i, a))) ⬝ᵥ (R *ᵥ (fun a ↦ x (Sum.inl (i, a)))) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        exact lt_of_lt_of_le (hR.dotProduct_mulVec_pos hi₀)
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ h1 i))
      exact lt_of_lt_of_le hsum_pos (le_add_of_nonneg_right h2)
    · exact absurd (congrFun hx_inr a) hr
  · exact lt_of_lt_of_le (hS₀.dotProduct_mulVec_pos hx_inr)
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ h1 i))

/-- Positive definiteness of full stacked noise covariance `batchNoiseCov` whenever `Q ≥ 0` and
`S₀, R > 0`. -/
theorem posDef_batchNoiseCov {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Finite m]
    [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜}
    {R : Matrix m m 𝕜} (hQ : Q.PosSemidef) (hS₀ : S₀.PosDef) (hR : R.PosDef) (k : ℕ) :
    (batchNoiseCov A C Q S₀ R k).PosDef := by
  have := Fintype.ofFinite m; rw [batchNoiseCov_def]
  exact (posDef_batchRBlk hS₀ hR k).posSemidef_add
    (((posSemidef_batchQBlk hQ k).mul_mul_conjTranspose_same
      (batchF A k)).mul_mul_conjTranspose_same (batchG C k))

/-- Positive definiteness of masked noise covariance `batchMaskedNoiseCov`
(`Cov(\widetilde e_k \mid \Gamma_k) > 0`). -/
theorem posDef_batchMaskedNoiseCov {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜}
    {R : Matrix m m 𝕜} (hQ : Q.PosSemidef) (hS₀ : S₀.PosDef) (hR : R.PosDef) (γ : ℕ → Bool)
    (k : ℕ) : (batchMaskedNoiseCov A C Q S₀ R γ k).PosDef := by
  rw [batchMaskedNoiseCov_def]
  refine (posDef_batchNoiseCov A C hQ hS₀ hR k).mul_mul_conjTranspose_same fun u v huv ↦ ?_
  have hvec : ∀ (w : ActiveBatchRow m n γ k → 𝕜) (r : ActiveBatchRow m n γ k),
      (w ᵥ* batchGamma (𝕜 := 𝕜) m n γ k) r.1 = w r := fun w r ↦ by
    simp only [vecMul, dotProduct, batchGamma_apply]; rw [Finset.sum_eq_single r
      (fun s _ hs ↦ by simp [show s.1 ≠ r.1 from Subtype.coe_injective.ne hs])
      (fun h ↦ absurd (Finset.mem_univ r) h)]; simp
  ext r; rw [← hvec u r, ← hvec v r]; exact congrFun huv r.1

private lemma batchTildeT_mulVec_injective {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) (k : ℕ) : Function.Injective (batchTildeT A C γ k).mulVec := by
  intro x y hxy
  refine (mulVec_injective_of_isUnit ((isUnit_nonsing_inv_iff.mpr hA).pow (k + 1)))
    (funext fun a ↦ ?_)
  have hrow := congrFun hxy ⟨Sum.inr a, rfl⟩
  have heval : ∀ z : n → 𝕜,
      (batchTildeT A C γ k *ᵥ z) ⟨Sum.inr a, rfl⟩ = ((A⁻¹ ^ (k + 1)) *ᵥ z) a := fun z ↦ by
    simp only [Matrix.mulVec, dotProduct, batchTildeT_apply, batchT_inr]
  rwa [heval x, heval y] at hrow

/-- Positive definiteness of the batch GLS information matrix `batchInfoMatrix` whenever `A` is
invertible (`IsUnit A`), `Q ≥ 0`, and `S₀, R > 0`. -/
theorem posDef_batchInfoMatrix {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) (C : Matrix m n 𝕜)
    {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef) (hS₀ : S₀.PosDef)
    (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) : (batchInfoMatrix A C Q S₀ R γ k).PosDef :=
  (posDef_batchMaskedNoiseCov A C hQ hS₀ hR γ k).inv.conjTranspose_mul_mul_same
    (batchTildeT_mulVec_injective hA C γ k)

/-- Sequential intermittent Kalman filter one-step state predictor `\hat x_{k|k-1}` initialized at
`\hat x_{0|-1} = \bar x_0`. -/
noncomputable def kalmanFilterState {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (γ : ℕ → Bool) (xbar₀ : n → 𝕜) (y : ℕ → m → 𝕜) : ℕ → n → 𝕜
  | 0 => xbar₀
  | k + 1 =>
    let Pk := intermittentRiccati A C Q P₀ R γ k; let Kk := Pk * Cᴴ * (C * Pk * Cᴴ + R)⁻¹
    let xhat_k := kalmanFilterState A C Q P₀ R γ xbar₀ y k
    if γ k then A *ᵥ (xhat_k + Kk *ᵥ (y k - C *ᵥ xhat_k)) else A *ᵥ xhat_k
@[simp] lemma kalmanFilterState_zero {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (γ : ℕ → Bool) (xbar₀ : n → 𝕜) (y : ℕ → m → 𝕜) :
    kalmanFilterState A C Q P₀ R γ xbar₀ y 0 = xbar₀ := rfl
@[simp] lemma kalmanFilterState_succ {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (γ : ℕ → Bool) (xbar₀ : n → 𝕜) (y : ℕ → m → 𝕜) (k : ℕ) :
    kalmanFilterState A C Q P₀ R γ xbar₀ y (k + 1) =
      let Pk := intermittentRiccati A C Q P₀ R γ k; let Kk := Pk * Cᴴ * (C * Pk * Cᴴ + R)⁻¹
      let xhat_k := kalmanFilterState A C Q P₀ R γ xbar₀ y k
      if γ k then A *ᵥ (xhat_k + Kk *ᵥ (y k - C *ᵥ xhat_k)) else A *ᵥ xhat_k := rfl

private lemma gls_additive_noise_step {p n 𝕜 : Type*} [Fintype p] [DecidableEq p] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {D : Matrix p p 𝕜} (hD : D.PosDef) (U : Matrix p n 𝕜)
    {Q : Matrix n n 𝕜} (hQ : Q.PosSemidef) (hU : Function.Injective U.mulVec) :
    let Sig := D + U * Q * Uᴴ
    let W := Uᴴ * D⁻¹ * U
    (Uᴴ * Sig⁻¹ * U)⁻¹ = W⁻¹ + Q ∧
    (Uᴴ * Sig⁻¹ * U)⁻¹ * Uᴴ * Sig⁻¹ = W⁻¹ * Uᴴ * D⁻¹ := by
  intro Sig W
  have hSig : Sig.PosDef := hD.add_posSemidef (hQ.mul_mul_conjTranspose_same U)
  have hW : W.PosDef := hD.inv.conjTranspose_mul_mul_same hU
  have hH : (W⁻¹ + Q).PosDef := hW.inv.add_posSemidef hQ
  have hWdet := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hDdet := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hSigdet := (Matrix.isUnit_iff_isUnit_det Sig).mp hSig.isUnit
  have hHdet := (Matrix.isUnit_iff_isUnit_det (W⁻¹ + Q)).mp hH.isUnit
  have h1QW_eq : (1 : Matrix n n 𝕜) + Q * W = (W⁻¹ + Q) * W := by
    rw [Matrix.add_mul, nonsing_inv_mul W hWdet]
  have h1WQ_eq : (1 : Matrix n n 𝕜) + W * Q = W * (W⁻¹ + Q) := by
    rw [Matrix.mul_add, mul_nonsing_inv W hWdet]
  have hQWdet := (Matrix.isUnit_iff_isUnit_det ((1 : Matrix n n 𝕜) + Q * W)).mp
    (h1QW_eq ▸ hH.isUnit.mul hW.isUnit)
  have hWQdet := (Matrix.isUnit_iff_isUnit_det ((1 : Matrix n n 𝕜) + W * Q)).mp
    (h1WQ_eq ▸ hW.isUnit.mul hH.isUnit)
  have hU_right : Sig⁻¹ * U = D⁻¹ * U * ((1 : Matrix n n 𝕜) + Q * W)⁻¹ := by
    have hmul : Sig * (D⁻¹ * U) = U * ((1 : Matrix n n 𝕜) + Q * W) := by
      dsimp only [Sig, W]; rw [Matrix.add_mul, ← Matrix.mul_assoc D D⁻¹ U, mul_nonsing_inv D hDdet,
        Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    calc Sig⁻¹ * U = Sig⁻¹ * (U * (((1 : Matrix n n 𝕜) + Q * W) *
          ((1 : Matrix n n 𝕜) + Q * W)⁻¹)) := by rw [mul_nonsing_inv _ hQWdet, Matrix.mul_one]
      _ = (Sig⁻¹ * Sig) * (D⁻¹ * U) * ((1 : Matrix n n 𝕜) + Q * W)⁻¹ := by
          simp only [← Matrix.mul_assoc, ← hmul]
      _ = D⁻¹ * U * ((1 : Matrix n n 𝕜) + Q * W)⁻¹ := by rw [nonsing_inv_mul Sig hSigdet,
          Matrix.one_mul]
  have hU_left : Uᴴ * Sig⁻¹ = ((1 : Matrix n n 𝕜) + W * Q)⁻¹ * Uᴴ * D⁻¹ := by
    have hmul : Uᴴ * D⁻¹ * Sig = ((1 : Matrix n n 𝕜) + W * Q) * Uᴴ := by
      dsimp only [Sig, W]; rw [Matrix.mul_add, Matrix.mul_assoc Uᴴ D⁻¹ D, nonsing_inv_mul D hDdet,
        Matrix.mul_one, Matrix.add_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    calc Uᴴ * Sig⁻¹ = (((1 : Matrix n n 𝕜) + W * Q)⁻¹ *
          (((1 : Matrix n n 𝕜) + W * Q) * Uᴴ)) * Sig⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hWQdet, Matrix.one_mul]
      _ = ((1 : Matrix n n 𝕜) + W * Q)⁻¹ * Uᴴ * D⁻¹ * (Sig * Sig⁻¹) := by
          rw [← hmul]; simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix n n 𝕜) + W * Q)⁻¹ * Uᴴ * D⁻¹ := by rw [mul_nonsing_inv Sig hSigdet,
          Matrix.mul_one]
  have hinfo_inv : (Uᴴ * Sig⁻¹ * U)⁻¹ = W⁻¹ + Q := by
    have hinv_wq : (W⁻¹ + Q)⁻¹ = W * ((1 : Matrix n n 𝕜) + Q * W)⁻¹ := Matrix.inv_eq_right_inv
      (by rw [← Matrix.mul_assoc, ← h1QW_eq, mul_nonsing_inv _ hQWdet])
    rw [show Uᴴ * Sig⁻¹ * U = (W⁻¹ + Q)⁻¹ by
      rw [Matrix.mul_assoc, hU_right, hinv_wq]; simp only [W, Matrix.mul_assoc],
      nonsing_inv_nonsing_inv _ hHdet]
  refine ⟨hinfo_inv, ?_⟩
  rw [hinfo_inv, Matrix.mul_assoc (W⁻¹ + Q), hU_left]
  calc (W⁻¹ + Q) * (((1 : Matrix n n 𝕜) + W * Q)⁻¹ * Uᴴ * D⁻¹)
      = ((W⁻¹ + Q) * ((1 : Matrix n n 𝕜) + W * Q)⁻¹) * Uᴴ * D⁻¹ := by simp only [Matrix.mul_assoc]
    _ = W⁻¹ * Uᴴ * D⁻¹ := by
        congr 2; rw [h1WQ_eq, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
          mul_nonsing_inv (W⁻¹ + Q) hHdet, Matrix.one_mul]

private lemma kalman_gain_precision_identities {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {P : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP : P.PosDef) (hR : R.PosDef)
    (x : n → 𝕜) (y : m → 𝕜) :
    let K := P * Cᴴ * (C * P * Cᴴ + R)⁻¹; let J := (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹
    A *ᵥ (x + K *ᵥ (y - C *ᵥ x)) = (A * J) *ᵥ (P⁻¹ *ᵥ x + (Cᴴ * R⁻¹) *ᵥ y) := by
  intro K J
  have hS := hR.posSemidef_add (hP.posSemidef.mul_mul_conjTranspose_same C)
  have hPdet := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hSdet := (Matrix.isUnit_iff_isUnit_det (C * P * Cᴴ + R)).mp hS.isUnit
  have hJinv_det := (Matrix.isUnit_iff_isUnit_det (P⁻¹ + Cᴴ * R⁻¹ * C)).mp
    (hP.inv.add_posSemidef (hR.inv.posSemidef.conjTranspose_mul_mul_same C)).isUnit
  have hK : K = J * Cᴴ * R⁻¹ := by
    have hmul : (P⁻¹ + Cᴴ * R⁻¹ * C) * K = Cᴴ * R⁻¹ := by
      have h1 : (P⁻¹ + Cᴴ * R⁻¹ * C) * (P * Cᴴ) = Cᴴ * R⁻¹ * (C * P * Cᴴ + R) := by
        rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc P⁻¹ P Cᴴ, nonsing_inv_mul P hPdet,
          Matrix.one_mul]
        have hCR : Cᴴ = Cᴴ * R⁻¹ * R := by
          rw [Matrix.mul_assoc, nonsing_inv_mul R hRdet, Matrix.mul_one]
        conv_lhs => lhs; rw [hCR]
        simp only [Matrix.mul_assoc]; abel
      rw [show (P⁻¹ + Cᴴ * R⁻¹ * C) * K = ((P⁻¹ + Cᴴ * R⁻¹ * C) * (P * Cᴴ)) * (C * P * Cᴴ + R)⁻¹
          by simp only [K, Matrix.mul_assoc],
        h1, Matrix.mul_assoc (Cᴴ * R⁻¹), mul_nonsing_inv _ hSdet, Matrix.mul_one]
    calc K = (J * (P⁻¹ + Cᴴ * R⁻¹ * C)) * K := by rw [nonsing_inv_mul _ hJinv_det, Matrix.one_mul]
      _ = J * Cᴴ * R⁻¹ := by rw [Matrix.mul_assoc, hmul, Matrix.mul_assoc]
  have h1KC : 1 - K * C = J * P⁻¹ := (eq_sub_of_add_eq (by
    calc J * P⁻¹ + K * C = J * (P⁻¹ + Cᴴ * R⁻¹ * C) := by
          rw [hK, Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = 1 := nonsing_inv_mul _ hJinv_det)).symm
  rw [show x + K *ᵥ (y - C *ᵥ x) = (1 - K * C) *ᵥ x + K *ᵥ y by
      rw [mulVec_sub, sub_mulVec, one_mulVec, mulVec_mulVec]; abel,
    h1KC, hK, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_add,
    ← Matrix.mul_assoc A J P⁻¹, Matrix.mul_assoc J Cᴴ R⁻¹, ← Matrix.mul_assoc A J (Cᴴ * R⁻¹),
    ← mulVec_mulVec _ (A * J) P⁻¹, ← mulVec_mulVec _ (A * J) (Cᴴ * R⁻¹)]

private lemma submatrix_inv_equiv {p₁ p₂ 𝕜 : Type*} [Fintype p₁] [DecidableEq p₁]
    [Fintype p₂] [DecidableEq p₂] [CommRing 𝕜] (e : p₁ ≃ p₂) {M : Matrix p₂ p₂ 𝕜}
    (hM : IsUnit M) : (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := Matrix.inv_eq_right_inv
  (by rw [submatrix_mul_equiv, mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    submatrix_one_equiv])

private lemma conjTranspose_mul_inv_mul_reindex {p₁ p₂ n 𝕜 : Type*} [Fintype p₁] [DecidableEq p₁]
    [Fintype p₂] [DecidableEq p₂] [Finite n] [CommRing 𝕜] [StarRing 𝕜] (e : p₁ ≃ p₂)
    {M : Matrix p₂ p₂ 𝕜} (hM : IsUnit M) (T : Matrix p₂ n 𝕜) (Y : p₂ → 𝕜) :
    (T.submatrix e id)ᴴ * (M.submatrix e e)⁻¹ * (T.submatrix e id) = Tᴴ * M⁻¹ * T ∧
    ((T.submatrix e id)ᴴ * (M.submatrix e e)⁻¹) *ᵥ (Y ∘ e) = (Tᴴ * M⁻¹) *ᵥ Y := by
  have := Fintype.ofFinite n; rw [submatrix_inv_equiv e hM, conjTranspose_submatrix]
  have h1 : Tᴴ.submatrix id e * M⁻¹.submatrix e e = (Tᴴ * M⁻¹).submatrix id e := by
    simpa only [Equiv.coe_refl, submatrix_id_id] using
      submatrix_mul_equiv Tᴴ M⁻¹ (Equiv.refl n) e e
  refine ⟨?_, ?_⟩
  · rw [h1]; simpa only [Equiv.coe_refl, submatrix_id_id] using
      submatrix_mul_equiv (Tᴴ * M⁻¹) T (Equiv.refl n) e (Equiv.refl n)
  · rw [h1]; ext a; simp only [Matrix.mulVec, dotProduct, submatrix_apply, id_eq,
      Function.comp_apply]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma fromBlocks_diag_inv {a b 𝕜 : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [CommRing 𝕜] {M₁ : Matrix a a 𝕜} {M₂ : Matrix b b 𝕜} (h₁ : IsUnit M₁)
    (h₂ : IsUnit M₂) : (fromBlocks M₁ 0 0 M₂)⁻¹ = fromBlocks M₁⁻¹ 0 0 M₂⁻¹ :=
  Matrix.inv_eq_right_inv (by
    rw [fromBlocks_multiply, mul_nonsing_inv M₁ ((Matrix.isUnit_iff_isUnit_det M₁).mp h₁),
      mul_nonsing_inv M₂ ((Matrix.isUnit_iff_isUnit_det M₂).mp h₂)]; simp [fromBlocks_one])

private def activeBatchRowZeroFalseEquiv (m n : Type*) {γ : ℕ → Bool} (h0 : γ 0 = false) :
    n ≃ ActiveBatchRow m n γ 0 where
  toFun a := ⟨Sum.inr a, rfl⟩
  invFun
    | ⟨Sum.inl (⟨0, _⟩, _), h⟩ => False.elim (by simp [batchActivePred_inl, h0] at h)
    | ⟨Sum.inr a, _⟩ => a
  left_inv _ := rfl
  right_inv r := by
    rcases r with ⟨⟨⟨j, hj⟩, a⟩ | a, h⟩
    · cases j with | zero => simp [batchActivePred_inl, h0] at h | succ => omega
    · rfl

private def activeBatchRowZeroTrueEquiv (m n : Type*) {γ : ℕ → Bool} (h0 : γ 0 = true) :
    m ⊕ n ≃ ActiveBatchRow m n γ 0 where
  toFun | Sum.inl a => ⟨Sum.inl (0, a), by simp [batchActivePred_inl, h0]⟩
        | Sum.inr a => ⟨Sum.inr a, rfl⟩
  invFun | ⟨Sum.inl (⟨0, _⟩, a), _⟩ => Sum.inl a | ⟨Sum.inr a, _⟩ => Sum.inr a
  left_inv r := by rcases r with a | a <;> rfl
  right_inv r := by
    rcases r with ⟨⟨⟨j, hj⟩, a⟩ | a, h⟩
    · cases j with | zero => rfl | succ => omega
    · rfl

private def activeBatchRowSuccFalseEquiv (m n : Type*) {γ : ℕ → Bool} {k : ℕ}
    (hk : γ (k + 1) = false) : ActiveBatchRow m n γ k ≃ ActiveBatchRow m n γ (k + 1) where
  toFun
    | ⟨Sum.inl (i, a), h⟩ =>
        ⟨Sum.inl (i.succ, a), by simpa [batchActivePred_inl, Nat.succ_sub_succ_eq_sub] using h⟩
    | ⟨Sum.inr a, _⟩ => ⟨Sum.inr a, rfl⟩
  invFun
    | ⟨Sum.inl (⟨0, _⟩, _), h⟩ => False.elim (by simp [batchActivePred_inl, hk] at h)
    | ⟨Sum.inl (⟨j + 1, hj⟩, a), h⟩ => ⟨Sum.inl (⟨j, Nat.lt_of_succ_lt_succ hj⟩, a), by
        simpa [batchActivePred_inl, Nat.succ_sub_succ_eq_sub] using h⟩
    | ⟨Sum.inr a, _⟩ => ⟨Sum.inr a, rfl⟩
  left_inv r := by rcases r with ⟨⟨i, a⟩ | a, h⟩ <;> rfl
  right_inv r := by
    rcases r with ⟨⟨⟨j, hj⟩, a⟩ | a, h⟩
    · cases j with | zero => simp [batchActivePred_inl, hk] at h | succ => rfl
    · rfl

private def activeBatchRowSuccTrueEquiv (m n : Type*) {γ : ℕ → Bool} {k : ℕ}
    (hk : γ (k + 1) = true) : m ⊕ ActiveBatchRow m n γ k ≃ ActiveBatchRow m n γ (k + 1) where
  toFun
    | Sum.inl a => ⟨Sum.inl (0, a), by simpa [batchActivePred_inl] using hk⟩
    | Sum.inr ⟨Sum.inl (i, a), h⟩ =>
        ⟨Sum.inl (i.succ, a), by simpa [batchActivePred_inl, Nat.succ_sub_succ_eq_sub] using h⟩
    | Sum.inr ⟨Sum.inr a, _⟩ => ⟨Sum.inr a, rfl⟩
  invFun
    | ⟨Sum.inl (⟨0, _⟩, a), _⟩ => Sum.inl a
    | ⟨Sum.inl (⟨j + 1, hj⟩, a), h⟩ => Sum.inr ⟨Sum.inl (⟨j, Nat.lt_of_succ_lt_succ hj⟩, a), by
        simpa [batchActivePred_inl, Nat.succ_sub_succ_eq_sub] using h⟩
    | ⟨Sum.inr a, _⟩ => Sum.inr ⟨Sum.inr a, rfl⟩
  left_inv r := by rcases r with a | ⟨⟨i, a⟩ | a, h⟩ <;> rfl
  right_inv r := by
    rcases r with ⟨⟨⟨j, hj⟩, a⟩ | a, h⟩
    · cases j with | zero => rfl | succ => rfl
    · rfl

private lemma batchG_mul_batchF_inl {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Finite m]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (k : ℕ) (i : Fin (k + 1)) (a : m)
    (c : Fin (k + 1)) (d : n) :
    (batchG C k * batchF A k) (Sum.inl (i, a)) (c, d) =
      if c ≤ i then (C * A⁻¹ ^ (i.1 - c.1 + 1)) a d else 0 := by
  have := Fintype.ofFinite m
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, batchG_inl, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [↓reduceIte, batchF_apply]
  by_cases hci : c ≤ i <;> simp [hci]

private lemma batchG_mul_batchF_inr {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Finite m]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (k : ℕ) (a : n)
    (c : Fin (k + 1)) (d : n) :
    (batchG C k * batchF A k) (Sum.inr a) (c, d) = (A⁻¹ ^ (k - c.1 + 1)) a d := by
  have := Fintype.ofFinite m
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, batchG_inr, ite_mul, zero_mul]
  let lk : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  rw [Finset.sum_eq_single lk (fun l _ hl ↦ by simp [show l.1 ≠ k from fun h ↦ hl (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ lk) h)]
  have hle : c ≤ lk := Fin.le_def.mpr (Nat.lt_succ_iff.mp c.2)
  simp only [show lk.1 = k from rfl, ↓reduceIte, batchF_apply, hle, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]

private lemma batchNoiseCov_apply {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Finite m]
    [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q S₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (k : ℕ) (r₁ r₂ : (Fin (k + 1) × m) ⊕ n) :
    batchNoiseCov A C Q S₀ R k r₁ r₂ = (∑ c : Fin (k + 1), ∑ d₁ : n, ∑ d₂ : n,
        (batchG C k * batchF A k) r₁ (c, d₁) * Q d₁ d₂ *
          star ((batchG C k * batchF A k) r₂ (c, d₂))) + batchRBlk S₀ R k r₁ r₂ := by
  have := Fintype.ofFinite m
  rw [batchNoiseCov_def, Matrix.add_apply, show batchG C k * (batchF A k * batchQBlk Q k *
      (batchF A k)ᴴ) * (batchG C k)ᴴ = (batchG C k * batchF A k) * batchQBlk Q k *
      (batchG C k * batchF A k)ᴴ by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]]
  set M := batchG C k * batchF A k
  congr 1; simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  have hinner : ∀ d₂ : n, (∑ c₂ : Fin (k + 1), ∑ d₁ : n, M r₁ (c₂, d₁) *
      batchQBlk Q k (c₂, d₁) (c₁, d₂)) = ∑ d₁ : n, M r₁ (c₁, d₁) * Q d₁ d₂ := fun d₂ ↦ by
    rw [Finset.sum_eq_single c₁ (fun c₂ _ hc ↦ by simp [batchQBlk_apply, hc])
      (fun h ↦ absurd (Finset.mem_univ c₁) h)]; simp [batchQBlk_apply]
  rw [Finset.sum_congr rfl fun d₂ _ ↦ by rw [hinner d₂, Finset.sum_mul], Finset.sum_comm]

private lemma batchG_mul_batchF_succ_inl_zero {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Finite m] [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (k : ℕ) (a : m)
    (c : Fin (k + 2)) (d : n) : (batchG C (k + 1) * batchF A (k + 1)) (Sum.inl (0, a)) (c, d) =
      if c = 0 then (C * A⁻¹) a d else 0 := by
  rw [batchG_mul_batchF_inl]
  have hle : c ≤ 0 ↔ c = 0 := ⟨fun h ↦ le_antisymm h (Fin.zero_le c), fun h ↦ h ▸ le_rfl⟩
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc, show ¬ c ≤ 0 from fun h ↦ hc (hle.mp h)]

private lemma batchG_mul_batchF_succ_shift {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) (k : ℕ) (r : ActiveBatchRow m n γ k) :
    let shiftR : ActiveBatchRow m n γ k → (Fin (k + 2) × m) ⊕ n := fun r ↦ match r.1 with
      | Sum.inl (i, a) => Sum.inl (i.succ, a) | Sum.inr a => Sum.inr a
    (∀ d : n, (batchG C (k + 1) * batchF A (k + 1)) (shiftR r) (0, d) =
        (batchTildeT A C γ k * A⁻¹) r d) ∧
    (∀ (j : Fin (k + 1)) (d : n),
      (batchG C (k + 1) * batchF A (k + 1)) (shiftR r) (j.succ, d) =
        (batchG C k * batchF A k) r.1 (j, d)) := by
  rcases r with ⟨⟨i, a⟩ | a, hr⟩
  · refine ⟨fun d ↦ ?_, fun j d ↦ ?_⟩
    · rw [batchG_mul_batchF_inl]
      simp only [Fin.zero_le, ↓reduceIte, Fin.val_succ, Fin.val_zero, Nat.sub_zero]
      rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun b _ ↦ by
        change (C * A⁻¹ ^ (i.1 + 1)) a b * A⁻¹ b d =
          batchTildeT A C γ k ⟨Sum.inl (i, a), hr⟩ b * A⁻¹ b d; rw [batchTildeT_apply, batchT_inl]
    · rw [batchG_mul_batchF_inl, batchG_mul_batchF_inl]
      by_cases hij : j ≤ i
      · simp [Fin.succ_le_succ_iff.mpr hij, hij, Fin.val_succ]
      · simp [Fin.succ_le_succ_iff.not.mpr hij, hij]
  · refine ⟨fun d ↦ ?_, fun j d ↦ ?_⟩
    · rw [batchG_mul_batchF_inr]; simp only [Fin.val_zero, Nat.sub_zero]
      rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_congr rfl fun b _ ↦ by
        change (A⁻¹ ^ (k + 1)) a b * A⁻¹ b d =
          batchTildeT A C γ k ⟨Sum.inr a, hr⟩ b * A⁻¹ b d; rw [batchTildeT_apply, batchT_inr]
    · rw [batchG_mul_batchF_inr, batchG_mul_batchF_inr]
      simp [Fin.val_succ, Nat.succ_sub_succ_eq_sub]

private lemma batchGamma_sandwich_apply {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (γ : ℕ → Bool) (k : ℕ)
    (M : Matrix ((Fin (k + 1) × m) ⊕ n) ((Fin (k + 1) × m) ⊕ n) 𝕜)
    (r₁ r₂ : ActiveBatchRow m n γ k) :
    (batchGamma (𝕜 := 𝕜) m n γ k * M * (batchGamma (𝕜 := 𝕜) m n γ k)ᴴ) r₁ r₂ = M r₁.1 r₂.1 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, batchGamma_apply, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_eq_single r₂.1 (fun _ _ h ↦ by simp [h.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single r₁.1 (fun _ _ h ↦ by simp [h.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma fromBlocks_posDef {a b 𝕜 : Type*} [Finite a] [Finite b] [RCLike 𝕜]
    {M₁ : Matrix a a 𝕜} {M₂ : Matrix b b 𝕜} (h₁ : M₁.PosDef) (h₂ : M₂.PosDef) :
    (fromBlocks M₁ 0 0 M₂).PosDef := by
  classical
  have := Fintype.ofFinite a; have := Fintype.ofFinite b
  have hH : (fromBlocks M₁ 0 0 M₂).IsHermitian := by
    ext (i | i) (j | j) <;> simp [conjTranspose_apply]
    · simpa [conjTranspose_apply] using congrFun (congrFun h₁.1.eq i) j
    · simpa [conjTranspose_apply] using congrFun (congrFun h₂.1.eq i) j
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun x hx ↦ ?_⟩
  have hq : star x ⬝ᵥ ((fromBlocks M₁ 0 0 M₂) *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (M₁ *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (M₂ *ᵥ (x ∘ Sum.inr)) := by
    rw [dotProduct, Fintype.sum_sum_type]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hq]
  by_cases h1 : x ∘ Sum.inl = 0
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hx
    cases r with
    | inl c => exact absurd (congrFun h1 c) hr
    | inr s =>
        exact lt_of_lt_of_le
          (h₂.dotProduct_mulVec_pos fun h0 ↦ hr (by simpa using congrFun h0 s))
          (le_add_of_nonneg_left (h₁.posSemidef.dotProduct_mulVec_nonneg _))
  · exact lt_of_lt_of_le (h₁.dotProduct_mulVec_pos h1)
      (le_add_of_nonneg_right (h₂.posSemidef.dotProduct_mulVec_nonneg _))

private lemma sum_mul_Q_mul_star_eq {α n 𝕜 : Type*} [Fintype n] [CommRing 𝕜] [StarRing 𝕜]
    (T : Matrix α n 𝕜) (Q : Matrix n n 𝕜) (r₁ r₂ : α) :
    (∑ d₁ : n, ∑ d₂ : n, T r₁ d₁ * Q d₁ d₂ * star (T r₂ d₂)) = (T * Q * Tᴴ) r₁ r₂ := by
  simp only [Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]

private lemma inv_conjTranspose_mul_conjTranspose {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] [StarRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) :
    (A⁻¹)ᴴ * Aᴴ = 1 ∧ Aᴴ * (A⁻¹)ᴴ = 1 := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨by simpa only [conjTranspose_mul, conjTranspose_one] using
      congrArg conjTranspose (mul_nonsing_inv A hAdet),
    by simpa only [conjTranspose_mul, conjTranspose_one] using
      congrArg conjTranspose (nonsing_inv_mul A hAdet)⟩

private lemma batch_step_false_core {n p 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A)
    {Q P : Matrix n n 𝕜} (hQ : Q.PosSemidef) (hP : P.PosDef)
    {p_next : Type*} [Fintype p_next] [DecidableEq p_next] (e : p ≃ p_next)
    (T_next T_prev : Matrix p n 𝕜) (Sig_k : Matrix p p 𝕜) (Sig_next : Matrix p_next p_next 𝕜)
    (T_raw : Matrix p_next n 𝕜) (Y_raw : p_next → 𝕜) (Y_prev : p → 𝕜) (xhat : n → 𝕜)
    (hSig_k : Sig_k.PosDef) (hSig_next_unit : IsUnit Sig_next)
    (hT_raw : T_raw.submatrix e id = T_next) (hT_eq : T_next = T_prev * A⁻¹)
    (hT_prev_inj : Function.Injective T_prev.mulVec)
    (hSig_eq : Sig_next.submatrix e e = Sig_k + T_next * Q * T_nextᴴ)
    (hinfo_k : T_prevᴴ * Sig_k⁻¹ * T_prev = P⁻¹)
    (hgain_k : (T_prevᴴ * Sig_k⁻¹) *ᵥ Y_prev = P⁻¹ *ᵥ xhat) (hY_comp : Y_raw ∘ e = Y_prev) :
    (T_rawᴴ * Sig_next⁻¹ * T_raw)⁻¹ = A * P * Aᴴ + Q ∧
    ((T_rawᴴ * Sig_next⁻¹ * T_raw)⁻¹ * T_rawᴴ * Sig_next⁻¹) *ᵥ Y_raw = A *ᵥ xhat := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAinv_inj := mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.mpr hA)
  obtain ⟨hAAinv_h, hAinvA_h⟩ := inv_conjTranspose_mul_conjTranspose hA
  have hPdet := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hT_inj : Function.Injective T_next.mulVec := by
    rw [hT_eq]; intro u v huv; rw [← mulVec_mulVec, ← mulVec_mulVec] at huv
    exact hAinv_inj (hT_prev_inj huv)
  have hstep := gls_additive_noise_step hSig_k T_next hQ hT_inj
  dsimp only at hstep; rw [← hSig_eq] at hstep
  have hre := conjTranspose_mul_inv_mul_reindex e hSig_next_unit T_raw Y_raw
  rw [hT_raw] at hre
  have hWinv_eq : (T_nextᴴ * Sig_k⁻¹ * T_next)⁻¹ = A * P * Aᴴ := by
    rw [show T_nextᴴ * Sig_k⁻¹ * T_next = (A⁻¹)ᴴ * P⁻¹ * A⁻¹ by
      rw [hT_eq, conjTranspose_mul, ← hinfo_k]; simp only [Matrix.mul_assoc]]
    refine Matrix.inv_eq_right_inv ?_
    calc ((A⁻¹)ᴴ * P⁻¹ * A⁻¹) * (A * P * Aᴴ)
        = (A⁻¹)ᴴ * (P⁻¹ * ((A⁻¹ * A) * P)) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul A hAdet, Matrix.one_mul, nonsing_inv_mul P hPdet,
          Matrix.mul_one, hAAinv_h]
  constructor
  · rw [← hre.1, hstep.1, hWinv_eq]
  · have hM_eq : A * P * Aᴴ * (A⁻¹)ᴴ * P⁻¹ = A := by
      calc A * P * Aᴴ * (A⁻¹)ᴴ * P⁻¹ = A * P * (Aᴴ * (A⁻¹)ᴴ) * P⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = A := by
            rw [hAinvA_h, Matrix.mul_one, Matrix.mul_assoc, mul_nonsing_inv P hPdet, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← hre.2, ← hre.1, mulVec_mulVec, ← Matrix.mul_assoc,
      hstep.2, hY_comp, hWinv_eq, hT_eq, conjTranspose_mul,
      show A * P * Aᴴ * ((A⁻¹)ᴴ * T_prevᴴ) * Sig_k⁻¹ =
          (A * P * Aᴴ * (A⁻¹)ᴴ) * (T_prevᴴ * Sig_k⁻¹) by simp only [Matrix.mul_assoc],
      ← mulVec_mulVec, hgain_k, mulVec_mulVec, hM_eq]

private lemma batch_step_true_core {n m p 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (C : Matrix m n 𝕜) {Q P : Matrix n n 𝕜}
    {R : Matrix m m 𝕜} (hQ : Q.PosSemidef) (hP : P.PosDef) (hR : R.PosDef)
    {p_next : Type*} [Fintype p_next] [DecidableEq p_next] (e : m ⊕ p ≃ p_next)
    (T_next : Matrix (m ⊕ p) n 𝕜) (T_prev : Matrix p n 𝕜) (Sig_k : Matrix p p 𝕜)
    (Sig_next : Matrix p_next p_next 𝕜) (T_raw : Matrix p_next n 𝕜)
    (Y_raw : p_next → 𝕜) (Y_prev : p → 𝕜) (xhat : n → 𝕜) (y_k : m → 𝕜)
    (hSig_k : Sig_k.PosDef) (hSig_next_unit : IsUnit Sig_next)
    (hT_raw : T_raw.submatrix e id = T_next)
    (hT_eq : T_next = Matrix.fromRows (C * A⁻¹) (T_prev * A⁻¹))
    (hT_prev_inj : Function.Injective T_prev.mulVec)
    (hSig_eq : Sig_next.submatrix e e = fromBlocks R 0 0 Sig_k + T_next * Q * T_nextᴴ)
    (hinfo_k : T_prevᴴ * Sig_k⁻¹ * T_prev = P⁻¹)
    (hgain_k : (T_prevᴴ * Sig_k⁻¹) *ᵥ Y_prev = P⁻¹ *ᵥ xhat)
    (hY_comp : Y_raw ∘ e = Sum.elim y_k Y_prev) :
    (T_rawᴴ * Sig_next⁻¹ * T_raw)⁻¹ = intermittentKalmanStep A C Q R P true ∧
    ((T_rawᴴ * Sig_next⁻¹ * T_raw)⁻¹ * T_rawᴴ * Sig_next⁻¹) *ᵥ Y_raw =
      A *ᵥ (xhat + (P * Cᴴ * (C * P * Cᴴ + R)⁻¹) *ᵥ (y_k - C *ᵥ xhat)) := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAinv_inj := mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.mpr hA)
  obtain ⟨hAAinv_h, hAinvA_h⟩ := inv_conjTranspose_mul_conjTranspose hA
  have hD_pd : (fromBlocks R 0 0 Sig_k).PosDef := fromBlocks_posDef hR hSig_k
  have hT_inj : Function.Injective T_next.mulVec := by
    intro u v huv
    have hev : (T_prev * A⁻¹) *ᵥ u = (T_prev * A⁻¹) *ᵥ v := funext fun r ↦ by
      have hr := congrFun huv (Sum.inr r); rw [hT_eq, fromRows_mulVec, fromRows_mulVec] at hr
      exact hr
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hev; exact hAinv_inj (hT_prev_inj hev)
  have hstep := gls_additive_noise_step hD_pd T_next hQ hT_inj
  dsimp only at hstep; rw [← hSig_eq] at hstep
  have hre := conjTranspose_mul_inv_mul_reindex e hSig_next_unit T_raw Y_raw
  rw [hT_raw] at hre
  have hTD : T_nextᴴ * (fromBlocks R 0 0 Sig_k)⁻¹ =
      Matrix.fromCols ((C * A⁻¹)ᴴ * R⁻¹) ((T_prev * A⁻¹)ᴴ * Sig_k⁻¹) := by
    rw [fromBlocks_diag_inv hR.isUnit hSig_k.isUnit, hT_eq,
      conjTranspose_fromRows_eq_fromCols_conjTranspose]
    ext i (b | s) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hPrec_pd : (P⁻¹ + Cᴴ * R⁻¹ * C).PosDef :=
    hP.inv.add_posSemidef (hR.inv.posSemidef.conjTranspose_mul_mul_same C)
  have hPrec_det := (Matrix.isUnit_iff_isUnit_det _).mp hPrec_pd.isUnit
  have hPinv_eq : (T_nextᴴ * (fromBlocks R 0 0 Sig_k)⁻¹ * T_next)⁻¹ =
      A * (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹ * Aᴴ := by
    rw [show T_nextᴴ * (fromBlocks R 0 0 Sig_k)⁻¹ * T_next =
        (A⁻¹)ᴴ * (P⁻¹ + Cᴴ * R⁻¹ * C) * A⁻¹ by
      rw [hTD, hT_eq, fromCols_mul_fromRows, conjTranspose_mul, conjTranspose_mul, add_comm,
        show (A⁻¹)ᴴ * T_prevᴴ * Sig_k⁻¹ * (T_prev * A⁻¹) = (A⁻¹)ᴴ * P⁻¹ * A⁻¹ by
          rw [← hinfo_k]; simp only [Matrix.mul_assoc]]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]]
    refine Matrix.inv_eq_right_inv ?_
    calc ((A⁻¹)ᴴ * (P⁻¹ + Cᴴ * R⁻¹ * C) * A⁻¹) * (A * (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹ * Aᴴ)
        = (A⁻¹)ᴴ * ((P⁻¹ + Cᴴ * R⁻¹ * C) * ((A⁻¹ * A) * (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹)) * Aᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul A hAdet, Matrix.one_mul, mul_nonsing_inv _ hPrec_det,
          Matrix.mul_one, hAAinv_h]
  constructor
  · rw [← hre.1, hstep.1, hPinv_eq, ← intermittentKalmanStep_true_eq_inv_precision A C Q hP hR]
  · have hY_eq : (T_nextᴴ * (fromBlocks R 0 0 Sig_k)⁻¹) *ᵥ (Y_raw ∘ e) =
        (A⁻¹)ᴴ *ᵥ (P⁻¹ *ᵥ xhat + (Cᴴ * R⁻¹) *ᵥ y_k) := by
      rw [hTD, hY_comp, fromCols_mulVec]
      change ((C * A⁻¹)ᴴ * R⁻¹) *ᵥ y_k + ((T_prev * A⁻¹)ᴴ * Sig_k⁻¹) *ᵥ Y_prev = _
      rw [conjTranspose_mul T_prev A⁻¹, Matrix.mul_assoc (A⁻¹)ᴴ T_prevᴴ Sig_k⁻¹,
        ← mulVec_mulVec _ (A⁻¹)ᴴ _, hgain_k, conjTranspose_mul C A⁻¹,
        Matrix.mul_assoc (A⁻¹)ᴴ Cᴴ R⁻¹, ← mulVec_mulVec _ (A⁻¹)ᴴ (Cᴴ * R⁻¹),
        ← mulVec_add, add_comm]
    have hM_eq : A * (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹ * Aᴴ * (A⁻¹)ᴴ = A * (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹ := by
      calc A * (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹ * Aᴴ * (A⁻¹)ᴴ
          = A * (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹ * (Aᴴ * (A⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = A * (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹ := by rw [hAinvA_h, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← hre.2, ← hre.1, mulVec_mulVec, ← Matrix.mul_assoc,
      hstep.2, Matrix.mul_assoc _ T_nextᴴ _, ← mulVec_mulVec, hPinv_eq, hY_eq, mulVec_mulVec,
      hM_eq]
    exact (kalman_gain_precision_identities A C hP hR xhat y_k).symm

private lemma batchKalman_step_equiv_base {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A)
    (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef)
    (hS₀ : S₀.PosDef) (hR : R.PosDef) (γ : ℕ → Bool) (xbar₀ : n → 𝕜) (y : ℕ → m → 𝕜) :
    (batchInfoMatrix A C Q S₀ R γ 0)⁻¹ = intermittentRiccati A C Q S₀ R γ 1 ∧
    batchFilterGain A C Q S₀ R γ 0 *ᵥ (fun r : ActiveBatchRow m n γ 0 ↦ match r.1 with
      | Sum.inl (i, a) => y (0 - i.1) a | Sum.inr a => xbar₀ a) =
      kalmanFilterState A C Q S₀ R γ xbar₀ y 1 := by
  let Ytilde0 : ActiveBatchRow m n γ 0 → 𝕜 := fun r ↦ match r.1 with
    | Sum.inl (i, a) => y (0 - i.1) a | Sum.inr a => xbar₀ a
  have hcov_unit := (posDef_batchMaskedNoiseCov A C hQ hS₀ hR γ 0).isUnit
  have hinfo_1 : (1 : Matrix n n 𝕜)ᴴ * S₀⁻¹ * (1 : Matrix n n 𝕜) = S₀⁻¹ := by simp
  have hgain_1 : ((1 : Matrix n n 𝕜)ᴴ * S₀⁻¹) *ᵥ xbar₀ = S₀⁻¹ *ᵥ xbar₀ := by simp
  cases hγ0 : γ 0
  · let e := activeBatchRowZeroFalseEquiv m n hγ0
    let T0 := (batchTildeT A C γ 0).submatrix e id
    have hT0 : T0 = (1 : Matrix n n 𝕜) * A⁻¹ := by
      ext i j; simp [T0, e, activeBatchRowZeroFalseEquiv, batchTildeT_apply, batchT_inr]
    have hSig0 : (batchMaskedNoiseCov A C Q S₀ R γ 0).submatrix e e = S₀ + T0 * Q * T0ᴴ := by
      ext i j
      change (batchMaskedNoiseCov A C Q S₀ R γ 0) (e i) (e j) = (S₀ + T0 * Q * T0ᴴ) i j
      rw [batchMaskedNoiseCov_def, batchGamma_sandwich_apply, batchNoiseCov_apply,
        Fin.sum_univ_one]
      simp_rw [fun (r d : n) ↦ show (batchG C 0 * batchF A 0) (e r).1 (0, d) = T0 r d by
        simp [e, activeBatchRowZeroFalseEquiv, batchG_mul_batchF_inr, hT0]]
      have hr : batchRBlk S₀ R 0 (e i).1 (e j).1 = S₀ i j := by
        simp [e, activeBatchRowZeroFalseEquiv]
      rw [Matrix.add_apply, hr, add_comm, sum_mul_Q_mul_star_eq]
    have hres := batch_step_false_core hA hQ hS₀ e T0 1 S₀
      (batchMaskedNoiseCov A C Q S₀ R γ 0) (batchTildeT A C γ 0) Ytilde0 xbar₀ xbar₀
      hS₀ hcov_unit rfl hT0 (mulVec_injective_of_isUnit isUnit_one) hSig0 hinfo_1 hgain_1 (by
        ext a; simp [Ytilde0, e, activeBatchRowZeroFalseEquiv])
    rw [intermittentRiccati_succ, intermittentRiccati_zero, hγ0, intermittentKalmanStep_false,
      kalmanFilterState_succ, kalmanFilterState_zero, hγ0]
    exact ⟨hres.1, hres.2⟩
  · let e := activeBatchRowZeroTrueEquiv m n hγ0
    let T0 := (batchTildeT A C γ 0).submatrix e id
    have hT0 : T0 = Matrix.fromRows (C * A⁻¹) ((1 : Matrix n n 𝕜) * A⁻¹) := by
      ext (a | a) j <;>
        simp [T0, e, activeBatchRowZeroTrueEquiv, batchTildeT_apply, batchT_inl, batchT_inr]
    have hSig0 : (batchMaskedNoiseCov A C Q S₀ R γ 0).submatrix e e =
        fromBlocks R 0 0 S₀ + T0 * Q * T0ᴴ := by
      ext r₁ r₂
      change (batchMaskedNoiseCov A C Q S₀ R γ 0) (e r₁) (e r₂) =
        (fromBlocks R 0 0 S₀ + T0 * Q * T0ᴴ) r₁ r₂
      rw [batchMaskedNoiseCov_def, batchGamma_sandwich_apply, batchNoiseCov_apply,
        Fin.sum_univ_one, Matrix.add_apply, add_comm]
      have hg : ∀ (r : m ⊕ n) (d : n), (batchG C 0 * batchF A 0) (e r).1 (0, d) = T0 r d := by
        intro r d; rcases r with a | a <;>
          simp [e, activeBatchRowZeroTrueEquiv, batchG_mul_batchF_inl, batchG_mul_batchF_inr, hT0]
      have hr : batchRBlk S₀ R 0 (e r₁).1 (e r₂).1 = fromBlocks R 0 0 S₀ r₁ r₂ := by
        rcases r₁ with a | a <;> rcases r₂ with b | b <;> simp [e, activeBatchRowZeroTrueEquiv]
      rw [hr]; congr 1; simp_rw [hg]; exact sum_mul_Q_mul_star_eq T0 Q r₁ r₂
    have hres := batch_step_true_core hA C hQ hS₀ hR e T0 1 S₀
      (batchMaskedNoiseCov A C Q S₀ R γ 0) (batchTildeT A C γ 0) Ytilde0 xbar₀ xbar₀ (y 0)
      hS₀ hcov_unit rfl hT0 (mulVec_injective_of_isUnit isUnit_one) hSig0 hinfo_1 hgain_1 (by
        ext (a | a) <;> simp [Ytilde0, e, activeBatchRowZeroTrueEquiv])
    rw [intermittentRiccati_succ, intermittentRiccati_zero, hγ0,
      kalmanFilterState_succ, kalmanFilterState_zero, hγ0]
    exact ⟨hres.1, hres.2⟩

private lemma batchTildeT_submatrix_shift {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) (k : ℕ) (r : ActiveBatchRow m n γ k) {r' : ActiveBatchRow m n γ (k + 1)}
    (hr' : r'.1 = match r.1 with
      | Sum.inl (i, a) => Sum.inl (i.succ, a) | Sum.inr a => Sum.inr a) (j : n) :
    batchTildeT A C γ (k + 1) r' j = (batchTildeT A C γ k * A⁻¹) r j := by
  rcases r with ⟨⟨i, a⟩ | a, hr⟩
  · rw [batchTildeT_apply, hr', batchT_inl, Fin.val_succ, pow_succ, ← Matrix.mul_assoc,
      Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [batchTildeT_apply, batchT_inl]
  · rw [batchTildeT_apply, hr', batchT_inr, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [batchTildeT_apply, batchT_inr]

private lemma batchMaskedNoiseCov_submatrix_false {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q S₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) {k : ℕ} (hγ : γ (k + 1) = false) :
    let e := activeBatchRowSuccFalseEquiv m n hγ
    let T_next := (batchTildeT A C γ (k + 1)).submatrix e id
    (batchMaskedNoiseCov A C Q S₀ R γ (k + 1)).submatrix e e =
      batchMaskedNoiseCov A C Q S₀ R γ k + T_next * Q * T_nextᴴ := by
  intro e T_next
  have hT_eq : T_next = batchTildeT A C γ k * A⁻¹ := by
    ext r j; refine batchTildeT_submatrix_shift A C γ k r ?_ j
    rcases r with ⟨⟨i, a⟩ | a, _⟩ <;> rfl
  ext r₁ r₂
  change (batchMaskedNoiseCov A C Q S₀ R γ (k + 1)) (e r₁) (e r₂) =
    (batchMaskedNoiseCov A C Q S₀ R γ k + T_next * Q * T_nextᴴ) r₁ r₂
  rw [batchMaskedNoiseCov_def, batchGamma_sandwich_apply, batchNoiseCov_apply,
    Fin.sum_univ_succ, Matrix.add_apply, add_assoc]
  have he_eq : ∀ r : ActiveBatchRow m n γ k, (e r).1 = match r.1 with
      | Sum.inl (i, a) => Sum.inl (i.succ, a) | Sum.inr a => Sum.inr a := fun r ↦ by
    rcases r with ⟨⟨i, a⟩ | a, _⟩ <;> rfl
  have h0 : ∀ r d, (batchG C (k + 1) * batchF A (k + 1)) (e r).1 (0, d) = T_next r d := fun r d ↦
    by rw [he_eq r, (batchG_mul_batchF_succ_shift A C γ k r).1 d, hT_eq]
  have hsucc : ∀ r (j : Fin (k + 1)) d, (batchG C (k + 1) * batchF A (k + 1)) (e r).1
      (j.succ, d) = (batchG C k * batchF A k) r.1 (j, d) := fun r j d ↦ by
    rw [he_eq r]; exact (batchG_mul_batchF_succ_shift A C γ k r).2 j d
  have hrblk : batchRBlk S₀ R (k + 1) (e r₁).1 (e r₂).1 = batchRBlk S₀ R k r₁.1 r₂.1 := by
    rcases r₁ with ⟨⟨i₁, a₁⟩ | a₁, _⟩ <;> rcases r₂ with ⟨⟨i₂, a₂⟩ | a₂, _⟩ <;>
      simp [e, activeBatchRowSuccFalseEquiv, Fin.ext_iff]
  simp_rw [h0, hsucc]; rw [sum_mul_Q_mul_star_eq, hrblk]
  rw [batchMaskedNoiseCov_def, batchGamma_sandwich_apply, batchNoiseCov_apply, add_comm]

private lemma batchMaskedNoiseCov_submatrix_true {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q S₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) {k : ℕ} (hγ : γ (k + 1) = true) :
    let e := activeBatchRowSuccTrueEquiv m n hγ
    let T_next := (batchTildeT A C γ (k + 1)).submatrix e id
    (batchMaskedNoiseCov A C Q S₀ R γ (k + 1)).submatrix e e =
      fromBlocks R 0 0 (batchMaskedNoiseCov A C Q S₀ R γ k) + T_next * Q * T_nextᴴ := by
  intro e T_next
  have he0 : ∀ a, (e (Sum.inl a)).1 = Sum.inl (0, a) := fun _ ↦ rfl
  have hes : ∀ s : ActiveBatchRow m n γ k, (e (Sum.inr s)).1 = match s.1 with
      | Sum.inl (i, a) => Sum.inl (i.succ, a) | Sum.inr a => Sum.inr a := fun s ↦ by
    rcases s with ⟨⟨i, a⟩ | a, _⟩ <;> rfl
  have hT_eq : T_next = Matrix.fromRows (C * A⁻¹) (batchTildeT A C γ k * A⁻¹) := by
    ext (a | r) j
    · change batchTildeT A C γ (k + 1) (e (Sum.inl a)) j = _
      rw [batchTildeT_apply, he0 a, batchT_inl]; simp
    · refine batchTildeT_submatrix_shift A C γ k r ?_ j
      rcases r with ⟨⟨i, a⟩ | a, _⟩ <;> rfl
  ext r₁ r₂
  change (batchMaskedNoiseCov A C Q S₀ R γ (k + 1)) (e r₁) (e r₂) =
    (fromBlocks R 0 0 (batchMaskedNoiseCov A C Q S₀ R γ k) + T_next * Q * T_nextᴴ) r₁ r₂
  rw [batchMaskedNoiseCov_def, batchGamma_sandwich_apply, batchNoiseCov_apply,
    Fin.sum_univ_succ, Matrix.add_apply, add_assoc]
  have hg0 : ∀ r d, (batchG C (k + 1) * batchF A (k + 1)) (e r).1 (0, d) =
      T_next r d := fun r d ↦ by
    rcases r with a | r
    · rw [he0 a, batchG_mul_batchF_succ_inl_zero]; simp [hT_eq]
    · rw [hes r, (batchG_mul_batchF_succ_shift A C γ k r).1 d]; simp [hT_eq]
  have hsucc_row : ∀ r (j : Fin (k + 1)) d,
      (batchG C (k + 1) * batchF A (k + 1)) (e r).1 (j.succ, d) =
        match r with | Sum.inl _ => 0 | Sum.inr s => (batchG C k * batchF A k) s.1 (j, d) :=
    fun r j d ↦ by
      rcases r with a | s
      · rw [he0 a, batchG_mul_batchF_succ_inl_zero]; simp
      · rw [hes s, (batchG_mul_batchF_succ_shift A C γ k s).2 j d]
  have hrblk : batchRBlk S₀ R (k + 1) (e r₁).1 (e r₂).1 = match r₁, r₂ with
      | Sum.inl a, Sum.inl b => R a b
      | Sum.inr s₁, Sum.inr s₂ => batchRBlk S₀ R k s₁.1 s₂.1 | _, _ => 0 := by
    rcases r₁ with a | ⟨⟨i₁, a₁⟩ | a₁, _⟩ <;> rcases r₂ with b | ⟨⟨i₂, a₂⟩ | a₂, _⟩ <;>
      simp only [e, activeBatchRowSuccTrueEquiv, Equiv.coe_fn_mk, batchRBlk_inl_inl,
        batchRBlk_inl_inr, batchRBlk_inr_inl, batchRBlk_inr_inr, Fin.succ_inj,
        Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, ↓reduceIte]
  simp_rw [hg0]; rw [sum_mul_Q_mul_star_eq]
  have htail : (∑ j : Fin (k + 1), ∑ d₁ : n, ∑ d₂ : n,
      (batchG C (k + 1) * batchF A (k + 1)) (e r₁).1 (j.succ, d₁) * Q d₁ d₂ *
        star ((batchG C (k + 1) * batchF A (k + 1)) (e r₂).1 (j.succ, d₂))) +
      batchRBlk S₀ R (k + 1) (e r₁).1 (e r₂).1 =
      fromBlocks R 0 0 (batchMaskedNoiseCov A C Q S₀ R γ k) r₁ r₂ := by
    simp only [hsucc_row, hrblk]
    rcases r₁ with a | s₁ <;> rcases r₂ with b | s₂
    · simp
    · simp
    · simp
    · rw [fromBlocks_apply₂₂, batchMaskedNoiseCov_def, batchGamma_sandwich_apply,
        batchNoiseCov_apply]
  rw [htail, add_comm]

private lemma batchKalman_step_equiv {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A)
    (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef)
    (hS₀ : S₀.PosDef) (hR : R.PosDef) (γ : ℕ → Bool) (xbar₀ : n → 𝕜) (y : ℕ → m → 𝕜)
    (k : ℕ) :
    (batchInfoMatrix A C Q S₀ R γ k)⁻¹ = intermittentRiccati A C Q S₀ R γ (k + 1) ∧
    batchFilterGain A C Q S₀ R γ k *ᵥ (fun r : ActiveBatchRow m n γ k ↦ match r.1 with
      | Sum.inl (i, a) => y (k - i.1) a | Sum.inr a => xbar₀ a) =
      kalmanFilterState A C Q S₀ R γ xbar₀ y (k + 1) := by
  induction k with
  | zero =>
    have hbase := batchKalman_step_equiv_base hA C hQ hS₀ hR γ xbar₀ y
    refine ⟨hbase.1, ?_⟩; convert hbase.2; next r => rcases r with ⟨⟨i, a⟩ | a, _⟩ <;> rfl
  | succ k ih =>
    let Ytildek : ActiveBatchRow m n γ k → 𝕜 := fun r ↦ match r.1 with
      | Sum.inl (i, a) => y (k - i.1) a | Sum.inr a => xbar₀ a
    let Ytilde_next : ActiveBatchRow m n γ (k + 1) → 𝕜 := fun r ↦ match r.1 with
      | Sum.inl (i, a) => y (k + 1 - i.1) a | Sum.inr a => xbar₀ a
    have hcov_k_pd := posDef_batchMaskedNoiseCov A C hQ hS₀ hR γ k
    have hcov_next_unit := (posDef_batchMaskedNoiseCov A C hQ hS₀ hR γ (k + 1)).isUnit
    have hPk_pd := posDef_intermittentRiccati_of_isUnit hA C hS₀ hQ hR γ (k + 1)
    have hinfo_det := (Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_batchInfoMatrix hA C hQ hS₀ hR γ k).isUnit
    have hinfo_k : batchInfoMatrix A C Q S₀ R γ k =
        (intermittentRiccati A C Q S₀ R γ (k + 1))⁻¹ := by
      have h := congrArg Inv.inv ih.1; rwa [nonsing_inv_nonsing_inv _ hinfo_det] at h
    have hgain_k : ((batchTildeT A C γ k)ᴴ * (batchMaskedNoiseCov A C Q S₀ R γ k)⁻¹) *ᵥ
        Ytildek = (intermittentRiccati A C Q S₀ R γ (k + 1))⁻¹ *ᵥ
          kalmanFilterState A C Q S₀ R γ xbar₀ y (k + 1) := by
      have hmul := congrArg (batchInfoMatrix A C Q S₀ R γ k).mulVec ih.2
      rwa [batchFilterGain_def, Matrix.mul_assoc, mulVec_mulVec, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hinfo_det, Matrix.one_mul, hinfo_k] at hmul
    cases hγ : γ (k + 1)
    · let e := activeBatchRowSuccFalseEquiv m n hγ
      let T_next := (batchTildeT A C γ (k + 1)).submatrix e id
      have hT_eq : T_next = batchTildeT A C γ k * A⁻¹ := by
        ext r j; refine batchTildeT_submatrix_shift A C γ k r ?_ j
        rcases r with ⟨⟨i, a⟩ | a, _⟩ <;> rfl
      have hY_comp : Ytilde_next ∘ e = Ytildek := by
        ext ⟨⟨i, a⟩ | a, hr⟩
        · change Ytilde_next (e ⟨Sum.inl (i, a), hr⟩) = Ytildek ⟨Sum.inl (i, a), hr⟩
          have heq : (e ⟨Sum.inl (i, a), hr⟩).1 = Sum.inl (i.succ, a) := rfl
          dsimp only [Ytilde_next, Ytildek]; rw [heq]; simp [Nat.succ_sub_succ_eq_sub]
        · rfl
      have hres := batch_step_false_core hA hQ hPk_pd e T_next (batchTildeT A C γ k)
        (batchMaskedNoiseCov A C Q S₀ R γ k) (batchMaskedNoiseCov A C Q S₀ R γ (k + 1))
        (batchTildeT A C γ (k + 1)) Ytilde_next Ytildek
        (kalmanFilterState A C Q S₀ R γ xbar₀ y (k + 1)) hcov_k_pd hcov_next_unit rfl hT_eq
        (batchTildeT_mulVec_injective hA C γ k)
        (batchMaskedNoiseCov_submatrix_false A C Q S₀ R γ hγ) hinfo_k hgain_k hY_comp
      rw [intermittentRiccati_succ, hγ, intermittentKalmanStep_false, kalmanFilterState_succ, hγ]
      dsimp only [Ytilde_next] at hres; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hres.1, ?_⟩; rw [batchFilterGain_def, batchInfoMatrix_def]
      convert hres.2; next r => rcases r with ⟨⟨i, a⟩ | a, _⟩ <;> rfl
    · let e := activeBatchRowSuccTrueEquiv m n hγ
      let T_next := (batchTildeT A C γ (k + 1)).submatrix e id
      have hT_eq : T_next = Matrix.fromRows (C * A⁻¹) (batchTildeT A C γ k * A⁻¹) := by
        ext (a | r) j
        · change batchTildeT A C γ (k + 1) (e (Sum.inl a)) j = _
          have heq : (e (Sum.inl a)).1 = Sum.inl (0, a) := rfl
          rw [batchTildeT_apply, heq, batchT_inl]; simp
        · refine batchTildeT_submatrix_shift A C γ k r ?_ j
          rcases r with ⟨⟨i, a⟩ | a, _⟩ <;> rfl
      have hY_comp : Ytilde_next ∘ e = Sum.elim (y (k + 1)) Ytildek := by
        ext (a | ⟨⟨i, a⟩ | a, hr⟩)
        · change Ytilde_next (e (Sum.inl a)) = y (k + 1) a
          have heq : (e (Sum.inl a)).1 = Sum.inl (0, a) := rfl
          dsimp only [Ytilde_next]; rw [heq]; simp
        · change Ytilde_next (e (Sum.inr ⟨Sum.inl (i, a), hr⟩)) = Ytildek ⟨Sum.inl (i, a), hr⟩
          have heq : (e (Sum.inr ⟨Sum.inl (i, a), hr⟩)).1 = Sum.inl (i.succ, a) := rfl
          dsimp only [Ytilde_next, Ytildek]; rw [heq]; simp [Nat.succ_sub_succ_eq_sub]
        · rfl
      have hres := batch_step_true_core hA C hQ hPk_pd hR e T_next (batchTildeT A C γ k)
        (batchMaskedNoiseCov A C Q S₀ R γ k) (batchMaskedNoiseCov A C Q S₀ R γ (k + 1))
        (batchTildeT A C γ (k + 1)) Ytilde_next Ytildek
        (kalmanFilterState A C Q S₀ R γ xbar₀ y (k + 1)) (y (k + 1))
        hcov_k_pd hcov_next_unit rfl hT_eq (batchTildeT_mulVec_injective hA C γ k)
        (batchMaskedNoiseCov_submatrix_true A C Q S₀ R γ hγ) hinfo_k hgain_k hY_comp
      rw [intermittentRiccati_succ, hγ, kalmanFilterState_succ, hγ]
      dsimp only [Ytilde_next] at hres; dsimp only; simp only [↓reduceIte]
      refine ⟨hres.1, ?_⟩; rw [batchFilterGain_def, batchInfoMatrix_def]
      convert hres.2; next r => rcases r with ⟨⟨i, a⟩ | a, _⟩ <;> rfl

/-- **Batch ML / Kalman error covariance formula**: for invertible `A`, `Q ≥ 0`, and `S₀, R > 0`,
the Kalman predictor covariance `P_{k+1}` equals
`(\widetilde T_k^H \mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1} \widetilde T_k)^{-1}`. -/
theorem intermittentRiccati_eq_batchInfoMatrix_inv {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A)
    (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef)
    (hS₀ : S₀.PosDef) (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati A C Q S₀ R γ (k + 1) = (batchInfoMatrix A C Q S₀ R γ k)⁻¹ :=
  (batchKalman_step_equiv hA C hQ hS₀ hR γ 0 0 k).1.symm

/-- **Batch GLS / Kalman state-estimate formula**: for invertible `A`, `Q ≥ 0`, and `S₀, R > 0`,
the Kalman filter state estimate `\hat x_{k+1|k}` equals the batch GLS estimator
`(\widetilde T_k^H \mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1} \widetilde T_k)^{-1}
\widetilde T_k^H \mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1} \widetilde Y_k`. -/
theorem batchEstimate_eq_kalmanFilterState {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A)
    (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef)
    (hS₀ : S₀.PosDef) (hR : R.PosDef) (γ : ℕ → Bool) (xbar₀ : n → 𝕜) (y : ℕ → m → 𝕜)
    (k : ℕ) :
    let Ytilde : ActiveBatchRow m n γ k → 𝕜 := fun r ↦ match r.1 with
      | Sum.inl (i, a) => y (k - i.1) a | Sum.inr a => xbar₀ a
    batchFilterGain A C Q S₀ R γ k *ᵥ Ytilde = kalmanFilterState A C Q S₀ R γ xbar₀ y (k + 1) :=
  (batchKalman_step_equiv hA C hQ hS₀ hR γ xbar₀ y k).2

/-- **Batch GLS / Kalman equivalence**: joint statement for `\hat x_{k+1|k}` and `P_{k+1}` for all
`k`. -/
theorem lemma_kalmanerror {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜}
    {R : Matrix m m 𝕜} (hQ : Q.PosSemidef) (hS₀ : S₀.PosDef) (hR : R.PosDef)
    (γ : ℕ → Bool) (xbar₀ : n → 𝕜) (y : ℕ → m → 𝕜) (k : ℕ) :
    let Ytilde : ActiveBatchRow m n γ k → 𝕜 := fun r ↦ match r.1 with
      | Sum.inl (i, a) => y (k - i.1) a | Sum.inr a => xbar₀ a
    kalmanFilterState A C Q S₀ R γ xbar₀ y (k + 1) = batchFilterGain A C Q S₀ R γ k *ᵥ Ytilde ∧
    intermittentRiccati A C Q S₀ R γ (k + 1) = (batchInfoMatrix A C Q S₀ R γ k)⁻¹ :=
  ⟨(batchEstimate_eq_kalmanFilterState hA C hQ hS₀ hR γ xbar₀ y k).symm,
    intermittentRiccati_eq_batchInfoMatrix_inv hA C hQ hS₀ hR γ k⟩

/-- Concrete `1 × 1` unstable detectable counterexample satisfying `(H1)–(H3)` showing that an
untilded factor `T_k^H` in the batch filter gain is dimensionally mismatched with
`\mathrm{Cov}(\widetilde e_k \mid \Gamma_k)^{-1}` when `γ 0 = false`, and that replacing the
masked factor with the full-vector untilded product
`(batchT A C 0)ᴴ * (batchNoiseCov A C Q S₀ R 0)⁻¹ *ᵥ Y₀` on `y₀ = 1, \bar x₀ = 0` yields a
nonzero estimate whereas `kalmanFilterState` gives `0`. -/
theorem kalmangain_untilded_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := diagonal (fun _ : Fin 1 ↦ (2 : ℝ))
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsDetectable A C ∧ IsComplexDiagonalizable (A.map Complex.ofRealHom) ∧
      Q.PosDef ∧ S₀.PosDef ∧ R.PosDef ∧
    Fintype.card ((Fin (0 + 1) × Fin 1) ⊕ Fin 1) ≠
      Fintype.card (ActiveBatchRow (Fin 1) (Fin 1) (fun _ ↦ false) 0) ∧
    kalmanFilterState A C Q S₀ R (fun _ ↦ false) 0 (fun _ _ ↦ 1) 1 = 0 ∧
    ((batchInfoMatrix A C Q S₀ R (fun _ ↦ false) 0)⁻¹ * (batchT A C 0)ᴴ *
      (batchNoiseCov A C Q S₀ R 0)⁻¹) *ᵥ (Sum.elim (fun _ ↦ (1 : ℝ)) 0) ≠ 0 := by
  intro A C Q S₀ R
  have hdiag : IsComplexDiagonalizable (A.map Complex.ofRealHom) := by
    rw [show A.map Complex.ofRealHom = diagonal (fun _ : Fin 1 ↦ (2 : ℂ)) from by
      ext i j; fin_cases i; fin_cases j; simp [A]]
    exact isComplexDiagonalizable_diagonal _
  have hcard : Fintype.card ((Fin (0 + 1) × Fin 1) ⊕ Fin 1) ≠
      Fintype.card (ActiveBatchRow (Fin 1) (Fin 1) (fun _ ↦ false) 0) := by
    rw [Fintype.card_congr (activeBatchRowZeroFalseEquiv (Fin 1) (Fin 1) rfl).symm]; simp
  have hAinv : A⁻¹ = diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [A])
  have hAunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by simp [A])
  let x : (Fin (0 + 1) × Fin 1) ⊕ Fin 1 → ℝ :=
    Sum.elim (fun _ ↦ (5 / 6 : ℝ)) (fun _ ↦ (-1 / 6 : ℝ))
  have hMx : batchNoiseCov A C Q S₀ R 0 *ᵥ x = Sum.elim (fun _ ↦ (1 : ℝ)) 0 := by
    ext (⟨i, a⟩ | a)
    · fin_cases i; fin_cases a
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        batchNoiseCov_apply, batchG_mul_batchF_inl, batchG_mul_batchF_inr, hAinv, C, Q, S₀, R, x]
      norm_num
    · fin_cases a
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        batchNoiseCov_apply, batchG_mul_batchF_inl, batchG_mul_batchF_inr, hAinv, C, Q, S₀, R, x]
      norm_num
  have hMinv : (batchNoiseCov A C Q S₀ R 0)⁻¹ *ᵥ (Sum.elim (fun _ ↦ (1 : ℝ)) 0) = x := by
    have hM_pd := posDef_batchNoiseCov A C PosDef.one.posSemidef PosDef.one PosDef.one 0
    rw [← hMx, mulVec_mulVec, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit),
      one_mulVec]
  have hinfo : (batchInfoMatrix A C Q S₀ R (fun _ ↦ false) 0)⁻¹ =
      diagonal (fun _ : Fin 1 ↦ (5 : ℝ)) := by
    rw [← intermittentRiccati_eq_batchInfoMatrix_inv hAunit C PosDef.one.posSemidef
      PosDef.one PosDef.one (fun _ ↦ false) 0, intermittentRiccati_succ,
      intermittentRiccati_zero, intermittentKalmanStep_false]
    ext i j; fin_cases i; fin_cases j; simp [A]; norm_num
  have hne : ((batchInfoMatrix A C Q S₀ R (fun _ ↦ false) 0)⁻¹ * (batchT A C 0)ᴴ *
      (batchNoiseCov A C Q S₀ R 0)⁻¹) *ᵥ (Sum.elim (fun _ ↦ (1 : ℝ)) 0) ≠ 0 := by
    intro h0; have hval := congrFun h0 0
    rw [← mulVec_mulVec, ← mulVec_mulVec, hMinv, hinfo] at hval
    simp only [Matrix.mulVec, dotProduct, diagonal_apply_eq, Fin.sum_univ_one,
      Fintype.sum_sum_type, Fintype.sum_prod_type, conjTranspose_apply, batchT_inl, batchT_inr,
      C, hAinv, x, Sum.elim_inl, Sum.elim_inr, star_trivial, Pi.zero_apply] at hval
    norm_num at hval
  exact ⟨⟨A, by simpa [A, C] using Matrix.isSchurStable_zero⟩, hdiag, PosDef.one, PosDef.one,
    PosDef.one, hcard, by simp [kalmanFilterState_succ, kalmanFilterState_zero], hne⟩
end BatchMeasurementAndKalmanEquiv

end Papers.arxiv_1005_2442
