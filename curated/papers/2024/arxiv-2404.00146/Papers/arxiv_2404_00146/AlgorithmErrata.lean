module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiyuan Yu, Jia He, Maggie Cheng, "Fast
   Orthogonal Matching Pursuit through Successive Regression", arXiv:2404.00146 (v1),
   https://arxiv.org/abs/2404.00146. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00146.BsrAlgorithm
public import Papers.arxiv_2404_00146.WeakRecovery

/-!
# Counterexamples for Literal `OMP-SR` and `BSR` Pseudocode (`z_0 = 1` Intercept)

This module formalizes concrete rational unit-column dictionary counterexamples under standard
Lean axioms for the literal intercept-initialized (`z_0 = 1`) pseudocode of `alg:omp-sr`
(`model.tex:13-33`) and `alg:bsr` (`model.tex:89-120`) in Yu–He–Cheng (`arXiv:2404.00146v1`):

1. **Concrete $4 \times 4$ non-orthogonal rational unit-column dictionary `literalAlgCeDict`**:
   Columns satisfy $\|\boldsymbol{\varphi}_j\|_2 = 1$, mutual coherence $\mu = 12 / 37 > 0$,
   $(2k - 1)\mu = 36 / 37 < 1$ and $\mu_1(1) + \mu_1(2) = 24 / 37 < 1$ for $k = 2$, and full
   column rank on every column subset.
2. **Single-atom (`c = 1`) failure on exact $2$-sparse signal $\boldsymbol{x}_1 = (10, 1, 0, 0)$**:
   - Repaired `OMP-SR`, `OMP`, `BSR`, and `gOMP` all recover $\boldsymbol{x}_1$ exactly in $2$
     steps with zero residual (`literalAlgCe_repaired_recovers`).
   - Literal `alg:omp-sr` has nonzero first direction
     $\boldsymbol{z}_1 = (7/50, 7/50, -7/50, -7/50)$ ($\|\boldsymbol{z}_1\|_2^2 = 49 / 625 > 0$)
     whenever $j_0 = 0$ (the unique step-0 greedy atom), produces step-1 residual
     $\boldsymbol{r}^1 = (25/14)\mathbf{1}$ violating residual orthogonality
     ($\langle \boldsymbol{\varphi}_0, \boldsymbol{r}^1 \rangle = 24 / 7 \ne 0$), uniquely
     mis-selects atom $2$ instead of atom $1$ at step 1, and unconditionally satisfies
     `literalOmpSrRun literalAlgCeDict 2 literalAlgCeObs₁ ≠ literalAlgCeSignal₁` with nonzero
     step-2 residual for every atom sequence (`literalAlgCe_ompSrRun_ne_signal`).
   - Closed-loop literal `alg:bsr` with $c = 1, \delta = 0$ (`literalBsrBlocksWithTol`) selects
     `{0}` then `{2}`, violates step-1 residual orthogonality ($24 / 7 \ne 0$), fails recovery
     (`literalBsrRun ≠ x₁`), and leaves a nonzero step-2 residual.
3. **Block (`c = 2`) rank-collapse and 1-step failure on $\boldsymbol{x}_2 = (17/25, 31/25, 0,
   0)$**:
   - Repaired `BSR` and `gOMP` (`c = 2, δ = 0, κ = 1`) uniquely select `{0, 1}` and recover
     $\boldsymbol{x}_2$ exactly in $\lceil 2 / 2 \rceil = 1$ step
     (`literalAlgCe_c2_repaired_recovers`).
   - Closed-loop literal `alg:bsr` selects `{0, 1}` at step 0, yet `literalBsrInterceptProj`
     collapses rank from $2$ to $1$, yielding $\boldsymbol{r}^1 = (1/2, 1/2, 1/2, 1/2) \ne 0$,
     violating orthogonality against both $\boldsymbol{\varphi}_0$ ($24 / 25 \ne 0$) and
     $\boldsymbol{\varphi}_1$ ($7 / 25 \ne 0$), and failing 1-step recovery
     (`literalAlgCe_bsr_c2_fails_recovery`).
4. **Multi-step literal `alg:bsr` block-direction collapse and `Z_{Γ_l}^+ a_j` analysis
   (`model.tex:100`)**:
   Although literal `alg:bsr` preserves mutual orthogonality $Z_{\Gamma_l}^\top Z_{\Gamma_m} = 0$
   and $Z_{\Gamma_l}^\top \mathbf{1} = 0$ (so regressing $\boldsymbol{a}_j$ onto $Z_{\Gamma_l}$
   matches regressing updated $\boldsymbol{z}_j$), projecting out $\boldsymbol{z}_0 = \mathbf{1}$
   collapses `literalBsrBlockDir` to $0$ on $\{0\}, \{1\}$ while repaired `bsrBlockDir` retains
   full rank.

## Main declarations

- `Papers.arxiv_2404_00146.literalAlgCeDict`, `Papers.arxiv_2404_00146.literalAlgCeSignal₁`,
  `literalAlgCeSignal₁_def`, `Papers.arxiv_2404_00146.literalAlgCeSignal₂`,
  `literalAlgCeSignal₂_def`
- `Papers.arxiv_2404_00146.literalAlgCe_coherence_lt_one`
- `Papers.arxiv_2404_00146.literalAlgCe_repaired_recovers`
- `Papers.arxiv_2404_00146.literalAlgCe_ompSr_residual_not_orth_of_seq`
- `Papers.arxiv_2404_00146.literalAlgCe_ompSr_fails_recovery_of_seq`
- `Papers.arxiv_2404_00146.literalAlgCe_ompSrRun_ne_signal`
- `Papers.arxiv_2404_00146.literalAlgCe_bsr_c1_fails_recovery`
- `Papers.arxiv_2404_00146.literalAlgCe_c2_repaired_recovers`
- `Papers.arxiv_2404_00146.literalAlgCe_bsr_c2_fails_recovery`
- `Papers.arxiv_2404_00146.transpose_literalBsrBlockDir_mul_allOnesVec`
- `Papers.arxiv_2404_00146.literalBsrBlockGamma_eq_pinv_updated`

## Source correspondence

- Section 2 (`model.tex:13-33`, `alg:omp-sr`; `model.tex:89-120`, `alg:bsr`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00146

/-! ### Section 0: Shared Coherence, Selector, and Pseudoinverse Helpers -/

private lemma isUnitColumnDictionary_of_inner_self {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    (h : ∀ j : Fin d, ⟪Φ.colEuclidean j, Φ.colEuclidean j⟫_ℝ = 1) :
    IsUnitColumnDictionary Φ := by
  intro j
  have hsq : ‖Φ.colEuclidean j‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h j]
  nlinarith [norm_nonneg (Φ.colEuclidean j)]

private lemma mutualCoherence_eq_of_unit {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    (hunit : IsUnitColumnDictionary Φ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hle : ∀ i j : Fin d, i ≠ j → |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| ≤ μ)
    {a b : Fin d} (hab : a ≠ b) (heq : |⟪Φ.colEuclidean a, Φ.colEuclidean b⟫_ℝ| = μ) :
    Φ.mutualCoherence = μ := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.mutualCoherence_le_iff _ hμ).mpr fun i j hij ↦ ?_
    rw [hunit i, hunit j, mul_one, div_one]; exact hle i j hij
  · have h := Matrix.abs_inner_colEuclidean_le_mutualCoherence Φ hab
    rw [hunit a, hunit b, mul_one, mul_one, heq] at h; exact h

private lemma cumulativeCoherence_eq_of_bounds {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ j : Fin d,
      ∑ i ∈ Finset.univ.erase j, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| ≤ C)
    {Λ : Finset (Fin d)} {j : Fin d} (hj : j ∉ Λ) (hcard : Λ.card = m)
    (heq : ∑ i ∈ Λ, |⟪Φ.colEuclidean i, Φ.colEuclidean j⟫_ℝ| = C) :
    cumulativeCoherence Φ m = C := by
  refine le_antisymm ?_ ?_
  · refine (cumulativeCoherence_le_iff _ m hC).mpr fun Λ' j' _ hj' ↦ ?_
    have hsub := Finset.subset_erase.mpr ⟨Finset.subset_univ Λ', hj'⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans (hle j')
  · have hsum := sum_abs_inner_le_cumulativeCoherence Φ hj
    rw [hcard, heq] at hsum; exact hsum

private lemma chooseOmpAtom_eq_of_unique {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Γ : Finset (Fin d)} {r : EuclideanSpace ℝ (Fin N)} {j₀ : Fin d}
    (hj₀ : j₀ ∈ Finset.univ \ Γ)
    (hstrict : ∀ i ∈ Finset.univ \ Γ, i ≠ j₀ →
      |⟪Φ.colEuclidean i, r⟫_ℝ| < |⟪Φ.colEuclidean j₀, r⟫_ℝ|)
    (h : Γ.card < d) : chooseOmpAtom Φ Γ r h = j₀ := by
  have hch := chooseOmpAtom_isOmpGreedyChoice Φ Γ r h
  rw [isOmpGreedyChoice_iff] at hch
  by_contra hne
  exact absurd (hch.2 j₀ hj₀) (not_le_of_gt (hstrict _ hch.1 hne))

private lemma chooseBsrBlock_eq_of_unique {N d c : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {Γ Ω₀ : Finset (Fin d)} {r : EuclideanSpace ℝ (Fin N)}
    (hΩ₀sub : Ω₀ ⊆ Finset.univ \ Γ) (hΩ₀card : Ω₀.card = c)
    (hstrict : ∀ Ω ⊆ Finset.univ \ Γ, Ω.card = c → Ω ≠ Ω₀ →
      blockCorrNorm Φ Ω r < blockCorrNorm Φ Ω₀ r)
    (h : Γ.card + c ≤ d) : chooseBsrBlock Φ c Γ r h = Ω₀ := by
  have hch := chooseBsrBlock_isBsrGreedyBlock Φ c Γ r h
  rw [isBsrGreedyBlock_iff] at hch
  by_contra hne
  exact absurd (hch.2.2 Ω₀ hΩ₀sub hΩ₀card) (not_le_of_gt (hstrict _ hch.1 hch.2.1 hne))

private lemma toEuclideanLin_literalOmpSrEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) (y : EuclideanSpace ℝ (Fin N)) (κ : ℕ) :
    Φ.toEuclideanLin (literalOmpSrEstimate Φ j y κ) =
      ∑ l ∈ Finset.Icc 1 κ, literalOmpSrCoeff Φ j y κ l • Φ.colEuclidean (j (l - 1)) := by
  rw [toEuclideanLin_eq_sum_smul_colEuclidean,
    ← Finset.sum_fiberwise_of_maps_to (g := fun l ↦ j (l - 1)) (s := Finset.Icc 1 κ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      (fun l ↦ literalOmpSrCoeff Φ j y κ l • Φ.colEuclidean (j (l - 1)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [literalOmpSrEstimate_def]
  change (∑ l ∈ (Finset.Icc 1 κ).filter (fun l ↦ j (l - 1) = i),
    literalOmpSrCoeff Φ j y κ l) • Φ.colEuclidean i = _
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]

private lemma literalOmpSrResidual_eq_sub_toEuclideanLin {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) (y : EuclideanSpace ℝ (Fin N)) (κ : ℕ) :
    literalOmpSrResidual Φ j y κ = y - Φ.toEuclideanLin (literalOmpSrEstimate Φ j y κ) := by
  rw [literalOmpSrResidual_def, toEuclideanLin_literalOmpSrEstimate]

private lemma literalBsrEstimate_apply_of_notMem {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) {j : Fin d}
    (hj : j ∉ (Finset.range t).biUnion blocks) :
    literalBsrEstimate Φ blocks y t j = 0 := by
  rw [literalBsrEstimate_def]; simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun m hm ↦ LinearIsometry.piLpExtendByZero_apply_eq_zero ?_ _
  simpa using fun hjm ↦ hj (Finset.mem_biUnion.mpr ⟨m, hm, hjm⟩)

private lemma literalBsrResidual_eq_sub_toEuclideanLin {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    literalBsrResidual Φ blocks y t = y - Φ.toEuclideanLin (literalBsrEstimate Φ blocks y t) := by
  rw [literalBsrResidual_def, literalBsrEstimate_def, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ (toEuclideanLin_piLpExtendByZero Φ (blocks m) _).symm

private lemma pinv_mul_eq_zero_of_transpose_mul {N : ℕ} {α β : Type*} [Fintype α]
    (Z : Matrix (Fin N) α ℝ) (B : Matrix (Fin N) β ℝ)
    (h : Zᵀ * B = 0) : Z.pinv * B = 0 := by
  classical
  have hpinv_id : Z.pinv = (Z.pinv * Z.pinvᴴ) * Zᵀ := by
    calc
      Z.pinv = Z.pinv * Z * Z.pinv := (Matrix.pinv_mul_self_mul_pinv Z).symm
      _ = Z.pinv * (Z * Z.pinv) := Matrix.mul_assoc _ _ _
      _ = Z.pinv * (Z * Z.pinv)ᴴ := by rw [(Matrix.isHermitian_mul_pinv Z).eq]
      _ = Z.pinv * (Z.pinvᴴ * Zᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = (Z.pinv * Z.pinvᴴ) * Zᵀ := by
          rw [Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial Z]
  rw [hpinv_id, Matrix.mul_assoc, h, Matrix.mul_zero]

private lemma pinv_outerProduct {N : ℕ} {α : Type*} [Fintype α]
    (u : Fin N → ℝ) (w : α → ℝ) (hu : ∑ i : Fin N, u i * u i = 1)
    {nw : ℝ} (hnw : nw = ∑ j : α, w j * w j) (hnw_ne : nw ≠ 0) :
    (Matrix.of fun i j ↦ u i * w j).pinv = Matrix.of fun j i ↦ (w j / nw) * u i := by
  let M : Matrix (Fin N) α ℝ := Matrix.of fun i j ↦ u i * w j
  let G : Matrix α (Fin N) ℝ := Matrix.of fun j i ↦ (w j / nw) * u i
  change M.pinv = G; symm
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hMG : M * G = Matrix.of fun i₁ i₂ ↦ u i₁ * u i₂ := by
    ext i₁ i₂; rw [Matrix.mul_apply]; simp only [M, G, Matrix.of_apply]
    calc
      ∑ j : α, (u i₁ * w j) * ((w j / nw) * u i₂)
        = (u i₁ * u i₂) * ((∑ j : α, w j * w j) / nw) := by
          rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = u i₁ * u i₂ := by rw [← hnw, div_self hnw_ne, mul_one]
  have hGM : G * M = Matrix.of fun j₁ j₂ ↦ (w j₁ * w j₂) / nw := by
    ext j₁ j₂; rw [Matrix.mul_apply]; simp only [M, G, Matrix.of_apply]
    calc
      ∑ i : Fin N, ((w j₁ / nw) * u i) * (u i * w j₂)
        = ((w j₁ * w j₂) / nw) * ∑ i : Fin N, u i * u i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (w j₁ * w j₂) / nw := by rw [hu, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; rw [Matrix.mul_apply, hMG]; simp only [M, Matrix.of_apply]
    calc
      ∑ i' : Fin N, (u i * u i') * (u i' * w j)
        = (u i * w j) * ∑ i' : Fin N, u i' * u i' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ ↦ by ring
      _ = u i * w j := by rw [hu, mul_one]
  · ext j i; rw [Matrix.mul_apply, hGM]; simp only [G, Matrix.of_apply]
    calc
      ∑ j' : α, ((w j * w j') / nw) * ((w j' / nw) * u i)
        = ((w j / nw) * u i) * ((∑ j' : α, w j' * w j') / nw) := by
          rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by ring
      _ = (w j / nw) * u i := by rw [← hnw, div_self hnw_ne, mul_one]
  · refine Matrix.IsHermitian.ext fun i₁ i₂ ↦ ?_
    rw [hMG]; simp only [Matrix.of_apply, star_trivial, mul_comm]
  · refine Matrix.IsHermitian.ext fun j₁ j₂ ↦ ?_
    rw [hGM]; simp only [Matrix.of_apply, star_trivial, mul_comm]

/-! ### Section 1: Concrete $4 \times 4$ Rational Unit-Column Dictionary and Signals -/

/-- Concrete rational $4 \times 4$ unit-column dictionary with $\mu = 12 / 37$ used to refute the
literal `z_0 = 1` intercept initialization of `alg:omp-sr` (`model.tex:13-33`) and `alg:bsr`
(`model.tex:89-120`). -/
noncomputable def literalAlgCeDict : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(31 / 50 : ℝ), -17 / 50, 1247 / 1850, 1 / 2;
     31 / 50, -17 / 50, -503 / 1850, -1 / 2;
     17 / 50, 31 / 50, 1079 / 1850, -1 / 2;
     17 / 50, 31 / 50, -671 / 1850, 1 / 2]

/-- Definitional formula for `literalAlgCeDict`. -/
theorem literalAlgCeDict_def :
    literalAlgCeDict =
      !![(31 / 50 : ℝ), -17 / 50, 1247 / 1850, 1 / 2;
         31 / 50, -17 / 50, -503 / 1850, -1 / 2;
         17 / 50, 31 / 50, 1079 / 1850, -1 / 2;
         17 / 50, 31 / 50, -671 / 1850, 1 / 2] := by rfl

private lemma literalAlgCe_inner_cols (i j : Fin 4) :
    ⟪literalAlgCeDict.colEuclidean i, literalAlgCeDict.colEuclidean j⟫_ℝ =
      if i = j then 1 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 12 / 37 else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
  fin_cases i <;> fin_cases j <;> norm_num [literalAlgCeDict]

/-- `literalAlgCeDict` has unit-norm columns. -/
theorem literalAlgCe_isUnitColumnDictionary : IsUnitColumnDictionary literalAlgCeDict :=
  isUnitColumnDictionary_of_inner_self fun j ↦ by rw [literalAlgCe_inner_cols]; simp

/-- `literalAlgCeDict` has mutual coherence $\mu = 12 / 37$. -/
theorem literalAlgCe_mutualCoherence : literalAlgCeDict.mutualCoherence = 12 / 37 := by
  refine mutualCoherence_eq_of_unit literalAlgCe_isUnitColumnDictionary (by norm_num)
    (fun i j hij ↦ ?_) (by decide : (0 : Fin 4) ≠ 2) ?_
  · rw [literalAlgCe_inner_cols, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    split_ifs <;> norm_num
  · rw [literalAlgCe_inner_cols]; norm_num

/-- `literalAlgCeDict` satisfies $(2k - 1)\mu = 36 / 37 < 1$ and
$\mu_1(1) + \mu_1(2) = 24 / 37 < 1$ for $k = 2$, and every column submatrix has full column rank. -/
theorem literalAlgCe_coherence_lt_one :
    0 < literalAlgCeDict.mutualCoherence ∧
      (2 * (2 : ℝ) - 1) * literalAlgCeDict.mutualCoherence = 36 / 37 ∧
      (2 * (2 : ℝ) - 1) * literalAlgCeDict.mutualCoherence < 1 ∧
      cumulativeCoherence literalAlgCeDict 1 = 12 / 37 ∧
      cumulativeCoherence literalAlgCeDict 2 = 12 / 37 ∧
      cumulativeCoherence literalAlgCeDict 1 + cumulativeCoherence literalAlgCeDict 2 = 24 / 37 ∧
      cumulativeCoherence literalAlgCeDict 1 + cumulativeCoherence literalAlgCeDict 2 < 1 ∧
      cumulativeCoherence literalAlgCeDict 3 = 12 / 37 ∧
      (∀ S : Finset (Fin 4), Function.Injective (submatrixCols literalAlgCeDict S).mulVec) ∧
      Function.Injective literalAlgCeDict.mulVec := by
  have h1 : cumulativeCoherence literalAlgCeDict 1 = 12 / 37 := by
    rw [cumulativeCoherence_one literalAlgCe_isUnitColumnDictionary, literalAlgCe_mutualCoherence]
  have h2 : cumulativeCoherence literalAlgCeDict 2 = 12 / 37 := by
    refine cumulativeCoherence_eq_of_bounds (by norm_num) (fun j ↦ ?_)
      (by decide : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) (by decide) ?_
    · fin_cases j <;> simp [Fin.sum_univ_four, literalAlgCe_inner_cols] <;> norm_num
    · simp [literalAlgCe_inner_cols]; norm_num
  have h3 : cumulativeCoherence literalAlgCeDict 3 = 12 / 37 := by
    refine cumulativeCoherence_eq_of_bounds (by norm_num) (fun j ↦ ?_)
      (by decide : (2 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 4))) (by decide) ?_
    · fin_cases j <;> simp [Fin.sum_univ_four, literalAlgCe_inner_cols] <;> norm_num
    · simp [literalAlgCe_inner_cols]; norm_num
  have hinjS : ∀ S : Finset (Fin 4),
      Function.Injective (submatrixCols literalAlgCeDict S).mulVec := by
    intro S
    refine mulVec_submatrixCols_injective_of_cumulativeCoherence
      literalAlgCe_isUnitColumnDictionary ?_
    have hcard : S.card - 1 ≤ 3 := by
      have hs : S.card ≤ 4 := by simpa using Finset.card_le_univ S
      omega
    have hm := cumulativeCoherence_mono literalAlgCeDict hcard (by decide : 3 < 4)
    linarith
  have hinjAll : Function.Injective literalAlgCeDict.mulVec := by
    intro u₁ u₂ hu
    let e : (Finset.univ : Finset (Fin 4)) ≃ Fin 4 :=
      ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    have hsub : (submatrixCols literalAlgCeDict Finset.univ) *ᵥ (fun j ↦ u₁ j.1) =
        (submatrixCols literalAlgCeDict Finset.univ) *ᵥ (fun j ↦ u₂ j.1) := by
      ext i
      calc
        ∑ j : (Finset.univ : Finset (Fin 4)), literalAlgCeDict i j.1 * u₁ j.1
          = ∑ j : Fin 4, literalAlgCeDict i j * u₁ j :=
            Finset.sum_equiv e (by simp) (fun _ _ ↦ rfl)
        _ = (literalAlgCeDict *ᵥ u₁) i := rfl
        _ = (literalAlgCeDict *ᵥ u₂) i := congr_fun hu i
        _ = ∑ j : Fin 4, literalAlgCeDict i j * u₂ j := rfl
        _ = ∑ j : (Finset.univ : Finset (Fin 4)), literalAlgCeDict i j.1 * u₂ j.1 :=
            (Finset.sum_equiv e (by simp) (fun _ _ ↦ rfl)).symm
    exact funext fun j ↦ congr_fun (hinjS Finset.univ hsub) ⟨j, Finset.mem_univ j⟩
  refine ⟨by rw [literalAlgCe_mutualCoherence]; norm_num,
    by rw [literalAlgCe_mutualCoherence]; norm_num,
    by rw [literalAlgCe_mutualCoherence]; norm_num,
    h1, h2, by linarith, by linarith, h3, hinjS, hinjAll⟩

/-- Concrete exact $2$-sparse signal $\boldsymbol{x}_1 = (10, 1, 0, 0)$ for the `c = 1`
literal `alg:omp-sr` and `alg:bsr` counterexamples. -/
def literalAlgCeSignal₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![10, 1, 0, 0]

/-- Definitional formula for `literalAlgCeSignal₁`. -/
theorem literalAlgCeSignal₁_def :
    literalAlgCeSignal₁ = WithLp.toLp 2 ![10, 1, 0, 0] := by
  rfl

/-- Coordinate evaluation for `literalAlgCeSignal₁`. -/
@[simp]
theorem literalAlgCeSignal₁_apply (j : Fin 4) :
    literalAlgCeSignal₁ j = (![10, 1, 0, 0] : Fin 4 → ℝ) j := by
  rfl

/-- Observation $\boldsymbol{y}_1 = \Phi \boldsymbol{x}_1$ for the `c = 1` counterexamples. -/
noncomputable def literalAlgCeObs₁ : EuclideanSpace ℝ (Fin 4) :=
  literalAlgCeDict.toEuclideanLin literalAlgCeSignal₁

/-- Definitional formula for `literalAlgCeObs₁`. -/
theorem literalAlgCeObs₁_def :
    literalAlgCeObs₁ = literalAlgCeDict.toEuclideanLin literalAlgCeSignal₁ := by
  rfl

/-- Coordinate evaluation for `literalAlgCeObs₁`. -/
@[simp]
theorem literalAlgCeObs₁_apply (i : Fin 4) :
    literalAlgCeObs₁ i = (![293 / 50, 293 / 50, 201 / 50, 201 / 50] : Fin 4 → ℝ) i := by
  rw [literalAlgCeObs₁_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, literalAlgCeSignal₁_apply]
  fin_cases i <;> norm_num [literalAlgCeDict]

/-- Support and exact $2$-sparsity of `literalAlgCeSignal₁`. -/
theorem literalAlgCe_signal₁_props :
    signalSupport literalAlgCeSignal₁ = ({0, 1} : Finset (Fin 4)) ∧
      EuclideanSpace.l0Norm literalAlgCeSignal₁ = 2 ∧ IsExactSparse 2 literalAlgCeSignal₁ := by
  have hsupp : signalSupport literalAlgCeSignal₁ = ({0, 1} : Finset (Fin 4)) := by
    ext j; fin_cases j <;> simp [mem_signalSupport_iff]
  have hl0 : EuclideanSpace.l0Norm literalAlgCeSignal₁ = 2 := by
    rw [← card_signalSupport_eq_l0Norm, hsupp]; decide
  exact ⟨hsupp, hl0, hl0⟩

/-- Concrete exact $2$-sparse signal $\boldsymbol{x}_2 = (17/25, 31/25, 0, 0)$ for the `c = 2`
literal `alg:bsr` rank-collapse counterexample. -/
noncomputable def literalAlgCeSignal₂ : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![17 / 25, 31 / 25, 0, 0]

/-- Definitional formula for `literalAlgCeSignal₂`. -/
theorem literalAlgCeSignal₂_def :
    literalAlgCeSignal₂ = WithLp.toLp 2 ![17 / 25, 31 / 25, 0, 0] := by
  rfl

/-- Coordinate evaluation for `literalAlgCeSignal₂`. -/
@[simp]
theorem literalAlgCeSignal₂_apply (j : Fin 4) :
    literalAlgCeSignal₂ j = (![17 / 25, 31 / 25, 0, 0] : Fin 4 → ℝ) j := by
  rfl

/-- Observation $\boldsymbol{y}_2 = \Phi \boldsymbol{x}_2 = (0, 0, 1, 1)$ for the `c = 2`
counterexample. -/
noncomputable def literalAlgCeObs₂ : EuclideanSpace ℝ (Fin 4) :=
  literalAlgCeDict.toEuclideanLin literalAlgCeSignal₂

/-- Definitional formula for `literalAlgCeObs₂`. -/
theorem literalAlgCeObs₂_def :
    literalAlgCeObs₂ = literalAlgCeDict.toEuclideanLin literalAlgCeSignal₂ := by rfl

/-- Coordinate evaluation for `literalAlgCeObs₂`. -/
@[simp]
theorem literalAlgCeObs₂_apply (i : Fin 4) :
    literalAlgCeObs₂ i = (![0, 0, 1, 1] : Fin 4 → ℝ) i := by
  rw [literalAlgCeObs₂_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, literalAlgCeSignal₂_apply]
  fin_cases i <;> norm_num [literalAlgCeDict]

/-- Support and exact $2$-sparsity of `literalAlgCeSignal₂`. -/
theorem literalAlgCe_signal₂_props :
    signalSupport literalAlgCeSignal₂ = ({0, 1} : Finset (Fin 4)) ∧
      EuclideanSpace.l0Norm literalAlgCeSignal₂ = 2 ∧ IsExactSparse 2 literalAlgCeSignal₂ := by
  have hsupp : signalSupport literalAlgCeSignal₂ = ({0, 1} : Finset (Fin 4)) := by
    ext j; fin_cases j <;> simp [mem_signalSupport_iff]
  have hl0 : EuclideanSpace.l0Norm literalAlgCeSignal₂ = 2 := by
    rw [← card_signalSupport_eq_l0Norm, hsupp]; decide
  exact ⟨hsupp, hl0, hl0⟩

/-! ### Section 2: Repaired `OMP-SR`, `OMP`, `BSR`, and `gOMP` Exact Recovery (`c = 1`) -/

/-- On `literalAlgCeDict` and signal $\boldsymbol{x}_1 = (10, 1, 0, 0)$, all repaired algorithms
(`ompSrRun`, `ompRun`, `bsrRun`, `gompRun` at $c = 1$) recover $\boldsymbol{x}_1$ exactly in $2$
steps with zero residual. -/
theorem literalAlgCe_repaired_recovers :
    ompSrRun literalAlgCeDict 2 literalAlgCeObs₁ = literalAlgCeSignal₁ ∧
      ompRun literalAlgCeDict 2 literalAlgCeObs₁ = literalAlgCeSignal₁ ∧
      bsrRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ = literalAlgCeSignal₁ ∧
      gompRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ = literalAlgCeSignal₁ ∧
      bsrAlgResidual literalAlgCeDict
        (bsrBlocksWithTol literalAlgCeDict 1 0 literalAlgCeObs₁) literalAlgCeObs₁ 2 = 0 ∧
      ∀ hd : 0 < 4,
        ompSrResidual literalAlgCeDict
          (ompSrAtomSeq literalAlgCeDict literalAlgCeObs₁ hd) literalAlgCeObs₁ 2 = 0 := by
  have htrace := (gompSupportWithTol_isGompThresholdTrace literalAlgCeDict 1 0 literalAlgCeObs₁
    (by decide : 2 * 1 ≤ 4)).to_isGompSupportTrace
  have hstep : ∀ t < 2,
      let r := literalAlgCeObs₁ -
        (submatrixCols literalAlgCeDict (gompSupportWithTol literalAlgCeDict 1 0
          literalAlgCeObs₁ t)).toEuclideanLin
            (pinvLeastSquares literalAlgCeDict
              (gompSupportWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ t) literalAlgCeObs₁)
      (r = 0 ∧ gompSupportWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ (t + 1) =
        gompSupportWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ t) ∨
        ∃ Ω ⊆ Finset.univ \ gompSupportWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ t,
          Ω.card = 1 ∧ gompSupportWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ (t + 1) =
            gompSupportWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ t ∪ Ω ∧
          ∀ Ω' ⊆ Finset.univ \ gompSupportWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ t,
            Ω'.card = 1 →
              blockCorrNorm literalAlgCeDict Ω' r ≤ blockCorrNorm literalAlgCeDict Ω r := by
    intro t ht
    rw [isGompSupportTrace_def] at htrace
    rcases htrace.2 t ht with ⟨hr0, heq⟩ | ⟨_, Ω, hΩ, heq⟩
    · rw [bsrResidual_def] at hr0
      exact Or.inl ⟨hr0, heq⟩
    · rw [isBsrGreedyBlock_iff, bsrResidual_def] at hΩ
      exact Or.inr ⟨Ω, hΩ.1, hΩ.2.1, heq, hΩ.2.2⟩
  obtain ⟨hres_gomp, hgomp, _⟩ := bsr_weak_coherence_recovery_c_one_of_mutualCoherence
    literalAlgCe_isUnitColumnDictionary (by decide) literalAlgCe_signal₁_props.2.2.isSparse
    literalAlgCeObs₁_def (gompSupportWithTol_zero _ _ _ _) hstep
    literalAlgCe_coherence_lt_one.2.2.1
  have hgomp_eq : gompRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ = literalAlgCeSignal₁ := by
    simpa [gompRun_def, bsrEstimate_def] using hgomp
  have hbsr_eq : bsrRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ =
      gompRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ :=
    bsrRun_eq_gompRun literalAlgCeDict 1 0 2 literalAlgCeObs₁
      (literalAlgCe_coherence_lt_one.2.2.2.2.2.2.2.2.1 _)
  have hbsr_res : bsrAlgResidual literalAlgCeDict
      (bsrBlocksWithTol literalAlgCeDict 1 0 literalAlgCeObs₁) literalAlgCeObs₁ 2 = 0 := by
    rw [(bsrBlocksWithTol_support_and_residual_eq literalAlgCeDict 1 0 literalAlgCeObs₁ 2).2,
      bsrResidual_def]
    exact hres_gomp
  have homp_eq : ompRun literalAlgCeDict 2 literalAlgCeObs₁ =
      gompRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ := by
    rw [ompRun_def, gompRun_def, ompSupport_def, gompSupport_def]
  have hompsr_eq := ompSrRun_eq_bsrEstimate_and_ompRun literalAlgCeDict 2 literalAlgCeObs₁
    (literalAlgCe_coherence_lt_one.2.2.2.2.2.2.2.2.1 _)
  refine ⟨hompsr_eq.2.trans (homp_eq.trans hgomp_eq), homp_eq.trans hgomp_eq,
    hbsr_eq.trans hgomp_eq, hgomp_eq, hbsr_res, fun hd ↦ ?_⟩
  rw [ompSrResidual_eq_sub_toEuclideanLin]
  have hest : ompSrEstimate literalAlgCeDict
      (ompSrAtomSeq literalAlgCeDict literalAlgCeObs₁ hd) literalAlgCeObs₁ 2 =
      literalAlgCeSignal₁ := by
    have hrun := hompsr_eq.2.trans (homp_eq.trans hgomp_eq)
    rw [ompSrRun_def, dite_eq_left hd] at hrun
    exact hrun
  rw [hest, ← literalAlgCeObs₁_def, sub_self]

/-! ### Section 3: Literal `alg:omp-sr` (`z_0 = 1`) Analysis and Counterexamples -/

private lemma literalAlgCe_inner_y₁ (j : Fin 4) :
    ⟪literalAlgCeDict.colEuclidean j, literalAlgCeObs₁⟫_ℝ =
      (![10, 1, 120 / 37, 0] : Fin 4 → ℝ) j := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply, literalAlgCeObs₁_apply]
  fin_cases j <;> norm_num [literalAlgCeDict]

private lemma literalAlgCe_inner_allOnes_col (j : Fin 4) :
    ⟪allOnesVec 4, literalAlgCeDict.colEuclidean j⟫_ℝ =
      (![48 / 25, 14 / 25, 576 / 925, 0] : Fin 4 → ℝ) j := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, allOnesVec_apply, Matrix.colEuclidean_apply]
  fin_cases j <;> norm_num [literalAlgCeDict]

/-- At step $t = 0$ on $\boldsymbol{y}_1 = \Phi \boldsymbol{x}_1$, atom $0$ is the unique greedy
maximizer of $|\langle \boldsymbol{\varphi}_j, \boldsymbol{y}_1 \rangle|$. -/
theorem literalAlgCe_ompSr_step0_unique_choice :
    (∀ i : Fin 4, IsOmpGreedyChoice literalAlgCeDict ∅ literalAlgCeObs₁ i ↔ i = 0) ∧
      (∀ h : (∅ : Finset (Fin 4)).card < 4,
        chooseOmpAtom literalAlgCeDict ∅ literalAlgCeObs₁ h = 0) := by
  have hstrict : ∀ i ∈ (Finset.univ \ (∅ : Finset (Fin 4))), i ≠ 0 →
      |⟪literalAlgCeDict.colEuclidean i, literalAlgCeObs₁⟫_ℝ| <
        |⟪literalAlgCeDict.colEuclidean 0, literalAlgCeObs₁⟫_ℝ| := by
    intro i _ hne
    rw [literalAlgCe_inner_y₁, literalAlgCe_inner_y₁]
    fin_cases i
    · exact absurd rfl hne
    · norm_num
    · norm_num
    · norm_num
  refine ⟨fun i ↦ ⟨fun hi ↦ ?_, ?_⟩, fun h ↦ chooseOmpAtom_eq_of_unique (by decide) hstrict h⟩
  · rw [isOmpGreedyChoice_iff] at hi
    by_contra hne
    exact absurd (hi.2 0 (by decide)) (not_le_of_gt (hstrict i hi.1 hne))
  · rintro rfl
    rw [isOmpGreedyChoice_iff]
    refine ⟨by decide, fun k hk ↦ ?_⟩
    by_cases h0 : k = 0
    · subst h0; exact le_rfl
    · exact (hstrict k hk h0).le

/-- Explicit step-1 state of literal `alg:omp-sr` whenever $j_0 = 0$: $\boldsymbol{z}_1 =
(7 / 50, 7 / 50, -7 / 50, -7 / 50) \ne 0$, $\|\boldsymbol{z}_1\|_2^2 = 49 / 625 > 0$,
$\beta_1 = 46 / 7$, and $\boldsymbol{r}^1 = (25/14, 25/14, 25/14, 25/14)$. -/
theorem literalAlgCe_ompSr_dir_one_of_zero {j : ℕ → Fin 4} (hj0 : j 0 = 0) :
    literalOmpSrDir literalAlgCeDict j 1 =
        WithLp.toLp 2 ![7 / 50, 7 / 50, -7 / 50, -7 / 50] ∧
      literalOmpSrDir literalAlgCeDict j 1 ≠ 0 ∧
      ‖literalOmpSrDir literalAlgCeDict j 1‖ ^ 2 = 49 / 625 ∧
      0 < ‖literalOmpSrDir literalAlgCeDict j 1‖ ^ 2 ∧
      literalOmpSrBeta literalAlgCeDict j literalAlgCeObs₁ 1 = 46 / 7 ∧
      literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 1 =
        WithLp.toLp 2 ![25 / 14, 25 / 14, 25 / 14, 25 / 14] := by
  have hz1 : literalOmpSrDir literalAlgCeDict j 1 =
      WithLp.toLp 2 ![7 / 50, 7 / 50, -7 / 50, -7 / 50] := by
    rw [literalOmpSrDir_one, hj0, literalAlgCe_inner_allOnes_col 0]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, allOnesVec_apply,
      Matrix.colEuclidean_apply]
    fin_cases i <;> norm_num [literalAlgCeDict]
  have hz1_ne : literalOmpSrDir literalAlgCeDict j 1 ≠ 0 := by
    intro h0
    have hcoord := congr_fun (congr_arg WithLp.ofLp h0) 0
    rw [hz1] at hcoord; norm_num at hcoord
  have hnorm_sq : ‖literalOmpSrDir literalAlgCeDict j 1‖ ^ 2 = 49 / 625 := by
    rw [← real_inner_self_eq_norm_sq, hz1, PiLp.inner_apply, Fin.sum_univ_four]
    norm_num [RCLike.inner_apply]
  have hbeta1 : literalOmpSrBeta literalAlgCeDict j literalAlgCeObs₁ 1 = 46 / 7 := by
    rw [literalOmpSrBeta_def, real_inner_self_eq_norm_sq, hnorm_sq, hz1, PiLp.inner_apply,
      Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, literalAlgCeObs₁_apply]; norm_num
  have hres1 : literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 1 =
      WithLp.toLp 2 ![25 / 14, 25 / 14, 25 / 14, 25 / 14] := by
    rw [literalOmpSrResidual_one, hbeta1, hj0]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.colEuclidean_apply,
      literalAlgCeObs₁_apply]
    fin_cases i <;> norm_num [literalAlgCeDict]
  exact ⟨hz1, hz1_ne, hnorm_sq, by rw [hnorm_sq]; norm_num, hbeta1, hres1⟩

/-- For any sequence starting at the unique step-0 greedy atom $j_0 = 0$, literal `alg:omp-sr`
violates residual orthogonality at step $1$ ($\langle \boldsymbol{\varphi}_0, \boldsymbol{r}^1
\rangle = 24 / 7 \ne 0$), and the unique greedy choice among $\mathcal{J} \setminus \{0\}$ is
the wrong atom $2$ rather than $1$. -/
theorem literalAlgCe_ompSr_residual_not_orth_of_seq {j : ℕ → Fin 4} (hj0 : j 0 = 0) :
    ⟪literalAlgCeDict.colEuclidean 0,
        literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 1⟫_ℝ = 24 / 7 ∧
      ⟪literalAlgCeDict.colEuclidean 0,
        literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 1⟫_ℝ ≠ 0 ∧
      (∀ k : Fin 4, IsOmpGreedyChoice literalAlgCeDict {j 0}
        (literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 1) k ↔ k = 2) ∧
      (∀ h : ({j 0} : Finset (Fin 4)).card < 4, chooseOmpAtom literalAlgCeDict {j 0}
        (literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 1) h = 2) := by
  obtain ⟨_, _, _, _, _, hres1⟩ := literalAlgCe_ompSr_dir_one_of_zero hj0
  have hinner_r1 : ∀ k : Fin 4,
      ⟪literalAlgCeDict.colEuclidean k,
        literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 1⟫_ℝ =
      (![24 / 7, 1, 288 / 259, 0] : Fin 4 → ℝ) k := by
    intro k
    rw [hres1, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
    fin_cases k <;> norm_num [literalAlgCeDict]
  have hstrict : ∀ k ∈ (Finset.univ \ ({j 0} : Finset (Fin 4))), k ≠ 2 →
      |⟪literalAlgCeDict.colEuclidean k,
          literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 1⟫_ℝ| <
        |⟪literalAlgCeDict.colEuclidean 2,
          literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 1⟫_ℝ| := by
    intro k hk hne
    rw [hj0, Finset.mem_sdiff] at hk
    have hk0 : k ≠ 0 := by simpa using hk.2
    rw [hinner_r1, hinner_r1]
    fin_cases k
    · exact absurd rfl hk0
    · norm_num
    · exact absurd rfl hne
    · norm_num
  have h0 : ⟪literalAlgCeDict.colEuclidean 0,
      literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 1⟫_ℝ = 24 / 7 := by
    rw [hinner_r1]; norm_num
  refine ⟨h0, by rw [h0]; norm_num, fun k ↦ ⟨fun hk ↦ ?_, ?_⟩, fun h ↦
    chooseOmpAtom_eq_of_unique (by rw [hj0]; decide) hstrict h⟩
  · rw [isOmpGreedyChoice_iff] at hk
    by_contra hne
    exact absurd (hk.2 2 (by rw [hj0]; decide)) (not_le_of_gt (hstrict k hk.1 hne))
  · rintro rfl
    rw [isOmpGreedyChoice_iff]
    refine ⟨by rw [hj0]; decide, fun m hm ↦ ?_⟩
    by_cases hm2 : m = 2
    · subst hm2; exact le_rfl
    · exact (hstrict m hm hm2).le

/-- Along the greedy literal `alg:omp-sr` trajectory $j_0 = 0, j_1 = 2$, the selected support is
$\{0, 2\} \ne \{0, 1\}$, the coordinate at atom $1$ vanishes, `literalOmpSrEstimate` fails to
recover $\boldsymbol{x}_1$, and the step-2 residual is nonzero. -/
theorem literalAlgCe_ompSr_fails_recovery_of_seq {j : ℕ → Fin 4}
    (hj0 : j 0 = 0) (hj1 : j 1 = 2) :
    (Finset.range 2).image j = {0, 2} ∧
      (Finset.range 2).image j ≠ signalSupport literalAlgCeSignal₁ ∧
      literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 1 = 0 ∧
      literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 ≠ literalAlgCeSignal₁ ∧
      literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 2 ≠ 0 := by
  have himg : (Finset.range 2).image j = {0, 2} := by
    ext i
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨m, hm, rfl⟩
      have hm_cases : m = 0 ∨ m = 1 := by omega
      rcases hm_cases with rfl | rfl <;> [exact Or.inl hj0; exact Or.inr hj1]
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, hj0⟩
      · exact ⟨1, by decide, hj1⟩
  have hsupp_ne : (Finset.range 2).image j ≠ signalSupport literalAlgCeSignal₁ := by
    rw [himg, literalAlgCe_signal₁_props.1]; decide
  have hcoord1 : literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 1 = 0 := by
    rw [literalOmpSrEstimate_def]
    change ∑ l ∈ (Finset.Icc 1 2).filter (fun l ↦ j (l - 1) = 1),
      literalOmpSrCoeff literalAlgCeDict j literalAlgCeObs₁ 2 l = 0
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rcases Finset.mem_filter.mp hl with ⟨hl_icc, hjl⟩
    have hl12 : l = 1 ∨ l = 2 := by rw [Finset.mem_Icc] at hl_icc; omega
    rcases hl12 with rfl | rfl
    · rw [Nat.sub_self, hj0] at hjl; exact absurd hjl (by decide)
    · rw [hj1] at hjl; exact absurd hjl (by decide)
  have hest_ne : literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 ≠
      literalAlgCeSignal₁ := by
    intro heq
    have h1 := congr_fun (congr_arg WithLp.ofLp heq) 1
    change literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 1 =
      literalAlgCeSignal₁ 1 at h1
    rw [hcoord1, literalAlgCeSignal₁_apply] at h1; norm_num at h1
  have hres_ne : literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 2 ≠ 0 := by
    rw [literalOmpSrResidual_eq_sub_toEuclideanLin, literalAlgCeObs₁_def, sub_ne_zero]
    intro heq
    have hinj := literalAlgCe_coherence_lt_one.2.2.2.2.2.2.2.2.2
    have hest : literalAlgCeSignal₁ =
        literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 := by
      ext i; exact congr_fun (hinj (congr_arg WithLp.ofLp heq)) i
    exact hest_ne hest.symm
  exact ⟨himg, hsupp_ne, hcoord1, hest_ne, hres_ne⟩

private lemma literalAlgCe_ompSrDir_two_zero_of_pair {j : ℕ → Fin 4}
    (hpair : (j 0 = 0 ∧ j 1 = 1) ∨ (j 0 = 1 ∧ j 1 = 0)) :
    literalOmpSrDir literalAlgCeDict j 2 = 0 := by
  rcases hpair with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
  · have hz1 := (literalAlgCe_ompSr_dir_one_of_zero hj0).1
    have hg0 : literalOmpSrGamma literalAlgCeDict j 0 2 = 7 / 50 := by
      rw [literalOmpSrGamma_succ, literalOmpSrDir_zero, hj1, literalAlgCe_inner_allOnes_col 1,
        inner_allOnesVec_self]
      norm_num
    have hg1 : literalOmpSrGamma literalAlgCeDict j 1 2 = -24 / 7 := by
      rw [literalOmpSrGamma_succ, hz1, hj1]
      have hnum : ⟪WithLp.toLp 2 (![7 / 50, 7 / 50, -7 / 50, -7 / 50] : Fin 4 → ℝ),
          literalAlgCeDict.colEuclidean 1⟫_ℝ = -168 / 625 := by
        rw [PiLp.inner_apply, Fin.sum_univ_four]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
        norm_num [literalAlgCeDict]
      have hden : ⟪WithLp.toLp 2 (![7 / 50, 7 / 50, -7 / 50, -7 / 50] : Fin 4 → ℝ),
          WithLp.toLp 2 (![7 / 50, 7 / 50, -7 / 50, -7 / 50] : Fin 4 → ℝ)⟫_ℝ = 49 / 625 := by
        rw [PiLp.inner_apply, Fin.sum_univ_four]; norm_num [RCLike.inner_apply]
      rw [hnum, hden]; norm_num
    rw [literalOmpSrDir_succ, Finset.sum_range_succ, Finset.sum_range_one,
      literalOmpSrDir_zero, hg0, hg1, hz1, hj1]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, allOnesVec_apply,
      Matrix.colEuclidean_apply, PiLp.zero_apply]
    fin_cases i <;> norm_num [literalAlgCeDict]
  · have hz1 : literalOmpSrDir literalAlgCeDict j 1 =
        WithLp.toLp 2 (![-12 / 25, -12 / 25, 12 / 25, 12 / 25] : Fin 4 → ℝ) := by
      rw [literalOmpSrDir_one, hj0, literalAlgCe_inner_allOnes_col 1]
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, allOnesVec_apply,
        Matrix.colEuclidean_apply]
      fin_cases i <;> norm_num [literalAlgCeDict]
    have hg0 : literalOmpSrGamma literalAlgCeDict j 0 2 = 12 / 25 := by
      rw [literalOmpSrGamma_succ, literalOmpSrDir_zero, hj1, literalAlgCe_inner_allOnes_col 0,
        inner_allOnesVec_self]
      norm_num
    have hg1 : literalOmpSrGamma literalAlgCeDict j 1 2 = -7 / 24 := by
      rw [literalOmpSrGamma_succ, hz1, hj1]
      have hnum : ⟪WithLp.toLp 2 (![-12 / 25, -12 / 25, 12 / 25, 12 / 25] : Fin 4 → ℝ),
          literalAlgCeDict.colEuclidean 0⟫_ℝ = -168 / 625 := by
        rw [PiLp.inner_apply, Fin.sum_univ_four]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
        norm_num [literalAlgCeDict]
      have hden : ⟪WithLp.toLp 2 (![-12 / 25, -12 / 25, 12 / 25, 12 / 25] : Fin 4 → ℝ),
          WithLp.toLp 2 (![-12 / 25, -12 / 25, 12 / 25, 12 / 25] : Fin 4 → ℝ)⟫_ℝ = 576 / 625 := by
        rw [PiLp.inner_apply, Fin.sum_univ_four]; norm_num [RCLike.inner_apply]
      rw [hnum, hden]; norm_num
    rw [literalOmpSrDir_succ, Finset.sum_range_succ, Finset.sum_range_one,
      literalOmpSrDir_zero, hg0, hg1, hz1, hj1]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, allOnesVec_apply,
      Matrix.colEuclidean_apply, PiLp.zero_apply]
    fin_cases i <;> norm_num [literalAlgCeDict]

/-- Unconditional failure of closed-loop literal `alg:omp-sr` (`literalOmpSrRun`): for **every**
atom sequence `j : ℕ → Fin 4`, `literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 ≠
literalAlgCeSignal₁` (if `{j 0, j 1} ≠ {0, 1}` a support coordinate vanishes; if `{j 0, j 1} =
{0, 1}` then $\boldsymbol{z}_2 = 0$ collapses the second coefficient to $0$). On the closed-loop
trajectory `literalOmpSrAtomSeq`, it selects $j_0 = 0$, $j_1 = 2$ ($\{0, 2\} \ne \{0, 1\}$), so
`literalOmpSrRun literalAlgCeDict 2 literalAlgCeObs₁ ≠ literalAlgCeSignal₁` with nonzero
step-2 residual. -/
theorem literalAlgCe_ompSrRun_ne_signal :
    (∀ j : ℕ → Fin 4,
      literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 ≠ literalAlgCeSignal₁ ∧
        literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 2 ≠ 0) ∧
      (∀ hd : 0 < 4,
        literalOmpSrAtomSeq literalAlgCeDict literalAlgCeObs₁ hd 0 = 0 ∧
          literalOmpSrAtomSeq literalAlgCeDict literalAlgCeObs₁ hd 1 = 2 ∧
          (Finset.range 2).image (literalOmpSrAtomSeq literalAlgCeDict literalAlgCeObs₁ hd) =
            {0, 2} ∧
          literalOmpSrResidual literalAlgCeDict
            (literalOmpSrAtomSeq literalAlgCeDict literalAlgCeObs₁ hd) literalAlgCeObs₁ 2 ≠ 0) ∧
      literalOmpSrRun literalAlgCeDict 2 literalAlgCeObs₁ ≠ literalAlgCeSignal₁ := by
  have hest_ne : ∀ j : ℕ → Fin 4,
      literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 ≠ literalAlgCeSignal₁ := by
    intro j heq
    have est_zero : ∀ i : Fin 4, j 0 ≠ i → j 1 ≠ i →
        literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 i = 0 := by
      intro i h0 h1
      rw [literalOmpSrEstimate_def]
      change ∑ l ∈ (Finset.Icc 1 2).filter (fun l ↦ j (l - 1) = i),
        literalOmpSrCoeff literalAlgCeDict j literalAlgCeObs₁ 2 l = 0
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rcases Finset.mem_filter.mp hl with ⟨hl_icc, hjl⟩
      have hl12 : l = 1 ∨ l = 2 := by rw [Finset.mem_Icc] at hl_icc; omega
      rcases hl12 with rfl | rfl <;> exact absurd hjl (by simpa using ‹_›)
    by_cases h0_in : j 0 = 0 ∨ j 1 = 0
    · by_cases h1_in : j 0 = 1 ∨ j 1 = 1
      · have hpair : (j 0 = 0 ∧ j 1 = 1) ∨ (j 0 = 1 ∧ j 1 = 0) := by
          rcases h0_in with h0 | h0 <;> rcases h1_in with h1 | h1
          · exact absurd (h0.symm.trans h1) (by decide)
          · exact Or.inl ⟨h0, h1⟩
          · exact Or.inr ⟨h1, h0⟩
          · exact absurd (h0.symm.trans h1) (by decide)
        have hc2 : literalOmpSrCoeff literalAlgCeDict j literalAlgCeObs₁ 2 2 = 0 := by
          rw [literalOmpSrCoeff_of_mem literalAlgCeDict j literalAlgCeObs₁ (by decide) le_rfl]
          have hemp : Finset.Icc (2 + 1) 2 = ∅ := by decide
          rw [hemp, Finset.sum_empty, sub_zero, literalOmpSrBeta_def,
            literalAlgCe_ompSrDir_two_zero_of_pair hpair, inner_zero_left, zero_div]
        rcases hpair with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
        · have hfilt : (Finset.Icc 1 2).filter (fun l ↦ j (l - 1) = 1) = {2} := by
            ext l; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
            refine ⟨fun ⟨⟨hl1, hl2⟩, hjl⟩ ↦ ?_, ?_⟩
            · have hl12 : l = 1 ∨ l = 2 := by omega
              rcases hl12 with rfl | rfl
              · rw [Nat.sub_self, hj0] at hjl; exact absurd hjl (by decide)
              · rfl
            · rintro rfl; exact ⟨⟨by decide, le_rfl⟩, hj1⟩
          have h1 := congr_fun (congr_arg WithLp.ofLp heq) 1
          change literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 1 =
            literalAlgCeSignal₁ 1 at h1
          rw [literalOmpSrEstimate_def] at h1
          change ∑ l ∈ (Finset.Icc 1 2).filter (fun l ↦ j (l - 1) = 1),
            literalOmpSrCoeff literalAlgCeDict j literalAlgCeObs₁ 2 l =
            literalAlgCeSignal₁ 1 at h1
          rw [hfilt, Finset.sum_singleton, hc2, literalAlgCeSignal₁_apply] at h1; norm_num at h1
        · have hfilt : (Finset.Icc 1 2).filter (fun l ↦ j (l - 1) = 0) = {2} := by
            ext l; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
            refine ⟨fun ⟨⟨hl1, hl2⟩, hjl⟩ ↦ ?_, ?_⟩
            · have hl12 : l = 1 ∨ l = 2 := by omega
              rcases hl12 with rfl | rfl
              · rw [Nat.sub_self, hj0] at hjl; exact absurd hjl (by decide)
              · rfl
            · rintro rfl; exact ⟨⟨by decide, le_rfl⟩, hj1⟩
          have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
          change literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 0 =
            literalAlgCeSignal₁ 0 at h0
          rw [literalOmpSrEstimate_def] at h0
          change ∑ l ∈ (Finset.Icc 1 2).filter (fun l ↦ j (l - 1) = 0),
            literalOmpSrCoeff literalAlgCeDict j literalAlgCeObs₁ 2 l =
            literalAlgCeSignal₁ 0 at h0
          rw [hfilt, Finset.sum_singleton, hc2, literalAlgCeSignal₁_apply] at h0; norm_num at h0
      · push Not at h1_in
        have h1 := congr_fun (congr_arg WithLp.ofLp heq) 1
        change literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 1 =
          literalAlgCeSignal₁ 1 at h1
        rw [est_zero 1 h1_in.1 h1_in.2, literalAlgCeSignal₁_apply] at h1; norm_num at h1
    · push Not at h0_in
      have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
      change literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 0 =
        literalAlgCeSignal₁ 0 at h0
      rw [est_zero 0 h0_in.1 h0_in.2, literalAlgCeSignal₁_apply] at h0; norm_num at h0
  have hres_ne : ∀ j : ℕ → Fin 4,
      literalOmpSrResidual literalAlgCeDict j literalAlgCeObs₁ 2 ≠ 0 := by
    intro j hr0
    rw [literalOmpSrResidual_eq_sub_toEuclideanLin, literalAlgCeObs₁_def, sub_eq_zero] at hr0
    have hinj := literalAlgCe_coherence_lt_one.2.2.2.2.2.2.2.2.2
    have heq : literalAlgCeSignal₁ =
        literalOmpSrEstimate literalAlgCeDict j literalAlgCeObs₁ 2 := by
      ext i; exact congr_fun (hinj (congr_arg WithLp.ofLp hr0)) i
    exact hest_ne j heq.symm
  have hrun_ne : literalOmpSrRun literalAlgCeDict 2 literalAlgCeObs₁ ≠ literalAlgCeSignal₁ := by
    rw [literalOmpSrRun_def, dite_eq_left (by decide : 0 < 4)]; exact hest_ne _
  refine ⟨fun j ↦ ⟨hest_ne j, hres_ne j⟩, fun hd ↦ ?_, hrun_ne⟩
  let seq := literalOmpSrAtomSeq literalAlgCeDict literalAlgCeObs₁ hd
  have hj0 : seq 0 = 0 := by
    change literalOmpSrAtomSeq literalAlgCeDict literalAlgCeObs₁ hd 0 = 0
    rw [literalOmpSrAtomSeq_eq]
    have himg0 : (Finset.range 0).image seq = ∅ := by simp
    have hres0 :
        literalOmpSrResidual literalAlgCeDict seq literalAlgCeObs₁ 0 = literalAlgCeObs₁ := by
      rw [literalOmpSrResidual_def, Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0)]
      simp
    dsimp only
    rw [dite_eq_left (by rw [himg0]; decide)]
    exact chooseOmpAtom_eq_of_unique (by rw [himg0]; decide) (fun i hi hne ↦ by
      rw [himg0] at hi
      rw [hres0, literalAlgCe_inner_y₁, literalAlgCe_inner_y₁]
      fin_cases i <;> first | exact absurd rfl hne | norm_num) _
  have hj1 : seq 1 = 2 := by
    change literalOmpSrAtomSeq literalAlgCeDict literalAlgCeObs₁ hd 1 = 2
    rw [literalOmpSrAtomSeq_eq]
    have himg1 : (Finset.range 1).image seq = {0} := by
      rw [Finset.range_one, Finset.image_singleton, hj0]
    dsimp only
    rw [dite_eq_left (by rw [himg1]; decide)]
    exact chooseOmpAtom_eq_of_unique (by rw [himg1]; decide) (fun k hk hne ↦ by
      rw [himg1, Finset.mem_sdiff] at hk
      have hk0 : k ≠ 0 := by simpa using hk.2
      have hres1 := (literalAlgCe_ompSr_dir_one_of_zero hj0).2.2.2.2.2
      have hinner : ∀ m : Fin 4,
          ⟪literalAlgCeDict.colEuclidean m,
            literalOmpSrResidual literalAlgCeDict seq literalAlgCeObs₁ 1⟫_ℝ =
          (![24 / 7, 1, 288 / 259, 0] : Fin 4 → ℝ) m := fun m ↦ by
        rw [hres1, PiLp.inner_apply, Fin.sum_univ_four]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
        fin_cases m <;> norm_num [literalAlgCeDict]
      rw [hinner, hinner]
      fin_cases k
      · exact absurd rfl hk0
      · norm_num
      · exact absurd rfl hne
      · norm_num) _
  exact ⟨hj0, hj1, (literalAlgCe_ompSr_fails_recovery_of_seq hj0 hj1).1, hres_ne _⟩

/-! ### Section 4: Closed-Loop Literal `alg:bsr` Counterexample at `c = 1` -/

private lemma literalAlgCe_pinv_interceptProj_zero {S : Finset (Fin 4)} (hS : S = {0}) :
    (literalBsrInterceptProj literalAlgCeDict S).pinv =
      Matrix.of fun _ i ↦
        (25 / 7 : ℝ) * (![1 / 2, 1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) i := by
  let u : Fin 4 → ℝ := ![1 / 2, 1 / 2, -1 / 2, -1 / 2]
  let w : S → ℝ := fun _ ↦ 7 / 25
  have hM : literalBsrInterceptProj literalAlgCeDict S = Matrix.of fun i j ↦ u i * w j := by
    ext i ⟨j, hj⟩
    have hj0 : j = 0 := by rw [hS] at hj; exact Finset.mem_singleton.mp hj
    subst hj0
    rw [literalBsrInterceptProj_apply, literalAlgCe_inner_allOnes_col 0]
    fin_cases i <;> simp only [Matrix.of_apply, u, w] <;> norm_num [literalAlgCeDict]
  have hu : ∑ i : Fin 4, u i * u i = 1 := by rw [Fin.sum_univ_four]; norm_num [u]
  have huniq : (Finset.univ : Finset S) = {⟨0, hS ▸ Finset.mem_singleton_self 0⟩} := by
    ext ⟨x, hx⟩
    rw [Finset.mem_singleton, Subtype.mk.injEq]
    have hx' : x ∈ ({0} : Finset (Fin 4)) := hS ▸ hx
    simpa using hx'
  have hnw : (49 / 625 : ℝ) = ∑ j : S, w j * w j := by
    rw [huniq, Finset.sum_singleton]; norm_num [w]
  rw [hM, pinv_outerProduct u w hu hnw (by norm_num)]
  ext j i
  simp only [Matrix.of_apply, w]
  fin_cases i <;> norm_num [u]

/-- Closed-loop block sequence of literal `alg:bsr` (`literalBsrBlocksWithTol`) at $c = 1, \delta
= 0$ on `literalAlgCeDict` and $\boldsymbol{y}_1$: it selects $\{0\}$ at $t = 0$ and $\{2\}$ at
$t = 1$, producing support $\{0, 2\} \ne \{0, 1\}$. -/
theorem literalAlgCe_bsr_c1_blocks :
    literalBsrBlocksWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ 0 = {0} ∧
      literalBsrBlocksWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ 1 = {2} ∧
      (Finset.range 2).biUnion (literalBsrBlocksWithTol literalAlgCeDict 1 0 literalAlgCeObs₁) =
        {0, 2} ∧
      (Finset.range 2).biUnion (literalBsrBlocksWithTol literalAlgCeDict 1 0 literalAlgCeObs₁) ≠
        signalSupport literalAlgCeSignal₁ := by
  let b := literalBsrBlocksWithTol literalAlgCeDict 1 0 literalAlgCeObs₁
  have hy1_pos : ¬ ‖literalAlgCeObs₁‖ ≤ 0 := by
    rw [norm_le_zero_iff]
    intro h0
    have h := congr_fun (congr_arg WithLp.ofLp h0) 0
    change literalAlgCeObs₁ 0 = 0 at h
    rw [literalAlgCeObs₁_apply] at h; norm_num at h
  have hb0 : b 0 = {0} := by
    change literalBsrBlocksWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ 0 = {0}
    rw [literalBsrBlocksWithTol_eq]
    simp only [Finset.range_zero, Finset.biUnion_empty, literalBsrResidual_zero, hy1_pos,
      ↓reduceIte, Finset.card_empty, zero_add]
    rw [dite_eq_left (by decide : 1 ≤ 4), chooseBsrBlock_one_eq_singleton,
      literalAlgCe_ompSr_step0_unique_choice.2]
  have hres1 : literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1 =
      WithLp.toLp 2 ![25 / 14, 25 / 14, 25 / 14, 25 / 14] := by
    rw [literalBsrResidual_one]
    have huniq : (Finset.univ : Finset (b 0)) =
        {⟨0, hb0 ▸ Finset.mem_singleton_self 0⟩} := by
      ext ⟨x, hx⟩
      rw [Finset.mem_singleton, Subtype.mk.injEq]
      have hx' : x ∈ ({0} : Finset (Fin 4)) := hb0 ▸ hx
      simpa using hx'
    have hpinv : ∑ x : Fin 4,
        (literalBsrInterceptProj literalAlgCeDict (b 0)).pinv
          ⟨0, hb0 ▸ Finset.mem_singleton_self 0⟩ x *
          (![293 / 50, 293 / 50, 201 / 50, 201 / 50] : Fin 4 → ℝ) x = 46 / 7 := by
      simp only [Fin.sum_univ_four, literalAlgCe_pinv_interceptProj_zero hb0, Matrix.of_apply]
      norm_num
    ext i
    simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, huniq, Finset.sum_singleton, submatrixCols_apply, literalAlgCeObs₁_apply]
    change (![293 / 50, 293 / 50, 201 / 50, 201 / 50] : Fin 4 → ℝ) i -
      literalAlgCeDict i 0 * (∑ x : Fin 4,
        (literalBsrInterceptProj literalAlgCeDict (b 0)).pinv
          ⟨0, hb0 ▸ Finset.mem_singleton_self 0⟩ x *
          (![293 / 50, 293 / 50, 201 / 50, 201 / 50] : Fin 4 → ℝ) x) = _
    rw [hpinv]
    fin_cases i <;> norm_num [literalAlgCeDict]
  have hr1_pos : ¬ ‖literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1‖ ≤ 0 := by
    rw [norm_le_zero_iff, hres1]
    intro h0; have h := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num at h
  have hbi1 : (Finset.range 1).biUnion b = {0} := by
    rw [Finset.range_one, Finset.singleton_biUnion, hb0]
  have hb1 : b 1 = {2} := by
    change literalBsrBlocksWithTol literalAlgCeDict 1 0 literalAlgCeObs₁ 1 = {2}
    rw [literalBsrBlocksWithTol_eq]
    change (let Γ := (Finset.range 1).biUnion b
      let r := literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1
      if ‖r‖ ≤ 0 then ∅
      else if h : Γ.card + 1 ≤ 4 then chooseBsrBlock literalAlgCeDict 1 Γ r h else ∅) = {2}
    simp only [hbi1, hr1_pos, ↓reduceIte]
    rw [dite_eq_left (by decide : ({0} : Finset (Fin 4)).card + 1 ≤ 4),
      chooseBsrBlock_one_eq_singleton]
    have hinner_r1 : ∀ k : Fin 4,
        ⟪literalAlgCeDict.colEuclidean k,
          literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1⟫_ℝ =
        (![24 / 7, 1, 288 / 259, 0] : Fin 4 → ℝ) k := by
      intro k
      rw [hres1, PiLp.inner_apply, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
      fin_cases k <;> norm_num [literalAlgCeDict]
    have hstrict : ∀ k ∈ (Finset.univ \ ({0} : Finset (Fin 4))), k ≠ 2 →
        |⟪literalAlgCeDict.colEuclidean k,
            literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1⟫_ℝ| <
          |⟪literalAlgCeDict.colEuclidean 2,
            literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1⟫_ℝ| := by
      intro k hk hne
      rw [Finset.mem_sdiff] at hk
      have hk0 : k ≠ 0 := by simpa using hk.2
      rw [hinner_r1, hinner_r1]
      fin_cases k
      · exact absurd rfl hk0
      · norm_num
      · exact absurd rfl hne
      · norm_num
    rw [chooseOmpAtom_eq_of_unique (by decide) hstrict]
  have hbi2 : (Finset.range 2).biUnion b = {0, 2} := by
    have hr2 : Finset.range 2 = insert 1 (Finset.range 1) := by decide
    rw [hr2, Finset.biUnion_insert, Finset.range_one, Finset.singleton_biUnion, hb0, hb1]
    decide
  have hsupp_ne : (Finset.range 2).biUnion b ≠ signalSupport literalAlgCeSignal₁ := by
    rw [hbi2, literalAlgCe_signal₁_props.1]; decide
  exact ⟨hb0, hb1, hbi2, hsupp_ne⟩

/-- Closed-loop literal `alg:bsr` failure at $c = 1, \delta = 0$: the first direction matrix
$Z_{\Gamma_0}$ is nonzero and full column rank, yet the step-1 residual equals
$(25/14, 25/14, 25/14, 25/14)$ with $\langle \boldsymbol{\varphi}_0, \boldsymbol{r}^1 \rangle
= 24 / 7 \ne 0$, and after $2$ steps `literalBsrRun` fails to recover $\boldsymbol{x}_1$
(coordinate $1$ is $0$) and leaves a nonzero residual. -/
theorem literalAlgCe_bsr_c1_fails_recovery :
    let b := literalBsrBlocksWithTol literalAlgCeDict 1 0 literalAlgCeObs₁
    literalBsrBlockDir literalAlgCeDict b 0 ≠ 0 ∧
      Function.Injective (literalBsrBlockDir literalAlgCeDict b 0).mulVec ∧
      literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1 =
        WithLp.toLp 2 ![25 / 14, 25 / 14, 25 / 14, 25 / 14] ∧
      ⟪literalAlgCeDict.colEuclidean 0,
        literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1⟫_ℝ = 24 / 7 ∧
      ⟪literalAlgCeDict.colEuclidean 0,
        literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1⟫_ℝ ≠ 0 ∧
      literalBsrRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ 1 = 0 ∧
      literalBsrRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ ≠ literalAlgCeSignal₁ ∧
      literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 2 ≠ 0 := by
  intro b
  obtain ⟨hb0, _, hbi2, _⟩ := literalAlgCe_bsr_c1_blocks
  change b 0 = {0} at hb0
  change (Finset.range 2).biUnion b = {0, 2} at hbi2
  have huniq : (Finset.univ : Finset (b 0)) =
      {⟨0, hb0 ▸ Finset.mem_singleton_self 0⟩} := by
    ext ⟨x, hx⟩
    rw [Finset.mem_singleton, Subtype.mk.injEq]
    have hx' : x ∈ ({0} : Finset (Fin 4)) := hb0 ▸ hx
    simpa using hx'
  have hz0_ne : literalBsrBlockDir literalAlgCeDict b 0 ≠ 0 := by
    intro h0
    have hval := congr_fun (congr_fun h0 0) ⟨0, hb0 ▸ Finset.mem_singleton_self 0⟩
    rw [literalBsrBlockDir_zero, literalBsrInterceptProj_apply, literalAlgCe_inner_allOnes_col 0]
      at hval
    norm_num [literalAlgCeDict] at hval
  have hz0_inj : Function.Injective (literalBsrBlockDir literalAlgCeDict b 0).mulVec := by
    intro u₁ u₂ hu
    ext ⟨j, hj⟩
    have hj0 : j = 0 := by rw [hb0] at hj; exact Finset.mem_singleton.mp hj
    subst hj0
    have hrow := congr_fun hu 0
    simp only [Matrix.mulVec, dotProduct, huniq, Finset.sum_singleton, literalBsrBlockDir_zero,
      literalBsrInterceptProj_apply, literalAlgCe_inner_allOnes_col 0] at hrow
    have hrow' : ((31 / 50 : ℝ) - (48 / 25) / 4) * u₁ ⟨0, hj⟩ =
        ((31 / 50 : ℝ) - (48 / 25) / 4) * u₂ ⟨0, hj⟩ := by
      simpa [literalAlgCeDict] using hrow
    exact mul_left_cancel₀ (by norm_num) hrow'
  have hres1 : literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1 =
      WithLp.toLp 2 ![25 / 14, 25 / 14, 25 / 14, 25 / 14] := by
    have hcoeff1 : (literalBsrBlockCoeff literalAlgCeDict b literalAlgCeObs₁ 1 0)
        ⟨0, hb0 ▸ Finset.mem_singleton_self 0⟩ = 46 / 7 := by
      rw [literalBsrBlockCoeff_last, literalBsrBlockBeta_def, literalBsrBlockDir_zero]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, literalAlgCe_pinv_interceptProj_zero hb0, Matrix.of_apply,
        literalAlgCeObs₁_apply]
      norm_num
    rw [literalBsrResidual_def, Finset.range_one, Finset.sum_singleton]
    ext i
    simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, huniq, Finset.sum_singleton, submatrixCols_apply, hcoeff1,
      literalAlgCeObs₁_apply]
    fin_cases i <;> norm_num [literalAlgCeDict]
  have hinner0 : ⟪literalAlgCeDict.colEuclidean 0,
      literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 1⟫_ℝ = 24 / 7 := by
    rw [hres1, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
    norm_num [literalAlgCeDict]
  have hcoord1 : literalBsrRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ 1 = 0 := by
    rw [literalBsrRun_def]
    exact literalBsrEstimate_apply_of_notMem literalAlgCeDict b literalAlgCeObs₁ 2
      (by rw [hbi2]; decide)
  have hrun_ne : literalBsrRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ ≠ literalAlgCeSignal₁ := by
    intro heq
    have h1 := congr_fun (congr_arg WithLp.ofLp heq) 1
    change literalBsrRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ 1 = literalAlgCeSignal₁ 1 at h1
    rw [hcoord1, literalAlgCeSignal₁_apply] at h1; norm_num at h1
  have hres2_ne : literalBsrResidual literalAlgCeDict b literalAlgCeObs₁ 2 ≠ 0 := by
    rw [literalBsrResidual_eq_sub_toEuclideanLin, ← literalBsrRun_def, literalAlgCeObs₁_def,
      sub_ne_zero]
    intro heq
    have hinj := literalAlgCe_coherence_lt_one.2.2.2.2.2.2.2.2.2
    have hrun_eq : literalAlgCeSignal₁ = literalBsrRun literalAlgCeDict 1 0 2 literalAlgCeObs₁ := by
      ext i; exact congr_fun (hinj (congr_arg WithLp.ofLp heq)) i
    exact hrun_ne hrun_eq.symm
  exact ⟨hz0_ne, hz0_inj, hres1, hinner0, by rw [hinner0]; norm_num, hcoord1, hrun_ne, hres2_ne⟩

/-! ### Section 5: Repaired vs Literal `alg:bsr` for `c = 2` on Signal 2 (`rank collapse`) -/

private lemma literalAlgCe_inner_y₂ (j : Fin 4) :
    ⟪literalAlgCeDict.colEuclidean j, literalAlgCeObs₂⟫_ℝ =
      (![17 / 25, 31 / 25, 204 / 925, 0] : Fin 4 → ℝ) j := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply, literalAlgCeObs₂_apply]
  fin_cases j <;> norm_num [literalAlgCeDict]

private lemma literalAlgCe_corr_01_y₂ :
    blockCorrNorm literalAlgCeDict {0, 1} literalAlgCeObs₂ = Real.sqrt 2 := by
  rw [blockCorrNorm_def, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
  simp only [literalAlgCe_inner_y₂]; norm_num

/-- At step $t = 0$ on $\boldsymbol{y}_2 = \Phi \boldsymbol{x}_2$, $\{0, 1\}$ is the unique
$2$-block maximizing `blockCorrNorm` on `literalAlgCeDict`. -/
theorem literalAlgCe_c2_unique_max_block :
    (∀ Ω : Finset (Fin 4), Ω.card = 2 → Ω ≠ ({0, 1} : Finset (Fin 4)) →
      blockCorrNorm literalAlgCeDict Ω literalAlgCeObs₂ <
        blockCorrNorm literalAlgCeDict {0, 1} literalAlgCeObs₂) ∧
      ∀ h : (∅ : Finset (Fin 4)).card + 2 ≤ 4,
        chooseBsrBlock literalAlgCeDict 2 ∅ literalAlgCeObs₂ h = {0, 1} := by
  have hstrict : ∀ Ω ⊆ Finset.univ \ (∅ : Finset (Fin 4)), Ω.card = 2 →
      Ω ≠ ({0, 1} : Finset (Fin 4)) →
      blockCorrNorm literalAlgCeDict Ω literalAlgCeObs₂ <
        blockCorrNorm literalAlgCeDict {0, 1} literalAlgCeObs₂ := by
    intro Ω _ hΩ hne
    rw [literalAlgCe_corr_01_y₂, blockCorrNorm_def]
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hΩ
    rw [Finset.sum_pair hab]
    fin_cases a <;> fin_cases b
    all_goals
      first
      | exact absurd rfl hab
      | exact absurd rfl hne
      | exact absurd (Finset.pair_comm 1 0) hne
      | (simp only [literalAlgCe_inner_y₂]; norm_num)
  refine ⟨fun Ω hΩ hne ↦ hstrict Ω (Finset.subset_univ _) hΩ hne, fun h ↦
    chooseBsrBlock_eq_of_unique (by decide) (by decide) hstrict h⟩

/-- Repaired `BSR` and `gOMP` (`c = 2, δ = 0, κ = 1`) uniquely select $\{0, 1\}$ and recover
$\boldsymbol{x}_2 = (17/25, 31/25, 0, 0)$ in $\lceil 2 / 2 \rceil = 1$ step with zero residual. -/
theorem literalAlgCe_c2_repaired_recovers :
    bsrBlocksWithTol literalAlgCeDict 2 0 literalAlgCeObs₂ 0 = {0, 1} ∧
      bsrRun literalAlgCeDict 2 0 1 literalAlgCeObs₂ = literalAlgCeSignal₂ ∧
      gompRun literalAlgCeDict 2 0 1 literalAlgCeObs₂ = literalAlgCeSignal₂ ∧
      bsrAlgResidual literalAlgCeDict
        (bsrBlocksWithTol literalAlgCeDict 2 0 literalAlgCeObs₂) literalAlgCeObs₂ 1 = 0 := by
  have hy2_pos : ¬ ‖literalAlgCeObs₂‖ ≤ 0 := by
    rw [norm_le_zero_iff]
    intro h0; have h := congr_fun (congr_arg WithLp.ofLp h0) 2
    change literalAlgCeObs₂ 2 = 0 at h
    rw [literalAlgCeObs₂_apply] at h; norm_num at h
  have hgomp_supp : gompSupportWithTol literalAlgCeDict 2 0 literalAlgCeObs₂ 1 = {0, 1} := by
    rw [gompSupportWithTol_succ, gompSupportWithTol_zero]
    dsimp only
    rw [bsrResidual_empty]
    simp only [hy2_pos, ↓reduceIte, Finset.card_empty, zero_add]
    rw [dite_eq_left (by decide : 2 ≤ 4), Finset.empty_union,
      literalAlgCe_c2_unique_max_block.2]
  have hbsr_b0 : bsrBlocksWithTol literalAlgCeDict 2 0 literalAlgCeObs₂ 0 = {0, 1} := by
    rw [bsrBlocksWithTol_eq]
    simp only [Finset.range_zero, Finset.biUnion_empty, bsrAlgResidual_zero, hy2_pos, ↓reduceIte,
      Finset.card_empty, zero_add]
    rw [dite_eq_left (by decide : 2 ≤ 4), literalAlgCe_c2_unique_max_block.2]
  have hres_zero : bsrResidual literalAlgCeDict {0, 1} literalAlgCeObs₂ = 0 := by
    rw [bsrResidual_def]
    exact sub_pinvLeastSquares_eq_zero_of_signalSupport_subset literalAlgCeObs₂_def
      (literalAlgCe_signal₂_props.1 ▸ Finset.Subset.rfl)
  have hgomp_eq : gompRun literalAlgCeDict 2 0 1 literalAlgCeObs₂ = literalAlgCeSignal₂ := by
    rw [gompRun_def, hgomp_supp, bsrEstimate_def]
    exact (piLpExtendByZero_pinvLeastSquares_eq_of_residual_eq_zero literalAlgCeObs₂_def
      (by simpa [bsrResidual_def] using hres_zero)
      (literalAlgCe_coherence_lt_one.2.2.2.2.2.2.2.2.1 _)).1
  have hbsr_eq : bsrRun literalAlgCeDict 2 0 1 literalAlgCeObs₂ = literalAlgCeSignal₂ := by
    rw [bsrRun_eq_gompRun literalAlgCeDict 2 0 1 literalAlgCeObs₂
      (literalAlgCe_coherence_lt_one.2.2.2.2.2.2.2.2.1 _), hgomp_eq]
  have hbsr_res : bsrAlgResidual literalAlgCeDict
      (bsrBlocksWithTol literalAlgCeDict 2 0 literalAlgCeObs₂) literalAlgCeObs₂ 1 = 0 := by
    rw [(bsrBlocksWithTol_support_and_residual_eq literalAlgCeDict 2 0 literalAlgCeObs₂ 1).2,
      hgomp_supp, hres_zero]
  exact ⟨hbsr_b0, hbsr_eq, hgomp_eq, hbsr_res⟩

/-- Closed-loop literal `alg:bsr` failure at $c = 2, \delta = 0, \kappa = 1$: although it selects
the exact optimal block `{0, 1}` at step $0$, `literalBsrBlockDir` (`literalBsrInterceptProj`)
collapses from rank $2$ to rank $1$, yielding $\boldsymbol{r}^1 = (1/2, 1/2, 1/2, 1/2) \ne 0$,
violating orthogonality against both $\boldsymbol{\varphi}_0$ ($24 / 25 \ne 0$) and
$\boldsymbol{\varphi}_1$ ($7 / 25 \ne 0$), and failing 1-step recovery (`literalBsrRun ≠ x₂`). -/
theorem literalAlgCe_bsr_c2_fails_recovery :
    let b := literalBsrBlocksWithTol literalAlgCeDict 2 0 literalAlgCeObs₂
    b 0 = {0, 1} ∧
      ¬ Function.Injective (literalBsrBlockDir literalAlgCeDict b 0).mulVec ∧
      literalBsrResidual literalAlgCeDict b literalAlgCeObs₂ 1 =
        WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2] ∧
      ⟪literalAlgCeDict.colEuclidean 0,
        literalBsrResidual literalAlgCeDict b literalAlgCeObs₂ 1⟫_ℝ = 24 / 25 ∧
      ⟪literalAlgCeDict.colEuclidean 1,
        literalBsrResidual literalAlgCeDict b literalAlgCeObs₂ 1⟫_ℝ = 7 / 25 ∧
      literalBsrResidual literalAlgCeDict b literalAlgCeObs₂ 1 ≠ 0 ∧
      literalBsrRun literalAlgCeDict 2 0 1 literalAlgCeObs₂ ≠ literalAlgCeSignal₂ := by
  intro b
  have hy2_pos : ¬ ‖literalAlgCeObs₂‖ ≤ 0 := by
    rw [norm_le_zero_iff]
    intro h0; have h := congr_fun (congr_arg WithLp.ofLp h0) 2
    change literalAlgCeObs₂ 2 = 0 at h
    rw [literalAlgCeObs₂_apply] at h; norm_num at h
  have hb0 : b 0 = {0, 1} := by
    change literalBsrBlocksWithTol literalAlgCeDict 2 0 literalAlgCeObs₂ 0 = {0, 1}
    rw [literalBsrBlocksWithTol_eq]
    simp only [Finset.range_zero, Finset.biUnion_empty, literalBsrResidual_zero, hy2_pos,
      ↓reduceIte, Finset.card_empty, zero_add]
    rw [dite_eq_left (by decide : 2 ≤ 4), literalAlgCe_c2_unique_max_block.2]
  have hmem0 : (0 : Fin 4) ∈ b 0 := hb0 ▸ Finset.mem_insert_self 0 {1}
  have hmem1 : (1 : Fin 4) ∈ b 0 := hb0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
  have huniv : (Finset.univ : Finset (b 0)) = {⟨0, hmem0⟩, ⟨1, hmem1⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    have hx' : x ∈ ({0, 1} : Finset (Fin 4)) := hb0 ▸ hx
    simpa using hx'
  have hnot_inj : ¬ Function.Injective (literalBsrBlockDir literalAlgCeDict b 0).mulVec := by
    intro hinj
    let v : b 0 → ℝ := fun j ↦ if j.1 = 0 then 24 / 25 else 7 / 25
    have hmul0 : (literalBsrBlockDir literalAlgCeDict b 0) *ᵥ v = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, huniv,
        Finset.sum_pair (by simp : (⟨0, hmem0⟩ : b 0) ≠ ⟨1, hmem1⟩), literalBsrBlockDir_zero,
        literalBsrInterceptProj_apply, literalBsrInterceptProj_apply,
        literalAlgCe_inner_allOnes_col 0, literalAlgCe_inner_allOnes_col 1]
      fin_cases i <;> simp only [v, Pi.zero_apply] <;> norm_num [literalAlgCeDict]
    have hv_at0 := congr_fun (hinj (hmul0.trans (Matrix.mulVec_zero _).symm)) ⟨0, hmem0⟩
    simp only [v, Pi.zero_apply, ↓reduceIte] at hv_at0; norm_num at hv_at0
  have hpinv_Z : (literalBsrBlockDir literalAlgCeDict b 0).pinv = Matrix.of fun j i ↦
      (if j.1 = 0 then (7 / 25 : ℝ) else -24 / 25) *
        (![1 / 2, 1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) i := by
    rw [literalBsrBlockDir_zero]
    let u : Fin 4 → ℝ := ![1 / 2, 1 / 2, -1 / 2, -1 / 2]
    let w : b 0 → ℝ := fun j ↦ if j.1 = 0 then 7 / 25 else -24 / 25
    have hM : literalBsrInterceptProj literalAlgCeDict (b 0) = Matrix.of fun i j ↦ u i * w j := by
      ext i ⟨j, hj⟩
      have hj' : j = 0 ∨ j = 1 := by have h := hb0 ▸ hj; simpa using h
      rw [literalBsrInterceptProj_apply]
      rcases hj' with rfl | rfl
      · rw [literalAlgCe_inner_allOnes_col 0]
        fin_cases i <;> simp only [Matrix.of_apply, u, w] <;> norm_num [literalAlgCeDict]
      · rw [literalAlgCe_inner_allOnes_col 1]
        fin_cases i <;> simp only [Matrix.of_apply, u, w] <;> norm_num [literalAlgCeDict]
    have hu : ∑ i : Fin 4, u i * u i = 1 := by rw [Fin.sum_univ_four]; norm_num [u]
    have hnw : (1 : ℝ) = ∑ j : b 0, w j * w j := by
      rw [huniv, Finset.sum_pair (by simp : (⟨0, hmem0⟩ : b 0) ≠ ⟨1, hmem1⟩)]
      simp only [w, ↓reduceIte, one_ne_zero]; norm_num
    rw [hM, pinv_outerProduct u w hu hnw (by norm_num)]
    ext j i; simp only [Matrix.of_apply, div_one, w]; fin_cases i <;> rfl
  have hbeta0 : literalBsrBlockBeta literalAlgCeDict b literalAlgCeObs₂ 0 ⟨0, hmem0⟩ = -7 / 25 ∧
      literalBsrBlockBeta literalAlgCeDict b literalAlgCeObs₂ 0 ⟨1, hmem1⟩ = 24 / 25 := by
    rw [literalBsrBlockBeta_def]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, hpinv_Z, Matrix.of_apply, literalAlgCeObs₂_apply]
    constructor <;> norm_num
  have hres1 : literalBsrResidual literalAlgCeDict b literalAlgCeObs₂ 1 =
      WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
    rw [literalBsrResidual_def, Finset.range_one, Finset.sum_singleton, literalBsrBlockCoeff_last]
    ext i
    simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, huniv, Finset.sum_pair (by simp : (⟨0, hmem0⟩ : b 0) ≠ ⟨1, hmem1⟩),
      submatrixCols_apply, hbeta0.1, hbeta0.2, literalAlgCeObs₂_apply]
    fin_cases i <;> norm_num [literalAlgCeDict]
  have hinner0 : ⟪literalAlgCeDict.colEuclidean 0,
      literalBsrResidual literalAlgCeDict b literalAlgCeObs₂ 1⟫_ℝ = 24 / 25 := by
    rw [hres1, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
    norm_num [literalAlgCeDict]
  have hinner1 : ⟪literalAlgCeDict.colEuclidean 1,
      literalBsrResidual literalAlgCeDict b literalAlgCeObs₂ 1⟫_ℝ = 7 / 25 := by
    rw [hres1, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
    norm_num [literalAlgCeDict]
  have hres1_ne : literalBsrResidual literalAlgCeDict b literalAlgCeObs₂ 1 ≠ 0 := by
    intro h0; have h := congr_fun (congr_arg WithLp.ofLp h0) 0; rw [hres1] at h; norm_num at h
  have hrun_ne : literalBsrRun literalAlgCeDict 2 0 1 literalAlgCeObs₂ ≠ literalAlgCeSignal₂ := by
    intro heq
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    change literalBsrRun literalAlgCeDict 2 0 1 literalAlgCeObs₂ 0 = literalAlgCeSignal₂ 0 at h0
    rw [literalBsrRun_def, literalBsrEstimate_def, Finset.range_one, Finset.sum_singleton,
      literalBsrBlockCoeff_last] at h0
    have h0' :
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ b 0))
          (literalBsrBlockBeta literalAlgCeDict b literalAlgCeObs₂ 0)
          ((Function.Embedding.subtype (· ∈ b 0)) ⟨0, hmem0⟩) =
        literalAlgCeSignal₂ 0 := h0
    rw [LinearIsometry.piLpExtendByZero_apply_apply (Function.Embedding.subtype (· ∈ b 0)) _
        ⟨0, hmem0⟩, hbeta0.1, literalAlgCeSignal₂_apply] at h0'
    norm_num at h0'
  exact ⟨hb0, hnot_inj, hres1, hinner0, hinner1, hres1_ne, hrun_ne⟩

/-! ### Section 6: Multi-Step Literal `alg:bsr` Orthogonality and `Z_{Γ_l}^+ a_j`
(`model.tex:100`) -/

private lemma transpose_literalBsrInterceptProj_mulVec_allOnesVec {N d : ℕ}
    (hN : 0 < N) (Φ : Matrix (Fin N) (Fin d) ℝ) (Ω : Finset (Fin d)) :
    (literalBsrInterceptProj Φ Ω)ᵀ *ᵥ (allOnesVec N).ofLp = 0 := by
  ext j
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  have hsum : ∑ i : Fin N, (literalBsrInterceptProj Φ Ω) i j * 1 =
      ⟪allOnesVec N, Φ.colEuclidean j.1⟫_ℝ -
        (⟪allOnesVec N, Φ.colEuclidean j.1⟫_ℝ / (N : ℝ)) * (N : ℝ) := by
    simp only [literalBsrInterceptProj_apply, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_comm (N : ℝ)]
    congr 1
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [RCLike.inner_apply, allOnesVec_apply, Matrix.colEuclidean_apply]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  calc
    ∑ i : Fin N, (literalBsrInterceptProj Φ Ω)ᵀ j i * (allOnesVec N).ofLp i
      = ∑ i : Fin N, (literalBsrInterceptProj Φ Ω) i j * 1 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [allOnesVec_apply]
    _ = ⟪allOnesVec N, Φ.colEuclidean j.1⟫_ℝ -
          (⟪allOnesVec N, Φ.colEuclidean j.1⟫_ℝ / (N : ℝ)) * (N : ℝ) := hsum
    _ = 0 := by rw [div_mul_cancel₀ _ hNne, sub_self]

/-- Unconditional orthogonality of every literal `alg:bsr` block direction matrix $Z_{\Gamma_l}$
to the intercept $\boldsymbol{z}_0 = \mathbf{1}$ (for $N > 0$) and to every earlier block
$Z_{\Gamma_q}$ ($q < l$). -/
theorem transpose_literalBsrBlockDir_mul_allOnesVec {N d : ℕ} (hN : 0 < N)
    (Φ : Matrix (Fin N) (Fin d) ℝ) (blocks : ℕ → Finset (Fin d)) :
    ∀ m : ℕ, (literalBsrBlockDir Φ blocks m)ᵀ *ᵥ (allOnesVec N).ofLp = 0 ∧
      ∀ {l : ℕ}, l < m → (literalBsrBlockDir Φ blocks l)ᵀ * literalBsrBlockDir Φ blocks m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hones : (literalBsrBlockDir Φ blocks m)ᵀ *ᵥ (allOnesVec N).ofLp = 0 := by
      rw [literalBsrBlockDir_eq, Matrix.transpose_sub, Matrix.sub_mulVec,
        transpose_literalBsrInterceptProj_mulVec_allOnesVec hN Φ (blocks m),
        Matrix.transpose_sum, Matrix.sum_mulVec]
      have hsum0 : ∑ l ∈ Finset.range m,
          (literalBsrBlockDir Φ blocks l * literalBsrBlockGamma Φ blocks l m)ᵀ *ᵥ
            (allOnesVec N).ofLp = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
          (ih l (Finset.mem_range.mp hl)).1, Matrix.mulVec_zero]
      rw [hsum0, sub_zero]
    refine ⟨hones, fun {l} hlm ↦ ?_⟩
    rw [literalBsrBlockDir_eq Φ blocks m, Matrix.mul_sub, Matrix.mul_sum]
    have hsingle : ∑ q ∈ Finset.range m,
        (literalBsrBlockDir Φ blocks l)ᵀ *
          (literalBsrBlockDir Φ blocks q * literalBsrBlockGamma Φ blocks q m) =
        ((literalBsrBlockDir Φ blocks l)ᵀ * literalBsrBlockDir Φ blocks l) *
          literalBsrBlockGamma Φ blocks l m := by
      rw [Finset.sum_eq_single l]
      · rw [Matrix.mul_assoc]
      · intro q hqm hql
        rw [← Matrix.mul_assoc]
        rcases lt_trichotomy l q with hlq | rfl | hql'
        · rw [(ih q (Finset.mem_range.mp hqm)).2 hlq, Matrix.zero_mul]
        · exact absurd rfl hql
        · have htr : (literalBsrBlockDir Φ blocks l)ᵀ * literalBsrBlockDir Φ blocks q =
              ((literalBsrBlockDir Φ blocks q)ᵀ * literalBsrBlockDir Φ blocks l)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          rw [htr, (ih l hlm).2 hql', Matrix.transpose_zero, Matrix.zero_mul]
      · intro hl_not; exact absurd (Finset.mem_range.mpr hlm) hl_not
    have hproj : (literalBsrBlockDir Φ blocks l)ᵀ * literalBsrInterceptProj Φ (blocks m) =
        (literalBsrBlockDir Φ blocks l)ᵀ * submatrixCols Φ (blocks m) := by
      ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, literalBsrInterceptProj_apply, submatrixCols_apply,
        mul_sub, Finset.sum_sub_distrib]
      have hcol := congr_fun (ih l hlm).1 j₁
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hcol
      have hcol' : ∑ i : Fin N, literalBsrBlockDir Φ blocks l i j₁ = 0 := by
        simpa [allOnesVec_apply, mul_one] using hcol
      have h0 : ∑ i : Fin N, literalBsrBlockDir Φ blocks l i j₁ *
          (⟪allOnesVec N, Φ.colEuclidean j₂.1⟫_ℝ / (N : ℝ)) = 0 := by
        rw [← Finset.sum_mul, hcol', zero_mul]
      rw [h0, sub_zero]
    rw [hsingle, hproj, literalBsrBlockGamma_def, ← Matrix.mul_assoc]
    have hpinv := Matrix.conjTranspose_mul_self_mul_pinv (literalBsrBlockDir Φ blocks l)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpinv
    rw [hpinv, sub_self]

/-- Algebraic invariance of `alg:bsr` regression (`model.tex:100`): because $Z_{\Gamma_l}$ is
orthogonal to $\mathbf{1}$ (for $N > 0$) and to every $Z_{\Gamma_q}$ ($q < l$), regressing the
un-updated columns $A_m$ onto $Z_{\Gamma_l}$ gives the exact same coefficient matrix as regressing
the successively updated columns $A_m - \gamma_{0, m}\mathbf{1} - \sum_{q < l} Z_{\Gamma_q}
\boldsymbol{\gamma}_{\Gamma_q, \Gamma_m}$. -/
theorem literalBsrBlockGamma_eq_pinv_updated {N d : ℕ} (hN : 0 < N)
    (Φ : Matrix (Fin N) (Fin d) ℝ) (blocks : ℕ → Finset (Fin d)) {l m : ℕ} :
    literalBsrBlockGamma Φ blocks l m =
      (literalBsrBlockDir Φ blocks l).pinv *
        (literalBsrInterceptProj Φ (blocks m) - ∑ q ∈ Finset.range l,
          literalBsrBlockDir Φ blocks q * literalBsrBlockGamma Φ blocks q m) := by
  have horth_ones := (transpose_literalBsrBlockDir_mul_allOnesVec hN Φ blocks l).1
  have hZ_orth : (literalBsrBlockDir Φ blocks l)ᵀ *
      (literalBsrInterceptProj Φ (blocks m) - submatrixCols Φ (blocks m)) = 0 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [Matrix.transpose_apply, Matrix.sub_apply, literalBsrInterceptProj_apply,
      submatrixCols_apply, sub_sub_cancel_left, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
    have hcol := congr_fun horth_ones j₁
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hcol
    have hcol' : ∑ i : Fin N, literalBsrBlockDir Φ blocks l i j₁ = 0 := by
      simpa [allOnesVec_apply, mul_one] using hcol
    rw [← Finset.sum_mul, hcol', zero_mul]
  have hpinv_proj : (literalBsrBlockDir Φ blocks l).pinv * literalBsrInterceptProj Φ (blocks m) =
      (literalBsrBlockDir Φ blocks l).pinv * submatrixCols Φ (blocks m) := by
    have heq := pinv_mul_eq_zero_of_transpose_mul (literalBsrBlockDir Φ blocks l) _ hZ_orth
    rw [Matrix.mul_sub, sub_eq_zero] at heq; exact heq
  have hsum_zero : (literalBsrBlockDir Φ blocks l).pinv *
      ∑ q ∈ Finset.range l,
        literalBsrBlockDir Φ blocks q * literalBsrBlockGamma Φ blocks q m = 0 := by
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [← Matrix.mul_assoc]
    have htr : (literalBsrBlockDir Φ blocks l)ᵀ * literalBsrBlockDir Φ blocks q = 0 := by
      have h1 := (transpose_literalBsrBlockDir_mul_allOnesVec hN Φ blocks l).2
        (Finset.mem_range.mp hq)
      rw [← Matrix.transpose_transpose (literalBsrBlockDir Φ blocks q), ← Matrix.transpose_mul,
        h1, Matrix.transpose_zero]
    rw [pinv_mul_eq_zero_of_transpose_mul _ _ htr, Matrix.zero_mul]
  rw [Matrix.mul_sub, hsum_zero, sub_zero, hpinv_proj, literalBsrBlockGamma_def]

/-- Concrete 2-step block-direction collapse on `literalAlgCeDict` for `blocks 0 = {0}, blocks 1
= {1}`: repaired `bsrBlockDir` keeps both columns nonzero and full rank, whereas
`literalBsrBlockDir` collapses completely to `0` at step $1$. -/
theorem literalAlgCe_bsr_two_step_collapse :
    let blocks : ℕ → Finset (Fin 4) := fun m ↦ if m = 0 then {0} else {1}
    bsrBlockDir literalAlgCeDict blocks 0 ≠ 0 ∧
      bsrBlockDir literalAlgCeDict blocks 1 ≠ 0 ∧
      literalBsrBlockDir literalAlgCeDict blocks 0 ≠ 0 ∧
      literalBsrBlockDir literalAlgCeDict blocks 1 = 0 := by
  intro blocks
  have hb0 : blocks 0 = {0} := rfl
  have hb1 : blocks 1 = {1} := rfl
  have hrep0 : bsrBlockDir literalAlgCeDict blocks 0 ≠ 0 := by
    intro h0
    have h := congr_fun (congr_fun h0 0) ⟨0, by simp [blocks]⟩
    rw [bsrBlockDir_zero, submatrixCols_apply] at h; norm_num [literalAlgCeDict] at h
  have hrep1 : bsrBlockDir literalAlgCeDict blocks 1 ≠ 0 := by
    have hz0T_a1 : (bsrBlockDir literalAlgCeDict blocks 0)ᵀ *
        submatrixCols literalAlgCeDict (blocks 1) = 0 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have hi0 : i = 0 := Finset.mem_singleton.mp (hb0 ▸ hi)
      have hj1 : j = 1 := Finset.mem_singleton.mp (hb1 ▸ hj)
      subst hi0; subst hj1
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [bsrBlockDir_zero, Matrix.transpose_apply, submatrixCols_apply]
      norm_num [literalAlgCeDict]
    have hpinv_zero := pinv_mul_eq_zero_of_transpose_mul (bsrBlockDir literalAlgCeDict blocks 0) _
      hz0T_a1
    intro h0
    have h := congr_fun (congr_fun h0 0) ⟨1, by simp [blocks]⟩
    rw [bsrBlockDir_eq, Finset.range_one, Finset.sum_singleton, bsrBlockGamma_def] at h
    simp only [Matrix.sub_apply, hpinv_zero, Matrix.mul_zero, Matrix.zero_apply, sub_zero,
      submatrixCols_apply] at h
    norm_num [literalAlgCeDict] at h
  have hlit0 : literalBsrBlockDir literalAlgCeDict blocks 0 ≠ 0 := by
    intro h0
    have h := congr_fun (congr_fun h0 0) ⟨0, by simp [blocks]⟩
    rw [literalBsrBlockDir_zero, literalBsrInterceptProj_apply, literalAlgCe_inner_allOnes_col 0]
      at h
    norm_num [literalAlgCeDict] at h
  have hlit1 : literalBsrBlockDir literalAlgCeDict blocks 1 = 0 := by
    have hpinv0 : (literalBsrBlockDir literalAlgCeDict blocks 0).pinv = Matrix.of fun _ i ↦
        (25 / 7 : ℝ) * (![1 / 2, 1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) i := by
      rw [literalBsrBlockDir_zero]; exact literalAlgCe_pinv_interceptProj_zero hb0
    have huniq0 : (Finset.univ : Finset (blocks 0)) = {⟨0, by simp [blocks]⟩} := by
      ext ⟨x, hx⟩; rw [Finset.mem_singleton, Subtype.mk.injEq]
      have hx' : x ∈ ({0} : Finset (Fin 4)) := hb0 ▸ hx; simpa using hx'
    rw [literalBsrBlockDir_eq, Finset.range_one, Finset.sum_singleton, literalBsrBlockGamma_def,
      hpinv0]
    ext i ⟨j, hj⟩
    have hj1 : j = 1 := Finset.mem_singleton.mp (hb1 ▸ hj)
    subst hj1
    rw [Matrix.sub_apply, Matrix.mul_apply, huniq0, Finset.sum_singleton]
    have hgam : (Matrix.of (fun (_ : blocks 0) (k : Fin 4) ↦ (25 / 7 : ℝ) *
          (![1 / 2, 1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) k) *
        submatrixCols literalAlgCeDict (blocks 1)) ⟨0, by simp [blocks]⟩ ⟨1, hj⟩ = -24 / 7 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [Matrix.of_apply, submatrixCols_apply]; norm_num [literalAlgCeDict]
    rw [hgam, literalBsrBlockDir_zero, literalBsrInterceptProj_apply,
      literalBsrInterceptProj_apply, literalAlgCe_inner_allOnes_col 0,
      literalAlgCe_inner_allOnes_col 1, Matrix.zero_apply]
    fin_cases i <;> norm_num [literalAlgCeDict]
  exact ⟨hrep0, hrep1, hlit0, hlit1⟩

end Papers.arxiv_2404_00146
