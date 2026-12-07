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

public import Papers.arxiv_2404_00146.Defs

/-!
# Greedy Selectors, Subspace Projections, and Repaired OMP-SR

Formalization of the greedy selection rules, subspace projection operators, canonical OMP / gOMP
runners, and repaired Orthogonal Matching Pursuit through Successive Regression (`OMP-SR`) from
`arXiv:2404.00146v1` under standard Lean axioms:

- Subspace least-squares residuals `bsrResidual` and zero-extended estimates `bsrEstimate`,
  greedy single-atom (`IsOmpGreedyChoice`) and $c$-block (`IsBsrGreedyBlock`) selection
  predicates, canonical deterministic selectors (`chooseOmpAtom`, `ompSelectAtom`,
  `chooseBsrBlock`, `bsrSelectBlock`), and support-trajectory predicates (`IsGompSupportTrace`,
  `IsGompThresholdTrace`, `IsOmpSupportTrace`) with canonical runners `gompSupportWithTol`,
  `gompSupport`, `gompRun`, `ompSupport`, and `ompRun`.
- Repaired Orthogonal Matching Pursuit through Successive Regression (`OMP-SR`, omitting the
  spurious intercept $\boldsymbol{z}_0 = \mathbf{1}$), proving unconditional pairwise
  orthogonality of $\boldsymbol{z}_t$, the backtracking linear combination identity, residual
  orthogonality, exact residual agreement with `OMP`, exact coefficient agreement under full
  column rank, and multi-step closed-loop equivalence (`ompSrRun = ompRun`).

For Blocked Successive Regression (`BSR`), noisy sparse approximation comparisons, and
literal intercept-initialized (`z_0 = 1`) pseudocode definitions, see `BsrAlgorithm.lean`.

## Source correspondence

- Section 1 (`introduction.tex`) and Section 2 (`model.tex`, `alg:omp-sr`): subspace least-squares
  residuals, greedy selection rules, and `OMP-SR` successive-regression recurrences.
- Section 3 (`shorttheory.tex:15-24`): equivalence of `OMP-SR` and `OMP`, and reduction of
  single-atom (`c = 1`) block selection to greedy single-atom selection.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00146

/-! ### Section 1: Subspace Residuals, Greedy Selection Predicates, and Canonical Selectors -/

private lemma sum_two_pow_range_lt (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

private def finsetBitCode {d : ℕ} (Ω : Finset (Fin d)) : ℕ := ∑ j ∈ Ω, 2 ^ (j : ℕ)

private lemma finsetBitCode_lt_of_sdiff_max {d : ℕ} {s t : Finset (Fin d)} {m : Fin d}
    (hms : m ∈ s \ t) (hmax : ∀ j ∈ (s \ t) ∪ (t \ s), j ≤ m) :
    finsetBitCode t < finsetBitCode s := by
  have hsub : (t \ s).image Fin.val ⊆ Finset.range (m : ℕ) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hne : j ≠ m := fun hjm ↦ (Finset.mem_sdiff.mp hms).2 (hjm ▸ (Finset.mem_sdiff.mp hj).1)
    exact Finset.mem_range.mpr (lt_of_le_of_ne (hmax j (Finset.mem_union_right _ hj))
      (Fin.val_ne_of_ne hne))
  have hinj : Set.InjOn (Fin.val : Fin d → ℕ) ((t \ s : Finset (Fin d)) : Set (Fin d)) :=
    fun _ _ _ _ h ↦ Fin.ext h
  have hlt_sdiff : ∑ j ∈ t \ s, 2 ^ (j : ℕ) < 2 ^ (m : ℕ) :=
    (Finset.sum_image hinj).symm.trans_lt ((Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ Nat.zero_le _).trans_lt (sum_two_pow_range_lt m))
  have hm_le : 2 ^ (m : ℕ) ≤ ∑ j ∈ s \ t, 2 ^ (j : ℕ) :=
    Finset.single_le_sum (f := fun j : Fin d ↦ 2 ^ (j : ℕ)) (fun _ _ ↦ Nat.zero_le _) hms
  have hsplit : ∀ u v : Finset (Fin d),
      finsetBitCode u = (∑ j ∈ u ∩ v, 2 ^ (j : ℕ)) + ∑ j ∈ u \ v, 2 ^ (j : ℕ) := fun u v ↦ by
    have hd : Disjoint (u ∩ v) (u \ v) := Finset.disjoint_left.mpr
      fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₂).2 (Finset.mem_inter.mp h₁).2
    have hu : u ∩ v ∪ (u \ v) = u := by ext x; by_cases hx : x ∈ v <;> simp
    rw [finsetBitCode, ← Finset.sum_union hd, hu]
  have hs := hsplit s t
  have ht := hsplit t s
  rw [Finset.inter_comm] at ht
  omega

private lemma finsetBitCode_injective {d : ℕ} : Function.Injective (finsetBitCode (d := d)) := by
  intro s t hst
  by_contra hne
  have hDne : ((s \ t) ∪ (t \ s)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty,
      Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm hemp.1 hemp.2)
  let m := ((s \ t) ∪ (t \ s)).max' hDne
  have hm_max : ∀ j ∈ (s \ t) ∪ (t \ s), j ≤ m := fun j hj ↦ Finset.le_max' _ j hj
  rcases Finset.mem_union.mp (Finset.max'_mem _ hDne) with hms | hmt
  · exact (ne_of_lt (finsetBitCode_lt_of_sdiff_max hms hm_max)) hst.symm
  · exact (ne_of_lt (finsetBitCode_lt_of_sdiff_max hmt
      (by simpa [Finset.union_comm] using hm_max))) hst

/-- Orthogonal projection residual $\boldsymbol{r}_S = \boldsymbol{y} - \Phi_S \Phi_S^+
\boldsymbol{y}$ onto $\mathrm{range}(\Phi_S)^\perp$. -/
noncomputable def bsrResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (S : Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  y - (submatrixCols Φ S).toEuclideanLin (pinvLeastSquares Φ S y)

/-- Definitional formula for `bsrResidual`. -/
theorem bsrResidual_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (S : Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin N)) :
    bsrResidual Φ S y = y - (submatrixCols Φ S).toEuclideanLin (pinvLeastSquares Φ S y) := by rfl

/-- At empty support $S = \emptyset$, the subspace residual equals $\boldsymbol{y}$. -/
@[simp]
theorem bsrResidual_empty {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : bsrResidual Φ ∅ y = y := by
  rw [bsrResidual_def, toEuclideanLin_submatrixCols_eq_sum]; simp

/-- Zero-extended subspace least-squares signal estimate $\hat{\boldsymbol{x}}_S \in \mathbb{R}^d$
supported on $S$. -/
noncomputable def bsrEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (S : Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S))
    (pinvLeastSquares Φ S y)

/-- Definitional formula for `bsrEstimate`. -/
theorem bsrEstimate_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (S : Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin N)) :
    bsrEstimate Φ S y =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S))
        (pinvLeastSquares Φ S y) := by rfl

/-- At empty support $S = \emptyset$, `bsrEstimate` is the zero vector. -/
@[simp]
theorem bsrEstimate_empty {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : bsrEstimate Φ ∅ y = 0 := by
  ext j
  rw [bsrEstimate_def]
  exact LinearIsometry.piLpExtendByZero_apply_eq_zero (by simp) _

/-- `bsrResidual` equals $\boldsymbol{y} - \Phi \hat{\boldsymbol{x}}_S$. -/
theorem bsrResidual_eq_sub_toEuclideanLin_bsrEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (S : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) :
    bsrResidual Φ S y = y - Φ.toEuclideanLin (bsrEstimate Φ S y) := by
  rw [bsrResidual_def, bsrEstimate_def, toEuclideanLin_piLpExtendByZero]

/-- Orthogonality of `bsrResidual Φ S y` against every selected column $j \in S$. -/
theorem inner_colEuclidean_bsrResidual_eq_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (S : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) {j : Fin d} (hj : j ∈ S) :
    ⟪Φ.colEuclidean j, bsrResidual Φ S y⟫_ℝ = 0 := by
  rw [bsrResidual_def]; exact inner_colEuclidean_sub_pinvLeastSquares_eq_zero Φ S y hj

/-- Monotonicity of `‖bsrResidual Φ S y‖` under support enlargement $S_1 \subseteq S_2$. -/
theorem norm_bsrResidual_antitone {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {S₁ S₂ : Finset (Fin d)} (hS : S₁ ⊆ S₂) (y : EuclideanSpace ℝ (Fin N)) :
    ‖bsrResidual Φ S₂ y‖ ≤ ‖bsrResidual Φ S₁ y‖ := by
  rw [bsrResidual_def, bsrResidual_def]; exact norm_sub_pinvLeastSquares_antitone Φ hS y

/-- Uniqueness of the orthogonal projection residual: any vector $\boldsymbol{y} - \Phi_S
\boldsymbol{w}$ orthogonal to all columns in $S$ equals `bsrResidual Φ S y` unconditionally. -/
theorem eq_bsrResidual_of_sub_and_orth {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {S : Finset (Fin d)} {y r : EuclideanSpace ℝ (Fin N)}
    (hr : ∃ w : EuclideanSpace ℝ S, r = y - (submatrixCols Φ S).toEuclideanLin w)
    (horth : ∀ j ∈ S, ⟪Φ.colEuclidean j, r⟫_ℝ = 0) : r = bsrResidual Φ S y := by
  rcases hr with ⟨w, rfl⟩
  let diff := (y - (submatrixCols Φ S).toEuclideanLin w) - bsrResidual Φ S y
  have hdiff_eq : diff = ∑ j : S, (pinvLeastSquares Φ S y - w) j • Φ.colEuclidean j.1 := by
    have h1 : diff = (submatrixCols Φ S).toEuclideanLin (pinvLeastSquares Φ S y - w) := by
      simp only [diff, bsrResidual_def, map_sub]; abel
    rw [h1, toEuclideanLin_submatrixCols_eq_sum]
  have hinner_zero : ⟪diff, diff⟫_ℝ = 0 := by
    nth_rw 1 [hdiff_eq]; rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right, horth j.1 j.2,
      inner_colEuclidean_bsrResidual_eq_zero Φ S y j.2, sub_zero, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner_zero)

/-- Uniqueness of the sparse least-squares estimate under full column rank of $\Phi_S$. -/
theorem eq_bsrEstimate_of_mulVec_injective {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {S : Finset (Fin d)} (hinj : Function.Injective (submatrixCols Φ S).mulVec)
    {y : EuclideanSpace ℝ (Fin N)} {x : EuclideanSpace ℝ (Fin d)}
    (hsupp : signalSupport x ⊆ S) (hres : y - Φ.toEuclideanLin x = bsrResidual Φ S y) :
    x = bsrEstimate Φ S y := by
  have hx_ext :
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S))
        (restrictTo S x) = x :=
    piLpExtendByZero_restrictTo_of_subset hsupp
  have hlin : (submatrixCols Φ S).toEuclideanLin (restrictTo S x) =
      (submatrixCols Φ S).toEuclideanLin (pinvLeastSquares Φ S y) := by
    refine sub_right_injective (b := y) ?_
    dsimp only
    rw [← toEuclideanLin_piLpExtendByZero, hx_ext, ← bsrResidual_def, hres]
  have hmul : (submatrixCols Φ S).mulVec (restrictTo S x).ofLp =
      (submatrixCols Φ S).mulVec (pinvLeastSquares Φ S y).ofLp := by
    ext i; exact congr_fun (congr_arg WithLp.ofLp hlin) i
  have hw : restrictTo S x = pinvLeastSquares Φ S y := by ext j; exact congr_fun (hinj hmul) j
  rw [bsrEstimate_def, ← hw, hx_ext]

/-- Relational predicate for a valid OMP / OMP-SR greedy atom choice
$j \in \arg\max_{i \in \mathcal{J} \setminus \Gamma} |\langle \boldsymbol{\varphi}_i,
\boldsymbol{r} \rangle|$. -/
def IsOmpGreedyChoice {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d))
    (r : EuclideanSpace ℝ (Fin N)) (j : Fin d) : Prop :=
  j ∈ Finset.univ \ Γ ∧
    ∀ i ∈ Finset.univ \ Γ, |⟪Φ.colEuclidean i, r⟫_ℝ| ≤ |⟪Φ.colEuclidean j, r⟫_ℝ|

/-- Definitional formula for `IsOmpGreedyChoice`. -/
theorem isOmpGreedyChoice_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d))
    (r : EuclideanSpace ℝ (Fin N)) (j : Fin d) :
    IsOmpGreedyChoice Φ Γ r j ↔ j ∈ Finset.univ \ Γ ∧
      ∀ i ∈ Finset.univ \ Γ, |⟪Φ.colEuclidean i, r⟫_ℝ| ≤ |⟪Φ.colEuclidean j, r⟫_ℝ| := Iff.rfl

/-- Characterization of `IsOmpGreedyChoice`. -/
@[simp, grind =]
theorem isOmpGreedyChoice_iff {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {Γ : Finset (Fin d)}
    {r : EuclideanSpace ℝ (Fin N)} {j : Fin d} :
    IsOmpGreedyChoice Φ Γ r j ↔ j ∈ Finset.univ \ Γ ∧
      ∀ i ∈ Finset.univ \ Γ, |⟪Φ.colEuclidean i, r⟫_ℝ| ≤ |⟪Φ.colEuclidean j, r⟫_ℝ| := Iff.rfl

/-- Characterization of `IsOmpGreedyChoice` via `maxAbsCorr` over
$\mathcal{J} \setminus \Gamma$. -/
theorem isOmpGreedyChoice_iff_maxAbsCorr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) (j : Fin d) :
    IsOmpGreedyChoice Φ Γ r j ↔
      j ∈ Finset.univ \ Γ ∧ |⟪Φ.colEuclidean j, r⟫_ℝ| = maxAbsCorr Φ (Finset.univ \ Γ) r := by
  rw [isOmpGreedyChoice_iff]
  refine and_congr_right fun hj ↦ ⟨fun hmax ↦ le_antisymm (abs_inner_le_maxAbsCorr Φ r hj)
    ((maxAbsCorr_le_iff Φ (Finset.univ \ Γ) r (abs_nonneg _)).mpr hmax),
    fun heq i hi ↦ heq ▸ abs_inner_le_maxAbsCorr Φ r hi⟩

/-- Relational predicate for a valid BSR / gOMP greedy $c$-block choice
$\Omega \in \arg\max_{\Omega' \subseteq \mathcal{J} \setminus \Gamma,\, |\Omega'| = c}
\|\Phi_{\Omega'}^\top \boldsymbol{r}\|_2$. -/
def IsBsrGreedyBlock {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (Γ : Finset (Fin d))
    (r : EuclideanSpace ℝ (Fin N)) (Ω : Finset (Fin d)) : Prop :=
  Ω ⊆ Finset.univ \ Γ ∧ Ω.card = c ∧
    ∀ Ω' ⊆ Finset.univ \ Γ, Ω'.card = c → blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r

/-- Definitional formula for `IsBsrGreedyBlock`. -/
theorem isBsrGreedyBlock_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) (Ω : Finset (Fin d)) :
    IsBsrGreedyBlock Φ c Γ r Ω ↔ Ω ⊆ Finset.univ \ Γ ∧ Ω.card = c ∧
      ∀ Ω' ⊆ Finset.univ \ Γ, Ω'.card = c → blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r := Iff.rfl

/-- Characterization of `IsBsrGreedyBlock`. -/
@[simp, grind =]
theorem isBsrGreedyBlock_iff {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {c : ℕ}
    {Γ : Finset (Fin d)} {r : EuclideanSpace ℝ (Fin N)} {Ω : Finset (Fin d)} :
    IsBsrGreedyBlock Φ c Γ r Ω ↔ Ω ⊆ Finset.univ \ Γ ∧ Ω.card = c ∧
      ∀ Ω' ⊆ Finset.univ \ Γ, Ω'.card = c → blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r := Iff.rfl

private lemma blockCorrNorm_singleton {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : Fin d)
    (r : EuclideanSpace ℝ (Fin N)) : blockCorrNorm Φ {j} r = |⟪Φ.colEuclidean j, r⟫_ℝ| := by
  rw [blockCorrNorm_def, Finset.sum_singleton, Real.sqrt_sq_eq_abs]

/-- At block size $c = 1$, `{j}` is a greedy BSR block iff $j$ is a greedy OMP atom. -/
theorem isBsrGreedyBlock_one_singleton_iff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) (j : Fin d) :
    IsBsrGreedyBlock Φ 1 Γ r {j} ↔ IsOmpGreedyChoice Φ Γ r j := by
  rw [isBsrGreedyBlock_iff, isOmpGreedyChoice_iff]
  simp only [Finset.singleton_subset_iff, Finset.card_singleton, true_and]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h Ω' hsub hcard ↦ ?_⟩
  · simpa [blockCorrNorm_singleton] using h {i} (Finset.singleton_subset_iff.mpr hi)
      (Finset.card_singleton i)
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    simpa [blockCorrNorm_singleton] using h i (Finset.singleton_subset_iff.mp hsub)

/-- At block size $c = 1$, any greedy BSR block is a singleton `{j}` of a greedy OMP atom. -/
theorem isBsrGreedyBlock_one_iff_exists {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) (Ω : Finset (Fin d)) :
    IsBsrGreedyBlock Φ 1 Γ r Ω ↔ ∃ j : Fin d, Ω = {j} ∧ IsOmpGreedyChoice Φ Γ r j := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hj_eq, hj⟩ ↦
    hj_eq ▸ (isBsrGreedyBlock_one_singleton_iff Φ Γ r j).mpr hj⟩
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp h.2.1
  exact ⟨j, hj_eq, (isBsrGreedyBlock_one_singleton_iff Φ Γ r j).mp (hj_eq ▸ h)⟩

private noncomputable def ompMaximizers {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) : Finset (Fin d) := by
  classical
  exact (Finset.univ \ Γ).filter fun j ↦
    ∀ i ∈ Finset.univ \ Γ, |⟪Φ.colEuclidean i, r⟫_ℝ| ≤ |⟪Φ.colEuclidean j, r⟫_ℝ|

private lemma ompMaximizers_nonempty {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {Γ : Finset (Fin d)} (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card < d) :
    (ompMaximizers Φ Γ r).Nonempty := by
  classical
  have hne : (Finset.univ \ Γ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ Γ), Finset.card_fin]
    omega
  obtain ⟨j, hj, hmax⟩ := (Finset.univ \ Γ).exists_max_image
    (fun i ↦ |⟪Φ.colEuclidean i, r⟫_ℝ|) hne
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax⟩⟩

/-- Existence of a greedy OMP atom whenever $|\Gamma| < d$. -/
theorem exists_isOmpGreedyChoice {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) {Γ : Finset (Fin d)}
    (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card < d) : ∃ j : Fin d, IsOmpGreedyChoice Φ Γ r j := by
  classical
  obtain ⟨j, hj⟩ := ompMaximizers_nonempty Φ r h
  exact ⟨j, Finset.mem_filter.mp hj⟩

/-- Canonical deterministic OMP / OMP-SR atom selector, choosing the `Fin`-least greedy maximizer
whenever $|\Gamma| < d$. -/
noncomputable def chooseOmpAtom {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d))
    (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card < d) : Fin d :=
  (ompMaximizers Φ Γ r).min' (ompMaximizers_nonempty Φ r h)

/-- `chooseOmpAtom` always satisfies `IsOmpGreedyChoice`. -/
theorem chooseOmpAtom_isOmpGreedyChoice {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card < d) :
    IsOmpGreedyChoice Φ Γ r (chooseOmpAtom Φ Γ r h) := by
  classical
  exact Finset.mem_filter.mp
    (Finset.min'_mem (ompMaximizers Φ Γ r) (ompMaximizers_nonempty Φ r h))

/-- `chooseOmpAtom` is the least index among all greedy maximizers. -/
theorem chooseOmpAtom_le_of_isOmpGreedyChoice {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card < d) {j : Fin d}
    (hj : IsOmpGreedyChoice Φ Γ r j) : chooseOmpAtom Φ Γ r h ≤ j := by
  classical
  exact Finset.min'_le (ompMaximizers Φ Γ r) j (Finset.mem_filter.mpr hj)

/-- Total `Option`-valued OMP atom selector. -/
noncomputable def ompSelectAtom {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d))
    (r : EuclideanSpace ℝ (Fin N)) : Option (Fin d) :=
  if h : Γ.card < d then some (chooseOmpAtom Φ Γ r h) else none

/-- Definitional formula for `ompSelectAtom`. -/
theorem ompSelectAtom_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d))
    (r : EuclideanSpace ℝ (Fin N)) :
    ompSelectAtom Φ Γ r = if h : Γ.card < d then some (chooseOmpAtom Φ Γ r h) else none := by rfl

/-- Evaluation of `ompSelectAtom` when $|\Gamma| < d$. -/
@[simp]
theorem ompSelectAtom_of_lt {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d))
    (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card < d) :
    ompSelectAtom Φ Γ r = some (chooseOmpAtom Φ Γ r h) := dite_eq_left h

/-- Evaluation of `ompSelectAtom` when $d \le |\Gamma|$. -/
@[simp]
theorem ompSelectAtom_of_le {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (Γ : Finset (Fin d))
    (r : EuclideanSpace ℝ (Fin N)) (h : d ≤ Γ.card) :
    ompSelectAtom Φ Γ r = none := dite_eq_right (not_lt_of_ge h)

private noncomputable def bsrMaximizers {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) : Finset (Finset (Fin d)) := by
  classical
  let cand := (Finset.univ \ Γ).powerset.filter fun Ω ↦ Ω.card = c
  exact cand.filter fun Ω ↦ ∀ Ω' ∈ cand, blockCorrNorm Φ Ω' r ≤ blockCorrNorm Φ Ω r

private lemma bsrMaximizers_nonempty {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) {c : ℕ}
    {Γ : Finset (Fin d)} (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card + c ≤ d) :
    (bsrMaximizers Φ c Γ r).Nonempty := by
  classical
  let cand := (Finset.univ \ Γ).powerset.filter fun Ω ↦ Ω.card = c
  have hcard : c ≤ (Finset.univ \ Γ).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Γ), Finset.card_fin]; omega
  obtain ⟨Ω₀, hΩ₀sub, hΩ₀card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨Ω, hΩ, hmax⟩ := cand.exists_max_image (fun S ↦ blockCorrNorm Φ S r)
    ⟨Ω₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΩ₀sub, hΩ₀card⟩⟩
  exact ⟨Ω, Finset.mem_filter.mpr ⟨hΩ, hmax⟩⟩

/-- Existence of a greedy BSR $c$-block whenever $|\Gamma| + c \le d$. -/
theorem exists_isBsrGreedyBlock {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) {c : ℕ}
    {Γ : Finset (Fin d)} (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card + c ≤ d) :
    ∃ Ω : Finset (Fin d), IsBsrGreedyBlock Φ c Γ r Ω := by
  classical
  obtain ⟨Ω, hΩ⟩ := bsrMaximizers_nonempty Φ r h
  rcases Finset.mem_filter.mp hΩ with ⟨hcand, hmax⟩
  rcases Finset.mem_filter.mp hcand with ⟨hpow, hcard⟩
  exact ⟨Ω, Finset.mem_powerset.mp hpow, hcard, fun Ω' hsub' hcard' ↦
    hmax Ω' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', hcard'⟩)⟩

/-- Canonical deterministic BSR / gOMP $c$-block selector, choosing the unique greedy maximizer of
minimal binary code $\sum_{j \in \Omega} 2^j$ whenever $|\Gamma| + c \le d$. -/
noncomputable def chooseBsrBlock {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card + c ≤ d) :
    Finset (Fin d) := by
  classical
  exact ((bsrMaximizers Φ c Γ r).exists_min_image finsetBitCode
    (bsrMaximizers_nonempty Φ r h)).choose

/-- `chooseBsrBlock` always satisfies `IsBsrGreedyBlock`. -/
theorem chooseBsrBlock_isBsrGreedyBlock {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card + c ≤ d) :
    IsBsrGreedyBlock Φ c Γ r (chooseBsrBlock Φ c Γ r h) := by
  classical
  have hspec := ((bsrMaximizers Φ c Γ r).exists_min_image finsetBitCode
    (bsrMaximizers_nonempty Φ r h)).choose_spec.1
  rcases Finset.mem_filter.mp hspec with ⟨hcand, hmax⟩
  rcases Finset.mem_filter.mp hcand with ⟨hpow, hcard⟩
  exact ⟨Finset.mem_powerset.mp hpow, hcard, fun Ω' hsub' hcard' ↦
    hmax Ω' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', hcard'⟩)⟩

/-- At block size $c = 1$, `chooseBsrBlock` equals `{chooseOmpAtom ...}`. -/
theorem chooseBsrBlock_one_eq_singleton {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) (h : Γ.card + 1 ≤ d) :
    chooseBsrBlock Φ 1 Γ r h = {chooseOmpAtom Φ Γ r (by omega)} := by
  classical
  have hspec := ((bsrMaximizers Φ 1 Γ r).exists_min_image finsetBitCode
    (bsrMaximizers_nonempty Φ r h)).choose_spec
  obtain ⟨j, hj_eq, hj_omp⟩ := (isBsrGreedyBlock_one_iff_exists Φ Γ r _).mp
    (chooseBsrBlock_isBsrGreedyBlock Φ 1 Γ r h)
  let j₀ := chooseOmpAtom Φ Γ r (by omega)
  have hj₀_bsr : IsBsrGreedyBlock Φ 1 Γ r {j₀} :=
    (isBsrGreedyBlock_one_singleton_iff Φ Γ r j₀).mpr
      (chooseOmpAtom_isOmpGreedyChoice Φ Γ r (by omega))
  have hj₀_mem : ({j₀} : Finset (Fin d)) ∈ bsrMaximizers Φ 1 Γ r := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hj₀_bsr.1, hj₀_bsr.2.1⟩, fun Ω' hΩ' ↦ ?_⟩
    rcases Finset.mem_filter.mp hΩ' with ⟨hpow, hcard⟩
    exact hj₀_bsr.2.2 Ω' (Finset.mem_powerset.mp hpow) hcard
  have hcode_le : finsetBitCode (chooseBsrBlock Φ 1 Γ r h) ≤ finsetBitCode {j₀} :=
    hspec.2 {j₀} hj₀_mem
  have hcode_ge : finsetBitCode {j₀} ≤ finsetBitCode (chooseBsrBlock Φ 1 Γ r h) := by
    rw [hj_eq, finsetBitCode, finsetBitCode, Finset.sum_singleton, Finset.sum_singleton]
    exact Nat.pow_le_pow_right (by decide)
      (chooseOmpAtom_le_of_isOmpGreedyChoice Φ Γ r (by omega) hj_omp)
  exact finsetBitCode_injective (le_antisymm hcode_le hcode_ge)

/-- Total `Option`-valued BSR $c$-block selector. -/
noncomputable def bsrSelectBlock {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) : Option (Finset (Fin d)) :=
  if h : Γ.card + c ≤ d then some (chooseBsrBlock Φ c Γ r h) else none

/-- Definitional formula for `bsrSelectBlock`. -/
theorem bsrSelectBlock_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (Γ : Finset (Fin d)) (r : EuclideanSpace ℝ (Fin N)) :
    bsrSelectBlock Φ c Γ r =
      if h : Γ.card + c ≤ d then some (chooseBsrBlock Φ c Γ r h) else none := by rfl

/-- Relational trace predicate for a gOMP / BSR support sequence up to $T$ iterations with
residual stopping threshold $\delta$. -/
def IsGompThresholdTrace {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (T : ℕ) (Γ : ℕ → Finset (Fin d)) : Prop :=
  Γ 0 = ∅ ∧ ∀ t < T,
    (‖bsrResidual Φ (Γ t) y‖ ≤ δ ∧ Γ (t + 1) = Γ t) ∨
      (δ < ‖bsrResidual Φ (Γ t) y‖ ∧ (Γ t).card + c ≤ d ∧
        ∃ Ω, IsBsrGreedyBlock Φ c (Γ t) (bsrResidual Φ (Γ t) y) Ω ∧ Γ (t + 1) = Γ t ∪ Ω)

/-- Definitional formula for `IsGompThresholdTrace`. -/
theorem isGompThresholdTrace_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (T : ℕ) (Γ : ℕ → Finset (Fin d)) :
    IsGompThresholdTrace Φ c δ y T Γ ↔ Γ 0 = ∅ ∧ ∀ t < T,
      (‖bsrResidual Φ (Γ t) y‖ ≤ δ ∧ Γ (t + 1) = Γ t) ∨
        (δ < ‖bsrResidual Φ (Γ t) y‖ ∧ (Γ t).card + c ≤ d ∧
          ∃ Ω, IsBsrGreedyBlock Φ c (Γ t) (bsrResidual Φ (Γ t) y) Ω ∧
            Γ (t + 1) = Γ t ∪ Ω) := Iff.rfl

/-- Relational trace predicate for a noiseless gOMP / BSR support sequence up to $T$
iterations. -/
def IsGompSupportTrace {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) (T : ℕ) (Γ : ℕ → Finset (Fin d)) : Prop :=
  Γ 0 = ∅ ∧ ∀ t < T,
    (bsrResidual Φ (Γ t) y = 0 ∧ Γ (t + 1) = Γ t) ∨
      ((Γ t).card + c ≤ d ∧
        ∃ Ω, IsBsrGreedyBlock Φ c (Γ t) (bsrResidual Φ (Γ t) y) Ω ∧ Γ (t + 1) = Γ t ∪ Ω)

/-- Definitional formula for `IsGompSupportTrace`. -/
theorem isGompSupportTrace_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) (T : ℕ) (Γ : ℕ → Finset (Fin d)) :
    IsGompSupportTrace Φ c y T Γ ↔ Γ 0 = ∅ ∧ ∀ t < T,
      (bsrResidual Φ (Γ t) y = 0 ∧ Γ (t + 1) = Γ t) ∨
        ((Γ t).card + c ≤ d ∧
          ∃ Ω, IsBsrGreedyBlock Φ c (Γ t) (bsrResidual Φ (Γ t) y) Ω ∧
            Γ (t + 1) = Γ t ∪ Ω) := Iff.rfl

/-- `IsGompThresholdTrace` at $\delta = 0$ implies `IsGompSupportTrace`. -/
theorem IsGompThresholdTrace.to_isGompSupportTrace {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {c : ℕ} {y : EuclideanSpace ℝ (Fin N)} {T : ℕ} {Γ : ℕ → Finset (Fin d)}
    (h : IsGompThresholdTrace Φ c 0 y T Γ) : IsGompSupportTrace Φ c y T Γ :=
  ⟨h.1, fun t ht ↦ (h.2 t ht).imp (fun ⟨hle, heq⟩ ↦ ⟨norm_le_zero_iff.mp hle, heq⟩)
    fun ⟨_, hc, Ω, hΩ, heq⟩ ↦ ⟨hc, Ω, hΩ, heq⟩⟩

/-- Relational trace predicate for an OMP / OMP-SR single-atom support sequence. -/
def IsOmpSupportTrace {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin N))
    (T : ℕ) (Γ : ℕ → Finset (Fin d)) : Prop :=
  Γ 0 = ∅ ∧ ∀ t < T,
    (bsrResidual Φ (Γ t) y = 0 ∧ Γ (t + 1) = Γ t) ∨
      ((Γ t).card < d ∧
        ∃ j, IsOmpGreedyChoice Φ (Γ t) (bsrResidual Φ (Γ t) y) j ∧ Γ (t + 1) = insert j (Γ t))

/-- Definitional formula for `IsOmpSupportTrace`. -/
theorem isOmpSupportTrace_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (T : ℕ) (Γ : ℕ → Finset (Fin d)) :
    IsOmpSupportTrace Φ y T Γ ↔ Γ 0 = ∅ ∧ ∀ t < T,
      (bsrResidual Φ (Γ t) y = 0 ∧ Γ (t + 1) = Γ t) ∨
        ((Γ t).card < d ∧
          ∃ j, IsOmpGreedyChoice Φ (Γ t) (bsrResidual Φ (Γ t) y) j ∧
            Γ (t + 1) = insert j (Γ t)) := Iff.rfl

/-- At block size $c = 1$, `IsGompSupportTrace` is equivalent to `IsOmpSupportTrace`. -/
theorem isGompSupportTrace_one_iff_isOmpSupportTrace {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (T : ℕ) (Γ : ℕ → Finset (Fin d)) :
    IsGompSupportTrace Φ 1 y T Γ ↔ IsOmpSupportTrace Φ y T Γ := by
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ or_congr_right ?_
  refine ⟨fun ⟨_, Ω, hΩ, hunion⟩ ↦ ?_, fun ⟨hlt, j, hj, hins⟩ ↦ ?_⟩
  · obtain ⟨j, hj_eq, hj⟩ := (isBsrGreedyBlock_one_iff_exists Φ (Γ t) _ Ω).mp hΩ
    exact ⟨by omega, j, hj, by subst hj_eq; simpa [Finset.union_comm] using hunion⟩
  · exact ⟨by omega, {j}, (isBsrGreedyBlock_one_singleton_iff Φ (Γ t) _ j).mpr hj,
      by simpa [Finset.union_comm] using hins⟩

/-- Canonical executable gOMP support sequence with stopping threshold $\delta$. -/
noncomputable def gompSupportWithTol {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℕ → Finset (Fin d)
  | 0 => ∅
  | t + 1 =>
    let S := gompSupportWithTol Φ c δ y t
    let r := bsrResidual Φ S y
    if ‖r‖ ≤ δ then S else if h : S.card + c ≤ d then S ∪ chooseBsrBlock Φ c S r h else S

/-- Initial support of `gompSupportWithTol` is empty. -/
@[simp]
theorem gompSupportWithTol_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : gompSupportWithTol Φ c δ y 0 = ∅ := by rfl

/-- Step equation for `gompSupportWithTol`. -/
theorem gompSupportWithTol_succ {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    gompSupportWithTol Φ c δ y (t + 1) =
      let S := gompSupportWithTol Φ c δ y t
      let r := bsrResidual Φ S y
      if ‖r‖ ≤ δ then S
      else if h : S.card + c ≤ d then S ∪ chooseBsrBlock Φ c S r h else S := by rfl

/-- Cardinality bound `(gompSupportWithTol Φ c δ y t).card ≤ t * c` after $t$ steps. -/
theorem card_gompSupportWithTol_le {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) : (gompSupportWithTol Φ c δ y t).card ≤ t * c := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [gompSupportWithTol_succ]; dsimp only; split_ifs with htol hcard
    · exact ih.trans (Nat.mul_le_mul_right c (Nat.le_succ m))
    · have hB := chooseBsrBlock_isBsrGreedyBlock Φ c (gompSupportWithTol Φ c δ y m)
        (bsrResidual Φ (gompSupportWithTol Φ c δ y m) y) hcard
      calc
        (gompSupportWithTol Φ c δ y m ∪ chooseBsrBlock Φ c _ _ hcard).card
          ≤ (gompSupportWithTol Φ c δ y m).card + (chooseBsrBlock Φ c _ _ hcard).card :=
            Finset.card_union_le _ _
        _ ≤ m * c + c := by rw [hB.2.1]; exact Nat.add_le_add_right ih c
        _ = (m + 1) * c := by ring
    · exact ih.trans (Nat.mul_le_mul_right c (Nat.le_succ m))

/-- Whenever $T \cdot c \le d$, `gompSupportWithTol` satisfies `IsGompThresholdTrace`. -/
theorem gompSupportWithTol_isGompThresholdTrace {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (c : ℕ) (δ : ℝ) (y : EuclideanSpace ℝ (Fin N)) {T : ℕ} (hTc : T * c ≤ d) :
    IsGompThresholdTrace Φ c δ y T (gompSupportWithTol Φ c δ y) := by
  refine ⟨gompSupportWithTol_zero Φ c δ y, fun t ht ↦ ?_⟩
  let S := gompSupportWithTol Φ c δ y t
  let r := bsrResidual Φ S y
  by_cases hle : ‖r‖ ≤ δ
  · exact Or.inl ⟨hle, by rw [gompSupportWithTol_succ]; simp [S, r, hle]⟩
  · have hcard : S.card + c ≤ d := by
      have h1 := card_gompSupportWithTol_le Φ c δ y t
      calc S.card + c ≤ t * c + c := Nat.add_le_add_right h1 c
        _ = (t + 1) * c := by ring
        _ ≤ T * c := Nat.mul_le_mul_right c (Nat.succ_le_of_lt ht)
        _ ≤ d := hTc
    refine Or.inr ⟨lt_of_not_ge hle, hcard, chooseBsrBlock Φ c S r hcard,
      chooseBsrBlock_isBsrGreedyBlock Φ c S r hcard, ?_⟩
    rw [gompSupportWithTol_succ]; simp [S, r, hle, hcard]

/-- Canonical executable noiseless gOMP support sequence ($\delta = 0$). -/
noncomputable def gompSupport {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) : Finset (Fin d) := gompSupportWithTol Φ c 0 y t

/-- Definitional formula for `gompSupport`. -/
theorem gompSupport_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    gompSupport Φ c y t = gompSupportWithTol Φ c 0 y t := by rfl

/-- Whenever $T \cdot c \le d$, `gompSupport` satisfies `IsGompSupportTrace`. -/
theorem gompSupport_isGompSupportTrace {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) {T : ℕ} (hTc : T * c ≤ d) :
    IsGompSupportTrace Φ c y T (gompSupport Φ c y) :=
  (gompSupportWithTol_isGompThresholdTrace Φ c 0 y hTc).to_isGompSupportTrace

/-- Canonical gOMP output estimate after $\kappa$ iterations with stopping threshold $\delta$. -/
noncomputable def gompRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  bsrEstimate Φ (gompSupportWithTol Φ c δ y κ) y

/-- Definitional formula for `gompRun`. -/
theorem gompRun_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) :
    gompRun Φ c δ κ y = bsrEstimate Φ (gompSupportWithTol Φ c δ y κ) y := by rfl

/-- Canonical executable OMP support sequence ($c = 1, \delta = 0$). -/
noncomputable def ompSupport {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) : Finset (Fin d) := gompSupport Φ 1 y t

/-- Definitional formula for `ompSupport`. -/
theorem ompSupport_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin N))
    (t : ℕ) : ompSupport Φ y t = gompSupport Φ 1 y t := by rfl

/-- Whenever $T \le d$, `ompSupport` satisfies `IsOmpSupportTrace`. -/
theorem ompSupport_isOmpSupportTrace {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {T : ℕ} (hTd : T ≤ d) :
    IsOmpSupportTrace Φ y T (ompSupport Φ y) :=
  (isGompSupportTrace_one_iff_isOmpSupportTrace Φ y T _).mp
    (gompSupport_isGompSupportTrace Φ 1 y (by simpa using hTd))

/-- Canonical OMP output estimate after $\kappa$ iterations ($\delta = 0$). -/
noncomputable def ompRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  bsrEstimate Φ (ompSupport Φ y κ) y

/-- Definitional formula for `ompRun`. -/
theorem ompRun_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : ompRun Φ κ y = bsrEstimate Φ (ompSupport Φ y κ) y := by rfl

/-! ### Section 2: Repaired OMP-SR and Unconditional Equivalence to OMP -/

/-- Orthogonalized successive-regression direction $\boldsymbol{z}_t = \boldsymbol{a}_t -
\sum_{l < t} \gamma_{l, t} \boldsymbol{z}_l$ at step $t$ of repaired `OMP-SR`. -/
noncomputable def ompSrDir {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d) :
    ℕ → EuclideanSpace ℝ (Fin N)
  | t => Φ.colEuclidean (j t) - ∑ l : Fin t,
      (⟪ompSrDir Φ j l.1, Φ.colEuclidean (j t)⟫_ℝ /
        ⟪ompSrDir Φ j l.1, ompSrDir Φ j l.1⟫_ℝ) • ompSrDir Φ j l.1
termination_by t => t
decreasing_by exact l.2

/-- Univariate regression coefficient $\gamma_{l, t}$ in repaired `OMP-SR`. -/
noncomputable def ompSrGamma {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (l t : ℕ) : ℝ :=
  ⟪ompSrDir Φ j l, Φ.colEuclidean (j t)⟫_ℝ / ⟪ompSrDir Φ j l, ompSrDir Φ j l⟫_ℝ

/-- Definitional formula for `ompSrGamma`. -/
theorem ompSrGamma_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d) (l t : ℕ) :
    ompSrGamma Φ j l t =
      ⟪ompSrDir Φ j l, Φ.colEuclidean (j t)⟫_ℝ / ⟪ompSrDir Φ j l, ompSrDir Φ j l⟫_ℝ := by rfl

/-- Recursive range-sum formula for `ompSrDir`. -/
theorem ompSrDir_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d) (t : ℕ) :
    ompSrDir Φ j t =
      Φ.colEuclidean (j t) - ∑ l ∈ Finset.range t, ompSrGamma Φ j l t • ompSrDir Φ j l := by
  conv_lhs => rw [ompSrDir]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ (⟪ompSrDir Φ j l, Φ.colEuclidean (j t)⟫_ℝ /
    ⟪ompSrDir Φ j l, ompSrDir Φ j l⟫_ℝ) • ompSrDir Φ j l)]
  rfl

/-- At $t = 0$, $\boldsymbol{z}_0 = \boldsymbol{\varphi}_{j_0}$. -/
@[simp]
theorem ompSrDir_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d) :
    ompSrDir Φ j 0 = Φ.colEuclidean (j 0) := by rw [ompSrDir_eq]; simp

/-- Unconditional decomposition $\boldsymbol{\varphi}_{j_t} = \boldsymbol{z}_t +
\sum_{l < t} \gamma_{l, t} \boldsymbol{z}_l$. -/
theorem colEuclidean_eq_ompSrDir_add_sum {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) (t : ℕ) :
    Φ.colEuclidean (j t) =
      ompSrDir Φ j t + ∑ l ∈ Finset.range t, ompSrGamma Φ j l t • ompSrDir Φ j l := by
  rw [ompSrDir_eq]; abel

/-- Unconditional pairwise orthogonality $\langle \boldsymbol{z}_l, \boldsymbol{z}_m \rangle = 0$
for all $l < m$ in repaired `OMP-SR`. -/
theorem inner_ompSrDir_eq_zero_of_lt {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d) :
    ∀ {l m : ℕ}, l < m → ⟪ompSrDir Φ j l, ompSrDir Φ j m⟫_ℝ = 0 := by
  intro l m hlm
  induction m using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    rw [ompSrDir_eq Φ j m, inner_sub_right, inner_sum]
    have hsingle : ∑ q ∈ Finset.range m,
        ⟪ompSrDir Φ j l, ompSrGamma Φ j q m • ompSrDir Φ j q⟫_ℝ =
        ompSrGamma Φ j l m * ⟪ompSrDir Φ j l, ompSrDir Φ j l⟫_ℝ := by
      rw [Finset.sum_eq_single l]
      · rw [real_inner_smul_right]
      · intro q hqm hql; rw [real_inner_smul_right]
        rcases lt_trichotomy l q with hlq | rfl | hql'
        · rw [ih q (Finset.mem_range.mp hqm) hlq, mul_zero]
        · exact absurd rfl hql
        · rw [real_inner_comm, ih l hlm hql', mul_zero]
      · intro hl_not; exact absurd (Finset.mem_range.mpr hlm) hl_not
    rw [hsingle, ompSrGamma_def]
    by_cases hz : ompSrDir Φ j l = 0
    · simp [hz]
    · rw [div_mul_cancel₀ _ (inner_self_eq_zero.not.mpr hz), sub_self]

/-- Symmetric pairwise orthogonality $\langle \boldsymbol{z}_l, \boldsymbol{z}_m \rangle = 0$ for
all $l \ne m$. -/
theorem inner_ompSrDir_eq_zero_of_ne {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    {l m : ℕ} (hne : l ≠ m) : ⟪ompSrDir Φ j l, ompSrDir Φ j m⟫_ℝ = 0 := by
  rcases lt_trichotomy l m with hlt | rfl | hgt
  · exact inner_ompSrDir_eq_zero_of_lt Φ j hlt
  · exact absurd rfl hne
  · rw [real_inner_comm]; exact inner_ompSrDir_eq_zero_of_lt Φ j hgt

/-- Direct regression coefficient $\beta_l = \langle \boldsymbol{z}_l, \boldsymbol{y} \rangle /
\langle \boldsymbol{z}_l, \boldsymbol{z}_l \rangle$ in repaired `OMP-SR`. -/
noncomputable def ompSrBeta {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (l : ℕ) : ℝ :=
  ⟪ompSrDir Φ j l, y⟫_ℝ / ⟪ompSrDir Φ j l, ompSrDir Φ j l⟫_ℝ

/-- Definitional formula for `ompSrBeta`. -/
theorem ompSrBeta_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (l : ℕ) :
    ompSrBeta Φ j y l = ⟪ompSrDir Φ j l, y⟫_ℝ / ⟪ompSrDir Φ j l, ompSrDir Φ j l⟫_ℝ := by rfl

/-- Backtracking coefficient $b_l^{(t)}$ after $t$ selected atoms in repaired `OMP-SR`. -/
noncomputable def ompSrCoeff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) : ℕ → ℝ
  | l => if _ : l < t then ompSrBeta Φ j y l -
      ∑ k : Fin (t - (l + 1)),
        ompSrCoeff Φ j y t (l + 1 + k.1) * ompSrGamma Φ j l (l + 1 + k.1) else 0
termination_by l => t - l
decreasing_by omega

/-- Explicit backtracking formula for `ompSrCoeff` when $l < t$. -/
theorem ompSrCoeff_of_lt {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) {t l : ℕ} (hl : l < t) :
    ompSrCoeff Φ j y t l = ompSrBeta Φ j y l -
      ∑ k ∈ Finset.Ico (l + 1) t, ompSrCoeff Φ j y t k * ompSrGamma Φ j l k := by
  conv_lhs => rw [ompSrCoeff]
  rw [dite_eq_left hl, Fin.sum_univ_eq_sum_range
    (fun k ↦ ompSrCoeff Φ j y t (l + 1 + k) * ompSrGamma Φ j l (l + 1 + k))]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ l + 1 + k) ?_ (fun _ _ _ _ h ↦ by omega) ?_ fun _ _ ↦ rfl
  · intro k hk; rw [Finset.mem_Ico]; have hk' := Finset.mem_range.mp hk; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨k - (l + 1), Finset.mem_range.mpr (by omega), by omega⟩

/-- Outside $\{0, \dots, t - 1\}$, `ompSrCoeff` vanishes. -/
@[simp]
theorem ompSrCoeff_of_le {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) {t l : ℕ} (hl : t ≤ l) :
    ompSrCoeff Φ j y t l = 0 := by rw [ompSrCoeff, dite_eq_right (not_lt_of_ge hl)]

/-- At the newest selected index $l = t$ after $t + 1$ steps, $b_t^{(t + 1)} = \beta_t$. -/
@[simp]
theorem ompSrCoeff_last {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ompSrCoeff Φ j y (t + 1) t = ompSrBeta Φ j y t := by
  rw [ompSrCoeff_of_lt Φ j y (Nat.lt_succ_self t)]; simp

private lemma sum_range_sum_range_swap {M : Type*} [AddCommMonoid M] (t : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range t, ∑ l ∈ Finset.range k, f l k) =
      ∑ l ∈ Finset.range t, ∑ k ∈ Finset.Ico (l + 1) t, f l k := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hlast : Finset.Ico (m + 1) (m + 1) = ∅ := by simp
    rw [hlast, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l hl ↦
      (Finset.sum_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hl)) (f l)).symm

/-- Unconditional algebraic telescoping identity for repaired `OMP-SR`:
$\sum_{k < t} b_k^{(t)} \boldsymbol{\varphi}_{j_k} = \sum_{l < t} \beta_l \boldsymbol{z}_l$. -/
theorem sum_ompSrCoeff_smul_colEuclidean_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ∑ k ∈ Finset.range t, ompSrCoeff Φ j y t k • Φ.colEuclidean (j k) =
      ∑ l ∈ Finset.range t, ompSrBeta Φ j y l • ompSrDir Φ j l := by
  calc
    ∑ k ∈ Finset.range t, ompSrCoeff Φ j y t k • Φ.colEuclidean (j k)
      = ∑ k ∈ Finset.range t, (ompSrCoeff Φ j y t k • ompSrDir Φ j k +
          ∑ l ∈ Finset.range k,
            (ompSrCoeff Φ j y t k * ompSrGamma Φ j l k) • ompSrDir Φ j l) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [colEuclidean_eq_ompSrDir_add_sum, smul_add, Finset.smul_sum]; simp only [mul_smul]
    _ = ∑ l ∈ Finset.range t,
          (ompSrCoeff Φ j y t l +
            ∑ k ∈ Finset.Ico (l + 1) t, ompSrCoeff Φ j y t k * ompSrGamma Φ j l k) •
              ompSrDir Φ j l := by
          rw [Finset.sum_add_distrib, sum_range_sum_range_swap, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_smul, add_smul]
    _ = ∑ l ∈ Finset.range t, ompSrBeta Φ j y l • ompSrDir Φ j l :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [ompSrCoeff_of_lt Φ j y (Finset.mem_range.mp hl), sub_add_cancel]

/-- Residual $\boldsymbol{r}^t$ of repaired `OMP-SR` after $t$ steps. -/
noncomputable def ompSrResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  y - ∑ l ∈ Finset.range t, ompSrCoeff Φ j y t l • Φ.colEuclidean (j l)

/-- Definitional formula for `ompSrResidual`. -/
theorem ompSrResidual_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ompSrResidual Φ j y t =
      y - ∑ l ∈ Finset.range t, ompSrCoeff Φ j y t l • Φ.colEuclidean (j l) := by rfl

/-- At $t = 0$, the `OMP-SR` residual equals $\boldsymbol{y}$. -/
@[simp]
theorem ompSrResidual_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) : ompSrResidual Φ j y 0 = y := by simp [ompSrResidual_def]

/-- Orthogonal-direction expansion $\boldsymbol{r}^t = \boldsymbol{y} -
\sum_{l < t} \beta_l \boldsymbol{z}_l$ for `ompSrResidual`. -/
theorem ompSrResidual_eq_sub_sum_ompSrBeta {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ompSrResidual Φ j y t = y - ∑ l ∈ Finset.range t, ompSrBeta Φ j y l • ompSrDir Φ j l := by
  rw [ompSrResidual_def, sum_ompSrCoeff_smul_colEuclidean_eq]

/-- Reconstructed sparse vector $\hat{\boldsymbol{x}}^t \in \mathbb{R}^d$ of repaired `OMP-SR`. -/
noncomputable def ompSrEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    ∑ l ∈ (Finset.range t).filter (fun l ↦ j l = i), ompSrCoeff Φ j y t l

/-- Definitional formula for `ompSrEstimate`. -/
theorem ompSrEstimate_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ompSrEstimate Φ j y t = WithLp.toLp 2 fun i ↦
      ∑ l ∈ (Finset.range t).filter (fun l ↦ j l = i), ompSrCoeff Φ j y t l := by rfl

/-- Coordinate evaluation of `ompSrEstimate` when $j_0, \dots, j_{t - 1}$ are distinct. -/
theorem ompSrEstimate_apply_of_injOn {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) {t m : ℕ} (hm : m < t)
    (hinj : Set.InjOn j (Finset.range t : Set ℕ)) :
    ompSrEstimate Φ j y t (j m) = ompSrCoeff Φ j y t m := by
  change ∑ l ∈ (Finset.range t).filter (fun l ↦ j l = j m), ompSrCoeff Φ j y t l = _
  rw [Finset.sum_eq_single m]
  · intro l hl hlm
    rcases Finset.mem_filter.mp hl with ⟨hlt, hjeq⟩
    exact absurd (hinj (Finset.mem_coe.mpr hlt) (Finset.mem_coe.mpr (Finset.mem_range.mpr hm))
      hjeq) hlm
  · intro hm_not
    have hmem : m ∈ (Finset.range t).filter (fun l ↦ j l = j m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, rfl⟩
    exact absurd hmem hm_not

/-- Outside the selected index set $\{j_0, \dots, j_{t - 1}\}$, `ompSrEstimate` vanishes. -/
theorem ompSrEstimate_apply_of_notMem {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) {i : Fin d} (hi : i ∉ (Finset.range t).image j) :
    ompSrEstimate Φ j y t i = 0 := by
  change ∑ l ∈ (Finset.range t).filter (fun l ↦ j l = i), ompSrCoeff Φ j y t l = 0
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rcases Finset.mem_filter.mp hl with ⟨hlt, rfl⟩
  exact absurd (Finset.mem_image_of_mem j hlt) hi

/-- Support inclusion `signalSupport (ompSrEstimate Φ j y t) ⊆ (Finset.range t).image j`. -/
theorem signalSupport_ompSrEstimate_subset {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    signalSupport (ompSrEstimate Φ j y t) ⊆ (Finset.range t).image j := by
  intro i hi; by_contra hnot
  exact (mem_signalSupport_iff.mp hi) (ompSrEstimate_apply_of_notMem Φ j y t hnot)

/-- Applying $\Phi$ to `ompSrEstimate` reproduces $\sum_{l < t} b_l^{(t)}
\boldsymbol{\varphi}_{j_l}$. -/
theorem toEuclideanLin_ompSrEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    Φ.toEuclideanLin (ompSrEstimate Φ j y t) =
      ∑ l ∈ Finset.range t, ompSrCoeff Φ j y t l • Φ.colEuclidean (j l) := by
  rw [toEuclideanLin_eq_sum_smul_colEuclidean]
  rw [← Finset.sum_fiberwise_of_maps_to (g := j) (s := Finset.range t) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) (fun l ↦ ompSrCoeff Φ j y t l • Φ.colEuclidean (j l))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ompSrEstimate_def]
  change (∑ l ∈ (Finset.range t).filter (fun l ↦ j l = i), ompSrCoeff Φ j y t l) •
    Φ.colEuclidean i = _
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]

/-- `ompSrResidual` equals $\boldsymbol{y} - \Phi \hat{\boldsymbol{x}}^t$ unconditionally. -/
theorem ompSrResidual_eq_sub_toEuclideanLin {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ompSrResidual Φ j y t = y - Φ.toEuclideanLin (ompSrEstimate Φ j y t) := by
  rw [ompSrResidual_def, toEuclideanLin_ompSrEstimate]

/-- Unconditional orthogonality $\langle \boldsymbol{z}_l, \boldsymbol{r}^t \rangle = 0$ for all
$l < t$ in repaired `OMP-SR`. -/
theorem inner_ompSrDir_ompSrResidual_eq_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) (y : EuclideanSpace ℝ (Fin N)) {t l : ℕ} (hl : l < t) :
    ⟪ompSrDir Φ j l, ompSrResidual Φ j y t⟫_ℝ = 0 := by
  rw [ompSrResidual_eq_sub_sum_ompSrBeta, inner_sub_right, inner_sum]
  have hsingle : ∑ q ∈ Finset.range t,
      ⟪ompSrDir Φ j l, ompSrBeta Φ j y q • ompSrDir Φ j q⟫_ℝ =
      ompSrBeta Φ j y l * ⟪ompSrDir Φ j l, ompSrDir Φ j l⟫_ℝ := by
    rw [Finset.sum_eq_single l]
    · rw [real_inner_smul_right]
    · intro q _ hql
      rw [real_inner_smul_right, inner_ompSrDir_eq_zero_of_ne Φ j hql.symm, mul_zero]
    · intro hl_not; exact absurd (Finset.mem_range.mpr hl) hl_not
  rw [hsingle, ompSrBeta_def]
  by_cases hz : ompSrDir Φ j l = 0
  · simp [hz]
  · rw [div_mul_cancel₀ _ (inner_self_eq_zero.not.mpr hz), sub_self]

/-- Unconditional orthogonality $\langle \boldsymbol{\varphi}_{j_m}, \boldsymbol{r}^t \rangle = 0$
for all $m < t$ in repaired `OMP-SR`. -/
theorem inner_colEuclidean_ompSrResidual_eq_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) (y : EuclideanSpace ℝ (Fin N)) {t m : ℕ} (hm : m < t) :
    ⟪Φ.colEuclidean (j m), ompSrResidual Φ j y t⟫_ℝ = 0 := by
  rw [colEuclidean_eq_ompSrDir_add_sum, inner_add_left,
    inner_ompSrDir_ompSrResidual_eq_zero Φ j y hm, zero_add, sum_inner]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [real_inner_smul_left,
    inner_ompSrDir_ompSrResidual_eq_zero Φ j y ((Finset.mem_range.mp hl).trans hm), mul_zero]

/-- Exact unconditional residual equivalence between repaired `OMP-SR` and `OMP`. -/
theorem ompSrResidual_eq_bsrResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ompSrResidual Φ j y t = bsrResidual Φ ((Finset.range t).image j) y := by
  refine eq_bsrResidual_of_sub_and_orth ⟨restrictTo _ (ompSrEstimate Φ j y t), ?_⟩ fun i hi ↦ ?_
  · rw [← toEuclideanLin_piLpExtendByZero,
      piLpExtendByZero_restrictTo_of_subset (signalSupport_ompSrEstimate_subset Φ j y t),
      ← ompSrResidual_eq_sub_toEuclideanLin]
  · rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
    exact inner_colEuclidean_ompSrResidual_eq_zero Φ j y (Finset.mem_range.mp hm)

/-- Exact coefficient equivalence between repaired `OMP-SR` and `OMP` under full column rank. -/
theorem ompSrEstimate_eq_bsrEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ)
    (hinj : Function.Injective (submatrixCols Φ ((Finset.range t).image j)).mulVec) :
    ompSrEstimate Φ j y t = bsrEstimate Φ ((Finset.range t).image j) y :=
  eq_bsrEstimate_of_mulVec_injective hinj (signalSupport_ompSrEstimate_subset Φ j y t)
    ((ompSrResidual_eq_sub_toEuclideanLin Φ j y t).symm.trans
      (ompSrResidual_eq_bsrResidual Φ j y t))

private noncomputable def ompSrStepAtoms {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (hd : 0 < d) : ℕ → ℕ → Fin d
  | 0 => fun _ ↦ ⟨0, hd⟩
  | t + 1 =>
    let prev := ompSrStepAtoms Φ y hd t
    let Γ := (Finset.range t).image prev
    let r := ompSrResidual Φ prev y t
    Function.update prev t (if h : Γ.card < d then chooseOmpAtom Φ Γ r h else ⟨0, hd⟩)

private lemma ompSrStepAtoms_eq_of_lt {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (hd : 0 < d) :
    ∀ {t m : ℕ}, m < t → ompSrStepAtoms Φ y hd t m = ompSrStepAtoms Φ y hd (m + 1) m := by
  intro t; induction t with
  | zero => intro _ hm; exact absurd hm (Nat.not_lt_zero _)
  | succ k ih =>
    intro m hm; rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · change Function.update (ompSrStepAtoms Φ y hd k) k _ m = _
      rw [Function.update_of_ne (ne_of_lt hlt)]; exact ih hlt
    · rfl

/-- Closed-loop greedy atom sequence selected by repaired `OMP-SR` using `chooseOmpAtom`. -/
noncomputable def ompSrAtomSeq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (hd : 0 < d) (m : ℕ) : Fin d :=
  ompSrStepAtoms Φ y hd (m + 1) m

/-- Step equation for `ompSrAtomSeq` in terms of `OMP-SR`'s own `ompSrResidual`. -/
theorem ompSrAtomSeq_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin N))
    (hd : 0 < d) (t : ℕ) :
    ompSrAtomSeq Φ y hd t =
      let Γ := (Finset.range t).image (ompSrAtomSeq Φ y hd)
      let r := ompSrResidual Φ (ompSrAtomSeq Φ y hd) y t
      if h : Γ.card < d then chooseOmpAtom Φ Γ r h else ⟨0, hd⟩ := by
  have himg : (Finset.range t).image (ompSrStepAtoms Φ y hd t) =
      (Finset.range t).image (ompSrAtomSeq Φ y hd) :=
    Finset.image_congr fun m hm ↦ ompSrStepAtoms_eq_of_lt Φ y hd (Finset.mem_range.mp hm)
  have hres : ompSrResidual Φ (ompSrStepAtoms Φ y hd t) y t =
      ompSrResidual Φ (ompSrAtomSeq Φ y hd) y t := by
    rw [ompSrResidual_eq_bsrResidual, ompSrResidual_eq_bsrResidual, himg]
  change Function.update (ompSrStepAtoms Φ y hd t) t _ t = _
  rw [Function.update_self]; simp only [himg, hres]

/-- Fixed-step `OMP` support sequence without early halting (`t = 1 .. κ` loop). -/
noncomputable def ompFixedSupport {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℕ → Finset (Fin d)
  | 0 => ∅
  | t + 1 =>
    let S := ompFixedSupport Φ y t
    let r := bsrResidual Φ S y
    if h : S.card < d then insert (chooseOmpAtom Φ S r h) S else S

/-- Step equation for `ompFixedSupport`. -/
theorem ompFixedSupport_succ {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ompFixedSupport Φ y (t + 1) =
      let S := ompFixedSupport Φ y t
      let r := bsrResidual Φ S y
      if h : S.card < d then insert (chooseOmpAtom Φ S r h) S else S := by rfl

/-- At $t = 0$, `ompFixedSupport` is empty. -/
@[simp]
theorem ompFixedSupport_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ompFixedSupport Φ y 0 = ∅ := by rfl

/-- Cardinality bound `(ompFixedSupport Φ y t).card ≤ t`. -/
theorem card_ompFixedSupport_le {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) : (ompFixedSupport Φ y t).card ≤ t := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [ompFixedSupport_succ]; dsimp only; split_ifs
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
    · exact ih.trans (Nat.le_succ m)

/-- Multi-step closed-loop support and residual equivalence between repaired `OMP-SR` and
`OMP`. -/
theorem ompSrAtomSeq_support_and_residual_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (hd : 0 < d) (t : ℕ) :
    (Finset.range t).image (ompSrAtomSeq Φ y hd) = ompFixedSupport Φ y t ∧
      ompSrResidual Φ (ompSrAtomSeq Φ y hd) y t = bsrResidual Φ (ompFixedSupport Φ y t) y := by
  have hsup : (Finset.range t).image (ompSrAtomSeq Φ y hd) = ompFixedSupport Φ y t := by
    induction t with
    | zero => rfl
    | succ m ih =>
      have hrng : Finset.range (m + 1) = insert m (Finset.range m) := by ext k; simp; omega
      rw [hrng, Finset.image_insert, ompFixedSupport_succ, ompSrAtomSeq_eq]; dsimp only
      have hres : ompSrResidual Φ (ompSrAtomSeq Φ y hd) y m =
          bsrResidual Φ (ompFixedSupport Φ y m) y := by rw [ompSrResidual_eq_bsrResidual, ih]
      simp only [ih, hres]
      split_ifs with hlt
      · rfl
      · have hcard_eq : (ompFixedSupport Φ y m).card = Fintype.card (Fin d) := by
          have hle := Finset.card_le_univ (ompFixedSupport Φ y m)
          rw [Fintype.card_fin] at hle ⊢
          exact le_antisymm hle (not_lt.mp hlt)
        have hfull : ompFixedSupport Φ y m = Finset.univ := Finset.eq_univ_of_card _ hcard_eq
        rw [hfull, Finset.insert_eq_of_mem (Finset.mem_univ _)]
  exact ⟨hsup, (ompSrResidual_eq_bsrResidual Φ _ y t).trans (by rw [hsup])⟩

/-- Closed-loop repaired `OMP-SR` runner returning the reconstructed vector after $\kappa$
iterations. -/
noncomputable def ompSrRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  if hd : 0 < d then ompSrEstimate Φ (ompSrAtomSeq Φ y hd) y κ else 0

/-- Definitional formula for `ompSrRun`. -/
theorem ompSrRun_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) :
    ompSrRun Φ κ y =
      if hd : 0 < d then ompSrEstimate Φ (ompSrAtomSeq Φ y hd) y κ else 0 := by rfl

/-- Multi-step closed-loop output equivalence between repaired `OMP-SR` and `OMP`: under full
column rank of $\Phi_{J^\kappa}$, `ompSrRun Φ κ y` equals both `bsrEstimate` on `ompFixedSupport`
and halting `ompRun Φ κ y`. -/
theorem ompSrRun_eq_bsrEstimate_and_ompRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N))
    (hinj : Function.Injective (submatrixCols Φ (ompFixedSupport Φ y κ)).mulVec) :
    ompSrRun Φ κ y = bsrEstimate Φ (ompFixedSupport Φ y κ) y ∧
      ompSrRun Φ κ y = ompRun Φ κ y := by
  have hfirst : ompSrRun Φ κ y = bsrEstimate Φ (ompFixedSupport Φ y κ) y := by
    rw [ompSrRun_def]; split_ifs with hd
    · obtain ⟨hsup, _⟩ := ompSrAtomSeq_support_and_residual_eq Φ y hd κ
      rw [ompSrEstimate_eq_bsrEstimate Φ _ y κ (hsup ▸ hinj), hsup]
    · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd; subst hd0; ext i; exact Fin.elim0 i
  refine ⟨hfirst, hfirst.trans ?_⟩; rw [ompRun_def]
  have hrel : ∀ t : ℕ, (ompSupport Φ y t = ompFixedSupport Φ y t) ∨
      (ompSupport Φ y t ⊆ ompFixedSupport Φ y t ∧ bsrResidual Φ (ompSupport Φ y t) y = 0) := by
    intro t; induction t with
    | zero => exact Or.inl rfl
    | succ m ih =>
      have hstep : ompSupport Φ y (m + 1) =
          let S := ompSupport Φ y m
          let r := bsrResidual Φ S y
          if ‖r‖ ≤ 0 then S
          else if h : S.card + 1 ≤ d then S ∪ chooseBsrBlock Φ 1 S r h else S := by
        rw [ompSupport_def, gompSupport_def, gompSupportWithTol_succ, ← gompSupport_def,
          ← ompSupport_def]
      rcases ih with heq | ⟨hsub, hzero⟩
      · by_cases hr0 : bsrResidual Φ (ompFixedSupport Φ y m) y = 0
        · refine Or.inr ⟨?_, by rw [hstep]; simp [heq, hr0]⟩
          rw [hstep, ompFixedSupport_succ]; simp only [heq, hr0, norm_zero, le_rfl, ↓reduceIte]
          split_ifs <;> simp [Finset.subset_insert]
        · refine Or.inl ?_
          have hnr : ¬ ‖bsrResidual Φ (ompFixedSupport Φ y m) y‖ ≤ 0 := by
            rw [norm_le_zero_iff]; exact hr0
          rw [hstep, ompFixedSupport_succ]; simp only [heq, hnr, ↓reduceIte]
          by_cases hlt : (ompFixedSupport Φ y m).card < d
          · have hle : (ompFixedSupport Φ y m).card + 1 ≤ d := hlt
            rw [dite_eq_left hle, dite_eq_left hlt, chooseBsrBlock_one_eq_singleton,
              Finset.union_comm, Finset.singleton_union]
          · have hnotle : ¬ (ompFixedSupport Φ y m).card + 1 ≤ d := hlt
            rw [dite_eq_right hnotle, dite_eq_right hlt]
      · have hstay : ompSupport Φ y (m + 1) = ompSupport Φ y m := by rw [hstep]; simp [hzero]
        refine Or.inr ⟨hstay ▸ hsub.trans ?_, hstay ▸ hzero⟩
        rw [ompFixedSupport_succ]; dsimp only; split_ifs <;> simp [Finset.subset_insert]
  rcases hrel κ with heq | ⟨hsub, hzero⟩
  · rw [heq]
  · symm
    refine eq_bsrEstimate_of_mulVec_injective hinj
      ((signalSupport_piLpExtendByZero_subset _ _).trans hsub) ?_
    have hnorm := norm_bsrResidual_antitone Φ hsub y
    rw [hzero, norm_zero] at hnorm
    rw [← bsrResidual_eq_sub_toEuclideanLin_bsrEstimate, hzero, norm_le_zero_iff.mp hnorm]

end Papers.arxiv_2404_00146
