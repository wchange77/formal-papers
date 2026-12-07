module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiqi Liu, Xiaojing Shen, Zhiguo Wang,
   Fanqin Meng, Junfeng Wang, Pramod, Varshney, "Randomized Multiple Model Multiple Hypothesis
   Tracking", arXiv:2105.01379 (v1), https://arxiv.org/abs/2105.01379. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01379.DataAssociation
public import Papers.arxiv_2105_01379.RandomCoeffKalman
public import Papers.arxiv_2105_01379.MultiTargetTracking

/-!
# End-to-End Wiring of Proposition 3 into Corollary 1 and Appendix D

This module closes the end-to-end mathematical pipeline from `DataAssociation` and
`RandomCoeffKalman` to `MultiTargetTracking` for Corollary 1 (``, Section 3.4) and
Appendix D (``) of *Randomized Multiple Model Multiple Hypothesis Tracking*
(`arXiv:2105.01379v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2105_01379.pinv_reindex`: Moore–Penrose pseudoinverse compatibility with
  equivalence reindexing.
- `Papers.arxiv_2105_01379.measAssocProbOption`,
  `Papers.arxiv_2105_01379.modelAssocProbConfirmed`: first-scan confirmed-target marginal
  association probability bridges from `HypothesisMap` to `MultiTargetTracking`.
- `Papers.arxiv_2105_01379.sharedSubPh`,
  `Papers.arxiv_2105_01379.reindex_meanStackedMeasMatrix_eq_partitioned`,
  `Papers.arxiv_2105_01379.reindex_multiTargetEffectiveMeasCov_eq_fromBlocks`,
  `Papers.arxiv_2105_01379.reindex_rcmkfPredCov_multiTarget_eq_fromBlocks`,
  `Papers.arxiv_2105_01379.corollary_1_partially_shared`: partially-shared measurement and
  covariance block decompositions deriving Appendix D (``) directly from `Ph` and
  `Pf`.
- `Papers.arxiv_2105_01379.corollary_1_of_proposition_3`,
  `Papers.arxiv_2105_01379.corollary_1_of_proposition_3_strict`,
  `Papers.arxiv_2105_01379.corollary_1_concrete_two_target_witness`: end-to-end wiring from
  Proposition 3 to unshared Corollary 1 decoupling (with strict LP-uniqueness and concrete
  two-target 4D CV/CT benchmark witness).

## Source correspondence

- Section 3.4 (``, Proposition 3 ``), Sections 3.2–3.3
  (``, ``), and Appendix D (``).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_01379

open Matrix BigOperators

/-! ### Part 1: Reindexing Equivalences and `Matrix.pinv` Compatibility -/

section ReindexPinv

private theorem reindex_mul {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).reindex e₁ e₃ = A.reindex e₁ e₂ * B.reindex e₂ e₃ := by
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv A B e₁.symm e₂.symm e₃.symm).symm

private theorem reindex_one {α α' : Type*} [DecidableEq α] [DecidableEq α'] (e : α ≃ α') :
    (1 : Matrix α α ℝ).reindex e e = 1 := by
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

private theorem reindex_sum {ι α β α' β' : Type*} (e₁ : α ≃ α') (e₂ : β ≃ β')
    (s : Finset ι) (f : ι → Matrix α β ℝ) :
    (∑ i ∈ s, f i).reindex e₁ e₂ = ∑ i ∈ s, (f i).reindex e₁ e₂ := by
  ext a b; simp [Matrix.reindex_apply, Matrix.sum_apply]

/-- The Moore–Penrose pseudoinverse commutes with row/column equivalence reindexing. -/
theorem pinv_reindex {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (e₁ : α ≃ γ) (e₂ : β ≃ δ) (A : Matrix α β ℝ) :
    (A.reindex e₁ e₂).pinv = A.pinv.reindex e₂ e₁ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have h1 : A.reindex e₁ e₂ * A.pinv.reindex e₂ e₁ = (A * A.pinv).reindex e₁ e₁ :=
    (reindex_mul e₁ e₂ e₁ A A.pinv).symm
  have h2 : A.pinv.reindex e₂ e₁ * A.reindex e₁ e₂ = (A.pinv * A).reindex e₂ e₂ :=
    (reindex_mul e₂ e₁ e₂ A.pinv A).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, ← reindex_mul e₁ e₁ e₂ (A * A.pinv) A, Matrix.mul_pinv_mul_self]
  · rw [h2, ← reindex_mul e₂ e₂ e₁ (A.pinv * A) A.pinv, Matrix.pinv_mul_self_mul_pinv]
  · rw [h1]; exact (Matrix.isHermitian_mul_pinv A).reindex e₁
  · rw [h2]; exact (Matrix.isHermitian_pinv_mul A).reindex e₂

end ReindexPinv

/-! ### Part 2: Bridge from `DataAssociation` (`HypothesisMap`) to `MultiTargetTracking` -/

section AssociationBridge

/-- First-scan `Option`-indexed target-measurement probability `Ph` induced by `ρ`. -/
def measAssocProbOption {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    (ρ : HypothesisMap T (N + 1) S R) (τ : Fin T) : Option (Fin (R 0)) → ℝ
  | none => measAssocProb ρ τ.succ 0
  | some r₁ => measAssocProb ρ τ.succ r₁.succ

/-- Definitional expansion of `measAssocProbOption`. -/
theorem measAssocProbOption_def {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    (ρ : HypothesisMap T (N + 1) S R) (τ : Fin T) :
    measAssocProbOption ρ τ = fun rOpt ↦ match rOpt with
      | none => measAssocProb ρ τ.succ 0
      | some r₁ => measAssocProb ρ τ.succ r₁.succ := by
  funext rOpt; cases rOpt <;> unfold measAssocProbOption <;> rfl

/-- Evaluation of `measAssocProbOption` at `none` (dummy measurement `0`). -/
@[simp] theorem measAssocProbOption_none {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    (ρ : HypothesisMap T (N + 1) S R) (τ : Fin T) :
    measAssocProbOption ρ τ none = measAssocProb ρ τ.succ 0 := by
  unfold measAssocProbOption; rfl

/-- Evaluation of `measAssocProbOption` at `some r₁` (valid measurement `r₁.succ`). -/
@[simp] theorem measAssocProbOption_some {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    (ρ : HypothesisMap T (N + 1) S R) (τ : Fin T) (r₁ : Fin (R 0)) :
    measAssocProbOption ρ τ (some r₁) = measAssocProb ρ τ.succ r₁.succ := by
  unfold measAssocProbOption; rfl

/-- First-scan confirmed-target dynamic model probability `Pf` induced by `ρ`. -/
def modelAssocProbConfirmed {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    (ρ : HypothesisMap T (N + 1) S R) (τ : Fin T) (s₁ : Fin (S 0)) : ℝ :=
  modelAssocProb ρ τ.succ s₁

/-- Definitional expansion of `modelAssocProbConfirmed`. -/
theorem modelAssocProbConfirmed_def {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    (ρ : HypothesisMap T (N + 1) S R) (τ : Fin T) :
    modelAssocProbConfirmed ρ τ = fun s₁ ↦ modelAssocProb ρ τ.succ s₁ := by
  unfold modelAssocProbConfirmed; rfl

/-- Entrywise evaluation of `modelAssocProbConfirmed`. -/
@[simp] theorem modelAssocProbConfirmed_apply {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    (ρ : HypothesisMap T (N + 1) S R) (τ : Fin T) (s₁ : Fin (S 0)) :
    modelAssocProbConfirmed ρ τ s₁ = modelAssocProb ρ τ.succ s₁ := by
  unfold modelAssocProbConfirmed; rfl

/-- Under an LP-feasible assignment putting probability `1` on `(s₀, r₀)` for confirmed target
`τ`, `measAssocProbOption ρ τ` is the Kronecker indicator of `r₀ 0`. -/
theorem measAssocProbOption_of_eq_one {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    {ρ : HypothesisMap T (N + 1) S R} (hlp : IsLPFeasible ρ) (τ : Fin T)
    (s₀ : ModelTuple (N + 1) S) (r₀ : MeasTuple (N + 1) R) (hone : ρ τ.succ s₀ r₀ = 1)
    (rOpt : Option (Fin (R 0))) :
    measAssocProbOption ρ τ rOpt =
      if Option.elim rOpt (0 : Fin (R 0 + 1)) Fin.succ = r₀ 0 then 1 else 0 := by
  have hmeas := (scanProbs_eq_ite_of_eq_one hlp τ s₀ r₀ hone 0).1
  cases rOpt with
  | none => dsimp; rw [measAssocProbOption_none, measAssocProb_def]; exact hmeas 0
  | some r₁ => dsimp; rw [measAssocProbOption_some, measAssocProb_def]; exact hmeas r₁.succ

/-- Under an LP-feasible assignment putting probability `1` on `(s₀, r₀)` for confirmed target
`τ`, `modelAssocProbConfirmed ρ τ` is the Kronecker indicator of `s₀ 0`. -/
theorem modelAssocProbConfirmed_of_eq_one {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    {ρ : HypothesisMap T (N + 1) S R} (hlp : IsLPFeasible ρ) (τ : Fin T)
    (s₀ : ModelTuple (N + 1) S) (r₀ : MeasTuple (N + 1) R) (hone : ρ τ.succ s₀ r₀ = 1)
    (s₁ : Fin (S 0)) :
    modelAssocProbConfirmed ρ τ s₁ = if s₁ = s₀ 0 then 1 else 0 := by
  have hmod := (scanProbs_eq_ite_of_eq_one hlp τ s₀ r₀ hone 0).2
  rw [modelAssocProbConfirmed_apply, modelAssocProb_def]; exact hmod s₁

/-- Any IP-feasible assignment maps at most one confirmed target to each valid first-scan
measurement `r.succ`. -/
theorem ipFeasible_firstScan_meas_injective {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    {ρStar : HypothesisMap T (N + 1) S R} (hip : IsIPFeasible ρStar)
    (sStar : Fin T → ModelTuple (N + 1) S) (rStar : Fin T → MeasTuple (N + 1) R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1)
    {τ₁ τ₂ : Fin T} {r : Fin (R 0)}
    (hr₁ : rStar τ₁ 0 = r.succ) (hr₂ : rStar τ₂ 0 = r.succ) : τ₁ = τ₂ := by
  by_contra hne
  have hneSucc : τ₁.succ ≠ τ₂.succ := fun h ↦ hne (Fin.succ_inj.mp h)
  have hlp : IsLPFeasible ρStar := hip.isLPFeasible
  have hp1 : scanMeasAssocProb ρStar 0 τ₁.succ r.succ = 1 := by
    have hm := (scanProbs_eq_ite_of_eq_one hlp τ₁ (sStar τ₁) (rStar τ₁) (hone τ₁) 0).1 r.succ
    simpa [hr₁] using hm
  have hp2 : scanMeasAssocProb ρStar 0 τ₂.succ r.succ = 1 := by
    have hm := (scanProbs_eq_ite_of_eq_one hlp τ₂ (sStar τ₂) (rStar τ₂) (hone τ₂) 0).1 r.succ
    simpa [hr₂] using hm
  have hsum := sum_scanMeasAssocProb_realMeas hlp 0 r
  have hle : (∑ τ ∈ ({τ₁.succ, τ₂.succ} : Finset (Fin (T + 1))),
        scanMeasAssocProb ρStar 0 τ r.succ) ≤
      ∑ τ : Fin (T + 1), scanMeasAssocProb ρStar 0 τ r.succ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun τ _ _ ↦ scanMeasAssocProb_nonneg hlp 0 τ r.succ
  rw [Finset.sum_pair hneSucc, hp1, hp2, hsum] at hle
  linarith

private theorem fin_cases_eq_zero_or_succ {k : ℕ} (x : Fin (k + 1)) :
    x = 0 ∨ ∃ r : Fin k, x = r.succ := by
  cases x using Fin.cases with
  | zero => exact Or.inl rfl
  | succ r => exact Or.inr ⟨r, rfl⟩

end AssociationBridge

/-! ### Part 3: Partially-Shared Corollary 1 Derivation (Appendix D, Eq. A3) -/

section PartiallySharedCorollary1

/-- Restriction of measurement association probabilities `Ph` from `(U ⊕ Tsh) × Option (U ⊕ Sh)`
to the shared subsystem `Tsh × Option Sh`. -/
def sharedSubPh {U Sh Tsh : Type*} (Ph : (U ⊕ Tsh) → Option (U ⊕ Sh) → ℝ)
    (t : Tsh) : Option Sh → ℝ
  | none => Ph (Sum.inr t) none
  | some s => Ph (Sum.inr t) (some (Sum.inr s))

/-- Definitional expansion of `sharedSubPh`. -/
theorem sharedSubPh_def {U Sh Tsh : Type*} (Ph : (U ⊕ Tsh) → Option (U ⊕ Sh) → ℝ) (t : Tsh) :
    sharedSubPh Ph t = fun rOpt ↦ match rOpt with
      | none => Ph (Sum.inr t) none
      | some s => Ph (Sum.inr t) (some (Sum.inr s)) := by
  funext rOpt; cases rOpt <;> unfold sharedSubPh <;> rfl

/-- Evaluation of `sharedSubPh` at `none`. -/
@[simp] theorem sharedSubPh_none {U Sh Tsh : Type*}
    (Ph : (U ⊕ Tsh) → Option (U ⊕ Sh) → ℝ) (t : Tsh) :
    sharedSubPh Ph t none = Ph (Sum.inr t) none := by
  unfold sharedSubPh; rfl

/-- Evaluation of `sharedSubPh` at `some s`. -/
@[simp] theorem sharedSubPh_some {U Sh Tsh : Type*}
    (Ph : (U ⊕ Tsh) → Option (U ⊕ Sh) → ℝ) (t : Tsh) (s : Sh) :
    sharedSubPh Ph t (some s) = Ph (Sum.inr t) (some (Sum.inr s)) := by
  unfold sharedSubPh; rfl

private theorem reindex_blockDiagRect {U Tsh m n : Type*} [DecidableEq U] [DecidableEq Tsh]
    (M : (U ⊕ Tsh) → Matrix m n ℝ) :
    (blockDiagRect M).reindex (Equiv.sumProdDistrib U Tsh m) (Equiv.sumProdDistrib U Tsh n) =
      fromBlocks (blockDiagRect (fun u ↦ M (Sum.inl u))) 0 0
        (blockDiagRect (fun t ↦ M (Sum.inr t))) := by
  ext row col
  rcases row with ⟨u, i⟩ | ⟨t, i⟩ <;> rcases col with ⟨u', j⟩ | ⟨t', j⟩
  · by_cases h : u = u' <;> simp [Matrix.reindex_apply, h]
  · simp [Matrix.reindex_apply]
  · simp [Matrix.reindex_apply]
  · by_cases h : t = t' <;> simp [Matrix.reindex_apply, h]

/-- Deriving `partitionedMeanMeasMatrix` directly from `meanStackedMeasMatrix` when targets `U`
have deterministic unshared measurements and targets `Tsh` place zero weight on `U`. -/
theorem reindex_meanStackedMeasMatrix_eq_partitioned {U Sh Tsh n m : Type*}
    [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh]
    (H : Matrix m n ℝ) (Ph : (U ⊕ Tsh) → Option (U ⊕ Sh) → ℝ)
    (hUnsh : ∀ u : U,
      Ph (Sum.inl u) (some (Sum.inl u)) = 1 ∧
        ∀ rOpt, rOpt ≠ some (Sum.inl u) → Ph (Sum.inl u) rOpt = 0)
    (hShZero : ∀ (t : Tsh) (u : U), Ph (Sum.inr t) (some (Sum.inl u)) = 0) :
    (meanStackedMeasMatrix H Ph).reindex
        (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Tsh n) =
      partitionedMeanMeasMatrix H (meanStackedMeasMatrix H (sharedSubPh Ph)) := by
  ext row col
  rcases row with ⟨u, i⟩ | ⟨s, i⟩ <;> rcases col with ⟨u', j⟩ | ⟨t, j⟩
  · by_cases h : u = u'
    · subst h; simp [Matrix.reindex_apply, (hUnsh u).1]
    · have hne : (some (Sum.inl u) : Option (U ⊕ Sh)) ≠ some (Sum.inl u') := by simp [h]
      simp [Matrix.reindex_apply, h, (hUnsh u').2 _ hne]
  · simp [Matrix.reindex_apply, hShZero t u]
  · have hne : (some (Sum.inr s) : Option (U ⊕ Sh)) ≠ some (Sum.inl u') := by simp
    simp [Matrix.reindex_apply, (hUnsh u').2 _ hne]
  · simp [Matrix.reindex_apply, sharedSubPh_some]

private theorem reindex_sum_unshared_targetEffectiveMeasCov {U Sh Tsh n m : Type*}
    [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh] [Fintype n]
    (H : Matrix m n ℝ) (Ph : (U ⊕ Tsh) → Option (U ⊕ Sh) → ℝ)
    (Rk : (U ⊕ Sh) → Matrix m m ℝ) (ExxTarget : (U ⊕ Tsh) → Matrix n n ℝ)
    (hUnsh : ∀ u : U,
      Ph (Sum.inl u) (some (Sum.inl u)) = 1 ∧
        ∀ rOpt, rOpt ≠ some (Sum.inl u) → Ph (Sum.inl u) rOpt = 0) :
    (∑ u : U, targetEffectiveMeasCov H Ph Rk ExxTarget (Sum.inl u)).reindex
        (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
      fromBlocks (blockDiagRect (fun u ↦ Rk (Sum.inl u))) 0 0 0 := by
  have hdet : ∀ u : U,
      targetEffectiveMeasCov H Ph Rk ExxTarget (Sum.inl u) = measNoiseBlock Rk (some (Sum.inl u)) :=
    fun u ↦ targetEffectiveMeasCov_of_deterministic H Ph Rk ExxTarget (Sum.inl u) (Sum.inl u)
      (hUnsh u).1 (hUnsh u).2
  ext row col
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, hdet]
  rcases row with ⟨u₁, i⟩ | ⟨s₁, i⟩ <;> rcases col with ⟨u₂, j⟩ | ⟨s₂, j⟩
  · by_cases h : u₁ = u₂
    · subst h; rw [Finset.sum_eq_single u₁]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · refine (Finset.sum_eq_zero fun u _ ↦ ?_).trans (by simp [h])
      by_cases hu : u₁ = u
      · subst hu; simp [Ne.symm h]
      · simp [hu]
  · refine (Finset.sum_eq_zero fun u _ ↦ ?_).trans rfl; simp
  · refine (Finset.sum_eq_zero fun u _ ↦ ?_).trans rfl; simp
  · refine (Finset.sum_eq_zero fun u _ ↦ ?_).trans rfl; simp

private theorem reindex_shared_outer_quad {U Sh n m : Type*} [Fintype n]
    (A : Matrix ((U ⊕ Sh) × m) n ℝ) (B : Matrix (Sh × m) n ℝ) (E : Matrix n n ℝ)
    (hLeft : ∀ (u : U) (i : m) (k : n), A (Sum.inl u, i) k = 0)
    (hRight : ∀ (s : Sh) (i : m) (k : n), A (Sum.inr s, i) k = B (s, i) k) :
    (A * E * Aᵀ).reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
      fromBlocks 0 0 0 (B * E * Bᵀ) := by
  ext row col
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rcases row with ⟨u₁, i⟩ | ⟨s₁, i⟩ <;> rcases col with ⟨u₂, j⟩ | ⟨s₂, j⟩
  · simp [hLeft u₁ i]
  · simp [hLeft u₁ i]
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans rfl; simp [hLeft u₂ j]
  · simp only [Equiv.sumProdDistrib_symm_apply_right, fromBlocks_apply₂₂]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hRight s₂ j k]
    refine congrArg (· * B (s₂, j) k) (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [hRight s₁ i l]

private theorem reindex_shared_measTerm {U Sh Tsh n m : Type*}
    [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh] [Fintype n]
    (H : Matrix m n ℝ) (Ph : (U ⊕ Tsh) → Option (U ⊕ Sh) → ℝ)
    (Rk : (U ⊕ Sh) → Matrix m m ℝ) (ExxTarget : (U ⊕ Tsh) → Matrix n n ℝ)
    (hShZero : ∀ (t : Tsh) (u : U), Ph (Sum.inr t) (some (Sum.inl u)) = 0)
    (t : Tsh) (rOpt' : Option Sh) :
    ((targetMeasMatrixOption H (rOpt'.map Sum.inr) -
          meanTargetMeasMatrix H Ph (Sum.inr t)) * ExxTarget (Sum.inr t) *
        (targetMeasMatrixOption H (rOpt'.map Sum.inr) -
          meanTargetMeasMatrix H Ph (Sum.inr t))ᵀ +
      measNoiseBlock Rk (rOpt'.map Sum.inr)).reindex
        (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
      fromBlocks 0 0 0
        ((targetMeasMatrixOption H rOpt' - meanTargetMeasMatrix H (sharedSubPh Ph) t) *
            ExxTarget (Sum.inr t) *
            (targetMeasMatrixOption H rOpt' - meanTargetMeasMatrix H (sharedSubPh Ph) t)ᵀ +
          measNoiseBlock (fun s ↦ Rk (Sum.inr s)) rOpt') := by
  have hReAdd : ∀ X Y : Matrix ((U ⊕ Sh) × m) ((U ⊕ Sh) × m) ℝ,
      (X + Y).reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
        X.reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) +
          Y.reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) := fun _ _ ↦ rfl
  have hQ :
      ((targetMeasMatrixOption H (rOpt'.map Sum.inr) -
            meanTargetMeasMatrix H Ph (Sum.inr t)) * ExxTarget (Sum.inr t) *
          (targetMeasMatrixOption H (rOpt'.map Sum.inr) -
            meanTargetMeasMatrix H Ph (Sum.inr t))ᵀ).reindex
          (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
        fromBlocks 0 0 0
          ((targetMeasMatrixOption H rOpt' - meanTargetMeasMatrix H (sharedSubPh Ph) t) *
              ExxTarget (Sum.inr t) *
              (targetMeasMatrixOption H rOpt' -
                meanTargetMeasMatrix H (sharedSubPh Ph) t)ᵀ) := by
    refine reindex_shared_outer_quad _ _ (ExxTarget (Sum.inr t)) ?_ ?_
    · intro u i k; cases rOpt' <;> simp [hShZero t u]
    · intro s i k
      cases rOpt' with
      | none => simp [sharedSubPh_some]
      | some s' =>
        have hs : ((Sum.inr s : U ⊕ Sh) = Sum.inr s') ↔ (s = s') := by simp
        simp [sharedSubPh_some, hs]
  have hN : (measNoiseBlock Rk (rOpt'.map Sum.inr)).reindex
        (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
      fromBlocks 0 0 0 (measNoiseBlock (fun s ↦ Rk (Sum.inr s)) rOpt') := by
    cases rOpt' <;>
      · ext row col
        rcases row with ⟨u, i⟩ | ⟨s₁, i⟩ <;> rcases col with ⟨u', j⟩ | ⟨s₂, j⟩ <;>
          simp [Matrix.reindex_apply]
  rw [hReAdd, hQ, hN, fromBlocks_add]
  simp only [zero_add]

private theorem reindex_shared_targetEffectiveMeasCov {U Sh Tsh n m : Type*}
    [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh] [Fintype n]
    (H : Matrix m n ℝ) (Ph : (U ⊕ Tsh) → Option (U ⊕ Sh) → ℝ)
    (Rk : (U ⊕ Sh) → Matrix m m ℝ) (ExxTarget : (U ⊕ Tsh) → Matrix n n ℝ)
    (hShZero : ∀ (t : Tsh) (u : U), Ph (Sum.inr t) (some (Sum.inl u)) = 0) (t : Tsh) :
    (targetEffectiveMeasCov H Ph Rk ExxTarget (Sum.inr t)).reindex
        (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
      fromBlocks 0 0 0
        (targetEffectiveMeasCov H (sharedSubPh Ph) (fun s ↦ Rk (Sum.inr s))
          (fun t' ↦ ExxTarget (Sum.inr t')) t) := by
  have hReAdd : ∀ X Y : Matrix ((U ⊕ Sh) × m) ((U ⊕ Sh) × m) ℝ,
      (X + Y).reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
        X.reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) +
          Y.reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) := fun _ _ ↦ rfl
  have hReSmul : ∀ (c : ℝ) (X : Matrix ((U ⊕ Sh) × m) ((U ⊕ Sh) × m) ℝ),
      (c • X).reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
        c • X.reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) := fun _ _ ↦ rfl
  rw [targetEffectiveMeasCov_def, Fintype.sum_option, Fintype.sum_sum_type]
  have hzeroU : (∑ u : U, Ph (Sum.inr t) (some (Sum.inl u)) •
      ((targetMeasMatrixOption H (some (Sum.inl u)) -
            meanTargetMeasMatrix H Ph (Sum.inr t)) * ExxTarget (Sum.inr t) *
          (targetMeasMatrixOption H (some (Sum.inl u)) -
            meanTargetMeasMatrix H Ph (Sum.inr t))ᵀ +
        measNoiseBlock Rk (some (Sum.inl u)))) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by rw [hShZero t u, zero_smul]
  rw [hzeroU, zero_add, hReAdd, hReSmul, reindex_sum]
  change Ph (Sum.inr t) none •
      ((targetMeasMatrixOption H ((none : Option Sh).map Sum.inr) -
            meanTargetMeasMatrix H Ph (Sum.inr t)) * ExxTarget (Sum.inr t) *
          (targetMeasMatrixOption H ((none : Option Sh).map Sum.inr) -
            meanTargetMeasMatrix H Ph (Sum.inr t))ᵀ +
        measNoiseBlock Rk ((none : Option Sh).map Sum.inr)).reindex
          (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) +
    ∑ s' : Sh, Ph (Sum.inr t) (some (Sum.inr s')) •
      ((targetMeasMatrixOption H ((some s' : Option Sh).map Sum.inr) -
            meanTargetMeasMatrix H Ph (Sum.inr t)) * ExxTarget (Sum.inr t) *
          (targetMeasMatrixOption H ((some s' : Option Sh).map Sum.inr) -
            meanTargetMeasMatrix H Ph (Sum.inr t))ᵀ +
        measNoiseBlock Rk ((some s' : Option Sh).map Sum.inr)).reindex
          (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) = _
  rw [reindex_shared_measTerm H Ph Rk ExxTarget hShZero t none]
  simp_rw [reindex_shared_measTerm H Ph Rk ExxTarget hShZero t (some _), fromBlocks_smul, smul_zero]
  rw [targetEffectiveMeasCov_def, Fintype.sum_option]
  ext row col
  rcases row with ⟨u₁, i⟩ | ⟨s₁, i⟩ <;> rcases col with ⟨u₂, j⟩ | ⟨s₂, j⟩ <;>
    simp [sharedSubPh_none, sharedSubPh_some, Matrix.sum_apply]

/-- Deriving block-diagonal `multiTargetEffectiveMeasCov` directly from `Ph`, `Rk`, and
`ExxTarget` under partially-shared measurement associations. -/
theorem reindex_multiTargetEffectiveMeasCov_eq_fromBlocks {U Sh Tsh n m : Type*}
    [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh] [Fintype Tsh] [Fintype n]
    (H : Matrix m n ℝ) (Ph : (U ⊕ Tsh) → Option (U ⊕ Sh) → ℝ)
    (Rk : (U ⊕ Sh) → Matrix m m ℝ) (ExxTarget : (U ⊕ Tsh) → Matrix n n ℝ)
    (hUnsh : ∀ u : U,
      Ph (Sum.inl u) (some (Sum.inl u)) = 1 ∧
        ∀ rOpt, rOpt ≠ some (Sum.inl u) → Ph (Sum.inl u) rOpt = 0)
    (hShZero : ∀ (t : Tsh) (u : U), Ph (Sum.inr t) (some (Sum.inl u)) = 0) :
    (multiTargetEffectiveMeasCov H Ph Rk ExxTarget).reindex
        (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
      fromBlocks (blockDiagRect (fun u ↦ Rk (Sum.inl u))) 0 0
        (multiTargetEffectiveMeasCov H (sharedSubPh Ph) (fun s ↦ Rk (Sum.inr s))
          (fun t ↦ ExxTarget (Sum.inr t))) := by
  have hReAdd : ∀ X Y : Matrix ((U ⊕ Sh) × m) ((U ⊕ Sh) × m) ℝ,
      (X + Y).reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) =
        X.reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) +
          Y.reindex (Equiv.sumProdDistrib U Sh m) (Equiv.sumProdDistrib U Sh m) := fun _ _ ↦ rfl
  rw [multiTargetEffectiveMeasCov_def, Fintype.sum_sum_type, hReAdd,
    reindex_sum_unshared_targetEffectiveMeasCov H Ph Rk ExxTarget hUnsh, reindex_sum]
  simp_rw [reindex_shared_targetEffectiveMeasCov H Ph Rk ExxTarget hShZero]
  rw [multiTargetEffectiveMeasCov_def]
  ext row col
  rcases row with ⟨u₁, i⟩ | ⟨s₁, i⟩ <;> rcases col with ⟨u₂, j⟩ | ⟨s₂, j⟩ <;>
    simp [Matrix.sum_apply]

/-- Block-diagonal predicted covariance splitting across unshared targets `U` and shared targets
`Tsh`. -/
theorem reindex_rcmkfPredCov_multiTarget_eq_fromBlocks {U Tsh S1 n : Type*}
    [Fintype U] [DecidableEq U] [Fintype Tsh] [DecidableEq Tsh] [Fintype n] [Fintype S1]
    (Pf : (U ⊕ Tsh) → S1 → ℝ) (Fk Qk : S1 → Matrix n n ℝ)
    (PTarget ExxTarget : (U ⊕ Tsh) → Matrix n n ℝ) :
    (rcmkfPredCov (meanMultiTargetStateMatrix Pf Fk) (blockDiagRect PTarget)
        (multiTargetEffectiveProcessCov Pf Fk Qk ExxTarget)).reindex
        (Equiv.sumProdDistrib U Tsh n) (Equiv.sumProdDistrib U Tsh n) =
      fromBlocks
        (blockDiagRect (fun u ↦
          rcmkfPredCov (meanTargetStateMatrix Pf Fk (Sum.inl u)) (PTarget (Sum.inl u))
            (targetEffectiveProcessCov Pf Fk Qk ExxTarget (Sum.inl u))))
        0 0
        (blockDiagRect (fun t ↦
          rcmkfPredCov (meanTargetStateMatrix Pf Fk (Sum.inr t)) (PTarget (Sum.inr t))
            (targetEffectiveProcessCov Pf Fk Qk ExxTarget (Sum.inr t)))) := by
  rw [rcmkfPredCov_blockDiagRect, reindex_blockDiagRect]

private theorem reindex_rcmkfInnovCov {m n m' n' : Type*} [Fintype n] [Fintype n']
    (eM : m ≃ m') (eN : n ≃ n')
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) :
    (rcmkfInnovCov Hbar Ppred Rtilde).reindex eM eM =
      rcmkfInnovCov (Hbar.reindex eM eN) (Ppred.reindex eN eN) (Rtilde.reindex eM eM) := by
  simp only [rcmkfInnovCov_def]
  change (Hbar * Ppred * Hbarᵀ).reindex eM eM + Rtilde.reindex eM eM =
    (Hbar.reindex eM eN) * (Ppred.reindex eN eN) * (Hbar.reindex eM eN)ᵀ + Rtilde.reindex eM eM
  rw [reindex_mul eM eN eM (Hbar * Ppred) Hbarᵀ, reindex_mul eM eN eN Hbar Ppred,
    Matrix.transpose_reindex]

private theorem reindex_rcmkfGain {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (eM : m ≃ m') (eN : n ≃ n')
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) :
    (rcmkfGain Hbar Ppred Rtilde).reindex eN eM =
      rcmkfGain (Hbar.reindex eM eN) (Ppred.reindex eN eN) (Rtilde.reindex eM eM) := by
  simp only [rcmkfGain_def]
  rw [reindex_mul eN eM eM (Ppred * Hbarᵀ) (rcmkfInnovCov Hbar Ppred Rtilde).pinv,
    reindex_mul eN eN eM Ppred Hbarᵀ, ← Matrix.transpose_reindex, ← pinv_reindex eM eM,
    reindex_rcmkfInnovCov eM eN Hbar Ppred Rtilde]

private theorem reindex_rcmkfUpdateCov {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (eM : m ≃ m') (eN : n ≃ n')
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) :
    (rcmkfUpdateCov Hbar Ppred Rtilde).reindex eN eN =
      rcmkfUpdateCov (Hbar.reindex eM eN) (Ppred.reindex eN eN) (Rtilde.reindex eM eM) := by
  simp only [rcmkfUpdateCov_def]
  rw [reindex_mul eN eN eN (1 - rcmkfGain Hbar Ppred Rtilde * Hbar) Ppred]
  change ((1 : Matrix n n ℝ).reindex eN eN -
      (rcmkfGain Hbar Ppred Rtilde * Hbar).reindex eN eN) * (Ppred.reindex eN eN) = _
  rw [reindex_one eN, reindex_mul eN eM eN (rcmkfGain Hbar Ppred Rtilde) Hbar,
    reindex_rcmkfGain eM eN Hbar Ppred Rtilde]

private theorem fromBlocks_one_eq {α β : Type*} [DecidableEq α] [DecidableEq β] :
    (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) = fromBlocks 1 0 0 1 := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-- **Corollary 1 (Partially-Shared Measurements, Appendix D Eq. A3).** -/
theorem corollary_1_partially_shared {U Sh Tsh S1 n m : Type*}
    [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh] [Fintype Tsh] [DecidableEq Tsh]
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype S1]
    (H : Matrix m n ℝ) (Ph : (U ⊕ Tsh) → Option (U ⊕ Sh) → ℝ)
    (Rk : (U ⊕ Sh) → Matrix m m ℝ) (ExxTarget : (U ⊕ Tsh) → Matrix n n ℝ)
    (Pf : (U ⊕ Tsh) → S1 → ℝ) (Fk Qk : S1 → Matrix n n ℝ)
    (PTarget : (U ⊕ Tsh) → Matrix n n ℝ)
    (hUnsh : ∀ u : U,
      Ph (Sum.inl u) (some (Sum.inl u)) = 1 ∧
        ∀ rOpt, rOpt ≠ some (Sum.inl u) → Ph (Sum.inl u) rOpt = 0)
    (hShZero : ∀ (t : Tsh) (u : U), Ph (Sum.inr t) (some (Sum.inl u)) = 0) :
    let eR := Equiv.sumProdDistrib U Sh m
    let eT := Equiv.sumProdDistrib U Tsh n
    let Hbar := meanStackedMeasMatrix H Ph
    let Rtilde := multiTargetEffectiveMeasCov H Ph Rk ExxTarget
    let PpredMulti := rcmkfPredCov (meanMultiTargetStateMatrix Pf Fk) (blockDiagRect PTarget)
      (multiTargetEffectiveProcessCov Pf Fk Qk ExxTarget)
    let PpredUnsh : U → Matrix n n ℝ := fun u ↦
      rcmkfPredCov (meanTargetStateMatrix Pf Fk (Sum.inl u)) (PTarget (Sum.inl u))
        (targetEffectiveProcessCov Pf Fk Qk ExxTarget (Sum.inl u))
    let PpredSh : Tsh → Matrix n n ℝ := fun t ↦
      rcmkfPredCov (meanTargetStateMatrix Pf Fk (Sum.inr t)) (PTarget (Sum.inr t))
        (targetEffectiveProcessCov Pf Fk Qk ExxTarget (Sum.inr t))
    let HbarSh := meanStackedMeasMatrix H (sharedSubPh Ph)
    let RtildeSh := multiTargetEffectiveMeasCov H (sharedSubPh Ph)
      (fun s ↦ Rk (Sum.inr s)) (fun t ↦ ExxTarget (Sum.inr t))
    (rcmkfInnovCov Hbar PpredMulti Rtilde).reindex eR eR =
      partitionedInnovCov (unsharedTargetInnovBlock H PpredUnsh (fun u ↦ Rk (Sum.inl u)))
        (rcmkfInnovCov HbarSh (blockDiagRect PpredSh) RtildeSh) ∧
    ((rcmkfInnovCov Hbar PpredMulti Rtilde).pinv).reindex eR eR =
      partitionedInnovCov
        (fun u ↦ (unsharedTargetInnovBlock H PpredUnsh (fun u ↦ Rk (Sum.inl u)) u).pinv)
        (rcmkfInnovCov HbarSh (blockDiagRect PpredSh) RtildeSh).pinv ∧
    (rcmkfGain Hbar PpredMulti Rtilde).reindex eT eR =
      fromBlocks (blockDiagRect (fun u ↦ rcmkfGain H (PpredUnsh u) (Rk (Sum.inl u)))) 0 0
        (rcmkfGain HbarSh (blockDiagRect PpredSh) RtildeSh) ∧
    (rcmkfUpdateCov Hbar PpredMulti Rtilde).reindex eT eT =
      fromBlocks (blockDiagRect (fun u ↦ rcmkfUpdateCov H (PpredUnsh u) (Rk (Sum.inl u)))) 0 0
        (rcmkfUpdateCov HbarSh (blockDiagRect PpredSh) RtildeSh) ∧
    blockInversionComplexity (Fintype.card (U ⊕ Sh)) (Fintype.card Sh) (Fintype.card m) =
      Fintype.card U * (Fintype.card m) ^ 3 + (Fintype.card Sh * Fintype.card m) ^ 3 ∧
    blockInversionComplexity (Fintype.card (U ⊕ Sh)) (Fintype.card Sh) (Fintype.card m) ≤
      fullInversionComplexity (Fintype.card (U ⊕ Sh)) (Fintype.card m) := by
  intro eR eT Hbar Rtilde PpredMulti PpredUnsh PpredSh HbarSh RtildeSh
  have hH : Hbar.reindex eR eT = partitionedMeanMeasMatrix H HbarSh :=
    reindex_meanStackedMeasMatrix_eq_partitioned H Ph hUnsh hShZero
  have hR : Rtilde.reindex eR eR =
      fromBlocks (blockDiagRect (fun u ↦ Rk (Sum.inl u))) 0 0 RtildeSh :=
    reindex_multiTargetEffectiveMeasCov_eq_fromBlocks H Ph Rk ExxTarget hUnsh hShZero
  have hP : PpredMulti.reindex eT eT =
      fromBlocks (blockDiagRect PpredUnsh) 0 0 (blockDiagRect PpredSh) :=
    reindex_rcmkfPredCov_multiTarget_eq_fromBlocks Pf Fk Qk PTarget ExxTarget
  have hInnov : (rcmkfInnovCov Hbar PpredMulti Rtilde).reindex eR eR =
      partitionedInnovCov (unsharedTargetInnovBlock H PpredUnsh (fun u ↦ Rk (Sum.inl u)))
        (rcmkfInnovCov HbarSh (blockDiagRect PpredSh) RtildeSh) := by
    rw [reindex_rcmkfInnovCov eR eT Hbar PpredMulti Rtilde, hH, hP, hR]
    exact rcmkfInnovCov_partitioned_eq H HbarSh PpredUnsh (blockDiagRect PpredSh)
      (fun u ↦ Rk (Sum.inl u)) RtildeSh
  have hPinv : ((rcmkfInnovCov Hbar PpredMulti Rtilde).pinv).reindex eR eR =
      partitionedInnovCov
        (fun u ↦ (unsharedTargetInnovBlock H PpredUnsh (fun u ↦ Rk (Sum.inl u)) u).pinv)
        (rcmkfInnovCov HbarSh (blockDiagRect PpredSh) RtildeSh).pinv := by
    rw [← pinv_reindex eR eR, hInnov]
    exact pinv_partitionedInnovCov _ _
  have hGain : (rcmkfGain Hbar PpredMulti Rtilde).reindex eT eR =
      fromBlocks (blockDiagRect (fun u ↦ rcmkfGain H (PpredUnsh u) (Rk (Sum.inl u)))) 0 0
        (rcmkfGain HbarSh (blockDiagRect PpredSh) RtildeSh) := by
    rw [reindex_rcmkfGain eR eT Hbar PpredMulti Rtilde, rcmkfGain_def, hH, hP, hR,
      rcmkfInnovCov_partitioned_eq, pinv_partitionedInnovCov, partitionedMeanMeasMatrix_def,
      partitionedInnovCov_def, fromBlocks_transpose]
    simp only [transpose_zero, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, blockDiagRect_transpose, blockDiagRect_mul, rcmkfGain_def,
      unsharedTargetInnovBlock_def, rcmkfInnovCov_def]
  have hUpd : (rcmkfUpdateCov Hbar PpredMulti Rtilde).reindex eT eT =
      fromBlocks (blockDiagRect (fun u ↦ rcmkfUpdateCov H (PpredUnsh u) (Rk (Sum.inl u)))) 0 0
        (rcmkfUpdateCov HbarSh (blockDiagRect PpredSh) RtildeSh) := by
    rw [reindex_rcmkfUpdateCov eR eT, rcmkfUpdateCov_def, ← reindex_rcmkfGain eR eT, hGain, hH, hP,
      partitionedMeanMeasMatrix_def, fromBlocks_one_eq, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hSub : fromBlocks (1 : Matrix (U × n) (U × n) ℝ) 0 0 (1 : Matrix (Tsh × n) (Tsh × n) ℝ) -
        fromBlocks
          (blockDiagRect (fun u ↦ rcmkfGain H (PpredUnsh u) (Rk (Sum.inl u))) *
            blockDiagRect (fun _ : U ↦ H))
          0 0 (rcmkfGain HbarSh (blockDiagRect PpredSh) RtildeSh * HbarSh) =
        fromBlocks
          (blockDiagRect (fun u ↦ 1 - rcmkfGain H (PpredUnsh u) (Rk (Sum.inl u)) * H)) 0 0
          (1 - rcmkfGain HbarSh (blockDiagRect PpredSh) RtildeSh * HbarSh) := by
      rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero,
        blockDiagRect_mul, ← blockDiagRect_one, ← sub_eq_add_neg, ← blockDiagRect_sub]
      simp [sub_eq_add_neg]
    rw [hSub, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, blockDiagRect_mul,
      rcmkfUpdateCov_def]
  refine ⟨hInnov, hPinv, hGain, hUpd, ?_, ?_⟩
  · simp [blockInversionComplexity_def, Fintype.card_sum]
  · exact blockInversionComplexity_le_fullInversionComplexity (by simp [Fintype.card_sum]) _

end PartiallySharedCorollary1

/-! ### Part 4: End-to-End Proposition 3 to Corollary 1 (`\hat{R}_1 = 0`) -/

section Proposition3ToCorollary1

private theorem firstScan_assignment_existsUnique {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    {ρStar : HypothesisMap T (N + 1) S R} (hip : IsIPFeasible ρStar)
    (sStar : Fin T → ModelTuple (N + 1) S) (rStar : Fin T → MeasTuple (N + 1) R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1)
    (hCovMeas : ∀ r : Fin (R 0), ∃ τ : Fin T, rStar τ 0 = r.succ) :
    ∃ τOfMeas : Fin (R 0) ↪ Fin T,
      (∀ r : Fin (R 0), rStar (τOfMeas r) 0 = r.succ) ∧
      (∀ τ' : Fin (R 0) ↪ Fin T,
        (∀ r : Fin (R 0), rStar (τ' r) 0 = r.succ) → τ' = τOfMeas) := by
  choose f hf using hCovMeas
  have hinj : Function.Injective f := fun r₁ r₂ hEq ↦
    Fin.succ_inj.mp (by rw [← hf r₁, hEq, hf r₂])
  refine ⟨⟨f, hinj⟩, hf, fun τ' hτ' ↦ Function.Embedding.ext fun r ↦ ?_⟩
  exact ipFeasible_firstScan_meas_injective hip sStar rStar hone (hτ' r) (hf r)

private theorem firstScan_target_eq_iff {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    {ρStar : HypothesisMap T (N + 1) S R} (hip : IsIPFeasible ρStar)
    (sStar : Fin T → ModelTuple (N + 1) S) (rStar : Fin T → MeasTuple (N + 1) R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1)
    (τOfMeas : Fin (R 0) ↪ Fin T) (hτ : ∀ r : Fin (R 0), rStar (τOfMeas r) 0 = r.succ)
    (τ : Fin T) (r : Fin (R 0)) : rStar τ 0 = r.succ ↔ τ = τOfMeas r :=
  ⟨fun h ↦ ipFeasible_firstScan_meas_injective hip sStar rStar hone h (hτ r), fun h ↦ h ▸ hτ r⟩

private theorem target_model_collapse {T N : ℕ} {S R : Fin (N + 1) → ℕ} {n : Type*} [Fintype n]
    {ρStar : HypothesisMap T (N + 1) S R} (hlp : IsLPFeasible ρStar)
    (sStar : Fin T → ModelTuple (N + 1) S) (rStar : Fin T → MeasTuple (N + 1) R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1)
    (Fk Qk : Fin (S 0) → Matrix n n ℝ) (ExxTarget : Fin T → Matrix n n ℝ) (τ : Fin T) :
    meanTargetStateMatrix (modelAssocProbConfirmed ρStar) Fk τ = Fk (sStar τ 0) ∧
      targetEffectiveProcessCov (modelAssocProbConfirmed ρStar) Fk Qk ExxTarget τ =
        Qk (sStar τ 0) := by
  have hPf : ∀ s₁ : Fin (S 0),
      modelAssocProbConfirmed ρStar τ s₁ = if s₁ = sStar τ 0 then 1 else 0 :=
    modelAssocProbConfirmed_of_eq_one hlp τ (sStar τ) (rStar τ) (hone τ)
  have hMean : meanTargetStateMatrix (modelAssocProbConfirmed ρStar) Fk τ = Fk (sStar τ 0) := by
    rw [meanTargetStateMatrix_def, Finset.sum_eq_single (sStar τ 0)]
    · rw [hPf (sStar τ 0)]; simp
    · intro s₁ _ hs₁; rw [hPf s₁]; simp [hs₁]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  refine ⟨hMean, ?_⟩
  rw [targetEffectiveProcessCov_def, Finset.sum_eq_single (sStar τ 0)]
  · rw [hMean, hPf (sStar τ 0)]; simp
  · intro s₁ _ hs₁; rw [hPf s₁]; simp [hs₁]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem multiTargetEffectiveMeasCov_of_ipFeasible {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    {n m : Type*} [Fintype n]
    {ρStar : HypothesisMap T (N + 1) S R} (hip : IsIPFeasible ρStar)
    (sStar : Fin T → ModelTuple (N + 1) S) (rStar : Fin T → MeasTuple (N + 1) R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1)
    (τOfMeas : Fin (R 0) ↪ Fin T) (hτ : ∀ r : Fin (R 0), rStar (τOfMeas r) 0 = r.succ)
    (H : Matrix m n ℝ) (Rk : Fin (R 0) → Matrix m m ℝ) (ExxTarget : Fin T → Matrix n n ℝ) :
    multiTargetEffectiveMeasCov H (measAssocProbOption ρStar) Rk ExxTarget =
      blockDiagRect Rk := by
  have hlp := hip.isLPFeasible
  have hTarget : ∀ τ : Fin T,
      targetEffectiveMeasCov H (measAssocProbOption ρStar) Rk ExxTarget τ =
        Fin.cases 0 (fun r ↦ measNoiseBlock Rk (some r)) (rStar τ 0) := by
    intro τ
    have hPh := measAssocProbOption_of_eq_one hlp τ (sStar τ) (rStar τ) (hone τ)
    rcases fin_cases_eq_zero_or_succ (rStar τ 0) with hr0 | ⟨r₁, hr0⟩
    · have hDet : ∀ rOpt : Option (Fin (R 0)), rOpt ≠ none →
          measAssocProbOption ρStar τ rOpt = 0 := by
        intro rOpt hrOpt; rw [hPh rOpt]
        cases rOpt with
        | none => exact (hrOpt rfl).elim
        | some r₁ => simp [hr0, Fin.succ_ne_zero]
      have hNone1 : measAssocProbOption ρStar τ none = 1 := by rw [hPh none]; simp [hr0]
      have hMean0 : meanTargetMeasMatrix H (measAssocProbOption ρStar) τ = 0 := by
        rw [meanTargetMeasMatrix_def, Finset.sum_eq_single none]
        · simp [hNone1]
        · intro rOpt _ hrOpt; rw [hDet rOpt hrOpt, zero_smul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [targetEffectiveMeasCov_def, Finset.sum_eq_single none]
      · rw [hMean0, hNone1, hr0, Fin.cases_zero]; simp
      · intro rOpt _ hrOpt; rw [hDet rOpt hrOpt, zero_smul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have h1 : measAssocProbOption ρStar τ (some r₁) = 1 := by rw [hPh (some r₁)]; simp [hr0]
      have h0 : ∀ rOpt : Option (Fin (R 0)), rOpt ≠ some r₁ →
          measAssocProbOption ρStar τ rOpt = 0 := by
        intro rOpt hrOpt; rw [hPh rOpt]
        cases rOpt with
        | none => dsimp; rw [hr0]; simp [Ne.symm (Fin.succ_ne_zero r₁)]
        | some r₂ =>
          have hne : r₂ ≠ r₁ := fun h ↦ hrOpt (congrArg some h)
          dsimp; rw [hr0]; simp [Fin.succ_inj, hne]
      rw [hr0, Fin.cases_succ]
      exact targetEffectiveMeasCov_of_deterministic H (measAssocProbOption ρStar)
        Rk ExxTarget τ r₁ h1 h0
  rw [multiTargetEffectiveMeasCov_def]
  simp_rw [hTarget]
  ext ⟨r₁, i⟩ ⟨r₂, j⟩
  rw [Matrix.sum_apply, blockDiagRect_apply]
  by_cases hrr : r₁ = r₂
  · subst hrr; rw [Finset.sum_eq_single (τOfMeas r₁)]
    · rw [hτ r₁, Fin.cases_succ, measNoiseBlock_some_apply]; simp
    · intro τ _ hne
      rcases fin_cases_eq_zero_or_succ (rStar τ 0) with hval | ⟨r', hval⟩
      · rw [hval, Fin.cases_zero, Matrix.zero_apply]
      · by_cases hr' : r' = r₁
        · subst hr'
          exact (hne ((firstScan_target_eq_iff hip sStar rStar hone τOfMeas hτ τ r').mp hval)).elim
        · rw [hval, Fin.cases_succ, measNoiseBlock_some_apply]; simp [Ne.symm hr']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · refine (Finset.sum_eq_zero fun τ _ ↦ ?_).trans (by simp [hrr])
    rcases fin_cases_eq_zero_or_succ (rStar τ 0) with hval | ⟨r', hval⟩
    · rw [hval, Fin.cases_zero, Matrix.zero_apply]
    · by_cases hr' : r₁ = r'
      · subst hr'
        rw [hval, Fin.cases_succ, measNoiseBlock_some_apply,
          ite_eq_right_iff.mpr (fun h ↦ (hrr h.2.symm).elim)]
      · rw [hval, Fin.cases_succ, measNoiseBlock_some_apply]; simp [hr']

private theorem hbar_apply_of_ipFeasible {T N : ℕ} {S R : Fin (N + 1) → ℕ} {n m : Type*}
    {ρStar : HypothesisMap T (N + 1) S R} (hip : IsIPFeasible ρStar)
    (sStar : Fin T → ModelTuple (N + 1) S) (rStar : Fin T → MeasTuple (N + 1) R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1)
    (τOfMeas : Fin (R 0) ↪ Fin T) (hτ : ∀ r : Fin (R 0), rStar (τOfMeas r) 0 = r.succ)
    (H : Matrix m n ℝ) (r : Fin (R 0)) (i : m) (τ : Fin T) (j : n) :
    meanStackedMeasMatrix H (measAssocProbOption ρStar) (r, i) (τ, j) =
      if τ = τOfMeas r then H i j else 0 := by
  rw [meanStackedMeasMatrix_apply,
    measAssocProbOption_of_eq_one hip.isLPFeasible τ (sStar τ) (rStar τ) (hone τ) (some r)]
  dsimp
  by_cases h : τ = τOfMeas r
  · subst h; simp [hτ r]
  · have hne : r.succ ≠ rStar τ 0 :=
      fun heq ↦ h ((firstScan_target_eq_iff hip sStar rStar hone τOfMeas hτ τ r).mp heq.symm)
    simp [h, hne]

private theorem rcmkfInnovCov_of_ipFeasible {T R0 : ℕ} {n m : Type*} [Fintype n]
    (H : Matrix m n ℝ) (Hbar : Matrix (Fin R0 × m) (Fin T × n) ℝ)
    (Ppred : Fin T → Matrix n n ℝ) (Rtilde : Matrix (Fin R0 × m) (Fin R0 × m) ℝ)
    (Rk : Fin R0 → Matrix m m ℝ) (τOfMeas : Fin R0 ↪ Fin T)
    (hHbar : ∀ r i τ j, Hbar (r, i) (τ, j) = if τ = τOfMeas r then H i j else 0)
    (hRtilde : Rtilde = blockDiagRect Rk) :
    rcmkfInnovCov Hbar (blockDiagRect Ppred) Rtilde =
      blockDiagRect (fun r ↦ H * Ppred (τOfMeas r) * Hᵀ + Rk r) := by
  have hHP : ∀ r i τ j, (Hbar * blockDiagRect Ppred) (r, i) (τ, j) =
      if τ = τOfMeas r then (H * Ppred (τOfMeas r)) i j else 0 := by
    intro r i τ j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases h : τ = τOfMeas r
    · subst h; rw [Finset.sum_eq_single (τOfMeas r)]
      · simp [hHbar, Matrix.mul_apply]
      · intro τ' _ hτ'; simp [hHbar, hτ']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · refine (Finset.sum_eq_zero fun τ' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_).trans
        (by simp [h])
      by_cases hτ' : τ' = τOfMeas r
      · subst hτ'; simp [Ne.symm h]
      · simp [hHbar, hτ']
  rw [rcmkfInnovCov_def, hRtilde]
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
  rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagRect_apply,
    blockDiagRect_apply]
  by_cases hrr : r₁ = r₂
  · subst hrr; rw [Finset.sum_eq_single (τOfMeas r₁)]
    · simp [hHP, hHbar, Matrix.mul_apply]
    · intro τ _ hτ'; simp [hHP, hHbar, hτ']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · have hinj : τOfMeas r₁ ≠ τOfMeas r₂ := fun heq ↦ hrr (τOfMeas.injective heq)
    have hzero : (∑ τ : Fin T, ∑ j : n,
        (Hbar * blockDiagRect Ppred) (r₁, i₁) (τ, j) * Hbar (r₂, i₂) (τ, j)) = 0 := by
      refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : τ = τOfMeas r₁
      · subst h1; simp [hHbar, hinj]
      · simp [hHP, h1]
    simp only [Matrix.transpose_apply]
    rw [hzero, zero_add, ite_eq_right_iff.mpr (fun h ↦ (hrr h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hrr h).elim)]

private theorem rcmkfGain_of_ipFeasible {T R0 : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    (H : Matrix m n ℝ) (Hbar : Matrix (Fin R0 × m) (Fin T × n) ℝ)
    (Ppred : Fin T → Matrix n n ℝ) (Rtilde : Matrix (Fin R0 × m) (Fin R0 × m) ℝ)
    (Rk : Fin R0 → Matrix m m ℝ) (τOfMeas : Fin R0 ↪ Fin T)
    (hHbar : ∀ r i τ j, Hbar (r, i) (τ, j) = if τ = τOfMeas r then H i j else 0)
    (hInnov : rcmkfInnovCov Hbar (blockDiagRect Ppred) Rtilde =
      blockDiagRect (fun r ↦ H * Ppred (τOfMeas r) * Hᵀ + Rk r))
    (τ : Fin T) (j : n) (r : Fin R0) (i : m) :
    rcmkfGain Hbar (blockDiagRect Ppred) Rtilde (τ, j) (r, i) =
      if τ = τOfMeas r then rcmkfGain H (Ppred (τOfMeas r)) (Rk r) j i else 0 := by
  have hPinv : (rcmkfInnovCov Hbar (blockDiagRect Ppred) Rtilde).pinv =
      blockDiagRect (fun r ↦ (H * Ppred (τOfMeas r) * Hᵀ + Rk r).pinv) := by
    rw [hInnov, pinv_blockDiagRect]
  have hPHT : ∀ τ' j' r' i', (blockDiagRect Ppred * Hbarᵀ) (τ', j') (r', i') =
      if τ' = τOfMeas r' then (Ppred (τOfMeas r') * Hᵀ) j' i' else 0 := by
    intro τ' j' r' i'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single τ']
    · by_cases hτ' : τ' = τOfMeas r'
      · subst hτ'; simp [hHbar, Matrix.mul_apply]
      · simp [hHbar, hτ']
    · intro τ'' _ hne; simp [Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [rcmkfGain_def, hPinv, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · by_cases h : τ = τOfMeas r
    · subst h; simp [hPHT, rcmkfGain_def, rcmkfInnovCov_def, Matrix.mul_apply]
    · simp [hPHT, h]
  · intro r' _ hr'; refine Finset.sum_eq_zero fun i' _ ↦ ?_; simp [hr']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem rcmkfUpdateCov_of_ipFeasible {T N : ℕ} {S R : Fin (N + 1) → ℕ} {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {ρStar : HypothesisMap T (N + 1) S R} (hip : IsIPFeasible ρStar)
    (sStar : Fin T → ModelTuple (N + 1) S) (rStar : Fin T → MeasTuple (N + 1) R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1)
    (τOfMeas : Fin (R 0) ↪ Fin T) (hτ : ∀ r : Fin (R 0), rStar (τOfMeas r) 0 = r.succ)
    (H : Matrix m n ℝ) (Hbar : Matrix (Fin (R 0) × m) (Fin T × n) ℝ)
    (Ppred : Fin T → Matrix n n ℝ) (Rtilde : Matrix (Fin (R 0) × m) (Fin (R 0) × m) ℝ)
    (Rk : Fin (R 0) → Matrix m m ℝ)
    (hHbar : ∀ r i τ j, Hbar (r, i) (τ, j) = if τ = τOfMeas r then H i j else 0)
    (hGain : ∀ τ j r i, rcmkfGain Hbar (blockDiagRect Ppred) Rtilde (τ, j) (r, i) =
      if τ = τOfMeas r then rcmkfGain H (Ppred (τOfMeas r)) (Rk r) j i else 0) :
    rcmkfUpdateCov Hbar (blockDiagRect Ppred) Rtilde =
      blockDiagRect (fun τ ↦
        Fin.cases (Ppred τ) (fun r ↦ rcmkfUpdateCov H (Ppred τ) (Rk r)) (rStar τ 0)) := by
  have hKH : rcmkfGain Hbar (blockDiagRect Ppred) Rtilde * Hbar =
      blockDiagRect (fun τ ↦ Fin.cases 0
        (fun r ↦ rcmkfGain H (Ppred τ) (Rk r) * H) (rStar τ 0)) := by
    ext ⟨τ₁, j₁⟩ ⟨τ₂, j₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagRect_apply]
    by_cases hτeq : τ₁ = τ₂
    · subst hτeq
      rcases fin_cases_eq_zero_or_succ (rStar τ₁ 0) with hval | ⟨r, hval⟩
      · rw [hval, Fin.cases_zero]
        simp only [↓reduceIte, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : τ₁ ≠ τOfMeas r := fun heq ↦ by
          have := hτ r; rw [← heq, hval] at this; exact Fin.succ_ne_zero r this.symm
        simp [hGain, hne]
      · have hτ1 : τ₁ = τOfMeas r :=
          (firstScan_target_eq_iff hip sStar rStar hone τOfMeas hτ τ₁ r).mp hval
        rw [hval, Fin.cases_succ, Finset.sum_eq_single r]
        · simp [hτ1, hGain, hHbar, Matrix.mul_apply]
        · intro r' _ hr'
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : τ₁ ≠ τOfMeas r' := fun heq ↦ hr' (τOfMeas.injective (heq.symm.trans hτ1))
          simp [hGain, hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    · refine (Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_).trans (by simp [hτeq])
      by_cases h1 : τ₁ = τOfMeas r
      · have h2 : τ₂ ≠ τOfMeas r := fun heq ↦ hτeq (h1.trans heq.symm)
        simp [hHbar, h2]
      · simp [hGain, h1]
  rw [rcmkfUpdateCov_def, hKH, ← blockDiagRect_one, ← blockDiagRect_sub, blockDiagRect_mul]
  refine congrArg blockDiagRect (funext fun τ ↦ ?_)
  rcases fin_cases_eq_zero_or_succ (rStar τ 0) with hval | ⟨r, hval⟩
  · simp only [hval, Fin.cases_zero, sub_zero, Matrix.one_mul]
  · simp only [hval, Fin.cases_succ, rcmkfUpdateCov_def]

/-- **Corollary 1 (End-to-End from Proposition 3, `\hat{R}_1 = 0`).** -/
theorem corollary_1_of_proposition_3 {T N : ℕ} {S R : Fin (N + 1) → ℕ} {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (c ρStar : HypothesisMap T (N + 1) S R) (hip : IsIPFeasible ρStar)
    (sStar : Fin T → ModelTuple (N + 1) S) (rStar : Fin T → MeasTuple (N + 1) R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1)
    (hmin : ∀ (τ : Fin T) s r, c τ.succ (sStar τ) (rStar τ) ≤ c τ.succ s r)
    (hc₀ : HasZeroDummyCost c)
    (hCovMeas : ∀ r : Fin (R 0), ∃ τ : Fin T, rStar τ 0 = r.succ)
    (H : Matrix m n ℝ) (Fk Qk : Fin (S 0) → Matrix n n ℝ)
    (Rk : Fin (R 0) → Matrix m m ℝ) (PTarget ExxTarget : Fin T → Matrix n n ℝ) :
    IsLPOptimal c ρStar ∧ IsIPOptimal c ρStar ∧
    ∃ τOfMeas : Fin (R 0) ↪ Fin T,
      (∀ r : Fin (R 0), rStar (τOfMeas r) 0 = r.succ) ∧
      (∀ τ' : Fin (R 0) ↪ Fin T, (∀ r : Fin (R 0), rStar (τ' r) 0 = r.succ) → τ' = τOfMeas) ∧
      let Ph := measAssocProbOption ρStar
      let Pf := modelAssocProbConfirmed ρStar
      let Ppred : Fin T → Matrix n n ℝ := fun τ ↦ rcmkfPredCov
        (meanTargetStateMatrix Pf Fk τ) (PTarget τ) (targetEffectiveProcessCov Pf Fk Qk ExxTarget τ)
      let PpredMulti := rcmkfPredCov (meanMultiTargetStateMatrix Pf Fk) (blockDiagRect PTarget)
        (multiTargetEffectiveProcessCov Pf Fk Qk ExxTarget)
      (∀ τ : Fin T, meanTargetStateMatrix Pf Fk τ = Fk (sStar τ 0) ∧
        targetEffectiveProcessCov Pf Fk Qk ExxTarget τ = Qk (sStar τ 0)) ∧
      meanMultiTargetStateMatrix Pf Fk = blockDiagRect (fun τ ↦ Fk (sStar τ 0)) ∧
      multiTargetEffectiveProcessCov Pf Fk Qk ExxTarget =
        blockDiagRect (fun τ ↦ Qk (sStar τ 0)) ∧
      PpredMulti =
        blockDiagRect (fun τ ↦ rcmkfPredCov (Fk (sStar τ 0)) (PTarget τ) (Qk (sStar τ 0))) ∧
      multiTargetEffectiveMeasCov H Ph Rk ExxTarget = blockDiagRect Rk ∧
      rcmkfInnovCov (meanStackedMeasMatrix H Ph) PpredMulti
          (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) =
        blockDiagRect (fun r ↦ H * Ppred (τOfMeas r) * Hᵀ + Rk r) ∧
      (rcmkfInnovCov (meanStackedMeasMatrix H Ph) PpredMulti
          (multiTargetEffectiveMeasCov H Ph Rk ExxTarget)).pinv =
        blockDiagRect (fun r ↦ (H * Ppred (τOfMeas r) * Hᵀ + Rk r).pinv) ∧
      (∀ (τ : Fin T) (j : n) (r : Fin (R 0)) (i : m),
        rcmkfGain (meanStackedMeasMatrix H Ph) PpredMulti
            (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) (τ, j) (r, i) =
          if τ = τOfMeas r then rcmkfGain H (Ppred (τOfMeas r)) (Rk r) j i else 0) ∧
      rcmkfUpdateCov (meanStackedMeasMatrix H Ph) PpredMulti
          (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) =
        blockDiagRect (fun τ ↦
          Fin.cases (Ppred τ) (fun r ↦ rcmkfUpdateCov H (Ppred τ) (Rk r)) (rStar τ 0)) ∧
      (∀ (r : Fin (R 0)) (j₁ j₂ : n),
        rcmkfUpdateCov (meanStackedMeasMatrix H Ph) PpredMulti
            (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) (τOfMeas r, j₁) (τOfMeas r, j₂) =
          rcmkfUpdateCov H (Ppred (τOfMeas r)) (Rk r) j₁ j₂) ∧
      (∀ (τ : Fin T), (∀ r : Fin (R 0), τ ≠ τOfMeas r) → ∀ (j₁ j₂ : n),
        rcmkfUpdateCov (meanStackedMeasMatrix H Ph) PpredMulti
            (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) (τ, j₁) (τ, j₂) = Ppred τ j₁ j₂) ∧
      blockInversionComplexity (R 0) 0 (Fintype.card m) =
        unsharedKFInversionComplexity (R 0) (Fintype.card m) ∧
      unsharedKFInversionComplexity (R 0) (Fintype.card m) = R 0 * (Fintype.card m) ^ 3 := by
  obtain ⟨hlpOpt, hipOpt, _⟩ := proposition_3_lp_eq_ip c hip sStar rStar hone hmin hc₀
  obtain ⟨τOfMeas, hτ, hτUniq⟩ :=
    firstScan_assignment_existsUnique hip sStar rStar hone hCovMeas
  refine ⟨hlpOpt, hipOpt, τOfMeas, hτ, hτUniq, ?_⟩
  intro Ph Pf Ppred PpredMulti
  have hMod := target_model_collapse hip.isLPFeasible sStar rStar hone Fk Qk ExxTarget
  have hPMultiBlock : PpredMulti = blockDiagRect Ppred :=
    rcmkfPredCov_blockDiagRect Pf Fk Qk PTarget ExxTarget
  have hRtilde : multiTargetEffectiveMeasCov H Ph Rk ExxTarget = blockDiagRect Rk :=
    multiTargetEffectiveMeasCov_of_ipFeasible hip sStar rStar hone τOfMeas hτ H Rk ExxTarget
  have hHbar := hbar_apply_of_ipFeasible hip sStar rStar hone τOfMeas hτ H
  have hInnov : rcmkfInnovCov (meanStackedMeasMatrix H Ph) PpredMulti
        (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) =
      blockDiagRect (fun r ↦ H * Ppred (τOfMeas r) * Hᵀ + Rk r) := by
    rw [hPMultiBlock]
    exact rcmkfInnovCov_of_ipFeasible H (meanStackedMeasMatrix H Ph) Ppred
      (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) Rk τOfMeas hHbar hRtilde
  have hPinv : (rcmkfInnovCov (meanStackedMeasMatrix H Ph) PpredMulti
        (multiTargetEffectiveMeasCov H Ph Rk ExxTarget)).pinv =
      blockDiagRect (fun r ↦ (H * Ppred (τOfMeas r) * Hᵀ + Rk r).pinv) := by
    rw [hInnov, pinv_blockDiagRect]
  have hGain : ∀ (τ : Fin T) (j : n) (r : Fin (R 0)) (i : m),
      rcmkfGain (meanStackedMeasMatrix H Ph) PpredMulti
          (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) (τ, j) (r, i) =
        if τ = τOfMeas r then rcmkfGain H (Ppred (τOfMeas r)) (Rk r) j i else 0 := by
    intro τ j r i; rw [hPMultiBlock]
    exact rcmkfGain_of_ipFeasible H (meanStackedMeasMatrix H Ph) Ppred
      (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) Rk τOfMeas hHbar
      (hPMultiBlock ▸ hInnov) τ j r i
  have hUpd : rcmkfUpdateCov (meanStackedMeasMatrix H Ph) PpredMulti
        (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) =
      blockDiagRect (fun τ ↦
        Fin.cases (Ppred τ) (fun r ↦ rcmkfUpdateCov H (Ppred τ) (Rk r)) (rStar τ 0)) := by
    rw [hPMultiBlock]
    exact rcmkfUpdateCov_of_ipFeasible hip sStar rStar hone τOfMeas hτ H
      (meanStackedMeasMatrix H Ph) Ppred (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) Rk
      hHbar (fun τ j r i ↦ hPMultiBlock ▸ hGain τ j r i)
  refine ⟨hMod, ?_, ?_, ?_, hRtilde, hInnov, hPinv, hGain, hUpd, ?_, ?_,
      blockInversionComplexity_zero_shared (R 0) (Fintype.card m),
      unsharedKFInversionComplexity_def (R 0) (Fintype.card m)⟩
  · exact congrArg blockDiagRect (funext fun τ ↦ (hMod τ).1)
  · exact congrArg blockDiagRect (funext fun τ ↦ (hMod τ).2)
  · rw [hPMultiBlock]
    exact congrArg blockDiagRect
      (funext fun τ ↦ by dsimp only [Ppred, Pf]; rw [(hMod τ).1, (hMod τ).2])
  · intro r j₁ j₂; simp only [hUpd, blockDiagRect_apply, ↓reduceIte, hτ r, Fin.cases_succ]
  · intro τ hnone j₁ j₂
    simp only [hUpd, blockDiagRect_apply, ↓reduceIte]
    rcases fin_cases_eq_zero_or_succ (rStar τ 0) with hval | ⟨r, hval⟩
    · rw [hval, Fin.cases_zero]
    · exact (hnone r ((firstScan_target_eq_iff hip sStar rStar hone τOfMeas hτ τ r).mp hval)).elim

private theorem measAssocProbOption_eq_of_confirmed_eq {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    {ρ ρStar : HypothesisMap T (N + 1) S R}
    (hEq : ∀ (τ : Fin T) s r, ρ τ.succ s r = ρStar τ.succ s r) :
    measAssocProbOption ρ = measAssocProbOption ρStar := by
  funext τ rOpt
  cases rOpt with
  | none =>
    simp only [measAssocProbOption_none, measAssocProb_def, scanMeasAssocProb_def]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ hEq τ s r
  | some r₁ =>
    simp only [measAssocProbOption_some, measAssocProb_def, scanMeasAssocProb_def]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ hEq τ s r

private theorem modelAssocProbConfirmed_eq_of_confirmed_eq {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    {ρ ρStar : HypothesisMap T (N + 1) S R}
    (hEq : ∀ (τ : Fin T) s r, ρ τ.succ s r = ρStar τ.succ s r) :
    modelAssocProbConfirmed ρ = modelAssocProbConfirmed ρStar := by
  funext τ s₁
  simp only [modelAssocProbConfirmed_apply, modelAssocProb_def, scanModelProb_def]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ hEq τ s r

/-- **Corollary 1 (Strict Uniqueness Version for Every LP-Optimal Solution).** -/
theorem corollary_1_of_proposition_3_strict {T N : ℕ} {S R : Fin (N + 1) → ℕ} {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (c ρStar : HypothesisMap T (N + 1) S R) (hip : IsIPFeasible ρStar)
    (sStar : Fin T → ModelTuple (N + 1) S) (rStar : Fin T → MeasTuple (N + 1) R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1)
    (hstrict : ∀ (τ : Fin T) s r,
      (s, r) ≠ (sStar τ, rStar τ) → c τ.succ (sStar τ) (rStar τ) < c τ.succ s r)
    (hc₀ : HasZeroDummyCost c)
    (hCovMeas : ∀ r : Fin (R 0), ∃ τ : Fin T, rStar τ 0 = r.succ)
    (H : Matrix m n ℝ) (Fk Qk : Fin (S 0) → Matrix n n ℝ)
    (Rk : Fin (R 0) → Matrix m m ℝ) (PTarget ExxTarget : Fin T → Matrix n n ℝ) :
    IsLPOptimal c ρStar ∧ IsIPOptimal c ρStar ∧
    ∃ τOfMeas : Fin (R 0) ↪ Fin T,
      (∀ r : Fin (R 0), rStar (τOfMeas r) 0 = r.succ) ∧
      (∀ τ' : Fin (R 0) ↪ Fin T, (∀ r : Fin (R 0), rStar (τ' r) 0 = r.succ) → τ' = τOfMeas) ∧
      ∀ ρ : HypothesisMap T (N + 1) S R, IsLPOptimal c ρ →
        (∀ (τ : Fin T) s r, ρ τ.succ s r = ρStar τ.succ s r) ∧
        let Ph := measAssocProbOption ρ
        let Pf := modelAssocProbConfirmed ρ
        let Ppred : Fin T → Matrix n n ℝ := fun τ ↦ rcmkfPredCov
          (meanTargetStateMatrix Pf Fk τ) (PTarget τ)
          (targetEffectiveProcessCov Pf Fk Qk ExxTarget τ)
        let PpredMulti := rcmkfPredCov (meanMultiTargetStateMatrix Pf Fk) (blockDiagRect PTarget)
          (multiTargetEffectiveProcessCov Pf Fk Qk ExxTarget)
        (∀ τ : Fin T, meanTargetStateMatrix Pf Fk τ = Fk (sStar τ 0) ∧
          targetEffectiveProcessCov Pf Fk Qk ExxTarget τ = Qk (sStar τ 0)) ∧
        meanMultiTargetStateMatrix Pf Fk = blockDiagRect (fun τ ↦ Fk (sStar τ 0)) ∧
        multiTargetEffectiveProcessCov Pf Fk Qk ExxTarget =
          blockDiagRect (fun τ ↦ Qk (sStar τ 0)) ∧
        PpredMulti =
          blockDiagRect (fun τ ↦ rcmkfPredCov (Fk (sStar τ 0)) (PTarget τ) (Qk (sStar τ 0))) ∧
        multiTargetEffectiveMeasCov H Ph Rk ExxTarget = blockDiagRect Rk ∧
        rcmkfInnovCov (meanStackedMeasMatrix H Ph) PpredMulti
            (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) =
          blockDiagRect (fun r ↦ H * Ppred (τOfMeas r) * Hᵀ + Rk r) ∧
        (rcmkfInnovCov (meanStackedMeasMatrix H Ph) PpredMulti
            (multiTargetEffectiveMeasCov H Ph Rk ExxTarget)).pinv =
          blockDiagRect (fun r ↦ (H * Ppred (τOfMeas r) * Hᵀ + Rk r).pinv) ∧
        (∀ (τ : Fin T) (j : n) (r : Fin (R 0)) (i : m),
          rcmkfGain (meanStackedMeasMatrix H Ph) PpredMulti
              (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) (τ, j) (r, i) =
            if τ = τOfMeas r then rcmkfGain H (Ppred (τOfMeas r)) (Rk r) j i else 0) ∧
        rcmkfUpdateCov (meanStackedMeasMatrix H Ph) PpredMulti
            (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) =
          blockDiagRect (fun τ ↦
            Fin.cases (Ppred τ) (fun r ↦ rcmkfUpdateCov H (Ppred τ) (Rk r)) (rStar τ 0)) ∧
        (∀ (r : Fin (R 0)) (j₁ j₂ : n),
          rcmkfUpdateCov (meanStackedMeasMatrix H Ph) PpredMulti
              (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) (τOfMeas r, j₁) (τOfMeas r, j₂) =
            rcmkfUpdateCov H (Ppred (τOfMeas r)) (Rk r) j₁ j₂) ∧
        (∀ (τ : Fin T), (∀ r : Fin (R 0), τ ≠ τOfMeas r) → ∀ (j₁ j₂ : n),
          rcmkfUpdateCov (meanStackedMeasMatrix H Ph) PpredMulti
              (multiTargetEffectiveMeasCov H Ph Rk ExxTarget) (τ, j₁) (τ, j₂) = Ppred τ j₁ j₂) ∧
        blockInversionComplexity (R 0) 0 (Fintype.card m) =
          unsharedKFInversionComplexity (R 0) (Fintype.card m) ∧
        unsharedKFInversionComplexity (R 0) (Fintype.card m) = R 0 * (Fintype.card m) ^ 3 := by
  have hmin : ∀ (τ : Fin T) s r, c τ.succ (sStar τ) (rStar τ) ≤ c τ.succ s r := by
    intro τ s r; by_cases h : (s, r) = (sStar τ, rStar τ)
    · rcases Prod.mk.injEq s r (sStar τ) (rStar τ) |>.mp h with ⟨rfl, rfl⟩; exact le_rfl
    · exact (hstrict τ s r h).le
  obtain ⟨hlpOpt, hipOpt, τOfMeas, hτ, hτUniq, hDecStar⟩ :=
    corollary_1_of_proposition_3 c ρStar hip sStar rStar hone hmin hc₀ hCovMeas
      H Fk Qk Rk PTarget ExxTarget
  refine ⟨hlpOpt, hipOpt, τOfMeas, hτ, hτUniq, fun ρ hρOpt ↦ ?_⟩
  have hEq := proposition_3_unique_confirmed_targets c hip sStar rStar hone hstrict hc₀ hρOpt
  have hPhEq := measAssocProbOption_eq_of_confirmed_eq hEq
  have hPfEq := modelAssocProbConfirmed_eq_of_confirmed_eq hEq
  refine ⟨hEq, ?_⟩
  simpa only [hPhEq, hPfEq] using hDecStar

end Proposition3ToCorollary1

/-! ### Part 5: Concrete Non-Degenerate 2-Target, 2-Measurement, 2-Model Witness -/

section ConcreteTwoTargetWitness

/-- Distinct positive-definite `2 × 2` measurement noise covariances `I₂` and `2 I₂`. -/
def concreteTwoTargetRk : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | 1 => (2 : ℝ) • 1

/-- Definitional expansion of `concreteTwoTargetRk`. -/
theorem concreteTwoTargetRk_def :
    concreteTwoTargetRk = fun r : Fin 2 ↦ match r with | 0 => 1 | 1 => (2 : ℝ) • 1 := by
  funext r; fin_cases r <;> unfold concreteTwoTargetRk <;> rfl

/-- Evaluation of `concreteTwoTargetRk` at `0`. -/
@[simp] theorem concreteTwoTargetRk_zero : concreteTwoTargetRk 0 = 1 := by
  unfold concreteTwoTargetRk; rfl

/-- Evaluation of `concreteTwoTargetRk` at `1`. -/
@[simp] theorem concreteTwoTargetRk_one : concreteTwoTargetRk 1 = (2 : ℝ) • 1 := by
  unfold concreteTwoTargetRk; rfl

/-- Distinct prior `4 × 4` error covariances `I₄` and `2 I₄` for the two confirmed targets. -/
def concreteTwoTargetPTarget : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => 1
  | 1 => (2 : ℝ) • 1

/-- Definitional expansion of `concreteTwoTargetPTarget`. -/
theorem concreteTwoTargetPTarget_def :
    concreteTwoTargetPTarget = fun τ : Fin 2 ↦ match τ with | 0 => 1 | 1 => (2 : ℝ) • 1 := by
  funext τ; fin_cases τ <;> unfold concreteTwoTargetPTarget <;> rfl

/-- Evaluation of `concreteTwoTargetPTarget` at `0`. -/
@[simp] theorem concreteTwoTargetPTarget_zero : concreteTwoTargetPTarget 0 = 1 := by
  unfold concreteTwoTargetPTarget; rfl

/-- Evaluation of `concreteTwoTargetPTarget` at `1`. -/
@[simp] theorem concreteTwoTargetPTarget_one : concreteTwoTargetPTarget 1 = (2 : ℝ) • 1 := by
  unfold concreteTwoTargetPTarget; rfl

/-- Distinct second-moment `4 × 4` matrices for the two confirmed targets. -/
def concreteTwoTargetExxTarget : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => initialStateSecondMoment ![100, -10, 200, 0] 1
  | 1 => initialStateSecondMoment ![-50, 5, 120, -8] ((2 : ℝ) • 1)

/-- Definitional expansion of `concreteTwoTargetExxTarget`. -/
theorem concreteTwoTargetExxTarget_def :
    concreteTwoTargetExxTarget = fun τ : Fin 2 ↦ match τ with
      | 0 => initialStateSecondMoment ![100, -10, 200, 0] 1
      | 1 => initialStateSecondMoment ![-50, 5, 120, -8] ((2 : ℝ) • 1) := by
  funext τ; fin_cases τ <;> unfold concreteTwoTargetExxTarget <;> rfl

/-- Evaluation of `concreteTwoTargetExxTarget` at `0`. -/
@[simp] theorem concreteTwoTargetExxTarget_zero :
    concreteTwoTargetExxTarget 0 = initialStateSecondMoment ![100, -10, 200, 0] 1 := by
  unfold concreteTwoTargetExxTarget; rfl

/-- Evaluation of `concreteTwoTargetExxTarget` at `1`. -/
@[simp] theorem concreteTwoTargetExxTarget_one :
    concreteTwoTargetExxTarget 1 =
      initialStateSecondMoment ![-50, 5, 120, -8] ((2 : ℝ) • 1) := by
  unfold concreteTwoTargetExxTarget; rfl

private theorem concreteTwoTargetRk_posDef (r : Fin 2) : (concreteTwoTargetRk r).PosDef := by
  fin_cases r
  · simpa using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
  · simpa using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul
      (by norm_num : (0 : ℝ) < 2)

private theorem concreteTwoTargetPTarget_posSemidef (τ : Fin 2) :
    (concreteTwoTargetPTarget τ).PosSemidef := by
  fin_cases τ
  · simpa using (PosSemidef.one : (1 : Matrix (Fin 4) (Fin 4) ℝ).PosSemidef)
  · exact ((PosDef.one : (1 : Matrix (Fin 4) (Fin 4) ℝ).PosDef).smul
      (by norm_num : (0 : ℝ) < 2)).posSemidef

/-- **End-to-End Concrete Witness (`T = 2, N = 0, S 0 = 2, R 0 = 2`, 4D CV/CT).** -/
theorem corollary_1_concrete_two_target_witness :
    IsLPOptimal witnessCost witnessBinaryIP ∧
    IsIPOptimal witnessCost witnessBinaryIP ∧
    (∀ ρ : HypothesisMap 2 1 witnessS witnessR, IsLPOptimal witnessCost ρ →
      (∀ (τ : Fin 2) s r, ρ τ.succ s r = witnessBinaryIP τ.succ s r) ∧
      let Ph := measAssocProbOption ρ
      let Pf := modelAssocProbConfirmed ρ
      let PpredFn : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
        ![rcmkfPredCov (cvTransitionMatrix 1) (concreteTwoTargetPTarget 0)
            (processNoiseCov 1 (1 / 100)),
          rcmkfPredCov (ctTransitionMatrix 1 1) (concreteTwoTargetPTarget 1)
            (processNoiseCov 1 4)]
      let PpredMulti := rcmkfPredCov
        (meanMultiTargetStateMatrix Pf benchmarkModelMatrices)
        (blockDiagRect concreteTwoTargetPTarget)
        (multiTargetEffectiveProcessCov Pf benchmarkModelMatrices benchmarkProcessCovs
          concreteTwoTargetExxTarget)
      meanTargetStateMatrix Pf benchmarkModelMatrices 0 = cvTransitionMatrix 1 ∧
      meanTargetStateMatrix Pf benchmarkModelMatrices 1 = ctTransitionMatrix 1 1 ∧
      targetEffectiveProcessCov Pf benchmarkModelMatrices benchmarkProcessCovs
          concreteTwoTargetExxTarget 0 = processNoiseCov 1 (1 / 100) ∧
      targetEffectiveProcessCov Pf benchmarkModelMatrices benchmarkProcessCovs
          concreteTwoTargetExxTarget 1 = processNoiseCov 1 4 ∧
      PpredMulti = blockDiagRect PpredFn ∧
      multiTargetEffectiveMeasCov kinematicMeasMatrix Ph concreteTwoTargetRk
          concreteTwoTargetExxTarget = blockDiagRect concreteTwoTargetRk ∧
      rcmkfInnovCov (meanStackedMeasMatrix kinematicMeasMatrix Ph) PpredMulti
          (multiTargetEffectiveMeasCov kinematicMeasMatrix Ph concreteTwoTargetRk
            concreteTwoTargetExxTarget) =
        blockDiagRect (fun r ↦
          kinematicMeasMatrix * PpredFn r * kinematicMeasMatrixᵀ + concreteTwoTargetRk r) ∧
      (∀ r : Fin 2,
        (kinematicMeasMatrix * PpredFn r * kinematicMeasMatrixᵀ + concreteTwoTargetRk r).PosDef) ∧
      (rcmkfInnovCov (meanStackedMeasMatrix kinematicMeasMatrix Ph) PpredMulti
          (multiTargetEffectiveMeasCov kinematicMeasMatrix Ph concreteTwoTargetRk
            concreteTwoTargetExxTarget)).pinv =
        blockDiagRect (fun r ↦
          (kinematicMeasMatrix * PpredFn r * kinematicMeasMatrixᵀ +
            concreteTwoTargetRk r).pinv) ∧
      rcmkfUpdateCov (meanStackedMeasMatrix kinematicMeasMatrix Ph) PpredMulti
          (multiTargetEffectiveMeasCov kinematicMeasMatrix Ph concreteTwoTargetRk
            concreteTwoTargetExxTarget) =
        blockDiagRect (fun r ↦
          rcmkfUpdateCov kinematicMeasMatrix (PpredFn r) (concreteTwoTargetRk r))) ∧
    blockInversionComplexity 2 0 2 = 16 ∧
    fullInversionComplexity 2 2 = 64 ∧
    blockInversionComplexity 2 0 2 < fullInversionComplexity 2 2 := by
  have hone : ∀ τ : Fin 2, witnessBinaryIP τ.succ (witnessSStar τ) (witnessRStar τ) = 1 := by
    intro τ; fin_cases τ <;> rfl
  have hstrict : ∀ (τ : Fin 2) s r, (s, r) ≠ (witnessSStar τ, witnessRStar τ) →
      witnessCost τ.succ (witnessSStar τ) (witnessRStar τ) < witnessCost τ.succ s r := by
    intro τ s r hne
    have hne0 : ¬(s 0 = witnessSStar τ 0 ∧ r 0 = witnessRStar τ 0) := by
      rintro ⟨hs0, hr0⟩; apply hne
      refine Prod.ext (funext fun n ↦ ?_) (funext fun n ↦ ?_)
      · fin_cases n; exact hs0
      · fin_cases n; exact hr0
    have hcost : ∀ (t : Fin 3) (s' : ModelTuple 1 witnessS) (r' : MeasTuple 1 witnessR),
        witnessCost t s' r' = if t = 0 then 0
          else if t = 1 then (if s' 0 = 0 ∧ r' 0 = 1 then 1 else 4)
          else (if s' 0 = 1 ∧ r' 0 = 2 then 2 else 5) := fun _ _ _ ↦ rfl
    rw [hcost τ.succ (witnessSStar τ) (witnessRStar τ), hcost τ.succ s r]
    have hstar : ∀ t : Fin 2, witnessSStar t 0 = (if t = 0 then 0 else 1) ∧
        witnessRStar t 0 = (if t = 0 then 1 else 2) := by
      intro t; fin_cases t <;> exact ⟨rfl, rfl⟩
    rw [(hstar τ).1, (hstar τ).2] at hne0 ⊢
    generalize s 0 = s0 at hne0 ⊢; generalize r 0 = r0 at hne0 ⊢
    fin_cases τ <;> fin_cases s0 <;> fin_cases r0 <;>
      (try exact False.elim (hne0 ⟨rfl, rfl⟩)) <;> norm_num
  have hCovMeas : ∀ r : Fin 2, ∃ τ : Fin 2, witnessRStar τ 0 = r.succ := by
    intro r; fin_cases r
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨hlpOpt, hipOpt, τOfMeas, hτ, _, hAll⟩ :=
    corollary_1_of_proposition_3_strict witnessCost witnessBinaryIP witnessBinaryIP_isIPFeasible
      witnessSStar witnessRStar hone hstrict (fun _ _ ↦ rfl) hCovMeas
      kinematicMeasMatrix benchmarkModelMatrices benchmarkProcessCovs
      concreteTwoTargetRk concreteTwoTargetPTarget concreteTwoTargetExxTarget
  have hTau : ∀ r : Fin 2, τOfMeas r = r := fun r ↦
    ipFeasible_firstScan_meas_injective witnessBinaryIP_isIPFeasible
      witnessSStar witnessRStar hone (hτ r) (by fin_cases r <;> rfl)
  refine ⟨hlpOpt, hipOpt, fun ρ hρOpt ↦ ?_, by decide, by decide, by decide⟩
  obtain ⟨hEq, hMod, _, _, hPMulti, hRtilde, hInnov, hPinv, _, hUpd, _, _, _, _⟩ := hAll ρ hρOpt
  dsimp only at hMod hPMulti hRtilde hInnov hPinv hUpd
  have hPpredFn :
      (fun τ : Fin 2 ↦ rcmkfPredCov (benchmarkModelMatrices (witnessSStar τ 0))
          (concreteTwoTargetPTarget τ) (benchmarkProcessCovs (witnessSStar τ 0))) =
        ![rcmkfPredCov (cvTransitionMatrix 1) (concreteTwoTargetPTarget 0)
            (processNoiseCov 1 (1 / 100)),
          rcmkfPredCov (ctTransitionMatrix 1 1) (concreteTwoTargetPTarget 1)
            (processNoiseCov 1 4)] := by
    funext τ; fin_cases τ <;> rfl
  have hPpredEq : ∀ τ : Fin 2,
      rcmkfPredCov (meanTargetStateMatrix (modelAssocProbConfirmed ρ) benchmarkModelMatrices τ)
          (concreteTwoTargetPTarget τ)
          (targetEffectiveProcessCov (modelAssocProbConfirmed ρ) benchmarkModelMatrices
            benchmarkProcessCovs concreteTwoTargetExxTarget τ) =
        (![rcmkfPredCov (cvTransitionMatrix 1) (concreteTwoTargetPTarget 0)
            (processNoiseCov 1 (1 / 100)),
          rcmkfPredCov (ctTransitionMatrix 1 1) (concreteTwoTargetPTarget 1)
            (processNoiseCov 1 4)] : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) τ := by
    intro τ; rw [(hMod τ).1, (hMod τ).2]; exact congrFun hPpredFn τ
  have hPosDef0 : (rcmkfPredCov (cvTransitionMatrix 1) (concreteTwoTargetPTarget 0)
      (processNoiseCov 1 (1 / 100))).PosSemidef :=
    posSemidef_rcmkfPredCov _ _ _ (concreteTwoTargetPTarget_posSemidef 0)
      (posSemidef_benchmarkProcessCovs 0)
  have hPosDef1 : (rcmkfPredCov (ctTransitionMatrix 1 1) (concreteTwoTargetPTarget 1)
      (processNoiseCov 1 4)).PosSemidef :=
    posSemidef_rcmkfPredCov _ _ _ (concreteTwoTargetPTarget_posSemidef 1)
      (posSemidef_benchmarkProcessCovs 1)
  have hPosInnov : ∀ r : Fin 2,
      (kinematicMeasMatrix *
          (![rcmkfPredCov (cvTransitionMatrix 1) (concreteTwoTargetPTarget 0)
              (processNoiseCov 1 (1 / 100)),
            rcmkfPredCov (ctTransitionMatrix 1 1) (concreteTwoTargetPTarget 1)
              (processNoiseCov 1 4)] : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) r *
          kinematicMeasMatrixᵀ + concreteTwoTargetRk r).PosDef := by
    intro r; fin_cases r
    · exact posDef_rcmkfInnovCov _ _ _ hPosDef0 (concreteTwoTargetRk_posDef 0)
    · exact posDef_rcmkfInnovCov _ _ _ hPosDef1 (concreteTwoTargetRk_posDef 1)
  refine ⟨hEq, (hMod 0).1, (hMod 1).1, (hMod 0).2, (hMod 1).2, ?_, hRtilde, ?_, hPosInnov, ?_, ?_⟩
  · rw [hPMulti, hPpredFn]
  · rw [hInnov]; refine congrArg blockDiagRect (funext fun r ↦ ?_); rw [hTau r, hPpredEq r]
  · rw [hPinv]; refine congrArg blockDiagRect (funext fun r ↦ ?_); rw [hTau r, hPpredEq r]
  · rw [hUpd]
    refine congrArg blockDiagRect (funext fun r ↦ ?_)
    have hr : witnessRStar r 0 = r.succ := by fin_cases r <;> rfl
    rw [hr, Fin.cases_succ, hPpredEq r]

end ConcreteTwoTargetWitness

end Papers.arxiv_2105_01379
