module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Roux, Max Zimmer, Alexandre
   d'Aspremont, Sebastian Pokutta, "Don't Be Greedy, Just Relax! Pruning LLMs via Frank-Wolfe",
   arXiv:2510.13713 (v1), https://arxiv.org/abs/2510.13713v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13713.TopK
public import Papers.arxiv_2510_13713.Polytope
public import Papers.arxiv_2510_13713.Objective
public import PaperLib.Optimization.FirstOrder.ConditionalGradient

/-!
# SparseFW Algorithms (Algorithms 1 and 2)

Formalizes Algorithm 1 (`sparseFW`) — including full-matrix and row-wise Frank–Wolfe iterates,
feasibility in `unstructuredMaskPolytope`/`cappedSimplex`, top-$k$ binary rounding, and exact
Frank–Wolfe trajectory certification (`TauCeti.IsFrankWolfeSeqOn`) — together with Algorithm 2
(`sparseFWFixed`) with fixed high-saliency weights under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13713.sparseFWIterates`, `Papers.arxiv_2510_13713.sparseFW`, and
  `Papers.arxiv_2510_13713.rowSparseFWIterates_isFrankWolfeSeqOn`: Algorithm 1 iterates,
  feasibility, top-`k` binary rounding, and exact Frank–Wolfe trajectory certification.
- `Papers.arxiv_2510_13713.fixedSaliencyMask`,
  `Papers.arxiv_2510_13713.sparseFWFixedIterates`, and
  `Papers.arxiv_2510_13713.sparseFWFixed`: Algorithm 2 fixing top `⌊k α⌋` salient entries,
  disjointness of iterates from fixed coordinates (`sparseFWFixedIterates_disjoint`), and binary
  feasibility (`sparseFWFixed_mem_binaryMaskSet`).

## Source correspondence

- `main.tex` (`alg:sparsefw`, Section 2.3,
  `alg:full-fw-extensive`, Appendix B, `arXiv:2510.13713v1`).
-/

public section

namespace Papers.arxiv_2510_13713

open scoped BigOperators Matrix

section SparseFWAlgorithm

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Iterates `(M_t)_{t ≥ 0}` of Algorithm 1 (`SparseFW`) with open-loop step sizes
`η_t = 2 / (t + 2)` starting from `M₀`. -/
noncomputable def sparseFWIterates (W : Matrix m n ℝ) (X : Matrix n p ℝ) (k : ℕ)
    (M₀ : Matrix m n ℝ) : ℕ → Matrix m n ℝ
  | 0 => M₀
  | t + 1 =>
    let Mₜ := sparseFWIterates W X k M₀ t
    let η := TauCeti.frankWolfeStepSize t
    let Vₜ := matrixLMO k (pruningLossGrad W Mₜ X)
    (1 - η) • Mₜ + η • Vₜ

/-- Base iterate `sparseFWIterates W X k M₀ 0 = M₀`. -/
@[simp]
theorem sparseFWIterates_zero (W : Matrix m n ℝ) (X : Matrix n p ℝ) (k : ℕ)
    (M₀ : Matrix m n ℝ) :
    sparseFWIterates W X k M₀ 0 = M₀ := by
  unfold sparseFWIterates
  rfl

/-- Inductive step of `sparseFWIterates`. -/
theorem sparseFWIterates_succ (W : Matrix m n ℝ) (X : Matrix n p ℝ) (k : ℕ)
    (M₀ : Matrix m n ℝ) (t : ℕ) :
    sparseFWIterates W X k M₀ (t + 1) =
      let Mₜ := sparseFWIterates W X k M₀ t
      let η := TauCeti.frankWolfeStepSize t
      let Vₜ := matrixLMO k (pruningLossGrad W Mₜ X)
      (1 - η) • Mₜ + η • Vₜ := by
  cases t <;> unfold sparseFWIterates <;> rfl

/-- Every iterate `sparseFWIterates W X k M₀ t` remains in `unstructuredMaskPolytope m n k`
whenever `M₀ ∈ unstructuredMaskPolytope m n k`. -/
theorem sparseFWIterates_mem (W : Matrix m n ℝ) (X : Matrix n p ℝ) (k : ℕ)
    {M₀ : Matrix m n ℝ} (hM₀ : M₀ ∈ unstructuredMaskPolytope m n k) (t : ℕ) :
    sparseFWIterates W X k M₀ t ∈ unstructuredMaskPolytope m n k := by
  induction t with
  | zero => exact hM₀
  | succ t ih =>
    rw [sparseFWIterates_succ]
    exact convex_unstructuredMaskPolytope k ih
      (matrixLMO_mem_unstructuredMaskPolytope k _)
      (sub_nonneg.2 (TauCeti.frankWolfeStepSize_le_one t))
      (TauCeti.frankWolfeStepSize_nonneg t)
      (sub_add_cancel 1 _)

/-- Output mask of Algorithm 1 (`SparseFW`) after `T` iterations, obtained by top-`k` binary
thresholding of `sparseFWIterates W X k M₀ T`. -/
noncomputable def sparseFW (W : Matrix m n ℝ) (X : Matrix n p ℝ) (k T : ℕ)
    (M₀ : Matrix m n ℝ) : Matrix m n ℝ :=
  let MT := sparseFWIterates W X k M₀ T
  Matrix.of fun i j ↦ topKIndicator k (fun q : m × n ↦ MT q.1 q.2) (i, j)

/-- Entry evaluation for `sparseFW`. -/
@[simp, grind =]
theorem sparseFW_apply (W : Matrix m n ℝ) (X : Matrix n p ℝ) (k T : ℕ)
    (M₀ : Matrix m n ℝ) (i : m) (j : n) :
    sparseFW W X k T M₀ i j =
      topKIndicator k (fun q : m × n ↦ sparseFWIterates W X k M₀ T q.1 q.2) (i, j) := by
  unfold sparseFW
  rfl

/-- `sparseFW W X k T M₀` always belongs to `binaryMaskSet m n k`. -/
theorem sparseFW_mem_binaryMaskSet (W : Matrix m n ℝ) (X : Matrix n p ℝ) (k T : ℕ)
    (M₀ : Matrix m n ℝ) :
    sparseFW W X k T M₀ ∈ binaryMaskSet m n k := by
  refine ⟨fun i j ↦ topKIndicator_binary k _ (i, j), ?_⟩
  simp_rw [sparseFW_apply]
  rw [← Fintype.sum_prod_type]
  exact (topKIndicator_mem_cappedSimplex (m × n) k _).2

/-- When `k ≤ Fintype.card m * Fintype.card n`, `sparseFW W X k T M₀` has exactly `k` ones. -/
theorem sparseFW_sum_entries_of_le (W : Matrix m n ℝ) (X : Matrix n p ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card m * Fintype.card n) (T : ℕ) (M₀ : Matrix m n ℝ) :
    ∑ i : m, ∑ j : n, sparseFW W X k T M₀ i j = (k : ℝ) := by
  simp_rw [sparseFW_apply]
  rw [← Fintype.sum_prod_type]
  have hk' : k ≤ Fintype.card (m × n) := by simpa [Fintype.card_prod] using hk
  exact sum_topKIndicator_of_le hk' _

/-- Row-wise Frank–Wolfe iterates `(m_t)_{t ≥ 0}` for a single weight row `w : n → ℝ` on
`cappedSimplex n k`. -/
noncomputable def rowSparseFWIterates (w : n → ℝ) (X : Matrix n p ℝ) (k : ℕ)
    (m₀ : n → ℝ) : ℕ → (n → ℝ)
  | 0 => m₀
  | t + 1 =>
    let mₜ := rowSparseFWIterates w X k m₀ t
    let η := TauCeti.frankWolfeStepSize t
    let vₜ := lmoVec k (rowPruningLossGrad w mₜ X)
    (1 - η) • mₜ + η • vₜ

/-- Base iterate `rowSparseFWIterates w X k m₀ 0 = m₀`. -/
@[simp]
theorem rowSparseFWIterates_zero (w : n → ℝ) (X : Matrix n p ℝ) (k : ℕ) (m₀ : n → ℝ) :
    rowSparseFWIterates w X k m₀ 0 = m₀ := by
  unfold rowSparseFWIterates
  rfl

/-- Inductive step of `rowSparseFWIterates`. -/
theorem rowSparseFWIterates_succ (w : n → ℝ) (X : Matrix n p ℝ) (k : ℕ) (m₀ : n → ℝ) (t : ℕ) :
    rowSparseFWIterates w X k m₀ (t + 1) =
      let mₜ := rowSparseFWIterates w X k m₀ t
      let η := TauCeti.frankWolfeStepSize t
      let vₜ := lmoVec k (rowPruningLossGrad w mₜ X)
      (1 - η) • mₜ + η • vₜ := by
  cases t <;> unfold rowSparseFWIterates <;> rfl

/-- Every iterate `rowSparseFWIterates w X k m₀ t` remains in `cappedSimplex n k` whenever
`m₀ ∈ cappedSimplex n k`. -/
theorem rowSparseFWIterates_mem (w : n → ℝ) (X : Matrix n p ℝ) (k : ℕ)
    {m₀ : n → ℝ} (hm₀ : m₀ ∈ cappedSimplex n k) (t : ℕ) :
    rowSparseFWIterates w X k m₀ t ∈ cappedSimplex n k := by
  induction t with
  | zero => exact hm₀
  | succ t ih =>
    rw [rowSparseFWIterates_succ]
    exact convex_cappedSimplex n k ih
      (lmoVec_mem_cappedSimplex k _)
      (sub_nonneg.2 (TauCeti.frankWolfeStepSize_le_one t))
      (TauCeti.frankWolfeStepSize_nonneg t)
      (sub_add_cancel 1 _)

/-- **Exact Frank–Wolfe trajectory certification.** Whenever `m₀ ∈ cappedSimplex n k`,
`rowSparseFWIterates w X k m₀` is an exact (`δ = 0`) conditional-gradient sequence
`TauCeti.IsFrankWolfeSeqOn` on `cappedSimplex n k` driven by `rowPruningLossGrad w · X`. -/
theorem rowSparseFWIterates_isFrankWolfeSeqOn (w : n → ℝ) (X : Matrix n p ℝ) (k : ℕ)
    (Ccurv : ℝ) {m₀ : n → ℝ} (hm₀ : m₀ ∈ cappedSimplex n k) :
    TauCeti.IsFrankWolfeSeqOn (cappedSimplex n k) Ccurv 0
      (fun y ↦ dotProductBilin ℝ ℝ (rowPruningLossGrad w y X))
      (rowSparseFWIterates w X k m₀) := by
  rw [TauCeti.isFrankWolfeSeqOn_iff]
  refine ⟨rowSparseFWIterates_mem w X k hm₀, fun t ↦ ?_⟩
  set mₜ := rowSparseFWIterates w X k m₀ t
  set g := rowPruningLossGrad w mₜ X
  refine ⟨lmoVec k g, lmoVec_mem_cappedSimplex k g, rfl, fun z hz ↦ ?_⟩
  simp only [dotProductBilin_apply_apply, dotProduct_sub]
  have hinner : ∑ i : n, lmoVec k g i * g i ≤ ∑ i : n, z i * g i :=
    lmoVec_inner_le k g hz
  have hdot : g ⬝ᵥ lmoVec k g ≤ g ⬝ᵥ z := by
    simp only [dotProduct]
    have h1 : (∑ i : n, g i * lmoVec k g i) = ∑ i : n, lmoVec k g i * g i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h2 : (∑ i : n, g i * z i) = ∑ i : n, z i * g i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith
  have hzero : (1 / 2 : ℝ) * TauCeti.frankWolfeStepSize t * 0 * Ccurv = 0 := by ring
  linarith

end SparseFWAlgorithm

section SparseFWFixedAlgorithm

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Binary preservation mask `Mbar` selecting the `kKeep` entries with largest warm-start
saliency scores in `S`. -/
noncomputable def fixedSaliencyMask (S : Matrix m n ℝ) (kKeep : ℕ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ topKIndicator kKeep (fun q : m × n ↦ S q.1 q.2) (i, j)

/-- Entry evaluation for `fixedSaliencyMask`. -/
@[simp, grind =]
theorem fixedSaliencyMask_apply (S : Matrix m n ℝ) (kKeep : ℕ) (i : m) (j : n) :
    fixedSaliencyMask S kKeep i j = topKIndicator kKeep (fun q : m × n ↦ S q.1 q.2) (i, j) := by
  unfold fixedSaliencyMask
  rfl

/-- Every entry of `fixedSaliencyMask S kKeep` is binary (`0` or `1`). -/
theorem fixedSaliencyMask_binary (S : Matrix m n ℝ) (kKeep : ℕ) (i : m) (j : n) :
    fixedSaliencyMask S kKeep i j = 0 ∨ fixedSaliencyMask S kKeep i j = 1 :=
  topKIndicator_binary kKeep _ (i, j)

/-- Iterates `(M_t)_{t ≥ 0}` of Algorithm 2 (`SparseFW` with fixed high-saliency weights):
starts at `0` and queries `matrixLMO kNew` on the masked gradient
`pruningLossGrad W M_t X ⊙ (1 - Mbar)`. -/
noncomputable def sparseFWFixedIterates (W S : Matrix m n ℝ) (X : Matrix n p ℝ)
    (kKeep kNew : ℕ) : ℕ → Matrix m n ℝ
  | 0 => 0
  | t + 1 =>
    let Mₜ := sparseFWFixedIterates W S X kKeep kNew t
    let Mbar := fixedSaliencyMask S kKeep
    let G_unfixed := pruningLossGrad W Mₜ X ⊙ Matrix.of (fun i j ↦ 1 - Mbar i j)
    let η := TauCeti.frankWolfeStepSize t
    (1 - η) • Mₜ + η • matrixLMO kNew G_unfixed

/-- Base iterate `sparseFWFixedIterates W S X kKeep kNew 0 = 0`. -/
@[simp]
theorem sparseFWFixedIterates_zero (W S : Matrix m n ℝ) (X : Matrix n p ℝ) (kKeep kNew : ℕ) :
    sparseFWFixedIterates W S X kKeep kNew 0 = 0 := by
  unfold sparseFWFixedIterates
  rfl

/-- Inductive step of `sparseFWFixedIterates`. -/
theorem sparseFWFixedIterates_succ (W S : Matrix m n ℝ) (X : Matrix n p ℝ)
    (kKeep kNew : ℕ) (t : ℕ) :
    sparseFWFixedIterates W S X kKeep kNew (t + 1) =
      let Mₜ := sparseFWFixedIterates W S X kKeep kNew t
      let Mbar := fixedSaliencyMask S kKeep
      let G_unfixed := pruningLossGrad W Mₜ X ⊙ Matrix.of (fun i j ↦ 1 - Mbar i j)
      let η := TauCeti.frankWolfeStepSize t
      (1 - η) • Mₜ + η • matrixLMO kNew G_unfixed := by
  cases t <;> unfold sparseFWFixedIterates <;> rfl

/-- Every iterate `sparseFWFixedIterates W S X kKeep kNew t` vanishes on all coordinates fixed
by `fixedSaliencyMask S kKeep`. -/
theorem sparseFWFixedIterates_disjoint (W S : Matrix m n ℝ) (X : Matrix n p ℝ)
    (kKeep kNew : ℕ) {i : m} {j : n} (hfix : fixedSaliencyMask S kKeep i j = 1) (t : ℕ) :
    sparseFWFixedIterates W S X kKeep kNew t i j = 0 := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sparseFWFixedIterates_succ]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ih, mul_zero, zero_add]
    have hg0 :
        (pruningLossGrad W (sparseFWFixedIterates W S X kKeep kNew t) X ⊙
          Matrix.of fun i' j' ↦ 1 - fixedSaliencyMask S kKeep i' j') i j = 0 := by
      simp only [Matrix.hadamard_apply, Matrix.of_apply, hfix, sub_self, mul_zero]
    have hlmo0 :
        matrixLMO kNew
          (pruningLossGrad W (sparseFWFixedIterates W S X kKeep kNew t) X ⊙
            Matrix.of fun i' j' ↦ 1 - fixedSaliencyMask S kKeep i' j') i j = 0 := by
      rw [matrixLMO_apply, lmoVec_apply]
      have hnot :
          ¬ ((i, j) ∈
              topKSet kNew
                (fun q : m × n ↦
                  -(pruningLossGrad W (sparseFWFixedIterates W S X kKeep kNew t) X ⊙
                    Matrix.of fun i' j' ↦ 1 - fixedSaliencyMask S kKeep i' j') q.1 q.2) ∧
            (pruningLossGrad W (sparseFWFixedIterates W S X kKeep kNew t) X ⊙
              Matrix.of fun i' j' ↦ 1 - fixedSaliencyMask S kKeep i' j') i j < 0) := by
        rw [hg0]
        exact fun h ↦ lt_irrefl (0 : ℝ) h.2
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
    rw [hlmo0, mul_zero]

/-- Output mask of Algorithm 2 (`SparseFW` with fixed high-saliency ratio `α ∈ [0, 1]`):
fixes `kKeep = ⌊k α⌋` entries with highest saliency `S`, runs `T` Frank–Wolfe steps with budget
`kNew = ⌊k (1 - α)⌋` on unfixed entries, rounds the top `kNew` unfixed entries, and returns
`MStar + Mbar`. -/
noncomputable def sparseFWFixed (W S : Matrix m n ℝ) (X : Matrix n p ℝ) (k : ℕ) (α : ℝ)
    (T : ℕ) : Matrix m n ℝ := by
  classical
  let kKeep := Nat.floor ((k : ℝ) * α)
  let kNew := Nat.floor ((k : ℝ) * (1 - α))
  let Mbar := fixedSaliencyMask S kKeep
  let MT := sparseFWFixedIterates W S X kKeep kNew T
  let MStar := Matrix.of fun i j ↦
    if Mbar i j = 0 then
      topKIndicator kNew (fun q : m × n ↦ if Mbar q.1 q.2 = 0 then MT q.1 q.2 else -1) (i, j)
    else 0
  exact MStar + Mbar

/-- When `α ∈ [0, 1]`, `sparseFWFixed W S X k α T` belongs to `binaryMaskSet m n k`. -/
theorem sparseFWFixed_mem_binaryMaskSet (W S : Matrix m n ℝ) (X : Matrix n p ℝ)
    (k : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) :
    sparseFWFixed W S X k α T ∈ binaryMaskSet m n k := by
  classical
  unfold sparseFWFixed
  dsimp only
  set kKeep := Nat.floor ((k : ℝ) * α)
  set kNew := Nat.floor ((k : ℝ) * (1 - α))
  set Mbar := fixedSaliencyMask S kKeep
  set MT := sparseFWFixedIterates W S X kKeep kNew T
  set score : m × n → ℝ := fun q ↦ if Mbar q.1 q.2 = 0 then MT q.1 q.2 else -1
  set MStar : Matrix m n ℝ := Matrix.of fun i j ↦
    if Mbar i j = 0 then topKIndicator kNew score (i, j) else 0
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp only [Matrix.add_apply, MStar, Matrix.of_apply]
    rcases fixedSaliencyMask_binary S kKeep i j with h0 | h1
    · have hb : Mbar i j = 0 := h0
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hb)), hb, add_zero]
      exact topKIndicator_binary kNew score (i, j)
    · have hb : Mbar i j = 1 := h1
      have hne : Mbar i j ≠ 0 := by rw [hb]; exact one_ne_zero
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), hb, zero_add]
      exact Or.inr rfl
  · have hMStar_le : ∀ i : m, ∀ j : n, MStar i j ≤ topKIndicator kNew score (i, j) := by
      intro i j
      simp only [MStar, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · exact (topKIndicator_mem_Icc kNew score (i, j)).1
    have hsum_MStar : ∑ i : m, ∑ j : n, MStar i j ≤ (kNew : ℝ) := by
      calc
        ∑ i : m, ∑ j : n, MStar i j ≤
            ∑ i : m, ∑ j : n, topKIndicator kNew score (i, j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hMStar_le i j
        _ = ∑ q : m × n, topKIndicator kNew score q := (Fintype.sum_prod_type _).symm
        _ = (min kNew (Fintype.card (m × n)) : ℝ) := sum_topKIndicator kNew score
        _ ≤ (kNew : ℝ) := by exact_mod_cast Nat.min_le_left kNew (Fintype.card (m × n))
    have hsum_Mbar : ∑ i : m, ∑ j : n, Mbar i j ≤ (kKeep : ℝ) := by
      calc
        ∑ i : m, ∑ j : n, Mbar i j =
            ∑ i : m, ∑ j : n, topKIndicator kKeep (fun q : m × n ↦ S q.1 q.2) (i, j) := by
          simp_rw [Mbar, fixedSaliencyMask_apply]
        _ = ∑ q : m × n, topKIndicator kKeep (fun q : m × n ↦ S q.1 q.2) q :=
          (Fintype.sum_prod_type _).symm
        _ = (min kKeep (Fintype.card (m × n)) : ℝ) := sum_topKIndicator kKeep _
        _ ≤ (kKeep : ℝ) := by exact_mod_cast Nat.min_le_left kKeep (Fintype.card (m × n))
    have hkKeep_le : (kKeep : ℝ) ≤ (k : ℝ) * α :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) hα.1)
    have hkNew_le : (kNew : ℝ) ≤ (k : ℝ) * (1 - α) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.2 hα.2))
    calc
      ∑ i : m, ∑ j : n, (MStar + Mbar) i j =
          ∑ i : m, ∑ j : n, MStar i j + ∑ i : m, ∑ j : n, Mbar i j := by
        simp [Finset.sum_add_distrib]
      _ ≤ (kNew : ℝ) + (kKeep : ℝ) := add_le_add hsum_MStar hsum_Mbar
      _ ≤ (k : ℝ) * (1 - α) + (k : ℝ) * α := add_le_add hkNew_le hkKeep_le
      _ = (k : ℝ) := by ring

end SparseFWFixedAlgorithm

end Papers.arxiv_2510_13713
