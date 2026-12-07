module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/


public import Papers.arxiv_1605_09116.ProximalSolvers

/-!
# Discrete Hybrid Total Variation Splitting, Existence, and Uniqueness

Formalization under standard Lean axioms of the discrete hybrid total variation segmentation energy
(Eq. `(3.12)`), the auxiliary variable-splitting formulation (Eq. `(3.13)`), and Remark 3.1
existence and strict uniqueness under `ker(A) = {0}` from Baoli Shi, Zhi-Feng Pang, and Jing Xu,
*Image segmentation based on the hybrid total variation model and the K-means clustering strategy*
(`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.discreteHybridTVFiniteObj`,
  `Papers.arxiv_1605_09116.discreteHybridTVObj`: discrete hybrid total variation objective
  (Eq. `(3.12)`).
- `Papers.arxiv_1605_09116.discreteSplitFiniteObj`,
  `Papers.arxiv_1605_09116.discreteSplitObj`,
  `Papers.arxiv_1605_09116.IsDiscreteSplitSolution`,
  `Papers.arxiv_1605_09116.isDiscreteSplitSolution_iff`: constrained variable-splitting problem
  (Eq. `(3.13)`) and exact equivalence with Eq. `(3.12)`.
- `Papers.arxiv_1605_09116.ker_mulVec_inter_ker_grad_hess_eq_zero`,
  `Papers.arxiv_1605_09116.existsUnique_minimizer_discreteHybridTV`,
  `Papers.arxiv_1605_09116.existsUnique_isDiscreteSplitSolution`: Remark 3.1 kernel triviality,
  global existence, and strict uniqueness under `Function.Injective A.mulVecLin`.

## Source correspondence

Anchored to `arXiv:1605.09116v1`: Section 3.2 (Eqs. `(3.12)`, `(3.13)`, lines 297–317, and
Remark 3.1 lines 457–459).

## Formalization notes

See `PeriodicOperators.lean` and `FFTSolver.lean` for the Remark 3.1 periodic kernel counterexample
(`exists_nonzero_const_mem_ker_grad_hess`) and the data-fidelity factor `α > 0` unifying
Eq. `(3.12)` (`α = 2`) with Eqs. `(3.21)` / `(3.17a)` (`α = 1`).
-/

public section

namespace Papers.arxiv_1605_09116

open Set Filter Topology
open scoped BigOperators InnerProductSpace Matrix


section OperatorLinearity
variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Additivity of the periodic discrete gradient `discreteGrad`. -/
theorem discreteGrad_add (u v : Fin m × Fin n → ℝ) :
    discreteGrad (u + v) = discreteGrad u + discreteGrad v := by
  ext p l; simp [discreteGrad_apply, Matrix.mulVec_add]

/-- Scalar-multiplication linearity of `discreteGrad`. -/
theorem discreteGrad_smul (c : ℝ) (u : Fin m × Fin n → ℝ) :
    discreteGrad (c • u) = c • discreteGrad u := by
  ext p l; simp [discreteGrad_apply, Matrix.mulVec_smul]

/-- Subtraction linearity of `discreteGrad`. -/
theorem discreteGrad_sub (u v : Fin m × Fin n → ℝ) :
    discreteGrad (u - v) = discreteGrad u - discreteGrad v := by
  rw [sub_eq_add_neg, discreteGrad_add, show -v = (-1 : ℝ) • v by simp, discreteGrad_smul]
  ext p l; simp; ring

/-- Constant images have zero periodic discrete gradient. -/
theorem discreteGrad_const (c : ℝ) : discreteGrad (fun _ : Fin m × Fin n ↦ c) = 0 := by
  ext p l; fin_cases l <;> simp [discreteGrad_apply]

/-- Additivity of the periodic discrete Hessian `discreteHess`. -/
theorem discreteHess_add (u v : Fin m × Fin n → ℝ) :
    discreteHess (u + v) = discreteHess u + discreteHess v := by
  ext p l; simp [discreteHess_apply, Matrix.mulVec_add]

/-- Scalar-multiplication linearity of `discreteHess`. -/
theorem discreteHess_smul (c : ℝ) (u : Fin m × Fin n → ℝ) :
    discreteHess (c • u) = c • discreteHess u := by
  ext p l; simp [discreteHess_apply, Matrix.mulVec_smul]

/-- Subtraction linearity of `discreteHess`. -/
theorem discreteHess_sub (u v : Fin m × Fin n → ℝ) :
    discreteHess (u - v) = discreteHess u - discreteHess v := by
  rw [sub_eq_add_neg, discreteHess_add, show -v = (-1 : ℝ) • v by simp, discreteHess_smul]
  ext p l; simp; ring

/-- Constant images have zero periodic discrete Hessian. -/
theorem discreteHess_const (c : ℝ) : discreteHess (fun _ : Fin m × Fin n ↦ c) = 0 := by
  ext p l; fin_cases l <;> simp [discreteHess_apply, ← Matrix.mulVec_mulVec]

/-- Additivity of `discreteDiv`. -/
theorem discreteDiv_add (ρ₁ ρ₂ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) :
    discreteDiv (ρ₁ + ρ₂) = discreteDiv ρ₁ + discreteDiv ρ₂ := by
  have hsum : -discreteDiv (ρ₁ + ρ₂) = -discreteDiv ρ₁ + -discreteDiv ρ₂ := by
    rw [neg_discreteDiv_eq_sum_transpose, neg_discreteDiv_eq_sum_transpose,
      neg_discreteDiv_eq_sum_transpose, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← Matrix.mulVec_add]; rfl
  ext p; have hp := congrFun hsum p; simp only [Pi.neg_apply, Pi.add_apply] at hp ⊢; linarith

/-- Scalar-multiplication linearity of `discreteDiv`. -/
theorem discreteDiv_smul (c : ℝ) (ρ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) :
    discreteDiv (c • ρ) = c • discreteDiv ρ := by
  have hsc : -discreteDiv (c • ρ) = c • (-discreteDiv ρ) := by
    rw [neg_discreteDiv_eq_sum_transpose, neg_discreteDiv_eq_sum_transpose, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← Matrix.mulVec_smul]; rfl
  ext p; have hp := congrFun hsc p
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢; linarith

/-- Subtraction linearity of `discreteDiv`. -/
theorem discreteDiv_sub (ρ₁ ρ₂ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) :
    discreteDiv (ρ₁ - ρ₂) = discreteDiv ρ₁ - discreteDiv ρ₂ := by
  rw [sub_eq_add_neg, discreteDiv_add, show -ρ₂ = (-1 : ℝ) • ρ₂ by ext p l; simp, discreteDiv_smul]
  ext p; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- Additivity of `discreteDiv2`. -/
theorem discreteDiv2_add (w₁ w₂ : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)) :
    discreteDiv2 (w₁ + w₂) = discreteDiv2 w₁ + discreteDiv2 w₂ := by
  rw [discreteDiv2_def, discreteDiv2_def, discreteDiv2_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← Matrix.mulVec_add]; rfl

/-- Scalar-multiplication linearity of `discreteDiv2`. -/
theorem discreteDiv2_smul (c : ℝ) (w : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)) :
    discreteDiv2 (c • w) = c • discreteDiv2 w := by
  rw [discreteDiv2_def, discreteDiv2_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← Matrix.mulVec_smul]; rfl

/-- Subtraction linearity of `discreteDiv2`. -/
theorem discreteDiv2_sub (w₁ w₂ : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)) :
    discreteDiv2 (w₁ - w₂) = discreteDiv2 w₁ - discreteDiv2 w₂ := by
  rw [sub_eq_add_neg, discreteDiv2_add, show -w₂ = (-1 : ℝ) • w₂ by ext p l; simp,
    discreteDiv2_smul]
  ext p; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

end OperatorLinearity

section SplitObjectives

/-- Finite-valued part of the variable-splitting objective (Eq. `(3.13)`). -/
noncomputable def discreteSplitFiniteObj {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ) (α lam γ : ℝ)
    (g : Fin m × Fin n → ℝ) (q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (α / 2) * (∑ p, (f p - (A *ᵥ g) p) ^ 2) + (∑ p, lam * (1 - ω p) * ‖q p‖) +
    (∑ p, γ * ω p * ‖v p‖)

@[simp, grind =] lemma discreteSplitFiniteObj_apply {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ) (α lam γ : ℝ)
    (g : Fin m × Fin n → ℝ) (q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) :
    discreteSplitFiniteObj A f ω α lam γ g q v =
      (α / 2) * (∑ p, (f p - (A *ᵥ g) p) ^ 2) + (∑ p, lam * (1 - ω p) * ‖q p‖) +
        (∑ p, γ * ω p * ‖v p‖) := by rfl

/-- Extended-real objective of the constrained variable-splitting problem (Eq. `(3.13)`). -/
noncomputable def discreteSplitObj {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ) (α lam γ ι : ℝ)
    (g : Fin m × Fin n → ℝ) (q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (z : Fin m × Fin n → ℝ) : EReal :=
  ((discreteSplitFiniteObj A f ω α lam γ g q v : ℝ) : EReal) + boxIndicatorGrid ι z

@[simp, grind =] lemma discreteSplitObj_apply {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ) (α lam γ ι : ℝ)
    (g : Fin m × Fin n → ℝ) (q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (z : Fin m × Fin n → ℝ) :
    discreteSplitObj A f ω α lam γ ι g q v z =
      ((discreteSplitFiniteObj A f ω α lam γ g q v : ℝ) : EReal) + boxIndicatorGrid ι z := by rfl

variable {m n : ℕ} [NeZero m] [NeZero n]
  (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ) (α lam γ ι : ℝ)

/-- Finite-valued part `(α / 2) ‖f - A g‖₂² + ∑ λ(1 - ω) ‖∇² g‖ + ∑ γ ω ‖∇ g‖` of Eq. `(3.12)`. -/
noncomputable def discreteHybridTVFiniteObj (g : Fin m × Fin n → ℝ) : ℝ :=
  (α / 2) * (∑ p, (f p - (A *ᵥ g) p) ^ 2) + (∑ p, lam * (1 - ω p) * ‖discreteHess g p‖) +
    (∑ p, γ * ω p * ‖discreteGrad g p‖)

lemma discreteHybridTVFiniteObj_def :
    discreteHybridTVFiniteObj A f ω α lam γ = fun g ↦
      (α / 2) * (∑ p, (f p - (A *ᵥ g) p) ^ 2) + (∑ p, lam * (1 - ω p) * ‖discreteHess g p‖) +
        (∑ p, γ * ω p * ‖discreteGrad g p‖) := by rfl

@[simp, grind =] lemma discreteHybridTVFiniteObj_apply (g : Fin m × Fin n → ℝ) :
    discreteHybridTVFiniteObj A f ω α lam γ g =
      (α / 2) * (∑ p, (f p - (A *ᵥ g) p) ^ 2) + (∑ p, lam * (1 - ω p) * ‖discreteHess g p‖) +
        (∑ p, γ * ω p * ‖discreteGrad g p‖) := by rfl

/-- Extended-real discrete hybrid total variation objective (Eq. `(3.12)`). -/
noncomputable def discreteHybridTVObj (g : Fin m × Fin n → ℝ) : EReal :=
  ((discreteHybridTVFiniteObj A f ω α lam γ g : ℝ) : EReal) + boxIndicatorGrid ι g

lemma discreteHybridTVObj_def :
    discreteHybridTVObj A f ω α lam γ ι = fun g ↦
      ((discreteHybridTVFiniteObj A f ω α lam γ g : ℝ) : EReal) + boxIndicatorGrid ι g := by rfl

@[simp, grind =] lemma discreteHybridTVObj_apply (g : Fin m × Fin n → ℝ) :
    discreteHybridTVObj A f ω α lam γ ι g =
      ((discreteHybridTVFiniteObj A f ω α lam γ g : ℝ) : EReal) + boxIndicatorGrid ι g := by rfl

/-- Value of `discreteHybridTVObj` on feasible images `g : Fin m × Fin n → [0, ι]`. -/
theorem discreteHybridTVObj_of_mem {ι : ℝ} {g : Fin m × Fin n → ℝ} (hg : ∀ p, g p ∈ Set.Icc 0 ι) :
    discreteHybridTVObj A f ω α lam γ ι g =
      (discreteHybridTVFiniteObj A f ω α lam γ g : EReal) := by
  rw [discreteHybridTVObj_apply, boxIndicatorGrid_of_mem hg, add_zero]

/-- Value of `discreteHybridTVObj` outside `[0, ι]^{m × n}`. -/
theorem discreteHybridTVObj_of_not_mem {ι : ℝ} {g : Fin m × Fin n → ℝ}
    (hg : ¬ ∀ p, g p ∈ Set.Icc 0 ι) : discreteHybridTVObj A f ω α lam γ ι g = ⊤ := by
  rw [discreteHybridTVObj_apply, boxIndicatorGrid_of_not_mem hg, EReal.coe_add_top]

/-- Any global minimizer of `discreteHybridTVObj` with `0 ≤ ι` lies in `[0, ι]^{m × n}`. -/
theorem mem_Icc_of_forall_discreteHybridTVObj_le {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ}
    {f ω : Fin m × Fin n → ℝ} {α lam γ ι : ℝ} (hι : 0 ≤ ι) {gStar : Fin m × Fin n → ℝ}
    (hmin : ∀ g, discreteHybridTVObj A f ω α lam γ ι gStar ≤
      discreteHybridTVObj A f ω α lam γ ι g) (p : Fin m × Fin n) : gStar p ∈ Set.Icc 0 ι := by
  by_contra hnot; have hle := hmin 0
  rw [discreteHybridTVObj_of_not_mem A f ω α lam γ (fun h ↦ hnot (h p)),
    discreteHybridTVObj_of_mem A f ω α lam γ (g := 0) (fun _ ↦ ⟨le_rfl, hι⟩)] at hle
  exact EReal.coe_ne_top _ (top_le_iff.mp hle)

/-- Along `q = ∇² g`, `v = ∇ g`, `z = g`, `discreteSplitObj` equals `discreteHybridTVObj`. -/
theorem discreteSplitObj_on_constraints (g : Fin m × Fin n → ℝ) :
    discreteSplitObj A f ω α lam γ ι g (discreteHess g) (discreteGrad g) g =
      discreteHybridTVObj A f ω α lam γ ι g := by
  simp [discreteSplitObj_apply, discreteSplitFiniteObj_apply, discreteHybridTVObj_apply,
    discreteHybridTVFiniteObj_apply]

/-- Global constrained optimality predicate for problem Eq. `(3.13)`. -/
def IsDiscreteSplitSolution (g : Fin m × Fin n → ℝ)
    (q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (z : Fin m × Fin n → ℝ) : Prop :=
  q = discreteHess g ∧ v = discreteGrad g ∧ z = g ∧
    ∀ g' q' v' z', q' = discreteHess g' → v' = discreteGrad g' → z' = g' →
      discreteSplitObj A f ω α lam γ ι g q v z ≤ discreteSplitObj A f ω α lam γ ι g' q' v' z'

lemma isDiscreteSplitSolution_def (g : Fin m × Fin n → ℝ)
    (q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (z : Fin m × Fin n → ℝ) :
    IsDiscreteSplitSolution A f ω α lam γ ι g q v z ↔
      q = discreteHess g ∧ v = discreteGrad g ∧ z = g ∧
        ∀ g' q' v' z', q' = discreteHess g' → v' = discreteGrad g' → z' = g' →
          discreteSplitObj A f ω α lam γ ι g q v z ≤
            discreteSplitObj A f ω α lam γ ι g' q' v' z' := by rfl

/-- Exact equivalence between constrained optimality in Eq. `(3.13)` and unconstrained
minimization of `discreteHybridTVObj` in Eq. `(3.12)`. -/
theorem isDiscreteSplitSolution_iff (g : Fin m × Fin n → ℝ)
    (q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (z : Fin m × Fin n → ℝ) :
    IsDiscreteSplitSolution A f ω α lam γ ι g q v z ↔
      q = discreteHess g ∧ v = discreteGrad g ∧ z = g ∧
        ∀ g', discreteHybridTVObj A f ω α lam γ ι g ≤
          discreteHybridTVObj A f ω α lam γ ι g' := by
  rw [isDiscreteSplitSolution_def]
  refine ⟨fun ⟨hq, hv, hz, hmin⟩ ↦ ⟨hq, hv, hz, fun g' ↦ ?_⟩,
    fun ⟨hq, hv, hz, hmin⟩ ↦ ⟨hq, hv, hz, fun g' q' v' z' hq' hv' hz' ↦ ?_⟩⟩
  · have h := hmin g' (discreteHess g') (discreteGrad g') g' rfl rfl rfl
    rwa [hq, hv, hz, discreteSplitObj_on_constraints, discreteSplitObj_on_constraints] at h
  · rw [hq, hv, hz, hq', hv', hz', discreteSplitObj_on_constraints,
      discreteSplitObj_on_constraints]; exact hmin g'

end SplitObjectives

section Remark31ExistenceUniqueness
variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Repaired Remark 3.1 kernel identity: `Function.Injective A.mulVecLin` (`ker(A) = {0}`)
directly implies `ker(A) ∩ ker(∇) ∩ ker(∇²) = {0}`. -/
theorem ker_mulVec_inter_ker_grad_hess_eq_zero
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} (hinj : Function.Injective A.mulVecLin) :
    {u : Fin m × Fin n → ℝ | A *ᵥ u = 0 ∧ discreteGrad u = 0 ∧ discreteHess u = 0} = {0} := by
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hAu, _, _⟩ ↦ hinj (by simpa [Matrix.mulVecLin_apply] using hAu), fun hu ↦ ?_⟩
  subst hu; exact ⟨Matrix.mulVec_zero A, discreteGrad_const 0, discreteHess_const 0⟩

private lemma continuous_sum_univ {α X : Type*} [TopologicalSpace X] [Fintype α]
    {φ : α → X → ℝ} (hφ : ∀ i, Continuous (φ i)) :
    Continuous (fun x : X ↦ ∑ i : α, φ i x) := by
  classical
  have hs : ∀ s : Finset α, Continuous (fun x : X ↦ ∑ i ∈ s, φ i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hφ a).add ih
  exact hs Finset.univ

/-- Continuity of `discreteGrad` on `Fin m × Fin n → ℝ`. -/
theorem continuous_discreteGrad : Continuous (discreteGrad (m := m) (n := n)) := by
  rw [funext discreteGrad_def]
  refine continuous_pi fun p ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ ?_)
  exact (continuous_apply p).comp
    (Matrix.mulVecLin (gradCompMat m n l)).continuous_of_finiteDimensional

/-- Continuity of `discreteHess` on `Fin m × Fin n → ℝ`. -/
theorem continuous_discreteHess : Continuous (discreteHess (m := m) (n := n)) := by
  rw [funext discreteHess_def]
  refine continuous_pi fun p ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ ?_)
  exact (continuous_apply p).comp
    (Matrix.mulVecLin (hessCompMat m n l)).continuous_of_finiteDimensional

private lemma continuous_discreteHybridTVFiniteObj
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (f ω : Fin m × Fin n → ℝ) (α lam γ : ℝ) :
    Continuous (discreteHybridTVFiniteObj A f ω α lam γ) := by
  rw [discreteHybridTVFiniteObj_def]
  have hA : Continuous (fun g : Fin m × Fin n → ℝ ↦ A *ᵥ g) :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional
  have h1 : Continuous (fun g : Fin m × Fin n → ℝ ↦ (α / 2) * ∑ p, (f p - (A *ᵥ g) p) ^ 2) :=
    continuous_const.mul (continuous_sum_univ fun p : Fin m × Fin n ↦
      (continuous_const.sub ((continuous_apply p).comp hA)).pow 2)
  have h2 : Continuous (fun g : Fin m × Fin n → ℝ ↦ ∑ p, lam * (1 - ω p) * ‖discreteHess g p‖) :=
    continuous_sum_univ fun p : Fin m × Fin n ↦
      continuous_const.mul (((continuous_apply p).comp continuous_discreteHess).norm)
  have h3 : Continuous (fun g : Fin m × Fin n → ℝ ↦ ∑ p, γ * ω p * ‖discreteGrad g p‖) :=
    continuous_sum_univ fun p : Fin m × Fin n ↦
      continuous_const.mul (((continuous_apply p).comp continuous_discreteGrad).norm)
  exact (h1.add h2).add h3

private lemma sum_weighted_norm_comb_le {κ : Type*} [Fintype κ] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {w : κ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (u₁ u₂ : κ → H) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∑ p : κ, w p * ‖a • u₁ p + c • u₂ p‖ ≤
      a * (∑ p : κ, w p * ‖u₁ p‖) + c * (∑ p : κ, w p * ‖u₂ p‖) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have htri : ‖a • u₁ p + c • u₂ p‖ ≤ a * ‖u₁ p‖ + c * ‖u₂ p‖ :=
    (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc])
  nlinarith [mul_le_mul_of_nonneg_left htri (hw p)]

/-- **Remark 3.1 (Existence and Uniqueness for Problem `(3.12)`)**: when `0 ≤ ι`, `0 < α`,
`0 ≤ lam`, `0 ≤ γ`, `0 ≤ ω ≤ 1`, and `ker(A) = {0}` (`Function.Injective A.mulVecLin`), the
discrete hybrid total variation problem Eq. `(3.12)` admits a unique global minimizer `gStar`
in `[0, ι]^{m × n}`. -/
theorem existsUnique_minimizer_discreteHybridTV
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {f ω : Fin m × Fin n → ℝ}
    {α lam γ ι : ℝ} (hι : 0 ≤ ι) (hα : 0 < α) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ 1) (hinj : Function.Injective A.mulVecLin) :
    ∃! gStar : Fin m × Fin n → ℝ, (∀ p, gStar p ∈ Set.Icc 0 ι) ∧
      ∀ g, discreteHybridTVObj A f ω α lam γ ι gStar ≤
        discreteHybridTVObj A f ω α lam γ ι g := by
  let K : Set (Fin m × Fin n → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc 0 ι)
  obtain ⟨gStar, hgStarK, hgStarMin⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
    (s := K) ⟨0, fun _ _ ↦ ⟨le_rfl, hι⟩⟩
    (continuous_discreteHybridTVFiniteObj A f ω α lam γ).continuousOn
  have hgStar_mem : ∀ p, gStar p ∈ Set.Icc 0 ι := fun p ↦ hgStarK p (Set.mem_univ p)
  have hgStar_opt : ∀ g, discreteHybridTVObj A f ω α lam γ ι gStar ≤
      discreteHybridTVObj A f ω α lam γ ι g := fun g ↦ by
    rw [discreteHybridTVObj_of_mem A f ω α lam γ hgStar_mem]
    by_cases hg : ∀ p, g p ∈ Set.Icc 0 ι
    · rw [discreteHybridTVObj_of_mem A f ω α lam γ hg, EReal.coe_le_coe_iff]
      exact hgStarMin (fun p _ ↦ hg p)
    · rw [discreteHybridTVObj_of_not_mem A f ω α lam γ hg]; exact le_top
  refine ⟨gStar, ⟨hgStar_mem, hgStar_opt⟩, fun g₁ ⟨hg₁_mem, hg₁_opt⟩ ↦ ?_⟩
  by_contra hne
  let gMid : Fin m × Fin n → ℝ := (1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • gStar
  have hgMid_mem : ∀ p, gMid p ∈ Set.Icc 0 ι := fun p ↦
    ⟨by dsimp [gMid]; linarith [(hg₁_mem p).1, (hgStar_mem p).1],
      by dsimp [gMid]; linarith [(hg₁_mem p).2, (hgStar_mem p).2]⟩
  have hle1 : discreteHybridTVFiniteObj A f ω α lam γ g₁ ≤
      discreteHybridTVFiniteObj A f ω α lam γ gMid := by
    have h := hg₁_opt gMid
    rwa [discreteHybridTVObj_of_mem A f ω α lam γ hg₁_mem,
      discreteHybridTVObj_of_mem A f ω α lam γ hgMid_mem, EReal.coe_le_coe_iff] at h
  have hle2 : discreteHybridTVFiniteObj A f ω α lam γ gStar ≤
      discreteHybridTVFiniteObj A f ω α lam γ gMid := by
    have h := hgStar_opt gMid
    rwa [discreteHybridTVObj_of_mem A f ω α lam γ hgStar_mem,
      discreteHybridTVObj_of_mem A f ω α lam γ hgMid_mem, EReal.coe_le_coe_iff] at h
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp (show A *ᵥ g₁ ≠ A *ᵥ gStar from
    fun hEq ↦ hne (hinj (by simpa using hEq)))
  have hpos_sq : 0 < ∑ p : Fin m × Fin n, ((A *ᵥ g₁) p - (A *ᵥ gStar) p) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨p₀, Finset.mem_univ p₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hp₀)⟩
  have hquad : ∑ p : Fin m × Fin n, (f p - (A *ᵥ gMid) p) ^ 2 =
      (1 / 2) * (∑ p, (f p - (A *ᵥ g₁) p) ^ 2) +
        (1 / 2) * (∑ p, (f p - (A *ᵥ gStar) p) ^ 2) -
        (1 / 4) * (∑ p, ((A *ᵥ g₁) p - (A *ᵥ gStar) p) ^ 2) := by
    simp only [gMid, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hhess : ∑ p, lam * (1 - ω p) * ‖discreteHess gMid p‖ ≤
      (1 / 2) * (∑ p, lam * (1 - ω p) * ‖discreteHess g₁ p‖) +
        (1 / 2) * (∑ p, lam * (1 - ω p) * ‖discreteHess gStar p‖) := by
    have heq : ∀ p, discreteHess gMid p =
        (1 / 2 : ℝ) • discreteHess g₁ p + (1 / 2 : ℝ) • discreteHess gStar p := fun p ↦ by
      dsimp [gMid]; rw [discreteHess_add, discreteHess_smul, discreteHess_smul]; rfl
    simp_rw [heq, mul_assoc]
    simpa [mul_assoc] using sum_weighted_norm_comb_le
      (fun p ↦ mul_nonneg hlam (sub_nonneg.mpr (hω p).2))
      (discreteHess g₁) (discreteHess gStar) (by norm_num) (by norm_num)
  have hgrad : ∑ p, γ * ω p * ‖discreteGrad gMid p‖ ≤
      (1 / 2) * (∑ p, γ * ω p * ‖discreteGrad g₁ p‖) +
        (1 / 2) * (∑ p, γ * ω p * ‖discreteGrad gStar p‖) := by
    have heq : ∀ p, discreteGrad gMid p =
        (1 / 2 : ℝ) • discreteGrad g₁ p + (1 / 2 : ℝ) • discreteGrad gStar p := fun p ↦ by
      dsimp [gMid]; rw [discreteGrad_add, discreteGrad_smul, discreteGrad_smul]; rfl
    simp_rw [heq, mul_assoc]
    simpa [mul_assoc] using sum_weighted_norm_comb_le (fun p ↦ mul_nonneg hγ (hω p).1)
      (discreteGrad g₁) (discreteGrad gStar) (by norm_num) (by norm_num)
  have hstrict : discreteHybridTVFiniteObj A f ω α lam γ gMid <
      (1 / 2) * discreteHybridTVFiniteObj A f ω α lam γ g₁ +
        (1 / 2) * discreteHybridTVFiniteObj A f ω α lam γ gStar := by
    simp only [discreteHybridTVFiniteObj_apply, hquad]; nlinarith [mul_pos hα hpos_sq]
  linarith

/-- Existence and uniqueness of the constrained variable-splitting solution `(g*, q*, v*, z*)`
of problem Eq. `(3.13)`. -/
theorem existsUnique_isDiscreteSplitSolution
    {A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ} {f ω : Fin m × Fin n → ℝ}
    {α lam γ ι : ℝ} (hι : 0 ≤ ι) (hα : 0 < α) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ 1) (hinj : Function.Injective A.mulVecLin) :
    ∃! gStar : Fin m × Fin n → ℝ,
      IsDiscreteSplitSolution A f ω α lam γ ι
        gStar (discreteHess gStar) (discreteGrad gStar) gStar := by
  obtain ⟨gStar, ⟨_, hgStar_opt⟩, hgStar_uniq⟩ :=
    existsUnique_minimizer_discreteHybridTV hι hα hlam hγ hω hinj
  refine ⟨gStar, (isDiscreteSplitSolution_iff A f ω α lam γ ι _ _ _ _).mpr
    ⟨rfl, rfl, rfl, hgStar_opt⟩, fun g₁ hg₁ ↦ ?_⟩
  have hopt₁ := ((isDiscreteSplitSolution_iff A f ω α lam γ ι _ _ _ _).mp hg₁).2.2.2
  exact hgStar_uniq g₁ ⟨mem_Icc_of_forall_discreteHybridTVObj_le hι hopt₁, hopt₁⟩

end Remark31ExistenceUniqueness


end Papers.arxiv_1605_09116
