module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Gründler, Moritz Maibaum, Philipp
   Petersen, "Certified and accurate computation of function space norms of deep neural
   networks", arXiv:2603.06431v2, https://arxiv.org/abs/2603.06431. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.BoxEnclosure
public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.NumericalAnalysis.NeuralNetwork.ActivationRegions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_06431.AdaptiveQuadrature
public import Papers.arxiv_2603_06431.BoxPartitionAndQuadrature
public import Papers.arxiv_2603_06431.EnclosureHelpers
public import Papers.arxiv_2603_06431.FvalBounds
public import Papers.arxiv_2603_06431.IntegrandEnclosures
public import Papers.arxiv_2603_06431.JacobianBounds
public import Papers.arxiv_2603_06431.RefinementStrategies
public import Papers.arxiv_2603_06431.SobolevAndBoxes

import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Neural Network Hessian Bounds and $W^{2,p}$-Norm Convergence

Formalizes Subsection 4.3 (`Neural network Hessian bounds`, `main.tex:1406–1595`) of
Gründler–Maibaum–Petersen (`arXiv:2603.06431` v2) under standard Lean axioms:
1. Direct `C²` multi-index order-`2` bridge (`multiIndexPartialDeriv_eq_coordSecondPartial_of_le`,
   `multiIndexPartialDeriv_eq_coordSecondPartial_of_contDiff`) and characterization
   `mem_multiIndicesLe_two_iff`.
2. Tail network Hessians `nnTailHessian`, full-network identity `nnTailHessian_zero_apply` /
   `nnTailHessian_zero_eq_multiIndexPartialDeriv`, shortest-tail identity
   `nnTailHessian_hiddenLength`, first-partial differentiability under twice pointwise
   differentiable activations, and chain-rule recursion `nnTailHessian_step_at` /
   `nnTailHessian_step`.
3. Algorithm 8 (`hessBox`, `alg: nn hess bounds`) and its interval extension
   (`isBoxMatExtension_hessBox`), inclusion isotonicity (`isBoxMatInclusionMonotonicOn_hessBox`),
   interval enclosure (`isBoxMatEnclosure_hessBox`), and box Hölder continuity
   (`isBoxMatHolder_hessBox`, `isBoxHolder₁_hessBox_entry`).
4. Corollary `corr:mainW2p` (`w2pDerivReal`, `w2pDerivEncl`, `w2pIntegrand`, `w2pEnclosure`,
   `w2pProblemInstance`, `w2p_convergence`) certifying `W^{2,p}(Ω; ℝ^{d_{L+1}})` adaptive
   quadrature convergence for `1 ≤ p < ∞`.
-/

public section

namespace Papers.arxiv_2603_06431

open MeasureTheory Set Filter
open scoped Topology Matrix

/-! ### Multi-Index Order-`2` Bridge and Characterization -/

private lemma foldl_partialDerivEuc_eq_self' {d : ℕ} {α : MultiIndex d} :
    ∀ (l : List (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ), (∀ i ∈ l, α i = 0) →
      l.foldl (fun h i ↦ (TauCeti.PDE.partialDerivEuc i)^[α i] h) g = g
  | [], _, _ => rfl
  | j :: tl, g, h0 => by
    rw [List.foldl_cons, h0 j List.mem_cons_self, Function.iterate_zero_apply]
    exact foldl_partialDerivEuc_eq_self' tl g fun i hi ↦ h0 i (List.mem_cons_of_mem j hi)

private lemma foldl_partialDerivEuc_unit' {d : ℕ} {α : MultiIndex d} (k : Fin d) :
    ∀ (l : List (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      l.Nodup → k ∈ l → (∀ i ∈ l, α i = MeasureTheory.unitMultiIndex k i) →
      l.foldl (fun h i ↦ (TauCeti.PDE.partialDerivEuc i)^[α i] h) g =
        TauCeti.PDE.partialDerivEuc k g
  | [], _, _, hk, _ => absurd hk List.not_mem_nil
  | j :: tl, g, hnd, hk, hα => by
    rw [List.nodup_cons] at hnd; rw [List.foldl_cons, hα j List.mem_cons_self]
    rcases List.mem_cons.mp hk with rfl | htl
    · rw [MeasureTheory.unitMultiIndex_self, Function.iterate_one]
      exact foldl_partialDerivEuc_eq_self' tl _ fun i hi ↦
        (hα i (List.mem_cons_of_mem k hi)).trans
          (MeasureTheory.unitMultiIndex_of_ne fun heq ↦ by subst heq; exact hnd.1 hi)
    · rw [MeasureTheory.unitMultiIndex_of_ne (fun heq ↦ by subst heq; exact hnd.1 htl),
        Function.iterate_zero_apply]
      exact foldl_partialDerivEuc_unit' k tl g hnd.2 htl fun i hi ↦
        hα i (List.mem_cons_of_mem j hi)

private lemma pairwise_lt_finRange : ∀ d : ℕ, (List.finRange d).Pairwise (· < ·)
  | 0 => by simp
  | n + 1 => by
    rw [List.finRange_succ, List.pairwise_cons]
    refine ⟨fun a ha ↦ ?_, List.pairwise_map.mpr <|
      (pairwise_lt_finRange n).imp fun {_ _} h ↦ Fin.succ_lt_succ_iff.mpr h⟩
    rcases List.mem_map.mp ha with ⟨b, _, rfl⟩; exact Fin.succ_pos b

private lemma foldl_partialDerivEuc_two_of_le {d : ℕ} {j k : Fin d} (hjk : j ≤ k) :
    ∀ (l : List (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      l.Pairwise (· < ·) → j ∈ l → k ∈ l →
      l.foldl (fun h i ↦ (TauCeti.PDE.partialDerivEuc i)^[(MeasureTheory.unitMultiIndex j +
          MeasureTheory.unitMultiIndex k) i] h) g =
        TauCeti.PDE.partialDerivEuc k (TauCeti.PDE.partialDerivEuc j g)
  | [], _, _, hj, _ => absurd hj List.not_mem_nil
  | i :: tl, g, hl, hj, hk => by
    rw [List.pairwise_cons] at hl; rw [List.foldl_cons]
    have hnd : tl.Nodup := hl.2.imp ne_of_lt
    by_cases hij : i = j
    · subst hij; rcases eq_or_lt_of_le hjk with rfl | hlt
      · rw [show (MeasureTheory.unitMultiIndex i + MeasureTheory.unitMultiIndex i) i = 2 by
            simp [MeasureTheory.unitMultiIndex_self],
          Function.iterate_succ_apply, Function.iterate_one]
        exact foldl_partialDerivEuc_eq_self' tl _ fun r hr ↦ by
          simp [MeasureTheory.unitMultiIndex_of_ne (ne_of_lt (hl.1 r hr)).symm]
      · have hne : i ≠ k := ne_of_lt hlt
        have hk_tl : k ∈ tl := (List.mem_cons.mp hk).resolve_left hne.symm
        rw [show (MeasureTheory.unitMultiIndex i + MeasureTheory.unitMultiIndex k) i = 1 by
            simp [MeasureTheory.unitMultiIndex_self, MeasureTheory.unitMultiIndex_of_ne hne],
          Function.iterate_one]
        exact foldl_partialDerivEuc_unit' k tl _ hnd hk_tl fun r hr ↦ by
          simp [MeasureTheory.unitMultiIndex_of_ne (ne_of_lt (hl.1 r hr)).symm]
    · have hj_tl : j ∈ tl := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      have hik_ne : i ≠ k := ne_of_lt (lt_of_lt_of_le (hl.1 j hj_tl) hjk)
      have hk_tl : k ∈ tl := (List.mem_cons.mp hk).resolve_left hik_ne.symm
      rw [show (MeasureTheory.unitMultiIndex j + MeasureTheory.unitMultiIndex k) i = 0 by
          simp [MeasureTheory.unitMultiIndex_of_ne hij, MeasureTheory.unitMultiIndex_of_ne hik_ne],
        Function.iterate_zero_apply]
      exact foldl_partialDerivEuc_two_of_le hjk tl g hl.2 hj_tl hk_tl

private lemma partialDerivEuc_comp_ofLp {d : ℕ} (ψ : (Fin d → ℝ) → ℝ) (r : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.partialDerivEuc r (fun w ↦ ψ w.ofLp) y = coordPartial ψ r y.ofLp := by
  have hy : y = WithLp.toLp 2 y.ofLp := rfl
  conv_lhs => rw [hy]
  rw [← TauCeti.PDE.multiIndexPartialDerivEuc_unitMultiIndex, ← multiIndexPartialDeriv_def,
    ← coordPartial_eq_multiIndexPartialDeriv]

/-- Direct order-`2` partial derivative bridge when `j ≤ k` (requiring no `ContDiff` assumption,
because `List.finRange` processes `j` before `k` in `foldl`). -/
theorem multiIndexPartialDeriv_eq_coordSecondPartial_of_le {d : ℕ} (φ : (Fin d → ℝ) → ℝ)
    {j k : Fin d} (hjk : j ≤ k) (x : Fin d → ℝ) :
    multiIndexPartialDeriv
        (MeasureTheory.unitMultiIndex j + MeasureTheory.unitMultiIndex k) φ x =
      coordSecondPartial φ j k x := by
  rw [multiIndexPartialDeriv_def, TauCeti.PDE.multiIndexPartialDerivEuc_def,
    foldl_partialDerivEuc_two_of_le hjk (List.finRange d) (fun y ↦ φ y.ofLp)
      (pairwise_lt_finRange d) (List.mem_finRange j) (List.mem_finRange k),
    show TauCeti.PDE.partialDerivEuc j (fun w ↦ φ w.ofLp) = fun y ↦ coordPartial φ j y.ofLp from
      funext fun y ↦ partialDerivEuc_comp_ofLp φ j y,
    partialDerivEuc_comp_ofLp (coordPartial φ j) k (WithLp.toLp 2 x)]
  rfl

/-- Bridge between `multiIndexPartialDeriv (unitMultiIndex j + unitMultiIndex k)` and
`coordSecondPartial φ j k` for arbitrary `j, k : Fin d` under `ContDiff ℝ 2 φ`. -/
theorem multiIndexPartialDeriv_eq_coordSecondPartial_of_contDiff {d : ℕ}
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (j k : Fin d) (x : Fin d → ℝ) :
    multiIndexPartialDeriv
        (MeasureTheory.unitMultiIndex j + MeasureTheory.unitMultiIndex k) φ x =
      coordSecondPartial φ j k x := by
  rcases le_total j k with hjk | hkj
  · exact multiIndexPartialDeriv_eq_coordSecondPartial_of_le φ hjk x
  · rw [add_comm, multiIndexPartialDeriv_eq_coordSecondPartial_of_le φ hkj x]
    exact coordSecondPartial_comm hφ k j x

/-- Characterization of multi-indices of total order at most `2`: `α = 0`, `α = unitMultiIndex j`,
or `α = unitMultiIndex j + unitMultiIndex k` with canonical indices `j ≤ k`. -/
lemma mem_multiIndicesLe_two_iff {d : ℕ} {α : MultiIndex d} :
    α ∈ MeasureTheory.multiIndicesLe d 2 ↔
      α = 0 ∨ (∃ j : Fin d, α = MeasureTheory.unitMultiIndex j) ∨
        (∃ j k : Fin d, j ≤ k ∧
          α = MeasureTheory.unitMultiIndex j + MeasureTheory.unitMultiIndex k) := by
  rw [MeasureTheory.mem_multiIndicesLe, MeasureTheory.multiIndexAbs_apply]
  constructor
  · intro h
    rcases (by omega : ∑ i : Fin d, α i = 0 ∨ ∑ i : Fin d, α i = 1 ∨ ∑ i : Fin d, α i = 2) with
      h0 | h1 | h2
    · exact Or.inl (funext fun i ↦ Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i))
    · have hmem1 : α ∈ MeasureTheory.multiIndicesLe d 1 := by
        rw [MeasureTheory.mem_multiIndicesLe, MeasureTheory.multiIndexAbs_apply]; omega
      rcases mem_multiIndicesLe_one_iff.mp hmem1 with rfl | ⟨j, rfl⟩
      · simp at h1
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · have ⟨j, hj⟩ : ∃ j : Fin d, α j ≠ 0 := by
        by_contra hnone; push Not at hnone
        have hs0 : ∑ i : Fin d, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hnone i; omega
      let β : MultiIndex d := α - MeasureTheory.unitMultiIndex j
      have hα_eq : α = MeasureTheory.unitMultiIndex j + β := funext fun r ↦ by
        by_cases hr : r = j
        · subst hr; simp [β, MeasureTheory.unitMultiIndex_self]; omega
        · simp [β, MeasureTheory.unitMultiIndex_of_ne hr]
      have hβ_abs : MeasureTheory.multiIndexAbs β = 1 := by
        have hsum := congrArg MeasureTheory.multiIndexAbs hα_eq
        rw [MeasureTheory.multiIndexAbs_add, MeasureTheory.multiIndexAbs_unitMultiIndex,
          MeasureTheory.multiIndexAbs_apply, h2] at hsum; omega
      have hmem1 : β ∈ MeasureTheory.multiIndicesLe d 1 := by
        rw [MeasureTheory.mem_multiIndicesLe]; omega
      rcases mem_multiIndicesLe_one_iff.mp hmem1 with hβ0 | ⟨k, hk⟩
      · rw [hβ0, MeasureTheory.multiIndexAbs_zero] at hβ_abs; omega
      · rw [hk] at hα_eq; rcases le_total j k with hjk | hkj
        · exact Or.inr (Or.inr ⟨j, k, hjk, hα_eq⟩)
        · exact Or.inr (Or.inr ⟨k, j, hkj, hα_eq.trans (add_comm _ _)⟩)
  · rintro (rfl | ⟨j, rfl⟩ | ⟨j, k, _, rfl⟩)
    · simp
    · have h1 := MeasureTheory.multiIndexAbs_unitMultiIndex j
      rw [MeasureTheory.multiIndexAbs_apply] at h1; omega
    · have h1 := MeasureTheory.multiIndexAbs_add (MeasureTheory.unitMultiIndex j)
        (MeasureTheory.unitMultiIndex k)
      rw [MeasureTheory.multiIndexAbs_unitMultiIndex, MeasureTheory.multiIndexAbs_unitMultiIndex,
        MeasureTheory.multiIndexAbs_apply] at h1; omega

/-! ### §4.3 Tail Network Hessians and Chain-Rule Recursion -/

/-- Hessian matrix `∇² Φ_i^{(ℓ)}(u) ∈ ℝ^{d_ℓ × d_ℓ}` of the `i`-th output component of the
`ℓ`-th tail network at `u`. -/
noncomputable def nnTailHessian (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (ℓ : ℕ)
    (i : Fin Φ.outDim) (u : Fin (Φ.dimAt ℓ) → ℝ) :
    Matrix (Fin (Φ.dimAt ℓ)) (Fin (Φ.dimAt ℓ)) ℝ :=
  Matrix.of fun j k ↦ coordSecondPartial (fun y ↦ (Φ.tailANN ℓ).realize σ y i) j k u

lemma nnTailHessian_def (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (ℓ : ℕ) (i : Fin Φ.outDim)
    (u : Fin (Φ.dimAt ℓ) → ℝ) :
    nnTailHessian Φ σ ℓ i u =
      Matrix.of fun j k ↦ coordSecondPartial (fun y ↦ (Φ.tailANN ℓ).realize σ y i) j k u := by
  rw [nnTailHessian]; rfl

@[simp]
lemma nnTailHessian_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (ℓ : ℕ) (i : Fin Φ.outDim)
    (u : Fin (Φ.dimAt ℓ) → ℝ) (j k : Fin (Φ.dimAt ℓ)) :
    nnTailHessian Φ σ ℓ i u j k =
      coordSecondPartial (fun y ↦ (Φ.tailANN ℓ).realize σ y i) j k u := by
  rw [nnTailHessian]; rfl

/-- Equation `eq: full tail hessian`: at `ℓ = 0`, `nnTailHessian` equals the second-order
coordinate partial derivatives of the full network `Φ.realize σ`. -/
theorem nnTailHessian_zero_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (i : Fin Φ.outDim)
    (u : Fin Φ.inDim → ℝ) (j k : Fin Φ.inDim) :
    nnTailHessian Φ σ 0 i u j k = coordSecondPartial (fun y ↦ Φ.realize σ y i) j k u := by
  rcases Φ with ⟨m, n, c⟩; cases c <;> rfl

/-- At `ℓ = 0`, under `ContDiff ℝ 2 σ`, `nnTailHessian` agrees with `multiIndexPartialDeriv
(unitMultiIndex j + unitMultiIndex k)`. -/
theorem nnTailHessian_zero_eq_multiIndexPartialDeriv (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) (i : Fin Φ.outDim) (u : Fin Φ.inDim → ℝ) (j k : Fin Φ.inDim) :
    nnTailHessian Φ σ 0 i u j k =
      multiIndexPartialDeriv (MeasureTheory.unitMultiIndex j + MeasureTheory.unitMultiIndex k)
        (fun y ↦ Φ.realize σ y i) u := by
  have hcd : ContDiff ℝ 2 (fun y ↦ Φ.realize σ y i) :=
    (contDiff_apply ℝ (fun _ : Fin Φ.outDim ↦ ℝ) i).comp (Φ.contDiff_realize hσ)
  rw [nnTailHessian_zero_apply, multiIndexPartialDeriv_eq_coordSecondPartial_of_contDiff hcd]

/-- Equation `eq: shortest tail hess`: at `ℓ = Φ.hiddenLength = L`, `nnTailHessian` is zero. -/
theorem nnTailHessian_hiddenLength (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (i : Fin Φ.outDim)
    (u : Fin (Φ.dimAt Φ.hiddenLength) → ℝ) :
    nnTailHessian Φ σ Φ.hiddenLength i u = 0 := by
  ext j k; rw [nnTailHessian_apply, Matrix.zero_apply]
  refine (coordSecondPartial_apply _ _ _ _).trans ?_
  have hconst :
      coordPartial (fun y : Fin (Φ.dimAt Φ.hiddenLength) → ℝ ↦
        (Φ.tailANN Φ.hiddenLength).realize σ y i) j = fun _ ↦ lastLayerWeight Φ i j :=
    funext fun y ↦ (nnTailJacobian_apply Φ σ Φ.hiddenLength y i j).symm.trans
      (congrFun (congrFun (nnTailJacobian_hiddenLength Φ σ y) i) j)
  exact (congrArg (fun fn ↦ fderiv ℝ fn u (Pi.single k 1)) hconst).trans (by simp)

private lemma differentiable_multidimAct' {d : ℕ} {σ : ℝ → ℝ}
    (hσ : ∀ t, DifferentiableAt ℝ σ t) :
    Differentiable ℝ (NeuralNetwork.multidimAct σ (d := d)) := fun x ↦
  differentiableAt_pi.mpr fun i ↦ (hσ (x i)).comp x (differentiableAt_apply i x)

private lemma vec_eq_sum_single' {k : ℕ} (v : Fin k → ℝ) :
    v = ∑ r : Fin k, v r • Pi.single r (1 : ℝ) := by
  ext s; simp [Finset.sum_apply, Pi.single_apply]

private noncomputable def affineCLM' {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun r ↦ ∑ s : Fin m, L.weight r s • ContinuousLinearMap.proj s

private lemma affineCLM'_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (j : Fin m) (r : Fin n) : affineCLM' L (Pi.single j (1 : ℝ)) r = L.weight r j := by
  simp [affineCLM', sum_apply, smul_eq_mul, Pi.single_apply]

private lemma hasFDerivAt_affineLayer_eval' {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (u : Fin m → ℝ) : HasFDerivAt L.eval (affineCLM' L) u := by
  have h : L.eval = fun y ↦ affineCLM' L y + L.bias := by
    funext y r; rw [NeuralNetwork.AffineLayer.eval_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
    simp [affineCLM', sum_apply, smul_eq_mul]
  rw [h]; exact (affineCLM' L).hasFDerivAt.add_const L.bias

private noncomputable def actCLM' {k : ℕ} (σ' : ℝ → ℝ) (z : Fin k → ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun r ↦ σ' (z r) • ContinuousLinearMap.proj r

private lemma actCLM'_comp_affineCLM'_single {m k : ℕ} (σ' : ℝ → ℝ)
    (L : NeuralNetwork.AffineLayer m k) (z : Fin k → ℝ) (j : Fin m) :
    actCLM' σ' z (affineCLM' L (Pi.single j (1 : ℝ))) =
      ∑ r : Fin k, (σ' (z r) * L.weight r j) • Pi.single r (1 : ℝ) := by
  conv_lhs => rw [vec_eq_sum_single' (actCLM' σ' z (affineCLM' L (Pi.single j (1 : ℝ))))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [actCLM', ContinuousLinearMap.pi_apply, smul_apply,
    ContinuousLinearMap.proj_apply, affineCLM'_single, smul_eq_mul]

private lemma hasFDerivAt_multidimAct' {k : ℕ} {σ σ' : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt σ (σ' t) t) (z : Fin k → ℝ) :
    HasFDerivAt (NeuralNetwork.multidimAct σ (d := k)) (actCLM' σ' z) z := by
  rw [actCLM', hasFDerivAt_pi]; intro r
  exact (hDeriv (z r)).comp_hasFDerivAt z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).hasFDerivAt

private lemma differentiable_annChain_realize' {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {σ : ℝ → ℝ} (hσ : ∀ t, DifferentiableAt ℝ σ t) : Differentiable ℝ (c.realize σ) := by
  induction c with
  | single L => exact fun u ↦ (hasFDerivAt_affineLayer_eval' L u).differentiableAt
  | cons head tail ih =>
    exact ih.comp ((differentiable_multidimAct' hσ).comp
      fun u ↦ (hasFDerivAt_affineLayer_eval' head u).differentiableAt)

private lemma differentiable_coordPartial_annChain_realize :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) {σ σ' σ'' : ℝ → ℝ},
      (∀ t, HasDerivAt σ (σ' t) t) → (∀ t, HasDerivAt σ' (σ'' t) t) →
      ∀ (i : Fin n) (j : Fin m),
        Differentiable ℝ (coordPartial (fun y ↦ c.realize σ y i) j)
  | m, n, .single L, σ, _, _, _, _, i, j => by
    have hconst : coordPartial (fun y ↦ (NeuralNetwork.ANNChain.single L).realize σ y i) j =
        fun _ ↦ L.weight i j := funext fun y ↦ by
      have hi : HasFDerivAt (fun w ↦ (NeuralNetwork.ANNChain.single L).realize σ w i)
          ((ContinuousLinearMap.proj i).comp (affineCLM' L)) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp y
          (hasFDerivAt_affineLayer_eval' L y)
      rw [coordPartial_apply, hi.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, affineCLM'_single]
    rw [hconst]; exact differentiable_const _
  | m, n, @NeuralNetwork.ANNChain.cons _ k _ head tail, σ, σ', σ'', hDeriv1, hDeriv2, i, j => by
    have htail_diff : Differentiable ℝ (tail.realize σ) :=
      differentiable_annChain_realize' tail fun t ↦ (hDeriv1 t).differentiableAt
    have heq : coordPartial (fun y ↦ (NeuralNetwork.ANNChain.cons head tail).realize σ y i) j =
        fun y ↦ ∑ r : Fin k,
          coordPartial (fun w ↦ tail.realize σ w i) r (NeuralNetwork.multidimAct σ (head.eval y)) *
            (σ' (head.eval y r) * head.weight r j) := funext fun y ↦ by
      have hg : DifferentiableAt ℝ (fun w ↦ tail.realize σ w i)
          (NeuralNetwork.multidimAct σ (head.eval y)) :=
        (differentiableAt_pi.mp (htail_diff _)) i
      have hcomp :
          HasFDerivAt (fun w ↦ tail.realize σ (NeuralNetwork.multidimAct σ (head.eval w)) i)
            ((fderiv ℝ (fun w ↦ tail.realize σ w i)
              (NeuralNetwork.multidimAct σ (head.eval y))).comp
              ((actCLM' σ' (head.eval y)).comp (affineCLM' head))) y :=
        HasFDerivAt.comp (f := fun w ↦ NeuralNetwork.multidimAct σ (head.eval w))
          (g := fun w ↦ tail.realize σ w i) y hg.hasFDerivAt
          (HasFDerivAt.comp (f := head.eval) (g := NeuralNetwork.multidimAct σ (d := k)) y
            (hasFDerivAt_multidimAct' hDeriv1 (head.eval y)) (hasFDerivAt_affineLayer_eval' head y))
      have hfn : (fun w ↦ (NeuralNetwork.ANNChain.cons head tail).realize σ w i) =
          fun w ↦ tail.realize σ (NeuralNetwork.multidimAct σ (head.eval w)) i :=
        funext fun w ↦ by rw [NeuralNetwork.ANNChain.realize_cons]
      rw [coordPartial_apply, hfn, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, actCLM'_comp_affineCLM'_single, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, smul_eq_mul, coordPartial_apply, mul_comm]
    rw [heq]; refine Differentiable.fun_sum fun r _ ↦ ?_
    have h1 := (differentiable_coordPartial_annChain_realize tail hDeriv1 hDeriv2 i r).comp
      ((differentiable_multidimAct' fun t ↦ (hDeriv1 t).differentiableAt).comp
        fun y ↦ (hasFDerivAt_affineLayer_eval' head y).differentiableAt)
    have h2 : Differentiable ℝ (fun y ↦ σ' (head.eval y r) * head.weight r j) :=
      Differentiable.mul_const (fun y ↦ (hDeriv2 (head.eval y r)).differentiableAt.comp y
        ((differentiableAt_pi.mp (hasFDerivAt_affineLayer_eval' head y).differentiableAt) r)) _
    exact h1.mul h2

/-- Under twice pointwise differentiable activations `σ`, every first coordinate partial derivative
`coordPartial (fun y ↦ (Φ.tailANN ℓ).realize σ y i) j` is globally differentiable. -/
theorem differentiable_coordPartial_tailANN_realize (Φ : NeuralNetwork.ANN) {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    (ℓ : ℕ) (i : Fin Φ.outDim) (j : Fin (Φ.dimAt ℓ)) :
    Differentiable ℝ (coordPartial (fun y ↦ (Φ.tailANN ℓ).realize σ y i) j) :=
  differentiable_coordPartial_annChain_realize (Φ.chain.tailChain ℓ) hDeriv1 hDeriv2 i j

/-- Layerwise Hessian chain-rule recursion at an arbitrary layer input `u : Fin (Φ.dimAt ℓ) → ℝ`
for `ℓ < Φ.hiddenLength`. -/
theorem nnTailHessian_step_at (Φ : NeuralNetwork.ANN) {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {ℓ : ℕ} (hℓ : ℓ < Φ.hiddenLength) (i : Fin Φ.outDim) (u : Fin (Φ.dimAt ℓ) → ℝ) :
    nnTailHessian Φ σ ℓ i u =
      (Φ.layerAt ℓ).weightᵀ * diagDerivMatrix σ' ((Φ.layerAt ℓ).eval u) *
          nnTailHessian Φ σ (ℓ + 1) i (NeuralNetwork.multidimAct σ ((Φ.layerAt ℓ).eval u)) *
          diagDerivMatrix σ' ((Φ.layerAt ℓ).eval u) * (Φ.layerAt ℓ).weight +
        (Φ.layerAt ℓ).weightᵀ *
          Matrix.diagonal (fun r ↦ σ'' ((Φ.layerAt ℓ).eval u r) *
            nnTailJacobian Φ σ (ℓ + 1) (NeuralNetwork.multidimAct σ ((Φ.layerAt ℓ).eval u)) i r) *
          (Φ.layerAt ℓ).weight := by
  ext j k; rw [nnTailHessian_apply]; refine (coordSecondPartial_apply _ _ _ _).trans ?_
  let L := Φ.layerAt ℓ; let z := L.eval u
  let act := NeuralNetwork.multidimAct σ (d := Φ.dimAt (ℓ + 1))
  let g : Fin (Φ.dimAt (ℓ + 1)) → (Fin (Φ.dimAt (ℓ + 1)) → ℝ) → ℝ :=
    fun r ↦ coordPartial (fun w ↦ (Φ.tailANN (ℓ + 1)).realize σ w i) r
  have hWL := hasFDerivAt_affineLayer_eval' L u
  have hactL := HasFDerivAt.comp (f := L.eval) (g := act) u (hasFDerivAt_multidimAct' hDeriv1 z) hWL
  have hfn_eq :
      coordPartial (fun y : Fin (Φ.dimAt ℓ) → ℝ ↦ (Φ.tailANN ℓ).realize σ y i) j =
      fun y ↦ ∑ r : Fin (Φ.dimAt (ℓ + 1)),
        g r (act (L.eval y)) * (σ' (L.eval y r) * L.weight r j) := funext fun y ↦ by
    refine ((nnTailJacobian_apply Φ σ ℓ y i j).symm.trans
      (congrFun (congrFun (nnTailJacobian_step_at Φ hDeriv1 hℓ y) i) j)).trans ?_
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [diagDerivMatrix_def, Matrix.mul_diagonal, mul_assoc]
    exact congrArg (· * (σ' (L.eval y r) * L.weight r j))
      (nnTailJacobian_apply Φ σ (ℓ + 1) _ i r)
  let termCLM : Fin (Φ.dimAt (ℓ + 1)) → (Fin (Φ.dimAt ℓ) → ℝ) →L[ℝ] ℝ := fun r ↦
    g r (act z) • ((L.weight r j * σ'' (z r)) •
      ((ContinuousLinearMap.proj r).comp (affineCLM' L))) +
    (σ' (z r) * L.weight r j) •
      ((fderiv ℝ (g r) (act z)).comp ((actCLM' σ' z).comp (affineCLM' L)))
  have hterm : ∀ r : Fin (Φ.dimAt (ℓ + 1)),
      HasFDerivAt (fun y ↦ g r (act (L.eval y)) * (σ' (L.eval y r) * L.weight r j))
        (termCLM r) u := fun r ↦ by
    have hg_diff :=
      differentiable_coordPartial_tailANN_realize Φ hDeriv1 hDeriv2 (ℓ + 1) i r (act z)
    have h1 := HasFDerivAt.comp (f := fun y ↦ act (L.eval y)) (g := g r) u hg_diff.hasFDerivAt hactL
    have hL_r := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).hasFDerivAt.comp u hWL
    have h2 : HasFDerivAt (fun y ↦ σ' (L.eval y r) * L.weight r j)
        ((L.weight r j * σ'' (z r)) • ((ContinuousLinearMap.proj r).comp (affineCLM' L))) u := by
      simpa [smul_smul] using ((hDeriv2 (z r)).comp_hasFDerivAt u hL_r).mul_const (L.weight r j)
    exact h1.fun_mul h2
  have hsum_df := HasFDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ hterm r
  have hderiv_eval : fderiv ℝ (coordPartial (fun y : Fin (Φ.dimAt ℓ) → ℝ ↦
        (Φ.tailANN ℓ).realize σ y i) j) u (Pi.single k 1) =
      (∑ r : Fin (Φ.dimAt (ℓ + 1)), termCLM r) (Pi.single k 1) :=
    (congrArg (fun fn ↦ fderiv ℝ fn u (Pi.single k 1)) hfn_eq).trans
      (congrArg (fun (f : (Fin (Φ.dimAt ℓ) → ℝ) →L[ℝ] ℝ) ↦ f (Pi.single k 1)) hsum_df.fderiv)
  refine hderiv_eval.trans ?_; rw [FunLike.coe_sum, Finset.sum_apply]
  have hLHS_simp : (∑ r : Fin (Φ.dimAt (ℓ + 1)), termCLM r (Pi.single k (1 : ℝ))) =
      (∑ r : Fin (Φ.dimAt (ℓ + 1)), L.weight r j * σ' (z r) * ∑ s : Fin (Φ.dimAt (ℓ + 1)),
        fderiv ℝ (g r) (act z) (Pi.single s 1) * σ' (z s) * L.weight s k) +
      (∑ r : Fin (Φ.dimAt (ℓ + 1)), L.weight r j * (σ'' (z r) * g r (act z)) * L.weight r k) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [termCLM, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, affineCLM'_single, actCLM'_comp_affineCLM'_single,
      map_sum, map_smul]
    rw [add_comm (L.weight r j * σ' (z r) * _)]
    refine congrArg₂ (· + ·) (by ring) ?_
    rw [mul_comm (σ' (z r)) (L.weight r j)]
    exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ by ring)
  rw [hLHS_simp, Matrix.add_apply]; congr 1
  · rw [diagDerivMatrix_def, Matrix.mul_apply]
    (conv_rhs => arg 2; ext s; rw [Matrix.mul_diagonal, Matrix.mul_apply])
    (conv_rhs =>
      arg 2; ext s; arg 1; arg 1; arg 2; ext r
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, nnTailHessian_apply])
    dsimp only [L, z, act, g]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_assoc _ _ _).symm)
  · rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, nnTailJacobian_apply]
    dsimp only [L, z, act, g]; rfl

/-- Equation `eq: hessian recursion`: layerwise Hessian recursion evaluated along the network
activations `Φ.hiddenActivation σ ℓ x` and pre-activations `Φ.preActivation σ (ℓ + 1) x`. -/
theorem nnTailHessian_step (Φ : NeuralNetwork.ANN) {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {ℓ : ℕ} (hℓ : ℓ < Φ.hiddenLength) (i : Fin Φ.outDim) (x : Fin Φ.inDim → ℝ) :
    nnTailHessian Φ σ ℓ i (Φ.hiddenActivation σ ℓ x) =
      (Φ.layerAt ℓ).weightᵀ * diagDerivMatrix σ' (Φ.preActivation σ (ℓ + 1) x) *
          nnTailHessian Φ σ (ℓ + 1) i (Φ.hiddenActivation σ (ℓ + 1) x) *
          diagDerivMatrix σ' (Φ.preActivation σ (ℓ + 1) x) * (Φ.layerAt ℓ).weight +
        (Φ.layerAt ℓ).weightᵀ *
          Matrix.diagonal (fun r ↦ σ'' (Φ.preActivation σ (ℓ + 1) x r) *
            nnTailJacobian Φ σ (ℓ + 1) (Φ.hiddenActivation σ (ℓ + 1) x) i r) *
          (Φ.layerAt ℓ).weight := by
  have hℓ_len : ℓ < Φ.length := by rw [Φ.hiddenLength_def] at hℓ; omega
  rw [nnTailHessian_step_at Φ hDeriv1 hDeriv2 hℓ i (Φ.hiddenActivation σ ℓ x),
    ← Φ.preActivation_succ_eq_layerAt_eval σ hℓ_len x,
    ← Φ.hiddenActivation_succ_eq_multidimAct σ hℓ x]

/-! ### Algorithm 8 (`alg: nn hess bounds`) and Interval Properties -/

/-- **Algorithm 8 (`alg: nn hess bounds`)**: interval Hessian matrix
`Hess_{Φ, i, ℓ, Σ, Σ', Σ''}(K)` computed by backward recursion from `L = Φ.hiddenLength` to `ℓ`. -/
noncomputable def hessBox (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ) (i : Fin Φ.outDim) (ℓ : ℕ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    Matrix (Fin (Φ.dimAt ℓ)) (Fin (Φ.dimAt ℓ)) (NonemptyInterval ℝ) :=
  if ℓ < Φ.hiddenLength then
    let Z := fvalPre Φ Fσ (ℓ + 1) K
    let D' := NonemptyInterval.diagMat (fun r ↦ Fσ' (Z r))
    let D'' := NonemptyInterval.diagMat (fun r ↦ Fσ'' (Z r) * jacBox Φ Fσ Fσ' (ℓ + 1) K i r)
    let Wt := NonemptyInterval.pureMat (Φ.layerAt ℓ).weightᵀ
    let W := NonemptyInterval.pureMat (Φ.layerAt ℓ).weight
    NonemptyInterval.matMul (NonemptyInterval.matMul (NonemptyInterval.matMul
      (NonemptyInterval.matMul Wt D') (hessBox Φ Fσ Fσ' Fσ'' i (ℓ + 1) K)) D') W +
      NonemptyInterval.matMul (NonemptyInterval.matMul Wt D'') W
  else 0
termination_by Φ.hiddenLength - ℓ
decreasing_by omega

lemma hessBox_def (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ) (i : Fin Φ.outDim) (ℓ : ℕ)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    hessBox Φ Fσ Fσ' Fσ'' i ℓ K =
      if ℓ < Φ.hiddenLength then
        let Z := fvalPre Φ Fσ (ℓ + 1) K
        let D' := NonemptyInterval.diagMat (fun r ↦ Fσ' (Z r))
        let D'' := NonemptyInterval.diagMat (fun r ↦ Fσ'' (Z r) * jacBox Φ Fσ Fσ' (ℓ + 1) K i r)
        let Wt := NonemptyInterval.pureMat (Φ.layerAt ℓ).weightᵀ
        let W := NonemptyInterval.pureMat (Φ.layerAt ℓ).weight
        NonemptyInterval.matMul (NonemptyInterval.matMul (NonemptyInterval.matMul
          (NonemptyInterval.matMul Wt D') (hessBox Φ Fσ Fσ' Fσ'' i (ℓ + 1) K)) D') W +
          NonemptyInterval.matMul (NonemptyInterval.matMul Wt D'') W
      else 0 := by rw [hessBox]

theorem hessBox_step (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ) (i : Fin Φ.outDim) {ℓ : ℕ}
    (hℓ : ℓ < Φ.hiddenLength) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    hessBox Φ Fσ Fσ' Fσ'' i ℓ K =
      NonemptyInterval.matMul (NonemptyInterval.matMul (NonemptyInterval.matMul
        (NonemptyInterval.matMul (NonemptyInterval.pureMat (Φ.layerAt ℓ).weightᵀ)
          (NonemptyInterval.diagMat (fun r ↦ Fσ' (fvalPre Φ Fσ (ℓ + 1) K r))))
        (hessBox Φ Fσ Fσ' Fσ'' i (ℓ + 1) K))
        (NonemptyInterval.diagMat (fun r ↦ Fσ' (fvalPre Φ Fσ (ℓ + 1) K r))))
        (NonemptyInterval.pureMat (Φ.layerAt ℓ).weight) +
      NonemptyInterval.matMul (NonemptyInterval.matMul
        (NonemptyInterval.pureMat (Φ.layerAt ℓ).weightᵀ)
        (NonemptyInterval.diagMat
          (fun r ↦ Fσ'' (fvalPre Φ Fσ (ℓ + 1) K r) * jacBox Φ Fσ Fσ' (ℓ + 1) K i r)))
        (NonemptyInterval.pureMat (Φ.layerAt ℓ).weight) := by
  rw [hessBox_def, ite_eq_left_iff.mpr fun h ↦ absurd hℓ h]

@[simp]
theorem hessBox_hiddenLength (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ) (i : Fin Φ.outDim)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    hessBox Φ Fσ Fσ' Fσ'' i Φ.hiddenLength K = 0 := by
  rw [hessBox_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]

private lemma pureMat_add {M N : Type*} (A B : Matrix M N ℝ) :
    NonemptyInterval.pureMat A + NonemptyInterval.pureMat B = NonemptyInterval.pureMat (A + B) := by
  ext r s <;> simp

private lemma pureMat_mem {M N : Type*} (W : Matrix M N ℝ) (r : M) (s : N) :
    W r s ∈ NonemptyInterval.pureMat W r s := by
  rw [NonemptyInterval.pureMat_apply]; exact NonemptyInterval.mem_pure.mpr rfl

private lemma mem_diagMat_of_mem {n : ℕ} {f : Fin n → ℝ} {F : Fin n → NonemptyInterval ℝ}
    (hf : ∀ r, f r ∈ F r) (r s : Fin n) :
    Matrix.diagonal f r s ∈ NonemptyInterval.diagMat F r s := by
  by_cases hrs : r = s
  · subst hrs; rw [Matrix.diagonal_apply_eq, NonemptyInterval.diagMat_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hf r
  · rw [Matrix.diagonal_apply_ne _ hrs, NonemptyInterval.diagMat_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hrs]; exact ⟨le_rfl, le_rfl⟩

/-- **Proposition `prop: hess interval extension`**: if `Fσ, Fσ', Fσ''` are global interval
extensions of `σ, σ', σ''`, then `hessBox Φ Fσ Fσ' Fσ'' i ℓ` is an interval extension of
`x ↦ nnTailHessian Φ σ ℓ i (Φ.hiddenActivation σ ℓ x)` for every `ℓ ≤ Φ.hiddenLength`. -/
theorem isBoxMatExtension_hessBox {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hext : IsGlobalIntervalExtension₁ σ Fσ) (hext' : IsGlobalIntervalExtension₁ σ' Fσ')
    (hext'' : IsGlobalIntervalExtension₁ σ'' Fσ'')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    (i : Fin Φ.outDim) {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) :
    NonemptyInterval.IsBoxMatExtension Ω
      (fun x ↦ nnTailHessian Φ σ ℓ i (Φ.hiddenActivation σ ℓ x))
      (hessBox Φ Fσ Fσ' Fσ'' i ℓ) := by
  suffices h : ∀ (m ℓ : ℕ), Φ.hiddenLength - ℓ = m → ℓ ≤ Φ.hiddenLength →
      NonemptyInterval.IsBoxMatExtension Ω
        (fun x ↦ nnTailHessian Φ σ ℓ i (Φ.hiddenActivation σ ℓ x))
        (hessBox Φ Fσ Fσ' Fσ'' i ℓ) from h (Φ.hiddenLength - ℓ) ℓ rfl hℓ
  intro m; induction m with
  | zero =>
    intro ℓ _ _; have hEq : ℓ = Φ.hiddenLength := by omega
    subst hEq; rw [NonemptyInterval.isBoxMatExtension_iff]; intro x _
    rw [hessBox_hiddenLength, nnTailHessian_hiddenLength]; ext r s <;> rfl
  | succ m ih =>
    intro ℓ _ _; have hlt : ℓ < Φ.hiddenLength := by omega
    have ih1 := ih (ℓ + 1) (by omega) (by omega)
    have hJac := isBoxMatExtension_jacBox hDeriv1 hext hext' Φ Ω (ℓ := ℓ + 1) (by omega)
    rw [NonemptyInterval.isBoxMatExtension_iff] at ih1 hJac ⊢; intro x hx
    rw [hessBox_step Φ Fσ Fσ' Fσ'' i hlt, ih1 x hx, hJac x hx, fvalPre_pureVec hext Φ (ℓ + 1) x]
    have hdiag' : NonemptyInterval.diagMat
          (fun r ↦ Fσ' (NonemptyInterval.pureVec (Φ.preActivation σ (ℓ + 1) x) r)) =
        NonemptyInterval.pureMat (diagDerivMatrix σ' (Φ.preActivation σ (ℓ + 1) x)) := by
      rw [show (fun r ↦ Fσ' (NonemptyInterval.pureVec (Φ.preActivation σ (ℓ + 1) x) r)) =
          NonemptyInterval.pureVec (fun r ↦ σ' (Φ.preActivation σ (ℓ + 1) x r)) from
        funext fun r ↦ by
          rw [NonemptyInterval.pureVec_apply, NonemptyInterval.pureVec_apply,
            (isGlobalIntervalExtension₁_iff σ' Fσ').mp hext' _],
        NonemptyInterval.diagMat_pureVec, diagDerivMatrix_def]
    have hdiag'' : NonemptyInterval.diagMat (fun r ↦
          Fσ'' (NonemptyInterval.pureVec (Φ.preActivation σ (ℓ + 1) x) r) * NonemptyInterval.pureMat
            (nnTailJacobian Φ σ (ℓ + 1) (Φ.hiddenActivation σ (ℓ + 1) x)) i r) =
        NonemptyInterval.pureMat (Matrix.diagonal (fun r ↦ σ'' (Φ.preActivation σ (ℓ + 1) x r) *
          nnTailJacobian Φ σ (ℓ + 1) (Φ.hiddenActivation σ (ℓ + 1) x) i r)) := by
      rw [show (fun r ↦ Fσ'' (NonemptyInterval.pureVec (Φ.preActivation σ (ℓ + 1) x) r) *
            NonemptyInterval.pureMat
              (nnTailJacobian Φ σ (ℓ + 1) (Φ.hiddenActivation σ (ℓ + 1) x)) i r) =
          NonemptyInterval.pureVec (fun r ↦ σ'' (Φ.preActivation σ (ℓ + 1) x r) *
            nnTailJacobian Φ σ (ℓ + 1) (Φ.hiddenActivation σ (ℓ + 1) x) i r) from
        funext fun r ↦ by
          rw [NonemptyInterval.pureVec_apply, NonemptyInterval.pureMat_apply,
            NonemptyInterval.pureVec_apply, (isGlobalIntervalExtension₁_iff σ'' Fσ'').mp hext'' _]
          ext <;> simp [mul_comm],
        NonemptyInterval.diagMat_pureVec]
    rw [hdiag', hdiag'']
    simp only [NonemptyInterval.matMul_pureMat, pureMat_add,
      nnTailHessian_step Φ hDeriv1 hDeriv2 hlt]

/-- Entrywise monotonicity of `hessBox` under global inclusion isotonicity of `Fσ`, `Fσ'`,
and `Fσ''`. -/
theorem hessBox_mono {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (hmono' : IsGlobalInclusionMonotonic₁ Fσ')
    (hmono'' : IsGlobalInclusionMonotonic₁ Fσ'')
    (Φ : NeuralNetwork.ANN) (i : Fin Φ.outDim) {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength)
    {K' K : Fin Φ.inDim → NonemptyInterval ℝ} (hKK' : K' ≤ K) (r s : Fin (Φ.dimAt ℓ)) :
    hessBox Φ Fσ Fσ' Fσ'' i ℓ K' r s ≤ hessBox Φ Fσ Fσ' Fσ'' i ℓ K r s := by
  suffices h : ∀ (m ℓ : ℕ), Φ.hiddenLength - ℓ = m → ℓ ≤ Φ.hiddenLength →
      ∀ r s, hessBox Φ Fσ Fσ' Fσ'' i ℓ K' r s ≤ hessBox Φ Fσ Fσ' Fσ'' i ℓ K r s from
    h (Φ.hiddenLength - ℓ) ℓ rfl hℓ r s
  intro m; induction m with
  | zero =>
    intro ℓ _ _ r s; have hEq : ℓ = Φ.hiddenLength := by omega
    subst hEq; rw [hessBox_hiddenLength, hessBox_hiddenLength]
  | succ m ih =>
    intro ℓ _ _ r s
    have hlt : ℓ < Φ.hiddenLength := by omega
    have hℓ1 : ℓ + 1 ≤ Φ.hiddenLength := by omega
    have hD' := NonemptyInterval.diagMat_mono fun t ↦
      (isGlobalInclusionMonotonic₁_iff Fσ').mp hmono' _ _ (fvalPre_mono hmono Φ (ℓ + 1) hKK' t)
    have hD'' := NonemptyInterval.diagMat_mono fun t ↦ NonemptyInterval.mul_mono_interval
      ((isGlobalInclusionMonotonic₁_iff Fσ'').mp hmono'' _ _ (fvalPre_mono hmono Φ (ℓ + 1) hKK' t))
      (jacBox_mono hmono hmono' Φ hℓ1 hKK' i t)
    rw [hessBox_step Φ Fσ Fσ' Fσ'' i hlt, hessBox_step Φ Fσ Fσ' Fσ'' i hlt]
    refine NonemptyInterval.add_mono_interval ?_ ?_
    · refine NonemptyInterval.matMul_mono ?_ (fun _ _ ↦ le_rfl) r s
      refine NonemptyInterval.matMul_mono ?_ hD'
      refine NonemptyInterval.matMul_mono ?_ (ih (ℓ + 1) (by omega) hℓ1)
      exact NonemptyInterval.matMul_mono (fun _ _ ↦ le_rfl) hD'
    · refine NonemptyInterval.matMul_mono ?_ (fun _ _ ↦ le_rfl) r s
      exact NonemptyInterval.matMul_mono (fun _ _ ↦ le_rfl) hD''

/-- **Proposition `prop: hess inclusion isotonic`**: `hessBox Φ Fσ Fσ' Fσ'' i ℓ` is entrywise
inclusion isotonic on subboxes of `Ω` for every `ℓ ≤ Φ.hiddenLength`. -/
theorem isBoxMatInclusionMonotonicOn_hessBox
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (hmono' : IsGlobalInclusionMonotonic₁ Fσ')
    (hmono'' : IsGlobalInclusionMonotonic₁ Fσ'')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    (i : Fin Φ.outDim) {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) :
    IsBoxMatInclusionMonotonicOn Ω (hessBox Φ Fσ Fσ' Fσ'' i ℓ) :=
  (isBoxMatInclusionMonotonicOn_iff Ω (hessBox Φ Fσ Fσ' Fσ'' i ℓ)).mpr
    fun _ _ _ _ hKK' r s ↦ hessBox_mono hmono hmono' hmono'' Φ i hℓ hKK' r s

/-- **Corollary `cor: hess int encl` (Moore form)**: if `Fσ, Fσ', Fσ''` are inclusion-isotonic
interval extensions of `σ, σ', σ''`, then `hessBox Φ Fσ Fσ' Fσ'' i ℓ` is a box matrix enclosure
of `x ↦ nnTailHessian Φ σ ℓ i (Φ.hiddenActivation σ ℓ x)`. -/
theorem isBoxMatEnclosure_hessBox_of_extension_of_mono {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hext : IsGlobalIntervalExtension₁ σ Fσ) (hext' : IsGlobalIntervalExtension₁ σ' Fσ')
    (hext'' : IsGlobalIntervalExtension₁ σ'' Fσ'')
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (hmono' : IsGlobalInclusionMonotonic₁ Fσ')
    (hmono'' : IsGlobalInclusionMonotonic₁ Fσ'')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    (i : Fin Φ.outDim) {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) :
    NonemptyInterval.IsBoxMatEnclosure Ω
      (fun x ↦ nnTailHessian Φ σ ℓ i (Φ.hiddenActivation σ ℓ x))
      (hessBox Φ Fσ Fσ' Fσ'' i ℓ) :=
  NonemptyInterval.isBoxMatEnclosure_of_extension_of_mono
    ((isBoxMatInclusionMonotonicOn_iff Ω (hessBox Φ Fσ Fσ' Fσ'' i ℓ)).mp
      (isBoxMatInclusionMonotonicOn_hessBox hmono hmono' hmono'' Φ Ω i hℓ))
    (isBoxMatExtension_hessBox hDeriv1 hDeriv2 hext hext' hext'' Φ Ω i hℓ)

/-- **Corollary `cor: hess int encl` (enclosure form)**: if `Fσ, Fσ', Fσ''` are global interval
enclosures of `σ, σ', σ''`, then `hessBox Φ Fσ Fσ' Fσ'' i ℓ` is a box matrix enclosure of
`x ↦ nnTailHessian Φ σ ℓ i (Φ.hiddenActivation σ ℓ x)` for every `ℓ ≤ Φ.hiddenLength`. -/
theorem isBoxMatEnclosure_hessBox {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ) (hEnc' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hEnc'' : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    (i : Fin Φ.outDim) {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) :
    NonemptyInterval.IsBoxMatEnclosure Ω
      (fun x ↦ nnTailHessian Φ σ ℓ i (Φ.hiddenActivation σ ℓ x))
      (hessBox Φ Fσ Fσ' Fσ'' i ℓ) := by
  have hmono := ((isGlobalIntervalEnclosure₁_iff σ Fσ).mp hEnc).1
  have hmono' := ((isGlobalIntervalEnclosure₁_iff σ' Fσ').mp hEnc').1
  have hmono'' := ((isGlobalIntervalEnclosure₁_iff σ'' Fσ'').mp hEnc'').1
  refine (NonemptyInterval.isBoxMatEnclosure_iff _ _ _).mpr
    ⟨(isBoxMatInclusionMonotonicOn_iff Ω (hessBox Φ Fσ Fσ' Fσ'' i ℓ)).mp
      (isBoxMatInclusionMonotonicOn_hessBox hmono hmono' hmono'' Φ Ω i hℓ), ?_⟩
  suffices h : ∀ (m ℓ : ℕ), Φ.hiddenLength - ℓ = m → ℓ ≤ Φ.hiddenLength →
      ∀ K, K ≤ Ω → ∀ x ∈ NonemptyInterval.boxSet K, ∀ j k,
        nnTailHessian Φ σ ℓ i (Φ.hiddenActivation σ ℓ x) j k ∈
          hessBox Φ Fσ Fσ' Fσ'' i ℓ K j k from h (Φ.hiddenLength - ℓ) ℓ rfl hℓ
  intro m; induction m with
  | zero =>
    intro ℓ _ _ K _ x _ j k; have hEq : ℓ = Φ.hiddenLength := by omega
    subst hEq; rw [hessBox_hiddenLength, nnTailHessian_hiddenLength]; exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    intro ℓ _ _ K hK x hx j k
    have hlt : ℓ < Φ.hiddenLength := by omega
    have hℓ1 : ℓ + 1 ≤ Φ.hiddenLength := by omega
    have ih1 := ih (ℓ + 1) (by omega) hℓ1 K hK x hx
    have hpre := (NonemptyInterval.isBoxIntervalEnclosure_iff _ _ _).mp
      (isBoxIntervalEnclosure_fvalPre hEnc Φ Ω (ℓ + 1))
    have hJac := (NonemptyInterval.isBoxMatEnclosure_iff _ _ _).mp
      (isBoxMatEnclosure_jacBox hDeriv1 hEnc hEnc' Φ Ω hℓ1)
    have hD' : ∀ r s, diagDerivMatrix σ' (Φ.preActivation σ (ℓ + 1) x) r s ∈
        NonemptyInterval.diagMat (fun t ↦ Fσ' (fvalPre Φ Fσ (ℓ + 1) K t)) r s := by
      rw [diagDerivMatrix_def]
      exact mem_diagMat_of_mem fun t ↦
        ((isGlobalIntervalEnclosure₁_iff σ' Fσ').mp hEnc').2 _ _ (hpre.2 K hK x hx t)
    have hD'' := mem_diagMat_of_mem fun t ↦ NonemptyInterval.mem_mul_of_mem
      (((isGlobalIntervalEnclosure₁_iff σ'' Fσ'').mp hEnc'').2 _ _ (hpre.2 K hK x hx t))
      (hJac.2 K hK x hx i t)
    rw [nnTailHessian_step Φ hDeriv1 hDeriv2 hlt i x, hessBox_step Φ Fσ Fσ' Fσ'' i hlt K,
      Matrix.add_apply, Matrix.add_apply]
    have ht1 := NonemptyInterval.mul_mem_matMul (NonemptyInterval.mul_mem_matMul
      (NonemptyInterval.mul_mem_matMul (NonemptyInterval.mul_mem_matMul
        (pureMat_mem (Φ.layerAt ℓ).weightᵀ) hD') ih1) hD')
      (pureMat_mem (Φ.layerAt ℓ).weight) j k
    have ht2 := NonemptyInterval.mul_mem_matMul
      (NonemptyInterval.mul_mem_matMul (pureMat_mem (Φ.layerAt ℓ).weightᵀ) hD'')
      (pureMat_mem (Φ.layerAt ℓ).weight) j k
    exact ⟨add_le_add ht1.1 ht2.1, add_le_add ht1.2 ht2.2⟩

private lemma isBoxMatInclusionMonotonicOn_matMul' {d m k n : ℕ}
    {Ω : Fin d → NonemptyInterval ℝ}
    {A : (Fin d → NonemptyInterval ℝ) → Matrix (Fin m) (Fin k) (NonemptyInterval ℝ)}
    {B : (Fin d → NonemptyInterval ℝ) → Matrix (Fin k) (Fin n) (NonemptyInterval ℝ)}
    (hA : IsBoxMatInclusionMonotonicOn Ω A) (hB : IsBoxMatInclusionMonotonicOn Ω B) :
    IsBoxMatInclusionMonotonicOn Ω (fun K ↦ NonemptyInterval.matMul (A K) (B K)) :=
  (isBoxMatInclusionMonotonicOn_iff _ _).mpr fun K' K hK' hK hKK' ↦
    NonemptyInterval.matMul_mono (((isBoxMatInclusionMonotonicOn_iff _ _).mp hA) K' K hK' hK hKK')
      (((isBoxMatInclusionMonotonicOn_iff _ _).mp hB) K' K hK' hK hKK')

/-- **Proposition `prop: hess hölder`**: if `Fσ, Fσ', Fσ''` are inclusion-isotonic global
Hölder interval maps, then `hessBox Φ Fσ Fσ' Fσ'' i ℓ` is matrix box-Hölder continuous on `Ω`
for every `ℓ ≤ Φ.hiddenLength`. -/
theorem isBoxMatHolder_hessBox
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {C_σ γ_σ C_σ' γ_σ' C_σ'' γ_σ'' : ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (hhold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    (hmono' : IsGlobalInclusionMonotonic₁ Fσ') (hhold' : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    (hmono'' : IsGlobalInclusionMonotonic₁ Fσ'')
    (hhold'' : IsGlobalIntervalHolder₁ Fσ'' C_σ'' γ_σ'')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    (i : Fin Φ.outDim) {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) :
    ∃ C > 0, ∃ γ ∈ Ioc 0 1,
      NonemptyInterval.IsBoxMatHolder Ω (hessBox Φ Fσ Fσ' Fσ'' i ℓ) C γ := by
  suffices h : ∀ (m ℓ : ℕ), Φ.hiddenLength - ℓ = m → ℓ ≤ Φ.hiddenLength →
      ∃ C > 0, ∃ γ ∈ Ioc 0 1,
        NonemptyInterval.IsBoxMatHolder Ω (hessBox Φ Fσ Fσ' Fσ'' i ℓ) C γ from
    h (Φ.hiddenLength - ℓ) ℓ rfl hℓ
  intro m; induction m with
  | zero =>
    intro ℓ _ _; have hEq : ℓ = Φ.hiddenLength := by omega
    subst hEq
    refine ⟨1, zero_lt_one, 1, ⟨zero_lt_one, le_rfl⟩,
      (NonemptyInterval.isBoxMatHolder_iff _ _ _ _).mpr ⟨zero_lt_one, ⟨zero_lt_one, le_rfl⟩,
        fun K _ ↦ ?_⟩⟩
    rw [hessBox_hiddenLength, show (0 : Matrix _ _ (NonemptyInterval ℝ)) =
        NonemptyInterval.pureMat (0 : Matrix _ _ ℝ) from by ext r s <;> rfl,
      NonemptyInterval.matWidth_pureMat, one_mul, Real.rpow_one]
    exact NonemptyInterval.boxWidth_nonneg K
  | succ m ih =>
    intro ℓ _ _; have hlt : ℓ < Φ.hiddenLength := by omega
    have hℓ1_le : ℓ + 1 ≤ Φ.hiddenLength := by omega
    have hℓ1_len : ℓ + 1 ≤ Φ.length := by rw [Φ.hiddenLength_def] at hlt; omega
    obtain ⟨_, _, _, _, hHold_H⟩ := ih (ℓ + 1) (by omega) hℓ1_le
    have hm_H := isBoxMatInclusionMonotonicOn_hessBox hmono hmono' hmono'' Φ Ω i hℓ1_le
    have hPreHold := isBoxHolder_fvalPre Φ hhold Ω (by omega) hℓ1_len
    have hD'Hold := isBoxMatHolder_diagMat_of_holder (isBoxHolder_multidimAct_comp hhold' hPreHold)
    have hmWt : IsBoxMatInclusionMonotonicOn Ω
        (fun _ ↦ NonemptyInterval.pureMat (Φ.layerAt ℓ).weightᵀ) :=
      (isBoxMatInclusionMonotonicOn_iff _ _).mpr fun _ _ _ _ _ _ _ ↦ le_rfl
    have hmD' : IsBoxMatInclusionMonotonicOn Ω
        (fun K ↦ NonemptyInterval.diagMat (fun r ↦ Fσ' (fvalPre Φ Fσ (ℓ + 1) K r))) :=
      (isBoxMatInclusionMonotonicOn_iff _ _).mpr fun _ _ _ _ hKK' ↦ NonemptyInterval.diagMat_mono
        fun r ↦ (isGlobalInclusionMonotonic₁_iff Fσ').mp hmono' _ _
          (fvalPre_mono hmono Φ (ℓ + 1) hKK' r)
    have hmWtD' := isBoxMatInclusionMonotonicOn_matMul' hmWt hmD'
    obtain ⟨_, _, hWtD'H⟩ := isBoxMatHolder_mul hmWtD' hm_H
      (isBoxMatHolder_mul_pureMat_left (Φ.layerAt ℓ).weightᵀ hD'Hold) hHold_H
    obtain ⟨_, _, hWtD'HD'⟩ := isBoxMatHolder_mul (isBoxMatInclusionMonotonicOn_matMul' hmWtD' hm_H)
      hmD' hWtD'H hD'Hold
    have hTerm1 := isBoxMatHolder_mul_pureMat_right hWtD'HD' (Φ.layerAt ℓ).weight
    have hm_act'' : NonemptyInterval.IsBoxInclusionMonotonicOn Ω
        (fun K r ↦ Fσ'' (fvalPre Φ Fσ (ℓ + 1) K r)) :=
      (NonemptyInterval.isBoxInclusionMonotonicOn_iff _ _).mpr fun _ _ _ _ hKK' r ↦
        (isGlobalInclusionMonotonic₁_iff Fσ'').mp hmono'' _ _ (fvalPre_mono hmono Φ (ℓ + 1) hKK' r)
    obtain ⟨_, _, _, _, hJac⟩ := isBoxMatHolder_jacBox hmono hhold hmono' hhold' Φ Ω hℓ1_le
    have hm_JacRow : NonemptyInterval.IsBoxInclusionMonotonicOn Ω
        (fun K r ↦ jacBox Φ Fσ Fσ' (ℓ + 1) K i r) :=
      (NonemptyInterval.isBoxInclusionMonotonicOn_iff _ _).mpr fun _ _ _ _ hKK' r ↦
        jacBox_mono hmono hmono' Φ hℓ1_le hKK' i r
    obtain ⟨_, _, hMulVec⟩ := isBoxHolder_entrywiseMul hm_act'' hm_JacRow
      (isBoxHolder_multidimAct_comp hhold'' hPreHold) (isBoxHolder_row_of_isBoxMatHolder hJac i)
    have hTerm2 := isBoxMatHolder_mul_pureMat_right (isBoxMatHolder_mul_pureMat_left
      (Φ.layerAt ℓ).weightᵀ (isBoxMatHolder_diagMat_of_holder hMulVec)) (Φ.layerAt ℓ).weight
    obtain ⟨C, hCpos, hAdd⟩ := isBoxMatHolder_add hTerm1 hTerm2
    have hAdd' := (NonemptyInterval.isBoxMatHolder_iff _ _ _ _).mp hAdd
    refine ⟨C, hCpos, _, hAdd'.2.1,
      (NonemptyInterval.isBoxMatHolder_iff _ _ _ _).mpr ⟨hCpos, hAdd'.2.1, fun K hK ↦ ?_⟩⟩
    rw [hessBox_step Φ Fσ Fσ' Fσ'' i hlt K]; exact hAdd'.2.2 K hK

/-- Scalar box-Hölder continuity of each entry `(j, k)` of `hessBox Φ Fσ Fσ' Fσ'' i ℓ` on `Ω`. -/
theorem isBoxHolder₁_hessBox_entry
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {C_σ γ_σ C_σ' γ_σ' C_σ'' γ_σ'' : ℝ}
    (hmono : IsGlobalInclusionMonotonic₁ Fσ) (hhold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    (hmono' : IsGlobalInclusionMonotonic₁ Fσ') (hhold' : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    (hmono'' : IsGlobalInclusionMonotonic₁ Fσ'')
    (hhold'' : IsGlobalIntervalHolder₁ Fσ'' C_σ'' γ_σ'')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    (i : Fin Φ.outDim) {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) (j k : Fin (Φ.dimAt ℓ)) :
    ∃ C > 0, ∃ γ ∈ Ioc 0 1,
      NonemptyInterval.IsBoxHolder₁ Ω (fun K ↦ hessBox Φ Fσ Fσ' Fσ'' i ℓ K j k) C γ := by
  obtain ⟨C, hC, γ, hγ, hMat⟩ :=
    isBoxMatHolder_hessBox hmono hhold hmono' hhold' hmono'' hhold'' Φ Ω i hℓ
  exact ⟨C, hC, γ, hγ, isBoxHolder₁_entry_of_isBoxMatHolder hMat j k⟩

/-- Scalar box interval enclosure of each entry `(j, k)` of `nnTailHessian` via `hessBox`. -/
theorem isBoxIntervalEnclosure₁_hessBox_entry {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hEnc : IsGlobalIntervalEnclosure₁ σ Fσ) (hEnc' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hEnc'' : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    (Φ : NeuralNetwork.ANN) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    (i : Fin Φ.outDim) {ℓ : ℕ} (hℓ : ℓ ≤ Φ.hiddenLength) (j k : Fin (Φ.dimAt ℓ)) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω
      (fun x ↦ nnTailHessian Φ σ ℓ i (Φ.hiddenActivation σ ℓ x) j k)
      (fun K ↦ hessBox Φ Fσ Fσ' Fσ'' i ℓ K j k) := by
  have hMat := (NonemptyInterval.isBoxMatEnclosure_iff _ _ _).mp
    (isBoxMatEnclosure_hessBox hDeriv1 hDeriv2 hEnc hEnc' hEnc'' Φ Ω i hℓ)
  exact (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr
    ⟨(NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mpr
      fun K' K hK' hK hKK' ↦ hMat.1 K' K hK' hK hKK' j k,
      fun K hK x hx ↦ hMat.2 K hK x hx j k⟩

/-! ### Corollary `corr:mainW2p` -/

/-- Exact partial derivative family `D^α Φ_i(x)` used in the `W^{2,p}` quadrature instance. -/
noncomputable def w2pDerivReal (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (α : MultiIndex Φ.inDim) (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) : ℝ :=
  multiIndexPartialDeriv α (fun y ↦ Φ.realize σ y i) x

lemma w2pDerivReal_def (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (α : MultiIndex Φ.inDim) :
    w2pDerivReal Φ σ α = fun x i ↦ multiIndexPartialDeriv α (fun y ↦ Φ.realize σ y i) x := by
  funext x i; rw [w2pDerivReal]

@[simp]
lemma w2pDerivReal_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (α : MultiIndex Φ.inDim)
    (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) :
    w2pDerivReal Φ σ α x i = multiIndexPartialDeriv α (fun y ↦ Φ.realize σ y i) x := by
  rw [w2pDerivReal]

lemma w2pDerivReal_zero (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    (i : Fin Φ.outDim) : w2pDerivReal Φ σ 0 x i = Φ.realize σ x i := by
  rw [w2pDerivReal_apply, multiIndexPartialDeriv_zero]

/-- Derivative box enclosure `F_{Φ, α, i}(K)` for `|α| ≤ 2`: uses `fvalOut` for `α = 0`,
`jacBox ... 0 K i j` for `|α| = 1`, and canonicalized `hessBox ... i 0 K (min j k) (max j k)`
for `|α| = 2`, computed via `List.find?`. -/
noncomputable def w2pDerivEncl (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (α : MultiIndex Φ.inDim) (i : Fin Φ.outDim)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  match (List.finRange Φ.inDim).find? (fun j ↦ α j != 0) with
  | none => fvalOut Φ Fσ K i
  | some j =>
    if α j == 1 then
      match (List.finRange Φ.inDim).find? (fun k ↦ (k != j) && (α k != 0)) with
      | none => jacBox Φ Fσ Fσ' 0 K i j
      | some k => hessBox Φ Fσ Fσ' Fσ'' i 0 K (min j k) (max j k)
    else hessBox Φ Fσ Fσ' Fσ'' i 0 K j j

lemma w2pDerivEncl_def (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (α : MultiIndex Φ.inDim) (i : Fin Φ.outDim) :
    w2pDerivEncl Φ Fσ Fσ' Fσ'' α i = fun K ↦
      match (List.finRange Φ.inDim).find? (fun j ↦ α j != 0) with
      | none => fvalOut Φ Fσ K i
      | some j =>
        if α j == 1 then
          match (List.finRange Φ.inDim).find? (fun k ↦ (k != j) && (α k != 0)) with
          | none => jacBox Φ Fσ Fσ' 0 K i j
          | some k => hessBox Φ Fσ Fσ' Fσ'' i 0 K (min j k) (max j k)
        else hessBox Φ Fσ Fσ' Fσ'' i 0 K j j := by
  funext K; rw [w2pDerivEncl]; rfl

@[simp]
lemma w2pDerivEncl_zero (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (i : Fin Φ.outDim) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    w2pDerivEncl Φ Fσ Fσ' Fσ'' 0 i K = fvalOut Φ Fσ K i := by
  have hnone : (List.finRange Φ.inDim).find? (fun j ↦ ((0 : MultiIndex Φ.inDim) j != 0)) =
      none := List.find?_eq_none.mpr fun j _ ↦ by simp
  rw [w2pDerivEncl, hnone]

@[simp]
lemma w2pDerivEncl_unitMultiIndex (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (j : Fin Φ.inDim) (i : Fin Φ.outDim) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    w2pDerivEncl Φ Fσ Fσ' Fσ'' (MeasureTheory.unitMultiIndex j) i K =
      jacBox Φ Fσ Fσ' 0 K i j := by
  have h1 : (List.finRange Φ.inDim).find? (fun r ↦ (MeasureTheory.unitMultiIndex j r != 0)) =
      some j := by
    cases h : (List.finRange Φ.inDim).find? (fun r ↦ (MeasureTheory.unitMultiIndex j r != 0)) with
    | none =>
      have hff := List.find?_eq_none.mp h j (List.mem_finRange j)
      simp [MeasureTheory.unitMultiIndex_self] at hff
    | some r =>
      have hr := List.find?_some (p := fun s ↦ MeasureTheory.unitMultiIndex j s != 0) h
      have hrj : r = j := by by_contra hne; simp [MeasureTheory.unitMultiIndex_of_ne hne] at hr
      subst hrj; rfl
  have h2 : (List.finRange Φ.inDim).find?
      (fun k ↦ (k != j) && (MeasureTheory.unitMultiIndex j k != 0)) = none := by
    refine List.find?_eq_none.mpr fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [MeasureTheory.unitMultiIndex_of_ne hkj]
  rw [w2pDerivEncl, h1]; simp [MeasureTheory.unitMultiIndex_self, h2]

private lemma hessBox_zero_congr {Φ : NeuralNetwork.ANN}
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {i : Fin Φ.outDim} {K : Fin Φ.inDim → NonemptyInterval ℝ}
    {a₁ a₂ b₁ b₂ : Fin Φ.inDim} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    hessBox Φ Fσ Fσ' Fσ'' i 0 K a₁ b₁ = hessBox Φ Fσ Fσ' Fσ'' i 0 K a₂ b₂ := by
  subst ha hb; rfl

/-- Canonicalized evaluation of `w2pDerivEncl` at any order-`2` multi-index `unitMultiIndex j +
unitMultiIndex k`. -/
lemma w2pDerivEncl_add_unitMultiIndex_eq (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (j k : Fin Φ.inDim) (i : Fin Φ.outDim) (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    w2pDerivEncl Φ Fσ Fσ' Fσ''
        (MeasureTheory.unitMultiIndex j + MeasureTheory.unitMultiIndex k) i K =
      hessBox Φ Fσ Fσ' Fσ'' i 0 K (min j k) (max j k) := by
  let α : MultiIndex Φ.inDim := MeasureTheory.unitMultiIndex j + MeasureTheory.unitMultiIndex k
  change w2pDerivEncl Φ Fσ Fσ' Fσ'' α i K = _; rw [w2pDerivEncl]
  have mem_supp : ∀ {r : Fin Φ.inDim}, α r ≠ 0 → r = j ∨ r = k := by
    intro r hr; by_contra hnot; push Not at hnot
    simp [α, MeasureTheory.unitMultiIndex_of_ne hnot.1,
      MeasureTheory.unitMultiIndex_of_ne hnot.2] at hr
  cases h1 : (List.finRange Φ.inDim).find? (fun r ↦ α r != 0) with
  | none =>
    have hff := List.find?_eq_none.mp h1 j (List.mem_finRange j)
    simp [α, MeasureTheory.unitMultiIndex_self] at hff
  | some a =>
    have ha_jk := mem_supp (by simpa using List.find?_some (p := fun r ↦ α r != 0) h1)
    by_cases hjk : j = k
    · subst hjk
      have haj : a = j := by rcases ha_jk with rfl | rfl <;> rfl
      subst haj; have hαa : α a = 2 := by simp [α, MeasureTheory.unitMultiIndex_self]
      dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ by simp [hαa] at h]
      exact hessBox_zero_congr (min_self a).symm (max_self a).symm
    · let b := if a = j then k else j
      have hprop : a ≠ b ∧ α a = 1 ∧ α b = 1 ∧ min a b = min j k ∧ max a b = max j k := by
        rcases ha_jk with rfl | rfl <;> simp [b, α, hjk, Ne.symm hjk,
          MeasureTheory.unitMultiIndex_self, MeasureTheory.unitMultiIndex_of_ne,
          min_comm, max_comm]
      have h2 : (List.finRange Φ.inDim).find? (fun s ↦ (s != a) && (α s != 0)) = some b := by
        cases h : (List.finRange Φ.inDim).find? (fun s ↦ (s != a) && (α s != 0)) with
        | none =>
          have hff := List.find?_eq_none.mp h b (List.mem_finRange b)
          simp [hprop.1.symm, hprop.2.2.1] at hff
        | some c =>
          have hc := (Bool.and_eq_true _ _).mp
            (List.find?_some (p := fun s ↦ (s != a) && (α s != 0)) h)
          have hca : c ≠ a := bne_iff_ne.mp hc.1
          have hc_jk := mem_supp (bne_iff_ne.mp hc.2)
          have hcb : c = b := by
            rcases ha_jk with rfl | rfl <;> rcases hc_jk with rfl | rfl
            · exact absurd rfl hca
            · simp [b]
            · simp [b, Ne.symm hjk]
            · exact absurd rfl hca
          subst hcb; rfl
      dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd (beq_iff_eq.mpr hprop.2.1) h, h2]
      exact hessBox_zero_congr hprop.2.2.2.1 hprop.2.2.2.2

@[simp]
lemma w2pDerivEncl_add_unitMultiIndex (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ)
    {j k : Fin Φ.inDim} (hjk : j ≤ k) (i : Fin Φ.outDim)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    w2pDerivEncl Φ Fσ Fσ' Fσ''
        (MeasureTheory.unitMultiIndex j + MeasureTheory.unitMultiIndex k) i K =
      hessBox Φ Fσ Fσ' Fσ'' i 0 K j k :=
  (w2pDerivEncl_add_unitMultiIndex_eq Φ Fσ Fσ' Fσ'' j k i K).trans
    (hessBox_zero_congr (min_eq_left hjk) (max_eq_right hjk))

/-- The `W^{2,p}(Ω; ℝ^{d_{L+1}})` integrand `f_{Φ, 2, p}`. -/
noncomputable def w2pIntegrand (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ)
    (x : Fin Φ.inDim → ℝ) : ℝ :=
  sobolevIntegrand 2 p (w2pDerivReal Φ σ) x

lemma w2pIntegrand_def (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ) :
    w2pIntegrand Φ σ p = sobolevIntegrand 2 p (w2pDerivReal Φ σ) := by
  funext x; rw [w2pIntegrand]

@[simp]
lemma w2pIntegrand_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ) (x : Fin Φ.inDim → ℝ) :
    w2pIntegrand Φ σ p x = sobolevIntegrand 2 p (w2pDerivReal Φ σ) x := by
  rw [w2pIntegrand]

lemma w2pIntegrand_nonneg (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (p : ℝ) (x : Fin Φ.inDim → ℝ) :
    0 ≤ w2pIntegrand Φ σ p x :=
  sobolevIntegrand_nonneg 2 p (w2pDerivReal Φ σ) x

/-- The `W^{2,p}` interval enclosure `F_{Φ, 2, p}(K)` built from `fvalOut`, `jacBox`, and
`hessBox`. -/
noncomputable def w2pEnclosure (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  sobolevIntervalEnclosure 2 p hp (w2pDerivEncl Φ Fσ Fσ' Fσ'') K

lemma w2pEnclosure_def (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p) :
    w2pEnclosure Φ Fσ Fσ' Fσ'' p hp =
      sobolevIntervalEnclosure 2 p hp (w2pDerivEncl Φ Fσ Fσ' Fσ'') := by
  funext K; rw [w2pEnclosure]

@[simp]
lemma w2pEnclosure_apply (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    w2pEnclosure Φ Fσ Fσ' Fσ'' p hp K =
      sobolevIntervalEnclosure 2 p hp (w2pDerivEncl Φ Fσ Fσ' Fσ'') K := by
  rw [w2pEnclosure]

theorem w2pEnclosure_fst_nonneg (Φ : NeuralNetwork.ANN)
    (Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p)
    (K : Fin Φ.inDim → NonemptyInterval ℝ) :
    0 ≤ (w2pEnclosure Φ Fσ Fσ' Fσ'' p hp K).fst :=
  sobolevIntervalEnclosure_fst_nonneg 2 p hp _ K

private lemma isBoxIntervalEnclosure₁_congr' {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {f g : (Fin d → ℝ) → ℝ} {F G : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (hf : ∀ x, f x = g x) (hF : ∀ K, F K = G K)
    (hG : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω f F := by
  have h := (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp hG
  exact (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr
    ⟨(NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mpr fun K' K hK' hK hKK' ↦ by
      rw [hF, hF]; exact ((NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp h.1)
        K' K hK' hK hKK',
     fun K hK x hx ↦ by rw [hf, hF]; exact h.2 K hK x hx⟩

private lemma isBoxIntervalEnclosure₁_w2pDerivEncl (Φ : NeuralNetwork.ANN) {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ) (hFσ' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hFσ'' : IsGlobalIntervalEnclosure₁ σ'' Fσ'') (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    ∀ α ∈ MeasureTheory.multiIndicesLe Φ.inDim 2, ∀ i : Fin Φ.outDim,
      NonemptyInterval.IsBoxIntervalEnclosure₁ Ω
        (fun x ↦ w2pDerivReal Φ σ α x i) (w2pDerivEncl Φ Fσ Fσ' Fσ'' α i) := by
  intro α hα i
  rcases mem_multiIndicesLe_two_iff.mp hα with rfl | ⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩
  · have hOut := (NonemptyInterval.isBoxIntervalEnclosure_iff _ _ _).mp
      (isBoxIntervalEnclosure_fvalOut hFσ Φ Ω)
    exact isBoxIntervalEnclosure₁_congr' (fun x ↦ w2pDerivReal_zero Φ σ x i)
      (w2pDerivEncl_zero Φ Fσ Fσ' Fσ'' i)
      ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr
        ⟨(NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mpr fun K' K hK' hK hKK' ↦
          ((NonemptyInterval.isBoxInclusionMonotonicOn_iff _ _).mp hOut.1) K' K hK' hK hKK' i,
         fun K hK x hx ↦ hOut.2 K hK x hx i⟩)
  · exact isBoxIntervalEnclosure₁_congr'
      (fun x ↦ by simp only [w2pDerivReal_apply,
        ← nnTailJacobian_zero_eq_multiIndexPartialDeriv, Φ.hiddenActivation_zero])
      (w2pDerivEncl_unitMultiIndex Φ Fσ Fσ' Fσ'' j i)
      (isBoxIntervalEnclosure₁_jacBox_entry hDeriv1 hFσ hFσ' Φ Ω (Nat.zero_le _) i j)
  · exact isBoxIntervalEnclosure₁_congr'
      (fun x ↦ by simp only [w2pDerivReal_apply,
        multiIndexPartialDeriv_eq_coordSecondPartial_of_le _ hjk, ← nnTailHessian_zero_apply,
        Φ.hiddenActivation_zero])
      (w2pDerivEncl_add_unitMultiIndex Φ Fσ Fσ' Fσ'' hjk i)
      (isBoxIntervalEnclosure₁_hessBox_entry hDeriv1 hDeriv2 hFσ hFσ' hFσ'' Φ Ω i
        (Nat.zero_le _) j k)

/-- The `W^{2,p}` quadrature problem instance `P_{2,p} = (f_{Φ,2,p}, F_{Φ,2,p}, Ω)` of
Corollary `corr:mainW2p`. -/
noncomputable def w2pProblemInstance (Φ : NeuralNetwork.ANN) {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ) (hFσ' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hFσ'' : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    (p : ℝ) (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) : ProblemInstance Ω where
  integrand := w2pIntegrand Φ σ p
  enclosure := w2pEnclosure Φ Fσ Fσ' Fσ'' p (by linarith)
  isEnclosure :=
    isBoxIntervalEnclosure₁_sobolevIntervalEnclosure (by linarith)
      (isBoxIntervalEnclosure₁_w2pDerivEncl Φ hDeriv1 hDeriv2 hFσ hFσ' hFσ'' Ω)

@[simp]
lemma w2pProblemInstance_integrand (Φ : NeuralNetwork.ANN) {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ) (hFσ' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hFσ'' : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    (p : ℝ) (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    (w2pProblemInstance Φ hDeriv1 hDeriv2 hFσ hFσ' hFσ'' p hp Ω).integrand =
      w2pIntegrand Φ σ p := by rw [w2pProblemInstance]

@[simp]
lemma w2pProblemInstance_enclosure (Φ : NeuralNetwork.ANN) {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ Fσ' Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ : IsGlobalIntervalEnclosure₁ σ Fσ) (hFσ' : IsGlobalIntervalEnclosure₁ σ' Fσ')
    (hFσ'' : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    (p : ℝ) (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    (w2pProblemInstance Φ hDeriv1 hDeriv2 hFσ hFσ' hFσ'' p hp Ω).enclosure =
      w2pEnclosure Φ Fσ Fσ' Fσ'' p (by linarith) := by rw [w2pProblemInstance]

private lemma isBoxHolder₁_congr' {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {F G : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C γ : ℝ}
    (hF : ∀ K, F K = G K) (hG : NonemptyInterval.IsBoxHolder₁ Ω G C γ) :
    NonemptyInterval.IsBoxHolder₁ Ω F C γ := by
  have h := (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp hG
  exact (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr
    ⟨h.1, h.2.1, fun K hK ↦ by rw [hF]; exact h.2.2 K hK⟩

/-- Box Hölder continuity of `w2pEnclosure` on subboxes of `Ω`. -/
theorem isBoxHolder₁_w2pEnclosure (Φ : NeuralNetwork.ANN) (hout : 0 < Φ.outDim)
    {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    {C_σ γ_σ : ℝ} (hFσ_hold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    {Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    {C_σ' γ_σ' : ℝ} (hFσ'_hold : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    {Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ''_enc : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    {C_σ'' γ_σ'' : ℝ} (hFσ''_hold : IsGlobalIntervalHolder₁ Fσ'' C_σ'' γ_σ'')
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    ∃ C > 0, ∃ γ ∈ Ioc 0 1,
      NonemptyInterval.IsBoxHolder₁ Ω (w2pEnclosure Φ Fσ Fσ' Fσ'' p (by linarith)) C γ := by
  have hmono := ((isGlobalIntervalEnclosure₁_iff σ Fσ).mp hFσ_enc).1
  have hmono' := ((isGlobalIntervalEnclosure₁_iff σ' Fσ').mp hFσ'_enc).1
  have hmono'' := ((isGlobalIntervalEnclosure₁_iff σ'' Fσ'').mp hFσ''_enc).1
  have hOutHold := (NonemptyInterval.isBoxHolder_iff _ _ _ _).mp (isBoxHolder_fvalOut Φ hFσ_hold Ω)
  have hHoldAll : ∀ (α : MultiIndex Φ.inDim) (i : Fin Φ.outDim),
      ∃ C γ, α ∈ MeasureTheory.multiIndicesLe Φ.inDim 2 →
        NonemptyInterval.IsBoxHolder₁ Ω (w2pDerivEncl Φ Fσ Fσ' Fσ'' α i) C γ := by
    intro α i; by_cases hα : α ∈ MeasureTheory.multiIndicesLe Φ.inDim 2
    · rcases mem_multiIndicesLe_two_iff.mp hα with rfl | ⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩
      · refine ⟨max (fvalHolderConst Φ C_σ γ_σ Φ.length) 1, γ_σ ^ (Φ.length - 1), fun _ ↦
          isBoxHolder₁_congr' (w2pDerivEncl_zero Φ Fσ Fσ' Fσ'' i)
            ((NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr ⟨hOutHold.1, hOutHold.2.1,
              fun K hK ↦ (NonemptyInterval.length_apply_le_boxWidth (fvalOut Φ Fσ K) i).trans
                (hOutHold.2.2 K hK)⟩)⟩
      · obtain ⟨C, _, γ, _, hJ⟩ := isBoxHolder₁_jacBox_entry hmono hFσ_hold hmono' hFσ'_hold
          Φ Ω (Nat.zero_le _) i j
        exact ⟨C, γ, fun _ ↦ isBoxHolder₁_congr' (w2pDerivEncl_unitMultiIndex Φ Fσ Fσ' Fσ'' j i) hJ⟩
      · obtain ⟨C, _, γ, _, hH⟩ := isBoxHolder₁_hessBox_entry hmono hFσ_hold hmono' hFσ'_hold
          hmono'' hFσ''_hold Φ Ω i (Nat.zero_le _) j k
        exact ⟨C, γ, fun _ ↦
          isBoxHolder₁_congr' (w2pDerivEncl_add_unitMultiIndex Φ Fσ Fσ' Fσ'' hjk i) hH⟩
    · exact ⟨1, 1, fun h ↦ absurd h hα⟩
  choose C_arr γ_arr hHold_arr using hHoldAll
  obtain ⟨_, C_tot, hCpos, hHold⟩ := isBoxHolder₁_sobolevIntervalEnclosure hout hp
    (isBoxIntervalEnclosure₁_w2pDerivEncl Φ hDeriv1 hDeriv2 hFσ_enc hFσ'_enc hFσ''_enc Ω)
    fun α hα i ↦ hHold_arr α i hα
  have hHold' := (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp hHold
  refine ⟨C_tot, hCpos, _, hHold'.2.1, ?_⟩; rw [w2pEnclosure_def]; exact hHold

/-- Any activation `σ` satisfying `hDeriv1`, `hDeriv2`, and `hFσ''_enc`/`hFσ''_hold` yields a
`C²` network realization `Φ.realize σ`. -/
theorem contDiff_two_realize (Φ : NeuralNetwork.ANN) {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ''_enc : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    {C_σ'' γ_σ'' : ℝ} (hFσ''_hold : IsGlobalIntervalHolder₁ Fσ'' C_σ'' γ_σ'') :
    ContDiff ℝ 2 (Φ.realize σ) :=
  Φ.contDiff_realize
    (contDiff_two_of_hasDerivAt_holder_enclosures hDeriv1 hDeriv2 hFσ''_enc hFσ''_hold)

private lemma continuous_w2pDerivReal (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ}
    (hΦ_cd : ContDiff ℝ 2 (Φ.realize σ)) {α : MultiIndex Φ.inDim}
    (hα : α ∈ MeasureTheory.multiIndicesLe Φ.inDim 2) (i : Fin Φ.outDim) :
    Continuous (fun x ↦ w2pDerivReal Φ σ α x i) := by
  have hcd_i : ContDiff ℝ (2 : ℕ) (fun y ↦ Φ.realize σ y i) :=
    (contDiff_apply ℝ (fun _ : Fin Φ.outDim ↦ ℝ) i).comp hΦ_cd
  rcases mem_multiIndicesLe_two_iff.mp hα with rfl | ⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩
  · simp_rw [w2pDerivReal_zero]; exact (continuous_apply i).comp hΦ_cd.continuous
  · have hcont := (hcd_i.of_le (by norm_num)).continuous_fderiv one_ne_zero
    have heq : (fun x ↦ w2pDerivReal Φ σ (MeasureTheory.unitMultiIndex j) x i) =
        fun x ↦ fderiv ℝ (fun y ↦ Φ.realize σ y i) x (Pi.single j 1) := funext fun x ↦ by
      rw [w2pDerivReal_apply, ← coordPartial_eq_multiIndexPartialDeriv, coordPartial_apply]
    rw [heq]; exact hcont.clm_apply continuous_const
  · have hcp : coordPartial (fun y ↦ Φ.realize σ y i) j = fun y ↦
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ)))
          (fderiv ℝ (fun w ↦ Φ.realize σ w i) y) := rfl
    have hcd_partial : ContDiff ℝ 1 (coordPartial (fun y ↦ Φ.realize σ y i) j) := by
      rw [hcp]
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp
        (hcd_i.fderiv_right (m := 1) (by norm_num))
    have hcont := hcd_partial.continuous_fderiv one_ne_zero
    have heq : (fun x ↦ w2pDerivReal Φ σ
          (MeasureTheory.unitMultiIndex j + MeasureTheory.unitMultiIndex k) x i) =
        fun x ↦ fderiv ℝ (coordPartial (fun y ↦ Φ.realize σ y i) j) x (Pi.single k 1) :=
      funext fun x ↦ by
        rw [w2pDerivReal_apply, multiIndexPartialDeriv_eq_coordSecondPartial_of_le _ hjk,
          coordSecondPartial_apply]
    rw [heq]; exact hcont.clm_apply continuous_const

/-- Under `C²` smoothness of `Φ.realize σ` and `1 ≤ p`, the `W^{2,p}` integrand is continuous on
every compact box `boxSet Ω`. -/
theorem continuousOn_w2pIntegrand (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ}
    (hΦ_cd : ContDiff ℝ 2 (Φ.realize σ)) {p : ℝ} (hp : 1 ≤ p)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    ContinuousOn (w2pIntegrand Φ σ p) (NonemptyInterval.boxSet Ω) := by
  rw [w2pIntegrand_def]
  exact continuousOn_sobolevIntegrand (by linarith) fun α hα i ↦
    (continuous_w2pDerivReal Φ hΦ_cd hα i).continuousOn

/-- Every `C²` network `Φ.realize σ` belongs to `W^{2,p}(boxSet Ω; ℝ^{d_{L+1}})` for `1 ≤ p`
with weak derivative family `w2pDerivReal Φ σ`. -/
theorem isInSobolev_two_realize (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ}
    (hΦ_cd : ContDiff ℝ 2 (Φ.realize σ)) {p : ℝ} (hp : 1 ≤ p)
    (Ω : Fin Φ.inDim → NonemptyInterval ℝ) :
    IsInSobolev 2 p (NonemptyInterval.boxSet Ω) (Φ.realize σ) (w2pDerivReal Φ σ) := by
  rw [isInSobolev_iff]
  refine ⟨hp, fun i ↦ ?_, fun α hα i ↦ ?_⟩
  · simp_rw [w2pDerivReal_zero]; exact Filter.EventuallyEq.rfl
  · have hcd_i : ContDiff ℝ (2 : ℕ) (fun y ↦ Φ.realize σ y i) :=
      (contDiff_apply ℝ (fun _ : Fin Φ.outDim ↦ ℝ) i).comp hΦ_cd
    have hweak := hasMultiIndexWeakDerivOn_of_contDiff (Ω := NonemptyInterval.boxSet Ω)
      hcd_i (MeasureTheory.mem_multiIndicesLe.mp hα)
    have hpow : Continuous (fun x ↦ |w2pDerivReal Φ σ α x i| ^ p) :=
      (continuous_w2pDerivReal Φ hΦ_cd hα i).abs.rpow_const fun _ ↦ .inr (by linarith)
    exact ⟨hweak, hpow.continuousOn.integrableOn_compact (NonemptyInterval.isCompact_boxSet Ω)⟩

/-- **Corollary `corr:mainW2p`**: for any neural network `Φ` with `0 < Φ.outDim`, twice
differentiable activation `σ` with derivatives `σ', σ''` everywhere, Hölder-continuous global
interval enclosures `Fσ, Fσ', Fσ''` of `σ, σ', σ''`, `1 ≤ p < ∞`, positive-weight
constant-exact quadrature rule `I`, and parameters `θ, ρ ∈ (0, 1)`, `Φ.realize σ` is `C²` and
belongs to `W^{2,p}(Ω; ℝ^{d_{L+1}})`, the problem `P_{2,p}` and algorithm `A_{θ,ρ}` form a
certifiable and converging pair with geometric error decay `q = 1 - θ(1 - ρ) ∈ (0, 1)` and
certified `W^{2,p}`-norm error bound `|‖Φ‖_{W^{2,p}(Ω; ℝ^{d_{L+1}})} - Q_n^{1/p}| ≤ η_n^{1/p}`
for all `n ∈ ℕ`. -/
theorem w2p_convergence (Φ : NeuralNetwork.ANN) (hout : 0 < Φ.outDim)
    {σ σ' σ'' : ℝ → ℝ}
    (hDeriv1 : ∀ t, HasDerivAt σ (σ' t) t) (hDeriv2 : ∀ t, HasDerivAt σ' (σ'' t) t)
    {Fσ : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ_enc : IsGlobalIntervalEnclosure₁ σ Fσ)
    {C_σ γ_σ : ℝ} (hFσ_hold : IsGlobalIntervalHolder₁ Fσ C_σ γ_σ)
    {Fσ' : NonemptyInterval ℝ → NonemptyInterval ℝ} (hFσ'_enc : IsGlobalIntervalEnclosure₁ σ' Fσ')
    {C_σ' γ_σ' : ℝ} (hFσ'_hold : IsGlobalIntervalHolder₁ Fσ' C_σ' γ_σ')
    {Fσ'' : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hFσ''_enc : IsGlobalIntervalEnclosure₁ σ'' Fσ'')
    {C_σ'' γ_σ'' : ℝ} (hFσ''_hold : IsGlobalIntervalHolder₁ Fσ'' C_σ'' γ_σ'')
    {p : ℝ} (hp : 1 ≤ p) (Ω : Fin Φ.inDim → NonemptyInterval ℝ)
    {I : QuadratureRule Φ.inDim Ω} (hI : I.IsPositiveWeightExactConst)
    {θ ρ : ℝ} (hθ : θ ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) :
    let P := w2pProblemInstance Φ hDeriv1 hDeriv2 hFσ_enc hFσ'_enc hFσ''_enc p hp Ω
    ContDiff ℝ 2 (Φ.realize σ) ∧
      ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) ∧
      IsInSobolev 2 p (NonemptyInterval.boxSet Ω) (Φ.realize σ) (w2pDerivReal Φ σ) ∧
      ∃ C > 0, ∃ γ ∈ Ioc 0 1, NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C γ ∧
        let A := mainAlgorithmInstance Φ.inDim Ω I P.enclosure C γ θ ρ
        let q := 1 - θ * (1 - ρ)
        IsCertifiablePair P A ∧ IsConvergingPair P A θ ρ ∧ q ∈ Ioo 0 1 ∧
          (∀ n : ℕ, (adaQuad A P n).2 ≤ q ^ n * (adaQuad A P 0).2) ∧
          Tendsto (fun n : ℕ ↦ (adaQuad A P n).2) atTop (𝓝 0) ∧
          (∀ n : ℕ, 0 ≤ (adaQuad A P n).1) ∧
          (∀ n : ℕ, |sobolevNorm 2 p (NonemptyInterval.boxSet Ω) (w2pDerivReal Φ σ) -
              (adaQuad A P n).1 ^ (1 / p)| ≤ (adaQuad A P n).2 ^ (1 / p)) ∧
          Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / p)) atTop (𝓝 0) := by
  dsimp only
  set P := w2pProblemInstance Φ hDeriv1 hDeriv2 hFσ_enc hFσ'_enc hFσ''_enc p hp Ω
  have hΦ_cd := contDiff_two_realize Φ hDeriv1 hDeriv2 hFσ''_enc hFσ''_hold
  have hf_cont : ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) := by
    rw [w2pProblemInstance_integrand]; exact continuousOn_w2pIntegrand Φ hΦ_cd hp Ω
  have hSob := isInSobolev_two_realize Φ hΦ_cd hp Ω
  obtain ⟨C, hCpos, γ, hγ, hhold0⟩ := isBoxHolder₁_w2pEnclosure Φ hout hDeriv1 hDeriv2
    hFσ_enc hFσ_hold hFσ'_enc hFσ'_hold hFσ''_enc hFσ''_hold hp Ω
  have hhold : NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C γ := by
    rw [w2pProblemInstance_enclosure]; exact hhold0
  refine ⟨hΦ_cd, hf_cont, hSob, C, hCpos, γ, hγ, hhold, ?_⟩
  set A := mainAlgorithmInstance Φ.inDim Ω I P.enclosure C γ θ ρ
  have hpair := certifiable_and_converging_of_holder hI hf_cont hhold hθ hρ
  obtain ⟨hq, hdecay, hlim⟩ := convergence_bound hpair.2
  have hfst : ∀ K, K ≤ Ω → 0 ≤ (P.enclosure K).fst := fun K _ ↦ by
    rw [w2pProblemInstance_enclosure]
    exact w2pEnclosure_fst_nonneg Φ Fσ Fσ' Fσ'' p (by linarith) K
  have hQ_nn : ∀ n : ℕ, 0 ≤ (adaQuad A P n).1 := adaQuad_fst_nonneg_of_fst_nonneg hI hfst
  have hnorm_eq : (∫ x in NonemptyInterval.boxSet Ω, P.integrand x) ^ (1 / p) =
      sobolevNorm 2 p (NonemptyInterval.boxSet Ω) (w2pDerivReal Φ σ) := by
    rw [w2pProblemInstance_integrand, w2pIntegrand_def, integral_sobolevIntegrand_rpow hSob]
  have herr_bd : ∀ n : ℕ, |sobolevNorm 2 p (NonemptyInterval.boxSet Ω) (w2pDerivReal Φ σ) -
      (adaQuad A P n).1 ^ (1 / p)| ≤ (adaQuad A P n).2 ^ (1 / p) := fun n ↦ by
    rw [← hnorm_eq]; exact adaQuad_rpow_error_bound hpair.1 hp hfst n
  have hlim_rpow : Tendsto (fun n : ℕ ↦ (adaQuad A P n).2 ^ (1 / p)) atTop (𝓝 0) := by
    have hq0 : 0 < 1 / p := one_div_pos.mpr (by linarith)
    have hcomp := (Real.continuousAt_rpow_const 0 (1 / p) (.inr hq0.le)).tendsto.comp hlim
    rwa [Real.zero_rpow hq0.ne'] at hcomp
  exact ⟨hpair.1, hpair.2, hq, hdecay, hlim, hQ_nn, herr_bd, hlim_rpow⟩

end Papers.arxiv_2603_06431

end
