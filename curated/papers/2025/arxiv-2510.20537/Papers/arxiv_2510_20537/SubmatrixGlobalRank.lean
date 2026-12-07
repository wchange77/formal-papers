module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Path-Based Conditions for the Identifiability of Non-additive Nonlinear Networks with Full
   Measurements", arXiv:2510.20537, https://arxiv.org/abs/2510.20537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20537.SubmatrixMaxRank

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Maximal-Rank Submatrices (Proposition 1, `arXiv:2510.20537`)

This module establishes the global `Matrix.rank` form of Proposition 1 from Section 3 of
`arXiv:2510.20537` across all truncation
orders `K ≥ 1`, proved under standard Lean axioms:

- `globalMaxSubmatrixRank`, `globalMaxSubmatrixRank_def`, and
  `rank_submatrix_le_globalMaxSubmatrixRank`: the global supremum of `Matrix.rank` of
  `(unfoldedJacobianMatrix hG Ne α β u)^{A, B}` over all `K ≥ 1`, `α`, `β`, and `u`.
- `generic_rank_submatrix_eq_globalMaxRank`: using jet matching up to derivative order `N₀` along
  a ray `t ↦ t • u₀`, there exists a finite truncation order `K ≥ 1` such that `K`-generically the
  rank of `J_{H(G)}^{A, B}(u)` attains `globalMaxSubmatrixRank` for Lebesgue-almost all `u`.

## Main declarations

- `Papers.arxiv_2510_20537.globalMaxSubmatrixRank`
- `Papers.arxiv_2510_20537.globalMaxSubmatrixRank_def`
- `Papers.arxiv_2510_20537.rank_submatrix_le_globalMaxSubmatrixRank`
- `Papers.arxiv_2510_20537.generic_rank_submatrix_eq_globalMaxRank`
-/

public section

open Finset Function MeasureTheory Set

namespace Papers.arxiv_2510_20537

section Proposition1GlobalMaxRank

variable {V : Type*}

/-- Agreement of two smooth real functions at `0` up to derivative order `N`. -/
private def AgreeUpTo (N : ℕ) (f g : ℝ → ℝ) : Prop :=
  ∀ k ≤ N, iteratedDeriv k f 0 = iteratedDeriv k g 0

private theorem agreeUpTo_refl (N : ℕ) (f : ℝ → ℝ) : AgreeUpTo N f f := fun _ _ ↦ rfl

private theorem agreeUpTo_mono {M N : ℕ} (hMN : M ≤ N) {f g : ℝ → ℝ} (h : AgreeUpTo N f g) :
    AgreeUpTo M f g := fun k hk ↦ h k (le_trans hk hMN)

private theorem agreeUpTo_add {N : ℕ} {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiffAt ℝ N f₁ 0) (hf₂ : ContDiffAt ℝ N f₂ 0)
    (hg₁ : ContDiffAt ℝ N g₁ 0) (hg₂ : ContDiffAt ℝ N g₂ 0)
    (h1 : AgreeUpTo N f₁ g₁) (h2 : AgreeUpTo N f₂ g₂) :
    AgreeUpTo N (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := fun k hk ↦ by
  have hk' : (k : WithTop ℕ∞) ≤ N := by exact_mod_cast hk
  rw [iteratedDeriv_fun_add (hf₁.of_le hk') (hf₂.of_le hk'),
      iteratedDeriv_fun_add (hg₁.of_le hk') (hg₂.of_le hk'), h1 k hk, h2 k hk]

private theorem agreeUpTo_mul {N : ℕ} {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiffAt ℝ N f₁ 0) (hf₂ : ContDiffAt ℝ N f₂ 0)
    (hg₁ : ContDiffAt ℝ N g₁ 0) (hg₂ : ContDiffAt ℝ N g₂ 0)
    (h1 : AgreeUpTo N f₁ g₁) (h2 : AgreeUpTo N f₂ g₂) :
    AgreeUpTo N (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) := fun k hk ↦ by
  have hk' : (k : WithTop ℕ∞) ≤ N := by exact_mod_cast hk
  rw [iteratedDeriv_fun_mul (hf₁.of_le hk') (hf₂.of_le hk'),
      iteratedDeriv_fun_mul (hg₁.of_le hk') (hg₂.of_le hk')]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [h1 i (le_trans hik hk), h2 (k - i) (le_trans (Nat.sub_le k i) hk)]

private theorem agreeUpTo_sum {ι : Type*} (s : Finset ι) {N : ℕ} {f g : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ N (f i) 0) (hg : ∀ i ∈ s, ContDiffAt ℝ N (g i) 0)
    (h : ∀ i ∈ s, AgreeUpTo N (f i) (g i)) :
    AgreeUpTo N (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k _; simp
  | insert a t ha ih =>
    intro k hk
    have hff : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ sum_insert ha
    have hfg : (fun x ↦ ∑ i ∈ insert a t, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x :=
      funext fun x ↦ sum_insert ha
    rw [hff, hfg]
    exact agreeUpTo_add (hf a (mem_insert_self a t))
      (ContDiffAt.sum fun i hi ↦ hf i (mem_insert_of_mem hi))
      (hg a (mem_insert_self a t))
      (ContDiffAt.sum fun i hi ↦ hg i (mem_insert_of_mem hi))
      (h a (mem_insert_self a t))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi))
          (fun i hi ↦ hg i (mem_insert_of_mem hi))
          (fun i hi ↦ h i (mem_insert_of_mem hi))) k hk

private theorem contDiffAt_finset_prod {ι : Type*} (s : Finset ι) (N : ℕ) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ N (f i) 0) :
    ContDiffAt ℝ N (fun x ↦ ∏ i ∈ s, f i x) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiffAt_const]
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
      funext fun x ↦ prod_insert ha
    rw [hfun]
    exact (hf a (mem_insert_self a t)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private theorem agreeUpTo_prod {ι : Type*} (s : Finset ι) {N : ℕ} {f g : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ N (f i) 0) (hg : ∀ i ∈ s, ContDiffAt ℝ N (g i) 0)
    (h : ∀ i ∈ s, AgreeUpTo N (f i) (g i)) :
    AgreeUpTo N (fun x ↦ ∏ i ∈ s, f i x) (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k _; simp
  | insert a t ha ih =>
    intro k hk
    have hff : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
      funext fun x ↦ prod_insert ha
    have hfg : (fun x ↦ ∏ i ∈ insert a t, g i x) = fun x ↦ g a x * ∏ i ∈ t, g i x :=
      funext fun x ↦ prod_insert ha
    rw [hff, hfg]
    exact agreeUpTo_mul (hf a (mem_insert_self a t))
      (contDiffAt_finset_prod t N fun i hi ↦ hf i (mem_insert_of_mem hi))
      (hg a (mem_insert_self a t))
      (contDiffAt_finset_prod t N fun i hi ↦ hg i (mem_insert_of_mem hi))
      (h a (mem_insert_self a t))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi))
          (fun i hi ↦ hg i (mem_insert_of_mem hi))
          (fun i hi ↦ h i (mem_insert_of_mem hi))) k hk

private theorem agreeUpTo_comp :
    ∀ (N : ℕ) {f₁ f₂ g₁ g₂ : ℝ → ℝ},
      ContDiff ℝ ⊤ f₁ → ContDiff ℝ ⊤ f₂ → ContDiff ℝ ⊤ g₁ → ContDiff ℝ ⊤ g₂ →
      g₁ 0 = 0 → g₂ 0 = 0 →
      AgreeUpTo N f₁ f₂ → AgreeUpTo N g₁ g₂ →
      AgreeUpTo N (f₁ ∘ g₁) (f₂ ∘ g₂)
  | 0, _, _, _, _, _, _, _, _, hg10, hg20, hf, hg => fun k hk ↦ by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp only [iteratedDeriv_zero, Function.comp_apply, hg10, hg20]
    simpa only [iteratedDeriv_zero] using hf 0 le_rfl
  | n + 1, f₁, f₂, g₁, g₂, hf₁, hf₂, hg₁, hg₂, hg10, hg20, hf, hg => fun k hk ↦ by
    rcases k with _ | k
    · simp only [iteratedDeriv_zero, Function.comp_apply, hg10, hg20]
      simpa only [iteratedDeriv_zero] using hf 0 (Nat.zero_le _)
    · have hkn : k ≤ n := Nat.succ_le_succ_iff.mp hk
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hd1 : deriv (f₁ ∘ g₁) = fun x ↦ deriv f₁ (g₁ x) * deriv g₁ x := funext fun x ↦
        deriv_comp x (hf₁.differentiable (by simp) (g₁ x)) (hg₁.differentiable (by simp) x)
      have hd2 : deriv (f₂ ∘ g₂) = fun x ↦ deriv f₂ (g₂ x) * deriv g₂ x := funext fun x ↦
        deriv_comp x (hf₂.differentiable (by simp) (g₂ x)) (hg₂.differentiable (by simp) x)
      rw [hd1, hd2]
      have hdf₁ : ContDiff ℝ ⊤ (deriv f₁) := hf₁.deriv' (n := ⊤)
      have hdf₂ : ContDiff ℝ ⊤ (deriv f₂) := hf₂.deriv' (n := ⊤)
      have hdg₁ : ContDiff ℝ ⊤ (deriv g₁) := hg₁.deriv' (n := ⊤)
      have hdg₂ : ContDiff ℝ ⊤ (deriv g₂) := hg₂.deriv' (n := ⊤)
      have h_df : AgreeUpTo n (deriv f₁) (deriv f₂) := fun j hj ↦ by
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact hf (j + 1) (Nat.succ_le_succ hj)
      have h_dg : AgreeUpTo n (deriv g₁) (deriv g₂) := fun j hj ↦ by
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact hg (j + 1) (Nat.succ_le_succ hj)
      have h_comp_d := agreeUpTo_comp n hdf₁ hdf₂ hg₁ hg₂ hg10 hg20 h_df
        (agreeUpTo_mono (Nat.le_succ n) hg)
      exact agreeUpTo_mul ((hdf₁.comp hg₁).contDiffAt.of_le le_top) (hdg₁.contDiffAt.of_le le_top)
        ((hdf₂.comp hg₂).contDiffAt.of_le le_top) (hdg₂.contDiffAt.of_le le_top)
        h_comp_d h_dg k hkn

private theorem analyticTail_agreeUpTo {K : ℕ} (t : AnalyticTail K) : AgreeUpTo K t.eval 0 := by
  intro k hk
  have hfun : t.eval = fun x : ℝ ↦ x ^ (K + 1) * t.factor x := funext t.eval_def
  rw [hfun]
  have hm : iteratedDeriv k (fun x : ℝ ↦ x ^ (K + 1) * t.factor x) 0 =
      ∑ i ∈ range (k + 1), ↑(k.choose i) * iteratedDeriv i (fun x : ℝ ↦ x ^ (K + 1)) 0 *
        iteratedDeriv (k - i) t.factor 0 :=
    iteratedDeriv_fun_mul (contDiffAt_id.pow (K + 1))
      ((t.analytic 0 (mem_univ 0)).contDiffAt.of_le le_top)
  rw [hm]
  have hsum0 : ∑ i ∈ range (k + 1),
      ↑(k.choose i) * iteratedDeriv i (fun x : ℝ ↦ x ^ (K + 1)) 0 *
        iteratedDeriv (k - i) t.factor 0 = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    have hik : i < K + 1 := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi))
      (Nat.lt_succ_of_le hk)
    rw [iteratedDeriv_fun_pow_zero,
      Nat.cast_eq_zero.mpr (ite_eq_right_iff.mpr fun h ↦ absurd h hik.ne), mul_zero, zero_mul]
  simpa using hsum0

private theorem jetEdgeDelay_agreeUpTo {G : Digraph V} {d : DelayConfig G}
    {K₀ : ℕ} (α₀ : ParamIdx G d K₀ → ℝ) (β₀ : EdgeDelayIdx G d → AnalyticTail K₀)
    (N₀ : ℕ) (β : EdgeDelayIdx G d → AnalyticTail (N₀ + 1)) (e : EdgeDelayIdx G d) :
    let α₁ : ParamIdx G d (N₀ + 1) → ℝ := fun ⟨e', s⟩ ↦
      iteratedDeriv (s.1 + 1) (edgeDelayFn α₀ β₀ e') 0 / ((s.1 + 1).factorial : ℝ)
    AgreeUpTo (N₀ + 1) (edgeDelayFn α₁ β e) (edgeDelayFn α₀ β₀ e) := by
  intro α₁ k hk
  rcases k with _ | k
  · simp only [iteratedDeriv_zero, edgeDelayFn_zero]
  · have hk_lt : k < N₀ + 1 := Nat.succ_le_iff.mp hk
    have hfn : edgeDelayFn α₁ β e =
        (fun x ↦ ∑ s : Fin (N₀ + 1), α₁ (e, s) * x ^ (s.1 + 1)) + (β e).eval :=
      funext (edgeDelayFn_def α₁ β e)
    have hc_poly : ContDiffAt ℝ (k + 1)
        (fun x : ℝ ↦ ∑ s : Fin (N₀ + 1), α₁ (e, s) * x ^ (s.1 + 1)) 0 :=
      (ContDiff.sum fun s _ ↦ contDiff_const.mul (contDiff_id.pow (s.1 + 1))).contDiffAt
    have hc_tail : ContDiffAt ℝ (k + 1) (β e).eval 0 :=
      ((β e).analyticOnNhd_eval 0 (mem_univ 0)).contDiffAt.of_le le_top
    rw [hfn, iteratedDeriv_add hc_poly hc_tail]
    have htail0 : iteratedDeriv (k + 1) (β e).eval 0 = 0 := by
      simpa [iteratedDeriv] using analyticTail_agreeUpTo (β e) (k + 1) hk
    rw [htail0, add_zero]
    have hsum : iteratedDeriv (k + 1)
        (fun x : ℝ ↦ ∑ s : Fin (N₀ + 1), α₁ (e, s) * x ^ (s.1 + 1)) 0 =
        ∑ s : Fin (N₀ + 1), iteratedDeriv (k + 1) (fun x : ℝ ↦ α₁ (e, s) * x ^ (s.1 + 1)) 0 :=
      iteratedDeriv_fun_sum fun s _ ↦ (contDiff_const.mul (contDiff_id.pow (s.1 + 1))).contDiffAt
    rw [hsum, sum_eq_single ⟨k, hk_lt⟩]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [α₁]; field_simp [hfac]
    · intro s _ hs
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      have hne : k + 1 ≠ s.1 + 1 := fun h ↦ hs (Fin.ext (Nat.succ.inj h).symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.cast_zero, mul_zero]
    · intro hnot; exact False.elim (hnot (mem_univ _))

private theorem ray_nodeOutput_contDiff [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K' : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α' : ParamIdx G d K' → ℝ) (β' : EdgeDelayIdx G d → AnalyticTail K')
    (u₀ : UnfoldedVertex G d → ℝ) (v : V) (m : ℤ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦
      nodeOutput hG (fullyAdditiveDynamics α' β') (excitationOfUnfolded Ne (t • u₀)) v m) := by
  refine AnalyticOnNhd.contDiff fun t _ ↦ ?_
  have hlin : AnalyticAt ℝ (fun s : ℝ ↦ (α', s • u₀)) t := analyticAt_const.prod
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u₀).analyticAt t)
  exact AnalyticAt.comp
    (g := fun p : (ParamIdx G d K' → ℝ) × (UnfoldedVertex G d → ℝ) ↦
      nodeOutput hG (fullyAdditiveDynamics p.1 β') (excitationOfUnfolded Ne p.2) v m)
    (f := fun s : ℝ ↦ (α', s • u₀))
    (analyticOnNhd_unfoldedOutput_joint hG Ne β' v m (α', t • u₀) (mem_univ _)) hlin

private theorem ray_jacobian_contDiff [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K' : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α' : ParamIdx G d K' → ℝ) (β' : EdgeDelayIdx G d → AnalyticTail K')
    (u₀ : UnfoldedVertex G d → ℝ) (w z : UnfoldedVertex G d) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ unfoldedJacobianMatrix hG Ne α' β' (t • u₀) w z) := by
  refine AnalyticOnNhd.contDiff fun t _ ↦ ?_
  have hlin : AnalyticAt ℝ (fun s : ℝ ↦ (α', s • u₀)) t := analyticAt_const.prod
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u₀).analyticAt t)
  exact AnalyticAt.comp
    (g := fun p : (ParamIdx G d K' → ℝ) × (UnfoldedVertex G d → ℝ) ↦
      unfoldedJacobianMatrix hG Ne p.1 β' p.2 w z)
    (f := fun s : ℝ ↦ (α', s • u₀))
    (analyticOnNhd_unfoldedJacobianMatrix_entry hG Ne β' w z (α', t • u₀) (mem_univ _)) hlin

private theorem ray_nodeOutput_agreeUpTo [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K₀ K₁ : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α₀ : ParamIdx G d K₀ → ℝ) (β₀ : EdgeDelayIdx G d → AnalyticTail K₀)
    (α₁ : ParamIdx G d K₁ → ℝ) (β₁ : EdgeDelayIdx G d → AnalyticTail K₁)
    (u₀ : UnfoldedVertex G d → ℝ) (N₀ : ℕ)
    (hedge_agree : ∀ e : EdgeDelayIdx G d,
      AgreeUpTo N₀ (edgeDelayFn α₁ β₁ e) (edgeDelayFn α₀ β₀ e)) :
    ∀ (v : V) (m : ℤ),
      AgreeUpTo N₀
        (fun t : ℝ ↦ nodeOutput hG (fullyAdditiveDynamics α₁ β₁)
          (excitationOfUnfolded Ne (t • u₀)) v m)
        (fun t : ℝ ↦ nodeOutput hG (fullyAdditiveDynamics α₀ β₀)
          (excitationOfUnfolded Ne (t • u₀)) v m) := by
  intro v
  induction v using (wf_adj_of_isAcyclic hG).induction with
  | h v ih =>
    intro m
    have hfun : ∀ {K' : ℕ} (α' : ParamIdx G d K' → ℝ) (β' : EdgeDelayIdx G d → AnalyticTail K'),
        (fun t : ℝ ↦ nodeOutput hG (fullyAdditiveDynamics α' β')
          (excitationOfUnfolded Ne (t • u₀)) v m) =
        fun t ↦ excitationOfUnfolded Ne (t • u₀) v (m - 1) +
          ∑ idx : NodeInputIdx G d v, edgeDelayFn α' β' ⟨v, idx⟩
            (nodeOutput hG (fullyAdditiveDynamics α' β')
              (excitationOfUnfolded Ne (t • u₀)) idx.1.1 (m - idx.2.1)) :=
      fun α' β' ↦ funext fun t ↦ by rw [nodeOutput_eq, fullyAdditiveDynamics_apply]
    rw [hfun α₁ β₁, hfun α₀ β₀]
    have hu_cd : ContDiffAt ℝ N₀ (fun t : ℝ ↦ excitationOfUnfolded Ne (t • u₀) v (m - 1)) 0 := by
      simp only [excitationOfUnfolded_apply]
      split_ifs
      · exact (contDiff_id.mul contDiff_const).contDiffAt
      · exact contDiffAt_const
      · exact contDiffAt_const
    have hcd : ∀ {K' : ℕ} (α' : ParamIdx G d K' → ℝ) (β' : EdgeDelayIdx G d → AnalyticTail K')
        (idx : NodeInputIdx G d v), ContDiffAt ℝ N₀ (fun t : ℝ ↦ edgeDelayFn α' β' ⟨v, idx⟩
          (nodeOutput hG (fullyAdditiveDynamics α' β')
            (excitationOfUnfolded Ne (t • u₀)) idx.1.1 (m - idx.2.1))) 0 :=
      fun α' β' idx ↦ ((analyticOnNhd_edgeDelayFn α' β' ⟨v, idx⟩).contDiff.comp
        (ray_nodeOutput_contDiff hG Ne α' β' u₀ idx.1.1 (m - idx.2.1))).contDiffAt.of_le le_top
    refine agreeUpTo_add hu_cd (ContDiffAt.sum fun idx _ ↦ hcd α₁ β₁ idx)
      hu_cd (ContDiffAt.sum fun idx _ ↦ hcd α₀ β₀ idx) (agreeUpTo_refl N₀ _) ?_
    refine agreeUpTo_sum univ (fun idx _ ↦ hcd α₁ β₁ idx) (fun idx _ ↦ hcd α₀ β₀ idx) fun idx _ ↦
      agreeUpTo_comp N₀
        (analyticOnNhd_edgeDelayFn α₁ β₁ ⟨v, idx⟩).contDiff
        (analyticOnNhd_edgeDelayFn α₀ β₀ ⟨v, idx⟩).contDiff
        (ray_nodeOutput_contDiff hG Ne α₁ β₁ u₀ idx.1.1 (m - idx.2.1))
        (ray_nodeOutput_contDiff hG Ne α₀ β₀ u₀ idx.1.1 (m - idx.2.1))
        (by simp [nodeOutput_fullyAdditive_zero]) (by simp [nodeOutput_fullyAdditive_zero])
        (hedge_agree ⟨v, idx⟩) (ih idx.1.1 idx.1.2 (m - idx.2.1))

private theorem ray_jacobian_agreeUpTo [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K₀ K₁ : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α₀ : ParamIdx G d K₀ → ℝ) (β₀ : EdgeDelayIdx G d → AnalyticTail K₀)
    (α₁ : ParamIdx G d K₁ → ℝ) (β₁ : EdgeDelayIdx G d → AnalyticTail K₁)
    (u₀ : UnfoldedVertex G d → ℝ) (N₀ : ℕ)
    (hedge_agree : ∀ e : EdgeDelayIdx G d,
      AgreeUpTo (N₀ + 1) (edgeDelayFn α₁ β₁ e) (edgeDelayFn α₀ β₀ e))
    (w z : UnfoldedVertex G d) :
    AgreeUpTo N₀
      (fun t : ℝ ↦ unfoldedJacobianMatrix hG Ne α₁ β₁ (t • u₀) w z)
      (fun t : ℝ ↦ unfoldedJacobianMatrix hG Ne α₀ β₀ (t • u₀) w z) := by
  by_cases h : (unfoldedDigraph G d).Adj z w
  · let e : EdgeDelayIdx G d := ⟨w.1, ⟨⟨z.1, h.1⟩, ⟨z.2.1 - w.2.1, Nat.lt_succ_of_le h.2.2⟩⟩⟩
    have hfun : ∀ {K' : ℕ} (α' : ParamIdx G d K' → ℝ) (β' : EdgeDelayIdx G d → AnalyticTail K'),
        (fun t : ℝ ↦ unfoldedJacobianMatrix hG Ne α' β' (t • u₀) w z) =
        edgeDelayDeriv α' β' e ∘ (fun t : ℝ ↦
          nodeOutput hG (fullyAdditiveDynamics α' β') (excitationOfUnfolded Ne (t • u₀))
            z.1 (-(z.2.1 : ℤ))) :=
      fun α' β' ↦ funext fun t ↦ by simp [unfoldedJacobianMatrix_apply, unfoldedOutput_def, h, e]
    rw [hfun α₁ β₁, hfun α₀ β₀]
    have hderiv_agree : AgreeUpTo N₀ (edgeDelayDeriv α₁ β₁ e) (edgeDelayDeriv α₀ β₀ e) :=
      fun k hk ↦ by
        change iteratedDeriv k (deriv (edgeDelayFn α₁ β₁ e)) 0 =
          iteratedDeriv k (deriv (edgeDelayFn α₀ β₀ e)) 0
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
        exact hedge_agree e (k + 1) (Nat.succ_le_succ hk)
    exact agreeUpTo_comp N₀
      ((analyticOnNhd_edgeDelayFn α₁ β₁ e).deriv.contDiff)
      ((analyticOnNhd_edgeDelayFn α₀ β₀ e).deriv.contDiff)
      (ray_nodeOutput_contDiff hG Ne α₁ β₁ u₀ z.1 (-(z.2.1 : ℤ)))
      (ray_nodeOutput_contDiff hG Ne α₀ β₀ u₀ z.1 (-(z.2.1 : ℤ)))
      (by rw [zero_smul]; exact nodeOutput_fullyAdditive_zero hG d Ne α₁ β₁ z.1 (-(z.2.1 : ℤ)))
      (by rw [zero_smul]; exact nodeOutput_fullyAdditive_zero hG d Ne α₀ β₀ z.1 (-(z.2.1 : ℤ)))
      hderiv_agree
      (ray_nodeOutput_agreeUpTo hG Ne α₀ β₀ α₁ β₁ u₀ N₀
        (fun e' ↦ agreeUpTo_mono (Nat.le_succ N₀) (hedge_agree e')) z.1 (-(z.2.1 : ℤ)))
  · have hfun : ∀ {K' : ℕ} (α' : ParamIdx G d K' → ℝ) (β' : EdgeDelayIdx G d → AnalyticTail K'),
        (fun t : ℝ ↦ unfoldedJacobianMatrix hG Ne α' β' (t • u₀) w z) = 0 :=
      fun α' β' ↦ funext fun t ↦ by
        rw [unfoldedJacobianMatrix_apply]; exact dite_eq_right_iff.mpr fun h' ↦ absurd h' h
    rw [hfun α₁ β₁, hfun α₀ β₀]
    exact agreeUpTo_refl N₀ 0

private theorem ray_submatrixDet_agreeUpTo [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {d : DelayConfig G} {K₀ K₁ : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α₀ : ParamIdx G d K₀ → ℝ) (β₀ : EdgeDelayIdx G d → AnalyticTail K₀)
    (α₁ : ParamIdx G d K₁ → ℝ) (β₁ : EdgeDelayIdx G d → AnalyticTail K₁)
    (u₀ : UnfoldedVertex G d → ℝ) (N₀ : ℕ)
    (R_full C_full : Finset (UnfoldedVertex G d)) (eRC_full : R_full ≃ C_full)
    (hedge_agree : ∀ e : EdgeDelayIdx G d,
      AgreeUpTo (N₀ + 1) (edgeDelayFn α₁ β₁ e) (edgeDelayFn α₀ β₀ e)) :
    AgreeUpTo N₀
      (fun t : ℝ ↦ ((unfoldedJacobianMatrix hG Ne α₁ β₁ (t • u₀)).submatrix Subtype.val
        (Subtype.val ∘ eRC_full)).det)
      (fun t : ℝ ↦ ((unfoldedJacobianMatrix hG Ne α₀ β₀ (t • u₀)).submatrix Subtype.val
        (Subtype.val ∘ eRC_full)).det) := by
  have hdet_eq : ∀ {K' : ℕ} (α' : ParamIdx G d K' → ℝ) (β' : EdgeDelayIdx G d → AnalyticTail K'),
      (fun t : ℝ ↦ ((unfoldedJacobianMatrix hG Ne α' β' (t • u₀)).submatrix Subtype.val
        (Subtype.val ∘ eRC_full)).det) =
        fun t : ℝ ↦ ∑ σ : Equiv.Perm R_full, (Equiv.Perm.sign σ : ℝ) *
          ∏ a : R_full, unfoldedJacobianMatrix hG Ne α' β' (t • u₀) (σ a).1 (eRC_full a).1 :=
    fun α' β' ↦ funext fun t ↦ by
      rw [Matrix.det_apply]; exact sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq α₁ β₁, hdet_eq α₀ β₀]
  have hJcd : ∀ {K' : ℕ} (α' : ParamIdx G d K' → ℝ) (β' : EdgeDelayIdx G d → AnalyticTail K')
      (w z : UnfoldedVertex G d),
      ContDiffAt ℝ N₀ (fun t : ℝ ↦ unfoldedJacobianMatrix hG Ne α' β' (t • u₀) w z) 0 :=
    fun α' β' w z ↦ (ray_jacobian_contDiff hG Ne α' β' u₀ w z).contDiffAt.of_le le_top
  refine agreeUpTo_sum univ
    (fun σ _ ↦ contDiffAt_const.mul
      (contDiffAt_finset_prod univ N₀ fun a _ ↦ hJcd α₁ β₁ (σ a).1 (eRC_full a).1))
    (fun σ _ ↦ contDiffAt_const.mul
      (contDiffAt_finset_prod univ N₀ fun a _ ↦ hJcd α₀ β₀ (σ a).1 (eRC_full a).1))
    fun σ _ ↦ ?_
  refine agreeUpTo_mul contDiffAt_const
    (contDiffAt_finset_prod univ N₀ fun a _ ↦ hJcd α₁ β₁ (σ a).1 (eRC_full a).1)
    contDiffAt_const
    (contDiffAt_finset_prod univ N₀ fun a _ ↦ hJcd α₀ β₀ (σ a).1 (eRC_full a).1)
    (agreeUpTo_refl N₀ _) ?_
  exact agreeUpTo_prod univ
    (fun a _ ↦ hJcd α₁ β₁ (σ a).1 (eRC_full a).1)
    (fun a _ ↦ hJcd α₀ β₀ (σ a).1 (eRC_full a).1)
    fun a _ ↦ ray_jacobian_agreeUpTo hG Ne α₀ β₀ α₁ β₁ u₀ N₀ hedge_agree (σ a).1 (eRC_full a).1

/-- Global maximal `Matrix.rank` of `(unfoldedJacobianMatrix hG Ne α β u)^{A, B}` across all
truncation orders `K ≥ 1`, parameter vectors `α`, analytic tails `β`, and excitation vectors `u`.
-/
noncomputable def globalMaxSubmatrixRank [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : Finset (UnfoldedVertex G d)) : ℕ :=
  sSup {r : ℕ | ∃ (K : ℕ) (_ : 0 < K) (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) (u : UnfoldedVertex G d → ℝ),
    ((unfoldedJacobianMatrix hG Ne α β u).submatrix
      (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)).rank = r}

/-- Definitional unfolding of `globalMaxSubmatrixRank`. -/
theorem globalMaxSubmatrixRank_def [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : Finset (UnfoldedVertex G d)) :
    globalMaxSubmatrixRank hG d Ne A B =
      sSup {r : ℕ | ∃ (K : ℕ) (_ : 0 < K) (α : ParamIdx G d K → ℝ)
        (β : EdgeDelayIdx G d → AnalyticTail K) (u : UnfoldedVertex G d → ℝ),
        ((unfoldedJacobianMatrix hG Ne α β u).submatrix
          (Subtype.val : A → UnfoldedVertex G d)
          (Subtype.val : B → UnfoldedVertex G d)).rank = r} := by
  unfold globalMaxSubmatrixRank; rfl

theorem rank_submatrix_le_globalMaxSubmatrixRank [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) {K : ℕ} (hK : 0 < K)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : Finset (UnfoldedVertex G d))
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (u : UnfoldedVertex G d → ℝ) :
    ((unfoldedJacobianMatrix hG Ne α β u).submatrix
      (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)).rank ≤
      globalMaxSubmatrixRank hG d Ne A B := by
  rw [globalMaxSubmatrixRank_def]
  refine le_csSup ?_ ⟨K, hK, α, β, u, rfl⟩
  refine ⟨A.card, ?_⟩
  rintro r ⟨_, _, _, _, _, rfl⟩
  exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe A)

/-- **Proposition 1 (`\label{prop:generic_rank_submatrix}`, global maximal-rank form):**
For any DAG `G`, delay configuration `d`, excited set `Ne`, and submatrix `(A, B)`, there exists a
finite truncation order `K ≥ 1` such that `K`-generically (for every analytic tail `β` and
Lebesgue-almost all parameter vectors `α`), the rank of
`(unfoldedJacobianMatrix hG Ne α β u)^{A,B}` attains the global maximal rank
`globalMaxSubmatrixRank hG d Ne A B` for Lebesgue-almost all excitation vectors `u`. -/
theorem generic_rank_submatrix_eq_globalMaxRank [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : Finset (UnfoldedVertex G d)) :
    ∃ K : ℕ, 0 < K ∧ IsKGeneric d K fun α β ↦
      (volume : Measure (UnfoldedVertex G d → ℝ))
        {u | ((unfoldedJacobianMatrix hG Ne α β u).submatrix
          (Subtype.val : A → UnfoldedVertex G d)
          (Subtype.val : B → UnfoldedVertex G d)).rank ≠
            globalMaxSubmatrixRank hG d Ne A B} = 0 := by
  classical
  let S : Set ℕ := {r : ℕ | ∃ (K : ℕ) (_ : 0 < K) (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) (u : UnfoldedVertex G d → ℝ),
    ((unfoldedJacobianMatrix hG Ne α β u).submatrix
      (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)).rank = r}
  have hneS : S.Nonempty := ⟨_, 1, zero_lt_one, 0, fun _ ↦ AnalyticTail.zero 1, 0, rfl⟩
  have hbddS : BddAbove S := ⟨A.card, by
    rintro r ⟨_, _, _, _, _, rfl⟩
    exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe A)⟩
  obtain ⟨K₀, hK₀, α₀, β₀, u₀, hr_eq⟩ := Nat.sSup_mem hneS hbddS
  let P₀ : Matrix A B ℝ := (unfoldedJacobianMatrix hG Ne α₀ β₀ u₀).submatrix
    (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)
  obtain ⟨R, C, eRC, hR_card, hdet₀⟩ := exists_submatrix_det_ne_zero_of_rank_eq P₀
  let R_full : Finset (UnfoldedVertex G d) := R.image Subtype.val
  let C_full : Finset (UnfoldedVertex G d) := C.image Subtype.val
  obtain ⟨eRC_full, hdet_full⟩ := submatrix_det_reindex_eq R C eRC
  let φ₀ : ℝ → ℝ := fun t ↦
    ((unfoldedJacobianMatrix hG Ne α₀ β₀ (t • u₀)).submatrix Subtype.val
      (Subtype.val ∘ eRC_full)).det
  have hφ₀_an : AnalyticOnNhd ℝ φ₀ Set.univ :=
    analyticOnNhd_det_of_entries fun a b t _ ↦ AnalyticAt.comp
      (g := fun p : (ParamIdx G d K₀ → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        unfoldedJacobianMatrix hG Ne p.1 β₀ p.2 a.1 (eRC_full b).1)
      (f := fun s : ℝ ↦ (α₀, s • u₀))
      (analyticOnNhd_unfoldedJacobianMatrix_entry hG Ne β₀ a.1 (eRC_full b).1
        (α₀, t • u₀) (mem_univ _))
      (analyticAt_const.prod
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u₀).analyticAt t))
  have hφ₀_1 : φ₀ 1 ≠ 0 := by
    dsimp [φ₀]
    rw [one_smul, hdet_full]
    exact hdet₀
  have hnot_top : analyticOrderAt φ₀ 0 ≠ ⊤ := by
    intro htop
    have hzero := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0
      (fun z ↦ hφ₀_an z (mem_univ z))).mp htop
    exact hφ₀_1 (congrFun hzero 1)
  obtain ⟨N₀, hN₀⟩ := ENat.ne_top_iff_exists.mp hnot_top
  have hderiv_ne : iteratedDeriv N₀ φ₀ 0 ≠ 0 :=
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hφ₀_an 0 (mem_univ 0))).mp hN₀.symm).2
  let K : ℕ := N₀ + 1
  refine ⟨K, Nat.succ_pos N₀, fun β ↦ ?_⟩
  let α₁ : ParamIdx G d K → ℝ := fun ⟨e, s⟩ ↦
    iteratedDeriv (s.1 + 1) (edgeDelayFn α₀ β₀ e) 0 / ((s.1 + 1).factorial : ℝ)
  have hedge_agree : ∀ e : EdgeDelayIdx G d,
      AgreeUpTo (N₀ + 1) (edgeDelayFn α₁ β e) (edgeDelayFn α₀ β₀ e) :=
    jetEdgeDelay_agreeUpTo α₀ β₀ N₀ β
  let φ₁ : ℝ → ℝ := fun t ↦
    ((unfoldedJacobianMatrix hG Ne α₁ β (t • u₀)).submatrix Subtype.val
      (Subtype.val ∘ eRC_full)).det
  have hφ_agree : AgreeUpTo N₀ φ₁ φ₀ :=
    ray_submatrixDet_agreeUpTo hG Ne α₀ β₀ α₁ β u₀ N₀ R_full C_full eRC_full hedge_agree
  have hφ₁_ne : ∃ t : ℝ, φ₁ t ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hφ_agree N₀ le_rfl
    rw [funext hall] at h0
    exact hderiv_ne (by simpa [iteratedDeriv] using h0.symm)
  obtain ⟨t₁, ht₁⟩ := hφ₁_ne
  have hnull := generic_rank_submatrix hG d K Ne R_full C_full eRC_full β ⟨α₁, t₁ • u₀, ht₁⟩
  refine measure_mono_null (fun α hα ↦ ?_) hnull
  intro hzero_det
  apply hα
  refine measure_mono_null (fun u hu ↦ ?_) hzero_det
  change ((unfoldedJacobianMatrix hG Ne α β u).submatrix
    (Subtype.val : A → UnfoldedVertex G d)
    (Subtype.val : B → UnfoldedVertex G d)).rank ≠
      globalMaxSubmatrixRank hG d Ne A B at hu
  by_contra hdet_z
  change ((unfoldedJacobianMatrix hG Ne α β u).submatrix Subtype.val
    (Subtype.val ∘ eRC_full)).det ≠ 0 at hdet_z
  apply hu
  let P : Matrix A B ℝ := (unfoldedJacobianMatrix hG Ne α β u).submatrix
    (Subtype.val : A → UnfoldedVertex G d) (Subtype.val : B → UnfoldedVertex G d)
  have hrank_le : P.rank ≤ globalMaxSubmatrixRank hG d Ne A B :=
    rank_submatrix_le_globalMaxSubmatrixRank hG d (Nat.succ_pos N₀) Ne A B α β u
  have hdet_sub : (P.submatrix Subtype.val (Subtype.val ∘ eRC)).det ≠ 0 := by
    rw [← hdet_full]; exact hdet_z
  have hrank_sub : (P.submatrix (Subtype.val : R → A) (Subtype.val ∘ eRC)).rank = R.card := by
    rw [Matrix.rank_of_det_ne_zero hdet_sub, Fintype.card_coe]
  have hrank_ge : globalMaxSubmatrixRank hG d Ne A B ≤ P.rank := by
    calc
      globalMaxSubmatrixRank hG d Ne A B = P₀.rank := hr_eq.symm
      _ = R.card := hR_card.symm
      _ = (P.submatrix (Subtype.val : R → A) (Subtype.val ∘ eRC)).rank := hrank_sub.symm
      _ ≤ P.rank := Matrix.rank_submatrix_le _ _ _
  exact le_antisymm hrank_le hrank_ge

end Proposition1GlobalMaxRank

end Papers.arxiv_2510_20537
