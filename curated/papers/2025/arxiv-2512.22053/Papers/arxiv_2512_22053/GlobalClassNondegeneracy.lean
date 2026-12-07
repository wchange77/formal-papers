/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22053.ClassNondegeneracy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Papers.arxiv_2512_22053.LinearizationRemainder

/-!
# Global Nondegeneracy and Infinite-Dimensionality of $\mathcal{P}_K$ and $\mathcal{P}_H$

This module establishes global nondegeneracy and infinite-dimensionality of the intersection
parameter classes $\mathcal{P}_K = \bigcap_{k=0}^s K(\tau_k, \tau_{k+1})$
(`Papers.arxiv_2512_22053.classPK`) and $\mathcal{P}_H = \bigcap_{k=0}^s H(\tau_k, \tau_{k+1})$
(`Papers.arxiv_2512_22053.classPH`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2512_22053.exists_infiniteDimensional_family_classPK`: for any regular square
  system in `InClassK` with `0 < T` and `[NeZero n]`, summing rescaled disjointly supported $C^1$
  interior seeds across all subintervals $[\tau_k, \tau_{k+1}]$ produces a global $C^1$ seed
  $p_1 \in \mathcal{P}_K$ (nontrivial on every subinterval and admitting a global Cauchy solution
  on $[0, T]$), while compactly supported $C^1$ polynomial cutoff modes on $[\tau_0, \tau_1]$ yield
  a sequence $q : \mathbb{N} \to (\mathbb{R} \to \mathbb{R}^n)$ whose restrictions to $[0, T]$ are
  $\mathbb{R}$-linearly independent and satisfy $p_1 + c \cdot q_m \in \mathcal{P}_K$ (with
  rescaled constants $(\alpha / 4, \beta / 4, \gamma, 4 \kappa)$) for all $|c| \le r_m$.
* `Papers.arxiv_2512_22053.exists_infiniteDimensional_family_classPH`: the analogous global
  nondegeneracy and infinite-dimensionality theorem for rectangular systems in `InClassH` with
  `0 < T` and `[NeZero l]`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2512_22053`:

* `exists_infiniteDimensional_family_classPK`.
* `exists_infiniteDimensional_family_classPH`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Line 341: nondegeneracy and infinite-dimensionality of the global intersection class
    $\mathcal{P}_K = \bigcap_{k=0}^s K(\tau_k, \tau_{k+1})$
    (`exists_infiniteDimensional_family_classPK`).
  * Lines 626–628 and 634 (Remark 2 and Definition of $\mathcal{P}_H$): global nondegeneracy and
    infinite-dimensionality of $\mathcal{P}_H = \bigcap_{k=0}^s H(\tau_k, \tau_{k+1})$
    (`exists_infiniteDimensional_family_classPH`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2512_22053

section InternalHelpers

private lemma contDiff_sq_max_zero_global : ContDiff ℝ 1 (fun u : ℝ ↦ (max 0 u) ^ 2) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2) (2 * max 0 u) u := by
    intro u
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_gt' (0 : ℝ)).mem_nhds hneg) fun x hx ↦ by
          simp [max_eq_left (le_of_lt hx)]
      simpa [max_eq_left hneg.le] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_isLittleO]
      simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      simp only [smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs]
      rw [abs_pow, sq]
      have hmax : |max 0 x| ≤ |x| := by
        rcases le_total 0 x with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, abs_zero]; exact abs_nonneg x
      calc |max 0 x| * |max 0 x| ≤ |x| * |x| := mul_le_mul hmax hmax (abs_nonneg _) (abs_nonneg _)
        _ ≤ c * |x| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)
    · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[𝓝 u] fun x ↦ x ^ 2 :=
        Filter.eventually_of_mem ((isOpen_lt' (0 : ℝ)).mem_nhds hpos) fun x hx ↦ by
          simp [max_eq_right (le_of_lt hx)]
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      simpa [max_eq_right hpos.le] using hd.congr_of_eventuallyEq hev
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hderiv u).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ (max 0 x) ^ 2) = fun u ↦ 2 * max 0 u from
    funext fun u ↦ (hderiv u).deriv]
  exact continuous_const.mul (continuous_const.max continuous_id)

private lemma psiOp_congr_Icc {n l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T τ θ : ℝ}
    {p₀ q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hτθ : τ ≤ θ) (heq : ∀ s ∈ Set.Icc τ θ, q₁ s = q₂ s) :
    psiOp f D x₀ T p₀ τ θ q₁ = psiOp f D x₀ T p₀ τ θ q₂ := by
  rw [psiOp_def, psiOp_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hτθ] at hs; rw [heq s hs]

private lemma not_mem_Ioo_of_ne_of_strictMono {S : ℕ} {τ_part : Fin (S + 2) → ℝ}
    (hmono : StrictMono τ_part) {j k : Fin (S + 1)} (hjk : j ≠ k) {t : ℝ}
    (ht : t ∈ Set.Icc (τ_part k.castSucc) (τ_part k.succ)) :
    t ∉ Set.Ioo (τ_part j.castSucc) (τ_part j.succ) := fun hin ↦ by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : τ_part j.succ ≤ τ_part k.castSucc :=
      hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hin.2, ht.1]
  · have hle : τ_part k.succ ≤ τ_part j.castSucc :=
      hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [hin.1, ht.2]

private lemma linearIndependent_restrict_cutoff_modes {l : ℕ} {T τ₀ θ₀ : ℝ}
    (hτ₀ : 0 ≤ τ₀) (hτ₀θ₀ : τ₀ < θ₀) (hθ₀ : θ₀ ≤ T) (ν₀ : ℕ)
    {v₀ : EuclideanSpace ℝ (Fin l)} (hv₀ : v₀ ≠ 0) :
    let q : ℕ → (ℝ → EuclideanSpace ℝ (Fin l)) := fun m t ↦
      (((max 0 ((t - τ₀) * (θ₀ - t))) ^ 2) ^ (ν₀ + 1) * (t - τ₀) ^ m) • v₀
    LinearIndependent ℝ (fun (m : ℕ) (t : Set.Icc 0 T) ↦ q m t) := by
  intro q
  rw [linearIndependent_iff']; intro s c hsum m hm; by_contra hcm
  let P : Polynomial ℝ := ∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff m = 0 := by rw [hP0, Polynomial.coeff_zero]
    rw [show P.coeff m = ∑ k ∈ s, (Polynomial.C (c k) * Polynomial.X ^ k).coeff m from by
      change (Polynomial.lcoeff ℝ m) (∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k) = _
      exact map_sum (Polynomial.lcoeff ℝ m) _ s] at hcoeff
    have hterm : (∑ k ∈ s, (Polynomial.C (c k) * Polynomial.X ^ k).coeff m) = c m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm.symm]
      · intro hnot; exact (hnot hm).elim
    rw [hterm] at hcoeff; exact hcm hcoeff
  have hroot : ∀ t ∈ Set.Ioo τ₀ θ₀, P.IsRoot (t - τ₀) := fun t ht ↦ by
    have htI : t ∈ Set.Icc 0 T := ⟨hτ₀.trans ht.1.le, ht.2.le.trans hθ₀⟩
    have heval := congrFun hsum ⟨t, htI⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, q] at heval
    have hpos : 0 < (t - τ₀) * (θ₀ - t) := mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    have hcomb : (∑ k ∈ s, c k • ((((max 0 ((t - τ₀) * (θ₀ - t))) ^ 2) ^ (ν₀ + 1) *
        (t - τ₀) ^ k) • v₀)) =
        ((((t - τ₀) * (θ₀ - t)) ^ 2) ^ (ν₀ + 1) * P.eval (t - τ₀)) • v₀ := by
      rw [max_eq_right hpos.le]
      simp only [smul_smul, ← Finset.sum_smul]; congr 1
      rw [show P.eval (t - τ₀) = ∑ k ∈ s, c k * (t - τ₀) ^ k from by
        change (Polynomial.evalRingHom (t - τ₀)) P = _
        simp [P, map_sum, map_mul, map_pow], Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomb, smul_eq_zero] at heval
    exact (mul_eq_zero.mp (heval.resolve_right hv₀)).resolve_left (by positivity)
  have hsub : (fun t ↦ t - τ₀) '' Set.Ioo τ₀ θ₀ ⊆ (P.roots.toFinset : Set ℝ) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]; exact hroot t ht
  exact ((Set.Ioo_infinite hτ₀θ₀).image (sub_left_injective.injOn))
    ((P.roots.toFinset.finite_toSet).subset hsub)

private lemma exists_global_family_of_partition {n l S : ℕ} [NeZero l]
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    {τ_part : Fin (S + 2) → ℝ} (hT : 0 < T) (hmono : StrictMono τ_part)
    (hmem_Icc : ∀ j, τ_part j ∈ Set.Icc 0 T) (ν : Fin (S + 1) → ℕ)
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hker : ∀ (k : Fin (S + 1)) (s : ℝ),
      s ∈ Set.Ioo (τ_part k.castSucc) (τ_part k.succ) →
      LinearMap.ker (dmat f D x₀ T p₀ s).toEuclideanLin = ⊥) :
    ∃ (α β γ : Fin (S + 1) → ℝ) (p₁ : ℝ → EuclideanSpace ℝ (Fin l))
      (q : ℕ → (ℝ → EuclideanSpace ℝ (Fin l))) (r : ℕ → ℝ),
      (∀ k, 0 < α k) ∧ (∀ k, 0 < β k) ∧ (∀ k, 0 < γ k) ∧
      ContDiffOn ℝ 1 p₁ (Set.Icc 0 T) ∧
      (∃ x, IsCauchySolOn f D x₀ T p₁ x) ∧
      (∀ k : Fin (S + 1),
        0 < supNormOn (τ_part k.castSucc) (τ_part k.succ) (fun t ↦ p₁ t - p₀ t)) ∧
      (∀ k : Fin (S + 1),
        α k * supNormOn (τ_part k.castSucc) (τ_part k.succ) (fun t ↦ p₁ t - p₀ t) ≤
          l1NormOn (τ_part k.castSucc) (τ_part k.succ) (fun t ↦ p₁ t - p₀ t)) ∧
      (∀ k : Fin (S + 1), β k * l1NormOn (τ_part k.castSucc) (τ_part k.succ)
          (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) ≤
        ‖psiOp f D x₀ T p₀ (τ_part k.castSucc) (τ_part k.succ) (fun t ↦ p₁ t - p₀ t)‖) ∧
      (∀ (k : Fin (S + 1)), ∀ t ∈ Set.Ico (τ_part k.castSucc) (τ_part k.castSucc + γ k) ∩
          Set.Icc (τ_part k.castSucc) (τ_part k.succ), p₁ t - p₀ t = 0) ∧
      (∀ (k : Fin (S + 1)), ∀ t ∈ Set.Ioc (τ_part k.succ - γ k) (τ_part k.succ) ∩
          Set.Icc (τ_part k.castSucc) (τ_part k.succ), p₁ t - p₀ t = 0) ∧
      (∀ m, ContDiffOn ℝ 1 (q m) (Set.Icc 0 T)) ∧
      LinearIndependent ℝ (fun (m : ℕ) (t : Set.Icc 0 T) ↦ q m t) ∧
      (∀ m, 0 < r m) ∧
      (∀ m c, |c| ≤ r m → (∃ x, IsCauchySolOn f D x₀ T (p₁ + c • q m) x) ∧
        ∀ k : Fin (S + 1), let τ := τ_part k.castSucc; let θ := τ_part k.succ
          supNormOn τ θ (c • q m) ≤ (1 / 2 : ℝ) * supNormOn τ θ (fun t ↦ p₁ t - p₀ t) ∧
          psiL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ (c • q m) ≤
            (β k / 2) * l1NormOn τ θ
              (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) ∧
          dmatL1Norm f D x₀ T p₀ τ θ * l1NormOn τ θ (c • q m) ≤
            l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) ∧
          l1NormOn τ θ (c • q m) ≤ (α k / 2) * supNormOn τ θ (fun t ↦ p₁ t - p₀ t) ∧
          (∀ t ∈ Set.Ico τ (τ + γ k) ∩ Set.Icc τ θ,
            ‖(dmat f D x₀ T p₀ t).toEuclideanLin ((c • q m) t)‖ ≤
              1 * (t - τ) ^ (ν k) * supNormOn τ θ (fun s ↦ p₁ s - p₀ s)) ∧
          (∀ t ∈ Set.Ioc (θ - γ k) θ ∩ Set.Icc τ θ,
            ‖(dmat f D x₀ T p₀ t).toEuclideanLin ((c • q m) t)‖ ≤
              1 * (θ - t) ^ (ν k) * supNormOn τ θ (fun s ↦ p₁ s - p₀ s))) := by
  obtain ⟨δ_ode, hδ_ode, hsol_ode⟩ :=
    exists_isCauchySolOn_of_supNormOn_sub_le hT hf hp₀.continuousOn hx₀
  have hlt_part : ∀ k : Fin (S + 1), τ_part k.castSucc < τ_part k.succ := fun k ↦
    hmono Fin.castSucc_lt_succ
  choose p_seed α β γ hp_seed_c1 hα hβ hγ hγ_le1 hsup_seed hl1D_seed hl1_seed hpsi_seed
    hzero_l hzero_r hzero_out using fun k : Fin (S + 1) ↦
      exists_seed_with_support_in_interior (hmem_Icc k.castSucc).1 (hlt_part k) (hmem_Icc k.succ).2
        (NeZero.pos l) hf hp₀ hx₀ (hker k)
  let u : Fin (S + 1) → ℝ → EuclideanSpace ℝ (Fin l) := fun k t ↦ p_seed k t - p₀ t
  have hu_c1 : ∀ k, ContDiffOn ℝ 1 (u k) (Set.Icc 0 T) := fun k ↦ (hp_seed_c1 k).sub hp₀
  let U_sum : ℝ := ∑ j : Fin (S + 1), supNormOn 0 T (u j)
  have hU_nn : 0 ≤ U_sum := Finset.sum_nonneg fun j _ ↦ supNormOn_nonneg hT.le (u j)
  let c_seed : ℝ := (δ_ode / 2) / (U_sum + 1)
  have hc_seed : 0 < c_seed := by positivity
  let p₁ : ℝ → EuclideanSpace ℝ (Fin l) := fun t ↦ p₀ t + ∑ j : Fin (S + 1), c_seed • u j t
  have hp₁_c1 : ContDiffOn ℝ 1 p₁ (Set.Icc 0 T) :=
    hp₀.add (ContDiffOn.sum fun j _ ↦ (contDiffOn_const (c := c_seed)).smul (hu_c1 j))
  have hp₁_sub_global : supNormOn 0 T (fun t ↦ p₁ t - p₀ t) ≤ δ_ode / 2 := by
    refine (supNormOn_le_iff hT.le ((hp₁_c1.sub hp₀).continuousOn) (δ_ode / 2)).mpr fun t ht ↦ ?_
    have hpt : p₁ t - p₀ t = ∑ j : Fin (S + 1), c_seed • u j t := by simp [p₁]
    rw [hpt]
    calc ‖∑ j : Fin (S + 1), c_seed • u j t‖
        ≤ ∑ j : Fin (S + 1), ‖c_seed • u j t‖ := norm_sum_le _ _
      _ = ∑ j : Fin (S + 1), c_seed * ‖u j t‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg hc_seed.le]
      _ ≤ ∑ j : Fin (S + 1), c_seed * supNormOn 0 T (u j) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (norm_le_supNormOn ht (hu_c1 j).continuousOn) hc_seed.le
      _ = c_seed * U_sum := by rw [← Finset.mul_sum]
      _ ≤ c_seed * (U_sum + 1) := mul_le_mul_of_nonneg_left (by linarith) hc_seed.le
      _ = δ_ode / 2 := div_mul_cancel₀ _ (by positivity)
  have hp₁_eqOn : ∀ (k : Fin (S + 1)) (t : ℝ),
      t ∈ Set.Icc (τ_part k.castSucc) (τ_part k.succ) → p₁ t - p₀ t = c_seed • u k t :=
    fun k t ht ↦ by
      simp only [p₁, add_sub_cancel_left]
      exact Finset.sum_eq_single k
        (fun j _ hjk ↦ by simp [u, hzero_out j t (not_mem_Ioo_of_ne_of_strictMono hmono hjk ht)])
        (fun hnot ↦ (hnot (Finset.mem_univ k)).elim)
  have hp₁_sup_eq : ∀ k : Fin (S + 1),
      supNormOn (τ_part k.castSucc) (τ_part k.succ) (fun t ↦ p₁ t - p₀ t) =
        c_seed * supNormOn (τ_part k.castSucc) (τ_part k.succ) (u k) := fun k ↦ by
    rw [supNormOn_congr (hp₁_eqOn k), show (fun t ↦ c_seed • u k t) = c_seed • u k from rfl,
      supNormOn_smul, abs_of_pos hc_seed]
  have hp₁_l1_eq : ∀ k : Fin (S + 1),
      l1NormOn (τ_part k.castSucc) (τ_part k.succ) (fun t ↦ p₁ t - p₀ t) =
        c_seed * l1NormOn (τ_part k.castSucc) (τ_part k.succ) (u k) := fun k ↦ by
    rw [l1NormOn_congr fun t ht ↦ hp₁_eqOn k t (by rwa [Set.uIcc_of_le (hlt_part k).le] at ht),
      show (fun t ↦ c_seed • u k t) = c_seed • u k from rfl, l1NormOn_smul, abs_of_pos hc_seed]
  have hp₁_l1D_eq : ∀ k : Fin (S + 1),
      l1NormOn (τ_part k.castSucc) (τ_part k.succ)
        (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) =
      c_seed * l1NormOn (τ_part k.castSucc) (τ_part k.succ)
        (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (u k t)) := fun k ↦ by
    have hcongr : l1NormOn (τ_part k.castSucc) (τ_part k.succ)
        (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) =
      l1NormOn (τ_part k.castSucc) (τ_part k.succ)
        (c_seed • fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (u k t)) :=
      l1NormOn_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (hlt_part k).le] at ht
        simp [hp₁_eqOn k t ht, map_smul]
    rw [hcongr, l1NormOn_smul, abs_of_pos hc_seed]
  have hp₁_sup_pos : ∀ k : Fin (S + 1), 0 < supNormOn (τ_part k.castSucc) (τ_part k.succ)
      (fun t ↦ p₁ t - p₀ t) := fun k ↦ by rw [hp₁_sup_eq k]; exact mul_pos hc_seed (hsup_seed k)
  have hp₁_l1D_pos : ∀ k : Fin (S + 1), 0 < l1NormOn (τ_part k.castSucc) (τ_part k.succ)
      (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)) := fun k ↦ by
    rw [hp₁_l1D_eq k]; exact mul_pos hc_seed (hl1D_seed k)
  let k₀ : Fin (S + 1) := 0
  let τ₀ := τ_part k₀.castSucc
  let θ₀ := τ_part k₀.succ
  let ν₀ := ν k₀
  let ν' := 2 * ν₀ + 1
  let v₀ : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single (0 : Fin l) (1 : ℝ)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h1 : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
    rw [h0, norm_zero] at h1; exact zero_ne_one h1
  let q : ℕ → (ℝ → EuclideanSpace ℝ (Fin l)) := fun m t ↦
    (((max 0 ((t - τ₀) * (θ₀ - t))) ^ 2) ^ (ν₀ + 1) * (t - τ₀) ^ m) • v₀
  let q_poly : ℕ → (ℝ → EuclideanSpace ℝ (Fin l)) := fun m t ↦
    ((t - τ₀) ^ (ν' + 1) * (θ₀ - t) ^ (ν' + 1) * (t - τ₀) ^ m) • v₀
  have hq_c1 : ∀ m, ContDiffOn ℝ 1 (q m) (Set.Icc 0 T) := fun m ↦
    (((contDiff_sq_max_zero_global.comp
      ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))).pow (ν₀ + 1)).mul
      ((contDiff_id.sub contDiff_const).pow m)).smul contDiff_const |>.contDiffOn
  have hq_eq_0 : ∀ (m : ℕ) (t : ℝ), t ∈ Set.Icc τ₀ θ₀ → q m t = q_poly m t := fun m t ht ↦ by
    have hnn : 0 ≤ (t - τ₀) * (θ₀ - t) :=
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    dsimp only [q, q_poly]
    rw [max_eq_right hnn, ← pow_mul, show 2 * (ν₀ + 1) = ν' + 1 from by dsimp [ν']; omega, mul_pow]
  have hq_zero_out : ∀ (m : ℕ) (t : ℝ), t ∉ Set.Ioo τ₀ θ₀ → q m t = 0 := fun m t ht ↦ by
    have hnp : (t - τ₀) * (θ₀ - t) ≤ 0 := by
      rcases le_or_gt t τ₀ with hle | hgt
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
          (sub_nonneg.mpr (hle.trans (hlt_part k₀).le))
      · have hge : θ₀ ≤ t := le_of_not_gt fun hlt ↦ ht ⟨hgt, hlt⟩
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le) (sub_nonpos.mpr hge)
    dsimp only [q]; rw [max_eq_left hnp]; simp
  choose r₀_mode hr₀_pos hr₀_spec using fun m : ℕ ↦
    exists_radius_for_poly_mode (γ := γ k₀) (ν := ν') (m := m) (p₁ := p₁) (v₀ := v₀)
      (hmem_Icc k₀.castSucc).1 (hlt_part k₀) (hmem_Icc k₀.succ).2 hf hp₀ hx₀ (hα k₀) (hβ k₀)
      one_pos (hp₁_sup_pos k₀) (hp₁_l1D_pos k₀)
  let r : ℕ → ℝ := fun m ↦ min (r₀_mode m) ((δ_ode / 2) / (supNormOn 0 T (q m) + 1))
  have hr_pos : ∀ m, 0 < r m := fun m ↦ lt_min (hr₀_pos m)
    (div_pos (half_pos hδ_ode) (by linarith [supNormOn_nonneg hT.le (q m)]))
  refine ⟨α, β, γ, p₁, q, r, hα, hβ, hγ, hp₁_c1,
    hsol_ode p₁ hp₁_c1.continuousOn (hp₁_sub_global.trans (by linarith)), hp₁_sup_pos,
    fun k ↦ by rw [hp₁_sup_eq k, hp₁_l1_eq k, ← mul_assoc, mul_comm (α k) c_seed, mul_assoc]
               exact mul_le_mul_of_nonneg_left (hl1_seed k) hc_seed.le,
    fun k ↦ by
      rw [hp₁_l1D_eq k, psiOp_congr_Icc (hlt_part k).le (hp₁_eqOn k),
        show (fun s ↦ c_seed • u k s) = c_seed • u k from rfl, psiOp_smul, norm_smul,
        Real.norm_of_nonneg hc_seed.le, ← mul_assoc, mul_comm (β k) c_seed, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpsi_seed k) hc_seed.le,
    fun k t ht ↦ by rw [hp₁_eqOn k t ht.2]; dsimp only [u]; rw [hzero_l k t ht, smul_zero],
    fun k t ht ↦ by rw [hp₁_eqOn k t ht.2]; dsimp only [u]; rw [hzero_r k t ht, smul_zero],
    hq_c1, linearIndependent_restrict_cutoff_modes (hmem_Icc k₀.castSucc).1 (hlt_part k₀)
      (hmem_Icc k₀.succ).2 ν₀ hv₀_ne, hr_pos, fun m c hc ↦ ⟨?_, fun k ↦ ?_⟩⟩
  · have hcq_c1 : ContDiffOn ℝ 1 (c • q m) (Set.Icc 0 T) :=
      (contDiffOn_const (c := c)).smul (hq_c1 m)
    refine hsol_ode (p₁ + c • q m) (hp₁_c1.add hcq_c1).continuousOn ?_
    have hadd_eq : (fun t ↦ (p₁ + c • q m) t - p₀ t) = (fun t ↦ p₁ t - p₀ t) + c • q m := by
      ext t i; simp [add_sub_right_comm]
    rw [hadd_eq]
    have htri := supNormOn_add_le hT.le (hp₁_c1.sub hp₀).continuousOn hcq_c1.continuousOn
    have hc_ode : |c| ≤ (δ_ode / 2) / (supNormOn 0 T (q m) + 1) := hc.trans (min_le_right _ _)
    have hden : 0 < supNormOn 0 T (q m) + 1 := by linarith [supNormOn_nonneg hT.le (q m)]
    have hcq : supNormOn 0 T (c • q m) ≤ δ_ode / 2 := by
      rw [supNormOn_smul]
      calc |c| * supNormOn 0 T (q m)
          ≤ |c| * (supNormOn 0 T (q m) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
        _ ≤ ((δ_ode / 2) / (supNormOn 0 T (q m) + 1)) * (supNormOn 0 T (q m) + 1) :=
            mul_le_mul_of_nonneg_right hc_ode hden.le
        _ = δ_ode / 2 := div_mul_cancel₀ _ hden.ne'
    linarith
  · by_cases hk : k = k₀
    · subst hk
      obtain ⟨hsup_q, hpsi_q, hdmat_q, hl1_q, hl_q, hr_q⟩ :=
        hr₀_spec m c (hc.trans (min_le_left _ _))
      have hsup_eq : supNormOn τ₀ θ₀ (c • q m) = supNormOn τ₀ θ₀ (c • q_poly m) :=
        supNormOn_congr fun t ht ↦ by simp [hq_eq_0 m t ht]
      have hl1_eq : l1NormOn τ₀ θ₀ (c • q m) = l1NormOn τ₀ θ₀ (c • q_poly m) :=
        l1NormOn_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (hlt_part k₀).le] at ht; simp [hq_eq_0 m t ht]
      refine ⟨hsup_eq.trans_le hsup_q, ?_, ?_, hl1_eq.trans_le hl1_q, fun t ht ↦ ?_,
        fun t ht ↦ ?_⟩
      · rwa [hl1_eq]
      · rwa [hl1_eq]
      · have h1 := hl_q t ht
        rw [show (c • q m) t = (c • q_poly m) t from by simp [hq_eq_0 m t ht.2]]
        have hpow : (t - τ₀) ^ ν' ≤ (t - τ₀) ^ ν₀ :=
          pow_le_pow_of_le_one (sub_nonneg.mpr ht.2.1)
            (by linarith [ht.1.2, hγ_le1 k₀]) (by dsimp [ν']; omega)
        exact h1.trans (mul_le_mul_of_nonneg_right (by simpa using hpow)
          (supNormOn_nonneg (hlt_part k₀).le _))
      · have h1 := hr_q t ht
        rw [show (c • q m) t = (c • q_poly m) t from by simp [hq_eq_0 m t ht.2]]
        have hpow : (θ₀ - t) ^ ν' ≤ (θ₀ - t) ^ ν₀ :=
          pow_le_pow_of_le_one (sub_nonneg.mpr ht.2.2)
            (by linarith [ht.1.1, hγ_le1 k₀]) (by dsimp [ν']; omega)
        exact h1.trans (mul_le_mul_of_nonneg_right (by simpa using hpow)
          (supNormOn_nonneg (hlt_part k₀).le _))
    · intro τ θ
      have hzero_Icc : ∀ t ∈ Set.Icc τ θ, (c • q m) t = 0 := fun t ht ↦ by
        simp [hq_zero_out m t (not_mem_Ioo_of_ne_of_strictMono hmono (Ne.symm hk) ht)]
      have hsup0 : supNormOn τ θ (c • q m) = 0 :=
        (supNormOn_congr hzero_Icc).trans (supNormOn_zero τ θ)
      have hl10 : l1NormOn τ θ (c • q m) = 0 :=
        (l1NormOn_congr fun t ht ↦
          hzero_Icc t (by rwa [Set.uIcc_of_le (hlt_part k).le] at ht)).trans (l1NormOn_zero τ θ)
      have hS_nn := (hp₁_sup_pos k).le
      have hL_nn := (hp₁_l1D_pos k).le
      refine ⟨by rw [hsup0]; exact mul_nonneg (by norm_num) hS_nn,
        by rw [hl10, mul_zero]; exact mul_nonneg (div_nonneg (hβ k).le (by norm_num)) hL_nn,
        by rw [hl10, mul_zero]; exact hL_nn,
        by rw [hl10]; exact mul_nonneg (div_nonneg (hα k).le (by norm_num)) hS_nn,
        fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rw [hzero_Icc t ht.2, map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (sub_nonneg.mpr ht.2.1) _)) hS_nn
      · rw [hzero_Icc t ht.2, map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (sub_nonneg.mpr ht.2.2) _)) hS_nn

private lemma zeroPartition_endpoint_cases_local {g : ℝ → ℝ} {T : ℝ}
    (hs : (interiorZeros g T).Finite) (k : Fin (zeroPartitionCount g T + 1)) :
    (g (zeroPartition g T k.castSucc) = 0 ∨ zeroPartition g T k.castSucc = 0) ∧
      (g (zeroPartition g T k.succ) = 0 ∨ zeroPartition g T k.succ = T) := by
  refine ⟨?_, ?_⟩
  · by_cases hk0 : k.val = 0
    · right; have hk : k.castSucc = 0 := Fin.ext hk0; rw [hk, zeroPartition_zero]
    · left
      have hmem := zeroPartition_mem_interiorZeros hs (j := k.castSucc)
        (by simpa using hk0) (by have := k.isLt; simp; omega)
      exact (mem_interiorZeros_iff.mp hmem).2
  · by_cases hklast : k.val = zeroPartitionCount g T
    · right
      have hk : k.succ = Fin.last (zeroPartitionCount g T + 1) := by ext; simp [hklast]
      rw [hk, zeroPartition_last]
    · left
      have hmem := zeroPartition_mem_interiorZeros hs (j := k.succ)
        (by simp) (by have := k.isLt; simp; omega)
      exact (mem_interiorZeros_iff.mp hmem).2

end InternalHelpers

section GlobalFamilies

/-- Global nondegeneracy and infinite-dimensionality of the intersection parameter class
$\mathcal{P}_K = \bigcap_{k=0}^s K(\tau_k, \tau_{k+1})$ (`classPK`): for any regular system in
`Papers.arxiv_2512_22053.InClassK` with `0 < T` and `[NeZero n]`, there exist positive
subinterval constant tuples $(\alpha, \beta, \gamma, \kappa)$, a $C^1$ seed
$p_1 \in \mathcal{P}_K$ nontrivial on every partition subinterval $[\tau_k, \tau_{k+1}]$, a
sequence $q : \mathbb{N} \to (\mathbb{R} \to \mathbb{R}^n)$ of $C^1$ perturbations whose
restrictions to $[0, T]$ are linearly independent over $\mathbb{R}$, and positive radii
$r : \mathbb{N} \to \mathbb{R}$ such that $p_1 + c \cdot q_m$ belongs to $\mathcal{P}_K$ with
rescaled constants $(\alpha / 4, \beta / 4, \gamma, 4 \kappa)$ (including global Cauchy
solvability on $[0, T]$) for all $m \in \mathbb{N}$ and $|c| \le r_m$. -/
theorem exists_infiniteDimensional_family_classPK {n : ℕ} [NeZero n]
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 < T) (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (hK : InClassK f D x₀ T p₀) :
    ∃ (α β γ κ : Fin (thetaKCount f D x₀ T p₀ + 1) → ℝ)
      (p₁ : ℝ → EuclideanSpace ℝ (Fin n))
      (q : ℕ → (ℝ → EuclideanSpace ℝ (Fin n))) (r : ℕ → ℝ),
      (∀ k, 0 < α k) ∧ (∀ k, 0 < β k) ∧ (∀ k, 0 < γ k) ∧ (∀ k, 0 < κ k) ∧
      (∀ k : Fin (thetaKCount f D x₀ T p₀ + 1),
        0 < supNormOn (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ)
          (fun t ↦ p₁ t - p₀ t)) ∧
      p₁ ∈ classPK f D x₀ T p₀ α β γ κ ∧
      (∀ m, ContDiffOn ℝ 1 (q m) (Set.Icc 0 T)) ∧
      LinearIndependent ℝ (fun (m : ℕ) (t : Set.Icc 0 T) ↦ q m t) ∧
      (∀ m, 0 < r m) ∧
      (∀ m c, |c| ≤ r m →
        p₁ + c • q m ∈ classPK f D x₀ T p₀
          (fun k ↦ α k / 4) (fun k ↦ β k / 4) γ (fun k ↦ 4 * κ k)) := by
  let ν : Fin (thetaKCount f D x₀ T p₀ + 1) → ℕ := fun k ↦
    max (varthetaK f D x₀ T p₀ k.castSucc) (varthetaK f D x₀ T p₀ k.succ)
  have hker : ∀ (k : Fin (thetaKCount f D x₀ T p₀ + 1)) (s : ℝ),
      s ∈ Set.Ioo (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ) →
      LinearMap.ker (dmat f D x₀ T p₀ s).toEuclideanLin = ⊥ := fun k s hs ↦ by
    rw [ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero, det_transpose_mul_self_sq]
    exact pow_ne_zero 2 (det_dmat_ne_zero_on_Ioo_tauK hT hf hp₀.continuousOn hx₀ hK k hs)
  obtain ⟨α, β, γ, p₁, q, r, hα, hβ, hγ, hp₁_c1, hx₁, hp₁_sup, hp₁_l1, hp₁_psi, hzl, hzr,
    hq_c1, hli, hr_pos, hr_spec⟩ := exists_global_family_of_partition hT (strictMono_tauK hT)
    (tauK_mem_Icc hT.le) ν hf hp₀ hx₀ hker
  have hp₁_inK : ∀ k : Fin (thetaKCount f D x₀ T p₀ + 1),
      InKInterval f D x₀ T p₀ (tauK f D x₀ T p₀ k.castSucc)
        (tauK f D x₀ T p₀ k.succ) (ν k) (α k) (β k) (γ k) 1 p₁ := fun k ↦ by
    let τ := tauK f D x₀ T p₀ k.castSucc
    let θ := tauK f D x₀ T p₀ k.succ
    rw [inKInterval_iff]; refine ⟨hp₁_c1, hα k, hβ k, hp₁_l1 k, hp₁_psi k, ?_⟩
    have hend := zeroPartition_endpoint_cases_local
      (hK.finite_interiorZeros hf hp₀.continuousOn hx₀) (k.cast (by rw [thetaKCount_def]))
    have hleft : (dmat f D x₀ T p₀ τ).det = 0 ∨ τ = 0 := by
      have hc : k.castSucc.cast (by rw [thetaKCount_def]) =
          (k.cast (by rw [thetaKCount_def])).castSucc := rfl
      simpa only [τ, tauK_apply, hc] using hend.1
    have hright : (dmat f D x₀ T p₀ θ).det = 0 ∨ θ = T := by
      have hc : k.succ.cast (by rw [thetaKCount_def]) =
          (k.cast (by rw [thetaKCount_def])).succ := rfl
      simpa only [θ, tauK_apply, hc] using hend.2
    have hpl : ∀ t ∈ Set.Ico τ (τ + γ k) ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)‖ ≤
          1 * (t - τ) ^ (ν k) * supNormOn τ θ (fun s ↦ p₁ s - p₀ s) := fun t ht ↦ by
      rw [hzl k t ht, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (sub_nonneg.mpr ht.2.1) _))
        (hp₁_sup k).le
    have hpr : ∀ t ∈ Set.Ioc (θ - γ k) θ ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)‖ ≤
          1 * (θ - t) ^ (ν k) * supNormOn τ θ (fun s ↦ p₁ s - p₀ s) := fun t ht ↦ by
      rw [hzr k t ht, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (sub_nonneg.mpr ht.2.2) _))
        (hp₁_sup k).le
    by_cases hτdet : (dmat f D x₀ T p₀ τ).det = 0
    · by_cases hθdet : (dmat f D x₀ T p₀ θ).det = 0
      · exact Or.inl ⟨hτdet, hθdet, hγ k, one_pos, hpl, hpr⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hright.resolve_left hθdet, hτdet, hθdet, hγ k, one_pos,
          hpl⟩))
    · by_cases hθdet : (dmat f D x₀ T p₀ θ).det = 0
      · exact Or.inr (Or.inl ⟨hleft.resolve_left hτdet, hτdet, hθdet, hγ k, one_pos, hpr⟩)
      · exact Or.inr (Or.inr (Or.inr
          ⟨hleft.resolve_left hτdet, hright.resolve_left hθdet, hτdet, hθdet⟩))
  refine ⟨α, β, γ, fun _ ↦ 1, p₁, q, r, hα, hβ, hγ, fun _ ↦ one_pos, hp₁_sup,
    (mem_classPK_iff f D x₀ T p₀).mpr ⟨hx₁, hp₁_inK⟩, hq_c1, hli, hr_pos, fun m c hc ↦ ?_⟩
  obtain ⟨hx_pert, hk_pert⟩ := hr_spec m c hc
  rw [mem_classPK_iff]
  refine ⟨hx_pert, fun k ↦ ?_⟩
  obtain ⟨hsup_q, hpsi_q, hdmat_q, hl1_q, hl_q, hr_q⟩ := hk_pert k
  exact inKInterval_add_of_perturbation (tauK_mem_Icc hT.le k.castSucc).1
    (tauK_castSucc_lt_succ hT k).le (tauK_mem_Icc hT.le k.succ).2 hf hp₀ hx₀ (hp₁_inK k)
    ((contDiffOn_const (c := c)).smul (hq_c1 m)) hsup_q hpsi_q hdmat_q hl1_q ⟨hγ k, le_rfl⟩
    (fun _ ↦ hl_q) (fun _ ↦ hr_q) (div_pos (hα k) (by norm_num)) le_rfl
    (div_pos (hβ k) (by norm_num)) le_rfl le_rfl

/-- Global nondegeneracy and infinite-dimensionality of the intersection parameter class
$\mathcal{P}_H = \bigcap_{k=0}^s H(\tau_k, \tau_{k+1})$ (`classPH`): for any regular system in
`Papers.arxiv_2512_22053.InClassH` with `0 < T` and `[NeZero l]`, there exist positive
subinterval constant tuples $(\alpha, \beta, \gamma, \kappa)$, a $C^1$ seed
$p_1 \in \mathcal{P}_H$ nontrivial on every partition subinterval $[\tau_k, \tau_{k+1}]$, a
sequence $q : \mathbb{N} \to (\mathbb{R} \to \mathbb{R}^l)$ of $C^1$ perturbations whose
restrictions to $[0, T]$ are linearly independent over $\mathbb{R}$, and positive radii
$r : \mathbb{N} \to \mathbb{R}$ such that $p_1 + c \cdot q_m$ belongs to $\mathcal{P}_H$ with
rescaled constants $(\alpha / 4, \beta / 4, \gamma, 4 \kappa)$ (including global Cauchy
solvability on $[0, T]$) for all $m \in \mathbb{N}$ and $|c| \le r_m$. -/
theorem exists_infiniteDimensional_family_classPH {n l : ℕ} [NeZero l]
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hT : 0 < T) (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (hH : InClassH f D x₀ T p₀) :
    ∃ (α β γ κ : Fin (thetaHCount f D x₀ T p₀ + 1) → ℝ)
      (p₁ : ℝ → EuclideanSpace ℝ (Fin l))
      (q : ℕ → (ℝ → EuclideanSpace ℝ (Fin l))) (r : ℕ → ℝ),
      (∀ k, 0 < α k) ∧ (∀ k, 0 < β k) ∧ (∀ k, 0 < γ k) ∧ (∀ k, 0 < κ k) ∧
      (∀ k : Fin (thetaHCount f D x₀ T p₀ + 1),
        0 < supNormOn (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ)
          (fun t ↦ p₁ t - p₀ t)) ∧
      p₁ ∈ classPH f D x₀ T p₀ α β γ κ ∧
      (∀ m, ContDiffOn ℝ 1 (q m) (Set.Icc 0 T)) ∧
      LinearIndependent ℝ (fun (m : ℕ) (t : Set.Icc 0 T) ↦ q m t) ∧
      (∀ m, 0 < r m) ∧
      (∀ m c, |c| ≤ r m →
        p₁ + c • q m ∈ classPH f D x₀ T p₀
          (fun k ↦ α k / 4) (fun k ↦ β k / 4) γ (fun k ↦ 4 * κ k)) := by
  have hker : ∀ (k : Fin (thetaHCount f D x₀ T p₀ + 1)) (s : ℝ),
      s ∈ Set.Ioo (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ) →
      LinearMap.ker (dmat f D x₀ T p₀ s).toEuclideanLin = ⊥ := fun k s hs ↦ by
    rw [ker_toEuclideanLin_eq_bot_iff_det_transpose_mul_self_ne_zero, ← bmat_def]
    exact det_bmat_ne_zero_on_Ioo_tauH hT hf hp₀.continuousOn hx₀ hH k hs
  obtain ⟨α, β, γ, p₁, q, r, hα, hβ, hγ, hp₁_c1, hx₁, hp₁_sup, hp₁_l1, hp₁_psi, hzl, hzr,
    hq_c1, hli, hr_pos, hr_spec⟩ := exists_global_family_of_partition hT (strictMono_tauH hT)
    (tauH_mem_Icc hT.le) (fun _ ↦ 1) hf hp₀ hx₀ hker
  have hp₁_inH : ∀ k : Fin (thetaHCount f D x₀ T p₀ + 1),
      InHInterval f D x₀ T p₀ (tauH f D x₀ T p₀ k.castSucc)
        (tauH f D x₀ T p₀ k.succ) (α k) (β k) (γ k) 1 p₁ := fun k ↦ by
    let τ := tauH f D x₀ T p₀ k.castSucc
    let θ := tauH f D x₀ T p₀ k.succ
    rw [inHInterval_iff]; refine ⟨hp₁_c1, hα k, hβ k, hp₁_l1 k, hp₁_psi k, ?_⟩
    have hend := zeroPartition_endpoint_cases_local
      (hH.finite_interiorZeros hf hp₀.continuousOn hx₀) (k.cast (by rw [thetaHCount_def]))
    have hleft : (bmat f D x₀ T p₀ τ).det = 0 ∨ τ = 0 := by
      have hc : k.castSucc.cast (by rw [thetaHCount_def]) =
          (k.cast (by rw [thetaHCount_def])).castSucc := rfl
      simpa only [τ, tauH_apply, hc] using hend.1
    have hright : (bmat f D x₀ T p₀ θ).det = 0 ∨ θ = T := by
      have hc : k.succ.cast (by rw [thetaHCount_def]) =
          (k.cast (by rw [thetaHCount_def])).succ := rfl
      simpa only [θ, tauH_apply, hc] using hend.2
    have hpl : ∀ t ∈ Set.Ico τ (τ + γ k) ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)‖ ≤
          1 * (t - τ) * supNormOn τ θ (fun s ↦ p₁ s - p₀ s) := fun t ht ↦ by
      rw [hzl k t ht, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr ht.2.1)) (hp₁_sup k).le
    have hpr : ∀ t ∈ Set.Ioc (θ - γ k) θ ∩ Set.Icc τ θ,
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p₁ t - p₀ t)‖ ≤
          1 * (θ - t) * supNormOn τ θ (fun s ↦ p₁ s - p₀ s) := fun t ht ↦ by
      rw [hzr k t ht, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr ht.2.2)) (hp₁_sup k).le
    by_cases hτdet : (bmat f D x₀ T p₀ τ).det = 0
    · by_cases hθdet : (bmat f D x₀ T p₀ θ).det = 0
      · exact Or.inl ⟨hτdet, hθdet, hγ k, one_pos, hpl, hpr⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hright.resolve_left hθdet, hτdet, hθdet, hγ k, one_pos,
          hpl⟩))
    · by_cases hθdet : (bmat f D x₀ T p₀ θ).det = 0
      · exact Or.inr (Or.inl ⟨hleft.resolve_left hτdet, hτdet, hθdet, hγ k, one_pos, hpr⟩)
      · exact Or.inr (Or.inr (Or.inr
          ⟨hleft.resolve_left hτdet, hright.resolve_left hθdet, hτdet, hθdet⟩))
  refine ⟨α, β, γ, fun _ ↦ 1, p₁, q, r, hα, hβ, hγ, fun _ ↦ one_pos, hp₁_sup,
    (mem_classPH_iff f D x₀ T p₀).mpr ⟨hx₁, hp₁_inH⟩, hq_c1, hli, hr_pos, fun m c hc ↦ ?_⟩
  obtain ⟨hx_pert, hk_pert⟩ := hr_spec m c hc
  rw [mem_classPH_iff]
  refine ⟨hx_pert, fun k ↦ ?_⟩
  obtain ⟨hsup_q, hpsi_q, hdmat_q, hl1_q, hl_q, hr_q⟩ := hk_pert k
  exact inHInterval_add_of_perturbation (tauH_mem_Icc hT.le k.castSucc).1
    (tauH_castSucc_lt_succ hT k).le (tauH_mem_Icc hT.le k.succ).2 hf hp₀ hx₀ (hp₁_inH k)
    ((contDiffOn_const (c := c)).smul (hq_c1 m)) hsup_q hpsi_q hdmat_q hl1_q ⟨hγ k, le_rfl⟩
    (fun _ t ht ↦ by simpa only [pow_one] using hl_q t ht)
    (fun _ t ht ↦ by simpa only [pow_one] using hr_q t ht)
    (div_pos (hα k) (by norm_num)) le_rfl (div_pos (hβ k) (by norm_num)) le_rfl le_rfl

end GlobalFamilies

end Papers.arxiv_2512_22053
