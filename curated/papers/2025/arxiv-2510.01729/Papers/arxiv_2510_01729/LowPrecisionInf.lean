module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Ta Duy Nguyen, Adrian Vladu,
   "Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares", arXiv:2510.01729
   (v1), https://arxiv.org/abs/2510.01729. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01729.LowPrecisionSubsolverCore

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Remark 1.2: Low-Precision $\ell_\infty$ Regression ($q = 1$)

This module formalizes Remark 1.2 (`intro.tex:114-117`) of Ene–Nguyen–Vladu (`arXiv:2510.01729v1`)
for $\ell_\infty$ regression ($p = \infty$, dual exponent $q = 1$), including attainment of
`lpInfMinVal`, $\ell_1$–$\ell_\infty$ weak duality, the `q = 1` subsolver (`runSubsolverInf`) with
its invariant and complexity bound, and the outer binary search (`solveLpInf`).

## Main declarations

- **$\ell_\infty$ objective and duality**: `lpInfMinVal`, `lpInfMinVal_def`, `lpInfMinVal_nonneg`,
  `lpInfMinVal_le`, `exists_isMinOn_lpInfNormVec`, `weak_duality_lp_inf`, `init_norm_range_inf`.
- **`q = 1` subsolver**: `subsolverInfInit`, `subsolverInfThresh`, `subsolverInfGamma`,
  `subsolverInfNextR`, `runSubsolverInfLoop`, `runSubsolverInf`, `subsolverInfSolveCount`,
  `subsolverInfMaxSteps`, `subsolverInf_invariant`, `subsolverInf_valid_rule`,
  `subsolverInf_guarantee`.
- **Binary search and non-vacuity**: `solveLpInf`, `solveLpInf_guarantee`, `lpInf_fin3_witness`.

## Source correspondence

- `intro.tex:114-117` (`Remark 1.2`): establishes the exact $p = \infty$ ($q = 1$) subproblem
  complexity $O(1 / \epsilon^2 + (n^{1/3} / \epsilon) \log(n / \epsilon))$ in
  `subsolverInfBound`, `subsolverInfMaxSteps_le`, `subsolverInf_guarantee`, and
  `solveLpInf_guarantee`.
-/

public section

namespace Papers.arxiv_2510_01729

open Filter Finset Real Set Topology
open scoped BigOperators Matrix

/-! ### 1. $\ell_\infty$ Objective, Attainment, Weak Duality, and Initialization Range -/

section LpInfDuality

variable {d n : ℕ}

/-- Minimum `ℓ_∞` norm value `inf {‖x‖_∞ | A *ᵥ x = b}`. -/
noncomputable def lpInfMinVal (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) : ℝ :=
  sInf (lpInfNormVec '' {x : Fin n → ℝ | A *ᵥ x = b})

/-- Definitional formula for `lpInfMinVal`. -/
theorem lpInfMinVal_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) :
    lpInfMinVal A b = sInf (lpInfNormVec '' {x : Fin n → ℝ | A *ᵥ x = b}) := by rfl

/-- Nonnegativity of `lpInfMinVal`. -/
theorem lpInfMinVal_nonneg (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) :
    0 ≤ lpInfMinVal A b := by
  rw [lpInfMinVal_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact lpInfNormVec_nonneg x

/-- Upper bound on `lpInfMinVal` from any feasible vector. -/
theorem lpInfMinVal_le {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {x : Fin n → ℝ} (hx : A *ᵥ x = b) : lpInfMinVal A b ≤ lpInfNormVec x := by
  rw [lpInfMinVal_def]
  exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact lpInfNormVec_nonneg y⟩ ⟨x, hx, rfl⟩

private lemma continuous_sum_finset_inf {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).fun_add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sup'_finset_inf {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have hfun : (fun x ↦ (insert a s).sup' hs fun i ↦ f i x) =
          fun x ↦ max (f a x) (s.sup' hs' fun i ↦ f i x) := by
        ext x; exact Finset.sup'_insert hs' _
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `lpInfNormVec` on `Fin n → ℝ`. -/
theorem continuous_lpInfNormVec : Continuous (lpInfNormVec : (Fin n → ℝ) → ℝ) := by
  have hfun : (lpInfNormVec : (Fin n → ℝ) → ℝ) = fun x ↦ ⨆ i : Fin n, |x i| :=
    funext lpInfNormVec_eq_iSup
  rw [hfun]
  rcases isEmpty_or_nonempty (Fin n) with hE | hNE
  · simp [continuous_const]
  · have hsup : (fun x : Fin n → ℝ ↦ ⨆ i : Fin n, |x i|) =
        fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i| := by
      ext x
      refine le_antisymm (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i))
        (Finset.sup'_le _ _ fun i _ ↦
          le_ciSup (Set.finite_range fun j : Fin n ↦ |x j|).bddAbove i)
    rw [hsup]
    exact continuous_sup'_finset_inf _ _ _ fun i _ ↦ continuous_abs.comp (continuous_apply i)

private lemma isClosed_feasible_inf (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) :
    IsClosed {x : Fin n → ℝ | A *ᵥ x = b} := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ A *ᵥ x) := by
    refine continuous_pi fun i ↦ ?_
    simpa only [Matrix.mulVec, dotProduct] using
      continuous_sum_finset_inf Finset.univ (fun j (x : Fin n → ℝ) ↦ A i j * x j)
        fun j _ ↦ continuous_const.mul (continuous_apply j)
  exact isClosed_singleton.preimage hcont

private lemma isCompact_sublevel_lpInfNormVec (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (C : ℝ) :
    IsCompact ({x : Fin n → ℝ | A *ᵥ x = b} ∩ {x : Fin n → ℝ | lpInfNormVec x ≤ C}) := by
  have hsub : {x : Fin n → ℝ | A *ᵥ x = b} ∩ {x : Fin n → ℝ | lpInfNormVec x ≤ C} ⊆
      Set.pi Set.univ fun _ ↦ Set.Icc (-C) C := by
    intro x ⟨_, hxC⟩ i _
    exact abs_le.mp ((abs_apply_le_lpInfNormVec x i).trans hxC)
  have hclosed_sub : IsClosed {x : Fin n → ℝ | lpInfNormVec x ≤ C} :=
    isClosed_Iic.preimage continuous_lpInfNormVec
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    ((isClosed_feasible_inf A b).inter hclosed_sub) hsub

/-- Existence of a minimizer `x*` for `min_{Ax=b} ‖x‖_∞` when `b ∈ range A`. -/
theorem exists_isMinOn_lpInfNormVec {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    ∃ xStar : Fin n → ℝ, A *ᵥ xStar = b ∧
      (∀ x : Fin n → ℝ, A *ᵥ x = b → lpInfNormVec xStar ≤ lpInfNormVec x) ∧
      lpInfNormVec xStar = lpInfMinVal A b := by
  obtain ⟨x₀, hx₀⟩ := hb
  let K : Set (Fin n → ℝ) := {x | A *ᵥ x = b} ∩ {x | lpInfNormVec x ≤ lpInfNormVec x₀}
  have hK_comp : IsCompact K := isCompact_sublevel_lpInfNormVec A b (lpInfNormVec x₀)
  have hK_ne : K.Nonempty := ⟨x₀, hx₀, show lpInfNormVec x₀ ≤ lpInfNormVec x₀ from le_rfl⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hK_comp.exists_isMinOn hK_ne continuous_lpInfNormVec.continuousOn
  have hmin : ∀ x : Fin n → ℝ, A *ᵥ x = b → lpInfNormVec xStar ≤ lpInfNormVec x := by
    intro x hx
    by_cases hle : lpInfNormVec x ≤ lpInfNormVec x₀
    · exact hxStar_min ⟨hx, hle⟩
    · have h0 : lpInfNormVec xStar ≤ lpInfNormVec x₀ :=
        hxStar_min ⟨hx₀, show lpInfNormVec x₀ ≤ lpInfNormVec x₀ from le_rfl⟩
      linarith
  have heq : lpInfNormVec xStar = lpInfMinVal A b := by
    refine le_antisymm ?_ (lpInfMinVal_le hxStar_mem.1)
    rw [lpInfMinVal_def]
    refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmin x hx
  exact ⟨xStar, hxStar_mem.1, hmin, heq⟩

/-- Square identity `lpInfNormVec (vecSq x) = lpInfNormVec x ^ 2`. -/
theorem lpInfNormVec_vecSq (x : Fin n → ℝ) : lpInfNormVec (vecSq x) = lpInfNormVec x ^ 2 := by
  refine le_antisymm (lpInfNormVec_le_of_forall (sq_nonneg _) fun i ↦ ?_) ?_
  · rw [vecSq_apply, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_lpInfNormVec x i) 2
  · have hrt : lpInfNormVec x ≤ Real.sqrt (lpInfNormVec (vecSq x)) := by
      refine lpInfNormVec_le_of_forall (Real.sqrt_nonneg _) fun i ↦ Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      simpa only [vecSq_apply, abs_of_nonneg (sq_nonneg (x i))] using
        abs_apply_le_lpInfNormVec (vecSq x) i
    calc lpInfNormVec x ^ 2 ≤ Real.sqrt (lpInfNormVec (vecSq x)) ^ 2 :=
          pow_le_pow_left₀ (lpInfNormVec_nonneg x) hrt 2
      _ = lpInfNormVec (vecSq x) := Real.sq_sqrt (lpInfNormVec_nonneg _)

/-- Endpoint weak duality for `ℓ_∞` regression (`p = ∞`, `q = 1`):
for `0 ≤ r`, `r ≠ 0`, and `∃ x, A *ᵥ x = b`, `E(r) / ‖r‖₁ ≤ (min_{Ax=b} ‖x‖_∞) ^ 2`. -/
theorem weak_duality_lp_inf {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (hr_ne : r ≠ 0) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    energy A b r / lpNormVec 1 r ≤ lpInfMinVal A b ^ 2 := by
  have h1_pos : 0 < lpNormVec 1 r := (lpNormVec_pos_iff 1 r).mpr hr_ne
  obtain ⟨xStar, hxStar_feas, _, hxStar_val⟩ := exists_isMinOn_lpInfNormVec hb
  rw [← hxStar_val, div_le_iff₀ h1_pos]
  have he : energy A b r ≤ r ⬝ᵥ vecSq xStar := by
    simpa only [dotProduct, vecSq_apply] using energy_le_of_mulVec_eq hr hxStar_feas
  have hhold := dotProduct_le_lpNormVec_one_mul_inf r (vecSq xStar)
  rw [lpInfNormVec_vecSq] at hhold
  linarith [he, hhold]

/-- Initial norm range for `p = ∞`:
`‖x^{(0)}‖₂ / √n ≤ min_{Ax=b} ‖x‖_∞ ≤ ‖x^{(0)}‖₂`. -/
theorem init_norm_range_inf {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    lpNormVec 2 (initL2Sol A b) / Real.sqrt n ≤ lpInfMinVal A b ∧
      lpInfMinVal A b ≤ lpNormVec 2 (initL2Sol A b) := by
  obtain ⟨hx₀_feas, hx₀_min⟩ := mulVec_initL2Sol hb
  obtain ⟨xStar, hxStar_feas, _, hxStar_val⟩ := exists_isMinOn_lpInfNormVec hb
  refine ⟨?_, (lpInfMinVal_le hx₀_feas).trans (lpInfNormVec_le_of_forall (lpNormVec_nonneg _ _)
    fun i ↦ abs_apply_le_lpNormVec (by norm_num) (initL2Sol A b) i)⟩
  rw [← hxStar_val]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx₀_zero : initL2Sol A b = 0 := funext fun i ↦ Fin.elim0 i
    rw [hx₀_zero, lpNormVec_zero, zero_div]
    exact lpInfNormVec_nonneg xStar
  · have h2 : lpNormVec 2 (initL2Sol A b) ≤ lpNormVec 2 xStar := hx₀_min xStar hxStar_feas
    have htop := Convex.lpNorm_le_card_rpow_mul_top (q₁ := 2) (by norm_num) (WithLp.toLp 2 xStar)
    have h2_eq : Convex.lpNorm (ENNReal.ofReal 2) (WithLp.toLp 2 xStar) = lpNormVec 2 xStar := by
      rw [lpNormVec_def]
    have htop_eq : Convex.lpNorm ⊤ (WithLp.toLp 2 xStar) = lpInfNormVec xStar := by
      rw [lpInfNormVec_def]
    rw [h2_eq, htop_eq, ← Real.sqrt_eq_rpow] at htop
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    exact (div_le_iff₀ hsqrt_pos).mpr (by simpa only [mul_comm] using h2.trans htop)

end LpInfDuality

/-! ### 2. The `q = 1` Subsolver (`p = ∞` Specialization of Algorithm 2) -/

section SubsolverInfDefs

variable {d n : ℕ}

/-- Initial uniform dual weights `r^(0)_i = n⁻¹` for `q = 1`. -/
noncomputable def subsolverInfInit (n : ℕ) : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
/-- Definitional formula for `subsolverInfInit`. -/
theorem subsolverInfInit_def (n : ℕ) : subsolverInfInit n = fun _ ↦ (n : ℝ)⁻¹ := by rfl
/-- Coordinate evaluation of `subsolverInfInit`. -/
@[simp, grind =]
theorem subsolverInfInit_apply (n : ℕ) (i : Fin n) : subsolverInfInit n i = (n : ℝ)⁻¹ := by rfl
/-- Strict positivity of `subsolverInfInit` when `0 < n`. -/
theorem subsolverInfInit_pos {n : ℕ} (hn : 0 < n) (i : Fin n) : 0 < subsolverInfInit n i :=
  inv_pos.mpr (Nat.cast_pos.mpr hn)
/-- Unit `ℓ₁` norm of `subsolverInfInit` when `0 < n`. -/
theorem lpNormVec_one_subsolverInfInit {n : ℕ} (hn : 0 < n) :
    lpNormVec 1 (subsolverInfInit n) = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [lpNormVec_one_eq]
  simp only [subsolverInfInit_apply, abs_of_pos (inv_pos.mpr hn_pos), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']

/-- High-scale threshold `S = n^(2/3)` for `q = 1` (`subsolverThresh n 1 ε`). -/
noncomputable def subsolverInfThresh (n : ℕ) : ℝ := (n : ℝ) ^ (2 / 3 : ℝ)
/-- Definitional formula for `subsolverInfThresh`. -/
theorem subsolverInfThresh_def (n : ℕ) : subsolverInfThresh n = (n : ℝ) ^ (2 / 3 : ℝ) := by rfl
/-- Positivity of `subsolverInfThresh` for `0 < n`. -/
theorem subsolverInfThresh_pos {n : ℕ} (hn : 0 < n) : 0 < subsolverInfThresh n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
/-- `1 ≤ subsolverInfThresh n` for `0 < n`. -/
theorem one_le_subsolverInfThresh {n : ℕ} (hn : 0 < n) : 1 ≤ subsolverInfThresh n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

/-- Coordinate step multiplier `γ_i = α_i` in the `q = 1` subsolver (`q - 1 = 0`). -/
noncomputable def subsolverInfGamma (x : Fin n → ℝ) (ε M : ℝ) (i : Fin n) : ℝ :=
  if (1 + ε) * M ^ 2 ≤ x i ^ 2 then x i ^ 2 / M ^ 2 else 1
/-- Definitional formula for `subsolverInfGamma`. -/
theorem subsolverInfGamma_def (x : Fin n → ℝ) (ε M : ℝ) (i : Fin n) :
    subsolverInfGamma x ε M i = if (1 + ε) * M ^ 2 ≤ x i ^ 2 then x i ^ 2 / M ^ 2 else 1 := by
  rfl
/-- `1 ≤ subsolverInfGamma` when `0 ≤ ε` and `0 < M`. -/
theorem one_le_subsolverInfGamma (x : Fin n → ℝ) {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (i : Fin n) : 1 ≤ subsolverInfGamma x ε M i := by
  rw [subsolverInfGamma_def]; split_ifs with h
  · have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    exact (one_le_div hM2).mpr ((le_mul_of_one_le_left hM2.le (by linarith)).trans h)
  · exact le_rfl
/-- Strict growth `1 < subsolverInfGamma` implies `1 + ε ≤ subsolverInfGamma`. -/
theorem one_plus_eps_le_subsolverInfGamma_of_one_lt {x : Fin n → ℝ} {ε M : ℝ} (hM : 0 < M)
    {i : Fin n} (hgt : 1 < subsolverInfGamma x ε M i) :
    1 + ε ≤ subsolverInfGamma x ε M i := by
  rw [subsolverInfGamma_def] at hgt ⊢; split_ifs at hgt ⊢ with h
  · exact (le_div_iff₀ (sq_pos_of_pos hM)).mpr h
  · exact absurd hgt (lt_irrefl 1)
/-- Characterization of `1 < subsolverInfGamma`. -/
theorem one_lt_subsolverInfGamma_iff {x : Fin n → ℝ} {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (i : Fin n) : 1 < subsolverInfGamma x ε M i ↔ (1 + ε) * M ^ 2 ≤ x i ^ 2 := by
  rw [subsolverInfGamma_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ (lt_div_iff₀ (sq_pos_of_pos hM)).mpr
      (by linarith [lt_mul_of_one_lt_left (sq_pos_of_pos hM) (by linarith : 1 < 1 + ε)])⟩
  · simp [h]

/-- Next dual weight vector `r'_i = r_i * γ_i` for `q = 1`. -/
noncomputable def subsolverInfNextR (r x : Fin n → ℝ) (ε M : ℝ) : Fin n → ℝ :=
  fun i ↦ r i * subsolverInfGamma x ε M i
/-- Definitional formula for `subsolverInfNextR`. -/
theorem subsolverInfNextR_def (r x : Fin n → ℝ) (ε M : ℝ) :
    subsolverInfNextR r x ε M = fun i ↦ r i * subsolverInfGamma x ε M i := by rfl
/-- Coordinate evaluation of `subsolverInfNextR`. -/
@[simp, grind =]
theorem subsolverInfNextR_apply (r x : Fin n → ℝ) (ε M : ℝ) (i : Fin n) :
    subsolverInfNextR r x ε M i = r i * subsolverInfGamma x ε M i := by rfl
/-- Positivity of `subsolverInfNextR`. -/
theorem subsolverInfNextR_pos {r x : Fin n → ℝ} (hr : ∀ i, 0 < r i) {ε M : ℝ} (hε : 0 ≤ ε)
    (hM : 0 < M) (i : Fin n) : 0 < subsolverInfNextR r x ε M i :=
  mul_pos (hr i) (lt_of_lt_of_le zero_lt_one (one_le_subsolverInfGamma x hε hM i))
/-- Coordinatewise monotonicity `r i ≤ subsolverInfNextR r x ε M i`. -/
theorem le_subsolverInfNextR {r x : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {ε M : ℝ} (hε : 0 ≤ ε)
    (hM : 0 < M) (i : Fin n) : r i ≤ subsolverInfNextR r x ε M i :=
  le_mul_of_one_le_right (hr i) (one_le_subsolverInfGamma x hε hM i)

/-- Dual iterate sequence `r^(t)` of the `q = 1` subsolver. -/
noncomputable def subsolverInfIterR (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (ε M : ℝ) : ℕ → Fin n → ℝ
  | 0 => subsolverInfInit n
  | t + 1 => let r := subsolverInfIterR A b ε M t; subsolverInfNextR r (energyMinimizer A b r) ε M
/-- Primal iterate `x^(t) = energyMinimizer A b r^(t)` of the `q = 1` subsolver. -/
noncomputable def subsolverInfIterX (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (ε M : ℝ) (t : ℕ) : Fin n → ℝ :=
  energyMinimizer A b (subsolverInfIterR A b ε M t)
/-- Definitional formula for `subsolverInfIterX`. -/
theorem subsolverInfIterX_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (ε M : ℝ)
    (t : ℕ) :
    subsolverInfIterX A b ε M t = energyMinimizer A b (subsolverInfIterR A b ε M t) := by rfl
/-- Step multiplier `γ^(t)` of the `q = 1` subsolver. -/
noncomputable def subsolverInfIterGamma (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (ε M : ℝ) (t : ℕ) : Fin n → ℝ :=
  subsolverInfGamma (subsolverInfIterX A b ε M t) ε M
/-- Definitional formula for `subsolverInfIterGamma`. -/
theorem subsolverInfIterGamma_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (ε M : ℝ)
    (t : ℕ) :
    subsolverInfIterGamma A b ε M t = subsolverInfGamma (subsolverInfIterX A b ε M t) ε M := by
  rfl
/-- Initial value `subsolverInfIterR A b ε M 0`. -/
@[simp, grind =]
theorem subsolverInfIterR_zero (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (ε M : ℝ) :
    subsolverInfIterR A b ε M 0 = subsolverInfInit n := by rfl
/-- Successor step for `subsolverInfIterR`. -/
@[simp, grind =]
theorem subsolverInfIterR_succ (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (ε M : ℝ)
    (t : ℕ) : subsolverInfIterR A b ε M (t + 1) =
      subsolverInfNextR (subsolverInfIterR A b ε M t) (subsolverInfIterX A b ε M t) ε M := by rfl
/-- Positivity of `subsolverInfIterR` at all steps and coordinates. -/
theorem subsolverInfIterR_pos {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} (hn : 0 < n)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M) (t : ℕ) (i : Fin n) :
    0 < subsolverInfIterR A b ε M t i := by
  induction t generalizing i with
  | zero => exact subsolverInfInit_pos hn i
  | succ _ ih => exact subsolverInfNextR_pos ih hε hM i
/-- Coordinatewise monotonicity of `subsolverInfIterR`. -/
theorem subsolverInfIterR_mono {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} (hn : 0 < n)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M) {s t : ℕ} (hst : s ≤ t) (i : Fin n) :
    subsolverInfIterR A b ε M s i ≤ subsolverInfIterR A b ε M t i := by
  induction t with
  | zero => obtain rfl : s = 0 := Nat.le_zero.mp hst; exact le_rfl
  | succ t ih =>
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
        (le_subsolverInfNextR (fun j ↦ (subsolverInfIterR_pos hn hε hM t j).le) hε hM i)
/-- Lower bound `1 ≤ ‖r^(t)‖₁` for all `t`. -/
theorem lpNormVec_subsolverInfIterR_ge_one {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M) (t : ℕ) :
    1 ≤ lpNormVec 1 (subsolverInfIterR A b ε M t) := by
  nth_rw 1 [← lpNormVec_one_subsolverInfInit hn]
  exact lpNormVec_le_lpNormVec_of_abs_le (by norm_num) fun i ↦ by
    rw [abs_of_pos (subsolverInfInit_pos hn i),
      abs_of_pos (subsolverInfIterR_pos hn hε hM t i)]
    exact subsolverInfIterR_mono hn hε hM (Nat.zero_le t) i

/-- High-scale iteration subset `T_hi` among the first `T` steps for `q = 1`. -/
noncomputable def subsolverInfHiSet (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (ε M : ℝ) (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter fun t ↦
    ∃ i : Fin n, subsolverInfThresh n < subsolverInfIterGamma A b ε M t i
/-- Definitional formula for `subsolverInfHiSet`. -/
theorem subsolverInfHiSet_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (ε M : ℝ)
    (T : ℕ) : subsolverInfHiSet A b ε M T =
      (Finset.range T).filter fun t ↦
        ∃ i : Fin n, subsolverInfThresh n < subsolverInfIterGamma A b ε M t i := by rfl
/-- Membership characterization for `subsolverInfHiSet`. -/
theorem mem_subsolverInfHiSet {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} {ε M : ℝ}
    {T t : ℕ} : t ∈ subsolverInfHiSet A b ε M T ↔
      t < T ∧ ∃ i : Fin n, subsolverInfThresh n < subsolverInfIterGamma A b ε M t i := by
  rw [subsolverInfHiSet_def, Finset.mem_filter, Finset.mem_range]
/-- Low-scale iteration subset `T_lo` among the first `T` steps for `q = 1`. -/
noncomputable def subsolverInfLoSet (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (ε M : ℝ) (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter fun t ↦
    ∀ i : Fin n, subsolverInfIterGamma A b ε M t i ≤ subsolverInfThresh n
/-- Definitional formula for `subsolverInfLoSet`. -/
theorem subsolverInfLoSet_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (ε M : ℝ)
    (T : ℕ) : subsolverInfLoSet A b ε M T =
      (Finset.range T).filter fun t ↦
        ∀ i : Fin n, subsolverInfIterGamma A b ε M t i ≤ subsolverInfThresh n := by rfl
/-- Membership characterization for `subsolverInfLoSet`. -/
theorem mem_subsolverInfLoSet {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ} {ε M : ℝ}
    {T t : ℕ} : t ∈ subsolverInfLoSet A b ε M T ↔
      t < T ∧ ∀ i : Fin n, subsolverInfIterGamma A b ε M t i ≤ subsolverInfThresh n := by
  rw [subsolverInfLoSet_def, Finset.mem_filter, Finset.mem_range]

/-- Recursive loop state transition for the `q = 1` subsolver. -/
noncomputable def runSubsolverInfLoop (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (ε M : ℝ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → ℕ → ℕ → SubsolverOutcome n × ℕ
  | 0, r, _, _, solves =>
    if 1 / ε < lpNormVec 1 r then (.dual ((lpNormVec 1 r)⁻¹ • r), solves)
    else (.incomplete, solves)
  | k + 1, r, sSum, loCount, solves =>
    if 1 / ε < lpNormVec 1 r then (.dual ((lpNormVec 1 r)⁻¹ • r), solves)
    else
      let x := energyMinimizer A b r; let γ := subsolverInfGamma x ε M
      if ∀ i : Fin n, γ i = 1 then (.primal x, solves + 1)
      else
        let r' := subsolverInfNextR r x ε M; let S := subsolverInfThresh n
        let sSum' := if ∀ i : Fin n, γ i ≤ S then sSum + x else sSum
        let loCount' := if ∀ i : Fin n, γ i ≤ S then loCount + 1 else loCount
        if 0 < loCount' ∧ lpInfNormVec ((loCount' : ℝ)⁻¹ • sSum') ≤ (1 + ε) * M then
          (.primal ((loCount' : ℝ)⁻¹ • sSum'), solves + 1)
        else runSubsolverInfLoop A b ε M k r' sSum' loCount' (solves + 1)
/-- Zero-fuel clause of `runSubsolverInfLoop`. -/
theorem runSubsolverInfLoop_zero (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (ε M : ℝ)
    (r sSum : Fin n → ℝ) (loCount solves : ℕ) :
    runSubsolverInfLoop A b ε M 0 r sSum loCount solves =
      if 1 / ε < lpNormVec 1 r then (.dual ((lpNormVec 1 r)⁻¹ • r), solves)
      else (.incomplete, solves) := by rfl
/-- Recursive step clause of `runSubsolverInfLoop`. -/
theorem runSubsolverInfLoop_succ (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (ε M : ℝ)
    (k : ℕ) (r sSum : Fin n → ℝ) (loCount solves : ℕ) :
    runSubsolverInfLoop A b ε M (k + 1) r sSum loCount solves =
      if 1 / ε < lpNormVec 1 r then (.dual ((lpNormVec 1 r)⁻¹ • r), solves)
      else
        let x := energyMinimizer A b r; let γ := subsolverInfGamma x ε M
        if ∀ i : Fin n, γ i = 1 then (.primal x, solves + 1)
        else
          let r' := subsolverInfNextR r x ε M; let S := subsolverInfThresh n
          let sSum' := if ∀ i : Fin n, γ i ≤ S then sSum + x else sSum
          let loCount' := if ∀ i : Fin n, γ i ≤ S then loCount + 1 else loCount
          if 0 < loCount' ∧ lpInfNormVec ((loCount' : ℝ)⁻¹ • sSum') ≤ (1 + ε) * M then
            (.primal ((loCount' : ℝ)⁻¹ • sSum'), solves + 1)
          else runSubsolverInfLoop A b ε M k r' sSum' loCount' (solves + 1) := by rfl
/-- Execution of the `q = 1` subsolver for `maxSteps` steps. -/
noncomputable def runSubsolverInf (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (ε M : ℝ) (maxSteps : ℕ) : SubsolverOutcome n :=
  (runSubsolverInfLoop A b ε M maxSteps (subsolverInfInit n) 0 0 0).1
/-- Definitional formula for `runSubsolverInf`. -/
theorem runSubsolverInf_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (ε M : ℝ)
    (maxSteps : ℕ) : runSubsolverInf A b ε M maxSteps =
      (runSubsolverInfLoop A b ε M maxSteps (subsolverInfInit n) 0 0 0).1 := by rfl
/-- Exact number of linear-system calls made by `runSubsolverInf`. -/
noncomputable def subsolverInfSolveCount (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (ε M : ℝ) (maxSteps : ℕ) : ℕ :=
  (runSubsolverInfLoop A b ε M maxSteps (subsolverInfInit n) 0 0 0).2
/-- Definitional formula for `subsolverInfSolveCount`. -/
theorem subsolverInfSolveCount_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (ε M : ℝ)
    (maxSteps : ℕ) : subsolverInfSolveCount A b ε M maxSteps =
      (runSubsolverInfLoop A b ε M maxSteps (subsolverInfInit n) 0 0 0).2 := by rfl

end SubsolverInfDefs

/-! ### 3. Invariant, Primal/Dual Cases, and Complexity Guarantee for `q = 1` -/

section SubsolverInfGuarantee

variable {d n : ℕ}

/-- Dual progress invariant for `q = 1`:
`M ^ 2 * (‖r'‖₁ - ‖r‖₁) ≤ E(r') - E(r)`. -/
theorem subsolverInf_invariant {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b)
    (hi : ∃ i : Fin n, 1 < subsolverInfGamma (energyMinimizer A b r) ε M i) :
    let r' := subsolverInfNextR r (energyMinimizer A b r) ε M
    lpNormVec 1 r < lpNormVec 1 r' ∧
      M ^ 2 * (lpNormVec 1 r' - lpNormVec 1 r) ≤ energy A b r' - energy A b r := by
  intro r'
  let x := energyMinimizer A b r
  have hr' : ∀ i, 0 < r' i := fun i ↦ subsolverInfNextR_pos hr hε.le hM i
  obtain ⟨i₀, hi₀⟩ := hi
  have hnorm_lt : lpNormVec 1 r < lpNormVec 1 r' := by
    rw [lpNormVec_one_eq, lpNormVec_one_eq]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [abs_of_pos (hr i), abs_of_pos (hr' i)]
      exact le_subsolverInfNextR (fun j ↦ (hr j).le) hε.le hM i
    · rw [abs_of_pos (hr i₀), abs_of_pos (hr' i₀)]
      exact lt_mul_of_one_lt_right (hr i₀) hi₀
  refine ⟨hnorm_lt, ?_⟩
  have hcoord : ∀ i : Fin n,
      M ^ 2 * (r' i - r i) = r i * x i ^ 2 * (1 - r i / r' i) := fun i ↦ by
    rcases eq_or_lt_of_le (one_le_subsolverInfGamma x hε.le hM i) with h1 | hgt
    · have hr'_eq : r' i = r i := by dsimp [r', x]; rw [subsolverInfNextR_apply, ← h1, mul_one]
      rw [hr'_eq, div_self (hr i).ne', sub_self, sub_self, mul_zero, mul_zero]
    · have hcond := (one_lt_subsolverInfGamma_iff hε hM i).mp hgt
      have hγ_eq : subsolverInfGamma x ε M i = x i ^ 2 / M ^ 2 := by
        rw [subsolverInfGamma_def]; simp only [hcond, ↓reduceIte]
      have hx_eq : x i ^ 2 = subsolverInfGamma x ε M i * M ^ 2 := by
        rw [hγ_eq, div_mul_cancel₀ _ (sq_pos_of_pos hM).ne']
      have hγ_pos : 0 < subsolverInfGamma x ε M i := by linarith
      have hr'_eq : r' i = r i * subsolverInfGamma x ε M i := rfl
      rw [hr'_eq, hx_eq]
      field_simp [(hr i).ne', hγ_pos.ne']
  have hsum_eq : M ^ 2 * (lpNormVec 1 r' - lpNormVec 1 r) =
      ∑ i : Fin n, r i * x i ^ 2 * (1 - r i / r' i) := by
    rw [lpNormVec_one_eq, lpNormVec_one_eq]
    have hr1 : ∑ i : Fin n, |r i| = ∑ i : Fin n, r i :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hr i)
    have hr'1 : ∑ i : Fin n, |r' i| = ∑ i : Fin n, r' i :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hr' i)
    rw [hr1, hr'1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i
  exact hsum_eq.le.trans (energy_sub_ge hr hr' hb)

/-- Case 1 primal validity for `q = 1`: if `∀ i, x i ^ 2 ≤ (1 + ε) * M ^ 2`, then
`lpInfNormVec x ≤ (1 + ε) * M`. -/
theorem subsolverInf_valid_rule {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ^ 2 ≤ (1 + ε) * M ^ 2) : lpInfNormVec x ≤ (1 + ε) * M := by
  refine lpInfNormVec_le_of_forall (mul_nonneg (by linarith) hM) fun i ↦ ?_
  have h1ε : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
  have hsq : |x i| ^ 2 ≤ ((1 + ε) * M) ^ 2 := by
    rw [sq_abs]
    calc x i ^ 2 ≤ (1 + ε) * M ^ 2 := hx i
      _ ≤ (1 + ε) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right h1ε (sq_nonneg M)
      _ = ((1 + ε) * M) ^ 2 := by ring
  nlinarith [abs_nonneg (x i), mul_nonneg (by linarith : 0 ≤ 1 + ε) hM]

/-- Explicit complexity bound `14 * ((1 / ε) ^ 2 + (n ^ (1 / 3) / ε) * log (n / ε))`
matching Remark 1.2 (`intro.tex:115`). -/
noncomputable def subsolverInfBound (n : ℕ) (ε : ℝ) : ℝ :=
  14 * ((1 / ε) ^ 2 + (n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε))

/-- Definitional formula for `subsolverInfBound`. -/
theorem subsolverInfBound_def (n : ℕ) (ε : ℝ) :
    subsolverInfBound n ε =
      14 * ((1 / ε) ^ 2 + (n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε)) := by rfl

/-- Step budget `⌈subsolverInfBound n ε⌉₊ + 1` for `runSubsolverInf`. -/
noncomputable def subsolverInfMaxSteps (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (subsolverInfBound n ε) + 1

/-- Definitional formula for `subsolverInfMaxSteps`. -/
theorem subsolverInfMaxSteps_def (n : ℕ) (ε : ℝ) :
    subsolverInfMaxSteps n ε = Nat.ceil (subsolverInfBound n ε) + 1 := by rfl

private lemma exp_one_lt_three_inf : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := 1) (by norm_num) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_succ, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_succ, one_pow, abs_one] at hb
  have hle := (abs_le.mp hb).2
  norm_num at hle
  linarith

private lemma three_fifths_lt_log_two_inf : (3 / 5 : ℝ) < Real.log 2 := by
  have hexp5 : Real.exp (3 / 5 : ℝ) ^ 5 < (2 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    exact (pow_lt_pow_left₀ exp_one_lt_three_inf (Real.exp_pos 1).le (by norm_num)).trans
      (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_pow_lt_pow_left₀ 5 (by norm_num) hexp5)

private lemma one_third_lt_log_n_div_eps {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2) : (1 / 3 : ℝ) < Real.log ((n : ℝ) / ε) := by
  have h13 : (1 / 3 : ℝ) < Real.log (3 / 2) := by
    have hexp3 : Real.exp (1 / 3 : ℝ) ^ 3 < (3 / 2 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [exp_one_lt_three_inf]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_pow_lt_pow_left₀ 3 (by norm_num) hexp3)
  have hsqrt5 : Real.sqrt 5 < 7 / 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h32_lt : (3 / 2 : ℝ) < 1 / ε := (lt_div_iff₀ hε).mpr (by nlinarith)
  have hle : (3 / 2 : ℝ) < (n : ℝ) / ε := by
    rw [show (n : ℝ) / ε = (n : ℝ) * (1 / ε) by ring]
    exact h32_lt.trans_le (le_mul_of_one_le_left (one_div_pos.mpr hε).le (by exact_mod_cast hn))
  exact h13.trans (Real.log_lt_log (by norm_num) hle)

private lemma eps_lt_one_of_le_phi_inf {ε : ℝ} (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2) : ε < 1 := by
  linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (5 : ℝ) < 3 ^ 2)]

/-- Explicit asymptotic upper bound on `subsolverInfMaxSteps n ε`
matching Remark 1.2 (`intro.tex:115`). -/
theorem subsolverInfMaxSteps_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2) : (subsolverInfMaxSteps n ε : ℝ) ≤
      16 * ((1 / ε) ^ 2 + (n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε)) := by
  have hlog_gt := one_third_lt_log_n_div_eps hn hε hε_hi
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / ε) := by linarith
  have h1ε_gt1 : 1 < 1 / ε := (one_lt_div hε).mpr (eps_lt_one_of_le_phi_inf hε_hi)
  have h1ε_sq : 1 < (1 / ε) ^ 2 := by nlinarith
  have hbound_nn : 0 ≤ subsolverInfBound n ε := by
    rw [subsolverInfBound_def]; positivity
  have hceil : (subsolverInfMaxSteps n ε : ℝ) < subsolverInfBound n ε + 2 := by
    rw [subsolverInfMaxSteps_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hbound_nn]
  have hterm_nn : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε) := by positivity
  rw [subsolverInfBound_def] at hceil
  linarith

private lemma log_one_add_eps_ge_half_inf {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1 : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
    rw [show (1 : ℝ) - (1 + ε)⁻¹ = ε / (1 + ε) by field_simp [(by linarith : 1 + ε ≠ 0)]; ring]
    exact div_le_div_of_nonneg_left hε (by linarith) (by linarith)
  exact h1.trans (Real.one_sub_inv_le_log_of_pos (by linarith))

private lemma iterInf_prod_gamma_le {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) {T_pre : ℕ}
    (h_enter : lpNormVec 1 (subsolverInfIterR A b ε M T_pre) ≤ 1 / ε)
    (i : Fin n) {s : Finset ℕ} (hs : ∀ t ∈ s, t < T_pre) :
    ∏ t ∈ s, subsolverInfIterGamma A b ε M t i ≤ (n : ℝ) / ε := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hiter : ∀ k : ℕ, ∀ tset : Finset ℕ, (∀ t ∈ tset, t < k) →
      subsolverInfIterR A b ε M 0 i * ∏ t ∈ tset, subsolverInfIterGamma A b ε M t i ≤
        subsolverInfIterR A b ε M k i := by
    intro k
    induction k with
    | zero =>
      intro tset ht
      obtain rfl := Finset.eq_empty_of_forall_notMem fun t h ↦ Nat.not_lt_zero t (ht t h)
      simp
    | succ k ih =>
      intro tset ht
      have hih := ih (tset.erase k) fun t h ↦
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (ht t (Finset.mem_erase.mp h).2))
          (Finset.mem_erase.mp h).1
      have hrk := subsolverInfIterR_pos (A := A) (b := b) hn hε.le hM k i
      have hγ1 : 1 ≤ subsolverInfIterGamma A b ε M k i := by
        rw [subsolverInfIterGamma_def]; exact one_le_subsolverInfGamma _ hε.le hM i
      rw [subsolverInfIterR_succ, subsolverInfNextR_apply, ← subsolverInfIterGamma_def]
      by_cases hmem : k ∈ tset
      · rw [← Finset.mul_prod_erase tset _ hmem,
          mul_comm (subsolverInfIterGamma A b ε M k i), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hih (zero_le_one.trans hγ1)
      · rw [Finset.erase_eq_of_notMem hmem] at hih
        exact hih.trans (le_mul_of_one_le_right hrk.le hγ1)
  have hprod := hiter T_pre s hs
  rw [subsolverInfIterR_zero, subsolverInfInit_apply] at hprod
  have hrT : subsolverInfIterR A b ε M T_pre i ≤ 1 / ε :=
    (abs_of_pos (subsolverInfIterR_pos hn hε.le hM T_pre i) ▸
      abs_apply_le_lpNormVec (p := 1) (by norm_num) (subsolverInfIterR A b ε M T_pre) i).trans
      h_enter
  have h2 := mul_le_mul_of_nonneg_left (hprod.trans hrT) hn_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_one_div] at h2

private lemma runSubsolverInfLoop_spec {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {ε M : ℝ} (hε : 0 < ε) (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2)
    (hM : 0 < M) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    ∀ (stepsLeft t loCount solves₀ : ℕ) (r sSum : Fin n → ℝ),
      r = subsolverInfIterR A b ε M t → loCount = (subsolverInfLoSet A b ε M t).card →
      sSum = ∑ k ∈ subsolverInfLoSet A b ε M t, subsolverInfIterX A b ε M k →
      (∀ k < t, ∃ i : Fin n, 1 < subsolverInfIterGamma A b ε M k i) →
      ((subsolverInfLoSet A b ε M t).Nonempty → (1 + ε) * M < lpInfNormVec
        (((subsolverInfLoSet A b ε M t).card : ℝ)⁻¹ •
          ∑ k ∈ subsolverInfLoSet A b ε M t, subsolverInfIterX A b ε M k)) →
      let res := runSubsolverInfLoop A b ε M stepsLeft r sSum loCount solves₀
      res.2 ≤ solves₀ + stepsLeft ∧
        (∀ x, res.1 = .primal x → A *ᵥ x = b ∧ lpInfNormVec x ≤ (1 + ε) * M) ∧
        (∀ rOut, res.1 = .dual rOut →
          (∀ i, 0 < rOut i) ∧ lpNormVec 1 rOut = 1 ∧ M ^ 2 / (1 + ε) ^ 2 ≤ energy A b rOut) ∧
        (res.1 = .incomplete → lpNormVec 1 (subsolverInfIterR A b ε M (t + stepsLeft)) ≤ 1 / ε ∧
          ((subsolverInfLoSet A b ε M (t + stepsLeft)).Nonempty → (1 + ε) * M < lpInfNormVec
            (((subsolverInfLoSet A b ε M (t + stepsLeft)).card : ℝ)⁻¹ •
              ∑ k ∈ subsolverInfLoSet A b ε M (t + stepsLeft), subsolverInfIterX A b ε M k))) := by
  intro stepsLeft
  have hdual : ∀ (t : ℕ) (r : Fin n → ℝ), r = subsolverInfIterR A b ε M t →
      1 / ε < lpNormVec 1 r → (∀ k < t, ∃ i : Fin n, 1 < subsolverInfIterGamma A b ε M k i) →
      (∀ i, 0 < ((lpNormVec 1 r)⁻¹ • r) i) ∧
        lpNormVec 1 ((lpNormVec 1 r)⁻¹ • r) = 1 ∧
        M ^ 2 / (1 + ε) ^ 2 ≤ energy A b ((lpNormVec 1 r)⁻¹ • r) := by
    intro t r hr hexit hne1
    have hnorm_pos : 0 < lpNormVec 1 (subsolverInfIterR A b ε M t) :=
      lt_of_lt_of_le (one_div_pos.mpr hε) (hr ▸ hexit).le
    have hinv : ∀ k < t, M ^ 2 * (lpNormVec 1 (subsolverInfIterR A b ε M (k + 1)) -
          lpNormVec 1 (subsolverInfIterR A b ε M k)) ≤
        energy A b (subsolverInfIterR A b ε M (k + 1)) -
          energy A b (subsolverInfIterR A b ε M k) := fun k hk ↦ by
      have hγ : ∃ i, 1 < subsolverInfGamma
          (energyMinimizer A b (subsolverInfIterR A b ε M k)) ε M i := by
        simpa only [subsolverInfIterGamma_def, subsolverInfIterX_def] using hne1 k hk
      simpa only [subsolverInfIterR_succ, subsolverInfIterX_def] using
        (subsolverInf_invariant hε hM (subsolverInfIterR_pos (A := A) (b := b) hn hε.le hM k)
          hb hγ).2
    have hc3 := subsolver_case3 (q := 1) le_rfl hε hε_hi t
      (fun i ↦ (subsolverInfIterR_pos hn hε.le hM 0 i).le)
      (by rw [subsolverInfIterR_zero]; exact lpNormVec_one_subsolverInfInit hn)
      hinv (hr ▸ hexit.le)
    subst hr
    exact ⟨fun i ↦ mul_pos (inv_pos.mpr hnorm_pos) (subsolverInfIterR_pos hn hε.le hM t i),
      hc3.2.2.1, hc3.2.2.2⟩
  induction stepsLeft with
  | zero =>
    intro t loCount solves₀ r sSum hr hlo hsSum hne1 hfail
    rw [runSubsolverInfLoop_zero]; dsimp only
    by_cases hexit : 1 / ε < lpNormVec 1 r <;> simp only [hexit, ↓reduceIte]
    · exact ⟨le_rfl, (fun _ h ↦ by cases h),
        (fun _ h ↦ by cases h; exact hdual t r hr hexit hne1), (fun h ↦ by cases h)⟩
    · exact ⟨le_rfl, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
        fun _ ↦ by simpa only [add_zero] using And.intro (hr ▸ not_lt.mp hexit) hfail⟩
  | succ k ih =>
    intro t loCount solves₀ r sSum hr hlo hsSum hne1 hfail
    rw [runSubsolverInfLoop_succ]; dsimp only
    by_cases hexit : 1 / ε < lpNormVec 1 r
    · simp only [hexit, ↓reduceIte]
      exact ⟨Nat.le_add_right _ _, (fun _ h ↦ by cases h),
        (fun _ h ↦ by cases h; exact hdual t r hr hexit hne1), (fun h ↦ by cases h)⟩
    · simp only [hexit, ↓reduceIte]
      have hr_pos : ∀ i, 0 < r i := hr ▸ subsolverInfIterR_pos hn hε.le hM t
      by_cases hcase1 : ∀ i, subsolverInfGamma (energyMinimizer A b r) ε M i = 1
      · simp only [eq_true hcase1, ↓reduceIte]
        refine ⟨by omega, fun x hx ↦ ?_, (fun _ h ↦ by cases h), (fun h ↦ by cases h)⟩
        cases hx
        refine ⟨mulVec_energyMinimizer hr_pos hb, subsolverInf_valid_rule hε.le hM.le fun i ↦ ?_⟩
        have hnot : ¬ (1 + ε) * M ^ 2 ≤ energyMinimizer A b r i ^ 2 := by
          rw [← one_lt_subsolverInfGamma_iff hε hM i, hcase1 i]; exact lt_irrefl 1
        exact (not_le.mp hnot).le
      · simp only [eq_false hcase1, ↓reduceIte]
        have hgt_ex : ∃ i : Fin n, 1 < subsolverInfIterGamma A b ε M t i := by
          by_contra hnot; push Not at hnot
          exact hcase1 fun i ↦ le_antisymm
            (by simpa only [hr, subsolverInfIterGamma_def, subsolverInfIterX_def] using hnot i)
            (one_le_subsolverInfGamma _ hε.le hM i)
        have hne1' : ∀ j < t + 1, ∃ i : Fin n, 1 < subsolverInfIterGamma A b ε M j i :=
          fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hne1 j) (fun h ↦ h ▸ hgt_ex)
        let cond := ∀ i, subsolverInfGamma (energyMinimizer A b r) ε M i ≤ subsolverInfThresh n
        let sSum' := if cond then sSum + energyMinimizer A b r else sSum
        let loCount' := if cond then loCount + 1 else loCount
        have hcond_iff : (∀ i, subsolverInfIterGamma A b ε M t i ≤ subsolverInfThresh n) ↔
            cond := by rw [subsolverInfIterGamma_def, subsolverInfIterX_def, ← hr]
        have ht_notmem : t ∉ subsolverInfLoSet A b ε M t := fun h ↦
          lt_irrefl t (mem_subsolverInfLoSet.mp h).1
        have hstate : loCount' = (subsolverInfLoSet A b ε M (t + 1)).card ∧
            sSum' = ∑ j ∈ subsolverInfLoSet A b ε M (t + 1), subsolverInfIterX A b ε M j := by
          have hloSet_eq : subsolverInfLoSet A b ε M (t + 1) =
              if cond then insert t (subsolverInfLoSet A b ε M t)
              else subsolverInfLoSet A b ε M t := by
            rw [subsolverInfLoSet_def, Finset.range_add_one, Finset.filter_insert,
              ← subsolverInfLoSet_def]
            by_cases hc : cond
            · simp only [eq_true hc, eq_true (hcond_iff.mpr hc), ↓reduceIte]
            · simp only [eq_false hc, eq_false (mt hcond_iff.mp hc), ↓reduceIte]
          by_cases hc : cond
          · simp only [loCount', sSum', hloSet_eq, eq_true hc, ↓reduceIte]
            exact ⟨by rw [Finset.card_insert_of_notMem ht_notmem, hlo],
              by rw [Finset.sum_insert ht_notmem, hsSum, hr, subsolverInfIterX_def, add_comm]⟩
          · simp only [loCount', sSum', hloSet_eq, eq_false hc, ↓reduceIte]
            exact ⟨hlo, hsSum⟩
        obtain ⟨hlo', hsSum'⟩ := hstate
        by_cases hcase2 : 0 < loCount' ∧
            lpInfNormVec ((loCount' : ℝ)⁻¹ • sSum') ≤ (1 + ε) * M
        · have hcase2' := hcase2; dsimp only [loCount', sSum', cond] at hcase2'
          simp only [eq_true hcase2', ↓reduceIte]
          refine ⟨by omega, fun x hx ↦ ?_, (fun _ h ↦ by cases h), (fun h ↦ by cases h)⟩
          cases hx; refine ⟨?_, hcase2.2⟩
          have hlo_pos : (loCount' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcase2.1.ne'
          change A *ᵥ ((loCount' : ℝ)⁻¹ • sSum') = b
          rw [hsSum', Matrix.mulVec_smul, show A *ᵥ ∑ j ∈ subsolverInfLoSet A b ε M (t + 1),
              subsolverInfIterX A b ε M j = ∑ j ∈ subsolverInfLoSet A b ε M (t + 1),
              A *ᵥ subsolverInfIterX A b ε M j from map_sum (Matrix.mulVecLin A) _ _,
            Finset.sum_congr rfl (fun j _ ↦ by
              rw [subsolverInfIterX_def]
              exact mulVec_energyMinimizer (subsolverInfIterR_pos hn hε.le hM j) hb :
              ∀ j ∈ subsolverInfLoSet A b ε M (t + 1), A *ᵥ subsolverInfIterX A b ε M j = b),
            Finset.sum_const, ← hlo', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            inv_mul_cancel₀ hlo_pos, one_smul]
        · have hcase2' := hcase2; dsimp only [loCount', sSum', cond] at hcase2'
          simp only [eq_false hcase2', ↓reduceIte]
          have hfail' : (subsolverInfLoSet A b ε M (t + 1)).Nonempty → (1 + ε) * M <
              lpInfNormVec (((subsolverInfLoSet A b ε M (t + 1)).card : ℝ)⁻¹ •
                ∑ j ∈ subsolverInfLoSet A b ε M (t + 1), subsolverInfIterX A b ε M j) := by
            intro hne'; rw [← hlo', ← hsSum']; by_contra hle
            exact hcase2 ⟨hlo' ▸ hne'.card_pos, not_lt.mp hle⟩
          have hih := ih (t + 1) loCount' (solves₀ + 1)
            (subsolverInfNextR r (energyMinimizer A b r) ε M) sSum'
            (by rw [hr, subsolverInfIterR_succ, subsolverInfIterX_def]) hlo' hsSum' hne1' hfail'
          dsimp only [loCount', sSum', cond] at hih
          rw [show (t + 1) + k = t + (k + 1) by omega] at hih
          exact ⟨hih.1.trans (by omega), hih.2.1, hih.2.2.1, hih.2.2.2⟩

private lemma hiSetInf_card_le_bound {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {ε M : ℝ} (hε : 0 < ε) (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2) (hM : 0 < M)
    {Tmax : ℕ} (hnorm_le : lpNormVec 1 (subsolverInfIterR A b ε M Tmax) ≤ 1 / ε) :
    ((subsolverInfHiSet A b ε M Tmax).card : ℝ) ≤
      9 * ((1 / ε) ^ 2 + (n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε1 : ε < 1 := eps_lt_one_of_le_phi_inf hε_hi
  have h1ε_gt1 : 1 < 1 / ε := (one_lt_div hε).mpr hε1
  have hlog_gt := one_third_lt_log_n_div_eps hn hε hε_hi
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · have hn1 : n = 1 := h1.symm
    subst hn1
    have hprod1 : (1 + ε) ^ (subsolverInfHiSet A b ε M Tmax).card ≤
        ∏ t ∈ subsolverInfHiSet A b ε M Tmax, subsolverInfIterGamma A b ε M t 0 := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun t ht ↦ ?_
      obtain ⟨_, i, hi⟩ := mem_subsolverInfHiSet.mp ht
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      rw [subsolverInfThresh_def, Nat.cast_one, Real.one_rpow] at hi
      rw [subsolverInfIterGamma_def] at hi ⊢
      exact one_plus_eps_le_subsolverInfGamma_of_one_lt hM hi
    have hle_div := hprod1.trans (iterInf_prod_gamma_le hn hε hM hnorm_le 0
      fun t ht ↦ (mem_subsolverInfHiSet.mp ht).1)
    have hlog := Real.log_le_log (pow_pos (by linarith) _) hle_div
    rw [Real.log_pow] at hlog
    have hcard_le : ((subsolverInfHiSet A b ε M Tmax).card : ℝ) ≤
        (2 / ε) * Real.log ((1 : ℝ) / ε) := by
      have h1 := (mul_le_mul_of_nonneg_left (log_one_add_eps_ge_half_inf hε.le hε1.le)
        (Nat.cast_nonneg _)).trans hlog
      exact ((le_div_iff₀ (by positivity)).mpr h1).trans_eq (by ring)
    have hlog_le : Real.log ((1 : ℝ) / ε) ≤ 1 / ε :=
      (Real.log_le_sub_one_of_pos (one_div_pos.mpr hε)).trans (by linarith [one_div_pos.mpr hε])
    have hL : 0 ≤ Real.log ((1 : ℝ) / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1.le)
    have hX : 0 ≤ ((1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log (((1 : ℕ) : ℝ) / ε) := by
      rw [Nat.cast_one]; positivity
    calc ((subsolverInfHiSet A b ε M Tmax).card : ℝ)
        ≤ (2 / ε) * Real.log ((1 : ℝ) / ε) := hcard_le
      _ ≤ (2 / ε) * (1 / ε) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 2 * (1 / ε) ^ 2 := by ring
      _ ≤ 9 * ((1 / ε) ^ 2 + ((1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / ε *
            Real.log (((1 : ℕ) : ℝ) / ε)) := by
          have h1ε_nn : 0 ≤ (1 / ε) ^ 2 := by positivity
          linarith
  · let S := subsolverInfThresh n
    have h2S : (3 / 2 : ℝ) ≤ S := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (subsolverInfThresh_pos hn).le ?_
      dsimp [S]; rw [subsolverInfThresh_def, ← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)),
        ← Real.rpow_mul hn_pos.le]
      norm_num
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
    have hS_sub : S / 3 ≤ S - 1 := by linarith
    have hstep : ∀ t ∈ Finset.range Tmax,
        (if t ∈ subsolverInfHiSet A b ε M Tmax then (S - 1) / (n : ℝ) else 0) ≤
          lpNormVec 1 (subsolverInfIterR A b ε M (t + 1)) -
            lpNormVec 1 (subsolverInfIterR A b ε M t) := fun t _ ↦ by
      have hr_pos := subsolverInfIterR_pos (A := A) (b := b) hn hε.le hM t
      have hr'_pos := subsolverInfIterR_pos (A := A) (b := b) hn hε.le hM (t + 1)
      rw [lpNormVec_one_eq, lpNormVec_one_eq,
        Finset.sum_congr rfl (fun i _ ↦ abs_of_pos (hr'_pos i)),
        Finset.sum_congr rfl (fun i _ ↦ abs_of_pos (hr_pos i)), ← Finset.sum_sub_distrib]
      have hterm_nn : ∀ i : Fin n, 0 ≤ subsolverInfIterR A b ε M (t + 1) i -
          subsolverInfIterR A b ε M t i := fun i ↦
        sub_nonneg.mpr (subsolverInfIterR_mono hn hε.le hM (Nat.le_succ t) i)
      split_ifs with hmem
      · obtain ⟨_, i₀, hi₀⟩ := mem_subsolverInfHiSet.mp hmem
        have hr0 : (n : ℝ)⁻¹ ≤ subsolverInfIterR A b ε M t i₀ := by
          simpa only [subsolverInfIterR_zero, subsolverInfInit_apply] using
            subsolverInfIterR_mono (A := A) (b := b) hn hε.le hM (Nat.zero_le t) i₀
        have hdiff : (S - 1) / (n : ℝ) ≤
            subsolverInfIterR A b ε M (t + 1) i₀ - subsolverInfIterR A b ε M t i₀ := by
          rw [subsolverInfIterR_succ, subsolverInfNextR_apply, ← subsolverInfIterGamma_def,
            show subsolverInfIterR A b ε M t i₀ * subsolverInfIterGamma A b ε M t i₀ -
              subsolverInfIterR A b ε M t i₀ =
              subsolverInfIterR A b ε M t i₀ * (subsolverInfIterGamma A b ε M t i₀ - 1) by ring,
            div_eq_mul_inv, mul_comm (S - 1)]
          exact mul_le_mul hr0 (by linarith) (by linarith) (hr_pos i₀).le
        exact hdiff.trans (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
      · exact Finset.sum_nonneg fun i _ ↦ hterm_nn i
    have hsum := Finset.sum_le_sum hstep
    have hinter : subsolverInfHiSet A b ε M Tmax ∩ Finset.range Tmax =
        subsolverInfHiSet A b ε M Tmax :=
      Finset.inter_eq_left.mpr fun t ht ↦ Finset.mem_range.mpr (mem_subsolverInfHiSet.mp ht).1
    rw [Finset.sum_ite_mem, Finset.inter_comm, hinter, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_range_sub (fun t ↦ lpNormVec 1 (subsolverInfIterR A b ε M t)) Tmax,
      subsolverInfIterR_zero, lpNormVec_one_subsolverInfInit hn] at hsum
    have hbound : ((subsolverInfHiSet A b ε M Tmax).card : ℝ) * ((S - 1) / (n : ℝ)) ≤ 1 / ε := by
      linarith
    have hcard_le : ((subsolverInfHiSet A b ε M Tmax).card : ℝ) ≤
        3 * (n : ℝ) ^ (1 / 3 : ℝ) / ε := by
      have hS3 : (n : ℝ) ^ (2 / 3 : ℝ) / 3 ≤ S - 1 := hS_sub
      have h1 : ((subsolverInfHiSet A b ε M Tmax).card : ℝ) *
          ((n : ℝ) ^ (2 / 3 : ℝ) / (3 * (n : ℝ))) ≤ 1 / ε := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hbound
        rw [show (n : ℝ) ^ (2 / 3 : ℝ) / (3 * (n : ℝ)) = ((n : ℝ) ^ (2 / 3 : ℝ) / 3) / n by
          ring]
        exact div_le_div_of_nonneg_right hS3 hn_pos.le
      have hn_eq : ((n : ℝ) ^ (2 / 3 : ℝ) / (3 * (n : ℝ))) * (3 * (n : ℝ) ^ (1 / 3 : ℝ)) = 1 := by
        have hsum : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = n := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [show ((n : ℝ) ^ (2 / 3 : ℝ) / (3 * (n : ℝ))) * (3 * (n : ℝ) ^ (1 / 3 : ℝ)) =
            ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) / n by ring, hsum,
          div_self hn_pos.ne']
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ))
      calc ((subsolverInfHiSet A b ε M Tmax).card : ℝ)
          = ((subsolverInfHiSet A b ε M Tmax).card : ℝ) *
              ((n : ℝ) ^ (2 / 3 : ℝ) / (3 * (n : ℝ))) * (3 * (n : ℝ) ^ (1 / 3 : ℝ)) := by
            rw [mul_assoc, hn_eq, mul_one]
        _ ≤ (1 / ε) * (3 * (n : ℝ) ^ (1 / 3 : ℝ)) := h2
        _ = 3 * (n : ℝ) ^ (1 / 3 : ℝ) / ε := by ring
    have hlog1 : 1 ≤ 3 * Real.log ((n : ℝ) / ε) := by linarith
    have h1ε_nn : 0 ≤ (1 / ε) ^ 2 := by positivity
    calc ((subsolverInfHiSet A b ε M Tmax).card : ℝ)
        ≤ 3 * ((n : ℝ) ^ (1 / 3 : ℝ) / ε) := hcard_le.trans_eq (by ring)
      _ ≤ 3 * ((n : ℝ) ^ (1 / 3 : ℝ) / ε) * (3 * Real.log ((n : ℝ) / ε)) :=
          le_mul_of_one_le_right (by positivity) hlog1
      _ = 9 * ((n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε)) := by ring
      _ ≤ 9 * ((1 / ε) ^ 2 + (n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε)) := by
          linarith

private lemma loSetInf_card_le_bound {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {ε M : ℝ} (hε : 0 < ε) (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2) (hM : 0 < M)
    {Tmax : ℕ} (hnorm_le : lpNormVec 1 (subsolverInfIterR A b ε M Tmax) ≤ 1 / ε)
    (hfail : (subsolverInfLoSet A b ε M Tmax).Nonempty → (1 + ε) * M < lpInfNormVec
      (((subsolverInfLoSet A b ε M Tmax).card : ℝ)⁻¹ •
        ∑ k ∈ subsolverInfLoSet A b ε M Tmax, subsolverInfIterX A b ε M k)) :
    ((subsolverInfLoSet A b ε M Tmax).card : ℝ) ≤
      5 * ((n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log ((n : ℝ) / ε) := by
    linarith [one_third_lt_log_n_div_eps hn hε hε_hi]
  let T'_lo := subsolverInfLoSet A b ε M Tmax
  rcases Finset.eq_empty_or_nonempty T'_lo with hemp | hne
  · change (T'_lo.card : ℝ) ≤ _; rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · have h_avg := hfail hne
    have hcard_pos : (0 : ℝ) < T'_lo.card := Nat.cast_pos.mpr hne.card_pos
    have hex_i : ∃ i : Fin n, (1 + ε) * M <
        |((T'_lo.card : ℝ)⁻¹ • ∑ t ∈ T'_lo, subsolverInfIterX A b ε M t) i| := by
      by_contra hnot; push Not at hnot
      exact not_le.mpr h_avg (lpInfNormVec_le_of_forall (mul_nonneg (by linarith) hM.le) hnot)
    obtain ⟨i, hi_avg⟩ := hex_i
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hi_avg
    let w : ℕ → ℝ := fun t ↦ if 1 < subsolverInfIterGamma A b ε M t i then
      Real.sqrt (subsolverInfIterGamma A b ε M t i) - 1 else 0
    have hw_coord : ∀ t : ℕ, |subsolverInfIterX A b ε M t i| / M ≤ (1 + ε / 2) + w t := fun t ↦ by
      have hγ_ge1 : 1 ≤ subsolverInfIterGamma A b ε M t i := by
        rw [subsolverInfIterGamma_def]; exact one_le_subsolverInfGamma _ hε.le hM i
      rcases eq_or_lt_of_le hγ_ge1 with h1 | hgt
      · have hnot : ¬ (1 + ε) * M ^ 2 ≤ subsolverInfIterX A b ε M t i ^ 2 := by
          rw [← one_lt_subsolverInfGamma_iff hε hM i, ← subsolverInfIterGamma_def]
          linarith
        have hsq : (|subsolverInfIterX A b ε M t i| / M) ^ 2 ≤ 1 + ε := by
          rw [div_pow, sq_abs]
          exact (div_le_iff₀ (sq_pos_of_pos hM)).mpr (not_le.mp hnot).le
        have hrt : |subsolverInfIterX A b ε M t i| / M ≤ Real.sqrt (1 + ε) :=
          (Real.sqrt_sq (div_nonneg (abs_nonneg _) hM.le)).symm.trans_le (Real.sqrt_le_sqrt hsq)
        have h1ε_rt : Real.sqrt (1 + ε) ≤ 1 + ε / 2 :=
          Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        have hw0 : w t = 0 := by dsimp [w]; split_ifs with h <;> [linarith; rfl]
        linarith
      · have hcond := (one_lt_subsolverInfGamma_iff hε hM i).mp
          (by simpa only [subsolverInfIterGamma_def] using hgt)
        have hγ_eq : subsolverInfIterGamma A b ε M t i =
            subsolverInfIterX A b ε M t i ^ 2 / M ^ 2 := by
          rw [subsolverInfIterGamma_def, subsolverInfGamma_def]; simp only [hcond, ↓reduceIte]
        have hx_eq : |subsolverInfIterX A b ε M t i| / M =
            Real.sqrt (subsolverInfIterGamma A b ε M t i) := by
          rw [hγ_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hM.le]
        have hw_eq : w t = Real.sqrt (subsolverInfIterGamma A b ε M t i) - 1 := by
          dsimp [w]; simp only [hgt, ↓reduceIte]
        linarith
    have hcert : (ε / 2) * T'_lo.card < ∑ t ∈ T'_lo.filter
        (fun t ↦ 1 < subsolverInfIterGamma A b ε M t i),
        (Real.sqrt (subsolverInfIterGamma A b ε M t i) - 1) := by
      have h1 : (1 + ε) * T'_lo.card < ∑ t ∈ T'_lo, |subsolverInfIterX A b ε M t i| / M := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos), inv_mul_eq_div,
          lt_div_iff₀ hcard_pos] at hi_avg
        have h2 : (1 + ε) * M * T'_lo.card < ∑ t ∈ T'_lo, |subsolverInfIterX A b ε M t i| :=
          hi_avg.trans_le (Finset.abs_sum_le_sum_abs _ _)
        rw [← Finset.sum_div]
        exact (lt_div_iff₀ hM).mpr (by linarith)
      have h2 : ∑ t ∈ T'_lo, |subsolverInfIterX A b ε M t i| / M ≤
          (1 + ε / 2) * T'_lo.card + ∑ t ∈ T'_lo, w t := by
        calc ∑ t ∈ T'_lo, |subsolverInfIterX A b ε M t i| / M
            ≤ ∑ t ∈ T'_lo, ((1 + ε / 2) + w t) := Finset.sum_le_sum fun t _ ↦ hw_coord t
          _ = (1 + ε / 2) * T'_lo.card + ∑ t ∈ T'_lo, w t := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hzero : ∑ t ∈ T'_lo.filter (fun t ↦ ¬ 1 < subsolverInfIterGamma A b ε M t i),
          w t = 0 := Finset.sum_eq_zero fun t ht ↦ by
        dsimp [w]; split_ifs with h <;> [exact absurd h (Finset.mem_filter.mp ht).2; rfl]
      have hw_sum : ∑ t ∈ T'_lo, w t =
          ∑ t ∈ T'_lo.filter (fun t ↦ 1 < subsolverInfIterGamma A b ε M t i),
            (Real.sqrt (subsolverInfIterGamma A b ε M t i) - 1) := by
        have hpart := Finset.sum_filter_add_sum_filter_not T'_lo
          (fun t ↦ 1 < subsolverInfIterGamma A b ε M t i) w
        rw [hzero, add_zero] at hpart
        rw [← hpart]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        dsimp [w]; simp only [(Finset.mem_filter.mp ht).2, ↓reduceIte]
      linarith
    let s := T'_lo.filter (fun t ↦ 1 < subsolverInfIterGamma A b ε M t i)
    let K := (ε / 2) * T'_lo.card
    have hK_pos : 0 < K := mul_pos (by positivity) hcard_pos
    have hs_ne : s.Nonempty := by
      by_contra hemp'; rw [Finset.not_nonempty_iff_eq_empty] at hemp'
      change K < ∑ t ∈ s, _ at hcert; rw [hemp', Finset.sum_empty] at hcert; linarith
    obtain ⟨t₀, ht₀⟩ := hs_ne; rw [Finset.mem_filter] at ht₀
    have hγ_t₀_le : subsolverInfIterGamma A b ε M t₀ i ≤ subsolverInfThresh n :=
      (mem_subsolverInfLoSet.mp ht₀.1).2 i
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
    · subst h1
      have hle1 := hγ_t₀_le; rw [subsolverInfThresh_def, Nat.cast_one, Real.one_rpow] at hle1
      linarith [ht₀.2]
    · let S := subsolverInfThresh n
      have hS_pos : 0 < S := subsolverInfThresh_pos hn
      have hlogS : (2 / 5 : ℝ) < Real.log S := by
        dsimp [S]; rw [subsolverInfThresh_def, Real.log_rpow hn_pos]
        have hle := Real.log_le_log (by norm_num) (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)
        linarith [three_fifths_lt_log_two_inf]
      have hS_half : Real.sqrt S = (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; dsimp [S]
        rw [subsolverInfThresh_def, ← Real.rpow_mul hn_pos.le]; norm_num
      have hterm_le : ∀ t ∈ s, Real.sqrt (subsolverInfIterGamma A b ε M t i) - 1 ≤
          (5 / 2) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (subsolverInfIterGamma A b ε M t i) := by
        intro t ht
        have hg_gt : 1 < subsolverInfIterGamma A b ε M t i := (Finset.mem_filter.mp ht).2
        have hg_pos : 0 < subsolverInfIterGamma A b ε M t i := lt_trans zero_lt_one hg_gt
        have hg_le : subsolverInfIterGamma A b ε M t i ≤ S :=
          (mem_subsolverInfLoSet.mp (Finset.mem_filter.mp ht).1).2 i
        let g := subsolverInfIterGamma A b ε M t i
        let U := Real.log S
        let u := Real.log g
        have hU_pos : 0 < U := lt_trans (by norm_num) hlogS
        have hu_nn : 0 ≤ u := Real.log_nonneg hg_gt.le
        have hu_le : u ≤ U := Real.log_le_log hg_pos hg_le
        let a := u / U
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (U / 2))
          (by linarith [(div_le_one hU_pos).mpr hu_le] : 0 ≤ 1 - a)
          (div_nonneg hu_nn hU_pos.le) (by ring : (1 - a) + a = 1)
        have hcomb : (1 - a) * 0 + a * (U / 2) = u / 2 := by
          dsimp [a]; field_simp [hU_pos.ne']; ring
        have hexp_u : Real.exp (u / 2) = Real.sqrt g := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hg_pos, mul_comm]; congr 1; ring
        have hexp_U : Real.exp (U / 2) = Real.sqrt S := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hS_pos, mul_comm]; congr 1; ring
        rw [smul_eq_mul, smul_eq_mul, hcomb, hexp_u, Real.exp_zero, hexp_U,
          smul_eq_mul, smul_eq_mul] at hconv
        have h1 : Real.sqrt g - 1 ≤ a * (Real.sqrt S - 1) := by linarith
        have hslope : (Real.sqrt S - 1) / U ≤ (5 / 2) * (n : ℝ) ^ (1 / 3 : ℝ) := by
          have hdiv1 : (Real.sqrt S - 1) / U ≤ (n : ℝ) ^ (1 / 3 : ℝ) / (2 / 5) :=
            div_le_div₀ (by positivity) (by linarith [hS_half]) (by norm_num) hlogS.le
          exact hdiv1.trans_eq (by ring)
        exact h1.trans ((by dsimp [a]; ring : a * (Real.sqrt S - 1) = ((Real.sqrt S - 1) / U) * u) ▸
          mul_le_mul_of_nonneg_right hslope hu_nn)
      have hsum_le : ∑ t ∈ s, (Real.sqrt (subsolverInfIterGamma A b ε M t i) - 1) ≤
          (5 / 2) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log ((n : ℝ) / ε) := by
        have h1 := Finset.sum_le_sum hterm_le
        rw [← Finset.mul_sum] at h1
        have hprod_pos : 0 < ∏ t ∈ s, subsolverInfIterGamma A b ε M t i :=
          Finset.prod_pos fun t ht ↦ lt_trans zero_lt_one (Finset.mem_filter.mp ht).2
        have hprod_ub := iterInf_prod_gamma_le (s := s) hn hε hM hnorm_le i
          fun t ht ↦ (mem_subsolverInfLoSet.mp (Finset.mem_filter.mp ht).1).1
        have hlog_eq : ∑ t ∈ s, Real.log (subsolverInfIterGamma A b ε M t i) =
            Real.log (∏ t ∈ s, subsolverInfIterGamma A b ε M t i) :=
          (Real.log_prod fun t ht ↦
            (lt_trans zero_lt_one (Finset.mem_filter.mp ht).2).ne').symm
        have hlog_le : Real.log (∏ t ∈ s, subsolverInfIterGamma A b ε M t i) ≤
            Real.log ((n : ℝ) / ε) := Real.log_le_log hprod_pos hprod_ub
        rw [hlog_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
      have hK_le : K ≤ (5 / 2) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log ((n : ℝ) / ε) :=
        hcert.le.trans hsum_le
      have hmul2 := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 2 / ε)
      have hlhs : (2 / ε) * K = (T'_lo.card : ℝ) := by dsimp [K]; field_simp [hε.ne']
      exact (hlhs ▸ hmul2).trans_eq (by ring)

/-- Final convergence and correctness guarantee for the `q = 1` subsolver
(Remark 1.2, `intro.tex:114-117`). -/
theorem subsolverInf_guarantee {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {ε M : ℝ} (hε : 0 < ε) (hε_hi : ε ≤ (Real.sqrt 5 - 1) / 2)
    (hM : 0 < M) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    let Tmax := subsolverInfMaxSteps n ε
    let out := runSubsolverInf A b ε M Tmax
    subsolverInfSolveCount A b ε M Tmax ≤ Tmax ∧ (out = SubsolverOutcome.incomplete → False) ∧
      (∀ x, out = SubsolverOutcome.primal x → A *ᵥ x = b ∧ lpInfNormVec x ≤ (1 + ε) * M) ∧
      (∀ r, out = SubsolverOutcome.dual r →
        (∀ i, 0 < r i) ∧ lpNormVec 1 r = 1 ∧ M ^ 2 / (1 + ε) ^ 2 ≤ energy A b r) := by
  intro Tmax out
  have hspec := runSubsolverInfLoop_spec hn hε hε_hi hM hb Tmax 0 0 0 (subsolverInfInit n) 0
    (subsolverInfIterR_zero A b ε M).symm (by simp [subsolverInfLoSet_def])
    (by simp [subsolverInfLoSet_def]) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    (fun h ↦ by simp [subsolverInfLoSet_def] at h)
  rw [zero_add] at hspec; dsimp only [out]; rw [runSubsolverInf_def, subsolverInfSolveCount_def]
  refine ⟨hspec.1, ?_, hspec.2.1, hspec.2.2.1⟩
  intro hinc; obtain ⟨hnorm_le, hfail⟩ := hspec.2.2.2 hinc
  have hhi_le := hiSetInf_card_le_bound hn hε hε_hi hM hnorm_le
  have hlo_le := loSetInf_card_le_bound hn hε hε_hi hM hnorm_le hfail
  have hpart : Tmax = (subsolverInfHiSet A b ε M Tmax).card +
      (subsolverInfLoSet A b ε M Tmax).card := by
    have heq : Finset.range Tmax =
        subsolverInfHiSet A b ε M Tmax ∪ subsolverInfLoSet A b ε M Tmax := by
      ext t; simp only [Finset.mem_union, mem_subsolverInfHiSet, mem_subsolverInfLoSet,
        Finset.mem_range]
      exact ⟨fun ht ↦ if h : ∀ i, subsolverInfIterGamma A b ε M t i ≤ subsolverInfThresh n
          then Or.inr ⟨ht, h⟩ else Or.inl ⟨ht, (not_forall.mp h).imp fun _ hi ↦ not_le.mp hi⟩,
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (subsolverInfHiSet A b ε M Tmax)
        (subsolverInfLoSet A b ε M Tmax) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      obtain ⟨_, i, hi⟩ := mem_subsolverInfHiSet.mp ht1
      linarith [(mem_subsolverInfLoSet.mp ht2).2 i]
    conv_lhs => rw [← Finset.card_range Tmax, heq, Finset.card_union_of_disjoint hdisj]
  have hTmax_le : (Tmax : ℝ) ≤ subsolverInfBound n ε := by
    have h1 : (Tmax : ℝ) = ((subsolverInfHiSet A b ε M Tmax).card : ℝ) +
        ((subsolverInfLoSet A b ε M Tmax).card : ℝ) := by exact_mod_cast hpart
    have h1ε_nn : 0 ≤ (1 / ε) ^ 2 := by positivity
    rw [subsolverInfBound_def]; linarith
  have hTmax_gt : subsolverInfBound n ε < (Tmax : ℝ) := by
    dsimp [Tmax]; rw [subsolverInfMaxSteps_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (subsolverInfBound n ε)]
  linarith

end SubsolverInfGuarantee

/-! ### 4. Outer Binary Search (`solveLpInf`) and Non-Vacuity Witness -/

section SolveLpInf

variable {d n : ℕ}

/-- Lower integer exponent `L` for binary search over `[‖x^(0)‖₂ / √n, ‖x^(0)‖₂]`. -/
noncomputable def lpInfLower (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (δ : ℝ) : ℤ :=
  Int.floor (Real.log (lpNormVec 2 (initL2Sol A b) / Real.sqrt n) / Real.log (1 + δ))

/-- Definitional formula for `lpInfLower`. -/
theorem lpInfLower_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (δ : ℝ) :
    lpInfLower A b δ =
      Int.floor (Real.log (lpNormVec 2 (initL2Sol A b) / Real.sqrt n) / Real.log (1 + δ)) := by
  rfl

/-- Upper integer exponent `U` for binary search over `[‖x^(0)‖₂ / √n, ‖x^(0)‖₂]`. -/
noncomputable def lpInfUpper (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (δ : ℝ) : ℤ :=
  Int.ceil (Real.log (lpNormVec 2 (initL2Sol A b)) / Real.log (1 + δ))

/-- Definitional formula for `lpInfUpper`. -/
theorem lpInfUpper_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (δ : ℝ) :
    lpInfUpper A b δ =
      Int.ceil (Real.log (lpNormVec 2 (initL2Sol A b)) / Real.log (1 + δ)) := by rfl

/-- Binary search loop for Remark 1.2 (`p = ∞`), returning `(bestX, subproblems, totalSolves)`. -/
noncomputable def solveLpInfLoop (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (δ : ℝ) :
    ℕ → ℤ → ℤ → (Fin n → ℝ) → ℕ → ℕ → (Fin n → ℝ) × ℕ × ℕ
  | 0, _, _, bestX, subs, solves => (bestX, subs, solves)
  | k + 1, L, U, bestX, subs, solves =>
    if L < U then
      let P : ℤ := (L + U) / 2
      let M : ℝ := (1 + δ) ^ P
      let budget := subsolverInfMaxSteps n δ
      let out := runSubsolverInf A b δ M budget
      let solves' := solves + subsolverInfSolveCount A b δ M budget
      match out with
      | .primal x' => solveLpInfLoop A b δ k L P x' (subs + 1) solves'
      | .dual _ => solveLpInfLoop A b δ k (P + 1) U bestX (subs + 1) solves'
      | .incomplete => (bestX, subs + 1, solves')
    else (bestX, subs, solves)

/-- Zero-fuel clause of `solveLpInfLoop`. -/
theorem solveLpInfLoop_zero (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (δ : ℝ)
    (L U : ℤ) (bestX : Fin n → ℝ) (subs solves : ℕ) :
    solveLpInfLoop A b δ 0 L U bestX subs solves = (bestX, subs, solves) := by rfl

/-- Step clause of `solveLpInfLoop`. -/
theorem solveLpInfLoop_succ (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (δ : ℝ) (k : ℕ)
    (L U : ℤ) (bestX : Fin n → ℝ) (subs solves : ℕ) :
    solveLpInfLoop A b δ (k + 1) L U bestX subs solves =
      if L < U then
        let P : ℤ := (L + U) / 2
        let M : ℝ := (1 + δ) ^ P
        let budget := subsolverInfMaxSteps n δ
        let out := runSubsolverInf A b δ M budget
        let solves' := solves + subsolverInfSolveCount A b δ M budget
        match out with
        | .primal x' => solveLpInfLoop A b δ k L P x' (subs + 1) solves'
        | .dual _ => solveLpInfLoop A b δ k (P + 1) U bestX (subs + 1) solves'
        | .incomplete => (bestX, subs + 1, solves')
      else (bestX, subs, solves) := by rfl

/-- Remark 1.2 solver for `min_{Ax=b} ‖x‖_∞` to `(1 + ε)` accuracy (`δ = ε / 4`). -/
noncomputable def solveLpInf (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (ε : ℝ) : (Fin n → ℝ) × ℕ × ℕ :=
  if n = 0 then (0, 0, 0)
  else
    let x0 := initL2Sol A b
    if x0 = 0 then (0, 0, 1)
    else
      let δ := ε / 4
      let L := lpInfLower A b δ
      let U := lpInfUpper A b δ
      let fuel := Nat.log2 (U - L).toNat + 1
      solveLpInfLoop A b δ fuel L U x0 0 1

private lemma one_add_quarter_cube_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 + ε / 4) ^ 3 ≤ 1 + ε := by
  nlinarith [sq_nonneg ε]

private lemma quarter_le_phi_inf {ε : ℝ} (hε1 : ε ≤ 1) :
    ε / 4 ≤ (Real.sqrt 5 - 1) / 2 := by
  have hrt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

private lemma solveLpInfLoop_spec {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ_hi : δ ≤ (Real.sqrt 5 - 1) / 2)
    (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    ∀ (fuel : ℕ) (L U : ℤ) (bestX : Fin n → ℝ) (subs solves : ℕ),
      L ≤ U → (1 + δ) ^ (L - 2 : ℤ) ≤ lpInfMinVal A b →
      A *ᵥ bestX = b → lpInfNormVec bestX ≤ (1 + δ) ^ (U + 1 : ℤ) →
      (U - L).toNat < 2 ^ fuel →
      let res := solveLpInfLoop A b δ fuel L U bestX subs solves
      A *ᵥ res.1 = b ∧ lpInfNormVec res.1 ≤ (1 + δ) ^ (3 : ℕ) * lpInfMinVal A b ∧
        subs ≤ res.2.1 ∧ res.2.1 ≤ subs + fuel ∧
        res.2.2 ≤ solves + (res.2.1 - subs) * subsolverInfMaxSteps n δ := by
  intro fuel
  induction fuel with
  | zero =>
    intro L U bestX subs solves hLU hL hfeas hU hpow
    rw [solveLpInfLoop_zero]
    have hLU_eq : L = U := by omega
    subst hLU_eq
    have h1δ : 0 < 1 + δ := by linarith
    have hpow_eq : (1 + δ) ^ (L + 1 : ℤ) = (1 + δ) ^ (3 : ℕ) * (1 + δ) ^ (L - 2 : ℤ) := by
      have hexp : (L + 1 : ℤ) = (3 : ℕ) + (L - 2) := by omega
      rw [hexp, zpow_add₀ h1δ.ne', zpow_natCast]
    refine ⟨hfeas, hU.trans (hpow_eq ▸ mul_le_mul_of_nonneg_left hL (by positivity)),
      le_rfl, le_rfl, by simp⟩
  | succ k ih =>
    intro L U bestX subs solves hLU hL hfeas hU hpow
    rw [solveLpInfLoop_succ]
    split_ifs with hlt
    · dsimp only
      let P : ℤ := (L + U) / 2
      let M : ℝ := (1 + δ) ^ P
      have h1δ : 0 < 1 + δ := by linarith
      have hM : 0 < M := zpow_pos h1δ P
      have hsub := subsolverInf_guarantee hn hδ hδ_hi hM hb
      cases hout : runSubsolverInf A b δ M (subsolverInfMaxSteps n δ) with
      | primal x' =>
        dsimp only
        obtain ⟨hx'_feas, hx'_norm⟩ := hsub.2.2.1 x' hout
        have hLP : L ≤ P := by omega
        have hUP : (P - L).toNat < 2 ^ k := by omega
        have hx'_U : lpInfNormVec x' ≤ (1 + δ) ^ (P + 1 : ℤ) := by
          refine hx'_norm.trans_eq ?_
          rw [zpow_add₀ h1δ.ne', zpow_one, mul_comm]
        have hrec := ih L P x' (subs + 1) (solves + subsolverInfSolveCount A b δ M
          (subsolverInfMaxSteps n δ)) hLP hL hx'_feas hx'_U hUP
        dsimp only [P, M] at hrec
        have hsc : subsolverInfSolveCount A b δ ((1 + δ) ^ ((L + U) / 2))
            (subsolverInfMaxSteps n δ) ≤ subsolverInfMaxSteps n δ := hsub.1
        have hsubs_ge := hrec.2.2.1
        refine ⟨hrec.1, hrec.2.1, Nat.le_trans (Nat.le_succ _) hsubs_ge,
          hrec.2.2.2.1.trans (by omega), ?_⟩
        set res' := solveLpInfLoop A b δ k L ((L + U) / 2) x' (subs + 1)
          (solves + subsolverInfSolveCount A b δ ((1 + δ) ^ ((L + U) / 2))
            (subsolverInfMaxSteps n δ))
        have hmul_eq : res'.2.1 - subs = (res'.2.1 - (subs + 1)) + 1 := by omega
        calc res'.2.2 ≤ solves + subsolverInfSolveCount A b δ ((1 + δ) ^ ((L + U) / 2))
              (subsolverInfMaxSteps n δ) + (res'.2.1 - (subs + 1)) * subsolverInfMaxSteps n δ :=
            hrec.2.2.2.2
          _ ≤ solves + subsolverInfMaxSteps n δ +
              (res'.2.1 - (subs + 1)) * subsolverInfMaxSteps n δ := by gcongr
          _ = solves + (res'.2.1 - subs) * subsolverInfMaxSteps n δ := by
            rw [hmul_eq, Nat.add_mul, Nat.one_mul]; omega
      | dual r' =>
        dsimp only
        obtain ⟨hr'_pos, hr'_norm, hr'_en⟩ := hsub.2.2.2 r' hout
        have hr'_ne : r' ≠ 0 := fun h ↦ absurd (congrFun h ⟨0, hn⟩) (hr'_pos ⟨0, hn⟩).ne'
        have hwd := weak_duality_lp_inf (fun i ↦ (hr'_pos i).le) hr'_ne hb
        rw [hr'_norm, div_one] at hwd
        have hM_le : M / (1 + δ) ≤ lpInfMinVal A b := by
          have hsq : (M / (1 + δ)) ^ 2 ≤ lpInfMinVal A b ^ 2 := by
            rw [div_pow]; exact hr'_en.trans hwd
          nlinarith [div_nonneg hM.le h1δ.le, lpInfMinVal_nonneg A b]
        have hP1U : P + 1 ≤ U := by omega
        have hL' : (1 + δ) ^ (P + 1 - 2 : ℤ) ≤ lpInfMinVal A b := by
          have heq : (1 + δ) ^ (P + 1 - 2 : ℤ) = M / (1 + δ) := by
            dsimp [M]; rw [show (P + 1 - 2 : ℤ) = P - 1 by omega, zpow_sub₀ h1δ.ne', zpow_one]
          exact heq ▸ hM_le
        have hUP : (U - (P + 1)).toNat < 2 ^ k := by omega
        have hrec := ih (P + 1) U bestX (subs + 1) (solves + subsolverInfSolveCount A b δ M
          (subsolverInfMaxSteps n δ)) hP1U hL' hfeas hU hUP
        dsimp only [P, M] at hrec
        have hsc : subsolverInfSolveCount A b δ ((1 + δ) ^ ((L + U) / 2))
            (subsolverInfMaxSteps n δ) ≤ subsolverInfMaxSteps n δ := hsub.1
        have hsubs_ge := hrec.2.2.1
        refine ⟨hrec.1, hrec.2.1, Nat.le_trans (Nat.le_succ _) hsubs_ge,
          hrec.2.2.2.1.trans (by omega), ?_⟩
        set res' := solveLpInfLoop A b δ k ((L + U) / 2 + 1) U bestX (subs + 1)
          (solves + subsolverInfSolveCount A b δ ((1 + δ) ^ ((L + U) / 2))
            (subsolverInfMaxSteps n δ))
        have hmul_eq : res'.2.1 - subs = (res'.2.1 - (subs + 1)) + 1 := by omega
        calc res'.2.2 ≤ solves + subsolverInfSolveCount A b δ ((1 + δ) ^ ((L + U) / 2))
              (subsolverInfMaxSteps n δ) + (res'.2.1 - (subs + 1)) * subsolverInfMaxSteps n δ :=
            hrec.2.2.2.2
          _ ≤ solves + subsolverInfMaxSteps n δ +
              (res'.2.1 - (subs + 1)) * subsolverInfMaxSteps n δ := by gcongr
          _ = solves + (res'.2.1 - subs) * subsolverInfMaxSteps n δ := by
            rw [hmul_eq, Nat.add_mul, Nat.one_mul]; omega
      | incomplete => exact absurd hout hsub.2.1
    · have hLU_eq : L = U := by omega
      subst hLU_eq
      have h1δ : 0 < 1 + δ := by linarith
      have hpow_eq : (1 + δ) ^ (L + 1 : ℤ) = (1 + δ) ^ (3 : ℕ) * (1 + δ) ^ (L - 2 : ℤ) := by
        have hexp : (L + 1 : ℤ) = (3 : ℕ) + (L - 2) := by omega
        rw [hexp, zpow_add₀ h1δ.ne', zpow_natCast]
      refine ⟨hfeas, hU.trans (hpow_eq ▸ mul_le_mul_of_nonneg_left hL (by positivity)),
        le_rfl, Nat.le_add_right _ _, by simp⟩

private lemma subsolverInfMaxSteps_quarter_le {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (subsolverInfMaxSteps n (ε / 4) : ℝ) ≤
      512 * ((1 / ε) ^ 2 + (n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε)) := by
  have hδ : 0 < ε / 4 := by positivity
  have hbase := subsolverInfMaxSteps_le hn hδ (quarter_le_phi_inf hε1)
  have h1δ_sq : (1 / (ε / 4)) ^ 2 = 16 * (1 / ε) ^ 2 := by ring
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · have hn1 : n = 1 := h1.symm; subst hn1
    have hlog_le : Real.log (4 / ε) ≤ 4 / ε :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith [one_div_pos.mpr hε])
    have hterm : ((1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / (ε / 4) * Real.log (((1 : ℕ) : ℝ) / (ε / 4)) ≤
        16 * (1 / ε) ^ 2 := by
      rw [Nat.cast_one, Real.one_rpow, show 1 / (ε / 4) = 4 / ε by ring]
      calc (4 / ε) * Real.log (4 / ε)
          ≤ (4 / ε) * (4 / ε) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 16 * (1 / ε) ^ 2 := by ring
    have hlog_nn : 0 ≤ ((1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log (((1 : ℕ) : ℝ) / ε) := by
      rw [Nat.cast_one, Real.one_rpow]
      exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hε).mpr hε1))
    linarith
  · have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [three_fifths_lt_log_two_inf]
    have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h2_le_div : (2 : ℝ) ≤ (n : ℝ) / ε :=
      (by exact_mod_cast hn2 : (2 : ℝ) ≤ n).trans (le_div_self (by positivity) hε hε1)
    have hlog_nε : 1 / 2 < Real.log ((n : ℝ) / ε) :=
      hlog2_gt.trans_le (Real.log_le_log (by norm_num) h2_le_div)
    have hlog_4 : Real.log 4 ≤ 4 * Real.log ((n : ℝ) / ε) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    have hlog_div : Real.log ((n : ℝ) / (ε / 4)) ≤ 5 * Real.log ((n : ℝ) / ε) := by
      rw [show (n : ℝ) / (ε / 4) = 4 * ((n : ℝ) / ε) by ring,
        Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hterm : (n : ℝ) ^ (1 / 3 : ℝ) / (ε / 4) * Real.log ((n : ℝ) / (ε / 4)) ≤
        20 * ((n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε)) := by
      rw [show (n : ℝ) ^ (1 / 3 : ℝ) / (ε / 4) = 4 * ((n : ℝ) ^ (1 / 3 : ℝ) / ε) by ring]
      exact (mul_le_mul_of_nonneg_left hlog_div (by positivity)).trans_eq (by ring)
    have h1ε_nn : 0 ≤ (1 / ε) ^ 2 := by positivity
    have hX_nn : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε) := by
      have hL : 0 ≤ Real.log ((n : ℝ) / ε) := by linarith
      positivity
    linarith

/-- Remark 1.2 binary-search guarantee (`intro.tex:114-117`): for `0 < n`, `0 < ε ≤ 1`, and
`∃ x, A *ᵥ x = b`, `solveLpInf A b ε` returns `(xOut, subs, solves)` with `A *ᵥ xOut = b`,
`lpInfNormVec xOut ≤ (1 + ε) * lpInfMinVal A b`, `solves ≤ 1 + subs * subsolverInfMaxSteps`,
`subs ≤ 2 * (log (log n + 2) + log (1 / ε)) + 6`, and
`subsolverInfMaxSteps n (ε / 4) ≤ 512 * ((1 / ε) ^ 2 + (n ^ (1 / 3) / ε) * log (n / ε))`. -/
theorem solveLpInf_guarantee {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : ∃ x : Fin n → ℝ, A *ᵥ x = b) :
    let res := solveLpInf A b ε
    let δ := ε / 4
    A *ᵥ res.1 = b ∧ lpInfNormVec res.1 ≤ (1 + ε) * lpInfMinVal A b ∧
      res.2.2 ≤ 1 + res.2.1 * subsolverInfMaxSteps n δ ∧
      (initL2Sol A b ≠ 0 →
        (res.2.1 : ℝ) ≤ 2 * (Real.log (Real.log n + 2) + Real.log (1 / ε)) + 6) ∧
      (subsolverInfMaxSteps n δ : ℝ) ≤
        512 * ((1 / ε) ^ 2 + (n : ℝ) ^ (1 / 3 : ℝ) / ε * Real.log ((n : ℝ) / ε)) := by
  intro res δ
  have hδ : 0 < δ := by positivity
  have hδ_hi : δ ≤ (Real.sqrt 5 - 1) / 2 := quarter_le_phi_inf hε1
  have h1δ_gt1 : 1 < 1 + δ := by linarith
  have hlog1δ_pos : 0 < Real.log (1 + δ) := Real.log_pos h1δ_gt1
  have hstep_le := subsolverInfMaxSteps_quarter_le hn hε hε1
  rw [show res = solveLpInf A b ε from rfl, solveLpInf]
  simp only [hn.ne', ↓reduceIte]
  by_cases hx0 : initL2Sol A b = 0
  · refine ⟨?_, ?_, ?_, fun h ↦ absurd hx0 h, hstep_le⟩
    · simp only [hx0, ↓reduceIte]
      simpa only [hx0] using (mulVec_initL2Sol hb).1
    · simp only [hx0, ↓reduceIte]
      rw [show lpInfNormVec (0 : Fin n → ℝ) = 0 from by simp [lpInfNormVec_eq_iSup]]
      exact mul_nonneg (by linarith) (lpInfMinVal_nonneg A b)
    · simp only [hx0, ↓reduceIte]; omega
  · simp only [hx0, ↓reduceIte]
    have hx0_feas := (mulVec_initL2Sol hb).1
    have hrange := init_norm_range_inf hb
    have hnorm0_pos : 0 < lpNormVec 2 (initL2Sol A b) := (lpNormVec_pos_iff 2 _).mpr hx0
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hlo_pos : 0 < lpNormVec 2 (initL2Sol A b) / Real.sqrt n := div_pos hnorm0_pos hsqrt_pos
    have h1n : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hlo_le_hi : lpNormVec 2 (initL2Sol A b) / Real.sqrt n ≤ lpNormVec 2 (initL2Sol A b) :=
      div_le_self hnorm0_pos.le h1n
    let L := lpInfLower A b δ
    let U := lpInfUpper A b δ
    let fuel := Nat.log2 (U - L).toNat + 1
    have hlog_le : Real.log (lpNormVec 2 (initL2Sol A b) / Real.sqrt n) / Real.log (1 + δ) ≤
        Real.log (lpNormVec 2 (initL2Sol A b)) / Real.log (1 + δ) :=
      div_le_div_of_nonneg_right (Real.log_le_log hlo_pos hlo_le_hi) hlog1δ_pos.le
    have hLU : L ≤ U := Int.cast_le.mp ((Int.floor_le _).trans (hlog_le.trans (Int.le_ceil _)))
    have hL_pow : (1 + δ) ^ (L : ℝ) ≤ lpNormVec 2 (initL2Sol A b) / Real.sqrt n := by
      have h1 : (L : ℝ) * Real.log (1 + δ) ≤ Real.log (lpNormVec 2 (initL2Sol A b) / Real.sqrt n) :=
        (le_div_iff₀ hlog1δ_pos).mp (Int.floor_le _)
      rw [← Real.exp_log hlo_pos, Real.rpow_def_of_pos (by linarith), mul_comm]
      exact Real.exp_le_exp.mpr h1
    have hL_inv : (1 + δ) ^ (L - 2 : ℤ) ≤ lpInfMinVal A b := by
      have hpow_le : (1 + δ) ^ (L - 2 : ℤ) ≤ (1 + δ) ^ (L : ℤ) :=
        zpow_le_zpow_right₀ h1δ_gt1.le (by omega)
      rw [← Real.rpow_intCast _ L] at hpow_le
      exact hpow_le.trans (hL_pow.trans hrange.1)
    have hU_pow : lpNormVec 2 (initL2Sol A b) ≤ (1 + δ) ^ (U : ℝ) := by
      have h1 : Real.log (lpNormVec 2 (initL2Sol A b)) ≤ (U : ℝ) * Real.log (1 + δ) :=
        (div_le_iff₀ hlog1δ_pos).mp (Int.le_ceil _)
      rw [← Real.exp_log hnorm0_pos, Real.rpow_def_of_pos (by linarith), mul_comm]
      exact Real.exp_le_exp.mpr h1
    have hU_feas_norm : lpInfNormVec (initL2Sol A b) ≤ (1 + δ) ^ (U + 1 : ℤ) := by
      have h1 : lpInfNormVec (initL2Sol A b) ≤ lpNormVec 2 (initL2Sol A b) :=
        lpInfNormVec_le_of_forall (lpNormVec_nonneg _ _) fun i ↦
          abs_apply_le_lpNormVec (by norm_num) (initL2Sol A b) i
      have hpow_le : (1 + δ) ^ (U : ℤ) ≤ (1 + δ) ^ (U + 1 : ℤ) :=
        zpow_le_zpow_right₀ h1δ_gt1.le (by omega)
      rw [← Real.rpow_intCast _ U] at hpow_le
      exact h1.trans (hU_pow.trans hpow_le)
    have hpow_fuel : (U - L).toNat < 2 ^ fuel := Nat.lt_log2_self
    have hspec := solveLpInfLoop_spec hn hδ hδ_hi hb fuel L U (initL2Sol A b) 0 1 hLU hL_inv
      hx0_feas hU_feas_norm hpow_fuel
    refine ⟨hspec.1, hspec.2.1.trans (mul_le_mul_of_nonneg_right
      (one_add_quarter_cube_le hε.le hε1) (lpInfMinVal_nonneg A b)), ?_, fun _ ↦ ?_, hstep_le⟩
    · simpa only [Nat.sub_zero] using hspec.2.2.2.2
    · have hsubs_le : ((solveLpInfLoop A b δ fuel L U (initL2Sol A b) 0 1).2.1 : ℝ) ≤ fuel := by
        exact_mod_cast (by simpa only [zero_add] using hspec.2.2.2.1)
      have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have hlog_eps_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1)
      have hlog_inner : 0 ≤ Real.log (Real.log n + 2) :=
        Real.log_nonneg (by linarith)
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [three_fifths_lt_log_two_inf]
      rcases Nat.eq_zero_or_pos (U - L).toNat with hD0 | hD_pos
      · have hfuel1 : (fuel : ℝ) = 1 := by simp [fuel, hD0]
        linarith
      · have hD_cast : ((U - L).toNat : ℝ) = (U : ℝ) - (L : ℝ) := by
          have h0 : (0 : ℤ) ≤ U - L := sub_nonneg.mpr hLU
          exact_mod_cast Int.toNat_of_nonneg h0
        have hL_gt : Real.log (lpNormVec 2 (initL2Sol A b) / Real.sqrt n) /
            Real.log (1 + δ) - 1 < (L : ℝ) := Int.sub_one_lt_floor _
        have hU_lt : (U : ℝ) < Real.log (lpNormVec 2 (initL2Sol A b)) /
            Real.log (1 + δ) + 1 := Int.ceil_lt_add_one _
        have hlog_sub : Real.log (lpNormVec 2 (initL2Sol A b)) -
            Real.log (lpNormVec 2 (initL2Sol A b) / Real.sqrt n) = Real.log n / 2 := by
          rw [Real.log_div hnorm0_pos.ne' hsqrt_pos.ne', Real.sqrt_eq_rpow,
            Real.log_rpow (Nat.cast_pos.mpr hn)]
          ring
        have hδ_le1 : δ ≤ 1 := by dsimp [δ]; linarith
        have hlog1δ : δ / 2 ≤ Real.log (1 + δ) := log_one_add_eps_ge_half_inf hδ.le hδ_le1
        have hdiv_le : (Real.log n / 2) / Real.log (1 + δ) ≤ 4 * Real.log n / ε := by
          have h1 : (Real.log n / 2) / Real.log (1 + δ) ≤ (Real.log n / 2) / (δ / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hlog1δ
          exact h1.trans_eq (by dsimp [δ]; field_simp [hε.ne'])
        have hD_ub : ((U - L).toNat : ℝ) ≤ 4 * (Real.log n + 2) * (1 / ε) := by
          have h1 : (U : ℝ) - (L : ℝ) < (Real.log n / 2) / Real.log (1 + δ) + 2 := by
            have heq : Real.log (lpNormVec 2 (initL2Sol A b)) / Real.log (1 + δ) -
                Real.log (lpNormVec 2 (initL2Sol A b) / Real.sqrt n) / Real.log (1 + δ) =
                (Real.log n / 2) / Real.log (1 + δ) := by
              rw [← sub_div, hlog_sub]
            linarith
          have h1ε : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
          have h4eq : 4 * Real.log n / ε = 4 * Real.log n * (1 / ε) := by ring
          nlinarith
        have h2pow : (2 : ℝ) ^ (U - L).toNat.log2 ≤ ((U - L).toNat : ℝ) := by
          rw [Nat.log2_eq_log_two]
          exact_mod_cast Nat.pow_log_le_self 2 hD_pos.ne'
        have hlog_pow := Real.log_le_log (pow_pos (by norm_num) _) (h2pow.trans hD_ub)
        rw [Real.log_pow, Real.log_mul (by positivity) (one_div_pos.mpr hε).ne',
          Real.log_mul (by norm_num) (by positivity),
          show Real.log 4 = 2 * Real.log 2 from by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring] at hlog_pow
        have hlog_nat : ((U - L).toNat.log2 : ℝ) ≤
            2 + (Real.log (Real.log n + 2) + Real.log (1 / ε)) / Real.log 2 := by
          have h1 := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mpr hlog_pow
          refine h1.trans_eq ?_
          field_simp [(by linarith : Real.log 2 ≠ 0)]; ring
        have hdiv2 : (Real.log (Real.log n + 2) + Real.log (1 / ε)) / Real.log 2 ≤
            2 * (Real.log (Real.log n + 2) + Real.log (1 / ε)) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have hfuel_cast : (fuel : ℝ) = ((U - L).toNat.log2 : ℝ) + 1 := by
          dsimp [fuel]; rw [Nat.cast_add, Nat.cast_one]
        linarith

/-- Non-vacuity witness on `Fin 3` instantiating `solveLpInf_guarantee` and computing
`lpInfMinVal` on `A = !![1, 1, 0; 0, 1, 1]`, `b = ![2, 2]`, `ε = 1 / 4`. -/
theorem lpInf_fin3_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1]]
    let b : Fin 2 → ℝ := ![2, 2]
    let res := solveLpInf A b (1 / 4)
    A *ᵥ res.1 = b ∧ lpInfNormVec res.1 ≤ (1 + 1 / 4) * lpInfMinVal A b ∧
      res.2.2 ≤ 1 + res.2.1 * subsolverInfMaxSteps 3 ((1 / 4) / 4) ∧
      lpInfMinVal A b = 1 := by
  intro A b res
  have hx1 : A *ᵥ ![1, 1, 1] = b := by
    ext i; fin_cases i <;>
      · simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hb : ∃ x : Fin 3 → ℝ, A *ᵥ x = b := ⟨![1, 1, 1], hx1⟩
  have hg := solveLpInf_guarantee (A := A) (b := b) (by norm_num : 0 < 3)
    (ε := 1 / 4) (by norm_num) (by norm_num) hb
  refine ⟨hg.1, hg.2.1, hg.2.2.1, ?_⟩
  refine le_antisymm ?_ ?_
  · refine (lpInfMinVal_le hx1).trans (lpInfNormVec_le_of_forall zero_le_one fun i ↦ ?_)
    fin_cases i <;> norm_num
  · obtain ⟨xStar, hxStar_feas, _, hxStar_val⟩ := exists_isMinOn_lpInfNormVec hb
    rw [← hxStar_val]
    have hrow0 : xStar 0 + xStar 1 = 2 := by
      have h0 := congrFun hxStar_feas 0
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h0
    have hle0 := abs_apply_le_lpInfNormVec xStar 0
    have hle1 := abs_apply_le_lpInfNormVec xStar 1
    linarith [(le_abs_self (xStar 0)), (le_abs_self (xStar 1))]

end SolveLpInf

end Papers.arxiv_2510_01729
