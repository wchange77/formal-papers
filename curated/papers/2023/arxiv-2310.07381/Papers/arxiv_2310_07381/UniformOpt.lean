module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Tobias
   Oechtering, "Extremal Mechanisms for Pointwise Maximal Leakage", arXiv:2310.07381 (v1),
   https://arxiv.org/abs/2310.07381v1, DOI: https://doi.org/10.1109/TIFS.2024.3449556. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07381.HighPrivacyOptimality

/-!
# Extremal Mechanisms for Pointwise Maximal Leakage: Closed-Form Uniform-Prior Solution

Closed-form optimal mechanism for uniform priors across all privacy regions $k \in [N - 1]$
and all permutation-symmetric sub-convex utilities (Theorem 4, Example 2), together with its exact
mutual information formula (Corollary 1) for `arXiv:2310.07381v1` ("Extremal Mechanisms for
Pointwise Maximal Leakage", Leonhard Grosse, Sara Saeidian, Tobias Oechtering, 2023; IEEE TIFS
2024, DOI `10.1109/TIFS.2024.3449556`).

## Main declarations

- `Papers.arxiv_2310_07381.uniformPrior`: the uniform prior distribution $P_X(x_i) = 1 / N$.
- `Papers.arxiv_2310_07381.uniformOptimalMechanism`,
  `Papers.arxiv_2310_07381.uniformOptimalMechanism_mem_feasibleMechanismsN`: closed-form
  cyclic mechanism $P^*_{Y|X=x_i}(y_j)$ in Eq. (11) (`eq:allregionseqprioropt`) and proof of
  feasibility in $\mathcal{M}_N(\varepsilon)$.
- `Papers.arxiv_2310_07381.uniformOptimalMechanism_optimal`,
  `Papers.arxiv_2310_07381.uniformOptimalMechanism_optimal_general`: **Theorem 4**
  (`thrm:allregionseqprioropt`), proving via majorization (`TauCeti.MajorizedBy`) and
  Schur-convexity (`ConvexOn.isSchurConvexOn_of_isPermInvariantOn`) that
  `uniformOptimalMechanism N k ε` maximizes every permutation-symmetric sub-convex utility
  over $\mathcal{M}_N(\varepsilon)$ and $\mathcal{M}_{N,M}(\varepsilon)$.
- `Papers.arxiv_2310_07381.uniformExample2_areColumnEquiv`: verification of Example 2
  ($N = 4$, $k = 3$, $\varepsilon = \log 3$).
- `Papers.arxiv_2310_07381.uniformOptimalReducedDist`,
  `Papers.arxiv_2310_07381.miUtility_uniformOptimalMechanism`: **Corollary 1**
  (Eq. (12), `eq:MIreductionUnif`), proving $I(X; Y) = \log N - H(e^\varepsilon/N, \dots,
  1 - (N - k)e^\varepsilon/N)$.

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07381v1`):

- `sections/closedformunifgeneral.tex`: `\label{thrm:allregionseqprioropt}`
  (`uniformOptimalMechanism`, `uniformOptimalMechanism_optimal`,
  `uniformOptimalMechanism_optimal_general`), Example 2 (`uniformExample2_areColumnEquiv`), and
  `\label{eq:MIreductionUnif}` (`uniformOptimalReducedDist`, `miUtility_uniformOptimalMechanism`).
- `sections/appendix.tex`: `\label{app:allregionseqprioropt}`.

## Formalization Notes

None for the declarations in this module.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_07381

open InformationTheory ProbabilityTheory Real

section UniformPriorMechanism

/-- The uniform prior distribution $P_X(x_i) = 1 / N$ on `Fin N`. -/
noncomputable def uniformPrior (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ 1 / (N : ℝ)

/-- Unfolding formula for `uniformPrior`. -/
lemma uniformPrior_def (N : ℕ) : uniformPrior N = fun _ ↦ 1 / (N : ℝ) := by
  unfold uniformPrior; rfl

/-- Evaluation lemma for `uniformPrior`. -/
@[simp, grind =]
lemma uniformPrior_apply (N : ℕ) (i : Fin N) : uniformPrior N i = 1 / (N : ℝ) := by
  unfold uniformPrior; rfl

/-- For `0 < N`, `uniformPrior N` is a full-support ordered prior. -/
lemma uniformPrior_isFullSupportOrderedPrior {N : ℕ} (hN : 0 < N) :
    IsFullSupportOrderedPrior (uniformPrior N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  rw [isFullSupportOrderedPrior_iff, isProbDist_iff]
  refine ⟨⟨fun _ ↦ div_nonneg zero_le_one hN_pos.le, ?_⟩,
    fun _ ↦ div_pos zero_lt_one hN_pos, fun _ _ _ ↦ le_rfl⟩
  simp only [uniformPrior_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hN_ne

/-- Privacy threshold for the uniform prior on `Fin N` at level `k < N`:
$\varepsilon_k(P_X) = -\log((N - k) / N)$. -/
lemma privacyThreshold_uniformPrior {N k : ℕ} (hk : k < N) :
    privacyThreshold (uniformPrior N) k = -Real.log ((N - k : ℝ) / N) := by
  rw [privacyThreshold_apply]
  have hcard : (Finset.univ.filter fun i : Fin N ↦ i.val < N - k).card = N - k := by
    have hbij : (Finset.univ.filter fun i : Fin N ↦ i.val < N - k) =
        Finset.univ.map ⟨fun j : Fin (N - k) ↦ (⟨j.val, by omega⟩ : Fin N),
          fun a b hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ i : Fin N with i.val < N - k, uniformPrior N i) = (N - k : ℝ) / N := by
    simp only [uniformPrior_apply, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [Nat.cast_sub hk.le]
    ring
  rw [hsum]

/-- Closed-form optimal mechanism for uniform priors in privacy region $k \in [N - 1]$
(Theorem 4, Eq. (11), `eq:allregionseqprioropt`):
$P^*_{Y|X=x_i}(y_j) = 1 - e^\varepsilon \frac{N - k}{N}$ if $i = j$,
$e^\varepsilon / N$ if $(i - j) \bmod N \in \{1, \dots, N - k\}$, and $0$ otherwise. -/
noncomputable def uniformOptimalMechanism (N k : ℕ) (ε : ℝ) : Fin N → Fin N → ℝ :=
  fun i j ↦
    if i = j then 1 - Real.exp ε * ((N - k : ℝ) / N)
    else if (i.val + N - j.val) % N ≤ N - k then Real.exp ε / N
    else 0

/-- Unfolding formula for `uniformOptimalMechanism`. -/
lemma uniformOptimalMechanism_def (N k : ℕ) (ε : ℝ) :
    uniformOptimalMechanism N k ε =
      fun i j ↦
        if i = j then 1 - Real.exp ε * ((N - k : ℝ) / N)
        else if (i.val + N - j.val) % N ≤ N - k then Real.exp ε / N
        else 0 := by
  unfold uniformOptimalMechanism; rfl

/-- Evaluation lemma for `uniformOptimalMechanism`. -/
@[simp, grind =]
lemma uniformOptimalMechanism_apply (N k : ℕ) (ε : ℝ) (i j : Fin N) :
    uniformOptimalMechanism N k ε i j =
      if i = j then 1 - Real.exp ε * ((N - k : ℝ) / N)
      else if (i.val + N - j.val) % N ≤ N - k then Real.exp ε / N
      else 0 := by
  unfold uniformOptimalMechanism; rfl

/-- Cyclic column-offset bijection `i ↦ (i - j) mod N` on `Fin N`. -/
private def colOffsetPerm {N : ℕ} (hN : 0 < N) (j : Fin N) : Equiv.Perm (Fin N) where
  toFun i := ⟨(i.val + N - j.val) % N, Nat.mod_lt _ hN⟩
  invFun r := ⟨(j.val + r.val) % N, Nat.mod_lt _ hN⟩
  left_inv i := by
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    dsimp only
    by_cases hji : j.val ≤ i.val
    · have h1 : (i.val + N - j.val) % N = i.val - j.val := by
        have : i.val + N - j.val = (i.val - j.val) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : j.val + (i.val - j.val) = i.val := by omega
      rw [h1, h2, Nat.mod_eq_of_lt hi]
    · have h1 : (i.val + N - j.val) % N = i.val + N - j.val := Nat.mod_eq_of_lt (by omega)
      have h2 : j.val + (i.val + N - j.val) = i.val + N := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv r := by
    have hr := r.isLt
    have hj := j.isLt
    apply Fin.ext
    dsimp only
    by_cases hsum : j.val + r.val < N
    · have h1 : (j.val + r.val) % N = j.val + r.val := Nat.mod_eq_of_lt hsum
      have h2 : (j.val + r.val) + N - j.val = r.val + N := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · have h1 : (j.val + r.val) % N = j.val + r.val - N := by
        calc
          (j.val + r.val) % N = ((j.val + r.val - N) + N) % N :=
            congrArg (· % N) (by omega : j.val + r.val = (j.val + r.val - N) + N)
          _ = (j.val + r.val - N) % N := Nat.add_mod_right _ _
          _ = j.val + r.val - N := Nat.mod_eq_of_lt (by omega)
      have h2 : (j.val + r.val - N) + N - j.val = r.val := by omega
      rw [h1, h2, Nat.mod_eq_of_lt hr]

/-- Cyclic row-offset bijection `j ↦ (i - j) mod N` on `Fin N`. -/
private def rowOffsetPerm {N : ℕ} (hN : 0 < N) (i : Fin N) : Equiv.Perm (Fin N) where
  toFun j := ⟨(i.val + N - j.val) % N, Nat.mod_lt _ hN⟩
  invFun r := ⟨(i.val + N - r.val) % N, Nat.mod_lt _ hN⟩
  left_inv j := by
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    dsimp only
    by_cases hji : j.val ≤ i.val
    · have h1 : (i.val + N - j.val) % N = i.val - j.val := by
        have : i.val + N - j.val = (i.val - j.val) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : i.val + N - (i.val - j.val) = j.val + N := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have h1 : (i.val + N - j.val) % N = i.val + N - j.val := Nat.mod_eq_of_lt (by omega)
      have h2 : i.val + N - (i.val + N - j.val) = j.val := by omega
      rw [h1, h2, Nat.mod_eq_of_lt hj]
  right_inv r := by
    have hi := i.isLt
    have hr := r.isLt
    apply Fin.ext
    dsimp only
    by_cases hri : r.val ≤ i.val
    · have h1 : (i.val + N - r.val) % N = i.val - r.val := by
        have : i.val + N - r.val = (i.val - r.val) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : i.val + N - (i.val - r.val) = r.val + N := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · have h1 : (i.val + N - r.val) % N = i.val + N - r.val := Nat.mod_eq_of_lt (by omega)
      have h2 : i.val + N - (i.val + N - r.val) = r.val := by omega
      rw [h1, h2, Nat.mod_eq_of_lt hr]

/-- Majorizing sorted lift vector
$\bm \lambda^* = (e^\varepsilon, \dots, e^\varepsilon, N - (N - k)e^\varepsilon, 0, \dots, 0)^T$
from Appendix D. -/
private noncomputable def uniformMajorizingLift (N k : ℕ) (ε : ℝ) : Fin N → ℝ :=
  fun r ↦
    if r.val < N - k then Real.exp ε
    else if r.val = N - k then (N : ℝ) - (N - k : ℝ) * Real.exp ε
    else 0

/-- Basic parameter inequalities for `ε` in privacy region `k` under the uniform prior on
`Fin N`. -/
private lemma uniformRegion_bounds {N k : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hreg : InPrivacyRegion (uniformPrior N) k ε) :
    0 ≤ ε ∧
      0 < 1 - Real.exp ε * ((N - k : ℝ) / N) ∧
      1 - Real.exp ε * ((N - k : ℝ) / N) ≤ Real.exp ε / N ∧
      0 < (N : ℝ) - (N - k : ℝ) * Real.exp ε ∧
      (N : ℝ) - (N - k : ℝ) * Real.exp ε ≤ Real.exp ε := by
  obtain ⟨hk1, hkN, hε_lo, hε_hi⟩ := inPrivacyRegion_iff.mp hreg
  have hpX := uniformPrior_isFullSupportOrderedPrior (by omega : 0 < N)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hε0 : 0 ≤ ε := (privacyThreshold_nonneg hpX (by omega)).trans hε_lo
  have hk_lt_N : k < N := by omega
  have hk1_lt_N : k - 1 < N := by omega
  have hlo' : Real.exp (privacyThreshold (uniformPrior N) (k - 1)) ≤ Real.exp ε :=
    Real.exp_le_exp.mpr hε_lo
  have hhi' : Real.exp ε < Real.exp (privacyThreshold (uniformPrior N) k) :=
    Real.exp_lt_exp.mpr hε_hi
  have hsub_prev_pos : (0 : ℝ) < (N : ℝ) - ((k - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sub hk1_lt_N.le]
    exact Nat.cast_pos.mpr (by omega)
  have hsub_curr_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by
    rw [← Nat.cast_sub hk_lt_N.le]
    exact Nat.cast_pos.mpr (by omega)
  rw [privacyThreshold_uniformPrior hk1_lt_N, Real.exp_neg,
    Real.exp_log (div_pos hsub_prev_pos hN_pos)] at hlo'
  rw [privacyThreshold_uniformPrior hk_lt_N, Real.exp_neg,
    Real.exp_log (div_pos hsub_curr_pos hN_pos)] at hhi'
  have hnum_prev_pos : (0 : ℝ) < ((N : ℝ) - ((k - 1 : ℕ) : ℝ)) / N :=
    div_pos hsub_prev_pos hN_pos
  have hnum_curr_pos : (0 : ℝ) < ((N : ℝ) - (k : ℝ)) / N :=
    div_pos hsub_curr_pos hN_pos
  have h1 : Real.exp ε * ((N - k : ℝ) / N) < 1 := by
    calc
      Real.exp ε * ((N - k : ℝ) / N)
          < ((N - k : ℝ) / N)⁻¹ * ((N - k : ℝ) / N) := mul_lt_mul_of_pos_right hhi' hnum_curr_pos
      _ = 1 := inv_mul_cancel₀ hnum_curr_pos.ne'
  have h2 : 1 ≤ Real.exp ε * (((N : ℝ) - ((k - 1 : ℕ) : ℝ)) / N) := by
    calc
      1 = (((N : ℝ) - ((k - 1 : ℕ) : ℝ)) / N)⁻¹ * (((N : ℝ) - ((k - 1 : ℕ) : ℝ)) / N) :=
            (inv_mul_cancel₀ hnum_prev_pos.ne').symm
      _ ≤ Real.exp ε * (((N : ℝ) - ((k - 1 : ℕ) : ℝ)) / N) :=
            mul_le_mul_of_nonneg_right hlo' hnum_prev_pos.le
  have hcast : (N : ℝ) - ((k - 1 : ℕ) : ℝ) = (N - k : ℝ) + 1 := by
    rw [Nat.cast_sub hk1]
    push_cast
    ring
  rw [hcast] at h2
  have hdiff_pos : 0 < 1 - Real.exp ε * ((N - k : ℝ) / N) := by linarith
  have hdiff_le : 1 - Real.exp ε * ((N - k : ℝ) / N) ≤ Real.exp ε / N := by
    have h2' : 1 ≤ Real.exp ε * ((N - k : ℝ) / N) + Real.exp ε / N := by
      calc
        1 ≤ Real.exp ε * (((N - k : ℝ) + 1) / N) := h2
        _ = Real.exp ε * ((N - k : ℝ) / N) + Real.exp ε / N := by ring
    linarith
  have hbig_pos : 0 < (N : ℝ) - (N - k : ℝ) * Real.exp ε := by
    have h1' : (N - k : ℝ) * Real.exp ε < N := by
      have := (mul_lt_mul_iff_left₀ hN_pos).mpr h1
      have hid : (N : ℝ) * (Real.exp ε * ((N - k : ℝ) / N)) = (N - k : ℝ) * Real.exp ε := by
        field_simp [hN_ne]
      linarith
    linarith
  have hbig_le : (N : ℝ) - (N - k : ℝ) * Real.exp ε ≤ Real.exp ε := by
    have := (mul_le_mul_iff_left₀ hN_pos).mpr hdiff_le
    have hlhs : (N : ℝ) * (1 - Real.exp ε * ((N - k : ℝ) / N)) =
        (N : ℝ) - (N - k : ℝ) * Real.exp ε := by
      field_simp [hN_ne]
    have hrhs : (N : ℝ) * (Real.exp ε / N) = Real.exp ε := by
      field_simp [hN_ne]
    linarith
  exact ⟨hε0, hdiff_pos, hdiff_le, hbig_pos, hbig_le⟩

/-- Properties of `uniformMajorizingLift N k ε`: antitone, nonnegative, and sums to `N`. -/
private lemma uniformMajorizingLift_props {N k : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hreg : InPrivacyRegion (uniformPrior N) k ε) :
    Antitone (uniformMajorizingLift N k ε) ∧
      (∀ r : Fin N, 0 ≤ uniformMajorizingLift N k ε r) ∧
      ∑ r : Fin N, uniformMajorizingLift N k ε r = N := by
  obtain ⟨hk1, hkN, _, _⟩ := inPrivacyRegion_iff.mp hreg
  have hk_lt_N : k < N := by omega
  obtain ⟨_, _, _, hbig_pos, hbig_le⟩ := uniformRegion_bounds hN hreg
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  refine ⟨fun a b hab ↦ ?_, fun r ↦ ?_, ?_⟩
  · dsimp only [uniformMajorizingLift]
    have hab' : a.val ≤ b.val := hab
    by_cases hb1 : b.val < N - k
    · have ha1 : a.val < N - k := lt_of_le_of_lt hab' hb1
      simp only [ha1, hb1, ↓reduceIte, le_rfl]
    · by_cases hb2 : b.val = N - k
      · simp only [hb2, lt_irrefl, ↓reduceIte]
        by_cases ha1 : a.val < N - k
        · simp only [ha1, ↓reduceIte]; exact hbig_le
        · have ha2 : a.val = N - k := by omega
          simp only [ha2, lt_irrefl, ↓reduceIte, le_rfl]
      · simp only [hb1, hb2, ↓reduceIte]
        split_ifs
        · exact hexp_pos.le
        · exact hbig_pos.le
        · exact le_rfl
  · dsimp only [uniformMajorizingLift]
    split_ifs
    · exact hexp_pos.le
    · exact hbig_pos.le
    · exact le_rfl
  · have hterm (r : Fin N) :
        uniformMajorizingLift N k ε r =
          (if r.val < N - k then Real.exp ε else 0) +
            (if r.val = N - k then (N : ℝ) - (N - k : ℝ) * Real.exp ε else 0) := by
      dsimp only [uniformMajorizingLift]
      split_ifs with h1 h2
      · omega
      · ring
      · ring
      · ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hcard : (Finset.univ.filter fun r : Fin N ↦ r.val < N - k).card = N - k := by
      have hbij : (Finset.univ.filter fun r : Fin N ↦ r.val < N - k) =
          Finset.univ.map ⟨fun j : Fin (N - k) ↦ (⟨j.val, by omega⟩ : Fin N),
            fun a b hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab)⟩ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsum1 : (∑ r : Fin N, if r.val < N - k then Real.exp ε else 0) =
        (N - k : ℝ) * Real.exp ε := by
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hk_lt_N.le]
    have hsum2 : (∑ r : Fin N, if r.val = N - k then (N : ℝ) - (N - k : ℝ) * Real.exp ε else 0) =
        (N : ℝ) - (N - k : ℝ) * Real.exp ε := by
      have heq : (Finset.univ.filter fun r : Fin N ↦ r.val = N - k) = {⟨N - k, by omega⟩} := by
        ext r; simp [Fin.ext_iff]
      rw [← Finset.sum_filter, heq, Finset.sum_singleton]
    rw [hsum1, hsum2]
    ring

/-- Every column of `uniformOptimalMechanism N k ε` is a coordinate permutation of
`(1 / N) • uniformMajorizingLift N k ε`. -/
private lemma uniformOptimalMechanism_col_perm {N k : ℕ} (hN : 2 ≤ N)
    {ε : ℝ} (hreg : InPrivacyRegion (uniformPrior N) k ε) (j : Fin N) :
    ∃ σ : Equiv.Perm (Fin N),
      (fun i : Fin N ↦ uniformOptimalMechanism N k ε i j) =
        ((1 / (N : ℝ)) • uniformMajorizingLift N k ε) ∘ σ := by
  obtain ⟨hk1, hkN, _, _⟩ := inPrivacyRegion_iff.mp hreg
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let τ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, by omega⟩ ⟨N - k, by omega⟩
  refine ⟨τ * colOffsetPerm (by omega : 0 < N) j, ?_⟩
  ext i
  simp only [uniformOptimalMechanism_apply, Function.comp_apply, Equiv.Perm.coe_mul,
    Pi.smul_apply, smul_eq_mul, uniformMajorizingLift, colOffsetPerm, Equiv.coe_fn_mk, τ]
  by_cases hij : i = j
  · subst hij
    have hmk0 : (⟨(i.val + N - i.val) % N, Nat.mod_lt _ (by omega : 0 < N)⟩ : Fin N) =
        ⟨0, by omega⟩ := by
      apply Fin.ext
      dsimp only
      have : i.val + N - i.val = N := by omega
      rw [this, Nat.mod_self]
    simp only [↓reduceIte, hmk0, Equiv.swap_apply_left, lt_irrefl]
    field_simp [hN_ne]
  · have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hij_lt : i.val < N := i.isLt
    have hjj_lt : j.val < N := j.isLt
    simp only [hij, ↓reduceIte]
    set r : Fin N := ⟨(i.val + N - j.val) % N, Nat.mod_lt _ (by omega : 0 < N)⟩
    have hr_val : r.val = (i.val + N - j.val) % N := rfl
    have hr_pos : 0 < r.val := by
      rw [hr_val]
      by_cases hlt_ij : j.val < i.val
      · have heq : (i.val + N - j.val) % N = i.val - j.val := by
          have : i.val + N - j.val = (i.val - j.val) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have heq : (i.val + N - j.val) % N = i.val + N - j.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
    have hr_ne0 : r ≠ ⟨0, by omega⟩ := fun h ↦ by
      have : r.val = 0 := congrArg Fin.val h
      omega
    by_cases hle : (i.val + N - j.val) % N ≤ N - k
    · simp only [hle, ↓reduceIte]
      by_cases hlt : r.val < N - k
      · have hr_nek : r ≠ ⟨N - k, by omega⟩ := fun h ↦ by
          have : r.val = N - k := congrArg Fin.val h
          omega
        rw [Equiv.swap_apply_of_ne_of_ne hr_ne0 hr_nek]
        simp only [hlt, ↓reduceIte]
        ring
      · have hr_eqk : r = ⟨N - k, by omega⟩ := by
          apply Fin.ext; dsimp only [hr_val] at *; omega
        rw [hr_eqk, Equiv.swap_apply_right]
        simp only [show (0 : ℕ) < N - k by omega, ↓reduceIte]
        ring
    · simp only [hle, ↓reduceIte]
      have hr_nek : r ≠ ⟨N - k, by omega⟩ := fun h ↦ by
        have : r.val = N - k := congrArg Fin.val h
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hr_ne0 hr_nek]
      simp only [show ¬ r.val < N - k by omega, show ¬ r.val = N - k by omega, ↓reduceIte,
        mul_zero]

/-- **Theorem 4 (`thrm:allregionseqprioropt`, feasibility)**: for `2 ≤ N` and `ε` in privacy region
`k`, `uniformOptimalMechanism N k ε` belongs to $\mathcal{M}_N(\varepsilon)$ with respect to the
uniform prior, and every output marginal equals `1 / N`. -/
theorem uniformOptimalMechanism_mem_feasibleMechanismsN {N k : ℕ} (hN : 2 ≤ N)
    {ε : ℝ} (hreg : InPrivacyRegion (uniformPrior N) k ε) :
    uniformOptimalMechanism N k ε ∈ feasibleMechanismsN N (uniformPrior N) ε := by
  obtain ⟨hk1, hkN, _, _⟩ := inPrivacyRegion_iff.mp hreg
  have hpX := uniformPrior_isFullSupportOrderedPrior (by omega : 0 < N)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  obtain ⟨hε0, hdiff_pos, hdiff_le, _, _⟩ := uniformRegion_bounds hN hreg
  obtain ⟨_, _, hsum_lift⟩ := uniformMajorizingLift_props hN hreg
  have hnn : ∀ i j : Fin N, 0 ≤ uniformOptimalMechanism N k ε i j := by
    intro i j
    rw [uniformOptimalMechanism_apply]
    split_ifs
    · exact hdiff_pos.le
    · exact div_nonneg (Real.exp_pos ε).le hN_pos.le
    · exact le_rfl
  have hmarg (j : Fin N) :
      outputMarginal (uniformPrior N) (uniformOptimalMechanism N k ε) j = 1 / (N : ℝ) := by
    obtain ⟨σ, hσ⟩ := uniformOptimalMechanism_col_perm hN hreg j
    rw [outputMarginal_apply]
    have hcol : (∑ i : Fin N, uniformPrior N i * uniformOptimalMechanism N k ε i j) =
        (1 / (N : ℝ)) * ∑ i : Fin N, uniformOptimalMechanism N k ε i j := by
      simp_rw [uniformPrior_apply, ← Finset.mul_sum]
    have hsum_col : ∑ i : Fin N, uniformOptimalMechanism N k ε i j = 1 := by
      have hfun : ∀ i : Fin N, uniformOptimalMechanism N k ε i j =
          ((1 / (N : ℝ)) • uniformMajorizingLift N k ε) (σ i) := fun i ↦ congrFun hσ i
      simp_rw [hfun]
      rw [Equiv.sum_comp σ (fun r : Fin N ↦ ((1 / (N : ℝ)) • uniformMajorizingLift N k ε) r)]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_lift]
      field_simp [hN_ne]
    rw [hcol, hsum_col, mul_one]
  have hrow (i : Fin N) : ∑ j : Fin N, uniformOptimalMechanism N k ε i j = 1 := by
    let τ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, by omega⟩ ⟨N - k, by omega⟩
    let σ : Equiv.Perm (Fin N) := τ * rowOffsetPerm (by omega : 0 < N) i
    have hrow_perm : ∀ j : Fin N, uniformOptimalMechanism N k ε i j =
        ((1 / (N : ℝ)) • uniformMajorizingLift N k ε) (σ j) := by
      intro j
      simp only [uniformOptimalMechanism_apply, Equiv.Perm.coe_mul, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul, uniformMajorizingLift, rowOffsetPerm, Equiv.coe_fn_mk, σ, τ]
      by_cases hij : i = j
      · subst hij
        have hmk0 : (⟨(i.val + N - i.val) % N, Nat.mod_lt _ (by omega : 0 < N)⟩ : Fin N) =
            ⟨0, by omega⟩ := by
          apply Fin.ext
          dsimp only
          have : i.val + N - i.val = N := by omega
          rw [this, Nat.mod_self]
        simp only [↓reduceIte, hmk0, Equiv.swap_apply_left, lt_irrefl]
        field_simp [hN_ne]
      · have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        have hij_lt : i.val < N := i.isLt
        have hjj_lt : j.val < N := j.isLt
        simp only [hij, ↓reduceIte]
        set r : Fin N := ⟨(i.val + N - j.val) % N, Nat.mod_lt _ (by omega : 0 < N)⟩
        have hr_val : r.val = (i.val + N - j.val) % N := rfl
        have hr_pos : 0 < r.val := by
          rw [hr_val]
          by_cases hlt_ij : j.val < i.val
          · have heq : (i.val + N - j.val) % N = i.val - j.val := by
              have : i.val + N - j.val = (i.val - j.val) + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have heq : (i.val + N - j.val) % N = i.val + N - j.val :=
              Nat.mod_eq_of_lt (by omega)
            omega
        have hr_ne0 : r ≠ ⟨0, by omega⟩ := fun h ↦ by
          have : r.val = 0 := congrArg Fin.val h
          omega
        by_cases hle : (i.val + N - j.val) % N ≤ N - k
        · simp only [hle, ↓reduceIte]
          by_cases hlt : r.val < N - k
          · have hr_nek : r ≠ ⟨N - k, by omega⟩ := fun h ↦ by
              have : r.val = N - k := congrArg Fin.val h
              omega
            rw [Equiv.swap_apply_of_ne_of_ne hr_ne0 hr_nek]
            simp only [hlt, ↓reduceIte]
            ring
          · have hr_eqk : r = ⟨N - k, by omega⟩ := by
              apply Fin.ext; dsimp only [hr_val] at *; omega
            rw [hr_eqk, Equiv.swap_apply_right]
            simp only [show (0 : ℕ) < N - k by omega, ↓reduceIte]
            ring
        · simp only [hle, ↓reduceIte]
          have hr_nek : r ≠ ⟨N - k, by omega⟩ := fun h ↦ by
            have : r.val = N - k := congrArg Fin.val h
            omega
          rw [Equiv.swap_apply_of_ne_of_ne hr_ne0 hr_nek]
          simp only [show ¬ r.val < N - k by omega, show ¬ r.val = N - k by omega, ↓reduceIte,
            mul_zero]
    simp_rw [hrow_perm]
    rw [Equiv.sum_comp σ (fun r : Fin N ↦ ((1 / (N : ℝ)) • uniformMajorizingLift N k ε) r)]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_lift]
    field_simp [hN_ne]
  rw [feasibleMechanismsN_eq_setOf_linear hpX hε0]
  refine ⟨fun i j ↦ ?_, hrow, hnn⟩
  rw [← outputMarginal_apply, hmarg j, uniformOptimalMechanism_apply, sub_nonpos]
  split_ifs
  · exact hdiff_le.trans_eq (by ring)
  · exact le_of_eq (by ring)
  · exact mul_nonneg (div_nonneg zero_le_one hN_pos.le) (Real.exp_pos ε).le

/-- **Theorem 4 (`thrm:allregionseqprioropt`, square $N \times N$ formulation)**: for `2 ≤ N`,
$\varepsilon$ in privacy region $k \in [N - 1]$, uniform prior $P_X$, and any permutation-symmetric
sub-linear column functional $\mu$, `uniformOptimalMechanism N k ε` maximizes `subconvexUtility μ`
over all $Q \in \mathcal{M}_N(\varepsilon)$. -/
theorem uniformOptimalMechanism_optimal {N k : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hreg : InPrivacyRegion (uniformPrior N) k ε) {Q : Fin N → Fin N → ℝ}
    (hQ : Q ∈ feasibleMechanismsN N (uniformPrior N) ε) (μ : (Fin N → ℝ) → ℝ)
    (hμ_sub : IsSublinear μ) (hμ_sym : IsColumnPermInvariant μ) :
    subconvexUtility μ Q ≤ subconvexUtility μ (uniformOptimalMechanism N k ε) := by
  have hpX := uniformPrior_isFullSupportOrderedPrior (by omega : 0 < N)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  obtain ⟨hk1, hkN, _, _⟩ := inPrivacyRegion_iff.mp hreg
  obtain ⟨hε0, _, _, _, _⟩ := uniformRegion_bounds hN hreg
  obtain ⟨hanti_lift, hnn_lift, hsum_lift⟩ := uniformMajorizingLift_props hN hreg
  obtain ⟨hQK, hQPML⟩ := mem_feasibleMechanismsN_iff.mp hQ
  have hlin := (isEpsPML_iff_linear hpX.isProbDist.nonneg hQK.nonneg hε0).mp hQPML
  have hschur : TauCeti.IsSchurConvexOn {v : Fin N → ℝ | ∀ i, 0 ≤ v i} μ :=
    hμ_sub.convexOn_nonneg.isSchurConvexOn_of_isPermInvariantOn TauCeti.isSymmetricSet_nonneg
      (TauCeti.isPermInvariantOn_iff.mpr fun v _ σ ↦ isColumnPermInvariant_iff.mp hμ_sym v σ)
  have hstar_nn : uniformMajorizingLift N k ε ∈ {v : Fin N → ℝ | ∀ i, 0 ≤ v i} := hnn_lift
  -- Each column `Q · j` satisfies `μ (Q · j) ≤ outputMarginal (uniformPrior N) Q j * μ λ^*`.
  have hcol_bound (j : Fin N) :
      μ (fun i : Fin N ↦ Q i j) ≤
        outputMarginal (uniformPrior N) Q j * μ (uniformMajorizingLift N k ε) := by
    by_cases hj : 0 < outputMarginal (uniformPrior N) Q j
    · let ρ : ℝ := outputMarginal (uniformPrior N) Q j
      let lam : Fin N → ℝ := fun i : Fin N ↦ Q i j / ρ
      have hlam_nn : ∀ i : Fin N, 0 ≤ lam i := fun i ↦ div_nonneg (hQK.nonneg i j) hj.le
      have hlam_le : ∀ i : Fin N, lam i ≤ Real.exp ε := fun i ↦ by
        rw [div_le_iff₀ hj]
        simpa [ρ, mul_comm] using hlin i (hpX.pos i) j
      have hlam_sum : ∑ i : Fin N, lam i = N := by
        have hρ_eq : ρ = (∑ i : Fin N, Q i j) / N := by
          simp only [ρ, outputMarginal_apply, uniformPrior_apply, ← Finset.mul_sum]
          ring
        have hsum_Q : ∑ i : Fin N, Q i j = N * ρ := by
          rw [hρ_eq]; field_simp [hN_ne]
        simp only [lam, ← Finset.sum_div, hsum_Q]
        exact mul_div_cancel_right₀ _ hj.ne'
      have hmaj : TauCeti.MajorizedBy lam (uniformMajorizingLift N k ε) := by
        rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
        refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun m ↦ ?_, hlam_sum.trans hsum_lift.symm⟩
        rw [TauCeti.decSort_eq_self_of_antitone hanti_lift]
        by_cases hm : m ≤ N - k
        · have hdec_le (r : Fin N) : TauCeti.decSort lam r ≤ Real.exp ε := by
            obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort lam
            rw [hσ]; exact hlam_le (σ r)
          calc
            TauCeti.prefixSum m (TauCeti.decSort lam)
                = ∑ r : Fin N with r.val < m, TauCeti.decSort lam r := TauCeti.prefixSum_def _ _
            _ ≤ ∑ _r : Fin N with _r.val < m, Real.exp ε :=
                  Finset.sum_le_sum fun r _ ↦ hdec_le r
            _ = ∑ r : Fin N with r.val < m, uniformMajorizingLift N k ε r := by
                  refine Finset.sum_congr rfl fun r hr ↦ ?_
                  have hr_lt : r.val < N - k := lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hm
                  simp [uniformMajorizingLift, hr_lt]
            _ = TauCeti.prefixSum m (uniformMajorizingLift N k ε) :=
                  (TauCeti.prefixSum_def _ _).symm
        · have hdec_nn (r : Fin N) : 0 ≤ TauCeti.decSort lam r := by
            obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort lam
            rw [hσ]; exact hlam_nn (σ r)
          have hlhs : TauCeti.prefixSum m (TauCeti.decSort lam) ≤ N := by
            rw [TauCeti.prefixSum_def]
            calc
              ∑ r : Fin N with r.val < m, TauCeti.decSort lam r
                  ≤ ∑ r : Fin N, TauCeti.decSort lam r :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ Finset.mem_univ _)
                      (fun r _ _ ↦ hdec_nn r)
              _ = ∑ i : Fin N, lam i := TauCeti.sum_decSort lam
              _ = N := hlam_sum
          have hrhs : TauCeti.prefixSum m (uniformMajorizingLift N k ε) = N := by
            rw [TauCeti.prefixSum_def, ← hsum_lift]
            refine Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _) fun r _ hr_not ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_not
            simp [uniformMajorizingLift, show ¬ r.val < N - k by omega,
              show ¬ r.val = N - k by omega]
          linarith
      have hμ_le : μ lam ≤ μ (uniformMajorizingLift N k ε) :=
        (TauCeti.isSchurConvexOn_iff.mp hschur) hlam_nn hstar_nn hmaj
      have hcol_eq : (fun i : Fin N ↦ Q i j) = ρ • lam := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, lam]; exact (mul_div_cancel₀ _ hj.ne').symm
      rw [hcol_eq, hμ_sub.smul hj.le hlam_nn]
      exact mul_le_mul_of_nonneg_left hμ_le hj.le
    · have h0 : outputMarginal (uniformPrior N) Q j = 0 :=
        le_antisymm (not_lt.mp hj)
          (outputMarginal_nonneg hpX.isProbDist.nonneg hQK.nonneg j)
      have hcol0 : (fun i : Fin N ↦ Q i j) = 0 := by
        ext i
        rw [outputMarginal_apply] at h0
        have hterm0 : uniformPrior N i * Q i j = 0 :=
          le_antisymm ((Finset.single_le_sum (f := fun x ↦ uniformPrior N x * Q x j) (fun x _ ↦
            mul_nonneg (hpX.pos x).le (hQK.nonneg x j)) (Finset.mem_univ i)).trans_eq h0)
            (mul_nonneg (hpX.pos i).le (hQK.nonneg i j))
        exact (mul_eq_zero.mp hterm0).resolve_left (hpX.pos i).ne'
      rw [hcol0, h0, zero_mul, hμ_sub.map_zero]
  have hU_star : subconvexUtility μ (uniformOptimalMechanism N k ε) =
      μ (uniformMajorizingLift N k ε) := by
    simp only [subconvexUtility_apply]
    have hterm (j : Fin N) :
        μ (fun i : Fin N ↦ uniformOptimalMechanism N k ε i j) =
          (1 / (N : ℝ)) * μ (uniformMajorizingLift N k ε) := by
      obtain ⟨σ, hσ⟩ := uniformOptimalMechanism_col_perm hN hreg j
      rw [hσ, isColumnPermInvariant_iff.mp hμ_sym _ σ,
        hμ_sub.smul (div_nonneg zero_le_one hN_pos.le) hnn_lift]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  calc
    subconvexUtility μ Q = ∑ j : Fin N, μ (fun i : Fin N ↦ Q i j) := subconvexUtility_apply μ Q
    _ ≤ ∑ j : Fin N, outputMarginal (uniformPrior N) Q j * μ (uniformMajorizingLift N k ε) :=
          Finset.sum_le_sum fun j _ ↦ hcol_bound j
    _ = (∑ j : Fin N, outputMarginal (uniformPrior N) Q j) * μ (uniformMajorizingLift N k ε) :=
          (Finset.sum_mul _ _ _).symm
    _ = μ (uniformMajorizingLift N k ε) := by
          rw [(isProbDist_outputMarginal hpX.isProbDist hQK).sum_eq_one, one_mul]
    _ = subconvexUtility μ (uniformOptimalMechanism N k ε) := hU_star.symm

/-- **Theorem 4 (`thrm:allregionseqprioropt`, general $N \times M$ output alphabet)**: for `2 ≤ N`,
$\varepsilon$ in privacy region $k \in [N - 1]$, uniform prior $P_X$, and any permutation-symmetric
sub-linear column functional $\mu$, `uniformOptimalMechanism N k ε` maximizes `subconvexUtility μ`
over all $Q \in \mathcal{M}_{N,M}(\varepsilon)$. -/
theorem uniformOptimalMechanism_optimal_general {N M k : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hreg : InPrivacyRegion (uniformPrior N) k ε) {Q : Fin N → Fin M → ℝ}
    (hQ : Q ∈ feasibleMechanismsNM N M (uniformPrior N) ε) (μ : (Fin N → ℝ) → ℝ)
    (hμ_sub : IsSublinear μ) (hμ_sym : IsColumnPermInvariant μ) :
    subconvexUtility μ Q ≤ subconvexUtility μ (uniformOptimalMechanism N k ε) := by
  have hpX := uniformPrior_isFullSupportOrderedPrior (by omega : 0 < N)
  obtain ⟨hk1, hkN, _, _⟩ := inPrivacyRegion_iff.mp hreg
  have hε0 : 0 ≤ ε :=
    (privacyThreshold_nonneg hpX (by omega)).trans (inPrivacyRegion_iff.mp hreg).2.2.1
  obtain ⟨Q', hQ', hle⟩ := exists_mem_feasibleMechanismsN_ge hpX.isProbDist hε0 hQ μ hμ_sub
  exact hle.trans (uniformOptimalMechanism_optimal hN hreg hQ' μ hμ_sub hμ_sym)

/-- **Example 2 (`sections/closedformunifgeneral.tex`)**: for $N = 4$, $k = 3$, and
$\varepsilon = \log 3 \in [\varepsilon_2, \varepsilon_3)$,
`uniformOptimalMechanism 4 3 (Real.log 3)` is column-permutation equivalent to the displayed
$4 \times 4$ circulant matrix. -/
theorem uniformExample2_areColumnEquiv :
    let ε : ℝ := Real.log 3
    let expected : Fin 4 → Fin 4 → ℝ :=
      ![![0.75, 0.25, 0, 0],
        ![0, 0.75, 0.25, 0],
        ![0, 0, 0.75, 0.25],
        ![0.25, 0, 0, 0.75]]
    InPrivacyRegion (uniformPrior 4) 3 ε ∧
      AreColumnEquiv (uniformOptimalMechanism 4 3 ε) expected := by
  intro ε expected
  have hreg : InPrivacyRegion (uniformPrior 4) 3 ε := by
    rw [inPrivacyRegion_iff, privacyThreshold_uniformPrior (by omega : 3 - 1 < 4),
      privacyThreshold_uniformPrior (by omega : 3 < 4)]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [ε, Nat.reduceSub, Nat.cast_ofNat]
      have h0 : (0 : ℝ) ≤ Real.log (((4 - 2 : ℝ) / 4) * 3) := Real.log_nonneg (by norm_num)
      rw [Real.log_mul (by norm_num) (by norm_num)] at h0
      linarith
    · simp only [ε, Nat.cast_ofNat]
      have h0 : Real.log (3 * ((4 - 3 : ℝ) / 4)) < 0 := Real.log_neg (by norm_num) (by norm_num)
      rw [Real.log_mul (by norm_num) (by norm_num)] at h0
      linarith
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := fun j ↦ ⟨(j.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
      invFun := fun j ↦ ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      left_inv := fun j ↦ by have hj := j.isLt; ext; dsimp only; omega
      right_inv := fun j ↦ by have hj := j.isLt; ext; dsimp only; omega }
  refine ⟨hreg, areColumnEquiv_iff.mpr ⟨σ, fun i j ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;>
    simp [uniformOptimalMechanism_apply, expected, σ, ε,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)] <;> norm_num

/-- Reduced $(N - k + 1)$-dimensional probability vector
$(e^\varepsilon/N, \dots, e^\varepsilon/N, 1 - (N - k)e^\varepsilon/N)$ appearing in Corollary 1. -/
noncomputable def uniformOptimalReducedDist (N k : ℕ) (ε : ℝ) : Fin (N - k + 1) → ℝ :=
  fun r ↦
    if r.val < N - k then Real.exp ε / N
    else 1 - Real.exp ε * ((N - k : ℝ) / N)

/-- Unfolding formula for `uniformOptimalReducedDist`. -/
lemma uniformOptimalReducedDist_def (N k : ℕ) (ε : ℝ) :
    uniformOptimalReducedDist N k ε =
      fun r ↦
        if r.val < N - k then Real.exp ε / N
        else 1 - Real.exp ε * ((N - k : ℝ) / N) := by
  unfold uniformOptimalReducedDist; rfl

/-- Evaluation lemma for `uniformOptimalReducedDist`. -/
@[simp, grind =]
lemma uniformOptimalReducedDist_apply (N k : ℕ) (ε : ℝ) (r : Fin (N - k + 1)) :
    uniformOptimalReducedDist N k ε r =
      if r.val < N - k then Real.exp ε / N
      else 1 - Real.exp ε * ((N - k : ℝ) / N) := by
  unfold uniformOptimalReducedDist; rfl

/-- For `2 ≤ N` and `ε` in privacy region `k`, `uniformOptimalReducedDist N k ε` is a valid
probability distribution (`IsProbDist`). -/
lemma uniformOptimalReducedDist_isProbDist {N k : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hreg : InPrivacyRegion (uniformPrior N) k ε) :
    IsProbDist (uniformOptimalReducedDist N k ε) := by
  obtain ⟨_, hkN, _, _⟩ := inPrivacyRegion_iff.mp hreg
  have hk_lt_N : k < N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, hdiff_pos, _, _, _⟩ := uniformRegion_bounds hN hreg
  rw [isProbDist_iff]
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [uniformOptimalReducedDist_apply]
    split_ifs
    · exact div_nonneg (Real.exp_pos ε).le hN_pos.le
    · exact hdiff_pos.le
  · rw [Fin.sum_univ_castSucc]
    have hhead : (∑ r : Fin (N - k), uniformOptimalReducedDist N k ε r.castSucc) =
        Real.exp ε * ((N - k : ℝ) / N) := by
      have hterm (r : Fin (N - k)) :
          uniformOptimalReducedDist N k ε r.castSucc = Real.exp ε / N := by
        simp [uniformOptimalReducedDist_apply, r.isLt]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hk_lt_N.le]
      ring
    have hlast : uniformOptimalReducedDist N k ε (Fin.last (N - k)) =
        1 - Real.exp ε * ((N - k : ℝ) / N) := by
      simp [uniformOptimalReducedDist_apply]
    rw [hhead, hlast]
    ring

/-- **Corollary 1 (`eq:MIreductionUnif`)**: for `2 ≤ N`, $\varepsilon$ in privacy region
$k \in [N - 1]$, and uniform prior $P_X$, the mutual information utility of
`uniformOptimalMechanism N k ε` equals
$\log N - H(e^\varepsilon/N, \dots, e^\varepsilon/N, 1 - (N - k)e^\varepsilon/N)$. -/
theorem miUtility_uniformOptimalMechanism {N k : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hreg : InPrivacyRegion (uniformPrior N) k ε) :
    miUtility (uniformPrior N) (uniformOptimalMechanism N k ε) =
      Real.log N - pmfShannonEntropyReal (uniformOptimalReducedDist_isProbDist hN hreg).toPMF := by
  obtain ⟨hk1, hkN, _, _⟩ := inPrivacyRegion_iff.mp hreg
  have hk_lt_N : k < N := by omega
  have hpX := uniformPrior_isFullSupportOrderedPrior (by omega : 0 < N)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  obtain ⟨_, hdiff_pos, _, _, _⟩ := uniformRegion_bounds hN hreg
  have hexp_div_pos : 0 < Real.exp ε / N := div_pos (Real.exp_pos ε) hN_pos
  have hdist := uniformOptimalReducedDist_isProbDist hN hreg
  -- Output marginals of `uniformOptimalMechanism N k ε` all equal `1 / N`.
  have hmarg (j : Fin N) :
      outputMarginal (uniformPrior N) (uniformOptimalMechanism N k ε) j = 1 / (N : ℝ) := by
    obtain ⟨σ, hσ⟩ := uniformOptimalMechanism_col_perm hN hreg j
    obtain ⟨_, _, hsum_lift⟩ := uniformMajorizingLift_props hN hreg
    rw [outputMarginal_apply]
    have hcol : (∑ i : Fin N, uniformPrior N i * uniformOptimalMechanism N k ε i j) =
        (1 / (N : ℝ)) * ∑ i : Fin N, uniformOptimalMechanism N k ε i j := by
      simp_rw [uniformPrior_apply, ← Finset.mul_sum]
    have hsum_col : ∑ i : Fin N, uniformOptimalMechanism N k ε i j = 1 := by
      have hfun : ∀ i : Fin N, uniformOptimalMechanism N k ε i j =
          ((1 / (N : ℝ)) • uniformMajorizingLift N k ε) (σ i) := fun i ↦ congrFun hσ i
      simp_rw [hfun]
      rw [Equiv.sum_comp σ (fun r : Fin N ↦ ((1 / (N : ℝ)) • uniformMajorizingLift N k ε) r)]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_lift]
      field_simp [hN_ne]
    rw [hcol, hsum_col, mul_one]
  -- Evaluate `miColumnFunc (uniformPrior N) (P · j)` for every column `j`.
  have hcol_mi (j : Fin N) :
      miColumnFunc (uniformPrior N) (fun i : Fin N ↦ uniformOptimalMechanism N k ε i j) =
        (1 / (N : ℝ)) * (Real.log N - pmfShannonEntropyReal hdist.toPMF) := by
    rw [miColumnFunc_apply, ← outputMarginal_apply, hmarg j]
    have hsum_eq :
        (∑ i : Fin N, uniformPrior N i * uniformOptimalMechanism N k ε i j *
            Real.log (uniformOptimalMechanism N k ε i j / (1 / (N : ℝ)))) =
          (1 / (N : ℝ)) * ∑ i : Fin N, uniformOptimalMechanism N k ε i j *
            Real.log (N * uniformOptimalMechanism N k ε i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiv : uniformOptimalMechanism N k ε i j / (1 / (N : ℝ)) =
          N * uniformOptimalMechanism N k ε i j := by field_simp [hN_ne]
      rw [uniformPrior_apply, hdiv]
      ring
    rw [hsum_eq]
    congr 1
    -- Split each nonzero entry `p * log (N * p) = p * log N + p * log p`.
    have hterm (i : Fin N) :
        uniformOptimalMechanism N k ε i j * Real.log (N * uniformOptimalMechanism N k ε i j) =
          uniformOptimalMechanism N k ε i j * Real.log N +
            uniformOptimalMechanism N k ε i j * Real.log (uniformOptimalMechanism N k ε i j) := by
      rw [uniformOptimalMechanism_apply]
      split_ifs
      · rw [Real.log_mul hN_ne hdiff_pos.ne']; ring
      · rw [Real.log_mul hN_ne hexp_div_pos.ne']; ring
      · simp
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hcol_sum1 : ∑ i : Fin N, uniformOptimalMechanism N k ε i j = 1 := by
      have hm := hmarg j
      rw [outputMarginal_apply] at hm
      simp_rw [uniformPrior_apply, ← Finset.mul_sum] at hm
      have : (1 / (N : ℝ)) * ∑ i : Fin N, uniformOptimalMechanism N k ε i j =
          (1 / (N : ℝ)) * 1 := by
        linarith
      exact mul_left_cancel₀ (div_ne_zero one_ne_zero hN_ne) this
    rw [hcol_sum1, one_mul]
    suffices h_ent :
        -(∑ i : Fin N, uniformOptimalMechanism N k ε i j *
            Real.log (uniformOptimalMechanism N k ε i j)) =
          pmfShannonEntropyReal hdist.toPMF by
      linarith
    -- Compare both sides against the closed-form two-term entropy sum.
    have hlhs :
        -(∑ i : Fin N, uniformOptimalMechanism N k ε i j *
            Real.log (uniformOptimalMechanism N k ε i j)) =
          -((N - k : ℝ) * ((Real.exp ε / N) * Real.log (Real.exp ε / N)) +
            (1 - Real.exp ε * ((N - k : ℝ) / N)) *
              Real.log (1 - Real.exp ε * ((N - k : ℝ) / N))) := by
      let σ := colOffsetPerm (by omega : 0 < N) j
      have hreidx :
          (∑ i : Fin N, uniformOptimalMechanism N k ε i j *
              Real.log (uniformOptimalMechanism N k ε i j)) =
            ∑ r : Fin N,
              (if r.val = 0 then (1 - Real.exp ε * ((N - k : ℝ) / N)) *
                  Real.log (1 - Real.exp ε * ((N - k : ℝ) / N))
               else if r.val ≤ N - k then (Real.exp ε / N) * Real.log (Real.exp ε / N)
               else 0) := by
        rw [← Equiv.sum_comp σ.symm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hiff : σ.symm r = j ↔ r.val = 0 := by
          rw [Equiv.symm_apply_eq]
          simp [σ, colOffsetPerm, Fin.ext_iff]
        have hmod : ((σ.symm r).val + N - j.val) % N = r.val := by
          have := congrArg (Fin.val : Fin N → ℕ) (Equiv.apply_symm_apply σ r)
          simpa [σ, colOffsetPerm] using this
        have hentry :
            uniformOptimalMechanism N k ε (σ.symm r) j =
              if r.val = 0 then 1 - Real.exp ε * ((N - k : ℝ) / N)
              else if r.val ≤ N - k then Real.exp ε / N
              else 0 := by
          rw [uniformOptimalMechanism_apply, hmod]
          by_cases hr0 : r.val = 0
          · simp [hr0, hiff.mpr hr0]
          · simp [hr0, mt hiff.mp hr0]
        rw [hentry]
        by_cases hr0 : r.val = 0
        · simp [hr0]
        · by_cases hrle : r.val ≤ N - k
          · simp [hr0, hrle]
          · simp [hr0, hrle]
      rw [hreidx]
      have hsplit (r : Fin N) :
          (if r.val = 0 then (1 - Real.exp ε * ((N - k : ℝ) / N)) *
              Real.log (1 - Real.exp ε * ((N - k : ℝ) / N))
           else if r.val ≤ N - k then (Real.exp ε / N) * Real.log (Real.exp ε / N)
           else 0) =
            (if r.val = 0 then (1 - Real.exp ε * ((N - k : ℝ) / N)) *
                Real.log (1 - Real.exp ε * ((N - k : ℝ) / N)) else 0) +
              (if 0 < r.val ∧ r.val ≤ N - k then (Real.exp ε / N) * Real.log (Real.exp ε / N)
               else 0) := by
        split_ifs <;> first | omega | ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have h0 : (∑ r : Fin N, if r.val = 0 then (1 - Real.exp ε * ((N - k : ℝ) / N)) *
            Real.log (1 - Real.exp ε * ((N - k : ℝ) / N)) else 0) =
          (1 - Real.exp ε * ((N - k : ℝ) / N)) *
            Real.log (1 - Real.exp ε * ((N - k : ℝ) / N)) := by
        have heq : (Finset.univ.filter fun r : Fin N ↦ r.val = 0) = {⟨0, by omega⟩} := by
          ext r; simp [Fin.ext_iff]
        rw [← Finset.sum_filter, heq, Finset.sum_singleton]
      have hcard_pos :
          (Finset.univ.filter fun r : Fin N ↦ 0 < r.val ∧ r.val ≤ N - k).card = N - k := by
        let emb : Fin (N - k) ↪ Fin N :=
          ⟨fun t ↦ ⟨t.val + 1, by omega⟩,
            fun a b hab ↦ Fin.ext (by simp only [Fin.ext_iff] at hab; omega)⟩
        have hbij : (Finset.univ.filter fun r : Fin N ↦ 0 < r.val ∧ r.val ≤ N - k) =
            Finset.univ.map emb := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          refine ⟨fun ⟨hr_pos, hr_le⟩ ↦ ⟨⟨r.val - 1, by omega⟩, ?_⟩, ?_⟩
          · apply Fin.ext
            change (r.val - 1) + 1 = r.val
            omega
          · rintro ⟨t, rfl⟩
            have ht_lt := t.isLt
            change 0 < t.val + 1 ∧ t.val + 1 ≤ N - k
            omega
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hmid : (∑ r : Fin N, if 0 < r.val ∧ r.val ≤ N - k then
            (Real.exp ε / N) * Real.log (Real.exp ε / N) else 0) =
          (N - k : ℝ) * ((Real.exp ε / N) * Real.log (Real.exp ε / N)) := by
        rw [← Finset.sum_filter, Finset.sum_const, hcard_pos, nsmul_eq_mul,
          Nat.cast_sub hk_lt_N.le]
      rw [h0, hmid]
      ring
    have hrhs : pmfShannonEntropyReal hdist.toPMF =
        -((N - k : ℝ) * ((Real.exp ε / N) * Real.log (Real.exp ε / N)) +
          (1 - Real.exp ε * ((N - k : ℝ) / N)) *
            Real.log (1 - Real.exp ε * ((N - k : ℝ) / N))) := by
      rw [pmfShannonEntropyReal_def, Fin.sum_univ_castSucc]
      have htoReal (r : Fin (N - k + 1)) :
          (hdist.toPMF r).toReal = uniformOptimalReducedDist N k ε r := by
        rw [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hdist.nonneg r)]
      simp_rw [htoReal]
      have hhead : (∑ r : Fin (N - k),
          Real.negMulLog (uniformOptimalReducedDist N k ε r.castSucc)) =
          -((N - k : ℝ) * ((Real.exp ε / N) * Real.log (Real.exp ε / N))) := by
        have hterm' (r : Fin (N - k)) :
            Real.negMulLog (uniformOptimalReducedDist N k ε r.castSucc) =
              -((Real.exp ε / N) * Real.log (Real.exp ε / N)) := by
          simp only [uniformOptimalReducedDist_apply, Fin.val_castSucc, r.isLt, ↓reduceIte,
            Real.negMulLog]
          ring
        simp_rw [hterm', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub hk_lt_N.le]
        ring
      have hlast : Real.negMulLog (uniformOptimalReducedDist N k ε (Fin.last (N - k))) =
          -((1 - Real.exp ε * ((N - k : ℝ) / N)) *
            Real.log (1 - Real.exp ε * ((N - k : ℝ) / N))) := by
        simp only [uniformOptimalReducedDist_apply, Fin.val_last, lt_irrefl, ↓reduceIte,
          Real.negMulLog]
        ring
      rw [hhead, hlast]
      ring
    exact hlhs.trans hrhs.symm
  rw [miUtility_apply, subconvexUtility_apply]
  simp_rw [hcol_mi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

end UniformPriorMechanism

end Papers.arxiv_2310_07381

end
