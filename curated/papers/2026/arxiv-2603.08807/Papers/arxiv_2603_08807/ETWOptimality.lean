module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Time warping with Hellinger
   elasticity", arXiv:2603.08807 (v1), https://arxiv.org/abs/2603.08807. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08807.ETWSmoothApprox

/-!
# Global Optimality of the Elastic Time Warping Algorithm

This module completes the formalization of Section 4 (`\label{algorithm}`, lines 242–253 and
335–358) of Yuly Billig, *"Time warping with Hellinger elasticity"* (`arXiv:2603.08807v1`), in Lean
with standard axioms.

## Main declarations

* `AdmissibleInterlacingPair`, `admissibleInterlacingPair_iff_mul_inv`,
  `admissibleInterlacingPair_one_right`, `admissibleInterlacingPair_comp_right`: two-sided
  interlacing admissibility and right-reparametrization invariance.
* `admissibleInterlacing_iff_exists_matchesMap`: exact bijection between admissible `Diff01`
  parametrizations and inductive `InterlacingPath n m` block paths.
* `caseA_optimal_integral_le_diff01`, `caseB_optimal_integral_le_diff01`,
  `integral_le_interlacingPath_score`, `generalFunSimIntegrand_le_etwV`,
  `generalFunSimIntegrand_pair_le_etwV`: global upper bound on the similarity integral over
  all admissible `Diff01` parametrizations and pairs by the dynamic programming value `etwV`.
* `exists_admissible_diff01_score_gt`, `sSup_admissible_diff01_generalFunSimIntegrand_eq_etwV`,
  `sSup_admissible_pair_generalFunSimIntegrand_eq_etwV`, `etwV_le_generalFunSim`,
  `sSup_admissible_diff01_hellingerFunSimIntegrand_eq_etwV`,
  `sSup_admissible_pair_hellingerFunSimIntegrand_eq_etwV`, `etwV_le_hellingerFunSim`: smooth
  $C^1$ attainment, exact supremum optimality of `etwV`, and comparison with unrestricted `K(f, g)`.
* `benchmarkSeriesTwo_admissibleInterlacing_one`, `benchmarkSeriesTwo_optimality_witness`:
  non-vacuity witnesses on `benchmarkSeriesTwo 0 1`.
-/

public section

namespace Papers.arxiv_2603_08807

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Two-sided interlacing invariance -/

/-- Two-sided Elastic Time Warping interlacing admissibility for $(\alpha, \beta) \in
\mathrm{Diff}([0, 1])^2$: whenever $\alpha^{-1}(s_i) = \beta^{-1}(t_j)$ with $i < n$ and
$j < m$, either $\alpha^{-1}(s_{i+k}) = \beta^{-1}(t_{j+1})$ for some $k \ge 1$ ($i + k \le n$)
or $\alpha^{-1}(s_{i+1}) = \beta^{-1}(t_{j+p})$ for some $p \ge 1$ ($j + p \le m$). -/
def AdmissibleInterlacingPair {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α β : Diff01) : Prop :=
  ∀ i j : ℕ, i < n → j < m → α⁻¹ (tsF.grid.pt i) = β⁻¹ (tsG.grid.pt j) →
    (∃ k : ℕ, 1 ≤ k ∧ i + k ≤ n ∧ α⁻¹ (tsF.grid.pt (i + k)) = β⁻¹ (tsG.grid.pt (j + 1))) ∨
      (∃ p : ℕ, 1 ≤ p ∧ j + p ≤ m ∧ α⁻¹ (tsF.grid.pt (i + 1)) = β⁻¹ (tsG.grid.pt (j + p)))

/-- Unfolding lemma for `AdmissibleInterlacingPair`. -/
theorem AdmissibleInterlacingPair_def {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α β : Diff01) :
    AdmissibleInterlacingPair tsF tsG α β ↔
      ∀ i j : ℕ, i < n → j < m → α⁻¹ (tsF.grid.pt i) = β⁻¹ (tsG.grid.pt j) →
        (∃ k : ℕ, 1 ≤ k ∧ i + k ≤ n ∧
          α⁻¹ (tsF.grid.pt (i + k)) = β⁻¹ (tsG.grid.pt (j + 1))) ∨
        (∃ p : ℕ, 1 ≤ p ∧ j + p ≤ m ∧
          α⁻¹ (tsF.grid.pt (i + 1)) = β⁻¹ (tsG.grid.pt (j + p))) :=
  Iff.rfl

private lemma inv_eq_inv_iff_mul_inv_eq (α β : Diff01) (s t : ℝ) :
    α⁻¹ s = β⁻¹ t ↔ (α * β⁻¹) t = s := by
  rw [Diff01.mul_apply]
  exact ⟨fun h => by rw [← h, Diff01.apply_inv_self],
    fun h => by rw [← h, Diff01.inv_apply_self]⟩

/-- Reduction of two-sided interlacing admissibility for $(\alpha, \beta)$ to one-sided
admissibility for $\alpha \circ \beta^{-1}$. -/
theorem admissibleInterlacingPair_iff_mul_inv {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α β : Diff01) :
    AdmissibleInterlacingPair tsF tsG α β ↔ AdmissibleInterlacing tsF tsG (α * β⁻¹) := by
  simp only [AdmissibleInterlacingPair_def, AdmissibleInterlacing_def, inv_eq_inv_iff_mul_inv_eq]

/-- When $\beta = 1$, two-sided interlacing admissibility reduces to `AdmissibleInterlacing`. -/
theorem admissibleInterlacingPair_one_right {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α : Diff01) :
    AdmissibleInterlacingPair tsF tsG α 1 ↔ AdmissibleInterlacing tsF tsG α := by
  rw [admissibleInterlacingPair_iff_mul_inv, inv_one, mul_one]

/-- Right-reparametrization invariance of two-sided interlacing admissibility under
$(\alpha, \beta) \mapsto (\alpha \circ \gamma, \beta \circ \gamma)$. -/
theorem admissibleInterlacingPair_comp_right {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α β γ : Diff01) :
    AdmissibleInterlacingPair tsF tsG (α * γ) (β * γ) ↔
      AdmissibleInterlacingPair tsF tsG α β := by
  rw [admissibleInterlacingPair_iff_mul_inv, admissibleInterlacingPair_iff_mul_inv,
    mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

/-! ### Characterization of admissible `Diff01` via `InterlacingPath` -/

private lemma admissibleInterlacing_of_matchesMap_aux {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α : Diff01) :
    ∀ {i₁ j₁ : ℕ} (P : InterlacingPath i₁ j₁), i₁ ≤ n → j₁ ≤ m → P.MatchesMap tsF tsG α →
      ∀ i j : ℕ, i < i₁ → j < j₁ → α (tsG.grid.pt j) = tsF.grid.pt i →
        (∃ k : ℕ, 1 ≤ k ∧ i + k ≤ i₁ ∧ α (tsG.grid.pt (j + 1)) = tsF.grid.pt (i + k)) ∨
          (∃ p : ℕ, 1 ≤ p ∧ j + p ≤ j₁ ∧ α (tsG.grid.pt (j + p)) = tsF.grid.pt (i + 1))
  | _, _, .nil, _, _, _, i, _, hi, _, _ => by omega
  | _, _, .stepA (i₀ := i₀) (j₀ := j₀) (k := k) hk hi_eq hj_eq prev, hin, hjm, hP,
      i, j, hi, hj, hij => by
    subst hi_eq; subst hj_eq
    rcases hP with ⟨hprev, hend⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | rfl
    · have hi_lt : i < i₀ := by
        by_contra hge; push Not at hge
        have h1 : tsF.grid.pt i₀ ≤ tsF.grid.pt i := tsF.grid.pt_mono hge
        have h2 : tsG.grid.pt j < tsG.grid.pt j₀ :=
          tsG.grid.pt_strictMonoOn hj_lt (by omega)
        have h3 := α.strictMono h2
        rw [hij, hprev.apply_pt] at h3
        linarith
      rcases admissibleInterlacing_of_matchesMap_aux tsF tsG α prev (by omega) (by omega) hprev
          i j hi_lt hj_lt hij with ⟨k', hk'1, hk'2, hk'3⟩ | ⟨p', hp'1, hp'2, hp'3⟩
      · exact Or.inl ⟨k', hk'1, by omega, hk'3⟩
      · exact Or.inr ⟨p', hp'1, by omega, hp'3⟩
    · have hi_eq : i = i₀ := by
        by_contra hne
        have heq_pt : tsF.grid.pt i = tsF.grid.pt i₀ := hij.symm.trans hprev.apply_pt
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd heq_pt (tsF.grid.pt_strictMonoOn hlt (by omega)).ne
        · exact absurd heq_pt (tsF.grid.pt_strictMonoOn hgt (by omega)).ne'
      subst hi_eq
      exact Or.inl ⟨k, hk, le_rfl, hend⟩
  | _, _, .stepB (i₀ := i₀) (j₀ := j₀) (p := p) hp hi_eq hj_eq prev, hin, hjm, hP,
      i, j, hi, hj, hij => by
    subst hi_eq; subst hj_eq
    rcases hP with ⟨hprev, hend⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi_lt | rfl
    · have hj_lt : j < j₀ := by
        by_contra hge; push Not at hge
        have h1 : tsG.grid.pt j₀ ≤ tsG.grid.pt j := tsG.grid.pt_mono hge
        have h2 : tsF.grid.pt i < tsF.grid.pt i₀ :=
          tsF.grid.pt_strictMonoOn hi_lt (by omega)
        have h3 : α (tsG.grid.pt j₀) ≤ α (tsG.grid.pt j) := α.strictMono.monotone h1
        rw [hij, hprev.apply_pt] at h3
        linarith
      rcases admissibleInterlacing_of_matchesMap_aux tsF tsG α prev (by omega) (by omega) hprev
          i j hi_lt hj_lt hij with ⟨k', hk'1, hk'2, hk'3⟩ | ⟨p', hp'1, hp'2, hp'3⟩
      · exact Or.inl ⟨k', hk'1, by omega, hk'3⟩
      · exact Or.inr ⟨p', hp'1, by omega, hp'3⟩
    · have hj_eq : j = j₀ := by
        by_contra hne
        have heq_pt : tsG.grid.pt j = tsG.grid.pt j₀ :=
          α.injective (hij.trans hprev.apply_pt.symm)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd heq_pt (tsG.grid.pt_strictMonoOn hlt (by omega)).ne
        · exact absurd heq_pt (tsG.grid.pt_strictMonoOn hgt (by omega)).ne'
      subst hj_eq
      exact Or.inr ⟨p, hp, le_rfl, hend⟩

private lemma matchesMap_eq_end_iff {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α : Diff01)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) (hij : α (tsG.grid.pt j) = tsF.grid.pt i) :
    i = n ↔ j = m := by
  constructor
  · rintro rfl
    by_contra hne
    have hlt : tsG.grid.pt j < tsG.grid.pt m :=
      tsG.grid.pt_strictMonoOn (lt_of_le_of_ne hj hne) le_rfl
    have hα : α (tsG.grid.pt j) < α 1 := by
      simpa [tsG.grid.pt_last] using α.strictMono hlt
    rw [hij, tsF.grid.pt_last, α.map_one] at hα
    exact lt_irrefl 1 hα
  · rintro rfl
    by_contra hne
    have hlt : tsF.grid.pt i < tsF.grid.pt n :=
      tsF.grid.pt_strictMonoOn (lt_of_le_of_ne hi hne) le_rfl
    rw [← hij, tsG.grid.pt_last, α.map_one, tsF.grid.pt_last] at hlt
    exact lt_irrefl 1 hlt

private lemma exists_matchesMap_aux {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α : Diff01)
    (hadm : AdmissibleInterlacing tsF tsG α) :
    ∀ s i j : ℕ, i ≤ n → j ≤ m → (n - i) + (m - j) ≤ s →
      (P₀ : InterlacingPath i j) → P₀.MatchesMap tsF tsG α →
      ∃ P : InterlacingPath n m, P.MatchesMap tsF tsG α
  | 0, i, j, hi, hj, hs, P₀, hP₀ => by
    have hin : i = n := by omega
    have hjm : j = m := by omega
    subst hin; subst hjm; exact ⟨P₀, hP₀⟩
  | s + 1, i, j, hi, hj, hs, P₀, hP₀ => by
    by_cases hin : i = n
    · have hjm : j = m := (matchesMap_eq_end_iff tsF tsG α hi hj hP₀.apply_pt).mp hin
      subst hin; subst hjm; exact ⟨P₀, hP₀⟩
    · have hjm : j ≠ m := fun h => hin ((matchesMap_eq_end_iff tsF tsG α hi hj hP₀.apply_pt).mpr h)
      rcases (AdmissibleInterlacing_def tsF tsG α).mp hadm i j
          (lt_of_le_of_ne hi hin) (lt_of_le_of_ne hj hjm) hP₀.apply_pt with
        ⟨k, hk1, hk2, hk3⟩ | ⟨p, hp1, hp2, hp3⟩
      · exact exists_matchesMap_aux tsF tsG α hadm s (i + k) (j + 1) hk2 (by omega)
          (by omega) (.stepA hk1 rfl rfl P₀) ⟨hP₀, hk3⟩
      · exact exists_matchesMap_aux tsF tsG α hadm s (i + 1) (j + p) (by omega) hp2
          (by omega) (.stepB hp1 rfl rfl P₀) ⟨hP₀, hp3⟩

/-- An orientation-preserving diffeomorphism $\alpha \in \mathrm{Diff}([0, 1])$ satisfies the
interlacing condition `AdmissibleInterlacing tsF tsG α` if and only if it realizes some inductive
block path `P : InterlacingPath n m`. -/
theorem admissibleInterlacing_iff_exists_matchesMap {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α : Diff01) :
    AdmissibleInterlacing tsF tsG α ↔ ∃ P : InterlacingPath n m, P.MatchesMap tsF tsG α :=
  ⟨fun hadm => exists_matchesMap_aux tsF tsG α hadm (n + m) 0 0
      (Nat.zero_le n) (Nat.zero_le m) le_rfl .nil α.map_zero,
   fun ⟨P, hP⟩ => (AdmissibleInterlacing_def tsF tsG α).mpr fun i j hi hj hij =>
     admissibleInterlacing_of_matchesMap_aux tsF tsG α P le_rfl le_rfl hP i j hi hj hij⟩

/-! ### Global integral upper bound on `Diff01` -/

/-- Direct `Diff01` form of Proposition 10 (`caseA_optimal_integral_le`): when
$\alpha(t_j) = s_i$ and $\alpha(t_{j+1}) = s_{i+k}$, the similarity integral on $[t_j, t_{j+1}]$
is bounded above by $F_k(i + k, j + 1)$. -/
theorem caseA_optimal_integral_le_diff01 {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (α : Diff01) {i j k : ℕ} (hik : i + k ≤ n) (hj : j < m)
    (hα_start : α (tsG.grid.pt j) = tsF.grid.pt i)
    (hα_end : α (tsG.grid.pt (j + 1)) = tsF.grid.pt (i + k))
    (hC : ∀ l < k, 0 ≤ C (tsF.valAt (i + l)) (tsG.valAt j)) :
    ∫ τ in tsG.grid.pt j..tsG.grid.pt (j + 1),
        C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α.deriv01 τ) ≤
      etwF tsF tsG C k (i + k) (j + 1) := by
  let τ : ℕ → ℝ := fun l => α⁻¹ (tsF.grid.pt (i + l))
  have hsub : ∀ l : ℕ, Set.Icc (τ l) (τ (l + 1)) ⊆ Set.Icc (0 : ℝ) 1 := fun l =>
    Set.Icc_subset_Icc (α⁻¹.mapsTo_Icc (tsF.grid.pt_mem_Icc (i + l))).1
      (α⁻¹.mapsTo_Icc (tsF.grid.pt_mem_Icc (i + (l + 1)))).2
  have hle := caseA_optimal_integral_le tsF tsG C hik hj τ
    (by dsimp [τ]; rw [← hα_start, α.inv_apply_self])
    (by dsimp [τ]; rw [← hα_end, α.inv_apply_self])
    (fun l _ => α⁻¹.strictMono.monotone (tsF.grid.pt_mono (Nat.le_succ (i + l))))
    (fun l _ => α.apply_inv_self (tsF.grid.pt (i + l)))
    (fun l _ => α.continuousOn_deriv01.mono (hsub l))
    (fun l _ u hu => (α.hasDerivWithinAt_deriv01 (hsub l hu)).mono (hsub l))
    (fun l _ u hu => α.deriv01_nonneg (hsub l hu))
    (fun l _ u hu => ⟨(α.apply_inv_self (tsF.grid.pt (i + l)) ▸ α.strictMono hu.1).le,
      (α.strictMono hu.2).trans_eq (α.apply_inv_self (tsF.grid.pt (i + (l + 1))))⟩)
    hC
  refine hle.trans_eq ?_
  rw [etwF_def]
  have hsum_eq : ∑ l ∈ Finset.range k, (tsF.grid.pt (i + k - l) -
      tsF.grid.pt (i + k - l - 1)) * C (tsF.valAt (i + k - l - 1)) (tsG.valAt j) ^ 2 =
      ∑ r ∈ Finset.range k, (tsF.grid.pt (i + r + 1) - tsF.grid.pt (i + r)) *
        (C (tsF.valAt (i + r)) (tsG.valAt j)) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun r =>
      (tsF.grid.pt (i + r + 1) - tsF.grid.pt (i + r)) *
        (C (tsF.valAt (i + r)) (tsG.valAt j)) ^ 2) k]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [show i + k - l - 1 = i + (k - 1 - l) by omega,
      show i + k - l = i + (k - 1 - l) + 1 by omega]
  rw [show j + 1 - 1 = j from rfl, hsum_eq]

/-- Direct `Diff01` form of Proposition 9 (`caseB_optimal_integral_le`): when
$\alpha(t_j) = s_i$ and $\alpha(t_{j+k}) = s_{i+1}$, the similarity integral on $[t_j, t_{j+k}]$
is bounded above by $G_k(i + 1, j + k)$. -/
theorem caseB_optimal_integral_le_diff01 {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (α : Diff01) {i j k : ℕ} (hi : i < n) (hjk : j + k ≤ m)
    (hα_start : α (tsG.grid.pt j) = tsF.grid.pt i)
    (hα_end : α (tsG.grid.pt (j + k)) = tsF.grid.pt (i + 1))
    (hC : ∀ l < k, 0 ≤ C (tsF.valAt i) (tsG.valAt (j + l))) :
    ∫ τ in tsG.grid.pt j..tsG.grid.pt (j + k),
        C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α.deriv01 τ) ≤
      etwG tsF tsG C k (i + 1) (j + k) := by
  have hsub : ∀ l : ℕ,
      Set.Icc (tsG.grid.pt (j + l)) (tsG.grid.pt (j + l + 1)) ⊆ Set.Icc (0 : ℝ) 1 := fun l =>
    Set.Icc_subset_Icc (tsG.grid.pt_mem_Icc (j + l)).1 (tsG.grid.pt_mem_Icc (j + l + 1)).2
  have hle := caseB_optimal_integral_le tsF tsG C hi hjk hα_start hα_end
    (fun l _ => α.continuousOn_deriv01.mono (hsub l))
    (fun l _ τ hτ => (α.hasDerivWithinAt_deriv01 (hsub l hτ)).mono (hsub l))
    (fun l _ τ hτ => α.deriv01_nonneg (hsub l hτ))
    (fun l hl τ hτ =>
      ⟨((hα_start ▸ α.strictMono.monotone
          (tsG.grid.pt_mono (Nat.le_add_right j l))).trans_lt (α.strictMono hτ.1)).le,
      (α.strictMono hτ.2).trans_le
        ((α.strictMono.monotone (tsG.grid.pt_mono (by omega : j + l + 1 ≤
          j + k))).trans_eq hα_end)⟩)
    hC
  refine hle.trans_eq ?_
  rw [etwG_def]
  have hsum_eq : ∑ l ∈ Finset.range k, (tsG.grid.pt (j + k - l) -
      tsG.grid.pt (j + k - l - 1)) * C (tsF.valAt i) (tsG.valAt (j + k - l - 1)) ^ 2 =
      ∑ r ∈ Finset.range k, (tsG.grid.pt (j + r + 1) - tsG.grid.pt (j + r)) *
        (C (tsF.valAt i) (tsG.valAt (j + r))) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun r =>
      (tsG.grid.pt (j + r + 1) - tsG.grid.pt (j + r)) *
        (C (tsF.valAt i) (tsG.valAt (j + r))) ^ 2) k]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [show j + k - l - 1 = j + (k - 1 - l) by omega,
      show j + k - l = j + (k - 1 - l) + 1 by omega]
  rw [show i + 1 - 1 = i from rfl, hsum_eq]

private lemma intervalIntegrable_one_right {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (α : Diff01) :
    IntervalIntegrable (fun τ => C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α.deriv01 τ))
      volume 0 1 := by
  refine (tsF.intervalIntegrable_generalFunSimIntegrand tsG C α 1).congr ?_
  rw [uIoc_of_le zero_le_one]; intro τ hτ; dsimp only
  rw [Diff01.one_apply, Diff01.deriv01_one (Ioc_subset_Icc_self hτ), Real.sqrt_one, mul_one]

/-- Inductive integral upper bound: if `P : InterlacingPath i j` matches $\alpha \in
\mathrm{Diff}([0, 1])$, then the similarity integral on $[0,
  t_j]$ is at most `P.score tsF tsG C`. -/
theorem integral_le_interlacingPath_score {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) (α : Diff01) :
    ∀ {i j : ℕ} (P : InterlacingPath i j), i ≤ n → j ≤ m → P.MatchesMap tsF tsG α →
      ∫ τ in (0 : ℝ)..tsG.grid.pt j,
          C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α.deriv01 τ) ≤
        P.score tsF tsG C
  | _, _, .nil, _, _, _ => by simp [tsG.grid.pt_zero]
  | _, _, .stepA (i₀ := i₀) (j₀ := j₀) (k := k) hk hi_eq hj_eq prev, hin, hjm, hP => by
    subst hi_eq; subst hj_eq
    rcases hP with ⟨hprev, hend⟩
    have hint01 := intervalIntegrable_one_right tsF tsG C α
    have hj0_mem := tsG.grid.pt_mem_Icc j₀
    have hj1_mem := tsG.grid.pt_mem_Icc (j₀ + 1)
    have hj_le : tsG.grid.pt j₀ ≤ tsG.grid.pt (j₀ + 1) := tsG.grid.pt_mono (Nat.le_succ j₀)
    have hint1 : IntervalIntegrable (fun τ => C (tsF.eval (α τ)) (tsG.eval τ) *
        Real.sqrt (α.deriv01 τ)) volume 0 (tsG.grid.pt j₀) :=
      hint01.mono_set (by
        rw [uIcc_of_le hj0_mem.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right hj0_mem.2)
    have hint2 : IntervalIntegrable (fun τ => C (tsF.eval (α τ)) (tsG.eval τ) *
        Real.sqrt (α.deriv01 τ)) volume (tsG.grid.pt j₀) (tsG.grid.pt (j₀ + 1)) :=
      hint01.mono_set (by
        rw [uIcc_of_le hj_le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hj0_mem.1 hj1_mem.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      InterlacingPath.score_stepA]
    exact add_le_add
      (integral_le_interlacingPath_score tsF tsG C hC α prev (by omega) (by omega) hprev)
      (caseA_optimal_integral_le_diff01 tsF tsG C α hin (by omega) hprev.apply_pt hend
        fun _ _ => hC _ _)
  | _, _, .stepB (i₀ := i₀) (j₀ := j₀) (p := p) hp hi_eq hj_eq prev, hin, hjm, hP => by
    subst hi_eq; subst hj_eq
    rcases hP with ⟨hprev, hend⟩
    have hint01 := intervalIntegrable_one_right tsF tsG C α
    have hj0_mem := tsG.grid.pt_mem_Icc j₀
    have hjp_mem := tsG.grid.pt_mem_Icc (j₀ + p)
    have hj_le : tsG.grid.pt j₀ ≤ tsG.grid.pt (j₀ + p) := tsG.grid.pt_mono (Nat.le_add_right j₀ p)
    have hint1 : IntervalIntegrable (fun τ => C (tsF.eval (α τ)) (tsG.eval τ) *
        Real.sqrt (α.deriv01 τ)) volume 0 (tsG.grid.pt j₀) :=
      hint01.mono_set (by
        rw [uIcc_of_le hj0_mem.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right hj0_mem.2)
    have hint2 : IntervalIntegrable (fun τ => C (tsF.eval (α τ)) (tsG.eval τ) *
        Real.sqrt (α.deriv01 τ)) volume (tsG.grid.pt j₀) (tsG.grid.pt (j₀ + p)) :=
      hint01.mono_set (by
        rw [uIcc_of_le hj_le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hj0_mem.1 hjp_mem.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      InterlacingPath.score_stepB]
    exact add_le_add
      (integral_le_interlacingPath_score tsF tsG C hC α prev (by omega) (by omega) hprev)
      (caseB_optimal_integral_le_diff01 tsF tsG C α (by omega) hjm hprev.apply_pt hend
        fun _ _ => hC _ _)

/-- Global upper bound: for any admissible $\alpha \in \mathrm{Diff}([0, 1])$, the one-sided
similarity integral is bounded above by `etwV tsF tsG C n m`. -/
theorem generalFunSimIntegrand_le_etwV {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) {α : Diff01} (hadm : AdmissibleInterlacing tsF tsG α) :
    generalFunSimIntegrand C tsF.eval tsG.eval α 1 ≤ etwV tsF tsG C n m := by
  obtain ⟨P, hP⟩ := (admissibleInterlacing_iff_exists_matchesMap tsF tsG α).mp hadm
  rw [generalFunSimIntegrand_one_right, ← tsG.grid.pt_last]
  exact (integral_le_interlacingPath_score tsF tsG C hC α P le_rfl le_rfl hP).trans
    (P.score_le_etwV tsF tsG C)

/-- Two-sided global upper bound: for any admissible pair $(\alpha, \beta) \in
\mathrm{Diff}([0, 1])^2$, `generalFunSimIntegrand C tsF.eval tsG.eval α β ≤ etwV tsF tsG C n m`. -/
theorem generalFunSimIntegrand_pair_le_etwV {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) {α β : Diff01} (hadm : AdmissibleInterlacingPair tsF tsG α β) :
    generalFunSimIntegrand C tsF.eval tsG.eval α β ≤ etwV tsF tsG C n m := by
  rw [generalFunSimIntegrand_eq_mul_inv_one]
  exact generalFunSimIntegrand_le_etwV tsF tsG C hC
    ((admissibleInterlacingPair_iff_mul_inv tsF tsG α β).mp hadm)

/-! ### Smooth $C^1$ attainment and exact supremum equality -/

private lemma mul_list_sum (c : ℝ) : ∀ l : List ℝ, c * l.sum = (l.map (c * ·)).sum
  | [] => by simp
  | x :: xs => by simp [mul_add, mul_list_sum c xs]

private lemma interlacingPath_score_nonneg {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) :
    ∀ {i j : ℕ} (P : InterlacingPath i j), 0 ≤ P.score tsF tsG C
  | _, _, .nil => by rw [InterlacingPath.score_nil]
  | _, _, .stepA _ _ _ prev => by
    rw [InterlacingPath.score_stepA, etwF_def]
    exact add_nonneg (interlacingPath_score_nonneg tsF tsG C prev) (Real.sqrt_nonneg _)
  | _, _, .stepB _ _ _ prev => by
    rw [InterlacingPath.score_stepB, etwG_def]
    exact add_nonneg (interlacingPath_score_nonneg tsF tsG C prev) (Real.sqrt_nonneg _)

/-- Smooth $C^1$ attainment: for every $\varepsilon > 0$, there exists an admissible
$\alpha \in \mathrm{Diff}([0, 1])$ whose similarity integral exceeds $V(n, m) - \varepsilon$. -/
theorem exists_admissible_diff01_score_gt {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : Diff01, AdmissibleInterlacing tsF tsG α ∧
      etwV tsF tsG C n m - ε < generalFunSimIntegrand C tsF.eval tsG.eval α 1 := by
  set V := etwV tsF tsG C n m
  obtain ⟨P, hP_score⟩ :=
    exists_interlacingPath_score_eq_etwV tsF tsG C n m (Or.inr ⟨tsF.grid.pos, tsG.grid.pos⟩)
  have hV_nn : 0 ≤ V := by
    rw [show V = etwV tsF tsG C n m from rfl, ← hP_score]
    exact interlacingPath_score_nonneg tsF tsG C P
  let q : ℝ := if V = 0 then 1 / 2 else max (1 / 2) (1 - ε / (3 * V))
  have hq_ge : 1 / 2 ≤ q := by
    by_cases hV0 : V = 0
    · simp [q, hV0]
    · simp only [q, hV0, ↓reduceIte]; exact le_max_left _ _
  have hq_lt : q < 1 := by
    by_cases hV0 : V = 0
    · simp [q, hV0]; norm_num
    · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      have hdiv : 0 < ε / (3 * V) := div_pos hε (by positivity)
      simp only [q, hV0, ↓reduceIte]
      exact max_lt (by norm_num) (by linarith)
  have hq_pos : 0 < q := by linarith
  set θ : ℝ := q
  set η : ℝ := 1 - q ^ 2
  have hθ0 : 0 < θ := hq_pos
  have hθ1 : θ < 1 := hq_lt
  have hη0 : 0 < η := by nlinarith
  have hη1 : η < 1 := by nlinarith
  let segs := P.toWarpingSegs tsF tsG C η
  have hwf : SegsWellFormed segs 0 1 0 1 := by
    simpa [segs, tsG.grid.pt_last, tsF.grid.pt_last] using
      toWarpingSegs_wellFormed tsF tsG C hη0 hη1 P le_rfl le_rfl
  obtain ⟨α, hα⟩ := exists_diff01_realizing_segs segs hwf hθ0 hθ1
  have hadm : AdmissibleInterlacing tsF tsG α :=
    (admissibleInterlacing_iff_exists_matchesMap tsF tsG α).mpr
      ⟨P, toWarpingSegs_matchesMap tsF tsG C hη0 hη1 α P le_rfl le_rfl
        fun seg hs => ⟨(hα seg hs).1, (hα seg hs).2.1⟩⟩
  refine ⟨α, hadm, ?_⟩
  have hint_eq : generalFunSimIntegrand C tsF.eval tsG.eval α 1 =
      (segs.map fun seg => ∫ τ in seg.aL..seg.aR,
        C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α.deriv01 τ)).sum := by
    rw [generalFunSimIntegrand_one_right]
    exact hwf.integral_eq_sum (intervalIntegrable_one_right tsF tsG C α)
  have hseg_le : ∀ seg ∈ segs,
      θ * (C (tsF.valAt seg.fIdx) (tsG.valAt seg.gIdx) *
        Real.sqrt ((seg.aR - seg.aL) * (seg.bR - seg.bL))) ≤
      ∫ τ in seg.aL..seg.aR,
        C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α.deriv01 τ) := by
    intro seg hs
    have hIn := toWarpingSegs_insideGrids tsF tsG C hη0 hη1 P le_rfl le_rfl seg hs
    obtain ⟨hL, hR, hint_seg⟩ := hα seg hs
    have ha : seg.aL ≤ seg.aR := (hwf.mem_bounds hs).1.le
    have hcongr : ∫ τ in seg.aL..seg.aR,
        C (tsF.eval (α τ)) (tsG.eval τ) * Real.sqrt (α.deriv01 τ) =
        C (tsF.valAt seg.fIdx) (tsG.valAt seg.gIdx) *
          ∫ τ in seg.aL..seg.aR, Real.sqrt (α.deriv01 τ) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ha,
        intervalIntegral.integral_of_le ha, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
      obtain ⟨hg, hf⟩ := eval_eq_valAt_on_seg tsF tsG α seg hIn hL hR hτ
      rw [hf, hg]
    rw [hcongr, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hint_seg (hC _ _)
  have hsum_le : θ * (segs.map fun seg => C (tsF.valAt seg.fIdx) (tsG.valAt seg.gIdx) *
      Real.sqrt ((seg.aR - seg.aL) * (seg.bR - seg.bL))).sum ≤
      generalFunSimIntegrand C tsF.eval tsG.eval α 1 := by
    rw [hint_eq, mul_list_sum, List.map_map, Function.comp_def]
    exact List.sum_le_sum hseg_le
  have hscore_le : q ^ 2 * V ≤ generalFunSimIntegrand C tsF.eval tsG.eval α 1 := by
    have hprod : θ * Real.sqrt (1 - η) = q ^ 2 := by
      dsimp [θ, η]; rw [sub_sub_cancel, Real.sqrt_sq hq_pos.le]; ring
    have h1 := mul_le_mul_of_nonneg_left
      (toWarpingSegs_score_ge tsF tsG C hC hη0 hη1 P le_rfl le_rfl) hθ0.le
    rw [← mul_assoc, hprod, hP_score] at h1
    exact h1.trans hsum_le
  by_cases hV0 : V = 0
  · rw [hV0, zero_sub]
    exact lt_of_lt_of_le (neg_lt_zero.mpr hε)
      (generalFunSimIntegrand_nonneg C tsF.eval tsG.eval α 1 hC)
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    have hq_sub : 1 - ε / (3 * V) ≤ q := by
      simp only [q, hV0, ↓reduceIte]; exact le_max_right _ _
    have hstrict : V - ε < q ^ 2 * V := by
      rcases le_or_gt ε (3 * V) with hle | hgt
      · have h0 : 0 ≤ 1 - ε / (3 * V) := by
          rw [sub_nonneg, div_le_one (by positivity)]; exact hle
        have hsq : (1 - ε / (3 * V)) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ h0 hq_sub 2
        have hid : (1 - ε / (3 * V)) ^ 2 * V - (V - ε) =
            ε / 3 + (ε / (3 * V)) ^ 2 * V := by
          field_simp [hV_pos.ne']; ring
        have hpos : 0 < ε / 3 + (ε / (3 * V)) ^ 2 * V := by positivity
        nlinarith
      · have h1 : V - ε < 0 := by linarith
        have h2 : 0 ≤ q ^ 2 * V := mul_nonneg (sq_nonneg q) hV_nn
        linarith
    exact hstrict.trans_le hscore_le

/-- Non-negativity of the dynamic programming value $V(n, m)$ for nonnegative kernels. -/
theorem etwV_nonneg {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) : 0 ≤ etwV tsF tsG C n m := by
  obtain ⟨α, hadm, _⟩ := exists_admissible_diff01_score_gt tsF tsG C hC zero_lt_one
  exact (generalFunSimIntegrand_nonneg C tsF.eval tsG.eval α 1 hC).trans
    (generalFunSimIntegrand_le_etwV tsF tsG C hC hadm)

/-- Boundedness above of `generalFunSimIntegrand` over admissible `Diff01` parametrizations. -/
theorem bddAbove_admissible_diff01_generalFunSimIntegrand {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) :
    BddAbove (Set.range fun α : {α : Diff01 // AdmissibleInterlacing tsF tsG α} =>
      generalFunSimIntegrand C tsF.eval tsG.eval α.1 1) :=
  ⟨etwV tsF tsG C n m, by
    rintro _ ⟨⟨α, hadm⟩, rfl⟩
    exact generalFunSimIntegrand_le_etwV tsF tsG C hC hadm⟩

/-- Exact supremum optimality over admissible `Diff01` parametrizations:
$$\sup_{\alpha \in \mathrm{Diff}_{\mathrm{adm}}([0, 1])}
  \int_0^1 C(f(\alpha(\tau)), g(\tau))\sqrt{\alpha'(\tau)}\,d\tau = V(n, m).$$ -/
theorem sSup_admissible_diff01_generalFunSimIntegrand_eq_etwV {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) :
    sSup (Set.range fun α : {α : Diff01 // AdmissibleInterlacing tsF tsG α} =>
      generalFunSimIntegrand C tsF.eval tsG.eval α.1 1) = etwV tsF tsG C n m := by
  obtain ⟨α₀, hadm₀, _⟩ := exists_admissible_diff01_score_gt tsF tsG C hC zero_lt_one
  have hne : (Set.range fun α : {α : Diff01 // AdmissibleInterlacing tsF tsG α} =>
      generalFunSimIntegrand C tsF.eval tsG.eval α.1 1).Nonempty :=
    ⟨_, ⟨⟨α₀, hadm₀⟩, rfl⟩⟩
  have hbdd := bddAbove_admissible_diff01_generalFunSimIntegrand tsF tsG C hC
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨⟨α, hadm⟩, rfl⟩
    exact generalFunSimIntegrand_le_etwV tsF tsG C hC hadm
  · by_contra! hlt
    obtain ⟨α, hadm, hgt⟩ :=
      exists_admissible_diff01_score_gt tsF tsG C hC (sub_pos.mpr hlt)
    have hle : generalFunSimIntegrand C tsF.eval tsG.eval α 1 ≤
        sSup (Set.range fun α : {α : Diff01 // AdmissibleInterlacing tsF tsG α} =>
          generalFunSimIntegrand C tsF.eval tsG.eval α.1 1) :=
      le_csSup hbdd ⟨⟨α, hadm⟩, rfl⟩
    linarith

/-- Two-sided exact supremum optimality over admissible pairs
`AdmissibleInterlacingPair tsF tsG α β`. -/
theorem sSup_admissible_pair_generalFunSimIntegrand_eq_etwV {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) :
    sSup (Set.range fun p : {p : Diff01 × Diff01 // AdmissibleInterlacingPair tsF tsG p.1 p.2} =>
      generalFunSimIntegrand C tsF.eval tsG.eval p.1.1 p.1.2) = etwV tsF tsG C n m := by
  rw [← sSup_admissible_diff01_generalFunSimIntegrand_eq_etwV tsF tsG C hC]
  congr 1; ext y
  simp only [Set.mem_range, Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨α, β, hadm, rfl⟩
    exact ⟨α * β⁻¹, (admissibleInterlacingPair_iff_mul_inv tsF tsG α β).mp hadm,
      (generalFunSimIntegrand_eq_mul_inv_one C tsF.eval tsG.eval α β).symm⟩
  · rintro ⟨α, hadm, rfl⟩
    exact ⟨α, 1, (admissibleInterlacingPair_one_right tsF tsG α).mpr hadm, rfl⟩

private lemma exists_val_eq_eval_of_mem_Ico {X : Type*} {n : ℕ} (ts : TimeSeries X n)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ i : Fin n, ts.eval t = ts.val i := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k => ts.grid.pts k ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
    simpa [ts.grid.pts_zero] using ht.1⟩⟩
  let k₀ := S.max' hS
  have hk₀ : ts.grid.pts k₀ ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hk₀_lt : k₀ < Fin.last n := by
    by_contra hge
    have : k₀ = Fin.last n := le_antisymm k₀.le_last (not_lt.mp hge)
    rw [this, ts.grid.pts_last] at hk₀
    linarith [ht.2]
  let iFin : Fin n := ⟨k₀.val, hk₀_lt⟩
  have hi_cast : iFin.castSucc = k₀ := Fin.ext rfl
  have hlt_succ : t < ts.grid.pts iFin.succ := by
    by_contra hge
    push Not at hge
    have hmem : iFin.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    have hle := Finset.le_max' S iFin.succ hmem
    have hlt : k₀ < iFin.succ := by change k₀.val < k₀.val + 1; omega
    exact not_le_of_gt hlt hle
  exact ⟨iFin, ts.eval_of_mem_Ico iFin ⟨hi_cast ▸ hk₀, hlt_succ⟩⟩

/-- Comparison with the unrestricted similarity coefficient: $V(n, m) \le K_C(f, g)$. -/
theorem etwV_le_generalFunSim {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) :
    etwV tsF tsG C n m ≤ generalFunSim C tsF.eval tsG.eval := by
  let p₀ : Fin n × Fin m := (⟨0, tsF.grid.pos⟩, ⟨0, tsG.grid.pos⟩)
  let S := Finset.univ.image (fun p : Fin n × Fin m => C (tsF.val p.1) (tsG.val p.2))
  set M := S.max' ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p₀)⟩
  have hM_bound : ∀ i j, C (tsF.val i) (tsG.val j) ≤ M := fun i j =>
    Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  have hM_nn : 0 ≤ M := le_trans (hC _ _) (hM_bound p₀.1 p₀.2)
  have hbdd : BddAbove (Set.range fun p : Diff01 × Diff01 =>
      generalFunSimIntegrand C tsF.eval tsG.eval p.1 p.2) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨α, β⟩, rfl⟩
    have hint_M : IntervalIntegrable
        (fun τ => M * (Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul
        ((Real.continuous_sqrt.comp_continuousOn α.continuousOn_deriv01).mul
          (Real.continuous_sqrt.comp_continuousOn β.continuousOn_deriv01))
    have hle : generalFunSimIntegrand C tsF.eval tsG.eval α β ≤
        M * hellingerSim α β := by
      rw [generalFunSimIntegrand_def, hellingerSim_def, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have h1 : MeasureTheory.IntegrableOn
          (fun τ => C (tsF.eval (α τ)) (tsG.eval (β τ)) *
            Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ))
          (Set.Ioo 0 1) volume :=
        ((tsF.intervalIntegrable_generalFunSimIntegrand tsG C α β).1).mono_set
          Set.Ioo_subset_Ioc_self
      have h2 : MeasureTheory.IntegrableOn
          (fun τ => M * (Real.sqrt (α.deriv01 τ) * Real.sqrt (β.deriv01 τ)))
          (Set.Ioo 0 1) volume :=
        hint_M.1.mono_set Set.Ioo_subset_Ioc_self
      refine MeasureTheory.setIntegral_mono_on h1 h2 measurableSet_Ioo fun τ hτ => ?_
      have hα_mem : α τ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(α.map_zero ▸ α.strictMono hτ.1).le, α.map_one ▸ α.strictMono hτ.2⟩
      have hβ_mem : β τ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(β.map_zero ▸ β.strictMono hτ.1).le, β.map_one ▸ β.strictMono hτ.2⟩
      obtain ⟨i, hi⟩ := exists_val_eq_eval_of_mem_Ico tsF hα_mem
      obtain ⟨j, hj⟩ := exists_val_eq_eval_of_mem_Ico tsG hβ_mem
      rw [hi, hj, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM_bound i j)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact hle.trans (mul_le_of_le_one_right hM_nn (hellingerSim_le_one α β))
  rw [← sSup_admissible_diff01_generalFunSimIntegrand_eq_etwV tsF tsG C hC, generalFunSim_def]
  obtain ⟨α₀, hadm₀, _⟩ := exists_admissible_diff01_score_gt tsF tsG C hC zero_lt_one
  refine csSup_le ⟨_, ⟨⟨α₀, hadm₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨α, _⟩, rfl⟩
  exact le_csSup hbdd ⟨(α, 1), rfl⟩

private lemma hellingerFunSimIntegrand_eq_generalFunSimIntegrand {X : Type*} [MetricSpace X]
    {n m : ℕ} (tsF : TimeSeries X n) (tsG : TimeSeries X m) (α β : Diff01) :
    hellingerFunSimIntegrand tsF.toFiniteDiscontFun01 tsG.toFiniteDiscontFun01 α β =
      generalFunSimIntegrand (fun x y : X => Real.exp (-dist x y)) tsF.eval tsG.eval α β := by
  rw [hellingerFunSimIntegrand_def, generalFunSimIntegrand_def]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hτ
  rw [tsF.toFiniteDiscontFun01_apply_of_mem (α.mapsTo_Icc hτ),
    tsG.toFiniteDiscontFun01_apply_of_mem (β.mapsTo_Icc hτ)]

private lemma hellingerFunSim_eq_generalFunSim {X : Type*} [MetricSpace X]
    {n m : ℕ} (tsF : TimeSeries X n) (tsG : TimeSeries X m) :
    hellingerFunSim tsF.toFiniteDiscontFun01 tsG.toFiniteDiscontFun01 =
      generalFunSim (fun x y : X => Real.exp (-dist x y)) tsF.eval tsG.eval := by
  rw [hellingerFunSim_def, generalFunSim_def]
  simp_rw [hellingerFunSimIntegrand_eq_generalFunSimIntegrand]

/-- Specialization of one-sided supremum optimality to the Hellinger similarity kernel
$C(x, y) = \exp(-\rho(x, y))$ on a metric space $X$. -/
theorem sSup_admissible_diff01_hellingerFunSimIntegrand_eq_etwV {X : Type*} [MetricSpace X]
    {n m : ℕ} (tsF : TimeSeries X n) (tsG : TimeSeries X m) :
    sSup (Set.range fun α : {α : Diff01 // AdmissibleInterlacing tsF tsG α} =>
      hellingerFunSimIntegrand tsF.toFiniteDiscontFun01 tsG.toFiniteDiscontFun01 α.1 1) =
      etwV tsF tsG (fun x y : X => Real.exp (-dist x y)) n m := by
  simp_rw [hellingerFunSimIntegrand_eq_generalFunSimIntegrand]
  exact sSup_admissible_diff01_generalFunSimIntegrand_eq_etwV tsF tsG
    (fun x y : X => Real.exp (-dist x y)) fun _ _ => (Real.exp_pos _).le

/-- Specialization of two-sided supremum optimality to the Hellinger similarity kernel
$C(x, y) = \exp(-\rho(x, y))$ on a metric space $X$. -/
theorem sSup_admissible_pair_hellingerFunSimIntegrand_eq_etwV {X : Type*} [MetricSpace X]
    {n m : ℕ} (tsF : TimeSeries X n) (tsG : TimeSeries X m) :
    sSup (Set.range fun p : {p : Diff01 × Diff01 // AdmissibleInterlacingPair tsF tsG p.1 p.2} =>
      hellingerFunSimIntegrand tsF.toFiniteDiscontFun01 tsG.toFiniteDiscontFun01 p.1.1 p.1.2) =
      etwV tsF tsG (fun x y : X => Real.exp (-dist x y)) n m := by
  simp_rw [hellingerFunSimIntegrand_eq_generalFunSimIntegrand]
  exact sSup_admissible_pair_generalFunSimIntegrand_eq_etwV tsF tsG
    (fun x y : X => Real.exp (-dist x y)) fun _ _ => (Real.exp_pos _).le

/-- Comparison between the Elastic Time Warping table $V(n, m)$ and the unrestricted Hellinger
similarity coefficient $K(f, g)$ for piecewise constant time series on a metric space $X$. -/
theorem etwV_le_hellingerFunSim {X : Type*} [MetricSpace X]
    {n m : ℕ} (tsF : TimeSeries X n) (tsG : TimeSeries X m) :
    etwV tsF tsG (fun x y : X => Real.exp (-dist x y)) n m ≤
      hellingerFunSim tsF.toFiniteDiscontFun01 tsG.toFiniteDiscontFun01 := by
  rw [hellingerFunSim_eq_generalFunSim]
  exact etwV_le_generalFunSim tsF tsG (fun x y : X => Real.exp (-dist x y))
    fun _ _ => (Real.exp_pos _).le

/-! ### Non-vacuity witnesses -/

/-- When two time series of the same length share the same time grid, the identity diffeomorphism
`1 : Diff01` is admissible. -/
theorem admissibleInterlacing_one_of_grid_eq {X : Type*} {n : ℕ}
    {tsF tsG : TimeSeries X n} (hgrid : tsF.grid = tsG.grid) :
    AdmissibleInterlacing tsF tsG 1 := by
  rw [AdmissibleInterlacing_def]
  intro i j hi hj hij
  rw [Diff01.one_apply, hgrid] at hij
  have hij_eq : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hij (tsG.grid.pt_strictMonoOn hlt hj.le).ne'
    · exact absurd hij (tsG.grid.pt_strictMonoOn hgt hi.le).ne
  subst hij_eq
  exact Or.inl ⟨1, le_rfl, hi, by rw [Diff01.one_apply, hgrid]⟩

/-- Non-vacuity witness: the identity diffeomorphism `1 : Diff01` is admissible for
`benchmarkSeriesTwo 0 1`. -/
theorem benchmarkSeriesTwo_admissibleInterlacing_one :
    AdmissibleInterlacing (benchmarkSeriesTwo 0 1) (benchmarkSeriesTwo 0 1) 1 :=
  admissibleInterlacing_one_of_grid_eq rfl

/-- Non-vacuity witness instantiating `sSup_admissible_diff01_hellingerFunSimIntegrand_eq_etwV`
on `benchmarkSeriesTwo 0 1`, showing admissibility of `1`, strict positivity of $V(2, 2)$, and
exact supremum equality. -/
theorem benchmarkSeriesTwo_optimality_witness :
    let ts := benchmarkSeriesTwo 0 1
    let C : ℝ → ℝ → ℝ := fun x y => Real.exp (-dist x y)
    AdmissibleInterlacing ts ts 1 ∧
    0 < etwV ts ts C 2 2 ∧
    sSup (Set.range fun α : {α : Diff01 // AdmissibleInterlacing ts ts α} =>
      hellingerFunSimIntegrand ts.toFiniteDiscontFun01 ts.toFiniteDiscontFun01 α.1 1) =
      etwV ts ts C 2 2 := by
  intro ts C
  refine ⟨benchmarkSeriesTwo_admissibleInterlacing_one, ?_,
    sSup_admissible_diff01_hellingerFunSimIntegrand_eq_etwV ts ts⟩
  rw [etwV_recurrence ts ts C (by decide) (by decide)]
  refine lt_of_lt_of_le ?_ (le_trans (Finset.le_sup'
    (f := fun k => etwV ts ts C (2 - k) 1 + etwF ts ts C k 2 2)
    (Finset.mem_Ico.mpr ⟨le_rfl, by decide⟩)) (le_max_left _ _))
  rw [show (2 - 1 : ℕ) = 1 from rfl, etwV_of_right_one ts ts C le_rfl, etwF_def, etwF_def]
  have hstep : 0 < ts.grid.pt 1 - ts.grid.pt 0 := ts.grid.step_pos (by decide)
  have hpos1 : 0 < Real.sqrt ((ts.grid.pt 1 - ts.grid.pt 0) *
      ∑ l ∈ Finset.range 1, (ts.grid.pt (1 - l) - ts.grid.pt (1 - l - 1)) *
        (C (ts.valAt (1 - l - 1)) (ts.valAt 0)) ^ 2) := by
    rw [Finset.sum_range_one]
    exact Real.sqrt_pos.mpr (mul_pos hstep (mul_pos hstep (sq_pos_of_pos (Real.exp_pos _))))
  exact add_pos_of_pos_of_nonneg hpos1 (Real.sqrt_nonneg _)

end Papers.arxiv_2603_08807
