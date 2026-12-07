module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Shutty, Mary Wootters, "Low-bandwidth
   recovery of linear functions of Reed-Solomon-encoded data", arXiv:2107.11847 (v1),
   https://arxiv.org/abs/2107.11847, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.117. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.MDSCoveringRadius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2107_11847.LowerBounds
public import Papers.arxiv_2107_11847.RSFramework

/-!
# MDS and Reed–Solomon Bandwidth Lower Bounds and Boundary Counterexamples

This module completes the formalization of Appendix A (`lb.tex`) of Shutty and Wootters
(*Low-bandwidth recovery of linear functions of Reed-Solomon-encoded data*, `arXiv:2107.11847v1`):

1. **MDS and Reed–Solomon covering-radius lower bounds (`corollary_lb_rs`,
   `corollary_lb_mds_of_conjecture`, `corollary_lb_mds_unconditional`)**: Corollary 20,
   proving `b ≥ n * log_q(n / (n - k + 3))`:
   * unconditionally for all `[n, k]` Reed–Solomon codes (`k + 2 ≤ n`) using the exact
     dual covering radius `coveringRadius (reedSolomonCode α k)^⊥ = k`,
   * unconditionally for general `[n, k]` MDS codes (`k + 2 ≤ n`) when `n = k + 2` or
     `k ≤ 3`, and
   * conditionally on the open Bartoli–Giulietti–Platoni conjecture
     `InformationTheory.MdsCoveringRadiusLowerBoundConjecture` for arbitrary `[n, k]` MDS codes
     with `k + 2 ≤ n`.
2. **Boundary counterexamples (`counterexample_obs_nonmax_lb_k_eq_n`,
   `counterexample_mds_covering_and_length_at_k_one`, `counterexample_rem_specialSigma_mod_pred`,
   `counterexample_def_good_strict_jMin_lt_d`, `counterexample_thm_informal_noninteger_k`)**:
   explicit disproofs and witnesses under standard Lean axioms showing why `k < n` is necessary in
   Observation 18 and why `2 ≤ k ≤ n - 2` is necessary for the unrestricted
   covering-radius and `n ≤ 2Q` assertions in `lb.tex:48, 61`.

## Main declarations

* `Papers.arxiv_2107_11847.corollary_lb_rs`: unconditional Reed–Solomon case of Corollary 20.
* `Papers.arxiv_2107_11847.corollary_lb_mds_of_conjecture`: general MDS case of Corollary 20
  conditional on `InformationTheory.MdsCoveringRadiusLowerBoundConjecture`.
* `Papers.arxiv_2107_11847.corollary_lb_mds_unconditional`: unconditional general MDS case of
  Corollary 20 for `n = k + 2` or `k ≤ 3`.
* `Papers.arxiv_2107_11847.counterexample_obs_nonmax_lb_k_eq_n`,
  `Papers.arxiv_2107_11847.counterexample_mds_covering_and_length_at_k_one`,
  `Papers.arxiv_2107_11847.counterexample_rem_specialSigma_mod_pred`,
  `Papers.arxiv_2107_11847.counterexample_def_good_strict_jMin_lt_d`,
  `Papers.arxiv_2107_11847.counterexample_thm_informal_noninteger_k`: boundary counterexamples
  and witnesses documented in `README.md` (`## Formalization Notes`).

## Source correspondence

* `lb.tex:37-62` (Corollary 20): `corollary_lb_rs`, `corollary_lb_mds_of_conjecture`,
  `corollary_lb_mds_unconditional`.
* `lb.tex:15-21, 48, 61`, `framework.tex:29, 35`, `intro.tex:94`:
  `counterexample_obs_nonmax_lb_k_eq_n`, `counterexample_mds_covering_and_length_at_k_one`,
  `counterexample_rem_specialSigma_mod_pred`, `counterexample_def_good_strict_jMin_lt_d`,
  `counterexample_thm_informal_noninteger_k`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details on Corollary 20 (`lb.tex:37-62`),
Observation 18 (`lb.tex:15-21`), Remark 6 (`framework.tex:29`), Definition 8
(`framework.tex:35`), and Theorem 3 (`intro.tex:94`).
-/

public section

open Finset Function InformationTheory Matrix Set Submodule TauCeti
open scoped Matrix

namespace Papers.arxiv_2107_11847

/-! ### MDS and Reed–Solomon Bandwidth Lower Bounds (Corollary 20) -/

section MDSCorollaries

/-- Core reduction from dual covering radius `k - 1 ≤ coveringRadius C^⊥` and length bound
`n ≤ 2 * Q` to the `n * log_q(n / (n - k + 3))` bandwidth lower bound (Corollary 20). -/
private theorem lower_bound_of_dual_coveringRadius_ge
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Fintype F] [Algebra B F] [DecidableEq F]
    [Fintype ι]
    {G : Matrix (Fin k) ι F}
    (hnk2 : k + 2 ≤ Fintype.card ι)
    (hn2Q : Fintype.card ι ≤ 2 * Fintype.card F)
    (hcr : k - 1 ≤ coveringRadius (G.generatedBy.euclideanDual : Set (ι → F)))
    {ζ : Module.Basis τ B F}
    {φ : (Fin k → F) → (ι → Submodule B F)} {b : ℝ}
    (hφ : ProvidesLinearEvaluationScheme B G ζ Set.univ φ b) :
    let q := Fintype.card B
    let n := Fintype.card ι
    (n : ℝ) * Real.logb (q : ℝ) ((n : ℝ) / ((n - k + 3 : ℕ) : ℝ)) ≤ b := by
  classical
  set q : ℕ := Fintype.card B
  set Q : ℕ := Fintype.card F
  set n : ℕ := Fintype.card ι
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hQ2 : 2 ≤ Q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk3_pos : (0 : ℝ) < ((n - k + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hclog : 1 ≤ Nat.clog 2 q := Nat.clog_pos (by decide) (by omega)
  have hne_dual : (G.generatedBy.euclideanDual : Set (ι → F)).Nonempty :=
    ⟨0, G.generatedBy.euclideanDual.zero_mem⟩
  have hex_w : ∃ w : ι → F, ∀ y ∈ G.generatedBy.euclideanDual, k - 1 ≤ hammingDist w y := by
    by_cases hk1 : k ≤ 1
    · refine ⟨0, fun _ _ ↦ ?_⟩
      have hk_zero : k - 1 = 0 := by omega
      rw [hk_zero]
      exact Nat.zero_le _
    · have hnot_le : ¬ coveringRadius (G.generatedBy.euclideanDual : Set (ι → F)) ≤ k - 2 := by
        omega
      rw [coveringRadius_le_iff hne_dual, not_forall] at hnot_le
      obtain ⟨w, hw_not⟩ := hnot_le
      refine ⟨w, fun y hy ↦ ?_⟩
      by_contra hlt
      apply hw_not
      refine ⟨y, hy, mem_hammingBall.mpr ?_⟩
      rw [hammingDist_comm] at hlt
      omega
  obtain ⟨w, hw_dist⟩ := hex_w
  let p : Fin k → F := G *ᵥ w
  obtain ⟨_, hsch_all⟩ := (providesLinearEvaluationScheme_iff B G ζ Set.univ φ b).mp hφ
  have hlb := proposition_lb (hsch_all p (Set.mem_univ p)).1 (by dsimp only [p]) hw_dist
  have hsym_le_b : ((linearSchemeSymbolCost (φ p) : ℕ) : ℝ) ≤ b := by
    have h1 : ((linearSchemeSymbolCost (φ p) : ℕ) : ℝ) ≤ linearSchemeBandwidth B (φ p) := by
      rw [linearSchemeBandwidth_def, Nat.cast_mul]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hclog)
    exact h1.trans (hsch_all p (Set.mem_univ p)).2
  have hdenom_le : 1 - (1 - 1 / (Q : ℝ)) * (((k - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      ((n - k + 3 : ℕ) : ℝ) / (n : ℝ) := by
    have hcast_nk3 : ((n - k + 3 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 3 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hcast_nk3]
    have hn2Q_real : (n : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hn2Q
    have hQ_ge_n2 : (n : ℝ) / 2 ≤ (Q : ℝ) := by linarith
    have hk_le_n : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ n)
    have hprod_ge : ((k - 1 : ℕ) : ℝ) / (Q : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hQ_pos]
      linarith
    have h1Q : (1 - 1 / (Q : ℝ)) * (((k - 1 : ℕ) : ℝ) / (n : ℝ)) ≥
        ((k : ℝ) - 3) / (n : ℝ) := by
      have hsplit : (1 - 1 / (Q : ℝ)) * (((k - 1 : ℕ) : ℝ) / (n : ℝ)) =
          ((k - 1 : ℕ) : ℝ) / (n : ℝ) - (((k - 1 : ℕ) : ℝ) / (Q : ℝ)) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hQ_pos]
      rw [hsplit]
      have h1 : (((k - 1 : ℕ) : ℝ) / (Q : ℝ)) / (n : ℝ) ≤ 2 / (n : ℝ) :=
        div_le_div_of_nonneg_right hprod_ge (le_of_lt hn_pos)
      by_cases hk0 : k = 0
      · subst hk0
        simp only [zero_tsub, CharP.cast_eq_zero, zero_div, sub_zero]
        linarith [show ((0 : ℝ) - 3) / (n : ℝ) ≤ 0 from
          div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hn_pos)]
      · have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hk1_eq] at h1 ⊢
        have hsub_div : ((k : ℝ) - 1) / (n : ℝ) - 2 / (n : ℝ) = ((k : ℝ) - 3) / (n : ℝ) := by
          ring
        linarith
    have hsub_eq : ((n : ℝ) - (k : ℝ) + 3) / (n : ℝ) = 1 - ((k : ℝ) - 3) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
      ring
    rw [hsub_eq]
    linarith
  have h1Q_nonneg : 0 ≤ 1 - 1 / (Q : ℝ) := by
    have : 1 / (Q : ℝ) ≤ 1 := (div_le_one hQ_pos).mpr (by exact_mod_cast (by omega : 1 ≤ Q))
    linarith
  have hdenom_pos : 0 < 1 - (1 - 1 / (Q : ℝ)) * (((k - 1 : ℕ) : ℝ) / (n : ℝ)) := by
    have hlt : ((k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
    have h1 : (1 - 1 / (Q : ℝ)) * (((k - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 - 1 / (Q : ℝ) :=
      mul_le_of_le_one_right h1Q_nonneg hlt
    linarith [show (0 : ℝ) < 1 / (Q : ℝ) from one_div_pos.mpr hQ_pos]
  have hinv_ge : (n : ℝ) / ((n - k + 3 : ℕ) : ℝ) ≤
      1 / (1 - (1 - 1 / (Q : ℝ)) * (((k - 1 : ℕ) : ℝ) / (n : ℝ))) := by
    have hrec : 1 / (((n - k + 3 : ℕ) : ℝ) / (n : ℝ)) = (n : ℝ) / ((n - k + 3 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hnk3_pos]
    rw [← hrec]
    exact one_div_le_one_div_of_le hdenom_pos hdenom_le
  have hlog_mono :
      Real.logb (q : ℝ) ((n : ℝ) / ((n - k + 3 : ℕ) : ℝ)) ≤
        Real.logb (q : ℝ) (1 / (1 - (1 - 1 / (Q : ℝ)) * (((k - 1 : ℕ) : ℝ) / (n : ℝ)))) :=
    (Real.logb_le_logb hq_gt1 (div_pos hn_pos hnk3_pos) (one_div_pos.mpr hdenom_pos)).mpr hinv_ge
  exact (mul_le_mul_of_nonneg_left hlog_mono (le_of_lt hn_pos)).trans (hlb.trans hsym_le_b)

/-- Helper for `k ≤ 1`: when `k ≤ 1` and `k + 2 ≤ n`, `n * log_q(n / (n - k + 3)) ≤ 0 ≤ b`. -/
private lemma corollary_lb_of_finrank_le_one
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Algebra B F] [Fintype ι]
    {G : Matrix (Fin k) ι F}
    (hk : k ≤ 1) (hnk2 : k + 2 ≤ Fintype.card ι)
    {ζ : Module.Basis τ B F}
    {φ : (Fin k → F) → (ι → Submodule B F)} {b : ℝ}
    (hφ : ProvidesLinearEvaluationScheme B G ζ Set.univ φ b) :
    let q := Fintype.card B
    let n := Fintype.card ι
    (n : ℝ) * Real.logb (q : ℝ) ((n : ℝ) / ((n - k + 3 : ℕ) : ℝ)) ≤ b := by
  have hb0 : 0 ≤ b := ((providesLinearEvaluationScheme_iff B G ζ Set.univ φ b).mp hφ).1
  have hq2 : 2 ≤ Fintype.card B := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq_gt1 : (1 : ℝ) < (Fintype.card B : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk3_pos : (0 : ℝ) < ((Fintype.card ι - k + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_le1 : (Fintype.card ι : ℝ) / ((Fintype.card ι - k + 3 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hnk3_pos]
    exact Nat.cast_le.mpr (by omega)
  have hlog_nonpos :
      Real.logb (Fintype.card B : ℝ)
        ((Fintype.card ι : ℝ) / ((Fintype.card ι - k + 3 : ℕ) : ℝ)) ≤ 0 :=
    Real.logb_nonpos hq_gt1 (div_nonneg (le_of_lt hn_pos) (le_of_lt hnk3_pos)) hratio_le1
  have hmul_nonpos :
      (Fintype.card ι : ℝ) * Real.logb (Fintype.card B : ℝ)
        ((Fintype.card ι : ℝ) / ((Fintype.card ι - k + 3 : ℕ) : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hn_pos) hlog_nonpos
  exact hmul_nonpos.trans hb0

/-- **Corollary 20 (unconditional Reed–Solomon case)**: for any `[n, k]` Reed–Solomon
code (`k + 2 ≤ n`, `α : ι → F` injective) over `F / B`, every linear evaluation scheme
`φ` for `Set.univ : Set (Fin k → F)` satisfies
`n * log_q(n / (n - k + 3)) ≤ b`. -/
theorem corollary_lb_rs
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F]
    [Fintype ι]
    {α : ι → F} (hα : Function.Injective α)
    (hnk2 : k + 2 ≤ Fintype.card ι)
    {ζ : Module.Basis τ B F}
    {φ : (Fin k → F) → (ι → Submodule B F)} {b : ℝ}
    (hφ : ProvidesLinearEvaluationScheme B (grsVandermonde α 1 k) ζ Set.univ φ b) :
    let q := Fintype.card B
    let n := Fintype.card ι
    (n : ℝ) * Real.logb (q : ℝ) ((n : ℝ) / ((n - k + 3 : ℕ) : ℝ)) ≤ b := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hkn : k ≤ Fintype.card ι := by omega
  have hnQ : Fintype.card ι ≤ Fintype.card F := Fintype.card_le_of_injective α hα
  have hn2Q : Fintype.card ι ≤ 2 * Fintype.card F := by omega
  have hcr_rs :
      k - 1 ≤ coveringRadius ((grsVandermonde α 1 k).generatedBy.euclideanDual : Set (ι → F)) := by
    rw [generatedBy_grsVandermonde, ← reedSolomonCode_def,
      coveringRadius_euclideanDual_reedSolomonCode hα hkn]
    omega
  exact lower_bound_of_dual_coveringRadius_ge hnk2 hn2Q hcr_rs hφ

/-- **Corollary 20 (conditional general MDS case)**: assuming the Bartoli–Giulietti–Platoni
MDS covering-radius conjecture `InformationTheory.MdsCoveringRadiusLowerBoundConjecture`, every
`[n, k]` MDS code (`k + 2 ≤ n`) satisfies `n * log_q(n / (n - k + 3)) ≤ b`. -/
theorem corollary_lb_mds_of_conjecture
    (hConj : MdsCoveringRadiusLowerBoundConjecture)
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [DecidableEq F]
    [Fintype ι]
    {G : Matrix (Fin k) ι F} (hli : LinearIndependent F G.row)
    (hMDS : IsMDS G.generatedBy)
    (hnk2 : k + 2 ≤ Fintype.card ι)
    {ζ : Module.Basis τ B F}
    {φ : (Fin k → F) → (ι → Submodule B F)} {b : ℝ}
    (hφ : ProvidesLinearEvaluationScheme B G ζ Set.univ φ b) :
    let q := Fintype.card B
    let n := Fintype.card ι
    (n : ℝ) * Real.logb (q : ℝ) ((n : ℝ) / ((n - k + 3 : ℕ) : ℝ)) ≤ b := by
  by_cases hk2 : 2 ≤ k
  · let _ : Fintype F := Fintype.ofFinite F
    have hdim : Module.finrank F G.generatedBy = k := by
      rw [Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_row,
        finrank_span_eq_card hli, Fintype.card_fin]
    have hn2Q : Fintype.card ι ≤ 2 * Fintype.card F :=
      TauCeti.IsMDS.card_le_two_mul_card_field hMDS (by rw [hdim]; omega) (by rw [hdim]; omega)
    have hcr : k - 1 ≤ coveringRadius (G.generatedBy.euclideanDual : Set (ι → F)) := by
      have h := hConj.coveringRadius_dual_ge hMDS (by rw [hdim]; omega)
      rwa [hdim] at h
    exact lower_bound_of_dual_coveringRadius_ge hnk2 hn2Q hcr hφ
  · exact corollary_lb_of_finrank_le_one (by omega) hnk2 hφ

/-- **Corollary 20 (unconditional general MDS cases `n = k + 2` or `k ≤ 3`)**: without
any open conjecture, every `[n, k]` MDS code with `k + 2 ≤ n` and either `n = k + 2` or `k ≤ 3`
satisfies `n * log_q(n / (n - k + 3)) ≤ b`. -/
theorem corollary_lb_mds_unconditional
    {B F ι τ : Type*} {k : ℕ}
    [Field B] [Fintype B] [Field F] [Finite F] [Algebra B F] [DecidableEq F]
    [Fintype ι]
    {G : Matrix (Fin k) ι F} (hli : LinearIndependent F G.row)
    (hMDS : IsMDS G.generatedBy)
    (hnk2 : k + 2 ≤ Fintype.card ι)
    (hcase : Fintype.card ι = k + 2 ∨ k ≤ 3)
    {ζ : Module.Basis τ B F}
    {φ : (Fin k → F) → (ι → Submodule B F)} {b : ℝ}
    (hφ : ProvidesLinearEvaluationScheme B G ζ Set.univ φ b) :
    let q := Fintype.card B
    let n := Fintype.card ι
    (n : ℝ) * Real.logb (q : ℝ) ((n : ℝ) / ((n - k + 3 : ℕ) : ℝ)) ≤ b := by
  by_cases hk2 : 2 ≤ k
  · let _ : Fintype F := Fintype.ofFinite F
    have hdim : Module.finrank F G.generatedBy = k := by
      rw [Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_row,
        finrank_span_eq_card hli, Fintype.card_fin]
    have hn2Q : Fintype.card ι ≤ 2 * Fintype.card F :=
      TauCeti.IsMDS.card_le_two_mul_card_field hMDS (by rw [hdim]; omega) (by rw [hdim]; omega)
    have hcr : k - 1 ≤ coveringRadius (G.generatedBy.euclideanDual : Set (ι → F)) := by
      rcases hcase with hcard_eq | hk3
      · have h := TauCeti.IsMDS.coveringRadius_dual_ge_finrank_sub_one_of_card_eq_add_two hMDS
          (by rw [hdim]; omega)
        rwa [hdim] at h
      · have h := TauCeti.IsMDS.coveringRadius_dual_ge_finrank_sub_one_of_finrank_le_three hMDS
          (by rw [hdim]; omega) (by rw [hdim]; omega)
        rwa [hdim] at h
    exact lower_bound_of_dual_coveringRadius_ge hnk2 hn2Q hcr hφ
  · exact corollary_lb_of_finrank_le_one (by omega) hnk2 hφ

end MDSCorollaries

/-! ### Sharpness & Boundary Counterexamples (`## Formalization Notes` in `README.md`) -/

section BoundaryCounterexamples

/-- `[𝔽_4 : 𝔽_2] = 2`. -/
theorem finrank_galoisField_two_two : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := by
  have hcardB : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hcardF : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 (by norm_num)]; norm_num
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2)
  rw [Nat.card_eq_fintype_card (α := ZMod 2), hcardB, hcardF] at h
  exact Nat.pow_right_injective (by omega)
    (show 2 ^ Module.finrank (ZMod 2) (GaloisField 2 2) = 2 ^ 2 by omega)

/-- **Boundary counterexample for Observation 18 at `k = n`**: for `k = n = 5`, `Q = 4`, `q = 2`
(`t = 2`), the `[5, 5, 1]_4` identity code `G = 1 : Matrix (Fin 5) (Fin 5) (GaloisField 2 2)` is
MDS (extending to the `[6, 5, 2]_4` parity-check code via column `(1, 1, 1, 1, 1)`), yet the
trivial full-download scheme achieves bandwidth `10 < 5 * log_2 5` (violating branch 3 of
Observation 18 when `k = n > Q`). -/
theorem counterexample_obs_nonmax_lb_k_eq_n :
    let B := ZMod 2
    let F := GaloisField 2 2
    let _ : DecidableEq F := Classical.decEq F
    let ζ : Module.Basis (Fin 2) B F := Module.finBasisOfFinrankEq B F finrank_galoisField_two_two
    let G : Matrix (Fin 5) (Fin 5) F := 1
    IsMDS G.generatedBy ∧ ¬ IsMaximalMDSMatrix G ∧
      ∃ φ : (Fin 5 → F) → (Fin 5 → Submodule B F),
        ProvidesLinearEvaluationScheme B G ζ Set.univ φ 10 ∧
          (10 : ℝ) < (5 : ℝ) * Real.logb 2 ((5 : ℝ) / ((5 - 5 + 1 : ℕ) : ℝ)) := by
  classical
  let B := ZMod 2
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  let ζ : Module.Basis (Fin 2) B F := Module.finBasisOfFinrankEq B F finrank_galoisField_two_two
  let G : Matrix (Fin 5) (Fin 5) F := 1
  have hgen_top : G.generatedBy = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Matrix.mem_generatedBy_iff]
    exact ⟨x, by simp [G]⟩
  have hMDS : IsMDS G.generatedBy := by
    rw [hgen_top, isMDS_iff_forall_ncard_support_gt top_ne_bot, finrank_top,
      Module.finrank_fintype_fun_eq_card]
    intro c _ hc0
    have hne : (Function.support c).Nonempty := Function.support_nonempty_iff.mpr hc0
    have hpos : 0 < (Function.support c).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    omega
  have hnonmax : ¬ @IsMaximalMDSMatrix F (Fin 5) _ (Classical.decEq F) _ 5 G := by
    rw [isMaximalMDSMatrix_iff]
    intro ⟨_, hnot⟩
    let g : Fin 5 → F := fun _ ↦ 1
    let G' : Matrix (Fin 5) (Option (Fin 5)) F := Matrix.of fun i j ↦ Option.elim j (g i) (G i)
    refine hnot g ?_
    have hG'_ne : G'.generatedBy ≠ ⊥ := by
      intro hbot
      have hrow : G'.row 0 ∈ G'.generatedBy := by
        rw [Matrix.mem_generatedBy_iff]
        refine ⟨Pi.single 0 1, ?_⟩
        ext u; simp [Matrix.vecMul_apply, dotProduct, Matrix.row_apply, Pi.single_apply]
      rw [hbot, Submodule.mem_bot] at hrow
      have h0 := congrFun hrow none
      simp [G', g] at h0
    have hG'_rank : Module.finrank F G'.generatedBy = 5 := by
      have hli : LinearIndependent F G'.row := by
        rw [Fintype.linearIndependent_iff]
        intro a ha r
        have hj := congrFun ha (some r)
        simpa [G', G, Matrix.one_apply] using hj
      rw [Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_row,
        finrank_span_eq_card hli, Fintype.card_fin]
    rw [isMDS_iff_forall_ncard_support_gt hG'_ne, hG'_rank, Fintype.card_option, Fintype.card_fin]
    intro c hc hc0
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    have ha_ne : a ≠ 0 := fun ha0 ↦ hc0 (by simp [ha0])
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp ha_ne
    have hmem_some : some r₀ ∈ Function.support (a ᵥ* G') := by
      rw [Function.mem_support]
      simpa [Matrix.vecMul_apply, dotProduct, G', G, Matrix.one_apply] using hr₀
    by_cases hsum0 : (∑ r : Fin 5, a r) = 0
    · have hex2 : ∃ r₁ : Fin 5, r₁ ≠ r₀ ∧ a r₁ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsum_eq : ∑ r : Fin 5, a r = a r₀ :=
          Finset.sum_eq_single r₀ (fun r _ hr ↦ hall r hr) (by simp)
        exact hr₀ (hsum_eq ▸ hsum0)
      obtain ⟨r₁, hr₁₀, hr₁⟩ := hex2
      have hmem_some1 : some r₁ ∈ Function.support (a ᵥ* G') := by
        rw [Function.mem_support]
        simpa [Matrix.vecMul_apply, dotProduct, G', G, Matrix.one_apply] using hr₁
      have hsub : ({some r₀, some r₁} : Set (Option (Fin 5))) ⊆ Function.support (a ᵥ* G') := by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu'
        · exact hmem_some
        · rw [Set.mem_singleton_iff.mp hu']; exact hmem_some1
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair (by simp [hr₁₀.symm])] at hle
      omega
    · have hmem_none : none ∈ Function.support (a ᵥ* G') := by
        rw [Function.mem_support]
        simpa [Matrix.vecMul_apply, dotProduct, G', g] using hsum0
      have hsub : ({none, some r₀} : Set (Option (Fin 5))) ⊆ Function.support (a ᵥ* G') := by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu'
        · exact hmem_none
        · rw [Set.mem_singleton_iff.mp hu']; exact hmem_some
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair (by simp)] at hle
      omega
  dsimp only
  refine ⟨@hMDS, hnonmax, fun _ _ ↦ ⊤, ?_, ?_⟩
  · rw [providesLinearEvaluationScheme_iff]
    refine ⟨by norm_num, fun p _ ↦ ⟨?_, ?_⟩⟩
    · rw [isLinearEvaluationSchemeFor_iff]
      refine ⟨p, by simp, fun i ↦ Submodule.mem_sup_right (by simp)⟩
    · rw [linearSchemeBandwidth_def, linearSchemeSymbolCost_def, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, finrank_top, finrank_galoisField_two_two, ZMod.card]
      have hc : Nat.clog 2 2 = 1 := by decide
      rw [hc]
      norm_num
  · have hlog_gt : (2 : ℝ) < Real.logb 2 5 := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      norm_num
    have hdiv5 : ((5 : ℝ) / ((5 - 5 + 1 : ℕ) : ℝ)) = 5 := by norm_num
    rw [hdiv5]
    linarith

/-- **Boundary counterexample for `lb.tex:48, 61`**: the `[5, 1, 5]_2` binary repetition code
`C = repetitionCode (ZMod 2) (Fin 5)` is MDS of length `n = 5` and dimension `k = 1` over `𝔽_2`
(`Q = 2`), violating both `r(C) ≥ n - k - 1` (`r(C) < 3`) and `n ≤ 2 Q` (`5 > 4`). -/
theorem counterexample_mds_covering_and_length_at_k_one :
    let F := ZMod 2
    let C : LinearCode F (Fin 5) := repetitionCode F (Fin 5)
    IsMDS C ∧ Module.finrank F C = 1 ∧
      coveringRadius (C : Set (Fin 5 → F)) < Fintype.card (Fin 5) - Module.finrank F C - 1 ∧
      2 * Fintype.card F < Fintype.card (Fin 5) := by
  dsimp only
  have hMDS : IsMDS (repetitionCode (ZMod 2) (Fin 5)) := isMDS_repetitionCode
  have hdim : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 5)) = 1 :=
    finrank_repetitionCode
  have hcov : coveringRadius (repetitionCode (ZMod 2) (Fin 5) : Set (Fin 5 → ZMod 2)) ≤ 2 := by
    have hne : (repetitionCode (ZMod 2) (Fin 5) : Set (Fin 5 → ZMod 2)).Nonempty :=
      ⟨0, (repetitionCode (ZMod 2) (Fin 5)).zero_mem⟩
    rw [coveringRadius_le_iff hne]
    intro y
    have hsum : hammingDist y (Function.const (Fin 5) 0) +
        hammingDist y (Function.const (Fin 5) 1) = 5 := by revert y; decide
    by_cases h0 : hammingDist y (Function.const (Fin 5) 0) ≤ 2
    · exact ⟨Function.const (Fin 5) 0, (mem_repetitionCode (ZMod 2) (Fin 5)).mpr ⟨0, rfl⟩,
        mem_hammingBall.mpr (by rw [hammingDist_comm]; exact h0)⟩
    · exact ⟨Function.const (Fin 5) 1, (mem_repetitionCode (ZMod 2) (Fin 5)).mpr ⟨1, rfl⟩,
        mem_hammingBall.mpr (by rw [hammingDist_comm]; omega)⟩
  refine ⟨hMDS, hdim, ?_, ?_⟩
  · rw [hdim, Fintype.card_fin]; omega
  · rw [Fintype.card_fin, ZMod.card]; omega

/-- **Counterexample for `framework.tex:29` (Remark 6)**: for `q = 2`, `t = 3`, `i = 2`,
and `x = 1`, `modStar (x * q^i) (q^t - 1) = 4` (the circular shift modulo `t = 3`), whereas
evaluating the exponent modulo `t - 1 = 2` (either `(b + i) % (t - 1)` or `b + i % (t - 1)`) gives
`1 ≠ 4`. -/
theorem counterexample_rem_specialSigma_mod_pred :
    modStar (1 * 2 ^ 2) (2 ^ 3 - 1) = 4 ∧
      (∑ b ∈ Finset.range 3, ((1 / 2 ^ b) % 2) * 2 ^ ((b + 2) % (3 - 1))) = 1 ∧
      (∑ b ∈ Finset.range 3, ((1 / 2 ^ b) % 2) * 2 ^ (b + 2 % (3 - 1))) = 1 ∧
      modStar (1 * 2 ^ 2) (2 ^ 3 - 1) ≠
        ∑ b ∈ Finset.range 3, ((1 / 2 ^ b) % 2) * 2 ^ ((b + 2) % (3 - 1)) := by
  decide

/-- **Boundary witness for `framework.tex:35` (Definition 8) and `proofs.tex:13-24`
(Theorem 12)**: at `q = 2, t = 2, Q = 4, k = 1`, the tuple `(jMin, jMax, d) =
(⌊q/2⌋ q^{t-2} + 1, Q - k, ⌊q/2⌋ q^{t-1}) = (2, 3, 2)` constructed in the proof of
Theorem 12 satisfies `jMin = d = 2`, hence `¬ (jMin < d)`. -/
theorem counterexample_def_good_strict_jMin_lt_d :
    let q : ℕ := 2
    let t : ℕ := 2
    let jMin : ℕ := (q / 2) * q ^ (t - 2) + 1
    let d : ℕ := (q / 2) * q ^ (t - 1)
    jMin = 2 ∧ d = 2 ∧ ¬ (jMin < d) := by
  decide

/-- **Formalization witness for `intro.tex:94` (Theorem 3)**: for `ε = 1 / 3` (`γ = 1 / 6`),
`q = 29 ≥ ⌈4 / (ε - γ)⌉ + 1 = 25`, and `t = 2` (`n = Q = 29^2 = 841`), `(1 - ε) * n = 1682 / 3` is
not an integer (`∀ k : ℕ, (k : ℝ) ≠ (1 - ε) * n`), whereas every integer dimension
`1 ≤ k ≤ ⌊(1 - ε) n⌋` is covered by `exists_evaluationScheme_informal` and Theorem 13. -/
theorem counterexample_thm_informal_noninteger_k :
    let ε : ℝ := 1 / 3
    let n : ℕ := 29 ^ 2
    ∀ k : ℕ, (k : ℝ) ≠ (1 - ε) * (n : ℝ) := by
  intro ε n k hk
  have hmul : (3 : ℝ) * (k : ℝ) = 1682 := by
    dsimp only [ε, n] at hk
    linarith
  have hnat : 3 * k = 1682 := by exact_mod_cast hmul
  omega

end BoundaryCounterexamples

end Papers.arxiv_2107_11847
