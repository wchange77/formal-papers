module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelaziz Bounhar, Mireille Sarkiss,
   Michèle Wigger, "Distributed Detection under Stringent Resource Constraints",
   arXiv:2601.07989 (v1), https://arxiv.org/abs/2601.07989. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07989.ZeroRateConverse

import PaperLib.InformationTheory.Entropy.StrongTypicality
import PaperLib.Statistics.HypothesisTesting.SteinLemma
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Optimal Stein Exponents for Sublinear Channel Uses (Theorem 1, Remarks 1–2, Corollary 1)

Formalization of Section II (Theorem 1, Remarks 1–2, Corollary 1) and Appendices A–B of
Bounhar–Sarkiss–Wigger (`arXiv:2601.07989v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Case 1 (`HasZeroErrorInputPair Γ`)**: Han's typicality-and-flagging scheme
   (`sublin_case1_achievable`) matching the Shalaby–Papamarcou zero-rate converse from
   `ZeroRateConverse.lean`, yielding `thm_sublinear_case1`.
2. **Case 2 (`¬ HasZeroErrorInputPair Γ`) without support assumptions**: General local-test
   converse (`sublin_case2_converse_general`) via Stein's lemma on reachable outputs and general
   achievability (`sublin_case2_achievable_general`) via `V`-marginal typicality (covering both
   finite and infinite `klDiv P_V Q_V`), yielding `thm_sublinear_case2_general`,
   `thm_sublinear_case2`, and the combined dichotomy `thm_sublinear`.
3. **Remarks 1 and 2**: Constant finite `k ≥ 1` extensions (`remark1_finite_k_case1`,
   `remark1_finite_k_case2`) and Case 2 without `supp(P_UV) ⊆ supp(Q_UV)` (`remark2_no_support`).
4. **Corollary 1 (When communication never helps)**: Exact characterization
   `exponentE1_eq_klDiv_snd_iff` via the `V`-conditional KL chain rule,
   `corollary1_when_comm_never_helps`, and `corollary1_testing_against_independence`.

## Source correspondence

In `ResourceLimited_Detection_v5.tex` (`arXiv:2601.07989v1`):
- Section II.B (`\label{thm_sublinear}`, `\eqref{eq:Ia}`, `\eqref{eq:Ib}`), Appendix A, and
  Appendix B: `sublin_case1_achievable`,
  `thm_sublinear_case1`, `sublin_case2_converse_general`, `sublin_case2_achievable_general`,
  `thm_sublinear_case2_general`, `thm_sublinear_case2`, `thm_sublinear`.
- Section II.B, Remark 1 & Remark 2: `remark1_finite_k_case1`, `remark1_finite_k_case2`,
  `remark2_no_support`.
- Section II.B, Corollary 1 (`\eqref{eq:cond}`, `\eqref{eq:exact}`):
  `exponentE1_eq_klDiv_snd_iff`, `corollary1_when_comm_never_helps`,
  `corollary1_testing_against_independence`.

## Formalization Notes

None for the results formalized in this module.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Statistics
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_07989

/-! ### 1. Asymptotic and typicality helper lemmas -/

section Helpers

private lemma eventually_pow_mul_exp_neg_le_one (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((n + 1 : ℝ) ^ d) * Real.exp (-(n : ℝ) * δ) ≤ 1 := by
  let C : ℝ := ((2 : ℝ) ^ d * ((d + 1).factorial : ℝ)) / δ ^ (d + 1)
  refine eventually_atTop.mpr ⟨Nat.ceil C + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnC : C ≤ (n : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn)
  have hpow_exp : ((n : ℝ) * δ) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ Real.exp ((n : ℝ) * δ) :=
    Real.pow_div_factorial_le_exp ((n : ℝ) * δ) (mul_nonneg hn_pos.le hδ.le) (d + 1)
  have hexp_pos : 0 < Real.exp ((n : ℝ) * δ) := Real.exp_pos _
  have hfact_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
  have hnp1 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have h1 : (n + 1 : ℝ) ^ d ≤ Real.exp ((n : ℝ) * δ) := by
    calc (n + 1 : ℝ) ^ d
        ≤ (2 * (n : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hnp1 d
      _ = (2 : ℝ) ^ d * (n : ℝ) ^ d := mul_pow 2 (n : ℝ) d
      _ = (C / (n : ℝ)) * (((n : ℝ) * δ) ^ (d + 1) / ((d + 1).factorial : ℝ)) := by
          dsimp only [C]
          rw [mul_pow, pow_succ (n : ℝ) d]
          field_simp [hn_pos.ne', hδ.ne', hfact_pos.ne']
      _ ≤ 1 * Real.exp ((n : ℝ) * δ) :=
          mul_le_mul ((div_le_one hn_pos).mpr hnC) hpow_exp (by positivity) zero_le_one
      _ = Real.exp ((n : ℝ) * δ) := one_mul _
  rw [show -(n : ℝ) * δ = -((n : ℝ) * δ) by ring, Real.exp_neg]
  exact (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hexp_pos.le)).trans_eq
    (mul_inv_cancel₀ hexp_pos.ne')

private lemma eventually_poly_exp_le_exp {θ' θ'' : ℝ} (hlt : θ'' < θ') (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℝ) ^ d) * Real.exp (-(n : ℝ) * θ') ≤ Real.exp (-(n : ℝ) * θ'') := by
  filter_upwards [eventually_pow_mul_exp_neg_le_one d (sub_pos.mpr hlt)] with n hn
  have hexp : Real.exp (-(n : ℝ) * θ') =
      Real.exp (-(n : ℝ) * (θ' - θ'')) * Real.exp (-(n : ℝ) * θ'') := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq (one_mul _)

private lemma sum_pi_prod_snd_local {U V : Type*} [Fintype U] (μ : PMF (U × V)) (n : ℕ)
    (v : Fin n → V) :
    ∑ u : Fin n → U, (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal =
      (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal := by
  have hprod : ∀ u : Fin n → U,
      (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal =
        ∏ i : Fin n, (μ (u i, v i)).toReal := fun u ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [hprod, ← Fintype.prod_sum fun i a ↦ (μ (a, v i)).toReal, PMF.pi_apply,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ μ.apply_ne_top _]

private lemma toReal_lt_of_ofReal_lt {θ' : ℝ} {θ : ℝ≥0∞} (hθ_top : θ ≠ ⊤)
    (h : ENNReal.ofReal θ' < θ) : θ' < θ.toReal := by
  by_cases hθ'0 : 0 ≤ θ'
  · have hθ_eq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθ_top
    have hθ_pos : 0 < θ.toReal := by
      have h0 : (0 : ℝ≥0∞) < θ := (ENNReal.ofReal_zero ▸ ENNReal.ofReal_le_ofReal hθ'0).trans_lt h
      exact ENNReal.toReal_pos h0.ne' hθ_top
    rw [← hθ_eq] at h
    exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp h
  · push Not at hθ'0
    exact hθ'0.trans_le ENNReal.toReal_nonneg

private lemma pi_measureReal_eq_sum_local {α : Type*} [Finite α]
    (R : PMF α) (n : ℕ) (s : Finset (Fin n → α)) :
    (let _ : MeasurableSpace α := ⊤
     (Measure.pi fun _ : Fin n ↦ R.toMeasure).real (s : Set (Fin n → α))) =
      ∑ w ∈ s, (PMF.pi (fun _ : Fin n ↦ R) w).toReal := by
  classical
  have _ := Fintype.ofFinite α
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hsing : ∀ w : Fin n → α,
      (Measure.pi fun _ : Fin n ↦ R.toMeasure) {w} = PMF.pi (fun _ : Fin n ↦ R) w := fun w ↦ by
    rw [Measure.pi_singleton, PMF.pi_apply]
    exact Finset.prod_congr rfl fun i _ ↦
      R.toMeasure_apply_singleton _ (measurableSet_singleton _)
  rw [measureReal_def, ← MeasureTheory.sum_measure_singleton (s := s), ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [hsing]
  · intro w _; rw [hsing]; exact (PMF.pi _).apply_ne_top w

private lemma le_of_forall_ofReal_lt {θ : ℝ≥0∞} {D : ℝ}
    (h : ∀ θ' : ℝ, ENNReal.ofReal θ' < θ → θ' ≤ D) (hD0 : 0 ≤ D) :
    θ ≤ ENNReal.ofReal D := by
  by_contra hnot
  push Not at hnot
  obtain ⟨θ', hD_lt_θ', hθ'_lt⟩ : ∃ θ' : ℝ, D < θ' ∧ ENNReal.ofReal θ' < θ := by
    by_cases hθ_top : θ = ⊤
    · exact ⟨D + 1, by linarith, hθ_top ▸ ENNReal.ofReal_lt_top⟩
    · have hθ_pos : 0 < θ.toReal := ENNReal.toReal_pos
        ((ENNReal.ofReal_zero ▸ ENNReal.ofReal_le_ofReal hD0).trans_lt hnot).ne' hθ_top
      have hθ_eq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθ_top
      have hD_lt_r : D < θ.toReal := by
        have h1 : ENNReal.ofReal D < ENNReal.ofReal θ.toReal := by rwa [hθ_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp h1
      refine ⟨(D + θ.toReal) / 2, by linarith, ?_⟩
      conv_rhs => rw [← hθ_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr (by linarith)
  exact (not_le_of_gt hD_lt_θ') (h θ' hθ'_lt)

end Helpers

/-! ### 2. Case 1: Partially-connected channels (`HasZeroErrorInputPair`) -/

section Case1

private noncomputable def hanScheme {U V X Y : Type*} [Fintype U] [Fintype V]
    (P : PMF (U × V)) (x₀ x₁ : X) (yStar : Y) (μ : ℝ) (n m : ℕ) :
    DetectionScheme U V X Y n m where
  encode u :=
    by
      classical
      exact if u ∈ strongTypicalFinset n (P.map Prod.fst) μ
        then fun _ ↦ x₀ else fun _ ↦ x₁
  decode v y :=
    by
      classical
      exact if (∃ i : Fin m, y i = yStar) ∧ v ∈ strongTypicalFinset n (P.map Prod.snd) μ
        then 0 else 1

private lemma dmcExtend_const_eq_zero_of_exists_eq {X Y : Type*} {Γ : DiscreteChannel X Y}
    {x₁ : X} {yStar : Y} (hx₁ : Γ x₁ yStar = 0) {m : ℕ} {y : Fin m → Y}
    (hy : ∃ i : Fin m, y i = yStar) :
    dmcExtend m Γ (fun _ : Fin m ↦ x₁) y = 0 := by
  obtain ⟨i, hi⟩ := hy
  rw [dmcExtend_apply, PMF.pi_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hi] using hx₁)

private lemma sum_exists_eq_dmcExtend_const {X Y : Type*} [Fintype Y]
    (Γ : DiscreteChannel X Y) (x₀ : X) (yStar : Y) (m : ℕ) :
    (∑ y : Fin m → Y,
      by classical exact if (∃ i : Fin m, y i = yStar) then
        (dmcExtend m Γ (fun _ : Fin m ↦ x₀) y).toReal else 0) =
      1 - (1 - (Γ x₀ yStar).toReal) ^ m := by
  classical
  have hcompl :
      (∑ y : Fin m → Y, if (∃ i : Fin m, y i = yStar) then
          (dmcExtend m Γ (fun _ : Fin m ↦ x₀) y).toReal else 0) +
        (∑ y : Fin m → Y, if (∀ i : Fin m, y i ≠ yStar) then
          (dmcExtend m Γ (fun _ : Fin m ↦ x₀) y).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ y : Fin m → Y,
        (if (∃ i : Fin m, y i = yStar) then
            (dmcExtend m Γ (fun _ : Fin m ↦ x₀) y).toReal else 0) +
          (if (∀ i : Fin m, y i ≠ yStar) then
            (dmcExtend m Γ (fun _ : Fin m ↦ x₀) y).toReal else 0) =
          (dmcExtend m Γ (fun _ : Fin m ↦ x₀) y).toReal := fun y ↦ by
      by_cases hy : ∃ i : Fin m, y i = yStar
      · simp [hy, not_forall_not.mpr hy]
      · simp [not_exists.mp hy]
    simp_rw [hterm]
    exact (dmcExtend m Γ (fun _ : Fin m ↦ x₀)).sum_toReal_eq_one
  have hprod :
      (∑ y : Fin m → Y, if (∀ i : Fin m, y i ≠ yStar) then
          (dmcExtend m Γ (fun _ : Fin m ↦ x₀) y).toReal else 0) =
        (1 - (Γ x₀ yStar).toReal) ^ m := by
    have hterm : ∀ y : Fin m → Y,
        (if (∀ i : Fin m, y i ≠ yStar) then
            (dmcExtend m Γ (fun _ : Fin m ↦ x₀) y).toReal else 0) =
          ∏ i : Fin m, (if y i ≠ yStar then (Γ x₀ (y i)).toReal else 0) := fun y ↦ by
      by_cases hall : ∀ i : Fin m, y i ≠ yStar
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, dmcExtend_apply, PMF.pi_apply,
          ENNReal.toReal_prod]
        exact Finset.prod_congr rfl fun i _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hall i) h).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
        obtain ⟨i, hi⟩ := not_forall.mp hall
        rw [not_not] at hi
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    simp_rw [hterm, ← Fintype.prod_sum fun (_ : Fin m) (y_i : Y) ↦
      if y_i ≠ yStar then (Γ x₀ y_i).toReal else 0]
    have hsingle : (∑ y_i : Y, if y_i ≠ yStar then (Γ x₀ y_i).toReal else 0) =
        1 - (Γ x₀ yStar).toReal := by
      have htot := Finset.sum_add_sum_compl ({yStar} : Finset Y) fun y_i ↦ (Γ x₀ y_i).toReal
      rw [(Γ x₀).sum_toReal_eq_one, Finset.sum_singleton] at htot
      have hrew : (∑ y_i : Y, if y_i ≠ yStar then (Γ x₀ y_i).toReal else 0) =
          ∑ y_i ∈ ({yStar} : Finset Y)ᶜ, (Γ x₀ y_i).toReal := by
        rw [← Finset.sum_filter]; congr 1; ext y_i; simp
      rw [hrew]; linarith
    rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linarith

private noncomputable def hanTypicalUV {U V : Type*} [Fintype U] [Fintype V]
    (P : PMF (U × V)) (μ : ℝ) (n : ℕ) : Finset (Fin n → U × V) := by
  classical
  exact Finset.univ.filter fun w : Fin n → U × V ↦
    (fun i ↦ (w i).1) ∈ strongTypicalFinset n (P.map Prod.fst) μ ∧
    (fun i ↦ (w i).2) ∈ strongTypicalFinset n (P.map Prod.snd) μ

private lemma sum_hanTypicalUV_eq {U V : Type*} [Fintype U] [Fintype V] (P R : PMF (U × V))
    (μ : ℝ) (n : ℕ) :
    (∑ u : Fin n → U, ∑ v : Fin n → V,
      by classical exact if u ∈ strongTypicalFinset n (P.map Prod.fst) μ ∧
          v ∈ strongTypicalFinset n (P.map Prod.snd) μ then
        (PMF.pi (fun _ : Fin n ↦ R) fun i ↦ (u i, v i)).toReal else 0) =
      ∑ w ∈ hanTypicalUV P μ n, (PMF.pi (fun _ : Fin n ↦ R) w).toReal := by
  classical
  let e : (Fin n → U) × (Fin n → V) ≃ (Fin n → U × V) :=
    ⟨fun uv i ↦ (uv.1 i, uv.2 i), fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.sum_prod_type', hanTypicalUV, Finset.sum_filter]
  conv_rhs => rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ by simp [e]

private lemma one_sub_typeIError_hanScheme {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) (x₀ : X) {x₁ : X} {yStar : Y}
    (hx₁ : Γ x₁ yStar = 0) (μ : ℝ) (n m : ℕ) :
    1 - typeIError P Γ (hanScheme P x₀ x₁ yStar μ n m) =
      (∑ w ∈ hanTypicalUV P μ n, (PMF.pi (fun _ : Fin n ↦ P) w).toReal) *
        (1 - (1 - (Γ x₀ yStar).toReal) ^ m) := by
  classical
  rw [one_sub_typeIError, jointErrorProb_def]
  let T_U := strongTypicalFinset n (P.map Prod.fst) μ
  let T_V := strongTypicalFinset n (P.map Prod.snd) μ
  have hinner : ∀ (u : Fin n → U) (v : Fin n → V),
      (∑ y : Fin m → Y,
        if (hanScheme P x₀ x₁ yStar μ n m).decode v y = 0 then
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
            (dmcExtend m Γ ((hanScheme P x₀ x₁ yStar μ n m).encode u) y).toReal
        else 0) =
      (if u ∈ T_U ∧ v ∈ T_V then
        (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal else 0) *
          (1 - (1 - (Γ x₀ yStar).toReal) ^ m) := fun u v ↦ by
    by_cases hv : v ∈ T_V
    · by_cases hu : u ∈ T_U
      · simp only [hu, hv, and_self, ↓reduceIte]
        have hterm : ∀ y : Fin m → Y,
            (if (hanScheme P x₀ x₁ yStar μ n m).decode v y = 0 then
                (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
                  (dmcExtend m Γ ((hanScheme P x₀ x₁ yStar μ n m).encode u) y).toReal
              else 0) =
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
                (if (∃ i : Fin m, y i = yStar) then
                  (dmcExtend m Γ (fun _ ↦ x₀) y).toReal else 0) := fun y ↦ by
          dsimp only [hanScheme]
          by_cases hy : ∃ i : Fin m, y i = yStar <;>
            simp [show u ∈ strongTypicalFinset n (P.map Prod.fst) μ from hu,
              show v ∈ strongTypicalFinset n (P.map Prod.snd) μ from hv, hy]
        simp_rw [hterm, ← Finset.mul_sum, sum_exists_eq_dmcExtend_const Γ x₀ yStar m]
      · simp only [hu, hv, false_and, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy : ∃ i : Fin m, y i = yStar
        · simp only [hanScheme, hu, hv, hy, and_self, ↓reduceIte, T_U, T_V]
          rw [dmcExtend_const_eq_zero_of_exists_eq hx₁ hy, ENNReal.toReal_zero, mul_zero]
        · simp [hanScheme, hv, hy, T_V]
    · simp only [hv, and_false, ↓reduceIte, zero_mul]
      exact Finset.sum_eq_zero fun y _ ↦ by simp [hanScheme, hv, T_V]
  simp_rw [hinner, ← Finset.sum_mul]
  congr 1
  dsimp only [T_U, T_V]
  convert sum_hanTypicalUV_eq P P μ n

private lemma typeIIError_hanScheme_le {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (x₀ : X) {x₁ : X} {yStar : Y}
    (hx₁ : Γ x₁ yStar = 0) (μ : ℝ) (n m : ℕ) :
    typeIIError Q Γ (hanScheme P x₀ x₁ yStar μ n m) ≤
      ∑ w ∈ hanTypicalUV P μ n, (PMF.pi (fun _ : Fin n ↦ Q) w).toReal := by
  classical
  rw [typeIIError_def, jointErrorProb_def]
  let T_U := strongTypicalFinset n (P.map Prod.fst) μ
  let T_V := strongTypicalFinset n (P.map Prod.snd) μ
  have hinner : ∀ (u : Fin n → U) (v : Fin n → V),
      (∑ y : Fin m → Y,
        if (hanScheme P x₀ x₁ yStar μ n m).decode v y = 0 then
          (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
            (dmcExtend m Γ ((hanScheme P x₀ x₁ yStar μ n m).encode u) y).toReal
        else 0) ≤
      if u ∈ T_U ∧ v ∈ T_V then
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal
      else 0 := fun u v ↦ by
    by_cases hv : v ∈ T_V
    · by_cases hu : u ∈ T_U
      · simp only [hu, hv, and_self, ↓reduceIte]
        calc
          (∑ y : Fin m → Y,
              if (hanScheme P x₀ x₁ yStar μ n m).decode v y = 0 then
                (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                  (dmcExtend m Γ ((hanScheme P x₀ x₁ yStar μ n m).encode u) y).toReal
              else 0)
            ≤ ∑ y : Fin m → Y,
                (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                  (dmcExtend m Γ ((hanScheme P x₀ x₁ yStar μ n m).encode u) y).toReal :=
              Finset.sum_le_sum fun y _ ↦ by split_ifs <;> [exact le_rfl; positivity]
          _ = (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal := by
              rw [← Finset.mul_sum, (dmcExtend m Γ _).sum_toReal_eq_one, mul_one]
      · simp only [hu, hv, false_and, ↓reduceIte]
        refine le_of_eq (Finset.sum_eq_zero fun y _ ↦ ?_)
        by_cases hy : ∃ i : Fin m, y i = yStar
        · simp only [hanScheme, hu, hv, hy, and_self, ↓reduceIte, T_U, T_V]
          rw [dmcExtend_const_eq_zero_of_exists_eq hx₁ hy, ENNReal.toReal_zero, mul_zero]
        · simp [hanScheme, hv, hy, T_V]
    · simp only [hv, and_false, ↓reduceIte]
      exact le_of_eq (Finset.sum_eq_zero fun y _ ↦ by simp [hanScheme, hv, T_V])
  refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hinner u v).trans_eq ?_
  dsimp only [T_U, T_V]
  convert sum_hanTypicalUV_eq P Q μ n

private lemma tendsto_typeIError_hanScheme {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) (x₀ : X) {x₁ : X} {yStar : Y}
    (hx₁ : Γ x₁ yStar = 0) {μ : ℝ} (hμ : 0 < μ) (k : ℕ → ℕ) {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ (1 - (Γ x₀ yStar).toReal) ^ k n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ typeIError P Γ (hanScheme P x₀ x₁ yStar μ n (k n))) atTop (𝓝 L) := by
  classical
  let pGood : ℕ → ℝ := fun n ↦
    ∑ w ∈ hanTypicalUV P μ n, (PMF.pi (fun _ : Fin n ↦ P) w).toReal
  have hp_compl : Tendsto (fun n : ℕ ↦ 1 - pGood n) atTop (𝓝 0) := by
    let up : ℕ → ℝ := fun n ↦
      ((Fintype.card U : ℝ) + (Fintype.card V : ℝ)) / (4 * μ ^ 2 * (n : ℝ))
    have hup : Tendsto up atTop (𝓝 0) :=
      (tendsto_const_nhds
        (x := ((Fintype.card U : ℝ) + (Fintype.card V : ℝ)) / (4 * μ ^ 2)).div_atTop
        tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp [up]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n ↦ ?_) ?_
    · have hp_le : pGood n ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq (PMF.pi fun _ : Fin n ↦ P).sum_toReal_eq_one
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have htot := Finset.sum_add_sum_compl (hanTypicalUV P μ n)
        fun w ↦ (PMF.pi (fun _ : Fin n ↦ P) w).toReal
      rw [(PMF.pi fun _ : Fin n ↦ P).sum_toReal_eq_one] at htot
      have h1 : 1 - pGood n =
          ∑ w ∈ (hanTypicalUV P μ n)ᶜ, (PMF.pi (fun _ : Fin n ↦ P) w).toReal := by
        dsimp [pGood] at htot ⊢; linarith
      have h2 : ∑ w ∈ (hanTypicalUV P μ n)ᶜ, (PMF.pi (fun _ : Fin n ↦ P) w).toReal ≤
          (∑ w : Fin n → U × V,
            if (fun i ↦ (w i).1) ∉ strongTypicalFinset n (P.map Prod.fst) μ then
              (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0) +
          (∑ w : Fin n → U × V,
            if (fun i ↦ (w i).2) ∉ strongTypicalFinset n (P.map Prod.snd) μ then
              (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0) := by
        have hrew : ∑ w ∈ (hanTypicalUV P μ n)ᶜ, (PMF.pi (fun _ : Fin n ↦ P) w).toReal =
            ∑ w : Fin n → U × V, if w ∉ hanTypicalUV P μ n then
              (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext w; simp
        rw [hrew, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        by_cases hw1 : (fun i ↦ (w i).1) ∈ strongTypicalFinset n (P.map Prod.fst) μ <;>
          by_cases hw2 : (fun i ↦ (w i).2) ∈ strongTypicalFinset n (P.map Prod.snd) μ <;>
          simp only [hanTypicalUV, Finset.mem_filter, Finset.mem_univ, hw1, hw2,
            and_true, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero,
            zero_add, le_refl]
        exact le_add_of_nonneg_right ENNReal.toReal_nonneg
      have hfst_le := sum_notMem_strongTypicalFinset_fst_le hn P hμ
      have hsnd_le := sum_notMem_strongTypicalFinset_snd_le hn P hμ
      have hup_eq : (Fintype.card U : ℝ) / (4 * μ ^ 2 * (n : ℝ)) +
          (Fintype.card V : ℝ) / (4 * μ ^ 2 * (n : ℝ)) = up n := by dsimp [up]; ring
      linarith
  have hp_tend : Tendsto pGood atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hp_compl
  have hlim : Tendsto (fun n : ℕ ↦
      (1 - pGood n) + pGood n * (1 - (Γ x₀ yStar).toReal) ^ k n) atTop (𝓝 L) := by
    simpa using hp_compl.add (hp_tend.mul hL)
  refine hlim.congr fun n ↦ ?_
  have hfac := one_sub_typeIError_hanScheme P Γ x₀ hx₁ μ n (k n)
  dsimp only [pGood] at hfac ⊢
  linarith

private lemma exists_pos_le_discreteKLDiv_of_lt_exponentE1 {U V : Type*} [Fintype U] [Fintype V]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) {θ' : ℝ}
    (hθ' : θ' < (exponentE1 P Q).toReal) :
    ∃ μ > 0, ∀ ν : PMF (U × V),
      (∀ u : U, |(ν.map Prod.fst u).toReal - (P.map Prod.fst u).toReal| ≤ μ) →
      (∀ v : V, |(ν.map Prod.snd v).toReal - (P.map Prod.snd v).toReal| ≤ μ) →
        θ' ≤ discreteKLDiv ν.toProbDist Q.toProbDist := by
  classical
  let C : Set (U × V → ℝ) := {p | (∀ uv, 0 ≤ p uv) ∧ ∑ uv, p uv = 1}
  have hC_cpt : IsCompact C := isCompact_probDistSet (U × V)
  have hQ_ne : ∀ uv : U × V, Q.toProbDist uv ≠ 0 := fun uv ↦
    (ENNReal.toReal_pos (hQ uv).ne' (Q.apply_ne_top uv)).ne'
  have hF_cont : ContinuousOn (fun p ↦ discreteKLDiv p Q.toProbDist) C :=
    (continuousOn_discreteKLDiv_left Q.toProbDist).mono fun p _ uv hq ↦ absurd hq (hQ_ne uv)
  let B : Set (U × V → ℝ) := C ∩ (fun p ↦ discreteKLDiv p Q.toProbDist) ⁻¹' Set.Iic θ'
  have hB_cpt : IsCompact B := hC_cpt.of_isClosed_subset
    (hF_cont.preimage_isClosed_of_isClosed hC_cpt.isClosed isClosed_Iic) Set.inter_subset_left
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · refine ⟨1, zero_lt_one, fun ν _ _ ↦ ?_⟩
    by_contra hlt
    have hnot : ν.toProbDist ∉ B := by rw [hBe]; exact Set.notMem_empty _
    exact hnot ⟨ν.isProbDist_toProbDist, (not_le.mp hlt).le⟩
  · let g : (U × V → ℝ) → ℝ := fun p ↦
      (∑ u : U, |∑ v : V, p (u, v) - (P.map Prod.fst u).toReal|) +
        (∑ v : V, |∑ u : U, p (u, v) - (P.map Prod.snd v).toReal|)
    have hg_cont : Continuous g :=
      (continuous_finsetSum Finset.univ fun u _ ↦ Continuous.abs
        ((continuous_finsetSum Finset.univ fun v _ ↦ continuous_apply (u, v)).sub
          continuous_const)).add
        (continuous_finsetSum Finset.univ fun v _ ↦ Continuous.abs
          ((continuous_finsetSum Finset.univ fun u _ ↦ continuous_apply (u, v)).sub
            continuous_const))
    obtain ⟨p₀, hp₀B, hp₀_min⟩ := hB_cpt.exists_isMinOn hBne hg_cont.continuousOn
    have hp₀_pos : 0 < g p₀ := by
      by_contra hle
      push Not at hle
      have hnn1 : 0 ≤ ∑ u : U, |∑ v : V, p₀ (u, v) - (P.map Prod.fst u).toReal| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hnn2 : 0 ≤ ∑ v : V, |∑ u : U, p₀ (u, v) - (P.map Prod.snd v).toReal| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsum1_0 : (∑ u : U, |∑ v : V, p₀ (u, v) - (P.map Prod.fst u).toReal|) = 0 := by
        dsimp [g] at hle; linarith
      have hsum2_0 : (∑ v : V, |∑ u : U, p₀ (u, v) - (P.map Prod.snd v).toReal|) = 0 := by
        dsimp [g] at hle; linarith
      have hp₀_prob : IsProbDist p₀ := hp₀B.1
      let μ₀ : PMF (U × V) := hp₀_prob.toPMF
      have hμ₀_fst : μ₀.map Prod.fst = P.map Prod.fst := by
        ext u
        refine (ENNReal.toReal_eq_toReal_iff' ((μ₀.map Prod.fst).apply_ne_top u)
          ((P.map Prod.fst).apply_ne_top u)).mp ?_
        rw [PMF.map_fst_apply_fintype μ₀, ENNReal.toReal_sum fun _ _ ↦ μ₀.apply_ne_top _]
        simp_rw [μ₀, hp₀_prob.toReal_toPMF_apply]
        exact sub_eq_zero.mp (abs_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum1_0
            u (Finset.mem_univ u)))
      have hμ₀_snd : μ₀.map Prod.snd = P.map Prod.snd := by
        ext v
        refine (ENNReal.toReal_eq_toReal_iff' ((μ₀.map Prod.snd).apply_ne_top v)
          ((P.map Prod.snd).apply_ne_top v)).mp ?_
        rw [PMF.map_snd_apply_fintype μ₀, ENNReal.toReal_sum fun _ _ ↦ μ₀.apply_ne_top _]
        simp_rw [μ₀, hp₀_prob.toReal_toPMF_apply]
        exact sub_eq_zero.mp (abs_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum2_0
            v (Finset.mem_univ v)))
      let _ : MeasurableSpace (U × V) := ⊤
      let _ : MeasurableSingletonClass (U × V) := ⟨fun _ ↦ trivial⟩
      have hE1_le : exponentE1 P Q ≤ klDiv μ₀.toMeasure Q.toMeasure := by
        rw [exponentE1_def]; exact sInf_le ⟨μ₀, hμ₀_fst, hμ₀_snd, rfl⟩
      have hkl_eq := klDiv_pmf_eq_ofReal_discreteKLDiv μ₀ Q hQ
      rw [hkl_eq.1] at hE1_le
      have hE1_real_le : (exponentE1 P Q).toReal ≤ discreteKLDiv p₀ Q.toProbDist := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE1_le
        rwa [ENNReal.toReal_ofReal hkl_eq.2, hp₀_prob.toProbDist_toPMF] at h
      have hp₀_le : discreteKLDiv p₀ Q.toProbDist ≤ θ' := hp₀B.2
      linarith
    have hU_ne : Nonempty U := ⟨P.support_nonempty.choose.1⟩
    have hcard_pos : (0 : ℝ) < (Fintype.card U : ℝ) + (Fintype.card V : ℝ) := by
      have : 0 < Fintype.card U := Fintype.card_pos
      positivity
    let μ : ℝ := g p₀ / (2 * ((Fintype.card U : ℝ) + (Fintype.card V : ℝ)))
    refine ⟨μ, by positivity, fun ν hfst hsnd ↦ ?_⟩
    have h1 : (∑ u : U, |∑ v : V, ν.toProbDist (u, v) - (P.map Prod.fst u).toReal|) ≤
        (Fintype.card U : ℝ) * μ := by
      calc ∑ u : U, |∑ v : V, ν.toProbDist (u, v) - (P.map Prod.fst u).toReal|
          = ∑ u : U, |(ν.map Prod.fst u).toReal - (P.map Prod.fst u).toReal| := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [PMF.map_fst_apply_fintype ν, ENNReal.toReal_sum fun _ _ ↦ ν.apply_ne_top _]
            simp_rw [PMF.toProbDist_apply]
        _ ≤ ∑ _u : U, μ := Finset.sum_le_sum fun u _ ↦ hfst u
        _ = (Fintype.card U : ℝ) * μ := by simp
    have h2 : (∑ v : V, |∑ u : U, ν.toProbDist (u, v) - (P.map Prod.snd v).toReal|) ≤
        (Fintype.card V : ℝ) * μ := by
      calc ∑ v : V, |∑ u : U, ν.toProbDist (u, v) - (P.map Prod.snd v).toReal|
          = ∑ v : V, |(ν.map Prod.snd v).toReal - (P.map Prod.snd v).toReal| := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [PMF.map_snd_apply_fintype ν, ENNReal.toReal_sum fun _ _ ↦ ν.apply_ne_top _]
            simp_rw [PMF.toProbDist_apply]
        _ ≤ ∑ _v : V, μ := Finset.sum_le_sum fun v _ ↦ hsnd v
        _ = (Fintype.card V : ℝ) * μ := by simp
    by_contra hlt
    have hmem : ν.toProbDist ∈ B := ⟨ν.isProbDist_toProbDist, (not_le.mp hlt).le⟩
    have hg_min : g p₀ ≤ g ν.toProbDist := hp₀_min hmem
    have hg_le : g ν.toProbDist ≤ ((Fintype.card U : ℝ) + (Fintype.card V : ℝ)) * μ :=
      (add_le_add h1 h2).trans_eq (by ring)
    have heq : ((Fintype.card U : ℝ) + (Fintype.card V : ℝ)) * μ = g p₀ / 2 := by
      dsimp [μ]; field_simp [hcard_pos.ne']
    linarith

private lemma hanScheme_isSublinAchievable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (x₀ x₁ : X) (yStar : Y) (hx₁ : Γ x₁ yStar = 0)
    (k : ℕ → ℕ) {ε L : ℝ} (hLε : L ≤ ε)
    (hL : Tendsto (fun n : ℕ ↦ (1 - (Γ x₀ yStar).toReal) ^ k n) atTop (𝓝 L))
    {θ : ℝ≥0∞} (hθ0 : 0 < θ) (hθ : θ < exponentE1 P Q) :
    IsSublinAchievable P Q Γ k ε θ := by
  classical
  have hθ_ne_top : θ ≠ ⊤ := ne_top_of_lt hθ
  have hθ_lt_real : θ.toReal < (exponentE1 P Q).toReal :=
    (ENNReal.toReal_lt_toReal hθ_ne_top (exponentE1_ne_top P Q hQ)).mpr hθ
  let θ' : ℝ := (θ.toReal + (exponentE1 P Q).toReal) / 2
  obtain ⟨μ, hμ_pos, hμ_kl⟩ :=
    exists_pos_le_discreteKLDiv_of_lt_exponentE1 P Q hQ (θ' := θ') (by dsimp [θ']; linarith)
  let S : ∀ n : ℕ, DetectionScheme U V X Y n (k n) :=
    fun n ↦ hanScheme P x₀ x₁ yStar μ n (k n)
  rw [isSublinAchievable_def]
  refine ⟨hθ0, S, (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
    (fun n ↦ typeIIError_le_one Q Γ (S n))).mpr ⟨?_, ?_⟩⟩
  · exact ((tendsto_typeIError_hanScheme P Γ x₀ hx₁ hμ_pos k hL).limsup_eq).le.trans hLε
  · intro θ'' hθ''
    have hθ''_lt : θ'' < θ' :=
      (toReal_lt_of_ofReal_lt hθ_ne_top hθ'').trans (by dsimp [θ']; linarith)
    filter_upwards [eventually_ge_atTop 1,
      eventually_poly_exp_le_exp hθ''_lt (Fintype.card (U × V))] with n hn hpoly
    have hD : ∀ w ∈ hanTypicalUV P μ n, (empiricalTypePMF hn w).support ⊆ Q.support →
        θ' ≤ discreteKLDiv (fun z ↦ (empiricalTypePMF hn w z).toReal)
          (fun z ↦ (Q z).toReal) := by
      intro w hw _
      have hw' : (fun i ↦ (w i).1) ∈ strongTypicalFinset n (P.map Prod.fst) μ ∧
          (fun i ↦ (w i).2) ∈ strongTypicalFinset n (P.map Prod.snd) μ := by
        simpa [hanTypicalUV] using hw
      simpa [PMF.toProbDist_def] using hμ_kl (empiricalTypePMF hn w)
        (fun u ↦ by
          rw [empiricalTypePMF_map_fst]
          exact abs_toReal_empiricalTypePMF_sub_le_of_mem_strongTypicalFinset hn hw'.1 u)
        (fun v ↦ by
          rw [empiricalTypePMF_map_snd]
          exact abs_toReal_empiricalTypePMF_sub_le_of_mem_strongTypicalFinset hn hw'.2 v)
    exact ((typeIIError_hanScheme_le P Q Γ x₀ hx₁ μ n (k n)).trans
      (sum_mem_filter_pi_le hn Q (hanTypicalUV P μ n) hD)).trans hpoly

/-- **Theorem 1, Case 1 achievability** (`\eqref{eq:Ia}`, Appendix B): if the DMC `Γ` admits a
zero-error input pair `(x₀, x₁, yStar)` with `0 < Γ x₀ yStar` and `Γ x₁ yStar = 0`, `Q` has full
support, and `k n → ∞`, then every `0 < θ < exponentE1 P Q` is achievable at any Type-I error
level `ε ≥ 0`. -/
theorem sublin_case1_achievable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (x₀ x₁ : X) (yStar : Y) (hx₀ : 0 < Γ x₀ yStar) (hx₁ : Γ x₁ yStar = 0)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) {ε : ℝ} (hε : 0 ≤ ε)
    {θ : ℝ≥0∞} (hθ0 : 0 < θ) (hθ : θ < exponentE1 P Q) :
    IsSublinAchievable P Q Γ k ε θ := by
  have hγ_pos : 0 < (Γ x₀ yStar).toReal :=
    ENNReal.toReal_pos hx₀.ne' ((Γ x₀).apply_ne_top yStar)
  have hγ_le : (Γ x₀ yStar).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (Γ x₀) yStar)
  have hpow : Tendsto (fun n : ℕ ↦ (1 - (Γ x₀ yStar).toReal) ^ k n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hγ_le) (sub_lt_self 1 hγ_pos)).comp hk
  exact hanScheme_isSublinAchievable P Q hQ Γ x₀ x₁ yStar hx₁ k hε hpow hθ0 hθ

/-- **Theorem 1, Case 1** (`\eqref{eq:Ia}`): for a partially-connected DMC
(`HasZeroErrorInputPair Γ`) and sublinear channel-use sequence `k`, when `Q` has full support, the
optimal Stein exponent at any Type-I error level `ε ∈ [0, 1)` equals `exponentE1 P Q`. -/
theorem thm_sublinear_case1 {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Nonempty X]
    [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (hconn : HasZeroErrorInputPair Γ) (k : ℕ → ℕ) (hk : IsSublinearSeq k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    steinExponentSublin P Q Γ k ε = exponentE1 P Q := by
  rw [isSublinearSeq_def] at hk
  refine le_antisymm (steinExponentSublin_le_exponentE1 P Q hQ Γ k hk.2 hε1) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨θ, hs, hE⟩ := exists_between hlt
  have hθ0 : 0 < θ := lt_of_le_of_lt zero_le hs
  rw [hasZeroErrorInputPair_def] at hconn
  obtain ⟨x₀, x₁, yStar, hx₀, hx₁⟩ := hconn
  have hach := sublin_case1_achievable P Q hQ Γ x₀ x₁ yStar hx₀ hx₁ k hk.1 hε0 hθ0 hE
  exact not_le_of_gt hs (by rw [steinExponentSublin_def]; exact le_sSup hach)

end Case1

/-! ### 3. Case 2: Fully-connected channels (`¬ HasZeroErrorInputPair`) without support rules -/

section Case2

/-- **Theorem 1, Case 2 general converse** (Appendix A): for ANY
`P, Q : PMF (U × V)` (with no support inclusion or positivity hypothesis on `Q`), if
`¬ HasZeroErrorInputPair Γ` and `(k n : ℝ) / n → 0`, then any scheme achieving Type-I level
`ε < 1` and exponent `θ` satisfies `θ ≤ D(P_V ‖ Q_V)`. -/
theorem sublin_case2_converse_general {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X]
    [Nonempty X] [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) (k : ℕ → ℕ)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (S : ∀ n : ℕ, DetectionScheme U V X Y n (k n)) {ε : ℝ} (hε : ε < 1) {θ : ℝ≥0∞}
    (hach : IsRateAchieved (fun n ↦ typeIError P Γ (S n))
      (fun n ↦ typeIIError Q Γ (S n)) ε θ) :
    let _ : MeasurableSpace V := ⊤
    θ ≤ InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure := by
  classical
  have _ := Fintype.ofFinite X
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  dsimp only
  by_cases hkl_top :
      InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure = ⊤
  · rw [hkl_top]; exact le_top
  · let x0 : X := Classical.arbitrary X
    obtain ⟨y0, hy0⟩ := (Γ x0).support_nonempty
    have hy0_pos : 0 < Γ x0 y0 :=
      pos_iff_ne_zero.mpr ((Γ x0).mem_support_iff y0 |>.mp hy0)
    let Y_reach : Finset Y := Finset.univ.filter fun y : Y ↦ ∀ x : X, 0 < Γ x y
    have hy0_mem : y0 ∈ Y_reach :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y0,
        ((not_hasZeroErrorInputPair_iff Γ).mp hconn y0).resolve_right fun hz ↦
          hy0_pos.ne' (hz x0)⟩
    let XY_reach : Finset (X × Y) := Finset.univ ×ˢ Y_reach
    have hXY_ne : XY_reach.Nonempty :=
      ⟨(x0, y0), Finset.mem_product.mpr ⟨Finset.mem_univ x0, hy0_mem⟩⟩
    let γ_reach : ℝ := XY_reach.inf' hXY_ne fun xy ↦ (Γ xy.1 xy.2).toReal
    have hγ_pos : 0 < γ_reach := by
      obtain ⟨xy, hxy, heq⟩ := Finset.exists_mem_eq_inf' hXY_ne fun xy ↦ (Γ xy.1 xy.2).toReal
      dsimp only [γ_reach]; rw [heq]
      have hpos : 0 < Γ xy.1 xy.2 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2 xy.1
      exact ENNReal.toReal_pos hpos.ne' ((Γ xy.1).apply_ne_top xy.2)
    have hγ_le : ∀ (x : X) {y : Y}, y ∈ Y_reach → γ_reach ≤ (Γ x y).toReal := fun x y hy ↦ by
      have hmem : (x, y) ∈ XY_reach := Finset.mem_product.mpr ⟨Finset.mem_univ x, hy⟩
      exact Finset.inf'_le (fun xy : X × Y ↦ (Γ xy.1 xy.2).toReal) hmem
    have hy_not_reach : ∀ {y : Y}, y ∉ Y_reach → ∀ x : X, Γ x y = 0 := fun {y} hy ↦ by
      rcases (not_hasZeroErrorInputPair_iff Γ).mp hconn y with hpos | hzero
      · exact False.elim (hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpos⟩))
      · exact hzero
    let Y_good : ∀ n : ℕ, Finset (Fin (k n) → Y) :=
      fun n ↦ Finset.univ.filter fun y ↦ ∀ i : Fin (k n), y i ∈ Y_reach
    have hdmc_zero : ∀ {n : ℕ} (x : Fin (k n) → X) {y : Fin (k n) → Y},
        y ∉ Y_good n → dmcExtend (k n) Γ x y = 0 := by
      intro n x y hy
      simp only [Y_good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      rw [dmcExtend_apply, PMF.pi_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hy_not_reach hi (x i))
    have hdmc_ge : ∀ {n : ℕ} (x : Fin (k n) → X) {y : Fin (k n) → Y},
        y ∈ Y_good n → γ_reach ^ (k n) ≤ (dmcExtend (k n) Γ x y).toReal := by
      intro n x y hy
      have hy' : ∀ i : Fin (k n), y i ∈ Y_reach := (Finset.mem_filter.mp hy).2
      rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
      calc γ_reach ^ (k n)
          = ∏ _i : Fin (k n), γ_reach := by simp
        _ ≤ ∏ i : Fin (k n), (Γ (x i) (y i)).toReal :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hγ_pos.le) fun i _ ↦ hγ_le (x i) (hy' i)
    let A_V_fin : ∀ n : ℕ, Finset (Fin n → V) :=
      fun n ↦ Finset.univ.filter fun v ↦ ∃ y ∈ Y_good n, (S n).decode v y = 0
    let A_V : ∀ n : ℕ, Set (Fin n → V) := fun n ↦ (A_V_fin n : Set (Fin n → V))
    have hα_A : ∀ n : ℕ, 1 - typeIError P Γ (S n) ≤
        (Measure.pi fun _ : Fin n ↦ (P.map Prod.snd).toMeasure).real (A_V n) := fun n ↦ by
      rw [one_sub_typeIError, jointErrorProb_def,
        pi_measureReal_eq_sum_local (P.map Prod.snd) n (A_V_fin n), Finset.sum_comm]
      have hterm : ∀ v : Fin n → V,
          (∑ u : Fin n → U, ∑ y : Fin (k n) → Y,
            if (S n).decode v y = 0 then
              (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
                (dmcExtend (k n) Γ ((S n).encode u) y).toReal
            else 0) ≤
          if v ∈ A_V_fin n then (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) v).toReal else 0 :=
        fun v ↦ by
          by_cases hv : v ∈ A_V_fin n
          · simp only [hv, ↓reduceIte]
            calc (∑ u : Fin n → U, ∑ y : Fin (k n) → Y,
                    if (S n).decode v y = 0 then
                      (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
                        (dmcExtend (k n) Γ ((S n).encode u) y).toReal
                    else 0)
                ≤ ∑ u : Fin n → U, ∑ y : Fin (k n) → Y,
                    (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
                      (dmcExtend (k n) Γ ((S n).encode u) y).toReal :=
                  Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun y _ ↦ by
                    split_ifs <;> [exact le_rfl; positivity]
              _ = ∑ u : Fin n → U, (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal :=
                  Finset.sum_congr rfl fun u _ ↦ by
                    rw [← Finset.mul_sum, (dmcExtend (k n) Γ ((S n).encode u)).sum_toReal_eq_one,
                      mul_one]
              _ = (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) v).toReal :=
                  sum_pi_prod_snd_local P n v
          · simp only [hv, ↓reduceIte]
            refine le_of_eq (Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_)
            by_cases hdec : (S n).decode v y = 0
            · have hy_not : y ∉ Y_good n := fun hy ↦
                hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, y, hy, hdec⟩)
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hdec h,
                hdmc_zero ((S n).encode u) hy_not, ENNReal.toReal_zero, mul_zero]
            · simp [hdec]
      refine (Finset.sum_le_sum fun v _ ↦ hterm v).trans_eq ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hβ_A : ∀ n : ℕ,
        γ_reach ^ (k n) *
          (Measure.pi fun _ : Fin n ↦ (Q.map Prod.snd).toMeasure).real (A_V n) ≤
          typeIIError Q Γ (S n) := fun n ↦ by
      rw [pi_measureReal_eq_sum_local (Q.map Prod.snd) n (A_V_fin n), typeIIError_def,
        jointErrorProb_def, Finset.sum_comm, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun v hv ↦ ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      obtain ⟨y_v, hy_v_good, hdec_v⟩ := (Finset.mem_filter.mp hv).2
      rw [← sum_pi_prod_snd_local Q n v, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      calc γ_reach ^ (k n) * (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal
          ≤ (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
              (dmcExtend (k n) Γ ((S n).encode u) y_v).toReal := by
            rw [mul_comm (γ_reach ^ (k n)) _]
            exact mul_le_mul_of_nonneg_left (hdmc_ge ((S n).encode u) hy_v_good)
              ENNReal.toReal_nonneg
        _ = if (S n).decode v y_v = 0 then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (dmcExtend (k n) Γ ((S n).encode u) y_v).toReal
            else 0 := (ite_eq_left_iff.mpr fun h ↦ absurd hdec_v h).symm
        _ ≤ ∑ y : Fin (k n) → Y, if (S n).decode v y = 0 then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (dmcExtend (k n) Γ ((S n).encode u) y).toReal
            else 0 :=
            Finset.single_le_sum (f := fun y ↦ if (S n).decode v y = 0 then
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
                (dmcExtend (k n) Γ ((S n).encode u) y).toReal else 0)
              (fun y _ ↦ by split_ifs <;> positivity) (Finset.mem_univ y_v)
    have hlevel : Filter.limsup
        (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ (P.map Prod.snd).toMeasure).real (A_V n)ᶜ)
        atTop ≤ ε := by
      have hcompl_le : ∀ n : ℕ,
          (Measure.pi fun _ : Fin n ↦ (P.map Prod.snd).toMeasure).real (A_V n)ᶜ ≤
            typeIError P Γ (S n) := fun n ↦ by
        rw [measureReal_def,
          measure_compl (Finset.measurableSet (A_V_fin n)) (measure_ne_top _ _),
          measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
          ENNReal.toReal_one, ← measureReal_def]
        linarith [hα_A n]
      rw [isRateAchieved_def] at hach
      exact (limsup_le_limsup (Eventually.of_forall hcompl_le)
        (isCoboundedUnder_le_of_le atTop (x := 0) fun _ ↦ measureReal_nonneg)
        (isBoundedUnder_of ⟨1, fun n ↦ typeIError_le_one P Γ (S n)⟩)).trans hach.1
    have hach_iff := (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
      (fun n ↦ typeIIError_le_one Q Γ (S n))).mp hach
    let D : ℝ :=
      (InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure).toReal
    have hθ'_le_D : ∀ θ' : ℝ, ENNReal.ofReal θ' < θ → θ' ≤ D := fun θ' hθ' ↦ by
      have hδ_bound : ∀ δ₀ : ℝ, 0 < δ₀ → θ' - δ₀ ≤ D := fun δ₀ hδ₀ ↦ by
        have hk_err : Tendsto (fun n : ℕ ↦ ((k n : ℝ) * (-Real.log γ_reach)) / (n : ℝ))
            atTop (𝓝 0) := by
          have h0 := hk.mul_const (-Real.log γ_reach)
          rw [zero_mul] at h0
          exact h0.congr fun n ↦ by ring
        have hev_err : ∀ᶠ n : ℕ in atTop, (k n : ℝ) * (-Real.log γ_reach) ≤ (n : ℝ) * δ₀ := by
          filter_upwards [eventually_ge_atTop 1, hk_err.eventually (gt_mem_nhds hδ₀)]
            with n hn1 hn_div
          linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hn1 : (0 : ℝ) < n)).mp hn_div]
        have hev_Q : ∀ᶠ n : ℕ in atTop,
            (Measure.pi fun _ : Fin n ↦ (Q.map Prod.snd).toMeasure).real (A_V n) ≤
              Real.exp (-(n : ℝ) * (θ' - δ₀)) := by
          filter_upwards [hach_iff.2 θ' hθ', hev_err] with n hnβ hnerr
          have hQ_le :
              (Measure.pi fun _ : Fin n ↦ (Q.map Prod.snd).toMeasure).real (A_V n) ≤
                γ_reach⁻¹ ^ (k n) * typeIIError Q Γ (S n) := by
            rw [inv_pow]; exact (le_inv_mul_iff₀ (pow_pos hγ_pos (k n))).mpr (hβ_A n)
          have hpow_exp : γ_reach⁻¹ ^ (k n) = Real.exp ((k n : ℝ) * (-Real.log γ_reach)) := by
            rw [inv_eq_one_div, ← Real.rpow_natCast,
              Real.rpow_def_of_pos (one_div_pos.mpr hγ_pos), one_div, Real.log_inv, mul_comm]
          calc (Measure.pi fun _ : Fin n ↦ (Q.map Prod.snd).toMeasure).real (A_V n)
              ≤ Real.exp ((k n : ℝ) * (-Real.log γ_reach)) * typeIIError Q Γ (S n) :=
                hpow_exp ▸ hQ_le
            _ ≤ Real.exp ((k n : ℝ) * (-Real.log γ_reach)) * Real.exp (-(n : ℝ) * θ') :=
                mul_le_mul_of_nonneg_left hnβ (Real.exp_pos _).le
            _ = Real.exp ((k n : ℝ) * (-Real.log γ_reach) + -(n : ℝ) * θ') :=
                (Real.exp_add _ _).symm
            _ ≤ Real.exp (-(n : ℝ) * (θ' - δ₀)) := Real.exp_le_exp.mpr (by linarith)
        exact Statistics.stein_converse_exponent
          (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure hkl_top A_V
          (fun n ↦ Finset.measurableSet (A_V_fin n)) hε hlevel hev_Q
      by_contra hnot
      push Not at hnot
      have hbad := hδ_bound ((θ' - D) / 2) (by linarith)
      linarith
    rw [(ENNReal.ofReal_toReal hkl_top).symm]
    exact le_of_forall_ofReal_lt hθ'_le_D ENNReal.toReal_nonneg

private noncomputable def localTestScheme {U V X Y : Type*} [Fintype V] [Nonempty X]
    (P : PMF (U × V)) (μ : ℝ) (n m : ℕ) : DetectionScheme U V X Y n m where
  encode _ _ := Classical.arbitrary X
  decode v _ :=
    by
      classical
      exact if v ∈ strongTypicalFinset n (P.map Prod.snd) μ then 0 else 1

private lemma typeIError_localTestScheme {U V X Y : Type*} [Fintype U] [Fintype V] [Nonempty X]
    [Fintype Y] (P : PMF (U × V)) (Γ : DiscreteChannel X Y) (μ : ℝ) (n m : ℕ) :
    typeIError P Γ (localTestScheme P μ n m) =
      ∑ v : Fin n → V,
        (by classical exact if v ∉ strongTypicalFinset n (P.map Prod.snd) μ then
          (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) v).toReal else 0) := by
  classical
  rw [typeIError_def, jointErrorProb_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ strongTypicalFinset n (P.map Prod.snd) μ
  · simp [localTestScheme, hv]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    simp only [localTestScheme, ite_eq_right_iff.mpr fun h ↦ absurd h hv, ↓reduceIte]
    have hinner : ∀ u : Fin n → U,
        (∑ y : Fin m → Y,
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
            (dmcExtend m Γ (fun _ ↦ Classical.arbitrary X) y).toReal) =
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal := fun u ↦ by
      rw [← Finset.mul_sum, (dmcExtend m Γ _).sum_toReal_eq_one, mul_one]
    simp_rw [hinner, sum_pi_prod_snd_local P n v]

private lemma typeIIError_localTestScheme {U V X Y : Type*} [Fintype U] [Fintype V] [Nonempty X]
    [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (μ : ℝ) (n m : ℕ) :
    typeIIError Q Γ (localTestScheme P μ n m) =
      ∑ v ∈ strongTypicalFinset n (P.map Prod.snd) μ,
        (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal := by
  classical
  rw [typeIIError_def, jointErrorProb_def, Finset.sum_comm]
  have hterm : ∀ v : Fin n → V,
      (∑ u : Fin n → U, ∑ y : Fin m → Y,
        if (localTestScheme (X := X) (Y := Y) P μ n m).decode v y = 0 then
          (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
            (dmcExtend m Γ ((localTestScheme (X := X) (Y := Y) P μ n m).encode u) y).toReal
        else 0) =
      if v ∈ strongTypicalFinset n (P.map Prod.snd) μ then
        (PMF.pi (fun _ : Fin n ↦ Q.map Prod.snd) v).toReal
      else 0 := fun v ↦ by
    by_cases hv : v ∈ strongTypicalFinset n (P.map Prod.snd) μ
    · simp only [localTestScheme, hv, ↓reduceIte]
      have hinner : ∀ u : Fin n → U,
          (∑ y : Fin m → Y,
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
              (dmcExtend m Γ (fun _ ↦ Classical.arbitrary X) y).toReal) =
            (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal := fun u ↦ by
        rw [← Finset.mul_sum, (dmcExtend m Γ _).sum_toReal_eq_one, mul_one]
      simp_rw [hinner, sum_pi_prod_snd_local Q n v]
    · simp [localTestScheme, hv]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma tendsto_typeIError_localTestScheme {U V X Y : Type*} [Fintype U] [Fintype V]
    [Nonempty X] [Fintype Y] (P : PMF (U × V)) (Γ : DiscreteChannel X Y) {μ : ℝ} (hμ : 0 < μ)
    (k : ℕ → ℕ) :
    Tendsto (fun n : ℕ ↦ typeIError P Γ (localTestScheme P μ n (k n))) atTop (𝓝 0) := by
  classical
  let up : ℕ → ℝ := fun n ↦ (Fintype.card V : ℝ) / (4 * μ ^ 2 * (n : ℝ))
  have hup : Tendsto up atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (Fintype.card V : ℝ) / (4 * μ ^ 2)).div_atTop
      tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp [up]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n ↦ typeIError_nonneg P Γ _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [typeIError_localTestScheme]
  exact sum_notMem_strongTypicalFinset_le hn (P.map Prod.snd) hμ

/-- **Theorem 1, Case 2 general achievability** (`\eqref{eq:Ib}`, Remark 2): for ANY
`P, Q : PMF (U × V)` (even without support inclusion, and for arbitrary `k : ℕ → ℕ` and DMC `Γ`),
every `0 < θ < D(P_V ‖ Q_V)` is achievable at any Type-I error level `ε ≥ 0` via a purely local
`V`-marginal strong-typicality test. -/
theorem sublin_case2_achievable_general {U V X Y : Type*} [Fintype U] [Fintype V] [Nonempty X]
    [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (k : ℕ → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {θ : ℝ≥0∞} (hθ0 : 0 < θ)
    (hθ : let _ : MeasurableSpace V := ⊤
      θ < InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) :
    IsSublinAchievable P Q Γ k ε θ := by
  classical
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  dsimp only at hθ
  let P_V : PMF V := P.map Prod.snd
  let Q_V : PMF V := Q.map Prod.snd
  by_cases hsupp : P_V.support ⊆ Q_V.support
  · have hkl := klDiv_pmf_eq_ofReal_discreteKLDiv_of_support hsupp
    have hkl_ne_top : InformationTheory.klDiv P_V.toMeasure Q_V.toMeasure ≠ ⊤ := by
      rw [hkl.1]; exact ENNReal.ofReal_ne_top
    have hθ_ne_top : θ ≠ ⊤ := ne_top_of_lt hθ
    have hθ_lt_D : θ.toReal < discreteKLDiv P_V.toProbDist Q_V.toProbDist := by
      have h1 : θ.toReal < (InformationTheory.klDiv P_V.toMeasure Q_V.toMeasure).toReal :=
        (ENNReal.toReal_lt_toReal hθ_ne_top hkl_ne_top).mpr hθ
      rwa [hkl.1, ENNReal.toReal_ofReal hkl.2] at h1
    let θ' : ℝ := (θ.toReal + discreteKLDiv P_V.toProbDist Q_V.toProbDist) / 2
    have hθ_lt_θ' : θ.toReal < θ' := by dsimp [θ']; linarith
    have hθ'_lt_D : θ' < discreteKLDiv P_V.toProbDist Q_V.toProbDist := by dsimp [θ']; linarith
    have hsupp_r : ∀ v : V, Q_V.toProbDist v = 0 → P_V.toProbDist v = 0 := fun v hv ↦ by
      have hQv : Q_V v = 0 :=
        ((ENNReal.toReal_eq_zero_iff (Q_V v)).mp
          (by simpa [PMF.toProbDist_apply] using hv)).resolve_right (Q_V.apply_ne_top v)
      have hPv : P_V v = 0 := by
        by_contra hne_p
        exact (Q_V.mem_support_iff v).mp (hsupp ((P_V.mem_support_iff v).mpr hne_p)) hQv
      simp [PMF.toProbDist_apply, hPv]
    have hmem_p : P_V.toProbDist ∈
        {p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧ ∀ v, Q_V.toProbDist v = 0 → p v = 0} :=
      ⟨P_V.isProbDist_toProbDist.1, P_V.isProbDist_toProbDist.2, hsupp_r⟩
    have hne : ({P_V.toProbDist} ∩
        {p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧
          ∀ v, Q_V.toProbDist v = 0 → p v = 0}).Nonempty := ⟨P_V.toProbDist, rfl, hmem_p⟩
    have htend := tendsto_sInf_discreteKLDiv_closed_support Q_V.toProbDist
      (isClosed_singleton (x := P_V.toProbDist)) hne
    have hlim_eq : sInf ((fun p ↦ discreteKLDiv p Q_V.toProbDist) ''
        ({P_V.toProbDist} ∩ {p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧
          ∀ v, Q_V.toProbDist v = 0 → p v = 0})) =
        discreteKLDiv P_V.toProbDist Q_V.toProbDist := by
      have hinter : {P_V.toProbDist} ∩
          {p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧ ∀ v, Q_V.toProbDist v = 0 → p v = 0} =
          {P_V.toProbDist} := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, hp ▸ hmem_p⟩⟩
      rw [hinter, Set.image_singleton, csInf_singleton]
    rw [hlim_eq] at htend
    have hev_μ := htend.eventually (lt_mem_nhds hθ'_lt_D)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_μ
    obtain ⟨r, hr_pos, hr_ball⟩ := hev_μ
    let μ : ℝ := r / 2
    have hμ_pos : 0 < μ := half_pos hr_pos
    have hμ_inf : θ' < sInf ((fun p ↦ discreteKLDiv p Q_V.toProbDist) ''
        {p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧
          (∀ v, Q_V.toProbDist v = 0 → p v = 0) ∧
          ∃ q ∈ ({P_V.toProbDist} : Set (V → ℝ)), ∀ v, |p v - q v| ≤ μ}) := by
      refine hr_ball ⟨?_, hμ_pos⟩
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hμ_pos, μ]
      linarith
    let S : ∀ n : ℕ, DetectionScheme U V X Y n (k n) := fun n ↦ localTestScheme P μ n (k n)
    rw [isSublinAchievable_def]
    refine ⟨hθ0, S, (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
      (fun n ↦ typeIIError_le_one Q Γ (S n))).mpr ⟨?_, ?_⟩⟩
    · exact ((tendsto_typeIError_localTestScheme P Γ hμ_pos k).limsup_eq).le.trans hε
    · intro θ'' hθ''
      have hθ''_lt : θ'' < θ' := (toReal_lt_of_ofReal_lt hθ_ne_top hθ'').trans hθ_lt_θ'
      filter_upwards [eventually_ge_atTop 1,
        eventually_poly_exp_le_exp hθ''_lt (Fintype.card V)] with n hn hpoly
      have hD : ∀ ν : PMF V, ν.support ⊆ P_V.support →
          (∀ v : V, P_V v ≠ 0 → |(ν v).toReal - (P_V v).toReal| ≤ μ) →
          ν.support ⊆ Q_V.support →
            θ' ≤ discreteKLDiv (fun v ↦ (ν v).toReal) (fun v ↦ (Q_V v).toReal) := by
        intro ν hνP hν_ball hνQ
        have hmem_set : ν.toProbDist ∈
            {p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧
              (∀ v, Q_V.toProbDist v = 0 → p v = 0) ∧
              ∃ q ∈ ({P_V.toProbDist} : Set (V → ℝ)), ∀ v, |p v - q v| ≤ μ} := by
          refine ⟨ν.isProbDist_toProbDist.1, ν.isProbDist_toProbDist.2, ?_,
            P_V.toProbDist, rfl, ?_⟩
          · intro v hv
            have hQv : Q_V v = 0 :=
              ((ENNReal.toReal_eq_zero_iff (Q_V v)).mp
                (by simpa [PMF.toProbDist_apply] using hv)).resolve_right (Q_V.apply_ne_top v)
            have hνv : ν v = 0 := by
              by_contra hne_ν
              exact (Q_V.mem_support_iff v).mp (hνQ ((ν.mem_support_iff v).mpr hne_ν)) hQv
            simp [PMF.toProbDist_apply, hνv]
          · intro v
            simp only [PMF.toProbDist_apply]
            by_cases hPv : P_V v = 0
            · have hνv : ν v = 0 := by
                by_contra hne_ν
                exact (P_V.mem_support_iff v).mp (hνP ((ν.mem_support_iff v).mpr hne_ν)) hPv
              simpa [hPv, hνv] using hμ_pos.le
            · exact hν_ball v hPv
        have hbdd : BddBelow ((fun p ↦ discreteKLDiv p Q_V.toProbDist) ''
            {p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧
              (∀ v, Q_V.toProbDist v = 0 → p v = 0) ∧
              ∃ q ∈ ({P_V.toProbDist} : Set (V → ℝ)), ∀ v, |p v - q v| ≤ μ}) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨p, hp, rfl⟩
          dsimp only
          exact discreteKLDiv_nonneg hp.1 (fun _ ↦ Q_V.toProbDist_nonneg _) hp.2.1
            Q_V.sum_toReal_eq_one hp.2.2.1
        have hle := csInf_le hbdd ⟨ν.toProbDist, hmem_set, rfl⟩
        simpa [PMF.toProbDist_def] using hμ_inf.le.trans hle
      rw [typeIIError_localTestScheme P Q Γ μ n (k n)]
      exact (sum_strongTypicalFinset_pi_le hn P_V Q_V μ hD).trans hpoly
  · rw [Set.not_subset] at hsupp
    obtain ⟨v₀, hv₀P, hv₀Q⟩ := hsupp
    rw [PMF.mem_support_iff] at hv₀P hv₀Q
    push Not at hv₀Q
    let μ : ℝ := (P_V v₀).toReal / 2
    have hP_pos : 0 < (P_V v₀).toReal := ENNReal.toReal_pos hv₀P (P_V.apply_ne_top v₀)
    have hμ_pos : 0 < μ := half_pos hP_pos
    let S : ∀ n : ℕ, DetectionScheme U V X Y n (k n) := fun n ↦ localTestScheme P μ n (k n)
    rw [isSublinAchievable_def]
    refine ⟨hθ0, S, (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
      (fun n ↦ typeIIError_le_one Q Γ (S n))).mpr ⟨?_, ?_⟩⟩
    · exact ((tendsto_typeIError_localTestScheme P Γ hμ_pos k).limsup_eq).le.trans hε
    · intro θ'' _
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hβ_zero : typeIIError Q Γ (S n) = 0 := by
        rw [typeIIError_localTestScheme]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hv₀ := ((mem_strongTypicalFinset_iff hn).mp hv).2 v₀ hv₀P
        have hcnt_pos : 0 < ((Finset.univ.filter fun i : Fin n ↦ v i = v₀).card : ℝ) / n := by
          have h1 := (abs_le.mp hv₀).1
          dsimp only [μ, P_V] at h1
          dsimp only [P_V] at hP_pos
          linarith
        have hcard_ne : (Finset.univ.filter fun i : Fin n ↦ v i = v₀).card ≠ 0 := by
          intro hzero; simp [hzero] at hcnt_pos
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard_ne)
        have hpi0 : PMF.pi (fun _ : Fin n ↦ Q_V) v = 0 := by
          rw [PMF.pi_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (by simpa [(Finset.mem_filter.mp hi).2] using hv₀Q)
        change (PMF.pi (fun _ : Fin n ↦ Q_V) v).toReal = 0
        rw [hpi0, ENNReal.toReal_zero]
      rw [hβ_zero]
      exact (Real.exp_pos _).le

/-- **Theorem 1, Case 2 (general)** (`\eqref{eq:Ib}`, covering Remarks 1 and 2): for ANY
`P, Q : PMF (U × V)` (with no support assumption on `Q`), if `¬ HasZeroErrorInputPair Γ` and
`(k n : ℝ) / n → 0`, then `steinExponentSublin P Q Γ k ε = D(P_V ‖ Q_V)` for all `ε ∈ [0, 1)`. -/
theorem thm_sublinear_case2_general {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X]
    [Nonempty X] [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) (k : ℕ → ℕ)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    let _ : MeasurableSpace V := ⊤
    steinExponentSublin P Q Γ k ε =
      InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure := by
  let _ : MeasurableSpace V := ⊤
  refine le_antisymm ?_ ?_
  · rw [steinExponentSublin_def]
    refine sSup_le fun θ hθ ↦ ?_
    change IsSublinAchievable P Q Γ k ε θ at hθ
    rw [isSublinAchievable_def] at hθ
    obtain ⟨_, S, hach⟩ := hθ
    exact sublin_case2_converse_general P Q Γ hconn k hk S hε1 hach
  · by_contra hlt
    push Not at hlt
    obtain ⟨θ, hs, hkl⟩ := exists_between hlt
    have hθ0 : 0 < θ := lt_of_le_of_lt zero_le hs
    have hach := sublin_case2_achievable_general P Q Γ k hε0 hθ0 hkl
    exact not_le_of_gt hs (by rw [steinExponentSublin_def]; exact le_sSup hach)

/-- **Theorem 1, Case 2** (`\eqref{eq:Ib}`): for a fully-connected DMC
(`¬ HasZeroErrorInputPair Γ`) and sublinear channel-use sequence `k`,
`steinExponentSublin P Q Γ k ε = D(P_V ‖ Q_V)` for all `ε ∈ [0, 1)`. -/
theorem thm_sublinear_case2 {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Nonempty X]
    [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) (k : ℕ → ℕ) (hk : IsSublinearSeq k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    let _ : MeasurableSpace V := ⊤
    steinExponentSublin P Q Γ k ε =
      InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure := by
  rw [isSublinearSeq_def] at hk
  exact thm_sublinear_case2_general P Q Γ hconn k hk.2 hε0 hε1

/-- **Theorem 1** (`\label{thm_sublinear}`, `\eqref{eq:Ia}`, `\eqref{eq:Ib}`): full channel
dichotomy for sublinear channel uses `k` at Type-I error level `ε ∈ [0, 1)` when `Q` has full
support:
1. If `HasZeroErrorInputPair Γ`, `steinExponentSublin P Q Γ k ε = exponentE1 P Q`.
2. If `¬ HasZeroErrorInputPair Γ`, `steinExponentSublin P Q Γ k ε = D(P_V ‖ Q_V)`. -/
theorem thm_sublinear {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Nonempty X]
    [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (k : ℕ → ℕ) (hk : IsSublinearSeq k) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (HasZeroErrorInputPair Γ → steinExponentSublin P Q Γ k ε = exponentE1 P Q) ∧
    (¬ HasZeroErrorInputPair Γ →
      let _ : MeasurableSpace V := ⊤
      steinExponentSublin P Q Γ k ε =
        InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) :=
  ⟨fun hconn ↦ thm_sublinear_case1 P Q hQ Γ hconn k hk hε0 hε1,
   fun hnconn ↦ thm_sublinear_case2 P Q Γ hnconn k hk hε0 hε1⟩

end Case2

/-! ### 4. Remarks 1 and 2 -/

section Remarks

/-- **Remark 1 (Finite values of `k`, Case 1)**: for a fixed constant number of channel uses
`k ≥ 1`, a triple `(x₀, x₁, yStar)` with `0 < Γ x₀ yStar` and `Γ x₁ yStar = 0`, and full-support
`Q`, the Stein exponent equals `exponentE1 P Q` for every allowed Type-I error threshold
`ε ∈ [(1 - Γ(yStar | x₀))^k, 1)`. -/
theorem remark1_finite_k_case1 {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Nonempty X]
    [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (x₀ x₁ : X) (yStar : Y) (_hx₀ : 0 < Γ x₀ yStar) (hx₁ : Γ x₁ yStar = 0)
    (k : ℕ) (_hk : 1 ≤ k) {ε : ℝ} (hε0 : (1 - (Γ x₀ yStar).toReal) ^ k ≤ ε) (hε1 : ε < 1) :
    steinExponentSublin P Q Γ (fun _ ↦ k) ε = exponentE1 P Q := by
  have hk_div : Tendsto (fun n : ℕ ↦ ((fun _ : ℕ ↦ k) n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  refine le_antisymm (steinExponentSublin_le_exponentE1 P Q hQ Γ (fun _ ↦ k) hk_div hε1) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨θ, hs, hE⟩ := exists_between hlt
  have hθ0 : 0 < θ := lt_of_le_of_lt zero_le hs
  have hach := hanScheme_isSublinAchievable P Q hQ Γ x₀ x₁ yStar hx₁ (fun _ ↦ k) hε0
    tendsto_const_nhds hθ0 hE
  exact not_le_of_gt hs (by rw [steinExponentSublin_def]; exact le_sSup hach)

/-- **Remark 1 (Finite values of `k`, Case 2)**: for any fixed constant `k₀ ≥ 1` and
fully-connected DMC (`¬ HasZeroErrorInputPair Γ`), `steinExponentSublin P Q Γ (fun _ ↦ k₀) ε`
equals `D(P_V ‖ Q_V)` for all `ε ∈ [0, 1)`. -/
theorem remark1_finite_k_case2 {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Nonempty X]
    [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) (k₀ : ℕ) (_hk₀ : 1 ≤ k₀)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    let _ : MeasurableSpace V := ⊤
    steinExponentSublin P Q Γ (fun _ ↦ k₀) ε =
      InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure := by
  have hk_div : Tendsto (fun n : ℕ ↦ ((fun _ : ℕ ↦ k₀) n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (k₀ : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  exact thm_sublinear_case2_general P Q Γ hconn (fun _ ↦ k₀) hk_div hε0 hε1

/-- **Remark 2 (Case 2 without support inclusion)**: Equation `\eqref{eq:Ib}` continues to hold
without assuming `supp(P_UV) ⊆ supp(Q_UV)` (in particular allowing `D(P_V ‖ Q_V) = ⊤`). -/
theorem remark2_no_support {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Nonempty X]
    [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) (k : ℕ → ℕ) (hk : IsSublinearSeq k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    let _ : MeasurableSpace V := ⊤
    steinExponentSublin P Q Γ k ε =
      InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure := by
  rw [isSublinearSeq_def] at hk
  exact thm_sublinear_case2_general P Q Γ hconn k hk.2 hε0 hε1

end Remarks

/-! ### 5. Corollary 1: When communication never helps -/

section Corollary1

private lemma discreteKLDiv_eq_zero_iff {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ a : α, q a = 0 → p a = 0) :
    discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ funext fun a ↦ ?_, fun heq ↦ heq ▸ discreteKLDiv_self q⟩
  let f : α → ℝ := fun x ↦ p x * Real.log (p x / q x) - (p x - q x)
  have hf_nn : ∀ x : α, 0 ≤ f x := fun x ↦ by
    dsimp [f]
    by_cases hpx : p x = 0
    · simp [hpx, hq.nonneg x]
    · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
      have hq_pos : 0 < q x := lt_of_le_of_ne (hq.nonneg x) (Ne.symm (mt (hsupp x) hpx))
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]]
        at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [hp_pos.ne']
      linarith
  have hf_sum : ∑ x : α, f x = 0 := by
    have hrew : ∑ x : α, f x = discreteKLDiv p q - (∑ x : α, p x - ∑ x : α, q x) := by
      simp_rw [f, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum]
    rw [hrew, h0, hp.sum_eq_one, hq.sum_eq_one, sub_self, sub_zero]
  have hfa : f a = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hf_nn x).mp hf_sum a
    (Finset.mem_univ a)
  dsimp [f] at hfa
  by_cases hpa : p a = 0
  · rw [hpa, zero_mul, zero_sub, zero_sub, neg_neg] at hfa
    exact hpa.trans hfa.symm
  · have hp_pos : 0 < p a := lt_of_le_of_ne (hp.nonneg a) (Ne.symm hpa)
    have hq_pos : 0 < q a := lt_of_le_of_ne (hq.nonneg a) (Ne.symm (mt (hsupp a) hpa))
    by_contra hne
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos)
      (fun heq ↦ hne ((div_eq_one_iff_eq hp_pos.ne').mp heq).symm)
    rw [show Real.log (q a / p a) = -Real.log (p a / q a) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hp_pos
    have hsimp : p a * (q a / p a - 1) = q a - p a := by field_simp [hp_pos.ne']
    linarith

/-- **Corollary 1 characterization**: when `Q` has full support, `exponentE1 P Q = D(P_V ‖ Q_V)`
if and only if the marginal compatibility condition `\eqref{eq:cond}` holds:
`∀ u, ∑ v, P_V(v) * Q(u, v) / Q_V(v) = P_U(u)`. -/
theorem exponentE1_eq_klDiv_snd_iff {U V : Type*} [Finite U] [Fintype V]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) :
    exponentE1 P Q =
        (let _ : MeasurableSpace V := ⊤
         InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) ↔
      ∀ u : U,
        ∑ v : V, ((P.map Prod.snd) v).toReal *
            ((Q (u, v)).toReal / ((Q.map Prod.snd) v).toReal) =
          ((P.map Prod.fst) u).toReal := by
  classical
  have _ := Fintype.ofFinite U
  let _ : MeasurableSpace (U × V) := ⊤
  let _ : MeasurableSingletonClass (U × V) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  dsimp only
  let P_U := P.map Prod.fst
  let P_V := P.map Prod.snd
  let Q_V := Q.map Prod.snd
  have hU_ne : Nonempty U := ⟨P.support_nonempty.choose.1⟩
  have hQV_pos : ∀ v : V, 0 < Q_V v := fun v ↦ by
    obtain ⟨u₀⟩ := hU_ne
    have hle : Q (u₀, v) ≤ Q_V v := by
      dsimp only [Q_V]; rw [PMF.map_snd_apply_fintype]
      exact Finset.single_le_sum (f := fun u : U ↦ Q (u, v)) (fun _ _ ↦ zero_le)
        (Finset.mem_univ u₀)
    exact lt_of_lt_of_le (hQ (u₀, v)) hle
  have hQV_r_pos : ∀ v : V, 0 < (Q_V v).toReal :=
    fun v ↦ ENNReal.toReal_pos (hQV_pos v).ne' (Q_V.apply_ne_top v)
  have hkl_PV := klDiv_pmf_eq_ofReal_discreteKLDiv P_V Q_V hQV_pos
  let piJoint : U × V → ℝ := fun uv ↦
    (P_V uv.2).toReal * ((Q uv).toReal / (Q_V uv.2).toReal)
  have hpi_sum_v : ∀ v : V, ∑ u : U, piJoint (u, v) = (P_V v).toReal := fun v ↦ by
    calc ∑ u : U, (P_V v).toReal * ((Q (u, v)).toReal / (Q_V v).toReal)
        = ((P_V v).toReal / (Q_V v).toReal) * ∑ u : U, (Q (u, v)).toReal := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = (P_V v).toReal := by
          rw [← ENNReal.toReal_sum fun _ _ ↦ Q.apply_ne_top _, ← PMF.map_snd_apply_fintype]
          exact div_mul_cancel₀ _ (hQV_r_pos v).ne'
  have hpi_prob : IsProbDist piJoint := by
    refine ⟨fun uv ↦ by positivity, ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [hpi_sum_v, P_V.sum_toReal_eq_one]
  have hpi_snd : hpi_prob.toPMF.map Prod.snd = P_V := by
    ext v
    refine (ENNReal.toReal_eq_toReal_iff' ((hpi_prob.toPMF.map Prod.snd).apply_ne_top v)
      (P_V.apply_ne_top v)).mp ?_
    rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ hpi_prob.toPMF.apply_ne_top _]
    simp_rw [hpi_prob.toReal_toPMF_apply]
    exact hpi_sum_v v
  have hchain : ∀ μ : PMF (U × V), μ.map Prod.snd = P_V →
      discreteKLDiv μ.toProbDist Q.toProbDist =
        discreteKLDiv P_V.toProbDist Q_V.toProbDist + discreteKLDiv μ.toProbDist piJoint := by
    intro μ hμ_snd
    have hPV_sum : ∀ v : V, (P_V v).toReal = ∑ u : U, (μ (u, v)).toReal := fun v ↦ by
      rw [← hμ_snd, PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ μ.apply_ne_top _]
    rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_comm (s := (Finset.univ : Finset U))]
    have hPV_expand :
        (∑ v : V, P_V.toProbDist v * Real.log (P_V.toProbDist v / Q_V.toProbDist v)) =
          ∑ v : V, ∑ u : U, (μ (u, v)).toReal * Real.log ((P_V v).toReal / (Q_V v).toReal) :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [← Finset.sum_mul, ← hPV_sum v, PMF.toProbDist_apply, PMF.toProbDist_apply]
    rw [hPV_expand, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hμ0 : μ (u, v) = 0
    · simp [PMF.toProbDist_apply, hμ0]
    · have hμ_pos : (μ (u, v)).toReal ≠ 0 :=
        (ENNReal.toReal_pos hμ0 (μ.apply_ne_top (u, v))).ne'
      have hle_v : μ (u, v) ≤ P_V v := by
        rw [← hμ_snd, PMF.map_snd_apply_fintype]
        exact Finset.single_le_sum (f := fun u' : U ↦ μ (u', v)) (fun _ _ ↦ zero_le)
          (Finset.mem_univ u)
      have hPV_r_pos : (P_V v).toReal ≠ 0 :=
        (ENNReal.toReal_pos (fun hz ↦ hμ0 (le_antisymm (hle_v.trans_eq hz) bot_le))
          (P_V.apply_ne_top v)).ne'
      have hQ_r_pos : (Q (u, v)).toReal ≠ 0 :=
        (ENNReal.toReal_pos (hQ (u, v)).ne' (Q.apply_ne_top (u, v))).ne'
      have hpi_pos : piJoint (u, v) ≠ 0 :=
        mul_ne_zero hPV_r_pos (div_ne_zero hQ_r_pos (hQV_r_pos v).ne')
      have hdiv_eq : (μ (u, v)).toReal / (Q (u, v)).toReal =
          ((P_V v).toReal / (Q_V v).toReal) * ((μ (u, v)).toReal / piJoint (u, v)) := by
        dsimp [piJoint]; field_simp [hPV_r_pos, hQ_r_pos, (hQV_r_pos v).ne']
      simp only [PMF.toProbDist_apply]
      rw [hdiv_eq, Real.log_mul (div_ne_zero hPV_r_pos (hQV_r_pos v).ne')
        (div_ne_zero hμ_pos hpi_pos)]
      ring
  have hsupp_pi : ∀ (μ : PMF (U × V)), μ.map Prod.snd = P_V →
      ∀ uv : U × V, piJoint uv = 0 → μ.toProbDist uv = 0 := by
    intro μ hμ_snd ⟨u, v⟩ hpi0
    have hQ_r_pos : (Q (u, v)).toReal ≠ 0 :=
      (ENNReal.toReal_pos (hQ (u, v)).ne' (Q.apply_ne_top (u, v))).ne'
    have hPV_r0 : (P_V v).toReal = 0 := (mul_eq_zero.mp hpi0).resolve_right
      (div_ne_zero hQ_r_pos (hQV_r_pos v).ne')
    have hPV0 : P_V v = 0 :=
      ((ENNReal.toReal_eq_zero_iff (P_V v)).mp hPV_r0).resolve_right (P_V.apply_ne_top v)
    have hle : μ (u, v) ≤ P_V v := by
      rw [← hμ_snd, PMF.map_snd_apply_fintype]
      exact Finset.single_le_sum (f := fun u' : U ↦ μ (u', v)) (fun _ _ ↦ zero_le)
        (Finset.mem_univ u)
    simp [PMF.toProbDist_apply, le_antisymm (hle.trans_eq hPV0) bot_le]
  constructor
  · intro heq
    obtain ⟨μ, hμ_fst, hμ_snd, _, hE1_eq, _⟩ := exists_isMin_exponentE1 P Q hQ
    rw [heq, hkl_PV.1] at hE1_eq
    have hD_eq : discreteKLDiv μ.toProbDist Q.toProbDist =
        discreteKLDiv P_V.toProbDist Q_V.toProbDist := by
      have h1 := (congrArg ENNReal.toReal hE1_eq).symm
      rwa [ENNReal.toReal_ofReal hkl_PV.2,
        ENNReal.toReal_ofReal (klDiv_pmf_eq_ofReal_discreteKLDiv μ Q hQ).2] at h1
    have hchain_μ := hchain μ hμ_snd
    have hdiv_pi0 : discreteKLDiv μ.toProbDist piJoint = 0 := by linarith
    have hμ_eq_pi : μ.toProbDist = piJoint :=
      (discreteKLDiv_eq_zero_iff μ.isProbDist_toProbDist hpi_prob (hsupp_pi μ hμ_snd)).mp hdiv_pi0
    intro u
    have hfu : ((μ.map Prod.fst) u).toReal = (P_U u).toReal := by rw [hμ_fst]
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ μ.apply_ne_top _] at hfu
    calc ∑ v : V, (P_V v).toReal * ((Q (u, v)).toReal / (Q_V v).toReal)
        = ∑ v : V, piJoint (u, v) := rfl
      _ = ∑ v : V, μ.toProbDist (u, v) := by rw [hμ_eq_pi]
      _ = (P_U u).toReal := by simpa [PMF.toProbDist_apply] using hfu
  · intro hcond
    have hpi_fst : hpi_prob.toPMF.map Prod.fst = P_U := by
      ext u
      refine (ENNReal.toReal_eq_toReal_iff' ((hpi_prob.toPMF.map Prod.fst).apply_ne_top u)
        (P_U.apply_ne_top u)).mp ?_
      rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ hpi_prob.toPMF.apply_ne_top _]
      simp_rw [hpi_prob.toReal_toPMF_apply]; exact hcond u
    have hE1_le : exponentE1 P Q ≤ klDiv hpi_prob.toPMF.toMeasure Q.toMeasure := by
      rw [exponentE1_def]; exact sInf_le ⟨hpi_prob.toPMF, hpi_fst, hpi_snd, rfl⟩
    have hkl_pi := klDiv_pmf_eq_ofReal_discreteKLDiv hpi_prob.toPMF Q hQ
    have hchain_pi := hchain hpi_prob.toPMF hpi_snd
    rw [hpi_prob.toProbDist_toPMF, discreteKLDiv_self, add_zero] at hchain_pi
    rw [hkl_pi.1, hpi_prob.toProbDist_toPMF, hchain_pi, ← hkl_PV.1] at hE1_le
    exact le_antisymm hE1_le (klDiv_snd_le_exponentE1 P Q)

/-- **Corollary 1 (When communication never helps)** (`\eqref{eq:cond}`, `\eqref{eq:exact}`): if
`Q` has full support and satisfies `\eqref{eq:cond}`, then for any DMC `Γ` and any sublinear `k`,
the Stein exponent collapses to the local test exponent `D(P_V ‖ Q_V)` for all `ε ∈ [0, 1)`. -/
theorem corollary1_when_comm_never_helps {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X]
    [Nonempty X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (Γ : DiscreteChannel X Y) (k : ℕ → ℕ) (hk : IsSublinearSeq k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcond : ∀ u : U,
      ∑ v : V, ((P.map Prod.snd) v).toReal *
          ((Q (u, v)).toReal / ((Q.map Prod.snd) v).toReal) =
        ((P.map Prod.fst) u).toReal) :
    let _ : MeasurableSpace V := ⊤
    steinExponentSublin P Q Γ k ε =
      InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure := by
  let _ : MeasurableSpace V := ⊤
  dsimp only
  have hthm := thm_sublinear P Q hQ Γ k hk hε0 hε1
  by_cases hconn : HasZeroErrorInputPair Γ
  · rw [hthm.1 hconn]
    exact (exponentE1_eq_klDiv_snd_iff P Q hQ).mpr hcond
  · exact hthm.2 hconn

/-- **Corollary 1 (Testing against independence)**: when `Q_UV = P_U ⊗ P_V` has full support,
the Stein exponent is `0` for every DMC `Γ`, sublinear `k`, and `ε ∈ [0, 1)`. -/
theorem corollary1_testing_against_independence {U V X Y : Type*} [Fintype U] [Fintype V]
    [Finite X] [Nonempty X] [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv)
    (hind : ∀ uv : U × V, Q uv = (P.map Prod.fst) uv.1 * (P.map Prod.snd) uv.2)
    (Γ : DiscreteChannel X Y) (k : ℕ → ℕ) (hk : IsSublinearSeq k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    steinExponentSublin P Q Γ k ε = 0 := by
  let _ : MeasurableSpace V := ⊤
  have hQsnd : Q.map Prod.snd = P.map Prod.snd := by
    ext v; rw [PMF.map_snd_apply_fintype]; simp_rw [hind, ← Finset.sum_mul]
    rw [show ∑ u : U, (P.map Prod.fst) u = 1 from by simpa [tsum_fintype] using
      (P.map Prod.fst).tsum_coe, one_mul]
  have hPV_pos : ∀ v : V, 0 < ((P.map Prod.snd) v).toReal := fun v ↦ by
    obtain ⟨u₀⟩ := (⟨P.support_nonempty.choose.1⟩ : Nonempty U)
    have h0 : 0 < (P.map Prod.fst) u₀ * (P.map Prod.snd) v := hind (u₀, v) ▸ hQ (u₀, v)
    exact ENNReal.toReal_pos (fun hz ↦ by simp [hz] at h0) ((P.map Prod.snd).apply_ne_top v)
  have hcond : ∀ u : U,
      ∑ v : V, ((P.map Prod.snd) v).toReal *
          ((Q (u, v)).toReal / ((Q.map Prod.snd) v).toReal) =
        ((P.map Prod.fst) u).toReal := fun u ↦ by
    simp_rw [hQsnd, hind (u, _), ENNReal.toReal_mul]
    calc ∑ v : V, ((P.map Prod.snd) v).toReal *
          (((P.map Prod.fst) u).toReal * ((P.map Prod.snd) v).toReal /
            ((P.map Prod.snd) v).toReal)
        = ∑ v : V, ((P.map Prod.snd) v).toReal * ((P.map Prod.fst) u).toReal :=
            Finset.sum_congr rfl fun v _ ↦ by rw [mul_div_cancel_right₀ _ (hPV_pos v).ne']
      _ = ((P.map Prod.fst) u).toReal := by
            rw [← Finset.sum_mul, (P.map Prod.snd).sum_toReal_eq_one, one_mul]
  have hcol := corollary1_when_comm_never_helps P Q hQ Γ k hk hε0 hε1 hcond
  dsimp only at hcol
  rw [hcol, hQsnd, InformationTheory.klDiv_self]

end Corollary1

end Papers.arxiv_2601_07989

end
