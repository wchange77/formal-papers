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

public import Papers.arxiv_2601_07989.Defs

import PaperLib.InformationTheory.Entropy.StrongTypicality
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Genuine-Carrier Errata Counterexamples

Explicit counterexamples on canonical carriers witnessing the five compiled-source discrepancies in
`ResourceLimited_Detection_v5.tex` (`arXiv:2601.07989v1`):
1. `erratum_step64_counterexample` (`(step62)` / `(step64)`, App. E.2): sign of `ℓ_n` in `γ_min`.
2. `erratum_Dn_bound_counterexample` (`(eq:D_nbound)`, App. E.2): `-(1 - ε)/η` vs `-α_n/(1 - η)`.
3. `erratum_allQU_counterexample` (`(eq:allQU)`, App. E): typical-fraction limit vs `Q_U^n` mass.
4. `erratum_kprime_cost_min_counterexample` (`thm:resources` proof, Sec. III): `min` vs `max` cost.
5. `erratum_f2_zero_support_counterexample` (`(eq:f2)`, App. E.1): `P_U^n(T_{μ/2}(Q_U)) = 0`.
See `README.md#formalization-notes` for full details and repairs.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_07989

/-! ### 1. Local counterexample helpers -/

private noncomputable def bscQuarter : DiscreteChannel (Fin 2) (Fin 2) := fun x ↦
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (if y = x then 3 / 4 else 1 / 4)) <| by
    rw [Fin.sum_univ_two]; fin_cases x <;> dsimp <;>
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num

private lemma bscQuarter_not_zeroError : ¬ HasZeroErrorInputPair bscQuarter := by
  rw [hasZeroErrorInputPair_def]; rintro ⟨_, x₁, y, _, hz⟩
  fin_cases x₁ <;> fin_cases y <;> simp [bscQuarter] at hz <;> norm_num at hz

private lemma bscQuarter_toReal (x y : Fin 2) :
    (bscQuarter x y).toReal = if y = x then 3 / 4 else 1 / 4 := by
  rw [bscQuarter, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

private lemma isZeroCostFn_indicator_fin2 :
    IsZeroCostFn (fun x : Fin 2 ↦ if x = 0 then (0 : ℝ) else 1) :=
  (isZeroCostFn_def _).mpr ⟨fun x ↦ by fin_cases x <;> norm_num, fun x ↦ by fin_cases x <;> simp⟩

private lemma tendsto_sqrt_div_nat : Tendsto (fun n : ℕ ↦ Real.sqrt n / (n : ℝ)) atTop (𝓝 0) := by
  refine (by simpa only [div_zero, Real.sqrt_zero] using
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sqrt :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0)).congr'
    (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
    div_eq_div_iff (Real.sqrt_pos.mpr hn).ne' hn.ne', one_mul, Real.mul_self_sqrt hn.le]

private lemma isSublinearCostSeq_sqrt_add_one (a : ℝ) (ha : 0 < a) :
    IsSublinearCostSeq (fun n : ℕ ↦ a * (Real.sqrt n + 1)) := by
  refine (isSublinearCostSeq_def _).mpr ⟨fun _ ↦ by positivity,
    tendsto_const_nhds.pos_mul_atTop ha <| tendsto_atTop_add_const_right _ 1 <|
      tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun _ hn ↦
        (le_max_left b 0).trans <| (Real.sqrt_sq (le_max_right b 0)).symm.trans_le <|
          Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast hn))⟩, ?_⟩
  have h : Tendsto (fun n : ℕ ↦ a * (Real.sqrt n / (n : ℝ) + 1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero, div_zero] using (tendsto_const_nhds (x := a)).mul
      (tendsto_sqrt_div_nat.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  exact h.congr fun _ ↦ by ring

private noncomputable def muSeq (n : ℕ) : ℝ := ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1)⁻¹

private lemma muSeq_pos (n : ℕ) : 0 < muSeq n := by dsimp [muSeq]; positivity

private lemma tendsto_muSeq_zero : Tendsto muSeq atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp <| tendsto_atTop_add_const_right _ _ <|
    tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_atTop.mpr fun b ↦
      ⟨(b ^ 2) ^ 2, fun _ hn ↦ Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by nlinarith))⟩

private lemma sqrt4_pow4_le (n : ℕ) : (Nat.sqrt (Nat.sqrt n) : ℝ) ^ 4 ≤ (n : ℝ) := by
  exact_mod_cast calc (Nat.sqrt (Nat.sqrt n)) ^ 4 = ((Nat.sqrt (Nat.sqrt n)) ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (by simpa [sq] using Nat.sqrt_le _) 2
    _ ≤ n := by simpa [sq] using Nat.sqrt_le n

private lemma sqrt4_add_one_sq_le (n : ℕ) :
    ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) ^ 2 ≤ 2 * Real.sqrt n + 2 := by
  have hm2 : (Nat.sqrt (Nat.sqrt n) : ℝ) ^ 2 ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (sq_nonneg _), ← pow_mul]; exact Real.sqrt_le_sqrt (sqrt4_pow4_le n)
  nlinarith [sq_nonneg ((Nat.sqrt (Nat.sqrt n) : ℝ) - 1)]

private lemma tendsto_inv_muSeq_sq_div :
    Tendsto (fun n : ℕ ↦ ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [mul_zero, add_zero, div_zero] using ((tendsto_const_nhds (x := (2 : ℝ))).mul
      tendsto_sqrt_div_nat).add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop)) (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  exact (div_le_div_of_nonneg_right (sqrt4_add_one_sq_le n) (Nat.cast_pos.mpr hn1).le).trans_eq
    (by ring)

private lemma tendsto_const_div_muSeq_sq_mul (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (4 * (muSeq n) ^ 2 * (n : ℝ))) atTop (𝓝 0) :=
  (by simpa using (tendsto_const_nhds (x := c / 4)).mul tendsto_inv_muSeq_sq_div :
    Tendsto (fun n : ℕ ↦ (c / 4) * (((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) ^ 2 / (n : ℝ)))
      atTop (𝓝 0)).congr fun n ↦ by rw [muSeq, inv_pow]; field_simp

private noncomputable def kPrime (C : ℕ → ℝ) (n : ℕ) : ℕ :=
  ⌊Real.sqrt ((n : ℝ) * max (C n) 1)⌋₊

private lemma tendsto_kPrime_div {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) :
    Tendsto (fun n : ℕ ↦ (kPrime C n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [isSublinearCostSeq_def] at hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [add_zero, div_zero, Real.sqrt_zero, ← add_div] using (hC.2.2.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).sqrt)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; rw [div_le_iff₀ hn]
  refine (Nat.floor_le (Real.sqrt_nonneg _)).trans <| (Real.sqrt_le_sqrt <|
    mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right zero_le_one)
      (by linarith [hC.1 n])) hn.le).trans_eq ?_
  rw [show (n : ℝ) * (C n + 1) = ((C n + 1) / (n : ℝ)) * (n : ℝ) ^ 2 by field_simp [hn.ne'],
    Real.sqrt_mul (div_nonneg (by linarith [hC.1 n]) hn.le), Real.sqrt_sq hn.le]

private lemma sum_pi_prod_fst {U V : Type*} [Fintype V] (μ : PMF (U × V)) (n : ℕ)
    (u : Fin n → U) : ∑ v : Fin n → V, (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal =
      (PMF.pi (fun _ : Fin n ↦ μ.map Prod.fst) u).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod, ← Fintype.prod_sum fun i b ↦ (μ (u i, b)).toReal,
    PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ μ.apply_ne_top _]

private lemma sum_pi_prod_eq_one {U V : Type*} [Fintype U] [Fintype V] (μ : PMF (U × V)) (n : ℕ) :
    ∑ uv : (Fin n → U) × (Fin n → V),
      (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (uv.1 i, uv.2 i)).toReal = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [sum_pi_prod_fst]; exact (PMF.pi _).sum_toReal_eq_one

private noncomputable def accProb {V Z M : Type*} [Fintype Z]
    (K : DiscreteChannel M Z) (dec : V → Z → Fin 2) (v : V) (m : M) : ℝ :=
  ∑ z : Z, if dec v z = 0 then (K m z).toReal else 0

private lemma jointErrorProb_zero_eq_sum_accProb {U V X Y : Type*} [Fintype U] [Fintype V]
    [Fintype Y] (R : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ}
    (S : DetectionScheme U V X Y n m) :
    jointErrorProb R Γ S 0 = ∑ u : Fin n → U, ∑ v : Fin n → V,
      (PMF.pi (fun _ : Fin n ↦ R) fun i ↦ (u i, v i)).toReal *
        accProb (dmcExtend m Γ) S.decode v (S.encode u) := by
  rw [jointErrorProb_def]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [accProb, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp

/-! ### 2. Genuine-carrier counterexamples for verified source discrepancies -/

/-- **Erratum 1 counterexample (`(step62)` / `(step64)`, App. E.2)**: the exponent on
`γ_min` in the blowing-up upper bound for `Q(Y^n ∈ Â^{ℓ_n}(V^n))` must be `-ℓ_n` (i.e.
`γ_min⁻¹ ^ ℓ_n`), not `+ℓ_n`: on BSC(`1/4`) at `n = 4, ℓ = 1`, `γ_min = 1/4`, `β_4 = 1/256`,
`β_4 * exp(4 h_b(1/4)) * |Y|^1 * γ_min^1 = 1/54 < 13/256 = Q(Y^4 ∈ Â^1(V^4))`. -/
theorem erratum_step64_counterexample :
    ∃ (Q : PMF (Fin 2 × Fin 2)) (Γ : DiscreteChannel (Fin 2) (Fin 2))
      (S : DetectionScheme (Fin 2) (Fin 2) (Fin 2) (Fin 2) 4 4) (γ_min : ℝ),
      (∀ uv, 0 < Q uv) ∧ ¬ HasZeroErrorInputPair Γ ∧
      (∀ x y, γ_min ≤ (Γ x y).toReal) ∧ (∃ x y, (Γ x y).toReal = γ_min) ∧
      0 < γ_min ∧ γ_min ≤ 1 ∧
      typeIIError Q Γ S * Real.exp (4 * Real.binEntropy ((1 : ℝ) / 4)) *
          (Fintype.card (Fin 2) : ℝ) ^ 1 * γ_min ^ 1 <
        ∑ uv : (Fin 4 → Fin 2) × (Fin 4 → Fin 2),
          (PMF.pi (fun _ : Fin 4 ↦ Q) fun i ↦ (uv.1 i, uv.2 i)).toReal *
            ∑ y ∈ Finset.univ.filter (fun y : Fin 4 → Fin 2 ↦
                ∃ y' : Fin 4 → Fin 2, S.decode uv.2 y' = 0 ∧
                  (Finset.univ.filter fun i : Fin 4 ↦ y' i ≠ y i).card ≤ 1),
              (dmcExtend 4 Γ (S.encode uv.1) y).toReal := by
  let Q := PMF.uniformFintype (Fin 2 × Fin 2)
  let S : DetectionScheme (Fin 2) (Fin 2) (Fin 2) (Fin 2) 4 4 :=
    ⟨fun _ ↦ 0, fun _ y ↦ if y = (fun _ ↦ 1) then 0 else 1⟩
  have hdmc (y : Fin 4 → Fin 2) : (dmcExtend 4 bscQuarter (fun _ ↦ 0) y).toReal =
      ∏ i : Fin 4, (if y i = 0 then (3 / 4 : ℝ) else 1 / 4) := by
    rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ bscQuarter_toReal 0 (y i)
  have hβ : typeIIError Q bscQuarter S = 1 / 256 := by
    rw [typeIIError_def, jointErrorProb_zero_eq_sum_accProb]
    simp_rw [show ∀ u v, accProb (dmcExtend 4 bscQuarter) S.decode v (S.encode u) = 1 / 256 from
      fun _ _ ↦ by
        rw [accProb, Finset.sum_eq_single (fun _ ↦ 1) (fun _ _ hy ↦ by simp [S, hy])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [S, ↓reduceIte, show (0 : Fin 4 → Fin 2) = fun _ ↦ 0 from rfl, hdmc,
          Fin.prod_univ_four]; norm_num]
    rw [← Fintype.sum_prod_type', ← Finset.sum_mul, sum_pi_prod_eq_one Q 4, one_mul]
  have hhexp : Real.exp (4 * Real.binEntropy ((1 : ℝ) / 4)) = 256 / 27 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
      show 4 * (-(1 / 4 : ℝ) * Real.log (1 / 4) + -(1 - 1 / 4) * Real.log (1 - 1 / 4)) =
        Real.log 4 + Real.log ((4 / 3 : ℝ) ^ 3) by
        rw [Real.log_pow, show 1 - (1 : ℝ) / 4 = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv,
          show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]; ring,
      Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by positivity)]; norm_num
  have hthick_lb (u v : Fin 4 → Fin 2) : (13 / 256 : ℝ) ≤ ∑ y ∈ Finset.univ.filter
      (fun y : Fin 4 → Fin 2 ↦ ∃ y' : Fin 4 → Fin 2, S.decode v y' = 0 ∧
        (Finset.univ.filter fun i : Fin 4 ↦ y' i ≠ y i).card ≤ 1),
      (dmcExtend 4 bscQuarter (S.encode u) y).toReal := by
    let y0 : Fin 4 → Fin 2 := fun _ ↦ 1; let y1 (i j : Fin 4) : Fin 2 := if j = i then 0 else 1
    refine (Eq.le ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (s := {y0, y1 0, y1 1, y1 2,
      y1 3}) (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y0, by simp [S, y0], by
        rcases (by simpa using hy : y = y0 ∨ y = y1 0 ∨ y = y1 1 ∨ y = y1 2 ∨ y = y1 3) with
          rfl | rfl | rfl | rfl | rfl <;> decide⟩) fun _ _ _ ↦ ENNReal.toReal_nonneg)
    iterate 4 rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, show S.encode u = fun _ ↦ 0 from rfl]
    simp only [hdmc, y0, y1, Fin.prod_univ_four]; norm_num
  refine ⟨Q, bscQuarter, S, 1 / 4, fun _ ↦ by simp [Q, PMF.uniformFintype_apply],
    bscQuarter_not_zeroError, fun _ _ ↦ by rw [bscQuarter_toReal]; split_ifs <;> norm_num,
    ⟨0, 1, by simp [bscQuarter_toReal]⟩, by norm_num, by norm_num, ?_⟩
  have hrhs := (by rw [← Finset.sum_mul, sum_pi_prod_eq_one Q 4, one_mul] :
      (13 / 256 : ℝ) = ∑ uv : (Fin 4 → Fin 2) × (Fin 4 → Fin 2),
        (PMF.pi (fun _ : Fin 4 ↦ Q) fun i ↦ (uv.1 i, uv.2 i)).toReal * (13 / 256 : ℝ)).trans_le
    (Finset.sum_le_sum fun uv _ ↦ mul_le_mul_of_nonneg_left (hthick_lb uv.1 uv.2)
      ENNReal.toReal_nonneg)
  rw [hβ, hhexp, Fintype.card_fin] at *; linarith

/-- **Erratum 2 counterexample (`(eq:D_nbound)`, App. E.2)**: for any `η ∈ (0, 1 - ε)`, the
paper's bound `1 - ... - (1 - ε)/η` is strictly negative (even when `α_n = 0`), whereas the sharp
Markov bound `-α_n/(1 - η)` is positive. -/
theorem erratum_Dn_bound_counterexample :
    ∃ (P Q : PMF (Fin 2 × Fin 2)) (Γ : DiscreteChannel (Fin 2) (Fin 2)) (c : Fin 2 → ℝ)
      (C : ℕ → ℝ) (S : DetectionScheme (Fin 2) (Fin 2) (Fin 2) (Fin 2) 65536 65536)
      (ε η c_min μ_n : ℝ),
      (∀ uv, 0 < Q uv) ∧ ¬ HasZeroErrorInputPair Γ ∧ IsZeroCostFn c ∧
      IsSublinearCostSeq C ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 < η ∧ η < 1 - ε ∧
      0 < μ_n ∧ (∀ x : Fin 2, x ≠ 0 → c_min ≤ c x) ∧ 0 < c_min ∧
      typeIError P Γ S ≤ ε ∧ expectedCost P c S.encode ≤ C 65536 ∧
      1 - C 65536 / (c_min * (⌊Real.sqrt ((65536 : ℝ) * max (C 65536) 1)⌋₊ : ℝ)) -
          (Fintype.card (Fin 2) : ℝ) / (4 * μ_n ^ 2 * 65536) - (1 - ε) / η < 0 ∧
      0 < 1 - C 65536 / (c_min * (⌊Real.sqrt ((65536 : ℝ) * max (C 65536) 1)⌋₊ : ℝ)) -
          (Fintype.card (Fin 2) : ℝ) / (4 * μ_n ^ 2 * 65536) -
          typeIError P Γ S / (1 - η) := by
  let P := PMF.uniformFintype (Fin 2 × Fin 2)
  let c : Fin 2 → ℝ := fun x ↦ if x = 0 then 0 else 1; let C : ℕ → ℝ := fun n ↦ Real.sqrt n + 1
  let S : DetectionScheme (Fin 2) (Fin 2) (Fin 2) (Fin 2) 65536 65536 := ⟨fun _ ↦ 0, fun _ _ ↦ 0⟩
  have htI : typeIError P bscQuarter S = 0 := by rw [typeIError_def, jointErrorProb_def]; simp [S]
  have hC6 : C 65536 = 257 := by
    dsimp [C]; rw [show (65536 : ℝ) = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hrat :
      C 65536 / (1 * (⌊Real.sqrt ((65536 : ℝ) * max (C 65536) 1)⌋₊ : ℝ)) ≤ 257 / 4096 := by
    rw [hC6, one_mul]; refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) <|
      Nat.cast_le.mpr <| Nat.le_floor ?_
    push_cast; rw [max_eq_left (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4096)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcard : (Fintype.card (Fin 2) : ℝ) / (4 * (1 / 17 : ℝ) ^ 2 * 65536) = 289 / 131072 := by
    rw [Fintype.card_fin]; norm_num
  refine ⟨P, P, bscQuarter, c, C, S, 1 / 2, 1 / 4, 1, 1 / 17,
    fun _ ↦ by simp [P, PMF.uniformFintype_apply], bscQuarter_not_zeroError,
    isZeroCostFn_indicator_fin2, by simpa [C] using isSublinearCostSeq_sqrt_add_one 1 zero_lt_one,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun x hx ↦ by fin_cases x <;> [exact absurd rfl hx; norm_num [c]], by norm_num,
    by rw [htI]; norm_num,
    by rw [expectedCost_def, hC6]; simp_rw [show ∀ u, blockCost c (S.encode u) = 0 from fun _ ↦ by
      rw [blockCost_def]; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_left_iff.mpr fun h ↦
        absurd rfl h]; norm_num,
    ?_, ?_⟩
  · have : 0 ≤ C 65536 / (1 * (⌊Real.sqrt ((65536 : ℝ) * max (C 65536) 1)⌋₊ : ℝ)) := by positivity
    rw [hcard, show (1 - (1 / 2 : ℝ)) / (1 / 4) = 2 by norm_num]; linarith
  · rw [htI, hcard, zero_div, sub_zero]; linarith

/-- **Erratum 3 counterexample (`(eq:allQU)`, App. E)**: even when `Q_U^n(Ũ_n) → 1` under
expected cost `C n = 16 (√n + 1)`, `|T_{μ_n/2}(Q_U) ∩ Ũ_n| / |T_{μ_n/2}(Q_U)|` need not tend
to `1` — here it tends to `0`. -/
theorem erratum_allQU_counterexample :
    ∃ (_P Q : PMF (Fin 2 × Fin 2)) (Γ : DiscreteChannel (Fin 2) (Fin 2)) (c : Fin 2 → ℝ)
      (C : ℕ → ℝ) (enc : ∀ n : ℕ, (Fin n → Fin 2) → (Fin n → Fin 2)),
      (∀ uv, 0 < Q uv) ∧ ¬ HasZeroErrorInputPair Γ ∧ IsZeroCostFn c ∧
      IsSublinearCostSeq C ∧ (∀ n, expectedCost Q c (enc n) ≤ C n) ∧
      Tendsto (fun n ↦ ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin 2 ↦
          (∀ a : Fin 2, |((Finset.univ.filter fun i : Fin n ↦ u i = a).card : ℝ) / (n : ℝ) -
            (Q.map Prod.fst a).toReal| ≤ ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1)⁻¹ / 2) ∧
          hammingNorm (enc n u) ≤ ⌊Real.sqrt ((n : ℝ) * max (C n) 1)⌋₊),
        (PMF.pi (fun _ : Fin n ↦ Q.map Prod.fst) u).toReal) atTop (𝓝 1) ∧
      Tendsto (fun n ↦
        ((Finset.univ.filter (fun u : Fin n → Fin 2 ↦
            (∀ a : Fin 2, |((Finset.univ.filter fun i : Fin n ↦ u i = a).card : ℝ) / (n : ℝ) -
              (Q.map Prod.fst a).toReal| ≤ ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1)⁻¹ / 2) ∧
            hammingNorm (enc n u) ≤ ⌊Real.sqrt ((n : ℝ) * max (C n) 1)⌋₊)).card : ℝ) /
          ((Finset.univ.filter (fun u : Fin n → Fin 2 ↦
            ∀ a : Fin 2, |((Finset.univ.filter fun i : Fin n ↦ u i = a).card : ℝ) / (n : ℝ) -
              (Q.map Prod.fst a).toReal| ≤ ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1)⁻¹ / 2)).card : ℝ))
        atTop (𝓝 0) := by
  let Q : PMF (Fin 2 × Fin 2) := PMF.ofFintype
    (fun uv ↦ ENNReal.ofReal (if uv.1 = 0 then 1 / 6 else 1 / 3)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by split_ifs <;> norm_num,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  have hQU_val (a : Fin 2) : (Q.map Prod.fst a).toReal = if a = 0 then 1 / 3 else 2 / 3 := by
    rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two, ENNReal.toReal_add (Q.apply_ne_top _)
      (Q.apply_ne_top _)]; fin_cases a <;> simp [Q] <;> norm_num
  have hQU_pos (a : Fin 2) : Q.map Prod.fst a ≠ 0 := fun h ↦ by
    have h0 := hQU_val a; simp [h] at h0; split_ifs at h0 <;> norm_num at h0
  let c : Fin 2 → ℝ := fun x ↦ if x = 0 then 0 else 1; let C : ℕ → ℝ := fun n ↦ 16 * (√n + 1)
  have hC := isSublinearCostSeq_sqrt_add_one 16 (by norm_num)
  let enc (n : ℕ) (u : Fin n → Fin 2) : Fin n → Fin 2 :=
    if u ∈ strongTypicalFinset n (Q.map Prod.fst) (muSeq n / 4) then 0 else fun _ ↦ 1
  let isTyp (n : ℕ) (u : Fin n → Fin 2) : Prop := ∀ a : Fin 2,
    |((Finset.univ.filter fun i : Fin n ↦ u i = a).card : ℝ) / (n : ℝ) -
      (Q.map Prod.fst a).toReal| ≤ ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1)⁻¹ / 2
  let kp (n : ℕ) : ℕ := ⌊Real.sqrt ((n : ℝ) * max (C n) 1)⌋₊
  have hcost n : expectedCost Q c (enc n) ≤ C n := by
    rw [expectedCost_def]; rcases Nat.eq_zero_or_pos n with rfl | hn1; · simp [blockCost_def, c, C]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    refine (Finset.sum_le_sum (g := fun u ↦ (n : ℝ) * if u ∉ strongTypicalFinset n
        (Q.map Prod.fst) (muSeq n / 4) then (PMF.pi (fun _ : Fin n ↦ Q.map Prod.fst) u).toReal
        else 0) fun u _ ↦ by
      dsimp only [enc]; split_ifs <;> simp [blockCost_def, c, mul_comm]).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_notMem_strongTypicalFinset_le hn1 (Q.map Prod.fst)
      (div_pos (muSeq_pos n) (by norm_num))) hn_pos.le).trans ?_
    rw [Fintype.card_fin, Nat.cast_ofNat, show (n : ℝ) * (2 / (4 * (muSeq n / 4) ^ 2 * (n : ℝ))) =
      8 * ((Nat.sqrt (Nat.sqrt n) : ℝ) + 1) ^ 2 by dsimp [muSeq]; field_simp [hn_pos.ne']; ring]
    dsimp [C]; linarith [sqrt4_add_one_sq_le n]
  have htyp_filter {n : ℕ} (hn1 : 1 ≤ n) : Finset.univ.filter (isTyp n) =
      strongTypicalFinset n (Q.map Prod.fst) (muSeq n / 2) := by
    ext u; simp only [isTyp, muSeq, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_strongTypicalFinset_iff hn1]
    exact ⟨fun h ↦ ⟨fun a ha ↦ absurd ha (hQU_pos a), fun a _ ↦ h a⟩, fun h a ↦ h.2 a (hQU_pos a)⟩
  have hinter_eq : ∀ᶠ n : ℕ in atTop,
      Finset.univ.filter (fun u ↦ isTyp n u ∧ hammingNorm (enc n u) ≤ kp n) =
        strongTypicalFinset n (Q.map Prod.fst) (muSeq n / 4) := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_kPrime_div hC).eventually (gt_mem_nhds zero_lt_one)] with n hn1 hr
    have hkn : kp n < n := by exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hn1)).mp hr
    have hsub := strongTypicalFinset_mono n (Q.map Prod.fst)
      (by linarith [muSeq_pos n] : muSeq n / 4 ≤ muSeq n / 2)
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : isTyp n u ↔ u ∈ strongTypicalFinset n (Q.map Prod.fst) (muSeq n / 2) := by
      simpa using Finset.ext_iff.mp (htyp_filter hn1) u
    by_cases hu : u ∈ strongTypicalFinset n (Q.map Prod.fst) (muSeq n / 4)
    · simp [enc, hu, h1.mpr (hsub hu)]
    · simp [enc, hu, hammingNorm]; omega
  have hprob_lim : Tendsto (fun n ↦ ∑ u ∈ Finset.univ.filter (fun u ↦ isTyp n u ∧
      hammingNorm (enc n u) ≤ kp n), (PMF.pi (fun _ : Fin n ↦ Q.map Prod.fst) u).toReal)
      atTop (𝓝 1) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
      simpa using tendsto_const_nhds.sub ((tendsto_const_div_muSeq_sq_mul
        ((Fintype.card (Fin 2) : ℝ) * 16)).congr (f₂ := fun n ↦
          (Fintype.card (Fin 2) : ℝ) / (4 * (muSeq n / 4) ^ 2 * (n : ℝ))) fun _ ↦ by ring))
      tendsto_const_nhds ((eventually_ge_atTop 1).mono fun n hn1 ↦
        sum_mem_strongTypicalFinset_ge hn1 (Q.map Prod.fst) (div_pos (muSeq_pos n) (by norm_num)))
      (Eventually.of_forall fun _ ↦ (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
        ENNReal.toReal_nonneg).trans_eq (PMF.pi _).sum_toReal_eq_one)).congr'
      (hinter_eq.mono fun _ hn ↦ by dsimp only; rw [hn])
  let cnt0 {n : ℕ} (u : Fin n → Fin 2) : ℕ := (Finset.univ.filter fun i : Fin n ↦ u i = 0).card
  have hcnt0_eq {n : ℕ} (j : ℕ) :
      (Finset.univ.filter fun u : Fin n → Fin 2 ↦ cnt0 u = j).card = n.choose j := by
    rw [← (by rw [Finset.card_powersetCard, Finset.card_fin] :
      (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card = n.choose j)]
    exact Finset.card_bij (fun u _ ↦ Finset.univ.filter fun i : Fin n ↦ u i = 0)
      (fun _ hu ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ heq ↦ funext fun i ↦ (by decide : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b) _ _
        (by simpa [Finset.ext_iff] using Finset.ext_iff.mp heq i))
      (fun s hs ↦ ⟨fun i ↦ if i ∈ s then 0 else 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [cnt0, show (Finset.univ.filter fun i : Fin n ↦ (if i ∈ s then (0 : Fin 2) else 1)
          = 0) = s from by ext i; by_cases h : i ∈ s <;> simp [h]] using
          (Finset.mem_powersetCard.mp hs).2⟩, by ext i; by_cases h : i ∈ s <;> simp [h]⟩)
  have htyp_iff {n : ℕ} (hn1 : 1 ≤ n) {δ : ℝ} (u : Fin n → Fin 2) :
      u ∈ strongTypicalFinset n (Q.map Prod.fst) δ ↔ |(cnt0 u : ℝ) / (n : ℝ) - 1 / 3| ≤ δ := by
    have h0 := toReal_empiricalTypePMF_apply hn1 u 0
    have h1 : (empiricalTypePMF hn1 u 1).toReal = 1 - (cnt0 u : ℝ) / (n : ℝ) := by
      have ht := (empiricalTypePMF hn1 u).sum_toReal_eq_one; rw [Fin.sum_univ_two, h0] at ht
      linarith
    rw [mem_strongTypicalFinset_iff_empiricalTypePMF hn1]
    refine ⟨fun h ↦ by have h2 := h.2 0 (hQU_pos 0); rwa [h0, hQU_val] at h2, fun h ↦
      ⟨fun a _ ↦ (PMF.mem_support_iff _ _).mpr (hQU_pos a), fun a _ ↦ ?_⟩⟩
    fin_cases a <;> dsimp
    · rwa [h0, hQU_val]
    · rw [h1, hQU_val, show 1 - (cnt0 u : ℝ) / (n : ℝ) - (if (1 : Fin 2) = 0 then 1 / 3 else
        2 / 3) = -((cnt0 u : ℝ) / (n : ℝ) - 1 / 3) by simp; ring, abs_neg]; exact h
  have hch_step {n a : ℕ} (h : 12 * (a + 1) ≤ 5 * n) :
      (6 : ℝ) * (n.choose a : ℝ) ≤ 5 * (n.choose (a + 1) : ℝ) := by
    exact_mod_cast Nat.le_of_mul_le_mul_right (by
      have := Nat.mul_le_mul_left (n.choose a) (by omega : 6 * (a + 1) ≤ 5 * (n - a))
      linarith [Nat.choose_succ_right_eq n a]) (Nat.succ_pos a)
  have hch_pow {n a m : ℕ} (h : 12 * (a + m) ≤ 5 * n) :
      (n.choose a : ℝ) ≤ (5 / 6 : ℝ) ^ m * (n.choose (a + m) : ℝ) := by
    induction m generalizing a with | zero => simp | succ m ih =>
      have := hch_step (n := n) (a := a) (by omega)
      exact (by linarith : (n.choose a : ℝ) ≤ 5 / 6 * (n.choose (a + 1) : ℝ)).trans
        ((mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans_eq
          (by rw [pow_succ', add_assoc, add_comm 1 m, mul_assoc]))
  have hch_sum {n k : ℕ} (h : 12 * k ≤ 5 * n) :
      ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤ 6 * (n.choose k : ℝ) := by
    induction k with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ]; linarith [ih (by omega), hch_step h]
  have hnμ_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * muSeq n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨(2 * (Nat.ceil (max b 0) + 1)) ^ 4, fun n hn ↦ by
      let M := Nat.ceil (max b 0) + 1; let m := Nat.sqrt (Nat.sqrt n)
      have hm : 2 * M ≤ m := Nat.le_sqrt.mpr <| Nat.le_sqrt.mpr <| by
        rwa [show (2 * M) ^ 4 = 2 * M * (2 * M) * (2 * M * (2 * M)) by ring] at hn
      have hm24 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ m) (by norm_num : 2 ≤ 4)
      have hdiv : (m : ℝ) / 2 ≤ (n : ℝ) * muSeq n := by
        rw [muSeq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith [sqrt4_pow4_le n, show (1 : ℝ) ≤ m from by exact_mod_cast (by omega : 1 ≤ m)]
      have hbM : b ≤ M := (le_max_left b 0).trans ((Nat.le_ceil _).trans (by norm_cast; omega))
      linarith [show (2 * M : ℝ) ≤ m from by exact_mod_cast hm]⟩
  have hratio_le : ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter (fun u ↦ isTyp n u ∧ hammingNorm (enc n u) ≤ kp n)).card : ℝ) /
        ((Finset.univ.filter (isTyp n)).card : ℝ) ≤ 6 * (5 / 6 : ℝ) ^
          (⌊(n : ℝ) * (1 / 3 + muSeq n / 2)⌋₊ - ⌊(n : ℝ) * (1 / 3 + muSeq n / 4)⌋₊) := by
    filter_upwards [eventually_ge_atTop 1, hinter_eq,
      tendsto_muSeq_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
      hnμ_atTop.eventually (eventually_ge_atTop 4)] with n hn1 hinter hμ6 hnμ4
    rw [hinter, htyp_filter hn1]
    let k₀ := ⌊(n : ℝ) * (1 / 3 + muSeq n / 4)⌋₊; let k₁ := ⌊(n : ℝ) * (1 / 3 + muSeq n / 2)⌋₊
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; have hmu_nn := (muSeq_pos n).le
    have hk₀_le_k₁ : k₀ ≤ k₁ := Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
    have hk₁_bound : 12 * k₁ ≤ 5 * n := by
      have hle := (Nat.floor_le (mul_nonneg hn_pos.le (by linarith))).trans
        (mul_le_mul_of_nonneg_left (by linarith : 1 / 3 + muSeq n / 2 ≤ 5 / 12) hn_pos.le)
      exact_mod_cast (by linarith : (12 : ℝ) * k₁ ≤ 5 * n)
    have hdenom_ge : (n.choose k₁ : ℝ) ≤
        ((strongTypicalFinset n (Q.map Prod.fst) (muSeq n / 2)).card : ℝ) := by
      rw [← hcnt0_eq k₁]; refine Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ ?_)
      rw [htyp_iff hn1, show (cnt0 u : ℝ) = k₁ from by exact_mod_cast (Finset.mem_filter.mp hu).2,
        abs_sub_le_iff]
      have hle := Nat.floor_le (mul_nonneg hn_pos.le (by positivity : 0 ≤ 1 / 3 + muSeq n / 2))
      have hlt := Nat.lt_floor_add_one ((n : ℝ) * (1 / 3 + muSeq n / 2)); dsimp [k₁] at hle hlt ⊢
      exact ⟨sub_le_iff_le_add.mpr ((div_le_iff₀ hn_pos).mpr (by linarith)),
        sub_le_comm.mpr ((le_div_iff₀ hn_pos).mpr (by linarith))⟩
    have hnum_le : ((strongTypicalFinset n (Q.map Prod.fst) (muSeq n / 4)).card : ℝ) ≤
        6 * (n.choose k₀ : ℝ) := by
      have hsub : strongTypicalFinset n (Q.map Prod.fst) (muSeq n / 4) ⊆
          (Finset.range (k₀ + 1)).biUnion
            fun j ↦ Finset.univ.filter fun u : Fin n → Fin 2 ↦ cnt0 u = j :=
        fun u hu ↦ Finset.mem_biUnion.mpr ⟨cnt0 u, Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_floor <| ((div_le_iff₀ hn_pos).mp (by linarith
            [(abs_sub_le_iff.mp ((htyp_iff hn1 u).mp hu)).1])).trans_eq (mul_comm _ _))),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact (by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun j _ ↦ (hcnt0_eq j).le)) :
        ((strongTypicalFinset n (Q.map Prod.fst) (muSeq n / 4)).card : ℝ) ≤
          ∑ j ∈ Finset.range (k₀ + 1), (n.choose j : ℝ)).trans (hch_sum (by omega))
    have hchoose_pos : (0 : ℝ) < (n.choose k₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hstep_pow : (n.choose k₀ : ℝ) ≤ (5 / 6 : ℝ) ^ (k₁ - k₀) * (n.choose k₁ : ℝ) := by
      simpa [Nat.add_sub_cancel' hk₀_le_k₁] using
        hch_pow (n := n) (a := k₀) (m := k₁ - k₀) (by omega)
    exact ((div_le_div₀ (by positivity) hnum_le hchoose_pos hdenom_ge).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_pow (by norm_num))
        hchoose_pos.le)).trans_eq
      (by rw [← mul_assoc]; exact mul_div_cancel_right₀ _ hchoose_pos.ne')
  have hdiff_tendsto : Tendsto (fun n : ℕ ↦ ⌊(n : ℝ) * (1 / 3 + muSeq n / 2)⌋₊ -
      ⌊(n : ℝ) * (1 / 3 + muSeq n / 4)⌋₊) atTop atTop := Filter.tendsto_atTop.mpr fun b ↦ by
    filter_upwards [eventually_ge_atTop 1,
      hnμ_atTop.eventually (eventually_ge_atTop (4 * ((b : ℝ) + 1)))] with n hn1 hge
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h0 := Nat.floor_le (mul_nonneg hn_pos.le
      (by linarith [(muSeq_pos n).le] : 0 ≤ 1 / 3 + muSeq n / 4))
    have h1 := Nat.lt_floor_add_one ((n : ℝ) * (1 / 3 + muSeq n / 2))
    have hk : ⌊(n : ℝ) * (1 / 3 + muSeq n / 4)⌋₊ ≤ ⌊(n : ℝ) * (1 / 3 + muSeq n / 2)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith [muSeq_pos n]) hn_pos.le)
    have hle : (b : ℝ) ≤ (⌊(n : ℝ) * (1 / 3 + muSeq n / 2)⌋₊ : ℝ) -
        (⌊(n : ℝ) * (1 / 3 + muSeq n / 4)⌋₊ : ℝ) := by linarith
    rw [← Nat.cast_sub hk] at hle; exact_mod_cast hle
  exact ⟨Q, Q, bscQuarter, c, C, enc,
    fun _ ↦ by simp only [Q, PMF.ofFintype_apply]; split_ifs <;> norm_num,
    bscQuarter_not_zeroError, isZeroCostFn_indicator_fin2, hC, hcost, hprob_lim,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := (6 : ℝ))).mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hdiff_tendsto))
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hratio_le⟩

/-- **Erratum 4 counterexample (`thm:resources` proof, Sec. III L425)**: dividing `C_n` by
`min_{x ≠ 0} c(x)` fails the block cost constraint `blockCost c x ≤ C_n` when `c` is non-constant
on nonzero symbols. -/
theorem erratum_kprime_cost_min_counterexample :
    ∃ (c : Fin 3 → ℝ) (C : ℕ → ℝ) (x : Fin 16 → Fin 3),
      IsZeroCostFn c ∧ IsSublinearCostSeq C ∧
      (hammingNorm x : ℝ) ≤ C 16 / ((Finset.univ.erase (0 : Fin 3)).inf' ⟨1, by decide⟩ c) ∧
      C 16 < blockCost c x := by
  let c : Fin 3 → ℝ := fun a ↦ (a : ℝ); let C : ℕ → ℝ := fun n ↦ Real.sqrt n + 1
  let x : Fin 16 → Fin 3 := fun i ↦ if i.1 < 5 then 2 else 0
  have hmin : (Finset.univ.erase (0 : Fin 3)).inf' ⟨1, by decide⟩ c = 1 := le_antisymm
    ((Finset.inf'_le c (by decide : (1 : Fin 3) ∈ Finset.univ.erase 0)).trans_eq (by norm_num [c]))
    (Finset.le_inf' _ _ fun a ha ↦ by fin_cases a <;> [simp at ha; norm_num [c]; norm_num [c]])
  have hC16 : C 16 = 5 := by
    dsimp [C]; rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hflt : (Finset.univ.filter fun i : Fin 16 ↦ i.1 < 5).card = 5 := by decide
  have hnorm : hammingNorm x = 5 := by
    rw [hammingNorm, show (Finset.univ.filter fun i : Fin 16 ↦ x i ≠ 0) = Finset.univ.filter
      fun i : Fin 16 ↦ i.1 < 5 from by ext i; by_cases hi : i.1 < 5 <;> simp [x, hi], hflt]
  have hcost : blockCost c x = 10 := by
    rw [blockCost_def, show (∑ i : Fin 16, c (x i)) = ∑ _i ∈ Finset.univ.filter
      (fun i : Fin 16 ↦ i.1 < 5), (2 : ℝ) from by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp [x, c]; split_ifs <;> norm_num, Finset.sum_const, hflt]; norm_num
  refine ⟨c, C, x, (isZeroCostFn_def _).mpr ⟨fun a ↦ by fin_cases a <;> norm_num [c],
    fun a ↦ by fin_cases a <;> simp [c]⟩,
    by simpa [C] using isSublinearCostSeq_sqrt_add_one 1 zero_lt_one,
    by rw [hC16, hmin, hnorm]; norm_num, by rw [hC16, hcost]; norm_num⟩

/-- **Erratum 5 counterexample (`(eq:f2)` / `(eq:Delta_nlimit)`, App. E.1)**: when `Q` has full
support (`∀ uv, 0 < Q uv`) and `¬ HasZeroErrorInputPair Γ`, `P_U` need not have full support, so
`Pr_{P_U^n}[T_{μ/2}(Q_U)] = 0` for all `n ≥ 1` and `μ ∈ (0, 1)`, falsifying `(eq:f2)`. -/
theorem erratum_f2_zero_support_counterexample :
    ∃ (P Q : PMF (Fin 2 × Fin 2)) (Γ : DiscreteChannel (Fin 2) (Fin 2)),
      (∀ uv, 0 < Q uv) ∧ ¬ HasZeroErrorInputPair Γ ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {μ : ℝ}, μ ∈ Set.Ioo (0 : ℝ) 1 →
        ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin 2 ↦
            ∀ a : Fin 2, |((Finset.univ.filter fun i : Fin n ↦ u i = a).card : ℝ) / (n : ℝ) -
              (Q.map Prod.fst a).toReal| ≤ μ / 2),
          (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal = 0 := by
  let P : PMF (Fin 2 × Fin 2) := PMF.pure (0, 0); let Q := PMF.uniformFintype (Fin 2 × Fin 2)
  refine ⟨P, Q, bscQuarter, fun _ ↦ by simp [Q, PMF.uniformFintype_apply],
    bscQuarter_not_zeroError, fun {n} hn1 {μ} hμ ↦ ?_⟩
  have hQf : (Q.map Prod.fst 1).toReal = 1 / 2 := by
    rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two, ENNReal.toReal_add (Q.apply_ne_top _)
      (Q.apply_ne_top _)]; simp [Q, PMF.uniformFintype_apply]; norm_num
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have habs := (Finset.mem_filter.mp hu).2 1; rw [hQf] at habs
  have hpos : (0 : ℝ) < (Finset.univ.filter fun i : Fin n ↦ u i = 1).card := by
    have := (abs_sub_le_iff.mp habs).2; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    nlinarith [div_mul_cancel₀ ((Finset.univ.filter fun i : Fin n ↦ u i = 1).card : ℝ)
      hn_pos.ne', hμ.1, hμ.2]
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
  rw [show P.map Prod.fst = PMF.pure 0 by simp [P, PMF.pure_map], PMF.pi_apply,
    ENNReal.toReal_prod, Finset.prod_eq_zero (Finset.mem_univ i₀)]
  simp [(Finset.mem_filter.mp hi₀).2, PMF.pure_apply]

end Papers.arxiv_2601_07989

end
