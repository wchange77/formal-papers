/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Cacciola, Antonio Frangioni, Masoud
   Asgharian, Alireza Ghaffari, Vahid Partovi Nia, "On the Convergence of Stochastic Gradient
   Descent in Low-precision Number Formats", arXiv:2301.01651 (v1),
   https://arxiv.org/abs/2301.01651. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01651.Deterministic
public import Papers.arxiv_2301_01651.Stochastic

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Discrepancy Counterexamples and Intended-Domain Witnesses (`arXiv:2301.01651v1`)

Compiling counterexamples for the seven mathematical discrepancies identified in
`main.tex` (`arXiv:2301.01651v1`), together with concrete
intended-domain joint satisfiability witnesses on the Section 5.1 radial model
`f w = 3 * ‖w‖ ^ (1 / 5)` over `EuclideanSpace ℝ (Fin 40)` under standard Lean axioms:

1. **Corollary 3 (`main.tex:749-757`)**:
   `erratum1_coroptprob_counterexample` (`d = 2`, `R = 1 / 2`, `η = 1`, `B = 10`, `C = 11`).
2. **Corollary 1 (`main.tex:414-421, 1082-1093`)**:
   `erratum2_corollary1_counterexample` (`R = 1 / 2`, `S = 1`, `c = 10`) and
   `erratum2_corollary1_sqrt_neg_witness` (`R = 1 / 2`, `S = 1`, `c = 3 / 2`).
3. **Theorem 4.2 (`main.tex:440-447, 1104-1118`)**:
   `erratum3_theorem2_counterexample` (`d = 2`, `f w = ‖w‖`, `w₀ = (10, 0)`, `η = 1`, `K = 1`).
4. **Lemma 7.3 (`main.tex:1217-1222`)**:
   `erratum4_lemma2_counterexample` (reversed inner-product sign `⟨ĝ(w), w* - w⟩`).
5. **Section 3.2 rounding error bounds (`main.tex:380-383`)**:
   `erratum5_R_sq_counterexample`, `erratum5_S_sq_counterexample`, and
   `erratum5_S_sq_zero_w_counterexample`.
6. **Theorem 4.3 restart sequence (`main.tex:1193-1201`)**:
   `erratum6_theorem3_restart_counterexample` (nonexistence of `y_δ ∈ Ω` with
   `f(y_δ) = f^* + L δ^p`).
7. **Floating-point rounding range and sign (Eq. (2), `main.tex:354-358`)**:
   `erratum7_operror_subnormal_counterexample` (`bfloat16` subnormal product `3 * 2⁻¹³⁵` admits
   no relative-error `≤ 1 / 128` rounding in `FloatSystem 2 8 (-126) 127`) and
   `erratum7_operror_sign_counterexample` (unsigned `δ₀ ≤ β ^ (1 - t)` allows `δ₀ = -1`).
8. **Section 5.1 and floating-point joint domain witnesses (`main.tex:349-384, 633`)**:
   `section5_1_deterministic_witness` (`theorem1`, `theorem2_sharp`),
   `section5_1_stochastic_witness` (`theorem3_indep`), and
   `bfloat16_floatSystem_fpSgdStep_witness` (`FloatSystem 2 8 (-126) 127`,
   `exists_mem_floatSystem_isFloatRound`, `fpSgdStep_coord_isFloatRound`,
   `fpSgdStep_theorem1`, `fpSgdStep_theorem2_sharp`).

## Main declarations

* `Papers.arxiv_2301_01651.erratum1_coroptprob_counterexample`
* `Papers.arxiv_2301_01651.erratum2_corollary1_counterexample`,
  `Papers.arxiv_2301_01651.erratum2_corollary1_sqrt_neg_witness`
* `Papers.arxiv_2301_01651.erratum3_theorem2_counterexample`
* `Papers.arxiv_2301_01651.erratum4_lemma2_counterexample`
* `Papers.arxiv_2301_01651.erratum5_R_sq_counterexample`,
  `Papers.arxiv_2301_01651.erratum5_S_sq_counterexample`,
  `Papers.arxiv_2301_01651.erratum5_S_sq_zero_w_counterexample`
* `Papers.arxiv_2301_01651.erratum6_theorem3_restart_counterexample`
* `Papers.arxiv_2301_01651.erratum7_operror_subnormal_counterexample`,
  `Papers.arxiv_2301_01651.erratum7_operror_sign_counterexample`
* `Papers.arxiv_2301_01651.section5_1_deterministic_witness`,
  `Papers.arxiv_2301_01651.section5_1_stochastic_witness`,
  `Papers.arxiv_2301_01651.bfloat16_floatSystem_fpSgdStep_witness`

## Source correspondence

* Corollary 3 (`main.tex:749-757`): `erratum1_coroptprob_counterexample`.
* Corollary 1 (`main.tex:414-421`, `1082-1093`): `erratum2_corollary1_counterexample`,
  `erratum2_corollary1_sqrt_neg_witness`.
* Theorem 4.2 (`main.tex:440-447`, `1104-1118`): `erratum3_theorem2_counterexample`.
* Lemma 7.3 (`main.tex:1217-1222`): `erratum4_lemma2_counterexample`.
* Section 3.2 (`main.tex:380-383`): `erratum5_R_sq_counterexample`,
  `erratum5_S_sq_counterexample`, `erratum5_S_sq_zero_w_counterexample`.
* Proof of Theorem 4.3 (`main.tex:1193-1201`): `erratum6_theorem3_restart_counterexample`.
* Eq. (2) (`main.tex:354-358`): `erratum7_operror_subnormal_counterexample`,
  `erratum7_operror_sign_counterexample`.
* Section 3.2 & Section 5.1 (`main.tex:349-384, 633`): `section5_1_deterministic_witness`,
  `section5_1_stochastic_witness`, `bfloat16_floatSystem_fpSgdStep_witness`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal Topology

namespace Papers.arxiv_2301_01651

/-! ### Verified errata counterexamples -/

section Errata

/-- **Erratum 1 (Corollary 3, `main.tex:749-757`)**: in dimension `d = 2` with
`R = 1 / 2`, `η = 1`, `B = 10`, `C = 11` (all standing assumptions `2 ≤ d`, `‖g‖ = 1`, `0 < η`,
`0 < R < 1`, `0 < B < C` satisfied), `lemma1PaperBound` strictly exceeds `lemma1SharpBound` and
is therefore never attained by any feasible pair `(w, r)`. -/
theorem erratum1_coroptprob_counterexample :
    let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let η : ℝ := 1
    let R : ℝ := 1 / 2
    let B : ℝ := 10
    let C : ℝ := 11
    ‖g‖ = 1 ∧ 0 < η ∧ 0 < R ∧ R < 1 ∧ 0 < B ∧ B < C ∧
      ¬ ∃ w r : EuclideanSpace ℝ (Fin 2),
        IsQuadObjFeasible g R C B w r ∧ quadObj η g w r = lemma1PaperBound η R C B := by
  intro g η R B C
  have hg : ‖g‖ = 1 := by simp only [g, PiLp.norm_single, norm_one]
  refine ⟨hg, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [exists_feasible_quadObj_eq_paper_iff
    (by simp only [finrank_euclideanSpace_fin, le_refl]) hg (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), not_le, lemma1SharpBound_def]
  have hrad : η ^ 2 + C ^ 2 - 2 * η * B = 102 := by norm_num [η, C, B]
  have hsqrt : Real.sqrt 102 < 18 := by
    calc Real.sqrt 102 < Real.sqrt (18 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 18 := Real.sqrt_sq (by norm_num)
  rw [hrad]
  dsimp only [η, R, B, C]
  norm_num only
  linarith

/-- **Erratum 2 (Corollary 1, `main.tex:414-421, 1082-1093`)**: at `R = 1 / 2`, `S = 1`,
`c = 10` (`0 < R < 1` and `0 < S < c`), the repaired candidate `η₂* = stepSize2Sharp R S c` yields a
strictly smaller `gammaBound` than every point in the paper's set
`{stepSize1 R S, stepSize2Paper R S c, stepSize3 R S c}`. -/
theorem erratum2_corollary1_counterexample :
    let R : ℝ := 1 / 2
    let S : ℝ := 1
    let c : ℝ := 10
    0 < R ∧ R < 1 ∧ 0 < S ∧ S < c ∧
      ∀ η ∈ ({stepSize1 R S, stepSize2Paper R S c, stepSize3 R S c} : Set ℝ),
        0 < η ∧ gammaBound R S (stepSize2Sharp R S c) c < gammaBound R S η c := by
  intro R S c
  have hη₁ : 0 < stepSize1 R S := stepSize1_pos R (by norm_num [S])
  have hη₂p : 0 < stepSize2Paper R S c := by
    rw [stepSize2Paper_def, Real.sqrt_pos]; norm_num [R, S, c]
  have hη₃ : 0 < stepSize3 R S c := stepSize3_pos (by norm_num [R]) (by norm_num [S, c])
  have hη₂s : 0 < stepSize2Sharp R S c :=
    stepSize2Sharp_pos (by norm_num [R]) (by norm_num [S]) (by norm_num [S, c])
  have hright_min : ∀ η : ℝ, 0 < η → η ≠ stepSize2Sharp R S c →
      gammaBound R S (stepSize2Sharp R S c) c < gammaBound R S η c := by
    intro η hη hne
    have hle3 : stepSize2Sharp R S c ≤ stepSize3 R S c := by
      rw [stepSize2Sharp_def, stepSize3_def]
      calc Real.sqrt (S * (2 * c - S) / (1 - R ^ 2))
          ≤ Real.sqrt (18 ^ 2) := Real.sqrt_le_sqrt (by norm_num [R, S, c])
        _ = (c - S) / R := by rw [Real.sqrt_sq (by norm_num)]; norm_num [R, S, c]
    have hgl : gammaBound R S (stepSize2Sharp R S c) c =
        (stepSize2Sharp R S c / 2) * (1 - (R + S / stepSize2Sharp R S c) ^ 2) +
          c * (R + S / stepSize2Sharp R S c) := by
      rw [gammaBound_def, max_eq_right_iff]
      rw [stepSize3_def, le_div_iff₀ (by norm_num [R] : (0 : ℝ) < R)] at hle3
      have hsub : (stepSize2Sharp R S c / 2) * (1 + (R + S / stepSize2Sharp R S c) ^ 2) -
          ((stepSize2Sharp R S c / 2) * (1 - (R + S / stepSize2Sharp R S c) ^ 2) +
            c * (R + S / stepSize2Sharp R S c)) =
          (R + S / stepSize2Sharp R S c) * (R * stepSize2Sharp R S c - (c - S)) := by
        field_simp [hη₂s.ne']; ring
      have hnp : (R + S / stepSize2Sharp R S c) * (R * stepSize2Sharp R S c - (c - S)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    have hdiff : ((η / 2) * (1 - (R + S / η) ^ 2) + c * (R + S / η)) -
        ((stepSize2Sharp R S c / 2) * (1 - (R + S / stepSize2Sharp R S c) ^ 2) +
          c * (R + S / stepSize2Sharp R S c)) =
        ((1 - R ^ 2) / (2 * η)) * (η - stepSize2Sharp R S c) ^ 2 := by
      have hsq : (stepSize2Sharp R S c) ^ 2 = S * (2 * c - S) / (1 - R ^ 2) := by
        rw [stepSize2Sharp_def, Real.sq_sqrt (by norm_num [R, S, c])]
      have h1R : 1 - R ^ 2 ≠ 0 := by norm_num [R]
      rw [gammaBound_right_eq hη.ne', gammaBound_right_eq hη₂s.ne']
      have hS2 : S * (2 * c - S) = (1 - R ^ 2) * (stepSize2Sharp R S c) ^ 2 := by
        rw [hsq]; field_simp [h1R]
      rw [hS2]; field_simp [hη.ne', hη₂s.ne']; ring
    have hpos : 0 < ((1 - R ^ 2) / (2 * η)) * (η - stepSize2Sharp R S c) ^ 2 := by
      have h1R : 0 < 1 - R ^ 2 := by norm_num [R]
      exact mul_pos (div_pos h1R (by positivity)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hlt : gammaBound R S (stepSize2Sharp R S c) c <
        (η / 2) * (1 - (R + S / η) ^ 2) + c * (R + S / η) := by linarith
    exact hlt.trans_le (gammaBound_ge_right R S η c)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro η (rfl | rfl | rfl)
  · refine ⟨hη₁, hright_min _ hη₁ fun heq ↦ ?_⟩
    have hsq := congrArg (· ^ 2) heq
    rw [stepSize1_def, div_pow, Real.sq_sqrt (by norm_num [R]),
      stepSize2Sharp_def, Real.sq_sqrt (by norm_num [R, S, c])] at hsq
    norm_num [R, S, c] at hsq
  · refine ⟨hη₂p, hright_min _ hη₂p fun heq ↦ ?_⟩
    have hsq := congrArg (· ^ 2) heq
    rw [stepSize2Paper_def, Real.sq_sqrt (by norm_num [R, S, c]),
      stepSize2Sharp_def, Real.sq_sqrt (by norm_num [R, S, c])] at hsq
    norm_num [R, S, c] at hsq
  · refine ⟨hη₃, hright_min _ hη₃ fun heq ↦ ?_⟩
    have hsq := congrArg (· ^ 2) heq
    rw [stepSize3_def, stepSize2Sharp_def, Real.sq_sqrt (by norm_num [R, S, c])] at hsq
    norm_num [R, S, c] at hsq

/-- **Erratum 2 boundary case (`main.tex:417`)**: when `S < c < 2 * S` (e.g., `R = 1 / 2`, `S = 1`,
`c = 3 / 2`), the paper's `stepSize2Paper R S c` evaluates to `0` (radicand `< 0`) rather than a
positive step size, whereas `stepSize2Sharp R S c` remains strictly positive. -/
theorem erratum2_corollary1_sqrt_neg_witness :
    let R : ℝ := 1 / 2
    let S : ℝ := 1
    let c : ℝ := 3 / 2
    0 < R ∧ R < 1 ∧ 0 < S ∧ S < c ∧
      stepSize2Paper R S c = 0 ∧ 0 < stepSize2Sharp R S c := by
  intro R S c
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    stepSize2Sharp_pos (by norm_num [R]) (by norm_num [S]) (by norm_num [S, c])⟩
  rw [stepSize2Paper_def, Real.sqrt_eq_zero_of_nonpos]
  norm_num [R, S, c]

/-- **Erratum 3 (Theorem 4.2, `main.tex:440-447, 1104-1118`)**: on `EuclideanSpace ℝ (Fin 2)`
with `f w = ‖w‖` (`p = 1`, `L = 1`), `w₀ = (10, 0)`, `η = 1`, `K = 1`, `R = 1 / 100`, `S = 0`, all
hypotheses of Theorem 2 hold while the stated bound with `c₀ / (2 * η * K)` fails
(`10 > 5.59995`). -/
theorem erratum3_theorem2_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w‖
    let wStar : EuclideanSpace ℝ (Fin 2) := 0
    let w0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 10
    let K : ℕ := 1
    let η : ℝ := 1
    let R : ℝ := 1 / 100
    let S : ℝ := 0
    ∃ (w g r s : ℕ → EuclideanSpace ℝ (Fin 2)),
      w 0 = w0 ∧
      QuasiconvexOn ℝ Set.univ f ∧
      Optimization.HasHolderGrowth f Set.univ 1 1 ∧
      wStar ∈ Optimization.argminOn Set.univ f ∧
      0 < K ∧ 0 < η ∧ R < 1 ∧ 0 ≤ S ∧
      (∀ k : ℕ, w (k + 1) = w k - η • ((‖g k‖⁻¹) • g k + r k) + s k) ∧
      (∀ k : ℕ, g k ∈ Optimization.quasiSubdiff f (w k)) ∧
      (∀ k : ℕ, g k ≠ 0) ∧ (∀ k : ℕ, ‖r k‖ < R) ∧ (∀ k : ℕ, ‖s k‖ ≤ S) ∧
      ¬ ∃ k < K, f (w k) ≤
        sInf (f '' Set.univ) + 1 * (gammaBound R S η ‖w 0 - wStar‖ +
          ‖w 0 - wStar‖ / (2 * η * K)) ^ (1 : ℝ) := by
  intro f wStar w0 K η R S
  let err3Grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦
    @ite _ (u = 0) (Classical.propDecidable _) (EuclideanSpace.single 0 1) ((‖u‖⁻¹) • u)
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Nat.rec w0 (fun _ cur ↦
      let gk := err3Grad cur
      cur - η • ((‖gk‖⁻¹) • gk + (0 : EuclideanSpace ℝ (Fin 2))) +
        (0 : EuclideanSpace ℝ (Fin 2))) k
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ err3Grad (w k)
  let r : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hqc : QuasiconvexOn ℝ Set.univ f := by
    simpa only [f, Real.rpow_one, one_mul] using
      Optimization.quasiconvexOn_const_mul_norm_rpow (H := EuclideanSpace ℝ (Fin 2))
        zero_le_one zero_le_one
  have hhg : Optimization.HasHolderGrowth f Set.univ 1 1 := by
    simpa only [f, Real.rpow_one, one_mul] using
      Optimization.hasHolderGrowth_const_mul_norm_rpow (H := EuclideanSpace ℝ (Fin 2))
        (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) zero_lt_one zero_lt_one
  have hwStar : wStar ∈ Optimization.argminOn Set.univ f :=
    ⟨Set.mem_univ _, fun y _ ↦ by simp only [f, wStar, norm_zero]; exact norm_nonneg y⟩
  have hg_mem : ∀ k : ℕ, g k ∈ Optimization.quasiSubdiff f (w k) := fun k ↦ by
    dsimp only [g, err3Grad]
    split_ifs with hk
    · rw [hk, Optimization.mem_quasiSubdiff_iff]
      intro w' hw'
      simp only [f, norm_zero] at hw'
      exact absurd hw' (not_lt.mpr (norm_nonneg w'))
    · have hinv := Optimization.inv_norm_smul_mem_quasiSubdiff_norm_rpow
        (H := EuclideanSpace ℝ (Fin 2)) zero_lt_one zero_lt_one (w k)
      simpa only [f, one_mul, Real.rpow_one] using hinv
  have hg_ne : ∀ k : ℕ, g k ≠ 0 := fun k ↦ by
    dsimp only [g, err3Grad]
    split_ifs with hk
    · rw [ne_eq, ← norm_eq_zero, PiLp.norm_single, norm_one]; exact one_ne_zero
    · exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hk)) hk
  have hinf : sInf (f '' Set.univ) = 0 := by
    rw [Optimization.sInf_image_eq_of_mem_argminOn hwStar]
    simp [f, wStar]
  have hw0n : ‖w 0 - wStar‖ = 10 := by
    change ‖w0 - 0‖ = 10
    simp only [sub_zero, w0, PiLp.norm_single, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
  refine ⟨w, g, r, s, rfl, hqc, hhg, hwStar, by norm_num, by norm_num, by norm_num, le_rfl,
    fun _ ↦ rfl, hg_mem, hg_ne, fun _ ↦ by norm_num [r, R], fun _ ↦ by norm_num [s, S], ?_⟩
  rintro ⟨k, hk, hle⟩
  have hk0 : k = 0 := Nat.lt_one_iff.mp hk
  subst hk0
  rw [hinf, hw0n, zero_add, one_mul, Real.rpow_one] at hle
  have hfw0 : f (w 0) = 10 := by simpa only [f, wStar, sub_zero] using hw0n
  have hgb : gammaBound R S η 10 = 59995 / 100000 := by
    rw [gammaBound_def]
    norm_num [R, S, η]
  rw [hfw0, hgb] at hle
  norm_num [η, K] at hle

/-- **Erratum 4 (Lemma 7.3, `main.tex:1217-1222`)**: the inner-product order stated in
`main.tex:1220` (`⟨ĝ(w), w* - w⟩`) is negated relative to Hu–Yu–Li Lemma 2.4 (`⟨ĝ(w), w - w*⟩`),
and fails strictly on `f w = ‖w‖` at `w = (1, 0)` with `ĝ(w) = (1, 0)`. -/
theorem erratum4_lemma2_counterexample :
    let m : MeasurableSpace Unit := ⊤
    let P : Measure Unit := Measure.dirac ()
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    let wStar : EuclideanSpace ℝ (Fin 2) := 0
    let w : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    let g : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    IsProbabilityMeasure P ∧
      QuasiconvexOn ℝ Set.univ f ∧
      Optimization.HasHolderGrowth f Set.univ 1 1 ∧
      wStar ∈ Optimization.argminOn Set.univ f ∧
      (∀ ω, w ω ∉ Optimization.argminOn Set.univ f) ∧
      Optimization.IsUnitNoisyQuasiSubgrad P f w g ∧
      ¬ ((fun ω ↦ ((f (w ω) - sInf (f '' Set.univ)) / 1) ^ (1 / (1 : ℝ))) ≤ᵐ[P]
        P[fun ω ↦ ⟪g ω, wStar - w ω⟫_ℝ | m]) := by
  intro m P f wStar w g
  have hP : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hqc : QuasiconvexOn ℝ Set.univ f := by
    simpa only [f, Real.rpow_one, one_mul] using
      Optimization.quasiconvexOn_const_mul_norm_rpow (H := EuclideanSpace ℝ (Fin 2))
        zero_le_one zero_le_one
  have hhg : Optimization.HasHolderGrowth f Set.univ 1 1 := by
    simpa only [f, Real.rpow_one, one_mul] using
      Optimization.hasHolderGrowth_const_mul_norm_rpow (H := EuclideanSpace ℝ (Fin 2))
        (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) zero_lt_one zero_lt_one
  have hwStar : wStar ∈ Optimization.argminOn Set.univ f :=
    ⟨Set.mem_univ _, fun y _ ↦ by simp only [f, wStar, norm_zero]; exact norm_nonneg y⟩
  have hnotmin : ∀ ω, w ω ∉ Optimization.argminOn Set.univ f := fun ω hmem ↦ by
    cases ω
    have hle : f (w ()) ≤ f 0 := hmem.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
    have hw1 : f (w ()) = 1 := by simp [f, w, PiLp.norm_single]
    have h0 : f 0 = 0 := by simp [f]
    linarith
  have hqsg : Optimization.IsUnitNoisyQuasiSubgrad P f w g := by
    rw [Optimization.isUnitNoisyQuasiSubgrad_iff_ae_mem_quasiSubdiff]
    refine ae_of_all _ fun _ ↦ ⟨by simp [g, PiLp.norm_single], ?_⟩
    simpa only [f, g, w, one_mul, Real.rpow_one, PiLp.norm_single, norm_one, inv_one, one_smul]
      using Optimization.inv_norm_smul_mem_quasiSubdiff_norm_rpow
        (H := EuclideanSpace ℝ (Fin 2)) zero_lt_one zero_lt_one (EuclideanSpace.single 0 1)
  have hinf : sInf (f '' Set.univ) = 0 := by
    rw [Optimization.sInf_image_eq_of_mem_argminOn hwStar]; simp [f, wStar]
  refine ⟨hP, hqc, hhg, hwStar, hnotmin, hqsg, ?_⟩
  intro hle
  have hce : P[fun ω ↦ ⟪g ω, wStar - w ω⟫_ℝ | m] = fun _ ↦ -1 := by
    have hconst : (fun ω ↦ ⟪g ω, wStar - w ω⟫_ℝ) = fun _ ↦ (-1 : ℝ) := by
      ext _
      have he1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        simp [PiLp.norm_single]
      change ⟪EuclideanSpace.single 0 (1 : ℝ), 0 - EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = -1
      rw [zero_sub, inner_neg_right, real_inner_self_eq_norm_sq, he1, one_pow]
    rw [hconst, condExp_const le_rfl (-1 : ℝ)]
  rw [hce] at hle
  obtain ⟨u, hu⟩ := hle.exists
  dsimp only at hu
  have hfw : f (w u) = 1 := by simp [f, w, PiLp.norm_single]
  rw [hfw, hinf] at hu
  norm_num at hu

/-- **Erratum 5 (`R²` vs `‖r‖`, `main.tex:380-383`)**: the Section 3.2 claim `R² ≤ c δ₀ ‖g‖` fails
even at `d = 2`, `c = 1`, `δ₀ = 1 / 2`, `g = (10, 0)`, `δ₁ = (1 / 2, 0)` where
`‖hadamardMul g δ₁‖ ^ 2 = 25 > 5 = c * δ₀ * ‖g‖`. -/
theorem erratum5_R_sq_counterexample :
    let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 10
    let δ₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
    let c : ℝ := 1
    let δ₀ : ℝ := 1 / 2
    (∀ i : Fin 2, |δ₁ i| ≤ c * δ₀) ∧
      c * δ₀ * ‖g‖ < ‖hadamardMul g δ₁‖ ^ 2 := by
  intro g δ₁ c δ₀
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [δ₁, c, δ₀]
  · have hhad : hadamardMul g δ₁ = EuclideanSpace.single 0 5 := by
      ext i
      fin_cases i
      · simp [hadamardMul_apply, g, δ₁]; norm_num
      · simp [hadamardMul_apply, g, δ₁]
    have hgn : ‖g‖ = 10 := by
      simp [g, PiLp.norm_single]
    have hrn : ‖hadamardMul g δ₁‖ = 5 := by
      simp [hhad, PiLp.norm_single]
    rw [hgn, hrn]
    norm_num [c, δ₀]

/-- **Erratum 5 (`S²` vs `‖s‖`, `main.tex:380-383`)**: the Section 3.2 claim `S² ≤ δ₀ ‖w‖` fails
at `d = 2`, `δ₀ = 1 / 2`, `w = (10, 0)`, `g = (1, 0)`, `r = 0`, `η = 1`, `δ₂ = (1 / 2, 0)` where
`‖s‖ ^ 2 = 81 / 4 > 5 = δ₀ * ‖w‖`. -/
theorem erratum5_S_sq_counterexample :
    let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 10
    let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let r : EuclideanSpace ℝ (Fin 2) := 0
    let δ₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
    let η : ℝ := 1
    let δ₀ : ℝ := 1 / 2
    let s : EuclideanSpace ℝ (Fin 2) := hadamardMul (w - η • (g + r)) δ₂
    (∀ i : Fin 2, |δ₂ i| ≤ δ₀) ∧ δ₀ * ‖w‖ < ‖s‖ ^ 2 := by
  intro w g r δ₂ η δ₀ s
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [δ₂, δ₀]
  · have hs : s = EuclideanSpace.single 0 (9 / 2) := by
      ext i
      fin_cases i
      · simp [s, hadamardMul_apply, w, g, r, δ₂, η]; norm_num
      · simp [s, hadamardMul_apply, w, g, r, δ₂, η]
    have hwn : ‖w‖ = 10 := by simp [w, PiLp.norm_single]
    have hsn : ‖s‖ = 9 / 2 := by
      rw [hs, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    rw [hwn, hsn]
    norm_num [δ₀]

/-- **Erratum 5 (`w = 0` iterate mismatch, `main.tex:380-383`)**: at `w = 0`, `δ₀ * ‖w‖ = 0` while
`‖hadamardMul (w - η • (g + r)) δ₂‖ ^ 2 = 25 > 0`. -/
theorem erratum5_S_sq_zero_w_counterexample :
    let w : EuclideanSpace ℝ (Fin 2) := 0
    let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 10
    let r : EuclideanSpace ℝ (Fin 2) := 0
    let δ₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
    let η : ℝ := 1
    let δ₀ : ℝ := 1 / 2
    let s : EuclideanSpace ℝ (Fin 2) := hadamardMul (w - η • (g + r)) δ₂
    (∀ i : Fin 2, |δ₂ i| ≤ δ₀) ∧ δ₀ * ‖w‖ < ‖s‖ ^ 2 := by
  intro w g r δ₂ η δ₀ s
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [δ₂, δ₀]
  · have hs : s = EuclideanSpace.single 0 (-5) := by
      ext i
      fin_cases i
      · simp [s, hadamardMul_apply, w, g, r, δ₂, η]; norm_num
      · simp [s, hadamardMul_apply, w, g, r, δ₂, η]
    have hsn : ‖s‖ = 5 := by simp [hs, PiLp.norm_single]
    rw [hsn]
    simp [w, δ₀]

/-- **Erratum 6 (`main.tex:1193-1201`)**: in the proof of Theorem 3, the auxiliary restarted
sequence `\tilde{w}_{k+1}` assumes existence of `y_δ ∈ Ω` satisfying `f(y_δ) = f^* + L δ^p`.
Even on `EuclideanSpace ℝ (Fin 2)` with `f w = ‖w‖` (continuous, quasiconvex, Hölder growth
`(1, 1)`) and `Ω = Metric.closedBall 0 1` (compact, convex), for `δ = 2` no point `y ∈ Ω` attains
`sInf (f '' Ω) + 1 * δ ^ 1 = 2`. -/
theorem erratum6_theorem3_restart_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w‖
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let δ : ℝ := 2
    Continuous f ∧
      QuasiconvexOn ℝ Set.univ f ∧
      IsClosed Ω ∧
      Convex ℝ Ω ∧
      Optimization.HasHolderGrowth f Ω 1 1 ∧
      0 < δ ∧
      ¬ ∃ y ∈ Ω, f y = sInf (f '' Ω) + 1 * δ ^ (1 : ℝ) := by
  intro f Ω δ
  have hqc : QuasiconvexOn ℝ Set.univ f := by
    simpa only [f, Real.rpow_one, one_mul] using
      Optimization.quasiconvexOn_const_mul_norm_rpow (H := EuclideanSpace ℝ (Fin 2))
        zero_le_one zero_le_one
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := Metric.mem_closedBall_self zero_le_one
  have hhg : Optimization.HasHolderGrowth f Ω 1 1 := by
    simpa only [f, Real.rpow_one, one_mul] using
      Optimization.hasHolderGrowth_const_mul_norm_rpow (H := EuclideanSpace ℝ (Fin 2))
        h0 zero_lt_one zero_lt_one
  have hwStar : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.argminOn Ω f :=
    ⟨h0, fun y _ ↦ by simp only [f, norm_zero]; exact norm_nonneg y⟩
  have hinf : sInf (f '' Ω) = 0 := by
    rw [Optimization.sInf_image_eq_of_mem_argminOn hwStar]
    simp [f]
  refine ⟨continuous_norm, hqc, Metric.isClosed_closedBall, convex_closedBall 0 1, hhg,
    by norm_num, ?_⟩
  rintro ⟨y, hyΩ, hyEq⟩
  have hyn : ‖y‖ ≤ 1 := by simpa only [Ω, Metric.mem_closedBall, dist_zero_right] using hyΩ
  rw [hinf] at hyEq
  dsimp only [f, δ] at hyEq
  norm_num at hyEq
  linarith

/-- **Erratum 7 (subnormal lower bound in Eq. (2), `main.tex:354-358`)**: in `bfloat16`
(`β = 2`, `t = 8`, `eMin = -126`, `eMax = 127`), the representable factors `a = 48 * 2⁻¹³⁴` and
`b = 2⁻⁵` have product `x = a * b = 3 * 2⁻¹³⁵` in `[β ^ (eMin - t), β ^ eMax * (1 - β ^ (-t))]`,
yet no `y ∈ FloatSystem 2 8 (-126) 127` satisfies
`FloatingPoint.IsFloatRound (floatUnitRoundoff 2 8) x y` because grid spacing in `FloatSystem` is
`2⁻¹³⁴ > (3 / 128) * 2⁻¹³⁵`. -/
theorem erratum7_operror_subnormal_counterexample :
    let β : ℕ := 2
    let t : ℕ := 8
    let eMin : ℤ := -126
    let eMax : ℤ := 127
    let a : ℝ := 48 * (2 : ℝ) ^ (-134 : ℤ)
    let b : ℝ := (2 : ℝ) ^ (-5 : ℤ)
    let x : ℝ := a * b
    a ∈ FloatSystem β t eMin eMax ∧
      b ∈ FloatSystem β t eMin eMax ∧
      (2 : ℝ) ^ (eMin - (t : ℤ)) ≤ x ∧
      x ≤ (2 : ℝ) ^ eMax * (1 - (2 : ℝ) ^ (-(t : ℤ))) ∧
      ¬ ∃ y ∈ FloatSystem β t eMin eMax,
        FloatingPoint.IsFloatRound (floatUnitRoundoff β t) x y := by
  intro β t eMin eMax a b x
  have ha_mem : a ∈ FloatSystem β t eMin eMax := by
    refine mem_floatSystem_iff.mpr ⟨true, 48, -126, by norm_num, ?_, le_rfl, ?_, ?_⟩
    · dsimp only [β, t]; norm_num
    · dsimp only [eMin, eMax]; norm_num
    · dsimp only [a, β, t]; norm_num
  have hb_mem : b ∈ FloatSystem β t eMin eMax := by
    refine mem_floatSystem_iff.mpr ⟨true, 1, 3, by norm_num, ?_, ?_, ?_, ?_⟩
    · dsimp only [β, t]; norm_num
    · dsimp only [eMin]; norm_num
    · dsimp only [eMax]; norm_num
    · dsimp only [b, β, t]; norm_num
  have hx_eq : x = 3 * (2 : ℝ) ^ (-135 : ℤ) := by
    dsimp only [x, a, b]
    have h48 : (48 : ℝ) = 3 * (2 : ℝ) ^ (4 : ℤ) := by norm_num
    rw [h48, mul_assoc, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-135 : ℤ) := by positivity
  have hx_lo : (2 : ℝ) ^ (eMin - (t : ℤ)) ≤ x := by
    have hexp : eMin - (t : ℤ) = 1 + (-135 : ℤ) := by norm_num [eMin, t]
    rw [hx_eq, hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    linarith
  have hx_hi : x ≤ (2 : ℝ) ^ eMax * (1 - (2 : ℝ) ^ (-(t : ℤ))) := by
    dsimp only [eMax, t]
    rw [hx_eq]
    have hx_lt1 : 3 * (2 : ℝ) ^ (-135 : ℤ) ≤ 1 := by norm_num
    have htop : (1 : ℝ) ≤ (2 : ℝ) ^ (127 : ℤ) * (1 - (2 : ℝ) ^ (-(8 : ℤ))) := by norm_num
    exact hx_lt1.trans htop
  refine ⟨ha_mem, hb_mem, hx_lo, hx_hi, ?_⟩
  rintro ⟨y, hy_mem, hy_round⟩
  rcases mem_floatSystem_iff.mp hy_mem with ⟨s, m, e, _, _, heMin, _, rfl⟩
  have heMin' : (-126 : ℤ) ≤ e := heMin
  have hpow_eq : (β : ℝ) ^ (e - (t : ℤ)) =
      2 * ((2 : ℤ) ^ (e + 126).toNat : ℝ) * (2 : ℝ) ^ (-135 : ℤ) := by
    have hβ2 : (β : ℝ) = 2 := by norm_num [β]
    have ht8 : (t : ℤ) = 8 := by norm_num [t]
    have he_exp : e - 8 = (1 + ((e + 126).toNat : ℤ)) + (-135 : ℤ) := by omega
    rw [hβ2, ht8, he_exp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    push_cast
    ring
  let k : ℤ := (if s then (1 : ℤ) else -1) * m * (2 : ℤ) ^ (e + 126).toNat
  have hy_eq : (if s then (1 : ℝ) else -1) * (m : ℝ) * (β : ℝ) ^ (e - (t : ℤ)) =
      ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-135 : ℤ) := by
    rw [hpow_eq]
    have hs_cast : ((if s then (1 : ℤ) else -1 : ℤ) : ℝ) = if s then (1 : ℝ) else -1 := by
      cases s <;> norm_num
    simp only [k, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hs_cast]
    ring
  have hk_odd : (1 : ℝ) ≤ |((2 * k - 3 : ℤ) : ℝ)| := by
    have hle_or_ge : (2 * k - 3 : ℤ) ≤ -1 ∨ 1 ≤ (2 * k - 3 : ℤ) := by omega
    rcases hle_or_ge with hneg | hpos
    · have hreal : ((2 * k - 3 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hneg
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hreal : (1 : ℝ) ≤ ((2 * k - 3 : ℤ) : ℝ) := by exact_mod_cast hpos
      rw [abs_of_nonneg (by linarith)]
      exact hreal
  have hdiff_ge : (2 : ℝ) ^ (-135 : ℤ) ≤
      |(if s then (1 : ℝ) else -1) * (m : ℝ) * (β : ℝ) ^ (e - (t : ℤ)) - x| := by
    rw [hy_eq, hx_eq]
    have hsub : ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-135 : ℤ) - 3 * (2 : ℝ) ^ (-135 : ℤ) =
        ((2 * k - 3 : ℤ) : ℝ) * (2 : ℝ) ^ (-135 : ℤ) := by
      push_cast; ring
    rw [hsub, abs_mul, abs_of_pos h2_pos]
    nlinarith
  have hround_le : |(if s then (1 : ℝ) else -1) * (m : ℝ) * (β : ℝ) ^ (e - (t : ℤ)) - x| ≤
      floatUnitRoundoff β t * |x| := by
    rcases (FloatingPoint.isFloatRound_iff (floatUnitRoundoff β t) x _).mp hy_round with
      ⟨δ, hδ, heq⟩
    have hsub : (if s then (1 : ℝ) else -1) * (m : ℝ) * (β : ℝ) ^ (e - (t : ℤ)) - x = δ * x := by
      rw [heq]; ring
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right hδ (abs_nonneg x)
  have hupper : floatUnitRoundoff β t * |x| < (2 : ℝ) ^ (-135 : ℤ) := by
    have hu : floatUnitRoundoff β t = 1 / 128 := by
      dsimp only [β, t]
      rw [floatUnitRoundoff_def]
      norm_num
    have hx_abs : |x| = 3 * (2 : ℝ) ^ (-135 : ℤ) := by
      rw [hx_eq, abs_of_pos (mul_pos (by norm_num) h2_pos)]
    rw [hu, hx_abs]
    linarith
  linarith

/-- **Erratum 7 (unsigned error bound in Eq. (2), `main.tex:358`)**: for `bfloat16`
(`β = 2`, `t = 8`, `eMin = -126`, `eMax = 127`), taking `x = 1`, `y = 0`, and `δ₀ = -1` satisfies
`x, y ∈ FloatSystem β t eMin eMax`, normal-range membership `(2 : ℝ) ^ (eMin - 1) ≤ x`,
`y = x * (1 + δ₀)`, and the paper's unsigned bound `δ₀ ≤ floatUnitRoundoff β t`, while violating
`FloatingPoint.IsFloatRound (floatUnitRoundoff β t) x y` since `|δ₀| = 1 > 1 / 128`. -/
theorem erratum7_operror_sign_counterexample :
    let β : ℕ := 2
    let t : ℕ := 8
    let eMin : ℤ := -126
    let eMax : ℤ := 127
    let x : ℝ := 1
    let y : ℝ := 0
    let δ₀ : ℝ := -1
    x ∈ FloatSystem β t eMin eMax ∧
      y ∈ FloatSystem β t eMin eMax ∧
      (2 : ℝ) ^ (eMin - 1) ≤ x ∧
      x ≤ (2 : ℝ) ^ eMax * (1 - (2 : ℝ) ^ (-(t : ℤ))) ∧
      y = x * (1 + δ₀) ∧
      δ₀ ≤ floatUnitRoundoff β t ∧
      ¬ FloatingPoint.IsFloatRound (floatUnitRoundoff β t) x y := by
  intro β t eMin eMax x y δ₀
  have hx_mem : x ∈ FloatSystem β t eMin eMax := by
    refine mem_floatSystem_iff.mpr ⟨true, 1, 8, by norm_num, ?_, ?_, ?_, ?_⟩
    · dsimp only [β, t]; norm_num
    · dsimp only [eMin]; norm_num
    · dsimp only [eMax]; norm_num
    · dsimp only [x, β, t]; norm_num
  have hy_mem : y ∈ FloatSystem β t eMin eMax :=
    zero_mem_floatSystem (by norm_num [β]) (by norm_num [eMin, eMax])
  have hu : floatUnitRoundoff β t = 1 / 128 := by
    dsimp only [β, t]
    rw [floatUnitRoundoff_def]
    norm_num
  refine ⟨hx_mem, hy_mem, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [x, eMin]; norm_num
  · dsimp only [x, eMax, t]; norm_num
  · dsimp only [x, y, δ₀]; norm_num
  · rw [hu]; dsimp only [δ₀]; norm_num
  · rw [FloatingPoint.isFloatRound_iff, hu]
    rintro ⟨δ, hδ, heq⟩
    dsimp only [x, y] at heq
    have hδ1 : δ = -1 := by linarith
    subst hδ1
    norm_num at hδ

end Errata

/-! ### Joint intended-domain non-vacuity witnesses (Section 5.1) -/

section DomainWitnesses

private noncomputable def sec51Coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance instIsProbabilityMeasureSec51Coin : IsProbabilityMeasure sec51Coin := by
  constructor
  simp only [sec51Coin, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma integral_sec51Coin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ x : Bool, f x ∂sec51Coin = (1 / 2 : ℝ) • (f false + f true) := by
  rw [sec51Coin, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private noncomputable def sec51RadObj (w : EuclideanSpace ℝ (Fin 40)) : ℝ :=
  3 * ‖w‖ ^ (1 / 5 : ℝ)

private noncomputable def sec51UnitDir : EuclideanSpace ℝ (Fin 40) :=
  EuclideanSpace.single 0 1

private noncomputable def sec51Ball : Set (EuclideanSpace ℝ (Fin 40)) :=
  Metric.closedBall 0 1

private noncomputable def sec51QuasiGrad (u : EuclideanSpace ℝ (Fin 40)) :
    EuclideanSpace ℝ (Fin 40) :=
  by classical exact if u = 0 then sec51UnitDir else (‖u‖⁻¹) • u

private lemma sec51UnitDir_norm : ‖sec51UnitDir‖ = 1 := by
  simp [sec51UnitDir, PiLp.norm_single]

private lemma sec51UnitDir_ne_zero : sec51UnitDir ≠ 0 := fun h ↦ by
  have hn := sec51UnitDir_norm
  simp [h] at hn

private lemma sec51QuasiGrad_mem (u : EuclideanSpace ℝ (Fin 40)) :
    sec51QuasiGrad u ∈ Optimization.quasiSubdiff sec51RadObj u := by
  classical
  dsimp only [sec51QuasiGrad]
  split_ifs with hu
  · rw [hu, Optimization.mem_quasiSubdiff_iff]
    intro w' hw'
    simp only [sec51RadObj, norm_zero, Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0),
      mul_zero] at hw'
    exact absurd hw' (not_lt.mpr (by positivity))
  · exact Optimization.inv_norm_smul_mem_quasiSubdiff_norm_rpow (by norm_num) (by norm_num) u

private lemma sec51QuasiGrad_norm (u : EuclideanSpace ℝ (Fin 40)) :
    ‖sec51QuasiGrad u‖ = 1 := by
  classical
  dsimp only [sec51QuasiGrad]
  split_ifs with hu
  · exact sec51UnitDir_norm
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne']

private lemma sec51QuasiGrad_ne_zero (u : EuclideanSpace ℝ (Fin 40)) :
    sec51QuasiGrad u ≠ 0 := by
  intro h
  have hn := sec51QuasiGrad_norm u
  simp [h] at hn

private noncomputable def sec51DetProjSeq : ℕ → EuclideanSpace ℝ (Fin 40)
  | 0 => sec51UnitDir
  | k + 1 =>
    let cur := sec51DetProjSeq k
    let g := sec51QuasiGrad cur
    Optimization.convexProj sec51Ball
      (cur - (1 / 10 : ℝ) • ((‖g‖⁻¹) • g + (1 / 10 : ℝ) • sec51UnitDir) +
        (1 / 20 : ℝ) • sec51UnitDir)

private noncomputable def sec51DetUnprojSeq : ℕ → EuclideanSpace ℝ (Fin 40)
  | 0 => sec51UnitDir
  | k + 1 =>
    let cur := sec51DetUnprojSeq k
    let g := sec51QuasiGrad cur
    cur - (1 / 10 : ℝ) • ((‖g‖⁻¹) • g + (1 / 10 : ℝ) • sec51UnitDir) +
      (1 / 20 : ℝ) • sec51UnitDir

/-- **Section 5.1 deterministic witness (`main.tex:633`)**: all hypotheses of `theorem1` and
`theorem2_sharp` hold jointly on `EuclideanSpace ℝ (Fin 40)` for the radial objective
`f w = 3 * ‖w‖ ^ (1 / 5)` over `Ω = Metric.closedBall 0 1` (`QuasiconvexOn`, `HasHolderGrowth`
with `p = 1 / 5`, `L = 3`, nonzero perturbations `r_k` and `s_k`). -/
theorem section5_1_deterministic_witness :
    let f : EuclideanSpace ℝ (Fin 40) → ℝ := fun w ↦ 3 * ‖w‖ ^ (1 / 5 : ℝ)
    let Ω : Set (EuclideanSpace ℝ (Fin 40)) := Metric.closedBall 0 1
    let η : ℝ := 1 / 10
    let R : ℝ := 1 / 5
    let S : ℝ := 1 / 20
    QuasiconvexOn ℝ Set.univ f ∧
      Optimization.HasHolderGrowth f Ω (1 / 5) 3 ∧
      (∃ w g r s : ℕ → EuclideanSpace ℝ (Fin 40),
        (∀ k, w (k + 1) =
          Optimization.convexProj Ω (w k - η • ((‖g k‖⁻¹) • g k + r k) + s k)) ∧
        (∀ k, g k ∈ Optimization.quasiSubdiff f (w k) ∧ g k ≠ 0) ∧
        (∀ k, 0 < ‖r k‖ ∧ ‖r k‖ ≤ R) ∧
        (∀ k, 0 < ‖s k‖ ∧ ‖s k‖ ≤ S) ∧
        Filter.liminf (fun k ↦ f (w k)) Filter.atTop ≤
          sInf (f '' Ω) + 3 * (gammaBound R S η (Metric.diam Ω)) ^ (1 / 5 : ℝ)) ∧
      (∃ w g r s : ℕ → EuclideanSpace ℝ (Fin 40),
        (∀ k, w (k + 1) = w k - η • ((‖g k‖⁻¹) • g k + r k) + s k) ∧
        (∀ k, g k ∈ Optimization.quasiSubdiff f (w k) ∧ g k ≠ 0) ∧
        (∀ k, 0 < ‖r k‖ ∧ ‖r k‖ ≤ R) ∧
        (∀ k, 0 < ‖s k‖ ∧ ‖s k‖ ≤ S) ∧
        ∃ k < (5 : ℕ), f (w k) ≤ sInf (f '' Set.univ) +
          3 * (gammaBound R S η ‖w 0 - 0‖ +
            ‖w 0 - 0‖ ^ 2 / (2 * η * (5 : ℕ))) ^ (1 / 5 : ℝ)) := by
  intro f Ω η R S
  have hf_eq : f = sec51RadObj := rfl
  have hΩ_eq : Ω = sec51Ball := rfl
  rw [hf_eq, hΩ_eq]
  have hqc : QuasiconvexOn ℝ Set.univ sec51RadObj :=
    Optimization.quasiconvexOn_const_mul_norm_rpow (by norm_num) (by norm_num)
  have hΩ0 : (0 : EuclideanSpace ℝ (Fin 40)) ∈ sec51Ball := Metric.mem_closedBall_self zero_le_one
  have hhg_Ω : Optimization.HasHolderGrowth sec51RadObj sec51Ball (1 / 5) 3 :=
    Optimization.hasHolderGrowth_const_mul_norm_rpow hΩ0 (by norm_num) (by norm_num)
  have hhg_univ : Optimization.HasHolderGrowth sec51RadObj Set.univ (1 / 5) 3 :=
    Optimization.hasHolderGrowth_const_mul_norm_rpow (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 40)))
      (by norm_num) (by norm_num)
  have hwStar0 : (0 : EuclideanSpace ℝ (Fin 40)) ∈ Optimization.argminOn Set.univ sec51RadObj :=
    ⟨Set.mem_univ _, fun y _ ↦ by
      simp only [sec51RadObj, norm_zero, Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0), mul_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg y) _)⟩
  let r : ℕ → EuclideanSpace ℝ (Fin 40) := fun _ ↦ (1 / 10 : ℝ) • sec51UnitDir
  let s : ℕ → EuclideanSpace ℝ (Fin 40) := fun _ ↦ (1 / 20 : ℝ) • sec51UnitDir
  have hr_bd : ∀ k, 0 < ‖r k‖ ∧ ‖r k‖ ≤ R := fun _ ↦ by
    have hn : ‖(1 / 10 : ℝ) • sec51UnitDir‖ = 1 / 10 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), sec51UnitDir_norm, mul_one]
    exact ⟨hn ▸ by norm_num, hn ▸ by norm_num [R]⟩
  have hs_bd : ∀ k, 0 < ‖s k‖ ∧ ‖s k‖ ≤ S := fun _ ↦ by
    have hn : ‖(1 / 20 : ℝ) • sec51UnitDir‖ = 1 / 20 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), sec51UnitDir_norm, mul_one]
    exact ⟨hn ▸ by norm_num, hn ▸ by norm_num [S]⟩
  have h1 := theorem1 ⟨0, hΩ0⟩ (isCompact_closedBall _ _) (convex_closedBall _ _) hhg_Ω
    (by norm_num) (by norm_num) (w := sec51DetProjSeq)
    (g := fun k ↦ sec51QuasiGrad (sec51DetProjSeq k)) (r := r) (s := s)
    (fun _ ↦ rfl) (fun k ↦ sec51QuasiGrad_mem _) (fun k ↦ sec51QuasiGrad_ne_zero _)
    (fun k ↦ (hr_bd k).2) (fun k ↦ (hs_bd k).2)
  have h2 := theorem2_sharp hhg_univ hwStar0 (by norm_num : (0 : ℕ) < 5) (by norm_num)
    (by norm_num) (w := sec51DetUnprojSeq)
    (g := fun k ↦ sec51QuasiGrad (sec51DetUnprojSeq k)) (r := r) (s := s)
    (fun _ ↦ rfl) (fun k ↦ sec51QuasiGrad_mem _) (fun k ↦ sec51QuasiGrad_ne_zero _)
    (fun k ↦ (hr_bd k).2) (fun k ↦ (hs_bd k).2)
  exact ⟨hqc, hhg_Ω,
    ⟨sec51DetProjSeq, fun k ↦ sec51QuasiGrad (sec51DetProjSeq k), r, s,
      fun _ ↦ rfl, fun k ↦ ⟨sec51QuasiGrad_mem _, sec51QuasiGrad_ne_zero _⟩,
      hr_bd, hs_bd, h1.2.2.1⟩,
    ⟨sec51DetUnprojSeq, fun k ↦ sec51QuasiGrad (sec51DetUnprojSeq k), r, s,
      fun _ ↦ rfl, fun k ↦ ⟨sec51QuasiGrad_mem _, sec51QuasiGrad_ne_zero _⟩,
      hr_bd, hs_bd, h2⟩⟩

private noncomputable def sec51StochR (k : ℕ) (ω : ℕ → Bool × Bool) :
    EuclideanSpace ℝ (Fin 40) :=
  (if (ω k).1 then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) • sec51UnitDir

private noncomputable def sec51StochS (k : ℕ) (ω : ℕ → Bool × Bool) :
    EuclideanSpace ℝ (Fin 40) :=
  (if (ω k).2 then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) • sec51UnitDir

private noncomputable def sec51StochSeq : ℕ → (ℕ → Bool × Bool) → EuclideanSpace ℝ (Fin 40)
  | 0 => fun _ ↦ sec51UnitDir
  | k + 1 => fun ω ↦
    let prev := sec51StochSeq k ω
    let g := sec51QuasiGrad prev
    Optimization.convexProj sec51Ball
      (prev - (1 / 10 : ℝ) • (g + sec51StochR k ω) + sec51StochS k ω)

private noncomputable def sec51StochG (k : ℕ) (ω : ℕ → Bool × Bool) :
    EuclideanSpace ℝ (Fin 40) :=
  sec51QuasiGrad (sec51StochSeq k ω)

private noncomputable def sec51Pcoin : Measure (Bool × Bool) :=
  sec51Coin.prod sec51Coin

private instance instIsProbabilityMeasureSec51Pcoin : IsProbabilityMeasure sec51Pcoin :=
  inferInstanceAs (IsProbabilityMeasure (sec51Coin.prod sec51Coin))

private noncomputable def sec51P : Measure (ℕ → Bool × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ sec51Pcoin)

private instance instIsProbabilityMeasureSec51P : IsProbabilityMeasure sec51P :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ sec51Pcoin)))

private noncomputable def sec51Filtration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool × Bool)) where
  seq k := ⨆ i ∈ ({j : ℕ | j < k} : Set ℕ),
    MeasurableSpace.comap (fun ω : ℕ → Bool × Bool ↦ ω i) inferInstance
  mono' _ _ hmn := iSup_le fun i ↦ iSup_le fun hi ↦
    le_iSup₂_of_le i (lt_of_lt_of_le hi hmn) le_rfl
  le' _ := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private lemma sec51Filtration_comap_le (k : ℕ) :
    MeasurableSpace.comap (fun ω : ℕ → Bool × Bool ↦ ω k) inferInstance ≤
      sec51Filtration (k + 1) :=
  le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl

/-- **Section 5.1 stochastic witness (`main.tex:633`)**: all hypotheses of `theorem3_indep` hold
simultaneously on `EuclideanSpace ℝ (Fin 40)` for `f w = 3 * ‖w‖ ^ (1 / 5)`, `Ω = closedBall 0 1`,
and genuinely random, nonzero, independent symmetric perturbations `(r_k, s_k)` on the infinite
product space `ℕ → Bool × Bool`. -/
theorem section5_1_stochastic_witness :
    let f : EuclideanSpace ℝ (Fin 40) → ℝ := fun w ↦ 3 * ‖w‖ ^ (1 / 5 : ℝ)
    let Ω : Set (EuclideanSpace ℝ (Fin 40)) := Metric.closedBall 0 1
    let η : ℝ := 1 / 10
    let σr : ℝ := 1 / 10
    let σs : ℝ := 1 / 10
    ∃ (P : Measure (ℕ → Bool × Bool))
      (w g r s : ℕ → (ℕ → Bool × Bool) → EuclideanSpace ℝ (Fin 40)),
      IsProbabilityMeasure P ∧
      QuasiconvexOn ℝ Set.univ f ∧
      Optimization.HasHolderGrowth f Ω (1 / 5) 3 ∧
      (∀ k ω, w (k + 1) ω = Optimization.convexProj Ω (w k ω - η • (g k ω + r k ω) + s k ω)) ∧
      (∀ k, Optimization.IsUnitNoisyQuasiSubgrad P f (w k) (g k)) ∧
      (∀ k ω, ‖r k ω‖ = 1 / 10 ∧ ‖s k ω‖ = 1 / 10) ∧
      ∀ᵐ ω ∂P, Filter.liminf (fun k ↦ f (w k ω)) Filter.atTop ≤
        sInf (f '' Ω) + 3 * (stochErrorBound ((40 : ℝ) * σr ^ 2) ((40 : ℝ) * σs ^ 2) η) ^
          (1 / 5 : ℝ) := by
  classical
  intro f Ω η σr σs
  have hf_eq : f = sec51RadObj := rfl
  have hΩ_eq : Ω = sec51Ball := rfl
  rw [hf_eq, hΩ_eq]
  let Pcoin : Measure (Bool × Bool) := sec51Pcoin
  let P : Measure (ℕ → Bool × Bool) := sec51P
  have hP : IsProbabilityMeasure P := inferInstance
  have hqc : QuasiconvexOn ℝ Set.univ sec51RadObj :=
    Optimization.quasiconvexOn_const_mul_norm_rpow (by norm_num) (by norm_num)
  have hΩ0 : (0 : EuclideanSpace ℝ (Fin 40)) ∈ sec51Ball := Metric.mem_closedBall_self zero_le_one
  have hΩne : sec51Ball.Nonempty := ⟨0, hΩ0⟩
  have hΩcl : IsClosed sec51Ball := Metric.isClosed_closedBall
  have hΩcvx : Convex ℝ sec51Ball := convex_closedBall (0 : EuclideanSpace ℝ (Fin 40)) 1
  have hhg : Optimization.HasHolderGrowth sec51RadObj sec51Ball (1 / 5) 3 :=
    Optimization.hasHolderGrowth_const_mul_norm_rpow hΩ0 (by norm_num) (by norm_num)
  have hf_meas : Measurable sec51RadObj :=
    measurable_const.mul ((continuous_norm.measurable).pow_const _)
  let ℱ := sec51Filtration
  have hproj_meas : Measurable (Optimization.convexProj sec51Ball) :=
    (Optimization.continuous_convexProj hΩne hΩcl hΩcvx).measurable
  have hqgrad_meas : Measurable sec51QuasiGrad := by
    have h0set : MeasurableSet ({(0 : EuclideanSpace ℝ (Fin 40))} : Set _) :=
      measurableSet_singleton _
    have hsub : Measurable (fun x : EuclideanSpace ℝ (Fin 40) ↦ (‖x‖⁻¹) • x) :=
      (continuous_norm.measurable.inv).smul measurable_id
    exact Measurable.ite h0set measurable_const hsub
  have hstep_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 40) ×
      EuclideanSpace ℝ (Fin 40) × EuclideanSpace ℝ (Fin 40) ↦
      Optimization.convexProj sec51Ball
        (p.1 - (1 / 10 : ℝ) • (sec51QuasiGrad p.1 + p.2.1) + p.2.2)) := by
    have hp1 : Measurable (fun p : EuclideanSpace ℝ (Fin 40) ×
        EuclideanSpace ℝ (Fin 40) × EuclideanSpace ℝ (Fin 40) ↦ p.1) := measurable_fst
    have hp21 : Measurable (fun p : EuclideanSpace ℝ (Fin 40) ×
        EuclideanSpace ℝ (Fin 40) × EuclideanSpace ℝ (Fin 40) ↦ p.2.1) :=
      measurable_fst.comp measurable_snd
    have hp22 : Measurable (fun p : EuclideanSpace ℝ (Fin 40) ×
        EuclideanSpace ℝ (Fin 40) × EuclideanSpace ℝ (Fin 40) ↦ p.2.2) :=
      measurable_snd.comp measurable_snd
    exact hproj_meas.comp
      ((hp1.sub (((hqgrad_meas.comp hp1).add hp21).const_smul (1 / 10 : ℝ))).add hp22)
  have hr_meas_comap : ∀ k, Measurable[MeasurableSpace.comap
      (fun ω : ℕ → Bool × Bool ↦ ω k) inferInstance] (sec51StochR k) := fun k ↦ by
    have hfst : Measurable[MeasurableSpace.comap
        (fun ω : ℕ → Bool × Bool ↦ ω k) inferInstance] (fun ω ↦ (ω k).1) :=
      measurable_fst.comp (comap_measurable _)
    have hcoeff : Measurable[MeasurableSpace.comap
        (fun ω : ℕ → Bool × Bool ↦ ω k) inferInstance]
        (fun ω ↦ if (ω k).1 = true then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) :=
      Measurable.ite (hfst (MeasurableSet.singleton true)) measurable_const measurable_const
    exact hcoeff.smul measurable_const
  have hs_meas_comap : ∀ k, Measurable[MeasurableSpace.comap
      (fun ω : ℕ → Bool × Bool ↦ ω k) inferInstance] (sec51StochS k) := fun k ↦ by
    have hsnd : Measurable[MeasurableSpace.comap
        (fun ω : ℕ → Bool × Bool ↦ ω k) inferInstance] (fun ω ↦ (ω k).2) :=
      measurable_snd.comp (comap_measurable _)
    have hcoeff : Measurable[MeasurableSpace.comap
        (fun ω : ℕ → Bool × Bool ↦ ω k) inferInstance]
        (fun ω ↦ if (ω k).2 = true then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) :=
      Measurable.ite (hsnd (MeasurableSet.singleton true)) measurable_const measurable_const
    exact hcoeff.smul measurable_const
  have hw_adp : StronglyAdapted ℱ sec51StochSeq := by
    intro k
    induction k with
    | zero => exact stronglyMeasurable_const
    | succ k ih =>
      have hw_k : Measurable[ℱ (k + 1)] (sec51StochSeq k) :=
        (ih.mono (ℱ.mono k.le_succ)).measurable
      have hle_k : MeasurableSpace.comap (fun ω : ℕ → Bool × Bool ↦ ω k) inferInstance ≤
          ℱ (k + 1) := sec51Filtration_comap_le k
      have hr_k : Measurable[ℱ (k + 1)] (sec51StochR k) := (hr_meas_comap k).mono hle_k le_rfl
      have hs_k : Measurable[ℱ (k + 1)] (sec51StochS k) := (hs_meas_comap k).mono hle_k le_rfl
      exact (hstep_meas.comp (hw_k.prodMk (hr_k.prodMk hs_k))).stronglyMeasurable
  have hg_adp : ∀ k, Measurable[ℱ k] (sec51StochG k) :=
    fun k ↦ hqgrad_meas.comp (hw_adp k).measurable
  have hg_meas : ∀ k, Measurable (sec51StochG k) := fun k ↦ (hg_adp k).mono (ℱ.le k) le_rfl
  have hr_meas : ∀ k, Measurable (sec51StochR k) := fun k ↦
    (hr_meas_comap k).mono (measurable_pi_apply k).comap_le le_rfl
  have hs_meas : ∀ k, Measurable (sec51StochS k) := fun k ↦
    (hs_meas_comap k).mono (measurable_pi_apply k).comap_le le_rfl
  have hg_qsg : ∀ k, Optimization.IsUnitNoisyQuasiSubgrad P sec51RadObj (sec51StochSeq k)
      (sec51StochG k) :=
    fun k ↦ by
      rw [unitNoisyQuasiSubgrad_iff]
      exact ae_of_all _ fun ω ↦ ⟨sec51QuasiGrad_norm _, sec51QuasiGrad_mem _⟩
  have hr_norm : ∀ k ω, ‖sec51StochR k ω‖ = 1 / 10 := fun k ω ↦ by
    dsimp only [sec51StochR]
    rw [norm_smul, sec51UnitDir_norm, mul_one, Real.norm_eq_abs]
    cases (ω k).1 <;> norm_num
  have hs_norm : ∀ k ω, ‖sec51StochS k ω‖ = 1 / 10 := fun k ω ↦ by
    dsimp only [sec51StochS]
    rw [norm_smul, sec51UnitDir_norm, mul_one, Real.norm_eq_abs]
    cases (ω k).2 <;> norm_num
  have hw0_L2 : Integrable (fun ω ↦ ‖sec51StochSeq 0 ω‖ ^ 2) P := by
    change Integrable (fun _ ↦ ‖sec51UnitDir‖ ^ 2) P
    exact integrable_const _
  have hr_L2 : ∀ k, Integrable (fun ω ↦ ‖sec51StochR k ω‖ ^ 2) P := fun k ↦
    (integrable_const (1 / 100 : ℝ)).mono'
      ((hr_meas k).stronglyMeasurable.aestronglyMeasurable.norm.pow 2)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _), hr_norm k ω]; norm_num)
  have hs_L2 : ∀ k, Integrable (fun ω ↦ ‖sec51StochS k ω‖ ^ 2) P := fun k ↦
    (integrable_const (1 / 100 : ℝ)).mono'
      ((hs_meas k).stronglyMeasurable.aestronglyMeasurable.norm.pow 2)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _), hs_norm k ω]; norm_num)
  have hindep_coord :
      ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Bool × Bool) ↦ ω k) P :=
    ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hindep : ∀ k, ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ (sec51StochR k ω, sec51StochS k ω)) inferInstance)
      (ℱ k ⊔ MeasurableSpace.comap (sec51StochG k) inferInstance) P := fun k ↦ by
    have hsup_eq : ℱ k ⊔ MeasurableSpace.comap (sec51StochG k) inferInstance = ℱ k :=
      sup_of_le_left (hg_adp k).comap_le
    rw [hsup_eq]
    have hrs_le : MeasurableSpace.comap
        (fun ω ↦ (sec51StochR k ω, sec51StochS k ω)) inferInstance ≤
        ⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → Bool × Bool ↦ ω i) inferInstance :=
      le_trans ((hr_meas_comap k).prodMk (hs_meas_comap k)).comap_le
        (le_iSup₂_of_le k rfl le_rfl)
    have hind_sets := ProbabilityTheory.indep_iSup_of_disjoint
      (S := ({k} : Set ℕ)) (T := {j : ℕ | j < k})
      (fun i ↦ (measurable_pi_apply i).comap_le) hindep_coord
      (Set.disjoint_singleton_left.mpr (lt_irrefl k))
    change ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ (sec51StochR k ω, sec51StochS k ω)) inferInstance)
      (⨆ i ∈ ({j : ℕ | j < k} : Set ℕ),
        MeasurableSpace.comap (fun ω : ℕ → Bool × Bool ↦ ω i) inferInstance) P
    exact ProbabilityTheory.indep_of_indep_of_le_left hind_sets hrs_le
  have hmap_pair : ∀ k, P.map (fun ω : ℕ → Bool × Bool ↦ ω k) = Pcoin := fun k ↦
    Measure.infinitePi_map_eval (fun _ ↦ Pcoin) k
  have hr_mean : ∀ k, ∫ ω, sec51StochR k ω ∂P = 0 := fun k ↦ by
    let φ : Bool × Bool → EuclideanSpace ℝ (Fin 40) :=
      fun p ↦ (if p.1 then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) • sec51UnitDir
    have hφ : StronglyMeasurable φ :=
      (continuous_of_discreteTopology (f := φ)).measurable.stronglyMeasurable
    change ∫ ω, φ (ω k) ∂P = 0
    rw [← integral_map (measurable_pi_apply k).aemeasurable hφ.aestronglyMeasurable,
      hmap_pair k]
    dsimp only [Pcoin, sec51Pcoin]
    rw [integral_prod _ Integrable.of_finite]
    simp only [φ, integral_sec51Coin]
    simp
  have hs_mean : ∀ k, ∫ ω, sec51StochS k ω ∂P = 0 := fun k ↦ by
    let φ : Bool × Bool → EuclideanSpace ℝ (Fin 40) :=
      fun p ↦ (if p.2 then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) • sec51UnitDir
    have hφ : StronglyMeasurable φ :=
      (continuous_of_discreteTopology (f := φ)).measurable.stronglyMeasurable
    change ∫ ω, φ (ω k) ∂P = 0
    rw [← integral_map (measurable_pi_apply k).aemeasurable hφ.aestronglyMeasurable,
      hmap_pair k]
    dsimp only [Pcoin, sec51Pcoin]
    rw [integral_prod _ Integrable.of_finite]
    simp only [φ, integral_sec51Coin]
    simp
  have hr_var : ∀ k, ∫ ω, ‖sec51StochR k ω‖ ^ 2 ∂P ≤ (40 : ℝ) * σr ^ 2 := fun k ↦ by
    have hconst : (fun ω ↦ ‖sec51StochR k ω‖ ^ 2) = fun _ ↦ (1 / 100 : ℝ) := by
      ext ω; rw [hr_norm k ω]; norm_num
    rw [hconst, integral_const]; simp; norm_num [σr]
  have hs_var : ∀ k, ∫ ω, ‖sec51StochS k ω‖ ^ 2 ∂P ≤ (40 : ℝ) * σs ^ 2 := fun k ↦ by
    have hconst : (fun ω ↦ ‖sec51StochS k ω‖ ^ 2) = fun _ ↦ (1 / 100 : ℝ) := by
      ext ω; rw [hs_norm k ω]; norm_num
    rw [hconst, integral_const]; simp; norm_num [σs]
  have hrs_uncorr : ∀ k, ∫ ω, ⟪sec51StochR k ω, sec51StochS k ω⟫_ℝ ∂P = 0 := fun k ↦ by
    let ψ : Bool × Bool → ℝ := fun p ↦
      ⟪(if p.1 then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) • sec51UnitDir,
        (if p.2 then (1 / 10 : ℝ) else -(1 / 10 : ℝ)) • sec51UnitDir⟫_ℝ
    have hψ : StronglyMeasurable ψ :=
      (continuous_of_discreteTopology (f := ψ)).measurable.stronglyMeasurable
    change ∫ ω, ψ (ω k) ∂P = 0
    rw [← integral_map (measurable_pi_apply k).aemeasurable hψ.aestronglyMeasurable,
      hmap_pair k]
    dsimp only [Pcoin, sec51Pcoin]
    rw [integral_prod _ Integrable.of_finite]
    simp only [ψ, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      sec51UnitDir_norm, one_pow, mul_one, integral_sec51Coin]
    norm_num
  have h3 := theorem3_indep hf_meas hΩcl hΩcvx hhg (by norm_num) hw_adp
    (fun _ _ ↦ rfl) hw0_L2 hg_meas hg_qsg hr_meas hs_meas hr_L2 hs_L2 hindep
    hr_mean hs_mean hr_var hs_var hrs_uncorr
  exact ⟨P, sec51StochSeq, sec51StochG, sec51StochR, sec51StochS, hP, hqc, hhg,
    fun _ _ ↦ rfl, hg_qsg, fun k ω ↦ ⟨hr_norm k ω, hs_norm k ω⟩, h3⟩

private noncomputable def sec51FpDelta1 : EuclideanSpace ℝ (Fin 40) :=
  (1 / 256 : ℝ) • sec51UnitDir

private noncomputable def sec51FpDelta2 : EuclideanSpace ℝ (Fin 40) :=
  -(1 / 256 : ℝ) • sec51UnitDir

private noncomputable def sec51FpProjSeq : ℕ → EuclideanSpace ℝ (Fin 40)
  | 0 => sec51UnitDir
  | k + 1 =>
    let cur := sec51FpProjSeq k
    let g := sec51QuasiGrad cur
    Optimization.convexProj sec51Ball
      (fpSgdStep cur ((‖g‖⁻¹) • g) sec51FpDelta1 sec51FpDelta2 (1 / 10))

private noncomputable def sec51FpUnprojSeq : ℕ → EuclideanSpace ℝ (Fin 40)
  | 0 => 0
  | k + 1 =>
    let cur := sec51FpUnprojSeq k
    let g := sec51QuasiGrad cur
    fpSgdStep cur ((‖g‖⁻¹) • g) sec51FpDelta1 sec51FpDelta2 (1 / 10)

private lemma sec51FpUnprojSeq_collinear_bound (k : ℕ) :
    ∃ a : ℝ, sec51FpUnprojSeq k = a • sec51UnitDir ∧ |a| ≤ 1 := by
  induction k with
  | zero => exact ⟨0, by simp [sec51FpUnprojSeq], by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨a, ha_eq, ha_bd⟩
    have hunit_ne : sec51UnitDir ≠ 0 := sec51UnitDir_ne_zero
    have hdir_g : ∃ sgn : ℝ, ((0 ≤ a ∧ sgn = 1) ∨ (a < 0 ∧ sgn = -1)) ∧
        (‖sec51QuasiGrad (sec51FpUnprojSeq k)‖⁻¹) • sec51QuasiGrad (sec51FpUnprojSeq k) =
          sgn • sec51UnitDir := by
      rw [sec51QuasiGrad_norm, inv_one, one_smul]
      classical
      by_cases ha0 : a = 0
      · refine ⟨1, Or.inl ⟨ha0.ge, rfl⟩, ?_⟩
        have hk0 : sec51FpUnprojSeq k = 0 := by rw [ha_eq, ha0, zero_smul]
        simp [hk0, sec51QuasiGrad]
      · have hk_ne : sec51FpUnprojSeq k ≠ 0 := by rw [ha_eq]; exact smul_ne_zero ha0 hunit_ne
        rcases lt_or_gt_of_ne ha0 with hneg | hpos
        · refine ⟨-1, Or.inr ⟨hneg, rfl⟩, ?_⟩
          dsimp only [sec51QuasiGrad]
          split_ifs with h
          · exact absurd h hk_ne
          · rw [ha_eq, norm_smul, Real.norm_eq_abs, sec51UnitDir_norm, mul_one, smul_smul,
              abs_of_neg hneg]
            have ha_eq1 : (-a)⁻¹ * a = -1 := by field_simp [hneg.ne]
            rw [ha_eq1]
        · refine ⟨1, Or.inl ⟨hpos.le, rfl⟩, ?_⟩
          dsimp only [sec51QuasiGrad]
          split_ifs with h
          · exact absurd h hk_ne
          · rw [ha_eq, norm_smul, Real.norm_eq_abs, sec51UnitDir_norm, mul_one, smul_smul,
              abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    rcases hdir_g with ⟨sgn, hsgn, hg_eq⟩
    have hstep_eq : sec51FpUnprojSeq (k + 1) =
        ((a - (1 / 10 : ℝ) * (sgn + sgn * (1 / 256))) * (1 - (1 / 256 : ℝ))) • sec51UnitDir := by
      rw [sec51FpUnprojSeq, fpSgdStep_eq_absError, hg_eq, ha_eq]
      ext i
      simp only [sec51FpDelta1, sec51FpDelta2, hadamardMul_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, sec51UnitDir]
      by_cases hi : i = 0
      · subst hi; simp; ring
      · simp [hi]
    refine ⟨(a - (1 / 10 : ℝ) * (sgn + sgn * (1 / 256))) * (1 - (1 / 256 : ℝ)), hstep_eq, ?_⟩
    have ha_bounds := abs_le.mp ha_bd
    rcases hsgn with ⟨ha_nn, rfl⟩ | ⟨ha_neg, rfl⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith

/-- **Section 3.2 and `bfloat16` floating-point convergence witness (`main.tex:349-447, 633`)**:
instantiates `FloatSystem 2 8 (-126) 127` (`bfloat16`, unit roundoff `1 / 128`),
`zero_mem_floatSystem`, `abs_le_of_mem_floatSystem`, `exists_mem_floatSystem_isFloatRound`,
`fpSgdStep_coord_isFloatRound`, `fpSgdStep_theorem1`, and `fpSgdStep_theorem2_sharp` jointly on
`EuclideanSpace ℝ (Fin 40)` with `f w = 3 * ‖w‖ ^ (1 / 5)` and nonzero perturbations, where
`(2 : ℝ) ^ (-127 : ℤ) ≤ |x|` reflects the normal-range lower bound of Erratum 7. -/
theorem bfloat16_floatSystem_fpSgdStep_witness :
    let β : ℕ := 2
    let t : ℕ := 8
    let eMin : ℤ := -126
    let eMax : ℤ := 127
    let f : EuclideanSpace ℝ (Fin 40) → ℝ := fun w ↦ 3 * ‖w‖ ^ (1 / 5 : ℝ)
    let Ω : Set (EuclideanSpace ℝ (Fin 40)) := Metric.closedBall 0 1
    let u : ℝ := floatUnitRoundoff β t
    (0 : ℝ) ∈ FloatSystem β t eMin eMax ∧
      (∀ y ∈ FloatSystem β t eMin eMax, |y| ≤ (2 : ℝ) ^ eMax * (1 - (2 : ℝ) ^ (-8 : ℤ))) ∧
      (∀ x : ℝ, (2 : ℝ) ^ (-127 : ℤ) ≤ |x| → |x| ≤ 10 →
        ∃ y ∈ FloatSystem β t eMin eMax, FloatingPoint.IsFloatRound u x y) ∧
      (∃ w g δ₁ δ₂ : ℕ → EuclideanSpace ℝ (Fin 40),
        (∀ k, w (k + 1) =
          Optimization.convexProj Ω (fpSgdStep (w k) ((‖g k‖⁻¹) • g k) (δ₁ k) (δ₂ k) (1 / 10))) ∧
        (∀ k i, |δ₁ k i| ≤ 1 * u) ∧ (∀ k i, |δ₂ k i| ≤ u) ∧
        (∀ k i, FloatingPoint.IsFloatRound u
          ((w k - (1 / 10 : ℝ) • ((‖g k‖⁻¹) • g k + hadamardMul ((‖g k‖⁻¹) • g k) (δ₁ k))) i)
          ((fpSgdStep (w k) ((‖g k‖⁻¹) • g k) (δ₁ k) (δ₂ k) (1 / 10)) i)) ∧
        Filter.liminf (fun k ↦ f (w k)) Filter.atTop ≤
          sInf (f '' Ω) +
            3 * (gammaBound u (u * (‖w 0‖ + Metric.diam Ω + (1 / 10) * (1 + u)))
              (1 / 10) (Metric.diam Ω)) ^ (1 / 5 : ℝ)) ∧
      (∃ w g δ₁ δ₂ : ℕ → EuclideanSpace ℝ (Fin 40),
        (∀ k, w (k + 1) = fpSgdStep (w k) ((‖g k‖⁻¹) • g k) (δ₁ k) (δ₂ k) (1 / 10)) ∧
        (∀ k i, |δ₁ k i| ≤ 1 * u) ∧ (∀ k i, |δ₂ k i| ≤ u) ∧
        ∃ k < (5 : ℕ), f (w k) ≤ sInf (f '' Set.univ) +
          3 * (gammaBound u (u * (1 + (1 / 10) * (1 + u))) (1 / 10) ‖w 0 - 0‖ +
            ‖w 0 - 0‖ ^ 2 / (2 * (1 / 10) * (5 : ℕ))) ^ (1 / 5 : ℝ)) := by
  intro β t eMin eMax f Ω u
  have hf_eq : f = sec51RadObj := rfl
  have hΩ_eq : Ω = sec51Ball := rfl
  rw [hf_eq, hΩ_eq]
  have hu_val : u = 1 / 128 := by
    dsimp only [u, β, t]
    rw [floatUnitRoundoff_def]
    norm_num
  have h0_mem : (0 : ℝ) ∈ FloatSystem β t eMin eMax :=
    zero_mem_floatSystem (by norm_num [β]) (by norm_num [eMin, eMax])
  have hrange : ∀ y ∈ FloatSystem β t eMin eMax,
      |y| ≤ (2 : ℝ) ^ eMax * (1 - (2 : ℝ) ^ (-8 : ℤ)) := fun y hy ↦ by
    have hle := abs_le_of_mem_floatSystem (by norm_num [β]) hy
    rw [show (β : ℝ) = 2 by norm_num [β],
      show (t : ℤ) = 8 by norm_num [t]] at hle
    exact hle
  have hround : ∀ x : ℝ, (2 : ℝ) ^ (-127 : ℤ) ≤ |x| → |x| ≤ 10 →
      ∃ y ∈ FloatSystem β t eMin eMax, FloatingPoint.IsFloatRound u x y := by
    intro x hlo hhi
    have htop : (10 : ℝ) ≤ (β : ℝ) ^ eMax * (1 - (β : ℝ) ^ (-(t : ℤ))) := by
      dsimp only [β, t, eMax]
      norm_num
    exact exists_mem_floatSystem_isFloatRound (by norm_num [β]) (by norm_num [eMin, eMax])
      (by simpa [β, eMin] using hlo) (hhi.trans htop)
  have hδ₁_bd : ∀ _ : ℕ, ∀ i : Fin 40, |sec51FpDelta1 i| ≤ 1 * u := fun _ i ↦ by
    rw [one_mul, hu_val]
    by_cases hi : i = 0 <;> simp [sec51FpDelta1, sec51UnitDir, hi]; norm_num
  have hδ₂_bd : ∀ _ : ℕ, ∀ i : Fin 40, |sec51FpDelta2 i| ≤ u := fun _ i ↦ by
    rw [hu_val]
    by_cases hi : i = 0 <;> simp [sec51FpDelta2, sec51UnitDir, hi]; norm_num
  have hΩ0 : (0 : EuclideanSpace ℝ (Fin 40)) ∈ sec51Ball := Metric.mem_closedBall_self zero_le_one
  have hw0_mem : sec51FpProjSeq 0 ∈ sec51Ball := by
    change sec51UnitDir ∈ sec51Ball
    rw [sec51Ball, Metric.mem_closedBall, dist_zero_right, sec51UnitDir_norm]
  have hhg_Ω : Optimization.HasHolderGrowth sec51RadObj sec51Ball (1 / 5) 3 :=
    Optimization.hasHolderGrowth_const_mul_norm_rpow hΩ0 (by norm_num) (by norm_num)
  have hhg_univ : Optimization.HasHolderGrowth sec51RadObj Set.univ (1 / 5) 3 :=
    Optimization.hasHolderGrowth_const_mul_norm_rpow (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 40)))
      (by norm_num) (by norm_num)
  have hwStar0 : (0 : EuclideanSpace ℝ (Fin 40)) ∈ Optimization.argminOn Set.univ sec51RadObj :=
    ⟨Set.mem_univ _, fun y _ ↦ by
      simp only [sec51RadObj, norm_zero, Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0), mul_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg y) _)⟩
  have hfp1 := fpSgdStep_theorem1 ⟨0, hΩ0⟩ (isCompact_closedBall _ _) (convex_closedBall _ _)
    hhg_Ω (by norm_num) zero_le_one hw0_mem (w := sec51FpProjSeq)
    (g := fun k ↦ sec51QuasiGrad (sec51FpProjSeq k))
    (δ₁ := fun _ ↦ sec51FpDelta1) (δ₂ := fun _ ↦ sec51FpDelta2)
    (fun _ ↦ rfl) (fun k ↦ sec51QuasiGrad_mem _) (fun k ↦ sec51QuasiGrad_ne_zero _)
    hδ₁_bd hδ₂_bd
  have hw_unproj_bd : ∀ k : ℕ, ‖sec51FpUnprojSeq k‖ ≤ 1 := fun k ↦ by
    obtain ⟨a, ha_eq, ha_bd⟩ := sec51FpUnprojSeq_collinear_bound k
    rw [ha_eq, norm_smul, Real.norm_eq_abs, sec51UnitDir_norm, mul_one]
    exact ha_bd
  have hfp2 := fpSgdStep_theorem2_sharp hhg_univ hwStar0 (by norm_num : (0 : ℕ) < 5) (by norm_num)
    zero_le_one (M := 1) (w := sec51FpUnprojSeq)
    (g := fun k ↦ sec51QuasiGrad (sec51FpUnprojSeq k))
    (δ₁ := fun _ ↦ sec51FpDelta1) (δ₂ := fun _ ↦ sec51FpDelta2)
    (fun _ ↦ rfl) hw_unproj_bd (fun k ↦ sec51QuasiGrad_mem _)
    (fun k ↦ sec51QuasiGrad_ne_zero _) hδ₁_bd hδ₂_bd
  refine ⟨h0_mem, hrange, hround, ?_, ?_⟩
  · refine ⟨sec51FpProjSeq, fun k ↦ sec51QuasiGrad (sec51FpProjSeq k),
      fun _ ↦ sec51FpDelta1, fun _ ↦ sec51FpDelta2, fun _ ↦ rfl, hδ₁_bd, hδ₂_bd, ?_, ?_⟩
    · intro k i
      exact fpSgdStep_coord_isFloatRound (sec51FpProjSeq k) _ sec51FpDelta1 sec51FpDelta2
        (1 / 10) u i (hδ₂_bd k i)
    · simpa only [one_mul] using hfp1.2.2.1
  · refine ⟨sec51FpUnprojSeq, fun k ↦ sec51QuasiGrad (sec51FpUnprojSeq k),
      fun _ ↦ sec51FpDelta1, fun _ ↦ sec51FpDelta2, fun _ ↦ rfl, hδ₁_bd, hδ₂_bd, ?_⟩
    simpa only [one_mul] using hfp2

end DomainWitnesses

end Papers.arxiv_2301_01651
