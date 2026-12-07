module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Brucks, Taposh Banerjee, Rahul Mishra,
   "Modeling and Quickest Detection of a Rapidly Approaching Object", arXiv:2303.02324 (v1),
   https://arxiv.org/abs/2303.02324v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import Papers.arxiv_2303_02324.Defs

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration

/-!
# Cantelli's Strong Law and KL Divergence Convergence (Section 5.4)

Formalization of Section 5.4 of Brucks, Banerjee, and Mishra (`arXiv:2303.02324v1`):

- **Lemma 5.5** (, Cantelli's SLLN): `lem_cantelli`.
- **Theorem 5.6**: `thm_KLDiverConv` and `thm_KLDiverConv_of_density`
  (almost-sure convergence `(1 / n) ∑_{k=1}^n log (f_{k-1}(X_k) / g(X_k)) → I` under `P_1`).

## Main declarations

- `Papers.arxiv_2303_02324.lem_cantelli`
- `Papers.arxiv_2303_02324.thm_KLDiverConv`
- `Papers.arxiv_2303_02324.thm_KLDiverConv_of_density`

## Source correspondence

- `SQA_exploding_qcd.tex` Section 5.4 (lines 528–576): Lemma 5.5 and
  Theorem 5.6.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_02324

section Section5_4

private lemma integrable_finset_sum_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (∑ i ∈ s, f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i) ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_def,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_pow_of_memLp_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable f P ∧ Integrable (fun ω ↦ f ω ^ 2) P ∧
      Integrable (fun ω ↦ f ω ^ 3) P ∧ Integrable (fun ω ↦ f ω ^ 4) P := by
  have h4_norm : Integrable (fun ω ↦ ‖f ω‖ ^ (4 : ℝ)) P := by
    simpa using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have h4 : Integrable (fun ω ↦ f ω ^ 4) P := by
    refine h4_norm.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, show |f ω| ^ (4 : ℝ) = (|f ω| ^ 2) ^ 2 by norm_cast; ring,
      sq_abs]; ring
  have hdom : Integrable (fun ω ↦ 1 + f ω ^ 4) P := (integrable_const 1).add h4
  have hae : AEStronglyMeasurable f P := hf.aestronglyMeasurable
  refine ⟨?_, ?_, ?_, h4⟩
  · refine hdom.mono' hae (Eventually.of_forall fun ω ↦ ?_); rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|f ω| - 1), sq_nonneg (|f ω| ^ 2 - 1), sq_abs (f ω), abs_nonneg (f ω)]
  · refine hdom.mono' (hae.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (f ω ^ 2 - 1)]
  · refine hdom.mono' (hae.pow 3) (Eventually.of_forall fun ω ↦ ?_); rw [Real.norm_eq_abs, abs_pow]
    nlinarith [sq_nonneg (|f ω| - 1), sq_nonneg (|f ω| ^ 2 - 1), sq_abs (f ω), abs_nonneg (f ω)]

/-- **Lemma 5.5** (, Cantelli's strong law of large numbers):
uniformly bounded fourth central moments imply `(S_n - E[S_n]) / n → 0` almost surely. -/
theorem lem_cantelli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k ↦ Y (k + 1)) P) (hmem : ∀ k ≥ 1, MemLp (Y k) 4 P)
    {C : ℝ} (hbound : ∀ k ≥ 1, ∫ ω, (Y k ω - ∫ ω', Y k ω' ∂P) ^ 4 ∂P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ((∑ k ∈ Finset.Icc 1 n, Y k ω) - ∫ ω', (∑ k ∈ Finset.Icc 1 n, Y k ω') ∂P) / (n : ℝ))
      atTop (nhds 0) := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦ Y (k + 1) ω - ∫ ω', Y (k + 1) ω' ∂P
  have hZ_mem : ∀ k : ℕ, MemLp (Z k) 4 P := fun k ↦
    (hmem (k + 1) (Nat.succ_pos k)).sub (memLp_const _)
  have hZ_mean : ∀ k : ℕ, ∫ ω, Z k ω ∂P = 0 := fun k ↦ by
    dsimp only [Z]
    rw [integral_sub (integrable_pow_of_memLp_four (hmem (k + 1) (Nat.succ_pos k))).1
      (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  let C' : ℝ := max C 0; let B₂ : ℝ := (1 + C') / 2
  have hC'_nn : 0 ≤ C' := le_max_right C 0; have hB₂_nn : 0 ≤ B₂ := by positivity
  have hZ4_le : ∀ k : ℕ, ∫ ω, Z k ω ^ 4 ∂P ≤ C' := fun k ↦
    (hbound (k + 1) (Nat.succ_pos k)).trans (le_max_left C 0)
  have hZ2_le : ∀ k : ℕ, ∫ ω, Z k ω ^ 2 ∂P ≤ B₂ := fun k ↦ by
    obtain ⟨_, h2, _, h4⟩ := integrable_pow_of_memLp_four (hZ_mem k)
    have hpt : ∫ ω, Z k ω ^ 2 ∂P ≤ (∫ ω, (1 + Z k ω ^ 4) ∂P) / 2 :=
      (integral_mono h2 (((integrable_const 1).add h4).div_const 2) fun ω ↦
        (by nlinarith [sq_nonneg (Z k ω ^ 2 - 1)] : Z k ω ^ 2 ≤ (1 + Z k ω ^ 4) / 2)).trans_eq
        (integral_div (2 : ℝ) (fun ω ↦ 1 + Z k ω ^ 4))
    rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ Z k ω ^ 4) (integrable_const 1) h4,
      integral_const, probReal_univ, one_smul] at hpt
    have h4k := hZ4_le k; dsimp only [B₂]; linarith
  let T : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, Z k ω
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun k y ↦ y - ∫ ω', Y (k + 1) ω' ∂P) fun _ ↦ measurable_id.sub measurable_const
  have hTZ_indep : ∀ n : ℕ, IndepFun (T n) (Z n) P := fun n ↦ by
    have hT_coe : T n = (fun f : Finset.range n → ℝ ↦ ∑ i : Finset.range n, f i) ∘
        fun ω (i : Finset.range n) ↦ Z i.1 ω := by
      ext ω; exact (Finset.sum_attach (Finset.range n) (fun k ↦ Z k ω)).symm
    rw [hT_coe]; exact (hZ_indep.indepFun_finset₀ (Finset.range n) {n} (by simp)
      fun k ↦ (hZ_mem k).aemeasurable).comp
      (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i)
      (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
  have hT_moments : ∀ n : ℕ,
      MemLp (T n) 4 P ∧ ∫ ω, T n ω ∂P = 0 ∧
      ∫ ω, T n ω ^ 2 ∂P ≤ (n : ℝ) * B₂ ∧
      ∫ ω, T n ω ^ 4 ∂P ≤ (3 * B₂ ^ 2 + C') * (n : ℝ) ^ 2 := by
    intro n; induction n with | zero => simp [T] | succ n ih =>
      obtain ⟨hTn_mem, hTn_mean, hTn2, hTn4⟩ := ih
      have hT_succ : T (n + 1) = T n + Z n := by ext ω; simp [T, Finset.sum_range_succ]
      obtain ⟨h1_T, h2_T, h3_T, h4_T⟩ := integrable_pow_of_memLp_four hTn_mem
      obtain ⟨h1_Z, h2_Z, h3_Z, h4_Z⟩ := integrable_pow_of_memLp_four (hZ_mem n)
      have hind := hTZ_indep n
      have h13 : ∫ ω, T n ω * Z n ω ^ 3 ∂P = 0 := by
        have h := (hind.comp measurable_id (measurable_id.pow_const 3)).integral_mul_eq_mul_integral
          h1_T.aestronglyMeasurable h3_Z.aestronglyMeasurable
        simp only [Pi.mul_apply, Function.comp_apply, id_eq, hTn_mean, zero_mul] at h; exact h
      have h31 : ∫ ω, T n ω ^ 3 * Z n ω ∂P = 0 := by
        have h := (hind.comp (measurable_id.pow_const 3) measurable_id).integral_mul_eq_mul_integral
          h3_T.aestronglyMeasurable h1_Z.aestronglyMeasurable
        simp only [Pi.mul_apply, Function.comp_apply, id_eq, hZ_mean n, mul_zero] at h; exact h
      have h11 : ∫ ω, T n ω * Z n ω ∂P = 0 := by
        have h :=
          hind.integral_mul_eq_mul_integral h1_T.aestronglyMeasurable h1_Z.aestronglyMeasurable
        simp only [Pi.mul_apply, hZ_mean n, mul_zero] at h; exact h
      have h22 : ∫ ω, T n ω ^ 2 * Z n ω ^ 2 ∂P = (∫ ω, T n ω ^ 2 ∂P) * ∫ ω, Z n ω ^ 2 ∂P := by
        have h := (hind.comp (measurable_id.pow_const 2)
          (measurable_id.pow_const 2)).integral_mul_eq_mul_integral
          h2_T.aestronglyMeasurable h2_Z.aestronglyMeasurable
        simpa only [Pi.mul_apply, Function.comp_apply, id_eq] using h
      have i11 := hind.integrable_mul h1_T h1_Z
      have i31 := (hind.comp (measurable_id.pow_const 3) measurable_id).integrable_mul h3_T h1_Z
      have i22 := (hind.comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2)).integrable_mul h2_T h2_Z
      have i13 := (hind.comp measurable_id (measurable_id.pow_const 3)).integrable_mul h1_T h3_Z
      refine ⟨by rw [hT_succ]; exact hTn_mem.add (hZ_mem n), ?_, ?_, ?_⟩
      · rw [hT_succ, Pi.add_def, integral_add h1_T h1_Z, hTn_mean, hZ_mean n, add_zero]
      · simp_rw [show ∀ ω, T (n + 1) ω ^ 2 = (T n ω ^ 2 + 2 * (T n ω * Z n ω)) + Z n ω ^ 2 from
          fun ω ↦ by simp only [hT_succ, Pi.add_apply]; ring]
        rw [integral_add (f := fun ω ↦ T n ω ^ 2 + 2 * (T n ω * Z n ω)) (g := fun ω ↦ Z n ω ^ 2)
            (h2_T.add (i11.const_mul 2)) h2_Z,
          integral_add (f := fun ω ↦ T n ω ^ 2) (g := fun ω ↦ 2 * (T n ω * Z n ω))
            h2_T (i11.const_mul 2), integral_const_mul, h11, mul_zero, add_zero]
        push_cast; nlinarith [hZ2_le n]
      · simp_rw [show ∀ ω, T (n + 1) ω ^ 4 =
            ((T n ω ^ 4 + 4 * (T n ω ^ 3 * Z n ω)) + 6 * (T n ω ^ 2 * Z n ω ^ 2)) +
              (4 * (T n ω * Z n ω ^ 3) + Z n ω ^ 4) from fun ω ↦ by
          simp only [hT_succ, Pi.add_apply]; ring]
        rw [integral_add
            (f := fun ω ↦ (T n ω ^ 4 + 4 * (T n ω ^ 3 * Z n ω)) + 6 * (T n ω ^ 2 * Z n ω ^ 2))
            (g := fun ω ↦ 4 * (T n ω * Z n ω ^ 3) + Z n ω ^ 4)
            ((h4_T.add (i31.const_mul 4)).add (i22.const_mul 6)) ((i13.const_mul 4).add h4_Z),
          integral_add (f := fun ω ↦ T n ω ^ 4 + 4 * (T n ω ^ 3 * Z n ω))
            (g := fun ω ↦ 6 * (T n ω ^ 2 * Z n ω ^ 2))
            (h4_T.add (i31.const_mul 4)) (i22.const_mul 6),
          integral_add (f := fun ω ↦ T n ω ^ 4) (g := fun ω ↦ 4 * (T n ω ^ 3 * Z n ω))
            h4_T (i31.const_mul 4),
          integral_add (f := fun ω ↦ 4 * (T n ω * Z n ω ^ 3)) (g := fun ω ↦ Z n ω ^ 4)
            (i13.const_mul 4) h4_Z,
          integral_const_mul, integral_const_mul, integral_const_mul,
          h31, h13, h22, mul_zero, add_zero, zero_add]
        have hT2_nn : 0 ≤ ∫ ω, T n ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        have hZ2_nn : 0 ≤ ∫ ω, Z n ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        have hprod_le : (∫ ω, T n ω ^ 2 ∂P) * (∫ ω, Z n ω ^ 2 ∂P) ≤ (n : ℝ) * B₂ ^ 2 := by
          nlinarith [hZ2_le n]
        push_cast; nlinarith [hZ4_le n]
  have hT_eq : ∀ (n : ℕ) (ω : Ω),
      T n ω = (∑ k ∈ Finset.Icc 1 n, Y k ω) - ∫ ω', (∑ k ∈ Finset.Icc 1 n, Y k ω') ∂P :=
    fun n ω ↦ by
    have hsum_shift : ∀ ω₀, ∑ k ∈ Finset.range n, Y (k + 1) ω₀ = ∑ k ∈ Finset.Icc 1 n, Y k ω₀ :=
      fun ω₀ ↦ Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)
    have hint_sum : ∫ ω', (∑ k ∈ Finset.Icc 1 n, Y k ω') ∂P =
        ∑ k ∈ Finset.range n, ∫ ω', Y (k + 1) ω' ∂P := by
      rw [show (fun ω' ↦ ∑ k ∈ Finset.Icc 1 n, Y k ω') = ∑ k ∈ Finset.range n, Y (k + 1) by
        ext ω'; simp [hsum_shift ω'], integral_finset_sum_aux]
      intro k _; exact (integrable_pow_of_memLp_four (hmem (k + 1) (Nat.succ_pos k))).1
    simp only [T, Z, Finset.sum_sub_distrib, hsum_shift ω, hint_sum]
  have hae_eps : ∀ m : ℕ, ∀ᵐ ω ∂P,
      ∀ᶠ n in atTop, |T n ω / (n : ℝ)| < (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := fun m ↦ by
    let ε : ℝ := (1 : ℝ) / ((m + 1 : ℕ) : ℝ); have hε : 0 < ε := by positivity
    let K : ℝ := (3 * B₂ ^ 2 + C') / ε ^ 4; have hK_nn : 0 ≤ K := by positivity
    let E : ℕ → Set Ω := fun n ↦ {ω | ε ≤ |T n ω / (n : ℝ)|}
    have hE_le : ∀ n ≥ 1, P (E n) ≤ ENNReal.ofReal (K * (1 / (n : ℝ) ^ 2)) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hT4_int : Integrable (fun ω ↦ (T n ω / (n : ℝ)) ^ 4) P :=
        ((integrable_pow_of_memLp_four (hT_moments n).1).2.2.2.div_const ((n : ℝ) ^ 4)).congr
          (Eventually.of_forall fun ω ↦ by ring)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ by positivity : 0 ≤ᵐ[P] fun ω ↦ (T n ω / (n : ℝ)) ^ 4)
        hT4_int (ε ^ 4)
      have hset_eq : E n = {ω | ε ^ 4 ≤ (T n ω / (n : ℝ)) ^ 4} := by
        ext ω; simp only [E, mem_ofPred_eq]
        have habs4 : |T n ω / (n : ℝ)| ^ 4 = (T n ω / (n : ℝ)) ^ 4 := by
          have hsq : |T n ω / (n : ℝ)| ^ 4 = (|T n ω / (n : ℝ)| ^ 2) ^ 2 := by ring
          rw [hsq, sq_abs]; ring
        refine ⟨fun h ↦ habs4 ▸ pow_le_pow_left₀ hε.le h 4, fun h ↦ ?_⟩
        by_contra hlt; push Not at hlt
        have hp := pow_lt_pow_left₀ hlt (abs_nonneg _) (by decide : 4 ≠ 0); linarith
      rw [← hset_eq] at hmarkov
      have hint_bound : ∫ ω, (T n ω / (n : ℝ)) ^ 4 ∂P ≤ (3 * B₂ ^ 2 + C') * (1 / (n : ℝ) ^ 2) := by
        rw [show (fun ω ↦ (T n ω / (n : ℝ)) ^ 4) = fun ω ↦ T n ω ^ 4 / (n : ℝ) ^ 4 by ext ω; ring,
          integral_div, div_le_iff₀ (pow_pos hn_pos 4)]
        have h4 := (hT_moments n).2.2.2
        have hpow : (3 * B₂ ^ 2 + C') * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 4 =
            (3 * B₂ ^ 2 + C') * (n : ℝ) ^ 2 := by
          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp
        linarith
      have hreal_le : P.real (E n) ≤ K * (1 / (n : ℝ) ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hε 4)]; linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E n))]; exact ENNReal.ofReal_le_ofReal hreal_le
    have hsum_top : (∑' n, P (E n)) ≠ ∞ := by
      let b : ℕ → ℝ := fun n ↦ if n = 0 then 1 else K * (1 / (n : ℝ) ^ 2)
      have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ by dsimp only [b]; split_ifs <;> positivity
      have hb_summ : Summable b := by
        rw [← summable_nat_add_iff 1]
        exact (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left
          K).congr fun n ↦ by simp [b]
      have hle_b : ∀ n, P (E n) ≤ ENNReal.ofReal (b n) := fun n ↦ by
        cases n with
        | zero => simp only [b, ↓reduceIte, ENNReal.ofReal_one]; exact prob_le_one
        | succ n => simpa [b] using hE_le (n + 1) (Nat.succ_pos n)
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_b)
      rw [← ENNReal.ofReal_tsum_of_nonneg hb_nn hb_summ]; exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum_top] with ω hω
    filter_upwards [hω] with n hn; change |T n ω / (n : ℝ)| < ε; simpa [E, not_le] using hn
  filter_upwards [ae_all_iff.2 hae_eps] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, ← hT_eq n ω]; refine (hN n hn).trans ?_
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  rw [div_lt_iff₀ hm1_pos, ← div_lt_iff₀' hε]; push_cast; linarith

/-- **Theorem 5.6**: uniformly bounded fourth central moments and
Cesàro convergence of `D(f_{k-1} ‖ g)` to `I` imply almost-sure convergence under `P_1`. -/
theorem thm_KLDiverConv {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hmodel : IsExplodingChangePointModel P_inf P_nu μ X g f)
    {C : ℝ}
    (hmem : ∀ k ≥ 1, MemLp (fun ω ↦ Real.log (f (k - 1) (X k ω) / g (X k ω))) 4 (P_nu 1))
    (hbound : ∀ k ≥ 1,
      ∫ ω, (Real.log (f (k - 1) (X k ω) / g (X k ω)) -
        InformationTheory.densityKLDiv μ (f (k - 1)) g) ^ 4 ∂P_nu 1 ≤ C)
    {I : ℝ}
    (hkl_conv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ∑ k ∈ Finset.Icc 1 n, InformationTheory.densityKLDiv μ (f (k - 1)) g) atTop (nhds I)) :
    ∀ᵐ ω ∂P_nu 1,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.Icc 1 n, Real.log (f (k - 1) (X k ω) / g (X k ω))) atTop (nhds I) := by
  have hmlr_all : ∀ k : ℕ, MLRDominates μ g (f k) := hmodel.mlr_g_f
  obtain ⟨_, hP_nu_prob, hX_meas, hmlr0, _, _, _, hind_nu, _, hpost⟩ :=
    isExplodingChangePointModel_iff.mp hmodel
  have : SigmaFinite μ := hmlr0.sigmaFinite
  let _ : IsProbabilityMeasure (P_nu 1) := hP_nu_prob 1 le_rfl
  have hg_meas : Measurable g := hmlr0.measurable_left
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ (hmlr_all k).measurable_right
  have hf_nn : ∀ k x, 0 ≤ f k x := fun k x ↦ (hmlr_all k).nonneg_right x
  let Y : ℕ → Ω → ℝ := fun k ω ↦ Real.log (f (k - 1) (X k ω) / g (X k ω))
  have hY_indep : iIndepFun (fun k ↦ Y (k + 1)) (P_nu 1) :=
    (hind_nu 1 le_rfl).comp (fun k x ↦ Real.log (f k x / g x))
      fun k ↦ Real.measurable_log.comp ((hf_meas k).div hg_meas)
  have hY_mean : ∀ k ≥ 1,
      ∫ ω, Y k ω ∂P_nu 1 = InformationTheory.densityKLDiv μ (f (k - 1)) g := fun k hk ↦ by
    dsimp only [Y]
    rw [InformationTheory.densityKLDiv_def]
    have hq_meas : Measurable (fun x ↦ Real.log (f (k - 1) x / g x)) :=
      Real.measurable_log.comp ((hf_meas (k - 1)).div hg_meas)
    rw [← integral_map (hX_meas k hk).aemeasurable hq_meas.aestronglyMeasurable,
      hpost 1 le_rfl k hk hk,
      integral_withDensity_eq_integral_toReal_smul (hf_meas (k - 1)).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1 with x; rw [ENNReal.toReal_ofReal (hf_nn (k - 1) x), smul_eq_mul]
  have hbound' : ∀ k ≥ 1, ∫ ω, (Y k ω - ∫ ω', Y k ω' ∂P_nu 1) ^ 4 ∂P_nu 1 ≤ C := fun k hk ↦ by
    rw [hY_mean k hk]; exact hbound k hk
  filter_upwards [lem_cantelli hY_indep hmem hbound'] with ω hω
  have heq_fn : (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, Y k ω) =
      (fun n : ℕ ↦
        (((∑ k ∈ Finset.Icc 1 n, Y k ω) - ∫ ω', (∑ k ∈ Finset.Icc 1 n, Y k ω') ∂P_nu 1) / (n : ℝ)) +
        (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, InformationTheory.densityKLDiv μ (f (k - 1)) g) := by
    ext n
    have hint_sum : ∫ ω', (∑ k ∈ Finset.Icc 1 n, Y k ω') ∂P_nu 1 =
        ∑ k ∈ Finset.Icc 1 n, InformationTheory.densityKLDiv μ (f (k - 1)) g := by
      rw [show (fun ω' ↦ ∑ k ∈ Finset.Icc 1 n, Y k ω') = ∑ k ∈ Finset.Icc 1 n, Y k by
        ext ω'; simp, integral_finset_sum_aux]
      · exact Finset.sum_congr rfl fun k hk ↦ hY_mean k (Finset.mem_Icc.mp hk).1
      · intro k hk; exact (integrable_pow_of_memLp_four (hmem k (Finset.mem_Icc.mp hk).1)).1
    rw [hint_sum]; ring
  rw [heq_fn]; simpa using hω.add hkl_conv

/-- **Theorem 5.6 (density-moment formulation)** (, Eqs. 560–561):
states the fourth-moment integrability and uniform fourth central moment bound directly under the
post-change densities `f k` (`X_{k+1} ~ f k`). -/
theorem thm_KLDiverConv_of_density {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hmodel : IsExplodingChangePointModel P_inf P_nu μ X g f)
    {C : ℝ}
    (hmem : ∀ k : ℕ, Integrable (fun x ↦ (Real.log (f k x / g x)) ^ 4)
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f k x))))
    (hbound : ∀ k : ℕ, ∫ x, (Real.log (f k x / g x) -
      InformationTheory.densityKLDiv μ (f k) g) ^ 4
      ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f k x))) ≤ C)
    {I : ℝ}
    (hkl_conv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ∑ k ∈ Finset.Icc 1 n, InformationTheory.densityKLDiv μ (f (k - 1)) g) atTop (nhds I)) :
    ∀ᵐ ω ∂P_nu 1,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.Icc 1 n, Real.log (f (k - 1) (X k ω) / g (X k ω))) atTop (nhds I) := by
  have hmlr_all : ∀ k : ℕ, MLRDominates μ g (f k) := hmodel.mlr_g_f
  obtain ⟨_, hP_nu_prob, hX_meas, hmlr0, _, _, _, _, _, hpost⟩ :=
    isExplodingChangePointModel_iff.mp hmodel
  have hg_meas : Measurable g := hmlr0.measurable_left
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ (hmlr_all k).measurable_right
  have hmem' : ∀ k ≥ 1,
      MemLp (fun ω ↦ Real.log (f (k - 1) (X k ω) / g (X k ω))) 4 (P_nu 1) := by
    intro k hk
    have hq_meas : Measurable (fun x ↦ Real.log (f (k - 1) x / g x)) :=
      Real.measurable_log.comp ((hf_meas (k - 1)).div hg_meas)
    have hpow_int : Integrable (fun ω ↦ (Real.log (f (k - 1) (X k ω) / g (X k ω))) ^ 4)
        (P_nu 1) := by
      refine (integrable_map_measure (hq_meas.pow_const 4).aestronglyMeasurable
        (hX_meas k hk).aemeasurable).mp ?_
      rw [hpost 1 le_rfl k hk hk]
      exact hmem (k - 1)
    refine (integrable_norm_rpow_iff (hq_meas.comp (hX_meas k hk)).aestronglyMeasurable
      (by norm_num) (by norm_num)).mp ?_
    refine hpow_int.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, ENNReal.toReal_ofNat,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (Even.pow_abs (by decide : Even 4) _).symm
  have hbound' : ∀ k ≥ 1,
      ∫ ω, (Real.log (f (k - 1) (X k ω) / g (X k ω)) -
        InformationTheory.densityKLDiv μ (f (k - 1)) g) ^ 4 ∂P_nu 1 ≤ C := by
    intro k hk
    have hq_meas : Measurable (fun x ↦ (Real.log (f (k - 1) x / g x) -
        InformationTheory.densityKLDiv μ (f (k - 1)) g) ^ 4) :=
      ((Real.measurable_log.comp ((hf_meas (k - 1)).div hg_meas)).sub measurable_const).pow_const 4
    rw [← integral_map (hX_meas k hk).aemeasurable hq_meas.aestronglyMeasurable,
      hpost 1 le_rfl k hk hk]
    exact hbound (k - 1)
  exact thm_KLDiverConv hmodel hmem' hbound' hkl_conv

end Section5_4

end Papers.arxiv_2303_02324
