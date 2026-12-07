module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Vatedka, Venkat Chandar, Aslan
   Tchamkerten, "Local Decoding in Distributed Compression", arXiv:2204.07518 (v1),
   https://arxiv.org/abs/2204.07518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07518.SlepianWolfConverse

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Slepian–Wolf Theorem: Joint Typicality and Achievability (Section II.A, Theorem 1)

Complete formalization of the exponential-error achievability part of Theorem 1
(, Section II.A, lines 117–129) of *Random Access in Distributed Source
Coding* (`arXiv:2204.07518v1`):
- Two-sided tilted-MGF exponential concentration bounds for empirical log-probabilities and joint
  typicality (`exists_two_sided_typical_error_exponent`, `jointTypicalSet`).
- Random binning expectation and existence of deterministic encoders/decoders
  (`exists_slepian_wolf_block_code_of_ge`, `exists_slepian_wolf_block_code`,
  `slepian_wolf_achievability`).
- Combined **Theorem 1** (`theorem_slepian_wolf`, ).
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

/-! ### Theorem 1(b): Joint typicality and exponential-error Slepian–Wolf achievability -/

section SlepianWolfAchievability

variable {𝒳 𝒴 α : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype α]

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma exists_two_sided_typical_error_exponent (q : PMF α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : ℝ, 0 < E ∧ E ≤ 1 ∧ ∀ n : ℕ,
      (∑ z : Fin n → α,
        if (PMF.pi (fun _ : Fin n ↦ q) z).toReal <
            (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q + δ)) then
          (PMF.pi (fun _ : Fin n ↦ q) z).toReal
        else 0) ≤ (2 : ℝ) ^ (-E * (n : ℝ)) ∧
      (∑ z : Fin n → α,
        if (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q - δ)) <
            (PMF.pi (fun _ : Fin n ↦ q) z).toReal then
          (PMF.pi (fun _ : Fin n ↦ q) z).toReal
        else 0) ≤ (2 : ℝ) ^ (-E * (n : ℝ)) := by
  classical
  let S : Finset α := Finset.univ.filter (fun x : α ↦ q x ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := q.support_nonempty
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, (q.mem_support_iff x₀).mp hx₀⟩⟩
  have hqx_pos : ∀ x ∈ S, 0 < (q x).toReal := fun x hx ↦
    ENNReal.toReal_pos (Finset.mem_filter.mp hx).2 (q.apply_ne_top x)
  have hqx_le1 : ∀ x ∈ S, (q x).toReal ≤ 1 := fun x _ ↦
    ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x)
  let L : α → ℝ := fun x ↦ -Real.log (q x).toReal
  have hL_nn : ∀ x ∈ S, 0 ≤ L x := fun x hx ↦
    neg_nonneg.mpr (Real.log_nonpos (hqx_pos x hx).le (hqx_le1 x hx))
  have hsum_q : ∑ x ∈ S, (q x).toReal = 1 := by
    rw [← q.sum_toReal_eq_one]
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      have hqx0 : q x = 0 := by simpa [S] using hx
      simp [hqx0]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum_L : ∑ x ∈ S, (q x).toReal * L x = Real.log 2 * pmfEntropyBase 2 q := by
    rw [pmfEntropyBase_def, show Real.log (2 : ℕ) = Real.log 2 by norm_num,
      mul_div_cancel₀ _ hlog2_pos.ne']
    have hcongr : ∀ x ∈ S, (q x).toReal * L x = Real.negMulLog (q x).toReal := fun x _ ↦ by
      rw [Real.negMulLog_def]; dsimp only [L]; ring
    rw [Finset.sum_congr rfl hcongr]
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      have hqx0 : q x = 0 := by simpa [S] using hx
      simp [hqx0]
  let Lmax : ℝ := S.sup' hS_ne L + 1
  have hLmax_ge1 : 1 ≤ Lmax := by
    obtain ⟨x₀, hx₀⟩ := id hS_ne
    have : 0 ≤ S.sup' hS_ne L := (hL_nn x₀ hx₀).trans (Finset.le_sup' L hx₀)
    linarith
  let C : ℝ := ∑ x ∈ S, (q x).toReal * L x ^ 2
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun x hx ↦ mul_nonneg (hqx_pos x hx).le (sq_nonneg _)
  let lam : ℝ := min (1 / (2 * Lmax)) (δ * Real.log 2 / (2 * (C + 1)))
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlamL_le1 : ∀ (s : ℝ), |s| = 1 → ∀ x ∈ S, |s * lam * L x| ≤ 1 := fun s hs x hx ↦ by
    rw [mul_assoc, abs_mul, hs, one_mul, abs_of_nonneg (mul_nonneg hlam_pos.le (hL_nn x hx))]
    calc
      lam * L x ≤ (1 / (2 * Lmax)) * Lmax :=
        mul_le_mul (min_le_left _ _) ((Finset.le_sup' L hx).trans (by linarith))
          (hL_nn x hx) (by positivity)
      _ = 1 / 2 := by field_simp [show Lmax ≠ 0 by linarith]
      _ ≤ 1 := by norm_num
  have hmgf_le : ∀ (s : ℝ), |s| = 1 →
      ∑ x ∈ S, (q x).toReal ^ (1 - s * lam) ≤
        Real.exp (s * lam * (Real.log 2 * pmfEntropyBase 2 q) + lam ^ 2 * C) := fun s hs ↦ by
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
    have hterm : ∀ x ∈ S, (q x).toReal ^ (1 - s * lam) ≤
        (q x).toReal + s * lam * ((q x).toReal * L x) + lam ^ 2 * ((q x).toReal * L x ^ 2) := by
      intro x hx
      have hpos := hqx_pos x hx
      have hrpow : (q x).toReal ^ (1 - s * lam) = (q x).toReal * Real.exp (s * lam * L x) := by
        rw [Real.rpow_def_of_pos hpos,
          show Real.log (q x).toReal * (1 - s * lam) = Real.log (q x).toReal + s * lam * L x by
            dsimp only [L]; ring, Real.exp_add, Real.exp_log hpos]
      have hexp_b := (abs_sub_le_iff.mp (Real.abs_exp_sub_one_sub_id_le (hlamL_le1 s hs x hx))).1
      rw [hrpow]
      calc
        (q x).toReal * Real.exp (s * lam * L x)
          ≤ (q x).toReal * (1 + s * lam * L x + (s * lam * L x) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hpos.le
        _ = (q x).toReal + s * lam * ((q x).toReal * L x) +
              (s ^ 2) * lam ^ 2 * ((q x).toReal * L x ^ 2) := by ring
        _ = (q x).toReal + s * lam * ((q x).toReal * L x) +
              lam ^ 2 * ((q x).toReal * L x ^ 2) := by rw [hs2, one_mul]
    calc
      ∑ x ∈ S, (q x).toReal ^ (1 - s * lam)
        ≤ ∑ x ∈ S, ((q x).toReal + s * lam * ((q x).toReal * L x) +
            lam ^ 2 * ((q x).toReal * L x ^ 2)) := Finset.sum_le_sum hterm
      _ = (∑ x ∈ S, (q x).toReal) + s * lam * (∑ x ∈ S, (q x).toReal * L x) +
            lam ^ 2 * (∑ x ∈ S, (q x).toReal * L x ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 1 + (s * lam * (Real.log 2 * pmfEntropyBase 2 q) + lam ^ 2 * C) := by
          rw [hsum_q, hsum_L]; dsimp only [C]; ring
      _ ≤ Real.exp (s * lam * (Real.log 2 * pmfEntropyBase 2 q) + lam ^ 2 * C) := by
          linarith [Real.add_one_le_exp
            (s * lam * (Real.log 2 * pmfEntropyBase 2 q) + lam ^ 2 * C)]
  let E₀ : ℝ := lam * δ / 2
  have hE₀_pos : 0 < E₀ := by positivity
  let E : ℝ := min E₀ 1
  have hE_pos : 0 < E := lt_min hE₀_pos zero_lt_one
  have hE_le1 : E ≤ 1 := min_le_right _ _
  have hlamC : lam * C ≤ δ * Real.log 2 / 2 := by
    calc
      lam * C ≤ lam * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
      _ ≤ (δ * Real.log 2 / (2 * (C + 1))) * (C + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = δ * Real.log 2 / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
  have hbase_le : ∀ (s : ℝ), |s| = 1 →
      (2 : ℝ) ^ (-s * lam * (pmfEntropyBase 2 q + s * δ)) *
        (∑ x ∈ S, (q x).toReal ^ (1 - s * lam)) ≤ (2 : ℝ) ^ (-E) := fun s hs ↦ by
    have hs2 : s * s = 1 := by
      have : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      linarith [sq s]
    have h2pow : (2 : ℝ) ^ (-s * lam * (pmfEntropyBase 2 q + s * δ)) =
        Real.exp (Real.log 2 * (-s * lam * (pmfEntropyBase 2 q + s * δ))) :=
      Real.rpow_def_of_pos (by norm_num) _
    have hexp_arg : Real.log 2 * (-s * lam * (pmfEntropyBase 2 q + s * δ)) +
        (s * lam * (Real.log 2 * pmfEntropyBase 2 q) + lam ^ 2 * C) ≤ Real.log 2 * (-E) := by
      have h1 : Real.log 2 * (-s * lam * (pmfEntropyBase 2 q + s * δ)) +
          (s * lam * (Real.log 2 * pmfEntropyBase 2 q) + lam ^ 2 * C) =
          -lam * ((s * s) * δ * Real.log 2 - lam * C) := by ring
      rw [hs2, one_mul] at h1
      have h2 : -lam * (δ * Real.log 2 - lam * C) ≤ -lam * (δ * Real.log 2 / 2) := by nlinarith
      have h3 : -lam * (δ * Real.log 2 / 2) = Real.log 2 * (-E₀) := by dsimp only [E₀]; ring
      have h4 : Real.log 2 * (-E₀) ≤ Real.log 2 * (-E) :=
        mul_le_mul_of_nonneg_left (neg_le_neg (min_le_left _ _)) hlog2_pos.le
      linarith
    calc
      (2 : ℝ) ^ (-s * lam * (pmfEntropyBase 2 q + s * δ)) *
          (∑ x ∈ S, (q x).toReal ^ (1 - s * lam))
        ≤ Real.exp (Real.log 2 * (-s * lam * (pmfEntropyBase 2 q + s * δ))) *
            Real.exp (s * lam * (Real.log 2 * pmfEntropyBase 2 q) + lam ^ 2 * C) := by
          rw [h2pow]; exact mul_le_mul_of_nonneg_left (hmgf_le s hs) (Real.exp_pos _).le
      _ = Real.exp (Real.log 2 * (-s * lam * (pmfEntropyBase 2 q + s * δ)) +
            (s * lam * (Real.log 2 * pmfEntropyBase 2 q) + lam ^ 2 * C)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log 2 * (-E)) := Real.exp_le_exp.mpr hexp_arg
      _ = (2 : ℝ) ^ (-E) := (Real.rpow_def_of_pos (by norm_num) (-E)).symm
  refine ⟨E, hE_pos, hE_le1, fun n ↦ ?_⟩
  let Q := PMF.pi (fun _ : Fin n ↦ q)
  have htail : ∀ (s : ℝ), |s| = 1 →
      (∑ z : Fin n → α,
        if (Q z).toReal ^ s < ((2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q + s * δ))) ^ s then
          (Q z).toReal
        else 0) ≤ (2 : ℝ) ^ (-E * (n : ℝ)) := fun s hs ↦ by
    have hterm_le : ∀ z : Fin n → α,
        (if (Q z).toReal ^ s < ((2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q + s * δ))) ^ s then
          (Q z).toReal
        else 0) ≤
        (2 : ℝ) ^ (-s * lam * (n : ℝ) * (pmfEntropyBase 2 q + s * δ)) *
          if ∀ u : Fin n, z u ∈ S then ∏ u : Fin n, (q (z u)).toReal ^ (1 - s * lam) else 0 := by
      intro z
      split_ifs with hlt hzS
      · rcases eq_or_ne (Q z) 0 with hQz0 | hQz_ne
        · simp only [hQz0, ENNReal.toReal_zero]
          exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
        · have hqz_pos : 0 < (Q z).toReal := ENNReal.toReal_pos hQz_ne (Q.apply_ne_top z)
          have hqz_slam :
              (Q z).toReal ^ (s * lam) ≤
                (2 : ℝ) ^ (-s * lam * (n : ℝ) * (pmfEntropyBase 2 q + s * δ)) := by
            calc
              (Q z).toReal ^ (s * lam) = ((Q z).toReal ^ s) ^ lam := Real.rpow_mul hqz_pos.le s lam
              _ ≤ (((2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q + s * δ))) ^ s) ^ lam :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hqz_pos.le s) hlt.le hlam_pos.le
              _ = (2 : ℝ) ^ (-s * lam * (n : ℝ) * (pmfEntropyBase 2 q + s * δ)) := by
                  rw [← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _),
                    ← Real.rpow_mul (by norm_num)]
                  congr 1; ring
          have hqz_1slam :
              (Q z).toReal ^ (1 - s * lam) = ∏ u : Fin n, (q (z u)).toReal ^ (1 - s * lam) := by
            have hprod : (Q z).toReal = ∏ u : Fin n, (q (z u)).toReal := by
              rw [PMF.pi_apply, ENNReal.toReal_prod]
            rw [hprod]
            exact finset_prod_rpow Finset.univ (fun u ↦ (q (z u)).toReal)
              (fun _ _ ↦ ENNReal.toReal_nonneg) (1 - s * lam)
          calc
            (Q z).toReal = (Q z).toReal ^ ((1 - s * lam) + s * lam) := by
              rw [sub_add_cancel, Real.rpow_one]
            _ = (Q z).toReal ^ (1 - s * lam) * (Q z).toReal ^ (s * lam) :=
              Real.rpow_add hqz_pos _ _
            _ ≤ (∏ u : Fin n, (q (z u)).toReal ^ (1 - s * lam)) *
                  (2 : ℝ) ^ (-s * lam * (n : ℝ) * (pmfEntropyBase 2 q + s * δ)) := by
                rw [hqz_1slam]
                exact mul_le_mul_of_nonneg_left hqz_slam
                  (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
            _ = (2 : ℝ) ^ (-s * lam * (n : ℝ) * (pmfEntropyBase 2 q + s * δ)) *
                  ∏ u : Fin n, (q (z u)).toReal ^ (1 - s * lam) := mul_comm _ _
      · have hQz0 : Q z = 0 := by
          push Not at hzS
          obtain ⟨u, hu⟩ := hzS
          have hqu0 : q (z u) = 0 := by simpa [S] using hu
          rw [PMF.pi_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ u) hqu0
        simp [hQz0]
      · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
      · simp
    have hsum_all :
        (∑ z : Fin n → α,
          if ∀ u : Fin n, z u ∈ S then ∏ u : Fin n, (q (z u)).toReal ^ (1 - s * lam) else 0) =
          (∑ x ∈ S, (q x).toReal ^ (1 - s * lam)) ^ n := by
      have hpi : (∑ z ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          ∏ u : Fin n, (q (z u)).toReal ^ (1 - s * lam)) =
          (∑ x ∈ S, (q x).toReal ^ (1 - s * lam)) ^ n :=
        (Finset.sum_pow' S (fun x ↦ (q x).toReal ^ (1 - s * lam)) n).symm
      rw [← hpi, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext z; simp [Fintype.mem_piFinset]
    have hpow2 : (2 : ℝ) ^ (-s * lam * (n : ℝ) * (pmfEntropyBase 2 q + s * δ)) =
        ((2 : ℝ) ^ (-s * lam * (pmfEntropyBase 2 q + s * δ))) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hpowE : ((2 : ℝ) ^ (-E)) ^ n = (2 : ℝ) ^ (-E * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc
      (∑ z : Fin n → α,
        if (Q z).toReal ^ s < ((2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q + s * δ))) ^ s then
          (Q z).toReal
        else 0)
        ≤ ∑ z : Fin n → α,
            ((2 : ℝ) ^ (-s * lam * (n : ℝ) * (pmfEntropyBase 2 q + s * δ)) *
              if ∀ u : Fin n, z u ∈ S then ∏ u : Fin n, (q (z u)).toReal ^ (1 - s * lam)
              else 0) := Finset.sum_le_sum fun z _ ↦ hterm_le z
      _ = ((2 : ℝ) ^ (-s * lam * (pmfEntropyBase 2 q + s * δ)) *
            (∑ x ∈ S, (q x).toReal ^ (1 - s * lam))) ^ n := by
          rw [← Finset.mul_sum, hsum_all, hpow2, mul_pow]
      _ ≤ ((2 : ℝ) ^ (-E)) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _))
            (hbase_le s hs) n
      _ = (2 : ℝ) ^ (-E * (n : ℝ)) := hpowE
  constructor
  · refine (Finset.sum_le_sum fun z _ ↦ ?_).trans (htail 1 (by simp))
    change (if (Q z).toReal < (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q + δ)) then
        (Q z).toReal else 0) ≤
      if (Q z).toReal ^ (1 : ℝ) <
          ((2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q + (1 : ℝ) * δ))) ^ (1 : ℝ) then
        (Q z).toReal else 0
    simp only [one_mul, Real.rpow_one]
    exact le_rfl
  · refine (Finset.sum_le_sum fun z _ ↦ ?_).trans (htail (-1) (by simp))
    change (if (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q - δ)) < (Q z).toReal then
        (Q z).toReal else 0) ≤
      if (Q z).toReal ^ (-1 : ℝ) <
          ((2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q + (-1 : ℝ) * δ))) ^ (-1 : ℝ) then
        (Q z).toReal else 0
    have hsub : pmfEntropyBase 2 q - δ = pmfEntropyBase 2 q + (-1 : ℝ) * δ := by ring
    rw [hsub]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; refine h2 ?_
      have hpos : 0 < (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 q + (-1 : ℝ) * δ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      exact (inv_lt_inv₀ (hpos.trans h1) hpos).mpr h1
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- Jointly typical set $T_n(\delta) \subseteq \mathcal{X}^n \times \mathcal{Y}^n$ for
Slepian–Wolf random-binning achievability. -/
def jointTypicalSet (p : PMF (𝒳 × 𝒴)) (n : ℕ) (δ : ℝ) : Finset (Fin n → 𝒳 × 𝒴) := by
  classical
  exact Finset.univ.filter fun xy : Fin n → 𝒳 × 𝒴 ↦
    (2 : ℝ) ^ (-(n : ℝ) * (jointEntropy p + δ)) ≤
      (PMF.pi (fun _ : Fin n ↦ p) xy).toReal ∧
    (PMF.pi (fun _ : Fin n ↦ marginalX p) (fun i ↦ (xy i).1)).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * (entropyX p - δ)) ∧
    (PMF.pi (fun _ : Fin n ↦ marginalY p) (fun i ↦ (xy i).2)).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * (entropyY p - δ))

private lemma card_jointTypicalSet_le (p : PMF (𝒳 × 𝒴)) (n : ℕ) (δ : ℝ) :
    ((jointTypicalSet p n δ).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ)) := by
  classical
  let T := jointTypicalSet p n δ
  let thresh : ℝ := (2 : ℝ) ^ (-(n : ℝ) * (jointEntropy p + δ))
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by norm_num) _
  have hsum_le1 : ∑ xy ∈ T, (PMF.pi (fun _ : Fin n ↦ p) xy).toReal ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
      (PMF.pi (fun _ : Fin n ↦ p)).sum_toReal_eq_one
  have hcard_mul : (T.card : ℝ) * thresh ≤ 1 :=
    (by simp [nsmul_eq_mul] : (T.card : ℝ) * thresh = ∑ _xy ∈ T, thresh).trans_le
      ((Finset.sum_le_sum fun xy hxy ↦ (Finset.mem_filter.mp hxy).2.1).trans hsum_le1)
  have hinv : thresh⁻¹ = (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ)) := by
    dsimp only [thresh]; rw [← Real.rpow_neg (by norm_num), neg_mul, neg_neg]
  calc
    (T.card : ℝ) = ((T.card : ℝ) * thresh) * thresh⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hthresh_pos.ne', mul_one]
    _ ≤ 1 * thresh⁻¹ := mul_le_mul_of_nonneg_right hcard_mul (inv_nonneg.mpr hthresh_pos.le)
    _ = (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ)) := by rw [one_mul, hinv]

private lemma card_jointTypicalSet_fiberY_le [DecidableEq 𝒳] [DecidableEq 𝒴]
    (p : PMF (𝒳 × 𝒴)) (n : ℕ) (δ : ℝ) (y : Fin n → 𝒴) :
    ((Finset.univ.filter (fun x : Fin n → 𝒳 ↦
      (fun i ↦ (x i, y i)) ∈ jointTypicalSet p n δ)).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ)) := by
  let F := Finset.univ.filter (fun x : Fin n → 𝒳 ↦
    (fun i ↦ (x i, y i)) ∈ jointTypicalSet p n δ)
  change (F.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ))
  rcases F.eq_empty_or_nonempty with hF0 | ⟨x₀, hx₀⟩
  · rw [hF0, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (by norm_num) _
  · have hx₀_mem := (Finset.mem_filter.mp hx₀).2
    have hy_le : (PMF.pi (fun _ : Fin n ↦ marginalY p) y).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (entropyY p - δ)) := by
      unfold jointTypicalSet at hx₀_mem
      exact (Finset.mem_filter.mp hx₀_mem).2.2.2
    let thresh : ℝ := (2 : ℝ) ^ (-(n : ℝ) * (jointEntropy p + δ))
    have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by norm_num) _
    have hsum_le : ∑ x ∈ F, (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (entropyY p - δ)) :=
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
        (sum_pi_fst_eq_pi_marginalY p n y)).trans hy_le
    have hcard_mul : (F.card : ℝ) * thresh ≤ (2 : ℝ) ^ (-(n : ℝ) * (entropyY p - δ)) :=
      (by simp [nsmul_eq_mul] : (F.card : ℝ) * thresh = ∑ _x ∈ F, thresh).trans_le
        ((Finset.sum_le_sum fun x hx ↦ by
          have hmem := (Finset.mem_filter.mp hx).2
          unfold jointTypicalSet at hmem
          exact (Finset.mem_filter.mp hmem).2.1).trans hsum_le)
    have hinv : thresh⁻¹ = (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ)) := by
      dsimp only [thresh]; rw [← Real.rpow_neg (by norm_num), neg_mul, neg_neg]
    calc
      (F.card : ℝ) = ((F.card : ℝ) * thresh) * thresh⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hthresh_pos.ne', mul_one]
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (entropyY p - δ)) * thresh⁻¹ :=
        mul_le_mul_of_nonneg_right hcard_mul (inv_nonneg.mpr hthresh_pos.le)
      _ = (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ)) := by
        rw [hinv, ← Real.rpow_add (by norm_num), condEntropyXGivenY_def]
        congr 1; ring

private lemma card_jointTypicalSet_fiberX_le [DecidableEq 𝒳] [DecidableEq 𝒴]
    (p : PMF (𝒳 × 𝒴)) (n : ℕ) (δ : ℝ) (x : Fin n → 𝒳) :
    ((Finset.univ.filter (fun y : Fin n → 𝒴 ↦
      (fun i ↦ (x i, y i)) ∈ jointTypicalSet p n δ)).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ)) := by
  let F := Finset.univ.filter (fun y : Fin n → 𝒴 ↦
    (fun i ↦ (x i, y i)) ∈ jointTypicalSet p n δ)
  change (F.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ))
  rcases F.eq_empty_or_nonempty with hF0 | ⟨y₀, hy₀⟩
  · rw [hF0, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (by norm_num) _
  · have hy₀_mem := (Finset.mem_filter.mp hy₀).2
    have hx_le : (PMF.pi (fun _ : Fin n ↦ marginalX p) x).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (entropyX p - δ)) := by
      unfold jointTypicalSet at hy₀_mem
      exact (Finset.mem_filter.mp hy₀_mem).2.2.1
    let thresh : ℝ := (2 : ℝ) ^ (-(n : ℝ) * (jointEntropy p + δ))
    have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by norm_num) _
    have hsum_le : ∑ y ∈ F, (PMF.pi (fun _ : Fin n ↦ p) (fun i ↦ (x i, y i))).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (entropyX p - δ)) :=
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
        (sum_pi_snd_eq_pi_marginalX p n x)).trans hx_le
    have hcard_mul : (F.card : ℝ) * thresh ≤ (2 : ℝ) ^ (-(n : ℝ) * (entropyX p - δ)) :=
      (by simp [nsmul_eq_mul] : (F.card : ℝ) * thresh = ∑ _y ∈ F, thresh).trans_le
        ((Finset.sum_le_sum fun y hy ↦ by
          have hmem := (Finset.mem_filter.mp hy).2
          unfold jointTypicalSet at hmem
          exact (Finset.mem_filter.mp hmem).2.1).trans hsum_le)
    have hinv : thresh⁻¹ = (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ)) := by
      dsimp only [thresh]; rw [← Real.rpow_neg (by norm_num), neg_mul, neg_neg]
    calc
      (F.card : ℝ) = ((F.card : ℝ) * thresh) * thresh⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hthresh_pos.ne', mul_one]
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (entropyX p - δ)) * thresh⁻¹ :=
        mul_le_mul_of_nonneg_right hcard_mul (inv_nonneg.mpr hthresh_pos.le)
      _ = (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ)) := by
        rw [hinv, ← Real.rpow_add (by norm_num), condEntropyYGivenX_def]
        congr 1; ring

private lemma exists_jointTypicalSet_compl_error_exponent [DecidableEq 𝒳] [DecidableEq 𝒴]
    (p : PMF (𝒳 × 𝒴)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ,
      (∑ xy : Fin n → 𝒳 × 𝒴,
        if xy ∉ jointTypicalSet p n δ then (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) ≤
        3 * (2 : ℝ) ^ (-E * (n : ℝ)) := by
  classical
  obtain ⟨E₁, hE₁_pos, _, hE₁⟩ := exists_two_sided_typical_error_exponent p hδ
  obtain ⟨E₂, hE₂_pos, _, hE₂⟩ := exists_two_sided_typical_error_exponent (marginalX p) hδ
  obtain ⟨E₃, hE₃_pos, _, hE₃⟩ := exists_two_sided_typical_error_exponent (marginalY p) hδ
  let E := min E₁ (min E₂ E₃)
  have hE_pos : 0 < E := lt_min hE₁_pos (lt_min hE₂_pos hE₃_pos)
  refine ⟨E, hE_pos, fun n ↦ ?_⟩
  have hite_nn : ∀ (P : Prop) [Decidable P] (x : ℝ≥0∞), 0 ≤ (if P then x.toReal else 0) :=
    fun P _ x ↦ by split_ifs <;> positivity
  have hunion : ∀ xy : Fin n → 𝒳 × 𝒴,
      (if xy ∉ jointTypicalSet p n δ then (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) ≤
        (if (PMF.pi (fun _ : Fin n ↦ p) xy).toReal <
            (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p + δ)) then
          (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) +
        (if (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 (marginalX p) - δ)) <
            (PMF.pi (fun _ : Fin n ↦ marginalX p) (fun i ↦ (xy i).1)).toReal then
          (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) +
        (if (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 (marginalY p) - δ)) <
            (PMF.pi (fun _ : Fin n ↦ marginalY p) (fun i ↦ (xy i).2)).toReal then
          (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) := fun xy ↦ by
    have hnn1 := hite_nn ((PMF.pi (fun _ : Fin n ↦ p) xy).toReal <
      (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p + δ))) (PMF.pi (fun _ : Fin n ↦ p) xy)
    have hnn2 := hite_nn ((2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 (marginalX p) - δ)) <
      (PMF.pi (fun _ : Fin n ↦ marginalX p) (fun i ↦ (xy i).1)).toReal)
      (PMF.pi (fun _ : Fin n ↦ p) xy)
    have hnn3 := hite_nn ((2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 (marginalY p) - δ)) <
      (PMF.pi (fun _ : Fin n ↦ marginalY p) (fun i ↦ (xy i).2)).toReal)
      (PMF.pi (fun _ : Fin n ↦ p) xy)
    by_cases hmem : xy ∈ jointTypicalSet p n δ
    · simp only [hmem, not_true_eq_false, ↓reduceIte]; linarith
    · simp only [hmem, not_false_eq_true, ↓reduceIte]
      by_cases h1 : (PMF.pi (fun _ : Fin n ↦ p) xy).toReal <
          (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p + δ))
      · simp only [h1, ↓reduceIte]; linarith
      · by_cases h2 : (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 (marginalX p) - δ)) <
            (PMF.pi (fun _ : Fin n ↦ marginalX p) (fun i ↦ (xy i).1)).toReal
        · simp only [h2, ↓reduceIte]; linarith
        · have h3 : (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 (marginalY p) - δ)) <
              (PMF.pi (fun _ : Fin n ↦ marginalY p) (fun i ↦ (xy i).2)).toReal := by
            by_contra h3
            apply hmem
            unfold jointTypicalSet
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ xy, not_lt.mp h1,
              not_lt.mp h2, not_lt.mp h3⟩
          simp only [h3, ↓reduceIte]; linarith
  have hsum := Finset.sum_le_sum fun xy (_ : xy ∈ Finset.univ) ↦ hunion xy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hfst := sum_pi_indicator_fst p n (fun x : Fin n → 𝒳 ↦
    (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 (marginalX p) - δ)) <
      (PMF.pi (fun _ : Fin n ↦ marginalX p) x).toReal)
  have hsnd := sum_pi_indicator_snd p n (fun y : Fin n → 𝒴 ↦
    (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 (marginalY p) - δ)) <
      (PMF.pi (fun _ : Fin n ↦ marginalY p) y).toReal)
  rw [hfst, hsnd] at hsum
  have hb1 : (2 : ℝ) ^ (-E₁ * (n : ℝ)) ≤ (2 : ℝ) ^ (-E * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg n))
  have hb2 : (2 : ℝ) ^ (-E₂ * (n : ℝ)) ≤ (2 : ℝ) ^ (-E * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
        (Nat.cast_nonneg n))
  have hb3 : (2 : ℝ) ^ (-E₃ * (n : ℝ)) ≤ (2 : ℝ) ^ (-E * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _)))
        (Nat.cast_nonneg n))
  linarith [(hE₁ n).1, (hE₂ n).2, (hE₃ n).2]

lemma sum_enc_collision {A : Type*} [Fintype A] [DecidableEq A] (k : ℕ) {a a' : A}
    (hne : a' ≠ a) :
    (∑ f : A → (Fin k → Bool), if f a' = f a then (1 : ℝ) else 0) =
      (Fintype.card (A → (Fin k → Bool)) : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by
  let B := Fin k → Bool
  let eqv := Equiv.piSplitAt a' (fun _ : A ↦ B)
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ g : {z : A // z ≠ a'} → B,
      (∑ b : B, if (eqv.symm (b, g)) a' = (eqv.symm (b, g)) a then (1 : ℝ) else 0) = 1 :=
    fun g ↦ by
      have hcongr : ∀ b : B,
          (if (eqv.symm (b, g)) a' = (eqv.symm (b, g)) a then (1 : ℝ) else 0) =
            if b = g ⟨a, hne.symm⟩ then 1 else 0 := fun b ↦ by
        simp [eqv, hne.symm]
      simp_rw [hcongr]
      simp [Finset.sum_ite_eq']
  have hsum_eq :
      (∑ g : {z : A // z ≠ a'} → B,
        ∑ b : B, if (eqv.symm (b, g)) a' = (eqv.symm (b, g)) a then (1 : ℝ) else 0) =
      (Fintype.card ({z : A // z ≠ a'} → B) : ℝ) := by
    refine (Finset.sum_congr rfl fun g _ ↦ hinner g).trans ?_
    simp
  change (∑ g : {z : A // z ≠ a'} → B,
      ∑ b : B, if (eqv.symm (b, g)) a' = (eqv.symm (b, g)) a then (1 : ℝ) else 0) =
    (Fintype.card (A → B) : ℝ) * (2 : ℝ) ^ (-(k : ℝ))
  rw [hsum_eq]
  have hcard : Fintype.card (A → B) = 2 ^ k * Fintype.card ({z : A // z ≠ a'} → B) := by
    have hB : Fintype.card B = 2 ^ k := by simp [B]
    rw [← hB, ← Fintype.card_prod]; exact Fintype.card_congr eqv
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2k]

private lemma exists_distributedBlockCode_typical_bound [DecidableEq 𝒳] [DecidableEq 𝒴]
    (p : PMF (𝒳 × 𝒴)) (n k₁ k₂ : ℕ) (δ : ℝ) :
    ∃ C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂,
      C.blockErrorProb p ≤
        (∑ xy : Fin n → 𝒳 × 𝒴,
          if xy ∉ jointTypicalSet p n δ then (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) +
        (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ) - (k₁ : ℝ)) +
        (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ) - (k₂ : ℝ)) +
        (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ) - ((k₁ : ℝ) + (k₂ : ℝ))) := by
  obtain ⟨⟨x₀, y₀⟩, _⟩ := p.support_nonempty
  let xy₀ : Fin n → 𝒳 × 𝒴 := fun _ ↦ (x₀, y₀)
  let T := jointTypicalSet p n δ
  let E₁ := (Fin n → 𝒳) → (Fin k₁ → Bool)
  let E₂ := (Fin n → 𝒴) → (Fin k₂ → Bool)
  let CandOf (enc₁ : E₁) (enc₂ : E₂) (u₁ : Fin k₁ → Bool) (u₂ : Fin k₂ → Bool) :
      Finset (Fin n → 𝒳 × 𝒴) :=
    T.filter fun z ↦ enc₁ (fun i ↦ (z i).1) = u₁ ∧ enc₂ (fun i ↦ (z i).2) = u₂
  let decOf (enc₁ : E₁) (enc₂ : E₂) (u₁ : Fin k₁ → Bool) (u₂ : Fin k₂ → Bool) :
      Fin n → 𝒳 × 𝒴 :=
    if h : (CandOf enc₁ enc₂ u₁ u₂).Nonempty then h.choose else xy₀
  let mkCode : E₁ × E₂ → DistributedBlockCode 𝒳 𝒴 n k₁ k₂ := fun e ↦
    { enc₁ := e.1
      enc₂ := e.2
      dec := decOf e.1 e.2 }
  let N₁ : ℝ := Fintype.card E₁
  let N₂ : ℝ := Fintype.card E₂
  have hN₁_nn : 0 ≤ N₁ := Nat.cast_nonneg _
  have hN₂_nn : 0 ≤ N₂ := Nat.cast_nonneg _
  have hpt : ∀ (e : E₁ × E₂) (xy : Fin n → 𝒳 × 𝒴),
      (if (mkCode e).dec (e.1 (fun i ↦ (xy i).1)) (e.2 (fun i ↦ (xy i).2)) ≠ xy then
        (1 : ℝ) else 0) ≤
      (if xy ∉ T then (1 : ℝ) else 0) +
      (∑ x' ∈ Finset.univ.filter (fun x' : Fin n → 𝒳 ↦
          (fun i ↦ (x' i, (xy i).2)) ∈ T ∧ x' ≠ (fun i ↦ (xy i).1)),
        if e.1 x' = e.1 (fun i ↦ (xy i).1) then (1 : ℝ) else 0) +
      (∑ y' ∈ Finset.univ.filter (fun y' : Fin n → 𝒴 ↦
          (fun i ↦ ((xy i).1, y' i)) ∈ T ∧ y' ≠ (fun i ↦ (xy i).2)),
        if e.2 y' = e.2 (fun i ↦ (xy i).2) then (1 : ℝ) else 0) +
      (∑ z ∈ T.filter (fun z ↦
          (fun i ↦ (z i).1) ≠ (fun i ↦ (xy i).1) ∧ (fun i ↦ (z i).2) ≠ (fun i ↦ (xy i).2)),
        (if e.1 (fun i ↦ (z i).1) = e.1 (fun i ↦ (xy i).1) then (1 : ℝ) else 0) *
          (if e.2 (fun i ↦ (z i).2) = e.2 (fun i ↦ (xy i).2) then (1 : ℝ) else 0)) := by
    intro e xy
    let enc₁ := e.1
    let enc₂ := e.2
    have hnn0 : 0 ≤ (if xy ∉ T then (1 : ℝ) else 0) := by split_ifs <;> positivity
    have hnn1 : 0 ≤ ∑ x' ∈ Finset.univ.filter (fun x' : Fin n → 𝒳 ↦
          (fun i ↦ (x' i, (xy i).2)) ∈ T ∧ x' ≠ (fun i ↦ (xy i).1)),
        if enc₁ x' = enc₁ (fun i ↦ (xy i).1) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hnn2 : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Fin n → 𝒴 ↦
          (fun i ↦ ((xy i).1, y' i)) ∈ T ∧ y' ≠ (fun i ↦ (xy i).2)),
        if enc₂ y' = enc₂ (fun i ↦ (xy i).2) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hnn3 : 0 ≤ ∑ z ∈ T.filter (fun z ↦
          (fun i ↦ (z i).1) ≠ (fun i ↦ (xy i).1) ∧ (fun i ↦ (z i).2) ≠ (fun i ↦ (xy i).2)),
        (if enc₁ (fun i ↦ (z i).1) = enc₁ (fun i ↦ (xy i).1) then (1 : ℝ) else 0) *
          (if enc₂ (fun i ↦ (z i).2) = enc₂ (fun i ↦ (xy i).2) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by split_ifs <;> positivity)
        (by split_ifs <;> positivity)
    by_cases herr : (mkCode e).dec (enc₁ (fun i ↦ (xy i).1))
        (enc₂ (fun i ↦ (xy i).2)) = xy
    · have hite : (if (mkCode e).dec (enc₁ (fun i ↦ (xy i).1))
          (enc₂ (fun i ↦ (xy i).2)) ≠ xy then (1 : ℝ) else 0) = 0 := by simp [herr]
      rw [hite]; linarith
    · have hite : (if (mkCode e).dec (enc₁ (fun i ↦ (xy i).1))
          (enc₂ (fun i ↦ (xy i).2)) ≠ xy then (1 : ℝ) else 0) = 1 := by simp [herr]
      rw [hite]
      by_cases hmem : xy ∈ T
      · let Cand := CandOf enc₁ enc₂ (enc₁ (fun i ↦ (xy i).1)) (enc₂ (fun i ↦ (xy i).2))
        have hCand_ne : Cand.Nonempty := ⟨xy, Finset.mem_filter.mpr ⟨hmem, rfl, rfl⟩⟩
        have hdec_eq : (mkCode e).dec (enc₁ (fun i ↦ (xy i).1))
            (enc₂ (fun i ↦ (xy i).2)) = hCand_ne.choose := by
          change (if h : Cand.Nonempty then h.choose else xy₀) = hCand_ne.choose
          simp only [hCand_ne, ↓reduceDIte]
        let z := hCand_ne.choose
        have hz_mem : z ∈ Cand := hCand_ne.choose_spec
        have hz_ne : z ≠ xy := fun h ↦ herr (hdec_eq.trans h)
        obtain ⟨hzT, henc1, henc2⟩ := Finset.mem_filter.mp hz_mem
        by_cases hx_eq : (fun i ↦ (z i).1) = (fun i ↦ (xy i).1)
        · have hy_ne : (fun i ↦ (z i).2) ≠ (fun i ↦ (xy i).2) := fun hy_eq ↦ hz_ne <|
            funext fun i ↦ Prod.ext (congrFun hx_eq i) (congrFun hy_eq i)
          have hz_form : (fun i ↦ ((xy i).1, (z i).2)) = z :=
            funext fun i ↦ Prod.ext (congrFun hx_eq i).symm rfl
          have hmem2 : (fun i ↦ (z i).2) ∈ Finset.univ.filter (fun y' : Fin n → 𝒴 ↦
              (fun i ↦ ((xy i).1, y' i)) ∈ T ∧ y' ≠ (fun i ↦ (xy i).2)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_form.symm ▸ hzT, hy_ne⟩
          have hle2 : (1 : ℝ) ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Fin n → 𝒴 ↦
              (fun i ↦ ((xy i).1, y' i)) ∈ T ∧ y' ≠ (fun i ↦ (xy i).2)),
            if enc₂ y' = enc₂ (fun i ↦ (xy i).2) then (1 : ℝ) else 0 := by
            have := Finset.single_le_sum
              (f := fun y' ↦ if enc₂ y' = enc₂ (fun i ↦ (xy i).2) then (1 : ℝ) else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) hmem2
            simpa [henc2] using this
          linarith
        · by_cases hy_eq : (fun i ↦ (z i).2) = (fun i ↦ (xy i).2)
          · have hz_form : (fun i ↦ ((z i).1, (xy i).2)) = z :=
              funext fun i ↦ Prod.ext rfl (congrFun hy_eq i).symm
            have hmem1 : (fun i ↦ (z i).1) ∈ Finset.univ.filter (fun x' : Fin n → 𝒳 ↦
                (fun i ↦ (x' i, (xy i).2)) ∈ T ∧ x' ≠ (fun i ↦ (xy i).1)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_form.symm ▸ hzT, hx_eq⟩
            have hle1 : (1 : ℝ) ≤ ∑ x' ∈ Finset.univ.filter (fun x' : Fin n → 𝒳 ↦
                (fun i ↦ (x' i, (xy i).2)) ∈ T ∧ x' ≠ (fun i ↦ (xy i).1)),
              if enc₁ x' = enc₁ (fun i ↦ (xy i).1) then (1 : ℝ) else 0 := by
              have := Finset.single_le_sum
                (f := fun x' ↦ if enc₁ x' = enc₁ (fun i ↦ (xy i).1) then (1 : ℝ) else 0)
                (fun _ _ ↦ by split_ifs <;> positivity) hmem1
              simpa [henc1] using this
            linarith
          · have hmem3 : z ∈ T.filter (fun z ↦
                (fun i ↦ (z i).1) ≠ (fun i ↦ (xy i).1) ∧
                  (fun i ↦ (z i).2) ≠ (fun i ↦ (xy i).2)) :=
              Finset.mem_filter.mpr ⟨hzT, hx_eq, hy_eq⟩
            have hle3 : (1 : ℝ) ≤ ∑ z' ∈ T.filter (fun z ↦
                (fun i ↦ (z i).1) ≠ (fun i ↦ (xy i).1) ∧
                  (fun i ↦ (z i).2) ≠ (fun i ↦ (xy i).2)),
              (if enc₁ (fun i ↦ (z' i).1) = enc₁ (fun i ↦ (xy i).1) then (1 : ℝ) else 0) *
                (if enc₂ (fun i ↦ (z' i).2) = enc₂ (fun i ↦ (xy i).2) then (1 : ℝ) else 0) := by
              have := Finset.single_le_sum
                (f := fun z' ↦
                  (if enc₁ (fun i ↦ (z' i).1) = enc₁ (fun i ↦ (xy i).1) then (1 : ℝ) else 0) *
                    (if enc₂ (fun i ↦ (z' i).2) = enc₂ (fun i ↦ (xy i).2) then (1 : ℝ) else 0))
                (fun _ _ ↦ mul_nonneg (by split_ifs <;> positivity)
                  (by split_ifs <;> positivity)) hmem3
              simpa [henc1, henc2] using this
            linarith
      · have hite0 : (if xy ∉ T then (1 : ℝ) else 0) = 1 := by simp [hmem]
        linarith
  have hsum_enc_xy : ∀ xy : Fin n → 𝒳 × 𝒴,
      (∑ e : E₁ × E₂,
        if (mkCode e).dec (e.1 (fun i ↦ (xy i).1)) (e.2 (fun i ↦ (xy i).2)) ≠ xy then
          (1 : ℝ) else 0) ≤
      (N₁ * N₂) * ((if xy ∉ T then (1 : ℝ) else 0) +
        (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ) - (k₁ : ℝ)) +
        (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ) - (k₂ : ℝ)) +
        (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ) - ((k₁ : ℝ) + (k₂ : ℝ)))) := fun xy ↦ by
    have hle := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hpt e xy
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
    have h0 : (∑ _e : E₁ × E₂, if xy ∉ T then (1 : ℝ) else 0) =
        (N₁ * N₂) * (if xy ∉ T then (1 : ℝ) else 0) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    have h1 : (∑ e : E₁ × E₂,
        ∑ x' ∈ Finset.univ.filter (fun x' : Fin n → 𝒳 ↦
          (fun i ↦ (x' i, (xy i).2)) ∈ T ∧ x' ≠ (fun i ↦ (xy i).1)),
        if e.1 x' = e.1 (fun i ↦ (xy i).1) then (1 : ℝ) else 0) ≤
        (N₁ * N₂) * (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ) - (k₁ : ℝ)) := by
      rw [Finset.sum_comm]
      have hterm : ∀ x' ∈ Finset.univ.filter (fun x' : Fin n → 𝒳 ↦
          (fun i ↦ (x' i, (xy i).2)) ∈ T ∧ x' ≠ (fun i ↦ (xy i).1)),
          (∑ e : E₁ × E₂, if e.1 x' = e.1 (fun i ↦ (xy i).1) then (1 : ℝ) else 0) =
            (N₁ * N₂) * (2 : ℝ) ^ (-(k₁ : ℝ)) := fun x' hx' ↦ by
        rw [Fintype.sum_prod_type]
        dsimp only [E₁, E₂]
        have hinner : ∀ e₁ : (Fin n → 𝒳) → (Fin k₁ → Bool),
            (∑ _e₂ : (Fin n → 𝒴) → (Fin k₂ → Bool),
              if e₁ x' = e₁ (fun i ↦ (xy i).1) then (1 : ℝ) else 0) =
              N₂ * (if e₁ x' = e₁ (fun i ↦ (xy i).1) then (1 : ℝ) else 0) := fun e₁ ↦ by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp_rw [hinner, ← Finset.mul_sum]
        rw [sum_enc_collision k₁ (Finset.mem_filter.mp hx').2.2]
        dsimp [N₁, N₂, E₁, E₂]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun x' : Fin n → 𝒳 ↦
          (fun i ↦ (x' i, (xy i).2)) ∈ T ∧ x' ≠ (fun i ↦ (xy i).1))).card : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ)) :=
        (Nat.cast_le.mpr (Finset.card_le_card fun x' hx' ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2.1⟩)).trans
          (card_jointTypicalSet_fiberY_le p n δ (fun i ↦ (xy i).2))
      calc
        ((Finset.univ.filter (fun x' : Fin n → 𝒳 ↦
            (fun i ↦ (x' i, (xy i).2)) ∈ T ∧ x' ≠ (fun i ↦ (xy i).1))).card : ℝ) *
          (N₁ * N₂ * (2 : ℝ) ^ (-(k₁ : ℝ)))
          ≤ (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ)) *
              (N₁ * N₂ * (2 : ℝ) ^ (-(k₁ : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (N₁ * N₂) * ((2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ)) *
              (2 : ℝ) ^ (-(k₁ : ℝ))) := by ring
        _ = (N₁ * N₂) * (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ) - (k₁ : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
    have h2 : (∑ e : E₁ × E₂,
        ∑ y' ∈ Finset.univ.filter (fun y' : Fin n → 𝒴 ↦
          (fun i ↦ ((xy i).1, y' i)) ∈ T ∧ y' ≠ (fun i ↦ (xy i).2)),
        if e.2 y' = e.2 (fun i ↦ (xy i).2) then (1 : ℝ) else 0) ≤
        (N₁ * N₂) * (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ) - (k₂ : ℝ)) := by
      rw [Finset.sum_comm]
      have hterm : ∀ y' ∈ Finset.univ.filter (fun y' : Fin n → 𝒴 ↦
          (fun i ↦ ((xy i).1, y' i)) ∈ T ∧ y' ≠ (fun i ↦ (xy i).2)),
          (∑ e : E₁ × E₂, if e.2 y' = e.2 (fun i ↦ (xy i).2) then (1 : ℝ) else 0) =
            (N₁ * N₂) * (2 : ℝ) ^ (-(k₂ : ℝ)) := fun y' hy' ↦ by
        rw [Fintype.sum_prod_type]
        dsimp only [E₁, E₂]
        simp_rw [sum_enc_collision k₂ (Finset.mem_filter.mp hy').2.2,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [N₁, N₂, E₁, E₂]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun y' : Fin n → 𝒴 ↦
          (fun i ↦ ((xy i).1, y' i)) ∈ T ∧ y' ≠ (fun i ↦ (xy i).2))).card : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ)) :=
        (Nat.cast_le.mpr (Finset.card_le_card fun y' hy' ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy').2.1⟩)).trans
          (card_jointTypicalSet_fiberX_le p n δ (fun i ↦ (xy i).1))
      calc
        ((Finset.univ.filter (fun y' : Fin n → 𝒴 ↦
            (fun i ↦ ((xy i).1, y' i)) ∈ T ∧ y' ≠ (fun i ↦ (xy i).2))).card : ℝ) *
          (N₁ * N₂ * (2 : ℝ) ^ (-(k₂ : ℝ)))
          ≤ (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ)) *
              (N₁ * N₂ * (2 : ℝ) ^ (-(k₂ : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (N₁ * N₂) * ((2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ)) *
              (2 : ℝ) ^ (-(k₂ : ℝ))) := by ring
        _ = (N₁ * N₂) * (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ) - (k₂ : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
    have h3 : (∑ e : E₁ × E₂,
        ∑ z ∈ T.filter (fun z ↦
          (fun i ↦ (z i).1) ≠ (fun i ↦ (xy i).1) ∧ (fun i ↦ (z i).2) ≠ (fun i ↦ (xy i).2)),
        (if e.1 (fun i ↦ (z i).1) = e.1 (fun i ↦ (xy i).1) then (1 : ℝ) else 0) *
          (if e.2 (fun i ↦ (z i).2) = e.2 (fun i ↦ (xy i).2) then (1 : ℝ) else 0)) ≤
        (N₁ * N₂) * (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ) - ((k₁ : ℝ) + (k₂ : ℝ))) := by
      rw [Finset.sum_comm]
      have hterm : ∀ z ∈ T.filter (fun z ↦
          (fun i ↦ (z i).1) ≠ (fun i ↦ (xy i).1) ∧ (fun i ↦ (z i).2) ≠ (fun i ↦ (xy i).2)),
          (∑ e : E₁ × E₂,
            (if e.1 (fun i ↦ (z i).1) = e.1 (fun i ↦ (xy i).1) then (1 : ℝ) else 0) *
              (if e.2 (fun i ↦ (z i).2) = e.2 (fun i ↦ (xy i).2) then (1 : ℝ) else 0)) =
            (N₁ * N₂) * (2 : ℝ) ^ (-((k₁ : ℝ) + (k₂ : ℝ))) := fun z hz ↦ by
        rw [Fintype.sum_prod_type]
        dsimp only
        change (∑ e₁ : (Fin n → 𝒳) → (Fin k₁ → Bool),
          ∑ e₂ : (Fin n → 𝒴) → (Fin k₂ → Bool),
            (if e₁ (fun i ↦ (z i).1) = e₁ (fun i ↦ (xy i).1) then (1 : ℝ) else 0) *
              (if e₂ (fun i ↦ (z i).2) = e₂ (fun i ↦ (xy i).2) then (1 : ℝ) else 0)) = _
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul,
          sum_enc_collision k₁ (Finset.mem_filter.mp hz).2.1,
          sum_enc_collision k₂ (Finset.mem_filter.mp hz).2.2]
        dsimp [N₁, N₂, E₁, E₂]
        calc
          (N₁ * (2 : ℝ) ^ (-(k₁ : ℝ))) * (N₂ * (2 : ℝ) ^ (-(k₂ : ℝ)))
            = (N₁ * N₂) * ((2 : ℝ) ^ (-(k₁ : ℝ)) * (2 : ℝ) ^ (-(k₂ : ℝ))) := by ring
          _ = (N₁ * N₂) * (2 : ℝ) ^ (-((k₁ : ℝ) + (k₂ : ℝ))) := by
              rw [← Real.rpow_add (by norm_num), neg_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((T.filter (fun z ↦
          (fun i ↦ (z i).1) ≠ (fun i ↦ (xy i).1) ∧
            (fun i ↦ (z i).2) ≠ (fun i ↦ (xy i).2))).card : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ)) :=
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (card_jointTypicalSet_le p n δ)
      calc
        ((T.filter (fun z ↦
            (fun i ↦ (z i).1) ≠ (fun i ↦ (xy i).1) ∧
              (fun i ↦ (z i).2) ≠ (fun i ↦ (xy i).2))).card : ℝ) *
          (N₁ * N₂ * (2 : ℝ) ^ (-((k₁ : ℝ) + (k₂ : ℝ))))
          ≤ (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ)) *
              (N₁ * N₂ * (2 : ℝ) ^ (-((k₁ : ℝ) + (k₂ : ℝ)))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (N₁ * N₂) * ((2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ)) *
              (2 : ℝ) ^ (-((k₁ : ℝ) + (k₂ : ℝ)))) := by ring
        _ = (N₁ * N₂) *
              (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ) - ((k₁ : ℝ) + (k₂ : ℝ))) := by
            rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
    linarith
  let Q := PMF.pi (fun _ : Fin n ↦ p)
  let B : ℝ := (∑ xy : Fin n → 𝒳 × 𝒴, if xy ∉ T then (Q xy).toReal else 0) +
    (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ) - (k₁ : ℝ)) +
    (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ) - (k₂ : ℝ)) +
    (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ) - ((k₁ : ℝ) + (k₂ : ℝ)))
  have havg : ∑ e : E₁ × E₂, (mkCode e).blockErrorProb p ≤ ∑ _e : E₁ × E₂, B := by
    have h1 : ∑ e : E₁ × E₂, (mkCode e).blockErrorProb p =
        ∑ xy : Fin n → 𝒳 × 𝒴, (Q xy).toReal *
          ∑ e : E₁ × E₂,
            if (mkCode e).dec (e.1 (fun i ↦ (xy i).1)) (e.2 (fun i ↦ (xy i).2)) ≠ xy then
              (1 : ℝ) else 0 := by
      simp_rw [DistributedBlockCode.blockErrorProb_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    rw [h1]
    have h2 : ∑ xy : Fin n → 𝒳 × 𝒴, (Q xy).toReal *
        ((N₁ * N₂) * ((if xy ∉ T then (1 : ℝ) else 0) +
          (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ) - (k₁ : ℝ)) +
          (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ) - (k₂ : ℝ)) +
          (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ) - ((k₁ : ℝ) + (k₂ : ℝ))))) =
        ∑ _e : E₁ × E₂, B := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
      change _ = (N₁ * N₂) * B
      have hterm : ∀ xy : Fin n → 𝒳 × 𝒴,
          (Q xy).toReal * ((N₁ * N₂) * ((if xy ∉ T then (1 : ℝ) else 0) +
            (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ) - (k₁ : ℝ)) +
            (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ) - (k₂ : ℝ)) +
            (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ) - ((k₁ : ℝ) + (k₂ : ℝ))))) =
          (N₁ * N₂) * ((if xy ∉ T then (Q xy).toReal else 0) +
            (Q xy).toReal * ((2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ) - (k₁ : ℝ)) +
              (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ) - (k₂ : ℝ)) +
              (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ) - ((k₁ : ℝ) + (k₂ : ℝ))))) :=
        fun xy ↦ by split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
        Q.sum_toReal_eq_one, one_mul]
      dsimp [B]; ring
    exact (Finset.sum_le_sum fun xy _ ↦
      mul_le_mul_of_nonneg_left (hsum_enc_xy xy) ENNReal.toReal_nonneg).trans_eq h2
  have hne : (Finset.univ : Finset (E₁ × E₂)).Nonempty :=
    ⟨(fun _ _ ↦ false, fun _ _ ↦ false), Finset.mem_univ _⟩
  obtain ⟨e, _, he⟩ := Finset.exists_le_of_sum_le hne havg
  exact ⟨mkCode e, he⟩

/-- **Master exponential-error Slepian–Wolf block coding theorem**: for any rate pair $(R_1, R_2)$
in `InSlepianWolfInterior p R₁ R₂`, there exists an error exponent $E > 0$ such that for all
$n \ge 1$ and all bit lengths $k_1 \ge n R_1$, $k_2 \ge n R_2$, there exists a distributed block
code `C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂` with `C.blockErrorProb p ≤ 2 ^ (-E * n)`. -/
theorem exists_slepian_wolf_block_code_of_ge (p : PMF (𝒳 × 𝒴)) {R₁ R₂ : ℝ}
    (hR : InSlepianWolfInterior p R₁ R₂) :
    ∃ E : ℝ, 0 < E ∧ ∀ (n k₁ k₂ : ℕ), 1 ≤ n →
      (n : ℝ) * R₁ ≤ (k₁ : ℝ) → (n : ℝ) * R₂ ≤ (k₂ : ℝ) →
      ∃ C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂,
        C.blockErrorProb p ≤ (2 : ℝ) ^ (-E * (n : ℝ)) := by
  classical
  obtain ⟨hR₁, hR₂, hR₁₂⟩ := hR
  let δ : ℝ := min (R₁ - condEntropyXGivenY p)
    (min (R₂ - condEntropyYGivenX p) (R₁ + R₂ - jointEntropy p)) / 4
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have h1 : 0 < R₁ - condEntropyXGivenY p := sub_pos.mpr hR₁
    have h2 : 0 < R₂ - condEntropyYGivenX p := sub_pos.mpr hR₂
    have h3 : 0 < R₁ + R₂ - jointEntropy p := sub_pos.mpr hR₁₂
    positivity
  have hδ1 : 4 * δ ≤ R₁ - condEntropyXGivenY p := by
    have := min_le_left (R₁ - condEntropyXGivenY p)
      (min (R₂ - condEntropyYGivenX p) (R₁ + R₂ - jointEntropy p))
    dsimp [δ]; linarith
  have hδ2 : 4 * δ ≤ R₂ - condEntropyYGivenX p := by
    have := (min_le_right (R₁ - condEntropyXGivenY p)
      (min (R₂ - condEntropyYGivenX p) (R₁ + R₂ - jointEntropy p))).trans (min_le_left _ _)
    dsimp [δ]; linarith
  have hδ3 : 4 * δ ≤ R₁ + R₂ - jointEntropy p := by
    have := (min_le_right (R₁ - condEntropyXGivenY p)
      (min (R₂ - condEntropyYGivenX p) (R₁ + R₂ - jointEntropy p))).trans (min_le_right _ _)
    dsimp [δ]; linarith
  obtain ⟨E_typ, hE_typ_pos, hE_typ⟩ := exists_jointTypicalSet_compl_error_exponent p hδ_pos
  let E₁ : ℝ := min δ E_typ
  have hE₁_pos : 0 < E₁ := lt_min hδ_pos hE_typ_pos
  let N₀ : ℕ := ⌈6 / E₁⌉₊ + 1
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (by omega)
  obtain ⟨xy₀, hxy₀⟩ := p.support_nonempty
  have hp₀_pos : 0 < (p xy₀).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff xy₀).mp hxy₀) (p.apply_ne_top xy₀)
  have hp₀_le1 : (p xy₀).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one xy₀)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let E_small : ℝ :=
    if (p xy₀).toReal = 1 then 1
    else -Real.log (1 - (p xy₀).toReal ^ N₀) / (Real.log 2 * (N₀ : ℝ))
  have hE_small_pos : 0 < E_small := by
    dsimp [E_small]
    split_ifs with hp1
    · exact zero_lt_one
    · have hp_lt1 : (p xy₀).toReal < 1 := lt_of_le_of_ne hp₀_le1 hp1
      have hpow_pos : 0 < (p xy₀).toReal ^ N₀ := pow_pos hp₀_pos N₀
      have hpow_lt1 : (p xy₀).toReal ^ N₀ < 1 := pow_lt_one₀ hp₀_pos.le hp_lt1 (by omega)
      have hlog_neg : Real.log (1 - (p xy₀).toReal ^ N₀) < 0 :=
        Real.log_neg (by linarith) (by linarith)
      exact div_pos (neg_pos.mpr hlog_neg) (mul_pos hlog2_pos hN₀_pos)
  let E : ℝ := min (E₁ / 2) E_small
  have hE_pos : 0 < E := lt_min (by positivity) hE_small_pos
  refine ⟨E, hE_pos, fun n k₁ k₂ hn hk₁ hk₂ ↦ ?_⟩
  by_cases hnN : N₀ ≤ n
  · -- Large blocklength n ≥ N₀: random-binning typicality code
    obtain ⟨C, hC⟩ := exists_distributedBlockCode_typical_bound p n k₁ k₂ δ
    refine ⟨C, ?_⟩
    have hE₁_le_δ : E₁ ≤ δ := min_le_left _ _
    have hE₁_le_typ : E₁ ≤ E_typ := min_le_right _ _
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hb0 : (∑ xy : Fin n → 𝒳 × 𝒴,
        if xy ∉ jointTypicalSet p n δ then (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) ≤
        3 * (2 : ℝ) ^ (-E₁ * (n : ℝ)) := by
      refine (hE_typ n).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_right (neg_le_neg hE₁_le_typ) hn_nn)
    have hb1 : (2 : ℝ) ^ ((n : ℝ) * (condEntropyXGivenY p + 2 * δ) - (k₁ : ℝ)) ≤
        (2 : ℝ) ^ (-E₁ * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have hb2 : (2 : ℝ) ^ ((n : ℝ) * (condEntropyYGivenX p + 2 * δ) - (k₂ : ℝ)) ≤
        (2 : ℝ) ^ (-E₁ * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have hb3 : (2 : ℝ) ^ ((n : ℝ) * (jointEntropy p + δ) - ((k₁ : ℝ) + (k₂ : ℝ))) ≤
        (2 : ℝ) ^ (-E₁ * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have h6 : 6 ≤ (2 : ℝ) ^ ((E₁ / 2) * (n : ℝ)) := by
      have hN₀_le : 6 / E₁ ≤ (n : ℝ) := by
        calc 6 / E₁ ≤ (⌈6 / E₁⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (N₀ : ℝ) := by dsimp [N₀]; exact_mod_cast Nat.le_succ _
          _ ≤ (n : ℝ) := by exact_mod_cast hnN
      have h3_le : (3 : ℝ) ≤ (E₁ / 2) * (n : ℝ) := by
        have := (div_le_iff₀ hE₁_pos).mp hN₀_le; linarith
      calc (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((E₁ / 2) * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two h3_le
    calc
      C.blockErrorProb p ≤ 6 * (2 : ℝ) ^ (-E₁ * (n : ℝ)) := by linarith
      _ ≤ (2 : ℝ) ^ ((E₁ / 2) * (n : ℝ)) * (2 : ℝ) ^ (-E₁ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-(E₁ / 2) * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-E * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hn_nn)
  · -- Small blocklength 1 ≤ n < N₀: constant decoder outputting z₀ = fun _ ↦ xy₀
    push Not at hnN
    let z₀ : Fin n → 𝒳 × 𝒴 := fun _ ↦ xy₀
    let C₀ : DistributedBlockCode 𝒳 𝒴 n k₁ k₂ :=
      { enc₁ := fun _ _ ↦ false
        enc₂ := fun _ _ ↦ false
        dec := fun _ _ ↦ z₀ }
    refine ⟨C₀, ?_⟩
    let Q := PMF.pi (fun _ : Fin n ↦ p)
    have hQz₀ : (Q z₀).toReal = (p xy₀).toReal ^ n := by
      dsimp [Q, z₀]
      rw [ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have herr_le : C₀.blockErrorProb p ≤ 1 - (p xy₀).toReal ^ n := by
      have hsum1 : (Q z₀).toReal + C₀.blockErrorProb p = 1 := by
        rw [← Q.sum_toReal_eq_one, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)]
        congr 1
        rw [DistributedBlockCode.blockErrorProb_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)]
        have hz₀_zero : (if C₀.dec (C₀.enc₁ (fun i ↦ (z₀ i).1))
            (C₀.enc₂ (fun i ↦ (z₀ i).2)) ≠ z₀ then (Q z₀).toReal else 0) = 0 := by
          simp [C₀]
        rw [hz₀_zero, zero_add]
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hne : z₀ ≠ xy := (Finset.mem_erase.mp hxy).1.symm
        change (if z₀ ≠ xy then (Q xy).toReal else 0) = (Q xy).toReal
        simp [hne]
      linarith
    have hpow_ge : (p xy₀).toReal ^ N₀ ≤ (p xy₀).toReal ^ n :=
      pow_le_pow_of_le_one hp₀_pos.le hp₀_le1 hnN.le
    have h1 : 1 - (p xy₀).toReal ^ N₀ ≤ (2 : ℝ) ^ (-E_small * (N₀ : ℝ)) := by
      dsimp [E_small]
      split_ifs with hp1
      · rw [hp1, one_pow, sub_self]
        exact Real.rpow_nonneg (by norm_num) _
      · have hp_lt1 : (p xy₀).toReal < 1 := lt_of_le_of_ne hp₀_le1 hp1
        have hpow_pos : 0 < (p xy₀).toReal ^ N₀ := pow_pos hp₀_pos N₀
        have h1mp_pos : 0 < 1 - (p xy₀).toReal ^ N₀ := by
          linarith [pow_lt_one₀ hp₀_pos.le hp_lt1 (by omega : N₀ ≠ 0)]
        rw [Real.rpow_def_of_pos (by norm_num)]
        have hexp_eq : Real.log 2 *
            (-(-Real.log (1 - (p xy₀).toReal ^ N₀) / (Real.log 2 * (N₀ : ℝ))) * (N₀ : ℝ)) =
            Real.log (1 - (p xy₀).toReal ^ N₀) := by
          field_simp [hlog2_pos.ne', hN₀_pos.ne']
        rw [hexp_eq, Real.exp_log h1mp_pos]
    have hn_le_N₀ : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hnN.le
    have hE_le : E ≤ E_small := min_le_right _ _
    have hEn_le : E * (n : ℝ) ≤ E_small * (N₀ : ℝ) :=
      mul_le_mul hE_le hn_le_N₀ (Nat.cast_nonneg n) hE_small_pos.le
    have h2 : (2 : ℝ) ^ (-E_small * (N₀ : ℝ)) ≤ (2 : ℝ) ^ (-E * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    linarith

/-- **Clean Slepian–Wolf block coding achievability**: for any $(R_1, R_2)$ in
`InSlepianWolfInterior p R₁ R₂`, there exists $E > 0$ such that for every $n \ge 1$, there exists
a block code `C : DistributedBlockCode 𝒳 𝒴 n ⌈R₁ * n⌉₊ ⌈R₂ * n⌉₊` with
`C.blockErrorProb p ≤ 2 ^ (-E * n)`. -/
theorem exists_slepian_wolf_block_code (p : PMF (𝒳 × 𝒴)) {R₁ R₂ : ℝ}
    (hR : InSlepianWolfInterior p R₁ R₂) :
    ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ C : DistributedBlockCode 𝒳 𝒴 n ⌈R₁ * (n : ℝ)⌉₊ ⌈R₂ * (n : ℝ)⌉₊,
        C.blockErrorProb p ≤ (2 : ℝ) ^ (-E * (n : ℝ)) := by
  obtain ⟨E, hE_pos, hcode⟩ := exists_slepian_wolf_block_code_of_ge p hR
  refine ⟨E, hE_pos, fun n hn ↦ hcode n ⌈R₁ * (n : ℝ)⌉₊ ⌈R₂ * (n : ℝ)⌉₊ hn ?_ ?_⟩
  · linarith [Nat.le_ceil (R₁ * (n : ℝ))]
  · linarith [Nat.le_ceil (R₂ * (n : ℝ))]

/-- **Slepian–Wolf exponential-error achievability (, lines 124–128)**:
for any $(R_1, R_2)$ in `InSlepianWolfInterior p R₁ R₂`, there exists a constant $E > 0$
(depending on $p, R_1, R_2$) such that for any $\varepsilon > 0$ and all $n \ge 1$, there exist
compressed lengths $k_1 = \lceil(R_1 + \varepsilon/2) n\rceil_+$ and
$k_2 = \lceil(R_2 + \varepsilon/2) n\rceil_+$ (operating at rates at most $R_1 + \varepsilon$ and
$R_2 + \varepsilon$ for all $n \ge \lceil 2/\varepsilon \rceil_+$) and a block code
`C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂` with
$P_e \le 2^{-E n} \le 2^{-n(E - \varepsilon)}$. -/
theorem slepian_wolf_achievability (p : PMF (𝒳 × 𝒴)) {R₁ R₂ : ℝ}
    (hR : InSlepianWolfInterior p R₁ R₂) :
    ∃ E : ℝ, 0 < E ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (k₁ k₂ : ℕ → ℕ) (C : ∀ n, DistributedBlockCode 𝒳 𝒴 n (k₁ n) (k₂ n)),
        (∀ n, k₁ n = ⌈(R₁ + ε / 2) * (n : ℝ)⌉₊ ∧ k₂ n = ⌈(R₂ + ε / 2) * (n : ℝ)⌉₊) ∧
        (∀ᶠ n in atTop, (k₁ n : ℝ) ≤ (n : ℝ) * (R₁ + ε) ∧ (k₂ n : ℝ) ≤ (n : ℝ) * (R₂ + ε)) ∧
        ∀ n ≥ 1, (C n).blockErrorProb p ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) := by
  obtain ⟨E, hE_pos, hcode⟩ := exists_slepian_wolf_block_code_of_ge p hR
  refine ⟨E, hE_pos, fun ε hε ↦ ?_⟩
  let k₁ : ℕ → ℕ := fun n ↦ ⌈(R₁ + ε / 2) * (n : ℝ)⌉₊
  let k₂ : ℕ → ℕ := fun n ↦ ⌈(R₂ + ε / 2) * (n : ℝ)⌉₊
  have hex : ∀ n : ℕ, ∃ C : DistributedBlockCode 𝒳 𝒴 n (k₁ n) (k₂ n),
      1 ≤ n → C.blockErrorProb p ≤ (2 : ℝ) ^ (-E * (n : ℝ)) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨⟨x₀, y₀⟩, _⟩ := p.support_nonempty
      exact ⟨⟨fun _ _ ↦ false, fun _ _ ↦ false, fun _ _ _ ↦ (x₀, y₀)⟩, fun h ↦ by omega⟩
    · have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hk₁ : (n : ℝ) * R₁ ≤ (k₁ n : ℝ) := by
        dsimp [k₁]; nlinarith [Nat.le_ceil ((R₁ + ε / 2) * (n : ℝ))]
      have hk₂ : (n : ℝ) * R₂ ≤ (k₂ n : ℝ) := by
        dsimp [k₂]; nlinarith [Nat.le_ceil ((R₂ + ε / 2) * (n : ℝ))]
      obtain ⟨C, hC⟩ := hcode n (k₁ n) (k₂ n) hn hk₁ hk₂
      exact ⟨C, fun _ ↦ hC⟩
  choose C hC using hex
  have hR₁_nn : 0 ≤ R₁ := (condEntropyXGivenY_nonneg p).trans hR.1.le
  have hR₂_nn : 0 ≤ R₂ := (condEntropyYGivenX_nonneg p).trans hR.2.1.le
  refine ⟨k₁, k₂, C, fun _ ↦ ⟨rfl, rfl⟩, ?_, fun n hn ↦ ?_⟩
  · refine (eventually_ge_atTop (⌈2 / ε⌉₊ + 1)).mono fun n hn ↦ ?_
    have h2ε : 2 / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hn))
    have h1_le : (1 : ℝ) ≤ (ε / 2) * (n : ℝ) := by
      have := (div_le_iff₀ hε).mp h2ε; linarith
    have hk₁_lt : (k₁ n : ℝ) ≤ (R₁ + ε / 2) * (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hk₂_lt : (k₂ n : ℝ) ≤ (R₂ + ε / 2) * (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    exact ⟨by linarith, by linarith⟩
  · refine (hC n hn).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- **Theorem 1 (, Slepian–Wolf 1973, Csiszár–Körner 1980)**:
combines the asymptotic rate-region converse and the exponential-error achievability in the
interior of the Slepian–Wolf rate region. -/
theorem theorem_slepian_wolf (p : PMF (𝒳 × 𝒴)) :
    (∀ {R₁ R₂ : ℝ} {k₁ k₂ : ℕ → ℕ} (C : ∀ n, DistributedBlockCode 𝒳 𝒴 n (k₁ n) (k₂ n)),
      Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 R₁) →
      Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 R₂) →
      Tendsto (fun n : ℕ ↦ (C n).blockErrorProb p) atTop (𝓝 0) →
      InSlepianWolfRegion p R₁ R₂) ∧
    (∀ {R₁ R₂ : ℝ}, InSlepianWolfInterior p R₁ R₂ →
      ∃ E : ℝ, 0 < E ∧ ∀ ε : ℝ, 0 < ε →
        ∃ (k₁ k₂ : ℕ → ℕ) (C : ∀ n, DistributedBlockCode 𝒳 𝒴 n (k₁ n) (k₂ n)),
          (∀ᶠ n in atTop, (k₁ n : ℝ) ≤ (n : ℝ) * (R₁ + ε) ∧ (k₂ n : ℝ) ≤ (n : ℝ) * (R₂ + ε)) ∧
          ∀ n ≥ 1, (C n).blockErrorProb p ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) :=
  ⟨fun C hr₁ hr₂ herr ↦ slepian_wolf_converse p C hr₁ hr₂ herr,
   fun hR ↦ by
    obtain ⟨E, hE, h⟩ := slepian_wolf_achievability p hR
    exact ⟨E, hE, fun ε hε ↦ by
      obtain ⟨k₁, k₂, C, _, hrate, herr⟩ := h ε hε
      exact ⟨k₁, k₂, C, hrate, herr⟩⟩⟩

end SlepianWolfAchievability

end Papers.arxiv_2204_07518

end
