module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14993.Kernels
public import Papers.arxiv_2407_14993.MasterTheorem
public import Papers.arxiv_2407_14993.OdeFlow
public import Papers.arxiv_2407_14993.StubbleDeterministic

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Probabilistic Lower Bounds in the Stubble Model

Formalizes under standard Lean axioms the probabilistic minimax lower bounds in the stubble model
(`arXiv:2407.14993v1`, Sections 3.1–3.2, Appendix C.2): `HasCover`, `regularGridUnitCube`,
`hasCover_regularGridUnitCube` (Remark 3.3(i)), `obsIndexEquiv`, `stubbleObs`, `maxObsCount`,
`maxObsTime`, Theorem C.4 (`stubble_probabilistic_details_*`), and Theorem 3.4
(`stubble_probabilistic`). Estimator classes and combined expected squared-error lower bounds
(Corollaries 3.11 and 3.13) are in `StubbleCombined.lean`.

## Formalization Notes

Theorem C.4(ii) (`sec_app_stubble.tex`, lines 411–420, 614–656) prints `max(1, C_noise^4)` for
`max(1, C_noise^{-4})`, omits `(log a_n)^{-1}` on line 641 (`M` for `M / log M`), and omits
`M ≥ c_{d, β} C_{cvr}^{-2} L_β^{-4}`. Under Gaussian noise and a 1D regular grid with `L_β = ε`,
`m ≈ B_0 ε^{-2}`, the sample-mean constant estimator achieves sup-error `O(ε)` with probability
`≥ 8 / 9 > 3 / 4` (`not_stubble_probabilistic_details_sup_of_printed_conds`).
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal BigOperators Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Euc1 := EuclideanSpace ℝ (Fin 1)
private abbrev VF (d : ℕ) := Euc d → Euc d

/-! ### 1. Initial-condition covering assumption, regular grid witness, and observation scheme -/

/-- Initial-condition ball-covering assumption `\assuRef{Cover}` on `unitCube d`. -/
def HasCover {d m : ℕ} (xInit : Fin m → EuclideanSpace ℝ (Fin d)) (Ccvr : ℝ) : Prop :=
  0 < Ccvr ∧ ∀ z ∈ unitCube d, ∀ r > 0,
    ((Finset.univ.filter fun j : Fin m ↦ dist (xInit j) z < r).card : ℝ) / (m : ℝ) ≤
      max (1 / (m : ℝ)) (Ccvr * r ^ d)

lemma hasCover_def {d m : ℕ} (xInit : Fin m → EuclideanSpace ℝ (Fin d)) (Ccvr : ℝ) :
    HasCover xInit Ccvr = (0 < Ccvr ∧ ∀ z ∈ unitCube d, ∀ r > 0,
      ((Finset.univ.filter fun j : Fin m ↦ dist (xInit j) z < r).card : ℝ) / (m : ℝ) ≤
        max (1 / (m : ℝ)) (Ccvr * r ^ d)) := by rfl

@[simp, grind =] lemma hasCover_iff {d m : ℕ} {xInit : Fin m → EuclideanSpace ℝ (Fin d)}
    {Ccvr : ℝ} : HasCover xInit Ccvr ↔ 0 < Ccvr ∧ ∀ z ∈ unitCube d, ∀ r > 0,
      ((Finset.univ.filter fun j : Fin m ↦ dist (xInit j) z < r).card : ℝ) / (m : ℝ) ≤
        max (1 / (m : ℝ)) (Ccvr * r ^ d) := by rfl

lemma HasCover.pos {d m : ℕ} {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {Ccvr : ℝ}
    (h : HasCover xInit Ccvr) : 0 < Ccvr := h.1

lemma HasCover.card_filter_le {d m : ℕ} (hm : 0 < m)
    {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {Ccvr : ℝ} (h : HasCover xInit Ccvr)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ unitCube d) {r : ℝ} (hr : 0 < r) :
    ((Finset.univ.filter fun j : Fin m ↦ dist (xInit j) z < r).card : ℝ) ≤
      max 1 (Ccvr * r ^ d * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; have hdiv := h.2 z hz r hr
  rwa [div_le_iff₀ hm_pos, max_mul_of_nonneg _ _ hm_pos.le, one_div_mul_cancel hm_pos.ne'] at hdiv

/-- Regular grid `(k_1 / K, …, k_d / K)` (`k_i ∈ {0, …, K}`) in `unitCube d`. -/
def regularGridUnitCube (d K : ℕ) : Fin ((K + 1) ^ d) → EuclideanSpace ℝ (Fin d) :=
  let e : Fin ((K + 1) ^ d) ≃ (Fin d → Fin (K + 1)) := (Fintype.equivFinOfCardEq (by simp)).symm
  fun j ↦ WithLp.toLp 2 fun i : Fin d ↦ ((e j i).1 : ℝ) / (K : ℝ)

lemma regularGridUnitCube_def (d K : ℕ) : regularGridUnitCube d K =
    let e : Fin ((K + 1) ^ d) ≃ (Fin d → Fin (K + 1)) := (Fintype.equivFinOfCardEq (by simp)).symm
    fun j ↦ WithLp.toLp 2 fun i : Fin d ↦ ((e j i).1 : ℝ) / (K : ℝ) := by rfl

lemma regularGridUnitCube_mem_unitCube (d : ℕ) {K : ℕ} (hK : 0 < K) (j : Fin ((K + 1) ^ d)) :
    regularGridUnitCube d K j ∈ unitCube d := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK; rw [mem_unitCube_iff]; intro i
  let e : Fin ((K + 1) ^ d) ≃ (Fin d → Fin (K + 1)) := (Fintype.equivFinOfCardEq (by simp)).symm
  have hle : ((e j i).1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (e j i).2
  exact ⟨div_nonneg (Nat.cast_nonneg _) hK_pos.le, (div_le_one hK_pos).mpr hle⟩

/-- **Remark 3.3(i)**: for `0 < K`, `regularGridUnitCube d K` satisfies `HasCover` with `4 ^ d`. -/
theorem hasCover_regularGridUnitCube {d K : ℕ} (hK : 0 < K) :
    HasCover (regularGridUnitCube d K) ((4 : ℝ) ^ d) := by
  let m : ℕ := (K + 1) ^ d; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let e : Fin m ≃ (Fin d → Fin (K + 1)) := (Fintype.equivFinOfCardEq (by simp [m])).symm
  refine ⟨by positivity, fun z _ r hr ↦ ?_⟩
  rw [div_le_iff₀ hm_pos, max_mul_of_nonneg _ _ hm_pos.le, one_div_mul_cancel hm_pos.ne']
  let B := Finset.univ.filter fun j : Fin m ↦ dist (regularGridUnitCube d K j) z < r
  by_cases hsmall : 2 * r * (K : ℝ) ≤ 1
  · have hle1 : B.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
      by_contra hne; obtain ⟨i, hi⟩ := Function.ne_iff.mp (e.injective.ne hne)
      have hdiff1 : (1 : ℝ) ≤ |((e j₁ i).1 : ℝ) - ((e j₂ i).1 : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hi) :
          ((e j₁ i).1 : ℤ) - ((e j₂ i).1 : ℤ) ≠ 0)
      have hcoord : (K : ℝ)⁻¹ ≤
          |(regularGridUnitCube d K j₁ - regularGridUnitCube d K j₂).ofLp i| := by
        rw [show (regularGridUnitCube d K j₁ - regularGridUnitCube d K j₂).ofLp i =
          (((e j₁ i).1 : ℝ) - ((e j₂ i).1 : ℝ)) / (K : ℝ) by
            simp [regularGridUnitCube_def, e]; ring, abs_div, abs_of_pos hK_pos, inv_eq_one_div]
        exact div_le_div_of_nonneg_right hdiff1 hK_pos.le
      have hdist_lt : dist (regularGridUnitCube d K j₁) (regularGridUnitCube d K j₂) < 2 * r :=
        (dist_triangle _ z _).trans_lt ((add_lt_add (Finset.mem_filter.mp hj₁).2
          (by rw [dist_comm]; exact (Finset.mem_filter.mp hj₂).2)).trans_eq (two_mul r).symm)
      have h2r_le : 2 * r ≤ (K : ℝ)⁻¹ := by rwa [inv_eq_one_div, le_div_iff₀ hK_pos]
      have hnorm_ge := hcoord.trans (by
        simpa only [coordProj_apply] using
          abs_coordProj_le i (regularGridUnitCube d K j₁ - regularGridUnitCube d K j₂))
      rw [dist_eq_norm] at hdist_lt; linarith
    exact (by exact_mod_cast hle1 : (B.card : ℝ) ≤ 1).trans (le_max_left _ _)
  · push Not at hsmall
    let S : Fin d → Finset (Fin (K + 1)) := fun i ↦
      Finset.univ.filter fun k : Fin (K + 1) ↦ |(k.1 : ℝ) - z.ofLp i * (K : ℝ)| < r * (K : ℝ)
    have hS_card : ∀ i : Fin d, ((S i).card : ℝ) ≤ 4 * r * ((K : ℝ) + 1) := fun i ↦ by
      by_cases hne : (S i).Nonempty
      · let kmin := (S i).min' hne; let kmax := (S i).max' hne
        have hc := Finset.card_le_card (s := (S i).map ⟨Fin.val, Fin.val_injective⟩)
          (t := Finset.Icc kmin.1 kmax.1) fun _ hx ↦ by
            rcases Finset.mem_map.mp hx with ⟨k, hk, rfl⟩
            exact Finset.mem_Icc.mpr ⟨(S i).min'_le k hk, (S i).le_max' k hk⟩
        rw [Finset.card_map, Nat.card_Icc] at hc
        have hmin_le : kmin.1 ≤ kmax.1 := (S i).min'_le kmax ((S i).max'_mem hne)
        have hcast_le : ((S i).card : ℝ) ≤ (kmax.1 : ℝ) - (kmin.1 : ℝ) + 1 :=
          (Nat.cast_le.mpr (by omega : (S i).card ≤ (kmax.1 - kmin.1) + 1)).trans_eq
            (by rw [Nat.cast_add, Nat.cast_sub hmin_le]; simp)
        nlinarith [hr, abs_lt.mp (Finset.mem_filter.mp ((S i).min'_mem hne)).2,
          abs_lt.mp (Finset.mem_filter.mp ((S i).max'_mem hne)).2]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hmap_pi : B.map e.toEmbedding ⊆ Fintype.piFinset S := fun _ hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      have hdist : ‖regularGridUnitCube d K j - z‖ < r := by
        simpa [dist_eq_norm] using (Finset.mem_filter.mp hj).2
      rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hci := (abs_coordProj_le i (regularGridUnitCube d K j - z)).trans_lt hdist
      simp only [coordProj_apply, regularGridUnitCube_def, PiLp.sub_apply] at hci
      have hmul := mul_lt_mul_of_pos_right (hci : |((e j i).1 : ℝ) / (K : ℝ) - z.ofLp i| < r) hK_pos
      rwa [← abs_of_pos hK_pos, ← abs_mul, sub_mul, abs_of_pos hK_pos,
        div_mul_cancel₀ _ hK_pos.ne'] at hmul
    have hB_le : (B.card : ℝ) ≤ ∏ i : Fin d, ((S i).card : ℝ) := by
      have hc := Finset.card_le_card hmap_pi; rw [Finset.card_map, Fintype.card_piFinset] at hc
      exact_mod_cast hc
    have hprod_le : (∏ i : Fin d, ((S i).card : ℝ)) ≤ ∏ _i : Fin d, (4 * r * ((K : ℝ) + 1)) := by
      gcongr; exact hS_card _
    refine (hB_le.trans (hprod_le.trans_eq ?_)).trans (le_max_right _ _)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, m, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one]; rw [mul_pow, mul_pow]

/-- Equivalence enumerating `(j, i)` (`j : Fin m`, `i : Fin (nObs j)`) by `Fin (∑ j, nObs j)`. -/
def obsIndexEquiv {m : ℕ} (nObs : Fin m → ℕ) :
    Fin (∑ j : Fin m, nObs j) ≃ Σ j : Fin m, Fin (nObs j) :=
  (Fintype.equivFinOfCardEq (by simp)).symm
lemma obsIndexEquiv_def {m : ℕ} (nObs : Fin m → ℕ) :
    obsIndexEquiv nObs = (Fintype.equivFinOfCardEq (by simp)).symm := by rfl

/-- Noiseless observation vector `k ↦ U(f, x_{j_k}, t_{j_k, i_k})` in the stubble model. -/
def stubbleObs {d m : ℕ} (nObs : Fin m → ℕ) (xInit : Fin m → EuclideanSpace ℝ (Fin d))
    (t : (j : Fin m) → Fin (nObs j) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Fin (∑ j, nObs j) → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ odeFlow f (xInit (obsIndexEquiv nObs k).1)
    (t (obsIndexEquiv nObs k).1 (obsIndexEquiv nObs k).2)
lemma stubbleObs_def {d m : ℕ} (nObs : Fin m → ℕ) (xInit : Fin m → EuclideanSpace ℝ (Fin d))
    (t : (j : Fin m) → Fin (nObs j) → ℝ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    stubbleObs nObs xInit t f = fun k ↦ odeFlow f (xInit (obsIndexEquiv nObs k).1)
      (t (obsIndexEquiv nObs k).1 (obsIndexEquiv nObs k).2) := by rfl
@[simp, grind =] lemma stubbleObs_apply {d m : ℕ} (nObs : Fin m → ℕ)
    (xInit : Fin m → EuclideanSpace ℝ (Fin d)) (t : (j : Fin m) → Fin (nObs j) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : Fin (∑ j, nObs j)) :
    stubbleObs nObs xInit t f k = odeFlow f (xInit (obsIndexEquiv nObs k).1)
      (t (obsIndexEquiv nObs k).1 (obsIndexEquiv nObs k).2) := by rfl

/-- Maximum number of observations per trajectory `n_{max} = max_j n_j`. -/
def maxObsCount {m : ℕ} (nObs : Fin m → ℕ) : ℕ := Finset.univ.sup nObs
lemma maxObsCount_def {m : ℕ} (nObs : Fin m → ℕ) : maxObsCount nObs = Finset.univ.sup nObs := by rfl
lemma le_maxObsCount {m : ℕ} (nObs : Fin m → ℕ) (j : Fin m) : nObs j ≤ maxObsCount nObs :=
  Finset.le_sup (f := nObs) (Finset.mem_univ j)

/-- Maximum observation horizon `T_{max} = max_j T_j` (`0 < m`). -/
def maxObsTime {m : ℕ} (hm : 0 < m) (T : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) T
lemma maxObsTime_def {m : ℕ} (hm : 0 < m) (T : Fin m → ℝ) :
    maxObsTime hm T = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) T := by rfl
lemma le_maxObsTime {m : ℕ} (hm : 0 < m) (T : Fin m → ℝ) (j : Fin m) :
    T j ≤ maxObsTime hm T := Finset.le_sup' T (Finset.mem_univ j)

/-! ### 2. Localized bump vector fields, flow invariance, and master-theorem bounds -/

private def stubbleM0 (β : ℝ) : ℝ := (1 / 2 : ℝ) * (3 : ℝ) ^ (strictFloorNat β + 1)
private lemma stubbleM0_pos (β : ℝ) : 0 < stubbleM0 β := by dsimp [stubbleM0]; positivity
private def stubbleRefVec {d : ℕ} (hd : 0 < d) (β Lβ : ℝ) (w : Euc d) : Euc d :=
  (Lβ * bumpProto d β w) • basisVec ⟨0, hd⟩
private lemma continuous_stubbleRefVec {d : ℕ} (hd : 0 < d) (β Lβ : ℝ) :
    Continuous (stubbleRefVec hd β Lβ) :=
  (continuous_const.mul (contDiff_bumpProto d β).continuous).smul continuous_const
private lemma support_stubbleRefVec_subset {d : ℕ} (hd : 0 < d) (β Lβ : ℝ) :
    Function.support (stubbleRefVec hd β Lβ) ⊆ Metric.ball 0 1 := fun _ hw ↦ by
  rw [← support_bumpProto d β, Function.mem_support]
  exact fun h0 ↦ hw (by simp [stubbleRefVec, h0])
private def stubbleBumpField {d : ℕ} (hd : 0 < d) (β Lβ : ℝ) (z : Euc d) (r : ℝ)
    (x : Euc d) : Euc d :=
  (Lβ * r ^ β * bumpProto d β (r⁻¹ • (x - z))) • basisVec ⟨0, hd⟩
private lemma zeroField_mem_odeSmoothClass {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ) :
    (0 : VF d) ∈ odeSmoothClass d β L Lβ :=
  const_mem_odeSmoothClass hβ (by simp [hL 0]) hL hLβ
private lemma odeSmoothClass_mono_Lβ {d : ℕ} {β : ℝ} {L : Fin (strictFloorNat β + 1) → ℝ}
    {Lβ₁ Lβ₂ : ℝ} (hle : Lβ₁ ≤ Lβ₂) :
    odeSmoothClass d β L Lβ₁ ⊆ odeSmoothClass d β L Lβ₂ := fun _ hf ↦ by
  rw [mem_odeSmoothClass_iff] at hf ⊢; intro j
  rcases mem_holderClassScalar_iff.mp (hf j) with ⟨hsemi, hk⟩
  exact mem_holderClassScalar_iff.mpr ⟨holderSeminormClass_mono hle hsemi, hk⟩
private lemma norm_iteratedFDeriv_le_of_mem_holderSeminormClass_nat {d k : ℕ} {M : ℝ}
    (hM : 0 ≤ M) {φ : Euc d → ℝ} (hφ : φ ∈ holderSeminormClass d (k : ℝ) M) (x : Euc d) :
    ‖iteratedFDeriv ℝ k φ x‖ ≤ M := by
  rcases k with _ | m
  · rw [Nat.cast_zero, mem_holderSeminormClass_zero_iff] at hφ
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hφ x
  · rw [mem_holderSeminormClass_natCast_iff] at hφ
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hφ
    rw [← norm_fderiv_iteratedFDeriv]
    exact norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hφ.2 u v)
private lemma double_bumpProto_mem_holderSeminormClass_one (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    (fun x ↦ 2 * bumpProto d β x) ∈ holderSeminormClass d β 1 := by
  have hhalf := bumpProto_mem_holderSeminormClass_half d β
  by_cases hβ1 : β ≤ 1
  · rw [mem_holderSeminormClass_of_mem_Ioc ⟨hβ, hβ1⟩] at hhalf ⊢
    intro x y; rw [← mul_sub, abs_mul, abs_of_pos two_pos]; linarith [hhalf x y]
  · rw [mem_holderSeminormClass_of_one_lt (not_le.mp hβ1)] at hhalf ⊢
    refine ⟨isTimesDifferentiable_of_contDiff_top (contDiff_const.mul (contDiff_bumpProto d β)) _,
      fun x y ↦ ?_⟩
    have hd2 : ∀ w, iteratedFDeriv ℝ (strictFloorNat β) ((2 : ℝ) • bumpProto d β) w =
        (2 : ℝ) • iteratedFDeriv ℝ (strictFloorNat β) (bumpProto d β) w := fun _ ↦
      iteratedFDeriv_const_smul_apply ((contDiff_bumpProto d β).contDiffAt.of_le (by simp))
    change ‖iteratedFDeriv ℝ (strictFloorNat β) ((2 : ℝ) • bumpProto d β) x -
      iteratedFDeriv ℝ (strictFloorNat β) ((2 : ℝ) • bumpProto d β) y‖ ≤ _
    rw [hd2 x, hd2 y, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    linarith [hhalf.2 x y]
private lemma norm_iteratedFDeriv_double_bumpProto {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    ∀ k ≤ strictFloorNat β, ∀ x : Euc d,
      ‖iteratedFDeriv ℝ k (fun w ↦ 2 * bumpProto d β w) x‖ ≤ (3 : ℝ) ^ (strictFloorNat β + 1) :=
  norm_iteratedFDeriv_le_three_pow_of_support_ball hd hβ
    (double_bumpProto_mem_holderSeminormClass_one d hβ)
    ((contDiff_const.mul (contDiff_bumpProto d β)).of_le (by simp)) fun _ hw ↦ by
      rw [← support_bumpProto d β, Function.mem_support]
      exact right_ne_zero_of_mul (Function.mem_support.mp hw)
private lemma stubbleBumpScalar_mem_holderClassScalar_half {d : ℕ} (hd : 0 < d) {β : ℝ}
    (hβ : 0 < β) {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ r : ℝ} (hLβ : 0 < Lβ)
    (hL_ge : ∀ k, stubbleM0 β * Lβ ≤ L k) (hr_pos : 0 < r) (hr_one : r ≤ 1) (z : Euc d) :
    (fun x ↦ Lβ * r ^ β * bumpProto d β (r⁻¹ • (x - z))) ∈
      holderClassScalar d β L (Lβ / 2) := by
  have hM2 := norm_iteratedFDeriv_double_bumpProto hd hβ
  rw [show (fun x ↦ Lβ * r ^ β * bumpProto d β (r⁻¹ • (x - z))) =
      scaledShift β (Lβ / 2) r 0 z (fun w ↦ 2 * bumpProto d β w) by
    ext x; simp [scaledShift_apply]; ring]
  have hL_pos : ∀ k, 0 < L k := fun k ↦ (mul_pos (stubbleM0_pos β) hLβ).trans_le (hL_ge k)
  have hr_rmax : r ≤ rmaxScale β L (Lβ / 2) 0 (fun _ ↦ (3 : ℝ) ^ (strictFloorNat β + 1)) := by
    refine hr_one.trans ?_; rw [rmaxScale_def, Finset.le_inf'_iff]; intro k _
    split_ifs with hk
    · subst hk; simpa using Real.one_le_rpow
        ((one_le_div (by positivity)).mpr (by dsimp [stubbleM0] at hL_ge; linarith [hL_ge 0]))
        (one_div_nonneg.mpr hβ.le)
    · have hk_lt : (k.1 : ℝ) < β :=
        lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (strictFloorNat_lt_self hβ)
      exact Real.one_le_rpow ((one_le_div (by positivity)).mpr
        (by dsimp [stubbleM0] at hL_ge; linarith [hL_ge k]))
        (one_div_nonneg.mpr (sub_pos.mpr hk_lt).le)
  exact scaledShift_mem_holderClassScalar_of_le_rmaxScale hβ
    (double_bumpProto_mem_holderSeminormClass_one d hβ)
    (isTimesDifferentiable_of_contDiff_top (contDiff_const.mul (contDiff_bumpProto d β)) _)
    (half_pos hLβ) hr_pos (by simpa using hL_pos 0) (fun k _ ↦ (hL_pos k).le)
    (fun _ ↦ by positivity)
    (fun w ↦ by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM2 0 (Nat.zero_le _) w)
    (fun k _ w ↦ hM2 k.1 (Nat.lt_succ_iff.mp k.2) w) hr_rmax
private lemma firstCoordBumpField_mem_odeSmoothClass {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ : ℝ} (hL_nn : ∀ k, 0 ≤ L k) (hLβ : 0 ≤ Lβ)
    {g : Euc d → ℝ} (hg : g ∈ holderClassScalar d β L Lβ) :
    (fun x : Euc d ↦ g x • basisVec ⟨0, hd⟩) ∈ odeSmoothClass d β L Lβ := by
  rw [mem_odeSmoothClass_iff]; intro j; by_cases hj : j = ⟨0, hd⟩
  · subst hj; simpa [basisVec_ofLp] using hg
  · simpa [basisVec_ofLp, hj] using const_mem_holderClassScalar hβ (by simp [hL_nn 0]) hL_nn hLβ
private lemma stubbleBumpField_mem_odeSmoothClass {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ r : ℝ} (hLβ : 0 < Lβ)
    (hL_ge : ∀ k, stubbleM0 β * Lβ ≤ L k) (hr_pos : 0 < r) (hr_one : r ≤ 1) (z : Euc d) :
    stubbleBumpField hd β Lβ z r ∈ odeSmoothClass d β L Lβ := by
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ (mul_pos (stubbleM0_pos β) hLβ).le.trans (hL_ge k)
  rcases mem_holderClassScalar_iff.mp
    (stubbleBumpScalar_mem_holderClassScalar_half hd hβ hLβ hL_ge hr_pos hr_one z) with ⟨hs, hk⟩
  exact firstCoordBumpField_mem_odeSmoothClass hd hβ hL_nn hLβ.le
    (mem_holderClassScalar_iff.mpr ⟨holderSeminormClass_mono (by linarith) hs, hk⟩)
private lemma support_stubbleBumpScalar_subset_ball {d : ℕ} {β Lβ r : ℝ} (hr : 0 < r)
    (z : Euc d) :
    Function.support (fun x ↦ Lβ * r ^ β * bumpProto d β (r⁻¹ • (x - z))) ⊆ Metric.ball z r := by
  intro x hx
  have hmem : r⁻¹ • (x - z) ∈ Metric.ball (0 : Euc d) 1 := by
    rw [← support_bumpProto d β, Function.mem_support]
    exact right_ne_zero_of_mul (Function.mem_support.mp hx)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)] at hmem
  rw [Metric.mem_ball, dist_eq_norm]; simpa using (inv_mul_lt_iff₀ hr).mp hmem
private lemma sum_stubbleBumpField_mem_odeSmoothClass {d J : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ r : ℝ} (hLβ : 0 < Lβ)
    (hL_ge : ∀ k, stubbleM0 β * Lβ ≤ L k) (hr_pos : 0 < r) (hr_one : r ≤ 1)
    {z : Fin J → Euc d} (hsep : Pairwise fun i j ↦ 2 * r ≤ ‖z i - z j‖) :
    (fun x ↦ ∑ j : Fin J, stubbleBumpField hd β Lβ (z j) r x) ∈ odeSmoothClass d β L Lβ := by
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ (mul_pos (stubbleM0_pos β) hLβ).le.trans (hL_ge k)
  let g : Fin J → Euc d → ℝ := fun j x ↦ Lβ * r ^ β * bumpProto d β (r⁻¹ • (x - z j))
  have hg_class : ∀ j : Fin J, g j ∈ holderClassScalar d β L (Lβ / 2) :=
    fun j ↦ stubbleBumpScalar_mem_holderClassScalar_half hd hβ hLβ hL_ge hr_pos hr_one (z j)
  have hsum_scalar : (fun x ↦ ∑ j : Fin J, g j x) ∈ holderClassScalar d β L Lβ := by
    have hadd := add_tsum_mem_holderClassScalar_of_disjoint_balls hd hβ
      (z := z) (r := r) (g := g) (L_pert := fun m ↦ 2 * L m) (Lβ_pert := Lβ)
      (c := 0) (L := L) (Lβ := Lβ) (fun i j hij ↦ by rw [dist_eq_norm]; exact hsep hij)
      (fun j ↦ support_stubbleBumpScalar_subset_ball hr_pos (z j))
      (fun j ↦ contDiff_const.mul ((contDiff_bumpProto d β).comp
        ((contDiff_id.sub contDiff_const).const_smul r⁻¹)))
      (fun _ ↦ ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩) hLβ.le
      (fun j ↦ (mem_holderClassScalar_iff.mp (hg_class j)).1)
      (fun m j x ↦ by
        linarith [norm_iteratedFDeriv_le_of_mem_holderSeminormClass_nat (hL_nn m)
          ((mem_holderClassScalar_iff.mp (hg_class j)).2 m) x])
      (by rw [abs_zero, zero_add]; linarith) (fun _ _ ↦ by linarith) le_rfl
      (fun m ↦ mul_nonneg zero_le_two (hL_nn m))
    simpa [tsum_fintype] using hadd
  simpa [stubbleBumpField, g, ← Finset.sum_smul] using
    firstCoordBumpField_mem_odeSmoothClass hd hβ hL_nn hLβ.le hsum_scalar
private lemma odeFlow_eq_self_of_apply_eq_zero {d : ℕ} {f : VF d}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) {x : Euc d} (hx : f x = 0) (t : ℝ) : odeFlow f x t = x :=
  (congrFun (eq_odeFlow_of_hasDerivAt hf fun s ↦ hx ▸ hasDerivAt_const s x) t).symm
private lemma odeFlow_mem_ball_of_support_subset {d : ℕ} {f : VF d}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) {z : Euc d} {r : ℝ}
    (hsupp : Function.support f ⊆ Metric.ball z r) {x : Euc d} (hx : x ∈ Metric.ball z r)
    (t : ℝ) : odeFlow f x t ∈ Metric.ball z r := by
  by_contra hnot
  have hfy : f (odeFlow f x t) = 0 := by
    by_contra hne; exact hnot (hsupp (Function.mem_support.mpr hne))
  have hback := odeFlow_eq_self_of_apply_eq_zero hf hfy (-t)
  rw [odeFlow_semigroup hf x t (-t), add_neg_cancel, odeFlow_zero] at hback; exact hnot (hback ▸ hx)
private lemma support_stubbleBumpField_subset_ball {d : ℕ} (hd : 0 < d) {β Lβ r : ℝ}
    (hr : 0 < r) (z : Euc d) :
    Function.support (stubbleBumpField hd β Lβ z r) ⊆ Metric.ball z r := fun _ hw ↦ by
  refine support_stubbleBumpScalar_subset_ball (β := β) (Lβ := Lβ) hr z ?_
  rw [Function.mem_support]; intro h0; exact hw (by simp [stubbleBumpField, h0])
private lemma stubbleObs_bump_eq_of_notMem_ball {d m : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ r : ℝ} (hLβ : 0 < Lβ)
    (hL_ge : ∀ k, stubbleM0 β * Lβ ≤ L k) (hr_pos : 0 < r) (hr_one : r ≤ 1)
    {nObs : Fin m → ℕ} {xInit : Fin m → Euc d} {t : (j : Fin m) → Fin (nObs j) → ℝ} {z : Euc d}
    {k : Fin (∑ j, nObs j)} (hk : xInit (obsIndexEquiv nObs k).1 ∉ Metric.ball z r) :
    stubbleObs nObs xInit t (stubbleBumpField hd β Lβ z r) k = stubbleObs nObs xInit t 0 k := by
  have hL_nn : ∀ idx, 0 ≤ L idx := fun idx ↦ (mul_pos (stubbleM0_pos β) hLβ).le.trans (hL_ge idx)
  have hθ_lip := exists_lipschitzWith_of_mem_odeSmoothClass hβ hL_nn hLβ.le
    (stubbleBumpField_mem_odeSmoothClass hd (zero_lt_one.trans_le hβ) hLβ hL_ge hr_pos hr_one z)
  have hz0 : stubbleBumpField hd β Lβ z r (xInit (obsIndexEquiv nObs k).1) = 0 := by
    by_contra hne
    exact hk (support_stubbleBumpField_subset_ball hd hr_pos z (Function.mem_support.mpr hne))
  simp [stubbleObs_apply, odeFlow_eq_self_of_apply_eq_zero hθ_lip hz0]
private lemma odeFlow_sum_stubbleBumpField_sub {d J : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ r : ℝ} (hLβ : 0 < Lβ)
    (hL_ge : ∀ k, stubbleM0 β * Lβ ≤ L k) (hr_pos : 0 < r) (hr_one : r ≤ 1)
    {z : Fin J → Euc d} (hsep : Pairwise fun i j ↦ 2 * r ≤ ‖z i - z j‖) (x : Euc d) (t : ℝ) :
    odeFlow (fun w ↦ ∑ j : Fin J, stubbleBumpField hd β Lβ (z j) r w) x t - x =
      ∑ j : Fin J, (odeFlow (stubbleBumpField hd β Lβ (z j) r) x t - x) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ (mul_pos (stubbleM0_pos β) hLβ).le.trans (hL_ge k)
  let θ := fun w ↦ ∑ j : Fin J, stubbleBumpField hd β Lβ (z j) r w
  have hθ_lip := exists_lipschitzWith_of_mem_odeSmoothClass hβ hL_nn hLβ.le
    (sum_stubbleBumpField_mem_odeSmoothClass hd hβ_pos hLβ hL_ge hr_pos hr_one hsep)
  have hj_lip : ∀ j : Fin J, ∃ K : ℝ≥0, LipschitzWith K (stubbleBumpField hd β Lβ (z j) r) :=
    fun j ↦ exists_lipschitzWith_of_mem_odeSmoothClass hβ hL_nn hLβ.le
      (stubbleBumpField_mem_odeSmoothClass hd hβ_pos hLβ hL_ge hr_pos hr_one (z j))
  have hj_supp : ∀ j, Function.support (stubbleBumpField hd β Lβ (z j) r) ⊆ Metric.ball (z j) r :=
    fun j ↦ support_stubbleBumpField_subset_ball hd hr_pos (z j)
  have hdisj : Pairwise fun i j : Fin J ↦ Disjoint (Metric.ball (z i) r) (Metric.ball (z j) r) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ by
      have h1 : ‖w - z i‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hwi
      have h2 : ‖w - z j‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hwj
      have htri := norm_add_le (z i - w) (w - z j)
      rw [sub_add_sub_cancel, norm_sub_rev (z i) w] at htri; linarith [hsep hij]
  by_cases hex : ∃ j₀ : Fin J, x ∈ Metric.ball (z j₀) r
  · rcases hex with ⟨j₀, hj₀⟩
    have hout : ∀ j : Fin J, j ≠ j₀ → ∀ y ∈ Metric.ball (z j₀) r,
        stubbleBumpField hd β Lβ (z j) r y = 0 := fun j hj _ hy ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hj.symm) hy (hj_supp j (Function.mem_support.mpr hne))
    let γ : ℝ → Euc d := odeFlow (stubbleBumpField hd β Lβ (z j₀) r) x
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (θ (γ s)) s := fun s ↦ by
      have hmem := odeFlow_mem_ball_of_support_subset (hj_lip j₀) (hj_supp j₀) hj₀ s
      rw [show θ (γ s) = _ from Finset.sum_eq_single j₀ (fun j _ hj ↦ hout j hj (γ s) hmem)
        (by simp)]
      exact hasDerivAt_odeFlow (hj_lip j₀) x s
    have hu := eq_odeFlow_of_hasDerivAt hθ_lip hγ_deriv
    rw [show γ 0 = x from odeFlow_zero _ x] at hu
    rw [congrFun hu.symm t, Finset.sum_eq_single j₀ (fun j _ hj ↦ by
      rw [odeFlow_eq_self_of_apply_eq_zero (hj_lip j) (hout j hj x hj₀) t, sub_self]) (by simp)]
  · push Not at hex
    have hx_zero : ∀ j : Fin J, stubbleBumpField hd β Lβ (z j) r x = 0 := fun j ↦ by
      by_contra hne; exact hex j (hj_supp j (Function.mem_support.mpr hne))
    rw [odeFlow_eq_self_of_apply_eq_zero hθ_lip (Finset.sum_eq_zero fun j _ ↦ hx_zero j) t,
      sub_self, Finset.sum_eq_zero fun j _ ↦ by
        rw [odeFlow_eq_self_of_apply_eq_zero (hj_lip j) (hx_zero j) t, sub_self]]
private lemma stubble_obs_product_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Ccvr : ℝ} (hLβ : 0 < Lβ)
    (hL_ge : ∀ k, stubbleM0 β * Lβ ≤ L k) {nObs : Fin m → ℕ} {xInit : Fin m → Euc d}
    (hCover : HasCover xInit Ccvr) {T : Fin m → ℝ} (hT : ∀ j, 0 < T j)
    {t : (j : Fin m) → Fin (nObs j) → ℝ} (ht : ∀ j i, t j i ∈ Set.Icc 0 (T j))
    {r : ℝ} (hr_lo : (1 / 2 : ℝ) * (Ccvr * (m : ℝ)) ^ (-(1 / (d : ℝ))) ≤ r) (hr_hi : r ≤ 1 / 2) :
    let q : VF d → Fin (∑ j, nObs j) → Euc d := fun _ k ↦ xInit (obsIndexEquiv nObs k).1
    psiMaxOn (unitCube d) (stubbleObs nObs xInit t) 0 (stubbleBumpField hd β Lβ) r ^ 2 *
      chiCountOn (unitCube d) q 0 r ≤
      ENNReal.ofReal (((2 : ℝ) ^ d * stubbleM0 β ^ 2 * Ccvr * Lβ ^ 2 *
        ((m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2)) * r ^ (2 * β + (d : ℝ))) := by
  intro q; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ; have hCcvr : 0 < Ccvr := hCover.pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hTmax_pos : 0 < maxObsTime hm T := (hT ⟨0, hm⟩).trans_le (le_maxObsTime hm T ⟨0, hm⟩)
  have hr_pos : 0 < r :=
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos hCcvr hm_pos) _)).trans_le hr_lo
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ (mul_pos (stubbleM0_pos β) hLβ).le.trans (hL_ge k)
  have hM0_pos : 0 < stubbleM0 β := stubbleM0_pos β
  have hpsi : psiMaxOn (unitCube d) (stubbleObs nObs xInit t) 0 (stubbleBumpField hd β Lβ) r ≤
      ENNReal.ofReal (stubbleM0 β * Lβ * maxObsTime hm T * r ^ β) := by
    refine psiMaxOn_le_of_forall fun z _ k ↦ ?_
    let j := (obsIndexEquiv nObs k).1; let i := (obsIndexEquiv nObs k).2
    have hθ_mem := stubbleBumpField_mem_odeSmoothClass hd hβ_pos hLβ hL_ge hr_pos
      (hr_hi.trans (by norm_num)) z
    have hnorm_θ : ∀ w, ‖stubbleBumpField hd β Lβ z r w‖ ≤ Lβ * r ^ β * stubbleM0 β := fun w ↦ by
      rw [stubbleBumpField, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (mul_pos hLβ (Real.rpow_pos_of_pos hr_pos β))]
      have h0 := norm_iteratedFDeriv_double_bumpProto hd hβ_pos 0 (Nat.zero_le _) (r⁻¹ • (w - z))
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at h0
      exact mul_le_mul_of_nonneg_left (by dsimp [stubbleM0]; linarith) (by positivity)
    change ‖odeFlow (stubbleBumpField hd β Lβ z r) (xInit j) (t j i) -
      odeFlow 0 (xInit j) (t j i)‖ ≤ _
    rw [odeFlow_zero_field,
      odeFlow_eq_integral_of_mem_odeSmoothClass hβ hL_nn hLβ.le hθ_mem (xInit j) (t j i),
      add_sub_cancel_left]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t j i)
      fun s _ ↦ hnorm_θ (odeFlow (stubbleBumpField hd β Lβ z r) (xInit j) s)
    rw [sub_zero, abs_of_nonneg (ht j i).1] at hint
    exact hint.trans ((mul_le_mul_of_nonneg_left
      ((ht j i).2.trans (le_maxObsTime hm T j)) (by positivity)).trans_eq (by ring))
  have hchi : chiCountOn (unitCube d) q 0 r ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * Ccvr * (m : ℝ) * (maxObsCount nObs : ℝ) * r ^ d) := by
    refine chiCountOn_le_of_ball_two_mul fun y hy ↦ ?_
    let B_j := Finset.univ.filter fun j : Fin m ↦ dist (xInit j) y < 2 * r
    have hcard_eq : (Finset.univ.filter fun k : Fin (∑ j, nObs j) ↦ dist (q 0 k) y < 2 * r).card =
        ∑ j ∈ B_j, nObs j := by
      let S_sig := Finset.univ.filter fun p : Σ j : Fin m, Fin (nObs j) ↦ dist (xInit p.1) y < 2 * r
      have h1 : (Finset.univ.filter fun k : Fin (∑ j, nObs j) ↦ dist (q 0 k) y < 2 * r).card =
          S_sig.card := Finset.card_bij (fun k _ ↦ obsIndexEquiv nObs k)
        (fun k hk ↦ by simpa [S_sig, q] using hk) (fun _ _ _ _ h ↦ (obsIndexEquiv nObs).injective h)
        (fun p hp ↦ ⟨(obsIndexEquiv nObs).symm p, by simpa [S_sig, q] using hp,
          (obsIndexEquiv nObs).apply_symm_apply p⟩)
      rw [h1, show S_sig = B_j.sigma fun _ ↦ Finset.univ by ext p; simp [S_sig, B_j],
        Finset.card_sigma]; simp
    have hsum_le : (∑ j ∈ B_j, nObs j : ℝ) ≤ (B_j.card : ℝ) * (maxObsCount nObs : ℝ) := by
      exact_mod_cast (Finset.sum_le_sum fun j _ ↦ le_maxObsCount nObs j).trans_eq (by simp)
    have h1_le : 1 ≤ Ccvr * (2 * r) ^ d * (m : ℝ) := by
      have hd_pow := Real.rpow_le_rpow (by positivity)
        (by linarith : (Ccvr * (m : ℝ)) ^ (-(1 / (d : ℝ))) ≤ 2 * r) hd_pos.le
      rw [← Real.rpow_mul (by positivity),
        show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp [hd_pos.ne'], Real.rpow_neg_one,
        Real.rpow_natCast] at hd_pow
      have hmul := mul_le_mul_of_nonneg_left hd_pow (mul_pos hCcvr hm_pos).le
      rw [mul_inv_cancel₀ (mul_pos hCcvr hm_pos).ne'] at hmul; linarith
    have hB_le : (B_j.card : ℝ) ≤ (2 : ℝ) ^ d * Ccvr * (m : ℝ) * r ^ d :=
      (hCover.card_filter_le hm hy (by positivity)).trans
        ((max_eq_right h1_le).le.trans_eq (by rw [mul_pow]; ring))
    rw [hcard_eq, Nat.cast_sum]
    linarith [mul_le_mul_of_nonneg_right hB_le (Nat.cast_nonneg (maxObsCount nObs))]
  refine (mul_le_mul (pow_le_pow_left' hpsi 2) hchi bot_le bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1
  have hr_comb : (r ^ β) ^ 2 * r ^ d = r ^ (2 * β + (d : ℝ)) := by
    rw [← Real.rpow_natCast (r ^ β) 2, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r d,
      ← Real.rpow_add hr_pos]; congr 1; push_cast; ring
  linear_combination ((2 : ℝ) ^ d * stubbleM0 β ^ 2 * Ccvr * (m : ℝ) * (maxObsCount nObs : ℝ) *
    maxObsTime hm T ^ 2 * Lβ ^ 2) * hr_comb
private lemma stubbleBumpField_master_hyps {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {β : ℝ}
    (hβ : 1 ≤ β) {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Ccvr : ℝ} (hLβ : 0 < Lβ)
    (hL_ge : ∀ k, stubbleM0 β * Lβ ≤ L k) {nObs : Fin m → ℕ} (hnObs : ∀ j, 0 < nObs j)
    {xInit : Fin m → Euc d} (hCover : HasCover xInit Ccvr) {T : Fin m → ℝ} (hT : ∀ j, 0 < T j)
    {t : (j : Fin m) → Fin (nObs j) → ℝ} (ht : ∀ j i, t j i ∈ Set.Icc 0 (T j)) :
    let ρMinus : ℝ := (1 / 2 : ℝ) * (Ccvr * (m : ℝ)) ^ (-(1 / (d : ℝ)))
    let q : VF d → Fin (∑ j, nObs j) → Euc d := fun _ k ↦ xInit (obsIndexEquiv nObs k).1
    0 < ρMinus ∧ (0 : ℝ) < (maxObsCount nObs : ℝ) ∧ 0 < maxObsTime hm T ∧
    (0 : VF d) ∈ odeSmoothClass d β L Lβ ∧
    (∀ r ∈ Set.Icc ρMinus (1 / 2 : ℝ), ∀ z, (Metric.ball z r ∩ unitCube d).Nonempty →
      stubbleBumpField hd β Lβ z r ∈ odeSmoothClass d β L Lβ) ∧
    (∀ r ∈ Set.Icc ρMinus (1 / 2 : ℝ), ∀ z, (Metric.ball z r ∩ unitCube d).Nonempty →
      ∀ x ∈ unitCube d, stubbleBumpField hd β Lβ z r x =
        r ^ β • stubbleRefVec hd β Lβ (r⁻¹ • (x - z)) + 0) ∧
    (∀ r ∈ Set.Icc ρMinus (1 / 2 : ℝ), ∀ z, (Metric.ball z r ∩ unitCube d).Nonempty →
      ∀ k : Fin (∑ j, nObs j), q 0 k ∉ Metric.ball z r →
        stubbleObs nObs xInit t (stubbleBumpField hd β Lβ z r) k =
          stubbleObs nObs xInit t 0 k) ∧
    (∀ r ∈ Set.Icc ρMinus (1 / 2 : ℝ),
      psiMaxOn (unitCube d) (stubbleObs nObs xInit t) 0 (stubbleBumpField hd β Lβ) r ^ 2 *
        chiCountOn (unitCube d) q 0 r ≤
        ENNReal.ofReal (((2 : ℝ) ^ d * stubbleM0 β ^ 2 * Ccvr * Lβ ^ 2 *
          ((m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2)) *
          r ^ (2 * β + (d : ℝ)))) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hL_nn : ∀ k, 0 ≤ L k := fun k ↦ (mul_pos (stubbleM0_pos β) hLβ).le.trans (hL_ge k)
  have hCcvr : 0 < Ccvr := hCover.pos
  have hρ : 0 < (1 / 2 : ℝ) * (Ccvr * (m : ℝ)) ^ (-(1 / (d : ℝ))) := by
    have := Nat.cast_pos (α := ℝ).mpr hm; positivity
  refine ⟨hρ, Nat.cast_pos.mpr ((hnObs ⟨0, hm⟩).trans_le (le_maxObsCount nObs ⟨0, hm⟩)),
    (hT ⟨0, hm⟩).trans_le (le_maxObsTime hm T ⟨0, hm⟩),
    zeroField_mem_odeSmoothClass hβ_pos hL_nn hLβ.le,
    fun r hr z _ ↦ stubbleBumpField_mem_odeSmoothClass hd hβ_pos hLβ hL_ge
      (hρ.trans_le hr.1) (hr.2.trans (by norm_num)) z,
    fun _ _ _ _ _ _ ↦ by
      simp [stubbleBumpField, stubbleRefVec, smul_smul, mul_assoc, mul_left_comm],
    fun r hr _ _ _ hk ↦ stubbleObs_bump_eq_of_notMem_ball hd hβ hLβ hL_ge
      (hρ.trans_le hr.1) (hr.2.trans (by norm_num)) hk,
    fun r hr ↦ stubble_obs_product_le hd hm hβ hLβ hL_ge hCover hT ht hr.1 hr.2⟩
private lemma supNorm_stubbleRef_eq {d : ℕ} (hd : 0 < d) (β : ℝ) {Lβ : ℝ} (hLβ : 0 < Lβ) :
    supNorm (stubbleRefVec hd β Lβ) = Lβ * bumpProto d β 0 := by
  have hbound : ∀ x, ‖stubbleRefVec hd β Lβ x‖ ≤ Lβ * bumpProto d β 0 := fun x ↦ by
    rw [stubbleRefVec, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hLβ.le (bumpProto_nonneg d β x)), bumpProto_def, bumpProto_def,
      norm_zero]
    exact mul_le_mul_of_nonneg_left ((isMonotoneKernel_bumpKernel d β).mono le_rfl (norm_nonneg x))
      hLβ.le
  refine le_antisymm (supNorm_le_of_forall_le (mul_pos hLβ (bumpProto_zero_pos d β)).le hbound) ?_
  have hg0 : ‖stubbleRefVec hd β Lβ 0‖ = Lβ * bumpProto d β 0 := by
    rw [stubbleRefVec, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos hLβ (bumpProto_zero_pos d β))]
  exact hg0 ▸ norm_le_supNorm ⟨_, hbound⟩ 0
private lemma lpNorm_stubbleUnitRef_pos {d : ℕ} (hd : 0 < d) (β : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    0 < lpNorm (stubbleRefVec hd β 1) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; let g₀ := stubbleRefVec hd β 1
  have hg₀_memLp : MemLp g₀ (ENNReal.ofReal p) volume :=
    (continuous_stubbleRefVec hd β 1).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
        ((support_stubbleRefVec_subset hd β 1).trans Metric.ball_subset_closedBall))
  have hbhalf : 0 < bumpKernel d β (1 / 2) :=
    lt_of_le_of_ne ((isNonnegKernel_bumpKernel d β).nonneg _)
      (Ne.symm (Function.mem_support.mp (by rw [support_bumpKernel]; norm_num)))
  have hlint_pos : 0 < ∫⁻ x, ‖g₀ x‖ₑ ^ p ∂volume := by
    refine lt_of_lt_of_le ?_ (setLIntegral_le_lintegral (Metric.ball 0 (1 / 2)) _)
    have hon : ∀ x ∈ Metric.ball (0 : Euc d) (1 / 2),
        ENNReal.ofReal (bumpKernel d β (1 / 2) ^ p) ≤ ‖g₀ x‖ₑ ^ p := fun x hx ↦ by
      have hx_le : ‖x‖ ≤ 1 / 2 := (by simpa [Metric.mem_ball, dist_zero_right] using hx : _ < _).le
      have hge : bumpKernel d β (1 / 2) ≤ ‖g₀ x‖ := by
        dsimp only [g₀]; rw [stubbleRefVec, one_mul, norm_smul, norm_basisVec, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (bumpProto_nonneg _ _ _), bumpProto_def]
        exact (isMonotoneKernel_bumpKernel d β).mono (norm_nonneg x) hx_le
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hbhalf.le hge hp_pos.le)
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (bumpKernel d β (1 / 2) ^ p) *
            volume (Metric.ball (0 : Euc d) (1 / 2)) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hbhalf p)).ne'
            (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      _ = ∫⁻ (_ : Euc d) in Metric.ball 0 (1 / 2),
            ENNReal.ofReal (bumpKernel d β (1 / 2) ^ p) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Metric.ball 0 (1 / 2), ‖g₀ x‖ₑ ^ p ∂volume :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hon
  have hfin : eLpNorm g₀ (ENNReal.ofReal p) volume ≠ ⊤ := hg₀_memLp.eLpNorm_lt_top.ne
  have heq := eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    hg₀_memLp.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp_pos.le, eLpNorm'_eq_lintegral_eNorm] at heq
  rw [lpNorm]; refine ENNReal.toReal_pos ?_ hfin
  rw [heq]; exact (ENNReal.rpow_pos hlint_pos fun htop ↦ hfin (by
    rw [heq, htop, ENNReal.top_rpow_of_pos (by positivity)])).ne'

/-! ### 3. Detailed probabilistic lower bounds and supremum-condition counterexample -/

private lemma rhoMinus_rpow_neg_gamma {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {β Ccvr : ℝ}
    (hCcvr : 0 < Ccvr) :
    ((1 / 2 : ℝ) * (Ccvr * (m : ℝ)) ^ (-(1 / (d : ℝ)))) ^ (-(2 * β + (d : ℝ))) =
      (2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ d * (Ccvr * (m : ℝ)) *
        (Ccvr * (m : ℝ)) ^ (2 * β / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcm_pos : 0 < Ccvr * (m : ℝ) := mul_pos hCcvr (Nat.cast_pos.mpr hm)
  rw [Real.mul_rpow (by norm_num) (by positivity),
    show ((1 / 2 : ℝ) ^ (-(2 * β + (d : ℝ)))) = (2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ d by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
        Real.rpow_add two_pos, Real.rpow_natCast],
    ← Real.rpow_mul hcm_pos.le, show -(1 / (d : ℝ)) * -(2 * β + (d : ℝ)) = 1 + 2 * β / (d : ℝ) by
      field_simp [hd_pos.ne']; ring, Real.rpow_add hcm_pos, Real.rpow_one]; ring
private lemma stubble_master_cond_lo {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {β Cnoise Ccvr Lβ A : ℝ}
    {nObs : Fin m → ℕ} {T : Fin m → ℝ} (hCcvr : 0 < Ccvr)
    (hcond : (A * stubbleM0 β ^ 2 / (2 : ℝ) ^ (2 * β)) * Cnoise * Lβ ^ 2 *
      (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 ≤ (Ccvr * (m : ℝ)) ^ (2 * β / (d : ℝ))) :
    A * Cnoise * ((2 : ℝ) ^ d * stubbleM0 β ^ 2 * Ccvr * Lβ ^ 2 *
      ((m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2)) ≤
      ((1 / 2 : ℝ) * (Ccvr * (m : ℝ)) ^ (-(1 / (d : ℝ)))) ^ (-(2 * β + (d : ℝ))) := by
  rw [rhoMinus_rpow_neg_gamma hd hm hCcvr]
  have hmul := mul_le_mul_of_nonneg_left hcond
    (by positivity : 0 ≤ (2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ d * (Ccvr * (m : ℝ)))
  have hlhs : ((2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ d * (Ccvr * (m : ℝ))) *
      ((A * stubbleM0 β ^ 2 / (2 : ℝ) ^ (2 * β)) * Cnoise * Lβ ^ 2 *
        (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2) =
      A * Cnoise * ((2 : ℝ) ^ d * stubbleM0 β ^ 2 * Ccvr * Lβ ^ 2 *
        ((m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2)) := by
    field_simp [(Real.rpow_pos_of_pos two_pos (2 * β)).ne']
  linarith
lemma minimax_loss_mono_gen {Obs Param : Type*} [MeasurableSpace Obs]
    {Θ₁ Θ₂ : Set Param} (hΘ₁ : Θ₁.Nonempty) (hsub : Θ₁ ⊆ Θ₂) (P : Param → Measure Obs)
    (hP : ∀ θ ∈ Θ₂, IsProbabilityMeasure (P θ)) (loss : Param → Param → ℝ≥0∞)
    {c₀ c₁ c₂ r₁ r₂ : ℝ} (hc₁ : 0 < c₁) (hc_le : c₁ * c₀ ≤ c₂) (hr : r₂ ≤ c₁ * r₁) :
    (⨅ fHat : Obs → Param, ⨆ θ : Θ₁,
        (P θ.1).real {y | ENNReal.ofReal r₁ ≤ ENNReal.ofReal c₀ * loss (fHat y) θ.1}) ≤
      ⨅ fHat : Obs → Param, ⨆ θ : Θ₂,
        (P θ.1).real {y | ENNReal.ofReal r₂ ≤ ENNReal.ofReal c₂ * loss (fHat y) θ.1} := by
  have : Nonempty Param := ⟨hΘ₁.some⟩; have : Nonempty Θ₁ := hΘ₁.to_subtype
  have hb1 : BddBelow (Set.range fun g : Obs → Param ↦
      ⨆ θ : Θ₁, (P θ.1).real {y | ENNReal.ofReal r₁ ≤ ENNReal.ofReal c₀ * loss (g y) θ.1}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  refine le_ciInf fun fHat ↦ (ciInf_le hb1 fHat).trans (ciSup_le fun θ ↦ ?_)
  have hb2 : BddAbove (Set.range fun θ' : Θ₂ ↦
      (P θ'.1).real {y | ENNReal.ofReal r₂ ≤ ENNReal.ofReal c₂ * loss (fHat y) θ'.1}) :=
    ⟨1, by rintro _ ⟨θ', rfl⟩; have := hP θ'.1 θ'.2
           exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have := hP θ.1 (hsub θ.2)
  refine (measureReal_mono fun y hy ↦ ?_).trans (le_ciSup hb2 ⟨θ.1, hsub θ.2⟩)
  exact (ENNReal.ofReal_le_ofReal hr).trans ((ENNReal.ofReal_mul hc₁.le).le.trans
    ((mul_le_mul_right hy (ENNReal.ofReal c₁)).trans ((by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc₁.le] : _ =
        ENNReal.ofReal (c₁ * c₀) * loss (fHat y) θ.1).trans_le
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc_le) _))))
lemma minimax_loss_mono {Obs Param : Type*} [MeasurableSpace Obs]
    {Θ₁ Θ₂ : Set Param} (hΘ₁ : Θ₁.Nonempty) (hsub : Θ₁ ⊆ Θ₂) (P : Param → Measure Obs)
    (hP : ∀ θ ∈ Θ₂, IsProbabilityMeasure (P θ)) (loss : Param → Param → ℝ≥0∞)
    {c₁ c₂ r₁ r₂ : ℝ} (hc : 0 < c₁) (hc_le : c₁ ≤ c₂) (hr : r₂ ≤ c₁ * r₁) :
    (⨅ fHat : Obs → Param, ⨆ θ : Θ₁, (P θ.1).real {y | ENNReal.ofReal r₁ ≤ loss (fHat y) θ.1}) ≤
      ⨅ fHat : Obs → Param, ⨆ θ : Θ₂,
        (P θ.1).real {y | ENNReal.ofReal r₂ ≤ ENNReal.ofReal c₂ * loss (fHat y) θ.1} := by
  have h := minimax_loss_mono_gen hΘ₁ hsub P hP loss (c₀ := 1) (c₂ := c₂) hc
    ((mul_one c₁).trans_le hc_le) hr
  simpa only [ENNReal.ofReal_one, one_mul] using h
lemma minimax_loss_mono_one {Obs Param : Type*} [MeasurableSpace Obs]
    {Θ : Set Param} (hΘ : Θ.Nonempty) (P : Param → Measure Obs)
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (loss : Param → Param → ℝ≥0∞)
    {r₁ r₂ : ℝ} (hr : r₂ ≤ r₁) :
    (⨅ fHat : Obs → Param, ⨆ θ : Θ, (P θ.1).real {y | ENNReal.ofReal r₁ ≤ loss (fHat y) θ.1}) ≤
      ⨅ fHat : Obs → Param, ⨆ θ : Θ, (P θ.1).real {y | ENNReal.ofReal r₂ ≤ loss (fHat y) θ.1} := by
  have h := minimax_loss_mono_gen hΘ Subset.rfl P hP loss (c₀ := 1) (c₁ := 1) (c₂ := 1)
    one_pos (mul_one (1 : ℝ)).le (by simpa using hr)
  simpa only [ENNReal.ofReal_one, one_mul] using h
private lemma stubble_master_cond_hi {A K₀ Cnoise Ccvr Lβ M B : ℝ} (hA : 0 < A)
    (hK₀ : 0 < K₀) (hCnoise : 0 < Cnoise) (hCcvr : 0 < Ccvr) (hLβ : 0 < Lβ)
    (hcond : (B / (A * K₀)) * Cnoise⁻¹ * Ccvr⁻¹ * Lβ⁻¹ ^ 2 ≤ M) :
    B ≤ A * Cnoise * (K₀ * Ccvr * Lβ ^ 2 * M) := by
  have hmul := mul_le_mul_of_nonneg_left hcond (by positivity : 0 ≤ A * K₀ * Cnoise * Ccvr * Lβ ^ 2)
  have hlhs : (A * K₀ * Cnoise * Ccvr * Lβ ^ 2) * ((B / (A * K₀)) * Cnoise⁻¹ * Ccvr⁻¹ * Lβ⁻¹ ^ 2) =
      B := by field_simp [hA.ne', hK₀.ne', hCnoise.ne', hCcvr.ne', hLβ.ne']
  linarith [show (A * K₀ * Cnoise * Ccvr * Lβ ^ 2) * M = A * Cnoise * (K₀ * Ccvr * Lβ ^ 2 * M) by
    ring]
private lemma stubble_rate_factor_eq {A K₀ Ccvr Cnoise Lβ M β γ S : ℝ}
    (hA : 0 ≤ A) (hK₀ : 0 ≤ K₀) (hCcvr : 0 ≤ Ccvr) (hCnoise : 0 ≤ Cnoise) (hM : 0 ≤ M) :
    S * (A * Cnoise * (K₀ * Ccvr * Lβ ^ 2 * M)) ^ (-(β / γ)) =
      (S * (A * K₀) ^ (-(β / γ)) * (Ccvr * Cnoise * Lβ ^ 2) ^ (-(β / γ))) * M ^ (-(β / γ)) := by
  have h1 : 0 ≤ Ccvr * Cnoise * Lβ ^ 2 := by positivity
  rw [show A * Cnoise * (K₀ * Ccvr * Lβ ^ 2 * M) =
      ((A * K₀) * (Ccvr * Cnoise * Lβ ^ 2)) * M by ring,
    Real.mul_rpow (mul_nonneg (mul_nonneg hA hK₀) h1) hM, Real.mul_rpow (mul_nonneg hA hK₀) h1]
  ring

/-- **Theorem C.4(i)**: detailed pointwise
probabilistic minimax lower bound in the stubble model. -/
theorem stubble_probabilistic_details_pointwise {β : ℝ} (hβ : 1 ≤ β) :
    ∃ c_rmax > (0 : ℝ), ∃ c_lo > (0 : ℝ), ∀ {d : ℕ}, 0 < d →
      ∃ c_hi > (0 : ℝ), ∃ c_pt > (0 : ℝ),
        ∀ {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvr : ℝ},
          0 < Lβ → (∀ k, c_rmax * Lβ ≤ L k) →
          ∀ {m : ℕ} (hm : 0 < m) {nObs : Fin m → ℕ}, (∀ j, 0 < nObs j) →
          ∀ {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {T : Fin m → ℝ}, (∀ j, 0 < T j) →
          ∀ {t : (j : Fin m) → Fin (nObs j) → ℝ}, (∀ j i, t j i ∈ Set.Icc 0 (T j)) →
          ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasCover xInit Ccvr →
            let M : ℝ := (m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2
            c_lo * Cnoise * Lβ ^ 2 * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 ≤
              (Ccvr * (m : ℝ)) ^ (2 * β / (d : ℝ)) →
            c_hi * Cnoise⁻¹ * Ccvr⁻¹ * Lβ⁻¹ ^ 2 ≤ M → ∀ x₀ ∈ unitCube d,
              let C₁ : ℝ := c_pt * Lβ * (Ccvr * Cnoise * Lβ ^ 2) ^ (-(β / (2 * β + (d : ℝ))))
              (1 / 4 : ℝ) ≤ ⨅ fHat : (Fin (∑ j, nObs j) → EuclideanSpace ℝ (Fin d)) →
                  (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
                ⨆ f : odeSmoothClass d β L Lβ, (obsLaw (stubbleObs nObs xInit t f.1) P).real
                  {y | ENNReal.ofReal (C₁ * M ^ (-(β / (2 * β + (d : ℝ))))) ≤
                    pointwiseLoss x₀ (fHat y) f.1} := by
  have hM0_pos : 0 < stubbleM0 β := stubbleM0_pos β
  refine ⟨stubbleM0 β, hM0_pos, 2 * stubbleM0 β ^ 2 / (2 : ℝ) ^ (2 * β), by positivity,
    fun {d} hd ↦ ?_⟩
  let γ : ℝ := 2 * β + (d : ℝ); have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let K₀ : ℝ := (2 : ℝ) ^ d * stubbleM0 β ^ 2; have hK₀_pos : 0 < K₀ := by positivity
  let c_hi : ℝ := (2 : ℝ) ^ γ / (2 * K₀)
  let c_pt : ℝ := (1 / 2 : ℝ) * bumpProto d β 0 * (2 * K₀) ^ (-(β / γ))
  refine ⟨c_hi, by positivity, c_pt, by have := bumpProto_zero_pos d β; positivity,
    fun {L Lβ Cnoise Ccvr} hLβ hL_ge {m} hm {nObs} hnObs {xInit T} hT {t} ht {P} _ hNoise hCover ↦
      ?_⟩
  intro M hcond_lo hcond_hi x₀ hx₀ C₁
  obtain ⟨hρMinus_pos, _, _, hθ₀, hθAlt_mem, hθAlt_eq, hu_loc, hobs⟩ :=
    stubbleBumpField_master_hyps hd hm hβ hLβ hL_ge hnObs hCover hT ht
  have hCnoise : 0 < Cnoise := hNoise.pos; have hCcvr : 0 < Ccvr := hCover.pos
  have hM_pos : 0 < M := by have := Nat.cast_pos (α := ℝ).mpr hm; dsimp [M]; positivity
  have hhi : (1 / 2 : ℝ) ^ (-γ) ≤ 2 * Cnoise * (K₀ * Ccvr * Lβ ^ 2 * M) := by
    rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
    exact stubble_master_cond_hi two_pos hK₀_pos hCnoise hCcvr hLβ hcond_hi
  have hmaster := master_pointwise_lower_bound (X := unitCube d) (Θ := odeSmoothClass d β L Lβ)
    (q := fun _ k ↦ xInit (obsIndexEquiv nObs k).1) (u := stubbleObs nObs xInit t)
    (fTarget := id) (ζ := β) hNoise (continuous_stubbleRefVec hd β Lβ)
    (support_stubbleRefVec_subset hd β Lβ) (v₀ := 0) hθ₀ (fun _ _ ↦ rfl) hρMinus_pos (by norm_num)
    (θAlt := stubbleBumpField hd β Lβ) hθAlt_mem hθAlt_eq hu_loc (by positivity) hγ_pos hobs
    (stubble_master_cond_lo hd hm hCcvr hcond_lo) hhi hx₀
  dsimp only [id_eq] at hmaster
  refine hmaster.trans (minimax_loss_mono_one ⟨0, hθ₀⟩
    (fun θ ↦ obsLaw (stubbleObs nObs xInit t θ) P) (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P)
    (pointwiseLoss x₀) ?_)
  rw [supNorm_stubbleRef_eq hd β hLβ]
  refine (le_of_eq ?_).trans_eq (stubble_rate_factor_eq (A := 2) (K₀ := K₀)
    (S := (1 / 2 : ℝ) * (Lβ * bumpProto d β 0)) (β := β) (γ := γ)
    zero_le_two hK₀_pos.le hCcvr.le hCnoise.le hM_pos.le).symm
  dsimp [C₁, c_pt, γ]; ring

/-- **Theorem C.4(ii)** (`\label{thm:stubble:probabilistic:details}`, repaired): detailed supremum
probabilistic minimax lower bound in the stubble model. -/
theorem stubble_probabilistic_details_sup {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ c_rmax > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ),
      ∃ c_sup > (0 : ℝ),
        ∀ {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvr : ℝ},
          0 < Lβ → (∀ k, c_rmax * Lβ ≤ L k) →
          ∀ {m : ℕ} (hm : 0 < m) {nObs : Fin m → ℕ}, (∀ j, 0 < nObs j) →
          ∀ {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {T : Fin m → ℝ}, (∀ j, 0 < T j) →
          ∀ {t : (j : Fin m) → Fin (nObs j) → ℝ}, (∀ j i, t j i ∈ Set.Icc 0 (T j)) →
          ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasCover xInit Ccvr →
            let M : ℝ := (m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2
            c₁ * max 1 (Cnoise⁻¹ ^ 4) * Ccvr⁻¹ * Lβ⁻¹ ^ 2 ≤ M →
            c₂ * Cnoise * Lβ ^ 2 * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 ≤
              (Ccvr * (m : ℝ)) ^ (2 * β / (d : ℝ)) →
            c₃ * Cnoise⁻¹ * Ccvr⁻¹ * Lβ⁻¹ ^ 2 ≤ M / Real.log M →
            c₄ * max (Ccvr * Lβ ^ 2) (Ccvr⁻¹ ^ 2 * Lβ⁻¹ ^ 4) ≤ M →
            let C₁ : ℝ := c_sup * Lβ * (Cnoise * Ccvr * Lβ ^ 2) ^ (-(β / (2 * β + (d : ℝ))))
            (1 / 4 : ℝ) ≤ ⨅ fHat : (Fin (∑ j, nObs j) → EuclideanSpace ℝ (Fin d)) →
                (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
              ⨆ f : odeSmoothClass d β L Lβ, (obsLaw (stubbleObs nObs xInit t f.1) P).real
                {y | ENNReal.ofReal (C₁ * (M / Real.log M) ^ (-(β / (2 * β + (d : ℝ))))) ≤
                  supLoss (unitCube d) (fHat y) f.1} := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hM0_pos : 0 < stubbleM0 β := stubbleM0_pos β
  let γ : ℝ := 2 * β + (d : ℝ); have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let K₀ : ℝ := (2 : ℝ) ^ d * stubbleM0 β ^ 2; have hK₀_pos : 0 < K₀ := by positivity
  have hK₀_gt1 : 1 ≤ K₀ := by
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (strictFloorNat β + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_pos _)
    have hM0_ge : (1 : ℝ) ≤ stubbleM0 β := by dsimp [stubbleM0]; linarith
    dsimp [K₀]; nlinarith [show 1 ≤ stubbleM0 β ^ 2 by nlinarith]
  let Cpack : ℝ := (1 / 4 : ℝ) ^ d; have hCpack_pos : 0 < Cpack := by positivity
  let c₁ : ℝ := max (Real.exp 1) (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4) / K₀
  let c₂ : ℝ := (12 * γ / (d : ℝ)) * stubbleM0 β ^ 2 / (2 : ℝ) ^ (2 * β)
  let c₃ : ℝ := (2 : ℝ) ^ γ * (d : ℝ) / (6 * γ * K₀)
  let c₄ : ℝ := max (Real.exp 1) K₀
  let c_sup : ℝ := (1 / 2 : ℝ) * bumpProto d β 0 * (24 * γ * K₀ / (d : ℝ)) ^ (-(β / γ))
  refine ⟨stubbleM0 β, hM0_pos, c₁, by positivity, c₂, by positivity, c₃, by positivity,
    c₄, by positivity, c_sup, by have := bumpProto_zero_pos d β; positivity,
    fun {L Lβ Cnoise Ccvr} hLβ hL_ge {m} hm {nObs} hnObs {xInit T} hT {t} ht {P} _ hNoise hCover ↦
      ?_⟩
  intro M hcond1 hcond2 hcond3 hcond4 C₁
  obtain ⟨hρMinus_pos, _, _, hθ₀, hθAlt_mem, hθAlt_eq, hu_loc, hobs⟩ :=
    stubbleBumpField_master_hyps hd hm hβ hLβ hL_ge hnObs hCover hT ht
  have hCnoise : 0 < Cnoise := hNoise.pos; have hCcvr : 0 < Ccvr := hCover.pos
  have hM_pos : 0 < M := by have := Nat.cast_pos (α := ℝ).mpr hm; dsimp [M]; positivity
  let a_n : ℝ := K₀ * Ccvr * Lβ ^ 2 * M
  have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmax_one : 1 ≤ max (Ccvr * Lβ ^ 2) (Ccvr⁻¹ ^ 2 * Lβ⁻¹ ^ 4) := by
    by_cases hu : 1 ≤ Ccvr * Lβ ^ 2
    · exact hu.trans (le_max_left _ _)
    · have hinv : 1 ≤ (Ccvr * Lβ ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).mpr (not_le.mp hu).le
      exact ((by nlinarith : 1 ≤ ((Ccvr * Lβ ^ 2)⁻¹) ^ 2).trans_eq (by ring)).trans
        (le_max_right _ _)
  have hM_ge_e : Real.exp 1 ≤ M :=
    (by dsimp [c₄]; linarith [le_max_left (Real.exp 1) K₀] : Real.exp 1 ≤ c₄ * 1).trans
      ((mul_le_mul_of_nonneg_left hmax_one (by positivity)).trans hcond4)
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have ha_max_e :
      max (Real.exp 1) (((d : ℝ) / (12 * γ * Cnoise * Cpack ^ (γ / (d : ℝ)))) ^ 4) ≤ a_n := by
    have hmul := mul_le_mul_of_nonneg_left hcond1 (by positivity : 0 ≤ K₀ * Ccvr * Lβ ^ 2)
    have hlhs : (K₀ * Ccvr * Lβ ^ 2) * (c₁ * max 1 (Cnoise⁻¹ ^ 4) * Ccvr⁻¹ * Lβ⁻¹ ^ 2) =
        max (Real.exp 1) (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4) *
          max 1 (Cnoise⁻¹ ^ 4) := by dsimp [c₁]; field_simp [hK₀_pos.ne', hCcvr.ne', hLβ.ne']
    refine max_le ?_ ?_
    · have h1 := le_mul_of_one_le_right (Real.exp_pos 1).le (le_max_left (1 : ℝ) (Cnoise⁻¹ ^ 4))
      have h2 := mul_le_mul_of_nonneg_right
        (le_max_left (Real.exp 1) (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4))
        (by positivity : 0 ≤ max (1 : ℝ) (Cnoise⁻¹ ^ 4))
      linarith
    · have h2 : ((d : ℝ) / (12 * γ * Cnoise * Cpack ^ (γ / (d : ℝ)))) ^ 4 =
          (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4) * (Cnoise⁻¹ ^ 4) := by
        field_simp [hCnoise.ne']
      have h3 := mul_le_mul
        (le_max_right (Real.exp 1) (((d : ℝ) / (12 * γ * Cpack ^ (γ / (d : ℝ)))) ^ 4))
        (le_max_right (1 : ℝ) (Cnoise⁻¹ ^ 4)) (by positivity) (by positivity)
      linarith [h2, h3]
  have hloga_ge1 : 1 ≤ Real.log a_n := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans ha_max_e)
  have hloga_pos : 0 < Real.log a_n := zero_lt_one.trans_le hloga_ge1
  have hloga_upper : Real.log a_n ≤ 2 * Real.log M := by
    have hKM : K₀ * (Ccvr * Lβ ^ 2) ≤ M :=
      (mul_le_mul (le_max_right _ K₀) (le_max_left _ _) (by positivity)
        (by positivity)).trans hcond4
    have ha_sq : a_n ≤ M ^ 2 := by
      have := mul_le_mul_of_nonneg_right hKM hM_pos.le; dsimp [a_n]; linarith
    exact (Real.log_le_log (by positivity) ha_sq).trans_eq (by rw [Real.log_pow]; norm_num)
  have hloga_lower : (1 / 2 : ℝ) * Real.log M ≤ Real.log a_n := by
    have hinvM : Ccvr⁻¹ ^ 2 * Lβ⁻¹ ^ 4 ≤ M :=
      (le_mul_of_one_le_left (by positivity) (by linarith [le_max_left (Real.exp 1) K₀])).trans
        ((mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hcond4)
    have h1 : 1 ≤ (Ccvr * Lβ ^ 2) ^ 2 * M := by
      have := mul_le_mul_of_nonneg_left hinvM (by positivity : 0 ≤ (Ccvr * Lβ ^ 2) ^ 2)
      linarith [show (Ccvr * Lβ ^ 2) ^ 2 * (Ccvr⁻¹ ^ 2 * Lβ⁻¹ ^ 4) = 1 by
        field_simp [hCcvr.ne', hLβ.ne']]
    have hM_le_sq : M ≤ a_n ^ 2 := by
      have h2 : 1 ≤ K₀ ^ 2 * (Ccvr * Lβ ^ 2) ^ 2 * M := by nlinarith [show 1 ≤ K₀ ^ 2 by nlinarith]
      have h3 := mul_le_mul_of_nonneg_right h2 hM_pos.le
      linarith [show (K₀ ^ 2 * (Ccvr * Lβ ^ 2) ^ 2 * M) * M = a_n ^ 2 by dsimp [a_n]; ring]
    have hlog2 := Real.log_le_log hM_pos hM_le_sq
    rw [Real.log_pow] at hlog2; push_cast at hlog2; linarith
  have hr_lo : (12 * γ * Cnoise / (d : ℝ)) * a_n * (Real.log a_n)⁻¹ ≤
      ((1 / 2 : ℝ) * (Ccvr * (m : ℝ)) ^ (-(1 / (d : ℝ)))) ^ (-γ) :=
    (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hloga_ge1)).trans
      ((by ring : (12 * γ * Cnoise / (d : ℝ)) * a_n =
        (12 * γ / (d : ℝ)) * Cnoise * a_n).trans_le (stubble_master_cond_lo hd hm hCcvr hcond2))
  have hr_hi : (1 / 2 : ℝ) ^ (-γ) ≤ (12 * γ * Cnoise / (d : ℝ)) * a_n * (Real.log a_n)⁻¹ := by
    rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
    have hbase := stubble_master_cond_hi (A := 6 * γ / (d : ℝ)) (K₀ := K₀) (B := (2 : ℝ) ^ γ)
      (by positivity) hK₀_pos hCnoise hCcvr hLβ (by
        convert hcond3 using 2; dsimp [c₃]; field_simp [hd_pos.ne', hγ_pos.ne', hK₀_pos.ne'])
    have hrhs : (6 * γ / (d : ℝ)) * Cnoise * (K₀ * Ccvr * Lβ ^ 2 * (M / Real.log M)) =
        (12 * γ * Cnoise / (d : ℝ)) * a_n * (2 * Real.log M)⁻¹ := by
      dsimp [a_n]; field_simp [hd_pos.ne', hlogM_pos.ne']; ring
    linarith [hrhs, mul_le_mul_of_nonneg_left (inv_anti₀ hloga_pos hloga_upper)
      (by positivity : 0 ≤ (12 * γ * Cnoise / (d : ℝ)) * a_n)]
  have hmaster := master_sup_lower_bound hd (X := unitCube d) (Θ := odeSmoothClass d β L Lβ)
    (q := fun _ k ↦ xInit (obsIndexEquiv nObs k).1) (u := stubbleObs nObs xInit t)
    (fTarget := id) (ζ := β) hNoise (continuous_stubbleRefVec hd β Lβ)
    (support_stubbleRefVec_subset hd β Lβ) (v₀ := 0) hθ₀ (fun _ _ ↦ rfl) hρMinus_pos (by norm_num)
    (θAlt := stubbleBumpField hd β Lβ) hθAlt_mem hθAlt_eq hu_loc hγ_pos hobs
    (hasInnerBallPacking_unitCube d hρMinus_pos le_rfl) ((max_le_max he_ge2 le_rfl).trans ha_max_e)
    hr_lo hr_hi
  dsimp only [id_eq] at hmaster
  refine hmaster.trans (minimax_loss_mono_one ⟨0, hθ₀⟩
    (fun θ ↦ obsLaw (stubbleObs nObs xInit t θ) P) (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P)
    (supLoss (unitCube d)) ?_)
  have hB_upper : (12 * γ * Cnoise / (d : ℝ)) * a_n * (Real.log a_n)⁻¹ ≤
      (24 * γ / (d : ℝ)) * Cnoise * (K₀ * Ccvr * Lβ ^ 2 * (M / Real.log M)) :=
    (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hloga_lower)
      (by positivity)).trans_eq (by dsimp [a_n]; field_simp [hd_pos.ne', hlogM_pos.ne']; ring)
  have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hB_upper
    (neg_nonpos.mpr (by positivity : 0 ≤ β / γ))
  rw [supNorm_stubbleRef_eq hd β hLβ]
  refine (le_of_eq ?_).trans ((stubble_rate_factor_eq (A := 24 * γ / (d : ℝ)) (K₀ := K₀)
    (S := (1 / 2 : ℝ) * (Lβ * bumpProto d β 0)) (β := β) (γ := γ)
    (by positivity) hK₀_pos.le hCcvr.le hCnoise.le
    (div_nonneg hM_pos.le hlogM_pos.le)).symm.trans_le
    (mul_le_mul_of_nonneg_left hrpow (by have := bumpProto_zero_pos d β; positivity)))
  dsimp [C₁, c_sup, γ]; rw [mul_comm Cnoise Ccvr]; ring

/-- **Theorem C.4(iii)**: detailed $L^p$
probabilistic minimax lower bound in the stubble model. -/
theorem stubble_probabilistic_details_lp {β : ℝ} (hβ : 1 ≤ β) :
    ∃ c_rmax > (0 : ℝ), ∃ c_lo > (0 : ℝ), ∀ {d : ℕ}, 0 < d →
      ∃ c_hi > (0 : ℝ), ∀ {p : ℝ}, 1 ≤ p → ∃ c_lp > (0 : ℝ),
        ∀ {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvr : ℝ},
          0 < Lβ → (∀ k, c_rmax * Lβ ≤ L k) →
          ∀ {m : ℕ} (hm : 0 < m) {nObs : Fin m → ℕ}, (∀ j, 0 < nObs j) →
          ∀ {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {T : Fin m → ℝ}, (∀ j, 0 < T j) →
          ∀ {t : (j : Fin m) → Fin (nObs j) → ℝ}, (∀ j i, t j i ∈ Set.Icc 0 (T j)) →
          ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasCover xInit Ccvr →
            let M : ℝ := (m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2
            c_hi * Cnoise⁻¹ * Ccvr⁻¹ * Lβ⁻¹ ^ 2 ≤ M →
            c_lo * Cnoise * Lβ ^ 2 * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 ≤
              (Ccvr * (m : ℝ)) ^ (2 * β / (d : ℝ)) →
            let C₁ : ℝ := c_lp * Lβ * (Ccvr * Cnoise * Lβ ^ 2) ^ (-(β / (2 * β + (d : ℝ))))
            (1 / 4 : ℝ) ≤ ⨅ fHat : (Fin (∑ j, nObs j) → EuclideanSpace ℝ (Fin d)) →
                (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
              ⨆ f : odeSmoothClass d β L Lβ, (obsLaw (stubbleObs nObs xInit t f.1) P).real
                {y | ENNReal.ofReal (C₁ * M ^ (-(β / (2 * β + (d : ℝ))))) ≤
                  euclideanLpLoss (unitCube d) p (fHat y) f.1} := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ; have hM0_pos : 0 < stubbleM0 β := stubbleM0_pos β
  refine ⟨stubbleM0 β, hM0_pos, 36 * stubbleM0 β ^ 2 / (2 : ℝ) ^ (2 * β), by positivity,
    fun {d} hd ↦ ?_⟩
  let γ : ℝ := 2 * β + (d : ℝ); have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let K₀ : ℝ := (2 : ℝ) ^ d * stubbleM0 β ^ 2; have hK₀_pos : 0 < K₀ := by positivity
  let Cpack : ℝ := (1 / 4 : ℝ) ^ d; have hCpack_pos : 0 < Cpack := by positivity
  let c_hi : ℝ := max ((2 : ℝ) ^ γ) (((1 / 8 : ℝ) * Cpack) ^ (-(γ / (d : ℝ)))) / (36 * K₀)
  refine ⟨c_hi, by positivity, fun {p} hp ↦ ?_⟩
  let g₀ := stubbleRefVec hd β 1
  have hglp_pos : 0 < lpNorm g₀ (ENNReal.ofReal p) volume := lpNorm_stubbleUnitRef_pos hd β hp
  let c_lp : ℝ := (2 : ℝ) ^ (-1 - 3 / p) * Cpack ^ (1 / p) *
    lpNorm g₀ (ENNReal.ofReal p) volume * (36 * K₀) ^ (-(β / γ))
  refine ⟨c_lp, by positivity,
    fun {L Lβ Cnoise Ccvr} hLβ hL_ge {m} hm {nObs} hnObs {xInit T} hT {t} ht {P} _ hNoise hCover ↦
      ?_⟩
  intro M hcond_hi hcond_lo C₁
  obtain ⟨hρMinus_pos, _, _, hθ₀, _, hθAlt_eq, hu_loc, hobs⟩ :=
    stubbleBumpField_master_hyps hd hm hβ hLβ hL_ge hnObs hCover hT ht
  have hCnoise : 0 < Cnoise := hNoise.pos; have hCcvr : 0 < Ccvr := hCover.pos
  have hM_pos : 0 < M := by have := Nat.cast_pos (α := ℝ).mpr hm; dsimp [M]; positivity
  have hbase_hi : max ((2 : ℝ) ^ γ) (((1 / 8 : ℝ) * Cpack) ^ (-(γ / (d : ℝ)))) ≤
      36 * Cnoise * (K₀ * Ccvr * Lβ ^ 2 * M) :=
    stubble_master_cond_hi (by norm_num) hK₀_pos hCnoise hCcvr hLβ hcond_hi
  have hhi : (1 / 2 : ℝ) ^ (-γ) ≤ 36 * Cnoise * (K₀ * Ccvr * Lβ ^ 2 * M) := by
    rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
    exact (le_max_left _ _).trans hbase_hi
  have hmaster := master_lp_lower_bound hd (X := unitCube d) (Θ := odeSmoothClass d β L Lβ)
    (q := fun _ k ↦ xInit (obsIndexEquiv nObs k).1) (u := stubbleObs nObs xInit t)
    (fTarget := id) (ζ := β) hNoise (continuous_stubbleRefVec hd β Lβ)
    (support_stubbleRefVec_subset hd β Lβ) (v₀ := 0) hθ₀ (fun _ _ ↦ rfl) hp hρMinus_pos
    (by norm_num) (θAlt := stubbleBumpField hd β Lβ) hθAlt_eq hu_loc (by positivity) hγ_pos hobs
    (hasInnerBallPacking_unitCube d hρMinus_pos le_rfl)
    (fun r hr J z _ hsep ↦ ⟨fun w ↦ ∑ j : Fin J, stubbleBumpField hd β Lβ (z j) r w,
      sum_stubbleBumpField_mem_odeSmoothClass hd hβ_pos hLβ hL_ge (hρMinus_pos.trans_le hr.1)
        (hr.2.trans (by norm_num)) hsep, fun _ _ ↦ by simp,
      fun _ ↦ by
        simp only [stubbleObs_apply, odeFlow_zero_field]
        exact odeFlow_sum_stubbleBumpField_sub hd hβ hLβ hL_ge (hρMinus_pos.trans_le hr.1)
          (hr.2.trans (by norm_num)) hsep _ _⟩)
    (stubble_master_cond_lo hd hm hCcvr hcond_lo) hhi ((le_max_right _ _).trans hbase_hi)
  dsimp only [id_eq] at hmaster
  refine hmaster.trans (minimax_loss_mono_one ⟨0, hθ₀⟩
    (fun θ ↦ obsLaw (stubbleObs nObs xInit t θ) P) (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P)
    (euclideanLpLoss (unitCube d) p) ?_)
  have hlp_smul : lpNorm (stubbleRefVec hd β Lβ) (ENNReal.ofReal p) volume =
      Lβ * lpNorm g₀ (ENNReal.ofReal p) volume := by
    have heq : stubbleRefVec hd β Lβ = Lβ • g₀ := by ext w; simp [stubbleRefVec, g₀, smul_smul]
    rw [heq, lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hLβ]
  rw [hlp_smul]
  refine (le_of_eq ?_).trans_eq (stubble_rate_factor_eq (A := 36) (K₀ := K₀)
    (S := (2 : ℝ) ^ (-1 - 3 / p) * Cpack ^ (1 / p) * (Lβ * lpNorm g₀ (ENNReal.ofReal p) volume))
    (β := β) (γ := γ) (by norm_num) hK₀_pos.le hCcvr.le hCnoise.le hM_pos.le).symm
  dsimp [C₁, c_lp, Cpack, γ]; ring

private lemma obsLaw_gaussian_sum_coord_tail_le {n : ℕ} (hn : 0 < n) (u : Fin n → Euc1) :
    (obsLaw u (multivariateGaussian 0 1)).real {y : Fin n → Euc1 |
      3 * Real.sqrt (n : ℝ) ≤ |∑ k : Fin n, (y k - u k).ofLp 0|} ≤ 1 / 9 := by
  let P := multivariateGaussian (0 : Euc1) 1; let μ := obsLaw u P
  let Z : Fin n → (Fin n → Euc1) → ℝ := fun k y ↦ (y k - u k).ofLp 0
  have hindep_Z : iIndepFun Z μ :=
    (by rw [show μ = obsLaw u P from rfl, obsLaw_def]; exact iIndepFun_pi fun _ ↦ aemeasurable_id :
      iIndepFun (fun k (y : Fin n → Euc1) ↦ y k) μ).comp (fun k w ↦ (w - u k).ofLp 0) fun _ ↦
        ((EuclideanSpace.proj 0).continuous.comp (continuous_id.sub continuous_const)).measurable
  have hmp_Z : ∀ k : Fin n, MeasurePreserving (Z k) μ (gaussianReal 0 1) := fun k ↦ by
    have h1 : MeasurePreserving (Function.eval k) μ (shiftMeasure (u k) P) := by
      rw [show μ = obsLaw u P from rfl, obsLaw_def]; exact measurePreserving_eval _ k
    have h2 : MeasurePreserving (fun w ↦ w - u k) (shiftMeasure (u k) P) P :=
      ⟨measurable_sub_const (u k), Measure.ext fun S hS ↦ by
        rw [shiftMeasure_def, Measure.map_apply (measurable_sub_const (u k)) hS,
          Measure.map_apply (measurable_const_add _) (hS.preimage (measurable_sub_const (u k)))]
        congr 1; ext x; simp⟩
    have h3 : MeasurePreserving (fun w : Euc1 ↦ w.ofLp 0) P (gaussianReal 0 1) := by
      convert measurePreserving_eval_multivariateGaussian (μ := (0 : Euc1))
        (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosDef.one.posSemidef (i := (0 : Fin 1))
        using 2 <;> simp
    exact (h3.comp h2).comp h1
  have hZ_memLp : ∀ k : Fin n, MemLp (Z k) 2 μ :=
    fun k ↦ (memLp_id_gaussianReal 2).comp_measurePreserving (hmp_Z k)
  have hZ_int0 : ∀ k : Fin n, ∫ y, Z k y ∂μ = 0 := fun k ↦ by
    have h := integral_map (μ := μ) (φ := Z k) (hmp_Z k).measurable.aemeasurable (f := id)
      measurable_id.aestronglyMeasurable
    simp only [id_eq, (hmp_Z k).map_eq, integral_id_gaussianReal] at h; exact h.symm
  have hZ_var1 : ∀ k : Fin n, variance (Z k) μ = 1 := fun k ↦ by
    rw [← variance_id_map (hZ_memLp k).aemeasurable, (hmp_Z k).map_eq, variance_id_gaussianReal]
    norm_num
  have hsum_mem : ∀ s : Finset (Fin n),
      MemLp (∑ k ∈ s, Z k) 2 μ ∧ ∫ y, (∑ k ∈ s, Z k) y ∂μ = 0 :=
    Finset.induction ⟨MemLp.zero, by simp⟩ fun k s hks ⟨hm_s, hi_s⟩ ↦ by
      rw [Finset.sum_insert hks]; refine ⟨(hZ_memLp k).add hm_s, ?_⟩; simp_rw [Pi.add_apply]
      rw [integral_add ((hZ_memLp k).integrable one_le_two) (hm_s.integrable one_le_two),
        hZ_int0 k, hi_s, add_zero]
  have hsum_var : variance (∑ k : Fin n, Z k) μ = (n : ℝ) := by
    rw [IndepFun.variance_sum (fun k _ ↦ hZ_memLp k) (fun i _ j _ hij ↦ hindep_Z.indepFun hij)]
    simp [hZ_var1]
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcheb := meas_ge_le_variance_div_sq (hsum_mem Finset.univ).1
    (by positivity : 0 < 3 * Real.sqrt (n : ℝ))
  simp_rw [(hsum_mem Finset.univ).2, sub_zero, Finset.sum_apply] at hcheb
  rw [hsum_var, mul_pow, Real.sq_sqrt hn_pos_r.le,
    show (n : ℝ) / (3 ^ 2 * (n : ℝ)) = 1 / 9 by field_simp [hn_pos_r.ne']; norm_num] at hcheb
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))

private def counterexampleEst {m : ℕ} (nObs : Fin m → ℕ) (xInit : Fin m → Euc1)
    (y : Fin (∑ j : Fin m, nObs j) → Euc1) (_ : Euc1) : Euc1 :=
  (((∑ j : Fin m, nObs j : ℕ) : ℝ)⁻¹ * ∑ k : Fin (∑ j : Fin m, nObs j),
    (y k - xInit (obsIndexEquiv nObs k).1).ofLp 0) • basisVec 0

private lemma printed_sup_counterexample_bias {m : ℕ} {xInit : Fin m → Euc1}
    (hxInit : ∀ j, xInit j ∈ unitCube 1) {ε : ℝ} (hε : 0 < ε) {f : Euc1 → Euc1}
    (hf : f ∈ odeSmoothClass 1 1 (fun _ ↦ 1) ε) (j : Fin m) :
    |(odeFlow f (xInit j) 1 - xInit j).ofLp 0 - (f 0).ofLp 0| ≤ 2 * ε := by
  have hnorm1 : ∀ v : Euc1, ‖v‖ = |v.ofLp 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Finset.univ_unique]; simp [Fin.default_eq_zero, Real.sqrt_sq_eq_abs]
  have hf_vec : f ∈ holderClassVec 1 1 1 (fun _ ↦ 1) ε := by rwa [odeSmoothClass_def] at hf
  have hf_norm : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by
    simpa using norm_le_of_mem_holderClassVec zero_le_one hf_vec x
  have hf_lip : ∀ x w, ‖f x - f w‖ ≤ ε * ‖x - w‖ := fun x w ↦ by
    rw [hnorm1]; exact mem_holderSeminormClass_one_iff.mp
      (mem_holderClassScalar_iff.mp (mem_holderClassVec_iff.mp hf_vec 0)).1 x w
  have hf_cont := continuous_of_mem_holderClassVec le_rfl (fun _ ↦ zero_le_one) hε.le hf_vec
  have hj0 := mem_unitCube_iff.mp (hxInit j) 0
  have hxj_norm : ‖xInit j‖ ≤ 1 := by rw [hnorm1, abs_of_nonneg hj0.1]; exact hj0.2
  have hflow_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖odeFlow f (xInit j) s‖ ≤ 2 := fun s hs ↦ by
    rw [odeFlow_eq_integral_of_mem_odeSmoothClass le_rfl (fun _ ↦ zero_le_one) hε.le hf
      (xInit j) s]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      fun τ _ ↦ hf_norm (odeFlow f (xInit j) τ)
    rw [sub_zero, abs_of_nonneg hs.1, one_mul] at hi
    have hadd := norm_add_le (xInit j) (∫ τ in (0 : ℝ)..s, f (odeFlow f (xInit j) τ))
    linarith only [hadd, hxj_norm, hi, hs.2]
  have hvec_eq : (odeFlow f (xInit j) 1 - xInit j) - f 0 =
      ∫ s in (0 : ℝ)..1, (f (odeFlow f (xInit j) s) - f 0) := by
    rw [odeFlow_eq_integral_of_mem_odeSmoothClass le_rfl (fun _ ↦ zero_le_one) hε.le hf
      (xInit j) 1, add_sub_cancel_left]
    have hconst_int : ∫ _s in (0 : ℝ)..1, f 0 = f 0 := by simp
    conv_lhs => rhs; rw [← hconst_int]
    exact (intervalIntegral.integral_sub
      ((hf_cont.comp (continuous_odeFlow_apply f (xInit j))).intervalIntegrable 0 1)
      (intervalIntegrable_const (μ := volume) (c := f 0))).symm
  have hint_le : ‖∫ s in (0 : ℝ)..1, (f (odeFlow f (xInit j) s) - f 0)‖ ≤ (2 * ε) * |1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact (hf_lip _ 0).trans (by
        rw [sub_zero]; exact (mul_le_mul_of_nonneg_left
          (hflow_bound s ⟨hs.1.le, hs.2⟩) hε.le).trans_eq (by ring))
  rw [sub_zero, abs_one, mul_one] at hint_le
  have habs : |((odeFlow f (xInit j) 1 - xInit j) - f 0).ofLp 0| ≤
      ‖(odeFlow f (xInit j) 1 - xInit j) - f 0‖ := by
    simpa only [coordProj_apply] using abs_coordProj_le (0 : Fin 1)
      ((odeFlow f (xInit j) 1 - xInit j) - f 0)
  have hnorm_le : ‖(odeFlow f (xInit j) 1 - xInit j) - f 0‖ ≤ 2 * ε := by
    rw [hvec_eq]; exact hint_le
  simpa only [PiLp.sub_apply] using habs.trans hnorm_le

private lemma printed_sup_counterexample_sup_le {m : ℕ} (hm : 0 < m) {xInit : Fin m → Euc1}
    {B₀ ε : ℝ} (_hB₀ : 0 < B₀) (hε : 0 < ε) (hε_sq : ε ^ 2 * (m : ℝ) = B₀)
    {f : Euc1 → Euc1} (hf : f ∈ odeSmoothClass 1 1 (fun _ ↦ 1) ε)
    {nObs : Fin m → ℕ} (hn_eq : ∑ j : Fin m, nObs j = m)
    {u y : Fin (∑ j : Fin m, nObs j) → Euc1}
    (hdrift_bias : ∀ k : Fin (∑ j : Fin m, nObs j),
      |(u k - xInit (obsIndexEquiv nObs k).1).ofLp 0 - (f 0).ofLp 0| ≤ 2 * ε)
    (hsmall : |∑ k : Fin (∑ j : Fin m, nObs j), (y k - u k).ofLp 0| <
      3 * Real.sqrt ((∑ j : Fin m, nObs j : ℕ) : ℝ)) :
    supLoss (unitCube 1) (counterexampleEst nObs xInit y) f ≤
      ENNReal.ofReal ((3 + 3 * Real.sqrt B₀) / Real.sqrt (m : ℝ)) := by
  let n : ℕ := ∑ j : Fin m, nObs j
  have hn_pos : 0 < n := by rw [show n = m from hn_eq]; exact hm
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnorm1 : ∀ v : Euc1, ‖v‖ = |v.ofLp 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Finset.univ_unique]; simp [Fin.default_eq_zero, Real.sqrt_sq_eq_abs]
  have hf_vec : f ∈ holderClassVec 1 1 1 (fun _ ↦ 1) ε := by rwa [odeSmoothClass_def] at hf
  have hf_lip : ∀ x w, ‖f x - f w‖ ≤ ε * ‖x - w‖ := fun x w ↦ by
    rw [hnorm1]; exact mem_holderSeminormClass_one_iff.mp
      (mem_holderClassScalar_iff.mp (mem_holderClassVec_iff.mp hf_vec 0)).1 x w
  rw [supLoss_def]; refine iSup₂_le fun x hx ↦ ?_
  rw [edist_dist, dist_eq_norm]; refine ENNReal.ofReal_le_ofReal ?_
  have hx0 := mem_unitCube_iff.mp hx 0
  have hfx_f0 : ‖f 0 - f x‖ ≤ ε := by
    rw [norm_sub_rev]
    exact (hf_lip x 0).trans (mul_le_of_le_one_right hε.le
      (by rw [sub_zero, hnorm1, abs_of_nonneg hx0.1]; exact hx0.2))
  have hhat_f0 : ‖counterexampleEst nObs xInit y x - f 0‖ ≤
      3 / Real.sqrt (n : ℝ) + 2 * ε := by
    rw [hnorm1, PiLp.sub_apply]
    have hce_val : (counterexampleEst nObs xInit y x).ofLp 0 =
        (n : ℝ)⁻¹ * ∑ k : Fin n, (y k - xInit (obsIndexEquiv nObs k).1).ofLp 0 := by
      simp only [counterexampleEst, PiLp.smul_apply, basisVec_ofLp, ↓reduceIte, smul_eq_mul,
        mul_one]; rfl
    have hsplit : (counterexampleEst nObs xInit y x).ofLp 0 - (f 0).ofLp 0 =
        (n : ℝ)⁻¹ * (∑ k : Fin n, (y k - u k).ofLp 0) + (n : ℝ)⁻¹ * ∑ k : Fin n,
          ((u k - xInit (obsIndexEquiv nObs k).1).ofLp 0 - (f 0).ofLp 0) := by
      have hsum_f0 : (f 0).ofLp 0 = (n : ℝ)⁻¹ * ∑ _k : Fin n, (f 0).ofLp 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_pos_r.ne']
      rw [hce_val, ← mul_add, ← Finset.sum_add_distrib]
      conv_lhs => rhs; rw [hsum_f0]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 2; ext k; simp only [PiLp.sub_apply]; ring
    have hterm1 : |(n : ℝ)⁻¹ * ∑ k : Fin n, (y k - u k).ofLp 0| ≤ 3 / Real.sqrt (n : ℝ) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos_r)]
      have hlt := mul_lt_mul_of_pos_left hsmall (inv_pos.mpr hn_pos_r)
      have hrhs : (n : ℝ)⁻¹ * (3 * Real.sqrt (n : ℝ)) = 3 / Real.sqrt (n : ℝ) := by
        field_simp [hn_pos_r.ne', (Real.sqrt_pos.mpr hn_pos_r).ne']; rw [Real.sq_sqrt hn_pos_r.le]
      linarith only [hlt, hrhs]
    have hterm2 : |(n : ℝ)⁻¹ * ∑ k : Fin n,
        ((u k - xInit (obsIndexEquiv nObs k).1).ofLp 0 - (f 0).ofLp 0)| ≤ 2 * ε := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos_r)]
      have hs_le : |∑ k : Fin n,
          ((u k - xInit (obsIndexEquiv nObs k).1).ofLp 0 - (f 0).ofLp 0)| ≤ (n : ℝ) * (2 * ε) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ hdrift_bias k).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      exact (mul_le_mul_of_nonneg_left hs_le (inv_pos.mpr hn_pos_r).le).trans_eq
        (inv_mul_cancel_left₀ hn_pos_r.ne' _)
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  rw [show n = m from hn_eq] at hhat_f0
  have htri := norm_add_le (counterexampleEst nObs xInit y x - f 0) (f 0 - f x)
  rw [sub_add_sub_cancel] at htri
  have hεm : 3 / Real.sqrt (m : ℝ) + 2 * ε + ε = (3 + 3 * Real.sqrt B₀) / Real.sqrt (m : ℝ) := by
    have hsqrt_m : Real.sqrt (m : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
    have hε_eq : ε = Real.sqrt B₀ / Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq hε.le, ← hε_sq, Real.sqrt_mul (sq_nonneg ε),
        Real.sqrt_sq hε.le, mul_div_cancel_right₀ _ hsqrt_m]
    rw [hε_eq]; ring
  linarith only [htri, hhat_f0, hfx_f0, hεm]

private lemma printed_sup_counterexample_tail {m : ℕ} (hm : 0 < m) {xInit : Fin m → Euc1}
    (hxInit : ∀ j, xInit j ∈ unitCube 1) {B₀ ε thresh : ℝ}
    (hB₀ : 0 < B₀) (hε : 0 < ε) (hε_sq : ε ^ 2 * (m : ℝ) = B₀)
    (hthresh : (3 + 3 * Real.sqrt B₀) / Real.sqrt (m : ℝ) < thresh)
    {f : Euc1 → Euc1} (hf : f ∈ odeSmoothClass 1 1 (fun _ ↦ 1) ε) :
    let nObs : Fin m → ℕ := fun _ ↦ 1
    let t : (j : Fin m) → Fin (nObs j) → ℝ := fun _ _ ↦ 1
    (obsLaw (stubbleObs nObs xInit t f) (multivariateGaussian 0 1)).real
      {y | ENNReal.ofReal thresh ≤ supLoss (unitCube 1) (counterexampleEst nObs xInit y) f} ≤
      1 / 9 := by
  intro nObs t
  let n : ℕ := ∑ j : Fin m, nObs j
  have hn_eq : n = m := by simp [n, nObs]
  have hn_pos : 0 < n := by rw [hn_eq]; exact hm
  let u := stubbleObs nObs xInit t f
  have hu_k (k : Fin n) : u k = odeFlow f (xInit (obsIndexEquiv nObs k).1) 1 := by
    simp only [u, stubbleObs_apply, t]
  have hdrift_bias (k : Fin n) :
      |(u k - xInit (obsIndexEquiv nObs k).1).ofLp 0 - (f 0).ofLp 0| ≤ 2 * ε := by
    rw [hu_k k]; exact printed_sup_counterexample_bias hxInit hε hf (obsIndexEquiv nObs k).1
  have hsub_ev : {y : Fin n → Euc1 |
      ENNReal.ofReal thresh ≤ supLoss (unitCube 1) (counterexampleEst nObs xInit y) f} ⊆
      {y : Fin n → Euc1 | 3 * Real.sqrt (n : ℝ) ≤ |∑ k : Fin n, (y k - u k).ofLp 0|} := by
    intro y hy
    by_contra hsmall; rw [Set.mem_ofPred_eq, not_le] at hsmall; rw [Set.mem_ofPred_eq] at hy
    have hsup_le := printed_sup_counterexample_sup_le hm hB₀ hε hε_sq hf hn_eq hdrift_bias hsmall
    have h1 : ENNReal.ofReal ((3 + 3 * Real.sqrt B₀) / Real.sqrt (m : ℝ)) <
        ENNReal.ofReal thresh :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hthresh)).mpr hthresh
    exact (not_lt_of_ge (hy.trans hsup_le)) h1
  exact (measureReal_mono hsub_ev).trans (obsLaw_gaussian_sum_coord_tail_le hn_pos u)

/-- **Genuine-carrier counterexample to the printed conditions of Theorem C.4(ii)**: on `d = 1`,
`β = 1`, standard Gaussian noise `multivariateGaussian 0 1` (`Cnoise = 1 / 2`), and the regular
grid `regularGridUnitCube 1 K` (`Ccvr = 4`), no positive constants `c_rmax, c₁, c₂, c₃, c_sup`
ensure the `1 / 4` minimax supremum-loss lower bound under the un-repaired conditions. -/
theorem not_stubble_probabilistic_details_sup_of_printed_conds :
    ¬ ∃ c_rmax > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ c_sup > (0 : ℝ),
        ∀ (L : Fin (strictFloorNat 1 + 1) → ℝ) (Lβ Cnoise Ccvr : ℝ),
          0 < Lβ → (∀ k, c_rmax * Lβ ≤ L k) →
          ∀ (m : ℕ) (hm : 0 < m) (nObs : Fin m → ℕ), (∀ j, 0 < nObs j) →
          ∀ (xInit : Fin m → EuclideanSpace ℝ (Fin 1)) (T : Fin m → ℝ), (∀ j, 0 < T j) →
          ∀ (t : (j : Fin m) → Fin (nObs j) → ℝ), (∀ j i, t j i ∈ Set.Icc 0 (T j)) →
          ∀ (P : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure P],
            HasNoiseKLBound P Cnoise → HasCover xInit Ccvr →
            let M : ℝ := (m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2
            c₁ * max 1 (Cnoise ^ 4) * Ccvr⁻¹ * Lβ⁻¹ ^ 2 ≤ M →
            c₂ * Cnoise * Lβ ^ 2 * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 ≤
              (Ccvr * (m : ℝ)) ^ (2 * (1 : ℝ) / (1 : ℝ)) →
            c₃ * Cnoise⁻¹ * Ccvr⁻¹ * Lβ⁻¹ ^ 2 ≤ M →
            Ccvr * Lβ ^ 2 ≤ M →
            let C₁ : ℝ :=
              c_sup * Lβ * (Cnoise * Ccvr * Lβ ^ 2) ^ (-((1 : ℝ) / (2 * (1 : ℝ) + (1 : ℝ))))
            (1 / 4 : ℝ) ≤
              ⨅ fHat : (Fin (∑ j, nObs j) → EuclideanSpace ℝ (Fin 1)) →
                  (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
                ⨆ f : odeSmoothClass 1 1 L Lβ,
                  (obsLaw (stubbleObs nObs xInit t f.1) P).real
                    {y | ENNReal.ofReal
                        (C₁ * (M / Real.log M) ^ (-((1 : ℝ) / (2 * (1 : ℝ) + (1 : ℝ))))) ≤
                      supLoss (unitCube 1) (fHat y) f.1} := by
  rintro ⟨c_rmax, hc_rmax, c₁, hc₁, c₂, hc₂, c₃, hc₃, c_sup, hc_sup, hclaim⟩
  let B₀ : ℝ := max 1 (max (c₁ / 4) (c₃ / 2))
  have hB₀_ge1 : 1 ≤ B₀ := le_max_left 1 _; have hB₀_pos : 0 < B₀ := zero_lt_one.trans_le hB₀_ge1
  let A_coef : ℝ := c_sup * Real.sqrt B₀ * (2 * B₀) ^ (-(1 / 3 : ℝ))
  have hA_pos : 0 < A_coef := by positivity
  let R_need : ℝ := max (4 * B₀) (max (c_rmax ^ 2 * B₀)
    (max (c₂ * B₀) (Real.exp (((4 + 3 * Real.sqrt B₀) / A_coef) ^ 3))))
  have hR_ge4 : (4 : ℝ) ≤ R_need := (by linarith : (4 : ℝ) ≤ 4 * B₀).trans (le_max_left _ _)
  let K : ℕ := ⌈R_need⌉₊
  have hK_pos : 0 < K := lt_of_lt_of_le (by omega : 0 < 4)
    (by exact_mod_cast hR_ge4.trans (Nat.le_ceil R_need) : 4 ≤ K)
  let m : ℕ := (K + 1) ^ 1; have hm_pos : 0 < m := pow_pos (Nat.succ_pos K) 1
  have hm_real_ge : R_need ≤ (m : ℝ) :=
    (Nat.le_ceil R_need).trans (by dsimp [m]; push_cast; linarith)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by norm_num) (hR_ge4.trans hm_real_ge)
  let ε : ℝ := Real.sqrt B₀ / Real.sqrt (m : ℝ); have hε_pos : 0 < ε := by positivity
  have hε_sq_m : ε ^ 2 * (m : ℝ) = B₀ := by
    dsimp [ε]; rw [div_pow, Real.sq_sqrt hB₀_pos.le, Real.sq_sqrt hm_rpos.le,
      div_mul_cancel₀ _ hm_rpos.ne']
  have hε_inv_sq : ε⁻¹ ^ 2 = (m : ℝ) / B₀ := by
    dsimp [ε]; rw [inv_div, div_pow, Real.sq_sqrt hm_rpos.le, Real.sq_sqrt hB₀_pos.le]
  let L : Fin (strictFloorNat 1 + 1) → ℝ := fun _ ↦ 1
  have hL_ge : ∀ k, c_rmax * ε ≤ L k := fun _ ↦ by
    have h1 : c_rmax ^ 2 * B₀ ≤ (m : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hm_real_ge
    refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
    rw [mul_pow, ← le_div_iff₀' (by positivity : 0 < c_rmax ^ 2)]
    dsimp [ε]; rw [div_pow, Real.sq_sqrt hB₀_pos.le, Real.sq_sqrt hm_rpos.le,
      div_le_div_iff₀ hm_rpos (by positivity)]; linarith
  let nObs : Fin m → ℕ := fun _ ↦ 1; let xInit := regularGridUnitCube 1 K
  let T : Fin m → ℝ := fun _ ↦ 1; let t : (j : Fin m) → Fin (nObs j) → ℝ := fun _ _ ↦ 1
  let P := multivariateGaussian (0 : Euc1) 1
  have hnMax_eq : maxObsCount nObs = 1 :=
    le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) (le_maxObsCount nObs ⟨0, hm_pos⟩)
  have hTmax_eq : maxObsTime hm_pos T = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (le_maxObsTime hm_pos T ⟨0, hm_pos⟩)
  have hM_eq : (m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm_pos T ^ 2 = (m : ℝ) := by
    rw [hnMax_eq, hTmax_eq]; simp
  have hp1 : c₁ * max 1 ((1 / 2 : ℝ) ^ 4) * (4 : ℝ)⁻¹ * ε⁻¹ ^ 2 ≤ (m : ℝ) := by
    rw [show max 1 ((1 / 2 : ℝ) ^ 4) = 1 by norm_num, mul_one, hε_inv_sq]
    exact (by ring : c₁ * 4⁻¹ * ((m : ℝ) / B₀) = ((c₁ / 4) / B₀) * (m : ℝ)).trans_le
      ((mul_le_mul_of_nonneg_right ((div_le_one hB₀_pos).mpr
        ((le_max_left _ _).trans (le_max_right _ _))) hm_rpos.le).trans_eq (one_mul _))
  have hp2 : c₂ * (1 / 2 : ℝ) * ε ^ 2 * 1 * 1 ^ 2 ≤ ((4 : ℝ) * (m : ℝ)) ^ (2 * (1 : ℝ) / 1) := by
    rw [div_one, show (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hc₂B : c₂ * B₀ ≤ (m : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_real_ge
    nlinarith [show c₂ * (1 / 2 : ℝ) * ε ^ 2 * 1 * 1 ^ 2 * (m : ℝ) = (1 / 2 : ℝ) * (c₂ * B₀) by
      linear_combination (1 / 2 : ℝ) * c₂ * hε_sq_m, hR_ge4.trans hm_real_ge]
  have hp3 : c₃ * (1 / 2 : ℝ)⁻¹ * (4 : ℝ)⁻¹ * ε⁻¹ ^ 2 ≤ (m : ℝ) := by
    rw [hε_inv_sq]
    exact (by ring : c₃ * (1 / 2 : ℝ)⁻¹ * 4⁻¹ * ((m : ℝ) / B₀) =
      ((c₃ / 2) / B₀) * (m : ℝ)).trans_le
      ((mul_le_mul_of_nonneg_right ((div_le_one hB₀_pos).mpr
        ((le_max_right _ _).trans (le_max_right _ _))) hm_rpos.le).trans_eq (one_mul _))
  have hp4 : 4 * ε ^ 2 ≤ (m : ℝ) := by
    nlinarith [(le_max_left _ _).trans hm_real_ge, hR_ge4.trans hm_real_ge,
      show (4 * ε ^ 2) * (m : ℝ) = 4 * B₀ by linear_combination 4 * hε_sq_m]
  have hge := hclaim L ε (1 / 2) 4 hε_pos hL_ge m hm_pos nObs (fun _ ↦ zero_lt_one)
    xInit T (fun _ ↦ zero_lt_one) t (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) P
    (hasNoiseKLBound_multivariateGaussian_one 1)
    (by simpa only [pow_one] using hasCover_regularGridUnitCube (d := 1) hK_pos)
    (by rwa [hM_eq]) (by rw [hnMax_eq, hTmax_eq, Nat.cast_one]; exact hp2)
    (by rwa [hM_eq]) (by rwa [hM_eq])
  dsimp only at hge; rw [hM_eq] at hge
  have hlogm_ge : ((4 + 3 * Real.sqrt B₀) / A_coef) ^ 3 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_exp (((4 + 3 * Real.sqrt B₀) / A_coef) ^ 3)]
    exact Real.log_le_log (Real.exp_pos _)
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_real_ge)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith [hR_ge4.trans hm_real_ge])
  let thresh : ℝ := c_sup * ε * ((1 / 2 : ℝ) * 4 * ε ^ 2) ^ (-((1 : ℝ) / (2 * (1 : ℝ) + 1))) *
    ((m : ℝ) / Real.log (m : ℝ)) ^ (-((1 : ℝ) / (2 * (1 : ℝ) + 1)))
  have hthresh_gt : (3 + 3 * Real.sqrt B₀) / Real.sqrt (m : ℝ) < thresh := by
    have hinner : (1 / 2 : ℝ) * 4 * ε ^ 2 * ((m : ℝ) / Real.log (m : ℝ)) =
        (2 * B₀) * (Real.log (m : ℝ))⁻¹ := by
      linear_combination 2 * (Real.log (m : ℝ))⁻¹ * hε_sq_m
    have hthresh_eq :
        thresh = (A_coef * (Real.log (m : ℝ)) ^ (1 / 3 : ℝ)) / Real.sqrt (m : ℝ) := by
      dsimp [thresh]
      rw [show (1 : ℝ) / (2 * (1 : ℝ) + 1) = (1 / 3 : ℝ) by norm_num, mul_assoc (c_sup * ε),
        ← Real.mul_rpow (by positivity) (by positivity), hinner,
        Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hlogm_pos.le,
        Real.rpow_neg hlogm_pos.le, inv_inv]
      dsimp [A_coef, ε]; ring
    have h1 := Real.rpow_le_rpow (by positivity) hlogm_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hA_pos.le
    rw [mul_div_cancel₀ _ hA_pos.ne'] at hmul; rw [hthresh_eq]
    exact div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr hm_rpos)
  have hθ₀ := zeroField_mem_odeSmoothClass (d := 1) zero_lt_one (L := L)
    (fun _ ↦ zero_le_one) hε_pos.le
  have : Nonempty (odeSmoothClass 1 1 L ε) := ⟨⟨0, hθ₀⟩⟩
  have hbdd_inf : BddBelow (Set.range fun fHat : (Fin (∑ j, nObs j) → Euc1) → Euc1 → Euc1 ↦
      ⨆ f : odeSmoothClass 1 1 L ε, (obsLaw (stubbleObs nObs xInit t f.1) P).real
        {y | ENNReal.ofReal thresh ≤ supLoss (unitCube 1) (fHat y) f.1}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
  have hge' : (1 / 4 : ℝ) ≤
      ⨅ fHat : (Fin (∑ j, nObs j) → Euc1) → Euc1 → Euc1,
        ⨆ f : odeSmoothClass 1 1 L ε, (obsLaw (stubbleObs nObs xInit t f.1) P).real
          {y | ENNReal.ofReal thresh ≤ supLoss (unitCube 1) (fHat y) f.1} := by
    convert hge using 1
  have hsup_le_9 := ciInf_le_of_le hbdd_inf (counterexampleEst nObs xInit) (ciSup_le fun f ↦
    printed_sup_counterexample_tail hm_pos (regularGridUnitCube_mem_unitCube 1 hK_pos)
      hB₀_pos hε_pos hε_sq_m hthresh_gt f.2)
  linarith [hge', hsup_le_9]

/-! ### 4. Consolidated probabilistic lower bounds (Theorem 3.4) -/

lemma log_le_sqrt_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.log_nonpos hx.le hx1).trans (Real.sqrt_nonneg x)
  · set v : ℝ := Real.log x / 2; have hv : 0 ≤ v := (half_pos (Real.log_pos hx1)).le
    have hexp1 : Real.exp (v / 2) ^ 2 = Real.exp v := by rw [sq, ← Real.exp_add, add_halves]
    have hexp2 : Real.exp v = Real.sqrt x := by
      rw [← Real.sqrt_sq (Real.exp_pos v).le]; congr 1
      rw [sq, ← Real.exp_add, show v + v = Real.log x by dsimp [v]; ring, Real.exp_log hx]
    have hsq := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (v / 2)) 2
    linarith [sq_nonneg (v / 2 - 1), hexp1, hexp2,
      show (v / 2 + 1) ^ 2 - (v / 2 - 1) ^ 2 = Real.log x by dsimp [v]; ring]

/-- **Theorem 3.4**: consolidated probabilistic minimax
lower bounds in the stubble model for pointwise, supremum, and $L^p$ losses. -/
theorem stubble_probabilistic {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvr p : ℝ}
    (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ) (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ),
      ∀ {m : ℕ} (hm : 0 < m) {nObs : Fin m → ℕ}, (∀ j, 0 < nObs j) →
      ∀ {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {T : Fin m → ℝ}, (∀ j, 0 < T j) →
      ∀ {t : (j : Fin m) → Fin (nObs j) → ℝ}, (∀ j i, t j i ∈ Set.Icc 0 (T j)) →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
        HasNoiseKLBound P Cnoise → HasCover xInit Ccvr →
        let M : ℝ := (m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2
        C * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 ≤ (m : ℝ) ^ (2 * β / (d : ℝ)) →
        C ≤ M →
        (∀ x₀ ∈ unitCube d, (1 / 4 : ℝ) ≤
          ⨅ fHat : (Fin (∑ j, nObs j) → EuclideanSpace ℝ (Fin d)) →
              (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
            ⨆ f : odeSmoothClass d β L Lβ, (obsLaw (stubbleObs nObs xInit t f.1) P).real
              {y | ENNReal.ofReal (M ^ (-(β / (2 * β + (d : ℝ))))) ≤
                ENNReal.ofReal C * pointwiseLoss x₀ (fHat y) f.1}) ∧
        ((1 / 4 : ℝ) ≤
          ⨅ fHat : (Fin (∑ j, nObs j) → EuclideanSpace ℝ (Fin d)) →
              (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
            ⨆ f : odeSmoothClass d β L Lβ, (obsLaw (stubbleObs nObs xInit t f.1) P).real
              {y | ENNReal.ofReal ((M / Real.log M) ^ (-(β / (2 * β + (d : ℝ))))) ≤
                ENNReal.ofReal C * supLoss (unitCube d) (fHat y) f.1}) ∧
        ((1 / 4 : ℝ) ≤
          ⨅ fHat : (Fin (∑ j, nObs j) → EuclideanSpace ℝ (Fin d)) →
              (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
            ⨆ f : odeSmoothClass d β L Lβ, (obsLaw (stubbleObs nObs xInit t f.1) P).real
              {y | ENNReal.ofReal (M ^ (-(β / (2 * β + (d : ℝ))))) ≤
                ENNReal.ofReal C * euclideanLpLoss (unitCube d) p (fHat y) f.1}) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ; let γ : ℝ := 2 * β + (d : ℝ)
  obtain ⟨crm_pt, hcrm_pt, clo_pt, hclo_pt, hdet_pt⟩ := stubble_probabilistic_details_pointwise hβ
  obtain ⟨chi_pt, hchi_pt, cpt, hcpt, hpt⟩ := hdet_pt hd
  obtain ⟨crm_s, hcrm_s, c1_s, hc1_s, c2_s, hc2_s, c3_s, hc3_s, c4_s, hc4_s, csup, hcsup, hsup⟩ :=
    stubble_probabilistic_details_sup hd hβ
  obtain ⟨crm_lp, hcrm_lp, clo_lp, hclo_lp, hdet_lp⟩ := stubble_probabilistic_details_lp hβ
  obtain ⟨chi_lp, hchi_lp, hdet_lp'⟩ := hdet_lp hd; obtain ⟨clp, hclp, hlp⟩ := hdet_lp' hp
  let Lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty L
  have hLmin_pos : 0 < Lmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hL k
  let crm : ℝ := max crm_pt (max crm_s crm_lp)
  have hcrm_pos : 0 < crm := lt_of_lt_of_le hcrm_pt (le_max_left _ _)
  let Lβ' : ℝ := min Lβ (Lmin / crm)
  have hLβ'_pos : 0 < Lβ' := lt_min hLβ (div_pos hLmin_pos hcrm_pos)
  have hcrm_L : ∀ k, crm * Lβ' ≤ L k := fun k ↦
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hcrm_pos.le).trans
      ((mul_div_cancel₀ Lmin hcrm_pos.ne').le.trans (Finset.inf'_le L (Finset.mem_univ k)))
  let c_lo_max : ℝ := max clo_pt (max c2_s clo_lp)
  let Blo : ℝ := c_lo_max * Cnoise * Lβ' ^ 2 / Ccvr ^ (2 * β / (d : ℝ))
  let B3 : ℝ := c3_s * Cnoise⁻¹ * Ccvr⁻¹ * Lβ'⁻¹ ^ 2
  let Bhi : ℝ := max (max chi_pt chi_lp * (Cnoise⁻¹ * Ccvr⁻¹ * Lβ'⁻¹ ^ 2))
    (max (c1_s * max 1 (Cnoise⁻¹ ^ 4) * Ccvr⁻¹ * Lβ'⁻¹ ^ 2)
      (max (c4_s * max (Ccvr * Lβ' ^ 2) (Ccvr⁻¹ ^ 2 * Lβ'⁻¹ ^ 4)) (B3 ^ 2)))
  let C₁_pt : ℝ := cpt * Lβ' * (Ccvr * Cnoise * Lβ' ^ 2) ^ (-(β / γ))
  let C₁_sup : ℝ := csup * Lβ' * (Cnoise * Ccvr * Lβ' ^ 2) ^ (-(β / γ))
  let C₁_lp : ℝ := clp * Lβ' * (Ccvr * Cnoise * Lβ' ^ 2) ^ (-(β / γ))
  let C : ℝ := max (Real.exp 1) (max Blo (max Bhi (max C₁_pt⁻¹ (max C₁_sup⁻¹ C₁_lp⁻¹))))
  refine ⟨C, lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _),
    fun {m} hm {nObs} hnObs {xInit T} hT {t} ht {P} _ hNoise hCover ↦ ?_⟩
  intro M hcond_lo hcond_hi
  have hCnoise : 0 < Cnoise := hNoise.pos; have hCcvr : 0 < Ccvr := hCover.pos
  have hsub : odeSmoothClass d β L Lβ' ⊆ odeSmoothClass d β L Lβ :=
    odeSmoothClass_mono_Lβ (min_le_left _ _)
  have h0' : (odeSmoothClass d β L Lβ').Nonempty :=
    ⟨0, zeroField_mem_odeSmoothClass hβ_pos (fun k ↦ (hL k).le) hLβ'_pos.le⟩
  have hlo_all : ∀ {c : ℝ}, c ≤ c_lo_max →
      c * Cnoise * Lβ' ^ 2 * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 ≤
        (Ccvr * (m : ℝ)) ^ (2 * β / (d : ℝ)) := fun {c} hc ↦ by
    have hBlo_le : Blo ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have h1 : Blo * ((maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2) ≤
        (m : ℝ) ^ (2 * β / (d : ℝ)) :=
      ((mul_le_mul_of_nonneg_right hBlo_le (by positivity)).trans_eq
        (mul_assoc _ _ _).symm).trans hcond_lo
    have hpow_pos : 0 < Ccvr ^ (2 * β / (d : ℝ)) := Real.rpow_pos_of_pos hCcvr _
    have h2 := (mul_le_mul_of_nonneg_left h1 hpow_pos.le).trans_eq
      (Real.mul_rpow hCcvr.le (Nat.cast_nonneg m)).symm
    have hlhs : Ccvr ^ (2 * β / (d : ℝ)) * (Blo * ((maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2)) =
        c_lo_max * (Cnoise * Lβ' ^ 2 * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2) := by
      dsimp [Blo]; field_simp [hpow_pos.ne']
    have hrhs : c * Cnoise * Lβ' ^ 2 * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 ≤
        c_lo_max * (Cnoise * Lβ' ^ 2 * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2) :=
      (by ring : c * Cnoise * Lβ' ^ 2 * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 =
        c * (Cnoise * Lβ' ^ 2 * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2)).trans_le
        (mul_le_mul_of_nonneg_right hc (by positivity))
    exact hrhs.trans (hlhs ▸ h2)
  have hBhi_le : Bhi ≤ M :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hcond_hi
  have hM_ge_e : Real.exp 1 ≤ M := (le_max_left _ _).trans hcond_hi
  have hM_pos : 0 < M := (Real.exp_pos 1).trans_le hM_ge_e
  have hlogM_pos : 0 < Real.log M :=
    Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM_ge_e)
  have hB3_le : B3 ≤ M / Real.log M := by
    have hB3_pos : 0 < B3 := by dsimp [B3]; positivity
    have hB3_sq : B3 ^ 2 ≤ M :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hBhi_le
    calc B3 = Real.sqrt (B3 ^ 2) := (Real.sqrt_sq hB3_pos.le).symm
      _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hB3_sq
      _ = M / Real.sqrt M :=
          (eq_div_iff (Real.sqrt_pos.mpr hM_pos).ne').mpr (Real.mul_self_sqrt hM_pos.le)
      _ ≤ M / Real.log M :=
          div_le_div_of_nonneg_left hM_pos.le hlogM_pos (log_le_sqrt_of_pos hM_pos)
  have hC₁_pt : 0 < C₁_pt := by dsimp [C₁_pt]; positivity
  have hC₁_sup : 0 < C₁_sup := by dsimp [C₁_sup]; positivity
  have hC₁_lp : 0 < C₁_lp := by dsimp [C₁_lp]; positivity
  have hinv_le : max C₁_pt⁻¹ (max C₁_sup⁻¹ C₁_lp⁻¹) ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨fun x₀ hx₀ ↦ ?_, ?_, ?_⟩
  · exact (hpt hLβ'_pos (fun k ↦ (mul_le_mul_of_nonneg_right (le_max_left _ _) hLβ'_pos.le).trans
        (hcrm_L k)) hm hnObs hT ht hNoise hCover (hlo_all (le_max_left _ _))
      ((by ring : chi_pt * Cnoise⁻¹ * Ccvr⁻¹ * Lβ'⁻¹ ^ 2 =
          chi_pt * (Cnoise⁻¹ * Ccvr⁻¹ * Lβ'⁻¹ ^ 2)).trans_le
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          ((le_max_left _ _).trans hBhi_le))) x₀ hx₀).trans
      (minimax_loss_mono h0' hsub _ (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P)
        (pointwiseLoss x₀) (inv_pos.mpr hC₁_pt) ((le_max_left _ _).trans hinv_le)
        (inv_mul_cancel_left₀ hC₁_pt.ne' _).ge)
  · exact (hsup hLβ'_pos (fun k ↦ (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) hLβ'_pos.le).trans (hcrm_L k))
      hm hnObs hT ht hNoise hCover (((le_max_left _ _).trans (le_max_right _ _)).trans hBhi_le)
      (hlo_all ((le_max_left _ _).trans (le_max_right _ _))) hB3_le
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hBhi_le)).trans
      (minimax_loss_mono h0' hsub _ (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P)
        (supLoss (unitCube d)) (inv_pos.mpr hC₁_sup)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hinv_le)
        (inv_mul_cancel_left₀ hC₁_sup.ne' _).ge)
  · exact (hlp hLβ'_pos (fun k ↦ (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) hLβ'_pos.le).trans (hcrm_L k))
      hm hnObs hT ht hNoise hCover
      ((by ring : chi_lp * Cnoise⁻¹ * Ccvr⁻¹ * Lβ'⁻¹ ^ 2 =
          chi_lp * (Cnoise⁻¹ * Ccvr⁻¹ * Lβ'⁻¹ ^ 2)).trans_le
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
          ((le_max_left _ _).trans hBhi_le)))
      (hlo_all ((le_max_right _ _).trans (le_max_right _ _)))).trans
      (minimax_loss_mono h0' hsub _ (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P)
        (euclideanLpLoss (unitCube d) p) (inv_pos.mpr hC₁_lp)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hinv_le)
        (inv_mul_cancel_left₀ hC₁_lp.ne' _).ge)

end
end Papers.arxiv_2407_14993

end
