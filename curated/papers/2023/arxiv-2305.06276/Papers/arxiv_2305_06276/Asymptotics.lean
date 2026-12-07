/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot, Yi Liu, Olivier Rioul, Wei
   Cheng, Sylvain Guilley, "Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma
   for Min-Entropy", arXiv:2305.06276 (v1), https://arxiv.org/abs/2305.06276. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2305_06276.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2305_06276.FanoLinearBound
import Papers.arxiv_2305_06276.GroupGerber
import Papers.arxiv_2305_06276.RefinedGerber

/-!
# High-Noise Asymptotics and Attack Success Probability Bounds

Formalizes Theorems 8 and 10 and Corollary 1 of Béguinot, Liu, Rioul, Cheng, and Guilley
(`arXiv:2305.06276v1`) under standard Lean axioms: exact `IsLittleO` Taylor expansions in nats
and bits, the high-noise maximal-leakage bounds (Theorems 8 and 10), strict improvement of
Theorem 10 over Theorem 8 for $M \ge 3$ and $d \ge 2$, and the $m$-trace attack success
probability bounds (Corollary 1).
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory

namespace Papers.arxiv_2305_06276

/-! ### 1. Exact High-Noise Bounds and Taylor-Expansion `IsLittleO` Lemmas -/

section TaylorAsymptotics

/-- Exact non-asymptotic high-noise upper bound in nats:
$\log\bigl(1 + c \prod_{i=0}^d (e^{x_i} - 1)\bigr)$. -/
noncomputable def exactBoundNats {d : ℕ} (c : ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  Real.log (1 + c * ∏ i : Fin (d + 1), (Real.exp (x i) - 1))

theorem exactBoundNats_def {d : ℕ} (c : ℝ) (x : Fin (d + 1) → ℝ) :
    exactBoundNats c x = Real.log (1 + c * ∏ i : Fin (d + 1), (Real.exp (x i) - 1)) := by
  rw [exactBoundNats]

/-- Exact non-asymptotic high-noise upper bound in bits:
$\log_2\bigl(1 + c \prod_{i=0}^d (2^{x_i} - 1)\bigr)$. -/
noncomputable def exactBoundBits {d : ℕ} (c : ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  Real.logb 2 (1 + c * ∏ i : Fin (d + 1), ((2 : ℝ) ^ (x i) - 1))

theorem exactBoundBits_def {d : ℕ} (c : ℝ) (x : Fin (d + 1) → ℝ) :
    exactBoundBits c x = Real.logb 2 (1 + c * ∏ i : Fin (d + 1), ((2 : ℝ) ^ (x i) - 1)) := by
  rw [exactBoundBits]

/-- Refined leading coefficient in nats: $1$ for even masking order $d$ and $M - 1$ for odd $d$. -/
def refinedNatsConst (M d : ℕ) : ℝ := if Even d then 1 else ((M - 1 : ℕ) : ℝ)

theorem refinedNatsConst_def (M d : ℕ) :
    refinedNatsConst M d = if Even d then 1 else ((M - 1 : ℕ) : ℝ) := by rw [refinedNatsConst]

theorem refinedHighNoiseConst_eq_mul_log_pow (M d : ℕ) :
    refinedHighNoiseConst M d = refinedNatsConst M d * (Real.log 2) ^ d := by
  rw [refinedHighNoiseConst_def, refinedNatsConst_def]; split_ifs <;> ring

/-- Bits-to-nats change-of-base identity for `exactBoundBits`. -/
theorem exactBoundBits_eq_toBits_exactBoundNats {d : ℕ} (c : ℝ) (x : Fin (d + 1) → ℝ) :
    exactBoundBits c x = toBits (exactBoundNats c (fun i ↦ Real.log 2 * x i)) := by
  have hprod : ∏ i : Fin (d + 1), ((2 : ℝ) ^ (x i) - 1) =
      ∏ i : Fin (d + 1), (Real.exp (Real.log 2 * x i) - 1) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [exactBoundBits_def, toBits_def, exactBoundNats_def, Real.logb, hprod]

private noncomputable def expQuot (t : ℝ) : ℝ := if t = 0 then 1 else (Real.exp t - 1) / t

private noncomputable def logQuot (u : ℝ) : ℝ := if u = 0 then 1 else Real.log (1 + u) / u

private lemma mul_expQuot (t : ℝ) : t * expQuot t = Real.exp t - 1 := by
  by_cases ht : t = 0 <;> simp [expQuot, ht, mul_div_cancel₀]

private lemma mul_logQuot (u : ℝ) : u * logQuot u = Real.log (1 + u) := by
  by_cases hu : u = 0 <;> simp [logQuot, hu, mul_div_cancel₀]

private lemma tendsto_quot_of_hasDerivAt {f : ℝ → ℝ} (hf0 : f 0 = 0) (hd : HasDerivAt f 1 0) :
    Tendsto (fun t : ℝ ↦ if t = 0 then 1 else f t / t) (𝓝 0) (𝓝 1) := by
  have hslope : Tendsto (fun t : ℝ ↦ f t / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [hf0, smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hslope) ε hε))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  by_cases h0 : t = 0
  · simp [h0, hε]
  · simpa [h0] using hball ht h0

private lemma tendsto_expQuot : Tendsto expQuot (𝓝 0) (𝓝 1) :=
  tendsto_quot_of_hasDerivAt (by simp) (by simpa using (Real.hasDerivAt_exp 0).sub_const 1)

private lemma tendsto_logQuot : Tendsto logQuot (𝓝 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp 0 h1
  exact tendsto_quot_of_hasDerivAt (by simp) hd

private lemma tendsto_finset_prod_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
    simp_rw [Finset.prod_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isLittleO_mul_of_tendsto_zero {α : Type*} {l : Filter α}
    {φ g : α → ℝ} (hφ : Tendsto φ l (𝓝 0)) : Asymptotics.IsLittleO l (fun x ↦ φ x * g x) g := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [(Metric.tendsto_nhds.mp hφ) c hc] with x hx
  rw [Real.dist_eq, sub_zero] at hx; rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)

private lemma tendsto_log_two_smul {d : ℕ} :
    Tendsto (fun (x : Fin (d + 1) → ℝ) i ↦ Real.log 2 * x i) (𝓝 0) (𝓝 0) := by
  rw [tendsto_pi_nhds]; intro i
  simpa using (tendsto_const_nhds (x := Real.log 2)).mul
    ((continuous_apply i).continuousAt.tendsto (x := (0 : Fin (d + 1) → ℝ)))

private lemma exactBoundNats_eq_mul_prod {d : ℕ} (c : ℝ) (x : Fin (d + 1) → ℝ) :
    exactBoundNats c x =
      (c * (∏ i : Fin (d + 1), expQuot (x i)) *
          logQuot (c * ∏ i : Fin (d + 1), (Real.exp (x i) - 1))) *
        ∏ i : Fin (d + 1), x i := by
  have hprod : ∏ i : Fin (d + 1), (Real.exp (x i) - 1) =
      (∏ i : Fin (d + 1), expQuot (x i)) * ∏ i : Fin (d + 1), x i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm, mul_expQuot]
  rw [exactBoundNats_def, ← mul_logQuot, hprod]; ring

private lemma tendsto_prod_exp_sub_one {d : ℕ} :
    Tendsto (fun x : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1), (Real.exp (x i) - 1)) (𝓝 0) (𝓝 0) := by
  have h0 : (∏ _i : Fin (d + 1), (0 : ℝ)) = 0 := by simp
  rw [← h0]; refine tendsto_finset_prod_real Finset.univ fun i _ ↦ ?_
  have hc : Tendsto (fun x : Fin (d + 1) → ℝ ↦ x i) (𝓝 0) (𝓝 0) :=
    (continuous_apply i).continuousAt.tendsto
  simpa using (Real.continuous_exp.tendsto 0 |>.comp hc).sub (tendsto_const_nhds (x := (1 : ℝ)))

private lemma tendsto_exactBoundNats_zero {d : ℕ} (c : ℝ) :
    Tendsto (fun x : Fin (d + 1) → ℝ ↦ exactBoundNats c x) (𝓝 0) (𝓝 0) := by
  have harg : Tendsto (fun x : Fin (d + 1) → ℝ ↦
      1 + c * ∏ i : Fin (d + 1), (Real.exp (x i) - 1)) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).mul (tendsto_prod_exp_sub_one (d := d)))
  simpa [exactBoundNats_def, Function.comp_def] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp harg

private lemma tendsto_exactBoundNats_factor {d : ℕ} (c : ℝ) :
    Tendsto (fun x : Fin (d + 1) → ℝ ↦
      (∏ i : Fin (d + 1), expQuot (x i)) *
        logQuot (c * ∏ i : Fin (d + 1), (Real.exp (x i) - 1))) (𝓝 0) (𝓝 1) := by
  have hprod : Tendsto (fun x : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1), expQuot (x i))
      (𝓝 0) (𝓝 1) := by
    have h1 : (∏ _i : Fin (d + 1), (1 : ℝ)) = 1 := by simp
    rw [← h1]
    exact tendsto_finset_prod_real Finset.univ fun i _ ↦
      tendsto_expQuot.comp (continuous_apply i).continuousAt.tendsto
  have hlog : Tendsto (fun x : Fin (d + 1) → ℝ ↦
      logQuot (c * ∏ i : Fin (d + 1), (Real.exp (x i) - 1))) (𝓝 0) (𝓝 1) :=
    tendsto_logQuot.comp (by
      simpa using (tendsto_const_nhds (x := c)).mul (tendsto_prod_exp_sub_one (d := d)))
  simpa using hprod.mul hlog

/-- First-order Taylor expansion of `exactBoundNats` around $0$:
$\log\bigl(1 + c \prod_{i=0}^d (e^{x_i} - 1)\bigr) = c \prod_{i=0}^d x_i
+ o\bigl(\prod_{i=0}^d x_i\bigr)$. -/
theorem exactBoundNats_sub_isLittleO {d : ℕ} (c : ℝ) :
    Asymptotics.IsLittleO (𝓝 (0 : Fin (d + 1) → ℝ))
      (fun x : Fin (d + 1) → ℝ ↦ exactBoundNats c x - c * ∏ i : Fin (d + 1), x i)
      (fun x : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1), x i) := by
  have heq : (fun x : Fin (d + 1) → ℝ ↦ exactBoundNats c x - c * ∏ i : Fin (d + 1), x i) =
      fun x ↦ (c * ((∏ i : Fin (d + 1), expQuot (x i)) *
        logQuot (c * ∏ i : Fin (d + 1), (Real.exp (x i) - 1)) - 1)) *
        ∏ i : Fin (d + 1), x i := by
    ext x; rw [exactBoundNats_eq_mul_prod]; ring
  rw [heq]; refine isLittleO_mul_of_tendsto_zero ?_
  simpa using (tendsto_const_nhds (x := c)).mul
    ((tendsto_exactBoundNats_factor (d := d) c).sub (tendsto_const_nhds (x := (1 : ℝ))))

/-- First-order Taylor expansion of `exactBoundBits` around $0$:
$\log_2\bigl(1 + c \prod_{i=0}^d (2^{x_i} - 1)\bigr) = c (\ln 2)^d \prod_{i=0}^d x_i
+ o\bigl(\prod_{i=0}^d x_i\bigr)$. -/
theorem exactBoundBits_sub_isLittleO {d : ℕ} (c : ℝ) :
    Asymptotics.IsLittleO (𝓝 (0 : Fin (d + 1) → ℝ))
      (fun x : Fin (d + 1) → ℝ ↦
        exactBoundBits c x - c * (Real.log 2) ^ d * ∏ i : Fin (d + 1), x i)
      (fun x : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1), x i) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let s : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun x i ↦ Real.log 2 * x i
  have hcomp :=
    (exactBoundNats_sub_isLittleO (d := d) c).comp_tendsto (tendsto_log_two_smul (d := d))
  have hprod_s : ∀ x : Fin (d + 1) → ℝ,
      ∏ i : Fin (d + 1), s x i = (Real.log 2) ^ (d + 1) * ∏ i : Fin (d + 1), x i := fun x ↦ by
    simp only [s, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlhs : (fun x : Fin (d + 1) → ℝ ↦
      exactBoundBits c x - c * (Real.log 2) ^ d * ∏ i : Fin (d + 1), x i) =
      fun x ↦ (Real.log 2)⁻¹ * (exactBoundNats c (s x) - c * ∏ i : Fin (d + 1), s x i) := by
    ext x; rw [exactBoundBits_eq_toBits_exactBoundNats, toBits_def, hprod_s]
    field_simp [hl2.ne']; ring
  rw [hlhs]
  exact ((hcomp.const_mul_left (Real.log 2)⁻¹).congr' Filter.EventuallyEq.rfl
    (Filter.Eventually.of_forall hprod_s)).of_const_mul_right

end TaylorAsymptotics

/-! ### 2. Theorem 8: High-Noise Asymptotic Bound -/

section Theorem8

private lemma log_card_sub_condMinEntropy_eq {G Y : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (post : Y → PMF G)
    (hpost : ∀ g : G, Measurable fun y ↦ (post y g).toReal) :
    Real.log (Fintype.card G : ℝ) - condMinEntropy μ post =
      Real.log ((Fintype.card G : ℝ) * mapSuccessProb μ post) := by
  have hM : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [condMinEntropy_def, sub_neg_eq_add, Real.log_mul hM.ne' (mapSuccessProb_pos μ hpost).ne']

private lemma toBits_log_card_sub_nonneg {G Y : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (post : Y → PMF G)
    (hpost : ∀ g : G, Measurable fun y ↦ (post y g).toReal) :
    0 ≤ toBits (Real.log (Fintype.card G : ℝ) - condMinEntropy μ post) := by
  have hM : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [toBits_def, log_card_sub_condMinEntropy_eq μ post hpost]
  exact div_nonneg (Real.log_nonneg ((inv_le_iff_one_le_mul₀' hM).mp
    (inv_card_le_mapSuccessProb μ hpost))) (Real.log_pos (by norm_num)).le

private lemma exp_log_card_sub_condMinEntropy {G Y : Type*} [Fintype G] [Nonempty G]
    [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (post : Y → PMF G)
    (hpost : ∀ g : G, Measurable fun y ↦ (post y g).toReal) :
    Real.exp (Real.log (Fintype.card G : ℝ) - condMinEntropy μ post) =
      (Fintype.card G : ℝ) * mapSuccessProb μ post := by
  have hM : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [log_card_sub_condMinEntropy_eq μ post hpost,
    Real.exp_log (mul_pos hM (mapSuccessProb_pos μ hpost))]

private lemma toBits_le_exactBoundBits_of_nats {d : ℕ} {c Id : ℝ} {I : Fin (d + 1) → ℝ}
    (h : Id ≤ exactBoundNats c I) : toBits Id ≤ exactBoundBits c (fun i ↦ toBits (I i)) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [exactBoundBits_eq_toBits_exactBoundNats, toBits_def, toBits_def]
  have hcancel : (fun i : Fin (d + 1) ↦ Real.log 2 * toBits (I i)) = I := by
    ext i; rw [toBits_def, mul_div_cancel₀ _ hl2.ne']
  rw [hcancel]; exact div_le_div_of_nonneg_right h hl2.le

private lemma toBits_le_logb_iff_le_log {x u : ℝ} : toBits x ≤ Real.logb 2 u ↔ x ≤ Real.log u := by
  rw [toBits_def, Real.logb, div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))]

private lemma log_card_sub_condMinEntropy_le_exactBoundNats
    {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ} {c : ℝ}
    {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G)
    (hpost : ∀ i g, Measurable fun y ↦ (post i y g).toReal)
    (hbound : (Fintype.card G : ℝ) *
        mapSuccessProb (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) ≤
      1 + c * ∏ i : Fin (d + 1), ((Fintype.card G : ℝ) * mapSuccessProb (μ i) (post i) - 1)) :
    Real.log (Fintype.card G : ℝ) -
        condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) ≤
      exactBoundNats c
        (fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)) := by
  have hMpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpd_pos : 0 < mapSuccessProb (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) :=
    mapSuccessProb_pos (Measure.pi μ) (measurable_pmfConvFin_toReal hpost)
  have hprod : ∏ i : Fin (d + 1), ((Fintype.card G : ℝ) * mapSuccessProb (μ i) (post i) - 1) =
      ∏ i : Fin (d + 1),
        (Real.exp (Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)) - 1) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [exp_log_card_sub_condMinEntropy (μ i) (post i) (hpost i)]
  rw [exactBoundNats_def, log_card_sub_condMinEntropy_eq _ _ (measurable_pmfConvFin_toReal hpost),
    ← hprod]
  exact Real.log_le_log (mul_pos hMpos hpd_pos) hbound

private lemma le_add_eps_mul_prod_of_ball {d : ℕ} {R : (Fin (d + 1) → ℝ) → ℝ} {C ε δ : ℝ}
    {x : Fin (d + 1) → ℝ} {y : ℝ} (hδ : 0 < δ)
    (hball : ∀ z : Fin (d + 1) → ℝ, dist z 0 < δ → ‖R z‖ ≤ ε * ‖∏ i, z i‖)
    (hnn : ∀ i, 0 ≤ x i) (hlt : ∀ i, x i < δ) (hy : y ≤ C * ∏ i, x i + R x) :
    y ≤ (C + ε) * ∏ i, x i := by
  have hdist : dist x (0 : Fin (d + 1) → ℝ) < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ]; intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn i)]; exact hlt i
  have hRle := hball x hdist
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hnn i)] at hRle
  have : R x ≤ ε * ∏ i, x i := (le_abs_self _).trans hRle
  linarith

/-- **Theorem 8 (Non-Asymptotic Bound in Nats)**: in the high-noise regime
$I_i \le \log(M / (M - 1))$, $I_d \le \log(1 + (M - 1)^d \prod_{i=0}^d (e^{I_i} - 1))$. -/
theorem thm8_highNoise_nonasymptotic_nats
    {G : Type*} [AddCommGroup G] [Fintype G] (hM : 2 ≤ Fintype.card G) {d : ℕ}
    {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G)
    (hpost : ∀ i g, Measurable fun y ↦ (post i y g).toReal)
    (hhigh : ∀ i : Fin (d + 1), Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i) ≤
      Real.log ((Fintype.card G : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ))) :
    let I : Fin (d + 1) → ℝ :=
      fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)
    let Id : ℝ := Real.log (Fintype.card G : ℝ) -
      condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))
    Id ≤ exactBoundNats (((Fintype.card G - 1 : ℕ) : ℝ) ^ d) I := by
  intro I Id; set M : ℕ := Fintype.card G; set k : ℕ := M - 1
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_add : (k : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ M)
  have hp_mem : ∀ i : Fin (d + 1), ((k : ℝ) + 1)⁻¹ ≤ mapSuccessProb (μ i) (post i) ∧
      mapSuccessProb (μ i) (post i) ≤ (k : ℝ)⁻¹ := fun i ↦ by
    refine ⟨by rw [hk_add]; exact inv_card_le_mapSuccessProb (μ i) (hpost i), ?_⟩
    have hexp := Real.exp_le_exp.mpr (hhigh i)
    rw [exp_log_card_sub_condMinEntropy (μ i) (post i) (hpost i),
      Real.exp_log (div_pos hMpos hkpos)] at hexp
    have hle := (le_div_iff₀' hMpos).mpr hexp
    rwa [div_div, mul_comm (k : ℝ) (M : ℝ), ← div_div, div_self hMpos.ne', one_div] at hle
  refine log_card_sub_condMinEntropy_le_exactBoundNats μ post hpost ?_
  have hscaled := mul_le_mul_of_nonneg_left
    (thm7_extended_gerber_cond_of_le_inv hk1 μ post hpost hp_mem) hMpos.le
  rwa [extendedBoundVal_def, hk_add, mul_add, mul_inv_cancel₀ hMpos.ne',
    ← mul_assoc, mul_div_cancel₀ _ hMpos.ne'] at hscaled

/-- **Theorem 8 (Non-Asymptotic Bound in Bits)**: bits form of
`thm8_highNoise_nonasymptotic_nats`. -/
theorem thm8_highNoise_nonasymptotic_bits
    {G : Type*} [AddCommGroup G] [Fintype G] (hM : 2 ≤ Fintype.card G) {d : ℕ}
    {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G)
    (hpost : ∀ i g, Measurable fun y ↦ (post i y g).toReal)
    (hhigh : ∀ i : Fin (d + 1),
      toBits (Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)) ≤
        Real.logb 2 ((Fintype.card G : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ))) :
    let I := fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)
    let Id := Real.log (Fintype.card G : ℝ) -
      condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))
    toBits Id ≤ exactBoundBits (((Fintype.card G - 1 : ℕ) : ℝ) ^ d) (fun i ↦ toBits (I i)) :=
  toBits_le_exactBoundBits_of_nats <|
    thm8_highNoise_nonasymptotic_nats hM μ post hpost fun i ↦ toBits_le_logb_iff_le_log.mp (hhigh i)

/-- **Theorem 8 (Asymptotic for High Noise)**: there exists a channel-independent remainder
$R(x) = o(\prod_i x_i)$ as $x \to 0$ with $I_d \le C_d \prod_i I_i + R(I)$ in bits. -/
theorem thm8_highNoise_asymptotic.{u}
    {G : Type*} [AddCommGroup G] [Fintype G] (hM : 2 ≤ Fintype.card G) (d : ℕ) :
    ∃ R : (Fin (d + 1) → ℝ) → ℝ,
      Asymptotics.IsLittleO (𝓝 (0 : Fin (d + 1) → ℝ)) R (fun x ↦ ∏ i : Fin (d + 1), x i) ∧
      ∀ {Y : Fin (d + 1) → Type u} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
        [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G),
        (∀ i g, Measurable fun y ↦ (post i y g).toReal) →
        let I := fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)
        let Id := Real.log (Fintype.card G : ℝ) -
          condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))
        (∀ i, toBits (I i) ≤
          Real.logb 2 ((Fintype.card G : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ))) →
        toBits Id ≤ highNoiseConst (Fintype.card G) d * ∏ i : Fin (d + 1), toBits (I i) +
          R (fun i ↦ toBits (I i)) := by
  let c : ℝ := ((Fintype.card G - 1 : ℕ) : ℝ) ^ d
  refine ⟨fun x ↦ exactBoundBits c x - highNoiseConst (Fintype.card G) d * ∏ i, x i,
    by simpa only [highNoiseConst_def, c] using exactBoundBits_sub_isLittleO (d := d) c, ?_⟩
  intro Y _ μ _ post hpost I Id hhigh
  have hle := thm8_highNoise_nonasymptotic_bits hM μ post hpost hhigh; linarith

/-- **Theorem 8 ($\varepsilon$-$\delta$ Formulation)**: for every $\varepsilon > 0$ there is
$\delta > 0$ such that $\forall i, I_i < \delta$ gives $I_d \le (C_d + \varepsilon)\prod_i I_i$. -/
theorem thm8_highNoise_asymptotic_eps.{u}
    {G : Type*} [AddCommGroup G] [Fintype G] (hM : 2 ≤ Fintype.card G) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0,
      ∀ {Y : Fin (d + 1) → Type u} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
        [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G),
        (∀ i g, Measurable fun y ↦ (post i y g).toReal) →
        let I := fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)
        let Id := Real.log (Fintype.card G : ℝ) -
          condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))
        (∀ i, toBits (I i) < δ) →
        toBits Id ≤
          (highNoiseConst (Fintype.card G) d + ε) * ∏ i : Fin (d + 1), toBits (I i) := by
  obtain ⟨R, hR, hbound⟩ := thm8_highNoise_asymptotic.{u} (G := G) hM d
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp hR) hε)
  have hkpos : (0 : ℝ) < ((Fintype.card G - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hthr : 0 < Real.logb 2 ((Fintype.card G : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ)) :=
    Real.logb_pos (by norm_num) ((one_lt_div hkpos).mpr (by exact_mod_cast (by omega :
      Fintype.card G - 1 < Fintype.card G)))
  refine ⟨min δ₁ (Real.logb 2 ((Fintype.card G : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ))),
    lt_min hδ₁ hthr, fun μ _ post hpost hlt ↦ le_add_eps_mul_prod_of_ball hδ₁ hball
      (fun i ↦ toBits_log_card_sub_nonneg (μ i) (post i) (hpost i))
      (fun i ↦ lt_of_lt_of_le (hlt i) (min_le_left _ _))
      (hbound μ post hpost fun i ↦ (hlt i).le.trans (min_le_right _ _))⟩

end Theorem8

/-! ### 3. Theorem 10: Taylor Expansion for the Refined Bound -/

section Theorem10

/-- **Theorem 10 (Non-Asymptotic Refined Bound in Nats)**: unconditionally in nats,
$I_d \le \log(1 + c_d \prod_i (e^{I_i} - 1))$ with $c_d = 1$ ($d$ even) or $M - 1$ ($d$ odd). -/
theorem thm10_refined_nonasymptotic_nats
    {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ}
    {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G)
    (hpost : ∀ i g, Measurable fun y ↦ (post i y g).toReal) :
    let I := fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)
    let Id := Real.log (Fintype.card G : ℝ) -
      condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))
    Id ≤ exactBoundNats (refinedNatsConst (Fintype.card G) d) I := by
  intro I Id
  have hMpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_add : ((Fintype.card G - 1 : ℕ) : ℝ) + 1 = (Fintype.card G : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel Fintype.card_pos
  refine log_card_sub_condMinEntropy_le_exactBoundNats μ post hpost ?_
  have hscaled := mul_le_mul_of_nonneg_left
    (mapSuccessProb_pmfConvFin_le_refinedBoundVal_highEntropy μ post hpost) hMpos.le
  rw [refinedBoundVal_def, hk_add] at hscaled; rw [refinedNatsConst_def]
  split_ifs at hscaled ⊢
  · rwa [mul_add, mul_inv_cancel₀ hMpos.ne', ← mul_assoc, mul_inv_cancel₀ hMpos.ne'] at hscaled
  · rwa [mul_add, mul_inv_cancel₀ hMpos.ne', ← mul_assoc, mul_div_cancel₀ _ hMpos.ne'] at hscaled

/-- **Theorem 10 (Non-Asymptotic Refined Bound in Bits)**: bits form of
`thm10_refined_nonasymptotic_nats`. -/
theorem thm10_refined_nonasymptotic_bits
    {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ}
    {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G)
    (hpost : ∀ i g, Measurable fun y ↦ (post i y g).toReal) :
    let I := fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)
    let Id := Real.log (Fintype.card G : ℝ) -
      condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))
    toBits Id ≤ exactBoundBits (refinedNatsConst (Fintype.card G) d) (fun i ↦ toBits (I i)) :=
  toBits_le_exactBoundBits_of_nats (thm10_refined_nonasymptotic_nats μ post hpost)

/-- **Theorem 10 (Taylor Expansion for the Refined Bound)**: there exists a channel-independent
remainder $R(x) = o(\prod_i x_i)$ as $x \to 0$ with $I_d \le C_d^{\mathrm{ref}} \prod_i I_i + R(I)$
in bits. -/
theorem thm10_taylor_refined.{u}
    {G : Type*} [AddCommGroup G] [Fintype G] (d : ℕ) :
    ∃ R : (Fin (d + 1) → ℝ) → ℝ,
      Asymptotics.IsLittleO (𝓝 (0 : Fin (d + 1) → ℝ)) R (fun x ↦ ∏ i : Fin (d + 1), x i) ∧
      ∀ {Y : Fin (d + 1) → Type u} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
        [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G),
        (∀ i g, Measurable fun y ↦ (post i y g).toReal) →
        let I := fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)
        let Id := Real.log (Fintype.card G : ℝ) -
          condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))
        toBits Id ≤ refinedHighNoiseConst (Fintype.card G) d * ∏ i : Fin (d + 1), toBits (I i) +
          R (fun i ↦ toBits (I i)) := by
  let c : ℝ := refinedNatsConst (Fintype.card G) d
  refine ⟨fun x ↦ exactBoundBits c x - refinedHighNoiseConst (Fintype.card G) d * ∏ i, x i,
    by simpa only [refinedHighNoiseConst_eq_mul_log_pow, c] using
      exactBoundBits_sub_isLittleO (d := d) c, ?_⟩
  intro Y _ μ _ post hpost I Id
  have hle := thm10_refined_nonasymptotic_bits μ post hpost; linarith

/-- **Theorem 10 under the Pointwise High-Noise Hypothesis**: under
$1/M \le \exp(-H_\infty(X_i | Y_i = y)) \le 1/(M - 1)$, every share satisfies
$I_i \le \log_2(M / (M - 1))$ and the refined Taylor bound holds. -/
theorem thm10_taylor_refined_of_highNoise.{u}
    {G : Type*} [AddCommGroup G] [Fintype G] (hM : 2 ≤ Fintype.card G) (d : ℕ) :
    ∃ R : (Fin (d + 1) → ℝ) → ℝ,
      Asymptotics.IsLittleO (𝓝 (0 : Fin (d + 1) → ℝ)) R (fun x ↦ ∏ i : Fin (d + 1), x i) ∧
      ∀ {Y : Fin (d + 1) → Type u} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
        [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G),
        (∀ i g, Measurable fun y ↦ (post i y g).toReal) →
        (∀ i y, (Fintype.card G : ℝ)⁻¹ ≤ Real.exp (-minEntropy (post i y)) ∧
          Real.exp (-minEntropy (post i y)) ≤ ((Fintype.card G - 1 : ℕ) : ℝ)⁻¹) →
        let I := fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)
        let Id := Real.log (Fintype.card G : ℝ) -
          condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))
        (∀ i, toBits (I i) ≤
          Real.logb 2 ((Fintype.card G : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ))) ∧
        toBits Id ≤ refinedHighNoiseConst (Fintype.card G) d * ∏ i : Fin (d + 1), toBits (I i) +
          R (fun i ↦ toBits (I i)) := by
  obtain ⟨R, hR, hbound⟩ := thm10_taylor_refined.{u} (G := G) d
  have hMpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨R, hR, ?_⟩
  intro Y _ μ _ post hpost hhyp I Id
  refine ⟨fun i ↦ ?_, hbound μ post hpost⟩
  rw [toBits_le_logb_iff_le_log,
    show I i = Real.log ((Fintype.card G : ℝ) * mapSuccessProb (μ i) (post i)) from
      log_card_sub_condMinEntropy_eq (μ i) (post i) (hpost i), div_eq_mul_inv]
  have hp_le : mapSuccessProb (μ i) (post i) ≤ ((Fintype.card G - 1 : ℕ) : ℝ)⁻¹ := by
    rw [mapSuccessProb_def]
    calc ∫ y, maxProb (post i y) ∂μ i
        ≤ ∫ _y, ((Fintype.card G - 1 : ℕ) : ℝ)⁻¹ ∂μ i :=
          integral_mono (integrable_maxProb (μ i) (hpost i)) (integrable_const _) fun y ↦ by
            simpa only [exp_neg_minEntropy] using (hhyp i y).2
      _ = ((Fintype.card G - 1 : ℕ) : ℝ)⁻¹ := by simp
  exact Real.log_le_log (mul_pos hMpos (mapSuccessProb_pos (μ i) (hpost i)))
    (mul_le_mul_of_nonneg_left hp_le hMpos.le)

/-- **Theorem 10 ($\varepsilon$-$\delta$ Formulation)**: for every $\varepsilon > 0$ there is
$\delta > 0$ with $\forall i, I_i < \delta$ giving $I_d \le (C_d^{\mathrm{ref}} + \varepsilon)
\prod_i I_i$. -/
theorem thm10_taylor_refined_eps.{u}
    {G : Type*} [AddCommGroup G] [Fintype G] (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0,
      ∀ {Y : Fin (d + 1) → Type u} [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i))
        [∀ i, IsProbabilityMeasure (μ i)] (post : ∀ i, Y i → PMF G),
        (∀ i g, Measurable fun y ↦ (post i y g).toReal) →
        let I := fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)
        let Id := Real.log (Fintype.card G : ℝ) -
          condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))
        (∀ i, toBits (I i) < δ) →
        toBits Id ≤
          (refinedHighNoiseConst (Fintype.card G) d + ε) * ∏ i : Fin (d + 1), toBits (I i) := by
  obtain ⟨R, hR, hbound⟩ := thm10_taylor_refined.{u} (G := G) d
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp hR) hε)
  refine ⟨δ, hδ, fun μ _ post hpost hlt ↦ le_add_eps_mul_prod_of_ball hδ hball
    (fun i ↦ toBits_log_card_sub_nonneg (μ i) (post i) (hpost i)) hlt (hbound μ post hpost)⟩

/-- For all $M \ge 2$ and $d \ge 0$, $C_d^{\mathrm{ref}} \le C_d$. -/
theorem refinedHighNoiseConst_le_highNoiseConst {M d : ℕ} (hM : 2 ≤ M) :
    refinedHighNoiseConst M d ≤ highNoiseConst M d := by
  rw [refinedHighNoiseConst_def, highNoiseConst_def]
  have hl2_nn : 0 ≤ (Real.log 2) ^ d := pow_nonneg (Real.log_pos (by norm_num)).le d
  have hM1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
  split_ifs with hd
  · simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hM1 (n := d)) hl2_nn
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ hd (h0 ▸ Even.zero)
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hM1 hd1) hl2_nn

/-- Strict improvement of Theorem 10 over Theorem 8: $C_d^{\mathrm{ref}} < C_d$ for $M \ge 3$,
$d \ge 2$. -/
theorem refinedHighNoiseConst_lt_highNoiseConst {M d : ℕ} (hM : 3 ≤ M) (hd : 2 ≤ d) :
    refinedHighNoiseConst M d < highNoiseConst M d := by
  rw [refinedHighNoiseConst_def, highNoiseConst_def]
  have hl2_pos : 0 < (Real.log 2) ^ d := pow_pos (Real.log_pos (by norm_num)) d
  have hM1 : (1 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < M - 1)
  split_ifs with hev
  · simpa using mul_lt_mul_of_pos_right (one_lt_pow₀ hM1 (by omega : d ≠ 0)) hl2_pos
  · exact mul_lt_mul_of_pos_right (by simpa using pow_lt_pow_right₀ hM1 (by omega : 1 < d)) hl2_pos

end Theorem10

/-! ### 4. Corollary 1: Attack Success Probability Bound -/

section Corollary1

private lemma maxInfo_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (pX : PMF X) (pYX : X → Y → ℝ) (μY : Measure Y) (hnn : ∀ x y, 0 ≤ pYX x y)
    (hmeas : ∀ x, Measurable (pYX x)) (hint : ∀ x, Integrable (pYX x) μY)
    (hnorm : ∀ x, ∫ y, pYX x y ∂μY = 1) : 0 ≤ maxInfo pX pYX μY := by
  classical
  rw [maxInfo_def]; obtain ⟨x₀, hx₀⟩ := exists_eq_maxProb pX
  have hx₀p : 0 < (pX x₀).toReal := hx₀.symm ▸ maxProb_pos pX
  let f : X → Y → ℝ := fun x y ↦ if 0 < (pX x).toReal then pYX x y else 0
  have hsum_int : ∀ s : Finset X, Integrable (fun y ↦ ∑ x ∈ s, pYX x y) μY := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih => simp_rw [Finset.sum_insert hat]; exact (hint a).add ih
  have hsup_m : Measurable fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x y) := by
    rw [show (fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x y)) =
        Finset.univ.sup' Finset.univ_nonempty f by ext y; simp]
    exact Finset.measurable_sup' Finset.univ_nonempty fun x _ ↦ by
      dsimp only [f]; split_ifs <;> [exact hmeas x; exact measurable_const]
  have hfx₀ : ∀ y, f x₀ y = pYX x₀ y := fun y ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hx₀p).elim
  have hsup_int : Integrable
      (fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x y)) μY := by
    refine (hsum_int Finset.univ).mono' hsup_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x y) :=
      (hnn x₀ y).trans ((hfx₀ y).symm.trans_le
        (Finset.le_sup' (f := fun x ↦ f x y) (Finset.mem_univ x₀)))
    rw [Real.norm_of_nonneg h0]
    exact Finset.sup'_le _ _ fun x _ ↦ by
      dsimp only [f]; split_ifs
      · exact Finset.single_le_sum (fun x' _ ↦ hnn x' y) (Finset.mem_univ x)
      · exact Finset.sum_nonneg fun x' _ ↦ hnn x' y
  have h1 : (1 : ℝ) ≤ ∫ y, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x y) ∂μY := by
    rw [← hnorm x₀]; exact integral_mono (hint x₀) hsup_int fun y ↦
      (hfx₀ y).symm.trans_le (Finset.le_sup' (f := fun x ↦ f x y) (Finset.mem_univ x₀))
  exact Real.log_nonneg h1

/-- **Corollary 1 (Exact Exponential Bound)**: exponentiating Theorem 3 bounds the MAP attack
success probability in nats, in exact bits ($2^{m I_{\mathrm{bits}}}/M$), and in looser
$\exp(m I_{\mathrm{bits}})/M$ form. -/
theorem cor1_bound_ps_exp
    {G T X Y : Type*} [Fintype G] [Nonempty G] [Finite T] [Nonempty T] [Fintype X] [Nonempty X]
    [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace Y] (m : ℕ) (pK : PMF G)
    (hunif : ∀ k, (pK k).toReal = (Fintype.card G : ℝ)⁻¹) (pT : PMF (Fin m → T))
    (pKT : PMF (G × (Fin m → T)))
    (hKT_prod : ∀ k tm, (pKT (k, tm)).toReal = (pK k).toReal * (pT tm).toReal)
    (pX_of_KT : G × (Fin m → T) → PMF (Fin m → X)) (pX : PMF X)
    (hX_iid : ∀ xm, ((pKT.bind pX_of_KT) xm).toReal = ∏ j : Fin m, (pX (xm j)).toReal)
    (pYX : X → Y → ℝ) (μY : Measure Y) [SigmaFinite μY] (hnn : ∀ x y, 0 ≤ pYX x y)
    (hmeas : ∀ x, Measurable (pYX x)) (hint : ∀ x, Integrable (pYX x) μY)
    (hnorm : ∀ x, ∫ y, pYX x y ∂μY = 1) :
    let μY_prod : Measure (Fin m → Y) := Measure.pi fun _ : Fin m ↦ μY
    let pYX_prod : (Fin m → X) → (Fin m → Y) → ℝ := fun xm ym ↦ ∏ j : Fin m, pYX (xm j) (ym j)
    let pYKT : G → (Fin m → T) → (Fin m → Y) → ℝ :=
      fun k tm ym ↦ ∑ xm : Fin m → X, (pX_of_KT (k, tm) xm).toReal * pYX_prod xm ym
    let Ps := (Fintype.card G : ℝ)⁻¹ *
      ∫ tm, ∫ ym, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k tm ym) ∂μY_prod
        ∂pT.toMeasure
    Ps ≤ Real.exp ((m : ℝ) * maxInfo pX pYX μY) / (Fintype.card G : ℝ) ∧
    Ps ≤ (2 : ℝ) ^ ((m : ℝ) * toBits (maxInfo pX pYX μY)) / (Fintype.card G : ℝ) ∧
    Ps ≤ Real.exp ((m : ℝ) * toBits (maxInfo pX pYX μY)) / (Fintype.card G : ℝ) := by
  intro μY_prod pYX_prod pYKT Ps
  have hMpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2_le : Real.log 2 ≤ 1 := by
    calc Real.log 2 ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      _ = 1 := Real.log_exp 1
  have hlin := thm3_linear_bound m pK hunif pT pKT hKT_prod pX_of_KT pX hX_iid
    pYX μY hnn hmeas hint hnorm
  have hnats : Ps ≤ Real.exp ((m : ℝ) * maxInfo pX pYX μY) / (Fintype.card G : ℝ) := by
    rcases le_or_gt Ps 0 with hPs | hPs
    · exact hPs.trans (div_nonneg (Real.exp_pos _).le hMpos.le)
    · have hexp := Real.exp_le_exp.mpr hlin
      rw [Real.exp_log (mul_pos hMpos hPs)] at hexp; exact (le_div_iff₀' hMpos).mpr hexp
  have hbits_eq : (2 : ℝ) ^ ((m : ℝ) * toBits (maxInfo pX pYX μY)) =
      Real.exp ((m : ℝ) * maxInfo pX pYX μY) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), toBits_def]; congr 1; field_simp [hl2.ne']
  have hlooser : Real.exp ((m : ℝ) * maxInfo pX pYX μY) / (Fintype.card G : ℝ) ≤
      Real.exp ((m : ℝ) * toBits (maxInfo pX pYX μY)) / (Fintype.card G : ℝ) := by
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))) hMpos.le
    rw [toBits_def, le_div_iff₀ hl2]
    exact mul_le_of_le_one_right (maxInfo_nonneg pX pYX μY hnn hmeas hint hnorm) hl2_le
  exact ⟨hnats, hbits_eq.symm ▸ hnats, hnats.trans hlooser⟩

private lemma exp_div_sub_isLittleO_of_isLittleO {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    {a : ℝ} (M m : ℕ) (hf0 : Tendsto f (𝓝 0) (𝓝 0))
    (hfo : Asymptotics.IsLittleO (𝓝 0)
      (fun x ↦ f x - a * ∏ i : Fin (d + 1), x i) (fun x ↦ ∏ i : Fin (d + 1), x i)) :
    Asymptotics.IsLittleO (𝓝 (0 : Fin (d + 1) → ℝ))
      (fun x ↦ Real.exp ((m : ℝ) * f x) / (M : ℝ) -
        ((M : ℝ)⁻¹ + ((m : ℝ) * a / (M : ℝ)) * ∏ i : Fin (d + 1), x i))
      (fun x ↦ ∏ i : Fin (d + 1), x i) := by
  have hq : Tendsto (fun x ↦ expQuot ((m : ℝ) * f x)) (𝓝 0) (𝓝 1) :=
    tendsto_expQuot.comp (by simpa using (tendsto_const_nhds (x := (m : ℝ))).mul hf0)
  have h1 : Asymptotics.IsLittleO (𝓝 0)
      (fun x ↦ ((m : ℝ) / (M : ℝ) * expQuot ((m : ℝ) * f x)) *
        (f x - a * ∏ i : Fin (d + 1), x i)) (fun x ↦ ∏ i : Fin (d + 1), x i) := by
    simpa using (((tendsto_const_nhds (x := (m : ℝ) / (M : ℝ))).mul hq).isBigO_one ℝ).mul_isLittleO
      hfo
  have h2 : Asymptotics.IsLittleO (𝓝 0)
      (fun x ↦ (((m : ℝ) * a / (M : ℝ)) * (expQuot ((m : ℝ) * f x) - 1)) *
        ∏ i : Fin (d + 1), x i) (fun x ↦ ∏ i : Fin (d + 1), x i) :=
    isLittleO_mul_of_tendsto_zero (by
      simpa using (tendsto_const_nhds (x := (m : ℝ) * a / (M : ℝ))).mul
        (hq.sub (tendsto_const_nhds (x := (1 : ℝ)))))
  have hid : (fun x : Fin (d + 1) → ℝ ↦
      Real.exp ((m : ℝ) * f x) / (M : ℝ) -
        ((M : ℝ)⁻¹ + ((m : ℝ) * a / (M : ℝ)) * ∏ i : Fin (d + 1), x i)) =
      fun x ↦ ((m : ℝ) / (M : ℝ) * expQuot ((m : ℝ) * f x)) *
          (f x - a * ∏ i : Fin (d + 1), x i) +
        (((m : ℝ) * a / (M : ℝ)) * (expQuot ((m : ℝ) * f x) - 1)) * ∏ i : Fin (d + 1), x i := by
    ext x
    have : Real.exp ((m : ℝ) * f x) = 1 + ((m : ℝ) * f x) * expQuot ((m : ℝ) * f x) := by
      linarith [mul_expQuot ((m : ℝ) * f x)]
    rw [this]; ring
  rw [hid]; exact h1.add h2

private lemma tendsto_exactBoundBits_zero {d : ℕ} (c : ℝ) :
    Tendsto (fun x : Fin (d + 1) → ℝ ↦ exactBoundBits c x) (𝓝 0) (𝓝 0) := by
  have h1 := ((tendsto_exactBoundNats_zero (d := d) c).comp
    (tendsto_log_two_smul (d := d))).div_const (Real.log 2)
  rw [zero_div] at h1
  exact h1.congr fun x ↦ by
    rw [Function.comp_apply, exactBoundBits_eq_toBits_exactBoundNats, toBits_def]

/-- **Corollary 1 (Asymptotic Expansion in Nats)**:
$\exp(m \cdot \text{exactBoundNats}(c_d, x)) / M = \frac{1}{M} + \frac{m c_d}{M} \prod_i x_i
+ o(\prod_i x_i)$. -/
theorem cor1_bound_ps_asymptotic_nats (M d m : ℕ) :
    Asymptotics.IsLittleO (𝓝 (0 : Fin (d + 1) → ℝ))
      (fun x : Fin (d + 1) → ℝ ↦
        Real.exp ((m : ℝ) * exactBoundNats (refinedNatsConst M d) x) / (M : ℝ) -
          ((M : ℝ)⁻¹ + ((m : ℝ) * refinedNatsConst M d / (M : ℝ)) * ∏ i : Fin (d + 1), x i))
      (fun x : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1), x i) :=
  exp_div_sub_isLittleO_of_isLittleO M m
    (tendsto_exactBoundNats_zero (refinedNatsConst M d))
    (exactBoundNats_sub_isLittleO (refinedNatsConst M d))

/-- **Corollary 1 (Exact Asymptotic Expansion in Bits)**:
$2^{m \cdot \text{exactBoundBits}(c_d, x)} / M = \frac{1}{M}
+ \frac{m (\ln 2) C_d^{\mathrm{ref}}}{M} \prod_i x_i + o(\prod_i x_i)$. -/
theorem cor1_bound_ps_asymptotic_bits (M d m : ℕ) :
    Asymptotics.IsLittleO (𝓝 (0 : Fin (d + 1) → ℝ))
      (fun x : Fin (d + 1) → ℝ ↦
        (2 : ℝ) ^ ((m : ℝ) * exactBoundBits (refinedNatsConst M d) x) / (M : ℝ) -
          ((M : ℝ)⁻¹ + ((m : ℝ) * Real.log 2 * refinedHighNoiseConst M d / (M : ℝ)) *
            ∏ i : Fin (d + 1), x i))
      (fun x : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1), x i) := by
  have hf0 : Tendsto (fun x : Fin (d + 1) → ℝ ↦
      Real.log 2 * exactBoundBits (refinedNatsConst M d) x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.log 2)).mul
      (tendsto_exactBoundBits_zero (d := d) (refinedNatsConst M d))
  have hfo : Asymptotics.IsLittleO (𝓝 0)
      (fun x : Fin (d + 1) → ℝ ↦ Real.log 2 * exactBoundBits (refinedNatsConst M d) x -
        (Real.log 2 * refinedHighNoiseConst M d) * ∏ i : Fin (d + 1), x i)
      (fun x : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1), x i) := by
    refine ((exactBoundBits_sub_isLittleO (d := d) (refinedNatsConst M d)).const_mul_left
      (Real.log 2)).congr' (Filter.Eventually.of_forall fun x ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only; rw [refinedHighNoiseConst_eq_mul_log_pow]; ring
  refine (exp_div_sub_isLittleO_of_isLittleO M m hf0 hfo).congr'
    (Filter.Eventually.of_forall fun x ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf

/-- **Corollary 1 (Looser `exp`-on-Bits Asymptotic Expansion)**:
$\exp(m \cdot \text{exactBoundBits}(c_d, x)) / M = \frac{1}{M}
+ \frac{m C_d^{\mathrm{ref}}}{M} \prod_i x_i + o(\prod_i x_i)$. -/
theorem cor1_bound_ps_asymptotic_exp_bits (M d m : ℕ) :
    Asymptotics.IsLittleO (𝓝 (0 : Fin (d + 1) → ℝ))
      (fun x : Fin (d + 1) → ℝ ↦
        Real.exp ((m : ℝ) * exactBoundBits (refinedNatsConst M d) x) / (M : ℝ) -
          ((M : ℝ)⁻¹ + ((m : ℝ) * refinedHighNoiseConst M d / (M : ℝ)) *
            ∏ i : Fin (d + 1), x i))
      (fun x : Fin (d + 1) → ℝ ↦ ∏ i : Fin (d + 1), x i) :=
  exp_div_sub_isLittleO_of_isLittleO M m
    (tendsto_exactBoundBits_zero (d := d) (refinedNatsConst M d))
    (by simpa only [refinedHighNoiseConst_eq_mul_log_pow] using
      exactBoundBits_sub_isLittleO (d := d) (refinedNatsConst M d))

/-- **Corollary 1 (End-to-End Masked Attack Success Probability Bound)**: combines Theorem 3,
Bayes' rule, and the conditional refined Mrs. Gerber bound for $m$-trace $(d+1)$-share masked
implementations on any finite abelian group $G$ in both nats and bits. -/
theorem cor1_masked_attack_success_bound
    {G T : Type*} [AddCommGroup G] [Fintype G] [Finite T] [Nonempty T]
    [MeasurableSpace T] [MeasurableSingletonClass T] {d : ℕ} {Ys : Fin (d + 1) → Type*}
    [∀ i, MeasurableSpace (Ys i)] (m : ℕ) (pK : PMF G)
    (hunifK : ∀ k, (pK k).toReal = (Fintype.card G : ℝ)⁻¹) (pT : PMF (Fin m → T))
    (pKT : PMF (G × (Fin m → T)))
    (hKT_prod : ∀ k tm, (pKT (k, tm)).toReal = (pK k).toReal * (pT tm).toReal)
    (pX_of_KT : G × (Fin m → T) → PMF (Fin m → G)) (pX : PMF G)
    (hunifX : ∀ x, (pX x).toReal = (Fintype.card G : ℝ)⁻¹)
    (hX_iid : ∀ xm, ((pKT.bind pX_of_KT) xm).toReal = ∏ j : Fin m, (pX (xm j)).toReal)
    (pYX : G → (∀ i, Ys i) → ℝ) (μY : Measure (∀ i, Ys i)) [SigmaFinite μY]
    (hnn : ∀ x y, 0 ≤ pYX x y) (hmeas : ∀ x, Measurable (pYX x))
    (hint : ∀ x, Integrable (pYX x) μY) (hnorm : ∀ x, ∫ y, pYX x y ∂μY = 1)
    (μ : ∀ i, Measure (Ys i)) [∀ i, IsProbabilityMeasure (μ i)]
    (post : ∀ i, Ys i → PMF G) (hpost : ∀ i g, Measurable fun y ↦ (post i y g).toReal)
    (hmarg : μY.withDensity (fun y ↦ ENNReal.ofReal (∑ x : G, (pX x).toReal * pYX x y)) =
      Measure.pi μ)
    (hbayes : ∀ y x,
      (pmfConvFin (fun i ↦ post i (y i)) x).toReal * (∑ x' : G, (pX x').toReal * pYX x' y) =
        (pX x).toReal * pYX x y) :
    let μY_prod : Measure (Fin m → ∀ i, Ys i) := Measure.pi fun _ : Fin m ↦ μY
    let pYX_prod : (Fin m → G) → (Fin m → ∀ i, Ys i) → ℝ :=
      fun xm ym ↦ ∏ j : Fin m, pYX (xm j) (ym j)
    let pYKT : G → (Fin m → T) → (Fin m → ∀ i, Ys i) → ℝ :=
      fun k tm ym ↦ ∑ xm : Fin m → G, (pX_of_KT (k, tm) xm).toReal * pYX_prod xm ym
    let Ps := (Fintype.card G : ℝ)⁻¹ *
      ∫ tm, ∫ ym, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ pYKT k tm ym) ∂μY_prod
        ∂pT.toMeasure
    let I : Fin (d + 1) → ℝ :=
      fun i ↦ Real.log (Fintype.card G : ℝ) - condMinEntropy (μ i) (post i)
    Ps ≤ Real.exp ((m : ℝ) * exactBoundNats (refinedNatsConst (Fintype.card G) d) I) /
        (Fintype.card G : ℝ) ∧
    Ps ≤ (2 : ℝ) ^ ((m : ℝ) * exactBoundBits (refinedNatsConst (Fintype.card G) d)
        (fun i ↦ toBits (I i))) / (Fintype.card G : ℝ) := by
  intro μY_prod pYX_prod pYKT Ps I
  have hMpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcor := (cor1_bound_ps_exp m pK hunifK pT pKT hKT_prod pX_of_KT pX hX_iid
    pYX μY hnn hmeas hint hnorm).1
  have hmi : maxInfo pX pYX μY =
      Real.log (Fintype.card G : ℝ) -
        condMinEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) := by
    have h := maxInfo_eq_log_card_sub_condMinEntropy pX hunifX pYX μY hnn hint hnorm
      (fun y ↦ pmfConvFin fun i ↦ post i (y i)) hbayes
    dsimp only at h; rwa [hmarg] at h
  have hnats : Ps ≤ Real.exp ((m : ℝ) * exactBoundNats (refinedNatsConst (Fintype.card G) d) I) /
      (Fintype.card G : ℝ) := by
    refine hcor.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hMpos.le)
    rw [hmi]
    exact mul_le_mul_of_nonneg_left (thm10_refined_nonasymptotic_nats μ post hpost)
      (Nat.cast_nonneg m)
  refine ⟨hnats, ?_⟩
  have hbits_eq : (2 : ℝ) ^ ((m : ℝ) * exactBoundBits (refinedNatsConst (Fintype.card G) d)
      (fun i ↦ toBits (I i))) =
      Real.exp ((m : ℝ) * exactBoundNats (refinedNatsConst (Fintype.card G) d) I) := by
    rw [exactBoundBits_eq_toBits_exactBoundNats, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      toBits_def]
    have hcancel : (fun i : Fin (d + 1) ↦ Real.log 2 * toBits (I i)) = I := by
      ext i; rw [toBits_def, mul_div_cancel₀ _ hl2.ne']
    rw [hcancel]; congr 1; field_simp [hl2.ne']
  rwa [hbits_eq]

end Corollary1

end Papers.arxiv_2305_06276
