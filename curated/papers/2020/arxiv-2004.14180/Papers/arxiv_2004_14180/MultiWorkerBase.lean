module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Haozhi Huang, Wei
   Liu, "Quantized Adam with Error Feedback", arXiv:2004.14180 (v2),
   https://arxiv.org/abs/2004.14180. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_14180.StochasticDescent

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic

/-!
# Multi-Worker Parameter-Server Potential, Lemma 4.11, and Lemma 4.12

Auxiliary potential sequence `M_t`, shared measurability/integrability/telescoping helpers,
uniform-stopping Lemma 4.11, and potential-sum bound Lemma 4.12 for distributed Quantized Adam
with additive weight quantization, contractive gradient quantization, and error feedback
("Quantized Adam with Error Feedback", `arXiv:2004.14180v2`, Algorithms 2–3).

## Main declarations

- `Papers.arxiv_2004_14180.multiWorkerM`, `multiWorkerM_zero`, `multiWorkerM_of_ge_one`:
  the auxiliary sequence `M_t` from Notation 3 (`sample-acmsmall.tex:1107, 1207`).
- `Papers.arxiv_2004_14180.multiWorker_avg_expected_norm_sq_le`: **Lemma 4.11**
  (`sample-acmsmall.tex:1156-1164`).
- `Papers.arxiv_2004_14180.sum_multiWorkerM_le`: **Lemma 4.12**
  (`sample-acmsmall.tex:1166-1232`).

## Source correspondence

- `sample-acmsmall.tex` (arXiv:2004.14180v2) Section 3.2 (`L434-523`), Section 4.3 (`L1098-1232`):
  Notation 3 (`L1100-1113`), Lemma 4.11 (`L1156-1164`), and Lemma 4.12 (`L1166-1232`).

## Formalization notes

- Notation 3 (`sample-acmsmall.tex:1107`) and `N_t` (`L1218`) omit the factor `δ_x` in the last
  summand `(1/N) * 2 L ∑_i ‖Δ_t^{(i)}‖`, whereas the derivation of Lemma 4.12 (`L1171, L1228`)
  includes `δ_x`; `multiWorkerM` includes `δ_x` so full-precision weights (`δ_x = 0`) incur zero
  quantization bias.
-/

public section

noncomputable section

namespace Papers.arxiv_2004_14180

open MeasureTheory InnerProductSpace

/-! ### Auxiliary Potential `M_t` (Notation 3) -/

/-- Auxiliary expectation sequence `M_t` from Notation 3 (`sample-acmsmall.tex:1107`, with the
`δ_x` weight-quantization factor matching Lemma 4.12 at `L1171`), set to `0` at `t = 0`. -/
def multiWorkerM {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δx : ℝ)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δg : ℝ)
    (xInit : EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  if t = 0 then 0
  else
    ∫ ω, ((N : ℝ)⁻¹ *
        (∑ i : Fin N,
          ⟪gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t),
            adamDelta s (g i · ω) t⟫_ℝ) +
      ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
        (∑ i : Fin N, ∑ j : Fin N,
          ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) +
      ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
        (∑ i : Fin N, ∑ j : Fin N,
          ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖) +
      (N : ℝ)⁻¹ * (2 * δx * L) *
        ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖) ∂μ

@[simp]
theorem multiWorkerM_zero {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δx : ℝ)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δg : ℝ)
    (xInit : EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    multiWorkerM μ s f L Q_x δx Q_g δg xInit g 0 = 0 := by rfl

theorem multiWorkerM_of_ge_one {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δx : ℝ)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δg : ℝ)
    (xInit : EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    multiWorkerM μ s f L Q_x δx Q_g δg xInit g t =
      ∫ ω, ((N : ℝ)⁻¹ *
          (∑ i : Fin N,
            ⟪gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t),
              adamDelta s (g i · ω) t⟫_ℝ) +
        ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
          (∑ i : Fin N, ∑ j : Fin N,
            ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) +
        ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
          (∑ i : Fin N, ∑ j : Fin N,
            ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖) +
        (N : ℝ)⁻¹ * (2 * δx * L) *
          ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖) ∂μ := by
  have hne : t ≠ 0 := by omega
  simp [multiWorkerM, hne]

/-! ### Shared Measurability, Integrability, and Schedule-Polymorphic Helpers -/

theorem mwContractiveLeOne {d : ℕ} [NeZero d]
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hQ : IsContractiveQuantizer Q δ) : δ ≤ 1 := by
  let i0 : Fin d := ⟨0, NeZero.pos d⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i0) h; simp at hi⟩
  exact hQ.le_one

theorem mwNonnegOfAeNormLe {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [SeminormedAddCommGroup E] {u : Ω → E} {D : ℝ}
    (h : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ D) : 0 ≤ D := by
  obtain ⟨ω, hω⟩ := h.exists
  exact (norm_nonneg _).trans hω

theorem mwIntegrableInnerOfBdd {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_sm : StronglyMeasurable u) (hv_sm : StronglyMeasurable v)
    {Bu Bv : ℝ} (hu_bd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Bu) (hv_bd : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ Bv) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
  have hsm := (Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd).comp_stronglyMeasurable
    (hu_sm.prodMk hv_sm)
  refine Integrable.of_bound hsm.aestronglyMeasurable (max Bu 0 * max Bv 0) ?_
  filter_upwards [hu_bd, hv_bd] with ω hu hv
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hu.trans (le_max_left _ _)) (hv.trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))

theorem mwIntegrableNormMulOfBdd {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_sm : StronglyMeasurable u) (hv_sm : StronglyMeasurable v)
    {Bu Bv : ℝ} (hu_bd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Bu) (hv_bd : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ Bv) :
    Integrable (fun ω ↦ ‖u ω‖ * ‖v ω‖) μ := by
  refine Integrable.of_bound (hu_sm.norm.mul hv_sm.norm).aestronglyMeasurable
    (max Bu 0 * max Bv 0) ?_
  filter_upwards [hu_bd, hv_bd] with ω hu hv
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (hu.trans (le_max_left _ _)) (hv.trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

theorem mwIntegrableNormSqOfBdd {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_sm : StronglyMeasurable u) {Bu : ℝ} (hu_bd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Bu) :
    Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := by
  refine Integrable.of_bound (hu_sm.norm.pow 2).aestronglyMeasurable (max Bu 0 ^ 2) ?_
  filter_upwards [hu_bd] with ω hu
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu.trans (le_max_left _ _)) 2

private theorem integral_add4 {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {f1 f2 f3 f4 : Ω → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) :
    ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω) ∂μ =
      ∫ ω, f1 ω ∂μ + ∫ ω, f2 ω ∂μ + ∫ ω, f3 ω ∂μ + ∫ ω, f4 ω ∂μ := by
  have h12 : Integrable (fun ω ↦ f1 ω + f2 ω) μ := h1.add h2
  have h123 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) μ := h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]

theorem mwSumMIccLeOfRec {cfg : AdamSchedule} (s : StepSchedule cfg)
    (M N_seq R_seq : ℕ → ℝ) (hM0 : M 0 = 0) (T : ℕ)
    (hN_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ N_seq t)
    (hR_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ R_seq t)
    (hrec : ∀ t ∈ Finset.Icc 1 T, M t ≤ stepRatio s t * M (t - 1) + N_seq t - R_seq t) :
    ∑ t ∈ Finset.Icc 1 T, M t ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        (∑ t ∈ Finset.Icc 1 T, N_seq t) -
      ∑ t ∈ Finset.Icc 1 T, R_seq t := by
  let M' : ℕ → ℝ := Nat.rec 0 fun n prev ↦
    if n + 1 ≤ T then M (n + 1) else stepRatio s (n + 1) * prev
  let N' : ℕ → ℝ := fun t ↦ if t ∈ Finset.Icc 1 T then N_seq t else 0
  let R' : ℕ → ℝ := fun t ↦ if t ∈ Finset.Icc 1 T then R_seq t else 0
  have hM'_eq : ∀ t ≤ T, M' t = M t := by
    intro t ht
    cases t with
    | zero => exact hM0.symm
    | succ n =>
      change (if n + 1 ≤ T then M (n + 1) else stepRatio s (n + 1) * M' n) = M (n + 1)
      exact ite_eq_left ht
  have hrec' : ∀ t ≥ 1, M' t ≤ stepRatio s t * M' (t - 1) + N' t - R' t := by
    intro t ht1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    by_cases hn : n + 1 ≤ T
    · have hmem : n + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨ht1, hn⟩
      have hN' : N' (n + 1) = N_seq (n + 1) := ite_eq_left hmem
      have hR' : R' (n + 1) = R_seq (n + 1) := ite_eq_left hmem
      rw [Nat.add_sub_cancel, hM'_eq (n + 1) hn, hM'_eq n (by omega), hN', hR']
      exact hrec (n + 1) hmem
    · have hnmem : n + 1 ∉ Finset.Icc 1 T := fun h ↦ hn (Finset.mem_Icc.mp h).2
      have hM'_neg : M' (n + 1) = stepRatio s (n + 1) * M' n := ite_eq_right hn
      have hN' : N' (n + 1) = 0 := ite_eq_right hnmem
      have hR' : R' (n + 1) = 0 := ite_eq_right hnmem
      rw [Nat.add_sub_cancel, hM'_neg, hN', hR']
      linarith
  have hsum := sum_M_le_of_rec s M' N' R' rfl
    (fun t _ ↦ by dsimp only [N']; split_ifs with h; exacts [hN_nn t h, le_rfl])
    (fun t _ ↦ by dsimp only [R']; split_ifs with h; exacts [hR_nn t h, le_rfl]) hrec' T
  have hM_sum : ∑ t ∈ Finset.Icc 1 T, M' t = ∑ t ∈ Finset.Icc 1 T, M t :=
    Finset.sum_congr rfl fun t ht ↦ hM'_eq t (Finset.mem_Icc.mp ht).2
  have hN_sum : ∑ t ∈ Finset.Icc 1 T, N' t = ∑ t ∈ Finset.Icc 1 T, N_seq t :=
    Finset.sum_congr rfl fun t ht ↦ ite_eq_left ht
  have hR_sum : ∑ t ∈ Finset.Icc 1 T, R' t = ∑ t ∈ Finset.Icc 1 T, R_seq t :=
    Finset.sum_congr rfl fun t ht ↦ ite_eq_left ht
  rwa [hM_sum, hN_sum, hR_sum] at hsum

section ScheduleHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  (ℱ : Filtration ℕ m0) {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
  {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
  {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg G : ℝ}
  (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d))

theorem mwSmGradBw (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hQx_m : Measurable Q_x) (hQg_m : Measurable Q_g) {T : ℕ}
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    StronglyMeasurable[ℱ (t - 1)]
      (fun ω ↦ gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T + 1 := by have := (Finset.mem_Icc.mp ht).2; omega
  have hx_sm := stronglyMeasurable_multiServerIterate ℱ s hQg_m xInit g hg_meas htT
  have hqx_sm := (hQx_m.comp hx_sm.measurable).stronglyMeasurable
  have hfn : (fun ω ↦ gradient f (Q_x (multiServerIterate s Q_g xInit (g · · ω) t))) =
      fun ω ↦ gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t) :=
    funext fun ω ↦ congrArg (gradient f)
      (multiBroadcastWeight_of_ge_one s Q_x Q_g xInit (g · · ω) ht1).symm
  exact hfn ▸ hf.continuous_grad.comp_stronglyMeasurable hqx_sm

omit [IsProbabilityMeasure μ] in
theorem mwAeBddGradBw (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hQx : IsAdditiveQuantizer Q_x δx) (hQg : IsContractiveQuantizer Q_g δg)
    (hG : 0 ≤ G) {T : ℕ}
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂μ,
      ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)‖ ≤ B := by
  have htT : t ≤ T + 1 := by have := (Finset.mem_Icc.mp ht).2; omega
  obtain ⟨Bx, hBx0, hxB⟩ := ae_bdd_multiServerIterate s hQg xInit g hG hg_bdd t htT
  have hL0 := hf.nonneg
  have hδ0 := hQx.nonneg
  refine ⟨‖gradient f 0‖ + L * (Bx + δx), by positivity, ?_⟩
  filter_upwards [hxB] with ω hxω
  rw [multiBroadcastWeight_of_ge_one s Q_x Q_g xInit (g · · ω) (Finset.mem_Icc.mp ht).1]
  have hqx : ‖Q_x (multiServerIterate s Q_g xInit (g · · ω) t)‖ ≤ Bx + δx :=
    (hQx.norm_apply_le _).trans (add_le_add hxω le_rfl)
  exact (norm_gradient_le hf _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hqx hL0))

omit [IsProbabilityMeasure μ] in
theorem mwAeBddDelta (hG : 0 ≤ G) {T : ℕ}
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    (i : Fin N) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∀ᵐ ω ∂μ, ‖adamDelta s (g i · ω) t‖ ≤ G * s.alphaSeq t / Real.sqrt cfg.ε := by
  filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr (hg_bdd i)] with ω hω
  exact norm_adamDelta_le s (g i · ω) hG hω ht

theorem mwIntegrableDeltaSq (hG : 0 ≤ G) {T : ℕ}
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    (i : Fin N) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    Integrable (fun ω ↦ ‖adamDelta s (g i · ω) t‖ ^ 2) μ :=
  mwIntegrableNormSqOfBdd
    ((stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i) (Finset.mem_Icc.mp ht).2).mono (ℱ.le t))
    (mwAeBddDelta s g hG hg_bdd i ht)

private theorem integrable_delta_norm (hG : 0 ≤ G) {T : ℕ}
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    (i : Fin N) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    Integrable (fun ω ↦ ‖adamDelta s (g i · ω) t‖) μ := by
  have hsm := (stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i)
    (Finset.mem_Icc.mp ht).2).mono (ℱ.le t)
  refine Integrable.of_bound hsm.norm.aestronglyMeasurable
    (G * s.alphaSeq t / Real.sqrt cfg.ε) ?_
  filter_upwards [mwAeBddDelta s g hG hg_bdd i ht] with ω hω
  rwa [Real.norm_of_nonneg (norm_nonneg _)]

theorem mwIntegrableErrMulDelta (hQg : IsContractiveQuantizer Q_g δg)
    (hQg_m : Measurable Q_g) (hG : 0 ≤ G) {T : ℕ}
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    (i j : Fin N) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    Integrable (fun ω ↦
      ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) μ := by
  have htT : t ≤ T + 1 := by have := (Finset.mem_Icc.mp ht).2; omega
  obtain ⟨Be, _, he_bd, _⟩ := ae_bdd_singleAdam s hQg 0 (g i) hG (hg_bdd i) t htT
  have he_sm := (stronglyMeasurable_singleAdamError ℱ s hQg_m (g i) (hg_meas i) htT).mono
    (ℱ.le (t - 1))
  have hΔ_sm := (stronglyMeasurable_adamDelta ℱ s (g j) (hg_meas j)
    (Finset.mem_Icc.mp ht).2).mono (ℱ.le t)
  exact mwIntegrableNormMulOfBdd he_sm hΔ_sm he_bd (mwAeBddDelta s g hG hg_bdd j ht)

private theorem integrable_multiWorkerM_parts (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (hG : 0 ≤ G) {T : ℕ}
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        ⟪gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t),
          adamDelta s (g i · ω) t⟫_ℝ) μ ∧
      Integrable (fun ω ↦ ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
        ∑ i : Fin N, ∑ j : Fin N,
          ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) μ ∧
      Integrable (fun ω ↦ ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
        ∑ i : Fin N, ∑ j : Fin N,
          ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖) μ ∧
      Integrable (fun ω ↦ (N : ℝ)⁻¹ * (2 * δx * L) *
        ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖) μ := by
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have hz_sm := (mwSmGradBw ℱ s xInit g hf hQx_m hQg_m hg_meas ht).mono (ℱ.le (t - 1))
  obtain ⟨_, _, hz_bd⟩ := mwAeBddGradBw s xInit g hf hQx hQg hG hg_bdd ht
  have hΔ_sm : ∀ i : Fin N, StronglyMeasurable (fun ω ↦ adamDelta s (g i · ω) t) :=
    fun i ↦ (stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i) htT).mono (ℱ.le t)
  refine ⟨(integrable_finsetSum Finset.univ fun i _ ↦
      mwIntegrableInnerOfBdd hz_sm (hΔ_sm i) hz_bd (mwAeBddDelta s g hG hg_bdd i ht)).const_mul _,
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      mwIntegrableNormMulOfBdd (hΔ_sm i) (hΔ_sm j)
        (mwAeBddDelta s g hG hg_bdd i ht) (mwAeBddDelta s g hG hg_bdd j ht)).const_mul _,
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
      ).const_mul _,
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_delta_norm ℱ s g hG hg_meas hg_bdd i ht).const_mul _⟩
  simpa only [mul_comm] using mwIntegrableErrMulDelta ℱ s g hQg hQg_m hG hg_meas hg_bdd j i ht

private theorem prev_inner_le_multiWorkerM [NeZero d] (hN : 0 < N)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (hG : 0 ≤ G) {T : ℕ}
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    {m : ℕ} (hm1 : 1 ≤ m) (hm1T : m + 1 ≤ T) :
    (N : ℝ)⁻¹ * (∑ i : Fin N, ∫ ω,
        ⟪gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) (m + 1)),
          adamDelta s (g i · ω) m⟫_ℝ ∂μ) ≤
      multiWorkerM μ s f L Q_x δx Q_g δg xInit g m := by
  have hm_mem : m ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
  have hm1_mem : m + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, hm1T⟩
  have hδg1 : δg ≤ 1 := mwContractiveLeOne hQg
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hz1_sm := (mwSmGradBw ℱ s xInit g hf hQx_m hQg_m hg_meas hm1_mem).mono (ℱ.le m)
  obtain ⟨_, _, hz1_bd⟩ := mwAeBddGradBw s xInit g hf hQx hQg hG hg_bdd hm1_mem
  have hint_lhs_i : ∀ i : Fin N, Integrable (fun ω ↦
      ⟪gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) (m + 1)),
        adamDelta s (g i · ω) m⟫_ℝ) μ := fun i ↦
    mwIntegrableInnerOfBdd hz1_sm
      ((stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i) (by omega)).mono (ℱ.le m))
      hz1_bd (mwAeBddDelta s g hG hg_bdd i hm_mem)
  obtain ⟨hM1, hM2, hM3, hM4⟩ :=
    integrable_multiWorkerM_parts ℱ s xInit g hf hQx hQx_m hQg hQg_m hG hg_meas hg_bdd hm_mem
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_lhs_i i, ← integral_const_mul,
    multiWorkerM_of_ge_one μ s f L Q_x δx Q_g δg xInit g hm1]
  refine integral_mono ((integrable_finsetSum Finset.univ fun i _ ↦ hint_lhs_i i).const_mul _)
    (((hM1.add hM2).add hM3).add hM4) fun ω ↦ ?_
  set xm := multiServerIterate s Q_g xInit (g · · ω) m
  set xm1 := multiServerIterate s Q_g xInit (g · · ω) (m + 1)
  rw [multiBroadcastWeight_of_ge_one s Q_x Q_g xInit (g · · ω) hm1,
    multiBroadcastWeight_of_ge_one s Q_x Q_g xInit (g · · ω) (by omega)]
  have hstep_norm : ‖xm1 - xm‖ ≤ (N : ℝ)⁻¹ * (2 - δg) *
      ∑ j : Fin N, (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖) := by
    have hdiff : xm1 - xm = -multiServerGathered s Q_g (g · · ω) m := by
      rw [show xm1 = xm - multiServerGathered s Q_g (g · · ω) m from
        multiServerIterate_succ_of_ge_one s Q_g xInit (g · · ω) hm1]; abel
    rw [hdiff, norm_neg, multiServerGathered_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, multiWorkerSent s Q_g (g · · ω) j m‖
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖multiWorkerSent s Q_g (g · · ω) j m‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (2 - δg) *
            (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (inv_nonneg.mpr hNpos.le)
          rw [multiWorkerSent_def]
          exact (hQg.norm_apply_le _).trans (by
            rw [← norm_adamPosStep s (g j · ω) m]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by linarith))
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hqx_diff : ‖Q_x xm1 - Q_x xm‖ ≤ ‖xm1 - xm‖ + 2 * δx := by
    have htri : ‖Q_x xm1 - Q_x xm‖ ≤ ‖xm1 - xm‖ + ‖xm1 - Q_x xm1‖ + ‖xm - Q_x xm‖ := by
      rw [show Q_x xm1 - Q_x xm = (xm1 - xm) - (xm1 - Q_x xm1) + (xm - Q_x xm) by abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith [hQx.norm_sub_le xm1, hQx.norm_sub_le xm]
  have hgrad_diff : ‖gradient f (Q_x xm1) - gradient f (Q_x xm)‖ ≤
      L * ((N : ℝ)⁻¹ * (2 - δg) *
        (∑ j : Fin N, (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖)) +
        2 * δx) :=
    (hf.lipschitz _ _).trans
      (mul_le_mul_of_nonneg_left (hqx_diff.trans (add_le_add hstep_norm le_rfl)) hf.nonneg)
  have hpt_i : ∀ i : Fin N, ⟪gradient f (Q_x xm1), adamDelta s (g i · ω) m⟫_ℝ ≤
      ⟪gradient f (Q_x xm), adamDelta s (g i · ω) m⟫_ℝ +
        L * ((N : ℝ)⁻¹ * (2 - δg) *
          (∑ j : Fin N, (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖)) +
          2 * δx) * ‖adamDelta s (g i · ω) m‖ := fun i ↦ by
    rw [show ⟪gradient f (Q_x xm1), adamDelta s (g i · ω) m⟫_ℝ =
        ⟪gradient f (Q_x xm), adamDelta s (g i · ω) m⟫_ℝ +
          ⟪gradient f (Q_x xm1) - gradient f (Q_x xm), adamDelta s (g i · ω) m⟫_ℝ by
      rw [← inner_add_left, add_sub_cancel]]
    exact add_le_add le_rfl
      ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_diff (norm_nonneg _)))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt_i i)
    (inv_nonneg.mpr hNpos.le)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hprod : (∑ j : Fin N,
        (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖)) *
      (∑ i : Fin N, ‖adamDelta s (g i · ω) m‖) =
      (∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) m‖ * ‖adamDelta s (g j · ω) m‖) +
        ∑ i : Fin N, ∑ j : Fin N,
          ‖adamDelta s (g i · ω) m‖ * ‖singleAdamError s Q_g (g j · ω) m‖ := by
    rw [mul_comm, Finset.sum_mul_sum]; simp only [mul_add, Finset.sum_add_distrib]
  calc (N : ℝ)⁻¹ * ((∑ i : Fin N, ⟪gradient f (Q_x xm), adamDelta s (g i · ω) m⟫_ℝ) +
          L * ((N : ℝ)⁻¹ * (2 - δg) *
            (∑ j : Fin N, (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖)) +
            2 * δx) * ∑ i : Fin N, ‖adamDelta s (g i · ω) m‖)
      = (N : ℝ)⁻¹ * (∑ i : Fin N, ⟪gradient f (Q_x xm), adamDelta s (g i · ω) m⟫_ℝ) +
          ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
            ((∑ j : Fin N, (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖)) *
              (∑ i : Fin N, ‖adamDelta s (g i · ω) m‖)) +
          (N : ℝ)⁻¹ * (2 * δx * L) * ∑ i : Fin N, ‖adamDelta s (g i · ω) m‖ := by ring
    _ = _ := by rw [hprod]; ring

theorem mwSumMultiWorkerMScheduleLe [NeZero d] (hN : 0 < N)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (hG : 0 ≤ G) {T : ℕ}
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    (hg_unbiased : ∀ i, ∀ t ∈ Finset.Icc 1 T,
      μ[g i t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦
        gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) :
    ∑ t ∈ Finset.Icc 1 T, multiWorkerM μ s f L Q_x δx Q_g δg xInit g t ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        ((L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) * (∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) +
          constC2 cfg d G * (∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) +
          (2 * δx * L * G / Real.sqrt cfg.ε) *
            ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t) -
      ((1 - cfg.β) / (2 * N)) *
        ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
            (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ := by
  have hδx0 : 0 ≤ δx := hQx.nonneg
  have hδg1 : δg ≤ 1 := mwContractiveLeOne hQg
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let Q1 : ℕ → ℝ := fun t ↦ ∫ ω, ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
    ∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ ∂μ
  let Q2 : ℕ → ℝ := fun t ↦ ∫ ω, ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
    ∑ i : Fin N, ∑ j : Fin N,
      ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖ ∂μ
  let Q3 : ℕ → ℝ := fun t ↦ ∫ ω, (N : ℝ)⁻¹ * (2 * δx * L) *
    ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖ ∂μ
  let N_seq : ℕ → ℝ := fun t ↦ Q1 t + Q2 t + Q3 t + constC2 cfg d G * (1 - s.thetaSeq t)
  let R_seq : ℕ → ℝ := fun t ↦ ((1 - cfg.β) / (2 * N)) * ∑ i : Fin N,
    ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
      (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ
  have hN_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ N_seq t := by
    intro t ht
    have hL0 := hf.nonneg; have : 0 ≤ 2 - δg := by linarith
    exact add_nonneg (add_nonneg (add_nonneg
      (integral_nonneg fun _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
      (integral_nonneg fun _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)))
      (integral_nonneg fun _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
      (mul_nonneg (constC2_nonneg cfg d hG) (s.one_sub_thetaSeq_pos (Finset.mem_Icc.mp ht).1).le)
  have hR_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ R_seq t := fun t ht ↦
    mul_nonneg (div_nonneg (sub_pos.mpr cfg.β_lt_one).le (by positivity))
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦
        weightedSqNorm_nonneg (condEtaHat_nonneg μ ℱ s (g i) (Finset.mem_Icc.mp ht).1 ω) _)
  have hrec : ∀ t ∈ Finset.Icc 1 T,
      multiWorkerM μ s f L Q_x δx Q_g δg xInit g t ≤
        stepRatio s t * multiWorkerM μ s f L Q_x δx Q_g δg xInit g (t - 1) +
          N_seq t - R_seq t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    let z : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)
    have hz_sm_f := mwSmGradBw ℱ s xInit g hf hQx_m hQg_m hg_meas ht
    obtain ⟨_, _, hz_bd⟩ := mwAeBddGradBw s xInit g hf hQx hQg hG hg_bdd ht
    obtain ⟨hM1, hM2, hM3, hM4⟩ :=
      integrable_multiWorkerM_parts ℱ s xInit g hf hQx hQx_m hQg hQg_m hG hg_meas hg_bdd ht
    have hM_split : multiWorkerM μ s f L Q_x δx Q_g δg xInit g t =
        (∫ ω, (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪z ω, adamDelta s (g i · ω) t⟫_ℝ ∂μ) +
          Q1 t + Q2 t + Q3 t := by
      rw [multiWorkerM_of_ge_one μ s f L Q_x δx Q_g δg xInit g ht1,
        integral_add4 hM1 hM2 hM3 hM4]
    have hint_I_i : ∀ i : Fin N, Integrable (fun ω ↦ ⟪z ω, adamDelta s (g i · ω) t⟫_ℝ) μ :=
      fun i ↦ mwIntegrableInnerOfBdd (hz_sm_f.mono (ℱ.le (t - 1)))
        ((stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i) htT).mono (ℱ.le t))
        hz_bd (mwAeBddDelta s g hG hg_bdd i ht)
    have hint_prev_i : ∀ i : Fin N,
        Integrable (fun ω ↦ ⟪z ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ) μ := by
      intro i
      rcases eq_or_lt_of_le ht1 with rfl | hgt
      · simp
      · exact mwIntegrableInnerOfBdd (hz_sm_f.mono (ℱ.le (t - 1)))
          ((stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i) (t := t - 1) (by omega)).mono
            (ℱ.le (t - 1)))
          hz_bd (mwAeBddDelta s g hG hg_bdd i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hI_decomp : ∫ ω, (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪z ω, adamDelta s (g i · ω) t⟫_ℝ ∂μ =
        stepRatio s t * ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ∫ ω, ⟪z ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ) +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω,
            ⟪z ω, adamDelta s (g i · ω) t -
              stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_I_i i]
      have hterm : ∀ i : Fin N, ∫ ω, ⟪z ω, adamDelta s (g i · ω) t⟫_ℝ ∂μ =
          stepRatio s t * (∫ ω, ⟪z ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ) +
            ∫ ω, ⟪z ω, adamDelta s (g i · ω) t -
              stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ := by
        intro i
        have hdiff_int : Integrable (fun ω ↦ ⟪z ω, adamDelta s (g i · ω) t -
            stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ) μ := by
          have heq : (fun ω ↦ ⟪z ω, adamDelta s (g i · ω) t -
              stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ) =
              fun ω ↦ ⟪z ω, adamDelta s (g i · ω) t⟫_ℝ -
                stepRatio s t * ⟪z ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ := by
            ext ω; rw [inner_sub_right, real_inner_smul_right]
          exact heq ▸ (hint_I_i i).sub ((hint_prev_i i).const_mul _)
        have hsplit : (fun ω ↦ ⟪z ω, adamDelta s (g i · ω) t⟫_ℝ) =
            fun ω ↦ stepRatio s t * ⟪z ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ +
              ⟪z ω, adamDelta s (g i · ω) t -
                stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ := by
          ext ω; rw [inner_sub_right, real_inner_smul_right]; ring
        rw [hsplit, integral_add ((hint_prev_i i).const_mul _) hdiff_int, integral_const_mul]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hdiff_bd : (N : ℝ)⁻¹ * (∑ i : Fin N, ∫ ω,
          ⟪z ω, adamDelta s (g i · ω) t -
            stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ) ≤
        constC2 cfg d G * (1 - s.thetaSeq t) - R_seq t := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        expected_inner_adamDelta_diff_le ℱ s (g i) (hg_meas i) hG (hg_bdd i) ht
          hz_sm_f (hg_unbiased i t ht)) (inv_nonneg.mpr hNpos.le)).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [R_seq, z]; field_simp [hNpos.ne']; ring
    have hprev_bd : stepRatio s t * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ∫ ω, ⟪z ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ) ≤
        stepRatio s t * multiWorkerM μ s f L Q_x δx Q_g δg xInit g (t - 1) := by
      rcases eq_or_lt_of_le ht1 with rfl | hgt
      · simp [stepRatio_def]
      · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_left
          (prev_inner_le_multiWorkerM ℱ s xInit g hN hf hQx hQx_m hQg hQg_m hG
            hg_meas hg_bdd (by omega) htT) (stepRatio_nonneg s (m + 1))
    rw [hM_split, hI_decomp]; dsimp only [N_seq]; linarith
  have hunroll := mwSumMIccLeOfRec s
    (multiWorkerM μ s f L Q_x δx Q_g δg xInit g) N_seq R_seq
    (multiWorkerM_zero μ s f L Q_x δx Q_g δg xInit g) T hN_nn hR_nn hrec
  have hR_sum_eq : ∑ t ∈ Finset.Icc 1 T, R_seq t =
      ((1 - cfg.β) / (2 * N)) * ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
          (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ := by
    dsimp only [R_seq]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hN_sum_le : ∑ t ∈ Finset.Icc 1 T, N_seq t ≤
      (L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) * (∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) +
        constC2 cfg d G * (∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) +
        (2 * δx * L * G / Real.sqrt cfg.ε) * ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t := by
    have hsplitN : ∑ t ∈ Finset.Icc 1 T, N_seq t =
        (∑ t ∈ Finset.Icc 1 T, Q1 t + ∑ t ∈ Finset.Icc 1 T, Q2 t) +
          constC2 cfg d G * (∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) +
          ∑ t ∈ Finset.Icc 1 T, Q3 t := by
      simp only [N_seq, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hsplitN]
    have hQ1_le : ∑ t ∈ Finset.Icc 1 T, Q1 t ≤ L * (2 - δg) * (N : ℝ)⁻¹ *
        ∑ i : Fin N, ∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := by
      have hpt : ∀ t ∈ Finset.Icc 1 T, Q1 t ≤ L * (2 - δg) * (N : ℝ)⁻¹ *
          ∑ i : Fin N, ∫ ω, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := by
        intro t ht
        obtain ⟨_, hM2, _, _⟩ := integrable_multiWorkerM_parts ℱ s xInit g hf hQx hQx_m
          hQg hQg_m hG hg_meas hg_bdd ht
        have hintR := (integrable_finsetSum Finset.univ fun i _ ↦
          mwIntegrableDeltaSq ℱ s g hG hg_meas hg_bdd i ht).const_mul (L * (2 - δg) * (N : ℝ)⁻¹)
        refine (integral_mono hM2 hintR fun ω ↦ ?_).trans ?_
        · have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
            (f := fun i ↦ ‖adamDelta s (g i · ω) t‖)
          rw [Finset.card_univ, Fintype.card_fin, sq, Finset.sum_mul_sum] at hcs
          have hc : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) :=
            mul_nonneg (mul_nonneg (by positivity) hf.nonneg) (by linarith)
          exact (mul_le_mul_of_nonneg_left hcs hc).trans_eq (by field_simp [hNpos.ne'])
        · rw [integral_const_mul,
            integral_finsetSum Finset.univ fun i _ ↦
              mwIntegrableDeltaSq ℱ s g hG hg_meas hg_bdd i ht]
      calc ∑ t ∈ Finset.Icc 1 T, Q1 t
          ≤ ∑ t ∈ Finset.Icc 1 T, L * (2 - δg) * (N : ℝ)⁻¹ *
              ∑ i : Fin N, ∫ ω, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := Finset.sum_le_sum hpt
        _ = _ := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum (Finset.Icc 1 T) fun t ht ↦
              mwIntegrableDeltaSq ℱ s g hG hg_meas hg_bdd i ht]
    have hQ2_le : ∑ t ∈ Finset.Icc 1 T, Q2 t ≤ L * (2 - δg) * ((1 - δg) / (δg * N)) *
        ∑ i : Fin N, ∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := by
      have hint_t : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ∑ i : Fin N, ∑ j : Fin N,
          ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) μ :=
        fun t ht ↦ integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            mwIntegrableErrMulDelta ℱ s g hQg hQg_m hG hg_meas hg_bdd i j ht
      have hQ2_eq : ∑ t ∈ Finset.Icc 1 T, Q2 t = L * (2 - δg) *
          ∫ ω, ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, ∑ j : Fin N,
            ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ ∂μ := by
        have hsw : ∀ t : ℕ, Q2 t = L * (2 - δg) * ((N : ℝ) ^ 2)⁻¹ *
            ∫ ω, ∑ i : Fin N, ∑ j : Fin N,
              ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ ∂μ := fun t ↦ by
          dsimp only [Q2]
          have hc : ∀ ω : Ω, (∑ i : Fin N, ∑ j : Fin N,
              ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖) =
              ∑ i : Fin N, ∑ j : Fin N,
                ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ := fun ω ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          simp_rw [hc]; rw [integral_const_mul]; ring
        simp_rw [hsw]
        rw [← Finset.mul_sum, integral_const_mul, integral_finsetSum (Finset.Icc 1 T) hint_t]; ring
      have herr := expected_multi_singleAdamError_cross_le ℱ hN s hQg hQg_m g hG T hg_meas hg_bdd
      rw [hQ2_eq]
      have h2mδg : 0 ≤ 2 - δg := by linarith
      exact (mul_le_mul_of_nonneg_left herr (mul_nonneg hf.nonneg h2mδg)).trans_eq (by ring)
    have hQ12_le : ∑ t ∈ Finset.Icc 1 T, Q1 t + ∑ t ∈ Finset.Icc 1 T, Q2 t ≤
        (L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 := by
      have hw : ∀ i : Fin N, ∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ ≤
          (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 := by
        intro i
        have hae : (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2) ≤ᵐ[μ]
            fun _ ↦ (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 := by
          filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr (hg_bdd i)] with ω hω
          exact (Finset.sum_le_sum fun t ht ↦ norm_adamDelta_sq_le s (g i · ω) hG hω ht).trans_eq
            (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        exact (integral_mono_ae (integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦
          mwIntegrableDeltaSq ℱ s g hG hg_meas hg_bdd i ht) (integrable_const _) hae).trans_eq
          (by simp)
      have hcomb : L * (2 - δg) * (N : ℝ)⁻¹ + L * (2 - δg) * ((1 - δg) / (δg * N)) =
          L * (2 - δg) / (δg * N) := by field_simp [hQg.pos.ne', hNpos.ne']; ring
      have hc_nn : 0 ≤ L * (2 - δg) / (δg * N) :=
        div_nonneg (mul_nonneg hf.nonneg (by linarith)) (mul_pos hQg.pos hNpos).le
      calc ∑ t ∈ Finset.Icc 1 T, Q1 t + ∑ t ∈ Finset.Icc 1 T, Q2 t
          ≤ (L * (2 - δg) / (δg * N)) *
              ∑ i : Fin N, ∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := by
            rw [← hcomb]; linarith [hQ1_le, hQ2_le]
        _ ≤ (L * (2 - δg) / (δg * N)) *
              ∑ _i : Fin N, (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hw i) hc_nn
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [cfg.ε_pos.ne', hQg.pos.ne', hNpos.ne']
    have hQ3_le : ∑ t ∈ Finset.Icc 1 T, Q3 t ≤
        (2 * δx * L * G / Real.sqrt cfg.ε) * ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t := by
      have hpt : ∀ t ∈ Finset.Icc 1 T,
          Q3 t ≤ (2 * δx * L * G / Real.sqrt cfg.ε) * s.alphaSeq t := by
        intro t ht
        obtain ⟨_, _, _, hM4⟩ := integrable_multiWorkerM_parts ℱ s xInit g hf hQx hQx_m
          hQg hQg_m hG hg_meas hg_bdd ht
        have hae : (fun ω ↦ (N : ℝ)⁻¹ * (2 * δx * L) *
            ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖) ≤ᵐ[μ]
            fun _ ↦ (2 * δx * L * G / Real.sqrt cfg.ε) * s.alphaSeq t := by
          filter_upwards [ae_all_iff.mpr fun i ↦ mwAeBddDelta s g hG hg_bdd i ht] with ω hω
          have hs : ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖ ≤
              (N : ℝ) * (G * s.alphaSeq t / Real.sqrt cfg.ε) :=
            (Finset.sum_le_sum fun i _ ↦ hω i).trans_eq (by simp [Finset.sum_const])
          have hc : 0 ≤ (N : ℝ)⁻¹ * (2 * δx * L) := by
            have := hf.nonneg; positivity
          exact (mul_le_mul_of_nonneg_left hs hc).trans_eq
            (by field_simp [hNpos.ne', (Real.sqrt_pos.mpr cfg.ε_pos).ne'])
        exact (integral_mono_ae hM4 (integrable_const _) hae).trans_eq (by simp)
      exact (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
    linarith [hQ12_le, hQ3_le]
  have hfac_nn : 0 ≤ 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) :=
    div_nonneg zero_le_one
      (mul_pos (Real.sqrt_pos.mpr cfg.constC1_pos) cfg.one_sub_sqrt_gamma_pos).le
  rw [hR_sum_eq] at hunroll
  exact hunroll.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hN_sum_le hfac_nn) _)

theorem mwIntegrableApplyVirtualIterate (hN : 0 < N)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (hG : 0 ≤ G) {T : ℕ}
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    {t : ℕ} (ht : t ≤ T + 1) :
    Integrable (fun ω ↦ f (multiVirtualIterate s Q_g xInit (g · · ω) t)) μ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx_sm := (stronglyMeasurable_multiServerIterate ℱ s hQg_m xInit g hg_meas ht).mono
    (ℱ.le (t - 1))
  have he_sum_sm :
      StronglyMeasurable (fun ω ↦ ∑ i : Fin N, singleAdamError s Q_g (g i · ω) t) := by
    have h1 := Finset.univ.stronglyMeasurable_sum fun i _ ↦
      (stronglyMeasurable_singleAdamError ℱ s hQg_m (g i) (hg_meas i) ht).mono (ℱ.le (t - 1))
    have hfn : (∑ i ∈ (Finset.univ : Finset (Fin N)),
        fun ω ↦ singleAdamError s Q_g (g i · ω) t) =
        fun ω ↦ ∑ i : Fin N, singleAdamError s Q_g (g i · ω) t := by ext ω; simp
    exact hfn ▸ h1
  have hv_sm : StronglyMeasurable (fun ω ↦ multiVirtualIterate s Q_g xInit (g · · ω) t) := by
    have h1 := hx_sm.sub (he_sum_sm.const_smul (N : ℝ)⁻¹)
    have hfn : ((fun ω ↦ multiServerIterate s Q_g xInit (g · · ω) t) -
        (N : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin N, singleAdamError s Q_g (g i · ω) t) =
        fun ω ↦ multiVirtualIterate s Q_g xInit (g · · ω) t :=
      funext fun ω ↦ (multiVirtualIterate_def s Q_g xInit (g · · ω) t).symm
    exact hfn ▸ h1
  obtain ⟨Bx, _, hxB⟩ := ae_bdd_multiServerIterate s hQg xInit g hG hg_bdd t ht
  have hwe : ∀ i : Fin N, ∃ Be : ℝ, 0 ≤ Be ∧
      ∀ᵐ ω ∂μ, ‖singleAdamError s Q_g (g i · ω) t‖ ≤ Be := fun i ↦ by
    obtain ⟨Be, hBe0, heB, _⟩ := ae_bdd_singleAdam s hQg xInit (g i) hG (hg_bdd i) t ht
    exact ⟨Be, hBe0, heB⟩
  choose Be _ hBe using hwe
  let Bv := Bx + (N : ℝ)⁻¹ * ∑ i : Fin N, Be i
  have hv_bd : ∀ᵐ ω ∂μ, ‖multiVirtualIterate s Q_g xInit (g · · ω) t‖ ≤ Bv := by
    filter_upwards [hxB, ae_all_iff.mpr hBe] with ω hxω heω
    rw [multiVirtualIterate_def]
    refine (norm_sub_le _ _).trans (add_le_add hxω ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ heω i))
      (inv_nonneg.mpr hNpos.le)
  refine Integrable.of_bound (hf.continuous.comp_stronglyMeasurable hv_sm).aestronglyMeasurable
    (|f 0| + ‖gradient f 0‖ * Bv + L / 2 * Bv ^ 2) ?_
  filter_upwards [hv_bd] with ω hvω
  rw [Real.norm_eq_abs]
  linarith [abs_apply_le_of_hasLipschitzGrad hf (multiVirtualIterate s Q_g xInit (g · · ω) t),
    mul_le_mul_of_nonneg_left hvω (norm_nonneg (gradient f 0)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvω 2)
      (div_nonneg hf.nonneg zero_le_two)]

theorem mwExpectedMultiVirtualIterateLe [NeZero d] (hN : 0 < N)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (hG : 0 ≤ G) {T : ℕ}
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G) :
    Integrable (fun ω ↦ f (multiVirtualIterate s Q_g xInit (g · · ω) (T + 1))) μ ∧
      ∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) (T + 1)) ∂μ ≤
        f xInit + ∑ t ∈ Finset.Icc 1 T, multiWorkerM μ s f L Q_x δx Q_g δg xInit g t := by
  have hδx0 : 0 ≤ δx := hQx.nonneg
  have hδg1 : δg ≤ 1 := mwContractiveLeOne hQg
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hint_fv : ∀ t ≤ T + 1,
      Integrable (fun ω ↦ f (multiVirtualIterate s Q_g xInit (g · · ω) t)) μ :=
    fun _ ht ↦ mwIntegrableApplyVirtualIterate ℱ s xInit g hN hf hQg hQg_m hG hg_meas hg_bdd ht
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) (t + 1)) ∂μ ≤
        ∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) t) ∂μ +
          multiWorkerM μ s f L Q_x δx Q_g δg xInit g t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨hM1, hM2, hM3, hM4⟩ :=
      integrable_multiWorkerM_parts ℱ s xInit g hf hQx hQx_m hQg hQg_m hG hg_meas hg_bdd ht
    let mFun : Ω → ℝ := fun ω ↦
      (N : ℝ)⁻¹ * (∑ i : Fin N,
          ⟪gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t),
            adamDelta s (g i · ω) t⟫_ℝ) +
        ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
          (∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) +
        ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
          (∑ i : Fin N, ∑ j : Fin N,
            ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖) +
        (N : ℝ)⁻¹ * (2 * δx * L) * ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖
    have hint_M : Integrable mFun μ := ((hM1.add hM2).add hM3).add hM4
    have hfv_t := hint_fv t (by have := (Finset.mem_Icc.mp ht).2; omega)
    have hfv_t1 := hint_fv (t + 1) (by have := (Finset.mem_Icc.mp ht).2; omega)
    have hrhs_add : ∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) t) ∂μ + ∫ ω, mFun ω ∂μ =
        ∫ ω, (f (multiVirtualIterate s Q_g xInit (g · · ω) t) + mFun ω) ∂μ :=
      (integral_add hfv_t hint_M).symm
    rw [multiWorkerM_of_ge_one μ s f L Q_x δx Q_g δg xInit g ht1,
      show (∫ ω, ((N : ℝ)⁻¹ * (∑ i : Fin N,
          ⟪gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t),
            adamDelta s (g i · ω) t⟫_ℝ) +
        ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
          (∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) +
        ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
          (∑ i : Fin N, ∑ j : Fin N,
            ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖) +
        (N : ℝ)⁻¹ * (2 * δx * L) * ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖) ∂μ) =
        ∫ ω, mFun ω ∂μ from rfl,
      hrhs_add]
    refine integral_mono hfv_t1 (hfv_t.add hint_M) fun ω ↦ ?_
    dsimp only [Pi.add_apply, mFun]
    set xt := multiServerIterate s Q_g xInit (g · · ω) t
    set xvt := multiVirtualIterate s Q_g xInit (g · · ω) t
    set dhat := multiAvgDelta s (g · · ω) t
    rw [multiVirtualIterate_succ_of_ge_one s Q_g xInit (g · · ω) ht1,
      multiBroadcastWeight_of_ge_one s Q_x Q_g xInit (g · · ω) ht1]
    have hdhat_norm : ‖dhat‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖ := by
      dsimp only [dhat]
      rw [multiAvgDelta_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    have hinner_split : ⟪gradient f xvt, dhat⟫_ℝ =
        ⟪gradient f (Q_x xt), dhat⟫_ℝ + ⟪gradient f xt - gradient f (Q_x xt), dhat⟫_ℝ +
          ⟪gradient f xvt - gradient f xt, dhat⟫_ℝ := by
      rw [← inner_add_left, ← inner_add_left]; congr 1; abel
    have ht1_eq : ⟪gradient f (Q_x xt), dhat⟫_ℝ =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪gradient f (Q_x xt), adamDelta s (g i · ω) t⟫_ℝ := by
      dsimp only [dhat]
      rw [multiAvgDelta_def, real_inner_smul_right, inner_sum]
    have ht2_le : L / 2 * ‖dhat‖ ^ 2 ≤ ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
        ∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ := by
      have hsq : ‖dhat‖ ^ 2 ≤ ((N : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ :=
        (pow_le_pow_left₀ (norm_nonneg _) hdhat_norm 2).trans_eq (by
          rw [mul_pow, inv_pow, sq (∑ i : Fin N, ‖adamDelta s (g i · ω) t‖), Finset.sum_mul_sum])
      have hL_le : L / 2 ≤ L * (2 - δg) := by nlinarith [hf.nonneg, hδg1]
      have hL_nn : 0 ≤ L * (2 - δg) := mul_nonneg hf.nonneg (by linarith)
      exact (mul_le_mul_of_nonneg_right hL_le (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hsq hL_nn).trans_eq (by ring))
    have ht3_le : ⟪gradient f xt - gradient f (Q_x xt), dhat⟫_ℝ ≤
        (N : ℝ)⁻¹ * (2 * δx * L) * ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖ := by
      have hlip : ‖gradient f xt - gradient f (Q_x xt)‖ ≤ δx * L := by
        calc ‖gradient f xt - gradient f (Q_x xt)‖ ≤ L * ‖xt - Q_x xt‖ := hf.lipschitz _ _
          _ ≤ L * δx := mul_le_mul_of_nonneg_left (hQx.norm_sub_le xt) hf.nonneg
          _ = δx * L := by ring
      have hc_nn : 0 ≤ δx * L := mul_nonneg hδx0 hf.nonneg
      have h2_le : (N : ℝ)⁻¹ * (δx * L) ≤ (N : ℝ)⁻¹ * (2 * δx * L) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hNpos.le)
      exact ((real_inner_le_norm _ _).trans
        (mul_le_mul hlip hdhat_norm (norm_nonneg _) hc_nn)).trans
        (by rw [show (δx * L) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖) =
              ((N : ℝ)⁻¹ * (δx * L)) * ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖ by ring]
            exact mul_le_mul_of_nonneg_right h2_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    have ht4_le : ⟪gradient f xvt - gradient f xt, dhat⟫_ℝ ≤ ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
        ∑ i : Fin N, ∑ j : Fin N,
          ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖ := by
      have hv_norm : ‖xvt - xt‖ ≤
          (N : ℝ)⁻¹ * ∑ j : Fin N, ‖singleAdamError s Q_g (g j · ω) t‖ := by
        rw [show xvt - xt = -((N : ℝ)⁻¹ • ∑ j : Fin N, singleAdamError s Q_g (g j · ω) t) by
          dsimp [xvt, xt]; rw [multiVirtualIterate_def]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      have hlip := (hf.lipschitz xvt xt).trans (mul_le_mul_of_nonneg_left hv_norm hf.nonneg)
      have hprod_nn : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * L *
          ∑ i : Fin N, ∑ j : Fin N,
            ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖ :=
        mul_nonneg (mul_nonneg (by positivity) hf.nonneg)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      calc ⟪gradient f xvt - gradient f xt, dhat⟫_ℝ
          ≤ (L * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖singleAdamError s Q_g (g j · ω) t‖)) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖) :=
            (real_inner_le_norm _ _).trans (mul_le_mul hlip hdhat_norm (norm_nonneg _)
              (mul_nonneg hf.nonneg (mul_nonneg (inv_nonneg.mpr hNpos.le)
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))))
        _ = 1 * (((N : ℝ) ^ 2)⁻¹ * L * ∑ i : Fin N, ∑ j : Fin N,
              ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖) := by
            rw [one_mul, ← Finset.sum_mul_sum]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 - δg) hprod_nn).trans_eq
            (by ring)
    linarith [smooth_add_le hf xvt dhat, hinner_split, ht1_eq, ht2_le, ht3_le, ht4_le]
  refine ⟨hint_fv (T + 1) le_rfl, ?_⟩
  have htele : ∀ n ≤ T,
      ∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) (n + 1)) ∂μ ≤
        f xInit + ∑ t ∈ Finset.Icc 1 n, multiWorkerM μ s f L Q_x δx Q_g δg xInit g t := by
    intro n hn; induction n with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      linarith [ih (by omega), hstep (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hn⟩)]
  exact htele T le_rfl

/-- **Lemma 4.11** (`sample-acmsmall.tex:1156-1164`): concrete uniform-stopping bound
directly on `multiBroadcastWeight`, `condEtaHat`, and `μ.prod (uniformIccMeasure T)`, discharging
the moment-sum bound and slice integrability internally from `‖g i t ω‖ ≤ G`. -/
theorem multiWorker_avg_expected_norm_sq_le (hN : 0 < N)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    {T : ℕ} (hT : 1 ≤ T) (hαT : cfg.α / Real.sqrt T ≤ s.alphaSeq T)
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G) :
    ∫ p, ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤
      Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T * N) *
        ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
            (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ := by
  have hG : 0 ≤ G := mwNonnegOfAeNormLe (hg_bdd ⟨0, hN⟩ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))
  let y : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)
  have hy_sm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t - 1)] (y t) :=
    fun t ht ↦ mwSmGradBw ℱ s xInit g hf hQx_m hQg_m hg_meas ht
  have hintL : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖y t ω‖ ^ 2) μ := fun t ht ↦ by
    obtain ⟨_, _, hy_bd⟩ := mwAeBddGradBw s xInit g hf hQx hQg hG hg_bdd ht
    exact mwIntegrableNormSqOfBdd ((hy_sm t ht).mono (ℱ.le (t - 1))) hy_bd
  have hintR : ∀ i : Fin N, ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (y t ω)) μ :=
    fun i t ht ↦ by
      obtain ⟨_, _, hy_bd⟩ := mwAeBddGradBw s xInit g hf hQx hQg hG hg_bdd ht
      exact integrable_weightedSqNorm_condEtaHat ℱ s (g i) (hg_meas i) ht (hy_sm t ht) hy_bd
  rw [integral_prod_uniformIccMeasure hT (F := fun p ↦ ‖y p.2 p.1‖ ^ 2) hintL]
  exact avg_expected_multi_norm_sq_le hN s T hT hαT
    (fun i t ω ↦ condVh μ ℱ s (g i) t ω) (fun i t ω ↦ condEtaHat μ ℱ s (g i) t ω) y G
    (fun i t ht ↦ Filter.Eventually.of_forall fun ω k ↦
      condVh_nonneg μ ℱ s (g i) (Finset.mem_Icc.mp ht).1 ω k)
    (fun i _ ht ↦ sum_condVh_ae_le ℱ s (g i) (hg_meas i) (hg_bdd i) ht)
    (fun i t _ ω k ↦ condEtaHat_def μ ℱ s (g i) t ω k) hintL hintR

end ScheduleHelpers

/-! ### Lemma 4.12 -/

/-- **Lemma 4.12** (`sample-acmsmall.tex:1166-1232`): upper bound on `∑_{t=1}^T M_t`
for the decaying schedule `α_t = α / √t`, `θ_t = 1 - θ / t` under additive weight quantization
`‖x - Q_x x‖ ≤ δ_x`. -/
theorem sum_multiWorkerM_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d N : ℕ} [NeZero d] (hN : 0 < N)
    (cfg : AdamSchedule) (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    {G : ℝ} (hG : 0 ≤ G)
    (xInit : EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    (hg_unbiased : ∀ i, ∀ t ∈ Finset.Icc 1 T,
      μ[g i t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦
        gradient f (multiBroadcastWeight (cfg.decaySchedule β_seq hβ0 hβ1)
          Q_x Q_g xInit (g · · ω) t)) :
    let s := cfg.decaySchedule β_seq hβ0 hβ1
    ∑ t ∈ Finset.Icc 1 T, multiWorkerM μ s f L Q_x δx Q_g δg xInit g t ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        ((L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) + constC2 cfg d G * cfg.θ) *
            (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
          4 * δx * L * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε) -
      ((1 - cfg.β) / (2 * N)) *
        ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
            (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ := by
  let s := cfg.decaySchedule β_seq hβ0 hβ1
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  have hδx0 : 0 ≤ δx := hQx.nonneg
  have hgen := mwSumMultiWorkerMScheduleLe ℱ s xInit g hN hf hQx hQx_m hQg hQg_m hG
    hg_meas hg_bdd hg_unbiased
  have hα_sq : ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 =
      cfg.α ^ 2 * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    change (cfg.alphaAt t) ^ 2 = cfg.α ^ 2 * ((1 : ℝ) / t)
    rw [AdamSchedule.alphaAt_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; ring
  have hθ_sum : ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) =
      cfg.θ * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    change 1 - cfg.thetaAt t = cfg.θ * ((1 : ℝ) / t)
    rw [cfg.one_sub_thetaAt t]; ring
  have hα_sum : ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t ≤ 2 * cfg.α * Real.sqrt T := by
    have heq : ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t =
        cfg.α * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / Real.sqrt t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      change cfg.alphaAt t = cfg.α * ((1 : ℝ) / Real.sqrt t); rw [AdamSchedule.alphaAt_def]; ring
    exact heq ▸ (mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le T) cfg.α_pos.le).trans_eq (by ring)
  have hfac_nn : 0 ≤ 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) :=
    div_nonneg zero_le_one
      (mul_pos (Real.sqrt_pos.mpr cfg.constC1_pos) cfg.one_sub_sqrt_gamma_pos).le
  have hQ3_nn : 0 ≤ 2 * δx * L * G / Real.sqrt cfg.ε := by
    have := hf.nonneg; positivity
  have hbr_le : (L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) * (∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) +
        constC2 cfg d G * (∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) +
        (2 * δx * L * G / Real.sqrt cfg.ε) * ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t ≤
      (L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) + constC2 cfg d G * cfg.θ) *
          (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
        4 * δx * L * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
    rw [hα_sq, hθ_sum]
    have hmul := mul_le_mul_of_nonneg_left hα_sum hQ3_nn
    linarith [show (L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) *
          (cfg.α ^ 2 * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
        constC2 cfg d G * (cfg.θ * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) =
      (L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) + constC2 cfg d G * cfg.θ) *
        ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t by ring,
      show (2 * δx * L * G / Real.sqrt cfg.ε) * (2 * cfg.α * Real.sqrt T) =
        4 * δx * L * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε by ring]
  exact hgen.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hbr_le hfac_nn) _)

end Papers.arxiv_2004_14180
