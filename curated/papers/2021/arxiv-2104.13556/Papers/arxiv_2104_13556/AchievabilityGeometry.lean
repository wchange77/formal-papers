module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, "Topological Content
   Delivery with Feedback and Random Receiver Cache", arXiv:2104.13556 (v1),
   https://arxiv.org/abs/2104.13556, DOI: https://doi.org/10.1109/JSAIT.2021.3126209. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13556.Converse
public import Papers.arxiv_2104_13556.CodingPrimitives
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Achievability Geometry, Thresholds, and Three-Phase Duration Calculus

Formalizes the algebraic, geometric, threshold, motivating-example, Bernstein-decay,
corner-point-calculus, and Section V.C results of Alireza Vahid, *"Topological Content Delivery
with Feedback and Random Receiver Cache"* (`arXiv:2104.13556v1`), under standard Lean axioms:
- Four-topology outer-bound specialization (Section III.B, Eq. (17), including $\delta = 1$).
- Achievability thresholds `sumCapacityThreshold`, `capacityRegionThreshold`, extreme points
  `maxSumRatePoint`, `cornerPoint1`, `cornerPoint2`, parallel-regime sum-rate optimality, and
  polygon extreme-point sufficiency (`symmOuterBoundRegion_subset_of_convex_downwardClosed`).
- Section V.A XOR multicast recovery (`rx1DecodeMulticast`, `rx2DecodeMulticast`) and motivating
  example ($\delta = 1/5, \epsilon = 2/3$, Eqs. (34)–(37)).
- Section V.B three-phase duration calculus, $\mathcal{O}(m^{2/3})$ margin convergence, Type-I
  Bernstein decay (`typeIErrorBound`), corner-point superposition decodability (Eqs. (42)–(56)),
  and Section V.C violated-condition analysis at $\delta = 1/2, \epsilon = 3/4$ (Eq. (57)).

## Formalization notes

See `Papers/arxiv_2104_13556/README.md` (`## Formalization Notes`) for Section V.A Eq. (37)
(`motivatingExample_displayedEq37_ne_totalMulticastTime`) and Section V.C Eq. (57)
(`violatedExample_displayedEq57_ne_statedTime`).
-/

public section

noncomputable section

open scoped Topology
open Filter Set Real

namespace Papers.arxiv_2104_13556

private lemma one_sub_sq_ne_zero {δ : ℝ} (h1 : δ ≠ 1) (h2 : δ ≠ -1) : 1 - δ ^ 2 ≠ 0 := by
  rw [show 1 - δ ^ 2 = (1 - δ) * (1 + δ) by ring]
  exact mul_ne_zero (sub_ne_zero.2 h1.symm) fun h ↦ h2 (by linarith)

/-! ### Section III.B: Four-Topology Outer-Bound Specialization (Eq. (17)) -/

section FourTopologyOuterBound

/-- Under `fourTopologyPMF` with $\delta \in [0, 1)$, $\beta_i = \frac{\epsilon}{1 + \delta}$
(Eq. (17)). -/
theorem leakageCoeff_fourTopologyPMF (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : Fin 2) :
    leakageCoeff (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε) i = ε / (1 + δ) := by
  have h1 : 1 - δ ≠ 0 := (sub_pos.2 hδ1).ne'
  rw [leakageCoeff_def, linkErasureProb_fourTopologyPMF, txErasureProb_fourTopologyPMF,
    show 1 - δ ^ 2 = (1 + δ) * (1 - δ) by ring, mul_div_mul_right ε (1 + δ) h1]
/-- **Eq. (17)**: For `fourTopologyPMF` with $\delta \in [0, 1)$, $\mathcal{C}^{\mathrm{out}} =
\mathrm{symmOuterBoundRegion}\,\delta\,\epsilon$. -/
theorem outerBoundRegion_fourTopologyPMF (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    outerBoundRegion (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε) = symmOuterBoundRegion δ ε := by
  ext R
  simp only [mem_outerBoundRegion_iff, mem_symmOuterBoundRegion_iff,
    linkErasureProb_fourTopologyPMF, rxErasureProb_fourTopologyPMF,
    leakageCoeff_fourTopologyPMF δ ε hδ0 hδ1]
/-- By Theorem 1 and Eq. (17), the operational capacity region of `fourTopologyPMF` for
$\delta \in [0, 1)$ is contained in `symmOuterBoundRegion δ ε`. -/
theorem capacityRegion_fourTopologyPMF_subset_symmOuterBoundRegion (δ ε : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    capacityRegion (fourTopologyPMF δ hδ0 hδ1.le) (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) ⊆
      symmOuterBoundRegion δ ε := by
  rw [← outerBoundRegion_fourTopologyPMF δ ε hδ0 hδ1]
  exact theorem1_capacityRegion_subset_outerBoundRegion _ _ (fun _ ↦ hε0) (fun _ ↦ hε1)
/-- At $\delta = 1$, `outerBoundRegion` of the four-topology channel collapses to $\{(0, 0)\}$. -/
theorem outerBoundRegion_fourTopologyPMF_one (ε : ℝ) :
    outerBoundRegion (fourTopologyPMF 1 zero_le_one le_rfl) (fun _ ↦ ε) =
      {((0 : ℝ), (0 : ℝ))} := by
  ext ⟨R₁, R₂⟩
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun hR ↦ ?_, by rintro ⟨rfl, rfl⟩; exact zero_mem_outerBoundRegion _ _⟩
  rw [mem_outerBoundRegion_iff] at hR
  have h0 := hR.1 0; have h1 := hR.1 1
  simp only [rateOfPair_zero, rateOfPair_one, linkErasureProb_fourTopologyPMF, sub_self] at h0 h1
  exact ⟨le_antisymm h0.2 h0.1, le_antisymm h1.2 h1.1⟩
/-- At $\delta = 1$, `capacityRegion` of the four-topology channel is $\{(0, 0)\}$. -/
theorem capacityRegion_fourTopologyPMF_one_eq_singleton (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    capacityRegion (fourTopologyPMF 1 zero_le_one le_rfl) (fun _ ↦ ε)
        (fun _ ↦ hε0) (fun _ ↦ hε1) = {((0 : ℝ), (0 : ℝ))} := by
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.2 (zero_mem_capacityRegion _ _ (fun _ ↦ hε0) (fun _ ↦ hε1)))
  rw [← outerBoundRegion_fourTopologyPMF_one ε]
  exact theorem1_capacityRegion_subset_outerBoundRegion _ _ (fun _ ↦ hε0) (fun _ ↦ hε1)
/-- At $\delta = 1$, `capacityRegion` of the four-topology channel equals `outerBoundRegion`. -/
theorem capacityRegion_fourTopologyPMF_one_eq_outerBoundRegion (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    capacityRegion (fourTopologyPMF 1 zero_le_one le_rfl) (fun _ ↦ ε)
        (fun _ ↦ hε0) (fun _ ↦ hε1) =
      outerBoundRegion (fourTopologyPMF 1 zero_le_one le_rfl) (fun _ ↦ ε) :=
  (capacityRegion_fourTopologyPMF_one_eq_singleton ε hε0 hε1).trans
    (outerBoundRegion_fourTopologyPMF_one ε).symm

end FourTopologyOuterBound

/-! ### Section III.B & Section V.B: Achievability Thresholds and Extreme Points -/

section ThresholdsAndExtremePoints

/-- Sum-capacity threshold of Theorem 2 (Eq. (18) / ``). -/
def sumCapacityThreshold (δ : ℝ) : ℝ := 1 / (1 + max (1 - 2 * δ) 0 / (1 + δ))
lemma sumCapacityThreshold_def (δ : ℝ) :
    sumCapacityThreshold δ = 1 / (1 + max (1 - 2 * δ) 0 / (1 + δ)) := by rfl
/-- Full capacity-region threshold of Theorem 2 (Eq. (19) / ``). -/
def capacityRegionThreshold (δ : ℝ) : ℝ := max (sumCapacityThreshold δ) (δ * (1 + δ) / (1 - δ))
lemma capacityRegionThreshold_def (δ : ℝ) :
    capacityRegionThreshold δ = max (sumCapacityThreshold δ) (δ * (1 + δ) / (1 - δ)) := by rfl
theorem sumCapacityThreshold_eq_one_of_half_le (δ : ℝ) (hδ : 1 / 2 ≤ δ) :
    sumCapacityThreshold δ = 1 := by
  rw [sumCapacityThreshold_def, max_eq_right (by linarith)]; ring
theorem sumCapacityThreshold_le_iff_eq_one_of_half_le (δ ε : ℝ) (hδ : 1 / 2 ≤ δ) (hε1 : ε ≤ 1) :
    sumCapacityThreshold δ ≤ ε ↔ ε = 1 := by
  rw [sumCapacityThreshold_eq_one_of_half_le δ hδ]
  exact ⟨fun h ↦ le_antisymm hε1 h, fun h ↦ h.ge⟩
/-- **Eqs. (20), (39)**: For $0 \le \delta \le 1/2$,
`sumCapacityThreshold δ = (1 + δ) / (2 - δ)`. -/
theorem sumCapacityThreshold_eq_of_le_half (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    sumCapacityThreshold δ = (1 + δ) / (2 - δ) := by
  have h1δ : 1 + δ ≠ 0 := by linarith
  rw [sumCapacityThreshold_def, max_eq_left (by linarith)]; field_simp [h1δ]; ring
/-- **Eq. (21)**: $\delta(1 + \delta) \le \epsilon_{\mathrm{sum}}(\delta)$ for
$0 \le \delta \le 1/2$. -/
theorem mul_one_add_le_sumCapacityThreshold (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    δ * (1 + δ) ≤ sumCapacityThreshold δ := by
  rw [sumCapacityThreshold_eq_of_le_half δ hδ0 hδ, le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ 1 + δ by linarith) (sq_nonneg (1 - δ))]
theorem mul_one_add_lt_sumCapacityThreshold (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    δ * (1 + δ) < sumCapacityThreshold δ := by
  rw [sumCapacityThreshold_eq_of_le_half δ hδ0 hδ, lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos (show 0 < 1 + δ by linarith) (sq_pos_of_pos (show 0 < 1 - δ by linarith))]
theorem sumCapacityThreshold_le_capacityRegionThreshold (δ : ℝ) :
    sumCapacityThreshold δ ≤ capacityRegionThreshold δ := le_max_left _ _
theorem mul_one_add_le_capacityRegionThreshold (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ * (1 + δ) ≤ capacityRegionThreshold δ := by
  refine le_trans ?_ (le_max_right (sumCapacityThreshold δ) (δ * (1 + δ) / (1 - δ)))
  rw [le_div_iff₀ (sub_pos.2 hδ1)]
  nlinarith [mul_nonneg hδ0 (show 0 ≤ 1 + δ by linarith)]
/-- For $0 \le \delta < 1$ and $\epsilon \le 1$, `capacityRegionThreshold δ ≤ ε` forces
$\delta \le \sqrt{2} - 1$. -/
theorem le_sqrt_two_sub_one_of_capacityRegionThreshold_le (δ ε : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε1 : ε ≤ 1) (hcond : capacityRegionThreshold δ ≤ ε) :
    δ ≤ Real.sqrt 2 - 1 := by
  have hfrac : δ * (1 + δ) / (1 - δ) ≤ 1 := (le_max_right _ _).trans (hcond.trans hε1)
  rw [div_le_iff₀ (sub_pos.2 hδ1)] at hfrac
  have habs := sq_le_sq.1 (show (δ + 1) ^ 2 ≤ (Real.sqrt 2) ^ 2 by
    rw [Real.sq_sqrt zero_le_two]; nlinarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.sqrt_nonneg 2)] at habs; linarith
/-- For $0 \le \delta < 1$ and $\epsilon \le 1$, `capacityRegionThreshold δ ≤ ε` forces
$\delta < 1/2$. -/
theorem lt_half_of_capacityRegionThreshold_le (δ ε : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε1 : ε ≤ 1) (hcond : capacityRegionThreshold δ ≤ ε) :
    δ < 1 / 2 := by
  have hle := le_sqrt_two_sub_one_of_capacityRegionThreshold_le δ ε hδ0 hδ1 hε1 hcond
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith
/-- **Golden-ratio threshold (Section III.B)**: for $0 \le \delta \le 1/2$,
$\frac{\delta(1 + \delta)}{1 - \delta} \le \frac{1 + \delta}{2 - \delta} \iff \delta \le
\frac{3 - \sqrt{5}}{2}$. -/
theorem div_le_sumCapacityThreshold_iff_le_golden (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    δ * (1 + δ) / (1 - δ) ≤ (1 + δ) / (2 - δ) ↔ δ ≤ (3 - Real.sqrt 5) / 2 := by
  rw [div_le_div_iff₀ (by linarith) (by linarith),
    show δ * (1 + δ) * (2 - δ) = (1 + δ) * (2 * δ - δ ^ 2) by ring,
    mul_le_mul_iff_right₀ (by linarith)]
  have hsq : (Real.sqrt 5 / 2) ^ 2 = 5 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hquad : (2 * δ - δ ^ 2 ≤ 1 - δ) ↔ (Real.sqrt 5 / 2) ^ 2 ≤ (3 / 2 - δ) ^ 2 := by
    rw [hsq]; constructor <;> intro h <;> nlinarith
  rw [hquad, sq_le_sq, abs_of_pos (div_pos (Real.sqrt_pos.2 (by norm_num)) zero_lt_two),
    abs_of_pos (by linarith)]
  constructor <;> intro h <;> linarith
theorem capacityRegionThreshold_eq_sumCapacityThreshold_of_le_golden (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ (3 - Real.sqrt 5) / 2) :
    capacityRegionThreshold δ = sumCapacityThreshold δ := by
  have hsqrt : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhalf : δ ≤ 1 / 2 := by linarith
  rw [capacityRegionThreshold_def, max_eq_left_iff,
    sumCapacityThreshold_eq_of_le_half δ hδ0 hhalf]
  exact (div_le_sumCapacityThreshold_iff_le_golden δ hδ0 hhalf).2 hδ
theorem figure3_sumCapacityThreshold_quarter : sumCapacityThreshold (1 / 4) = 5 / 7 := by
  rw [sumCapacityThreshold_eq_of_le_half (1 / 4) (by norm_num) (by norm_num)]; norm_num
theorem figure3_capacityRegionThreshold_quarter : capacityRegionThreshold (1 / 4) = 5 / 7 := by
  rw [capacityRegionThreshold_def, figure3_sumCapacityThreshold_quarter]; norm_num
theorem figure5_sumCapacityThreshold_le_threeQuarters_iff (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) : sumCapacityThreshold δ ≤ 3 / 4 ↔ δ ≤ 2 / 7 := by
  rw [sumCapacityThreshold_eq_of_le_half δ hδ0 hδ, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Equal-rate coordinate $\frac{(1 + \delta)(1 - \delta^2)}{1 + \delta + \epsilon}$
(Eqs. (22), (40)). -/
def maxSumRateCoord (δ ε : ℝ) : ℝ := (1 + δ) * (1 - δ ^ 2) / (1 + δ + ε)
lemma maxSumRateCoord_def (δ ε : ℝ) :
    maxSumRateCoord δ ε = (1 + δ) * (1 - δ ^ 2) / (1 + δ + ε) := by rfl
/-- Symmetric maximum sum-rate corner point (Eq. (40) / ``, Figure 7). -/
def maxSumRatePoint (δ ε : ℝ) : ℝ × ℝ := (maxSumRateCoord δ ε, maxSumRateCoord δ ε)
lemma maxSumRatePoint_def (δ ε : ℝ) :
    maxSumRatePoint δ ε = (maxSumRateCoord δ ε, maxSumRateCoord δ ε) := by rfl
@[simp, grind =] lemma maxSumRatePoint_fst (δ ε : ℝ) :
    (maxSumRatePoint δ ε).1 = maxSumRateCoord δ ε := by rfl
@[simp, grind =] lemma maxSumRatePoint_snd (δ ε : ℝ) :
    (maxSumRatePoint δ ε).2 = maxSumRateCoord δ ε := by rfl
/-- Upper-left corner point $\left(\frac{\delta(1 + \delta)}{\epsilon}(1 - \delta),\, 1 -
\delta\right)$ (Eq. (41)). -/
def cornerPoint2 (δ ε : ℝ) : ℝ × ℝ := ((δ * (1 + δ) / ε) * (1 - δ), 1 - δ)
lemma cornerPoint2_def (δ ε : ℝ) :
    cornerPoint2 δ ε = ((δ * (1 + δ) / ε) * (1 - δ), 1 - δ) := by rfl
@[simp, grind =] lemma cornerPoint2_fst (δ ε : ℝ) :
    (cornerPoint2 δ ε).1 = (δ * (1 + δ) / ε) * (1 - δ) := by rfl
@[simp, grind =] lemma cornerPoint2_snd (δ ε : ℝ) : (cornerPoint2 δ ε).2 = 1 - δ := by rfl
/-- Lower-right corner point $\left(1 - \delta,\, \frac{\delta(1 + \delta)}{\epsilon}(1 -
\delta)\right)$ (Figure 7). -/
def cornerPoint1 (δ ε : ℝ) : ℝ × ℝ := (1 - δ, (δ * (1 + δ) / ε) * (1 - δ))
lemma cornerPoint1_def (δ ε : ℝ) :
    cornerPoint1 δ ε = (1 - δ, (δ * (1 + δ) / ε) * (1 - δ)) := by rfl
@[simp, grind =] lemma cornerPoint1_fst (δ ε : ℝ) : (cornerPoint1 δ ε).1 = 1 - δ := by rfl
@[simp, grind =] lemma cornerPoint1_snd (δ ε : ℝ) :
    (cornerPoint1 δ ε).2 = (δ * (1 + δ) / ε) * (1 - δ) := by rfl

theorem weightedSum_maxSumRateCoord (δ ε : ℝ) (h1δ : 1 + δ ≠ 0) (hden : 1 + δ + ε ≠ 0) :
    (ε / (1 + δ)) * maxSumRateCoord δ ε + maxSumRateCoord δ ε = 1 - δ ^ 2 := by
  rw [maxSumRateCoord_def]; field_simp [h1δ, hden]; ring
theorem maxSumRateCoord_bounds (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε : δ * (1 + δ) ≤ ε) (hden : 0 < 1 + δ + ε) :
    0 ≤ maxSumRateCoord δ ε ∧ maxSumRateCoord δ ε ≤ 1 - δ := by
  rw [maxSumRateCoord_def]
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by nlinarith)) hden.le, ?_⟩
  rw [div_le_iff₀ hden]; nlinarith [sub_nonneg.2 hδ1]
theorem maxSumRatePoint_mem_symmOuterBoundRegion (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε : δ * (1 + δ) ≤ ε) (hden : 0 < 1 + δ + ε) :
    maxSumRatePoint δ ε ∈ symmOuterBoundRegion δ ε := by
  have hb := maxSumRateCoord_bounds δ ε hδ0 hδ1 hε hden
  have hw := weightedSum_maxSumRateCoord δ ε (by linarith) hden.ne'
  rw [mem_symmOuterBoundRegion_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
    simp [maxSumRatePoint_fst, maxSumRatePoint_snd, hb.1, hb.2, hw,
      show (0 : ℝ) ≤ 1 - δ ^ 2 by nlinarith]
theorem sum_le_two_mul_maxSumRateCoord_of_mem_symmOuterBoundRegion (δ ε : ℝ)
    (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε) {R : ℝ × ℝ} (hR : R ∈ symmOuterBoundRegion δ ε) :
    R.1 + R.2 ≤ 2 * maxSumRateCoord δ ε := by
  rw [mem_symmOuterBoundRegion_iff] at hR
  have h0 := (hR.2 0).2; have h1 := (hR.2 1).2
  simp only [rateOfPair_zero, rateOfPair_one, otherUser_zero, otherUser_one] at h0 h1
  have h1δ : 0 < 1 + δ := by linarith
  have hsum : (1 + ε / (1 + δ)) * (R.1 + R.2) ≤ 2 * (1 - δ ^ 2) := by linarith
  rw [show 1 + ε / (1 + δ) = (1 + δ + ε) / (1 + δ) by field_simp [h1δ.ne'],
    div_mul_eq_mul_div, div_le_iff₀ h1δ] at hsum
  rw [maxSumRateCoord_def, mul_div_assoc', le_div_iff₀ (by linarith)]; linarith
/-- Maximum sum-rate over `symmOuterBoundRegion δ ε` for $\delta(1 + \delta) \le \epsilon$
(Eqs. (22), (40)). -/
theorem isGreatest_sumRate_symmOuterBoundRegion (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 ≤ ε) (hε : δ * (1 + δ) ≤ ε) :
    IsGreatest ((fun R : ℝ × ℝ ↦ R.1 + R.2) '' symmOuterBoundRegion δ ε)
      (2 * maxSumRateCoord δ ε) := by
  refine ⟨⟨maxSumRatePoint δ ε,
    maxSumRatePoint_mem_symmOuterBoundRegion δ ε hδ0 hδ1 hε (by linarith), by simp [two_mul]⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact sum_le_two_mul_maxSumRateCoord_of_mem_symmOuterBoundRegion δ ε hδ0 hε0 hR
/-- Maximum sum-rate over `symmOuterBoundRegion δ ε` for $\epsilon \le \delta(1 + \delta)$
(Remark 3): $2(1 - \delta)$, attained at $(1 - \delta, 1 - \delta)$. -/
theorem isGreatest_sumRate_symmOuterBoundRegion_parallel (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ δ * (1 + δ)) :
    IsGreatest ((fun R : ℝ × ℝ ↦ R.1 + R.2) '' symmOuterBoundRegion δ ε) (2 * (1 - δ)) := by
  rw [remark3_symmOuterBoundRegion_eq_parallelErasureRegion δ ε hδ0 hε0 hε]
  refine ⟨⟨(1 - δ, 1 - δ), ?_, by ring⟩, ?_⟩
  · rw [mem_parallelErasureRegion_iff]; intro i; fin_cases i <;> simp [sub_nonneg.2 hδ1]
  · rintro _ ⟨R, hR, rfl⟩; rw [mem_parallelErasureRegion_iff] at hR
    have h0 := (hR 0).2; have h1 := (hR 1).2
    simp only [rateOfPair_zero, rateOfPair_one] at h0 h1; linarith
theorem weightedSum_cornerPoint2 (δ ε : ℝ) (h1δ : 1 + δ ≠ 0) (hε : ε ≠ 0) :
    (ε / (1 + δ)) * (cornerPoint2 δ ε).1 + (cornerPoint2 δ ε).2 = 1 - δ ^ 2 := by
  rw [cornerPoint2_fst, cornerPoint2_snd]; field_simp [h1δ, hε]; ring
theorem cornerPoint2_mem_symmOuterBoundRegion (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε : δ * (1 + δ) ≤ ε) :
    cornerPoint2 δ ε ∈ symmOuterBoundRegion δ ε := by
  have h1δ : 0 < 1 + δ := by linarith
  have h1sub : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
  have hc0 : 0 ≤ (δ * (1 + δ) / ε) * (1 - δ) :=
    mul_nonneg (div_nonneg (mul_nonneg hδ0 h1δ.le) hε0.le) h1sub
  have hc1 : (δ * (1 + δ) / ε) * (1 - δ) ≤ 1 - δ :=
    mul_le_of_le_one_left h1sub ((div_le_one hε0).2 hε)
  have hw0 := weightedSum_cornerPoint2 δ ε h1δ.ne' hε0.ne'
  rw [cornerPoint2_fst, cornerPoint2_snd] at hw0
  have hw1 : (ε / (1 + δ)) * (1 - δ) + (δ * (1 + δ) / ε) * (1 - δ) ≤ 1 - δ ^ 2 := by
    have hdiff : (1 - δ ^ 2) - ((ε / (1 + δ)) * (1 - δ) + (δ * (1 + δ) / ε) * (1 - δ)) =
        (1 - δ) * (ε - δ * (1 + δ)) * (1 + δ - ε) / (ε * (1 + δ)) := by
      field_simp [h1δ.ne', hε0.ne']; ring
    have hnn := div_nonneg (mul_nonneg (mul_nonneg h1sub (sub_nonneg.2 hε))
      (show 0 ≤ 1 + δ - ε by linarith)) (mul_pos hε0 h1δ).le
    linarith
  rw [mem_symmOuterBoundRegion_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [rateOfPair_zero, rateOfPair_one, otherUser_zero, otherUser_one,
    cornerPoint2_fst, cornerPoint2_snd]
  refine ⟨⟨⟨hc0, hc1⟩, ⟨h1sub, le_rfl⟩⟩, ⟨⟨by rw [hw0]; nlinarith, hw0.le⟩,
    ⟨add_nonneg (mul_nonneg (div_nonneg hε0.le h1δ.le) h1sub) hc0, hw1⟩⟩⟩
theorem cornerPoint1_mem_symmOuterBoundRegion (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε : δ * (1 + δ) ≤ ε) :
    cornerPoint1 δ ε ∈ symmOuterBoundRegion δ ε := by
  have h2 := cornerPoint2_mem_symmOuterBoundRegion δ ε hδ0 hδ1 hε0 hε1 hε
  rw [mem_symmOuterBoundRegion_iff] at h2 ⊢
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
  · simpa [cornerPoint1_fst, cornerPoint2_snd] using h2.1 1
  · simpa [cornerPoint1_snd, cornerPoint2_fst] using h2.1 0
  · simpa [cornerPoint1_fst, cornerPoint1_snd, cornerPoint2_fst, cornerPoint2_snd,
      otherUser_zero, otherUser_one] using h2.2 1
  · simpa [cornerPoint1_fst, cornerPoint1_snd, cornerPoint2_fst, cornerPoint2_snd,
      otherUser_zero, otherUser_one] using h2.2 0
theorem fst_le_cornerPoint2_of_mem_symmOuterBoundRegion (δ ε R₁ : ℝ)
    (hδ0 : 0 ≤ δ) (hε0 : 0 < ε) (hR : (R₁, 1 - δ) ∈ symmOuterBoundRegion δ ε) :
    R₁ ≤ (cornerPoint2 δ ε).1 := by
  rw [mem_symmOuterBoundRegion_iff] at hR
  have h0 := (hR.2 0).2; simp only [rateOfPair_zero, rateOfPair_one, otherUser_zero] at h0
  have hle : (ε / (1 + δ)) * R₁ ≤ δ * (1 - δ) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at hle
  rw [cornerPoint2_fst, div_mul_eq_mul_div, le_div_iff₀ hε0]; linarith

private lemma segment_dominates {c m hi x y w c0 : ℝ} (hc : 0 < c) (hm : m < y) (hy : y ≤ hi)
    (hW : c * x + y ≤ w) (hwM : c * m + m = w) (hwC : c * c0 + hi = w) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ x ≤ a * m + b * c0 ∧ y = a * m + b * hi := by
  have hmden : 0 < hi - m := by linarith
  let a := (hi - y) / (hi - m); let b := (y - m) / (hi - m)
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hmden.ne']
  have hy_eq : a * m + b * hi = y := by dsimp [a, b]; field_simp [hmden.ne']; ring
  have hline : c * (a * m + b * c0) + (a * m + b * hi) = w := by
    linear_combination a * hwM + b * hwC + w * hab
  exact ⟨a, b, div_nonneg (by linarith) hmden.le, div_nonneg (by linarith) hmden.le, hab,
    le_of_mul_le_mul_left (by linarith) hc, hy_eq.symm⟩

/-- **Polygon extreme-point sufficiency theorem (Section V.B, Figure 7)**: any convex,
coordinate-downward-closed $S \subseteq \mathbb{R}^2$ containing `maxSumRatePoint δ ε`,
`cornerPoint1 δ ε`, and `cornerPoint2 δ ε` contains `symmOuterBoundRegion δ ε`. -/
theorem symmOuterBoundRegion_subset_of_convex_downwardClosed (δ ε : ℝ)
    (hδ0 : 0 ≤ δ) (hε0 : 0 < ε) {S : Set (ℝ × ℝ)} (hconv : Convex ℝ S)
    (hdown : ∀ R ∈ S, ∀ R' : ℝ × ℝ,
      0 ≤ R'.1 → R'.1 ≤ R.1 → 0 ≤ R'.2 → R'.2 ≤ R.2 → R' ∈ S)
    (hM : maxSumRatePoint δ ε ∈ S) (hC1 : cornerPoint1 δ ε ∈ S) (hC2 : cornerPoint2 δ ε ∈ S) :
    symmOuterBoundRegion δ ε ⊆ S := by
  rintro ⟨R₁, R₂⟩ hR; rw [mem_symmOuterBoundRegion_iff] at hR
  have hR1 : 0 ≤ R₁ ∧ R₁ ≤ 1 - δ := by simpa [rateOfPair_zero] using hR.1 0
  have hR2 : 0 ≤ R₂ ∧ R₂ ≤ 1 - δ := by simpa [rateOfPair_one] using hR.1 1
  have hW0 : (ε / (1 + δ)) * R₁ + R₂ ≤ 1 - δ ^ 2 := by
    simpa [rateOfPair_zero, rateOfPair_one, otherUser_zero] using (hR.2 0).2
  have hW1 : (ε / (1 + δ)) * R₂ + R₁ ≤ 1 - δ ^ 2 := by
    simpa [rateOfPair_zero, rateOfPair_one, otherUser_one] using (hR.2 1).2
  have h1δ : 0 < 1 + δ := by linarith
  have hcoeff : 0 < ε / (1 + δ) := div_pos hε0 h1δ
  have hwM := weightedSum_maxSumRateCoord δ ε h1δ.ne' (by linarith)
  have hwC := weightedSum_cornerPoint2 δ ε h1δ.ne' hε0.ne'
  rw [cornerPoint2_snd] at hwC
  by_cases h2 : maxSumRateCoord δ ε < R₂
  · obtain ⟨a, b, ha, hb, hab, hx, hy⟩ := segment_dominates hcoeff h2 hR2.2 hW0 hwM hwC
    exact hdown (a • maxSumRatePoint δ ε + b • cornerPoint2 δ ε) (hconv hM hC2 ha hb hab)
      (R₁, R₂) hR1.1 (by simpa using hx) hR2.1 (by simpa using hy.le)
  · push Not at h2
    by_cases h1 : maxSumRateCoord δ ε < R₁
    · obtain ⟨a, b, ha, hb, hab, hx, hy⟩ := segment_dominates hcoeff h1 hR1.2 hW1 hwM hwC
      exact hdown (a • maxSumRatePoint δ ε + b • cornerPoint1 δ ε) (hconv hM hC1 ha hb hab)
        (R₁, R₂) hR1.1 (by simpa using hy.le) hR2.1
        (by simpa [cornerPoint1_snd, ← cornerPoint2_fst] using hx)
    · push Not at h1
      exact hdown (maxSumRatePoint δ ε) hM (R₁, R₂) hR1.1 h1 hR2.1 h2

end ThresholdsAndExtremePoints

/-! ### Section V.A: $\mathbb{F}_2$ XOR Multicast Decoding and Motivating Example -/

section MulticastAndMotivatingExample

/-- Receiver $1$'s linear XOR multicast recovery map (Figure 6, Section V.A). -/
def rx1DecodeMulticast (yA d u₁ u₂ : ZMod 2) : ZMod 2 × ZMod 2 := (yA + u₂ + d, u₁ + yA + u₂ + d)
lemma rx1DecodeMulticast_def (yA d u₁ u₂ : ZMod 2) :
    rx1DecodeMulticast yA d u₁ u₂ = (yA + u₂ + d, u₁ + yA + u₂ + d) := by rfl
/-- Receiver $2$'s linear XOR multicast recovery map (Figure 6, Section V.A). -/
def rx2DecodeMulticast (yA c u₁ u₂ : ZMod 2) : ZMod 2 × ZMod 2 := (yA + u₁ + c, u₂ + yA + u₁ + c)
lemma rx2DecodeMulticast_def (yA c u₁ u₂ : ZMod 2) :
    rx2DecodeMulticast yA c u₁ u₂ = (yA + u₁ + c, u₂ + yA + u₁ + c) := by rfl
@[simp, grind =] theorem rx1DecodeMulticast_correct (a b c d : ZMod 2) :
    rx1DecodeMulticast (a + b) d (a + c) (b + d) = (a, c) := by
  rw [rx1DecodeMulticast_def]; decide +revert
@[simp, grind =] theorem rx2DecodeMulticast_correct (a b c d : ZMod 2) :
    rx2DecodeMulticast (a + b) c (a + c) (b + d) = (b, d) := by
  rw [rx2DecodeMulticast_def]; decide +revert
/-- Exact XOR multicast recovery via `receivedSignal` on `topologyA` and `topologyB` (Figure 6). -/
theorem multicast_recovery_via_receivedSignal (a b c d : ZMod 2) :
    let xA : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then a else b
    let xB : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then c else d
    let u₁ : ZMod 2 := a + c
    let u₂ : ZMod 2 := b + d
    rx1DecodeMulticast (receivedSignal topologyA xA 0) (receivedSignal topologyB xB 0) u₁ u₂ =
      (a, c) ∧
    rx2DecodeMulticast (receivedSignal topologyA xA 1) (receivedSignal topologyB xB 1) u₁ u₂ =
      (b, d) := by
  simp only [receivedSignal_topologyA, receivedSignal_topologyB, otherUser_zero, otherUser_one]
  exact ⟨by simp, by simp [add_comm]⟩
/-- Motivating example (Eq. (35)): `maxSumRateCoord (1 / 5) (2 / 3) = 108 / 175 ≈ 0.62`. -/
theorem motivatingExample_maxSumRateCoord : maxSumRateCoord (1 / 5) (2 / 3) = 108 / 175 ∧
      |maxSumRateCoord (1 / 5) (2 / 3) - 0.62| < 3 / 1000 := by
  rw [maxSumRateCoord_def]; constructor <;> norm_num
/-- Motivating example (Eq. (37)): total duration $\frac{175}{108} m \approx 1.62 m$ and rate
$\frac{108}{175}$. -/
theorem motivatingExample_totalMulticastTime (m : ℝ) (hm : m ≠ 0) :
    (25 / 36 : ℝ) * m + (1 / (1 - (1 / 5 : ℝ) ^ 2)) * ((4 / 9 : ℝ) * m) +
        (1 / (1 - (1 / 5 : ℝ) ^ 2)) * (((1 / 3 : ℝ) * m + (1 / 9 : ℝ) * m)) =
      (175 / 108 : ℝ) * m ∧
    |(175 / 108 : ℝ) - 1.62| < 1 / 1000 ∧
    m / ((175 / 108 : ℝ) * m) = maxSumRateCoord (1 / 5) (2 / 3) := by
  refine ⟨by ring, by norm_num, ?_⟩
  rw [motivatingExample_maxSumRateCoord.1]; field_simp [hm]
/-- **Source note #2 (Section V.A, Eq. (37))**: the literally displayed two-term LHS of Eq. (37)
sums to $\frac{125}{108} m \ne \frac{175}{108} m$. -/
theorem motivatingExample_displayedEq37_ne_totalMulticastTime : ∃ m : ℝ, 0 < m ∧
      (25 / 36 : ℝ) * m + (1 / (1 - (1 / 5 : ℝ) ^ 2)) * ((4 / 9 : ℝ) * m) =
        (125 / 108 : ℝ) * m ∧
      (25 / 36 : ℝ) * m + (1 / (1 - (1 / 5 : ℝ) ^ 2)) * ((4 / 9 : ℝ) * m) ≠
        (175 / 108 : ℝ) * m :=
  ⟨1, one_pos, by norm_num, by norm_num⟩

end MulticastAndMotivatingExample

/-! ### Section V.B.1: Three-Phase Achievability Calculus for the Maximum Sum-Rate Point -/

section MaxSumRateThreePhase

/-- Expected Phase 1 Topology-$A$ packet count $N_A$ (Eq. (43)). -/
def expectedCountA (δ ε m : ℝ) : ℝ := (1 - δ) ^ 2 / (1 - δ ^ 2) * (ε * m)
lemma expectedCountA_def (δ ε m : ℝ) :
    expectedCountA δ ε m = (1 - δ) ^ 2 / (1 - δ ^ 2) * (ε * m) := by rfl
/-- Expected Phase 1 Topology-$B$ packet count $N_B$ (Eq. (43)). -/
def expectedCountB (δ ε m : ℝ) : ℝ := δ * (1 - δ) / (1 - δ ^ 2) * (ε * m)
lemma expectedCountB_def (δ ε m : ℝ) :
    expectedCountB δ ε m = δ * (1 - δ) / (1 - δ ^ 2) * (ε * m) := by rfl
/-- Expected Phase 1 Topology-$C$ packet count $N_C$ (Eq. (43)). -/
def expectedCountC (δ ε m : ℝ) : ℝ := δ * (1 - δ) / (1 - δ ^ 2) * (ε * m)
lemma expectedCountC_def (δ ε m : ℝ) :
    expectedCountC δ ε m = δ * (1 - δ) / (1 - δ ^ 2) * (ε * m) := by rfl
theorem expectedCountA_add_B_add_C (δ ε m : ℝ) (hδ : 1 - δ ^ 2 ≠ 0) :
    expectedCountA δ ε m + expectedCountB δ ε m + expectedCountC δ ε m = ε * m := by
  rw [expectedCountA_def, expectedCountB_def, expectedCountC_def]; field_simp [hδ]; ring
/-- Expected Phase 1 duration $T_1 = \frac{\epsilon m}{1 - \delta^2}$ (Eq. (42)). -/
def sumRatePhase1Time (δ ε m : ℝ) : ℝ := ε * m / (1 - δ ^ 2)
lemma sumRatePhase1Time_def (δ ε m : ℝ) : sumRatePhase1Time δ ε m = ε * m / (1 - δ ^ 2) := by rfl
/-- Expected Phase 2 duration $T_2 = \frac{2}{1 - \delta^2}((1 - \epsilon) m + N_B)$ (Eq. (44)). -/
def sumRatePhase2Time (δ ε m : ℝ) : ℝ := 2 / (1 - δ ^ 2) * ((1 - ε) * m + expectedCountB δ ε m)
lemma sumRatePhase2Time_def (δ ε m : ℝ) :
    sumRatePhase2Time δ ε m = 2 / (1 - δ ^ 2) * ((1 - ε) * m + expectedCountB δ ε m) := by rfl
/-- Expected Phase 3 duration $T_3 = \frac{1}{1 - \delta^2}(N_A - (1 - \epsilon) m - N_B)$
(Eq. (45)). -/
def sumRatePhase3Time (δ ε m : ℝ) : ℝ :=
  1 / (1 - δ ^ 2) * (expectedCountA δ ε m - (1 - ε) * m - expectedCountB δ ε m)
lemma sumRatePhase3Time_def (δ ε m : ℝ) : sumRatePhase3Time δ ε m =
    1 / (1 - δ ^ 2) * (expectedCountA δ ε m - (1 - ε) * m - expectedCountB δ ε m) := by rfl
/-- Total expected duration $T_1 + T_2 + T_3$ of the maximum sum-rate scheme (Eq. (47)). -/
def sumRateTotalTime (δ ε m : ℝ) : ℝ :=
  sumRatePhase1Time δ ε m + sumRatePhase2Time δ ε m + sumRatePhase3Time δ ε m
lemma sumRateTotalTime_def (δ ε m : ℝ) : sumRateTotalTime δ ε m =
    sumRatePhase1Time δ ε m + sumRatePhase2Time δ ε m + sumRatePhase3Time δ ε m := by rfl
theorem remainingTopologyAPackets_eq (δ ε m : ℝ) (hδ1 : δ ≠ 1) (hδ_neg1 : δ ≠ -1) :
    expectedCountA δ ε m - (1 - ε) * m - expectedCountB δ ε m =
      ((2 - δ) * ε - (1 + δ)) / (1 + δ) * m := by
  have h2 : 1 + δ ≠ 0 := fun h ↦ hδ_neg1 (by linarith)
  have hsq := one_sub_sq_ne_zero hδ1 hδ_neg1
  rw [expectedCountA_def, expectedCountB_def]; field_simp [h2, hsq]; ring
theorem sumRatePhase3Time_nonneg_iff (δ ε m : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hm : 0 < m) :
    0 ≤ sumRatePhase3Time δ ε m ↔ (1 + δ) / (2 - δ) ≤ ε := by
  have h1δ : 0 < 1 + δ := by linarith
  have hdiv : 0 ≤ ((2 - δ) * ε - (1 + δ)) / (1 + δ) ↔ 0 ≤ (2 - δ) * ε - (1 + δ) :=
    ⟨fun h ↦ by simpa [div_mul_cancel₀ _ h1δ.ne'] using mul_nonneg h h1δ.le,
      fun h ↦ div_nonneg h h1δ.le⟩
  rw [sumRatePhase3Time_def, remainingTopologyAPackets_eq δ ε m (by linarith) (by linarith),
    mul_nonneg_iff_of_pos_left (one_div_pos.2 (by nlinarith)),
    mul_nonneg_iff_of_pos_right hm, hdiv, sub_nonneg, div_le_iff₀ (by linarith), mul_comm]
theorem sumRatePhase3Time_eq_zero_iff (δ ε m : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hm : m ≠ 0) :
    sumRatePhase3Time δ ε m = 0 ↔ ε = (1 + δ) / (2 - δ) := by
  rw [sumRatePhase3Time_def, remainingTopologyAPackets_eq δ ε m (by linarith) (by linarith),
    mul_eq_zero, or_iff_right (one_div_ne_zero (by nlinarith)), mul_eq_zero, or_iff_left hm,
    div_eq_zero_iff, or_iff_left (by linarith), sub_eq_zero, eq_div_iff (by linarith), mul_comm]
theorem sumRateTotalTime_eq (δ ε m : ℝ) (hδ : 1 - δ ^ 2 ≠ 0) :
    sumRateTotalTime δ ε m = (1 - δ) / (1 - δ ^ 2) ^ 2 * (1 + δ + ε) * m := by
  rw [sumRateTotalTime_def, sumRatePhase1Time_def, sumRatePhase2Time_def, sumRatePhase3Time_def,
    expectedCountA_def, expectedCountB_def]; field_simp [hδ]; ring
theorem achievedSumRateCoord_eq (δ ε m : ℝ) (hδ1 : δ ≠ 1) (hδ_neg1 : δ ≠ -1)
    (hden : 1 + δ + ε ≠ 0) (hm : m ≠ 0) :
    m / sumRateTotalTime δ ε m = maxSumRateCoord δ ε := by
  have h1 : 1 - δ ≠ 0 := sub_ne_zero.2 hδ1.symm
  have h2 : 1 + δ ≠ 0 := fun h ↦ hδ_neg1 (by linarith)
  have hsq := one_sub_sq_ne_zero hδ1 hδ_neg1
  rw [sumRateTotalTime_eq δ ε m hsq, maxSumRateCoord_def]; field_simp [h1, h2, hsq, hden, hm]; ring
/-- **Asymptotic rate convergence with $\mathcal{O}(m^{2/3})$ margin (Eq. (47))**. -/
theorem tendsto_sumRateWithMargin_atTop (δ ε c : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) :
    Filter.Tendsto
      (fun m : ℕ ↦ (m : ℝ) / (sumRateTotalTime δ ε (m : ℝ) + c * (m : ℝ) ^ ((2 : ℝ) / 3)))
      Filter.atTop (nhds (maxSumRateCoord δ ε)) := by
  have h1 : 0 < 1 - δ := sub_pos.2 hδ1; have h2 : 0 < 1 + δ := by linarith
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  have hden : 0 < 1 + δ + ε := by linarith
  let A : ℝ := (1 - δ) / (1 - δ ^ 2) ^ 2 * (1 + δ + ε)
  have hA_pos : 0 < A := mul_pos (div_pos h1 (sq_pos_of_pos hsq)) hden
  have hA_inv : 1 / A = maxSumRateCoord δ ε := by
    dsimp [A]; rw [maxSumRateCoord_def]; field_simp [h1.ne', h2.ne', hsq.ne', hden.ne']; ring
  have hrpow : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 3 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hquot : Filter.Tendsto (fun m : ℕ ↦ 1 / (A + c * (m : ℝ) ^ (-(1 / 3 : ℝ))))
      Filter.atTop (nhds (maxSumRateCoord δ ε)) := by
    rw [← hA_inv]
    exact tendsto_const_nhds.div (by simpa using tendsto_const_nhds.add (hrpow.const_mul c))
      hA_pos.ne'
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hsub : (m : ℝ) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ (-(1 / 3 : ℝ)) * (m : ℝ) := by
    rw [show -(1 / 3 : ℝ) = (2 : ℝ) / 3 - 1 by norm_num, Real.rpow_sub hm_pos, Real.rpow_one,
      div_mul_cancel₀ _ hm_pos.ne']
  rw [sumRateTotalTime_eq δ ε (m : ℝ) hsq.ne', hsub]
  change 1 / (A + c * (m : ℝ) ^ (-(1 / 3 : ℝ))) = (m : ℝ) / (A * (m : ℝ) + _)
  rw [show A * (m : ℝ) + c * ((m : ℝ) ^ (-(1 / 3 : ℝ)) * (m : ℝ)) =
    (A + c * (m : ℝ) ^ (-(1 / 3 : ℝ))) * (m : ℝ) by ring,
    div_mul_eq_div_div_swap, div_self hm_pos.ne']
/-- Type-I Bernstein concentration error upper bound $p_{e_I}(\delta, m)$ (Eq. (46)). -/
def typeIErrorBound (δ m : ℝ) : ℝ :=
  4 * Real.exp
    (- m ^ ((4 : ℝ) / 3) /
      (4 * (1 - δ ^ 4) * δ ^ 4 * (m / (1 - δ ^ 2) + m ^ ((2 : ℝ) / 3))))
lemma typeIErrorBound_def (δ m : ℝ) : typeIErrorBound δ m =
    4 * Real.exp
      (- m ^ ((4 : ℝ) / 3) /
        (4 * (1 - δ ^ 4) * δ ^ 4 * (m / (1 - δ ^ 2) + m ^ ((2 : ℝ) / 3)))) := by rfl
/-- **Exponential decay of the Type-I error bound (Eq. (46))**. -/
theorem tendsto_typeIErrorBound_atTop (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Filter.Tendsto (fun m : ℕ ↦ typeIErrorBound δ (m : ℝ)) Filter.atTop (nhds 0) := by
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  have hpow4 : 0 < 1 - δ ^ 4 := by
    rw [show 1 - δ ^ 4 = (1 - δ ^ 2) * (1 + δ ^ 2) by ring]; exact mul_pos hsq (by positivity)
  have hδ4 : 0 < δ ^ 4 := pow_pos hδ0 4
  let C : ℝ := 4 * (1 - δ ^ 4) * δ ^ 4 * (1 / (1 - δ ^ 2) + 1)
  have hC_pos : 0 < C := mul_pos (by positivity) (add_pos (one_div_pos.2 hsq) one_pos)
  have hrat : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ ((4 : ℝ) / 3) /
      (4 * (1 - δ ^ 4) * δ ^ 4 * ((m : ℝ) / (1 - δ ^ 2) + (m : ℝ) ^ ((2 : ℝ) / 3))))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const hC_pos)
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
    have hm_pos : 0 < (m : ℝ) := by linarith
    have hrpow_le : (m : ℝ) ^ ((2 : ℝ) / 3) ≤ (m : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
    have hden_le : 4 * (1 - δ ^ 4) * δ ^ 4 *
        ((m : ℝ) / (1 - δ ^ 2) + (m : ℝ) ^ ((2 : ℝ) / 3)) ≤ C * (m : ℝ) := by
      rw [show C * (m : ℝ) = 4 * (1 - δ ^ 4) * δ ^ 4 * ((m : ℝ) / (1 - δ ^ 2) + (m : ℝ)) by
        dsimp [C]; ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hden_pos : 0 < 4 * (1 - δ ^ 4) * δ ^ 4 *
        ((m : ℝ) / (1 - δ ^ 2) + (m : ℝ) ^ ((2 : ℝ) / 3)) :=
      mul_pos (by positivity) (add_pos (div_pos hm_pos hsq) (Real.rpow_pos_of_pos hm_pos _))
    have hnum : (m : ℝ) ^ ((4 : ℝ) / 3) = (m : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) := by
      rw [show (4 : ℝ) / 3 = (1 : ℝ) / 3 + 1 by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
    calc (m : ℝ) ^ ((1 : ℝ) / 3) / C
        = (m : ℝ) ^ ((4 : ℝ) / 3) / (C * (m : ℝ)) := by
          rw [hnum, mul_div_mul_right _ C hm_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (Real.rpow_nonneg hm_pos.le _) hden_pos hden_le
  have hexp : Filter.Tendsto (fun m : ℕ ↦ Real.exp (- (m : ℝ) ^ ((4 : ℝ) / 3) /
      (4 * (1 - δ ^ 4) * δ ^ 4 * ((m : ℝ) / (1 - δ ^ 2) + (m : ℝ) ^ ((2 : ℝ) / 3)))))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hrat)).congr fun m ↦ by
      simp [Function.comp_apply, neg_div]
  simpa [typeIErrorBound_def, mul_zero] using hexp.const_mul 4

end MaxSumRateThreePhase

/-! ### Section V.B.2: Three-Phase Calculus for the Corner Point $R_2 = 1 - \delta$ -/

section CornerPointThreePhase

/-- User $1$'s message bit count $m_1 = \frac{\delta(1 + \delta)}{\epsilon} m$ (Eq. (48)). -/
def cornerMsgCount1 (δ ε m : ℝ) : ℝ := (δ * (1 + δ) / ε) * m
lemma cornerMsgCount1_def (δ ε m : ℝ) : cornerMsgCount1 δ ε m = (δ * (1 + δ) / ε) * m := by rfl
theorem cornerMsgCount1_lt_self (δ ε m : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hε : sumCapacityThreshold δ ≤ ε) (hm : 0 < m) : cornerMsgCount1 δ ε m < m := by
  have hlt := (mul_one_add_lt_sumCapacityThreshold δ hδ0 hδ).trans_le hε
  have hε0 : 0 < ε := lt_of_le_of_lt (mul_nonneg hδ0 (by linarith)) hlt
  rw [cornerMsgCount1_def]; exact mul_lt_of_lt_one_left hm ((div_lt_one hε0).2 hlt)
/-- Expected Phase 1 duration $T_1^{\mathrm{corner}}$ (Eq. (49)). -/
def cornerPhase1Time (δ ε m : ℝ) : ℝ := ε * cornerMsgCount1 δ ε m / (1 - δ ^ 2)
lemma cornerPhase1Time_def (δ ε m : ℝ) :
    cornerPhase1Time δ ε m = ε * cornerMsgCount1 δ ε m / (1 - δ ^ 2) := by rfl
theorem cornerPhase1Time_eq (δ ε m : ℝ) (hδ1 : δ ≠ 1) (hδ_neg1 : δ ≠ -1) (hε : ε ≠ 0) :
    cornerPhase1Time δ ε m = δ / (1 - δ) * m := by
  have h1 : 1 - δ ≠ 0 := sub_ne_zero.2 hδ1.symm
  have hsq := one_sub_sq_ne_zero hδ1 hδ_neg1
  rw [cornerPhase1Time_def, cornerMsgCount1_def]; field_simp [h1, hsq, hε]; ring
/-- Combined Phase 2–3 duration $T_{2,3}^{\mathrm{corner}}$ (Eq. (50)). -/
def cornerPhase23Time (δ ε m : ℝ) : ℝ :=
  1 / (δ * (1 - δ)) * expectedCountA δ ε (cornerMsgCount1 δ ε m)
lemma cornerPhase23Time_def (δ ε m : ℝ) : cornerPhase23Time δ ε m =
    1 / (δ * (1 - δ)) * expectedCountA δ ε (cornerMsgCount1 δ ε m) := by rfl
theorem cornerPhase23Time_eq (δ ε m : ℝ) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) (hδ_neg1 : δ ≠ -1)
    (hε : ε ≠ 0) : cornerPhase23Time δ ε m = m := by
  have h1 : 1 - δ ≠ 0 := sub_ne_zero.2 hδ1.symm
  have hsq := one_sub_sq_ne_zero hδ1 hδ_neg1
  rw [cornerPhase23Time_def, expectedCountA_def, cornerMsgCount1_def]
  field_simp [hδ0, h1, hsq, hε]; ring
/-- Total expected duration $T_1^{\mathrm{corner}} + T_{2,3}^{\mathrm{corner}}$ (Eq. (51)). -/
def cornerTotalTime (δ ε m : ℝ) : ℝ := cornerPhase1Time δ ε m + cornerPhase23Time δ ε m
lemma cornerTotalTime_def (δ ε m : ℝ) :
    cornerTotalTime δ ε m = cornerPhase1Time δ ε m + cornerPhase23Time δ ε m := by rfl
theorem cornerTotalTime_eq (δ ε m : ℝ) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) (hδ_neg1 : δ ≠ -1)
    (hε : ε ≠ 0) : cornerTotalTime δ ε m = m / (1 - δ) := by
  have h1 : 1 - δ ≠ 0 := sub_ne_zero.2 hδ1.symm
  rw [cornerTotalTime_def, cornerPhase1Time_eq δ ε m hδ1 hδ_neg1 hε,
    cornerPhase23Time_eq δ ε m hδ0 hδ1 hδ_neg1 hε]; field_simp [h1]; ring
theorem cornerAchievedRates_eq (δ ε m : ℝ) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) (hδ_neg1 : δ ≠ -1)
    (hε : ε ≠ 0) (hm : m ≠ 0) :
    (cornerMsgCount1 δ ε m / cornerTotalTime δ ε m, m / cornerTotalTime δ ε m) =
      cornerPoint2 δ ε := by
  have h1 : 1 - δ ≠ 0 := sub_ne_zero.2 hδ1.symm
  rw [cornerTotalTime_eq δ ε m hδ0 hδ1 hδ_neg1 hε, cornerMsgCount1_def, cornerPoint2_def]
  ext <;> field_simp [h1, hε, hm]
/-- Normalized Phase 3 duration $t_3^{\mathrm{corner}}$ (Eq. (52)). -/
def cornerPhase3NormTime (δ ε : ℝ) : ℝ := 1 / (1 - δ) * (1 - ε / (1 + δ))
lemma cornerPhase3NormTime_def (δ ε : ℝ) :
    cornerPhase3NormTime δ ε = 1 / (1 - δ) * (1 - ε / (1 + δ)) := by rfl
/-- Normalized $\mathsf{Tx}_1$ side-information bits in Phase 3 (Eq. (53)). -/
def cornerTx1SideInfoNormBits (δ ε : ℝ) : ℝ := δ * (1 + δ - ε) / ε
lemma cornerTx1SideInfoNormBits_def (δ ε : ℝ) :
    cornerTx1SideInfoNormBits δ ε = δ * (1 + δ - ε) / ε := by rfl
/-- Normalized time required to deliver `cornerTx1SideInfoNormBits δ ε` (Eq. (54)). -/
def cornerTx1SideInfoDeliveryTime (δ ε : ℝ) : ℝ := δ * (1 + δ - ε) / (ε * (1 - δ) ^ 2)
lemma cornerTx1SideInfoDeliveryTime_def (δ ε : ℝ) :
    cornerTx1SideInfoDeliveryTime δ ε = δ * (1 + δ - ε) / (ε * (1 - δ) ^ 2) := by rfl
theorem cornerTx1SideInfoNormBits_decomposition (δ ε : ℝ) (hδ1 : δ ≠ 1) (hδ_neg1 : δ ≠ -1)
    (hε : ε ≠ 0) :
    (1 - ε) * (δ * (1 + δ) / ε) + expectedCountB δ ε (δ * (1 + δ) / ε) =
      cornerTx1SideInfoNormBits δ ε := by
  have hsq := one_sub_sq_ne_zero hδ1 hδ_neg1
  rw [expectedCountB_def, cornerTx1SideInfoNormBits_def]; field_simp [hsq, hε]; ring
/-- **Phase 3 superposition decodability equivalence (Eqs. (55)–(56))**. -/
theorem cornerTx1SideInfoDeliveryTime_le_cornerPhase3NormTime_iff (δ ε : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    cornerTx1SideInfoDeliveryTime δ ε ≤ cornerPhase3NormTime δ ε ↔
      δ * (1 + δ) / (1 - δ) ≤ ε := by
  have h1 : 0 < 1 - δ := sub_pos.2 hδ1; have h2 : 0 < 1 + δ := by linarith
  have hRHS : cornerPhase3NormTime δ ε = (1 + δ - ε) / ((1 - δ) * (1 + δ)) := by
    rw [cornerPhase3NormTime_def]; field_simp [h1.ne', h2.ne']
  rw [cornerTx1SideInfoDeliveryTime_def, hRHS,
    div_le_div_iff₀ (mul_pos hε0 (sq_pos_of_pos h1)) (mul_pos h1 h2),
    show δ * (1 + δ - ε) * ((1 - δ) * (1 + δ)) = (1 + δ - ε) * (1 - δ) * (δ * (1 + δ)) by ring,
    show (1 + δ - ε) * (ε * (1 - δ) ^ 2) = (1 + δ - ε) * (1 - δ) * (ε * (1 - δ)) by ring,
    mul_le_mul_iff_right₀ (mul_pos (by linarith) h1), div_le_iff₀ h1]

end CornerPointThreePhase

/-! ### Section V.C: Violated-Condition Example and Eq. (57) Analysis -/

section ViolatedConditionDiscussion

/-- Section V.C: at $\delta = 1/2, \epsilon = 3/4$, $\epsilon < \epsilon_{\mathrm{sum}}(1/2)$. -/
theorem violatedExample_eps_lt_threshold : (3 / 4 : ℝ) < sumCapacityThreshold (1 / 2) := by
  rw [sumCapacityThreshold_eq_one_of_half_le (1 / 2) le_rfl]; norm_num
/-- Section V.C: at $\delta = 1/2, \epsilon = 3/4$, $T_1 = m$ and $N_A = N_B = m / 4$. -/
theorem violatedExample_expectedCounts (m : ℝ) : sumRatePhase1Time (1 / 2) (3 / 4) m = m ∧
    expectedCountA (1 / 2) (3 / 4) m = m / 4 ∧ expectedCountB (1 / 2) (3 / 4) m = m / 4 := by
  rw [sumRatePhase1Time_def, expectedCountA_def, expectedCountB_def]
  exact ⟨by ring, by ring, by ring⟩
/-- Section V.C: duration $\frac{9}{4} m$ yields sum-rate $\frac{8}{9} < \frac{9}{10} < 1$. -/
theorem violatedExample_statedSumRate (m : ℝ) (hm : m ≠ 0) : m + m / 4 + m = (9 / 4 : ℝ) * m ∧
    (2 * m) / ((9 / 4 : ℝ) * m) = 8 / 9 ∧ 2 * maxSumRateCoord (1 / 2) 1 = 9 / 10 ∧
    2 * maxSumRateCoord (1 / 2) (3 / 4) = 1 ∧ (8 / 9 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) < 1 := by
  rw [maxSumRateCoord_def, maxSumRateCoord_def]
  exact ⟨by ring, by field_simp [hm]; ring, by norm_num, by norm_num, by norm_num, by norm_num⟩
/-- **Source note #3 (Section V.C, Eq. (57))**: the literally displayed three-term LHS of Eq. (57)
evaluates to $\frac{7}{3} m \ne \frac{9}{4} m$ (giving sum-rate $\frac{6}{7} < \frac{8}{9}$). -/
theorem violatedExample_displayedEq57_ne_statedTime : let δ : ℝ := 1 / 2
    ∃ m : ℝ, 0 < m ∧
      (1 / (1 - δ ^ 2)) * (3 * m / 4) +
          (1 / (1 - δ ^ 2)) * (δ ^ 2 / (1 - δ ^ 2) * (3 * m / 4)) +
          (2 / (1 - δ)) * (m / 4) = (7 / 3 : ℝ) * m ∧
      (1 / (1 - δ ^ 2)) * (3 * m / 4) +
          (1 / (1 - δ ^ 2)) * (δ ^ 2 / (1 - δ ^ 2) * (3 * m / 4)) +
          (2 / (1 - δ)) * (m / 4) ≠ (9 / 4 : ℝ) * m ∧
      (2 * m) / ((7 / 3 : ℝ) * m) = 6 / 7 ∧ (6 / 7 : ℝ) < 8 / 9 :=
  ⟨1, one_pos, by norm_num, by norm_num, by norm_num, by norm_num⟩

end ViolatedConditionDiscussion

end Papers.arxiv_2104_13556

end
