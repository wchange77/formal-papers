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

public import Papers.arxiv_2104_13556.EntropyCalculus

/-!
# Outer-Bound Region $\mathcal{C}^{\mathrm{out}}$ and Converse Proofs (Theorems 1 and 3)

This module formalizes Section III.A (Outer-bound Results, Theorem 1, Symmetric Outer-Bound Region,
Remark 3, and Figures 2–3 sum-rate dominance comparisons) and Section IV (Converse Proof and
Delayed-CSIT Erasure Leakage Inequality, Theorem 3) of Alireza Vahid, *"Topological Content
Delivery with Feedback and Random Receiver Cache"* (`arXiv:2104.13556v1`).

## Main definitions and results

* `Papers.arxiv_2104_13556.rateOfPair`: coordinate accessor mapping a rate pair
  $R = (R_1, R_2) \in \mathbb{R} \times \mathbb{R}$ and user index $i \in \mathrm{Fin}\,2$ to $R_i$.
* `Papers.arxiv_2104_13556.leakageCoeff`: the leakage coefficient
  $\beta_i \triangleq \frac{\epsilon_{\bar{i}}(1 - \delta_{\bar{i}i})}{1 - \delta_{\mathsf{Tx}_i}}$
  (Eq. (13) / `` and Eq. (24) / ``).
* `Papers.arxiv_2104_13556.outerBoundRegion`: the outer-bound capacity region
  $\mathcal{C}^{\mathrm{out}} \subseteq \mathbb{R}^2$ (Eq. (12) / ``).
* `Papers.arxiv_2104_13556.symmOuterBoundRegion`,
  `Papers.arxiv_2104_13556.outerBoundRegion_indepChannelPMF_symm`,
  `Papers.arxiv_2104_13556.remark3_symmOuterBoundRegion_eq_parallelErasureRegion`,
  `Papers.arxiv_2104_13556.figure2_sumRate_dominance_half`: the symmetric outer-bound region
  (Eq. (14) / ``), Remark 3 (``), and the Figure 2
  sum-rate dominance threshold $1 - \delta = \frac{3 - \sqrt{3}}{2}$.
* `Papers.arxiv_2104_13556.DelayedCSITBlockCode.singleSlot_leakage_eq`: the single-slot
  delayed-CSIT erasure leakage identity (Section IV, Eq. (27), lines 429–440).
* `Papers.arxiv_2104_13556.DelayedCSITBlockCode.with_side_info_leakage_bound`: the multi-slot
  leakage inequality with side information (Eq. (29) / ``).
* `Papers.arxiv_2104_13556.DelayedCSITBlockCode.theorem3_leakage_bound`: Theorem 3
  (``, Eq. (26)).
* `Papers.arxiv_2104_13556.theorem1_capacityRegion_subset_outerBoundRegion`: Theorem 1
  (``), proving
  $\mathcal{C} \subseteq \mathcal{C}^{\mathrm{out}}$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2104_13556

/-! ### Leakage coefficient, outer-bound region, symmetric specialization, and Remark 3 -/

section OuterBoundRegion

/-- Coordinate accessor mapping a rate pair $R = (R_1, R_2) \in \mathbb{R} \times \mathbb{R}$ and
user index $i \in \mathrm{Fin}\,2$ to $R_1$ for $i = 0$ and $R_2$ for $i = 1$. -/
def rateOfPair (R : ℝ × ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then R.1 else R.2

/-- Definitional unfolding of `rateOfPair`. -/
lemma rateOfPair_def (R : ℝ × ℝ) (i : Fin 2) :
    rateOfPair R i = if i = 0 then R.1 else R.2 := by rfl

@[simp, grind =] lemma rateOfPair_zero (R : ℝ × ℝ) : rateOfPair R 0 = R.1 := by rfl

@[simp, grind =] lemma rateOfPair_one (R : ℝ × ℝ) : rateOfPair R 1 = R.2 := by rfl

/-- Leakage coefficient $\beta_i \triangleq \frac{\epsilon_{\bar{i}}(1 - \delta_{\bar{i}i})}{1 -
\delta_{\mathsf{Tx}_i}}$ of user $i \in \mathrm{Fin}\,2$
(Eq. (13) / ``). -/
noncomputable def leakageCoeff (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  ε (otherUser i) * (1 - linkErasureProb P_G (otherUser i) i) / (1 - txErasureProb P_G i)

/-- Definitional unfolding of `leakageCoeff`. -/
lemma leakageCoeff_def (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (i : Fin 2) :
    leakageCoeff P_G ε i =
      ε (otherUser i) * (1 - linkErasureProb P_G (otherUser i) i) /
        (1 - txErasureProb P_G i) := by rfl

/-- Explicit formula for $\beta_1 = \frac{\epsilon_2 (1 - \delta_{21})}{1 -
\delta_{\mathsf{Tx}_1}}$ (Eq. (24) / ``). -/
theorem leakageCoeff_zero (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) :
    leakageCoeff P_G ε 0 =
      ε 1 * (1 - linkErasureProb P_G 1 0) / (1 - txErasureProb P_G 0) := by
  rw [leakageCoeff_def, otherUser_zero]

/-- Explicit formula for $\beta_2 = \frac{\epsilon_1 (1 - \delta_{12})}{1 -
\delta_{\mathsf{Tx}_2}}$. -/
theorem leakageCoeff_one (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) :
    leakageCoeff P_G ε 1 =
      ε 0 * (1 - linkErasureProb P_G 0 1) / (1 - txErasureProb P_G 1) := by
  rw [leakageCoeff_def, otherUser_one]

/-- Nonnegativity of $\beta_i$ whenever $\epsilon_{\bar{i}} \ge 0$. -/
theorem leakageCoeff_nonneg (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (i : Fin 2)
    (hε0 : 0 ≤ ε (otherUser i)) :
    0 ≤ leakageCoeff P_G ε i :=
  div_nonneg
    (mul_nonneg hε0 (sub_nonneg.2 (linkErasureProb_le_one P_G (otherUser i) i)))
    (sub_nonneg.2 (txErasureProb_le_one P_G i))

/-- Since $\delta_{\mathsf{Tx}_i} \le \delta_{\bar{i}i}$, we have $\beta_i \le \epsilon_{\bar{i}}$
whenever $\delta_{\mathsf{Tx}_i} < 1$ and $\epsilon_{\bar{i}} \ge 0$. -/
theorem leakageCoeff_le_eps (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (i : Fin 2)
    (hε0 : 0 ≤ ε (otherUser i)) (hTx : txErasureProb P_G i < 1) :
    leakageCoeff P_G ε i ≤ ε (otherUser i) := by
  rw [leakageCoeff_def, div_le_iff₀ (sub_pos.2 hTx)]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (txErasureProb_le_linkErasureProb P_G (otherUser i) i) 1) hε0

/-- Under independent symmetric link erasures $\delta_{ij} = \delta \in [0, 1)$ and symmetric cache
parameters $\epsilon_i = \epsilon$, the leakage coefficient simplifies to
$\beta_i = \frac{\epsilon}{1 + \delta}$ (Eq. (14) / ``). -/
theorem leakageCoeff_indepChannelPMF_symm (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : Fin 2) :
    leakageCoeff
        (indepChannelPMF (fun _ _ ↦ δ) (fun _ _ ↦ hδ0) (fun _ _ ↦ hδ1.le))
        (fun _ ↦ ε) i =
      ε / (1 + δ) := by
  have h1 : 1 - δ ≠ 0 := (sub_pos.2 hδ1).ne'
  rw [leakageCoeff_def, linkErasureProb_indepChannelPMF, txErasureProb_indepChannelPMF,
    show 1 - δ * δ = (1 + δ) * (1 - δ) by ring,
    mul_div_mul_right ε (1 + δ) h1]

/-- Outer-bound region $\mathcal{C}^{\mathrm{out}} \subseteq \mathbb{R}^2$ of Theorem 1
(Eq. (12) / ``):
$0 \le R_i \le 1 - \delta_{ii}$ and
$0 \le \beta_i R_i + R_{\bar{i}} \le 1 - \delta_{\mathsf{Rx}_{\bar{i}}}$ for
$i \in \mathrm{Fin}\,2$. -/
def outerBoundRegion (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ |
    (∀ i : Fin 2, 0 ≤ rateOfPair R i ∧ rateOfPair R i ≤ 1 - linkErasureProb P_G i i) ∧
    (∀ i : Fin 2,
      0 ≤ leakageCoeff P_G ε i * rateOfPair R i + rateOfPair R (otherUser i) ∧
      leakageCoeff P_G ε i * rateOfPair R i + rateOfPair R (otherUser i) ≤
        1 - rxErasureProb P_G (otherUser i))}

/-- Definitional unfolding of `outerBoundRegion`. -/
lemma outerBoundRegion_def (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) :
    outerBoundRegion P_G ε =
      {R : ℝ × ℝ |
        (∀ i : Fin 2, 0 ≤ rateOfPair R i ∧ rateOfPair R i ≤ 1 - linkErasureProb P_G i i) ∧
        (∀ i : Fin 2,
          0 ≤ leakageCoeff P_G ε i * rateOfPair R i + rateOfPair R (otherUser i) ∧
          leakageCoeff P_G ε i * rateOfPair R i + rateOfPair R (otherUser i) ≤
            1 - rxErasureProb P_G (otherUser i))} := by rfl

@[simp, grind =] lemma mem_outerBoundRegion_iff (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (R : ℝ × ℝ) :
    R ∈ outerBoundRegion P_G ε ↔
      (∀ i : Fin 2, 0 ≤ rateOfPair R i ∧ rateOfPair R i ≤ 1 - linkErasureProb P_G i i) ∧
      (∀ i : Fin 2,
        0 ≤ leakageCoeff P_G ε i * rateOfPair R i + rateOfPair R (otherUser i) ∧
        leakageCoeff P_G ε i * rateOfPair R i + rateOfPair R (otherUser i) ≤
          1 - rxErasureProb P_G (otherUser i)) := by rfl

/-- Explicit coordinate characterization of $(R_1, R_2) \in \mathcal{C}^{\mathrm{out}}$ matching
Eq. (12) (``). -/
theorem mem_outerBoundRegion_iff_coords (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (R₁ R₂ : ℝ) :
    (R₁, R₂) ∈ outerBoundRegion P_G ε ↔
      (0 ≤ R₁ ∧ R₁ ≤ 1 - linkErasureProb P_G 0 0) ∧
      (0 ≤ R₂ ∧ R₂ ≤ 1 - linkErasureProb P_G 1 1) ∧
      (0 ≤ leakageCoeff P_G ε 0 * R₁ + R₂ ∧
        leakageCoeff P_G ε 0 * R₁ + R₂ ≤ 1 - rxErasureProb P_G 1) ∧
      (0 ≤ leakageCoeff P_G ε 1 * R₂ + R₁ ∧
        leakageCoeff P_G ε 1 * R₂ + R₁ ≤ 1 - rxErasureProb P_G 0) := by
  rw [mem_outerBoundRegion_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp [and_assoc]

/-- The origin $(0, 0)$ always belongs to $\mathcal{C}^{\mathrm{out}}$. -/
theorem zero_mem_outerBoundRegion (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) :
    (0, 0) ∈ outerBoundRegion P_G ε := by
  rw [mem_outerBoundRegion_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;>
    simp [linkErasureProb_le_one, rxErasureProb_le_one]

/-- The outer-bound region $\mathcal{C}^{\mathrm{out}}$ is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_outerBoundRegion (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) :
    IsClosed (outerBoundRegion P_G ε) := by
  have hrate : ∀ i : Fin 2, Continuous (fun R : ℝ × ℝ ↦ rateOfPair R i) := fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  rw [outerBoundRegion_def, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (isClosed_iInter fun i ↦ ?_)
  · rw [Set.ofPred_and]
    exact IsClosed.inter
      (isClosed_le continuous_const (hrate i))
      (isClosed_le (hrate i) continuous_const)
  · rw [Set.ofPred_and]
    have hlin : Continuous (fun R : ℝ × ℝ ↦
        leakageCoeff P_G ε i * rateOfPair R i + rateOfPair R (otherUser i)) :=
      (continuous_const.mul (hrate i)).add (hrate (otherUser i))
    exact IsClosed.inter
      (isClosed_le continuous_const hlin)
      (isClosed_le hlin continuous_const)

/-- The outer-bound region $\mathcal{C}^{\mathrm{out}}$ is a convex subset of $\mathbb{R}^2$. -/
theorem convex_outerBoundRegion (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) :
    Convex ℝ (outerBoundRegion P_G ε) := by
  intro R₁ hR₁ R₂ hR₂ a b ha hb hab
  have hrate : ∀ i : Fin 2,
      rateOfPair (a • R₁ + b • R₂) i = a * rateOfPair R₁ i + b * rateOfPair R₂ i := fun i ↦ by
    fin_cases i <;> rfl
  rw [mem_outerBoundRegion_iff] at hR₁ hR₂ ⊢
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [hrate i]
    exact add_nonneg (mul_nonneg ha (hR₁.1 i).1) (mul_nonneg hb (hR₂.1 i).1)
  · rw [hrate i]
    calc
      a * rateOfPair R₁ i + b * rateOfPair R₂ i
        ≤ a * (1 - linkErasureProb P_G i i) + b * (1 - linkErasureProb P_G i i) :=
        add_le_add (mul_le_mul_of_nonneg_left (hR₁.1 i).2 ha)
          (mul_le_mul_of_nonneg_left (hR₂.1 i).2 hb)
      _ = (a + b) * (1 - linkErasureProb P_G i i) := by ring
      _ = 1 - linkErasureProb P_G i i := by rw [hab, one_mul]
  · rw [hrate i, hrate (otherUser i),
      show leakageCoeff P_G ε i * (a * rateOfPair R₁ i + b * rateOfPair R₂ i) +
          (a * rateOfPair R₁ (otherUser i) + b * rateOfPair R₂ (otherUser i)) =
        a * (leakageCoeff P_G ε i * rateOfPair R₁ i + rateOfPair R₁ (otherUser i)) +
          b * (leakageCoeff P_G ε i * rateOfPair R₂ i + rateOfPair R₂ (otherUser i)) by ring]
    exact add_nonneg (mul_nonneg ha (hR₁.2 i).1) (mul_nonneg hb (hR₂.2 i).1)
  · rw [hrate i, hrate (otherUser i),
      show leakageCoeff P_G ε i * (a * rateOfPair R₁ i + b * rateOfPair R₂ i) +
          (a * rateOfPair R₁ (otherUser i) + b * rateOfPair R₂ (otherUser i)) =
        a * (leakageCoeff P_G ε i * rateOfPair R₁ i + rateOfPair R₁ (otherUser i)) +
          b * (leakageCoeff P_G ε i * rateOfPair R₂ i + rateOfPair R₂ (otherUser i)) by ring]
    calc
      a * (leakageCoeff P_G ε i * rateOfPair R₁ i + rateOfPair R₁ (otherUser i)) +
          b * (leakageCoeff P_G ε i * rateOfPair R₂ i + rateOfPair R₂ (otherUser i))
        ≤ a * (1 - rxErasureProb P_G (otherUser i)) +
          b * (1 - rxErasureProb P_G (otherUser i)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hR₁.2 i).2 ha)
          (mul_le_mul_of_nonneg_left (hR₂.2 i).2 hb)
      _ = (a + b) * (1 - rxErasureProb P_G (otherUser i)) := by ring
      _ = 1 - rxErasureProb P_G (otherUser i) := by rw [hab, one_mul]

/-- Symmetric outer-bound region (Eq. (14) / `` and Eq. (17) /
``):
$0 \le R_i \le 1 - \delta$ and
$0 \le \frac{\epsilon}{1 + \delta} R_i + R_{\bar{i}} \le 1 - \delta^2$ for $i \in \mathrm{Fin}\,2$.
-/
def symmOuterBoundRegion (δ ε : ℝ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ |
    (∀ i : Fin 2, 0 ≤ rateOfPair R i ∧ rateOfPair R i ≤ 1 - δ) ∧
    (∀ i : Fin 2,
      0 ≤ (ε / (1 + δ)) * rateOfPair R i + rateOfPair R (otherUser i) ∧
      (ε / (1 + δ)) * rateOfPair R i + rateOfPair R (otherUser i) ≤ 1 - δ ^ 2)}

/-- Definitional unfolding of `symmOuterBoundRegion`. -/
lemma symmOuterBoundRegion_def (δ ε : ℝ) :
    symmOuterBoundRegion δ ε =
      {R : ℝ × ℝ |
        (∀ i : Fin 2, 0 ≤ rateOfPair R i ∧ rateOfPair R i ≤ 1 - δ) ∧
        (∀ i : Fin 2,
          0 ≤ (ε / (1 + δ)) * rateOfPair R i + rateOfPair R (otherUser i) ∧
          (ε / (1 + δ)) * rateOfPair R i + rateOfPair R (otherUser i) ≤ 1 - δ ^ 2)} := by rfl

@[simp, grind =] lemma mem_symmOuterBoundRegion_iff (δ ε : ℝ) (R : ℝ × ℝ) :
    R ∈ symmOuterBoundRegion δ ε ↔
      (∀ i : Fin 2, 0 ≤ rateOfPair R i ∧ rateOfPair R i ≤ 1 - δ) ∧
      (∀ i : Fin 2,
        0 ≤ (ε / (1 + δ)) * rateOfPair R i + rateOfPair R (otherUser i) ∧
        (ε / (1 + δ)) * rateOfPair R i + rateOfPair R (otherUser i) ≤ 1 - δ ^ 2) := by rfl

/-- Specialization of $\mathcal{C}^{\mathrm{out}}$ to independent symmetric link erasures
$\delta_{ij} = \delta \in [0, 1)$ and $\epsilon_i = \epsilon$ yields `symmOuterBoundRegion δ ε`
(Eq. (14) / ``). -/
theorem outerBoundRegion_indepChannelPMF_symm (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    outerBoundRegion
        (indepChannelPMF (fun _ _ ↦ δ) (fun _ _ ↦ hδ0) (fun _ _ ↦ hδ1.le))
        (fun _ ↦ ε) =
      symmOuterBoundRegion δ ε := by
  ext R
  simp only [mem_outerBoundRegion_iff, mem_symmOuterBoundRegion_iff,
    linkErasureProb_indepChannelPMF, rxErasureProb_indepChannelPMF,
    leakageCoeff_indepChannelPMF_symm δ ε hδ0 hδ1, sq]

/-- Capacity region $\{ (R_1, R_2) \mid 0 \le R_i \le 1 - \delta \}$ of two parallel non-interfering
point-to-point erasure channels with erasure probability $\delta$ (Remark 3 /
``). -/
def parallelErasureRegion (δ : ℝ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ | ∀ i : Fin 2, 0 ≤ rateOfPair R i ∧ rateOfPair R i ≤ 1 - δ}

/-- Definitional unfolding of `parallelErasureRegion`. -/
lemma parallelErasureRegion_def (δ : ℝ) :
    parallelErasureRegion δ =
      {R : ℝ × ℝ | ∀ i : Fin 2, 0 ≤ rateOfPair R i ∧ rateOfPair R i ≤ 1 - δ} := by rfl

@[simp, grind =] lemma mem_parallelErasureRegion_iff (δ : ℝ) (R : ℝ × ℝ) :
    R ∈ parallelErasureRegion δ ↔
      ∀ i : Fin 2, 0 ≤ rateOfPair R i ∧ rateOfPair R i ≤ 1 - δ := by rfl

/-- **Remark 3 (``, lines 263–266)**: When $0 \le \delta \le 1$,
$0 \le \epsilon$, and $\epsilon \le \delta(1 + \delta)$, the symmetric outer-bound region
`\eqref{Eq:RegionSym}` simplifies to the parallel non-interfering erasure capacity region
$0 \le R_i \le 1 - \delta$. -/
theorem remark3_symmOuterBoundRegion_eq_parallelErasureRegion (δ ε : ℝ)
    (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε) (hε : ε ≤ δ * (1 + δ)) :
    symmOuterBoundRegion δ ε = parallelErasureRegion δ := by
  have h1δ : 0 < 1 + δ := by linarith
  have hdiv : ε / (1 + δ) ≤ δ := (div_le_iff₀ h1δ).2 hε
  have hdiv_nonneg : 0 ≤ ε / (1 + δ) := div_nonneg hε0 h1δ.le
  ext R
  rw [mem_symmOuterBoundRegion_iff, mem_parallelErasureRegion_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ ⟨?_, ?_⟩⟩⟩
  · exact add_nonneg (mul_nonneg hdiv_nonneg (h i).1) (h (otherUser i)).1
  · calc
      (ε / (1 + δ)) * rateOfPair R i + rateOfPair R (otherUser i)
        ≤ δ * (1 - δ) + (1 - δ) :=
        add_le_add (mul_le_mul hdiv (h i).2 (h i).1 hδ0) (h (otherUser i)).2
      _ = 1 - δ ^ 2 := by ring

/-- Concrete numerical instance from Remark 3 (``, line 265): when
$\delta = 1/2$ and $0 \le \epsilon \le 3/4$, `symmOuterBoundRegion (1 / 2) ε` is given by
$0 \le R_i \le 1/2$. -/
theorem remark3_half_threeQuarters_example (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 3 / 4) :
    symmOuterBoundRegion (1 / 2) ε =
      {R : ℝ × ℝ | (0 ≤ R.1 ∧ R.1 ≤ 1 / 2) ∧ (0 ≤ R.2 ∧ R.2 ≤ 1 / 2)} := by
  rw [remark3_symmOuterBoundRegion_eq_parallelErasureRegion (1 / 2) ε (by norm_num)
    hε0 (by linarith)]
  ext ⟨R₁, R₂⟩
  rw [mem_parallelErasureRegion_iff, Fin.forall_fin_two]
  norm_num

/-- Concrete numerical instance from Section III.A (Figure 3 discussion, line 292): when
$\delta = 1/4$ and $0 \le \epsilon \le 5/16 = \delta(1 + \delta)$,
`symmOuterBoundRegion (1 / 4) ε` is given by $0 \le R_i \le 3/4$. -/
theorem figure3_quarter_threshold (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 5 / 16) :
    symmOuterBoundRegion (1 / 4) ε =
      {R : ℝ × ℝ | (0 ≤ R.1 ∧ R.1 ≤ 3 / 4) ∧ (0 ≤ R.2 ∧ R.2 ≤ 3 / 4)} := by
  rw [remark3_symmOuterBoundRegion_eq_parallelErasureRegion (1 / 4) ε (by norm_num)
    hε0 (by linarith)]
  ext ⟨R₁, R₂⟩
  rw [mem_parallelErasureRegion_iff, Fin.forall_fin_two]
  norm_num

/-- **General symmetric sum-rate dominance comparison (Section III.A, Remark 3 and Eq. (15) /
``)**:
For $\delta \in [0, 1)$ and $\epsilon \in \mathbb{R}$, the sum-rate bound
$\frac{2(1 + \delta)(1 - \delta^2)}{1 + \delta + \epsilon}$ obtained by intersecting Eq. (15) is at
least the parallel non-interfering sum-rate bound $2(1 - \delta)$ (so the parallel bound is
dominant) if and only if $\epsilon \le \delta(1 + \delta)$ (assuming $1 + \delta + \epsilon > 0$).
-/
theorem sumRate_parallel_dominant_iff (δ ε : ℝ) (hδ1 : δ < 1) (hden : 0 < 1 + δ + ε) :
    2 * (1 - δ) ≤ 2 * (1 + δ) * (1 - δ ^ 2) / (1 + δ + ε) ↔
      ε ≤ δ * (1 + δ) := by
  have h1pos : 0 < 1 - δ := sub_pos.2 hδ1
  rw [le_div_iff₀ hden,
    show 2 * (1 + δ) * (1 - δ ^ 2) = 2 * (1 - δ) * (1 + δ) ^ 2 by ring,
    mul_le_mul_iff_right₀ (mul_pos zero_lt_two h1pos)]
  constructor <;> intro h <;> nlinarith

/-- **Figure 2 sum-rate dominance comparison for $\epsilon = 1/2$ (Section III.A, line 281, Eq. (15)
/ ``)**:
For $\epsilon = 1/2$ and $\delta \in [0, 1)$, the sum-rate bound
$\frac{2(1 + \delta)(1 - \delta^2)}{1 + \delta + 1/2}$ obtained by intersecting Eq. (15) is at
least the parallel non-interfering sum-rate bound $2(1 - \delta)$ (so the parallel bound is
dominant) if and only if $\frac{-1 + \sqrt{3}}{2} \le \delta$, or equivalently
$1 - \delta \le \frac{3 - \sqrt{3}}{2}$. -/
theorem figure2_sumRate_dominance_half (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    2 * (1 - δ) ≤ 2 * (1 + δ) * (1 - δ ^ 2) / (1 + δ + 1 / 2) ↔
      1 - δ ≤ (3 - Real.sqrt 3) / 2 := by
  have hden : 0 < 1 + δ + 1 / 2 := by linarith
  rw [sumRate_parallel_dominant_iff δ (1 / 2) hδ1 hden]
  have hquad : (1 / 2 ≤ δ * (1 + δ)) ↔ (Real.sqrt 3 / 2) ^ 2 ≤ (δ + 1 / 2) ^ 2 := by
    have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h34]
    constructor <;> intro h <;> nlinarith
  rw [hquad, sq_le_sq,
    abs_of_pos (div_pos (Real.sqrt_pos.2 (by norm_num)) zero_lt_two),
    abs_of_pos (by linarith)]
  constructor <;> intro h <;> linarith

/-- **Counterexample to the unadjusted prose inequality $(1 - \delta) \le (-1 + \sqrt{3})/2$ at
line 281 of `arXiv:2104.13556v1`**:
At $\delta = 1/2 \in [0, 1)$ and $\epsilon = 1/2$, the active-link probability is
$1 - \delta = 1/2 > \frac{-1 + \sqrt{3}}{2} \approx 0.366$, yet the parallel non-interfering
sum-rate bound $2(1 - \delta) = 1$ is strictly smaller than the Eq. (15) sum-rate bound
$\frac{2(1 + \delta)(1 - \delta^2)}{1 + \delta + 1/2} = \frac{9}{8}$ (consistent with Remark 3 and
the plotted intersection at $1 - \delta = \frac{3 - \sqrt{3}}{2} \approx 0.634$ in Figure 2). -/
theorem figure2_sumRate_dominance_half_counterexample :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      (-1 + Real.sqrt 3) / 2 < 1 - δ ∧
      2 * (1 - δ) < 2 * (1 + δ) * (1 - δ ^ 2) / (1 + δ + 1 / 2) := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_, by norm_num⟩
  have hsqrt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end OuterBoundRegion

/-! ### Section IV: Converse proof of Theorem 3 (`THM:Leakage_BIC`) and Theorem 1 -/

namespace DelayedCSITBlockCode

section ConverseProof

variable {n : ℕ} {m : Fin 2 → ℕ}

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> [exact False.elim (hx rfl); rfl]

/-- **Single-slot delayed-CSIT erasure leakage identity (Section IV)**:
At each slot $t \in \mathrm{Fin}\,n$, conditioned on the past received signals
$(Y_1^{t-1}, Y_2^{t-1})$, side information $W_{i|\bar{i}}$, message $W_{\bar{i}}$, cache mask
$E_i$, and the full channel state sequence $G^n$, the conditional entropies of $Y_{\bar{i}}[t]$
and $(Y_i[t], Y_{\bar{i}}[t])$ satisfy
$$(1 - \delta_{\mathsf{Tx}_i}) H_2(Y_{\bar{i}}[t] \mid Y_i^{t-1}, Y_{\bar{i}}^{t-1},
  W_{i|\bar{i}}, W_{\bar{i}}, E_i, G^n) =
  (1 - \delta_{\bar{i}i}) H_2(Y_i[t], Y_{\bar{i}}[t] \mid Y_i^{t-1}, Y_{\bar{i}}^{t-1},
  W_{i|\bar{i}}, W_{\bar{i}}, E_i, G^n).$$ -/
theorem singleSlot_leakage_eq (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) (t : Fin n) :
    (1 - txErasureProb P_G i) *
        rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
          (fun ω ↦ code.rxSignal ω (otherUser i) t)
          (fun ω ↦ (fun s : Fin t.val ↦
              (code.rxSignal ω i ⟨s.val, s.isLt.trans t.isLt⟩,
               code.rxSignal ω (otherUser i) ⟨s.val, s.isLt.trans t.isLt⟩),
            (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2))) =
      (1 - linkErasureProb P_G (otherUser i) i) *
        rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
          (fun ω ↦ (code.rxSignal ω i t, code.rxSignal ω (otherUser i) t))
          (fun ω ↦ (fun s : Fin t.val ↦
              (code.rxSignal ω i ⟨s.val, s.isLt.trans t.isLt⟩,
               code.rxSignal ω (otherUser i) ⟨s.val, s.isLt.trans t.isLt⟩),
            (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2))) := by
  classical
  let p := codeJointPMF P_G ε hε0 hε1 n m
  let Q := codeJointPMFExcept P_G ε hε0 hε1 t m
  let e := splitSlotEquiv (n := n) (m := m) t
  let Z : CodeSampleExcept n t m →
      (Fin t.val → ZMod 2 × ZMod 2) ×
        (Fin (m i) → Option (ZMod 2)) × (Fin (m (otherUser i)) → ZMod 2) ×
        (Fin (m (otherUser i)) → ZMod 2) × ({s : Fin n // s ≠ t} → ChannelState) :=
    fun ω₀ ↦ (fun s ↦ (code.rxSignalExcept ω₀ i s, code.rxSignalExcept ω₀ (otherUser i) s),
      (cacheOutput (ω₀.2.1 i) (ω₀.1 i), ω₀.1 (otherUser i), ω₀.2.1 (otherUser i), ω₀.2.2))
  let eCond : ((Fin t.val → ZMod 2 × ZMod 2) ×
      ((Fin (m i) → Option (ZMod 2)) × (Fin (m (otherUser i)) → ZMod 2) ×
        (Fin (m (otherUser i)) → ZMod 2) × (Fin n → ChannelState))) ≃
      ((Fin t.val → ZMod 2 × ZMod 2) ×
        (Fin (m i) → Option (ZMod 2)) × (Fin (m (otherUser i)) → ZMod 2) ×
        (Fin (m (otherUser i)) → ZMod 2) × ({s : Fin n // s ≠ t} → ChannelState)) ×
        ChannelState :=
    { toFun := fun ⟨y_prev, ci, w_other, e_other, G⟩ ↦
        ((y_prev, ci, w_other, e_other, fun s ↦ G s.1), G t)
      invFun := fun ⟨⟨y_prev, ci, w_other, e_other, G_ne⟩, g_t⟩ ↦
        (y_prev, ci, w_other, e_other, fun s ↦ if h : s = t then g_t else G_ne ⟨s, h⟩)
      left_inv := fun ⟨y_prev, ci, w_other, e_other, G⟩ ↦ by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
        funext s; by_cases hs : s = t <;> simp [hs]
      right_inv := fun ⟨⟨y_prev, ci, w_other, e_other, G_ne⟩, g_t⟩ ↦ by
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))) (by simp)
        funext ⟨s, hs⟩; simp [hs] }
  let X_i : CodeSampleExcept n t m → ZMod 2 :=
    fun ω₀ ↦ code.txSignalExcept ω₀ i t le_rfl
  let x_other_of_Z : ((Fin t.val → ZMod 2 × ZMod 2) ×
      (Fin (m i) → Option (ZMod 2)) × (Fin (m (otherUser i)) → ZMod 2) ×
      (Fin (m (otherUser i)) → ZMod 2) × ({s : Fin n // s ≠ t} → ChannelState)) → ZMod 2 :=
    fun z ↦ code.encode (otherUser i) t z.2.2.1 z.2.2.2.1
      (fun r ↦ z.2.2.2.2 ⟨⟨r.val, r.isLt.trans t.isLt⟩, Fin.ne_of_lt r.isLt⟩)
  have hx_other : ∀ ω₀, code.txSignalExcept ω₀ (otherUser i) t le_rfl = x_other_of_Z (Z ω₀) :=
    fun ω₀ ↦ by rw [txSignalExcept_def, causalPrefixExcept_def]
  let F_rx : CodeSampleExcept n t m × ChannelState → ZMod 2 :=
    fun ⟨ω₀, g⟩ ↦
      g (otherUser i) i * X_i ω₀ +
        g (otherUser i) (otherUser i) * x_other_of_Z (Z ω₀)
  let F_both : CodeSampleExcept n t m × ChannelState → ZMod 2 × ZMod 2 :=
    fun ⟨ω₀, g⟩ ↦
      (g i i * X_i ω₀ + g i (otherUser i) * x_other_of_Z (Z ω₀),
       g (otherUser i) i * X_i ω₀ + g (otherUser i) (otherUser i) * x_other_of_Z (Z ω₀))
  have hcond_eq : ∀ ω : CodeSample n m,
      eCond (fun s : Fin t.val ↦
          (code.rxSignal ω i ⟨s.val, s.isLt.trans t.isLt⟩,
           code.rxSignal ω (otherUser i) ⟨s.val, s.isLt.trans t.isLt⟩),
        (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) =
      (Z (e.symm ω).1, (e.symm ω).2) := fun ω ↦ by
    obtain ⟨⟨ω₀, g⟩, rfl⟩ := e.surjective ω
    rw [e.symm_apply_apply]
    dsimp only [e, eCond, Z]
    simp only [rxSignal_splitSlotEquiv_lt]
    simp only [cacheSideInfo_def, splitSlotEquiv_apply]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))) (by simp)
    funext ⟨s, hs⟩
    simp [hs]
  have hFrx_eq : ∀ ω : CodeSample n m,
      code.rxSignal ω (otherUser i) t = F_rx (e.symm ω) := fun ω ↦ by
    obtain ⟨⟨ω₀, g⟩, rfl⟩ := e.surjective ω
    rw [e.symm_apply_apply]
    dsimp only [e, F_rx, X_i]
    rw [rxSignal_splitSlotEquiv_self, receivedSignal_def, ← hx_other,
      otherUser_otherUser, add_comm]
  have hFboth_eq : ∀ ω : CodeSample n m,
      (code.rxSignal ω i t, code.rxSignal ω (otherUser i) t) = F_both (e.symm ω) := fun ω ↦ by
    obtain ⟨⟨ω₀, g⟩, rfl⟩ := e.surjective ω
    rw [e.symm_apply_apply]
    dsimp only [e, F_both, X_i]
    rw [rxSignal_splitSlotEquiv_self, rxSignal_splitSlotEquiv_self,
      receivedSignal_def, receivedSignal_def, ← hx_other, otherUser_otherUser]
    exact Prod.ext rfl (add_comm _ _)
  have h1 : rvCondEntropy2 p
      (fun ω ↦ code.rxSignal ω (otherUser i) t)
      (fun ω ↦ (fun s : Fin t.val ↦
          (code.rxSignal ω i ⟨s.val, s.isLt.trans t.isLt⟩,
           code.rxSignal ω (otherUser i) ⟨s.val, s.isLt.trans t.isLt⟩),
        (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2))) =
      (1 - linkErasureProb P_G (otherUser i) i) * rvCondEntropy2 Q X_i Z := by
    rw [← rvCondEntropy2_comp_equiv_right p _ _ eCond,
      show (fun ω ↦ code.rxSignal ω (otherUser i) t) = (fun ω ↦ F_rx (e.symm ω)) from
        funext hFrx_eq,
      show (fun ω ↦ eCond _) = (fun ω ↦ (Z (e.symm ω).1, (e.symm ω).2)) from
        funext hcond_eq,
      rvCondEntropy2_of_prod_equiv p Q P_G e
        (codeJointPMF_splitSlotEquiv P_G ε hε0 hε1 t m) F_rx Z]
    have hfiber : ∀ g : ChannelState,
        rvCondEntropy2 Q (fun ω₀ ↦ F_rx (ω₀, g)) Z =
          if g (otherUser i) i ≠ 0 then rvCondEntropy2 Q X_i Z else 0 := fun g ↦ by
      by_cases hg : g (otherUser i) i = 0
      · simp only [hg, ne_eq, not_true_eq_false, ↓reduceIte]
        exact rvCondEntropy2_eq_zero_of_factor Q _ Z
          (fun z ↦ g (otherUser i) (otherUser i) * x_other_of_Z z)
          (fun ω₀ ↦ by dsimp only [F_rx]; rw [hg, zero_mul, zero_add])
      · simp only [hg, ne_eq, not_false_eq_true, ↓reduceIte]
        have hg1 : g (otherUser i) i = 1 := zmod2_eq_one_of_ne_zero hg
        have hinj : Function.Injective
            (fun xz : ZMod 2 × _ ↦ (xz.1 + g (otherUser i) (otherUser i) * x_other_of_Z xz.2,
              xz.2)) := fun ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨h1, rfl⟩
          exact Prod.ext (add_right_cancel h1) rfl
        have hmap : Q.map (fun ω₀ ↦ (F_rx (ω₀, g), Z ω₀)) =
            (Q.map (fun ω₀ ↦ (X_i ω₀, Z ω₀))).map
              (fun xz ↦ (xz.1 + g (otherUser i) (otherUser i) * x_other_of_Z xz.2, xz.2)) := by
          rw [PMF.map_comp]; congr 1; funext ω₀
          dsimp only [Function.comp_apply, F_rx]
          rw [hg1, one_mul]
        rw [rvCondEntropy2_def, rvCondEntropy2_def, rvEntropy2_def, hmap,
          pmfEntropy2_map_of_injective _ hinj, ← rvEntropy2_def]
    simp_rw [hfiber, mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul,
      one_sub_linkErasureProb_eq]
  have h2 : rvCondEntropy2 p
      (fun ω ↦ (code.rxSignal ω i t, code.rxSignal ω (otherUser i) t))
      (fun ω ↦ (fun s : Fin t.val ↦
          (code.rxSignal ω i ⟨s.val, s.isLt.trans t.isLt⟩,
           code.rxSignal ω (otherUser i) ⟨s.val, s.isLt.trans t.isLt⟩),
        (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2))) =
      (1 - txErasureProb P_G i) * rvCondEntropy2 Q X_i Z := by
    rw [← rvCondEntropy2_comp_equiv_right p _ _ eCond,
      show (fun ω ↦ (code.rxSignal ω i t, code.rxSignal ω (otherUser i) t)) =
        (fun ω ↦ F_both (e.symm ω)) from funext hFboth_eq,
      show (fun ω ↦ eCond _) = (fun ω ↦ (Z (e.symm ω).1, (e.symm ω).2)) from
        funext hcond_eq,
      rvCondEntropy2_of_prod_equiv p Q P_G e
        (codeJointPMF_splitSlotEquiv P_G ε hε0 hε1 t m) F_both Z]
    have hfiber : ∀ g : ChannelState,
        rvCondEntropy2 Q (fun ω₀ ↦ F_both (ω₀, g)) Z =
          if ¬(g 0 i = 0 ∧ g 1 i = 0) then rvCondEntropy2 Q X_i Z else 0 := fun g ↦ by
      by_cases hg : g 0 i = 0 ∧ g 1 i = 0
      · simp only [hg, and_self, not_true_eq_false, ↓reduceIte]
        have hg_i : g i i = 0 := by fin_cases i <;> [exact hg.1; exact hg.2]
        have hg_o : g (otherUser i) i = 0 := by
          fin_cases i
          · simpa [otherUser_zero] using hg.2
          · simpa [otherUser_one] using hg.1
        exact rvCondEntropy2_eq_zero_of_factor Q _ Z
          (fun z ↦ (g i (otherUser i) * x_other_of_Z z,
            g (otherUser i) (otherUser i) * x_other_of_Z z))
          (fun ω₀ ↦ by dsimp only [F_both]; rw [hg_i, hg_o, zero_mul, zero_add, zero_add])
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        have hinj : Function.Injective
            (fun xz : ZMod 2 × _ ↦
              ((g i i * xz.1 + g i (otherUser i) * x_other_of_Z xz.2,
                g (otherUser i) i * xz.1 + g (otherUser i) (otherUser i) * x_other_of_Z xz.2),
               xz.2)) := fun ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨h1, h2⟩, rfl⟩
          have h1' := add_right_cancel h1
          have h2' := add_right_cancel h2
          by_cases hgi : g i i = 0
          · have hgo : g (otherUser i) i ≠ 0 := fun hgo ↦ hg <| by
              fin_cases i
              · exact ⟨hgi, by simpa using hgo⟩
              · exact ⟨by simpa using hgo, hgi⟩
            have hgo1 : g (otherUser i) i = 1 := zmod2_eq_one_of_ne_zero hgo
            rw [hgo1, one_mul, one_mul] at h2'
            exact Prod.ext h2' rfl
          · have hgi1 : g i i = 1 := zmod2_eq_one_of_ne_zero hgi
            rw [hgi1, one_mul, one_mul] at h1'
            exact Prod.ext h1' rfl
        have hmap : Q.map (fun ω₀ ↦ (F_both (ω₀, g), Z ω₀)) =
            (Q.map (fun ω₀ ↦ (X_i ω₀, Z ω₀))).map
              (fun xz ↦
                ((g i i * xz.1 + g i (otherUser i) * x_other_of_Z xz.2,
                  g (otherUser i) i * xz.1 + g (otherUser i) (otherUser i) * x_other_of_Z xz.2),
                 xz.2)) := by
          rw [PMF.map_comp]; rfl
        rw [rvCondEntropy2_def, rvCondEntropy2_def, rvEntropy2_def, hmap,
          pmfEntropy2_map_of_injective _ hinj, ← rvEntropy2_def]
    simp_rw [hfiber, mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul,
      one_sub_txErasureProb_eq]
  change (1 - txErasureProb P_G i) * rvCondEntropy2 p _ _ =
    (1 - linkErasureProb P_G (otherUser i) i) * rvCondEntropy2 p _ _
  rw [h1, h2]
  ring

/-- **Multi-slot leakage inequality with side information (``)**:
Summing the single-slot delayed-CSIT leakage inequality over $t = 1, \dots, n$ yields
$$(1 - \delta_{\mathsf{Tx}_i}) H_2(Y_{\bar{i}}^n \mid W_{i|\bar{i}}, W_{\bar{i}}, E_i, G^n) \ge
  (1 - \delta_{\bar{i}i}) H_2(Y_i^n \mid W_{i|\bar{i}}, W_{\bar{i}}, E_i, G^n).$$ -/
theorem with_side_info_leakage_bound (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    (1 - linkErasureProb P_G (otherUser i) i) *
        rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
          (fun ω ↦ code.rxTrajectory ω i)
          (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) ≤
      (1 - txErasureProb P_G i) *
        rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
          (fun ω ↦ code.rxTrajectory ω (otherUser i))
          (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) := by
  let p := codeJointPMF P_G ε hε0 hε1 n m
  let W : CodeSample n m →
      (Fin (m i) → Option (ZMod 2)) × (Fin (m (otherUser i)) → ZMod 2) ×
        (Fin (m (otherUser i)) → ZMod 2) × (Fin n → ChannelState) :=
    fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)
  have hrx_i : (fun ω ↦ code.rxTrajectory ω i) = (fun ω t ↦ code.rxSignal ω i t) :=
    funext fun ω ↦ code.rxTrajectory_def ω i
  have hrx_o : (fun ω ↦ code.rxTrajectory ω (otherUser i)) =
      (fun ω t ↦ code.rxSignal ω (otherUser i) t) :=
    funext fun ω ↦ code.rxTrajectory_def ω (otherUser i)
  have hle_joint : rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω i) W ≤
      rvCondEntropy2 p
        (fun ω t ↦ (code.rxSignal ω i t, code.rxSignal ω (otherUser i) t)) W := by
    let ePi : (Fin n → ZMod 2 × ZMod 2) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
      { toFun := fun f ↦ (fun t ↦ (f t).1, fun t ↦ (f t).2)
        invFun := fun q t ↦ (q.1 t, q.2 t)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← rvCondEntropy2_comp_equiv_left p _ W ePi, hrx_i]
    exact rvCondEntropy2_le_prod_left_fst p
      (fun ω t ↦ code.rxSignal ω i t) (fun ω t ↦ code.rxSignal ω (otherUser i) t) W
  have hpi_other := rvCondEntropy2_pi_fin p
    (fun t ω ↦ code.rxSignal ω (otherUser i) t) W
  have hpi_both := rvCondEntropy2_pi_fin p
    (fun t ω ↦ (code.rxSignal ω i t, code.rxSignal ω (otherUser i) t)) W
  have hslot_le : ∀ t : Fin n,
      (1 - linkErasureProb P_G (otherUser i) i) *
        rvCondEntropy2 p
          (fun ω ↦ (code.rxSignal ω i t, code.rxSignal ω (otherUser i) t))
          (fun ω ↦ (fun s : Fin t.val ↦
              (code.rxSignal ω i ⟨s.val, s.isLt.trans t.isLt⟩,
               code.rxSignal ω (otherUser i) ⟨s.val, s.isLt.trans t.isLt⟩), W ω)) ≤
      (1 - txErasureProb P_G i) *
        rvCondEntropy2 p
          (fun ω ↦ code.rxSignal ω (otherUser i) t)
          (fun ω ↦ (fun s : Fin t.val ↦
              code.rxSignal ω (otherUser i) ⟨s.val, s.isLt.trans t.isLt⟩, W ω)) := fun t ↦ by
    rw [← code.singleSlot_leakage_eq P_G ε hε0 hε1 i t]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (txErasureProb_le_one P_G i))
    exact rvCondEntropy2_le_comp_right p
      (fun ω ↦ code.rxSignal ω (otherUser i) t)
      (fun ω ↦ (fun s : Fin t.val ↦
          (code.rxSignal ω i ⟨s.val, s.isLt.trans t.isLt⟩,
           code.rxSignal ω (otherUser i) ⟨s.val, s.isLt.trans t.isLt⟩), W ω))
      (fun z ↦ (fun s ↦ (z.1 s).2, z.2))
  calc
    (1 - linkErasureProb P_G (otherUser i) i) *
        rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω i) W
      ≤ (1 - linkErasureProb P_G (otherUser i) i) *
        rvCondEntropy2 p
          (fun ω t ↦ (code.rxSignal ω i t, code.rxSignal ω (otherUser i) t)) W :=
      mul_le_mul_of_nonneg_left hle_joint
        (sub_nonneg.2 (linkErasureProb_le_one P_G (otherUser i) i))
    _ = ∑ t : Fin n,
        (1 - linkErasureProb P_G (otherUser i) i) *
          rvCondEntropy2 p
            (fun ω ↦ (code.rxSignal ω i t, code.rxSignal ω (otherUser i) t))
            (fun ω ↦ (fun s : Fin t.val ↦
                (code.rxSignal ω i ⟨s.val, s.isLt.trans t.isLt⟩,
                 code.rxSignal ω (otherUser i) ⟨s.val, s.isLt.trans t.isLt⟩), W ω)) := by
      rw [hpi_both, Finset.mul_sum]
    _ ≤ ∑ t : Fin n,
        (1 - txErasureProb P_G i) *
          rvCondEntropy2 p
            (fun ω ↦ code.rxSignal ω (otherUser i) t)
            (fun ω ↦ (fun s : Fin t.val ↦
                code.rxSignal ω (otherUser i) ⟨s.val, s.isLt.trans t.isLt⟩, W ω)) :=
      Finset.sum_le_sum fun t _ ↦ hslot_le t
    _ = (1 - txErasureProb P_G i) *
        rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω (otherUser i)) W := by
      rw [← Finset.mul_sum, ← hpi_other, hrx_o]

/-- **Theorem 3 (``, Eq. (26))**:
For any delayed-CSIT block code `code : DelayedCSITBlockCode n m`, channel state distribution
`P_G`, and cache erasure parameters `ε : Fin 2 → ℝ` in `[0, 1]`,
$$\beta_i H_2(Y_i^n \mid W_{\bar{i}}, E_2, E_1, G^n) \le
  H_2(Y_{\bar{i}}^n \mid W_{i|\bar{i}}, W_{\bar{i}}, E_i, G^n) + (1 + \lambda_{i,n} m_i),$$
combining the multi-slot leakage bound, side-information removal, and Fano's inequality. -/
theorem theorem3_leakage_bound (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    leakageCoeff P_G ε i *
        rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
          (fun ω ↦ code.rxTrajectory ω i)
          (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2)) ≤
      rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ code.rxTrajectory ω (otherUser i))
        (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) +
      (1 + code.decodingErrorProb P_G ε hε0 hε1 i * (m i : ℝ)) := by
  let p := codeJointPMF P_G ε hε0 hε1 n m
  by_cases hTx : txErasureProb P_G i < 1
  · have h1Tx : 0 < 1 - txErasureProb P_G i := sub_pos.2 hTx
    have hratio : (1 - linkErasureProb P_G (otherUser i) i) / (1 - txErasureProb P_G i) ≤ 1 := by
      rw [div_le_one h1Tx]
      exact sub_le_sub_left (txErasureProb_le_linkErasureProb P_G (otherUser i) i) 1
    have hratio_nonneg :
        0 ≤ (1 - linkErasureProb P_G (otherUser i) i) / (1 - txErasureProb P_G i) :=
      div_nonneg (sub_nonneg.2 (linkErasureProb_le_one P_G (otherUser i) i)) h1Tx.le
    have hwith :
        ((1 - linkErasureProb P_G (otherUser i) i) / (1 - txErasureProb P_G i)) *
          rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω i)
            (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) ≤
        rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω (otherUser i))
          (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1Tx, mul_comm _ (1 - txErasureProb P_G i)]
      exact code.with_side_info_leakage_bound P_G ε hε0 hε1 i
    have hrem := code.removing_side_info_bound P_G ε hε0 hε1 i
    have hFano := code.rvCondEntropy2_msg_given_rx_le_one_add_error_mul P_G ε hε0 hε1 i
    have hscale_fano :
        ((1 - linkErasureProb P_G (otherUser i) i) / (1 - txErasureProb P_G i)) *
          rvCondEntropy2 p (fun ω ↦ ω.1 i)
            (fun ω ↦ (code.rxTrajectory ω i, cacheSideInfo ω (otherUser i), ω.2.1 i, ω.2.2)) ≤
        1 + code.decodingErrorProb P_G ε hε0 hε1 i * (m i : ℝ) :=
      (mul_le_of_le_one_left (rvCondEntropy2_nonneg _ _ _) hratio).trans hFano
    calc
      leakageCoeff P_G ε i *
          rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω i)
            (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2))
        = ((1 - linkErasureProb P_G (otherUser i) i) / (1 - txErasureProb P_G i)) *
            (ε (otherUser i) *
              rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω i)
                (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2))) := by
          rw [leakageCoeff_def]; ring
      _ ≤ ((1 - linkErasureProb P_G (otherUser i) i) / (1 - txErasureProb P_G i)) *
            (rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω i)
              (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) +
            rvCondEntropy2 p (fun ω ↦ ω.1 i)
              (fun ω ↦ (code.rxTrajectory ω i, cacheSideInfo ω (otherUser i), ω.2.1 i, ω.2.2))) :=
        mul_le_mul_of_nonneg_left hrem hratio_nonneg
      _ ≤ rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω (otherUser i))
            (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) +
          (1 + code.decodingErrorProb P_G ε hε0 hε1 i * (m i : ℝ)) := by
        linarith
  · have hTx_eq : txErasureProb P_G i = 1 :=
      le_antisymm (txErasureProb_le_one P_G i) (not_lt.1 hTx)
    have hβ : leakageCoeff P_G ε i = 0 := by
      rw [leakageCoeff_def, hTx_eq, sub_self, div_zero]
    rw [hβ, zero_mul]
    have hnn1 := rvCondEntropy2_nonneg p (fun ω ↦ code.rxTrajectory ω (otherUser i))
      (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2))
    have hnn2 : 0 ≤ code.decodingErrorProb P_G ε hε0 hε1 i * (m i : ℝ) :=
      mul_nonneg (code.decodingErrorProb_nonneg P_G ε hε0 hε1 i) (Nat.cast_nonneg _)
    linarith

/-- **Step (c) of Eq. (25) (Section IV)**:
Since a binary random variable has base-$2$ entropy at most $1$ and receiver $j$ is not in erasure a
fraction $1 - \delta_{\mathsf{Rx}_j}$ of the communication time,
$H_2(Y_j^n \mid W_{i|\bar{i}}, E_{\bar{j}}, G^n) \le n (1 - \delta_{\mathsf{Rx}_j})$. -/
theorem rvCondEntropy2_rxTrajectory_given_cache_le (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ k, 0 ≤ ε k) (hε1 : ∀ k, ε k ≤ 1)
    (code : DelayedCSITBlockCode n m) (i j : Fin 2) :
    rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ code.rxTrajectory ω j)
      (fun ω ↦ (cacheSideInfo ω i, ω.2.1 j, ω.2.2)) ≤
      (n : ℝ) * (1 - rxErasureProb P_G j) := by
  classical
  let p := codeJointPMF P_G ε hε0 hε1 n m
  have hrx : (fun ω ↦ code.rxTrajectory ω j) = (fun ω t ↦ code.rxSignal ω j t) :=
    funext fun ω ↦ code.rxTrajectory_def ω j
  rw [hrx]
  have hsub := rvCondEntropy2_pi_fin_le_sum p
    (fun t ω ↦ code.rxSignal ω j t) (fun ω ↦ (cacheSideInfo ω i, ω.2.1 j, ω.2.2))
  have hslot : ∀ t : Fin n,
      rvCondEntropy2 p
        (fun ω ↦ code.rxSignal ω j t) (fun ω ↦ (cacheSideInfo ω i, ω.2.1 j, ω.2.2)) ≤
      1 - rxErasureProb P_G j := fun t ↦ by
    have hdrop := rvCondEntropy2_le_comp_right p
      (fun ω ↦ code.rxSignal ω j t) (fun ω ↦ (cacheSideInfo ω i, ω.2.1 j, ω.2.2))
      (fun z ↦ ((), z.2.2 t))
    let Q := codeJointPMFExcept P_G ε hε0 hε1 t m
    let e := splitSlotEquiv (n := n) (m := m) t
    let F : CodeSampleExcept n t m × ChannelState → ZMod 2 :=
      fun ⟨ω₀, g⟩ ↦ receivedSignal g (fun k ↦ code.txSignalExcept ω₀ k t le_rfl) j
    have hF : (fun ω ↦ code.rxSignal ω j t) = (fun ω ↦ F (e.symm ω)) := funext fun ω ↦ by
      obtain ⟨⟨ω₀, g⟩, rfl⟩ := e.surjective ω
      rw [e.symm_apply_apply]
      exact code.rxSignal_splitSlotEquiv_self t ω₀ g j
    have hcond : (fun ω : CodeSample n m ↦ ((), ω.2.2 t)) =
        (fun ω ↦ ((fun _ ↦ ()) (e.symm ω).1, (e.symm ω).2)) := funext fun ω ↦ by
      simp [e]
    rw [hF, hcond, rvCondEntropy2_of_prod_equiv p Q P_G e
      (codeJointPMF_splitSlotEquiv P_G ε hε0 hε1 t m) F (fun _ ↦ ())] at hdrop
    have hfiber : ∀ g : ChannelState,
        rvCondEntropy2 Q (fun ω₀ ↦ F (ω₀, g)) (fun _ ↦ ()) ≤
          if ¬(g j 0 = 0 ∧ g j 1 = 0) then 1 else 0 := fun g ↦ by
      by_cases hg : g j 0 = 0 ∧ g j 1 = 0
      · simp only [hg, and_self, not_true_eq_false, ↓reduceIte]
        have h0 : rvCondEntropy2 Q (fun ω₀ ↦ F (ω₀, g)) (fun _ ↦ ()) = 0 :=
          rvCondEntropy2_eq_zero_of_factor Q _ (fun _ ↦ ()) (fun _ ↦ 0)
            (fun ω₀ ↦ receivedSignal_zero_of_rx_erased _ hg.1 hg.2)
        linarith
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        exact (rvCondEntropy2_le_rvEntropy2 Q _ _).trans
          (by rw [rvEntropy2_def]; exact pmfEntropy2_zmod2_le_one _)
    rw [hF]
    refine hdrop.trans ?_
    calc
      (∑ g : ChannelState, (P_G g).toReal *
          rvCondEntropy2 Q (fun ω₀ ↦ F (ω₀, g)) (fun _ ↦ ()))
        ≤ ∑ g : ChannelState, (P_G g).toReal *
          (if ¬(g j 0 = 0 ∧ g j 1 = 0) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun g _ ↦
          mul_le_mul_of_nonneg_left (hfiber g) ENNReal.toReal_nonneg
      _ = 1 - rxErasureProb P_G j := by
        simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, one_sub_rxErasureProb_eq]
  refine hsub.trans ?_
  calc
    (∑ t : Fin n, rvCondEntropy2 p
        (fun ω ↦ code.rxSignal ω j t) (fun ω ↦ (cacheSideInfo ω i, ω.2.1 j, ω.2.2)))
      ≤ ∑ _t : Fin n, (1 - rxErasureProb P_G j) :=
      Finset.sum_le_sum fun t _ ↦ hslot t
    _ = (n : ℝ) * (1 - rxErasureProb P_G j) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Point-to-point erasure bound (Section IV)**:
Conditioned on the unintended user's message $W_{\bar{i}}$, both cache masks $(E_2, E_1)$, and the
channel state sequence $G^n$, $H_2(Y_i^n \mid W_{\bar{i}}, E_2, E_1, G^n) \le n (1 - \delta_{ii})$.
-/
theorem rvCondEntropy2_rxTrajectory_given_otherMsg_le (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
      (fun ω ↦ code.rxTrajectory ω i)
      (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2)) ≤
      (n : ℝ) * (1 - linkErasureProb P_G i i) := by
  classical
  let p := codeJointPMF P_G ε hε0 hε1 n m
  have hrx : (fun ω ↦ code.rxTrajectory ω i) = (fun ω t ↦ code.rxSignal ω i t) :=
    funext fun ω ↦ code.rxTrajectory_def ω i
  rw [hrx]
  have hsub := rvCondEntropy2_pi_fin_le_sum p
    (fun t ω ↦ code.rxSignal ω i t)
    (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2))
  have hslot : ∀ t : Fin n,
      rvCondEntropy2 p
        (fun ω ↦ code.rxSignal ω i t)
        (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2)) ≤
      1 - linkErasureProb P_G i i := fun t ↦ by
    have hdrop : rvCondEntropy2 p
        (fun ω ↦ code.rxSignal ω i t)
        (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2)) ≤
        rvCondEntropy2 p
          (fun ω ↦ code.rxSignal ω i t)
          (fun ω ↦ (ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · generalize hj : otherUser 0 = j
        rw [otherUser_zero] at hj; subst hj
        exact rvCondEntropy2_le_comp_right p (fun ω ↦ code.rxSignal ω 0 t)
          (fun ω ↦ (ω.1 1, ω.2.1 0, ω.2.1 1, ω.2.2)) (fun z ↦ (z.1, z.2.2.1, z.2.2.2))
      · generalize hj : otherUser 1 = j
        rw [otherUser_one] at hj; subst hj
        exact rvCondEntropy2_le_comp_right p (fun ω ↦ code.rxSignal ω 1 t)
          (fun ω ↦ (ω.1 0, ω.2.1 0, ω.2.1 1, ω.2.2)) (fun z ↦ (z.1, z.2.1, z.2.2.2))
    let Q := codeJointPMFExcept P_G ε hε0 hε1 t m
    let e := splitSlotEquiv (n := n) (m := m) t
    let Z : CodeSampleExcept n t m →
        (Fin (m (otherUser i)) → ZMod 2) × (Fin (m (otherUser i)) → ZMod 2) ×
          ({s : Fin n // s ≠ t} → ChannelState) :=
      fun ω₀ ↦ (ω₀.1 (otherUser i), ω₀.2.1 (otherUser i), ω₀.2.2)
    let eCond : ((Fin (m (otherUser i)) → ZMod 2) × (Fin (m (otherUser i)) → ZMod 2) ×
        (Fin n → ChannelState)) ≃
        ((Fin (m (otherUser i)) → ZMod 2) × (Fin (m (otherUser i)) → ZMod 2) ×
          ({s : Fin n // s ≠ t} → ChannelState)) × ChannelState :=
      { toFun := fun ⟨w_other, e_other, G⟩ ↦ ((w_other, e_other, fun s ↦ G s.1), G t)
        invFun := fun ⟨⟨w_other, e_other, G_ne⟩, g_t⟩ ↦
          (w_other, e_other, fun s ↦ if h : s = t then g_t else G_ne ⟨s, h⟩)
        left_inv := fun ⟨w_other, e_other, G⟩ ↦ by
          refine Prod.ext rfl (Prod.ext rfl ?_)
          funext s; by_cases hs : s = t <;> simp [hs]
        right_inv := fun ⟨⟨w_other, e_other, G_ne⟩, g_t⟩ ↦ by
          refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (by simp)
          funext ⟨s, hs⟩; simp [hs] }
    let F : CodeSampleExcept n t m × ChannelState → ZMod 2 :=
      fun ⟨ω₀, g⟩ ↦ receivedSignal g (fun k ↦ code.txSignalExcept ω₀ k t le_rfl) i
    have hF : (fun ω ↦ code.rxSignal ω i t) = (fun ω ↦ F (e.symm ω)) := funext fun ω ↦ by
      obtain ⟨⟨ω₀, g⟩, rfl⟩ := e.surjective ω
      rw [e.symm_apply_apply]
      exact code.rxSignal_splitSlotEquiv_self t ω₀ g i
    have hcond : (fun ω : CodeSample n m ↦ eCond (ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) =
        (fun ω ↦ (Z (e.symm ω).1, (e.symm ω).2)) := funext fun ω ↦ by
      obtain ⟨⟨ω₀, g⟩, rfl⟩ := e.surjective ω
      rw [e.symm_apply_apply]
      dsimp only [e, eCond, Z]
      simp only [splitSlotEquiv_apply]
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (by simp)
      funext ⟨s, hs⟩
      simp [hs]
    refine hdrop.trans ?_
    rw [← rvCondEntropy2_comp_equiv_right p _ _ eCond,
      hF, hcond, rvCondEntropy2_of_prod_equiv p Q P_G e
        (codeJointPMF_splitSlotEquiv P_G ε hε0 hε1 t m) F Z]
    have hfiber : ∀ g : ChannelState,
        rvCondEntropy2 Q (fun ω₀ ↦ F (ω₀, g)) Z ≤
          if g i i ≠ 0 then 1 else 0 := fun g ↦ by
      by_cases hg : g i i = 0
      · simp only [hg, ne_eq, not_true_eq_false, ↓reduceIte]
        have h0 : rvCondEntropy2 Q (fun ω₀ ↦ F (ω₀, g)) Z = 0 :=
          rvCondEntropy2_eq_zero_of_factor Q _ Z
            (fun z ↦ g i (otherUser i) *
              code.encode (otherUser i) t z.1 z.2.1
                (fun r ↦ z.2.2 ⟨⟨r.val, r.isLt.trans t.isLt⟩, Fin.ne_of_lt r.isLt⟩))
            (fun ω₀ ↦ by
              dsimp only [F, Z]
              rw [receivedSignal_def, hg, zero_mul, zero_add,
                txSignalExcept_def, causalPrefixExcept_def])
        linarith
      · simp only [hg, ne_eq, not_false_eq_true, ↓reduceIte]
        exact (rvCondEntropy2_le_rvEntropy2 Q _ _).trans
          (by rw [rvEntropy2_def]; exact pmfEntropy2_zmod2_le_one _)
    calc
      (∑ g : ChannelState, (P_G g).toReal * rvCondEntropy2 Q (fun ω₀ ↦ F (ω₀, g)) Z)
        ≤ ∑ g : ChannelState, (P_G g).toReal * (if g i i ≠ 0 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun g _ ↦
          mul_le_mul_of_nonneg_left (hfiber g) ENNReal.toReal_nonneg
      _ = 1 - linkErasureProb P_G i i := by
        simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, one_sub_linkErasureProb_eq]
  refine hsub.trans ?_
  calc
    (∑ t : Fin n, rvCondEntropy2 p
        (fun ω ↦ code.rxSignal ω i t)
        (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2)))
      ≤ ∑ _t : Fin n, (1 - linkErasureProb P_G i i) :=
      Finset.sum_le_sum fun t _ ↦ hslot t
    _ = (n : ℝ) * (1 - linkErasureProb P_G i i) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma msg_le_rx_add_fano (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (i : Fin 2) :
    (m i : ℝ) ≤
      rvCondEntropy2 (codeJointPMF P_G ε hε0 hε1 n m)
        (fun ω ↦ code.rxTrajectory ω i)
        (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2)) +
      (1 + code.decodingErrorProb P_G ε hε0 hε1 i * (m i : ℝ)) := by
  let p := codeJointPMF P_G ε hε0 hε1 n m
  have hmsg := (rvCondEntropy2_msg_given_other_masks_channel P_G ε hε0 hε1 n m i).symm
  have hle := rvCondEntropy2_le_prod_left_fst p
    (fun ω ↦ ω.1 i) (fun ω ↦ code.rxTrajectory ω i)
    (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2))
  have hprod := rvCondEntropy2_prod_left p
    (fun ω ↦ ω.1 i) (fun ω ↦ code.rxTrajectory ω i)
    (fun ω ↦ (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2))
  rw [hprod] at hle
  have hfano_drop : rvCondEntropy2 p (fun ω ↦ ω.1 i)
      (fun ω ↦ (code.rxTrajectory ω i, (ω.1 (otherUser i), ω.2.1 0, ω.2.1 1, ω.2.2))) ≤
      rvCondEntropy2 p (fun ω ↦ ω.1 i)
        (fun ω ↦ (code.rxTrajectory ω i, cacheSideInfo ω (otherUser i), ω.2.1 i, ω.2.2)) := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · generalize hj : otherUser 0 = j
      rw [otherUser_zero] at hj; subst hj
      have hcomp : (fun ω : CodeSample n m ↦
          (code.rxTrajectory ω 0, cacheOutput (ω.2.1 1) (ω.1 1), ω.2.1 0, ω.2.2)) =
          (fun ω ↦ (code.rxTrajectory ω 0, cacheSideInfo ω 1, ω.2.1 0, ω.2.2)) := by
        funext ω; rw [cacheSideInfo_def]
      rw [← hcomp]
      exact rvCondEntropy2_le_comp_right p (fun ω ↦ ω.1 0)
        (fun ω ↦ (code.rxTrajectory ω 0, (ω.1 1, ω.2.1 0, ω.2.1 1, ω.2.2)))
        (fun z ↦ (z.1, cacheOutput z.2.2.2.1 z.2.1, z.2.2.1, z.2.2.2.2))
    · generalize hj : otherUser 1 = j
      rw [otherUser_one] at hj; subst hj
      have hcomp : (fun ω : CodeSample n m ↦
          (code.rxTrajectory ω 1, cacheOutput (ω.2.1 0) (ω.1 0), ω.2.1 1, ω.2.2)) =
          (fun ω ↦ (code.rxTrajectory ω 1, cacheSideInfo ω 0, ω.2.1 1, ω.2.2)) := by
        funext ω; rw [cacheSideInfo_def]
      rw [← hcomp]
      exact rvCondEntropy2_le_comp_right p (fun ω ↦ ω.1 1)
        (fun ω ↦ (code.rxTrajectory ω 1, (ω.1 0, ω.2.1 0, ω.2.1 1, ω.2.2)))
        (fun z ↦ (z.1, cacheOutput z.2.2.1 z.2.1, z.2.2.2.1, z.2.2.2.2))
  have hFano := code.rvCondEntropy2_msg_given_rx_le_one_add_error_mul P_G ε hε0 hε1 i
  linarith

/-- **Finite-blocklength point-to-point converse bound**:
For any delayed-CSIT block code `code : DelayedCSITBlockCode n m` with $n > 0$,
$$\mathrm{code.codeRate}\,i \cdot (1 - \lambda_{i,n}) \le 1 - \delta_{ii} + \frac{1}{n}.$$ -/
theorem codeRate_le_one_sub_linkErasureProb_add (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (hn : 0 < n) (i : Fin 2) :
    code.codeRate i * (1 - code.decodingErrorProb P_G ε hε0 hε1 i) ≤
      1 - linkErasureProb P_G i i + 1 / (n : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hWi := code.msg_le_rx_add_fano P_G ε hε0 hε1 i
  have hrx := code.rvCondEntropy2_rxTrajectory_given_otherMsg_le P_G ε hε0 hε1 i
  have hbound : (m i : ℝ) * (1 - code.decodingErrorProb P_G ε hε0 hε1 i) ≤
      (n : ℝ) * (1 - linkErasureProb P_G i i) + 1 := by linarith
  rw [codeRate_def, div_mul_eq_mul_div, div_le_iff₀ hn_pos]
  have hmul : (1 - linkErasureProb P_G i i + 1 / (n : ℝ)) * (n : ℝ) =
      (n : ℝ) * (1 - linkErasureProb P_G i i) + 1 := by
    field_simp [hn_pos.ne']
  linarith

/-- **Finite-blocklength weighted sum-rate converse bound (Section IV)**:
For any delayed-CSIT block code `code : DelayedCSITBlockCode n m` with $n > 0$,
$$\beta_i R_{i,n} + R_{\bar{i},n} \le 1 - \delta_{\mathsf{Rx}_{\bar{i}}} +
  \frac{\beta_i + 2}{n} + (\beta_i + 1) \lambda_{i,n} R_{i,n} +
  \lambda_{\bar{i},n} R_{\bar{i},n}.$$ -/
theorem weighted_codeRate_le_one_sub_rxErasureProb_add (P_G : PMF ChannelState) (ε : Fin 2 → ℝ)
    (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
    (code : DelayedCSITBlockCode n m) (hn : 0 < n) (i : Fin 2) :
    leakageCoeff P_G ε i * code.codeRate i + code.codeRate (otherUser i) ≤
      1 - rxErasureProb P_G (otherUser i) + (leakageCoeff P_G ε i + 2) / (n : ℝ) +
      (leakageCoeff P_G ε i + 1) * code.decodingErrorProb P_G ε hε0 hε1 i * code.codeRate i +
      code.decodingErrorProb P_G ε hε0 hε1 (otherUser i) * code.codeRate (otherUser i) := by
  let p := codeJointPMF P_G ε hε0 hε1 n m
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hβ0 : 0 ≤ leakageCoeff P_G ε i := leakageCoeff_nonneg P_G ε i (hε0 (otherUser i))
  have hWi := code.msg_le_rx_add_fano P_G ε hε0 hε1 i
  have hWother : (m (otherUser i) : ℝ) ≤
      rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω (otherUser i))
        (fun ω ↦ (cacheSideInfo ω i, ω.2.1 (otherUser i), ω.2.2)) -
      rvCondEntropy2 p (fun ω ↦ code.rxTrajectory ω (otherUser i))
        (fun ω ↦ (cacheSideInfo ω i, ω.1 (otherUser i), ω.2.1 (otherUser i), ω.2.2)) +
      (1 + code.decodingErrorProb P_G ε hε0 hε1 (otherUser i) * (m (otherUser i) : ℝ)) := by
    have hmsg := (rvCondEntropy2_otherMsg_given_cache_mask_channel P_G ε hε0 hε1 n m i).symm
    have hchain1 := rvCondEntropy2_prod_left p
      (fun ω ↦ code.rxTrajectory ω (otherUser i))
      (fun ω ↦ ω.1 (otherUser i))
      (fun ω ↦ (cacheSideInfo ω i, ω.2.1 (otherUser i), ω.2.2))
    have hchain2 := rvCondEntropy2_prod_left p
      (fun ω ↦ ω.1 (otherUser i))
      (fun ω ↦ code.rxTrajectory ω (otherUser i))
      (fun ω ↦ (cacheSideInfo ω i, ω.2.1 (otherUser i), ω.2.2))
    have hcomm := rvCondEntropy2_comp_equiv_left p
      (fun ω ↦ (code.rxTrajectory ω (otherUser i), ω.1 (otherUser i)))
      (fun ω ↦ (cacheSideInfo ω i, ω.2.1 (otherUser i), ω.2.2))
      (Equiv.prodComm _ _)
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hcomm
    let eR : (Fin (m (otherUser i)) → ZMod 2) ×
        ((Fin (m i) → Option (ZMod 2)) × (Fin (m (otherUser i)) → ZMod 2) ×
          (Fin n → ChannelState)) ≃
        (Fin (m i) → Option (ZMod 2)) × (Fin (m (otherUser i)) → ZMod 2) ×
          (Fin (m (otherUser i)) → ZMod 2) × (Fin n → ChannelState) :=
      { toFun := fun ⟨wo, ci, eo, G⟩ ↦ (ci, wo, eo, G)
        invFun := fun ⟨ci, wo, eo, G⟩ ↦ (wo, ci, eo, G)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have heR := rvCondEntropy2_comp_equiv_right p
      (fun ω ↦ code.rxTrajectory ω (otherUser i))
      (fun ω ↦ (ω.1 (otherUser i), (cacheSideInfo ω i, ω.2.1 (otherUser i), ω.2.2))) eR
    dsimp only [eR, Equiv.coe_fn_mk] at heR
    have hFano_other : rvCondEntropy2 p (fun ω ↦ ω.1 (otherUser i))
        (fun ω ↦ (code.rxTrajectory ω (otherUser i),
          (cacheSideInfo ω i, ω.2.1 (otherUser i), ω.2.2))) ≤
        1 + code.decodingErrorProb P_G ε hε0 hε1 (otherUser i) * (m (otherUser i) : ℝ) := by
      have h := code.rvCondEntropy2_msg_given_rx_le_one_add_error_mul P_G ε hε0 hε1 (otherUser i)
      exact Eq.mp (congrArg (fun k ↦
        rvCondEntropy2 p (fun ω ↦ ω.1 (otherUser i))
          (fun ω ↦ (code.rxTrajectory ω (otherUser i),
            cacheSideInfo ω k, ω.2.1 (otherUser i), ω.2.2)) ≤
        1 + code.decodingErrorProb P_G ε hε0 hε1 (otherUser i) * (m (otherUser i) : ℝ))
        (otherUser_otherUser i)) h
    linarith
  have hthm3 := code.theorem3_leakage_bound P_G ε hε0 hε1 i
  have hrx := code.rvCondEntropy2_rxTrajectory_given_cache_le P_G ε hε0 hε1 i (otherUser i)
  have hWi_scaled := mul_le_mul_of_nonneg_left hWi hβ0
  have hsum : leakageCoeff P_G ε i * (m i : ℝ) + (m (otherUser i) : ℝ) ≤
      (n : ℝ) * (1 - rxErasureProb P_G (otherUser i)) +
      (leakageCoeff P_G ε i + 2) +
      (leakageCoeff P_G ε i + 1) * code.decodingErrorProb P_G ε hε0 hε1 i * (m i : ℝ) +
      code.decodingErrorProb P_G ε hε0 hε1 (otherUser i) * (m (otherUser i) : ℝ) := by
    linarith
  rw [codeRate_def, codeRate_def]
  have hdiv := div_le_div_of_nonneg_right hsum hn_pos.le
  have hLHS : (leakageCoeff P_G ε i * (m i : ℝ) + (m (otherUser i) : ℝ)) / (n : ℝ) =
      leakageCoeff P_G ε i * ((m i : ℝ) / (n : ℝ)) + (m (otherUser i) : ℝ) / (n : ℝ) := by
    ring
  have hRHS : ((n : ℝ) * (1 - rxErasureProb P_G (otherUser i)) +
      (leakageCoeff P_G ε i + 2) +
      (leakageCoeff P_G ε i + 1) * code.decodingErrorProb P_G ε hε0 hε1 i * (m i : ℝ) +
      code.decodingErrorProb P_G ε hε0 hε1 (otherUser i) * (m (otherUser i) : ℝ)) / (n : ℝ) =
      1 - rxErasureProb P_G (otherUser i) + (leakageCoeff P_G ε i + 2) / (n : ℝ) +
      (leakageCoeff P_G ε i + 1) * code.decodingErrorProb P_G ε hε0 hε1 i *
        ((m i : ℝ) / (n : ℝ)) +
      code.decodingErrorProb P_G ε hε0 hε1 (otherUser i) *
        ((m (otherUser i) : ℝ) / (n : ℝ)) := by
    field_simp [hn_pos.ne']
  linarith

end ConverseProof

end DelayedCSITBlockCode

/-! ### Theorem 1 (`THM:Capacity_Out_EICwCache`): outer-bound inclusion -/

section Theorem1Converse

/-- Every achievable rate pair $(R_1, R_2) \in \mathrm{achievableRateSet}\,P_G\,\epsilon$ belongs to
the outer-bound region $\mathcal{C}^{\mathrm{out}}$ (`outerBoundRegion P_G ε`). -/
theorem achievableRateSet_subset_outerBoundRegion (P_G : PMF ChannelState)
    (ε : Fin 2 → ℝ) (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    achievableRateSet P_G ε hε0 hε1 ⊆ outerBoundRegion P_G ε := by
  intro ⟨R₁, R₂⟩ hR
  rw [mem_achievableRateSet_iff, isAchievableRatePair_def] at hR
  obtain ⟨m, code, hR1, hR2, hErr⟩ := hR
  have hRate : ∀ i : Fin 2,
      Tendsto (fun n : ℕ ↦ (code n).codeRate i) atTop (nhds (rateOfPair (R₁, R₂) i)) := by
    intro i
    simp_rw [DelayedCSITBlockCode.codeRate_def]
    fin_cases i
    · exact hR1
    · exact hR2
  have hNonneg : ∀ i : Fin 2, 0 ≤ rateOfPair (R₁, R₂) i := fun i ↦
    ge_of_tendsto (hRate i) (Filter.Eventually.of_forall fun n ↦ (code n).codeRate_nonneg i)
  have hInv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  rw [mem_outerBoundRegion_iff]
  refine ⟨fun i ↦ ⟨hNonneg i, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · have hLHS : Tendsto
        (fun n : ℕ ↦ (code n).codeRate i * (1 - (code n).decodingErrorProb P_G ε hε0 hε1 i))
        atTop (nhds (rateOfPair (R₁, R₂) i)) := by
      simpa using (hRate i).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hErr i))
    have hRHS : Tendsto (fun n : ℕ ↦ 1 - linkErasureProb P_G i i + 1 / (n : ℝ))
        atTop (nhds (1 - linkErasureProb P_G i i)) := by
      simpa using (tendsto_const_nhds (x := 1 - linkErasureProb P_G i i)).add hInv
    exact le_of_tendsto_of_tendsto hLHS hRHS
      (Filter.eventually_atTop.2 ⟨1, fun n hn ↦
        (code n).codeRate_le_one_sub_linkErasureProb_add P_G ε hε0 hε1 hn i⟩)
  · exact add_nonneg
      (mul_nonneg (leakageCoeff_nonneg P_G ε i (hε0 (otherUser i))) (hNonneg i))
      (hNonneg (otherUser i))
  · have hLHS : Tendsto
        (fun n : ℕ ↦ leakageCoeff P_G ε i * (code n).codeRate i +
          (code n).codeRate (otherUser i))
        atTop (nhds (leakageCoeff P_G ε i * rateOfPair (R₁, R₂) i +
          rateOfPair (R₁, R₂) (otherUser i))) :=
      (tendsto_const_nhds.mul (hRate i)).add (hRate (otherUser i))
    have hTerm1 : Tendsto (fun n : ℕ ↦ (leakageCoeff P_G ε i + 2) / (n : ℝ)) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := leakageCoeff P_G ε i + 2)).mul hInv
      simpa [div_eq_mul_inv] using h
    have hTerm2 : Tendsto
        (fun n : ℕ ↦ (leakageCoeff P_G ε i + 1) *
          (code n).decodingErrorProb P_G ε hε0 hε1 i * (code n).codeRate i)
        atTop (nhds 0) := by
      simpa using (((tendsto_const_nhds (x := leakageCoeff P_G ε i + 1)).mul (hErr i)).mul
        (hRate i))
    have hTerm3 : Tendsto
        (fun n : ℕ ↦ (code n).decodingErrorProb P_G ε hε0 hε1 (otherUser i) *
          (code n).codeRate (otherUser i))
        atTop (nhds 0) := by
      simpa using (hErr (otherUser i)).mul (hRate (otherUser i))
    have hRHS : Tendsto
        (fun n : ℕ ↦ 1 - rxErasureProb P_G (otherUser i) +
          (leakageCoeff P_G ε i + 2) / (n : ℝ) +
          (leakageCoeff P_G ε i + 1) * (code n).decodingErrorProb P_G ε hε0 hε1 i *
            (code n).codeRate i +
          (code n).decodingErrorProb P_G ε hε0 hε1 (otherUser i) *
            (code n).codeRate (otherUser i))
        atTop (nhds (1 - rxErasureProb P_G (otherUser i))) := by
      simpa using (((tendsto_const_nhds (x := 1 - rxErasureProb P_G (otherUser i))).add
        hTerm1).add hTerm2).add hTerm3
    exact le_of_tendsto_of_tendsto hLHS hRHS
      (Filter.eventually_atTop.2 ⟨1, fun n hn ↦
        (code n).weighted_codeRate_le_one_sub_rxErasureProb_add P_G ε hε0 hε1 hn i⟩)

/-- **Theorem 1 (``, Section III.A)**:
For the two-user interference channel with altering topology, delayed CSIT, and random receiver
cache, the operational capacity region $\mathcal{C}$ is contained in the outer-bound region
$\mathcal{C}^{\mathrm{out}}$:
$$\mathcal{C} \subseteq \mathcal{C}^{\mathrm{out}}.$$ -/
theorem theorem1_capacityRegion_subset_outerBoundRegion (P_G : PMF ChannelState)
    (ε : Fin 2 → ℝ) (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) :
    capacityRegion P_G ε hε0 hε1 ⊆ outerBoundRegion P_G ε := by
  rw [capacityRegion_def]
  exact closure_minimal
    (achievableRateSet_subset_outerBoundRegion P_G ε hε0 hε1)
    (isClosed_outerBoundRegion P_G ε)

end Theorem1Converse

end Papers.arxiv_2104_13556

end
