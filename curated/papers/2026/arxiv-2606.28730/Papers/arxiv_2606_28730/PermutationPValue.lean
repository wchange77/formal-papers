module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanawat Sornwanee, "Full Conformal
   Prediction under Stochastic Non-Conformity Measure", arXiv:2606.28730,
   https://arxiv.org/abs/2606.28730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.Randomization
public import PaperLib.Statistics.InferentialModel.Efficiency
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Measurable Total Preorders, Permutation Rank p-Values, and Deterministic Conformal Prediction

This module formalizes the order-theoretic, probabilistic, and combinatorial foundations of
permutation rank testing and deterministic full conformal prediction under standard Lean axioms:
measurable total preorders (`MeasurableLE`, `FirstCoordPreorder`), valid $p$-values
(`IsValidPValue`) and their coverage equivalence, permutation rank $p$-values and first-order
stochastic dominance over uniform laws (`rankGeCount`, `rankPValueAt`, `rankPValue`,
`conformalRankPValue`, `uniformGridLaw`, `unitIntervalUniformLaw`), and leave-one-out deterministic
full conformal prediction (`leaveOneOutVec`, `detConformalScores`, `detConformalPValue`,
`detConfidenceSet`, `measureReal_mem_detConfidenceSet_ge`).

## Main declarations

- `Papers.arxiv_2606_28730.MeasurableLE`, `Papers.arxiv_2606_28730.FirstCoordPreorder`,
  `Papers.arxiv_2606_28730.exists_antisymm_counterexample_firstCoordPreorder`
- `Papers.arxiv_2606_28730.IsValidPValue`, `Papers.arxiv_2606_28730.isValidPValue_iff`,
  `Papers.arxiv_2606_28730.isValidPValue_iff_cdf_map_le`,
  `Papers.arxiv_2606_28730.isValidPValue_iff_forall_measureReal_ge`
- `Papers.arxiv_2606_28730.rankGeCount`, `Papers.arxiv_2606_28730.rankPValueAt`,
  `Papers.arxiv_2606_28730.rankPValue`, `Papers.arxiv_2606_28730.conformalRankPValue`,
  `Papers.arxiv_2606_28730.card_filter_rankGeCount_le`,
  `Papers.arxiv_2606_28730.stochasticallyLe_unitIntervalUniformLaw_uniformGridLaw`,
  `Papers.arxiv_2606_28730.stochasticallyLe_uniformGridLaw_map_rankPValueAt`,
  `Papers.arxiv_2606_28730.rankPValue_fosd_chain`,
  `Papers.arxiv_2606_28730.isValidPValue_rankPValue`,
  `Papers.arxiv_2606_28730.isValidPValue_conformalRankPValue`
- `Papers.arxiv_2606_28730.leaveOneOut`, `Papers.arxiv_2606_28730.leaveOneOutVec`,
  `Papers.arxiv_2606_28730.permuteFirstN`,
  `Papers.arxiv_2606_28730.exists_perm_leaveOneOutVec_comp_perm`,
  `Papers.arxiv_2606_28730.IsFirstNPermInvariant`, `Papers.arxiv_2606_28730.detConformalScores`,
  `Papers.arxiv_2606_28730.detConformalPValue`, `Papers.arxiv_2606_28730.detConfidenceSet`,
  `Papers.arxiv_2606_28730.isValidPValue_detConformalPValue`,
  `Papers.arxiv_2606_28730.measureReal_mem_detConfidenceSet_ge`

## Source correspondence

- `main.tex`, Section 1 (lines 71–107) and Algorithm 1: total preorder score space
  $(\mathcal{S}, \succcurlyeq)$, leave-one-out
  deterministic conformal scores, $p$-value, confidence set, and marginal coverage $\ge 1 - \alpha$.
- `main.tex`, Section 2 (lines 116, 141–145): standing measurability
  and equivalence between coverage $\ge 1 - \alpha$ and $p$-value validity.
- `main.tex`, Appendix A (`\label{appendix:pperm}`, lines 355–403):
  Definition `[Valid p-Value]`, Lemma 1, and Corollary 1.
- `main.tex`, Appendix B.2 (lines 466–485): leave-one-out notation
  $(z_{-i}, z_i)$ and coordinate reindexing under permutations $\pi \in S_{N+1}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28730

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Measurable Total Preorders -/

/-- Measurability of $(\cdot \le \cdot)$ in $\mathcal{S} \times \mathcal{S}$, modeling
$s_1 \succcurlyeq s_2 \iff s_2 \le s_1$ on total-preorder score spaces. -/
class MeasurableLE (𝒮 : Type*) [MeasurableSpace 𝒮] [LE 𝒮] : Prop where
  /-- The graph of $(\cdot \le \cdot)$ in $\mathcal{S} \times \mathcal{S}$ is measurable. -/
  measurableSet_le_prod : MeasurableSet {p : 𝒮 × 𝒮 | p.1 ≤ p.2}

/-- Measurability of $\{a \mid f(a) \le g(a)\}$ for measurable $f, g : \alpha \to \mathcal{S}$. -/
theorem MeasurableLE.measurableSet_le {α 𝒮 : Type*} [MeasurableSpace α] [MeasurableSpace 𝒮]
    [LE 𝒮] [MeasurableLE 𝒮] {f g : α → 𝒮} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a : α | f a ≤ g a} :=
  MeasurableLE.measurableSet_le_prod.preimage (hf.prodMk hg)

instance instMeasurableLEOfOrderClosedTopology {𝒮 : Type*} [TopologicalSpace 𝒮]
    [MeasurableSpace 𝒮] [OpensMeasurableSpace 𝒮] [SecondCountableTopology 𝒮]
    [Preorder 𝒮] [OrderClosedTopology 𝒮] : MeasurableLE 𝒮 where
  measurableSet_le_prod := by exact OrderClosedTopology.isClosed_le'.measurableSet

instance instMeasurableLEOrderDual {𝒮 : Type*} [MeasurableSpace 𝒮] [LE 𝒮] [MeasurableLE 𝒮] :
    MeasurableLE 𝒮ᵒᵈ where
  measurableSet_le_prod := by
    have hswap : Measurable (fun p : 𝒮ᵒᵈ × 𝒮ᵒᵈ ↦ (OrderDual.ofDual p.2, OrderDual.ofDual p.1)) :=
      measurable_snd.prodMk measurable_fst
    exact MeasurableLE.measurableSet_le_prod.preimage hswap

instance instMeasurableLEOfCountable {𝒮 : Type*} [MeasurableSpace 𝒮] [Countable 𝒮]
    [MeasurableSingletonClass 𝒮] [LE 𝒮] : MeasurableLE 𝒮 where
  measurableSet_le_prod := by exact Set.Countable.measurableSet (Set.to_countable _)

/-- Total-preorder carrier on $\mathbb{R} \times \mathbb{R}$ ordered solely by its first coordinate,
witnessing total-preorder generality without antisymmetry. -/
@[ext]
structure FirstCoordPreorder where
  /-- Primary real coordinate governing the preorder comparison. -/
  fst : ℝ
  /-- Auxiliary real coordinate creating distinct order-equivalent elements. -/
  snd : ℝ

/-- Equivalence between `FirstCoordPreorder` and $\mathbb{R} \times \mathbb{R}$. -/
def FirstCoordPreorder.equivProd : FirstCoordPreorder ≃ ℝ × ℝ :=
  ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instPreorderFirstCoordPreorder : Preorder FirstCoordPreorder where
  le a b := a.fst ≤ b.fst
  lt a b := a.fst < b.fst
  le_refl a := le_refl a.fst
  le_trans a b c := _root_.le_trans (a := a.fst) (b := b.fst) (c := c.fst)
  lt_iff_le_not_ge a b := _root_.lt_iff_le_not_ge (a := a.fst) (b := b.fst)

/-- Definitional unfolding of `≤` on `FirstCoordPreorder`. -/
lemma FirstCoordPreorder.le_def (a b : FirstCoordPreorder) : (a ≤ b) = (a.fst ≤ b.fst) := rfl
/-- Characterization of `≤` on `FirstCoordPreorder` by first-coordinate comparison. -/
@[simp, grind =]
lemma FirstCoordPreorder.le_iff (a b : FirstCoordPreorder) : a ≤ b ↔ a.fst ≤ b.fst := Iff.rfl

instance instTotalFirstCoordPreorder :
    Std.Total (· ≤ · : FirstCoordPreorder → FirstCoordPreorder → Prop) where
  total a b := le_total a.fst b.fst

instance instMeasurableSpaceFirstCoordPreorder : MeasurableSpace FirstCoordPreorder :=
  MeasurableSpace.comap FirstCoordPreorder.equivProd inferInstance

/-- Measurability of the first-coordinate projection on `FirstCoordPreorder`. -/
theorem FirstCoordPreorder.measurable_fst : Measurable FirstCoordPreorder.fst :=
  _root_.measurable_fst.comp (comap_measurable FirstCoordPreorder.equivProd)
/-- Measurability of `FirstCoordPreorder.mk` from measurable coordinate maps. -/
theorem FirstCoordPreorder.measurable_mk {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ FirstCoordPreorder.mk (f a) (g a)) := by
  rw [measurable_iff_comap_le]; dsimp only [instMeasurableSpaceFirstCoordPreorder]
  rw [MeasurableSpace.comap_comp]; exact (hf.prodMk hg).comap_le

instance instMeasurableLEFirstCoordPreorder : MeasurableLE FirstCoordPreorder where
  measurableSet_le_prod := by
    exact _root_.measurableSet_le (FirstCoordPreorder.measurable_fst.comp _root_.measurable_fst)
      (FirstCoordPreorder.measurable_fst.comp _root_.measurable_snd)

/-- Non-antisymmetry of `FirstCoordPreorder`: there exist $a \ne b$ with $a \le b$ and $b \le a$. -/
theorem exists_antisymm_counterexample_firstCoordPreorder :
    ∃ a b : FirstCoordPreorder, a ≤ b ∧ b ≤ a ∧ a ≠ b := by
  refine ⟨⟨0, 0⟩, ⟨0, 1⟩, le_refl (0 : ℝ), le_refl (0 : ℝ), fun h ↦ ?_⟩
  have hsnd := congr_arg FirstCoordPreorder.snd h; norm_num at hsnd

/-! ### 2. Valid p-Values -/

private lemma isProbabilityMeasure_map_of_aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by simp [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]⟩

/-- Super-uniform sublevel tail control $\mu_{\mathbb{R}}\{\omega \mid P(\omega) \le \alpha\} \le
\alpha$ for all $\alpha \ge 0$. -/
def IsValidPValue {Ω : Type*} [MeasurableSpace Ω] (P : Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ α : ℝ, 0 ≤ α → μ.real {ω | P ω ≤ α} ≤ α
/-- Definitional unfolding of `IsValidPValue`. -/
lemma isValidPValue_def {Ω : Type*} [MeasurableSpace Ω] (P : Ω → ℝ) (μ : Measure Ω) :
    IsValidPValue P μ = (∀ α : ℝ, 0 ≤ α → μ.real {ω | P ω ≤ α} ≤ α) := rfl
/-- Characterization of `IsValidPValue` via sublevel real-measure bounds for $\alpha \ge 0$. -/
@[simp, grind =]
lemma isValidPValue_iff {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℝ} {μ : Measure Ω} :
    IsValidPValue P μ ↔ ∀ α : ℝ, 0 ≤ α → μ.real {ω | P ω ≤ α} ≤ α := Iff.rfl

/-- Validity of a $p$-value transfers forward along `ProbabilityTheory.IdentDistrib`. -/
theorem IsValidPValue.of_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Ω → ℝ} {Q : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (hP : IsValidPValue P μ) (hPQ : IdentDistrib P Q μ ν) : IsValidPValue Q ν := fun α hα ↦ by
  have hreal : μ.real {ω | P ω ≤ α} = ν.real {ω | Q ω ≤ α} :=
    congr_arg ENNReal.toReal (hPQ.measure_mem_eq measurableSet_Iic)
  exact hreal ▸ hP α hα
/-- Validity of a $p$-value transfers between random variables sharing a common `HasLaw`. -/
theorem IsValidPValue.of_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Ω → ℝ} {Q : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'} {κ : Measure ℝ}
    (hP : IsValidPValue P μ) (hP_law : HasLaw P κ μ) (hQ_law : HasLaw Q κ ν) : IsValidPValue Q ν :=
  hP.of_identDistrib
    ⟨hP_law.aemeasurable, hQ_law.aemeasurable, hP_law.map_eq.trans hQ_law.map_eq.symm⟩
/-- Characterization of `IsValidPValue` on a probability space via $\mathrm{cdf}(\mu.\mathrm{map}\,
P)(\alpha) \le \alpha$ ($\alpha \ge 0$). -/
theorem isValidPValue_iff_cdf_map_le {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hP : AEMeasurable P μ) :
    IsValidPValue P μ ↔ ∀ α : ℝ, 0 ≤ α → cdf (μ.map P) α ≤ α := by
  simp only [isValidPValue_iff]; exact forall₂_congr fun α _ ↦ by rw [Measure.cdf_map μ P hP α]; rfl

private lemma iInter_preimage_Iio_add_inv_succ {Ω : Type*} (P : Ω → ℝ) (α : ℝ) :
    (⋂ k : ℕ, {ω : Ω | P ω < α + 1 / ((k : ℝ) + 1)}) = {ω : Ω | P ω ≤ α} := by
  ext ω; simp only [mem_iInter, mem_ofPred_eq]
  refine ⟨fun h ↦ le_of_not_gt fun hα ↦ ?_,
    fun h k ↦ lt_of_le_of_lt h (lt_add_of_pos_right α (by positivity))⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (P ω - α))
  linarith [h k, (one_div_lt (by positivity) (sub_pos.mpr hα)).mpr (hk.trans (lt_add_one (k : ℝ)))]

/-- Almost-everywhere measurable coverage-validity equivalence on a probability space. -/
theorem isValidPValue_iff_forall_measureReal_ge_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hP : AEMeasurable P μ) :
    IsValidPValue P μ ↔ ∀ α : ℝ, 0 ≤ α → 1 - α ≤ μ.real {ω | α ≤ P ω} := by
  have hcompl_prob (β : ℝ) : μ.real {ω | P ω < β} = 1 - μ.real {ω | β ≤ P ω} := by
    have hnull : NullMeasurableSet {ω | β ≤ P ω} μ := hP.nullMeasurable measurableSet_Ici
    have h_eq : {ω : Ω | P ω < β} = {ω : Ω | β ≤ P ω}ᶜ := by ext ω; simp [not_le]
    rw [h_eq, measureReal_def, measureReal_def, prob_compl_eq_one_sub₀ hnull,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  refine ⟨fun hvalid α hα ↦ ?_, fun hcov α hα ↦ ?_⟩
  · have hsub : μ.real {ω | P ω < α} ≤ μ.real {ω | P ω ≤ α} :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono fun _ (hlt : P _ < α) ↦ le_of_lt hlt)
    linarith [hcompl_prob α, hsub.trans (hvalid α hα)]
  · let s : ℕ → Set Ω := fun k ↦ {ω | P ω < α + 1 / ((k : ℝ) + 1)}
    have hs_anti : Antitone s := fun m n (hmn : m ≤ n) _ (hω : P _ < _) ↦
      lt_of_lt_of_le hω (add_le_add_right
        (one_div_le_one_div_of_le (Nat.cast_add_one_pos m) (by gcongr)) α)
    have hs_null : ∀ k : ℕ, NullMeasurableSet (s k) μ := fun _ ↦ hP.nullMeasurable measurableSet_Iio
    have hlim_enn := tendsto_measure_iInter_atTop hs_null hs_anti ⟨0, measure_ne_top μ _⟩
    rw [iInter_preimage_Iio_add_inv_succ] at hlim_enn
    have hlim_real : Tendsto (fun k : ℕ ↦ μ.real (s k)) atTop (𝓝 (μ.real {ω | P ω ≤ α})) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim_enn
    have hlim_zero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim_rhs : Tendsto (fun k : ℕ ↦ α + 1 / ((k : ℝ) + 1)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.add hlim_zero
    refine le_of_tendsto_of_tendsto hlim_real hlim_rhs (Eventually.of_forall fun k ↦ ?_)
    let β : ℝ := α + 1 / ((k : ℝ) + 1); change μ.real {ω | P ω < β} ≤ β
    linarith [hcompl_prob β, hcov β (add_nonneg hα (by positivity))]

/-- On a probability space, a measurable random variable $P$ is a valid $p$-value iff
$1 - \alpha \le \mu_{\mathbb{R}}\{\omega \mid \alpha \le P(\omega)\}$ for all $\alpha \ge 0$. -/
theorem isValidPValue_iff_forall_measureReal_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hP : Measurable P) :
    IsValidPValue P μ ↔ ∀ α : ℝ, 0 ≤ α → 1 - α ≤ μ.real {ω | α ≤ P ω} :=
  isValidPValue_iff_forall_measureReal_ge_of_aemeasurable hP.aemeasurable

/-! ### 3. Rank p-Values, First-Order Stochastic Dominance, and Exchangeable Validity -/

/-- Number of coordinates $i \in \mathrm{Fin}\,n$ satisfying $s_i \le s_j$ (modeling
$s_j \succcurlyeq s_i$ under $a \succcurlyeq b \iff b \le a$). -/
noncomputable def rankGeCount {n : ℕ} {𝒮 : Type*} [LE 𝒮] (s : Fin n → 𝒮) (j : Fin n) : ℕ :=
  by classical exact (Finset.univ.filter fun i : Fin n ↦ s i ≤ s j).card
/-- Definitional unfolding of `rankGeCount`. -/
lemma rankGeCount_def {n : ℕ} {𝒮 : Type*} [LE 𝒮] (s : Fin n → 𝒮) (j : Fin n) :
    rankGeCount s j = by classical exact (Finset.univ.filter fun i : Fin n ↦ s i ≤ s j).card := rfl
/-- Evaluation of `rankGeCount` when $(\cdot \le \cdot)$ carries `DecidableRel`. -/
@[simp, grind =]
lemma rankGeCount_apply {n : ℕ} {𝒮 : Type*} [LE 𝒮] [DecidableRel (· ≤ · : 𝒮 → 𝒮 → Prop)]
    (s : Fin n → 𝒮) (j : Fin n) :
    rankGeCount s j = (Finset.univ.filter fun i : Fin n ↦ s i ≤ s j).card := by
  rw [rankGeCount_def]
  exact congr_arg Finset.card (congr_arg (fun d ↦ @Finset.filter (Fin n)
    (fun i ↦ s i ≤ s j) d Finset.univ) (Subsingleton.elim _ _))

/-- Normalized rank $p$-value at coordinate $j \in \mathrm{Fin}\,n$. -/
noncomputable def rankPValueAt {n : ℕ} {𝒮 : Type*} [LE 𝒮] {Ω : Type*} (j : Fin n)
    (S : Ω → Fin n → 𝒮) (ω : Ω) : ℝ := (rankGeCount (S ω) j : ℝ) / (n : ℝ)
/-- Definitional unfolding of `rankPValueAt`. -/
lemma rankPValueAt_def {n : ℕ} {𝒮 : Type*} [LE 𝒮] {Ω : Type*} (j : Fin n) (S : Ω → Fin n → 𝒮) :
    rankPValueAt j S = fun ω ↦ (rankGeCount (S ω) j : ℝ) / (n : ℝ) := rfl
/-- Pointwise evaluation of `rankPValueAt`. -/
@[simp, grind =]
lemma rankPValueAt_apply {n : ℕ} {𝒮 : Type*} [LE 𝒮] {Ω : Type*} (j : Fin n)
    (S : Ω → Fin n → 𝒮) (ω : Ω) : rankPValueAt j S ω = (rankGeCount (S ω) j : ℝ) / (n : ℝ) := rfl

/-- Normalized rank $p$-value at coordinate $0 \in \mathrm{Fin}\,n$ for `[NeZero n]`. -/
noncomputable def rankPValue {n : ℕ} [NeZero n] {𝒮 : Type*} [LE 𝒮] {Ω : Type*}
    (S : Ω → Fin n → 𝒮) (ω : Ω) : ℝ := rankPValueAt (0 : Fin n) S ω
/-- Definitional unfolding of `rankPValue`. -/
lemma rankPValue_def {n : ℕ} [NeZero n] {𝒮 : Type*} [LE 𝒮] {Ω : Type*} (S : Ω → Fin n → 𝒮) :
    rankPValue S = rankPValueAt (0 : Fin n) S := rfl
/-- Pointwise evaluation of `rankPValue`. -/
@[simp, grind =]
lemma rankPValue_apply {n : ℕ} [NeZero n] {𝒮 : Type*} [LE 𝒮] {Ω : Type*} (S : Ω → Fin n → 𝒮)
    (ω : Ω) : rankPValue S ω = rankPValueAt (0 : Fin n) S ω := rfl

/-- Conformal rank $p$-value comparing $S_{N+1}$ against $S_1, \dots, S_N$:
$\frac{1}{N+1}\bigl(1 + \sum_{i=1}^N \mathbf{1}_{S_i(\omega) \le S_{N+1}(\omega)}\bigr)$. -/
noncomputable def conformalRankPValue {N : ℕ} {𝒮 : Type*} [LE 𝒮] {Ω : Type*}
    (S : Ω → Fin (N + 1) → 𝒮) (ω : Ω) : ℝ :=
  (1 + (by classical exact ((Finset.univ.filter fun i : Fin N ↦
    S ω i.castSucc ≤ S ω (Fin.last N)).card : ℝ))) / ((N : ℝ) + 1)
/-- Definitional unfolding of `conformalRankPValue`. -/
lemma conformalRankPValue_def {N : ℕ} {𝒮 : Type*} [LE 𝒮] {Ω : Type*}
    (S : Ω → Fin (N + 1) → 𝒮) :
    conformalRankPValue S = fun ω ↦ (1 + (by classical exact ((Finset.univ.filter fun i : Fin N ↦
      S ω i.castSucc ≤ S ω (Fin.last N)).card : ℝ))) / ((N : ℝ) + 1) := rfl
/-- Evaluation of `conformalRankPValue` when $(\cdot \le \cdot)$ carries `DecidableRel`. -/
@[simp, grind =]
lemma conformalRankPValue_apply {N : ℕ} {𝒮 : Type*} [LE 𝒮]
    [DecidableRel (· ≤ · : 𝒮 → 𝒮 → Prop)] {Ω : Type*} (S : Ω → Fin (N + 1) → 𝒮) (ω : Ω) :
    conformalRankPValue S ω = (1 + ((Finset.univ.filter fun i : Fin N ↦
      S ω i.castSucc ≤ S ω (Fin.last N)).card : ℝ)) / ((N : ℝ) + 1) := by
  rw [conformalRankPValue]
  exact congr_arg (fun c : ℕ ↦ (1 + (c : ℝ)) / ((N : ℝ) + 1))
    (congr_arg Finset.card (congr_arg (fun d ↦ @Finset.filter (Fin N)
      (fun i ↦ S ω i.castSucc ≤ S ω (Fin.last N)) d Finset.univ) (Subsingleton.elim _ _)))

/-- In a preorder, `conformalRankPValue` equals `rankPValueAt (Fin.last N)`. -/
theorem conformalRankPValue_eq_rankPValueAt_last {N : ℕ} {𝒮 : Type*} [Preorder 𝒮] {Ω : Type*}
    (S : Ω → Fin (N + 1) → 𝒮) (ω : Ω) :
    conformalRankPValue S ω = rankPValueAt (Fin.last N) S ω := by
  classical
  rw [conformalRankPValue_apply, rankPValueAt_apply, rankGeCount_apply]
  have huniv : (Finset.univ : Finset (Fin (N + 1))) =
      insert (Fin.last N) (Finset.univ.map Fin.castSuccEmb) := by
    ext m; exact Fin.lastCases (by simp) (fun _ ↦ by simp) m
  have hnotmem : Fin.last N ∉ (Finset.univ : Finset (Fin N)).map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  rw [huniv, Finset.filter_insert, ite_eq_left (le_refl _),
    Finset.card_insert_of_notMem (fun h ↦ hnotmem (Finset.mem_of_mem_filter _ h)),
    Finset.filter_map, Finset.card_map]
  have hflt : (Finset.univ.filter
      ((fun i : Fin (N + 1) ↦ S ω i ≤ S ω (Fin.last N)) ∘ Fin.castSuccEmb)).card =
      (Finset.univ.filter fun i : Fin N ↦ S ω i.castSucc ≤ S ω (Fin.last N)).card :=
    congr_arg Finset.card (Finset.filter_congr fun _ _ ↦ by simp)
  rw [hflt]; push_cast; ring

/-- Every coordinate count `rankGeCount s j` in a preorder is at least $1$. -/
theorem one_le_rankGeCount {n : ℕ} {𝒮 : Type*} [Preorder 𝒮] (s : Fin n → 𝒮) (j : Fin n) :
    1 ≤ rankGeCount s j := by
  classical
  rw [rankGeCount_apply]
  exact Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
/-- Every coordinate count `rankGeCount s j` is at most $n$. -/
theorem rankGeCount_le {n : ℕ} {𝒮 : Type*} [LE 𝒮] (s : Fin n → 𝒮) (j : Fin n) :
    rankGeCount s j ≤ n := by
  classical
  rw [rankGeCount_apply]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
/-- Permuting coordinates of $s$ by $\sigma$ shifts `rankGeCount` from $j$ to $\sigma(j)$. -/
theorem rankGeCount_comp_perm {n : ℕ} {𝒮 : Type*} [LE 𝒮] (s : Fin n → 𝒮)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    rankGeCount (fun i ↦ s (σ i)) j = rankGeCount s (σ j) := by
  classical
  rw [rankGeCount_apply, rankGeCount_apply]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ σ.injective h) (fun k hk ↦ ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; simpa using hk

/-- Under a preorder, `rankPValueAt j S ω` is bounded below by $1 / n$. -/
theorem one_div_le_rankPValueAt {n : ℕ} {𝒮 : Type*} [Preorder 𝒮] {Ω : Type*} (j : Fin n)
    (S : Ω → Fin n → 𝒮) (ω : Ω) : 1 / (n : ℝ) ≤ rankPValueAt j S ω := by
  rw [rankPValueAt_apply]
  exact div_le_div_of_nonneg_right (by exact_mod_cast one_le_rankGeCount (S ω) j)
    (Nat.cast_nonneg n)
/-- For any relation `LE`, `rankPValueAt j S ω` is bounded above by $1$. -/
theorem rankPValueAt_le_one {n : ℕ} {𝒮 : Type*} [LE 𝒮] {Ω : Type*} (j : Fin n)
    (S : Ω → Fin n → 𝒮) (ω : Ω) : rankPValueAt j S ω ≤ 1 := by
  rw [rankPValueAt_apply, div_le_one (Nat.cast_pos.mpr j.pos)]
  exact_mod_cast rankGeCount_le (S ω) j

private lemma rankGeCount_eq_sum_indicator {n : ℕ} {𝒮 : Type*} [LE 𝒮] (s : Fin n → 𝒮) (j : Fin n) :
    rankGeCount s j = ∑ i : Fin n, ({u : Fin n → 𝒮 | u i ≤ u j}.indicator (fun _ ↦ (1 : ℕ)) s) := by
  classical
  rw [rankGeCount_apply, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : s i ≤ s j <;> simp [h]

/-- Measurability of `ω ↦ rankGeCount (S ω) j` for measurable $S$ under `MeasurableLE 𝒮`. -/
theorem measurable_rankGeCount {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] [LE 𝒮]
    [MeasurableLE 𝒮] {n : ℕ} {S : Ω → Fin n → 𝒮} (hS : Measurable S) (j : Fin n) :
    Measurable (fun ω ↦ rankGeCount (S ω) j) := by
  have hpi : Measurable (fun s : Fin n → 𝒮 ↦ rankGeCount s j) := by
    rw [funext fun s ↦ rankGeCount_eq_sum_indicator s j]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator
      (MeasurableLE.measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
  exact hpi.comp hS
/-- Almost-everywhere measurability of `ω ↦ rankGeCount (S ω) j`. -/
theorem aemeasurable_rankGeCount {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] [LE 𝒮]
    [MeasurableLE 𝒮] {μ : Measure Ω} {n : ℕ} {S : Ω → Fin n → 𝒮} (hS : AEMeasurable S μ)
    (j : Fin n) : AEMeasurable (fun ω ↦ rankGeCount (S ω) j) μ :=
  (measurable_rankGeCount measurable_id j).comp_aemeasurable hS
/-- Measurability of `rankPValueAt j S` for measurable $S$. -/
theorem measurable_rankPValueAt {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] [LE 𝒮]
    [MeasurableLE 𝒮] {n : ℕ} {S : Ω → Fin n → 𝒮} (hS : Measurable S) (j : Fin n) :
    Measurable (rankPValueAt j S) :=
  ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_rankGeCount hS j)).div_const (n : ℝ)
/-- Almost-everywhere measurability of `rankPValueAt j S`. -/
theorem aemeasurable_rankPValueAt {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] [LE 𝒮]
    [MeasurableLE 𝒮] {μ : Measure Ω} {n : ℕ} {S : Ω → Fin n → 𝒮} (hS : AEMeasurable S μ)
    (j : Fin n) : AEMeasurable (rankPValueAt j S) μ :=
  (measurable_rankPValueAt measurable_id j).comp_aemeasurable hS
/-- Measurability of `rankPValue S` for measurable $S$. -/
theorem measurable_rankPValue {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] [LE 𝒮]
    [MeasurableLE 𝒮] {n : ℕ} [NeZero n] {S : Ω → Fin n → 𝒮} (hS : Measurable S) :
    Measurable (rankPValue S) := measurable_rankPValueAt hS (0 : Fin n)
/-- Almost-everywhere measurability of `rankPValue S`. -/
theorem aemeasurable_rankPValue {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] [LE 𝒮]
    [MeasurableLE 𝒮] {μ : Measure Ω} {n : ℕ} [NeZero n] {S : Ω → Fin n → 𝒮}
    (hS : AEMeasurable S μ) : AEMeasurable (rankPValue S) μ :=
  aemeasurable_rankPValueAt hS (0 : Fin n)
/-- Measurability of `conformalRankPValue S` for measurable $S$ under `MeasurableLE 𝒮`. -/
theorem measurable_conformalRankPValue {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    [LE 𝒮] [MeasurableLE 𝒮] {N : ℕ} {S : Ω → Fin (N + 1) → 𝒮} (hS : Measurable S) :
    Measurable (conformalRankPValue S) := by
  classical
  have h_eq : conformalRankPValue (id : (Fin (N + 1) → 𝒮) → Fin (N + 1) → 𝒮) = fun s ↦
      (1 + ∑ i : Fin N, ({u : Fin (N + 1) → 𝒮 | u i.castSucc ≤ u (Fin.last N)}.indicator
        (fun _ ↦ (1 : ℝ)) s)) / ((N : ℝ) + 1) := by
    ext s; rw [conformalRankPValue_apply, id_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    have hsum_eq : (∑ x : Fin N, if s x.castSucc ≤ s (Fin.last N) then (1 : ℝ) else 0) =
        ∑ i : Fin N, ({u : Fin (N + 1) → 𝒮 | u i.castSucc ≤ u (Fin.last N)}.indicator
          (fun _ ↦ (1 : ℝ)) s) :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases h : s i.castSucc ≤ s (Fin.last N) <;> simp [h]
    rw [hsum_eq]
  have hpi : Measurable (conformalRankPValue (id : (Fin (N + 1) → 𝒮) → Fin (N + 1) → 𝒮)) := by
    rw [h_eq]
    refine (measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)).div_const _
    exact measurable_const.indicator (MeasurableLE.measurableSet_le
      (measurable_pi_apply i.castSucc) (measurable_pi_apply (Fin.last N)))
  exact hpi.comp hS
/-- Almost-everywhere measurability of `conformalRankPValue S`. -/
theorem aemeasurable_conformalRankPValue {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    [LE 𝒮] [MeasurableLE 𝒮] {μ : Measure Ω} {N : ℕ} {S : Ω → Fin (N + 1) → 𝒮}
    (hS : AEMeasurable S μ) : AEMeasurable (conformalRankPValue S) μ :=
  (measurable_conformalRankPValue measurable_id).comp_aemeasurable hS

private lemma exists_forall_le_of_nonempty {ι 𝒮 : Type*} [Preorder 𝒮]
    [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] (s : ι → 𝒮) {A : Finset ι} (hA : A.Nonempty) :
    ∃ m ∈ A, ∀ a ∈ A, s a ≤ s m := by
  induction A using Finset.cons_induction with
  | empty => exact absurd hA Finset.not_nonempty_empty
  | cons x B hx ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨x, Finset.mem_cons_self x ∅, fun a ha ↦ (Finset.mem_cons.mp ha).elim
        (fun h ↦ h ▸ le_rfl) (fun h ↦ absurd h (Finset.notMem_empty a))⟩
    · obtain ⟨m, hmB, hm⟩ := ih hB
      rcases Std.Total.total (r := (· ≤ ·)) (s x) (s m) with hxm | hmx
      · exact ⟨m, Finset.mem_cons_of_mem hmB, fun a ha ↦
          (Finset.mem_cons.mp ha).elim (fun h ↦ h ▸ hxm) (hm a)⟩
      · exact ⟨x, Finset.mem_cons_self x B, fun a ha ↦
          (Finset.mem_cons.mp ha).elim (fun h ↦ h ▸ le_rfl) (fun haB ↦ (hm a haB).trans hmx)⟩

/-- Combinatorial core in a total preorder: at most $k$ indices satisfy `rankGeCount s i ≤ k`. -/
theorem card_filter_rankGeCount_le {n : ℕ} {𝒮 : Type*} [Preorder 𝒮]
    [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] (s : Fin n → 𝒮) (k : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ rankGeCount s i ≤ k).card ≤ k := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ rankGeCount s i ≤ k
  change A.card ≤ k; rcases A.eq_empty_or_nonempty with h_empty | hA
  · simp [h_empty]
  · obtain ⟨m, hmA, hm⟩ := exists_forall_le_of_nonempty s hA
    have hsub : A ⊆ Finset.univ.filter fun i : Fin n ↦ s i ≤ s m := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hm a ha⟩
    exact (Finset.card_le_card hsub).trans
      ((rankGeCount_apply s m).symm.trans_le (Finset.mem_filter.mp hmA).2)

/-- Uniform probability law on the discrete grid $\{1/n, 2/n, \dots, 1\} \subseteq \mathbb{R}$. -/
noncomputable def uniformGridLaw (n : ℕ) : Measure ℝ :=
  (uniformOn (Set.univ : Set (Fin n))).map (fun k : Fin n ↦ ((k.1 + 1 : ℝ) / (n : ℝ)))
/-- Definitional unfolding of `uniformGridLaw`. -/
lemma uniformGridLaw_def (n : ℕ) : uniformGridLaw n =
    (uniformOn (Set.univ : Set (Fin n))).map (fun k : Fin n ↦ ((k.1 + 1 : ℝ) / (n : ℝ))) := rfl
instance instIsProbabilityMeasureUniformGridLaw (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformGridLaw n) :=
  isProbabilityMeasure_map_of_aemeasurable (measurable_of_finite _).aemeasurable

/-- Continuous uniform law on $[0, 1] \subseteq \mathbb{R}$. -/
noncomputable def unitIntervalUniformLaw : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
/-- Definitional unfolding of `unitIntervalUniformLaw`. -/
lemma unitIntervalUniformLaw_def :
    unitIntervalUniformLaw = Measure.restrict volume (Set.Icc (0 : ℝ) 1) := rfl
/-- `unitIntervalUniformLaw` equals `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem unitIntervalUniformLaw_eq_uniformMeasure :
    unitIntervalUniformLaw = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [unitIntervalUniformLaw_def, TauCeti.Probability.uniformMeasure_eq_smul]
  have h1 : (ENNReal.ofReal (1 - 0))⁻¹ = (1 : ℝ≥0∞) := by norm_num
  rw [h1, one_smul]; exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
instance instIsProbabilityMeasureUnitIntervalUniformLaw :
    IsProbabilityMeasure unitIntervalUniformLaw := by
  rw [unitIntervalUniformLaw_eq_uniformMeasure]; infer_instance

private lemma cdf_unitIntervalUniformLaw_le_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    cdf unitIntervalUniformLaw α ≤ α := by
  rw [unitIntervalUniformLaw_eq_uniformMeasure, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  split_ifs with h0 h1
  · exact hα
  · exact h1
  · linarith

private lemma card_filter_grid_eq (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (Finset.univ.filter fun k : Fin n ↦ ((k.1 + 1 : ℝ) / (n : ℝ)) ≤ z).card =
      min n ⌊z * (n : ℝ)⌋₊ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hbij : Finset.image Fin.val
        (Finset.univ.filter fun k : Fin n ↦ ((k.1 + 1 : ℝ) / (n : ℝ)) ≤ z) =
        Finset.range (min n ⌊z * (n : ℝ)⌋₊) := by
      ext j; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      refine ⟨?_, fun hjm ↦ ⟨⟨j, lt_of_lt_of_le hjm (Nat.min_le_left n _)⟩, ?_, rfl⟩⟩
      · rintro ⟨k, hk, rfl⟩
        have hk_mul : ((k.1 + 1 : ℕ) : ℝ) ≤ z * (n : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using (div_le_iff₀ hn_pos).mp hk
        exact Nat.lt_min.mpr ⟨k.2, (Nat.le_floor_iff (mul_nonneg hz hn_pos.le)).mpr hk_mul⟩
      · have hj_mul : ((j + 1 : ℕ) : ℝ) ≤ z * (n : ℝ) :=
          (Nat.cast_le.mpr (Nat.lt_min.mp hjm).2).trans (Nat.floor_le (mul_nonneg hz hn_pos.le))
        exact (div_le_iff₀ hn_pos).mpr (by simpa [Nat.cast_add, Nat.cast_one] using hj_mul)
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]

/-- First-order stochastic dominance of `uniformGridLaw n` over `unitIntervalUniformLaw`. -/
theorem stochasticallyLe_unitIntervalUniformLaw_uniformGridLaw (n : ℕ) [NeZero n] :
    StochasticallyLe unitIntervalUniformLaw (uniformGridLaw n) := by
  rw [stochasticallyLe_iff_cdf_le]; intro z
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [unitIntervalUniformLaw_eq_uniformMeasure, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  split_ifs with hz0 hz1
  · rw [uniformGridLaw_def, TauCeti.Probability.cdf_map_uniformOn_univ]
    have hempty : (Finset.univ.filter fun k : Fin n ↦ ((k.1 + 1 : ℝ) / (n : ℝ)) ≤ z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ ↦ by
        have hpos : 0 < ((k.1 + 1 : ℝ) / (n : ℝ)) := by positivity
        linarith
    simp [hempty]
  · exact cdf_le_one _ z
  · have hz_nonneg : 0 ≤ z := le_of_lt (lt_of_not_ge hz0)
    rw [uniformGridLaw_def, TauCeti.Probability.cdf_map_uniformOn_univ, Fintype.card_fin,
      card_filter_grid_eq n hz_nonneg]
    have hdiv : ((min n ⌊z * (n : ℝ)⌋₊ : ℕ) : ℝ) / (n : ℝ) ≤ z := (div_le_iff₀ hn_pos).mpr
      ((Nat.cast_le.mpr (Nat.min_le_right n _)).trans (Nat.floor_le (by positivity)))
    linarith

private lemma measureReal_rankGeCount_le {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {S : Ω → Fin n → 𝒮} (hS_meas : AEMeasurable S μ)
    (hS : IsExchangeable S μ) (j : Fin n) (k : ℕ) :
    μ.real {ω | rankGeCount (S ω) j ≤ k} ≤ (k : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let S' : Ω → Fin n → 𝒮 := hS_meas.mk S
  have h_swap_eq (i : Fin n) :
      μ.real {ω | rankGeCount (S' ω) i ≤ k} = μ.real {ω | rankGeCount (S ω) j ≤ k} := by
    have hmk : μ.real {ω | rankGeCount (S' ω) i ≤ k} = μ.real {ω | rankGeCount (S ω) i ≤ k} := by
      refine measureReal_congr ?_; filter_upwards [hS_meas.ae_eq_mk] with ω hω; simp [S', hω]
    have hperm := hS.measureReal_preimage_comp_perm hS_meas (Equiv.swap j i)
      (measurableSet_Iic.preimage (measurable_rankGeCount measurable_id j) :
        MeasurableSet {s : Fin n → 𝒮 | rankGeCount s j ≤ k})
    have hpre : {ω | rankGeCount (fun m ↦ S ω (Equiv.swap j i m)) j ≤ k} =
        {ω | rankGeCount (S ω) i ≤ k} := by ext ω; simp [rankGeCount_comp_perm]
    rw [hmk, ← hpre]; exact hperm
  have h_meas_set (i : Fin n) : MeasurableSet {ω | rankGeCount (S' ω) i ≤ k} :=
    measurableSet_Iic.preimage (measurable_rankGeCount hS_meas.measurable_mk i)
  have h_ind_int (i : Fin n) :
      Integrable ({ω | rankGeCount (S' ω) i ≤ k}.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (h_meas_set i)
  have hsum : (n : ℝ) * μ.real {ω | rankGeCount (S ω) j ≤ k} =
      ∫ ω, ∑ i : Fin n, {ω' | rankGeCount (S' ω') i ≤ k}.indicator (1 : Ω → ℝ) ω ∂μ := by
    calc (n : ℝ) * μ.real {ω | rankGeCount (S ω) j ≤ k}
        = ∑ i : Fin n, μ.real {ω | rankGeCount (S ω) j ≤ k} := by simp
      _ = ∑ i : Fin n, ∫ ω, {ω' | rankGeCount (S' ω') i ≤ k}.indicator (1 : Ω → ℝ) ω ∂μ :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← h_swap_eq i, integral_indicator_one (h_meas_set i)]
      _ = _ := (integral_finsetSum Finset.univ fun i _ ↦ h_ind_int i).symm
  have hpointwise (ω : Ω) :
      (∑ i : Fin n, {ω' | rankGeCount (S' ω') i ≤ k}.indicator (1 : Ω → ℝ) ω) ≤ (k : ℝ) := by
    have hcard : (∑ i : Fin n, {ω' | rankGeCount (S' ω') i ≤ k}.indicator (1 : Ω → ℝ) ω) =
        ((Finset.univ.filter fun i : Fin n ↦ rankGeCount (S' ω) i ≤ k).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : rankGeCount (S' ω) i ≤ k <;> simp [h]
    rw [hcard]; exact_mod_cast card_filter_rankGeCount_le (S' ω) k
  refine (le_div_iff₀' hn_pos).mpr ?_; rw [hsum]
  exact (integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ h_ind_int i)
    (integrable_const (k : ℝ)) hpointwise).trans_eq (by simp)

/-- First-order stochastic dominance of `rankPValueAt j S` over `uniformGridLaw n`. -/
theorem stochasticallyLe_uniformGridLaw_map_rankPValueAt {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {S : Ω → Fin n → 𝒮}
    (hS_meas : AEMeasurable S μ) (hS : IsExchangeable S μ) (j : Fin n) :
    StochasticallyLe (uniformGridLaw n) (μ.map (rankPValueAt j S)) := by
  have : IsProbabilityMeasure (μ.map (rankPValueAt j S)) :=
    isProbabilityMeasure_map_of_aemeasurable (aemeasurable_rankPValueAt hS_meas j)
  rw [stochasticallyLe_iff_cdf_le]; intro z
  rw [Measure.cdf_map μ (rankPValueAt j S) (aemeasurable_rankPValueAt hS_meas j) z]
  rcases lt_or_ge z 0 with hz_neg | hz_nonneg
  · have hempty : (rankPValueAt j S ⁻¹' Iic z) = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      have hpos : 0 < 1 / (n : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n); positivity
      exact hz_neg.trans_le ((le_of_lt hpos).trans (one_div_le_rankPValueAt j S ω))
    rw [hempty, measureReal_empty]; exact cdf_nonneg _ z
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [uniformGridLaw_def, TauCeti.Probability.cdf_map_uniformOn_univ, Fintype.card_fin,
      card_filter_grid_eq n hz_nonneg]
    let k : ℕ := min n ⌊z * (n : ℝ)⌋₊
    have hpre_eq : (rankPValueAt j S ⁻¹' Iic z) = {ω | rankGeCount (S ω) j ≤ k} := by
      ext ω; simp only [mem_preimage, mem_Iic, rankPValueAt_apply, mem_ofPred_eq, k, Nat.le_min]
      exact ⟨fun hz ↦ ⟨rankGeCount_le (S ω) j,
        (Nat.le_floor_iff (by positivity)).mpr ((div_le_iff₀ hn_pos).mp hz)⟩,
        fun ⟨_, hfloor⟩ ↦ (div_le_iff₀ hn_pos).mpr
          ((Nat.cast_le.mpr hfloor).trans (Nat.floor_le (by positivity)))⟩
    rw [hpre_eq]; exact measureReal_rankGeCount_le hS_meas hS j k
/-- First-order stochastic dominance of `rankPValue S` over `uniformGridLaw n`. -/
theorem stochasticallyLe_uniformGridLaw_map_rankPValue {Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {S : Ω → Fin n → 𝒮}
    (hS_meas : AEMeasurable S μ) (hS : IsExchangeable S μ) :
    StochasticallyLe (uniformGridLaw n) (μ.map (rankPValue S)) :=
  stochasticallyLe_uniformGridLaw_map_rankPValueAt hS_meas hS (0 : Fin n)
/-- Two-step first-order stochastic dominance chain for `rankPValue S`. -/
theorem rankPValue_fosd_chain {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] [Preorder 𝒮]
    [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {S : Ω → Fin n → 𝒮} (hS_meas : AEMeasurable S μ) (hS : IsExchangeable S μ) :
    StochasticallyLe (uniformGridLaw n) (μ.map (rankPValue S)) ∧
      StochasticallyLe unitIntervalUniformLaw (uniformGridLaw n) :=
  ⟨stochasticallyLe_uniformGridLaw_map_rankPValue hS_meas hS,
    stochasticallyLe_unitIntervalUniformLaw_uniformGridLaw n⟩

/-- Validity of `rankPValueAt j S` for an exchangeable tuple $S$ in a measurable total preorder. -/
theorem isValidPValue_rankPValueAt {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {S : Ω → Fin n → 𝒮} (hS_meas : AEMeasurable S μ)
    (hS : IsExchangeable S μ) (j : Fin n) : IsValidPValue (rankPValueAt j S) μ := by
  have : IsProbabilityMeasure (μ.map (rankPValueAt j S)) :=
    isProbabilityMeasure_map_of_aemeasurable (aemeasurable_rankPValueAt hS_meas j)
  have hfosd : StochasticallyLe unitIntervalUniformLaw (μ.map (rankPValueAt j S)) :=
    (stochasticallyLe_unitIntervalUniformLaw_uniformGridLaw n).trans
      (stochasticallyLe_uniformGridLaw_map_rankPValueAt hS_meas hS j)
  rw [isValidPValue_iff_cdf_map_le (aemeasurable_rankPValueAt hS_meas j)]
  exact fun α hα ↦ (hfosd.cdf_le α).trans (cdf_unitIntervalUniformLaw_le_of_nonneg hα)
/-- Validity of `rankPValue S` for an exchangeable tuple $S$ in a measurable total preorder. -/
theorem isValidPValue_rankPValue {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] [Preorder 𝒮]
    [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {S : Ω → Fin n → 𝒮} (hS_meas : AEMeasurable S μ) (hS : IsExchangeable S μ) :
    IsValidPValue (rankPValue S) μ := isValidPValue_rankPValueAt hS_meas hS (0 : Fin n)
/-- Validity of `conformalRankPValue S` for an exchangeable tuple $S$ in a measurable total
preorder. -/
theorem isValidPValue_conformalRankPValue {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮]
    [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {S : Ω → Fin (N + 1) → 𝒮} (hS_meas : AEMeasurable S μ)
    (hS : IsExchangeable S μ) : IsValidPValue (conformalRankPValue S) μ := by
  rw [funext fun ω ↦ conformalRankPValue_eq_rankPValueAt_last S ω]
  exact isValidPValue_rankPValueAt hS_meas hS (Fin.last N)

/-! ### 4. Leave-One-Out Vectors and Deterministic Full Conformal Prediction -/

/-- Leave-one-out subtuple $z_{-i} \in \mathcal{Z}^N$ omitting coordinate $i$. -/
def leaveOneOut {N : ℕ} {𝒵 : Type*} (z : Fin (N + 1) → 𝒵) (i : Fin (N + 1)) : Fin N → 𝒵 :=
  fun k ↦ z (i.succAbove k)
/-- Definitional unfolding of `leaveOneOut`. -/
lemma leaveOneOut_def {N : ℕ} {𝒵 : Type*} (z : Fin (N + 1) → 𝒵) (i : Fin (N + 1)) :
    leaveOneOut z i = fun k ↦ z (i.succAbove k) := rfl
/-- Coordinate evaluation of `leaveOneOut`. -/
@[simp, grind =]
lemma leaveOneOut_apply {N : ℕ} {𝒵 : Type*} (z : Fin (N + 1) → 𝒵) (i : Fin (N + 1))
    (k : Fin N) : leaveOneOut z i k = z (i.succAbove k) := rfl

/-- Leave-one-out reindexed tuple $(z_{-i}, z_i) \in \mathcal{Z}^{N+1}$ placing $z_i$ last. -/
def leaveOneOutVec {N : ℕ} {𝒵 : Type*} (z : Fin (N + 1) → 𝒵) (i : Fin (N + 1)) :
    Fin (N + 1) → 𝒵 := Fin.snoc (leaveOneOut z i) (z i)
/-- Definitional unfolding of `leaveOneOutVec`. -/
lemma leaveOneOutVec_def {N : ℕ} {𝒵 : Type*} (z : Fin (N + 1) → 𝒵) (i : Fin (N + 1)) :
    leaveOneOutVec z i = Fin.snoc (leaveOneOut z i) (z i) := rfl
/-- Evaluation of `leaveOneOutVec` on `k.castSucc`. -/
@[simp, grind =]
lemma leaveOneOutVec_castSucc {N : ℕ} {𝒵 : Type*} (z : Fin (N + 1) → 𝒵) (i : Fin (N + 1))
    (k : Fin N) : leaveOneOutVec z i k.castSucc = z (i.succAbove k) := by simp [leaveOneOutVec_def]
/-- Evaluation of `leaveOneOutVec` on `Fin.last N`. -/
@[simp, grind =]
lemma leaveOneOutVec_last {N : ℕ} {𝒵 : Type*} (z : Fin (N + 1) → 𝒵) (i : Fin (N + 1)) :
    leaveOneOutVec z i (Fin.last N) = z i := by simp [leaveOneOutVec_def]
/-- At `i = Fin.last N`, `leaveOneOutVec` is the identity on $\mathcal{Z}^{N+1}$. -/
@[simp, grind =]
lemma leaveOneOutVec_last_index {N : ℕ} {𝒵 : Type*} (z : Fin (N + 1) → 𝒵) :
    leaveOneOutVec z (Fin.last N) = z := by
  ext m; exact Fin.lastCases (by simp) (fun _ ↦ by simp) m

/-- Action of $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$ on the first $N$ coordinates of $z$. -/
def permuteFirstN {N : ℕ} {𝒵 : Type*} (σ : Equiv.Perm (Fin N)) (z : Fin (N + 1) → 𝒵) :
    Fin (N + 1) → 𝒵 := Fin.snoc (fun k : Fin N ↦ z (σ k).castSucc) (z (Fin.last N))
/-- Definitional unfolding of `permuteFirstN`. -/
lemma permuteFirstN_def {N : ℕ} {𝒵 : Type*} (σ : Equiv.Perm (Fin N)) (z : Fin (N + 1) → 𝒵) :
    permuteFirstN σ z = Fin.snoc (fun k : Fin N ↦ z (σ k).castSucc) (z (Fin.last N)) := rfl
/-- Evaluation of `permuteFirstN` on `k.castSucc`. -/
@[simp, grind =]
lemma permuteFirstN_castSucc {N : ℕ} {𝒵 : Type*} (σ : Equiv.Perm (Fin N))
    (z : Fin (N + 1) → 𝒵) (k : Fin N) : permuteFirstN σ z k.castSucc = z (σ k).castSucc := by
  simp [permuteFirstN_def]
/-- Evaluation of `permuteFirstN` on `Fin.last N`. -/
@[simp, grind =]
lemma permuteFirstN_last {N : ℕ} {𝒵 : Type*} (σ : Equiv.Perm (Fin N)) (z : Fin (N + 1) → 𝒵) :
    permuteFirstN σ z (Fin.last N) = z (Fin.last N) := by simp [permuteFirstN_def]
/-- The identity permutation acts trivially via `permuteFirstN`. -/
@[simp, grind =]
lemma permuteFirstN_one {N : ℕ} {𝒵 : Type*} (z : Fin (N + 1) → 𝒵) :
    permuteFirstN (1 : Equiv.Perm (Fin N)) z = z := by
  ext m; exact Fin.lastCases (by simp) (fun _ ↦ by simp) m
/-- Composition law for `permuteFirstN` under permutation multiplication. -/
lemma permuteFirstN_mul {N : ℕ} {𝒵 : Type*} (σ τ : Equiv.Perm (Fin N)) (z : Fin (N + 1) → 𝒵) :
    permuteFirstN (σ * τ) z = permuteFirstN τ (permuteFirstN σ z) := by
  ext m; exact Fin.lastCases (by simp) (fun _ ↦ by simp) m

/-- Measurability of `z ↦ leaveOneOut z i` on product measurable spaces. -/
theorem measurable_leaveOneOut {N : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] (i : Fin (N + 1)) :
    Measurable (fun z : Fin (N + 1) → 𝒵 ↦ leaveOneOut z i) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (i.succAbove k)
/-- Measurability of `z ↦ leaveOneOutVec z i` on product measurable spaces. -/
theorem measurable_leaveOneOutVec {N : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] (i : Fin (N + 1)) :
    Measurable (fun z : Fin (N + 1) → 𝒵 ↦ leaveOneOutVec z i) :=
  Measurable.of_eval fun m ↦ Fin.lastCases (by simpa using measurable_pi_apply i)
    (fun k ↦ by simpa using measurable_pi_apply (i.succAbove k)) m
/-- Measurability of `permuteFirstN σ` on product measurable spaces. -/
theorem measurable_permuteFirstN {N : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] (σ : Equiv.Perm (Fin N)) :
    Measurable (permuteFirstN σ : (Fin (N + 1) → 𝒵) → Fin (N + 1) → 𝒵) :=
  Measurable.of_eval fun m ↦ Fin.lastCases (by simpa using measurable_pi_apply (Fin.last N))
    (fun k ↦ by simpa using measurable_pi_apply (σ k).castSucc) m

private noncomputable def succAboveComplEquiv {N : ℕ}
    (j : Fin (N + 1)) : Fin N ≃ {x : Fin (N + 1) // x ≠ j} :=
  Equiv.ofBijective (fun k : Fin N ↦ ⟨j.succAbove k, Fin.succAbove_ne j k⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.ext_iff.mp h),
      fun ⟨_, hx⟩ ↦ let ⟨k, hk⟩ := Fin.exists_succAbove_eq hx; ⟨k, Subtype.ext hk⟩⟩

/-- Leave-one-out permutation reindexing: `leaveOneOutVec (z ∘ π) i = permuteFirstN σ
(leaveOneOutVec z (π i))` for $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$ depending only on $\pi,
i$. -/
theorem exists_perm_leaveOneOutVec_comp_perm.{u} {N : ℕ} (π : Equiv.Perm (Fin (N + 1)))
    (i : Fin (N + 1)) : ∃ σ : Equiv.Perm (Fin N), ∀ {𝒵 : Type u} (z : Fin (N + 1) → 𝒵),
      leaveOneOutVec (fun m ↦ z (π m)) i = permuteFirstN σ (leaveOneOutVec z (π i)) := by
  let eπ : {x : Fin (N + 1) // x ≠ i} ≃ {y : Fin (N + 1) // y ≠ π i} :=
    ⟨fun x ↦ ⟨π x.1, fun h ↦ x.2 (π.injective h)⟩,
      fun y ↦ ⟨π.symm y.1, fun h ↦ y.2 (by simp [← h])⟩,
      fun x ↦ Subtype.ext (π.symm_apply_apply x.1), fun y ↦ Subtype.ext (π.apply_symm_apply y.1)⟩
  let σ : Equiv.Perm (Fin N) :=
    (succAboveComplEquiv i).trans (eπ.trans (succAboveComplEquiv (π i)).symm)
  refine ⟨σ, fun z ↦ ?_⟩; ext m; refine Fin.lastCases (by simp) (fun k ↦ ?_) m
  have h_eq : succAboveComplEquiv (π i) (σ k) = eπ (succAboveComplEquiv i k) := by simp [σ]
  have hval : (π i).succAbove (σ k) = π (i.succAbove k) := congr_arg Subtype.val h_eq
  simp [hval]

/-- First-$N$ permutation invariance of $t : \mathcal{Z}^{N+1} \to \mathcal{S}$. -/
def IsFirstNPermInvariant {N : ℕ} {𝒵 𝒮 : Type*} (t : (Fin (N + 1) → 𝒵) → 𝒮) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (z : Fin (N + 1) → 𝒵), t (permuteFirstN σ z) = t z
/-- Definitional unfolding of `IsFirstNPermInvariant`. -/
lemma isFirstNPermInvariant_def {N : ℕ} {𝒵 𝒮 : Type*} (t : (Fin (N + 1) → 𝒵) → 𝒮) :
    IsFirstNPermInvariant t =
      (∀ (σ : Equiv.Perm (Fin N)) (z : Fin (N + 1) → 𝒵), t (permuteFirstN σ z) = t z) := rfl
/-- Characterization of `IsFirstNPermInvariant`. -/
@[simp, grind =]
lemma isFirstNPermInvariant_iff {N : ℕ} {𝒵 𝒮 : Type*} {t : (Fin (N + 1) → 𝒵) → 𝒮} :
    IsFirstNPermInvariant t ↔
      ∀ (σ : Equiv.Perm (Fin N)) (z : Fin (N + 1) → 𝒵), t (permuteFirstN σ z) = t z := Iff.rfl

/-- Leave-one-out deterministic non-conformity score vector $s_i = t(z_{-i}, z_i)$. -/
def detConformalScores {N : ℕ} {𝒵 𝒮 : Type*} (t : (Fin (N + 1) → 𝒵) → 𝒮)
    (z : Fin (N + 1) → 𝒵) : Fin (N + 1) → 𝒮 := fun i ↦ t (leaveOneOutVec z i)
/-- Definitional unfolding of `detConformalScores`. -/
lemma detConformalScores_def {N : ℕ} {𝒵 𝒮 : Type*} (t : (Fin (N + 1) → 𝒵) → 𝒮)
    (z : Fin (N + 1) → 𝒵) : detConformalScores t z = fun i ↦ t (leaveOneOutVec z i) := rfl
/-- Coordinate evaluation of `detConformalScores`. -/
@[simp, grind =]
lemma detConformalScores_apply {N : ℕ} {𝒵 𝒮 : Type*} (t : (Fin (N + 1) → 𝒵) → 𝒮)
    (z : Fin (N + 1) → 𝒵) (i : Fin (N + 1)) :
    detConformalScores t z i = t (leaveOneOutVec z i) := rfl
/-- Measurability of `detConformalScores t` for measurable $t$. -/
theorem measurable_detConformalScores {N : ℕ} {𝒵 𝒮 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒮]
    {t : (Fin (N + 1) → 𝒵) → 𝒮} (ht : Measurable t) : Measurable (detConformalScores t) :=
  Measurable.of_eval fun i ↦ ht.comp (measurable_leaveOneOutVec i)

/-- Conformal $p$-value induced by a deterministic non-conformity score function $t$. -/
noncomputable def detConformalPValue {N : ℕ} {𝒵 𝒮 : Type*} [LE 𝒮]
    (t : (Fin (N + 1) → 𝒵) → 𝒮) (z : Fin (N + 1) → 𝒵) : ℝ :=
  conformalRankPValue (fun u ↦ detConformalScores t u) z
/-- Definitional unfolding of `detConformalPValue`. -/
lemma detConformalPValue_def {N : ℕ} {𝒵 𝒮 : Type*} [LE 𝒮] (t : (Fin (N + 1) → 𝒵) → 𝒮) :
    detConformalPValue t = conformalRankPValue (fun u ↦ detConformalScores t u) := rfl
/-- Pointwise evaluation of `detConformalPValue`. -/
@[simp, grind =]
lemma detConformalPValue_apply {N : ℕ} {𝒵 𝒮 : Type*} [LE 𝒮] (t : (Fin (N + 1) → 𝒵) → 𝒮)
    (z : Fin (N + 1) → 𝒵) :
    detConformalPValue t z = conformalRankPValue (fun u ↦ detConformalScores t u) z := rfl
/-- Measurability of `detConformalPValue t` for measurable $t$ under `MeasurableLE 𝒮`. -/
theorem measurable_detConformalPValue {N : ℕ} {𝒵 𝒮 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒮]
    [LE 𝒮] [MeasurableLE 𝒮] {t : (Fin (N + 1) → 𝒵) → 𝒮} (ht : Measurable t) :
    Measurable (detConformalPValue t) :=
  measurable_conformalRankPValue (measurable_detConformalScores ht)

/-- Full conformal prediction confidence set at miscoverage level $\alpha$. -/
def detConfidenceSet {N : ℕ} {𝒳 𝒴 𝒮 : Type*} [LE 𝒮]
    (t : (Fin (N + 1) → 𝒳 × 𝒴) → 𝒮) (α : ℝ) (zTrain : Fin N → 𝒳 × 𝒴) (xNew : 𝒳) : Set 𝒴 :=
  {y : 𝒴 | α ≤ detConformalPValue t (Fin.snoc zTrain (xNew, y))}
/-- Definitional unfolding of `detConfidenceSet`. -/
lemma detConfidenceSet_def {N : ℕ} {𝒳 𝒴 𝒮 : Type*} [LE 𝒮]
    (t : (Fin (N + 1) → 𝒳 × 𝒴) → 𝒮) (α : ℝ) (zTrain : Fin N → 𝒳 × 𝒴) (xNew : 𝒳) :
    detConfidenceSet t α zTrain xNew =
      {y : 𝒴 | α ≤ detConformalPValue t (Fin.snoc zTrain (xNew, y))} := rfl
/-- Membership characterization for `detConfidenceSet`. -/
@[simp, grind =]
lemma mem_detConfidenceSet_iff {N : ℕ} {𝒳 𝒴 𝒮 : Type*} [LE 𝒮]
    {t : (Fin (N + 1) → 𝒳 × 𝒴) → 𝒮} {α : ℝ} {zTrain : Fin N → 𝒳 × 𝒴} {xNew : 𝒳} {y : 𝒴} :
    y ∈ detConfidenceSet t α zTrain xNew ↔
      α ≤ detConformalPValue t (Fin.snoc zTrain (xNew, y)) := Iff.rfl

/-- Permutation equivariance of `detConformalScores` under `IsFirstNPermInvariant t`. -/
theorem detConformalScores_comp_perm {N : ℕ} {𝒵 𝒮 : Type*} {t : (Fin (N + 1) → 𝒵) → 𝒮}
    (ht : IsFirstNPermInvariant t) (π : Equiv.Perm (Fin (N + 1))) (z : Fin (N + 1) → 𝒵) :
    detConformalScores t (fun m ↦ z (π m)) = fun i ↦ detConformalScores t z (π i) := by
  ext i; obtain ⟨σ, hσ⟩ := exists_perm_leaveOneOutVec_comp_perm π i
  rw [detConformalScores_apply, detConformalScores_apply, hσ z, ht σ]

/-- Exchangeability of `ω ↦ detConformalScores t (Z ω)` for exchangeable $Z$. -/
theorem isExchangeable_detConformalScores {Ω 𝒵 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒮] {μ : Measure Ω} {N : ℕ} {t : (Fin (N + 1) → 𝒵) → 𝒮} (ht_meas : Measurable t)
    (ht_inv : IsFirstNPermInvariant t) {Z : Ω → Fin (N + 1) → 𝒵} (hZ_meas : AEMeasurable Z μ)
    (hZ : IsExchangeable Z μ) : IsExchangeable (fun ω ↦ detConformalScores t (Z ω)) μ := by
  intro π
  have hd_meas : Measurable (detConformalScores t) := measurable_detConformalScores ht_meas
  have hcomp : (fun ω i ↦ detConformalScores t (Z ω) (π i)) =
      detConformalScores t ∘ fun ω m ↦ Z ω (π m) :=
    funext fun ω ↦ (detConformalScores_comp_perm ht_inv π (Z ω)).symm
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hd_meas.aemeasurable
    (ProbabilityTheory.aemeasurable_comp_perm hZ_meas π), hZ π,
    AEMeasurable.map_map_of_aemeasurable hd_meas.aemeasurable hZ_meas]; rfl

/-- Validity of `ω ↦ detConformalPValue t (Z ω)` on a probability space for exchangeable $Z$. -/
theorem isValidPValue_detConformalPValue {Ω 𝒵 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒮] [Preorder 𝒮] [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {t : (Fin (N + 1) → 𝒵) → 𝒮}
    (ht_meas : Measurable t) (ht_inv : IsFirstNPermInvariant t) {Z : Ω → Fin (N + 1) → 𝒵}
    (hZ_meas : AEMeasurable Z μ) (hZ : IsExchangeable Z μ) :
    IsValidPValue (fun ω ↦ detConformalPValue t (Z ω)) μ :=
  isValidPValue_conformalRankPValue
    ((measurable_detConformalScores ht_meas).comp_aemeasurable hZ_meas)
    (isExchangeable_detConformalScores ht_meas ht_inv hZ_meas hZ)

/-- Marginal coverage guarantee $1 - \alpha \le \mu_{\mathbb{R}}\{Y_{N+1} \in
\mathrm{detConfidenceSet}\}$ for deterministic full conformal prediction. -/
theorem measureReal_mem_detConfidenceSet_ge {Ω 𝒳 𝒴 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒮] [Preorder 𝒮]
    [Std.Total (· ≤ · : 𝒮 → 𝒮 → Prop)] [MeasurableLE 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} {t : (Fin (N + 1) → 𝒳 × 𝒴) → 𝒮} (ht_meas : Measurable t)
    (ht_inv : IsFirstNPermInvariant t) {Z : Ω → Fin (N + 1) → 𝒳 × 𝒴} (hZ_meas : AEMeasurable Z μ)
    (hZ : IsExchangeable Z μ) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ μ.real {ω | (Z ω (Fin.last N)).2 ∈
      detConfidenceSet t α (Fin.init (Z ω)) (Z ω (Fin.last N)).1} := by
  have hvalid := isValidPValue_detConformalPValue ht_meas ht_inv hZ_meas hZ
  have hP_meas : AEMeasurable (fun ω ↦ detConformalPValue t (Z ω)) μ :=
    (measurable_detConformalPValue ht_meas).comp_aemeasurable hZ_meas
  have hcov := (isValidPValue_iff_forall_measureReal_ge_of_aemeasurable hP_meas).mp hvalid α hα
  have hset : {ω | (Z ω (Fin.last N)).2 ∈
      detConfidenceSet t α (Fin.init (Z ω)) (Z ω (Fin.last N)).1} =
      {ω | α ≤ detConformalPValue t (Z ω)} := by
    ext ω; simp [mem_detConfidenceSet_iff, Prod.mk.eta, Fin.snoc_init_self]
  rwa [hset]

/-! ### 5. Benchmark Instantiation: Sample-Mean Residual Non-Conformity Score -/

/-- Leave-one-out absolute residual non-conformity score against the sample mean of the first $N$
training responses, valued in the non-antisymmetric total preorder `FirstCoordPreorder`. -/
noncomputable def sampleMeanResidualPreorderScore {N : ℕ}
    (z : Fin (N + 1) → ℝ × ℝ) : FirstCoordPreorder :=
  ⟨|(z (Fin.last N)).2 - (∑ k : Fin N, (z k.castSucc).2) / (N : ℝ)|, ∑ k : Fin N, (z k.castSucc).1⟩
/-- Measurability of `sampleMeanResidualPreorderScore`. -/
theorem measurable_sampleMeanResidualPreorderScore {N : ℕ} :
    Measurable (@sampleMeanResidualPreorderScore N) := by
  have hsum_y : Measurable (fun z : Fin (N + 1) → ℝ × ℝ ↦ ∑ k : Fin N, (z k.castSucc).2) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_snd.comp (measurable_pi_apply k.castSucc)
  have hsum_x : Measurable (fun z : Fin (N + 1) → ℝ × ℝ ↦ ∑ k : Fin N, (z k.castSucc).1) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_fst.comp (measurable_pi_apply k.castSucc)
  exact FirstCoordPreorder.measurable_mk (continuous_abs.measurable.comp
    ((measurable_snd.comp (measurable_pi_apply (Fin.last N))).sub (hsum_y.div_const (N : ℝ))))
    hsum_x
/-- First-$N$ permutation invariance of `sampleMeanResidualPreorderScore`. -/
theorem isFirstNPermInvariant_sampleMeanResidualPreorderScore {N : ℕ} :
    IsFirstNPermInvariant (@sampleMeanResidualPreorderScore N) := by
  intro σ z; ext
  · simp only [sampleMeanResidualPreorderScore, permuteFirstN_last, permuteFirstN_castSucc]
    rw [Equiv.Perm.sum_comp σ Finset.univ (fun k : Fin N ↦ (z k.castSucc).2) (by simp)]
  · simp only [sampleMeanResidualPreorderScore, permuteFirstN_castSucc]
    rw [Equiv.Perm.sum_comp σ Finset.univ (fun k : Fin N ↦ (z k.castSucc).1) (by simp)]

/-- Concrete instantiation of `measureReal_mem_detConfidenceSet_ge` on `FirstCoordPreorder` under
an exchangeable continuous uniform data law on $[0, 1]^{N+1}$. -/
theorem coverage_sampleMeanResidualPreorderScore_unitCube (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    let μ := ProbabilityTheory.unitCubeMeasure (Fin (N + 1))
    let Z : (Fin (N + 1) → ℝ) → Fin (N + 1) → ℝ × ℝ := fun ω i ↦ (ω i, 2 * ω i)
    1 - α ≤ μ.real {ω | (Z ω (Fin.last N)).2 ∈
      detConfidenceSet sampleMeanResidualPreorderScore α
        (Fin.init (Z ω)) (Z ω (Fin.last N)).1} := by
  intro μ Z
  have hZ_meas : Measurable Z := Measurable.of_eval fun i ↦
    (measurable_pi_apply i).prodMk (measurable_const.mul (measurable_pi_apply i))
  have hZ_exch : IsExchangeable Z μ := fun π ↦ by
    have h_eq : (fun ω i ↦ Z ω (π i)) =
        Z ∘ fun ω j ↦ (id : (Fin (N + 1) → ℝ) → Fin (N + 1) → ℝ) ω (π j) := rfl
    have h_id_exch : IsExchangeable (id : (Fin (N + 1) → ℝ) → Fin (N + 1) → ℝ) μ := by
      simpa using ProbabilityTheory.isExchangeable_id_unitCubeMeasure (Fin (N + 1))
    rw [h_eq, ← Measure.map_map hZ_meas (ProbabilityTheory.measurable_comp_perm measurable_id π),
      h_id_exch π, Measure.map_map hZ_meas measurable_id]; rfl
  exact measureReal_mem_detConfidenceSet_ge measurable_sampleMeanResidualPreorderScore
    isFirstNPermInvariant_sampleMeanResidualPreorderScore hZ_meas.aemeasurable hZ_exch hα

end Papers.arxiv_2606_28730
