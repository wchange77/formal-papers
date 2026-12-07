module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.LongestDirectedDistance
public import Papers.arxiv_2603_23249.SkipExtended
public import PaperLib.Analysis.Convex.CenteredLogRatio

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Compatibility-Aware WeCAN Architecture, LDDGNN, Decoder, and REINFORCE

Formalization of the Stage-I WeCAN neural architecture, compatibility-gating separation property,
LDDGNN multi-head attention layer, decoder, factorized rollout log-probabilities, softmax
log-derivative identities, and REINFORCE policy gradient theorem (Sections 4.3–4.4 and
Appendix F.1 of Zhou, Zou, Zhou, Sun, and Wen, `arXiv:2603.23249v2`,
`https://arxiv.org/abs/2603.23249v2`):

1. **Matrix row softmax (`softmaxRows`)**: row-wise normalized softmax via `Finset.softmax`.
2. **Weighted Cross-Attention (`weca`, `wecaPools`) vs inside-softmax (`wecaInside`)**:
   compatibility-gated cross-attention, zero-compatibility masking, unit row sum under inside
   normalization, and the explicit two-task / two-pool separation witness showing `weca`
   distinguishes compatibility profiles collapsed by `wecaInside`.
3. **LDDGNN multi-head attention (`lddAttentionHead`, `lddMHA`, `lddgnnLayer`)**: LDD-masked and
   LDD-biased attention weights with universal head `0`, concatenation, and residual MLP block.
4. **Decoder & factorized trajectory log-probability**: weighted inner-product task-pool scores
   `decoderTaskPoolScore`, mean task pooling `meanTaskEmbedding`, skip parameter MLP
   `decoderSkipParams`, and exact step-sum decomposition `log_alg2RolloutProb_eq_sum`.
5. **Softmax derivatives & REINFORCE**: Fréchet derivatives of softmax and log-softmax via
   `Convexity.hasFDerivAt_softmax` and `Convexity.softmaxDerivCLM`, policy gradient with arbitrary
   baselines `reinforce_gradient_alg2Rollout`, and weighted multi-instance batch gradient
   `reinforce_gradient_batch`.

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 4.3 (lines 776–789): `weca`, `wecaPools`, `wecaInside`,
    `weca_separates_wecaInside_witness`.
  - Section 4.3 (lines 790–802) & Appendix F.1 (lines 1815–1856): `lddHeadUnmaskedSet`,
    `lddAttentionHead`, `lddMHA`, `lddgnnLayer`.
  - Section 4.3 (lines 803–810): `decoderTaskPoolScore`, `meanTaskEmbedding`,
    `decoderSkipParams`.
  - Section 4.4 (lines 811–828): `log_alg2RolloutProb_eq_sum`, `hasFDerivAt_log_softmax_apply`,
    `reinforce_gradient_alg2Rollout`, `reinforce_gradient_batch`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset

section RowSoftmax

variable {m n : Type*} [Fintype n]

/-- Row-wise softmax of a real matrix `M : m → n → ℝ`, evaluated via `Finset.univ.softmax`. -/
noncomputable def softmaxRows (M : m → n → ℝ) (i : m) (j : n) : ℝ :=
  Finset.univ.softmax (M i) j

/-- Definitional unfolding of `softmaxRows`. -/
lemma softmaxRows_def (M : m → n → ℝ) :
    softmaxRows M = fun i j ↦ Finset.univ.softmax (M i) j := by
  rfl

/-- Pointwise evaluation formula for `softmaxRows`. -/
@[simp, grind =] theorem softmaxRows_apply (M : m → n → ℝ) (i : m) (j : n) :
    softmaxRows M i j = Finset.univ.softmax (M i) j := by
  rfl

/-- Every entry of `softmaxRows M` is nonnegative. -/
theorem softmaxRows_nonneg (M : m → n → ℝ) (i : m) (j : n) : 0 ≤ softmaxRows M i j :=
  Finset.softmax_nonneg Finset.univ (M i) j

/-- Every entry of `softmaxRows M` is strictly positive when `n` is nonempty. -/
theorem softmaxRows_pos [Nonempty n] (M : m → n → ℝ) (i : m) (j : n) : 0 < softmaxRows M i j :=
  Finset.softmax_pos Finset.univ_nonempty (M i) j

/-- Every entry of `softmaxRows M` is at most `1`. -/
theorem softmaxRows_le_one (M : m → n → ℝ) (i : m) (j : n) : softmaxRows M i j ≤ 1 :=
  Finset.softmax_le_one (M i) (Finset.mem_univ j)

/-- Each row of `softmaxRows M` sums to `1` when `n` is nonempty. -/
theorem sum_softmaxRows_eq_one [Nonempty n] (M : m → n → ℝ) (i : m) :
    ∑ j : n, softmaxRows M i j = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (M i)

/-- Adding a row-dependent constant to every entry of a row leaves `softmaxRows` unchanged. -/
theorem softmaxRows_add_rowConst (M : m → n → ℝ) (c : m → ℝ) (i : m) (j : n) :
    softmaxRows (fun i' j' ↦ M i' j' + c i') i j = softmaxRows M i j := by
  simp only [softmaxRows_apply, Finset.softmax_add_const]

/-- Adding a global constant to every entry leaves `softmaxRows` unchanged. -/
theorem softmaxRows_add_const (M : m → n → ℝ) (c : ℝ) (i : m) (j : n) :
    softmaxRows (fun i' j' ↦ M i' j' + c) i j = softmaxRows M i j :=
  softmaxRows_add_rowConst M (fun _ ↦ c) i j

end RowSoftmax

section WeCAAndSeparation

/-- Right matrix projection `(X * W) i j = ∑ k, X i k * W k j`. -/
def linearProj {ι : Type*} {d d' : ℕ} (X : ι → Fin d → ℝ) (W : Fin d → Fin d' → ℝ)
    (i : ι) (j : Fin d') : ℝ :=
  ∑ k : Fin d, X i k * W k j

/-- Definitional unfolding of `linearProj`. -/
lemma linearProj_def {ι : Type*} {d d' : ℕ} (X : ι → Fin d → ℝ) (W : Fin d → Fin d' → ℝ) :
    linearProj X W = fun i j ↦ ∑ k : Fin d, X i k * W k j := by
  rfl

/-- Pointwise evaluation formula for `linearProj`. -/
@[simp, grind =] theorem linearProj_apply {ι : Type*} {d d' : ℕ} (X : ι → Fin d → ℝ)
    (W : Fin d → Fin d' → ℝ) (i : ι) (j : Fin d') :
    linearProj X W i j = ∑ k : Fin d, X i k * W k j := by
  rfl

/-- Scaled dot-product attention logits `(1 / √d') * ⟨Q v, K c⟩`. -/
noncomputable def scaledDotLogits {ιQ ιK : Type*} {d' : ℕ} (Q : ιQ → Fin d' → ℝ)
    (K : ιK → Fin d' → ℝ) (v : ιQ) (c : ιK) : ℝ :=
  (1 / Real.sqrt d') * ∑ l : Fin d', Q v l * K c l

/-- Definitional unfolding of `scaledDotLogits`. -/
lemma scaledDotLogits_def {ιQ ιK : Type*} {d' : ℕ} (Q : ιQ → Fin d' → ℝ)
    (K : ιK → Fin d' → ℝ) :
    scaledDotLogits Q K = fun v c ↦ (1 / Real.sqrt d') * ∑ l : Fin d', Q v l * K c l := by
  rfl

/-- Pointwise evaluation formula for `scaledDotLogits`. -/
@[simp, grind =] theorem scaledDotLogits_apply {ιQ ιK : Type*} {d' : ℕ} (Q : ιQ → Fin d' → ℝ)
    (K : ιK → Fin d' → ℝ) (v : ιQ) (c : ιK) :
    scaledDotLogits Q K v c = (1 / Real.sqrt d') * ∑ l : Fin d', Q v l * K c l := by
  rfl

/-- Compatibility-gated attention weights `(softmax(Q Kᵀ / √d') ⊙ Kacc)_{v,c}` for `WeCA`. -/
noncomputable def wecaWeights {ιV ιC : Type*} [Fintype ιC] {d' : ℕ} (Q : ιV → Fin d' → ℝ)
    (K : ιC → Fin d' → ℝ) (Kacc : ιV → ιC → ℝ) (v : ιV) (c : ιC) : ℝ :=
  softmaxRows (scaledDotLogits Q K) v c * Kacc v c

/-- Definitional unfolding of `wecaWeights`. -/
lemma wecaWeights_def {ιV ιC : Type*} [Fintype ιC] {d' : ℕ} (Q : ιV → Fin d' → ℝ)
    (K : ιC → Fin d' → ℝ) (Kacc : ιV → ιC → ℝ) :
    wecaWeights Q K Kacc = fun v c ↦ softmaxRows (scaledDotLogits Q K) v c * Kacc v c := by
  rfl

/-- Pointwise evaluation formula for `wecaWeights`. -/
@[simp, grind =] theorem wecaWeights_apply {ιV ιC : Type*} [Fintype ιC] {d' : ℕ}
    (Q : ιV → Fin d' → ℝ) (K : ιC → Fin d' → ℝ) (Kacc : ιV → ιC → ℝ) (v : ιV) (c : ιC) :
    wecaWeights Q K Kacc v c = softmaxRows (scaledDotLogits Q K) v c * Kacc v c := by
  rfl

/-- `WeCA` layer evaluated directly from projected `Q`, `K`, and `V` matrices. -/
noncomputable def wecaOfQKV {ιV ιC : Type*} [Fintype ιC] {d' dᵥ : ℕ} (Q : ιV → Fin d' → ℝ)
    (K : ιC → Fin d' → ℝ) (V : ιC → Fin dᵥ → ℝ) (Kacc : ιV → ιC → ℝ)
    (v : ιV) (j : Fin dᵥ) : ℝ :=
  ∑ c : ιC, wecaWeights Q K Kacc v c * V c j

/-- Definitional unfolding of `wecaOfQKV`. -/
lemma wecaOfQKV_def {ιV ιC : Type*} [Fintype ιC] {d' dᵥ : ℕ} (Q : ιV → Fin d' → ℝ)
    (K : ιC → Fin d' → ℝ) (V : ιC → Fin dᵥ → ℝ) (Kacc : ιV → ιC → ℝ) :
    wecaOfQKV Q K V Kacc = fun v j ↦ ∑ c : ιC, wecaWeights Q K Kacc v c * V c j := by
  rfl

/-- Task-updating Weighted Cross-Attention (`WeCA`) layer aggregating pool embeddings `Z` into
task embeddings `H` gated outside softmax by `Kacc`. -/
noncomputable def weca {ιV ιC : Type*} [Fintype ιC] {d d' : ℕ} (H : ιV → Fin d → ℝ)
    (Z : ιC → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) (Wq Wk Wv : Fin d → Fin d' → ℝ)
    (v : ιV) (j : Fin d') : ℝ :=
  wecaOfQKV (linearProj H Wq) (linearProj Z Wk) (linearProj Z Wv) Kacc v j

/-- Definitional unfolding of `weca`. -/
lemma weca_def {ιV ιC : Type*} [Fintype ιC] {d d' : ℕ} (H : ιV → Fin d → ℝ)
    (Z : ιC → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) (Wq Wk Wv : Fin d → Fin d' → ℝ) :
    weca H Z Kacc Wq Wk Wv =
      wecaOfQKV (linearProj H Wq) (linearProj Z Wk) (linearProj Z Wv) Kacc := by
  rfl

/-- Symmetric pool-updating `WeCA` layer aggregating task embeddings `H` into pool embeddings `Z`
using the transposed compatibility matrix `Kaccᵀ`. -/
noncomputable def wecaPools {ιV ιC : Type*} [Fintype ιV] {d d' : ℕ} (Z : ιC → Fin d → ℝ)
    (H : ιV → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) (Wq Wk Wv : Fin d → Fin d' → ℝ)
    (c : ιC) (j : Fin d') : ℝ :=
  weca Z H (fun c' v' ↦ Kacc v' c') Wq Wk Wv c j

/-- Definitional unfolding of `wecaPools`. -/
lemma wecaPools_def {ιV ιC : Type*} [Fintype ιV] {d d' : ℕ} (Z : ιC → Fin d → ℝ)
    (H : ιV → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) (Wq Wk Wv : Fin d → Fin d' → ℝ) :
    wecaPools Z H Kacc Wq Wk Wv = weca Z H (fun c' v' ↦ Kacc v' c') Wq Wk Wv := by
  rfl

/-- Finite set of pools strictly compatible with task `v` (`0 < Kacc v c`). -/
noncomputable def compatPools {ιV ιC : Type*} [Fintype ιC] (Kacc : ιV → ιC → ℝ)
    (v : ιV) : Finset ιC :=
  @Finset.filter _ (fun c ↦ 0 < Kacc v c) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `compatPools`. -/
lemma compatPools_def {ιV ιC : Type*} [Fintype ιC] (Kacc : ιV → ιC → ℝ) (v : ιV) :
    compatPools Kacc v =
      @Finset.filter _ (fun c ↦ 0 < Kacc v c) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `compatPools`. -/
@[simp, grind =] theorem mem_compatPools {ιV ιC : Type*} [Fintype ιC] (Kacc : ιV → ιC → ℝ)
    (v : ιV) (c : ιC) : c ∈ compatPools Kacc v ↔ 0 < Kacc v c := by
  simp [compatPools_def]

/-- Attention weights for the inside-softmax variant `WeCA_inside`, adding `Real.log (Kacc v c)`
to logits on compatible pools and masking incompatible pools (`Kacc v c ≤ 0`) to `0`. -/
noncomputable def wecaInsideWeights {ιV ιC : Type*} [Fintype ιC] {d' : ℕ}
    (Q : ιV → Fin d' → ℝ) (K : ιC → Fin d' → ℝ) (Kacc : ιV → ιC → ℝ) (v : ιV) (c : ιC) : ℝ :=
  @ite ℝ (0 < Kacc v c) (Classical.propDecidable _)
    ((compatPools Kacc v).softmax (fun c' ↦ scaledDotLogits Q K v c' + Real.log (Kacc v c')) c)
    0

/-- Definitional unfolding of `wecaInsideWeights`. -/
lemma wecaInsideWeights_def {ιV ιC : Type*} [Fintype ιC] {d' : ℕ}
    (Q : ιV → Fin d' → ℝ) (K : ιC → Fin d' → ℝ) (Kacc : ιV → ιC → ℝ) :
    wecaInsideWeights Q K Kacc = fun v c ↦
      @ite ℝ (0 < Kacc v c) (Classical.propDecidable _)
        ((compatPools Kacc v).softmax
          (fun c' ↦ scaledDotLogits Q K v c' + Real.log (Kacc v c')) c) 0 := by
  rfl

/-- Inside-softmax Weighted Cross-Attention variant `WeCA_inside`. -/
noncomputable def wecaInside {ιV ιC : Type*} [Fintype ιC] {d d' : ℕ} (H : ιV → Fin d → ℝ)
    (Z : ιC → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) (Wq Wk Wv : Fin d → Fin d' → ℝ)
    (v : ιV) (j : Fin d') : ℝ :=
  ∑ c : ιC, wecaInsideWeights (linearProj H Wq) (linearProj Z Wk) Kacc v c *
    linearProj Z Wv c j

/-- Definitional unfolding of `wecaInside`. -/
lemma wecaInside_def {ιV ιC : Type*} [Fintype ιC] {d d' : ℕ} (H : ιV → Fin d → ℝ)
    (Z : ιC → Fin d → ℝ) (Kacc : ιV → ιC → ℝ) (Wq Wk Wv : Fin d → Fin d' → ℝ) :
    wecaInside H Z Kacc Wq Wk Wv = fun v j ↦
      ∑ c : ιC, wecaInsideWeights (linearProj H Wq) (linearProj Z Wk) Kacc v c *
        linearProj Z Wv c j := by
  rfl

/-- An incompatible pool (`Kacc v c = 0`) receives zero attention weight in `weca`. -/
theorem weca_zero_compat {ιV ιC : Type*} [Fintype ιC] {d' : ℕ} (Q : ιV → Fin d' → ℝ)
    (K : ιC → Fin d' → ℝ) (Kacc : ιV → ιC → ℝ) {v : ιV} {c : ιC} (hc : Kacc v c = 0) :
    wecaWeights Q K Kacc v c = 0 := by
  rw [wecaWeights_apply, hc, mul_zero]

/-- An incompatible pool (`Kacc v c ≤ 0`) receives zero attention weight in `wecaInside`. -/
theorem wecaInside_zero_compat {ιV ιC : Type*} [Fintype ιC] {d' : ℕ} (Q : ιV → Fin d' → ℝ)
    (K : ιC → Fin d' → ℝ) (Kacc : ιV → ιC → ℝ) {v : ιV} {c : ιC} (hc : Kacc v c ≤ 0) :
    wecaInsideWeights Q K Kacc v c = 0 := by
  rw [wecaInsideWeights_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hc)

/-- Inside-softmax weights sum to `1` for any task `v` having at least one compatible pool,
irrespective of how many pools are compatible. -/
theorem wecaInside_row_sum_eq_one {ιV ιC : Type*} [Fintype ιC] {d' : ℕ}
    (Q : ιV → Fin d' → ℝ) (K : ιC → Fin d' → ℝ) (Kacc : ιV → ιC → ℝ) {v : ιV}
    (hcompat : ∃ c : ιC, 0 < Kacc v c) :
    ∑ c : ιC, wecaInsideWeights Q K Kacc v c = 1 := by
  have hne : (compatPools Kacc v).Nonempty := by
    obtain ⟨c, hc⟩ := hcompat
    exact ⟨c, (mem_compatPools Kacc v c).mpr hc⟩
  rw [← Finset.sum_subset (Finset.subset_univ (compatPools Kacc v))]
  · have hcongr : ∑ c ∈ compatPools Kacc v, wecaInsideWeights Q K Kacc v c =
        ∑ c ∈ compatPools Kacc v, (compatPools Kacc v).softmax
          (fun c' ↦ scaledDotLogits Q K v c' + Real.log (Kacc v c')) c := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [wecaInsideWeights_def]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd ((mem_compatPools Kacc v c).mp hc) hnot
    rw [hcongr, Finset.sum_softmax hne]
  · intro c _ hc
    rw [wecaInsideWeights_def]
    exact ite_eq_right_iff.mpr fun hpos ↦ absurd ((mem_compatPools Kacc v c).mpr hpos) hc

/-- If all resource pools share the same embedding vector `z₀`, then for any task with at least
one compatible pool, `wecaInside` collapses to the constant projected vector `Z Wv`, erasing
compatibility counts. -/
theorem wecaInside_eq_const_of_identical_pools {ιV ιC : Type*} [Fintype ιC] {d d' : ℕ}
    (H : ιV → Fin d → ℝ) (Z : ιC → Fin d → ℝ) (z₀ : Fin d → ℝ) (hZ : ∀ c, Z c = z₀)
    (Kacc : ιV → ιC → ℝ) (Wq Wk Wv : Fin d → Fin d' → ℝ) {v : ιV}
    (hcompat : ∃ c : ιC, 0 < Kacc v c) (j : Fin d') :
    wecaInside H Z Kacc Wq Wk Wv v j = ∑ k : Fin d, z₀ k * Wv k j := by
  rw [wecaInside_def]
  have hconst : ∀ c : ιC, linearProj Z Wv c j = ∑ k : Fin d, z₀ k * Wv k j := fun c ↦ by
    simp only [linearProj_apply, hZ c]
  simp_rw [hconst, ← Finset.sum_mul,
    wecaInside_row_sum_eq_one (linearProj H Wq) (linearProj Z Wk) Kacc hcompat, one_mul]

/-- When a task is unit-compatible with all pools (`∀ c, Kacc v c = 1`), its `weca` attention
weights sum to `1`. -/
theorem weca_row_sum_eq_one_compat {ιV ιC : Type*} [Fintype ιC] [Nonempty ιC] {d' : ℕ}
    (Q : ιV → Fin d' → ℝ) (K : ιC → Fin d' → ℝ) (Kacc : ιV → ιC → ℝ) {v : ιV}
    (hunit : ∀ c : ιC, Kacc v c = 1) :
    ∑ c : ιC, wecaWeights Q K Kacc v c = 1 := by
  simp_rw [wecaWeights_apply, hunit, mul_one]
  exact sum_softmaxRows_eq_one (scaledDotLogits Q K) v

/-- When `Kacc v c ≤ 1` for all `c` and some pool `c₀` has `Kacc v c₀ < 1`, the `weca` row
weight sum is strictly less than `1`. -/
theorem wecaWeights_sum_lt_one_of_lt_one {ιV ιC : Type*} [Fintype ιC] {d' : ℕ}
    (Q : ιV → Fin d' → ℝ) (K : ιC → Fin d' → ℝ) (Kacc : ιV → ιC → ℝ) {v : ιV}
    (hle : ∀ c, Kacc v c ≤ 1) {c₀ : ιC} (hlt : Kacc v c₀ < 1) :
    ∑ c : ιC, wecaWeights Q K Kacc v c < 1 := by
  have : Nonempty ιC := ⟨c₀⟩
  have hterm_le : ∀ c : ιC, wecaWeights Q K Kacc v c ≤ softmaxRows (scaledDotLogits Q K) v c :=
    fun c ↦ by
      rw [wecaWeights_apply]
      exact mul_le_of_le_one_right (softmaxRows_nonneg _ v c) (hle c)
  have hterm_lt : wecaWeights Q K Kacc v c₀ < softmaxRows (scaledDotLogits Q K) v c₀ := by
    rw [wecaWeights_apply]
    exact mul_lt_of_lt_one_right (softmaxRows_pos (scaledDotLogits Q K) v c₀) hlt
  calc
    ∑ c : ιC, wecaWeights Q K Kacc v c
      < ∑ c : ιC, softmaxRows (scaledDotLogits Q K) v c :=
        Finset.sum_lt_sum (fun c _ ↦ hterm_le c) ⟨c₀, Finset.mem_univ c₀, hterm_lt⟩
    _ = 1 := sum_softmaxRows_eq_one (scaledDotLogits Q K) v

/-- Two-task, two-pool separation witness: with identical task embeddings `H 0 = H 1`, identical
pool embeddings `Z 0 = Z 1`, task `0` compatible only with pool `0` (`![1, 0]`), and task `1`
compatible with both pools (`![1, 1]`), `wecaInside` gives identical outputs for both tasks whereas
`weca` separates them (`1/2` vs `1`). -/
theorem weca_separates_wecaInside_witness :
    let H : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let Z : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let W : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let Kacc : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![1, 1] ]
    H 0 = H 1 ∧ Z 0 = Z 1 ∧ Kacc 0 = ![1, 0] ∧ Kacc 1 = ![1, 1] ∧
      wecaInside H Z Kacc W W W 0 = wecaInside H Z Kacc W W W 1 ∧
      weca H Z Kacc W W W 0 0 = 1 / 2 ∧ weca H Z Kacc W W W 1 0 = 1 ∧
      weca H Z Kacc W W W 0 ≠ weca H Z Kacc W W W 1 := by
  intro H Z W Kacc
  have hinside0 : wecaInside H Z Kacc W W W 0 = fun _ ↦ 1 := by
    ext j
    rw [wecaInside_eq_const_of_identical_pools H Z (fun _ ↦ 1) (fun _ ↦ rfl) Kacc W W W
      ⟨0, by simp [Kacc]⟩ j]
    simp [W]
  have hinside1 : wecaInside H Z Kacc W W W 1 = fun _ ↦ 1 := by
    ext j
    rw [wecaInside_eq_const_of_identical_pools H Z (fun _ ↦ 1) (fun _ ↦ rfl) Kacc W W W
      ⟨0, by simp [Kacc]⟩ j]
    simp [W]
  have hsoft : ∀ (v c : Fin 2),
      softmaxRows (scaledDotLogits (linearProj H W) (linearProj Z W)) v c = 1 / 2 := by
    intro v c
    have hconst : scaledDotLogits (linearProj H W) (linearProj Z W) v = fun _ ↦ 1 := by
      ext c'; simp [scaledDotLogits_apply, linearProj_apply, H, Z, W]
    rw [softmaxRows_apply, hconst, Finset.softmax_const Finset.univ_nonempty 1 c,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  have hweca0 : weca H Z Kacc W W W 0 0 = 1 / 2 := by
    rw [weca_def, wecaOfQKV_def]
    simp only [wecaWeights_apply, hsoft, linearProj_apply, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Z, W, mul_one, Fin.sum_univ_two]
    simp [Kacc]
  have hweca1 : weca H Z Kacc W W W 1 0 = 1 := by
    rw [weca_def, wecaOfQKV_def]
    simp only [wecaWeights_apply, hsoft, linearProj_apply, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Z, W, mul_one, Fin.sum_univ_two]
    simp [Kacc]; norm_num
  refine ⟨rfl, rfl, rfl, rfl, hinside0.trans hinside1.symm, hweca0, hweca1, fun heq ↦ ?_⟩
  have h00 := congrFun heq 0
  linarith

end WeCAAndSeparation

section LDDGNNLayer

/-- Finset of key vertices `w` unmasked for query vertex `v` in attention head `j`. -/
noncomputable def lddHeadUnmaskedSet {V : Type*} [Fintype V] {nHead : ℕ} (hn : 0 < nHead)
    (j : Fin nHead) (D : Digraph V) (v : V) : Finset V :=
  @Finset.filter _ (fun w ↦ lddHeadUnmasked hn j D v w) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `lddHeadUnmaskedSet`. -/
lemma lddHeadUnmaskedSet_def {V : Type*} [Fintype V] {nHead : ℕ} (hn : 0 < nHead)
    (j : Fin nHead) (D : Digraph V) (v : V) :
    lddHeadUnmaskedSet hn j D v =
      @Finset.filter _ (fun w ↦ lddHeadUnmasked hn j D v w) (Classical.decPred _)
        Finset.univ := by
  rfl

/-- Membership characterization for `lddHeadUnmaskedSet`. -/
@[simp, grind =] theorem mem_lddHeadUnmaskedSet {V : Type*} [Fintype V] {nHead : ℕ}
    (hn : 0 < nHead) (j : Fin nHead) (D : Digraph V) (v w : V) :
    w ∈ lddHeadUnmaskedSet hn j D v ↔ lddHeadUnmasked hn j D v w := by
  simp [lddHeadUnmaskedSet_def]

/-- Head `0` leaves every vertex pair unmasked, so its unmasked set equals `Finset.univ`. -/
theorem lddHeadUnmaskedSet_head_zero {V : Type*} [Fintype V] {nHead : ℕ} (hn : 0 < nHead)
    (D : Digraph V) (v : V) : lddHeadUnmaskedSet hn ⟨0, hn⟩ D v = Finset.univ := by
  ext w
  simp

/-- On a nonempty graph, head `0` has a nonempty unmasked key set. -/
theorem lddHeadUnmaskedSet_head_zero_nonempty {V : Type*} [Fintype V] [Nonempty V] {nHead : ℕ}
    (hn : 0 < nHead) (D : Digraph V) (v : V) : (lddHeadUnmaskedSet hn ⟨0, hn⟩ D v).Nonempty := by
  rw [lddHeadUnmaskedSet_head_zero]
  exact Finset.univ_nonempty

/-- Attention weights of head `j` in `LDDGNN`, computing masked softmax over `lddHeadUnmaskedSet`
with logits `(q · k) / √dHead + lddBias` and setting masked entries to `0`. -/
noncomputable def lddAttentionHead {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (j : Fin nHead)
    (q k : V → Fin dHead → ℝ) (biasTable : Fin (2 * Dmax + 1) → ℝ) (v w : V) : ℝ :=
  @ite ℝ (w ∈ lddHeadUnmaskedSet hn j D v) (Classical.propDecidable _)
    ((lddHeadUnmaskedSet hn j D v).softmax
      (fun w' ↦ scaledDotLogits q k v w' + lddBias hD biasTable (longestDirectedDist D v w'))
      w)
    0

/-- Definitional unfolding of `lddAttentionHead`. -/
lemma lddAttentionHead_def {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (j : Fin nHead)
    (q k : V → Fin dHead → ℝ) (biasTable : Fin (2 * Dmax + 1) → ℝ) :
    lddAttentionHead hn hD D j q k biasTable = fun v w ↦
      @ite ℝ (w ∈ lddHeadUnmaskedSet hn j D v) (Classical.propDecidable _)
        ((lddHeadUnmaskedSet hn j D v).softmax
          (fun w' ↦ scaledDotLogits q k v w' + lddBias hD biasTable (longestDirectedDist D v w'))
          w)
        0 := by
  rfl

/-- Every attention weight produced by `lddAttentionHead` is nonnegative. -/
theorem lddAttentionHead_nonneg {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (j : Fin nHead)
    (q k : V → Fin dHead → ℝ) (biasTable : Fin (2 * Dmax + 1) → ℝ) (v w : V) :
    0 ≤ lddAttentionHead hn hD D j q k biasTable v w := by
  rw [lddAttentionHead_def]
  dsimp only
  split_ifs
  · exact Finset.softmax_nonneg _ _ _
  · exact le_rfl

/-- Masked vertex pairs (`¬ lddHeadUnmasked hn j D v w`) receive attention weight `0`. -/
theorem lddAttentionHead_masked_zero {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (j : Fin nHead)
    (q k : V → Fin dHead → ℝ) (biasTable : Fin (2 * Dmax + 1) → ℝ) {v w : V}
    (hmask : ¬ lddHeadUnmasked hn j D v w) :
    lddAttentionHead hn hD D j q k biasTable v w = 0 := by
  rw [lddAttentionHead_def]
  dsimp only
  exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hmem ↦
    absurd ((mem_lddHeadUnmaskedSet hn j D v w).mp hmem) hmask

/-- Whenever head `j` has at least one unmasked key for `v`, its attention weights sum to `1`. -/
theorem lddAttentionHead_sum_eq_one_of_nonempty {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V) (j : Fin nHead)
    (q k : V → Fin dHead → ℝ) (biasTable : Fin (2 * Dmax + 1) → ℝ) {v : V}
    (hne : (lddHeadUnmaskedSet hn j D v).Nonempty) :
    ∑ w : V, lddAttentionHead hn hD D j q k biasTable v w = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (lddHeadUnmaskedSet hn j D v))]
  · have hcongr : ∑ w ∈ lddHeadUnmaskedSet hn j D v,
        lddAttentionHead hn hD D j q k biasTable v w =
        ∑ w ∈ lddHeadUnmaskedSet hn j D v, (lddHeadUnmaskedSet hn j D v).softmax
          (fun w' ↦ scaledDotLogits q k v w' + lddBias hD biasTable (longestDirectedDist D v w'))
          w := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [lddAttentionHead_def]
      dsimp only
      exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hnot ↦
        absurd hw hnot
    rw [hcongr, Finset.sum_softmax hne]
  · intro w _ hw
    exact lddAttentionHead_masked_zero hn hD D j q k biasTable
      (fun h ↦ hw ((mem_lddHeadUnmaskedSet hn j D v w).mpr h))

/-- Head `0` has attention weights summing to `1` on any nonempty graph. -/
theorem lddAttentionHead_headZero_sum_eq_one {V : Type*} [Fintype V] [Nonempty V]
    {nHead Dmax dHead : ℕ} (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    (q k : V → Fin dHead → ℝ) (biasTable : Fin (2 * Dmax + 1) → ℝ) (v : V) :
    ∑ w : V, lddAttentionHead hn hD D ⟨0, hn⟩ q k biasTable v w = 1 :=
  lddAttentionHead_sum_eq_one_of_nonempty hn hD D ⟨0, hn⟩ q k biasTable
    (lddHeadUnmaskedSet_head_zero_nonempty hn D v)

/-- Flatten `nHead` head vectors of dimension `dHead` into `Fin (nHead * dHead) → ℝ`. -/
def concatHeads {nHead dHead : ℕ} (heads : Fin nHead → Fin dHead → ℝ)
    (i : Fin (nHead * dHead)) : ℝ :=
  have hd : 0 < dHead := Nat.pos_of_ne_zero fun h ↦ by
    subst h; exact Nat.not_lt_zero _ i.isLt
  heads ⟨i.1 / dHead, (Nat.div_lt_iff_lt_mul hd).mpr (by simp)⟩
    ⟨i.1 % dHead, Nat.mod_lt _ hd⟩

/-- Definitional unfolding of `concatHeads`. -/
lemma concatHeads_def {nHead dHead : ℕ} (heads : Fin nHead → Fin dHead → ℝ) :
    concatHeads heads = fun i ↦
      have hd : 0 < dHead := Nat.pos_of_ne_zero fun h ↦ by
        subst h; exact Nat.not_lt_zero _ i.isLt
      heads ⟨i.1 / dHead, (Nat.div_lt_iff_lt_mul hd).mpr (by simp)⟩
        ⟨i.1 % dHead, Nat.mod_lt _ hd⟩ := by
  rfl

/-- Evaluation of `concatHeads` at head `j` and intra-head coordinate `l`. -/
theorem concatHeads_apply {nHead dHead : ℕ} (heads : Fin nHead → Fin dHead → ℝ)
    (j : Fin nHead) (l : Fin dHead) :
    concatHeads heads ⟨j.1 * dHead + l.1, by nlinarith [j.isLt, l.isLt]⟩ = heads j l := by
  have hd : 0 < dHead := Nat.pos_of_ne_zero fun h ↦ by
    subst h; exact Nat.not_lt_zero _ l.isLt
  have hdiv : (j.1 * dHead + l.1) / dHead = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt l.isLt, zero_add]
  have hmod : (j.1 * dHead + l.1) % dHead = l.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l.isLt]
  rw [concatHeads_def]
  dsimp only
  simp only [hdiv, hmod]

/-- LDDGNN multi-head attention sub-layer with residual connection. -/
noncomputable def lddMHA {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    (Wq Wk Wv : Fin nHead → Fin (nHead * dHead) → Fin dHead → ℝ)
    (biasTable : Fin (2 * Dmax + 1) → ℝ)
    (h : V → Fin (nHead * dHead) → ℝ) (v : V) (i : Fin (nHead * dHead)) : ℝ :=
  h v i + concatHeads (fun j l ↦
    ∑ w : V, lddAttentionHead hn hD D j (linearProj h (Wq j)) (linearProj h (Wk j))
      biasTable v w * linearProj h (Wv j) w l) i

/-- Definitional unfolding of `lddMHA`. -/
lemma lddMHA_def {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    (Wq Wk Wv : Fin nHead → Fin (nHead * dHead) → Fin dHead → ℝ)
    (biasTable : Fin (2 * Dmax + 1) → ℝ) (h : V → Fin (nHead * dHead) → ℝ) :
    lddMHA hn hD D Wq Wk Wv biasTable h = fun v i ↦
      h v i + concatHeads (fun j l ↦
        ∑ w : V, lddAttentionHead hn hD D j (linearProj h (Wq j)) (linearProj h (Wk j))
          biasTable v w * linearProj h (Wv j) w l) i := by
  rfl

/-- Full LDDGNN layer adding the residual MLP update `hHat + mlp hHat`. -/
noncomputable def lddgnnLayer {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    (Wq Wk Wv : Fin nHead → Fin (nHead * dHead) → Fin dHead → ℝ)
    (biasTable : Fin (2 * Dmax + 1) → ℝ)
    (mlp : (Fin (nHead * dHead) → ℝ) → (Fin (nHead * dHead) → ℝ))
    (h : V → Fin (nHead * dHead) → ℝ) (v : V) (i : Fin (nHead * dHead)) : ℝ :=
  let hHat := lddMHA hn hD D Wq Wk Wv biasTable h v
  hHat i + mlp hHat i

/-- Definitional unfolding of `lddgnnLayer`. -/
lemma lddgnnLayer_def {V : Type*} [Fintype V] {nHead Dmax dHead : ℕ}
    (hn : 0 < nHead) (hD : 0 < Dmax) (D : Digraph V)
    (Wq Wk Wv : Fin nHead → Fin (nHead * dHead) → Fin dHead → ℝ)
    (biasTable : Fin (2 * Dmax + 1) → ℝ)
    (mlp : (Fin (nHead * dHead) → ℝ) → (Fin (nHead * dHead) → ℝ))
    (h : V → Fin (nHead * dHead) → ℝ) :
    lddgnnLayer hn hD D Wq Wk Wv biasTable mlp h = fun v i ↦
      let hHat := lddMHA hn hD D Wq Wk Wv biasTable h v
      hHat i + mlp hHat i := by
  rfl

end LDDGNNLayer

section DecoderAndTrajectory

/-- Matrix-vector linear application `(W * x) l = ∑ i, W l i * x i`. -/
def applyLinear {d d' : ℕ} (W : Fin d' → Fin d → ℝ) (x : Fin d → ℝ) (l : Fin d') : ℝ :=
  ∑ i : Fin d, W l i * x i

/-- Definitional unfolding of `applyLinear`. -/
lemma applyLinear_def {d d' : ℕ} (W : Fin d' → Fin d → ℝ) (x : Fin d → ℝ) :
    applyLinear W x = fun l ↦ ∑ i : Fin d, W l i * x i := by
  rfl

/-- Pointwise evaluation formula for `applyLinear`. -/
@[simp, grind =] theorem applyLinear_apply {d d' : ℕ} (W : Fin d' → Fin d → ℝ)
    (x : Fin d → ℝ) (l : Fin d') : applyLinear W x l = ∑ i : Fin d, W l i * x i := by
  rfl

/-- Decoder task-pool action score `u_{(v,c)} = (WsQ h_v)ᵀ (WsK z_c) + log Kacc(v, c)` when
`0 < Kacc v c`. -/
noncomputable def decoderTaskPoolScore {V C : Type*} {d d' : ℕ} (WsQ WsK : Fin d' → Fin d → ℝ)
    (h : V → Fin d → ℝ) (z : C → Fin d → ℝ) (Kacc : V → C → ℝ) (v : V) (c : C) : ℝ :=
  (∑ l : Fin d', applyLinear WsQ (h v) l * applyLinear WsK (z c) l) +
    @ite ℝ (0 < Kacc v c) (Classical.propDecidable _) (Real.log (Kacc v c)) 0

/-- Definitional unfolding of `decoderTaskPoolScore`. -/
lemma decoderTaskPoolScore_def {V C : Type*} {d d' : ℕ} (WsQ WsK : Fin d' → Fin d → ℝ)
    (h : V → Fin d → ℝ) (z : C → Fin d → ℝ) (Kacc : V → C → ℝ) :
    decoderTaskPoolScore WsQ WsK h z Kacc = fun v c ↦
      (∑ l : Fin d', applyLinear WsQ (h v) l * applyLinear WsK (z c) l) +
        @ite ℝ (0 < Kacc v c) (Classical.propDecidable _) (Real.log (Kacc v c)) 0 := by
  rfl

/-- On compatible task-pool pairs (`0 < Kacc v c`), `decoderTaskPoolScore` equals the weighted
inner product plus `Real.log (Kacc v c)`. -/
theorem decoderTaskPoolScore_apply_of_pos {V C : Type*} {d d' : ℕ} (WsQ WsK : Fin d' → Fin d → ℝ)
    (h : V → Fin d → ℝ) (z : C → Fin d → ℝ) (Kacc : V → C → ℝ) {v : V} {c : C}
    (hc : 0 < Kacc v c) :
    decoderTaskPoolScore WsQ WsK h z Kacc v c =
      (∑ l : Fin d', applyLinear WsQ (h v) l * applyLinear WsK (z c) l) +
        Real.log (Kacc v c) := by
  rw [decoderTaskPoolScore_def]
  simp [hc]

/-- Mean-pooled task embedding `|V|⁻¹ ∑ v, h v`. -/
noncomputable def meanTaskEmbedding {V : Type*} [Fintype V] {d : ℕ}
    (h : V → Fin d → ℝ) : Fin d → ℝ :=
  (Fintype.card V : ℝ)⁻¹ • ∑ v : V, h v

/-- Definitional unfolding of `meanTaskEmbedding`. -/
lemma meanTaskEmbedding_def {V : Type*} [Fintype V] {d : ℕ} (h : V → Fin d → ℝ) :
    meanTaskEmbedding h = (Fintype.card V : ℝ)⁻¹ • ∑ v : V, h v := by
  rfl

/-- Pointwise evaluation formula for `meanTaskEmbedding`. -/
@[simp] theorem meanTaskEmbedding_apply {V : Type*} [Fintype V] {d : ℕ} (h : V → Fin d → ℝ)
    (i : Fin d) : meanTaskEmbedding h i = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, h v i := by
  simp [meanTaskEmbedding_def, smul_eq_mul]

/-- Decoder skip parameters `ψ = mlp (meanTaskEmbedding h)`. -/
noncomputable def decoderSkipParams {V : Type*} [Fintype V] {d : ℕ}
    (mlp : (Fin d → ℝ) → SkipParams) (h : V → Fin d → ℝ) : SkipParams :=
  mlp (meanTaskEmbedding h)

/-- Definitional unfolding of `decoderSkipParams`. -/
lemma decoderSkipParams_def {V : Type*} [Fintype V] {d : ℕ}
    (mlp : (Fin d → ℝ) → SkipParams) (h : V → Fin d → ℝ) :
    decoderSkipParams mlp h = mlp (meanTaskEmbedding h) := by
  rfl

section TrajectoryLogDecomposition

variable {V C : Type*} {r : ℕ} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- `alg2RolloutProbFrom` is strictly positive along any valid step sequence
`IsAlg2StepsValid`. -/
theorem alg2RolloutProbFrom_pos_of_isAlg2StepsValid {P : Problem V C r} (u : V → C → ℝ)
    (ψ : SkipParams) :
    ∀ (k : ℕ) (st : PartialSchedule V C) {ω : List (ExtendedAction V C)},
      IsAlg2StepsValid P st ω → 0 < alg2RolloutProbFrom P u ψ k st ω
  | _, _, [], _ => by simp
  | k, st, a :: ω, hω => by
    rcases (isAlg2StepsValid_cons P st a ω).mp hω with ⟨_, ha, hrest⟩
    rw [alg2RolloutProbFrom_cons]
    exact mul_pos (skipPolicyProb_pos_of_eligible u ψ k ha)
      (alg2RolloutProbFrom_pos_of_isAlg2StepsValid u ψ (k + 1) _ hrest)

/-- Along any valid step prefix `ω`, the log-probability `Real.log (alg2RolloutProbFrom ...)`
decomposes as the sum of step log-probabilities. -/
theorem log_alg2RolloutProbFrom_eq_sum {P : Problem V C r} (u : V → C → ℝ) (ψ : SkipParams) :
    ∀ (k : ℕ) (st : PartialSchedule V C) {ω : List (ExtendedAction V C)},
      IsAlg2StepsValid P st ω →
        Real.log (alg2RolloutProbFrom P u ψ k st ω) =
          ∑ t : Fin ω.length, Real.log (skipPolicyProb P (alg2RunTrace P st (ω.take t.1)) u ψ
            (k + t.1) ω[t])
  | _, _, [], _ => by simp
  | k, st, a :: ω, hω => by
    rcases (isAlg2StepsValid_cons P st a ω).mp hω with ⟨_, ha, hrest⟩
    have hp : 0 < skipPolicyProb P st u ψ k a := skipPolicyProb_pos_of_eligible u ψ k ha
    have hrem : 0 < alg2RolloutProbFrom P u ψ (k + 1) (applyExtendedAction P st a) ω :=
      alg2RolloutProbFrom_pos_of_isAlg2StepsValid u ψ (k + 1) _ hrest
    let f : Fin (ω.length + 1) → ℝ := fun t ↦ Real.log (skipPolicyProb P
      (alg2RunTrace P st ((a :: ω).take t.1)) u ψ (k + t.1) (a :: ω)[t])
    have hrhs : ∑ t : Fin (a :: ω).length, Real.log (skipPolicyProb P
        (alg2RunTrace P st ((a :: ω).take t.1)) u ψ (k + t.1) (a :: ω)[t]) =
        ∑ t : Fin (ω.length + 1), f t := rfl
    rw [alg2RolloutProbFrom_cons, Real.log_mul hp.ne' hrem.ne',
      log_alg2RolloutProbFrom_eq_sum u ψ (k + 1) (applyExtendedAction P st a) hrest,
      hrhs, Fin.sum_univ_succ]
    simp [f, Nat.add_assoc, Nat.add_comm 1 _]

/-- Along any complete Algorithm 2 rollout `ω`, `Real.log (alg2RolloutProb P defaultPool u ψ ω)`
decomposes as the sum of step log-probabilities. -/
theorem log_alg2RolloutProb_eq_sum {P : Problem V C r} {defaultPool : C} (u : V → C → ℝ)
    (ψ : SkipParams) {ω : List (ExtendedAction V C)} (hω : IsAlg2Rollout P defaultPool ω) :
    Real.log (alg2RolloutProb P defaultPool u ψ ω) =
      ∑ t : Fin ω.length, Real.log (skipPolicyProb P
        (alg2RunTrace P (initPartialSchedule defaultPool) (ω.take t.1)) u ψ t.1 ω[t]) := by
  simpa [alg2RolloutProb_def] using
    log_alg2RolloutProbFrom_eq_sum u ψ 0 (initPartialSchedule defaultPool) hω.1

end TrajectoryLogDecomposition

end DecoderAndTrajectory

section SoftmaxDerivativeAndREINFORCE

section SoftmaxDerivatives

variable {Θ ι : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype ι]

/-- Continuous linear functional representing the differential of `s ↦ Real.log (softmax s a)`:
`w ↦ w a - ∑ j, softmax s j * w j`. -/
noncomputable def softmaxLogDerivCLM (s : ι → ℝ) (a : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ w a - ∑ j : ι, Finset.univ.softmax s j * w j
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : (∑ j : ι, Finset.univ.softmax s j * (c * w j)) =
            c * ∑ j : ι, Finset.univ.softmax s j * w j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum]
        ring }

/-- Pointwise evaluation formula for `softmaxLogDerivCLM`. -/
@[simp, grind =] theorem softmaxLogDerivCLM_apply (s : ι → ℝ) (a : ι) (w : ι → ℝ) :
    softmaxLogDerivCLM s a w = w a - ∑ j : ι, Finset.univ.softmax s j * w j := by
  rfl

/-- Inner-product form `(e_a - p)ᵀ w` for `softmaxLogDerivCLM` where `p = Finset.univ.softmax s`.
-/
theorem softmaxLogDerivCLM_eq_single_sub [DecidableEq ι] (s : ι → ℝ) (a : ι) (w : ι → ℝ) :
    softmaxLogDerivCLM s a w =
      ∑ j : ι, ((if j = a then (1 : ℝ) else 0) - Finset.univ.softmax s j) * w j := by
  rw [softmaxLogDerivCLM_apply]
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Chain-rule Fréchet derivative of `θ' ↦ Finset.univ.softmax (z θ')` via
`Convexity.hasFDerivAt_softmax`. -/
theorem hasFDerivAt_softmax_comp [Nonempty ι] {z : Θ → ι → ℝ} {Dz : Θ →L[ℝ] (ι → ℝ)} {θ : Θ}
    (hz : HasFDerivAt z Dz θ) :
    HasFDerivAt (fun θ' ↦ Finset.univ.softmax (z θ'))
      ((Convexity.softmaxDerivCLM (z θ)).comp Dz) θ :=
  (Convexity.hasFDerivAt_softmax (z θ)).comp θ hz

/-- Coordinatewise Fréchet derivative of `θ' ↦ Finset.univ.softmax (z θ') a` via
`Convexity.hasFDerivAt_softmax`. -/
theorem hasFDerivAt_softmax_apply [Nonempty ι] {z : Θ → ι → ℝ} {Dz : Θ →L[ℝ] (ι → ℝ)} {θ : Θ}
    (hz : HasFDerivAt z Dz θ) (a : ι) :
    HasFDerivAt (fun θ' ↦ Finset.univ.softmax (z θ') a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) a).comp
        ((Convexity.softmaxDerivCLM (z θ)).comp Dz)) θ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) a).hasFDerivAt).comp θ
    (hasFDerivAt_softmax_comp hz)

/-- Pointwise evaluation of the coordinatewise softmax differential
`(p a) * (Dz v a - ∑ p_j Dz v j)`. -/
theorem softmax_coord_fderiv_apply (s : ι → ℝ) (Dz : Θ →L[ℝ] (ι → ℝ)) (a : ι) (v : Θ) :
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) a).comp
        ((Convexity.softmaxDerivCLM s).comp Dz)) v =
      Finset.univ.softmax s a * (Dz v a - ∑ j : ι, Finset.univ.softmax s j * Dz v j) := by
  simp [Convexity.softmaxDerivCLM_apply]

/-- Explicit Fréchet derivative of `θ' ↦ Real.log (Finset.univ.softmax (z θ') a)` via
`Convexity.hasFDerivAt_softmax`: equals `(e_a - p)ᵀ Dz` where `p = Finset.univ.softmax (z θ)`. -/
theorem hasFDerivAt_log_softmax_apply [Nonempty ι] {z : Θ → ι → ℝ} {Dz : Θ →L[ℝ] (ι → ℝ)}
    {θ : Θ} (hz : HasFDerivAt z Dz θ) (a : ι) :
    HasFDerivAt (fun θ' ↦ Real.log (Finset.univ.softmax (z θ') a))
      ((softmaxLogDerivCLM (z θ) a).comp Dz) θ := by
  have hpos : 0 < Finset.univ.softmax (z θ) a :=
    Finset.softmax_pos Finset.univ_nonempty (z θ) a
  have hlog := (hasFDerivAt_softmax_apply hz a).log hpos.ne'
  refine hlog.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
    Convexity.softmaxDerivCLM_apply, softmaxLogDerivCLM_apply]
  rw [inv_mul_cancel_left₀ hpos.ne']

end SoftmaxDerivatives

section PolicyAndRolloutDerivatives

private lemma finset_softmax_eq_univ_subtype {ι : Type*} (S : Finset ι)
    (f : ι → ℝ) {a : ι} (ha : a ∈ S) :
    S.softmax f a = Finset.univ.softmax (fun x : {x : ι // x ∈ S} ↦ f x.1) ⟨a, ha⟩ := by
  simp only [Finset.softmax_apply, Finset.sum_coe_sort S fun j ↦ Real.exp (f j)]

section SkipAndPolicy

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Differentiability of `qSkip n (ψ θ') k` from differentiable `SkipParams` components. -/
theorem hasFDerivAt_qSkip {ψ : Θ → SkipParams} {θ : Θ}
    (hα : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').α) θ)
    (hβ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').β) θ)
    (hγ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').γ) θ) (n k : ℕ) :
    DifferentiableAt ℝ (fun θ' ↦ qSkip n (ψ θ') k) θ := by
  have hEq : (fun θ' ↦ qSkip n (ψ θ') k) =
      fun θ' ↦ (ψ θ').α * Real.exp (-(ψ θ').γ * (k : ℝ) * (2 * (n : ℝ))⁻¹) + (ψ θ').β := by
    ext θ'; rw [qSkip_def, div_eq_mul_inv]
  rw [hEq]
  have hexpArg : DifferentiableAt ℝ (fun θ' ↦ -(ψ θ').γ * (k : ℝ) * (2 * (n : ℝ))⁻¹) θ :=
    (hγ.neg.mul (differentiableAt_const (k : ℝ))).mul (differentiableAt_const _)
  exact (hα.mul hexpArg.exp).add hβ

/-- Differentiability of `skipScore n (ψ θ') k` when `0 ≤ (ψ θ).α` and `0 < (ψ θ).β`. -/
theorem hasFDerivAt_skipScore {ψ : Θ → SkipParams} {θ : Θ}
    (hα : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').α) θ)
    (hβ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').β) θ)
    (hγ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').γ) θ)
    (hα0 : 0 ≤ (ψ θ).α) (hβ0 : 0 < (ψ θ).β) (n k : ℕ) :
    DifferentiableAt ℝ (fun θ' ↦ skipScore n (ψ θ') k) θ := by
  have hEq : (fun θ' ↦ skipScore n (ψ θ') k) = fun θ' ↦ Real.log (qSkip n (ψ θ') k) := by
    ext θ'; exact skipScore_def n (ψ θ') k
  rw [hEq]
  exact (hasFDerivAt_qSkip hα hβ hγ n k).log (qSkip_pos n hα0 hβ0 k).ne'

/-- Differentiability of `actionScore (Fintype.card V) (u θ') (ψ θ') k a` at `θ`. -/
theorem differentiableAt_actionScore {V C : Type*} [Fintype V] {u : Θ → V → C → ℝ}
    {ψ : Θ → SkipParams} {θ : Θ} (hu : ∀ v c, DifferentiableAt ℝ (fun θ' ↦ u θ' v c) θ)
    (hα : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').α) θ)
    (hβ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').β) θ)
    (hγ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').γ) θ)
    (hα0 : 0 ≤ (ψ θ).α) (hβ0 : 0 < (ψ θ).β) (k : ℕ) (a : ExtendedAction V C) :
    DifferentiableAt ℝ (fun θ' ↦ actionScore (Fintype.card V) (u θ') (ψ θ') k a) θ := by
  cases a with
  | task v c => simpa only [actionScore_task] using hu v c
  | skip => simpa only [actionScore_skip] using hasFDerivAt_skipScore hα hβ hγ hα0 hβ0 _ k

/-- Differentiability of single-step `skipPolicyProb` on eligible actions via
`Convexity.hasFDerivAt_softmax`. -/
theorem differentiableAt_skipPolicyProb {V C : Type*} {r : ℕ} [Fintype V] [Fintype C]
    [DecidableEq C] {P : Problem V C r} {st : PartialSchedule V C} {u : Θ → V → C → ℝ}
    {ψ : Θ → SkipParams} {θ : Θ} (hu : ∀ v c, DifferentiableAt ℝ (fun θ' ↦ u θ' v c) θ)
    (hα : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').α) θ)
    (hβ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').β) θ)
    (hγ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').γ) θ)
    (hα0 : 0 ≤ (ψ θ).α) (hβ0 : 0 < (ψ θ).β) (k : ℕ)
    {a : ExtendedAction V C} (ha : IsExtendedActionEligible P st a) :
    DifferentiableAt ℝ (fun θ' ↦ skipPolicyProb P st (u θ') (ψ θ') k a) θ := by
  have hm : a ∈ eligibleActions P st := (mem_eligibleActions P st a).mpr ha
  let S := eligibleActions P st
  let : Nonempty {x : ExtendedAction V C // x ∈ S} := ⟨⟨a, hm⟩⟩
  let z : Θ → {x : ExtendedAction V C // x ∈ S} → ℝ :=
    fun θ' x ↦ actionScore (Fintype.card V) (u θ') (ψ θ') k x.1
  have hz : DifferentiableAt ℝ z θ := differentiableAt_pi.mpr fun x ↦
    differentiableAt_actionScore hu hα hβ hγ hα0 hβ0 k x.1
  have hEq : (fun θ' ↦ skipPolicyProb P st (u θ') (ψ θ') k a) =
      fun θ' ↦ Finset.univ.softmax (z θ') ⟨a, hm⟩ := by
    ext θ'
    rw [skipPolicyProb_apply_of_mem (u θ') (ψ θ') k hm, finset_softmax_eq_univ_subtype]
  rw [hEq]
  exact (hasFDerivAt_softmax_apply hz.hasFDerivAt ⟨a, hm⟩).differentiableAt

/-- Explicit Fréchet derivative formula for `Real.log (skipPolicyProb P st (u θ') (ψ θ') k a)`
via `Convexity.hasFDerivAt_softmax`. -/
theorem hasFDerivAt_log_skipPolicyProb {V C : Type*} {r : ℕ} [Fintype V] [Fintype C]
    [DecidableEq C] {P : Problem V C r} {st : PartialSchedule V C} {u : Θ → V → C → ℝ}
    {ψ : Θ → SkipParams} {θ : Θ} {k : ℕ} {Ds : Θ →L[ℝ] (ExtendedAction V C → ℝ)}
    (hs : HasFDerivAt (fun θ' ↦ actionScore (Fintype.card V) (u θ') (ψ θ') k) Ds θ)
    {a : ExtendedAction V C} (ha : IsExtendedActionEligible P st a) :
    HasFDerivAt (fun θ' ↦ Real.log (skipPolicyProb P st (u θ') (ψ θ') k a))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ExtendedAction V C ↦ ℝ) a -
        ∑ b ∈ eligibleActions P st, skipPolicyProb P st (u θ) (ψ θ) k b •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ExtendedAction V C ↦ ℝ) b).comp Ds)
      θ := by
  have hm : a ∈ eligibleActions P st := (mem_eligibleActions P st a).mpr ha
  let S := eligibleActions P st
  let : Nonempty {x : ExtendedAction V C // x ∈ S} := ⟨⟨a, hm⟩⟩
  let projS : (ExtendedAction V C → ℝ) →L[ℝ] ({x : ExtendedAction V C // x ∈ S} → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f x ↦ f x.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hz : HasFDerivAt (fun θ' (x : {x : ExtendedAction V C // x ∈ S}) ↦
      actionScore (Fintype.card V) (u θ') (ψ θ') k x.1) (projS.comp Ds) θ :=
    projS.hasFDerivAt.comp θ hs
  have hlog := hasFDerivAt_log_softmax_apply hz ⟨a, hm⟩
  have hEq : (fun θ' ↦ Real.log (skipPolicyProb P st (u θ') (ψ θ') k a)) =
      fun θ' ↦ Real.log (Finset.univ.softmax (fun x : {x : ExtendedAction V C // x ∈ S} ↦
        actionScore (Fintype.card V) (u θ') (ψ θ') k x.1) ⟨a, hm⟩) := by
    ext θ'
    rw [skipPolicyProb_apply_of_mem (u θ') (ψ θ') k hm, finset_softmax_eq_univ_subtype]
  rw [hEq]
  refine hlog.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    softmaxLogDerivCLM_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul, projS]
  have hsum : (∑ j : {x : ExtendedAction V C // x ∈ S},
      Finset.univ.softmax (fun x : {x : ExtendedAction V C // x ∈ S} ↦
        actionScore (Fintype.card V) (u θ) (ψ θ) k x.1) j * Ds v j.1) =
      ∑ b ∈ S, skipPolicyProb P st (u θ) (ψ θ) k b * Ds v b := by
    rw [← Finset.sum_coe_sort S (fun b ↦ skipPolicyProb P st (u θ) (ψ θ) k b * Ds v b)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [skipPolicyProb_apply_of_mem (u θ) (ψ θ) k x.2, finset_softmax_eq_univ_subtype S _ x.2]
  rw [hsum]

end SkipAndPolicy

variable {Θ V C : Type*} {r : ℕ} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- Differentiability of `alg2RolloutProbFrom` along any valid step sequence `IsAlg2StepsValid`.
-/
theorem differentiableAt_alg2RolloutProbFrom {P : Problem V C r} {u : Θ → V → C → ℝ}
    {ψ : Θ → SkipParams} {θ : Θ} (hu : ∀ v c, DifferentiableAt ℝ (fun θ' ↦ u θ' v c) θ)
    (hα : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').α) θ)
    (hβ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').β) θ)
    (hγ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').γ) θ)
    (hα0 : 0 ≤ (ψ θ).α) (hβ0 : 0 < (ψ θ).β) :
    ∀ (k : ℕ) (st : PartialSchedule V C) {ω : List (ExtendedAction V C)},
      IsAlg2StepsValid P st ω →
        DifferentiableAt ℝ (fun θ' ↦ alg2RolloutProbFrom P (u θ') (ψ θ') k st ω) θ
  | _, _, [], _ => by simp [differentiableAt_const]
  | k, st, a :: ω, hω => by
    rcases (isAlg2StepsValid_cons P st a ω).mp hω with ⟨_, ha, hrest⟩
    have hEq : (fun θ' ↦ alg2RolloutProbFrom P (u θ') (ψ θ') k st (a :: ω)) =
        fun θ' ↦ skipPolicyProb P st (u θ') (ψ θ') k a *
          alg2RolloutProbFrom P (u θ') (ψ θ') (k + 1) (applyExtendedAction P st a) ω := by
      ext θ'; exact alg2RolloutProbFrom_cons P (u θ') (ψ θ') k st a ω
    rw [hEq]
    exact (differentiableAt_skipPolicyProb hu hα hβ hγ hα0 hβ0 k ha).mul
      (differentiableAt_alg2RolloutProbFrom hu hα hβ hγ hα0 hβ0 (k + 1) _ hrest)

/-- Differentiability of `alg2RolloutProb P defaultPool (u ·) (ψ ·) ω` for any valid rollout `ω`.
-/
theorem differentiableAt_alg2RolloutProb {P : Problem V C r} {defaultPool : C}
    {u : Θ → V → C → ℝ} {ψ : Θ → SkipParams} {θ : Θ}
    (hu : ∀ v c, DifferentiableAt ℝ (fun θ' ↦ u θ' v c) θ)
    (hα : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').α) θ)
    (hβ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').β) θ)
    (hγ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').γ) θ)
    (hα0 : 0 ≤ (ψ θ).α) (hβ0 : 0 < (ψ θ).β)
    {ω : List (ExtendedAction V C)} (hω : IsAlg2Rollout P defaultPool ω) :
    DifferentiableAt ℝ (fun θ' ↦ alg2RolloutProb P defaultPool (u θ') (ψ θ') ω) θ := by
  simpa only [alg2RolloutProb_def] using
    differentiableAt_alg2RolloutProbFrom hu hα hβ hγ hα0 hβ0 0
      (initPartialSchedule defaultPool) hω.1

/-- Decomposition of the rollout score gradient `∇_θ log p_θ(ω | P)` as a sum of step
score gradients over `t : Fin ω.length`. -/
theorem fderiv_log_alg2RolloutProb_eq_sum {P : Problem V C r} {defaultPool : C}
    {u : Θ → V → C → ℝ} {ψ : Θ → SkipParams} {θ : Θ}
    (hu : ∀ v c, DifferentiableAt ℝ (fun θ' ↦ u θ' v c) θ)
    (hα : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').α) θ)
    (hβ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').β) θ)
    (hγ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').γ) θ)
    (hα0 : 0 ≤ (ψ θ).α) (hβ0 : 0 < (ψ θ).β)
    {ω : List (ExtendedAction V C)} (hω : IsAlg2Rollout P defaultPool ω) :
    fderiv ℝ (fun θ' ↦ Real.log (alg2RolloutProb P defaultPool (u θ') (ψ θ') ω)) θ =
      ∑ t : Fin ω.length, fderiv ℝ (fun θ' ↦ Real.log (skipPolicyProb P
        (alg2RunTrace P (initPartialSchedule defaultPool) (ω.take t.1)) (u θ') (ψ θ') t.1
        ω[t])) θ := by
  have hsteps : ∀ (k : ℕ) (st : PartialSchedule V C) (l : List (ExtendedAction V C)),
      IsAlg2StepsValid P st l → ∀ t : Fin l.length,
        IsExtendedActionEligible P (alg2RunTrace P st (l.take t.1)) l[t] := by
    intro k st l; induction l generalizing k st with
    | nil => intro _ t; exact Fin.elim0 t
    | cons a l' ih =>
      intro hl t
      rcases (isAlg2StepsValid_cons P st a l').mp hl with ⟨_, ha, hrest⟩
      refine Fin.cases ?_ (fun t' ↦ ?_) t
      · simpa using ha
      · simpa using ih (k + 1) (applyExtendedAction P st a) hrest t'
  have hstepDiff : ∀ t : Fin ω.length,
      HasFDerivAt (fun θ' ↦ Real.log (skipPolicyProb P
        (alg2RunTrace P (initPartialSchedule defaultPool) (ω.take t.1)) (u θ') (ψ θ') t.1 ω[t]))
        (fderiv ℝ (fun θ' ↦ Real.log (skipPolicyProb P
          (alg2RunTrace P (initPartialSchedule defaultPool) (ω.take t.1)) (u θ') (ψ θ') t.1 ω[t]))
          θ) θ := fun t ↦ by
    have hel := hsteps 0 (initPartialSchedule defaultPool) ω hω.1 t
    have hp := skipPolicyProb_pos_of_eligible (u θ) (ψ θ) t.1 hel
    exact ((differentiableAt_skipPolicyProb hu hα hβ hγ hα0 hβ0 t.1 hel).log hp.ne').hasFDerivAt
  have hlogEq : (fun θ' ↦ Real.log (alg2RolloutProb P defaultPool (u θ') (ψ θ') ω)) =
      fun θ' ↦ ∑ t : Fin ω.length, Real.log (skipPolicyProb P
        (alg2RunTrace P (initPartialSchedule defaultPool) (ω.take t.1)) (u θ') (ψ θ') t.1
        ω[t]) := by
    ext θ'; exact log_alg2RolloutProb_eq_sum (u θ') (ψ θ') hω
  rw [hlogEq]
  exact (HasFDerivAt.fun_sum fun t _ ↦ hstepDiff t).fderiv

end PolicyAndRolloutDerivatives

section REINFORCE

/-- Expected rollout cost `∑ ω ∈ alg2Rollouts P defaultPool, p(ω) * cost(ω)`. -/
noncomputable def expectedRolloutCost {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] {r : ℕ} (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) (cost : List (ExtendedAction V C) → ℝ) : ℝ :=
  ∑ ω ∈ alg2Rollouts P defaultPool, alg2RolloutProb P defaultPool u ψ ω * cost ω

/-- Definitional unfolding of `expectedRolloutCost`. -/
lemma expectedRolloutCost_def {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] {r : ℕ} (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) (cost : List (ExtendedAction V C) → ℝ) :
    expectedRolloutCost P defaultPool u ψ cost =
      ∑ ω ∈ alg2Rollouts P defaultPool, alg2RolloutProb P defaultPool u ψ ω * cost ω := by
  rfl

/-- Expected makespan under the skip-extended generation map `skipExtendedGenMap`. -/
noncomputable def expectedMakespanSd {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] [Nonempty C] {r : ℕ} (P : Problem V C r) (defaultPool : C)
    (u : V → C → ℝ) (ψ : SkipParams) : ℝ :=
  expectedRolloutCost P defaultPool u ψ (fun ω ↦ makespan P (skipExtendedGenMap P ω))

/-- Definitional unfolding of `expectedMakespanSd`. -/
lemma expectedMakespanSd_def {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] [Nonempty C] {r : ℕ} (P : Problem V C r) (defaultPool : C)
    (u : V → C → ℝ) (ψ : SkipParams) :
    expectedMakespanSd P defaultPool u ψ =
      expectedRolloutCost P defaultPool u ψ (fun ω ↦ makespan P (skipExtendedGenMap P ω)) := by
  rfl

/-- Expected makespan under Algorithm 2's schedule realization `alg2RolloutSchedule`. -/
noncomputable def expectedMakespanAlg2 {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] {r : ℕ} (P : Problem V C r) (defaultPool : C)
    (u : V → C → ℝ) (ψ : SkipParams) : ℝ :=
  expectedRolloutCost P defaultPool u ψ (fun ω ↦ makespan P (alg2RolloutSchedule P defaultPool ω))

/-- Definitional unfolding of `expectedMakespanAlg2`. -/
lemma expectedMakespanAlg2_def {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] {r : ℕ} (P : Problem V C r) (defaultPool : C)
    (u : V → C → ℝ) (ψ : SkipParams) :
    expectedMakespanAlg2 P defaultPool u ψ =
      expectedRolloutCost P defaultPool u ψ
        (fun ω ↦ makespan P (alg2RolloutSchedule P defaultPool ω)) := by
  rfl

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- General finite-space REINFORCE identity with baseline `b : ℝ`: if `∑ ω ∈ S, p θ' ω = 1`
identically in `θ'`, `0 < p θ ω`, and `p · ω` is differentiable at `θ` for all `ω ∈ S`, then the
Fréchet derivative of `∑ ω ∈ S, p θ' ω * cost ω` at `θ` equals
`∑ ω ∈ S, (cost ω - b) • (p θ ω • fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ)`. -/
theorem reinforce_gradient_finset {Ω : Type*} (S : Finset Ω) (p : Θ → Ω → ℝ)
    {Dp : Ω → Θ →L[ℝ] ℝ} {θ : Θ} (hsum : ∀ θ', ∑ ω ∈ S, p θ' ω = 1)
    (hpos : ∀ ω ∈ S, 0 < p θ ω) (hdiff : ∀ ω ∈ S, HasFDerivAt (fun θ' ↦ p θ' ω) (Dp ω) θ)
    (cost : Ω → ℝ) (b : ℝ) :
    HasFDerivAt (fun θ' ↦ ∑ ω ∈ S, p θ' ω * cost ω)
      (∑ ω ∈ S, (cost ω - b) • (p θ ω • fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ)) θ := by
  have hsum_deriv : HasFDerivAt (fun θ' ↦ ∑ ω ∈ S, p θ' ω) (∑ ω ∈ S, Dp ω) θ :=
    HasFDerivAt.fun_sum fun ω hω ↦ hdiff ω hω
  have hsum_const : HasFDerivAt (fun θ' ↦ ∑ ω ∈ S, p θ' ω) (0 : Θ →L[ℝ] ℝ) θ := by
    have hEq : (fun θ' ↦ ∑ ω ∈ S, p θ' ω) = fun _ ↦ (1 : ℝ) := funext hsum
    rw [hEq]
    exact hasFDerivAt_const (1 : ℝ) θ
  have hzero : ∑ ω ∈ S, Dp ω = 0 := hsum_deriv.unique hsum_const
  have hobj : HasFDerivAt (fun θ' ↦ ∑ ω ∈ S, p θ' ω * cost ω)
      (∑ ω ∈ S, cost ω • Dp ω) θ := by
    refine HasFDerivAt.fun_sum fun ω hω ↦ ?_
    have hmul := (hdiff ω hω).mul_const (cost ω)
    refine hmul.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  refine hobj.congr_fderiv ?_
  have hterm : ∀ ω ∈ S, p θ ω • fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ = Dp ω := fun ω hω ↦ by
    have hlog := ((hdiff ω hω).log (hpos ω hω).ne').fderiv
    rw [hlog, smul_smul, mul_inv_cancel₀ (hpos ω hω).ne', one_smul]
  calc
    ∑ ω ∈ S, cost ω • Dp ω
      = ∑ ω ∈ S, cost ω • Dp ω - b • (∑ ω ∈ S, Dp ω) := by rw [hzero, smul_zero, sub_zero]
    _ = ∑ ω ∈ S, (cost ω • Dp ω - b • Dp ω) := by
          rw [Finset.smul_sum, Finset.sum_sub_distrib]
    _ = ∑ ω ∈ S, (cost ω - b) • Dp ω := by
          refine Finset.sum_congr rfl fun ω _ ↦ (sub_smul (cost ω) b (Dp ω)).symm
    _ = ∑ ω ∈ S, (cost ω - b) • (p θ ω • fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ) := by
          refine Finset.sum_congr rfl fun ω hω ↦ by rw [hterm ω hω]

/-- REINFORCE policy gradient theorem for `alg2RolloutProb` assuming differentiability of each
rollout probability at `θ`. -/
theorem reinforce_gradient_alg2Rollout_of_hasFDerivAt_prob {V C : Type*} {r : ℕ}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    (defaultPool : C) (u : Θ → V → C → ℝ) (ψ : Θ → SkipParams) {θ : Θ}
    {Dp : List (ExtendedAction V C) → Θ →L[ℝ] ℝ}
    (hdiff : ∀ ω ∈ alg2Rollouts P defaultPool,
      HasFDerivAt (fun θ' ↦ alg2RolloutProb P defaultPool (u θ') (ψ θ') ω) (Dp ω) θ)
    (cost : List (ExtendedAction V C) → ℝ) (b : ℝ) :
    HasFDerivAt (fun θ' ↦ expectedRolloutCost P defaultPool (u θ') (ψ θ') cost)
      (∑ ω ∈ alg2Rollouts P defaultPool, (cost ω - b) •
        (alg2RolloutProb P defaultPool (u θ) (ψ θ) ω •
          fderiv ℝ (fun θ' ↦ Real.log (alg2RolloutProb P defaultPool (u θ') (ψ θ') ω)) θ)) θ := by
  simpa only [expectedRolloutCost_def] using
    reinforce_gradient_finset (alg2Rollouts P defaultPool)
      (fun θ' ω ↦ alg2RolloutProb P defaultPool (u θ') (ψ θ') ω)
      (fun θ' ↦ sum_alg2RolloutProb_eq_one hP hcompat defaultPool (u θ') (ψ θ'))
      (fun _ hω ↦ alg2RolloutProb_pos_of_isAlg2Rollout (u θ) (ψ θ) (mem_alg2Rollouts.mp hω))
      hdiff cost b

/-- End-to-end REINFORCE policy gradient theorem for Algorithm 2: from differentiable task-pool
scores `u` and positive differentiable skip parameters `ψ` at `θ`, for any baseline `b : ℝ` and
cost function `cost`, the gradient of expected cost equals the baseline-centered log-likelihood
score-function expectation. -/
theorem reinforce_gradient_alg2Rollout {V C : Type*} {r : ℕ}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    (defaultPool : C) (u : Θ → V → C → ℝ) (ψ : Θ → SkipParams) {θ : Θ}
    (hu : ∀ v c, DifferentiableAt ℝ (fun θ' ↦ u θ' v c) θ)
    (hα : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').α) θ)
    (hβ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').β) θ)
    (hγ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').γ) θ)
    (hψ : (ψ θ).IsPositive) (cost : List (ExtendedAction V C) → ℝ) (b : ℝ) :
    HasFDerivAt (fun θ' ↦ expectedRolloutCost P defaultPool (u θ') (ψ θ') cost)
      (∑ ω ∈ alg2Rollouts P defaultPool, (cost ω - b) •
        (alg2RolloutProb P defaultPool (u θ) (ψ θ) ω •
          fderiv ℝ (fun θ' ↦ Real.log (alg2RolloutProb P defaultPool (u θ') (ψ θ') ω)) θ)) θ :=
  reinforce_gradient_alg2Rollout_of_hasFDerivAt_prob hP hcompat defaultPool u ψ
    (fun _ hω ↦ (differentiableAt_alg2RolloutProb hu hα hβ hγ hψ.1.le hψ.2.1
      (mem_alg2Rollouts.mp hω)).hasFDerivAt)
    cost b

/-- REINFORCE policy gradient specialized to the makespan of `skipExtendedGenMap`. -/
theorem reinforce_gradient_alg2Rollout_makespan {V C : Type*} {r : ℕ}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Nonempty C]
    {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    (defaultPool : C) (u : Θ → V → C → ℝ) (ψ : Θ → SkipParams) {θ : Θ}
    (hu : ∀ v c, DifferentiableAt ℝ (fun θ' ↦ u θ' v c) θ)
    (hα : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').α) θ)
    (hβ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').β) θ)
    (hγ : DifferentiableAt ℝ (fun θ' ↦ (ψ θ').γ) θ)
    (hψ : (ψ θ).IsPositive) (b : ℝ) :
    HasFDerivAt (fun θ' ↦ expectedMakespanSd P defaultPool (u θ') (ψ θ'))
      (∑ ω ∈ alg2Rollouts P defaultPool, (makespan P (skipExtendedGenMap P ω) - b) •
        (alg2RolloutProb P defaultPool (u θ) (ψ θ) ω •
          fderiv ℝ (fun θ' ↦ Real.log (alg2RolloutProb P defaultPool (u θ') (ψ θ') ω)) θ)) θ := by
  simpa only [expectedMakespanSd_def] using
    reinforce_gradient_alg2Rollout hP hcompat defaultPool u ψ hu hα hβ hγ hψ
      (fun ω ↦ makespan P (skipExtendedGenMap P ω)) b

/-- Weighted batch / empirical expectation REINFORCE gradient over a finite collection of
scheduling instances `I` (possibly of varying task and pool cardinalities). -/
theorem reinforce_gradient_batch {I : Type*} [Fintype I]
    {V : I → Type*} {C : I → Type*} {r : I → ℕ}
    [∀ i, Fintype (V i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (C i)]
    (P : (i : I) → Problem (V i) (C i) (r i))
    (hP : ∀ i, (P i).IsWellFormed)
    (hcompat : ∀ i (v : V i), ∃ c : C i, IsActionCompatible (P i) (v, c))
    (defaultPool : (i : I) → C i)
    (u : (i : I) → Θ → V i → C i → ℝ) (ψ : (i : I) → Θ → SkipParams) {θ : Θ}
    (hu : ∀ i v c, DifferentiableAt ℝ (fun θ' ↦ u i θ' v c) θ)
    (hα : ∀ i, DifferentiableAt ℝ (fun θ' ↦ (ψ i θ').α) θ)
    (hβ : ∀ i, DifferentiableAt ℝ (fun θ' ↦ (ψ i θ').β) θ)
    (hγ : ∀ i, DifferentiableAt ℝ (fun θ' ↦ (ψ i θ').γ) θ)
    (hψ : ∀ i, (ψ i θ).IsPositive)
    (cost : (i : I) → List (ExtendedAction (V i) (C i)) → ℝ)
    (weight baseline : I → ℝ) :
    HasFDerivAt
      (fun θ' ↦ ∑ i : I, weight i *
        expectedRolloutCost (P i) (defaultPool i) (u i θ') (ψ i θ') (cost i))
      (∑ i : I, weight i •
        ∑ ω ∈ alg2Rollouts (P i) (defaultPool i), (cost i ω - baseline i) •
          (alg2RolloutProb (P i) (defaultPool i) (u i θ) (ψ i θ) ω •
            fderiv ℝ (fun θ' ↦ Real.log
              (alg2RolloutProb (P i) (defaultPool i) (u i θ') (ψ i θ') ω)) θ)) θ := by
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hi := reinforce_gradient_alg2Rollout (hP i) (hcompat i) (defaultPool i) (u i) (ψ i)
    (hu i) (hα i) (hβ i) (hγ i) (hψ i) (cost i) (baseline i)
  simpa only [smul_eq_mul] using hi.const_mul (weight i)

/-- Batch REINFORCE gradient specialized to `expectedMakespanSd` over weighted instances `I`. -/
theorem reinforce_gradient_batch_makespan {I : Type*} [Fintype I]
    {V : I → Type*} {C : I → Type*} {r : I → ℕ}
    [∀ i, Fintype (V i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (C i)]
    (P : (i : I) → Problem (V i) (C i) (r i))
    (hP : ∀ i, (P i).IsWellFormed)
    (hcompat : ∀ i (v : V i), ∃ c : C i, IsActionCompatible (P i) (v, c))
    (defaultPool : (i : I) → C i)
    (u : (i : I) → Θ → V i → C i → ℝ) (ψ : (i : I) → Θ → SkipParams) {θ : Θ}
    (hu : ∀ i v c, DifferentiableAt ℝ (fun θ' ↦ u i θ' v c) θ)
    (hα : ∀ i, DifferentiableAt ℝ (fun θ' ↦ (ψ i θ').α) θ)
    (hβ : ∀ i, DifferentiableAt ℝ (fun θ' ↦ (ψ i θ').β) θ)
    (hγ : ∀ i, DifferentiableAt ℝ (fun θ' ↦ (ψ i θ').γ) θ)
    (hψ : ∀ i, (ψ i θ).IsPositive)
    (weight baseline : I → ℝ) :
    HasFDerivAt
      (fun θ' ↦ ∑ i : I, weight i *
        expectedMakespanSd (P i) (defaultPool i) (u i θ') (ψ i θ'))
      (∑ i : I, weight i •
        ∑ ω ∈ alg2Rollouts (P i) (defaultPool i),
          (makespan (P i) (skipExtendedGenMap (P i) ω) - baseline i) •
            (alg2RolloutProb (P i) (defaultPool i) (u i θ) (ψ i θ) ω •
              fderiv ℝ (fun θ' ↦ Real.log
                (alg2RolloutProb (P i) (defaultPool i) (u i θ') (ψ i θ') ω)) θ)) θ := by
  simpa only [expectedMakespanSd_def] using
    reinforce_gradient_batch P hP hcompat defaultPool u ψ hu hα hβ hγ hψ
      (fun i ω ↦ makespan (P i) (skipExtendedGenMap (P i) ω)) weight baseline

end REINFORCE

end SoftmaxDerivativeAndREINFORCE

end Papers.arxiv_2603_23249
