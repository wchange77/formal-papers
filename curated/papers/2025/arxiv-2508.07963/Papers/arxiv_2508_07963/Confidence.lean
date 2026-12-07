module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07963.Verdict
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Confidence Score, Likelihood-Ratio Lower Bound (Theorem 4), and Convergence (Proposition 1)

This module formalizes Section 4 of Esparza and Fischer, *Runtime Verification for LTL in
Stochastic Systems* (`arXiv:2508.07963`):

- Partition of candidate product Markov chains into `chainsProbOne` (`ℳ₁`) and `chainsProbLtOne`
  (`ℳ₀`) (`Definition 7`).
- The likelihood-ratio confidence score `confidenceScore` (`Γ(π) ∈ [1, ∞]`, `Definition 8`).
- The minimum BSCC leave count `minBSCCLeaves` (`m_π`, `Definition 9`) and the computable
  confidence lower bound `confidenceLowerBound` (`γ(π) = (1 / (1 - pmin))^{m_π}`, `Definition 10`).
- **Theorem 4 (`thm_lwb`, `thm_lwb_confidenceScore`)**: For every closed valid product trace `π`
  with `condSatProb M_π φ π = 1`, every `pmin ∈ (0, 1]`, and every `M ∈ ℳ₀` (more generally,
  every product-compatible chain `M` with `HasMinProb pmin` and `condSatProb M φ π < 1`),
  `L(M_π | π) ≥ γ(π) · L(M | π)` and hence `Γ(π) ≥ γ(π)`. (We also provide the real-valued form
  for `pmin < 1` and the symmetric form when `condSatProb M_π φ π = 0`.)
- **Proposition 1 (`prop_limit`)**: For every finite-state Markov chain `M` and every
  `pmin ∈ (0, 1]`, `Pr_M(liminf_{i → ∞} γ(ρ^{≤ i}) = ∞) = 1`.

## Main definitions

- `Papers.arxiv_2508_07963.IsProductChainInClass`, `chainsProbOne`, `chainsProbLtOne`
- `Papers.arxiv_2508_07963.confidenceScore`
- `Papers.arxiv_2508_07963.minBSCCLeaves`, `confidenceFactor`, `confidenceLowerBound`

## Main results

- `Papers.arxiv_2508_07963.thm_lwb_of_compatible`, `thm_lwb`, `thm_lwb_real`,
  `thm_lwb_confidenceScore`, `thm_lwb_false` (Theorem 4)
- `Papers.arxiv_2508_07963.prop_limit` (Proposition 1)

## References

- J. Esparza, V. Fischer, *Runtime Verification for LTL in Stochastic Systems*,
  `arXiv:2508.07963`, Section 4, Theorem 4 and Proposition 1.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2508_07963

/-! ### Minimum BSCC Leave Count `m_π` and Confidence Lower Bound `γ(π)` -/

section ConfidenceLowerBound

variable {S : Type*}

/-- Minimum number of times `π` leaves any state of its unique BSCC (`m_π`, Definition 9,
`main.tex:832-835`). -/
noncomputable def minBSCCLeaves (π : FinTrace S) : ℕ := by
  classical
  exact (π.uniqueBSCCFinset.image π.leaveCount).min'
    (π.uniqueBSCCFinset_nonempty.image π.leaveCount)

/-- `minBSCCLeaves π` is at most `π.leaveCount r` for every `r ∈ π.uniqueBSCC`. -/
theorem minBSCCLeaves_le {π : FinTrace S} {r : S} (hr : r ∈ π.uniqueBSCC) :
    minBSCCLeaves π ≤ π.leaveCount r := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem π.leaveCount
    (π.mem_uniqueBSCCFinset_iff.mpr hr))

/-- `minBSCCLeaves π` is attained at some state `r ∈ π.uniqueBSCC`. -/
theorem exists_mem_uniqueBSCC_leaveCount_eq (π : FinTrace S) :
    ∃ r ∈ π.uniqueBSCC, π.leaveCount r = minBSCCLeaves π := by
  classical
  have hmem := Finset.min'_mem (π.uniqueBSCCFinset.image π.leaveCount)
    (π.uniqueBSCCFinset_nonempty.image π.leaveCount)
  obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
  exact ⟨r, π.mem_uniqueBSCCFinset_iff.mp hr, hreq⟩

/-- Lower bound characterization of `minBSCCLeaves π`. -/
theorem le_minBSCCLeaves_iff {π : FinTrace S} {k : ℕ} :
    k ≤ minBSCCLeaves π ↔ ∀ r ∈ π.uniqueBSCC, k ≤ π.leaveCount r := by
  constructor
  · intro hk r hr; exact le_trans hk (minBSCCLeaves_le hr)
  · intro hall
    obtain ⟨r, hr, hreq⟩ := exists_mem_uniqueBSCC_leaveCount_eq π
    rw [← hreq]
    exact hall r hr

/-- For every closed trace `π`, `minBSCCLeaves π ≥ 1`. -/
theorem minBSCCLeaves_pos_of_closed {π : FinTrace S} (hclosed : π.IsClosed) :
    0 < minBSCCLeaves π := by
  obtain ⟨r, hr, hreq⟩ := exists_mem_uniqueBSCC_leaveCount_eq π
  rw [← hreq]
  exact π.leaveCount_pos_of_closed hclosed (π.mem_states_of_mem_uniqueBSCC hr)

/-- Base factor `(1 - pmin)⁻¹ ∈ ℝ≥0∞` (equals `⊤` when `pmin = 1`). -/
noncomputable def confidenceFactor (pmin : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - pmin))⁻¹

/-- Computable confidence lower bound `γ(π) = (1 / (1 - pmin))^{m_π} ∈ ℝ≥0∞`
(Definition 10, `main.tex:837-844`). -/
noncomputable def confidenceLowerBound (pmin : ℝ) (π : FinTrace S) : ℝ≥0∞ :=
  (confidenceFactor pmin) ^ (minBSCCLeaves π)

/-- For `pmin < 1`, `confidenceLowerBound pmin π` equals
`ENNReal.ofReal ((1 / (1 - pmin)) ^ minBSCCLeaves π)`. -/
theorem confidenceLowerBound_eq_ofReal {pmin : ℝ} (hlt : pmin < 1) (π : FinTrace S) :
    confidenceLowerBound pmin π =
      ENNReal.ofReal ((1 / (1 - pmin)) ^ (minBSCCLeaves π)) := by
  unfold confidenceLowerBound confidenceFactor
  have hpos : 0 < 1 - pmin := sub_pos.mpr hlt
  rw [one_div, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hpos]

/-- For `0 < pmin ≤ 1`, `1 < confidenceFactor pmin`. -/
theorem one_lt_confidenceFactor {pmin : ℝ} (hpos : 0 < pmin) (hle : pmin ≤ 1) :
    1 < confidenceFactor pmin := by
  unfold confidenceFactor
  rcases lt_or_eq_of_le hle with hlt | rfl
  · have hsub_pos : 0 < 1 - pmin := sub_pos.mpr hlt
    have hsub_lt : 1 - pmin < 1 := by linarith
    rw [← ENNReal.ofReal_inv_of_pos hsub_pos, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hsub_pos)).mpr
      (one_lt_inv_iff₀.mpr ⟨hsub_pos, hsub_lt⟩)
  · simp

/-- `confidenceLowerBound` is monotone in `minBSCCLeaves` when `0 < pmin ≤ 1`. -/
theorem confidenceFactor_pow_mono {pmin : ℝ} (hpos : 0 < pmin) (hle : pmin ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) :
    (confidenceFactor pmin) ^ m ≤ (confidenceFactor pmin) ^ n :=
  pow_le_pow_right₀ (le_of_lt (one_lt_confidenceFactor hpos hle)) hmn

/-- If `f : ℕ → ℕ` tends to `∞` and `0 < pmin ≤ 1`, then `(confidenceFactor pmin) ^ (f i)` tends
to `⊤` in `ℝ≥0∞`. -/
theorem tendsto_confidenceFactor_pow_top {pmin : ℝ} (hpos : 0 < pmin) (hle : pmin ≤ 1)
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun i => (confidenceFactor pmin) ^ (f i)) atTop (nhds ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  rcases lt_or_eq_of_le hle with hlt | rfl
  · have hsub_pos : 0 < 1 - pmin := sub_pos.mpr hlt
    have hbase_gt : (1 : ℝ) < (1 - pmin)⁻¹ := one_lt_inv_iff₀.mpr ⟨hsub_pos, by linarith⟩
    have htend : Tendsto (fun n : ℕ => ((1 - pmin)⁻¹ : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hbase_gt
    have hev : ∀ᶠ n in atTop, ((M : ℝ) < ((1 - pmin)⁻¹ : ℝ) ^ n) :=
      htend.eventually_gt_atTop (M : ℝ)
    filter_upwards [hf.eventually hev] with i hi
    have heq : (confidenceFactor pmin) ^ (f i) =
        ENNReal.ofReal (((1 - pmin)⁻¹ : ℝ) ^ (f i)) := by
      unfold confidenceFactor
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hsub_pos]
    rw [heq]
    have hM_eq : (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [hM_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos (inv_pos.mpr hsub_pos) _)).mpr hi
  · filter_upwards [hf.eventually_ge_atTop 1] with i hi
    have hne : f i ≠ 0 := by omega
    have heq : (confidenceFactor 1) ^ (f i) = ⊤ := by
      simp [confidenceFactor, ENNReal.top_pow hne]
    rw [heq]
    exact ENNReal.coe_lt_top

end ConfidenceLowerBound

/-! ### Candidate Classes `ℳ₁`, `ℳ₀`, Confidence Score `Γ(π)`, and Theorem 4 (`thm:lwb`) -/

section Theorem4

variable {Q AP S : Type*}

/-- Membership of `M` in the paper's product-chain class `ℳ = {A ⊗ M_base | M_base ∈ M_under}`
with minimum transition probability `pmin` (`main.tex:414-418`). -/
def IsProductChainInClass [Fintype Q] (A : DRA Q (Set AP)) (interp : AP → Set S) (pmin : ℝ)
    (M : FinMarkovChain (Q × S)) : Prop :=
  ∃ M_base : FinMarkovChain S, M_base.HasMinProb pmin ∧ M = M_base.product A interp

/-- `ℳ₁`: product chains in `ℳ` giving conditional probability `1` to `φ` given `π`
(`Definition 7`, `main.tex:804`). -/
def chainsProbOne [Fintype Q] (A : DRA Q (Set AP)) (φ : LTLFormula AP) (interp : AP → Set S)
    (pmin : ℝ) (π : FinTrace (Q × S)) : Set (FinMarkovChain (Q × S)) :=
  { M | IsProductChainInClass A interp pmin M ∧ condSatProb M φ interp π = 1 }

/-- `ℳ₀`: product chains in `ℳ` giving conditional probability `< 1` to `φ` given `π`
(`Definition 7`, `main.tex:805`). -/
def chainsProbLtOne [Fintype Q] (A : DRA Q (Set AP)) (φ : LTLFormula AP) (interp : AP → Set S)
    (pmin : ℝ) (π : FinTrace (Q × S)) : Set (FinMarkovChain (Q × S)) :=
  { M | IsProductChainInClass A interp pmin M ∧ condSatProb M φ interp π < 1 }

/-- Membership characterization for `chainsProbLtOne`. -/
theorem mem_chainsProbLtOne_iff [Fintype Q] {A : DRA Q (Set AP)} {φ : LTLFormula AP}
    {interp : AP → Set S} {pmin : ℝ} {π : FinTrace (Q × S)} {M : FinMarkovChain (Q × S)} :
    M ∈ chainsProbLtOne A φ interp pmin π ↔
      (∃ M_base : FinMarkovChain S, M_base.HasMinProb pmin ∧ M = M_base.product A interp) ∧
      condSatProb M φ interp π < 1 := Iff.rfl

/-- The confidence score `Γ(π) ∈ [1, ∞]` (`Definition 8`, `main.tex:813-824`). -/
noncomputable def confidenceScore [Fintype Q] (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) (pmin : ℝ) (π : FinTrace (Q × S)) : ℝ≥0∞ := by
  classical
  exact
    if A.IsUniversalState interp π.last.1 ∨ A.IsEmptyState interp π.last.1 then ⊤
    else if hclosed : π.IsClosed then
      ENNReal.ofReal ((inducedChain π hclosed).likelihood π) /
        ⨆ M ∈ chainsProbLtOne A φ interp pmin π, ENNReal.ofReal (M.likelihood π)
    else ⊤

/-- Core rescaling lemma for Theorem 4 (`main.tex:857-878`): if `M` has `HasMinProb pmin`,
`L(M | π) > 0`, `π` is closed, and `π.uniqueBSCC` is NOT a BSCC of `M`, then `pmin < 1` and
`L(M_π | π) ≥ (1 / (1 - pmin))^{m_π} · L(M | π)`. -/
private theorem likelihood_rescaling_of_not_bscc {π : FinTrace S} (hclosed : π.IsClosed)
    {M : FinMarkovChain S} {pmin : ℝ} (hpmin_pos : 0 < pmin) (hMp : M.HasMinProb pmin)
    (hpos : 0 < M.likelihood π) (hnotB : ¬ M.IsBSCC π.uniqueBSCC) :
    pmin < 1 ∧
      ((1 / (1 - pmin)) ^ (minBSCCLeaves π)) * M.likelihood π ≤
        (inducedChain π hclosed).likelihood π := by
  classical
  have hsub := M.states_subset_of_likelihood_pos hpos
  -- Step 1: Exhibit an escape edge `(rB, rBar)` leaving `B = π.uniqueBSCC` in `M`.
  have hex_escape : ∃ rB ∈ π.uniqueBSCC, ∃ rBar, rBar ∉ π.uniqueBSCC ∧ 0 < M.trans rB rBar := by
    by_contra hno
    push Not at hno
    apply hnotB
    rw [FinMarkovChain.isBSCC_iff, digraphIsBSCC_iff]
    have hB_closed : ∀ u ∈ π.uniqueBSCC, ∀ v, M.supportDigraph.Adj u v → v ∈ π.uniqueBSCC := by
      intro u hu v hadj
      rw [FinMarkovChain.supportDigraph_adj_iff] at hadj
      by_contra hv
      have hle := hno u hu v hv
      exact lt_irrefl 0 (lt_of_lt_of_le hadj hle)
    have hB_reach_closed : ∀ u ∈ π.uniqueBSCC, ∀ v,
        DigraphReaches M.supportDigraph u v → v ∈ π.uniqueBSCC := by
      intro u hu v hr
      exact digraphReaches_induction hu (fun _ hadj ih => hB_closed _ ih _ hadj) hr
    refine ⟨⟨?_, hB_closed⟩, fun r hr => hsub.1 (π.mem_states_of_mem_uniqueBSCC hr)⟩
    rw [digraphIsSCC_iff]
    refine ⟨⟨π.last, π.last_mem_uniqueBSCC⟩, ?_, ?_⟩
    · intro u hu v hv
      have h1 : DigraphReaches π.traceDigraph u v :=
        (digraphIsSCC_iff.mp (digraphIsBSCC_iff.mp π.lem_onebscc_unique.1.isBSCC).1).2.1 u hu v hv
      exact digraphReaches_mono hsub.2 h1
    · intro u hu v huv _
      exact hB_reach_closed u hu v huv
  obtain ⟨rB, hrB, rBar, hrBar_not, htr_esc⟩ := hex_escape
  have hrB_states : rB ∈ π.states := π.mem_states_of_mem_uniqueBSCC hrB
  have hrB_M : rB ∈ M.states := hsub.1 hrB_states
  have hrBar_M : rBar ∈ M.states := by
    by_contra hnot
    rw [M.trans_eq_zero_of_not_mem rB rBar (Or.inr hnot)] at htr_esc
    exact lt_irrefl 0 htr_esc
  -- Step 2: Show `M.trans rB rBar < 1` because `rB` also has an in-BSCC edge in `G_π`.
  obtain ⟨rIn, _, hadj_in⟩ := π.exists_adj_of_closed hclosed hrB_states
  have hrIn_B : rIn ∈ π.uniqueBSCC :=
    (digraphIsBSCC_iff.mp π.lem_onebscc_unique.1.isBSCC).2 rB hrB rIn hadj_in
  have hrIn_ne : rIn ≠ rBar := fun h => hrBar_not (h ▸ hrIn_B)
  have hrIn_M : rIn ∈ M.states := hsub.1 (π.mem_states_of_mem_uniqueBSCC hrIn_B)
  have htr_in : 0 < M.trans rB rIn := FinMarkovChain.supportDigraph_adj_iff.mp (hsub.2 hadj_in)
  have hpair_le : M.trans rB rBar + M.trans rB rIn ≤ 1 := by
    rw [← M.trans_sum_eq_one rB hrB_M]
    have hsub_pair : ({rBar, rIn} : Finset S) ⊆ M.states := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg hsub_pair
      (fun t _ _ => M.trans_nonneg rB t)
    rwa [Finset.sum_pair hrIn_ne.symm] at hsum_pair
  have htr_esc_lt : M.trans rB rBar < 1 := by linarith
  have hpmin_le_esc : pmin ≤ M.trans rB rBar :=
    (FinMarkovChain.hasMinProb_iff M pmin).mp hMp rB rBar htr_esc
  have hpmin_lt : pmin < 1 := lt_of_le_of_lt hpmin_le_esc htr_esc_lt
  -- Step 3: Define the rescaled chain `M'` removing `(rB, rBar)` (`eq:Pm'-def`).
  have hdenom_pos : 0 < 1 - M.trans rB rBar := sub_pos.mpr htr_esc_lt
  let M' : FinMarkovChain S :=
    { states := M.states
      trans := fun r r' =>
        if r = rB then
          if r' = rBar then 0 else M.trans r r' / (1 - M.trans rB rBar)
        else M.trans r r'
      init := M.init
      trans_nonneg := fun r r' => by
        split_ifs
        · exact le_refl 0
        · exact div_nonneg (M.trans_nonneg r r') (le_of_lt hdenom_pos)
        · exact M.trans_nonneg r r'
      trans_eq_zero_of_not_mem := fun r r' h => by
        split_ifs
        · rfl
        · rw [M.trans_eq_zero_of_not_mem r r' h, zero_div]
        · exact M.trans_eq_zero_of_not_mem r r' h
      trans_sum_eq_one := fun r hr => by
        split_ifs with hr_eq
        · rw [hr_eq]
          have hsum_erase : ∑ t ∈ M.states.erase rBar, M.trans rB t = 1 - M.trans rB rBar := by
            have h1 := Finset.add_sum_erase M.states (fun t => M.trans rB t) hrBar_M
            rw [M.trans_sum_eq_one rB hrB_M] at h1
            linarith
          calc ∑ t ∈ M.states, (if t = rBar then 0 else M.trans rB t / (1 - M.trans rB rBar))
              = (if rBar = rBar then 0 else M.trans rB rBar / (1 - M.trans rB rBar)) +
                ∑ t ∈ M.states.erase rBar,
                  (if t = rBar then 0 else M.trans rB t / (1 - M.trans rB rBar)) :=
                (Finset.add_sum_erase _ _ hrBar_M).symm
            _ = ∑ t ∈ M.states.erase rBar, M.trans rB t / (1 - M.trans rB rBar) := by
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun t ht => ?_
                simp [Finset.ne_of_mem_erase ht]
            _ = (∑ t ∈ M.states.erase rBar, M.trans rB t) / (1 - M.trans rB rBar) :=
                (Finset.sum_div _ _ _).symm
            _ = 1 := by rw [hsum_erase, div_self (ne_of_gt hdenom_pos)]
        · exact M.trans_sum_eq_one r hr
      init_nonneg := M.init_nonneg
      init_eq_zero_of_not_mem := M.init_eq_zero_of_not_mem
      init_sum_eq_one := M.init_sum_eq_one }
  -- Step 4: Express `M'.likelihood π` as `(1 / (1 - P(rB, rBar)))^{#_π(rB)} * M.likelihood π`.
  have hM'_lik : M'.likelihood π =
      ((1 / (1 - M.trans rB rBar)) ^ (π.leaveCount rB)) * M.likelihood π := by
    rw [M'.likelihood_eq, M.likelihood_eq]
    have hfactor : ∀ i : Fin π.len,
        M'.trans (π.seq i.castSucc) (π.seq i.succ) =
          (if π.seq i.castSucc = rB then 1 / (1 - M.trans rB rBar) else 1) *
            M.trans (π.seq i.castSucc) (π.seq i.succ) := by
      intro i
      change (if π.seq i.castSucc = rB then
        if π.seq i.succ = rBar then 0
        else M.trans (π.seq i.castSucc) (π.seq i.succ) / (1 - M.trans rB rBar)
        else M.trans (π.seq i.castSucc) (π.seq i.succ)) = _
      split_ifs with h1 h2
      · exfalso
        have hadj : π.traceDigraph.Adj rB rBar := FinTrace.traceDigraph_adj_iff.mpr ⟨i, h1, h2⟩
        exact hrBar_not ((digraphIsBSCC_iff.mp π.lem_onebscc_unique.1.isBSCC).2 rB hrB rBar hadj)
      · ring
      · ring
    have hprod_eq : ∏ i : Fin π.len, M'.trans (π.seq i.castSucc) (π.seq i.succ) =
        ((1 / (1 - M.trans rB rBar)) ^ (π.leaveCount rB)) *
          ∏ i : Fin π.len, M.trans (π.seq i.castSucc) (π.seq i.succ) := by
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        FinTrace.leaveCount_eq_card]
    change M.init π.first * ∏ i : Fin π.len, M'.trans (π.seq i.castSucc) (π.seq i.succ) = _
    rw [hprod_eq]
    ring
  -- Step 5: Chain the inequalities via `likelihood_le_inducedChain`.
  have h1_le_base : (1 : ℝ) ≤ 1 / (1 - pmin) := by
    rw [one_le_div (sub_pos.mpr hpmin_lt)]; linarith
  have hbase_le : 1 / (1 - pmin) ≤ 1 / (1 - M.trans rB rBar) :=
    one_div_le_one_div_of_le hdenom_pos (by linarith)
  have hpow_le : (1 / (1 - pmin)) ^ (minBSCCLeaves π) ≤
      (1 / (1 - M.trans rB rBar)) ^ (π.leaveCount rB) :=
    calc (1 / (1 - pmin)) ^ (minBSCCLeaves π)
        ≤ (1 / (1 - pmin)) ^ (π.leaveCount rB) :=
          pow_le_pow_right₀ h1_le_base (minBSCCLeaves_le hrB)
      _ ≤ (1 / (1 - M.trans rB rBar)) ^ (π.leaveCount rB) :=
          pow_le_pow_left₀ (by positivity) hbase_le _
  refine ⟨hpmin_lt, ?_⟩
  calc ((1 / (1 - pmin)) ^ (minBSCCLeaves π)) * M.likelihood π
      ≤ ((1 / (1 - M.trans rB rBar)) ^ (π.leaveCount rB)) * M.likelihood π :=
        mul_le_mul_of_nonneg_right hpow_le (le_of_lt hpos)
    _ = M'.likelihood π := hM'_lik.symm
    _ ≤ (inducedChain π hclosed).likelihood π := likelihood_le_inducedChain π hclosed M'

/-- **Theorem 4 (`thm:lwb`, generalized to any product-compatible chain `M`)**:
For every closed valid product trace `π` with `condSatProb M_π φ π = 1`, every `pmin ∈ (0, 1]`,
and every product-compatible finite-state Markov chain `M` with `M.HasMinProb pmin` and
`condSatProb M φ π < 1`, we have `γ(π) · L(M | π) ≤ L(M_π | π)` in `ℝ≥0∞`. -/
theorem thm_lwb_of_compatible [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    (hver : condSatProb (inducedChain π hclosed) φ interp π = 1)
    {pmin : ℝ} (hpmin_pos : 0 < pmin)
    {M : FinMarkovChain (Q × S)} (hMp : M.HasMinProb pmin)
    (hcompat : A.IsProductCompatible interp M) (hM0 : condSatProb M φ interp π < 1) :
    confidenceLowerBound pmin π * ENNReal.ofReal (M.likelihood π) ≤
      ENNReal.ofReal ((inducedChain π hclosed).likelihood π) := by
  classical
  by_cases h0 : M.likelihood π = 0
  · rw [h0, ENNReal.ofReal_zero, mul_zero]; exact bot_le
  · have hpos : 0 < M.likelihood π :=
      lt_of_le_of_ne (M.likelihood_nonneg π) (Ne.symm h0)
    have hgood : A.IsGoodSCC π.uniqueBSCC := by
      rw [thm_vermax_induced hlang hclosed hprod] at hver
      by_contra hbad
      simp [hbad] at hver
    have hnotB : ¬ M.IsBSCC π.uniqueBSCC := by
      intro hB
      have h1 := condSatProb_eq_ite_of_bscc hlang hcompat hprod hpos hB
      simp [hgood] at h1
      linarith
    obtain ⟨hpmin_lt, hreal⟩ := likelihood_rescaling_of_not_bscc hclosed hpmin_pos hMp hpos hnotB
    rw [confidenceLowerBound_eq_ofReal hpmin_lt,
      ← ENNReal.ofReal_mul (pow_nonneg (by have := sub_pos.mpr hpmin_lt; positivity) _)]
    exact ENNReal.ofReal_le_ofReal hreal

/-- **Theorem 4 (`thm:lwb`, `main.tex:845-852`, first part)**:
For every closed valid product trace `π` with `condSatProb M_π φ π = 1`, every `pmin ∈ (0, 1]`,
and every `M ∈ ℳ₀`, `γ(π) · L(M | π) ≤ L(M_π | π)`. -/
theorem thm_lwb [Fintype Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    (hver : condSatProb (inducedChain π hclosed) φ interp π = 1)
    {pmin : ℝ} (hpmin_pos : 0 < pmin)
    {M : FinMarkovChain (Q × S)} (hM0 : M ∈ chainsProbLtOne A φ interp pmin π) :
    confidenceLowerBound pmin π * ENNReal.ofReal (M.likelihood π) ≤
      ENNReal.ofReal ((inducedChain π hclosed).likelihood π) := by
  obtain ⟨⟨M_base, hbase_pmin, rfl⟩, hlt⟩ := hM0
  exact thm_lwb_of_compatible hlang hclosed hprod hver hpmin_pos
    ((M_base.product_hasMinProb_iff A interp pmin).mpr hbase_pmin)
    (A.isProductCompatible_product interp M_base) hlt

/-- **Theorem 4 (`thm:lwb`, real-valued form for `0 < pmin < 1`)**. -/
theorem thm_lwb_real [Fintype Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    (hver : condSatProb (inducedChain π hclosed) φ interp π = 1)
    {pmin : ℝ} (hpmin_pos : 0 < pmin) (hpmin_lt : pmin < 1)
    {M : FinMarkovChain (Q × S)} (hM0 : M ∈ chainsProbLtOne A φ interp pmin π) :
    ((1 / (1 - pmin)) ^ (minBSCCLeaves π)) * M.likelihood π ≤
      (inducedChain π hclosed).likelihood π := by
  have h := thm_lwb hlang hclosed hprod hver hpmin_pos hM0
  rw [confidenceLowerBound_eq_ofReal hpmin_lt,
    ← ENNReal.ofReal_mul (pow_nonneg (by have := sub_pos.mpr hpmin_lt; positivity) _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (FinMarkovChain.likelihood_nonneg _ _)).mp h

/-- **Theorem 4 (`thm:lwb`, second part: `Γ(π) ≥ γ(π)`)**: For every closed valid product trace
`π` with `condSatProb M_π φ π = 1` and every `pmin ∈ (0, 1]`,
`confidenceLowerBound pmin π ≤ confidenceScore A φ interp pmin π`. -/
theorem thm_lwb_confidenceScore [Fintype Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    (hver : condSatProb (inducedChain π hclosed) φ interp π = 1)
    {pmin : ℝ} (hpmin_pos : 0 < pmin) :
    confidenceLowerBound pmin π ≤ confidenceScore A φ interp pmin π := by
  classical
  by_cases htriv : A.IsUniversalState interp π.last.1 ∨ A.IsEmptyState interp π.last.1
  · simp [confidenceScore, htriv]
  · simp only [confidenceScore, htriv, ↓reduceIte, hclosed, ↓reduceDIte]
    set sup0 : ℝ≥0∞ :=
      ⨆ M ∈ chainsProbLtOne A φ interp pmin π, ENNReal.ofReal (M.likelihood π)
    by_cases hsup0 : sup0 = 0
    · rw [hsup0, ENNReal.div_zero]
      · exact le_top
      · exact ne_of_gt (ENNReal.ofReal_pos.mpr (inducedChain_likelihood_pos π hclosed))
    · have hsup_ne_top : sup0 ≠ ⊤ := by
        have hle1 : sup0 ≤ 1 := by
          refine iSup₂_le fun M _ => ?_
          exact ENNReal.ofReal_le_one.mpr (M.likelihood_le_one π)
        exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
      rw [ENNReal.le_div_iff_mul_le (Or.inl hsup0) (Or.inl hsup_ne_top)]
      calc confidenceLowerBound pmin π * sup0
          = ⨆ M ∈ chainsProbLtOne A φ interp pmin π,
              confidenceLowerBound pmin π * ENNReal.ofReal (M.likelihood π) := by
            simp only [sup0, ENNReal.mul_iSup]
        _ ≤ ENNReal.ofReal ((inducedChain π hclosed).likelihood π) :=
            iSup₂_le fun M hM0 => thm_lwb hlang hclosed hprod hver hpmin_pos hM0

/-- **Symmetric Theorem 4 (`verdict = false` case, `main.tex:791`)**: when
`condSatProb M_π φ π = 0`, every product-compatible chain `M` with `HasMinProb pmin` and
`0 < condSatProb M φ π` satisfies `γ(π) · L(M | π) ≤ L(M_π | π)`. -/
theorem thm_lwb_false [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    (hver : condSatProb (inducedChain π hclosed) φ interp π = 0)
    {pmin : ℝ} (hpmin_pos : 0 < pmin)
    {M : FinMarkovChain (Q × S)} (hMp : M.HasMinProb pmin)
    (hcompat : A.IsProductCompatible interp M) (hMpos : 0 < condSatProb M φ interp π) :
    confidenceLowerBound pmin π * ENNReal.ofReal (M.likelihood π) ≤
      ENNReal.ofReal ((inducedChain π hclosed).likelihood π) := by
  classical
  by_cases h0 : M.likelihood π = 0
  · rw [h0, ENNReal.ofReal_zero, mul_zero]; exact bot_le
  · have hpos : 0 < M.likelihood π :=
      lt_of_le_of_ne (M.likelihood_nonneg π) (Ne.symm h0)
    have hbad : ¬ A.IsGoodSCC π.uniqueBSCC := by
      rw [thm_vermax_induced hlang hclosed hprod] at hver
      intro hgood
      simp [hgood] at hver
    have hnotB : ¬ M.IsBSCC π.uniqueBSCC := by
      intro hB
      have h1 := condSatProb_eq_ite_of_bscc hlang hcompat hprod hpos hB
      simp [hbad] at h1
      linarith
    obtain ⟨hpmin_lt, hreal⟩ := likelihood_rescaling_of_not_bscc hclosed hpmin_pos hMp hpos hnotB
    rw [confidenceLowerBound_eq_ofReal hpmin_lt,
      ← ENNReal.ofReal_mul (pow_nonneg (by have := sub_pos.mpr hpmin_lt; positivity) _)]
    exact ENNReal.ofReal_le_ofReal hreal

end Theorem4

/-! ### Almost-Sure Unbounded Confidence Growth (Proposition 1, `prop:limit`) -/

section Proposition1

variable {S : Type*}

/-- Along any run `ρ` of `M` that takes positive transitions, eventually stays in a BSCC `B` of
`M`, and visits every state of `B` infinitely often, `minBSCCLeaves (prefixOf ρ i)` tends to
`∞` as `i → ∞`. -/
theorem tendsto_minBSCCLeaves_of_bscc_inf_visits {M : FinMarkovChain S} {ρ : ℕ → S}
    {B : Set S} (hpos : ∀ k, 0 < M.trans (ρ k) (ρ (k + 1))) (hB : M.IsBSCC B)
    (hstay : ∃ N, ∀ k ≥ N, ρ k ∈ B) (hinf : ∀ r ∈ B, {k | ρ k = r}.Infinite) :
    Tendsto (fun i => minBSCCLeaves (FinTrace.prefixOf ρ i)) atTop atTop := by
  classical
  obtain ⟨N, hN⟩ := hstay
  let Bfin : Finset S := M.states.filter fun r => r ∈ B
  have hBfin : ∀ r, r ∈ Bfin ↔ r ∈ B := fun r => by
    simp only [Bfin, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hr => ((FinMarkovChain.isBSCC_iff M B).mp hB).2 hr
  have hvisit_tendsto : ∀ r ∈ Bfin,
      Tendsto (fun i => (FinTrace.prefixOf ρ i).leaveCount r) atTop atTop := by
    intro r hr
    have hrB : r ∈ B := (hBfin r).mp hr
    rw [Filter.tendsto_atTop_atTop]
    intro K
    -- Inductively pick K distinct indices where ρ equals r.
    have hex : ∀ m : ℕ, ∃ T : ℕ, m ≤ (FinTrace.prefixOf ρ T).leaveCount r := by
      intro m
      induction m with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ m ih =>
        obtain ⟨T, hT⟩ := ih
        obtain ⟨t, ht_eq, ht_gt⟩ := (hinf r hrB).exists_gt T
        refine ⟨t + 1, ?_⟩
        rw [FinTrace.leaveCount_eq_card] at hT ⊢
        let S1 : Finset (Fin (t + 1)) :=
          Finset.univ.filter fun i : Fin (t + 1) =>
            (FinTrace.prefixOf ρ (t + 1)).seq i.castSucc = r
        let S0 : Finset (Fin T) :=
          Finset.univ.filter fun i : Fin T =>
            (FinTrace.prefixOf ρ T).seq i.castSucc = r
        let emb : Fin T ↪ Fin (t + 1) :=
          ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hsub : S0.map emb ⊆ S1.erase ⟨t, Nat.lt_succ_self t⟩ := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
          have hi_eq : ρ i.1 = r := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_erase]
          refine ⟨fun heq => by
              have hval : i.1 = t := congrArg Fin.val heq
              omega,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq⟩⟩
        have ht_mem : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) ∈ S1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_eq⟩
        have hcard1 : S0.card ≤ (S1.erase ⟨t, Nat.lt_succ_self t⟩).card := by
          rw [← Finset.card_map emb]
          exact Finset.card_le_card hsub
        have hcard2 := Finset.card_erase_add_one ht_mem
        change m ≤ S0.card at hT
        change m + 1 ≤ S1.card
        omega
    obtain ⟨T, hT⟩ := hex K
    refine ⟨T, fun i hi => le_trans hT ?_⟩
    rw [FinTrace.leaveCount_eq_card, FinTrace.leaveCount_eq_card]
    let emb : Fin T ↪ Fin i :=
      ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hi⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub : (Finset.univ.filter fun j : Fin T => (FinTrace.prefixOf ρ T).seq j.castSucc = r).map
        emb ⊆ Finset.univ.filter fun j : Fin i => (FinTrace.prefixOf ρ i).seq j.castSucc = r := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
      have hjeq : ρ j.1 = r := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq⟩
    calc (Finset.univ.filter fun j : Fin T => (FinTrace.prefixOf ρ T).seq j.castSucc = r).card
        = ((Finset.univ.filter fun j : Fin T => (FinTrace.prefixOf ρ T).seq j.castSucc = r).map
            emb).card := (Finset.card_map emb).symm
      _ ≤ (Finset.univ.filter fun j : Fin i => (FinTrace.prefixOf ρ i).seq j.castSucc = r).card :=
          Finset.card_le_card hsub
  rw [Filter.tendsto_atTop_atTop]
  intro K
  have hK_each : ∀ r ∈ Bfin, ∃ T : ℕ, ∀ i ≥ T, K ≤ (FinTrace.prefixOf ρ i).leaveCount r :=
    fun r hr => (Filter.tendsto_atTop_atTop.mp (hvisit_tendsto r hr)) K
  choose T_fn hT_fn using hK_each
  let T_max : ℕ := max N (Bfin.sup fun r => if hr : r ∈ Bfin then T_fn r hr else 0)
  refine ⟨T_max, fun i hi => ?_⟩
  rw [le_minBSCCLeaves_iff]
  intro r hr
  have hiN : N ≤ i := le_trans (le_max_left _ _) hi
  have hlastB : (FinTrace.prefixOf ρ i).last ∈ B := hN i hiN
  have hsub_graph : (FinTrace.prefixOf ρ i).traceDigraph ≤ M.supportDigraph := by
    intro u v hadj
    obtain ⟨j, h1, h2⟩ := FinTrace.traceDigraph_adj_iff.mp hadj
    rw [FinMarkovChain.supportDigraph_adj_iff, ← h1, ← h2]
    exact hpos j.1
  have hrB : r ∈ B :=
    mem_of_digraphIsBSCC_reaches ((FinMarkovChain.isBSCC_iff M B).mp hB).1 hlastB
      (digraphReaches_mono hsub_graph (FinTrace.mem_uniqueBSCC_iff.mp hr).1)
  have hr_fin : r ∈ Bfin := (hBfin r).mpr hrB
  have hle_T : T_fn r hr_fin ≤ T_max := by
    have h1 := Finset.le_sup (f := fun s => if hs : s ∈ Bfin then T_fn s hs else 0) hr_fin
    simp only [hr_fin, ↓reduceDIte] at h1
    exact le_trans h1 (le_max_right _ _)
  exact hT_fn r hr_fin i (le_trans hle_T hi)

/-- **Proposition 1 (`prop:limit`, `main.tex:911-921`)**: For every finite-state Markov chain `M`
and every `pmin ∈ (0, 1]`, the lower-bound confidence `γ(ρ^{≤ i})` converges to `∞` (in
particular `liminf_{i → ∞} γ(ρ^{≤ i}) = ∞`) with probability `1`. -/
theorem prop_limit (M : FinMarkovChain S) {pmin : ℝ} (hpmin_pos : 0 < pmin) (hpmin_le : pmin ≤ 1) :
    M.pathMeasure
      { ρ | Filter.liminf (fun i => confidenceLowerBound pmin (FinTrace.prefixOf ρ i)) atTop = ⊤ }
      = 1 := by
  set E : Set (ℕ → S) :=
    { ρ | Filter.liminf (fun i => confidenceLowerBound pmin (FinTrace.prefixOf ρ i)) atTop = ⊤ }
  have hae : ∀ᵐ ρ ∂M.pathMeasure, ρ ∈ E := by
    filter_upwards [M.ae_exists_bscc_inf_visits] with ρ ⟨_, _, hpos, B, hB, hstay, hinf⟩
    have hm : Tendsto (fun i => minBSCCLeaves (FinTrace.prefixOf ρ i)) atTop atTop :=
      tendsto_minBSCCLeaves_of_bscc_inf_visits hpos hB hstay hinf
    have htend : Tendsto (fun i => confidenceLowerBound pmin (FinTrace.prefixOf ρ i))
        atTop (nhds ⊤) :=
      tendsto_confidenceFactor_pow_top hpmin_pos hpmin_le hm
    exact htend.liminf_eq
  have hcompl : M.pathMeasure Eᶜ = 0 := ae_iff.mp hae
  have hle : M.pathMeasure E ≤ 1 := by
    calc M.pathMeasure E ≤ M.pathMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := M.pathMeasure_univ
  have hge : 1 ≤ M.pathMeasure E := by
    calc (1 : ℝ≥0∞) = M.pathMeasure Set.univ := M.pathMeasure_univ.symm
      _ = M.pathMeasure (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ M.pathMeasure E + M.pathMeasure Eᶜ := measure_union_le E Eᶜ
      _ = M.pathMeasure E := by rw [hcompl, add_zero]
  exact le_antisymm hle hge

end Proposition1

end Papers.arxiv_2508_07963
