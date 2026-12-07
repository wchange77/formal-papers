module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Gründler, Moritz Maibaum, Philipp
   Petersen, "Certified and accurate computation of function space norms of deep neural
   networks", arXiv:2603.06431v2, https://arxiv.org/abs/2603.06431. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.BoxEnclosure
public import Papers.arxiv_2603_06431.AdaptiveQuadrature
public import Papers.arxiv_2603_06431.BoxPartitionAndQuadrature
public import Papers.arxiv_2603_06431.SobolevAndBoxes

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dörfler Marking and Hölder Refinement Strategies

Formalizes the Section 4 (`Results`) marking and refinement strategies of
Gründler–Maibaum–Petersen (`arXiv:2603.06431` v2):
1. Algorithm 4 (`dorflerMark`, `alg: dörfler strategy`) with subset and bulk-marking guarantees
   (`dorflerMark_subset`, `dorflerMark_bulk`).
2. Tensor-product coordinate grid partitions (`gridSubbox`, `gridPartition`) and Algorithm 5
   (`holderRefine`, `alg: hölder strategy`) with local error reduction
   (`holderRefine_local_reduction`).
3. Theorem `thm: main conv` (`mainAlgorithmInstance`, `certifiable_and_converging_of_holder`,
   `adaQuad_error_and_convergence_of_holder`).
4. Remark `rem:HalfRefinement` (`halfRefine`, `holderUpperErr`, `eta_le_holderUpperErr`,
   `sum_halfRefine_holderUpperErr_le`), together with counterexamples showing `halfRefine` fails
   local error reduction (`halfRefine_not_localErrorReduction` and
   `halfRefine_not_localErrorReduction_forall_rho`).
-/

public section

namespace Papers.arxiv_2603_06431

open MeasureTheory Set Filter
open scoped Topology

/-! ### Algorithm 4: Dörfler Marking Strategy -/

private lemma dorflerStep_card_lt {d : ℕ}
    {P_set M : Finset (Fin d → NonemptyInterval ℝ)}
    {err : (Fin d → NonemptyInterval ℝ) → ℝ} (hrem : (P_set \ M).Nonempty) :
    let rem := P_set \ M
    let η_max := rem.sup' hrem err
    let step := rem.filter fun K ↦ err K = η_max
    (P_set \ (M ∪ step)).card < (P_set \ M).card := by
  intro rem η_max step
  obtain ⟨K₀, hK₀rem, hK₀eq⟩ := Finset.exists_mem_eq_sup' hrem err
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset
    (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left)]
  refine ⟨K₀, hK₀rem, ?_⟩
  rw [Finset.mem_sdiff, Finset.mem_union]
  rintro ⟨_, hnot⟩
  apply hnot
  right
  exact Finset.mem_filter.mpr ⟨hK₀rem, hK₀eq.symm⟩

/-- Recursive greedy loop implementing Algorithm 4 (`alg: dörfler strategy`) starting from an
already-marked subset `M`. -/
noncomputable def dorflerLoop {d : ℕ}
    (P_set : Finset (Fin d → NonemptyInterval ℝ))
    (err : (Fin d → NonemptyInterval ℝ) → ℝ) (θ : ℝ)
    (M : Finset (Fin d → NonemptyInterval ℝ)) : Finset (Fin d → NonemptyInterval ℝ) :=
  if hrem : (P_set \ M).Nonempty ∧ ∑ K ∈ M, err K < θ * ∑ K ∈ P_set, err K then
    let rem := P_set \ M
    let η_max := rem.sup' hrem.1 err
    let step := rem.filter fun K ↦ err K = η_max
    dorflerLoop P_set err θ (M ∪ step)
  else M
termination_by (P_set \ M).card
decreasing_by
  exact dorflerStep_card_lt hrem.1

/-- **Algorithm 4 (`alg: dörfler strategy`)**: greedily marks unmarked boxes with maximum local
error until the marked sum reaches at least `θ` times the total error. -/
@[expose] noncomputable def dorflerMark {d : ℕ} (θ : ℝ) : MarkingRule d :=
  fun P_set err ↦ dorflerLoop P_set err θ ∅

lemma dorflerMark_apply {d : ℕ} (θ : ℝ)
    (P_set : Finset (Fin d → NonemptyInterval ℝ))
    (err : (Fin d → NonemptyInterval ℝ) → ℝ) :
    dorflerMark θ P_set err = dorflerLoop P_set err θ ∅ := rfl

private lemma dorflerLoop_subset {d : ℕ}
    (P_set : Finset (Fin d → NonemptyInterval ℝ))
    (err : (Fin d → NonemptyInterval ℝ) → ℝ) (θ : ℝ) :
    ∀ M ⊆ P_set, dorflerLoop P_set err θ M ⊆ P_set := by
  intro M
  induction hcard : (P_set \ M).card using Nat.strong_induction_on generalizing M with
  | ind k ih =>
    intro hM
    rw [dorflerLoop]
    split_ifs with hrem
    · let rem := P_set \ M
      let η_max := rem.sup' hrem.1 err
      let step := rem.filter fun K ↦ err K = η_max
      have hstep : step ⊆ P_set := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hsub : M ∪ step ⊆ P_set := Finset.union_subset hM hstep
      have hlt : (P_set \ (M ∪ step)).card < k := hcard ▸ dorflerStep_card_lt hrem.1
      exact ih _ hlt (M ∪ step) rfl hsub
    · exact hM

theorem dorflerMark_subset {d : ℕ} (θ : ℝ)
    (P_set : Finset (Fin d → NonemptyInterval ℝ))
    (err : (Fin d → NonemptyInterval ℝ) → ℝ) :
    dorflerMark θ P_set err ⊆ P_set :=
  dorflerLoop_subset P_set err θ ∅ (Finset.empty_subset _)

private lemma dorflerLoop_bulk {d : ℕ} {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {P_set : Finset (Fin d → NonemptyInterval ℝ)}
    {err : (Fin d → NonemptyInterval ℝ) → ℝ} (herr : ∀ K ∈ P_set, 0 ≤ err K) :
    ∀ M ⊆ P_set, θ * (∑ K ∈ P_set, err K) ≤ ∑ K ∈ dorflerLoop P_set err θ M, err K := by
  intro M
  induction hcard : (P_set \ M).card using Nat.strong_induction_on generalizing M with
  | ind k ih =>
    intro hM
    rw [dorflerLoop]
    split_ifs with hrem
    · let rem := P_set \ M
      let η_max := rem.sup' hrem.1 err
      let step := rem.filter fun K ↦ err K = η_max
      have hstep : step ⊆ P_set := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hsub : M ∪ step ⊆ P_set := Finset.union_subset hM hstep
      have hlt : (P_set \ (M ∪ step)).card < k := hcard ▸ dorflerStep_card_lt hrem.1
      exact ih _ hlt (M ∪ step) rfl hsub
    · rw [not_and_or, not_lt] at hrem
      rcases hrem with hrem_empty | hge
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem_empty
        have hEq : M = P_set := Finset.Subset.antisymm hM hrem_empty
        rw [hEq]
        have hsum_nn : 0 ≤ ∑ K ∈ P_set, err K := Finset.sum_nonneg herr
        nlinarith [hθ.2]
      · exact hge

theorem dorflerMark_bulk {d : ℕ} {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {P_set : Finset (Fin d → NonemptyInterval ℝ)}
    {err : (Fin d → NonemptyInterval ℝ) → ℝ} (herr : ∀ K ∈ P_set, 0 ≤ err K) :
    θ * (∑ K ∈ P_set, err K) ≤ ∑ K ∈ dorflerMark θ P_set err, err K :=
  dorflerLoop_bulk hθ herr ∅ (Finset.empty_subset _)

/-! ### Coordinate Grid Partitions and Algorithm 5 (Hölder Refinement) -/

/-- The `j`-th coordinate subbox of `K` obtained by partitioning axis `i` into `m i ≥ 1` equal
subintervals. -/
@[expose] noncomputable def gridSubbox {d : ℕ} (K : Fin d → NonemptyInterval ℝ) (m : Fin d → ℕ)
    (hm : ∀ i, 0 < m i) (j : (i : Fin d) → Fin (m i)) : Fin d → NonemptyInterval ℝ :=
  fun i ↦
    ⟨((K i).fst + ((j i : ℕ) : ℝ) * (K i).length / (m i : ℝ),
      (K i).fst + (((j i : ℕ) : ℝ) + 1) * (K i).length / (m i : ℝ)), by
      have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr (hm i)
      refine add_le_add le_rfl ?_
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (K i).length_nonneg⟩

@[simp]
lemma gridSubbox_fst {d : ℕ} (K : Fin d → NonemptyInterval ℝ) (m : Fin d → ℕ)
    (hm : ∀ i, 0 < m i) (j : (i : Fin d) → Fin (m i)) (i : Fin d) :
    (gridSubbox K m hm j i).fst =
      (K i).fst + ((j i : ℕ) : ℝ) * (K i).length / (m i : ℝ) := rfl

@[simp]
lemma gridSubbox_snd {d : ℕ} (K : Fin d → NonemptyInterval ℝ) (m : Fin d → ℕ)
    (hm : ∀ i, 0 < m i) (j : (i : Fin d) → Fin (m i)) (i : Fin d) :
    (gridSubbox K m hm j i).snd =
      (K i).fst + (((j i : ℕ) : ℝ) + 1) * (K i).length / (m i : ℝ) := rfl

@[simp]
lemma gridSubbox_length {d : ℕ} (K : Fin d → NonemptyInterval ℝ) (m : Fin d → ℕ)
    (hm : ∀ i, 0 < m i) (j : (i : Fin d) → Fin (m i)) (i : Fin d) :
    (gridSubbox K m hm j i).length = (K i).length / (m i : ℝ) := by
  change (gridSubbox K m hm j i).snd - (gridSubbox K m hm j i).fst = (K i).length / (m i : ℝ)
  rw [gridSubbox_snd, gridSubbox_fst]
  ring

private lemma gridSubbox_le {d : ℕ} (K : Fin d → NonemptyInterval ℝ) (m : Fin d → ℕ)
    (hm : ∀ i, 0 < m i) (j : (i : Fin d) → Fin (m i)) :
    gridSubbox K m hm j ≤ K := by
  intro i
  have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr (hm i)
  have hlen : 0 ≤ (K i).length := (K i).length_nonneg
  have hj1 : ((j i : ℕ) : ℝ) + 1 ≤ m i := by exact_mod_cast (j i).isLt
  constructor
  · rw [gridSubbox_fst]
    linarith [show 0 ≤ ((j i : ℕ) : ℝ) * (K i).length / (m i : ℝ) by positivity]
  · rw [gridSubbox_snd]
    have hmul : (((j i : ℕ) : ℝ) + 1) * (K i).length / (m i : ℝ) ≤ (K i).length := by
      rw [div_le_iff₀ hm_pos]
      calc (((j i : ℕ) : ℝ) + 1) * (K i).length
          ≤ (m i : ℝ) * (K i).length := mul_le_mul_of_nonneg_right hj1 hlen
        _ = (K i).length * (m i : ℝ) := mul_comm _ _
    have hlen_eq : (K i).length = (K i).snd - (K i).fst := rfl
    linarith

private lemma exists_grid_idx_mem (I : NonemptyInterval ℝ) {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : x ∈ I) :
    ∃ j : Fin m,
      I.fst + ((j : ℕ) : ℝ) * I.length / (m : ℝ) ≤ x ∧
        x ≤ I.fst + (((j : ℕ) : ℝ) + 1) * I.length / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlen_eq : I.length = I.snd - I.fst := rfl
  rcases eq_or_lt_of_le I.length_nonneg with h0 | hpos
  · refine ⟨⟨0, hm⟩, ?_, ?_⟩
    · rw [← h0, mul_zero, zero_div, add_zero]; exact hx.1
    · rw [← h0, mul_zero, zero_div, add_zero]; linarith [hx.2, hlen_eq, h0]
  · by_cases htop : x = I.snd
    · refine ⟨⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, ?_, ?_⟩
      · have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have hmul : ((m - 1 : ℕ) : ℝ) * I.length / (m : ℝ) ≤ I.length := by
          rw [div_le_iff₀ hm_pos]
          calc ((m - 1 : ℕ) : ℝ) * I.length ≤ (m : ℝ) * I.length :=
              mul_le_mul_of_nonneg_right hle hpos.le
            _ = I.length * (m : ℝ) := mul_comm _ _
        linarith
      · have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
          have hm1 : 1 ≤ m := hm
          rw [Nat.cast_sub hm1, Nat.cast_one]
          ring
        rw [hcast, mul_div_cancel_left₀ _ hm_pos.ne', hlen_eq, htop]
        ring_nf
        exact le_rfl
    · have hlt_snd : x < I.snd := lt_of_le_of_ne hx.2 htop
      set t : ℝ := (x - I.fst) / I.length * (m : ℝ)
      have ht0 : 0 ≤ t := by
        have : 0 ≤ x - I.fst := sub_nonneg.mpr hx.1
        positivity
      have htm : t < (m : ℝ) := by
        dsimp [t]
        have hdiv : (x - I.fst) / I.length < 1 := by
          rw [div_lt_one hpos, hlen_eq]
          linarith
        calc (x - I.fst) / I.length * (m : ℝ) < 1 * (m : ℝ) :=
            mul_lt_mul_of_pos_right hdiv hm_pos
          _ = (m : ℝ) := one_mul _
      have hx_eq : I.fst + t * I.length / (m : ℝ) = x := by
        dsimp [t]
        field_simp [hpos.ne', hm_pos.ne']
        ring
      have hfl_lt : ⌊t⌋₊ < m := (Nat.floor_lt ht0).mpr htm
      refine ⟨⟨⌊t⌋₊, hfl_lt⟩, ?_, ?_⟩
      · calc I.fst + ((⌊t⌋₊ : ℕ) : ℝ) * I.length / (m : ℝ)
            ≤ I.fst + t * I.length / (m : ℝ) := by
              refine add_le_add le_rfl (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (Nat.floor_le ht0) hpos.le) hm_pos.le)
          _ = x := hx_eq
      · calc x = I.fst + t * I.length / (m : ℝ) := hx_eq.symm
          _ ≤ I.fst + (((⌊t⌋₊ : ℕ) : ℝ) + 1) * I.length / (m : ℝ) := by
              refine add_le_add le_rfl (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one t).le hpos.le) hm_pos.le)

private lemma gridSubbox_snd_le_fst {d : ℕ} (K : Fin d → NonemptyInterval ℝ)
    (m : Fin d → ℕ) (hm : ∀ i, 0 < m i) {a b : (i : Fin d) → Fin (m i)} {i : Fin d}
    (hlt : (a i : ℕ) < (b i : ℕ)) :
    (gridSubbox K m hm a i).snd ≤ (gridSubbox K m hm b i).fst := by
  rw [gridSubbox_snd, gridSubbox_fst]
  have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr (hm i)
  have hle : (((a i : ℕ) : ℝ) + 1) ≤ ((b i : ℕ) : ℝ) := by exact_mod_cast hlt
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (K i).length_nonneg) hm_pos.le)

private lemma gridSubbox_aeDisjoint_of_ne {d : ℕ} (K : Fin d → NonemptyInterval ℝ)
    (m : Fin d → ℕ) (hm : ∀ i, 0 < m i) {j₁ j₂ : (i : Fin d) → Fin (m i)}
    (hne : gridSubbox K m hm j₁ ≠ gridSubbox K m hm j₂) :
    AEDisjoint volume (NonemptyInterval.boxSet (gridSubbox K m hm j₁))
      (NonemptyInterval.boxSet (gridSubbox K m hm j₂)) := by
  have hcoord : ∃ i : Fin d, gridSubbox K m hm j₁ i ≠ gridSubbox K m hm j₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hcoord
  have hjne : j₁ i ≠ j₂ i := fun heq ↦ hi (by ext <;> simp [heq])
  have hsub_hyperplane : ∃ c : ℝ,
      NonemptyInterval.boxSet (gridSubbox K m hm j₁) ∩
          NonemptyInterval.boxSet (gridSubbox K m hm j₂) ⊆
        (Set.univ : Set (Fin d)).pi fun k ↦ if k = i then {c} else (K k : Set ℝ) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hlt
    · refine ⟨(gridSubbox K m hm j₂ i).fst, fun x ⟨hx1, hx2⟩ k _ ↦ ?_⟩
      by_cases hk : k = i
      · subst hk
        simp only [↓reduceIte, Set.mem_singleton_iff]
        exact le_antisymm (le_trans (hx1 k).2 (gridSubbox_snd_le_fst K m hm hlt)) (hx2 k).1
      · simp only [hk, ↓reduceIte]
        exact NonemptyInterval.coe_subset_coe.mpr (gridSubbox_le K m hm j₁ k) (hx1 k)
    · refine ⟨(gridSubbox K m hm j₁ i).fst, fun x ⟨hx1, hx2⟩ k _ ↦ ?_⟩
      by_cases hk : k = i
      · subst hk
        simp only [↓reduceIte, Set.mem_singleton_iff]
        exact le_antisymm (le_trans (hx2 k).2 (gridSubbox_snd_le_fst K m hm hlt)) (hx1 k).1
      · simp only [hk, ↓reduceIte]
        exact NonemptyInterval.coe_subset_coe.mpr (gridSubbox_le K m hm j₁ k) (hx1 k)
  obtain ⟨c, hc⟩ := hsub_hyperplane
  refine measure_mono_null hc ?_
  rw [MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- Tensor-product grid partition of box `K` into `∏ i, m i` uniform subboxes along each axis. -/
@[expose] noncomputable def gridPartition {d : ℕ} (K : Fin d → NonemptyInterval ℝ)
    (m : Fin d → ℕ) (hm : ∀ i, 0 < m i) : BoxPartition K where
  boxes := Finset.univ.image (gridSubbox K m hm)
  le_domain B hB := by
    rw [Finset.mem_image] at hB
    rcases hB with ⟨j, _, rfl⟩
    exact gridSubbox_le K m hm j
  cover := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [Set.mem_iUnion₂] at hx
      rcases hx with ⟨B, hB, hxB⟩
      rw [Finset.mem_image] at hB
      rcases hB with ⟨j, _, rfl⟩
      exact NonemptyInterval.boxSet_mono (gridSubbox_le K m hm j) hxB
    · intro x hx
      choose j hj using fun i : Fin d ↦ exists_grid_idx_mem (K i) (hm i) (hx i)
      refine Set.mem_iUnion₂.mpr ⟨gridSubbox K m hm j,
        Finset.mem_image_of_mem _ (Finset.mem_univ j), fun i ↦ ?_⟩
      change (gridSubbox K m hm j i).fst ≤ x i ∧ x i ≤ (gridSubbox K m hm j i).snd
      rw [gridSubbox_fst, gridSubbox_snd]
      exact hj i
  pairwise_aeDisjoint := by
    intro B₁ hB1 B₂ hB2 hne
    rw [Finset.mem_coe, Finset.mem_image] at hB1 hB2
    rcases hB1 with ⟨j₁, _, rfl⟩
    rcases hB2 with ⟨j₂, _, rfl⟩
    exact gridSubbox_aeDisjoint_of_ne K m hm hne

@[simp]
lemma gridPartition_boxes {d : ℕ} (K : Fin d → NonemptyInterval ℝ) (m : Fin d → ℕ)
    (hm : ∀ i, 0 < m i) :
    (gridPartition K m hm).boxes = Finset.univ.image (gridSubbox K m hm) := rfl

/-- Number of axis subdivisions `m_i = ⌈l_i (C * vol(K) / (ρ * η_K))^(1/γ)⌉₊`, guarded to `1`
on degenerate inputs (`η_K ≤ 0`, `ρ ≤ 0`, or `C ≤ 0`). -/
@[expose] noncomputable def holderAxisSubdivs (l η_K C vol ρ γ : ℝ) : ℕ :=
  if η_K ≤ 0 ∨ ρ ≤ 0 ∨ C ≤ 0 then 1
  else max 1 ⌈l * (C * vol / (ρ * η_K)) ^ (1 / γ)⌉₊

lemma holderAxisSubdivs_def (l η_K C vol ρ γ : ℝ) :
    holderAxisSubdivs l η_K C vol ρ γ =
      if η_K ≤ 0 ∨ ρ ≤ 0 ∨ C ≤ 0 then 1
      else max 1 ⌈l * (C * vol / (ρ * η_K)) ^ (1 / γ)⌉₊ := rfl

lemma holderAxisSubdivs_pos (l η_K C vol ρ γ : ℝ) :
    0 < holderAxisSubdivs l η_K C vol ρ γ := by
  rw [holderAxisSubdivs_def]
  split_ifs
  · exact Nat.one_pos
  · exact lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

/-- **Algorithm 5 (`alg: hölder strategy`)**: Hölder-adaptive tensor-product box refinement rule
choosing `holderAxisSubdivs (K i).length ((F K).length * boxVolume K) C (boxVolume K) ρ γ`
subdivisions along each axis `i`. -/
@[expose] noncomputable def holderRefine {d : ℕ}
    (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) (C γ ρ : ℝ) :
    RefinementRule d :=
  fun K ↦
    gridPartition K
      (fun i ↦ holderAxisSubdivs (K i).length ((F K).length * boxVolume K) C (boxVolume K) ρ γ)
      (fun _ ↦ holderAxisSubdivs_pos _ _ _ _ _ _)

lemma holderRefine_def {d : ℕ} (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C γ ρ : ℝ) :
    holderRefine F C γ ρ = fun K ↦
      gridPartition K
        (fun i ↦ holderAxisSubdivs (K i).length ((F K).length * boxVolume K) C (boxVolume K) ρ γ)
        (fun _ ↦ holderAxisSubdivs_pos _ _ _ _ _ _) := rfl

@[simp]
lemma holderRefine_apply {d : ℕ} (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C γ ρ : ℝ) (K : Fin d → NonemptyInterval ℝ) :
    holderRefine F C γ ρ K =
      gridPartition K
        (fun i ↦ holderAxisSubdivs (K i).length ((F K).length * boxVolume K) C (boxVolume K) ρ γ)
        (fun _ ↦ holderAxisSubdivs_pos _ _ _ _ _ _) := rfl

/-- Local error reduction (`eq: local error reduction`) for Algorithm 5 `holderRefine` on every
subbox `K ≤ Ω`, including degenerate boxes where `boxVolume K = 0` or `(F K).length = 0`. -/
theorem holderRefine_local_reduction {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C γ ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 1) (hmono : NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω F)
    (hholder : NonemptyInterval.IsBoxHolder₁ Ω F C γ)
    {K : Fin d → NonemptyInterval ℝ} (hK : K ≤ Ω) :
    ∑ K' ∈ (holderRefine F C γ ρ K).boxes, (F K').length * boxVolume K' ≤
      ρ * ((F K).length * boxVolume K) := by
  rw [NonemptyInterval.isBoxHolder₁_iff] at hholder
  rw [NonemptyInterval.isBoxInclusionMonotonicOn₁_iff] at hmono
  rcases hholder with ⟨hC, ⟨hγ0, _⟩, hF_bound⟩
  set P_K := holderRefine F C γ ρ K
  set η_K := (F K).length * boxVolume K
  have hη_nn : 0 ≤ η_K := mul_nonneg (F K).length_nonneg (boxVolume_nonneg K)
  rcases eq_or_lt_of_le hη_nn with hη0 | hη_pos
  · have hsum_le : ∑ K' ∈ P_K.boxes, (F K').length * boxVolume K' ≤
        ∑ K' ∈ P_K.boxes, (F K).length * boxVolume K' := by
      refine Finset.sum_le_sum fun K' hK' ↦ ?_
      have hK'K : K' ≤ K := P_K.le_domain K' hK'
      have hK'Ω : K' ≤ Ω := le_trans hK'K hK
      have hlen : (F K').length ≤ (F K).length :=
        NonemptyInterval.length_mono (hmono K' K hK'Ω hK hK'K)
      exact mul_le_mul_of_nonneg_right hlen (boxVolume_nonneg K')
    calc ∑ K' ∈ P_K.boxes, (F K').length * boxVolume K'
        ≤ ∑ K' ∈ P_K.boxes, (F K).length * boxVolume K' := hsum_le
      _ = (F K).length * ∑ K' ∈ P_K.boxes, boxVolume K' := (Finset.mul_sum _ _ _).symm
      _ = (F K).length * boxVolume K := by rw [sum_boxVolume_eq P_K]
      _ = 0 := hη0.symm
      _ = ρ * η_K := by rw [← hη0, mul_zero]
  · have hlen_pos : 0 < (F K).length :=
      pos_of_mul_pos_left hη_pos (boxVolume_nonneg K)
    have hvol_pos : 0 < boxVolume K :=
      pos_of_mul_pos_right hη_pos (F K).length_nonneg
    have hρ0 : 0 < ρ := hρ.1
    set m : Fin d → ℕ :=
      fun i ↦ holderAxisSubdivs (K i).length η_K C (boxVolume K) ρ γ
    have hm : ∀ i, 0 < m i := fun _ ↦ holderAxisSubdivs_pos _ _ _ _ _ _
    set baseB : ℝ := C * boxVolume K / (ρ * η_K)
    set baseA : ℝ := ρ * η_K / (C * boxVolume K)
    have hbaseB_pos : 0 < baseB := by positivity
    have hbaseA_pos : 0 < baseA := by positivity
    set B : ℝ := baseB ^ (1 / γ)
    set A : ℝ := baseA ^ (1 / γ)
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hbaseB_pos _
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hbaseA_pos _
    have hAB : A = B⁻¹ := by
      have hbase_inv : baseA = baseB⁻¹ := by
        dsimp [baseA, baseB]
        rw [inv_div]
      dsimp [A, B]
      rw [hbase_inv, Real.inv_rpow hbaseB_pos.le]
    have hm_ge : ∀ i : Fin d, (K i).length * B ≤ (m i : ℝ) := by
      intro i
      have hnot : ¬ (η_K ≤ 0 ∨ ρ ≤ 0 ∨ C ≤ 0) := by
        push Not
        exact ⟨hη_pos, hρ0, hC⟩
      have hm_eq : m i = max 1 ⌈(K i).length * B⌉₊ := by
        dsimp [m]
        rw [holderAxisSubdivs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      rw [hm_eq]
      have hceil : (K i).length * B ≤ (⌈(K i).length * B⌉₊ : ℝ) := Nat.le_ceil _
      exact hceil.trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hbox_le : ∀ K' ∈ P_K.boxes, (F K').length ≤ ρ * η_K / boxVolume K := by
      intro K' hK'
      have hK'grid : K' ∈ (gridPartition K m hm).boxes := hK'
      rw [gridPartition_boxes, Finset.mem_image] at hK'grid
      rcases hK'grid with ⟨j, _, rfl⟩
      have hw_le : NonemptyInterval.boxWidth (gridSubbox K m hm j) ≤ A := by
        refine (NonemptyInterval.boxWidth_le_iff hA_pos.le).mpr fun i ↦ ?_
        rw [gridSubbox_length]
        have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr (hm i)
        have h1 : (K i).length ≤ (m i : ℝ) * A := by
          calc (K i).length = ((K i).length * B) * B⁻¹ := by
                field_simp [hB_pos.ne']
            _ ≤ (m i : ℝ) * B⁻¹ := mul_le_mul_of_nonneg_right (hm_ge i) (inv_nonneg.mpr hB_pos.le)
            _ = (m i : ℝ) * A := by rw [hAB]
        exact (div_le_iff₀ hm_pos).mpr (by linarith [h1])
      have hK'Ω : gridSubbox K m hm j ≤ Ω :=
        le_trans (gridSubbox_le K m hm j) hK
      have hF_le : (F (gridSubbox K m hm j)).length ≤
          C * (NonemptyInterval.boxWidth (gridSubbox K m hm j)) ^ γ := hF_bound _ hK'Ω
      have hrpow_le : (NonemptyInterval.boxWidth (gridSubbox K m hm j)) ^ γ ≤ A ^ γ :=
        Real.rpow_le_rpow (NonemptyInterval.boxWidth_nonneg _) hw_le hγ0.le
      have hA_pow : A ^ γ = baseA := by
        dsimp [A]
        rw [← Real.rpow_mul hbaseA_pos.le, one_div_mul_cancel hγ0.ne', Real.rpow_one]
      have hCbase : C * baseA = ρ * η_K / boxVolume K := by
        dsimp [baseA]
        field_simp [hC.ne', hvol_pos.ne']
      calc (F (gridSubbox K m hm j)).length
          ≤ C * (NonemptyInterval.boxWidth (gridSubbox K m hm j)) ^ γ := hF_le
        _ ≤ C * A ^ γ := mul_le_mul_of_nonneg_left hrpow_le hC.le
        _ = C * baseA := by rw [hA_pow]
        _ = ρ * η_K / boxVolume K := hCbase
    calc ∑ K' ∈ P_K.boxes, (F K').length * boxVolume K'
        ≤ ∑ K' ∈ P_K.boxes, (ρ * η_K / boxVolume K) * boxVolume K' :=
          Finset.sum_le_sum fun K' hK' ↦
            mul_le_mul_of_nonneg_right (hbox_le K' hK') (boxVolume_nonneg K')
      _ = (ρ * η_K / boxVolume K) * ∑ K' ∈ P_K.boxes, boxVolume K' :=
          (Finset.mul_sum _ _ _).symm
      _ = (ρ * η_K / boxVolume K) * boxVolume K := by rw [sum_boxVolume_eq P_K]
      _ = ρ * η_K := div_mul_cancel₀ _ hvol_pos.ne'

/-! ### Theorem `thm: main conv` -/

/-- The combined algorithm instance `A_{θ, ρ} = (ℐ, Dörfler_θ, Hölder_ρ)` of Theorem
`thm: main conv`. -/
@[expose] noncomputable def mainAlgorithmInstance (d : ℕ) (Ω : Fin d → NonemptyInterval ℝ)
    (I : QuadratureRule d Ω) (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C γ θ ρ : ℝ) : AlgorithmInstance Ω where
  quadRule := I
  mark := dorflerMark θ
  refine := holderRefine F C γ ρ

@[simp]
lemma mainAlgorithmInstance_quadRule (d : ℕ) (Ω : Fin d → NonemptyInterval ℝ)
    (I : QuadratureRule d Ω) (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C γ θ ρ : ℝ) :
    (mainAlgorithmInstance d Ω I F C γ θ ρ).quadRule = I := rfl

@[simp]
lemma mainAlgorithmInstance_mark (d : ℕ) (Ω : Fin d → NonemptyInterval ℝ)
    (I : QuadratureRule d Ω) (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C γ θ ρ : ℝ) :
    (mainAlgorithmInstance d Ω I F C γ θ ρ).mark = dorflerMark θ := rfl

@[simp]
lemma mainAlgorithmInstance_refine (d : ℕ) (Ω : Fin d → NonemptyInterval ℝ)
    (I : QuadratureRule d Ω) (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C γ θ ρ : ℝ) :
    (mainAlgorithmInstance d Ω I F C γ θ ρ).refine = holderRefine F C γ ρ := rfl

/-- **Theorem `thm: main conv`**: for any continuous integrand with a Hölder-continuous interval
enclosure `P.enclosure`, a positive-weight constant-exact quadrature rule `I`, and parameters
`θ, ρ ∈ (0, 1)`, the pair `(P, mainAlgorithmInstance d Ω I P.enclosure C γ θ ρ)` is certifiable
and converging. -/
theorem certifiable_and_converging_of_holder {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {P : ProblemInstance Ω} {I : QuadratureRule d Ω}
    (hI : I.IsPositiveWeightExactConst)
    (hf : ContinuousOn P.integrand (NonemptyInterval.boxSet Ω))
    {C γ θ ρ : ℝ} (hholder : NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C γ)
    (hθ : θ ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) :
    let A := mainAlgorithmInstance d Ω I P.enclosure C γ θ ρ
    IsCertifiablePair P A ∧ IsConvergingPair P A θ ρ := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine (isCertifiablePair_iff P _).mpr ⟨hf, fun K hK ↦ ?_⟩
    exact (I.eval_mem_enclosure_mul_vol hI P.isEnclosure hK).2.2
  · refine (isConvergingPair_iff P _ θ ρ).mpr ⟨hθ, hρ, ?_, ?_⟩
    · intro P_part err herr
      exact ⟨dorflerMark_subset θ P_part.boxes err, dorflerMark_bulk hθ herr⟩
    · intro K hK
      have hmono : NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω P.enclosure :=
        ((NonemptyInterval.isBoxIntervalEnclosure₁_iff Ω P.integrand P.enclosure).mp
          P.isEnclosure).1
      exact holderRefine_local_reduction hρ hmono hholder hK

/-- Direct certified error bound and geometric convergence corollary of Theorem `thm: main conv`
via `certificate_bound` and `convergence_bound`. -/
theorem adaQuad_error_and_convergence_of_holder {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {P : ProblemInstance Ω} {I : QuadratureRule d Ω}
    (hI : I.IsPositiveWeightExactConst)
    (hf : ContinuousOn P.integrand (NonemptyInterval.boxSet Ω))
    {C γ θ ρ : ℝ} (hholder : NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C γ)
    (hθ : θ ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1) :
    let A := mainAlgorithmInstance d Ω I P.enclosure C γ θ ρ
    let q := 1 - θ * (1 - ρ)
    (∀ n : ℕ,
      |(∫ x in NonemptyInterval.boxSet Ω, P.integrand x) - (adaQuad A P n).1| ≤
        (adaQuad A P n).2) ∧
      q ∈ Ioo 0 1 ∧
      (∀ n : ℕ, (adaQuad A P n).2 ≤ q ^ n * (adaQuad A P 0).2) ∧
      Tendsto (fun n : ℕ ↦ (adaQuad A P n).2) atTop (𝓝 0) := by
  have hmain := certifiable_and_converging_of_holder hI hf hholder hθ hρ
  exact ⟨fun n ↦ certificate_bound hmain.1 n, convergence_bound hmain.2⟩

/-! ### Remark `rem:HalfRefinement` -/

/-- Uniform coordinate-halving refinement rule `Half(K)` bisecting every axis into `2` equal
halves. -/
@[expose] noncomputable def halfRefine {d : ℕ} : RefinementRule d :=
  fun K ↦ gridPartition K (fun _ ↦ 2) (fun _ ↦ by norm_num)

lemma halfRefine_def {d : ℕ} :
    (halfRefine : RefinementRule d) =
      fun K ↦ gridPartition K (fun _ ↦ 2) (fun _ ↦ by norm_num) := rfl

@[simp]
lemma halfRefine_apply {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    halfRefine K = gridPartition K (fun _ ↦ 2) (fun _ ↦ by norm_num) := rfl

/-- The Hölder upper error bound `η̄_K = C * w(K)^γ * vol(K)` from Remark
`rem:HalfRefinement`. -/
@[expose] noncomputable def holderUpperErr (C γ : ℝ) {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    ℝ :=
  C * (NonemptyInterval.boxWidth K) ^ γ * boxVolume K

lemma holderUpperErr_def (C γ : ℝ) {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    holderUpperErr C γ K = C * (NonemptyInterval.boxWidth K) ^ γ * boxVolume K := rfl

/-- On any `K ≤ Ω`, the local error bound `η_K = w(F(K)) vol(K)` is bounded above by
`holderUpperErr C γ K`. -/
theorem eta_le_holderUpperErr {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C γ : ℝ}
    (hholder : NonemptyInterval.IsBoxHolder₁ Ω F C γ)
    {K : Fin d → NonemptyInterval ℝ} (hK : K ≤ Ω) :
    (F K).length * boxVolume K ≤ holderUpperErr C γ K := by
  rw [NonemptyInterval.isBoxHolder₁_iff] at hholder
  rw [holderUpperErr_def]
  exact mul_le_mul_of_nonneg_right (hholder.2.2 K hK) (boxVolume_nonneg K)

/-- For `halfRefine`, the upper bound `holderUpperErr` contracts by at least `1 / 2^γ`:
`∑_{K' ∈ Half(K)} η̄_{K'} ≤ (1 / 2^γ) η̄_K`. -/
theorem sum_halfRefine_holderUpperErr_le {d : ℕ} {C γ : ℝ} (hC : 0 < C)
    (hγ : γ ∈ Ioc 0 1) (K : Fin d → NonemptyInterval ℝ) :
    ∑ K' ∈ (halfRefine K).boxes, holderUpperErr C γ K' ≤
      (1 / 2 ^ γ) * holderUpperErr C γ K := by
  have hw_half : ∀ K' ∈ (halfRefine K).boxes,
      NonemptyInterval.boxWidth K' ≤ (1 / 2 : ℝ) * NonemptyInterval.boxWidth K := by
    intro K' hK'
    rw [halfRefine_apply, gridPartition_boxes, Finset.mem_image] at hK'
    rcases hK' with ⟨j, _, rfl⟩
    refine (NonemptyInterval.boxWidth_le_iff
      (mul_nonneg (by norm_num) (NonemptyInterval.boxWidth_nonneg K))).mpr fun i ↦ ?_
    rw [gridSubbox_length]
    have hlen := NonemptyInterval.length_apply_le_boxWidth K i
    norm_num
    linarith
  have hterm : ∀ K' ∈ (halfRefine K).boxes,
      holderUpperErr C γ K' ≤
        ((1 / 2 ^ γ) * C * (NonemptyInterval.boxWidth K) ^ γ) * boxVolume K' := by
    intro K' hK'
    rw [holderUpperErr_def]
    have hrpow : (NonemptyInterval.boxWidth K') ^ γ ≤
        ((1 / 2 : ℝ) * NonemptyInterval.boxWidth K) ^ γ :=
      Real.rpow_le_rpow (NonemptyInterval.boxWidth_nonneg K') (hw_half K' hK') hγ.1.le
    have hrpow_eq : ((1 / 2 : ℝ) * NonemptyInterval.boxWidth K) ^ γ =
        (1 / 2 ^ γ) * (NonemptyInterval.boxWidth K) ^ γ := by
      rw [Real.mul_rpow (by norm_num) (NonemptyInterval.boxWidth_nonneg K),
        Real.div_rpow zero_le_one (by norm_num), Real.one_rpow]
    rw [hrpow_eq] at hrpow
    have h1 : C * (NonemptyInterval.boxWidth K') ^ γ ≤
        C * ((1 / 2 ^ γ) * (NonemptyInterval.boxWidth K) ^ γ) :=
      mul_le_mul_of_nonneg_left hrpow hC.le
    have h2 : C * (NonemptyInterval.boxWidth K') ^ γ * boxVolume K' ≤
        C * ((1 / 2 ^ γ) * (NonemptyInterval.boxWidth K) ^ γ) * boxVolume K' :=
      mul_le_mul_of_nonneg_right h1 (boxVolume_nonneg K')
    linarith [h2]
  calc ∑ K' ∈ (halfRefine K).boxes, holderUpperErr C γ K'
      ≤ ∑ K' ∈ (halfRefine K).boxes,
          ((1 / 2 ^ γ) * C * (NonemptyInterval.boxWidth K) ^ γ) * boxVolume K' :=
        Finset.sum_le_sum hterm
    _ = ((1 / 2 ^ γ) * C * (NonemptyInterval.boxWidth K) ^ γ) *
          ∑ K' ∈ (halfRefine K).boxes, boxVolume K' := (Finset.mul_sum _ _ _).symm
    _ = ((1 / 2 ^ γ) * C * (NonemptyInterval.boxWidth K) ^ γ) * boxVolume K := by
        rw [sum_boxVolume_eq (halfRefine K)]
    _ = (1 / 2 ^ γ) * holderUpperErr C γ K := by
        rw [holderUpperErr_def]; ring

private lemma boxWidth_fin_one (K : Fin 1 → NonemptyInterval ℝ) :
    NonemptyInterval.boxWidth K = (K 0).length := by
  refine le_antisymm ((NonemptyInterval.boxWidth_le_iff (K 0).length_nonneg).mpr fun i ↦ ?_)
    (NonemptyInterval.length_apply_le_boxWidth K 0)
  fin_cases i
  exact le_rfl

private lemma boxVolume_fin_one (K : Fin 1 → NonemptyInterval ℝ) :
    boxVolume K = (K 0).length := by
  rw [boxVolume_def, Fin.prod_univ_one]

private lemma halfRefine_fin_one_boxes (Ω : Fin 1 → NonemptyInterval ℝ)
    (hpos : 0 < (Ω 0).length) :
    let hm : ∀ _ : Fin 1, 0 < (2 : ℕ) := fun _ ↦ by norm_num
    let j₀ : (i : Fin 1) → Fin 2 := fun _ ↦ 0
    let j₁ : (i : Fin 1) → Fin 2 := fun _ ↦ 1
    (halfRefine Ω).boxes = {gridSubbox Ω (fun _ ↦ 2) hm j₀, gridSubbox Ω (fun _ ↦ 2) hm j₁} ∧
      gridSubbox Ω (fun _ ↦ 2) hm j₀ ≠ gridSubbox Ω (fun _ ↦ 2) hm j₁ := by
  intro hm j₀ j₁
  have huniv : (Finset.univ : Finset ((i : Fin 1) → Fin 2)) = {j₀, j₁} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    match h : j 0 with
    | ⟨0, _⟩ => left; funext i; fin_cases i; exact h
    | ⟨1, _⟩ => right; funext i; fin_cases i; exact h
  refine ⟨?_, ?_⟩
  · rw [halfRefine_apply, gridPartition_boxes, huniv, Finset.image_insert, Finset.image_singleton]
  · intro heq
    have h0 := congrArg (fun K ↦ (K 0).fst) heq
    simp only [gridSubbox_fst, j₀, j₁] at h0
    norm_num at h0
    linarith

/-- **Remark `rem:HalfRefinement` (counterexample)**: `halfRefine` does not satisfy local error
reduction (Equation `eq: local error reduction`) in general. Exhibiting `d = 1`, `Ω = [0, 1]`,
`f(x) = x`, `F(K) = K 0` (`C = 1`, `γ = 1`), `ρ = 1/4`, we get
`∑_{K' ∈ Half(Ω)} w(F(K')) vol(K') = 1/2 > 1/4 = ρ w(F(Ω)) vol(Ω)`. -/
theorem halfRefine_not_localErrorReduction :
    ∃ (Ω : Fin 1 → NonemptyInterval ℝ) (P : ProblemInstance Ω) (C γ ρ : ℝ),
      ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) ∧
        NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C γ ∧
        ρ ∈ Ioo 0 1 ∧
        ρ * ((P.enclosure Ω).length * boxVolume Ω) <
          ∑ K' ∈ (halfRefine Ω).boxes, (P.enclosure K').length * boxVolume K' := by
  let I01 : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
  let Ω : Fin 1 → NonemptyInterval ℝ := fun _ ↦ I01
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  let F : (Fin 1 → NonemptyInterval ℝ) → NonemptyInterval ℝ := fun K ↦ K 0
  have hEnc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω f F := by
    rw [NonemptyInterval.isBoxIntervalEnclosure₁_iff]
    refine ⟨?_, fun K _ x hx ↦ hx 0⟩
    rw [NonemptyInterval.isBoxInclusionMonotonicOn₁_iff]
    exact fun K' K _ _ hK'K ↦ hK'K 0
  let P : ProblemInstance Ω := ⟨f, F, hEnc⟩
  have hf_cont : ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) :=
    (continuous_apply 0).continuousOn
  have hholder : NonemptyInterval.IsBoxHolder₁ Ω P.enclosure 1 1 := by
    rw [NonemptyInterval.isBoxHolder₁_iff]
    refine ⟨by norm_num, ⟨by norm_num, le_rfl⟩, fun K _ ↦ ?_⟩
    simpa [P, F] using NonemptyInterval.length_apply_le_boxWidth K 0
  refine ⟨Ω, P, 1, 1, 1 / 4, hf_cont, hholder, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hlenΩ : (Ω 0).length = 1 := by change (1 : ℝ) - 0 = 1; norm_num
  obtain ⟨hboxes, hne⟩ := halfRefine_fin_one_boxes Ω (by rw [hlenΩ]; norm_num)
  rw [hboxes, Finset.sum_pair hne]
  simp only [P, F, boxVolume_fin_one, gridSubbox_length, hlenΩ, Nat.cast_ofNat]
  norm_num

/-- **Remark `rem:HalfRefinement` (general `ρ`)**: for every target contraction factor
`ρ ∈ (0, 1)`, there exist `Ω`, a continuous problem instance `P` with Hölder-continuous enclosure
(`C = 1`, `γ = 1/n`), such that `halfRefine` violates local error reduction `eq: local error
reduction` (and hence never yields a converging pair). -/
theorem halfRefine_not_localErrorReduction_forall_rho :
    ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ∃ (Ω : Fin 1 → NonemptyInterval ℝ) (P : ProblemInstance Ω) (C γ : ℝ),
        ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) ∧
          NonemptyInterval.IsBoxHolder₁ Ω P.enclosure C γ ∧
          ρ * ((P.enclosure Ω).length * boxVolume Ω) <
            ∑ K' ∈ (halfRefine Ω).boxes, (P.enclosure K').length * boxVolume K' ∧
          ∀ (I : QuadratureRule 1 Ω) (M : MarkingRule 1) (θ : ℝ),
            ¬ IsConvergingPair P ⟨I, M, halfRefine⟩ θ ρ := by
  intro ρ ⟨hρ0, hρ1⟩
  have htend : Tendsto (fun n : ℕ ↦ ρ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  set n : ℕ := max N 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_right N 1)
  have hρn_lt : ρ ^ n < 1 / 2 := by
    have hd := hN n (le_max_left N 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ0.le n)] at hd
  set γ : ℝ := 1 / (n : ℝ)
  have hγ0 : 0 < γ := one_div_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hγ1 : γ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn_pos) (Nat.cast_nonneg n)
  let I01 : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
  let Ω : Fin 1 → NonemptyInterval ℝ := fun _ ↦ I01
  let f : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
  let F : (Fin 1 → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
    fun K ↦ ⟨(0, (NonemptyInterval.boxWidth K) ^ γ),
      Real.rpow_nonneg (NonemptyInterval.boxWidth_nonneg K) γ⟩
  have hEnc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω f F := by
    rw [NonemptyInterval.isBoxIntervalEnclosure₁_iff]
    refine ⟨?_, fun K _ _ _ ↦ ⟨le_rfl, Real.rpow_nonneg (NonemptyInterval.boxWidth_nonneg K) γ⟩⟩
    rw [NonemptyInterval.isBoxInclusionMonotonicOn₁_iff]
    intro K' K _ _ hK'K
    change (0 : ℝ) ≤ 0 ∧ (NonemptyInterval.boxWidth K') ^ γ ≤ (NonemptyInterval.boxWidth K) ^ γ
    exact ⟨le_rfl, Real.rpow_le_rpow (NonemptyInterval.boxWidth_nonneg K')
      (NonemptyInterval.boxWidth_mono hK'K) hγ0.le⟩
  let P : ProblemInstance Ω := ⟨f, F, hEnc⟩
  have hf_cont : ContinuousOn P.integrand (NonemptyInterval.boxSet Ω) := continuousOn_const
  have hholder : NonemptyInterval.IsBoxHolder₁ Ω P.enclosure 1 γ := by
    rw [NonemptyInterval.isBoxHolder₁_iff]
    refine ⟨by norm_num, ⟨hγ0, hγ1⟩, fun K _ ↦ ?_⟩
    change (NonemptyInterval.boxWidth K) ^ γ - 0 ≤ 1 * (NonemptyInterval.boxWidth K) ^ γ
    linarith
  have hstrict :
      ρ * ((P.enclosure Ω).length * boxVolume Ω) <
        ∑ K' ∈ (halfRefine Ω).boxes, (P.enclosure K').length * boxVolume K' := by
    have hlenΩ : (Ω 0).length = 1 := by change (1 : ℝ) - 0 = 1; norm_num
    obtain ⟨hboxes, hne⟩ := halfRefine_fin_one_boxes Ω (by rw [hlenΩ]; norm_num)
    rw [hboxes, Finset.sum_pair hne]
    have hlenF : ∀ K : Fin 1 → NonemptyInterval ℝ,
        (P.enclosure K).length = (NonemptyInterval.boxWidth K) ^ γ := fun K ↦ by
      change (NonemptyInterval.boxWidth K) ^ γ - 0 = _
      exact sub_zero _
    rw [hlenF Ω, hlenF _, hlenF _, boxVolume_fin_one, boxVolume_fin_one, boxVolume_fin_one,
      boxWidth_fin_one, boxWidth_fin_one, boxWidth_fin_one, hlenΩ, Real.one_rpow]
    simp only [gridSubbox_length, hlenΩ, Nat.cast_ofNat]
    have hρ_lt_rpow : ρ < (1 / 2 : ℝ) ^ γ := by
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
      have hρ_eq : ρ = (ρ ^ n) ^ γ := by
        rw [← Real.rpow_natCast ρ n, ← Real.rpow_mul hρ0.le]
        dsimp [γ]
        rw [mul_one_div_cancel hn_ne, Real.rpow_one]
      rw [hρ_eq]
      exact Real.rpow_lt_rpow (pow_nonneg hρ0.le n) hρn_lt hγ0
    linarith
  refine ⟨Ω, P, 1, γ, hf_cont, hholder, hstrict, ?_⟩
  intro I M θ hconv
  rw [isConvergingPair_iff] at hconv
  have hred := hconv.2.2.2 Ω le_rfl
  change ∑ K' ∈ (halfRefine Ω).boxes, (P.enclosure K').length * boxVolume K' ≤
    ρ * ((P.enclosure Ω).length * boxVolume Ω) at hred
  linarith

end Papers.arxiv_2603_06431

end
