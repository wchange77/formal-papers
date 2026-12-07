module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linus Baumgärtner, Adil Chhabra, Marcelo
   Fonseca Faraj, Christian Schulz, "BuffCut: Prioritized Buffered Streaming Graph
   Partitioning", arXiv:2602.21248, https://arxiv.org/abs/2602.21248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_21248.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buffer Scoring Functions and Score Discretization for BuffCut (arXiv:2602.21248)

This module formalizes the Fennel assignment score (§2.2), the Cuttana Buffer Score
(Eq. `score:cbs`, `main.tex:182-185`), the four buffer scoring functions of Section 3.3 (ANR, HAA,
NSS, CMS; Eqs. `score:anr`–`score:cms`, `main.tex:355-394`), and the score-to-bucket discretization
map (Algorithm 2, `main.tex:285, 320`), together with their boundedness, monotonicity, hub-bypass
sharpness, and HAA-vs-CBS decoupling properties.

## Main definitions

* `Papers.arxiv_2602_21248.fennelScore`: Fennel objective `g(v, V_i)` (§2.2, `main.tex:178`).
* `Papers.arxiv_2602_21248.normDeg`: normalized degree `d̂(v) = d(v) / D_max` (§3.3,
  `main.tex:355`).
* `Papers.arxiv_2602_21248.anr`: Assigned Neighbors Ratio `ANR(v)` (Eq. `score:anr`).
* `Papers.arxiv_2602_21248.cbs`: Cuttana Buffer Score `CBS(v)` (Eq. `score:cbs`).
* `Papers.arxiv_2602_21248.haa`: Hub-Aware Assigned Neighbors Ratio `HAA(v)` (Eq. `score:haa`).
* `Papers.arxiv_2602_21248.nss`: Neighborhood Seen Score `NSS_η(v)` (Eq. `score:nss`).
* `Papers.arxiv_2602_21248.cms`: Community-Majority Score `CMS(v)` (Eq. `score:cms`).
* `Papers.arxiv_2602_21248.discretizeScore`: bucket index discretization
  `idx(v) = min {round(s(v) · discFactor), B - 1}` (Algorithm 2, `main.tex:285, 320`).

## Main results

* `Papers.arxiv_2602_21248.anr_eq_sum_partialBlock`, `cbs_eq_sum_partialBlock`,
  `nss_eq_sum_partialBlock`: exact equivalence with the block-summed formulas of Eqs. 2, 3, and 5.
* `Papers.arxiv_2602_21248.anr_le_one`, `cbs_le_one_add`, `haa_le_max_one_theta`,
  `nss_le_one`, `cms_le_anr`, `anr_div_k_le_cms`: boundedness (`s(v) ∈ [0, S_max]`, `main.tex:320`)
  and pigeonhole comparison for CMS.
* `Papers.arxiv_2602_21248.anr_mono`, `cbs_mono`, `haa_mono`, `nss_mono_add_assigned`,
  `nss_mono_add_buffered`, `nss_mono_evict_to_batch`, `cms_mono`, `discretizeScore_mono`:
  monotonicity during streaming and batch construction (`main.tex:323`).
* `Papers.arxiv_2602_21248.haa_strictAnti_of_hub`: sharpness showing HAA strictly decreases for
  buffered hubs (`d(v) > D_max`), explaining why Algorithm 1 bypasses the buffer for hubs.
* `Papers.arxiv_2602_21248.haa_sub_haa`, `haa_at_hub_threshold`, `haa_le_cbs`: qualitative
  decoupling of HAA from CBS (`main.tex:396-399`).
-/

public section

namespace Papers.arxiv_2602_21248

section NormDegDefs

variable {V : Type*} [Fintype V]

/-- Normalized degree `d̂(v) = d(v) / D_max` (§3.3, `main.tex:355`). -/
noncomputable def normDeg (G : SimpleGraph V) [DecidableRel G.Adj] (dMax : ℕ) (v : V) : ℝ :=
  (G.degree v : ℝ) / (dMax : ℝ)

/-- Normalized degree is nonnegative. -/
theorem normDeg_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (dMax : ℕ) (v : V) :
    0 ≤ normDeg G dMax v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every buffered node (`d(v) ≤ D_max`) has normalized degree `d̂(v) ≤ 1`. -/
theorem normDeg_le_one (G : SimpleGraph V) [DecidableRel G.Adj] {dMax : ℕ} {v : V}
    (hd : G.degree v ≤ dMax) : normDeg G dMax v ≤ 1 := by
  unfold normDeg
  by_cases h0 : dMax = 0
  · simp only [h0, Nat.cast_zero, div_zero, zero_le_one]
  · have hpos : (0 : ℝ) < (dMax : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr hd)

/-- Higher-degree nodes strictly reduce the weight `θ (1 - d̂(v))` placed on `ANR` in `HAA`
(`main.tex:368, 398`). -/
theorem haa_anr_weight_strictAnti (G : SimpleGraph V) [DecidableRel G.Adj] {dMax : ℕ}
    (hdMax : 0 < dMax) {θ : ℝ} (hθ : 0 < θ) {v₁ v₂ : V} (hdeg : G.degree v₁ < G.degree v₂) :
    θ * (1 - normDeg G dMax v₂) < θ * (1 - normDeg G dMax v₁) := by
  refine mul_lt_mul_of_pos_left ?_ hθ
  unfold normDeg
  have hlt : (G.degree v₁ : ℝ) / (dMax : ℝ) < (G.degree v₂ : ℝ) / (dMax : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hdeg) (Nat.cast_pos.mpr hdMax)
  linarith

end NormDegDefs

section ScoreDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fennel one-pass streaming score `g(v, V_i) = |N(v) ∩ V_i| - α γ |V_i|^(γ - 1)` for a partial
assignment (Section 2.2, `main.tex:178`). -/
noncomputable def fennelScore (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (assign : V → Option (Fin k)) (α γ : ℝ) (v : V) (i : Fin k) : ℝ :=
  ((G.neighborFinset v ∩ partialBlock assign i).card : ℝ) -
    α * γ * ((partialBlock assign i).card : ℝ) ^ (γ - 1)

/-- Fennel block assignment (`main.tex:178, 206`): assigns vertex `v` to a block `i ∈ Fin k`
maximizing `fennelScore G assign α γ v i`. -/
noncomputable def fennelAssign (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (α γ : ℝ) (assign : V → Option (Fin k)) (v : V) : Fin k :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun i : Fin k ↦ fennelScore G assign α γ v i)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩))

/-- `fennelAssign` achieves the global maximum of `fennelScore` over all `k` blocks
(`main.tex:178, 206`). -/
theorem fennelScore_le_fennelAssign (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 0 < k) (α γ : ℝ) (assign : V → Option (Fin k)) (v : V) (j : Fin k) :
    fennelScore G assign α γ v j ≤
      fennelScore G assign α γ v (fennelAssign G hk α γ assign v) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun i : Fin k ↦ fennelScore G assign α γ v i)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩))).2 j (Finset.mem_univ j)

/-- Assigned Neighbors Ratio `ANR(v) = |N(v) ∩ A| / d(v)` (Section 3.3, Eq. `score:anr`,
`main.tex:361-365`). -/
noncomputable def anr (G : SimpleGraph V) [DecidableRel G.Adj] (assigned : Finset V) (v : V) :
    ℝ :=
  ((G.neighborFinset v ∩ assigned).card : ℝ) / (G.degree v : ℝ)

/-- Cuttana Buffer Score `CBS(v) = d(v) / D_max + θ · ANR(v)` (Section 2.2, Eq. `score:cbs`,
`main.tex:182-185`). -/
noncomputable def cbs (G : SimpleGraph V) [DecidableRel G.Adj] (dMax : ℕ) (θ : ℝ)
    (assigned : Finset V) (v : V) : ℝ :=
  normDeg G dMax v + θ * anr G assigned v

/-- Hub-Aware Assigned Neighbors Ratio `HAA(v) = d̂(v)^β + θ · (1 - d̂(v)) · ANR(v)`
(Section 3.3, Eq. `score:haa`, `main.tex:369-374`). -/
noncomputable def haa (G : SimpleGraph V) [DecidableRel G.Adj] (dMax : ℕ) (β θ : ℝ)
    (assigned : Finset V) (v : V) : ℝ :=
  (normDeg G dMax v) ^ β + θ * (1 - normDeg G dMax v) * anr G assigned v

/-- Neighborhood Seen Score `NSS_η(v) = (|N(v) ∩ A| + η · |N(v) ∩ Q|) / d(v)`
(Section 3.3, Eq. `score:nss`, `main.tex:380-384`). -/
noncomputable def nss (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    (assigned buffered : Finset V) (v : V) : ℝ :=
  (((G.neighborFinset v ∩ assigned).card : ℝ) +
    η * ((G.neighborFinset v ∩ buffered).card : ℝ)) / (G.degree v : ℝ)

/-- Community-Majority Score `CMS(v) = max_{p ∈ {1,…,k}} |{u ∈ N(v) : block(u) = p}| / d(v)`
(Section 3.3, Eq. `score:cms`, `main.tex:388-393`). Returns `0` when `k = 0`. -/
noncomputable def cms (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (assign : V → Option (Fin k)) (v : V) : ℝ :=
  if hk : 0 < k then
    Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun p : Fin k ↦
      ((G.neighborFinset v ∩ partialBlock assign p).card : ℝ) / (G.degree v : ℝ)
  else 0

/-! ### Block-Sum Equivalences (Eqs. 2, 3, and 5) -/

/-- Because partial blocks `V_1, …, V_k` are pairwise disjoint, the number of assigned neighbors
of `v` equals `∑_{i=1}^k |N(v) ∩ V_i|`. -/
theorem card_inter_assignedSet_eq_sum_partialBlock (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (assign : V → Option (Fin k)) (v : V) :
    (G.neighborFinset v ∩ assignedSet assign).card =
      ∑ i : Fin k, (G.neighborFinset v ∩ partialBlock assign i).card := by
  rw [← biUnion_partialBlock assign, Finset.inter_biUnion]
  refine Finset.card_biUnion fun i _ j _ hij ↦ ?_
  exact (pairwiseDisjoint_partialBlock assign trivial trivial hij).mono
    Finset.inter_subset_right Finset.inter_subset_right

/-- Exact match with Eq. `score:anr` (`main.tex:364`):
`ANR(v) = (∑_{i=1}^k |N(v) ∩ V_i|) / d(v)`. -/
theorem anr_eq_sum_partialBlock (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (assign : V → Option (Fin k)) (v : V) :
    anr G (assignedSet assign) v =
      (∑ i : Fin k, ((G.neighborFinset v ∩ partialBlock assign i).card : ℝ)) /
        (G.degree v : ℝ) := by
  unfold anr
  rw [card_inter_assignedSet_eq_sum_partialBlock, Nat.cast_sum]

/-- Exact match with Eq. `score:cbs` (`main.tex:184`):
`CBS(v) = d(v) / D_max + θ · (∑_{i=1}^k |N(v) ∩ V_i|) / d(v)`. -/
theorem cbs_eq_sum_partialBlock (G : SimpleGraph V) [DecidableRel G.Adj]
    (dMax : ℕ) (θ : ℝ) {k : ℕ} (assign : V → Option (Fin k)) (v : V) :
    cbs G dMax θ (assignedSet assign) v =
      (G.degree v : ℝ) / (dMax : ℝ) +
        θ * ((∑ i : Fin k, ((G.neighborFinset v ∩ partialBlock assign i).card : ℝ)) /
          (G.degree v : ℝ)) := by
  unfold cbs normDeg
  rw [anr_eq_sum_partialBlock]

/-- Exact match with Eq. `score:nss` (`main.tex:383`):
`NSS_η(v) = (∑_{i=1}^k |N(v) ∩ V_i| + η |N(v) ∩ Q|) / d(v)`. -/
theorem nss_eq_sum_partialBlock (G : SimpleGraph V) [DecidableRel G.Adj]
    (η : ℝ) {k : ℕ} (assign : V → Option (Fin k)) (buffered : Finset V) (v : V) :
    nss G η (assignedSet assign) buffered v =
      ((∑ i : Fin k, ((G.neighborFinset v ∩ partialBlock assign i).card : ℝ)) +
        η * ((G.neighborFinset v ∩ buffered).card : ℝ)) / (G.degree v : ℝ) := by
  unfold nss
  rw [card_inter_assignedSet_eq_sum_partialBlock, Nat.cast_sum]

/-! ### Boundedness and Range Theorems (`s(v) ∈ [0, S_max]`, `main.tex:320`) -/

/-- `0 ≤ ANR(v)`. -/
theorem anr_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (assigned : Finset V) (v : V) :
    0 ≤ anr G assigned v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `ANR(v) ≤ 1`. -/
theorem anr_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (assigned : Finset V) (v : V) :
    anr G assigned v ≤ 1 := by
  unfold anr
  by_cases h0 : G.degree v = 0
  · simp only [h0, Nat.cast_zero, div_zero, zero_le_one]
  · have hpos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    have hcard : (G.neighborFinset v ∩ assigned).card ≤ G.degree v := by
      calc (G.neighborFinset v ∩ assigned).card
          ≤ (G.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree v := G.card_neighborFinset_eq_degree v
    exact Nat.cast_le.mpr hcard

/-- If none of `v`'s neighbors are assigned, then `ANR(v) = 0`. -/
theorem anr_eq_zero_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {assigned : Finset V} {v : V} (hdisj : Disjoint (G.neighborFinset v) assigned) :
    anr G assigned v = 0 := by
  unfold anr
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, Nat.cast_zero, zero_div]

/-- If `d(v) > 0` and all neighbors of `v` are assigned, then `ANR(v) = 1`. -/
theorem anr_eq_one_of_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {assigned : Finset V} {v : V} (hdeg : 0 < G.degree v)
    (hsub : G.neighborFinset v ⊆ assigned) : anr G assigned v = 1 := by
  unfold anr
  rw [Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree v]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdeg))

/-- `0 ≤ CBS(v)` for `θ ≥ 0`. -/
theorem cbs_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (dMax : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (assigned : Finset V) (v : V) : 0 ≤ cbs G dMax θ assigned v :=
  add_nonneg (normDeg_nonneg G dMax v) (mul_nonneg hθ (anr_nonneg G assigned v))

/-- Boundedness of `CBS` on buffered nodes (`d(v) ≤ D_max`): `CBS(v) ≤ 1 + θ`. -/
theorem cbs_le_one_add (G : SimpleGraph V) [DecidableRel G.Adj] {dMax : ℕ} {θ : ℝ}
    (hθ : 0 ≤ θ) (assigned : Finset V) {v : V} (hd : G.degree v ≤ dMax) :
    cbs G dMax θ assigned v ≤ 1 + θ := by
  unfold cbs
  have h1 := normDeg_le_one G hd
  have h2 : θ * anr G assigned v ≤ θ := by
    calc θ * anr G assigned v ≤ θ * 1 := mul_le_mul_of_nonneg_left (anr_le_one G assigned v) hθ
      _ = θ := mul_one θ
  linarith

/-- Nonnegativity of `HAA(v)` on buffered nodes (`d(v) ≤ D_max`, `θ ≥ 0`). -/
theorem haa_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {dMax : ℕ} {β θ : ℝ}
    (hθ : 0 ≤ θ) (assigned : Finset V) {v : V} (hd : G.degree v ≤ dMax) :
    0 ≤ haa G dMax β θ assigned v := by
  unfold haa
  have h0 : 0 ≤ normDeg G dMax v := normDeg_nonneg G dMax v
  have h1 : normDeg G dMax v ≤ 1 := normDeg_le_one G hd
  have hp : 0 ≤ (normDeg G dMax v) ^ β := Real.rpow_nonneg h0 β
  have ha : 0 ≤ θ * (1 - normDeg G dMax v) * anr G assigned v :=
    mul_nonneg (mul_nonneg hθ (sub_nonneg.mpr h1)) (anr_nonneg G assigned v)
  linarith

/-- Sharp upper bound for `HAA(v)` on buffered nodes (`d(v) ≤ D_max`, `β ≥ 1`, `θ ≥ 0`):
`HAA(v) ≤ max 1 θ`. Since `d̂(v) ∈ [0, 1]` and `β ≥ 1`, `d̂(v)^β ≤ d̂(v)`, so `HAA(v)` is
bounded by the convex combination `d̂(v) · 1 + (1 - d̂(v)) · θ ≤ max 1 θ`. -/
theorem haa_le_max_one_theta (G : SimpleGraph V) [DecidableRel G.Adj] {dMax : ℕ} {β θ : ℝ}
    (hβ : 1 ≤ β) (hθ : 0 ≤ θ) (assigned : Finset V) {v : V} (hd : G.degree v ≤ dMax) :
    haa G dMax β θ assigned v ≤ max 1 θ := by
  unfold haa
  set x := normDeg G dMax v
  have hx0 : 0 ≤ x := normDeg_nonneg G dMax v
  have hx1 : x ≤ 1 := normDeg_le_one G hd
  have hpow : x ^ β ≤ x := by
    calc x ^ β ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 zero_le_one hβ
      _ = x := Real.rpow_one x
  have hterm : θ * (1 - x) * anr G assigned v ≤ θ * (1 - x) := by
    calc θ * (1 - x) * anr G assigned v
        ≤ θ * (1 - x) * 1 :=
          mul_le_mul_of_nonneg_left (anr_le_one G assigned v)
            (mul_nonneg hθ (sub_nonneg.mpr hx1))
      _ = θ * (1 - x) := mul_one _
  have h1m : x ≤ max 1 θ * x := by
    calc x = 1 * x := (one_mul x).symm
      _ ≤ max 1 θ * x := mul_le_mul_of_nonneg_right (le_max_left 1 θ) hx0
  have h2m : θ * (1 - x) ≤ max 1 θ * (1 - x) :=
    mul_le_mul_of_nonneg_right (le_max_right 1 θ) (sub_nonneg.mpr hx1)
  linarith

/-- `0 ≤ NSS_η(v)` for `η ≥ 0`. -/
theorem nss_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {η : ℝ} (hη : 0 ≤ η)
    (assigned buffered : Finset V) (v : V) : 0 ≤ nss G η assigned buffered v := by
  unfold nss
  exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hη (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _)

/-- Boundedness of `NSS_η`: when `assigned` and `buffered` are disjoint and `η ≤ 1`,
`NSS_η(v) ≤ 1`. -/
theorem nss_le_one (G : SimpleGraph V) [DecidableRel G.Adj] {η : ℝ} (hη : η ≤ 1)
    {assigned buffered : Finset V} (hdisj : Disjoint assigned buffered) (v : V) :
    nss G η assigned buffered v ≤ 1 := by
  unfold nss
  by_cases h0 : G.degree v = 0
  · simp only [h0, Nat.cast_zero, div_zero, zero_le_one]
  · have hpos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    have hdisjN : Disjoint (G.neighborFinset v ∩ assigned) (G.neighborFinset v ∩ buffered) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard :
        (G.neighborFinset v ∩ assigned).card + (G.neighborFinset v ∩ buffered).card ≤
          G.degree v := by
      rw [← Finset.card_union_of_disjoint hdisjN, ← Finset.inter_union_distrib_left]
      calc (G.neighborFinset v ∩ (assigned ∪ buffered)).card
          ≤ (G.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree v := G.card_neighborFinset_eq_degree v
    have hmul : η * ((G.neighborFinset v ∩ buffered).card : ℝ) ≤
        ((G.neighborFinset v ∩ buffered).card : ℝ) := by
      calc η * ((G.neighborFinset v ∩ buffered).card : ℝ)
          ≤ 1 * ((G.neighborFinset v ∩ buffered).card : ℝ) :=
            mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)
        _ = ((G.neighborFinset v ∩ buffered).card : ℝ) := one_mul _
    have hcardR :
        ((G.neighborFinset v ∩ assigned).card : ℝ) +
          ((G.neighborFinset v ∩ buffered).card : ℝ) ≤ (G.degree v : ℝ) := by
      exact_mod_cast hcard
    linarith

/-- `ANR(v) ≤ NSS_η(v)` whenever `η ≥ 0`. -/
theorem anr_le_nss (G : SimpleGraph V) [DecidableRel G.Adj] {η : ℝ} (hη : 0 ≤ η)
    (assigned buffered : Finset V) (v : V) :
    anr G assigned v ≤ nss G η assigned buffered v := by
  unfold anr nss
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hnonneg : 0 ≤ η * ((G.neighborFinset v ∩ buffered).card : ℝ) :=
    mul_nonneg hη (Nat.cast_nonneg _)
  linarith

/-- `0 ≤ CMS(v)`. -/
theorem cms_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (assign : V → Option (Fin k)) (v : V) : 0 ≤ cms G assign v := by
  unfold cms
  split_ifs with hk
  · refine le_trans ?_ (Finset.le_sup'
      (f := fun p : Fin k ↦ ((G.neighborFinset v ∩ partialBlock assign p).card : ℝ) /
        (G.degree v : ℝ))
      (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_refl 0

/-- `CMS(v) ≤ ANR(v)`: the largest single-block fraction of assigned neighbors never exceeds
the total assigned-neighbor ratio. -/
theorem cms_le_anr (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (assign : V → Option (Fin k)) (v : V) :
    cms G assign v ≤ anr G (assignedSet assign) v := by
  unfold cms
  split_ifs with hk
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    unfold anr
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left ?_))
    intro u hu
    rw [mem_assignedSet, Option.isSome_iff_exists]
    exact ⟨p, mem_partialBlock.mp hu⟩
  · exact anr_nonneg G (assignedSet assign) v

/-- `CMS(v) ≤ 1`. -/
theorem cms_le_one (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (assign : V → Option (Fin k)) (v : V) : cms G assign v ≤ 1 :=
  (cms_le_anr G assign v).trans (anr_le_one G (assignedSet assign) v)

/-- Pigeonhole lower bound for `CMS`: for `k > 0`, `ANR(v) / k ≤ CMS(v)`. -/
theorem anr_div_k_le_cms (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (assign : V → Option (Fin k)) (v : V) :
    anr G (assignedSet assign) v / (k : ℝ) ≤ cms G assign v := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hkR, anr_eq_sum_partialBlock]
  unfold cms
  rw [dite_eq_left hk, div_eq_mul_inv, Finset.sum_mul]
  have hle :
      ∑ i : Fin k, ((G.neighborFinset v ∩ partialBlock assign i).card : ℝ) * (G.degree v : ℝ)⁻¹ ≤
        ∑ _i : Fin k, Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          (fun p : Fin k ↦ ((G.neighborFinset v ∩ partialBlock assign p).card : ℝ) /
            (G.degree v : ℝ)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← div_eq_mul_inv]
    exact Finset.le_sup' (f := fun p : Fin k ↦
      ((G.neighborFinset v ∩ partialBlock assign p).card : ℝ) / (G.degree v : ℝ))
      (Finset.mem_univ i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using
    hle

/-! ### Monotonicity During Streaming and Batch Construction (§3.2, `main.tex:323`) -/

/-- `ANR(v)` depends only on `N(v) ∩ A`. -/
theorem anr_eq_of_inter_eq (G : SimpleGraph V) [DecidableRel G.Adj] {A₁ A₂ : Finset V} {v : V}
    (h : G.neighborFinset v ∩ A₁ = G.neighborFinset v ∩ A₂) :
    anr G A₁ v = anr G A₂ v := by
  unfold anr
  rw [h]

/-- `CBS(v)` depends only on `N(v) ∩ A`. -/
theorem cbs_eq_of_inter_eq (G : SimpleGraph V) [DecidableRel G.Adj] (dMax : ℕ) (θ : ℝ)
    {A₁ A₂ : Finset V} {v : V} (h : G.neighborFinset v ∩ A₁ = G.neighborFinset v ∩ A₂) :
    cbs G dMax θ A₁ v = cbs G dMax θ A₂ v := by
  unfold cbs
  rw [anr_eq_of_inter_eq G h]

/-- `HAA(v)` depends only on `N(v) ∩ A`. -/
theorem haa_eq_of_inter_eq (G : SimpleGraph V) [DecidableRel G.Adj] (dMax : ℕ) (β θ : ℝ)
    {A₁ A₂ : Finset V} {v : V} (h : G.neighborFinset v ∩ A₁ = G.neighborFinset v ∩ A₂) :
    haa G dMax β θ A₁ v = haa G dMax β θ A₂ v := by
  unfold haa
  rw [anr_eq_of_inter_eq G h]

/-- `ANR` is monotone non-decreasing as the set of assigned/batched nodes grows. -/
theorem anr_mono (G : SimpleGraph V) [DecidableRel G.Adj] {A₁ A₂ : Finset V}
    (hsub : A₁ ⊆ A₂) (v : V) : anr G A₁ v ≤ anr G A₂ v := by
  unfold anr
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hsub)))
    (Nat.cast_nonneg _)

/-- `CBS` is monotone non-decreasing for `θ ≥ 0`. -/
theorem cbs_mono (G : SimpleGraph V) [DecidableRel G.Adj] (dMax : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) {A₁ A₂ : Finset V} (hsub : A₁ ⊆ A₂) (v : V) :
    cbs G dMax θ A₁ v ≤ cbs G dMax θ A₂ v := by
  unfold cbs
  have h := mul_le_mul_of_nonneg_left (anr_mono G hsub v) hθ
  linarith

/-- `HAA` is monotone non-decreasing on every buffered node (`d(v) ≤ D_max`, `θ ≥ 0`).
Formalizes Section 3.2 (`main.tex:323`) for HAA. -/
theorem haa_mono (G : SimpleGraph V) [DecidableRel G.Adj] {dMax : ℕ} {β θ : ℝ}
    (hθ : 0 ≤ θ) {A₁ A₂ : Finset V} (hsub : A₁ ⊆ A₂) {v : V} (hd : G.degree v ≤ dMax) :
    haa G dMax β θ A₁ v ≤ haa G dMax β θ A₂ v := by
  unfold haa
  have hcoeff : 0 ≤ θ * (1 - normDeg G dMax v) :=
    mul_nonneg hθ (sub_nonneg.mpr (normDeg_le_one G hd))
  have h := mul_le_mul_of_nonneg_left (anr_mono G hsub v) hcoeff
  linarith

/-- Sharpness of Algorithm 1's hub-bypass rule (`d(v) > D_max`): if a hub vertex with
`d(v) > D_max` were held in the buffer (`D_max > 0`, `θ > 0`), assigning a previously unassigned
neighbor `u ∈ N(v) \ A` strictly *decreases* `HAA(v)`, violating `IncreaseKey` monotonicity. -/
theorem haa_strictAnti_of_hub (G : SimpleGraph V) [DecidableRel G.Adj] {dMax : ℕ}
    (hdMax : 0 < dMax) {β θ : ℝ} (hθ : 0 < θ) {A : Finset V} {u v : V}
    (hdeg : dMax < G.degree v) (huN : u ∈ G.neighborFinset v) (huA : u ∉ A) :
    haa G dMax β θ (insert u A) v < haa G dMax β θ A v := by
  unfold haa
  have h1lt : (1 : ℝ) < normDeg G dMax v := by
    unfold normDeg
    rw [one_lt_div (Nat.cast_pos.mpr hdMax)]
    exact Nat.cast_lt.mpr hdeg
  have hneg : θ * (1 - normDeg G dMax v) < 0 :=
    mul_neg_of_pos_of_neg hθ (sub_neg.mpr h1lt)
  have hanr_lt : anr G A v < anr G (insert u A) v := by
    unfold anr
    have hdpos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (lt_trans hdMax hdeg)
    refine div_lt_div_of_pos_right ?_ hdpos
    have hcard : (G.neighborFinset v ∩ A).card < (G.neighborFinset v ∩ insert u A).card := by
      have heq : G.neighborFinset v ∩ insert u A = insert u (G.neighborFinset v ∩ A) := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hwN, rfl | hwA⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hwN, hwA⟩
        · rintro (rfl | ⟨hwN, hwA⟩)
          · exact ⟨huN, Or.inl rfl⟩
          · exact ⟨hwN, Or.inr hwA⟩
      rw [heq, Finset.card_insert_of_notMem (fun h ↦ huA (Finset.mem_inter.mp h).2)]
      exact Nat.lt_succ_self _
    exact Nat.cast_lt.mpr hcard
  have hmul :
      θ * (1 - normDeg G dMax v) * anr G (insert u A) v <
        θ * (1 - normDeg G dMax v) * anr G A v :=
    mul_lt_mul_of_neg_left hanr_lt hneg
  linarith

/-- `NSS_η` is monotone non-decreasing when a newly arrived hub is added to `assigned`. -/
theorem nss_mono_add_assigned (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    {A₁ A₂ : Finset V} (hsub : A₁ ⊆ A₂) (Q : Finset V) (v : V) :
    nss G η A₁ Q v ≤ nss G η A₂ Q v := by
  unfold nss
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hcard : ((G.neighborFinset v ∩ A₁).card : ℝ) ≤ ((G.neighborFinset v ∩ A₂).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hsub))
  linarith

/-- `NSS_η` is monotone non-decreasing when a newly arrived node is inserted into `buffered`
(`η ≥ 0`). -/
theorem nss_mono_add_buffered (G : SimpleGraph V) [DecidableRel G.Adj] {η : ℝ} (hη : 0 ≤ η)
    (A : Finset V) {Q₁ Q₂ : Finset V} (hsub : Q₁ ⊆ Q₂) (v : V) :
    nss G η A Q₁ v ≤ nss G η A Q₂ v := by
  unfold nss
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hcard : ((G.neighborFinset v ∩ Q₁).card : ℝ) ≤ ((G.neighborFinset v ∩ Q₂).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hsub))
  have hmul := mul_le_mul_of_nonneg_left hcard hη
  linarith

/-- `NSS_η` is monotone non-decreasing when a buffered node `u ∈ Q` is evicted into the active
batch/assigned set (moving from `Q` to `A`), provided `η ≤ 1` (since `1 - η ≥ 0`). -/
theorem nss_mono_evict_to_batch (G : SimpleGraph V) [DecidableRel G.Adj] {η : ℝ} (hη : η ≤ 1)
    {A Q : Finset V} (hdisj : Disjoint A Q) {u : V} (huQ : u ∈ Q) (v : V) :
    nss G η A Q v ≤ nss G η (insert u A) (Q.erase u) v := by
  unfold nss
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have huA : u ∉ A := Finset.disjoint_right.mp hdisj huQ
  by_cases huN : u ∈ G.neighborFinset v
  · have hA : G.neighborFinset v ∩ insert u A = insert u (G.neighborFinset v ∩ A) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hwN, rfl | hwA⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hwN, hwA⟩
      · rintro (rfl | ⟨hwN, hwA⟩)
        · exact ⟨huN, Or.inl rfl⟩
        · exact ⟨hwN, Or.inr hwA⟩
    have hQ : G.neighborFinset v ∩ Q.erase u = (G.neighborFinset v ∩ Q).erase u := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hwN, hne, hwQ⟩ ↦ ⟨hne, hwN, hwQ⟩, fun ⟨hne, hwN, hwQ⟩ ↦ ⟨hwN, hne, hwQ⟩⟩
    have hcardA : (G.neighborFinset v ∩ insert u A).card =
        (G.neighborFinset v ∩ A).card + 1 := by
      rw [hA, Finset.card_insert_of_notMem (fun h ↦ huA (Finset.mem_inter.mp h).2)]
    have huNQ : u ∈ G.neighborFinset v ∩ Q := Finset.mem_inter.mpr ⟨huN, huQ⟩
    have hcardQ : (G.neighborFinset v ∩ Q.erase u).card + 1 =
        (G.neighborFinset v ∩ Q).card := by
      rw [hQ, Finset.card_erase_add_one huNQ]
    have hA_R : ((G.neighborFinset v ∩ insert u A).card : ℝ) =
        ((G.neighborFinset v ∩ A).card : ℝ) + 1 := by exact_mod_cast hcardA
    have hQ_R : ((G.neighborFinset v ∩ Q.erase u).card : ℝ) =
        ((G.neighborFinset v ∩ Q).card : ℝ) - 1 := by
      have : ((G.neighborFinset v ∩ Q.erase u).card : ℝ) + 1 =
          ((G.neighborFinset v ∩ Q).card : ℝ) := by exact_mod_cast hcardQ
      linarith
    rw [hA_R, hQ_R]
    linarith
  · have hA : G.neighborFinset v ∩ insert u A = G.neighborFinset v ∩ A := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hwN, h⟩ ↦ ⟨hwN, h.resolve_left (fun hw ↦ huN (hw ▸ hwN))⟩,
        fun ⟨hwN, hwA⟩ ↦ ⟨hwN, Or.inr hwA⟩⟩
    have hQ : G.neighborFinset v ∩ Q.erase u = G.neighborFinset v ∩ Q := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hwN, _, hwQ⟩ ↦ ⟨hwN, hwQ⟩,
        fun ⟨hwN, hwQ⟩ ↦ ⟨hwN, fun hw ↦ huN (hw ▸ hwN), hwQ⟩⟩
    rw [hA, hQ]

/-- `CMS` is monotone non-decreasing under any monotone extension of a partial block assignment. -/
theorem cms_mono (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {assign₁ assign₂ : V → Option (Fin k)}
    (hext : ∀ u p, assign₁ u = some p → assign₂ u = some p) (v : V) :
    cms G assign₁ v ≤ cms G assign₂ v := by
  unfold cms
  split_ifs with hk
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    refine le_trans ?_ (Finset.le_sup' (f := fun q : Fin k ↦
      ((G.neighborFinset v ∩ partialBlock assign₂ q).card : ℝ) / (G.degree v : ℝ))
      (Finset.mem_univ p))
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_))
      (Nat.cast_nonneg _)
    refine Finset.inter_subset_inter_left fun u hu ↦ ?_
    exact mem_partialBlock.mpr (hext u p (mem_partialBlock.mp hu))
  · exact le_refl 0

/-! ### Qualitative Decoupling of HAA vs CBS (§3.3, `main.tex:396-399`) -/

/-- The increment of `HAA(v)` when assigned neighbors grow from `A₁` to `A₂` is scaled by
`θ · (1 - d̂(v))`, decreasing linearly with normalized degree `d̂(v)`. -/
theorem haa_sub_haa (G : SimpleGraph V) [DecidableRel G.Adj] (dMax : ℕ) (β θ : ℝ)
    (A₁ A₂ : Finset V) (v : V) :
    haa G dMax β θ A₂ v - haa G dMax β θ A₁ v =
      θ * (1 - normDeg G dMax v) * (anr G A₂ v - anr G A₁ v) := by
  unfold haa
  ring

/-- By contrast, the increment of `CBS(v)` is scaled by the constant `θ` independent of degree. -/
theorem cbs_sub_cbs (G : SimpleGraph V) [DecidableRel G.Adj] (dMax : ℕ) (θ : ℝ)
    (A₁ A₂ : Finset V) (v : V) :
    cbs G dMax θ A₂ v - cbs G dMax θ A₁ v = θ * (anr G A₂ v - anr G A₁ v) := by
  unfold cbs
  ring

/-- At the hub boundary `d(v) = D_max` (`D_max > 0`), `HAA(v) = 1` regardless of `ANR(v)`
(prioritizing hubs even when `ANR(v) = 0`, `main.tex:398`). -/
theorem haa_at_hub_threshold (G : SimpleGraph V) [DecidableRel G.Adj] {dMax : ℕ}
    (hdMax : 0 < dMax) (β θ : ℝ) (assigned : Finset V) {v : V} (hdeg : G.degree v = dMax) :
    haa G dMax β θ assigned v = 1 := by
  unfold haa normDeg
  rw [hdeg, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdMax)), Real.one_rpow, sub_self,
    mul_zero, zero_mul, add_zero]

/-- On every buffered node (`d(v) ≤ D_max`, `β ≥ 1`, `θ ≥ 0`), `HAA(v) ≤ CBS(v)`. -/
theorem haa_le_cbs (G : SimpleGraph V) [DecidableRel G.Adj] {dMax : ℕ} {β θ : ℝ}
    (hβ : 1 ≤ β) (hθ : 0 ≤ θ) (assigned : Finset V) {v : V} (hd : G.degree v ≤ dMax) :
    haa G dMax β θ assigned v ≤ cbs G dMax θ assigned v := by
  unfold haa cbs
  set x := normDeg G dMax v
  have hx0 : 0 ≤ x := normDeg_nonneg G dMax v
  have hx1 : x ≤ 1 := normDeg_le_one G hd
  have hpow : x ^ β ≤ x := by
    calc x ^ β ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 zero_le_one hβ
      _ = x := Real.rpow_one x
  have hsub : 1 - x ≤ 1 := by linarith
  have h2 : θ * (1 - x) * anr G assigned v ≤ θ * anr G assigned v := by
    calc θ * (1 - x) * anr G assigned v
        ≤ θ * 1 * anr G assigned v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hθ)
            (anr_nonneg G assigned v)
      _ = θ * anr G assigned v := by rw [mul_one]
  linarith

end ScoreDefinitions

/-! ### Section 3.2: Score Discretization and Monotonicity -/

/-- Discretized bucket index `idx(v) = min {round(s(v) · discFactor), B - 1}` mapping a real
buffer score into `{0, …, B - 1}` (Algorithm 2, `main.tex:285`, and Section 3.2,
`main.tex:320`). -/
noncomputable def discretizeScore (B : ℕ) (hB : 0 < B) (discFactor score : ℝ) : Fin B :=
  ⟨min (round (score * discFactor)).toNat (B - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hB Nat.one_pos)⟩

/-- Value of the discretized bucket index. -/
theorem discretizeScore_val (B : ℕ) (hB : 0 < B) (discFactor score : ℝ) :
    (discretizeScore B hB discFactor score).val =
      min (round (score * discFactor)).toNat (B - 1) := by
  simp only [discretizeScore]

/-- Discretization preserves score ordering: for `discFactor ≥ 0`, `s₁ ≤ s₂` implies
`discretizeScore B hB discFactor s₁ ≤ discretizeScore B hB discFactor s₂`.
Combined with score monotonicity (`anr_mono`, `cbs_mono`, `haa_mono`, `nss_mono_*`, `cms_mono`),
this shows every priority-queue update in Algorithm 1 satisfies `b_old ≤ b_new` (`main.tex:323`). -/
theorem discretizeScore_mono {B : ℕ} (hB : 0 < B) {discFactor s₁ s₂ : ℝ}
    (hdisc : 0 ≤ discFactor) (hs : s₁ ≤ s₂) :
    discretizeScore B hB discFactor s₁ ≤ discretizeScore B hB discFactor s₂ := by
  rw [Fin.le_def, discretizeScore_val, discretizeScore_val]
  refine min_le_min_right (B - 1) ?_
  have hmul : s₁ * discFactor ≤ s₂ * discFactor := mul_le_mul_of_nonneg_right hs hdisc
  have hround : round (s₁ * discFactor) ≤ round (s₂ * discFactor) := by
    rw [round_eq, round_eq]
    exact Int.floor_mono (by linarith)
  exact Int.toNat_le_toNat hround

attribute [nolint defsWithUnderscore] fennelScore fennelAssign normDeg anr cbs haa nss cms
  discretizeScore

end Papers.arxiv_2602_21248
