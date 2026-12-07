module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu, "A
   (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates", arXiv:2510.16336,
   https://arxiv.org/abs/2510.16336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Papers.arxiv_2510_16336.Defs
import CslibFrontier.Algorithms.Karger.Graph
import CslibFrontier.Algorithms.Lean.Karger.Contraction
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Foundations.Combinatorics.WeightedCut.Blocks
import CslibFrontier.Foundations.Combinatorics.WeightedCut.Contraction
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Karger–Stein 2-Approximate Minimum Cut Counting Bound

Proves the 2-approximate minimum cut bound used in Claims 3.2 and 3.3 of `arXiv:2510.16336`
(`main.tex:420-422`, citing Karger & Stein 1996):

* Any connected multigraph `W₀ : Fin n → Fin n → ℕ` (`0 < minCut W₀`) has at most `16 * n ^ 4`
  non-trivial cuts of weight at most `2 * minCut W₀` (`card_twoApproxMinCuts_le`).
* Consequently, any `c`-edge-connected simple graph `G : SimpleGraph (Fin n)` (`0 < c`) has at
  most `16 * n ^ 4` non-trivial cuts with fewer than `2 * c` crossing edges
  (`card_smallCuts_le_sixteen_mul_pow_four`).

The proof extends `CslibFrontier.Algorithms.Lean.Karger.Contraction` and
`CslibFrontier.Algorithms.Lean.Karger.MinCutCount` by running Karger's contraction algorithm down
to `4` supervertices and selecting a uniformly random subset of those `4` supervertices: each
fixed 2-approximate minimum cut survives contraction with probability at least `24 / fall4 n` and
is therefore hit with probability at least `24 / (16 * fall4 n)`, yielding at most
`16 * n ^ 4` such cuts.
-/

public section

namespace Papers.arxiv_2510_16336

open scoped ENNReal
open Cslib.WeightedCut Cslib.Algorithms.Karger Cslib.Algorithms.Lean.Karger

/-- Falling factorial `n * (n - 1) * (n - 2) * (n - 3)`. -/
private def fall4 (n : ℕ) : ℕ :=
  n * (n - 1) * (n - 2) * (n - 3)

private theorem fall4_pos {n : ℕ} (hn : 4 ≤ n) : 0 < fall4 n := by
  unfold fall4
  have h1 : 0 < n := by omega
  have h2 : 0 < n - 1 := by omega
  have h3 : 0 < n - 2 := by omega
  have h4 : 0 < n - 3 := by omega
  positivity

private theorem fall4_le_pow_four (n : ℕ) : fall4 n ≤ n ^ 4 := by
  unfold fall4
  have h1 : n - 1 ≤ n := Nat.sub_le n 1
  have h2 : n - 2 ≤ n := Nat.sub_le n 2
  have h3 : n - 3 ≤ n := Nat.sub_le n 3
  calc n * (n - 1) * (n - 2) * (n - 3)
      ≤ n * n * n * n := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3
    _ = n ^ 4 := by ring

/-- One-step survival probability bound for a 2-approximate min-cut: if `4 ≤ k`,
`0 < totalDoubledWeight W`, and `k * cutWeight W B ≤ 2 * totalDoubledWeight W`, then a uniform
sample `r : Fin (totalDoubledWeight W)` avoids crossing `B` with probability at least `(k - 4) / k`.
-/
private theorem step_survival_prob_ge_two_approx {k : ℕ} (hk : 4 ≤ k) {W : Fin k → Fin k → ℕ}
    (hW : IsMultigraph W) {B : Finset (Fin k)} (hS : 0 < totalDoubledWeight W)
    [Nonempty (Fin (totalDoubledWeight W))]
    (hdeg : k * cutWeight W B ≤ 2 * totalDoubledWeight W) :
    ((k - 4 : ℕ) : ℝ≥0∞) / k ≤
      (Cslib.Probability.PMF.uniformOfFintype (Fin (totalDoubledWeight W))).toOuterMeasure
        {r | SampleSurvives W B r} := by
  let S := totalDoubledWeight W
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hcard :
      (Finset.univ.filter (· ∈ ({r : Fin S | SampleSurvives W B r} : Set (Fin S)))).card =
        S - 2 * cutWeight W B := surviving_card_eq hW B
  rw [hcard, Fintype.card_fin, ← div_eq_mul_inv]
  have h2 : 2 * cutWeight W B ≤ S := by
    have h4 : 4 * cutWeight W B ≤ k * cutWeight W B := Nat.mul_le_mul_right _ hk
    omega
  have hnat : (k - 4) * S ≤ k * (S - 2 * cutWeight W B) := by
    zify [hk, h2]
    nlinarith
  exact (ENNReal.natCast_div_le_natCast_div_iff (by omega) hS.ne').mpr
    (hnat.trans_eq (Nat.mul_comm _ _))

/-- Telescoping step for 2-approximate min-cut survival from `m + 1` down to `4` supervertices
(`4 ≤ m`). -/
private theorem telescope_survival_step_four {m : ℕ} (hm : 4 ≤ m) :
    (((m - 3 : ℕ) : ℝ≥0∞) / (m + 1 : ℕ)) * ((24 : ℝ≥0∞) / (fall4 m : ℕ)) =
      (24 : ℝ≥0∞) / (fall4 (m + 1) : ℕ) := by
  have h1 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((fall4 m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (fall4_pos hm).ne'
  have h3 : ((m - 3 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : (m - 3) * fall4 (m + 1) = (m + 1) * fall4 m := by
    unfold fall4
    have ha : m + 1 - 1 = m := by omega
    have hb : m + 1 - 2 = m - 1 := by omega
    have hc : m + 1 - 3 = m - 2 := by omega
    rw [ha, hb, hc]
    ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) * (fall4 m : ℕ) =
      ((m - 3 : ℕ) : ℝ≥0∞) * (fall4 (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
    ← ENNReal.mul_inv (Or.inl h1) (Or.inl (ENNReal.natCast_ne_top _)),
    ← div_eq_mul_inv, hcast, ENNReal.mul_div_mul_left _ _ h3 (ENNReal.natCast_ne_top _)]

/-- Survival predicate for contracting down to `4` supervertices. -/
private def TrackedSurvivesFour {n : ℕ} (W₀ : Fin n → Fin n → ℕ) (C : Finset (Fin n))
    (G : TrackedGraph n) : Prop :=
  ∃ (W : Fin 4 → Fin 4 → ℕ) (part : Fin n → Fin 4) (B : Finset (Fin 4)),
    G = ⟨4, W, fun i ↦ pullbackCut part {i}⟩ ∧ IsContractionOf W₀ part W ∧
      pullbackCut part B = C

/-- Survival probability of a fixed 2-approximate minimum cut under `s` contractions from `4 + s`
down to `4` supervertices. -/
private theorem trackedSurvives_contractTimes_two_approx {n : ℕ} {W₀ : Fin n → Fin n → ℕ}
    (hmin : 0 < minCut W₀) (s : ℕ) {W : Fin (4 + s) → Fin (4 + s) → ℕ}
    {part : Fin n → Fin (4 + s)} (hC : IsContractionOf W₀ part W) {B : Finset (Fin (4 + s))}
    (hB : IsNonTrivialCut B) (hBapprox : cutWeight W₀ (pullbackCut part B) ≤ 2 * minCut W₀) :
    (24 : ℝ≥0∞) / ((fall4 (4 + s) : ℕ) : ℝ≥0∞) ≤
      ((trackedSpec n).toRandomized.withCoins.run (contractTimes s)
        ⟨4 + s, W, fun i ↦ pullbackCut part {i}⟩).toOuterMeasure
        {x | TrackedSurvivesFour W₀ (pullbackCut part B) x.2} := by
  induction s with
  | zero =>
    have h24 : fall4 (4 + 0) = 24 := by decide
    rw [h24]
    change (24 : ℝ≥0∞) / ((24 : ℕ) : ℝ≥0∞) ≤
      (PMF.pure ((), (⟨4, W, fun i ↦ pullbackCut part {i}⟩ : TrackedGraph n))).toOuterMeasure _
    rw [Nat.cast_ofNat, ENNReal.div_self (by norm_num) (by norm_num),
      PMF.toOuterMeasure_pure_apply, ite_eq_left ⟨W, part, B, rfl, hC, rfl⟩]
  | succ s ih =>
    have hcard : 2 ≤ Fintype.card (Fin (4 + s + 1)) := by rw [Fintype.card_fin]; omega
    have hminW : minCut W₀ ≤ minCut W := minCut_le_of_isContractionOf hcard hC
    have hS : 0 < totalDoubledWeight W :=
      totalDoubledWeight_pos_of_minCut_pos hcard hC.multigraph (lt_of_lt_of_le hmin hminW)
    change _ ≤ ((trackedSpec n).toRandomized.withCoins.run
      (contractStep >>= fun _ ↦ contractTimes s)
      ⟨4 + s + 1, W, fun i ↦ pullbackCut part {i}⟩).toOuterMeasure _
    rw [run_tracked_contractStep_bind (m := 4 + s) _ W _ hS.ne']
    have htel := telescope_survival_step_four (m := 4 + s) (by omega)
    have hadd : 4 + (s + 1) = (4 + s) + 1 := by omega
    conv_lhs => rw [hadd, ← htel]
    let castFin : Fin (totalDoubledWeight W - 1 + 1) ≃ Fin (totalDoubledWeight W) :=
      finCongr (by omega)
    have hdeg : (4 + s + 1) * cutWeight W B ≤ 2 * totalDoubledWeight W := by
      have hcw : cutWeight W B ≤ 2 * minCut W := by
        rw [← cutWeight_pullbackCut hC B]
        exact hBapprox.trans (Nat.mul_le_mul_left 2 hminW)
      have hmul : (4 + s + 1) * minCut W ≤ totalDoubledWeight W := by
        simpa only [Fintype.card_fin] using mul_minCut_le_totalDoubledWeight hcard hC.multigraph
      calc (4 + s + 1) * cutWeight W B
          ≤ (4 + s + 1) * (2 * minCut W) := Nat.mul_le_mul_left _ hcw
        _ = 2 * ((4 + s + 1) * minCut W) := by ring
        _ ≤ 2 * totalDoubledWeight W := Nat.mul_le_mul_left 2 hmul
    have hstep : (((4 + s - 3 : ℕ) : ℝ≥0∞) / (4 + s + 1 : ℕ)) ≤
        (Cslib.ProbComp.unifOracle (totalDoubledWeight W - 1)).toOuterMeasure
          {r | SampleSurvives W B (castFin r)} := by
      have : Nonempty (Fin (totalDoubledWeight W)) := ⟨⟨0, hS⟩⟩
      have h := step_survival_prob_ge_two_approx (k := 4 + s + 1) (by omega) hC.multigraph hS hdeg
      have hsub : 4 + s + 1 - 4 = 4 + s - 3 := by omega
      rw [hsub] at h
      rwa [← Cslib.Probability.PMF.uniformOfFintype_map_equiv castFin,
        PMF.toOuterMeasure_map_apply] at h
    refine Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal _ _ _ _ hstep fun r _ hr ↦ ?_
    obtain ⟨u, v, hsamp, hsame⟩ := hr
    have hsamp : IsSampledPair W r u v := hsamp
    have huv : u ≠ v := isSampledPair_ne hC.multigraph hsamp
    have hpb := pullbackCut_contractCut part huv hsame
    have hnt : IsNonTrivialCut (contractCut v B) :=
      isNonTrivialCut_of_pullbackCut _ (hpb ▸ isNonTrivialCut_pullbackCut hC.surj hB)
    rw [sampledPair_eq hsamp, contractTracked_fin]
    have hgraph : (⟨4 + s, contractMatrix W u v,
        contractBlocks (fun i ↦ pullbackCut part {i}) u v⟩ : TrackedGraph n) =
        ⟨4 + s, contractMatrix W u v, fun i ↦ pullbackCut (contractPart part u v huv) {i}⟩ := by
      congr 1
      exact contractBlocks_pullbackCut part huv
    rw [hgraph, ← hpb]
    exact ih (isContractionOf_contract hC huv) hnt (hpb ▸ hBapprox)

/-- Cut distribution obtained by contracting `n` vertices down to `4` supervertices and selecting a
uniformly random subset `B : Finset (Fin 4)` of the `4` supervertices. -/
private noncomputable def fourVertexCutLaw {n : ℕ} (W₀ : Fin n → Fin n → ℕ) :
    PMF (Finset (Fin n)) :=
  ((trackedSpec n).toRandomized.withCoins.run (contractTimes (n - 4))
    ⟨n, W₀, fun i ↦ pullbackCut id {i}⟩).bind fun x ↦
      (Cslib.Probability.PMF.uniformOfFintype (Finset (Fin 4))).map fun B ↦
        if h : x.2.size = 4 then
          B.biUnion fun i ↦ x.2.blocks (Fin.cast h.symm i)
        else ∅

/-- On a connected multigraph on `n ≥ 4` vertices, `fourVertexCutLaw W₀` hits every fixed
2-approximate minimum cut `C` with probability at least `(24 / fall4 n) * (1 / 16)`. -/
private theorem fourVertexCutLaw_ge_of_two_approx {n : ℕ} (hn : 4 ≤ n)
    {W₀ : Fin n → Fin n → ℕ} (hW₀ : IsMultigraph W₀) (hmin : 0 < minCut W₀)
    {C : Finset (Fin n)} (hC : IsNonTrivialCut C) (hCapprox : cutWeight W₀ C ≤ 2 * minCut W₀) :
    ((24 : ℝ≥0∞) / ((fall4 n : ℕ) : ℝ≥0∞)) * ((1 : ℝ≥0∞) / 16) ≤
      fourVertexCutLaw W₀ C := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, n = 4 + s := ⟨n - 4, by omega⟩
  have hsurv := pullbackCut_id C ▸ trackedSurvives_contractTimes_two_approx hmin s
    (isContractionOf_id hW₀) (B := C) hC (by rw [pullbackCut_id]; exact hCapprox)
  have hsub : 4 + s - 4 = s := by omega
  have hsingleton : fourVertexCutLaw W₀ C =
      (fourVertexCutLaw W₀).toOuterMeasure {C} := by
    simp
  rw [hsingleton, fourVertexCutLaw, hsub]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal _ _ _ _ hsurv fun x _ hx ↦ ?_
  obtain ⟨W', part', B', hx_eq, -, hpb⟩ := hx
  rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hmem : B' ∈ Finset.univ.filter (fun B : Finset (Fin 4) ↦
      (if h : x.2.size = 4 then
          B.biUnion fun i ↦ x.2.blocks (Fin.cast h.symm i)
        else ∅) ∈ ({C} : Set (Finset (Fin (4 + s))))) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Set.mem_singleton_iff]
    rw [hx_eq]
    dsimp only
    rw [dite_eq_left rfl]
    ext v
    simp only [Finset.mem_biUnion, Fin.cast_refl, id_eq, mem_pullbackCut, Finset.mem_singleton]
    rw [← hpb, mem_pullbackCut]
    exact ⟨fun ⟨i, hi, hv⟩ ↦ hv ▸ hi, fun hv ↦ ⟨part' v, hv, rfl⟩⟩
  have hcard_ge : (1 : ℕ) ≤
      (Finset.univ.filter (fun B : Finset (Fin 4) ↦
        B ∈ (fun B : Finset (Fin 4) ↦ if h : x.2.size = 4 then
            B.biUnion fun i ↦ x.2.blocks (Fin.cast h.symm i)
          else ∅) ⁻¹' ({C} : Set (Finset (Fin (4 + s)))))).card := by
    refine Finset.one_le_card.mpr ⟨B', ?_⟩
    simpa [Set.mem_preimage] using hmem
  have h16 : (Fintype.card (Finset (Fin 4)) : ℝ≥0∞) = 16 := by
    rw [Fintype.card_finset, Fintype.card_fin]; norm_num
  rw [h16, ← div_eq_mul_inv]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcard_ge) 16

/-- **Karger–Stein 2-approximate minimum cut count bound** (`main.tex:421-422`, Karger–Stein 1996):
a connected multigraph `W₀ : Fin n → Fin n → ℕ` (`0 < minCut W₀`) has at most `16 * n ^ 4`
non-trivial cuts of weight at most `2 * minCut W₀`. -/
theorem card_twoApproxMinCuts_le {n : ℕ} {W₀ : Fin n → Fin n → ℕ}
    (hW₀ : IsMultigraph W₀) (hmin : 0 < minCut W₀) :
    (Finset.univ.filter fun C : Finset (Fin n) ↦
      C.Nonempty ∧ C ≠ Finset.univ ∧ cutWeight W₀ C ≤ 2 * minCut W₀).card ≤ 16 * n ^ 4 := by
  classical
  set F := Finset.univ.filter fun C : Finset (Fin n) ↦
    C.Nonempty ∧ C ≠ Finset.univ ∧ cutWeight W₀ C ≤ 2 * minCut W₀
  by_cases hn4 : 4 ≤ n
  · have hpoint : ∀ C ∈ F, ((24 : ℝ≥0∞) / ((fall4 n : ℕ) : ℝ≥0∞)) * ((1 : ℝ≥0∞) / 16) ≤
        fourVertexCutLaw W₀ C := by
      intro C hC
      obtain ⟨-, hne, hnu, hcw⟩ := Finset.mem_filter.mp hC
      exact fourVertexCutLaw_ge_of_two_approx hn4 hW₀ hmin ⟨hne, hnu⟩ hcw
    have hsum : ∑ C ∈ F, fourVertexCutLaw W₀ C ≤ 1 := by
      calc ∑ C ∈ F, fourVertexCutLaw W₀ C ≤ ∑' C, fourVertexCutLaw W₀ C := sum_le_tsum F
        _ = 1 := PMF.tsum_coe _
    have hle : (F.card : ℝ≥0∞) *
        (((24 : ℝ≥0∞) / ((fall4 n : ℕ) : ℝ≥0∞)) * ((1 : ℝ≥0∞) / 16)) ≤ 1 := by
      calc (F.card : ℝ≥0∞) * (((24 : ℝ≥0∞) / ((fall4 n : ℕ) : ℝ≥0∞)) * ((1 : ℝ≥0∞) / 16))
          = ∑ _C ∈ F, ((24 : ℝ≥0∞) / ((fall4 n : ℕ) : ℝ≥0∞)) * ((1 : ℝ≥0∞) / 16) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ C ∈ F, fourVertexCutLaw W₀ C := Finset.sum_le_sum hpoint
        _ ≤ 1 := hsum
    have hprod : (((24 : ℝ≥0∞) / ((fall4 n : ℕ) : ℝ≥0∞)) * ((1 : ℝ≥0∞) / 16)) =
        (24 : ℝ≥0∞) / ((fall4 n * 16 : ℕ) : ℝ≥0∞) := by
      have hfne : ((fall4 n : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (fall4_pos hn4).ne'
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm, mul_one,
        ← ENNReal.mul_inv (Or.inl hfne) (Or.inl (ENNReal.natCast_ne_top _)),
        ← div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat]
    rw [hprod, ← mul_div_assoc] at hle
    have hpos : ((fall4 n * 16 : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (fall4_pos hn4) (by norm_num)).ne'
    rw [ENNReal.div_le_iff hpos (ENNReal.natCast_ne_top _), one_mul] at hle
    have hnat : F.card * 24 ≤ fall4 n * 16 := by
      have hcast : ((F.card * 24 : ℕ) : ℝ≥0∞) ≤ ((fall4 n * 16 : ℕ) : ℝ≥0∞) := by
        simpa [Nat.cast_mul] using hle
      exact_mod_cast hcast
    have hfall := fall4_le_pow_four n
    omega
  · by_cases hn0 : n = 0
    · subst hn0
      have hempty : F = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro C _ ⟨⟨x, _⟩, _, _⟩
        exact Fin.elim0 x
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hcard : F.card ≤ 2 ^ n := by
        calc F.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_filter_le _ _
          _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      have hsmall : 2 ^ n ≤ 16 * n ^ 4 := by
        have hn1 : 1 ≤ n := by omega
        have hn3 : n ≤ 3 := by omega
        interval_cases n <;> norm_num
      exact hcard.trans hsmall

/-- Specialization to `SimpleGraph (Fin n)` (`main.tex:420-422`): if `G` is `c`-edge-connected with
`0 < c`, then there are at most `16 * n ^ 4` non-trivial cuts `S` of `G` with
`(cutEdges G S).card < 2 * c` (and indeed at most `16 * n ^ 4` with `(cutEdges G S).card ≤ 2 * c`).
-/
theorem card_smallCuts_le_sixteen_mul_pow_four {n c : ℕ} (hc : 0 < c)
    (G : SimpleGraph (Fin n)) (hconn : G.IsEdgeConnected c) :
    (Finset.univ.filter fun S : Finset (Fin n) ↦
      S.Nonempty ∧ S ≠ Finset.univ ∧ (cutEdges G S).card < 2 * c).card ≤ 16 * n ^ 4 := by
  classical
  by_cases hn2 : 2 ≤ n
  · have hmin_ge : c ≤ minCut (adjWeight G) := (isEdgeConnected_iff_le_minCut hn2 G).mp hconn
    have hmin_pos : 0 < minCut (adjWeight G) := lt_of_lt_of_le hc hmin_ge
    have hsub :
        (Finset.univ.filter fun S : Finset (Fin n) ↦
          S.Nonempty ∧ S ≠ Finset.univ ∧ (cutEdges G S).card < 2 * c) ⊆
        (Finset.univ.filter fun S : Finset (Fin n) ↦
          S.Nonempty ∧ S ≠ Finset.univ ∧ cutWeight (adjWeight G) S ≤ 2 * minCut (adjWeight G)) := by
      intro S hS
      obtain ⟨-, hne, hnu, hlt⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnu, ?_⟩
      rw [← card_cutEdges_eq_cutWeight]
      omega
    exact (Finset.card_le_card hsub).trans
      (card_twoApproxMinCuts_le (isMultigraph_adjWeight G) hmin_pos)
  · have hempty :
        (Finset.univ.filter fun S : Finset (Fin n) ↦
          S.Nonempty ∧ S ≠ Finset.univ ∧ (cutEdges G S).card < 2 * c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _ ⟨hne, hnu, _⟩
      have hcard := (isNonTrivialCut_iff_card S).mp ⟨hne, hnu⟩
      rw [Fintype.card_fin] at hcard
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

end Papers.arxiv_2510_16336
