module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhou Hu, Harpreet S. Dhillon, R. Michael
   Buehrer, "Foundations of Vision-Based Localization: A New Approach to Localizability Analysis
   Using Stochastic Geometry", arXiv:2409.09525 (v1), https://arxiv.org/abs/2409.09525. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09525.RangeVectors

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Lattice
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Section VI: Range-Set Localizability Analysis (`arXiv:2409.09525v1`)

This module formalizes Section VI (*Case 3: Set of Ranges*, `\label{sec:case3}`) of
`arXiv:2409.09525v1`:

- **Range permutations & distances (`\label{def:C3-vec-dist}`, `\label{def:C3-set-dist}`)**:
  `permRangeSet`, `finite_permRangeSet`, `ncard_permRangeSet_of_injOn`, `rangeTupleDist`,
  `rangeSetMatchingDist`, extended `EReal`-valued `rangePermVecDist` and `rangePermSetDist`
  (`rangePermSetDist_eq_iInf`, `rangePermSetDist_le_coe_iff`), `noisyRangePermSet` (with
  additive-noise equivalence `mem_noisyRangePermSet_iff_exists_add`), `rangeSetOverlap`, and
  set-disjointness equivalence `localizabilityProb_noisyRangePermSet_eq`.
- **Planar annuli & conditional bounds (`\label{lem9}`–`\label{lem12}`)**:
  `planarAnnulus`, `prob_rangeSetOverlap_eq`, repaired & interior Lemma 10
  (`prob_rangeSetOverlap_ge_repaired`, `prob_rangeSetOverlap_ge_literal_of_interior`),
  counterexample `not_prob_rangeSetOverlap_ge_literal`, Lemma 11
  (`prob_rangeSetOverlap_le_repaired`, `prob_rangeSetOverlap_le_literal`), and repaired Lemma 12
  both on `uniformDiskRadiusLaw dv` and on `cond (landmarkPPP lam) {ω | visibleCount dv x ω = k}`
  (`integral_volume_planarAnnulus_inter_ball_eq`,
  `integral_cond_volume_planarAnnulus_inter_ball_of_le`) plus Erratum 4 counterexamples.
- **Theorem 3, Section VI Remark, & high-noise collapse (`\label{the3}`)**:
  `localizabilityProb_rangeSet_le_repaired`, `localizabilityProb_rangeSet_ge_repaired`,
  `localizabilityProb_rangeSet_eq_of_le`, `localizabilityProb_rangeSet_le_orderedRange`, and
  Erratum 5 counterexamples (`not_localizabilityProb_rangeSet_ge_literal_rhs`,
  `not_localizabilityProb_rangeSet_le_literal_lhs`).
-/

public section

noncomputable section

open ENNReal (ofReal)
open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open Real (besselI exp sqrt)
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2409_09525

private abbrev Cfg := PointConfig PlanarPoint
private abbrev pat0 (dv : ℝ) := landmarkPattern dv 0
private abbrev pppProd (lam : ℝ≥0) := (landmarkPPP lam).prod (landmarkPPP lam)
private abbrev unifPi (dv : ℝ) (k : ℕ) := Measure.pi fun _ : Fin k ↦ uniformDisk dv
private abbrev pTerm (lam : ℝ≥0) (dv : ℝ) (k : ℕ) : ℝ :=
  exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ k / (k.factorial : ℝ)

private lemma pTerm_nonneg (lam : ℝ≥0) (dv : ℝ) (k : ℕ) : 0 ≤ pTerm lam dv k :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (meanVisibleCount_nonneg lam dv) _))
    (Nat.cast_nonneg _)

private alias m_csn_pat := measurable_clockSortedNorms_landmarkPattern
private alias m_vc := measurable_visibleCount
private alias m_rip := measurable_rangeIntervalProb
private alias isProb_ud := isProbabilityMeasure_uniformDisk
private alias isProb_udr := isProbabilityMeasure_uniformDiskRadiusLaw

/-! ### 1. Range Permutations, `ℓ_∞` Matching Distance, Noisy Sets, and Overlap -/

/-- Family `S(D_x)` of all permutations of the visible landmark ranges of `s`. -/
def permRangeSet (s : Finset PlanarPoint) : Set (List ℝ) :=
  {u | u.Perm (clockSortedNorms s)}

@[simp, grind =]
theorem mem_permRangeSet {s : Finset PlanarPoint} {u : List ℝ} :
    u ∈ permRangeSet s ↔ u.Perm (clockSortedNorms s) := by
  unfold permRangeSet
  rfl

private abbrev snFn (s : Finset PlanarPoint) (i : Fin s.card) : ℝ :=
  (clockSortedNorms s)[i.1]'(i.2.trans_eq (length_clockSortedNorms s).symm)

private lemma ofFn_snFn (s : Finset PlanarPoint) : List.ofFn (snFn s) = clockSortedNorms s :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp [snFn]

private lemma perm_ofFn_real_iff {k : ℕ} {l : List ℝ} (g : Fin k → ℝ) :
    l.Perm (List.ofFn g) ↔ ∃ σ : Equiv.Perm (Fin k), l = List.ofFn (g ∘ σ) := by
  refine ⟨fun hp ↦ ?_, fun ⟨σ, h⟩ ↦ h ▸ σ.ofFn_comp_perm g⟩
  rcases Eq.mp (congrFun (congrFun (List.eq_map_comp_perm g) l) (List.finRange k)).symm
    (by rwa [← List.ofFn_eq_map]) with ⟨idx, rfl, hidx⟩
  have hlen : idx.length = k := hidx.length_eq.trans List.length_finRange
  have hnd : idx.Nodup := hidx.nodup_iff.mpr (List.nodup_finRange k)
  exact ⟨Equiv.ofBijective (fun i : Fin k ↦ idx[i.1]'(i.2.trans_eq hlen.symm))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hij ↦ Fin.ext (hnd.getElem_inj_iff.mp hij), by simp⟩),
    List.ext_getElem (by simp [hlen]) (by simp)⟩

private lemma permRangeSet_eq_range (s : Finset PlanarPoint) :
    permRangeSet s = Set.range (fun σ : Equiv.Perm (Fin s.card) ↦ List.ofFn (snFn s ∘ σ)) := by
  ext u
  rw [mem_permRangeSet, ← ofFn_snFn s, perm_ofFn_real_iff]
  simp [eq_comm]

/-- Finiteness of `permRangeSet s` (`S(D_x)`). -/
theorem finite_permRangeSet (s : Finset PlanarPoint) : (permRangeSet s).Finite := by
  rw [permRangeSet_eq_range]
  exact Set.finite_range _

/-- When the visible landmarks in `s` have pairwise distinct distances from the origin,
`|S(D_x)| = |s|!` (Section VI, line 818). -/
theorem ncard_permRangeSet_of_injOn {s : Finset PlanarPoint}
    (hinj : Set.InjOn (‖·‖ : PlanarPoint → ℝ) (s : Set PlanarPoint)) :
    (permRangeSet s).ncard = s.card.factorial := by
  have hsn_inj : Injective (snFn s) := by
    have hnd_pts : (clockSortedPoints s).Nodup := nodup_clockSortedPoints s
    have hnd_norms : (clockSortedNorms s).Nodup := by
      rw [clockSortedNorms_def, List.nodup_map_iff_inj_on hnd_pts]
      intro p hp q hq heq
      exact hinj (mem_clockSortedPoints.mp hp) (mem_clockSortedPoints.mp hq) heq
    exact List.nodup_ofFn.mp (by rwa [ofFn_snFn])
  have hmap_inj : Injective (fun σ : Equiv.Perm (Fin s.card) ↦ List.ofFn (snFn s ∘ σ)) := by
    intro σ₁ σ₂ heq
    have hfn : snFn s ∘ σ₁ = snFn s ∘ σ₂ := List.ofFn_injective heq
    exact Equiv.ext fun i ↦ hsn_inj (congrFun hfn i)
  rw [permRangeSet_eq_range, Set.ncard_range_of_injective hmap_inj, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Coordinatewise `ℓ_∞` distance `max_i |u_i - v_i|` on range lists (`\label{def:C3-vec-dist}`). -/
def rangeTupleDist (u v : List ℝ) : ℝ :=
  (List.zipWith (fun a b ↦ |a - b|) u v).foldr max 0

@[simp]
private lemma rangeTupleDist_nil_left (v : List ℝ) : rangeTupleDist [] v = 0 :=
  rfl

@[simp]
private lemma rangeTupleDist_nil_right (u : List ℝ) : rangeTupleDist u [] = 0 := by
  cases u
  · unfold rangeTupleDist
    rfl
  · unfold rangeTupleDist
    rfl

@[simp, grind =]
theorem rangeTupleDist_cons_cons (a b : ℝ) (u v : List ℝ) :
    rangeTupleDist (a :: u) (b :: v) = max |a - b| (rangeTupleDist u v) := by
  unfold rangeTupleDist
  rfl

theorem rangeTupleDist_nonneg (u v : List ℝ) : 0 ≤ rangeTupleDist u v := by
  unfold rangeTupleDist
  induction List.zipWith (fun a b ↦ |a - b|) u v with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_max_of_le_right ih

theorem rangeTupleDist_ofFn_le_iff {k : ℕ} {f g : Fin k → ℝ} {ε : ℝ} :
    rangeTupleDist (List.ofFn f) (List.ofFn g) ≤ ε ↔
      0 ≤ ε ∧ ∀ i : Fin k, |f i - g i| ≤ ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, rangeTupleDist_cons_cons, max_le_iff, ih]
    exact ⟨fun ⟨h0, hε, h⟩ ↦ ⟨hε, Fin.cases h0 fun j ↦ h j⟩,
      fun ⟨hε, h⟩ ↦ ⟨h 0, hε, fun j ↦ h j.succ⟩⟩

theorem rangeTupleDist_le_iff {u v : List ℝ} (h : u.length = v.length) {ε : ℝ} :
    rangeTupleDist u v ≤ ε ↔
      0 ≤ ε ∧ ∀ i : Fin u.length, |u[i.1] - v[i.1]'(i.2.trans_eq h)| ≤ ε := by
  have hv : (List.ofFn fun i : Fin u.length ↦ v[i.1]'(i.2.trans_eq h)) = v :=
    List.ext_getElem (by simp [h]) fun _ _ _ ↦ by simp
  conv_lhs => rw [← List.ofFn_getElem (xs := u), ← hv]
  exact rangeTupleDist_ofFn_le_iff

/-- Extended `ℓ_∞` range-permutation distance `Δ_v(u, v) ∈ ℝ ∪ {∞}` (`\label{def:C3-vec-dist}`),
equal to `⊤` (`∞`) when `u.length ≠ v.length`. -/
def rangePermVecDist (u v : List ℝ) : EReal :=
  if u.length = v.length then (rangeTupleDist u v : EReal) else ⊤

theorem rangePermVecDist_def (u v : List ℝ) :
    rangePermVecDist u v =
      if u.length = v.length then (rangeTupleDist u v : EReal) else ⊤ := by
  unfold rangePermVecDist
  rfl

/-- Permutation-matching distance `Δ_s` between range lists (`\label{def:C3-set-dist}`). -/
def rangeSetMatchingDist (u v : List ℝ) : ℝ :=
  if h : u.length = v.length then
    Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin u.length) ↦
      rangeTupleDist u (List.ofFn fun i : Fin u.length ↦ v[(σ i).1]'(h ▸ (σ i).2))
  else 0

theorem rangeSetMatchingDist_def (u v : List ℝ) :
    rangeSetMatchingDist u v =
      if h : u.length = v.length then
        Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin u.length) ↦
          rangeTupleDist u (List.ofFn fun i : Fin u.length ↦ v[(σ i).1]'(h ▸ (σ i).2))
      else 0 := by
  unfold rangeSetMatchingDist
  rfl

theorem rangeSetMatchingDist_nonneg (u v : List ℝ) : 0 ≤ rangeSetMatchingDist u v := by
  rw [rangeSetMatchingDist_def]
  split_ifs with h
  · exact Finset.le_inf' _ _ fun _ _ ↦ rangeTupleDist_nonneg _ _
  · exact le_rfl

theorem rangeSetMatchingDist_ofFn {k : ℕ} (f g : Fin k → ℝ) :
    rangeSetMatchingDist (List.ofFn f) (List.ofFn g) =
      Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin k) ↦
        rangeTupleDist (List.ofFn f) (List.ofFn (g ∘ σ)) := by
  have h {u v : List ℝ} (hu : u.length = k) (hv : v.length = k) :
      rangeSetMatchingDist u v =
        Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin k) ↦
          rangeTupleDist u (List.ofFn fun i : Fin k ↦ v[(σ i).1]'(hv ▸ (σ i).2)) := by
    subst hu
    unfold rangeSetMatchingDist
    simp [hv]
  rw [h List.length_ofFn List.length_ofFn]
  simp [comp_def]

theorem rangeSetMatchingDist_ofFn_le_iff {k : ℕ} {f g : Fin k → ℝ} {ε : ℝ} :
    rangeSetMatchingDist (List.ofFn f) (List.ofFn g) ≤ ε ↔
      0 ≤ ε ∧ ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, |f i - g (σ i)| ≤ ε := by
  simp only [rangeSetMatchingDist_ofFn, Finset.inf'_le_iff, Finset.mem_univ, true_and,
    rangeTupleDist_ofFn_le_iff]
  exact ⟨fun ⟨σ, hε, h⟩ ↦ ⟨hε, σ, h⟩, fun ⟨hε, σ, h⟩ ↦ ⟨σ, hε, h⟩⟩

theorem rangeSetMatchingDist_le_iff {u v : List ℝ} (h : u.length = v.length) {ε : ℝ} :
    rangeSetMatchingDist u v ≤ ε ↔
      0 ≤ ε ∧ ∃ σ : Equiv.Perm (Fin u.length), ∀ i : Fin u.length,
        |u[i.1] - v[(σ i).1]'((σ i).2.trans_eq h)| ≤ ε := by
  rw [rangeSetMatchingDist_def, dite_eq_left_of_eq_true (eq_true h), Finset.inf'_le_iff]
  simp only [Finset.mem_univ, true_and, rangeTupleDist_le_iff List.length_ofFn.symm,
    List.getElem_ofFn]
  exact ⟨fun ⟨σ, hε, hσ⟩ ↦ ⟨hε, σ, hσ⟩, fun ⟨hε, σ, hσ⟩ ↦ ⟨σ, hε, hσ⟩⟩

theorem rangeSetMatchingDist_le_iff_perm {u v : List ℝ} (h : u.length = v.length) {ε : ℝ} :
    rangeSetMatchingDist u v ≤ ε ↔
      ∃ v' : List ℝ, v'.Perm v ∧ rangeTupleDist u v' ≤ ε := by
  rw [rangeSetMatchingDist_le_iff h]
  let g : Fin u.length → ℝ := fun i ↦ v[i.1]'(i.2.trans_eq h)
  have hv : List.ofFn g = v := List.ext_getElem (by simp [h]) fun _ _ _ ↦ by simp [g]
  refine ⟨fun ⟨hε, σ, hσ⟩ ↦ ⟨List.ofFn (g ∘ σ), hv ▸ σ.ofFn_comp_perm g, ?_⟩,
    fun ⟨v', hv', hd⟩ ↦ ?_⟩
  · rw [rangeTupleDist_le_iff (by simp)]
    exact ⟨hε, fun i ↦ by simpa [g] using hσ i⟩
  · rcases (perm_ofFn_real_iff g).mp (hv ▸ hv') with ⟨σ, rfl⟩
    rcases (rangeTupleDist_le_iff (by simp)).mp hd with ⟨hε, hall⟩
    exact ⟨hε, σ, fun i ↦ by simpa [g] using hall i⟩

private lemma rsm_perm_right (u : List ℝ) {v₁ v₂ : List ℝ} (hv : v₁.Perm v₂) :
    rangeSetMatchingDist u v₁ = rangeSetMatchingDist u v₂ := by
  by_cases h : u.length = v₁.length
  · have hiff (ε : ℝ) : rangeSetMatchingDist u v₁ ≤ ε ↔ rangeSetMatchingDist u v₂ ≤ ε := by
      rw [rangeSetMatchingDist_le_iff_perm h,
        rangeSetMatchingDist_le_iff_perm (h.trans hv.length_eq)]
      exact exists_congr fun _ ↦ and_congr_left fun _ ↦ ⟨(·.trans hv), (·.trans hv.symm)⟩
    exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)
  · simp [rangeSetMatchingDist_def, h, hv.length_eq ▸ h]

private lemma rsm_le_symm (u v : List ℝ) :
    rangeSetMatchingDist u v ≤ rangeSetMatchingDist v u := by
  by_cases h : u.length = v.length
  · rcases (rangeSetMatchingDist_le_iff h.symm).mp le_rfl with ⟨h0, σ, hσ⟩
    let e := finCongr h
    refine (rangeSetMatchingDist_le_iff h).mpr ⟨h0, e.trans (σ.symm.trans e.symm), fun i ↦ ?_⟩
    rw [abs_sub_comm]
    simpa [e] using hσ (σ.symm (e i))
  · simp [rangeSetMatchingDist_def, h, Ne.symm h]

theorem rangeSetMatchingDist_symm (u v : List ℝ) :
    rangeSetMatchingDist u v = rangeSetMatchingDist v u :=
  le_antisymm (rsm_le_symm u v) (rsm_le_symm v u)

theorem rangeSetMatchingDist_of_perm {u₁ u₂ v₁ v₂ : List ℝ}
    (hu : u₁.Perm u₂) (hv : v₁.Perm v₂) :
    rangeSetMatchingDist u₁ v₁ = rangeSetMatchingDist u₂ v₂ := by
  rw [rsm_perm_right u₁ hv, rangeSetMatchingDist_symm, rsm_perm_right v₂ hu,
    rangeSetMatchingDist_symm]

theorem rangeSetMatchingDist_triangle {u v w : List ℝ}
    (huv : u.length = v.length) (hvw : v.length = w.length) :
    rangeSetMatchingDist u w ≤ rangeSetMatchingDist u v + rangeSetMatchingDist v w := by
  rcases (rangeSetMatchingDist_le_iff huv).mp le_rfl with ⟨h1, σ₁, hσ₁⟩
  rcases (rangeSetMatchingDist_le_iff hvw).mp le_rfl with ⟨h2, σ₂, hσ₂⟩
  rw [rangeSetMatchingDist_le_iff (huv.trans hvw)]
  let e := finCongr huv
  refine ⟨add_nonneg h1 h2, σ₁.trans (e.trans (σ₂.trans e.symm)), fun i ↦ ?_⟩
  let j := e (σ₁ i)
  let q := v[(σ₁ i).1]'((σ₁ i).2.trans_eq huv)
  let r := w[(σ₂ j).1]'((σ₂ j).2.trans_eq hvw)
  have htri : |u[i.1] - r| ≤ |u[i.1] - q| + |q - r| := abs_sub_le _ _ _
  simpa [e, j, q, r] using htri.trans (add_le_add (hσ₁ i) (hσ₂ j))

theorem rangeSetMatchingDist_le_rangeTupleDist {u v : List ℝ} (h : u.length = v.length) :
    rangeSetMatchingDist u v ≤ rangeTupleDist u v := by
  unfold rangeSetMatchingDist
  rw [dite_eq_left_of_eq_true (eq_true h)]
  refine (Finset.inf'_le _ (Finset.mem_univ (1 : Equiv.Perm (Fin u.length)))).trans_eq ?_
  congr 1
  exact List.ext_getElem (by simp [h]) fun _ _ _ ↦ by simp

/-- Extended range-set distance `Δ_s(f(s₁), f(s₂)) ∈ ℝ ∪ {∞}` (`\label{def:C3-set-dist}`), equal to
`⊤` (`∞`) when `s₁.card ≠ s₂.card`. -/
def rangePermSetDist (s₁ s₂ : Finset PlanarPoint) : EReal :=
  if s₁.card = s₂.card then
    (rangeSetMatchingDist (clockSortedNorms s₁) (clockSortedNorms s₂) : EReal)
  else ⊤

theorem rangePermSetDist_def (s₁ s₂ : Finset PlanarPoint) :
    rangePermSetDist s₁ s₂ =
      if s₁.card = s₂.card then
        (rangeSetMatchingDist (clockSortedNorms s₁) (clockSortedNorms s₂) : EReal)
      else ⊤ := by
  unfold rangePermSetDist
  rfl

/-- `rangePermSetDist s₁ s₂` coincides with `min_{r_i ∈ f(s₁), r_j ∈ f(s₂)} Δ_v(r_i, r_j)`
(`\label{def:C3-set-dist}`). -/
theorem rangePermSetDist_eq_iInf (s₁ s₂ : Finset PlanarPoint) :
    rangePermSetDist s₁ s₂ =
      ⨅ u ∈ permRangeSet s₁, ⨅ v ∈ permRangeSet s₂, rangePermVecDist u v := by
  rw [rangePermSetDist_def]
  split_ifs with hcard
  · apply le_antisymm
    · refine le_iInf₂ fun u hu ↦ le_iInf₂ fun v hv ↦ ?_
      rw [mem_permRangeSet] at hu hv
      have huv_len : u.length = v.length := by
        rw [hu.length_eq, hv.length_eq, length_clockSortedNorms, length_clockSortedNorms, hcard]
      rw [rangePermVecDist_def]
      simp only [huv_len, ↓reduceIte]
      exact EReal.coe_le_coe_iff.mpr
        ((rangeSetMatchingDist_of_perm hu hv).symm.trans_le
          ((rangeSetMatchingDist_le_iff_perm huv_len).mpr ⟨v, .refl v, le_rfl⟩))
    · have hu0 : clockSortedNorms s₁ ∈ permRangeSet s₁ := mem_permRangeSet.mpr (.refl _)
      have hlen : (clockSortedNorms s₁).length = (clockSortedNorms s₂).length := by
        simp [hcard]
      rcases (rangeSetMatchingDist_le_iff_perm hlen).mp le_rfl with ⟨v, hv, hd⟩
      have hv_mem : v ∈ permRangeSet s₂ := mem_permRangeSet.mpr hv
      have hlen_v : (clockSortedNorms s₁).length = v.length :=
        hlen.trans hv.length_eq.symm
      refine iInf₂_le_of_le (clockSortedNorms s₁) hu0 (iInf₂_le_of_le v hv_mem ?_)
      rw [rangePermVecDist_def]
      simp only [hlen_v, ↓reduceIte]
      exact EReal.coe_le_coe_iff.mpr hd
  · symm
    rw [eq_top_iff]
    refine le_iInf₂ fun u hu ↦ le_iInf₂ fun v hv ↦ ?_
    rw [mem_permRangeSet] at hu hv
    have hne : u.length ≠ v.length := by
      rw [hu.length_eq, hv.length_eq, length_clockSortedNorms, length_clockSortedNorms]
      exact hcard
    rw [rangePermVecDist_def]
    simp only [hne, ↓reduceIte, le_rfl]

/-- Noisy range-permutation measurement set `F_ε(x)` (Section VI, lines 839–845). -/
def noisyRangePermSet (ε : ℝ) (s : Finset PlanarPoint) : Set (List ℝ) :=
  {u | u.length = s.card ∧ ∃ v ∈ permRangeSet s, rangeTupleDist u v ≤ ε / 2}

theorem noisyRangePermSet_def (ε : ℝ) (s : Finset PlanarPoint) :
    noisyRangePermSet ε s =
      {u | u.length = s.card ∧ ∃ v ∈ permRangeSet s, rangeTupleDist u v ≤ ε / 2} := by
  unfold noisyRangePermSet
  rfl

/-- Equivalence between additive-noise representation `u = v + n` with `‖n‖_∞ ≤ ε / 2` (line 839)
and `noisyRangePermSet ε s` (line 844) for `0 ≤ ε`. -/
theorem mem_noisyRangePermSet_iff_exists_add {ε : ℝ} (hε : 0 ≤ ε) (s : Finset PlanarPoint)
    (u : List ℝ) :
    u ∈ noisyRangePermSet ε s ↔
      ∃ v ∈ permRangeSet s, ∃ n : List ℝ,
        n.length = v.length ∧
        (∀ i : Fin n.length, |n[i.1]| ≤ ε / 2) ∧
        u = List.zipWith (· + ·) v n := by
  rw [noisyRangePermSet_def]
  constructor
  · rintro ⟨hlen_u, v, hv, hd⟩
    have hv_len : v.length = s.card := by
      rw [mem_permRangeSet] at hv
      exact hv.length_eq.trans (length_clockSortedNorms s)
    have huv : u.length = v.length := hlen_u.trans hv_len.symm
    have hcoord := ((rangeTupleDist_le_iff huv).mp hd).2
    let n : List ℝ := List.ofFn fun i : Fin v.length ↦ u[i.1]'(i.2.trans_eq huv.symm) - v[i.1]
    have hn_len : n.length = v.length := List.length_ofFn
    refine ⟨v, hv, n, hn_len, ?_, ?_⟩
    · intro i
      have hi : i.1 < u.length := (i.2.trans_eq hn_len).trans_eq huv.symm
      simpa [n] using hcoord ⟨i.1, hi⟩
    · refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
      · simp [huv, hn_len]
      · simp only [List.getElem_zipWith, n, List.getElem_ofFn]
        ring
  · rintro ⟨v, hv, n, hn_len, hn_bd, rfl⟩
    have hv_len : v.length = s.card := by
      rw [mem_permRangeSet] at hv
      exact hv.length_eq.trans (length_clockSortedNorms s)
    have hzip_len : (List.zipWith (· + ·) v n).length = v.length := by
      simp [hn_len]
    refine ⟨hzip_len.trans hv_len, v, hv, ?_⟩
    refine (rangeTupleDist_le_iff hzip_len).mpr ⟨by positivity, fun i ↦ ?_⟩
    have hi_n : i.1 < n.length := (i.2.trans_eq hzip_len).trans_eq hn_len.symm
    have hsub : (List.zipWith (· + ·) v n)[i.1] - v[i.1]'(i.2.trans_eq hzip_len) = n[i.1] := by
      simp
    rw [hsub]
    exact hn_bd ⟨i.1, hi_n⟩

private lemma cont_tupleDist : ∀ m n : ℕ,
    Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ rangeTupleDist (List.ofFn p.1) (List.ofFn p.2)
  | 0, _ | _ + 1, 0 => by simpa using continuous_const
  | m + 1, n + 1 => by
      have hh : Continuous fun p : (Fin (m + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ |p.1 0 - p.2 0| := by
        fun_prop
      have ht : Continuous fun p : (Fin (m + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
          (p.1 ∘ Fin.succ, p.2 ∘ Fin.succ) := by fun_prop
      simpa only [List.ofFn_succ, rangeTupleDist_cons_cons, comp_def] using
        hh.max ((cont_tupleDist m n).comp ht)

/-- Borel measurability of `rangeTupleDist` on `List ℝ × List ℝ`. -/
@[fun_prop]
theorem measurable_rangeTupleDist :
    Measurable fun p : List ℝ × List ℝ ↦ rangeTupleDist p.1 p.2 :=
  measurable_from_list_prod_iff.mpr fun m n ↦ (cont_tupleDist m n).measurable

/-- Borel measurability of `rangeSetMatchingDist` on `List ℝ × List ℝ`. -/
@[fun_prop]
theorem measurable_rangeSetMatchingDist :
    Measurable fun p : List ℝ × List ℝ ↦ rangeSetMatchingDist p.1 p.2 :=
  measurable_from_list_prod_iff.mpr fun m n ↦ by
    by_cases hmn : m = n
    · subst hmn
      simp_rw [rangeSetMatchingDist_ofFn]
      refine (Continuous.finset_inf'_apply Finset.univ_nonempty fun σ _ ↦ ?_).measurable
      have hσ : Continuous fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ (p.1, p.2 ∘ σ) := by fun_prop
      exact (cont_tupleDist m m).comp hσ
    · have hzero :
          (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
            rangeSetMatchingDist (List.ofFn p.1) (List.ofFn p.2)) = fun _ ↦ 0 := by
        ext p
        unfold rangeSetMatchingDist
        simp [hmn]
      rw [hzero]
      exact measurable_const

/-- Range-set overlap predicate between landmark patterns (`\label{eqdef:C3-P-nloc}`). -/
def rangeSetOverlap (ε : ℝ) (s₁ s₂ : Finset PlanarPoint) : Prop :=
  s₁.card = s₂.card ∧ rangeSetMatchingDist (clockSortedNorms s₁) (clockSortedNorms s₂) ≤ ε

@[simp, grind =]
theorem rangeSetOverlap_iff (ε : ℝ) (s₁ s₂ : Finset PlanarPoint) :
    rangeSetOverlap ε s₁ s₂ ↔
      s₁.card = s₂.card ∧ rangeSetMatchingDist (clockSortedNorms s₁) (clockSortedNorms s₂) ≤ ε := by
  unfold rangeSetOverlap
  rfl

/-- Exact equivalence `Δ_s(f(s₁), f(s₂)) ≤ ε ↔ rangeSetOverlap ε s₁ s₂` (`\label{def:C3-set-dist}`).
-/
@[simp, grind =]
theorem rangePermSetDist_le_coe_iff (ε : ℝ) (s₁ s₂ : Finset PlanarPoint) :
    rangePermSetDist s₁ s₂ ≤ (ε : EReal) ↔ rangeSetOverlap ε s₁ s₂ := by
  rw [rangePermSetDist_def, rangeSetOverlap_iff]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Equivalence between `(noisyRangePermSet ε s₁ ∩ noisyRangePermSet ε s₂).Nonempty` and
`rangeSetOverlap ε s₁ s₂` (`\label{eqdef:C3-P-nloc}`). -/
theorem nonempty_inter_noisyRangePermSet_iff (ε : ℝ) (s₁ s₂ : Finset PlanarPoint) :
    (noisyRangePermSet ε s₁ ∩ noisyRangePermSet ε s₂).Nonempty ↔ rangeSetOverlap ε s₁ s₂ := by
  rw [noisyRangePermSet_def, noisyRangePermSet_def, rangeSetOverlap_iff]
  refine ⟨fun ⟨w, ⟨hw1, v₁, hv₁, hd₁⟩, ⟨hw2, v₂, hv₂, hd₂⟩⟩ ↦ ?_, fun ⟨hcard, hle⟩ ↦ ?_⟩
  · rw [mem_permRangeSet] at hv₁ hv₂
    have hl1 : w.length = v₁.length := by simpa [hv₁.length_eq] using hw1
    have hl2 : w.length = v₂.length := by simpa [hv₂.length_eq] using hw2
    refine ⟨hw1.symm.trans hw2, ?_⟩
    rw [← rangeSetMatchingDist_of_perm hv₁ hv₂]
    linarith [rangeSetMatchingDist_triangle hl1.symm hl2,
      rangeSetMatchingDist_symm v₁ w ▸
        (rangeSetMatchingDist_le_iff_perm hl1).mpr ⟨v₁, .refl _, hd₁⟩,
      (rangeSetMatchingDist_le_iff_perm hl2).mpr ⟨v₂, .refl _, hd₂⟩]
  · rcases (rangeSetMatchingDist_le_iff_perm (by simp [hcard])).mp hle with ⟨v₂, hv₂, hd⟩
    let f₂ : Fin s₁.card → ℝ := fun i ↦ v₂[i.1]'(by simp [hv₂.length_eq, ← hcard])
    have hf₂ : List.ofFn f₂ = v₂ :=
      List.ext_getElem (by simp [hv₂.length_eq, ← hcard]) fun _ _ _ ↦ by simp [f₂]
    rw [← ofFn_snFn s₁, ← hf₂, rangeTupleDist_ofFn_le_iff] at hd
    have hm (a b : ℝ) (h : |a - b| ≤ ε) :
        |(a + b) / 2 - a| ≤ ε / 2 ∧ |(a + b) / 2 - b| ≤ ε / 2 := by
      rw [abs_le] at h
      rw [abs_le, abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine ⟨List.ofFn fun i ↦ (snFn s₁ i + f₂ i) / 2,
      ⟨by simp, List.ofFn (snFn s₁), mem_permRangeSet.mpr (ofFn_snFn s₁ ▸ .refl _),
        rangeTupleDist_ofFn_le_iff.mpr ⟨by linarith [hd.1], fun i ↦ (hm _ _ (hd.2 i)).1⟩⟩,
      ⟨by simp [hcard], List.ofFn f₂, mem_permRangeSet.mpr (hf₂ ▸ hv₂),
        rangeTupleDist_ofFn_le_iff.mpr ⟨by linarith [hd.1], fun i ↦ (hm _ _ (hd.2 i)).2⟩⟩⟩

/-- Equivalence between set-disjointness `P[F_ε(0) ∩ F_ε(x) = ∅]` and `localizabilityProb` under
`rangeSetOverlap ε`. -/
theorem localizabilityProb_noisyRangePermSet_eq (lam : ℝ≥0) (dv ε : ℝ) (x : PlanarPoint) :
    localizabilityProb lam dv x (noisyRangePermSet ε) (fun A B ↦ (A ∩ B).Nonempty) =
      localizabilityProb lam dv x id (rangeSetOverlap ε) := by
  rw [localizabilityProb_def, localizabilityProb_def]
  congr 2
  ext ω
  simp [nonempty_inter_noisyRangePermSet_iff]

private lemma ms_dist_prod {d : List ℝ × List ℝ → ℝ} (hd : Measurable d) (dv ε : ℝ)
    (x y : PlanarPoint) :
    MeasurableSet {p : Cfg × Cfg | visibleCount dv x p.1 = visibleCount dv y p.2 ∧
      d (clockSortedNorms (landmarkPattern dv x p.1),
        clockSortedNorms (landmarkPattern dv y p.2)) ≤ ε} :=
  (measurableSet_eq_fun ((m_vc dv x).comp measurable_fst) ((m_vc dv y).comp measurable_snd)).inter
    (measurableSet_le (hd.comp (((m_csn_pat dv x).comp measurable_fst).prodMk
      ((m_csn_pat dv y).comp measurable_snd))) measurable_const)

private lemma ms_setOverlap (dv ε : ℝ) (x y : PlanarPoint) :
    MeasurableSet {p : Cfg × Cfg |
      rangeSetOverlap ε (landmarkPattern dv x p.1) (landmarkPattern dv y p.2)} := by
  simpa only [rangeSetOverlap_iff, ← visibleCount_def] using
    ms_dist_prod measurable_rangeSetMatchingDist dv ε x y

/-- Range-set non-localizability split into `k = 0` and `1 ≤ k` (`\label{eqdef:C3-P-nloc}`). -/
theorem nonLocalizabilityProb_rangeSet_eq_zero_add_pos (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 ≤ dv)
    (hε : 0 ≤ ε) {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    nonLocalizabilityProb lam dv x id (rangeSetOverlap ε) =
      exp (-2 * meanVisibleCount lam dv) +
        nonLocalizabilityProb lam dv x id (fun s₁ s₂ ↦ 1 ≤ s₁.card ∧ rangeSetOverlap ε s₁ s₂) := by
  have horig (r : Finset PlanarPoint → Finset PlanarPoint → Prop)
      (hm : ∀ y, MeasurableSet {p : Cfg × Cfg | r (pat0 dv p.1) (landmarkPattern dv y p.2)}) :
      nonLocalizabilityProb lam dv x id r =
        (pppProd lam).real {p | r (pat0 dv p.1) (pat0 dv p.2)} :=
    (nonLocalizabilityProb_eq_nonLocalizabilityProbIndep lam hx id r (hm x)).trans
      (nonLocalizabilityProbIndep_eq_origin lam dv x id r (hm 0))
  have hm_pos (y : PlanarPoint) : MeasurableSet {p : Cfg × Cfg |
      1 ≤ (pat0 dv p.1).card ∧ rangeSetOverlap ε (pat0 dv p.1) (landmarkPattern dv y p.2)} := by
    simp_rw [pat0, ← visibleCount_def]
    exact (measurableSet_le measurable_const ((m_vc dv 0).comp measurable_fst)).inter
      (ms_setOverlap dv ε 0 y)
  rw [horig _ (ms_setOverlap dv ε 0), horig _ hm_pos]
  let S₀ : Set (Cfg × Cfg) := {ω | visibleCount dv 0 ω = 0} ×ˢ {ω | visibleCount dv 0 ω = 0}
  let S₁ := {p : Cfg × Cfg | 1 ≤ (pat0 dv p.1).card ∧ rangeSetOverlap ε (pat0 dv p.1) (pat0 dv p.2)}
  have hdisj : Disjoint S₀ S₁ := disjoint_left.mpr fun p hp0 hp1 ↦ by
    rw [mem_prod, mem_ofPred_eq, visibleCount_def] at hp0
    linarith [hp0.1, hp1.1]
  have hunion : {p : Cfg × Cfg | rangeSetOverlap ε (pat0 dv p.1) (pat0 dv p.2)} = S₀ ∪ S₁ := by
    ext p
    simp only [S₀, S₁, pat0, mem_prod, mem_ofPred_eq, mem_union, rangeSetOverlap_iff,
      visibleCount_def]
    rcases (landmarkPattern dv 0 p.1).card.eq_zero_or_pos with h0 | hp
    · simp [Finset.card_eq_zero.mp h0, eq_comm, rangeSetMatchingDist, hε]
    · simp [hp.ne', Nat.succ_le_of_lt hp]
  have hprob0 : (landmarkPPP lam).real {ω | visibleCount dv 0 ω = 0} =
      exp (-meanVisibleCount lam dv) := by
    simpa using prob_visibleCount_eq lam 0 hdv 0
  rw [hunion, measureReal_union hdisj (hm_pos 0), measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, hprob0, ← Real.exp_add]
  congr 2
  ring

/-! ### 2. Planar Annuli and Conditional Overlap Probability (`\label{lem9}`) -/

/-- Planar annulus `A(r, ε) = {z ∈ ℝ² : |‖z‖ - r| ≤ ε}` (`\label{lem9}`). -/
def planarAnnulus (r ε : ℝ) : Set PlanarPoint :=
  {z : PlanarPoint | |‖z‖ - r| ≤ ε}

@[simp, grind =]
theorem mem_planarAnnulus {r ε : ℝ} {z : PlanarPoint} :
    z ∈ planarAnnulus r ε ↔ |‖z‖ - r| ≤ ε := by
  unfold planarAnnulus
  rfl

/-- Ball-difference identity `A(r, ε) = closedBall 0 (r + ε) \ ball 0 (r - ε)` (`\label{lem9}`). -/
theorem planarAnnulus_eq_closedBall_diff_ball (r ε : ℝ) :
    planarAnnulus r ε = closedBall 0 (r + ε) \ ball 0 (r - ε) := by
  ext z
  simp only [mem_planarAnnulus, abs_le, Set.mem_sdiff, mem_closedBall, mem_ball,
    dist_zero_right, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Exact Lebesgue area of the untruncated annulus `planarAnnulus r ε` for `0 ≤ r` and `0 ≤ ε`. -/
theorem volume_real_planarAnnulus {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    volume.real (planarAnnulus r ε) = π * ((r + ε) ^ 2 - max (r - ε) 0 ^ 2) := by
  have hsub : ball (0 : PlanarPoint) (r - ε) ⊆ closedBall 0 (r + ε) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  rw [planarAnnulus_eq_closedBall_diff_ball, measureReal_def, measure_sdiff hsub
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le
    (measure_mono hsub) measure_closedBall_lt_top.ne, EuclideanSpace.volume_closedBall_fin_two,
    EuclideanSpace.volume_ball_fin_two]
  have hmax : (ofReal (r - ε)).toReal = max (r - ε) 0 := by
    rcases le_total (r - ε) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero]
    · rw [max_eq_left h, ENNReal.toReal_ofReal h]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (add_nonneg hr hε),
    ENNReal.toReal_ofReal Real.pi_pos.le, hmax]
  ring

/-- Probability under `uniformDisk dv` of `planarAnnulus r ε` equals `rangeIntervalProb dv ε r`. -/
theorem uniformDisk_real_planarAnnulus {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε) (r : ℝ) :
    (uniformDisk dv).real (planarAnnulus r ε) = rangeIntervalProb dv ε r := by
  have hm : MeasurableSet {R : ℝ | |R - r| ≤ ε} := (measurableSet_Iic (a := ε)).preimage
    (continuous_id.sub continuous_const).abs.measurable
  rw [measureReal_def, show planarAnnulus r ε = (‖·‖ : PlanarPoint → ℝ) ⁻¹' {R | |R - r| ≤ ε} from
    rfl, ← Measure.map_apply measurable_norm hm, ← uniformDiskRadiusLaw_def, ← measureReal_def,
    prob_uniformDiskRadiusLaw_abs_sub_le hdv hε r]

/-- Area of `planarAnnulus r ε ∩ ball 0 dv` equals `(π * dv ^ 2) * rangeIntervalProb dv ε r`. -/
theorem volume_real_planarAnnulus_inter_ball {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε) (r : ℝ) :
    volume.real (planarAnnulus r ε ∩ ball 0 dv) = π * dv ^ 2 * rangeIntervalProb dv ε r := by
  have hu := uniformDisk_real_planarAnnulus hdv hε r
  rw [measureReal_def, uniformDisk_def,
    uniformBallMeasure_apply hdv.ne' (planarAnnulus r ε), ENNReal.toReal_div, ← measureReal_def, ←
    measureReal_def, inter_comm, volume_real_planarBall 0 hdv.le] at hu
  linarith [(div_eq_iff (show π * dv ^ 2 ≠ 0 by positivity)).mp hu]

private lemma ae_inj_ball {dv : ℝ} (hdv : 0 < dv) (k : ℕ) :
    ∀ᵐ y ∂unifPi dv k, Injective y ∧ ∀ i, y i ∈ ball (0 : PlanarPoint) dv := by
  have := isProb_ud hdv.le
  have := nullSingletonClass_uniformDisk hdv
  have hae_mem := ae_all_iff.mpr fun i : Fin k ↦
    (measurePreserving_eval (fun _ : Fin k ↦ uniformDisk dv) i).quasiMeasurePreserving.ae
      (ae_mem_ball_uniformDisk hdv)
  have hdiag : ∀ᵐ p ∂(uniformDisk dv).prod (uniformDisk dv), p.1 ≠ p.2 := by
    have hset : {p : PlanarPoint × PlanarPoint | ¬ p.1 ≠ p.2} = {p | p.1 = p.2} := by
      ext p
      simp
    rw [ae_iff, hset, Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    have hsec : Prod.mk a ⁻¹' {p | p.1 = p.2} = {a} := by
      ext b
      simp [eq_comm]
    rw [hsec]
    exact measure_singleton a
  have hall : ∀ᵐ y ∂unifPi dv k, ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → y i₁ ≠ y i₂ :=
    ae_all_iff.mpr fun i₁ ↦ ae_all_iff.mpr fun i₂ ↦
      if h : i₁ = i₂ then Eventually.of_forall fun _ hne ↦ absurd h hne else
        ((measurePreserving_eval_pair (fun _ : Fin k ↦ uniformDisk dv) h).quasiMeasurePreserving.ae
          hdiag).mono fun _ hne _ ↦ hne
  refine (hall.mono fun y hy i₁ i₂ h12 ↦ ?_).and hae_mem
  by_contra hne
  exact hy i₁ i₂ hne h12

private lemma csn_image_ofFn {k : ℕ} {y : Fin k → PlanarPoint} (hinj : Injective y) :
    ∃ τ : Equiv.Perm (Fin k),
      clockSortedNorms (Finset.univ.image y) = List.ofFn fun i ↦ ‖y (τ i)‖ := by
  let τ := Tuple.sort (polarSortKey ∘ y)
  have hp : (List.ofFn (y ∘ τ)).Perm (Finset.univ.image y).toList := (τ.ofFn_comp_perm y).trans
    ((List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hinj) (Finset.nodup_toList _)).mpr fun z ↦
      by simp [List.mem_ofFn])
  refine ⟨τ, ?_⟩
  rw [clockSortedNorms_def, ← eq_clockSortedPoints_of_perm_of_pairwise hp
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ Tuple.monotone_sort (polarSortKey ∘ y) hij.le),
    List.map_ofFn]
  rfl

/-- Conditional probability at the origin of `rangeSetOverlap ε` against `s` (`\label{lem9}`). -/
theorem prob_rangeSetOverlap_eq (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (s : Finset PlanarPoint) :
    (landmarkPPP lam).real {ω | rangeSetOverlap ε (landmarkPattern dv 0 ω) s} =
      (exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
        (s.card.factorial : ℝ)) *
      (Measure.pi fun _ : Fin s.card ↦ uniformDisk dv).real
        {y : Fin s.card → PlanarPoint |
          ∃ σ : Equiv.Perm (Fin s.card), ∀ i : Fin s.card,
            y i ∈ planarAnnulus ((clockSortedNorms s)[(σ i).1]'(by
              rw [length_clockSortedNorms]
              exact (σ i).2)) ε} := by
  let E := {ω : Cfg | rangeSetOverlap ε (pat0 dv ω) s}
  have hEm : MeasurableSet E := by
    simp_rw [E, pat0, rangeSetOverlap_iff, ← visibleCount_def]
    exact (measurableSet_eq_fun (m_vc dv 0) measurable_const).inter
      (measurableSet_le (measurable_rangeSetMatchingDist.comp
        ((m_csn_pat dv 0).prodMk measurable_const)) measurable_const)
  have hinter : E = E ∩ {ω | visibleCount dv 0 ω = s.card} := by
    ext ω
    simp only [E, pat0, mem_inter_iff, mem_ofPred_eq, visibleCount_def, rangeSetOverlap_iff]
    exact ⟨fun h ↦ ⟨h, h.1⟩, And.left⟩
  change (landmarkPPP lam).real E = _
  rw [hinter, prob_real_window_ball_inter_visibleCount_eq lam hdv s.card hEm
    fun ω ↦ by simp [E, pat0, landmarkPattern_window_ball]]
  congr 1
  refine measureReal_congr ?_
  filter_upwards [ae_inj_ball hdv s.card] with y ⟨hinj, hball⟩
  obtain ⟨τ, hτ⟩ := csn_image_ofFn hinj
  simp only [E, pat0, mem_ofPred_eq, landmarkPattern_tupleToConfig hball,
    rangeSetOverlap_iff, hτ, Finset.card_image_of_injective _ hinj, Finset.card_fin, true_and]
  conv_lhs => rw [← ofFn_snFn s]
  rw [rangeSetMatchingDist_ofFn_le_iff]
  simp only [hε, true_and, mem_planarAnnulus]
  exact ⟨fun ⟨σ, h⟩ ↦ ⟨τ.symm.trans σ, fun j ↦ by simpa [snFn] using h (τ.symm j)⟩,
    fun ⟨σ, h⟩ ↦ ⟨τ.trans σ, fun i ↦ by simpa [snFn] using h (τ i)⟩⟩

/-- Lebesgue product-measure form of the `uniformDisk dv` factor in `\label{lem9}`. -/
theorem uniformDisk_pi_real_eq_volume_pi {dv : ℝ} (hdv : 0 < dv) (k : ℕ)
    {U : Set (Fin k → PlanarPoint)} (hUm : MeasurableSet U) :
    (Measure.pi fun _ : Fin k ↦ uniformDisk dv).real U =
      (Measure.pi fun _ : Fin k ↦ (volume : Measure PlanarPoint)).real
        (U ∩ univ.pi fun _ ↦ ball 0 dv) / (π * dv ^ 2) ^ k := by
  have := isProb_ud hdv.le
  let c : ℝ≥0∞ := (ofReal (π * dv ^ 2))⁻¹
  have hpi : (Measure.pi fun _ : Fin k ↦ uniformDisk dv) =
      c ^ k • (Measure.pi fun _ : Fin k ↦ (volume : Measure PlanarPoint).restrict (ball 0 dv)) :=
    Measure.pi_eq fun t ht ↦ by
      rw [smul_apply, smul_eq_mul, Measure.pi_pi, show c ^ k = ∏ _ : Fin k, c by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.restrict_apply (ht i), uniformDisk_def, uniformBallMeasure_apply hdv.ne' (t i),
        volume_planarBall 0 hdv.le, inter_comm, div_eq_mul_inv, mul_comm]
  rw [measureReal_def, hpi, ← Measure.restrict_pi_pi, smul_apply, smul_eq_mul,
    Measure.restrict_apply hUm, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), inv_pow, ← measureReal_def, inv_mul_eq_div]

/-! ### 3. Conditional Lower Bound (`\label{lem10}`) and Boundary-Truncation Counterexample -/

private lemma prod_csn (f : ℝ → ℝ) (s : Finset PlanarPoint) :
    ((clockSortedNorms s).map f).prod = ∏ p ∈ s, f ‖p‖ := by
  have hp : ((clockSortedNorms s).map f).Perm (s.toList.map fun p ↦ f ‖p‖) := by
    rw [clockSortedNorms_def, List.map_map]
    exact (clockSortedPoints_perm s).map _
  rw [hp.prod_eq, Finset.prod_map_toList]

private lemma prod_snFn (dv ε : ℝ) (s : Finset PlanarPoint) :
    (∏ i : Fin s.card, rangeIntervalProb dv ε (snFn s i)) =
      ∏ p ∈ s, rangeIntervalProb dv ε ‖p‖ := by
  simpa only [List.map_ofFn, List.prod_ofFn, comp_def] using
    (congrArg (fun l ↦ (l.map (rangeIntervalProb dv ε)).prod) (ofFn_snFn s)).trans (prod_csn _ s)

private lemma unifPi_annulus_perm {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε) (s : Finset PlanarPoint)
    (σ : Equiv.Perm (Fin s.card)) :
    (unifPi dv s.card).real (univ.pi fun i ↦ planarAnnulus (snFn s (σ i)) ε) =
      ∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε ∩ ball 0 dv) / (π * dv ^ 2)) := by
  have := isProb_ud hdv.le
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, uniformDisk_real_planarAnnulus hdv hε]
  rw [Equiv.prod_comp σ (fun i ↦ rangeIntervalProb dv ε (snFn s i)), prod_snFn]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [volume_real_planarAnnulus_inter_ball hdv hε ‖p‖, mul_div_cancel_left₀ _ (by positivity)]

private lemma norm_east {a : ℝ} (ha : 0 ≤ a) : ‖(!₂[a, (0 : ℝ)] : PlanarPoint)‖ = a := by
  have hsq : ‖(!₂[a, (0 : ℝ)] : PlanarPoint)‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (!₂[a, (0 : ℝ)] : PlanarPoint)]

/-- Repaired conditional lower bound (`\label{lem10}`) using visibility-truncated annular areas. -/
theorem prob_rangeSetOverlap_ge_repaired (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (s : Finset PlanarPoint) :
    (exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
      (s.card.factorial : ℝ)) *
      (∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε ∩ ball 0 dv) / (π * dv ^ 2))) ≤
      (landmarkPPP lam).real {ω | rangeSetOverlap ε (landmarkPattern dv 0 ω) s} := by
  have := isProb_ud hdv.le
  rw [prob_rangeSetOverlap_eq lam hdv hε s]
  refine mul_le_mul_of_nonneg_left ?_ (pTerm_nonneg lam dv s.card)
  exact unifPi_annulus_perm hdv hε s 1 ▸ measureReal_mono fun y hy ↦ ⟨1, fun i ↦ hy i (mem_univ i)⟩

/-- Interior sufficient condition for literal `\label{lem10}` when `∀ p ∈ s, ‖p‖ + ε ≤ dv`. -/
theorem prob_rangeSetOverlap_ge_literal_of_interior (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv)
    (hε : 0 ≤ ε) {s : Finset PlanarPoint} (hint : ∀ p ∈ s, ‖p‖ + ε ≤ dv) :
    (exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
      (s.card.factorial : ℝ)) *
      (∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε) / (π * dv ^ 2))) ≤
      (landmarkPPP lam).real {ω | rangeSetOverlap ε (landmarkPattern dv 0 ω) s} := by
  refine (le_of_eq ?_).trans (prob_rangeSetOverlap_ge_repaired lam hdv hε s)
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [volume_real_planarAnnulus (norm_nonneg p) hε, volume_real_planarAnnulus_inter_ball hdv hε ‖p‖,
    rangeIntervalProb_of_mem hdv hε (norm_nonneg p) (by linarith [hint p hp]),
    min_eq_left (hint p hp)]
  field_simp [hdv.ne']

/-- Counterexample to untruncated `\label{lem10}` at `lam = 1, dv = 1, ε = 1 / 2`. -/
theorem not_prob_rangeSetOverlap_ge_literal :
    let p₀ : PlanarPoint := !₂[(3 / 4 : ℝ), 0]
    let s : Finset PlanarPoint := {p₀}
    (∀ p ∈ s, p ∈ ball (0 : PlanarPoint) 1) ∧
      ¬ ((exp (-meanVisibleCount 1 1) * meanVisibleCount 1 1 ^ s.card /
          (s.card.factorial : ℝ)) *
        (∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ (1 / 2)) / (π * 1 ^ 2))) ≤
        (landmarkPPP 1).real {ω | rangeSetOverlap (1 / 2) (landmarkPattern 1 0 ω) s}) := by
  intro p₀ s
  have hp₀ : ‖p₀‖ = 3 / 4 := norm_east (by norm_num)
  refine ⟨fun p hp ↦ ?_, not_le.mpr ?_⟩
  · rw [Finset.mem_singleton.mp hp, mem_ball, dist_zero_right, hp₀]
    norm_num
  · have := isProb_ud (zero_le_one : (0 : ℝ) ≤ 1)
    have hprod_eval : (∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ (1 / 2)) / (π * 1 ^ 2))) = 3 / 2 :=
      by
      rw [Finset.prod_singleton, hp₀, volume_real_planarAnnulus (by norm_num) (by norm_num),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 4 - 1 / 2)]
      field_simp [Real.pi_ne_zero]
      ring
    rw [prob_rangeSetOverlap_eq 1 one_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) s, hprod_eval]
    have hm_pos : 0 < pTerm 1 1 s.card := div_pos (mul_pos (Real.exp_pos _)
      (pow_pos (meanVisibleCount_pos one_pos one_pos) _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    nlinarith [measureReal_le_one (μ := unifPi 1 s.card) (s := {y | ∃ σ : Equiv.Perm (Fin s.card), ∀
      i, y i ∈ planarAnnulus (snFn s (σ i)) (1 / 2)})]

/-! ### 4. Conditional Upper Bounds (`\label{lem11}`) -/

/-- Sharp visibility-truncated conditional upper bound (`\label{lem11}`). -/
theorem prob_rangeSetOverlap_le_repaired (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (s : Finset PlanarPoint) :
    (landmarkPPP lam).real {ω | rangeSetOverlap ε (landmarkPattern dv 0 ω) s} ≤
      (exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
        (s.card.factorial : ℝ)) *
      min 1 ((s.card.factorial : ℝ) *
        ∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε ∩ ball 0 dv) / (π * dv ^ 2))) := by
  have := isProb_ud hdv.le
  rw [prob_rangeSetOverlap_eq lam hdv hε s]
  refine mul_le_mul_of_nonneg_left (le_min measureReal_le_one ?_) (pTerm_nonneg lam dv s.card)
  have hunion :
      {y : Fin s.card → PlanarPoint |
          ∃ σ : Equiv.Perm (Fin s.card), ∀ i : Fin s.card, y i ∈ planarAnnulus (snFn s (σ i)) ε} =
        ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s.card))),
          univ.pi fun i ↦ planarAnnulus (snFn s (σ i)) ε := by
    ext y
    simp
  rw [hunion]
  exact (measureReal_biUnion_finset_le _ _).trans
    (by simp [unifPi_annulus_perm hdv hε s, Fintype.card_perm])

/-- Literal untruncated conditional upper bound of `\label{lem11}`. -/
theorem prob_rangeSetOverlap_le_literal (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (s : Finset PlanarPoint) :
    (landmarkPPP lam).real {ω | rangeSetOverlap ε (landmarkPattern dv 0 ω) s} ≤
      exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card *
        ∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε) / (π * dv ^ 2)) := by
  have hle : (∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε ∩ ball 0 dv) / (π * dv ^ 2))) ≤
      ∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε) / (π * dv ^ 2)) := by
    gcongr with p _
    · rw [planarAnnulus_eq_closedBall_diff_ball]
      exact ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
    · exact inter_subset_left
  refine (prob_rangeSetOverlap_le_repaired lam hdv hε s).trans
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (pTerm_nonneg lam dv s.card)).trans ?_)
  have hfac_cancel :
      pTerm lam dv s.card * ((s.card.factorial : ℝ) *
          ∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε ∩ ball 0 dv) / (π * dv ^ 2))) =
        exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card *
          ∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε ∩ ball 0 dv) / (π * dv ^ 2)) := by
    simp only [pTerm]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s.card)]
  rw [hfac_cancel]
  exact mul_le_mul_of_nonneg_left hle
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg (meanVisibleCount_nonneg lam dv) _))

/-! ### 5. Expected Truncated Annular Area (`\label{lem12}`) and Regime Counterexamples -/

/-- Repaired expectation of the visibility-truncated annular area (`\label{lem12}`). -/
theorem integral_volume_planarAnnulus_inter_ball_eq {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε) :
    ∫ r, volume.real (planarAnnulus r ε ∩ ball 0 dv) ∂uniformDiskRadiusLaw dv =
      π * dv ^ 2 * rangeOverlapFrac dv ε := by
  simp_rw [volume_real_planarAnnulus_inter_ball hdv hε]
  rw [integral_const_mul, integral_rangeIntervalProb_eq hdv hε]

/-- On `0 ≤ ε ≤ dv` (`0 < dv`), `E[|A_i ∩ B(0, dv)|]` equals the cubic formula (`\label{lem12}`). -/
theorem integral_volume_planarAnnulus_inter_ball_of_le {dv ε : ℝ} (hdv : 0 < dv) (hε0 : 0 ≤ ε)
    (hε : ε ≤ dv) :
    ∫ r, volume.real (planarAnnulus r ε ∩ ball 0 dv) ∂uniformDiskRadiusLaw dv =
      (π * ε / (3 * dv ^ 2)) * (8 * dv ^ 3 - 6 * dv ^ 2 * ε + ε ^ 3) := by
  rw [integral_volume_planarAnnulus_inter_ball_eq hdv hε0, rangeOverlapFrac_of_mem_Icc hdv hε0 hε]
  field_simp [hdv.ne']

/-- **Lemma 12 on the conditioned PPP** (`\label{lem12}`): conditioned on `visibleCount dv x ω = k`
(`0 < lam`, `0 < dv`, `0 ≤ ε`), the expected visibility-truncated annular area for the `i`-th
visible landmark (`i : Fin k`) equals `π * dv ^ 2 * rangeOverlapFrac dv ε`. -/
theorem integral_cond_volume_planarAnnulus_inter_ball_eq {lam : ℝ≥0} (hlam : 0 < lam)
    {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε) (x : PlanarPoint) {k : ℕ} (i : Fin k) :
    ∫ ω, volume.real
        (planarAnnulus ((rangeVector (landmarkPattern dv x ω)).getD i.1 0) ε ∩ ball 0 dv)
        ∂(cond (landmarkPPP lam) {ω | visibleCount dv x ω = k}) =
      π * dv ^ 2 * rangeOverlapFrac dv ε := by
  have hm_fn : Measurable fun r : ℝ ↦ volume.real (planarAnnulus r ε ∩ ball 0 dv) := by
    simp_rw [volume_real_planarAnnulus_inter_ball hdv hε]
    exact measurable_const.mul (measurable_rangeIntervalProb dv ε)
  have hm_get : Measurable fun ω : PointConfig PlanarPoint ↦
      (rangeVector (landmarkPattern dv x ω)).getD i.1 0 :=
    (measurable_list_getD i.1 0).comp (measurable_rangeVector_landmarkPattern dv x)
  rw [← integral_map hm_get.aemeasurable hm_fn.aestronglyMeasurable,
    map_cond_rangeVector_getD_eq hlam hdv x i,
    integral_volume_planarAnnulus_inter_ball_eq hdv hε]

/-- **Lemma 12 on the conditioned PPP (`0 ≤ ε ≤ dv`)** (`\label{lem12}`). -/
theorem integral_cond_volume_planarAnnulus_inter_ball_of_le {lam : ℝ≥0} (hlam : 0 < lam)
    {dv ε : ℝ} (hdv : 0 < dv) (hε0 : 0 ≤ ε) (hε : ε ≤ dv) (x : PlanarPoint) {k : ℕ} (i : Fin k) :
    ∫ ω, volume.real
        (planarAnnulus ((rangeVector (landmarkPattern dv x ω)).getD i.1 0) ε ∩ ball 0 dv)
        ∂(cond (landmarkPPP lam) {ω | visibleCount dv x ω = k}) =
      (π * ε / (3 * dv ^ 2)) * (8 * dv ^ 3 - 6 * dv ^ 2 * ε + ε ^ 3) := by
  rw [integral_cond_volume_planarAnnulus_inter_ball_eq hlam hdv hε0 x i,
    rangeOverlapFrac_of_mem_Icc hdv hε0 hε]
  field_simp [hdv.ne']

/-- On `dv ≤ ε` (`0 < dv`), `E[|A_i ∩ B(0, dv)|]` saturates at `π * dv ^ 2`. -/
theorem integral_volume_planarAnnulus_inter_ball_of_ge {dv ε : ℝ} (hdv : 0 < dv) (hε : dv ≤ ε) :
    ∫ r, volume.real (planarAnnulus r ε ∩ ball 0 dv) ∂uniformDiskRadiusLaw dv = π * dv ^ 2 := by
  rw [integral_volume_planarAnnulus_inter_ball_eq hdv (hdv.le.trans hε),
    rangeOverlapFrac_of_le hdv hε, mul_one]

/-- Counterexample for `dv < ε` in `\label{lem12}`: cubic formula exceeds `E[|A_i ∩ B(0, dv)|]`. -/
theorem not_integral_volume_planarAnnulus_inter_ball_eq_cubic_of_gt {dv ε : ℝ} (hdv : 0 < dv)
    (hgt : dv < ε) :
    ∫ r, volume.real (planarAnnulus r ε ∩ ball 0 dv) ∂uniformDiskRadiusLaw dv <
      (π * ε / (3 * dv ^ 2)) * (8 * dv ^ 3 - 6 * dv ^ 2 * ε + ε ^ 3) := by
  rw [integral_volume_planarAnnulus_inter_ball_of_ge hdv hgt.le]
  have hdiff : (π * ε / (3 * dv ^ 2)) * (8 * dv ^ 3 - 6 * dv ^ 2 * ε + ε ^ 3) - π * dv ^ 2 =
      π * (ε - dv) ^ 3 * (3 * dv + ε) / (3 * dv ^ 2) := by
    field_simp [hdv.ne']
    ring
  have hsub : 0 < ε - dv := sub_pos.mpr hgt
  have h3 : 0 < 3 * dv + ε := by linarith
  linarith [show 0 < π * (ε - dv) ^ 3 * (3 * dv + ε) / (3 * dv ^ 2) by positivity]

/-- Counterexample for untruncated `|A_i|` in `\label{lem12}` at `dv = 1, ε = 1` (`17π/6 ≠ π`). -/
theorem not_integral_volume_planarAnnulus_eq_cubic :
    ∫ r, volume.real (planarAnnulus r 1) ∂uniformDiskRadiusLaw 1 = 17 * π / 6 ∧
      ∫ r, volume.real (planarAnnulus r 1) ∂uniformDiskRadiusLaw 1 ≠
        (π * 1 / (3 * 1 ^ 2)) * (8 * 1 ^ 3 - 6 * 1 ^ 2 * 1 + 1 ^ 3) := by
  have heval : ∫ r, volume.real (planarAnnulus r 1) ∂uniformDiskRadiusLaw 1 = 17 * π / 6 := by
    have hcongr :
        ∫ r in (0 : ℝ)..1, (2 * r / 1 ^ 2) * volume.real (planarAnnulus r 1) =
          ∫ r in (0 : ℝ)..1, π * (2 * r ^ 3 + 4 * r ^ 2 + 2 * r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le zero_le_one] at hr
      rw [volume_real_planarAnnulus hr.1 zero_le_one, max_eq_right (by linarith [hr.2])]
      ring
    rw [integral_uniformDiskRadiusLaw one_pos, hcongr]
    let F : ℝ → ℝ := fun r ↦ π * (r ^ 4 / 2 + 4 * r ^ 3 / 3 + r ^ 2)
    have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt F (π * (2 * r ^ 3 + 4 * r ^ 2 + 2 * r)) r :=
      fun r _ ↦ by
        convert ((((hasDerivAt_pow 4 r).div_const 2).add (((hasDerivAt_pow 3 r).const_mul
          4).div_const 3)).add (hasDerivAt_pow 2 r)).const_mul π using 1
        norm_num
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop :
      Continuous fun r : ℝ ↦ π * (2 * r ^ 3 + 4 * r ^ 2 + 2 * r)).intervalIntegrable _ _)]
    dsimp [F]
    ring
  refine ⟨heval, fun heq ↦ ?_⟩
  rw [heval] at heq
  linarith [Real.pi_pos]

/-! ### 6. Localizability Bounds (`\label{the3}`), High-Noise Collapse, and Section VI Remark -/

private lemma hasSum_I0 (x : ℝ) :
    HasSum (fun k : ℕ ↦ (x / 2) ^ (2 * k) / ((k.factorial : ℝ) * (k.factorial : ℝ)))
      (besselI 0 x) := by
  simpa using Real.hasSum_besselI_natCast 0 x

private lemma lintegral_csn (lam : ℝ≥0) {dv : ℝ} (hdv : 0 < dv) {g : List ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, g (clockSortedNorms (pat0 dv ω)) ∂landmarkPPP lam =
      ∑' k : ℕ, ofReal (pTerm lam dv k) *
        ∫⁻ r : Fin k → ℝ, g (List.ofFn r) ∂(Measure.pi fun _ : Fin k ↦ uniformDiskRadiusLaw dv) :=
  by
  have := isProb_ud hdv.le
  rw [lintegral_window_ball_landmarkPPP
    (F := fun ω ↦ g (clockSortedNorms (pat0 dv ω))) lam hdv (hg.comp (m_csn_pat dv 0))
    fun ω ↦ by simp [pat0, landmarkPattern_window_ball]]
  refine tsum_congr fun k ↦ congrArg _ ?_
  let sortImg : (Fin k → PlanarPoint) → (Fin k → ℝ) := fun y i ↦
    (clockSortedNorms (Finset.univ.image y)).getD i.1 0
  have hsort : AEMeasurable sortImg (unifPi dv k) :=
    (measurable_pi_iff.mpr fun i ↦
      (measurable_list_getD i.1 0).comp
        ((m_csn_pat dv 0).comp (measurable_tupleToConfig k))).aemeasurable.congr
      ((ae_inj_ball hdv k).mono fun y ⟨_, hb⟩ ↦ by
        ext i
        simp [sortImg, landmarkPattern_tupleToConfig hb])
  have hae : (fun y ↦ g (clockSortedNorms (pat0 dv (tupleToConfig y)))) =ᵐ[unifPi dv k]
      fun y ↦ g (List.ofFn (sortImg y)) :=
    (ae_inj_ball hdv k).mono fun y ⟨hinj, hb⟩ ↦ by
      obtain ⟨τ, hτ⟩ := csn_image_ofFn hinj
      have hof : List.ofFn (sortImg y) = clockSortedNorms (Finset.univ.image y) :=
        List.ext_getElem (by simp [hτ]) fun i _ hi ↦ by
          simp [sortImg, List.getElem?_eq_getElem hi]
      simp [pat0, landmarkPattern_tupleToConfig hb, hof]
  rw [lintegral_congr_ae hae, ← lintegral_map' (measurable_from_list_iff.mp hg k).aemeasurable
    hsort, map_clockSortedNorms_uniformDisk_pi hdv k]

private lemma lintegral_rip_hasSum (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) {S : ℝ}
    (hsum : HasSum (fun k : ℕ ↦ pTerm lam dv k * c k * rangeOverlapFrac dv ε ^ k) S) :
    ∫⁻ ω, ofReal (c (visibleCount dv 0 ω) * ∏ p ∈ pat0 dv ω, rangeIntervalProb dv ε ‖p‖)
      ∂landmarkPPP lam = ofReal S := by
  have := isProb_udr hdv.le
  let g : List ℝ → ℝ≥0∞ := fun l ↦ ofReal (c l.length * (l.map (rangeIntervalProb dv ε)).prod)
  have hg : Measurable g := measurable_from_list_iff.mpr fun k ↦ by
    have heq : (fun r : Fin k → ℝ ↦ g (List.ofFn r)) =
        fun r ↦ ofReal (c k * ∏ i : Fin k, rangeIntervalProb dv ε (r i)) := by
      ext r
      simp [g, List.prod_ofFn]
    rw [heq]
    exact (measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ (m_rip dv ε).comp
      (measurable_pi_apply i))).ennreal_ofReal
  rw [lintegral_congr fun ω ↦ show ofReal (c (visibleCount dv 0 ω) * ∏ p ∈ pat0 dv ω,
      rangeIntervalProb dv ε ‖p‖) = g (clockSortedNorms (pat0 dv ω)) by
        simp only [g, pat0, visibleCount_def, length_clockSortedNorms, prod_csn],
    lintegral_csn lam hdv hg]
  have h1d : ∫⁻ r, ofReal (rangeIntervalProb dv ε r) ∂uniformDiskRadiusLaw dv =
      ofReal (rangeOverlapFrac dv ε) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (m_rip dv
      ε).aestronglyMeasurable 1 (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (rangeIntervalProb_nonneg dv ε r)]
        exact rangeIntervalProb_le_one dv ε r))
      (Eventually.of_forall fun _ ↦ rangeIntervalProb_nonneg _ _ _),
      integral_rangeIntervalProb_eq hdv hε]
  have hm1 := (m_rip dv ε).ennreal_ofReal
  have hterm (k : ℕ) : ofReal (pTerm lam dv k) *
      (∫⁻ r : Fin k → ℝ, g (List.ofFn r) ∂(Measure.pi fun _ : Fin k ↦ uniformDiskRadiusLaw dv)) =
      ofReal (pTerm lam dv k * c k * rangeOverlapFrac dv ε ^ k) := by
    have hmp : Measurable fun r : Fin k → ℝ ↦ ∏ i : Fin k, ofReal (rangeIntervalProb dv ε (r i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ hm1.comp (measurable_pi_apply i)
    have hfun : (fun r : Fin k → ℝ ↦ g (List.ofFn r)) =
        fun r ↦ ofReal (c k) * ∏ i : Fin k, ofReal (rangeIntervalProb dv ε (r i)) := by
      ext r
      simp [g, List.prod_ofFn, ENNReal.ofReal_mul (hc k),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ rangeIntervalProb_nonneg _ _ _]
    rw [hfun, lintegral_const_mul _ hmp,
      lintegral_fintype_prod_eq_prod (fun _ : Fin k ↦ uniformDiskRadiusLaw dv)
        (f := fun _ x ↦ ofReal (rangeIntervalProb dv ε x)) (fun _ ↦ hm1),
      Finset.prod_const, Finset.card_fin, h1d,
      ← ENNReal.ofReal_pow (rangeOverlapFrac_nonneg dv ε), ← ENNReal.ofReal_mul (hc k),
      ← ENNReal.ofReal_mul (pTerm_nonneg lam dv k), ← mul_assoc]
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (mul_nonneg
    (pTerm_nonneg lam dv k) (hc k)) (pow_nonneg (rangeOverlapFrac_nonneg dv ε) k)) hsum.summable,
    hsum.tsum_eq]

private lemma loc_eq_one_sub {α : Type*} (lam : ℝ≥0) {dv : ℝ} {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖)
    {g : Finset PlanarPoint → α} {rel : α → α → Prop}
    (hm : ∀ y, MeasurableSet
      {p : Cfg × Cfg | rel (g (pat0 dv p.1)) (g (landmarkPattern dv y p.2))}) :
    localizabilityProb lam dv x g rel =
      1 - (pppProd lam).real {p | rel (g (pat0 dv p.1)) (g (pat0 dv p.2))} := by
  rw [localizabilityProb_eq_localizabilityProbIndep lam hx g rel (hm x),
    localizabilityProbIndep_eq_one_sub lam dv x g rel (hm x),
    nonLocalizabilityProbIndep_eq_origin lam dv x g rel (hm 0)]

private lemma loc_le_of_imp {α β : Type*} (lam : ℝ≥0) {dv : ℝ} {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖)
    {g₁ : Finset PlanarPoint → α} {r₁ : α → α → Prop}
    {g₂ : Finset PlanarPoint → β} {r₂ : β → β → Prop}
    (hm₁ : ∀ y, MeasurableSet
      {p : Cfg × Cfg | r₁ (g₁ (pat0 dv p.1)) (g₁ (landmarkPattern dv y p.2))})
    (hm₂ : ∀ y, MeasurableSet
      {p : Cfg × Cfg | r₂ (g₂ (pat0 dv p.1)) (g₂ (landmarkPattern dv y p.2))})
    (himp : ∀ s₁ s₂, r₁ (g₁ s₁) (g₁ s₂) → r₂ (g₂ s₁) (g₂ s₂)) :
    localizabilityProb lam dv x g₂ r₂ ≤ localizabilityProb lam dv x g₁ r₁ := by
  rw [loc_eq_one_sub lam hx hm₁, loc_eq_one_sub lam hx hm₂]
  have hmono :
      (pppProd lam).real {p | r₁ (g₁ (pat0 dv p.1)) (g₁ (pat0 dv p.2))} ≤
        (pppProd lam).real {p | r₂ (g₂ (pat0 dv p.1)) (g₂ (pat0 dv p.2))} :=
    measureReal_mono fun _ hp ↦ himp _ _ hp
  linarith

/-- Ordered clockwise range-vector overlap (`rangeTupleDist ≤ ε` on equal-length lists). -/
def orderedRangeOverlap (ε : ℝ) (u v : List ℝ) : Prop :=
  u.length = v.length ∧ rangeTupleDist u v ≤ ε

@[simp, grind =]
theorem orderedRangeOverlap_iff (ε : ℝ) (u v : List ℝ) :
    orderedRangeOverlap ε u v ↔ u.length = v.length ∧ rangeTupleDist u v ≤ ε := by
  unfold orderedRangeOverlap
  rfl

private lemma ms_ordOverlap (dv ε : ℝ) (x y : PlanarPoint) :
    MeasurableSet {p : Cfg × Cfg |
      orderedRangeOverlap ε (clockSortedNorms (landmarkPattern dv x p.1))
        (clockSortedNorms (landmarkPattern dv y p.2))} := by
  simpa only [orderedRangeOverlap_iff, length_clockSortedNorms, ← visibleCount_def] using
    ms_dist_prod measurable_rangeTupleDist dv ε x y

/-- Section VI Remark: unordered range-set localizability never exceeds ordered range-vector. -/
theorem localizabilityProb_rangeSet_le_orderedRange (lam : ℝ≥0) {dv ε : ℝ} {x : PlanarPoint}
    (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x id (rangeSetOverlap ε) ≤
      localizabilityProb lam dv x clockSortedNorms (orderedRangeOverlap ε) :=
  loc_le_of_imp lam hx (ms_ordOverlap dv ε 0) (ms_setOverlap dv ε 0) fun _ _ hp ↦
    ⟨by simpa using hp.1, (rangeSetMatchingDist_le_rangeTupleDist hp.1).trans hp.2⟩

/-- Section VI Remark: ordered range-vector localizability equals Theorem 3's upper bound. -/
theorem localizabilityProb_orderedRange_eq (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x clockSortedNorms (orderedRangeOverlap ε) =
      1 - exp (-2 * meanVisibleCount lam dv) *
        besselI 0 (2 * meanVisibleCount lam dv * sqrt (rangeOverlapFrac dv ε)) := by
  have := isProb_udr hdv.le
  rw [loc_eq_one_sub lam hx (ms_ordOverlap dv ε 0)]
  congr 1
  let m := meanVisibleCount lam dv
  let α := rangeOverlapFrac dv ε
  have hcond (s : Finset PlanarPoint) :
      (landmarkPPP lam) {ω | orderedRangeOverlap ε (clockSortedNorms (pat0 dv ω))
        (clockSortedNorms s)} =
        ofReal (pTerm lam dv s.card * ∏ p ∈ s, rangeIntervalProb dv ε ‖p‖) := by
    let T : Set (List ℝ) := {l | orderedRangeOverlap ε l (clockSortedNorms s)}
    have hTm : MeasurableSet T :=
      (measurableSet_eq_fun measurable_list_length measurable_const).inter
        (measurableSet_le (measurable_rangeTupleDist.comp (measurable_id.prodMk measurable_const))
          measurable_const)
    have h := lintegral_csn lam hdv (Measurable.indicator measurable_const hTm (f := fun _ ↦ 1))
    rw [lintegral_indicator_const_comp (m_csn_pat dv 0) hTm 1, one_mul] at h
    rw [show {ω | orderedRangeOverlap ε (clockSortedNorms (pat0 dv ω)) (clockSortedNorms s)} =
      (fun ω ↦ clockSortedNorms (pat0 dv ω)) ⁻¹' T from rfl, h, tsum_eq_single s.card]
    · have hof : Measurable (List.ofFn : (Fin s.card → ℝ) → List ℝ) :=
        measurable_from_list_iff.mp measurable_id s.card
      have hpre_T : List.ofFn ⁻¹' T = univ.pi fun i ↦ {R : ℝ | |R - snFn s i| ≤ ε} := by
        ext r
        simp [T, ← ofFn_snFn s, rangeTupleDist_ofFn_le_iff, hε]
      rw [lintegral_indicator_const_comp hof hTm 1, one_mul, hpre_T, Measure.pi_pi,
        ENNReal.ofReal_mul (pTerm_nonneg lam dv s.card), ← prod_snFn,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ rangeIntervalProb_nonneg _ _ _]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← prob_uniformDiskRadiusLaw_abs_sub_le hdv hε, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · intro k hk
      have hzero_fn : (fun r : Fin k → ℝ ↦ T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (List.ofFn r)) = 0 := by
        ext r
        simp [T, hk]
      rw [hzero_fn, lintegral_zero_fun, mul_zero]
  have hhasSum : HasSum (fun k : ℕ ↦ pTerm lam dv k * pTerm lam dv k * α ^ k)
      (exp (-2 * m) * besselI 0 (2 * m * sqrt α)) :=
    ((hasSum_I0 (2 * m * sqrt α)).mul_left (exp (-2 * m))).congr_fun fun k ↦ by
      simp only [pTerm, show meanVisibleCount lam dv = m from rfl]
      rw [show 2 * m * sqrt α / 2 = m * sqrt α by ring, mul_pow,
        pow_mul (sqrt α), Real.sq_sqrt (rangeOverlapFrac_nonneg dv ε),
        show -2 * m = -m + -m by ring, Real.exp_add, pow_mul]
      ring
  have hlin : (pppProd lam) {p : Cfg × Cfg |
      orderedRangeOverlap ε (clockSortedNorms (pat0 dv p.1)) (clockSortedNorms (pat0 dv p.2))} =
      ofReal (exp (-2 * m) * besselI 0 (2 * m * sqrt α)) := by
    rw [Measure.prod_apply_symm (ms_ordOverlap dv ε 0 0)]
    refine (lintegral_congr fun ω₂ ↦ ?_).trans
      (lintegral_rip_hasSum lam hdv hε (pTerm_nonneg lam dv) hhasSum)
    change (landmarkPPP lam) {ω₁ | orderedRangeOverlap ε (clockSortedNorms (pat0 dv ω₁))
      (clockSortedNorms (pat0 dv ω₂))} = _
    simpa only [visibleCount_def, pat0] using hcond (pat0 dv ω₂)
  rw [measureReal_def, hlin, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
    (Real.besselI_zero_left_pos _).le)]

/-- Repaired upper bound on range-set localizability (`\label{the3}`, `\label{eq:c3-lb}`). -/
theorem localizabilityProb_rangeSet_le_repaired (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x id (rangeSetOverlap ε) ≤
      1 - exp (-2 * meanVisibleCount lam dv) *
        besselI 0 (2 * meanVisibleCount lam dv * sqrt (rangeOverlapFrac dv ε)) :=
  (localizabilityProb_rangeSet_le_orderedRange lam hx).trans_eq
    (localizabilityProb_orderedRange_eq lam hdv hε hx)

/-- Repaired lower bound on range-set localizability probability (`\label{the3}`). -/
theorem localizabilityProb_rangeSet_ge_repaired (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    1 - exp (meanVisibleCount lam dv ^ 2 * rangeOverlapFrac dv ε - 2 * meanVisibleCount lam dv) ≤
      localizabilityProb lam dv x id (rangeSetOverlap ε) := by
  rw [loc_eq_one_sub lam hx (ms_setOverlap dv ε 0)]
  let m := meanVisibleCount lam dv
  let α := rangeOverlapFrac dv ε
  have hhasSum : HasSum (fun k : ℕ ↦ pTerm lam dv k * (exp (-m) * m ^ k) * α ^ k)
      (exp (m ^ 2 * α - 2 * m)) := by
    have hexp_sum :
        HasSum (fun k : ℕ ↦ exp (-2 * m) * (((k.factorial : ℝ)⁻¹) • (m ^ 2 * α) ^ k))
          (exp (m ^ 2 * α - 2 * m)) := by
      simpa only [← Real.exp_add, show -2 * m + m ^ 2 * α = m ^ 2 * α - 2 * m by ring] using
        ((Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (m ^ 2 * α) :
          HasSum _ (exp (m ^ 2 * α)))).mul_left (exp (-2 * m))
    refine hexp_sum.congr_fun fun k ↦ ?_
    simp only [pTerm, smul_eq_mul, show meanVisibleCount lam dv = m from rfl]
    rw [show -2 * m = -m + -m by ring, Real.exp_add, mul_pow, ← pow_mul]
    ring
  have hlin_le : (pppProd lam) {p : Cfg × Cfg | rangeSetOverlap ε (pat0 dv p.1) (pat0 dv p.2)} ≤
      ofReal (exp (m ^ 2 * α - 2 * m)) := by
    rw [Measure.prod_apply_symm (ms_setOverlap dv ε 0 0)]
    refine (lintegral_mono (g := fun ω₂ ↦
      ofReal ((exp (-m) * m ^ visibleCount dv 0 ω₂) *
        ∏ p ∈ pat0 dv ω₂, rangeIntervalProb dv ε ‖p‖)) fun ω₂ ↦ ?_).trans_eq
      (lintegral_rip_hasSum lam hdv hε
        (fun k ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (meanVisibleCount_nonneg lam dv) _))
        hhasSum)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (landmarkPPP lam) _), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ((prob_rangeSetOverlap_le_repaired lam hdv hε (pat0 dv ω₂)
      ).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (pTerm_nonneg lam dv _)
        ).trans_eq ?_))
    simp only [pat0, visibleCount_def, m, volume_real_planarAnnulus_inter_ball hdv hε,
      mul_div_cancel_left₀ _ (show π * dv ^ 2 ≠ 0 by positivity)]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (pat0 dv ω₂).card)]
  have hr := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  dsimp only [id_eq, m, α, measureReal_def] at hr ⊢
  linarith

/-- High-noise collapse (`dv ≤ ε`): range-set localizability equals count-based localizability. -/
theorem localizabilityProb_rangeSet_eq_of_le (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : dv ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x id (rangeSetOverlap ε) =
      1 - exp (-2 * meanVisibleCount lam dv) * besselI 0 (2 * meanVisibleCount lam dv) := by
  refine le_antisymm ?_ ?_
  · simpa [rangeOverlapFrac_of_le hdv hε] using
      localizabilityProb_rangeSet_le_repaired lam hdv (hdv.le.trans hε) hx
  · refine (localizabilityProb_count_eq lam hdv.le hx).symm.trans_le
      (loc_le_of_imp lam hx (g₂ := Finset.card) (r₂ := (· = ·)) (ms_setOverlap dv ε 0)
        (fun y ↦ ?_) fun _ _ hp ↦ hp.1)
    simp_rw [pat0, ← visibleCount_def]
    exact measurableSet_eq_fun ((m_vc dv 0).comp measurable_fst) ((m_vc dv y).comp measurable_snd)

/-- Counterexamples to literal `\label{the3}` RHS (missing `1 -`) at `(3, 1)` and `(1 / 10, 0)`. -/
theorem not_localizabilityProb_rangeSet_ge_literal_rhs :
    let x : PlanarPoint := !₂[(2 : ℝ), 0]
    let m₁ : ℝ := meanVisibleCount 3 1
    let m₀ : ℝ := meanVisibleCount (1 / 10) 1
    2 * (1 : ℝ) ≤ ‖x‖ ∧
      ¬ (exp ((m₁ ^ 2 * 1 / (3 * 1 ^ 4)) * (8 * 1 ^ 3 - 6 * 1 ^ 2 * 1 + 1 ^ 3) - 2 * m₁) ≤
          localizabilityProb 3 1 x id (rangeSetOverlap 1)) ∧
      ¬ (exp ((m₀ ^ 2 * 0 / (3 * 1 ^ 4)) * (8 * 1 ^ 3 - 6 * 1 ^ 2 * 0 + 0 ^ 3) - 2 * m₀) ≤
          localizabilityProb (1 / 10) 1 x id (rangeSetOverlap 0)) := by
  intro x m₁ m₀
  have hx : 2 * (1 : ℝ) ≤ ‖x‖ := by
    rw [norm_east zero_le_two]
    norm_num
  have hdiag (ε : ℝ) : MeasurableSet {ω : Cfg |
      rangeSetOverlap ε (pat0 1 ω) (landmarkPattern 1 x ω)} :=
    (ms_setOverlap 1 ε 0 x).preimage (measurable_id.prodMk measurable_id)
  refine ⟨hx, not_le.mpr ?_, not_le.mpr ?_⟩
  · have hle1 : localizabilityProb 3 1 x id (rangeSetOverlap 1) ≤ 1 :=
      (localizabilityProb_le_one_sub_exp 3 zero_le_one hx id _ (by simp [rangeSetMatchingDist])
        (hdiag 1)).trans (sub_le_self _ (Real.exp_pos _).le)
    have hm_gt : 2 < m₁ := by
      dsimp [m₁]
      rw [meanVisibleCount_def]
      norm_num
      linarith [Real.pi_gt_three]
    exact hle1.trans_lt (Real.one_lt_exp_iff.mpr (by nlinarith))
  · have hle : localizabilityProb (1 / 10) 1 x id (rangeSetOverlap 0) ≤ 1 - exp (-2 * m₀) :=
      localizabilityProb_le_one_sub_exp (1 / 10) zero_le_one hx id (rangeSetOverlap 0)
        (by simp [rangeSetMatchingDist]) (hdiag 0)
    have hu : (0.8425 : ℝ) < exp (-m₀ / 2) := by
      have hm₀_eq : m₀ = π / 10 := by
        dsimp [m₀]
        rw [meanVisibleCount_def]
        norm_num
        ring
      linarith [Real.add_one_le_exp (-m₀ / 2), Real.pi_lt_d2, hm₀_eq]
    have hexp4 : exp (-m₀ / 2) ^ 4 = exp (-2 * m₀) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hpow : (0.8425 : ℝ) ^ 4 < exp (-2 * m₀) :=
      hexp4 ▸ pow_lt_pow_left₀ hu (by norm_num) (by decide)
    rw [congrArg exp (by ring : (m₀ ^ 2 * 0 / (3 * 1 ^ 4)) *
      (8 * 1 ^ 3 - 6 * 1 ^ 2 * 0 + 0 ^ 3) - 2 * m₀ = -2 * m₀)]
    linarith [show (1 / 2 : ℝ) < (0.8425 : ℝ) ^ 4 by norm_num]

/-- Counterexample to unguarded `\label{the3}` LHS when `dv < ε` (`lam = 1, dv = 1, ε = 2`). -/
theorem not_localizabilityProb_rangeSet_le_literal_lhs :
    let x : PlanarPoint := !₂[(2 : ℝ), 0]
    let m : ℝ := meanVisibleCount 1 1
    2 * (1 : ℝ) ≤ ‖x‖ ∧
      ¬ (localizabilityProb 1 1 x id (rangeSetOverlap 2) ≤
          1 - exp (-2 * m) *
            besselI 0 (2 * m * sqrt ((8 * 1 ^ 3 * 2 - 6 * 1 ^ 2 * 2 ^ 2 + 2 ^ 4) / (3 * 1 ^ 4)))) :=
  by
  intro x m
  have hx : 2 * (1 : ℝ) ≤ ‖x‖ := by
    rw [norm_east zero_le_two]
    norm_num
  refine ⟨hx, not_le.mpr ?_⟩
  rw [localizabilityProb_rangeSet_eq_of_le 1 one_pos (by norm_num : (1 : ℝ) ≤ 2) hx]
  norm_num only
  have hm_pos : 0 < m := meanVisibleCount_pos one_pos one_pos
  have hhalf : 2 * m / 2 < 2 * m * sqrt (8 / 3) / 2 := by
    have hsq : (1 : ℝ) < sqrt (8 / 3) := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    nlinarith
  have hbessel_lt : besselI 0 (2 * m) < besselI 0 (2 * m * sqrt (8 / 3)) :=
    hasSum_lt (i := 1)
      (fun j ↦ div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hhalf.le _) (by positivity))
      (by
        simp only [mul_one, Nat.factorial_one, Nat.cast_one, div_one]
        exact pow_lt_pow_left₀ hhalf (by positivity) two_ne_zero)
      (hasSum_I0 (2 * m)) (hasSum_I0 (2 * m * sqrt (8 / 3)))
  change 1 - exp (-2 * m) * _ < 1 - exp (-2 * m) * _
  nlinarith [Real.exp_pos (-2 * m)]

end Papers.arxiv_2409_09525
