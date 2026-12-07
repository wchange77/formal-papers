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

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2409_09525.PatternMeasurability

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.Lattice
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Section V: Set of Relative Locations (`arXiv:2409.09525v1`)

This module formalizes Section V (*Case 2: Set of Relative Locations*, `\label{sec:case2}`) of
`arXiv:2409.09525v1`:

- **Permutations & worked example (`\label{def:set_relative_loc}`, Eq. (19))**:
  `permPointsSet`, `finite_permPointsSet`, `ncard_permPointsSet` (`= s.card.factorial`), and the
  concrete 3-element worked example `permListSet_one_two_three` (`3! = 6` permutations).
- **Tuple & matching distances (`\label{def:C2-vec-dist}`, `\label{def:C2-set-dist}`)**:
  `relLocTupleDist`, `relLocMatchingDist`, extended `EReal`-valued `relLocVecDist` and
  `relLocSetDist` (`relLocSetDist_eq_iInf`, `relLocSetDist_le_coe_iff`), `noisyRelLocSet` (with
  additive-noise equivalence `mem_noisyRelLocSet_iff_exists_add`), `relLocOverlap`, and
  set-disjointness equivalence `localizabilityProb_noisyRelLocSet_eq`.
- **Conditional overlap & bounds (`\label{lem6}`, `\label{lem7}`, `\label{lem8}`)**:
  `prob_relLocOverlap_eq`, `prob_relLocOverlap_eq_volume`, repaired & interior Lemma 7
  (`prob_relLocOverlap_ge_repaired`, `prob_relLocOverlap_ge_of_interior`), counterexample
  `not_prob_relLocOverlap_ge_literal`, and Lemma 8 (`prob_relLocOverlap_le_truncated`,
  `prob_relLocOverlap_le`).
- **Theorem 2 & high-noise collapse (`\label{the2}`)**:
  `diskBallOverlapFrac`, `localizabilityProb_relLoc_le_repaired`,
  `localizabilityProb_relLoc_ge_repaired`, `localizabilityProb_relLoc_ge`,
  `localizabilityProb_relLoc_eq_count_of_two_mul_le`, and Erratum 2 counterexamples
  (`exists_lam_not_localizabilityProb_relLoc_le_literal`,
  `not_localizabilityProb_relLoc_le_literal_lt_dv`,
  `not_localizabilityProb_relLoc_le_literal_eq_dv`,
  `not_localizabilityProb_relLoc_le_literal`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_09525

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Real Topology

private abbrev Pt := PlanarPoint
private abbrev Cfg := PointConfig PlanarPoint
private abbrev Tup (k : ℕ) := Fin k → PlanarPoint
local notation "b0" => ball (0 : PlanarPoint)
local notation "mvc" => meanVisibleCount
private abbrev pat0 (dv : ℝ) := landmarkPattern dv 0
private abbrev pppProd (lam : ℝ≥0) := (landmarkPPP lam).prod (landmarkPPP lam)
private abbrev unifPi (dv : ℝ) (k : ℕ) := Measure.pi fun _ : Fin k ↦ uniformDisk dv
private abbrev pTerm (lam : ℝ≥0) (dv : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-mvc lam dv) * mvc lam dv ^ k / (k.factorial : ℝ)

/-! ### 1. Tuple Distance, Permutations, Worked Example, and Matching Distance -/

/-- Family `S(g(x))` of all ordered permutations of `s` (`\label{def:set_relative_loc}`). -/
def permPointsSet (s : Finset PlanarPoint) : Set (List PlanarPoint) :=
  {u | u.Perm (clockSortedPoints s)}

theorem permPointsSet_def (s : Finset PlanarPoint) :
    permPointsSet s = {u | u.Perm (clockSortedPoints s)} := by
  unfold permPointsSet
  rfl

@[simp, grind =]
theorem mem_permPointsSet {s : Finset PlanarPoint} {u : List PlanarPoint} :
    u ∈ permPointsSet s ↔ u.Perm (clockSortedPoints s) := by
  rw [permPointsSet_def]
  rfl

/-- Worked example Eq. (19) (Section V, lines 616–620): all `3! = 6` permutations of `{1, 2, 3}`. -/
theorem permListSet_one_two_three :
    {u : List ℕ | u.Perm [1, 2, 3]} =
      {[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]} := by
  ext u
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hu
    have hlen : u.length = 3 := hu.length_eq
    have hnd : u.Nodup := hu.nodup_iff.mpr (by decide)
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have ha : a = 1 ∨ a = 2 ∨ a = 3 := by
        simpa using hu.mem_iff.mp (List.mem_cons_self)
      have hb : b = 1 ∨ b = 2 ∨ b = 3 := by
        simpa using hu.mem_iff.mp (List.mem_cons_of_mem a List.mem_cons_self)
      have hc : c = 1 ∨ c = 2 ∨ c = 3 := by
        simpa using hu.mem_iff.mp
          (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      rcases ha with rfl | rfl | rfl
      · rcases hb with rfl | rfl | rfl
        · exact absurd rfl hnd.1.1
        · rcases hc with rfl | rfl | rfl
          · exact absurd rfl hnd.1.2
          · exact absurd rfl hnd.2
          · simp
        · rcases hc with rfl | rfl | rfl
          · exact absurd rfl hnd.1.2
          · simp
          · exact absurd rfl hnd.2
      · rcases hb with rfl | rfl | rfl
        · rcases hc with rfl | rfl | rfl
          · exact absurd rfl hnd.2
          · exact absurd rfl hnd.1.2
          · simp
        · exact absurd rfl hnd.1.1
        · rcases hc with rfl | rfl | rfl
          · simp
          · exact absurd rfl hnd.1.2
          · exact absurd rfl hnd.2
      · rcases hb with rfl | rfl | rfl
        · rcases hc with rfl | rfl | rfl
          · exact absurd rfl hnd.2
          · simp
          · exact absurd rfl hnd.1.2
        · rcases hc with rfl | rfl | rfl
          · simp
          · exact absurd rfl hnd.2
          · exact absurd rfl hnd.1.2
        · exact absurd rfl hnd.1.1
    · simp at hlen
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- `(2, ∞)` tuple distance `max_i ‖u_i - v_i‖` on lists (`\label{def:C2-vec-dist}`). -/
def relLocTupleDist (u v : List PlanarPoint) : ℝ :=
  (List.zipWith (fun p q ↦ ‖p - q‖) u v).foldr max 0

theorem relLocTupleDist_def (u v : List PlanarPoint) :
    relLocTupleDist u v = (List.zipWith (fun p q ↦ ‖p - q‖) u v).foldr max 0 := by
  unfold relLocTupleDist
  rfl

local notation "rlt" => relLocTupleDist

private lemma rlt_cons (a b : Pt) (u v : List Pt) :
    rlt (a :: u) (b :: v) = max ‖a - b‖ (rlt u v) := by
  simp [relLocTupleDist_def]

private lemma rlt_ofFn_le_iff {k : ℕ} {f g : Tup k} {ε : ℝ} :
    rlt (List.ofFn f) (List.ofFn g) ≤ ε ↔ 0 ≤ ε ∧ ∀ i : Fin k, ‖f i - g i‖ ≤ ε := by
  induction k with
  | zero => simp [relLocTupleDist_def]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, rlt_cons, max_le_iff, ih]
    exact ⟨fun ⟨h0, hε, h⟩ ↦ ⟨hε, Fin.cases h0 fun j ↦ h j⟩,
      fun ⟨hε, h⟩ ↦ ⟨h 0, hε, fun j ↦ h j.succ⟩⟩

theorem relLocTupleDist_nonneg (u v : List PlanarPoint) : 0 ≤ relLocTupleDist u v := by
  rw [relLocTupleDist_def]
  induction List.zipWith (fun p q ↦ ‖p - q‖) u v with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_max_of_le_right ih

theorem relLocTupleDist_le_iff {u v : List PlanarPoint} (h : u.length = v.length) {ε : ℝ} :
    relLocTupleDist u v ≤ ε ↔
      0 ≤ ε ∧ ∀ i : Fin u.length, ‖u[i.1] - v[i.1]'(i.2.trans_eq h)‖ ≤ ε := by
  have hv : (List.ofFn fun i : Fin u.length ↦ v[i.1]'(i.2.trans_eq h)) = v :=
    List.ext_getElem (by simp [h]) fun _ _ _ ↦ by simp
  conv_lhs => rw [← List.ofFn_getElem (xs := u), ← hv]
  exact rlt_ofFn_le_iff

theorem relLocTupleDist_symm (u v : List PlanarPoint) :
    relLocTupleDist u v = relLocTupleDist v u := by
  rw [relLocTupleDist_def, relLocTupleDist_def]
  congr 1
  induction u generalizing v with
  | nil =>
    cases v
    · simp
    · simp
  | cons a u ih =>
    cases v
    · simp
    · simp [norm_sub_rev, ih]

/-- Extended `(2, ∞)` matrix distance `Δ_v(u, v) ∈ ℝ ∪ {∞}` (`\label{def:C2-vec-dist}`), equal to
`⊤` (`∞`) when `u.length ≠ v.length`. -/
def relLocVecDist (u v : List PlanarPoint) : EReal :=
  if u.length = v.length then (relLocTupleDist u v : EReal) else ⊤

theorem relLocVecDist_def (u v : List PlanarPoint) :
    relLocVecDist u v =
      if u.length = v.length then (relLocTupleDist u v : EReal) else ⊤ := by
  unfold relLocVecDist
  rfl

/-- Permutation-matching distance `Δ_s` on relative-location lists (`\label{def:C2-set-dist}`). -/
def relLocMatchingDist (u v : List PlanarPoint) : ℝ :=
  if h : u.length = v.length then
    Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin u.length) ↦
      relLocTupleDist u (List.ofFn fun i : Fin u.length ↦ v[(σ i).1]'(h ▸ (σ i).2))
  else 0

theorem relLocMatchingDist_def (u v : List PlanarPoint) :
    relLocMatchingDist u v =
      if h : u.length = v.length then
        Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin u.length) ↦
          relLocTupleDist u (List.ofFn fun i : Fin u.length ↦ v[(σ i).1]'(h ▸ (σ i).2))
      else 0 := by
  unfold relLocMatchingDist
  rfl

local notation "rlm" => relLocMatchingDist

@[simp, grind =]
theorem relLocMatchingDist_nil_nil : relLocMatchingDist [] [] = 0 := by
  simp [relLocMatchingDist_def, relLocTupleDist_def]

theorem relLocMatchingDist_nonneg (u v : List PlanarPoint) : 0 ≤ relLocMatchingDist u v := by
  rw [relLocMatchingDist_def]
  split_ifs with h
  · exact Finset.le_inf' _ _ fun _ _ ↦ relLocTupleDist_nonneg _ _
  · exact le_rfl

private lemma rlm_of_len {k : ℕ} {u v : List Pt} (hu : u.length = k) (hv : v.length = k) :
    rlm u v = Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin k) ↦
      rlt u (List.ofFn fun i : Fin k ↦ v[(σ i).1]'(hv ▸ (σ i).2)) := by
  subst hu
  simp [relLocMatchingDist_def, hv]

theorem relLocMatchingDist_le_iff {u v : List PlanarPoint} (h : u.length = v.length) {ε : ℝ} :
    relLocMatchingDist u v ≤ ε ↔
      0 ≤ ε ∧ ∃ σ : Equiv.Perm (Fin u.length), ∀ i : Fin u.length,
        ‖u[i.1] - v[(σ i).1]'((σ i).2.trans_eq h)‖ ≤ ε := by
  rw [relLocMatchingDist_def, dite_eq_left_of_eq_true (eq_true h), Finset.inf'_le_iff]
  simp only [Finset.mem_univ, true_and, relLocTupleDist_le_iff List.length_ofFn.symm,
    List.getElem_ofFn]
  exact ⟨fun ⟨σ, hε, hσ⟩ ↦ ⟨hε, σ, hσ⟩, fun ⟨hε, σ, hσ⟩ ↦ ⟨σ, hε, hσ⟩⟩

private lemma rlm_ofFn_le_iff {k : ℕ} {f g : Tup k} {ε : ℝ} :
    rlm (List.ofFn f) (List.ofFn g) ≤ ε ↔
      0 ≤ ε ∧ ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, ‖f i - g (σ i)‖ ≤ ε := by
  simp_rw [rlm_of_len List.length_ofFn List.length_ofFn, Finset.inf'_le_iff, Finset.mem_univ,
    true_and, List.getElem_ofFn, Fin.eta, rlt_ofFn_le_iff]
  exact ⟨fun ⟨σ, hε, h⟩ ↦ ⟨hε, σ, h⟩, fun ⟨hε, σ, h⟩ ↦ ⟨σ, hε, h⟩⟩

private lemma perm_ofFn_iff {k : ℕ} {l : List Pt} (g : Tup k) :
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

theorem relLocMatchingDist_le_iff_perm {u v : List PlanarPoint} (h : u.length = v.length) {ε : ℝ} :
    relLocMatchingDist u v ≤ ε ↔
      ∃ v' : List PlanarPoint, v'.Perm v ∧ relLocTupleDist u v' ≤ ε := by
  rw [relLocMatchingDist_le_iff h]
  let g : Tup u.length := fun i ↦ v[i.1]'(i.2.trans_eq h)
  have hv : List.ofFn g = v := List.ext_getElem (by simp [h]) fun _ _ _ ↦ by simp [g]
  refine ⟨fun ⟨hε, σ, hσ⟩ ↦ ⟨List.ofFn (g ∘ σ), hv ▸ σ.ofFn_comp_perm g, ?_⟩,
    fun ⟨v', hv', hd⟩ ↦ ?_⟩
  · rw [relLocTupleDist_le_iff (by simp)]
    exact ⟨hε, fun i ↦ by simpa [g] using hσ i⟩
  · rcases (perm_ofFn_iff g).mp (hv ▸ hv') with ⟨σ, rfl⟩
    rcases (relLocTupleDist_le_iff (by simp)).mp hd with ⟨hε, hall⟩
    exact ⟨hε, σ, fun i ↦ by simpa [g] using hall i⟩

private lemma rlm_perm_right (u : List Pt) {v₁ v₂ : List Pt} (hv : v₁.Perm v₂) :
    rlm u v₁ = rlm u v₂ := by
  by_cases h : u.length = v₁.length
  · have hiff (ε : ℝ) : rlm u v₁ ≤ ε ↔ rlm u v₂ ≤ ε := by
      rw [relLocMatchingDist_le_iff_perm h, relLocMatchingDist_le_iff_perm (h.trans hv.length_eq)]
      exact exists_congr fun _ ↦ and_congr_left fun _ ↦ ⟨(·.trans hv), (·.trans hv.symm)⟩
    exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)
  · simp [relLocMatchingDist_def, h, hv.length_eq ▸ h]

private lemma rlm_le_symm (u v : List Pt) : rlm u v ≤ rlm v u := by
  by_cases h : u.length = v.length
  · rcases (relLocMatchingDist_le_iff h.symm).mp le_rfl with ⟨h0, σ, hσ⟩
    let e := finCongr h
    refine (relLocMatchingDist_le_iff h).mpr ⟨h0, e.trans (σ.symm.trans e.symm), fun i ↦ ?_⟩
    rw [norm_sub_rev]
    simpa [e] using hσ (σ.symm (e i))
  · simp [relLocMatchingDist_def, h, Ne.symm h]

theorem relLocMatchingDist_symm (u v : List PlanarPoint) :
    relLocMatchingDist u v = relLocMatchingDist v u :=
  le_antisymm (rlm_le_symm u v) (rlm_le_symm v u)

theorem relLocMatchingDist_of_perm {u₁ u₂ v₁ v₂ : List PlanarPoint}
    (hu : u₁.Perm u₂) (hv : v₁.Perm v₂) :
    relLocMatchingDist u₁ v₁ = relLocMatchingDist u₂ v₂ := by
  rw [rlm_perm_right u₁ hv, relLocMatchingDist_symm, rlm_perm_right v₂ hu, relLocMatchingDist_symm]

theorem relLocMatchingDist_triangle {u v w : List PlanarPoint}
    (huv : u.length = v.length) (hvw : v.length = w.length) :
    relLocMatchingDist u w ≤ relLocMatchingDist u v + relLocMatchingDist v w := by
  rcases (relLocMatchingDist_le_iff huv).mp le_rfl with ⟨h1, σ₁, hσ₁⟩
  rcases (relLocMatchingDist_le_iff hvw).mp le_rfl with ⟨h2, σ₂, hσ₂⟩
  rw [relLocMatchingDist_le_iff (huv.trans hvw)]
  let e := finCongr huv
  refine ⟨add_nonneg h1 h2, σ₁.trans (e.trans (σ₂.trans e.symm)), fun i ↦ ?_⟩
  let j := e (σ₁ i)
  let q := v[(σ₁ i).1]'((σ₁ i).2.trans_eq huv)
  let r := w[(σ₂ j).1]'((σ₂ j).2.trans_eq hvw)
  have htri : ‖u[i.1] - r‖ ≤ ‖u[i.1] - q‖ + ‖q - r‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (u[i.1] - q) (q - r)
  simpa [e, j, q, r] using htri.trans (add_le_add (hσ₁ i) (hσ₂ j))

private abbrev spt (s : Finset Pt) (i : Fin s.card) : Pt :=
  (clockSortedPoints s)[i.1]'(i.2.trans_eq (length_clockSortedPoints s).symm)

private lemma ofFn_spt (s : Finset Pt) : List.ofFn (spt s) = clockSortedPoints s :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp [spt]

private lemma spt_injective (s : Finset Pt) : Injective (spt s) := by
  have hnd : (List.ofFn (spt s)).Nodup := by
    rw [ofFn_spt]
    exact nodup_clockSortedPoints s
  exact List.nodup_ofFn.mp hnd

/-- `permPointsSet s` is the range of the injective permutation parametrization
`σ ↦ List.ofFn (spt s ∘ σ)`. -/
private lemma permPointsSet_eq_range (s : Finset Pt) :
    permPointsSet s = Set.range (fun σ : Equiv.Perm (Fin s.card) ↦ List.ofFn (spt s ∘ σ)) := by
  ext u
  rw [mem_permPointsSet, ← ofFn_spt s, perm_ofFn_iff]
  simp [eq_comm]

/-- Finiteness of `permPointsSet s` (`S(X_x)`). -/
theorem finite_permPointsSet (s : Finset PlanarPoint) : (permPointsSet s).Finite := by
  rw [permPointsSet_eq_range]
  exact Set.finite_range _

/-- Exact factorial cardinality `|S(X_x)| = |X_x|!` (Section V, lines 620–625). -/
theorem ncard_permPointsSet (s : Finset PlanarPoint) :
    (permPointsSet s).ncard = s.card.factorial := by
  have hinj : Injective (fun σ : Equiv.Perm (Fin s.card) ↦ List.ofFn (spt s ∘ σ)) := by
    intro σ₁ σ₂ heq
    have hfn : spt s ∘ σ₁ = spt s ∘ σ₂ := List.ofFn_injective heq
    exact Equiv.ext fun i ↦ spt_injective s (congrFun hfn i)
  rw [permPointsSet_eq_range, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Extended permutation-set distance `Δ_s(f(s₁), f(s₂)) ∈ ℝ ∪ {∞}` (`\label{def:C2-set-dist}`),
equal to `⊤` (`∞`) when `s₁.card ≠ s₂.card`. -/
def relLocSetDist (s₁ s₂ : Finset PlanarPoint) : EReal :=
  if s₁.card = s₂.card then
    (relLocMatchingDist (clockSortedPoints s₁) (clockSortedPoints s₂) : EReal)
  else ⊤

theorem relLocSetDist_def (s₁ s₂ : Finset PlanarPoint) :
    relLocSetDist s₁ s₂ =
      if s₁.card = s₂.card then
        (relLocMatchingDist (clockSortedPoints s₁) (clockSortedPoints s₂) : EReal)
      else ⊤ := by
  unfold relLocSetDist
  rfl

/-- `relLocSetDist s₁ s₂` coincides with the infimum `min_{v_i ∈ f(s₁), v_j ∈ f(s₂)} Δ_v(v_i, v_j)`
(`\label{def:C2-set-dist}`). -/
theorem relLocSetDist_eq_iInf (s₁ s₂ : Finset PlanarPoint) :
    relLocSetDist s₁ s₂ =
      ⨅ u ∈ permPointsSet s₁, ⨅ v ∈ permPointsSet s₂, relLocVecDist u v := by
  rw [relLocSetDist_def]
  split_ifs with hcard
  · apply le_antisymm
    · refine le_iInf₂ fun u hu ↦ le_iInf₂ fun v hv ↦ ?_
      rw [mem_permPointsSet] at hu hv
      have huv_len : u.length = v.length := by
        rw [hu.length_eq, hv.length_eq, length_clockSortedPoints, length_clockSortedPoints, hcard]
      rw [relLocVecDist_def]
      simp only [huv_len, ↓reduceIte]
      exact EReal.coe_le_coe_iff.mpr
        ((relLocMatchingDist_of_perm hu hv).symm.trans_le
          ((relLocMatchingDist_le_iff_perm huv_len).mpr ⟨v, .refl v, le_rfl⟩))
    · have hu0 : clockSortedPoints s₁ ∈ permPointsSet s₁ := mem_permPointsSet.mpr (.refl _)
      have hlen : (clockSortedPoints s₁).length = (clockSortedPoints s₂).length := by
        simp [hcard]
      rcases (relLocMatchingDist_le_iff_perm hlen).mp le_rfl with ⟨v, hv, hd⟩
      have hv_mem : v ∈ permPointsSet s₂ := mem_permPointsSet.mpr hv
      have hlen_v : (clockSortedPoints s₁).length = v.length :=
        hlen.trans hv.length_eq.symm
      refine iInf₂_le_of_le (clockSortedPoints s₁) hu0 (iInf₂_le_of_le v hv_mem ?_)
      rw [relLocVecDist_def]
      simp only [hlen_v, ↓reduceIte]
      exact EReal.coe_le_coe_iff.mpr hd
  · symm
    rw [eq_top_iff]
    refine le_iInf₂ fun u hu ↦ le_iInf₂ fun v hv ↦ ?_
    rw [mem_permPointsSet] at hu hv
    have hne : u.length ≠ v.length := by
      rw [hu.length_eq, hv.length_eq, length_clockSortedPoints, length_clockSortedPoints]
      exact hcard
    rw [relLocVecDist_def]
    simp only [hne, ↓reduceIte, le_rfl]

/-- Noisy relative-location measurement set `F_ε(s)` (`\label{eqdef:C2-P-nloc}`). -/
def noisyRelLocSet (ε : ℝ) (s : Finset PlanarPoint) : Set (List PlanarPoint) :=
  {u | u.length = s.card ∧ ∃ v ∈ permPointsSet s, relLocTupleDist u v ≤ ε / 2}

theorem noisyRelLocSet_def (ε : ℝ) (s : Finset PlanarPoint) :
    noisyRelLocSet ε s =
      {u | u.length = s.card ∧ ∃ v ∈ permPointsSet s, relLocTupleDist u v ≤ ε / 2} := by
  unfold noisyRelLocSet
  rfl

/-- Equivalence between additive-noise representation `u = v + n` with `‖n‖_{2, ∞} ≤ ε / 2`
(Eq. (24)) and `noisyRelLocSet ε s` (Eq. (25)) for `0 ≤ ε`. -/
theorem mem_noisyRelLocSet_iff_exists_add {ε : ℝ} (hε : 0 ≤ ε) (s : Finset PlanarPoint)
    (u : List PlanarPoint) :
    u ∈ noisyRelLocSet ε s ↔
      ∃ v ∈ permPointsSet s, ∃ n : List PlanarPoint,
        n.length = v.length ∧
        (∀ i : Fin n.length, ‖n[i.1]‖ ≤ ε / 2) ∧
        u = List.zipWith (· + ·) v n := by
  rw [noisyRelLocSet_def]
  constructor
  · rintro ⟨hlen_u, v, hv, hd⟩
    have hv_len : v.length = s.card := by
      rw [mem_permPointsSet] at hv
      exact hv.length_eq.trans (length_clockSortedPoints s)
    have huv : u.length = v.length := hlen_u.trans hv_len.symm
    have hcoord := ((relLocTupleDist_le_iff huv).mp hd).2
    let n : List Pt := List.ofFn fun i : Fin v.length ↦ u[i.1]'(i.2.trans_eq huv.symm) - v[i.1]
    have hn_len : n.length = v.length := List.length_ofFn
    refine ⟨v, hv, n, hn_len, ?_, ?_⟩
    · intro i
      have hi : i.1 < u.length := (i.2.trans_eq hn_len).trans_eq huv.symm
      simpa [n] using hcoord ⟨i.1, hi⟩
    · refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
      · simp [huv, hn_len]
      · simp only [List.getElem_zipWith, n, List.getElem_ofFn, add_sub_cancel]
  · rintro ⟨v, hv, n, hn_len, hn_bd, rfl⟩
    have hv_len : v.length = s.card := by
      rw [mem_permPointsSet] at hv
      exact hv.length_eq.trans (length_clockSortedPoints s)
    have hzip_len : (List.zipWith (· + ·) v n).length = v.length := by
      simp [hn_len]
    refine ⟨hzip_len.trans hv_len, v, hv, ?_⟩
    refine (relLocTupleDist_le_iff hzip_len).mpr ⟨by positivity, fun i ↦ ?_⟩
    have hi_n : i.1 < n.length := (i.2.trans_eq hzip_len).trans_eq hn_len.symm
    have hsub : (List.zipWith (· + ·) v n)[i.1] - v[i.1]'(i.2.trans_eq hzip_len) = n[i.1] := by
      simp
    rw [hsub]
    exact hn_bd ⟨i.1, hi_n⟩

/-- Relative-location overlap predicate between landmark patterns (`\label{eqdef:C2-P-nloc-p1}`). -/
def relLocOverlap (ε : ℝ) (s₁ s₂ : Finset PlanarPoint) : Prop :=
  s₁.card = s₂.card ∧ relLocMatchingDist (clockSortedPoints s₁) (clockSortedPoints s₂) ≤ ε

theorem relLocOverlap_def (ε : ℝ) (s₁ s₂ : Finset PlanarPoint) :
    relLocOverlap ε s₁ s₂ ↔
      s₁.card = s₂.card ∧ relLocMatchingDist (clockSortedPoints s₁) (clockSortedPoints s₂) ≤ ε := by
  unfold relLocOverlap
  rfl

local notation "rlo" => relLocOverlap

/-- Exact equivalence `Δ_s(f(s₁), f(s₂)) ≤ ε ↔ relLocOverlap ε s₁ s₂` (`\label{def:C2-set-dist}`).
-/
@[simp, grind =]
theorem relLocSetDist_le_coe_iff (ε : ℝ) (s₁ s₂ : Finset PlanarPoint) :
    relLocSetDist s₁ s₂ ≤ (ε : EReal) ↔ relLocOverlap ε s₁ s₂ := by
  rw [relLocSetDist_def, relLocOverlap_def]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem nonempty_inter_noisyRelLocSet_iff (ε : ℝ) (s₁ s₂ : Finset PlanarPoint) :
    (noisyRelLocSet ε s₁ ∩ noisyRelLocSet ε s₂).Nonempty ↔ relLocOverlap ε s₁ s₂ := by
  rw [noisyRelLocSet_def, noisyRelLocSet_def, relLocOverlap_def]
  refine ⟨fun ⟨w, ⟨hw1, v₁, hv₁, hd₁⟩, ⟨hw2, v₂, hv₂, hd₂⟩⟩ ↦ ?_, fun ⟨hcard, hle⟩ ↦ ?_⟩
  · rw [mem_permPointsSet] at hv₁ hv₂
    have hl1 : w.length = v₁.length := by simpa [hv₁.length_eq] using hw1
    have hl2 : w.length = v₂.length := by simpa [hv₂.length_eq] using hw2
    refine ⟨hw1.symm.trans hw2, ?_⟩
    rw [← relLocMatchingDist_of_perm hv₁ hv₂]
    linarith [relLocMatchingDist_triangle hl1.symm hl2,
      relLocMatchingDist_symm v₁ w ▸ (relLocMatchingDist_le_iff_perm hl1).mpr ⟨v₁, .refl _, hd₁⟩,
      (relLocMatchingDist_le_iff_perm hl2).mpr ⟨v₂, .refl _, hd₂⟩]
  · rcases (relLocMatchingDist_le_iff_perm (by simp [hcard])).mp hle with ⟨v₂, hv₂, hd⟩
    let f₂ : Tup s₁.card := fun i ↦ v₂[i.1]'(by simp [hv₂.length_eq, ← hcard])
    have hf₂ : List.ofFn f₂ = v₂ :=
      List.ext_getElem (by simp [hv₂.length_eq, ← hcard]) fun _ _ _ ↦ by simp [f₂]
    rw [← ofFn_spt s₁, ← hf₂, rlt_ofFn_le_iff] at hd
    have hm (a b : Pt) (h : ‖a - b‖ ≤ ε) :
        ‖(2 : ℝ)⁻¹ • (a + b) - a‖ ≤ ε / 2 ∧ ‖(2 : ℝ)⁻¹ • (a + b) - b‖ ≤ ε / 2 := by
      rw [show (2 : ℝ)⁻¹ • (a + b) - a = (2 : ℝ)⁻¹ • (b - a) by module,
        show (2 : ℝ)⁻¹ • (a + b) - b = (2 : ℝ)⁻¹ • (a - b) by module, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_sub_rev]
      exact ⟨by linarith, by linarith⟩
    refine ⟨List.ofFn fun i ↦ (2 : ℝ)⁻¹ • (spt s₁ i + f₂ i),
      ⟨by simp, List.ofFn (spt s₁), mem_permPointsSet.mpr (ofFn_spt s₁ ▸ .refl _),
        rlt_ofFn_le_iff.mpr ⟨by linarith [hd.1], fun i ↦ (hm _ _ (hd.2 i)).1⟩⟩,
      ⟨by simp [hcard], List.ofFn f₂, mem_permPointsSet.mpr (hf₂ ▸ hv₂),
        rlt_ofFn_le_iff.mpr ⟨by linarith [hd.1], fun i ↦ (hm _ _ (hd.2 i)).2⟩⟩⟩

/-- Equivalence between set-disjointness `P[F_ε(0) ∩ F_ε(x) = ∅]` and `localizabilityProb` under
`relLocOverlap ε`. -/
theorem localizabilityProb_noisyRelLocSet_eq (lam : ℝ≥0) (dv ε : ℝ) (x : PlanarPoint) :
    localizabilityProb lam dv x (noisyRelLocSet ε) (fun A B ↦ (A ∩ B).Nonempty) =
      localizabilityProb lam dv x id (relLocOverlap ε) := by
  rw [localizabilityProb_def, localizabilityProb_def]
  congr 2
  ext ω
  simp [nonempty_inter_noisyRelLocSet_iff]

/-! ### 2. Measurability and Empty/Nonempty Decomposition -/

private lemma cont_rlt_ofFn : ∀ m n : ℕ,
    Continuous fun p : Tup m × Tup n ↦ rlt (List.ofFn p.1) (List.ofFn p.2)
  | 0, _ | _ + 1, 0 => by simpa [relLocTupleDist_def] using continuous_const
  | m + 1, n + 1 => by
      have hh : Continuous fun p : Tup (m + 1) × Tup (n + 1) ↦ ‖p.1 0 - p.2 0‖ := by fun_prop
      have ht : Continuous fun p : Tup (m + 1) × Tup (n + 1) ↦ (p.1 ∘ Fin.succ, p.2 ∘ Fin.succ) :=
        by fun_prop
      refine (hh.max ((cont_rlt_ofFn m n).comp ht)).congr fun p ↦ ?_
      rw [List.ofFn_succ, List.ofFn_succ, rlt_cons]
      rfl

@[fun_prop]
theorem measurable_relLocTupleDist :
    Measurable fun p : List PlanarPoint × List PlanarPoint ↦ relLocTupleDist p.1 p.2 :=
  measurable_from_list_prod_iff.mpr fun m n ↦ (cont_rlt_ofFn m n).measurable

@[fun_prop]
theorem measurable_relLocMatchingDist :
    Measurable fun p : List PlanarPoint × List PlanarPoint ↦ relLocMatchingDist p.1 p.2 := by
  refine measurable_from_list_prod_iff.mpr fun m n ↦ ?_
  by_cases hmn : m = n
  · subst hmn
    have heq (p : Tup m × Tup m) :
        rlm (List.ofFn p.1) (List.ofFn p.2) =
          Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
            rlt (List.ofFn p.1) (List.ofFn (p.2 ∘ σ)) := by
      rw [rlm_of_len List.length_ofFn List.length_ofFn]
      simp [Function.comp_def]
    simp_rw [heq]
    refine (Continuous.finset_inf'_apply Finset.univ_nonempty fun σ _ ↦ ?_).measurable
    exact (cont_rlt_ofFn m m).comp
      (show Continuous fun p : Tup m × Tup m ↦ (p.1, p.2 ∘ σ) by fun_prop)
  · have hzero :
        (fun p : Tup m × Tup n ↦ rlm (List.ofFn p.1) (List.ofFn p.2)) = fun _ ↦ 0 := by
      ext p
      simp [relLocMatchingDist_def, hmn]
    rw [hzero]
    exact measurable_const

private lemma mset_relLoc_of {α : Type*} [MeasurableSpace α] {ε : ℝ}
    {c₁ c₂ : α → ℕ} {l₁ l₂ : α → List Pt}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    (hl₁ : Measurable l₁) (hl₂ : Measurable l₂) :
    MeasurableSet {a : α | c₁ a = c₂ a ∧ rlm (l₁ a) (l₂ a) ≤ ε} :=
  (measurableSet_eq_fun hc₁ hc₂).inter
    (measurableSet_le (measurable_relLocMatchingDist.comp (hl₁.prodMk hl₂)) measurable_const)

theorem measurableSet_relLocOverlap_prod (dv ε : ℝ) (x : PlanarPoint) :
    MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      relLocOverlap ε (landmarkPattern dv 0 p.1) (landmarkPattern dv x p.2)} := by
  simp_rw [relLocOverlap_def, ← visibleCount_def]
  exact mset_relLoc_of ((measurable_visibleCount dv 0).comp measurable_fst)
    ((measurable_visibleCount dv x).comp measurable_snd)
    ((measurable_clockSortedPoints_landmarkPattern dv 0).comp measurable_fst)
    ((measurable_clockSortedPoints_landmarkPattern dv x).comp measurable_snd)

theorem measurableSet_relLocOverlap_fixed (dv ε : ℝ) (s : Finset PlanarPoint) :
    MeasurableSet {ω : PointConfig PlanarPoint | relLocOverlap ε (landmarkPattern dv 0 ω) s} := by
  simp_rw [relLocOverlap_def, ← visibleCount_def]
  exact mset_relLoc_of (measurable_visibleCount dv 0) measurable_const
    (measurable_clockSortedPoints_landmarkPattern dv 0) measurable_const

private lemma nonLoc_eq_origin (lam : ℝ≥0) {dv : ℝ} {x : Pt} (hx : 2 * dv ≤ ‖x‖)
    (rel : Finset Pt → Finset Pt → Prop)
    (hm : ∀ y, MeasurableSet {p : Cfg × Cfg | rel (pat0 dv p.1) (landmarkPattern dv y p.2)}) :
    nonLocalizabilityProb lam dv x id rel =
      (pppProd lam).real {p | rel (pat0 dv p.1) (pat0 dv p.2)} := by
  rw [nonLocalizabilityProb_eq_nonLocalizabilityProbIndep lam hx id rel (hm x),
    nonLocalizabilityProbIndep_eq_origin lam dv x id rel (hm 0)]
  rfl

/-- Decomposition of `P_{N-Loc}` into `exp(-2m)` plus `k ≥ 1` (`\label{eqref:C2-first-term}`). -/
theorem nonLocalizabilityProb_relLoc_eq_zero_add_pos (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 ≤ dv)
    (hε : 0 ≤ ε) {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    nonLocalizabilityProb lam dv x id (relLocOverlap ε) =
      Real.exp (-2 * meanVisibleCount lam dv) +
        nonLocalizabilityProb lam dv x id (fun s₁ s₂ ↦ 1 ≤ s₁.card ∧ relLocOverlap ε s₁ s₂) := by
  have hm_pos (y : Pt) : MeasurableSet {p : Cfg × Cfg |
      1 ≤ (pat0 dv p.1).card ∧ rlo ε (pat0 dv p.1) (landmarkPattern dv y p.2)} := by
    simp_rw [pat0, ← visibleCount_def]
    exact (measurableSet_le measurable_const ((measurable_visibleCount dv 0).comp
      measurable_fst)).inter (measurableSet_relLocOverlap_prod dv ε y)
  rw [nonLoc_eq_origin lam hx _ (measurableSet_relLocOverlap_prod dv ε),
    nonLoc_eq_origin lam hx _ hm_pos]
  let S₀ : Set (Cfg × Cfg) := {ω | visibleCount dv 0 ω = 0} ×ˢ {ω | visibleCount dv 0 ω = 0}
  let S₁ : Set (Cfg × Cfg) := {p | 1 ≤ (pat0 dv p.1).card ∧ rlo ε (pat0 dv p.1) (pat0 dv p.2)}
  have hunion : {p : Cfg × Cfg | rlo ε (pat0 dv p.1) (pat0 dv p.2)} = S₀ ∪ S₁ := by
    ext p
    simp only [S₀, S₁, pat0, mem_prod, mem_ofPred_eq, mem_union, relLocOverlap_def,
      visibleCount_def]
    obtain h0 | h0 := eq_or_ne (landmarkPattern dv 0 p.1).card 0
    · have hp1 := Finset.card_eq_zero.mp h0
      exact ⟨fun ⟨hc, _⟩ ↦ Or.inl ⟨h0, hc.symm.trans h0⟩, fun h ↦ h.elim
        (fun ⟨_, hc2⟩ ↦ by simpa [hp1, Finset.card_eq_zero.mp hc2] using hε)
        fun ⟨hg, _⟩ ↦ by omega⟩
    · exact ⟨fun h ↦ Or.inr ⟨Nat.pos_of_ne_zero h0, h⟩,
        fun h ↦ h.elim (fun ⟨hc, _⟩ ↦ absurd hc h0) And.right⟩
  have hdj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun _ hp0 hp1 ↦ by
    rw [mem_prod, mem_ofPred_eq, visibleCount_def] at hp0
    linarith [hp0.1, hp1.1]
  have hprob0 : (landmarkPPP lam).real {ω | visibleCount dv 0 ω = 0} =
      Real.exp (-mvc lam dv) := by
    simpa using prob_visibleCount_eq lam 0 hdv 0
  rw [hunion, measureReal_union hdj (hm_pos 0), measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, hprob0, ← Real.exp_add]
  congr 3
  ring

/-! ### 3. Lemma 6: Exact Conditional Overlap Probability -/

/-- Union over `σ : Equiv.Perm (Fin k)` of `∏ i, closedBall (pts (σ i)) ε` (`\label{lem6}`). -/
def relLocUnionPermSet {k : ℕ} (ε : ℝ) (pts : Fin k → PlanarPoint) : Set (Fin k → PlanarPoint) :=
  ⋃ σ : Equiv.Perm (Fin k),
    {y : Fin k → PlanarPoint | ∀ i : Fin k, y i ∈ closedBall (pts (σ i)) ε}

theorem relLocUnionPermSet_def {k : ℕ} (ε : ℝ) (pts : Fin k → PlanarPoint) :
    relLocUnionPermSet ε pts =
      ⋃ σ : Equiv.Perm (Fin k),
        {y : Fin k → PlanarPoint | ∀ i : Fin k, y i ∈ closedBall (pts (σ i)) ε} := by
  unfold relLocUnionPermSet
  rfl

@[simp, grind =]
theorem mem_relLocUnionPermSet {k : ℕ} {ε : ℝ} {pts y : Fin k → PlanarPoint} :
    y ∈ relLocUnionPermSet ε pts ↔
      ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, y i ∈ closedBall (pts (σ i)) ε := by
  simp [relLocUnionPermSet_def]

theorem measurableSet_relLocUnionPermSet {k : ℕ} (ε : ℝ) (pts : Fin k → PlanarPoint) :
    MeasurableSet (relLocUnionPermSet ε pts) := by
  rw [relLocUnionPermSet_def]
  refine MeasurableSet.iUnion fun σ ↦ ?_
  have heq : {y : Tup k | ∀ i, y i ∈ closedBall (pts (σ i)) ε} =
      Set.univ.pi fun i ↦ closedBall (pts (σ i)) ε := by
    ext y
    simp
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall

private lemma unifDisk_real_eq {dv : ℝ} (hdv : 0 < dv) (A : Set Pt) :
    (uniformDisk dv).real A = volume.real (A ∩ b0 dv) / (π * dv ^ 2) := by
  rw [measureReal_def, uniformDisk_def, uniformBallMeasure_apply hdv.ne' A, ENNReal.toReal_div,
    inter_comm, ← measureReal_def, ← measureReal_def, volume_real_planarBall 0 hdv.le]

private lemma ae_inj_ball_pi {dv : ℝ} (hdv : 0 < dv) (k : ℕ) :
    ∀ᵐ y ∂unifPi dv k, Injective y ∧ ∀ i : Fin k, y i ∈ b0 dv := by
  let U := uniformDisk dv
  have := isProbabilityMeasure_uniformDisk hdv.le
  have := nullSingletonClass_uniformDisk hdv
  have hdiag : ∀ᵐ p : Pt × Pt ∂U.prod U, p.1 ≠ p.2 := by
    have hset : {p : Pt × Pt | ¬ p.1 ≠ p.2} = {p | p.1 = p.2} := by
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
  have hall : ∀ᵐ y ∂unifPi dv k, ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → y i₁ ≠ y i₂ := by
    rw [ae_all_iff]
    intro i₁
    rw [ae_all_iff]
    intro i₂
    exact if h : i₁ = i₂ then Eventually.of_forall fun _ hne ↦ absurd h hne else
      ((measurePreserving_eval_pair (fun _ : Fin k ↦ U) h).quasiMeasurePreserving.ae hdiag).mono
      fun _ hne _ ↦ hne
  refine (hall.mono fun y hy i₁ i₂ h12 ↦ ?_).and
    (ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ U)
      i).quasiMeasurePreserving.ae (ae_mem_ball_uniformDisk hdv))
  by_contra hne
  exact hy i₁ i₂ hne h12

/-- **Lemma 6** (`\label{lem6}`): Conditional overlap probability under `landmarkPPP lam`. -/
theorem prob_relLocOverlap_eq (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (s : Finset PlanarPoint) :
    (landmarkPPP lam).real {ω | relLocOverlap ε (landmarkPattern dv 0 ω) s} =
      (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
        (s.card.factorial : ℝ)) *
      (Measure.pi fun _ : Fin s.card ↦ uniformDisk dv).real
        (relLocUnionPermSet ε fun i ↦
          (clockSortedPoints s)[i.1]'(i.2.trans_eq (length_clockSortedPoints s).symm)) := by
  let E : Set Cfg := {ω | rlo ε (pat0 dv ω) s}
  have hE : E = E ∩ {ω | visibleCount dv 0 ω = s.card} := by
    symm
    refine inter_eq_left.mpr fun _ h ↦ ?_
    rw [mem_ofPred_eq, visibleCount_def]
    exact h.1
  change (landmarkPPP lam).real E = _
  rw [hE, prob_real_window_ball_inter_visibleCount_eq lam hdv s.card
    (measurableSet_relLocOverlap_fixed dv ε s) (fun ω ↦ by simp [landmarkPattern_window_ball])]
  congr 1
  refine measureReal_congr ?_
  filter_upwards [ae_inj_ball_pi hdv s.card] with y ⟨hi, hb⟩
  have hperm : (clockSortedPoints (Finset.univ.image y)).Perm (List.ofFn y) :=
    (List.perm_ext_iff_of_nodup (nodup_clockSortedPoints _) (List.nodup_ofFn.mpr hi)).mpr fun _ ↦
      by simp [List.mem_ofFn]
  change rlo ε (pat0 dv (tupleToConfig y)) s ↔ y ∈ relLocUnionPermSet ε (spt s)
  rw [pat0, landmarkPattern_tupleToConfig hb, relLocOverlap_def,
    relLocMatchingDist_of_perm hperm (.refl _), ← ofFn_spt s, rlm_ofFn_le_iff]
  simp [Finset.card_image_of_injective _ hi, hε, mem_closedBall, dist_eq_norm]

/-- **Lemma 6 (Lebesgue volume form)** (`\label{lem6}`). -/
theorem prob_relLocOverlap_eq_volume (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (s : Finset PlanarPoint) :
    (landmarkPPP lam).real {ω | relLocOverlap ε (landmarkPattern dv 0 ω) s} =
      (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
        (s.card.factorial : ℝ)) *
      ((Measure.pi fun _ : Fin s.card ↦ (volume : Measure PlanarPoint)).real
        (relLocUnionPermSet ε
          (fun i : Fin s.card ↦
            (clockSortedPoints s)[i.1]'(i.2.trans_eq (length_clockSortedPoints s).symm)) ∩
          Set.univ.pi fun _ : Fin s.card ↦ ball (0 : PlanarPoint) dv) /
        (π * dv ^ 2) ^ s.card) := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  rw [prob_relLocOverlap_eq lam hdv hε s]
  congr 1
  have hpi : unifPi dv s.card =
      ((ENNReal.ofReal (π * dv ^ 2))⁻¹) ^ s.card •
        Measure.pi fun _ : Fin s.card ↦ (volume : Measure Pt).restrict (b0 dv) :=
    Measure.pi_eq fun t ht ↦ by
      simp_rw [smul_apply, smul_eq_mul, Measure.pi_pi, Measure.restrict_apply (ht _),
        uniformDisk_def, uniformBallMeasure_apply hdv.ne', volume_planarBall 0 hdv.le, inter_comm,
        div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_comm]
  change (unifPi dv s.card).real (relLocUnionPermSet ε (spt s)) = _
  rw [measureReal_def, hpi, ← Measure.restrict_pi_pi, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_relLocUnionPermSet ε (spt s)), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), inv_pow,
    ← measureReal_def, inv_mul_eq_div]

/-! ### 4. Lemma 7, Erratum 1 Counterexample, and Lemma 8 -/

private abbrev dod (dv ε : ℝ) (z : PlanarPoint) : ℝ :=
  volume.real (closedBall z ε ∩ b0 dv) / (π * dv ^ 2)

private lemma dod_nonneg (dv ε : ℝ) (z : Pt) : 0 ≤ dod dv ε z :=
  div_nonneg measureReal_nonneg (by positivity)

private lemma dod_le_one {dv : ℝ} (hdv : 0 < dv) (ε : ℝ) (z : Pt) : dod dv ε z ≤ 1 := by
  rw [dod, div_le_one (by positivity), ← volume_real_planarBall 0 hdv.le]
  exact measureReal_mono inter_subset_right measure_ball_lt_top.ne

private lemma vol_closedBall (p : Pt) {ε : ℝ} (hε : 0 ≤ ε) :
    volume.real (closedBall p ε) = π * ε ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hε,
    ← ENNReal.ofReal_mul (pow_nonneg hε 2), ENNReal.toReal_ofReal (by positivity), mul_comm]

private lemma dod_le_sq_div {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε) (z : Pt) :
    dod dv ε z ≤ (ε / dv) ^ 2 :=
  (div_le_div_of_nonneg_right ((measureReal_mono (inter_subset_left (t := b0 dv))
    measure_closedBall_lt_top.ne).trans_eq (vol_closedBall z hε)) (by positivity)).trans_eq
    (by field_simp [Real.pi_pos.ne', hdv.ne'])

private lemma unifPi_real_perm {dv : ℝ} (hdv : 0 < dv) (ε : ℝ) (s : Finset Pt)
    (σ : Equiv.Perm (Fin s.card)) :
    (unifPi dv s.card).real {y | ∀ i, y i ∈ closedBall (spt s (σ i)) ε} = ∏ p ∈ s, dod dv ε p := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  have hpi_set : {y : Tup s.card | ∀ i, y i ∈ closedBall (spt s (σ i)) ε} =
      Set.univ.pi fun i ↦ closedBall (spt s (σ i)) ε := by
    ext y
    simp
  rw [hpi_set, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, unifDisk_real_eq hdv]
  rw [Equiv.prod_comp σ fun j ↦ dod dv ε (spt s j)]
  change (∏ i : Fin s.card, (dod dv ε ∘ spt s) i) = _
  rw [← List.prod_ofFn, ← List.map_ofFn, ofFn_spt,
    ((clockSortedPoints_perm s).map (dod dv ε)).prod_eq, Finset.prod_map_toList]

/-- **Sharp Repaired Lemma 7** (`\label{lem7}`): Lower bound with boundary-truncated disk areas. -/
theorem prob_relLocOverlap_ge_repaired (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (s : Finset PlanarPoint) :
    (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
      (s.card.factorial : ℝ)) *
      ∏ p ∈ s, (volume.real (closedBall p ε ∩ ball (0 : PlanarPoint) dv) / (π * dv ^ 2)) ≤
      (landmarkPPP lam).real {ω | relLocOverlap ε (landmarkPattern dv 0 ω) s} := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  have hm0 := meanVisibleCount_nonneg lam dv
  rw [prob_relLocOverlap_eq lam hdv hε s]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact unifPi_real_perm hdv ε s 1 ▸ measureReal_mono fun y hy ↦ mem_relLocUnionPermSet.mpr ⟨1, hy⟩

/-- **Interior Recovery of Literal Lemma 7** (`\label{lem7}`) when `∀ p ∈ s, ‖p‖ + ε ≤ dv`. -/
theorem prob_relLocOverlap_ge_of_interior (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {s : Finset PlanarPoint} (hint : ∀ p ∈ s, ‖p‖ + ε ≤ dv) :
    (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
      (s.card.factorial : ℝ)) * (ε ^ 2 / dv ^ 2) ^ s.card ≤
      (landmarkPPP lam).real {ω | relLocOverlap ε (landmarkPattern dv 0 ω) s} := by
  have hterm : ∀ p ∈ s, dod dv ε p = ε ^ 2 / dv ^ 2 := fun p hp ↦ by
    have hsub : ball p ε ⊆ closedBall p ε ∩ b0 dv := fun y hy ↦
      ⟨ball_subset_closedBall hy, mem_ball.mpr (by
        linarith [dist_triangle y p 0, mem_ball.mp hy, dist_zero_right p ▸ hint p hp])⟩
    have hv : volume.real (closedBall p ε ∩ b0 dv) = π * ε ^ 2 :=
      le_antisymm
        ((measureReal_mono inter_subset_left measure_closedBall_lt_top.ne).trans_eq
          (vol_closedBall p hε))
        ((volume_real_planarBall p hε).symm.trans_le (measureReal_mono hsub
          ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne))
    dsimp [dod]
    rw [hv]
    field_simp [Real.pi_pos.ne', hdv.ne']
  have hrep := prob_relLocOverlap_ge_repaired lam hdv hε s
  rwa [Finset.prod_congr rfl hterm, Finset.prod_const] at hrep

private lemma norm_east {r : ℝ} (hr : 0 ≤ r) : ‖(!₂[r, 0] : Pt)‖ = r := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq hr]

private lemma vol_inter_le_sub {dv ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδd : 4 * δ ≤ dv) (hδε : 4 * δ ≤ ε) {z : Pt}
    (hz : z ∈ closedBall (!₂[dv - δ, 0] : Pt) δ) :
    volume.real (closedBall z ε ∩ b0 dv) ≤ π * ε ^ 2 - π * δ ^ 2 := by
  let cin : Pt := !₂[dv - δ, 0]
  let cout : Pt := !₂[dv + δ, 0]
  have hs : cout - cin = !₂[2 * δ, 0] := by
    ext i
    fin_cases i
    · simp [cin, cout]
      ring
    · simp [cin, cout]
  have hdc : dist cout cin = 2 * δ := by
    rw [dist_eq_norm, hs, norm_east (by linarith)]
  have hdj : Disjoint (closedBall z ε ∩ b0 dv) (ball cout δ) :=
    Set.disjoint_left.mpr fun y h1 h2 ↦ by
      linarith [dist_triangle cout y 0, dist_comm cout y, mem_ball.mp h2, mem_ball.mp h1.2,
        (dist_zero_right cout).trans (norm_east (by linarith))]
  have hsub : closedBall z ε ∩ b0 dv ∪ ball cout δ ⊆ closedBall z ε :=
    union_subset inter_subset_left fun y hy ↦ mem_closedBall.mpr (by
      linarith [dist_triangle4 y cout cin z, mem_ball.mp hy, dist_comm cin z, mem_closedBall.mp hz])
  have hle : volume.real (closedBall z ε ∩ b0 dv ∪ ball cout δ) ≤ volume.real (closedBall z ε) :=
    measureReal_mono hsub measure_closedBall_lt_top.ne
  rw [measureReal_union hdj measurableSet_ball ((measure_mono inter_subset_right).trans_lt
    measure_ball_lt_top).ne measure_ball_lt_top.ne, volume_real_planarBall cout hδ0.le,
    vol_closedBall z hε.le] at hle
  linarith

/-- **Truncated Lemma 8** (`\label{lem8}`): Union bound over all `k!` permutations. -/
theorem prob_relLocOverlap_le_truncated (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (s : Finset PlanarPoint) :
    (landmarkPPP lam).real {ω | relLocOverlap ε (landmarkPattern dv 0 ω) s} ≤
      (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
        (s.card.factorial : ℝ)) *
      min 1 ((s.card.factorial : ℝ) *
        ∏ p ∈ s, (volume.real (closedBall p ε ∩ ball (0 : PlanarPoint) dv) / (π * dv ^ 2))) := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  have hm0 := meanVisibleCount_nonneg lam dv
  rw [prob_relLocOverlap_eq lam hdv hε s]
  refine mul_le_mul_of_nonneg_left (le_min measureReal_le_one ?_) (by positivity)
  rw [relLocUnionPermSet_def]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  change (∑ σ : Equiv.Perm (Fin s.card),
    (unifPi dv s.card).real {y | ∀ i, y i ∈ closedBall (spt s (σ i)) ε}) ≤ _
  rw [Finset.sum_congr rfl fun σ _ ↦ unifPi_real_perm hdv ε s σ, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Erratum 1 Counterexample (`\label{lem7}`)** (`lam = 1, dv = 1, ε = 1/2, s = {!₂[3/4, 0]}`). -/
theorem not_prob_relLocOverlap_ge_literal :
    (!₂[(3 / 4 : ℝ), 0] : PlanarPoint) ∈ ball (0 : PlanarPoint) 1 ∧
      (landmarkPPP 1).real
          {ω | relLocOverlap (1 / 2) (landmarkPattern 1 0 ω) {!₂[(3 / 4 : ℝ), 0]}} <
        (Real.exp (-meanVisibleCount 1 1) * meanVisibleCount 1 1 ^ 1 /
          ((1 : ℕ).factorial : ℝ)) * ((π * (1 / 2 : ℝ) ^ 2) / (π * (1 : ℝ) ^ 2)) ^ 1 := by
  let p : Pt := !₂[(3 / 4 : ℝ), 0]
  let c : Pt := !₂[(1 : ℝ) - 1 / 8, 0]
  have hc : c - p = !₂[(1 / 8 : ℝ), 0] := by
    ext i
    fin_cases i
    · simp [p, c]
      ring
    · simp [p, c]
  have hp : p ∈ closedBall c (1 / 8) := by
    rw [mem_closedBall, dist_comm, dist_eq_norm, hc, norm_east (by norm_num)]
  have hp_ball : p ∈ ball (0 : PlanarPoint) 1 := by
    rw [mem_ball, dist_zero_right, norm_east (by norm_num)]
    norm_num
  refine ⟨hp_ball, (prob_relLocOverlap_le_truncated 1 one_pos (by norm_num) {p}).trans_lt ?_⟩
  simp only [Finset.card_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
    Finset.prod_singleton]
  refine mul_lt_mul_of_pos_left ((min_le_right 1 _).trans_lt ?_)
    (mul_pos (Real.exp_pos _) (meanVisibleCount_pos one_pos one_pos))
  have hle := vol_inter_le_sub (dv := 1) (ε := 1 / 2) (δ := 1 / 8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp
  exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity)

/-- **Lemma 8 (Unconditional Literal Upper Bound)** (`\label{lem8}`). -/
theorem prob_relLocOverlap_le (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (s : Finset PlanarPoint) :
    (landmarkPPP lam).real {ω | relLocOverlap ε (landmarkPattern dv 0 ω) s} ≤
      (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
        (s.card.factorial : ℝ)) * min 1 ((s.card.factorial : ℝ) * (ε / dv) ^ (2 * s.card)) := by
  have hm0 := meanVisibleCount_nonneg lam dv
  refine (prob_relLocOverlap_le_truncated lam hdv hε s).trans
    (mul_le_mul_of_nonneg_left
      (min_le_min_left 1 (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      (by positivity))
  rw [pow_mul, ← Finset.prod_const]
  gcongr with p
  exact dod_le_sq_div hdv hε p

/-! ### 5. Theorem 2: Repaired Bounds, High-Noise Collapse, and Counterexamples -/

/-- Expected boundary-truncated disk overlap fraction under `uniformDisk dv`. -/
def diskBallOverlapFrac (dv ε : ℝ) : ℝ :=
  ∫ z, volume.real (closedBall z ε ∩ ball (0 : PlanarPoint) dv) / (π * dv ^ 2) ∂uniformDisk dv

theorem diskBallOverlapFrac_def (dv ε : ℝ) :
    diskBallOverlapFrac dv ε =
      ∫ z, volume.real (closedBall z ε ∩ ball (0 : PlanarPoint) dv) /
        (π * dv ^ 2) ∂uniformDisk dv := by
  unfold diskBallOverlapFrac
  rfl

local notation "dof" => diskBallOverlapFrac

private lemma measurable_dod (dv ε : ℝ) : Measurable (dod dv ε) := by
  let S : Set (Pt × Pt) := (fun p : Pt × Pt ↦ (p.2 - p.1, p.2)) ⁻¹' (closedBall 0 ε ×ˢ b0 dv)
  have heq : (fun z : Pt ↦ (volume : Measure Pt) (closedBall z ε ∩ b0 dv)) = fun z ↦
      ∫⁻ y, S.indicator 1 (z, y) ∂(volume : Measure Pt) := funext fun z ↦ by
    rw [← lintegral_indicator_one (measurableSet_closedBall.inter measurableSet_ball)]
    refine lintegral_congr fun y ↦ ?_
    have hmem : (z, y) ∈ S ↔ y ∈ closedBall z ε ∩ b0 dv := by
      simp [S, mem_closedBall, mem_ball, dist_eq_norm]
    by_cases hy : y ∈ closedBall z ε ∩ b0 dv
    · simp [hmem, hy]
    · simp [hmem, hy]
  exact ((heq ▸ Measurable.lintegral_prod_right' (measurable_one.indicator
    ((measurableSet_closedBall.prod measurableSet_ball).preimage (by fun_prop)))).ennreal_toReal
    |>.div_const _)

private lemma integrable_dod {dv : ℝ} (hdv : 0 < dv) (ε : ℝ) :
    Integrable (dod dv ε) (uniformDisk dv) := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  refine Integrable.of_bound (measurable_dod dv ε).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (dod_nonneg dv ε z)]
  exact dod_le_one hdv ε z

theorem diskBallOverlapFrac_nonneg (dv ε : ℝ) : 0 ≤ diskBallOverlapFrac dv ε :=
  integral_nonneg fun z ↦ dod_nonneg dv ε z

theorem diskBallOverlapFrac_le_min {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε) :
    diskBallOverlapFrac dv ε ≤ min 1 ((ε / dv) ^ 2) := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  exact (integral_mono (integrable_dod hdv ε) (integrable_const (min 1 ((ε / dv) ^ 2)))
    fun z ↦ le_min (dod_le_one hdv ε z) (dod_le_sq_div hdv hε z)).trans_eq (by simp)

private lemma dof_le_sq_sub {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 < ε) :
    dof dv ε ≤ (ε / dv) ^ 2 - (min (dv / 4) (ε / 4) / dv) ^ 4 := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  let δ : ℝ := min (dv / 4) (ε / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  let cin : Pt := !₂[dv - δ, 0]
  let W : Set Pt := ball cin δ
  have hW_sub : W ⊆ b0 dv := fun z hz ↦ mem_ball.mpr (by
    linarith [dist_triangle z cin 0, mem_ball.mp hz, min_le_left (dv / 4) (ε / 4),
      (dist_zero_right cin).trans (norm_east (by linarith [min_le_left (dv / 4) (ε / 4)]))])
  have hpt (z : Pt) : dod dv ε z ≤ (ε / dv) ^ 2 - W.indicator (fun _ ↦ (δ / dv) ^ 2) z := by
    by_cases hz : z ∈ W
    · rw [indicator_of_mem hz]
      exact (div_le_div_of_nonneg_right (vol_inter_le_sub hε hδ0
        (by linarith [min_le_left (dv / 4) (ε / 4)]) (by linarith [min_le_right (dv / 4) (ε / 4)])
        (ball_subset_closedBall hz)) (by positivity)).trans_eq
        (by field_simp [Real.pi_pos.ne', hdv.ne'])
    · rw [indicator_of_notMem hz, sub_zero]
      exact dod_le_sq_div hdv hε.le z
  have hI : Integrable (W.indicator fun _ ↦ (δ / dv) ^ 2) (uniformDisk dv) :=
    (integrable_const ((δ / dv) ^ 2)).indicator measurableSet_ball
  refine (integral_mono (integrable_dod hdv ε) ((integrable_const _).sub hI) hpt).trans_eq ?_
  dsimp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hI, integral_indicator_const _ measurableSet_ball,
    integral_const, probReal_univ, one_smul, smul_eq_mul, unifDisk_real_eq hdv,
    inter_eq_left.mpr hW_sub, volume_real_planarBall cin hδ0.le]
  field_simp [Real.pi_pos.ne', hdv.ne']
  rfl

theorem diskBallOverlapFrac_lt_sq_div {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 < ε) :
    diskBallOverlapFrac dv ε < (ε / dv) ^ 2 := by
  have hδ : 0 < min (dv / 4) (ε / 4) / dv := div_pos (lt_min (by linarith) (by linarith)) hdv
  linarith [dof_le_sq_sub hdv hε, pow_pos hδ 4]

@[simp, grind =]
theorem diskBallOverlapFrac_zero (dv : ℝ) : diskBallOverlapFrac dv 0 = 0 := by
  have hz : (fun z : Pt ↦ dod dv 0 z) = fun _ ↦ 0 := funext fun z ↦ by
    rw [dod, measureReal_def, measure_mono_null (fun y hy ↦ by simpa using hy.1)
      (measure_singleton z), ENNReal.toReal_zero, zero_div]
  rw [diskBallOverlapFrac_def, hz, integral_zero]

theorem diskBallOverlapFrac_eq_one_of_two_mul_le {dv ε : ℝ} (hdv : 0 < dv) (hε : 2 * dv ≤ ε) :
    diskBallOverlapFrac dv ε = 1 := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  rw [diskBallOverlapFrac_def, integral_congr_ae (g := fun _ ↦ 1)]
  · simp
  · filter_upwards [ae_mem_ball_uniformDisk hdv] with z hz
    have hsub : b0 dv ⊆ closedBall z ε := fun y hy ↦ mem_closedBall.mpr (by
      linarith [dist_triangle y 0 z, mem_ball.mp hy, dist_comm 0 z, mem_ball.mp hz])
    rw [inter_eq_right.mpr hsub, volume_real_planarBall 0 hdv.le, div_self (by positivity)]

private lemma hasSum_I0 (x : ℝ) :
    HasSum (fun k : ℕ ↦ (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) (Real.besselI 0 x) := by
  have h0 :
      HasSum
        (fun k : ℕ ↦ (x / 2) ^ (2 * k + (0 : ℕ)) / ((k.factorial : ℝ) * ((k + 0).factorial : ℝ)))
        (Real.besselI 0 x) := by
    simpa only [Nat.cast_zero] using Real.hasSum_besselI_natCast 0 x
  refine h0.congr_fun fun k ↦ ?_
  rw [add_zero, Nat.add_zero, sq]

private lemma loc_eq_sub (lam : ℝ≥0) {dv ε : ℝ} {x : Pt} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x id (rlo ε) =
      1 - (pppProd lam).real {p | rlo ε (pat0 dv p.1) (pat0 dv p.2)} := by
  rw [localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x id (rlo ε)
    ((measurableSet_relLocOverlap_prod dv ε x).preimage (measurable_id.prodMk measurable_id)),
    nonLoc_eq_origin lam hx _ (measurableSet_relLocOverlap_prod dv ε)]

private lemma lint_prod_dod {dv : ℝ} (hdv : 0 < dv) (ε : ℝ) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    ∫⁻ z : Tup k, ENNReal.ofReal (c * ∏ i : Fin k, dod dv ε (z i)) ∂unifPi dv k =
      ENNReal.ofReal (c * dof dv ε ^ k) := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  have hm1 := (measurable_dod dv ε).ennreal_ofReal
  have heq : (fun z : Tup k ↦ ENNReal.ofReal (c * ∏ i : Fin k, dod dv ε (z i))) = fun z ↦
      ENNReal.ofReal c * ∏ i : Fin k, ENNReal.ofReal (dod dv ε (z i)) := funext fun z ↦ by
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ dod_nonneg dv ε _]
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin k ↦ uniformDisk dv)
      (f := fun _ z ↦ ENNReal.ofReal (dod dv ε z)) (fun _ ↦ hm1),
    Finset.prod_const, Finset.card_fin,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_dod hdv ε)
      (Eventually.of_forall (dod_nonneg dv ε)),
    ← diskBallOverlapFrac_def, ← ENNReal.ofReal_pow (diskBallOverlapFrac_nonneg dv ε),
    ← ENNReal.ofReal_mul hc]

private lemma orig_bounds (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε) :
    Real.exp (-2 * mvc lam dv) * Real.besselI 0 (2 * mvc lam dv * Real.sqrt (dof dv ε)) ≤
      (pppProd lam).real {q | rlo ε (pat0 dv q.1) (pat0 dv q.2)} ∧
    (pppProd lam).real {q | rlo ε (pat0 dv q.1) (pat0 dv q.2)} ≤
      Real.exp (mvc lam dv ^ 2 * dof dv ε - 2 * mvc lam dv) := by
  let m := mvc lam dv
  have hm0 : 0 ≤ m := meanVisibleCount_nonneg lam dv
  let p := dof dv ε
  have hp0 : 0 ≤ p := diskBallOverlapFrac_nonneg dv ε
  let E₀ : Set (Cfg × Cfg) := {q | rlo ε (pat0 dv q.1) (pat0 dv q.2)}
  let F (ω₂ : Cfg) := (landmarkPPP lam) {ω₁ | rlo ε (pat0 dv ω₁) (pat0 dv ω₂)}
  let J (k : ℕ) := ∫⁻ z : Tup k, F (tupleToConfig z) ∂unifPi dv k
  have hP₀ : (pppProd lam) E₀ = ∑' k : ℕ, ENNReal.ofReal (pTerm lam dv k) * J k := by
    have hFm : Measurable F :=
      (show F = fun ω₂ ↦ ∫⁻ ω₁, E₀.indicator 1 (ω₁, ω₂) ∂landmarkPPP lam from funext fun _ ↦
        (lintegral_indicator_one (measurable_prodMk_right
          (measurableSet_relLocOverlap_prod dv ε 0))).symm) ▸
        Measurable.lintegral_prod_left'
          (measurable_one.indicator (measurableSet_relLocOverlap_prod dv ε 0))
    rw [Measure.prod_apply_symm (measurableSet_relLocOverlap_prod dv ε 0)]
    exact lintegral_window_ball_landmarkPPP lam hdv hFm fun ω ↦ by
      simp [landmarkPattern_window_ball]
  have hae (k : ℕ) :
      (ENNReal.ofReal (pTerm lam dv k ^ 2 * p ^ k) ≤ ENNReal.ofReal (pTerm lam dv k) * J k) ∧
      (ENNReal.ofReal (pTerm lam dv k) * J k ≤
        ENNReal.ofReal (Real.exp (-2 * m) * ((m ^ 2 * p) ^ k / (k.factorial : ℝ)))) := by
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hc : 0 ≤ pTerm lam dv k := by
      dsimp [pTerm]
      positivity
    have hpt : ∀ᵐ z ∂unifPi dv k,
        ENNReal.ofReal (pTerm lam dv k * ∏ i, dod dv ε (z i)) ≤ F (tupleToConfig z) ∧
        F (tupleToConfig z) ≤
          ENNReal.ofReal ((Real.exp (-m) * m ^ k) * ∏ i, dod dv ε (z i)) := by
      filter_upwards [ae_inj_ball_pi hdv k] with z ⟨hinj, hball⟩
      have hlb := prob_relLocOverlap_ge_repaired lam hdv hε (Finset.univ.image z)
      have hub := prob_relLocOverlap_le_truncated lam hdv hε (Finset.univ.image z)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
        Finset.prod_image fun _ _ _ _ hij ↦ hinj hij] at hlb hub
      dsimp only [F]
      rw [pat0, landmarkPattern_tupleToConfig hball,
        ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
      refine ⟨ENNReal.ofReal_le_ofReal hlb, ENNReal.ofReal_le_ofReal ?_⟩
      refine (hub.trans (mul_le_mul_of_nonneg_left (min_le_right 1 _) (by positivity))).trans_eq ?_
      dsimp only [m, dod]
      rw [← mul_assoc, div_mul_cancel₀ _ hfac]
    refine ⟨?_, ?_⟩
    · rw [sq, mul_assoc, ENNReal.ofReal_mul hc, ← lint_prod_dod hdv ε hc k]
      exact mul_le_mul_right (lintegral_mono_ae (hpt.mono fun _ h ↦ h.1)) _
    · refine (mul_le_mul_right ((lintegral_mono_ae (hpt.mono fun _ h ↦ h.2)).trans_eq
        (lint_prod_dod hdv ε (by positivity) k)) _).trans_eq ?_
      dsimp [pTerm]
      rw [← ENNReal.ofReal_mul (by positivity), show -2 * m = -m + -m by ring,
        Real.exp_add, mul_pow, ← pow_mul m 2 k, mul_comm 2 k, pow_mul m k 2]
      congr 1
      ring
  have hs₁ : HasSum (fun k : ℕ ↦ pTerm lam dv k ^ 2 * p ^ k)
      (Real.exp (-2 * m) * Real.besselI 0 (2 * m * Real.sqrt p)) :=
    ((hasSum_I0 (2 * m * Real.sqrt p)).mul_left (Real.exp (-2 * m))).congr_fun fun k ↦ by
      dsimp [pTerm]
      rw [show 2 * m * Real.sqrt p / 2 = m * Real.sqrt p by ring, mul_pow,
        pow_mul (Real.sqrt p) 2 k, Real.sq_sqrt hp0, show -2 * m = -m + -m by ring, Real.exp_add,
        pow_mul m 2 k]
      ring
  have hs₂ : HasSum (fun k : ℕ ↦ Real.exp (-2 * m) * ((m ^ 2 * p) ^ k / (k.factorial : ℝ)))
      (Real.exp (m ^ 2 * p - 2 * m)) := by
    have h0 := (NormedSpace.expSeries_div_hasSum_exp (m ^ 2 * p)).mul_left (Real.exp (-2 * m))
    rwa [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -2 * m + m ^ 2 * p = m ^ 2 * p - 2 * m by ring]
      at h0
  have he₁ : ENNReal.ofReal (Real.exp (-2 * m) * Real.besselI 0 (2 * m * Real.sqrt p)) ≤
      (pppProd lam) E₀ := by
    rw [hP₀, ← hs₁.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs₁.summable]
    exact tsum_le_tsum fun k ↦ (hae k).1
  have he₂ : (pppProd lam) E₀ ≤ ENNReal.ofReal (Real.exp (m ^ 2 * p - 2 * m)) := by
    rw [hP₀, ← hs₂.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs₂.summable]
    exact tsum_le_tsum fun k ↦ (hae k).2
  exact ⟨by simpa [E₀, measureReal_def, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
      (Real.besselI_zero_left_pos _).le)] using ENNReal.toReal_mono (measure_ne_top _ _) he₁,
    by simpa [E₀, measureReal_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he₂⟩

/-- **Sharp Repaired Theorem 2 Upper Bound** (`\label{the2}` LHS). -/
theorem localizabilityProb_relLoc_le_repaired (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x id (relLocOverlap ε) ≤
      1 - Real.exp (-2 * meanVisibleCount lam dv) *
        Real.besselI 0 (2 * meanVisibleCount lam dv * Real.sqrt (diskBallOverlapFrac dv ε)) := by
  rw [loc_eq_sub lam hx]
  linarith [(orig_bounds lam hdv hε).1]

/-- **Sharp Truncated Theorem 2 Lower Bound** (`\label{the2}` RHS). -/
theorem localizabilityProb_relLoc_ge_repaired (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    1 - Real.exp (meanVisibleCount lam dv ^ 2 * diskBallOverlapFrac dv ε -
      2 * meanVisibleCount lam dv) ≤
      localizabilityProb lam dv x id (relLocOverlap ε) := by
  rw [loc_eq_sub lam hx]
  linarith [(orig_bounds lam hdv hε).2]

/-- **Theorem 2 Lower Bound (Unconditional Literal RHS)** (`\label{the2}` RHS). -/
theorem localizabilityProb_relLoc_ge (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    1 - Real.exp (meanVisibleCount lam dv ^ 2 * ε ^ 2 / dv ^ 2 - 2 * meanVisibleCount lam dv) ≤
      localizabilityProb lam dv x id (relLocOverlap ε) := by
  have hle : dof dv ε ≤ ε ^ 2 / dv ^ 2 :=
    (diskBallOverlapFrac_le_min hdv hε).trans
      ((min_le_right _ _).trans_eq (div_pow ε dv 2))
  have hexp := Real.exp_le_exp.mpr
    (show mvc lam dv ^ 2 * dof dv ε - 2 * mvc lam dv ≤
      mvc lam dv ^ 2 * ε ^ 2 / dv ^ 2 - 2 * mvc lam dv by
        rw [mul_div_assoc]
        nlinarith [sq_nonneg (mvc lam dv)])
  linarith [localizabilityProb_relLoc_ge_repaired lam hdv hε hx]

/-- High-noise collapse (`2 * dv ≤ ε`) for relative-location measurements: when noise exceeds the
visibility diameter `2 * dv`, `relLocOverlap ε` reduces to visible-count equality. -/
theorem localizabilityProb_relLoc_eq_count_of_two_mul_le (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv)
    (hε : 2 * dv ≤ ε) (x : PlanarPoint) :
    localizabilityProb lam dv x id (relLocOverlap ε) =
      localizabilityProb lam dv x Finset.card (· = ·) := by
  rw [localizabilityProb_def, localizabilityProb_def]
  congr 2
  ext ω
  simp only [id_eq, not_iff_not, relLocOverlap_def]
  refine ⟨And.left, fun hcard ↦ ⟨hcard, ?_⟩⟩
  have hlen :
      (clockSortedPoints (landmarkPattern dv 0 ω)).length =
        (clockSortedPoints (landmarkPattern dv x ω)).length := by
    simp [hcard]
  refine (relLocMatchingDist_le_iff hlen).mpr ⟨by linarith, 1, fun i ↦ ?_⟩
  have hp : (clockSortedPoints (landmarkPattern dv 0 ω))[i.1] ∈ landmarkPattern dv 0 ω :=
    mem_clockSortedPoints.mp (List.getElem_mem i.2)
  have hq :
      (clockSortedPoints (landmarkPattern dv x ω))[i.1]'(i.2.trans_eq hlen) ∈
        landmarkPattern dv x ω :=
    mem_clockSortedPoints.mp (List.getElem_mem (i.2.trans_eq hlen))
  rw [mem_landmarkPattern] at hp hq
  calc
    ‖(clockSortedPoints (landmarkPattern dv 0 ω))[i.1] -
        (clockSortedPoints (landmarkPattern dv x ω))[i.1]'(i.2.trans_eq hlen)‖ ≤
      ‖(clockSortedPoints (landmarkPattern dv 0 ω))[i.1]‖ +
        ‖(clockSortedPoints (landmarkPattern dv x ω))[i.1]'(i.2.trans_eq hlen)‖ :=
      norm_sub_le _ _
    _ ≤ dv + dv := add_le_add hp.2.le hq.2.le
    _ ≤ ε := by linarith

/-- **Universal Small-Intensity Refutation of Literal Theorem 2 Upper Bound** (`\label{the2}` LHS):
for EVERY `0 < dv`, `0 < ε`, and separated location `2 * dv ≤ ‖x‖`, there exists a positive
landmark intensity `0 < lam` at which the literal upper bound strictly underestimates `P_Loc`. -/
theorem exists_lam_not_localizabilityProb_relLoc_le_literal {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 < ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    ∃ lam : ℝ≥0, 0 < lam ∧
      1 - Real.exp (-2 * meanVisibleCount lam dv) *
          Real.besselI 0 (2 * meanVisibleCount lam dv * ε / dv) <
        localizabilityProb lam dv x id (relLocOverlap ε) := by
  let p := dof dv ε
  let q := (ε / dv) ^ 2
  have hp_lt_q : p < q := diskBallOverlapFrac_lt_sq_div hdv hε
  let δ := q - p
  have hδ_pos : 0 < δ := sub_pos.mpr hp_lt_q
  have hp_nn : 0 ≤ p := diskBallOverlapFrac_nonneg dv ε
  have hp_le1 : p ≤ 1 := (diskBallOverlapFrac_le_min hdv hε.le).trans (min_le_left _ _)
  let mTarget : ℝ := min (1 / 2) (Real.sqrt (δ / 4))
  have hmT_pos : 0 < mTarget := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hmT_le_half : mTarget ≤ 1 / 2 := min_le_left _ _
  have hmT_sq_le : mTarget ^ 2 ≤ δ / 4 := by
    have hle := min_le_right (1 / 2 : ℝ) (Real.sqrt (δ / 4))
    have hsq := pow_le_pow_left₀ hmT_pos.le hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let lam : ℝ≥0 := Real.toNNReal (mTarget / (π * dv ^ 2))
  have hlam_pos : 0 < lam := by
    rw [Real.toNNReal_pos]
    positivity
  have hm_eq : mvc lam dv = mTarget := by
    rw [meanVisibleCount_def, Real.coe_toNNReal _ (by positivity)]
    field_simp [Real.pi_pos.ne', hdv.ne']
  refine ⟨lam, hlam_pos, ?_⟩
  let m := mvc lam dv
  have hm_eq' : m = mTarget := hm_eq
  have hm_pos : 0 < m := by linarith
  have hm_le_half : m ≤ 1 / 2 := by linarith
  have hm_sq_le : m ^ 2 ≤ δ / 4 := by rwa [hm_eq']
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
  have hmp_le_one : m ^ 2 * p ≤ 1 := by
    have hm2_le : m ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have hex : Real.exp (m ^ 2 * p) ≤ 1 + m ^ 2 * p + (m ^ 2 * p) ^ 2 := by
    have h1 := Real.exp_bound' (x := m ^ 2 * p) (by positivity) hmp_le_one (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
    norm_num at h1
    nlinarith [sq_nonneg (m ^ 2 * p)]
  have hmp_sq : (m ^ 2 * p) ^ 2 ≤ m ^ 2 * (δ / 2) := by
    have hm2_le_q4 : m ^ 2 ≤ 1 / 4 := by nlinarith
    have hp2_le1 : p ^ 2 ≤ 1 := by nlinarith
    have h1 : (m ^ 2 * p) ^ 2 = m ^ 2 * (m ^ 2 * p ^ 2) := by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hm2_pos.le
    nlinarith
  have hI0 : 1 + m ^ 2 * q ≤ Real.besselI 0 (2 * m * ε / dv) := by
    have hsum := hasSum_I0 (2 * m * ε / dv)
    have h2 := (hsum.summable.sum_le_tsum (Finset.range 2) fun _ _ ↦ by
      rw [pow_mul]
      positivity).trans_eq hsum.tsum_eq
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
    norm_num at h2
    have harg : (2 * m * ε / dv / 2) ^ 2 = m ^ 2 * q := by
      dsimp [q]
      field_simp [hdv.ne']
    linarith
  have hexp_lt : Real.exp (m ^ 2 * p) < Real.besselI 0 (2 * m * ε / dv) := by
    have hq_eq : p + δ = q := add_sub_cancel p q
    nlinarith
  have hml := mul_lt_mul_of_pos_left hexp_lt (Real.exp_pos (-2 * m))
  rw [← Real.exp_add, show -2 * m + m ^ 2 * p = m ^ 2 * p - 2 * m by ring] at hml
  linarith [localizabilityProb_relLoc_ge_repaired lam hdv hε.le hx]

private lemma lhs_lt_half {ε : ℝ} (hε_lo : 1 / 2 ≤ ε) :
    2 * (1 : ℝ) ≤ ‖(!₂[2, 0] : Pt)‖ ∧
      1 - Real.exp (-2 * mvc (1 / 1000) 1) * Real.besselI 0 (2 * mvc (1 / 1000) 1 * ε / 1) <
        localizabilityProb (1 / 1000) 1 (!₂[2, 0]) id (rlo ε) := by
  have hx : 2 * (1 : ℝ) ≤ ‖(!₂[2, 0] : Pt)‖ := by
    rw [norm_east (by norm_num)]
    norm_num
  refine ⟨hx, ?_⟩
  let m := mvc (1 / 1000) 1
  let p := dof 1 ε
  have hm_eq : m = π / 1000 := by
    simp [m, meanVisibleCount_def]
    ring
  have hm_pos : 0 < m := by
    rw [hm_eq]
    linarith [Real.pi_gt_three]
  have hm_lt : m < 1 / 200 := by
    rw [hm_eq]
    linarith [Real.pi_lt_four]
  have hp_nn := diskBallOverlapFrac_nonneg 1 ε
  have hp_le1 : p ≤ 1 := (diskBallOverlapFrac_le_min one_pos (by linarith)).trans (min_le_left _ _)
  have hpb : p ≤ ε ^ 2 - 1 / 4096 := by
    have h := dof_le_sq_sub (dv := 1) (ε := ε) one_pos (by linarith)
    have hδ4 : (1 / 4096 : ℝ) ≤ min (1 / 4) (ε / 4) ^ 4 :=
      (pow_le_pow_left₀ (by norm_num) (le_min (by norm_num) (by linarith : (1 / 8 : ℝ) ≤ ε / 4))
        4).trans_eq' (by norm_num)
    rw [div_one, div_one] at h
    linarith
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm_pos
  have hmp : m ^ 2 * p < 1 / 40000 := by nlinarith [mul_le_of_le_one_right hm2.le hp_le1]
  have hex : Real.exp (m ^ 2 * p) ≤ 1 + m ^ 2 * p + m ^ 2 * (1 / 40000) := by
    have h1 := Real.exp_bound' (x := m ^ 2 * p) (by positivity) (by linarith) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
    norm_num at h1
    have hmp2 : m ^ 2 * p * (m ^ 2 * p) ≤ m ^ 2 * (1 / 40000) :=
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm2.le hp_le1) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hmp.le hm2.le)
    nlinarith [sq (m ^ 2 * p)]
  have hI0 : 1 + m ^ 2 * ε ^ 2 ≤ Real.besselI 0 (2 * m * ε / 1) := by
    rw [div_one]
    have hsum := hasSum_I0 (2 * m * ε)
    have h2 := (hsum.summable.sum_le_tsum (Finset.range 2) fun _ _ ↦ by
      rw [pow_mul]
      positivity).trans_eq hsum.tsum_eq
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
    norm_num at h2
    linarith [show (2 * m * ε / 2) ^ 2 = m ^ 2 * ε ^ 2 by ring]
  have hml := mul_lt_mul_of_pos_left
    (show Real.exp (m ^ 2 * p) < Real.besselI 0 (2 * m * ε / 1) by
      linarith [mul_le_mul_of_nonneg_left hpb hm2.le])
    (Real.exp_pos (-2 * m))
  rw [← Real.exp_add, show -2 * m + m ^ 2 * p = m ^ 2 * p - 2 * m by ring] at hml
  linarith [localizabilityProb_relLoc_ge_repaired (1 / 1000) one_pos (by linarith : 0 ≤ ε) hx]

/-- **Erratum 2 Counterexample (`\label{the2}` LHS, `ε = dv = 1`)**. -/
theorem not_localizabilityProb_relLoc_le_literal_eq_dv :
    2 * (1 : ℝ) ≤ ‖(!₂[2, 0] : PlanarPoint)‖ ∧
      1 - Real.exp (-2 * meanVisibleCount (1 / 1000) 1) *
          Real.besselI 0 (2 * meanVisibleCount (1 / 1000) 1 * (1 : ℝ) / 1) <
        localizabilityProb (1 / 1000) 1 (!₂[2, 0]) id (relLocOverlap 1) :=
  lhs_lt_half (by norm_num)

/-- **Erratum 2 Counterexample (`\label{the2}` LHS, `0 < ε = 1 / 2 < dv = 1`)**. -/
theorem not_localizabilityProb_relLoc_le_literal_lt_dv :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 2 * (1 : ℝ) ≤ ‖(!₂[2, 0] : PlanarPoint)‖ ∧
      1 - Real.exp (-2 * meanVisibleCount (1 / 1000) 1) *
          Real.besselI 0 (2 * meanVisibleCount (1 / 1000) 1 * (1 / 2) / 1) <
        localizabilityProb (1 / 1000) 1 (!₂[2, 0]) id (relLocOverlap (1 / 2)) :=
  ⟨by norm_num, by norm_num, (lhs_lt_half le_rfl).1, (lhs_lt_half le_rfl).2⟩

/-- **Erratum 2 (`\label{the2}` LHS)**: Negation of the universal literal Theorem 2 upper bound. -/
theorem not_localizabilityProb_relLoc_le_literal :
    ¬ ∀ (lam : ℝ≥0) (dv ε : ℝ) (x : PlanarPoint),
      0 < lam → 0 < dv → 0 < ε → ε < dv → 2 * dv ≤ ‖x‖ →
      localizabilityProb lam dv x id (relLocOverlap ε) ≤
        1 - Real.exp (-2 * meanVisibleCount lam dv) *
          Real.besselI 0 (2 * meanVisibleCount lam dv * ε / dv) := by
  intro hall
  rcases not_localizabilityProb_relLoc_le_literal_lt_dv with ⟨hε0, hε1, hx, hlt⟩
  linarith [hall (1 / 1000) 1 (1 / 2) (!₂[2, 0]) (by norm_num) one_pos hε0 hε1 hx]

end Papers.arxiv_2409_09525
