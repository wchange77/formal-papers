module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey M. White, Kevin A. Wortman,
   "Divide-and-Conquer 3D Convex Hulls on the GPU", arXiv:1205.1171,
   https://arxiv.org/abs/1205.1171. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1205_1171.ConvexHull3D

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kinetic 2D Lower Hulls and Linear-Time Merge

Formalizes the 2D kinetic lower convex hull, linear-time Graham-scan-like hull merge, and 3D
extreme point recovery of Section 2 (`main.tex:62–66`) of Jeffrey M. White and Kevin A. Wortman,
*"Divide-and-Conquer 3D Convex Hulls on the GPU"* (`arXiv:1205.1171`).

## Main definitions

- `slope2D`: slope `(b 1 - a 1) / (b 0 - a 0)` between two 2D points.
- `mergeLowerHullAt`, `pushLowerSteps`, `mergeLowerHullSteps`: Graham-scan-like linear-time
  merging of two `x`-separated 2D lower hulls at time `t` (`main.tex:64`).

## Main results

- `lowerHullAt_isLowerHullChainAt`: for every nonempty strictly `x`-sorted 3D point list `pts`
  and time `t : ℝ`, `lowerHullAt pts t` is a valid strict 2D lower-hull chain of `pts` at `t`.
- `mem_lowerHullChainAt_iff_strictlyLowerExposed`, `isLowerHullChainAt_unique`, and
  `mem_lowerHullAt_iff_strictlyLowerExposed`: exact equivalence between chain membership and
  strict 2D lower exposure, implying uniqueness of the lower-hull chain.
- `mem_convexHullVertices_iff_lower_or_upper_hullAt`: exact 3D convex-hull vertex recovery from
  the kinetic 2D lower and upper hull chains over `-∞ < t < ∞`.
- `mergeLowerHullAt_eq_lowerHullAt_append` and `mergeLowerHullSteps_le`: exact correctness and
  `≤ 2 * (|hL| + |hR|)` linear step bound of the Graham-scan-like merge (`main.tex:64`).
-/

public section

namespace Papers.arxiv_1205_1171

/-! ### 1. 2D Slope-Orientation Calculus -/

/-- Slope of the line through two 2D points `a` and `b`. Meaningful whenever `a 0 ≠ b 0`. -/
public noncomputable def slope2D (a b : Point2D) : ℝ :=
  (b 1 - a 1) / (b 0 - a 0)

/-- Evaluation of `slope2D`. -/
public theorem slope2D_eq (a b : Point2D) :
    slope2D a b = (b 1 - a 1) / (b 0 - a 0) := by rfl

/-- Exact factorization of `orient2D a b c` in terms of `slope2D b c - slope2D a b`. -/
public theorem orient2D_eq_slope_diff {a b c : Point2D} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    orient2D a b c = (b 0 - a 0) * (c 0 - b 0) * (slope2D b c - slope2D a b) := by
  have h1 : b 0 - a 0 ≠ 0 := by linarith
  have h2 : c 0 - b 0 ≠ 0 := by linarith
  rw [orient2D_eq, slope2D_eq, slope2D_eq]
  field_simp [h1, h2]
  ring

/-- `orient2D a b c > 0` iff `slope2D a b < slope2D b c` (for `a 0 < b 0 < c 0`). -/
public theorem orient2D_pos_iff_slope_lt {a b c : Point2D} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    0 < orient2D a b c ↔ slope2D a b < slope2D b c := by
  rw [orient2D_eq_slope_diff hab hbc]
  have hpos : 0 < (b 0 - a 0) * (c 0 - b 0) := mul_pos (by linarith) (by linarith)
  constructor
  · intro h
    have hdiff : 0 < slope2D b c - slope2D a b := pos_of_mul_pos_right h hpos.le
    linarith
  · intro h
    exact mul_pos hpos (by linarith)

/-- `orient2D a b c ≥ 0` iff `slope2D a b ≤ slope2D b c` (for `a 0 < b 0 < c 0`). -/
public theorem orient2D_nonneg_iff_slope_le {a b c : Point2D} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    0 ≤ orient2D a b c ↔ slope2D a b ≤ slope2D b c := by
  rw [orient2D_eq_slope_diff hab hbc]
  have hpos : 0 < (b 0 - a 0) * (c 0 - b 0) := mul_pos (by linarith) (by linarith)
  constructor
  · intro h
    have hdiff : 0 ≤ slope2D b c - slope2D a b := nonneg_of_mul_nonneg_right h hpos
    linarith
  · intro h
    exact mul_nonneg hpos.le (by linarith)

/-- Above-edge line characterization: for `a 0 < b 0`, `0 ≤ orient2D a b q` iff
`a 1 + slope2D a b * (q 0 - a 0) ≤ q 1`. -/
public theorem orient2D_nonneg_iff_above_line {a b q : Point2D} (hab : a 0 < b 0) :
    0 ≤ orient2D a b q ↔ a 1 + slope2D a b * (q 0 - a 0) ≤ q 1 := by
  have hpos : 0 < b 0 - a 0 := by linarith
  have hid : orient2D a b q = (b 0 - a 0) * (q 1 - (a 1 + slope2D a b * (q 0 - a 0))) := by
    rw [orient2D_eq, slope2D_eq]
    field_simp [hpos.ne']
    ring
  rw [hid]
  constructor
  · intro h
    have hnn := nonneg_of_mul_nonneg_right h hpos
    linarith
  · intro h
    exact mul_nonneg hpos.le (by linarith)

/-- Equivalent form anchored at the right endpoint `b`: for `a 0 < b 0`, `0 ≤ orient2D a b q` iff
`b 1 + slope2D a b * (q 0 - b 0) ≤ q 1`. -/
public theorem orient2D_nonneg_iff_above_line_right {a b q : Point2D} (hab : a 0 < b 0) :
    0 ≤ orient2D a b q ↔ b 1 + slope2D a b * (q 0 - b 0) ≤ q 1 := by
  rw [orient2D_nonneg_iff_above_line hab]
  have hne : b 0 - a 0 ≠ 0 := by linarith
  have hid : b 1 + slope2D a b * (q 0 - b 0) = a 1 + slope2D a b * (q 0 - a 0) := by
    rw [slope2D_eq]; field_simp [hne]; ring
  rw [hid]

/-- Strict above-edge line characterization: for `a 0 < b 0`, `0 < orient2D a b q` iff
`a 1 + slope2D a b * (q 0 - a 0) < q 1`. -/
public theorem orient2D_pos_iff_above_line {a b q : Point2D} (hab : a 0 < b 0) :
    0 < orient2D a b q ↔ a 1 + slope2D a b * (q 0 - a 0) < q 1 := by
  have hpos : 0 < b 0 - a 0 := by linarith
  have hid : orient2D a b q = (b 0 - a 0) * (q 1 - (a 1 + slope2D a b * (q 0 - a 0))) := by
    rw [orient2D_eq, slope2D_eq]
    field_simp [hpos.ne']
    ring
  rw [hid]
  constructor
  · intro h
    have hgt := pos_of_mul_pos_right h hpos.le
    linarith
  · intro h
    exact mul_pos hpos (by linarith)

/-- Strict above-edge line characterization anchored at `b`. -/
public theorem orient2D_pos_iff_above_line_right {a b q : Point2D} (hab : a 0 < b 0) :
    0 < orient2D a b q ↔ b 1 + slope2D a b * (q 0 - b 0) < q 1 := by
  rw [orient2D_pos_iff_above_line hab]
  have hne : b 0 - a 0 ≠ 0 := by linarith
  have hid : b 1 + slope2D a b * (q 0 - b 0) = a 1 + slope2D a b * (q 0 - a 0) := by
    rw [slope2D_eq]; field_simp [hne]; ring
  rw [hid]

private lemma above_line_of_between_above {a b u v q : Point2D}
    (hab : a 0 < b 0) (huv : u 0 < v 0) (huq : u 0 ≤ q 0) (hqv : q 0 ≤ v 0)
    (hu : 0 ≤ orient2D a b u) (hv : 0 ≤ orient2D a b v) (hq : 0 ≤ orient2D u v q) :
    0 ≤ orient2D a b q := by
  rw [orient2D_nonneg_iff_above_line hab] at hu hv ⊢
  rw [orient2D_nonneg_iff_above_line huv] at hq
  have hden : 0 < v 0 - u 0 := by linarith
  set lam : ℝ := (q 0 - u 0) / (v 0 - u 0)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
  have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1m : 0 ≤ 1 - lam := by linarith
  have hqx : q 0 = (1 - lam) * u 0 + lam * v 0 := by
    simp only [lam]; field_simp [hden.ne']; ring
  have hseg : (1 - lam) * u 1 + lam * v 1 = u 1 + slope2D u v * (q 0 - u 0) := by
    simp only [lam, slope2D_eq]; field_simp [hden.ne']; ring
  have hlin : a 1 + slope2D a b * (q 0 - a 0) =
      (1 - lam) * (a 1 + slope2D a b * (u 0 - a 0)) + lam * (a 1 + slope2D a b * (v 0 - a 0)) := by
    rw [hqx]; ring
  rw [hlin]
  have h1 := mul_le_mul_of_nonneg_left hu h1m
  have h2 := mul_le_mul_of_nonneg_left hv hlam0
  linarith

private lemma above_bp_of_pop {b u v p : Point2D}
    (hbu : b 0 ≤ u 0) (huv : u 0 < v 0) (hvp : v 0 < p 0)
    (hu : 0 ≤ orient2D b p u) (hpop : orient2D u v p ≤ 0) :
    0 ≤ orient2D b p v := by
  have hbp : b 0 < p 0 := by linarith
  have hup : u 0 < p 0 := by linarith
  have hvp' : 0 ≤ orient2D u p v := by rw [orient2D_swap_right]; linarith
  have hp_on : 0 ≤ orient2D b p p := by simp [orient2D_eq, mul_comm]
  exact above_line_of_between_above hbp hup huv.le hvp.le hu hp_on hvp'

/-! ### 2. Structural Lemmas on Strictly Left-Turning `x`-Sorted Chains -/

/-- Injectivity of `x`-coordinates on a strictly `x`-sorted list. -/
public theorem injOn_x_of_pairwise {l : List Point3D} (h : l.Pairwise (fun p q ↦ p 0 < q 0)) :
    ∀ p ∈ l, ∀ q ∈ l, p 0 = q 0 → p = q := by
  induction l with
  | nil => intro _ hp; simp at hp
  | cons a t ih =>
      rw [List.pairwise_cons] at h
      intro p hp q hq heq
      simp only [List.mem_cons] at hp hq
      rcases hp with rfl | hpt <;> rcases hq with rfl | hqt
      · rfl
      · exfalso; linarith [h.1 q hqt]
      · exfalso; linarith [h.1 p hpt]
      · exact ih h.2 p hpt q hqt heq

/-- Two strictly `x`-sorted lists with the same membership are equal. -/
public theorem eq_of_pairwise_x_eq_mem {l₁ l₂ : List Point3D}
    (h₁ : l₁.Pairwise (fun p q ↦ p 0 < q 0)) (h₂ : l₂.Pairwise (fun p q ↦ p 0 < q 0))
    (hmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons b t₂ => exfalso; exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a t₁ ih =>
      cases l₂ with
      | nil => exfalso; exact absurd ((hmem a).mp (by simp)) (by simp)
      | cons b t₂ =>
          rw [List.pairwise_cons] at h₁ h₂
          have ha_in : a ∈ b :: t₂ := (hmem a).mp (by simp)
          have hb_in : b ∈ a :: t₁ := (hmem b).mpr (by simp)
          simp only [List.mem_cons] at ha_in hb_in
          have hab : a = b := by
            rcases ha_in with rfl | hat2
            · rfl
            · rcases hb_in with rfl | hbt1
              · rfl
              · exfalso; linarith [h₁.1 b hbt1, h₂.1 a hat2]
          subst hab
          congr 1
          apply ih h₁.2 h₂.2
          intro p
          have hpm := hmem p
          simp only [List.mem_cons] at hpm
          constructor
          · intro hp1
            have hne : p ≠ a := fun h ↦ by subst h; exact lt_irrefl _ (h₁.1 p hp1)
            exact (hpm.mp (Or.inr hp1)).resolve_left hne
          · intro hp2
            have hne : p ≠ a := fun h ↦ by subst h; exact lt_irrefl _ (h₂.1 p hp2)
            exact (hpm.mpr (Or.inr hp2)).resolve_left hne

private lemma above_first_edge_of_right {a b : Point3D} {t : ℝ} {rest : List Point3D}
    (hx : (a :: b :: rest).Pairwise (fun p q ↦ p 0 < q 0))
    (hc3 : Chain3 (fun u v w ↦
      0 < orient2D (kineticProj t u) (kineticProj t v) (kineticProj t w)) (a :: b :: rest)) :
    ∀ q ∈ rest, 0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q) := by
  induction rest generalizing a b with
  | nil => intro q hq; simp at hq
  | cons c tail ih =>
      rw [chain3_cons_cons_cons] at hc3
      have hab : (kineticProj t a) 0 < (kineticProj t b) 0 := by
        simpa using (List.pairwise_cons.mp hx).1 b (by simp)
      have hbc : (kineticProj t b) 0 < (kineticProj t c) 0 := by
        simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp hx).2).1 c (by simp)
      have hslop : slope2D (kineticProj t a) (kineticProj t b) <
          slope2D (kineticProj t b) (kineticProj t c) :=
        (orient2D_pos_iff_slope_lt hab hbc).mp hc3.1
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hqtail
      · exact hc3.1
      · have hqb : 0 < orient2D (kineticProj t b) (kineticProj t c) (kineticProj t q) :=
          ih (List.pairwise_cons.mp hx).2 hc3.2 q hqtail
        have hbq : (kineticProj t b) 0 < (kineticProj t q) 0 := by
          simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp hx).2).1 q (by simp [hqtail])
        rw [orient2D_pos_iff_above_line hbc] at hqb
        rw [orient2D_pos_iff_above_line_right hab]
        have hmul : slope2D (kineticProj t a) (kineticProj t b) *
            ((kineticProj t q) 0 - (kineticProj t b) 0) <
            slope2D (kineticProj t b) (kineticProj t c) *
            ((kineticProj t q) 0 - (kineticProj t b) 0) :=
          mul_lt_mul_of_pos_right hslop (by linarith)
        linarith

private lemma above_chain_of_left_point {t : ℝ} {a : Point3D} :
    ∀ (u v : Point3D) (tl : List Point3D),
      (u :: v :: tl).Pairwise (fun p q ↦ p 0 < q 0) →
      Chain3 (fun x y z ↦
        0 < orient2D (kineticProj t x) (kineticProj t y) (kineticProj t z)) (u :: v :: tl) →
      a 0 < u 0 →
      0 ≤ orient2D (kineticProj t u) (kineticProj t v) (kineticProj t a) →
      (u :: v :: tl).IsChain (fun x y ↦
        0 ≤ orient2D (kineticProj t x) (kineticProj t y) (kineticProj t a))
  | u, v, [], _, _, _, huv =>
      List.isChain_cons_cons.mpr ⟨huv, List.IsChain.singleton v⟩
  | u, v, w :: tl', hpw2, hc2, hau, huv => by
      rw [List.isChain_cons_cons]
      refine ⟨huv, ?_⟩
      rw [chain3_cons_cons_cons] at hc2
      have huvx : (kineticProj t u) 0 < (kineticProj t v) 0 := by
        simpa using (List.pairwise_cons.mp hpw2).1 v (by simp)
      have hvwx : (kineticProj t v) 0 < (kineticProj t w) 0 := by
        simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp hpw2).2).1 w (by simp)
      have hslop : slope2D (kineticProj t u) (kineticProj t v) <
          slope2D (kineticProj t v) (kineticProj t w) :=
        (orient2D_pos_iff_slope_lt huvx hvwx).mp hc2.1
      have hvwa : 0 ≤ orient2D (kineticProj t v) (kineticProj t w) (kineticProj t a) := by
        rw [orient2D_nonneg_iff_above_line_right huvx] at huv
        rw [orient2D_nonneg_iff_above_line hvwx]
        have hneg : (kineticProj t a) 0 - (kineticProj t v) 0 < 0 := by
          simp only [kineticProj_zero]
          have : u 0 < v 0 := (List.pairwise_cons.mp hpw2).1 v (by simp)
          linarith
        have hmul : slope2D (kineticProj t v) (kineticProj t w) *
            ((kineticProj t a) 0 - (kineticProj t v) 0) <
            slope2D (kineticProj t u) (kineticProj t v) *
            ((kineticProj t a) 0 - (kineticProj t v) 0) :=
          mul_lt_mul_of_neg_right hslop hneg
        linarith
      exact above_chain_of_left_point v w tl' (List.pairwise_cons.mp hpw2).2 hc2.2
        (lt_trans hau ((List.pairwise_cons.mp hpw2).1 v (by simp))) hvwa

private lemma chain_above_all_members {t : ℝ} {chain : List Point3D}
    (hx : chain.Pairwise (fun p q ↦ p 0 < q 0))
    (hc3 : Chain3 (fun u v w ↦
      0 < orient2D (kineticProj t u) (kineticProj t v) (kineticProj t w)) chain)
    {p : Point3D} (hp : p ∈ chain) :
    chain.IsChain
      (fun u v ↦ 0 ≤ orient2D (kineticProj t u) (kineticProj t v) (kineticProj t p)) := by
  induction chain with
  | nil => exact List.IsChain.nil
  | cons a rest ih =>
      cases rest with
      | nil => exact List.IsChain.singleton a
      | cons b tail =>
          rw [List.isChain_cons_cons]
          have htail : (b :: tail).IsChain (fun u v ↦
              0 ≤ orient2D (kineticProj t u) (kineticProj t v) (kineticProj t p)) := by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp'
            · cases tail with
              | nil => exact List.IsChain.singleton b
              | cons c tail' =>
                  rw [chain3_cons_cons_cons] at hc3
                  have habc : 0 ≤ orient2D (kineticProj t b) (kineticProj t c)
                      (kineticProj t p) := by
                    rw [orient2D_cycle]; exact hc3.1.le
                  exact above_chain_of_left_point b c tail' (List.pairwise_cons.mp hx).2 hc3.2
                    ((List.pairwise_cons.mp hx).1 b (by simp)) habc
            · have hc3_tail : Chain3 (fun u v w ↦
                  0 < orient2D (kineticProj t u) (kineticProj t v) (kineticProj t w))
                  (b :: tail) := by
                cases tail with
                | nil => exact chain3_singleton _ _
                | cons c tl => exact (chain3_cons_cons_cons _ _ _ _ _).mp hc3 |>.2
              exact ih (List.pairwise_cons.mp hx).2 hc3_tail (List.mem_cons.mpr hp')
          refine ⟨?_, htail⟩
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hptail
          · simp [orient2D_eq]
          · simp [orient2D_eq, mul_comm]
          · exact (above_first_edge_of_right hx hc3 p hptail).le

private lemma exists_enclosing_edge {chain : List Point3D} {q : Point3D}
    (hne : chain ≠ []) (hlen : 2 ≤ chain.length)
    (hlo : (chain.head hne) 0 ≤ q 0) (hhi : q 0 ≤ (chain.getLast hne) 0) :
    ∃ u v : Point3D, (∃ pref suff, chain = pref ++ [u, v] ++ suff) ∧
      u 0 ≤ q 0 ∧ q 0 ≤ v 0 := by
  match chain with
  | [] => exact (hne rfl).elim
  | [_] => simp at hlen
  | a :: b :: rest =>
      by_cases hqb : q 0 ≤ b 0
      · exact ⟨a, b, ⟨[], rest, rfl⟩, by simpa using hlo, hqb⟩
      · push Not at hqb
        match rest with
        | [] =>
            simp only [List.getLast_cons_cons, List.getLast_singleton] at hhi
            linarith
        | c :: rest' =>
            have hhi' : q 0 ≤ ((b :: c :: rest').getLast (by simp)) 0 := by
              simpa using hhi
            obtain ⟨u, v, ⟨pref, suff, hEq⟩, h1, h2⟩ :=
              exists_enclosing_edge (chain := b :: c :: rest') (by simp) (by simp)
                (by simpa using hqb.le) hhi'
            exact ⟨u, v, ⟨a :: pref, suff, by simp [hEq]⟩, h1, h2⟩

/-- Extract the pairwise relation on any adjacent pair `(u, v)` inside a chain. -/
public theorem isChain_of_mem_adj {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.IsChain R) {pref suff : List α} {u v : α} (hEq : l = pref ++ [u, v] ++ suff) :
    R u v := by
  subst hEq
  induction pref with
  | nil =>
      simp only [List.nil_append, List.cons_append, List.isChain_cons_cons] at h
      exact h.1
  | cons a t ih =>
      simp only [List.cons_append] at h
      exact ih (List.IsChain.tail h)

/-- Extract the triple relation on any adjacent triple `(a, b, c)` inside a `Chain3`. -/
public theorem chain3_of_mem_adj3 {α : Type*} {R : α → α → α → Prop} {l : List α}
    (h : Chain3 R l) {pref suff : List α} {a b c : α}
    (hEq : l = pref ++ [a, b, c] ++ suff) : R a b c := by
  subst hEq
  induction pref with
  | nil =>
      simp only [List.nil_append, List.cons_append, chain3_cons_cons_cons] at h
      exact h.1
  | cons x t ih =>
      cases t with
      | nil =>
          simp only [List.cons_append, List.nil_append] at h
          rw [chain3_cons_cons_cons, chain3_cons_cons_cons] at h
          exact h.2.1
      | cons y t' =>
          simp only [List.cons_append] at h
          cases hrest : t' ++ [a, b, c] ++ suff with
          | nil => simp at hrest
          | cons z zs =>
              rw [hrest, chain3_cons_cons_cons] at h
              exact ih (by simp only [List.cons_append]; rw [hrest]; exact h.2)

private lemma chain3_append_singleton {α : Type*} {R : α → α → α → Prop}
    {l : List α} {p : α} (h : Chain3 R l)
    (hlast : ∀ pref a b, l = pref ++ [a, b] → R a b p) :
    Chain3 R (l ++ [p]) := by
  match l with
  | [] => simp
  | [_] => simp
  | [a, b] =>
      simp only [List.cons_append, List.nil_append, chain3_cons_cons_cons, chain3_pair, and_true]
      exact hlast [] a b rfl
  | a :: b :: c :: rest =>
      simp only [List.cons_append]
      rw [chain3_cons_cons_cons] at h ⊢
      refine ⟨h.1, chain3_append_singleton h.2 ?_⟩
      intro pref x y hEq
      exact hlast (a :: pref) x y (by simp [hEq])

/-- Prefix preservation for `Chain3`. -/
public theorem chain3_of_append_left {α : Type*} {R : α → α → α → Prop} {l₁ l₂ : List α}
    (h : Chain3 R (l₁ ++ l₂)) : Chain3 R l₁ := by
  match l₁ with
  | [] => exact chain3_nil R
  | [_] => exact chain3_singleton R _
  | [_, _] => exact chain3_pair R _ _
  | a :: b :: c :: rest =>
      simp only [List.cons_append] at h
      rw [chain3_cons_cons_cons] at h ⊢
      exact ⟨h.1, chain3_of_append_left h.2⟩

/-- Suffix preservation for `Chain3`. -/
public theorem chain3_of_append_right {α : Type*} {R : α → α → α → Prop} {l₁ l₂ : List α}
    (h : Chain3 R (l₁ ++ l₂)) : Chain3 R l₂ := by
  induction l₁ with
  | nil => simpa using h
  | cons a t ih =>
      apply ih
      cases htl : t ++ l₂ with
      | nil => exact chain3_nil R
      | cons b rest =>
          cases rest with
          | nil => exact chain3_singleton R b
          | cons c rest' =>
              rw [List.cons_append, htl, chain3_cons_cons_cons] at h
              exact h.2

/-- Prefix preservation for `List.IsChain`. -/
public theorem isChain_of_append_left {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₁.IsChain R := by
  induction l₁ with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
      cases t with
      | nil => exact List.IsChain.singleton a
      | cons b t' =>
          simp only [List.cons_append] at h
          rw [List.isChain_cons_cons] at h ⊢
          exact ⟨h.1, ih h.2⟩

/-- Suffix preservation for `List.IsChain`. -/
public theorem isChain_of_append_right {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₂.IsChain R := by
  induction l₁ with
  | nil => simpa using h
  | cons _ _ ih =>
      rw [List.cons_append] at h
      exact ih (List.IsChain.tail h)

private lemma isChain_append_singleton {α : Type*} {R : α → α → Prop} {l : List α} {p : α}
    (hl : l.IsChain R) (hlast : ∀ h : l ≠ [], R (l.getLast h) p) :
    (l ++ [p]).IsChain R := by
  induction l with
  | nil => simp
  | cons a t ih =>
      cases t with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact hlast (by simp)
      | cons b t' =>
          simp only [List.cons_append]
          rw [List.isChain_cons_cons] at hl ⊢
          refine ⟨hl.1, ih hl.2 ?_⟩
          intro _
          simpa using hlast (by simp)

private lemma exists_init_two_of_length_ge_two {α : Type*} {l : List α} (h : 2 ≤ l.length) :
    ∃ pref a b, l = pref ++ [a, b] := by
  match l with
  | [] => simp at h
  | [_] => simp at h
  | [a, b] => exact ⟨[], a, b, rfl⟩
  | x :: y :: z :: rest =>
      obtain ⟨pref, a, b, hEq⟩ :=
        exists_init_two_of_length_ge_two (l := y :: z :: rest) (by simp)
      exact ⟨x :: pref, a, b, by simp [hEq]⟩

/-! ### 3. Correctness of `pushLowerAt` and `lowerHullAt` (`main.tex:64`) -/

private lemma pushLowerAt_spec (t : ℝ) (rev : List Point3D) (p : Point3D)
    (hne : rev ≠ [])
    (hx : rev.reverse.Pairwise (fun u v ↦ u 0 < v 0))
    (hp_gt : ∀ q ∈ rev.reverse, q 0 < p 0) :
    ∃ (keep popped : List Point3D) (hkeep : keep ≠ []),
      rev.reverse = keep ++ popped ∧
      (pushLowerAt t rev p).reverse = keep ++ [p] ∧
      (∀ pref a b, keep = pref ++ [a, b] →
        0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t p)) ∧
      (∀ v ∈ keep.getLast hkeep :: popped,
        0 ≤ orient2D (kineticProj t (keep.getLast hkeep)) (kineticProj t p) (kineticProj t v)) := by
  match rev with
  | [] => exact (hne rfl).elim
  | [a] =>
      refine ⟨[a], [], by simp, by simp, by simp, ?_, ?_⟩
      · intro pref x y hEq
        have hlen := congrArg List.length hEq
        simp at hlen
      · intro v hv
        simp only [List.getLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hv
        rw [hv]
        simp [orient2D_eq]
  | b :: a :: rest =>
      rw [pushLowerAt_cons_cons]
      by_cases hpop : orient2D (kineticProj t a) (kineticProj t b) (kineticProj t p) ≤ 0
      · simp only [hpop, ↓reduceIte]
        have hrev : (b :: a :: rest).reverse = (a :: rest).reverse ++ [b] := by simp
        have hx' : (a :: rest).reverse.Pairwise (fun u v ↦ u 0 < v 0) := by
          rw [hrev] at hx
          exact hx.sublist (List.sublist_append_left _ _)
        have hp_gt' : ∀ q ∈ (a :: rest).reverse, q 0 < p 0 := fun q hq ↦
          hp_gt q (by rw [hrev]; exact List.mem_append_left _ hq)
        obtain ⟨keep, popped, hkeep, hdecomp, hpush, hturn, habove⟩ :=
          pushLowerAt_spec t (a :: rest) p (by simp) hx' hp_gt'
        refine ⟨keep, popped ++ [b], hkeep, ?_, hpush, hturn, ?_⟩
        · rw [hrev, hdecomp, List.append_assoc]
        · intro v hv
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
          rcases hv with hvk | hvp | hvb
          · rw [hvk]; exact habove _ (by simp)
          · exact habove v (List.mem_cons_of_mem _ hvp)
          · rw [hvb]
            have ha_mem : a ∈ keep.getLast hkeep :: popped := by
              cases hpopEq : popped with
              | nil =>
                  rw [hpopEq, List.append_nil] at hdecomp
                  have h1 : (a :: rest).reverse.getLast (by simp) = a := by simp
                  have h2 : (a :: rest).reverse.getLast (by simp) = keep.getLast hkeep := by
                    simp [hdecomp]
                  rw [← h1, h2]
                  exact List.mem_cons_self
              | cons d ds =>
                  rw [hpopEq] at hdecomp
                  have ha_eq : (d :: ds).getLast (by simp) = a := by
                    have h1 : (a :: rest).reverse.getLast (by simp) = a := by simp
                    have h2 : (a :: rest).reverse.getLast (by simp) =
                        (d :: ds).getLast (by simp) := by
                      simp [hdecomp]
                    exact h2.symm.trans h1
                  exact List.mem_cons_of_mem _ (ha_eq ▸ List.getLast_mem (List.cons_ne_nil d ds))
            have ha_above : 0 ≤ orient2D (kineticProj t (keep.getLast hkeep))
                (kineticProj t p) (kineticProj t a) := habove a ha_mem
            have hka : (kineticProj t (keep.getLast hkeep)) 0 ≤ (kineticProj t a) 0 := by
              simp only [kineticProj_zero]
              have hk_in : keep.getLast hkeep ∈ (a :: rest).reverse := by
                rw [hdecomp]; exact List.mem_append_left _ (List.getLast_mem hkeep)
              have ha_last : (a :: rest).reverse = rest.reverse ++ [a] := by simp
              rw [ha_last] at hk_in hx'
              simp only [List.mem_append, List.mem_singleton] at hk_in
              rcases hk_in with hkr | heqa
              · exact ((List.pairwise_append.mp hx').2.2 _ hkr a (by simp)).le
              · rw [heqa]
            have hab_x : (kineticProj t a) 0 < (kineticProj t b) 0 := by
              simp only [kineticProj_zero]
              rw [hrev] at hx
              exact (List.pairwise_append.mp hx).2.2 a (by simp) b (by simp)
            have hbp_x : (kineticProj t b) 0 < (kineticProj t p) 0 := by
              simp only [kineticProj_zero]
              exact hp_gt b (by simp)
            exact above_bp_of_pop hka hab_x hbp_x ha_above hpop
      · push Not at hpop
        simp only [not_le.mpr hpop, ↓reduceIte]
        refine ⟨(b :: a :: rest).reverse, [], by simp, by simp, by simp, ?_, ?_⟩
        · intro pref x y hEq
          have hrev2 : (b :: a :: rest).reverse = rest.reverse ++ [a, b] := by simp
          rw [hrev2] at hEq
          have hlast := congrArg List.reverse hEq
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.cons.injEq] at hlast
          rcases hlast with ⟨rfl, rfl, _⟩
          exact hpop
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rw [hv]
          simp [orient2D_eq]

private lemma pushLowerAt_preserves_chain {pref rev : List Point3D} {t : ℝ} {p : Point3D}
    (hpref_pw : pref.Pairwise (fun u v ↦ u 0 < v 0))
    (hpref : IsLowerHullChainAt pref t rev.reverse)
    (hp_gt : ∀ q ∈ pref, q 0 < p 0) :
    IsLowerHullChainAt (pref ++ [p]) t (pushLowerAt t rev p).reverse := by
  rw [isLowerHullChainAt_iff] at hpref ⊢
  rcases hpref with ⟨hneRev, hsub, hpw, hminmax, hc3, hchain⟩
  have hne : rev ≠ [] := fun h ↦ hneRev (by simp [h])
  have hp_gt_rev : ∀ q ∈ rev.reverse, q 0 < p 0 := fun q hq ↦ hp_gt q (hsub q hq)
  obtain ⟨keep, popped, hkeep, hdecomp, hpush, hturn, habove⟩ :=
    pushLowerAt_spec t rev p hne hpw hp_gt_rev
  rw [hpush]
  have hkeep_sub : ∀ q ∈ keep, q ∈ pref := fun q hq ↦
    hsub q (by rw [hdecomp]; exact List.mem_append_left _ hq)
  have hkeep_pw : keep.Pairwise (fun u v ↦ u 0 < v 0) := by
    rw [hdecomp] at hpw
    exact hpw.sublist (List.sublist_append_left _ _)
  have hpw' : (keep ++ [p]).Pairwise (fun u v ↦ u 0 < v 0) := by
    rw [List.pairwise_append]
    refine ⟨hkeep_pw, List.pairwise_singleton _ _, ?_⟩
    intro u hu v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact hp_gt u (hkeep_sub u hu)
  have hkeep_head : keep.head hkeep = rev.reverse.head hneRev := by
    have : (keep ++ popped).head (by simp [hkeep]) = keep.head hkeep :=
      List.head_append_of_ne_nil hkeep
    simpa [hdecomp] using this.symm
  have hminmax' : ∀ hne' : keep ++ [p] ≠ [], ∀ q ∈ pref ++ [p],
      ((keep ++ [p]).head hne') 0 ≤ q 0 ∧ q 0 ≤ ((keep ++ [p]).getLast hne') 0 := by
    intro hne' q hq
    have hhd : (keep ++ [p]).head hne' = rev.reverse.head hneRev := by
      rw [List.head_append_of_ne_nil hkeep, hkeep_head]
    have hlt : (keep ++ [p]).getLast hne' = p := by simp
    rw [hhd, hlt]
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hqp | rfl
    · exact ⟨(hminmax hneRev q hqp).1, (hp_gt q hqp).le⟩
    · have h0 : rev.reverse.head hneRev ∈ pref := hsub _ (List.head_mem hneRev)
      exact ⟨(hp_gt _ h0).le, le_rfl⟩
  have hkeep_c3 : Chain3 (fun a b c ↦
      0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c)) keep := by
    rw [hdecomp] at hc3
    exact chain3_of_append_left hc3
  have hc3' : Chain3 (fun a b c ↦
      0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c)) (keep ++ [p]) :=
    chain3_append_singleton hkeep_c3 hturn
  have hkeep_chain : keep.IsChain (fun a b ↦ ∀ q ∈ pref,
      0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by
    rw [hdecomp] at hchain
    exact isChain_of_append_left hchain
  have hp_above_keep : keep.IsChain (fun a b ↦
      0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t p)) :=
    isChain_of_append_left (chain_above_all_members hpw' hc3' (by simp))
  have hkeep_chain' : keep.IsChain (fun a b ↦ ∀ q ∈ pref ++ [p],
      0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by
    have hcomb : ∀ (l : List Point3D),
        l.IsChain (fun a b ↦ ∀ q ∈ pref,
          0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) →
        l.IsChain (fun a b ↦
          0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t p)) →
        l.IsChain (fun a b ↦ ∀ q ∈ pref ++ [p],
          0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by
      intro l
      induction l with
      | nil => intro _ _; exact List.IsChain.nil
      | cons x tl ih =>
          cases tl with
          | nil => intro _ _; exact List.IsChain.singleton x
          | cons y tl' =>
              intro h1 h2
              rw [List.isChain_cons_cons] at h1 h2 ⊢
              refine ⟨?_, ih h1.2 h2.2⟩
              intro q hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with hqp | rfl
              · exact h1.1 q hqp
              · exact h2.1
    exact hcomb keep hkeep_chain hp_above_keep
  have hnew_edge : ∀ q ∈ pref ++ [p],
      0 ≤ orient2D (kineticProj t (keep.getLast hkeep)) (kineticProj t p) (kineticProj t q) := by
    set b := keep.getLast hkeep
    have hb_in : b ∈ pref := hkeep_sub b (List.getLast_mem hkeep)
    have hbp : (kineticProj t b) 0 < (kineticProj t p) 0 := by
      simp only [kineticProj_zero]; exact hp_gt b hb_in
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hqp | rfl
    · by_cases hqb : q 0 ≤ b 0
      · by_cases hklen : 2 ≤ keep.length
        · obtain ⟨kp, a, b', hkeq⟩ := exists_init_two_of_length_ge_two hklen
          have hbb' : b' = b := by
            have := congrArg (fun l ↦ l.getLast?) hkeq
            simp only [List.getLast?_eq_some_getLast hkeep, List.getLast?_append_of_ne_nil _
              (List.cons_ne_nil a [b']), List.getLast?_cons_cons, List.getLast?_singleton,
              Option.some.injEq] at this
            exact this.symm
          subst hbb'
          have hab_turn : 0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t p) :=
            hturn kp a b hkeq
          have hab_x : (kineticProj t a) 0 < (kineticProj t b) 0 := by
            simp only [kineticProj_zero]
            rw [hkeq] at hkeep_pw
            have hsub2 : ([a, b] : List Point3D).Pairwise (fun u v ↦ u 0 < v 0) :=
              hkeep_pw.sublist (List.sublist_append_right kp [a, b])
            exact (List.pairwise_cons.mp hsub2).1 b (by simp)
          have hslop : slope2D (kineticProj t a) (kineticProj t b) <
              slope2D (kineticProj t b) (kineticProj t p) :=
            (orient2D_pos_iff_slope_lt hab_x hbp).mp hab_turn
          have hq_ab : 0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q) :=
            isChain_of_mem_adj hkeep_chain (pref := kp) (suff := []) (by simpa using hkeq) q hqp
          rw [orient2D_nonneg_iff_above_line_right hab_x] at hq_ab
          rw [orient2D_nonneg_iff_above_line hbp]
          have hmul : slope2D (kineticProj t b) (kineticProj t p) *
              ((kineticProj t q) 0 - (kineticProj t b) 0) ≤
              slope2D (kineticProj t a) (kineticProj t b) *
              ((kineticProj t q) 0 - (kineticProj t b) 0) :=
            mul_le_mul_of_nonpos_right hslop.le (by simp only [kineticProj_zero]; linarith)
          linarith
        · have hk1 : keep.length = 1 := by
            have := List.length_pos_of_ne_nil hkeep; omega
          obtain ⟨x, hkeq⟩ := List.length_eq_one_iff.mp hk1
          have hbx : b = x := by simp [b, hkeq]
          have hmin_q : x 0 ≤ q 0 := by
            have h1 := (hminmax hneRev q hqp).1
            have h2 : rev.reverse.head hneRev = x := by
              rw [← hkeep_head]; simp [hkeq]
            rw [h2] at h1
            exact h1
          have hxq : q 0 = b 0 := le_antisymm hqb (by rw [hbx]; exact hmin_q)
          have hqb_eq : q = b := injOn_x_of_pairwise hpref_pw q hqp b hb_in hxq
          rw [hqb_eq]; simp [orient2D_eq]
      · push Not at hqb
        have hpop_ne : popped ≠ [] := by
          intro hpe
          rw [hpe, List.append_nil] at hdecomp
          have hmax := (hminmax hneRev q hqp).2
          have hlast_eq : rev.reverse.getLast hneRev = b := by simp [b, hdecomp]
          rw [hlast_eq] at hmax
          linarith
        have hlast_pop : (b :: popped).getLast (by simp) = rev.reverse.getLast hneRev := by
          have h1 : (keep ++ popped).getLast (by simp [hkeep]) = popped.getLast hpop_ne :=
            List.getLast_append_of_ne_nil _ hpop_ne
          have h2 : (b :: popped).getLast (by simp) = popped.getLast hpop_ne :=
            List.getLast_cons hpop_ne
          rw [h2, ← h1]
          simp [hdecomp]
        have hbp_len : 2 ≤ (b :: popped).length := by
          have := List.length_pos_of_ne_nil hpop_ne; simp; omega
        obtain ⟨u, v, ⟨pr, sf, hEq⟩, huq, hqv⟩ :=
          exists_enclosing_edge (chain := b :: popped) (by simp) hbp_len
            (by simpa using hqb.le) (by rw [hlast_pop]; exact (hminmax hneRev q hqp).2)
        have hkeep_split : ∃ kinit, keep = kinit ++ [b] :=
          ⟨keep.dropLast, (List.dropLast_append_getLast hkeep).symm⟩
        rcases hkeep_split with ⟨kinit, hkinit⟩
        have hrev_eq : rev.reverse = (kinit ++ pr) ++ [u, v] ++ sf := by
          rw [hdecomp, hkinit, List.append_assoc, List.singleton_append, hEq]
          simp only [List.append_assoc]
        have hq_uv : 0 ≤ orient2D (kineticProj t u) (kineticProj t v) (kineticProj t q) :=
          isChain_of_mem_adj hchain hrev_eq q hqp
        have huv_x : (kineticProj t u) 0 < (kineticProj t v) 0 := by
          simp only [kineticProj_zero]
          have hsub2 : ([u, v] : List Point3D).Pairwise (fun x y ↦ x 0 < y 0) :=
            hpw.sublist (by
              rw [hrev_eq, List.append_assoc]
              exact (List.sublist_append_left [u, v] sf).trans
                (List.sublist_append_right (kinit ++ pr) _))
          exact (List.pairwise_cons.mp hsub2).1 v (by simp)
        have hu_mem : u ∈ b :: popped := by rw [hEq]; simp
        have hv_mem : v ∈ b :: popped := by rw [hEq]; simp
        exact above_line_of_between_above hbp huv_x (by simpa using huq) (by simpa using hqv)
          (habove u hu_mem) (habove v hv_mem) hq_uv
    · simp [orient2D_eq, mul_comm]
  refine ⟨by simp, ?_, hpw', hminmax', hc3', isChain_append_singleton hkeep_chain' ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq ⊢
    rcases hq with hqk | rfl
    · exact Or.inl (hkeep_sub q hqk)
    · exact Or.inr rfl
  · intro _
    exact hnew_edge

private lemma lowerHullAt_fold_aux (t : ℝ) :
    ∀ (pref : List Point3D) (rest : List Point3D) (rev : List Point3D),
      (pref ++ rest).Pairwise (fun u v ↦ u 0 < v 0) →
      IsLowerHullChainAt pref t rev.reverse →
      IsLowerHullChainAt (pref ++ rest) t (rest.foldl (pushLowerAt t) rev).reverse := by
  intro pref rest
  induction rest generalizing pref with
  | nil =>
      intro rev _ hpref
      simpa using hpref
  | cons p tail ih =>
      intro rev hpw hpref
      have hpw_split := List.pairwise_append.mp hpw
      have hpref_pw : pref.Pairwise (fun u v ↦ u 0 < v 0) := hpw_split.1
      have hp_gt : ∀ q ∈ pref, q 0 < p 0 := fun q hq ↦ hpw_split.2.2 q hq p (by simp)
      have hnext := pushLowerAt_preserves_chain hpref_pw hpref hp_gt
      have hreassoc : pref ++ p :: tail = (pref ++ [p]) ++ tail := by simp
      rw [hreassoc] at hpw ⊢
      exact ih (pref ++ [p]) (pushLowerAt t rev p) hpw hnext

/-- Correctness of `lowerHullAt` (`main.tex:64`): for every nonempty strictly `x`-sorted 3D point
list `pts` and every time `t : ℝ`, `lowerHullAt pts t` is a valid strict 2D lower-hull chain of
`pts` at time `t`. -/
public theorem lowerHullAt_isLowerHullChainAt {pts : List Point3D} (hne : pts ≠ [])
    (hx : pts.Pairwise (fun u v ↦ u 0 < v 0)) (t : ℝ) :
    IsLowerHullChainAt pts t (lowerHullAt pts t) := by
  cases pts with
  | nil => exact (hne rfl).elim
  | cons p₀ rest =>
      rw [lowerHullAt_eq, List.foldl_cons, pushLowerAt_nil]
      have hbase : IsLowerHullChainAt [p₀] t ([p₀] : List Point3D).reverse := by
        rw [isLowerHullChainAt_iff]
        refine ⟨by simp, by simp, by simp, ?_, by simp, by simp⟩
        intro _ q hq
        simp only [List.mem_singleton] at hq
        subst hq
        simp
      have hres := lowerHullAt_fold_aux t [p₀] rest [p₀] (by simpa using hx) hbase
      simpa using hres

/-! ### 4. Exposure Equivalence, Uniqueness, and 3D Vertex Recovery (`main.tex:64`) -/

/-- Exact exposed-vertex characterization of any strict 2D lower-hull chain: a point `p ∈ pts`
lies on `chain` if and only if `π_t(p)` is strictly lower-exposed in `π_t(pts)`. -/
public theorem mem_lowerHullChainAt_iff_strictlyLowerExposed {pts chain : List Point3D} {t : ℝ}
    (hx : pts.Pairwise (fun u v ↦ u 0 < v 0)) (hch : IsLowerHullChainAt pts t chain)
    {p : Point3D} :
    p ∈ chain ↔
      p ∈ pts ∧ IsStrictlyLowerExposed2D (kineticProj t '' {q | q ∈ pts}) (kineticProj t p) := by
  rw [isLowerHullChainAt_iff] at hch
  rcases hch with ⟨hne, hsub, hpw, hminmax, hc3, hchain⟩
  constructor
  · intro hp
    have hp_pts : p ∈ pts := hsub p hp
    refine ⟨hp_pts, ?_⟩
    rw [isStrictlyLowerExposed2D_iff]
    refine ⟨⟨p, hp_pts, rfl⟩, ?_⟩
    obtain ⟨pref, suff, hsplit⟩ := List.append_of_mem hp
    have hex_m : ∃ m : ℝ,
        (∀ q ∈ pts, q 0 < p 0 →
          (kineticProj t p) 1 - m * (kineticProj t p) 0 <
            (kineticProj t q) 1 - m * (kineticProj t q) 0) ∧
        (∀ q ∈ pts, p 0 < q 0 →
          (kineticProj t p) 1 - m * (kineticProj t p) 0 <
            (kineticProj t q) 1 - m * (kineticProj t q) 0) := by
      cases hpr : pref.reverse with
      | nil =>
          have hpref_nil : pref = [] := by simpa using congrArg List.reverse hpr
          subst hpref_nil
          cases suff with
          | nil =>
              refine ⟨0, ?_, ?_⟩
              · intro q hq hlt
                have := (hminmax hne q hq).1
                simp only [hsplit, List.nil_append, List.head_cons] at this
                linarith
              · intro q hq hgt
                have := (hminmax hne q hq).2
                simp only [hsplit, List.nil_append, List.getLast_singleton] at this
                linarith
          | cons r suff' =>
              have hpr_x : (kineticProj t p) 0 < (kineticProj t r) 0 := by
                simp only [kineticProj_zero]
                rw [hsplit] at hpw
                exact (List.pairwise_cons.mp hpw).1 r (by simp)
              refine ⟨slope2D (kineticProj t p) (kineticProj t r) - 1, ?_, ?_⟩
              · intro q hq hlt
                have := (hminmax hne q hq).1
                simp only [hsplit, List.nil_append, List.head_cons] at this
                linarith
              · intro q hq hgt
                have hq_edge : 0 ≤ orient2D (kineticProj t p) (kineticProj t r)
                    (kineticProj t q) :=
                  isChain_of_mem_adj hchain (pref := []) (suff := suff') (by simpa using hsplit)
                    q hq
                rw [orient2D_nonneg_iff_above_line hpr_x] at hq_edge
                have hpos : 0 < (kineticProj t q) 0 - (kineticProj t p) 0 := by
                  simp only [kineticProj_zero]; linarith
                linarith
      | cons l prevRev =>
          have hpref_eq : pref = prevRev.reverse ++ [l] := by
            have := congrArg List.reverse hpr; simpa using this
          have hlp_x : (kineticProj t l) 0 < (kineticProj t p) 0 := by
            simp only [kineticProj_zero]
            have hsub2 : ([l, p] : List Point3D).Pairwise (fun u v ↦ u 0 < v 0) :=
              hpw.sublist (by
                rw [hsplit, hpref_eq]
                have : prevRev.reverse ++ [l] ++ p :: suff =
                    prevRev.reverse ++ ([l, p] ++ suff) := by simp
                rw [this]
                exact (List.sublist_append_left [l, p] suff).trans
                  (List.sublist_append_right prevRev.reverse _))
            exact (List.pairwise_cons.mp hsub2).1 p (by simp)
          have hleft_edge : ∀ q ∈ pts,
              0 ≤ orient2D (kineticProj t l) (kineticProj t p) (kineticProj t q) :=
            isChain_of_mem_adj hchain (pref := prevRev.reverse) (suff := suff)
              (by rw [hsplit, hpref_eq]; simp [List.append_assoc])
          cases suff with
          | nil =>
              refine ⟨slope2D (kineticProj t l) (kineticProj t p) + 1, ?_, ?_⟩
              · intro q hq hlt
                have hq_edge := hleft_edge q hq
                rw [orient2D_nonneg_iff_above_line_right hlp_x] at hq_edge
                have hneg : (kineticProj t q) 0 - (kineticProj t p) 0 < 0 := by
                  simp only [kineticProj_zero]; linarith
                linarith
              · intro q hq hgt
                have hmax := (hminmax hne q hq).2
                have hlast : chain.getLast hne = p := by simp [hsplit]
                rw [hlast] at hmax
                linarith
          | cons r suff' =>
              have hpr_x : (kineticProj t p) 0 < (kineticProj t r) 0 := by
                simp only [kineticProj_zero]
                have hsub2 : ([p, r] : List Point3D).Pairwise (fun u v ↦ u 0 < v 0) :=
                  hpw.sublist (by
                    rw [hsplit, hpref_eq]
                    have : prevRev.reverse ++ [l] ++ p :: r :: suff' =
                        (prevRev.reverse ++ [l]) ++ ([p, r] ++ suff') := by simp
                    rw [this]
                    exact (List.sublist_append_left [p, r] suff').trans
                      (List.sublist_append_right _ _))
                exact (List.pairwise_cons.mp hsub2).1 r (by simp)
              have hright_edge : ∀ q ∈ pts,
                  0 ≤ orient2D (kineticProj t p) (kineticProj t r) (kineticProj t q) :=
                isChain_of_mem_adj hchain (pref := pref) (suff := suff')
                  (by rw [hsplit]; simp)
              have hturn : 0 < orient2D (kineticProj t l) (kineticProj t p) (kineticProj t r) :=
                chain3_of_mem_adj3 hc3 (pref := prevRev.reverse) (suff := suff')
                  (by rw [hsplit, hpref_eq]; simp [List.append_assoc])
              have hslop : slope2D (kineticProj t l) (kineticProj t p) <
                  slope2D (kineticProj t p) (kineticProj t r) :=
                (orient2D_pos_iff_slope_lt hlp_x hpr_x).mp hturn
              set m := (slope2D (kineticProj t l) (kineticProj t p) +
                slope2D (kineticProj t p) (kineticProj t r)) / 2
              have hm1 : slope2D (kineticProj t l) (kineticProj t p) < m := by
                simp only [m]; linarith
              have hm2 : m < slope2D (kineticProj t p) (kineticProj t r) := by
                simp only [m]; linarith
              refine ⟨m, ?_, ?_⟩
              · intro q hq hlt
                have hq_edge := hleft_edge q hq
                rw [orient2D_nonneg_iff_above_line_right hlp_x] at hq_edge
                have hneg : (kineticProj t q) 0 - (kineticProj t p) 0 < 0 := by
                  simp only [kineticProj_zero]; linarith
                have hmul := mul_lt_mul_of_neg_right hm1 hneg
                linarith
              · intro q hq hgt
                have hq_edge := hright_edge q hq
                rw [orient2D_nonneg_iff_above_line hpr_x] at hq_edge
                have hpos : 0 < (kineticProj t q) 0 - (kineticProj t p) 0 := by
                  simp only [kineticProj_zero]; linarith
                have hmul := mul_lt_mul_of_pos_right hm2 hpos
                linarith
    rcases hex_m with ⟨m, hleft, hright⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨q, hq, rfl⟩ hne_proj
    have hqp : q ≠ p := fun h ↦ hne_proj (congrArg _ h)
    have hne_x : q 0 ≠ p 0 := fun h ↦ hqp (injOn_x_of_pairwise hx q hq p hp_pts h)
    rcases lt_or_gt_of_ne hne_x with hlt | hgt
    · exact hleft q hq hlt
    · exact hright q hq hgt
  · rintro ⟨hp_pts, hexp⟩
    rw [isStrictlyLowerExposed2D_iff] at hexp
    rcases hexp with ⟨_, m, hm⟩
    by_contra hp_not
    by_cases hlen : 2 ≤ chain.length
    · obtain ⟨u, v, ⟨pr, sf, hEq⟩, hup, hpv⟩ :=
        exists_enclosing_edge hne hlen (hminmax hne p hp_pts).1 (hminmax hne p hp_pts).2
      have hu_mem : u ∈ chain := by rw [hEq]; simp
      have hv_mem : v ∈ chain := by rw [hEq]; simp
      have hpu : p ≠ u := fun h ↦ hp_not (h ▸ hu_mem)
      have hpv_ne : p ≠ v := fun h ↦ hp_not (h ▸ hv_mem)
      have hpu_proj : kineticProj t u ≠ kineticProj t p := by
        intro h
        have hxeq : u 0 = p 0 := by
          have := congrArg (fun x : Point2D ↦ x 0) h; simpa using this
        exact hpu (injOn_x_of_pairwise hx u (hsub u hu_mem) p hp_pts hxeq).symm
      have hpv_proj : kineticProj t v ≠ kineticProj t p := by
        intro h
        have hxeq : v 0 = p 0 := by
          have := congrArg (fun x : Point2D ↦ x 0) h; simpa using this
        exact hpv_ne (injOn_x_of_pairwise hx v (hsub v hv_mem) p hp_pts hxeq).symm
      have hlt_u : (kineticProj t p) 1 - m * (kineticProj t p) 0 <
          (kineticProj t u) 1 - m * (kineticProj t u) 0 :=
        hm _ ⟨u, hsub u hu_mem, rfl⟩ hpu_proj
      have hlt_v : (kineticProj t p) 1 - m * (kineticProj t p) 0 <
          (kineticProj t v) 1 - m * (kineticProj t v) 0 :=
        hm _ ⟨v, hsub v hv_mem, rfl⟩ hpv_proj
      have huv_x : (kineticProj t u) 0 < (kineticProj t v) 0 := by
        simp only [kineticProj_zero]
        have hsub2 : ([u, v] : List Point3D).Pairwise (fun x y ↦ x 0 < y 0) :=
          hpw.sublist (by
            rw [hEq, List.append_assoc]
            exact (List.sublist_append_left [u, v] sf).trans (List.sublist_append_right pr _))
        exact (List.pairwise_cons.mp hsub2).1 v (by simp)
      have hp_edge : 0 ≤ orient2D (kineticProj t u) (kineticProj t v) (kineticProj t p) :=
        isChain_of_mem_adj hchain hEq p hp_pts
      rw [orient2D_nonneg_iff_above_line huv_x] at hp_edge
      have hden : 0 < (kineticProj t v) 0 - (kineticProj t u) 0 := by linarith
      set lam : ℝ := ((kineticProj t p) 0 - (kineticProj t u) 0) /
        ((kineticProj t v) 0 - (kineticProj t u) 0)
      have hlam0 : 0 ≤ lam := div_nonneg (by simp only [kineticProj_zero]; linarith) hden.le
      have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by simp only [kineticProj_zero]; linarith)
      have h1m : 0 ≤ 1 - lam := by linarith
      have hseg : (1 - lam) * ((kineticProj t u) 1 - m * (kineticProj t u) 0) +
          lam * ((kineticProj t v) 1 - m * (kineticProj t v) 0) =
          ((kineticProj t u) 1 + slope2D (kineticProj t u) (kineticProj t v) *
            ((kineticProj t p) 0 - (kineticProj t u) 0)) - m * (kineticProj t p) 0 := by
        simp only [lam, slope2D_eq]
        field_simp [hden.ne']
        ring
      have h1 := mul_le_mul_of_nonneg_left hlt_u.le h1m
      have h2 := mul_le_mul_of_nonneg_left hlt_v.le hlam0
      have hstr : (kineticProj t p) 1 - m * (kineticProj t p) 0 <
          (1 - lam) * ((kineticProj t u) 1 - m * (kineticProj t u) 0) +
          lam * ((kineticProj t v) 1 - m * (kineticProj t v) 0) := by
        by_cases hlampos : 0 < lam
        · have h2s := mul_lt_mul_of_pos_left hlt_v hlampos; linarith
        · have h1m_pos : 0 < 1 - lam := by linarith
          have h1s := mul_lt_mul_of_pos_left hlt_u h1m_pos; linarith
      linarith
    · have hlen1 : chain.length = 1 := by
        have := List.length_pos_of_ne_nil hne; omega
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
      have h1 := (hminmax (by simp) p hp_pts).1
      have h2 := (hminmax (by simp) p hp_pts).2
      simp only [List.head_cons, List.getLast_singleton] at h1 h2
      have hpx := injOn_x_of_pairwise hx p hp_pts x (hsub x (by simp)) (le_antisymm h2 h1)
      exact hp_not (by simp [hpx])

/-- Uniqueness of the strict 2D lower convex hull chain at time `t`. -/
public theorem isLowerHullChainAt_unique {pts c₁ c₂ : List Point3D} {t : ℝ}
    (hx : pts.Pairwise (fun u v ↦ u 0 < v 0))
    (h₁ : IsLowerHullChainAt pts t c₁) (h₂ : IsLowerHullChainAt pts t c₂) :
    c₁ = c₂ := by
  apply eq_of_pairwise_x_eq_mem (isLowerHullChainAt_iff.mp h₁).2.2.1
    (isLowerHullChainAt_iff.mp h₂).2.2.1
  intro p
  rw [mem_lowerHullChainAt_iff_strictlyLowerExposed hx h₁,
    mem_lowerHullChainAt_iff_strictlyLowerExposed hx h₂]

/-- Membership in `lowerHullAt pts t` is equivalent to strict 2D lower exposure at time `t`. -/
public theorem mem_lowerHullAt_iff_strictlyLowerExposed {pts : List Point3D} (hne : pts ≠ [])
    (hx : pts.Pairwise (fun u v ↦ u 0 < v 0)) (t : ℝ) {p : Point3D} :
    p ∈ lowerHullAt pts t ↔
      p ∈ pts ∧ IsStrictlyLowerExposed2D (kineticProj t '' {q | q ∈ pts}) (kineticProj t p) :=
  mem_lowerHullChainAt_iff_strictlyLowerExposed hx (lowerHullAt_isLowerHullChainAt hne hx t)

private lemma kineticProjUpper_eq_comp (t : ℝ) (p : Point3D) :
    kineticProjUpper t p = kineticProj t (reflectYZ p) := by
  ext i
  fin_cases i
  · change kineticProjUpper t p 0 = kineticProj t (reflectYZ p) 0
    simp
  · change kineticProjUpper t p 1 = kineticProj t (reflectYZ p) 1
    simp

/-- Exact 3D convex-hull vertex recovery via kinetic 2D lower and upper hulls (`main.tex:64`):
for any nonempty strictly `x`-sorted 3D point list `pts`, a point `p` is an extreme point of
`convexHull ℝ {q | q ∈ pts}` iff `p` appears on `lowerHullAt pts t` or `upperHullAt pts t` at
some time `t ∈ ℝ`. -/
public theorem mem_convexHullVertices_iff_lower_or_upper_hullAt {pts : List Point3D}
    (hne : pts ≠ []) (hx : pts.Pairwise (fun u v ↦ u 0 < v 0)) {p : Point3D} :
    p ∈ convexHullVertices {q | q ∈ pts} ↔
      ∃ t : ℝ, p ∈ lowerHullAt pts t ∨ p ∈ upperHullAt pts t := by
  have hFin : ({q : Point3D | q ∈ pts}).Finite := pts.finite_toSet
  have hInj : Set.InjOn (fun q : Point3D ↦ q 0) {q | q ∈ pts} :=
    fun a ha b hb heq ↦ injOn_x_of_pairwise hx a ha b hb heq
  rw [mem_convexHullVertices_iff_kinetic_exposed hFin hInj]
  have hmap_ne : pts.map reflectYZ ≠ [] := by simp [hne]
  have hmap_pw : (pts.map reflectYZ).Pairwise (fun u v ↦ u 0 < v 0) := by
    rw [List.pairwise_map]
    exact hx.imp (fun {a b} h ↦ by simpa using h)
  have himg_eq : ∀ t : ℝ, kineticProj t '' {x | x ∈ pts.map reflectYZ} =
      kineticProjUpper t '' {x | x ∈ pts} := by
    intro t
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, kineticProjUpper_eq_comp t y⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨reflectYZ y, ⟨y, hy, rfl⟩, (kineticProjUpper_eq_comp t y).symm⟩
  have hupper_iff : ∀ t : ℝ, p ∈ upperHullAt pts t ↔
      p ∈ pts ∧
        IsStrictlyLowerExposed2D (kineticProjUpper t '' {q | q ∈ pts}) (kineticProjUpper t p) := by
    intro t
    rw [upperHullAt_eq, List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h1 := (mem_lowerHullAt_iff_strictlyLowerExposed hmap_ne hmap_pw t).mp hr
      rcases h1 with ⟨hr_map, hexp⟩
      rcases List.mem_map.mp hr_map with ⟨q, hq, hqr⟩
      have hrq : reflectYZ r = q := by rw [← hqr, reflectYZ_involutive]
      subst hrq
      refine ⟨hq, ?_⟩
      rw [← himg_eq t, kineticProjUpper_eq_comp, reflectYZ_involutive]
      exact hexp
    · rintro ⟨hp_pts, hexp⟩
      refine ⟨reflectYZ p, ?_, reflectYZ_involutive p⟩
      rw [mem_lowerHullAt_iff_strictlyLowerExposed hmap_ne hmap_pw t]
      refine ⟨List.mem_map.mpr ⟨p, hp_pts, rfl⟩, ?_⟩
      rw [himg_eq t, ← kineticProjUpper_eq_comp]
      exact hexp
  constructor
  · rintro ⟨hp_pts, t, hlow | hup⟩
    · exact ⟨t, Or.inl ((mem_lowerHullAt_iff_strictlyLowerExposed hne hx t).mpr ⟨hp_pts, hlow⟩)⟩
    · exact ⟨t, Or.inr ((hupper_iff t).mpr ⟨hp_pts, hup⟩)⟩
  · rintro ⟨t, hlow | hup⟩
    · obtain ⟨hp_pts, hexp⟩ := (mem_lowerHullAt_iff_strictlyLowerExposed hne hx t).mp hlow
      exact ⟨hp_pts, t, Or.inl hexp⟩
    · obtain ⟨hp_pts, hexp⟩ := (hupper_iff t).mp hup
      exact ⟨hp_pts, t, Or.inr hexp⟩

/-! ### 5. Graham-Scan-Like `O(n)` Merge & Bottom-Up = Top-Down Equivalence (`main.tex:64–66`) -/

/-- Graham-scan-like linear-time merge of two `x`-separated 2D lower hull chains `hL` and `hR`
at time `t` (`main.tex:64`). -/
public noncomputable def mergeLowerHullAt (t : ℝ) (hL hR : List Point3D) : List Point3D :=
  (hR.foldl (pushLowerAt t) hL.reverse).reverse

/-- Exact elementary pop/push step count of `pushLowerAt t stack p`. -/
public noncomputable def pushLowerSteps (t : ℝ) : List Point3D → Point3D → ℕ
  | b :: a :: rest, p =>
      if orient2D (kineticProj t a) (kineticProj t b) (kineticProj t p) ≤ 0 then
        1 + pushLowerSteps t (a :: rest) p
      else
        1
  | _, _ => 1

private lemma pushLowerSteps_add_length (t : ℝ) (stack : List Point3D) (p : Point3D) :
    pushLowerSteps t stack p + (pushLowerAt t stack p).length = stack.length + 2 := by
  match stack with
  | [] => simp [pushLowerSteps, pushLowerAt_nil]
  | [a] => simp [pushLowerSteps, pushLowerAt_singleton]
  | b :: a :: rest =>
      rw [pushLowerSteps, pushLowerAt_cons_cons]
      by_cases h : orient2D (kineticProj t a) (kineticProj t b) (kineticProj t p) ≤ 0
      · simp only [h, ↓reduceIte]
        have ih := pushLowerSteps_add_length t (a :: rest) p
        simp only [List.length_cons] at ih ⊢
        omega
      · simp only [h, ↓reduceIte, List.length_cons]
        omega

/-- Total elementary pop/push steps performed by `mergeLowerHullAt t hL hR`. -/
public noncomputable def mergeLowerHullSteps (t : ℝ) (hL hR : List Point3D) : ℕ :=
  (hR.foldl (fun (acc : List Point3D × ℕ) p ↦
    (pushLowerAt t acc.1 p, acc.2 + pushLowerSteps t acc.1 p)) (hL.reverse, 0)).2

private lemma foldl_steps_potential (t : ℝ) (hR : List Point3D) (stack : List Point3D) (c : ℕ) :
    let res := hR.foldl (fun (acc : List Point3D × ℕ) p ↦
      (pushLowerAt t acc.1 p, acc.2 + pushLowerSteps t acc.1 p)) (stack, c)
    res.2 + res.1.length = c + stack.length + 2 * hR.length := by
  induction hR generalizing stack c with
  | nil => simp
  | cons p rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (pushLowerAt t stack p) (c + pushLowerSteps t stack p)
      have h2 := pushLowerSteps_add_length t stack p
      omega

/-- Exact linear-time complexity bound for the Graham-scan-like hull merge (`main.tex:64`):
`mergeLowerHullSteps t hL hR ≤ hL.length + 2 * hR.length ≤ 2 * (hL.length + hR.length)`. -/
public theorem mergeLowerHullSteps_le (t : ℝ) (hL hR : List Point3D) :
    mergeLowerHullSteps t hL hR ≤ 2 * (hL.length + hR.length) := by
  have h := foldl_steps_potential t hR hL.reverse 0
  simp only [mergeLowerHullSteps, zero_add, List.length_reverse] at h ⊢
  omega

private lemma foldl_pushLowerAt_of_chain (t : ℝ) :
    ∀ (l : List Point3D),
      Chain3 (fun a b c ↦
        0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c)) l →
      l.foldl (pushLowerAt t) [] = l.reverse := by
  intro l hc3
  suffices hgen : ∀ (pref rest : List Point3D),
      Chain3 (fun a b c ↦
        0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c)) (pref ++ rest) →
      rest.foldl (pushLowerAt t) pref.reverse = (pref ++ rest).reverse by
    simpa using hgen [] l (by simpa using hc3)
  intro pref rest
  induction rest generalizing pref with
  | nil => intro _; simp
  | cons p tail ih =>
      intro hc
      simp only [List.foldl_cons]
      have hpush : pushLowerAt t pref.reverse p = (pref ++ [p]).reverse := by
        cases hpr : pref.reverse with
        | nil =>
            have hp0 : pref = [] := by simpa using congrArg List.reverse hpr
            simp [hp0]
        | cons b restR =>
            cases restR with
            | nil =>
                have hp1 : pref = [b] := by
                  have := congrArg List.reverse hpr; simpa using this
                simp [hp1]
            | cons a restR' =>
                have hp2 : pref = restR'.reverse ++ [a, b] := by
                  have := congrArg List.reverse hpr; simpa using this
                have hturn : 0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t p) :=
                  chain3_of_mem_adj3 hc (pref := restR'.reverse) (suff := tail)
                    (by rw [hp2]; simp [List.append_assoc])
                rw [pushLowerAt_cons_cons]
                simp only [not_le.mpr hturn, ↓reduceIte, hp2, List.reverse_append,
                  List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                  List.reverse_reverse]
      rw [hpush]
      have hreassoc : pref ++ p :: tail = (pref ++ [p]) ++ tail := by simp
      rw [hreassoc] at hc ⊢
      exact ih (pref ++ [p]) hc

/-- Exact correctness of `mergeLowerHullAt` (`main.tex:64`): merging the lower hulls of two
nonempty `x`-separated sorted point sets `L` and `R` produces `lowerHullAt (L ++ R) t`. -/
public theorem mergeLowerHullAt_eq_lowerHullAt_append {L R : List Point3D}
    (hLne : L ≠ []) (hRne : R ≠ [])
    (hxL : L.Pairwise (fun u v ↦ u 0 < v 0)) (hxR : R.Pairwise (fun u v ↦ u 0 < v 0))
    (hsep : ∀ a ∈ L, ∀ b ∈ R, a 0 < b 0) (t : ℝ) :
    mergeLowerHullAt t (lowerHullAt L t) (lowerHullAt R t) = lowerHullAt (L ++ R) t := by
  have hxLR : (L ++ R).Pairwise (fun u v ↦ u 0 < v 0) :=
    List.pairwise_append.mpr ⟨hxL, hxR, hsep⟩
  have hchL := lowerHullAt_isLowerHullChainAt hLne hxL t
  have hchR := lowerHullAt_isLowerHullChainAt hRne hxR t
  have hchLR := lowerHullAt_isLowerHullChainAt (by simp [hLne]) hxLR t
  set cL := lowerHullAt L t
  set cR := lowerHullAt R t
  have hcL_eq : cL.foldl (pushLowerAt t) [] = cL.reverse :=
    foldl_pushLowerAt_of_chain t cL (isLowerHullChainAt_iff.mp hchL).2.2.2.2.1
  have hmerge_eq : mergeLowerHullAt t cL cR = lowerHullAt (cL ++ cR) t := by
    rw [mergeLowerHullAt, lowerHullAt_eq, List.foldl_append, hcL_eq]
  rw [hmerge_eq]
  have hcL_pw := (isLowerHullChainAt_iff.mp hchL).2.2.1
  have hcR_pw := (isLowerHullChainAt_iff.mp hchR).2.2.1
  have hcL_sub := (isLowerHullChainAt_iff.mp hchL).2.1
  have hcR_sub := (isLowerHullChainAt_iff.mp hchR).2.1
  have hcLR_pw : (cL ++ cR).Pairwise (fun u v ↦ u 0 < v 0) :=
    List.pairwise_append.mpr
      ⟨hcL_pw, hcR_pw, fun a ha b hb ↦ hsep a (hcL_sub a ha) b (hcR_sub b hb)⟩
  have hcLR_ne : cL ++ cR ≠ [] := by simp [(isLowerHullChainAt_iff.mp hchL).1]
  have hchM := lowerHullAt_isLowerHullChainAt hcLR_ne hcLR_pw t
  apply eq_of_pairwise_x_eq_mem (isLowerHullChainAt_iff.mp hchM).2.2.1
    (isLowerHullChainAt_iff.mp hchLR).2.2.1
  intro p
  rw [mem_lowerHullChainAt_iff_strictlyLowerExposed hcLR_pw hchM,
    mem_lowerHullChainAt_iff_strictlyLowerExposed hxLR hchLR]
  constructor
  · rintro ⟨hp_cLR, hexp⟩
    have hp_LR : p ∈ L ++ R := by
      simp only [List.mem_append] at hp_cLR ⊢
      exact hp_cLR.imp (hcL_sub p) (hcR_sub p)
    refine ⟨hp_LR, ?_⟩
    rw [isStrictlyLowerExposed2D_iff] at hexp ⊢
    rcases hexp with ⟨_, m, hm⟩
    refine ⟨⟨p, hp_LR, rfl⟩, m, ?_⟩
    rintro _ ⟨q, hq_LR, rfl⟩ hne_proj
    have hge_of_hull : ∀ (S ch : List Point3D),
        S.Pairwise (fun u v ↦ u 0 < v 0) →
        IsLowerHullChainAt S t ch →
        (∀ x ∈ ch, x ∈ cL ++ cR) →
        q ∈ S →
        (kineticProj t p) 1 - m * (kineticProj t p) 0 <
          (kineticProj t q) 1 - m * (kineticProj t q) 0 := by
      intro S ch hSpw hSch hch_in hqS
      by_cases hq_ch : q ∈ ch
      · exact hm _ ⟨q, hch_in q hq_ch, rfl⟩ hne_proj
      · rcases isLowerHullChainAt_iff.mp hSch with ⟨hchNe, hchSub, hchPw, hchMM, _, hchEdge⟩
        by_cases hlen : 2 ≤ ch.length
        · obtain ⟨u, v, ⟨pr, sf, hEq⟩, huq, hqv⟩ :=
            exists_enclosing_edge hchNe hlen (hchMM hchNe q hqS).1 (hchMM hchNe q hqS).2
          have hu_in : u ∈ ch := by rw [hEq]; simp
          have hv_in : v ∈ ch := by rw [hEq]; simp
          have huv_x : (kineticProj t u) 0 < (kineticProj t v) 0 := by
            simp only [kineticProj_zero]
            have hsub2 : ([u, v] : List Point3D).Pairwise (fun x y ↦ x 0 < y 0) :=
              hchPw.sublist (by
                rw [hEq, List.append_assoc]
                exact (List.sublist_append_left [u, v] sf).trans (List.sublist_append_right pr _))
            exact (List.pairwise_cons.mp hsub2).1 v (by simp)
          have huv_ne : u ≠ v := fun h ↦ by
            have : (kineticProj t u) 0 = (kineticProj t v) 0 :=
              congrArg (fun x ↦ kineticProj t x 0) h
            linarith
          have hu_le : (kineticProj t p) 1 - m * (kineticProj t p) 0 ≤
              (kineticProj t u) 1 - m * (kineticProj t u) 0 := by
            by_cases hpu : kineticProj t u = kineticProj t p
            · rw [hpu]
            · exact (hm _ ⟨u, hch_in u hu_in, rfl⟩ hpu).le
          have hv_le : (kineticProj t p) 1 - m * (kineticProj t p) 0 ≤
              (kineticProj t v) 1 - m * (kineticProj t v) 0 := by
            by_cases hpv : kineticProj t v = kineticProj t p
            · rw [hpv]
            · exact (hm _ ⟨v, hch_in v hv_in, rfl⟩ hpv).le
          have hu_or_v_lt :
              (kineticProj t p) 1 - m * (kineticProj t p) 0 <
                (kineticProj t u) 1 - m * (kineticProj t u) 0 ∨
              (kineticProj t p) 1 - m * (kineticProj t p) 0 <
                (kineticProj t v) 1 - m * (kineticProj t v) 0 := by
            by_cases hpu : kineticProj t u = kineticProj t p
            · right
              apply hm _ ⟨v, hch_in v hv_in, rfl⟩
              intro hpv
              have hux : u 0 = p 0 := by simpa using congrArg (fun x : Point2D ↦ x 0) hpu
              have hvx : v 0 = p 0 := by simpa using congrArg (fun x : Point2D ↦ x 0) hpv
              exact huv_ne (injOn_x_of_pairwise hSpw u (hchSub u hu_in) v (hchSub v hv_in)
                (hux.trans hvx.symm))
            · exact Or.inl (hm _ ⟨u, hch_in u hu_in, rfl⟩ hpu)
          have hq_edge : 0 ≤ orient2D (kineticProj t u) (kineticProj t v) (kineticProj t q) :=
            isChain_of_mem_adj hchEdge hEq q hqS
          rw [orient2D_nonneg_iff_above_line huv_x] at hq_edge
          have hden : 0 < (kineticProj t v) 0 - (kineticProj t u) 0 := by linarith
          set lam : ℝ := ((kineticProj t q) 0 - (kineticProj t u) 0) /
            ((kineticProj t v) 0 - (kineticProj t u) 0)
          have hlam0 : 0 < lam := by
            have hqu_ne : q ≠ u := fun h ↦ hq_ch (h ▸ hu_in)
            have hqu_x : u 0 < q 0 := lt_of_le_of_ne huq
              (fun h ↦ hqu_ne (injOn_x_of_pairwise hSpw u (hchSub u hu_in) q hqS h).symm)
            exact div_pos (by simp only [kineticProj_zero]; linarith) hden
          have hlam1 : lam < 1 := by
            have hqv_ne : q ≠ v := fun h ↦ hq_ch (h ▸ hv_in)
            have hqv_x : q 0 < v 0 := lt_of_le_of_ne hqv
              (fun h ↦ hqv_ne (injOn_x_of_pairwise hSpw q hqS v (hchSub v hv_in) h))
            exact (div_lt_one hden).mpr (by simp only [kineticProj_zero]; linarith)
          have h1m : 0 < 1 - lam := by linarith
          have hseg : (1 - lam) * ((kineticProj t u) 1 - m * (kineticProj t u) 0) +
              lam * ((kineticProj t v) 1 - m * (kineticProj t v) 0) =
              ((kineticProj t u) 1 + slope2D (kineticProj t u) (kineticProj t v) *
                ((kineticProj t q) 0 - (kineticProj t u) 0)) - m * (kineticProj t q) 0 := by
            simp only [lam, slope2D_eq]; field_simp [hden.ne']; ring
          have h1 := mul_le_mul_of_nonneg_left hu_le h1m.le
          have h2 := mul_le_mul_of_nonneg_left hv_le hlam0.le
          rcases hu_or_v_lt with h1s | h2s
          · have := mul_lt_mul_of_pos_left h1s h1m; linarith
          · have := mul_lt_mul_of_pos_left h2s hlam0; linarith
        · have hlen1 : ch.length = 1 := by
            have := List.length_pos_of_ne_nil hchNe; omega
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
          have h1 := (hchMM (by simp) q hqS).1
          have h2 := (hchMM (by simp) q hqS).2
          simp only [List.head_cons, List.getLast_singleton] at h1 h2
          have hqx := injOn_x_of_pairwise hSpw q hqS x (hchSub x (by simp)) (le_antisymm h2 h1)
          exact (hq_ch (by simp [hqx])).elim
    simp only [List.mem_append] at hq_LR
    rcases hq_LR with hqL | hqR
    · exact hge_of_hull L cL hxL hchL (fun x hx ↦ List.mem_append_left _ hx) hqL
    · exact hge_of_hull R cR hxR hchR (fun x hx ↦ List.mem_append_right _ hx) hqR
  · rintro ⟨hp_LR, hexp⟩
    have hp_cLR : p ∈ cL ++ cR := by
      simp only [List.mem_append] at hp_LR ⊢
      rcases hp_LR with hpL | hpR
      · left
        rw [mem_lowerHullChainAt_iff_strictlyLowerExposed hxL hchL]
        refine ⟨hpL, ?_⟩
        rw [isStrictlyLowerExposed2D_iff] at hexp ⊢
        rcases hexp with ⟨_, m, hm⟩
        refine ⟨⟨p, hpL, rfl⟩, m, ?_⟩
        rintro _ ⟨q, hqL, rfl⟩ hne
        exact hm _ ⟨q, List.mem_append_left _ hqL, rfl⟩ hne
      · right
        rw [mem_lowerHullChainAt_iff_strictlyLowerExposed hxR hchR]
        refine ⟨hpR, ?_⟩
        rw [isStrictlyLowerExposed2D_iff] at hexp ⊢
        rcases hexp with ⟨_, m, hm⟩
        refine ⟨⟨p, hpR, rfl⟩, m, ?_⟩
        rintro _ ⟨q, hqR, rfl⟩ hne
        exact hm _ ⟨q, List.mem_append_right _ hqR, rfl⟩ hne
    refine ⟨hp_cLR, ?_⟩
    rw [isStrictlyLowerExposed2D_iff] at hexp ⊢
    rcases hexp with ⟨_, m, hm⟩
    refine ⟨⟨p, hp_cLR, rfl⟩, m, ?_⟩
    rintro _ ⟨q, hq_cLR, rfl⟩ hne
    have hq_LR : q ∈ L ++ R := by
      simp only [List.mem_append] at hq_cLR ⊢
      exact hq_cLR.imp (hcL_sub q) (hcR_sub q)
    exact hm _ ⟨q, hq_LR, rfl⟩ hne

end Papers.arxiv_1205_1171

end
