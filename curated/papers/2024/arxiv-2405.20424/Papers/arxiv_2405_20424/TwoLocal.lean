module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Euclidean Maximum Matchings in the Plane---Local to Global", arXiv:2405.20424,
   https://arxiv.org/abs/2405.20424. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20424.Defs

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Geometry.Euclidean.FermatTorricelli.Complex

/-!
# Helly's Theorem, Enlarged Disks, and `√(3 / 7)` Lower Bound for 2-Local Matchings

Formalizes Helly's theorem in `ℝ²` (Theorem 3) and Section 5 of Biniaz, Maheshwari, and Smid
(`arXiv:2405.20424`), proving
Lemma 1, Lemma 2, Theorem 6
(`\label{stretch-lemma}` with tightness of the factor `2 / √3`), and Theorem 7
(`\label{local2Euclidean-thr}`: every 2-local Euclidean maximum matching is a
`√(3 / 7)`-approximation of a global Euclidean maximum matching, so `μ_2 ≥ √(3 / 7)`).

## Main results

* `Papers.arxiv_2405_20424.helly_plane`: Theorem 3 (`Helly-thr`) for finite families of convex
  sets in `Plane`.
* `Papers.arxiv_2405_20424.endpoint_dist_sum_le`: Lemma 1 (`endpoint-lemma`).
* `Papers.arxiv_2405_20424.convex_quad_diag_le`: Lemma 2 (`diameter-lemma`).
* `Papers.arxiv_2405_20424.stretched_disks_nonempty_inter` and
  `Papers.arxiv_2405_20424.stretched_disks_factor_tight`: Theorem 6 (`stretch-lemma`).
* `Papers.arxiv_2405_20424.two_local_max_approx_euclidean` and
  `Papers.arxiv_2405_20424.muRatio_two_ge`: Theorem 7 (`local2Euclidean-thr`).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real

namespace Papers.arxiv_2405_20424

/-! ### Helly's theorem in `Plane` (Theorem 3) -/

/-- **Theorem 3 (`\label{Helly-thr}`, `main.tex:176-179`)**: Helly's theorem in `ℝ²` for finite
families of convex sets: if every subfamily of size at most `3` has nonempty intersection, then
the entire family has nonempty intersection. -/
theorem helly_plane {ι : Type*} {F : ι → Set Plane} {s : Finset ι}
    (hconv : ∀ i ∈ s, Convex ℝ (F i))
    (hinter : ∀ I ⊆ s, I.card ≤ 3 → (⋂ i ∈ I, F i).Nonempty) :
    (⋂ i ∈ s, F i).Nonempty := by
  have hdim : Module.finrank ℝ Plane + 1 = 3 := by
    rw [finrank_euclideanSpace_fin]
  exact Convex.helly_theorem' hconv (by simpa [hdim] using hinter)

/-- Triple-intersection form of Helly's theorem in `ℝ²`: if every triple
`(a, b, c)` from a finite family of convex sets in `Plane` has nonempty intersection, then the
entire family has nonempty intersection. -/
theorem helly_plane_triples {ι : Type*} {F : ι → Set Plane} {s : Finset ι}
    (hconv : ∀ i ∈ s, Convex ℝ (F i))
    (hinter : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, (F a ∩ F b ∩ F c).Nonempty) :
    (⋂ i ∈ s, F i).Nonempty := by
  classical
  refine helly_plane hconv fun I hIs hIcard ↦ ?_
  by_cases hIempty : I = ∅
  · subst hIempty
    exact ⟨0, by simp⟩
  · have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIempty
    obtain ⟨a, ha⟩ := hIne
    have hI1 := I.erase a
    by_cases h1 : (I.erase a).Nonempty
    · obtain ⟨b, hb⟩ := h1
      have hbI : b ∈ I := Finset.mem_of_mem_erase hb
      by_cases h2 : ((I.erase a).erase b).Nonempty
      · obtain ⟨c, hc⟩ := h2
        have hcI : c ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
        have hsub : I ⊆ {a, b, c} := by
          intro x hx
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hx3 : x ∈ (I.erase a).erase b :=
            Finset.mem_erase.mpr ⟨hnot.2.1, Finset.mem_erase.mpr ⟨hnot.1, hx⟩⟩
          have hc1 : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          have hc2 : c ≠ b := (Finset.mem_erase.mp hc).1
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hfour : ({a, b, c, x} : Finset ι) ⊆ I := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl <;> assumption
          have hcard4 : ({a, b, c, x} : Finset ι).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm hnot.2.2]
            · simp [hc2.symm, Ne.symm hnot.2.1]
            · simp [hba.symm, hc1.symm, Ne.symm hnot.1]
          have hle := Finset.card_le_card hfour
          omega
        obtain ⟨p, ⟨hpa, hpb⟩, hpc⟩ := hinter a (hIs ha) b (hIs hbI) c (hIs hcI)
        refine ⟨p, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl <;> assumption
      · have hsub : I ⊆ {a, b} := by
          intro x hx
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact h2 ⟨x, Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hx⟩⟩⟩
        obtain ⟨p, ⟨hpa, hpb⟩, _⟩ := hinter a (hIs ha) b (hIs hbI) a (hIs ha)
        refine ⟨p, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl <;> assumption
    · have hsub : I ⊆ {a} := by
        intro x hx
        by_contra hnot
        simp only [Finset.mem_singleton] at hnot
        exact h1 ⟨x, Finset.mem_erase.mpr ⟨hnot, hx⟩⟩
      obtain ⟨p, ⟨hpa, _⟩, _⟩ := hinter a (hIs ha) a (hIs ha) a (hIs ha)
      refine ⟨p, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
      rcases Finset.mem_singleton.mp (hsub hx) with rfl
      exact hpa

/-- Compact Helly's theorem in `ℝ²`: for an arbitrary (possibly infinite)
family of compact convex sets in `Plane`, if every triple has nonempty intersection then the whole
family has nonempty intersection. -/
theorem helly_plane_compact {ι : Type*} {F : ι → Set Plane}
    (hconv : ∀ i, Convex ℝ (F i))
    (hcomp : ∀ i, IsCompact (F i))
    (hinter : ∀ a b c : ι, (F a ∩ F b ∩ F c).Nonempty) :
    (⋂ i, F i).Nonempty := by
  have hdim : Module.finrank ℝ Plane + 1 = 3 := by
    rw [finrank_euclideanSpace_fin]
  refine Convex.helly_theorem_compact' hconv hcomp fun I hIcard ↦ ?_
  rw [hdim] at hIcard
  exact helly_plane_triples (fun i _ ↦ hconv i) (fun a _ b _ c _ ↦ hinter a b c)

/-! ### Lemma 1: Distance sum from a point near the midpoint of a segment -/

/-- **Lemma 1 (`\label{endpoint-lemma}`, `main.tex:244-249`)**: For any real `r`, if `p` is at
distance at most `r * dist a b / 2` from the midpoint of segment `ab`, then
`dist p a + dist p b ≤ √(r ^ 2 + 1) * dist a b`. -/
theorem endpoint_dist_sum_le {r : ℝ} (a b p : Plane)
    (hp : dist p (midpoint ℝ a b) ≤ r * dist a b / 2) :
    dist p a + dist p b ≤ Real.sqrt (r ^ 2 + 1) * dist a b := by
  let u : Plane := p - midpoint ℝ a b
  let v : Plane := (1 / 2 : ℝ) • (a - b)
  have hpa : p - a = u - v := by
    dsimp [u, v]
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hpb : p - b = u + v := by
    dsimp [u, v]
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hv_norm : ‖v‖ = dist a b / 2 := by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]
    ring
  have hu_le : ‖u‖ ≤ r * ‖v‖ := by
    rw [hv_norm]
    simpa [u, dist_eq_norm, mul_div_assoc] using hp
  have hpar : ‖u - v‖ ^ 2 + ‖u + v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  have hsq : (dist p a + dist p b) ^ 2 ≤ (Real.sqrt (r ^ 2 + 1) * dist a b) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, hpa, hpb, mul_pow, Real.sq_sqrt (by positivity)]
    have hcs : (‖u - v‖ + ‖u + v‖) ^ 2 ≤ 2 * (‖u - v‖ ^ 2 + ‖u + v‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u - v‖ - ‖u + v‖)]
    have hu_sq : ‖u‖ ^ 2 ≤ (r * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg u) hu_le 2
    have h2v : dist a b = 2 * ‖v‖ := by linarith
    rw [h2v]
    nlinarith [hpar, hu_sq]
  have hrhs_nonneg : 0 ≤ Real.sqrt (r ^ 2 + 1) * dist a b := by positivity
  nlinarith [dist_nonneg (x := p) (y := a), dist_nonneg (x := p) (y := b)]

/-! ### Plane-to-complex isometry and Lemma 2 (Ptolemy + Law of Cosines) -/

/-- Canonical real linear isometry equivalence `Plane ≃ₗᵢ[ℝ] ℂ` sending `(x, y)` to `x + y i`. -/
private noncomputable def planeToComplex : Plane ≃ₗᵢ[ℝ] ℂ :=
  { toFun := fun p ↦ ⟨p 0, p 1⟩
    invFun := fun z ↦ mkPt z.re z.im
    map_add' := fun p q ↦ Complex.ext rfl rfl
    map_smul' := fun r p ↦ Complex.ext (by simp) (by simp)
    left_inv := fun p ↦ by
      ext i
      fin_cases i
      · exact mkPt_zero (p 0) (p 1)
      · exact mkPt_one (p 0) (p 1)
    right_inv := fun z ↦ Complex.ext (mkPt_zero z.re z.im) (mkPt_one z.re z.im)
    norm_map' := fun p ↦ by
      change ‖(⟨p 0, p 1⟩ : ℂ)‖ = ‖p‖
      have h1 : ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := norm_sq_eq p
      nlinarith [norm_nonneg (⟨p 0, p 1⟩ : ℂ), norm_nonneg p] }

private lemma planeToComplex_dist (a b : Plane) :
    dist (planeToComplex a) (planeToComplex b) = dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, planeToComplex.norm_map]

private lemma planeToComplex_angle (a b c : Plane) :
    ∠ (planeToComplex a) (planeToComplex b) (planeToComplex c) = ∠ a b c := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub, ← map_sub]
  exact planeToComplex.toLinearIsometry.angle_map _ _

private lemma cos_le_neg_half_of_two_pi_div_three_le {θ : ℝ}
    (h1 : 2 * Real.pi / 3 ≤ θ) (h2 : θ ≤ Real.pi) :
    Real.cos θ ≤ -(1 / 2 : ℝ) := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have hrew : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hrew, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [← hcos]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], h2⟩
    h1

/-- Strengthened algebraic form of Lemma 2: for any points
`a, p, b, q : Plane` and radius `R` with `dist p a ≤ R`, `dist p b ≤ R`, and
`2π / 3 ≤ ∠ a q b`, we have `dist p q ≤ (2 / √3) * R`. (No convex-quadrilateral assumption is
needed.) -/
theorem dist_le_two_div_sqrt_three_of_angle_ge {a p b q : Plane} {R : ℝ}
    (hpa : dist p a ≤ R) (hpb : dist p b ≤ R) (hang : 2 * Real.pi / 3 ≤ ∠ a q b) :
    dist p q ≤ (2 / Real.sqrt 3) * R := by
  have hR_nonneg : 0 ≤ R := le_trans dist_nonneg hpa
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hfactor_ge_one : (1 : ℝ) ≤ 2 / Real.sqrt 3 := by
    rw [one_le_div hsqrt3_pos]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  by_cases hab : a = b
  · subst hab
    by_cases hqa : a = q
    · subst hqa
      calc dist p a ≤ R := hpa
        _ ≤ (2 / Real.sqrt 3) * R := le_mul_of_one_le_left hR_nonneg hfactor_ge_one
    · exfalso
      have hzero : ∠ a q a = 0 := by
        rw [EuclideanGeometry.angle, vsub_eq_sub]
        exact InnerProductGeometry.angle_self (sub_ne_zero.mpr hqa)
      linarith [Real.pi_pos]
  · have hptolemy : dist a b * dist p q ≤ R * (dist a q + dist b q) := by
      let A := planeToComplex a
      let P := planeToComplex p
      let B := planeToComplex b
      let Q := planeToComplex q
      have hid : (A - B) * (Q - P) = (A - Q) * (B - P) - (B - Q) * (A - P) := by ring
      have hnorm : ‖A - B‖ * ‖Q - P‖ ≤ ‖A - Q‖ * ‖B - P‖ + ‖B - Q‖ * ‖A - P‖ := by
        calc ‖A - B‖ * ‖Q - P‖
            = ‖(A - B) * (Q - P)‖ := (norm_mul _ _).symm
          _ = ‖(A - Q) * (B - P) - (B - Q) * (A - P)‖ := by rw [hid]
          _ ≤ ‖(A - Q) * (B - P)‖ + ‖(B - Q) * (A - P)‖ := norm_sub_le _ _
          _ = ‖A - Q‖ * ‖B - P‖ + ‖B - Q‖ * ‖A - P‖ := by rw [norm_mul, norm_mul]
      have hdist_eq : ∀ x y : Plane, ‖planeToComplex x - planeToComplex y‖ = dist x y :=
        fun x y ↦ by rw [← dist_eq_norm, planeToComplex_dist]
      change ‖planeToComplex a - planeToComplex b‖ * ‖planeToComplex q - planeToComplex p‖ ≤
        ‖planeToComplex a - planeToComplex q‖ * ‖planeToComplex b - planeToComplex p‖ +
        ‖planeToComplex b - planeToComplex q‖ * ‖planeToComplex a - planeToComplex p‖ at hnorm
      simp only [hdist_eq] at hnorm
      rw [dist_comm q p, dist_comm b p, dist_comm a p] at hnorm
      nlinarith [dist_nonneg (x := a) (y := q), dist_nonneg (x := b) (y := q)]
    have hcos : Real.cos (∠ a q b) ≤ -(1 / 2 : ℝ) :=
      cos_le_neg_half_of_two_pi_div_three_le hang (EuclideanGeometry.angle_le_pi a q b)
    have hlaw :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        a q b
    have hsum_sq : (3 / 4 : ℝ) * (dist a q + dist b q) ^ 2 ≤ dist a b ^ 2 := by
      have h1 : 2 * dist a q * dist b q * Real.cos (∠ a q b) ≤ -(dist a q * dist b q) := by
        have hnn : 0 ≤ dist a q * dist b q := mul_nonneg dist_nonneg dist_nonneg
        nlinarith
      nlinarith [sq_nonneg (dist a q - dist b q), hlaw]
    have hsum_le : dist a q + dist b q ≤ (2 / Real.sqrt 3) * dist a b := by
      have hsq' : (dist a q + dist b q) ^ 2 ≤ ((2 / Real.sqrt 3) * dist a b) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        linarith
      have hnn1 : 0 ≤ dist a q + dist b q := add_nonneg dist_nonneg dist_nonneg
      have hnn2 : 0 ≤ (2 / Real.sqrt 3) * dist a b := by positivity
      nlinarith
    have hab_pos : 0 < dist a b := dist_pos.mpr hab
    have hmul : dist a b * dist p q ≤ dist a b * ((2 / Real.sqrt 3) * R) := by
      calc dist a b * dist p q
          ≤ R * (dist a q + dist b q) := hptolemy
        _ ≤ R * ((2 / Real.sqrt 3) * dist a b) := mul_le_mul_of_nonneg_left hsum_le hR_nonneg
        _ = dist a b * ((2 / Real.sqrt 3) * R) := by ring
    exact le_of_mul_le_mul_left hmul hab_pos

/-- **Lemma 2 (`\label{diameter-lemma}`, `main.tex:271-274`)**: If `dist p a = dist p b` and
`∠ a q b ≥ 2π / 3`, then `dist p q ≤ (2 / √3) * dist p a`. (The bound holds for all quadruples
`a, p, b, q : Plane` without requiring them to form a convex quadrilateral.) -/
theorem convex_quad_diag_le {a p b q : Plane}
    (heq : dist p a = dist p b) (hang : 2 * Real.pi / 3 ≤ ∠ a q b) :
    dist p q ≤ (2 / Real.sqrt 3) * dist p a :=
  dist_le_two_div_sqrt_three_of_angle_ge le_rfl heq.ge hang

/-! ### Theorem 6: Common intersection of `2 / √3`-enlarged pairwise intersecting disks -/

private lemma im_conj_mul_ne_zero_of_allAnglesLt {U V W : ℂ}
    (hAng : EuclideanGeometry.AllAnglesLtTwoPiDivThree U V W) :
    (starRingEnd ℂ (V - U) * (W - U)).im ≠ 0 := by
  intro him
  rcases hAng with ⟨hUV, hVW, hUW, hU, hV, hW⟩
  let z : ℂ := V - U
  let w : ℂ := W - U
  have hz : z ≠ 0 := sub_ne_zero.mpr hUV.symm
  have hw : w ≠ 0 := sub_ne_zero.mpr hUW.symm
  have hzw : w ≠ z := by
    intro h
    have : W = V := by
      have := congrArg (· + U) h
      simpa [z, w] using this
    exact hVW this.symm
  have hnorm_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  let t : ℝ := (starRingEnd ℂ z * w).re / Complex.normSq z
  have hw_eq : w = (t : ℂ) * z := by
    have hmul : starRingEnd ℂ z * w = ((starRingEnd ℂ z * w).re : ℂ) :=
      Complex.ext rfl (by simpa [z, w] using him)
    have hleft : z * (starRingEnd ℂ z * w) = (Complex.normSq z : ℂ) * w := by
      calc z * (starRingEnd ℂ z * w)
          = (z * starRingEnd ℂ z) * w := by ring
        _ = (Complex.normSq z : ℂ) * w := by rw [Complex.mul_conj]
    have hright : z * (starRingEnd ℂ z * w) =
        (Complex.normSq z : ℂ) * ((t : ℂ) * z) := by
      rw [hmul]
      dsimp [t]
      push_cast
      have hne : (Complex.normSq z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      field_simp [hne]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne') (hleft.symm.trans hright)
  have hpi_gt : 2 * Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  have hangle_neg_smul : ∀ (a b : ℝ) (v : ℂ), v ≠ 0 → a < 0 → 0 < b →
      InnerProductGeometry.angle (a • v) (b • v) = Real.pi := fun a b v hv ha hb ↦ by
    have hneg : a • v = -((-a) • v) := by rw [neg_smul, neg_neg]
    rw [hneg, InnerProductGeometry.angle_neg_left,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hb,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (neg_pos.mpr ha),
      InnerProductGeometry.angle_self hv, sub_zero]
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hEq : ∠ V U W = Real.pi := by
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
      change InnerProductGeometry.angle z w = Real.pi
      have hw' : w = t • z := by simpa [Complex.real_smul] using hw_eq
      rw [hw', InnerProductGeometry.angle_comm]
      have h1 : z = (1 : ℝ) • z := (one_smul ℝ z).symm
      conv_lhs => rhs; rw [h1]
      exact hangle_neg_smul t 1 z hz ht zero_lt_one
    linarith
  · exact hw (by simpa [ht] using hw_eq)
  · rcases lt_trichotomy t 1 with ht1 | ht1 | ht1
    · have hEq : ∠ U W V = Real.pi := by
        rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
        have h1 : U - W = (-t) • z := by
          have : w = t • z := by simpa [Complex.real_smul] using hw_eq
          have hUW' : U - W = -w := by dsimp [w]; abel
          rw [hUW', this, neg_smul]
        have h2 : V - W = (1 - t) • z := by
          have : w = t • z := by simpa [Complex.real_smul] using hw_eq
          have hVW' : V - W = z - w := by dsimp [z, w]; abel
          rw [hVW', this, sub_smul, one_smul]
        rw [h1, h2]
        exact hangle_neg_smul (-t) (1 - t) z hz (by linarith) (by linarith)
      linarith
    · exact hzw (by simpa [ht1] using hw_eq)
    · have hEq : ∠ U V W = Real.pi := by
        rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
        have h1 : U - V = (-1 : ℝ) • z := by
          dsimp [z]
          simp
        have h2 : W - V = (t - 1) • z := by
          have : w = t • z := by simpa [Complex.real_smul] using hw_eq
          have hWV' : W - V = w - z := by dsimp [z, w]; abel
          rw [hWV', this, sub_smul, one_smul]
        rw [h1, h2]
        exact hangle_neg_smul (-1) (t - 1) z hz (by norm_num) (by linarith)
      linarith

/-- Any three pairwise intersecting closed disks in `Plane` have a common point once their radii
are scaled by `2 / √3`. -/
theorem stretched_disks_three_inter {c₁ c₂ c₃ : Plane} {r₁ r₂ r₃ : ℝ}
    (h12 : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty)
    (h23 : (Metric.closedBall c₂ r₂ ∩ Metric.closedBall c₃ r₃).Nonempty)
    (h31 : (Metric.closedBall c₃ r₃ ∩ Metric.closedBall c₁ r₁).Nonempty) :
    (Metric.closedBall c₁ ((2 / Real.sqrt 3) * r₁) ∩
      Metric.closedBall c₂ ((2 / Real.sqrt 3) * r₂) ∩
      Metric.closedBall c₃ ((2 / Real.sqrt 3) * r₃)).Nonempty := by
  obtain ⟨u, hu1, hu2⟩ := h12
  obtain ⟨v, hv2, hv3⟩ := h23
  obtain ⟨w, hw3, hw1⟩ := h31
  have hr1 : 0 ≤ r₁ := le_trans dist_nonneg (Metric.mem_closedBall.mp hu1)
  have hr2 : 0 ≤ r₂ := le_trans dist_nonneg (Metric.mem_closedBall.mp hu2)
  have hr3 : 0 ≤ r₃ := le_trans dist_nonneg (Metric.mem_closedBall.mp hv3)
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hfac : (1 : ℝ) ≤ 2 / Real.sqrt 3 := by
    rw [one_le_div hsqrt3_pos]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsub : ∀ {c : Plane} {r : ℝ}, 0 ≤ r →
      Metric.closedBall c r ⊆ Metric.closedBall c ((2 / Real.sqrt 3) * r) := fun hr ↦
    Metric.closedBall_subset_closedBall (le_mul_of_one_le_left hr hfac)
  by_cases htri : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂ ∩
      Metric.closedBall c₃ r₃).Nonempty
  · obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := htri
    exact ⟨p, ⟨hsub hr1 hp1, hsub hr2 hp2⟩, hsub hr3 hp3⟩
  · have huv : u ≠ v := fun h ↦ htri ⟨u, ⟨hu1, hu2⟩, h ▸ hv3⟩
    have hvw : v ≠ w := fun h ↦ htri ⟨v, ⟨h ▸ hw1, hv2⟩, hv3⟩
    have huw : u ≠ w := fun h ↦ htri ⟨u, ⟨hu1, hu2⟩, h ▸ hw3⟩
    by_cases hU : 2 * Real.pi / 3 ≤ ∠ v u w
    · refine ⟨u, ⟨hsub hr1 hu1, hsub hr2 hu2⟩, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_comm]
      exact dist_le_two_div_sqrt_three_of_angle_ge
        (by rw [dist_comm]; exact Metric.mem_closedBall.mp hv3)
        (by rw [dist_comm]; exact Metric.mem_closedBall.mp hw3) hU
    · by_cases hV : 2 * Real.pi / 3 ≤ ∠ u v w
      · refine ⟨v, ⟨Metric.mem_closedBall.mpr ?_, hsub hr2 hv2⟩, hsub hr3 hv3⟩
        rw [dist_comm]
        exact dist_le_two_div_sqrt_three_of_angle_ge
          (by rw [dist_comm]; exact Metric.mem_closedBall.mp hu1)
          (by rw [dist_comm]; exact Metric.mem_closedBall.mp hw1) hV
      · by_cases hW : 2 * Real.pi / 3 ≤ ∠ u w v
        · refine ⟨w, ⟨hsub hr1 hw1, Metric.mem_closedBall.mpr ?_⟩, hsub hr3 hw3⟩
          rw [dist_comm]
          exact dist_le_two_div_sqrt_three_of_angle_ge
            (by rw [dist_comm]; exact Metric.mem_closedBall.mp hu2)
            (by rw [dist_comm]; exact Metric.mem_closedBall.mp hv2) hW
        · push Not at hU hV hW
          let U := planeToComplex u
          let V := planeToComplex v
          let W := planeToComplex w
          have hAngC : EuclideanGeometry.AllAnglesLtTwoPiDivThree U V W := by
            refine ⟨planeToComplex.injective.ne huv, planeToComplex.injective.ne hvw,
              planeToComplex.injective.ne huw, ?_, ?_, ?_⟩
            · simpa [U, V, W, planeToComplex_angle] using hU
            · simpa [U, V, W, planeToComplex_angle] using hV
            · simpa [U, V, W, planeToComplex_angle] using hW
          have him_ne := im_conj_mul_ne_zero_of_allAnglesLt hAngC
          have hF : ∃ F : ℂ, EuclideanGeometry.IsStrictFermatPoint U V W F := by
            rcases lt_or_gt_of_ne him_ne with hneg | hpos
            · have hpos' : 0 < (starRingEnd ℂ (W - U) * (V - U)).im := by
                have hconj : starRingEnd ℂ (starRingEnd ℂ (V - U) * (W - U)) =
                    starRingEnd ℂ (W - U) * (V - U) := by
                  simp [mul_comm]
                have him' : (starRingEnd ℂ (W - U) * (V - U)).im =
                    -(starRingEnd ℂ (V - U) * (W - U)).im := by
                  rw [← hconj, Complex.conj_im]
                linarith
              have hAngC' : EuclideanGeometry.AllAnglesLtTwoPiDivThree U W V := by
                rcases hAngC with ⟨a1, a2, a3, a4, a5, a6⟩
                refine ⟨a3, a2.symm, a1, ?_, ?_, ?_⟩
                · rwa [EuclideanGeometry.angle_comm]
                · exact a6
                · exact a5
              exact ⟨EuclideanGeometry.torricelliFermatPoint U W V,
                (EuclideanGeometry.isStrictFermatPoint_torricelliFermatPoint
                  hpos' hAngC').swap_right⟩
            · exact ⟨EuclideanGeometry.torricelliFermatPoint U V W,
                EuclideanGeometry.isStrictFermatPoint_torricelliFermatPoint hpos hAngC⟩
          obtain ⟨F, _, _, _, hUFV, hVFW, hWFU⟩ := hF
          let f : Plane := planeToComplex.symm F
          have hff : planeToComplex f = F := planeToComplex.apply_symm_apply F
          have hufv : ∠ u f v = 2 * Real.pi / 3 := by
            rw [← planeToComplex_angle u f v, hff]
            exact hUFV
          have hvfw : ∠ v f w = 2 * Real.pi / 3 := by
            rw [← planeToComplex_angle v f w, hff]
            exact hVFW
          have hwfu : ∠ w f u = 2 * Real.pi / 3 := by
            rw [← planeToComplex_angle w f u, hff]
            exact hWFU
          refine ⟨f, ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩,
            Metric.mem_closedBall.mpr ?_⟩
          · rw [dist_comm]
            exact dist_le_two_div_sqrt_three_of_angle_ge
              (by rw [dist_comm]; exact Metric.mem_closedBall.mp hw1)
              (by rw [dist_comm]; exact Metric.mem_closedBall.mp hu1) hwfu.ge
          · rw [dist_comm]
            exact dist_le_two_div_sqrt_three_of_angle_ge
              (by rw [dist_comm]; exact Metric.mem_closedBall.mp hu2)
              (by rw [dist_comm]; exact Metric.mem_closedBall.mp hv2) hufv.ge
          · rw [dist_comm]
            exact dist_le_two_div_sqrt_three_of_angle_ge
              (by rw [dist_comm]; exact Metric.mem_closedBall.mp hv3)
              (by rw [dist_comm]; exact Metric.mem_closedBall.mp hw3) hvfw.ge

/-- **Theorem 6 (`\label{stretch-lemma}`, `main.tex:287-290`), existence part**: Let `D` be any
(finite or infinite) family of pairwise intersecting closed disks in `Plane`. Increasing every
radius by factor `2 / √3` while preserving centers produces a family of disks with a common
intersection. -/
theorem stretched_disks_nonempty_inter {ι : Type*} (center : ι → Plane) (radius : ι → ℝ)
    (hpair : ∀ i j : ι, (Metric.closedBall (center i) (radius i) ∩
      Metric.closedBall (center j) (radius j)).Nonempty) :
    (⋂ i : ι, Metric.closedBall (center i) ((2 / Real.sqrt 3) * radius i)).Nonempty :=
  helly_plane_compact
    (fun _ ↦ convex_closedBall _ _)
    (fun _ ↦ isCompact_closedBall _ _)
    (fun i j k ↦ stretched_disks_three_inter (hpair i j) (hpair j k) (hpair k i))

/-- **Theorem 6 (`\label{stretch-lemma}`, `main.tex:287-290`), tightness part**: The stretching
factor `2 / √3` is tight: for every `α < 2 / √3`, there exist three pairwise intersecting unit
closed disks whose `α`-scaled concentric disks have empty common intersection. -/
theorem stretched_disks_factor_tight {α : ℝ} (hα : α < 2 / Real.sqrt 3) :
    ∃ (center : Fin 3 → Plane) (radius : Fin 3 → ℝ),
      (∀ i j : Fin 3, (Metric.closedBall (center i) (radius i) ∩
        Metric.closedBall (center j) (radius j)).Nonempty) ∧
      (⋂ i : Fin 3, Metric.closedBall (center i) (α * radius i)) = ∅ := by
  let s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  let c : Fin 3 → Plane := fun
    | 0 => mkPt 0 (2 / s)
    | 1 => mkPt (-1) (-(1 / s))
    | 2 => mkPt 1 (-(1 / s))
  refine ⟨c, fun _ ↦ 1, ?_, ?_⟩
  · intro i j
    have hdist_le : dist (c i) (c j) ≤ 2 := by
      have hsq : dist (c i) (c j) ^ 2 ≤ 4 := by
        have hne : s ≠ 0 := hs_pos.ne'
        have h3 : (2 / s + s⁻¹) ^ 2 = 3 := by
          field_simp [hne]
          nlinarith [hs_sq]
        have h4 : (-s⁻¹ - 2 / s) ^ 2 = 3 := by
          field_simp [hne]
          nlinarith [hs_sq]
        fin_cases i <;> fin_cases j <;>
          simp only [c, dist_sq_eq, mkPt_zero, mkPt_one] <;>
          norm_num [h3, h4]
      nlinarith [dist_nonneg (x := c i) (y := c j)]
    refine ⟨midpoint ℝ (c i) (c j), Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · have h1 : dist (midpoint ℝ (c i) (c j)) (c i) = dist (c i) (c j) / 2 := by
        rw [dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv]
        have hsub : (2 : ℝ)⁻¹ • (c i + c j) - c i = (1 / 2 : ℝ) • (c j - c i) := by module
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]
        ring
      linarith
    · have h2 : dist (midpoint ℝ (c i) (c j)) (c j) = dist (c i) (c j) / 2 := by
        rw [dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv]
        have hsub : (2 : ℝ)⁻¹ • (c i + c j) - c j = (1 / 2 : ℝ) • (c i - c j) := by module
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
        ring
      linarith
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_iInter] at hx
    have h0 : dist x (c 0) ≤ α := by simpa using Metric.mem_closedBall.mp (hx 0)
    have h1 : dist x (c 1) ≤ α := by simpa using Metric.mem_closedBall.mp (hx 1)
    have h2 : dist x (c 2) ≤ α := by simpa using Metric.mem_closedBall.mp (hx 2)
    have hα_nonneg : 0 ≤ α := le_trans dist_nonneg h0
    have hsum : dist x (c 0) ^ 2 + dist x (c 1) ^ 2 + dist x (c 2) ^ 2 =
        3 * (x 0 ^ 2 + x 1 ^ 2) + 4 := by
      simp only [c, dist_sq_eq, mkPt_zero, mkPt_one]
      have hne : s ≠ 0 := hs_pos.ne'
      field_simp [hne]
      nlinarith [hs_sq]
    have hsum_le : dist x (c 0) ^ 2 + dist x (c 1) ^ 2 + dist x (c 2) ^ 2 ≤ 3 * α ^ 2 := by
      have s0 : dist x (c 0) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ dist_nonneg h0 2
      have s1 : dist x (c 1) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
      have s2 : dist x (c 2) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
      linarith
    have hα_sq : 3 * α ^ 2 < 4 := by
      have hmul : α * s < 2 := (lt_div_iff₀ hs_pos).mp hα
      nlinarith [hs_sq, mul_nonneg hα_nonneg hs_pos.le]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-! ### Star-charging framework and Theorem 7 (`√(3 / 7)` for 2-local maximum matchings) -/

/-- Star-charging lemma (`main.tex:196-212, 318-321`): if there exists a center `c : Plane` and
a factor `α > 0` such that `dist c p.1 + dist c (M.val p).1 ≤ α * dist p.1 (M.val p).1` for every
`p : P`, then `α⁻¹ * w(M*) ≤ w(M)` for every perfect matching `M*` on `P`. -/
theorem approx_of_common_center_bound {P : Finset Plane} {M Mstar : TauCeti.PerfectMatching P}
    {c : Plane} {α : ℝ} (hα : 0 < α)
    (hc : ∀ p : P, dist c p.1 + dist c (M.val p).1 ≤ α * dist p.1 (M.val p).1) :
    α⁻¹ * euclideanMatchingWeight Mstar ≤ euclideanMatchingWeight M := by
  have hstar_le : ∑ p : P, dist p.1 (Mstar.val p).1 ≤ 2 * ∑ p : P, dist c p.1 := by
    have htri : ∑ p : P, dist p.1 (Mstar.val p).1 ≤
        ∑ p : P, (dist c p.1 + dist c (Mstar.val p).1) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [dist_comm c p.1]
      exact dist_triangle p.1 c (Mstar.val p).1
    have hperm : ∑ p : P, dist c (Mstar.val p).1 = ∑ p : P, dist c p.1 :=
      Fintype.sum_equiv Mstar.val _ _ fun _ ↦ rfl
    rw [Finset.sum_add_distrib, hperm] at htri
    linarith
  have hM_ge : 2 * ∑ p : P, dist c p.1 ≤ α * ∑ p : P, dist p.1 (M.val p).1 := by
    have hsum : ∑ p : P, (dist c p.1 + dist c (M.val p).1) ≤
        ∑ p : P, α * dist p.1 (M.val p).1 :=
      Finset.sum_le_sum fun p _ ↦ hc p
    have hperm : ∑ p : P, dist c (M.val p).1 = ∑ p : P, dist c p.1 :=
      Fintype.sum_equiv M.val _ _ fun _ ↦ rfl
    rw [Finset.sum_add_distrib, hperm, ← Finset.mul_sum] at hsum
    linarith
  have hcomb : euclideanMatchingWeight Mstar ≤ α * euclideanMatchingWeight M := by
    rw [euclideanMatchingWeight_eq, euclideanMatchingWeight_eq,
      matchingWeight_eq, matchingWeight_eq]
    simp only [euclideanWeight_eq]
    nlinarith
  calc α⁻¹ * euclideanMatchingWeight Mstar
      ≤ α⁻¹ * (α * euclideanMatchingWeight M) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hα.le)
    _ = euclideanMatchingWeight M := by field_simp [hα.ne']

/-- For any two edges `a₁b₁` and `a₂b₂` forming a maximum-length matching on `{a₁, b₁, a₂, b₂}`,
their closed diametral disks intersect (`main.tex:317`). -/
theorem two_edges_diametralDisks_inter {a₁ b₁ a₂ b₂ : Plane}
    (hmax : dist a₁ a₂ + dist b₁ b₂ ≤ dist a₁ b₁ + dist a₂ b₂) :
    (diametralDisk a₁ b₁ ∩ diametralDisk a₂ b₂).Nonempty := by
  let m₁ := midpoint ℝ a₁ b₁
  let m₂ := midpoint ℝ a₂ b₂
  let r₁ := dist a₁ b₁ / 2
  let r₂ := dist a₂ b₂ / 2
  have hdist_m : dist m₁ m₂ ≤ r₁ + r₂ := by
    have hvec : (2 : ℝ) • (m₁ - m₂) = (a₁ - a₂) + (b₁ - b₂) := by
      dsimp [m₁, m₂]
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
      module
    have hnorm : 2 * dist m₁ m₂ ≤ dist a₁ a₂ + dist b₁ b₂ := by
      calc 2 * dist m₁ m₂
          = ‖(2 : ℝ) • (m₁ - m₂)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm]
        _ = ‖(a₁ - a₂) + (b₁ - b₂)‖ := by rw [hvec]
        _ ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ := norm_add_le _ _
        _ = dist a₁ a₂ + dist b₁ b₂ := by rw [dist_eq_norm, dist_eq_norm]
    dsimp [r₁, r₂]
    linarith
  have hr1 : 0 ≤ r₁ := by dsimp [r₁]; positivity
  have hr2 : 0 ≤ r₂ := by dsimp [r₂]; positivity
  rw [diametralDisk_eq, diametralDisk_eq]
  by_cases hsum : r₁ + r₂ = 0
  · have h0 : dist m₁ m₂ = 0 := le_antisymm (by linarith) dist_nonneg
    have hm : m₁ = m₂ := dist_eq_zero.mp h0
    refine ⟨m₁, Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · simpa [m₁, r₁] using hr1
    · simpa [m₂, r₂, ← hm] using hr2
  · have hpos : 0 < r₁ + r₂ := lt_of_le_of_ne (add_nonneg hr1 hr2) (Ne.symm hsum)
    let x : Plane := (r₂ / (r₁ + r₂)) • m₁ + (r₁ / (r₁ + r₂)) • m₂
    refine ⟨x, Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · have h1 : x - m₁ = (r₁ / (r₁ + r₂)) • (m₂ - m₁) := by
        dsimp [x]
        have hcoef : r₂ / (r₁ + r₂) - 1 = -(r₁ / (r₁ + r₂)) := by
          field_simp [hpos.ne']; ring
        have hrew : (r₂ / (r₁ + r₂)) • m₁ + (r₁ / (r₁ + r₂)) • m₂ - m₁ =
            (r₂ / (r₁ + r₂) - 1) • m₁ + (r₁ / (r₁ + r₂)) • m₂ := by module
        rw [hrew, hcoef]
        module
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
        dist_comm]
      calc r₁ / (r₁ + r₂) * dist m₁ m₂
          ≤ r₁ / (r₁ + r₂) * (r₁ + r₂) := mul_le_mul_of_nonneg_left hdist_m (by positivity)
        _ = r₁ := div_mul_cancel₀ r₁ hpos.ne'
    · have h2 : x - m₂ = (r₂ / (r₁ + r₂)) • (m₁ - m₂) := by
        dsimp [x]
        have hcoef : r₁ / (r₁ + r₂) - 1 = -(r₂ / (r₁ + r₂)) := by
          field_simp [hpos.ne']; ring
        have hrew : (r₂ / (r₁ + r₂)) • m₁ + (r₁ / (r₁ + r₂)) • m₂ - m₂ =
            (r₂ / (r₁ + r₂)) • m₁ + (r₁ / (r₁ + r₂) - 1) • m₂ := by module
        rw [hrew, hcoef]
        module
      rw [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      calc r₂ / (r₁ + r₂) * dist m₁ m₂
          ≤ r₂ / (r₁ + r₂) * (r₁ + r₂) := mul_le_mul_of_nonneg_left hdist_m (by positivity)
        _ = r₂ := div_mul_cancel₀ r₂ hpos.ne'

/-- Helper: in any `2`-local maximum Euclidean matching `M`, any two edges of `M` have
intersecting diametral disks. -/
theorem two_local_diametralDisks_inter {P : Finset Plane} {M : TauCeti.PerfectMatching P}
    (hM : IsKLocalMaxMatching (euclideanWeight P) 2 M) (u v : P) :
    (diametralDisk u.1 (M.val u).1 ∩ diametralDisk v.1 (M.val v).1).Nonempty := by
  classical
  by_cases h1 : v = u
  · rw [h1]
    exact ⟨u.1, left_mem_diametralDisk _ _, left_mem_diametralDisk _ _⟩
  · by_cases h2 : v = M.val u
    · rw [h2, M.apply_apply]
      exact ⟨u.1, left_mem_diametralDisk _ _, right_mem_diametralDisk _ _⟩
    · have hMu_ne_u : M.val u ≠ u := M.apply_ne u
      have hMv_ne_v : M.val v ≠ v := M.apply_ne v
      have hMv_ne_u : M.val v ≠ u := fun h ↦ h2 (by simpa [M.apply_apply] using congrArg M.val h)
      have hMv_ne_Mu : M.val v ≠ M.val u := fun h ↦ h1 (M.val.injective h)
      let f : Fin 4 → P := fun
        | 0 => u
        | 1 => M.val u
        | 2 => v
        | 3 => M.val v
      have hf_inj : Function.Injective f := by
        intro i j hij
        rcases eq_or_ne i j with rfl | hne
        · rfl
        · exfalso
          fin_cases i <;> fin_cases j <;> dsimp [f] at hij
          all_goals
            first
            | exact hne rfl
            | exact hMu_ne_u hij.symm
            | exact hMu_ne_u hij
            | exact h1 hij.symm
            | exact h1 hij
            | exact h2 hij.symm
            | exact h2 hij
            | exact hMv_ne_v hij.symm
            | exact hMv_ne_v hij
            | exact hMv_ne_u hij.symm
            | exact hMv_ne_u hij
            | exact hMv_ne_Mu hij.symm
            | exact hMv_ne_Mu hij
      let S : Finset P := Finset.univ.image f
      have hScard : S.card = 2 * 2 := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      have hSinv : IsMatchingInvariant M S := by
        rw [isMatchingInvariant_iff]
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        fin_cases i
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f, M.apply_apply]⟩
        · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, by simp [f, M.apply_apply]⟩
      let e : Fin 4 ≃ S :=
        Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
          ⟨fun i j h ↦ hf_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨i, rfl⟩⟩
      let swap : Fin 4 → Fin 4 := fun
        | 0 => 2
        | 1 => 3
        | 2 => 0
        | 3 => 1
      have hswap_inv : Function.Involutive swap := fun i ↦ by fin_cases i <;> rfl
      have hswap_ne : ∀ i, swap i ≠ i := fun i ↦ by fin_cases i <;> decide
      let N : TauCeti.PerfectMatching S :=
        TauCeti.PerfectMatching.ofInvolutive
          (f := fun y ↦ e (swap (e.symm y)))
          (fun y ↦ by simp [hswap_inv (e.symm y)])
          (fun y h ↦ hswap_ne (e.symm y) (e.injective (by simpa using h)))
      have hmax : matchingWeight (fun x y : S ↦ euclideanWeight P x.1 y.1) N ≤
          matchingWeight (fun x y : S ↦ euclideanWeight P x.1 y.1) (restrictMatching M S hSinv) :=
        (isGlobalMaxMatching_iff.mp (hM.local_max hSinv hScard)) N
      have h2max : ∑ y : S, dist y.1.1 (N.val y).1.1 ≤
          ∑ y : S, dist y.1.1 ((restrictMatching M S hSinv).val y).1.1 := by
        have h1' := two_mul_matchingWeight (fun x y : S ↦ euclideanWeight P x.1 y.1) N
        have h2' := two_mul_matchingWeight (fun x y : S ↦ euclideanWeight P x.1 y.1)
          (restrictMatching M S hSinv)
        have h1'' : 2 * matchingWeight (fun x y : S ↦ euclideanWeight P x.1 y.1) N =
            ∑ y : S, dist y.1.1 (N.val y).1.1 := by
          simpa [euclideanWeight_eq] using h1'
        have h2'' : 2 * matchingWeight (fun x y : S ↦ euclideanWeight P x.1 y.1)
            (restrictMatching M S hSinv) =
            ∑ y : S, dist y.1.1 ((restrictMatching M S hSinv).val y).1.1 := by
          simpa [euclideanWeight_eq] using h2'
        linarith
      have hNval : ∀ i : Fin 4, (N.val (e i)).1 = f (swap i) := fun i ↦ by
        have h := TauCeti.PerfectMatching.ofInvolutive_apply
          (f := fun y ↦ e (swap (e.symm y)))
          (fun y ↦ by simp [hswap_inv (e.symm y)])
          (fun y h ↦ hswap_ne (e.symm y) (e.injective (by simpa using h))) (e i)
        have h' : N.val (e i) = e (swap i) := by simpa [N] using h
        rw [h']
        rfl
      have hsumN : ∑ y : S, dist y.1.1 (N.val y).1.1 =
          2 * (dist u.1 v.1 + dist (M.val u).1 (M.val v).1) := by
        rw [← Fintype.sum_equiv e (fun i ↦ dist (f i).1 (f (swap i)).1) _ (fun i ↦ by
          rw [hNval]; rfl)]
        rw [Fin.sum_univ_four]
        dsimp [f, swap]
        rw [dist_comm v.1 u.1, dist_comm (M.val v).1 (M.val u).1]
        ring
      have hsumM : ∑ y : S, dist y.1.1 ((restrictMatching M S hSinv).val y).1.1 =
          2 * (dist u.1 (M.val u).1 + dist v.1 (M.val v).1) := by
        rw [← Fintype.sum_equiv e (fun i ↦ dist (f i).1 (M.val (f i)).1) _ (fun i ↦ by
          rw [restrictMatching_val]; rfl)]
        rw [Fin.sum_univ_four]
        dsimp [f]
        rw [M.apply_apply u, M.apply_apply v, dist_comm (M.val u).1 u.1, dist_comm (M.val v).1 v.1]
        ring
      have hineq : dist u.1 v.1 + dist (M.val u).1 (M.val v).1 ≤
          dist u.1 (M.val u).1 + dist v.1 (M.val v).1 := by linarith
      exact two_edges_diametralDisks_inter hineq

/-- **Theorem 7 (`\label{local2Euclidean-thr}`, `main.tex:311-314`)**: Every 2-local Euclidean
maximum matching is a `√(3 / 7)`-approximation of any global Euclidean maximum matching (in fact,
of any perfect matching on the same point set). -/
theorem two_local_max_approx_euclidean {P : Finset Plane} {M Mstar : TauCeti.PerfectMatching P}
    (hM : IsKLocalMaxMatching (euclideanWeight P) 2 M) :
    Real.sqrt (3 / 7) * euclideanMatchingWeight Mstar ≤ euclideanMatchingWeight M := by
  have hpair : ∀ p q : P,
      (Metric.closedBall (midpoint ℝ p.1 (M.val p).1) (dist p.1 (M.val p).1 / 2) ∩
       Metric.closedBall (midpoint ℝ q.1 (M.val q).1) (dist q.1 (M.val q).1 / 2)).Nonempty :=
    fun p q ↦ by simpa [diametralDisk_eq] using two_local_diametralDisks_inter hM p q
  obtain ⟨c, hc⟩ := stretched_disks_nonempty_inter
    (fun p : P ↦ midpoint ℝ p.1 (M.val p).1)
    (fun p : P ↦ dist p.1 (M.val p).1 / 2) hpair
  have hbound : ∀ p : P,
      dist c p.1 + dist c (M.val p).1 ≤ Real.sqrt (7 / 3) * dist p.1 (M.val p).1 := by
    intro p
    have hcp : dist c (midpoint ℝ p.1 (M.val p).1) ≤
        (2 / Real.sqrt 3) * (dist p.1 (M.val p).1 / 2) :=
      Metric.mem_closedBall.mp (Set.mem_iInter.mp hc p)
    have h1 := endpoint_dist_sum_le (r := 2 / Real.sqrt 3) p.1 (M.val p).1 c
      (by linarith)
    have hsq : (2 / Real.sqrt 3) ^ 2 + 1 = 7 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rwa [hsq] at h1
  have hinv : (Real.sqrt (7 / 3))⁻¹ = Real.sqrt (3 / 7) := by
    rw [← Real.sqrt_inv, inv_div]
  have hres := approx_of_common_center_bound (Mstar := Mstar) (α := Real.sqrt (7 / 3))
    (by positivity) hbound
  rwa [hinv] at hres

/-- Lower bound `√(3 / 7) ≤ μ_2` from Theorem 7. -/
theorem muRatio_two_ge : Real.sqrt (3 / 7) ≤ muRatio 2 :=
  le_muRatio_of_forall (by omega) fun _ _ _ hM _ ↦ two_local_max_approx_euclidean hM

end Papers.arxiv_2405_20424
