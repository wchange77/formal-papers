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

public import Papers.arxiv_1205_1171.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Non-Crossing and `2n - 4` Event-Buffer Capacity Bound

Proves that the `xz`-plane projections of distinct strict 3D lower-hull triangular faces have
pairwise disjoint open interiors, and deduces by elementary interior-angle summation that any
3D lower convex hull on `n` points with distinct `x`-coordinates has at most `2 * n - 4` (hence
at most `2 * n`) triangular faces / kinetic events. This formally justifies the `2 * n` event-list
allocation (`malloc(2*n*sizeof(cl_int))` in Figure `point_lists`, `main.tex:104–116`, and
`eventListOffset = leftGroupIndex * 2` in Figure `kernel_variables`, `main.tex:226`) of Jeffrey M.
White and Kevin A. Wortman, *"Divide-and-Conquer 3D Convex Hulls on the GPU"* (`arXiv:1205.1171`).

## Main definitions

- `openTriXZ`: open interior of the `xz`-projection of a 3D triangle `(a, b, c)`.

## Main results

- `lowerHullFace3D_xz_interior_disjoint`: distinct strict 3D lower-hull faces have pairwise
  disjoint open `xz`-triangle interiors.
- `card_lowerHullFaces3D_le`: any finite collection of strict 3D lower-hull faces of `n` points
  with distinct `x`-coordinates has cardinality at most `2 * n - 4`.
- `card_lowerHullFaces3D_le_two_mul`: corollary bounding the face/event count by `2 * n`.
-/

public section

namespace Papers.arxiv_1205_1171

/-- Projection of a 3D point `(x, y, z)` to the `xz`-plane identified with `ℂ`. -/
private def projXZC (p : Point3D) : ℂ := ⟨p 0, p 2⟩

/-- 2D cross product `u.re * v.im - u.im * v.re` in `ℂ`. -/
private def crossC (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma orientXZ_eq_crossC (a b c : Point3D) :
    orientXZ a b c = crossC (projXZC b - projXZC a) (projXZC c - projXZC a) := by
  simp only [orientXZ_eq, crossC, projXZC, Complex.sub_re, Complex.sub_im]

/-- Open interior of the `xz`-projected triangle `(a, b, c)`. -/
public def openTriXZ (a b c : Point3D) : Set Point2D :=
  { w : Point2D | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      w 0 = α * a 0 + β * b 0 + γ * c 0 ∧
      w 1 = α * a 2 + β * b 2 + γ * c 2 }

private lemma exists_vertex_not_in_other {a₁ b₁ c₁ a₂ b₂ c₂ : Point3D}
    (hab₁ : a₁ 0 < b₁ 0) (hbc₁ : b₁ 0 < c₁ 0) (hab₂ : a₂ 0 < b₂ 0) (hbc₂ : b₂ 0 < c₂ 0)
    (hne : (a₁, b₁, c₁) ≠ (a₂, b₂, c₂)) :
    (a₂ ≠ a₁ ∧ a₂ ≠ b₁ ∧ a₂ ≠ c₁) ∨ (b₂ ≠ a₁ ∧ b₂ ≠ b₁ ∧ b₂ ≠ c₁) ∨
      (c₂ ≠ a₁ ∧ c₂ ≠ b₁ ∧ c₂ ≠ c₁) := by
  by_contra hall
  push Not at hall
  rcases hall with ⟨ha2m, hb2m, hc2m⟩
  have ha2_in : a₂ = a₁ ∨ a₂ = b₁ ∨ a₂ = c₁ := by
    by_cases h1 : a₂ = a₁
    · exact Or.inl h1
    · by_cases h2 : a₂ = b₁
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (ha2m h1 h2))
  have hb2_in : b₂ = a₁ ∨ b₂ = b₁ ∨ b₂ = c₁ := by
    by_cases h1 : b₂ = a₁
    · exact Or.inl h1
    · by_cases h2 : b₂ = b₁
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hb2m h1 h2))
  have hc2_in : c₂ = a₁ ∨ c₂ = b₁ ∨ c₂ = c₁ := by
    by_cases h1 : c₂ = a₁
    · exact Or.inl h1
    · by_cases h2 : c₂ = b₁
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hc2m h1 h2))
  apply hne
  rcases ha2_in with h1 | h1 | h1 <;>
  rcases hb2_in with h2 | h2 | h2 <;>
  rcases hc2_in with h3 | h3 | h3
  · exfalso; rw [h1, h2] at hab₂; exact lt_irrefl _ hab₂
  · exfalso; rw [h1, h2] at hab₂; exact lt_irrefl _ hab₂
  · exfalso; rw [h1, h2] at hab₂; exact lt_irrefl _ hab₂
  · exfalso; rw [h2, h3] at hbc₂; linarith
  · exfalso; rw [h2, h3] at hbc₂; exact lt_irrefl _ hbc₂
  · rw [h1, h2, h3]
  · exfalso; rw [h2, h3] at hbc₂; linarith
  · exfalso; rw [h2, h3] at hbc₂; linarith
  · exfalso; rw [h2, h3] at hbc₂; exact lt_irrefl _ hbc₂
  · exfalso; rw [h1, h2] at hab₂; linarith
  · exfalso; rw [h1, h2] at hab₂; linarith
  · exfalso; rw [h1, h2] at hab₂; linarith
  · exfalso; rw [h1, h2] at hab₂; exact lt_irrefl _ hab₂
  · exfalso; rw [h1, h2] at hab₂; exact lt_irrefl _ hab₂
  · exfalso; rw [h1, h2] at hab₂; exact lt_irrefl _ hab₂
  · exfalso; rw [h2, h3] at hbc₂; linarith
  · exfalso; rw [h2, h3] at hbc₂; linarith
  · exfalso; rw [h2, h3] at hbc₂; exact lt_irrefl _ hbc₂
  · exfalso; rw [h1, h2] at hab₂; linarith
  · exfalso; rw [h1, h2] at hab₂; linarith
  · exfalso; rw [h1, h2] at hab₂; linarith
  · exfalso; rw [h1, h2] at hab₂; linarith
  · exfalso; rw [h1, h2] at hab₂; linarith
  · exfalso; rw [h1, h2] at hab₂; linarith
  · exfalso; rw [h1, h2] at hab₂; exact lt_irrefl _ hab₂
  · exfalso; rw [h1, h2] at hab₂; exact lt_irrefl _ hab₂
  · exfalso; rw [h1, h2] at hab₂; exact lt_irrefl _ hab₂

private lemma weighted_strict_gt {α β γ d va vb vc : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1)
    (ha : d ≤ va) (hb : d ≤ vb) (hc : d ≤ vc)
    (hstrict : d < va ∨ d < vb ∨ d < vc) :
    d < α * va + β * vb + γ * vc := by
  have h1 : α * d ≤ α * va := mul_le_mul_of_nonneg_left ha hα.le
  have h2 : β * d ≤ β * vb := mul_le_mul_of_nonneg_left hb hβ.le
  have h3 : γ * d ≤ γ * vc := mul_le_mul_of_nonneg_left hc hγ.le
  have hbase : α * d + β * d + γ * d = d := by
    calc α * d + β * d + γ * d = (α + β + γ) * d := by ring
      _ = d := by rw [hsum, one_mul]
  rcases hstrict with hs | hs | hs
  · have h1s : α * d < α * va := mul_lt_mul_of_pos_left hs hα; linarith
  · have h2s : β * d < β * vb := mul_lt_mul_of_pos_left hs hβ; linarith
  · have h3s : γ * d < γ * vc := mul_lt_mul_of_pos_left hs hγ; linarith

/-- Planar non-crossing theorem for 3D lower-hull faces: any two distinct strict 3D lower-hull
faces of `S` have disjoint open interiors when projected onto the `xz`-plane. -/
public theorem lowerHullFace3D_xz_interior_disjoint {S : Set Point3D}
    {a₁ b₁ c₁ a₂ b₂ c₂ : Point3D}
    (h₁ : IsLowerHullFace3D S a₁ b₁ c₁) (h₂ : IsLowerHullFace3D S a₂ b₂ c₂)
    (hne : (a₁, b₁, c₁) ≠ (a₂, b₂, c₂)) :
    Disjoint (openTriXZ a₁ b₁ c₁) (openTriXZ a₂ b₂ c₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  rw [isLowerHullFace3D_iff] at h₁ h₂
  rcases h₁ with ⟨ha₁, hb₁, hc₁, hab₁, hbc₁, _, m₁, t₁, d₁, hpa₁, hpb₁, hpc₁, hstr₁⟩
  rcases h₂ with ⟨ha₂, hb₂, hc₂, hab₂, hbc₂, _, m₂, t₂, d₂, hpa₂, hpb₂, hpc₂, hstr₂⟩
  rcases hw₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hwx₁, hwz₁⟩
  rcases hw₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hwx₂, hwz₂⟩
  have hDiff21 := exists_vertex_not_in_other hab₁ hbc₁ hab₂ hbc₂ hne
  have hDiff12 := exists_vertex_not_in_other hab₂ hbc₂ hab₁ hbc₁ hne.symm
  have hge1 : ∀ q ∈ S, d₁ ≤ q 1 + t₁ * q 2 - m₁ * q 0 := by
    intro q hq
    by_cases h1 : q = a₁
    · subst h1; linarith
    · by_cases h2 : q = b₁
      · subst h2; linarith
      · by_cases h3 : q = c₁
        · subst h3; linarith
        · exact (hstr₁ q hq h1 h2 h3).le
  have hge2 : ∀ q ∈ S, d₂ ≤ q 1 + t₂ * q 2 - m₂ * q 0 := by
    intro q hq
    by_cases h1 : q = a₂
    · subst h1; linarith
    · by_cases h2 : q = b₂
      · subst h2; linarith
      · by_cases h3 : q = c₂
        · subst h3; linarith
        · exact (hstr₂ q hq h1 h2 h3).le
  let y₁ := α₁ * a₁ 1 + β₁ * b₁ 1 + γ₁ * c₁ 1
  let y₂ := α₂ * a₂ 1 + β₂ * b₂ 1 + γ₂ * c₂ 1
  have hy1_lt_y2 : y₁ < y₂ := by
    have h1eq : y₁ + t₁ * w 1 - m₁ * w 0 = d₁ := by
      have hid : y₁ + t₁ * w 1 - m₁ * w 0 =
          α₁ * (a₁ 1 + t₁ * a₁ 2 - m₁ * a₁ 0) +
          β₁ * (b₁ 1 + t₁ * b₁ 2 - m₁ * b₁ 0) +
          γ₁ * (c₁ 1 + t₁ * c₁ 2 - m₁ * c₁ 0) := by
        simp only [y₁, hwx₁, hwz₁]; ring
      rw [hid, hpa₁, hpb₁, hpc₁]
      calc α₁ * d₁ + β₁ * d₁ + γ₁ * d₁ = (α₁ + β₁ + γ₁) * d₁ := by ring
        _ = d₁ := by rw [hsum₁, one_mul]
    have h2gt : d₁ < y₂ + t₁ * w 1 - m₁ * w 0 := by
      have hid : y₂ + t₁ * w 1 - m₁ * w 0 =
          α₂ * (a₂ 1 + t₁ * a₂ 2 - m₁ * a₂ 0) +
          β₂ * (b₂ 1 + t₁ * b₂ 2 - m₁ * b₂ 0) +
          γ₂ * (c₂ 1 + t₁ * c₂ 2 - m₁ * c₂ 0) := by
        simp only [y₂, hwx₂, hwz₂]; ring
      rw [hid]
      refine weighted_strict_gt hα₂ hβ₂ hγ₂ hsum₂ (hge1 a₂ ha₂) (hge1 b₂ hb₂) (hge1 c₂ hc₂) ?_
      rcases hDiff21 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl (hstr₁ a₂ ha₂ h1 h2 h3)
      · exact Or.inr (Or.inl (hstr₁ b₂ hb₂ h1 h2 h3))
      · exact Or.inr (Or.inr (hstr₁ c₂ hc₂ h1 h2 h3))
    linarith
  have hy2_lt_y1 : y₂ < y₁ := by
    have h2eq : y₂ + t₂ * w 1 - m₂ * w 0 = d₂ := by
      have hid : y₂ + t₂ * w 1 - m₂ * w 0 =
          α₂ * (a₂ 1 + t₂ * a₂ 2 - m₂ * a₂ 0) +
          β₂ * (b₂ 1 + t₂ * b₂ 2 - m₂ * b₂ 0) +
          γ₂ * (c₂ 1 + t₂ * c₂ 2 - m₂ * c₂ 0) := by
        simp only [y₂, hwx₂, hwz₂]; ring
      rw [hid, hpa₂, hpb₂, hpc₂]
      calc α₂ * d₂ + β₂ * d₂ + γ₂ * d₂ = (α₂ + β₂ + γ₂) * d₂ := by ring
        _ = d₂ := by rw [hsum₂, one_mul]
    have h1gt : d₂ < y₁ + t₂ * w 1 - m₂ * w 0 := by
      have hid : y₁ + t₂ * w 1 - m₂ * w 0 =
          α₁ * (a₁ 1 + t₂ * a₁ 2 - m₂ * a₁ 0) +
          β₁ * (b₁ 1 + t₂ * b₁ 2 - m₂ * b₁ 0) +
          γ₁ * (c₁ 1 + t₂ * c₁ 2 - m₂ * c₁ 0) := by
        simp only [y₁, hwx₁, hwz₁]; ring
      rw [hid]
      refine weighted_strict_gt hα₁ hβ₁ hγ₁ hsum₁ (hge2 a₁ ha₁) (hge2 b₁ hb₁) (hge2 c₁ hc₁) ?_
      rcases hDiff12 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl (hstr₂ a₁ ha₁ h1 h2 h3)
      · exact Or.inr (Or.inl (hstr₂ b₁ hb₁ h1 h2 h3))
      · exact Or.inr (Or.inr (hstr₂ c₁ hc₁ h1 h2 h3))
    linarith
  linarith

/-! ### Elementary Angle-Sum Bound for Pairwise Disjoint `xz`-Triangles -/

private lemma sum_length_disjoint_Ioo_le {ι : Type*}
    (s : Finset ι) (a b : ι → ℝ) {L R : ℝ} (hLR : L ≤ R)
    (hL : ∀ i ∈ s, L ≤ a i) (hlt : ∀ i ∈ s, a i < b i) (hR : ∀ i ∈ s, b i ≤ R)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) :
    ∑ i ∈ s, (b i - a i) ≤ R - L := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s R with
  | ind k ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s b hne
      have hcard_lt : (s.erase m).card < k := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hm
      have hRm : ∀ j ∈ s.erase m, b j ≤ a m := by
        intro j hj
        have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
        have hjS : j ∈ s := (Finset.mem_erase.mp hj).2
        have hdj := hdisj j hjS m hm hjm
        by_contra hgt
        push Not at hgt
        have hbm : b j ≤ b m := hmax j hjS
        have hlt_max : max (a j) (a m) < b j := max_lt (hlt j hjS) hgt
        let x := (max (a j) (a m) + b j) / 2
        have hx1 : x ∈ Set.Ioo (a j) (b j) := by
          simp only [Set.mem_Ioo, x]
          refine ⟨?_, ?_⟩
          · have : a j ≤ max (a j) (a m) := le_max_left _ _
            linarith
          · linarith
        have hx2 : x ∈ Set.Ioo (a m) (b m) := by
          simp only [Set.mem_Ioo, x]
          refine ⟨?_, ?_⟩
          · have : a m ≤ max (a j) (a m) := le_max_right _ _
            linarith
          · linarith
        exact Set.disjoint_left.mp hdj hx1 hx2
      have hsub := ih (s.erase m).card hcard_lt (s.erase m) (hL m hm)
        (fun j hj ↦ hL j (Finset.mem_of_mem_erase hj))
        (fun j hj ↦ hlt j (Finset.mem_of_mem_erase hj))
        hRm
        (fun i hi j hj hij ↦
          hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
        rfl
      rw [← Finset.add_sum_erase s _ hm]
      have hbmR : b m ≤ R := hR m hm
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [Finset.sum_empty]
      linarith

private lemma div_im_eq_crossC (u v : ℂ) :
    (v / u).im = crossC u v / Complex.normSq u := by
  rw [Complex.div_im]
  simp only [crossC]
  ring

private lemma crossC_ne_zero_left {u v : ℂ} (h : 0 < crossC u v) : u ≠ 0 := by
  intro hu; subst hu; simp [crossC] at h

private lemma crossC_ne_zero_right {u v : ℂ} (h : 0 < crossC u v) : v ≠ 0 := by
  intro hv; subst hv; simp [crossC] at h

private lemma crossC_mul_left (w u v : ℂ) :
    crossC (w * u) (w * v) = Complex.normSq w * crossC u v := by
  simp only [crossC, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma arg_div_pos_of_crossC_pos {u v : ℂ} (h : 0 < crossC u v) :
    0 < (v / u).arg ∧ (v / u).arg < Real.pi := by
  have hu : u ≠ 0 := crossC_ne_zero_left h
  have hv : v ≠ 0 := crossC_ne_zero_right h
  have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  have him : 0 < (v / u).im := by
    rw [div_im_eq_crossC]
    exact div_pos h hns
  have hsin_pos : 0 < Real.sin (v / u).arg := by
    rw [Complex.sin_arg]
    exact div_pos him (norm_pos_iff.mpr (div_ne_zero hv hu))
  have hgt0 : 0 < (v / u).arg := by
    by_contra hle
    push Not at hle
    have hlo : -Real.pi < (v / u).arg := Complex.neg_pi_lt_arg _
    have hsin_nonpos : Real.sin (v / u).arg ≤ 0 := by
      have hneg := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(v / u).arg)
        (by linarith) (by linarith)
      rw [Real.sin_neg] at hneg
      linarith
    linarith
  refine ⟨hgt0, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩
  intro heq
  rw [heq, Real.sin_pi] at hsin_pos
  exact lt_irrefl 0 hsin_pos

private lemma cramer_2d {e₁ e₂ u : ℂ} (h : 0 < crossC e₁ e₂) :
    u = ((crossC u e₂ / crossC e₁ e₂ : ℝ) : ℂ) * e₁ +
        ((crossC e₁ u / crossC e₁ e₂ : ℝ) : ℂ) * e₂ := by
  have hne : crossC e₁ e₂ ≠ 0 := h.ne'
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
    simp only [crossC]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
    simp only [crossC]
    ring

private lemma crossC_unit_eq_sin (e : ℂ) (θ : ℝ) :
    crossC e ⟨Real.cos θ, Real.sin θ⟩ = ‖e‖ * Real.sin (θ - e.arg) := by
  have hre : e.re = ‖e‖ * Real.cos e.arg := (Complex.norm_mul_cos_arg e).symm
  have him : e.im = ‖e‖ * Real.sin e.arg := (Complex.norm_mul_sin_arg e).symm
  simp only [crossC, hre, him, Real.sin_sub]
  ring

private lemma crossC_unit_right_eq_sin (e : ℂ) (θ : ℝ) :
    crossC ⟨Real.cos θ, Real.sin θ⟩ e = ‖e‖ * Real.sin (e.arg - θ) := by
  have hre : e.re = ‖e‖ * Real.cos e.arg := (Complex.norm_mul_cos_arg e).symm
  have him : e.im = ‖e‖ * Real.sin e.arg := (Complex.norm_mul_sin_arg e).symm
  simp only [crossC, hre, him, Real.sin_sub]
  ring

private lemma ccw_triangle_angle_sum {u v w : ℂ} (h : 0 < crossC (v - u) (w - u)) :
    ((w - u) / (v - u)).arg + ((u - v) / (w - v)).arg + ((v - w) / (u - w)).arg = Real.pi := by
  have h2 : 0 < crossC (w - v) (u - v) := by
    have : crossC (w - v) (u - v) = crossC (v - u) (w - u) := by
      simp only [crossC, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have h3 : 0 < crossC (u - w) (v - w) := by
    have : crossC (u - w) (v - w) = crossC (v - u) (w - u) := by
      simp only [crossC, Complex.sub_re, Complex.sub_im]; ring
    linarith
  obtain ⟨ha1, hb1⟩ := arg_div_pos_of_crossC_pos h
  obtain ⟨ha2, hb2⟩ := arg_div_pos_of_crossC_pos h2
  obtain ⟨ha3, hb3⟩ := arg_div_pos_of_crossC_pos h3
  have hvu : v - u ≠ 0 := crossC_ne_zero_left h
  have hwu : w - u ≠ 0 := crossC_ne_zero_right h
  have hwv : w - v ≠ 0 := crossC_ne_zero_left h2
  have huv : u - v ≠ 0 := crossC_ne_zero_right h2
  have huw : u - w ≠ 0 := crossC_ne_zero_left h3
  have hvw : v - w ≠ 0 := crossC_ne_zero_right h3
  set z₁ := (w - u) / (v - u)
  set z₂ := (u - v) / (w - v)
  set z₃ := (v - w) / (u - w)
  have hz1 : z₁ ≠ 0 := div_ne_zero hwu hvu
  have hz2 : z₂ ≠ 0 := div_ne_zero huv hwv
  have hz3 : z₃ ≠ 0 := div_ne_zero hvw huw
  have hprod : z₁ * z₂ * z₃ = -1 := by
    simp only [z₁, z₂, z₃]
    field_simp [hvu, hwv, huw]
    ring
  have hcoe : ((z₁.arg + z₂.arg + z₃.arg : ℝ) : Real.Angle) = (Real.pi : Real.Angle) := by
    have h12 : ((z₁ * z₂).arg : Real.Angle) = (z₁.arg : Real.Angle) + (z₂.arg : Real.Angle) :=
      Complex.arg_mul_coe_angle hz1 hz2
    have h123 : ((z₁ * z₂ * z₃).arg : Real.Angle) =
        ((z₁ * z₂).arg : Real.Angle) + (z₃.arg : Real.Angle) :=
      Complex.arg_mul_coe_angle (mul_ne_zero hz1 hz2) hz3
    rw [Real.Angle.coe_add, Real.Angle.coe_add, ← h12, ← h123, hprod, Complex.arg_neg_one]
  have htoReal : ((z₁.arg + z₂.arg + z₃.arg : ℝ) : Real.Angle).toReal = Real.pi := by
    rw [hcoe, Real.Angle.toReal_pi]
  by_cases hle : z₁.arg + z₂.arg + z₃.arg ≤ Real.pi
  · have hself : ((z₁.arg + z₂.arg + z₃.arg : ℝ) : Real.Angle).toReal =
        z₁.arg + z₂.arg + z₃.arg :=
      Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], hle⟩
    linarith
  · push Not at hle
    have hsub : ((z₁.arg + z₂.arg + z₃.arg : ℝ) : Real.Angle).toReal =
        z₁.arg + z₂.arg + z₃.arg - 2 * Real.pi :=
      Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr ⟨hle, by linarith⟩
    linarith

private lemma arg_diff_cases {e₁ e₂ : ℂ} (h : 0 < crossC e₁ e₂) :
    e₂.arg - e₁.arg = (e₂ / e₁).arg ∨
      e₂.arg - e₁.arg = (e₂ / e₁).arg - 2 * Real.pi := by
  have he1 : e₁ ≠ 0 := crossC_ne_zero_left h
  have he2 : e₂ ≠ 0 := crossC_ne_zero_right h
  obtain ⟨hpos, hltpi⟩ := arg_div_pos_of_crossC_pos h
  have hcoe : ((e₂.arg - e₁.arg : ℝ) : Real.Angle) = (((e₂ / e₁).arg : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub]
    exact (Complex.arg_div_coe_angle he2 he1).symm
  have htoReal : ((e₂.arg - e₁.arg : ℝ) : Real.Angle).toReal = (e₂ / e₁).arg := by
    rw [hcoe, Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], hltpi.le⟩]
  have h1lo := Complex.neg_pi_lt_arg e₁
  have h1hi := Complex.arg_le_pi e₁
  have h2lo := Complex.neg_pi_lt_arg e₂
  have h2hi := Complex.arg_le_pi e₂
  by_cases h1 : e₂.arg - e₁.arg ≤ -Real.pi
  · right
    have hadd : ((e₂.arg - e₁.arg : ℝ) : Real.Angle).toReal = e₂.arg - e₁.arg + 2 * Real.pi :=
      Real.Angle.toReal_coe_eq_self_add_two_pi_iff.mpr ⟨by linarith [Real.pi_pos], h1⟩
    linarith
  · push Not at h1
    by_cases h2 : e₂.arg - e₁.arg ≤ Real.pi
    · left
      have hself : ((e₂.arg - e₁.arg : ℝ) : Real.Angle).toReal = e₂.arg - e₁.arg :=
        Real.Angle.toReal_coe_eq_self_iff.mpr ⟨h1, h2⟩
      linarith
    · push Not at h2
      have hsub : ((e₂.arg - e₁.arg : ℝ) : Real.Angle).toReal = e₂.arg - e₁.arg - 2 * Real.pi :=
        Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr ⟨h2, by linarith [Real.pi_pos]⟩
      exfalso; linarith

private structure CornerData where
  e₁ : ℂ
  e₂ : ℂ
  hpos : 0 < crossC e₁ e₂

private def CornerCone (c : CornerData) : Set ℂ :=
  { u : ℂ | ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ u = (r₁ : ℂ) * c.e₁ + (r₂ : ℂ) * c.e₂ }

private lemma unit_in_cone_of_Ioo {c : CornerData} {θ : ℝ}
    (hθ : (c.e₂.arg - c.e₁.arg = (c.e₂ / c.e₁).arg ∧ θ ∈ Set.Ioo c.e₁.arg c.e₂.arg) ∨
      (c.e₂.arg - c.e₁.arg = (c.e₂ / c.e₁).arg - 2 * Real.pi ∧
        (θ ∈ Set.Ioo c.e₁.arg Real.pi ∨ θ ∈ Set.Ioo (-Real.pi) c.e₂.arg))) :
    (⟨Real.cos θ, Real.sin θ⟩ : ℂ) ∈ CornerCone c := by
  have h := c.hpos
  have he1 : 0 < ‖c.e₁‖ := norm_pos_iff.mpr (crossC_ne_zero_left h)
  have he2 : 0 < ‖c.e₂‖ := norm_pos_iff.mpr (crossC_ne_zero_right h)
  obtain ⟨hαpos, hαlt⟩ := arg_div_pos_of_crossC_pos h
  have h1hi := Complex.arg_le_pi c.e₁
  have h2lo := Complex.neg_pi_lt_arg c.e₂
  let u : ℂ := ⟨Real.cos θ, Real.sin θ⟩
  have hc1 : 0 < crossC c.e₁ u := by
    rw [crossC_unit_eq_sin]
    apply mul_pos he1
    rcases hθ with ⟨hdiff, hlo, hhi⟩ | ⟨hdiff, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · rw [← Real.sin_add_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc2 : 0 < crossC u c.e₂ := by
    rw [crossC_unit_right_eq_sin]
    apply mul_pos he2
    rcases hθ with ⟨hdiff, hlo, hhi⟩ | ⟨hdiff, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · rw [← Real.sin_add_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact ⟨crossC u c.e₂ / crossC c.e₁ c.e₂, crossC c.e₁ u / crossC c.e₁ c.e₂,
    div_pos hc2 h, div_pos hc1 h, cramer_2d h⟩

private lemma sum_corner_angles_le_two_pi {ι : Type*}
    (s : Finset ι) (C : ι → CornerData)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (CornerCone (C i)) (CornerCone (C j))) :
    ∑ i ∈ s, ((C i).e₂ / (C i).e₁).arg ≤ 2 * Real.pi := by
  classical
  let segA : ι → ℝ × ℝ := fun i ↦
    if (C i).e₂.arg - (C i).e₁.arg = ((C i).e₂ / (C i).e₁).arg then
      ((C i).e₁.arg, (C i).e₂.arg)
    else
      ((C i).e₁.arg, Real.pi)
  let segB : ι → ℝ × ℝ := fun i ↦ (-Real.pi, (C i).e₂.arg)
  let hasA : ι → Prop := fun i ↦ (segA i).1 < (segA i).2
  let hasB : ι → Prop := fun i ↦
    (C i).e₂.arg - (C i).e₁.arg ≠ ((C i).e₂ / (C i).e₁).arg ∧ (segB i).1 < (segB i).2
  let idxA : Finset (ι × Bool) := (s.image (fun i ↦ (i, false))).filter (fun p ↦ hasA p.1)
  let idxB : Finset (ι × Bool) := (s.image (fun i ↦ (i, true))).filter (fun p ↦ hasB p.1)
  let idxSet : Finset (ι × Bool) := idxA ∪ idxB
  let lo : ι × Bool → ℝ := fun p ↦ if p.2 then (segB p.1).1 else (segA p.1).1
  let hi : ι × Bool → ℝ := fun p ↦ if p.2 then (segB p.1).2 else (segA p.1).2
  have hmemS : ∀ p ∈ idxSet, p.1 ∈ s := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpA | hpB
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp hpA).1 with ⟨i, hiS, rfl⟩; exact hiS
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp hpB).1 with ⟨i, hiS, rfl⟩; exact hiS
  have hmem_cone : ∀ p ∈ idxSet, ∀ θ ∈ Set.Ioo (lo p) (hi p),
      (⟨Real.cos θ, Real.sin θ⟩ : ℂ) ∈ CornerCone (C p.1) := by
    intro p hp θ hθ
    rcases Finset.mem_union.mp hp with hpA | hpB
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp hpA).1 with ⟨i, _, rfl⟩
      simp only [lo, hi, Bool.false_eq_true, ↓reduceIte, segA] at hθ
      by_cases hcase : (C i).e₂.arg - (C i).e₁.arg = ((C i).e₂ / (C i).e₁).arg
      · simp only [hcase, ↓reduceIte] at hθ
        exact unit_in_cone_of_Ioo (Or.inl ⟨hcase, hθ⟩)
      · simp only [hcase, ↓reduceIte] at hθ
        have hwrap := (arg_diff_cases (C i).hpos).resolve_left hcase
        exact unit_in_cone_of_Ioo (Or.inr ⟨hwrap, Or.inl hθ⟩)
    · have hpBf := Finset.mem_filter.mp hpB
      rcases Finset.mem_image.mp hpBf.1 with ⟨i, _, rfl⟩
      have hwrap := (arg_diff_cases (C i).hpos).resolve_left hpBf.2.1
      simp only [lo, hi, ↓reduceIte, segB] at hθ
      exact unit_in_cone_of_Ioo (Or.inr ⟨hwrap, Or.inr hθ⟩)
  have hdisjIdx : ∀ p ∈ idxSet, ∀ q ∈ idxSet, p ≠ q →
      Disjoint (Set.Ioo (lo p) (hi p)) (Set.Ioo (lo q) (hi q)) := by
    intro p hp q hq hpq
    rw [Set.disjoint_left]
    intro θ hθp hθq
    by_cases hij : p.1 = q.1
    · have hbne : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext hij h2)
      rcases p with ⟨i, bp⟩
      rcases q with ⟨j, bq⟩
      simp only at hij hbne
      subst hij
      have hwrap : (C i).e₂.arg - (C i).e₁.arg = ((C i).e₂ / (C i).e₁).arg - 2 * Real.pi := by
        cases bp <;> cases bq
        · exact (hbne rfl).elim
        · have hB : (i, true) ∈ idxB := by
            rcases Finset.mem_union.mp hq with hA | hB
            · exfalso
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨_, _, hEq⟩
              simp at hEq
            · exact hB
          exact (arg_diff_cases (C i).hpos).resolve_left (Finset.mem_filter.mp hB).2.1
        · have hB : (i, true) ∈ idxB := by
            rcases Finset.mem_union.mp hp with hA | hB
            · exfalso
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨_, _, hEq⟩
              simp at hEq
            · exact hB
          exact (arg_diff_cases (C i).hpos).resolve_left (Finset.mem_filter.mp hB).2.1
        · exact (hbne rfl).elim
      obtain ⟨_, hαlt⟩ := arg_div_pos_of_crossC_pos (C i).hpos
      have hlt21 : (C i).e₂.arg < (C i).e₁.arg := by linarith [Real.pi_pos]
      have hne' : (C i).e₂.arg - (C i).e₁.arg ≠ ((C i).e₂ / (C i).e₁).arg := by
        linarith [Real.pi_pos]
      cases bp <;> cases bq
      · exact (hbne rfl).elim
      · simp only [lo, hi, Bool.false_eq_true, ↓reduceIte, segA, segB, hne'] at hθp hθq
        linarith [hθp.1, hθq.2]
      · simp only [lo, hi, Bool.false_eq_true, ↓reduceIte, segA, segB, hne'] at hθp hθq
        linarith [hθq.1, hθp.2]
      · exact (hbne rfl).elim
    · exact Set.disjoint_left.mp (hdisj p.1 (hmemS p hp) q.1 (hmemS q hq) hij)
        (hmem_cone p hp θ hθp) (hmem_cone q hq θ hθq)
  have hsum_le : ∑ p ∈ idxSet, (hi p - lo p) ≤ Real.pi - (-Real.pi) := by
    apply sum_length_disjoint_Ioo_le idxSet lo hi (by linarith [Real.pi_pos])
    · intro p hp
      rcases Finset.mem_union.mp hp with hpA | hpB
      · rcases Finset.mem_image.mp (Finset.mem_filter.mp hpA).1 with ⟨i, _, rfl⟩
        simp only [lo, Bool.false_eq_true, ↓reduceIte, segA]
        split_ifs <;> exact (Complex.neg_pi_lt_arg _).le
      · rcases Finset.mem_image.mp (Finset.mem_filter.mp hpB).1 with ⟨i, _, rfl⟩
        simp only [lo, ↓reduceIte, segB, le_rfl]
    · intro p hp
      rcases Finset.mem_union.mp hp with hpA | hpB
      · have hf := Finset.mem_filter.mp hpA
        rcases Finset.mem_image.mp hf.1 with ⟨i, _, rfl⟩
        exact hf.2
      · have hf := Finset.mem_filter.mp hpB
        rcases Finset.mem_image.mp hf.1 with ⟨i, _, rfl⟩
        exact hf.2.2
    · intro p hp
      rcases Finset.mem_union.mp hp with hpA | hpB
      · rcases Finset.mem_image.mp (Finset.mem_filter.mp hpA).1 with ⟨i, _, rfl⟩
        simp only [hi, Bool.false_eq_true, ↓reduceIte, segA]
        split_ifs
        · exact Complex.arg_le_pi _
        · exact le_rfl
      · rcases Finset.mem_image.mp (Finset.mem_filter.mp hpB).1 with ⟨i, _, rfl⟩
        simp only [hi, ↓reduceIte, segB]
        exact Complex.arg_le_pi _
    · exact hdisjIdx
  have hsum_eq : ∑ i ∈ s, ((C i).e₂ / (C i).e₁).arg = ∑ p ∈ idxSet, (hi p - lo p) := by
    have hdisjAB : Disjoint idxA idxB := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hpA).1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hpB).1 with ⟨_, _, hEq⟩
      simp at hEq
    rw [Finset.sum_union hdisjAB]
    have hA_eq : ∑ p ∈ idxA, (hi p - lo p) =
        ∑ i ∈ s, if hasA i then (segA i).2 - (segA i).1 else 0 := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun i _ ↦ (i, false)) ?_ ?_ ?_ ?_
      · intro i hi
        have hif := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, hif.1, rfl⟩, hif.2⟩
      · intro _ _ _ _ h; exact congrArg Prod.fst h
      · intro p hp
        have hpf := Finset.mem_filter.mp hp
        rcases Finset.mem_image.mp hpf.1 with ⟨i, hiS, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hpf.2⟩, rfl⟩
      · intro _ _; simp [lo, hi]
    have hB_eq : ∑ p ∈ idxB, (hi p - lo p) =
        ∑ i ∈ s, if hasB i then (segB i).2 - (segB i).1 else 0 := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun i _ ↦ (i, true)) ?_ ?_ ?_ ?_
      · intro i hi
        have hif := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, hif.1, rfl⟩, hif.2⟩
      · intro _ _ _ _ h; exact congrArg Prod.fst h
      · intro p hp
        have hpf := Finset.mem_filter.mp hp
        rcases Finset.mem_image.mp hpf.1 with ⟨i, hiS, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hpf.2⟩, rfl⟩
      · intro _ _; simp [lo, hi]
    rw [hA_eq, hB_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    obtain ⟨hαpos, _⟩ := arg_div_pos_of_crossC_pos (C i).hpos
    by_cases hcase : (C i).e₂.arg - (C i).e₁.arg = ((C i).e₂ / (C i).e₁).arg
    · have hA : hasA i := by simp only [hasA, segA, hcase, ↓reduceIte]; linarith
      have hB : ¬ hasB i := fun h ↦ h.1 hcase
      simp only [hA, hB, ↓reduceIte, segA, hcase, add_zero]
    · have hwrap := (arg_diff_cases (C i).hpos).resolve_left hcase
      have h2gt : -Real.pi < (C i).e₂.arg := Complex.neg_pi_lt_arg _
      have hB : hasB i := ⟨hcase, h2gt⟩
      by_cases h1lt : (C i).e₁.arg < Real.pi
      · have hA : hasA i := by simp only [hasA, segA, hcase, ↓reduceIte]; exact h1lt
        simp only [hA, hB, ↓reduceIte, segA, segB, hcase]
        linarith
      · have h1eq : (C i).e₁.arg = Real.pi := le_antisymm (Complex.arg_le_pi _) (not_lt.mp h1lt)
        have hA : ¬ hasA i := by simp only [hasA, segA, hcase, ↓reduceIte]; linarith
        simp only [hA, hB, ↓reduceIte, segB, zero_add]
        linarith
  linarith

private lemma rotated_cone_disjoint {ι : Type*} (s : Finset ι) (C : ι → CornerData)
    (w : ℂ) (hw : w ≠ 0)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (CornerCone (C i)) (CornerCone (C j))) :
    let C' : ι → CornerData := fun i ↦
      { e₁ := w * (C i).e₁, e₂ := w * (C i).e₂
        hpos := by rw [crossC_mul_left]; exact mul_pos (Complex.normSq_pos.mpr hw) (C i).hpos }
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (CornerCone (C' i)) (CornerCone (C' j)) := by
  intro C' i hi j hj hij
  rw [Set.disjoint_left]
  intro u hui huj
  rcases hui with ⟨r₁, r₂, hr₁, hr₂, hu₁⟩
  rcases huj with ⟨s₁, s₂, hs₁, hs₂, hu₂⟩
  have hinv1 : w⁻¹ * u ∈ CornerCone (C i) := by
    refine ⟨r₁, r₂, hr₁, hr₂, ?_⟩
    rw [hu₁, mul_add]
    simp only [C']
    have h1 : w⁻¹ * ((r₁ : ℂ) * (w * (C i).e₁)) = (r₁ : ℂ) * (C i).e₁ := by
      calc w⁻¹ * ((r₁ : ℂ) * (w * (C i).e₁))
          = (r₁ : ℂ) * ((w⁻¹ * w) * (C i).e₁) := by ring
        _ = (r₁ : ℂ) * (C i).e₁ := by rw [inv_mul_cancel₀ hw, one_mul]
    have h2 : w⁻¹ * ((r₂ : ℂ) * (w * (C i).e₂)) = (r₂ : ℂ) * (C i).e₂ := by
      calc w⁻¹ * ((r₂ : ℂ) * (w * (C i).e₂))
          = (r₂ : ℂ) * ((w⁻¹ * w) * (C i).e₂) := by ring
        _ = (r₂ : ℂ) * (C i).e₂ := by rw [inv_mul_cancel₀ hw, one_mul]
    rw [h1, h2]
  have hinv2 : w⁻¹ * u ∈ CornerCone (C j) := by
    refine ⟨s₁, s₂, hs₁, hs₂, ?_⟩
    rw [hu₂, mul_add]
    simp only [C']
    have h1 : w⁻¹ * ((s₁ : ℂ) * (w * (C j).e₁)) = (s₁ : ℂ) * (C j).e₁ := by
      calc w⁻¹ * ((s₁ : ℂ) * (w * (C j).e₁))
          = (s₁ : ℂ) * ((w⁻¹ * w) * (C j).e₁) := by ring
        _ = (s₁ : ℂ) * (C j).e₁ := by rw [inv_mul_cancel₀ hw, one_mul]
    have h2 : w⁻¹ * ((s₂ : ℂ) * (w * (C j).e₂)) = (s₂ : ℂ) * (C j).e₂ := by
      calc w⁻¹ * ((s₂ : ℂ) * (w * (C j).e₂))
          = (s₂ : ℂ) * ((w⁻¹ * w) * (C j).e₂) := by ring
        _ = (s₂ : ℂ) * (C j).e₂ := by rw [inv_mul_cancel₀ hw, one_mul]
    rw [h1, h2]
  exact Set.disjoint_left.mp (hdisj i hi j hj hij) hinv1 hinv2

private lemma sum_corner_angles_le_pi_of_halfplane {ι : Type*}
    (s : Finset ι) (C : ι → CornerData) (w : ℂ) (hw : w ≠ 0)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (CornerCone (C i)) (CornerCone (C j)))
    (hre : ∀ i ∈ s, 0 ≤ (w * (C i).e₁).re ∧ 0 ≤ (w * (C i).e₂).re) :
    ∑ i ∈ s, ((C i).e₂ / (C i).e₁).arg ≤ Real.pi := by
  let C' : ι → CornerData := fun i ↦
    { e₁ := w * (C i).e₁, e₂ := w * (C i).e₂
      hpos := by rw [crossC_mul_left]; exact mul_pos (Complex.normSq_pos.mpr hw) (C i).hpos }
  have harg_eq : ∀ i ∈ s, ((C' i).e₂ / (C' i).e₁).arg = ((C i).e₂ / (C i).e₁).arg := by
    intro i _; simp only [C', mul_div_mul_left _ _ hw]
  have hnowrap : ∀ i ∈ s, (C' i).e₂.arg - (C' i).e₁.arg = ((C' i).e₂ / (C' i).e₁).arg := by
    intro i hi
    have h1 := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (hre i hi).1)
    have h2 := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (hre i hi).2)
    obtain ⟨hαpos, _⟩ := arg_div_pos_of_crossC_pos (C' i).hpos
    rcases arg_diff_cases (C' i).hpos with heq | hwrap
    · exact heq
    · exfalso; linarith
  have hrot := rotated_cone_disjoint s C w hw hdisj
  have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (Set.Ioo (C' i).e₁.arg (C' i).e₂.arg) (Set.Ioo (C' j).e₁.arg (C' j).e₂.arg) := by
    intro i hi j hj hij
    rw [Set.disjoint_left]
    intro θ hθi hθj
    exact Set.disjoint_left.mp (hrot i hi j hj hij)
      (unit_in_cone_of_Ioo (Or.inl ⟨hnowrap i hi, hθi⟩))
      (unit_in_cone_of_Ioo (Or.inl ⟨hnowrap j hj, hθj⟩))
  have hsum : ∑ i ∈ s, ((C i).e₂ / (C i).e₁).arg =
      ∑ i ∈ s, ((C' i).e₂.arg - (C' i).e₁.arg) :=
    Finset.sum_congr rfl (fun i hi ↦ by rw [← harg_eq i hi, hnowrap i hi])
  rw [hsum]
  have hle := sum_length_disjoint_Ioo_le s (fun i ↦ (C' i).e₁.arg) (fun i ↦ (C' i).e₂.arg)
    (L := -(Real.pi / 2)) (R := Real.pi / 2) (by linarith [Real.pi_pos])
    (fun i hi ↦ (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (hre i hi).1)).1)
    (fun i hi ↦ by
      have := hnowrap i hi
      obtain ⟨hαpos, _⟩ := arg_div_pos_of_crossC_pos (C' i).hpos
      linarith)
    (fun i hi ↦ (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (hre i hi).2)).2)
    hdisj'
  linarith

private lemma sum_corner_angles_lt_pi_of_open_halfplane {ι : Type*}
    (s : Finset ι) (C : ι → CornerData) (w : ℂ) (hw : w ≠ 0)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (CornerCone (C i)) (CornerCone (C j)))
    (hre : ∀ i ∈ s, 0 < (w * (C i).e₁).re ∧ 0 < (w * (C i).e₂).re) :
    ∑ i ∈ s, ((C i).e₂ / (C i).e₁).arg < Real.pi := by
  by_cases hne : s.Nonempty
  · let C' : ι → CornerData := fun i ↦
      { e₁ := w * (C i).e₁, e₂ := w * (C i).e₂
        hpos := by rw [crossC_mul_left]; exact mul_pos (Complex.normSq_pos.mpr hw) (C i).hpos }
    have harg_eq : ∀ i ∈ s, ((C' i).e₂ / (C' i).e₁).arg = ((C i).e₂ / (C i).e₁).arg := by
      intro i _; simp only [C', mul_div_mul_left _ _ hw]
    have hnowrap : ∀ i ∈ s, (C' i).e₂.arg - (C' i).e₁.arg = ((C' i).e₂ / (C' i).e₁).arg := by
      intro i hi
      have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre i hi).1))
      have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre i hi).2))
      obtain ⟨hαpos, _⟩ := arg_div_pos_of_crossC_pos (C' i).hpos
      rcases arg_diff_cases (C' i).hpos with heq | hwrap
      · exact heq
      · exfalso; linarith
    obtain ⟨iMin, hiMin, hmin⟩ := Finset.exists_min_image s (fun i ↦ (C' i).e₁.arg) hne
    obtain ⟨iMax, hiMax, hmax⟩ := Finset.exists_max_image s (fun i ↦ (C' i).e₂.arg) hne
    have hLgt : -(Real.pi / 2) < (C' iMin).e₁.arg :=
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre iMin hiMin).1))).1
    have hRlt : (C' iMax).e₂.arg < Real.pi / 2 :=
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre iMax hiMax).2))).2
    have hLR : (C' iMin).e₁.arg ≤ (C' iMax).e₂.arg := by
      have h1 := hmin iMin hiMin
      have h2 := hmax iMin hiMin
      have h3 := hnowrap iMin hiMin
      obtain ⟨hαpos, _⟩ := arg_div_pos_of_crossC_pos (C' iMin).hpos
      linarith
    have hrot := rotated_cone_disjoint s C w hw hdisj
    have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (Set.Ioo (C' i).e₁.arg (C' i).e₂.arg) (Set.Ioo (C' j).e₁.arg (C' j).e₂.arg) := by
      intro i hi j hj hij
      rw [Set.disjoint_left]
      intro θ hθi hθj
      exact Set.disjoint_left.mp (hrot i hi j hj hij)
        (unit_in_cone_of_Ioo (Or.inl ⟨hnowrap i hi, hθi⟩))
        (unit_in_cone_of_Ioo (Or.inl ⟨hnowrap j hj, hθj⟩))
    have hsum : ∑ i ∈ s, ((C i).e₂ / (C i).e₁).arg =
        ∑ i ∈ s, ((C' i).e₂.arg - (C' i).e₁.arg) :=
      Finset.sum_congr rfl (fun i hi ↦ by rw [← harg_eq i hi, hnowrap i hi])
    rw [hsum]
    have hle := sum_length_disjoint_Ioo_le s (fun i ↦ (C' i).e₁.arg) (fun i ↦ (C' i).e₂.arg)
      hLR hmin
      (fun i hi ↦ by
        have := hnowrap i hi
        obtain ⟨hαpos, _⟩ := arg_div_pos_of_crossC_pos (C' i).hpos
        linarith)
      hmax hdisj'
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [Real.pi_pos]

private noncomputable def faceCornerAt (a b c v : Point3D)
    (hxz : orientXZ a b c ≠ 0) : CornerData := by
  classical
  by_cases hpos : 0 < orientXZ a b c
  · have hccw : 0 < crossC (projXZC b - projXZC a) (projXZC c - projXZC a) := by
      rwa [← orientXZ_eq_crossC]
    by_cases hva : v = a
    · exact { e₁ := projXZC b - projXZC a, e₂ := projXZC c - projXZC a, hpos := hccw }
    · by_cases hvb : v = b
      · refine { e₁ := projXZC c - projXZC b, e₂ := projXZC a - projXZC b, hpos := ?_ }
        have : crossC (projXZC c - projXZC b) (projXZC a - projXZC b) =
            crossC (projXZC b - projXZC a) (projXZC c - projXZC a) := by
          simp only [crossC, Complex.sub_re, Complex.sub_im]; ring
        linarith
      · refine { e₁ := projXZC a - projXZC c, e₂ := projXZC b - projXZC c, hpos := ?_ }
        have : crossC (projXZC a - projXZC c) (projXZC b - projXZC c) =
            crossC (projXZC b - projXZC a) (projXZC c - projXZC a) := by
          simp only [crossC, Complex.sub_re, Complex.sub_im]; ring
        linarith
  · have hneg : orientXZ a b c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hxz
    have hccw : 0 < crossC (projXZC c - projXZC a) (projXZC b - projXZC a) := by
      have : crossC (projXZC c - projXZC a) (projXZC b - projXZC a) = -(orientXZ a b c) := by
        rw [orientXZ_eq_crossC]; simp only [crossC, Complex.sub_re, Complex.sub_im]; ring
      linarith
    by_cases hva : v = a
    · exact { e₁ := projXZC c - projXZC a, e₂ := projXZC b - projXZC a, hpos := hccw }
    · by_cases hvb : v = b
      · refine { e₁ := projXZC a - projXZC b, e₂ := projXZC c - projXZC b, hpos := ?_ }
        have : crossC (projXZC a - projXZC b) (projXZC c - projXZC b) =
            crossC (projXZC c - projXZC a) (projXZC b - projXZC a) := by
          simp only [crossC, Complex.sub_re, Complex.sub_im]; ring
        linarith
      · refine { e₁ := projXZC b - projXZC c, e₂ := projXZC a - projXZC c, hpos := ?_ }
        have : crossC (projXZC b - projXZC c) (projXZC a - projXZC c) =
            crossC (projXZC c - projXZC a) (projXZC b - projXZC a) := by
          simp only [crossC, Complex.sub_re, Complex.sub_im]; ring
        linarith

private lemma faceCornerAt_in_openTriXZ {a b c v : Point3D}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hxz : orientXZ a b c ≠ 0)
    (hv : v = a ∨ v = b ∨ v = c) {u : ℂ} (hu : u ∈ CornerCone (faceCornerAt a b c v hxz)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      mkPoint2D (v 0 + ε * u.re) (v 2 + ε * u.im) ∈ openTriXZ a b c := by
  have hba : b ≠ a := fun h ↦ by subst h; linarith
  have hca : c ≠ a := fun h ↦ by subst h; linarith
  have hcb : c ≠ b := fun h ↦ by subst h; linarith
  rcases hu with ⟨r₁, r₂, hr₁, hr₂, huEq⟩
  refine ⟨1 / (r₁ + r₂), by positivity, ?_⟩
  intro ε hε hεlt
  have hsum_lt : ε * (r₁ + r₂) < 1 := by
    have hrsum : 0 < r₁ + r₂ := by linarith
    have := (lt_div_iff₀ hrsum).mp hεlt
    linarith
  have hpos_rem : 0 < 1 - ε * r₁ - ε * r₂ := by linarith
  have hre : u.re = r₁ * (faceCornerAt a b c v hxz).e₁.re +
      r₂ * (faceCornerAt a b c v hxz).e₂.re := by
    rw [huEq]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have him : u.im = r₁ * (faceCornerAt a b c v hxz).e₁.im +
      r₂ * (faceCornerAt a b c v hxz).e₂.im := by
    rw [huEq]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  unfold faceCornerAt at hre him
  by_cases hpos : 0 < orientXZ a b c
  · simp only [hpos, ↓reduceDIte] at hre him
    rcases hv with rfl | rfl | rfl
    · simp only [↓reduceDIte, projXZC, Complex.sub_re, Complex.sub_im] at hre him
      refine ⟨1 - ε * r₁ - ε * r₂, ε * r₁, ε * r₂, hpos_rem, mul_pos hε hr₁, mul_pos hε hr₂,
        by ring, ?_, ?_⟩
      · simp only [mkPoint2D_zero, hre]; ring
      · simp only [mkPoint2D_one, him]; ring
    · simp only [hba, ↓reduceDIte, projXZC, Complex.sub_re, Complex.sub_im] at hre him
      refine ⟨ε * r₂, 1 - ε * r₁ - ε * r₂, ε * r₁, mul_pos hε hr₂, hpos_rem, mul_pos hε hr₁,
        by ring, ?_, ?_⟩
      · simp only [mkPoint2D_zero, hre]; ring
      · simp only [mkPoint2D_one, him]; ring
    · simp only [hca, hcb, ↓reduceDIte, projXZC, Complex.sub_re, Complex.sub_im] at hre him
      refine ⟨ε * r₁, ε * r₂, 1 - ε * r₁ - ε * r₂, mul_pos hε hr₁, mul_pos hε hr₂, hpos_rem,
        by ring, ?_, ?_⟩
      · simp only [mkPoint2D_zero, hre]; ring
      · simp only [mkPoint2D_one, him]; ring
  · simp only [hpos, ↓reduceDIte] at hre him
    rcases hv with rfl | rfl | rfl
    · simp only [↓reduceDIte, projXZC, Complex.sub_re, Complex.sub_im] at hre him
      refine ⟨1 - ε * r₁ - ε * r₂, ε * r₂, ε * r₁, hpos_rem, mul_pos hε hr₂, mul_pos hε hr₁,
        by ring, ?_, ?_⟩
      · simp only [mkPoint2D_zero, hre]; ring
      · simp only [mkPoint2D_one, him]; ring
    · simp only [hba, ↓reduceDIte, projXZC, Complex.sub_re, Complex.sub_im] at hre him
      refine ⟨ε * r₁, 1 - ε * r₁ - ε * r₂, ε * r₂, mul_pos hε hr₁, hpos_rem, mul_pos hε hr₂,
        by ring, ?_, ?_⟩
      · simp only [mkPoint2D_zero, hre]; ring
      · simp only [mkPoint2D_one, him]; ring
    · simp only [hca, hcb, ↓reduceDIte, projXZC, Complex.sub_re, Complex.sub_im] at hre him
      refine ⟨ε * r₂, ε * r₁, 1 - ε * r₁ - ε * r₂, mul_pos hε hr₂, mul_pos hε hr₁, hpos_rem,
        by ring, ?_, ?_⟩
      · simp only [mkPoint2D_zero, hre]; ring
      · simp only [mkPoint2D_one, him]; ring

private lemma faceCornerAt_angle_sum {a b c : Point3D}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hxz : orientXZ a b c ≠ 0) :
    ((faceCornerAt a b c a hxz).e₂ / (faceCornerAt a b c a hxz).e₁).arg +
    ((faceCornerAt a b c b hxz).e₂ / (faceCornerAt a b c b hxz).e₁).arg +
    ((faceCornerAt a b c c hxz).e₂ / (faceCornerAt a b c c hxz).e₁).arg = Real.pi := by
  have hba : b ≠ a := fun h ↦ by subst h; linarith
  have hca : c ≠ a := fun h ↦ by subst h; linarith
  have hcb : c ≠ b := fun h ↦ by subst h; linarith
  unfold faceCornerAt
  by_cases hpos : 0 < orientXZ a b c
  · simp only [hpos, hba, hca, hcb, ↓reduceDIte]
    have hccw : 0 < crossC (projXZC b - projXZC a) (projXZC c - projXZC a) := by
      rwa [← orientXZ_eq_crossC]
    exact ccw_triangle_angle_sum hccw
  · simp only [hpos, hba, hca, hcb, ↓reduceDIte]
    have hneg : orientXZ a b c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hxz
    have hccw : 0 < crossC (projXZC c - projXZC a) (projXZC b - projXZC a) := by
      have : crossC (projXZC c - projXZC a) (projXZC b - projXZC a) = -(orientXZ a b c) := by
        rw [orientXZ_eq_crossC]; simp only [crossC, Complex.sub_re, Complex.sub_im]; ring
      linarith
    have hsum := ccw_triangle_angle_sum hccw
    linarith

private lemma faceCornerAt_edges_mem {S : Set Point3D} {a b c v : Point3D}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hxz : orientXZ a b c ≠ 0)
    (hv : v = a ∨ v = b ∨ v = c) :
    (∃ q₁ ∈ S, q₁ ≠ v ∧ (faceCornerAt a b c v hxz).e₁ = projXZC q₁ - projXZC v) ∧
    (∃ q₂ ∈ S, q₂ ≠ v ∧ (faceCornerAt a b c v hxz).e₂ = projXZC q₂ - projXZC v) := by
  have hab' : a ≠ b := fun h ↦ by subst h; linarith
  have hba : b ≠ a := hab'.symm
  have hac' : a ≠ c := fun h ↦ by subst h; linarith
  have hca : c ≠ a := hac'.symm
  have hbc' : b ≠ c := fun h ↦ by subst h; linarith
  have hcb : c ≠ b := hbc'.symm
  unfold faceCornerAt
  by_cases hpos : 0 < orientXZ a b c
  · simp only [hpos, ↓reduceDIte]
    rcases hv with rfl | rfl | rfl
    · simp only [↓reduceDIte]
      exact ⟨⟨b, hb, hba, rfl⟩, ⟨c, hc, hca, rfl⟩⟩
    · simp only [hba, ↓reduceDIte]
      exact ⟨⟨c, hc, hcb, rfl⟩, ⟨a, ha, hab', rfl⟩⟩
    · simp only [hca, hcb, ↓reduceDIte]
      exact ⟨⟨a, ha, hac', rfl⟩, ⟨b, hb, hbc', rfl⟩⟩
  · simp only [hpos, ↓reduceDIte]
    rcases hv with rfl | rfl | rfl
    · simp only [↓reduceDIte]
      exact ⟨⟨c, hc, hca, rfl⟩, ⟨b, hb, hba, rfl⟩⟩
    · simp only [hba, ↓reduceDIte]
      exact ⟨⟨a, ha, hab', rfl⟩, ⟨c, hc, hcb, rfl⟩⟩
    · simp only [hca, hcb, ↓reduceDIte]
      exact ⟨⟨b, hb, hbc', rfl⟩, ⟨a, ha, hac', rfl⟩⟩

private lemma finset_sum_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : α → ℝ) :
    ∑ x ∈ ({a, b, c} : Finset α), g x = g a + g b + g c := by
  have h1 : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  have h2 : b ∉ ({c} : Finset α) := by simp [hbc]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

/-- Exact `2n - 4` upper bound on strict 3D lower-hull triangular faces (`main.tex:104–116`):
for any finite set `S ⊆ ℝ³` of `n` points with distinct `x`-coordinates, any finite collection `F`
of strict 3D lower-hull faces of `S` satisfies `F.card ≤ 2 * S.card - 4`. -/
public theorem card_lowerHullFaces3D_le (S : Finset Point3D)
    (hx : Set.InjOn (fun p : Point3D ↦ p 0) (S : Set Point3D))
    (F : Finset (Point3D × Point3D × Point3D))
    (hF : ∀ f ∈ F, IsLowerHullFace3D (S : Set Point3D) f.1 f.2.1 f.2.2) :
    F.card ≤ 2 * S.card - 4 := by
  classical
  by_cases hFne : F.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hFne
    have hf₀' := isLowerHullFace3D_iff.mp (hF f₀ hf₀)
    have hSne : S.Nonempty := ⟨f₀.1, hf₀'.1⟩
    obtain ⟨vmin, hvminS, hvmin⟩ := Finset.exists_min_image S (fun p : Point3D ↦ p 0) hSne
    obtain ⟨vmax, hvmaxS, hvmax⟩ := Finset.exists_max_image S (fun p : Point3D ↦ p 0) hSne
    have hvmin_lt_vmax : vmin 0 < vmax 0 := by
      have h1 : vmin 0 ≤ f₀.1 0 := hvmin f₀.1 hf₀'.1
      have h2 : f₀.2.2 0 ≤ vmax 0 := hvmax f₀.2.2 hf₀'.2.2.1
      linarith [hf₀'.2.2.2.1, hf₀'.2.2.2.2.1]
    have hvmin_ne_vmax : vmin ≠ vmax := fun h ↦ by subst h; linarith
    obtain ⟨v2, hv2S, hv2max⟩ := Finset.exists_max_image S
      (fun p : Point3D ↦ |orientXZ vmin vmax p|) hSne
    have hv2_nz : 0 < |orientXZ vmin vmax v2| := by
      by_contra hle
      push Not at hle
      have hall0 : ∀ p ∈ S, orientXZ vmin vmax p = 0 := by
        intro p hp
        exact abs_nonpos_iff.mp (le_trans (hv2max p hp) hle)
      have h0a := hall0 f₀.1 hf₀'.1
      have h0b := hall0 f₀.2.1 hf₀'.2.1
      have h0c := hall0 f₀.2.2 hf₀'.2.2.1
      simp only [orientXZ_eq] at h0a h0b h0c
      have hdx : vmax 0 - vmin 0 ≠ 0 := by linarith
      have hid : (vmax 0 - vmin 0) * orientXZ f₀.1 f₀.2.1 f₀.2.2 =
          (f₀.2.1 0 - f₀.1 0) * ((vmax 0 - vmin 0) * (f₀.2.2 2 - vmin 2) -
            (vmax 2 - vmin 2) * (f₀.2.2 0 - vmin 0)) -
          (f₀.2.2 0 - f₀.1 0) * ((vmax 0 - vmin 0) * (f₀.2.1 2 - vmin 2) -
            (vmax 2 - vmin 2) * (f₀.2.1 0 - vmin 0)) +
          (f₀.2.2 0 - f₀.2.1 0) * ((vmax 0 - vmin 0) * (f₀.1 2 - vmin 2) -
            (vmax 2 - vmin 2) * (f₀.1 0 - vmin 0)) := by
        simp only [orientXZ_eq]; ring
      have hzero : (vmax 0 - vmin 0) * orientXZ f₀.1 f₀.2.1 f₀.2.2 = 0 := by
        rw [hid, h0a, h0b, h0c]; ring
      exact hf₀'.2.2.2.2.2.1 ((mul_eq_zero.mp hzero).resolve_left hdx)
    have hv2_ne_min : v2 ≠ vmin := by
      intro h; rw [h] at hv2_nz
      simp only [orientXZ_eq, sub_self, mul_zero, abs_zero, lt_self_iff_false] at hv2_nz
    have hv2_ne_max : v2 ≠ vmax := by
      intro h; rw [h] at hv2_nz
      have hz : orientXZ vmin vmax vmax = 0 := by simp only [orientXZ_eq]; ring
      rw [hz, abs_zero] at hv2_nz
      exact lt_irrefl 0 hv2_nz
    let ang : (Point3D × Point3D × Point3D) → Point3D → ℝ := fun f v ↦
      if hf : f ∈ F then
        if v = f.1 ∨ v = f.2.1 ∨ v = f.2.2 then
          let hxz := (isLowerHullFace3D_iff.mp (hF f hf)).2.2.2.2.2.1
          ((faceCornerAt f.1 f.2.1 f.2.2 v hxz).e₂ /
            (faceCornerAt f.1 f.2.1 f.2.2 v hxz).e₁).arg
        else 0
      else 0
    have hDouble : (F.card : ℝ) * Real.pi = ∑ v ∈ S, ∑ f ∈ F, ang f v := by
      rw [Finset.sum_comm]
      have hEach : ∀ f ∈ F, ∑ v ∈ S, ang f v = Real.pi := by
        intro f hf
        have hff := isLowerHullFace3D_iff.mp (hF f hf)
        have h12 : f.1 ≠ f.2.1 := fun h ↦ by
          linarith [hff.2.2.2.1, congrArg (fun p : Point3D ↦ p 0) h]
        have h13 : f.1 ≠ f.2.2 := fun h ↦ by
          linarith [hff.2.2.2.1, hff.2.2.2.2.1, congrArg (fun p : Point3D ↦ p 0) h]
        have h23 : f.2.1 ≠ f.2.2 := fun h ↦ by
          linarith [hff.2.2.2.2.1, congrArg (fun p : Point3D ↦ p 0) h]
        let T3 : Finset Point3D := {f.1, f.2.1, f.2.2}
        have hT3_sub : T3 ⊆ S := by
          intro v hv
          simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact hff.1
          · exact hff.2.1
          · exact hff.2.2.1
        rw [← Finset.sum_subset hT3_sub]
        · rw [finset_sum_triple h12 h13 h23]
          have h1 : ang f f.1 = ((faceCornerAt f.1 f.2.1 f.2.2 f.1 hff.2.2.2.2.2.1).e₂ /
              (faceCornerAt f.1 f.2.1 f.2.2 f.1 hff.2.2.2.2.2.1).e₁).arg := by
            simp [ang, hf]
          have h2 : ang f f.2.1 = ((faceCornerAt f.1 f.2.1 f.2.2 f.2.1 hff.2.2.2.2.2.1).e₂ /
              (faceCornerAt f.1 f.2.1 f.2.2 f.2.1 hff.2.2.2.2.2.1).e₁).arg := by
            simp [ang, hf]
          have h3 : ang f f.2.2 = ((faceCornerAt f.1 f.2.1 f.2.2 f.2.2 hff.2.2.2.2.2.1).e₂ /
              (faceCornerAt f.1 f.2.1 f.2.2 f.2.2 hff.2.2.2.2.2.1).e₁).arg := by
            simp [ang, hf]
          rw [h1, h2, h3]
          exact faceCornerAt_angle_sum hff.2.2.2.1 hff.2.2.2.2.1 hff.2.2.2.2.2.1
        · intro v _ hvnot
          have hvnot' : ¬ (v = f.1 ∨ v = f.2.1 ∨ v = f.2.2) := by
            simpa [T3] using hvnot
          simp [ang, hf, hvnot']
      calc (F.card : ℝ) * Real.pi = ∑ _ ∈ F, Real.pi := by simp
        _ = ∑ f ∈ F, ∑ v ∈ S, ang f v := Finset.sum_congr rfl (fun f hf ↦ (hEach f hf).symm)
    let inc : Point3D → Finset (Point3D × Point3D × Point3D) := fun v ↦
      F.filter (fun f ↦ v = f.1 ∨ v = f.2.1 ∨ v = f.2.2)
    have hVertexSum : ∀ v ∈ S,
        ∑ f ∈ F, ang f v =
          ∑ f : {f // f ∈ inc v},
            let hxz := (isLowerHullFace3D_iff.mp (hF f.1 (Finset.mem_filter.mp f.2).1)).2.2.2.2.2.1
            ((faceCornerAt f.1.1 f.1.2.1 f.1.2.2 v hxz).e₂ /
              (faceCornerAt f.1.1 f.1.2.1 f.1.2.2 v hxz).e₁).arg := by
      intro v _
      have h1 : ∑ f ∈ F, ang f v = ∑ f ∈ inc v, ang f v := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro f hf hnot
        have hv : ¬ (v = f.1 ∨ v = f.2.1 ∨ v = f.2.2) := fun hv ↦
          hnot (Finset.mem_filter.mpr ⟨hf, hv⟩)
        simp [ang, hf, hv]
      rw [h1, ← Finset.sum_attach (inc v)]
      refine Finset.sum_congr rfl ?_
      intro f _
      have hfF := (Finset.mem_filter.mp f.2).1
      have hvf := (Finset.mem_filter.mp f.2).2
      simp [ang, hfF, hvf]
    have hDisjAt : ∀ (v : Point3D) (f₁ f₂ : {f // f ∈ inc v}), f₁ ≠ f₂ →
        Disjoint
          (CornerCone (faceCornerAt f₁.1.1 f₁.1.2.1 f₁.1.2.2 v
            (isLowerHullFace3D_iff.mp (hF f₁.1 (Finset.mem_filter.mp f₁.2).1)).2.2.2.2.2.1))
          (CornerCone (faceCornerAt f₂.1.1 f₂.1.2.1 f₂.1.2.2 v
            (isLowerHullFace3D_iff.mp (hF f₂.1 (Finset.mem_filter.mp f₂.2).1)).2.2.2.2.2.1)) := by
      intro v f₁ f₂ hne
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      have hf₁F := hF f₁.1 (Finset.mem_filter.mp f₁.2).1
      have hf₂F := hF f₂.1 (Finset.mem_filter.mp f₂.2).1
      have hf₁' := isLowerHullFace3D_iff.mp hf₁F
      have hf₂' := isLowerHullFace3D_iff.mp hf₂F
      obtain ⟨ε₁, hε₁, htri₁⟩ :=
        faceCornerAt_in_openTriXZ hf₁'.2.2.2.1 hf₁'.2.2.2.2.1 hf₁'.2.2.2.2.2.1
          (Finset.mem_filter.mp f₁.2).2 hu₁
      obtain ⟨ε₂, hε₂, htri₂⟩ :=
        faceCornerAt_in_openTriXZ hf₂'.2.2.2.1 hf₂'.2.2.2.2.1 hf₂'.2.2.2.2.2.1
          (Finset.mem_filter.mp f₂.2).2 hu₂
      let ε := min ε₁ ε₂ / 2
      have hεpos : 0 < ε := by positivity
      have hεlt1 : ε < ε₁ := by
        simp only [ε]
        have := min_le_left ε₁ ε₂
        linarith
      have hεlt2 : ε < ε₂ := by
        simp only [ε]
        have := min_le_right ε₁ ε₂
        linarith
      have hneVal : f₁.1 ≠ f₂.1 := fun h ↦ hne (Subtype.ext h)
      exact Set.disjoint_left.mp (lowerHullFace3D_xz_interior_disjoint hf₁F hf₂F hneVal)
        (htri₁ ε hεpos hεlt1) (htri₂ ε hεpos hεlt2)
    have hBoundAll : ∀ v ∈ S, ∑ f ∈ F, ang f v ≤ 2 * Real.pi := by
      intro v hv
      rw [hVertexSum v hv]
      exact sum_corner_angles_le_two_pi Finset.univ
        (fun f : {f // f ∈ inc v} ↦
          faceCornerAt f.1.1 f.1.2.1 f.1.2.2 v
            (isLowerHullFace3D_iff.mp (hF f.1 (Finset.mem_filter.mp f.2).1)).2.2.2.2.2.1)
        (fun i _ j _ hij ↦ hDisjAt v i j hij)
    have hBoundMin : ∑ f ∈ F, ang f vmin < Real.pi := by
      rw [hVertexSum vmin hvminS]
      refine sum_corner_angles_lt_pi_of_open_halfplane Finset.univ _ (1 : ℂ) one_ne_zero
        (fun i _ j _ hij ↦ hDisjAt vmin i j hij) ?_
      intro f _
      have hff := isLowerHullFace3D_iff.mp (hF f.1 (Finset.mem_filter.mp f.2).1)
      obtain ⟨⟨q₁, hq₁S, hq₁ne, he₁⟩, ⟨q₂, hq₂S, hq₂ne, he₂⟩⟩ :=
        faceCornerAt_edges_mem hff.1 hff.2.1 hff.2.2.1 hff.2.2.2.1 hff.2.2.2.2.1
          hff.2.2.2.2.2.1 (Finset.mem_filter.mp f.2).2
      rw [he₁, he₂]
      have hlt1 : vmin 0 < q₁ 0 := lt_of_le_of_ne (hvmin q₁ hq₁S)
        (fun h ↦ hq₁ne (hx hq₁S hvminS h.symm))
      have hlt2 : vmin 0 < q₂ 0 := lt_of_le_of_ne (hvmin q₂ hq₂S)
        (fun h ↦ hq₂ne (hx hq₂S hvminS h.symm))
      simp only [one_mul, projXZC, Complex.sub_re]
      exact ⟨by linarith, by linarith⟩
    have hBoundMax : ∑ f ∈ F, ang f vmax < Real.pi := by
      rw [hVertexSum vmax hvmaxS]
      refine sum_corner_angles_lt_pi_of_open_halfplane Finset.univ _ (-1 : ℂ) (by norm_num)
        (fun i _ j _ hij ↦ hDisjAt vmax i j hij) ?_
      intro f _
      have hff := isLowerHullFace3D_iff.mp (hF f.1 (Finset.mem_filter.mp f.2).1)
      obtain ⟨⟨q₁, hq₁S, hq₁ne, he₁⟩, ⟨q₂, hq₂S, hq₂ne, he₂⟩⟩ :=
        faceCornerAt_edges_mem hff.1 hff.2.1 hff.2.2.1 hff.2.2.2.1 hff.2.2.2.2.1
          hff.2.2.2.2.2.1 (Finset.mem_filter.mp f.2).2
      rw [he₁, he₂]
      have hlt1 : q₁ 0 < vmax 0 := lt_of_le_of_ne (hvmax q₁ hq₁S)
        (fun h ↦ hq₁ne (hx hq₁S hvmaxS h))
      have hlt2 : q₂ 0 < vmax 0 := lt_of_le_of_ne (hvmax q₂ hq₂S)
        (fun h ↦ hq₂ne (hx hq₂S hvmaxS h))
      simp only [neg_mul, one_mul, Complex.neg_re, projXZC, Complex.sub_re]
      exact ⟨by linarith, by linarith⟩
    have hBoundV2 : ∑ f ∈ F, ang f v2 ≤ Real.pi := by
      rw [hVertexSum v2 hv2S]
      let w0 : ℂ := ⟨-(vmax 2 - vmin 2), -(vmax 0 - vmin 0)⟩
      have hw0_ne : w0 ≠ 0 := by
        intro h
        have him : w0.im = 0 := congrArg Complex.im h
        simp only [w0] at him
        linarith
      have hre_id : ∀ q : Point3D,
          (w0 * (projXZC q - projXZC v2)).re =
            orientXZ vmin vmax q - orientXZ vmin vmax v2 := by
        intro q
        simp only [w0, projXZC, Complex.mul_re, Complex.sub_re, Complex.sub_im, orientXZ_eq]
        ring
      by_cases hv2pos : 0 < orientXZ vmin vmax v2
      · refine sum_corner_angles_le_pi_of_halfplane Finset.univ _ (-w0) (neg_ne_zero.mpr hw0_ne)
          (fun i _ j _ hij ↦ hDisjAt v2 i j hij) ?_
        intro f _
        have hff := isLowerHullFace3D_iff.mp (hF f.1 (Finset.mem_filter.mp f.2).1)
        obtain ⟨⟨q₁, hq₁S, _, he₁⟩, ⟨q₂, hq₂S, _, he₂⟩⟩ :=
          faceCornerAt_edges_mem hff.1 hff.2.1 hff.2.2.1 hff.2.2.2.1 hff.2.2.2.2.1
            hff.2.2.2.2.2.1 (Finset.mem_filter.mp f.2).2
        rw [he₁, he₂]
        have hle1 : orientXZ vmin vmax q₁ ≤ orientXZ vmin vmax v2 := by
          have := hv2max q₁ hq₁S
          rw [abs_of_pos hv2pos] at this
          exact le_trans (le_abs_self _) this
        have hle2 : orientXZ vmin vmax q₂ ≤ orientXZ vmin vmax v2 := by
          have := hv2max q₂ hq₂S
          rw [abs_of_pos hv2pos] at this
          exact le_trans (le_abs_self _) this
        simp only [neg_mul, Complex.neg_re, hre_id]
        exact ⟨by linarith, by linarith⟩
      · have hv2neg : orientXZ vmin vmax v2 < 0 :=
          lt_of_le_of_ne (not_lt.mp hv2pos) (abs_pos.mp hv2_nz)
        refine sum_corner_angles_le_pi_of_halfplane Finset.univ _ w0 hw0_ne
          (fun i _ j _ hij ↦ hDisjAt v2 i j hij) ?_
        intro f _
        have hff := isLowerHullFace3D_iff.mp (hF f.1 (Finset.mem_filter.mp f.2).1)
        obtain ⟨⟨q₁, hq₁S, _, he₁⟩, ⟨q₂, hq₂S, _, he₂⟩⟩ :=
          faceCornerAt_edges_mem hff.1 hff.2.1 hff.2.2.1 hff.2.2.2.1 hff.2.2.2.2.1
            hff.2.2.2.2.2.1 (Finset.mem_filter.mp f.2).2
        rw [he₁, he₂]
        have hle1 : orientXZ vmin vmax v2 ≤ orientXZ vmin vmax q₁ := by
          have := hv2max q₁ hq₁S
          rw [abs_of_neg hv2neg] at this
          linarith [neg_le_abs (orientXZ vmin vmax q₁)]
        have hle2 : orientXZ vmin vmax v2 ≤ orientXZ vmin vmax q₂ := by
          have := hv2max q₂ hq₂S
          rw [abs_of_neg hv2neg] at this
          linarith [neg_le_abs (orientXZ vmin vmax q₂)]
        rw [hre_id, hre_id]
        exact ⟨by linarith, by linarith⟩
    let E3 : Finset Point3D := {vmin, vmax, v2}
    have hE3_sub : E3 ⊆ S := by
      intro v hv
      simp only [E3, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hE3_card : E3.card = 3 := by
      simp [E3, hvmin_ne_vmax, hv2_ne_min.symm, hv2_ne_max.symm]
    have hScard3 : 3 ≤ S.card := by
      rw [← hE3_card]
      exact Finset.card_le_card hE3_sub
    have hSumSplit : ∑ v ∈ S, ∑ f ∈ F, ang f v =
        (∑ v ∈ E3, ∑ f ∈ F, ang f v) + ∑ v ∈ S \ E3, ∑ f ∈ F, ang f v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hE3_sub]
    have hE3_lt : ∑ v ∈ E3, ∑ f ∈ F, ang f v < 3 * Real.pi := by
      rw [finset_sum_triple hvmin_ne_vmax hv2_ne_min.symm hv2_ne_max.symm]
      linarith
    have hRest_le : ∑ v ∈ S \ E3, ∑ f ∈ F, ang f v ≤ ((S.card - 3 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hcard_diff : (S \ E3).card = S.card - 3 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE3_sub, hE3_card]
      calc ∑ v ∈ S \ E3, ∑ f ∈ F, ang f v
          ≤ ∑ _ ∈ S \ E3, (2 * Real.pi) :=
            Finset.sum_le_sum (fun v hv ↦ hBoundAll v (Finset.sdiff_subset hv))
        _ = ((S \ E3).card : ℝ) * (2 * Real.pi) := by simp
        _ = ((S.card - 3 : ℕ) : ℝ) * (2 * Real.pi) := by rw [hcard_diff]
    have hTotal_lt : (F.card : ℝ) * Real.pi < (2 * (S.card : ℝ) - 3) * Real.pi := by
      have hcast : ((S.card - 3 : ℕ) : ℝ) = (S.card : ℝ) - 3 := Nat.cast_sub hScard3
      rw [hcast] at hRest_le
      linarith [hDouble, hSumSplit, hE3_lt, hRest_le]
    have hFlt : (F.card : ℝ) < 2 * (S.card : ℝ) - 3 :=
      (mul_lt_mul_iff_left₀ Real.pi_pos).mp hTotal_lt
    have hFltNat : F.card + 3 < 2 * S.card := by
      have : ((F.card + 3 : ℕ) : ℝ) < ((2 * S.card : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hFne
    subst hFne
    simp

/-- Direct `2 * n` event-buffer capacity corollary (`main.tex:104–116`, Figure `point_lists`):
a 3D lower convex hull on `n` points with distinct `x`-coordinates has at most `2 * n` strict
lower-hull faces (events), so arrays `A` and `B` of size `2 * n` never overflow. -/
public theorem card_lowerHullFaces3D_le_two_mul (S : Finset Point3D)
    (hx : Set.InjOn (fun p : Point3D ↦ p 0) (S : Set Point3D))
    (F : Finset (Point3D × Point3D × Point3D))
    (hF : ∀ f ∈ F, IsLowerHullFace3D (S : Set Point3D) f.1 f.2.1 f.2.2) :
    F.card ≤ 2 * S.card :=
  le_trans (card_lowerHullFaces3D_le S hx F hF) (Nat.sub_le _ _)

end Papers.arxiv_1205_1171

end
