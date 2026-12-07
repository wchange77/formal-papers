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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for 2-Local and 3-Local Maximum Matchings (Section 3)

Formalizes Section 3 of Biniaz, Maheshwari, and Smid (`arXiv:2405.20424`):

* Explicit 6-point 2-local maximum Euclidean matching certifying `μ_2 < 93 / 100`
  (achieved ratio `≈ 0.9162 < 0.93`).
* Explicit 8-point 3-local maximum Euclidean matching certifying `μ_3 < 98 / 100`
  (achieved ratio `≈ 0.9778 < 0.98`; note `main.tex:150` contains a minor typo printing
  `\mu_2` where `\mu_3` is intended, as confirmed by the abstract `main.tex:62` and Section 1.1
  `main.tex:85`).

All distance inequalities are certified via exact integer `⌊100 d⌋` / `⌈100 d⌉` lookup tables
checked by kernel `decide` (no `native_decide`).

## Main results

* `Papers.arxiv_2405_20424.exists_two_local_max_ratio_lt`: explicit 6-point witness with
  `w(M) < (93 / 100) * w(M')`.
* `Papers.arxiv_2405_20424.muRatio_two_lt`: `muRatio 2 < 93 / 100`.
* `Papers.arxiv_2405_20424.exists_three_local_max_ratio_lt`: explicit 8-point witness with
  `w(M) < (98 / 100) * w(M')`.
* `Papers.arxiv_2405_20424.muRatio_three_lt`: `muRatio 3 < 98 / 100`.
-/

public section

namespace Papers.arxiv_2405_20424

section IntDistCertificates

private lemma dist_bounds_of_int_sq {x₁ y₁ x₂ y₂ : ℤ} {lo hi : ℕ}
    (hlo : lo ^ 2 ≤ 10000 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2).toNat)
    (hhi : 10000 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2).toNat ≤ hi ^ 2) :
    (lo : ℝ) / 100 ≤ dist (mkPt (x₁ : ℝ) (y₁ : ℝ)) (mkPt (x₂ : ℝ) (y₂ : ℝ)) ∧
    dist (mkPt (x₁ : ℝ) (y₁ : ℝ)) (mkPt (x₂ : ℝ) (y₂ : ℝ)) ≤ (hi : ℝ) / 100 := by
  let d : ℝ := dist (mkPt (x₁ : ℝ) (y₁ : ℝ)) (mkPt (x₂ : ℝ) (y₂ : ℝ))
  have hd_nn : 0 ≤ d := dist_nonneg
  have hsq_nonneg : (0 : ℤ) ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by positivity
  have htoNat : (((((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2).toNat : ℕ) : ℤ)) =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := Int.toNat_of_nonneg hsq_nonneg
  have hdsq : d ^ 2 = ((((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2).toNat : ℕ) : ℝ) := by
    have h1 : d ^ 2 = ((x₁ : ℝ) - (x₂ : ℝ)) ^ 2 + ((y₁ : ℝ) - (y₂ : ℝ)) ^ 2 := by
      dsimp [d]
      rw [dist_sq_eq, mkPt_zero, mkPt_zero, mkPt_one, mkPt_one]
    have h2 : (((((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2).toNat : ℕ) : ℝ)) =
        (((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast htoNat
    rw [h1, h2]
    push_cast
    ring
  have hloR : ((lo : ℝ) / 100) ^ 2 ≤ d ^ 2 := by
    have h : ((lo ^ 2 : ℕ) : ℝ) ≤ ((10000 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2).toNat : ℕ) : ℝ) := by
      exact_mod_cast hlo
    push_cast at h
    rw [hdsq]
    linarith
  have hhiR : d ^ 2 ≤ ((hi : ℝ) / 100) ^ 2 := by
    have h : ((10000 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2).toNat : ℕ) : ℝ) ≤ ((hi ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hhi
    push_cast at h
    rw [hdsq]
    linarith
  constructor
  · nlinarith [show (0 : ℝ) ≤ (lo : ℝ) / 100 by positivity]
  · nlinarith [show (0 : ℝ) ≤ (hi : ℝ) / 100 by positivity]

private lemma fin4_fourth_eq (a b c x : Fin 4)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a) (hc0 : c ≠ 0) (hca : c ≠ a) (hcb : c ≠ b)
    (hx0 : x ≠ 0) (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  revert a b c x ha0 hb0 hba hc0 hca hcb hx0 hxa hxb
  decide

private lemma fin6_exhaustive (a b c d e x : Fin 6)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a) (hc0 : c ≠ 0) (hca : c ≠ a) (hcb : c ≠ b)
    (hd0 : d ≠ 0) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (he0 : e ≠ 0) (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d) :
    x = 0 ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  let s : Finset (Fin 6) := {0, a, b, c, d, e}
  have hcard : s.card = 6 := by
    simp only [s]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hed.symm]
    · simp [hdc.symm, hec.symm]
    · simp [hcb.symm, hdb.symm, heb.symm]
    · simp [hba.symm, hca.symm, hda.symm, hea.symm]
    · simp [ha0.symm, hb0.symm, hc0.symm, hd0.symm, he0.symm]
  have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
  have hx : x ∈ s := huniv.symm ▸ Finset.mem_univ x
  simpa [s] using hx

private lemma fin6_sixth_eq (a b c d e x : Fin 6)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a) (hc0 : c ≠ 0) (hca : c ≠ a) (hcb : c ≠ b)
    (hd0 : d ≠ 0) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (he0 : e ≠ 0) (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    (hx0 : x ≠ 0) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) : x = e := by
  rcases fin6_exhaustive a b c d e x ha0 hb0 hba hc0 hca hcb hd0 hda hdb hdc
    he0 hea heb hec hed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hx0 rfl)
  · exact False.elim (hxa rfl)
  · exact False.elim (hxb rfl)
  · exact False.elim (hxc rfl)
  · exact False.elim (hxd rfl)
  · rfl

/-- Every fixed-point-free involution on `Fin 4` is one of the 3 pairings of `{0, 1, 2, 3}`. -/
private lemma sum_fin4_involution {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ i j, w i j = w j i)
    (f : Fin 4 → Fin 4) (hinv : Function.Involutive f) (hne : ∀ i, f i ≠ i) :
    (∑ i : Fin 4, w i (f i) = 2 * (w 0 1 + w 2 3)) ∨
    (∑ i : Fin 4, w i (f i) = 2 * (w 0 2 + w 1 3)) ∨
    (∑ i : Fin 4, w i (f i) = 2 * (w 0 3 + w 1 2)) := by
  have h0 : f 0 ≠ 0 := hne 0
  have h2 : ∀ a b c : Fin 4, f 0 = a → a ≠ 0 → b ≠ 0 → b ≠ a → c ≠ 0 → c ≠ a → c ≠ b →
      (f a = 0 ∧ f b = c ∧ f c = b) := by
    intro a b c hfa ha0 hb0 hba hc0 hca hcb
    have h1 : f a = 0 := by rw [← hfa, hinv 0]
    have hfb0 : f b ≠ 0 := fun h ↦ hba (hinv.injective (h.trans h1.symm))
    have hfba : f b ≠ a := fun h ↦ hb0 (hinv.injective (h.trans hfa.symm))
    have hfbb : f b ≠ b := hne b
    have hfb : f b = c := fin4_fourth_eq a b c (f b) ha0 hb0 hba hc0 hca hcb hfb0 hfba hfbb
    have hfc : f c = b := by rw [← hfb, hinv b]
    exact ⟨h1, hfb, hfc⟩
  match hf0 : f 0 with
  | 0 => exact False.elim (h0 hf0)
  | 1 =>
    left
    obtain ⟨h1, h23, h32⟩ := h2 1 2 3 hf0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    rw [Fin.sum_univ_four, hf0, h1, h23, h32, hw 1 0, hw 3 2]
    ring
  | 2 =>
    right; left
    obtain ⟨h20, h13, h31⟩ := h2 2 1 3 hf0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    rw [Fin.sum_univ_four, hf0, h20, h13, h31, hw 2 0, hw 3 1]
    ring
  | 3 =>
    right; right
    obtain ⟨h30, h12, h21⟩ := h2 3 1 2 hf0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    rw [Fin.sum_univ_four, hf0, h30, h12, h21, hw 3 0, hw 2 1]
    ring

/-- The 15 perfect matchings on `Fin 6` represented as 3 unordered pairs
`(0, a), (b, c), (d, e)`. -/
private def matchingsFin6 : Fin 15 → (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)
  | 0  => ((0, 1), (2, 3), (4, 5))
  | 1  => ((0, 1), (2, 4), (3, 5))
  | 2  => ((0, 1), (2, 5), (3, 4))
  | 3  => ((0, 2), (1, 3), (4, 5))
  | 4  => ((0, 2), (1, 4), (3, 5))
  | 5  => ((0, 2), (1, 5), (3, 4))
  | 6  => ((0, 3), (1, 2), (4, 5))
  | 7  => ((0, 3), (1, 4), (2, 5))
  | 8  => ((0, 3), (1, 5), (2, 4))
  | 9  => ((0, 4), (1, 2), (3, 5))
  | 10 => ((0, 4), (1, 3), (2, 5))
  | 11 => ((0, 4), (1, 5), (2, 3))
  | 12 => ((0, 5), (1, 2), (3, 4))
  | 13 => ((0, 5), (1, 3), (2, 4))
  | 14 => ((0, 5), (1, 4), (2, 3))

/-- Every fixed-point-free involution on `Fin 6` has symmetric edge-sum matching one of the 15
entries of `matchingsFin6` (where index `0` is the canonical pairing `(0,1), (2,3), (4,5)`). -/
private lemma sum_fin6_involution {w : Fin 6 → Fin 6 → ℝ} (hw : ∀ i j, w i j = w j i)
    (f : Fin 6 → Fin 6) (hinv : Function.Involutive f) (hne : ∀ i, f i ≠ i) :
    ∃ idx : Fin 15,
      let t := matchingsFin6 idx
      ∑ i : Fin 6, w i (f i) = 2 * (w t.1.1 t.1.2 + w t.2.1.1 t.2.1.2 + w t.2.2.1 t.2.2.2) := by
  have hstep : ∀ a b c d e : Fin 6,
      f 0 = a → f b = c →
      a ≠ 0 → b ≠ 0 → b ≠ a → c ≠ 0 → c ≠ a → c ≠ b →
      d ≠ 0 → d ≠ a → d ≠ b → d ≠ c →
      e ≠ 0 → e ≠ a → e ≠ b → e ≠ c → e ≠ d →
      f a = 0 ∧ f c = b ∧ f d = e ∧ f e = d := by
    intro a b c d e hfa hbc ha0 hb0 hba hc0 hca hcb hd0 hda hdb hdc he0 hea heb hec hed
    have ha : f a = 0 := by rw [← hfa, hinv 0]
    have hc : f c = b := by rw [← hbc, hinv b]
    have hfd0 : f d ≠ 0 := fun h ↦ hda (hinv.injective (h.trans ha.symm))
    have hfda : f d ≠ a := fun h ↦ hd0 (hinv.injective (h.trans hfa.symm))
    have hfdb : f d ≠ b := fun h ↦ hdc (hinv.injective (h.trans hc.symm))
    have hfdc : f d ≠ c := fun h ↦ hdb (hinv.injective (h.trans hbc.symm))
    have hfdd : f d ≠ d := hne d
    have hd : f d = e := fin6_sixth_eq a b c d e (f d) ha0 hb0 hba hc0 hca hcb hd0 hda hdb hdc
      he0 hea heb hec hed hfd0 hfda hfdb hfdc hfdd
    have he : f e = d := by rw [← hd, hinv d]
    exact ⟨ha, hc, hd, he⟩
  have h0 : f 0 ≠ 0 := hne 0
  have hclose : ∀ (idx : Fin 15) (a b c d e : Fin 6),
      matchingsFin6 idx = ((0, a), (b, c), (d, e)) →
      f 0 = a → f b = c →
      a ≠ 0 → b ≠ 0 → b ≠ a → c ≠ 0 → c ≠ a → c ≠ b →
      d ≠ 0 → d ≠ a → d ≠ b → d ≠ c →
      e ≠ 0 → e ≠ a → e ≠ b → e ≠ c → e ≠ d →
      ∑ i : Fin 6, w i (f i) = 2 * (w 0 a + w b c + w d e) := by
    intro idx a b c d e _ hfa hbc ha0 hb0 hba hc0 hca hcb hd0 hda hdb hdc he0 hea heb hec hed
    obtain ⟨ha, hc, hd, he⟩ := hstep a b c d e hfa hbc ha0 hb0 hba hc0 hca hcb hd0 hda hdb hdc
      he0 hea heb hec hed
    have hperm : ∀ g : Fin 6 → ℝ,
        ∑ i : Fin 6, g i = g 0 + g a + g b + g c + g d + g e := by
      intro g
      let s : Finset (Fin 6) := {0, a, b, c, d, e}
      have hs : s = Finset.univ := by
        ext x
        simp only [s, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        exact fin6_exhaustive a b c d e x ha0 hb0 hba hc0 hca hcb hd0 hda hdb hdc
          he0 hea heb hec hed
      rw [← hs]
      simp only [s]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp [hed.symm]
      · simp [hdc.symm, hec.symm]
      · simp [hcb.symm, hdb.symm, heb.symm]
      · simp [hba.symm, hca.symm, hda.symm, hea.symm]
      · simp [ha0.symm, hb0.symm, hc0.symm, hd0.symm, he0.symm]
    rw [hperm (fun i ↦ w i (f i)), hfa, ha, hbc, hc, hd, he, hw a 0, hw c b, hw e d]
    ring
  match hf0 : f 0 with
  | 0 => exact False.elim (h0 hf0)
  | 1 =>
    match hf2 : f 2 with
    | 0 => exact False.elim ((by decide : (2 : Fin 6) ≠ 1)
        (hinv.injective (by rw [hf2, ← hf0, hinv])))
    | 1 => exact False.elim ((by decide : (2 : Fin 6) ≠ 0) (hinv.injective (hf2.trans hf0.symm)))
    | 2 => exact False.elim (hne 2 hf2)
    | 3 => exact ⟨0, hclose 0 1 2 3 4 5 rfl hf0 hf2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩
    | 4 => exact ⟨1, hclose 1 1 2 4 3 5 rfl hf0 hf2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩
    | 5 => exact ⟨2, hclose 2 1 2 5 3 4 rfl hf0 hf2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩
  | 2 =>
    match hf1 : f 1 with
    | 0 => exact False.elim ((by decide : (1 : Fin 6) ≠ 2)
        (hinv.injective (by rw [hf1, ← hf0, hinv])))
    | 1 => exact False.elim (hne 1 hf1)
    | 2 => exact False.elim ((by decide : (1 : Fin 6) ≠ 0) (hinv.injective (hf1.trans hf0.symm)))
    | 3 => exact ⟨3, hclose 3 2 1 3 4 5 rfl hf0 hf1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩
    | 4 => exact ⟨4, hclose 4 2 1 4 3 5 rfl hf0 hf1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩
    | 5 => exact ⟨5, hclose 5 2 1 5 3 4 rfl hf0 hf1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩
  | 3 =>
    match hf1 : f 1 with
    | 0 => exact False.elim ((by decide : (1 : Fin 6) ≠ 3)
        (hinv.injective (by rw [hf1, ← hf0, hinv])))
    | 1 => exact False.elim (hne 1 hf1)
    | 2 => exact ⟨6, hclose 6 3 1 2 4 5 rfl hf0 hf1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩
    | 3 => exact False.elim ((by decide : (1 : Fin 6) ≠ 0) (hinv.injective (hf1.trans hf0.symm)))
    | 4 => exact ⟨7, hclose 7 3 1 4 2 5 rfl hf0 hf1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩
    | 5 => exact ⟨8, hclose 8 3 1 5 2 4 rfl hf0 hf1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩
  | 4 =>
    match hf1 : f 1 with
    | 0 => exact False.elim ((by decide : (1 : Fin 6) ≠ 4)
        (hinv.injective (by rw [hf1, ← hf0, hinv])))
    | 1 => exact False.elim (hne 1 hf1)
    | 2 => exact ⟨9, hclose 9 4 1 2 3 5 rfl hf0 hf1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    | 3 => exact ⟨10, hclose 10 4 1 3 2 5 rfl hf0 hf1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    | 4 => exact False.elim ((by decide : (1 : Fin 6) ≠ 0) (hinv.injective (hf1.trans hf0.symm)))
    | 5 => exact ⟨11, hclose 11 4 1 5 2 3 rfl hf0 hf1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  | 5 =>
    match hf1 : f 1 with
    | 0 => exact False.elim ((by decide : (1 : Fin 6) ≠ 5)
        (hinv.injective (by rw [hf1, ← hf0, hinv])))
    | 1 => exact False.elim (hne 1 hf1)
    | 2 => exact ⟨12, hclose 12 5 1 2 3 4 rfl hf0 hf1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    | 3 => exact ⟨13, hclose 13 5 1 3 2 4 rfl hf0 hf1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    | 4 => exact ⟨14, hclose 14 5 1 4 2 3 rfl hf0 hf1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    | 5 => exact False.elim ((by decide : (1 : Fin 6) ≠ 0) (hinv.injective (hf1.trans hf0.symm)))

end IntDistCertificates

/-! ### 6-point upper bound `μ_2 < 93 / 100` -/

section UpperBound2

private def coords6 : Fin 6 → ℤ × ℤ
  | 0 => (0, -17)
  | 1 => (2, 7)
  | 2 => (-12, -19)
  | 3 => (46, -69)
  | 4 => (-6, -8)
  | 5 => (-63, -16)

private noncomputable def pts6 (i : Fin 6) : Plane :=
  mkPt ((coords6 i).1 : ℝ) ((coords6 i).2 : ℝ)

private def sqDist6 (i j : Fin 6) : ℕ :=
  (((coords6 i).1 - (coords6 j).1) ^ 2 + ((coords6 i).2 - (coords6 j).2) ^ 2).toNat

private def lo6 : Fin 6 → Fin 6 → ℕ
  | 0, 0 => 0    | 0, 1 => 2408 | 0, 2 => 1216 | 0, 3 => 6942 | 0, 4 => 1081 | 0, 5 => 6300
  | 1, 0 => 2408 | 1, 1 => 0    | 1, 2 => 2952 | 1, 3 => 8781 | 1, 4 => 1700 | 1, 5 => 6894
  | 2, 0 => 1216 | 2, 1 => 2952 | 2, 2 => 0    | 2, 3 => 7657 | 2, 4 => 1252 | 2, 5 => 5108
  | 3, 0 => 6942 | 3, 1 => 8781 | 3, 2 => 7657 | 3, 3 => 0    | 3, 4 => 8015 | 3, 5 => 12120
  | 4, 0 => 1081 | 4, 1 => 1700 | 4, 2 => 1252 | 4, 3 => 8015 | 4, 4 => 0    | 4, 5 => 5755
  | 5, 0 => 6300 | 5, 1 => 6894 | 5, 2 => 5108 | 5, 3 => 12120 | 5, 4 => 5755 | 5, 5 => 0

private def hi6 : Fin 6 → Fin 6 → ℕ
  | 0, 0 => 0    | 0, 1 => 2409 | 0, 2 => 1217 | 0, 3 => 6943 | 0, 4 => 1082 | 0, 5 => 6301
  | 1, 0 => 2409 | 1, 1 => 0    | 1, 2 => 2953 | 1, 3 => 8782 | 1, 4 => 1700 | 1, 5 => 6895
  | 2, 0 => 1217 | 2, 1 => 2953 | 2, 2 => 0    | 2, 3 => 7658 | 2, 4 => 1253 | 2, 5 => 5109
  | 3, 0 => 6943 | 3, 1 => 8782 | 3, 2 => 7658 | 3, 3 => 0    | 3, 4 => 8016 | 3, 5 => 12121
  | 4, 0 => 1082 | 4, 1 => 1700 | 4, 2 => 1253 | 4, 3 => 8016 | 4, 4 => 0    | 4, 5 => 5756
  | 5, 0 => 6301 | 5, 1 => 6895 | 5, 2 => 5109 | 5, 3 => 12121 | 5, 4 => 5756 | 5, 5 => 0

private lemma lo6_hi6_valid :
    ∀ i j : Fin 6, lo6 i j ^ 2 ≤ 10000 * sqDist6 i j ∧ 10000 * sqDist6 i j ≤ hi6 i j ^ 2 := by
  decide

private lemma dist_pts6_bounds (i j : Fin 6) :
    (lo6 i j : ℝ) / 100 ≤ dist (pts6 i) (pts6 j) ∧
    dist (pts6 i) (pts6 j) ≤ (hi6 i j : ℝ) / 100 :=
  dist_bounds_of_int_sq (lo6_hi6_valid i j).1 (lo6_hi6_valid i j).2

private lemma pts6_inj : Function.Injective pts6 := by
  intro i j h
  have h1 := mkPt_inj h
  have h2 : coords6 i = coords6 j := by
    ext
    · exact Int.cast_injective h1.1
    · exact Int.cast_injective h1.2
  have hinj : Function.Injective coords6 := by decide
  exact hinj h2

private def pair6 : Fin 6 → Fin 6
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

private def alt6 : Fin 6 → Fin 6
  | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 0

private def subPairs6 : Fin 3 → Fin 4 → Fin 6
  | 0 => fun | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5
  | 1 => fun | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5
  | 2 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3

private lemma local2_int_cert :
    ∀ k : Fin 3,
      let g := subPairs6 k
      hi6 (g 0) (g 2) + hi6 (g 1) (g 3) ≤ lo6 (g 0) (g 1) + lo6 (g 2) (g 3) ∧
      hi6 (g 0) (g 3) + hi6 (g 1) (g 2) ≤ lo6 (g 0) (g 1) + lo6 (g 2) (g 3) := by
  decide

private lemma ratio2_int_cert :
    100 * (hi6 0 1 + hi6 2 3 + hi6 4 5) < 93 * (lo6 0 5 + lo6 1 2 + lo6 3 4) := by
  decide

/-- **Section 3 (`\label{upper-bounds}`, `main.tex:145-164`), 2-local witness**: There exists a
6-point planar set `P` with a 2-local Euclidean maximum matching `M` and another matching `M'`
such that `w(M) < (93 / 100) * w(M')`. -/
theorem exists_two_local_max_ratio_lt :
    ∃ (P : Finset Plane) (M M' : TauCeti.PerfectMatching P),
      P.card = 6 ∧
      IsKLocalMaxMatching (euclideanWeight P) 2 M ∧
      euclideanMatchingWeight M < (93 / 100 : ℝ) * euclideanMatchingWeight M' := by
  classical
  let P : Finset Plane := Finset.univ.image pts6
  have hPcard : P.card = 6 := by
    rw [Finset.card_image_of_injective _ pts6_inj, Finset.card_fin]
  let e : Fin 6 ≃ P :=
    Equiv.ofBijective (fun i ↦ ⟨pts6 i, Finset.mem_image_of_mem pts6 (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ pts6_inj (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨i, rfl⟩⟩
  have hpair6_inv : Function.Involutive pair6 := fun i ↦ by fin_cases i <;> rfl
  have hpair6_ne : ∀ i, pair6 i ≠ i := by decide
  have halt6_inv : Function.Involutive alt6 := fun i ↦ by fin_cases i <;> rfl
  have halt6_ne : ∀ i, alt6 i ≠ i := by decide
  let M : TauCeti.PerfectMatching P :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun p ↦ e (pair6 (e.symm p)))
      (fun p ↦ by simp [hpair6_inv (e.symm p)])
      (fun p h ↦ hpair6_ne (e.symm p) (e.injective (by simpa using h)))
  let M' : TauCeti.PerfectMatching P :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun p ↦ e (alt6 (e.symm p)))
      (fun p ↦ by simp [halt6_inv (e.symm p)])
      (fun p h ↦ halt6_ne (e.symm p) (e.injective (by simpa using h)))
  have hMval : ∀ i : Fin 6, M.val (e i) = e (pair6 i) := fun i ↦ by
    have h := TauCeti.PerfectMatching.ofInvolutive_apply
      (f := fun p ↦ e (pair6 (e.symm p)))
      (fun p ↦ by simp [hpair6_inv (e.symm p)])
      (fun p h ↦ hpair6_ne (e.symm p) (e.injective (by simpa using h))) (e i)
    simpa [M] using h
  have hM'val : ∀ i : Fin 6, M'.val (e i) = e (alt6 i) := fun i ↦ by
    have h := TauCeti.PerfectMatching.ofInvolutive_apply
      (f := fun p ↦ e (alt6 (e.symm p)))
      (fun p ↦ by simp [halt6_inv (e.symm p)])
      (fun p h ↦ halt6_ne (e.symm p) (e.injective (by simpa using h))) (e i)
    simpa [M'] using h
  refine ⟨P, M, M', hPcard, ?_, ?_⟩
  · rw [isKLocalMaxMatching_iff]
    refine ⟨by rw [Fintype.card_coe, hPcard]; norm_num,
      fun S hS hScard ↦ isGlobalMaxMatching_iff.mpr fun N ↦ ?_⟩
    let T : Finset (Fin 6) := Finset.univ.filter fun i ↦ e i ∈ S
    have hTcard : T.card = 4 := by
      have hbij : T.card = S.card := by
        refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i _ j _ h; exact e.injective h
        · intro x hx; exact ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
            by simp⟩
      omega
    have hTinv : ∀ i ∈ T, pair6 i ∈ T := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hMval i]
      exact (isMatchingInvariant_iff.mp hS) (e i) (Finset.mem_filter.mp hi).2
    have hex_k : ∃ k : Fin 3, T = Finset.univ.image (subPairs6 k) := by
      by_cases h0 : (0 : Fin 6) ∈ T
      · by_cases h2 : (2 : Fin 6) ∈ T
        · refine ⟨2, ?_⟩
          have h1 : (1 : Fin 6) ∈ T := hTinv 0 h0
          have h3 : (3 : Fin 6) ∈ T := hTinv 2 h2
          have hsub : Finset.univ.image (subPairs6 2) ⊆ T := by
            intro x hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            fin_cases j <;> assumption
          have hcard_img : (Finset.univ.image (subPairs6 2)).card = 4 := by decide
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        · refine ⟨1, ?_⟩
          have h1 : (1 : Fin 6) ∈ T := hTinv 0 h0
          have h3 : (3 : Fin 6) ∉ T := fun h ↦ h2 (hTinv 3 h)
          have h4 : (4 : Fin 6) ∈ T := by
            by_contra h4
            have h5 : (5 : Fin 6) ∉ T := fun h ↦ h4 (hTinv 5 h)
            have hsub : T ⊆ ({0, 1} : Finset (Fin 6)) := by
              intro x hx
              fin_cases x <;> simp_all
            have := Finset.card_le_card hsub
            have : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
            omega
          have h5 : (5 : Fin 6) ∈ T := hTinv 4 h4
          have hsub : Finset.univ.image (subPairs6 1) ⊆ T := by
            intro x hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            fin_cases j <;> assumption
          have hcard_img : (Finset.univ.image (subPairs6 1)).card = 4 := by decide
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      · refine ⟨0, ?_⟩
        have h1 : (1 : Fin 6) ∉ T := fun h ↦ h0 (hTinv 1 h)
        have hsub : T ⊆ Finset.univ.image (subPairs6 0) := by
          intro x hx
          have hmem : ∀ y : Fin 6, y ≠ 0 → y ≠ 1 → y ∈ Finset.univ.image (subPairs6 0) := by
            decide
          exact hmem x (fun h ↦ h0 (h ▸ hx)) (fun h ↦ h1 (h ▸ hx))
        have hcard_img : (Finset.univ.image (subPairs6 0)).card = 4 := by decide
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨k, hk⟩ := hex_k
    let g : Fin 4 → Fin 6 := subPairs6 k
    have hg_inj : Function.Injective g := by
      fin_cases k <;> decide
    have hg_pair : ∀ j : Fin 4,
        pair6 (g j) = g (match j with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2) := by
      fin_cases k <;> decide
    let e4 : Fin 4 ≃ S :=
      Equiv.ofBijective
        (fun j ↦ ⟨e (g j), (Finset.mem_filter.mp
          (show g j ∈ T by rw [hk]; exact Finset.mem_image_of_mem g (Finset.mem_univ j))).2⟩)
        ⟨fun i j h ↦ hg_inj (e.injective (congrArg Subtype.val h)), fun ⟨x, hx⟩ ↦ by
          have hxT : e.symm x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩
          rw [hk] at hxT
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxT
          exact ⟨j, Subtype.ext (show e (g j) = x by dsimp [g]; rw [hj, Equiv.apply_symm_apply])⟩⟩
    let f : Fin 4 → Fin 4 := fun j ↦ e4.symm (N.val (e4 j))
    have hf_inv : Function.Involutive f := fun j ↦ by simp [f]
    have hf_ne : ∀ j, f j ≠ j := fun j h ↦
      N.apply_ne (e4 j) (e4.symm.injective (h.trans (e4.symm_apply_apply j).symm))
    have hsumN : ∑ y : S, dist y.1.1 (N.val y).1.1 =
        ∑ j : Fin 4, dist (pts6 (g j)) (pts6 (g (f j))) := by
      rw [← Fintype.sum_equiv e4 (fun j ↦ dist (pts6 (g j)) (pts6 (g (f j)))) _ (fun j ↦ by
        have h1 : (e4 j).1 = e (g j) := rfl
        have h2 : (N.val (e4 j)).1 = e (g (f j)) := by
          have := e4.apply_symm_apply (N.val (e4 j))
          exact congrArg Subtype.val this.symm
        rw [h1, h2]; rfl)]
    have hsumM : ∑ y : S, dist y.1.1 ((restrictMatching M S hS).val y).1.1 =
        2 * (dist (pts6 (g 0)) (pts6 (g 1)) + dist (pts6 (g 2)) (pts6 (g 3))) := by
      rw [← Fintype.sum_equiv e4 (fun j ↦ dist (pts6 (g j)) (M.val (e (g j))).1) _ (fun j ↦ by
        rw [restrictMatching_val]; rfl)]
      simp_rw [hMval, hg_pair]
      rw [Fin.sum_univ_four]
      change dist (pts6 (g 0)) (pts6 (g 1)) + dist (pts6 (g 1)) (pts6 (g 0)) +
        dist (pts6 (g 2)) (pts6 (g 3)) + dist (pts6 (g 3)) (pts6 (g 2)) = _
      rw [dist_comm (pts6 (g 1)), dist_comm (pts6 (g 3))]
      ring
    have hcert := local2_int_cert k
    have hle2 : ∑ j : Fin 4, dist (pts6 (g j)) (pts6 (g (f j))) ≤
        2 * (dist (pts6 (g 0)) (pts6 (g 1)) + dist (pts6 (g 2)) (pts6 (g 3))) := by
      rcases sum_fin4_involution (w := fun i j ↦ dist (pts6 (g i)) (pts6 (g j)))
        (fun _ _ ↦ dist_comm _ _) f hf_inv hf_ne with hcase | hcase | hcase
      · rw [hcase]
      · rw [hcase]
        have b02 := (dist_pts6_bounds (g 0) (g 2)).2
        have b13 := (dist_pts6_bounds (g 1) (g 3)).2
        have b01 := (dist_pts6_bounds (g 0) (g 1)).1
        have b23 := (dist_pts6_bounds (g 2) (g 3)).1
        have hc : ((hi6 (g 0) (g 2) + hi6 (g 1) (g 3) : ℕ) : ℝ) ≤
            ((lo6 (g 0) (g 1) + lo6 (g 2) (g 3) : ℕ) : ℝ) := by exact_mod_cast hcert.1
        push_cast at hc
        linarith
      · rw [hcase]
        have b03 := (dist_pts6_bounds (g 0) (g 3)).2
        have b12 := (dist_pts6_bounds (g 1) (g 2)).2
        have b01 := (dist_pts6_bounds (g 0) (g 1)).1
        have b23 := (dist_pts6_bounds (g 2) (g 3)).1
        have hc : ((hi6 (g 0) (g 3) + hi6 (g 1) (g 2) : ℕ) : ℝ) ≤
            ((lo6 (g 0) (g 1) + lo6 (g 2) (g 3) : ℕ) : ℝ) := by exact_mod_cast hcert.2
        push_cast at hc
        linarith
    rw [matchingWeight_eq, matchingWeight_eq]
    simp only [euclideanWeight_eq]
    linarith
  · have hwM : euclideanMatchingWeight M =
        dist (pts6 0) (pts6 1) + dist (pts6 2) (pts6 3) + dist (pts6 4) (pts6 5) := by
      rw [euclideanMatchingWeight_eq, matchingWeight_eq]
      rw [← Fintype.sum_equiv e (fun i ↦ euclideanWeight P (e i) (M.val (e i))) _ (fun _ ↦ rfl)]
      simp_rw [hMval, euclideanWeight_eq]
      rw [Fin.sum_univ_six]
      change (1 / 2 : ℝ) * (dist (pts6 0) (pts6 1) + dist (pts6 1) (pts6 0) +
        dist (pts6 2) (pts6 3) + dist (pts6 3) (pts6 2) +
        dist (pts6 4) (pts6 5) + dist (pts6 5) (pts6 4)) = _
      rw [dist_comm (pts6 1), dist_comm (pts6 3), dist_comm (pts6 5)]
      ring
    have hwM' : euclideanMatchingWeight M' =
        dist (pts6 0) (pts6 5) + dist (pts6 1) (pts6 2) + dist (pts6 3) (pts6 4) := by
      rw [euclideanMatchingWeight_eq, matchingWeight_eq]
      rw [← Fintype.sum_equiv e (fun i ↦ euclideanWeight P (e i) (M'.val (e i))) _ (fun _ ↦ rfl)]
      simp_rw [hM'val, euclideanWeight_eq]
      rw [Fin.sum_univ_six]
      change (1 / 2 : ℝ) * (dist (pts6 0) (pts6 5) + dist (pts6 1) (pts6 2) +
        dist (pts6 2) (pts6 1) + dist (pts6 3) (pts6 4) +
        dist (pts6 4) (pts6 3) + dist (pts6 5) (pts6 0)) = _
      rw [dist_comm (pts6 2), dist_comm (pts6 4), dist_comm (pts6 5)]
      ring
    have b01 := (dist_pts6_bounds 0 1).2
    have b23 := (dist_pts6_bounds 2 3).2
    have b45 := (dist_pts6_bounds 4 5).2
    have b05 := (dist_pts6_bounds 0 5).1
    have b12 := (dist_pts6_bounds 1 2).1
    have b34 := (dist_pts6_bounds 3 4).1
    have hrat : ((100 * (hi6 0 1 + hi6 2 3 + hi6 4 5) : ℕ) : ℝ) <
        ((93 * (lo6 0 5 + lo6 1 2 + lo6 3 4) : ℕ) : ℝ) := by exact_mod_cast ratio2_int_cert
    push_cast at hrat
    rw [hwM, hwM']
    linarith

/-- **Section 3 (`\label{upper-bounds}`, `main.tex:62, 85, 148`)**: Upper bound `μ_2 < 93 / 100`. -/
theorem muRatio_two_lt : muRatio 2 < 93 / 100 := by
  obtain ⟨P, M, M', hcard, hM, hlt⟩ := exists_two_local_max_ratio_lt
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  exact muRatio_lt_of_witness hne M M' hM hlt (by norm_num)

end UpperBound2

/-! ### 8-point upper bound `μ_3 < 98 / 100` -/

section UpperBound3

private def coords8 : Fin 8 → ℤ × ℤ
  | 0 => (-11, -55)
  | 1 => (-5, 5)
  | 2 => (-77, 34)
  | 3 => (13, -36)
  | 4 => (-39, 53)
  | 5 => (-11, -16)
  | 6 => (41, 37)
  | 7 => (-14, 8)

private noncomputable def pts8 (i : Fin 8) : Plane :=
  mkPt ((coords8 i).1 : ℝ) ((coords8 i).2 : ℝ)

private def sqDist8 (i j : Fin 8) : ℕ :=
  (((coords8 i).1 - (coords8 j).1) ^ 2 + ((coords8 i).2 - (coords8 j).2) ^ 2).toNat

private def lo8 : Fin 8 → Fin 8 → ℕ
  | 0, 0 => 0     | 0, 1 => 6029  | 0, 2 => 11080 | 0, 3 => 3061
  | 0, 4 => 11157 | 0, 5 => 3900  | 0, 6 => 10567 | 0, 7 => 6307
  | 1, 0 => 6029  | 1, 1 => 0     | 1, 2 => 7762  | 1, 3 => 4477
  | 1, 4 => 5882  | 1, 5 => 2184  | 1, 6 => 5603  | 1, 7 => 948
  | 2, 0 => 11080 | 2, 1 => 7762  | 2, 2 => 0     | 2, 3 => 11401
  | 2, 4 => 4248  | 2, 5 => 8280  | 2, 6 => 11803 | 2, 7 => 6815
  | 3, 0 => 3061  | 3, 1 => 4477  | 3, 2 => 11401 | 3, 3 => 0
  | 3, 4 => 10307 | 3, 5 => 3124  | 3, 6 => 7818  | 3, 7 => 5162
  | 4, 0 => 11157 | 4, 1 => 5882  | 4, 2 => 4248  | 4, 3 => 10307
  | 4, 4 => 0     | 4, 5 => 7446  | 4, 6 => 8158  | 4, 7 => 5147
  | 5, 0 => 3900  | 5, 1 => 2184  | 5, 2 => 8280  | 5, 3 => 3124
  | 5, 4 => 7446  | 5, 5 => 0     | 5, 6 => 7424  | 5, 7 => 2418
  | 6, 0 => 10567 | 6, 1 => 5603  | 6, 2 => 11803 | 6, 3 => 7818
  | 6, 4 => 8158  | 6, 5 => 7424  | 6, 6 => 0     | 6, 7 => 6217
  | 7, 0 => 6307  | 7, 1 => 948   | 7, 2 => 6815  | 7, 3 => 5162
  | 7, 4 => 5147  | 7, 5 => 2418  | 7, 6 => 6217  | 7, 7 => 0

private def hi8 : Fin 8 → Fin 8 → ℕ
  | 0, 0 => 0     | 0, 1 => 6030  | 0, 2 => 11081 | 0, 3 => 3062
  | 0, 4 => 11158 | 0, 5 => 3900  | 0, 6 => 10568 | 0, 7 => 6308
  | 1, 0 => 6030  | 1, 1 => 0     | 1, 2 => 7763  | 1, 3 => 4478
  | 1, 4 => 5883  | 1, 5 => 2185  | 1, 6 => 5604  | 1, 7 => 949
  | 2, 0 => 11081 | 2, 1 => 7763  | 2, 2 => 0     | 2, 3 => 11402
  | 2, 4 => 4249  | 2, 5 => 8281  | 2, 6 => 11804 | 2, 7 => 6816
  | 3, 0 => 3062  | 3, 1 => 4478  | 3, 2 => 11402 | 3, 3 => 0
  | 3, 4 => 10308 | 3, 5 => 3125  | 3, 6 => 7819  | 3, 7 => 5163
  | 4, 0 => 11158 | 4, 1 => 5883  | 4, 2 => 4249  | 4, 3 => 10308
  | 4, 4 => 0     | 4, 5 => 7447  | 4, 6 => 8159  | 4, 7 => 5148
  | 5, 0 => 3900  | 5, 1 => 2185  | 5, 2 => 8281  | 5, 3 => 3125
  | 5, 4 => 7447  | 5, 5 => 0     | 5, 6 => 7425  | 5, 7 => 2419
  | 6, 0 => 10568 | 6, 1 => 5604  | 6, 2 => 11804 | 6, 3 => 7819
  | 6, 4 => 8159  | 6, 5 => 7425  | 6, 6 => 0     | 6, 7 => 6218
  | 7, 0 => 6308  | 7, 1 => 949   | 7, 2 => 6816  | 7, 3 => 5163
  | 7, 4 => 5148  | 7, 5 => 2419  | 7, 6 => 6218  | 7, 7 => 0

private lemma lo8_hi8_valid :
    ∀ i j : Fin 8, lo8 i j ^ 2 ≤ 10000 * sqDist8 i j ∧ 10000 * sqDist8 i j ≤ hi8 i j ^ 2 := by
  decide

private lemma dist_pts8_bounds (i j : Fin 8) :
    (lo8 i j : ℝ) / 100 ≤ dist (pts8 i) (pts8 j) ∧
    dist (pts8 i) (pts8 j) ≤ (hi8 i j : ℝ) / 100 :=
  dist_bounds_of_int_sq (lo8_hi8_valid i j).1 (lo8_hi8_valid i j).2

private lemma pts8_inj : Function.Injective pts8 := by
  intro i j h
  have h1 := mkPt_inj h
  have h2 : coords8 i = coords8 j := by
    ext
    · exact Int.cast_injective h1.1
    · exact Int.cast_injective h1.2
  have hinj : Function.Injective coords8 := by decide
  exact hinj h2

private def pair8 : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

private def alt8 : Fin 8 → Fin 8
  | 0 => 7 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5 | 7 => 0

private def subPairs8 : Fin 4 → Fin 6 → Fin 8
  | 0 => fun | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7
  | 1 => fun | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7
  | 2 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 6 | 5 => 7
  | 3 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5

private lemma local3_int_cert :
    ∀ (k : Fin 4) (idx : Fin 15),
      idx ≠ 0 →
      let g := subPairs8 k
      let t := matchingsFin6 idx
      hi8 (g t.1.1) (g t.1.2) + hi8 (g t.2.1.1) (g t.2.1.2) + hi8 (g t.2.2.1) (g t.2.2.2) ≤
        lo8 (g 0) (g 1) + lo8 (g 2) (g 3) + lo8 (g 4) (g 5) := by
  decide

private lemma ratio3_int_cert :
    100 * (hi8 0 1 + hi8 2 3 + hi8 4 5 + hi8 6 7) <
      98 * (lo8 0 7 + lo8 1 2 + lo8 3 4 + lo8 5 6) := by
  decide

/-- **Section 3 (`\label{upper-bounds}`, `main.tex:145-164`), 3-local witness**: There exists an
8-point planar set `P` with a 3-local Euclidean maximum matching `M` and another matching `M'`
such that `w(M) < (98 / 100) * w(M')`. -/
theorem exists_three_local_max_ratio_lt :
    ∃ (P : Finset Plane) (M M' : TauCeti.PerfectMatching P),
      P.card = 8 ∧
      IsKLocalMaxMatching (euclideanWeight P) 3 M ∧
      euclideanMatchingWeight M < (98 / 100 : ℝ) * euclideanMatchingWeight M' := by
  classical
  let P : Finset Plane := Finset.univ.image pts8
  have hPcard : P.card = 8 := by
    rw [Finset.card_image_of_injective _ pts8_inj, Finset.card_fin]
  let e : Fin 8 ≃ P :=
    Equiv.ofBijective (fun i ↦ ⟨pts8 i, Finset.mem_image_of_mem pts8 (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ pts8_inj (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨i, rfl⟩⟩
  have hpair8_inv : Function.Involutive pair8 := fun i ↦ by fin_cases i <;> rfl
  have hpair8_ne : ∀ i, pair8 i ≠ i := by decide
  have halt8_inv : Function.Involutive alt8 := fun i ↦ by fin_cases i <;> rfl
  have halt8_ne : ∀ i, alt8 i ≠ i := by decide
  let M : TauCeti.PerfectMatching P :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun p ↦ e (pair8 (e.symm p)))
      (fun p ↦ by simp [hpair8_inv (e.symm p)])
      (fun p h ↦ hpair8_ne (e.symm p) (e.injective (by simpa using h)))
  let M' : TauCeti.PerfectMatching P :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun p ↦ e (alt8 (e.symm p)))
      (fun p ↦ by simp [halt8_inv (e.symm p)])
      (fun p h ↦ halt8_ne (e.symm p) (e.injective (by simpa using h)))
  have hMval : ∀ i : Fin 8, M.val (e i) = e (pair8 i) := fun i ↦ by
    have h := TauCeti.PerfectMatching.ofInvolutive_apply
      (f := fun p ↦ e (pair8 (e.symm p)))
      (fun p ↦ by simp [hpair8_inv (e.symm p)])
      (fun p h ↦ hpair8_ne (e.symm p) (e.injective (by simpa using h))) (e i)
    simpa [M] using h
  have hM'val : ∀ i : Fin 8, M'.val (e i) = e (alt8 i) := fun i ↦ by
    have h := TauCeti.PerfectMatching.ofInvolutive_apply
      (f := fun p ↦ e (alt8 (e.symm p)))
      (fun p ↦ by simp [halt8_inv (e.symm p)])
      (fun p h ↦ halt8_ne (e.symm p) (e.injective (by simpa using h))) (e i)
    simpa [M'] using h
  refine ⟨P, M, M', hPcard, ?_, ?_⟩
  · rw [isKLocalMaxMatching_iff]
    refine ⟨by rw [Fintype.card_coe, hPcard]; norm_num,
      fun S hS hScard ↦ isGlobalMaxMatching_iff.mpr fun N ↦ ?_⟩
    let T : Finset (Fin 8) := Finset.univ.filter fun i ↦ e i ∈ S
    have hTcard : T.card = 6 := by
      have hbij : T.card = S.card := by
        refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i _ j _ h; exact e.injective h
        · intro x hx; exact ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
            by simp⟩
      omega
    have hTinv : ∀ i ∈ T, pair8 i ∈ T := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hMval i]
      exact (isMatchingInvariant_iff.mp hS) (e i) (Finset.mem_filter.mp hi).2
    have hex_k : ∃ k : Fin 4, T = Finset.univ.image (subPairs8 k) := by
      by_cases h0 : (0 : Fin 8) ∈ T
      · by_cases h2 : (2 : Fin 8) ∈ T
        · by_cases h4 : (4 : Fin 8) ∈ T
          · refine ⟨3, ?_⟩
            have h1 : (1 : Fin 8) ∈ T := hTinv 0 h0
            have h3 : (3 : Fin 8) ∈ T := hTinv 2 h2
            have h5 : (5 : Fin 8) ∈ T := hTinv 4 h4
            have hsub : Finset.univ.image (subPairs8 3) ⊆ T := by
              intro x hx
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
              fin_cases j <;> assumption
            have hcard_img : (Finset.univ.image (subPairs8 3)).card = 6 := by decide
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          · refine ⟨2, ?_⟩
            have h5 : (5 : Fin 8) ∉ T := fun h ↦ h4 (hTinv 5 h)
            have hsub : T ⊆ Finset.univ.image (subPairs8 2) := by
              intro x hx
              have hmem : ∀ y : Fin 8, y ≠ 4 → y ≠ 5 → y ∈ Finset.univ.image (subPairs8 2) := by
                decide
              exact hmem x (fun h ↦ h4 (h ▸ hx)) (fun h ↦ h5 (h ▸ hx))
            have hcard_img : (Finset.univ.image (subPairs8 2)).card = 6 := by decide
            exact Finset.eq_of_subset_of_card_le hsub (by omega)
        · refine ⟨1, ?_⟩
          have h3 : (3 : Fin 8) ∉ T := fun h ↦ h2 (hTinv 3 h)
          have hsub : T ⊆ Finset.univ.image (subPairs8 1) := by
            intro x hx
            have hmem : ∀ y : Fin 8, y ≠ 2 → y ≠ 3 → y ∈ Finset.univ.image (subPairs8 1) := by
              decide
            exact hmem x (fun h ↦ h2 (h ▸ hx)) (fun h ↦ h3 (h ▸ hx))
          have hcard_img : (Finset.univ.image (subPairs8 1)).card = 6 := by decide
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
      · refine ⟨0, ?_⟩
        have h1 : (1 : Fin 8) ∉ T := fun h ↦ h0 (hTinv 1 h)
        have hsub : T ⊆ Finset.univ.image (subPairs8 0) := by
          intro x hx
          have hmem : ∀ y : Fin 8, y ≠ 0 → y ≠ 1 → y ∈ Finset.univ.image (subPairs8 0) := by
            decide
          exact hmem x (fun h ↦ h0 (h ▸ hx)) (fun h ↦ h1 (h ▸ hx))
        have hcard_img : (Finset.univ.image (subPairs8 0)).card = 6 := by decide
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨k, hk⟩ := hex_k
    let g : Fin 6 → Fin 8 := subPairs8 k
    have hg_inj : Function.Injective g := by
      fin_cases k <;> decide
    have hg_pair : ∀ j : Fin 6, pair8 (g j) = g (pair6 j) := by
      fin_cases k <;> decide
    let e6 : Fin 6 ≃ S :=
      Equiv.ofBijective
        (fun j ↦ ⟨e (g j), (Finset.mem_filter.mp
          (show g j ∈ T by rw [hk]; exact Finset.mem_image_of_mem g (Finset.mem_univ j))).2⟩)
        ⟨fun i j h ↦ hg_inj (e.injective (congrArg Subtype.val h)), fun ⟨x, hx⟩ ↦ by
          have hxT : e.symm x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩
          rw [hk] at hxT
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxT
          exact ⟨j, Subtype.ext (show e (g j) = x by dsimp [g]; rw [hj, Equiv.apply_symm_apply])⟩⟩
    let f : Fin 6 → Fin 6 := fun j ↦ e6.symm (N.val (e6 j))
    have hf_inv : Function.Involutive f := fun j ↦ by simp [f]
    have hf_ne : ∀ j, f j ≠ j := fun j h ↦
      N.apply_ne (e6 j) (e6.symm.injective (h.trans (e6.symm_apply_apply j).symm))
    have hsumN : ∑ y : S, dist y.1.1 (N.val y).1.1 =
        ∑ j : Fin 6, dist (pts8 (g j)) (pts8 (g (f j))) := by
      rw [← Fintype.sum_equiv e6 (fun j ↦ dist (pts8 (g j)) (pts8 (g (f j)))) _ (fun j ↦ by
        have h1 : (e6 j).1 = e (g j) := rfl
        have h2 : (N.val (e6 j)).1 = e (g (f j)) := by
          have := e6.apply_symm_apply (N.val (e6 j))
          exact congrArg Subtype.val this.symm
        rw [h1, h2]; rfl)]
    have hsumM : ∑ y : S, dist y.1.1 ((restrictMatching M S hS).val y).1.1 =
        2 * (dist (pts8 (g 0)) (pts8 (g 1)) + dist (pts8 (g 2)) (pts8 (g 3)) +
          dist (pts8 (g 4)) (pts8 (g 5))) := by
      rw [← Fintype.sum_equiv e6 (fun j ↦ dist (pts8 (g j)) (M.val (e (g j))).1) _ (fun j ↦ by
        rw [restrictMatching_val]; rfl)]
      simp_rw [hMval, hg_pair]
      rw [Fin.sum_univ_six]
      change dist (pts8 (g 0)) (pts8 (g 1)) + dist (pts8 (g 1)) (pts8 (g 0)) +
        dist (pts8 (g 2)) (pts8 (g 3)) + dist (pts8 (g 3)) (pts8 (g 2)) +
        dist (pts8 (g 4)) (pts8 (g 5)) + dist (pts8 (g 5)) (pts8 (g 4)) = _
      rw [dist_comm (pts8 (g 1)), dist_comm (pts8 (g 3)), dist_comm (pts8 (g 5))]
      ring
    obtain ⟨idx, hidx⟩ := sum_fin6_involution (w := fun i j ↦ dist (pts8 (g i)) (pts8 (g j)))
      (fun _ _ ↦ dist_comm _ _) f hf_inv hf_ne
    have hle3 : ∑ j : Fin 6, dist (pts8 (g j)) (pts8 (g (f j))) ≤
        2 * (dist (pts8 (g 0)) (pts8 (g 1)) + dist (pts8 (g 2)) (pts8 (g 3)) +
          dist (pts8 (g 4)) (pts8 (g 5))) := by
      by_cases h0 : idx = 0
      · subst h0
        simpa [matchingsFin6] using hidx.le
      · rw [hidx]
        let t := matchingsFin6 idx
        have b1 := (dist_pts8_bounds (g t.1.1) (g t.1.2)).2
        have b2 := (dist_pts8_bounds (g t.2.1.1) (g t.2.1.2)).2
        have b3 := (dist_pts8_bounds (g t.2.2.1) (g t.2.2.2)).2
        have l1 := (dist_pts8_bounds (g 0) (g 1)).1
        have l2 := (dist_pts8_bounds (g 2) (g 3)).1
        have l3 := (dist_pts8_bounds (g 4) (g 5)).1
        have hc : ((hi8 (g t.1.1) (g t.1.2) + hi8 (g t.2.1.1) (g t.2.1.2) +
            hi8 (g t.2.2.1) (g t.2.2.2) : ℕ) : ℝ) ≤
            ((lo8 (g 0) (g 1) + lo8 (g 2) (g 3) + lo8 (g 4) (g 5) : ℕ) : ℝ) := by
          exact_mod_cast local3_int_cert k idx h0
        push_cast at hc
        linarith
    rw [matchingWeight_eq, matchingWeight_eq]
    simp only [euclideanWeight_eq]
    linarith
  · have hwM : euclideanMatchingWeight M =
        dist (pts8 0) (pts8 1) + dist (pts8 2) (pts8 3) +
        dist (pts8 4) (pts8 5) + dist (pts8 6) (pts8 7) := by
      rw [euclideanMatchingWeight_eq, matchingWeight_eq]
      rw [← Fintype.sum_equiv e (fun i ↦ euclideanWeight P (e i) (M.val (e i))) _ (fun _ ↦ rfl)]
      simp_rw [hMval, euclideanWeight_eq]
      rw [Fin.sum_univ_eight]
      change (1 / 2 : ℝ) * (dist (pts8 0) (pts8 1) + dist (pts8 1) (pts8 0) +
        dist (pts8 2) (pts8 3) + dist (pts8 3) (pts8 2) +
        dist (pts8 4) (pts8 5) + dist (pts8 5) (pts8 4) +
        dist (pts8 6) (pts8 7) + dist (pts8 7) (pts8 6)) = _
      rw [dist_comm (pts8 1), dist_comm (pts8 3), dist_comm (pts8 5), dist_comm (pts8 7)]
      ring
    have hwM' : euclideanMatchingWeight M' =
        dist (pts8 0) (pts8 7) + dist (pts8 1) (pts8 2) +
        dist (pts8 3) (pts8 4) + dist (pts8 5) (pts8 6) := by
      rw [euclideanMatchingWeight_eq, matchingWeight_eq]
      rw [← Fintype.sum_equiv e (fun i ↦ euclideanWeight P (e i) (M'.val (e i))) _ (fun _ ↦ rfl)]
      simp_rw [hM'val, euclideanWeight_eq]
      rw [Fin.sum_univ_eight]
      change (1 / 2 : ℝ) * (dist (pts8 0) (pts8 7) + dist (pts8 1) (pts8 2) +
        dist (pts8 2) (pts8 1) + dist (pts8 3) (pts8 4) +
        dist (pts8 4) (pts8 3) + dist (pts8 5) (pts8 6) +
        dist (pts8 6) (pts8 5) + dist (pts8 7) (pts8 0)) = _
      rw [dist_comm (pts8 2), dist_comm (pts8 4), dist_comm (pts8 6), dist_comm (pts8 7)]
      ring
    have b01 := (dist_pts8_bounds 0 1).2
    have b23 := (dist_pts8_bounds 2 3).2
    have b45 := (dist_pts8_bounds 4 5).2
    have b67 := (dist_pts8_bounds 6 7).2
    have b07 := (dist_pts8_bounds 0 7).1
    have b12 := (dist_pts8_bounds 1 2).1
    have b34 := (dist_pts8_bounds 3 4).1
    have b56 := (dist_pts8_bounds 5 6).1
    have hrat : ((100 * (hi8 0 1 + hi8 2 3 + hi8 4 5 + hi8 6 7) : ℕ) : ℝ) <
        ((98 * (lo8 0 7 + lo8 1 2 + lo8 3 4 + lo8 5 6) : ℕ) : ℝ) := by
      exact_mod_cast ratio3_int_cert
    push_cast at hrat
    rw [hwM, hwM']
    linarith

/-- **Section 3 (`\label{upper-bounds}`, `main.tex:62, 85, 150`)**: Upper bound `μ_3 < 98 / 100`. -/
theorem muRatio_three_lt : muRatio 3 < 98 / 100 := by
  obtain ⟨P, M, M', hcard, hM, hlt⟩ := exists_three_local_max_ratio_lt
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  exact muRatio_lt_of_witness hne M M' hM hlt (by norm_num)

end UpperBound3

end Papers.arxiv_2405_20424
