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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded Ratio for `k`-Local Minimum Matchings (Section 7)

Formalizes the remark in Section 7 (`Discussion`, `main.tex:429`) of Biniaz, Maheshwari, and
Smid (`arXiv:2405.20424`): unlike maximum matchings, for every fixed `k ≥ 2` and every `C : ℝ`,
there exists a finite planar point set `P` with a `k`-local minimum Euclidean matching `M` and a
global minimum Euclidean matching `M*` satisfying `C * w(M*) < w(M)`.

## Main results

* `Papers.arxiv_2405_20424.exists_k_local_min_ratio_gt`: for every `k ≥ 2` and `C : ℝ`, there
  exist a finite planar point set `P`, a `k`-local minimum matching `M`, and a global minimum
  matching `M*` with `C * w(M*) < w(M)`.
-/

public section

namespace Papers.arxiv_2405_20424

section CircleMinHelpers

private lemma dist_circle_eq (α β : ℝ) :
    dist (mkPt (Real.cos α) (Real.sin α)) (mkPt (Real.cos β) (Real.sin β)) =
      2 * |Real.sin ((α - β) / 2)| := by
  have hsq : dist (mkPt (Real.cos α) (Real.sin α)) (mkPt (Real.cos β) (Real.sin β)) ^ 2 =
      (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
    rw [dist_sq_eq, mkPt_zero, mkPt_zero, mkPt_one, mkPt_one, mul_pow, sq_abs]
    have hcos : Real.cos (α - β) = Real.cos α * Real.cos β + Real.sin α * Real.sin β :=
      Real.cos_sub α β
    have hhalf : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
      have h := Real.cos_two_mul' ((α - β) / 2)
      have h2 : 2 * ((α - β) / 2) = α - β := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq ((α - β) / 2)
      linarith
    have hsc1 := Real.sin_sq_add_cos_sq α
    have hsc2 := Real.sin_sq_add_cos_sq β
    nlinarith
  have hnn1 : 0 ≤ dist (mkPt (Real.cos α) (Real.sin α)) (mkPt (Real.cos β) (Real.sin β)) :=
    dist_nonneg
  have hnn2 : 0 ≤ 2 * |Real.sin ((α - β) / 2)| := by positivity
  nlinarith

private lemma sin_ge_sub_cube {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · exact (Real.sin_gt_sub_cube hpos).le

private lemma two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x := by
  have h := Real.mul_le_sin hx0 hx1
  linarith

/-- Circle arc distance in `[0, π]` between two angles in `[0, 2π)`. -/
private noncomputable def arcDist (a b : ℝ) : ℝ :=
  min |a - b| (2 * Real.pi - |a - b|)

private lemma abs_sin_eq_sin_abs_of_le_pi {x : ℝ} (hx : |x| ≤ Real.pi) :
    |Real.sin x| = Real.sin |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
      (by rwa [abs_of_nonneg h] at hx))]
  · have hpos : 0 ≤ -x := by linarith
    have hle : -x ≤ Real.pi := by rwa [abs_of_neg h] at hx
    have hsn : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
    rw [abs_of_neg h, ← abs_neg (Real.sin x), ← Real.sin_neg, abs_of_nonneg hsn]

private lemma dist_circle_eq_arcDist {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 2 * Real.pi) (hβ0 : 0 ≤ β) (hβ1 : β < 2 * Real.pi) :
    dist (mkPt (Real.cos α) (Real.sin α)) (mkPt (Real.cos β) (Real.sin β)) =
      2 * Real.sin (arcDist α β / 2) := by
  rw [dist_circle_eq]
  have h2 : |α - β| ≤ 2 * Real.pi := by rw [abs_le]; constructor <;> linarith
  have hhalf_le : |(α - β) / 2| ≤ Real.pi := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [abs_sin_eq_sin_abs_of_le_pi hhalf_le, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  by_cases hpi : |α - β| ≤ Real.pi
  · have hmin : arcDist α β = |α - β| := min_eq_left (by linarith)
    rw [hmin]
  · push Not at hpi
    have hmin : arcDist α β = 2 * Real.pi - |α - β| := min_eq_right (by linarith)
    rw [hmin]
    have hrew : (2 * Real.pi - |α - β|) / 2 = Real.pi - |α - β| / 2 := by ring
    rw [hrew, Real.sin_pi_sub]

/-- 1D parity-crossing lemma for a strictly increasing sequence `x : Fin (2 * k) → ℝ` and a
perfect matching `f : Fin (2 * k) → Fin (2 * k)`: either `f` is the adjacent pairing
`2j ↔ 2j + 1`, or `∑ i, |x i - x (f i)|` exceeds `2 * ∑ j, (x (2j+1) - x (2j))` by at least
`4 * g`, where `g` lower-bounds every odd-to-even gap `x (2j+2) - x (2j+1)`. -/
private lemma oneD_matching_gap_bound {k : ℕ} (x : Fin (2 * k) → ℝ)
    (hx : StrictMono x) (f : Fin (2 * k) → Fin (2 * k))
    (hinv : Function.Involutive f) (hne : ∀ i, f i ≠ i) {g : ℝ}
    (hg : ∀ i : Fin (2 * k - 1), i.1 % 2 = 1 → g ≤ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) :
    (∀ i : Fin (2 * k), f i = ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1,
        by have := i.2; split_ifs <;> omega⟩) ∨
      2 * (∑ j : Fin k, (x ⟨2 * j.1 + 1, by omega⟩ - x ⟨2 * j.1, by omega⟩)) + 4 * g ≤
        ∑ i : Fin (2 * k), |x i - x (f i)| := by
  classical
  by_cases hstd : ∀ i : Fin (2 * k),
      f i = ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by have := i.2; split_ifs <;> omega⟩
  · exact Or.inl hstd
  · right
    let crosses (i : Fin (2 * k)) (t : Fin (2 * k - 1)) : Prop :=
      (i.1 ≤ t.1 ∧ t.1 < (f i).1) ∨ ((f i).1 ≤ t.1 ∧ t.1 < i.1)
    let gap (t : Fin (2 * k - 1)) : ℝ := x ⟨t.1 + 1, by omega⟩ - x ⟨t.1, by omega⟩
    have hgap_nonneg : ∀ t, 0 ≤ gap t := fun t ↦ by
      dsimp [gap]
      exact sub_nonneg.mpr (hx.monotone (by change t.1 ≤ t.1 + 1; omega))
    have htele : ∀ a b : Fin (2 * k), a.1 ≤ b.1 →
        x b - x a = ∑ t : Fin (2 * k - 1), if a.1 ≤ t.1 ∧ t.1 < b.1 then gap t else 0 := by
      intro a b hab
      have haux : ∀ m : ℕ, a.1 ≤ m → (hm : m < 2 * k) →
          x ⟨m, hm⟩ - x a =
            ∑ t : Fin (2 * k - 1), if a.1 ≤ t.1 ∧ t.1 < m then gap t else 0 := by
        intro m
        induction m with
        | zero =>
          intro ham hm
          have haeq : (⟨0, hm⟩ : Fin (2 * k)) = a := Fin.ext (by change 0 = a.1; omega)
          rw [haeq, sub_self]
          symm
          exact Finset.sum_eq_zero fun t _ ↦ by simp
        | succ m ih =>
          intro ham hm
          by_cases hlt : a.1 ≤ m
          · have hprev := ih hlt (by omega)
            let tm : Fin (2 * k - 1) := ⟨m, by omega⟩
            have hpt : ∀ t : Fin (2 * k - 1),
                (if a.1 ≤ t.1 ∧ t.1 < m + 1 then gap t else 0) =
                (if a.1 ≤ t.1 ∧ t.1 < m then gap t else 0) +
                  (if t = tm then gap tm else 0) := by
              intro t
              by_cases htm : t = tm
              · subst htm
                have h1a : a.1 ≤ tm.1 := hlt
                have h1b : tm.1 < m + 1 := by dsimp [tm]; omega
                have h2b : ¬ tm.1 < m := by dsimp [tm]; omega
                simp [h1a, h1b, h2b]
              · have hne_val : t.1 ≠ m := fun h ↦ htm (Fin.ext h)
                have hiff : (a.1 ≤ t.1 ∧ t.1 < m + 1) ↔ (a.1 ≤ t.1 ∧ t.1 < m) := by omega
                by_cases ha : a.1 ≤ t.1 ∧ t.1 < m
                · have ha' : a.1 ≤ t.1 ∧ t.1 < m + 1 := hiff.mpr ha
                  simp only [htm, ha, ha', ↓reduceIte, add_zero]
                · have ha' : ¬ (a.1 ≤ t.1 ∧ t.1 < m + 1) := fun h ↦ ha (hiff.mp h)
                  simp only [htm, ha, ha', ↓reduceIte, add_zero]
            have hdiff : (∑ t : Fin (2 * k - 1),
                if a.1 ≤ t.1 ∧ t.1 < m + 1 then gap t else 0) =
                (∑ t : Fin (2 * k - 1), if a.1 ≤ t.1 ∧ t.1 < m then gap t else 0) + gap tm := by
              simp_rw [hpt]
              rw [Finset.sum_add_distrib]
              simp
            rw [hdiff, ← hprev]
            dsimp [gap, tm]
            ring
          · have haeq : (⟨m + 1, hm⟩ : Fin (2 * k)) = a := Fin.ext (by change m + 1 = a.1; omega)
            rw [haeq, sub_self]
            symm
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            have hfalse : ¬ (a.1 ≤ t.1 ∧ t.1 < m + 1) := by omega
            rw [ite_eq_right_iff]; intro h; exact (hfalse h).elim
      simpa using haux b.1 hab b.2
    have habs_eq : ∀ i : Fin (2 * k),
        |x i - x (f i)| = ∑ t : Fin (2 * k - 1), if crosses i t then gap t else 0 := by
      intro i
      rcases lt_or_gt_of_ne (hne i) with hlt | hgt
      · have hval : (f i).1 < i.1 := hlt
        have hpos : 0 ≤ x i - x (f i) := sub_nonneg.mpr (hx.monotone hval.le)
        rw [abs_of_nonneg hpos, htele (f i) i hval.le]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hiff : ((f i).1 ≤ t.1 ∧ t.1 < i.1) ↔ crosses i t :=
          ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ by omega) id⟩
        simp [hiff]
      · have hval : i.1 < (f i).1 := hgt
        have hneg : x i - x (f i) ≤ 0 := sub_nonpos.mpr (hx.monotone hval.le)
        rw [abs_of_nonpos hneg, neg_sub, htele i (f i) hval.le]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hiff : (i.1 ≤ t.1 ∧ t.1 < (f i).1) ↔ crosses i t :=
          ⟨Or.inl, fun h ↦ h.elim id (fun h' ↦ by omega)⟩
        simp [hiff]
    let C (t : Fin (2 * k - 1)) : Finset (Fin (2 * k)) := Finset.univ.filter fun i ↦ crosses i t
    have hsum_swap : ∑ i : Fin (2 * k), |x i - x (f i)| =
        ∑ t : Fin (2 * k - 1), ((C t).card : ℝ) * gap t := by
      simp_rw [habs_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    let L (t : Fin (2 * k - 1)) : Finset (Fin (2 * k)) :=
      Finset.univ.filter fun i ↦ i.1 ≤ t.1 ∧ t.1 < (f i).1
    have hCcard : ∀ t, (C t).card = 2 * (L t).card := by
      intro t
      let R : Finset (Fin (2 * k)) := Finset.univ.filter fun i ↦ (f i).1 ≤ t.1 ∧ t.1 < i.1
      have hdisj : Disjoint (L t) R := by
        rw [Finset.disjoint_left]
        intro i hiL hiR
        have h1 := (Finset.mem_filter.mp hiL).2
        have h2 := (Finset.mem_filter.mp hiR).2
        omega
      have hunion : L t ∪ R = C t := by ext i; simp [L, R, C, crosses]
      have hReq : R.card = (L t).card := by
        refine Finset.card_bij (fun i _ ↦ f i) ?_ ?_ ?_
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, by rw [hinv i]; exact h.2⟩
        · intro i _ j _ h; exact hinv.injective h
        · intro j hj
          have h := (Finset.mem_filter.mp hj).2
          exact ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv j]; exact h.1, h.2⟩,
            hinv j⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hReq]; omega
    have hL_parity : ∀ t : Fin (2 * k - 1), Even (t.1 + 1 - (L t).card) ∧ (L t).card ≤ t.1 + 1 := by
      intro t
      let P_le : Finset (Fin (2 * k)) := Finset.univ.filter fun i ↦ i.1 ≤ t.1
      let S_in : Finset (Fin (2 * k)) := Finset.univ.filter fun i ↦ i.1 ≤ t.1 ∧ (f i).1 ≤ t.1
      have hPcard : P_le.card = t.1 + 1 := by
        conv_rhs => rw [← Finset.card_fin (t.1 + 1)]
        refine Finset.card_bij
          (fun (i : Fin (2 * k)) (hi : i ∈ P_le) ↦
            (⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (t.1 + 1))) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i _ j _ h; exact Fin.ext (congrArg (Fin.val : Fin (t.1 + 1) → ℕ) h)
        · intro m _
          exact ⟨⟨m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change m.1 ≤ t.1; omega⟩, rfl⟩
      have hdisj : Disjoint S_in (L t) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      have hunion : S_in ∪ L t = P_le := by
        ext i
        simp only [S_in, L, P_le, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hsum_card : S_in.card + (L t).card = t.1 + 1 := by
        have h1 := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, hPcard] at h1
        exact h1
      let Mf : TauCeti.PerfectMatching (Fin (2 * k)) :=
        TauCeti.PerfectMatching.ofInvolutive hinv hne
      have hSinv : IsMatchingInvariant Mf S_in := by
        rw [isMatchingInvariant_iff]
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        have hMf : Mf.val i = f i := TauCeti.PerfectMatching.ofInvolutive_apply hinv hne i
        rw [hMf]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2, by rw [hinv i]; exact h.1⟩
      have hev : Even S_in.card := even_card_of_isMatchingInvariant Mf hSinv
      have hsub : t.1 + 1 - (L t).card = S_in.card := by omega
      exact ⟨hsub ▸ hev, by omega⟩
    have heven_ge : ∀ t : Fin (2 * k - 1), t.1 % 2 = 0 → 2 ≤ (C t).card := by
      intro t ht
      obtain ⟨⟨r, hr⟩, hle⟩ := hL_parity t
      rw [hCcard t]
      omega
    have hex_odd : ∃ t₀ : Fin (2 * k - 1), t₀.1 % 2 = 1 ∧ 4 ≤ (C t₀).card := by
      by_contra hall
      push Not at hall
      have hLzero : ∀ t : Fin (2 * k - 1), t.1 % 2 = 1 → (L t).card = 0 := by
        intro t ht
        have hlt4 := hall t ht
        rw [hCcard t] at hlt4
        obtain ⟨⟨r, hr⟩, hle⟩ := hL_parity t
        omega
      apply hstd
      intro i
      have hpair_j : ∀ j : ℕ, (hj : 2 * j + 1 < 2 * k) →
          f ⟨2 * j, by omega⟩ = ⟨2 * j + 1, hj⟩ ∧ f ⟨2 * j + 1, hj⟩ = ⟨2 * j, by omega⟩ := by
        intro j hj
        have hup : ∀ v : Fin (2 * k), v.1 ≤ 2 * j + 1 → (f v).1 ≤ 2 * j + 1 := by
          intro v hv
          by_cases hlast : 2 * j + 1 < 2 * k - 1
          · let t : Fin (2 * k - 1) := ⟨2 * j + 1, hlast⟩
            have hz : (L t).card = 0 := hLzero t (by dsimp [t]; omega)
            by_contra hgt
            have hmem : v ∈ L t :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, by dsimp [t]; omega⟩
            have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
            omega
          · have := (f v).2; omega
        have hlo : ∀ v : Fin (2 * k), 2 * j ≤ v.1 → 2 * j ≤ (f v).1 := by
          intro v hv
          by_cases hj0 : j = 0
          · omega
          · let t : Fin (2 * k - 1) := ⟨2 * j - 1, by omega⟩
            have hz : (L t).card = 0 := hLzero t (by dsimp [t]; omega)
            by_contra hlt
            have hmem : f v ∈ L t :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [t]; omega,
                by rw [hinv v]; dsimp [t]; omega⟩
            have hpos := Finset.card_pos.mpr ⟨f v, hmem⟩
            omega
        have h1 := hup ⟨2 * j, by omega⟩ (by change 2 * j ≤ 2 * j + 1; omega)
        have h2 := hlo ⟨2 * j, by omega⟩ (by change 2 * j ≤ 2 * j; omega)
        have hne0 := hne ⟨2 * j, by omega⟩
        have heq0 : f ⟨2 * j, by omega⟩ = ⟨2 * j + 1, hj⟩ := by
          apply Fin.ext
          change (f ⟨2 * j, by omega⟩).1 = 2 * j + 1
          have : (f ⟨2 * j, by omega⟩).1 ≠ 2 * j := fun h ↦ hne0 (Fin.ext h)
          omega
        exact ⟨heq0, by rw [← heq0, hinv]⟩
      by_cases hev : i.1 % 2 = 0
      · have hj : 2 * (i.1 / 2) + 1 < 2 * k := by have := i.2; omega
        have h := (hpair_j (i.1 / 2) hj).1
        have hi : i = ⟨2 * (i.1 / 2), by omega⟩ := Fin.ext (by change i.1 = 2 * (i.1 / 2); omega)
        rw [hi, h]
        apply Fin.ext
        change 2 * (i.1 / 2) + 1 = if (2 * (i.1 / 2)) % 2 = 0 then 2 * (i.1 / 2) + 1 else _
        have hm0 : (2 * (i.1 / 2)) % 2 = 0 := by omega
        simp only [hm0, ↓reduceIte]
      · have hj : 2 * (i.1 / 2) + 1 < 2 * k := by have := i.2; omega
        have h := (hpair_j (i.1 / 2) hj).2
        have hi : i = ⟨2 * (i.1 / 2) + 1, hj⟩ :=
          Fin.ext (by change i.1 = 2 * (i.1 / 2) + 1; omega)
        rw [hi, h]
        apply Fin.ext
        change 2 * (i.1 / 2) =
          if (2 * (i.1 / 2) + 1) % 2 = 0 then _ else (2 * (i.1 / 2) + 1) - 1
        have hm1 : (2 * (i.1 / 2) + 1) % 2 ≠ 0 := by omega
        simp only [hm1, ↓reduceIte]; omega
    obtain ⟨t₀, ht₀_odd, ht₀_ge⟩ := hex_odd
    rw [hsum_swap]
    have hsplit : ∑ t : Fin (2 * k - 1), ((C t).card : ℝ) * gap t ≥
        (∑ t ∈ Finset.univ.filter (fun t : Fin (2 * k - 1) ↦ t.1 % 2 = 0),
          ((C t).card : ℝ) * gap t) + ((C t₀).card : ℝ) * gap t₀ := by
      have ht₀_not : t₀ ∉ Finset.univ.filter (fun t : Fin (2 * k - 1) ↦ t.1 % 2 = 0) := by
        simp [ht₀_odd]
      have hsub : insert t₀ (Finset.univ.filter (fun t : Fin (2 * k - 1) ↦ t.1 % 2 = 0)) ⊆
          Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun t : Fin (2 * k - 1) ↦ ((C t).card : ℝ) * gap t) hsub fun t _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hgap_nonneg t)
      rw [Finset.sum_insert ht₀_not] at hle
      linarith
    have heven_sum : 2 * ∑ j : Fin k, (x ⟨2 * j.1 + 1, by omega⟩ - x ⟨2 * j.1, by omega⟩) ≤
        ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * k - 1) ↦ t.1 % 2 = 0),
          ((C t).card : ℝ) * gap t := by
      rw [Finset.mul_sum]
      let emb : Fin k → Fin (2 * k - 1) := fun j ↦ ⟨2 * j.1, by omega⟩
      have heq_img : Finset.univ.filter (fun t : Fin (2 * k - 1) ↦ t.1 % 2 = 0) =
          Finset.univ.image emb := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        constructor
        · intro ht; exact ⟨⟨t.1 / 2, by omega⟩, Fin.ext (by change 2 * (t.1 / 2) = t.1; omega)⟩
        · rintro ⟨j, rfl⟩; change (2 * j.1) % 2 = 0; omega
      rw [heq_img, Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp [emb] at this; omega))]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hge : (2 : ℝ) ≤ ((C (emb j)).card : ℝ) := by
        exact_mod_cast heven_ge (emb j) (by dsimp [emb]; omega)
      exact mul_le_mul_of_nonneg_right hge (hgap_nonneg (emb j))
    have ht₀_term : 4 * g ≤ ((C t₀).card : ℝ) * gap t₀ := by
      have h1 : (4 : ℝ) ≤ ((C t₀).card : ℝ) := by exact_mod_cast ht₀_ge
      have h2 : g ≤ gap t₀ := hg t₀ ht₀_odd
      nlinarith [hgap_nonneg t₀]
    linarith

/-- Any `k`-subset `J` of `Fin n` with `0 < k` and `4 * k * (k + 1) ≤ n` misses a cyclic block of
`4 * k` consecutive indices. -/
private lemma exists_empty_cyclic_block {k n : ℕ} (hk : 0 < k) (hn : 4 * k * (k + 1) ≤ n)
    (J : Finset (Fin n)) (hJ : J.card = k) :
    ∃ r : Fin n, ∀ d : ℕ, d < 4 * k →
      (⟨(r.1 + d) % n, Nat.mod_lt _ (by nlinarith)⟩ : Fin n) ∉ J := by
  classical
  have hn_pos : 0 < n := by nlinarith
  let blk' (b : Fin (k + 1)) : Finset (Fin n) :=
    (Finset.range (4 * k)).attach.image fun d ↦
      ⟨b.1 * (4 * k) + d.1, by
        have hb : b.1 ≤ k := Nat.le_of_lt_succ b.2
        have hd : d.1 < 4 * k := Finset.mem_range.mp d.2
        nlinarith⟩
  have hdisj_blk : ∀ b₁ b₂ : Fin (k + 1), b₁ ≠ b₂ → Disjoint (blk' b₁) (blk' b₂) := by
    intro b₁ b₂ hne_b
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨d₂, _, h2⟩ := Finset.mem_image.mp hx2
    have hd₁ : d₁.1 < 4 * k := Finset.mem_range.mp d₁.2
    have hd₂ : d₂.1 < 4 * k := Finset.mem_range.mp d₂.2
    have hv := congrArg Fin.val h2
    dsimp at hv
    have hb_eq : b₁.1 = b₂.1 := by nlinarith
    exact hne_b (Fin.ext hb_eq)
  have hex_b : ∃ b : Fin (k + 1), Disjoint (blk' b) J := by
    by_contra hall
    push Not at hall
    have hpick : ∀ b : Fin (k + 1), ∃ x ∈ blk' b, x ∈ J := fun b ↦
      Finset.not_disjoint_iff.mp (hall b)
    choose g hg_blk hg_J using hpick
    have hg_inj : Function.Injective g := by
      intro b₁ b₂ heq
      by_contra hne_b
      exact Finset.disjoint_left.mp (hdisj_blk b₁ b₂ hne_b) (hg_blk b₁) (heq ▸ hg_blk b₂)
    have hsub : Finset.univ.image g ⊆ J := by
      intro x hx; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx; exact hg_J b
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin, hJ] at hle
    omega
  obtain ⟨b, hb⟩ := hex_b
  have hb_le : b.1 ≤ k := Nat.le_of_lt_succ b.2
  refine ⟨⟨b.1 * (4 * k), by nlinarith⟩, fun d hd hmem ↦ ?_⟩
  have hlt : b.1 * (4 * k) + d < n := by nlinarith
  have hmod : (b.1 * (4 * k) + d) % n = b.1 * (4 * k) + d := Nat.mod_eq_of_lt hlt
  have hin : (⟨(b.1 * (4 * k) + d) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) ∈ blk' b :=
    Finset.mem_image.mpr ⟨⟨d, Finset.mem_range.mpr hd⟩, Finset.mem_attach _ _, Fin.ext hmod.symm⟩
  exact Finset.disjoint_left.mp hb hin hmem

/-- Angle on the unit circle for vertex `i` in the alternating `2n`-point circle construction:
pair `j` has `2j` at `j * Δ` and `2j + 1` at `(j + 1 - δ) * Δ`, where `Δ = 2π / n`. -/
private noncomputable def circleAng (n : ℕ) (δ : ℝ) (i : Fin (2 * n)) : ℝ :=
  if i.1 % 2 = 0 then ((i.1 / 2 : ℕ) : ℝ) * (2 * Real.pi / (n : ℝ))
  else (((i.1 / 2 : ℕ) : ℝ) + 1 - δ) * (2 * Real.pi / (n : ℝ))

/-- Cyclic shift of `circleAng` by `-r * Δ` mod `2π`, expressed directly via `(i/2 + n - r) % n`. -/
private noncomputable def shiftAng (n : ℕ) (δ : ℝ) (r : Fin n) (i : Fin (2 * n)) : ℝ :=
  let p : ℕ := (i.1 / 2 + n - r.1) % n
  if i.1 % 2 = 0 then (p : ℝ) * (2 * Real.pi / (n : ℝ))
  else ((p : ℝ) + 1 - δ) * (2 * Real.pi / (n : ℝ))

private lemma shiftAng_eq_sub_or_add {n : ℕ} {δ : ℝ} (hn : 0 < n) (r : Fin n) (i : Fin (2 * n)) :
    (r.1 ≤ i.1 / 2 ∧ shiftAng n δ r i =
      circleAng n δ i - (r.1 : ℝ) * (2 * Real.pi / (n : ℝ))) ∨
    (i.1 / 2 < r.1 ∧ shiftAng n δ r i =
      circleAng n δ i + 2 * Real.pi - (r.1 : ℝ) * (2 * Real.pi / (n : ℝ))) := by
  have hi_lt : i.1 / 2 < n := by have := i.2; omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnΔ : (n : ℝ) * (2 * Real.pi / (n : ℝ)) = 2 * Real.pi := mul_div_cancel₀ _ hn_ne
  by_cases hge : r.1 ≤ i.1 / 2
  · left
    refine ⟨hge, ?_⟩
    have hp : (i.1 / 2 + n - r.1) % n = i.1 / 2 - r.1 := by
      have h1 : i.1 / 2 + n - r.1 = (i.1 / 2 - r.1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hcast : ((i.1 / 2 - r.1 : ℕ) : ℝ) = ((i.1 / 2 : ℕ) : ℝ) - (r.1 : ℝ) := Nat.cast_sub hge
    dsimp [shiftAng, circleAng]
    rw [hp, hcast]
    split_ifs <;> ring
  · right
    push Not at hge
    refine ⟨hge, ?_⟩
    have hp : (i.1 / 2 + n - r.1) % n = i.1 / 2 + n - r.1 := Nat.mod_eq_of_lt (by omega)
    have hcast : ((i.1 / 2 + n - r.1 : ℕ) : ℝ) = ((i.1 / 2 : ℕ) : ℝ) + (n : ℝ) - (r.1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    dsimp [shiftAng, circleAng]
    rw [hp, hcast]
    split_ifs <;> nlinarith

private lemma arcDist_eq_abs_shiftAng {n k : ℕ} {δ : ℝ} (hn : 4 * k < n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (r : Fin n) {i j : Fin (2 * n)}
    (hi : 4 * k ≤ (i.1 / 2 + n - r.1) % n) (hj : 4 * k ≤ (j.1 / 2 + n - r.1) % n)
    (hlt : arcDist (circleAng n δ i) (circleAng n δ j) <
      2 * (k : ℝ) * (2 * Real.pi / (n : ℝ))) :
    arcDist (circleAng n δ i) (circleAng n δ j) = |shiftAng n δ r i - shiftAng n δ r j| := by
  have hn_pos : 0 < n := by omega
  let Δ := 2 * Real.pi / (n : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hnΔ : (n : ℝ) * Δ = 2 * Real.pi :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hbounds : ∀ u : Fin (2 * n), 4 * k ≤ (u.1 / 2 + n - r.1) % n →
      4 * (k : ℝ) * Δ ≤ shiftAng n δ r u ∧ shiftAng n δ r u < 2 * Real.pi := by
    intro u hu
    have hlt_n : (u.1 / 2 + n - r.1) % n < n := Nat.mod_lt _ hn_pos
    have h1 : (4 * k : ℝ) ≤ (((u.1 / 2 + n - r.1) % n : ℕ) : ℝ) := by exact_mod_cast hu
    have h2 : (((u.1 / 2 + n - r.1) % n : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt_n
    dsimp [shiftAng, Δ] at *
    split_ifs <;> constructor <;> nlinarith
  obtain ⟨hi1, hi2⟩ := hbounds i hi
  obtain ⟨hj1, hj2⟩ := hbounds j hj
  have hang_range : ∀ u : Fin (2 * n), 0 ≤ circleAng n δ u ∧ circleAng n δ u < 2 * Real.pi := by
    intro u
    have hu : u.1 / 2 < n := by have := u.2; omega
    have h1 : ((u.1 / 2 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hu
    have h0 : (0 : ℝ) ≤ ((u.1 / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp [circleAng]
    split_ifs <;> constructor <;> nlinarith
  have hrel : |shiftAng n δ r i - shiftAng n δ r j| = |circleAng n δ i - circleAng n δ j| ∨
      |shiftAng n δ r i - shiftAng n δ r j| =
        2 * Real.pi - |circleAng n δ i - circleAng n δ j| := by
    rcases shiftAng_eq_sub_or_add (δ := δ) hn_pos r i with ⟨_, hsi⟩ | ⟨_, hsi⟩ <;>
      rcases shiftAng_eq_sub_or_add (δ := δ) hn_pos r j with ⟨_, hsj⟩ | ⟨_, hsj⟩
    · left; rw [hsi, hsj]; congr 1; ring
    · right
      have hlt_ang : circleAng n δ j < circleAng n δ i := by
        have hlt_div : j.1 / 2 < i.1 / 2 := by omega
        have hstep : ((j.1 / 2 : ℕ) : ℝ) + 1 ≤ ((i.1 / 2 : ℕ) : ℝ) := by exact_mod_cast hlt_div
        dsimp [circleAng]; split_ifs <;> nlinarith
      have hdiff_lt : circleAng n δ i - circleAng n δ j < 2 * Real.pi := by
        linarith [(hang_range j).1, (hang_range i).2]
      rw [hsi, hsj, abs_of_neg (by linarith), abs_of_pos (by linarith)]
      ring
    · right
      have hlt_ang : circleAng n δ i < circleAng n δ j := by
        have hlt_div : i.1 / 2 < j.1 / 2 := by omega
        have hstep : ((i.1 / 2 : ℕ) : ℝ) + 1 ≤ ((j.1 / 2 : ℕ) : ℝ) := by exact_mod_cast hlt_div
        dsimp [circleAng]; split_ifs <;> nlinarith
      have hdiff_lt : circleAng n δ j - circleAng n δ i < 2 * Real.pi := by
        linarith [(hang_range i).1, (hang_range j).2]
      rw [hsi, hsj, abs_of_pos (by linarith), abs_of_neg (by linarith)]
      ring
    · left; rw [hsi, hsj]; congr 1; ring
  have hsh_lt : |shiftAng n δ r i - shiftAng n δ r j| < 2 * Real.pi - 4 * (k : ℝ) * Δ := by
    rw [abs_lt]; constructor <;> linarith
  have hkΔ_nn : 0 ≤ (k : ℝ) * Δ := by positivity
  dsimp [arcDist] at hlt ⊢
  rcases hrel with heq | heq
  · rw [heq] at hsh_lt ⊢
    by_cases hle : |circleAng n δ i - circleAng n δ j| ≤
        2 * Real.pi - |circleAng n δ i - circleAng n δ j|
    · exact min_eq_left hle
    · exfalso
      have h1 : 2 * Real.pi - |circleAng n δ i - circleAng n δ j| < 2 * (k : ℝ) * Δ := by
        rwa [min_eq_right (le_of_not_ge hle)] at hlt
      linarith
  · by_cases hle : |circleAng n δ i - circleAng n δ j| ≤
        2 * Real.pi - |circleAng n δ i - circleAng n δ j|
    · exfalso
      have h1 : |circleAng n δ i - circleAng n δ j| < 2 * (k : ℝ) * Δ := by
        rwa [min_eq_left hle] at hlt
      linarith
    · rw [min_eq_right (le_of_not_ge hle), heq]

/-- Vertex `i` on the unit circle for the alternating `2n`-point construction. -/
private noncomputable def circlePt (n : ℕ) (δ : ℝ) (i : Fin (2 * n)) : Plane :=
  mkPt (Real.cos (circleAng n δ i)) (Real.sin (circleAng n δ i))

/-- Long-edge involution `2j ↔ 2j + 1` in `Fin (2 * n)`. -/
private def swapM (n : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by have := i.2; split_ifs <;> omega⟩

/-- Short-edge involution `2j + 1 ↔ (2j + 2) mod (2n)` in `Fin (2 * n)`. -/
private def swapAlt (n : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if i.1 % 2 = 0 then (if i.1 = 0 then 2 * n - 1 else i.1 - 1)
   else (if i.1 + 1 = 2 * n then 0 else i.1 + 1), by have := i.2; split_ifs <;> omega⟩

private lemma swapM_involutive (n : ℕ) : Function.Involutive (swapM n) := fun i ↦ by
  ext; dsimp [swapM]; have := i.2; split_ifs <;> omega

private lemma swapM_ne (n : ℕ) (i : Fin (2 * n)) : swapM n i ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [swapM] at hv; have := i.2; split_ifs at hv <;> omega

private lemma swapAlt_involutive (n : ℕ) : Function.Involutive (swapAlt n) := fun i ↦ by
  ext; dsimp [swapAlt]; have hi := i.2
  by_cases h0 : i.1 = 0
  · have h1 : (2 * n - 1) % 2 ≠ 0 := by omega
    have h2 : 2 * n - 1 + 1 = 2 * n := by omega
    simp [h0, h1, h2]
  · by_cases hev : i.1 % 2 = 0
    · have h1 : (i.1 - 1) % 2 ≠ 0 := by omega
      have h2 : i.1 - 1 + 1 ≠ 2 * n := by omega
      simp [h0, hev, h1, h2]; omega
    · by_cases hlast : i.1 + 1 = 2 * n
      · simp [hev, hlast]; omega
      · have h1 : (i.1 + 1) % 2 = 0 := by omega
        simp [hev, hlast, h1]

private lemma swapAlt_ne (n : ℕ) (i : Fin (2 * n)) : swapAlt n i ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [swapAlt] at hv; have := i.2; split_ifs at hv <;> omega

private lemma circleAng_strictMono {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictMono (circleAng n δ) := by
  intro i j hij
  have hΔ : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  dsimp [circleAng]
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;> simp only [hi, hj, ↓reduceIte]
  · have : ((i.1 / 2 : ℕ) : ℝ) < ((j.1 / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i.1 / 2 < j.1 / 2)
    nlinarith
  · have : ((i.1 / 2 : ℕ) : ℝ) ≤ ((j.1 / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i.1 / 2 ≤ j.1 / 2)
    nlinarith
  · have : ((i.1 / 2 : ℕ) : ℝ) + 1 ≤ ((j.1 / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i.1 / 2 + 1 ≤ j.1 / 2)
    nlinarith
  · have : ((i.1 / 2 : ℕ) : ℝ) < ((j.1 / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i.1 / 2 < j.1 / 2)
    nlinarith

private lemma circleAng_bounds {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (i : Fin (2 * n)) : 0 ≤ circleAng n δ i ∧ circleAng n δ i < 2 * Real.pi := by
  have hi : i.1 / 2 < n := by have := i.2; omega
  have h1 : ((i.1 / 2 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ ((i.1 / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hΔ : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hnΔ : (n : ℝ) * (2 * Real.pi / (n : ℝ)) = 2 * Real.pi :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  dsimp [circleAng]
  split_ifs <;> constructor <;> nlinarith

private lemma circlePt_injective {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Function.Injective (circlePt n δ) := by
  intro i j hij
  have hdist : dist (circlePt n δ i) (circlePt n δ j) = 0 := by rw [hij, dist_self]
  rw [circlePt, circlePt, dist_circle_eq] at hdist
  have hsin : Real.sin ((circleAng n δ i - circleAng n δ j) / 2) = 0 :=
    abs_eq_zero.mp (by linarith)
  have hsm := circleAng_strictMono hn hδ0 hδ1
  have hbd := circleAng_bounds hn hδ0 hδ1
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exfalso
    have hpos : 0 < Real.sin ((circleAng n δ j - circleAng n δ i) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hsm hlt]) (by linarith [(hbd i).1, (hbd j).2])
    have hneg : Real.sin ((circleAng n δ i - circleAng n δ j) / 2) =
        -Real.sin ((circleAng n δ j - circleAng n δ i) / 2) := by rw [← Real.sin_neg]; ring_nf
    linarith
  · exact heq
  · exfalso
    have hpos : 0 < Real.sin ((circleAng n δ i - circleAng n δ j) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hsm hgt]) (by linarith [(hbd j).1, (hbd i).2])
    linarith

private lemma dist_circlePt_swapM {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (i : Fin (2 * n)) :
    dist (circlePt n δ i) (circlePt n δ (swapM n i)) =
      2 * Real.sin ((1 - δ) * (2 * Real.pi / (n : ℝ)) / 2) := by
  have hn_pos : 0 < n := by omega
  let Δ := 2 * Real.pi / (n : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hnΔ : (n : ℝ) * Δ = 2 * Real.pi := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hΔ_le_pi : Δ ≤ Real.pi := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hbd := circleAng_bounds hn_pos hδ0 hδ1
  rw [circlePt, circlePt, dist_circle_eq_arcDist (hbd i).1 (hbd i).2 (hbd _).1 (hbd _).2]
  have hdiff : |circleAng n δ i - circleAng n δ (swapM n i)| = (1 - δ) * Δ := by
    dsimp [circleAng, swapM, Δ]; have hi := i.2
    by_cases hev : i.1 % 2 = 0
    · have h1 : (i.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
      simp only [hev, h1, hdiv, ↓reduceIte]; rw [abs_of_neg (by nlinarith)]; ring
    · have h1 : (i.1 - 1) % 2 = 0 := by omega
      have hdiv : (i.1 - 1) / 2 = i.1 / 2 := by omega
      simp only [hev, h1, hdiv, ↓reduceIte]; rw [abs_of_pos (by nlinarith)]; ring
  have hmin : arcDist (circleAng n δ i) (circleAng n δ (swapM n i)) = (1 - δ) * Δ := by
    dsimp [arcDist]; rw [hdiff]; exact min_eq_left (by nlinarith)
  rw [hmin]

private lemma dist_circlePt_swapAlt_le {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (i : Fin (2 * n)) :
    dist (circlePt n δ i) (circlePt n δ (swapAlt n i)) ≤ δ * (2 * Real.pi / (n : ℝ)) := by
  have hn_pos : 0 < n := by omega
  let Δ := 2 * Real.pi / (n : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hnΔ : (n : ℝ) * Δ = 2 * Real.pi := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hΔ_le_pi : Δ ≤ Real.pi := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hbd := circleAng_bounds hn_pos hδ0 hδ1
  rw [circlePt, circlePt, dist_circle_eq_arcDist (hbd i).1 (hbd i).2 (hbd _).1 (hbd _).2]
  have harc_eq : arcDist (circleAng n δ i) (circleAng n δ (swapAlt n i)) = δ * Δ := by
    have hcase : |circleAng n δ i - circleAng n δ (swapAlt n i)| = δ * Δ ∨
        |circleAng n δ i - circleAng n δ (swapAlt n i)| = 2 * Real.pi - δ * Δ := by
      dsimp [circleAng, swapAlt, Δ]; have hi := i.2
      by_cases h0 : i.1 = 0
      · have h1 : (2 * n - 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n - 1) / 2 = n - 1 := by omega
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
        right
        simp only [h0, h1, hdiv, ↓reduceIte, Nat.zero_div, Nat.cast_zero, zero_mul, zero_sub,
          abs_neg]
        rw [show (((n - 1 : ℕ) : ℝ) + 1 - δ) * (2 * Real.pi / (n : ℝ)) = 2 * Real.pi - δ * Δ by
          rw [hcast]; dsimp [Δ]; nlinarith, abs_of_pos (by nlinarith)]
      · by_cases hev : i.1 % 2 = 0
        · have h1 : (i.1 - 1) % 2 ≠ 0 := by omega
          have hcast : (((i.1 - 1) / 2 : ℕ) : ℝ) + 1 = ((i.1 / 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (i.1 - 1) / 2 + 1 = i.1 / 2)
          left
          simp only [h0, hev, h1, ↓reduceIte]
          rw [show ((i.1 / 2 : ℕ) : ℝ) * (2 * Real.pi / (n : ℝ)) -
            ((((i.1 - 1) / 2 : ℕ) : ℝ) + 1 - δ) * (2 * Real.pi / (n : ℝ)) = δ * Δ by
            rw [hcast]; dsimp [Δ]; ring, abs_of_pos (by positivity)]
        · by_cases hlast : i.1 + 1 = 2 * n
          · have hdiv : i.1 / 2 = n - 1 := by omega
            have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
            right
            simp only [hev, hlast, hdiv, ↓reduceIte, Nat.zero_div, Nat.cast_zero, zero_mul,
              sub_zero]
            rw [show (((n - 1 : ℕ) : ℝ) + 1 - δ) * (2 * Real.pi / (n : ℝ)) = 2 * Real.pi - δ * Δ by
              rw [hcast]; dsimp [Δ]; nlinarith, abs_of_pos (by nlinarith)]
          · have h1 : (i.1 + 1) % 2 = 0 := by omega
            have hcast : (((i.1 + 1) / 2 : ℕ) : ℝ) = ((i.1 / 2 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : (i.1 + 1) / 2 = i.1 / 2 + 1)
            left
            simp only [hev, hlast, h1, ↓reduceIte]
            rw [show (((i.1 / 2 : ℕ) : ℝ) + 1 - δ) * (2 * Real.pi / (n : ℝ)) -
              (((i.1 + 1) / 2 : ℕ) : ℝ) * (2 * Real.pi / (n : ℝ)) = -(δ * Δ) by
              rw [hcast]; dsimp [Δ]; ring, abs_neg, abs_of_pos (by positivity)]
    dsimp [arcDist]
    rcases hcase with h1 | h2
    · rw [h1]; exact min_eq_left (by nlinarith)
    · rw [h2]; have hrew : 2 * Real.pi - (2 * Real.pi - δ * Δ) = δ * Δ := by ring
      rw [hrew]; exact min_eq_right (by nlinarith)
  rw [harc_eq]
  linarith [Real.sin_le (show 0 ≤ δ * Δ / 2 by positivity)]

/-- Any `M`-invariant `2k`-subset `T ⊆ Fin (2 * n)` consists of `k` matched pairs `J ⊆ Fin n`. -/
private lemma circle_invariant_pairs_card {n k : ℕ} (T : Finset (Fin (2 * n)))
    (hTcard : T.card = 2 * k) (hTinv : ∀ i ∈ T, swapM n i ∈ T) :
    (Finset.univ.filter fun j : Fin n ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * n)) ∈ T).card = k := by
  classical
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * n)) ∈ T
  let T0 := T.filter fun i : Fin (2 * n) ↦ i.1 % 2 = 0
  let T1 := T.filter fun i : Fin (2 * n) ↦ ¬ (i.1 % 2 = 0)
  have hT01 : T0.card = T1.card := by
    refine Finset.card_bij (fun i _ ↦ swapM n i) ?_
      (fun _ _ _ _ h ↦ (swapM_involutive n).injective h) ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨hTinv i (Finset.mem_filter.mp hi).1, ?_⟩
      have hev : i.1 % 2 = 0 := (Finset.mem_filter.mp hi).2
      change (if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1) % 2 ≠ 0
      simp only [hev, ↓reduceIte]; omega
    · intro i hi
      refine ⟨swapM n i, Finset.mem_filter.mpr ⟨hTinv i (Finset.mem_filter.mp hi).1, ?_⟩,
        swapM_involutive n i⟩
      have hodd : i.1 % 2 ≠ 0 := (Finset.mem_filter.mp hi).2
      change (if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1) % 2 = 0
      simp only [hodd, ↓reduceIte]; omega
  have hT0J : T0.card = J.card := by
    refine Finset.card_bij (fun i _ ↦ (⟨i.1 / 2, by have := i.2; omega⟩ : Fin n)) ?_ ?_ ?_
    · intro i hi
      have hev : i.1 % 2 = 0 := (Finset.mem_filter.mp hi).2
      have heq : (⟨2 * (i.1 / 2), by have := i.2; omega⟩ : Fin (2 * n)) = i :=
        Fin.ext (by change 2 * (i.1 / 2) = i.1; omega)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [heq] using (Finset.mem_filter.mp hi).1⟩
    · intro i hi j hj h
      have hi0 : i.1 % 2 = 0 := (Finset.mem_filter.mp hi).2
      have hj0 : j.1 % 2 = 0 := (Finset.mem_filter.mp hj).2
      have hv : i.1 / 2 = j.1 / 2 := congrArg (Fin.val : Fin n → ℕ) h
      exact Fin.ext (by omega)
    · intro j hj
      refine ⟨⟨2 * j.1, by omega⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,
        by change (2 * j.1) % 2 = 0; omega⟩, Fin.ext (by change (2 * j.1) / 2 = j.1; omega)⟩
  have hsum : T0.card + T1.card = T.card := Finset.card_filter_add_card_filter_not _
  change J.card = k
  omega

/-- Short-arc case of `k`-local minimality on the alternating circle construction: if every edge of
an alternative matching `N` on a `2k`-vertex `M`-invariant subset `S` has arc distance `< 2k Δ`,
then `w(M|_S) ≤ w(N)`. -/
private lemma circle_k_local_min_short {k B n : ℕ} (hk : 2 ≤ k) (hB : 2 ≤ B)
    (hn_def : n = 20 * k ^ 2 * B)
    (T : Finset (Fin (2 * n)))
    (hTcard : T.card = 2 * k) (hTinv : ∀ i ∈ T, swapM n i ∈ T)
    (N : TauCeti.PerfectMatching T)
    (hlong : ∀ y : T, arcDist (circleAng n (1 / (4 * (B : ℝ))) y.1)
      (circleAng n (1 / (4 * (B : ℝ))) (N.val y).1) <
      2 * (k : ℝ) * (2 * Real.pi / (n : ℝ))) :
    (2 * k : ℝ) * (2 * Real.sin ((1 - 1 / (4 * (B : ℝ))) *
        (2 * Real.pi / (n : ℝ)) / 2)) ≤
      ∑ y : T, dist (circlePt n (1 / (4 * (B : ℝ))) y.1)
        (circlePt n (1 / (4 * (B : ℝ))) (N.val y).1) := by
  classical
  let δ : ℝ := 1 / (4 * (B : ℝ))
  let Δ : ℝ := 2 * Real.pi / (n : ℝ)
  have hn_pos : 0 < n := by rw [hn_def]; positivity
  have hn_ge2 : 2 ≤ n := by rw [hn_def]; nlinarith
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ ≤ 1 / 8 := by
    dsimp [δ]
    have h1 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hbd := circleAng_bounds hn_pos hδ_pos (by linarith)
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * n)) ∈ T
  have hJcard : J.card = k := circle_invariant_pairs_card T hTcard hTinv
  obtain ⟨r, hr⟩ := exists_empty_cyclic_block (by omega)
    (show 4 * k * (k + 1) ≤ n by rw [hn_def]; nlinarith) J hJcard
  let shiftPair : Fin n → ℕ := fun j ↦ (j.1 + n - r.1) % n
  have hsp_inj : Function.Injective shiftPair := by
    intro j₁ j₂ heq
    have hrew : ∀ m < n, ((m + n - r.1) % n + r.1) % n = m := fun m hm ↦ by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : m + n - r.1 + r.1 = m + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    have h1 := congrArg (fun m ↦ (m + r.1) % n) heq
    dsimp [shiftPair] at h1
    rw [hrew j₁.1 j₁.2, hrew j₂.1 j₂.2] at h1
    exact Fin.ext h1
  let Pvals : Finset ℕ := J.image shiftPair
  have hPvals_card : Pvals.card = k := by rw [Finset.card_image_of_injective _ hsp_inj, hJcard]
  let eJ : Fin k ≃o Pvals := Pvals.orderIsoOfFin hPvals_card
  have hj_of : ∀ m : Fin k, ∃! j ∈ J, shiftPair j = (eJ m).1 := by
    intro m
    obtain ⟨j, hjJ, hjEq⟩ := Finset.mem_image.mp (eJ m).2
    exact ⟨j, ⟨hjJ, hjEq⟩, fun j' ⟨_, hj'Eq⟩ ↦ hsp_inj (hj'Eq.trans hjEq.symm)⟩
  choose pairOf hpairOf_spec hpairOf_uniq using hj_of
  let idxOf : Fin (2 * k) → Fin (2 * n) := fun a ↦
    let j := pairOf ⟨a.1 / 2, by have := a.2; omega⟩
    ⟨2 * j.1 + a.1 % 2, by have := j.2; omega⟩
  have hidxOf_T : ∀ a, idxOf a ∈ T := by
    intro a
    let j := pairOf ⟨a.1 / 2, by have := a.2; omega⟩
    have hjJ : j ∈ J := (hpairOf_spec ⟨a.1 / 2, by have := a.2; omega⟩).1
    have h2j : (⟨2 * j.1, by omega⟩ : Fin (2 * n)) ∈ T := (Finset.mem_filter.mp hjJ).2
    by_cases hev : a.1 % 2 = 0
    · have heq : idxOf a = ⟨2 * j.1, by omega⟩ := Fin.ext (by dsimp [idxOf, j]; omega)
      rwa [heq]
    · have hodd : a.1 % 2 = 1 := by omega
      have heq : idxOf a = swapM n ⟨2 * j.1, by omega⟩ := by
        ext; dsimp [idxOf, swapM, j]; simp [hodd]
      rw [heq]; exact hTinv _ h2j
  have hidxOf_inj : Function.Injective idxOf := by
    intro a b hab
    have hv := congrArg Fin.val hab
    dsimp [idxOf] at hv
    have hmod : a.1 % 2 = b.1 % 2 := by omega
    have hp_eq : pairOf ⟨a.1 / 2, by have := a.2; omega⟩ =
        pairOf ⟨b.1 / 2, by have := b.2; omega⟩ := Fin.ext (by omega)
    have hm_eq : (⟨a.1 / 2, by have := a.2; omega⟩ : Fin k) =
        ⟨b.1 / 2, by have := b.2; omega⟩ := by
      apply eJ.injective; apply Subtype.ext
      rw [← (hpairOf_spec _).2, ← (hpairOf_spec _).2, hp_eq]
    have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hm_eq
    exact Fin.ext (by omega)
  have hidxOf_shiftPair : ∀ a : Fin (2 * k),
      ((idxOf a).1 / 2 + n - r.1) % n = (eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 := by
    intro a
    have hdiv : (idxOf a).1 / 2 = (pairOf ⟨a.1 / 2, by have := a.2; omega⟩).1 := by
      dsimp [idxOf]; omega
    rw [hdiv]
    exact (hpairOf_spec ⟨a.1 / 2, by have := a.2; omega⟩).2
  have hidxOf_ge4k : ∀ a : Fin (2 * k), 4 * k ≤ ((idxOf a).1 / 2 + n - r.1) % n := by
    intro a
    by_contra hlt
    push Not at hlt
    let d := ((idxOf a).1 / 2 + n - r.1) % n
    have hmod : (r.1 + d) % n = (idxOf a).1 / 2 := by
      have hilt : (idxOf a).1 / 2 < n := by have := (idxOf a).2; omega
      dsimp [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : r.1 + ((idxOf a).1 / 2 + n - r.1) = (idxOf a).1 / 2 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
    have hdiv : (idxOf a).1 / 2 = (pairOf ⟨a.1 / 2, by have := a.2; omega⟩).1 := by
      dsimp [idxOf]; omega
    have hjJ : pairOf ⟨a.1 / 2, by have := a.2; omega⟩ ∈ J := (hpairOf_spec _).1
    exact hr d hlt (by
      have heq : (⟨(r.1 + d) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
          pairOf ⟨a.1 / 2, by have := a.2; omega⟩ := Fin.ext (hmod.trans hdiv)
      rwa [heq])
  let x : Fin (2 * k) → ℝ := fun a ↦ shiftAng n δ r (idxOf a)
  have hx_eq : ∀ a : Fin (2 * k),
      x a = if a.1 % 2 = 0 then ((eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 : ℝ) * Δ
            else (((eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 : ℝ) + 1 - δ) * Δ := by
    intro a
    dsimp [x, shiftAng, Δ]
    have hmod : (idxOf a).1 % 2 = a.1 % 2 := by dsimp [idxOf]; omega
    rw [hmod, hidxOf_shiftPair a]
  have hx_strict : StrictMono x := by
    intro a b hab
    rw [hx_eq a, hx_eq b]
    by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0 <;> simp only [ha, hb, ↓reduceIte]
    · have hlt : (eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 <
          (eJ ⟨b.1 / 2, by have := b.2; omega⟩).1 :=
        eJ.strictMono (show (⟨a.1 / 2, _⟩ : Fin k) < ⟨b.1 / 2, _⟩ by
          change a.1 / 2 < b.1 / 2; omega)
      have hltR : ((eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 : ℝ) <
          ((eJ ⟨b.1 / 2, by have := b.2; omega⟩).1 : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hle : (eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 ≤
          (eJ ⟨b.1 / 2, by have := b.2; omega⟩).1 :=
        eJ.monotone (show (⟨a.1 / 2, _⟩ : Fin k) ≤ ⟨b.1 / 2, _⟩ by
          change a.1 / 2 ≤ b.1 / 2; omega)
      have hleR : ((eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 : ℝ) ≤
          ((eJ ⟨b.1 / 2, by have := b.2; omega⟩).1 : ℝ) := by exact_mod_cast hle
      nlinarith
    · have hlt : (eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 <
          (eJ ⟨b.1 / 2, by have := b.2; omega⟩).1 :=
        eJ.strictMono (show (⟨a.1 / 2, _⟩ : Fin k) < ⟨b.1 / 2, _⟩ by
          change a.1 / 2 < b.1 / 2; omega)
      have hstep : ((eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 : ℝ) + 1 ≤
          ((eJ ⟨b.1 / 2, by have := b.2; omega⟩).1 : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hlt : (eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 <
          (eJ ⟨b.1 / 2, by have := b.2; omega⟩).1 :=
        eJ.strictMono (show (⟨a.1 / 2, _⟩ : Fin k) < ⟨b.1 / 2, _⟩ by
          change a.1 / 2 < b.1 / 2; omega)
      have hltR : ((eJ ⟨a.1 / 2, by have := a.2; omega⟩).1 : ℝ) <
          ((eJ ⟨b.1 / 2, by have := b.2; omega⟩).1 : ℝ) := by exact_mod_cast hlt
      nlinarith
  let eT : Fin (2 * k) ≃ T :=
    Equiv.ofBijective (fun a ↦ ⟨idxOf a, hidxOf_T a⟩)
      ⟨fun a b h ↦ hidxOf_inj (congrArg Subtype.val h), fun ⟨i, hiT⟩ ↦ by
        let j : Fin n := ⟨i.1 / 2, by have := i.2; omega⟩
        have hjJ : j ∈ J := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases hev : i.1 % 2 = 0
          · have heq : (⟨2 * j.1, by omega⟩ : Fin (2 * n)) = i :=
              Fin.ext (by dsimp [j]; omega)
            rwa [heq]
          · have heq : (⟨2 * j.1, by omega⟩ : Fin (2 * n)) = swapM n i := by
              ext; dsimp [j, swapM]; simp [hev]; omega
            rw [heq]; exact hTinv _ hiT
        obtain ⟨m, hm⟩ := eJ.surjective ⟨shiftPair j, Finset.mem_image_of_mem shiftPair hjJ⟩
        have hpm : pairOf m = j := (hpairOf_uniq m j ⟨hjJ, (congrArg Subtype.val hm).symm⟩).symm
        let a : Fin (2 * k) := ⟨2 * m.1 + i.1 % 2, by have := m.2; omega⟩
        refine ⟨a, Subtype.ext ?_⟩
        ext
        have hdiv : a.1 / 2 = m.1 := by dsimp [a]; omega
        have hmod : a.1 % 2 = i.1 % 2 := by dsimp [a]; omega
        have ha_eq : (⟨a.1 / 2, by have := a.2; omega⟩ : Fin k) = m := Fin.ext hdiv
        dsimp [idxOf]
        rw [ha_eq, hpm, hmod]
        dsimp [j]; omega⟩
  let f : Fin (2 * k) → Fin (2 * k) := fun a ↦ eT.symm (N.val (eT a))
  have hf_inv : Function.Involutive f := fun a ↦ by simp [f]
  have hf_ne : ∀ a, f a ≠ a := fun a h ↦
    N.apply_ne (eT a) (eT.symm.injective (h.trans (eT.symm_apply_apply a).symm))
  have harc_f : ∀ a : Fin (2 * k),
      arcDist (circleAng n δ (idxOf a)) (circleAng n δ (idxOf (f a))) = |x a - x (f a)| ∧
      |x a - x (f a)| < 2 * (k : ℝ) * Δ := by
    intro a
    have hlt := hlong (eT a)
    have h2 : (N.val (eT a)).1 = idxOf (f a) :=
      congrArg Subtype.val (eT.apply_symm_apply (N.val (eT a))).symm
    change arcDist (circleAng n δ (idxOf a)) (circleAng n δ (N.val (eT a)).1) <
      2 * (k : ℝ) * Δ at hlt
    rw [h2] at hlt
    have heq := arcDist_eq_abs_shiftAng (show 4 * k < n by rw [hn_def]; nlinarith)
      hδ_pos (by linarith) r (hidxOf_ge4k a) (hidxOf_ge4k (f a)) hlt
    exact ⟨heq, by rwa [← heq]⟩
  have hodd_gap : ∀ i : Fin (2 * k - 1), i.1 % 2 = 1 →
      δ * Δ ≤ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ := by
    intro i hi
    rw [hx_eq, hx_eq]
    have h1 : (i.1 + 1) % 2 = 0 := by omega
    simp only [h1, hi, ↓reduceIte, show ¬ (1 = 0) by decide]
    have hlt : (eJ ⟨i.1 / 2, by omega⟩).1 < (eJ ⟨(i.1 + 1) / 2, by omega⟩).1 :=
      eJ.strictMono (show (⟨i.1 / 2, _⟩ : Fin k) < ⟨(i.1 + 1) / 2, _⟩ by
        change i.1 / 2 < (i.1 + 1) / 2; omega)
    have hstep : ((eJ ⟨i.1 / 2, by omega⟩).1 : ℝ) + 1 ≤
        ((eJ ⟨(i.1 + 1) / 2, by omega⟩).1 : ℝ) := by exact_mod_cast hlt
    nlinarith
  rw [← Fintype.sum_equiv eT (fun a ↦ dist (circlePt n δ (idxOf a)) (circlePt n δ (idxOf (f a))))
    _ (fun a ↦ by
      have h2 : (N.val (eT a)).1 = idxOf (f a) :=
        congrArg Subtype.val (eT.apply_symm_apply (N.val (eT a))).symm
      change dist (circlePt n δ (idxOf a)) (circlePt n δ (idxOf (f a))) =
        dist (circlePt n δ (idxOf a)) (circlePt n δ (N.val (eT a)).1)
      rw [h2])]
  rcases oneD_matching_gap_bound x hx_strict f hf_inv hf_ne hodd_gap with hstd | h1d
  · have hpt : ∀ a : Fin (2 * k),
        dist (circlePt n δ (idxOf a)) (circlePt n δ (idxOf (f a))) =
          2 * Real.sin ((1 - δ) * Δ / 2) := by
      intro a
      have hfa := hstd a
      have hsw : idxOf (f a) = swapM n (idxOf a) := by
        ext
        have hdiv : (f a).1 / 2 = a.1 / 2 := by rw [hfa]; dsimp; have := a.2; split_ifs <;> omega
        have hmod : (f a).1 % 2 = if a.1 % 2 = 0 then 1 else 0 := by
          rw [hfa]; dsimp; have := a.2; split_ifs <;> omega
        have hfeq : (⟨(f a).1 / 2, by have := (f a).2; omega⟩ : Fin k) =
            ⟨a.1 / 2, by have := a.2; omega⟩ := Fin.ext hdiv
        dsimp [idxOf, swapM]
        rw [hfeq, hmod]
        by_cases hev : a.1 % 2 = 0
        · simp [hev]
        · simp [hev]; omega
      rw [hsw]; exact dist_circlePt_swapM hn_ge2 hδ_pos (by linarith) (idxOf a)
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact le_rfl
  · have hsumN_ge : (∑ a : Fin (2 * k), |x a - x (f a)|) -
        (2 * k : ℝ) * ((k : ℝ) * Δ) ^ 3 / 3 ≤
        ∑ a : Fin (2 * k), dist (circlePt n δ (idxOf a)) (circlePt n δ (idxOf (f a))) := by
      have hterm : ∀ a : Fin (2 * k),
          |x a - x (f a)| - ((k : ℝ) * Δ) ^ 3 / 3 ≤
            dist (circlePt n δ (idxOf a)) (circlePt n δ (idxOf (f a))) := by
        intro a
        rw [circlePt, circlePt, dist_circle_eq_arcDist (hbd _).1 (hbd _).2 (hbd _).1 (hbd _).2,
          (harc_f a).1]
        have hu0 : 0 ≤ |x a - x (f a)| / 2 := by positivity
        have hu_lt : |x a - x (f a)| / 2 ≤ (k : ℝ) * Δ := by linarith [(harc_f a).2]
        have hsin := sin_ge_sub_cube hu0
        have hcube : (|x a - x (f a)| / 2) ^ 3 ≤ ((k : ℝ) * Δ) ^ 3 :=
          pow_le_pow_left₀ hu0 hu_lt 3
        linarith
      have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      push_cast at hsum
      linarith
    have hsum_adj : ∑ j : Fin k, (x ⟨2 * j.1 + 1, by omega⟩ - x ⟨2 * j.1, by omega⟩) =
        (k : ℝ) * ((1 - δ) * Δ) := by
      have hpt : ∀ j : Fin k,
          x ⟨2 * j.1 + 1, by omega⟩ - x ⟨2 * j.1, by omega⟩ = (1 - δ) * Δ := fun j ↦ by
        rw [hx_eq, hx_eq]
        have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * j.1) % 2 = 0 := by omega
        have hdiv : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = ⟨(2 * j.1) / 2, by omega⟩ :=
          Fin.ext (by change (2 * j.1 + 1) / 2 = (2 * j.1) / 2; omega)
        simp only [h1, h2, ↓reduceIte, hdiv]; ring
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM_le_arc : (2 * k : ℝ) * (2 * Real.sin ((1 - δ) * Δ / 2)) ≤
        2 * ((k : ℝ) * ((1 - δ) * Δ)) := by
      have hsin := Real.sin_le (show 0 ≤ (1 - δ) * Δ / 2 by nlinarith)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith
    have hcurv : (2 * k : ℝ) * ((k : ℝ) * Δ) ^ 3 / 3 ≤ 4 * δ * Δ := by
      have hstep : (k : ℝ) ^ 4 * Δ ^ 2 ≤ 4 * δ := by
        have hB_posR : (0 : ℝ) < (B : ℝ) := by positivity
        have h4δ : 4 * δ = 1 / (B : ℝ) := by dsimp [δ]; field_simp [hB_posR.ne']
        rw [h4δ]; dsimp [Δ]
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) hB_posR]
        have hpi_sq : (2 * Real.pi) ^ 2 < 64 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
        have hn_eq : (n : ℝ) = 20 * (k : ℝ) ^ 2 * (B : ℝ) := by rw [hn_def]; push_cast; ring
        rw [hn_eq]
        have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        have hk4 : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
        nlinarith [sq_nonneg (B : ℝ)]
      have h1 : (2 * k : ℝ) * ((k : ℝ) * Δ) ^ 3 / 3 ≤ ((k : ℝ) ^ 4 * Δ ^ 2) * Δ := by
        have hpos : (0 : ℝ) ≤ (k : ℝ) ^ 4 * Δ ^ 3 := by positivity
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right hstep hΔ_pos.le)
    rw [hsum_adj] at h1d
    linarith

end CircleMinHelpers

/-- **Section 7 (`Discussion`, `main.tex:429`)**: For every `k ≥ 2` and every `C : ℝ`, there exists
a finite planar point set `P` with a `k`-local minimum Euclidean matching `M` and a global minimum
Euclidean matching `M*` satisfying `C * w(M*) < w(M)`. -/
theorem exists_k_local_min_ratio_gt {k : ℕ} (hk : 2 ≤ k) (C : ℝ) :
    ∃ (P : Finset Plane) (M Mstar : TauCeti.PerfectMatching P),
      IsKLocalMinMatching (euclideanWeight P) k M ∧
      IsGlobalMinMatching (euclideanWeight P) Mstar ∧
      C * euclideanMatchingWeight Mstar < euclideanMatchingWeight M := by
  classical
  let B : ℕ := max 2 (Nat.ceil (max C 1) + 1)
  let δ : ℝ := 1 / (4 * (B : ℝ))
  have hB_ge : 2 ≤ B := le_max_left _ _
  have hB_gtC : C < (B : ℝ) := by
    have h1 : max C 1 ≤ (Nat.ceil (max C 1) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (max C 1) + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_max_right 2 _
    push_cast at h2
    linarith [le_max_left C 1]
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ ≤ 1 / 8 := by
    dsimp [δ]
    have h1 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let n : ℕ := 20 * k ^ 2 * B
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hn_ge2 : 2 ≤ n := by dsimp [n]; nlinarith
  have h2k_le : 2 * k ≤ 2 * n := by dsimp [n]; nlinarith
  let Δ : ℝ := 2 * Real.pi / (n : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hnΔ : (n : ℝ) * Δ = 2 * Real.pi := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hΔ_le_pi : Δ ≤ Real.pi := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    nlinarith
  have hpt_inj : Function.Injective (circlePt n δ) := circlePt_injective hn_pos hδ_pos (by linarith)
  have hbd := circleAng_bounds hn_pos hδ_pos (by linarith)
  let P : Finset Plane := Finset.univ.image (circlePt n δ)
  have hPcard : P.card = 2 * n := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_fin]
  let e : Fin (2 * n) ≃ P :=
    Equiv.ofBijective (fun i ↦ ⟨circlePt n δ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ hpt_inj (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨i, rfl⟩⟩
  let M : TauCeti.PerfectMatching P :=
    TauCeti.PerfectMatching.ofInvolutive (f := fun p ↦ e (swapM n (e.symm p)))
      (fun p ↦ by simp [swapM_involutive n (e.symm p)])
      (fun p h ↦ swapM_ne n (e.symm p) (e.injective (by simpa using h)))
  let Malt : TauCeti.PerfectMatching P :=
    TauCeti.PerfectMatching.ofInvolutive (f := fun p ↦ e (swapAlt n (e.symm p)))
      (fun p ↦ by simp [swapAlt_involutive n (e.symm p)])
      (fun p h ↦ swapAlt_ne n (e.symm p) (e.injective (by simpa using h)))
  have hMval : ∀ i : Fin (2 * n), M.val (e i) = e (swapM n i) := fun i ↦ by
    have h := TauCeti.PerfectMatching.ofInvolutive_apply (f := fun p ↦ e (swapM n (e.symm p)))
      (fun p ↦ by simp [swapM_involutive n (e.symm p)])
      (fun p h ↦ swapM_ne n (e.symm p) (e.injective (by simpa using h))) (e i)
    simpa [M] using h
  have hMaltval : ∀ i : Fin (2 * n), Malt.val (e i) = e (swapAlt n i) := fun i ↦ by
    have h := TauCeti.PerfectMatching.ofInvolutive_apply (f := fun p ↦ e (swapAlt n (e.symm p)))
      (fun p ↦ by simp [swapAlt_involutive n (e.symm p)])
      (fun p h ↦ swapAlt_ne n (e.symm p) (e.injective (by simpa using h))) (e i)
    simpa [Malt] using h
  obtain ⟨Mstar, hMstar⟩ := exists_globalMinMatching (euclideanWeight P) ⟨M⟩
  refine ⟨P, M, Mstar, ?_, hMstar, ?_⟩
  · rw [isKLocalMinMatching_iff]
    refine ⟨by rw [Fintype.card_coe, hPcard]; exact h2k_le,
      fun S hS hScard ↦ isGlobalMinMatching_iff.mpr fun N ↦ ?_⟩
    let T : Finset (Fin (2 * n)) := Finset.univ.filter fun i ↦ e i ∈ S
    have hTcard : T.card = 2 * k := by
      have hbij : T.card = S.card := by
        refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun x hx ↦ ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
            by simp⟩)
      omega
    have hTinv : ∀ i ∈ T, swapM n i ∈ T := fun i hi ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hMval i]; exact (isMatchingInvariant_iff.mp hS) (e i) (Finset.mem_filter.mp hi).2
    have hwM_S : ∑ y : S, dist y.1.1 ((restrictMatching M S hS).val y).1.1 =
        (2 * k : ℝ) * (2 * Real.sin ((1 - δ) * Δ / 2)) := by
      have hbij : ∑ y : S, dist y.1.1 ((restrictMatching M S hS).val y).1.1 =
          ∑ i ∈ T, dist (circlePt n δ i) (circlePt n δ (swapM n i)) := by
        refine Finset.sum_bij (fun y _ ↦ e.symm y.1)
          (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (e.symm.injective h))
          (fun i hi ↦ ⟨⟨e i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by simp⟩)
          (fun y _ ↦ ?_)
        rw [restrictMatching_val]
        have h1 : y.1 = e (e.symm y.1) := (e.apply_symm_apply y.1).symm
        have h2 : M.val y.1 = e (swapM n (e.symm y.1)) := by
          conv_lhs => rw [h1]; exact hMval (e.symm y.1)
        have hval1 : y.1.1 = circlePt n δ (e.symm y.1) := congrArg Subtype.val h1
        have hval2 : (M.val y.1).1 = circlePt n δ (swapM n (e.symm y.1)) := congrArg Subtype.val h2
        rw [hval1, hval2]
      rw [hbij]
      simp_rw [dist_circlePt_swapM hn_ge2 hδ_pos (by linarith)]
      rw [Finset.sum_const, hTcard, nsmul_eq_mul]; push_cast; ring
    by_cases hlong : ∃ y : S,
        2 * (k : ℝ) * Δ ≤ arcDist (circleAng n δ (e.symm y.1)) (circleAng n δ (e.symm (N.val y).1))
    · obtain ⟨y₀, hy₀⟩ := hlong
      have harc_le : arcDist (circleAng n δ (e.symm y₀.1))
          (circleAng n δ (e.symm (N.val y₀).1)) ≤ Real.pi := by
        dsimp [arcDist]
        by_cases h : |circleAng n δ (e.symm y₀.1) - circleAng n δ (e.symm (N.val y₀).1)| ≤ Real.pi
        · exact le_trans (min_le_left _ _) h
        · exact le_trans (min_le_right _ _) (by linarith)
      have hsingle : (4 / Real.pi) * (k : ℝ) * Δ ≤ dist y₀.1.1 (N.val y₀).1.1 := by
        have hpt1 : y₀.1.1 = circlePt n δ (e.symm y₀.1) :=
          congrArg Subtype.val (e.apply_symm_apply y₀.1).symm
        have hpt2 : (N.val y₀).1.1 = circlePt n δ (e.symm (N.val y₀).1) :=
          congrArg Subtype.val (e.apply_symm_apply (N.val y₀).1).symm
        rw [hpt1, hpt2, circlePt, circlePt,
          dist_circle_eq_arcDist (hbd _).1 (hbd _).2 (hbd _).1 (hbd _).2]
        have hsin := two_div_pi_mul_le_sin
          (x := arcDist (circleAng n δ (e.symm y₀.1)) (circleAng n δ (e.symm (N.val y₀).1)) / 2)
          (by linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) * Δ by positivity]) (by linarith)
        have hstep : (2 / Real.pi) * ((k : ℝ) * Δ) ≤
            (2 / Real.pi) * (arcDist (circleAng n δ (e.symm y₀.1))
              (circleAng n δ (e.symm (N.val y₀).1)) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have halg : 2 * ((2 / Real.pi) * ((k : ℝ) * Δ)) = (4 / Real.pi) * (k : ℝ) * Δ := by ring
        linarith
      have hpair_ge : 2 * ((4 / Real.pi) * (k : ℝ) * Δ) ≤ ∑ y : S, dist y.1.1 (N.val y).1.1 := by
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun y : S ↦ dist y.1.1 (N.val y).1.1)
          (show ({y₀, N.val y₀} : Finset S) ⊆ Finset.univ from Finset.subset_univ _)
          (fun _ _ _ ↦ dist_nonneg)
        rw [Finset.sum_pair (N.apply_ne y₀).symm, N.apply_apply, dist_comm (N.val y₀).1.1 y₀.1.1]
          at hsum_le
        linarith
      have hM_le : (2 * k : ℝ) * (2 * Real.sin ((1 - δ) * Δ / 2)) ≤ 2 * (k : ℝ) * Δ := by
        have hsin := Real.sin_le (show 0 ≤ (1 - δ) * Δ / 2 by nlinarith)
        have hkΔ : (0 : ℝ) ≤ (k : ℝ) * Δ := by positivity
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
        nlinarith
      have hcomp : 2 * (k : ℝ) * Δ ≤ 2 * ((4 / Real.pi) * (k : ℝ) * Δ) := by
        have hdiv : (1 : ℝ) ≤ 4 / Real.pi :=
          (one_le_div Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])
        have hrew : 2 * ((4 / Real.pi) * (k : ℝ) * Δ) = (4 / Real.pi) * (2 * (k : ℝ) * Δ) := by
          ring
        rw [hrew]
        exact le_mul_of_one_le_left (by positivity) hdiv
      rw [matchingWeight_eq, matchingWeight_eq]
      simp only [euclideanWeight_eq, hwM_S]
      linarith
    · push Not at hlong
      let eTS : T ≃ S :=
        Equiv.ofBijective (fun i ↦ ⟨e i.1, (Finset.mem_filter.mp i.2).2⟩)
          ⟨fun i j h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
           fun ⟨x, hx⟩ ↦ ⟨⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩,
            Subtype.ext (e.apply_symm_apply x)⟩⟩
      let NT : TauCeti.PerfectMatching T :=
        TauCeti.PerfectMatching.ofInvolutive (f := fun i ↦ eTS.symm (N.val (eTS i)))
          (fun i ↦ by simp)
          (fun i h ↦ N.apply_ne (eTS i)
            (eTS.symm.injective (h.trans (eTS.symm_apply_apply i).symm)))
      have hNT_val : ∀ i : T, NT.val i = eTS.symm (N.val (eTS i)) := fun i ↦
        TauCeti.PerfectMatching.ofInvolutive_apply _ _ i
      have hshort_T : ∀ i : T,
          arcDist (circleAng n δ i.1) (circleAng n δ (NT.val i).1) < 2 * (k : ℝ) * Δ := by
        intro i
        have hlt := hlong (eTS i)
        have h1 : e.symm (eTS i).1 = i.1 := e.symm_apply_apply i.1
        have h2 : e.symm (N.val (eTS i)).1 = (NT.val i).1 := by
          rw [hNT_val i]
          have := congrArg Subtype.val (eTS.apply_symm_apply (N.val (eTS i)))
          change e (eTS.symm (N.val (eTS i))).1 = (N.val (eTS i)).1 at this
          rw [← this, e.symm_apply_apply]
        rwa [h1, h2] at hlt
      have hbound := circle_k_local_min_short hk hB_ge rfl T hTcard hTinv NT hshort_T
      have hsum_eq : ∑ y : S, dist y.1.1 (N.val y).1.1 =
          ∑ i : T, dist (circlePt n δ i.1) (circlePt n δ (NT.val i).1) := by
        symm
        refine Fintype.sum_equiv eTS _ _ fun i ↦ ?_
        have h1 : (eTS i).1.1 = circlePt n δ i.1 := rfl
        have h2 : (N.val (eTS i)).1.1 = circlePt n δ (NT.val i).1 := by
          rw [hNT_val i]
          have := congrArg (fun z : S ↦ z.1.1) (eTS.apply_symm_apply (N.val (eTS i)))
          exact this.symm
        rw [h1, h2]
      rw [matchingWeight_eq, matchingWeight_eq]
      simp only [euclideanWeight_eq, hwM_S, hsum_eq]
      exact mul_le_mul_of_nonneg_left hbound (by norm_num)
  · have hMstar_le : euclideanMatchingWeight Mstar ≤ euclideanMatchingWeight Malt := by
      rw [euclideanMatchingWeight_eq, euclideanMatchingWeight_eq]
      exact (isGlobalMinMatching_iff.mp hMstar) Malt
    have hwMalt_le : euclideanMatchingWeight Malt ≤ (n : ℝ) * (δ * Δ) := by
      rw [euclideanMatchingWeight_eq, matchingWeight_eq]
      rw [← Fintype.sum_equiv e (fun i ↦ euclideanWeight P (e i) (Malt.val (e i))) _ (fun _ ↦ rfl)]
      simp_rw [hMaltval, euclideanWeight_eq]
      change (1 / 2 : ℝ) * ∑ i : Fin (2 * n),
        dist (circlePt n δ i) (circlePt n δ (swapAlt n i)) ≤ _
      have hsum : ∑ i : Fin (2 * n), dist (circlePt n δ i) (circlePt n δ (swapAlt n i)) ≤
          ∑ _ : Fin (2 * n), δ * Δ :=
        Finset.sum_le_sum fun i _ ↦ dist_circlePt_swapAlt_le hn_ge2 hδ_pos (by linarith) i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      push_cast at hsum
      linarith
    have hwM_eq : euclideanMatchingWeight M = (n : ℝ) * (2 * Real.sin ((1 - δ) * Δ / 2)) := by
      rw [euclideanMatchingWeight_eq, matchingWeight_eq]
      rw [← Fintype.sum_equiv e (fun i ↦ euclideanWeight P (e i) (M.val (e i))) _ (fun _ ↦ rfl)]
      simp_rw [hMval, euclideanWeight_eq]
      change (1 / 2 : ℝ) * ∑ i : Fin (2 * n),
        dist (circlePt n δ i) (circlePt n δ (swapM n i)) = _
      simp_rw [dist_circlePt_swapM hn_ge2 hδ_pos (by linarith), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hwM_ge : (n : ℝ) * ((1 / 2 : ℝ) * Δ) ≤ euclideanMatchingWeight M := by
      rw [hwM_eq]
      have hsin := two_div_pi_mul_le_sin (show 0 ≤ (1 - δ) * Δ / 2 by nlinarith) (by nlinarith)
      have hcoef : (1 / 2 : ℝ) ≤ (2 / Real.pi) * (1 - δ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
        nlinarith [Real.pi_lt_d2]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hnΔ_nn : (0 : ℝ) ≤ (n : ℝ) * Δ := by positivity
      nlinarith
    have hMstar_nonneg : 0 ≤ euclideanMatchingWeight Mstar := euclideanMatchingWeight_nonneg Mstar
    have hM_pos : 0 < euclideanMatchingWeight M := by
      have : (0 : ℝ) < (n : ℝ) * ((1 / 2 : ℝ) * Δ) := by positivity
      linarith
    by_cases hC0 : C ≤ 0
    · have : C * euclideanMatchingWeight Mstar ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC0 hMstar_nonneg
      linarith
    · push Not at hC0
      have hC_lt : C * ((n : ℝ) * (δ * Δ)) < (n : ℝ) * ((1 / 2 : ℝ) * Δ) := by
        have hCδ : C * δ < 1 / 4 := by
          dsimp [δ]
          rw [mul_one_div, div_lt_iff₀ (by positivity)]
          linarith
        have hnΔ_pos : 0 < (n : ℝ) * Δ := by positivity
        nlinarith
      have h1 : C * euclideanMatchingWeight Mstar ≤ C * ((n : ℝ) * (δ * Δ)) :=
        mul_le_mul_of_nonneg_left (le_trans hMstar_le hwMalt_le) hC0.le
      linarith

end Papers.arxiv_2405_20424
