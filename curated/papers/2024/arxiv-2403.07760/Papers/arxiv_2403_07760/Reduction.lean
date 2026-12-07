module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Simplified Tight Bounds
   for Monotone Minimal Perfect Hashing", arXiv:2403.07760, https://arxiv.org/abs/2403.07760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2403_07760.Colorings

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Block-Product Reduction to Large Universes

This module formalizes the universe reduction of Section 4 (`\label{sec:to-large-universe}`,
lines 150–160) of Dmitry Kosolobov's *Simplified Tight Bounds for Monotone Minimal Perfect
Hashing* (`arXiv:2403.07760`):

* `glueBlockSeq` and `blockProduct_encoding_prob_le`: independently sampling size-`nBar`
  increasing sequences inside `n / nBar` disjoint blocks of length `uSmall` inside `[0..u)`
  multiplies per-coloring encoding probabilities across blocks (Case (iii)).
* `uniform_largeUniverse_small_n_prob_le`: handles `2 ≤ n < 64` on `u = 2 ^ (2 ^ (n ^ 3))` via
  the uniform distribution, eliminating any large-`n` gap in Case (iii) at `u = 2 ^ 256 * n`.
* `reduction_to_large_universe`: combines Cases (i), (ii), and (iii) to turn a large-universe
  distribution on `u = 2 ^ (2 ^ (n ^ 3))` into a universal distribution for every `ε > 0`,
  all sufficiently large `n`, and all `u ≥ (1 + ε) * n`.
-/

public section

namespace Papers.arxiv_2403_07760

/-- Helper bound for `glueBlockSeq`: block offsets fit inside `[0..u)`. -/
private lemma block_offset_lt {u n nBar uSmall i a : ℕ} (hnBar : 0 < nBar)
    (hfit : (n / nBar) * uSmall + (n % nBar) ≤ u)
    (hi : i < (n / nBar) * nBar) (ha : a < uSmall) :
    (i / nBar) * uSmall + a < u := by
  have hj : i / nBar < n / nBar := (Nat.div_lt_iff_lt_mul hnBar).mpr hi
  have h1 : (i / nBar + 1) * uSmall ≤ (n / nBar) * uSmall :=
    Nat.mul_le_mul_right uSmall (Nat.succ_le_of_lt hj)
  have h2 : (i / nBar) * uSmall + uSmall = (i / nBar + 1) * uSmall := by ring
  omega

/-- Glue `q = n / nBar` independent size-`nBar` increasing sequences in `[0..uSmall)` into
disjoint blocks inside `[0..u)`, padding the remaining `r = n % nBar` tail elements
deterministically at the top of `[0..u)` (Section 4, Case (iii)). -/
def glueBlockSeq {u n nBar uSmall : ℕ} (hnBar : 0 < nBar)
    (hfit : (n / nBar) * uSmall + (n % nBar) ≤ u)
    (ys : Fin (n / nBar) → IncSeq uSmall nBar) : IncSeq u n :=
  let f : Fin n → Fin u := fun i =>
    if h : i.val < (n / nBar) * nBar then
      ⟨(i.val / nBar) * uSmall +
        (ys ⟨i.val / nBar, (Nat.div_lt_iff_lt_mul hnBar).mpr h⟩
          ⟨i.val % nBar, Nat.mod_lt _ hnBar⟩).val,
        block_offset_lt hnBar hfit h (ys _ _).isLt⟩
    else
      ⟨u - (n % nBar) + (i.val - (n / nBar) * nBar), by
        have hdiv : (n / nBar) * nBar + (n % nBar) = n := by
          simpa [mul_comm] using Nat.div_add_mod n nBar
        have hi : i.val < n := i.isLt
        omega⟩
  OrderEmbedding.ofStrictMono f (by
    intro a b hab
    have hab' : a.val < b.val := hab
    have hdiv : (n / nBar) * nBar + (n % nBar) = n := by
      simpa [mul_comm] using Nat.div_add_mod n nBar
    change (f a).val < (f b).val
    by_cases ha : a.val < (n / nBar) * nBar <;> by_cases hb : b.val < (n / nBar) * nBar
    · simp only [f, ha, hb, ↓reduceDIte]
      by_cases hblock : a.val / nBar = b.val / nBar
      · have hmod : a.val % nBar < b.val % nBar := by
          have hae : nBar * (a.val / nBar) + a.val % nBar = a.val := Nat.div_add_mod a.val nBar
          have hbe : nBar * (b.val / nBar) + b.val % nBar = b.val := Nat.div_add_mod b.val nBar
          rw [hblock] at hae
          omega
        let ja : Fin (n / nBar) := ⟨a.val / nBar, (Nat.div_lt_iff_lt_mul hnBar).mpr ha⟩
        let jb : Fin (n / nBar) := ⟨b.val / nBar, (Nat.div_lt_iff_lt_mul hnBar).mpr hb⟩
        have hj_eq : ja = jb := Fin.ext hblock
        have h1 : (a.val / nBar) * uSmall + (ys ja ⟨a.val % nBar, Nat.mod_lt _ hnBar⟩).val =
            (b.val / nBar) * uSmall + (ys jb ⟨a.val % nBar, Nat.mod_lt _ hnBar⟩).val := by
          rw [hblock, hj_eq]
        change (a.val / nBar) * uSmall + (ys ja ⟨a.val % nBar, Nat.mod_lt _ hnBar⟩).val <
            (b.val / nBar) * uSmall + (ys jb ⟨b.val % nBar, Nat.mod_lt _ hnBar⟩).val
        rw [h1]
        have hlt := (ys jb).strictMono
          (show (⟨a.val % nBar, Nat.mod_lt _ hnBar⟩ : Fin nBar) <
            ⟨b.val % nBar, Nat.mod_lt _ hnBar⟩ from hmod)
        exact Nat.add_lt_add_left hlt _
      · have hblock_lt : a.val / nBar < b.val / nBar :=
          lt_of_le_of_ne (Nat.div_le_div_right (le_of_lt hab')) hblock
        have hya : (ys ⟨a.val / nBar, (Nat.div_lt_iff_lt_mul hnBar).mpr ha⟩
            ⟨a.val % nBar, Nat.mod_lt _ hnBar⟩).val < uSmall := (ys _ _).isLt
        have h1 : (a.val / nBar + 1) * uSmall ≤ (b.val / nBar) * uSmall :=
          Nat.mul_le_mul_right uSmall (Nat.succ_le_of_lt hblock_lt)
        have h2 : (a.val / nBar) * uSmall + uSmall = (a.val / nBar + 1) * uSmall := by ring
        omega
    · simp only [f, ha, hb, ↓reduceDIte]
      have hj : a.val / nBar < n / nBar := (Nat.div_lt_iff_lt_mul hnBar).mpr ha
      have hya : (ys ⟨a.val / nBar, hj⟩
          ⟨a.val % nBar, Nat.mod_lt _ hnBar⟩).val < uSmall := (ys _ _).isLt
      have h1 : (a.val / nBar + 1) * uSmall ≤ (n / nBar) * uSmall :=
        Nat.mul_le_mul_right uSmall (Nat.succ_le_of_lt hj)
      have h2 : (a.val / nBar) * uSmall + uSmall = (a.val / nBar + 1) * uSmall := by ring
      omega
    · omega
    · simp only [f, ha, hb, ↓reduceDIte]
      omega)

/-- Product-distribution encoding probability lemma (Section 4, Case (iii)):
given a distribution `Psmall` on `IncSeq uSmall nBar` where every fixed coloring succeeds with
probability at most `p`, placing `q = n / nBar` independent copies into disjoint blocks of `[0..u)`
yields a distribution `Pbig` on `IncSeq u n` where every fixed coloring succeeds with probability
at most `p ^ (n / nBar)`. -/
theorem blockProduct_encoding_prob_le {u n nBar uSmall : ℕ} (hnBar : 0 < nBar)
    (hfit : (n / nBar) * uSmall + (n % nBar) ≤ u)
    (Psmall : PMF (IncSeq uSmall nBar)) {p : ℝ}
    (hP : ∀ g : Coloring uSmall nBar,
      (Psmall.toOuterMeasure {y | Encodes g y}).toReal ≤ p) :
    ∃ Pbig : PMF (IncSeq u n), ∀ f : Coloring u n,
      (Pbig.toOuterMeasure {x | Encodes f x}).toReal ≤ p ^ (n / nBar) := by
  classical
  let prodDist : PMF (Fin (n / nBar) → IncSeq uSmall nBar) :=
    Cslib.Probability.PMF.pi (fun _ : Fin (n / nBar) => Psmall)
  let Pbig : PMF (IncSeq u n) := prodDist.map (glueBlockSeq hnBar hfit)
  refine ⟨Pbig, ?_⟩
  intro f
  have hslot_lt : ∀ (j : Fin (n / nBar)) (a : Fin uSmall), j.val * uSmall + a.val < u := by
    intro j a
    have h1 : (j.val + 1) * uSmall ≤ (n / nBar) * uSmall :=
      Nat.mul_le_mul_right uSmall (Nat.succ_le_of_lt j.isLt)
    have h2 : j.val * uSmall + uSmall = (j.val + 1) * uSmall := by ring
    have ha : a.val < uSmall := a.isLt
    omega
  let fLoc : Fin (n / nBar) → Coloring uSmall nBar := fun j a =>
    let c := (f ⟨j.val * uSmall + a.val, hslot_lt j a⟩).val
    if h : j.val * nBar ≤ c ∧ c < (j.val + 1) * nBar then
      ⟨c - j.val * nBar, by
        have hstep : (j.val + 1) * nBar = j.val * nBar + nBar := by ring
        omega⟩
    else
      ⟨0, hnBar⟩
  have hsub : ∀ ys : Fin (n / nBar) → IncSeq uSmall nBar,
      Encodes f (glueBlockSeq hnBar hfit ys) →
        ∀ j : Fin (n / nBar), Encodes (fLoc j) (ys j) := by
    intro ys hys j
    rw [encodes_iff]
    intro t
    have hid_lt : j.val * nBar + t.val < (n / nBar) * nBar := by
      have h1 : (j.val + 1) * nBar ≤ (n / nBar) * nBar :=
        Nat.mul_le_mul_right nBar (Nat.succ_le_of_lt j.isLt)
      have h2 : (j.val + 1) * nBar = j.val * nBar + nBar := by ring
      omega
    have hid_n : j.val * nBar + t.val < n := by
      have hqn : (n / nBar) * nBar ≤ n := Nat.div_mul_le_self n nBar
      omega
    let idxN : Fin n := ⟨j.val * nBar + t.val, hid_n⟩
    have hdiv : (j.val * nBar + t.val) / nBar = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnBar, Nat.div_eq_of_lt t.isLt, zero_add]
    have hmod : (j.val * nBar + t.val) % nBar = t.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
    have hglue : glueBlockSeq hnBar hfit ys idxN =
        ⟨j.val * uSmall + (ys j t).val, hslot_lt j (ys j t)⟩ := by
      apply Fin.ext
      change (if h : idxN.val < (n / nBar) * nBar then
        (⟨(idxN.val / nBar) * uSmall +
          (ys ⟨idxN.val / nBar, (Nat.div_lt_iff_lt_mul hnBar).mpr h⟩
            ⟨idxN.val % nBar, Nat.mod_lt _ hnBar⟩).val,
          block_offset_lt hnBar hfit h (ys _ _).isLt⟩ : Fin u)
        else _).val = _
      simp only [idxN, hid_lt, ↓reduceDIte]
      have hj_eq : (⟨(j.val * nBar + t.val) / nBar,
          (Nat.div_lt_iff_lt_mul hnBar).mpr hid_lt⟩ : Fin (n / nBar)) = j := Fin.ext hdiv
      have ht_eq : (⟨(j.val * nBar + t.val) % nBar, Nat.mod_lt _ hnBar⟩ : Fin nBar) = t :=
        Fin.ext hmod
      rw [hj_eq, ht_eq, hdiv]
    have hcol : f (glueBlockSeq hnBar hfit ys idxN) = idxN := encodes_iff.mp hys idxN
    have hcol_val : (f ⟨j.val * uSmall + (ys j t).val, hslot_lt j (ys j t)⟩).val =
        j.val * nBar + t.val := by
      rw [← hglue]
      exact congrArg Fin.val hcol
    have hcond : j.val * nBar ≤ j.val * nBar + t.val ∧
        j.val * nBar + t.val < (j.val + 1) * nBar := by
      have h2 : (j.val + 1) * nBar = j.val * nBar + nBar := by ring
      omega
    apply Fin.ext
    simp only [fLoc, hcol_val, hcond, and_self, ↓reduceDIte]
    omega
  have hmap : Pbig.toOuterMeasure {x | Encodes f x} =
      prodDist.toOuterMeasure {ys | Encodes f (glueBlockSeq hnBar hfit ys)} := by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  have hle_prod :
      (Pbig.toOuterMeasure {x | Encodes f x}).toReal ≤
        (prodDist.toOuterMeasure {ys | ∀ j : Fin (n / nBar), Encodes (fLoc j) (ys j)}).toReal := by
    rw [hmap]
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    exact prodDist.toOuterMeasure.mono fun ys hys => hsub ys hys
  have hprod_eq :
      (prodDist.toOuterMeasure {ys | ∀ j : Fin (n / nBar), Encodes (fLoc j) (ys j)}).toReal =
        ∏ j : Fin (n / nBar), (Psmall.toOuterMeasure {y | Encodes (fLoc j) y}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    trans (∑ ys : Fin (n / nBar) → IncSeq uSmall nBar,
        ∏ j : Fin (n / nBar), if Encodes (fLoc j) (ys j) then (Psmall (ys j)).toReal else 0)
    · refine Finset.sum_congr rfl fun ys _ => ?_
      have hpi : (prodDist ys).toReal = ∏ j : Fin (n / nBar), (Psmall (ys j)).toReal := by
        simp only [prodDist, Cslib.Probability.PMF.pi_apply]
        rw [ENNReal.toReal_prod]
      by_cases hall : ∀ j : Fin (n / nBar), Encodes (fLoc j) (ys j)
      · have hmem : ys ∈ {ys | ∀ j : Fin (n / nBar), Encodes (fLoc j) (ys j)} := hall
        simp only [hmem, ↓reduceIte, hpi]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [hall j]
      · have hnmem : ys ∉ {ys | ∀ j : Fin (n / nBar), Encodes (fLoc j) (ys j)} := hall
        simp only [hnmem, ↓reduceIte]
        push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])).symm
    · rw [← Fintype.prod_sum
        (fun j y => if Encodes (fLoc j) y then (Psmall y).toReal else 0)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : Encodes (fLoc j) y
      · have hym : y ∈ {y | Encodes (fLoc j) y} := hy
        simp [hy, hym]
      · have hym : y ∉ {y | Encodes (fLoc j) y} := hy
        simp [hy, hym]
  calc
    (Pbig.toOuterMeasure {x | Encodes f x}).toReal
      ≤ ∏ j : Fin (n / nBar), (Psmall.toOuterMeasure {y | Encodes (fLoc j) y}).toReal := by
        rw [← hprod_eq]; exact hle_prod
    _ ≤ ∏ _j : Fin (n / nBar), p := by
        gcongr with j
        exact hP (fLoc j)
    _ = p ^ (n / nBar) := by simp

/-- For `2 ≤ n < 64` and `u = 2 ^ (2 ^ (n ^ 3))`, the uniform distribution already achieves
encoding probability at most `n ^ (-(n : ℝ) / 24)` per coloring. -/
theorem uniform_largeUniverse_small_n_prob_le {n : ℕ} (hn2 : 2 ≤ n) (hn64 : n < 64) :
    ∃ P : PMF (IncSeq (2 ^ (2 ^ (n ^ 3))) n), ∀ f : Coloring (2 ^ (2 ^ (n ^ 3))) n,
      (P.toOuterMeasure {x | Encodes f x}).toReal ≤ (n : ℝ) ^ (-(n : ℝ) / 24) := by
  let u := 2 ^ (2 ^ (n ^ 3))
  have hu_ge : 2 ^ 256 ≤ u := by
    change 2 ^ 256 ≤ 2 ^ (2 ^ (n ^ 3))
    refine Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_
    have h8 : 8 ≤ n ^ 3 := by
      have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn2 3
      omega
    exact Nat.pow_le_pow_right (by norm_num : 0 < 2) h8
  have hnu : n ≤ u := by
    have : 64 ≤ 2 ^ 256 := by norm_num
    omega
  refine ⟨uniformIncSeq hnu, ?_⟩
  intro f
  have hbase := uniform_encoding_prob_le (by omega : 0 < n) hnu f
  have hfact : ∀ k : ℕ, 1 ≤ k → (Nat.factorial k : ℝ) * (2 : ℝ) ^ (k - 1) ≤ (k : ℝ) ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => norm_num
      | succ m' =>
        have ihm := ih (by omega)
        simp only [Nat.add_sub_cancel] at ihm
        have hbinom : (2 : ℝ) * ((m' + 1 : ℕ) : ℝ) ^ (m' + 1) ≤
            ((m' + 2 : ℕ) : ℝ) ^ (m' + 1) := by
          have hge2 : (-2 : ℝ) ≤ (1 : ℝ) / ((m' + 1 : ℕ) : ℝ) := by
            have : (0 : ℝ) ≤ (1 : ℝ) / ((m' + 1 : ℕ) : ℝ) := by positivity
            linarith
          have h1 : 1 + ((m' + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((m' + 1 : ℕ) : ℝ)) ≤
              (1 + (1 : ℝ) / ((m' + 1 : ℕ) : ℝ)) ^ (m' + 1) :=
            one_add_mul_le_pow hge2 (m' + 1)
          have hpos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
          have h2 : 1 + ((m' + 1 : ℕ) : ℝ) * (1 / ((m' + 1 : ℕ) : ℝ)) = 2 := by
            field_simp [ne_of_gt hpos]
            norm_num
          rw [h2] at h1
          have hmul := mul_le_mul_of_nonneg_right h1
            (show 0 ≤ ((m' + 1 : ℕ) : ℝ) ^ (m' + 1) by positivity)
          rw [← mul_pow] at hmul
          have h3 : (1 + 1 / ((m' + 1 : ℕ) : ℝ)) * ((m' + 1 : ℕ) : ℝ) = ((m' + 2 : ℕ) : ℝ) := by
            field_simp [ne_of_gt hpos]
            push_cast
            ring
          rw [h3] at hmul
          exact hmul
        have hstep : (Nat.factorial (m' + 2) : ℝ) * (2 : ℝ) ^ (m' + 1) =
            ((m' + 2 : ℕ) : ℝ) * ((Nat.factorial (m' + 1) : ℝ) * (2 : ℝ) ^ m') * 2 := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          ring
        rw [show m' + 1 + 1 - 1 = m' + 1 by omega, hstep]
        calc
          ((m' + 2 : ℕ) : ℝ) * ((Nat.factorial (m' + 1) : ℝ) * (2 : ℝ) ^ m') * 2
            ≤ ((m' + 2 : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) ^ (m' + 1) * 2 := by
              have h2pos : (0 : ℝ) ≤ 2 * ((m' + 2 : ℕ) : ℝ) := by positivity
              nlinarith [ihm]
          _ = ((m' + 2 : ℕ) : ℝ) * (2 * ((m' + 1 : ℕ) : ℝ) ^ (m' + 1)) := by ring
          _ ≤ ((m' + 2 : ℕ) : ℝ) * ((m' + 2 : ℕ) : ℝ) ^ (m' + 1) :=
              mul_le_mul_of_nonneg_left hbinom (by positivity)
          _ = ((m' + 2 : ℕ) : ℝ) ^ (m' + 2) := by rw [← pow_succ']
  have hdesc : (3 / 4 : ℝ) * (u : ℝ) ^ n ≤ (u.descFactorial n : ℝ) := by
    have hge_prod : ∀ k : ℕ, k ≤ n →
        ((u - n : ℕ) : ℝ) ^ k ≤ (u.descFactorial k : ℝ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
        have hsub : (u - n : ℕ) ≤ u - m := by omega
        exact mul_le_mul (Nat.cast_le.mpr hsub) (ihm (by omega)) (by positivity) (by positivity)
    have h1 := hge_prod n le_rfl
    have hu_pos : (0 : ℝ) < u := by
      have : 0 < u := by omega
      exact_mod_cast this
    have hbern : 1 - (n : ℝ) * ((n : ℝ) / (u : ℝ)) ≤ (1 - (n : ℝ) / (u : ℝ)) ^ n := by
      have hle : -2 ≤ -((n : ℝ) / (u : ℝ)) := by
        have hnuR : (n : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hnu
        have : (n : ℝ) / (u : ℝ) ≤ 1 := (div_le_one hu_pos).mpr hnuR
        linarith
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hle n
    have hsmall : (n : ℝ) * ((n : ℝ) / (u : ℝ)) ≤ 1 / 4 := by
      have hu_big : (4 * n * n : ℝ) ≤ (u : ℝ) := by
        have h1 : 4 * n * n ≤ 2 ^ 256 := by
          have : 4 * 64 * 64 ≤ 2 ^ 256 := by norm_num
          nlinarith
        exact_mod_cast le_trans h1 hu_ge
      rw [mul_div_assoc', div_le_iff₀ hu_pos]
      linarith
    have h2 : (3 / 4 : ℝ) * (u : ℝ) ^ n ≤ ((u - n : ℕ) : ℝ) ^ n := by
      have hmul := mul_le_mul_of_nonneg_right (show (3 / 4 : ℝ) ≤ (1 - (n : ℝ) / (u : ℝ)) ^ n by
        linarith) (show 0 ≤ (u : ℝ) ^ n by positivity)
      rw [← mul_pow] at hmul
      have hsimp : (1 - (n : ℝ) / (u : ℝ)) * (u : ℝ) = ((u - n : ℕ) : ℝ) := by
        rw [Nat.cast_sub hnu]
        field_simp [ne_of_gt hu_pos]
      rw [hsimp] at hmul
      exact hmul
    exact le_trans h2 h1
  have hchoose_eq : (u.choose n : ℝ) * (Nat.factorial n : ℝ) = (u.descFactorial n : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose u n
    have hR : (u.descFactorial n : ℝ) = (Nat.factorial n : ℝ) * (u.choose n : ℝ) := by
      exact_mod_cast h
    linarith
  have hchoose_pos : (0 : ℝ) < (u.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnu)
  have hratio : ((u : ℝ) / (n : ℝ)) ^ n / (u.choose n : ℝ) ≤
      (4 / 3 : ℝ) * (2 : ℝ) ^ (1 - (n : ℝ)) := by
    have hfact_n := hfact n (by omega)
    have h2pow : (2 : ℝ) ^ (1 - (n : ℝ)) = ((2 : ℝ) ^ (n - 1))⁻¹ := by
      rw [← Real.rpow_natCast (2 : ℝ) (n - 1), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      ring
    rw [h2pow, div_le_iff₀ hchoose_pos]
    have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hkey : ((u : ℝ) / (n : ℝ)) ^ n * (Nat.factorial n : ℝ) ≤
        (4 / 3 : ℝ) * ((2 : ℝ) ^ (n - 1))⁻¹ * (u.descFactorial n : ℝ) := by
      rw [div_pow]
      have h1 : (u : ℝ) ^ n / (n : ℝ) ^ n * (Nat.factorial n : ℝ) ≤
          (u : ℝ) ^ n * ((2 : ℝ) ^ (n - 1))⁻¹ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hfact_n (show 0 ≤ (u : ℝ) ^ n by positivity)
        have hinv_cancel : (u : ℝ) ^ n * ((2 : ℝ) ^ (n - 1))⁻¹ * (n : ℝ) ^ n =
            (u : ℝ) ^ n * (n : ℝ) ^ n / (2 : ℝ) ^ (n - 1) := by ring
        rw [hinv_cancel, le_div_iff₀ (by positivity)]
        linarith
      have h2 : (u : ℝ) ^ n ≤ (4 / 3 : ℝ) * (u.descFactorial n : ℝ) := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ ((2 : ℝ) ^ (n - 1))⁻¹ by positivity)
      linarith
    rw [← hchoose_eq] at hkey
    have hmul : ((u : ℝ) / (n : ℝ)) ^ n * (Nat.factorial n : ℝ) ≤
        ((4 / 3 : ℝ) * ((2 : ℝ) ^ (n - 1))⁻¹ * (u.choose n : ℝ)) * (Nat.factorial n : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hfact_pos
  have hcomp : (4 / 3 : ℝ) * (2 : ℝ) ^ (1 - (n : ℝ)) ≤ (n : ℝ) ^ (-(n : ℝ) / 24) := by
    have h64 : (2 : ℝ) ^ (-(n : ℝ) / 4) ≤ (n : ℝ) ^ (-(n : ℝ) / 24) := by
      have hle64 : (n : ℝ) ≤ (64 : ℝ) := by exact_mod_cast le_of_lt hn64
      have hexp_nonpos : -(n : ℝ) / 24 ≤ 0 := by linarith [show (0 : ℝ) ≤ n by positivity]
      have hpow : (64 : ℝ) ^ (-(n : ℝ) / 24) ≤ (n : ℝ) ^ (-(n : ℝ) / 24) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle64 hexp_nonpos
      have h64_eq : (64 : ℝ) ^ (-(n : ℝ) / 24) = (2 : ℝ) ^ (-(n : ℝ) / 4) := by
        have h26 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
        rw [h26, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      linarith
    have h2le : (4 / 3 : ℝ) * (2 : ℝ) ^ (1 - (n : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) := by
      by_cases hn2eq : n = 2
      · subst hn2eq
        push_cast
        have h1 : (2 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 2 := by
          rw [show (1 - (2 : ℝ)) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
          norm_num
        rw [h1]
        have hsq : ((2 / 3 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (-(2 : ℝ) / 4)) ^ 2 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 : ℝ) / 4) := by positivity
        nlinarith
      · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
        have h43 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
          have hsq : ((4 / 3 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
          nlinarith
        calc
          (4 / 3 : ℝ) * (2 : ℝ) ^ (1 - (n : ℝ))
            ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 - (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h43 (by positivity)
          _ = (2 : ℝ) ^ ((1 / 2 : ℝ) + (1 - (n : ℝ))) :=
              (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact le_trans h2le h64
  exact le_trans hbase (le_trans hratio hcomp)

/-- Elementary floor-logarithm bound: for every real `x ≥ 2`,
`(1 / 2) * log₂ x ≤ log₂ ⌊x⌋`. -/
theorem half_logb_le_logb_floor {x : ℝ} (hx : 2 ≤ x) :
    (1 / 2 : ℝ) * Real.logb 2 x ≤ Real.logb 2 (Nat.floor x : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hfl2 : 2 ≤ Nat.floor x := Nat.le_floor hx
  have hsq : x ≤ ((Nat.floor x : ℝ)) ^ 2 := by
    have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have hge2 : (2 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hfl2
    nlinarith
  have hlog : Real.logb 2 x ≤ Real.logb 2 (((Nat.floor x : ℝ)) ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num) hx0 hsq
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- Helper: rewrite `k ^ (-(a))` in base `2` for positive `k`. -/
private lemma rpow_neg_eq_two_rpow {k a : ℝ} (hk : 0 < k) :
    k ^ (-a) = (2 : ℝ) ^ (-(a * Real.logb 2 k)) := by
  have h1 : k = (2 : ℝ) ^ Real.logb 2 k :=
    (Real.rpow_logb (by norm_num) (by norm_num) hk).symm
  conv_lhs => rw [h1]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Section 4 Reduction (lines 150–160): assuming that for every `k ≥ 2` there exists a
distribution on `IncSeq (2 ^ (2 ^ (k ^ 3))) k` where every coloring succeeds with probability at
most `k ^ (-(c * k))` (for `c > 0`), we obtain for every `ε > 0` an explicit constant `c'(ε) > 0`
and threshold `N₀(ε)` such that for all `n ≥ N₀(ε)` and all `u` with `(1 + ε) * n ≤ u`, there
exists a distribution `P : PMF (IncSeq u n)` where every coloring succeeds with probability at
most `2 ^ (-(c'(ε) * n * min (iterLog3 (u / n)) (log₂ n)))`. -/
theorem reduction_to_large_universe {c : ℝ} (hc : 0 < c)
    (hLarge : ∀ k : ℕ, 2 ≤ k →
      ∃ P : PMF (IncSeq (2 ^ (2 ^ (k ^ 3))) k), ∀ f : Coloring (2 ^ (2 ^ (k ^ 3))) k,
        (P.toOuterMeasure {x | Encodes f x}).toReal ≤ (k : ℝ) ^ (-(c * (k : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (c' : ℝ) (N₀ : ℕ), 0 < c' ∧ ∀ {u n : ℕ}, N₀ ≤ n → (1 + ε) * (n : ℝ) ≤ (u : ℝ) →
      ∃ P : PMF (IncSeq u n), ∀ f : Coloring u n,
        (P.toOuterMeasure {x | Encodes f x}).toReal ≤
          (2 : ℝ) ^
            (-(c' * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)))) := by
  let cLin : ℝ := ε * Real.logb 2 ((1 + ε) / ε)
  have hcLin_pos : 0 < cLin := by
    have hgt1 : 1 < (1 + ε) / ε := by
      rw [one_lt_div hε]
      linarith
    exact mul_pos hε (Real.logb_pos (by norm_num) hgt1)
  let c' : ℝ := min (c / 12) (cLin / 6)
  have hc'_pos : 0 < c' := lt_min (by positivity) (by positivity)
  let N₀ : ℕ := max 4 (Nat.ceil ((8 / cLin) ^ 2) + 1)
  refine ⟨c', N₀, hc'_pos, ?_⟩
  intro u n hnN hu_ge
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hnN
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnu : n < u := by
    have : (n : ℝ) < (u : ℝ) := by nlinarith
    exact_mod_cast this
  have hu_pos : (0 : ℝ) < u := by
    have : 0 < u := lt_trans (by omega : 0 < n) hnu
    exact_mod_cast this
  -- Case (i): `u ≥ 2 ^ (2 ^ (n ^ 3))`
  by_cases hCase1 : 2 ^ (2 ^ (n ^ 3)) ≤ u
  · obtain ⟨Psmall, hPsmall⟩ := hLarge n hn2
    let emb : IncSeq (2 ^ (2 ^ (n ^ 3))) n → IncSeq u n := fun x =>
      x.trans (Fin.castLEOrderEmb hCase1)
    refine ⟨Psmall.map emb, ?_⟩
    intro f
    let fRestr : Coloring (2 ^ (2 ^ (n ^ 3))) n := fun a => f (Fin.castLE hCase1 a)
    have hset : emb ⁻¹' {x | Encodes f x} = {x | Encodes fRestr x} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, encodes_iff]
      rfl
    have hmap : ((Psmall.map emb).toOuterMeasure {x | Encodes f x}).toReal =
        (Psmall.toOuterMeasure {x | Encodes fRestr x}).toReal := by
      rw [PMF.toOuterMeasure_map_apply, hset]
    rw [hmap]
    refine le_trans (hPsmall fRestr) ?_
    rw [rpow_neg_eq_two_rpow hn_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hmin_le : min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) ≤
        Real.logb 2 (n : ℝ) := min_le_right _ _
    have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
    have hc'_le : c' ≤ c := le_trans (min_le_left _ _) (by linarith)
    have h1 : c' * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) ≤
        c' * (n : ℝ) * Real.logb 2 (n : ℝ) :=
      mul_le_mul_of_nonneg_left hmin_le (by positivity)
    have h2 : c' * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ c * (n : ℝ) * Real.logb 2 (n : ℝ) := by
      have hnn : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
      nlinarith
    linarith
  -- Case (ii): `(1 + ε) * n ≤ u < 2 ^ 256 * n`
  · by_cases hCase2 : u < 2 ^ 256 * n
    · refine ⟨uniformIncSeq (le_of_lt hnu), ?_⟩
      intro f
      have hprob := uniform_encoding_prob_le (by omega) (le_of_lt hnu) f
      have hchoose_pos : (0 : ℝ) < (u.choose n : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hnu))
      have hratio_pos : 0 < ((u : ℝ) / (n : ℝ)) ^ n / (u.choose n : ℝ) := by positivity
      have hlogn_sqrt : Real.logb 2 (n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hln_sqrt : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos hsqrt_pos) (by linarith)
        have hln_n : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          rw [Real.log_sqrt (le_of_lt hn_pos)] at hln_sqrt
          linarith
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        rw [Real.logb, div_le_iff₀ (by linarith)]
        nlinarith
      have htail_le : Real.logb 2 (n : ℝ) / 2 + 2 ≤ (cLin / 2) * (n : ℝ) := by
        have hn_big : (8 / cLin) ^ 2 ≤ (n : ℝ) := by
          have hceil : Nat.ceil ((8 / cLin) ^ 2) ≤ n := by
            have := le_trans (le_max_right 4 _) hnN
            omega
          exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil)
        have hsqrt_ge : 8 / cLin ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_sq (show 0 ≤ 8 / cLin by positivity)]
          exact Real.sqrt_le_sqrt hn_big
        have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
        have hmul_sq : 4 * Real.sqrt (n : ℝ) ≤ (cLin / 2) * (n : ℝ) := by
          have h1 : 4 * Real.sqrt (n : ℝ) ≤ (cLin / 2) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
            have h2 : 4 ≤ (cLin / 2) * Real.sqrt (n : ℝ) := by
              have h3 := mul_le_mul_of_nonneg_left hsqrt_ge (show 0 ≤ cLin / 2 by positivity)
              field_simp [ne_of_gt hcLin_pos] at h3
              linarith
            nlinarith
          rwa [mul_assoc, Real.mul_self_sqrt (le_of_lt hn_pos)] at h1
        linarith
      have hlog_ratio : Real.logb 2 (((u : ℝ) / (n : ℝ)) ^ n / (u.choose n : ℝ)) ≤
          -(cLin / 2) * (n : ℝ) := by
        rw [Real.logb_div (by positivity) (ne_of_gt hchoose_pos), Real.logb_pow]
        have hent := logb_choose_ge_entropy (by omega : 0 < n) hnu
        set t : ℝ := ((u - n : ℕ) : ℝ) / (n : ℝ)
        have ht_ge : ε ≤ t := by
          rw [le_div_iff₀ hn_pos, Nat.cast_sub (le_of_lt hnu)]
          linarith
        have ht_eq :
            ((u - n : ℕ) : ℝ) * Real.logb 2 ((u : ℝ) / ((u - n : ℕ) : ℝ)) =
            (n : ℝ) * (t * Real.logb 2 ((1 + t) / t)) := by
          have hun_pos : (0 : ℝ) < (u - n : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnu)
          have h1 : (1 + t) / t = (u : ℝ) / ((u - n : ℕ) : ℝ) := by
            simp only [t]
            field_simp [ne_of_gt hn_pos, ne_of_gt hun_pos]
            rw [Nat.cast_sub (le_of_lt hnu)]
            ring
          rw [h1]
          simp only [t]
          field_simp [ne_of_gt hn_pos]
        have hlin : (n : ℝ) * cLin ≤
            ((u - n : ℕ) : ℝ) * Real.logb 2 ((u : ℝ) / ((u - n : ℕ) : ℝ)) := by
          rw [ht_eq]
          exact mul_le_mul_of_nonneg_left (mul_logb_one_add_div_mono hε ht_ge) (le_of_lt hn_pos)
        linarith
      have hiter_le : iterLog3 ((u : ℝ) / (n : ℝ)) ≤ 3 := by
        have hratio_le : (u : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by
          rw [div_le_iff₀ hn_pos]
          exact_mod_cast le_of_lt hCase2
        exact (iterLog3_mono hratio_le).trans_eq iterLog3_two_pow_256
      calc
        ((uniformIncSeq (le_of_lt hnu)).toOuterMeasure {x | Encodes f x}).toReal
          ≤ ((u : ℝ) / (n : ℝ)) ^ n / (u.choose n : ℝ) := hprob
        _ = (2 : ℝ) ^ (Real.logb 2 (((u : ℝ) / (n : ℝ)) ^ n / (u.choose n : ℝ))) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hratio_pos).symm
        _ ≤ (2 : ℝ) ^ (-(cLin / 2) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_ratio
        _ ≤ (2 : ℝ) ^ (-(c' * (n : ℝ) *
              min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)))) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hmin_le : min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) ≤ 3 :=
              le_trans (min_le_left _ _) hiter_le
            have hc'_le : c' ≤ cLin / 6 := min_le_right _ _
            have h1 : c' * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) ≤
                c' * (n : ℝ) * 3 := mul_le_mul_of_nonneg_left hmin_le (by positivity)
            have h2 : c' * (n : ℝ) * 3 ≤ (cLin / 2) * (n : ℝ) := by nlinarith
            linarith
    -- Case (iii): `2 ^ 256 * n ≤ u < 2 ^ (2 ^ (n ^ 3))`
    · push Not at hCase1 hCase2
      have hlog1_ge : (256 : ℝ) ≤ Real.logb 2 ((u : ℝ) / (n : ℝ)) := by
        calc
          (256 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (256 : ℕ)) := by
            simpa using (Real.logb_two_pow 256).symm
          _ ≤ Real.logb 2 ((u : ℝ) / (n : ℝ)) := by
            refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
            rw [le_div_iff₀ hn_pos]
            exact_mod_cast hCase2
      have hlog2_ge : (8 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((u : ℝ) / (n : ℝ))) := by
        calc
          (8 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) := by
            simpa using (Real.logb_two_pow 8).symm
          _ ≤ Real.logb 2 (Real.logb 2 ((u : ℝ) / (n : ℝ))) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; linarith)
      let x : ℝ := (Real.logb 2 (Real.logb 2 ((u : ℝ) / (n : ℝ)))) ^ ((1 : ℝ) / 3)
      have hx_ge2 : 2 ≤ x := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          _ ≤ x := Real.rpow_le_rpow (by norm_num) (by norm_num; linarith) (by norm_num)
      let nBar : ℕ := Nat.floor x
      have hnBar2 : 2 ≤ nBar := Nat.le_floor hx_ge2
      have hnBar_pos : 0 < nBar := by omega
      have hnBar_le_x : (nBar : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hx_lt_n : x < (n : ℝ) := by
        have hu_lt : (u : ℝ) < (2 : ℝ) ^ (2 ^ (n ^ 3) : ℕ) := by exact_mod_cast hCase1
        have hdiv_lt : (u : ℝ) / (n : ℝ) < (2 : ℝ) ^ (2 ^ (n ^ 3) : ℕ) := by
          refine lt_of_le_of_lt ?_ hu_lt
          exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n by omega))
        have hl1 : Real.logb 2 ((u : ℝ) / (n : ℝ)) < ((2 ^ (n ^ 3) : ℕ) : ℝ) := by
          calc
            Real.logb 2 ((u : ℝ) / (n : ℝ))
              < Real.logb 2 ((2 : ℝ) ^ (2 ^ (n ^ 3) : ℕ)) :=
                Real.logb_lt_logb (by norm_num) (div_pos hu_pos hn_pos) hdiv_lt
            _ = ((2 ^ (n ^ 3) : ℕ) : ℝ) := Real.logb_two_pow _
        have hl2 : Real.logb 2 (Real.logb 2 ((u : ℝ) / (n : ℝ))) < (n : ℝ) ^ (3 : ℕ) := by
          calc
            Real.logb 2 (Real.logb 2 ((u : ℝ) / (n : ℝ)))
              < Real.logb 2 ((2 : ℝ) ^ (n ^ 3 : ℕ)) := by
                refine Real.logb_lt_logb (by norm_num) (by linarith) ?_
                simpa using hl1
            _ = ((n ^ 3 : ℕ) : ℝ) := Real.logb_two_pow _
            _ = (n : ℝ) ^ (3 : ℕ) := by push_cast; rfl
        calc
          x < ((n : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
            refine Real.rpow_lt_rpow (by linarith) ?_ (by norm_num)
            simpa [Real.rpow_natCast] using hl2
          _ = (n : ℝ) := by
            rw [← Real.rpow_mul (le_of_lt hn_pos)]
            norm_num
      have hnBar_le_n : nBar ≤ n := by
        have : (nBar : ℝ) < (n : ℝ) := lt_of_le_of_lt hnBar_le_x hx_lt_n
        exact_mod_cast le_of_lt this
      let uSmall : ℕ := 2 ^ (2 ^ (nBar ^ 3))
      have huSmall_le_div : (uSmall : ℝ) ≤ (u : ℝ) / (n : ℝ) := by
        have hcube : (nBar : ℝ) ^ (3 : ℕ) ≤ Real.logb 2 (Real.logb 2 ((u : ℝ) / (n : ℝ))) := by
          calc
            (nBar : ℝ) ^ (3 : ℕ) ≤ x ^ (3 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hnBar_le_x 3
            _ = Real.logb 2 (Real.logb 2 ((u : ℝ) / (n : ℝ))) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
              norm_num
        have hpow1 : ((2 ^ (nBar ^ 3) : ℕ) : ℝ) ≤ Real.logb 2 ((u : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
            (show 0 < Real.logb 2 ((u : ℝ) / (n : ℝ)) by linarith)]
          calc
            ((2 ^ (nBar ^ 3) : ℕ) : ℝ) = (2 : ℝ) ^ ((nBar ^ 3 : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]; push_cast; rfl
            _ = (2 : ℝ) ^ ((nBar : ℝ) ^ (3 : ℕ)) := by push_cast; rfl
            _ ≤ (2 : ℝ) ^ (Real.logb 2 (Real.logb 2 ((u : ℝ) / (n : ℝ)))) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hcube
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          (div_pos hu_pos hn_pos)]
        calc
          (uSmall : ℝ) = (2 : ℝ) ^ ((2 ^ (nBar ^ 3) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
            simp only [uSmall, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ (2 : ℝ) ^ (Real.logb 2 ((u : ℝ) / (n : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow1
      have hfit : (n / nBar) * uSmall + (n % nBar) ≤ u := by
        have hmul_u : n * uSmall ≤ u := by
          have : (n : ℝ) * (uSmall : ℝ) ≤ (u : ℝ) := by
            rwa [le_div_iff₀ hn_pos, mul_comm] at huSmall_le_div
          exact_mod_cast this
        by_cases hrem : n % nBar = 0
        · rw [hrem, add_zero]
          exact le_trans (Nat.mul_le_mul_right uSmall (Nat.div_le_self n nBar)) hmul_u
        · have hq_pos : 1 ≤ n / nBar := Nat.div_pos hnBar_le_n hnBar_pos
          have hqn : (n / nBar) * nBar + (n % nBar) = n := by
            simpa [mul_comm] using Nat.div_add_mod n nBar
          have hq1_le : n / nBar + 1 ≤ n := by
            have h2q : 2 * (n / nBar) ≤ (n / nBar) * nBar := by
              simpa [mul_comm] using Nat.mul_le_mul_left (n / nBar) hnBar2
            omega
          have hrem_le : n % nBar ≤ uSmall := by
            have h1 : n % nBar < nBar := Nat.mod_lt n hnBar_pos
            have h2 : nBar ≤ 2 ^ (nBar ^ 3) :=
              le_trans (Nat.le_self_pow (by norm_num) nBar) (le_of_lt Nat.lt_two_pow_self)
            have h3 : 2 ^ (nBar ^ 3) ≤ uSmall := le_of_lt Nat.lt_two_pow_self
            omega
          calc
            (n / nBar) * uSmall + (n % nBar)
              ≤ (n / nBar) * uSmall + uSmall := Nat.add_le_add_left hrem_le _
            _ = (n / nBar + 1) * uSmall := by ring
            _ ≤ n * uSmall := Nat.mul_le_mul_right uSmall hq1_le
            _ ≤ u := hmul_u
      obtain ⟨Psmall, hPsmall⟩ := hLarge nBar hnBar2
      obtain ⟨Pbig, hPbig⟩ := blockProduct_encoding_prob_le hnBar_pos hfit Psmall hPsmall
      refine ⟨Pbig, ?_⟩
      intro f
      refine le_trans (hPbig f) ?_
      have hnBar_real_pos : (0 : ℝ) < (nBar : ℝ) := by positivity
      have hpow_rewrite :
          ((nBar : ℝ) ^ (-(c * (nBar : ℝ)))) ^ (n / nBar) =
            (2 : ℝ) ^ (-(c * (((n / nBar) * nBar : ℕ) : ℝ) * Real.logb 2 (nBar : ℝ))) := by
        rw [← Real.rpow_natCast ((nBar : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hnBar_real_pos),
          show -(c * (nBar : ℝ)) * ((n / nBar : ℕ) : ℝ) = -(c * (((n / nBar) * nBar : ℕ) : ℝ)) by
            push_cast; ring,
          rpow_neg_eq_two_rpow hnBar_real_pos]
      rw [hpow_rewrite]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hqn_ge : (n : ℝ) / 2 ≤ (((n / nBar) * nBar : ℕ) : ℝ) := by
        have hq_pos : 1 ≤ n / nBar := Nat.div_pos hnBar_le_n hnBar_pos
        have hdiv : n < (n / nBar + 1) * nBar := by
          have := Nat.div_add_mod n nBar
          have := Nat.mod_lt n hnBar_pos
          nlinarith
        have h2 : n ≤ 2 * ((n / nBar) * nBar) := by nlinarith
        have h2R : (n : ℝ) ≤ 2 * (((n / nBar) * nBar : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      have hlog_nBar : (1 / 6 : ℝ) * iterLog3 ((u : ℝ) / (n : ℝ)) ≤ Real.logb 2 (nBar : ℝ) := by
        have hge16 : (16 : ℝ) ≤ (u : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]
          have h16 : 16 * n ≤ 2 ^ 256 * n := Nat.mul_le_mul_right n (by norm_num)
          exact_mod_cast le_trans h16 hCase2
        rw [iterLog3_of_ge_sixteen hge16]
        have hfl := half_logb_le_logb_floor hx_ge2
        have hlogx : Real.logb 2 x =
            (1 / 3 : ℝ) * Real.logb 2 (Real.logb 2 (Real.logb 2 ((u : ℝ) / (n : ℝ)))) := by
          simp only [x]
          rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
        rw [hlogx] at hfl
        linarith
      have hiter_nn : 0 ≤ iterLog3 ((u : ℝ) / (n : ℝ)) := le_of_lt (iterLog3_pos _)
      have hmin_le : min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) ≤
          iterLog3 ((u : ℝ) / (n : ℝ)) := min_le_left _ _
      have hc'_le : c' ≤ c / 12 := min_le_left _ _
      have hprod_ge :
          (c / 12) * (n : ℝ) * iterLog3 ((u : ℝ) / (n : ℝ)) ≤
            c * (((n / nBar) * nBar : ℕ) : ℝ) * Real.logb 2 (nBar : ℝ) := by
        have h1 : ((n : ℝ) / 2) * ((1 / 6 : ℝ) * iterLog3 ((u : ℝ) / (n : ℝ))) ≤
            (((n / nBar) * nBar : ℕ) : ℝ) * Real.logb 2 (nBar : ℝ) :=
          mul_le_mul hqn_ge hlog_nBar (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
        linarith
      have h1 : c' * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) ≤
          c' * (n : ℝ) * iterLog3 ((u : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hmin_le (by positivity)
      have h2 : c' * (n : ℝ) * iterLog3 ((u : ℝ) / (n : ℝ)) ≤
          (c / 12) * (n : ℝ) * iterLog3 ((u : ℝ) / (n : ℝ)) := by
        have hnn : 0 ≤ (n : ℝ) * iterLog3 ((u : ℝ) / (n : ℝ)) := by positivity
        nlinarith
      linarith

end Papers.arxiv_2403_07760
