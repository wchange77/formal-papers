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

import Papers.arxiv_2405_20424.PlanarK33
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional 6-Point Euclidean Matching Bound

Establishes the fractional matching inequality on six planar points used in our unconditional
proof of Fingerhut's 6-point ellipse intersection theorem (`Papers.arxiv_2405_20424.ThreeLocal`):
if `{(p 0, p 1), (p 2, p 3), (p 4, p 5)}` is a maximum Euclidean matching on `p : Fin 6 → Plane`,
and `x : Fin 6 → Fin 6 → ℝ` is symmetric, non-negative, and pair-balanced
(`∑ v, x (2i) v = ∑ v, x (2i+1) v = λ i`), then
`(1/2) * ∑ u, ∑ v, x u v * dist (p u) (p v) ≤ ∑ i : Fin 3, λ i * dist (p (2i)) (p (2i+1))`.

The proof combines a closed-form 3-step self-loop elimination (via the triangle inequality) with
strong induction over the `D_3` root-system cone of balanced inter-pair weights, peeling 2-swaps,
3-cycles, and planar duplicate-edge 4-stars (`planar_duplicate_edge_le`).

## Main results

* `Papers.arxiv_2405_20424.fractional_six_matching_le`
-/

public section

namespace Papers.arxiv_2405_20424

section FractionalSix

/-- Total weighted distance `(1/2) ∑ u, ∑ v, x u v * dist (p u) (p v)` of a symmetric matrix. -/
private noncomputable def matWeight (p : Fin 6 → Plane) (x : Fin 6 → Fin 6 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin 6, ∑ v : Fin 6, x u v * dist (p u) (p v)

private def pairIndex (u : Fin 6) : Fin 3 :=
  match u with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2

private def partner (u : Fin 6) : Fin 6 :=
  match u with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

private lemma partner_invol (u : Fin 6) : partner (partner u) = u := by fin_cases u <;> rfl

private lemma pairIndex_partner (u : Fin 6) : pairIndex (partner u) = pairIndex u := by
  fin_cases u <;> rfl

private lemma partner_ne (u : Fin 6) : partner u ≠ u := by fin_cases u <;> decide

/-- A permutation of `Fin 6` preserving the canonical matching `{(0,1), (2,3), (4,5)}`. -/
private def IsMatchPerm (σ : Equiv.Perm (Fin 6)) : Prop :=
  ∀ u : Fin 6, σ (partner u) = partner (σ u)

private lemma matchPerm_pair_sum {σ : Equiv.Perm (Fin 6)} (hσ : IsMatchPerm σ)
    (g : Fin 6 → Fin 6 → ℝ) (hgsym : ∀ u v, g u v = g v u) :
    g (σ 0) (σ 1) + g (σ 2) (σ 3) + g (σ 4) (σ 5) = g 0 1 + g 2 3 + g 4 5 := by
  have h1 : ∑ u : Fin 6, g (σ u) (partner (σ u)) = ∑ u : Fin 6, g u (partner u) :=
    Equiv.sum_comp σ (fun u ↦ g u (partner u))
  have h2 : ∑ u : Fin 6, g (σ u) (partner (σ u)) =
      2 * (g (σ 0) (σ 1) + g (σ 2) (σ 3) + g (σ 4) (σ 5)) := by
    simp only [Fin.sum_univ_six]
    rw [← hσ 0, ← hσ 1, ← hσ 2, ← hσ 3, ← hσ 4, ← hσ 5]
    change g (σ 0) (σ 1) + g (σ 1) (σ 0) + g (σ 2) (σ 3) + g (σ 3) (σ 2) +
        g (σ 4) (σ 5) + g (σ 5) (σ 4) = _
    rw [hgsym (σ 1) (σ 0), hgsym (σ 3) (σ 2), hgsym (σ 5) (σ 4)]; ring
  have h3 : ∑ u : Fin 6, g u (partner u) = 2 * (g 0 1 + g 2 3 + g 4 5) := by
    simp only [Fin.sum_univ_six]
    change g 0 1 + g 1 0 + g 2 3 + g 3 2 + g 4 5 + g 5 4 = _
    rw [hgsym 1 0, hgsym 3 2, hgsym 5 4]; ring
  linarith

private lemma exists_third_pair (a b : Fin 6) (hab : pairIndex a ≠ pairIndex b) :
    ∃ c : Fin 6, pairIndex a ≠ pairIndex c ∧ pairIndex b ≠ pairIndex c := by
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd rfl hab
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩
    | exact ⟨4, by decide, by decide⟩

private lemma exists_matchPerm_of_distinct_pairs (a b c : Fin 6)
    (hab : pairIndex a ≠ pairIndex b) (hbc : pairIndex b ≠ pairIndex c)
    (hac : pairIndex a ≠ pairIndex c) :
    ∃ σ : Equiv.Perm (Fin 6), IsMatchPerm σ ∧
      σ 0 = a ∧ σ 1 = partner a ∧ σ 2 = b ∧ σ 3 = partner b ∧ σ 4 = c ∧ σ 5 = partner c := by
  let f : Fin 6 → Fin 6 := fun i ↦ match i with
    | 0 => a | 1 => partner a | 2 => b | 3 => partner b | 4 => c | 5 => partner c
  have hfinj : Function.Injective f := by
    intro i j hij
    have hpi := congrArg pairIndex hij
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, f] at hij hpi
    all_goals first
      | rfl
      | exact absurd hij (partner_ne _).symm
      | exact absurd hij (partner_ne _)
      | (rw [pairIndex_partner] at hpi; exact absurd hpi hab)
      | (rw [pairIndex_partner] at hpi; exact absurd hpi hab.symm)
      | (rw [pairIndex_partner] at hpi; exact absurd hpi hbc)
      | (rw [pairIndex_partner] at hpi; exact absurd hpi hbc.symm)
      | (rw [pairIndex_partner] at hpi; exact absurd hpi hac)
      | (rw [pairIndex_partner] at hpi; exact absurd hpi hac.symm)
      | (rw [pairIndex_partner, pairIndex_partner] at hpi; exact absurd hpi hab)
      | (rw [pairIndex_partner, pairIndex_partner] at hpi; exact absurd hpi hab.symm)
      | (rw [pairIndex_partner, pairIndex_partner] at hpi; exact absurd hpi hbc)
      | (rw [pairIndex_partner, pairIndex_partner] at hpi; exact absurd hpi hbc.symm)
      | (rw [pairIndex_partner, pairIndex_partner] at hpi; exact absurd hpi hac)
      | (rw [pairIndex_partner, pairIndex_partner] at hpi; exact absurd hpi hac.symm)
      | exact absurd hpi hab | exact absurd hpi hab.symm
      | exact absurd hpi hbc | exact absurd hpi hbc.symm
      | exact absurd hpi hac | exact absurd hpi hac.symm
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨σ, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro u; fin_cases u <;> first | rfl | exact (partner_invol _).symm

private lemma isMatchPerm_pairIndex_ne {σ : Equiv.Perm (Fin 6)} (hσ : IsMatchPerm σ)
    {u v : Fin 6} (huv : pairIndex u ≠ pairIndex v) : pairIndex (σ u) ≠ pairIndex (σ v) := by
  intro heq
  have hor : ∀ x y : Fin 6, pairIndex x = pairIndex y → x = y ∨ x = partner y := by decide
  rcases hor (σ u) (σ v) heq with h | h
  · exact huv (by rw [σ.injective h])
  · rw [← hσ v] at h
    have hu : u = partner v := σ.injective h
    exact huv (by rw [hu, pairIndex_partner])

/-- Step 1 of self-loop removal: eliminate `x 0 0` and `x 1 1` assuming `x 1 1 ≤ x 0 0`. -/
private lemma remove_self_loop_01_le (p : Fin 6 → Plane) (x : Fin 6 → Fin 6 → ℝ)
    (hnn : ∀ u v, 0 ≤ x u v) (hsym : ∀ u v, x u v = x v u)
    (hbal0 : ∑ v, x 0 v = ∑ v, x 1 v) (hle : x 1 1 ≤ x 0 0) :
    ∃ x' : Fin 6 → Fin 6 → ℝ,
      (∀ u v, 0 ≤ x' u v) ∧ (∀ u v, x' u v = x' v u) ∧
      (∀ u, ∑ v, x' u v = ∑ v, x u v) ∧
      x' 0 0 = 0 ∧ x' 1 1 = 0 ∧
      (∀ u : Fin 6, u ≠ 0 → u ≠ 1 → x' u u = x u u) ∧
      matWeight p x ≤ matWeight p x' := by
  let s : ℝ := x 0 0 - x 1 1
  let S : ℝ := x 1 2 + x 1 3 + x 1 4 + x 1 5
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hbal_exp : x 0 0 + x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 =
      x 1 0 + x 1 1 + x 1 2 + x 1 3 + x 1 4 + x 1 5 := by
    simpa [Fin.sum_univ_six, add_assoc] using hbal0
  have h10 : x 1 0 = x 0 1 := hsym 1 0
  have hsS : s ≤ S := by
    dsimp [s, S]; linarith [hnn 0 2, hnn 0 3, hnn 0 4, hnn 0 5]
  let α : ℝ := if S = 0 then 0 else s / (2 * S)
  have hα0 : 0 ≤ α := by
    dsimp [α]; split_ifs with hS
    · exact le_rfl
    · exact div_nonneg hs0 (by linarith)
  have hα1 : α ≤ 1 := by
    dsimp [α]; split_ifs with hS
    · exact zero_le_one
    · have hSpos : 0 < S := lt_of_le_of_ne (by linarith) (Ne.symm hS)
      rw [div_le_one (by linarith)]; linarith
  have hαS : α * S = s / 2 := by
    dsimp [α]; split_ifs with hS
    · have hs_z : s = 0 := le_antisymm (by linarith) hs0
      simp [hs_z]
    · field_simp [hS]
  let x' : Fin 6 → Fin 6 → ℝ := fun u v ↦
    if u = 0 ∧ v = 0 then 0
    else if u = 1 ∧ v = 1 then 0
    else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then x 0 1 + x 1 1 + s / 2
    else if u = 0 then x 0 v + α * x 1 v
    else if v = 0 then x u 0 + α * x u 1
    else if u = 1 then x 1 v - α * x 1 v
    else if v = 1 then x u 1 - α * x u 1
    else x u v
  refine ⟨x', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [x']
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · exact le_rfl
    · exact le_rfl
    · linarith [hnn 0 1, hnn 1 1, hs0]
    · exact add_nonneg (hnn 0 v) (mul_nonneg hα0 (hnn 1 v))
    · exact add_nonneg (hnn u 0) (mul_nonneg hα0 (hnn u 1))
    · nlinarith [hnn 1 v, hα0, hα1]
    · nlinarith [hnn u 1, hα0, hα1]
    · exact hnn u v
  · intro u v
    dsimp only [x']
    by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0 <;>
      by_cases hu1 : u = 1 <;> by_cases hv1 : v = 1
    all_goals simp only [hu0, hv0, hu1, hv1, true_and, and_true, false_and, and_false,
      or_true, or_false, ↓reduceIte]
    all_goals first | rfl | exact hsym _ _ | rw [hsym _ 0, hsym _ 1]
  · intro u
    have hsum_α : α * x 1 2 + α * x 1 3 + α * x 1 4 + α * x 1 5 = s / 2 := by
      have : α * x 1 2 + α * x 1 3 + α * x 1 4 + α * x 1 5 = α * S := by dsimp [S]; ring
      linarith
    fin_cases u
    all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals simp only [Fin.sum_univ_six, x', Fin.reduceEq, and_self, and_false, false_and,
      or_false, false_or, ↓reduceIte]
    all_goals linarith
  · simp [x']
  · simp [x']
  · intro u hu0 hu1; simp [x', hu0, hu1]
  · have htri : ∀ v : Fin 6, 0 ≤ dist (p 0) (p 1) + dist (p 0) (p v) - dist (p 1) (p v) := by
      intro v; have := dist_triangle (p 1) (p 0) (p v)
      rw [dist_comm (p 1) (p 0)] at this; linarith
    have hdiff : matWeight p x' - matWeight p x =
        x 1 1 * dist (p 0) (p 1) +
        α * x 1 2 * (dist (p 0) (p 1) + dist (p 0) (p 2) - dist (p 1) (p 2)) +
        α * x 1 3 * (dist (p 0) (p 1) + dist (p 0) (p 3) - dist (p 1) (p 3)) +
        α * x 1 4 * (dist (p 0) (p 1) + dist (p 0) (p 4) - dist (p 1) (p 4)) +
        α * x 1 5 * (dist (p 0) (p 1) + dist (p 0) (p 5) - dist (p 1) (p 5)) := by
      have hαS' : s / 2 = α * x 1 2 + α * x 1 3 + α * x 1 4 + α * x 1 5 := by
        have : α * S = α * x 1 2 + α * x 1 3 + α * x 1 4 + α * x 1 5 := by dsimp [S]; ring
        linarith
      simp only [matWeight, Fin.sum_univ_six, x', Fin.reduceEq, and_self, and_false, false_and,
        or_false, false_or, ↓reduceIte, dist_self, mul_zero]
      rw [hsym 1 0, hsym 2 0, hsym 3 0, hsym 4 0, hsym 5 0,
        hsym 2 1, hsym 3 1, hsym 4 1, hsym 5 1,
        dist_comm (p 1) (p 0), dist_comm (p 2) (p 0), dist_comm (p 3) (p 0),
        dist_comm (p 4) (p 0), dist_comm (p 5) (p 0),
        dist_comm (p 2) (p 1), dist_comm (p 3) (p 1), dist_comm (p 4) (p 1), dist_comm (p 5) (p 1)]
      rw [hαS']; ring
    have hge : 0 ≤ matWeight p x' - matWeight p x := by
      rw [hdiff]
      have t0 : 0 ≤ x 1 1 * dist (p 0) (p 1) := mul_nonneg (hnn 1 1) dist_nonneg
      have t2 : 0 ≤ α * x 1 2 * (dist (p 0) (p 1) + dist (p 0) (p 2) - dist (p 1) (p 2)) :=
        mul_nonneg (mul_nonneg hα0 (hnn 1 2)) (htri 2)
      have t3 : 0 ≤ α * x 1 3 * (dist (p 0) (p 1) + dist (p 0) (p 3) - dist (p 1) (p 3)) :=
        mul_nonneg (mul_nonneg hα0 (hnn 1 3)) (htri 3)
      have t4 : 0 ≤ α * x 1 4 * (dist (p 0) (p 1) + dist (p 0) (p 4) - dist (p 1) (p 4)) :=
        mul_nonneg (mul_nonneg hα0 (hnn 1 4)) (htri 4)
      have t5 : 0 ≤ α * x 1 5 * (dist (p 0) (p 1) + dist (p 0) (p 5) - dist (p 1) (p 5)) :=
        mul_nonneg (mul_nonneg hα0 (hnn 1 5)) (htri 5)
      linarith
    linarith

private lemma remove_self_loop_01 (p : Fin 6 → Plane) (x : Fin 6 → Fin 6 → ℝ)
    (hnn : ∀ u v, 0 ≤ x u v) (hsym : ∀ u v, x u v = x v u)
    (hbal0 : ∑ v, x 0 v = ∑ v, x 1 v) :
    ∃ x' : Fin 6 → Fin 6 → ℝ,
      (∀ u v, 0 ≤ x' u v) ∧ (∀ u v, x' u v = x' v u) ∧
      (∀ u, ∑ v, x' u v = ∑ v, x u v) ∧
      x' 0 0 = 0 ∧ x' 1 1 = 0 ∧
      (∀ u : Fin 6, u ≠ 0 → u ≠ 1 → x' u u = x u u) ∧
      matWeight p x ≤ matWeight p x' := by
  by_cases hle : x 1 1 ≤ x 0 0
  · exact remove_self_loop_01_le p x hnn hsym hbal0 hle
  · push Not at hle
    let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 1
    let y : Fin 6 → Fin 6 → ℝ := fun u v ↦ x (σ u) (σ v)
    have hy_bal : ∑ v, y 0 v = ∑ v, y 1 v := by
      have h0 : ∑ v, y 0 v = ∑ v, x 1 v := by
        simpa [y, σ] using Equiv.sum_comp σ (fun v ↦ x 1 v)
      have h1 : ∑ v, y 1 v = ∑ v, x 0 v := by
        simpa [y, σ] using Equiv.sum_comp σ (fun v ↦ x 0 v)
      linarith
    obtain ⟨y', hnn', hsym', hrow', h00, h11, hdiag, hw'⟩ := remove_self_loop_01_le (p ∘ σ) y
      (fun u v ↦ hnn _ _) (fun u v ↦ hsym _ _) hy_bal (by simpa [y, σ] using hle.le)
    let x' : Fin 6 → Fin 6 → ℝ := fun u v ↦ y' (σ u) (σ v)
    refine ⟨x', fun u v ↦ hnn' _ _, fun u v ↦ hsym' _ _, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      have h1 : ∑ v, x' u v = ∑ v, y' (σ u) v := Equiv.sum_comp σ (fun v ↦ y' (σ u) v)
      have h2 : ∑ v, y (σ u) v = ∑ v, x u v := by
        have hσσ : σ (σ u) = u := by simp [σ]
        simpa [y, hσσ] using Equiv.sum_comp σ (fun v ↦ x u v)
      rw [h1, hrow', h2]
    · simpa [x', σ] using h11
    · simpa [x', σ] using h00
    · intro u hu0 hu1
      have hσu : σ u = u := Equiv.swap_apply_of_ne_of_ne hu0 hu1
      simpa [x', y, hσu] using hdiag u hu0 hu1
    · have hw1 : matWeight (p ∘ σ) y = matWeight p x := by
        dsimp only [matWeight, y, Function.comp]; congr 1
        rw [Equiv.sum_comp σ (fun u ↦ ∑ v, x u (σ v) * dist (p u) (p (σ v)))]
        congr 1; ext u; exact Equiv.sum_comp σ (fun v ↦ x u v * dist (p u) (p v))
      have hw2 : matWeight (p ∘ σ) y' = matWeight p x' := by
        dsimp only [matWeight, x', Function.comp]; congr 1
        rw [← Equiv.sum_comp σ (fun u ↦ ∑ v, y' u v * dist (p (σ u)) (p (σ v)))]
        congr 1; ext u
        rw [← Equiv.sum_comp σ (fun v ↦ y' (σ u) v * dist (p (σ (σ u))) (p (σ v)))]
        congr 1; ext v; simp [σ]
      linarith

private lemma remove_all_self_loops (p : Fin 6 → Plane) (x : Fin 6 → Fin 6 → ℝ)
    (hnn : ∀ u v, 0 ≤ x u v) (hsym : ∀ u v, x u v = x v u)
    (hbal0 : ∑ v, x 0 v = ∑ v, x 1 v) (hbal1 : ∑ v, x 2 v = ∑ v, x 3 v)
    (hbal2 : ∑ v, x 4 v = ∑ v, x 5 v) :
    ∃ x' : Fin 6 → Fin 6 → ℝ,
      (∀ u v, 0 ≤ x' u v) ∧ (∀ u v, x' u v = x' v u) ∧
      (∀ u, ∑ v, x' u v = ∑ v, x u v) ∧
      (∀ u, x' u u = 0) ∧
      matWeight p x ≤ matWeight p x' := by
  have hstep : ∀ (σ : Equiv.Perm (Fin 6)) (y : Fin 6 → Fin 6 → ℝ),
      (∀ u, σ (σ u) = u) →
      (∀ u v, 0 ≤ y u v) → (∀ u v, y u v = y v u) →
      ∑ v, y (σ 0) v = ∑ v, y (σ 1) v →
      ∃ y' : Fin 6 → Fin 6 → ℝ,
        (∀ u v, 0 ≤ y' u v) ∧ (∀ u v, y' u v = y' v u) ∧
        (∀ u, ∑ v, y' u v = ∑ v, y u v) ∧
        y' (σ 0) (σ 0) = 0 ∧ y' (σ 1) (σ 1) = 0 ∧
        (∀ u, u ≠ σ 0 → u ≠ σ 1 → y' u u = y u u) ∧
        matWeight p y ≤ matWeight p y' := by
    intro σ y hinv hynn hysym hybal
    let z : Fin 6 → Fin 6 → ℝ := fun u v ↦ y (σ u) (σ v)
    have hzbal : ∑ v, z 0 v = ∑ v, z 1 v := by
      have h0 : ∑ v, z 0 v = ∑ v, y (σ 0) v := Equiv.sum_comp σ (fun v ↦ y (σ 0) v)
      have h1 : ∑ v, z 1 v = ∑ v, y (σ 1) v := Equiv.sum_comp σ (fun v ↦ y (σ 1) v)
      linarith
    obtain ⟨z', hznn, hzsym, hzrow, hz00, hz11, hzdiag, hzw⟩ := remove_self_loop_01 (p ∘ σ) z
      (fun u v ↦ hynn _ _) (fun u v ↦ hysym _ _) hzbal
    let y' : Fin 6 → Fin 6 → ℝ := fun u v ↦ z' (σ u) (σ v)
    refine ⟨y', fun u v ↦ hznn _ _, fun u v ↦ hzsym _ _, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      have h1 : ∑ v, y' u v = ∑ v, z' (σ u) v := Equiv.sum_comp σ (fun v ↦ z' (σ u) v)
      have h2 : ∑ v, z (σ u) v = ∑ v, y u v := by
        simpa [z, hinv u] using Equiv.sum_comp σ (fun v ↦ y u v)
      rw [h1, hzrow, h2]
    · simpa [y', hinv 0] using hz00
    · simpa [y', hinv 1] using hz11
    · intro u hu0 hu1
      have hne0 : σ u ≠ 0 := fun h ↦ hu0 (by rw [← hinv u, h])
      have hne1 : σ u ≠ 1 := fun h ↦ hu1 (by rw [← hinv u, h])
      simpa [y', z, hinv u] using hzdiag (σ u) hne0 hne1
    · have hw1 : matWeight (p ∘ σ) z = matWeight p y := by
        dsimp only [matWeight, z, Function.comp]; congr 1
        rw [Equiv.sum_comp σ (fun u ↦ ∑ v, y u (σ v) * dist (p u) (p (σ v)))]
        congr 1; ext u; exact Equiv.sum_comp σ (fun v ↦ y u v * dist (p u) (p v))
      have hw2 : matWeight (p ∘ σ) z' = matWeight p y' := by
        dsimp only [matWeight, y', Function.comp]; congr 1
        rw [← Equiv.sum_comp σ (fun u ↦ ∑ v, z' u v * dist (p (σ u)) (p (σ v)))]
        congr 1; ext u
        rw [← Equiv.sum_comp σ (fun v ↦ z' (σ u) v * dist (p (σ (σ u))) (p (σ v)))]
        congr 1; ext v; simp [hinv]
      linarith
  obtain ⟨x1, h1nn, h1sym, h1row, h10, h11, _, h1w⟩ :=
    remove_self_loop_01 p x hnn hsym hbal0
  let σ1 : Equiv.Perm (Fin 6) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hσ1_inv : ∀ u, σ1 (σ1 u) = u := by decide
  have hσ1_0 : σ1 0 = 2 := by decide
  have hσ1_1 : σ1 1 = 3 := by decide
  obtain ⟨x2, h2nn, h2sym, h2row, h22, h23, h2diag, h2w⟩ := hstep σ1 x1 hσ1_inv h1nn h1sym
    (by rw [hσ1_0, hσ1_1, h1row, h1row]; exact hbal1)
  rw [hσ1_0] at h22; rw [hσ1_1] at h23
  let σ2 : Equiv.Perm (Fin 6) := Equiv.swap 0 4 * Equiv.swap 1 5
  have hσ2_inv : ∀ u, σ2 (σ2 u) = u := by decide
  have hσ2_0 : σ2 0 = 4 := by decide
  have hσ2_1 : σ2 1 = 5 := by decide
  obtain ⟨x3, h3nn, h3sym, h3row, h34, h35, h3diag, h3w⟩ := hstep σ2 x2 hσ2_inv h2nn h2sym
    (by rw [hσ2_0, hσ2_1, h2row, h2row, h1row, h1row]; exact hbal2)
  rw [hσ2_0] at h34; rw [hσ2_1] at h35
  refine ⟨x3, h3nn, h3sym, fun u ↦ by rw [h3row, h2row, h1row], ?_, by linarith⟩
  intro u; fin_cases u <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [h3diag 0 (by rw [hσ2_0]; decide) (by rw [hσ2_1]; decide),
      h2diag 0 (by rw [hσ1_0]; decide) (by rw [hσ1_1]; decide), h10]
  · rw [h3diag 1 (by rw [hσ2_0]; decide) (by rw [hσ2_1]; decide),
      h2diag 1 (by rw [hσ1_0]; decide) (by rw [hσ1_1]; decide), h11]
  · rw [h3diag 2 (by rw [hσ2_0]; decide) (by rw [hσ2_1]; decide), h22]
  · rw [h3diag 3 (by rw [hσ2_0]; decide) (by rw [hσ2_1]; decide), h23]
  · exact h34
  · exact h35

/-- Core `D_3` root-system exhaustion lemma: if `x` is a non-negative balanced assignment on the
12 inter-pair edges with `x 0 2 > 0`, then `x` contains a positive 2-swap, 3-cycle, or 4-star. -/
private lemma d3_ray_exists_of_x02_pos (x : Fin 6 → Fin 6 → ℝ)
    (hnn : ∀ u v, 0 ≤ x u v)
    (hb0 : x 0 2 + x 0 3 + x 0 4 + x 0 5 = x 1 2 + x 1 3 + x 1 4 + x 1 5)
    (hb1 : x 0 2 + x 1 2 + x 2 4 + x 2 5 = x 0 3 + x 1 3 + x 3 4 + x 3 5)
    (hb2 : x 0 4 + x 1 4 + x 2 4 + x 3 4 = x 0 5 + x 1 5 + x 2 5 + x 3 5)
    (h02 : 0 < x 0 2)
    (hopp1 : ¬(0 < x 0 2 ∧ 0 < x 1 3)) (hopp2 : ¬(0 < x 0 3 ∧ 0 < x 1 2))
    (hopp3 : ¬(0 < x 0 4 ∧ 0 < x 1 5)) (hopp4 : ¬(0 < x 0 5 ∧ 0 < x 1 4))
    (hopp5 : ¬(0 < x 2 4 ∧ 0 < x 3 5)) (hopp6 : ¬(0 < x 2 5 ∧ 0 < x 3 4))
    (hc1 : ¬(0 < x 0 2 ∧ 0 < x 1 4 ∧ 0 < x 3 5))
    (hc2 : ¬(0 < x 0 2 ∧ 0 < x 1 5 ∧ 0 < x 3 4))
    (hc3 : ¬(0 < x 0 3 ∧ 0 < x 1 4 ∧ 0 < x 2 5))
    (hc4 : ¬(0 < x 0 3 ∧ 0 < x 1 5 ∧ 0 < x 2 4))
    (hc5 : ¬(0 < x 0 4 ∧ 0 < x 1 2 ∧ 0 < x 3 5))
    (hc6 : ¬(0 < x 0 5 ∧ 0 < x 1 2 ∧ 0 < x 3 4))
    (hs1 : ¬(0 < x 0 2 ∧ 0 < x 0 3 ∧ 0 < x 1 4 ∧ 0 < x 1 5))
    (hs2 : ¬(0 < x 0 2 ∧ 0 < x 1 2 ∧ 0 < x 3 4 ∧ 0 < x 3 5)) : False := by
  have hzero : ∀ u v, ¬(0 < x u v) → x u v = 0 := fun u v h ↦ le_antisymm (not_lt.mp h) (hnn u v)
  have h13 : x 1 3 = 0 := hzero 1 3 fun h ↦ hopp1 ⟨h02, h⟩
  by_cases h12 : 0 < x 1 2
  · have h03 : x 0 3 = 0 := hzero 0 3 fun h ↦ hopp2 ⟨h, h12⟩
    by_cases h34 : 0 < x 3 4
    · have h25 : x 2 5 = 0 := hzero 2 5 fun h ↦ hopp6 ⟨h, h34⟩
      have h05 : x 0 5 = 0 := hzero 0 5 fun h ↦ hc6 ⟨h, h12, h34⟩
      have h15 : x 1 5 = 0 := hzero 1 5 fun h ↦ hc2 ⟨h02, h, h34⟩
      have h35 : 0 < x 3 5 := by linarith [hnn 0 4, hnn 1 4, hnn 2 4]
      exact hs2 ⟨h02, h12, h34, h35⟩
    · have h34z : x 3 4 = 0 := hzero 3 4 h34
      have h35 : 0 < x 3 5 := by linarith [hnn 2 4, hnn 2 5]
      have h24 : x 2 4 = 0 := hzero 2 4 fun h ↦ hopp5 ⟨h, h35⟩
      have h04 : x 0 4 = 0 := hzero 0 4 fun h ↦ hc5 ⟨h, h12, h35⟩
      have h14 : x 1 4 = 0 := hzero 1 4 fun h ↦ hc1 ⟨h02, h, h35⟩
      have h34' : 0 < x 3 4 := by linarith [hnn 0 5, hnn 1 5, hnn 2 5]
      exact h34 h34'
  · have h12z : x 1 2 = 0 := hzero 1 2 h12
    by_cases h14 : 0 < x 1 4
    · have h05 : x 0 5 = 0 := hzero 0 5 fun h ↦ hopp4 ⟨h, h14⟩
      have h35 : x 3 5 = 0 := hzero 3 5 fun h ↦ hc1 ⟨h02, h14, h⟩
      by_cases h03 : 0 < x 0 3
      · have h25 : x 2 5 = 0 := hzero 2 5 fun h ↦ hc3 ⟨h03, h14, h⟩
        have h15 : 0 < x 1 5 := by linarith [hnn 0 4, hnn 2 4, hnn 3 4]
        exact hs1 ⟨h02, h03, h14, h15⟩
      · have h03z : x 0 3 = 0 := hzero 0 3 h03
        have h34 : 0 < x 3 4 := by linarith [hnn 2 4, hnn 2 5]
        have h25 : x 2 5 = 0 := hzero 2 5 fun h ↦ hopp6 ⟨h, h34⟩
        have h15 : x 1 5 = 0 := hzero 1 5 fun h ↦ hc2 ⟨h02, h, h34⟩
        linarith [hnn 0 4, hnn 2 4, hnn 3 4]
    · have h14z : x 1 4 = 0 := hzero 1 4 h14
      have h15 : 0 < x 1 5 := by linarith [hnn 0 3, hnn 0 4, hnn 0 5]
      have h04 : x 0 4 = 0 := hzero 0 4 fun h ↦ hopp3 ⟨h, h15⟩
      have h34 : x 3 4 = 0 := hzero 3 4 fun h ↦ hc2 ⟨h02, h15, h⟩
      by_cases h03 : 0 < x 0 3
      · have h24 : x 2 4 = 0 := hzero 2 4 fun h ↦ hc4 ⟨h03, h15, h⟩
        have h14' : 0 < x 1 4 := by linarith [hnn 0 5, hnn 2 5, hnn 3 5]
        exact h14 h14'
      · have h03z : x 0 3 = 0 := hzero 0 3 h03
        have h35 : 0 < x 3 5 := by linarith [hnn 2 4, hnn 2 5]
        have h24 : x 2 4 = 0 := hzero 2 4 fun h ↦ hopp5 ⟨h, h35⟩
        have h14' : x 1 4 = 0 := hzero 1 4 fun h ↦ hc1 ⟨h02, h, h35⟩
        linarith [hnn 0 5, hnn 2 5, hnn 3 5]

/-- Count of ordered strictly positive inter-pair entries of `x`. -/
private noncomputable def interSupportCard (x : Fin 6 → Fin 6 → ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun e ↦
    pairIndex e.1 ≠ pairIndex e.2 ∧ 0 < x e.1 e.2).card

private lemma interSupportCard_comp {σ : Equiv.Perm (Fin 6)} (hσ : IsMatchPerm σ)
    (x : Fin 6 → Fin 6 → ℝ) :
    interSupportCard (fun u v ↦ x (σ u) (σ v)) = interSupportCard x := by
  classical
  dsimp only [interSupportCard]
  refine Finset.card_bij (fun e _ ↦ (σ e.1, σ e.2)) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ _, isMatchPerm_pairIndex_ne hσ he.2.1, he.2.2⟩
  · intro e1 _ e2 _ h
    exact Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
  · intro e he
    rw [Finset.mem_filter] at he
    refine ⟨(σ.symm e.1, σ.symm e.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro hpi
      have hor : ∀ a b : Fin 6, pairIndex a = pairIndex b → a = b ∨ a = partner b := by decide
      rcases hor (σ.symm e.1) (σ.symm e.2) hpi with h1 | h1
      · exact he.2.1 (by rw [σ.symm.injective h1])
      · have h2 : e.1 = partner e.2 := by
          have := congrArg σ h1; rw [hσ] at this; simpa using this
        exact he.2.1 (by rw [h2, pairIndex_partner])
    · simpa using he.2.2
    · simp

/-- Inter-pair `P_6` bound (for zero-diagonal, zero-intra-pair matrices), proved by strong
induction on `interSupportCard x` with matching-preserving conjugation so only three canonical
patterns (2-swap, 3-cycle, 4-star) ever need to be peeled. -/
private lemma inter_pair_fractional_le :
    ∀ (n : ℕ) (p : Fin 6 → Plane),
      (∀ f : Equiv.Perm (Fin 6),
        dist (p (f 0)) (p (f 1)) + dist (p (f 2)) (p (f 3)) + dist (p (f 4)) (p (f 5)) ≤
        dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5)) →
      ∀ (x : Fin 6 → Fin 6 → ℝ),
        interSupportCard x ≤ n →
        (∀ u v, 0 ≤ x u v) → (∀ u v, x u v = x v u) →
        (∀ u, x u u = 0) → x 0 1 = 0 → x 2 3 = 0 → x 4 5 = 0 →
        ∑ v, x 0 v = ∑ v, x 1 v → ∑ v, x 2 v = ∑ v, x 3 v → ∑ v, x 4 v = ∑ v, x 5 v →
        matWeight p x ≤
          (∑ v, x 0 v) * dist (p 0) (p 1) +
          (∑ v, x 2 v) * dist (p 2) (p 3) +
          (∑ v, x 4 v) * dist (p 4) (p 5) := by
  intro n
  induction n with
  | zero =>
    intro p _ x hcard hnn hsym hdiag h01 h23 h45 _ _ _
    have hzero : ∀ u v : Fin 6, pairIndex u ≠ pairIndex v → x u v = 0 := by
      intro u v huv
      refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (hnn u v)
      have hmem : (u, v) ∈ (Finset.univ : Finset (Fin 6 × Fin 6)).filter
          (fun e ↦ pairIndex e.1 ≠ pairIndex e.2 ∧ 0 < x e.1 e.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hpos⟩
      have hpos_card : 0 < interSupportCard x := Finset.card_pos.mpr ⟨(u, v), hmem⟩
      omega
    have hall : ∀ u v, x u v = 0 := by
      intro u v
      fin_cases u <;> fin_cases v
      all_goals first
        | exact hdiag _ | exact h01 | (rw [hsym]; exact h01)
        | exact h23 | (rw [hsym]; exact h23) | exact h45 | (rw [hsym]; exact h45)
        | exact hzero _ _ (by decide)
    simp [matWeight, hall]
  | succ n ih =>
    intro p hmax x hcard hnn hsym hdiag h01 h23 h45 hb0 hb1 hb2
    -- Conjugation transport: proving the bound on `(p ∘ σ, y)` implies it on `(p, x)`.
    have hconj : ∀ (σ : Equiv.Perm (Fin 6)), IsMatchPerm σ →
        let q := p ∘ σ
        let y : Fin 6 → Fin 6 → ℝ := fun u v ↦ x (σ u) (σ v)
        (matWeight q y ≤
          (∑ v, y 0 v) * dist (q 0) (q 1) +
          (∑ v, y 2 v) * dist (q 2) (q 3) +
          (∑ v, y 4 v) * dist (q 4) (q 5)) →
        matWeight p x ≤
          (∑ v, x 0 v) * dist (p 0) (p 1) +
          (∑ v, x 2 v) * dist (p 2) (p 3) +
          (∑ v, x 4 v) * dist (p 4) (p 5) := by
      intro σ hσ q y hle
      have hw : matWeight q y = matWeight p x := by
        dsimp only [matWeight, q, y, Function.comp]; congr 1
        rw [Equiv.sum_comp σ (fun u ↦ ∑ v, x u (σ v) * dist (p u) (p (σ v)))]
        congr 1; ext u; exact Equiv.sum_comp σ (fun v ↦ x u v * dist (p u) (p v))
      have hrhs : (∑ v, y 0 v) * dist (q 0) (q 1) + (∑ v, y 2 v) * dist (q 2) (q 3) +
          (∑ v, y 4 v) * dist (q 4) (q 5) =
          (∑ v, x 0 v) * dist (p 0) (p 1) + (∑ v, x 2 v) * dist (p 2) (p 3) +
          (∑ v, x 4 v) * dist (p 4) (p 5) := by
        have hrow : ∀ u, ∑ v, y u v = ∑ v, x (σ u) v :=
          fun u ↦ Equiv.sum_comp σ (fun v ↦ x (σ u) v)
        rw [hrow 0, hrow 2, hrow 4]
        let g : Fin 6 → Fin 6 → ℝ := fun u v ↦ (∑ w, x u w) * dist (p u) (p v)
        have hgsym : ∀ u v, g u v = g v u → True := fun _ _ _ ↦ trivial
        -- Actually `g` is symmetric on matched pairs `(u, partner u)`!
        have hbal_all : ∀ u : Fin 6, ∑ w, x u w = ∑ w, x (partner u) w := by
          intro u; fin_cases u
          · exact hb0
          · exact hb0.symm
          · exact hb1
          · exact hb1.symm
          · exact hb2
          · exact hb2.symm
        let g' : Fin 6 → Fin 6 → ℝ := fun u v ↦
          ((∑ w, x u w + ∑ w, x v w) / 2) * dist (p u) (p v)
        have hg'_sym : ∀ u v, g' u v = g' v u := fun u v ↦ by
          dsimp [g']; rw [dist_comm, add_comm]
        have hsum := matchPerm_pair_sum hσ g' hg'_sym
        have hpair_eq : ∀ u : Fin 6,
            g' u (partner u) = (∑ w, x u w) * dist (p u) (p (partner u)) := by
          intro u; dsimp [g']; rw [← hbal_all u]; ring
        have h0 : g' (σ 0) (σ 1) = (∑ w, x (σ 0) w) * dist (p (σ 0)) (p (σ 1)) := by
          have := hpair_eq (σ 0); rw [← hσ 0] at this; exact this
        have h2 : g' (σ 2) (σ 3) = (∑ w, x (σ 2) w) * dist (p (σ 2)) (p (σ 3)) := by
          have := hpair_eq (σ 2); rw [← hσ 2] at this; exact this
        have h4 : g' (σ 4) (σ 5) = (∑ w, x (σ 4) w) * dist (p (σ 4)) (p (σ 5)) := by
          have := hpair_eq (σ 4); rw [← hσ 4] at this; exact this
        have hp0 : g' 0 1 = (∑ w, x 0 w) * dist (p 0) (p 1) := hpair_eq 0
        have hp2 : g' 2 3 = (∑ w, x 2 w) * dist (p 2) (p 3) := hpair_eq 2
        have hp4 : g' 4 5 = (∑ w, x 4 w) * dist (p 4) (p 5) := hpair_eq 4
        rw [h0, h2, h4, hp0, hp2, hp4] at hsum
        exact hsum
      linarith
    -- Transport all matrix hypotheses across a matching-preserving `σ`.
    have hconj_hyps : ∀ (σ : Equiv.Perm (Fin 6)), IsMatchPerm σ →
        let q := p ∘ σ
        let y : Fin 6 → Fin 6 → ℝ := fun u v ↦ x (σ u) (σ v)
        (∀ f : Equiv.Perm (Fin 6),
          dist (q (f 0)) (q (f 1)) + dist (q (f 2)) (q (f 3)) + dist (q (f 4)) (q (f 5)) ≤
          dist (q 0) (q 1) + dist (q 2) (q 3) + dist (q 4) (q 5)) ∧
        interSupportCard y ≤ n + 1 ∧
        (∀ u v, 0 ≤ y u v) ∧ (∀ u v, y u v = y v u) ∧ (∀ u, y u u = 0) ∧
        y 0 1 = 0 ∧ y 2 3 = 0 ∧ y 4 5 = 0 ∧
        ∑ v, y 0 v = ∑ v, y 1 v ∧ ∑ v, y 2 v = ∑ v, y 3 v ∧ ∑ v, y 4 v = ∑ v, y 5 v := by
      intro σ hσ q y
      have hdist_sum : dist (q 0) (q 1) + dist (q 2) (q 3) + dist (q 4) (q 5) =
          dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5) :=
        matchPerm_pair_sum hσ (fun u v ↦ dist (p u) (p v)) (fun u v ↦ dist_comm _ _)
      have hpair_zero : ∀ w : Fin 6, x w (partner w) = 0 := by
        intro w; fin_cases w
        · exact h01
        · rw [hsym]; exact h01
        · exact h23
        · rw [hsym]; exact h23
        · exact h45
        · rw [hsym]; exact h45
      have hy_bal : ∀ i : Fin 6, ∑ v, y i v = ∑ v, y (partner i) v := by
        intro i
        have h1 : ∑ v, y i v = ∑ v, x (σ i) v := Equiv.sum_comp σ (fun v ↦ x (σ i) v)
        have h2 : ∑ v, y (partner i) v = ∑ v, x (partner (σ i)) v := by
          rw [show y (partner i) = fun v ↦ x (partner (σ i)) (σ v) by ext v; simp [y, hσ i]]
          exact Equiv.sum_comp σ (fun v ↦ x (partner (σ i)) v)
        rw [h1, h2]
        generalize σ i = w; fin_cases w
        · exact hb0
        · exact hb0.symm
        · exact hb1
        · exact hb1.symm
        · exact hb2
        · exact hb2.symm
      refine ⟨fun f ↦ by rw [hdist_sum]; exact hmax (f.trans σ),
        by rw [interSupportCard_comp hσ]; exact hcard,
        fun u v ↦ hnn _ _, fun u v ↦ hsym _ _, fun u ↦ hdiag _,
        by dsimp [y]; rw [show σ 1 = partner (σ 0) from hσ 0]; exact hpair_zero _,
        by dsimp [y]; rw [show σ 3 = partner (σ 2) from hσ 2]; exact hpair_zero _,
        by dsimp [y]; rw [show σ 5 = partner (σ 4) from hσ 4]; exact hpair_zero _,
        hy_bal 0, hy_bal 2, hy_bal 4⟩
    -- Unified peeling step on any `(q, y)` with `interSupportCard y ≤ n + 1`.
    have hpeel : ∀ (q : Fin 6 → Plane) (hqmax : ∀ f : Equiv.Perm (Fin 6),
          dist (q (f 0)) (q (f 1)) + dist (q (f 2)) (q (f 3)) + dist (q (f 4)) (q (f 5)) ≤
          dist (q 0) (q 1) + dist (q 2) (q 3) + dist (q 4) (q 5))
        (y Δ : Fin 6 → Fin 6 → ℝ) (t : ℝ),
        interSupportCard y ≤ n + 1 → 0 < t →
        (∀ u v, 0 ≤ y u v) → (∀ u v, y u v = y v u) →
        (∀ u, y u u = 0) → y 0 1 = 0 → y 2 3 = 0 → y 4 5 = 0 →
        ∑ v, y 0 v = ∑ v, y 1 v → ∑ v, y 2 v = ∑ v, y 3 v → ∑ v, y 4 v = ∑ v, y 5 v →
        (∀ u v, 0 ≤ Δ u v) → (∀ u v, Δ u v = Δ v u) →
        (∀ u, Δ u u = 0) → Δ 0 1 = 0 → Δ 2 3 = 0 → Δ 4 5 = 0 →
        ∑ v, Δ 0 v = ∑ v, Δ 1 v → ∑ v, Δ 2 v = ∑ v, Δ 3 v → ∑ v, Δ 4 v = ∑ v, Δ 5 v →
        (∀ u v, t * Δ u v ≤ y u v) →
        (∃ a b : Fin 6, pairIndex a ≠ pairIndex b ∧ 0 < y a b ∧ y a b - t * Δ a b = 0) →
        matWeight q Δ ≤
          (∑ v, Δ 0 v) * dist (q 0) (q 1) +
          (∑ v, Δ 2 v) * dist (q 2) (q 3) +
          (∑ v, Δ 4 v) * dist (q 4) (q 5) →
        matWeight q y ≤
          (∑ v, y 0 v) * dist (q 0) (q 1) +
          (∑ v, y 2 v) * dist (q 2) (q 3) +
          (∑ v, y 4 v) * dist (q 4) (q 5) := by
      intro q hqmax y Δ t hycard ht hynn hysym hyd hy01 hy23 hy45 hyb0 hyb1 hyb2
        hΔnn hΔsym hΔd hΔ01 hΔ23 hΔ45 hΔb0 hΔb1 hΔb2 hle ⟨a, b, hab, hyab, hyabz⟩ hΔw
      let y' : Fin 6 → Fin 6 → ℝ := fun u v ↦ y u v - t * Δ u v
      have hy'card : interSupportCard y' ≤ n := by
        have hss : (Finset.univ : Finset (Fin 6 × Fin 6)).filter
            (fun e ↦ pairIndex e.1 ≠ pairIndex e.2 ∧ 0 < y' e.1 e.2) ⊂
            (Finset.univ : Finset (Fin 6 × Fin 6)).filter
            (fun e ↦ pairIndex e.1 ≠ pairIndex e.2 ∧ 0 < y e.1 e.2) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at he ⊢
            exact ⟨he.1, he.2.1, by linarith [mul_nonneg ht.le (hΔnn e.1 e.2), he.2.2]⟩
          · have hmem : (a, b) ∈ (Finset.univ : Finset (Fin 6 × Fin 6)).filter
                (fun e ↦ pairIndex e.1 ≠ pairIndex e.2 ∧ 0 < y' e.1 e.2) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hyab⟩
            have hpos := (Finset.mem_filter.mp hmem).2.2
            dsimp [y'] at hpos; linarith
        have hlt_card : interSupportCard y' < interSupportCard y := Finset.card_lt_card hss
        omega
      have hy'row : ∀ u, ∑ v, y' u v = ∑ v, y u v - t * ∑ v, Δ u v :=
        fun u ↦ by simp [y', Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hy'w : matWeight q y' = matWeight q y - t * matWeight q Δ := by
        dsimp only [matWeight, y']
        simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring
      have hih := ih q hqmax y' hy'card
        (fun u v ↦ sub_nonneg.mpr (hle u v))
        (fun u v ↦ by simp [y', hysym u v, hΔsym u v])
        (fun u ↦ by simp [y', hyd u, hΔd u])
        (by simp [y', hy01, hΔ01]) (by simp [y', hy23, hΔ23]) (by simp [y', hy45, hΔ45])
        (by rw [hy'row, hy'row, hyb0, hΔb0])
        (by rw [hy'row, hy'row, hyb1, hΔb1])
        (by rw [hy'row, hy'row, hyb2, hΔb2])
      rw [hy'w, hy'row, hy'row, hy'row] at hih
      nlinarith
    let ind (E : List (Fin 6 × Fin 6)) : Fin 6 → Fin 6 → ℝ := fun u v ↦
      if (u, v) ∈ E ∨ (v, u) ∈ E then 1 else 0
    -- **Case 1**: Any opposite pair (2-swap) is positive.
    by_cases hopp : ∃ a b : Fin 6, pairIndex a ≠ pairIndex b ∧
        0 < x a b ∧ 0 < x (partner a) (partner b)
    · obtain ⟨a, b, hab, hxab, hxp⟩ := hopp
      obtain ⟨c, hac, hbc⟩ := exists_third_pair a b hab
      obtain ⟨σ, hσ, hσ0, hσ1, hσ2, hσ3, _, _⟩ :=
        exists_matchPerm_of_distinct_pairs a b c hab hbc hac
      obtain ⟨hqmax, hycard, hynn, hysym, hyd, hy01, hy23, hy45, hyb0, hyb1, hyb2⟩ :=
        hconj_hyps σ hσ
      refine hconj σ hσ ?_
      let q := p ∘ σ
      let y : Fin 6 → Fin 6 → ℝ := fun u v ↦ x (σ u) (σ v)
      have hy02 : 0 < y 0 2 := by simpa [y, hσ0, hσ2] using hxab
      have hy13 : 0 < y 1 3 := by simpa [y, hσ1, hσ3] using hxp
      let Δ := ind [(0, 2), (1, 3)]
      let t := min (y 0 2) (y 1 3)
      refine hpeel q hqmax y Δ t hycard (lt_min hy02 hy13) hynn hysym hyd hy01 hy23 hy45
        hyb0 hyb1 hyb2
        (fun u v ↦ by dsimp [Δ, ind]; split_ifs <;> norm_num)
        (fun u v ↦ by dsimp [Δ, ind]; simp [or_comm])
        (fun u ↦ by fin_cases u <;> simp [Δ, ind]) (by simp [Δ, ind]) (by simp [Δ, ind])
        (by simp [Δ, ind]) (by rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp [Δ, ind])
        (by rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp [Δ, ind])
        (by rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp [Δ, ind]) ?_ ?_ ?_
      · intro u v; dsimp [Δ, ind]; split_ifs with h
        · rw [mul_one]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
          rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact min_le_left _ _
          · exact min_le_right _ _
          · rw [show y 2 0 = y 0 2 from hysym 2 0]; exact min_le_left _ _
          · rw [show y 3 1 = y 1 3 from hysym 3 1]; exact min_le_right _ _
        · rw [mul_zero]; exact hynn u v
      · by_cases hle : y 0 2 ≤ y 1 3
        · refine ⟨0, 2, by decide, hy02, ?_⟩
          have h1 : Δ 0 2 = 1 := by simp [Δ, ind]
          rw [h1, mul_one, show t = y 0 2 from min_eq_left hle, sub_self]
        · refine ⟨1, 3, by decide, hy13, ?_⟩
          have h1 : Δ 1 3 = 1 := by simp [Δ, ind]
          rw [h1, mul_one, show t = y 1 3 from min_eq_right (le_of_not_ge hle), sub_self]
      · have h := hqmax (Equiv.swap 1 2)
        have hsw : Equiv.swap (1 : Fin 6) 2 0 = 0 ∧ Equiv.swap (1 : Fin 6) 2 1 = 2 ∧
            Equiv.swap (1 : Fin 6) 2 2 = 1 ∧ Equiv.swap (1 : Fin 6) 2 3 = 3 ∧
            Equiv.swap (1 : Fin 6) 2 4 = 4 ∧ Equiv.swap (1 : Fin 6) 2 5 = 5 := by decide
        rw [hsw.1, hsw.2.1, hsw.2.2.1, hsw.2.2.2.1, hsw.2.2.2.2.1, hsw.2.2.2.2.2] at h
        simp only [matWeight, Fin.sum_univ_six, Δ, ind, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, or_self, or_false, false_or,
          ↓reduceIte, one_mul, zero_mul, add_zero, zero_add]
        rw [dist_comm (q 2) (q 0), dist_comm (q 3) (q 1)]; linarith
    -- **Case 2**: Any 3-cycle is positive.
    by_cases hcyc : ∃ a b c : Fin 6,
        pairIndex a ≠ pairIndex b ∧ pairIndex b ≠ pairIndex c ∧ pairIndex a ≠ pairIndex c ∧
        0 < x a b ∧ 0 < x (partner a) c ∧ 0 < x (partner b) (partner c)
    · obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3⟩ := hcyc
      obtain ⟨σ, hσ, hσ0, hσ1, hσ2, hσ3, hσ4, hσ5⟩ :=
        exists_matchPerm_of_distinct_pairs a b c hab hbc hac
      obtain ⟨hqmax, hycard, hynn, hysym, hyd, hy01, hy23, hy45, hyb0, hyb1, hyb2⟩ :=
        hconj_hyps σ hσ
      refine hconj σ hσ ?_
      let q := p ∘ σ
      let y : Fin 6 → Fin 6 → ℝ := fun u v ↦ x (σ u) (σ v)
      have hy02 : 0 < y 0 2 := by simpa [y, hσ0, hσ2] using h1
      have hy14 : 0 < y 1 4 := by simpa [y, hσ1, hσ4] using h2
      have hy35 : 0 < y 3 5 := by simpa [y, hσ3, hσ5] using h3
      let Δ := ind [(0, 2), (1, 4), (3, 5)]
      let t := min (y 0 2) (min (y 1 4) (y 3 5))
      refine hpeel q hqmax y Δ t hycard (lt_min hy02 (lt_min hy14 hy35)) hynn hysym hyd
        hy01 hy23 hy45 hyb0 hyb1 hyb2
        (fun u v ↦ by dsimp [Δ, ind]; split_ifs <;> norm_num)
        (fun u v ↦ by dsimp [Δ, ind]; simp [or_comm])
        (fun u ↦ by fin_cases u <;> simp [Δ, ind]) (by simp [Δ, ind]) (by simp [Δ, ind])
        (by simp [Δ, ind]) (by rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp [Δ, ind])
        (by rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp [Δ, ind])
        (by rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp [Δ, ind]) ?_ ?_ ?_
      · intro u v; dsimp [Δ, ind]; split_ifs with h
        · rw [mul_one]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
          rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
          · rw [show y 2 0 = y 0 2 from hysym 2 0]; exact min_le_left _ _
          · rw [show y 4 1 = y 1 4 from hysym 4 1]
            exact le_trans (min_le_right _ _) (min_le_left _ _)
          · rw [show y 5 3 = y 3 5 from hysym 5 3]
            exact le_trans (min_le_right _ _) (min_le_right _ _)
        · rw [mul_zero]; exact hynn u v
      · by_cases hle1 : y 0 2 ≤ min (y 1 4) (y 3 5)
        · refine ⟨0, 2, by decide, hy02, ?_⟩
          have hΔ1 : Δ 0 2 = 1 := by simp [Δ, ind]
          rw [hΔ1, mul_one, show t = y 0 2 from min_eq_left hle1, sub_self]
        · by_cases hle2 : y 1 4 ≤ y 3 5
          · refine ⟨1, 4, by decide, hy14, ?_⟩
            have hΔ1 : Δ 1 4 = 1 := by simp [Δ, ind]
            rw [hΔ1, mul_one, show t = y 1 4 from by
              dsimp [t]; rw [min_eq_right (le_of_not_ge hle1), min_eq_left hle2], sub_self]
          · refine ⟨3, 5, by decide, hy35, ?_⟩
            have hΔ1 : Δ 3 5 = 1 := by simp [Δ, ind]
            rw [hΔ1, mul_one, show t = y 3 5 from by
              dsimp [t]; rw [min_eq_right (le_of_not_ge hle1), min_eq_right (le_of_not_ge hle2)],
              sub_self]
      · let f3 : Equiv.Perm (Fin 6) := Equiv.ofBijective
          (fun i : Fin 6 ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 5)
          (by decide)
        have h := hqmax f3
        simp only [f3, Equiv.ofBijective_apply] at h
        simp only [matWeight, Fin.sum_univ_six, Δ, ind, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, or_self, or_false, false_or,
          ↓reduceIte, one_mul, zero_mul, add_zero, zero_add]
        rw [dist_comm (q 2) (q 0), dist_comm (q 4) (q 1), dist_comm (q 5) (q 3)]; linarith
    -- **Case 3**: Any duplicate-edge 4-star is positive.
    by_cases hstar : ∃ a b c : Fin 6,
        pairIndex a ≠ pairIndex b ∧ pairIndex b ≠ pairIndex c ∧ pairIndex a ≠ pairIndex c ∧
        0 < x a b ∧ 0 < x a (partner b) ∧ 0 < x (partner a) c ∧ 0 < x (partner a) (partner c)
    · obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, h4⟩ := hstar
      obtain ⟨σ, hσ, hσ0, hσ1, hσ2, hσ3, hσ4, hσ5⟩ :=
        exists_matchPerm_of_distinct_pairs a b c hab hbc hac
      obtain ⟨hqmax, hycard, hynn, hysym, hyd, hy01, hy23, hy45, hyb0, hyb1, hyb2⟩ :=
        hconj_hyps σ hσ
      refine hconj σ hσ ?_
      let q := p ∘ σ
      let y : Fin 6 → Fin 6 → ℝ := fun u v ↦ x (σ u) (σ v)
      have hy02 : 0 < y 0 2 := by simpa [y, hσ0, hσ2] using h1
      have hy03 : 0 < y 0 3 := by simpa [y, hσ0, hσ3] using h2
      have hy14 : 0 < y 1 4 := by simpa [y, hσ1, hσ4] using h3
      have hy15 : 0 < y 1 5 := by simpa [y, hσ1, hσ5] using h4
      let Δ := ind [(0, 2), (0, 3), (1, 4), (1, 5)]
      let t := min (min (y 0 2) (y 0 3)) (min (y 1 4) (y 1 5))
      refine hpeel q hqmax y Δ t hycard (lt_min (lt_min hy02 hy03) (lt_min hy14 hy15)) hynn hysym
        hyd hy01 hy23 hy45 hyb0 hyb1 hyb2
        (fun u v ↦ by dsimp [Δ, ind]; split_ifs <;> norm_num)
        (fun u v ↦ by dsimp [Δ, ind]; simp [or_comm])
        (fun u ↦ by fin_cases u <;> simp [Δ, ind]) (by simp [Δ, ind]) (by simp [Δ, ind])
        (by simp [Δ, ind]) (by rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp [Δ, ind])
        (by rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp [Δ, ind])
        (by rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp [Δ, ind]) ?_ ?_ ?_
      · intro u v; dsimp [Δ, ind]; split_ifs with h
        · rw [mul_one]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
          rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact le_trans (min_le_left _ _) (min_le_left _ _)
          · exact le_trans (min_le_left _ _) (min_le_right _ _)
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
          · rw [show y 2 0 = y 0 2 from hysym 2 0]
            exact le_trans (min_le_left _ _) (min_le_left _ _)
          · rw [show y 3 0 = y 0 3 from hysym 3 0]
            exact le_trans (min_le_left _ _) (min_le_right _ _)
          · rw [show y 4 1 = y 1 4 from hysym 4 1]
            exact le_trans (min_le_right _ _) (min_le_left _ _)
          · rw [show y 5 1 = y 1 5 from hysym 5 1]
            exact le_trans (min_le_right _ _) (min_le_right _ _)
        · rw [mul_zero]; exact hynn u v
      · by_cases hle1 : min (y 0 2) (y 0 3) ≤ min (y 1 4) (y 1 5)
        · by_cases hle2 : y 0 2 ≤ y 0 3
          · refine ⟨0, 2, by decide, hy02, ?_⟩
            have hΔ1 : Δ 0 2 = 1 := by simp [Δ, ind]
            rw [hΔ1, mul_one, show t = y 0 2 from by
              dsimp [t]; rw [min_eq_left hle1, min_eq_left hle2], sub_self]
          · refine ⟨0, 3, by decide, hy03, ?_⟩
            have hΔ1 : Δ 0 3 = 1 := by simp [Δ, ind]
            rw [hΔ1, mul_one, show t = y 0 3 from by
              dsimp [t]; rw [min_eq_left hle1, min_eq_right (le_of_not_ge hle2)], sub_self]
        · by_cases hle2 : y 1 4 ≤ y 1 5
          · refine ⟨1, 4, by decide, hy14, ?_⟩
            have hΔ1 : Δ 1 4 = 1 := by simp [Δ, ind]
            rw [hΔ1, mul_one, show t = y 1 4 from by
              dsimp [t]; rw [min_eq_right (le_of_not_ge hle1), min_eq_left hle2], sub_self]
          · refine ⟨1, 5, by decide, hy15, ?_⟩
            have hΔ1 : Δ 1 5 = 1 := by simp [Δ, ind]
            rw [hΔ1, mul_one, show t = y 1 5 from by
              dsimp [t]; rw [min_eq_right (le_of_not_ge hle1), min_eq_right (le_of_not_ge hle2)],
              sub_self]
      · have h := planar_duplicate_edge_le q hqmax
        simp only [matWeight, Fin.sum_univ_six, Δ, ind, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, or_self, or_false, false_or,
          ↓reduceIte, one_mul, zero_mul, add_zero, zero_add]
        rw [dist_comm (q 2) (q 0), dist_comm (q 3) (q 0),
          dist_comm (q 4) (q 1), dist_comm (q 5) (q 1)]
        linarith
    -- **Case 4**: None of the three ray families occurs, so every inter-pair entry must be 0.
    have hall_zero : ∀ u v : Fin 6, pairIndex u ≠ pairIndex v → x u v = 0 := by
      intro u v huv
      refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (hnn u v)
      obtain ⟨w, huw, hvw⟩ := exists_third_pair u v huv
      obtain ⟨σ, hσ, hσ0, _, hσ2, _, _, _⟩ :=
        exists_matchPerm_of_distinct_pairs u v w huv hvw huw
      obtain ⟨_, _, hynn, hysym, hyd, hy01, hy23, hy45, hyb0, hyb1, hyb2⟩ := hconj_hyps σ hσ
      let y : Fin 6 → Fin 6 → ℝ := fun a b ↦ x (σ a) (σ b)
      have hy02 : 0 < y 0 2 := by simpa [y, hσ0, hσ2] using hpos
      have hyb0' : y 0 2 + y 0 3 + y 0 4 + y 0 5 = y 1 2 + y 1 3 + y 1 4 + y 1 5 := by
        simp only [Fin.sum_univ_six, hyd, hy01, hysym 1 0, zero_add] at hyb0; linarith
      have hyb1' : y 0 2 + y 1 2 + y 2 4 + y 2 5 = y 0 3 + y 1 3 + y 3 4 + y 3 5 := by
        simp only [Fin.sum_univ_six, hyd, hy23, hysym 3 2, hysym 2 0, hysym 2 1, hysym 3 0,
          hysym 3 1, add_zero] at hyb1; linarith
      have hyb2' : y 0 4 + y 1 4 + y 2 4 + y 3 4 = y 0 5 + y 1 5 + y 2 5 + y 3 5 := by
        simp only [Fin.sum_univ_six, hyd, hy45, hysym 5 4, hysym 4 0, hysym 4 1, hysym 4 2,
          hysym 4 3, hysym 5 0, hysym 5 1, hysym 5 2, hysym 5 3, add_zero] at hyb2
        linarith
      have hno_opp : ∀ a b : Fin 6, pairIndex a ≠ pairIndex b →
          ¬(0 < y a b ∧ 0 < y (partner a) (partner b)) := fun a b hab ⟨h1, h2⟩ ↦
        hopp ⟨σ a, σ b, isMatchPerm_pairIndex_ne hσ hab, h1, by simpa [y, hσ a, hσ b] using h2⟩
      have hno_cyc : ∀ a b c : Fin 6,
          pairIndex a ≠ pairIndex b → pairIndex b ≠ pairIndex c → pairIndex a ≠ pairIndex c →
          ¬(0 < y a b ∧ 0 < y (partner a) c ∧ 0 < y (partner b) (partner c)) :=
        fun a b c hab hbc hac ⟨h1, h2, h3⟩ ↦
          hcyc ⟨σ a, σ b, σ c, isMatchPerm_pairIndex_ne hσ hab, isMatchPerm_pairIndex_ne hσ hbc,
            isMatchPerm_pairIndex_ne hσ hac, h1, by simpa [y, hσ a] using h2,
            by simpa [y, hσ b, hσ c] using h3⟩
      have hno_star : ∀ a b c : Fin 6,
          pairIndex a ≠ pairIndex b → pairIndex b ≠ pairIndex c → pairIndex a ≠ pairIndex c →
          ¬(0 < y a b ∧ 0 < y a (partner b) ∧ 0 < y (partner a) c ∧
            0 < y (partner a) (partner c)) :=
        fun a b c hab hbc hac ⟨h1, h2, h3, h4⟩ ↦
          hstar ⟨σ a, σ b, σ c, isMatchPerm_pairIndex_ne hσ hab, isMatchPerm_pairIndex_ne hσ hbc,
            isMatchPerm_pairIndex_ne hσ hac, h1, by simpa [y, hσ b] using h2,
            by simpa [y, hσ a] using h3, by simpa [y, hσ a, hσ c] using h4⟩
      exact d3_ray_exists_of_x02_pos y hynn hyb0' hyb1' hyb2' hy02
        (hno_opp 0 2 (by decide)) (hno_opp 0 3 (by decide))
        (hno_opp 0 4 (by decide)) (hno_opp 0 5 (by decide))
        (hno_opp 2 4 (by decide)) (hno_opp 2 5 (by decide))
        (hno_cyc 0 2 4 (by decide) (by decide) (by decide))
        (hno_cyc 0 2 5 (by decide) (by decide) (by decide))
        (hno_cyc 0 3 4 (by decide) (by decide) (by decide))
        (hno_cyc 0 3 5 (by decide) (by decide) (by decide))
        (by have h := hno_cyc 0 4 2 (by decide) (by decide) (by decide)
            dsimp only [partner] at h; rwa [show y 5 3 = y 3 5 from hysym 5 3] at h)
        (by have h := hno_cyc 0 5 2 (by decide) (by decide) (by decide)
            dsimp only [partner] at h; rwa [show y 4 3 = y 3 4 from hysym 4 3] at h)
        (hno_star 0 2 4 (by decide) (by decide) (by decide))
        (by have h := hno_star 2 0 4 (by decide) (by decide) (by decide)
            dsimp only [partner] at h
            rwa [show y 2 0 = y 0 2 from hysym 2 0, show y 2 1 = y 1 2 from hysym 2 1] at h)
    have hall : ∀ u v, x u v = 0 := by
      intro u v
      fin_cases u <;> fin_cases v
      all_goals first
        | exact hdiag _ | exact h01 | (rw [hsym]; exact h01)
        | exact h23 | (rw [hsym]; exact h23) | exact h45 | (rw [hsym]; exact h45)
        | exact hall_zero _ _ (by decide)
    simp [matWeight, hall]

/-- Fractional 6-point matching bound: if `{(p 0, p 1), (p 2, p 3), (p 4, p 5)}` is a maximum
Euclidean matching on six planar points, and `x : Fin 6 → Fin 6 → ℝ` is symmetric, non-negative,
and pair-balanced (`∑ v, x (2i) v = ∑ v, x (2i+1) v = λ i`), then
`(1 / 2) * ∑ u, ∑ v, x u v * dist (p u) (p v) ≤ ∑ i : Fin 3, λ i * dist (p (2i)) (p (2i+1))`. -/
theorem fractional_six_matching_le (p : Fin 6 → Plane)
    (hmax : ∀ f : Equiv.Perm (Fin 6),
      dist (p (f 0)) (p (f 1)) + dist (p (f 2)) (p (f 3)) + dist (p (f 4)) (p (f 5)) ≤
      dist (p 0) (p 1) + dist (p 2) (p 3) + dist (p 4) (p 5))
    (x : Fin 6 → Fin 6 → ℝ) (hnn : ∀ u v, 0 ≤ x u v) (hsym : ∀ u v, x u v = x v u)
    (hbal0 : ∑ v, x 0 v = ∑ v, x 1 v) (hbal1 : ∑ v, x 2 v = ∑ v, x 3 v)
    (hbal2 : ∑ v, x 4 v = ∑ v, x 5 v) :
    (1 / 2 : ℝ) * ∑ u : Fin 6, ∑ v : Fin 6, x u v * dist (p u) (p v) ≤
      (∑ v, x 0 v) * dist (p 0) (p 1) +
      (∑ v, x 2 v) * dist (p 2) (p 3) +
      (∑ v, x 4 v) * dist (p 4) (p 5) := by
  obtain ⟨y, hynn, hysym, hyrow, hydiag, hyw⟩ :=
    remove_all_self_loops p x hnn hsym hbal0 hbal1 hbal2
  let z : Fin 6 → Fin 6 → ℝ := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
       (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) then 0 else y u v
  have hz_nn : ∀ u v, 0 ≤ z u v := fun u v ↦ by
    dsimp [z]; split_ifs
    · exact le_rfl
    · exact hynn u v
  have hz_sym : ∀ u v, z u v = z v u := fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [z, hysym]
  have hz_diag : ∀ u, z u u = 0 := fun u ↦ by fin_cases u <;> simp [z, hydiag]
  have hz_row0 : ∑ v, z 0 v = ∑ v, y 0 v - y 0 1 := by simp [Fin.sum_univ_six, z]; ring
  have hz_row1 : ∑ v, z 1 v = ∑ v, y 1 v - y 0 1 := by simp [Fin.sum_univ_six, z, hysym 1 0]; ring
  have hz_row2 : ∑ v, z 2 v = ∑ v, y 2 v - y 2 3 := by simp [Fin.sum_univ_six, z]; ring
  have hz_row3 : ∑ v, z 3 v = ∑ v, y 3 v - y 2 3 := by simp [Fin.sum_univ_six, z, hysym 3 2]; ring
  have hz_row4 : ∑ v, z 4 v = ∑ v, y 4 v - y 4 5 := by simp [Fin.sum_univ_six, z]
  have hz_row5 : ∑ v, z 5 v = ∑ v, y 5 v - y 4 5 := by simp [Fin.sum_univ_six, z, hysym 5 4]; ring
  have hz_w : matWeight p z =
      matWeight p y - y 0 1 * dist (p 0) (p 1) - y 2 3 * dist (p 2) (p 3) -
      y 4 5 * dist (p 4) (p 5) := by
    simp only [matWeight, Fin.sum_univ_six, z, Fin.reduceEq, and_self, and_false, false_and,
      or_self, or_false, false_or, ↓reduceIte, zero_mul]
    rw [hysym 1 0, hysym 3 2, hysym 5 4,
      dist_comm (p 1) (p 0), dist_comm (p 3) (p 2), dist_comm (p 5) (p 4)]
    ring
  have hmain := inter_pair_fractional_le (interSupportCard z) p hmax z le_rfl hz_nn hz_sym hz_diag
    (by simp [z]) (by simp [z]) (by simp [z])
    (by rw [hz_row0, hz_row1, hyrow, hyrow, hbal0])
    (by rw [hz_row2, hz_row3, hyrow, hyrow, hbal1])
    (by rw [hz_row4, hz_row5, hyrow, hyrow, hbal2])
  rw [hz_w, hz_row0, hz_row2, hz_row4, hyrow, hyrow, hyrow] at hmain
  change matWeight p x ≤ _
  linarith

end FractionalSix

end Papers.arxiv_2405_20424
