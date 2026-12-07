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

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 1): Elementary MMPHF Upper Bounds and Probabilistic Static Functions

This module formalizes the foundational upper-bound constructions of Section 2
(`\label{sec:prelim}`, lines 106–112) of Dmitry Kosolobov's *Simplified Tight Bounds for
Monotone Minimal Perfect Hashing* (`arXiv:2403.07760`), unconditionally under standard Lean axioms:

* `bitArrayMMPHF`: the $u$-bit indicator bit-array MMPHF (line 106).
* `chooseMMPHF` and `chooseMMPHF_space_near_n`: the $\lceil \log_2 \binom{u}{n} \rceil$-bit
  MMPHF matching the near-$n$ lower bound $O(n \alpha \log_2(1 / \alpha))$ for $u = (1 + \alpha)n$
  with $0 < \alpha < 1/4$ (line 112).
* `exists_staticFunction_family` and `exists_bloomFilter_family`: self-contained probabilistic
  counting constructions of compact static function and approximate-membership (Bloom filter)
  families, used both for the $O(n \log n)$ schemes here and for the BBPV / Kosolobov bucketed
  constructions in `BucketedUpperBound.lean`.
* `exists_deterministic_nlogn_mmphf`: deterministic $O(n \log n + \log\log u)$-bit MMPHF (line 106).
* `exists_randomized_nlogn_mmphf`: randomized $O(n \log n)$-expected-bit MMPHF for ALL $1 \le n < u$
  without any upper bound on $u$ (Section 2 line 106 & Remark 1).
-/

public section

namespace Papers.arxiv_2403_07760

/-! ### Bit-Array and Binomial-Encoding MMPHFs (Section 2, lines 106 & 112) -/

/-- The `u`-bit indicator bit-array MMPHF (Section 2, line 106): stores `B[x] = 1` iff
`x ∈ {x_0, ..., x_{n-1}}` and answers `rank(x) = #{y < x | B[y] = 1}`. -/
def bitArrayMMPHF {u n : ℕ} (hn : 0 < n) : DeterministicMMPHF u n u where
  rank x c :=
    ⟨min ((Finset.univ.filter fun y : Fin u => y < x ∧ c y = true).card) (n - 1), by omega⟩
  correct x := by
    classical
    let c : Cslib.BitString u := fun y => decide (y ∈ Finset.univ.image x)
    refine ⟨c, fun i => ?_⟩
    apply Fin.ext
    dsimp only
    have hflt : (Finset.univ.filter fun y : Fin u => y < x i ∧ c y = true) =
        (Finset.univ.filter fun j : Fin n => j < i).image x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, c,
        decide_eq_true_eq]
      constructor
      · rintro ⟨hyx, j, rfl⟩
        exact ⟨j, x.lt_iff_lt.mp hyx, rfl⟩
      · rintro ⟨j, hji, rfl⟩
        exact ⟨x.lt_iff_lt.mpr hji, j, rfl⟩
    have hcard : (Finset.univ.filter fun y : Fin u => y < x i ∧ c y = true).card = i.val := by
      rw [hflt, Finset.card_image_of_injective _ x.injective]
      have hfin : (Finset.univ.filter fun j : Fin n => j < i).card =
          (Finset.univ : Finset (Fin i.val)).card := by
        refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
        · intro k _
          exact ⟨⟨k.val, lt_trans k.isLt i.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
      simpa using hfin
    rw [hcard]
    have hi := i.isLt
    omega

/-- The `Nat.clog 2 (u.choose n)`-bit binomial-encoding MMPHF (Section 2, line 112): indexes all
`u.choose n` increasing sequences directly in `⌈log₂ (u.choose n)⌉` bits. -/
noncomputable def chooseMMPHF {u n : ℕ} (hn : 0 < n) (hnu : n ≤ u) :
    DeterministicMMPHF u n (Nat.clog 2 (u.choose n)) := by
  classical
  have : Nonempty (IncSeq u n) := incSeq_nonempty hnu
  let fam : IncSeq u n → Coloring u n := fun x y =>
    if h : ∃ i : Fin n, x i = y then h.choose else ⟨0, hn⟩
  refine DeterministicMMPHF.ofIndexedFamily fam ?_ ?_
  · rw [card_incSeq]
    exact Nat.le_pow_clog (by norm_num) _
  · intro x
    refine ⟨x, encodes_iff.mpr fun i => ?_⟩
    have hex : ∃ j : Fin n, x j = x i := ⟨i, rfl⟩
    have huniq : hex.choose = i := x.injective hex.choose_spec
    simp only [fam, hex, ↓reduceDIte, huniq]

/-- Ceiling-log upper bound: for every `m ≥ 1`, `(Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1`. -/
theorem nat_clog_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  by_cases h1 : m = 1
  · subst h1; simp
  · have hm2 : 2 ≤ m := by omega
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hm2
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hge
      push Not at hge
      have hle : Nat.clog 2 m ≤ Nat.clog 2 m - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
      omega
    have hltR : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by exact_mod_cast hlt
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hltR
    rw [Real.logb_two_pow] at hlog
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 m), Nat.cast_one] at hlog
    linarith

/-- Near-`n` space bound for `chooseMMPHF` (Section 2, line 112): when $u = (1 + \alpha) n$ with
$0 < \alpha < 1/4$, `Nat.clog 2 (u.choose n) ≤ 3 * n * α * log₂ (1 / α) + 1`, matching the
lower bound `deterministic_space_lower_bound_near_n`. -/
theorem chooseMMPHF_space_near_n {u n : ℕ} (hn : 0 < n) (hnu : n < u)
    (hsmall : ((u - n : ℕ) : ℝ) < (n : ℝ) / 4) :
    let α : ℝ := ((u - n : ℕ) : ℝ) / (n : ℝ)
    (Nat.clog 2 (u.choose n) : ℝ) ≤ 3 * (n : ℝ) * α * Real.logb 2 (1 / α) + 1 := by
  intro α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hun_pos : (0 : ℝ) < ((u - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := div_pos hun_pos hn_pos
  have hα_lt : α < 1 / 4 := by
    dsimp only [α]
    rw [div_lt_iff₀ hn_pos]
    linarith
  have hchoose_pos : 1 ≤ u.choose n := Nat.choose_pos (le_of_lt hnu)
  have hclog := nat_clog_le_logb_add_one hchoose_pos
  have hent := logb_choose_le_entropy hn hnu
  have hu_eq : (u : ℝ) = (n : ℝ) * (1 + α) := by
    dsimp only [α]
    rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hn_pos), Nat.cast_sub (le_of_lt hnu)]
    ring
  have hdiv1 : (u : ℝ) / (n : ℝ) = 1 + α := by
    rw [hu_eq, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
  have hdiv2 : (u : ℝ) / ((u - n : ℕ) : ℝ) = (1 + α) / α := by
    have hun_eq : ((u - n : ℕ) : ℝ) = (n : ℝ) * α := by
      dsimp only [α]
      rw [mul_div_cancel₀ _ (ne_of_gt hn_pos)]
    rw [hu_eq, hun_eq]
    field_simp [ne_of_gt hn_pos, ne_of_gt hα_pos]
  have hlog_inv : 2 < Real.logb 2 (1 / α) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) < 1 / α := by
      have h4' : (4 : ℝ) < 1 / α := by rw [lt_div_iff₀ hα_pos]; linarith
      linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    calc
      (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := (Real.logb_two_pow 2).symm
      _ < Real.logb 2 (1 / α) := Real.logb_lt_logb (by norm_num) (by norm_num) h4
  have hlog_1a : Real.logb 2 (1 + α) ≤ 2 * α := by
    have hln : Real.log (1 + α) ≤ α := by
      have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + α)
      linarith
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hterm1 : (n : ℝ) * Real.logb 2 (1 + α) ≤ (n : ℝ) * α * Real.logb 2 (1 / α) := by
    nlinarith [mul_pos hn_pos hα_pos]
  have hterm2 : ((u - n : ℕ) : ℝ) * Real.logb 2 ((1 + α) / α) ≤
      2 * (n : ℝ) * α * Real.logb 2 (1 / α) := by
    have hun_eq : ((u - n : ℕ) : ℝ) = (n : ℝ) * α := by
      dsimp only [α]
      rw [mul_div_cancel₀ _ (ne_of_gt hn_pos)]
    have hlog_split : Real.logb 2 ((1 + α) / α) = Real.logb 2 (1 + α) + Real.logb 2 (1 / α) := by
      rw [show (1 + α) / α = (1 + α) * (1 / α) by ring,
        Real.logb_mul (by linarith) (by positivity)]
    rw [hun_eq, hlog_split]
    have h2α : Real.logb 2 (1 + α) ≤ Real.logb 2 (1 / α) := by linarith
    nlinarith [mul_pos hn_pos hα_pos]
  rw [hdiv1, hdiv2] at hent
  linarith

/-! ### Probabilistic Static Function and Bloom-Filter Family Lemmas -/

/-- Auxiliary exponential-vs-power bound: for every `k : ℕ`, `2 ^ k * 2 ≤ Real.exp (k + 1)`. -/
private lemma two_pow_mul_two_le_exp (k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) * 2 ≤ Real.exp ((k : ℝ) + 1) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h2 : (2 : ℝ) ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hpow : ((2 ^ k : ℕ) : ℝ) * 2 = (2 : ℝ) ^ (k + 1) := by
    push_cast; rw [pow_succ]
  rw [hpow, h2]
  refine Real.exp_le_exp.mpr ?_
  have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  nlinarith

/-- Exact cardinality of functions `h : Fin U → Fin V` agreeing with a target function `val` on a
subset `S ⊆ Fin U`: equals `V ^ (U - S.card)`. -/
private lemma card_agree_on_subset {U V : ℕ} (S : Finset (Fin U)) (val : Fin U → Fin V) :
    (Finset.univ.filter fun h : Fin U → Fin V => ∀ y ∈ S, h y = val y).card =
      V ^ (U - S.card) := by
  classical
  let comp := {y : Fin U // y ∉ S}
  let e : (comp → Fin V) ≃ {h : Fin U → Fin V // ∀ y ∈ S, h y = val y} :=
    { toFun := fun g =>
        ⟨fun y => if hy : y ∈ S then val y else g ⟨y, hy⟩, fun y hy => by simp [hy]⟩
      invFun := fun h y => h.1 y.val
      left_inv := fun g => by
        funext y
        simp [y.property]
      right_inv := fun h => by
        apply Subtype.ext
        funext y
        by_cases hy : y ∈ S
        · simp [hy, h.2 y hy]
        · simp [hy] }
  have hcard1 : (Finset.univ.filter fun h : Fin U → Fin V => ∀ y ∈ S, h y = val y).card =
      Fintype.card {h : Fin U → Fin V // ∀ y ∈ S, h y = val y} := by
    rw [Fintype.card_subtype]
  rw [hcard1, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype]
  have hflt : (Finset.univ.filter fun y : Fin U => y ∉ S) = Finset.univ \ S := by
    ext y; simp
  rw [hflt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- Probabilistic-method hitting-set lemma: if for each `x : X`, `goodH x ⊆ (Fin U → Fin V)` has
density at least `1 / D` (`0 < V`, `0 < D`), then a family of
`N = D * (Nat.clog 2 (Fintype.card X + 1) + 1)` functions hits every `goodH x`. -/
private lemma exists_hitting_family {X : Type*} [Fintype X] {U V D : ℕ} (hV : 0 < V) (hD : 0 < D)
    (goodH : X → Finset (Fin U → Fin V))
    (hgood : ∀ x : X, V ^ U ≤ (goodH x).card * D) :
    let N := D * (Nat.clog 2 (Fintype.card X + 1) + 1)
    ∃ F : Fin N → Fin U → Fin V, ∀ x : X, ∃ idx : Fin N, F idx ∈ goodH x := by
  classical
  intro N
  by_cases hX0 : Fintype.card X = 0
  · refine ⟨fun _ _ => ⟨0, hV⟩, fun x => ?_⟩
    exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
  · let badH (x : X) : Finset (Fin U → Fin V) := Finset.univ \ goodH x
    let badF (x : X) : Finset (Fin N → Fin U → Fin V) :=
      Finset.univ.filter fun F => ∀ idx : Fin N, F idx ∈ badH x
    have hVU_pos : (0 : ℝ) < (V ^ U : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos hV)
    have hbad_x : ∀ x : X,
        ((badF x).card : ℝ) ≤
          (((V ^ U) ^ N : ℕ) : ℝ) * Real.exp (-((Nat.clog 2 (Fintype.card X + 1) : ℝ) + 1)) := by
      intro x
      have hcard_bad : (badH x).card = V ^ U - (goodH x).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
      have hcard_badF : (badF x).card = (badH x).card ^ N := by
        have heq : badF x = Fintype.piFinset (fun _ : Fin N => badH x) := by
          ext F; simp [badF, Fintype.mem_piFinset]
        rw [heq, Fintype.card_piFinset]
        simp
      have hgood_le_VU : (goodH x).card ≤ V ^ U := by
        calc
          (goodH x).card ≤ (Finset.univ : Finset (Fin U → Fin V)).card := Finset.card_le_univ _
          _ = V ^ U := by simp
      have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      have hfrac : ((badH x).card : ℝ) / ((V ^ U : ℕ) : ℝ) ≤ 1 - 1 / (D : ℝ) := by
        rw [hcard_bad, Nat.cast_sub hgood_le_VU, sub_div, div_self (ne_of_gt hVU_pos)]
        have hge : 1 / (D : ℝ) ≤ ((goodH x).card : ℝ) / ((V ^ U : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hD_posR hVU_pos, one_mul]
          exact_mod_cast hgood x
        linarith
      have h1sub : (1 - 1 / (D : ℝ)) ^ N ≤
          Real.exp (-((Nat.clog 2 (Fintype.card X + 1) : ℝ) + 1)) := by
        have hp1 : 1 / (D : ℝ) ≤ 1 := by
          rw [div_le_one hD_posR]
          exact_mod_cast hD
        refine Real.one_sub_pow_le_exp hp1 ?_
        have hNR : (N : ℝ) = (D : ℝ) * ((Nat.clog 2 (Fintype.card X + 1) : ℝ) + 1) := by
          dsimp only [N]; push_cast; ring
        rw [hNR, mul_one_div, mul_div_cancel_left₀ _ (ne_of_gt hD_posR)]
      rw [hcard_badF]
      have hbad_div : ((badH x).card : ℝ) ≤ ((V ^ U : ℕ) : ℝ) * (1 - 1 / (D : ℝ)) := by
        rwa [div_le_iff₀ hVU_pos, mul_comm] at hfrac
      calc
        (((badH x).card ^ N : ℕ) : ℝ) = ((badH x).card : ℝ) ^ N := by push_cast; rfl
        _ ≤ (((V ^ U : ℕ) : ℝ) * (1 - 1 / (D : ℝ))) ^ N :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hbad_div N
        _ = ((V ^ U : ℕ) : ℝ) ^ N * (1 - 1 / (D : ℝ)) ^ N := mul_pow _ _ N
        _ = (((V ^ U) ^ N : ℕ) : ℝ) * (1 - 1 / (D : ℝ)) ^ N := by push_cast; rfl
        _ ≤ (((V ^ U) ^ N : ℕ) : ℝ) * Real.exp (-((Nat.clog 2 (Fintype.card X + 1) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1sub (by positivity)
    let allBad : Finset (Fin N → Fin U → Fin V) := Finset.univ.biUnion badF
    have hallBad_lt : allBad.card < Fintype.card (Fin N → Fin U → Fin V) := by
      have hcard_tot : Fintype.card (Fin N → Fin U → Fin V) = (V ^ U) ^ N := by simp
      rw [hcard_tot]
      suffices hR : (allBad.card : ℝ) < (((V ^ U) ^ N : ℕ) : ℝ) by exact_mod_cast hR
      have hle_sum : (allBad.card : ℝ) ≤ ∑ x : X, ((badF x).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hX_lt_exp : (Fintype.card X : ℝ) <
          Real.exp ((Nat.clog 2 (Fintype.card X + 1) : ℝ) + 1) := by
        have h1 : Fintype.card X + 1 ≤ 2 ^ Nat.clog 2 (Fintype.card X + 1) :=
          Nat.le_pow_clog (by norm_num) _
        have h1R : (Fintype.card X : ℝ) + 1 ≤
            ((2 ^ Nat.clog 2 (Fintype.card X + 1) : ℕ) : ℝ) := by
          exact_mod_cast h1
        have h2 := two_pow_mul_two_le_exp (Nat.clog 2 (Fintype.card X + 1))
        linarith
      have hprod_lt : (Fintype.card X : ℝ) *
          Real.exp (-((Nat.clog 2 (Fintype.card X + 1) : ℝ) + 1)) < 1 := by
        rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
        exact hX_lt_exp
      calc
        (allBad.card : ℝ) ≤ ∑ x : X, ((badF x).card : ℝ) := hle_sum
        _ ≤ ∑ _x : X, ((((V ^ U) ^ N : ℕ) : ℝ) *
              Real.exp (-((Nat.clog 2 (Fintype.card X + 1) : ℝ) + 1))) :=
            Finset.sum_le_sum fun x _ => hbad_x x
        _ = (((V ^ U) ^ N : ℕ) : ℝ) *
              ((Fintype.card X : ℝ) * Real.exp (-((Nat.clog 2 (Fintype.card X + 1) : ℝ) + 1))) := by
            simp; ring
        _ < (((V ^ U) ^ N : ℕ) : ℝ) * 1 :=
            mul_lt_mul_of_pos_left hprod_lt (by positivity)
        _ = (((V ^ U) ^ N : ℕ) : ℝ) := mul_one _
    have hne : (Finset.univ \ allBad).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨F, hF⟩ := hne
    have hF_not : F ∉ allBad := (Finset.mem_sdiff.mp hF).2
    refine ⟨F, fun x => ?_⟩
    have hF_not_x : F ∉ badF x := fun h =>
      hF_not (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, h⟩)
    simp only [badF, badH, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      not_forall, not_not] at hF_not_x
    exact hF_not_x

/-- **Static Function Family Lemma** (probabilistic method, unconditional under standard Lean
axioms): for any finite input space `X`, universe `Fin U`, value set `Fin V` (`0 < V`), and
key-set map `keys : X → Finset (Fin U)` of size `≤ m` with target values `val : X → Fin U → Fin V`,
there exists a family of `N = V ^ m * (Nat.clog 2 (Fintype.card X + 1) + 1)` functions
`F : Fin N → Fin U → Fin V` such that every `x : X` is matched on `keys x` by some `F idx`. -/
theorem exists_staticFunction_family {X : Type*} [Fintype X] {U V m : ℕ} (hV : 0 < V)
    (keys : X → Finset (Fin U)) (hkeys : ∀ x, (keys x).card ≤ m)
    (val : X → Fin U → Fin V) :
    let N := V ^ m * (Nat.clog 2 (Fintype.card X + 1) + 1)
    ∃ F : Fin N → Fin U → Fin V, ∀ x : X, ∃ idx : Fin N, ∀ y ∈ keys x, F idx y = val x y := by
  classical
  let goodH (x : X) : Finset (Fin U → Fin V) :=
    Finset.univ.filter fun h => ∀ y ∈ keys x, h y = val x y
  obtain ⟨F, hF⟩ := exists_hitting_family hV (Nat.pow_pos hV) goodH fun x => by
    have hcard_good : (goodH x).card = V ^ (U - (keys x).card) :=
      card_agree_on_subset (keys x) (val x)
    have hsub : U ≤ (U - (keys x).card) + m := by
      have hleU : (keys x).card ≤ U := by simpa using Finset.card_le_univ (keys x)
      have := hkeys x
      omega
    rw [hcard_good, ← pow_add]
    exact Nat.pow_le_pow_right hV hsub
  refine ⟨F, fun x => ?_⟩
  obtain ⟨idx, hidx⟩ := hF x
  exact ⟨idx, (Finset.mem_filter.mp hidx).2⟩

/-- **Approximate-Membership (Bloom-Filter) Family Lemma** (probabilistic method, unconditional
under standard Lean axioms): given disjoint positive/negative query sets `(H x, Q x)` in `Fin U`
with `(H x).card ≤ m` and `2 * (Q x).card ≤ (B + 1) * V` (`0 < V`), there exists a family of
`N = 2 * V ^ m * (Nat.clog 2 (Fintype.card X + 1) + 1)` functions `F : Fin N → Fin U → Fin V`
such that every `x : X` has an index `idx` vanishing identically on `H x` with at most `B` false
positives on `Q x`. -/
theorem exists_bloomFilter_family {X : Type*} [Fintype X] {U V m B : ℕ} (hV : 0 < V)
    (H Q : X → Finset (Fin U)) (hdisj : ∀ x, Disjoint (H x) (Q x))
    (hH : ∀ x, (H x).card ≤ m) (hQ : ∀ x, 2 * (Q x).card ≤ (B + 1) * V) :
    let N := 2 * V ^ m * (Nat.clog 2 (Fintype.card X + 1) + 1)
    ∃ F : Fin N → Fin U → Fin V, ∀ x : X, ∃ idx : Fin N,
      (∀ y ∈ H x, F idx y = ⟨0, hV⟩) ∧
      ((Q x).filter fun y => F idx y = ⟨0, hV⟩).card ≤ B := by
  classical
  intro N
  by_cases hX0 : Fintype.card X = 0
  · refine ⟨fun _ _ => ⟨0, hV⟩, fun x => ?_⟩
    exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
  · let z0 : Fin V := ⟨0, hV⟩
    let agreeH (x : X) : Finset (Fin U → Fin V) :=
      Finset.univ.filter fun h => ∀ y ∈ H x, h y = z0
    let goodH (x : X) : Finset (Fin U → Fin V) :=
      (agreeH x).filter fun h => ((Q x).filter fun y => h y = z0).card ≤ B
    -- Markov bound: for each `x`, at least half of `agreeH x` lies in `goodH x`.
    have hgood_ge : ∀ x : X, V ^ (U - (H x).card) ≤ 2 * (goodH x).card := by
      intro x
      have hcard_ag : (agreeH x).card = V ^ (U - (H x).card) :=
        card_agree_on_subset (H x) (fun _ => z0)
      let failH := (agreeH x).filter fun h => B + 1 ≤ ((Q x).filter fun y => h y = z0).card
      have hsum_fp : ∑ h ∈ agreeH x, ((Q x).filter fun y => h y = z0).card =
          (Q x).card * V ^ (U - ((H x).card + 1)) := by
        have hswap :
            ∑ h ∈ agreeH x, ((Q x).filter fun y => h y = z0).card =
              ∑ y ∈ Q x, ((agreeH x).filter fun h => h y = z0).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
        rw [hswap]
        trans (∑ _y ∈ Q x, V ^ (U - ((H x).card + 1)))
        · refine Finset.sum_congr rfl fun y hy => ?_
          have hyNotH : y ∉ H x := Finset.disjoint_right.mp (hdisj x) hy
          have hflt_eq : (agreeH x).filter (fun h => h y = z0) =
              Finset.univ.filter (fun h : Fin U → Fin V => ∀ z ∈ insert y (H x), h z = z0) := by
            ext h
            simp only [agreeH, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hH', hy'⟩ z (rfl | hz)
              · exact hy'
              · exact hH' z hz
            · intro hall
              exact ⟨fun z hz => hall z (Or.inr hz), hall y (Or.inl rfl)⟩
          rw [hflt_eq, card_agree_on_subset, Finset.card_insert_of_notMem hyNotH]
        · simp
      have hmarkov : failH.card * (B + 1) ≤ (Q x).card * V ^ (U - ((H x).card + 1)) := by
        rw [← hsum_fp]
        calc
          failH.card * (B + 1) = ∑ _h ∈ failH, (B + 1) := by simp
          _ ≤ ∑ h ∈ failH, ((Q x).filter fun y => h y = z0).card :=
              Finset.sum_le_sum fun h hh => (Finset.mem_filter.mp hh).2
          _ ≤ ∑ h ∈ agreeH x, ((Q x).filter fun y => h y = z0).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hfail_half : 2 * failH.card ≤ (agreeH x).card := by
        by_cases hQ0 : (Q x).card = 0
        · rw [hQ0, zero_mul] at hmarkov
          have : failH.card = 0 := by nlinarith
          omega
        · have hy_ex : (Q x).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hQ0)
          obtain ⟨y₀, hy₀⟩ := hy_ex
          have hy₀_not : y₀ ∉ H x := Finset.disjoint_right.mp (hdisj x) hy₀
          have hHU_lt : (H x).card + 1 ≤ U := by
            have h1 := Finset.card_le_univ (insert y₀ (H x))
            rw [Finset.card_insert_of_notMem hy₀_not, Fintype.card_fin] at h1
            exact h1
          have hpow_step : V * V ^ (U - ((H x).card + 1)) = V ^ (U - (H x).card) := by
            rw [← pow_succ']
            congr 1; omega
          have h1 : 2 * (failH.card * (B + 1)) ≤ 2 * (Q x).card * V ^ (U - ((H x).card + 1)) := by
            nlinarith
          have h2 : 2 * (Q x).card * V ^ (U - ((H x).card + 1)) ≤
              ((B + 1) * V) * V ^ (U - ((H x).card + 1)) :=
            Nat.mul_le_mul_right _ (hQ x)
          have h3 : ((B + 1) * V) * V ^ (U - ((H x).card + 1)) =
              (B + 1) * V ^ (U - (H x).card) := by
            rw [mul_assoc, hpow_step]
          rw [hcard_ag]
          nlinarith
      have hpart : (goodH x).card + failH.card = (agreeH x).card := by
        have hdisj' : Disjoint (goodH x) failH := by
          rw [Finset.disjoint_left]
          intro h h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hunion : goodH x ∪ failH = agreeH x := by
          ext h
          simp only [goodH, failH, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
          · intro h1
            by_cases hle : ((Q x).filter fun y => h y = z0).card ≤ B
            · exact Or.inl ⟨h1, hle⟩
            · exact Or.inr ⟨h1, by omega⟩
        rw [← Finset.card_union_of_disjoint hdisj', hunion]
      rw [← hcard_ag]
      omega
    obtain ⟨F, hF⟩ := exists_hitting_family hV (D := 2 * V ^ m)
      (Nat.mul_pos (by norm_num : 0 < 2) (Nat.pow_pos hV)) goodH
      fun x => by
        have hsub : U ≤ (U - (H x).card) + m := by
          have hleU : (H x).card ≤ U := by simpa using Finset.card_le_univ (H x)
          have := hH x; omega
        calc
          V ^ U ≤ V ^ ((U - (H x).card) + m) := Nat.pow_le_pow_right hV hsub
          _ = V ^ (U - (H x).card) * V ^ m := pow_add _ _ _
          _ ≤ (2 * (goodH x).card) * V ^ m := Nat.mul_le_mul_right _ (hgood_ge x)
          _ = (goodH x).card * (2 * V ^ m) := by ring
    refine ⟨F, fun x => ?_⟩
    obtain ⟨idx, hidx⟩ := hF x
    exact ⟨idx, by simpa [goodH, agreeH] using hidx⟩

/-- **Indexed Approximate-Membership (Bloom-Filter) Family Lemma** (probabilistic method,
unconditional under standard Lean axioms): given a positive query set `H x ⊆ Fin U` of size at most
`m` and an indexed family of negative query sets `Q x i ⊆ Fin U` (`i : ι`) each disjoint from `H x`
with `2 * ∑ i, (Q x i).card ≤ (B + 1) * V` (`0 < V`), there exists a family of
`N = 2 * V ^ m * (Nat.clog 2 (Fintype.card X + 1) + 1)` functions `F : Fin N → Fin U → Fin V`
such that every `x : X` has an index `idx` vanishing identically on `H x` for which at most `B`
indices `i : ι` suffer any false positive `∃ y ∈ Q x i, F idx y = 0`. -/
theorem exists_bloomFilter_family_indexed {X ι : Type*} [Fintype X] [Fintype ι]
    {U V m B : ℕ} (hV : 0 < V)
    (H : X → Finset (Fin U)) (Q : X → ι → Finset (Fin U))
    (hdisj : ∀ x i, Disjoint (H x) (Q x i))
    (hH : ∀ x, (H x).card ≤ m)
    (hQ : ∀ x, 2 * (∑ i : ι, (Q x i).card) ≤ (B + 1) * V) :
    let N := 2 * V ^ m * (Nat.clog 2 (Fintype.card X + 1) + 1)
    ∃ F : Fin N → Fin U → Fin V, ∀ x : X, ∃ idx : Fin N,
      (∀ y ∈ H x, F idx y = ⟨0, hV⟩) ∧
      (Finset.univ.filter fun i : ι => ∃ y ∈ Q x i, F idx y = ⟨0, hV⟩).card ≤ B := by
  classical
  intro N
  by_cases hX0 : Fintype.card X = 0
  · refine ⟨fun _ _ => ⟨0, hV⟩, fun x => ?_⟩
    exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
  · let z0 : Fin V := ⟨0, hV⟩
    let agreeH (x : X) : Finset (Fin U → Fin V) :=
      Finset.univ.filter fun h => ∀ y ∈ H x, h y = z0
    let goodH (x : X) : Finset (Fin U → Fin V) :=
      (agreeH x).filter fun h =>
        (Finset.univ.filter fun i : ι => ∃ y ∈ Q x i, h y = z0).card ≤ B
    have hgood_ge : ∀ x : X, V ^ (U - (H x).card) ≤ 2 * (goodH x).card := by
      intro x
      have hcard_ag : (agreeH x).card = V ^ (U - (H x).card) :=
        card_agree_on_subset (H x) (fun _ => z0)
      let failH := (agreeH x).filter fun h =>
        B + 1 ≤ (Finset.univ.filter fun i : ι => ∃ y ∈ Q x i, h y = z0).card
      have hsum_single : ∀ i : ι,
          ∑ h ∈ agreeH x, ((Q x i).filter fun y => h y = z0).card =
            (Q x i).card * V ^ (U - ((H x).card + 1)) := by
        intro i
        have hswap :
            ∑ h ∈ agreeH x, ((Q x i).filter fun y => h y = z0).card =
              ∑ y ∈ Q x i, ((agreeH x).filter fun h => h y = z0).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
        rw [hswap]
        trans (∑ _y ∈ Q x i, V ^ (U - ((H x).card + 1)))
        · refine Finset.sum_congr rfl fun y hy => ?_
          have hyNotH : y ∉ H x := Finset.disjoint_right.mp (hdisj x i) hy
          have hflt_eq : (agreeH x).filter (fun h => h y = z0) =
              Finset.univ.filter (fun h : Fin U → Fin V => ∀ z ∈ insert y (H x), h z = z0) := by
            ext h
            simp only [agreeH, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hH', hy'⟩ z (rfl | hz)
              · exact hy'
              · exact hH' z hz
            · intro hall
              exact ⟨fun z hz => hall z (Or.inr hz), hall y (Or.inl rfl)⟩
          rw [hflt_eq, card_agree_on_subset, Finset.card_insert_of_notMem hyNotH]
        · simp
      have hsum_fp :
          ∑ h ∈ agreeH x, (Finset.univ.filter fun i : ι => ∃ y ∈ Q x i, h y = z0).card ≤
            (∑ i : ι, (Q x i).card) * V ^ (U - ((H x).card + 1)) := by
        calc
          ∑ h ∈ agreeH x, (Finset.univ.filter fun i : ι => ∃ y ∈ Q x i, h y = z0).card
              ≤ ∑ h ∈ agreeH x, ∑ i : ι, ((Q x i).filter fun y => h y = z0).card := by
                refine Finset.sum_le_sum fun h _ => ?_
                rw [Finset.card_filter]
                refine Finset.sum_le_sum fun i _ => ?_
                split_ifs with hex
                · obtain ⟨y, hyQ, hy0⟩ := hex
                  exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyQ, hy0⟩⟩
                · exact Nat.zero_le _
          _ = ∑ i : ι, ∑ h ∈ agreeH x, ((Q x i).filter fun y => h y = z0).card := Finset.sum_comm
          _ = ∑ i : ι, (Q x i).card * V ^ (U - ((H x).card + 1)) :=
              Finset.sum_congr rfl fun i _ => hsum_single i
          _ = (∑ i : ι, (Q x i).card) * V ^ (U - ((H x).card + 1)) :=
              (Finset.sum_mul _ _ _).symm
      have hmarkov : failH.card * (B + 1) ≤
          (∑ i : ι, (Q x i).card) * V ^ (U - ((H x).card + 1)) := by
        calc
          failH.card * (B + 1) = ∑ _h ∈ failH, (B + 1) := by simp
          _ ≤ ∑ h ∈ failH, (Finset.univ.filter fun i : ι => ∃ y ∈ Q x i, h y = z0).card :=
              Finset.sum_le_sum fun h hh => (Finset.mem_filter.mp hh).2
          _ ≤ ∑ h ∈ agreeH x, (Finset.univ.filter fun i : ι => ∃ y ∈ Q x i, h y = z0).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ ≤ (∑ i : ι, (Q x i).card) * V ^ (U - ((H x).card + 1)) := hsum_fp
      have hfail_half : 2 * failH.card ≤ (agreeH x).card := by
        by_cases hQ0 : ∑ i : ι, (Q x i).card = 0
        · rw [hQ0, zero_mul] at hmarkov
          have : failH.card = 0 := by nlinarith
          omega
        · have hi_ex : ∃ i : ι, 0 < (Q x i).card := by
            by_contra hall
            push Not at hall
            exact hQ0 (Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i))
          obtain ⟨i₀, hi₀⟩ := hi_ex
          obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hi₀
          have hy₀_not : y₀ ∉ H x := Finset.disjoint_right.mp (hdisj x i₀) hy₀
          have hHU_lt : (H x).card + 1 ≤ U := by
            have h1 := Finset.card_le_univ (insert y₀ (H x))
            rw [Finset.card_insert_of_notMem hy₀_not, Fintype.card_fin] at h1
            exact h1
          have hpow_step : V * V ^ (U - ((H x).card + 1)) = V ^ (U - (H x).card) := by
            rw [← pow_succ']
            congr 1; omega
          have h1 : 2 * (failH.card * (B + 1)) ≤
              2 * (∑ i : ι, (Q x i).card) * V ^ (U - ((H x).card + 1)) := by nlinarith
          have h2 : 2 * (∑ i : ι, (Q x i).card) * V ^ (U - ((H x).card + 1)) ≤
              ((B + 1) * V) * V ^ (U - ((H x).card + 1)) :=
            Nat.mul_le_mul_right _ (hQ x)
          have h3 : ((B + 1) * V) * V ^ (U - ((H x).card + 1)) =
              (B + 1) * V ^ (U - (H x).card) := by
            rw [mul_assoc, hpow_step]
          rw [hcard_ag]
          nlinarith
      have hpart : (goodH x).card + failH.card = (agreeH x).card := by
        have hdisj' : Disjoint (goodH x) failH := by
          rw [Finset.disjoint_left]
          intro h h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hunion : goodH x ∪ failH = agreeH x := by
          ext h
          simp only [goodH, failH, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
          · intro h1
            by_cases hle : (Finset.univ.filter fun i : ι => ∃ y ∈ Q x i, h y = z0).card ≤ B
            · exact Or.inl ⟨h1, hle⟩
            · exact Or.inr ⟨h1, by omega⟩
        rw [← Finset.card_union_of_disjoint hdisj', hunion]
      rw [← hcard_ag]
      omega
    obtain ⟨F, hF⟩ := exists_hitting_family hV (D := 2 * V ^ m)
      (Nat.mul_pos (by norm_num : 0 < 2) (Nat.pow_pos hV)) goodH
      fun x => by
        have hsub : U ≤ (U - (H x).card) + m := by
          have hleU : (H x).card ≤ U := by simpa using Finset.card_le_univ (H x)
          have := hH x; omega
        calc
          V ^ U ≤ V ^ ((U - (H x).card) + m) := Nat.pow_le_pow_right hV hsub
          _ = V ^ (U - (H x).card) * V ^ m := pow_add _ _ _
          _ ≤ (2 * (goodH x).card) * V ^ m := Nat.mul_le_mul_right _ (hgood_ge x)
          _ = (goodH x).card * (2 * V ^ m) := by ring
    refine ⟨F, fun x => ?_⟩
    obtain ⟨idx, hidx⟩ := hF x
    exact ⟨idx, by simpa [goodH, agreeH] using hidx⟩

/-! ### Deterministic $O(n \log n + \log\log u)$ and Randomized $O(n \log n)$ MMPHFs -/

/-- **Deterministic $O(n \log n + \log\log u)$-bit MMPHF** (Section 2, line 106): for every
`1 ≤ n < u`, there exists a deterministic MMPHF using at most
`n * log₂ n + log₂ (n * log₂ u + 4) + 3` bits. -/
theorem exists_deterministic_nlogn_mmphf {u n : ℕ} (hn : 1 ≤ n) (hnu : n < u) :
    ∃ S : ℕ,
      (S : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) +
          Real.logb 2 ((n : ℝ) * Real.logb 2 (u : ℝ) + 4) + 3 ∧
      Nonempty (DeterministicMMPHF u n S) := by
  classical
  let keys : IncSeq u n → Finset (Fin u) := fun x => Finset.univ.image x
  have hkeys : ∀ x : IncSeq u n, (keys x).card ≤ n := fun x => by
    rw [Finset.card_image_of_injective _ x.injective]
    simp
  let val : IncSeq u n → Fin u → Fin n := fun x y =>
    if h : ∃ i : Fin n, x i = y then h.choose else ⟨0, by omega⟩
  obtain ⟨F, hF⟩ := exists_staticFunction_family (by omega : 0 < n) keys hkeys val
  let N := n ^ n * (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1)
  have hN_pos : 1 ≤ N := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _)
  let S := Nat.clog 2 N
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  refine ⟨S, ?_, ⟨DeterministicMMPHF.ofIndexedFamily F (by
      rw [Fintype.card_fin]; exact Nat.le_pow_clog (by norm_num) N) (fun x => by
      obtain ⟨idx, hidx⟩ := hF x
      refine ⟨idx, encodes_iff.mpr fun i => ?_⟩
      have hmem : x i ∈ keys x := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hval := hidx (x i) hmem
      have hex : ∃ j : Fin n, x j = x i := ⟨i, rfl⟩
      have huniq : hex.choose = i := x.injective hex.choose_spec
      simpa only [val, hex, ↓reduceDIte, huniq] using hval)⟩⟩
  have hclog_S := nat_clog_le_logb_add_one hN_pos
  have hchoose_le : u.choose n + 1 ≤ u ^ n + 1 := by
    have h1 : u.choose n ≤ u ^ n := by
      calc
        u.choose n ≤ u.descFactorial n := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
        _ ≤ u ^ n := Nat.descFactorial_le_pow u n
    omega
  have hclog_X : (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) : ℝ) + 1 ≤
      (n : ℝ) * Real.logb 2 (u : ℝ) + 4 := by
    rw [card_incSeq]
    have h1 := nat_clog_le_logb_add_one (show 1 ≤ u.choose n + 1 by omega)
    have hu2 : 2 ≤ u := by omega
    have h2 : ((u.choose n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * ((u ^ n : ℕ) : ℝ) := by
      have hle : u.choose n + 1 ≤ 2 * u ^ n := by
        have hpow_pos : 1 ≤ u ^ n := Nat.pow_pos (by omega)
        omega
      exact_mod_cast hle
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at hlog
    have hpow_log : Real.logb 2 ((u ^ n : ℕ) : ℝ) = (n : ℝ) * Real.logb 2 (u : ℝ) := by
      push_cast
      rw [Real.logb_pow]
    linarith
  have hlogN : Real.logb 2 (N : ℝ) ≤
      (n : ℝ) * Real.logb 2 (n : ℝ) + Real.logb 2 ((n : ℝ) * Real.logb 2 (u : ℝ) + 4) := by
    have hN_cast : (N : ℝ) = ((n ^ n : ℕ) : ℝ) *
        ((Nat.clog 2 (Fintype.card (IncSeq u n) + 1) : ℝ) + 1) := by
      dsimp only [N]; push_cast; ring
    rw [hN_cast, Real.logb_mul (by positivity) (by positivity)]
    have h1 : Real.logb 2 ((n ^ n : ℕ) : ℝ) = (n : ℝ) * Real.logb 2 (n : ℝ) := by
      push_cast; rw [Real.logb_pow]
    have h2 : Real.logb 2 ((Nat.clog 2 (Fintype.card (IncSeq u n) + 1) : ℝ) + 1) ≤
        Real.logb 2 ((n : ℝ) * Real.logb 2 (u : ℝ) + 4) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hclog_X
    linarith
  linarith

/-- Helper: encode a natural number `m < 2 ^ L` as a fixed-length `List Bool` of length `L`. -/
private def natToBits (L m : ℕ) : List Bool :=
  (List.finRange L).map fun j => m.testBit j.val

/-- Helper: decode a `List Bool` of length `L` back to a natural number. -/
private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private lemma natToBits_length (L m : ℕ) : (natToBits L m).length = L := by
  simp [natToBits]

private lemma bitsToNat_natToBits {L m : ℕ} (hm : m < 2 ^ L) :
    bitsToNat (natToBits L m) = m := by
  induction L generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    simp [natToBits, bitsToNat, hm0]
  | succ k ih =>
    have hcons : natToBits (k + 1) m = m.testBit 0 :: natToBits k (m / 2) := by
      simp only [natToBits, List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp [Function.comp, Nat.testBit_div_two]
    rw [hcons, bitsToNat, ih (by rw [pow_succ'] at hm; omega)]
    have h0 : (if m.testBit 0 then 1 else 0) = m % 2 := by
      rw [Nat.testBit_zero]
      cases h : m % 2 with
      | zero => simp
      | succ r =>
        have hr0 : r = 0 := by have := Nat.mod_lt m (by norm_num : 0 < 2); omega
        subst hr0; simp
    rw [h0]
    have hdm := Nat.div_add_mod m 2
    omega

/-- Helper: count leading `false` bits before the first `true` bit (Elias unary decoding). -/
private def countLeadingFalse : List Bool → ℕ
  | [] => 0
  | false :: rest => countLeadingFalse rest + 1
  | true :: _ => 0

private lemma countLeadingFalse_replicate_true (j : ℕ) (rest : List Bool) :
    countLeadingFalse (List.replicate j false ++ true :: rest) = j := by
  induction j with
  | zero => simp [countLeadingFalse]
  | succ k ih => simpa [List.replicate_succ, countLeadingFalse] using ih

/-- Helper: drop `j` leading `false` bits and one `true` delimiter. -/
private def dropUnary (j : ℕ) (bs : List Bool) : List Bool := bs.drop (j + 1)

private lemma dropUnary_append (j : ℕ) (rest : List Bool) :
    dropUnary j (List.replicate j false ++ true :: rest) = rest := by
  unfold dropUnary
  have h1 : (List.replicate j false ++ [true]) ++ rest =
      List.replicate j false ++ true :: rest := by simp
  rw [← h1, List.drop_left' (by simp)]

/-- **Randomized $O(n \log n)$-expected-bit MMPHF for ALL $1 \le n < u$** (Section 2, line 106 &
Remark 1): using a free random tape of independent hash functions `Fin u → Fin (2 * n ^ 2)`,
there exists a finite tape space `R` with uniform distribution `μ : PMF R` and a randomized MMPHF
`M : RandomizedMMPHF u n R` whose worst-case expected bit length is at most
`2 * n * max 1 (log₂ n) + 12`, with **no** dependence on `u`. -/
theorem exists_randomized_nlogn_mmphf {u n : ℕ} (hn : 1 ≤ n) (hnu : n < u) :
    ∃ (R : Type) (_ : Fintype R) (μ : PMF R) (M : RandomizedMMPHF u n R),
      maxExpectedSpace M μ ≤
        ENNReal.ofReal (2 * (n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) + 16) := by
  classical
  -- Step 1: Deterministic static-function family on small universe `U' = 2 * n ^ 2` (independent
  -- of `u`!), covering all `≤ n`-element subsets and target assignments into `Fin n`.
  let U' := 2 * n ^ 2
  have hU'_pos : 0 < U' := by positivity
  let X' := Fin n → Fin U'
  let keys' (g : X') : Finset (Fin U') := Finset.univ.image g
  have hkeys' : ∀ g : X', (keys' g).card ≤ n := fun g =>
    le_trans Finset.card_image_le (by simp)
  let val' (g : X') (a : Fin U') : Fin n :=
    if h : ∃ i : Fin n, g i = a then h.choose else ⟨0, by omega⟩
  obtain ⟨Fsmall, hFsmall⟩ :=
    exists_staticFunction_family (by omega : 0 < n) keys' hkeys' val'
  let Nsmall := n ^ n * (Nat.clog 2 (Fintype.card X' + 1) + 1)
  have hNsmall_pos : 1 ≤ Nsmall := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _)
  let Ssmall := Nat.clog 2 Nsmall
  -- Bound `Ssmall ≤ 2 * n * max 1 (log₂ n) + 10`.
  have hSsmall_le : (Ssmall : ℝ) ≤ 2 * (n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) + 10 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hclog_S := nat_clog_le_logb_add_one hNsmall_pos
    have hcardX' : Fintype.card X' = U' ^ n := by simp [X']
    have hclog_X' : (Nat.clog 2 (Fintype.card X' + 1) : ℝ) + 1 ≤
        (n : ℝ) * Real.logb 2 (U' : ℝ) + 4 := by
      rw [hcardX']
      have h1 := nat_clog_le_logb_add_one (show 1 ≤ U' ^ n + 1 by omega)
      have h2 : ((U' ^ n + 1 : ℕ) : ℝ) ≤ 2 * ((U' ^ n : ℕ) : ℝ) := by
        have hpos : 1 ≤ U' ^ n := Nat.pow_pos hU'_pos
        exact_mod_cast (show U' ^ n + 1 ≤ 2 * U' ^ n by omega)
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at hlog
      have hpow_log : Real.logb 2 ((U' ^ n : ℕ) : ℝ) = (n : ℝ) * Real.logb 2 (U' : ℝ) := by
        push_cast; rw [Real.logb_pow]
      linarith
    have hlogU' : Real.logb 2 (U' : ℝ) ≤ 2 * max 1 (Real.logb 2 (n : ℝ)) + 1 := by
      have hU'_cast : (U' : ℝ) = 2 * (n : ℝ) ^ 2 := by dsimp only [U']; push_cast; ring
      rw [hU'_cast, Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num), Real.logb_pow]
      have hle : Real.logb 2 (n : ℝ) ≤ max 1 (Real.logb 2 (n : ℝ)) := le_max_right _ _
      push_cast; linarith
    have hlog_lin : Real.logb 2 ((n : ℝ) * Real.logb 2 (U' : ℝ) + 4) ≤
        (n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) + 6 := by
      have harg_le : (n : ℝ) * Real.logb 2 (U' : ℝ) + 4 ≤
          (2 : ℝ) ^ ((n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) + 6) := by
        have hlin : (n : ℝ) * Real.logb 2 (U' : ℝ) + 4 ≤
            3 * ((n : ℝ) * max 1 (Real.logb 2 (n : ℝ))) + 4 := by
          have h1 : (n : ℝ) * (2 * max 1 (Real.logb 2 (n : ℝ)) + 1) ≤
              3 * ((n : ℝ) * max 1 (Real.logb 2 (n : ℝ))) := by
            have hm1 : (1 : ℝ) ≤ max 1 (Real.logb 2 (n : ℝ)) := le_max_left _ _
            nlinarith
          have h2 : (n : ℝ) * Real.logb 2 (U' : ℝ) ≤
              (n : ℝ) * (2 * max 1 (Real.logb 2 (n : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_left hlogU' (le_of_lt hn_pos)
          linarith
        -- For any `y ≥ 0`, `3 * y + 4 ≤ 2 ^ (y + 6)` since `2^6 = 64` and `2^y ≥ 1 + y * ln 2`.
        have hy_nn : (0 : ℝ) ≤ (n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) := by
          exact mul_nonneg (le_of_lt hn_pos) (le_trans zero_le_one (le_max_left _ _))
        have h2y : 1 + (1 / 2 : ℝ) * ((n : ℝ) * max 1 (Real.logb 2 (n : ℝ))) ≤
            (2 : ℝ) ^ ((n : ℝ) * max 1 (Real.logb 2 (n : ℝ))) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
          have hexp := Real.add_one_le_exp
            (Real.log 2 * ((n : ℝ) * max 1 (Real.logb 2 (n : ℝ))))
          nlinarith
        have h64 : (2 : ℝ) ^ ((n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) + 6) =
            64 * (2 : ℝ) ^ ((n : ℝ) * max 1 (Real.logb 2 (n : ℝ))) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num; ring
        linarith
      calc
        Real.logb 2 ((n : ℝ) * Real.logb 2 (U' : ℝ) + 4)
          ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) + 6)) :=
            Real.logb_le_logb_of_le (by norm_num) (by
              have hU1 : (1 : ℝ) ≤ (U' : ℝ) := by exact_mod_cast hU'_pos
              have : 0 ≤ Real.logb 2 (U' : ℝ) := Real.logb_nonneg (by norm_num) hU1
              nlinarith) harg_le
        _ = (n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) + 6 :=
            Real.logb_rpow (by norm_num) (by norm_num)
    have hlogN : Real.logb 2 (Nsmall : ℝ) ≤
        2 * (n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) + 6 := by
      have hN_cast : (Nsmall : ℝ) = ((n ^ n : ℕ) : ℝ) *
          ((Nat.clog 2 (Fintype.card X' + 1) : ℝ) + 1) := by
        dsimp only [Nsmall]; push_cast; ring
      rw [hN_cast, Real.logb_mul (by positivity) (by positivity)]
      have h1 : Real.logb 2 ((n ^ n : ℕ) : ℝ) ≤ (n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) := by
        push_cast
        rw [Real.logb_pow]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hn_pos)
      have h2 : Real.logb 2 ((Nat.clog 2 (Fintype.card X' + 1) : ℝ) + 1) ≤
          Real.logb 2 ((n : ℝ) * Real.logb 2 (U' : ℝ) + 4) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hclog_X'
      linarith
    linarith
  -- Step 2: Finite random tape `R = Fin K → (Fin u → Fin U')` with `K = clog₂(Sfall + 1) + 2`.
  let fallbackM := chooseMMPHF (by omega : 0 < n) (le_of_lt hnu)
  let Sfall := Nat.clog 2 (u.choose n)
  let K := Nat.clog 2 (Sfall + 1) + 2
  let R := Fin K → (Fin u → Fin U')
  have : Nonempty R := ⟨fun _ _ => ⟨0, hU'_pos⟩⟩
  let μ : PMF R := Cslib.Probability.PMF.uniformOfFintype R
  -- Helper: injectivity of a single hash `h : Fin u → Fin U'` on `x : IncSeq u n`.
  let isGood (h : Fin u → Fin U') (x : IncSeq u n) : Prop :=
    Function.Injective (fun i : Fin n => h (x i))
  -- Build the randomized MMPHF `M`.
  let encodeFn (r : R) (x : IncSeq u n) : List Bool :=
    if h : ∃ j : Fin K, isGood (r j) x then
      let jVal := Nat.find (show ∃ j : ℕ, ∃ hj : j < K, isGood (r ⟨j, hj⟩) x from
        let ⟨j, hj⟩ := h; ⟨j.val, j.isLt, hj⟩)
      let hjLt : jVal < K := (Nat.find_spec (show ∃ j : ℕ, ∃ hj : j < K, isGood (r ⟨j, hj⟩) x from
        let ⟨j, hj⟩ := h; ⟨j.val, j.isLt, hj⟩)).1
      let idx := (hFsmall (fun i => r ⟨jVal, hjLt⟩ (x i))).choose
      List.replicate jVal false ++ true :: natToBits Ssmall idx.val
    else
      let c := (fallbackM.correct x).choose
      List.replicate K false ++ (List.finRange Sfall).map c
  let rankFn (r : R) (a : Fin u) (bs : List Bool) : Fin n :=
    let jVal := countLeadingFalse bs
    if hj : jVal < K then
      let idxVal := bitsToNat (dropUnary jVal bs)
      if hidx : idxVal < Nsmall then
        Fsmall ⟨idxVal, hidx⟩ (r ⟨jVal, hj⟩ a)
      else ⟨0, by omega⟩
    else
      let tail := bs.drop K
      let c : Cslib.BitString Sfall := fun pos => tail.getD pos.val false
      fallbackM.rank a c
  have hcorrect : ∀ (r : R) (x : IncSeq u n) (i : Fin n), rankFn r (x i) (encodeFn r x) = i := by
    intro r x i
    dsimp only [encodeFn]
    split_ifs with h
    · let Pex : ∃ j : ℕ, ∃ hj : j < K, isGood (r ⟨j, hj⟩) x :=
        let ⟨j, hj⟩ := h; ⟨j.val, j.isLt, hj⟩
      let jVal := Nat.find Pex
      have hspec := Nat.find_spec Pex
      let hjLt : jVal < K := hspec.1
      have hgood : isGood (r ⟨jVal, hjLt⟩) x := hspec.2
      let idx := (hFsmall (fun t => r ⟨jVal, hjLt⟩ (x t))).choose
      have hidx_spec := (hFsmall (fun t => r ⟨jVal, hjLt⟩ (x t))).choose_spec
      dsimp only [rankFn]
      rw [countLeadingFalse_replicate_true, dite_eq_left hjLt, dropUnary_append,
        bitsToNat_natToBits (lt_of_lt_of_le idx.isLt (Nat.le_pow_clog (by norm_num) Nsmall)),
        dite_eq_left idx.isLt]
      have hmem : r ⟨jVal, hjLt⟩ (x i) ∈ keys' (fun t => r ⟨jVal, hjLt⟩ (x t)) :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hval := hidx_spec (r ⟨jVal, hjLt⟩ (x i)) hmem
      have hex : ∃ t : Fin n, r ⟨jVal, hjLt⟩ (x t) = r ⟨jVal, hjLt⟩ (x i) := ⟨i, rfl⟩
      have huniq : hex.choose = i := hgood hex.choose_spec
      simpa only [val', hex, ↓reduceDIte, huniq] using hval
    · let c := (fallbackM.correct x).choose
      have hc := (fallbackM.correct x).choose_spec
      dsimp only [rankFn]
      have hgeK :
          ¬ countLeadingFalse (List.replicate K false ++ (List.finRange Sfall).map c) < K := by
        have hge :
            K ≤ countLeadingFalse (List.replicate K false ++ (List.finRange Sfall).map c) := by
          clear h
          induction K with
          | zero => exact Nat.zero_le _
          | succ m ih =>
            simpa [List.replicate_succ, countLeadingFalse] using Nat.succ_le_succ ih
        omega
      rw [dite_eq_right hgeK]
      have hdrop : (List.replicate K false ++ (List.finRange Sfall).map c).drop K =
          (List.finRange Sfall).map c := List.drop_left' (by simp)
      have hc_eq : (fun pos : Fin Sfall =>
          ((List.replicate K false ++ (List.finRange Sfall).map c).drop K).getD pos.val false) =
          c := by
        rw [hdrop]
        funext pos
        have hlen : pos.val < ((List.finRange Sfall).map c).length := by simp
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
        simp
      rw [hc_eq]
      exact hc i
  let M : RandomizedMMPHF u n R := ⟨encodeFn, rankFn, hcorrect⟩
  refine ⟨R, inferInstance, μ, M, ?_⟩
  -- Step 3: Expected bit-length bound for EVERY fixed `x : IncSeq u n`.
  rw [maxExpectedSpace_le_iff]
  intro x
  -- Probability a single random `h : Fin u → Fin U'` fails `isGood h x` is `≤ 1 / 2`.
  have hsingle_fail :
      ((Finset.univ.filter fun h : Fin u → Fin U' => ¬ isGood h x).card : ℝ) ≤
        (1 / 2 : ℝ) * (Fintype.card (Fin u → Fin U') : ℝ) := by
    -- Union bound over unordered pairs `a < b` in `Fin n`: each collides with prob `1 / U'`.
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
    have hsub : (Finset.univ.filter fun h : Fin u → Fin U' => ¬ isGood h x) ⊆
        pairs.biUnion fun p =>
          Finset.univ.filter fun h : Fin u → Fin U' => h (x p.1) = h (x p.2) := by
      intro h hh
      have hnot := (Finset.mem_filter.mp hh).2
      unfold isGood Function.Injective at hnot
      push Not at hnot
      obtain ⟨a, b, hab, hne⟩ := hnot
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩
    have hpair_card : ∀ p ∈ pairs,
        (Finset.univ.filter fun h : Fin u → Fin U' => h (x p.1) = h (x p.2)).card * U' =
          Fintype.card (Fin u → Fin U') := by
      intro p hp
      have hne : x p.1 ≠ x p.2 := fun heq => ne_of_lt (Finset.mem_filter.mp hp).2 (x.injective heq)
      have hcard_eq : (Finset.univ.filter fun h : Fin u → Fin U' => h (x p.1) = h (x p.2)).card =
          U' ^ (u - 1) := by
        let e : ({y : Fin u // y ≠ x p.1} → Fin U') ≃
            {h : Fin u → Fin U' // h (x p.1) = h (x p.2)} :=
          { toFun := fun g =>
              ⟨fun y => if hy : y = x p.1 then g ⟨x p.2, hne.symm⟩ else g ⟨y, hy⟩,
                by simp [hne.symm]⟩
            invFun := fun h y => h.1 y.val
            left_inv := fun g => by funext y; simp [y.property]
            right_inv := fun h => by
              apply Subtype.ext; funext y
              by_cases hy : y = x p.1
              · subst hy; simp [h.2]
              · simp [hy] }
        rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
        congr 1
        rw [Fintype.card_subtype]
        have hflt : (Finset.univ.filter fun y : Fin u => y ≠ x p.1) = Finset.univ \ {x p.1} := by
          ext y; simp
        rw [hflt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_singleton]
      rw [hcard_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ u)]
    have hpairs_le : pairs.card ≤ n ^ 2 := by
      calc
        pairs.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
        _ = n ^ 2 := by simp [sq]
    have hnat : (Finset.univ.filter fun h : Fin u → Fin U' => ¬ isGood h x).card * U' ≤
        n ^ 2 * Fintype.card (Fin u → Fin U') := by
      calc
        (Finset.univ.filter fun h : Fin u → Fin U' => ¬ isGood h x).card * U'
          ≤ (pairs.biUnion fun p =>
              Finset.univ.filter fun h : Fin u → Fin U' => h (x p.1) = h (x p.2)).card * U' :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ (∑ p ∈ pairs,
              (Finset.univ.filter fun h : Fin u → Fin U' => h (x p.1) = h (x p.2)).card) * U' :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ p ∈ pairs,
              ((Finset.univ.filter fun h : Fin u → Fin U' => h (x p.1) = h (x p.2)).card * U') :=
            Finset.sum_mul _ _ _
        _ = ∑ _p ∈ pairs, Fintype.card (Fin u → Fin U') :=
            Finset.sum_congr rfl hpair_card
        _ = pairs.card * Fintype.card (Fin u → Fin U') := by simp
        _ ≤ n ^ 2 * Fintype.card (Fin u → Fin U') := Nat.mul_le_mul_right _ hpairs_le
    have hU'_eq : (U' : ℝ) = 2 * ((n ^ 2 : ℕ) : ℝ) := by dsimp only [U']; push_cast; ring
    have hR : ((Finset.univ.filter fun h : Fin u → Fin U' => ¬ isGood h x).card : ℝ) * (U' : ℝ) ≤
        ((n ^ 2 : ℕ) : ℝ) * (Fintype.card (Fin u → Fin U') : ℝ) := by exact_mod_cast hnat
    have hn2_pos : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by positivity
    rw [hU'_eq] at hR
    nlinarith
  -- Tail probability: for `t ≤ K`, the fraction of `r : R` failing the first `t` hashes
  -- is at most `(1/2)^t`.
  have htail : ∀ t ≤ K,
      ((Finset.univ.filter fun r : R => ∀ j : Fin K, j.val < t → ¬ isGood (r j) x).card : ℝ) /
          (Fintype.card R : ℝ) ≤
        ((1 / 2 : ℝ)) ^ t := by
    intro t ht
    let badSingle := Finset.univ.filter fun h : Fin u → Fin U' => ¬ isGood h x
    let Hset : Fin K → Finset (Fin u → Fin U') := fun j =>
      if j.val < t then badSingle else Finset.univ
    have heq : (Finset.univ.filter fun r : R => ∀ j : Fin K, j.val < t → ¬ isGood (r j) x) =
        Fintype.piFinset Hset := by
      ext r
      rw [Fintype.mem_piFinset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Hset, badSingle]
      constructor
      · intro h j; split_ifs with hj
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j hj⟩
        · exact Finset.mem_univ _
      · intro h j hj
        have hmem := h j
        simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
    rw [heq, Fintype.card_piFinset]
    have hcardR : Fintype.card R = ∏ _j : Fin K, Fintype.card (Fin u → Fin U') := by
      simp [R, Fintype.card_pi]
    rw [hcardR]
    push_cast
    rw [← Finset.prod_div_distrib]
    have : Nonempty (Fin u → Fin U') := ⟨fun _ => ⟨0, hU'_pos⟩⟩
    have hprod_le :
        ∏ j : Fin K, (((Hset j).card : ℝ) / (Fintype.card (Fin u → Fin U') : ℝ)) ≤
          ∏ j : Fin K, (if j.val < t then (1 / 2 : ℝ) else 1) := by
      gcongr with j _
      dsimp only [Hset]
      split_ifs
      · rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
        exact hsingle_fail
      · rw [Finset.card_univ, div_self (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos))]
    refine le_trans hprod_le ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard_lt : (Finset.univ.filter fun j : Fin K => j.val < t).card = t := by
      have hbij : (Finset.univ.filter fun j : Fin K => j.val < t).card =
          (Finset.univ : Finset (Fin t)).card := by
        refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
        · intro k _
          exact ⟨⟨k.val, lt_of_lt_of_le k.isLt ht⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
      simpa using hbij
    rw [hcard_lt]
  -- Pointwise length bound on `encodeFn r x`:
  -- `length ≤ Ssmall + 1 + (∑_{t=1}^{K-1} 1_{fail < t}) + (K + Sfall) * 1_{fail < K}`.
  have hlen_le : ∀ r : R,
      ((M.encode r x).length : ℝ) ≤
        (Ssmall : ℝ) + 1 +
          (∑ t ∈ Finset.Ico 1 K,
            if ∀ j : Fin K, j.val < t → ¬ isGood (r j) x then (1 : ℝ) else 0) +
          (if ∀ j : Fin K, j.val < K → ¬ isGood (r j) x then ((K + Sfall : ℕ) : ℝ) else 0) := by
    intro r
    dsimp only [M, encodeFn]
    by_cases h : ∃ j : Fin K, isGood (r j) x
    · simp only [h, ↓reduceDIte]
      let Pex : ∃ j : ℕ, ∃ hj : j < K, isGood (r ⟨j, hj⟩) x :=
        let ⟨j, hj⟩ := h; ⟨j.val, j.isLt, hj⟩
      let jVal := Nat.find Pex
      have hjLt : jVal < K := (Nat.find_spec Pex).1
      have hlen : (List.replicate jVal false ++ true :: natToBits Ssmall
          (hFsmall (fun i => r ⟨jVal, hjLt⟩ (x i))).choose.val).length = jVal + 1 + Ssmall := by
        simp [natToBits_length]; omega
      rw [hlen]
      have hmin : ∀ t ∈ Finset.Ico 1 (jVal + 1), ∀ j : Fin K, j.val < t → ¬ isGood (r j) x := by
        intro t ht j hj hgood
        have hlt_jVal : j.val < jVal := by
          have := (Finset.mem_Ico.mp ht).2; omega
        exact Nat.find_min Pex hlt_jVal ⟨j.isLt, hgood⟩
      have hsum_ge : (jVal : ℝ) ≤
          ∑ t ∈ Finset.Ico 1 K,
            if ∀ j : Fin K, j.val < t → ¬ isGood (r j) x then (1 : ℝ) else 0 := by
        have hsub : Finset.Ico 1 (jVal + 1) ⊆ Finset.Ico 1 K := by
          intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
        calc
          (jVal : ℝ) = ((Finset.Ico 1 (jVal + 1)).card : ℝ) := by simp
          _ = ∑ _t ∈ Finset.Ico 1 (jVal + 1), (1 : ℝ) := by simp
          _ ≤ ∑ t ∈ Finset.Ico 1 (jVal + 1),
                if ∀ j : Fin K, j.val < t → ¬ isGood (r j) x then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun t ht => ?_
              have hmt := hmin t ht
              split_ifs
              exact le_rfl
          _ ≤ ∑ t ∈ Finset.Ico 1 K,
                if ∀ j : Fin K, j.val < t → ¬ isGood (r j) x then (1 : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity
      have hlast_nn : 0 ≤ (if ∀ j : Fin K, j.val < K → ¬ isGood (r j) x
          then ((K + Sfall : ℕ) : ℝ) else 0) := by split_ifs <;> positivity
      push_cast at hlast_nn ⊢
      linarith
    · simp only [h, ↓reduceDIte]
      have hall_fail : ∀ j : Fin K, j.val < K → ¬ isGood (r j) x := fun j _ hg => h ⟨j, hg⟩
      have hlen : (List.replicate K false ++
          (List.finRange Sfall).map (fallbackM.correct x).choose).length = K + Sfall := by
        simp
      rw [hlen]
      have hlast_eq : (if ∀ j : Fin K, j.val < K → ¬ isGood (r j) x
          then ((K + Sfall : ℕ) : ℝ) else 0) = ((K + Sfall : ℕ) : ℝ) := by
        split_ifs
        rfl
      rw [hlast_eq]
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico 1 K,
          (if ∀ j : Fin K, j.val < t → ¬ isGood (r j) x then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hSsmall_nn : (0 : ℝ) ≤ (Ssmall : ℝ) := Nat.cast_nonneg _
      push_cast
      linarith
  -- Compute real expectation and lift back to `ENNReal.ofReal`.
  have hsum_real :
      ∑ r : R, (μ r).toReal * ((M.encode r x).length : ℝ) ≤
        2 * (n : ℝ) * max 1 (Real.logb 2 (n : ℝ)) + 16 := by
    have hμ_val : ∀ r : R, (μ r).toReal = 1 / (Fintype.card R : ℝ) := fun r => by
      simp only [μ, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div]
    have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have havg :
        ∑ r : R, (μ r).toReal * ((M.encode r x).length : ℝ) ≤
          (Ssmall : ℝ) + 1 +
            (∑ t ∈ Finset.Ico 1 K, ((1 / 2 : ℝ)) ^ t) +
            ((K + Sfall : ℕ) : ℝ) * ((1 / 2 : ℝ)) ^ K := by
      have h1 :
          ∑ r : R, (μ r).toReal * ((M.encode r x).length : ℝ) ≤
            ∑ r : R, (1 / (Fintype.card R : ℝ)) *
              ((Ssmall : ℝ) + 1 +
                (∑ t ∈ Finset.Ico 1 K,
                  if ∀ j : Fin K, j.val < t → ¬ isGood (r j) x then (1 : ℝ) else 0) +
                (if ∀ j : Fin K, j.val < K → ¬ isGood (r j) x
                  then ((K + Sfall : ℕ) : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [hμ_val r]
        exact mul_le_mul_of_nonneg_left (hlen_le r) (by positivity)
      refine le_trans h1 ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hconst : (1 / (Fintype.card R : ℝ)) *
          (∑ _r : R, ((Ssmall : ℝ) + 1)) = (Ssmall : ℝ) + 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel (ne_of_gt hR_pos), one_mul]
      have hmid : (1 / (Fintype.card R : ℝ)) *
          (∑ r : R, ∑ t ∈ Finset.Ico 1 K,
            if ∀ j : Fin K, j.val < t → ¬ isGood (r j) x then (1 : ℝ) else 0) ≤
          ∑ t ∈ Finset.Ico 1 K, ((1 / 2 : ℝ)) ^ t := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        rw [Finset.sum_boole, one_div_mul_eq_div]
        exact htail t (le_of_lt (Finset.mem_Ico.mp ht).2)
      have hlast : (1 / (Fintype.card R : ℝ)) *
          (∑ r : R, if ∀ j : Fin K, j.val < K → ¬ isGood (r j) x
            then ((K + Sfall : ℕ) : ℝ) else 0) ≤
          ((K + Sfall : ℕ) : ℝ) * ((1 / 2 : ℝ)) ^ K := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          one_div_mul_eq_div, mul_div_right_comm]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (htail K le_rfl) (Nat.cast_nonneg _)
      rw [mul_add, mul_add]
      linarith
    -- Geometric sum `∑_{t=1}^{K-1} (1/2)^t ≤ 1`.
    have hgeom : ∑ t ∈ Finset.Ico 1 K, ((1 / 2 : ℝ)) ^ t ≤ 1 := by
      have hsum : ∀ m : ℕ, ∑ t ∈ Finset.range m, ((1 / 2 : ℝ)) ^ t = 2 - 2 * ((1 / 2 : ℝ)) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      have hsub : Finset.Ico 1 K ⊆ (Finset.range K).erase 0 := by
        intro t ht
        simp only [Finset.mem_Ico] at ht
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr ht.2⟩
      have hle : ∑ t ∈ Finset.Ico 1 K, ((1 / 2 : ℝ)) ^ t ≤
          ∑ t ∈ (Finset.range K).erase 0, ((1 / 2 : ℝ)) ^ t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have herase : ∑ t ∈ (Finset.range K).erase 0, ((1 / 2 : ℝ)) ^ t =
          (∑ t ∈ Finset.range K, ((1 / 2 : ℝ)) ^ t) - 1 := by
        have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by dsimp only [K]; omega)
        rw [← Finset.add_sum_erase _ _ h0, pow_zero]
        ring
      rw [herase, hsum K] at hle
      have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ)) ^ K := by positivity
      linarith
    -- Fallback tail `(K + Sfall) * (1/2)^K ≤ 2`.
    have hfall : ((K + Sfall : ℕ) : ℝ) * ((1 / 2 : ℝ)) ^ K ≤ 2 := by
      have h2K : K + Sfall ≤ 2 * 2 ^ K := by
        have hK_le : K ≤ 2 ^ K := le_of_lt Nat.lt_two_pow_self
        have hS_le : Sfall ≤ 2 ^ K := by
          have h1 : Sfall + 1 ≤ 2 ^ Nat.clog 2 (Sfall + 1) := Nat.le_pow_clog (by norm_num) _
          have h2 : 2 ^ Nat.clog 2 (Sfall + 1) ≤ 2 ^ K :=
            Nat.pow_le_pow_right (by norm_num) (by dsimp only [K]; omega)
          omega
        omega
      have h2KR : ((K + Sfall : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ K := by exact_mod_cast h2K
      have hinv : ((1 / 2 : ℝ)) ^ K = ((2 : ℝ) ^ K)⁻¹ := by rw [one_div, inv_pow]
      rw [hinv]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      rw [mul_inv_le_iff₀ hpos]
      linarith
    linarith
  have htsum_eq : ∑' r : R, μ r * ((M.encode r x).length : ENNReal) =
      ENNReal.ofReal (∑ r : R, (μ r).toReal * ((M.encode r x).length : ℝ)) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top μ r),
      ENNReal.ofReal_natCast]
  rw [htsum_eq]
  exact ENNReal.ofReal_le_ofReal hsum_real

end Papers.arxiv_2403_07760
