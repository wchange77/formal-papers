module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zachary Robertson, "Mutual Evaluation and Supervision without Peers", arXiv:2609.20789 (v1),
https://arxiv.org/abs/2609.20789v1. Original paper copyright (c) 2026 Zachary Robertson, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2609_20789.Defs
public import Papers.arxiv_2609_20789.MutualInfo
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Data.Fintype.Quotient

/-!
# XOR Motivating Example and Finite Annotation Representation for Binary Critics

This module formalizes the Section 1 binary XOR motivating example comparing task and replica
information (`Section 1`) and the Section 3 finite annotation representation theorem for valid
binary critics from Zachary Robertson,
*Mutual Evaluation and Supervision without Peers* (`arXiv:2609.20789v1`).

## Main declarations

* `Papers.arxiv_2609_20789.bernoulliPMF`, `Papers.arxiv_2609_20789.xorChannel`,
  `Papers.arxiv_2609_20789.xorTaskLaw`, `Papers.arxiv_2609_20789.xorReplicaLaw`,
  `Papers.arxiv_2609_20789.shannonMutualInfo_xorTaskLaw`,
  `Papers.arxiv_2609_20789.shannonMutualInfo_xorReplicaLaw`,
  `Papers.arxiv_2609_20789.shannonMutualInfo_xorReplicaLaw_lt_xorTaskLaw`: Section 1 XOR
  motivating example showing $I(Y; Y') = \log 2 - h(2\varepsilon(1 - \varepsilon)) < \log 2 -
  h(\varepsilon) = I(X; Y)$ for $0 < \varepsilon < 1/2$.
* `Papers.arxiv_2609_20789.isEquivCritic_annotationCritic`,
  `Papers.arxiv_2609_20789.isEquivCritic_literalCritic`,
  `Papers.arxiv_2609_20789.exists_fin_annotation_of_isEquivCritic`,
  `Papers.arxiv_2609_20789.isEquivCritic_iff_exists_annotation`: binary critic validity and the
  finite annotation representation theorem (`\label{thm:annotations}`, including the sharp bound
  $|B| \le |R|$).
* `Papers.arxiv_2609_20789.exists_isEquivCritic_nontrivial`,
  `Papers.arxiv_2609_20789.exists_not_isEquivCritic`: non-triviality and non-tautology
  witnesses for `IsEquivCritic`.

## Source correspondence

* Section 1 (`\label{sec:introduction}`, `sections/introduction.tex` lines 47–75):
  `bernoulliPMF`, `xorChannel`, `xorTaskLaw`, `xorReplicaLaw`,
  `shannonMutualInfo_xorTaskLaw`, `shannonMutualInfo_xorReplicaLaw`,
  `shannonMutualInfo_xorReplicaLaw_lt_xorTaskLaw`.
* Section 3 (`\label{sec:annotations}`, `sections/annotations.tex`
  lines 24–51): `isEquivCritic_annotationCritic`, `isEquivCritic_literalCritic`,
  `exists_fin_annotation_of_isEquivCritic`, `isEquivCritic_iff_exists_annotation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_20789

open scoped BigOperators ENNReal
open Real

section XorMotivatingExample

/-- Bernoulli probability mass function on `Bool` assigning probability `ε` to `true` and
`1 - ε` to `false`. -/
noncomputable def bernoulliPMF (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal ε else ENNReal.ofReal (1 - ε)) (by
    simp [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)])

/-- Probability of `true` under `bernoulliPMF ε h0 h1`. -/
@[simp, grind =]
theorem bernoulliPMF_apply_true (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    bernoulliPMF ε h0 h1 true = ENNReal.ofReal ε :=
  rfl

/-- Probability of `false` under `bernoulliPMF ε h0 h1`. -/
@[simp, grind =]
theorem bernoulliPMF_apply_false (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    bernoulliPMF ε h0 h1 false = ENNReal.ofReal (1 - ε) :=
  rfl

/-- Binary symmetric XOR channel `Y = xor X N` with `N ~ Bernoulli(ε)`. -/
noncomputable def xorChannel (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x : Bool) : PMF Bool :=
  (bernoulliPMF ε h0 h1).map (fun n ↦ xor x n)

/-- Joint law of `(X, Y)` for a fair task bit `X` and `Y = xor X N`, `N ~ Bernoulli(ε)`. -/
noncomputable def xorTaskLaw (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : PMF (Bool × Bool) :=
  jointTaskReturn (PMF.uniformFintype Bool) (xorChannel ε h0 h1)

/-- Joint law of `(Y, Y')` for independent replicas `Y = xor X N`, `Y' = xor X N'`. -/
noncomputable def xorReplicaLaw (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : PMF (Bool × Bool) :=
  jointPeerReturns (PMF.uniformFintype Bool) (xorChannel ε h0 h1) (xorChannel ε h0 h1)

private lemma xorChannel_apply_toReal (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x y : Bool) :
    (xorChannel ε h0 h1 x y).toReal = if x = y then 1 - ε else ε := by
  rw [xorChannel, PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
    Fintype.sum_bool]
  cases x <;> cases y <;> simp [h0, sub_nonneg.mpr h1]

private lemma shannonMutualInfo_binary_symmetric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (p : PMF (Bool × Bool))
    (hp : ∀ a b : Bool, (p (a, b)).toReal = (1 / 2 : ℝ) * if a = b then 1 - q else q) :
    shannonMutualInfo p = Real.log 2 - Real.binEntropy q := by
  rw [shannonMutualInfo_def]
  have hfst : ∀ a : Bool, (p.map Prod.fst a).toReal = 1 / 2 := by
    intro a
    rw [fst_toReal_eq_sum, Fintype.sum_bool, hp a true, hp a false]
    cases a <;> simp <;> ring
  have hsnd : ∀ b : Bool, (p.map Prod.snd b).toReal = 1 / 2 := by
    intro b
    rw [snd_toReal_eq_sum, Fintype.sum_bool, hp true b, hp false b]
    cases b <;> simp <;> ring
  simp_rw [hfst, hsnd, Fintype.sum_bool, hp]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hterm : ∀ t : ℝ, 0 ≤ t →
      ((1 / 2 : ℝ) * t) * Real.log (((1 / 2 : ℝ) * t) / ((1 / 2 : ℝ) * (1 / 2 : ℝ))) =
        (1 / 2 : ℝ) * (t * Real.log 2 - Real.negMulLog t) := by
    intro t ht
    by_cases ht0 : t = 0
    · simp [ht0]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hdiv : ((1 / 2 : ℝ) * t) / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 2 * t := by ring
      rw [hdiv, Real.log_mul (by norm_num) htpos.ne', Real.negMulLog]
      ring
  simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false]
  rw [hterm (1 - q) (sub_nonneg.mpr hq1), hterm q hq0]
  ring

/-- True task mutual information in the XOR motivating example (`Section 1`):
$I(X; Y) = \log 2 - h(\varepsilon)$. -/
theorem shannonMutualInfo_xorTaskLaw (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    shannonMutualInfo (xorTaskLaw ε h0 h1) = Real.log 2 - Real.binEntropy ε := by
  refine shannonMutualInfo_binary_symmetric h0 h1 (xorTaskLaw ε h0 h1) fun x y ↦ ?_
  rw [xorTaskLaw, jointTaskReturn_def, PMF.bind_apply,
    tsum_fintype (L := SummationFilter.unconditional _), Fintype.sum_bool]
  have hmap : ∀ a : Bool,
      ((xorChannel ε h0 h1 a).map (fun b ↦ (a, b)) (x, y)).toReal =
        if a = x then (xorChannel ε h0 h1 x y).toReal else 0 := by
    intro a
    split_ifs with hax
    · subst hax
      rw [PMF.map_apply, tsum_eq_single y]
      · simp
      · intro b hb; simp [hb.symm]
    · simp [PMF.map_apply, Ne.symm hax]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ((PMF.uniformFintype Bool).apply_ne_top _)
      ((xorChannel ε h0 h1 true).map _ |>.apply_ne_top _))
      (ENNReal.mul_ne_top ((PMF.uniformFintype Bool).apply_ne_top _)
      ((xorChannel ε h0 h1 false).map _ |>.apply_ne_top _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, hmap true, hmap false,
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_bool,
    xorChannel_apply_toReal]
  cases x <;> norm_num

/-- Replica-replica mutual information in the XOR motivating example (`Section 1`):
$I(Y; Y') = \log 2 - h(2\varepsilon(1 - \varepsilon))$. -/
theorem shannonMutualInfo_xorReplicaLaw (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    shannonMutualInfo (xorReplicaLaw ε h0 h1) =
      Real.log 2 - Real.binEntropy (2 * ε * (1 - ε)) := by
  have h20 : 0 ≤ 2 * ε * (1 - ε) := by nlinarith
  have h21 : 2 * ε * (1 - ε) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * ε)]
  refine shannonMutualInfo_binary_symmetric h20 h21 (xorReplicaLaw ε h0 h1) fun y y' ↦ ?_
  rw [xorReplicaLaw, jointPeerReturns_def, PMF.bind_apply,
    tsum_fintype (L := SummationFilter.unconditional _), Fintype.sum_bool]
  have hpair : ∀ x : Bool,
      ((PMF.bind (xorChannel ε h0 h1 x) fun a ↦
          (xorChannel ε h0 h1 x).map fun b ↦ (a, b)) (y, y')).toReal =
        (xorChannel ε h0 h1 x y).toReal * (xorChannel ε h0 h1 x y').toReal := by
    intro x
    rw [PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _), Fintype.sum_bool]
    have h1' : ∀ a : Bool,
        ((xorChannel ε h0 h1 x).map (fun b ↦ (a, b)) (y, y')).toReal =
          if a = y then (xorChannel ε h0 h1 x y').toReal else 0 := by
      intro a
      split_ifs with hay
      · subst hay
        rw [PMF.map_apply, tsum_eq_single y']
        · simp
        · intro b hb; simp [hb.symm]
      · simp [PMF.map_apply, Ne.symm hay]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ((xorChannel ε h0 h1 x).apply_ne_top _)
        ((xorChannel ε h0 h1 x).map _ |>.apply_ne_top _))
        (ENNReal.mul_ne_top ((xorChannel ε h0 h1 x).apply_ne_top _)
        ((xorChannel ε h0 h1 x).map _ |>.apply_ne_top _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, h1' true, h1' false]
    cases y <;> simp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ((PMF.uniformFintype Bool).apply_ne_top _)
      (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top ((PMF.uniformFintype Bool).apply_ne_top _)
      (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, hpair true, hpair false,
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_bool,
    xorChannel_apply_toReal, xorChannel_apply_toReal, xorChannel_apply_toReal,
    xorChannel_apply_toReal]
  cases y <;> cases y' <;> norm_num <;> ring

private lemma binEntropy_strictMonoOn_half :
    StrictMonoOn Real.binEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  have hcont : ContinuousOn Real.binEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hfn : Real.binEntropy =
        fun x : ℝ ↦ Real.negMulLog x + Real.negMulLog (1 - x) :=
      funext Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub
    rw [hfn]
    exact (Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id'))).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hcont ?_
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : x ≠ 1 := by linarith
  have hderiv : deriv Real.binEntropy x = Real.log ((1 - x) / x) := by
    rw [(Real.hasDerivAt_binEntropy hx0 hx1).deriv]
    rw [Real.log_div (by linarith) hx0]
  rw [hderiv]
  refine Real.log_pos ?_
  rw [one_lt_div hx.1]
  linarith

/-- For `0 < ε < 1/2`, replica-replica mutual information is strictly smaller than true task
mutual information: $I(Y; Y') < I(X; Y)$. -/
theorem shannonMutualInfo_xorReplicaLaw_lt_xorTaskLaw {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    shannonMutualInfo (xorReplicaLaw ε h0.le (by linarith)) <
      shannonMutualInfo (xorTaskLaw ε h0.le (by linarith)) := by
  rw [shannonMutualInfo_xorReplicaLaw, shannonMutualInfo_xorTaskLaw]
  have hlt : ε < 2 * ε * (1 - ε) := by nlinarith
  have hle : 2 * ε * (1 - ε) ≤ 1 / 2 := by nlinarith [sq_nonneg (1 - 2 * ε)]
  have hbin : Real.binEntropy ε < Real.binEntropy (2 * ε * (1 - ε)) :=
    binEntropy_strictMonoOn_half ⟨h0.le, h1.le⟩ ⟨by linarith, hle⟩ hlt
  linarith

end XorMotivatingExample

section BinaryCriticAnnotations

variable {R B : Type*}

/-- Every annotation-induced critic is a valid equivalence critic. -/
theorem isEquivCritic_annotationCritic [DecidableEq B] (g : R → B) :
    IsEquivCritic (annotationCritic g) := by
  refine ⟨fun y ↦ ?_, fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩ <;> simp_all

/-- The literal-agreement critic is a valid equivalence critic. -/
theorem isEquivCritic_literalCritic (R : Type*) [DecidableEq R] :
    IsEquivCritic (literalCritic R) :=
  isEquivCritic_annotationCritic id

/-- Finite annotation representation (`\label{thm:annotations}`, sharp cardinality bound): every
valid binary critic on a finite return alphabet `R` is induced by a deterministic map
`g : R → Fin n` with `n ≤ |R|`. -/
theorem exists_fin_annotation_of_isEquivCritic [Fintype R] {c : R × R → Bool}
    (hc : IsEquivCritic c) :
    ∃ (n : ℕ) (g : R → Fin n), n ≤ Fintype.card R ∧ c = annotationCritic g := by
  classical
  let s : Setoid R := ⟨fun y y' ↦ c (y, y') = true, hc⟩
  let Q := Quotient s
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  refine ⟨Fintype.card Q, fun y ↦ e (Quotient.mk s y), Fintype.card_quotient_le s, ?_⟩
  ext ⟨y, y'⟩
  by_cases h : c (y, y') = true
  · have hq : e ⟦y⟧ = e ⟦y'⟧ := e.apply_eq_iff_eq.mpr (Quotient.sound h)
    simp [annotationCritic_apply, h, hq]
  · have hne : e ⟦y⟧ ≠ e ⟦y'⟧ := fun heq ↦ h (Quotient.exact (e.injective heq))
    have hf : c (y, y') = false := Bool.eq_false_iff.mpr h
    simp [annotationCritic_apply, hf, hne]

/-- Finite annotation representation: a binary critic on a finite
return alphabet `R` is valid if and only if there exist a finite annotation alphabet `B` and a
deterministic map `g : R → B` such that `c(y, y') = 1{g(y) = g(y')}`. -/
theorem isEquivCritic_iff_exists_annotation [Finite R] (c : R × R → Bool) :
    IsEquivCritic c ↔
      ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (g : R → B), c = annotationCritic g := by
  let _ := Fintype.ofFinite R
  constructor
  · intro hc
    obtain ⟨n, g, _, rfl⟩ := exists_fin_annotation_of_isEquivCritic hc
    exact ⟨Fin n, inferInstance, inferInstance, g, rfl⟩
  · rintro ⟨B, _, _, g, rfl⟩
    exact isEquivCritic_annotationCritic g

/-- Non-triviality witness for `IsEquivCritic`: on `Fin 3`, merging `{0, 1}` yields a valid
binary critic distinct from literal equality. -/
theorem exists_isEquivCritic_nontrivial :
    ∃ c : Fin 3 × Fin 3 → Bool, IsEquivCritic c ∧ c ≠ literalCritic (Fin 3) := by
  let g : Fin 3 → Bool := fun i ↦ decide (i.val < 2)
  refine ⟨annotationCritic g, isEquivCritic_annotationCritic g, fun h ↦ ?_⟩
  have h01 := congr_fun h (0, 1)
  simp [g] at h01

/-- Non-tautology witness for `IsEquivCritic`: on `Fin 3`, the adjacency relation `|y - y'| ≤ 1`
is reflexive and symmetric but fails transitivity (`0 ~ 1` and `1 ~ 2` without `0 ~ 2`). -/
theorem exists_not_isEquivCritic :
    ∃ c : Fin 3 × Fin 3 → Bool, ¬ IsEquivCritic c := by
  let c : Fin 3 × Fin 3 → Bool := fun p ↦ decide (Int.natAbs ((p.1 : ℤ) - p.2) ≤ 1)
  refine ⟨c, fun hc ↦ ?_⟩
  have h01 : c (0, 1) = true := by decide
  have h12 : c (1, 2) = true := by decide
  have h02 : c (0, 2) = true := hc.trans h01 h12
  revert h02
  decide

end BinaryCriticAnnotations

end Papers.arxiv_2609_20789
