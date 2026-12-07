module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Tyler Kann, Teodora Baluta,
   Matthieu R. Bloch, "Covert Multi-bit LLM Watermarking: An Information Theory and Coding
   Approach", arXiv:2605.16709 (v1), https://arxiv.org/abs/2605.16709. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16709.Model
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Topology.UnitInterval

import Mathlib.Data.Nat.Choose.Cast

/-!
# Binary Token Distribution Corollary and Capacity Comparison

Formalization of Corollary 5.2 (`Twocolumn.tex:248-268`) and its proof (`appendix.tex:150-185`):
the binary-pair state model, balanced-partition achievability with rate and key rate
`⌊V^2 / 4⌋ / C(V, 2) → 1/2`, the binary-Markov (`|U| = 2`, `S — X — U`) converse via
Jensen–Shannon midpoint divergence and coordinate-wise affine maximization, the exact
unconstrained Theorem 1 single-letter capacity `singleLetterCapacity = 1` for all `2 ≤ V`,
and explicit `V = 3` counterexamples documenting the two errata in `Twocolumn.tex:245` and
`appendix.tex:170-183`. All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_16709

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma two_mul_choose_two (V : ℕ) : 2 * V.choose 2 = V * (V - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd V with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring,
      Nat.mul_div_right _ (by decide)]
  · rw [show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by
        simp only [Nat.add_sub_cancel]; ring, Nat.mul_div_right _ (by decide)]

private lemma choose_two_pos_of_two_le {V : ℕ} (hV : 2 ≤ V) : 0 < V.choose 2 := by
  have h : 0 < 2 * V.choose 2 := by
    rw [two_mul_choose_two]; exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hV)
  omega

private lemma pmfEntropyBase_two_map_eq_rv {Ω α : Type*} [Fintype α]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF Ω) {f : Ω → α} (hf : Measurable f) :
    pmfEntropyBase 2 (p.map f) = shannonEntropyRVReal f p.toMeasure / Real.log 2 := by
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, ← shannonEntropyReal_toMeasure,
    ← PMF.toMeasure_map f p hf, shannonEntropyRVReal_def, Nat.cast_ofNat]

private lemma condEntropyRVReal_pmf_map {Ω X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF Ω) {f : Ω → X} {g : Ω → Y} (hf : Measurable f) (hg : Measurable g) :
    condEntropyRVReal f g p.toMeasure =
      ∑ y : Y, ∑ x : X, ((p.map fun ω ↦ (f ω, g ω)) (x, y)).toReal *
        Real.log (((p.map g) y).toReal / ((p.map fun ω ↦ (f ω, g ω)) (x, y)).toReal) := by
  rw [condEntropyRVReal_def, PMF.toMeasure_map _ _ (hf.prodMk hg), condEntropyReal_def]
  have hsnd : (p.map fun ω ↦ (f ω, g ω)).toMeasure.snd = (p.map g).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, PMF.map_comp]; rfl
  simp_rw [hsnd, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private lemma pmf_toMeasure_real_preimage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF Ω) {f : Ω → α} (hf : Measurable f) (a : α) :
    p.toMeasure.real (f ⁻¹' {a}) = ((p.map f) a).toReal := by
  rw [Measure.real, ← Measure.map_apply hf (measurableSet_singleton a), PMF.toMeasure_map f p hf,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

private lemma condMutualInfoRVReal_triple_eq_zero_iff {U X S : Type*} [Fintype U] [Fintype X]
    [Fintype S] [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S] (p : PMF (U × X × S)) :
    condMutualInfoRVReal (fun z : U × X × S ↦ z.1) (fun z ↦ z.2.2) (fun z ↦ z.2.1)
        p.toMeasure = 0 ↔
      ∀ u s x, (p (u, x, s)).toReal * ((p.map fun z ↦ z.2.1) x).toReal =
        ((p.map fun z ↦ (z.1, z.2.1)) (u, x)).toReal *
          ((p.map fun z ↦ (z.2.2, z.2.1)) (s, x)).toReal := by
  have hU : Measurable (fun z : U × X × S ↦ z.1) := measurable_fst
  have hS : Measurable (fun z : U × X × S ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hX : Measurable (fun z : U × X × S ↦ z.2.1) := measurable_fst.comp measurable_snd
  rw [condMutualInfoRVReal_eq_zero_iff hU.aemeasurable hS.aemeasurable hX.aemeasurable]
  refine forall₃_congr fun u s x ↦ ?_
  rw [show (fun z : U × X × S ↦ z.1) ⁻¹' {u} ∩ ((fun z ↦ z.2.2) ⁻¹' {s} ∩
        (fun z ↦ z.2.1) ⁻¹' {x}) = {(u, x, s)} by ext ⟨_, _, _⟩; simp [and_comm],
    show (fun z : U × X × S ↦ z.1) ⁻¹' {u} ∩ (fun z ↦ z.2.1) ⁻¹' {x} =
      (fun z ↦ (z.1, z.2.1)) ⁻¹' {(u, x)} by ext ⟨_, _, _⟩; simp,
    show (fun z : U × X × S ↦ z.2.2) ⁻¹' {s} ∩ (fun z ↦ z.2.1) ⁻¹' {x} =
      (fun z ↦ (z.2.2, z.2.1)) ⁻¹' {(s, x)} by ext ⟨_, _, _⟩; simp,
    Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    pmf_toMeasure_real_preimage p hX x, pmf_toMeasure_real_preimage p (hU.prodMk hX),
    pmf_toMeasure_real_preimage p (hS.prodMk hX)]

/-! ### 1. Binary-pair state model -/

section BinaryPairModel

/-- Unordered pairs `{i, j} ⊆ Fin V` represented as ordered pairs `p.1 < p.2`. -/
abbrev TokenPair (V : ℕ) : Type := {p : Fin V × Fin V // p.1 < p.2}

/-- When `2 ≤ V`, the type `TokenPair V` is nonempty. -/
theorem nonempty_tokenPair {V : ℕ} (hV : 2 ≤ V) : Nonempty (TokenPair V) :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩

/-- There are `V.choose 2` ordered pairs in `TokenPair V`. -/
theorem card_tokenPair (V : ℕ) : Fintype.card (TokenPair V) = V.choose 2 := by
  classical
  let sLt := Finset.univ.filter fun p : Fin V × Fin V ↦ p.1 < p.2
  let sGt := Finset.univ.filter fun p : Fin V × Fin V ↦ p.2 < p.1
  let sEq := Finset.univ.filter fun p : Fin V × Fin V ↦ p.1 = p.2
  have hGtCard : sGt.card = sLt.card := by
    rw [show sGt = sLt.image Prod.swap by ext ⟨a, b⟩; simp [sLt, sGt],
      Finset.card_image_of_injective _ Prod.swap_injective]
  have hEqCard : sEq.card = V := by
    rw [show sEq = Finset.univ.image (fun x : Fin V ↦ (x, x)) from by
        ext ⟨a, b⟩; simp [sEq, eq_comm],
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hd1 : Disjoint sLt sGt := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hd2 : Disjoint (sLt ∪ sGt) sEq := Finset.disjoint_left.2 fun ⟨a, b⟩ h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sLt, sGt, sEq]
      at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have huniv : sLt ∪ sGt ∪ sEq = (Finset.univ : Finset (Fin V × Fin V)) := by
    ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sLt,
      sGt, sEq, iff_true]
    rcases lt_trichotomy a b with h | rfl | h <;> [simp [h]; simp; simp [h]]
  have hsum : sLt.card + sGt.card + sEq.card = V * V := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, huniv,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hmul : 2 * V.choose 2 + V = V * V := by
    rw [two_mul_choose_two]; rcases V with _ | V <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
  have hCard : Fintype.card (TokenPair V) = sLt.card := Fintype.card_subtype _
  omega

/-- Uniform prior `P_S` over `TokenPair V` when `2 ≤ V`. -/
def pairStatePMF (V : ℕ) (hV : 2 ≤ V) : PMF (TokenPair V) :=
  let _ : Nonempty (TokenPair V) := nonempty_tokenPair hV; PMF.uniformFintype (TokenPair V)

/-- Definitional unfolding of `pairStatePMF`. -/
lemma pairStatePMF_def (V : ℕ) (hV : 2 ≤ V) :
    pairStatePMF V hV =
      let _ : Nonempty (TokenPair V) := nonempty_tokenPair hV
      PMF.uniformFintype (TokenPair V) := by rfl

/-- Pointwise evaluation of `pairStatePMF`. -/
@[simp, grind =]
theorem pairStatePMF_apply (V : ℕ) (hV : 2 ≤ V) (s : TokenPair V) :
    pairStatePMF V hV s = ((V.choose 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  let _ : Nonempty (TokenPair V) := nonempty_tokenPair hV
  rw [pairStatePMF_def, PMF.uniformFintype_apply, card_tokenPair]

/-- Real-valued pointwise evaluation of `pairStatePMF`. -/
theorem toReal_pairStatePMF_apply (V : ℕ) (hV : 2 ≤ V) (s : TokenPair V) :
    (pairStatePMF V hV s).toReal = (V.choose 2 : ℝ)⁻¹ := by
  rw [pairStatePMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Binary-pair token channel `P_{X | S = {i, j}}` putting mass `1/2` on `i` and `j`. -/
def pairTokenChannel (V : ℕ) : DiscreteChannel (TokenPair V) (Fin V) :=
  fun s ↦ (PMF.uniformFintype Bool).map fun b ↦ if b then s.1.2 else s.1.1

/-- Definitional unfolding of `pairTokenChannel`. -/
lemma pairTokenChannel_def (V : ℕ) :
    pairTokenChannel V =
      fun s ↦ (PMF.uniformFintype Bool).map fun b ↦ if b then s.1.2 else s.1.1 := by rfl

/-- Pointwise evaluation of `pairTokenChannel`. -/
@[simp, grind =]
theorem pairTokenChannel_apply (V : ℕ) (s : TokenPair V) (x : Fin V) :
    pairTokenChannel V s x = if x = s.1.1 ∨ x = s.1.2 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  have hne : s.1.1 ≠ s.1.2 := ne_of_lt s.2
  rw [pairTokenChannel_def, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  by_cases h1 : x = s.1.1
  · subst h1; simp [hne]
  · by_cases h2 : x = s.1.2
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Real-valued pointwise evaluation of `pairTokenChannel`. -/
theorem toReal_pairTokenChannel_apply (V : ℕ) (s : TokenPair V) (x : Fin V) :
    (pairTokenChannel V s x).toReal = if x = s.1.1 ∨ x = s.1.2 then (2 : ℝ)⁻¹ else 0 := by
  rw [pairTokenChannel_apply]; split_ifs <;> simp

private lemma pairTokenChannel_bind_apply {α : Type*} (V : ℕ) (s : TokenPair V)
    (f : Fin V → PMF α) (y : α) :
    ((pairTokenChannel V s).bind f) y = (2 : ℝ≥0∞)⁻¹ * (f s.1.1 y + f s.1.2 y) := by
  rw [pairTokenChannel_def, PMF.bind_map, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Function.comp_apply, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    Bool.false_eq_true, ↓reduceIte]
  rw [add_comm, mul_add]

private def pairWithEquiv (V : ℕ) (x : Fin V) :
    {s : TokenPair V // x = s.1.1 ∨ x = s.1.2} ≃ {y : Fin V // y ≠ x} where
  toFun s := if hx : x = s.1.1.1 then ⟨s.1.1.2, ne_of_gt (lt_of_eq_of_lt hx s.1.2)⟩
    else ⟨s.1.1.1, ne_of_lt (lt_of_lt_of_eq s.1.2 (s.2.resolve_left hx).symm)⟩
  invFun y := if hy : x < y.1 then ⟨⟨(x, y.1), hy⟩, Or.inl rfl⟩
    else ⟨⟨(y.1, x), lt_of_le_of_ne (not_lt.mp hy) y.2⟩, Or.inr rfl⟩
  left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, hs⟩ ↦ by
    dsimp only; by_cases hxa : x = a
    · subst hxa; simp [hab]
    · have hxb := hs.resolve_left hxa; subst hxb; simp [hxa, not_lt.mpr hab.le]
  right_inv := fun ⟨y, hy⟩ ↦ by dsimp only; by_cases hxy : x < y <;> simp [hxy, hy.symm]

private lemma card_tokenPair_containing (V : ℕ) (x : Fin V) :
    (Finset.univ.filter fun s : TokenPair V ↦ x = s.1.1 ∨ x = s.1.2).card = V - 1 := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (pairWithEquiv V x), Fintype.card_subtype,
    show Finset.univ.filter (fun y : Fin V ↦ y ≠ x) = Finset.univ.erase x from by
      ext y; simp [Finset.mem_erase],
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

private lemma sum_tokenPair_endpoints {V : ℕ} (g : Fin V → ℝ) :
    ∑ s : TokenPair V, (g s.1.1 + g s.1.2) = ((V - 1 : ℕ) : ℝ) * ∑ x : Fin V, g x := by
  classical
  have hterm (s : TokenPair V) :
      g s.1.1 + g s.1.2 = ∑ x : Fin V, if x = s.1.1 ∨ x = s.1.2 then g x else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      show Finset.univ.filter (fun x : Fin V ↦ x = s.1.1 ∨ x = s.1.2) =
        ({s.1.1, s.1.2} : Finset (Fin V)) by ext x; simp, Finset.sum_pair (ne_of_lt s.2)]
  simp_rw [hterm]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_tokenPair_containing, nsmul_eq_mul]

/-- Output marginal of `pairTokenChannel` under uniform `TokenPair V` is uniform on `Fin V`. -/
@[simp]
theorem channelOutputPMF_pairState_pairToken_apply (V : ℕ) (hV : 2 ≤ V) (x : Fin V) :
    channelOutputPMF (pairStatePMF V hV) (pairTokenChannel V) x = (V : ℝ≥0∞)⁻¹ := by
  classical
  rw [channelOutputPMF_apply_fintype]
  have hsum : ∑ s : TokenPair V, pairStatePMF V hV s * pairTokenChannel V s x =
      ((V.choose 2 : ℕ) : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ * ((V - 1 : ℕ) : ℝ≥0∞) := by
    simp_rw [pairStatePMF_apply, pairTokenChannel_apply, mul_ite, mul_zero, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, card_tokenPair_containing]
    ring
  have hV0 : (V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hVm10 : ((V - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : ((V.choose 2 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (choose_two_pos_of_two_le hV).ne'
  have hmul : ((V.choose 2 : ℕ) : ℝ≥0∞) * 2 = (V : ℝ≥0∞) * ((V - 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (mul_comm (V.choose 2) 2).trans (two_mul_choose_two V)
  rw [hsum, ← ENNReal.mul_inv (Or.inl hc0) (Or.inl (ENNReal.natCast_ne_top _)), hmul,
    ENNReal.mul_inv (Or.inl hV0) (Or.inl (ENNReal.natCast_ne_top V)), mul_assoc,
    ENNReal.inv_mul_cancel hVm10 (ENNReal.natCast_ne_top _), mul_one]

/-- Output marginal of `pairTokenChannel` under `pairStatePMF V hV` equals `PMF.uniformFintype`. -/
theorem channelOutputPMF_pairState_pairToken (V : ℕ) (hV : 2 ≤ V) :
    let _ : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
    channelOutputPMF (pairStatePMF V hV) (pairTokenChannel V) = PMF.uniformFintype (Fin V) := by
  let _ : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  ext x; rw [channelOutputPMF_pairState_pairToken_apply, PMF.uniformFintype_apply, Fintype.card_fin]

/-- Conditional entropy `H(X | S)` of `pairTokenChannel V` under `pairStatePMF V hV` is `log 2`. -/
theorem condEntropyRVReal_pairTokenChannel (V : ℕ) (hV : 2 ≤ V) :
    condEntropyRVReal Prod.snd Prod.fst
      (channelJointPMF (pairStatePMF V hV) (pairTokenChannel V)).toMeasure = Real.log 2 := by
  classical
  set p := channelJointPMF (pairStatePMF V hV) (pairTokenChannel V)
  have hswap : p.map (fun z : TokenPair V × Fin V ↦ (z.2, z.1)) = p.map Prod.swap := rfl
  rw [condEntropyRVReal_pmf_map _ (f := Prod.snd) (g := Prod.fst) measurable_snd measurable_fst,
    hswap]
  have hsing (x : Fin V) (s : TokenPair V) : (p.map Prod.swap (x, s)).toReal =
      if x = s.1.1 ∨ x = s.1.2 then (V.choose 2 : ℝ)⁻¹ * 2⁻¹ else 0 := by
    rw [PMF.map_apply, tsum_eq_single (s, x)]
    · simp only [p, Prod.swap_prod_mk, ↓reduceIte, channelJointPMF_apply, ENNReal.toReal_mul,
        toReal_pairStatePMF_apply, toReal_pairTokenChannel_apply]; split_ifs <;> ring
    · rintro ⟨s', x'⟩ hne; simp [show (x, s) ≠ (x', s') from fun h ↦ hne (by cases h; rfl)]
  have hc0 : (V.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (choose_two_pos_of_two_le hV).ne'
  have hinner (s : TokenPair V) :
      (∑ x : Fin V, (p.map Prod.swap (x, s)).toReal *
        Real.log ((p.map Prod.fst s).toReal / (p.map Prod.swap (x, s)).toReal)) =
      (V.choose 2 : ℝ)⁻¹ * Real.log 2 := by
    have hterm (x : Fin V) : (p.map Prod.swap (x, s)).toReal *
        Real.log ((p.map Prod.fst s).toReal / (p.map Prod.swap (x, s)).toReal) =
        if x = s.1.1 ∨ x = s.1.2 then (V.choose 2 : ℝ)⁻¹ * 2⁻¹ * Real.log 2 else 0 := by
      rw [map_fst_channelJointPMF, toReal_pairStatePMF_apply, hsing]
      by_cases hx : x = s.1.1 ∨ x = s.1.2
      · simp only [hx, ↓reduceIte]; congr 2; field_simp [hc0]
      · simp [hx]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      show Finset.univ.filter (fun x : Fin V ↦ x = s.1.1 ∨ x = s.1.2) =
        ({s.1.1, s.1.2} : Finset (Fin V)) by ext x; simp, Finset.sum_pair (ne_of_lt s.2)]; ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_tokenPair, nsmul_eq_mul]
  field_simp [hc0]

/-- Under `IsCovertSingleLetter`, any scheme on `pairStatePMF`/`pairTokenChannel` has conditional
token entropy `H(X | S) = log 2`. -/
theorem condEntropyRVReal_covert_pairToken (V : ℕ) (hV : 2 ≤ V) {U : Type*} [Fintype U]
    [MeasurableSpace U] {pUGivenS : DiscreteChannel (TokenPair V) U}
    {W : DiscreteChannel (U × TokenPair V) (Fin V)}
    (hcov : IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) pUGivenS W) :
    condEntropyRVReal (fun z : U × Fin V × TokenPair V ↦ z.2.1) (fun z ↦ z.2.2)
      (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W).toMeasure = Real.log 2 := by
  have hm1 : Measurable (fun z : U × Fin V × TokenPair V ↦ (z.2.1, z.2.2)) := measurable_snd
  have hm2 : Measurable (fun z : TokenPair V × Fin V ↦ (z.2, z.1)) :=
    measurable_snd.prodMk measurable_fst
  have hlaw :
      (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W).map (fun z ↦ (z.2.1, z.2.2)) =
      (channelJointPMF (pairStatePMF V hV) (pairTokenChannel V)).map (fun z ↦ (z.2, z.1)) := by
    rw [← isCovertSingleLetter_iff_map.mp hcov, PMF.map_comp]; rfl
  rw [condEntropyRVReal_def, PMF.toMeasure_map _ _ hm1, hlaw, ← PMF.toMeasure_map _ _ hm2]
  exact condEntropyRVReal_pairTokenChannel V hV

end BinaryPairModel

/-! ### 2. Balanced-partition achievability (`appendix.tex:151-168`, `Twocolumn.tex:258-267`) -/

section Achievability

/-- Lower half `{x : Fin V | x.1 < V / 2}` of the balanced vocabulary partition. -/
def binaryLowSet (V : ℕ) : Set (Fin V) := {x | x.1 < V / 2}

/-- Definitional unfolding of `binaryLowSet`. -/
lemma binaryLowSet_def (V : ℕ) : binaryLowSet V = {x : Fin V | x.1 < V / 2} := by rfl

/-- Membership characterization for `binaryLowSet`. -/
@[simp, grind =]
theorem mem_binaryLowSet_iff (V : ℕ) (x : Fin V) : x ∈ binaryLowSet V ↔ x.1 < V / 2 := by rfl

/-- Deterministic partition channel sending `binaryLowSet V` to `false` and its complement to
`true`. -/
def binaryChannel (V : ℕ) : DiscreteChannel (Fin V) Bool :=
  fun x ↦ PMF.pure (decide (V / 2 ≤ x.1))

/-- Definitional unfolding of `binaryChannel`. -/
lemma binaryChannel_def (V : ℕ) :
    binaryChannel V = fun x ↦ PMF.pure (decide (V / 2 ≤ x.1)) := by rfl

/-- Pointwise evaluation of `binaryChannel`. -/
@[simp, grind =]
theorem binaryChannel_apply (V : ℕ) (x : Fin V) (u : Bool) :
    binaryChannel V x u = if decide (V / 2 ≤ x.1) = u then 1 else 0 := by
  rw [binaryChannel_def, PMF.pure_apply]
  by_cases h : decide (V / 2 ≤ x.1) = u <;> simp [h, Ne.symm]

/-- Auxiliary conditional law `p_{U | S}` induced by the balanced partition. -/
def binaryAuxCond (V : ℕ) : DiscreteChannel (TokenPair V) Bool :=
  fun s ↦ (pairTokenChannel V s).bind (binaryChannel V)

/-- Definitional unfolding of `binaryAuxCond`. -/
lemma binaryAuxCond_def (V : ℕ) :
    binaryAuxCond V = fun s ↦ (pairTokenChannel V s).bind (binaryChannel V) := by rfl

/-- Pointwise formula for `binaryAuxCond`. -/
@[simp, grind =]
theorem binaryAuxCond_apply (V : ℕ) (s : TokenPair V) (u : Bool) :
    binaryAuxCond V s u =
      (if decide (V / 2 ≤ s.1.1.1) = u then (2 : ℝ≥0∞)⁻¹ else 0) +
        (if decide (V / 2 ≤ s.1.2.1) = u then (2 : ℝ≥0∞)⁻¹ else 0) := by
  rw [binaryAuxCond_def, pairTokenChannel_bind_apply, binaryChannel_apply, binaryChannel_apply]
  by_cases h1 : decide (V / 2 ≤ s.1.1.1) = u <;> by_cases h2 : decide (V / 2 ≤ s.1.2.1) = u <;>
    simp [h1, h2, mul_add]

/-- Conditional token generation law `W_{X | U, S}` realizing the balanced partition. -/
def binaryTokenCond (V : ℕ) : DiscreteChannel (Bool × TokenPair V) (Fin V) :=
  fun p ↦
    if decide (V / 2 ≤ p.2.1.1.1) = p.1 ∧ decide (V / 2 ≤ p.2.1.2.1) ≠ p.1 then
      PMF.pure p.2.1.1
    else if decide (V / 2 ≤ p.2.1.1.1) ≠ p.1 ∧ decide (V / 2 ≤ p.2.1.2.1) = p.1 then
      PMF.pure p.2.1.2
    else pairTokenChannel V p.2

/-- Definitional unfolding of `binaryTokenCond`. -/
lemma binaryTokenCond_def (V : ℕ) :
    binaryTokenCond V = fun p ↦
      if decide (V / 2 ≤ p.2.1.1.1) = p.1 ∧ decide (V / 2 ≤ p.2.1.2.1) ≠ p.1 then
        PMF.pure p.2.1.1
      else if decide (V / 2 ≤ p.2.1.1.1) ≠ p.1 ∧ decide (V / 2 ≤ p.2.1.2.1) = p.1 then
        PMF.pure p.2.1.2
      else pairTokenChannel V p.2 := by rfl

private lemma binaryAuxCond_mul_binaryTokenCond (V : ℕ) (u : Bool) (x : Fin V)
    (s : TokenPair V) :
    binaryAuxCond V s u * binaryTokenCond V (u, s) x =
      pairTokenChannel V s x * if decide (V / 2 ≤ x.1) = u then 1 else 0 := by
  have hne : s.1.1 ≠ s.1.2 := ne_of_lt s.2
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [binaryAuxCond_apply, binaryTokenCond_def, pairTokenChannel_apply]; dsimp only
  by_cases h1 : decide (V / 2 ≤ s.1.1.1) = u <;> by_cases h2 : decide (V / 2 ≤ s.1.2.1) = u <;>
    simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_false, false_and,
      and_self, ↓reduceIte, add_zero, zero_add, zero_mul, hhalf, one_mul,
      pairTokenChannel_apply, PMF.pure_apply] <;>
    (by_cases hx1 : x = s.1.1; · subst hx1; simp [h1, hne]
     · by_cases hx2 : x = s.1.2 <;> simp [hx1, hx2, h2, hne.symm])

/-- Joint law `P_{UXS}` of the balanced-partition scheme. -/
theorem singleLetterJointPMF_binary_apply (V : ℕ) (hV : 2 ≤ V) (u : Bool) (x : Fin V)
    (s : TokenPair V) :
    singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V) (u, x, s) =
      pairStatePMF V hV s * pairTokenChannel V s x * if decide (V / 2 ≤ x.1) = u then 1 else 0 := by
  rw [singleLetterJointPMF_apply, mul_assoc, binaryAuxCond_mul_binaryTokenCond, mul_assoc]

/-- The balanced-partition scheme satisfies `IsCovertSingleLetter`. -/
theorem isCovertSingleLetter_binary (V : ℕ) (hV : 2 ≤ V) :
    IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) (binaryAuxCond V)
      (binaryTokenCond V) := by
  rw [isCovertSingleLetter_def]; intro x s
  simp_rw [singleLetterJointPMF_binary_apply, Fintype.sum_bool]
  cases decide (V / 2 ≤ x.1) <;> simp

/-- Balanced partition product identity `(V / 2) * (V - V / 2) = V ^ 2 / 4`. -/
theorem nat_div_two_mul_sub_eq_sq_div_four (V : ℕ) : (V / 2) * (V - V / 2) = V ^ 2 / 4 := by
  rcases Nat.even_or_odd V with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, Nat.mul_div_right _ (by decide),
      show 2 * k - k = k by omega, show (2 * k) ^ 2 = 4 * (k * k) by ring,
      Nat.mul_div_right _ (by decide)]
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) - k = k + 1 by omega,
      show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring,
      show (4 * (k * (k + 1)) + 1) / 4 = k * (k + 1) by omega]

private lemma binaryAuxCond_entropy (V : ℕ) (s : TokenPair V) :
    pmfShannonEntropyReal (binaryAuxCond V s) =
      if s.1.1.1 < V / 2 ∧ V / 2 ≤ s.1.2.1 then Real.log 2 else 0 := by
  have hle : s.1.1.1 ≤ s.1.2.1 := s.2.le
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool]; simp only [binaryAuxCond_apply]
  by_cases h1 : s.1.1.1 < V / 2 <;> by_cases h2 : V / 2 ≤ s.1.2.1
  · rw [decide_eq_false (Nat.not_le.mpr h1), decide_eq_true h2]; simp [h1, h2, Real.negMulLog]; ring
  · simp [h1, h2, decide_eq_false (Nat.not_le.mpr h1), hhalf]
  · simp [h1, h2, decide_eq_true (Nat.not_lt.mp h1), hhalf]
  · omega

private def splitPairEquiv (V : ℕ) :
    {s : TokenPair V // s.1.1.1 < V / 2 ∧ V / 2 ≤ s.1.2.1} ≃
      Fin (V / 2) × Fin (V - V / 2) where
  toFun s := (⟨s.1.1.1.1, s.2.1⟩, ⟨s.1.1.2.1 - V / 2, Nat.sub_lt_sub_right s.2.2 s.1.1.2.2⟩)
  invFun p :=
    ⟨⟨(⟨p.1.1, p.1.2.trans_le (Nat.div_le_self V 2)⟩, ⟨V / 2 + p.2.1, by omega⟩),
      Fin.mk_lt_mk.mpr (by omega)⟩, ⟨p.1.2, Nat.le_add_right _ _⟩⟩
  left_inv s := by ext <;> simp [Nat.add_sub_cancel' s.2.2]
  right_inv p := by ext <;> simp

private lemma card_splitPair (V : ℕ) :
    (Finset.univ.filter fun s : TokenPair V ↦ s.1.1.1 < V / 2 ∧ V / 2 ≤ s.1.2.1).card =
      V ^ 2 / 4 := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (splitPairEquiv V), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, nat_div_two_mul_sub_eq_sq_div_four]

private lemma binaryJointPMF_eq_map (V : ℕ) (hV : 2 ≤ V) :
    singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V) =
      (channelJointPMF (pairStatePMF V hV) (pairTokenChannel V)).map
        fun z ↦ (decide (V / 2 ≤ z.2.1), z.2, z.1) := by
  classical
  ext ⟨u, x, s⟩
  rw [singleLetterJointPMF_binary_apply, PMF.map_apply, tsum_eq_single (s, x)]
  · simp [channelJointPMF_apply, eq_comm]
  · rintro ⟨s', x'⟩ hne
    simp [show (u, x, s) ≠ (decide (V / 2 ≤ x'.1), x', s') from fun h ↦ hne (by cases h; rfl)]

private lemma binaryJointPMF_entropy_eq_XS (V : ℕ) (hV : 2 ≤ V) :
    pmfEntropyBase 2
        (singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V)) =
      pmfEntropyBase 2
        ((singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V)).map
          fun z ↦ (z.2.1, z.2.2)) := by
  have hinj1 : Function.Injective (fun z : TokenPair V × Fin V ↦
      (decide (V / 2 ≤ z.2.1), z.2, z.1)) := by
    intro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ h; obtain ⟨_, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; rfl
  have hinj2 : Function.Injective (fun z : TokenPair V × Fin V ↦ (z.2, z.1)) := by
    intro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
  rw [show (singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V)).map
      (fun z ↦ (z.2.1, z.2.2)) =
      (channelJointPMF (pairStatePMF V hV) (pairTokenChannel V)).map (fun z ↦ (z.2, z.1)) from by
        rw [binaryJointPMF_eq_map, PMF.map_comp]; rfl,
    binaryJointPMF_eq_map, pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_map_of_injective _ hinj1,
    pmfShannonEntropyReal_map_of_injective _ hinj2]

private lemma binary_condEntropy_US (V : ℕ) (hV : 2 ≤ V) :
    pmfEntropyBase 2
        ((singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V)).map
          fun z ↦ (z.1, z.2.2)) -
      pmfEntropyBase 2
        ((singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V)).map
          fun z ↦ z.2.2) =
      ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) := by
  classical
  rw [map_fst_snd_snd_singleLetterJointPMF, map_snd_snd_singleLetterJointPMF,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_map_of_injective _ Prod.swap_injective,
    pmfShannonEntropyReal_channelJointPMF, add_div, add_sub_cancel_left]
  simp_rw [toReal_pairStatePMF_apply, binaryAuxCond_entropy, mul_ite, mul_zero, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, card_splitPair]
  have hc0 : (V.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (choose_two_pos_of_two_le hV).ne'
  have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
  field_simp [hc0, hl2]

/-- Single-letter rate `I(U; X) - I(U; S)` attained by the balanced-partition scheme. -/
theorem binary_miUX_sub_miUS (V : ℕ) (hV : 2 ≤ V) :
    miUX (singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V)) -
      miUS (singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V)) =
      ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) := by
  set p := singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V)
  have hUX : pmfEntropyBase 2 (p.map fun z ↦ (z.1, z.2.1)) =
      pmfEntropyBase 2 (p.map fun z ↦ z.2.1) := by
    have hinj : Function.Injective (fun x : Fin V ↦ (decide (V / 2 ≤ x.1), x)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    have hmap : p.map (fun z ↦ (z.1, z.2.1)) =
        (p.map fun z ↦ z.2.1).map (fun x ↦ (decide (V / 2 ≤ x.1), x)) := by
      simp only [p, binaryJointPMF_eq_map, PMF.map_comp]; rfl
    rw [hmap, pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
      ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_map_of_injective _ hinj]
  rw [miUX_def, miUS_def, hUX]; linarith [binary_condEntropy_US V hV]

/-- Conditional mutual information `I(U; X | S)` (key rate) of the balanced-partition scheme. -/
theorem binary_miUXGivenS (V : ℕ) (hV : 2 ≤ V) :
    miUXGivenS (singleLetterJointPMF (pairStatePMF V hV) (binaryAuxCond V) (binaryTokenCond V)) =
      ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) := by
  rw [miUXGivenS_def, binaryJointPMF_entropy_eq_XS]; linarith [binary_condEntropy_US V hV]

/-- Asymptotic limit `lim_{V → ∞} ⌊V^2 / 4⌋ / C(V, 2) = 1 / 2`. -/
theorem tendsto_binary_pair_rate :
    Tendsto (fun V : ℕ ↦ ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ))
      atTop (nhds (1 / 2 : ℝ)) := by
  have hV2 : Tendsto (fun V : ℕ ↦ (V : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hmod : Tendsto (fun V : ℕ ↦ (((V ^ 2 % 4 : ℕ) : ℝ) / (V : ℝ) ^ 2)) atTop (nhds 0) :=
    squeeze_zero (g := fun V : ℕ ↦ (4 : ℝ) / (V : ℝ) ^ 2) (fun _ ↦ by positivity)
      (fun V ↦ div_le_div_of_nonneg_right
        (by exact_mod_cast (Nat.mod_lt (V ^ 2) (by decide : 0 < 4)).le) (sq_nonneg _))
      (by simpa using (tendsto_const_nhds (x := (4 : ℝ))).div_atTop hV2)
  have hnum : Tendsto (fun V : ℕ ↦ (((V ^ 2 / 4 : ℕ) : ℝ) / (V : ℝ) ^ 2)) atTop
      (nhds (1 / 4 : ℝ)) := by
    have heq : (fun V : ℕ ↦ ((V ^ 2 / 4 : ℕ) : ℝ) / (V : ℝ) ^ 2) =ᶠ[atTop]
        (fun V : ℕ ↦ (1 / 4 : ℝ) - (((V ^ 2 % 4 : ℕ) : ℝ) / (V : ℝ) ^ 2) / 4) := by
      filter_upwards [eventually_ge_atTop 1] with V _
      have hV0 : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : (4 : ℝ) * ((V ^ 2 / 4 : ℕ) : ℝ) + ((V ^ 2 % 4 : ℕ) : ℝ) = (V : ℝ) ^ 2 := by
        exact_mod_cast Nat.div_add_mod (V ^ 2) 4
      field_simp [hV0]; linarith
    exact Tendsto.congr' heq.symm
      (by simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub (hmod.div_const 4))
  have hden : Tendsto (fun V : ℕ ↦ (((V.choose 2 : ℕ) : ℝ) / (V : ℝ) ^ 2)) atTop
      (nhds (1 / 2 : ℝ)) := by
    have hinv : Tendsto (fun V : ℕ ↦ (1 : ℝ) / (V : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have heq : (fun V : ℕ ↦ ((V.choose 2 : ℕ) : ℝ) / (V : ℝ) ^ 2) =ᶠ[atTop]
        (fun V : ℕ ↦ (1 - (1 : ℝ) / (V : ℝ)) / 2) := by
      filter_upwards [eventually_ge_atTop 1] with V hV
      have hV0 : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hch : (2 : ℝ) * ((V.choose 2 : ℕ) : ℝ) = (V : ℝ) * ((V : ℝ) - 1) := by
        have hnat : (2 : ℝ) * ((V.choose 2 : ℕ) : ℝ) = (V : ℝ) * (((V - 1 : ℕ) : ℝ)) := by
          exact_mod_cast two_mul_choose_two V
        rwa [Nat.cast_sub hV, Nat.cast_one] at hnat
      field_simp [hV0]; linarith
    exact Tendsto.congr' heq.symm
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div_const 2)
  have hquot := hnum.div hden (by norm_num)
  rw [show (1 / 4 : ℝ) / (1 / 2 : ℝ) = 1 / 2 by norm_num] at hquot
  refine Tendsto.congr' ?_ hquot
  filter_upwards [eventually_ge_atTop 2] with V _
  change (((V ^ 2 / 4 : ℕ) : ℝ) / (V : ℝ) ^ 2) / (((V.choose 2 : ℕ) : ℝ) / (V : ℝ) ^ 2) = _
  have hV0 : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hV0]

end Achievability

/-! ### 3. Binary-Markov converse (`appendix.tex:170-184`) -/

section BinaryMarkovConverse

/-- Binary-valued Bernoulli PMF `P(true) = p`, `P(false) = 1 - p` for `p ∈ unitInterval`. -/
def bernoulliUnitPMF (p : unitInterval) : PMF Bool :=
  PMF.ofFintype (fun u : Bool ↦ ENNReal.ofReal (if u then (p : ℝ) else 1 - (p : ℝ))) (by
    have hp := Set.mem_Icc.mp p.2; rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [add_comm, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel,
      ENNReal.ofReal_one])

/-- Definitional unfolding of `bernoulliUnitPMF`. -/
lemma bernoulliUnitPMF_def (p : unitInterval) :
    bernoulliUnitPMF p =
      PMF.ofFintype (fun u : Bool ↦ ENNReal.ofReal (if u then (p : ℝ) else 1 - (p : ℝ))) (by
        have hp := Set.mem_Icc.mp p.2
        rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [add_comm, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel,
          ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `bernoulliUnitPMF`. -/
@[simp, grind =]
theorem bernoulliUnitPMF_apply (p : unitInterval) (u : Bool) :
    bernoulliUnitPMF p u = ENNReal.ofReal (if u then (p : ℝ) else 1 - (p : ℝ)) := by
  rw [bernoulliUnitPMF_def]; rfl

private lemma boolProb_nonneg (p : unitInterval) (u : Bool) :
    0 ≤ if u then (p : ℝ) else 1 - (p : ℝ) := by
  have hp := Set.mem_Icc.mp p.2; cases u <;> simp [hp.1, sub_nonneg.mpr hp.2]

/-- Real-valued pointwise evaluation of `bernoulliUnitPMF`. -/
theorem toReal_bernoulliUnitPMF_apply (p : unitInterval) (u : Bool) :
    (bernoulliUnitPMF p u).toReal = if u then (p : ℝ) else 1 - (p : ℝ) := by
  rw [bernoulliUnitPMF_apply, ENNReal.toReal_ofReal (boolProb_nonneg p u)]

/-- Shannon entropy of `bernoulliUnitPMF p` equals `Real.binEntropy p`. -/
theorem pmfShannonEntropyReal_bernoulliUnitPMF (p : unitInterval) :
    pmfShannonEntropyReal (bernoulliUnitPMF p) = Real.binEntropy (p : ℝ) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool, toReal_bernoulliUnitPMF_apply,
    toReal_bernoulliUnitPMF_apply, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp

/-- Auxiliary conditional law `p_{U | S}` induced by a stochastic binary channel `q` on `Fin V`. -/
def markovAuxCond (V : ℕ) (q : Fin V → unitInterval) : DiscreteChannel (TokenPair V) Bool :=
  fun s ↦ (pairTokenChannel V s).bind fun x ↦ bernoulliUnitPMF (q x)

/-- Definitional unfolding of `markovAuxCond`. -/
lemma markovAuxCond_def (V : ℕ) (q : Fin V → unitInterval) :
    markovAuxCond V q =
      fun s ↦ (pairTokenChannel V s).bind fun x ↦ bernoulliUnitPMF (q x) := by rfl

/-- Pointwise formula for `markovAuxCond`. -/
@[simp, grind =]
theorem markovAuxCond_apply (V : ℕ) (q : Fin V → unitInterval) (s : TokenPair V) (u : Bool) :
    markovAuxCond V q s u =
      ENNReal.ofReal
        (((if u then (q s.1.1 : ℝ) else 1 - (q s.1.1 : ℝ)) +
          (if u then (q s.1.2 : ℝ) else 1 - (q s.1.2 : ℝ))) / 2) := by
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
  rw [markovAuxCond_def, pairTokenChannel_bind_apply, bernoulliUnitPMF_apply,
    bernoulliUnitPMF_apply, hhalf,
    ← ENNReal.ofReal_add (boolProb_nonneg _ _) (boolProb_nonneg _ _),
    ← ENNReal.ofReal_mul (by norm_num), inv_mul_eq_div]

/-- Conditional token channel `W_{X | U, S}` realizing the Markov chain `S — X — U`. -/
def markovTokenCond (V : ℕ) (q : Fin V → unitInterval) :
    DiscreteChannel (Bool × TokenPair V) (Fin V) :=
  fun p ↦
    let a : ℝ := cond p.1 (q p.2.1.1 : ℝ) (1 - (q p.2.1.1 : ℝ))
    let b : ℝ := cond p.1 (q p.2.1.2 : ℝ) (1 - (q p.2.1.2 : ℝ))
    if h : 0 < a + b then
      (bernoulliUnitPMF ⟨b / (a + b), Set.mem_Icc.mpr ⟨div_nonneg (by
          dsimp only [b]; cases p.1
          · exact sub_nonneg.mpr (q p.2.1.2).2.2
          · exact (q p.2.1.2).2.1) h.le,
        (div_le_one h).mpr (le_add_of_nonneg_left (by
          dsimp only [a]; cases p.1
          · exact sub_nonneg.mpr (q p.2.1.1).2.2
          · exact (q p.2.1.1).2.1))⟩⟩).map fun c ↦ if c then p.2.1.2 else p.2.1.1
    else pairTokenChannel V p.2

/-- Definitional unfolding of `markovTokenCond`. -/
lemma markovTokenCond_def (V : ℕ) (q : Fin V → unitInterval) :
    markovTokenCond V q = fun p ↦
      let a : ℝ := cond p.1 (q p.2.1.1 : ℝ) (1 - (q p.2.1.1 : ℝ))
      let b : ℝ := cond p.1 (q p.2.1.2 : ℝ) (1 - (q p.2.1.2 : ℝ))
      if h : 0 < a + b then
        (bernoulliUnitPMF ⟨b / (a + b), Set.mem_Icc.mpr ⟨div_nonneg (by
            dsimp only [b]; cases p.1
            · exact sub_nonneg.mpr (q p.2.1.2).2.2
            · exact (q p.2.1.2).2.1) h.le,
          (div_le_one h).mpr (le_add_of_nonneg_left (by
            dsimp only [a]; cases p.1
            · exact sub_nonneg.mpr (q p.2.1.1).2.2
            · exact (q p.2.1.1).2.1))⟩⟩).map fun c ↦ if c then p.2.1.2 else p.2.1.1
      else pairTokenChannel V p.2 := by rfl

private lemma markovTokenCond_apply_pos (V : ℕ) (q : Fin V → unitInterval) (u : Bool)
    (x : Fin V) (s : TokenPair V)
    (hpos : 0 < cond u (q s.1.1 : ℝ) (1 - (q s.1.1 : ℝ)) +
      cond u (q s.1.2 : ℝ) (1 - (q s.1.2 : ℝ))) :
    (markovTokenCond V q (u, s) x).toReal =
      ((if x = s.1.1 then cond u (q s.1.1 : ℝ) (1 - (q s.1.1 : ℝ)) else 0) +
        (if x = s.1.2 then cond u (q s.1.2 : ℝ) (1 - (q s.1.2 : ℝ)) else 0)) /
        (cond u (q s.1.1 : ℝ) (1 - (q s.1.1 : ℝ)) +
          cond u (q s.1.2 : ℝ) (1 - (q s.1.2 : ℝ))) := by
  have hne : s.1.1 ≠ s.1.2 := ne_of_lt s.2
  rw [markovTokenCond_def]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hpos), PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
  by_cases hx1 : x = s.1.1
  · subst hx1
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_zero, zero_add,
      toReal_bernoulliUnitPMF_apply]
    field_simp [hpos.ne']; ring
  · by_cases hx2 : x = s.1.2
    · subst hx2
      simp only [hx1, Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_zero, add_zero,
        toReal_bernoulliUnitPMF_apply]
      field_simp [hpos.ne']; ring
    · simp [hx1, hx2]

private lemma markovAuxCond_mul_markovTokenCond (V : ℕ) (q : Fin V → unitInterval) (u : Bool)
    (x : Fin V) (s : TokenPair V) :
    markovAuxCond V q s u * markovTokenCond V q (u, s) x =
      pairTokenChannel V s x * bernoulliUnitPMF (q x) u := by
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ((markovAuxCond V q s).apply_ne_top u)
      ((markovTokenCond V q (u, s)).apply_ne_top x))
    (ENNReal.mul_ne_top ((pairTokenChannel V s).apply_ne_top x)
      ((bernoulliUnitPMF (q x)).apply_ne_top u))).1 ?_
  set a : ℝ := cond u (q s.1.1 : ℝ) (1 - (q s.1.1 : ℝ))
  set b : ℝ := cond u (q s.1.2 : ℝ) (1 - (q s.1.2 : ℝ))
  have ha0 : 0 ≤ a := by
    dsimp only [a]; cases u <;> [exact sub_nonneg.mpr (q s.1.1).2.2; exact (q s.1.1).2.1]
  have hb0 : 0 ≤ b := by
    dsimp only [b]; cases u <;> [exact sub_nonneg.mpr (q s.1.2).2.2; exact (q s.1.2).2.1]
  have hcond (p : unitInterval) : (if u then (p : ℝ) else 1 - (p : ℝ)) =
      cond u (p : ℝ) (1 - (p : ℝ)) := by cases u <;> rfl
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, markovAuxCond_apply, hcond, hcond,
    ENNReal.toReal_ofReal (div_nonneg (add_nonneg ha0 hb0) zero_le_two),
    toReal_pairTokenChannel_apply, toReal_bernoulliUnitPMF_apply, hcond]
  by_cases hpos : 0 < a + b
  · rw [markovTokenCond_apply_pos V q u x s hpos]
    by_cases hx1 : x = s.1.1
    · subst hx1; simp only [ne_of_lt s.2, ↓reduceIte, or_false, add_zero]
      change (a + b) / 2 * (a / (a + b)) = 2⁻¹ * a; field_simp [hpos.ne']
    · by_cases hx2 : x = s.1.2
      · subst hx2; simp only [hx1, ↓reduceIte, or_true, zero_add]
        change (a + b) / 2 * (b / (a + b)) = 2⁻¹ * b; field_simp [hpos.ne']
      · simp [hx1, hx2]
  · have hpos' : ¬ 0 < cond u (q s.1.1 : ℝ) (1 - (q s.1.1 : ℝ)) +
        cond u (q s.1.2 : ℝ) (1 - (q s.1.2 : ℝ)) := hpos
    have htok : markovTokenCond V q (u, s) x = pairTokenChannel V s x := by
      rw [markovTokenCond_def]; dsimp only; rw [dite_eq_right_of_eq_false (eq_false hpos')]
    have ha_z : a = 0 := by linarith
    have hb_z : b = 0 := by linarith
    rw [htok, toReal_pairTokenChannel_apply]; change (a + b) / 2 * _ = _
    rw [ha_z, hb_z, add_zero, zero_div, zero_mul]
    split_ifs with hx
    · rcases hx with rfl | rfl <;>
        [exact (mul_eq_zero_of_right _ ha_z).symm; exact (mul_eq_zero_of_right _ hb_z).symm]
    · rw [zero_mul]

/-- Joint law `P_{UXS}` of the stochastic binary-Markov channel `q`. -/
theorem singleLetterJointPMF_markov_apply (V : ℕ) (hV : 2 ≤ V) (q : Fin V → unitInterval)
    (u : Bool) (x : Fin V) (s : TokenPair V) :
    singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q) (markovTokenCond V q)
        (u, x, s) =
      pairStatePMF V hV s * pairTokenChannel V s x * bernoulliUnitPMF (q x) u := by
  rw [singleLetterJointPMF_apply, mul_assoc, markovAuxCond_mul_markovTokenCond, mul_assoc]

/-- Every stochastic binary channel `q : Fin V → unitInterval` yields a covert single-letter
triple `(markovAuxCond V q, markovTokenCond V q)`. -/
theorem isCovertSingleLetter_markov (V : ℕ) (hV : 2 ≤ V) (q : Fin V → unitInterval) :
    IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) (markovAuxCond V q)
      (markovTokenCond V q) := by
  rw [isCovertSingleLetter_def]; intro x s
  simp_rw [singleLetterJointPMF_markov_apply, ← Finset.mul_sum, Fintype.sum_bool]
  have hq := Set.mem_Icc.mp (q x).2
  have h1 : bernoulliUnitPMF (q x) true + bernoulliUnitPMF (q x) false = 1 := by
    rw [bernoulliUnitPMF_apply, bernoulliUnitPMF_apply]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [add_comm, ← ENNReal.ofReal_add (sub_nonneg.mpr hq.2) hq.1, sub_add_cancel,
      ENNReal.ofReal_one]
  rw [h1, mul_one]

private lemma pmf_triple_map_UX_apply {U X S : Type*} [Fintype S] (p : PMF (U × X × S))
    (u : U) (x : X) :
    p.map (fun z ↦ (z.1, z.2.1)) (u, x) = ∑ s : S, p (u, x, s) := by
  classical
  rw [PMF.map_apply, tsum_prod', tsum_eq_single u]
  · rw [tsum_prod', tsum_eq_single x]
    · rw [tsum_fintype]; simp
    · intro x' hx'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hx']
  · intro u' hu'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hu']

private lemma markovJointPMF_UX_apply (V : ℕ) (hV : 2 ≤ V) (q : Fin V → unitInterval)
    (u : Bool) (x : Fin V) :
    ((singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q)
        (markovTokenCond V q)).map (fun z ↦ (z.1, z.2.1)) (u, x)).toReal =
      (V : ℝ)⁻¹ * (bernoulliUnitPMF (q x) u).toReal := by
  rw [pmf_triple_map_UX_apply]
  simp_rw [singleLetterJointPMF_markov_apply, ← Finset.sum_mul,
    ← channelOutputPMF_apply_fintype, channelOutputPMF_pairState_pairToken_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The stochastic binary-Markov joint law satisfies `S — X — U` (`I(U; S | X) = 0`). -/
theorem condMutualInfoRVReal_markov_eq_zero (V : ℕ) (hV : 2 ≤ V) (q : Fin V → unitInterval) :
    condMutualInfoRVReal (fun z : Bool × Fin V × TokenPair V ↦ z.1) (fun z ↦ z.2.2)
      (fun z ↦ z.2.1)
      (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q)
        (markovTokenCond V q)).toMeasure = 0 := by
  rw [condMutualInfoRVReal_triple_eq_zero_iff]; intro u s x
  rw [(isCovertSingleLetter_markov V hV q).map_token,
    channelOutputPMF_pairState_pairToken_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    markovJointPMF_UX_apply,
    isCovertSingleLetter_iff_map.mp (isCovertSingleLetter_markov V hV q),
    channelJointPMF_apply, singleLetterJointPMF_markov_apply, ENNReal.toReal_mul]
  ring

private lemma bernoulliUnitPMF_toMeasure (p : unitInterval) :
    let w0 : NNReal := ⟨1 - (p : ℝ), sub_nonneg.mpr (Set.mem_Icc.mp p.2).2⟩
    let w1 : NNReal := ⟨(p : ℝ), (Set.mem_Icc.mp p.2).1⟩
    (bernoulliUnitPMF p).toMeasure = w0 • Measure.dirac false + w1 • Measure.dirac true := by
  intro w0 w1; ext s hs
  rw [PMF.toMeasure_apply_fintype, Fintype.sum_bool, add_apply, smul_apply, smul_apply,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
  dsimp only [w0, w1]
  by_cases hfalse : false ∈ s <;> by_cases htrue : true ∈ s
  · simp only [Set.indicator_of_mem htrue, Set.indicator_of_mem hfalse, Pi.one_apply, mul_one,
      bernoulliUnitPMF_apply, Bool.false_eq_true, ↓reduceIte]
    exact add_comm _ _
  · simp only [Set.indicator_of_notMem htrue, Set.indicator_of_mem hfalse, Pi.one_apply, mul_one,
      mul_zero, add_zero, zero_add, bernoulliUnitPMF_apply, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [Set.indicator_of_mem htrue, Set.indicator_of_notMem hfalse, Pi.one_apply, mul_one,
      mul_zero, add_zero, zero_add, bernoulliUnitPMF_apply, ↓reduceIte]; rfl
  · simp only [Set.indicator_of_notMem htrue, Set.indicator_of_notMem hfalse, mul_zero, add_zero]

/-- Jensen–Shannon midpoint bound for binary entropies:
`h₂((a + b) / 2) - (h₂(a) + h₂(b)) / 2 ≤ ((1 - a) * b + a * (1 - b)) * log 2`. -/
theorem binEntropy_midpoint_sub_le_jensenShannon_bool {a b : ℝ} (ha : a ∈ unitInterval)
    (hb : b ∈ unitInterval) :
    Real.binEntropy ((a + b) / 2) - (Real.binEntropy a + Real.binEntropy b) / 2 ≤
      ((1 - a) * b + a * (1 - b)) * Real.log 2 := by
  have ha' := Set.mem_Icc.mp ha; have hb' := Set.mem_Icc.mp hb
  let pA := bernoulliUnitPMF ⟨a, ha⟩; let pB := bernoulliUnitPMF ⟨b, hb⟩
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := NNReal.eq (by norm_num)
  have hM : pA.mix hhalf pB = bernoulliUnitPMF ⟨(a + b) / 2,
      ⟨by linarith [ha'.1, hb'.1], by linarith [ha'.2, hb'.2]⟩⟩ := by
    ext u
    rw [PMF.mix_apply, bernoulliUnitPMF_apply, bernoulliUnitPMF_apply, bernoulliUnitPMF_apply,
      show ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
        rw [← ENNReal.ofReal_coe_nnreal]; norm_num]
    cases u <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by linarith [ha'.2]) (by linarith [hb'.2])]; congr 1; ring
    · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by linarith [ha'.1]) (by linarith [hb'.1])]; congr 1; ring
  have hgap := pmfShannonEntropyReal_midpoint_sub_eq_jensenShannonDiv pA pB
  rw [show pA.mix (show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 from hhalf) pB = pA.mix hhalf pB from rfl, hM,
    pmfShannonEntropyReal_bernoulliUnitPMF, pmfShannonEntropyReal_bernoulliUnitPMF,
    pmfShannonEntropyReal_bernoulliUnitPMF] at hgap
  rw [show Real.binEntropy ((a + b) / 2) - (Real.binEntropy a + Real.binEntropy b) / 2 =
    (jensenShannonDiv pA.toMeasure pB.toMeasure).toReal by linarith]
  let a0 : ℝ≥0 := ⟨1 - a, sub_nonneg.mpr ha'.2⟩; let a1 : ℝ≥0 := ⟨a, ha'.1⟩
  let b0 : ℝ≥0 := ⟨1 - b, sub_nonneg.mpr hb'.2⟩; let b1 : ℝ≥0 := ⟨b, hb'.1⟩
  have ha01 : a0 + a1 = 1 := NNReal.eq (by change (1 - a) + a = 1; ring)
  have hb01 : b0 + b1 = 1 := NNReal.eq (by change (1 - b) + b = 1; ring)
  have hpA := bernoulliUnitPMF_toMeasure ⟨a, ha⟩; have hpB := bernoulliUnitPMF_toMeasure ⟨b, hb⟩
  have hFalse : jensenShannonDiv (Measure.dirac false) pB.toMeasure ≤
      b1 * ENNReal.ofReal (Real.log 2) := by
    conv_lhs => rw [show (Measure.dirac false : Measure Bool) =
      b0 • Measure.dirac false + b1 • Measure.dirac false by rw [← add_smul, hb01, one_smul], hpB]
    refine (jensenShannonDiv_smul_add_smul_le_add hb01).trans_eq ?_
    rw [jensenShannonDiv_self, mul_zero, zero_add, jensenShannonDiv_dirac_bool_false_true]
  have hTrue : jensenShannonDiv (Measure.dirac true) pB.toMeasure ≤
      b0 * ENNReal.ofReal (Real.log 2) := by
    conv_lhs => rw [show (Measure.dirac true : Measure Bool) =
      b0 • Measure.dirac true + b1 • Measure.dirac true by rw [← add_smul, hb01, one_smul], hpB]
    refine (jensenShannonDiv_smul_add_smul_le_add hb01).trans_eq ?_
    rw [jensenShannonDiv_self, mul_zero, add_zero, jensenShannonDiv_comm,
      jensenShannonDiv_dirac_bool_false_true]
  have hjs : jensenShannonDiv pA.toMeasure pB.toMeasure ≤
      (a0 * b1 + a1 * b0) * ENNReal.ofReal (Real.log 2) := by
    have hsplit : jensenShannonDiv pA.toMeasure pB.toMeasure ≤
        a0 * jensenShannonDiv (Measure.dirac false) pB.toMeasure +
          a1 * jensenShannonDiv (Measure.dirac true) pB.toMeasure := by
      conv_lhs => rw [hpA, show pB.toMeasure = a0 • pB.toMeasure + a1 • pB.toMeasure by
        rw [← add_smul, ha01, one_smul]]
      exact jensenShannonDiv_smul_add_smul_le_add ha01
    refine hsplit.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left hFalse (by positivity))
      (mul_le_mul_of_nonneg_left hTrue (by positivity))) ?_)
    ring_nf; rfl
  have hne (x y : ℝ≥0) : (x : ℝ≥0∞) * y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
    ⟨hne a0 b1, hne a1 b0⟩) ENNReal.ofReal_ne_top) hjs).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (hne a0 b1) (hne a1 b0), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal log_two_pos.le]; rfl

private lemma sum_tokenPair_bool_cut_bool (V : ℕ) (q : Fin V → ℝ)
    (hq : ∀ x, q x = 0 ∨ q x = 1) :
    ∑ s : TokenPair V, ((1 - q s.1.1) * q s.1.2 + q s.1.1 * (1 - q s.1.2)) ≤
      ((V ^ 2 / 4 : ℕ) : ℝ) := by
  classical
  let A : Finset (Fin V) := Finset.univ.filter fun x ↦ q x = 1
  have hterm (s : TokenPair V) : ((1 - q s.1.1) * q s.1.2 + q s.1.1 * (1 - q s.1.2)) =
      if (s.1.1 ∈ A ∧ s.1.2 ∉ A) ∨ (s.1.1 ∉ A ∧ s.1.2 ∈ A) then (1 : ℝ) else 0 := by
    have hA (x : Fin V) : x ∈ A ↔ q x = 1 := by simp [A]
    rcases hq s.1.1 with h1 | h1 <;> rcases hq s.1.2 with h2 | h2 <;> simp [h1, h2, hA]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  let e : {s : TokenPair V // (s.1.1 ∈ A ∧ s.1.2 ∉ A) ∨ (s.1.1 ∉ A ∧ s.1.2 ∈ A)} ≃
      {a : Fin V // a ∈ A} × {b : Fin V // b ∉ A} :=
    { toFun := fun s ↦
        if h : s.1.1.1 ∈ A then ⟨⟨s.1.1.1, h⟩, ⟨s.1.1.2, (s.2.resolve_right (by tauto)).2⟩⟩
        else ⟨⟨s.1.1.2, (s.2.resolve_left (by tauto)).2⟩, ⟨s.1.1.1, h⟩⟩
      invFun := fun p ↦
        if h : p.1.1 < p.2.1 then ⟨⟨(p.1.1, p.2.1), h⟩, Or.inl ⟨p.1.2, p.2.2⟩⟩
        else ⟨⟨(p.2.1, p.1.1),
          lt_of_le_of_ne (not_lt.mp h) fun heq ↦ by dsimp only at heq; exact p.2.2 (heq ▸ p.1.2)⟩,
          Or.inr ⟨p.2.2, p.1.2⟩⟩
      left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, _⟩ ↦ by
        dsimp only; by_cases ha : a ∈ A <;> simp [ha, hab, not_lt.mpr hab.le]
      right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        dsimp only; by_cases h : a < b <;> simp [h, ha, hb] }
  have hcard : (Finset.univ.filter fun s : TokenPair V ↦
      (s.1.1 ∈ A ∧ s.1.2 ∉ A) ∨ (s.1.1 ∉ A ∧ s.1.2 ∈ A)).card = A.card * (V - A.card) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype,
      Fintype.card_subtype, show Finset.univ.filter (· ∈ A) = A from by ext x; simp,
      show Finset.univ.filter (· ∉ A) = Finset.univ \ A from by ext x; simp,
      Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin]
  have hnat : A.card * (V - A.card) ≤ V ^ 2 / 4 := by
    have hk : A.card ≤ V := (Finset.card_le_univ A).trans_eq (Fintype.card_fin V)
    exact (Nat.le_div_iff_mul_le (by decide)).mpr
      (by zify [hk]; nlinarith [sq_nonneg (2 * (A.card : ℤ) - V)])
  exact_mod_cast hcard.le.trans hnat

/-- Coordinate-wise cut upper bound `∑_{i < j} ((1 - q_i) q_j + q_i (1 - q_j)) ≤ ⌊V^2 / 4⌋`. -/
theorem sum_tokenPair_bool_cut_le (V : ℕ) (q : Fin V → ℝ) (hq : ∀ x, q x ∈ unitInterval) :
    ∑ s : TokenPair V, ((1 - q s.1.1) * q s.1.2 + q s.1.1 * (1 - q s.1.2)) ≤
      ((V ^ 2 / 4 : ℕ) : ℝ) := by
  classical
  let nonBool : (Fin V → ℝ) → Finset (Fin V) := fun r ↦ Finset.univ.filter fun x ↦ r x ≠ 0 ∧ r x ≠ 1
  have hind : ∀ (n : ℕ) (r : Fin V → ℝ), (∀ x, r x ∈ unitInterval) → (nonBool r).card ≤ n →
      ∑ s : TokenPair V, ((1 - r s.1.1) * r s.1.2 + r s.1.1 * (1 - r s.1.2)) ≤
        ((V ^ 2 / 4 : ℕ) : ℝ) := by
    intro n; induction n with
    | zero =>
      intro r _ hn
      refine sum_tokenPair_bool_cut_bool V r fun x ↦ ?_
      have hx : x ∉ nonBool r := Finset.card_eq_zero.mp (Nat.le_zero.mp hn) ▸ Finset.notMem_empty x
      simp only [nonBool, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hx
      exact or_iff_not_imp_left.mpr hx
    | succ n ih =>
      intro r hr hn
      by_cases h0 : (nonBool r).card = 0
      · exact ih r hr (by omega)
      · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hupd (c : ℝ) (hc : c = 0 ∨ c = 1) :
            (∀ x, Function.update r x0 c x ∈ unitInterval) ∧
              (nonBool (Function.update r x0 c)).card ≤ n := by
          refine ⟨fun x ↦ ?_, ?_⟩
          · by_cases hx : x = x0
            · subst hx; rcases hc with rfl | rfl <;> simp
            · simp [hx, hr x]
          · have hsub : nonBool (Function.update r x0 c) ⊆ (nonBool r).erase x0 := fun x hx ↦ by
              simp only [nonBool, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              have hne : x ≠ x0 := by rintro rfl; rcases hc with rfl | rfl <;> simp at hx
              simp [nonBool, Finset.mem_erase, hne]; simpa [hne] using hx
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hx0); omega
        let r0 := Function.update r x0 0; let r1 := Function.update r x0 1
        have haff (s : TokenPair V) :
            ((1 - r s.1.1) * r s.1.2 + r s.1.1 * (1 - r s.1.2)) =
              (1 - r x0) * ((1 - r0 s.1.1) * r0 s.1.2 + r0 s.1.1 * (1 - r0 s.1.2)) +
                r x0 * ((1 - r1 s.1.1) * r1 s.1.2 + r1 s.1.1 * (1 - r1 s.1.2)) := by
          have hne : s.1.1 ≠ s.1.2 := ne_of_lt s.2
          by_cases hs1 : s.1.1 = x0
          · subst hs1; simp [r0, r1, hne.symm]
          · by_cases hs2 : s.1.2 = x0
            · subst hs2; simp [r0, r1, hs1]; ring
            · simp [r0, r1, hs1, hs2]; ring
        simp_rw [haff, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hx0' := Set.mem_Icc.mp (hr x0)
        have ⟨hr0, hc0⟩ := hupd 0 (Or.inl rfl); have ⟨hr1, hc1⟩ := hupd 1 (Or.inr rfl)
        nlinarith [ih r0 hr0 hc0, ih r1 hr1 hc1, hx0'.1, hx0'.2]
  exact hind V q hq ((Finset.card_le_univ _).trans_eq (Fintype.card_fin V))

private lemma condEntropy_bool_weighted {c t : ℝ} (hc : c ≠ 0) (ht0 : 0 ≤ t) :
    c * t * Real.log (c / (c * t)) = c * Real.negMulLog t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · rw [show c / (c * t) = t⁻¹ by field_simp [hc], Real.log_inv, Real.negMulLog]; ring

private lemma condEntropy_markov_US (V : ℕ) (hV : 2 ≤ V) (q : Fin V → unitInterval) :
    condEntropyRVReal (fun z : Bool × Fin V × TokenPair V ↦ z.1) (fun z ↦ z.2.2)
      (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q)
        (markovTokenCond V q)).toMeasure =
      (V.choose 2 : ℝ)⁻¹ * ∑ s : TokenPair V,
        Real.binEntropy (((q s.1.1 : ℝ) + (q s.1.2 : ℝ)) / 2) := by
  classical
  set p := singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q) (markovTokenCond V q)
  set j := channelJointPMF (pairStatePMF V hV) (markovAuxCond V q)
  have h1 : p.map (fun z ↦ (z.1, z.2.2)) = j.map Prod.swap :=
    map_fst_snd_snd_singleLetterJointPMF _ _ _
  rw [condEntropyRVReal_pmf_map p (f := fun z ↦ z.1) (g := fun z ↦ z.2.2) measurable_fst
      (measurable_snd.comp measurable_snd), h1, map_snd_snd_singleLetterJointPMF]
  have hsing (u : Bool) (s : TokenPair V) : (j.map Prod.swap (u, s)).toReal =
      (V.choose 2 : ℝ)⁻¹ * (((if u then (q s.1.1 : ℝ) else 1 - (q s.1.1 : ℝ)) +
        (if u then (q s.1.2 : ℝ) else 1 - (q s.1.2 : ℝ))) / 2) := by
    rw [PMF.map_apply, tsum_eq_single (s, u)]
    · simp only [j, Prod.swap_prod_mk, ↓reduceIte, channelJointPMF_apply, ENNReal.toReal_mul,
        toReal_pairStatePMF_apply, markovAuxCond_apply]
      rw [ENNReal.toReal_ofReal (div_nonneg (add_nonneg (boolProb_nonneg _ _)
        (boolProb_nonneg _ _)) zero_le_two)]
    · rintro ⟨s', u'⟩ hne; simp [show (u, s) ≠ (u', s') from fun h ↦ hne (by cases h; rfl)]
  have hc : (V.choose 2 : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (choose_two_pos_of_two_le hV).ne')
  have hinner (s : TokenPair V) :
      (∑ u : Bool, (j.map Prod.swap (u, s)).toReal *
        Real.log (((pairStatePMF V hV) s).toReal / (j.map Prod.swap (u, s)).toReal)) =
      (V.choose 2 : ℝ)⁻¹ * Real.binEntropy (((q s.1.1 : ℝ) + (q s.1.2 : ℝ)) / 2) := by
    have hq1 := Set.mem_Icc.mp (q s.1.1).2; have hq2 := Set.mem_Icc.mp (q s.1.2).2
    set r := ((q s.1.1 : ℝ) + (q s.1.2 : ℝ)) / 2
    rw [Fintype.sum_bool, toReal_pairStatePMF_apply, hsing false, hsing true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ((1 - (q s.1.1 : ℝ)) + (1 - (q s.1.2 : ℝ))) / 2 = 1 - r by simp only [r]; ring,
      show ((q s.1.1 : ℝ) + (q s.1.2 : ℝ)) / 2 = r by rfl,
      condEntropy_bool_weighted hc (sub_nonneg.mpr (by dsimp only [r]; linarith [hq1.2, hq2.2])),
      condEntropy_bool_weighted hc (div_nonneg (add_nonneg hq1.1 hq2.1) zero_le_two),
      ← mul_add, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
  simp_rw [hinner, ← Finset.mul_sum]

private lemma condEntropy_markov_UX (V : ℕ) (hV : 2 ≤ V) (q : Fin V → unitInterval) :
    condEntropyRVReal (fun z : Bool × Fin V × TokenPair V ↦ z.1) (fun z ↦ z.2.1)
      (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q)
        (markovTokenCond V q)).toMeasure =
      (V.choose 2 : ℝ)⁻¹ * ∑ s : TokenPair V,
        (Real.binEntropy (q s.1.1 : ℝ) + Real.binEntropy (q s.1.2 : ℝ)) / 2 := by
  classical
  set p := singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q) (markovTokenCond V q)
  rw [condEntropyRVReal_pmf_map p (f := fun z ↦ z.1) (g := fun z ↦ z.2.1) measurable_fst
      (measurable_fst.comp measurable_snd), (isCovertSingleLetter_markov V hV q).map_token]
  have hV0' : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner (x : Fin V) :
      (∑ u : Bool, (p.map (fun z ↦ (z.1, z.2.1)) (u, x)).toReal *
        Real.log ((channelOutputPMF (pairStatePMF V hV) (pairTokenChannel V) x).toReal /
          (p.map (fun z ↦ (z.1, z.2.1)) (u, x)).toReal)) =
        (V : ℝ)⁻¹ * Real.binEntropy (q x : ℝ) := by
    have hqx := Set.mem_Icc.mp (q x).2
    rw [Fintype.sum_bool, channelOutputPMF_pairState_pairToken_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, markovJointPMF_UX_apply, markovJointPMF_UX_apply,
      toReal_bernoulliUnitPMF_apply, toReal_bernoulliUnitPMF_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [condEntropy_bool_weighted (inv_ne_zero hV0') (sub_nonneg.mpr hqx.2),
      condEntropy_bool_weighted (inv_ne_zero hV0') hqx.1, ← mul_add,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
  simp_rw [hinner, ← Finset.mul_sum]
  have hch : (2 : ℝ) * (V.choose 2 : ℝ) = (V : ℝ) * ((V - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two V
  have hVm10 : ((V - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : (V.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (choose_two_pos_of_two_le hV).ne'
  rw [← Finset.sum_div, sum_tokenPair_endpoints (fun x : Fin V ↦ Real.binEntropy (q x : ℝ))]
  field_simp [hV0', hVm10, hc0]; rw [mul_assoc, mul_comm (V.choose 2 : ℝ) 2, hch]; ring

/-- Exact expression for `I(U; X) - I(U; S)` of any binary-Markov channel `q`. -/
theorem markov_miUX_sub_miUS_eq (V : ℕ) (hV : 2 ≤ V) (q : Fin V → unitInterval) :
    miUX (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q) (markovTokenCond V q)) -
      miUS (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q) (markovTokenCond V q)) =
      ((V.choose 2 : ℕ) : ℝ)⁻¹ *
        (∑ s : TokenPair V,
          (Real.binEntropy (((q s.1.1 : ℝ) + (q s.1.2 : ℝ)) / 2) -
            (Real.binEntropy (q s.1.1 : ℝ) + Real.binEntropy (q s.1.2 : ℝ)) / 2)) /
        Real.log 2 := by
  rw [miUX_sub_miUS_eq_condEntropy, condEntropy_markov_US, condEntropy_markov_UX, ← mul_sub,
    ← Finset.sum_sub_distrib]

/-- Upper bound `I(U; X) - I(U; S) ≤ ⌊V^2 / 4⌋ / C(V, 2)` for any stochastic binary-Markov `q`. -/
theorem markov_miUX_sub_miUS_le (V : ℕ) (hV : 2 ≤ V) (q : Fin V → unitInterval) :
    miUX (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q) (markovTokenCond V q)) -
      miUS (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q) (markovTokenCond V q)) ≤
      ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) := by
  rw [markov_miUX_sub_miUS_eq]
  have h1 : ∑ s : TokenPair V,
      (Real.binEntropy (((q s.1.1 : ℝ) + (q s.1.2 : ℝ)) / 2) -
        (Real.binEntropy (q s.1.1 : ℝ) + Real.binEntropy (q s.1.2 : ℝ)) / 2) ≤
      ((V ^ 2 / 4 : ℕ) : ℝ) * Real.log 2 := by
    have hsum : ∑ s : TokenPair V,
        (Real.binEntropy (((q s.1.1 : ℝ) + (q s.1.2 : ℝ)) / 2) -
          (Real.binEntropy (q s.1.1 : ℝ) + Real.binEntropy (q s.1.2 : ℝ)) / 2) ≤
        (∑ s : TokenPair V,
          ((1 - (q s.1.1 : ℝ)) * (q s.1.2 : ℝ) + (q s.1.1 : ℝ) * (1 - (q s.1.2 : ℝ)))) *
          Real.log 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ ↦
        binEntropy_midpoint_sub_le_jensenShannon_bool (q s.1.1).2 (q s.1.2).2
    exact hsum.trans (mul_le_mul_of_nonneg_right
      (sum_tokenPair_bool_cut_le V (fun x ↦ (q x : ℝ)) fun x ↦ (q x).2) log_two_pos.le)
  have hch : (0 : ℝ) ≤ ((V.choose 2 : ℕ) : ℝ)⁻¹ := by positivity
  have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hch) log_two_pos.le).trans_eq ?_
  field_simp [hl2]

/-- General chain-rule identity `I(U; X | S) - (I(U; X) - I(U; S)) = I(U; S | X) / log 2`. -/
theorem miUXGivenS_sub_miUX_sub_miUS_eq_condMutualInfo {U X S : Type*} [Fintype U] [Fintype X]
    [Fintype S] [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S] (p : PMF (U × X × S)) :
    miUXGivenS p - (miUX p - miUS p) =
      condMutualInfoRVReal (fun z : U × X × S ↦ z.1) (fun z ↦ z.2.2) (fun z ↦ z.2.1)
        p.toMeasure / Real.log 2 := by
  have hU : Measurable (fun z : U × X × S ↦ z.1) := measurable_fst
  have hX : Measurable (fun z : U × X × S ↦ z.2.1) := measurable_fst.comp measurable_snd
  have hS : Measurable (fun z : U × X × S ↦ z.2.2) := measurable_snd.comp measurable_snd
  let e1 : (U × S) × X ≃ᵐ U × X × S :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1.1, p.2, p.1.2), invFun := fun z ↦ ((z.1, z.2.2), z.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      measurable_toFun := Measurable.of_discrete, measurable_invFun := Measurable.of_discrete }
  have he1 : shannonEntropyRVReal (fun z : U × X × S ↦ ((z.1, z.2.2), z.2.1)) p.toMeasure =
      shannonEntropyReal p.toMeasure := by
    rw [← shannonEntropyRVReal_comp_equiv e1 ((hU.prodMk hS).prodMk hX).aemeasurable,
      show (e1 ∘ fun z : U × X × S ↦ ((z.1, z.2.2), z.2.1)) = id from rfl,
      shannonEntropyRVReal_def, Measure.map_id]
  have he2 : shannonEntropyRVReal (fun z : U × X × S ↦ (z.2.2, z.2.1)) p.toMeasure =
      shannonEntropyRVReal (fun z : U × X × S ↦ (z.2.1, z.2.2)) p.toMeasure :=
    shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hX.prodMk hS).aemeasurable
  have hp : pmfEntropyBase 2 p = shannonEntropyReal p.toMeasure / Real.log 2 := by
    rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, ← shannonEntropyReal_toMeasure,
      Nat.cast_ofNat]
  rw [miUXGivenS_def, miUX_def, miUS_def,
    condMutualInfoRVReal_eq_joint hU.aemeasurable hS.aemeasurable hX.aemeasurable, he1, he2,
    pmfEntropyBase_two_map_eq_rv p (hU.prodMk hX), pmfEntropyBase_two_map_eq_rv p (hX.prodMk hS),
    pmfEntropyBase_two_map_eq_rv p hX, hp]
  ring

/-- For any stochastic binary-Markov channel `q`, `I(U; X | S) = I(U; X) - I(U; S)`. -/
theorem markov_miUXGivenS_eq (V : ℕ) (hV : 2 ≤ V) (q : Fin V → unitInterval) :
    miUXGivenS (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q)
        (markovTokenCond V q)) =
      miUX (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q) (markovTokenCond V q)) -
        miUS (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q)
          (markovTokenCond V q)) := by
  have hsub := miUXGivenS_sub_miUX_sub_miUS_eq_condMutualInfo
    (singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q) (markovTokenCond V q))
  rw [condMutualInfoRVReal_markov_eq_zero, zero_div] at hsub; linarith

private lemma covert_markov_eq_markovJointPMF (V : ℕ) (hV : 2 ≤ V)
    (pUGivenS : DiscreteChannel (TokenPair V) Bool)
    (W : DiscreteChannel (Bool × TokenPair V) (Fin V))
    (hcov : IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) pUGivenS W)
    (hmarkov :
      condMutualInfoRVReal (fun z : Bool × Fin V × TokenPair V ↦ z.1) (fun z ↦ z.2.2)
        (fun z ↦ z.2.1) (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W).toMeasure = 0) :
    ∃ q : Fin V → unitInterval,
      singleLetterJointPMF (pairStatePMF V hV) pUGivenS W =
        singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q) (markovTokenCond V q) := by
  classical
  set p := singleLetterJointPMF (pairStatePMF V hV) pUGivenS W
  have hUX_sum (u : Bool) (x : Fin V) :
      ((p.map fun z ↦ (z.1, z.2.1)) (u, x)).toReal = ∑ s : TokenPair V, (p (u, x, s)).toReal := by
    rw [pmf_triple_map_UX_apply, ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
  have hX_marg (x : Fin V) : ∑ u : Bool, ∑ s : TokenPair V, (p (u, x, s)).toReal = (V : ℝ)⁻¹ := by
    have hmap : (p.map fun z ↦ z.2.1) x = ∑ u : Bool, ∑ s : TokenPair V, p (u, x, s) := by
      simp_rw [← pmf_triple_map_UX_apply]
      rw [show (fun z : Bool × Fin V × TokenPair V ↦ z.2.1) =
        Prod.snd ∘ fun z ↦ (z.1, z.2.1) from rfl, ← PMF.map_comp, PMF.map_apply, tsum_fintype,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single x (fun _ _ hx ↦ by simp [Ne.symm hx]) (by simp)]; simp
    have h2 := congrArg ENNReal.toReal
      (hmap.symm.trans (by rw [hcov.map_token, channelOutputPMF_pairState_pairToken_apply]))
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ p.apply_ne_top _] at h2
    simp_rw [ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _, ENNReal.toReal_inv,
      ENNReal.toReal_natCast] at h2; exact h2
  let qVal : Fin V → ℝ := fun x ↦ (V : ℝ) * ∑ s : TokenPair V, (p (true, x, s)).toReal
  have hV0 : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 (x : Fin V) : 0 ≤ qVal x :=
    mul_nonneg (Nat.cast_nonneg V) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  have hq1 (x : Fin V) : qVal x ≤ 1 := by
    have hsum := hX_marg x; rw [Fintype.sum_bool] at hsum
    have hle : ∑ s : TokenPair V, (p (true, x, s)).toReal ≤ (V : ℝ)⁻¹ := by
      linarith [Finset.sum_nonneg (s := Finset.univ)
        fun s (_ : s ∈ Finset.univ) ↦ ENNReal.toReal_nonneg (a := p (false, x, s))]
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg V)).trans_eq (mul_inv_cancel₀ hV0)
  let q : Fin V → unitInterval := fun x ↦ ⟨qVal x, hq0 x, hq1 x⟩
  refine ⟨q, ?_⟩
  ext ⟨u, x, s⟩
  refine (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top _)
    ((singleLetterJointPMF (pairStatePMF V hV) (markovAuxCond V q)
      (markovTokenCond V q)).apply_ne_top _)).1 ?_
  have hspec := (condMutualInfoRVReal_triple_eq_zero_iff p).1 hmarkov u s x
  rw [hcov.map_token, channelOutputPMF_pairState_pairToken_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, isCovertSingleLetter_iff_map.mp hcov, channelJointPMF_apply,
    hUX_sum] at hspec
  have hUX_eq : ∑ s' : TokenPair V, (p (u, x, s')).toReal =
      (V : ℝ)⁻¹ * (bernoulliUnitPMF (q x) u).toReal := by
    rw [toReal_bernoulliUnitPMF_apply]; cases u
    · have hf : ∑ s' : TokenPair V, (p (false, x, s')).toReal =
          (V : ℝ)⁻¹ - ∑ s' : TokenPair V, (p (true, x, s')).toReal := by
        have hmarg := hX_marg x; rw [Fintype.sum_bool] at hmarg; linarith
      simp only [Bool.false_eq_true, ↓reduceIte, q]; dsimp only [qVal]; rw [hf]; field_simp [hV0]
    · simp only [↓reduceIte, q]; dsimp only [qVal]; field_simp [hV0]
  rw [hUX_eq] at hspec; rw [singleLetterJointPMF_markov_apply, ENNReal.toReal_mul]
  exact mul_right_cancel₀ (inv_ne_zero hV0) (by linarith)

/-- General binary-Markov converse: any covert binary (`U = Bool`) single-letter scheme satisfying
the Markov chain `S — X — U` (`I(U; S | X) = 0`) has rate at most `⌊V^2 / 4⌋ / C(V, 2)` and
satisfies `I(U; X | S) = I(U; X) - I(U; S)`. -/
theorem binary_markov_converse (V : ℕ) (hV : 2 ≤ V)
    (pUGivenS : DiscreteChannel (TokenPair V) Bool)
    (W : DiscreteChannel (Bool × TokenPair V) (Fin V))
    (hcov : IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) pUGivenS W)
    (hmarkov :
      condMutualInfoRVReal (fun z : Bool × Fin V × TokenPair V ↦ z.1) (fun z ↦ z.2.2)
        (fun z ↦ z.2.1) (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W).toMeasure = 0) :
    miUX (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) -
        miUS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) ≤
        ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) ∧
      miUXGivenS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) =
        miUX (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) -
          miUS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) := by
  obtain ⟨q, hq⟩ := covert_markov_eq_markovJointPMF V hV pUGivenS W hcov hmarkov
  rw [hq]; exact ⟨markov_miUX_sub_miUS_le V hV q, markov_miUXGivenS_eq V hV q⟩

private lemma pmf_map_equiv_apply {α β : Type*} (q : PMF α) (e : α ≃ β) (b : β) :
    (q.map e) b = q (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha; simp [show b ≠ e a from fun h ↦ ha (e.symm_apply_eq.mpr h).symm]

private lemma pmfEntropyBase_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF α) (e : α ≃ β) : pmfEntropyBase 2 (q.map e) = pmfEntropyBase 2 q := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_map_of_injective _ e.injective]

/-- Binary-Markov converse for any auxiliary alphabet `U` with `Fintype.card U ≤ 2`. -/
theorem binary_markov_converse_of_card_le_two (V : ℕ) (hV : 2 ≤ V) {U : Type*} [Fintype U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (hU : Fintype.card U ≤ 2)
    (pUGivenS : DiscreteChannel (TokenPair V) U)
    (W : DiscreteChannel (U × TokenPair V) (Fin V))
    (hcov : IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) pUGivenS W)
    (hmarkov :
      condMutualInfoRVReal (fun z : U × Fin V × TokenPair V ↦ z.1) (fun z ↦ z.2.2)
        (fun z ↦ z.2.1) (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W).toMeasure = 0) :
    miUX (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) -
        miUS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) ≤
        ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) ∧
      miUXGivenS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) =
        miUX (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) -
          miUS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) := by
  classical
  set p := singleLetterJointPMF (pairStatePMF V hV) pUGivenS W
  rcases Nat.lt_or_eq_of_le hU with hlt | hcard
  · have _ : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hUX0 : miUX p = 0 := miUX_eq_zero_of_subsingleton p
    have hUS0 : miUS p = 0 := by
      rw [miUS_singleLetter, channelMutualInfo_eq_zero_of_subsingleton_left]
    have hGS0 : miUXGivenS p = 0 := by
      rw [miUXGivenS_def, show p.map (fun z ↦ z.2.2) = (p.map fun z ↦ (z.1, z.2.2)).map Prod.snd
          from by rw [PMF.map_comp]; rfl, show p.map (fun z ↦ (z.2.1, z.2.2)) = p.map Prod.snd
          from rfl]
      simp_rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ Prod.ext (Subsingleton.elim _ _) h)]
      ring
    rw [hUX0, hUS0, hGS0, sub_zero]; exact ⟨by positivity, rfl⟩
  · let e : U ≃ Bool := Fintype.equivOfCardEq (by simpa [Fintype.card_bool] using hcard)
    let pU' : DiscreteChannel (TokenPair V) Bool := fun s ↦ (pUGivenS s).map e
    let W' : DiscreteChannel (Bool × TokenPair V) (Fin V) := fun q ↦ W (e.symm q.1, q.2)
    let eProd : U × Fin V × TokenPair V ≃ Bool × Fin V × TokenPair V :=
      Equiv.prodCongr e (Equiv.refl _)
    let eUX : U × Fin V ≃ Bool × Fin V := Equiv.prodCongr e (Equiv.refl _)
    let eUS : U × TokenPair V ≃ Bool × TokenPair V := Equiv.prodCongr e (Equiv.refl _)
    have hp' : singleLetterJointPMF (pairStatePMF V hV) pU' W' = p.map eProd := by
      ext ⟨b, x, s⟩
      rw [singleLetterJointPMF_apply, pmf_map_equiv_apply, pmf_map_equiv_apply]; dsimp only [p]
      rw [singleLetterJointPMF_apply]; rfl
    have hcov' : IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) pU' W' :=
      isCovertSingleLetter_iff_map.mpr
        (by rw [hp', PMF.map_comp]; exact isCovertSingleLetter_iff_map.mp hcov)
    have hmarkov' : condMutualInfoRVReal (fun z : Bool × Fin V × TokenPair V ↦ z.1)
        (fun z ↦ z.2.2) (fun z ↦ z.2.1)
        (singleLetterJointPMF (pairStatePMF V hV) pU' W').toMeasure = 0 := by
      rw [hp', condMutualInfoRVReal_triple_eq_zero_iff]; intro b s x
      have h0 := (condMutualInfoRVReal_triple_eq_zero_iff p).1 hmarkov (e.symm b) s x
      rw [show (p.map eProd).map (fun z ↦ z.2.1) = p.map fun z ↦ z.2.1 from by
          rw [PMF.map_comp]; rfl, show (p.map eProd).map (fun z ↦ (z.2.2, z.2.1)) =
          p.map fun z ↦ (z.2.2, z.2.1) from by rw [PMF.map_comp]; rfl,
        show (p.map eProd).map (fun z ↦ (z.1, z.2.1)) = (p.map fun z ↦ (z.1, z.2.1)).map eUX
          from by rw [PMF.map_comp, PMF.map_comp]; rfl,
        pmf_map_equiv_apply, pmf_map_equiv_apply]
      exact h0
    have hmain := binary_markov_converse V hV pU' W' hcov' hmarkov'
    rw [hp'] at hmain
    have hmFst : (p.map eProd).map Prod.fst = (p.map Prod.fst).map e := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    have hmX : (p.map eProd).map (fun z ↦ z.2.1) = p.map fun z ↦ z.2.1 := by
      rw [PMF.map_comp]; rfl
    have hmS : (p.map eProd).map (fun z ↦ z.2.2) = p.map fun z ↦ z.2.2 := by
      rw [PMF.map_comp]; rfl
    have hmUX : (p.map eProd).map (fun z ↦ (z.1, z.2.1)) =
        (p.map fun z ↦ (z.1, z.2.1)).map eUX := by rw [PMF.map_comp, PMF.map_comp]; rfl
    have hmUS : (p.map eProd).map (fun z ↦ (z.1, z.2.2)) =
        (p.map fun z ↦ (z.1, z.2.2)).map eUS := by rw [PMF.map_comp, PMF.map_comp]; rfl
    have hmXS : (p.map eProd).map (fun z ↦ (z.2.1, z.2.2)) = p.map fun z ↦ (z.2.1, z.2.2) := by
      rw [PMF.map_comp]; rfl
    simp only [miUX_def, miUS_def, miUXGivenS_def, hmFst, hmX, hmS, hmUX, hmUS, hmXS,
      pmfEntropyBase_map_equiv] at hmain
    rw [miUX_def, miUS_def, miUXGivenS_def]; exact hmain

/-- Combined single-letter binary-token achievability, binary-Markov converse, key-rate identity,
and asymptotic limit `⌊V^2 / 4⌋ / C(V, 2) → 1 / 2`. -/
theorem corollary_5_2_binary_token_singleLetter (V : ℕ) (hV : 2 ≤ V) :
    (∃ (pUGivenS : DiscreteChannel (TokenPair V) Bool)
        (W : DiscreteChannel (Bool × TokenPair V) (Fin V)),
      IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) pUGivenS W ∧
        miUX (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) -
          miUS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) =
          ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) ∧
        miUXGivenS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) =
          ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ)) ∧
    (∀ (pUGivenS : DiscreteChannel (TokenPair V) Bool)
        (W : DiscreteChannel (Bool × TokenPair V) (Fin V)),
      IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) pUGivenS W →
        condMutualInfoRVReal (fun z : Bool × Fin V × TokenPair V ↦ z.1) (fun z ↦ z.2.2)
          (fun z ↦ z.2.1) (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W).toMeasure = 0 →
        miUX (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) -
            miUS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) ≤
            ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) ∧
          miUXGivenS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) =
            miUX (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) -
              miUS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W)) ∧
    Tendsto (fun n : ℕ ↦ ((n ^ 2 / 4 : ℕ) : ℝ) / ((n.choose 2 : ℕ) : ℝ))
      atTop (nhds (1 / 2 : ℝ)) :=
  ⟨⟨binaryAuxCond V, binaryTokenCond V, isCovertSingleLetter_binary V hV,
      binary_miUX_sub_miUS V hV, binary_miUXGivenS V hV⟩,
    fun pUGivenS W hcov hmarkov ↦ binary_markov_converse V hV pUGivenS W hcov hmarkov,
    tendsto_binary_pair_rate⟩

end BinaryMarkovConverse

/-! ### 4. Unconstrained Theorem 1 capacity and errata witnesses -/

section UnconstrainedCapacityAndErrata

private lemma pairTokenChannel_entropy (V : ℕ) (s : TokenPair V) :
    pmfShannonEntropyReal (pairTokenChannel V s) = Real.log 2 := by
  have hne : s.1.1 ≠ s.1.2 := ne_of_lt s.2
  have hinj : Function.Injective (fun b : Bool ↦ if b then s.1.2 else s.1.1) := by
    intro b₁ b₂ hb; cases b₁ <;> cases b₂ <;> simp_all
  rw [pairTokenChannel_def, pmfShannonEntropyReal_map_of_injective _ hinj,
    (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_bool, Nat.cast_ofNat]

private lemma fullReveal_isCovert (V : ℕ) (hV : 2 ≤ V) :
    IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) (pairTokenChannel V)
      (fun p ↦ PMF.pure p.1) := by
  classical
  rw [isCovertSingleLetter_iff]; intro x s
  rw [Finset.sum_eq_single x]
  · simp
  · intro u _ hu; simp [PMF.pure_apply, Ne.symm hu]
  · simp

private lemma fullReveal_miUX_sub_miUS (V : ℕ) (hV : 2 ≤ V) :
    miUX (singleLetterJointPMF (pairStatePMF V hV) (pairTokenChannel V)
        (fun p ↦ PMF.pure p.1)) -
      miUS (singleLetterJointPMF (pairStatePMF V hV) (pairTokenChannel V)
        (fun p ↦ PMF.pure p.1)) = 1 := by
  classical
  set p := singleLetterJointPMF (pairStatePMF V hV) (pairTokenChannel V) (fun p ↦ PMF.pure p.1)
  have hp_eq : p = (channelJointPMF (pairStatePMF V hV) (pairTokenChannel V)).map
      fun z ↦ (z.2, z.2, z.1) := by
    ext ⟨u, x, s⟩
    rw [singleLetterJointPMF_apply, PMF.map_apply, tsum_eq_single (s, x)]
    · by_cases hux : u = x <;> simp [channelJointPMF_apply, PMF.pure_apply, hux, eq_comm]
    · rintro ⟨s', x'⟩ hne; simp [show (u, x, s) ≠ (x', x', s') from fun h ↦ hne (by cases h; rfl)]
  have h12 : p.map (fun z ↦ (z.1, z.2.1)) =
      (channelOutputPMF (pairStatePMF V hV) (pairTokenChannel V)).map fun x ↦ (x, x) := by
    rw [hp_eq, PMF.map_comp, ← map_snd_channelJointPMF (pairStatePMF V hV) (pairTokenChannel V),
      PMF.map_comp]; rfl
  have hUX : miUX p =
      pmfEntropyBase 2 (channelOutputPMF (pairStatePMF V hV) (pairTokenChannel V)) := by
    rw [miUX_def, map_fst_singleLetterJointPMF, (fullReveal_isCovert V hV).map_token, h12]
    simp_rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]
    rw [pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]; ring
  have hUS : miUS p =
      pmfEntropyBase 2 (channelOutputPMF (pairStatePMF V hV) (pairTokenChannel V)) - 1 := by
    rw [miUS_def, map_fst_singleLetterJointPMF, map_fst_snd_snd_singleLetterJointPMF,
      map_snd_snd_singleLetterJointPMF]
    simp_rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]
    rw [pmfShannonEntropyReal_map_of_injective _ Prod.swap_injective,
      pmfShannonEntropyReal_channelJointPMF]
    have hsum : ∑ s : TokenPair V,
        (pairStatePMF V hV s).toReal * pmfShannonEntropyReal (pairTokenChannel V s) =
        Real.log 2 := by
      simp_rw [toReal_pairStatePMF_apply, pairTokenChannel_entropy, Finset.sum_const,
        Finset.card_univ, card_tokenPair, nsmul_eq_mul]
      have hc0 : (V.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (choose_two_pos_of_two_le hV).ne'
      field_simp [hc0]
    rw [hsum, add_div, div_self log_two_pos.ne']; ring
  rw [hUX, hUS]; ring

/-- The unconstrained single-letter capacity of the binary-pair state model equals `1` bit/token
for every `2 ≤ V`. -/
theorem singleLetterCapacity_pairToken (V : ℕ) (hV : 2 ≤ V) :
    singleLetterCapacity (pairStatePMF V hV) (pairTokenChannel V) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [singleLetterCapacity_def]
    refine csSup_le ⟨0, zero_mem_singleLetterFeasibleRates _ _⟩ ?_
    rintro r hr; rw [mem_singleLetterFeasibleRates_iff] at hr
    rcases hr with ⟨U, _, pUGivenS, W, hcov, rfl⟩
    let _ : MeasurableSpace U := ⊤; have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
    set p := singleLetterJointPMF (pairStatePMF V hV) pUGivenS W
    have hU : Measurable (fun z : U × Fin V × TokenPair V ↦ z.1) := measurable_fst
    have hX : Measurable (fun z : U × Fin V × TokenPair V ↦ z.2.1) :=
      measurable_fst.comp measurable_snd
    have hS : Measurable (fun z : U × Fin V × TokenPair V ↦ z.2.2) :=
      measurable_snd.comp measurable_snd
    have h2 : miUXGivenS p ≤
        condEntropyRVReal (fun z : U × Fin V × TokenPair V ↦ z.2.1) (fun z ↦ z.2.2) p.toMeasure /
          Real.log 2 := by
      rw [miUXGivenS_eq_condMutualInfoRVReal,
        condMutualInfoRVReal_comm hU.aemeasurable hX.aemeasurable hS.aemeasurable,
        condMutualInfoRVReal_eq_cond_sub hX.aemeasurable hU.aemeasurable hS.aemeasurable]
      refine div_le_div_of_nonneg_right ?_ log_two_pos.le
      linarith [condEntropyRVReal_nonneg (fun z : U × Fin V × TokenPair V ↦ z.2.1)
        (fun z ↦ (z.1, z.2.2)) p.toMeasure]
    rw [condEntropyRVReal_covert_pairToken V hV hcov, div_self log_two_pos.ne'] at h2
    exact (miUX_sub_miUS_le_miUXGivenS p).trans h2
  · rw [singleLetterCapacity_def]; refine le_csSup (bddAbove_singleLetterFeasibleRates _ _) ?_
    rw [mem_singleLetterFeasibleRates_iff]
    exact ⟨Fin V, inferInstance, pairTokenChannel V, fun p ↦ PMF.pure p.1,
      fullReveal_isCovert V hV, (fullReveal_miUX_sub_miUS V hV).symm⟩

/-- For every `V ≥ 3`, the binary-Markov rate `⌊V^2 / 4⌋ / C(V, 2)` is strictly less than `1`. -/
theorem binary_pair_rate_lt_one {V : ℕ} (hV : 3 ≤ V) :
    ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) < 1 := by
  have hch : 0 < (V.choose 2 : ℝ) := Nat.cast_pos.mpr (choose_two_pos_of_two_le (by omega))
  rw [div_lt_one hch]
  have h4 : V ^ 2 / 4 < V.choose 2 := by
    have h2 : 2 * V.choose 2 = V * (V - 1) := two_mul_choose_two V
    have h4d : 4 * (V ^ 2 / 4) ≤ V ^ 2 := Nat.mul_div_le (V ^ 2) 4
    have hlt : V ^ 2 < 2 * (V * (V - 1)) := by zify [show 1 ≤ V by omega]; nlinarith
    omega
  exact_mod_cast h4

/-- Explicit `V = 3` counterexamples showing that:
1. With `U = Bool` and constant `q _ = 1/2`, `IsCovertSingleLetter` and `S — X — U` hold, yet
   `H_2(U | S) = 1 > 2/3 = ⌊3^2/4⌋ / C(3, 2)`.
2. With `U = Fin 3`, `pUGivenS = pairTokenChannel 3`, and `W (u, s) = PMF.pure u`,
   `IsCovertSingleLetter` holds and `I(U; X) - I(U; S) = 1 > 2/3`, so
   `singleLetterCapacity = 1 > 2/3`. -/
theorem exists_binary_pair_counterexample_unconstrained_and_condEntropy :
    ((3 ^ 2 / 4 : ℕ) : ℝ) / ((Nat.choose 3 2 : ℕ) : ℝ) = (2 / 3 : ℝ) ∧
    (∃ (pUGivenS : DiscreteChannel (TokenPair 3) Bool)
        (W : DiscreteChannel (Bool × TokenPair 3) (Fin 3)),
      IsCovertSingleLetter (pairStatePMF 3 (by decide)) (pairTokenChannel 3) pUGivenS W ∧
        condMutualInfoRVReal (fun z : Bool × Fin 3 × TokenPair 3 ↦ z.1) (fun z ↦ z.2.2)
          (fun z ↦ z.2.1)
          (singleLetterJointPMF (pairStatePMF 3 (by decide)) pUGivenS W).toMeasure = 0 ∧
        condEntropyRVReal (fun z : Bool × Fin 3 × TokenPair 3 ↦ z.1) (fun z ↦ z.2.2)
          (singleLetterJointPMF (pairStatePMF 3 (by decide)) pUGivenS W).toMeasure /
          Real.log 2 = 1 ∧
        ((3 ^ 2 / 4 : ℕ) : ℝ) / ((Nat.choose 3 2 : ℕ) : ℝ) <
          condEntropyRVReal (fun z : Bool × Fin 3 × TokenPair 3 ↦ z.1) (fun z ↦ z.2.2)
            (singleLetterJointPMF (pairStatePMF 3 (by decide)) pUGivenS W).toMeasure /
            Real.log 2) ∧
    (∃ (U : Type) (_ : Fintype U) (pUGivenS : DiscreteChannel (TokenPair 3) U)
        (W : DiscreteChannel (U × TokenPair 3) (Fin 3)),
      IsCovertSingleLetter (pairStatePMF 3 (by decide)) (pairTokenChannel 3) pUGivenS W ∧
        miUX (singleLetterJointPMF (pairStatePMF 3 (by decide)) pUGivenS W) -
          miUS (singleLetterJointPMF (pairStatePMF 3 (by decide)) pUGivenS W) = 1 ∧
        ((3 ^ 2 / 4 : ℕ) : ℝ) / ((Nat.choose 3 2 : ℕ) : ℝ) <
          miUX (singleLetterJointPMF (pairStatePMF 3 (by decide)) pUGivenS W) -
            miUS (singleLetterJointPMF (pairStatePMF 3 (by decide)) pUGivenS W)) ∧
    ((3 ^ 2 / 4 : ℕ) : ℝ) / ((Nat.choose 3 2 : ℕ) : ℝ) <
      singleLetterCapacity (pairStatePMF 3 (by decide)) (pairTokenChannel 3) := by
  have h23lt1 : ((3 ^ 2 / 4 : ℕ) : ℝ) / ((Nat.choose 3 2 : ℕ) : ℝ) < 1 :=
    binary_pair_rate_lt_one (by omega)
  let qHalf : Fin 3 → unitInterval := fun _ ↦ ⟨2⁻¹, by norm_num, by norm_num⟩
  have hcond :
      condEntropyRVReal (fun z : Bool × Fin 3 × TokenPair 3 ↦ z.1) (fun z ↦ z.2.2)
        (singleLetterJointPMF (pairStatePMF 3 (by decide)) (markovAuxCond 3 qHalf)
          (markovTokenCond 3 qHalf)).toMeasure / Real.log 2 = 1 := by
    rw [condEntropy_markov_US 3 (by decide) qHalf]
    simp only [qHalf, show (2⁻¹ + 2⁻¹ : ℝ) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv,
      Finset.sum_const, Finset.card_univ, card_tokenPair, nsmul_eq_mul]
    have hc0 : (Nat.choose 3 2 : ℝ) ≠ 0 := by norm_num
    have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
    field_simp [hc0, hl2]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · refine ⟨markovAuxCond 3 qHalf, markovTokenCond 3 qHalf,
      isCovertSingleLetter_markov 3 (by decide) qHalf,
      condMutualInfoRVReal_markov_eq_zero 3 (by decide) qHalf, hcond, ?_⟩
    rw [hcond]; exact h23lt1
  · refine ⟨Fin 3, inferInstance, pairTokenChannel 3, fun p ↦ PMF.pure p.1,
      fullReveal_isCovert 3 (by decide), fullReveal_miUX_sub_miUS 3 (by decide), ?_⟩
    rw [fullReveal_miUX_sub_miUS]; exact h23lt1
  · rw [singleLetterCapacity_pairToken 3 (by decide)]; exact h23lt1

end UnconstrainedCapacityAndErrata

end Papers.arxiv_2605_16709

end

end
