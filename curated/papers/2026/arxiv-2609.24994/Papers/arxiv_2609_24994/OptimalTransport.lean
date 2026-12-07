module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Sajani Vithana, Atefeh Gilani,
   Lalitha Sankar, Oliver Kosut, Flavio P. Calmon, "Feedback Coding Enables Inference-Time
   Covert Agentic Communication", arXiv:2609.24994 (v1), https://arxiv.org/abs/2609.24994.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Key Generation, Circular Optimal Transport, and Mixture-Laplace Likelihood

This module formalizes Section 4.2.2 (*Key Generation and Optimal Transport*, equations (8)–(10))
and the contaminated mixture-Laplace likelihood of Section 4.2.3 (*Belief Computation and
Encoding*, equation (11)), together with the marginal-preservation property noted in Appendix C
(`Arxiv.tex:1013-1016`), of Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha Sankar, Oliver
Kosut, and Flavio P. Calmon, *"Feedback Coding Enables Inference-Time Covert Agentic
Communication"* (`arXiv:2609.24994v1`).

All results in this module are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `megatheorem` dependencies.

## Main declarations

- **Circular embedding and shift-invariant geodesic cost**:
  `CircleAngle`, `dist_circleAngle_nonneg`, `dist_circleAngle_le_pi`, `tokenAngle`,
  `codewordAngle`, `targetAngle`, `decodedSymbolAngle`, `otCost`, and
  `dist_decodedSymbolAngle_eq_otCost`.
- **Zero-padded context window and 3-block key expansion**:
  `contextWindow`, `contextWindow_nil`, `contextWindow_eq_getElem`,
  `contextWindow_append_singleton`, `OTKey`, `expandDigest`,
  `map_expandDigest_uniformFintype`, `map_keyIndex_expandDigest_id`, and
  `exists_dyadicKeyIndexSampler`.
- **Optimal transport channel synthesis, marginal preservation, and exact circular shift**:
  `optimalOTPlan`, `optimalOTPlan_cost_le`, `planConditionalSampler`,
  `bind_uniform_planConditionalSampler`, `otStegoSampler`, `bind_otStegoSampler_eq_base`,
  `bind_uniformFintype_otStegoSampler_eq_base`, `exactShiftToken`,
  `otCost_exactShiftToken_eq_zero`, `otCost_pos_of_ne_exactShiftToken`, and
  `otStegoSampler_uniformFintype_eq_pure`.
- **Contaminated mixture-Laplace likelihood**:
  `laplaceScale`, `mixtureLaplace`, `symbolLikelihood`, `symbolLikelihood_eq_otCost`,
  `mixtureLaplace_pos`, `symbolLikelihood_pos`, `mixtureLaplace_antitone`, and
  `integral_mixtureLaplace_abs_eq_one`.
-/

public section

namespace Papers.arxiv_2609_24994

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

/-! ### 1. Circular Embedding and Shift-Invariant Geodesic Cost -/

/-- Unit circle parameterized by angle modulo `2π`, equipped with its canonical quotient geodesic
metric `dist` taking values in `[0, π]`. -/
abbrev CircleAngle : Type := AddCircle (2 * Real.pi)

/-- Geodesic angular distance on `CircleAngle` is nonnegative. -/
theorem dist_circleAngle_nonneg (θ₁ θ₂ : CircleAngle) : 0 ≤ dist θ₁ θ₂ :=
  dist_nonneg

/-- Geodesic angular distance on `CircleAngle` never exceeds half the period `π`. -/
theorem dist_circleAngle_le_pi (θ₁ θ₂ : CircleAngle) : dist θ₁ θ₂ ≤ Real.pi := by
  have hp : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hpos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  calc dist θ₁ θ₂
      = ‖θ₁ - θ₂‖ := dist_eq_norm θ₁ θ₂
    _ ≤ |2 * Real.pi| / 2 := AddCircle.norm_le_half_period (2 * Real.pi) hp
    _ = Real.pi := by
        rw [abs_of_pos hpos]
        ring

/-- Geodesic angular distance on `CircleAngle` lies in `[0, π]`. -/
theorem dist_circleAngle_mem_Icc (θ₁ θ₂ : CircleAngle) :
    dist θ₁ θ₂ ∈ Set.Icc 0 Real.pi :=
  ⟨dist_circleAngle_nonneg θ₁ θ₂, dist_circleAngle_le_pi θ₁ θ₂⟩

/-- Circular angle `2π · tok(σ(x)) / V (mod 2π)` assigned to vocabulary token `x` under vocabulary
indexing `tok : X ≃ Fin V` and keyed permutation `σ : Equiv.Perm X`. -/
noncomputable def tokenAngle {X : Type*} {V : ℕ} (tok : X ≃ Fin V) (σ : Equiv.Perm X)
    (x : X) : CircleAngle :=
  ↑((2 * Real.pi * ((tok (σ x) : ℕ) : ℝ)) / (V : ℝ))

/-- Unapplied definitional unfolding of `tokenAngle`. -/
theorem tokenAngle_def {X : Type*} {V : ℕ} (tok : X ≃ Fin V) (σ : Equiv.Perm X) :
    tokenAngle tok σ = fun x ↦ ↑((2 * Real.pi * ((tok (σ x) : ℕ) : ℝ)) / (V : ℝ)) := by
  rfl

/-- Pointwise evaluation of `tokenAngle`. -/
theorem tokenAngle_apply {X : Type*} {V : ℕ} (tok : X ≃ Fin V) (σ : Equiv.Perm X) (x : X) :
    tokenAngle tok σ x = ↑((2 * Real.pi * ((tok (σ x) : ℕ) : ℝ)) / (V : ℝ)) := by
  rfl

/-- Unshifted circular constellation angle `(2π u / p + ϕ) mod 2π` associated with a `p`-ary
codeword symbol `u : Fin p` and phase offset `ϕ : ℝ`. -/
noncomputable def codewordAngle (p : ℕ) (ϕ : ℝ) (u : Fin p) : CircleAngle :=
  ↑((2 * Real.pi * ((u : ℕ) : ℝ)) / (p : ℝ) + ϕ)

/-- Unapplied definitional unfolding of `codewordAngle`. -/
theorem codewordAngle_def (p : ℕ) (ϕ : ℝ) :
    codewordAngle p ϕ = fun u ↦ ↑((2 * Real.pi * ((u : ℕ) : ℝ)) / (p : ℝ) + ϕ) := by
  rfl

/-- Pointwise evaluation of `codewordAngle`. -/
theorem codewordAngle_apply (p : ℕ) (ϕ : ℝ) (u : Fin p) :
    codewordAngle p ϕ u = ↑((2 * Real.pi * ((u : ℕ) : ℝ)) / (p : ℝ) + ϕ) := by
  rfl

/-- Key-shifted circular target angle `(2π u / p + 2π j / r + ϕ) mod 2π` for codeword symbol
`u : Fin p`, first key component `j : Fin r`, and phase offset `ϕ : ℝ`. -/
noncomputable def targetAngle (p r : ℕ) (ϕ : ℝ) (u : Fin p) (j : Fin r) : CircleAngle :=
  ↑((2 * Real.pi * ((u : ℕ) : ℝ)) / (p : ℝ) + (2 * Real.pi * ((j : ℕ) : ℝ)) / (r : ℝ) + ϕ)

/-- Unapplied definitional unfolding of `targetAngle`. -/
theorem targetAngle_def (p r : ℕ) (ϕ : ℝ) (u : Fin p) :
    targetAngle p r ϕ u =
      fun j ↦ ↑((2 * Real.pi * ((u : ℕ) : ℝ)) / (p : ℝ) +
        (2 * Real.pi * ((j : ℕ) : ℝ)) / (r : ℝ) + ϕ) := by
  rfl

/-- Pointwise evaluation of `targetAngle`. -/
theorem targetAngle_apply (p r : ℕ) (ϕ : ℝ) (u : Fin p) (j : Fin r) :
    targetAngle p r ϕ u j =
      ↑((2 * Real.pi * ((u : ℕ) : ℝ)) / (p : ℝ) +
        (2 * Real.pi * ((j : ℕ) : ℝ)) / (r : ℝ) + ϕ) := by
  rfl

/-- Decoder circular statistic `(2π · tok(σ(x)) / V - 2π j / r) mod 2π` removing the key shift
`j : Fin r` from the permuted token angle of `x`. -/
noncomputable def decodedSymbolAngle {X : Type*} {V : ℕ} (r : ℕ) (tok : X ≃ Fin V)
    (j : Fin r) (σ : Equiv.Perm X) (x : X) : CircleAngle :=
  ↑((2 * Real.pi * ((tok (σ x) : ℕ) : ℝ)) / (V : ℝ) -
    (2 * Real.pi * ((j : ℕ) : ℝ)) / (r : ℝ))

/-- Unapplied definitional unfolding of `decodedSymbolAngle`. -/
theorem decodedSymbolAngle_def {X : Type*} {V : ℕ} (r : ℕ) (tok : X ≃ Fin V) (j : Fin r)
    (σ : Equiv.Perm X) :
    decodedSymbolAngle r tok j σ =
      fun x ↦ ↑((2 * Real.pi * ((tok (σ x) : ℕ) : ℝ)) / (V : ℝ) -
        (2 * Real.pi * ((j : ℕ) : ℝ)) / (r : ℝ)) := by
  rfl

/-- Pointwise evaluation of `decodedSymbolAngle`. -/
theorem decodedSymbolAngle_apply {X : Type*} {V : ℕ} (r : ℕ) (tok : X ≃ Fin V) (j : Fin r)
    (σ : Equiv.Perm X) (x : X) :
    decodedSymbolAngle r tok j σ x =
      ↑((2 * Real.pi * ((tok (σ x) : ℕ) : ℝ)) / (V : ℝ) -
        (2 * Real.pi * ((j : ℕ) : ℝ)) / (r : ℝ)) := by
  rfl

/-- Geodesic angular transport cost `Φ(x, j) = d(tokenAngle(x), targetAngle(u, j))` between a
vocabulary token `x : X` and a key-shift index `j : Fin r` for symbol `u : Fin p`. -/
noncomputable def otCost {X : Type*} {V : ℕ} (p r : ℕ) (ϕ : ℝ) (tok : X ≃ Fin V)
    (σ : Equiv.Perm X) (u : Fin p) (q : X × Fin r) : ℝ :=
  dist (tokenAngle tok σ q.1) (targetAngle p r ϕ u q.2)

/-- Unapplied definitional unfolding of `otCost`. -/
theorem otCost_def {X : Type*} {V : ℕ} (p r : ℕ) (ϕ : ℝ) (tok : X ≃ Fin V)
    (σ : Equiv.Perm X) (u : Fin p) :
    otCost p r ϕ tok σ u = fun q ↦ dist (tokenAngle tok σ q.1) (targetAngle p r ϕ u q.2) := by
  rfl

/-- Pointwise evaluation of `otCost`. -/
@[simp]
theorem otCost_apply {X : Type*} {V : ℕ} (p r : ℕ) (ϕ : ℝ) (tok : X ≃ Fin V)
    (σ : Equiv.Perm X) (u : Fin p) (q : X × Fin r) :
    otCost p r ϕ tok σ u q = dist (tokenAngle tok σ q.1) (targetAngle p r ϕ u q.2) := by
  rfl

/-- Every entry of the circular transport cost `otCost` is nonnegative. -/
theorem otCost_nonneg {X : Type*} {V : ℕ} (p r : ℕ) (ϕ : ℝ) (tok : X ≃ Fin V)
    (σ : Equiv.Perm X) (u : Fin p) (q : X × Fin r) :
    0 ≤ otCost p r ϕ tok σ u q := by
  exact dist_circleAngle_nonneg _ _

/-- Every entry of the circular transport cost `otCost` is bounded above by `π`. -/
theorem otCost_le_pi {X : Type*} {V : ℕ} (p r : ℕ) (ϕ : ℝ) (tok : X ≃ Fin V)
    (σ : Equiv.Perm X) (u : Fin p) (q : X × Fin r) :
    otCost p r ϕ tok σ u q ≤ Real.pi := by
  exact dist_circleAngle_le_pi _ _

/-- Shift-invariance of the circular geodesic metric: the distance at the decoder between the
de-rotated symbol statistic `decodedSymbolAngle` and the unshifted constellation angle
`codewordAngle` equals the encoder transport cost `otCost` at `(x, j)`. -/
theorem dist_decodedSymbolAngle_eq_otCost {X : Type*} {V : ℕ} (p r : ℕ) (ϕ : ℝ)
    (tok : X ≃ Fin V) (j : Fin r) (σ : Equiv.Perm X) (x : X) (u : Fin p) :
    dist (decodedSymbolAngle r tok j σ x) (codewordAngle p ϕ u) =
      otCost p r ϕ tok σ u (x, j) := by
  rw [otCost_apply, dist_eq_norm, dist_eq_norm]
  congr 1
  rw [decodedSymbolAngle_apply, codewordAngle_apply, tokenAngle_apply, targetAngle_apply,
    ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
  congr 1
  ring

/-! ### 2. Zero-Padded Context Window and 3-Block Key Expansion -/

/-- Sliding context window of length `h` over a transcript prefix `xs : List X`, left-padded with
`pad` whenever fewer than `h` tokens have been generated and returning the last `h` tokens of `xs`
in chronological order once `h ≤ xs.length`. -/
def contextWindow {X : Type*} (pad : X) (h : ℕ) (xs : List X) : Fin h → X :=
  fun i ↦ if i.1 + xs.length < h then pad else xs.getD (i.1 + xs.length - h) pad

/-- Unapplied definitional unfolding of `contextWindow`. -/
theorem contextWindow_def {X : Type*} (pad : X) (h : ℕ) (xs : List X) :
    contextWindow pad h xs =
      fun i ↦ if i.1 + xs.length < h then pad else xs.getD (i.1 + xs.length - h) pad := by
  rfl

/-- Pointwise evaluation of `contextWindow`. -/
@[simp]
theorem contextWindow_apply {X : Type*} (pad : X) (h : ℕ) (xs : List X) (i : Fin h) :
    contextWindow pad h xs i =
      if i.1 + xs.length < h then pad else xs.getD (i.1 + xs.length - h) pad := by
  rfl

/-- On the empty transcript `[]`, every slot of `contextWindow` equals the padding token `pad`. -/
@[simp]
theorem contextWindow_nil {X : Type*} (pad : X) (h : ℕ) :
    contextWindow pad h [] = fun _ ↦ pad := by
  ext i
  simp [i.2]

/-- Leading slots satisfying `i.1 + xs.length < h` evaluate to `pad`. -/
theorem contextWindow_of_lt {X : Type*} (pad : X) {h : ℕ} (xs : List X) {i : Fin h}
    (hi : i.1 + xs.length < h) :
    contextWindow pad h xs i = pad := by
  simp [hi]

/-- Once `h ≤ xs.length`, `contextWindow` extracts the last `h` tokens `xs[xs.length - h + i]` in
chronological order without using the padding token. -/
theorem contextWindow_eq_getElem {X : Type*} (pad : X) {h : ℕ} (xs : List X)
    (hxs : h ≤ xs.length) (i : Fin h) :
    contextWindow pad h xs i = xs[xs.length - h + i.1]'(by omega) := by
  rw [contextWindow_apply, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)]
  have hidx : i.1 + xs.length - h = xs.length - h + i.1 := by omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

/-- Appending a newly generated token `x` shifts the context window left by one slot and places `x`
in the final slot `h - 1`. -/
theorem contextWindow_append_singleton {X : Type*} (pad : X) {h : ℕ} (xs : List X) (x : X)
    (i : Fin h) :
    contextWindow pad h (xs ++ [x]) i =
      if hi : i.1 + 1 = h then x else contextWindow pad h xs ⟨i.1 + 1, by omega⟩ := by
  by_cases hi : i.1 + 1 = h
  · simp only [hi, ↓reduceDIte, contextWindow_apply, List.length_append, List.length_singleton]
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)]
    have hidx : i.1 + (xs.length + 1) - h = xs.length := by omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl xs.length),
      Nat.sub_self]
    rfl
  · simp only [hi, ↓reduceDIte, contextWindow_apply, List.length_append, List.length_singleton]
    have hsum : i.1 + (xs.length + 1) = (i.1 + 1) + xs.length := by omega
    rw [hsum]
    split_ifs with hlt
    · rfl
    · have hbound : (i.1 + 1) + xs.length - h < xs.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hbound]

/-- Per-token optimal-transport key `k = (k⁽¹⁾, k⁽²⁾) ∈ Fin r × Equiv.Perm X`, combining a uniform
shift index in `Fin r` with a vocabulary permutation in `Equiv.Perm X`. -/
abbrev OTKey (X : Type*) (r : ℕ) : Type _ := Fin r × Equiv.Perm X

/-- Deterministic three-block expansion mapping a partitioned digest `((b₁, b₂), b₃)` to the
per-token side information `((toIdx b₁, toPerm b₂), toRand b₃) : OTKey X r × ℝ`. -/
def expandDigest {X B₁ B₂ B₃ : Type*} {r : ℕ} (toIdx : B₁ → Fin r)
    (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ) (d : (B₁ × B₂) × B₃) :
    OTKey X r × ℝ :=
  ((toIdx d.1.1, toPerm d.1.2), toRand d.2)

/-- Unapplied definitional unfolding of `expandDigest`. -/
theorem expandDigest_def {X B₁ B₂ B₃ : Type*} {r : ℕ} (toIdx : B₁ → Fin r)
    (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ) :
    expandDigest toIdx toPerm toRand = fun d ↦ ((toIdx d.1.1, toPerm d.1.2), toRand d.2) := by
  rfl

/-- Pointwise evaluation of `expandDigest`. -/
@[simp]
theorem expandDigest_apply {X B₁ B₂ B₃ : Type*} {r : ℕ} (toIdx : B₁ → Fin r)
    (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ) (d : (B₁ × B₂) × B₃) :
    expandDigest toIdx toPerm toRand d = ((toIdx d.1.1, toPerm d.1.2), toRand d.2) := by
  rfl

/-- Uniform distribution on a finite product `α × β` factors as the independent product of uniform
distributions on `α` and `β`. -/
private theorem uniformFintype_prod_eq (α β : Type*) [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    PMF.uniformFintype (α × β) = (PMF.uniformFintype α).prod (PMF.uniformFintype β) := by
  ext ⟨a, b⟩
  rw [PMF.uniformFintype_apply, PMF.prod_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

/-- Pushing an independent product `p.prod q` forward along a coordinatewise map `Prod.map f g`
yields the independent product `(p.map f).prod (q.map g)`. -/
private theorem map_prod_map_eq {α₁ α₂ β₁ β₂ : Type*} (p : PMF α₁) (q : PMF α₂)
    (f : α₁ → β₁) (g : α₂ → β₂) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  ext ⟨y₁, y₂⟩
  rw [PMF.map_apply, PMF.prod_apply]
  dsimp only
  rw [PMF.map_apply, PMF.map_apply, _root_.tsum_prod']
  have hterm : ∀ x₁ : α₁, ∀ x₂ : α₂,
      @ite ℝ≥0∞ ((y₁, y₂) = Prod.map f g (x₁, x₂)) (Classical.propDecidable _)
        ((p.prod q) (x₁, x₂)) 0 =
      (@ite ℝ≥0∞ (y₁ = f x₁) (Classical.propDecidable _) (p x₁) 0) *
        (@ite ℝ≥0∞ (y₂ = g x₂) (Classical.propDecidable _) (q x₂) 0) := by
    intro x₁ x₂
    by_cases h₁ : y₁ = f x₁ <;> by_cases h₂ : y₂ = g x₂ <;> simp [Prod.ext_iff, h₁, h₂]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- First-coordinate marginal of an independent product `p.prod q` equals `p`. -/
private theorem map_fst_prod_eq {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  classical
  ext a
  rw [PMF.map_apply, _root_.tsum_prod']
  have hrow : ∀ a' : α,
      (∑' b : β, if a = (a', b).1 then (p.prod q) (a', b) else 0) =
        if a = a' then p a' else 0 := by
    intro a'
    by_cases ha : a = a'
    · simp [ha, ENNReal.tsum_mul_left, q.tsum_coe]
    · simp [ha]
  simp_rw [hrow]
  simp

/-- Second-coordinate marginal of an independent product `p.prod q` equals `q`. -/
private theorem map_snd_prod_eq {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.snd = q := by
  classical
  ext b
  rw [PMF.map_apply, _root_.tsum_prod', _root_.tsum_comm]
  have hcol : ∀ b' : β,
      (∑' a : α, if b = (a, b').2 then (p.prod q) (a, b') else 0) =
        if b = b' then q b' else 0 := by
    intro b'
    by_cases hb : b = b'
    · simp [hb, ENNReal.tsum_mul_right, p.tsum_coe]
    · simp [hb]
  simp_rw [hcol]
  simp

/-- **Exact Block Independence**: under a uniformly distributed 3-block digest on
`(B₁ × B₂) × B₃`, the expanded side information `((k⁽¹⁾, k⁽²⁾), R)` factors into the three
mutually independent block marginals mapped by `toIdx`, `toPerm`, and `toRand`. -/
theorem map_expandDigest_uniformFintype {X B₁ B₂ B₃ : Type*} {r : ℕ}
    [Fintype B₁] [Nonempty B₁] [Fintype B₂] [Nonempty B₂] [Fintype B₃] [Nonempty B₃]
    (toIdx : B₁ → Fin r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ) :
    (PMF.uniformFintype ((B₁ × B₂) × B₃)).map (expandDigest toIdx toPerm toRand) =
      (((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)).prod
        ((PMF.uniformFintype B₃).map toRand) := by
  have hexp : expandDigest toIdx toPerm toRand = Prod.map (Prod.map toIdx toPerm) toRand := rfl
  rw [hexp, uniformFintype_prod_eq (B₁ × B₂) B₃, uniformFintype_prod_eq B₁ B₂,
    map_prod_map_eq, map_prod_map_eq]

/-- Whenever `toIdx` pushes `PMF.uniformFintype B₁` to `PMF.uniformFintype (Fin r)`, the key
marginal induced by `expandDigest` factors as `(PMF.uniformFintype (Fin r)).prod Qperm` and its
first coordinate is `PMF.uniformFintype (Fin r)`. -/
theorem map_fst_expandDigest_uniformFintype_of_map_eq {X B₁ B₂ B₃ : Type*} {r : ℕ} [NeZero r]
    [Fintype B₁] [Nonempty B₁] [Fintype B₂] [Nonempty B₂] [Fintype B₃] [Nonempty B₃]
    {toIdx : B₁ → Fin r} (htoIdx : (PMF.uniformFintype B₁).map toIdx = PMF.uniformFintype (Fin r))
    (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ) :
    ((PMF.uniformFintype ((B₁ × B₂) × B₃)).map (expandDigest toIdx toPerm toRand)).map Prod.fst =
      (PMF.uniformFintype (Fin r)).prod ((PMF.uniformFintype B₂).map toPerm) ∧
    (((PMF.uniformFintype ((B₁ × B₂) × B₃)).map (expandDigest toIdx toPerm toRand)).map
      Prod.fst).map Prod.fst = PMF.uniformFintype (Fin r) := by
  rw [map_expandDigest_uniformFintype, map_fst_prod_eq, htoIdx]
  exact ⟨rfl, map_fst_prod_eq _ _⟩

/-- When `B₁ = Fin r` and `toIdx = id`, the first key coordinate of `expandDigest` under a uniform
digest is `PMF.uniformFintype (Fin r)`. -/
theorem map_keyIndex_expandDigest_id {X B₂ B₃ : Type*} (r : ℕ) [NeZero r]
    [Fintype B₂] [Nonempty B₂] [Fintype B₃] [Nonempty B₃]
    (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ) :
    (((PMF.uniformFintype ((Fin r × B₂) × B₃)).map (expandDigest id toPerm toRand)).map
      Prod.fst).map Prod.fst = PMF.uniformFintype (Fin r) := by
  exact (map_fst_expandDigest_uniformFintype_of_map_eq (PMF.map_id _) toPerm toRand).2

/-- Every bounded-depth uniform binary sampler `f : (Fin k → Bool) → Fin n` pushes
`PMF.uniformFintype (Fin k → Bool)` to `PMF.uniformFintype (Fin n)`. -/
private theorem map_uniformFintype_of_isBoundedUniformSampler {n k : ℕ} [NeZero n]
    {f : (Fin k → Bool) → Fin n} (hf : Computability.IsBoundedUniformSampler n k f) :
    (PMF.uniformFintype (Fin k → Bool)).map f = PMF.uniformFintype (Fin n) := by
  ext x
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_fin]
  have hsum :
      (∑ b : Fin k → Bool,
          @ite ℝ≥0∞ (x = f b) (Classical.propDecidable _)
            (PMF.uniformFintype (Fin k → Bool) b) 0) =
        ((Finset.univ.filter (fun b ↦ f b = x)).card : ℝ≥0∞) * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    have hrew : ∀ b : Fin k → Bool,
        @ite ℝ≥0∞ (x = f b) (Classical.propDecidable _)
          (PMF.uniformFintype (Fin k → Bool) b) 0 =
          if f b = x then ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
      intro b
      by_cases hb : f b = x
      · subst hb
        simp
      · have hne : x ≠ f b := Ne.symm hb
        simp [hb, hne]
    simp_rw [hrew]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hmul : n * (Finset.univ.filter (fun b ↦ f b = x)).card = 2 ^ k := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := (Finset.univ : Finset (Fin k → Bool)))
      (t := (Finset.univ : Finset (Fin n))) (fun b _ ↦ Finset.mem_univ (f b))
    have hconst : ∑ y : Fin n, (Finset.univ.filter (fun b ↦ f b = y)).card =
        n * (Finset.univ.filter (fun b ↦ f b = x)).card := by
      rw [Finset.sum_congr rfl (fun y _ ↦ hf y x), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have h2k : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
    rw [← hconst, ← hpart, h2k]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have h2k0 : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by norm_num))
  have h2ktop : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 ^ k)
  have hcast : (n : ℝ≥0∞) * ((Finset.univ.filter (fun b ↦ f b = x)).card : ℝ≥0∞) =
      ((2 ^ k : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hmul
  calc ((Finset.univ.filter (fun b ↦ f b = x)).card : ℝ≥0∞) * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹
      = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * ((Finset.univ.filter (fun b ↦ f b = x)).card : ℝ≥0∞)) *
          ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 hntop, one_mul]
    _ = (n : ℝ≥0∞)⁻¹ * ((2 ^ k : ℕ) : ℝ≥0∞) * ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by rw [hcast]
    _ = (n : ℝ≥0∞)⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel h2k0 h2ktop, mul_one]

/-- For dyadic radix `r = 2 ^ m`, any `m`-bit bounded uniform sampler `toIdx` induces an exact
uniform first key coordinate `PMF.uniformFintype (Fin (2 ^ m))` under `expandDigest`, and such a
sampler exists for every `m : ℕ`. -/
theorem exists_dyadicKeyIndexSampler (m : ℕ) :
    ∃ toIdx : (Fin m → Bool) → Fin (2 ^ m),
      Computability.IsBoundedUniformSampler (2 ^ m) m toIdx ∧
      (PMF.uniformFintype (Fin m → Bool)).map toIdx = PMF.uniformFintype (Fin (2 ^ m)) := by
  have _ : NeZero (2 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  obtain ⟨toIdx, htoIdx⟩ := Computability.exists_isBoundedUniformSampler_two_pow m
  exact ⟨toIdx, htoIdx, map_uniformFintype_of_isBoundedUniformSampler htoIdx⟩

/-! ### 3. Optimal Transport Channel Synthesis and Exact Marginal Preservation -/

/-- Exact minimum-cost transport plan in `TauCeti.TransportMatrix μ (PMF.uniformFintype (Fin r))`
for circular geodesic cost `otCost p r ϕ tok σ u`. -/
noncomputable def optimalOTPlan {X : Type*} [Fintype X] {V : ℕ} (p r : ℕ) [NeZero r]
    (ϕ : ℝ) (tok : X ≃ Fin V) (μ : PMF X) (u : Fin p) (σ : Equiv.Perm X) :
    TauCeti.TransportMatrix μ (PMF.uniformFintype (Fin r)) :=
  (TauCeti.TransportMatrix.exists_forall_cost_le (otCost p r ϕ tok σ u) μ
    (PMF.uniformFintype (Fin r))).choose

/-- `optimalOTPlan` minimizes total circular geodesic transport cost among all couplings of the
base distribution `μ` with `PMF.uniformFintype (Fin r)`. -/
theorem optimalOTPlan_cost_le {X : Type*} [Fintype X] {V : ℕ} (p r : ℕ) [NeZero r]
    (ϕ : ℝ) (tok : X ≃ Fin V) (μ : PMF X) (u : Fin p) (σ : Equiv.Perm X)
    (B : TauCeti.TransportMatrix μ (PMF.uniformFintype (Fin r))) :
    (optimalOTPlan p r ϕ tok μ u σ).cost (otCost p r ϕ tok σ u) ≤
      B.cost (otCost p r ϕ tok σ u) := by
  exact (TauCeti.TransportMatrix.exists_forall_cost_le (otCost p r ϕ tok σ u) μ
    (PMF.uniformFintype (Fin r))).choose_spec B

/-- Conditional token sampling distribution `x ↦ r · P(x, j)` at key shift `j : Fin r` induced by
any feasible transport plan `P : TauCeti.TransportMatrix μ (PMF.uniformFintype (Fin r))`. -/
noncomputable def planConditionalSampler {X : Type*} [Fintype X] {r : ℕ} [NeZero r]
    {μ : PMF X} (P : TauCeti.TransportMatrix μ (PMF.uniformFintype (Fin r)))
    (j : Fin r) : PMF X :=
  PMF.ofFintype (fun x ↦ (r : ℝ≥0∞) * P x j) (by
    rw [← Finset.mul_sum]
    have hcol : (∑ x : X, P x j) = PMF.uniformFintype (Fin r) j := P.col_sum j
    rw [hcol, PMF.uniformFintype_apply, Fintype.card_fin,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne r)) (ENNReal.natCast_ne_top r)])

/-- Unapplied definitional unfolding of `planConditionalSampler`. -/
theorem planConditionalSampler_def {X : Type*} [Fintype X] {r : ℕ} [NeZero r]
    {μ : PMF X} (P : TauCeti.TransportMatrix μ (PMF.uniformFintype (Fin r))) (j : Fin r) :
    (planConditionalSampler P j : X → ℝ≥0∞) = fun x ↦ (r : ℝ≥0∞) * P x j := by
  rfl

/-- Pointwise evaluation of `planConditionalSampler P j` at `x` in `ℝ≥0∞`. -/
@[simp]
theorem planConditionalSampler_apply {X : Type*} [Fintype X] {r : ℕ} [NeZero r]
    {μ : PMF X} (P : TauCeti.TransportMatrix μ (PMF.uniformFintype (Fin r)))
    (j : Fin r) (x : X) :
    planConditionalSampler P j x = (r : ℝ≥0∞) * P x j := by
  rfl

/-- Real-valued probability mass `(planConditionalSampler P j x).toReal` equals
`r · P.toRealFun (x, j)`. -/
theorem toReal_planConditionalSampler_apply {X : Type*} [Fintype X] {r : ℕ} [NeZero r]
    {μ : PMF X} (P : TauCeti.TransportMatrix μ (PMF.uniformFintype (Fin r)))
    (j : Fin r) (x : X) :
    (planConditionalSampler P j x).toReal = (r : ℝ) * P.toRealFun (x, j) := by
  rw [planConditionalSampler_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    TauCeti.TransportMatrix.toRealFun_apply]

/-- **Exact Marginal Preservation for Arbitrary Transport Plans**: averaging
`planConditionalSampler P` over a uniform shift `j ∼ Unif(Fin r)` recovers the base token
distribution `μ` identically, for every feasible coupling `P` (including both exact optimal
transport plans and Sinkhorn-regularized plans satisfying the marginal constraints). -/
theorem bind_uniform_planConditionalSampler {X : Type*} [Fintype X] {r : ℕ} [NeZero r]
    {μ : PMF X} (P : TauCeti.TransportMatrix μ (PMF.uniformFintype (Fin r))) :
    (PMF.uniformFintype (Fin r)).bind (planConditionalSampler P) = μ := by
  ext x
  rw [PMF.bind_apply, tsum_fintype]
  have hr0 : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hrtop : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top r
  have hterm : ∀ j : Fin r,
      PMF.uniformFintype (Fin r) j * planConditionalSampler P j x = P x j := by
    intro j
    rw [PMF.uniformFintype_apply, Fintype.card_fin, planConditionalSampler_apply, ← mul_assoc,
      ENNReal.inv_mul_cancel hr0 hrtop, one_mul]
  simp_rw [hterm]
  exact P.row_sum x

/-- Averaging any permutation-indexed family of feasible transport plans `P σ` against a key
distribution `(PMF.uniformFintype (Fin r)).prod Qperm` recovers `μ` for every permutation
distribution `Qperm : PMF (Equiv.Perm X)`. -/
theorem bind_prod_planConditionalSampler {X : Type*} [Fintype X] {r : ℕ} [NeZero r]
    {μ : PMF X} (P : Equiv.Perm X → TauCeti.TransportMatrix μ (PMF.uniformFintype (Fin r)))
    (Qperm : PMF (Equiv.Perm X)) :
    ((PMF.uniformFintype (Fin r)).prod Qperm).bind
      (fun k ↦ planConditionalSampler (P k.2) k.1) = μ := by
  ext x
  rw [PMF.bind_apply, _root_.tsum_prod', _root_.tsum_comm]
  have hinner : ∀ σ : Equiv.Perm X,
      (∑' j : Fin r,
        ((PMF.uniformFintype (Fin r)).prod Qperm) (j, σ) * planConditionalSampler (P σ) j x) =
        Qperm σ * μ x := by
    intro σ
    have hcomm : ∀ j : Fin r,
        ((PMF.uniformFintype (Fin r)).prod Qperm) (j, σ) * planConditionalSampler (P σ) j x =
          Qperm σ * (PMF.uniformFintype (Fin r) j * planConditionalSampler (P σ) j x) := by
      intro j
      rw [PMF.prod_apply, mul_comm (PMF.uniformFintype (Fin r) j) (Qperm σ), mul_assoc]
    simp_rw [hcomm]
    rw [ENNReal.tsum_mul_left]
    have hbind :
        (∑' j : Fin r, PMF.uniformFintype (Fin r) j * planConditionalSampler (P σ) j x) =
          ((PMF.uniformFintype (Fin r)).bind (planConditionalSampler (P σ))) x :=
      (PMF.bind_apply _ _ _).symm
    rw [hbind, bind_uniform_planConditionalSampler (P σ)]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, Qperm.tsum_coe, one_mul]

/-- Biased steganographic sampling channel `W_{X | U, K, S}(· | u, k, μ)` obtained by slicing the
exact circular optimal transport plan `optimalOTPlan p r ϕ tok μ u k.2` at key index `k.1`. -/
noncomputable def otStegoSampler {X : Type*} [Fintype X] {V : ℕ} (p r : ℕ) [NeZero r]
    (ϕ : ℝ) (tok : X ≃ Fin V) (u : Fin p) (k : OTKey X r) (μ : PMF X) : PMF X :=
  planConditionalSampler (optimalOTPlan p r ϕ tok μ u k.2) k.1

/-- Unapplied definitional unfolding of `otStegoSampler`. -/
theorem otStegoSampler_def {X : Type*} [Fintype X] {V : ℕ} (p r : ℕ) [NeZero r]
    (ϕ : ℝ) (tok : X ≃ Fin V) (u : Fin p) :
    otStegoSampler p r ϕ tok u =
      fun k μ ↦ planConditionalSampler (optimalOTPlan p r ϕ tok μ u k.2) k.1 := by
  rfl

/-- Evaluation of `otStegoSampler` as a `planConditionalSampler` slice of `optimalOTPlan`. -/
@[simp]
theorem otStegoSampler_apply {X : Type*} [Fintype X] {V : ℕ} (p r : ℕ) [NeZero r]
    (ϕ : ℝ) (tok : X ≃ Fin V) (u : Fin p) (k : OTKey X r) (μ : PMF X) :
    otStegoSampler p r ϕ tok u k μ =
      planConditionalSampler (optimalOTPlan p r ϕ tok μ u k.2) k.1 := by
  rfl

/-- Pointwise mass of `otStegoSampler` at token `x : X`. -/
theorem otStegoSampler_eval {X : Type*} [Fintype X] {V : ℕ} (p r : ℕ) [NeZero r]
    (ϕ : ℝ) (tok : X ≃ Fin V) (u : Fin p) (k : OTKey X r) (μ : PMF X) (x : X) :
    otStegoSampler p r ϕ tok u k μ x = (r : ℝ≥0∞) * optimalOTPlan p r ϕ tok μ u k.2 x k.1 := by
  rfl

/-- **Exact Key-Marginal Identity**: for every symbol `u : Fin p`, base token distribution `μ`,
and arbitrary permutation distribution `Qperm : PMF (Equiv.Perm X)`, marginalizing
`otStegoSampler` over `k ∼ Unif(Fin r) × Qperm` yields `μ` identically (zero single-step
covertness distortion). -/
theorem bind_otStegoSampler_eq_base {X : Type*} [Fintype X] {V : ℕ} (p r : ℕ) [NeZero r]
    (ϕ : ℝ) (tok : X ≃ Fin V) (u : Fin p) (μ : PMF X) (Qperm : PMF (Equiv.Perm X)) :
    ((PMF.uniformFintype (Fin r)).prod Qperm).bind
      (fun k ↦ otStegoSampler p r ϕ tok u k μ) = μ := by
  exact bind_prod_planConditionalSampler (optimalOTPlan p r ϕ tok μ u) Qperm

/-- Marginalizing `otStegoSampler` over a uniformly distributed full key
`k ∼ PMF.uniformFintype (OTKey X r)` recovers the base token distribution `μ` identically. -/
theorem bind_uniformFintype_otStegoSampler_eq_base {X : Type*} [Fintype X] [DecidableEq X]
    {V : ℕ} (p r : ℕ) [NeZero r] (ϕ : ℝ) (tok : X ≃ Fin V) (u : Fin p) (μ : PMF X) :
    (PMF.uniformFintype (OTKey X r)).bind
      (fun k ↦ otStegoSampler p r ϕ tok u k μ) = μ := by
  rw [uniformFintype_prod_eq (Fin r) (Equiv.Perm X)]
  exact bind_otStegoSampler_eq_base p r ϕ tok u μ (PMF.uniformFintype (Equiv.Perm X))

/-- Exact zero-cost target token `k.2⁻¹(tok⁻¹((u · (V / p) + k.1) mod V))` realizing a
deterministic circular shift on the vocabulary when `r = V`, `p ∣ V`, and `ϕ = 0`. -/
def exactShiftToken {X : Type*} {V p : ℕ} [NeZero V] (tok : X ≃ Fin V) (u : Fin p)
    (k : OTKey X V) : X :=
  k.2.symm
    (tok.symm ⟨(u.1 * (V / p) + k.1.1) % V, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne V))⟩)

/-- Unapplied definitional unfolding of `exactShiftToken`. -/
theorem exactShiftToken_def {X : Type*} {V p : ℕ} [NeZero V] (tok : X ≃ Fin V) (u : Fin p) :
    exactShiftToken tok u =
      fun k ↦ k.2.symm
        (tok.symm
          ⟨(u.1 * (V / p) + k.1.1) % V, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne V))⟩) := by
  rfl

/-- Pointwise evaluation of `exactShiftToken`. -/
@[simp]
theorem exactShiftToken_apply {X : Type*} {V p : ℕ} [NeZero V] (tok : X ≃ Fin V) (u : Fin p)
    (k : OTKey X V) :
    exactShiftToken tok u k =
      k.2.symm
        (tok.symm
          ⟨(u.1 * (V / p) + k.1.1) % V, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne V))⟩) := by
  rfl

private theorem coe_add_nat_mul_two_pi (x : ℝ) :
    ∀ q : ℕ, (↑(x + (q : ℝ) * (2 * Real.pi)) : CircleAngle) = ↑x
  | 0 => by simp
  | q + 1 => by
      have hsplit : x + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [hsplit, AddCircle.coe_add_period]
      exact coe_add_nat_mul_two_pi x q

private theorem tokenAngle_exactShiftToken {X : Type*} {V p : ℕ} [NeZero V]
    (hdvd : p ∣ V) (tok : X ≃ Fin V) (u : Fin p) (k : OTKey X V) :
    tokenAngle tok k.2 (exactShiftToken tok u k) = targetAngle p V 0 u k.1 := by
  rw [tokenAngle_apply, exactShiftToken_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    targetAngle_apply]
  let m : ℕ := u.1 * (V / p) + k.1.1
  let q : ℕ := m / V
  have hV0 : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne V)
  have hdiv_mod :
      (V : ℝ) * (q : ℝ) + ((m % V : ℕ) : ℝ) = (u.1 : ℝ) * ((V / p : ℕ) : ℝ) + (k.1.1 : ℝ) := by
    exact_mod_cast Nat.div_add_mod m V
  have hdvd_real : (p : ℝ) * ((V / p : ℕ) : ℝ) = (V : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hquot0 : ((V / p : ℕ) : ℝ) ≠ 0 := fun h0 ↦
    hV0 (by rw [← hdvd_real, h0, mul_zero])
  rw [← coe_add_nat_mul_two_pi ((2 * Real.pi * ((m % V : ℕ) : ℝ)) / (V : ℝ)) q]
  congr 1
  calc (2 * Real.pi * ((m % V : ℕ) : ℝ)) / (V : ℝ) + (q : ℝ) * (2 * Real.pi)
      = (2 * Real.pi * ((V : ℝ) * (q : ℝ) + ((m % V : ℕ) : ℝ))) / (V : ℝ) := by
          field_simp [hV0]
          ring
    _ = (2 * Real.pi * ((u.1 : ℝ) * ((V / p : ℕ) : ℝ) + (k.1.1 : ℝ))) / (V : ℝ) := by
          rw [hdiv_mod]
    _ = (2 * Real.pi * (u.1 : ℝ) * ((V / p : ℕ) : ℝ)) / (V : ℝ) +
          (2 * Real.pi * (k.1.1 : ℝ)) / (V : ℝ) := by
          ring
    _ = (2 * Real.pi * (u.1 : ℝ) * ((V / p : ℕ) : ℝ)) / ((p : ℝ) * ((V / p : ℕ) : ℝ)) +
          (2 * Real.pi * (k.1.1 : ℝ)) / (V : ℝ) := by
          rw [hdvd_real]
    _ = (2 * Real.pi * ((u : ℕ) : ℝ)) / (p : ℝ) +
          (2 * Real.pi * ((k.1 : ℕ) : ℝ)) / (V : ℝ) + 0 := by
          rw [mul_div_mul_right _ _ hquot0, add_zero]

/-- When `r = V`, `p ∣ V`, and `ϕ = 0`, `exactShiftToken` achieves zero circular geodesic
transport cost for `(u, k)`. -/
theorem otCost_exactShiftToken_eq_zero {X : Type*} {V p : ℕ} [NeZero V]
    (hdvd : p ∣ V) (tok : X ≃ Fin V) (u : Fin p) (k : OTKey X V) :
    otCost p V 0 tok k.2 u (exactShiftToken tok u k, k.1) = 0 := by
  rw [otCost_apply, tokenAngle_exactShiftToken hdvd tok u k, dist_self]

private theorem tokenAngle_injective {X : Type*} {V : ℕ} [NeZero V]
    (tok : X ≃ Fin V) (σ : Equiv.Perm X) :
    Function.Injective (tokenAngle tok σ) := by
  intro x y hxy
  rw [tokenAngle_apply, tokenAngle_apply] at hxy
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne V))
  let _ : Fact (0 < 2 * Real.pi) := ⟨h2pi_pos⟩
  have hmem : ∀ i : Fin V,
      (2 * Real.pi * ((i : ℕ) : ℝ)) / (V : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by
    intro i
    rw [zero_add, Set.mem_Ico]
    refine ⟨div_nonneg (mul_nonneg h2pi_pos.le (Nat.cast_nonneg _)) hV_pos.le, ?_⟩
    rw [div_lt_iff₀ hV_pos]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr i.2) h2pi_pos
  have hreal :
      (2 * Real.pi * ((tok (σ x) : ℕ) : ℝ)) / (V : ℝ) =
        (2 * Real.pi * ((tok (σ y) : ℕ) : ℝ)) / (V : ℝ) :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem (tok (σ x))) (hmem (tok (σ y)))).mp hxy
  have hmul : 2 * Real.pi * ((tok (σ x) : ℕ) : ℝ) = 2 * Real.pi * ((tok (σ y) : ℕ) : ℝ) :=
    (div_left_inj₀ hV_pos.ne').mp hreal
  have hcast : ((tok (σ x) : ℕ) : ℝ) = ((tok (σ y) : ℕ) : ℝ) :=
    mul_left_cancel₀ h2pi_pos.ne' hmul
  exact σ.injective (tok.injective (Fin.ext (Nat.cast_injective hcast)))

/-- When `r = V`, `p ∣ V`, and `ϕ = 0`, every token `x ≠ exactShiftToken tok u k` incurs strictly
positive circular geodesic transport cost. -/
theorem otCost_pos_of_ne_exactShiftToken {X : Type*} {V p : ℕ} [NeZero V]
    (hdvd : p ∣ V) (tok : X ≃ Fin V) (u : Fin p) (k : OTKey X V) {x : X}
    (hx : x ≠ exactShiftToken tok u k) :
    0 < otCost p V 0 tok k.2 u (x, k.1) := by
  rw [otCost_apply, ← tokenAngle_exactShiftToken hdvd tok u k, dist_pos]
  exact fun heq ↦ hx (tokenAngle_injective tok k.2 heq)

private def exactShiftEquiv {X : Type*} {V p : ℕ} [NeZero V]
    (tok : X ≃ Fin V) (u : Fin p) (σ : Equiv.Perm X) : Fin V ≃ X :=
  let c : Fin V := ⟨(u.1 * (V / p)) % V, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne V))⟩
  ((Equiv.addLeft c).trans tok.symm).trans σ.symm

private theorem exactShiftEquiv_apply {X : Type*} {V p : ℕ} [NeZero V]
    (tok : X ≃ Fin V) (u : Fin p) (σ : Equiv.Perm X) (j : Fin V) :
    exactShiftEquiv tok u σ j = exactShiftToken tok u (j, σ) := by
  dsimp [exactShiftEquiv, exactShiftToken]
  congr 2
  ext
  simp [Fin.val_add, Nat.mod_add_mod]

private noncomputable def exactShiftPlan {X : Type*} [Fintype X] [Nonempty X]
    {V p : ℕ} [NeZero V] (tok : X ≃ Fin V) (u : Fin p) (σ : Equiv.Perm X) :
    TauCeti.TransportMatrix (PMF.uniformFintype X) (PMF.uniformFintype (Fin V)) where
  matrix x j := if (exactShiftEquiv tok u σ).symm x = j then (V : ℝ≥0∞)⁻¹ else 0
  row_sum x := by
    simp [PMF.uniformFintype_apply, Fintype.card_congr tok]
  col_sum j := by
    rw [Equiv.sum_comp (exactShiftEquiv tok u σ).symm
      (fun i ↦ if i = j then (V : ℝ≥0∞)⁻¹ else 0)]
    simp [PMF.uniformFintype_apply]

/-- **Deterministic Circular-Shift Optimal Transport**: on a uniform base vocabulary distribution
`PMF.uniformFintype X`, when the key shift radix satisfies `r = V`, `p ∣ V`, and `ϕ = 0`, the
exact optimal-transport stegotext channel concentrates all mass on the unique zero-cost token
`exactShiftToken tok u k`. -/
theorem otStegoSampler_uniformFintype_eq_pure {X : Type*} [Fintype X] [Nonempty X]
    {V p : ℕ} [NeZero V] (hdvd : p ∣ V) (tok : X ≃ Fin V) (u : Fin p) (k : OTKey X V) :
    otStegoSampler p V 0 tok u k (PMF.uniformFintype X) =
      PMF.pure (exactShiftToken tok u k) := by
  let B := exactShiftPlan tok u k.2
  let P := optimalOTPlan p V 0 tok (PMF.uniformFintype X) u k.2
  have hB_cost : B.cost (otCost p V 0 tok k.2 u) = 0 := by
    rw [TauCeti.TransportMatrix.cost_def]
    refine Finset.sum_eq_zero fun ⟨x, j⟩ _ ↦ ?_
    by_cases hxj : (exactShiftEquiv tok u k.2).symm x = j
    · have hx : x = exactShiftToken tok u (j, k.2) := by
        rw [← exactShiftEquiv_apply, ← hxj, Equiv.apply_symm_apply]
      rw [hx, otCost_exactShiftToken_eq_zero hdvd tok u (j, k.2), zero_mul]
    · have hB0 : B.toRealFun (x, j) = 0 := by
        rw [TauCeti.TransportMatrix.toRealFun_apply]
        change (if (exactShiftEquiv tok u k.2).symm x = j then (V : ℝ≥0∞)⁻¹ else 0).toReal = 0
        simp [hxj]
      rw [hB0, mul_zero]
  have hP_le : P.cost (otCost p V 0 tok k.2 u) ≤ 0 :=
    (optimalOTPlan_cost_le p V 0 tok (PMF.uniformFintype X) u k.2 B).trans_eq hB_cost
  have hP_nonneg : 0 ≤ P.cost (otCost p V 0 tok k.2 u) := by
    rw [TauCeti.TransportMatrix.cost_def]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (otCost_nonneg p V 0 tok k.2 u q)
      (P.toRealFun_nonneg q)
  have hsum_zero : ∑ q : X × Fin V, otCost p V 0 tok k.2 u q * P.toRealFun q = 0 := by
    rw [← TauCeti.TransportMatrix.cost_def]
    exact le_antisymm hP_le hP_nonneg
  have hterm_zero : ∀ x : X, otCost p V 0 tok k.2 u (x, k.1) * P.toRealFun (x, k.1) = 0 := by
    intro x
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
      mul_nonneg (otCost_nonneg p V 0 tok k.2 u q) (P.toRealFun_nonneg q)).mp hsum_zero
      (x, k.1) (Finset.mem_univ _)
  have hP_zero : ∀ x : X, x ≠ exactShiftToken tok u k → P x k.1 = 0 := by
    intro x hx
    have hcost_pos : 0 < otCost p V 0 tok k.2 u (x, k.1) :=
      otCost_pos_of_ne_exactShiftToken hdvd tok u k hx
    have hreal0 : (P x k.1).toReal = 0 :=
      (P.toRealFun_apply (x, k.1)).symm.trans
        ((mul_eq_zero.mp (hterm_zero x)).resolve_left hcost_pos.ne')
    exact ((ENNReal.toReal_eq_zero_iff (P x k.1)).mp hreal0).resolve_right (P.apply_ne_top x k.1)
  have hP_diag : P (exactShiftToken tok u k) k.1 = (V : ℝ≥0∞)⁻¹ := by
    calc P (exactShiftToken tok u k) k.1
        = ∑ x : X, P x k.1 :=
            (Finset.sum_eq_single (exactShiftToken tok u k) (fun x _ hx ↦ hP_zero x hx)
              (fun h ↦ absurd (Finset.mem_univ _) h)).symm
      _ = PMF.uniformFintype (Fin V) k.1 := P.col_sum k.1
      _ = (V : ℝ≥0∞)⁻¹ := by rw [PMF.uniformFintype_apply, Fintype.card_fin]
  have hV0 : (V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne V)
  have hVtop : (V : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top V
  ext x
  rw [otStegoSampler_eval]
  by_cases hx : x = exactShiftToken tok u k
  · subst hx
    rw [hP_diag, PMF.pure_apply_self, ENNReal.mul_inv_cancel hV0 hVtop]
  · classical rw [hP_zero x hx, mul_zero, PMF.pure_apply_of_ne _ _ hx]

/-! ### 4. Contaminated Mixture-Laplace Likelihood -/

/-- Circular Laplace scale parameter `b = π / (p √2)` for a `p`-ary constellation. -/
noncomputable def laplaceScale (p : ℕ) : ℝ :=
  Real.pi / ((p : ℝ) * Real.sqrt 2)

/-- Definitional unfolding of `laplaceScale`. -/
theorem laplaceScale_def (p : ℕ) :
    laplaceScale p = Real.pi / ((p : ℝ) * Real.sqrt 2) := by
  rfl

/-- For every positive alphabet size `0 < p`, `laplaceScale p` is strictly positive. -/
theorem laplaceScale_pos {p : ℕ} (hp : 0 < p) : 0 < laplaceScale p := by
  exact div_pos Real.pi_pos (mul_pos (Nat.cast_pos.mpr hp) (Real.sqrt_pos.mpr two_pos))

private theorem one_sub_exp_neg_pi_div_laplaceScale_pos {p : ℕ} (hp : 0 < p) :
    0 < 1 - Real.exp (-Real.pi / laplaceScale p) := by
  have hb : 0 < laplaceScale p := laplaceScale_pos hp
  have hneg : -Real.pi / laplaceScale p < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hb
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)

/-- Truncated circular Laplace density mixed with a uniform outlier floor on `[-π, π]`,
evaluated at nonnegative angular discrepancy `δ : ℝ`:
`f(δ) = ((1 - ε) / (2 b (1 - exp(-π / b)))) · exp(-δ / b) + ε / (2π)`. -/
noncomputable def mixtureLaplace (p : ℕ) (ε δ : ℝ) : ℝ :=
  (1 - ε) / (2 * laplaceScale p * (1 - Real.exp (-Real.pi / laplaceScale p))) *
    Real.exp (-δ / laplaceScale p) + ε / (2 * Real.pi)

/-- Definitional unfolding of `mixtureLaplace`. -/
theorem mixtureLaplace_def (p : ℕ) (ε δ : ℝ) :
    mixtureLaplace p ε δ =
      (1 - ε) / (2 * laplaceScale p * (1 - Real.exp (-Real.pi / laplaceScale p))) *
        Real.exp (-δ / laplaceScale p) + ε / (2 * Real.pi) := by
  rfl

/-- Per-token Bayesian symbol likelihood `ℓ(u) = f(d(Ĉ, codewordAngle(u)))` evaluated by the
decoder upon observing token `x : X` under key `k : OTKey X r`. -/
noncomputable def symbolLikelihood {X : Type*} {V : ℕ} (p r : ℕ) (ϕ ε : ℝ)
    (tok : X ≃ Fin V) (k : OTKey X r) (x : X) (u : Fin p) : ℝ :=
  mixtureLaplace p ε (dist (decodedSymbolAngle r tok k.1 k.2 x) (codewordAngle p ϕ u))

/-- Unapplied definitional unfolding of `symbolLikelihood`. -/
theorem symbolLikelihood_def {X : Type*} {V : ℕ} (p r : ℕ) (ϕ ε : ℝ)
    (tok : X ≃ Fin V) (k : OTKey X r) (x : X) :
    symbolLikelihood p r ϕ ε tok k x =
      fun u ↦ mixtureLaplace p ε (dist (decodedSymbolAngle r tok k.1 k.2 x)
        (codewordAngle p ϕ u)) := by
  rfl

/-- Pointwise evaluation of `symbolLikelihood`. -/
@[simp]
theorem symbolLikelihood_apply {X : Type*} {V : ℕ} (p r : ℕ) (ϕ ε : ℝ)
    (tok : X ≃ Fin V) (k : OTKey X r) (x : X) (u : Fin p) :
    symbolLikelihood p r ϕ ε tok k x u =
      mixtureLaplace p ε (dist (decodedSymbolAngle r tok k.1 k.2 x) (codewordAngle p ϕ u)) := by
  rfl

/-- By shift-invariance of geodesic distance on `CircleAngle`, the decoder likelihood
`symbolLikelihood` evaluates `mixtureLaplace` directly at the encoder transport cost `otCost`. -/
theorem symbolLikelihood_eq_otCost {X : Type*} {V : ℕ} (p r : ℕ) (ϕ ε : ℝ)
    (tok : X ≃ Fin V) (k : OTKey X r) (x : X) (u : Fin p) :
    symbolLikelihood p r ϕ ε tok k x u =
      mixtureLaplace p ε (otCost p r ϕ tok k.2 u (x, k.1)) := by
  rw [symbolLikelihood_apply, dist_decodedSymbolAngle_eq_otCost]

/-- For `0 < p` and contamination parameter `ε ∈ [0, 1)`, `mixtureLaplace p ε δ` is strictly
positive at every discrepancy `δ : ℝ` (preventing posterior collapse). -/
theorem mixtureLaplace_pos {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (δ : ℝ) : 0 < mixtureLaplace p ε δ := by
  rw [mixtureLaplace_def]
  have hb : 0 < laplaceScale p := laplaceScale_pos hp
  have h1e : 0 < 1 - Real.exp (-Real.pi / laplaceScale p) :=
    one_sub_exp_neg_pi_div_laplaceScale_pos hp
  have hdenom : 0 < 2 * laplaceScale p * (1 - Real.exp (-Real.pi / laplaceScale p)) :=
    mul_pos (mul_pos two_pos hb) h1e
  have hleft :
      0 < (1 - ε) / (2 * laplaceScale p * (1 - Real.exp (-Real.pi / laplaceScale p))) *
        Real.exp (-δ / laplaceScale p) :=
    mul_pos (div_pos (sub_pos.mpr hε1) hdenom) (Real.exp_pos _)
  have hright : 0 ≤ ε / (2 * Real.pi) :=
    div_nonneg hε0 (mul_pos two_pos Real.pi_pos).le
  exact add_pos_of_pos_of_nonneg hleft hright

/-- Every candidate symbol `u : Fin p` has strictly positive likelihood `symbolLikelihood > 0`
whenever `0 < p` and `ε ∈ [0, 1)`. -/
theorem symbolLikelihood_pos {X : Type*} {V p r : ℕ} (hp : 0 < p) {ϕ ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (tok : X ≃ Fin V) (k : OTKey X r) (x : X) (u : Fin p) :
    0 < symbolLikelihood p r ϕ ε tok k x u := by
  exact mixtureLaplace_pos hp hε0 hε1 _

/-- For `0 < p` and `ε ≤ 1`, `mixtureLaplace p ε` is antitone (nonincreasing) in the angular
discrepancy `δ`, assigning higher likelihood to closer constellation points. -/
theorem mixtureLaplace_antitone {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε1 : ε ≤ 1) :
    Antitone (mixtureLaplace p ε) := by
  intro δ₁ δ₂ hδ
  rw [mixtureLaplace_def, mixtureLaplace_def]
  have hb : 0 < laplaceScale p := laplaceScale_pos hp
  have h1e : 0 < 1 - Real.exp (-Real.pi / laplaceScale p) :=
    one_sub_exp_neg_pi_div_laplaceScale_pos hp
  have hcoef :
      0 ≤ (1 - ε) / (2 * laplaceScale p * (1 - Real.exp (-Real.pi / laplaceScale p))) :=
    div_nonneg (sub_nonneg.mpr hε1) (mul_pos (mul_pos two_pos hb) h1e).le
  have hexp : Real.exp (-δ₂ / laplaceScale p) ≤ Real.exp (-δ₁ / laplaceScale p) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hδ) hb.le)
  exact add_le_add_left (mul_le_mul_of_nonneg_left hexp hcoef) _

private theorem continuous_exp_neg_div (b : ℝ) : Continuous (fun θ : ℝ ↦ Real.exp (-θ / b)) :=
  Real.continuous_exp.comp (continuous_id.neg.div_const b)

private theorem integral_exp_neg_div_Icc_zero_pi {b : ℝ} (hb : 0 < b) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.exp (-θ / b)) = b * (1 - Real.exp (-Real.pi / b)) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ -b * Real.exp (-t / b)) (Real.exp (-θ / b)) θ := by
    intro θ _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -t / b) (-1 / b) θ := by
      simpa using ((hasDerivAt_id θ).neg).div_const b
    have hd2 : HasDerivAt (fun t : ℝ ↦ -b * Real.exp (-t / b))
        (-b * (Real.exp (-θ / b) * (-1 / b))) θ :=
      ((Real.hasDerivAt_exp (-θ / b)).comp θ hd1).const_mul (-b)
    convert hd2 using 1
    field_simp [hb0]
  have hint : IntervalIntegrable (fun θ ↦ Real.exp (-θ / b)) MeasureTheory.volume 0 Real.pi :=
    (continuous_exp_neg_div b).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

private theorem integral_mixtureLaplace_half {p : ℕ} (hp : 0 < p) (ε : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, mixtureLaplace p ε θ) = 1 / 2 := by
  have hb : 0 < laplaceScale p := laplaceScale_pos hp
  have h1e : 0 < 1 - Real.exp (-Real.pi / laplaceScale p) :=
    one_sub_exp_neg_pi_div_laplaceScale_pos hp
  let b : ℝ := laplaceScale p
  let e : ℝ := 1 - Real.exp (-Real.pi / laplaceScale p)
  have hb0 : b ≠ 0 := hb.ne'
  have he0 : e ≠ 0 := h1e.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  let c : ℝ := (1 - ε) / (2 * b * e)
  have hfun : (fun θ ↦ mixtureLaplace p ε θ) =
      fun θ ↦ c * Real.exp (-θ / laplaceScale p) + ε / (2 * Real.pi) := rfl
  have hint1 : IntervalIntegrable (fun θ ↦ c * Real.exp (-θ / laplaceScale p))
      MeasureTheory.volume 0 Real.pi :=
    (continuous_const.mul (continuous_exp_neg_div (laplaceScale p))).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ ε / (2 * Real.pi))
      MeasureTheory.volume 0 Real.pi :=
    intervalIntegrable_const
  rw [hfun, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    integral_exp_neg_div_Icc_zero_pi hb, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  change (1 - ε) / (2 * b * e) * (b * e) + Real.pi * (ε / (2 * Real.pi)) = 1 / 2
  field_simp [hb0, he0, hpi0]
  ring

/-- **Normalized Circular Density**: for every `0 < p` and `ε : ℝ`, the mixture-Laplace density
`θ ↦ mixtureLaplace p ε |θ|` integrates to `1` over the full period `[-π, π]`. -/
theorem integral_mixtureLaplace_abs_eq_one {p : ℕ} (hp : 0 < p) (ε : ℝ) :
    ∫ θ in -Real.pi..Real.pi, mixtureLaplace p ε |θ| = 1 := by
  have hcont_inner : Continuous (mixtureLaplace p ε) := by
    unfold mixtureLaplace
    exact (continuous_const.mul (continuous_exp_neg_div (laplaceScale p))).add continuous_const
  have hcont : Continuous (fun θ : ℝ ↦ mixtureLaplace p ε |θ|) :=
    hcont_inner.comp continuous_abs
  have hint_left : IntervalIntegrable (fun θ ↦ mixtureLaplace p ε |θ|)
      MeasureTheory.volume (-Real.pi) 0 :=
    hcont.intervalIntegrable (-Real.pi) 0
  have hint_right : IntervalIntegrable (fun θ ↦ mixtureLaplace p ε |θ|)
      MeasureTheory.volume 0 Real.pi :=
    hcont.intervalIntegrable 0 Real.pi
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hright : (∫ θ in (0 : ℝ)..Real.pi, mixtureLaplace p ε |θ|) =
      ∫ θ in (0 : ℝ)..Real.pi, mixtureLaplace p ε θ := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [abs_of_nonneg hθ.1]
  have hleft : (∫ θ in -Real.pi..(0 : ℝ), mixtureLaplace p ε |θ|) =
      ∫ θ in (0 : ℝ)..Real.pi, mixtureLaplace p ε θ := by
    have hneg := intervalIntegral.integral_comp_neg (fun θ ↦ mixtureLaplace p ε |θ|)
      (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at hneg
    exact hneg.trans hright
  rw [hleft, hright, integral_mixtureLaplace_half hp ε]
  norm_num

end Papers.arxiv_2609_24994
