

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terry Lyons, Andrew D. McLeod, "Higher
   Order Lipschitz Sandwich Theorems", arXiv:2404.06849, https://arxiv.org/abs/2404.06849.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06849.CounterexamplesAndCovering
public import Papers.arxiv_2404_06849.LipschitzPatching
public import Papers.arxiv_2404_06849.PointwiseSandwich
public import Papers.arxiv_2404_06849.SinglePointSandwich

/-!
# The Lipschitz Sandwich Theorem, Compact-Set Corollary, and Explicit Euclidean Examples

This module assembles the Section 10 proof of the main Lipschitz Sandwich Theorem from the
Single-Point Lipschitz Sandwich Theorem (`SinglePointSandwich.lean`) and the local-to-global
patching lemma (`LipschitzPatching.lean`), together with its self-cover and single-jet
specializations, the Abstract coinciding-jet theorem on `δ`-fattenings, the compact-set finite
sampling corollary stated via Mathlib's `Metric.coveringNumber`, explicit Euclidean unit-cube
`[0, 1]^d` approximation theorems equipped with the Hilbert tensor-power norm, and a concrete
joint-hypothesis non-vacuity witness on `[0, 1]^2`.

Neither completeness of `V` or `W` nor closedness/nonemptiness of `S` or `B` is required in the
main theorem; the reduction `ε ≤ K₀` from Section 10 is baked directly into the universal constants
via `min ε K₀`.

## Main declarations

- `SteinJet.sandwichDelta0`, `SteinJet.sandwichEps0`: universal constants
  `δ₀(ε, K₀, γ, η, k, q)` and `ε₀(ε, K₀, γ, η, k, q)` independent of `V, W, ν, S, B, ψ, φ`, with
  `sandwichDelta0_def`, `sandwichEps0_def`, `sandwichDelta0_pos`, `sandwichDelta0_le_half`,
  `sandwichDelta0_le_one`, `sandwichEps0_pos`, and `sandwichEps0_le_half_theta_mul`.
- `SteinJet.lipschitz_sandwich_of_constants`, `SteinJet.lipschitz_sandwich`: explicit-constant and
  existential quantifier-ordered forms of the main Lipschitz Sandwich Theorem.
- `SteinJet.lipschitz_sandwich_self`: self-cover specialization `B = S`.
- `SteinJet.lipschitz_sandwich_zero_right`: single-jet specialization at `φ = 0`.
- `SteinJet.lipschitz_sandwich_abstract_coincide`: Abstract/Introduction coinciding-jet theorem on
  the `δ`-fattening `S ∩ ⋃ z ∈ B, Metric.closedBall z δ`.
- `SteinJet.lipschitz_sandwich_compact`, `SteinJet.lipschitz_sandwich_compact_zero_right`:
  compact-set finite sampling corollary and its `φ = 0` specialization.
- `SteinJet.lipschitz_sandwich_unitCube_explicit`,
  `SteinJet.pointwise_lipschitz_sandwich_unitCube_explicit`: explicit Euclidean `[0, 1]^d`
  approximations with Hilbert tensor-power norms and explicit ceiling cardinality bounds.
- `SteinJet.lipschitz_sandwich_unitCube_witness`: concrete nontrivial pair of distinct
  `Lip(2, [0, 1]^2, ℝ)` jets verifying joint non-vacuity on the paper's intended Euclidean domain.

## Source correspondence

- `main.tex`:
  - Abstract / Introduction (lines 487–499): `SteinJet.lipschitz_sandwich_abstract_coincide`.
  - Section 3, Theorem `\label{lip_k_cover_thm}` (lines 1441–1496) & Section 10 (lines 6214–6812):
    `SteinJet.sandwichDelta0`, `SteinJet.sandwichEps0`, `SteinJet.lipschitz_sandwich_of_constants`,
    `SteinJet.lipschitz_sandwich`.
  - Section 3, Remark `\label{rmk:trivial_case_B=Sigma}` (lines 1509–1537):
    `SteinJet.lipschitz_sandwich_self`.
  - Section 3, Remark `\label{lip_sand_thm_alt_phrasing_rmk}` (lines 1539–1553):
    `SteinJet.lipschitz_sandwich_zero_right`.
  - Section 4, Corollary `\label{lip_k_finite_subset_corollary}` (lines 1929–1993, 2208–2288):
    `SteinJet.lipschitz_sandwich_compact`.
  - Section 4, Remark `\label{rmk:Corollary_one_func_zero}` (lines 1995–2011):
    `SteinJet.lipschitz_sandwich_compact_zero_right`.
  - Section 4, Remark `\label{rmk:explicit_example_1}` (lines 2061–2201):
    `SteinJet.lipschitz_sandwich_unitCube_explicit`.
  - Section 4, Remark `\label{rmk:explicit_example_two}` (lines 2442–2547):
    `SteinJet.pointwise_lipschitz_sandwich_unitCube_explicit`.
-/

@[expose] public section

open scoped NNReal TensorProduct

namespace Papers.arxiv_2404_06849

namespace SteinJet

/-! ### Universal constants for the Lipschitz Sandwich Theorem -/

section SandwichConstants

/-- Universal covering-radius threshold `δ₀ = δ₀(ε, K₀, γ, η, k, q)` for the Lipschitz Sandwich
Theorem, incorporating the reduction `ε' = min ε K₀` and halving the single-point radius so that
`2 * δ₀ = singlePointDelta0 (patchingTheta * min ε K₀) ((patchingTheta / 2) * min ε K₀) K₀ γ η k q`.
-/
noncomputable def sandwichDelta0 (ε K₀ γ η : ℝ) (k q : ℕ) : ℝ :=
  singlePointDelta0 (patchingTheta * min ε K₀) ((patchingTheta / 2) * min ε K₀) K₀ γ η k q / 2

/-- Definitional unfolding of `SteinJet.sandwichDelta0`. -/
theorem sandwichDelta0_def (ε K₀ γ η : ℝ) (k q : ℕ) :
    sandwichDelta0 ε K₀ γ η k q =
      singlePointDelta0 (patchingTheta * min ε K₀)
        ((patchingTheta / 2) * min ε K₀) K₀ γ η k q / 2 := rfl

/-- Universal pointwise tolerance `ε₀ = ε₀(ε, K₀, γ, η, k, q)` for the Lipschitz Sandwich Theorem,
defined via `patchingEps0 (min ε K₀) (sandwichDelta0 ε K₀ γ η k q) η`. -/
noncomputable def sandwichEps0 (ε K₀ γ η : ℝ) (k q : ℕ) : ℝ :=
  patchingEps0 (min ε K₀) (sandwichDelta0 ε K₀ γ η k q) η

/-- Definitional unfolding of `SteinJet.sandwichEps0`. -/
theorem sandwichEps0_def (ε K₀ γ η : ℝ) (k q : ℕ) :
    sandwichEps0 ε K₀ γ η k q =
      patchingEps0 (min ε K₀) (sandwichDelta0 ε K₀ γ η k q) η := rfl

private lemma half_theta_min_nonneg {ε K₀ : ℝ} (hε : 0 < ε) (hK₀ : 0 < K₀) :
    0 ≤ (patchingTheta / 2) * min ε K₀ :=
  mul_nonneg (half_pos patchingTheta_pos).le (lt_min hε hK₀).le

private lemma half_theta_min_lt_min {ε K₀ : ℝ} (hε : 0 < ε) (hK₀ : 0 < K₀) :
    (patchingTheta / 2) * min ε K₀ < min K₀ (patchingTheta * min ε K₀) := by
  have hmin_pos : 0 < min ε K₀ := lt_min hε hK₀
  have hθ_pos : 0 < patchingTheta := patchingTheta_pos
  have hθ_lt_one : patchingTheta < 1 := patchingTheta_lt_one
  refine lt_min ?_ ?_
  · calc
      (patchingTheta / 2) * min ε K₀
        < 1 * min ε K₀ := mul_lt_mul_of_pos_right (by linarith) hmin_pos
      _ = min ε K₀ := one_mul _
      _ ≤ K₀ := min_le_right _ _
  · exact mul_lt_mul_of_pos_right (by linarith) hmin_pos

/-- Positivity `0 < sandwichDelta0 ε K₀ γ η k q` whenever `0 < ε`, `0 < K₀`, `k < γ`, `η ≤ q + 1`,
and `η < γ`. -/
theorem sandwichDelta0_pos {ε K₀ γ η : ℝ} {k q : ℕ}
    (hε : 0 < ε) (hK₀ : 0 < K₀) (hkγ : (k : ℝ) < γ) (hη_le : η ≤ (q : ℝ) + 1) (hηγ : η < γ) :
    0 < sandwichDelta0 ε K₀ γ η k q := by
  rw [sandwichDelta0_def]
  exact half_pos (singlePointDelta0_pos hkγ hη_le hηγ
    (half_theta_min_nonneg hε hK₀) (half_theta_min_lt_min hε hK₀))

/-- Upper bound `sandwichDelta0 ε K₀ γ η k q ≤ 1 / 2` whenever `0 < ε`, `0 < K₀`, `k < γ`,
`η ≤ q + 1`, and `η < γ`. -/
theorem sandwichDelta0_le_half {ε K₀ γ η : ℝ} {k q : ℕ}
    (hε : 0 < ε) (hK₀ : 0 < K₀) (hkγ : (k : ℝ) < γ) (hη_le : η ≤ (q : ℝ) + 1) (hηγ : η < γ) :
    sandwichDelta0 ε K₀ γ η k q ≤ 1 / 2 := by
  rw [sandwichDelta0_def]
  have hle := singlePointDelta0_le_one hkγ hη_le hηγ
    (half_theta_min_nonneg hε hK₀) (half_theta_min_lt_min hε hK₀)
  linarith

/-- Upper bound `sandwichDelta0 ε K₀ γ η k q ≤ 1` whenever `0 < ε`, `0 < K₀`, `k < γ`,
`η ≤ q + 1`, and `η < γ`. -/
theorem sandwichDelta0_le_one {ε K₀ γ η : ℝ} {k q : ℕ}
    (hε : 0 < ε) (hK₀ : 0 < K₀) (hkγ : (k : ℝ) < γ) (hη_le : η ≤ (q : ℝ) + 1) (hηγ : η < γ) :
    sandwichDelta0 ε K₀ γ η k q ≤ 1 :=
  (sandwichDelta0_le_half hε hK₀ hkγ hη_le hηγ).trans (by norm_num)

/-- Positivity `0 < sandwichEps0 ε K₀ γ η k q` whenever `0 < ε`, `0 < K₀`, `k < γ`, `η ≤ q + 1`,
and `η < γ`. -/
theorem sandwichEps0_pos {ε K₀ γ η : ℝ} {k q : ℕ}
    (hε : 0 < ε) (hK₀ : 0 < K₀) (hkγ : (k : ℝ) < γ) (hη_le : η ≤ (q : ℝ) + 1) (hηγ : η < γ) :
    0 < sandwichEps0 ε K₀ γ η k q := by
  rw [sandwichEps0_def]
  exact patchingEps0_pos (lt_min hε hK₀) (sandwichDelta0_pos hε hK₀ hkγ hη_le hηγ)

/-- Upper bound `sandwichEps0 ε K₀ γ η k q ≤ (patchingTheta / 2) * min ε K₀` whenever `0 < ε` and
`0 < K₀`. -/
theorem sandwichEps0_le_half_theta_mul {ε K₀ γ η : ℝ} {k q : ℕ}
    (hε : 0 < ε) (hK₀ : 0 < K₀) :
    sandwichEps0 ε K₀ γ η k q ≤ (patchingTheta / 2) * min ε K₀ := by
  rw [sandwichEps0_def]
  exact patchingEps0_le_half_theta_mul (lt_min hε hK₀).le _ _

end SandwichConstants

/-! ### Main Lipschitz Sandwich Theorem and Immediate Consequences -/

section MainTheorem

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}

/-- **Main Lipschitz Sandwich Theorem (explicit-constant form)**: for `0 < ε`, `0 < K₁ + K₂`,
`γ ∈ (k, k + 1]`, `η ∈ (q, q + 1]`, and `η < γ`, set `δ₀ = sandwichDelta0 ε (K₁ + K₂) γ η k q` and
`ε₀ = sandwichEps0 ε (K₁ + K₂) γ η k q`. If `B ⊆ S` is a `δ₀`-cover of `S` and
`ψ, φ ∈ Lip(γ, S, W)` satisfy `‖ψ‖_{Lip(γ)} ≤ K₁`, `‖φ‖_{Lip(γ)} ≤ K₂`, and
`‖ψ^{(l)}(x) - φ^{(l)}(x)‖ ≤ ε₀` for all `l ≤ k` and `x ∈ B`, then the truncated difference
`(ψ - φ)_{[q]}` belongs to `Lip(η, S, W)` with `steinLipNorm hν η ≤ ε`. -/
theorem lipschitz_sandwich_of_constants
    {hν : TensorPower.IsAdmissibleNorm ν}
    {S B : Set V} {k q : ℕ} {ε K₁ K₂ γ η : ℝ}
    (hε : 0 < ε) (hK : 0 < K₁ + K₂)
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ)
    (hBS : B ⊆ S)
    (hcover : S ⊆ ⋃ x ∈ B, Metric.closedBall x (sandwichDelta0 ε (K₁ + K₂) γ η k q))
    {ψ φ : SteinJet ν S W k}
    (hψ : ψ.IsSteinLip hν γ) (hφ : φ.IsSteinLip hν γ)
    (hψK : ψ.steinLipNorm hν γ ≤ K₁) (hφK : φ.steinLipNorm hν γ ≤ K₂)
    (hclose : ∀ l ≤ k, ∀ x : S, (x : V) ∈ B →
      ‖ψ.deriv l x - φ.deriv l x‖ ≤ sandwichEps0 ε (K₁ + K₂) γ η k q) :
    let hqk : q ≤ k :=
      Nat.lt_succ_iff.mp (Nat.cast_lt.mp
        ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
    ((ψ - φ).trunc hqk).IsSteinLip hν η ∧ ((ψ - φ).trunc hqk).steinLipNorm hν η ≤ ε := by
  intro hqk
  let K₀ : ℝ := K₁ + K₂
  let ε' : ℝ := min ε K₀
  let δ₀ : ℝ := sandwichDelta0 ε K₀ γ η k q
  let ε₀ : ℝ := sandwichEps0 ε K₀ γ η k q
  have hε'_pos : 0 < ε' := lt_min hε hK
  have hδ₀_pos : 0 < δ₀ := sandwichDelta0_pos hε hK hγ.1 hη.2 hηγ
  have hδ₀_le_one : δ₀ ≤ 1 := sandwichDelta0_le_one hε hK hγ.1 hη.2 hηγ
  have hε₀_pos : 0 < ε₀ := sandwichEps0_pos hε hK hγ.1 hη.2 hηγ
  have hε₀_le_half : ε₀ ≤ (patchingTheta / 2) * ε' := sandwichEps0_le_half_theta_mul hε hK
  have h2δ₀ : 2 * δ₀ =
      singlePointDelta0 (patchingTheta * ε') ((patchingTheta / 2) * ε') (K₁ + K₂) γ η k q := by
    dsimp only [δ₀, ε', K₀]
    rw [sandwichDelta0_def]
    ring
  have hloc : ∀ z ∈ B,
      (((ψ - φ).trunc hqk).restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).IsSteinLip hν η ∧
      (((ψ - φ).trunc hqk).restrict
        (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).steinLipNorm hν η ≤
        patchingTheta * ε' := by
    intro z hzB
    let p : S := ⟨z, hBS hzB⟩
    have hp_close : ∀ l ≤ k, ‖ψ.deriv l p - φ.deriv l p‖ ≤ (patchingTheta / 2) * ε' :=
      fun l hl ↦ (hclose l hl p hzB).trans hε₀_le_half
    have hsp := single_point_lipschitz_sandwich_of_delta0 (hν := hν)
      (ε := patchingTheta * ε') (ε₀ := (patchingTheta / 2) * ε')
      hγ hη hηγ (half_theta_min_nonneg hε hK) (half_theta_min_lt_min hε hK)
      p hψ hφ hψK hφK hp_close
    dsimp only at hsp
    have hgoal : ∀ (r : ℝ) (hr : 2 * δ₀ = r),
        ((((ψ - φ).trunc hqk).restrict
          (Set.inter_subset_left (s := S) (t := Metric.closedBall z r))).IsSteinLip hν η ∧
        (((ψ - φ).trunc hqk).restrict
          (Set.inter_subset_left (s := S) (t := Metric.closedBall z r))).steinLipNorm hν η ≤
          patchingTheta * ε') →
        ((((ψ - φ).trunc hqk).restrict
          (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).IsSteinLip hν η ∧
        (((ψ - φ).trunc hqk).restrict
          (Set.inter_subset_left (s := S) (t := Metric.closedBall z (2 * δ₀)))).steinLipNorm hν η ≤
          patchingTheta * ε') := by
      rintro _ rfl h; exact h
    exact hgoal _ h2δ₀ hsp
  have hF_pt : ∀ l ≤ k, ∀ z : S, (z : V) ∈ B → ‖(ψ - φ).deriv l z‖ ≤ ε₀ :=
    fun l hl z hzB ↦ by simpa only [deriv_sub] using hclose l hl z hzB
  have hpatch := steinLipNorm_trunc_le_of_local_cover (hν := hν) hqk
    hε'_pos hδ₀_pos hδ₀_le_one hη.1 hε₀_pos.le (by rw [show ε₀ = patchingEps0 ε' δ₀ η from rfl])
    hBS hcover hF_pt (fun z hz ↦ (hloc z hz).1) (fun z hz ↦ (hloc z hz).2)
  exact ⟨hpatch.1, hpatch.2.trans (min_le_left ε K₀)⟩

/-- **Main Lipschitz Sandwich Theorem (existential quantifier-ordered form)**: for `0 < ε`,
`0 < K₁ + K₂`, `γ ∈ (k, k + 1]`, `η ∈ (q, q + 1]`, and `η < γ`, there exist universal constants
`δ₀ > 0` and `ε₀ > 0` (independent of `S`, `B`, `ψ`, `φ`) such that for every `B ⊆ S` with
`S ⊆ ⋃ x ∈ B, Metric.closedBall x δ₀` and every `ψ, φ ∈ Lip(γ, S, W)` with norms bounded by `K₁`,
`K₂` whose derivatives up to order `k` are `ε₀`-close on `B`, the truncated difference
`(ψ - φ)_{[q]}` belongs to `Lip(η, S, W)` with `steinLipNorm hν η ≤ ε`. -/
theorem lipschitz_sandwich
    {hν : TensorPower.IsAdmissibleNorm ν}
    {k q : ℕ} {ε K₁ K₂ γ η : ℝ}
    (hε : 0 < ε) (hK : 0 < K₁ + K₂)
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ) :
    ∃ δ₀ > 0, ∃ ε₀ > 0, ∀ (S B : Set V),
      B ⊆ S →
      (S ⊆ ⋃ x ∈ B, Metric.closedBall x δ₀) →
      ∀ (ψ φ : SteinJet ν S W k),
        ψ.IsSteinLip hν γ → φ.IsSteinLip hν γ →
        ψ.steinLipNorm hν γ ≤ K₁ → φ.steinLipNorm hν γ ≤ K₂ →
        (∀ l ≤ k, ∀ x : S, (x : V) ∈ B → ‖ψ.deriv l x - φ.deriv l x‖ ≤ ε₀) →
        let hqk : q ≤ k :=
          Nat.lt_succ_iff.mp (Nat.cast_lt.mp
            ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
        ((ψ - φ).trunc hqk).IsSteinLip hν η ∧ ((ψ - φ).trunc hqk).steinLipNorm hν η ≤ ε :=
  ⟨sandwichDelta0 ε (K₁ + K₂) γ η k q,
    sandwichDelta0_pos hε hK hγ.1 hη.2 hηγ,
    sandwichEps0 ε (K₁ + K₂) γ η k q,
    sandwichEps0_pos hε hK hγ.1 hη.2 hηγ,
    fun _ _ hBS hcover _ _ hψ hφ hψK hφK hclose ↦
      lipschitz_sandwich_of_constants hε hK hγ hη hηγ hBS hcover hψ hφ hψK hφK hclose⟩

/-- Self-cover specialization (`B = S`) of `SteinJet.lipschitz_sandwich_of_constants`: pointwise
`sandwichEps0`-closeness of all derivatives up to order `k` throughout `S` implies
`‖(ψ - φ)_{[q]}‖_{Lip(η, S, W)} ≤ ε`. -/
theorem lipschitz_sandwich_self
    {hν : TensorPower.IsAdmissibleNorm ν}
    {S : Set V} {k q : ℕ} {ε K₁ K₂ γ η : ℝ}
    (hε : 0 < ε) (hK : 0 < K₁ + K₂)
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ)
    {ψ φ : SteinJet ν S W k}
    (hψ : ψ.IsSteinLip hν γ) (hφ : φ.IsSteinLip hν γ)
    (hψK : ψ.steinLipNorm hν γ ≤ K₁) (hφK : φ.steinLipNorm hν γ ≤ K₂)
    (hclose : ∀ l ≤ k, ∀ x : S,
      ‖ψ.deriv l x - φ.deriv l x‖ ≤ sandwichEps0 ε (K₁ + K₂) γ η k q) :
    let hqk : q ≤ k :=
      Nat.lt_succ_iff.mp (Nat.cast_lt.mp
        ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
    ((ψ - φ).trunc hqk).IsSteinLip hν η ∧ ((ψ - φ).trunc hqk).steinLipNorm hν η ≤ ε :=
  lipschitz_sandwich_of_constants hε hK hγ hη hηγ Set.Subset.rfl
    (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx,
      Metric.mem_closedBall_self (sandwichDelta0_pos hε hK hγ.1 hη.2 hηγ).le⟩)
    hψ hφ hψK hφK (fun l hl x _ ↦ hclose l hl x)

/-- Single-jet specialization (`φ = 0`) of `SteinJet.lipschitz_sandwich_of_constants`. -/
theorem lipschitz_sandwich_zero_right
    {hν : TensorPower.IsAdmissibleNorm ν}
    {S B : Set V} {k q : ℕ} {ε K₁ γ η : ℝ}
    (hε : 0 < ε) (hK₁ : 0 < K₁)
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ)
    (hBS : B ⊆ S)
    (hcover : S ⊆ ⋃ x ∈ B, Metric.closedBall x (sandwichDelta0 ε K₁ γ η k q))
    {ψ : SteinJet ν S W k}
    (hψ : ψ.IsSteinLip hν γ) (hψK : ψ.steinLipNorm hν γ ≤ K₁)
    (hclose : ∀ l ≤ k, ∀ x : S, (x : V) ∈ B →
      ‖ψ.deriv l x‖ ≤ sandwichEps0 ε K₁ γ η k q) :
    let hqk : q ≤ k :=
      Nat.lt_succ_iff.mp (Nat.cast_lt.mp
        ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
    (ψ.trunc hqk).IsSteinLip hν η ∧ (ψ.trunc hqk).steinLipNorm hν η ≤ ε := by
  have h := lipschitz_sandwich_of_constants (hν := hν) (φ := (0 : SteinJet ν S W k)) (K₂ := 0)
    hε (by rwa [add_zero]) hγ hη hηγ hBS (by rwa [add_zero])
    hψ (isSteinLip_zero hν γ) hψK (by rw [steinLipNorm_zero])
    (fun l hl x hx ↦ by simpa only [deriv_zero, sub_zero, add_zero] using hclose l hl x hx)
  dsimp only at h ⊢
  rwa [sub_zero] at h

/-- **Abstract / Introduction Coinciding-Jet Theorem**: for `0 < ε`, `0 < K₀`, `γ ∈ (k, k + 1]`,
`η ∈ (q, q + 1]`, and `η < γ`, there exists `δ > 0` such that for any `S`, any `B ⊆ S`, and any
`ψ, φ ∈ Lip(γ, S, W)` with norms bounded by `K₀` that coincide on `B`, the restriction of the
truncated difference `(ψ - φ)_{[q]}` to the `δ`-fattening
`T := S ∩ ⋃ z ∈ B, Metric.closedBall z δ` belongs to `Lip(η, T, W)` with norm at most `ε`. -/
theorem lipschitz_sandwich_abstract_coincide
    {hν : TensorPower.IsAdmissibleNorm ν}
    {k q : ℕ} {ε K₀ γ η : ℝ}
    (hε : 0 < ε) (hK₀ : 0 < K₀)
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ) :
    ∃ δ > 0, ∀ (S B : Set V), B ⊆ S →
      ∀ (ψ φ : SteinJet ν S W k),
        ψ.IsSteinLip hν γ → φ.IsSteinLip hν γ →
        ψ.steinLipNorm hν γ ≤ K₀ → φ.steinLipNorm hν γ ≤ K₀ →
        (∀ l ≤ k, ∀ x : S, (x : V) ∈ B → ψ.deriv l x = φ.deriv l x) →
        let hqk : q ≤ k :=
          Nat.lt_succ_iff.mp (Nat.cast_lt.mp
            ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
        let hsub : S ∩ ⋃ z ∈ B, Metric.closedBall z δ ⊆ S := Set.inter_subset_left
        (((ψ - φ).trunc hqk).restrict hsub).IsSteinLip hν η ∧
          (((ψ - φ).trunc hqk).restrict hsub).steinLipNorm hν η ≤ ε := by
  have h2K : 0 < K₀ + K₀ := add_pos hK₀ hK₀
  let δ : ℝ := sandwichDelta0 ε (K₀ + K₀) γ η k q
  have hδ_pos : 0 < δ := sandwichDelta0_pos hε h2K hγ.1 hη.2 hηγ
  refine ⟨δ, hδ_pos, fun S B hBS ψ φ hψ hφ hψK hφK hcoin ↦ ?_⟩
  intro hqk hsub
  let T : Set V := S ∩ ⋃ z ∈ B, Metric.closedBall z δ
  have hBT : B ⊆ T := fun z hzB ↦
    ⟨hBS hzB, Set.mem_iUnion₂.mpr ⟨z, hzB, Metric.mem_closedBall_self hδ_pos.le⟩⟩
  have hT_cover : T ⊆ ⋃ z ∈ B, Metric.closedBall z δ := Set.inter_subset_right
  have hε₀_pos : 0 < sandwichEps0 ε (K₀ + K₀) γ η k q :=
    sandwichEps0_pos hε h2K hγ.1 hη.2 hηγ
  have hres := lipschitz_sandwich_of_constants (hν := hν)
    (S := T) (B := B) (K₁ := K₀) (K₂ := K₀)
    hε h2K hγ hη hηγ hBT hT_cover
    (hψ.restrict hsub) (hφ.restrict hsub)
    ((steinLipNorm_restrict_le hψ hsub).trans hψK)
    ((steinLipNorm_restrict_le hφ hsub).trans hφK)
    (fun l hl x hxB ↦ by
      rw [deriv_restrict, deriv_restrict, hcoin l hl ⟨x.1, hsub x.2⟩ hxB, sub_self, norm_zero]
      exact hε₀_pos.le)
  have heq : (ψ.restrict hsub - φ.restrict hsub).trunc hqk = ((ψ - φ).trunc hqk).restrict hsub := by
    ext l x v
    rfl
  dsimp only at hres
  rwa [heq] at hres

end MainTheorem

/-! ### Compact-Set Finite Sampling Corollary -/

section CompactCorollary

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)}

/-- **Compact-Set Lipschitz Sandwich Corollary**: for a compact subset
`S : Set V`, `0 < ε`, `0 < K₁ + K₂`, `γ ∈ (k, k + 1]`, `η ∈ (q, q + 1]`, and `η < γ`, the internal
`δ₀`-covering number `Metric.coveringNumber δ₀_nn S` (at `δ₀ = sandwichDelta0 ε (K₁ + K₂) γ η k q`)
is finite and there exists a finite sampling subset `S_fin ⊆ S` of exact cardinality
`(Metric.coveringNumber δ₀_nn S).toNat` such that `sandwichEps0`-closeness on `S_fin` implies
`‖(ψ - φ)_{[q]}‖_{Lip(η, S, W)} ≤ ε` simultaneously for all pairs `ψ, φ ∈ Lip(γ, S, W)` with norms
bounded by `K₁`, `K₂`. -/
theorem lipschitz_sandwich_compact
    {hν : TensorPower.IsAdmissibleNorm ν}
    {S : Set V} (hS : IsCompact S) {k q : ℕ} {ε K₁ K₂ γ η : ℝ}
    (hε : 0 < ε) (hK : 0 < K₁ + K₂)
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ) :
    let δ₀_nn : ℝ≥0 :=
      ⟨sandwichDelta0 ε (K₁ + K₂) γ η k q, (sandwichDelta0_pos hε hK hγ.1 hη.2 hηγ).le⟩
    let hqk : q ≤ k :=
      Nat.lt_succ_iff.mp (Nat.cast_lt.mp
        ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
    Metric.coveringNumber δ₀_nn S ≠ ⊤ ∧
      ∃ S_fin : Finset V,
        (S_fin : Set V) ⊆ S ∧
        S_fin.card = (Metric.coveringNumber δ₀_nn S).toNat ∧
        ∀ (ψ φ : SteinJet ν S W k),
          ψ.IsSteinLip hν γ → φ.IsSteinLip hν γ →
          ψ.steinLipNorm hν γ ≤ K₁ → φ.steinLipNorm hν γ ≤ K₂ →
          (∀ l ≤ k, ∀ z : S, (z : V) ∈ S_fin →
            ‖ψ.deriv l z - φ.deriv l z‖ ≤ sandwichEps0 ε (K₁ + K₂) γ η k q) →
          ((ψ - φ).trunc hqk).IsSteinLip hν η ∧ ((ψ - φ).trunc hqk).steinLipNorm hν η ≤ ε := by
  intro δ₀_nn hqk
  have hδ₀_pos : 0 < sandwichDelta0 ε (K₁ + K₂) γ η k q :=
    sandwichDelta0_pos hε hK hγ.1 hη.2 hηγ
  have hδ₀_ne : δ₀_nn ≠ 0 := by
    intro h0
    have hval : sandwichDelta0 ε (K₁ + K₂) γ η k q = 0 := congrArg NNReal.toReal h0
    exact hδ₀_pos.ne' hval
  have hcov_ne_top : Metric.coveringNumber δ₀_nn S ≠ ⊤ := by
    obtain ⟨C, hC_sub, hC_fin, hC_cov⟩ := Metric.exists_finite_isCover_of_isCompact hδ₀_ne hS
    have hlt : Metric.coveringNumber δ₀_nn S < ⊤ :=
      (hC_cov.coveringNumber_le_encard hC_sub).trans_lt (Set.encard_lt_top_iff.mpr hC_fin)
    exact hlt.ne
  have hmin_fin : (Metric.minimalCover δ₀_nn S).Finite := Metric.finite_minimalCover
  let S_fin : Finset V := hmin_fin.toFinset
  have hS_coe : (S_fin : Set V) = Metric.minimalCover δ₀_nn S := hmin_fin.coe_toFinset
  have hS_sub : (S_fin : Set V) ⊆ S := hS_coe.symm ▸ Metric.minimalCover_subset
  have hS_card : S_fin.card = (Metric.coveringNumber δ₀_nn S).toNat := by
    rw [← Metric.encard_minimalCover hcov_ne_top, ← hS_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toNat_natCast]
  have hS_cover : S ⊆ ⋃ x ∈ (S_fin : Set V),
      Metric.closedBall x (sandwichDelta0 ε (K₁ + K₂) γ η k q) := by
    rw [hS_coe]
    exact Metric.isCover_iff_subset_iUnion_closedBall.mp (Metric.isCover_minimalCover hcov_ne_top)
  refine ⟨hcov_ne_top, S_fin, hS_sub, hS_card, fun ψ φ hψ hφ hψK hφK hclose ↦ ?_⟩
  exact lipschitz_sandwich_of_constants hε hK hγ hη hηγ hS_sub hS_cover hψ hφ hψK hφK
    (fun l hl z hz ↦ hclose l hl z (Finset.mem_coe.mp hz))

/-- Single-jet (`φ = 0`) specialization of `SteinJet.lipschitz_sandwich_compact`. -/
theorem lipschitz_sandwich_compact_zero_right
    {hν : TensorPower.IsAdmissibleNorm ν}
    {S : Set V} (hS : IsCompact S) {k q : ℕ} {ε K₁ γ η : ℝ}
    (hε : 0 < ε) (hK₁ : 0 < K₁)
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ) :
    let δ₀_nn : ℝ≥0 :=
      ⟨sandwichDelta0 ε K₁ γ η k q, (sandwichDelta0_pos hε hK₁ hγ.1 hη.2 hηγ).le⟩
    let hqk : q ≤ k :=
      Nat.lt_succ_iff.mp (Nat.cast_lt.mp
        ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
    Metric.coveringNumber δ₀_nn S ≠ ⊤ ∧
      ∃ S_fin : Finset V,
        (S_fin : Set V) ⊆ S ∧
        S_fin.card = (Metric.coveringNumber δ₀_nn S).toNat ∧
        ∀ (ψ : SteinJet ν S W k),
          ψ.IsSteinLip hν γ → ψ.steinLipNorm hν γ ≤ K₁ →
          (∀ l ≤ k, ∀ z : S, (z : V) ∈ S_fin →
            ‖ψ.deriv l z‖ ≤ sandwichEps0 ε K₁ γ η k q) →
          (ψ.trunc hqk).IsSteinLip hν η ∧ (ψ.trunc hqk).steinLipNorm hν η ≤ ε := by
  intro δ₀_nn hqk
  have h := lipschitz_sandwich_compact (hν := hν) (W := W) (K₂ := 0)
    hS hε (by rwa [add_zero]) hγ hη hηγ
  have hδ : (⟨sandwichDelta0 ε (K₁ + 0) γ η k q,
      (sandwichDelta0_pos hε (by rwa [add_zero]) hγ.1 hη.2 hηγ).le⟩ : ℝ≥0) = δ₀_nn := by
    ext; simp [δ₀_nn]
  rw [hδ] at h
  obtain ⟨hcov_ne_top, S_fin, hS_sub, hS_card, hS_prop⟩ := h
  refine ⟨hcov_ne_top, S_fin, hS_sub, hS_card, fun ψ hψ hψK hclose ↦ ?_⟩
  have hres := hS_prop ψ 0 hψ (isSteinLip_zero hν γ) hψK (by rw [steinLipNorm_zero])
    (fun l hl z hz ↦ by simpa only [deriv_zero, sub_zero, add_zero] using hclose l hl z hz)
  rwa [sub_zero] at hres

end CompactCorollary

/-! ### Explicit Euclidean Unit-Cube Examples -/

section UnitCubeExplicit

/-- **Explicit Euclidean Unit-Cube Approximation**: on `EuclideanSpace ℝ (Fin d)` equipped with the
Hilbert tensor-power norm `TensorPower.hilbertSeminorm`, `S = unitCube d`, and `W = ℝ`, for `0 < ε`,
`0 < K₀`, `γ ∈ (k, k + 1]`, `η ∈ (q, q + 1]`, and `η < γ`, there exists a finite subset
`S_fin ⊆ unitCube d` of cardinality at most `⌈(2 ^ d / ω_d) * (1 + 1 / δ₀) ^ d⌉` (where
`δ₀ = sandwichDelta0 ε (2 * K₀) γ η k q` and `ω_d = (volume (ball 0 1)).toReal`) such that
`sandwichEps0`-closeness on `S_fin` implies `‖(ψ - φ)_{[q]}‖_{Lip(η, unitCube d, ℝ)} ≤ ε` for
all `Lip(γ)` jets with norm at most `K₀`. -/
theorem lipschitz_sandwich_unitCube_explicit (d : ℕ) {k q : ℕ} {ε K₀ γ η : ℝ}
    (hε : 0 < ε) (hK₀ : 0 < K₀)
    (hγ : γ ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))
    (hη : η ∈ Set.Ioc (q : ℝ) ((q : ℝ) + 1))
    (hηγ : η < γ) :
    let hν := TensorPower.isAdmissibleNorm_hilbertSeminorm (EuclideanSpace ℝ (Fin d))
    let δ₀ : ℝ := sandwichDelta0 ε (2 * K₀) γ η k q
    let ε₀ : ℝ := sandwichEps0 ε (2 * K₀) γ η k q
    let ω_d : ℝ := (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    let hqk : q ≤ k :=
      Nat.lt_succ_iff.mp (Nat.cast_lt.mp
        ((hη.1.trans (hηγ.trans_le hγ.2)).trans_eq (Nat.cast_succ k).symm))
    ∃ S_fin : Finset (EuclideanSpace ℝ (Fin d)),
      (S_fin : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d ∧
      S_fin.card ≤ Nat.ceil ((2 : ℝ) ^ d / ω_d * (1 + 1 / δ₀) ^ d) ∧
      ∀ (ψ φ : SteinJet (TensorPower.hilbertSeminorm (EuclideanSpace ℝ (Fin d)))
          (unitCube d) ℝ k),
        ψ.IsSteinLip hν γ → φ.IsSteinLip hν γ →
        ψ.steinLipNorm hν γ ≤ K₀ → φ.steinLipNorm hν γ ≤ K₀ →
        (∀ l ≤ k, ∀ z : unitCube d, (z : EuclideanSpace ℝ (Fin d)) ∈ S_fin →
          ‖ψ.deriv l z - φ.deriv l z‖ ≤ ε₀) →
        ((ψ - φ).trunc hqk).IsSteinLip hν η ∧ ((ψ - φ).trunc hqk).steinLipNorm hν η ≤ ε := by
  intro hν δ₀ ε₀ ω_d hqk
  have h2K : 0 < 2 * K₀ := mul_pos two_pos hK₀
  have hδ₀_pos : 0 < δ₀ := sandwichDelta0_pos hε h2K hγ.1 hη.2 hηγ
  let δ₀_nn : ℝ≥0 := ⟨δ₀, hδ₀_pos.le⟩
  have hδ₀_nn_pos : 0 < δ₀_nn := NNReal.coe_pos.mp hδ₀_pos
  obtain ⟨S_fin, hS_sub, hS_cov, hS_card⟩ := exists_unitCube_cover_card_le d hδ₀_nn_pos
  refine ⟨S_fin, hS_sub, hS_card, fun ψ φ hψ hφ hψK hφK hclose ↦ ?_⟩
  have h2K_eq : K₀ + K₀ = 2 * K₀ := (two_mul K₀).symm
  have hcover : unitCube d ⊆ ⋃ x ∈ (S_fin : Set (EuclideanSpace ℝ (Fin d))),
      Metric.closedBall x (sandwichDelta0 ε (K₀ + K₀) γ η k q) := by
    rw [h2K_eq]
    exact Metric.isCover_iff_subset_iUnion_closedBall.mp hS_cov
  exact lipschitz_sandwich_of_constants (hν := hν) hε (by linarith) hγ hη hηγ
    hS_sub hcover hψ hφ hψK hφK (fun l hl z hz ↦ by
      rw [h2K_eq]
      exact hclose l hl z (Finset.mem_coe.mp hz))

/-- **Explicit Euclidean Unit-Cube Pointwise Approximation**: on `EuclideanSpace ℝ (Fin d)` with
the Hilbert tensor-power norm `TensorPower.hilbertSeminorm`, `S = unitCube d`, and `W = ℝ`, for
`l ≤ k`, `(l : ℝ) < γ`, `0 ≤ ε₀ < min (2 * K₀) ε`, there exists a finite subset
`S_fin ⊆ unitCube d` of cardinality at most `⌈(2 ^ d / ω_d) * (1 + 1 / δ₀) ^ d⌉` (where
`δ₀ = pointwiseDelta0 ε ε₀ (2 * K₀) γ l` and `ω_d = (volume (ball 0 1)).toReal`) such that
`ε₀`-closeness of derivatives up to order `k` on `S_fin` implies uniform `ε`-closeness of
derivatives up to order `l` on all of `unitCube d`. -/
theorem pointwise_lipschitz_sandwich_unitCube_explicit (d : ℕ) {k l : ℕ} (hl : l ≤ k)
    {ε ε₀ K₀ γ : ℝ} (hlγ : (l : ℝ) < γ)
    (hε₀_nonneg : 0 ≤ ε₀) (hε₀_lt : ε₀ < min (2 * K₀) ε) :
    let hν := TensorPower.isAdmissibleNorm_hilbertSeminorm (EuclideanSpace ℝ (Fin d))
    let δ₀ : ℝ := pointwiseDelta0 ε ε₀ (2 * K₀) γ l
    let ω_d : ℝ := (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    ∃ S_fin : Finset (EuclideanSpace ℝ (Fin d)),
      (S_fin : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d ∧
      S_fin.card ≤ Nat.ceil ((2 : ℝ) ^ d / ω_d * (1 + 1 / δ₀) ^ d) ∧
      ∀ (ψ φ : SteinJet (TensorPower.hilbertSeminorm (EuclideanSpace ℝ (Fin d)))
          (unitCube d) ℝ k),
        ψ.IsSteinLip hν γ → φ.IsSteinLip hν γ →
        ψ.steinLipNorm hν γ ≤ K₀ → φ.steinLipNorm hν γ ≤ K₀ →
        (∀ i ≤ k, ∀ z : unitCube d, (z : EuclideanSpace ℝ (Fin d)) ∈ S_fin →
          ‖ψ.deriv i z - φ.deriv i z‖ ≤ ε₀) →
        ∀ s ≤ l, ∀ x : unitCube d, ‖ψ.deriv s x - φ.deriv s x‖ ≤ ε := by
  intro hν δ₀ ω_d
  have hδ₀_pos : 0 < δ₀ := pointwiseDelta0_pos hε₀_nonneg hε₀_lt hlγ
  let δ₀_nn : ℝ≥0 := ⟨δ₀, hδ₀_pos.le⟩
  have hδ₀_nn_pos : 0 < δ₀_nn := NNReal.coe_pos.mp hδ₀_pos
  obtain ⟨S_fin, hS_sub, hS_cov, hS_card⟩ := exists_unitCube_cover_card_le d hδ₀_nn_pos
  refine ⟨S_fin, hS_sub, hS_card, fun ψ φ hψ hφ hψK hφK hclose ↦ ?_⟩
  have h2K_eq : K₀ + K₀ = 2 * K₀ := (two_mul K₀).symm
  have hcover : unitCube d ⊆ ⋃ x ∈ (S_fin : Set (EuclideanSpace ℝ (Fin d))),
      Metric.closedBall x (pointwiseDelta0 ε ε₀ (K₀ + K₀) γ l) := by
    rw [h2K_eq]
    exact Metric.isCover_iff_subset_iUnion_closedBall.mp hS_cov
  exact pointwise_lipschitz_sandwich (hν := hν) hl hlγ hε₀_nonneg (by rwa [h2K_eq])
    hS_sub hcover hψ hφ hψK hφK (fun j hj x hx ↦ hclose j hj x (Finset.mem_coe.mp hx))

end UnitCubeExplicit

/-! ### Joint-Hypothesis Non-Vacuity Witness on `[0, 1]^2` -/

section NonVacuityWitness

private lemma tprodPow_zero_eq_gOne_aux {V : Type*} [AddCommMonoid V] [Module ℝ V] (x : V) :
    TensorPower.tprodPow ℝ 0 x = GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V) := by
  rw [TensorPower.tprodPow_def, TensorPower.gOne_def]
  congr 1; exact Subsingleton.elim _ _

private lemma gMul_tprodPow_zero_aux {V : Type*} [AddCommMonoid V] [Module ℝ V] (j : ℕ)
    (v : ⨂[ℝ]^j V) (y : V) :
    GradedMonoid.GMul.mul (A := fun n ↦ ⨂[ℝ]^n V) v (TensorPower.tprodPow ℝ 0 y) =
      TensorPower.cast ℝ V (add_zero j).symm v := by
  rw [tprodPow_zero_eq_gOne_aux]
  apply (TensorPower.cast ℝ V (add_zero j)).injective
  rw [TensorPower.mul_one, TensorPower.cast_cast, TensorPower.cast_refl, LinearEquiv.refl_apply]

/-- Construct the exact affine `1`-jet `(x ↦ L x + c, x ↦ L)` on `unitCube d` for any continuous
linear functional `L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ` and constant `c : ℝ`. -/
private noncomputable def affineUnitCubeJet (d : ℕ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ) :
    SteinJet (TensorPower.hilbertSeminorm (EuclideanSpace ℝ (Fin d))) (unitCube d) ℝ 1 where
  coeff l x := match l with
    | ⟨0, _⟩ =>
        (TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv
          (TensorPower.isAdmissibleNorm_hilbertSeminorm (EuclideanSpace ℝ (Fin d)))).symm
          (L (x : EuclideanSpace ℝ (Fin d)) + c)
    | ⟨1, _⟩ =>
        (TensorPower.SymmetricCLM.levelOneLinearIsometryEquiv
          (TensorPower.isAdmissibleNorm_hilbertSeminorm (EuclideanSpace ℝ (Fin d)))).symm L

private lemma affineUnitCubeJet_deriv_zero (d : ℕ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ) (x : unitCube d) :
    (affineUnitCubeJet d L c).deriv 0 x =
      (TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv
        (TensorPower.isAdmissibleNorm_hilbertSeminorm (EuclideanSpace ℝ (Fin d)))).symm
        (L (x : EuclideanSpace ℝ (Fin d)) + c) := by
  rw [deriv_of_le _ (Nat.zero_le 1)]
  rfl

private lemma affineUnitCubeJet_deriv_one (d : ℕ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ) (x : unitCube d) :
    (affineUnitCubeJet d L c).deriv 1 x =
      (TensorPower.SymmetricCLM.levelOneLinearIsometryEquiv
        (TensorPower.isAdmissibleNorm_hilbertSeminorm (EuclideanSpace ℝ (Fin d)))).symm L := by
  rw [deriv_of_le _ le_rfl]
  rfl

private lemma affineUnitCubeJet_taylorRemainder_zero (d : ℕ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ) (x y : unitCube d) :
    (affineUnitCubeJet d L c).taylorRemainder
      (TensorPower.isAdmissibleNorm_hilbertSeminorm (EuclideanSpace ℝ (Fin d))) 0 x y = 0 := by
  let hν := TensorPower.isAdmissibleNorm_hilbertSeminorm (EuclideanSpace ℝ (Fin d))
  apply (TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv hν).injective
  rw [map_zero, TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv_apply,
    evalTensor_taylorRemainder_zero_gOne, proposalPoly_def, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, one_smul, tprodPow_zero_eq_gOne_aux, ← evalZero_def]
  have hev0 : ∀ z : unitCube d, (affineUnitCubeJet d L c).evalZero z =
      L (z : EuclideanSpace ℝ (Fin d)) + c := fun z ↦ by
    rw [evalZero_def, affineUnitCubeJet_deriv_zero]
    simp [TensorPower.gOne_def]
  have hev1 : ((affineUnitCubeJet d L c).deriv 1 x).evalTensor
      (TensorPower.tprodPow ℝ 1 ((y : EuclideanSpace ℝ (Fin d)) - x)) =
      L ((y : EuclideanSpace ℝ (Fin d)) - x) := by
    rw [affineUnitCubeJet_deriv_one,
      TensorPower.SymmetricCLM.evalTensor_levelOneLinearIsometryEquiv_symm,
      TensorPower.tprodPow_def, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rw [hev0 y, hev0 x, hev1, map_sub]
  ring

private lemma affineUnitCubeJet_taylorRemainder_one (d : ℕ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ) (x y : unitCube d) :
    (affineUnitCubeJet d L c).taylorRemainder
      (TensorPower.isAdmissibleNorm_hilbertSeminorm (EuclideanSpace ℝ (Fin d))) 1 x y = 0 := by
  ext v
  rw [evalTensor_taylorRemainder, TensorPower.SymmetricCLM.evalTensor_zero,
    Nat.sub_self, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, gMul_tprodPow_zero_aux,
    (affineUnitCubeJet d L c).evalTensor_deriv_cast (add_zero 1).symm x,
    affineUnitCubeJet_deriv_one, affineUnitCubeJet_deriv_one, sub_self]

/-- **Joint-hypothesis non-vacuity witness on `[0, 1]^2`**: for `E = EuclideanSpace ℝ (Fin 2)`
equipped with the Hilbert tensor-power norm, `k = q = 1`, `γ = 2`, `η = 3 / 2`, `K₀ = 2`, and
`ε = 1`, there exist a finite `δ₀`-cover `S_fin ⊆ unitCube 2` (with cardinality bounded by the
explicit packing-volume ceiling) and two distinct nonzero `Lip(2, unitCube 2, ℝ)` jets `ψ ≠ φ`
simultaneously satisfying every hypothesis of `lipschitz_sandwich_of_constants` and
`lipschitz_sandwich_unitCube_explicit`, yielding `‖(ψ - φ)_{[1]}‖_{Lip(3/2, unitCube 2, ℝ)} ≤ 1`. -/
theorem lipschitz_sandwich_unitCube_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let hν := TensorPower.isAdmissibleNorm_hilbertSeminorm E
    let δ₀ : ℝ := sandwichDelta0 1 4 2 (3 / 2) 1 1
    let ε₀ : ℝ := sandwichEps0 1 4 2 (3 / 2) 1 1
    let ω₂ : ℝ := (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal
    ∃ (S_fin : Finset E) (ψ φ : SteinJet (TensorPower.hilbertSeminorm E) (unitCube 2) ℝ 1),
      (S_fin : Set E) ⊆ unitCube 2 ∧
      unitCube 2 ⊆ ⋃ x ∈ (S_fin : Set E), Metric.closedBall x δ₀ ∧
      S_fin.card ≤ Nat.ceil ((2 : ℝ) ^ 2 / ω₂ * (1 + 1 / δ₀) ^ 2) ∧
      ψ ≠ 0 ∧ φ ≠ 0 ∧ ψ ≠ φ ∧
      ψ.IsSteinLip hν 2 ∧ φ.IsSteinLip hν 2 ∧
      ψ.steinLipNorm hν 2 ≤ 2 ∧ φ.steinLipNorm hν 2 ≤ 2 ∧
      (∀ l ≤ 1, ∀ z : unitCube 2, (z : E) ∈ (S_fin : Set E) → ‖ψ.deriv l z - φ.deriv l z‖ ≤ ε₀) ∧
      ((ψ - φ).trunc le_rfl).IsSteinLip hν (3 / 2) ∧
      ((ψ - φ).trunc le_rfl).steinLipNorm hν (3 / 2) ≤ 1 := by
  intro E hν δ₀ ε₀ ω₂
  have hε : (0 : ℝ) < 1 := zero_lt_one
  have h2K : (0 : ℝ) < 2 + 2 := by norm_num
  have hγ : (2 : ℝ) ∈ Set.Ioc ((1 : ℕ) : ℝ) (((1 : ℕ) : ℝ) + 1) := by norm_num
  have hη : (3 / 2 : ℝ) ∈ Set.Ioc ((1 : ℕ) : ℝ) (((1 : ℕ) : ℝ) + 1) := by norm_num
  have hηγ : (3 / 2 : ℝ) < 2 := by norm_num
  have hδ₀_pos : 0 < δ₀ := sandwichDelta0_pos hε (by norm_num) hγ.1 hη.2 hηγ
  have hε₀_pos : 0 < ε₀ := sandwichEps0_pos hε (by norm_num) hγ.1 hη.2 hηγ
  let δ₀_nn : ℝ≥0 := ⟨δ₀, hδ₀_pos.le⟩
  have hδ₀_nn_pos : 0 < δ₀_nn := NNReal.coe_pos.mp hδ₀_pos
  obtain ⟨S_fin, hS_sub, hS_cov, hS_card⟩ := exists_unitCube_cover_card_le 2 hδ₀_nn_pos
  have hcover : unitCube 2 ⊆ ⋃ x ∈ (S_fin : Set E), Metric.closedBall x δ₀ :=
    Metric.isCover_iff_subset_iUnion_closedBall.mp hS_cov
  let e₀ : E := EuclideanSpace.single 0 1
  have hne₀ : ‖e₀‖ = 1 := by
    have h00 : inner ℝ e₀ e₀ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
    rw [← Real.sqrt_sq (norm_nonneg e₀), ← real_inner_self_eq_norm_sq, h00, Real.sqrt_one]
  let L : E →L[ℝ] ℝ := innerSL ℝ e₀
  have hL_norm : ‖L‖ = 1 := by rw [innerSL_apply_norm, hne₀]
  have hL_eval : ∀ x : unitCube 2, |L (x : E)| ≤ 1 := fun x ↦ by
    have hval : L (x : E) = (x : E) 0 := by
      dsimp only [L, e₀]
      rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
      simp
    rw [hval, abs_of_nonneg (x.2 0).1]
    exact (x.2 0).2
  let c : ℝ := min (1 / 2) ε₀
  have hc_pos : 0 < c := lt_min (by norm_num) hε₀_pos
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_le_ε₀ : c ≤ ε₀ := min_le_right _ _
  let ψ : SteinJet (TensorPower.hilbertSeminorm E) (unitCube 2) ℝ 1 := affineUnitCubeJet 2 L 0
  let φ : SteinJet (TensorPower.hilbertSeminorm E) (unitCube 2) ℝ 1 := affineUnitCubeJet 2 L c
  have hψ_with : ψ.IsSteinLipWith hν 2 2 := by
    refine ⟨by norm_num, fun l hl x ↦ ?_, fun l hl x y ↦ ?_⟩
    · interval_cases l
      · rw [affineUnitCubeJet_deriv_zero, LinearIsometryEquiv.norm_map, add_zero, Real.norm_eq_abs]
        exact (hL_eval x).trans (by norm_num)
      · rw [affineUnitCubeJet_deriv_one, LinearIsometryEquiv.norm_map, hL_norm]
        norm_num
    · interval_cases l
      · rw [affineUnitCubeJet_taylorRemainder_zero, norm_zero]; positivity
      · rw [affineUnitCubeJet_taylorRemainder_one, norm_zero]; positivity
  have hφ_with : φ.IsSteinLipWith hν 2 2 := by
    refine ⟨by norm_num, fun l hl x ↦ ?_, fun l hl x y ↦ ?_⟩
    · interval_cases l
      · rw [affineUnitCubeJet_deriv_zero, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
        calc
          |L (x : E) + c| ≤ |L (x : E)| + |c| := abs_add_le _ _
          _ ≤ 1 + 1 / 2 := add_le_add (hL_eval x) (by rw [abs_of_pos hc_pos]; exact hc_le_half)
          _ ≤ 2 := by norm_num
      · rw [affineUnitCubeJet_deriv_one, LinearIsometryEquiv.norm_map, hL_norm]
        norm_num
    · interval_cases l
      · rw [affineUnitCubeJet_taylorRemainder_zero, norm_zero]; positivity
      · rw [affineUnitCubeJet_taylorRemainder_one, norm_zero]; positivity
  have hψ_lip : ψ.IsSteinLip hν 2 := ⟨2, hψ_with⟩
  have hφ_lip : φ.IsSteinLip hν 2 := ⟨2, hφ_with⟩
  have hψK : ψ.steinLipNorm hν 2 ≤ 2 := (steinLipNorm_le_iff hψ_lip).mpr hψ_with
  have hφK : φ.steinLipNorm hν 2 ≤ 2 := (steinLipNorm_le_iff hφ_lip).mpr hφ_with
  let p0 : unitCube 2 := ⟨0, zero_mem_unitCube 2⟩
  have hψ_ne : ψ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun ξ : SteinJet (TensorPower.hilbertSeminorm E) (unitCube 2) ℝ 1 ↦
      ‖ξ.deriv 1 p0‖) h
    simp only [deriv_zero, norm_zero] at h1
    rw [affineUnitCubeJet_deriv_one, LinearIsometryEquiv.norm_map, hL_norm] at h1
    norm_num at h1
  have hφ_ne : φ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun ξ : SteinJet (TensorPower.hilbertSeminorm E) (unitCube 2) ℝ 1 ↦
      ‖ξ.deriv 1 p0‖) h
    simp only [deriv_zero, norm_zero] at h1
    rw [affineUnitCubeJet_deriv_one, LinearIsometryEquiv.norm_map, hL_norm] at h1
    norm_num at h1
  have hψ_ne_φ : ψ ≠ φ := fun h ↦ by
    have h1 := congrArg (fun ξ : SteinJet (TensorPower.hilbertSeminorm E) (unitCube 2) ℝ 1 ↦
      TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv hν (ξ.deriv 0 p0)) h
    rw [affineUnitCubeJet_deriv_zero, affineUnitCubeJet_deriv_zero,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at h1
    linarith
  have hclose : ∀ l ≤ 1, ∀ z : unitCube 2, (z : E) ∈ (S_fin : Set E) →
      ‖ψ.deriv l z - φ.deriv l z‖ ≤ ε₀ := by
    intro l hl z _
    interval_cases l
    · rw [affineUnitCubeJet_deriv_zero, affineUnitCubeJet_deriv_zero,
        ← map_sub, LinearIsometryEquiv.norm_map,
        show (L (z : E) + 0) - (L (z : E) + c) = -c by ring,
        norm_neg, Real.norm_eq_abs, abs_of_pos hc_pos]
      exact hc_le_ε₀
    · rw [affineUnitCubeJet_deriv_one, affineUnitCubeJet_deriv_one, sub_self, norm_zero]
      exact hε₀_pos.le
  have hres := lipschitz_sandwich_of_constants (hν := hν) (K₁ := 2) (K₂ := 2)
    hε h2K hγ hη hηγ hS_sub (by simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using hcover)
    hψ_lip hφ_lip hψK hφK
    (by simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using hclose)
  exact ⟨S_fin, ψ, φ, hS_sub, hcover, hS_card, hψ_ne, hφ_ne, hψ_ne_φ,
    hψ_lip, hφ_lip, hψK, hφK, hclose, hres.1, hres.2⟩

end NonVacuityWitness

end SteinJet

end Papers.arxiv_2404_06849
