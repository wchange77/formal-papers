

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

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2404_06849.SteinLip

/-!
# Sharpness Counterexamples, Remarks, and Euclidean Unit-Cube Covering Bounds

This module formalizes the sharpness counterexamples and remarks for the Stein–Whitney
$\mathrm{Lip}(\gamma, \Sigma, W)$ sandwich theory, the Section 10 local-to-global patching
counterexample, and the Euclidean unit-cube packing and covering volume bounds from
`main.tex`.

## Main declarations

- `SteinJet.norm_deriv_sub_le_of_steinLipNorm_sub_le`,
  `SteinJet.pointwise_close_not_implies_steinLipNorm_close`: `Lip(γ, B, W)` closeness implies
  pointwise closeness on `B`, whereas pointwise closeness alone does not imply `Lip(1, B, ℝ)`
  closeness.
- `SteinJet.lipschitz_sandwich_false_at_eq_order`: failure of the Lipschitz sandwich conclusion at
  the critical order `η = γ = 1` on `{0, 1 / N}` with `B = {0}`.
- `SteinJet.lipschitz_sandwich_false_with_fixed_eps0`: necessity of allowing the pointwise
  tolerance `ε₀` to depend on `K₁ + K₂`, demonstrated on `{0, 2 * ε₀ / K₀}` with `γ = 1` and
  `η = 1 / 2`.
- `SteinJet.local_steinLipNorm_not_patch_global`: naive local-to-global patching of
  `steinLipNorm` fails on `[0, 1] ∪ [1 + α, 2]` for every `α ∈ (0, 1)`.
- `SteinJet.unitCube`, `SteinJet.unitCube_def`, `SteinJet.mem_unitCube_iff`,
  `SteinJet.isCompact_unitCube`, `SteinJet.isClosed_unitCube`, `SteinJet.zero_mem_unitCube`,
  `SteinJet.nonempty_unitCube`: closed unit hypercube `[0, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`.
- `SteinJet.unitCube_packingNumber_ne_top`, `SteinJet.unitCube_packingNumber_le`,
  `SteinJet.unitCube_coveringNumber_ne_top`, `SteinJet.unitCube_coveringNumber_le`,
  `SteinJet.exists_unitCube_cover_card_le`: finiteness and explicit Euclidean volume upper bounds
  for the `δ₀`-packing and `δ₀`-covering numbers of `unitCube d`.

## Source correspondence

- `main.tex`:
  - Remark `\label{lip_k_sand_thm_B_close_cond_rmk}` (lines 1555–1572):
    `SteinJet.norm_deriv_sub_le_of_steinLipNorm_sub_le`,
    `SteinJet.pointwise_close_not_implies_steinLipNorm_close`.
  - Remark `\label{lip_k_sand_thm_eta_rest_rmk}` (lines 1574–1600):
    `SteinJet.lipschitz_sandwich_false_at_eq_order`.
  - Remark `\label{lip_k_B_cover_thm_ep0_req}` (lines 1602–1634):
    `SteinJet.lipschitz_sandwich_false_with_fixed_eps0`.
  - Section 10 motivation counterexample (lines 6182–6193):
    `SteinJet.local_steinLipNorm_not_patch_global`.
  - Remarks `\label{rmk:explicit_example_1}` & `\label{rmk:explicit_example_two}`
    (`\label{packing_number_upper_bound}`, `\label{cover_num_upper_bound_rmk}`,
    `\label{cover_num_upper_bound_rmk_2}`, lines 2106–2153, 2487–2496):
    `SteinJet.unitCube`, `SteinJet.unitCube_packingNumber_ne_top`,
    `SteinJet.unitCube_packingNumber_le`, `SteinJet.unitCube_coveringNumber_ne_top`,
    `SteinJet.unitCube_coveringNumber_le`, `SteinJet.exists_unitCube_cover_card_le`.
-/

@[expose] public section

open scoped TensorProduct NNReal ENNReal

namespace Papers.arxiv_2404_06849

namespace SteinJet

/-! ### Sharpness counterexamples and remarks -/

section Counterexamples

private lemma eq_of_evalZero_eq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} (hν : TensorPower.IsAdmissibleNorm ν)
    {S : Set V} {ψ₁ ψ₂ : SteinJet ν S W 0}
    (h : ∀ x : S, ψ₁.evalZero x = ψ₂.evalZero x) : ψ₁ = ψ₂ := by
  refine ext_deriv fun l hl x ↦ ?_
  obtain rfl : l = 0 := Nat.le_zero.mp hl
  apply (TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv hν).injective
  simpa only [TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv_apply, ← evalZero_def] using h x

private lemma deriv_zero_eq_zero_of_evalZero_eq_zero {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} (hν : TensorPower.IsAdmissibleNorm ν)
    {S : Set V} {k : ℕ} {ψ : SteinJet ν S W k} {x : S}
    (h : ψ.evalZero x = 0) : ψ.deriv 0 x = 0 := by
  apply (TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv hν).injective
  rw [map_zero, TensorPower.SymmetricCLM.levelZeroLinearIsometryEquiv_apply, ← evalZero_def, h]

/-- `Lip(γ, B, W)` closeness implies pointwise operator-norm closeness of all derivatives `l ≤ k`
on `B`. -/
theorem norm_deriv_sub_le_of_steinLipNorm_sub_le
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {hν : TensorPower.IsAdmissibleNorm ν}
    {B : Set V} {k : ℕ} {γ ε₀ : ℝ} {ψ φ : SteinJet ν B W k}
    (hψφ : (ψ - φ).IsSteinLip hν γ) (h : (ψ - φ).steinLipNorm hν γ ≤ ε₀)
    {l : ℕ} (hl : l ≤ k) (x : B) :
    ‖ψ.deriv l x - φ.deriv l x‖ ≤ ε₀ := by
  rw [← deriv_sub]
  exact (norm_deriv_le_steinLipNorm hψφ hl x).trans h

/-- Failure of the Lipschitz sandwich conclusion at the critical order `η = γ = 1`: for any
`K₀ > 0`, `ε < 2 * K₀`, and `δ > 0`, there exist `N ≥ 1` with `1 / N < δ`, closed sets
`S := {0, 1 / N}` and `B := {0} ⊆ S` with `S ⊆ ⋃ x ∈ B, closedBall x δ`, and `0`-jets
`ψ, φ ∈ Lip(1, S, ℝ)` of norm `K₀` agreeing on `B` while `‖ψ - φ‖_{Lip(1, S, ℝ)} = 2 * K₀ > ε`. -/
theorem lipschitz_sandwich_false_at_eq_order
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)} (hν : TensorPower.IsAdmissibleNorm ν)
    {K₀ ε δ : ℝ} (hK₀ : 0 < K₀) (hε : ε < 2 * K₀) (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ 1 / (N : ℝ) < δ ∧
      let S : Set ℝ := {0, (1 : ℝ) / N}
      let B : Set ℝ := {0}
      IsClosed S ∧ IsClosed B ∧ B ⊆ S ∧
      S ⊆ ⋃ x ∈ B, Metric.closedBall x δ ∧
      ∃ ψ φ : SteinJet ν S ℝ 0,
        ψ.IsSteinLip hν 1 ∧ φ.IsSteinLip hν 1 ∧
        ψ.steinLipNorm hν 1 = K₀ ∧ φ.steinLipNorm hν 1 = K₀ ∧
        (∀ x : S, (x : ℝ) ∈ B → ψ.deriv 0 x - φ.deriv 0 x = 0) ∧
        (ψ - φ).steinLipNorm hν 1 = 2 * K₀ ∧
        ε < (ψ - φ).steinLipNorm hν 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := n + 1
  have hN_ge : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le n)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos n)
  have hN_ge_one : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge
  have hN_inv_lt : 1 / (N : ℝ) < δ := by
    have hlt : 1 / δ < (N : ℝ) := lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hδ).mp hlt
    linarith
  refine ⟨N, hN_ge, hN_inv_lt, ?_⟩
  dsimp only
  let S : Set ℝ := {0, (1 : ℝ) / N}
  let B : Set ℝ := {0}
  have hS_closed : IsClosed S := (Set.toFinite S).isClosed
  have hB_closed : IsClosed B := isClosed_singleton
  have hBS : B ⊆ S := Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have hcover : S ⊆ ⋃ x ∈ B, Metric.closedBall x δ := by
    intro y hy
    simp only [Set.mem_iUnion, B, Set.mem_singleton_iff, exists_prop, exists_eq_left,
      Metric.mem_closedBall, Real.dist_eq, sub_zero]
    rcases hy with rfl | hy
    · simpa using hδ.le
    · rw [Set.mem_singleton_iff.mp hy, abs_of_pos (div_pos zero_lt_one hN_pos)]
      exact hN_inv_lt.le
  let f : S → ℝ := fun x ↦ K₀ * (x : ℝ)
  let ψ : SteinJet ν S ℝ 0 := ofFun hν f
  let φ : SteinJet ν S ℝ 0 := -ψ
  have hψ_with : ψ.IsSteinLipWith hν 1 K₀ := by
    rw [isSteinLipWith_ofFun_iff]
    refine ⟨hK₀.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · dsimp only [f]
      rcases x.2 with hx0 | hxN
      · rw [hx0, mul_zero, norm_zero]; exact hK₀.le
      · rw [Set.mem_singleton_iff.mp hxN, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hK₀.le (div_nonneg zero_le_one hN_pos.le)),
          mul_one_div]
        exact div_le_self hK₀.le hN_ge_one
    · dsimp only [f]
      rw [← mul_sub, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos hK₀]
  have hψ_lip : ψ.IsSteinLip hν 1 := ⟨K₀, hψ_with⟩
  have hφ_lip : φ.IsSteinLip hν 1 := hψ_lip.neg
  have hψ_norm : ψ.steinLipNorm hν 1 = K₀ := by
    refine le_antisymm ((steinLipNorm_le_iff hψ_lip).mpr hψ_with) ?_
    have hatt := (isSteinLipWith_ofFun_iff hν f).mp (isSteinLipWith_steinLipNorm hψ_lip)
    let x₀ : S := ⟨0, Set.mem_insert _ _⟩
    let x₁ : S := ⟨1 / (N : ℝ), Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    have hrem := hatt.2.2 x₀ x₁
    have hpos : (0 : ℝ) < 1 / (N : ℝ) := div_pos zero_lt_one hN_pos
    simp only [f, x₀, x₁, mul_zero, sub_zero, Real.rpow_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos hK₀ hpos), abs_of_pos hpos] at hrem
    exact le_of_mul_le_mul_right hrem hpos
  have hφ_norm : φ.steinLipNorm hν 1 = K₀ := by
    simpa only [φ, steinLipNorm_neg] using hψ_norm
  have hagree : ∀ x : S, (x : ℝ) ∈ B → ψ.deriv 0 x - φ.deriv 0 x = 0 := by
    intro x hx
    have hx0 : (x : ℝ) = 0 := Set.mem_singleton_iff.mp hx
    have hψ0 : ψ.deriv 0 x = 0 := deriv_zero_eq_zero_of_evalZero_eq_zero hν (by
      simp [ψ, f, hx0])
    dsimp only [φ]
    rw [deriv_neg, hψ0, neg_zero, sub_zero]
  have hsub_eq : ψ - φ = (2 : ℝ) • ψ := by
    rw [sub_neg_eq_add, two_smul]
  have hsub_norm : (ψ - φ).steinLipNorm hν 1 = 2 * K₀ := by
    rw [hsub_eq, steinLipNorm_smul, abs_of_pos two_pos, hψ_norm]
  exact ⟨hS_closed, hB_closed, hBS, hcover, ψ, φ, hψ_lip, hφ_lip, hψ_norm, hφ_norm,
    hagree, hsub_norm, hsub_norm.symm ▸ hε⟩

/-- Necessity of allowing `ε₀` to depend on `K₁ + K₂`: for any `ε₀ > 0`, `K₀ ≥ ε₀`, and `ε` with
`ε ^ 2 < 2 * ε₀ * K₀` (in particular, any `0 < ε₀ < ε < 1 < K₀` with `ε ^ 2 < 2 * ε₀ * K₀`),
taking `x₀ := 2 * ε₀ / K₀` and `S := {0, x₀}` yields `0`-jets `ψ, φ` with `ψ(0) = -ε₀`,
`ψ(x₀) = ε₀`, `φ = 0` such that `‖φ‖_{Lip(1)} = 0`, `‖ψ‖_{Lip(1)} = K₀`,
`‖ψ^{(0)}(x) - φ^{(0)}(x)‖ ≤ ε₀` on `S`, yet `‖ψ - φ‖_{Lip(1 / 2)} = √(2 * ε₀ * K₀) > ε`. -/
theorem lipschitz_sandwich_false_with_fixed_eps0
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)} (hν : TensorPower.IsAdmissibleNorm ν)
    {ε₀ ε K₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀K₀ : ε₀ ≤ K₀) (hsq : ε ^ 2 < 2 * ε₀ * K₀) :
    let x₀ : ℝ := 2 * ε₀ / K₀
    let S : Set ℝ := {0, x₀}
    IsClosed S ∧
    ∃ ψ φ : SteinJet ν S ℝ 0,
      ψ.evalZero ⟨0, Set.mem_insert _ _⟩ = -ε₀ ∧
      ψ.evalZero ⟨x₀, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ = ε₀ ∧
      φ = 0 ∧
      ψ.IsSteinLip hν 1 ∧ φ.IsSteinLip hν 1 ∧ (ψ - φ).IsSteinLip hν (1 / 2) ∧
      φ.steinLipNorm hν 1 = 0 ∧ ψ.steinLipNorm hν 1 = K₀ ∧
      (∀ x : S, ‖ψ.deriv 0 x - φ.deriv 0 x‖ ≤ ε₀) ∧
      (ψ - φ).steinLipNorm hν (1 / 2) = Real.sqrt (2 * ε₀ * K₀) ∧
      ε < (ψ - φ).steinLipNorm hν (1 / 2) := by
  have hK₀ : 0 < K₀ := lt_of_lt_of_le hε₀ hε₀K₀
  let x₀ : ℝ := 2 * ε₀ / K₀
  have hx₀_pos : 0 < x₀ := div_pos (by linarith) hK₀
  let S : Set ℝ := {0, x₀}
  have hS_closed : IsClosed S := (Set.toFinite S).isClosed
  let f : S → ℝ := fun x ↦ K₀ * (x : ℝ) - ε₀
  let ψ : SteinJet ν S ℝ 0 := ofFun hν f
  let φ : SteinJet ν S ℝ 0 := 0
  have hf_zero : f ⟨0, Set.mem_insert _ _⟩ = -ε₀ := by simp [f]
  have hf_x₀ : f ⟨x₀, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ = ε₀ := by
    dsimp only [f, x₀]
    rw [mul_div_cancel₀ _ hK₀.ne']
    ring
  have hf_norm : ∀ x : S, ‖f x‖ = ε₀ := by
    intro x
    rcases x.2 with hx0 | hxx₀
    · have : x = ⟨0, Set.mem_insert _ _⟩ := Subtype.ext hx0
      rw [this, hf_zero, Real.norm_eq_abs, abs_neg, abs_of_pos hε₀]
    · have : x = ⟨x₀, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ :=
        Subtype.ext (Set.mem_singleton_iff.mp hxx₀)
      rw [this, hf_x₀, Real.norm_eq_abs, abs_of_pos hε₀]
  have hψ_with1 : ψ.IsSteinLipWith hν 1 K₀ := by
    rw [isSteinLipWith_ofFun_iff]
    refine ⟨hK₀.le, fun x ↦ (hf_norm x).le.trans hε₀K₀, fun x y ↦ ?_⟩
    have hsub : f y - f x = K₀ * ((y : ℝ) - (x : ℝ)) := by dsimp only [f]; ring
    rw [hsub, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hK₀]
  have hψ_lip1 : ψ.IsSteinLip hν 1 := ⟨K₀, hψ_with1⟩
  have hφ_lip1 : φ.IsSteinLip hν 1 := isSteinLip_zero hν 1
  have hφ_norm1 : φ.steinLipNorm hν 1 = 0 := steinLipNorm_zero hν 1
  have hψ_norm1 : ψ.steinLipNorm hν 1 = K₀ := by
    refine le_antisymm ((steinLipNorm_le_iff hψ_lip1).mpr hψ_with1) ?_
    have hatt := (isSteinLipWith_ofFun_iff hν f).mp (isSteinLipWith_steinLipNorm hψ_lip1)
    let p₀ : S := ⟨0, Set.mem_insert _ _⟩
    let p₁ : S := ⟨x₀, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    have hrem := hatt.2.2 p₀ p₁
    rw [hf_x₀, hf_zero] at hrem
    have hsub_val : ‖ε₀ - -ε₀‖ = K₀ * x₀ := by
      rw [sub_neg_eq_add, Real.norm_eq_abs, abs_of_pos (by linarith)]
      dsimp only [x₀]
      rw [mul_div_cancel₀ _ hK₀.ne']
      ring
    rw [hsub_val, show (p₁ : ℝ) - (p₀ : ℝ) = x₀ by simp [p₀, p₁], Real.rpow_one,
      Real.norm_eq_abs, abs_of_pos hx₀_pos] at hrem
    exact le_of_mul_le_mul_right hrem hx₀_pos
  have hptwise : ∀ x : S, ‖ψ.deriv 0 x - φ.deriv 0 x‖ ≤ ε₀ := by
    intro x
    rw [show φ.deriv 0 x = 0 from deriv_zero 0 x, sub_zero, ← norm_evalZero hν,
      evalZero_ofFun, hf_norm x]
  have hsqrt_mul : Real.sqrt (2 * ε₀ * K₀) * Real.sqrt x₀ = 2 * ε₀ := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : 2 * ε₀ * K₀ * x₀ = (2 * ε₀) ^ 2 := by
      dsimp only [x₀]
      field_simp [hK₀.ne']
    rw [hprod, Real.sqrt_sq (by linarith)]
  have hψ_with_half : ψ.IsSteinLipWith hν (1 / 2) (Real.sqrt (2 * ε₀ * K₀)) := by
    rw [isSteinLipWith_ofFun_iff]
    refine ⟨Real.sqrt_nonneg _, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf_norm x]
      have hsq_le : ε₀ ^ 2 ≤ 2 * ε₀ * K₀ := by nlinarith
      exact (Real.sqrt_sq hε₀.le).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
    · rcases x.2 with hx0 | hxx₀ <;> rcases y.2 with hy0 | hyx₀
      · have hxy : x = y := Subtype.ext (hx0.trans hy0.symm)
        rw [hxy, sub_self, norm_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      · have hx_eq : x = ⟨0, Set.mem_insert _ _⟩ := Subtype.ext hx0
        have hy_eq : y = ⟨x₀, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ :=
          Subtype.ext (Set.mem_singleton_iff.mp hyx₀)
        rw [hx_eq, hy_eq, hf_x₀, hf_zero]
        have h1 : ‖ε₀ - -ε₀‖ = 2 * ε₀ := by
          rw [sub_neg_eq_add, Real.norm_eq_abs, abs_of_pos (by linarith)]; ring
        rw [h1, show (x₀ : ℝ) - 0 = x₀ by ring, Real.norm_eq_abs, abs_of_pos hx₀_pos,
          ← Real.sqrt_eq_rpow, hsqrt_mul]
      · have hx_eq : x = ⟨x₀, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ :=
          Subtype.ext (Set.mem_singleton_iff.mp hxx₀)
        have hy_eq : y = ⟨0, Set.mem_insert _ _⟩ := Subtype.ext hy0
        rw [hx_eq, hy_eq, hf_x₀, hf_zero]
        have h1 : ‖-ε₀ - ε₀‖ = 2 * ε₀ := by
          rw [Real.norm_eq_abs, show -ε₀ - ε₀ = -(2 * ε₀) by ring, abs_neg,
            abs_of_pos (by linarith)]
        rw [h1, show (0 : ℝ) - x₀ = -x₀ by ring, Real.norm_eq_abs, abs_neg, abs_of_pos hx₀_pos,
          ← Real.sqrt_eq_rpow, hsqrt_mul]
      · have hxy : x = y := Subtype.ext
          ((Set.mem_singleton_iff.mp hxx₀).trans (Set.mem_singleton_iff.mp hyx₀).symm)
        rw [hxy, sub_self, norm_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hsub_eq : ψ - φ = ψ := sub_zero ψ
  have hsub_lip : (ψ - φ).IsSteinLip hν (1 / 2) :=
    hsub_eq.symm ▸ ⟨Real.sqrt (2 * ε₀ * K₀), hψ_with_half⟩
  have hsub_norm : (ψ - φ).steinLipNorm hν (1 / 2) = Real.sqrt (2 * ε₀ * K₀) := by
    rw [hsub_eq]
    have hψ_lip_half : ψ.IsSteinLip hν (1 / 2) := ⟨Real.sqrt (2 * ε₀ * K₀), hψ_with_half⟩
    refine le_antisymm ((steinLipNorm_le_iff hψ_lip_half).mpr hψ_with_half) ?_
    have hatt := (isSteinLipWith_ofFun_iff hν f).mp (isSteinLipWith_steinLipNorm hψ_lip_half)
    let p₀ : S := ⟨0, Set.mem_insert _ _⟩
    let p₁ : S := ⟨x₀, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    have hrem := hatt.2.2 p₀ p₁
    rw [hf_x₀, hf_zero] at hrem
    have h1 : ‖ε₀ - -ε₀‖ = 2 * ε₀ := by
      rw [sub_neg_eq_add, Real.norm_eq_abs, abs_of_pos (by linarith)]; ring
    rw [h1, show (p₁ : ℝ) - (p₀ : ℝ) = x₀ by simp [p₀, p₁], Real.norm_eq_abs, abs_of_pos hx₀_pos,
      ← Real.sqrt_eq_rpow, ← hsqrt_mul] at hrem
    exact le_of_mul_le_mul_right hrem (Real.sqrt_pos.mpr hx₀_pos)
  have hgt : ε < (ψ - φ).steinLipNorm hν (1 / 2) := by
    rw [hsub_norm]
    exact Real.lt_sqrt_of_sq_lt hsq
  exact ⟨hS_closed, ψ, φ, by rw [evalZero_ofFun]; exact hf_zero,
    by rw [evalZero_ofFun]; exact hf_x₀, rfl,
    hψ_lip1, hφ_lip1, hsub_lip, hφ_norm1, hψ_norm1, hptwise, hsub_norm, hgt⟩

/-- Pointwise closeness on a closed set `B` is strictly weaker than `Lip(1, B, ℝ)` closeness: for
every `ε₀ > 0`, there exist a closed set `B ⊆ ℝ` and `0`-jets `ψ, φ ∈ Lip(1, B, ℝ)` with
`‖ψ^{(0)}(x) - φ^{(0)}(x)‖ ≤ ε₀` for all `x ∈ B`, yet `ε₀ < ‖ψ - φ‖_{Lip(1, B, ℝ)}`. -/
theorem pointwise_close_not_implies_steinLipNorm_close
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)} (hν : TensorPower.IsAdmissibleNorm ν)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ B : Set ℝ, IsClosed B ∧
      ∃ ψ φ : SteinJet ν B ℝ 0,
        ψ.IsSteinLip hν 1 ∧ φ.IsSteinLip hν 1 ∧
        (∀ x : B, ‖ψ.deriv 0 x - φ.deriv 0 x‖ ≤ ε₀) ∧
        ε₀ < (ψ - φ).steinLipNorm hν 1 := by
  have h := lipschitz_sandwich_false_with_fixed_eps0 hν (ε₀ := ε₀) (ε := ε₀) (K₀ := 2 * ε₀)
    hε₀ (by linarith) (by nlinarith)
  rcases h with ⟨hB_closed, ψ, φ, _, _, hφ0, hψ_lip, hφ_lip, _, _, hψ_norm, hptwise, _, _⟩
  refine ⟨_, hB_closed, ψ, φ, hψ_lip, hφ_lip, hptwise, ?_⟩
  rw [hφ0, sub_zero, hψ_norm]
  linarith

/-- Naive local-to-global patching of `steinLipNorm` fails: for any `α ∈ (0, 1)`, on
`S := [0, 1] ∪ [1 + α, 2]` the locally constant `0`-jet `F` equal to `0` on `S₁ := [0, 1]` and
`α` on `S₂ := [1 + α, 2]` satisfies `‖F|_{S₁}‖_{Lip(1)} = 0` and `‖F|_{S₂}‖_{Lip(1)} = α`, yet
`‖F‖_{Lip(1, S, ℝ)} = 1 > α`. -/
theorem local_steinLipNorm_not_patch_global
    {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n ℝ)} (hν : TensorPower.IsAdmissibleNorm ν)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let S₁ : Set ℝ := Set.Icc (0 : ℝ) 1
    let S₂ : Set ℝ := Set.Icc (1 + α) 2
    let S : Set ℝ := S₁ ∪ S₂
    IsClosed S₁ ∧ IsClosed S₂ ∧ IsClosed S ∧
    ∃ F : SteinJet ν S ℝ 0,
      (∀ x : S, (x : ℝ) ∈ S₁ → F.evalZero x = 0) ∧
      (∀ x : S, (x : ℝ) ∈ S₂ → F.evalZero x = α) ∧
      F.IsSteinLip hν 1 ∧
      (F.restrict Set.subset_union_left).steinLipNorm hν 1 = 0 ∧
      (F.restrict Set.subset_union_right).steinLipNorm hν 1 = α ∧
      F.steinLipNorm hν 1 = 1 ∧
      α < F.steinLipNorm hν 1 := by
  classical
  let S₁ : Set ℝ := Set.Icc (0 : ℝ) 1
  let S₂ : Set ℝ := Set.Icc (1 + α) 2
  let S : Set ℝ := S₁ ∪ S₂
  have hS₁_closed : IsClosed S₁ := isClosed_Icc
  have hS₂_closed : IsClosed S₂ := isClosed_Icc
  have hS_closed : IsClosed S := hS₁_closed.union hS₂_closed
  let f : S → ℝ := fun x ↦ if (x : ℝ) ≤ 1 then 0 else α
  let F : SteinJet ν S ℝ 0 := ofFun hν f
  have hf_S₁ : ∀ x : S, (x : ℝ) ∈ S₁ → f x = 0 := fun x hx ↦ ite_eq_left hx.2
  have hf_S₂ : ∀ x : S, (x : ℝ) ∈ S₂ → f x = α := fun x hx ↦
    ite_eq_right (not_le.mpr (by linarith [hα.1, hx.1]))
  have hF_with : F.IsSteinLipWith hν 1 1 := by
    rw [isSteinLipWith_ofFun_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rcases x.2 with hx1 | hx2
      · rw [hf_S₁ x hx1, norm_zero]; exact zero_le_one
      · rw [hf_S₂ x hx2, Real.norm_eq_abs, abs_of_pos hα.1]; exact hα.2.le
    · rw [one_mul, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases x.2 with hx1 | hx2 <;> rcases y.2 with hy1 | hy2
      · rw [hf_S₁ x hx1, hf_S₁ y hy1, sub_self, abs_zero]; exact abs_nonneg _
      · rw [hf_S₁ x hx1, hf_S₂ y hy2, sub_zero, abs_of_pos hα.1,
          abs_of_pos (by linarith [hx1.2, hy2.1, hα.1])]
        linarith [hx1.2, hy2.1]
      · rw [hf_S₂ x hx2, hf_S₁ y hy1, zero_sub, abs_neg, abs_of_pos hα.1,
          abs_of_neg (by linarith [hx2.1, hy1.2, hα.1])]
        linarith [hx2.1, hy1.2]
      · rw [hf_S₂ x hx2, hf_S₂ y hy2, sub_self, abs_zero]; exact abs_nonneg _
  have hF_lip : F.IsSteinLip hν 1 := ⟨1, hF_with⟩
  have hF_left_eq : F.restrict Set.subset_union_left = 0 := by
    refine eq_of_evalZero_eq hν fun x ↦ ?_
    rw [evalZero_restrict, evalZero_ofFun, evalZero_zero]
    exact hf_S₁ ⟨x.1, Set.subset_union_left x.2⟩ x.2
  have hF_left_norm : (F.restrict Set.subset_union_left).steinLipNorm hν 1 = 0 := by
    rw [hF_left_eq, steinLipNorm_zero]
  have hF_right_eq : F.restrict Set.subset_union_right = ofFun hν (fun _ : S₂ ↦ α) := by
    refine eq_of_evalZero_eq hν fun x ↦ ?_
    rw [evalZero_restrict, evalZero_ofFun, evalZero_ofFun]
    exact hf_S₂ ⟨x.1, Set.subset_union_right x.2⟩ x.2
  have hF_right_norm : (F.restrict Set.subset_union_right).steinLipNorm hν 1 = α := by
    rw [hF_right_eq]
    have hwith : (ofFun hν (fun _ : S₂ ↦ α)).IsSteinLipWith hν 1 α := by
      rw [isSteinLipWith_ofFun_iff]
      refine ⟨hα.1.le, fun _ ↦ by rw [Real.norm_eq_abs, abs_of_pos hα.1], fun _ _ ↦ ?_⟩
      rw [sub_self, norm_zero]
      exact mul_nonneg hα.1.le (Real.rpow_nonneg (norm_nonneg _) _)
    have hlip : (ofFun hν (fun _ : S₂ ↦ α)).IsSteinLip hν 1 := ⟨α, hwith⟩
    refine le_antisymm ((steinLipNorm_le_iff hlip).mpr hwith) ?_
    let p : S₂ := ⟨1 + α, le_rfl, by linarith [hα.2]⟩
    have hle := norm_evalZero_le_steinLipNorm hlip p
    simpa only [evalZero_ofFun, Real.norm_eq_abs, abs_of_pos hα.1] using hle
  have hF_norm : F.steinLipNorm hν 1 = 1 := by
    refine le_antisymm ((steinLipNorm_le_iff hF_lip).mpr hF_with) ?_
    have hatt := (isSteinLipWith_ofFun_iff hν f).mp (isSteinLipWith_steinLipNorm hF_lip)
    let x₁ : S := ⟨1, Or.inl ⟨zero_le_one, le_rfl⟩⟩
    let x₂ : S := ⟨1 + α, Or.inr ⟨le_rfl, by linarith [hα.2]⟩⟩
    have hrem := hatt.2.2 x₁ x₂
    rw [hf_S₁ x₁ ⟨zero_le_one, le_rfl⟩, hf_S₂ x₂ ⟨le_rfl, by linarith [hα.2]⟩, sub_zero,
      show (x₂ : ℝ) - (x₁ : ℝ) = α by simp [x₁, x₂], Real.rpow_one, Real.norm_eq_abs,
      abs_of_pos hα.1] at hrem
    have h1 : 1 * α ≤ F.steinLipNorm hν 1 * α := by simpa only [one_mul] using hrem
    exact le_of_mul_le_mul_right h1 hα.1
  exact ⟨hS₁_closed, hS₂_closed, hS_closed, F,
    fun x hx ↦ by rw [evalZero_ofFun]; exact hf_S₁ x hx,
    fun x hx ↦ by rw [evalZero_ofFun]; exact hf_S₂ x hx,
    hF_lip, hF_left_norm, hF_right_norm, hF_norm, hF_norm.symm ▸ hα.2⟩

end Counterexamples

/-! ### Euclidean unit-cube packing and covering volume bounds -/

section UnitCubeCovering

/-- The closed unit hypercube `[0, 1]^d` inside `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 }

/-- Definitional unfolding of `SteinJet.unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = { x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 } := rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The origin belongs to `unitCube d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The unit hypercube `unitCube d` is nonempty. -/
theorem nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩

/-- The unit hypercube `unitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = unitCube d := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, mem_unitCube_iff]
    rfl
  rw [← hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The unit hypercube `unitCube d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := (isCompact_unitCube d).isClosed

/-- The `δ₀`-packing number of `unitCube d` is finite for every `d : ℕ` and `δ₀ > 0`. -/
theorem unitCube_packingNumber_ne_top (d : ℕ) {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) :
    Metric.packingNumber δ₀ (unitCube d) ≠ ⊤ := by
  have hhalf : δ₀ / 2 ≠ 0 := div_ne_zero hδ₀.ne' two_ne_zero
  obtain ⟨N, _, hN_fin, hN_cov⟩ :=
    Metric.exists_finite_isCover_of_isCompact hhalf (isCompact_unitCube d)
  have hlt : Metric.packingNumber δ₀ (unitCube d) < ⊤ := calc
    Metric.packingNumber δ₀ (unitCube d)
      = Metric.packingNumber (2 * (δ₀ / 2)) (unitCube d) := by congr 1; ring
    _ ≤ Metric.externalCoveringNumber (δ₀ / 2) (unitCube d) :=
        Metric.packingNumber_two_mul_le_externalCoveringNumber (δ₀ / 2) (unitCube d)
    _ ≤ N.encard := hN_cov.externalCoveringNumber_le_encard
    _ < ⊤ := Set.encard_lt_top_iff.mpr hN_fin
  exact hlt.ne

/-- Volume upper bound on the `δ₀`-packing number of `unitCube d` for every `d : ℕ` and `δ₀ > 0`. -/
theorem unitCube_packingNumber_le (d : ℕ) {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) :
    ((Metric.packingNumber δ₀ (unitCube d)).toNat : ℝ) ≤
      (2 : ℝ) ^ d / (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        (1 + 1 / (δ₀ : ℝ)) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hcube : unitCube 0 = {0} := by
      ext x
      simp only [mem_unitCube_iff, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim x 0, fun _ i ↦ Fin.elim0 i⟩
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      ext x
      simp [Subsingleton.elim x 0]
    have hvol : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) = 1 := by
      rw [hball, volume_euclideanSpace_eq_dirac, MeasureTheory.Measure.dirac_apply' _
        MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
    rw [hcube, Metric.packingNumber_singleton, hvol]
    norm_num
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hδ₀_pos : (0 : ℝ) < (δ₀ : ℝ) := NNReal.coe_pos.mpr hδ₀
    let r : ℝ := (δ₀ : ℝ) / 2
    have hr_pos : 0 < r := half_pos hδ₀_pos
    have hpack_ne_top : Metric.packingNumber δ₀ (unitCube d) ≠ ⊤ :=
      unitCube_packingNumber_ne_top d hδ₀
    obtain ⟨C, hC_sub, hC_fin, hC_sep, hC_encard⟩ :=
      Metric.exists_set_encard_eq_packingNumber hpack_ne_top
    let F : Finset (EuclideanSpace ℝ (Fin d)) := hC_fin.toFinset
    have hF_coe : (F : Set (EuclideanSpace ℝ (Fin d))) = C := hC_fin.coe_toFinset
    have hF_card : (Metric.packingNumber δ₀ (unitCube d)).toNat = F.card := by
      rw [← hC_encard, ← hF_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
    have hdisj : (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
        (fun x ↦ Metric.ball x r) := by
      intro x hx y hy hxy
      rw [hF_coe] at hx hy
      have hsep : (δ₀ : ℝ≥0∞) < edist x y := hC_sep hx hy hxy
      have hdist : (δ₀ : ℝ) < dist x y := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
        exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)).mp hsep
      refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [Metric.mem_ball, dist_comm] at hzx
      rw [Metric.mem_ball] at hzy
      dsimp only [r] at hzx hzy
      linarith
    let box : Set (EuclideanSpace ℝ (Fin d)) :=
      { y | ∀ i : Fin d, y i ∈ Set.Icc (-r) (1 + r) }
    have hsub_box : (⋃ x ∈ F, Metric.ball x r) ⊆ box := by
      intro y hy
      simp only [Set.mem_iUnion, exists_prop] at hy
      obtain ⟨x, hxF, hyx⟩ := hy
      have hx_cube : x ∈ unitCube d := hC_sub (hF_coe ▸ hxF)
      intro i
      have hcoord : |y i - x i| < r := by
        have h1 : ‖(y - x) i‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
        have h2 : ‖y - x‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hyx
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h1.trans_lt h2
      have hbounds := abs_lt.mp hcoord
      have hxi := hx_cube i
      exact ⟨by linarith [hxi.1, hbounds.1], by linarith [hxi.2, hbounds.2]⟩
    have hvol_box : MeasureTheory.volume box = (ENNReal.ofReal (1 + (δ₀ : ℝ))) ^ d := by
      have hpre : box = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
          Set.Icc (fun _ : Fin d ↦ -r) (fun _ : Fin d ↦ 1 + r) := by
        ext y
        simp only [box, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_preimage, Pi.le_def]
        exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
      rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
      simp only [show (1 + r) - (-r) = 1 + (δ₀ : ℝ) by dsimp only [r]; ring,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hvol_ball_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        MeasureTheory.volume (Metric.ball x r) =
          (ENNReal.ofReal r) ^ d *
            MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      intro x
      rw [EuclideanSpace.volume_ball (Fin d) x r, EuclideanSpace.volume_ball (Fin d) 0 1,
        Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hvol_unit_pos :
        0 < MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [EuclideanSpace.volume_ball (Fin d) 0 1, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
        one_mul, ENNReal.ofReal_pos]
      exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
        (Real.Gamma_pos_of_pos (by positivity))
    have hvol_unit_ne_top :
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
      MeasureTheory.measure_ball_lt_top.ne
    have hvol_unit_toReal_pos :
        0 < (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
      ENNReal.toReal_pos hvol_unit_pos.ne' hvol_unit_ne_top
    have hvol_le : (F.card : ℝ≥0∞) * ((ENNReal.ofReal r) ^ d *
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤
        (ENNReal.ofReal (1 + (δ₀ : ℝ))) ^ d := by
      calc
        (F.card : ℝ≥0∞) * ((ENNReal.ofReal r) ^ d *
            MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
          = ∑ x ∈ F, MeasureTheory.volume (Metric.ball x r) := by
            simp only [hvol_ball_eq, Finset.sum_const, nsmul_eq_mul]
        _ = MeasureTheory.volume (⋃ x ∈ F, Metric.ball x r) :=
            (MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
        _ ≤ MeasureTheory.volume box := MeasureTheory.measure_mono hsub_box
        _ = (ENNReal.ofReal (1 + (δ₀ : ℝ))) ^ d := hvol_box
    have hreal_le : (F.card : ℝ) * (r ^ d *
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) ≤
        (1 + (δ₀ : ℝ)) ^ d := by
      have h1 := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hvol_le
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + (δ₀ : ℝ))]
        using h1
    rw [hF_card]
    let ω := (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    have hden_pos : 0 < r ^ d * ω := mul_pos (pow_pos hr_pos d) hvol_unit_toReal_pos
    have hdiv := (le_div_iff₀ hden_pos).mpr hreal_le
    refine hdiv.trans_eq ?_
    have hident : (1 + (δ₀ : ℝ)) ^ d =
        (2 : ℝ) ^ d * (1 + 1 / (δ₀ : ℝ)) ^ d * r ^ d := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      dsimp only [r]
      field_simp [hδ₀_pos.ne']
      ring
    rw [hident]
    have hr_pow_ne : r ^ d ≠ 0 := (pow_pos hr_pos d).ne'
    have hω_ne : ω ≠ 0 := hvol_unit_toReal_pos.ne'
    change (2 : ℝ) ^ d * (1 + 1 / (δ₀ : ℝ)) ^ d * r ^ d / (r ^ d * ω) =
      (2 : ℝ) ^ d / ω * (1 + 1 / (δ₀ : ℝ)) ^ d
    field_simp [hr_pow_ne, hω_ne]

/-- The `δ₀`-covering number of `unitCube d` is finite for every `d : ℕ` and `δ₀ > 0`. -/
theorem unitCube_coveringNumber_ne_top (d : ℕ) {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) :
    Metric.coveringNumber δ₀ (unitCube d) ≠ ⊤ :=
  ne_top_of_le_ne_top (unitCube_packingNumber_ne_top d hδ₀)
    (Metric.coveringNumber_le_packingNumber δ₀ (unitCube d))

/-- Volume upper bound on the `δ₀`-covering number of `unitCube d` for every `d : ℕ` and
`δ₀ > 0`. -/
theorem unitCube_coveringNumber_le (d : ℕ) {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) :
    ((Metric.coveringNumber δ₀ (unitCube d)).toNat : ℝ) ≤
      (2 : ℝ) ^ d / (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        (1 + 1 / (δ₀ : ℝ)) ^ d := by
  have hle_nat : (Metric.coveringNumber δ₀ (unitCube d)).toNat ≤
      (Metric.packingNumber δ₀ (unitCube d)).toNat :=
    ENat.toNat_le_toNat (Metric.coveringNumber_le_packingNumber δ₀ (unitCube d))
      (unitCube_packingNumber_ne_top d hδ₀)
  exact (Nat.cast_le.mpr hle_nat).trans (unitCube_packingNumber_le d hδ₀)

/-- Existence of a finite internal `δ₀`-cover `S_fin ⊆ unitCube d` with cardinality bounded by the
ceiling of the Euclidean volume covering bound. -/
theorem exists_unitCube_cover_card_le (d : ℕ) {δ₀ : ℝ≥0} (hδ₀ : 0 < δ₀) :
    ∃ S_fin : Finset (EuclideanSpace ℝ (Fin d)),
      (S_fin : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d ∧
      Metric.IsCover δ₀ (unitCube d) (S_fin : Set (EuclideanSpace ℝ (Fin d))) ∧
      S_fin.card ≤ Nat.ceil
        ((2 : ℝ) ^ d /
          (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          (1 + 1 / (δ₀ : ℝ)) ^ d) := by
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_encard⟩ :=
    Metric.exists_set_encard_eq_coveringNumber (unitCube_coveringNumber_ne_top d hδ₀)
  let S_fin : Finset (EuclideanSpace ℝ (Fin d)) := hC_fin.toFinset
  have hS_coe : (S_fin : Set (EuclideanSpace ℝ (Fin d))) = C := hC_fin.coe_toFinset
  have hS_card : S_fin.card = (Metric.coveringNumber δ₀ (unitCube d)).toNat := by
    rw [← hC_encard, ← hS_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
  refine ⟨S_fin, hS_coe.symm ▸ hC_sub, hS_coe.symm ▸ hC_cov, ?_⟩
  rw [hS_card]
  exact Nat.cast_le.mp ((unitCube_coveringNumber_le d hδ₀).trans (Nat.le_ceil _))

end UnitCubeCovering

end SteinJet

end Papers.arxiv_2404_06849
