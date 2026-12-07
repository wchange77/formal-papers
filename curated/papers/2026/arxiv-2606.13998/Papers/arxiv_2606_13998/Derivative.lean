module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Analytic First Derivatives
   of SIDER Interpolation", arXiv:2606.13998v2, https://arxiv.org/abs/2606.13998v2. Original paper
   copyright (c) 2026 Shingyu Leung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Geometry.Sphere.SlerpDeriv
public import Papers.arxiv_2606_13998.Sider

/-!
# Analytic First Derivatives of SIDER Interpolation

In a real inner product space `E`, this module formalizes the recursive analytic first-derivative
theory for `Sider.sider n p : ℝ → Metric.sphere (0 : E) 1`. Applying the total SLERP derivative
`Metric.slerpDeriv` and chain rule `Metric.hasDerivAt_slerp` recursively through the SIDER binary
tree yields the explicit algebraic derivative operator `Sider.siderDeriv`, together with
`Sider.hasDerivAt_sider`, right-endpoint evaluation `Sider.sider_one` (without requiring triple
positivity), interior-node, endpoint, and middle-point specializations, the index-coordinate and
physical-interval reparameterizations (`Sider.siderIndexCurve`, `Sider.siderIndexDeriv`,
`Sider.siderPhysicalCurve`, `Sider.siderPhysicalDeriv`), and intrinsic spherical tangency across all
nonsingular configurations.

## Main declarations

* `Sider.sider_one`: right-endpoint interpolation `sider n p 1 = p ⟨n, _⟩` for `1 ≤ n` under
  `IsSiderNonsingular n p 1` (without requiring `IsSiderTriplePositive`).
* `Sider.siderDeriv`: recursive first-derivative operator for SIDER-`n`, with
  `Sider.siderDeriv_zero_order`, `Sider.siderDeriv_one_order`, `Sider.siderDeriv_two_order`,
  `Sider.siderDeriv_succ_succ_succ`, and `Sider.siderDeriv_eq_slerpDeriv`.
* `Sider.hasDerivAt_sider`, `Sider.deriv_sider`: analytic derivative of `t ↦ (sider n p t : E)`
  under `IsSiderNonsingular n p t`.
* `Sider.interior_node_coeff_sum`, `Sider.siderDeriv_interior_node`,
  `Sider.siderDeriv_interior_node_of_three_le`, `Sider.siderDeriv_zero`,
  `Sider.siderDeriv_zero_of_three_le`, `Sider.siderDeriv_one`,
  `Sider.siderDeriv_one_of_three_le`: node and endpoint specializations of `siderDeriv`.
* `Sider.siderIndexCurve`, `Sider.siderIndexDeriv`, `Sider.hasDerivAt_siderIndexCurve`,
  `Sider.deriv_siderIndexCurve`, `Sider.siderDeriv_middle_point`,
  `Sider.siderDeriv_middle_point_of_three_le`: index-coordinate `ξ = n * t` differentiation and
  middle-point formulas at `t = (j + 1 / 2) / n`.
* `Sider.inner_sider_siderDeriv_eq_zero`, `Sider.siderDeriv_mem_sphereTangentSpace`,
  `Sider.inner_node_siderDeriv_eq_zero`, `Sider.siderDeriv_node_mem_sphereTangentSpace`,
  `Sider.inner_middle_siderDeriv_eq_zero`, `Sider.siderDeriv_middle_mem_sphereTangentSpace`,
  `Sider.inner_middle_siderIndexDeriv_eq_zero`,
  `Sider.siderIndexDeriv_middle_mem_sphereTangentSpace`: intrinsic spherical tangency of
  `siderDeriv` and `siderIndexDeriv`.
* `Sider.siderPhysicalCurve`, `Sider.siderPhysicalDeriv`, `Sider.hasDerivAt_siderPhysicalCurve`,
  `Sider.deriv_siderPhysicalCurve`, `Sider.siderPhysicalDeriv_mem_sphereTangentSpace`: physical
  parameter interval `[T₀, Tₙ]` scaling and tangency.

## Source correspondence

* Shingyu Leung, *"Analytic First Derivatives of SIDER Interpolation"*, `arXiv:2606.13998`
  (`leu26_NoFormat.tex`):
  - Section 3 (`\label{sec:general-recursion}`, `\label{eq:general-recursion}`,
    `\label{eq:interior-node}`, `\label{eq:left-endpoint}`, `\label{eq:right-endpoint}`,
    lines 380–578) and Section 6.1 (`\label{eq:d2-general}`, lines 990–1055):
    `Sider.sider_one`, `Sider.siderDeriv`, `Sider.siderDeriv_eq_slerpDeriv`,
    `Sider.hasDerivAt_sider`, `Sider.deriv_sider`, `Sider.interior_node_coeff_sum`,
    `Sider.siderDeriv_interior_node`, `Sider.siderDeriv_interior_node_of_three_le`,
    `Sider.siderDeriv_zero`, `Sider.siderDeriv_zero_of_three_le`, `Sider.siderDeriv_one`,
    `Sider.siderDeriv_one_of_three_le`.
  - Section 4 (`\label{sec:middle-points}`, `\label{eq:middle-point-general}`, lines 579–703):
    `Sider.siderIndexCurve`, `Sider.siderIndexDeriv`, `Sider.hasDerivAt_siderIndexCurve`,
    `Sider.deriv_siderIndexCurve`, `Sider.siderDeriv_middle_point`,
    `Sider.siderDeriv_middle_point_of_three_le`.
  - Section 5 (`\label{sec:tangent-space}`, `\label{prop:sider-formula-tangent}`,
    `\label{cor:sampling-point-tangent}`, `\label{cor:middle-point-tangent}`, lines 704–985):
    `Sider.inner_sider_siderDeriv_eq_zero`, `Sider.siderDeriv_mem_sphereTangentSpace`,
    `Sider.inner_node_siderDeriv_eq_zero`, `Sider.siderDeriv_node_mem_sphereTangentSpace`,
    `Sider.inner_middle_siderDeriv_eq_zero`, `Sider.siderDeriv_middle_mem_sphereTangentSpace`,
    `Sider.inner_middle_siderIndexDeriv_eq_zero`,
    `Sider.siderIndexDeriv_middle_mem_sphereTangentSpace`.
  - Section 7 Remark 5 (`\label{sec:implementation}`, lines 1539–1545):
    `Sider.siderPhysicalCurve`, `Sider.siderPhysicalDeriv`,
    `Sider.hasDerivAt_siderPhysicalCurve`, `Sider.deriv_siderPhysicalCurve`,
    `Sider.siderPhysicalDeriv_mem_sphereTangentSpace`.
-/

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_13998.Sider

/-! ### Right Endpoint Evaluation (`sider_one`) -/

section RightEndpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Right-endpoint evaluation of `sider`: for every `1 ≤ n`, under `IsSiderNonsingular n p 1`
(without requiring `IsSiderTriplePositive p`), `sider n p 1 = p ⟨n, Nat.lt_succ_self n⟩`. -/
theorem sider_one :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {p : Fin (n + 1) → sphere (0 : E) 1},
      IsSiderNonsingular n p 1 → sider n p 1 = p ⟨n, Nat.lt_succ_self n⟩
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, _, p, hns => by
      rw [sider_one_order, slerp_one ((isSiderNonsingular_one p 1).1 hns)]
      rfl
  | 2, _, p, hns => by
      rw [sider_two_order]
      exact sider2_one hns.innerRight hns.outer2
  | n + 3, _, p, hns => by
      have hR : IsSiderNonsingular (n + 2) (siderRightData p) 1 := by
        simpa only [siderRightParam_one (by omega : 2 ≤ n + 3)] using hns.right
      rw [sider_succ_succ_succ, slerp_one hns.outer, siderRightParam_one (by omega)]
      have ih := sider_one (by omega : 1 ≤ n + 2) hR
      rw [siderRightData_apply] at ih
      exact ih.trans (congrArg p (Fin.ext rfl))

end RightEndpoint

/-! ### Recursive First-Derivative Operator (`siderDeriv`) -/

section RecursiveDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Recursive analytic first-derivative operator for SIDER-`n` on `sphere (0 : E) 1` with respect
to the normalized parameter `t`. -/
noncomputable def siderDeriv :
    (n : ℕ) → (Fin (n + 1) → sphere (0 : E) 1) → ℝ → E
  | 0, _, _ => 0
  | 1, p, t => slerpDeriv (p 0) (p 1) t 0 0 1
  | 2, p, t =>
      slerpDeriv (sider2LeftInner p t) (sider2RightInner p t) t
        (slerpDeriv (p 0) (sider2LeftCtrl p) t 0 0 1)
        (slerpDeriv (sider2RightCtrl p) (p 2) t 0 0 1) 1
  | n + 3, p, t =>
      slerpDeriv
        (sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t))
        (sider (n + 2) (siderRightData p) (siderRightParam (n + 3) t))
        t
        (((n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ)) •
          siderDeriv (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t))
        (((n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ)) •
          siderDeriv (n + 2) (siderRightData p) (siderRightParam (n + 3) t))
        1

/-- Base case `n = 0`: `siderDeriv 0 p t = 0`. -/
@[simp, grind =]
theorem siderDeriv_zero_order (p : Fin 1 → sphere (0 : E) 1) (t : ℝ) :
    siderDeriv 0 p t = 0 :=
  (rfl)

/-- Base case `n = 1`: `siderDeriv 1 p t = slerpDeriv (p 0) (p 1) t 0 0 1`. -/
theorem siderDeriv_one_order (p : Fin 2 → sphere (0 : E) 1) (t : ℝ) :
    siderDeriv 1 p t = slerpDeriv (p 0) (p 1) t 0 0 1 :=
  (rfl)

/-- Base case `n = 2`: `siderDeriv 2 p t` via inner and outer `slerpDeriv` applications. -/
theorem siderDeriv_two_order (p : Fin 3 → sphere (0 : E) 1) (t : ℝ) :
    siderDeriv 2 p t =
      slerpDeriv (sider2LeftInner p t) (sider2RightInner p t) t
        (slerpDeriv (p 0) (sider2LeftCtrl p) t 0 0 1)
        (slerpDeriv (sider2RightCtrl p) (p 2) t 0 0 1) 1 :=
  (rfl)

/-- Inductive step `n + 3`: `siderDeriv (n + 3) p t` in terms of the left and right
`(n + 2)`-order branches. -/
theorem siderDeriv_succ_succ_succ (n : ℕ) (p : Fin (n + 4) → sphere (0 : E) 1) (t : ℝ) :
    siderDeriv (n + 3) p t =
      slerpDeriv
        (sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t))
        (sider (n + 2) (siderRightData p) (siderRightParam (n + 3) t))
        t
        (((n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ)) •
          siderDeriv (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t))
        (((n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ)) •
          siderDeriv (n + 2) (siderRightData p) (siderRightParam (n + 3) t))
        1 :=
  (rfl)

/-- General recursive unfolding of `siderDeriv n p t` for any `3 ≤ n`. -/
theorem siderDeriv_eq_slerpDeriv {n : ℕ} (hn : 3 ≤ n) (p : Fin (n + 1) → sphere (0 : E) 1)
    (t : ℝ) :
    siderDeriv n p t =
      slerpDeriv
        (sider (n - 1) (p ∘ Fin.castSucc ∘ Fin.cast (by omega)) (siderLeftParam n t))
        (sider (n - 1) (p ∘ Fin.succ ∘ Fin.cast (by omega)) (siderRightParam n t))
        t
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) •
          siderDeriv (n - 1) (p ∘ Fin.castSucc ∘ Fin.cast (by omega)) (siderLeftParam n t))
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) •
          siderDeriv (n - 1) (p ∘ Fin.succ ∘ Fin.cast (by omega)) (siderRightParam n t))
        1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [siderDeriv_succ_succ_succ]
  have hcast : ((m + 3 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
  have hsub : m + 3 - 1 = m + 2 := by omega
  simp only [hcast, hsub]
  rfl

end RecursiveDeriv

/-! ### Analytic Derivative Theorem (`hasDerivAt_sider`, `deriv_sider`) -/

section AnalyticDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Analytic first-derivative theorem for SIDER-`n`: at any nonsingular parameter `t`
(`IsSiderNonsingular n p t`), `s ↦ (sider n p s : E)` has derivative `siderDeriv n p t` at `t`. -/
theorem hasDerivAt_sider :
    ∀ {n : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1} {t : ℝ},
      IsSiderNonsingular n p t →
      HasDerivAt (fun s ↦ (sider n p s : E)) (siderDeriv n p t) t
  | 0, p, t, _ => by
      simpa only [sider_zero_order, siderDeriv_zero_order] using hasDerivAt_const t (p 0 : E)
  | 1, p, t, hns => by
      simpa only [sider_one_order, siderDeriv_one_order] using
        hasDerivAt_slerp_const ((isSiderNonsingular_one p t).1 hns) t
  | 2, p, t, hns => by
      have hA : HasDerivAt (fun s ↦ (sider2LeftInner p s : E))
          (slerpDeriv (p 0) (sider2LeftCtrl p) t 0 0 1) t := by
        simpa only [sider2LeftInner_def] using hasDerivAt_slerp_const hns.innerLeft t
      have hB : HasDerivAt (fun s ↦ (sider2RightInner p s : E))
          (slerpDeriv (sider2RightCtrl p) (p 2) t 0 0 1) t := by
        simpa only [sider2RightInner_def] using hasDerivAt_slerp_const hns.innerRight t
      have hS := hasDerivAt_slerp hA hB (hasDerivAt_id t) hns.outer2
      simpa only [sider_two_order, sider2_def, siderDeriv_two_order, id_eq] using hS
  | n + 3, p, t, hns => by
      have hL_raw := (hasDerivAt_sider hns.left).scomp t (hasDerivAt_siderLeftParam (n + 3) t)
      have hR_raw := (hasDerivAt_sider hns.right).scomp t (hasDerivAt_siderRightParam (n + 3) t)
      have hratio : (((n + 3 : ℕ) : ℝ) / ((n + 3 - 1 : ℕ) : ℝ)) =
          (n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ) := by
        rw [show n + 3 - 1 = n + 2 by omega]
        push_cast
        ring
      have hL : HasDerivAt
          (fun s ↦ (sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) s) : E))
          (((n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ)) •
            siderDeriv (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t)) t :=
        hratio ▸ hL_raw
      have hR : HasDerivAt
          (fun s ↦ (sider (n + 2) (siderRightData p) (siderRightParam (n + 3) s) : E))
          (((n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ)) •
            siderDeriv (n + 2) (siderRightData p) (siderRightParam (n + 3) t)) t :=
        hratio ▸ hR_raw
      have hS := hasDerivAt_slerp hL hR (hasDerivAt_id t) hns.outer
      simpa only [sider_succ_succ_succ, siderDeriv_succ_succ_succ, id_eq] using hS

/-- `deriv` form of `hasDerivAt_sider` under `IsSiderNonsingular n p t`. -/
theorem deriv_sider {n : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1} {t : ℝ}
    (hns : IsSiderNonsingular n p t) :
    deriv (fun s ↦ (sider n p s : E)) t = siderDeriv n p t :=
  (hasDerivAt_sider hns).deriv

end AnalyticDeriv

/-! ### Interior Node and Endpoint Derivative Specializations -/

section NodeAndEndpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sum of the interior-node chain-rule weights `(n - j) / (n - 1) + j / (n - 1) = n / (n - 1)`
for `2 ≤ n` and `j ≤ n`. -/
theorem interior_node_coeff_sum {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n) :
    ((n - j : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) + (j : ℝ) / ((n - 1 : ℕ) : ℝ) =
      (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← add_div, div_eq_div_iff hne hne, ← Nat.cast_add, Nat.sub_add_cancel hj]

private lemma isSiderNonsingular_node_left {n : ℕ} {p : Fin (n + 4) → sphere (0 : E) 1}
    (hns : ∀ k : Fin (n + 4), IsSiderNonsingular (n + 3) p ((k : ℝ) / (n + 3 : ℕ))) :
    ∀ k : Fin (n + 3),
      IsSiderNonsingular (n + 2) (siderLeftData p) ((k : ℝ) / (n + 2 : ℕ)) := fun k ↦ by
  have hk := (hns k.castSucc).left
  rwa [Fin.val_castSucc, siderLeftParam_node (by positivity),
    show n + 3 - 1 = n + 2 by omega] at hk

private lemma isSiderNonsingular_node_right {n : ℕ} {p : Fin (n + 4) → sphere (0 : E) 1}
    (hns : ∀ k : Fin (n + 4), IsSiderNonsingular (n + 3) p ((k : ℝ) / (n + 3 : ℕ))) :
    ∀ k : Fin (n + 3),
      IsSiderNonsingular (n + 2) (siderRightData p) ((k : ℝ) / (n + 2 : ℕ)) := fun k ↦ by
  have hk := (hns k.succ).right
  rwa [Fin.val_succ, Nat.cast_add, Nat.cast_one, siderRightParam_node (by positivity),
    add_sub_cancel_right, show n + 3 - 1 = n + 2 by omega] at hk

/-- Interior interpolation-node formula (`1 ≤ j < n + 3`): at `t = j / (n + 3)`, both lower-order
branches meet at `p j`, reducing `siderDeriv (n + 3) p (j / (n + 3))` to a chain-rule weighted
combination of the left and right `(n + 2)`-order branch derivatives. -/
theorem siderDeriv_interior_node {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n + 3)
    {p : Fin (n + 4) → sphere (0 : E) 1} (htp : IsSiderTriplePositive p)
    (hns : ∀ k : Fin (n + 4), IsSiderNonsingular (n + 3) p ((k : ℝ) / (n + 3 : ℕ))) :
    siderDeriv (n + 3) p ((j : ℝ) / (n + 3 : ℕ)) =
      (((n + 3 - j : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) •
        siderDeriv (n + 2) (siderLeftData p) ((j : ℝ) / (n + 2 : ℕ)) +
      ((j : ℝ) / ((n + 2 : ℕ) : ℝ)) •
        siderDeriv (n + 2) (siderRightData p) (((j - 1 : ℕ) : ℝ) / (n + 2 : ℕ)) := by
  have hsub : n + 3 - 1 = n + 2 := by omega
  have hLp : siderLeftParam (n + 3) ((j : ℝ) / (n + 3 : ℕ)) = (j : ℝ) / (n + 2 : ℕ) := by
    rw [siderLeftParam_node (by positivity), hsub]
  have hRp : siderRightParam (n + 3) ((j : ℝ) / (n + 3 : ℕ)) =
      ((j - 1 : ℕ) : ℝ) / (n + 2 : ℕ) := by
    rw [siderRightParam_node (by positivity), hsub, Nat.cast_sub hj1, Nat.cast_one]
  let jL : Fin (n + 3) := ⟨j, by omega⟩
  let jR : Fin (n + 3) := ⟨j - 1, by omega⟩
  have hA : sider (n + 2) (siderLeftData p) ((j : ℝ) / (n + 2 : ℕ)) = p ⟨j, by omega⟩ := by
    have h := sider_node_eq (by omega : 2 ≤ n + 2) (siderLeftData p) htp.left
      (isSiderNonsingular_node_left hns) jL
    rw [siderLeftData_apply] at h
    exact h.trans (congrArg p (Fin.ext rfl))
  have hB : sider (n + 2) (siderRightData p) (((j - 1 : ℕ) : ℝ) / (n + 2 : ℕ)) =
      p ⟨j, by omega⟩ := by
    have h := sider_node_eq (by omega : 2 ≤ n + 2) (siderRightData p) htp.right
      (isSiderNonsingular_node_right hns) jR
    rw [siderRightData_apply] at h
    exact h.trans (congrArg p (Fin.ext (by simp [jR]; omega)))
  rw [siderDeriv_succ_succ_succ, hLp, hRp, hA, hB, slerpDeriv_self, smul_smul, smul_smul]
  have hn3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcast3 : (n + 3 : ℝ) = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
  have hsubj : ((n + 3 - j : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub (by omega : j ≤ n + 3)]
  have hcL : (1 - (j : ℝ) / ((n + 3 : ℕ) : ℝ)) * ((n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ)) =
      ((n + 3 - j : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
    rw [hcast3, hsubj]
    field_simp [hn3, hn2]
  have hcR : (j : ℝ) / ((n + 3 : ℕ) : ℝ) * ((n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ)) =
      (j : ℝ) / ((n + 2 : ℕ) : ℝ) := by
    rw [hcast3]
    field_simp [hn3, hn2]
  rw [hcL, hcR]

/-- General `3 ≤ n` form of `siderDeriv_interior_node` for `1 ≤ j < n`. -/
theorem siderDeriv_interior_node_of_three_le {n j : ℕ} (hn : 3 ≤ n) (hj1 : 1 ≤ j) (hj2 : j < n)
    {p : Fin (n + 1) → sphere (0 : E) 1} (htp : IsSiderTriplePositive p)
    (hns : ∀ k : Fin (n + 1), IsSiderNonsingular n p ((k : ℝ) / n)) :
    siderDeriv n p ((j : ℝ) / n) =
      (((n - j : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) •
        siderDeriv (n - 1) (p ∘ Fin.castSucc ∘ Fin.cast (by omega))
          ((j : ℝ) / ((n - 1 : ℕ) : ℝ)) +
      ((j : ℝ) / ((n - 1 : ℕ) : ℝ)) •
        siderDeriv (n - 1) (p ∘ Fin.succ ∘ Fin.cast (by omega))
          (((j - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact siderDeriv_interior_node hj1 hj2 htp hns

/-- Left-endpoint formula at `t = 0`: `siderDeriv (n + 3) p 0` splits into the rescaled left
branch derivative at `0` plus `sphereLog (p 0)` directed toward the extrapolated right branch at
`-((n + 2 : ℕ) : ℝ)⁻¹`. -/
theorem siderDeriv_zero {n : ℕ} {p : Fin (n + 4) → sphere (0 : E) 1}
    (hns : IsSiderNonsingular (n + 3) p 0) :
    siderDeriv (n + 3) p 0 =
      (((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) • siderDeriv (n + 2) (siderLeftData p) 0 +
        sphereLog (p 0) (sider (n + 2) (siderRightData p) (-((n + 2 : ℕ) : ℝ)⁻¹)) := by
  have hsub : n + 3 - 1 = n + 2 := by omega
  have houter := hns.outer
  have hA : sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) 0) = p 0 := by
    rw [siderLeftParam_zero, sider_zero, siderLeftData_apply, Fin.castSucc_zero]
  have hB : sider (n + 2) (siderRightData p) (siderRightParam (n + 3) 0) =
      sider (n + 2) (siderRightData p) (-((n + 2 : ℕ) : ℝ)⁻¹) := by
    rw [siderRightParam_zero, hsub]
  rw [hA, hB] at houter
  rw [siderDeriv_succ_succ_succ, hA, hB, siderLeftParam_zero, slerpDeriv_zero_left houter,
    one_smul]
  have hcast3 : (n + 3 : ℝ) = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast3]

/-- General `3 ≤ n` form of `siderDeriv_zero`. -/
theorem siderDeriv_zero_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {p : Fin (n + 1) → sphere (0 : E) 1} (hns : IsSiderNonsingular n p 0) :
    siderDeriv n p 0 =
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) •
        siderDeriv (n - 1) (p ∘ Fin.castSucc ∘ Fin.cast (by omega)) 0 +
        sphereLog (p 0)
          (sider (n - 1) (p ∘ Fin.succ ∘ Fin.cast (by omega)) (-((n - 1 : ℕ) : ℝ)⁻¹)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact siderDeriv_zero hns

/-- Right-endpoint formula at `t = 1`: `siderDeriv (n + 3) p 1` splits into the rescaled right
branch derivative at `1` minus `sphereLog (p ⟨n + 3, _⟩)` directed toward the extrapolated left
branch at `(n + 3) / (n + 2)`. -/
theorem siderDeriv_one {n : ℕ} {p : Fin (n + 4) → sphere (0 : E) 1}
    (hns : IsSiderNonsingular (n + 3) p 1) :
    siderDeriv (n + 3) p 1 =
      (((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) • siderDeriv (n + 2) (siderRightData p) 1 -
        sphereLog (p ⟨n + 3, Nat.lt_succ_self _⟩)
          (sider (n + 2) (siderLeftData p) (((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ))) := by
  have hsub : n + 3 - 1 = n + 2 := by omega
  have houter := hns.outer
  have hR_ns : IsSiderNonsingular (n + 2) (siderRightData p) 1 := by
    simpa only [siderRightParam_one (by omega : 2 ≤ n + 3)] using hns.right
  have hA : sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) 1) =
      sider (n + 2) (siderLeftData p) (((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
    rw [siderLeftParam_one, hsub]
  have hB : sider (n + 2) (siderRightData p) (siderRightParam (n + 3) 1) =
      p ⟨n + 3, Nat.lt_succ_self _⟩ := by
    rw [siderRightParam_one (by omega : 2 ≤ n + 3)]
    exact (sider_one (by omega : 1 ≤ n + 2) hR_ns).trans (congrArg p (Fin.ext rfl))
  rw [hA, hB] at houter
  rw [siderDeriv_succ_succ_succ, hA, hB, siderRightParam_one (by omega : 2 ≤ n + 3),
    slerpDeriv_one_right houter, one_smul]
  have hcast3 : (n + 3 : ℝ) = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast3]

/-- General `3 ≤ n` form of `siderDeriv_one`. -/
theorem siderDeriv_one_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {p : Fin (n + 1) → sphere (0 : E) 1} (hns : IsSiderNonsingular n p 1) :
    siderDeriv n p 1 =
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) •
        siderDeriv (n - 1) (p ∘ Fin.succ ∘ Fin.cast (by omega)) 1 -
        sphereLog (p ⟨n, Nat.lt_succ_self n⟩)
          (sider (n - 1) (p ∘ Fin.castSucc ∘ Fin.cast (by omega))
            ((n : ℝ) / ((n - 1 : ℕ) : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact siderDeriv_one hns

end NodeAndEndpoint

/-! ### Index Coordinate and Middle-Point Derivatives -/

section MiddlePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- SIDER-`n` curve expressed in the index coordinate `ξ = n * t`. -/
noncomputable def siderIndexCurve (n : ℕ) (p : Fin (n + 1) → sphere (0 : E) 1) (ξ : ℝ) :
    sphere (0 : E) 1 :=
  sider n p (ξ / n)

/-- First derivative of `siderIndexCurve` with respect to the index coordinate `ξ = n * t`,
equal to `(1 / n) • siderDeriv n p (ξ / n)`. -/
noncomputable def siderIndexDeriv (n : ℕ) (p : Fin (n + 1) → sphere (0 : E) 1) (ξ : ℝ) : E :=
  (1 / (n : ℝ)) • siderDeriv n p (ξ / n)

/-- Definitional unfolding of `Sider.siderIndexCurve`. -/
theorem siderIndexCurve_def (n : ℕ) (p : Fin (n + 1) → sphere (0 : E) 1) (ξ : ℝ) :
    siderIndexCurve n p ξ = sider n p (ξ / n) :=
  (rfl)

/-- Definitional unfolding of `Sider.siderIndexDeriv`. -/
theorem siderIndexDeriv_def (n : ℕ) (p : Fin (n + 1) → sphere (0 : E) 1) (ξ : ℝ) :
    siderIndexDeriv n p ξ = (1 / (n : ℝ)) • siderDeriv n p (ξ / n) :=
  (rfl)

/-- Chain-rule derivative of `siderIndexCurve` with respect to `ξ` under
`IsSiderNonsingular n p (ξ / n)`. -/
theorem hasDerivAt_siderIndexCurve {n : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1} {ξ : ℝ}
    (hns : IsSiderNonsingular n p (ξ / n)) :
    HasDerivAt (fun x ↦ (siderIndexCurve n p x : E)) (siderIndexDeriv n p ξ) ξ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x / n) (1 / (n : ℝ)) ξ :=
    (hasDerivAt_id' ξ).div_const (n : ℝ)
  simp only [siderIndexCurve_def, siderIndexDeriv_def]
  exact (hasDerivAt_sider hns).scomp ξ hlin

/-- `deriv` form of `hasDerivAt_siderIndexCurve`. -/
theorem deriv_siderIndexCurve {n : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1} {ξ : ℝ}
    (hns : IsSiderNonsingular n p (ξ / n)) :
    deriv (fun x ↦ (siderIndexCurve n p x : E)) ξ = siderIndexDeriv n p ξ :=
  (hasDerivAt_siderIndexCurve hns).deriv

/-- General middle-point formula (`t = (j + 1 / 2) / (n + 3)`): expresses `siderDeriv (n + 3) p t`
via `slerpDeriv` on the shifted branch evaluations at `(j + 1 / 2) / (n + 2)` and
`(j - 1 / 2) / (n + 2)`. -/
theorem siderDeriv_middle_point (n j : ℕ) (p : Fin (n + 4) → sphere (0 : E) 1) :
    siderDeriv (n + 3) p (((j : ℝ) + 1 / 2) / (n + 3 : ℕ)) =
      slerpDeriv
        (sider (n + 2) (siderLeftData p) (((j : ℝ) + 1 / 2) / (n + 2 : ℕ)))
        (sider (n + 2) (siderRightData p) (((j : ℝ) - 1 / 2) / (n + 2 : ℕ)))
        (((j : ℝ) + 1 / 2) / (n + 3 : ℕ))
        ((((n + 3 : ℕ) : ℝ) / (n + 2 : ℕ)) •
          siderDeriv (n + 2) (siderLeftData p) (((j : ℝ) + 1 / 2) / (n + 2 : ℕ)))
        ((((n + 3 : ℕ) : ℝ) / (n + 2 : ℕ)) •
          siderDeriv (n + 2) (siderRightData p) (((j : ℝ) - 1 / 2) / (n + 2 : ℕ)))
        1 := by
  have hsub : n + 3 - 1 = n + 2 := by omega
  have hLp : siderLeftParam (n + 3) (((j : ℝ) + 1 / 2) / (n + 3 : ℕ)) =
      ((j : ℝ) + 1 / 2) / (n + 2 : ℕ) := by
    rw [siderLeftParam_middle (by positivity), hsub]
  have hRp : siderRightParam (n + 3) (((j : ℝ) + 1 / 2) / (n + 3 : ℕ)) =
      ((j : ℝ) - 1 / 2) / (n + 2 : ℕ) := by
    rw [siderRightParam_middle (by positivity), hsub]
  have hcast3 : (n + 3 : ℝ) = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [siderDeriv_succ_succ_succ, hLp, hRp, hcast3]

/-- General `3 ≤ n` form of `siderDeriv_middle_point`. -/
theorem siderDeriv_middle_point_of_three_le {n : ℕ} (hn : 3 ≤ n) (j : ℕ)
    (p : Fin (n + 1) → sphere (0 : E) 1) :
    siderDeriv n p (((j : ℝ) + 1 / 2) / n) =
      slerpDeriv
        (sider (n - 1) (p ∘ Fin.castSucc ∘ Fin.cast (by omega))
          (((j : ℝ) + 1 / 2) / ((n - 1 : ℕ) : ℝ)))
        (sider (n - 1) (p ∘ Fin.succ ∘ Fin.cast (by omega))
          (((j : ℝ) - 1 / 2) / ((n - 1 : ℕ) : ℝ)))
        (((j : ℝ) + 1 / 2) / n)
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) •
          siderDeriv (n - 1) (p ∘ Fin.castSucc ∘ Fin.cast (by omega))
            (((j : ℝ) + 1 / 2) / ((n - 1 : ℕ) : ℝ)))
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) •
          siderDeriv (n - 1) (p ∘ Fin.succ ∘ Fin.cast (by omega))
            (((j : ℝ) - 1 / 2) / ((n - 1 : ℕ) : ℝ)))
        1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact siderDeriv_middle_point m j p

end MiddlePoints

/-! ### Intrinsic Tangency of `siderDeriv` to the Unit Sphere -/

section TangentSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algebraic tangency preservation of the recursive SIDER derivative formula: under
`IsSiderNonsingular n p t`, `⟪(sider n p t : E), siderDeriv n p t⟫ = 0`. -/
theorem inner_sider_siderDeriv_eq_zero :
    ∀ {n : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1} {t : ℝ},
      IsSiderNonsingular n p t →
      ⟪(sider n p t : E), siderDeriv n p t⟫ = 0
  | 0, p, t, _ => by
      rw [siderDeriv_zero_order, inner_zero_right]
  | 1, p, t, hns => by
      rw [sider_one_order, siderDeriv_one_order]
      exact inner_slerp_slerpDeriv_eq_zero ((isSiderNonsingular_one p t).1 hns)
        (inner_zero_right _) (inner_zero_right _) t 1
  | 2, p, t, hns => by
      have hu : ⟪(sider2LeftInner p t : E), slerpDeriv (p 0) (sider2LeftCtrl p) t 0 0 1⟫ = 0 := by
        rw [sider2LeftInner_def]
        exact inner_slerp_slerpDeriv_eq_zero hns.innerLeft
          (inner_zero_right _) (inner_zero_right _) t 1
      have hv : ⟪(sider2RightInner p t : E),
          slerpDeriv (sider2RightCtrl p) (p 2) t 0 0 1⟫ = 0 := by
        rw [sider2RightInner_def]
        exact inner_slerp_slerpDeriv_eq_zero hns.innerRight
          (inner_zero_right _) (inner_zero_right _) t 1
      rw [sider_two_order, sider2_def, siderDeriv_two_order]
      exact inner_slerp_slerpDeriv_eq_zero hns.outer2 hu hv t 1
  | n + 3, p, t, hns => by
      have ihL : ⟪(sider (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t) : E),
          ((n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ)) •
            siderDeriv (n + 2) (siderLeftData p) (siderLeftParam (n + 3) t)⟫ = 0 := by
        rw [real_inner_smul_right, inner_sider_siderDeriv_eq_zero hns.left, mul_zero]
      have ihR : ⟪(sider (n + 2) (siderRightData p) (siderRightParam (n + 3) t) : E),
          ((n + 3 : ℝ) / ((n + 2 : ℕ) : ℝ)) •
            siderDeriv (n + 2) (siderRightData p) (siderRightParam (n + 3) t)⟫ = 0 := by
        rw [real_inner_smul_right, inner_sider_siderDeriv_eq_zero hns.right, mul_zero]
      rw [sider_succ_succ_succ, siderDeriv_succ_succ_succ]
      exact inner_slerp_slerpDeriv_eq_zero hns.outer ihL ihR t 1

/-- Submodule tangency form of `inner_sider_siderDeriv_eq_zero`: `siderDeriv n p t` lies in
`sphereTangentSpace (sider n p t)` whenever `IsSiderNonsingular n p t`. -/
theorem siderDeriv_mem_sphereTangentSpace {n : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1} {t : ℝ}
    (hns : IsSiderNonsingular n p t) :
    siderDeriv n p t ∈ sphereTangentSpace (sider n p t) :=
  mem_sphereTangentSpace.2 (inner_sider_siderDeriv_eq_zero hns)

/-- At each interpolation node `j / n` (`2 ≤ n`), under `IsSiderTriplePositive p` and nodewise
nonsingularity, `siderDeriv n p (j / n)` is orthogonal to the data point `p j`. -/
theorem inner_node_siderDeriv_eq_zero {n : ℕ} (hn : 2 ≤ n) {p : Fin (n + 1) → sphere (0 : E) 1}
    (htp : IsSiderTriplePositive p)
    (hns : ∀ k : Fin (n + 1), IsSiderNonsingular n p ((k : ℝ) / n)) (j : Fin (n + 1)) :
    ⟪(p j : E), siderDeriv n p ((j : ℝ) / n)⟫ = 0 := by
  rw [← sider_node_eq hn p htp hns j]
  exact inner_sider_siderDeriv_eq_zero (hns j)

/-- At each interpolation node `j / n` (`2 ≤ n`), under `IsSiderTriplePositive p` and nodewise
nonsingularity, `siderDeriv n p (j / n)` belongs to `sphereTangentSpace (p j)`. -/
theorem siderDeriv_node_mem_sphereTangentSpace {n : ℕ} (hn : 2 ≤ n)
    {p : Fin (n + 1) → sphere (0 : E) 1} (htp : IsSiderTriplePositive p)
    (hns : ∀ k : Fin (n + 1), IsSiderNonsingular n p ((k : ℝ) / n)) (j : Fin (n + 1)) :
    siderDeriv n p ((j : ℝ) / n) ∈ sphereTangentSpace (p j) :=
  mem_sphereTangentSpace.2 (inner_node_siderDeriv_eq_zero hn htp hns j)

/-- At a middle point `t = (j + 1 / 2) / n`, `siderDeriv n p t` is orthogonal to the reconstructed
middle value `sider n p t` whenever `IsSiderNonsingular n p t`. -/
theorem inner_middle_siderDeriv_eq_zero {n j : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1}
    (hns : IsSiderNonsingular n p (((j : ℝ) + 1 / 2) / n)) :
    ⟪(sider n p (((j : ℝ) + 1 / 2) / n) : E), siderDeriv n p (((j : ℝ) + 1 / 2) / n)⟫ = 0 :=
  inner_sider_siderDeriv_eq_zero hns

/-- Submodule tangency at a middle point: `siderDeriv n p ((j + 1 / 2) / n)` lies in
`sphereTangentSpace (sider n p ((j + 1 / 2) / n))`. -/
theorem siderDeriv_middle_mem_sphereTangentSpace {n j : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1}
    (hns : IsSiderNonsingular n p (((j : ℝ) + 1 / 2) / n)) :
    siderDeriv n p (((j : ℝ) + 1 / 2) / n) ∈
      sphereTangentSpace (sider n p (((j : ℝ) + 1 / 2) / n)) :=
  siderDeriv_mem_sphereTangentSpace hns

/-- Index-coordinate tangency at a middle point `ξ = j + 1 / 2`: `siderIndexDeriv n p (j + 1 / 2)`
is orthogonal to `sider n p ((j + 1 / 2) / n)`. -/
theorem inner_middle_siderIndexDeriv_eq_zero {n j : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1}
    (hns : IsSiderNonsingular n p (((j : ℝ) + 1 / 2) / n)) :
    ⟪(sider n p (((j : ℝ) + 1 / 2) / n) : E),
        siderIndexDeriv n p ((j : ℝ) + 1 / 2)⟫ = 0 := by
  rw [siderIndexDeriv_def, real_inner_smul_right, inner_middle_siderDeriv_eq_zero hns, mul_zero]

/-- Submodule form of index-coordinate tangency at a middle point `ξ = j + 1 / 2`. -/
theorem siderIndexDeriv_middle_mem_sphereTangentSpace {n j : ℕ}
    {p : Fin (n + 1) → sphere (0 : E) 1}
    (hns : IsSiderNonsingular n p (((j : ℝ) + 1 / 2) / n)) :
    siderIndexDeriv n p ((j : ℝ) + 1 / 2) ∈
      sphereTangentSpace (sider n p (((j : ℝ) + 1 / 2) / n)) :=
  mem_sphereTangentSpace.2 (inner_middle_siderIndexDeriv_eq_zero hns)

end TangentSpace

/-! ### Physical Parameter Interval Scaling -/

section PhysicalInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- SIDER-`n` curve parameterized over a physical interval `[T₀, Tₙ]` via
`t = (T - T₀) / (Tₙ - T₀)`. -/
noncomputable def siderPhysicalCurve (n : ℕ) (p : Fin (n + 1) → sphere (0 : E) 1)
    (T₀ Tₙ T : ℝ) : sphere (0 : E) 1 :=
  sider n p ((T - T₀) / (Tₙ - T₀))

/-- Analytic first derivative of `siderPhysicalCurve` with respect to physical parameter `T`, given
by `(1 / (Tₙ - T₀)) • siderDeriv n p ((T - T₀) / (Tₙ - T₀))`. -/
noncomputable def siderPhysicalDeriv (n : ℕ) (p : Fin (n + 1) → sphere (0 : E) 1)
    (T₀ Tₙ T : ℝ) : E :=
  (1 / (Tₙ - T₀)) • siderDeriv n p ((T - T₀) / (Tₙ - T₀))

/-- Definitional unfolding of `Sider.siderPhysicalCurve`. -/
theorem siderPhysicalCurve_def (n : ℕ) (p : Fin (n + 1) → sphere (0 : E) 1) (T₀ Tₙ T : ℝ) :
    siderPhysicalCurve n p T₀ Tₙ T = sider n p ((T - T₀) / (Tₙ - T₀)) :=
  (rfl)

/-- Definitional unfolding of `Sider.siderPhysicalDeriv`. -/
theorem siderPhysicalDeriv_def (n : ℕ) (p : Fin (n + 1) → sphere (0 : E) 1) (T₀ Tₙ T : ℝ) :
    siderPhysicalDeriv n p T₀ Tₙ T = (1 / (Tₙ - T₀)) • siderDeriv n p ((T - T₀) / (Tₙ - T₀)) :=
  (rfl)

/-- Chain-rule derivative of `siderPhysicalCurve` over a non-degenerate physical interval
`T₀ ≠ Tₙ` at any nonsingular parameter `T`. -/
theorem hasDerivAt_siderPhysicalCurve {n : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1}
    {T₀ Tₙ T : ℝ} (hT : T₀ ≠ Tₙ) (hns : IsSiderNonsingular n p ((T - T₀) / (Tₙ - T₀))) :
    HasDerivAt (fun τ ↦ (siderPhysicalCurve n p T₀ Tₙ τ : E))
      (siderPhysicalDeriv n p T₀ Tₙ T) T := by
  have hne : Tₙ - T₀ ≠ 0 := sub_ne_zero.2 hT.symm
  have hnum : HasDerivAt (fun τ : ℝ ↦ τ - T₀) 1 T := (hasDerivAt_id' T).sub_const T₀
  have hlin_raw : HasDerivAt (fun τ : ℝ ↦ (τ - T₀) / (Tₙ - T₀))
      ((1 * (Tₙ - T₀) - (T - T₀) * 0) / (Tₙ - T₀) ^ 2) T :=
    hnum.div (hasDerivAt_const T (Tₙ - T₀)) hne
  have hlin : HasDerivAt (fun τ : ℝ ↦ (τ - T₀) / (Tₙ - T₀)) (1 / (Tₙ - T₀)) T :=
    hlin_raw.congr_deriv (by field_simp [hne]; ring)
  simp only [siderPhysicalCurve_def, siderPhysicalDeriv_def]
  exact (hasDerivAt_sider hns).scomp T hlin

/-- `deriv` form of `hasDerivAt_siderPhysicalCurve`. -/
theorem deriv_siderPhysicalCurve {n : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1}
    {T₀ Tₙ T : ℝ} (hT : T₀ ≠ Tₙ) (hns : IsSiderNonsingular n p ((T - T₀) / (Tₙ - T₀))) :
    deriv (fun τ ↦ (siderPhysicalCurve n p T₀ Tₙ τ : E)) T = siderPhysicalDeriv n p T₀ Tₙ T :=
  (hasDerivAt_siderPhysicalCurve hT hns).deriv

/-- Tangency of `siderPhysicalDeriv` to the unit sphere at `siderPhysicalCurve`. -/
theorem siderPhysicalDeriv_mem_sphereTangentSpace {n : ℕ} {p : Fin (n + 1) → sphere (0 : E) 1}
    {T₀ Tₙ T : ℝ} (hns : IsSiderNonsingular n p ((T - T₀) / (Tₙ - T₀))) :
    siderPhysicalDeriv n p T₀ Tₙ T ∈ sphereTangentSpace (siderPhysicalCurve n p T₀ Tₙ T) := by
  rw [siderPhysicalCurve_def, siderPhysicalDeriv_def, mem_sphereTangentSpace,
    real_inner_smul_right, inner_sider_siderDeriv_eq_zero hns, mul_zero]

end PhysicalInterval

end Papers.arxiv_2606_13998.Sider
