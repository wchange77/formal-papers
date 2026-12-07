module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Ryabinin, Alexey Gotsman, Pierre
   Sutra, "Revisiting Lower Bounds for Two-Step Consensus", arXiv:2505.03627,
   https://arxiv.org/abs/2505.03627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03627.TaskLowerBound
public import Papers.arxiv_2505_03627.ObjectLowerBound
public import Papers.arxiv_2505_03627.ProtocolTwoStep
import Mathlib.SetTheory.Cardinal.Order

/-!
# Main Results: Tight Bounds for Two-Step Consensus (`arXiv:2505.03627`)

Combines the lower bounds (`TaskLowerBound`, `ObjectLowerBound`) and matching upper bounds
(`ProtocolTwoStepTask`, `ProtocolTwoStep`) to establish the headline theorems of Ryabinin,
Gotsman, and Sutra (*"Revisiting Lower Bounds for Two-Step Consensus"*, PODC '25):

## Main results

* `task_implementable_iff`: **Theorem 1 (`lower:task`, `main.tex:280-283`)** — over any finite
  process set `Π` with `2 ≤ |Π|`, nontrivial value type `V`, positive message delay `Δ`, and
  `e ≤ f`, an `f`-resilient `e`-two-step consensus task protocol exists if and only if
  `max (2 * e + f) (2 * f + 1) ≤ |Π|`.
* `object_implementable_iff`: **Theorem 2 (`lower:object`, `main.tex:284-287`)** — an
  `f`-resilient `e`-two-step consensus object protocol exists if and only if
  `max (2 * e + f - 1) (2 * f + 1) ≤ |Π|`.
* `object_implementable_iff_item1`: **Remark (`main.tex:548`)** — the same tight bound
  `max (2 * e + f - 1) (2 * f + 1) ≤ |Π|` characterizes `f`-resilient consensus object
  protocols satisfying only item 1 of Definition 5 (`IsETwoStepItem1`).
* `separation_5_2_2`: Strict separation between consensus objects and consensus tasks at
  `(|Π|, f, e) = (5, 2, 2)`: `fastObjectProtocol` implements a `2`-resilient `2`-two-step
  consensus object on `Fin 5`, while no `2`-resilient `2`-two-step consensus task protocol
  exists on `Fin 5`.
* `witness_task_6_2_2` and `witness_object_8_3_3`: Concrete non-degenerate protocol witnesses
  at tight process thresholds `(|Π|, f, e) = (6, 2, 2)` and `(8, 3, 3)`.
-/

public section

namespace Papers.arxiv_2505_03627

/-- **Theorem 1 (`lower:task`, `main.tex:280-283`)**: Over a finite process set `Π` with
`2 ≤ |Π|`, any nontrivial value domain `V`, positive message delay `Δ`, and `e ≤ f`, an
`f`-resilient `e`-two-step consensus task protocol is implementable if and only if
`max (2 * e + f) (2 * f + 1) ≤ |Π|`. -/
theorem task_implementable_iff.{u, v} {P : Type u} {V : Type v}
    [Fintype P] [DecidableEq P] [Nontrivial V] {Δ f e : ℕ}
    (hΔ : 0 < Δ) (h2 : 2 ≤ Fintype.card P) (hef : e ≤ f) :
    (∃ (S M : Type (max u v)) (π : TaskProtocol P V S M),
        π.IsFResilient Δ f ∧ π.IsETwoStep Δ e) ↔
      max (2 * e + f) (2 * f + 1) ≤ Fintype.card P := by
  constructor
  · rintro ⟨_, _, _, hres, hfast⟩
    exact task_lower_bound hΔ h2 hef hres hfast
  · intro hbound
    let : LinearOrder V := @linearOrderOfSTO V WellOrderingRel _ (Classical.decRel _)
    exact task_upper_bound hΔ hef hbound

/-- **Theorem 2 (`lower:object`, `main.tex:284-287`)**: Over a finite process set `Π` with
`2 ≤ |Π|`, any nontrivial value domain `V`, positive message delay `Δ`, and `e ≤ f`, an
`f`-resilient `e`-two-step consensus object protocol is implementable if and only if
`max (2 * e + f - 1) (2 * f + 1) ≤ |Π|`. -/
theorem object_implementable_iff.{u, v} {P : Type u} {V : Type v}
    [Fintype P] [DecidableEq P] [Nontrivial V] {Δ f e : ℕ}
    (hΔ : 0 < Δ) (h2 : 2 ≤ Fintype.card P) (hef : e ≤ f) :
    (∃ (S M : Type (max u v)) (π : ObjectProtocol P V S M),
        π.IsFResilient Δ f ∧ π.IsETwoStep Δ e) ↔
      max (2 * e + f - 1) (2 * f + 1) ≤ Fintype.card P := by
  constructor
  · rintro ⟨_, _, _, hres, hfast⟩
    exact object_lower_bound hΔ h2 hef hres hfast
  · intro hbound
    let : LinearOrder V := @linearOrderOfSTO V WellOrderingRel _ (Classical.decRel _)
    exact object_upper_bound hΔ hef hbound

/-- **Theorem 2, Solo-Only Characterization (`main.tex:548`)**: Requiring only item 1 of
Definition 5 (`IsETwoStepItem1`) yields the exact same process threshold
`max (2 * e + f - 1) (2 * f + 1) ≤ |Π|` as full `IsETwoStep`. -/
theorem object_implementable_iff_item1.{u, v} {P : Type u} {V : Type v}
    [Fintype P] [DecidableEq P] [Nontrivial V] {Δ f e : ℕ}
    (hΔ : 0 < Δ) (h2 : 2 ≤ Fintype.card P) (hef : e ≤ f) :
    (∃ (S M : Type (max u v)) (π : ObjectProtocol P V S M),
        π.IsFResilient Δ f ∧ π.IsETwoStepItem1 Δ e) ↔
      max (2 * e + f - 1) (2 * f + 1) ≤ Fintype.card P := by
  constructor
  · rintro ⟨_, _, _, hres, hfast1⟩
    exact object_lower_bound_item1 hΔ h2 hef hres hfast1
  · intro hbound
    let : LinearOrder V := @linearOrderOfSTO V WellOrderingRel _ (Classical.decRel _)
    obtain ⟨S, M, π, hres, hfast⟩ := object_upper_bound (P := P) (V := V) hΔ hef hbound
    exact ⟨S, M, π, hres, hfast.solo_twoStep⟩

/-- **Strict Task-vs-Object Separation at `(n, f, e) = (5, 2, 2)`**: With `5` processes,
`f = 2`, `e = 2`, and `Δ = 1`, `fastObjectProtocol` implements a `2`-resilient `2`-two-step
consensus object over `Bool`, whereas no `2`-resilient `2`-two-step consensus task protocol
exists over `Bool`. -/
theorem separation_5_2_2 :
    ((fastObjectProtocol (P := Fin 5) (V := Bool) (Equiv.refl (Fin 5)) 1 2 2).IsFResilient 1 2 ∧
     (fastObjectProtocol (P := Fin 5) (V := Bool) (Equiv.refl (Fin 5)) 1 2 2).IsETwoStep 1 2) ∧
    ¬ ∃ (S M : Type) (π : TaskProtocol (Fin 5) Bool S M),
        π.IsFResilient 1 2 ∧ π.IsETwoStep 1 2 := by
  refine ⟨⟨fastObject_isFResilient (Equiv.refl (Fin 5)) (by decide) (by decide) (by decide)
      (by decide),
    fastObject_isETwoStep (Equiv.refl (Fin 5)) (by decide)⟩, ?_⟩
  intro h
  have hle := (task_implementable_iff (P := Fin 5) (V := Bool) (Δ := 1) (f := 2) (e := 2)
    (by decide) (by decide) (by decide)).mp h
  simp at hle

/-- Non-degenerate concrete witness of a `2`-resilient `2`-two-step consensus task protocol at
the tight process bound `n = 2e + f = 6` (`Fin 6`, `Bool`, `Δ = 1`). -/
theorem witness_task_6_2_2 :
    (fastTaskProtocol (P := Fin 6) (V := Bool) (Equiv.refl (Fin 6)) 1 2 2).IsFResilient 1 2 ∧
    (fastTaskProtocol (P := Fin 6) (V := Bool) (Equiv.refl (Fin 6)) 1 2 2).IsETwoStep 1 2 :=
  ⟨fastTask_isFResilient (Equiv.refl (Fin 6)) (by decide) (by decide) (by decide) (by decide),
   fastTask_isETwoStep (Equiv.refl (Fin 6)) (by decide) (by decide)⟩

/-- Non-degenerate concrete witness of a `3`-resilient `3`-two-step consensus object protocol at
the tight process bound `n = 2e + f - 1 = 8` (`Fin 8`, `Bool`, `Δ = 1`). -/
theorem witness_object_8_3_3 :
    (fastObjectProtocol (P := Fin 8) (V := Bool) (Equiv.refl (Fin 8)) 1 3 3).IsFResilient 1 3 ∧
    (fastObjectProtocol (P := Fin 8) (V := Bool) (Equiv.refl (Fin 8)) 1 3 3).IsETwoStep 1 3 :=
  ⟨fastObject_isFResilient (Equiv.refl (Fin 8)) (by decide) (by decide) (by decide) (by decide),
   fastObject_isETwoStep (Equiv.refl (Fin 8)) (by decide)⟩

end Papers.arxiv_2505_03627
