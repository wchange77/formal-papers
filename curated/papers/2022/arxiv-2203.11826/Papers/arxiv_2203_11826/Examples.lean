module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Papers.arxiv_2203_11826.Bisimulation
public import Papers.arxiv_2203_11826.HLRA
public import Papers.arxiv_2203_11826.RAUndecidable
public import Papers.arxiv_2203_11826.RPDS
public import Papers.arxiv_2203_11826.Reduction
public import Papers.arxiv_2203_11826.RegEquiv
public import Papers.arxiv_2203_11826.Undecidable
public import Papers.arxiv_2203_11826.UndecidableAbstract

import Mathlib.Tactic.FinCases
import Papers.arxiv_2203_11826.LTL
import Papers.arxiv_2203_11826.PDS

/-!
# Worked Examples and Joint Non-Vacuity Witnesses

Formalization of Examples 1–4 of Takata, Senda, and Seki (`arXiv:2203.11826v1`,
`main.tex:587-650, 688-734, 1176-1191, 1492-1561`), together with unconditional non-degenerate
joint-hypothesis witnesses instantiating every main theorem of the formalization.

## Main definitions

* `Papers.arxiv_2203_11826.exPhi0` – `exPhi6`, `exPsi`: the 2-register equivalence relations
  `φ_0, ..., φ_6 ∈ Φ_2` and `ψ ∈ Φ'_2` from Examples 1, 2, 3, and 4.
* `Papers.arxiv_2203_11826.exampleRPDS`: the 2-RPDS `P` from Example 1 (`main.tex:587-626`).
* `Papers.arxiv_2203_11826.exampleRA`: the 2-RA `A` from Example 2 (`main.tex:688-714`).

## Main results

* `Papers.arxiv_2203_11826.example1_transition_sequence`: the 5-step transition sequence of
  `exampleRPDS` in Figure 1 (`main.tex:614-650`).
* `Papers.arxiv_2203_11826.example2_mem_language`: membership
  `(p_1, [d_3, d_0], d_3 d_2 d_0) ∈ L(A)` in Example 2 / Figure 2 (`main.tex:707-734`).
* `Papers.arxiv_2203_11826.example3_composable_relations`: all four composability facts of
  Example 3 (`main.tex:1176-1191`).
* `Papers.arxiv_2203_11826.example4_sim_rules_and_sequence`: the derived PDS rules `r'_2, r'_3`,
  PDS transition sequence, fresh RPDS transition sequence, and `R(c_1), R(c_2), R(c_3)`
  equalities of Example 4 (`main.tex:1492-1561`).
* `Papers.arxiv_2203_11826.example_freshRPDS_ltlModelChecking_reduction`,
  `example_pcp_solvable_and_unsolvable`, `example_raUniversality_to_rpdsModelCheck`:
  unconditional non-degenerate instantiations of the main reduction and undecidability
  theorems.
-/

public section

namespace Papers.arxiv_2203_11826

open Cslib

/-! ### Equivalence relations `φ_0, ..., φ_6 ∈ Φ_2` and `ψ ∈ Φ'_2` -/

/-- `φ_0 ∈ Φ_2`: `X_2 / φ_0 = { {x_1}, {x_2, x'_2, x_top}, {x'_1} }` (`main.tex:602`). -/
def exPhi0 : RegEquivRel 2 := regEquivOfLabels 2 [0, 1, 2, 1, 1]

/-- `φ_1 ∈ Φ_2`: `X_2 / φ_1 = { {x_1, x_top}, {x_2, x'_2}, {x'_1} }` (`main.tex:603`). -/
def exPhi1 : RegEquivRel 2 := regEquivOfLabels 2 [0, 1, 2, 1, 0]

/-- `φ_2 ∈ Φ_2`: `X_2 / φ_2 = { {x_1}, {x_2, x'_2}, {x'_1, x_top} }` (`main.tex:604`). -/
def exPhi2 : RegEquivRel 2 := regEquivOfLabels 2 [0, 1, 2, 1, 2]

/-- `φ_3 ∈ Φ_2`: `X_2 / φ_3 = { {x_1, x'_1}, {x_2, x_top}, {x'_2} }` (`main.tex:605`). -/
def exPhi3 : RegEquivRel 2 := regEquivOfLabels 2 [0, 1, 0, 2, 1]

/-- `φ_4 ∈ Φ_2`: `X_2 / φ_4 = { {x_1, x'_1}, {x_2, x'_2}, {x_top} }` (`main.tex:702`). -/
def exPhi4 : RegEquivRel 2 := regEquivOfLabels 2 [0, 1, 0, 1, 2]

/-- `φ_5 ∈ Φ_2`: `X_2 / φ_5 = { {x_1, x'_1, x_top}, {x_2, x'_2} }` (`main.tex:1512`). -/
def exPhi5 : RegEquivRel 2 := regEquivOfLabels 2 [0, 1, 0, 1, 0]

/-- `φ_6 ∈ Φ_2`: `X_2 / φ_6 = { {x_1, x'_1}, {x_2, x'_2, x_top} }` (`main.tex:1513`). -/
def exPhi6 : RegEquivRel 2 := regEquivOfLabels 2 [0, 1, 0, 1, 1]

/-- `ψ ∈ Φ'_2`: `x_1 ≢_ψ x_2` (`main.tex:704-705`). -/
def exPsi : RegAssignRel 2 := regAssignOfLabels 2 [0, 1]

/-- Helper to discharge `(![a₁, a₂], d, ![b₁, b₂]) ⊨ regEquivOfLabels 2 ls` on `ℕ`. -/
private lemma satisfies_regEquivOfLabels_two (ls : List ℕ) (a₁ a₂ d b₁ b₂ : ℕ)
    (h : ∀ x y : RegSym 2,
      (ls.getD (RegSym.equivFin 2 x).1 0 = ls.getD (RegSym.equivFin 2 y).1 0) ↔
        (RegSym.eval ![a₁, a₂] d ![b₁, b₂] x = RegSym.eval ![a₁, a₂] d ![b₁, b₂] y)) :
    (regEquivOfLabels 2 ls).Satisfies ![a₁, a₂] d ![b₁, b₂] := by
  rw [RegEquivRel.satisfies_iff]
  intro x y
  simpa only [regEquivOfLabels_rel, decide_eq_true_eq] using h x y

private lemma sat_exPhi0_10_0_20 : exPhi0.Satisfies ![1, 0] 0 ![2, 0] :=
  satisfies_regEquivOfLabels_two _ 1 0 0 2 0 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

private lemma sat_exPhi1_20_2_30 : exPhi1.Satisfies ![2, 0] 2 ![3, 0] :=
  satisfies_regEquivOfLabels_two _ 2 0 2 3 0 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

private lemma sat_exPhi1_30_3_40 : exPhi1.Satisfies ![3, 0] 3 ![4, 0] :=
  satisfies_regEquivOfLabels_two _ 3 0 3 4 0 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

private lemma sat_exPhi1_20_2_40 : exPhi1.Satisfies ![2, 0] 2 ![4, 0] :=
  satisfies_regEquivOfLabels_two _ 2 0 2 4 0 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

private lemma sat_exPhi2_40_2_20 : exPhi2.Satisfies ![4, 0] 2 ![2, 0] :=
  satisfies_regEquivOfLabels_two _ 4 0 2 2 0 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

private lemma sat_exPhi3_20_0_25 : exPhi3.Satisfies ![2, 0] 0 ![2, 5] :=
  satisfies_regEquivOfLabels_two _ 2 0 0 2 5 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

private lemma sat_exPhi3_40_0_45 : exPhi3.Satisfies ![4, 0] 0 ![4, 5] :=
  satisfies_regEquivOfLabels_two _ 4 0 0 4 5 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

private lemma sat_exPhi4_40_2_40 : exPhi4.Satisfies ![4, 0] 2 ![4, 0] :=
  satisfies_regEquivOfLabels_two _ 4 0 2 4 0 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

private lemma sat_exPhi5_20_2_20 : exPhi5.Satisfies ![2, 0] 2 ![2, 0] :=
  satisfies_regEquivOfLabels_two _ 2 0 2 2 0 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

private lemma sat_exPhi5_30_3_30 : exPhi5.Satisfies ![3, 0] 3 ![3, 0] :=
  satisfies_regEquivOfLabels_two _ 3 0 3 3 0 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

private lemma sat_exPhi6_10_0_10 : exPhi6.Satisfies ![1, 0] 0 ![1, 0] :=
  satisfies_regEquivOfLabels_two _ 1 0 0 1 0 fun x y => by
    rcases x with i | i | _ <;> rcases y with j | j | _ <;>
      (try fin_cases i) <;> (try fin_cases j) <;> simp

/-! ### Example 1 (`example:RPDS`, `main.tex:587-650`, Figure 1) -/

/-- The 2-RPDS `P = ({p_0, p_1, p_2}, {r_1, ..., r_5})` from Example 1 (`main.tex:589-598`),
with states `0 = p_0`, `1 = p_1`, `2 = p_2`. -/
def exampleRPDS : RPDS 2 (Fin 3) where
  rules :=
    { ⟨0, exPhi0, 1, .push 0⟩,
      ⟨1, exPhi1, 1, .push 0⟩,
      ⟨1, exPhi1, 1, .pop⟩,
      ⟨1, exPhi2, 1, .pop⟩,
      ⟨1, exPhi3, 2, .push 1⟩ }

/-- Example 1 / Figure 1 (`main.tex:614-650`): the 5-step transition sequence of `exampleRPDS`
starting from `(p_0, [d_1, d_0], d_0)` with distinct values `d_i = i` in `ℕ`. Note that rule
`r_5 = (p_1, φ_3) → (p_2, push(2))` transitions to `p_2` (Figure 1 line 639 has a diagram typo
drawing `p_0`). -/
theorem example1_transition_sequence :
    exampleRPDS.Step ⟨0, ![1, 0], [0]⟩ ⟨1, ![2, 0], [2, 0]⟩ ∧
    exampleRPDS.Step ⟨1, ![2, 0], [2, 0]⟩ ⟨1, ![3, 0], [3, 2, 0]⟩ ∧
    exampleRPDS.Step ⟨1, ![3, 0], [3, 2, 0]⟩ ⟨1, ![4, 0], [2, 0]⟩ ∧
    exampleRPDS.Step ⟨1, ![4, 0], [2, 0]⟩ ⟨1, ![2, 0], [0]⟩ ∧
    exampleRPDS.Step ⟨1, ![2, 0], [0]⟩ ⟨2, ![2, 5], [5, 0]⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine RPDS.Step.mk (com := .push 0) ?_ sat_exPhi0_10_0_20; simp [exampleRPDS]
  · refine RPDS.Step.mk (com := .push 0) ?_ sat_exPhi1_20_2_30; simp [exampleRPDS]
  · refine RPDS.Step.mk (com := .pop) ?_ sat_exPhi1_30_3_40; simp [exampleRPDS]
  · refine RPDS.Step.mk (com := .pop) ?_ sat_exPhi2_40_2_20; simp [exampleRPDS]
  · refine RPDS.Step.mk (com := .push 1) ?_ sat_exPhi3_20_0_25; simp [exampleRPDS]

/-! ### Example 2 (`main.tex:688-734`, Figure 2) -/

/-- The 2-RA `A = ({p_1, q_1, q_2}, {p_1}, {(q_2, ψ)}, {r_6, r_7, r_8})` from Example 2
(`main.tex:689-705`), with states `0 = p_1`, `1 = q_1`, `2 = q_2`. -/
def exampleRA : RA 2 (Fin 3) where
  init := {0}
  accept := {(2, exPsi)}
  rules := { ⟨0, exPhi1, 1⟩, ⟨1, exPhi4, 1⟩, ⟨1, exPhi3, 2⟩ }

/-- Example 2 / Figure 2 (`main.tex:707-734`): `(p_1, [d_3, d_0], d_3 d_2 d_0) ∈ L(A)`. -/
theorem example2_mem_language :
    (⟨0, ![3, 0], [3, 2, 0]⟩ : RPDSConfig 2 (Fin 3) ℕ) ∈ exampleRA.language := by
  have h1 : exampleRA.Step ⟨0, ![3, 0], [3, 2, 0]⟩ ⟨1, ![4, 0], [2, 0]⟩ :=
    (RA.step_iff _ _ _).mpr ⟨0, 1, exPhi1, ![3, 0], ![4, 0], 3, [2, 0], rfl, rfl,
      by simp [exampleRA], sat_exPhi1_30_3_40⟩
  have h2 : exampleRA.Step ⟨1, ![4, 0], [2, 0]⟩ ⟨1, ![4, 0], [0]⟩ :=
    (RA.step_iff _ _ _).mpr ⟨1, 1, exPhi4, ![4, 0], ![4, 0], 2, [0], rfl, rfl,
      by simp [exampleRA], sat_exPhi4_40_2_40⟩
  have h3 : exampleRA.Step ⟨1, ![4, 0], [0]⟩ ⟨2, ![4, 5], []⟩ :=
    (RA.step_iff _ _ _).mpr ⟨1, 2, exPhi3, ![4, 0], ![4, 5], 0, [], rfl, rfl,
      by simp [exampleRA], sat_exPhi3_40_0_45⟩
  have hacc : exampleRA.Accepting ⟨2, ![4, 5], []⟩ := by
    rw [RA.accepting_iff]
    refine ⟨rfl, exPsi, by simp [exampleRA], ?_⟩
    rw [RegAssignRel.satisfies_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [exPsi]
  exact (RA.mem_language_iff _ _).mpr
    ⟨by simp [exampleRA], ⟨2, ![4, 5], []⟩,
      Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2
        (Relation.ReflTransGen.single h3)), hacc⟩

/-! ### Example 3 (`example:composable`, `main.tex:1176-1191`) -/

/-- Example 3 (`main.tex:1176-1191`): `φ_0 ⊙ φ_1`, `¬(φ_0 ⊙_T φ_1)`, `φ_0 ⊙_T φ_3`, and
`φ_1 ⊙_T φ_2`. -/
theorem example3_composable_relations :
    exPhi0.Composable exPhi1 ∧ ¬ exPhi0.ComposableT exPhi1 ∧
    exPhi0.ComposableT exPhi3 ∧ exPhi1.ComposableT exPhi2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [exPhi0, exPhi1]
  · intro h
    have h1 := h.2 1
    simp [exPhi0, exPhi1] at h1
  · refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [exPhi0, exPhi3],
      fun i => by fin_cases i <;> simp [exPhi0, exPhi3]⟩
  · refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [exPhi1, exPhi2],
      fun i => by fin_cases i <;> simp [exPhi1, exPhi2]⟩

/-! ### Example 4 (`main.tex:1492-1561`) -/

private lemma exPhi0_comp_exPhi5 : exPhi0.Composable exPhi5 :=
  RegEquivRel.composable_of_satisfies sat_exPhi0_10_0_20 sat_exPhi5_20_2_20

private lemma exPhi5_compT_exPhi1 : exPhi5.ComposableT exPhi1 :=
  RegEquivRel.composableT_of_satisfies sat_exPhi5_20_2_20 sat_exPhi1_20_2_30

private lemma exPhi1_comp_exPhi5 : exPhi1.Composable exPhi5 :=
  RegEquivRel.composable_of_satisfies sat_exPhi1_20_2_30 sat_exPhi5_30_3_30

private lemma exPhi1_comp_exPhi1 : exPhi1.Composable exPhi1 :=
  RegEquivRel.composable_of_satisfies sat_exPhi1_20_2_30 sat_exPhi1_30_3_40

private lemma exPhi5_compT_exPhi1_eq : exPhi5.compT exPhi1 exPhi5_compT_exPhi1 = exPhi1 := by
  have hfr : ∀ i : Fin 2,
      memAssignment ((![3, 0] : Assignment 2 ℕ) i) ![2, 0] ∨
        (![3, 0] : Assignment 2 ℕ) i = 2 ∨
        ¬ memAssignment ((![3, 0] : Assignment 2 ℕ) i) ![2, 0] := fun _ => by tauto
  have hsat := RegEquivRel.satisfies_compT_of_fresh sat_exPhi5_20_2_20 sat_exPhi1_20_2_30 hfr
  exact RegEquivRel.satisfies_unique hsat sat_exPhi1_20_2_30

private lemma exPhi1_eqAt_zero : exPhi1.eqAt 0 = exPhi5 := by
  have hsat := RegEquivRel.satisfies_eqAt_of_satisfies 0 sat_exPhi1_20_2_30
  exact RegEquivRel.satisfies_unique hsat sat_exPhi5_30_3_30

private lemma exPhi1_comp_exPhi1_eq : exPhi1.comp exPhi1 exPhi1_comp_exPhi1 = exPhi1 := by
  have hprop₁ : ∀ i j : Fin 2,
      (![2, 0] : Assignment 2 ℕ) i = (![4, 0] : Assignment 2 ℕ) j →
        memAssignment ((![2, 0] : Assignment 2 ℕ) i) ![3, 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    exact (memAssignment_iff _ _).mpr ⟨1, rfl⟩
  have hpropd : ∀ j : Fin 2,
      (2 : ℕ) = (![4, 0] : Assignment 2 ℕ) j → memAssignment (2 : ℕ) ![3, 0] := by
    intro j hj
    fin_cases j <;> simp at hj
  have hsat := RegEquivRel.satisfies_comp sat_exPhi1_20_2_30 sat_exPhi1_30_3_40 hprop₁ hpropd
  exact RegEquivRel.satisfies_unique hsat sat_exPhi1_20_2_40

/-- Example 4 (`main.tex:1492-1561`): algebraic identities (`φ_5 ∘_T φ_1 = φ_1`,
`φ_1^=_1 = φ_5`, `φ_1 ∘ φ_1 = φ_1`), derived simulating PDS rules `r'_2` and `r'_3`, the
2-step PDS transition sequence, the 2-step fresh RPDS transition sequence `c_1 ⇒ c_2 ⇒ c_3`,
and the simulation image equalities `R(c_1), R(c_2), R(c_3)`. -/
theorem example4_sim_rules_and_sequence :
    let r2' : PDSRule (Fin 3 × RegEquivRel 2) (RegEquivRel 2) :=
      ⟨(1, exPhi5), exPhi0, (1, exPhi5), .push exPhi1⟩
    let r3' : PDSRule (Fin 3 × RegEquivRel 2) (RegEquivRel 2) :=
      ⟨(1, exPhi5), exPhi1, (1, exPhi1), .pop⟩
    let c1 : FreshRPDSConfig 2 (Fin 3) ℕ :=
      ⟨1, ![2, 0], [(2, ![2, 0]), (0, ![1, 0])]⟩
    let c2 : FreshRPDSConfig 2 (Fin 3) ℕ :=
      ⟨1, ![3, 0], [(3, ![3, 0]), (2, ![2, 0]), (0, ![1, 0])]⟩
    let c3 : FreshRPDSConfig 2 (Fin 3) ℕ :=
      ⟨1, ![4, 0], [(2, ![2, 0]), (0, ![1, 0])]⟩
    r2' ∈ exampleRPDS.toPDS.rules ∧
    r3' ∈ exampleRPDS.toPDS.rules ∧
    exampleRPDS.toPDS.Step ⟨(1, exPhi5), [exPhi0, exPhi6]⟩
      ⟨(1, exPhi5), [exPhi1, exPhi0, exPhi6]⟩ ∧
    exampleRPDS.toPDS.Step ⟨(1, exPhi5), [exPhi1, exPhi0, exPhi6]⟩
      ⟨(1, exPhi1), [exPhi0, exPhi6]⟩ ∧
    exampleRPDS.FreshStep c1 c2 ∧
    exampleRPDS.FreshStep c2 c3 ∧
    simRelImage 0 ![1, 0] c1 = ⟨(1, exPhi5), [exPhi0, exPhi6]⟩ ∧
    simRelImage 0 ![1, 0] c2 = ⟨(1, exPhi5), [exPhi1, exPhi0, exPhi6]⟩ ∧
    simRelImage 0 ![1, 0] c3 = ⟨(1, exPhi1), [exPhi0, exPhi6]⟩ := by
  dsimp only
  have hr2 : (⟨(1, exPhi5), exPhi0, (1, exPhi5), .push exPhi1⟩ :
      PDSRule (Fin 3 × RegEquivRel 2) (RegEquivRel 2)) ∈ exampleRPDS.toPDS.rules := by
    rw [RPDS.mem_toPDS_rules_iff]
    have h := RPDS.SimRule.push (M := exampleRPDS) (q := 1) (q' := 1) (j := 0)
      (by simp [exampleRPDS]) exPhi0_comp_exPhi5 exPhi5_compT_exPhi1
    rwa [exPhi1_eqAt_zero, exPhi5_compT_exPhi1_eq] at h
  have hr3 : (⟨(1, exPhi5), exPhi1, (1, exPhi1), .pop⟩ :
      PDSRule (Fin 3 × RegEquivRel 2) (RegEquivRel 2)) ∈ exampleRPDS.toPDS.rules := by
    rw [RPDS.mem_toPDS_rules_iff]
    have h := RPDS.SimRule.pop (M := exampleRPDS) (q := 1) (q' := 1)
      (by simp [exampleRPDS]) exPhi1_comp_exPhi5 exPhi5_compT_exPhi1
    have hcomp : exPhi1.comp (exPhi5.compT exPhi1 exPhi5_compT_exPhi1)
        (RegEquivRel.composable_compT_right exPhi1_comp_exPhi5 exPhi5_compT_exPhi1) = exPhi1 := by
      convert exPhi1_comp_exPhi1_eq using 1
      simp only [exPhi5_compT_exPhi1_eq]
    rwa [hcomp] at h
  have hpds1 : exampleRPDS.toPDS.Step ⟨(1, exPhi5), [exPhi0, exPhi6]⟩
      ⟨(1, exPhi5), [exPhi1, exPhi0, exPhi6]⟩ :=
    PDS.Step.mk hr2
  have hpds2 : exampleRPDS.toPDS.Step ⟨(1, exPhi5), [exPhi1, exPhi0, exPhi6]⟩
      ⟨(1, exPhi1), [exPhi0, exPhi6]⟩ :=
    PDS.Step.mk hr3
  have hfr12 : frsp ![3, 0] 2 ![2, 0] [![2, 0], ![1, 0]] := by
    rw [frsp_iff]
    intro i
    fin_cases i
    · right; right
      intro θ hθ hm
      obtain ⟨j, hj⟩ := (memAssignment_iff _ _).mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
      rcases hθ with rfl | rfl <;> fin_cases j <;> simp at hj
    · left; exact (memAssignment_iff _ _).mpr ⟨1, rfl⟩
  have hfr23 : frsp ![4, 0] 3 ![3, 0] [![3, 0], ![2, 0], ![1, 0]] := by
    rw [frsp_iff]
    intro i
    fin_cases i
    · right; right
      intro θ hθ hm
      obtain ⟨j, hj⟩ := (memAssignment_iff _ _).mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
      rcases hθ with rfl | rfl | rfl <;> fin_cases j <;> simp at hj
    · left; exact (memAssignment_iff _ _).mpr ⟨1, rfl⟩
  have hfs1 : exampleRPDS.FreshStep
      ⟨1, ![2, 0], [(2, ![2, 0]), (0, ![1, 0])]⟩
      ⟨1, ![3, 0], [(3, ![3, 0]), (2, ![2, 0]), (0, ![1, 0])]⟩ := by
    refine RPDS.FreshStep.mk (com := .push 0) ?_ sat_exPhi1_20_2_30 hfr12
    simp [exampleRPDS]
  have hfs2 : exampleRPDS.FreshStep
      ⟨1, ![3, 0], [(3, ![3, 0]), (2, ![2, 0]), (0, ![1, 0])]⟩
      ⟨1, ![4, 0], [(2, ![2, 0]), (0, ![1, 0])]⟩ := by
    refine RPDS.FreshStep.mk (com := .pop) ?_ sat_exPhi1_30_3_40 hfr23
    simp [exampleRPDS]
  have hst0 : StackRel 0 ![1, 0] ![1, 0] [] exPhi6 [] :=
    StackRel.nil sat_exPhi6_10_0_10
  have hst1_prev : StackRel 0 ![1, 0] ![2, 0] [(0, ![1, 0])] exPhi0 [exPhi6] :=
    StackRel.cons sat_exPhi0_10_0_20 hst0
  have hst1 : StackRel 0 ![1, 0] ![2, 0] [(2, ![2, 0]), (0, ![1, 0])] exPhi5 [exPhi0, exPhi6] :=
    StackRel.cons sat_exPhi5_20_2_20 hst1_prev
  have hst2_prev : StackRel 0 ![1, 0] ![3, 0] [(2, ![2, 0]), (0, ![1, 0])]
      exPhi1 [exPhi0, exPhi6] :=
    StackRel.cons sat_exPhi1_20_2_30 hst1_prev
  have hst2 : StackRel 0 ![1, 0] ![3, 0] [(3, ![3, 0]), (2, ![2, 0]), (0, ![1, 0])]
      exPhi5 [exPhi1, exPhi0, exPhi6] :=
    StackRel.cons sat_exPhi5_30_3_30 hst2_prev
  have hst3 : StackRel 0 ![1, 0] ![4, 0] [(2, ![2, 0]), (0, ![1, 0])] exPhi1 [exPhi0, exPhi6] :=
    StackRel.cons sat_exPhi1_20_2_40 hst1_prev
  exact ⟨hr2, hr3, hpds1, hpds2, hfs1, hfs2,
    simRelImage_eq_of_stackRel hst1,
    simRelImage_eq_of_stackRel hst2,
    simRelImage_eq_of_stackRel hst3⟩

/-! ### Unconditional Non-Degenerate Instantiations of Main Theorems -/

/-- Non-trivial 2-RA family over `At = Fin 2` for `exampleRPDS`:
- Atom `0` embeds `exampleRA` (initial state set `P`, two extra states `q_1, q_2`).
- Atom `1` accepts configurations in state `p_0` after popping a single stack cell matching `φ_6`.
-/
def exampleValuationRA : Fin 2 → RA 2 (Fin 3 ⊕ Fin 2)
  | 0 =>
    { init := Set.range Sum.inl
      accept := {(Sum.inr 1, exPsi)}
      rules :=
        { ⟨Sum.inl 1, exPhi1, Sum.inr 0⟩,
          ⟨Sum.inr 0, exPhi4, Sum.inr 0⟩,
          ⟨Sum.inr 0, exPhi3, Sum.inr 1⟩ } }
  | 1 =>
    { init := Set.range Sum.inl
      accept := {(Sum.inr 0, exPsi)}
      rules := { ⟨Sum.inl 0, exPhi6, Sum.inr 0⟩ } }

/-- Joint non-vacuity instantiation for `freshRPDS_ltlModelChecking_reduction`,
`simRPDS_isBisimulation`, `simRPDS_bisimEquiv`, `simRA_isBisimulationInit`,
`ra_nfa_bisimulation_language_iff`, `bisimulation_satisfiesLTL_iff`, and the Section 6.4 size
bounds on `k = 2`, `P = Fin 3`, `D = ℕ`, `At = Fin 2`, and `exampleRPDS` from Example 1. -/
theorem example_freshRPDS_ltlModelChecking_reduction :
    let c₀ : FreshRPDSConfig 2 (Fin 3) ℕ := ⟨0, ![1, 0], [(0, ![1, 0])]⟩
    let Λ : FreshRPDSConfig 2 (Fin 3) ℕ → Set (Fin 2) :=
      fun c =>
        { a : Fin 2 | liftFreshConfig (QExt := Fin 2) c ∈ (exampleValuationRA a).freshLanguage }
    let Λ' : PDSConfig (Fin 3 × RegEquivRel 2) (RegEquivRel 2) → Set (Fin 2) :=
      fun c' => { a : Fin 2 |
        liftSimPDSConfig (QExt := Fin 2) c' ∈ (exampleValuationRA a).toNFA.language }
    let φ : LTLFormula (Fin 2) := LTLFormula.always (.atom 1)
    c₀.IsProper ∧
    c₀.stack.getLast? = some (0, ![1, 0]) ∧
    RPDS.IsFreshRegularValuation Λ ∧
    PDS.IsRegularValuation Λ' ∧
    RPDSBisimEquiv exampleRPDS exampleRPDS.toPDS c₀ (simRelImage 0 ![1, 0] c₀) ∧
    (exampleRPDS.SatisfiesFreshLTL Λ φ c₀ ↔
      exampleRPDS.toPDS.SatisfiesLTL Λ' φ (simRelImage 0 ![1, 0] c₀)) ∧
    Fintype.card (Fin 3 × RegEquivRel 2) = 3 * Nat.bell 5 ∧
    exampleRPDS.toPDS.rules.ncard ≤ exampleRPDS.rules.ncard * Fintype.card (RegEquivRel 2) ^ 2 := by
  dsimp only
  let c₀ : FreshRPDSConfig 2 (Fin 3) ℕ := ⟨0, ![1, 0], [(0, ![1, 0])]⟩
  have hprop : c₀.IsProper :=
    FreshRPDSConfig.isProper_singleton 0 ![1, 0] 0 ((memAssignment_iff _ _).mpr ⟨1, rfl⟩)
  have hbot : c₀.stack.getLast? = some (0, ![1, 0]) := rfl
  have hInit : ∀ a : Fin 2, (exampleValuationRA a).init = Set.range Sum.inl := by
    intro a
    fin_cases a <;> rfl
  have hreg : RPDS.IsFreshRegularValuation
      (fun c : FreshRPDSConfig 2 (Fin 3) ℕ =>
        { a : Fin 2 |
            liftFreshConfig (QExt := Fin 2) c ∈ (exampleValuationRA a).freshLanguage }) := by
    rw [RPDS.isFreshRegularValuation_iff]
    intro a
    rw [RPDS.isFreshRegular_iff]
    exact ⟨Fin 2, inferInstance, exampleValuationRA a, hInit a, fun _ _ _ => Iff.rfl⟩
  have hbisim : RPDSBisimEquiv exampleRPDS exampleRPDS.toPDS c₀ (simRelImage 0 ![1, 0] c₀) :=
    simRPDS_bisimEquiv exampleRPDS 0 ![1, 0] hprop
      ((FreshRPDSConfig.hasBottomOrEmpty_iff _ _).mpr (Or.inl hbot))
  obtain ⟨hreg', hred_iff⟩ := freshRPDS_ltlModelChecking_reduction exampleRPDS (fun _ => Fin 2)
    exampleValuationRA hInit
    (fun c =>
      { a : Fin 2 | liftFreshConfig (QExt := Fin 2) c ∈ (exampleValuationRA a).freshLanguage })
    (fun _ _ => Iff.rfl) c₀ hprop 0 ![1, 0] hbot (LTLFormula.always (.atom 1))
  exact ⟨hprop, hbot, hreg, hreg', hbisim, hred_iff, card_simPDS_states (P := Fin 3) 2,
    card_simPDS_rules_le exampleRPDS⟩

/-- Joint non-vacuity instantiation for `solvable_iff_not_raUniversality` on both a solvable
2-domino PCP instance and an unsolvable 1-domino PCP instance over `Bool`. -/
theorem example_pcp_solvable_and_unsolvable :
    let P_yes : List (PostCorrespondence.Domino Bool) :=
      [⟨[true], [true, false]⟩, ⟨[false], []⟩]
    let P_no : List (PostCorrespondence.Domino Bool) :=
      [⟨[true], [false]⟩]
    (PostCorrespondence.Solvable P_yes ∧ ¬ RAUniversalityProblem (pcpToRA P_yes)) ∧
    (¬ PostCorrespondence.Solvable P_no ∧ RAUniversalityProblem (pcpToRA P_no)) := by
  dsimp only
  let P_yes : List (PostCorrespondence.Domino Bool) :=
    [⟨[true], [true, false]⟩, ⟨[false], []⟩]
  let P_no : List (PostCorrespondence.Domino Bool) :=
    [⟨[true], [false]⟩]
  have hyes : PostCorrespondence.Solvable P_yes := by
    rw [PostCorrespondence.solvable_iff_exists_indices]
    refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩], by decide, by decide⟩
  have hno : ¬ PostCorrespondence.Solvable P_no := by
    rw [PostCorrespondence.solvable_iff_exists_indices]
    rintro ⟨is, hne, heq⟩
    cases is with
    | nil => exact hne rfl
    | cons i tl =>
      have hi0 : i = ⟨0, by decide⟩ := by fin_cases i; rfl
      subst hi0
      simp [P_no, PostCorrespondence.tops, PostCorrespondence.bottoms] at heq
  exact ⟨⟨hyes, (solvable_iff_not_raUniversality P_yes).mp hyes⟩,
    ⟨hno, by
      by_contra hnu
      exact hno ((solvable_iff_not_raUniversality P_no).mpr hnu)⟩⟩

/-- Concrete 1-register accepting-all `FinRAInstance` (accepts every word over `ℕ`). -/
def exampleUniversalRA : FinRAInstance where
  k := 1
  numStates := 1
  initStates := [0]
  acceptConds := [(0, [0])]
  rules := [(0, [0, 0, 0], 0), (0, [0, 0, 1], 0)]
  startState := 0
  startAssign := [0]

/-- Concrete 1-register empty-language `FinRAInstance` (rejects every word over `ℕ`). -/
def exampleEmptyRA : FinRAInstance where
  k := 1
  numStates := 1
  initStates := [0]
  acceptConds := []
  rules := []
  startState := 0
  startAssign := [0]

/-- Joint non-vacuity instantiation for `raUniversality_iff_rpdsModelCheck_inst` on both a
positive (universal) and a negative (non-universal) concrete 1-RA instance. -/
theorem example_raUniversality_to_rpdsModelCheck :
    (RAUniversalityProblem exampleUniversalRA ∧
      RPDSModelCheckProblem (raInstToRPDSModelCheck exampleUniversalRA)) ∧
    (¬ RAUniversalityProblem exampleEmptyRA ∧
      ¬ RPDSModelCheckProblem (raInstToRPDSModelCheck exampleEmptyRA)) := by
  have huniv : RAUniversalityProblem exampleUniversalRA := by
    refine ⟨by decide, fun w => ?_⟩
    let q₀ : Fin exampleUniversalRA.numStates := ⟨exampleUniversalRA.startState, by decide⟩
    have hsteps : ∀ u : List ℕ,
        exampleUniversalRA.toRA.Steps ⟨q₀, exampleUniversalRA.toStartAssign, u⟩
          ⟨q₀, exampleUniversalRA.toStartAssign, []⟩ := by
      intro u
      induction u with
      | nil => exact .refl
      | cons d tl ih =>
        refine Relation.ReflTransGen.head ?_ ih
        rw [RA.step_iff]
        by_cases hd : d = 0
        · refine ⟨q₀, q₀, regEquivOfLabels exampleUniversalRA.k [0, 0, 0],
            exampleUniversalRA.toStartAssign, exampleUniversalRA.toStartAssign, d, tl, rfl, rfl,
            ?_, ?_⟩
          · exact ⟨[0, 0, 0], by simp [q₀, exampleUniversalRA], rfl⟩
          · rw [RegEquivRel.satisfies_iff]
            intro x y
            simp only [regEquivOfLabels_rel, decide_eq_true_eq]
            rcases x with i | i | _ <;> rcases y with j | j | _ <;>
              (try fin_cases i) <;> (try fin_cases j) <;>
              simp only [RegSym.equivFin_left_val, RegSym.equivFin_right_val,
                RegSym.equivFin_top_val] <;>
              simp [exampleUniversalRA, hd]
        · refine ⟨q₀, q₀, regEquivOfLabels exampleUniversalRA.k [0, 0, 1],
            exampleUniversalRA.toStartAssign, exampleUniversalRA.toStartAssign, d, tl, rfl, rfl,
            ?_, ?_⟩
          · exact ⟨[0, 0, 1], by simp [q₀, exampleUniversalRA], rfl⟩
          · rw [RegEquivRel.satisfies_iff]
            intro x y
            simp only [regEquivOfLabels_rel, decide_eq_true_eq]
            rcases x with i | i | _ <;> rcases y with j | j | _ <;>
              (try fin_cases i) <;> (try fin_cases j) <;>
              simp only [RegSym.equivFin_left_val, RegSym.equivFin_right_val,
                RegSym.equivFin_top_val] <;>
              simp [exampleUniversalRA, hd, Ne.symm hd]
    rw [RA.mem_language_iff]
    refine ⟨List.mem_singleton_self 0,
      ⟨q₀, exampleUniversalRA.toStartAssign, []⟩, hsteps w, ?_⟩
    rw [RA.accepting_iff]
    refine ⟨rfl, regAssignOfLabels exampleUniversalRA.k [0],
      ⟨[0], by simp [q₀, exampleUniversalRA], rfl⟩, ?_⟩
    rw [RegAssignRel.satisfies_iff]
    intro i j
    fin_cases i; fin_cases j
    simp
  have hempty : ¬ RAUniversalityProblem exampleEmptyRA := by
    rintro ⟨_, hall⟩
    have h0 := (RA.mem_language_iff _ _).mp (hall [])
    rcases h0 with ⟨_, c', _, hacc⟩
    rw [RA.accepting_iff] at hacc
    rcases hacc with ⟨_, _, ⟨_, hmem, _⟩, _⟩
    simp [exampleEmptyRA] at hmem
  exact ⟨⟨huniv, (raUniversality_iff_rpdsModelCheck_inst exampleUniversalRA).mp huniv⟩,
    ⟨hempty, fun h => hempty ((raUniversality_iff_rpdsModelCheck_inst exampleEmptyRA).mpr h)⟩⟩

end Papers.arxiv_2203_11826
