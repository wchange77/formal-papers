module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús J. Domenech, Samir Genaim,
   "Termination Analysis of Programs with Multiphase Control-Flow", arXiv:2109.04630,
   https://arxiv.org/abs/2109.04630, DOI: https://doi.org/10.4204/EPTCS.344.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2109_04630.TransitionSystems
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `phases1` Case Study: LLRF vs. MΦRF, Control-Flow Refinement, CHCs, and SCC-LRFs

This module formalizes the complete `phases1` running example from Figure 1 and Sections 1 and 3
of Domenech and Genaim (`arXiv:2109.04630`, `main.tex:218-318, 367-370, 414-418, 581-602,
658-699`):

1. **Direct two-branch loop `phases1Step`** (`fig:phases1`, `main.tex:222-230`):
   admits no LRF (`main.tex:367-368`), admits the LLRF `⟨z - y, x⟩` (`main.tex:368-370`), which
   is not an MΦRF (`main.tex:414-418`), and terminates over both `ℚ` and `ℤ`.
2. **Section 3 two-loop transformation & Formalization Note** (`main.tex:589-602`):
   * Literal snippet (`main.tex:593-594`, guard `x >= 0`): disproved semantically equivalent to
     `phases1` (`x >= 1`) at initial state `(0, 0, 1)`.
   * Corrected snippet (guard `x >= 1`, matching Figure 1 and CHCs): both sequential loops admit
     LRFs (`z - y` and `x`) and reach the exact same unique final state as `phases1` for every
     integer input `(x, y, z)`.
3. **Figure 1 Transition Systems `𝒯` (`tsPhases1`) and `𝒯_pe` (`tsPhases1PE`) and CHCs**
   (`main.tex:237-318, 658-699`):
   * Exact polyhedra `Q0..Q8` (`main.tex:302-310`), 5-edge `tsPhases1`, 9-edge `tsPhases1PE`, and
     exact CHC translations `tsToCHC tsPhases1`, `tsToCHC tsPhases1PE` (`main.tex:664-694`).
   * `tsPhases1` admits no per-location LRF (`main.tex:581-582`).
   * `tsPhases1PE` is a verified `IsCFRefinement` of `tsPhases1` from `n0` (inducing genuine
     `Cslib.LTS.IsBisimulation` equivalences over both `ℚ` and `ℤ`).
   * `tsPhases1PE` terminates by SCC decomposition (`ts_terminating_of_scc_cutsetLRF`) using only
     LRFs (`z - y` on SCC `{n2_2, n1_2}` and `x` on SCC `{n1_1, n2_1}`), yielding termination of
     `tsPhases1` from every initial state `(n0, s)` over both `ℚ` and `ℤ`.

## Main definitions

* `Papers.arxiv_2109_04630.phases1Step`, `Papers.arxiv_2109_04630.phases1IntStep`,
  `Papers.arxiv_2109_04630.phases1Final`: loop-body semantics and exact final state of `phases1`.
* `Papers.arxiv_2109_04630.phases1TwoLoopLiteral1`,
  `Papers.arxiv_2109_04630.phases1TwoLoopLiteral2`: literal Section 3 two-loop snippet.
* `Papers.arxiv_2109_04630.Phases1Loc`, `Papers.arxiv_2109_04630.Phases1PELoc`,
  `Papers.arxiv_2109_04630.tsPhases1`, `Papers.arxiv_2109_04630.tsPhases1PE`: exact Figure 1
  transition systems `𝒯` and `𝒯_pe`.

## Main results

* `Papers.arxiv_2109_04630.phases1_no_isLRF`,
  `Papers.arxiv_2109_04630.phases1_isLLRF_zy_x`,
  `Papers.arxiv_2109_04630.phases1_zy_x_not_isMPhiRF`,
  `Papers.arxiv_2109_04630.phases1_terminating`.
* `Papers.arxiv_2109_04630.phases1TwoLoopLiteral_not_equiv` (counterexample to literal `x >= 0`),
  `Papers.arxiv_2109_04630.phases1TwoLoop_int_equiv`,
  `Papers.arxiv_2109_04630.phases1Q5_isLRF`, `Papers.arxiv_2109_04630.phases1Q6_isLRF`.
* `Papers.arxiv_2109_04630.tsPhases1_no_isLRF`,
  `Papers.arxiv_2109_04630.tsPhases1_isCFRefinement`,
  `Papers.arxiv_2109_04630.tsPhases1PE_terminating`,
  `Papers.arxiv_2109_04630.tsPhases1_sn_init`,
  `Papers.arxiv_2109_04630.tsPhases1_int_sn_init`.
-/

namespace Papers.arxiv_2109_04630

open scoped Matrix

public section

/-! ### Direct Loop Semantics of `phases1` (`main.tex:222-230, 367-370, 414-418`) -/

section Phases1Loop

/-- One iteration of the two-branch loop `phases1` over `ℚ` on `(x, y, z)`
(`fig:phases1`, `main.tex:222-230`). -/
def phases1Step (s s' : Fin 3 → ℚ) : Prop :=
  1 ≤ s 0 ∧
    ((s 1 ≤ s 2 - 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 + 1 ∧ s' 2 = s 2) ∨
     (s 2 ≤ s 1 ∧ s' 0 = s 0 - 1 ∧ s' 1 = s 1 ∧ s' 2 = s 2))

/-- Characterization of `phases1Step`. -/
theorem phases1Step_iff (s s' : Fin 3 → ℚ) :
    phases1Step s s' ↔
      1 ≤ s 0 ∧
        ((s 1 ≤ s 2 - 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 + 1 ∧ s' 2 = s 2) ∨
         (s 2 ≤ s 1 ∧ s' 0 = s 0 - 1 ∧ s' 1 = s 1 ∧ s' 2 = s 2)) := by
  rfl

/-- One iteration of `phases1` over `ℤ` (`fig:phases1`, `main.tex:222-230`). -/
def phases1IntStep (s s' : Fin 3 → ℤ) : Prop :=
  1 ≤ s 0 ∧
    ((s 1 ≤ s 2 - 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 + 1 ∧ s' 2 = s 2) ∨
     (s 2 ≤ s 1 ∧ s' 0 = s 0 - 1 ∧ s' 1 = s 1 ∧ s' 2 = s 2))

/-- Characterization of `phases1IntStep`. -/
theorem phases1IntStep_iff (s s' : Fin 3 → ℤ) :
    phases1IntStep s s' ↔
      1 ≤ s 0 ∧
        ((s 1 ≤ s 2 - 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 + 1 ∧ s' 2 = s 2) ∨
         (s 2 ≤ s 1 ∧ s' 0 = s 0 - 1 ∧ s' 1 = s 1 ∧ s' 2 = s 2)) := by
  rfl

/-- `phases1` admits no linear ranking function over `ℚ` (`main.tex:367-368`). -/
theorem phases1_no_isLRF : ¬ ∃ ρ : AffineFun ℚ 3, IsLRF phases1Step ρ := by
  rintro ⟨ρ, hρ⟩
  rw [isLRF_iff] at hρ
  have hthen : phases1Step ![1, 0, 1] ![1, 1, 1] := by
    rw [phases1Step_iff]
    refine ⟨le_rfl, Or.inl ?_⟩
    norm_num
  have hdec_then := (hρ _ _ hthen).2
  rw [AffineFun.eval_eq_dotProduct_add, AffineFun.eval_eq_dotProduct_add] at hdec_then
  simp [dotProduct, Fin.sum_univ_three] at hdec_then
  have hb : ρ.coeff 1 ≤ -1 := by linarith
  have helse : ∀ y : ℚ, 0 ≤ y → phases1Step ![1, y, 0] ![0, y, 0] := by
    intro y hy
    rw [phases1Step_iff]
    exact ⟨le_rfl, Or.inr ⟨hy, by norm_num, rfl, rfl⟩⟩
  let y₀ : ℚ := max 0 (ρ.coeff 0 + ρ.const + 1)
  have hy₀ : 0 ≤ y₀ := le_max_left _ _
  have hge : ρ.coeff 0 + ρ.const + 1 ≤ y₀ := le_max_right _ _
  have hnn := (hρ _ _ (helse y₀ hy₀)).1
  rw [AffineFun.eval_eq_dotProduct_add] at hnn
  simp [dotProduct, Fin.sum_univ_three] at hnn
  nlinarith

/-- The 2-component tuple `⟨z - y, x⟩` from `main.tex:368-370`. -/
def phases1LLRF : Fin 2 → AffineFun ℚ 3 :=
  ![⟨![0, -1, 1], 0⟩, ⟨![1, 0, 0], 0⟩]

/-- `⟨z - y, x⟩` is a Lexicographic-Linear Ranking Function for `phases1` (`main.tex:368-370`). -/
theorem phases1_isLLRF_zy_x : IsLLRF phases1Step phases1LLRF := by
  rw [isLLRF_iff]
  intro s s' h
  obtain ⟨hx, hbranch⟩ := (phases1Step_iff s s').mp h
  have h0 : (phases1LLRF 0).eval s = s 2 - s 1 ∧ (phases1LLRF 0).eval s' = s' 2 - s' 1 := by
    constructor <;>
      · rw [AffineFun.eval_eq_dotProduct_add]
        simp [phases1LLRF, dotProduct, Fin.sum_univ_three]
        ring
  have h1 : (phases1LLRF 1).eval s = s 0 ∧ (phases1LLRF 1).eval s' = s' 0 := by
    constructor <;>
      · rw [AffineFun.eval_eq_dotProduct_add]
        simp [phases1LLRF, dotProduct, Fin.sum_univ_three]
  rcases hbranch with ⟨hyz, hx', hy', hz'⟩ | ⟨hzy, hx', hy', hz'⟩
  · refine ⟨0, by linarith, by linarith, fun j hj ↦ (Fin.not_lt_zero j hj).elim⟩
  · refine ⟨1, by linarith, by linarith, fun j hj ↦ ?_⟩
    fin_cases j
    · change 0 ≤ (phases1LLRF 0).eval s - (phases1LLRF 0).eval s'
      linarith
    · exact (lt_irrefl _ hj).elim

/-- `⟨z - y, x⟩` is NOT a Multiphase-Linear Ranking Function for `phases1` (`main.tex:414-418`),
since `z - y` stops decreasing on the `else` branch `(1, 0, 0) → (0, 0, 0)`. -/
theorem phases1_zy_x_not_isMPhiRF : ¬ IsMPhiRF phases1Step phases1LLRF := by
  intro h
  have hstep : phases1Step ![1, 0, 0] ![0, 0, 0] := by
    rw [phases1Step_iff]
    exact ⟨le_rfl, Or.inr ⟨le_rfl, by norm_num, rfl, rfl⟩⟩
  obtain ⟨i, hnn, hdec, _⟩ := (isMPhiRF_iff.mp h) _ _ hstep
  have hdec0 := hdec 0 (Fin.zero_le i)
  simp [phases1LLRF, AffineFun.eval_eq_dotProduct_add, dotProduct, Fin.sum_univ_three] at hdec0
  linarith

/-- `phases1Step` terminates over `ℚ` (`main.tex:368-370`). -/
theorem phases1_terminating : Relation.Terminating phases1Step :=
  terminating_of_isLLRF phases1_isLLRF_zy_x

end Phases1Loop

/-! ### Figure 1 Polyhedra `𝒬₀..𝒬₈` (`main.tex:300-312`) -/

section Phases1Polyhedra

private def shiftMatX : Matrix (Fin 6) (Fin 3) ℚ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

private def shiftMatX' : Matrix (Fin 6) (Fin 3) ℚ :=
  ![![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]

/-- `𝒬₀ ≡ {x' = x, y' = y, z' = z}` (`main.tex:302`). -/
def phases1Q0 : SLCLoop ℚ 6 3 where
  matX := shiftMatX
  matX' := shiftMatX'
  rhs := ![0, 0, 0, 0, 0, 0]

/-- `𝒬₁ ≡ {x ≥ 1, x' = x, y' = y, z' = z}` (`main.tex:303`). -/
def phases1Q1 : SLCLoop ℚ 7 3 where
  matX := ![![-1, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  matX' := ![![0, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]
  rhs := ![-1, 0, 0, 0, 0, 0, 0]

/-- `𝒬₂ ≡ {x ≤ 0, x' = x, y' = y, z' = z}` (`main.tex:304`). -/
def phases1Q2 : SLCLoop ℚ 7 3 where
  matX := ![![1, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  matX' := ![![0, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]
  rhs := ![0, 0, 0, 0, 0, 0, 0]

/-- `𝒬₃ ≡ {y ≤ z - 1, x' = x, y' = y + 1, z' = z}` (`main.tex:305`). -/
def phases1Q3 : SLCLoop ℚ 7 3 where
  matX := ![![0, 1, -1], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  matX' := ![![0, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]
  rhs := ![-1, 0, 0, -1, 1, 0, 0]

/-- `𝒬₄ ≡ {y ≥ z, x' = x - 1, y' = y, z' = z}` (`main.tex:306`). -/
def phases1Q4 : SLCLoop ℚ 7 3 where
  matX := ![![0, -1, 1], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  matX' := ![![0, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]
  rhs := ![0, 1, -1, 0, 0, 0, 0]

/-- `𝒬₅ ≡ {x ≥ 1, y ≤ z - 1, x' = x, y' = y + 1, z' = z}` (`main.tex:307`). -/
def phases1Q5 : SLCLoop ℚ 8 3 where
  matX := ![![-1, 0, 0], ![0, 1, -1],
    ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  matX' := ![![0, 0, 0], ![0, 0, 0],
    ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]
  rhs := ![-1, -1, 0, 0, -1, 1, 0, 0]

/-- `𝒬₆ ≡ {x ≥ 1, y ≥ z, x' = x - 1, y' = y, z' = z}` (`main.tex:308`). -/
def phases1Q6 : SLCLoop ℚ 8 3 where
  matX := ![![-1, 0, 0], ![0, -1, 1],
    ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  matX' := ![![0, 0, 0], ![0, 0, 0],
    ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]
  rhs := ![-1, 0, 1, -1, 0, 0, 0, 0]

/-- `𝒬₇ ≡ {x ≥ 1, y ≥ z, x' = x, y' = y, z' = z}` (`main.tex:309`). -/
def phases1Q7 : SLCLoop ℚ 8 3 where
  matX := ![![-1, 0, 0], ![0, -1, 1],
    ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  matX' := ![![0, 0, 0], ![0, 0, 0],
    ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]
  rhs := ![-1, 0, 0, 0, 0, 0, 0, 0]

/-- `𝒬₈ ≡ {x ≤ 0, y ≥ z, x' = x, y' = y, z' = z}` (`main.tex:310`). -/
def phases1Q8 : SLCLoop ℚ 8 3 where
  matX := ![![1, 0, 0], ![0, -1, 1],
    ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  matX' := ![![0, 0, 0], ![0, 0, 0],
    ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]
  rhs := ![0, 0, 0, 0, 0, 0, 0, 0]

/-- Characterization of `phases1Q0.step`. -/
theorem phases1Q0_step_iff (s s' : Fin 3 → ℚ) :
    phases1Q0.step s s' ↔ s' 0 = s 0 ∧ s' 1 = s 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp [phases1Q0, shiftMatX, shiftMatX', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      at h0 h1 h2 h3 h4 h5
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1Q0, shiftMatX, shiftMatX', Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Characterization of `phases1Q1.step`. -/
theorem phases1Q1_step_iff (s s' : Fin 3 → ℚ) :
    phases1Q1.step s s' ↔ 1 ≤ s 0 ∧ s' 0 = s 0 ∧ s' 1 = s 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    simp [phases1Q1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hg, h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1Q1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Characterization of `phases1Q2.step`. -/
theorem phases1Q2_step_iff (s s' : Fin 3 → ℚ) :
    phases1Q2.step s s' ↔ s 0 ≤ 0 ∧ s' 0 = s 0 ∧ s' 1 = s 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    simp [phases1Q2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hg, h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1Q2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Characterization of `phases1Q3.step`. -/
theorem phases1Q3_step_iff (s s' : Fin 3 → ℚ) :
    phases1Q3.step s s' ↔ s 1 ≤ s 2 - 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 + 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    simp [phases1Q3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hg, h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1Q3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Characterization of `phases1Q4.step`. -/
theorem phases1Q4_step_iff (s s' : Fin 3 → ℚ) :
    phases1Q4.step s s' ↔ s 2 ≤ s 1 ∧ s' 0 = s 0 - 1 ∧ s' 1 = s 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    simp [phases1Q4, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hg, h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1Q4, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Characterization of `phases1Q5.step`. -/
theorem phases1Q5_step_iff (s s' : Fin 3 → ℚ) :
    phases1Q5.step s s' ↔
      1 ≤ s 0 ∧ s 1 ≤ s 2 - 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 + 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [phases1Q5, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hg1, hg2, h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1Q5, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Characterization of `phases1Q6.step`. -/
theorem phases1Q6_step_iff (s s' : Fin 3 → ℚ) :
    phases1Q6.step s s' ↔
      1 ≤ s 0 ∧ s 2 ≤ s 1 ∧ s' 0 = s 0 - 1 ∧ s' 1 = s 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [phases1Q6, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hg1, hg2, h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1Q6, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Characterization of `phases1Q7.step`. -/
theorem phases1Q7_step_iff (s s' : Fin 3 → ℚ) :
    phases1Q7.step s s' ↔
      1 ≤ s 0 ∧ s 2 ≤ s 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [phases1Q7, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hg1, hg2, h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1Q7, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Characterization of `phases1Q8.step`. -/
theorem phases1Q8_step_iff (s s' : Fin 3 → ℚ) :
    phases1Q8.step s s' ↔
      s 0 ≤ 0 ∧ s 2 ≤ s 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [phases1Q8, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hg1, hg2, h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1Q8, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

end Phases1Polyhedra

/-! ### Section 3 Two-Loop Transformation & Formalization Note (`main.tex:589-602`) -/

section TwoLoopTransformation

/-- First loop of the literal Section 3 snippet (`main.tex:593`):
`while (x >= 0 and y <= z - 1) y = y + 1;`. -/
def phases1TwoLoopLiteral1 : SLCLoop ℚ 8 3 where
  matX := ![![-1, 0, 0], ![0, 1, -1],
    ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  matX' := ![![0, 0, 0], ![0, 0, 0],
    ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]
  rhs := ![0, -1, 0, 0, -1, 1, 0, 0]

/-- Second loop of the literal Section 3 snippet (`main.tex:594`):
`while (x >= 0 and y >= z) x = x - 1;`. -/
def phases1TwoLoopLiteral2 : SLCLoop ℚ 8 3 where
  matX := ![![-1, 0, 0], ![0, -1, 1],
    ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  matX' := ![![0, 0, 0], ![0, 0, 0],
    ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]]
  rhs := ![0, 0, 1, -1, 0, 0, 0, 0]

/-- Characterization of `phases1TwoLoopLiteral1.step`. -/
private theorem phases1TwoLoopLiteral1_step_iff (s s' : Fin 3 → ℚ) :
    phases1TwoLoopLiteral1.step s s' ↔
      0 ≤ s 0 ∧ s 1 ≤ s 2 - 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 + 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [phases1TwoLoopLiteral1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      at h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hg1, hg2, h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1TwoLoopLiteral1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Characterization of `phases1TwoLoopLiteral2.step`. -/
private theorem phases1TwoLoopLiteral2_step_iff (s s' : Fin 3 → ℚ) :
    phases1TwoLoopLiteral2.step s s' ↔
      0 ≤ s 0 ∧ s 2 ≤ s 1 ∧ s' 0 = s 0 - 1 ∧ s' 1 = s 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.step_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [phases1TwoLoopLiteral2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      at h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hg1, hg2, h0, h1, h2⟩ i
    fin_cases i <;>
      simp [phases1TwoLoopLiteral2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Disproof of semantic equivalence for the literal Section 3 snippet (`main.tex:593-594`,
which writes `x >= 0` instead of `x >= 1`): on initial integer state `(0, 0, 1)`, `phases1`
immediately halts at `(0, 0, 1)`, whereas the literal two-loop snippet transitions to `(-1, 1, 1)`
and halts there. -/
theorem phases1TwoLoopLiteral_not_equiv :
    Relation.Normal phases1IntStep ![0, 0, 1] ∧
      phases1TwoLoopLiteral1.intStep ![0, 0, 1] ![0, 1, 1] ∧
      Relation.Normal phases1TwoLoopLiteral1.intStep ![0, 1, 1] ∧
      phases1TwoLoopLiteral2.intStep ![0, 1, 1] ![-1, 1, 1] ∧
      Relation.Normal phases1TwoLoopLiteral2.intStep ![-1, 1, 1] ∧
      (![-1, 1, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
  have h1_iff : ∀ s s' : Fin 3 → ℤ, phases1TwoLoopLiteral1.intStep s s' ↔
      0 ≤ s 0 ∧ s 1 ≤ s 2 - 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 + 1 ∧ s' 2 = s 2 := by
    intro s s'
    rw [SLCLoop.intStep_iff, phases1TwoLoopLiteral1_step_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
        by exact_mod_cast h4, by exact_mod_cast h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
        by exact_mod_cast h4, by exact_mod_cast h5⟩
  have h2_iff : ∀ s s' : Fin 3 → ℤ, phases1TwoLoopLiteral2.intStep s s' ↔
      0 ≤ s 0 ∧ s 2 ≤ s 1 ∧ s' 0 = s 0 - 1 ∧ s' 1 = s 1 ∧ s' 2 = s 2 := by
    intro s s'
    rw [SLCLoop.intStep_iff, phases1TwoLoopLiteral2_step_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
        by exact_mod_cast h4, by exact_mod_cast h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
        by exact_mod_cast h4, by exact_mod_cast h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Relation.normal_iff]
    intro t ht
    have hx := ((phases1IntStep_iff _ _).mp ht).1
    simp at hx
  · rw [h1_iff]; norm_num
  · rw [Relation.normal_iff]
    intro t ht
    have hg := ((h1_iff _ _).mp ht).2.1
    simp at hg
  · rw [h2_iff]; norm_num
  · rw [Relation.normal_iff]
    intro t ht
    have hg := ((h2_iff _ _).mp ht).1
    simp at hg
  · intro heq
    have h0 := congrFun heq 0
    norm_num at h0

/-- `ρ₁(x, y, z) = z - y` is an LRF for the first phase loop `𝒬₅` (`main.tex:598-599`). -/
theorem phases1Q5_isLRF : IsLRF phases1Q5.step ⟨![0, -1, 1], 0⟩ := by
  rw [isLRF_iff]
  intro s s' h
  obtain ⟨_, hyz, _, hy', hz'⟩ := (phases1Q5_step_iff s s').mp h
  have hs : (⟨![0, -1, 1], 0⟩ : AffineFun ℚ 3).eval s = s 2 - s 1 := by
    rw [AffineFun.eval_eq_dotProduct_add]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hs' : (⟨![0, -1, 1], 0⟩ : AffineFun ℚ 3).eval s' = s' 2 - s' 1 := by
    rw [AffineFun.eval_eq_dotProduct_add]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [hs, hs']
  exact ⟨by linarith, by linarith⟩

/-- `ρ₂(x, y, z) = x` is an LRF for the second phase loop `𝒬₆` (`main.tex:599-600`). -/
theorem phases1Q6_isLRF : IsLRF phases1Q6.step ⟨![1, 0, 0], 0⟩ := by
  rw [isLRF_iff]
  intro s s' h
  obtain ⟨hx, _, hx', _, _⟩ := (phases1Q6_step_iff s s').mp h
  have hs : (⟨![1, 0, 0], 0⟩ : AffineFun ℚ 3).eval s = s 0 := by
    rw [AffineFun.eval_eq_dotProduct_add]
    simp [dotProduct, Fin.sum_univ_three]
  have hs' : (⟨![1, 0, 0], 0⟩ : AffineFun ℚ 3).eval s' = s' 0 := by
    rw [AffineFun.eval_eq_dotProduct_add]
    simp [dotProduct, Fin.sum_univ_three]
  rw [hs, hs']
  exact ⟨by linarith, by linarith⟩

/-- Exact final state of `phases1` on integer input `(x, y, z)`. -/
def phases1Final (s : Fin 3 → ℤ) : Fin 3 → ℤ :=
  if 1 ≤ s 0 then ![0, max (s 1) (s 2), s 2] else s

/-- Exact intermediate state after phase 1 (`𝒬₅`) on integer input `(x, y, z)`. -/
def phases1Mid (s : Fin 3 → ℤ) : Fin 3 → ℤ :=
  if 1 ≤ s 0 then ![s 0, max (s 1) (s 2), s 2] else s

private theorem phases1Q5_intStep_iff (s s' : Fin 3 → ℤ) :
    phases1Q5.intStep s s' ↔
      1 ≤ s 0 ∧ s 1 ≤ s 2 - 1 ∧ s' 0 = s 0 ∧ s' 1 = s 1 + 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.intStep_iff, phases1Q5_step_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
      by exact_mod_cast h4, by exact_mod_cast h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
      by exact_mod_cast h4, by exact_mod_cast h5⟩

private theorem phases1Q6_intStep_iff (s s' : Fin 3 → ℤ) :
    phases1Q6.intStep s s' ↔
      1 ≤ s 0 ∧ s 2 ≤ s 1 ∧ s' 0 = s 0 - 1 ∧ s' 1 = s 1 ∧ s' 2 = s 2 := by
  rw [SLCLoop.intStep_iff, phases1Q6_step_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
      by exact_mod_cast h4, by exact_mod_cast h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
      by exact_mod_cast h4, by exact_mod_cast h5⟩

private theorem phases1Q5_reaches_mid (s : Fin 3 → ℤ) :
    Relation.ReflTransGen phases1Q5.intStep s (phases1Mid s) ∧
      Relation.Normal phases1Q5.intStep (phases1Mid s) := by
  by_cases hx : 1 ≤ s 0
  · simp only [phases1Mid, hx, ↓reduceIte]
    have hgo : ∀ (k : ℕ) (x y z : ℤ), 1 ≤ x → z - y = (k : ℤ) →
        Relation.ReflTransGen phases1Q5.intStep ![x, y, z] ![x, z, z] := by
      intro k
      induction k with
      | zero =>
        intro x y z _ hzy
        have hyz : y = z := by omega
        subst hyz
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro x y z hx' hzy
        have hstep : phases1Q5.intStep ![x, y, z] ![x, y + 1, z] := by
          rw [phases1Q5_intStep_iff]
          exact ⟨hx', by simp; omega, rfl, rfl, rfl⟩
        exact Relation.ReflTransGen.head hstep (ih x (y + 1) z hx' (by omega))
    have hnorm : Relation.Normal phases1Q5.intStep ![s 0, max (s 1) (s 2), s 2] := by
      rw [Relation.normal_iff]
      intro t ht
      have hg := ((phases1Q5_intStep_iff _ _).mp ht).2.1
      simp at hg
    have hseq : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
    refine ⟨?_, hnorm⟩
    by_cases hyz : s 1 ≤ s 2
    · rw [max_eq_right hyz, hseq]
      exact hgo (s 2 - s 1).toNat (s 0) (s 1) (s 2) hx (by omega)
    · rw [max_eq_left (by omega), ← hseq]
  · simp only [phases1Mid, hx, ↓reduceIte]
    refine ⟨Relation.ReflTransGen.refl, ?_⟩
    rw [Relation.normal_iff]
    intro t ht
    exact hx ((phases1Q5_intStep_iff _ _).mp ht).1

private theorem phases1Q6_reaches_final (s : Fin 3 → ℤ) :
    Relation.ReflTransGen phases1Q6.intStep (phases1Mid s) (phases1Final s) ∧
      Relation.Normal phases1Q6.intStep (phases1Final s) := by
  by_cases hx : 1 ≤ s 0
  · simp only [phases1Mid, phases1Final, hx, ↓reduceIte]
    have hgo : ∀ (k : ℕ) (y z : ℤ), z ≤ y →
        Relation.ReflTransGen phases1Q6.intStep ![(k : ℤ), y, z] ![0, y, z] := by
      intro k
      induction k with
      | zero =>
        intro y z _
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro y z hzy
        have hstep : phases1Q6.intStep ![((k + 1 : ℕ) : ℤ), y, z] ![(k : ℤ), y, z] := by
          rw [phases1Q6_intStep_iff]
          exact ⟨by simp, by simp [hzy], by simp, rfl, rfl⟩
        exact Relation.ReflTransGen.head hstep (ih y z hzy)
    have hnorm : Relation.Normal phases1Q6.intStep ![0, max (s 1) (s 2), s 2] := by
      rw [Relation.normal_iff]
      intro t ht
      have hg := ((phases1Q6_intStep_iff _ _).mp ht).1
      simp at hg
    refine ⟨?_, hnorm⟩
    have hnat : ((s 0).toNat : ℤ) = s 0 := by omega
    rw [← hnat]
    exact hgo (s 0).toNat (max (s 1) (s 2)) (s 2) (le_max_right _ _)
  · simp only [phases1Mid, phases1Final, hx, ↓reduceIte]
    refine ⟨Relation.ReflTransGen.refl, ?_⟩
    rw [Relation.normal_iff]
    intro t ht
    exact hx ((phases1Q6_intStep_iff _ _).mp ht).1

/-- Repaired Section 3 two-loop equivalence (`main.tex:589-600`, with corrected guard `x >= 1`):
for every integer initial state `s`, both `phases1` and the sequential composition of the two
LRF-terminating loops (`𝒬₅` followed by `𝒬₆`) reach the exact same normal state `phases1Final s`. -/
theorem phases1TwoLoop_int_equiv (s : Fin 3 → ℤ) :
    (Relation.ReflTransGen phases1IntStep s (phases1Final s) ∧
      Relation.Normal phases1IntStep (phases1Final s)) ∧
    (Relation.ReflTransGen phases1Q5.intStep s (phases1Mid s) ∧
      Relation.Normal phases1Q5.intStep (phases1Mid s) ∧
      Relation.ReflTransGen phases1Q6.intStep (phases1Mid s) (phases1Final s) ∧
      Relation.Normal phases1Q6.intStep (phases1Final s)) := by
  have h5 := phases1Q5_reaches_mid s
  have h6 := phases1Q6_reaches_final s
  have hsub5 : ∀ a b, phases1Q5.intStep a b → phases1IntStep a b := by
    intro a b h
    obtain ⟨h1, h2, h3, h4, h5⟩ := (phases1Q5_intStep_iff a b).mp h
    exact ⟨h1, Or.inl ⟨h2, h3, h4, h5⟩⟩
  have hsub6 : ∀ a b, phases1Q6.intStep a b → phases1IntStep a b := by
    intro a b h
    obtain ⟨h1, h2, h3, h4, h5⟩ := (phases1Q6_intStep_iff a b).mp h
    exact ⟨h1, Or.inr ⟨h2, h3, h4, h5⟩⟩
  have hmono : ∀ {r : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop} {a b},
      (∀ u v, r u v → phases1IntStep u v) →
      Relation.ReflTransGen r a b → Relation.ReflTransGen phases1IntStep a b := by
    intro r a b hsub hrt
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (hsub _ _ hstep)
  have hreach1 : Relation.ReflTransGen phases1IntStep s (phases1Mid s) :=
    hmono hsub5 h5.1
  have hreach2 : Relation.ReflTransGen phases1IntStep (phases1Mid s) (phases1Final s) :=
    hmono hsub6 h6.1
  have hnorm : Relation.Normal phases1IntStep (phases1Final s) := by
    rw [Relation.normal_iff]
    intro t ht
    have hx := ((phases1IntStep_iff _ _).mp ht).1
    by_cases hs : 1 ≤ s 0
    · simp only [phases1Final, hs, ↓reduceIte, Matrix.cons_val_zero] at hx
      omega
    · simp only [phases1Final, hs, ↓reduceIte] at hx
  exact ⟨⟨hreach1.trans hreach2, hnorm⟩, ⟨h5.1, h5.2, h6.1, h6.2⟩⟩

end TwoLoopTransformation

/-! ### Figure 1 Transition Systems `𝒯` & `𝒯_pe`, CHCs, and CFR (`main.tex:237-318, 658-699`) -/

section Phases1TS

/-- Control-flow locations of the original transition system `𝒯` in Figure 1
(`main.tex:239-242`): `n0`, `n1`, `n2`, `n3`. -/
inductive Phases1Loc
  | n0
  | n1
  | n2
  | n3
  deriving DecidableEq

/-- `Phases1Loc` is finite (4 locations). -/
instance : Finite Phases1Loc :=
  Finite.of_equiv (Fin 4)
    { toFun := fun i ↦ match i with | 0 => .n0 | 1 => .n1 | 2 => .n2 | 3 => .n3
      invFun := fun l ↦ match l with | .n0 => 0 | .n1 => 1 | .n2 => 2 | .n3 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun l ↦ by cases l <;> rfl }

/-- Control-flow locations of the refined transition system `𝒯_pe` in Figure 1
(`main.tex:262-272`): `n0`, `n1_3` (`n₁³`), `n3_2` (`n₃²`), `n2_2` (`n₂²`), `n1_2` (`n₁²`),
`n2_1` (`n₂¹`), `n3_1` (`n₃¹`), `n1_1` (`n₁¹`). -/
inductive Phases1PELoc
  | n0
  | n1_3
  | n3_2
  | n2_2
  | n1_2
  | n2_1
  | n3_1
  | n1_1
  deriving DecidableEq

/-- `Phases1PELoc` is finite (8 locations). -/
instance : Finite Phases1PELoc :=
  Finite.of_equiv (Fin 8)
    { toFun := fun i ↦ match i with
        | 0 => .n0 | 1 => .n1_3 | 2 => .n3_2 | 3 => .n2_2
        | 4 => .n1_2 | 5 => .n2_1 | 6 => .n3_1 | 7 => .n1_1
      invFun := fun l ↦ match l with
        | .n0 => 0 | .n1_3 => 1 | .n3_2 => 2 | .n2_2 => 3
        | .n1_2 => 4 | .n2_1 => 5 | .n3_1 => 6 | .n1_1 => 7
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun l ↦ by cases l <;> rfl }

/-- Original transition system `𝒯` for `phases1` from Figure 1 (`main.tex:237-252, 664-672`). -/
def tsPhases1 : TransitionSystem Phases1Loc ℚ 3 where
  edges := [
    ⟨.n0, .n1, 6, phases1Q0⟩,
    ⟨.n1, .n2, 7, phases1Q1⟩,
    ⟨.n1, .n3, 7, phases1Q2⟩,
    ⟨.n2, .n1, 7, phases1Q3⟩,
    ⟨.n2, .n1, 7, phases1Q4⟩
  ]

/-- Refined transition system `𝒯_pe` obtained by CHC partial evaluation (`main.tex:260-292,
679-694`). -/
def tsPhases1PE : TransitionSystem Phases1PELoc ℚ 3 where
  edges := [
    ⟨.n0, .n1_3, 6, phases1Q0⟩,
    ⟨.n1_3, .n3_2, 7, phases1Q2⟩,
    ⟨.n1_3, .n2_2, 7, phases1Q1⟩,
    ⟨.n2_2, .n1_2, 8, phases1Q5⟩,
    ⟨.n2_2, .n1_1, 8, phases1Q6⟩,
    ⟨.n1_2, .n2_2, 7, phases1Q1⟩,
    ⟨.n1_1, .n3_1, 8, phases1Q8⟩,
    ⟨.n1_1, .n2_1, 8, phases1Q7⟩,
    ⟨.n2_1, .n1_1, 8, phases1Q6⟩
  ]

/-- Linear CHC encoding of `𝒯` (`main.tex:664-672`). -/
def chcPhases1 : LinearCHC Phases1Loc ℚ 3 :=
  tsToCHC tsPhases1

/-- Linear CHC encoding of `𝒯_pe` (`main.tex:679-694`). -/
def chcPhases1PE : LinearCHC Phases1PELoc ℚ 3 :=
  tsToCHC tsPhases1PE

/-- `chcPhases1` has 5 clauses and translates back to `tsPhases1` (`main.tex:661-672`). -/
theorem chcPhases1_spec :
    chcPhases1.clauses.length = 5 ∧ chcToTS chcPhases1 = tsPhases1 :=
  ⟨by rw [chcPhases1, tsToCHC_clauses_length]; rfl, chcToTS_tsToCHC tsPhases1⟩

/-- `chcPhases1PE` has 9 clauses and translates back to `tsPhases1PE` (`main.tex:679-697`). -/
theorem chcPhases1PE_spec :
    chcPhases1PE.clauses.length = 9 ∧ chcToTS chcPhases1PE = tsPhases1PE :=
  ⟨by rw [chcPhases1PE, tsToCHC_clauses_length]; rfl, chcToTS_tsToCHC tsPhases1PE⟩

/-- The original transition system `𝒯` admits no per-location LRF (`main.tex:581-582`). -/
theorem tsPhases1_no_isLRF : ¬ ∃ ρ : Phases1Loc → AffineFun ℚ 3, TSIsLRF tsPhases1 ρ := by
  rintro ⟨ρ, hρ⟩
  rw [tsIsLRF_iff] at hρ
  have h1 : ∀ s s', phases1Q1.step s s' →
      0 ≤ (ρ .n1).eval s ∧ 1 ≤ (ρ .n1).eval s - (ρ .n2).eval s' :=
    hρ ⟨.n1, .n2, 7, phases1Q1⟩ (by simp [tsPhases1])
  have h3 : ∀ s s', phases1Q3.step s s' →
      0 ≤ (ρ .n2).eval s ∧ 1 ≤ (ρ .n2).eval s - (ρ .n1).eval s' :=
    hρ ⟨.n2, .n1, 7, phases1Q3⟩ (by simp [tsPhases1])
  have h4 : ∀ s s', phases1Q4.step s s' →
      0 ≤ (ρ .n2).eval s ∧ 1 ≤ (ρ .n2).eval s - (ρ .n1).eval s' :=
    hρ ⟨.n2, .n1, 7, phases1Q4⟩ (by simp [tsPhases1])
  apply phases1_no_isLRF
  refine ⟨ρ .n1, ?_⟩
  rw [isLRF_iff]
  intro s s' hstep
  obtain ⟨hx, hbranch⟩ := (phases1Step_iff s s').mp hstep
  have hq1 : phases1Q1.step s s := (phases1Q1_step_iff s s).mpr ⟨hx, rfl, rfl, rfl⟩
  obtain ⟨hnn1, hdec1⟩ := h1 s s hq1
  rcases hbranch with ⟨hyz, hx', hy', hz'⟩ | ⟨hzy, hx', hy', hz'⟩
  · have hq3 : phases1Q3.step s s' := (phases1Q3_step_iff s s').mpr ⟨hyz, hx', hy', hz'⟩
    have ⟨_, hdec3⟩ := h3 s s' hq3
    exact ⟨hnn1, by linarith⟩
  · have hq4 : phases1Q4.step s s' := (phases1Q4_step_iff s s').mpr ⟨hzy, hx', hy', hz'⟩
    have ⟨_, hdec4⟩ := h4 s s' hq4
    exact ⟨hnn1, by linarith⟩

/-- Location projection from `𝒯_pe` to `𝒯`. -/
def phases1PEProj : Phases1PELoc → Phases1Loc
  | .n0 => .n0
  | .n1_3 => .n1
  | .n3_2 => .n3
  | .n2_2 => .n2
  | .n1_2 => .n1
  | .n2_1 => .n2
  | .n3_1 => .n3
  | .n1_1 => .n1

/-- Location invariant for the CFR bisimulation between `𝒯_pe` and `𝒯`. -/
def phases1PEInv : Phases1PELoc → (Fin 3 → ℚ) → Prop
  | .n0, _ => True
  | .n1_3, _ => True
  | .n3_2, s => s 0 ≤ 0
  | .n2_2, s => 1 ≤ s 0
  | .n1_2, s => 1 ≤ s 0
  | .n1_1, s => s 2 ≤ s 1
  | .n2_1, s => 1 ≤ s 0 ∧ s 2 ≤ s 1
  | .n3_1, s => s 0 ≤ 0 ∧ s 2 ≤ s 1

private theorem tsPhases1_step_of_edge {e : PolyEdge Phases1Loc ℚ 3}
    (he : e ∈ tsPhases1.edges) {s s' : Fin 3 → ℚ} (hs : e.loop.step s s') :
    tsPhases1.step (e.src, s) (e.dst, s') :=
  (tsPhases1.step_iff _ _).mpr ⟨e, he, rfl, rfl, hs⟩

private theorem tsPhases1PE_step_of_edge {e : PolyEdge Phases1PELoc ℚ 3}
    (he : e ∈ tsPhases1PE.edges) {s s' : Fin 3 → ℚ} (hs : e.loop.step s s') :
    tsPhases1PE.step (e.src, s) (e.dst, s') :=
  (tsPhases1PE.step_iff _ _).mpr ⟨e, he, rfl, rfl, hs⟩

/-- `𝒯_pe` is a verified Control-Flow Refinement (`IsCFRefinement`) of `𝒯` from initial location
`n0` (`main.tex:658-697`), inducing genuine `Cslib.LTS.IsBisimulation` equivalences over both
`ℚ` and `ℤ`. -/
def tsPhases1_isCFRefinement :
    IsCFRefinement tsPhases1 .n0 tsPhases1PE .n0 where
  proj := phases1PEProj
  inv := phases1PEInv
  proj_init := rfl
  inv_init := fun _ ↦ trivial
  sound := by
    intro l' x l'' x' _ hstep'
    obtain ⟨e, he, hsrc, hdst, hq⟩ := (tsPhases1PE.step_iff _ _).mp hstep'
    simp only [tsPhases1PE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hsrc <;> cases hdst
    · exact ⟨tsPhases1_step_of_edge (e := ⟨.n0, .n1, 6, phases1Q0⟩) (by simp [tsPhases1]) hq,
        trivial⟩
    · obtain ⟨hg, hx, _, _⟩ := (phases1Q2_step_iff x x').mp hq
      exact ⟨tsPhases1_step_of_edge (e := ⟨.n1, .n3, 7, phases1Q2⟩) (by simp [tsPhases1]) hq,
        by simp [phases1PEInv]; linarith⟩
    · obtain ⟨hg, hx, _, _⟩ := (phases1Q1_step_iff x x').mp hq
      exact ⟨tsPhases1_step_of_edge (e := ⟨.n1, .n2, 7, phases1Q1⟩) (by simp [tsPhases1]) hq,
        by simp [phases1PEInv]; linarith⟩
    · obtain ⟨hg1, hg2, hx, hy, hz⟩ := (phases1Q5_step_iff x x').mp hq
      exact ⟨tsPhases1_step_of_edge (e := ⟨.n2, .n1, 7, phases1Q3⟩) (by simp [tsPhases1])
        ((phases1Q3_step_iff x x').mpr ⟨hg2, hx, hy, hz⟩), by simp [phases1PEInv]; linarith⟩
    · obtain ⟨hg1, hg2, hx, hy, hz⟩ := (phases1Q6_step_iff x x').mp hq
      exact ⟨tsPhases1_step_of_edge (e := ⟨.n2, .n1, 7, phases1Q4⟩) (by simp [tsPhases1])
        ((phases1Q4_step_iff x x').mpr ⟨hg2, hx, hy, hz⟩), by simp [phases1PEInv]; linarith⟩
    · obtain ⟨hg, hx, _, _⟩ := (phases1Q1_step_iff x x').mp hq
      exact ⟨tsPhases1_step_of_edge (e := ⟨.n1, .n2, 7, phases1Q1⟩) (by simp [tsPhases1]) hq,
        by simp [phases1PEInv]; linarith⟩
    · obtain ⟨hg1, hg2, hx, hy, hz⟩ := (phases1Q8_step_iff x x').mp hq
      exact ⟨tsPhases1_step_of_edge (e := ⟨.n1, .n3, 7, phases1Q2⟩) (by simp [tsPhases1])
        ((phases1Q2_step_iff x x').mpr ⟨hg1, hx, hy, hz⟩),
        by simp only [phases1PEInv]; exact ⟨by linarith, by linarith⟩⟩
    · obtain ⟨hg1, hg2, hx, hy, hz⟩ := (phases1Q7_step_iff x x').mp hq
      exact ⟨tsPhases1_step_of_edge (e := ⟨.n1, .n2, 7, phases1Q1⟩) (by simp [tsPhases1])
        ((phases1Q1_step_iff x x').mpr ⟨hg1, hx, hy, hz⟩),
        by simp only [phases1PEInv]; exact ⟨by linarith, by linarith⟩⟩
    · obtain ⟨hg1, hg2, hx, hy, hz⟩ := (phases1Q6_step_iff x x').mp hq
      exact ⟨tsPhases1_step_of_edge (e := ⟨.n2, .n1, 7, phases1Q4⟩) (by simp [tsPhases1])
        ((phases1Q4_step_iff x x').mpr ⟨hg2, hx, hy, hz⟩), by simp [phases1PEInv]; linarith⟩
  complete := by
    intro l' x l₂ x' hinv hstep
    obtain ⟨e, he, hsrc, hdst, hq⟩ := (tsPhases1.step_iff _ _).mp hstep
    simp only [tsPhases1, List.mem_cons, List.not_mem_nil, or_false] at he
    cases l'
    · -- n0
      rcases he with rfl | rfl | rfl | rfl | rfl <;> cases hdst <;>
        simp [phases1PEProj] at hsrc
      exact ⟨.n1_3, rfl, trivial,
        tsPhases1PE_step_of_edge (e := ⟨.n0, .n1_3, 6, phases1Q0⟩) (by simp [tsPhases1PE]) hq⟩
    · -- n1_3
      rcases he with rfl | rfl | rfl | rfl | rfl <;> cases hdst <;>
        simp [phases1PEProj] at hsrc
      · obtain ⟨hg, hx, _, _⟩ := (phases1Q1_step_iff x x').mp hq
        exact ⟨.n2_2, rfl, by simp [phases1PEInv]; linarith,
          tsPhases1PE_step_of_edge (e := ⟨.n1_3, .n2_2, 7, phases1Q1⟩) (by simp [tsPhases1PE]) hq⟩
      · obtain ⟨hg, hx, _, _⟩ := (phases1Q2_step_iff x x').mp hq
        exact ⟨.n3_2, rfl, by simp [phases1PEInv]; linarith,
          tsPhases1PE_step_of_edge (e := ⟨.n1_3, .n3_2, 7, phases1Q2⟩) (by simp [tsPhases1PE]) hq⟩
    · -- n3_2
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [phases1PEProj] at hsrc
    · -- n2_2 (inv: 1 ≤ x 0)
      simp only [phases1PEInv] at hinv
      rcases he with rfl | rfl | rfl | rfl | rfl <;> cases hdst <;>
        simp [phases1PEProj] at hsrc
      · obtain ⟨hg, hx, hy, hz⟩ := (phases1Q3_step_iff x x').mp hq
        exact ⟨.n1_2, rfl, by simp [phases1PEInv]; linarith,
          tsPhases1PE_step_of_edge (e := ⟨.n2_2, .n1_2, 8, phases1Q5⟩) (by simp [tsPhases1PE])
            ((phases1Q5_step_iff x x').mpr ⟨hinv, hg, hx, hy, hz⟩)⟩
      · obtain ⟨hg, hx, hy, hz⟩ := (phases1Q4_step_iff x x').mp hq
        exact ⟨.n1_1, rfl, by simp [phases1PEInv]; linarith,
          tsPhases1PE_step_of_edge (e := ⟨.n2_2, .n1_1, 8, phases1Q6⟩) (by simp [tsPhases1PE])
            ((phases1Q6_step_iff x x').mpr ⟨hinv, hg, hx, hy, hz⟩)⟩
    · -- n1_2 (inv: 1 ≤ x 0)
      simp only [phases1PEInv] at hinv
      rcases he with rfl | rfl | rfl | rfl | rfl <;> cases hdst <;>
        simp [phases1PEProj] at hsrc
      · obtain ⟨hg, hx, _, _⟩ := (phases1Q1_step_iff x x').mp hq
        exact ⟨.n2_2, rfl, by simp [phases1PEInv]; linarith,
          tsPhases1PE_step_of_edge (e := ⟨.n1_2, .n2_2, 7, phases1Q1⟩) (by simp [tsPhases1PE]) hq⟩
      · obtain ⟨hg, _, _, _⟩ := (phases1Q2_step_iff x x').mp hq
        linarith
    · -- n2_1 (inv: 1 ≤ x 0 ∧ x 2 ≤ x 1)
      simp only [phases1PEInv] at hinv
      rcases he with rfl | rfl | rfl | rfl | rfl <;> cases hdst <;>
        simp [phases1PEProj] at hsrc
      · obtain ⟨hg, _, _, _⟩ := (phases1Q3_step_iff x x').mp hq
        linarith
      · obtain ⟨hg, hx, hy, hz⟩ := (phases1Q4_step_iff x x').mp hq
        exact ⟨.n1_1, rfl, by simp [phases1PEInv]; linarith,
          tsPhases1PE_step_of_edge (e := ⟨.n2_1, .n1_1, 8, phases1Q6⟩) (by simp [tsPhases1PE])
            ((phases1Q6_step_iff x x').mpr ⟨hinv.1, hg, hx, hy, hz⟩)⟩
    · -- n3_1
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [phases1PEProj] at hsrc
    · -- n1_1 (inv: x 2 ≤ x 1)
      simp only [phases1PEInv] at hinv
      rcases he with rfl | rfl | rfl | rfl | rfl <;> cases hdst <;>
        simp [phases1PEProj] at hsrc
      · obtain ⟨hg, hx, hy, hz⟩ := (phases1Q1_step_iff x x').mp hq
        exact ⟨.n2_1, rfl, by simp only [phases1PEInv]; exact ⟨by linarith, by linarith⟩,
          tsPhases1PE_step_of_edge (e := ⟨.n1_1, .n2_1, 8, phases1Q7⟩) (by simp [tsPhases1PE])
            ((phases1Q7_step_iff x x').mpr ⟨hg, hinv, hx, hy, hz⟩)⟩
      · obtain ⟨hg, hx, hy, hz⟩ := (phases1Q2_step_iff x x').mp hq
        exact ⟨.n3_1, rfl, by simp only [phases1PEInv]; exact ⟨by linarith, by linarith⟩,
          tsPhases1PE_step_of_edge (e := ⟨.n1_1, .n3_1, 8, phases1Q8⟩) (by simp [tsPhases1PE])
            ((phases1Q8_step_iff x x').mpr ⟨hg, hinv, hx, hy, hz⟩)⟩

/-- Topological stratum rank of `Phases1PELoc`, separating the two nontrivial SCCs
`{n2_2, n1_2}` (rank 2) and `{n1_1, n2_1}` (rank 1) from all singleton locations. -/
private def phases1PERank : Phases1PELoc → ℕ
  | .n0 => 5
  | .n1_3 => 4
  | .n3_2 => 3
  | .n2_2 => 2
  | .n1_2 => 2
  | .n1_1 => 1
  | .n2_1 => 1
  | .n3_1 => 0

private theorem phases1PERank_le_of_cfgEdge {l l' : Phases1PELoc}
    (h : tsPhases1PE.cfgEdge l l') : phases1PERank l' ≤ phases1PERank l := by
  obtain ⟨e, he, rfl, rfl⟩ := (tsPhases1PE.cfgEdge_iff l l').mp h
  simp only [tsPhases1PE, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem phases1PERank_le_of_reach {l l' : Phases1PELoc}
    (h : Relation.ReflTransGen tsPhases1PE.cfgEdge l l') :
    phases1PERank l' ≤ phases1PERank l := by
  induction h with
  | refl => exact le_rfl
  | tail _ hedge ih => exact (phases1PERank_le_of_cfgEdge hedge).trans ih

private theorem phases1PERank_eq_of_sameSCC {l l' : Phases1PELoc}
    (h : tsPhases1PE.sameSCC l l') : phases1PERank l = phases1PERank l' := by
  obtain ⟨h1, h2⟩ := (tsPhases1PE.sameSCC_iff l l').mp h
  exact le_antisymm (phases1PERank_le_of_reach h2) (phases1PERank_le_of_reach h1)

/-- The refined transition system `𝒯_pe` terminates over `ℚ`, proved via SCC decomposition using
only LRFs: `z - y` on SCC `{n2_2, n1_2}` and `x` on SCC `{n1_1, n2_1}` (`main.tex:697-699`). -/
theorem tsPhases1PE_terminating : Relation.Terminating tsPhases1PE.step := by
  refine ts_terminating_of_scc_cutsetLRF fun l₀ ↦ ?_
  have htrivial : (∀ l, phases1PERank l = phases1PERank l₀ → l = l₀) →
      ∃ (Cut : PolyEdge Phases1PELoc ℚ 3 → Prop) (ρ : Phases1PELoc → AffineFun ℚ 3),
        Relation.Terminating (fun l l' ↦ tsPhases1PE.sameSCC l₀ l ∧ tsPhases1PE.sameSCC l₀ l' ∧
          ∃ e ∈ tsPhases1PE.edges, ¬ Cut e ∧ e.src = l ∧ e.dst = l') ∧
        (∀ e ∈ tsPhases1PE.edges, tsPhases1PE.sameSCC l₀ e.src → tsPhases1PE.sameSCC l₀ e.dst →
          ∀ x x', e.loop.step x x' → (ρ e.dst).eval x' ≤ (ρ e.src).eval x) ∧
        (∀ e ∈ tsPhases1PE.edges, tsPhases1PE.sameSCC l₀ e.src → tsPhases1PE.sameSCC l₀ e.dst →
          Cut e → ∀ x x', e.loop.step x x' →
            0 ≤ (ρ e.src).eval x ∧ 1 ≤ (ρ e.src).eval x - (ρ e.dst).eval x') := by
    intro huniq
    refine ⟨fun _ ↦ True, fun _ ↦ AffineFun.zero, ?_, ?_, ?_⟩
    · rw [Relation.Terminating.iff_isEmpty_chain]
      exact ⟨fun ⟨g, hg⟩ ↦ let ⟨_, _, _, _, hnt, _, _⟩ := hg 0; hnt trivial⟩
    · intro e he h1 h2
      have hsrc := huniq e.src (phases1PERank_eq_of_sameSCC h1).symm
      have hdst := huniq e.dst (phases1PERank_eq_of_sameSCC h2).symm
      have hne : e.src ≠ e.dst := by
        simp only [tsPhases1PE, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hne (hsrc.trans hdst.symm)).elim
    · intro e he h1 h2
      have hsrc := huniq e.src (phases1PERank_eq_of_sameSCC h1).symm
      have hdst := huniq e.dst (phases1PERank_eq_of_sameSCC h2).symm
      have hne : e.src ≠ e.dst := by
        simp only [tsPhases1PE, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hne (hsrc.trans hdst.symm)).elim
  have hscc1 : phases1PERank l₀ = 2 →
      ∃ (Cut : PolyEdge Phases1PELoc ℚ 3 → Prop) (ρ : Phases1PELoc → AffineFun ℚ 3),
        Relation.Terminating (fun l l' ↦ tsPhases1PE.sameSCC l₀ l ∧ tsPhases1PE.sameSCC l₀ l' ∧
          ∃ e ∈ tsPhases1PE.edges, ¬ Cut e ∧ e.src = l ∧ e.dst = l') ∧
        (∀ e ∈ tsPhases1PE.edges, tsPhases1PE.sameSCC l₀ e.src → tsPhases1PE.sameSCC l₀ e.dst →
          ∀ x x', e.loop.step x x' → (ρ e.dst).eval x' ≤ (ρ e.src).eval x) ∧
        (∀ e ∈ tsPhases1PE.edges, tsPhases1PE.sameSCC l₀ e.src → tsPhases1PE.sameSCC l₀ e.dst →
          Cut e → ∀ x x', e.loop.step x x' →
            0 ≤ (ρ e.src).eval x ∧ 1 ≤ (ρ e.src).eval x - (ρ e.dst).eval x') := by
    intro hrank
    refine ⟨fun e ↦ e.src = .n2_2 ∧ e.dst = .n1_2, fun _ ↦ ⟨![0, -1, 1], 0⟩, ?_, ?_, ?_⟩
    · rw [Relation.Terminating.iff_isEmpty_chain]
      refine ⟨fun ⟨g, hg⟩ ↦ ?_⟩
      obtain ⟨hs0, hs1, e0, he0, hnc0, hsrc0, hdst0⟩ := hg 0
      obtain ⟨_, hs2, e1, he1, hnc1, hsrc1, hdst1⟩ := hg 1
      have hr0 := hrank.symm.trans (phases1PERank_eq_of_sameSCC hs0)
      have hr1 := hrank.symm.trans (phases1PERank_eq_of_sameSCC hs1)
      have hr2 := hrank.symm.trans (phases1PERank_eq_of_sameSCC hs2)
      rw [← hsrc0] at hr0
      rw [← hdst0] at hr1
      rw [← hdst1] at hr2
      simp only [tsPhases1PE, List.mem_cons, List.not_mem_nil, or_false] at he0 he1
      rcases he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [phases1PERank] at hr0
      · simp [phases1PERank] at hr0
      · simp [phases1PERank] at hr0
      · exact hnc0 ⟨rfl, rfl⟩
      · simp [phases1PERank] at hr1
      · rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [phases1PERank] at hr2
        · simp [phases1PERank] at hr2
        · have hcontra : (Phases1PELoc.n2_2 : Phases1PELoc) = .n1_3 := hdst0.trans hsrc1.symm
          cases hcontra
        · exact hnc1 ⟨rfl, rfl⟩
        · simp [phases1PERank] at hr2
        · have hcontra : (Phases1PELoc.n2_2 : Phases1PELoc) = .n1_2 := hdst0.trans hsrc1.symm
          cases hcontra
        · simp [phases1PERank] at hr2
        · simp [phases1PERank] at hr2
        · simp [phases1PERank] at hr2
      · simp [phases1PERank] at hr0
      · simp [phases1PERank] at hr0
      · simp [phases1PERank] at hr0
    · intro e he h1 h2 x x' hstep
      have hr1 := hrank.symm.trans (phases1PERank_eq_of_sameSCC h1)
      have hr2 := hrank.symm.trans (phases1PERank_eq_of_sameSCC h2)
      simp only [tsPhases1PE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [phases1PERank] at hr1
      · simp [phases1PERank] at hr1
      · simp [phases1PERank] at hr1
      · have ⟨_, hdec⟩ := (isLRF_iff.mp phases1Q5_isLRF) x x' hstep
        linarith
      · simp [phases1PERank] at hr2
      · obtain ⟨_, _, hy', hz'⟩ := (phases1Q1_step_iff x x').mp hstep
        change (⟨![0, -1, 1], 0⟩ : AffineFun ℚ 3).eval x' ≤
          (⟨![0, -1, 1], 0⟩ : AffineFun ℚ 3).eval x
        rw [AffineFun.eval_eq_dotProduct_add, AffineFun.eval_eq_dotProduct_add]
        simp [dotProduct, Fin.sum_univ_three, hy', hz']
      · simp [phases1PERank] at hr1
      · simp [phases1PERank] at hr1
      · simp [phases1PERank] at hr1
    · intro e he _ _ hcut x x' hstep
      simp only [tsPhases1PE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hcut.1
      · cases hcut.1
      · cases hcut.1
      · exact (isLRF_iff.mp phases1Q5_isLRF) x x' hstep
      · cases hcut.2
      · cases hcut.1
      · cases hcut.1
      · cases hcut.1
      · cases hcut.1
  have hscc2 : phases1PERank l₀ = 1 →
      ∃ (Cut : PolyEdge Phases1PELoc ℚ 3 → Prop) (ρ : Phases1PELoc → AffineFun ℚ 3),
        Relation.Terminating (fun l l' ↦ tsPhases1PE.sameSCC l₀ l ∧ tsPhases1PE.sameSCC l₀ l' ∧
          ∃ e ∈ tsPhases1PE.edges, ¬ Cut e ∧ e.src = l ∧ e.dst = l') ∧
        (∀ e ∈ tsPhases1PE.edges, tsPhases1PE.sameSCC l₀ e.src → tsPhases1PE.sameSCC l₀ e.dst →
          ∀ x x', e.loop.step x x' → (ρ e.dst).eval x' ≤ (ρ e.src).eval x) ∧
        (∀ e ∈ tsPhases1PE.edges, tsPhases1PE.sameSCC l₀ e.src → tsPhases1PE.sameSCC l₀ e.dst →
          Cut e → ∀ x x', e.loop.step x x' →
            0 ≤ (ρ e.src).eval x ∧ 1 ≤ (ρ e.src).eval x - (ρ e.dst).eval x') := by
    intro hrank
    refine ⟨fun e ↦ e.src = .n2_1 ∧ e.dst = .n1_1, fun _ ↦ ⟨![1, 0, 0], 0⟩, ?_, ?_, ?_⟩
    · rw [Relation.Terminating.iff_isEmpty_chain]
      refine ⟨fun ⟨g, hg⟩ ↦ ?_⟩
      obtain ⟨hs0, hs1, e0, he0, hnc0, hsrc0, hdst0⟩ := hg 0
      obtain ⟨_, hs2, e1, he1, hnc1, hsrc1, hdst1⟩ := hg 1
      have hr0 := hrank.symm.trans (phases1PERank_eq_of_sameSCC hs0)
      have hr1 := hrank.symm.trans (phases1PERank_eq_of_sameSCC hs1)
      have hr2 := hrank.symm.trans (phases1PERank_eq_of_sameSCC hs2)
      rw [← hsrc0] at hr0
      rw [← hdst0] at hr1
      rw [← hdst1] at hr2
      simp only [tsPhases1PE, List.mem_cons, List.not_mem_nil, or_false] at he0 he1
      rcases he0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [phases1PERank] at hr0
      · simp [phases1PERank] at hr0
      · simp [phases1PERank] at hr0
      · simp [phases1PERank] at hr0
      · simp [phases1PERank] at hr0
      · simp [phases1PERank] at hr0
      · simp [phases1PERank] at hr1
      · rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [phases1PERank] at hr2
        · simp [phases1PERank] at hr2
        · simp [phases1PERank] at hr2
        · simp [phases1PERank] at hr2
        · have hcontra : (Phases1PELoc.n2_1 : Phases1PELoc) = .n2_2 := hdst0.trans hsrc1.symm
          cases hcontra
        · simp [phases1PERank] at hr2
        · simp [phases1PERank] at hr2
        · have hcontra : (Phases1PELoc.n2_1 : Phases1PELoc) = .n1_1 := hdst0.trans hsrc1.symm
          cases hcontra
        · exact hnc1 ⟨rfl, rfl⟩
      · exact hnc0 ⟨rfl, rfl⟩
    · intro e he h1 h2 x x' hstep
      have hr1 := hrank.symm.trans (phases1PERank_eq_of_sameSCC h1)
      have hr2 := hrank.symm.trans (phases1PERank_eq_of_sameSCC h2)
      simp only [tsPhases1PE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [phases1PERank] at hr1
      · simp [phases1PERank] at hr1
      · simp [phases1PERank] at hr1
      · simp [phases1PERank] at hr1
      · simp [phases1PERank] at hr1
      · simp [phases1PERank] at hr1
      · simp [phases1PERank] at hr2
      · obtain ⟨_, _, hx', _, _⟩ := (phases1Q7_step_iff x x').mp hstep
        change (⟨![1, 0, 0], 0⟩ : AffineFun ℚ 3).eval x' ≤
          (⟨![1, 0, 0], 0⟩ : AffineFun ℚ 3).eval x
        rw [AffineFun.eval_eq_dotProduct_add, AffineFun.eval_eq_dotProduct_add]
        simp [dotProduct, Fin.sum_univ_three, hx']
      · have ⟨_, hdec⟩ := (isLRF_iff.mp phases1Q6_isLRF) x x' hstep
        linarith
    · intro e he _ _ hcut x x' hstep
      simp only [tsPhases1PE, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hcut.1
      · cases hcut.1
      · cases hcut.1
      · cases hcut.1
      · cases hcut.1
      · cases hcut.1
      · cases hcut.1
      · cases hcut.1
      · exact (isLRF_iff.mp phases1Q6_isLRF) x x' hstep
  cases l₀
  · exact htrivial fun l hl ↦ by cases l <;> first | rfl | (simp [phases1PERank] at hl)
  · exact htrivial fun l hl ↦ by cases l <;> first | rfl | (simp [phases1PERank] at hl)
  · exact htrivial fun l hl ↦ by cases l <;> first | rfl | (simp [phases1PERank] at hl)
  · exact hscc1 rfl
  · exact hscc1 rfl
  · exact hscc2 rfl
  · exact htrivial fun l hl ↦ by cases l <;> first | rfl | (simp [phases1PERank] at hl)
  · exact hscc2 rfl

/-- Every execution of the original transition system `𝒯` from initial location `n0` terminates
over `ℚ`, deduced from `tsPhases1PE_terminating` via CFR soundness (`main.tex:696-699`). -/
theorem tsPhases1_sn_init (x : Fin 3 → ℚ) : Relation.SN tsPhases1.step (.n0, x) :=
  tsPhases1_isCFRefinement.sn_of_terminating tsPhases1PE_terminating x

/-- Every execution of the original transition system `𝒯` from initial location `n0` terminates
over `ℤ` (`main.tex:696-699`). -/
theorem tsPhases1_int_sn_init (x : Fin 3 → ℤ) : Relation.SN tsPhases1.intStep (.n0, x) :=
  (tsPhases1_isCFRefinement.int_sn_iff x).mp
    ((tsPhases1PE.int_terminating_of_terminating tsPhases1PE_terminating).apply (.n0, x))

end Phases1TS

end

end Papers.arxiv_2109_04630
