module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Core Definitions for Microscopic and Kinetic Consensus Control by Lying

Shared mathematical objects, interaction kernels, interval projections, microscopic liar
dynamics, and regularisation functionals from Sections 2–6 and the Appendix of Glendinning,
Gomes, and Wolfram (`arXiv:2512.11617`), formalized under standard Lean axioms.

## Source correspondence

- `main.tex`, Sections 2–3 (`eqn:HK-standard`,
  `eq:bounded-con-introduciton`, `eq:xidyn`, `eq:general-reduced-problem`, `eq:std-reg-cost`,
  `eq:cost-fun-consis-control`, `eq:TC-euler`, `eq:var-time-con-prob`, `eq:SC-prob`),
  Section 5 (`eq:bounded-conf-interfun`), and Appendix Table 2 (`tab:table2`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

open scoped BigOperators

/-- The canonical opinion interval `[-1, 1] ⊂ ℝ`. -/
def opinionInterval : Set ℝ := Set.Icc (-1 : ℝ) 1

lemma opinionInterval_def : opinionInterval = Set.Icc (-1 : ℝ) 1 := rfl

@[simp]
lemma mem_opinionInterval {x : ℝ} : x ∈ opinionInterval ↔ -1 ≤ x ∧ x ≤ 1 :=
  Set.mem_Icc

/-- Projection of a real number `y` onto a closed interval `[a, b]` (`a ≤ b`). -/
def projIntervalOn (a b : ℝ) (hab : a ≤ b) (y : ℝ) : ℝ :=
  ((Set.projIcc a b hab y : Set.Icc a b) : ℝ)

lemma projIntervalOn_def (a b : ℝ) (hab : a ≤ b) (y : ℝ) :
    projIntervalOn a b hab y = ((Set.projIcc a b hab y : Set.Icc a b) : ℝ) := rfl

lemma projIntervalOn_mem {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    projIntervalOn a b hab y ∈ Set.Icc a b :=
  (Set.projIcc a b hab y).2

@[simp]
lemma projIntervalOn_of_mem {a b y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    projIntervalOn a b hab y = y := by
  simp [projIntervalOn, Set.projIcc_of_mem hab hy]

@[simp]
lemma projIntervalOn_of_le_left {a b y : ℝ} (hab : a ≤ b) (hy : y ≤ a) :
    projIntervalOn a b hab y = a := by
  simp [projIntervalOn, Set.projIcc_of_le_left hab hy]

@[simp]
lemma projIntervalOn_of_right_le {a b y : ℝ} (hab : a ≤ b) (hy : b ≤ y) :
    projIntervalOn a b hab y = b := by
  simp [projIntervalOn, Set.projIcc_of_right_le hab hy]

/-- Projection onto the canonical opinion interval `[-1, 1]`. -/
def projInterval (y : ℝ) : ℝ :=
  projIntervalOn (-1) 1 (by norm_num) y

lemma projInterval_def (y : ℝ) :
    projInterval y = projIntervalOn (-1) 1 (by norm_num) y := rfl

lemma projInterval_mem (y : ℝ) : projInterval y ∈ opinionInterval :=
  projIntervalOn_mem (by norm_num) y

@[simp]
lemma projInterval_of_mem {y : ℝ} (hy : y ∈ opinionInterval) :
    projInterval y = y :=
  projIntervalOn_of_mem (by norm_num) hy

@[simp]
lemma projInterval_of_le_neg_one {y : ℝ} (hy : y ≤ -1) :
    projInterval y = -1 :=
  projIntervalOn_of_le_left (by norm_num) hy

@[simp]
lemma projInterval_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    projInterval y = 1 :=
  projIntervalOn_of_right_le (by norm_num) hy

/-- Classical Hegselmann–Krause ODE vector field (`eqn:HK-standard`). -/
def hkVectorField {N : ℕ} (P : ℝ → ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, P (x i) (x j) * (x j - x i)

lemma hkVectorField_def {N : ℕ} (P : ℝ → ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    hkVectorField P x i = (1 / (N : ℝ)) * ∑ j : Fin N, P (x i) (x j) * (x j - x i) := rfl

/-- Strict bounded confidence kernel `1_{|x_j - x_i| < R}` (`eq:bounded-con-introduciton`). -/
def boundedConfidenceStrict (R x y : ℝ) : ℝ :=
  if |y - x| < R then 1 else 0

lemma boundedConfidenceStrict_def (R x y : ℝ) :
    boundedConfidenceStrict R x y = if |y - x| < R then 1 else 0 := rfl

/-- Closed bounded confidence kernel `χ(|x_j - x_i| ≤ R)` (`eq:bounded-conf-interfun`). -/
def boundedConfidenceKernel (R d : ℝ) : ℝ :=
  if |d| ≤ R then 1 else 0

lemma boundedConfidenceKernel_def (R d : ℝ) :
    boundedConfidenceKernel R d = if |d| ≤ R then 1 else 0 := rfl

@[simp]
lemma boundedConfidenceKernel_of_le {R d : ℝ} (hd : |d| ≤ R) :
    boundedConfidenceKernel R d = 1 := by
  simp [boundedConfidenceKernel, hd]

@[simp]
lemma boundedConfidenceKernel_of_gt {R d : ℝ} (hd : R < |d|) :
    boundedConfidenceKernel R d = 0 := by
  simp [boundedConfidenceKernel, not_le.mpr hd]

/-- Smoothed bounded confidence kernel on `0 < r₁ < r₂` interpolating `1` and `0`. -/
def smoothedBoundedConfidence (r₁ r₂ : ℝ) (Ptilde : ℝ → ℝ) (d : ℝ) : ℝ :=
  if |d| < r₁ then 1 else if |d| ≤ r₂ then Ptilde d else 0

lemma smoothedBoundedConfidence_def (r₁ r₂ : ℝ) (Ptilde : ℝ → ℝ) (d : ℝ) :
    smoothedBoundedConfidence r₁ r₂ Ptilde d =
      if |d| < r₁ then 1 else if |d| ≤ r₂ then Ptilde d else 0 := rfl

@[simp]
lemma smoothedBoundedConfidence_of_lt {r₁ r₂ : ℝ} {Ptilde : ℝ → ℝ} {d : ℝ} (hd : |d| < r₁) :
    smoothedBoundedConfidence r₁ r₂ Ptilde d = 1 := by
  simp [smoothedBoundedConfidence, hd]

@[simp]
lemma smoothedBoundedConfidence_of_gt {r₁ r₂ : ℝ} {Ptilde : ℝ → ℝ} {d : ℝ}
    (hr : r₁ ≤ r₂) (hd : r₂ < |d|) :
    smoothedBoundedConfidence r₁ r₂ Ptilde d = 0 := by
  simp [smoothedBoundedConfidence, not_lt.mpr (hr.trans hd.le), not_le.mpr hd]

lemma smoothedBoundedConfidence_of_mem {r₁ r₂ : ℝ} {Ptilde : ℝ → ℝ} {d : ℝ}
    (hd₁ : r₁ ≤ |d|) (hd₂ : |d| ≤ r₂) :
    smoothedBoundedConfidence r₁ r₂ Ptilde d = Ptilde d := by
  simp [smoothedBoundedConfidence, not_lt.mpr hd₁, hd₂]

/-- Cubic Hermite transition polynomial `1 - 3 t^2 + 2 t^3` on `t = (|d| - r₁) / (r₂ - r₁)`. -/
def cubicHermiteInterpolant (r₁ r₂ d : ℝ) : ℝ :=
  let t := (|d| - r₁) / (r₂ - r₁)
  1 - 3 * t ^ 2 + 2 * t ^ 3

lemma cubicHermiteInterpolant_def (r₁ r₂ d : ℝ) :
    cubicHermiteInterpolant r₁ r₂ d =
      let t := (|d| - r₁) / (r₂ - r₁)
      1 - 3 * t ^ 2 + 2 * t ^ 3 := rfl

@[simp]
lemma cubicHermiteInterpolant_left {r₁ r₂ d : ℝ} (hd : |d| = r₁) :
    cubicHermiteInterpolant r₁ r₂ d = 1 := by
  simp [cubicHermiteInterpolant, hd]

@[simp]
lemma cubicHermiteInterpolant_right {r₁ r₂ d : ℝ} (hr : r₁ ≠ r₂) (hd : |d| = r₂) :
    cubicHermiteInterpolant r₁ r₂ d = 0 := by
  have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
  simp [cubicHermiteInterpolant, hd, div_self hne]
  norm_num

/-- Continuous-time vector field for the microscopic liar model (`eq:xidyn`), where index `0`
is the liar (`ẋ_0 = 0`) and indices `i ≠ 0` are truth-telling agents. -/
def liarMicroRHS {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i = 0 then 0
  else (1 / (N : ℝ)) * (P (x i) (y i) * (y i - x i) +
    ∑ j ∈ Finset.univ.erase 0, P (x i) (x j) * (x j - x i))

lemma liarMicroRHS_def {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (x y : Fin N → ℝ) (i : Fin N) :
    liarMicroRHS P x y i =
      if i = 0 then 0
      else (1 / (N : ℝ)) * (P (x i) (y i) * (y i - x i) +
        ∑ j ∈ Finset.univ.erase 0, P (x i) (x j) * (x j - x i)) := rfl

@[simp]
lemma liarMicroRHS_zero {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (x y : Fin N → ℝ) :
    liarMicroRHS P x y 0 = 0 := by
  simp [liarMicroRHS]

@[simp]
lemma liarMicroRHS_of_ne_zero {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (x y : Fin N → ℝ)
    {i : Fin N} (hi : i ≠ 0) :
    liarMicroRHS P x y i =
      (1 / (N : ℝ)) * (P (x i) (y i) * (y i - x i) +
        ∑ j ∈ Finset.univ.erase 0, P (x i) (x j) * (x j - x i)) := by
  simp [liarMicroRHS, hi]

/-- Single forward-Euler step of the microscopic liar dynamics (`eq:eulerstep`). -/
def liarEulerStep {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (dt : ℝ) (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  x i + dt * liarMicroRHS P x y i

lemma liarEulerStep_def {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (dt : ℝ) (x y : Fin N → ℝ)
    (i : Fin N) :
    liarEulerStep P dt x y i = x i + dt * liarMicroRHS P x y i := rfl

@[simp]
lemma liarEulerStep_zero {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (dt : ℝ) (x y : Fin N → ℝ) :
    liarEulerStep P dt x y 0 = x 0 := by
  simp [liarEulerStep]

@[simp]
lemma liarEulerStep_of_ne_zero {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (dt : ℝ) (x y : Fin N → ℝ)
    {i : Fin N} (hi : i ≠ 0) :
    liarEulerStep P dt x y i =
      x i + (dt / (N : ℝ)) * (P (x i) (y i) * (y i - x i) +
        ∑ j ∈ Finset.univ.erase 0, P (x i) (x j) * (x j - x i)) := by
  simp only [liarEulerStep, liarMicroRHS_of_ne_zero P x y hi]
  ring

/-- Instantaneous running cost integrand `(1/N) ∑_i (1/2)(x_i - x_d)^2 + ν Ψ(x, y)`
(`eq:general-reduced-problem`). -/
def liarCostIntegrand {N : ℕ} (Ψ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (ν xd : ℝ)
    (x y : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (1 / 2 : ℝ) * (x i - xd) ^ 2 + ν * Ψ x y

lemma liarCostIntegrand_def {N : ℕ} (Ψ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (ν xd : ℝ)
    (x y : Fin N → ℝ) :
    liarCostIntegrand Ψ ν xd x y =
      (1 / (N : ℝ)) * ∑ i : Fin N, (1 / 2 : ℝ) * (x i - xd) ^ 2 + ν * Ψ x y := rfl

/-- Zero regularisation functional `Ψ(x, y) = 0` (`sec:Micro-model-no-reg`). -/
def psiNoReg {N : ℕ} (_x _y : Fin N → ℝ) : ℝ := 0

lemma psiNoReg_def {N : ℕ} (x y : Fin N → ℝ) : psiNoReg x y = 0 := rfl

@[simp]
lemma psiNoReg_apply {N : ℕ} (x y : Fin N → ℝ) : psiNoReg x y = 0 := rfl

/-- Classic L2 lying penalty `Ψ(x, y) = (1/N) ∑_{i ≠ 0} (1/2)(y_i - x_d)^2` (`eq:std-reg-cost`). -/
def psiClassic {N : ℕ} [NeZero N] (xd : ℝ) (_x y : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.erase 0, (1 / 2 : ℝ) * (y i - xd) ^ 2

lemma psiClassic_def {N : ℕ} [NeZero N] (xd : ℝ) (x y : Fin N → ℝ) :
    psiClassic xd x y =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.erase 0, (1 / 2 : ℝ) * (y i - xd) ^ 2 := rfl

/-- Consistent-control pairwise penalty
`Ψ(x, y) = (1/(2N^2)) ∑_{i≠0} ∑_{j≠0} (1/2)(y_i - y_j)^2` (`eq:cost-fun-consis-control`). -/
def psiConsistent {N : ℕ} [NeZero N] (_x y : Fin N → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ) ^ 2)) *
    ∑ i ∈ Finset.univ.erase 0, ∑ j ∈ Finset.univ.erase 0, (1 / 2 : ℝ) * (y i - y j) ^ 2

lemma psiConsistent_def {N : ℕ} [NeZero N] (x y : Fin N → ℝ) :
    psiConsistent x y =
      (1 / (2 * (N : ℝ) ^ 2)) *
        ∑ i ∈ Finset.univ.erase 0, ∑ j ∈ Finset.univ.erase 0, (1 / 2 : ℝ) * (y i - y j) ^ 2 := rfl

/-- Time-consistent regularisation penalty
`Ψ(x, y) = (1/N) ∑_{i≠0} (1/2)((y_i - y_i^{n-1})/Δt)^2` (`eq:TC-euler`). -/
def psiTimeConsistent {N : ℕ} [NeZero N] (dt : ℝ) (yPrev _x y : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.erase 0, (1 / 2 : ℝ) * ((y i - yPrev i) / dt) ^ 2

lemma psiTimeConsistent_def {N : ℕ} [NeZero N] (dt : ℝ) (yPrev x y : Fin N → ℝ) :
    psiTimeConsistent dt yPrev x y =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.erase 0, (1 / 2 : ℝ) * ((y i - yPrev i) / dt) ^ 2 := rfl

/-- Expected truth-teller drift for an apparent opinion `y_i^{n-1}` (`eq:xtilde-person-i`). -/
def expectedLiarDrift {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (xPrev yPrev : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase 0, P (yPrev i) (xPrev j) * (xPrev j - yPrev i)

lemma expectedLiarDrift_def {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (xPrev yPrev : Fin N → ℝ)
    (i : Fin N) :
    expectedLiarDrift P xPrev yPrev i =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase 0, P (yPrev i) (xPrev j) * (xPrev j - yPrev i) :=
  rfl

/-- Variant time-consistent penalty comparing `(y_i - y_i^{n-1})/Δt` against expected
truth-teller drift (`eq:var-time-con-prob`). -/
def psiVarTimeConsistent {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (dt : ℝ)
    (xPrev yPrev _x y : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.erase 0,
    (1 / 2 : ℝ) * ((y i - yPrev i) / dt - expectedLiarDrift P xPrev yPrev i) ^ 2

lemma psiVarTimeConsistent_def {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (dt : ℝ)
    (xPrev yPrev x y : Fin N → ℝ) :
    psiVarTimeConsistent P dt xPrev yPrev x y =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.erase 0,
        (1 / 2 : ℝ) * ((y i - yPrev i) / dt - expectedLiarDrift P xPrev yPrev i) ^ 2 := rfl

/-- Sparse `ℓ^1` lying penalty `Ψ(x, y) = (1/N) ∑_{i≠0} |y_i - x_d|` (`eq:SC-prob`). -/
def psiSparse {N : ℕ} [NeZero N] (xd : ℝ) (_x y : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.erase 0, |y i - xd|

lemma psiSparse_def {N : ℕ} [NeZero N] (xd : ℝ) (x y : Fin N → ℝ) :
    psiSparse xd x y = (1 / (N : ℝ)) * ∑ i ∈ Finset.univ.erase 0, |y i - xd| := rfl

/-- Post-interaction opinion of a truth-teller with opinion `x` interacting with `x'`
under noise `θ` (`eq:binarystar1`). -/
def binaryTruthUpdate (P D : ℝ → ℝ) (α x x' θ : ℝ) : ℝ :=
  x + α * P x * (x' - x) + θ * D x

lemma binaryTruthUpdate_def (P D : ℝ → ℝ) (α x x' θ : ℝ) :
    binaryTruthUpdate P D α x x' θ = x + α * P x * (x' - x) + θ * D x := rfl

@[simp]
lemma binaryTruthUpdate_zero_noise (P D : ℝ → ℝ) (α x x' : ℝ) :
    binaryTruthUpdate P D α x x' 0 = x + α * P x * (x' - x) := by
  simp [binaryTruthUpdate]

/-- Post-interaction opinion of a truth-teller `x''` interacting with the liar with goal `xd`
under noise `θ'` (`eq:bininterliar`). -/
def binaryLiarUpdate (P D : ℝ → ℝ) (α ν xd x'' θ' : ℝ) : ℝ :=
  x'' + α * P x'' * ((ν + α * P x'') / (ν + α ^ 2 * P x'' ^ 2)) * (xd - x'') + θ' * D x''

lemma binaryLiarUpdate_def (P D : ℝ → ℝ) (α ν xd x'' θ' : ℝ) :
    binaryLiarUpdate P D α ν xd x'' θ' =
      x'' + α * P x'' * ((ν + α * P x'') / (ν + α ^ 2 * P x'' ^ 2)) * (xd - x'') +
        θ' * D x'' := rfl

@[simp]
lemma binaryLiarUpdate_zero_noise (P D : ℝ → ℝ) (α ν xd x'' : ℝ) :
    binaryLiarUpdate P D α ν xd x'' 0 =
      x'' + α * P x'' * ((ν + α * P x'') / (ν + α ^ 2 * P x'' ^ 2)) * (xd - x'') := by
  simp [binaryLiarUpdate]

end Papers.arxiv_2512_11617
