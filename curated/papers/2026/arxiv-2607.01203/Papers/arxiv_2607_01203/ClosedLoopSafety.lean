module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Fang, Keyi Shen, Anutam Srinivasan,
   Glen Chou, "GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of
   Nonlinear and Neural Network Dynamics", arXiv:2607.01203 (v1),
   https://arxiv.org/abs/2607.01203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01203.Reachability

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Causal Nonlinear SLS Policy, Theorem 4, and GPUSLS-LEO Inner Iterate Safety

Formalization of Section 5.2, Theorem 4 (and its Appendix D proof), Algorithm 1
(`alg:gpusls_leo`, Appendix B), and Appendix E duals of `arXiv:2607.01203v1`:
- Causal disturbance-reconstructing nonlinear SLS feedback policy `slsCausalPolicy`, closed-loop
  rollout superposition (`causalRollout_slsCausalPolicy_eq`), Theorem 4
  (`reachableSet_subset_slsTube`: $\Omega_k \subseteq \bar{\Omega}_k$ plus robust stagewise and
  terminal linear constraint satisfaction), and direct specializations to analytic path-based
  Hessians (`thm4_analytic_pbh`) and neural-network CROWN bounds (`thm4_neural_crown`).
- GPUSLS-LEO inner SLS iterate update (`gpuslsInnerUpdate`, `alg:gpusls_leo` and Appendix E duals
  $\tau_{k,j}$) preserving closed-loop reachability and safety, plus a concrete nonlinear
  coupled joint non-vacuity witness (`witness_thm4_nonvacuous`).

## Main declarations

- `Papers.arxiv_2607_01203.slsStepInput`, `slsCausalPolicy`,
  `causalRollout_slsCausalPolicy_eq`, `SlsClosedLoopSafe`, `reachableSet_subset_slsTube`,
  `thm4_analytic_pbh`, `thm4_neural_crown`.
- `Papers.arxiv_2607_01203.stageBeta`, `termBeta`, `stageDualTau`, `termDualTau`,
  `GpuslsIterate`, `gpuslsInnerUpdate`, `gpuslsInnerUpdate_preserves_reachability`,
  `witness_thm4_nonvacuous`.

## Source correspondence

From `arxiv.tex` (`arXiv:2607.01203v1`, Section 5 & Appendices B,
D, E):
- `\eqref{eq:fastsls_problem}`, `\eqref{eq:zonotope_combination}`, and Theorem 4
  (`slsCausalPolicy`, `reachableSet_subset_slsTube`, `thm4_analytic_pbh`, `thm4_neural_crown`).
- Algorithm 1 `\label{alg:gpusls_leo}` (Appendix B) and Appendix E (`stageBeta`, `termBeta`,
  `stageDualTau`, `termDualTau`, `GpuslsIterate`, `gpuslsInnerUpdate`,
  `gpuslsInnerUpdate_preserves_reachability`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01203

open NumericalAnalysis
open scoped Pointwise Matrix

/-- Recursive causal input reconstruction for the nonlinear disturbance-feedback SLS policy. -/
def slsStepInput {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (x : ℕ → Fin nx → ℝ) (m : ℕ) : Fin nu → ℝ :=
  v m + ∑ j ∈ Finset.range m,
    PhiU m j *ᵥ
      if _hj : j < m then
        let uj := slsStepInput f A B z v PhiU x j
        x (j + 1) - f (z j) (v j) - A j *ᵥ (x j - z j) - B j *ᵥ (uj - v j)
      else 0
termination_by m
decreasing_by exact _hj

lemma slsStepInput_eq {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (x : ℕ → Fin nx → ℝ) (m : ℕ) :
    slsStepInput f A B z v PhiU x m =
      v m + ∑ j ∈ Finset.range m,
        PhiU m j *ᵥ
          (x (j + 1) - f (z j) (v j) - A j *ᵥ (x j - z j) -
            B j *ᵥ (slsStepInput f A B z v PhiU x j - v j)) := by
  rw [slsStepInput]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [dite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h]

/-- Causality invariance of `slsStepInput`: `slsStepInput ... x m` depends only on `x 0, ..., x m`.
-/
lemma slsStepInput_eq_of_eq_le {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    {x y : ℕ → Fin nx → ℝ} {m : ℕ} (hxy : ∀ i ≤ m, x i = y i) :
    slsStepInput f A B z v PhiU x m = slsStepInput f A B z v PhiU y m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [slsStepInput_eq, slsStepInput_eq]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hj1 : j + 1 ≤ m := Nat.succ_le_of_lt hjm
    have hjl : j ≤ m := Nat.le_of_lt hjm
    have hrec : slsStepInput f A B z v PhiU x j = slsStepInput f A B z v PhiU y j :=
      ih j hjm fun i hi ↦ hxy i (Nat.le_trans hi hjl)
    rw [hxy (j + 1) hj1, hxy j hjl, hrec]

/-- Causal nonlinear SLS feedback policy `\pi : CausalPolicy nx nu`
(`\eqref{eq:disturbance_feedback}`). -/
def slsCausalPolicy {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) : CausalPolicy nx nu :=
  fun k hist ↦
    slsStepInput f A B z v PhiU
      (fun i ↦ if hi : i < k + 1 then hist ⟨i, hi⟩ else 0) k

/-- Along any closed-loop rollout of `slsCausalPolicy`, `causalRolloutInput` agrees with
`slsStepInput` applied to the full state trajectory. -/
lemma causalRolloutInput_slsCausalPolicy_eq {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (w : ℕ → Fin nx → ℝ) (k : ℕ) :
    causalRolloutInput f E (slsCausalPolicy f A B z v PhiU) x₀ w k =
      slsStepInput f A B z v PhiU (causalRollout f E (slsCausalPolicy f A B z v PhiU) x₀ w) k := by
  rw [causalRolloutInput_def, slsCausalPolicy]
  refine slsStepInput_eq_of_eq_le f A B z v PhiU fun i hi ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd (Nat.lt_succ_of_le hi) h

/-- Closed-loop superposition identity for `slsCausalPolicy`. -/
theorem causalRollout_slsCausalPolicy_eq {nx nu : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (N : ℕ)
    (hz0 : z 0 = x₀)
    (hzdyn : ∀ j < N, z (j + 1) = f (z j) (v j))
    (hphi_init : ∀ j < N, PhiX (j + 1) j = 1)
    (hphi_prop : ∀ j < N, ∀ m, j + 1 ≤ m → m < N →
      PhiX (m + 1) j = A m * PhiX m j + B m * PhiU m j)
    (w : ℕ → Fin nx → ℝ) :
    let π := slsCausalPolicy f A B z v PhiU
    let x := causalRollout f E π x₀ w
    let u := causalRolloutInput f E π x₀ w
    let d := fun j ↦ totalError f E (A j) (B j) (z j) (x j) (v j) (u j) (w j)
    ∀ k ≤ N,
      x k = z k + ∑ j ∈ Finset.range k, PhiX k j *ᵥ d j ∧
      u k = v k + ∑ j ∈ Finset.range k, PhiU k j *ᵥ d j := by
  intro π x u d
  have hd_rec : ∀ j,
      x (j + 1) - f (z j) (v j) - A j *ᵥ (x j - z j) -
        B j *ᵥ (slsStepInput f A B z v PhiU x j - v j) = d j := by
    intro j
    have huj : slsStepInput f A B z v PhiU x j = u j :=
      (causalRolloutInput_slsCausalPolicy_eq f E A B z v PhiU x₀ w j).symm
    have hxj1 : x (j + 1) = f (x j) (u j) + E (x j) *ᵥ w j := by
      dsimp only [x, u]
      rw [causalRollout_succ, causalRolloutInput_def]
    rw [huj, hxj1, nonlinear_step_sub_nominal_eq f E (A j) (B j) (z j) (x j) (v j) (u j) (w j)]
    dsimp only [d]
    abel
  have hu_all : ∀ k, u k = v k + ∑ j ∈ Finset.range k, PhiU k j *ᵥ d j := by
    intro k
    dsimp only [u, x]
    rw [causalRolloutInput_slsCausalPolicy_eq, slsStepInput_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hd_rec j]
  intro k hkN
  induction k with
  | zero =>
    refine ⟨?_, hu_all 0⟩
    dsimp only [x]
    rw [causalRollout_zero, hz0]
    simp
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_le hkN
    obtain ⟨hx_m, hu_m⟩ := ih (Nat.le_of_lt hmN)
    refine ⟨?_, hu_all (m + 1)⟩
    have hx_eq : x (m + 1) = f (x m) (u m) + E (x m) *ᵥ w m := by
      dsimp only [x, u]
      rw [causalRollout_succ, causalRolloutInput_def]
    have hstep : x (m + 1) - z (m + 1) = A m *ᵥ (x m - z m) + B m *ᵥ (u m - v m) + d m := by
      rw [hx_eq, hzdyn m hmN, nonlinear_step_sub_nominal_eq]
    have hsub : x (m + 1) - z (m + 1) = ∑ j ∈ Finset.range (m + 1), PhiX (m + 1) j *ᵥ d j := by
      rw [hstep, hx_m, hu_m, add_sub_cancel_left, add_sub_cancel_left,
        Matrix.mulVec_sum, Matrix.mulVec_sum, ← Finset.sum_add_distrib,
        Finset.sum_range_succ, hphi_init m hmN, Matrix.one_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hjN : j < N := Nat.lt_trans hjm hmN
      rw [hphi_prop j hjN m (Nat.succ_le_of_lt hjm) hmN,
        Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    calc x (m + 1) = z (m + 1) + (x (m + 1) - z (m + 1)) := by abel
      _ = z (m + 1) + ∑ j ∈ Finset.range (m + 1), PhiX (m + 1) j *ᵥ d j := by rw [hsub]

/-- Closed-loop reachable tube overapproximation (`\Omega_k \subseteq \bar{\Omega}_k`) and
robust stagewise/terminal linear constraint satisfaction for Theorem 4. -/
def SlsClosedLoopSafe {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Rbar : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (N : ℕ)
    (Gx : ℕ → Matrix (Fin nc) (Fin nx) ℝ) (Gu : ℕ → Matrix (Fin nc) (Fin nu) ℝ)
    (GN : Matrix (Fin nf) (Fin nx) ℝ) : Prop :=
  let π := slsCausalPolicy f A B z v PhiU
  let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
  (∀ k ≤ N, ∀ p ∈ reachableSet f E π x₀ k,
    p.1 ∈ tubeStateSet z PhiX cbar Ebar k ∧
    p.2 ∈ tubeInputSet v PhiU cbar Ebar k ∧
    p.1 ∈ boxSet (stateTubeBox z PhiX cbar Ebar k) ∧
    p.2 ∈ boxSet (inputTubeBox v PhiU cbar Ebar k)) ∧
  (∀ k < N, ∀ p ∈ reachableSet f E π x₀ k, ∀ i : Fin nc,
    (Gx k *ᵥ p.1 + Gu k *ᵥ p.2) i ≤ 0) ∧
  (∀ p ∈ reachableSet f E π x₀ N, ∀ i : Fin nf,
    (GN *ᵥ p.1) i ≤ 0)

/-- **Theorem 4** (`\eqref{eq:fastsls_problem}` $\implies \Omega_k \subseteq \bar{\Omega}_k$ and
robust constraint satisfaction): for any feasible solution `(z, v, PhiX, PhiU, cbar, Rbar)` of
`\eqref{eq:fastsls_problem}` over horizon `N` with sound residual zonotope maps on the tube boxes
`tubeStateBox`, `SlsClosedLoopSafe` holds and stagewise perturbations satisfy
`d_j ∈ zonoSet (cbar j) (Ebar j)` for all `j < k`. -/
theorem reachableSet_subset_slsTube {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Rbar : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (N : ℕ)
    (hz0 : z 0 = x₀)
    (hzdyn : ∀ j < N, z (j + 1) = f (z j) (v j))
    (hphi_init : ∀ j < N, PhiX (j + 1) j = 1)
    (hphi_prop : ∀ j < N, ∀ m, j + 1 ≤ m → m < N →
      PhiX (m + 1) j = A m * PhiX m j + B m * PhiU m j)
    (hsound : ∀ k < N,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      IsSoundResidualZonoMap f E (A k) (B k) (z k) (v k)
        (tubeStateBox z v PhiX PhiU cbar Ebar k) (cbar k) (Rbar k))
    (Gx : ℕ → Matrix (Fin nc) (Fin nx) ℝ) (Gu : ℕ → Matrix (Fin nc) (Fin nu) ℝ)
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    (hstage : ∀ k < N, ∀ i : Fin nc,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      let G : Matrix (Fin nc) (Fin (nx + nu)) ℝ :=
        Matrix.of fun r c ↦ (Matrix.fromCols (Gx k) (Gu k)) r (finSumFinEquiv.symm c)
      (Gx k *ᵥ z k + Gu k *ᵥ v k + stageTightening G PhiX PhiU cbar Ebar k) i ≤ 0)
    (hterm : ∀ i : Fin nf,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      (GN *ᵥ z N + termTightening GN PhiX cbar Ebar N) i ≤ 0) :
    SlsClosedLoopSafe f E A B z v PhiX PhiU cbar Rbar x₀ N Gx Gu GN ∧
      (let π := slsCausalPolicy f A B z v PhiU
       let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
       ∀ w : ℕ → Fin nx → ℝ, (∀ j, w j ∈ unitBall nx) → ∀ k ≤ N, ∀ j < k,
         totalError f E (A j) (B j) (z j) (causalRollout f E π x₀ w j)
           (v j) (causalRolloutInput f E π x₀ w j) (w j) ∈ zonoSet (cbar j) (Ebar j)) := by
  let π := slsCausalPolicy f A B z v PhiU
  let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
  have hsuper := causalRollout_slsCausalPolicy_eq f E A B z v PhiX PhiU x₀ N
    hz0 hzdyn hphi_init hphi_prop
  have hdist : ∀ w : ℕ → Fin nx → ℝ, (∀ j, w j ∈ unitBall nx) → ∀ k ≤ N, ∀ j < k,
      totalError f E (A j) (B j) (z j) (causalRollout f E π x₀ w j)
        (v j) (causalRolloutInput f E π x₀ w j) (w j) ∈ zonoSet (cbar j) (Ebar j) := by
    intro w hw k hkN
    induction k with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      have hmN : m < N := Nat.lt_of_succ_le hkN
      have hprev := ih (Nat.le_of_lt hmN)
      have hxm_tube : causalRollout f E π x₀ w m ∈ tubeStateSet z PhiX cbar Ebar m := by
        rw [tubeStateSet_eq_tubeStateZonoSet, mem_tubeStateZonoSet_iff]
        exact ⟨_, fun j hj ↦ hprev j (Finset.mem_range.mp hj), (hsuper w m (Nat.le_of_lt hmN)).1⟩
      have hum_tube : causalRolloutInput f E π x₀ w m ∈ tubeInputSet v PhiU cbar Ebar m := by
        rw [tubeInputSet_eq_tubeInputZonoSet, mem_tubeInputZonoSet_iff]
        exact ⟨_, fun j hj ↦ hprev j (Finset.mem_range.mp hj), (hsuper w m (Nat.le_of_lt hmN)).2⟩
      have hbox_m := mem_tubeStateBox_concatStateInput.mpr
        ⟨mem_stateTubeBox_of_mem_tubeStateSet hxm_tube,
         mem_inputTubeBox_of_mem_tubeInputSet hum_tube⟩
      have hdm := totalError_mem_combinedGenerator_of_isSoundResidualZonoMap
        (hsound m hmN) hbox_m (hw m)
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hprev j hlt
      · exact hdm
  have htube : ∀ k ≤ N, ∀ p ∈ reachableSet f E π x₀ k,
      p.1 ∈ tubeStateSet z PhiX cbar Ebar k ∧
      p.2 ∈ tubeInputSet v PhiU cbar Ebar k ∧
      p.1 ∈ boxSet (stateTubeBox z PhiX cbar Ebar k) ∧
      p.2 ∈ boxSet (inputTubeBox v PhiU cbar Ebar k) := by
    intro k hkN p hp
    obtain ⟨w, hw, rfl⟩ := (mem_reachableSet_iff f E π x₀ k p).mp hp
    have hx_mem : causalRollout f E π x₀ w k ∈ tubeStateSet z PhiX cbar Ebar k := by
      rw [tubeStateSet_eq_tubeStateZonoSet, mem_tubeStateZonoSet_iff]
      exact ⟨_, fun j hj ↦ hdist w hw k hkN j (Finset.mem_range.mp hj), (hsuper w k hkN).1⟩
    have hu_mem : causalRolloutInput f E π x₀ w k ∈ tubeInputSet v PhiU cbar Ebar k := by
      rw [tubeInputSet_eq_tubeInputZonoSet, mem_tubeInputZonoSet_iff]
      exact ⟨_, fun j hj ↦ hdist w hw k hkN j (Finset.mem_range.mp hj), (hsuper w k hkN).2⟩
    exact ⟨hx_mem, hu_mem, mem_stateTubeBox_of_mem_tubeStateSet hx_mem,
      mem_inputTubeBox_of_mem_tubeInputSet hu_mem⟩
  have hstage_sat : ∀ k < N, ∀ p ∈ reachableSet f E π x₀ k, ∀ i : Fin nc,
      (Gx k *ᵥ p.1 + Gu k *ᵥ p.2) i ≤ 0 := by
    intro k hkN p hp i
    obtain ⟨w, hw, rfl⟩ := (mem_reachableSet_iff f E π x₀ k p).mp hp
    have hex : ∀ j, ∃ wj : Fin (nx + nx) → ℝ,
        j ∈ Finset.range k → wj ∈ unitBall (nx + nx) ∧
          totalError f E (A j) (B j) (z j) (causalRollout f E π x₀ w j)
            (v j) (causalRolloutInput f E π x₀ w j) (w j) = cbar j + Ebar j *ᵥ wj := by
      intro j
      by_cases hj : j ∈ Finset.range k
      · obtain ⟨wj, hwj, hdj⟩ :=
          (mem_zonoSet_iff).mp (hdist w hw k (Nat.le_of_lt hkN) j (Finset.mem_range.mp hj))
        exact ⟨wj, fun _ ↦ ⟨hwj, hdj⟩⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩
    choose w_aug hw_aug using hex
    have hsup := hsuper w k (Nat.le_of_lt hkN)
    have hxeq : causalRollout f E π x₀ w k =
        z k + ∑ j ∈ Finset.range k, PhiX k j *ᵥ (cbar j + Ebar j *ᵥ w_aug j) := by
      rw [hsup.1]
      exact congrArg (z k + ·) (Finset.sum_congr rfl fun j hj ↦
        congrArg (PhiX k j *ᵥ ·) (hw_aug j hj).2)
    have hueq : causalRolloutInput f E π x₀ w k =
        v k + ∑ j ∈ Finset.range k, PhiU k j *ᵥ (cbar j + Ebar j *ᵥ w_aug j) := by
      rw [hsup.2]
      exact congrArg (v k + ·) (Finset.sum_congr rfl fun j hj ↦
        congrArg (PhiU k j *ᵥ ·) (hw_aug j hj).2)
    rw [hxeq, hueq]
    exact linear_constraint_satisfied_of_tightened (Gx k) (Gu k) (hstage k hkN i)
      (fun j hj ↦ (hw_aug j hj).1)
  have hterm_sat : ∀ p ∈ reachableSet f E π x₀ N, ∀ i : Fin nf, (GN *ᵥ p.1) i ≤ 0 := by
    intro p hp i
    exact term_constraint_satisfied_of_tightened GN (hterm i) (htube N le_rfl p hp).1
  exact ⟨⟨htube, hstage_sat, hterm_sat⟩, hdist⟩

/-- Specialization of Theorem 4 to analytic `C^2` dynamics using `pathHessianBound`. -/
theorem thm4_analytic_pbh {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (H : Box (nx + nu) → Fin nx → Fin (nx + nu) → Fin (nx + nu) → RealInterval)
    (U : Set (Fin (nx + nu) → ℝ)) (hU : IsOpen U)
    (hf_cd : ContDiffOn ℝ 2 (fun α ↦ f (splitState α) (splitInput α)) U)
    (E_box : ℕ → IntervalMatrix nx nx)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Rbar : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (N : ℕ)
    (hz0 : z 0 = x₀)
    (hzdyn : ∀ j < N, z (j + 1) = f (z j) (v j))
    (hphi_init : ∀ j < N, PhiX (j + 1) j = 1)
    (hphi_prop : ∀ j < N, ∀ m, j + 1 ≤ m → m < N →
      PhiX (m + 1) j = linearizationA f (z m) (v m) * PhiX m j +
        linearizationB f (z m) (v m) * PhiU m j)
    (hAU : ∀ k < N,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      boxSet (tubeStateBox z v PhiX PhiU cbar Ebar k) ⊆ U)
    (hH : ∀ k < N,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      IsIntervalHessianEnclosure (fun α ↦ f (splitState α) (splitInput α)) H
        (tubeStateBox z v PhiX PhiU cbar Ebar k))
    (hzv : ∀ k < N,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      boxMem (tubeStateBox z v PhiX PhiU cbar Ebar k) (concatStateInput (z k) (v k)))
    (hE : ∀ k < N,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      ∀ x u, boxMem (tubeStateBox z v PhiX PhiU cbar Ebar k) (concatStateInput x u) →
        intervalMatrixMem (E_box k) (E x))
    (hcbar_eq : ∀ (k : ℕ) (hk : k < N),
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      let A_box := tubeStateBox z v PhiX PhiU cbar Ebar k
      let r_lin : Box nx :=
        fun ℓ ↦ pathHessianBound H A_box (concatStateInput (z k) (v k)) (hzv k hk) ℓ
      cbar k = gammaCenter r_lin (E_box k) (E (z k)))
    (hRbar_eq : ∀ (k : ℕ) (hk : k < N),
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      let A_box := tubeStateBox z v PhiX PhiU cbar Ebar k
      let r_lin : Box nx :=
        fun ℓ ↦ pathHessianBound H A_box (concatStateInput (z k) (v k)) (hzv k hk) ℓ
      Rbar k = gammaRadius r_lin (E_box k) (E (z k)))
    (Gx : ℕ → Matrix (Fin nc) (Fin nx) ℝ) (Gu : ℕ → Matrix (Fin nc) (Fin nu) ℝ)
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    (hstage : ∀ k < N, ∀ i : Fin nc,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      let G : Matrix (Fin nc) (Fin (nx + nu)) ℝ :=
        Matrix.of fun r c ↦ (Matrix.fromCols (Gx k) (Gu k)) r (finSumFinEquiv.symm c)
      (Gx k *ᵥ z k + Gu k *ᵥ v k + stageTightening G PhiX PhiU cbar Ebar k) i ≤ 0)
    (hterm : ∀ i : Fin nf,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      (GN *ᵥ z N + termTightening GN PhiX cbar Ebar N) i ≤ 0) :
    SlsClosedLoopSafe f E
      (fun k ↦ linearizationA f (z k) (v k)) (fun k ↦ linearizationB f (z k) (v k))
      z v PhiX PhiU cbar Rbar x₀ N Gx Gu GN :=
  (reachableSet_subset_slsTube f E
    (fun k ↦ linearizationA f (z k) (v k)) (fun k ↦ linearizationB f (z k) (v k))
    z v PhiX PhiU cbar Rbar x₀ N hz0 hzdyn hphi_init hphi_prop
    (fun k hkN ↦ by
      have hs := isSoundResidualZonoMap_of_pathHessian (E := E) hU (hAU k hkN) hf_cd
        (hH k hkN) (hzv k hkN) (hE k hkN)
      dsimp only at hs
      rw [← hcbar_eq k hkN, ← hRbar_eq k hkN] at hs
      exact hs)
    Gx Gu GN hstage hterm).1

/-- Specialization of Theorem 4 to neural-network dynamics using `crownRemainderBox`. -/
theorem thm4_neural_crown {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (W_lo W_hi : ℕ → Matrix (Fin nx) (Fin (nx + nu)) ℝ)
    (b_lo b_hi : ℕ → Fin nx → ℝ)
    (E_box : ℕ → IntervalMatrix nx nx)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : ℕ → Fin nx → ℝ) (Rbar : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (N : ℕ)
    (hz0 : z 0 = x₀)
    (hzdyn : ∀ j < N, z (j + 1) = f (z j) (v j))
    (hphi_init : ∀ j < N, PhiX (j + 1) j = 1)
    (hphi_prop : ∀ j < N, ∀ m, j + 1 ≤ m → m < N →
      PhiX (m + 1) j = linearizationA f (z m) (v m) * PhiX m j +
        linearizationB f (z m) (v m) * PhiU m j)
    (hf : ∀ k < N,
      DifferentiableAt ℝ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f q.1 q.2) (z k, v k))
    (hzv : ∀ k < N,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      boxMem (tubeStateBox z v PhiX PhiU cbar Ebar k) (concatStateInput (z k) (v k)))
    (hbound : ∀ k < N,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      SatisfiesAffineBounds (fun α ↦ f (splitState α) (splitInput α))
        (tubeStateBox z v PhiX PhiU cbar Ebar k) (W_lo k) (W_hi k) (b_lo k) (b_hi k))
    (hE : ∀ k < N,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      ∀ x u, boxMem (tubeStateBox z v PhiX PhiU cbar Ebar k) (concatStateInput x u) →
        intervalMatrixMem (E_box k) (E x))
    (hcbar_eq : ∀ (k : ℕ) (hk : k < N),
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      let A_box := tubeStateBox z v PhiX PhiU cbar Ebar k
      let r_lin := crownRemainderBox (fun α ↦ f (splitState α) (splitInput α))
        A_box (concatStateInput (z k) (v k)) (W_lo k) (W_hi k) (b_lo k) (b_hi k)
        (hzv k hk) (hbound k hk)
      cbar k = gammaCenter r_lin (E_box k) (E (z k)))
    (hRbar_eq : ∀ (k : ℕ) (hk : k < N),
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      let A_box := tubeStateBox z v PhiX PhiU cbar Ebar k
      let r_lin := crownRemainderBox (fun α ↦ f (splitState α) (splitInput α))
        A_box (concatStateInput (z k) (v k)) (W_lo k) (W_hi k) (b_lo k) (b_hi k)
        (hzv k hk) (hbound k hk)
      Rbar k = gammaRadius r_lin (E_box k) (E (z k)))
    (Gx : ℕ → Matrix (Fin nc) (Fin nx) ℝ) (Gu : ℕ → Matrix (Fin nc) (Fin nu) ℝ)
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    (hstage : ∀ k < N, ∀ i : Fin nc,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      let G : Matrix (Fin nc) (Fin (nx + nu)) ℝ :=
        Matrix.of fun r c ↦ (Matrix.fromCols (Gx k) (Gu k)) r (finSumFinEquiv.symm c)
      (Gx k *ᵥ z k + Gu k *ᵥ v k + stageTightening G PhiX PhiU cbar Ebar k) i ≤ 0)
    (hterm : ∀ i : Fin nf,
      let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
      (GN *ᵥ z N + termTightening GN PhiX cbar Ebar N) i ≤ 0) :
    SlsClosedLoopSafe f E
      (fun k ↦ linearizationA f (z k) (v k)) (fun k ↦ linearizationB f (z k) (v k))
      z v PhiX PhiU cbar Rbar x₀ N Gx Gu GN :=
  (reachableSet_subset_slsTube f E
    (fun k ↦ linearizationA f (z k) (v k)) (fun k ↦ linearizationB f (z k) (v k))
    z v PhiX PhiU cbar Rbar x₀ N hz0 hzdyn hphi_init hphi_prop
    (fun k hkN ↦ by
      have hs := isSoundResidualZonoMap_of_crown (E := E) (hf k hkN) (hzv k hkN)
        (hbound k hkN) (hE k hkN)
      dsimp only at hs
      rw [← hcbar_eq k hkN, ← hRbar_eq k hkN] at hs
      exact hs)
    Gx Gu GN hstage hterm).1

/-! ### GPUSLS-LEO inner SLS iteration (`alg:gpusls_leo`) and dual consistency
(`app:sls_consistency`) -/

/-- Auxiliary stagewise quadratic tightening term $\beta_{k,j}$ of Appendix E. -/
noncomputable def stageBeta {nx nu nc d : ℕ}
    (G : Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (PhiX : Matrix (Fin nx) (Fin nx) ℝ) (PhiU : Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : Fin nx → ℝ) (Ebar : Matrix (Fin nx) (Fin d) ℝ) : Fin nc → ℝ :=
  fun i ↦
    ((G *ᵥ (phiStacked PhiX PhiU *ᵥ cbar)) i +
      (G * phiStacked PhiX PhiU * Ebar).rowL1Norm i) ^ 2

/-- Auxiliary terminal quadratic tightening term $\beta_{N,j}$ of Appendix E. -/
noncomputable def termBeta {nx nf d : ℕ}
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    (PhiX : Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : Fin nx → ℝ) (Ebar : Matrix (Fin nx) (Fin d) ℝ) : Fin nf → ℝ :=
  fun i ↦ ((GN *ᵥ (PhiX *ᵥ cbar)) i + (GN * PhiX * Ebar).rowL1Norm i) ^ 2

/-- Stagewise GPUSLS consistency dual variable $\tau_{k,j} = \bar{\lambda}_k / \sqrt{\beta_{k,j} +
\epsilon}$ of Appendix E. -/
noncomputable def stageDualTau {nx nu nc d : ℕ}
    (lam : Fin nc → ℝ) (eps : ℝ)
    (G : Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (PhiX : Matrix (Fin nx) (Fin nx) ℝ) (PhiU : Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : Fin nx → ℝ) (Ebar : Matrix (Fin nx) (Fin d) ℝ) : Fin nc → ℝ :=
  fun i ↦ lam i / Real.sqrt (stageBeta G PhiX PhiU cbar Ebar i + eps)

/-- Terminal GPUSLS consistency dual variable $\tau_{N,j} = \bar{\lambda}_N / \sqrt{\beta_{N,j} +
\epsilon}$ of Appendix E. -/
noncomputable def termDualTau {nx nf d : ℕ}
    (lamN : Fin nf → ℝ) (eps : ℝ)
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    (PhiX : Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : Fin nx → ℝ) (Ebar : Matrix (Fin nx) (Fin d) ℝ) : Fin nf → ℝ :=
  fun i ↦ lamN i / Real.sqrt (termBeta GN PhiX cbar Ebar i + eps)

lemma stageDualTau_nonneg {nx nu nc d : ℕ}
    {lam : Fin nc → ℝ} (hlam : ∀ i, 0 ≤ lam i) (eps : ℝ)
    (G : Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (PhiX : Matrix (Fin nx) (Fin nx) ℝ) (PhiU : Matrix (Fin nu) (Fin nx) ℝ)
    (cbar : Fin nx → ℝ) (Ebar : Matrix (Fin nx) (Fin d) ℝ) (i : Fin nc) :
    0 ≤ stageDualTau lam eps G PhiX PhiU cbar Ebar i :=
  div_nonneg (hlam i) (Real.sqrt_nonneg _)

lemma termDualTau_nonneg {nx nf d : ℕ}
    {lamN : Fin nf → ℝ} (hlamN : ∀ i, 0 ≤ lamN i) (eps : ℝ)
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    (PhiX : Matrix (Fin nx) (Fin nx) ℝ)
    (cbar : Fin nx → ℝ) (Ebar : Matrix (Fin nx) (Fin d) ℝ) (i : Fin nf) :
    0 ≤ termDualTau lamN eps GN PhiX cbar Ebar i :=
  div_nonneg (hlamN i) (Real.sqrt_nonneg _)

/-- Inner SLS iterate state of Algorithm 1 (`alg:gpusls_leo`, Appendix B lines 926--931). -/
structure GpuslsIterate (nx nu nc nf : ℕ) where
  /-- Nominal state trajectory `z_k`. -/
  z : ℕ → Fin nx → ℝ
  /-- Nominal control trajectory `v_k`. -/
  v : ℕ → Fin nu → ℝ
  /-- Reachable tube center offsets `\mu_k`. -/
  mu : ℕ → Fin (nx + nu) → ℝ
  /-- Reachable tube half-widths `\sigma_k`. -/
  sigma : ℕ → Fin (nx + nu) → ℝ
  /-- State-input overapproximation boxes `\mathcal{A}_k`. -/
  Abox : ℕ → Box (nx + nu)
  /-- Residual zonotope centers `\bar{c}_k`. -/
  cbar : ℕ → Fin nx → ℝ
  /-- Residual zonotope radius matrices `\bar{R}_k`. -/
  Rbar : ℕ → Matrix (Fin nx) (Fin nx) ℝ
  /-- Combined disturbance generator matrices `\bar{E}_k = [E(z_k)  \bar{R}_k]`. -/
  Ebar : ℕ → Matrix (Fin nx) (Fin (nx + nx)) ℝ
  /-- Stagewise consistency dual multipliers `\tau_{k,j}`. -/
  tauStage : ℕ → ℕ → Fin nc → ℝ
  /-- Terminal consistency dual multipliers `\tau_{N,j}`. -/
  tauTerm : ℕ → Fin nf → ℝ
  /-- State closed-loop response blocks `\Phi^x_{k,j}`. -/
  PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ
  /-- Input closed-loop response blocks `\Phi^u_{k,j}`. -/
  PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ
  /-- Stagewise linear constraint tightenings `h_k`. -/
  hStage : ℕ → Fin nc → ℝ
  /-- Terminal linear constraint tightening `h^f`. -/
  hTerm : Fin nf → ℝ

/-- One inner SLS update step of Algorithm 1 (`alg:gpusls_leo`, lines 926--931). -/
noncomputable def gpuslsInnerUpdate {nx nu nc nf : ℕ}
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (G : ℕ → Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    (N : ℕ) (eps : ℝ)
    (z_next : ℕ → Fin nx → ℝ) (v_next : ℕ → Fin nu → ℝ)
    (cbar_next : ℕ → Fin nx → ℝ) (Rbar_next : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiX_next : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU_next : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (lamStage : ℕ → Fin nc → ℝ) (lamTerm : Fin nf → ℝ) :
    GpuslsIterate nx nu nc nf :=
  let Ebar_next := fun j ↦ combinedGenerator (E (z_next j)) (Rbar_next j)
  { z := z_next
    v := v_next
    mu := fun k ↦ tubeCenter PhiX_next PhiU_next cbar_next k
    sigma := fun k ↦ tubeWidth PhiX_next PhiU_next Ebar_next k
    Abox := fun k ↦ tubeStateBox z_next v_next PhiX_next PhiU_next cbar_next Ebar_next k
    cbar := cbar_next
    Rbar := Rbar_next
    Ebar := Ebar_next
    tauStage := fun k j ↦
      stageDualTau (lamStage k) eps (G k) (PhiX_next k j) (PhiU_next k j)
        (cbar_next j) (Ebar_next j)
    tauTerm := fun j ↦
      termDualTau lamTerm eps GN (PhiX_next N j) (cbar_next j) (Ebar_next j)
    PhiX := PhiX_next
    PhiU := PhiU_next
    hStage := fun k ↦ stageTightening (G k) PhiX_next PhiU_next cbar_next Ebar_next k
    hTerm := termTightening GN PhiX_next cbar_next Ebar_next N }

/-- Reachability and safety preservation of `gpuslsInnerUpdate` (`alg:gpusls_leo`). -/
theorem gpuslsInnerUpdate_preserves_reachability {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (Gx : ℕ → Matrix (Fin nc) (Fin nx) ℝ) (Gu : ℕ → Matrix (Fin nc) (Fin nu) ℝ)
    (GN : Matrix (Fin nf) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (N : ℕ) (eps : ℝ)
    (z_next : ℕ → Fin nx → ℝ) (v_next : ℕ → Fin nu → ℝ)
    (cbar_next : ℕ → Fin nx → ℝ) (Rbar_next : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiX_next : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU_next : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (lamStage : ℕ → Fin nc → ℝ) (lamTerm : Fin nf → ℝ)
    (hlamStage : ∀ k i, 0 ≤ lamStage k i)
    (hlamTerm : ∀ i, 0 ≤ lamTerm i)
    (hz0 : z_next 0 = x₀)
    (hzdyn : ∀ j < N, z_next (j + 1) = f (z_next j) (v_next j))
    (hphi_init : ∀ j < N, PhiX_next (j + 1) j = 1)
    (hphi_prop : ∀ j < N, ∀ m, j + 1 ≤ m → m < N →
      PhiX_next (m + 1) j =
        linearizationA f (z_next m) (v_next m) * PhiX_next m j +
          linearizationB f (z_next m) (v_next m) * PhiU_next m j)
    (hsound : ∀ k < N,
      let G := fun r ↦ Matrix.of fun i c ↦
        (Matrix.fromCols (Gx r) (Gu r)) i (finSumFinEquiv.symm c)
      let it' := gpuslsInnerUpdate E G GN N eps z_next v_next cbar_next Rbar_next
        PhiX_next PhiU_next lamStage lamTerm
      IsSoundResidualZonoMap f E
        (linearizationA f (z_next k) (v_next k)) (linearizationB f (z_next k) (v_next k))
        (z_next k) (v_next k) (it'.Abox k) (cbar_next k) (Rbar_next k))
    (hstage : ∀ k < N, ∀ i : Fin nc,
      let G := fun r ↦ Matrix.of fun j c ↦
        (Matrix.fromCols (Gx r) (Gu r)) j (finSumFinEquiv.symm c)
      let it' := gpuslsInnerUpdate E G GN N eps z_next v_next cbar_next Rbar_next
        PhiX_next PhiU_next lamStage lamTerm
      (Gx k *ᵥ z_next k + Gu k *ᵥ v_next k + it'.hStage k) i ≤ 0)
    (hterm : ∀ i : Fin nf,
      let G := fun r ↦ Matrix.of fun j c ↦
        (Matrix.fromCols (Gx r) (Gu r)) j (finSumFinEquiv.symm c)
      let it' := gpuslsInnerUpdate E G GN N eps z_next v_next cbar_next Rbar_next
        PhiX_next PhiU_next lamStage lamTerm
      (GN *ᵥ z_next N + it'.hTerm) i ≤ 0) :
    let G := fun r ↦ Matrix.of fun i c ↦
      (Matrix.fromCols (Gx r) (Gu r)) i (finSumFinEquiv.symm c)
    let it' := gpuslsInnerUpdate E G GN N eps z_next v_next cbar_next Rbar_next
      PhiX_next PhiU_next lamStage lamTerm
    SlsClosedLoopSafe f E
      (fun k ↦ linearizationA f (z_next k) (v_next k))
      (fun k ↦ linearizationB f (z_next k) (v_next k))
      z_next v_next PhiX_next PhiU_next cbar_next Rbar_next x₀ N Gx Gu GN ∧
      (∀ k j i, 0 ≤ it'.tauStage k j i) ∧
      (∀ j i, 0 ≤ it'.tauTerm j i) := by
  intro G it'
  have hmain := reachableSet_subset_slsTube f E
    (fun k ↦ linearizationA f (z_next k) (v_next k))
    (fun k ↦ linearizationB f (z_next k) (v_next k))
    z_next v_next PhiX_next PhiU_next cbar_next Rbar_next x₀ N
    hz0 hzdyn hphi_init hphi_prop hsound Gx Gu GN hstage hterm
  refine ⟨hmain.1, ?_, ?_⟩
  · intro k j i; exact stageDualTau_nonneg (hlamStage k) eps _ _ _ _ _ i
  · intro j i; exact termDualTau_nonneg hlamTerm eps _ _ _ _ i

/-! ### Joint non-vacuity witness for Theorem 4 (`thm4_neural_crown`) -/

private lemma hasFDerivAt_fin1_proj (i : Fin 1) (x : Fin 1 → ℝ) :
    HasFDerivAt (fun y : Fin 1 → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i).hasFDerivAt

/-- Joint non-vacuity witness for Theorem 4 (`thm4_neural_crown`) on coupled nonlinear
dynamics `f(x, u) = x + u + (1/8) x^2 + (1/8) x u` and state-dependent disturbance scaling
`E(x) = (1/8) x` over horizon `N = 2` (`n_x = n_u = n_c = n_f = 1`), exhibiting nonzero
feedback gain `Φ^u_{1,0} ≠ 0`, off-center residual offset `c̄_1 ≠ 0`, strictly positive terminal
constraint tightening `h^f > 0`, verified closed-loop reachability and safety, and nonzero
realized perturbation `d_1 ≠ 0`. -/
theorem witness_thm4_nonvacuous :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun x u _ ↦ x 0 + u 0 + (1 / 8 : ℝ) * x 0 ^ 2 + (1 / 8 : ℝ) * (x 0 * u 0)
    let E : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ Matrix.of fun _ _ ↦ (1 / 8 : ℝ) * x 0
    let z : ℕ → Fin 1 → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then ![1] else ![27 / 8]
    let v : ℕ → Fin 1 → ℝ := fun k ↦ if k = 0 then ![1] else ![2]
    let PhiX : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k j ↦
      if k = 1 ∧ j = 0 then 1
      else if k = 2 ∧ j = 0 then Matrix.of fun _ _ ↦ (15 / 16 : ℝ)
      else if k = 2 ∧ j = 1 then 1
      else 0
    let PhiU : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k j ↦
      if k = 1 ∧ j = 0 then Matrix.of fun _ _ ↦ (-1 / 2 : ℝ) else 0
    let cbar : ℕ → Fin 1 → ℝ := fun k ↦ if k = 0 then 0 else ![1 / 2]
    let Rbar : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦
      if k = 0 then 0 else Matrix.of fun _ _ ↦ (7 / 4 : ℝ)
    let x₀ : Fin 1 → ℝ := 0
    let Gx : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (-1 : ℝ)
    let Gu : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦
      if k = 0 then Matrix.of fun _ _ ↦ (-1 : ℝ) else 0
    let GN : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    let Ebar := fun j ↦ combinedGenerator (E (z j)) (Rbar j)
    let π := slsCausalPolicy f
      (fun k ↦ linearizationA f (z k) (v k))
      (fun k ↦ linearizationB f (z k) (v k)) z v PhiU
    let w_test : ℕ → Fin 1 → ℝ := fun _ ↦ ![-1]
    cbar 1 ≠ 0 ∧
      PhiU 1 0 ≠ 0 ∧
      0 < termTightening GN PhiX cbar Ebar 2 0 ∧
      SlsClosedLoopSafe f E
        (fun k ↦ linearizationA f (z k) (v k))
        (fun k ↦ linearizationB f (z k) (v k))
        z v PhiX PhiU cbar Rbar x₀ 2 Gx Gu GN ∧
      totalError f E
        (linearizationA f (z 1) (v 1))
        (linearizationB f (z 1) (v 1))
        (z 1) (causalRollout f E π x₀ w_test 1)
        (v 1) (causalRolloutInput f E π x₀ w_test 1) (w_test 1) ≠ 0 := by
  intro f E z v PhiX PhiU cbar Rbar x₀ Gx Gu GN Ebar π w_test
  let W_lo : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ 0
  let W_hi : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ 0
  let b_lo : ℕ → Fin 1 → ℝ := fun k ↦ if k = 0 then ![1] else ![19 / 8]
  let b_hi : ℕ → Fin 1 → ℝ := fun k ↦ if k = 0 then ![1] else ![43 / 8]
  let E_box : ℕ → IntervalMatrix 1 1 := fun k ↦
    if k = 0 then Matrix.of fun _ _ ↦ RealInterval.singleton 0
    else Matrix.of fun _ _ ↦ ⟨1 / 8, 3 / 8, by norm_num⟩
  have hlinA : ∀ x u : Fin 1 → ℝ,
      linearizationA f x u =
        Matrix.of fun _ _ ↦ 1 + (1 / 4 : ℝ) * x 0 + (1 / 8 : ℝ) * u 0 := by
    intro x u; ext i j; fin_cases i; fin_cases j
    have hd : HasFDerivAt (fun y : Fin 1 → ℝ ↦ f y u) _ x :=
      hasFDerivAt_pi.mpr fun _ ↦
        (((hasFDerivAt_fin1_proj 0 x).add (hasFDerivAt_const (u 0) x)).add
          (((hasFDerivAt_fin1_proj 0 x).pow 2).const_mul (1 / 8 : ℝ))).add
          (((hasFDerivAt_fin1_proj 0 x).mul (hasFDerivAt_const (u 0) x)).const_mul (1 / 8 : ℝ))
    rw [linearizationA_apply, hd.fderiv]; simp; ring
  have hlinB : ∀ x u : Fin 1 → ℝ,
      linearizationB f x u = Matrix.of fun _ _ ↦ 1 + (1 / 8 : ℝ) * x 0 := by
    intro x u; ext i j; fin_cases i; fin_cases j
    have hd : HasFDerivAt (fun y : Fin 1 → ℝ ↦ f x y) _ u :=
      hasFDerivAt_pi.mpr fun _ ↦
        (((hasFDerivAt_const (x 0) u).add (hasFDerivAt_fin1_proj 0 u)).add
          (hasFDerivAt_const ((1 / 8 : ℝ) * x 0 ^ 2) u)).add
          (((hasFDerivAt_const (x 0) u).mul (hasFDerivAt_fin1_proj 0 u)).const_mul (1 / 8 : ℝ))
    rw [linearizationB_apply, hd.fderiv]; simp
  have hf_diff : ∀ k < 2,
      DifferentiableAt ℝ (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f q.1 q.2) (z k, v k) := by
    intro k _
    let fx := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    let fu := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    have hd : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f q.1 q.2) _ (z k, v k) :=
      hasFDerivAt_pi.mpr fun _ ↦
        (((fx.hasFDerivAt.add fu.hasFDerivAt).add
          ((fx.hasFDerivAt.pow 2).const_mul (1 / 8 : ℝ))).add
          ((fx.hasFDerivAt.mul fu.hasFDerivAt).const_mul (1 / 8 : ℝ)))
    exact hd.differentiableAt
  have hEbar0 : Ebar 0 = 0 := by
    ext i c
    simp only [Ebar, combinedGenerator_apply, E, z, Rbar, ↓reduceIte, Pi.zero_apply, mul_zero,
      Matrix.zero_apply]
    rcases finSumFinEquiv.symm c with j | j <;> simp
  have hbox0 : ∀ r : Fin 2,
      (tubeStateBox z v PhiX PhiU cbar Ebar 0 r).lo = (concatStateInput (z 0) (v 0)) r ∧
      (tubeStateBox z v PhiX PhiU cbar Ebar 0 r).hi = (concatStateInput (z 0) (v 0)) r := fun r ↦ by
    simp [tubeStateBox_def, centerRadiusBox_apply, tubeCenter_def, tubeWidth_def,
      RealInterval.ofMidRad_lo, RealInterval.ofMidRad_hi]
  have hbox1 : ∀ r : Fin 2,
      (tubeStateBox z v PhiX PhiU cbar Ebar 1 r).lo = (concatStateInput (z 1) (v 1)) r ∧
      (tubeStateBox z v PhiX PhiU cbar Ebar 1 r).hi = (concatStateInput (z 1) (v 1)) r := fun r ↦ by
    simp [tubeStateBox_def, centerRadiusBox_apply, tubeCenter_def, tubeWidth_def,
      RealInterval.ofMidRad_lo, RealInterval.ofMidRad_hi, cbar, hEbar0]
  have hzv : ∀ k < 2,
      boxMem (tubeStateBox z v PhiX PhiU cbar Ebar k) (concatStateInput (z k) (v k)) := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      rw [boxMem_iff]; intro r; rw [RealInterval.mem_def, (hbox0 r).1, (hbox0 r).2]
      exact ⟨le_rfl, le_rfl⟩
    · rw [boxMem_iff]; intro r; rw [RealInterval.mem_def, (hbox1 r).1, (hbox1 r).2]
      exact ⟨le_rfl, le_rfl⟩
  have hbox_eq_pt : ∀ (k : ℕ) (_hk : k < 2) (α : Fin 2 → ℝ),
      boxMem (tubeStateBox z v PhiX PhiU cbar Ebar k) α →
        α = concatStateInput (z k) (v k) := by
    intro k hk α hα
    ext r
    have hr := (boxMem_iff.mp hα) r
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      rw [RealInterval.mem_def, (hbox0 r).1, (hbox0 r).2] at hr
      exact le_antisymm hr.2 hr.1
    · rw [RealInterval.mem_def, (hbox1 r).1, (hbox1 r).2] at hr
      exact le_antisymm hr.2 hr.1
  have hbound : ∀ k < 2,
      SatisfiesAffineBounds (fun α ↦ f (splitState α) (splitInput α))
        (tubeStateBox z v PhiX PhiU cbar Ebar k) (W_lo k) (W_hi k) (b_lo k) (b_hi k) := by
    intro k hk
    rw [satisfiesAffineBounds_iff]
    intro α hα i; fin_cases i
    rw [hbox_eq_pt k hk α hα]
    simp only [splitState_concatStateInput, splitInput_concatStateInput, W_lo, W_hi,
      Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, zero_add]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      simp only [f, z, v, b_lo, b_hi, ↓reduceIte, Pi.zero_apply, Matrix.cons_val_zero]
      norm_num
    · simp only [f, z, v, b_lo, b_hi, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero]
      norm_num
  have hE_enc : ∀ k < 2, ∀ x u,
      boxMem (tubeStateBox z v PhiX PhiU cbar Ebar k) (concatStateInput x u) →
        intervalMatrixMem (E_box k) (E x) := by
    intro k hk x u hxu
    have hα := hbox_eq_pt k hk (concatStateInput x u) hxu
    have hx : x = z k := by
      have hs := congrArg splitState hα
      simpa only [splitState_concatStateInput] using hs
    rw [hx, intervalMatrixMem_iff]; intro i j; fin_cases i; fin_cases j
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      simp [E_box, E, z, RealInterval.mem_def]
    · simp only [E_box, E, z, one_ne_zero, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
        RealInterval.mem_def]
      norm_num
  have hmul2 : ∀ (M : Matrix (Fin 1) (Fin 2) ℝ) (α : Fin 2 → ℝ),
      (M *ᵥ α) 0 = M 0 0 * α 0 + M 0 1 * α 1 := fun M α ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcbar_eq : ∀ (k : ℕ) (hk : k < 2),
      let A_box := tubeStateBox z v PhiX PhiU cbar Ebar k
      let r_lin := crownRemainderBox (fun α ↦ f (splitState α) (splitInput α))
        A_box (concatStateInput (z k) (v k)) (W_lo k) (W_hi k) (b_lo k) (b_hi k)
        (hzv k hk) (hbound k hk)
      cbar k = gammaCenter r_lin (E_box k) (E (z k)) := by
    intro k hk A_box r_lin
    have hlo_eq : (r_lin 0).lo = _ :=
      (crownRemainderBox_lo_eq_and_attained (hzv k hk) (hbound k hk) 0).1
    have hhi_eq : (r_lin 0).hi = _ :=
      (crownRemainderBox_hi_eq_and_attained (hzv k hk) (hbound k hk) 0).1
    ext ℓ; fin_cases ℓ
    dsimp only [Fin.zero_eta, Fin.isValue]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      simp only [cbar, gammaCenter_def, zonoMapCenter_apply, totalResidualBox_apply, boxAdd_apply,
        RealInterval.add_lo, RealInterval.add_hi, hlo_eq, hhi_eq]
      rw [Fin.sum_univ_two, (hbox0 0).1, (hbox0 0).2, (hbox0 1).1, (hbox0 1).2,
        Fin.sum_univ_two, (hbox0 0).1, (hbox0 0).2, (hbox0 1).1, (hbox0 1).2]
      simp only [Fin.isValue, min_self, max_self, distErrorBox_apply,
        intervalMatrixMulUnitBall_eq_centerRadiusBox, centerRadiusBox_apply,
        RealInterval.ofMidRad_lo, RealInterval.ofMidRad_hi, Pi.zero_apply, zero_add,
        intervalMatrixSubMat_apply, RealInterval.sub_lo, RealInterval.sub_hi,
        RealInterval.singleton_lo, RealInterval.singleton_hi, RealInterval.abs_hi, E_box, E, z,
        ↓reduceIte, Matrix.of_apply]
      simp only [Pi.add_apply, Pi.sub_apply, hmul2, Matrix.sub_apply, W_lo, W_hi,
        Matrix.zero_apply, zero_sub, splitState_concatStateInput, splitInput_concatStateInput,
        f, v, b_lo, b_hi, ↓reduceIte, Pi.zero_apply, Matrix.cons_val_zero]
      ring
    · simp only [cbar, gammaCenter_def, zonoMapCenter_apply, totalResidualBox_apply, boxAdd_apply,
        RealInterval.add_lo, RealInterval.add_hi, hlo_eq, hhi_eq]
      rw [Fin.sum_univ_two, (hbox1 0).1, (hbox1 0).2, (hbox1 1).1, (hbox1 1).2,
        Fin.sum_univ_two, (hbox1 0).1, (hbox1 0).2, (hbox1 1).1, (hbox1 1).2]
      simp only [Fin.isValue, min_self, max_self, distErrorBox_apply,
        intervalMatrixMulUnitBall_eq_centerRadiusBox, centerRadiusBox_apply,
        RealInterval.ofMidRad_lo, RealInterval.ofMidRad_hi, Pi.zero_apply, zero_add,
        intervalMatrixSubMat_apply, RealInterval.sub_lo, RealInterval.sub_hi,
        RealInterval.abs_hi, E_box, E, z, one_ne_zero, ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val_zero]
      simp only [Pi.add_apply, Pi.sub_apply, hmul2, Matrix.sub_apply, W_lo, W_hi,
        Matrix.zero_apply, zero_sub, splitState_concatStateInput, splitInput_concatStateInput,
        f, v, b_lo, b_hi, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero]
      ring
  have hRbar_eq : ∀ (k : ℕ) (hk : k < 2),
      let A_box := tubeStateBox z v PhiX PhiU cbar Ebar k
      let r_lin := crownRemainderBox (fun α ↦ f (splitState α) (splitInput α))
        A_box (concatStateInput (z k) (v k)) (W_lo k) (W_hi k) (b_lo k) (b_hi k)
        (hzv k hk) (hbound k hk)
      Rbar k = gammaRadius r_lin (E_box k) (E (z k)) := by
    intro k hk A_box r_lin
    have hlo_eq : (r_lin 0).lo = _ :=
      (crownRemainderBox_lo_eq_and_attained (hzv k hk) (hbound k hk) 0).1
    have hhi_eq : (r_lin 0).hi = _ :=
      (crownRemainderBox_hi_eq_and_attained (hzv k hk) (hbound k hk) 0).1
    ext i j; fin_cases i; fin_cases j
    dsimp only [Fin.zero_eta, Fin.isValue]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      simp only [Rbar, gammaRadius_def, zonoMapRadius_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_eq, totalResidualBox_apply, boxAdd_apply,
        RealInterval.add_lo, RealInterval.add_hi, hlo_eq, hhi_eq]
      rw [Fin.sum_univ_two, (hbox0 0).1, (hbox0 0).2, (hbox0 1).1, (hbox0 1).2,
        Fin.sum_univ_two, (hbox0 0).1, (hbox0 0).2, (hbox0 1).1, (hbox0 1).2]
      simp only [Fin.sum_univ_one, Fin.isValue, min_self, max_self, distErrorBox_apply,
        intervalMatrixMulUnitBall_eq_centerRadiusBox, centerRadiusBox_apply,
        RealInterval.ofMidRad_lo, RealInterval.ofMidRad_hi, Pi.zero_apply, zero_add,
        intervalMatrixSubMat_apply, RealInterval.sub_lo, RealInterval.sub_hi,
        RealInterval.singleton_lo, RealInterval.singleton_hi, RealInterval.abs_hi, E_box, E, z,
        ↓reduceIte, Matrix.of_apply, Matrix.zero_apply]
      simp only [Pi.add_apply, Pi.sub_apply, hmul2, Matrix.sub_apply, W_lo, W_hi,
        Matrix.zero_apply, zero_sub, splitState_concatStateInput, splitInput_concatStateInput,
        f, v, b_lo, b_hi, ↓reduceIte, Pi.zero_apply, Matrix.cons_val_zero]
      norm_num
    · simp only [Rbar, gammaRadius_def, zonoMapRadius_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_eq, totalResidualBox_apply, boxAdd_apply,
        RealInterval.add_lo, RealInterval.add_hi, hlo_eq, hhi_eq]
      rw [Fin.sum_univ_two, (hbox1 0).1, (hbox1 0).2, (hbox1 1).1, (hbox1 1).2,
        Fin.sum_univ_two, (hbox1 0).1, (hbox1 0).2, (hbox1 1).1, (hbox1 1).2]
      simp only [Fin.sum_univ_one, Fin.isValue, min_self, max_self, distErrorBox_apply,
        intervalMatrixMulUnitBall_eq_centerRadiusBox, centerRadiusBox_apply,
        RealInterval.ofMidRad_lo, RealInterval.ofMidRad_hi, Pi.zero_apply, zero_add,
        intervalMatrixSubMat_apply, RealInterval.sub_lo, RealInterval.sub_hi,
        RealInterval.singleton_lo, RealInterval.singleton_hi, RealInterval.abs_hi, E_box, E, z,
        one_ne_zero, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero]
      simp only [Pi.add_apply, Pi.sub_apply, hmul2, Matrix.sub_apply, W_lo, W_hi,
        Matrix.zero_apply, zero_sub, splitState_concatStateInput, splitInput_concatStateInput,
        f, v, b_lo, b_hi, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero]
      ring
      norm_num
  have htightN : termTightening GN PhiX cbar Ebar 2 0 = 11 / 8 := by
    rw [termTightening_def, Finset.sum_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Pi.add_apply, cbar, ↓reduceIte, Matrix.mulVec_zero, hEbar0, Matrix.mul_zero,
      Matrix.rowL1Norm_zero, Pi.zero_apply, add_zero, zero_add]
    simp only [Matrix.mulVec, dotProduct, Fin.isValue, Matrix.rowL1Norm_def,
      Fin.sum_univ_succ, Matrix.mul_apply, Ebar, combinedGenerator_apply,
      GN, PhiX, Rbar, E, z,
      one_ne_zero, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, finSumFinEquiv,
      Fin.addCases]
    norm_num
  have hthm4 := thm4_neural_crown f E W_lo W_hi b_lo b_hi E_box z v PhiX PhiU cbar Rbar x₀ 2 rfl
    (fun j hj ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | rfl
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj0
        ext i; fin_cases i; simp [f, z, v]
      · ext i; fin_cases i; simp [f, z, v]; norm_num)
    (fun j hj ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | rfl
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj0
        ext i k; fin_cases i; fin_cases k; simp [PhiX]
      · ext i k; fin_cases i; fin_cases k; simp [PhiX])
    (fun j hj m hjm hm2 ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | rfl
      · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj0
        have hm1 : m = 1 := by omega
        subst hm1; ext i k; fin_cases i; fin_cases k; rw [hlinA, hlinB]
        simp [PhiX, PhiU, z, v, Matrix.mul_apply]; norm_num
      · omega)
    hf_diff hzv hbound hE_enc hcbar_eq hRbar_eq Gx Gu GN
    (fun k hk i ↦ by
      fin_cases i
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
      · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
        simp [stageTightening_def, Gx, Gu, z, v]
      · dsimp only
        rw [Pi.add_apply, stageTightening_def, Finset.sum_apply, Finset.sum_range_one]
        simp only [Pi.add_apply, Gx, Gu, z, v, cbar, ↓reduceIte, Matrix.mulVec_zero,
          Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, one_ne_zero]
        have he0 : combinedGenerator (E 0) (Rbar 0) = 0 := hEbar0
        rw [he0]
        simp
    )
    (fun i ↦ by
      fin_cases i
      change (GN *ᵥ z 2 + termTightening GN PhiX cbar Ebar 2) 0 ≤ 0
      rw [Pi.add_apply, htightN]
      simp only [GN, z, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue,
        Matrix.of_apply, OfNat.ofNat_ne_zero, ↓reduceIte]
      norm_num)
  refine ⟨?_, ?_, ?_, hthm4, ?_⟩
  · intro hc; have h0 := congrFun hc 0; simp [cbar] at h0
  · intro hphi; have h00 := congrFun (congrFun hphi 0) 0; simp [PhiU] at h00
  · rw [htightN]; norm_num
  · intro hd0
    have hval := congrFun hd0 0
    have hx0 : causalRollout f E π x₀ w_test 0 = 0 :=
      causalRollout_zero _ _ _ _ _
    have hu0 : causalRolloutInput f E π x₀ w_test 0 = ![1] := by
      dsimp only [π]
      rw [causalRolloutInput_def, slsCausalPolicy, slsStepInput_eq]; simp [v]
    have hx1 : causalRollout f E π x₀ w_test 1 = ![1] := by
      rw [causalRollout_succ, ← causalRolloutInput_def f E π x₀ w_test 0, hx0, hu0]
      ext i; fin_cases i; simp [f, E, w_test]
    have hu1 : causalRolloutInput f E π x₀ w_test 1 = ![2] := by
      dsimp only [π]
      rw [causalRolloutInput_slsCausalPolicy_eq, slsStepInput_eq]
      ext i; fin_cases i
      simp only [Finset.range_one, Finset.sum_singleton, Pi.add_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Fin.isValue]
      have hs0 : slsStepInput f
          (fun k ↦ linearizationA f (z k) (v k))
          (fun k ↦ linearizationB f (z k) (v k)) z v PhiU
          (causalRollout f E (slsCausalPolicy f
            (fun k ↦ linearizationA f (z k) (v k))
            (fun k ↦ linearizationB f (z k) (v k)) z v PhiU) x₀ w_test) 0 = ![1] := by
        rw [slsStepInput_eq]; simp [v]
      rw [hs0, hx0, hx1]
      simp [v, z, f, PhiU]
    rw [hx1, hu1] at hval
    simp [totalError_apply, residualError_apply, linError_apply, distError_apply,
      f, E, z, v, w_test, Matrix.mulVec, dotProduct] at hval

end Papers.arxiv_2607_01203
